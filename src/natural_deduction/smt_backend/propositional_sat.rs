//! Experimental Boolean-only bounded proof search over scoped expression trees.
use super::*;
mod assoc;
mod bos;
mod comm;
pub(super) use bos::Bos;
mod instantiation;
mod owners;
mod propagation;
pub(super) mod subst;
mod tree;
use ProofRule::{
    AndElimination, AndIntroduction, Assoc, Comm, EqualityReflexivity, ExistentialElimination,
    ExistentialIntroduction, ImplicationElimination, ImplicationIntroduction, OrElimination,
    OrIntroduction, Subst, UniversalElimination, UniversalIntroduction,
};
use instantiation::Judgment;
use smt_dt::sat_schema::{Kind, Syntax};
use tree::{Connective, Tree, operands};
const ADAPTIVE_TIMEOUT_MS: u32 = 15_000;

fn choose(solver: &Solver, present: &Bool, alternatives: &[Bool]) {
    solver.assert(present.eq(Bool::or(alternatives)));
    solver.assert(at_most(alternatives, 1));
}
fn truth(model: &z3::Model, bit: &Bool) -> bool {
    model
        .eval(bit, true)
        .and_then(|b| b.as_bool())
        .expect("Boolean model completion")
}
fn invalid(reason: &str) -> SearchError {
    SearchError::InvalidModel(reason.into())
}

#[derive(Clone)]
enum InputOrigin {
    Context(Premise),
    Axiom(axioms::Instance),
    Temporary,
}

struct Input {
    formula: Option<Tree>, // None for an oversized concrete source
    origin: InputOrigin,
    symmetry_source: Option<Datatype>,
    dependencies: BTreeSet<usize>,
}

fn premise_width(limits: SearchLimits) -> usize {
    limits
        .max_premises
        .min(limits.max_finop_arity.saturating_add(1).max(3))
}

fn adaptive_limits<'a>(
    codec: &ExprDatatype,
    formulas: impl Iterator<Item = &'a Datatype>,
    seeds: &[quantifier::Seed],
    headroom: SmtHeadroom,
    max_rule_slots: usize,
    timeout_ms: u32,
) -> Result<SearchLimits, SearchError> {
    const TERM_SLOTS: usize = 2;
    let (mut formula, mut ty, mut arity) = (0, 0, 0);
    let mut seen = std::collections::HashSet::new();
    for value in formulas.filter(|value| seen.insert(*value)) {
        let size = codec.sat_size(value)?;
        formula = formula.max(size.occurrences);
        ty = ty.max(size.type_occurrences);
        arity = arity.max(size.finop_arity);
    }
    for seed in seeds {
        let term = codec.sat_size(&seed.term)?;
        if term.occurrences <= TERM_SLOTS {
            let domain = codec.sat_size(&seed.ty)?;
            ty = ty.max(domain.occurrences);
            arity = arity.max(term.finop_arity).max(domain.finop_arity);
        }
    }
    let max_finop_arity = headroom.expand(arity)?.max(2);
    let max_premises = max_finop_arity
        .checked_add(1)
        .ok_or(SearchError::InvalidOptions(
            "adaptive premise width overflow",
        ))?;
    Ok(SearchLimits {
        max_rule_slots,
        max_premises,
        max_finop_arity,
        expressions: ExpressionLimits {
            formula: headroom.expand(formula)?,
            term: TERM_SLOTS,
            ty: headroom.expand(ty)?.max(1),
        },
        max_root_dependencies: None,
        timeout_ms: Some(timeout_ms),
    })
}

struct Slot {
    active: Bool,
    rules: Vec<(ProofRule, Bool)>,
    inference: Bool,
    variable: Bool,
    case: Bool,
    ty: Tree,
    output: Tree,
    dependencies: Vec<Bool>,
}

#[derive(Clone, Copy)]
pub(super) struct SolverOptions {
    pub rules: ProofRuleSet,
    pub axioms: SmtAxiomSet,
    direct_axioms: bool,
    pub shortcuts: bool,
    pub bos: Bos,
    pub threads: std::num::NonZeroU32,
    pub adaptive_slots: usize,
}
impl SolverOptions {
    pub fn production() -> Self {
        Self {
            rules: ProofRuleSet::all(),
            axioms: Default::default(),
            direct_axioms: false,
            shortcuts: true,
            bos: Bos::PRODUCTION,
            threads: std::num::NonZeroU32::MIN,
            adaptive_slots: 3,
        }
    }
}

struct SatQuery<'a> {
    enabled_rules: ProofRuleSet,
    shortcuts: bool,
    context: &'a ProofContext,
    checked: CheckedFormula,
    limits: SearchLimits,
    solver: Solver,
    codec: ExprDatatype,
    syntax: Syntax,
    target: Datatype,
    declaration_start: usize,
    slots: Vec<Slot>,
    routing: Routing,
    inputs: Vec<Input>,
    judgments: Vec<Judgment>,
    ambient: Vec<AssumptionId>,
    assumptions: Vec<Option<Tree>>,
    root_dependencies: Vec<Bool>,
}

impl<'a> SatQuery<'a> {
    #[cfg(test)]
    fn build(
        context: &'a ProofContext,
        goal: &Expr<()>,
        interpreter: &impl FormulaInterpreter,
        limits: SearchLimits,
    ) -> Result<Self, SearchError> {
        Self::build_with_options(
            context,
            goal,
            interpreter,
            limits,
            SolverOptions::production(),
            None,
        )
    }
    #[cfg(test)]
    fn build_with_options(
        context: &'a ProofContext,
        goal: &Expr<()>,
        interpreter: &impl FormulaInterpreter,
        sizing: impl Into<SearchSizing>,
        options: SolverOptions,
        selected_assumptions: Option<&BTreeSet<AssumptionId>>,
    ) -> Result<Self, SearchError> {
        let checked = interpreter
            .check(context, goal)
            .map_err(SearchError::InvalidConclusion)?;
        let options = SolverOptions {
            axioms: options
                .axioms
                .resolve(context, &checked, selected_assumptions, options.rules),
            ..options
        };
        Ok(
            Self::build_query(context, &checked, sizing, options, selected_assumptions)?
                .expect("unrestricted test query"),
        )
    }
    fn build_query(
        context: &'a ProofContext,
        checked: &CheckedFormula,
        sizing: impl Into<SearchSizing>,
        options: SolverOptions,
        selected_assumptions: Option<&BTreeSet<AssumptionId>>,
    ) -> Result<Option<Self>, SearchError> {
        let SolverOptions {
            rules: enabled_rules,
            axioms,
            direct_axioms,
            shortcuts,
            bos,
            threads,
            adaptive_slots,
        } = options;
        let sizing = sizing.into();
        let timeout = match sizing {
            SearchSizing::Fixed(limits) => limits.timeout_ms,
            SearchSizing::Adaptive(_) => Some(ADAPTIVE_TIMEOUT_MS),
            SearchSizing::AdaptiveWithTimeout { timeout_ms, .. } => Some(timeout_ms),
        };
        if timeout == Some(0) {
            return Err(SearchError::InvalidOptions("timeout must be positive"));
        }
        let namespace = Bool::fresh_const("sat_syntax").to_string();
        // Adaptive SAT trees enforce their finite-operator width through Syntax.
        // The codec can therefore encode concrete inputs once, before sizing.
        let mut codec = match sizing {
            SearchSizing::Fixed(limits) => ExprDatatype::scoped(&namespace, limits.max_finop_arity),
            _ => ExprDatatype::scoped_unbounded(&namespace),
        };
        let mut variables = context.types.types.keys().collect::<Vec<_>>();
        variables.sort();
        for v in variables {
            codec.encode(&Expr::<()>::new(RawExpr::Variable(v.clone())))?;
        }
        let target_value = codec.encode_checked(checked.analyzed())?;
        // Keep every dependency identity, including witnesses whose formulas are
        // outside the focused query's discharging premises.
        let ambient: Vec<_> = context.assumptions.keys().copied().collect();
        let assumption_values = ambient
            .iter()
            .map(|id| {
                selected_assumptions
                    .is_none_or(|selected| selected.contains(id))
                    .then(|| codec.encode_checked(context.assumptions[id].formula.analyzed()))
                    .transpose()
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut leaves = Vec::new();
        for (premise, derivation) in context_sources(context) {
            let v =
                codec.encode_checked(&context.analyzed_view(&premise).expect("checked premise"))?;
            let deps: BTreeSet<_> = derivation
                .assumptions
                .iter()
                .map(|id| ambient.binary_search(id).unwrap())
                .collect();
            let premise = InputOrigin::Context(premise);
            if let Some(reversed) = codec.reversed_equality(&v)? {
                leaves.push((premise.clone(), v.clone(), deps.clone(), None));
                leaves.push((premise, reversed, deps, Some(v)));
            } else {
                leaves.push((premise, v, deps, None));
            }
        }
        let indices = ambient
            .iter()
            .copied()
            .enumerate()
            .map(|(i, id)| (id, i))
            .collect();
        let seeds = quantifier::judgment_seeds(context, checked, &mut codec, &indices)?;
        for instance in axioms::instances(axioms, context, checked, &seeds, &codec)? {
            if direct_axioms
                && (instance.depth() > adaptive_slots || !instance.resembles(checked.written())?)
            {
                continue;
            }
            let formula = instance.check(context)?;
            let variables = context.variables_with_types(formula.free_variables().clone());
            let mut deps: BTreeSet<_> = context
                .witnesses
                .iter()
                .filter(|w| !variables.is_disjoint(&w.variables))
                .map(|w| indices[&w.assumption])
                .collect();
            for id in &instance.shape_sources {
                let source = context.derivation(*id).expect("visible shape source");
                deps.extend(source.assumptions.iter().map(|a| indices[a]));
            }
            let value = match codec.encode_checked(formula.analyzed()) {
                Ok(value) => value,
                Err(smt_dt::Error::ArityLimit { .. }) => continue,
                Err(error) => return Err(error.into()),
            };
            leaves.push((InputOrigin::Axiom(instance), value, deps, None));
        }
        if direct_axioms
            && !leaves
                .iter()
                .any(|(origin, ..)| matches!(origin, InputOrigin::Axiom(_)))
        {
            return Ok(None);
        }
        let formulas = std::iter::once(&target_value)
            .chain(assumption_values.iter().flatten())
            .chain(leaves.iter().map(|(_, value, _, _)| value));
        let operators = codec.sat_query_operators(
            formulas
                .clone()
                .chain(seeds.iter().flat_map(|seed| [&seed.term, &seed.ty])),
        )?;
        let limits = match sizing {
            SearchSizing::Fixed(limits) => limits,
            SearchSizing::Adaptive(headroom)
            | SearchSizing::AdaptiveWithTimeout { headroom, .. } => adaptive_limits(
                &codec,
                formulas,
                &seeds,
                headroom,
                adaptive_slots,
                timeout.unwrap(),
            )?,
        };
        let tactic = z3::Tactic::new("sat");
        let mut sat_params = Params::new();
        sat_params.set_u32("threads", threads.get());
        let solver = tactic.with(&sat_params).solver();
        if let Some(ms) = limits.timeout_ms {
            let mut params = Params::new();
            params.set_u32("timeout", ms);
            solver.set_params(&params);
        }
        let n = limits.max_rule_slots;
        let bounds = limits.expressions;
        let cap = bounds.formula;
        let width = premise_width(limits);
        let temporaries = n
            .checked_mul(limits.max_finop_arity.min(width.saturating_sub(1)).max(1))
            .ok_or(SearchError::InvalidOptions(
                "temporary assumption capacity overflow",
            ))?;
        let identities = n
            .checked_mul(2)
            .and_then(|k| k.checked_add(temporaries))
            .and_then(|k| k.checked_add(ambient.len()))
            .ok_or(SearchError::InvalidOptions("assumption capacity overflow"))?;
        codec.register_nonces(n);
        let syntax = Syntax::with_arity(
            &codec,
            cap.max(bounds.ty).max(bounds.term),
            n,
            limits.max_finop_arity,
            &operators,
        );
        // Syntax distinguishes Expr from Type; logical positions also require
        // a Boolean value. Bound variables and nonces get their types in scope.
        let mut non_boolean = Vec::new();
        for (i, (kind, value)) in syntax.leaves.iter().enumerate() {
            if *kind == Kind::Expr && !syntax.bound.contains(&i) && !syntax.nonce.contains(&i) {
                use crate::type_resolver::{MaybeTyped, analyze_expression};
                if let Ok(typed) = analyze_expression(&context.types, &codec.surface(value)?)
                    && typed.meta.get_type().is_ok_and(|ty| ty != TypeExpr::Bool)
                {
                    non_boolean.push(i + 1);
                }
            }
        }
        let ground = |v: &Datatype| Tree::ground(v, &codec, &syntax, cap);
        let target = ground(&target_value)?;
        let mut assumptions = assumption_values
            .iter()
            .map(|value| value.as_ref().map(ground).transpose().map(Option::flatten))
            .collect::<Result<Vec<_>, _>>()?;
        let mut inputs = Vec::new();
        for (premise, v, dependencies, symmetry_source) in leaves {
            inputs.push(Input {
                formula: ground(&v)?,
                origin: premise,
                symmetry_source,
                dependencies,
            });
        }
        let target = target.ok_or(SearchError::NoProofWithinBounds(limits))?;
        let leaf_count =
            inputs
                .len()
                .checked_add(temporaries)
                .ok_or(SearchError::InvalidOptions(
                    "temporary assumption capacity overflow",
                ))?;
        let judgments = Judgment::bounded(seeds, &codec, &syntax, bounds)?;
        let routing = Routing::new(n, width, leaf_count, judgments.len());
        for _ in 0..temporaries {
            let source = SourceIndex::Leaf(inputs.len());
            let mut uses = vec![routing.picks(None)[&source].clone()];
            for i in 0..n {
                for p in 0..width {
                    uses.push(routing.picks(Some((i, p)))[&source].clone());
                }
            }
            let (formula, _) = Tree::symbolic(
                &solver,
                &Bool::or(&uses),
                &syntax,
                cap,
                Kind::Expr,
                shortcuts,
            );
            formula.require_formula_leaves(&syntax, &non_boolean, &solver);
            inputs.push(Input {
                formula: Some(formula.clone()),
                origin: InputOrigin::Temporary,
                symmetry_source: None,
                dependencies: BTreeSet::from([assumptions.len()]),
            });
            assumptions.push(Some(formula));
        }
        let declaration_start = assumptions.len();
        let bits = || {
            (0..identities)
                .map(|_| Bool::fresh_const("dependency"))
                .collect::<Vec<_>>()
        };
        let slots = (0..limits.max_rule_slots)
            .map(|_| {
                let rules: Vec<_> = ProofRule::ALL
                    .iter()
                    .map(|&rule| {
                        let selector = if enabled_rules.contains(rule) {
                            Bool::fresh_const("proof_rule")
                        } else {
                            Bool::from_bool(false)
                        };
                        (rule, selector)
                    })
                    .collect();
                let tags: Vec<_> = rules.iter().map(|(_, tag)| tag.clone()).collect();
                solver.assert(at_most(&tags, 1));
                let inference = Bool::or(&tags);
                let variable = Bool::fresh_const("variable_declaration");
                let case = Bool::fresh_const("case_declaration");
                let kinds = [inference.clone(), variable.clone(), case.clone()];
                solver.assert(at_most(&kinds, 1));
                let active = Bool::or(&kinds);
                let (output, _) = Tree::symbolic(
                    &solver,
                    &Bool::or(&[inference.clone(), case.clone()]),
                    &syntax,
                    cap,
                    Kind::Expr,
                    shortcuts,
                );
                output.require_formula_leaves(&syntax, &non_boolean, &solver);
                let (ty, _) = Tree::symbolic(
                    &solver,
                    &Bool::or(&[case.clone(), variable.clone()]),
                    &syntax,
                    bounds.ty,
                    Kind::Type,
                    shortcuts,
                );
                Slot {
                    active,
                    rules,
                    inference,
                    variable,
                    case,
                    ty,
                    output,
                    dependencies: bits(),
                }
            })
            .collect::<Vec<_>>();
        let root_dependencies = bits();
        for slot in &slots {
            assumptions.extend([Some(slot.output.clone()), None]);
        }
        let query = Self {
            enabled_rules,
            shortcuts,
            context,
            checked: checked.clone(),
            limits,
            solver,
            codec,
            syntax,
            target: target_value,
            declaration_start,
            slots,
            routing,
            inputs,
            judgments,
            ambient,
            assumptions,
            root_dependencies,
        };
        query.constrain(&target);
        if bos != Bos::Off {
            for clause in query.bos_clauses(bos) {
                query.solver.assert(clause);
            }
        }
        Ok(Some(query))
    }

    fn source(&self, index: SourceIndex) -> Option<&Tree> {
        match index {
            SourceIndex::Slot(i) => Some(&self.slots[i].output),
            SourceIndex::Leaf(i) => self.inputs[i].formula.as_ref(),
            SourceIndex::Judgment(_) => None,
        }
    }

    fn routed_bits(&self, position: Position, present: &Bool, judgment: &Bool) -> Vec<Bool> {
        let picks = self.routing.picks(position);
        choose(
            &self.solver,
            present,
            &picks.values().cloned().collect::<Vec<_>>(),
        );
        let mut terms = vec![Vec::new(); self.assumptions.len()];
        for (&index, pick) in picks {
            match index {
                SourceIndex::Slot(j) => {
                    self.solver.assert(pick.implies(&self.slots[j].active));
                    let slot = &self.slots[j];
                    let use_judgment = Bool::and(&[pick.clone(), judgment.clone()]);
                    self.solver.assert(
                        use_judgment.implies(Bool::or(&[slot.case.clone(), slot.variable.clone()])),
                    );
                    terms[self.declaration_start + 2 * j + 1].push(use_judgment);
                    let formula = Bool::and(&[pick.clone(), judgment.not()]);
                    for (choices, bit) in terms.iter_mut().zip(&slot.dependencies) {
                        choices.push(Bool::and(&[formula.clone(), bit.clone()]));
                    }
                }
                SourceIndex::Leaf(k) => {
                    self.solver.assert(pick.implies(judgment.not()));
                    if self.inputs[k].formula.is_none() {
                        self.solver.assert(pick.not());
                    }
                    for &a in &self.inputs[k].dependencies {
                        terms[a].push(pick.clone());
                    }
                }
                SourceIndex::Judgment(k) => {
                    self.solver.assert(pick.implies(judgment));
                    for &a in &self.judgments[k].seed.dependencies {
                        terms[a].push(pick.clone());
                    }
                }
            }
        }
        terms.iter().map(|bits| Bool::or(bits)).collect()
    }

    fn constrain(&self, target: &Tree) {
        let solver = &self.solver;
        let root_bits = self.routed_bits(None, &Bool::from_bool(true), &Bool::from_bool(false));
        for (&index, pick) in self.routing.picks(None) {
            if let Some(formula) = self.source(index) {
                solver.assert(pick.implies(formula.same(target)));
            }
        }
        for (a, (bit, selected)) in self.root_dependencies.iter().zip(root_bits).enumerate() {
            solver.assert(bit.eq(selected));
            if a >= self.ambient.len() {
                solver.assert(bit.not());
            }
        }
        if let Some(bound) = self.limits.max_root_dependencies {
            solver.assert(at_most(&self.root_dependencies, bound));
        }
        self.ownership();
        if self.shortcuts {
            let active = self
                .slots
                .iter()
                .map(|slot| slot.active.clone())
                .collect::<Vec<_>>();
            propagation::active_shortcuts(&active, solver);
        }
        let mut incoming = vec![Vec::new(); self.slots.len()];
        for (i, slot) in self.slots.iter().enumerate() {
            if i == 0 {
                solver.assert(slot.active.implies(&slot.inference));
                solver.assert(
                    slot.active
                        .eq(&self.routing.picks(None)[&SourceIndex::Slot(0)]),
                );
            } else {
                solver.assert(slot.active.implies(&self.slots[i - 1].active));
                solver.assert(slot.active.implies(Bool::or(&incoming[i])));
            }
            self.constrain_slot(i, slot, target.capacity(), &mut incoming);
        }
    }

    fn rule(&self, i: usize, rule: ProofRule) -> &Bool {
        &self.slots[i]
            .rules
            .iter()
            .find(|(r, _)| *r == rule)
            .unwrap()
            .1
    }
    fn constrain_slot(&self, i: usize, slot: &Slot, cap: usize, incoming: &mut [Vec<Bool>]) {
        let solver = &self.solver;
        let arity = self.limits.max_finop_arity;
        let (major, edges) = Tree::symbolic(
            solver,
            &Bool::and(&[
                &slot.inference,
                &self.rule(i, Assoc).not(),
                &self.rule(i, Comm).not(),
            ]),
            &self.syntax,
            cap,
            Kind::Expr,
            self.shortcuts,
        );
        let instantiate = Bool::or(&[
            self.rule(i, UniversalElimination).clone(),
            self.rule(i, ExistentialIntroduction).clone(),
        ]);
        let mut inputs = Vec::new();
        let mut deps = Vec::new();
        for p in 0..premise_width(self.limits) {
            let present = Bool::fresh_const("premise_present");
            solver.assert(present.implies(&slot.inference));
            let input = Tree::record(&self.syntax, cap);
            let judgment = if p == 1 {
                instantiate.clone()
            } else {
                Bool::from_bool(false)
            };
            deps.push(self.routed_bits(Some((i, p)), &present, &judgment));
            for (&index, pick) in self.routing.picks(Some((i, p))) {
                if let SourceIndex::Slot(j) = index {
                    incoming[j].push(pick.clone());
                    let owner = if p == 0 {
                        self.rule(i, UniversalIntroduction).clone()
                    } else {
                        Bool::from_bool(false)
                    };
                    solver.assert(
                        Bool::and(&[pick.clone(), self.slots[j].variable.clone()])
                            .implies(Bool::or(&[owner, judgment.clone()])),
                    );
                }
                if let Some(source) = self.source(index) {
                    solver.assert(pick.implies(input.same(source)));
                }
            }
            inputs.push((present, input));
        }
        let args = self.rule_operands(i, &instantiate, &major, &edges, &inputs);
        for (rule, tag) in &slot.rules {
            if !self.enabled_rules.contains(*rule) {
                continue;
            }
            let connective = match rule {
                Assoc | Comm => None,
                ImplicationIntroduction | ImplicationElimination => Some(Connective::Imp),
                AndIntroduction | AndElimination => Some(Connective::And),
                OrIntroduction | OrElimination => Some(Connective::Or),
                UniversalIntroduction | UniversalElimination => Some(Connective::Forall),
                ExistentialElimination | ExistentialIntroduction => Some(Connective::Exists),
                EqualityReflexivity | Subst => Some(Connective::Equality),
            };
            if let Some(connective) = connective {
                solver.assert(tag.implies(major.has_tag(&self.syntax, connective)));
            }
            if matches!(
                rule,
                ImplicationIntroduction
                    | AndIntroduction
                    | OrIntroduction
                    | UniversalIntroduction
                    | ExistentialIntroduction
                    | EqualityReflexivity
            ) {
                solver.assert(tag.implies(major.same(&slot.output)));
            }
            // Variable-arity rules still require the full list at a smaller proof width.
            let mut required = match rule {
                AndIntroduction => args
                    .iter()
                    .take(arity)
                    .map(Tree::present)
                    .collect::<Vec<_>>(),
                OrElimination => std::iter::once(Bool::from_bool(true))
                    .chain(args.iter().take(arity).map(Tree::present))
                    .collect(),
                EqualityReflexivity => vec![],
                Subst
                | ImplicationElimination
                | UniversalIntroduction
                | UniversalElimination
                | ExistentialIntroduction => vec![Bool::from_bool(true); 2],
                ExistentialElimination => vec![Bool::from_bool(true); 3],
                _ => vec![Bool::from_bool(true)],
            };
            if matches!(rule, AndIntroduction | OrElimination) {
                solver.assert(tag.implies(args[0].present()));
            }
            for missing in required.iter().skip(inputs.len()) {
                solver.assert(tag.implies(missing.not()));
            }
            required.resize(inputs.len(), Bool::from_bool(false));
            for (p, ((present, input), needed)) in inputs.iter().zip(required).enumerate() {
                solver.assert(tag.implies(present.eq(needed)));
                let matches = match (rule, p) {
                    (Comm, 0) => {
                        input.constrain_comm(&slot.output, &self.syntax, solver, tag);
                        Bool::from_bool(true)
                    }
                    (Assoc, 0) => {
                        input.constrain_assoc(&slot.output, &self.syntax, solver, tag);
                        Bool::from_bool(true)
                    }
                    (Subst, 1) => Bool::from_bool(true),
                    (Subst | UniversalElimination, 0) => input.same(&major),
                    (UniversalElimination, 1) | (ExistentialIntroduction, 0 | 1) => {
                        Bool::from_bool(true)
                    }
                    (UniversalIntroduction, 0) => Bool::from_bool(true),
                    (UniversalIntroduction, 1) => input.same(&args[1]),
                    (ExistentialElimination, 0) => input.same(&major),
                    (ExistentialElimination, 1) => input.same(&args[1]),
                    (ExistentialElimination, 2) => input.same(&slot.output),
                    (ImplicationIntroduction, 0) => input.same(&args[1]),
                    (ImplicationElimination | AndElimination | OrElimination, 0) => {
                        input.same(&major)
                    }
                    (ImplicationElimination, 1) => input.same(&args[0]),
                    (AndIntroduction, p) if p < arity => input.same(&args[p]),
                    (OrElimination, _) => input.same(&slot.output),
                    (OrIntroduction, 0) => Bool::or(
                        &args
                            .iter()
                            .take(arity)
                            .map(|arg| arg.same(input))
                            .collect::<Vec<_>>(),
                    ),
                    _ => Bool::from_bool(false),
                };
                solver.assert(Bool::and(&[tag.clone(), present.clone()]).implies(matches));
            }
            if *rule == Subst
                && let Some((_, source)) = inputs.get(1)
            {
                solver.assert(tag.implies(source.substitution(&args[0], &args[1], &slot.output)));
            }
            if *rule == EqualityReflexivity {
                solver.assert(tag.implies(args[0].same(&args[1])));
            }
            if *rule == AndElimination {
                solver.assert(
                    tag.implies(Bool::or(
                        &args
                            .iter()
                            .take(arity)
                            .map(|arg| arg.same(&slot.output))
                            .collect::<Vec<_>>(),
                    )),
                );
            }
            if *rule == ImplicationElimination {
                solver.assert(tag.implies(args[1].same(&slot.output)));
            }
            if matches!(rule, UniversalIntroduction | ExistentialElimination) {
                self.owner_constraints(i, *rule, tag, &args[0], &major, &deps);
                continue;
            }
            for (a, bit) in slot.dependencies.iter().enumerate() {
                let contributions: Vec<_> = deps
                    .iter()
                    .enumerate()
                    .map(|(p, row)| {
                        let discharge = match (rule, p) {
                            (ImplicationIntroduction, 0) => Some(&args[0]),
                            (OrElimination, p) if p > 0 => args.get(p - 1),
                            _ => None,
                        };
                        if let (Some(arg), Some(formula)) = (discharge, &self.assumptions[a]) {
                            Bool::and(&[row[a].clone(), arg.same(formula).not()])
                        } else {
                            row[a].clone()
                        }
                    })
                    .collect();
                solver.assert(tag.implies(bit.eq(Bool::or(&contributions))));
            }
        }
    }
}

/// Bounded Boolean proof search including typed binder rules and equality reflexivity.
/// Unsupported inputs, including natural literals above three, are encoding errors.
pub fn find_proof(
    context: &ProofContext,
    goal: &Expr<()>,
    interpreter: &impl FormulaInterpreter,
    limits: SearchLimits,
    timings: &Timings,
) -> Result<(CheckedFormula, Derivation), SearchError> {
    find_proof_with_rules(
        context,
        goal,
        interpreter,
        limits.into(),
        ProofRuleSet::all(),
        timings,
    )
}

/// Search with fixed or adaptive bounds using the selected inference rules.
pub fn find_proof_with_rules(
    context: &ProofContext,
    goal: &Expr<()>,
    interpreter: &impl FormulaInterpreter,
    sizing: SearchSizing,
    rules: ProofRuleSet,
    timings: &Timings,
) -> Result<(CheckedFormula, Derivation), SearchError> {
    find_proof_with_assumptions(
        context,
        goal,
        interpreter,
        sizing,
        rules,
        Default::default(),
        timings,
        None,
        3,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn find_proof_with_assumptions(
    context: &ProofContext,
    goal: &Expr<()>,
    interpreter: &impl FormulaInterpreter,
    sizing: SearchSizing,
    rules: ProofRuleSet,
    axioms: SmtAxiomSet,
    timings: &Timings,
    selected_assumptions: Option<&BTreeSet<AssumptionId>>,
    adaptive_slots: usize,
) -> Result<(CheckedFormula, Derivation), SearchError> {
    find_proof_with_options(
        context,
        goal,
        interpreter,
        sizing,
        timings,
        SolverOptions {
            rules,
            axioms,
            adaptive_slots,
            ..SolverOptions::production()
        },
        selected_assumptions,
    )
}

pub(super) fn find_proof_with_options(
    context: &ProofContext,
    goal: &Expr<()>,
    interpreter: &impl FormulaInterpreter,
    sizing: impl Into<SearchSizing>,
    timings: &Timings,
    options: SolverOptions,
    selected_assumptions: Option<&BTreeSet<AssumptionId>>,
) -> Result<(CheckedFormula, Derivation), SearchError> {
    let _total = timings.scope("total_ms");
    let sizing = sizing.into();
    let checked = interpreter
        .check(context, goal)
        .map_err(SearchError::InvalidConclusion)?;
    let manual_families = options.axioms.explicit_only();
    let options = SolverOptions {
        axioms: options
            .axioms
            .resolve(context, &checked, selected_assumptions, options.rules),
        ..options
    };
    let rules_allow_assoc = options.rules.contains(Assoc);
    let direct = !options.axioms.is_empty()
        && options.rules.contains(UniversalElimination)
        && !matches!(sizing, SearchSizing::Fixed(_));
    // A family may enlarge the adaptive formula bound substantially. Give an
    // existing equality a short chance to rewrite the goal at its original size.
    let equality = |formula: &CheckedFormula| {
        matches!(&formula.analyzed().raw,
        RawExpr::CmpChain(chain) if matches!(chain.assertions.as_slice(), [(crate::Cmp::Eq, _)]))
    };
    let rewrite = direct
        && options.axioms != manual_families
        && options.rules.contains(Subst)
        && equality(&checked)
        && context.facts().iter().any(|fact| equality(fact.formula()));
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Pass {
        Direct,
        Rewrite,
        Full,
    }
    let passes = [
        direct.then_some(Pass::Direct),
        rewrite.then_some(Pass::Rewrite),
        Some(Pass::Full),
    ];
    let mut solve_spent = std::time::Duration::ZERO;
    for pass in passes.into_iter().flatten() {
        let mut options = options;
        let direct_axioms = pass == Pass::Direct;
        let mut sizing = sizing;
        match pass {
            Pass::Direct => {
                options.direct_axioms = true;
                options.rules = ProofRuleSet::none();
                options.rules.insert(UniversalElimination);
                if rules_allow_assoc {
                    options.rules.insert(Assoc);
                }
            }
            Pass::Rewrite => {
                options.axioms = SmtAxiomSet::default().explicit_only();
                let enabled = options.rules;
                options.rules = ProofRuleSet::none();
                for rule in [Subst, EqualityReflexivity, Assoc, Comm] {
                    if enabled.contains(rule) {
                        options.rules.insert(rule);
                    }
                }
                let (headroom, timeout) = match sizing {
                    SearchSizing::Adaptive(headroom) => (headroom, ADAPTIVE_TIMEOUT_MS),
                    SearchSizing::AdaptiveWithTimeout {
                        headroom,
                        timeout_ms,
                    } => (headroom, timeout_ms),
                    SearchSizing::Fixed(_) => unreachable!("adaptive rewrite attempt"),
                };
                sizing = SearchSizing::AdaptiveWithTimeout {
                    headroom,
                    timeout_ms: (timeout / 4).max(1),
                };
            }
            Pass::Full => (),
        }
        let started = std::time::Instant::now();
        let query = {
            let _build = timings.scope("query_ms");
            SatQuery::build_query(context, &checked, sizing, options, selected_assumptions)?
        };
        let Some(query) = query else {
            continue;
        };
        let build = started.elapsed();
        let solving = std::time::Instant::now();
        let result = {
            let _solve = timings.scope("z3_sat_ms");
            if direct_axioms {
                query.try_axiom_chains()
            } else if matches!(sizing, SearchSizing::Fixed(_)) {
                check_status(
                    query.solver.check(),
                    query.solver.get_reason_unknown(),
                    query.limits,
                )
                .map(|()| true)
            } else {
                check_adaptive(
                    &query,
                    if pass == Pass::Full {
                        solve_spent
                    } else {
                        std::time::Duration::ZERO
                    },
                )
                .map(|()| true)
            }
        };
        let solve = solving.elapsed();
        solve_spent += solve;
        let result = result.and_then(|found| {
            if !found {
                return Ok(None);
            }
            let _decode = timings.scope("decode_ms");
            let model = query
                .solver
                .get_model()
                .ok_or_else(|| invalid("missing SAT model"))?;
            query.decode(&model).map(Some)
        });
        if timings.enabled() {
            timings.record_smt_query(crate::timing::SmtQueryMeasurement {
                direct_axioms,
                context_rewrite: pass == Pass::Rewrite,
                limits: query.limits,
                axiom_leaves: query
                    .inputs
                    .iter()
                    .filter(|i| matches!(i.origin, InputOrigin::Axiom(_)))
                    .count(),
                build,
                solve,
                outcome: match &result {
                    Ok(Some(_)) => "replayed".into(),
                    Ok(None) => "no direct proof found".into(),
                    Err(e) => e.to_string(),
                },
            });
        }
        if pass != Pass::Full
            && matches!(
                result,
                Err(SearchError::Timeout { .. }
                    | SearchError::Unknown { .. }
                    | SearchError::NoProofWithinBounds(_))
            )
        {
            continue;
        }
        if let Some(proof) = result? {
            return Ok((query.checked, proof));
        }
    }
    unreachable!("the full search returns a proof or an error")
}

fn check_adaptive(query: &SatQuery<'_>, spent: std::time::Duration) -> Result<(), SearchError> {
    // Active slots are a prefix. Prefer a shorter proof so extra capacity does
    // not introduce speculative intermediate formulas when a direct proof fits.
    let timeout = std::time::Duration::from_millis(u64::from(query.limits.timeout_ms.unwrap()));
    let started = std::time::Instant::now();
    for allowed in 0..=query.slots.len() {
        let Some(remaining) = timeout.checked_sub(spent + started.elapsed()) else {
            return Err(SearchError::Timeout {
                reason: "adaptive search exhausted its solver budget".into(),
            });
        };
        let mut params = Params::new();
        params.set_u32("timeout", remaining.as_millis().max(1) as u32);
        query.solver.set_params(&params);
        let status = if let Some(next) = query.slots.get(allowed) {
            query.solver.check_assumptions(&[next.active.not()])
        } else {
            query.solver.check()
        };
        if status != SatResult::Unsat {
            return check_status(status, query.solver.get_reason_unknown(), query.limits);
        }
    }
    Err(SearchError::NoProofWithinBounds(query.limits))
}

type Evidence = (ProofInput, BTreeSet<usize>);

impl SatQuery<'_> {
    fn try_axiom_chains(&self) -> Result<bool, SearchError> {
        let budget =
            std::time::Duration::from_millis(u64::from(self.limits.timeout_ms.unwrap()) / 2);
        let started = std::time::Instant::now();
        let mut candidates = BTreeMap::<usize, Vec<usize>>::new();
        for (i, input) in self.inputs.iter().enumerate() {
            if let InputOrigin::Axiom(instance) = &input.origin
                && instance.depth() <= self.slots.len()
            {
                candidates.entry(instance.depth()).or_default().push(i);
            }
        }
        let mut result = Ok(false);
        for (depth, leaves) in candidates {
            for assoc in [false, true] {
                let end = depth + usize::from(assoc);
                if end > self.slots.len() || (assoc && !self.enabled_rules.contains(Assoc)) {
                    continue;
                }

                let mut params = Params::new();
                let Some(remaining) = budget.checked_sub(started.elapsed()) else {
                    return Err(SearchError::Timeout {
                        reason: "direct axiom search exhausted its solver budget".into(),
                    });
                };
                params.set_u32("timeout", remaining.as_millis().clamp(1, 3500) as u32);
                self.solver.set_params(&params);
                self.solver.push();
                for i in 0..end {
                    self.solver.assert(self.rule(
                        i,
                        if assoc && i == 0 {
                            Assoc
                        } else {
                            UniversalElimination
                        },
                    ));
                    let picks = self.routing.picks(Some((i, 0)));
                    if i + 1 < end {
                        self.solver.assert(&picks[&SourceIndex::Slot(i + 1)]);
                    } else {
                        self.solver.assert(Bool::or(
                            &leaves
                                .iter()
                                .map(|&j| picks[&SourceIndex::Leaf(j)].clone())
                                .collect::<Vec<_>>(),
                        ));
                    }
                }
                self.solver
                    .assert(&self.routing.picks(None)[&SourceIndex::Slot(0)]);
                if let Some(next) = self.slots.get(end) {
                    self.solver.assert(next.active.not());
                }
                match self.solver.check() {
                    SatResult::Sat => return Ok(true),
                    SatResult::Unsat => (),
                    SatResult::Unknown => {
                        result = check_status(
                            SatResult::Unknown,
                            self.solver.get_reason_unknown(),
                            self.limits,
                        )
                        .map(|()| false)
                    }
                }
                self.solver.pop(1);
            }
        }
        result
    }

    fn replay(
        &self,
        rule: ProofRule,
        conclusion: &Expr<()>,
        premises: Vec<Evidence>,
        ids: &BTreeMap<usize, AssumptionId>,
        model: &z3::Model,
    ) -> Result<(NaturalDeductionProof, BTreeSet<usize>), SearchError> {
        if rule == EqualityReflexivity {
            let RawExpr::CmpChain(chain) = &conclusion.raw else {
                return Err(invalid("expected equality"));
            };
            if !premises.is_empty()
                || !matches!(chain.assertions.as_slice(),[(crate::Cmp::Eq,right)] if right==&chain.start)
            {
                return Err(invalid("invalid reflexivity"));
            }
            return Ok((NaturalDeductionProof::EqualityReflexivity, BTreeSet::new()));
        }
        let mut deps = BTreeSet::new();
        let mut discharge = |set: BTreeSet<usize>,
                             operand: &Expr<()>|
         -> Result<BTreeMap<AssumptionId, Expr<()>>, SearchError> {
            let mut removed = BTreeMap::new();
            for a in set {
                if let Some(tree) = &self.assumptions[a]
                    && self
                        .codec
                        .surface(&tree.read(model, &self.syntax, &self.codec)?)?
                        == *operand
                {
                    removed.insert(ids[&a], operand.clone());
                } else {
                    deps.insert(a);
                }
            }
            Ok(removed)
        };
        let mut premises = premises.into_iter();
        let (first, first_set) = premises
            .next()
            .ok_or_else(|| invalid("inference without premises"))?;
        let proof = match rule {
            ImplicationIntroduction if premises.len() == 0 => {
                let (left, right) =
                    operands(conclusion).ok_or_else(|| invalid("expected implication"))?;
                if first.conclusion() != right {
                    return Err(invalid("incorrect consequent"));
                }
                let discharged_formulas = discharge(first_set, left)?;
                NaturalDeductionProof::ImplicationIntroduction {
                    premise: first,
                    discharged: discharged_formulas.keys().copied().collect(),
                    discharged_formulas,
                }
            }
            ImplicationElimination if premises.len() == 1 => {
                let (second, other) = premises.next().unwrap();
                let (left, right) = operands(first.conclusion())
                    .ok_or_else(|| invalid("expected implication major"))?;
                if second.conclusion() != left || conclusion != right {
                    return Err(invalid("incorrect modus ponens operands"));
                }
                deps.extend(first_set);
                deps.extend(other);
                NaturalDeductionProof::ImplicationElimination {
                    implication: first,
                    antecedent: second,
                }
            }
            AndIntroduction => {
                let mut inputs = Vec::new();
                for (input, set) in std::iter::once((first, first_set)).chain(premises) {
                    deps.extend(set);
                    inputs.push(input);
                }
                let args = inputs.iter().map(|p| p.conclusion().clone()).collect();
                if conclusion.raw != RawExpr::Finop(Finop::And, args) {
                    return Err(invalid("incorrect conjunction operands"));
                }
                NaturalDeductionProof::ConjunctionIntroduction { premises: inputs }
            }
            AndElimination | OrIntroduction if premises.len() == 0 => {
                let (compound, part, op) = if rule == AndElimination {
                    (first.conclusion(), conclusion, Finop::And)
                } else {
                    (conclusion, first.conclusion(), Finop::Or)
                };
                let RawExpr::Finop(actual, args) = &compound.raw else {
                    return Err(invalid("expected connective"));
                };
                let operand = args
                    .iter()
                    .position(|arg| arg == part)
                    .filter(|_| *actual == op)
                    .ok_or_else(|| invalid("missing immediate operand"))?;
                deps.extend(first_set);
                if rule == AndElimination {
                    NaturalDeductionProof::ConjunctionElimination {
                        premise: first,
                        operand,
                    }
                } else {
                    NaturalDeductionProof::DisjunctionIntroduction {
                        premise: first,
                        operand,
                    }
                }
            }
            OrElimination => {
                let RawExpr::Finop(Finop::Or, args) = &first.conclusion().raw else {
                    return Err(invalid("expected disjunction major"));
                };
                if args.is_empty() || args.len() != premises.len() {
                    return Err(invalid("incorrect number of cases"));
                }
                let mut cases = Vec::new();
                for ((premise, set), operand) in premises.zip(args) {
                    if premise.conclusion() != conclusion {
                        return Err(invalid("incorrect case conclusion"));
                    }
                    let discharged_formulas = discharge(set, operand)?;
                    cases.push(DisjunctionCase {
                        premise,
                        discharged: discharged_formulas.keys().copied().collect(),
                        discharged_formulas,
                    });
                }
                deps.extend(first_set);
                NaturalDeductionProof::DisjunctionElimination {
                    disjunction: first,
                    cases,
                }
            }
            _ => return Err(invalid("invalid rule or arity")),
        };
        Ok((proof, deps))
    }
    fn selected_formula(&self, model: &z3::Model, pos: Position) -> Result<Datatype, SearchError> {
        self.source(self.routing.selected(model, pos)?)
            .ok_or_else(|| invalid("missing formula"))?
            .read(model, &self.syntax, &self.codec)
    }
    fn decode(&self, model: &z3::Model) -> Result<Derivation, SearchError> {
        let bits = |row: &[Bool]| {
            row.iter()
                .enumerate()
                .filter_map(|(i, b)| truth(model, b).then_some(i))
                .collect::<BTreeSet<_>>()
        };
        let mut derived: Vec<Option<Evidence>> = vec![None; self.slots.len()];
        let mut ids: BTreeMap<usize, AssumptionId> =
            self.ambient.iter().copied().enumerate().collect();
        let owners = self.decode_owners(model)?;
        // Recheck generated formulas in the ambient environment extended with the
        // model's local declarations. The public context is never modified.
        let mut types = self.context.types.clone();
        for (decl, owner) in owners.iter().enumerate() {
            if let Some((i, rule)) = owner {
                let nonce = if *rule == UniversalIntroduction {
                    decl
                } else {
                    *i
                };
                let domain = self.slots[decl].ty.read(model, &self.syntax, &self.codec)?;
                types.types.insert(
                    self.codec.nonce_name(nonce)?.clone(),
                    self.codec.surface_type(&domain)?,
                );
            }
        }
        let check_formula = |formula: &Expr<()>| {
            crate::type_resolver::analyze_formula(&types, formula)
                .map(|_| ())
                .map_err(|e| invalid(&format!("ill-typed proof formula: {e}")))
        };

        let mut judgment_variables = BTreeSet::new();
        let mut shape_sources = BTreeSet::new();
        let mut axiom_variables = BTreeSet::new();
        let mut evidence = |position: Position,
                            derived: &[Option<Evidence>],
                            ids: &mut BTreeMap<usize, AssumptionId>|
         -> Result<Evidence, SearchError> {
            match self.routing.selected(model, position)? {
                SourceIndex::Slot(i) => derived[i]
                    .clone()
                    .ok_or_else(|| invalid("missing premise slot")),
                SourceIndex::Leaf(i) => {
                    let leaf = &self.inputs[i];
                    let value = leaf
                        .formula
                        .as_ref()
                        .ok_or_else(|| invalid("ineligible source"))?
                        .read(model, &self.syntax, &self.codec)?;
                    let meaning = self.codec.surface(&value)?;
                    let input = if let InputOrigin::Context(premise) = &leaf.origin {
                        let input = super::super::proof::view_input(self.context, premise);
                        let original = if let Some(source) = &leaf.symmetry_source {
                            if self.codec.reversed_equality(source)?.as_ref() != Some(&value) {
                                return Err(invalid("incorrect equality symmetry"));
                            }
                            self.codec.surface(source)?
                        } else {
                            meaning.clone()
                        };
                        let input = if input.conclusion() == &original {
                            input
                        } else {
                            ProofInput::local(
                                original,
                                NaturalDeductionProof::Reuse {
                                    premise: input,
                                    kind: ReuseKind::Resolved,
                                },
                            )
                        };
                        if leaf.symmetry_source.is_some() {
                            ProofInput::local(
                                meaning,
                                NaturalDeductionProof::EqualitySymmetry { premise: input },
                            )
                        } else {
                            input
                        }
                    } else if let InputOrigin::Axiom(instance) = &leaf.origin {
                        let formula = instance.replay(self.context, &meaning)?;
                        axiom_variables.extend(formula.free_variables().iter().cloned());
                        shape_sources.extend(instance.shape_sources.iter().copied());
                        for id in &instance.shape_sources {
                            axiom_variables.extend(
                                self.context
                                    .derivation(*id)
                                    .expect("visible shape source")
                                    .required_variables
                                    .iter()
                                    .cloned(),
                            );
                        }
                        ProofInput::local(
                            meaning,
                            NaturalDeductionProof::Axiom {
                                name: instance.name(),
                            },
                        )
                    } else {
                        check_formula(&meaning)?;
                        let a = *leaf.dependencies.first().unwrap();
                        let id = *ids
                            .entry(a)
                            .or_insert_with(|| AssumptionId(super::super::context::fresh()));
                        ProofInput::local(
                            meaning,
                            NaturalDeductionProof::Assumption { assumption: id },
                        )
                    };
                    Ok((input, leaf.dependencies.clone()))
                }
                SourceIndex::Judgment(_) => Err(invalid("unexpected judgment source")),
            }
        };
        for (i, slot) in self.slots.iter().enumerate().rev() {
            if !truth(model, &slot.active) {
                continue;
            }
            if truth(model, &slot.variable) || truth(model, &slot.case) {
                let mut deps = BTreeSet::new();
                if truth(model, &slot.case) {
                    let a = self.declaration_start + 2 * i;
                    deps.insert(a);
                    let id = *ids
                        .entry(a)
                        .or_insert_with(|| AssumptionId(super::super::context::fresh()));
                    let formula = self.codec.surface(&slot.output.read(
                        model,
                        &self.syntax,
                        &self.codec,
                    )?)?;
                    derived[i] = Some((
                        ProofInput::local(
                            formula,
                            NaturalDeductionProof::Assumption { assumption: id },
                        ),
                        deps.clone(),
                    ));
                }
                if deps != bits(&slot.dependencies) {
                    return Err(invalid("declaration output dependency mismatch"));
                }
                continue;
            }
            let raw = slot.output.read(model, &self.syntax, &self.codec)?;
            let conclusion = self.codec.surface(&raw)?;
            check_formula(&conclusion)?;
            let rule = slot
                .rules
                .iter()
                .find(|(_, tag)| truth(model, tag))
                .map(|(r, _)| *r)
                .ok_or_else(|| invalid("missing rule"))?;
            if matches!(rule, UniversalIntroduction | ExistentialElimination) {
                let exists = rule == ExistentialElimination;
                let p = usize::from(exists);
                let SourceIndex::Slot(j) = self.routing.selected(model, Some((i, p)))? else {
                    return Err(invalid("invalid owner edge"));
                };
                if owners[j] != Some((i, rule)) {
                    return Err(invalid("wrong declaration owner"));
                }
                let (branch, deps) = evidence(Some((i, p + 1)), &derived, &mut ids)?;
                let branch_raw = self.selected_formula(model, Some((i, p + 1)))?;
                let major = if exists {
                    Some(evidence(Some((i, 0)), &derived, &mut ids)?)
                } else {
                    None
                };
                let (proof, deps) = self.replay_owner(
                    model,
                    i,
                    j,
                    rule,
                    &raw,
                    &conclusion,
                    branch_raw,
                    (branch, deps),
                    major,
                    &owners,
                    &mut ids,
                )?;
                if deps != bits(&slot.dependencies) {
                    return Err(invalid("owner dependency mismatch"));
                }
                derived[i] = Some((ProofInput::local(conclusion, proof), deps));
                continue;
            }
            if matches!(rule, UniversalElimination | ExistentialIntroduction) {
                if premise_width(self.limits) < 2
                    || (2..premise_width(self.limits)).any(|p| {
                        self.routing
                            .picks(Some((i, p)))
                            .values()
                            .any(|b| truth(model, b))
                    })
                {
                    return Err(invalid("incorrect instantiation arity"));
                }
                let (formula, mut deps) = evidence(Some((i, 0)), &derived, &mut ids)?;
                let major = self.selected_formula(model, Some((i, 0)))?;
                let source = self.routing.selected(model, Some((i, 1)))?;
                let (term, ty, judgment, required) =
                    self.read_judgment(model, source, &owners, &mut ids, &mut judgment_variables)?;
                deps.extend(required);
                let proof = quantifier::instantiated_proof(
                    &self.codec,
                    rule,
                    &raw,
                    &conclusion,
                    &major,
                    &term,
                    &ty,
                    formula,
                    judgment,
                )?;
                if deps != bits(&slot.dependencies) {
                    return Err(invalid("instantiation dependency mismatch"));
                }
                derived[i] = Some((ProofInput::local(conclusion, proof), deps));
                continue;
            }
            let mut premises = Vec::new();
            for p in 0..premise_width(self.limits) {
                let pos = Some((i, p));
                if self
                    .routing
                    .picks(pos)
                    .values()
                    .any(|pick| truth(model, pick))
                {
                    if premises.len() != p {
                        return Err(invalid("non-prefix premises"));
                    }
                    premises.push(evidence(pos, &derived, &mut ids)?);
                }
            }
            let (proof, deps) = if matches!(rule, Assoc | Comm) {
                let [(premise, deps)]: [Evidence; 1] = premises
                    .try_into()
                    .map_err(|_| invalid("reordering requires one formula premise"))?;
                let source = self.selected_formula(model, Some((i, 0)))?;
                let proof = if rule == Comm {
                    comm::check(&self.syntax, &self.codec, &source, &raw)?;
                    NaturalDeductionProof::Comm { premise }
                } else {
                    assoc::check(&self.syntax, &self.codec, &source, &raw)?;
                    NaturalDeductionProof::Assoc { premise }
                };
                (proof, deps)
            } else if rule == Subst {
                let [(equality, mut deps), (source, other)]: [Evidence; 2] = premises
                    .try_into()
                    .map_err(|_| invalid("subst requires two formula premises"))?;
                let eq = self.selected_formula(model, Some((i, 0)))?;
                let from = self.selected_formula(model, Some((i, 1)))?;
                let witness = subst::Rewrite::new(&self.syntax, &self.codec, &eq)?;
                let paths = witness.paths(&from, &raw)?;
                witness.check(&from, &raw, &paths)?;
                deps.extend(other);
                (
                    NaturalDeductionProof::Subst {
                        equality,
                        source,
                        paths,
                    },
                    deps,
                )
            } else {
                self.replay(rule, &conclusion, premises, &ids, model)?
            };
            if deps != bits(&slot.dependencies) {
                return Err(invalid("inference dependency mismatch"));
            }
            derived[i] = Some((ProofInput::local(conclusion, proof), deps));
        }
        let (input, deps) = evidence(None, &derived, &mut ids)?;
        if input.conclusion() != &self.codec.surface(&self.target)?
            || deps != bits(&self.root_dependencies)
            || deps.iter().any(|&a| a >= self.ambient.len())
            || self
                .limits
                .max_root_dependencies
                .is_some_and(|b| deps.len() > b)
        {
            return Err(invalid(
                "root conclusion or dependencies disagree with replay",
            ));
        }
        judgment_variables.extend(axiom_variables);
        let mut derivation = finish_derivation(
            self.context,
            &self.checked,
            input,
            &self.ambient,
            &deps,
            judgment_variables,
        );
        derivation.side_condition_premises.extend(shape_sources);
        Ok(derivation)
    }
}

#[cfg(test)]
mod tests;
#[cfg(test)]
pub(super) use tests::{check_assoc, check_comm};
