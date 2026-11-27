//! Standalone bounded conjunction and disjunction introduction/elimination,
//! and implication introduction/elimination with exact
//! assumption dependencies. The budget counts distinct
//! reachable non-leaf proof values, numbered in canonical BFS order. Context facts
//! stay leaves, and finding a proof never commits it to the context.
use super::*;
mod quantifier;
use crate::smt_dt::{
    self, AssumptionRef, ExprDatatype, ProofDatatype, ProofNode, ProofRule, at_most,
};
use crate::timing::Timings;
use std::{cell::Cell, fmt};
use z3::{
    Params, SatResult, Solver,
    ast::{Ast, Bool, Datatype},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SearchLimits {
    /// Maximum distinct reachable non-leaf proof values. Shared subproofs count once.
    pub max_rule_slots: usize,
    /// Maximum premises at an inference; list cells do not consume slots.
    pub max_premises: usize,
    /// Maximum operands of any encoded Plus, Times, And, or Or at every depth.
    pub max_finop_arity: usize,
    /// Enables typed quantifier rules with independently bounded output groups.
    pub expressions: Option<ExpressionLimits>,
    /// Maximum true ambient dependency bits at the root; None is unrestricted.
    pub max_root_dependencies: Option<usize>,
    /// None is unlimited. Some(0) is rejected to avoid Z3's unlimited-zero policy.
    pub timeout_ms: Option<u32>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExpressionLimits {
    pub formula: usize,
    pub term: usize,
    pub ty: usize,
}
#[derive(Debug)]
pub enum SearchError {
    InvalidConclusion(crate::type_resolver::TypeError),
    Encoding(smt_dt::Error),
    InvalidOptions(&'static str),
    NoProofWithinBounds(SearchLimits),
    Timeout { reason: String },
    Unknown { reason: String },
    InvalidModel(String),
}
impl fmt::Display for SearchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidConclusion(e) => write!(f, "invalid conclusion: {e}"),
            Self::Encoding(e) => e.fmt(f),
            Self::InvalidOptions(s) => write!(f, "invalid search options: {s}"),
            Self::NoProofWithinBounds(l) => {
                write!(
                    f,
                    "no proof within encoding and budget ({} rule slots, {} premises, finop arity {}, root dependencies {}",
                    l.max_rule_slots,
                    l.max_premises,
                    l.max_finop_arity,
                    l.max_root_dependencies
                        .map(|n| n.to_string())
                        .unwrap_or_else(|| "unbounded".into()),
                )?;
                if let Some(bounds) = l.expressions {
                    write!(
                        f,
                        ", expression slots {} formula, {} term, {} type",
                        bounds.formula, bounds.term, bounds.ty
                    )?;
                }
                write!(f, ")")
            }
            Self::Timeout { reason } => write!(f, "proof search timed out: {reason}"),
            Self::Unknown { reason } => write!(f, "proof search returned unknown: {reason}"),
            Self::InvalidModel(s) => write!(f, "invalid proof model: {s}"),
        }
    }
}
impl std::error::Error for SearchError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::InvalidConclusion(e) => Some(e),
            Self::Encoding(e) => Some(e),
            _ => None,
        }
    }
}
impl From<smt_dt::Error> for SearchError {
    fn from(value: smt_dt::Error) -> Self {
        Self::Encoding(value)
    }
}
fn model_error(e: smt_dt::Error) -> SearchError {
    SearchError::InvalidModel(e.to_string())
}
fn check_status(
    result: SatResult,
    reason: Option<String>,
    limits: SearchLimits,
) -> Result<(), SearchError> {
    match result {
        SatResult::Sat => Ok(()),
        SatResult::Unsat => Err(SearchError::NoProofWithinBounds(limits)),
        SatResult::Unknown => {
            let reason = reason.unwrap_or_else(|| "no diagnostic supplied".into());
            if reason.to_ascii_lowercase().contains("timeout") {
                Err(SearchError::Timeout { reason })
            } else {
                Err(SearchError::Unknown { reason })
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Source {
    Assumption(AssumptionRef),
    Established(u64),
}
struct Leaf {
    value: Datatype,
    source: Source,
    premise: Option<Premise>,
    dependencies: BTreeSet<usize>,
}
struct Query<'a> {
    context: &'a ProofContext,
    checked: CheckedFormula,
    limits: SearchLimits,
    expressions: ExprDatatype,
    proofs: ProofDatatype,
    solver: Solver,
    root: Datatype,
    target: Datatype,
    leaves: Vec<Leaf>,
    ambient: Vec<AssumptionId>,
    assumption_formulas: Vec<Datatype>,
    slots: Vec<Datatype>,
    dependencies: Vec<Vec<Bool>>,
    root_dependencies: Vec<Bool>,
    judgments: Vec<quantifier::Judgment>,
    quantified_rules: Vec<Bool>,
}
impl<'a> Query<'a> {
    fn new(
        context: &'a ProofContext,
        conclusion: &Expr<()>,
        interpreter: &impl FormulaInterpreter,
        limits: SearchLimits,
    ) -> Result<Self, SearchError> {
        // Codecs have independent intern tables, so each search needs its own
        // namespace in the shared thread-local Z3 context. A per-thread counter
        // also keeps test-thread scheduling from changing solver symbol names.
        thread_local! { static NEXT_QUERY: Cell<u64> = const { Cell::new(0) }; }
        let id = NEXT_QUERY.with(|next| {
            let id = next.get();
            next.set(
                id.checked_add(1)
                    .expect("query namespace counter exhausted"),
            );
            id
        });
        let namespace = format!("nd_search_{id}");
        Self::build(context, conclusion, interpreter, limits, &namespace)
    }
    fn build(
        context: &'a ProofContext,
        conclusion: &Expr<()>,
        interpreter: &impl FormulaInterpreter,
        limits: SearchLimits,
        namespace: &str,
    ) -> Result<Self, SearchError> {
        if limits.timeout_ms == Some(0) {
            return Err(SearchError::InvalidOptions(
                "zero timeout means unlimited in Z3; use None",
            ));
        }
        let temporary_count = limits
            .max_rule_slots
            .checked_mul(
                limits
                    .max_finop_arity
                    .min(limits.max_premises.saturating_sub(1))
                    .max(1),
            )
            .ok_or(SearchError::InvalidOptions(
                "temporary assumption capacity overflow",
            ))?;
        let checked = interpreter
            .check(context, conclusion)
            .map_err(SearchError::InvalidConclusion)?;
        let expression_namespace = format!("{namespace}.expr");
        let mut expressions = if limits.expressions.is_some() {
            ExprDatatype::scoped(&expression_namespace, limits.max_finop_arity)
        } else {
            ExprDatatype::with_max_finop_arity(&expression_namespace, limits.max_finop_arity)
        };
        // Generated predicates may use any existing parameter, including names
        // absent from the requested conclusion and currently established facts.
        let mut parameters = context.types.types.keys().cloned().collect::<Vec<_>>();
        parameters.sort();
        for variable in parameters {
            expressions.encode(&Expr::<()>::new(RawExpr::Variable(variable)))?;
        }
        let proofs = ProofDatatype::new(&format!("{namespace}.proof"), &expressions);
        let target = expressions.encode_checked(checked.analyzed())?;
        let ambient = context.assumptions.keys().copied().collect::<Vec<_>>();
        let indices = ambient
            .iter()
            .enumerate()
            .map(|(i, id)| (*id, i))
            .collect::<BTreeMap<_, _>>();
        let occupied = context.types.types.keys().cloned().collect();
        let mut assumption_formulas = Vec::new();
        for id in &ambient {
            let formula = crate::type_resolver::avoid_bound_collisions(
                context.assumptions[id].formula.analyzed(),
                &occupied,
            );
            assumption_formulas.push(expressions.encode_checked(&formula)?);
        }
        let mut leaves = Vec::new();
        for fact in context.facts() {
            for derivation in fact.derivations() {
                let premise = Premise {
                    fact: fact.id(),
                    derivation: derivation.id,
                    assumption: match derivation.proof {
                        NaturalDeductionProof::Assumption { assumption } => Some(assumption),
                        _ => None,
                    },
                    expression: fact.formula().written().clone(),
                    alternative: None,
                    conjunct: 0,
                };
                let meaning = context
                    .analyzed_view(&premise)
                    .expect("checked contextual source");
                let formula = expressions.encode_checked(&meaning)?;
                let source = if let Some(id) = premise.assumption {
                    Source::Assumption(AssumptionRef::Ambient(indices[&id] as u64))
                } else {
                    Source::Established(leaves.len() as u64)
                };
                let value = match source {
                    Source::Assumption(a) => proofs.assumption(&formula, a, &expressions)?,
                    Source::Established(i) => proofs.established(&formula, i, &expressions)?,
                };
                leaves.push(Leaf {
                    value,
                    source,
                    premise: Some(premise),
                    dependencies: derivation
                        .assumptions
                        .iter()
                        .map(|id| indices[id])
                        .collect(),
                });
            }
        }
        for i in 0..temporary_count {
            let formula = expressions.constant(format!("{namespace}.temporary_formula_{i}"));
            assumption_formulas.push(formula.clone());
            let source = AssumptionRef::Temporary(i as u64);
            leaves.push(Leaf {
                value: proofs.assumption(&formula, source, &expressions)?,
                source: Source::Assumption(source),
                premise: None,
                dependencies: BTreeSet::from([ambient.len() + i]),
            });
        }
        let judgments = if let Some(bounds) = limits.expressions {
            quantifier::judgments(
                context,
                &checked,
                &mut expressions,
                &proofs,
                bounds,
                &indices,
                namespace,
            )?
        } else {
            Vec::new()
        };
        let solver = if limits.expressions.is_some() {
            z3::Tactic::new("simplify")
                .and_then(&z3::Tactic::new("propagate-values"))
                .and_then(&z3::Tactic::new("solve-eqs"))
                .and_then(&z3::Tactic::new("smt"))
                .solver()
        } else {
            Solver::new_for_logic("QF_DT")
                .ok_or(SearchError::InvalidOptions("QF_DT solver unavailable"))?
        };
        if let Some(timeout) = limits.timeout_ms {
            let mut params = Params::new();
            params.set_u32("timeout", timeout);
            solver.set_params(&params);
        }
        let root = proofs.constant(format!("{namespace}.root"));
        let slots = (0..limits.max_rule_slots)
            .map(|i| proofs.constant(format!("{namespace}.slot_{i}")))
            .collect::<Vec<_>>();
        let quantified_rules;
        let leaf_values;
        if let Some(bounds) = limits.expressions {
            let traversal =
                smt_dt::bounded::Traversal::new(&expressions, &format!("{namespace}.terms"));
            let target_group = traversal
                .concrete(&target, bounds.formula)
                .ok_or(SearchError::NoProofWithinBounds(limits))?;
            let (rules, allowed_leaves) = quantifier::constraints(
                &solver,
                &expressions,
                &proofs,
                &traversal,
                &target,
                &target_group,
                &slots,
                &leaves,
                &judgments,
                bounds.formula,
                limits.max_premises,
            )?;
            quantified_rules = rules;
            leaf_values = allowed_leaves;
            solver.assert(proofs.is_judgment(&root)?.not());
        } else {
            quantified_rules = Vec::new();
            leaf_values = leaves.iter().map(|l| l.value.clone()).collect::<Vec<_>>();
        }
        // Assert the ground target first. Besides constraining search immediately,
        // this lets Z3's benchmark printer declare the expression datatypes before
        // the proof datatypes that refer to them.
        solver.assert(target.eq(proofs.conclusion(&root)?));
        solver.assert(proofs.bounded_structure(
            &root,
            &slots,
            &leaf_values,
            limits.max_premises,
        )?);
        solver.assert(proofs.rule_constraints_with(
            &expressions,
            &slots,
            limits.max_premises,
            &quantified_rules,
        )?);
        let dependencies = slots
            .iter()
            .map(|_| {
                assumption_formulas
                    .iter()
                    .map(|_| Bool::fresh_const("proof_depends"))
                    .collect()
            })
            .collect();
        let root_dependencies = assumption_formulas
            .iter()
            .map(|_| Bool::fresh_const("root_depends"))
            .collect();
        let query = Self {
            context,
            checked,
            limits,
            expressions,
            proofs,
            solver,
            root,
            target,
            leaves,
            ambient,
            assumption_formulas,
            slots,
            dependencies,
            root_dependencies,
            judgments,
            quantified_rules,
        };
        query.solver.assert(query.dependency_constraints()?);
        Ok(query)
    }
    fn dependency(&self, value: &Datatype, assumption: usize) -> Result<Bool, SearchError> {
        let mut choices = self
            .leaves
            .iter()
            .filter(|l| l.dependencies.contains(&assumption))
            .map(|l| value.eq(&l.value))
            .collect::<Vec<_>>();
        choices.extend(
            self.judgments
                .iter()
                .filter(|j| j.dependencies.contains(&assumption))
                .map(|j| value.eq(&j.value)),
        );
        for (slot, bits) in self.slots.iter().zip(&self.dependencies) {
            choices.push(Bool::and(&[
                value.eq(slot),
                self.proofs.is_inference(slot)?,
                bits[assumption].clone(),
            ]));
        }
        Ok(Bool::or(&choices))
    }
    fn dependency_constraints(&self) -> Result<Bool, SearchError> {
        let mut constraints = Vec::new();
        for (i, slot) in self.slots.iter().enumerate() {
            for bit in &self.dependencies[i] {
                constraints.push(self.proofs.is_unused(slot)?.implies(bit.not()));
            }
            for (shape, premises) in self.proofs.premise_cases(slot, self.limits.max_premises)? {
                let mut union_rules =
                    vec![
                        self.proofs
                            .and_introduction(&self.expressions, &premises, slot)?,
                    ];
                if premises.len() == 2 {
                    union_rules.push(self.proofs.implication_elimination(
                        &self.expressions,
                        &premises[0],
                        &premises[1],
                        slot,
                    )?);
                }
                let propositional_union = Bool::and(&[shape.clone(), Bool::or(&union_rules)]);
                let union_case = if premises.len() == 2 {
                    self.quantified_rules
                        .get(i)
                        .map_or(propositional_union.clone(), |rule| {
                            Bool::or(&[propositional_union, rule.clone()])
                        })
                } else {
                    propositional_union
                };
                for a in 0..self.assumption_formulas.len() {
                    let child_bits = premises
                        .iter()
                        .map(|p| self.dependency(p, a))
                        .collect::<Result<Vec<_>, _>>()?;
                    constraints.push(
                        union_case.implies(self.dependencies[i][a].eq(Bool::or(&child_bits))),
                    );
                }
                if premises.len() >= 2 {
                    let case = Bool::and(&[
                        shape.clone(),
                        self.proofs.or_elimination(
                            &self.expressions,
                            &premises[0],
                            &premises[1..],
                            slot,
                        )?,
                    ]);
                    let operands = self
                        .expressions
                        .finop_choices(&self.proofs.conclusion(&premises[0])?, Finop::Or)?;
                    for (a, formula) in self.assumption_formulas.iter().enumerate() {
                        let mut bits = vec![self.dependency(&premises[0], a)?];
                        for (premise, (_, operand)) in premises[1..].iter().zip(&operands) {
                            bits.push(Bool::and(&[
                                self.dependency(premise, a)?,
                                formula.eq(operand).not(),
                            ]));
                        }
                        constraints.push(case.implies(self.dependencies[i][a].eq(Bool::or(&bits))));
                    }
                }
                if premises.len() == 1 {
                    let copy_case = Bool::and(&[
                        shape.clone(),
                        Bool::or(&[
                            self.proofs
                                .and_elimination(&self.expressions, &premises[0], slot)?,
                            self.proofs
                                .or_introduction(&self.expressions, &premises[0], slot)?,
                        ]),
                    ]);
                    for a in 0..self.assumption_formulas.len() {
                        constraints.push(copy_case.implies(
                            self.dependencies[i][a].eq(self.dependency(&premises[0], a)?),
                        ));
                    }
                    let implication_case = Bool::and(&[
                        shape,
                        self.proofs.implication_introduction(
                            &self.expressions,
                            &premises[0],
                            slot,
                        )?,
                    ]);
                    let antecedent = self
                        .expressions
                        .antecedent(&self.proofs.conclusion(slot)?)?;
                    for (a, formula) in self.assumption_formulas.iter().enumerate() {
                        let bit = Bool::and(&[
                            self.dependency(&premises[0], a)?,
                            formula.eq(&antecedent).not(),
                        ]);
                        constraints.push(implication_case.implies(self.dependencies[i][a].eq(bit)));
                    }
                }
            }
        }
        for (a, bit) in self.root_dependencies.iter().enumerate() {
            constraints.push(bit.eq(self.dependency(&self.root, a)?));
            if a >= self.ambient.len() {
                constraints.push(bit.not());
            }
        }
        if let Some(bound) = self.limits.max_root_dependencies {
            constraints.push(at_most(
                &self.root_dependencies[..self.ambient.len()],
                bound,
            ));
        }
        Ok(Bool::and(&constraints))
    }
    fn decode(&self, model: &z3::Model) -> Result<Derivation, SearchError> {
        for assertion in self.solver.get_assertions() {
            if model.eval(&assertion, true).and_then(|b| b.as_bool()) != Some(true) {
                return Err(SearchError::InvalidModel(
                    "model does not satisfy proof query".into(),
                ));
            }
        }
        let mut decoder = Decoder::new(self, model)?;
        let root = decoder.evaluate(&self.root)?;
        if self.proofs.conclusion(&root)?.simplify() != self.target {
            return Err(SearchError::InvalidModel(
                "root conclusion differs from requested formula".into(),
            ));
        }
        let (input, dependencies) = decoder.decode_value(&root, self.limits.max_rule_slots)?;
        let model_dependencies = decoder.read_bits(&self.root_dependencies)?;
        if dependencies != model_dependencies
            || dependencies.iter().any(|a| *a >= self.ambient.len())
        {
            return Err(SearchError::InvalidModel(
                "root dependency mismatch or escaping temporary assumption".into(),
            ));
        }
        if self
            .limits
            .max_root_dependencies
            .is_some_and(|bound| dependencies.len() > bound)
        {
            return Err(SearchError::InvalidModel(
                "root dependency bound exceeded".into(),
            ));
        }
        let mut proof = match input {
            ProofInput::Context(premise) => NaturalDeductionProof::Reuse {
                premise: ProofInput::Context(premise),
                kind: ReuseKind::Resolved,
            },
            ProofInput::Local { proof, .. } => *proof,
        };
        if let NaturalDeductionProof::Reuse {
            premise: ProofInput::Context(p),
            kind,
        } = &mut proof
        {
            *kind = if p.expression == *self.checked.written() {
                ReuseKind::Literal
            } else {
                ReuseKind::Resolved
            };
        }
        let mut derivation = super::proof::derived(self.context, proof);
        derivation.assumptions = model_dependencies
            .iter()
            .map(|a| self.ambient[*a])
            .collect();
        derivation
            .required_variables
            .extend(decoder.judgment_variables);
        self.context
            .refresh_scopes(&mut derivation, self.checked.free_variables());
        Ok(derivation)
    }
}

struct Decoder<'a, 'c> {
    query: &'a Query<'c>,
    model: &'a z3::Model,
    temporary_ids: BTreeMap<usize, AssumptionId>,
    slot_values: Vec<Datatype>,
    judgment_variables: BTreeSet<Variable>,
}
impl<'a, 'c> Decoder<'a, 'c> {
    fn new(query: &'a Query<'c>, model: &'a z3::Model) -> Result<Self, SearchError> {
        let slot_values = query
            .slots
            .iter()
            .map(|v| {
                model
                    .eval(v, true)
                    .ok_or_else(|| SearchError::InvalidModel("slot was not evaluated".into()))
            })
            .collect::<Result<_, _>>()?;
        Ok(Self {
            query,
            model,
            temporary_ids: BTreeMap::new(),
            slot_values,
            judgment_variables: BTreeSet::new(),
        })
    }
    fn evaluate(&self, value: &Datatype) -> Result<Datatype, SearchError> {
        self.model
            .eval(value, true)
            .ok_or_else(|| SearchError::InvalidModel("term was not evaluated".into()))
    }
    fn read_bits(&self, bits: &[Bool]) -> Result<BTreeSet<usize>, SearchError> {
        let mut set = BTreeSet::new();
        for (a, bit) in bits.iter().enumerate() {
            match self.model.eval(bit, true).and_then(|b| b.as_bool()) {
                Some(true) => {
                    set.insert(a);
                }
                Some(false) => (),
                None => {
                    return Err(SearchError::InvalidModel(
                        "dependency bit was not evaluated".into(),
                    ));
                }
            }
        }
        Ok(set)
    }
    fn assumption_id(&mut self, index: usize) -> AssumptionId {
        if index < self.query.ambient.len() {
            self.query.ambient[index]
        } else {
            *self
                .temporary_ids
                .entry(index)
                .or_insert_with(|| AssumptionId(super::context::fresh()))
        }
    }
    fn decode_value(
        &mut self,
        value: &Datatype,
        remaining: usize,
    ) -> Result<(ProofInput, BTreeSet<usize>), SearchError> {
        let node = self
            .query
            .proofs
            .inspect(value, &self.query.expressions)
            .map_err(model_error)?;
        let (formula, source) = match node {
            ProofNode::Judgment { term, ty } => {
                return quantifier::decode_judgment(self, value, &term, &ty);
            }
            ProofNode::Unused => return Err(SearchError::InvalidModel("unused proof node".into())),
            ProofNode::Assumption { conclusion, source } => {
                (conclusion, Source::Assumption(source))
            }
            ProofNode::Established { conclusion, source } => {
                (conclusion, Source::Established(source))
            }
            ProofNode::Inference {
                conclusion,
                rule,
                premises,
            } => {
                if remaining == 0 {
                    return Err(SearchError::InvalidModel(
                        "inference depth exceeds slot budget".into(),
                    ));
                }
                let children = self
                    .query
                    .proofs
                    .read_premises(&premises, self.query.limits.max_premises)
                    .map_err(model_error)?;
                if children.is_empty() {
                    return Err(SearchError::InvalidModel("empty inference".into()));
                }
                let mut inputs = Vec::new();
                let mut child_sets = Vec::new();
                for (position, child) in children.iter().enumerate() {
                    if self.query.expressions.is_scoped() {
                        let judgment = position == 1
                            && matches!(
                                rule,
                                ProofRule::UniversalElimination
                                    | ProofRule::ExistentialIntroduction
                            );
                        if self.query.proofs.is_judgment(child)?.simplify().as_bool()
                            != Some(judgment)
                        {
                            return Err(SearchError::InvalidModel(
                                "incorrect premise output".into(),
                            ));
                        }
                    }
                    let (input, set) = self.decode_value(child, remaining - 1)?;
                    inputs.push(input);
                    child_sets.push(set);
                }
                let meaning = self
                    .query
                    .expressions
                    .surface(&conclusion)
                    .map_err(model_error)?;
                if !self.query.expressions.is_scoped() {
                    self.query.context.check(&meaning).map_err(|e| {
                        SearchError::InvalidModel(format!("ill-typed inference conclusion: {e}"))
                    })?;
                }
                let mut dependencies = child_sets
                    .iter()
                    .flat_map(|s| s.iter().copied())
                    .collect::<BTreeSet<_>>();
                let proof = match rule {
                    ProofRule::UniversalElimination | ProofRule::ExistentialIntroduction => {
                        quantifier::replay(
                            self.query,
                            rule,
                            &conclusion,
                            &meaning,
                            &children,
                            inputs,
                        )?
                    }

                    ProofRule::AndIntroduction => {
                        if meaning
                            != Expr::new(RawExpr::Finop(
                                Finop::And,
                                inputs.iter().map(|p| p.conclusion().clone()).collect(),
                            ))
                        {
                            return Err(SearchError::InvalidModel(
                                "conjunction conclusion differs from premises".into(),
                            ));
                        }
                        NaturalDeductionProof::ConjunctionIntroduction { premises: inputs }
                    }
                    ProofRule::AndElimination => {
                        if inputs.len() != 1 {
                            return Err(SearchError::InvalidModel(
                                "conjunction elimination requires one premise".into(),
                            ));
                        }
                        let RawExpr::Finop(Finop::And, operands) = &inputs[0].conclusion().raw
                        else {
                            return Err(SearchError::InvalidModel(
                                "conjunction premise expected".into(),
                            ));
                        };
                        let operand =
                            operands.iter().position(|p| p == &meaning).ok_or_else(|| {
                                SearchError::InvalidModel(
                                    "conclusion is not an immediate conjunct".into(),
                                )
                            })?;
                        NaturalDeductionProof::ConjunctionElimination {
                            premise: inputs.remove(0),
                            operand,
                        }
                    }
                    ProofRule::OrIntroduction => {
                        if inputs.len() != 1 {
                            return Err(SearchError::InvalidModel(
                                "disjunction introduction requires one premise".into(),
                            ));
                        }
                        let RawExpr::Finop(Finop::Or, operands) = &meaning.raw else {
                            return Err(SearchError::InvalidModel(
                                "disjunction conclusion expected".into(),
                            ));
                        };
                        let operand = operands
                            .iter()
                            .position(|p| p == inputs[0].conclusion())
                            .ok_or_else(|| {
                                SearchError::InvalidModel(
                                    "premise is not an immediate disjunct".into(),
                                )
                            })?;
                        NaturalDeductionProof::DisjunctionIntroduction {
                            premise: inputs.remove(0),
                            operand,
                        }
                    }
                    ProofRule::OrElimination => {
                        let disjunction = inputs.remove(0);
                        let RawExpr::Finop(Finop::Or, operands) = &disjunction.conclusion().raw
                        else {
                            return Err(SearchError::InvalidModel(
                                "disjunction premise expected".into(),
                            ));
                        };
                        if operands.is_empty()
                            || operands.len() != inputs.len()
                            || inputs.iter().any(|p| p.conclusion() != &meaning)
                        {
                            return Err(SearchError::InvalidModel(
                                "disjunction cases do not match operands and conclusion".into(),
                            ));
                        }
                        dependencies = child_sets[0].clone();
                        let mut cases = Vec::new();
                        for ((premise, set), operand) in
                            inputs.into_iter().zip(&child_sets[1..]).zip(operands)
                        {
                            let mut discharged = BTreeSet::new();
                            let mut discharged_formulas = BTreeMap::new();
                            for &a in set {
                                let formula = self.evaluate(&self.query.assumption_formulas[a])?;
                                let formula = self
                                    .query
                                    .expressions
                                    .surface(&formula)
                                    .map_err(model_error)?;
                                if &formula == operand {
                                    let id = self.assumption_id(a);
                                    discharged.insert(id);
                                    discharged_formulas.insert(id, formula);
                                } else {
                                    dependencies.insert(a);
                                }
                            }
                            cases.push(DisjunctionCase {
                                premise,
                                discharged,
                                discharged_formulas,
                            });
                        }
                        NaturalDeductionProof::DisjunctionElimination { disjunction, cases }
                    }
                    ProofRule::ImplicationElimination => {
                        if inputs.len() != 2 {
                            return Err(SearchError::InvalidModel(
                                "implication elimination requires two premises".into(),
                            ));
                        }
                        let RawExpr::LogicChain(chain) = &inputs[0].conclusion().raw else {
                            return Err(SearchError::InvalidModel(
                                "implication premise expected".into(),
                            ));
                        };
                        let [(Logic::Imp, body)] = chain.assertions.as_slice() else {
                            return Err(SearchError::InvalidModel(
                                "single implication expected".into(),
                            ));
                        };
                        if &chain.start != inputs[1].conclusion() || body != &meaning {
                            return Err(SearchError::InvalidModel(
                                "implication elimination formulas do not match".into(),
                            ));
                        }
                        NaturalDeductionProof::ImplicationElimination {
                            implication: inputs.remove(0),
                            antecedent: inputs.remove(0),
                        }
                    }
                    ProofRule::ImplicationIntroduction => {
                        if inputs.len() != 1 {
                            return Err(SearchError::InvalidModel(
                                "implication introduction requires one premise".into(),
                            ));
                        }
                        let RawExpr::LogicChain(chain) = &meaning.raw else {
                            return Err(SearchError::InvalidModel(
                                "implication conclusion expected".into(),
                            ));
                        };
                        let [(Logic::Imp, body)] = chain.assertions.as_slice() else {
                            return Err(SearchError::InvalidModel(
                                "single implication expected".into(),
                            ));
                        };
                        if body != inputs[0].conclusion() {
                            return Err(SearchError::InvalidModel(
                                "implication consequent differs from premise".into(),
                            ));
                        }
                        let mut discharged = BTreeSet::new();
                        let mut discharged_formulas = BTreeMap::new();
                        let antecedent = self.query.expressions.antecedent(&conclusion)?;
                        for a in dependencies.clone() {
                            let formula = self.evaluate(&self.query.assumption_formulas[a])?;
                            if formula == antecedent.simplify() {
                                dependencies.remove(&a);
                                let id = self.assumption_id(a);
                                discharged.insert(id);
                                discharged_formulas.insert(
                                    id,
                                    self.query
                                        .expressions
                                        .surface(&formula)
                                        .map_err(model_error)?,
                                );
                            }
                        }
                        NaturalDeductionProof::ImplicationIntroduction {
                            premise: inputs.remove(0),
                            discharged,
                            discharged_formulas,
                        }
                    }
                };
                let slot = self
                    .slot_values
                    .iter()
                    .position(|v| v == value)
                    .ok_or_else(|| {
                        SearchError::InvalidModel("inference has no active slot".into())
                    })?;
                if self.read_bits(&self.query.dependencies[slot])? != dependencies {
                    return Err(SearchError::InvalidModel(
                        "inference dependency mismatch".into(),
                    ));
                }
                return Ok((ProofInput::local(meaning, proof), dependencies));
            }
        };
        let leaf = self
            .query
            .leaves
            .iter()
            .find(|l| l.source == source)
            .ok_or_else(|| SearchError::InvalidModel("unknown leaf source".into()))?;
        if self.evaluate(&leaf.value)? != *value {
            return Err(SearchError::InvalidModel(
                "leaf formula differs from registered source".into(),
            ));
        }
        let meaning = self
            .query
            .expressions
            .surface(&formula)
            .map_err(model_error)?;
        let dependencies = leaf.dependencies.clone();
        let input = if let Some(premise) = &leaf.premise {
            let mut input = super::proof::view_input(self.query.context, premise);
            if input.conclusion() != &meaning {
                input = ProofInput::local(
                    meaning,
                    NaturalDeductionProof::Reuse {
                        premise: input,
                        kind: ReuseKind::Resolved,
                    },
                );
            }
            input
        } else {
            if !self.query.expressions.is_scoped() {
                self.query.context.check(&meaning).map_err(|e| {
                    SearchError::InvalidModel(format!("invalid temporary formula: {e}"))
                })?;
            }
            let id = self.assumption_id(*dependencies.iter().next().unwrap());
            ProofInput::local(
                meaning,
                NaturalDeductionProof::Assumption { assumption: id },
            )
        };
        Ok((input, dependencies))
    }
}

/// Find one proof without changing the context. Accepted facts are leaves,
/// irrespective of how they were established. Temporary assumptions must be
/// discharged at the root. Returned dependencies are the exact model set, before
/// recording-time witness-discharge alternatives. The caller explicitly records it.
pub fn find_proof(
    context: &ProofContext,
    conclusion: &Expr<()>,
    interpreter: &impl FormulaInterpreter,
    limits: SearchLimits,
    timings: &Timings,
) -> Result<(CheckedFormula, Derivation), SearchError> {
    let _total = timings.scope("total_ms");
    let query = {
        let _query = timings.scope("query_ms");
        Query::new(context, conclusion, interpreter, limits)?
    };
    let status = timings.check(&query.solver, "z3_dt_ms");
    let reason = if status == SatResult::Unknown {
        query.solver.get_reason_unknown()
    } else {
        None
    };
    check_status(status, reason, limits)?;
    let _decode = timings.scope("decode_ms");
    let model = query
        .solver
        .get_model()
        .ok_or_else(|| SearchError::InvalidModel("satisfiable query has no model".into()))?;
    let derivation = query.decode(&model)?;
    Ok((query.checked, derivation))
}

#[cfg(test)]
mod tests;
