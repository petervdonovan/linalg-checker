//! Experimental Boolean-only proof search for the implication fragment.
use super::*;
mod tree;
use tree::{Tree, operands};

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

struct Input {
    formula: Option<Tree>, // None for an oversized concrete source
    premise: Option<Premise>,
    dependencies: BTreeSet<usize>,
}

struct Slot {
    active: Bool,
    intro: Bool,
    elim: Bool,
    output: Tree,
    dependencies: Vec<Bool>,
}

struct SatQuery<'a> {
    context: &'a ProofContext,
    checked: CheckedFormula,
    limits: SearchLimits,
    solver: Solver,
    atoms: Vec<Variable>,
    slots: Vec<Slot>,
    routing: Routing,
    inputs: Vec<Input>,
    ambient: Vec<AssumptionId>,
    assumptions: Vec<Option<Tree>>,
    root_dependencies: Vec<Bool>,
}

impl<'a> SatQuery<'a> {
    fn build(
        context: &'a ProofContext,
        goal: &Expr<()>,
        interpreter: &impl FormulaInterpreter,
        limits: SearchLimits,
    ) -> Result<Self, SearchError> {
        let cap = limits
            .expressions
            .ok_or(SearchError::InvalidOptions(
                "implication SAT requires an expression bound",
            ))?
            .formula;
        if limits.timeout_ms == Some(0) {
            return Err(SearchError::InvalidOptions("timeout must be positive"));
        }
        let solver = z3::Tactic::new("sat").solver();
        if let Some(ms) = limits.timeout_ms {
            let mut params = Params::new();
            params.set_u32("timeout", ms);
            solver.set_params(&params);
        }
        let checked = interpreter
            .check(context, goal)
            .map_err(SearchError::InvalidConclusion)?;
        let mut atoms: Vec<_> = context
            .types
            .types
            .iter()
            .filter(|(_, ty)| **ty == TypeExpr::Bool)
            .map(|(v, _)| v.clone())
            .collect();
        atoms.sort();
        let ground = |e: &Expr<()>| Tree::ground(e, &atoms, cap);
        let target = ground(&checked.meaning())?;
        let ambient: Vec<_> = context.assumptions.keys().copied().collect();
        let mut assumptions = Vec::new();
        for id in &ambient {
            assumptions.push(ground(&context.assumptions[id].formula.meaning())?);
        }
        let mut inputs = Vec::new();
        for (premise, derivation) in context_sources(context) {
            let meaning = context
                .analyzed_view(&premise)
                .expect("checked contextual source");
            inputs.push(Input {
                formula: ground(&meaning.with_default_metadata())?,
                dependencies: derivation
                    .assumptions
                    .iter()
                    .map(|id| ambient.binary_search(id).unwrap())
                    .collect(),
                premise: Some(premise),
            });
        }
        let target = target.ok_or(SearchError::NoProofWithinBounds(limits))?;
        let n = limits.max_rule_slots;
        let leaf_count = inputs
            .len()
            .checked_add(n)
            .ok_or(SearchError::InvalidOptions(
                "temporary assumption capacity overflow",
            ))?;
        let routing = Routing::new(n, 2, leaf_count, 0);
        // One temporary per possible introduction is sufficient in this fragment.
        for _ in 0..n {
            let source = SourceIndex::Leaf(inputs.len());
            let mut uses = vec![routing.picks(None)[&source].clone()];
            for i in 0..n {
                for p in 0..2 {
                    uses.push(routing.picks(Some((i, p)))[&source].clone());
                }
            }
            let (formula, _) = Tree::symbolic(&solver, &Bool::or(&uses), atoms.len(), cap);
            inputs.push(Input {
                formula: Some(formula.clone()),
                premise: None,
                dependencies: BTreeSet::from([assumptions.len()]),
            });
            assumptions.push(Some(formula));
        }
        let bits = || {
            (0..assumptions.len())
                .map(|_| Bool::fresh_const("dependency"))
                .collect::<Vec<_>>()
        };
        let slots = (0..limits.max_rule_slots)
            .map(|_| {
                let intro = Bool::fresh_const("imp_intro");
                let elim = Bool::fresh_const("imp_elim");
                solver.assert(Bool::and(&[intro.clone(), elim.clone()]).not());
                if limits.max_premises < 1 {
                    solver.assert(intro.not());
                }
                if limits.max_premises < 2 {
                    solver.assert(elim.not());
                }
                let active = Bool::or(&[intro.clone(), elim.clone()]);
                let (output, _) = Tree::symbolic(&solver, &active, atoms.len(), cap);
                Slot {
                    active,
                    intro,
                    elim,
                    output,
                    dependencies: bits(),
                }
            })
            .collect::<Vec<_>>();
        let root_dependencies = bits();
        let query = Self {
            context,
            checked,
            limits,
            solver,
            atoms,
            slots,
            routing,
            inputs,
            ambient,
            assumptions,
            root_dependencies,
        };
        query.constrain(&target);
        Ok(query)
    }

    fn source(&self, index: SourceIndex) -> Option<&Tree> {
        match index {
            SourceIndex::Slot(i) => Some(&self.slots[i].output),
            SourceIndex::Leaf(i) => self.inputs[i].formula.as_ref(),
            SourceIndex::Judgment(_) => unreachable!(),
        }
    }

    fn routed_bits(&self, position: Position, present: &Bool) -> Vec<Bool> {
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
                    for (choices, bit) in terms.iter_mut().zip(&self.slots[j].dependencies) {
                        choices.push(Bool::and(&[pick.clone(), bit.clone()]));
                    }
                }
                SourceIndex::Leaf(k) => {
                    if self.inputs[k].formula.is_none() {
                        self.solver.assert(pick.not());
                    }
                    for &a in &self.inputs[k].dependencies {
                        terms[a].push(pick.clone());
                    }
                }
                SourceIndex::Judgment(_) => unreachable!(),
            }
        }
        terms.iter().map(|bits| Bool::or(bits)).collect()
    }

    fn constrain(&self, target: &Tree) {
        let solver = &self.solver;
        let root_bits = self.routed_bits(None, &Bool::from_bool(true));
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
        let mut incoming = vec![Vec::new(); self.slots.len()];
        for (i, slot) in self.slots.iter().enumerate() {
            if i == 0 {
                solver.assert(
                    slot.active
                        .eq(&self.routing.picks(None)[&SourceIndex::Slot(0)]),
                );
            } else {
                solver.assert(slot.active.implies(&self.slots[i - 1].active));
                solver.assert(slot.active.implies(Bool::or(&incoming[i])));
            }
            let (major, edges) =
                Tree::symbolic(solver, &slot.active, self.atoms.len(), target.capacity());
            solver.assert(slot.active.implies(major.compound()));
            let left = major.operand(0, &edges, solver);
            let right = major.operand(1, &edges, solver);
            solver.assert(slot.intro.implies(major.same(&slot.output)));
            solver.assert(slot.elim.implies(right.same(&slot.output)));
            let first = self.routed_bits(Some((i, 0)), &slot.active);
            let second = self.routed_bits(Some((i, 1)), &slot.elim);
            for p in 0..2 {
                for (&index, pick) in self.routing.picks(Some((i, p))) {
                    if let SourceIndex::Slot(j) = index {
                        incoming[j].push(pick.clone());
                    }
                    if let Some(source) = self.source(index) {
                        let matches = if p == 0 {
                            slot.intro.ite(&source.same(&right), &source.same(&major))
                        } else {
                            source.same(&left)
                        };
                        solver.assert(pick.implies(matches));
                    }
                }
            }
            for (a, bit) in slot.dependencies.iter().enumerate() {
                let matches = self.assumptions[a]
                    .as_ref()
                    .map(|tree| left.same(tree))
                    .unwrap_or_else(|| Bool::from_bool(false));
                let intro_bit = Bool::and(&[first[a].clone(), matches.not()]);
                solver.assert(bit.eq(slot.intro.ite(
                    &intro_bit,
                    &Bool::or(&[first[a].clone(), second[a].clone()]),
                )));
            }
        }
    }
}

/// Search the implication fragment using the formula occurrence budget. Unsupported
/// formulas in the checked context or goal are encoding errors, distinct from UNSAT.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn find_proof(
    context: &ProofContext,
    goal: &Expr<()>,
    interpreter: &impl FormulaInterpreter,
    limits: SearchLimits,
    timings: &Timings,
) -> Result<(CheckedFormula, Derivation), SearchError> {
    let _total = timings.scope("total_ms");
    let query = {
        let _build = timings.scope("query_ms");
        SatQuery::build(context, goal, interpreter, limits)?
    };
    let status = timings.check(&query.solver, "z3_sat_ms");
    check_status(status, query.solver.get_reason_unknown(), limits)?;
    let _decode = timings.scope("decode_ms");
    let model = query
        .solver
        .get_model()
        .ok_or_else(|| invalid("missing SAT model"))?;
    let result = query.decode(&model)?;
    Ok((query.checked, result))
}

type Evidence = (ProofInput, BTreeSet<usize>);

impl SatQuery<'_> {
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
        let evidence = |position: Position,
                        derived: &[Option<Evidence>],
                        ids: &mut BTreeMap<usize, AssumptionId>|
         -> Result<Evidence, SearchError> {
            match self.routing.selected(model, position)? {
                SourceIndex::Slot(i) => derived[i]
                    .clone()
                    .ok_or_else(|| invalid("missing premise slot")),
                SourceIndex::Leaf(i) => {
                    let leaf = &self.inputs[i];
                    let meaning = leaf
                        .formula
                        .as_ref()
                        .ok_or_else(|| invalid("ineligible source"))?
                        .read(model, &self.atoms)?;
                    let input = if let Some(premise) = &leaf.premise {
                        let input = super::super::proof::view_input(self.context, premise);
                        if input.conclusion() == &meaning {
                            input
                        } else {
                            ProofInput::local(
                                meaning,
                                NaturalDeductionProof::Reuse {
                                    premise: input,
                                    kind: ReuseKind::Resolved,
                                },
                            )
                        }
                    } else {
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
            let conclusion = slot.output.read(model, &self.atoms)?;
            let (first, mut deps) = evidence(Some((i, 0)), &derived, &mut ids)?;
            let proof = if truth(model, &slot.intro) {
                let (antecedent, body) = operands(&conclusion)
                    .ok_or_else(|| invalid("introduction needs an implication"))?;
                if first.conclusion() != body {
                    return Err(invalid("incorrect consequent"));
                }
                let mut discharged = BTreeSet::new();
                let mut discharged_formulas = BTreeMap::new();
                for a in deps.clone() {
                    if let Some(tree) = &self.assumptions[a]
                        && tree.read(model, &self.atoms)? == *antecedent
                    {
                        deps.remove(&a);
                        let id = ids[&a];
                        discharged.insert(id);
                        discharged_formulas.insert(id, antecedent.clone());
                    }
                }
                NaturalDeductionProof::ImplicationIntroduction {
                    premise: first,
                    discharged,
                    discharged_formulas,
                }
            } else {
                let (second, other) = evidence(Some((i, 1)), &derived, &mut ids)?;
                let (antecedent, body) = operands(first.conclusion())
                    .ok_or_else(|| invalid("elimination needs an implication"))?;
                if antecedent != second.conclusion() || body != &conclusion {
                    return Err(invalid("incorrect modus ponens operands"));
                }
                deps.extend(other);
                NaturalDeductionProof::ImplicationElimination {
                    implication: first,
                    antecedent: second,
                }
            };
            if deps != bits(&slot.dependencies) {
                return Err(invalid("inference dependency mismatch"));
            }
            derived[i] = Some((ProofInput::local(conclusion, proof), deps));
        }
        let (input, deps) = evidence(None, &derived, &mut ids)?;
        if input.conclusion() != &self.checked.meaning()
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
        Ok(finish_derivation(
            self.context,
            &self.checked,
            input,
            &self.ambient,
            &deps,
            BTreeSet::new(),
        ))
    }
}

#[cfg(test)]
mod tests;
