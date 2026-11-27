//! Redundant comparisons of the active prefixes of bounded formula groups.
use crate::smt_dt::{
    Error, ProofDatatype, ProofRule,
    bounded::{Group, Traversal},
};
use z3::ast::{Ast, Bool, Datatype};

pub(super) struct Size {
    available: Bool,
    // Entry i is the lower bound size >= i+1. Zero is implicit.
    thresholds: Vec<Bool>,
}

impl Size {
    pub(super) fn from_group(traversal: &Traversal<'_>, group: &Group, available: Bool) -> Self {
        let absent = traversal.empty();
        let thresholds = group
            .slots
            .iter()
            .map(|slot| slot.eq(&absent).not().simplify())
            .collect();
        Self {
            available,
            thresholds,
        }
    }

    pub(super) fn concrete(size: usize) -> Self {
        Self {
            available: Bool::from_bool(true),
            thresholds: vec![Bool::from_bool(true); size],
        }
    }

    fn at_least(&self, count: usize) -> Bool {
        if count == 0 {
            Bool::from_bool(true)
        } else {
            self.thresholds
                .get(count - 1)
                .cloned()
                .unwrap_or_else(|| Bool::from_bool(false))
        }
    }
}

pub(super) fn constrain(
    proofs: &ProofDatatype,
    slots: &[Datatype],
    formulas: &[(&Datatype, Size)],
    domains: &[(&Datatype, Size)],
    max_premises: usize,
    max_finop_arity: usize,
    assertions: &mut Vec<Bool>,
) -> Result<(), Error> {
    // Each proof slot contributes its output group after the contextual sources.
    let outputs = &formulas[formulas.len() - slots.len()..];
    for (slot, (_, result)) in slots.iter().zip(outputs) {
        let cases = proofs.premise_cases(slot, max_premises)?;
        let Some((_, largest)) = cases.last() else {
            continue;
        };
        let inputs = largest
            .iter()
            .map(|value| select(value, formulas))
            .collect::<Vec<_>>();
        let domain_inputs = largest
            .iter()
            .take(2)
            .map(|value| select(value, domains))
            .collect::<Vec<_>>();
        for (index, (shape, _)) in cases.iter().enumerate() {
            let premises = &inputs[..=index];
            let rule = |rule| -> Result<Bool, Error> {
                Ok(Bool::and(&[
                    shape.clone(),
                    proofs.applies_rule(slot, rule)?,
                ]))
            };
            if premises.len() <= max_finop_arity {
                let and_intro = rule(ProofRule::AndIntroduction)?;
                for (position, premise) in premises.iter().enumerate() {
                    // Finite and the first position+1 list cells are proper
                    // ancestors of this operand and absent from its own DAG.
                    gap(&and_intro, result, premise, position + 2, assertions);
                }
            }
            match premises {
                [premise] => {
                    if max_finop_arity > 0 {
                        gap(
                            &rule(ProofRule::AndElimination)?,
                            premise,
                            result,
                            2,
                            assertions,
                        );
                        gap(
                            &rule(ProofRule::OrIntroduction)?,
                            result,
                            premise,
                            2,
                            assertions,
                        );
                    }
                    gap(
                        &rule(ProofRule::ImplicationIntroduction)?,
                        result,
                        premise,
                        1,
                        assertions,
                    );
                }
                [major, antecedent] => {
                    let implication = rule(ProofRule::ImplicationElimination)?;
                    gap(&implication, major, antecedent, 1, assertions);
                    gap(&implication, major, result, 1, assertions);
                    gap(
                        &rule(ProofRule::UniversalElimination)?,
                        major,
                        &domain_inputs[1],
                        1,
                        assertions,
                    );
                    gap(
                        &rule(ProofRule::ExistentialIntroduction)?,
                        result,
                        &domain_inputs[1],
                        1,
                        assertions,
                    );
                    if slots.len() >= 2 {
                        gap(
                            &rule(ProofRule::UniversalIntroduction)?,
                            result,
                            &domain_inputs[0],
                            1,
                            assertions,
                        );
                    }
                }
                _ => (),
            }
            if premises.len() >= 2 && premises.len() - 1 <= max_finop_arity {
                let elimination = rule(ProofRule::OrElimination)?;
                for case in &premises[1..] {
                    equal(&elimination, result, case, assertions);
                }
            }
            if slots.len() >= 2
                && let [major, _, case] = premises
            {
                let elimination = rule(ProofRule::ExistentialElimination)?;
                equal(&elimination, result, case, assertions);
                gap(&elimination, major, &domain_inputs[1], 1, assertions);
            }
        }
    }
    Ok(())
}

fn select(value: &Datatype, sources: &[(&Datatype, Size)]) -> Size {
    let selected = sources
        .iter()
        .map(|(source, size)| Bool::and(&[value.eq(*source), size.available.clone()]))
        .collect::<Vec<_>>();
    let capacity = sources
        .iter()
        .map(|(_, size)| size.thresholds.len())
        .max()
        .unwrap_or(0);
    let thresholds = (1..=capacity)
        .map(|count| {
            let alternatives = selected
                .iter()
                .zip(sources)
                .filter_map(|(matches, (_, size))| {
                    size.thresholds
                        .get(count - 1)
                        .map(|threshold| Bool::and(&[matches.clone(), threshold.clone()]))
                })
                .collect::<Vec<_>>();
            Bool::or(&alternatives)
        })
        .collect();
    Size {
        available: Bool::or(&selected),
        thresholds,
    }
}

fn gap(rule: &Bool, larger: &Size, smaller: &Size, distance: usize, assertions: &mut Vec<Bool>) {
    if larger.available.as_bool() == Some(false) || smaller.available.as_bool() == Some(false) {
        return;
    }
    let guard = Bool::and(&[
        rule.clone(),
        larger.available.clone(),
        smaller.available.clone(),
    ]);
    assertions.push(guard.implies(larger.at_least(distance)));
    for (i, threshold) in smaller.thresholds.iter().enumerate() {
        assertions.push(guard.implies(threshold.implies(larger.at_least(i + 1 + distance))));
    }
}

fn equal(rule: &Bool, left: &Size, right: &Size, assertions: &mut Vec<Bool>) {
    let guard = Bool::and(&[
        rule.clone(),
        left.available.clone(),
        right.available.clone(),
    ]);
    let capacity = left.thresholds.len().max(right.thresholds.len());
    for count in 1..=capacity {
        assertions.push(guard.implies(left.at_least(count).eq(right.at_least(count))));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use z3::{SatResult, Solver};

    #[test]
    fn gaps_cover_zero_size_and_exhausted_capacity() {
        let solver = Solver::new_for_logic("QF_DT").unwrap();
        let a = Bool::fresh_const("size_two");
        let available = Bool::fresh_const("size_available");
        let larger = Size {
            available: available.clone(),
            thresholds: vec![Bool::from_bool(true), a.clone()],
        };
        let enabled = Bool::from_bool(true);
        let mut assertions = Vec::new();
        gap(&enabled, &larger, &Size::concrete(0), 2, &mut assertions);
        for assertion in assertions.drain(..) {
            solver.assert(assertion);
        }
        assert_eq!(
            solver.check_assumptions(&[available.clone(), a.not()]),
            SatResult::Unsat
        );
        assert_eq!(
            solver.check_assumptions(&[available.not(), a.not()]),
            SatResult::Sat
        );

        gap(&enabled, &larger, &Size::concrete(1), 2, &mut assertions);
        for assertion in assertions {
            solver.assert(assertion);
        }
        assert_eq!(solver.check_assumptions(&[available]), SatResult::Unsat);
    }

    #[test]
    fn size_equalities_agree_with_the_leaf_case() {
        let solver = Solver::new_for_logic("QF_DT").unwrap();
        let active = Bool::fresh_const("size_active");
        let result = Size {
            available: Bool::from_bool(true),
            thresholds: vec![active.clone()],
        };
        let mut assertions = Vec::new();
        equal(
            &Bool::from_bool(true),
            &result,
            &Size::concrete(0),
            &mut assertions,
        );
        for assertion in assertions {
            solver.assert(assertion);
        }
        assert_eq!(solver.check_assumptions(&[active]), SatResult::Unsat);
        assert_eq!(solver.check(), SatResult::Sat);
    }
}
