//! Redundant comparisons of the active prefixes of bounded formula groups.
use super::routing::{self, Route, Routing, SourceRef};
use crate::Finop;
use crate::smt_dt::{
    Error, ExprDatatype, ProofDatatype, ProofRule,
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

#[allow(clippy::too_many_arguments)]
pub(super) fn constrain(
    expressions: &ExprDatatype,
    traversal: &Traversal<'_>,
    proofs: &ProofDatatype,
    slots: &[Datatype],
    formulas: &[(SourceRef<'_>, Size)],
    domains: &[(SourceRef<'_>, Size)],
    max_premises: usize,
    routing: Option<&Routing>,
    assertions: &mut Vec<Bool>,
) -> Result<(), Error> {
    let max_finop_arity = expressions.max_finop_arity().unwrap();
    let trees = traversal.formula_trees();
    // Each proof slot contributes its output group after the contextual sources.
    let outputs = &formulas[formulas.len() - slots.len()..];
    for (i, (slot, (_, result))) in slots.iter().zip(outputs).enumerate() {
        let cases = proofs.premise_cases(slot, max_premises)?;
        let Some((_, largest)) = cases.last() else {
            continue;
        };
        let inputs = largest
            .iter()
            .enumerate()
            .map(|(p, value)| select(routing::route(routing, Some((i, p)), value), formulas))
            .collect::<Vec<_>>();
        let domain_inputs = largest
            .iter()
            .take(2)
            .enumerate()
            .map(|(p, value)| select(routing::route(routing, Some((i, p)), value), domains))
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
                    // ancestors of this operand and outside its subtree.
                    let distance = if trees {
                        premises.len() + 1
                    } else {
                        position + 2
                    };
                    gap(&and_intro, result, premise, distance, assertions);
                }
                if trees {
                    let operands = premises.iter().collect::<Vec<_>>();
                    sum(
                        &and_intro,
                        result,
                        &operands,
                        premises.len() + 1,
                        true,
                        assertions,
                    );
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
                        if trees {
                            for (rule_tag, operator, root, larger, smaller) in [
                                (
                                    ProofRule::AndElimination,
                                    Finop::And,
                                    &largest[0],
                                    premise,
                                    result,
                                ),
                                (ProofRule::OrIntroduction, Finop::Or, slot, result, premise),
                            ] {
                                let guard = rule(rule_tag)?;
                                let formula = proofs.conclusion(root)?;
                                for (position, (present, _)) in expressions
                                    .finop_choices(&formula, operator)?
                                    .into_iter()
                                    .enumerate()
                                    .skip(1)
                                {
                                    let at_least = Bool::and(&[guard.clone(), present]);
                                    gap(&at_least, larger, smaller, position + 2, assertions);
                                }
                            }
                        }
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
                    if trees {
                        sum(
                            &implication,
                            major,
                            &[antecedent, result],
                            1,
                            true,
                            assertions,
                        );
                        let (witness, _) = proofs.judgment_fields(&largest[1]);
                        let leaf = traversal.is_leaf(&witness);
                        quantified_gap(
                            &Bool::and(&[rule(ProofRule::UniversalElimination)?, leaf.clone()]),
                            major,
                            result,
                            &domain_inputs[1],
                            assertions,
                        );
                        quantified_gap(
                            &Bool::and(&[rule(ProofRule::ExistentialIntroduction)?, leaf]),
                            result,
                            major,
                            &domain_inputs[1],
                            assertions,
                        );
                    }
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
                        let introduction = rule(ProofRule::UniversalIntroduction)?;
                        gap(&introduction, result, &domain_inputs[0], 1, assertions);
                        if trees {
                            quantified_gap(
                                &introduction,
                                result,
                                antecedent,
                                &domain_inputs[0],
                                assertions,
                            );
                        }
                    }
                }
                _ => (),
            }
            if premises.len() >= 2 && premises.len() - 1 <= max_finop_arity {
                let elimination = rule(ProofRule::OrElimination)?;
                if trees {
                    gap(
                        &elimination,
                        &premises[0],
                        &Size::concrete(0),
                        premises.len(),
                        assertions,
                    );
                }
                for case in &premises[1..] {
                    equal(&elimination, result, case, assertions);
                }
            }
            if slots.len() >= 2
                && let [major, opened, case] = premises
            {
                let elimination = rule(ProofRule::ExistentialElimination)?;
                equal(&elimination, result, case, assertions);
                gap(&elimination, major, &domain_inputs[1], 1, assertions);
                if trees {
                    quantified_gap(&elimination, major, opened, &domain_inputs[1], assertions);
                }
            }
        }
    }
    Ok(())
}

fn select(route: Route<'_>, sources: &[(SourceRef<'_>, Size)]) -> Size {
    let selected = sources
        .iter()
        .map(|(source, size)| Bool::and(&[route.matches(*source), size.available.clone()]))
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

fn quantified_gap(
    rule: &Bool,
    quantified: &Size,
    body: &Size,
    domain: &Size,
    assertions: &mut Vec<Bool>,
) {
    // Opening with a leaf preserves the body occurrence count. The judgment's
    // DAG size is a lower bound on the domain's occurrence count.
    gap(rule, quantified, body, 1, assertions);
    sum(rule, quantified, &[body, domain], 1, false, assertions);
}

fn sum(
    rule: &Bool,
    total: &Size,
    operands: &[&Size],
    offset: usize,
    exact: bool,
    assertions: &mut Vec<Bool>,
) {
    let guard = Bool::and(
        &std::iter::once(rule.clone())
            .chain(std::iter::once(total.available.clone()))
            .chain(operands.iter().map(|operand| operand.available.clone()))
            .collect::<Vec<_>>(),
    )
    .simplify();
    if guard.as_bool() == Some(false) {
        return;
    }

    // Retain an overflow threshold. It must be false in the final formula.
    let limit = total.thresholds.len() + 1;
    let (last, prefix) = operands.split_last().unwrap();
    let (mut left, middle) = prefix.split_first().map_or_else(
        || (Vec::new(), prefix),
        |(first, middle)| (first.thresholds.clone(), middle),
    );
    for operand in middle {
        left = (1..=limit.min(left.len() + operand.thresholds.len()))
            .map(|count| {
                let bit = Bool::fresh_const("formula_partial_size");
                assertions.push(bit.eq(combined_threshold(&left, &operand.thresholds, count)));
                bit
            })
            .collect();
    }
    for count in 1..=limit {
        let bound = combined_threshold(&left, &last.thresholds, count.saturating_sub(offset));
        let actual = total.at_least(count);
        assertions.push(guard.implies(bound.implies(&actual)));
        if exact && count < limit {
            assertions.push(guard.implies(actual.implies(bound)));
        }
    }
}

// A sum reaches this threshold iff some split of that threshold is reached
// by both inputs. All additions and subtractions are host-side indices.
fn combined_threshold(left: &[Bool], right: &[Bool], count: usize) -> Bool {
    let at_least = |bits: &[Bool], index: usize| {
        if index == 0 {
            Bool::from_bool(true)
        } else {
            bits[index - 1].clone()
        }
    };
    Bool::or(
        &(count.saturating_sub(right.len())..=count.min(left.len()))
            .map(|i| Bool::and(&[at_least(left, i), at_least(right, count - i)]))
            .collect::<Vec<_>>(),
    )
    .simplify()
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

    #[test]
    fn exact_size_bounds_count_repeated_operands_and_reject_overflow() {
        let solver = Solver::new_for_logic("QF_DT").unwrap();
        let present = Bool::fresh_const("operand_size_one");
        let operand = Size {
            available: Bool::from_bool(true),
            thresholds: vec![present.clone()],
        };
        let guard = Bool::fresh_const("use_conjunction");
        let total = Size {
            available: Bool::from_bool(true),
            thresholds: (0..6).map(|_| Bool::fresh_const("total_size")).collect(),
        };
        let mut assertions = Vec::new();
        // Three occurrences of the same operand, one node and three list cells.
        sum(&guard, &total, &[&operand; 3], 4, true, &mut assertions);
        for assertion in assertions {
            solver.assert(assertion);
        }
        assert_eq!(
            solver.check_assumptions(&[guard.clone(), present.clone()]),
            SatResult::Unsat
        );
        assert_eq!(
            solver.check_assumptions(&[guard.not(), present.clone()]),
            SatResult::Sat
        );
        let leaf_case = [guard, present.not()];
        assert_eq!(solver.check_assumptions(&leaf_case), SatResult::Sat);
        assert_eq!(
            solver.check_assumptions(&[
                leaf_case[0].clone(),
                leaf_case[1].clone(),
                total.at_least(4).not()
            ]),
            SatResult::Unsat
        );
        assert_eq!(
            solver.check_assumptions(&[
                leaf_case[0].clone(),
                leaf_case[1].clone(),
                total.at_least(5)
            ]),
            SatResult::Unsat
        );
    }

    #[test]
    fn quantified_size_uses_the_domain_dag_as_a_lower_bound() {
        let solver = Solver::new_for_logic("QF_DT").unwrap();
        let mut assertions = Vec::new();
        let body = Size::concrete(2);
        let mut domain = Size::concrete(1);
        domain.available = Bool::fresh_const("domain_size_available");
        let small = Bool::fresh_const("short_quantified_formula");
        let large = Bool::fresh_const("long_quantified_formula");
        quantified_gap(&small, &Size::concrete(3), &body, &domain, &mut assertions);
        quantified_gap(&large, &Size::concrete(5), &body, &domain, &mut assertions);
        for assertion in assertions {
            solver.assert(assertion);
        }
        assert_eq!(
            solver.check_assumptions(&[small.clone(), domain.available.clone()]),
            SatResult::Unsat
        );
        assert_eq!(
            solver.check_assumptions(&[small, domain.available.not()]),
            SatResult::Sat
        );
        assert_eq!(
            solver.check_assumptions(&[large, domain.available]),
            SatResult::Sat
        );
    }
}
