use super::*;
use nd::{NaturalDeductionProof as Proof, ProofInput, smt_backend::SearchError};

// Use the same frozen interpretation for the query, definedness, and recording.
struct CheckedConclusion<'a>(&'a nd::CheckedFormula);

impl nd::FormulaInterpreter for CheckedConclusion<'_> {
    fn check(
        &self,
        context: &nd::ProofContext,
        written: &Expr<()>,
    ) -> Result<nd::CheckedFormula, TypeError> {
        debug_assert_eq!(self.0.store(), context.store_id());
        debug_assert_eq!(self.0.written(), written);
        Ok(self.0.clone())
    }
}

pub(super) fn prove(
    context: &nd::ProofContext,
    conclusion: &nd::CheckedFormula,
    prepared: Option<&PreparedExpression>,
    previous: Option<nd::FactId>,
    sizing: SearchSizing,
    run: &mut ValidationRun,
    checks: &mut Vec<StepCheck>,
) -> (Result<nd::Derivation, String>, StepValidationData) {
    let given_assumptions: BTreeSet<_> = run.given_sources.iter().map(|&(id, _)| id).collect();
    let given_facts: BTreeSet<_> = run.given_sources.iter().map(|&(_, id)| id).collect();
    let selected =
        |fact: &nd::Fact| Some(fact.id()) == previous || given_facts.contains(&fact.id());
    let focused = (given_assumptions.len() != context.assumptions().len()
        || context.facts().iter().any(|fact| !selected(fact)))
    .then(|| {
        let mut focused = context.clone();
        focused.facts.retain(selected);
        focused
    });
    let stages = search_stages(sizing, run.config.smt_max_proof_slots, focused.is_some());
    run_stages(sizing, stages, checks, |premises, rule_slots| {
        let reduced = focused
            .as_ref()
            .filter(|_| premises == SmtPremiseScope::Focused);
        attempt(
            reduced.unwrap_or(context),
            reduced.map(|_| &given_assumptions),
            context,
            conclusion,
            prepared,
            sizing,
            rule_slots,
            run,
        )
    })
}

fn run_stages<T>(
    sizing: SearchSizing,
    stages: impl Iterator<Item = (SmtPremiseScope, usize)>,
    checks: &mut Vec<StepCheck>,
    mut attempt: impl FnMut(SmtPremiseScope, usize) -> (Result<T, AttemptFailure>, StepValidationData),
) -> (Result<T, String>, StepValidationData) {
    let mut stages = stages.peekable();
    while let Some((premises, rule_slots)) = stages.next() {
        let (result, validation) = attempt(premises, rule_slots);
        if !matches!(sizing, SearchSizing::Fixed(_)) {
            let outcome = match &result {
                Ok(_) => SmtStageOutcome::Proved,
                Err(AttemptFailure::Search(SearchError::NoProofWithinBounds(limits))) => {
                    SmtStageOutcome::NoProofWithinBounds(*limits)
                }
                Err(AttemptFailure::Search(SearchError::Timeout { reason })) => {
                    SmtStageOutcome::TimedOut {
                        reason: reason.clone(),
                    }
                }
                Err(AttemptFailure::Search(error)) => SmtStageOutcome::SearchFailed {
                    message: error.to_string(),
                },
                Err(AttemptFailure::Definedness) => SmtStageOutcome::DefinednessRejected,
            };
            checks.push(StepCheck::SmtSearchStage(SmtSearchStage {
                premises,
                rule_slots,
                outcome,
            }));
        }
        if result.is_ok() || stages.peek().is_none() {
            let result = result.map_err(|failure| match failure {
                AttemptFailure::Search(error) => format!("SMT proof search: {error}."),
                AttemptFailure::Definedness => {
                    "Could not establish definedness for the SMT proof.".into()
                }
            });
            return (result, validation);
        }
    }
    unreachable!("every sizing has at least one search stage")
}

fn search_stages(
    sizing: SearchSizing,
    max_proof_slots: usize,
    contexts_differ: bool,
) -> impl Iterator<Item = (SmtPremiseScope, usize)> {
    use SmtPremiseScope::{Focused, Full};
    let stages = match sizing {
        SearchSizing::Fixed(limits) => [
            None,
            contexts_differ.then_some((Focused, limits.max_rule_slots)),
            Some((Full, limits.max_rule_slots)),
        ],
        _ => [
            (max_proof_slots > 2).then_some((Focused, 2)),
            Some((Focused, max_proof_slots)),
            contexts_differ.then_some((Full, max_proof_slots)),
        ],
    };
    stages.into_iter().flatten()
}

enum AttemptFailure {
    Search(SearchError),
    Definedness,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn staged_search_keeps_failures_and_continues_after_timeout() {
        use SmtPremiseScope::{Focused, Full};
        let sizing = SearchSizing::AdaptiveWithTimeout {
            headroom: Default::default(),
            timeout_ms: 30_000,
        };
        let limits = nd::smt_backend::SearchLimits {
            max_rule_slots: 2,
            max_premises: 3,
            max_finop_arity: 2,
            expressions: nd::smt_backend::ExpressionLimits {
                formula: 2,
                term: 2,
                ty: 1,
            },
            max_root_dependencies: None,
            timeout_ms: Some(30_000),
        };
        let mut checks = Vec::new();
        let stages = |contexts_differ| {
            search_stages(
                sizing,
                ValidationOptions::default().smt_max_proof_slots,
                contexts_differ,
            )
        };
        let (result, _) = run_stages(sizing, stages(true), &mut checks, |scope, slots| {
            let result = match (scope, slots) {
                (Focused, 2) => Err(SearchError::NoProofWithinBounds(limits)),
                (Focused, 3) => Err(SearchError::Timeout {
                    reason: "timeout".into(),
                }),
                (Full, 3) => Ok(()),
                _ => panic!("unexpected stage"),
            };
            (
                result.map_err(AttemptFailure::Search),
                StepValidationData::default(),
            )
        });
        assert!(result.is_ok());
        assert!(matches!(
            checks.as_slice(),
            [
                StepCheck::SmtSearchStage(SmtSearchStage {
                    premises: Focused,
                    rule_slots: 2,
                    outcome: SmtStageOutcome::NoProofWithinBounds(_)
                }),
                StepCheck::SmtSearchStage(SmtSearchStage {
                    premises: Focused,
                    rule_slots: 3,
                    outcome: SmtStageOutcome::TimedOut { .. }
                }),
                StepCheck::SmtSearchStage(SmtSearchStage {
                    premises: Full,
                    rule_slots: 3,
                    outcome: SmtStageOutcome::Proved
                }),
            ]
        ));
        assert_eq!(
            stages(false).collect::<Vec<_>>(),
            [(Focused, 2), (Focused, 3)]
        );
        assert_eq!(
            search_stages(sizing, 4, true).collect::<Vec<_>>(),
            [(Focused, 2), (Focused, 4), (Full, 4)]
        );

        checks.clear();
        let (result, _) = run_stages(sizing, stages(true), &mut checks, |scope, slots| {
            assert_eq!((scope, slots), (Focused, 2));
            (Ok(()), StepValidationData::default())
        });
        assert!(result.is_ok());
        assert_eq!(checks.len(), 1);
    }
}

#[allow(clippy::too_many_arguments)]
fn attempt(
    search_context: &nd::ProofContext,
    selected_assumptions: Option<&BTreeSet<nd::AssumptionId>>,
    context: &nd::ProofContext,
    conclusion: &nd::CheckedFormula,
    prepared: Option<&PreparedExpression>,
    sizing: SearchSizing,
    rule_slots: usize,
    run: &mut ValidationRun,
) -> (Result<nd::Derivation, AttemptFailure>, StepValidationData) {
    let mut validation = StepValidationData::default();
    let result = search(
        search_context,
        conclusion,
        sizing,
        run.config.smt_rules,
        run.config.smt_axioms,
        &run.timings,
        selected_assumptions,
        rule_slots,
    )
    .map_err(AttemptFailure::Search)
    .and_then(|mut derivation| {
        if check(
            conclusion,
            prepared,
            &mut derivation,
            context,
            &mut validation,
            run,
        ) {
            Ok(derivation)
        } else {
            Err(AttemptFailure::Definedness)
        }
    });
    (result, validation)
}

#[allow(clippy::too_many_arguments)]
fn search(
    context: &nd::ProofContext,
    conclusion: &nd::CheckedFormula,
    sizing: SearchSizing,
    rules: ProofRuleSet,
    axioms: SmtAxiomSet,
    timings: &Timings,
    selected_assumptions: Option<&BTreeSet<nd::AssumptionId>>,
    rule_slots: usize,
) -> Result<nd::Derivation, SearchError> {
    let search_timings = Timings::default();
    search_timings.set_enabled(timings.enabled());
    let result = nd::smt_backend::find_proof_with_assumptions(
        context,
        conclusion.written(),
        &CheckedConclusion(conclusion),
        sizing,
        rules,
        axioms,
        &search_timings,
        selected_assumptions,
        rule_slots,
    );
    for query in search_timings.smt_queries() {
        timings.record_smt_query(query);
    }
    for (name, time) in search_timings.times() {
        let name = if name == "total_ms" {
            "smt_proof_ms"
        } else {
            name
        };
        timings.add_time(name, time);
    }
    result.map(|(_, derivation)| derivation)
}

/// Replay checks the logical rules and their types. The validator also checks
/// that newly constructed formulas and instantiation terms are defined.
pub(super) fn check(
    conclusion: &nd::CheckedFormula,
    prepared: Option<&PreparedExpression>,
    derivation: &mut nd::Derivation,
    context: &nd::ProofContext,
    validation: &mut StepValidationData,
    run: &mut ValidationRun,
) -> bool {
    let mut guard = Definedness {
        validation,
        run,
        used_solver: false,
    };
    let meaning = conclusion.meaning();
    let root_defined = match prepared {
        Some(prepared) => guard.prepared(prepared, context),
        None => guard.formula(&meaning, context),
    };
    if !root_defined || !guard.inputs(&meaning, &derivation.proof, context) {
        return false;
    }
    if guard.used_solver {
        // A value query can rely on any of its contextual facts. Keep those
        // dependencies when the proof is subsequently exported from its scope.
        for fact in context.facts() {
            let source = &fact.derivations[0];
            derivation.assumptions.extend(&source.assumptions);
            derivation
                .required_variables
                .extend(source.required_variables.iter().cloned());
        }
        context.refresh_scopes(derivation, conclusion.free_variables());
    }
    true
}

struct Definedness<'a, 'run, 'observer> {
    validation: &'a mut StepValidationData,
    run: &'a mut ValidationRun<'run, 'observer>,
    used_solver: bool,
}

impl Definedness<'_, '_, '_> {
    fn prepared(&mut self, prepared: &PreparedExpression, context: &nd::ProofContext) -> bool {
        if prepared
            .side_conditions
            .iter()
            .all(|condition| matches!(condition.existence, crate::visit_mut::Existence::Guaranteed))
        {
            return true;
        }
        self.used_solver = true;
        matches!(
            check_definedness(prepared, context, self.validation, self.run),
            Ok(true)
        )
    }

    fn formula(&mut self, formula: &Expr<()>, context: &nd::ProofContext) -> bool {
        if !contains_quantifier(formula) {
            return prepare_expression(&context.types, formula, POSITIVE)
                .is_ok_and(|prepared| self.prepared(&prepared, context));
        }
        match &formula.raw {
            RawExpr::Finop(Finop::Forall | Finop::Exists, _) => {
                let Ok(spec) = nd::analyze_quantifier(formula, &context.types) else {
                    return false;
                };
                let mut scope = context.clone();
                scope.enter_scope();
                for (variable, ty) in &spec.bindings {
                    scope.declare_parameter(variable.clone(), ty.clone());
                }
                spec.premises
                    .iter()
                    .filter(|premise| !spec.is_binder_declaration(premise))
                    .chain(std::iter::once(&spec.body))
                    .all(|formula| self.formula(formula, &scope))
            }
            RawExpr::Finop(Finop::And | Finop::Or, formulas) => formulas
                .iter()
                .all(|formula| self.formula(formula, context)),
            RawExpr::LogicChain(chain) => {
                self.formula(&chain.start, context)
                    && chain
                        .assertions
                        .iter()
                        .all(|(_, formula)| self.formula(formula, context))
            }
            RawExpr::Monop(crate::Monop::Not, formula) => self.formula(formula, context),
            _ => false,
        }
    }

    fn input(&mut self, input: &ProofInput, context: &nd::ProofContext) -> bool {
        match input {
            ProofInput::Context(_) => true,
            ProofInput::Local { conclusion, proof } => {
                self.formula(conclusion, context) && self.inputs(conclusion, proof, context)
            }
        }
    }

    fn inputs(&mut self, conclusion: &Expr<()>, proof: &Proof, context: &nd::ProofContext) -> bool {
        match proof {
            Proof::UniversalElimination { assignments, .. }
            | Proof::ExistentialIntroduction { assignments, .. } => {
                if !assignments.values().all(|term| {
                    let reflexivity = Expr::new(RawExpr::CmpChain(CmpChain {
                        start: term.clone(),
                        assertions: vec![(Cmp::Eq, term.clone())],
                    }));
                    self.formula(&reflexivity, context)
                }) {
                    return false;
                }
            }
            Proof::UniversalIntroduction {
                premise,
                assignments,
                ..
            } => {
                let Ok(spec) = nd::analyze_quantifier(conclusion, &context.types) else {
                    return false;
                };
                // SMT replay alpha-renames the single binder in its encoding.
                if assignments.len() != 1 || spec.bindings.len() != 1 {
                    return false;
                }
                let parameter = assignments.values().next().unwrap();
                let ty = spec.bindings.values().next().unwrap();
                let mut scope = context.clone();
                scope.enter_scope();
                scope.declare_parameter(parameter.clone(), ty.clone());
                return self.input(premise, &scope);
            }
            Proof::ExistentialCaseElimination {
                source,
                case,
                witness,
                witness_type,
                ..
            } => {
                let mut scope = context.clone();
                scope.enter_scope();
                scope.declare_parameter(witness.clone(), witness_type.clone());
                return self.input(source, context) && self.input(case, &scope);
            }
            _ => {}
        }
        proof
            .inputs()
            .into_iter()
            .all(|input| self.input(input, context))
    }
}
