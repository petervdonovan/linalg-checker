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
) -> (Result<nd::Derivation, String>, StepValidationData) {
    let given_assumptions: BTreeSet<_> = run.given_sources.iter().map(|&(id, _)| id).collect();
    let given_facts: BTreeSet<_> = run.given_sources.iter().map(|&(_, id)| id).collect();
    let selected =
        |fact: &nd::Fact| Some(fact.id()) == previous || given_facts.contains(&fact.id());
    if given_assumptions.len() != context.assumptions().len()
        || context.facts().iter().any(|fact| !selected(fact))
    {
        let mut focused = context.clone();
        focused.facts.retain(selected);
        let result = attempt(
            &focused,
            Some(&given_assumptions),
            context,
            conclusion,
            prepared,
            sizing,
            run,
        );
        if result.0.is_ok() {
            return result;
        }
    }
    attempt(context, None, context, conclusion, prepared, sizing, run)
}

fn attempt(
    search_context: &nd::ProofContext,
    selected_assumptions: Option<&BTreeSet<nd::AssumptionId>>,
    context: &nd::ProofContext,
    conclusion: &nd::CheckedFormula,
    prepared: Option<&PreparedExpression>,
    sizing: SearchSizing,
    run: &mut ValidationRun,
) -> (Result<nd::Derivation, String>, StepValidationData) {
    let mut validation = StepValidationData::default();
    let result = search(
        search_context,
        conclusion,
        sizing,
        &run.timings,
        selected_assumptions,
    )
    .map_err(|error| format!("SMT proof search: {error}."))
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
            Err("Could not establish definedness for the SMT proof.".into())
        }
    });
    (result, validation)
}

fn search(
    context: &nd::ProofContext,
    conclusion: &nd::CheckedFormula,
    sizing: SearchSizing,
    timings: &Timings,
    selected_assumptions: Option<&BTreeSet<nd::AssumptionId>>,
) -> Result<nd::Derivation, SearchError> {
    let search_timings = Timings::default();
    search_timings.set_enabled(timings.enabled());
    let result = nd::smt_backend::find_proof_with_assumptions(
        context,
        conclusion.written(),
        &CheckedConclusion(conclusion),
        sizing,
        &search_timings,
        selected_assumptions,
    );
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
