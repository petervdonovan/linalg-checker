//! Symbolic, statement-ordered validation. Concrete solvers are local to fallback
//! checks. Each written claim is checked before it becomes a premise.
use super::*;
use crate::natural_deduction as nd;
use crate::type_resolver::MaybeTyped;

mod smt_proof;

#[derive(Default)]
pub(super) struct LoweringCache {
    entries: BTreeMap<nd::InterpretationId, Result<Rc<PreparedExpression>, TypeError>>,
}
impl LoweringCache {
    fn lower(
        &mut self,
        types: &SymbolicTypeEnvironment,
        formula: &nd::CheckedFormula,
    ) -> Result<Rc<PreparedExpression>, TypeError> {
        self.entries
            .entry(formula.id())
            .or_insert_with(|| {
                let normalized = crate::type_resolver::avoid_bound_collisions(
                    formula.analyzed(),
                    &types.types.keys().cloned().collect(),
                );
                prepare_expression(types, &normalized.with_default_metadata::<()>(), POSITIVE)
                    .map(Rc::new)
            })
            .clone()
    }
    fn seed(&mut self, formula: &nd::CheckedFormula, prepared: PreparedExpression) {
        self.entries
            .entry(formula.id())
            .or_insert_with(|| Ok(Rc::new(prepared)));
    }
}
struct LexicalInterpreter<'a> {
    givens: &'a [PreparedExpression],
    max_dimension: u64,
    timings: &'a Timings,
}
impl nd::FormulaInterpreter for LexicalInterpreter<'_> {
    fn check(
        &self,
        context: &nd::ProofContext,
        written: &Expr<()>,
    ) -> Result<nd::CheckedFormula, TypeError> {
        let meaning = crate::preprocessing::interpret_formula(
            &context.types,
            written,
            self.givens,
            self.max_dimension,
            self.timings,
        )?;
        nd::CheckedFormula::from_interpreted(context, written, meaning)
    }
}
fn context_error(error: nd::ContextError) -> ArgumentValidationError {
    ShapeError::InvalidTyping(error.to_string()).into()
}
fn checked_alternatives(
    context: &nd::ProofContext,
    prepared: &PreparedExpression,
) -> Result<Vec<nd::CheckedFormula>, TypeError> {
    prepared
        .expression
        .meta
        .alternatives()
        .iter()
        .map(|e| context.check(e))
        .collect()
}

#[derive(Default)]
pub(super) struct ClaimOutcome {
    pub validated: bool,
    pub fact: Option<nd::FactId>,
}

fn error_check(validation: &mut StepValidationData, error: ModelFindingError) {
    validation.checks.push(StepCheck::Error {
        environment: Rc::new(Environment::default()),
        error,
    });
}
fn prepared_facts(
    context: &nd::ProofContext,
    run: &mut ValidationRun,
) -> Result<Vec<(Expr<()>, PreparedExpression)>, ModelFindingError> {
    let mut facts = Vec::new();
    for fact in context.facts() {
        match run.lowering.lower(&context.types, &fact.formula) {
            Ok(prepared) => facts.push((fact.expression.clone(), (*prepared).clone())),
            Err(TypeError::Unsupported(_)) if contains_quantifier(&fact.formula.meaning()) => {}
            Err(error) => return Err(ModelFindingError::from_type(error)),
        }
    }
    Ok(facts)
}

fn solver_for(
    environment: &Environment,
    facts: &[(Expr<()>, PreparedExpression)],
    run: &mut ValidationRun,
) -> Result<(Solver, Vec<TrackedFact>), ModelFindingError> {
    let mut solver = crate::z3_utils::value_solver();
    assert_natural_assignment(&solver, environment);
    let mut tracked = Vec::new();
    for (sentence, prepared) in facts {
        let assertion = lower_prepared_boolean(environment, prepared)?;
        track_assertions(
            &mut solver,
            &[assertion],
            sentence.clone(),
            &mut tracked,
            &mut run.next_tracker,
        )?;
    }
    Ok((solver, tracked))
}
fn feasible(
    context: &nd::ProofContext,
    run: &mut ValidationRun,
) -> Result<(bool, bool), ArgumentValidationError> {
    let extensions = goal_environment_extensions(
        &Environment::default(),
        &context.types,
        &run.givens,
        &[],
        run.max_dimension,
        &run.timings,
    )?;
    let facts = run
        .lexical_expressions
        .iter()
        .cloned()
        .zip(run.givens.iter().cloned())
        .collect::<Vec<_>>();
    for environment in extensions.environments {
        let (solver, _) = solver_for(&environment, &facts, run)?;
        match run.timings.check(&solver, "z3_real_ms") {
            SatResult::Sat => return Ok((true, extensions.exhaustive)),
            SatResult::Unknown => return Ok((true, false)),
            SatResult::Unsat => {}
        }
    }
    Ok((false, extensions.exhaustive))
}

fn initialize_scope(
    goal: &mut Goal,
    context: &mut nd::ProofContext,
    run: &mut ValidationRun,
    forced: Option<(&Variable, u64)>,
) -> Result<(BTreeSet<Variable>, BTreeSet<nd::AssumptionId>), String> {
    context.enter_scope();
    let mut introduced = BTreeSet::new();
    let mut assumptions = BTreeSet::new();
    if let Some((variable, _)) = forced {
        if context.types.types.contains_key(variable) {
            return Err(format!(
                "induction-step binder {} collides with its enclosing scope",
                variable.z3_name()
            ));
        }
        context.declare_parameter(variable.clone(), TypeExpr::Nat);
        introduced.insert(variable.clone());
    }
    let ordinary_givens = goal
        .givens
        .iter()
        .filter(|given| !contains_quantifier(given));
    // Resolve a scope's declarations together when numeric subscripts can name
    // parameters. The givens still enter the proof in source order.
    let mut scope_declarations = if ordinary_givens
        .clone()
        .any(crate::type_resolver::contains_numeric_subscript)
    {
        let givens = ordinary_givens.cloned().collect::<Vec<_>>();
        let (types, resolved) =
            infer_declaration_types(&context.types, &givens).map_err(|e| e.to_string())?;
        Some((types, resolved.into_iter()))
    } else {
        None
    };
    for given in &goal.givens {
        let meaning = if contains_quantifier(given) {
            given.clone()
        } else {
            let inferred;
            let (types, resolved) = if let Some((types, givens)) = &mut scope_declarations {
                (&*types, givens.next().expect("one resolution per given"))
            } else {
                let (types, mut givens) =
                    infer_declaration_types(&context.types, std::slice::from_ref(given))
                        .map_err(|e| e.to_string())?;
                inferred = types;
                (&inferred, givens.pop().expect("one resolution per given"))
            };
            for variable in free_variables(std::iter::once(&resolved)) {
                if context.types.types.contains_key(&variable) {
                    continue;
                }
                let ty = types.types.get(&variable).cloned().ok_or_else(|| {
                    format!(
                        "missing inferred type for introduced variable {}",
                        variable.z3_name()
                    )
                })?;
                context.declare_parameter(variable.clone(), ty);
                introduced.insert(variable);
            }
            resolved
        };
        let meaning = crate::preprocessing::interpret_formula(
            &context.types,
            &meaning,
            &run.givens,
            run.max_dimension,
            &run.timings,
        )
        .map_err(|e| e.to_string())?;
        let checked = nd::CheckedFormula::from_interpreted(context, given, meaning)
            .map_err(|e| e.to_string())?;
        if let Ok(spec) = QuantifierSpec::from_analyzed(checked.analyzed())
            && !spec.questionable.is_empty()
        {
            goal.validation
                .checks
                .push(StepCheck::QuestionableQuantifier {
                    premises: spec.questionable,
                });
        }
        let prepared = match run.lowering.lower(&context.types, &checked) {
            Ok(p) => Some(p),
            Err(TypeError::Unsupported(_)) if contains_quantifier(&checked.meaning()) => None,
            Err(error) => return Err(error.to_string()),
        };
        let views = prepared
            .as_ref()
            .map(|p| checked_alternatives(context, p))
            .transpose()
            .map_err(|e| e.to_string())?
            .unwrap_or_default();
        let source = context
            .assume_with_fact(checked, views)
            .map_err(|e| e.to_string())?;
        assumptions.insert(source.0);
        run.given_sources.push(source);
        if let Some(prepared) = prepared {
            run.lexical_expressions.push(given.clone());
            run.givens.push((*prepared).clone());
        }
    }
    if let Some((variable, start)) = forced {
        let bound = natural_lower_bound(variable, start);
        let prepared = prepare_expression_with_premises(
            &context.types,
            &bound,
            POSITIVE,
            &run.givens,
            run.max_dimension,
            &run.timings,
        )
        .map_err(|e| e.to_string())?;
        run.lexical_expressions.push(bound.clone());
        run.givens.push(prepared);
        let checked = context.check(&bound).map_err(|e| e.to_string())?;
        let source = context
            .assume_with_fact(checked, Vec::new())
            .map_err(|e| e.to_string())?;
        assumptions.insert(source.0);
        run.given_sources.push(source);
    }
    Ok((introduced, assumptions))
}

pub(super) fn validate_goal(
    goal: &mut Goal,
    parent: &mut nd::ProofContext,
    run: &mut ValidationRun,
    forced: Option<(&Variable, u64)>,
) -> Result<ClaimOutcome, ArgumentValidationError> {
    let result = validate_goal_inner(goal, parent, run, forced);
    run.report_progress(
        true,
        &goal.conclusion,
        &goal.validation,
        result.as_ref().err(),
    );
    result
}

fn validate_goal_inner(
    goal: &mut Goal,
    parent: &mut nd::ProofContext,
    run: &mut ValidationRun<'_, '_>,
    forced: Option<(&Variable, u64)>,
) -> Result<ClaimOutcome, ArgumentValidationError> {
    if goal.tactic.is_some() {
        return validate_induction(goal, parent, run);
    }
    let scope_len = run.givens.len();
    let source_len = run.given_sources.len();
    let mut context = parent.clone();
    let initialized = initialize_scope(goal, &mut context, run, forced);
    let result = (|| {
        let (introduced, assumptions) = match initialized {
            Ok(value) => value,
            Err(message) => {
                goal.validation
                    .checks
                    .push(StepCheck::QuantifierInconclusive { message });
                return Ok(ClaimOutcome::default());
            }
        };
        let (possible, exhaustive) = feasible(&context, run)?;
        if !possible {
            record_inconsistent_givens(goal, exhaustive, run.max_dimension);
            return Ok(ClaimOutcome::default());
        }
        goal.validation.givens_feasible = true;
        let mut previous = None;
        for (index, item) in goal.steps.iter_mut().enumerate() {
            previous = run.at_step(index, |run| match item {
                ArgumentItem::Sentence(step) => validate_step(step, &mut context, run, previous),
                ArgumentItem::Goal(child) => {
                    validate_goal(child, &mut context, run, None).map(|outcome| outcome.fact)
                }
            })?;
        }
        let conclusion = validate_claim(
            &goal.conclusion,
            &mut goal.validation,
            &mut context,
            run,
            previous,
        )?;
        // Export independent internal facts even when the requested conclusion failed.
        parent
            .import_delta(context.export_delta(parent).map_err(context_error)?)
            .map_err(context_error)?;
        let exported = conclusion.fact.and_then(|id| {
            export_goal(
                goal,
                &context,
                parent,
                &introduced,
                &assumptions,
                run,
                scope_len,
                id,
            )
        });
        Ok(ClaimOutcome {
            validated: conclusion.validated,
            fact: exported,
        })
    })();
    run.givens.truncate(scope_len);
    run.lexical_expressions.truncate(scope_len);
    run.given_sources.truncate(source_len);
    result
}

fn validate_step(
    step: &mut ArgumentStep,
    context: &mut nd::ProofContext,
    run: &mut ValidationRun<'_, '_>,
    previous: Option<nd::FactId>,
) -> Result<Option<nd::FactId>, ArgumentValidationError> {
    let result = validate_claim(&step.sentence, &mut step.validation, context, run, previous);
    run.report_progress(
        false,
        &step.sentence,
        &step.validation,
        result.as_ref().err(),
    );
    result.map(|outcome| outcome.fact)
}

#[allow(clippy::too_many_arguments)]
fn export_goal(
    goal: &Goal,
    context: &nd::ProofContext,
    parent: &mut nd::ProofContext,
    introduced: &BTreeSet<Variable>,
    discharged: &BTreeSet<nd::AssumptionId>,
    run: &mut ValidationRun,
    scope_len: usize,
    conclusion_id: nd::FactId,
) -> Option<nd::FactId> {
    let givens = discharged
        .iter()
        .map(|id| {
            let a = &context.assumptions()[id];
            crate::type_resolver::avoid_bound_collisions(
                a.formula.analyzed(),
                &context.types.types.keys().cloned().collect(),
            )
            .with_default_metadata()
        })
        .collect::<Vec<Expr<()>>>();
    let fact = context
        .facts()
        .iter()
        .find(|f| f.id == conclusion_id)
        .expect("accepted conclusion is visible");
    let conclusion = crate::type_resolver::avoid_bound_collisions(
        fact.formula.analyzed(),
        &context.types.types.keys().cloned().collect(),
    )
    .with_default_metadata();
    let meaning = exported_goal_expression(introduced, &givens, &conclusion);
    let written = exported_goal_expression(introduced, &goal.givens, &goal.conclusion);
    let Ok(checked) = nd::CheckedFormula::from_interpreted(parent, &written, meaning.clone())
    else {
        return None;
    };
    let mut proofs = Vec::new();
    for source in &fact.derivations {
        let mut d = (**source).clone();
        d.assumptions.retain(|a| !discharged.contains(a));
        d.required_variables.retain(|v| !introduced.contains(v));
        if !d
            .assumptions
            .iter()
            .all(|a| parent.assumptions().contains_key(a))
            || !d
                .required_variables
                .iter()
                .all(|v| parent.types.types.contains_key(v))
        {
            continue;
        }
        d.proof = nd::NaturalDeductionProof::ScopedGoal {
            givens: goal.givens.clone(),
            conclusion: goal.conclusion.clone(),
            cases: vec![source.id],
        };
        parent.refresh_scopes(&mut d, checked.free_variables());
        proofs.push(d);
    }
    if proofs.is_empty() {
        return None;
    }
    if !contains_quantifier(&meaning)
        && let Ok(prepared) = run.lowering.lower(&context.types, &fact.formula)
    {
        run.lowering.seed(
            &checked,
            (*prepared).clone().under_givens(&run.givens[scope_len..]),
        );
    }
    parent.record(checked, Vec::new(), proofs).ok()
}

fn validate_induction(
    goal: &mut Goal,
    parent: &mut nd::ProofContext,
    run: &mut ValidationRun,
) -> Result<ClaimOutcome, ArgumentValidationError> {
    let Tactic::Induction { variable } = goal.tactic.as_ref().unwrap();
    let variable = variable.clone();
    if parent.types.types.contains_key(&variable)
        || !free_variables(goal.givens.iter().chain(std::iter::once(&goal.conclusion)))
            .contains(&variable)
    {
        goal.validation.checks.push(StepCheck::InvalidTactic {
            message: format!(
                "the induction variable {} must be fresh and occur in the goal",
                variable.z3_name()
            ),
        });
        return Ok(ClaimOutcome::default());
    }
    let Some(start) = infer_induction_start(
        goal,
        &variable,
        &Environment::default(),
        &parent.types,
        &run.givens,
        run.max_dimension,
        &run.timings,
    )?
    else {
        goal.validation.checks.push(StepCheck::InvalidTactic {
            message: format!(
                "no admissible starting value for {} was found up to {}",
                variable.z3_name(),
                run.max_dimension
            ),
        });
        return Ok(ClaimOutcome::default());
    };
    // The induction goal's givens are a schema, not assumptions from which to
    // prove that same schema. Base/step scopes instantiate and type it themselves.
    let obligations = InductionObligations::new(goal, &variable, start);
    let mut context = parent.clone();
    let mut base = false;
    let mut step = false;
    let mut previous = None;
    for (index, item) in goal.steps.iter_mut().enumerate() {
        previous = run.at_step(index, |run| match item {
            ArgumentItem::Sentence(step) => validate_step(step, &mut context, run, previous),
            ArgumentItem::Goal(child) => {
                let is_base = obligations.matches_base(child);
                let is_step = obligations.matches_step(child);
                let outcome = validate_goal(
                    child,
                    &mut context,
                    run,
                    is_step.then_some((&variable, start)),
                )?;
                base |= is_base && outcome.validated && outcome.fact.is_some();
                step |= is_step && outcome.validated && outcome.fact.is_some();
                Ok(outcome.fact)
            }
        })?;
    }
    if base && step {
        goal.validation.environments_exhaustive = true;
        goal.validation.givens_feasible = true;
        goal.validation.checks.push(StepCheck::TacticEstablished);
        let mut schema_givens = vec![Expr::new(RawExpr::Binop(
            Binop::ElementOf,
            Expr::new(RawExpr::Variable(variable.clone())),
            Expr::new(RawExpr::Type(TypeExpr::Nat)),
        ))];
        if start > 0 {
            schema_givens.push(natural_lower_bound(&variable, start));
        }
        schema_givens.extend(goal.givens.iter().cloned());
        let statement = scoped_goal_expression(&schema_givens, &goal.conclusion);
        let checked = context
            .check(&statement)
            .map_err(ModelFindingError::from_type)?;
        let fact = context
            .record_external_with_proof(
                checked,
                Vec::new(),
                nd::NaturalDeductionProof::ScopedGoal {
                    givens: goal.givens.clone(),
                    conclusion: goal.conclusion.clone(),
                    cases: Vec::new(),
                },
            )
            .map_err(context_error)?;
        parent
            .import_delta(context.export_delta(parent).map_err(context_error)?)
            .map_err(context_error)?;
        return Ok(ClaimOutcome {
            validated: true,
            fact: parent
                .facts()
                .iter()
                .any(|f| f.id() == fact)
                .then_some(fact),
        });
    }
    goal.validation.checks.push(StepCheck::IncompleteSubgoals {
        expected: [
            (!base).then_some(obligations.base),
            (!step).then_some(obligations.step),
        ]
        .into_iter()
        .flatten()
        .collect(),
    });
    let scope_len = run.givens.len();
    let source_len = run.given_sources.len();
    let mut schema = context.clone();
    let initialized = initialize_scope(goal, &mut schema, run, Some((&variable, start)));
    let result = (|| match initialized {
        Ok((introduced, assumptions)) => {
            let conclusion = validate_claim(
                &goal.conclusion,
                &mut goal.validation,
                &mut schema,
                run,
                previous,
            )?;
            let exported = conclusion.fact.and_then(|id| {
                export_goal(
                    goal,
                    &schema,
                    parent,
                    &introduced,
                    &assumptions,
                    run,
                    scope_len,
                    id,
                )
            });
            Ok(ClaimOutcome {
                validated: conclusion.validated,
                fact: exported,
            })
        }
        Err(message) => {
            goal.validation
                .checks
                .push(StepCheck::QuantifierInconclusive { message });
            Ok(ClaimOutcome::default())
        }
    })();
    run.givens.truncate(scope_len);
    run.lexical_expressions.truncate(scope_len);
    run.given_sources.truncate(source_len);
    result
}

fn check_definedness(
    prepared: &PreparedExpression,
    context: &nd::ProofContext,
    validation: &mut StepValidationData,
    run: &mut ValidationRun,
) -> Result<bool, ArgumentValidationError> {
    if prepared
        .side_conditions
        .iter()
        .all(|c| matches!(c.existence, crate::visit_mut::Existence::Guaranteed))
    {
        return Ok(true);
    }
    let facts = prepared_facts(context, run)?;
    let extensions = goal_environment_extensions(
        &Environment::default(),
        &context.types,
        &run.givens,
        std::slice::from_ref(prepared),
        run.max_dimension,
        &run.timings,
    )?;
    if !extensions.exhaustive {
        validation
            .checks
            .push(StepCheck::Unknown { environment: None });
        return Ok(false);
    }
    if extensions.environments.is_empty() {
        validation.checks.push(StepCheck::DimensionallyInvalid {
            environment: Rc::new(Environment::default()),
            declarations: Vec::new(),
        });
        return Ok(false);
    }
    for environment in extensions.environments {
        let environment = Rc::new(environment);
        let (mut solver, _) = solver_for(&environment, &facts, run)?;
        let lowered = lower_prepared_boolean(&environment, prepared)?;
        let warnings = check_step_existence(
            &mut solver,
            environment,
            &context.types,
            &lowered.side_conditions,
            &run.timings,
        )?;
        if !warnings.is_empty() {
            validation.checks.extend(warnings);
            return Ok(false);
        }
    }
    Ok(true)
}

fn validate_claim(
    sentence: &Expr<()>,
    validation: &mut StepValidationData,
    context: &mut nd::ProofContext,
    run: &mut ValidationRun,
    previous: Option<nd::FactId>,
) -> Result<ClaimOutcome, ArgumentValidationError> {
    let interpreter = LexicalInterpreter {
        givens: &run.givens,
        max_dimension: run.max_dimension,
        timings: &run.timings,
    };
    let result = if run.config.natural_deduction {
        let mut checks = quantifier::DimensionChecks {
            context,
            givens: &run.givens,
            timings: &run.timings,
            evidence: Vec::new(),
        };
        nd::follows_from_natural_deduction(context, sentence, &interpreter, &mut checks)
    } else {
        match nd::FormulaInterpreter::check(&interpreter, context, sentence) {
            Ok(conclusion) => nd::NaturalDeductionResult::NoMatch { conclusion },
            Err(error) => nd::NaturalDeductionResult::Invalid { error },
        }
    };
    let Some(checked) = result.checked().cloned() else {
        let nd::NaturalDeductionResult::Invalid { error } = result else {
            unreachable!()
        };
        if contains_quantifier(sentence) {
            validation.checks.push(StepCheck::QuantifierInconclusive {
                message: error.to_string(),
            });
        } else {
            error_check(validation, ModelFindingError::from_type(error));
        }
        return Ok(ClaimOutcome::default());
    };
    let mut checking_scope = std::borrow::Cow::Borrowed(&*context);
    let mut proof = match result {
        nd::NaturalDeductionResult::Established { derivations, .. } => Some(derivations),
        _ => None,
    };
    if let Some(ds) = &proof
        && let nd::NaturalDeductionProof::ExistentialElimination {
            introduced_types, ..
        } = ds[0].proof.inference()
    {
        let scope = checking_scope.to_mut();
        // Adopt the provisional binding scopes that were checked by the proposal.
        for (v, ty) in introduced_types {
            let id = checked.bindings()[v].0;
            scope.scopes.insert(id);
            scope.current_scope = id;
            scope.declare_parameter(v.clone(), ty.clone());
        }
    }
    let meaning = checked.meaning();
    let prepared = if !contains_quantifier(&meaning) {
        match run.lowering.lower(&checking_scope.types, &checked) {
            Ok(p) => Some(p),
            Err(error) => {
                error_check(validation, ModelFindingError::from_type(error));
                return Ok(ClaimOutcome::default());
            }
        }
    } else {
        None
    };
    let views = match prepared
        .as_ref()
        .map(|p| checked_alternatives(&checking_scope, p))
        .transpose()
    {
        Ok(v) => v.unwrap_or_default(),
        Err(error) => {
            error_check(validation, ModelFindingError::from_type(error));
            return Ok(ClaimOutcome::default());
        }
    };
    let validated_premises_only = run.config.validated_premises_only;
    let record_external = |context: &mut nd::ProofContext, checked, views, validated: bool| {
        let fact = if validated || !validated_premises_only {
            Some(
                context
                    .record_external(checked, views)
                    .map_err(context_error)?,
            )
        } else {
            None
        };
        Ok(ClaimOutcome { validated, fact })
    };
    if proof.is_none() && run.config.natural_deduction {
        for view in &views {
            let mut checks = quantifier::DimensionChecks {
                context,
                givens: &run.givens,
                timings: &run.timings,
                evidence: Vec::new(),
            };
            if let nd::NaturalDeductionResult::Established {
                mut derivations,
                conclusion: view_conclusion,
            } = nd::follows_from_natural_deduction(
                context,
                &view.meaning(),
                &nd::SurfaceInterpreter,
                &mut checks,
            ) {
                if view_conclusion.meaning() != meaning {
                    for d in &mut derivations {
                        d.proof = nd::NaturalDeductionProof::Reuse {
                            premise: nd::ProofInput::Local {
                                conclusion: view_conclusion.meaning(),
                                proof: Box::new(d.proof.clone()),
                            },
                            kind: nd::ReuseKind::Elaborated,
                        };
                    }
                }
                proof = Some(derivations);
                break;
            }
        }
    }
    let mut smt_failure = None;
    let mut smt_validation = StepValidationData::default();
    let mut smt_proof_found = false;
    if proof.is_none()
        && let Some(sizing) = run.config.natural_deduction_smt
    {
        let (result, diagnostics) = smt_proof::prove(
            context,
            &checked,
            prepared.as_deref(),
            previous,
            sizing,
            run,
            &mut validation.checks,
        );
        smt_validation = diagnostics;
        match result {
            Ok(derivation) => {
                proof = Some(vec![derivation]);
                smt_proof_found = true;
            }
            Err(error) => smt_failure = Some(error),
        }
    }
    if let Some(mut derivations) = proof {
        let opening = matches!(
            derivations[0].proof.inference(),
            nd::NaturalDeductionProof::ExistentialElimination { .. }
        );
        if !smt_proof_found
            && let nd::NaturalDeductionProof::UniversalElimination { assignments, .. } =
                derivations[0].proof.inference()
        {
            for term in assignments.values() {
                let reflexivity = Expr::new(RawExpr::CmpChain(CmpChain {
                    start: term.clone(),
                    assertions: vec![(Cmp::Eq, term.clone())],
                }));
                let term_checked = checking_scope
                    .check(&reflexivity)
                    .map_err(ModelFindingError::from_type)?;
                let term_prepared = run
                    .lowering
                    .lower(&checking_scope.types, &term_checked)
                    .map_err(ModelFindingError::from_type)?;
                if !check_definedness(&term_prepared, &checking_scope, validation, run)? {
                    return record_external(context, checked, views, false);
                }
            }
        }
        if !smt_proof_found
            && !opening
            && let Some(p) = &prepared
            && !check_definedness(p, &checking_scope, validation, run)?
        {
            return record_external(context, checked, views, false);
        }
        validation.environments_exhaustive = true;
        validation.checks.push(StepCheck::NaturalDeduction {
            proof: derivations[0].proof.clone(),
            conclusion: checked.meaning(),
        });
        if let Ok(spec) = QuantifierSpec::from_analyzed(checked.analyzed())
            && !spec.questionable.is_empty()
        {
            validation.checks.push(StepCheck::QuestionableQuantifier {
                premises: spec.questionable,
            });
        }
        drop(checking_scope);
        let id = if opening {
            context.open_witness(checked, views, derivations.remove(0))
        } else {
            context.record(checked, views, derivations)
        }
        .map_err(context_error)?;
        return Ok(ClaimOutcome {
            validated: true,
            fact: Some(id),
        });
    }
    drop(checking_scope);
    if !run.config.qf_ra {
        validation.checks.extend(smt_validation.checks);
        validation.checks.push(StepCheck::BackendInconclusive {
            message: smt_failure.unwrap_or_else(|| {
                if run.config.natural_deduction {
                    "Local natural deduction did not establish this claim.".into()
                } else {
                    "No claim validation backends are enabled.".into()
                }
            }),
        });
        return record_external(context, checked, views, false);
    }
    let accepted = if let Ok(spec) = QuantifierSpec::from_analyzed(checked.analyzed()) {
        if !spec.questionable.is_empty() {
            validation.checks.push(StepCheck::QuestionableQuantifier {
                premises: spec.questionable.clone(),
            });
        }
        match spec.kind {
            QuantifierKind::Exists => {
                validation.checks.push(StepCheck::QuantifierInconclusive {
                    message: "no common syntactic witness was established".into(),
                });
                false
            }
            QuantifierKind::Forall => bounded_universal(&spec, validation, context, run, previous)?,
        }
    } else if contains_quantifier(&meaning) {
        validation.checks.push(StepCheck::QuantifierInconclusive {
            message: "verification failed to handle the quantifiers in this formula".into(),
        });
        false
    } else {
        bounded_ordinary(&meaning, validation, context, run)?
    };
    // Concrete preparation can fail after the symbolic formula was checked.
    if validation
        .checks
        .iter()
        .any(|check| matches!(check, StepCheck::Error { .. }))
    {
        return Ok(ClaimOutcome::default());
    }
    if accepted
        && let Some(p) = &prepared
        && !check_definedness(p, context, validation, run)?
    {
        return record_external(context, checked, views, false);
    }
    record_external(context, checked, views, accepted)
}

fn bounded_ordinary(
    sentence: &Expr<()>,
    validation: &mut StepValidationData,
    context: &nd::ProofContext,
    run: &mut ValidationRun,
) -> Result<bool, ArgumentValidationError> {
    let facts = match prepared_facts(context, run) {
        Ok(f) => f,
        Err(e) => {
            error_check(validation, e);
            return Ok(false);
        }
    };
    let prepared_context = facts.iter().map(|(_, p)| p.clone()).collect::<Vec<_>>();
    let extensions = goal_environment_extensions(
        &Environment::default(),
        &context.types,
        &run.givens,
        &prepared_context,
        run.max_dimension,
        &run.timings,
    )?;
    validation.environments_exhaustive = extensions.exhaustive;
    if extensions.environments.is_empty() {
        validation.checks.push(StepCheck::DimensionallyInvalid {
            environment: Rc::new(Environment::default()),
            declarations: Vec::new(),
        });
        return Ok(false);
    }
    let mut accepted = true;
    for environment in extensions.environments {
        let environment = Rc::new(environment);
        let (mut solver, tracked) = solver_for(&environment, &facts, run)?;
        let result = validate_ordinary_claim(
            sentence,
            validation,
            &mut solver,
            environment,
            &context.types,
            &tracked,
            run,
            false,
        )?;
        accepted &= result.validated;
        if !accepted {
            break;
        }
    }
    accepted &= !validation.checks.iter().any(|c| {
        matches!(
            c,
            StepCheck::Unknown { .. }
                | StepCheck::MayBeUndefined { .. }
                | StepCheck::AssumedExistence { .. }
                | StepCheck::Error { .. }
        )
    });
    Ok(accepted)
}

fn bounded_universal(
    spec: &QuantifierSpec,
    validation: &mut StepValidationData,
    context: &nd::ProofContext,
    run: &mut ValidationRun,
    previous: Option<nd::FactId>,
) -> Result<bool, ArgumentValidationError> {
    let len = run.givens.len();
    let source_len = run.given_sources.len();
    let mut local = context.clone();
    local.enter_scope();
    for (v, t) in &spec.bindings {
        local.declare_parameter(v.clone(), t.clone());
    }
    let result = (|| {
        for premise in &spec.premises {
            if !contains_quantifier(premise) && !spec.is_binder_declaration(premise) {
                let prepared = prepare_expression_with_premises(
                    &local.types,
                    premise,
                    POSITIVE,
                    &run.givens,
                    run.max_dimension,
                    &run.timings,
                )
                .map_err(ModelFindingError::from_type)?;
                run.givens.push(prepared);
                run.lexical_expressions.push(premise.clone());
            }
            if !spec.is_binder_declaration(premise) {
                let checked = local.check(premise).map_err(ModelFindingError::from_type)?;
                let source = local
                    .assume_with_fact(checked, Vec::new())
                    .map_err(context_error)?;
                run.given_sources.push(source);
            }
        }
        let (possible, _) = feasible(&local, run)?;
        if !possible {
            validation.checks.push(StepCheck::VacuousQuantifier);
            return Ok(false);
        }
        validate_claim(&spec.body, validation, &mut local, run, previous)
            .map(|outcome| outcome.validated)
    })();
    run.givens.truncate(len);
    run.lexical_expressions.truncate(len);
    run.given_sources.truncate(source_len);
    result
}
