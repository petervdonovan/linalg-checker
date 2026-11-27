use super::*;
use crate::{
    Binop, Range, SeqOp,
    smt_dt::bounded::{Group, Traversal},
    type_resolver::{MaybeTyped, TypedMetadata, analyze_expression},
    visit::{self, Visit},
};

pub(super) struct Judgment {
    pub(super) value: Datatype,
    pub(super) dependencies: BTreeSet<usize>,
    variables: BTreeSet<Variable>,
}

#[derive(Default)]
struct Terms(Vec<Expr<TypedMetadata>>);

impl Visit<TypedMetadata> for Terms {
    fn visit_expr(&mut self, term: &Expr<TypedMetadata>) {
        if !matches!(term.raw, RawExpr::Type(_) | RawExpr::BoundNatural(_))
            && term.meta.get_type().is_ok()
        {
            self.0.push(term.clone());
        }
        if !matches!(term.raw, RawExpr::Finop(Finop::Forall | Finop::Exists, _)) {
            visit::visit_expr(self, term);
        }
    }

    fn visit_raw_expr_seqop(
        &mut self,
        _: &SeqOp,
        range: &Range<TypedMetadata>,
        _: &Expr<TypedMetadata>,
    ) {
        self.visit_expr(&range.from);
        self.visit_expr(&range.to);
    }

    fn visit_raw_expr_set_comprehension(
        &mut self,
        _: &Variable,
        domain: &TypeExpr<TypedMetadata>,
        _: &Expr<TypedMetadata>,
    ) {
        self.visit_type_expr(domain);
    }

    fn visit_type_expr(&mut self, ty: &TypeExpr<TypedMetadata>) {
        if let TypeExpr::Seq(_, length) = ty {
            self.visit_expr(length);
        } else {
            visit::visit_type_expr(self, ty);
        }
    }
}

pub(super) fn judgments(
    context: &ProofContext,
    goal: &CheckedFormula,
    expressions: &mut ExprDatatype,
    proofs: &ProofDatatype,
    bounds: ExpressionLimits,
    ambient: &BTreeMap<AssumptionId, usize>,
    namespace: &str,
) -> Result<Vec<Judgment>, SearchError> {
    let mut terms = Terms::default();
    let occupied = context.types.types.keys().cloned().collect();
    terms.visit_expr(goal.analyzed());
    for fact in context.facts() {
        terms.visit_expr(&crate::type_resolver::avoid_bound_collisions(
            fact.formula().analyzed(),
            &occupied,
        ));
    }

    let mut seen = std::collections::HashSet::new();
    let mut rows = Vec::new();
    for term in terms.0 {
        let written = term.with_default_metadata();
        if !seen.insert(written.clone()) {
            continue;
        }
        // Recompute the type in the ambient environment. A type inherited from
        // analysis inside a binder is never promoted into a contextual fact.
        let Ok(ty) = analyze_expression(context.types(), &written).and_then(|t| t.meta.get_type())
        else {
            continue;
        };
        let term = match expressions.encode_checked(&term) {
            Ok(term) => term,
            Err(smt_dt::Error::Unsupported(_) | smt_dt::Error::ArityLimit { .. }) => continue,
            Err(error) => return Err(error.into()),
        };
        let ty_expression = Expr::new(RawExpr::Type(ty.clone()));
        let variables = context.variables_with_types(crate::formula::free_variables(
            [&written, &ty_expression].into_iter(),
        ));
        let mut dependencies = BTreeSet::new();
        for witness in &context.witnesses {
            if !variables.is_disjoint(&witness.variables) {
                dependencies.insert(ambient[&witness.assumption]);
            }
        }
        let ty = expressions.encode_scoped_type(&ty)?;
        rows.push((term, ty, variables, dependencies));
    }

    let traversal = Traversal::new(expressions, &format!("{namespace}.judgments"));
    let mut judgments = Vec::new();
    let mut encoded = std::collections::HashSet::new();
    for (term, ty, variables, dependencies) in rows {
        let value = proofs.judgment(&term, &ty);
        if traversal.concrete(&term, bounds.term).is_some()
            && traversal.concrete(&ty, bounds.ty).is_some()
            && encoded.insert(value.clone())
        {
            judgments.push(Judgment {
                value,
                dependencies,
                variables,
            });
        }
    }
    Ok(judgments)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn constraints(
    solver: &Solver,
    expressions: &ExprDatatype,
    proofs: &ProofDatatype,
    traversal: &Traversal<'_>,
    target: &Datatype,
    target_group: &Group,
    slots: &[Datatype],
    leaves: &[Leaf],
    judgments: &[Judgment],
    capacity: usize,
    max_premises: usize,
) -> Result<(Vec<Bool>, Vec<Datatype>), SearchError> {
    let mut assertions = Vec::new();
    let mut candidates = Vec::new();
    let mut allowed = Vec::new();
    for leaf in leaves {
        let root = proofs.conclusion(&leaf.value)?.simplify();
        if leaf.premise.is_some() {
            if let Some(group) = traversal.concrete(&root, capacity) {
                allowed.push(leaf.value.clone());
                candidates.push((&leaf.value, group, None));
            }
        } else {
            // A used temporary formula is a subformula of the rule that
            // discharges it. It needs its own routing slots only as a source.
            allowed.push(leaf.value.clone());
            if slots.len() > 1 && !judgments.is_empty() && max_premises >= 2 {
                let selected = Bool::fresh_const("temporary_quantified_source");
                let group = traversal.symbolic(&root, &selected, capacity, &mut assertions);
                candidates.push((&leaf.value, group, Some(selected)));
            }
        }
    }
    allowed.extend(judgments.iter().map(|j| j.value.clone()));

    let mut groups = Vec::new();
    for (index, slot) in slots.iter().enumerate() {
        if index == 0 {
            // Proof BFS fixes an active slot zero to the query root.
            groups.push(target_group.clone());
        } else {
            let root = proofs.conclusion(slot)?;
            groups.push(traversal.symbolic(
                &root,
                &proofs.is_inference(slot)?,
                capacity,
                &mut assertions,
            ));
        }
    }
    candidates.extend(
        slots
            .iter()
            .zip(groups.iter().cloned())
            .map(|(slot, group)| (slot, group, None)),
    );

    let mut rules = Vec::new();
    for (index, (slot, own_group)) in slots.iter().zip(&groups).enumerate() {
        if judgments.is_empty() || max_premises < 2 {
            rules.push(Bool::from_bool(false));
            continue;
        }
        let conclusion = if index == 0 {
            target.clone()
        } else {
            proofs.conclusion(slot)?
        };
        let (shape, premises) = proofs.premise_cases(slot, 2)?.pop().unwrap();
        let major = proofs.conclusion(&premises[0])?;
        let (term, ty) = proofs.judgment_fields(&premises[1]);
        let (forall, forall_domain, forall_body) = expressions.binder(&major, Finop::Forall)?;
        let (exists, exists_domain, exists_body) =
            expressions.binder(&conclusion, Finop::Exists)?;
        let evidence = proofs.is_judgment(&premises[1])?;
        let formula = proofs.is_judgment(&premises[0])?.not();
        let application = |rule, kind, domain: Datatype| -> Result<Bool, smt_dt::Error> {
            Ok(Bool::and(&[
                shape.clone(),
                formula.clone(),
                evidence.clone(),
                kind,
                ty.eq(domain),
                slot.eq(proofs.inference(&conclusion, rule, &premises)?),
            ]))
        };
        let elimination = application(ProofRule::UniversalElimination, forall, forall_domain)?;
        let introduction =
            application(ProofRule::ExistentialIntroduction, exists, exists_domain)?.simplify();
        // The root has a concrete group, so its introduction branch can use
        // those slots directly. Substitution still depends on the SMT witness.
        let separate_introduction = index == 0;
        if separate_introduction && introduction.as_bool() != Some(false) {
            traversal.opening(
                &introduction,
                own_group,
                &exists_body.simplify(),
                &term,
                &major,
                &mut assertions,
            );
        }
        let shared_introduction = if separate_introduction {
            Bool::from_bool(false)
        } else {
            introduction.clone()
        };
        let enabled = Bool::or(&[elimination.clone(), shared_introduction.clone()]);
        let selected = Group {
            slots: (0..capacity)
                .map(|_| traversal.fresh("substitution_source"))
                .collect(),
        };
        for value in &selected.slots {
            assertions.push(enabled.not().implies(value.eq(traversal.empty())));
        }
        let mut sources = Vec::new();
        for (candidate, group, guard) in &candidates {
            let matches = premises[0].eq(*candidate);
            let pick = Bool::and(&[elimination.clone(), matches.clone()]);
            if let Some(guard) = guard {
                assertions.push(pick.implies(guard));
            }
            for (value, source) in selected.slots.iter().zip(&group.slots) {
                assertions.push(pick.implies(value.eq(source)));
            }
            sources.push(matches);
        }
        assertions.push(elimination.implies(Bool::or(&sources)));
        for (value, source) in selected.slots.iter().zip(&own_group.slots) {
            assertions.push(shared_introduction.implies(value.eq(source)));
        }
        traversal.opening(
            &enabled,
            &selected,
            &elimination.ite(&forall_body, &exists_body),
            &term,
            &elimination.ite(&conclusion, &major),
            &mut assertions,
        );
        rules.push(Bool::or(&[elimination, introduction]));
    }
    for assertion in assertions {
        solver.assert(assertion);
    }
    Ok((rules, allowed))
}

pub(super) fn decode_judgment(
    decoder: &mut Decoder<'_, '_>,
    value: &Datatype,
    term: &Datatype,
    ty: &Datatype,
) -> Result<(ProofInput, BTreeSet<usize>), SearchError> {
    let query = decoder.query;
    let invalid = || SearchError::InvalidModel("invalid type judgment".into());
    let registered = query
        .judgments
        .iter()
        .find(|j| j.value == *value)
        .ok_or_else(invalid)?;
    let term = query.expressions.surface(term).map_err(model_error)?;
    let ty = query.expressions.surface_type(ty).map_err(model_error)?;
    let actual = analyze_expression(query.context.types(), &term)
        .and_then(|t| t.meta.get_type())
        .map_err(|_| invalid())?;
    // The registered judgment carries the authoritative normalized roots.
    // Compare types in that syntax so alpha-renaming of internal binders is immaterial.
    let mut codec = ExprDatatype::scoped("nd_judgment_replay", query.limits.max_finop_arity);
    if codec.encode_scoped_type(&actual)? != codec.encode_scoped_type(&ty)? {
        return Err(invalid());
    }
    decoder
        .judgment_variables
        .extend(registered.variables.iter().cloned());
    let meaning = Expr::new(RawExpr::Binop(
        Binop::ElementOf,
        term,
        Expr::new(RawExpr::Type(ty)),
    ));
    Ok((
        ProofInput::local(meaning, NaturalDeductionProof::External),
        registered.dependencies.clone(),
    ))
}

pub(super) fn replay(
    query: &Query<'_>,
    rule: ProofRule,
    conclusion: &Datatype,
    meaning: &Expr<()>,
    children: &[Datatype],
    mut inputs: Vec<ProofInput>,
) -> Result<NaturalDeductionProof, SearchError> {
    let invalid = || SearchError::InvalidModel("invalid quantified inference".into());
    let [formula_child, judgment_child] = children else {
        return Err(invalid());
    };
    let (term, ty) = query.proofs.judgment_fields(judgment_child);
    let major = query.proofs.conclusion(formula_child)?.simplify();
    let (quantified, opened, op) = if rule == ProofRule::UniversalElimination {
        (&major, conclusion, Finop::Forall)
    } else {
        (conclusion, &major, Finop::Exists)
    };
    let (guard, domain, body) = query.expressions.binder(quantified, op)?;
    if guard.simplify().as_bool() != Some(true)
        || domain.simplify() != ty.simplify()
        || !query
            .expressions
            .replay_matches(&body.simplify(), &term.simplify(), opened)
            .map_err(model_error)?
    {
        return Err(invalid());
    }
    let judgment = inputs.pop().unwrap();
    let formula = inputs.pop().unwrap();
    let quantified = if op == Finop::Forall {
        formula.conclusion()
    } else {
        meaning
    };
    let RawExpr::Finop(_, values) = &quantified.raw else {
        return Err(invalid());
    };
    let RawExpr::Binop(Binop::ElementOf, variable, _) = &values.first().ok_or_else(invalid)?.raw
    else {
        return Err(invalid());
    };
    let RawExpr::Variable(variable) = &variable.raw else {
        return Err(invalid());
    };
    let assignments = BTreeMap::from([(
        variable.clone(),
        query
            .expressions
            .surface(&term.simplify())
            .map_err(model_error)?,
    )]);
    if op == Finop::Forall {
        Ok(NaturalDeductionProof::UniversalElimination {
            source: formula,
            premises: vec![judgment],
            assignments,
        })
    } else {
        Ok(NaturalDeductionProof::ExistentialIntroduction {
            premises: vec![formula, judgment],
            assignments,
        })
    }
}
