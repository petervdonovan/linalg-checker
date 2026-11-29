use super::*;
use crate::{
    Binop, Range, SeqOp,
    type_resolver::{MaybeTyped, TypedMetadata, analyze_expression},
    visit::{self, Visit},
};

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

pub(super) struct Seed {
    pub term: Datatype,
    pub ty: Datatype,
    pub variables: BTreeSet<Variable>,
    pub dependencies: BTreeSet<usize>,
}

pub(super) fn judgment_seeds(
    context: &ProofContext,
    goal: &CheckedFormula,
    expressions: &mut ExprDatatype,
    ambient: &BTreeMap<AssumptionId, usize>,
) -> Result<Vec<Seed>, SearchError> {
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
        rows.push(Seed {
            term,
            ty,
            variables,
            dependencies,
        });
    }

    Ok(rows)
}

pub(super) fn checked_judgment_formula(
    context: &ProofContext,
    codec: &ExprDatatype,
    term: &Datatype,
    ty: &Datatype,
) -> Result<Expr<()>, SearchError> {
    let invalid = || SearchError::InvalidModel("invalid type judgment".into());
    let term = codec.surface(term).map_err(model_error)?;
    let ty = codec.surface_type(ty).map_err(model_error)?;
    let actual = analyze_expression(context.types(), &term)
        .and_then(|t| t.meta.get_type())
        .map_err(|_| invalid())?;
    // The registered judgment carries the authoritative normalized roots.
    // Compare types in that syntax so alpha-renaming of internal binders is immaterial.
    let mut codec = match codec.max_finop_arity() {
        Some(arity) => ExprDatatype::scoped("nd_judgment_replay", arity),
        None => ExprDatatype::scoped_unbounded("nd_judgment_replay"),
    };
    if codec.encode_scoped_type(&actual)? != codec.encode_scoped_type(&ty)? {
        return Err(invalid());
    }
    let meaning = Expr::new(RawExpr::Binop(
        Binop::ElementOf,
        term,
        Expr::new(RawExpr::Type(ty)),
    ));
    Ok(meaning)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn instantiated_proof(
    codec: &ExprDatatype,
    rule: ProofRule,
    conclusion: &Datatype,
    meaning: &Expr<()>,
    major: &Datatype,
    term: &Datatype,
    ty: &Datatype,
    formula: ProofInput,
    judgment: ProofInput,
) -> Result<NaturalDeductionProof, SearchError> {
    let invalid = || SearchError::InvalidModel("invalid quantified inference".into());
    let (quantified, opened, op) = if rule == ProofRule::UniversalElimination {
        (major, conclusion, Finop::Forall)
    } else {
        (conclusion, major, Finop::Exists)
    };
    let (guard, domain, body) = codec.binder(quantified, op)?;
    if guard.simplify().as_bool() != Some(true)
        || domain.simplify() != ty.simplify()
        || !codec
            .replay_matches(&body.simplify(), &term.simplify(), opened)
            .map_err(model_error)?
    {
        return Err(invalid());
    }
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
        codec.surface(&term.simplify()).map_err(model_error)?,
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

pub(super) fn judgment_formula(
    expressions: &ExprDatatype,
    term: &Datatype,
    ty: &Datatype,
) -> Result<Expr<()>, SearchError> {
    Ok(Expr::new(RawExpr::Binop(
        Binop::ElementOf,
        expressions.surface(term).map_err(model_error)?,
        Expr::new(RawExpr::Type(
            expressions.surface_type(ty).map_err(model_error)?,
        )),
    )))
}
