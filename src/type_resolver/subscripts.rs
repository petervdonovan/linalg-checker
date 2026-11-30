use std::collections::BTreeSet;

use crate::{
    Binop, Expr, Finop, LogicChain, Range, RawExpr, SeqOp, TypeExpr, Variable,
    enumerable_envspec::{ShapeError, infer_declaration_types},
    visit::{self, Visit},
    visit_mut::{self, VisitContext, VisitMut},
};

use super::{TypeError, TypeLookup};

pub(crate) fn numeric_subscript<Metadata>(raw: &RawExpr<Metadata>) -> Option<(&Variable, u64)> {
    let RawExpr::Binop(Binop::SingleSubscript, base, index) = raw else {
        return None;
    };
    let (RawExpr::Variable(base), RawExpr::NatLiteral(index)) = (&base.raw, &index.raw) else {
        return None;
    };
    base.non_numeric_subscript
        .is_empty()
        .then_some((base, *index))
}

pub(crate) fn contains_numeric_subscript<Metadata>(expression: &Expr<Metadata>) -> bool {
    #[derive(Default)]
    struct Finder(bool);
    impl<Metadata> Visit<Metadata> for Finder {
        fn visit_expr(&mut self, node: &Expr<Metadata>) {
            if numeric_subscript(&node.raw).is_some() {
                self.0 = true;
            } else if !self.0 {
                visit::visit_expr(self, node);
            }
        }
    }
    let mut finder = Finder::default();
    finder.visit_expr(expression);
    finder.0
}

pub(crate) fn resolve_numeric_subscripts(
    types: &dyn TypeLookup,
    expression: &Expr<()>,
    context: VisitContext,
) -> Result<(Expr<()>, BTreeSet<Variable>), TypeError> {
    if !contains_numeric_subscript(expression) {
        return Ok((expression.clone(), BTreeSet::new()));
    }
    let mut expression = expression.with_default_metadata();
    let mut visitor = LabelResolver {
        types,
        locals: Vec::new(),
        rewritten_bases: BTreeSet::new(),
        error: None,
    };
    visitor.visit_expr_mut(context, &mut expression);
    visitor
        .error
        .map_or(Ok((expression, visitor.rewritten_bases)), Err)
}

struct LabelResolver<'a> {
    types: &'a dyn TypeLookup,
    locals: Vec<(Variable, TypeExpr<()>)>,
    rewritten_bases: BTreeSet<Variable>,
    error: Option<TypeError>,
}

impl LabelResolver<'_> {
    fn type_of(&self, context: &VisitContext, variable: &Variable) -> Option<TypeExpr<()>> {
        self.locals
            .iter()
            .rev()
            .find(|(local, _)| local == variable)
            .map(|(_, ty)| ty.clone())
            .or_else(|| {
                context
                    .active_ranges
                    .iter()
                    .any(|range| &range.index_variable == variable)
                    .then_some(TypeExpr::Nat)
            })
            .or_else(|| self.types.type_of(variable))
    }
}

impl VisitMut<()> for LabelResolver<'_> {
    fn visit_expr_mut(&mut self, context: VisitContext, node: &mut Expr<()>) {
        if self.error.is_some() {
            return;
        }
        if let Some((base, index)) = numeric_subscript(&node.raw)
            && !matches!(self.type_of(&context, base), Some(TypeExpr::Seq(..)))
        {
            if !self.locals.iter().any(|(local, _)| local == base)
                && !context
                    .active_ranges
                    .iter()
                    .any(|range| &range.index_variable == base)
            {
                self.rewritten_bases.insert(base.clone());
            }
            let mut label = base.clone();
            label.non_numeric_subscript = index.to_string();
            node.get_mut().unwrap().raw = RawExpr::Variable(label);
            return;
        }
        visit_mut::visit_expr_mut(self, context, node);
    }

    fn visit_raw_expr_finop_mut(
        &mut self,
        context: VisitContext,
        op: &mut Finop,
        expressions: &mut Vec<Expr<()>>,
    ) {
        if !matches!(op, Finop::Forall | Finop::Exists)
            || !expressions.iter().any(contains_numeric_subscript)
        {
            visit_mut::visit_raw_expr_finop_mut(self, context, op, expressions);
            return;
        }
        let Some((body, premises)) = expressions.split_last_mut() else {
            return;
        };
        let lookup = |variable: &Variable| self.type_of(&context, variable);
        let (bindings, resolved) = match infer_declaration_types(&lookup, premises) {
            Ok(result) => result,
            Err(ShapeError::InvalidTyping(message)) => {
                self.error = Some(TypeError::InvalidDeclaration(message));
                return;
            }
            Err(_) => {
                self.error = Some(TypeError::Invalid(
                    "quantifier binder types could not be inferred",
                ));
                return;
            }
        };
        for (premise, meaning) in premises.iter_mut().zip(resolved) {
            *premise = meaning;
        }
        let depth = self.locals.len();
        self.locals.extend(bindings.types);
        self.visit_expr_mut(context, body);
        self.locals.truncate(depth);
    }

    fn visit_raw_expr_set_comprehension_mut(
        &mut self,
        context: VisitContext,
        variable: &mut Variable,
        domain: &mut TypeExpr<()>,
        predicate: &mut Expr<()>,
    ) {
        self.visit_type_expr_mut(context.clone(), domain);
        self.locals.push((variable.clone(), domain.clone()));
        self.visit_expr_mut(context, predicate);
        self.locals.pop();
    }

    fn visit_raw_expr_seqop_mut(
        &mut self,
        context: VisitContext,
        _op: &mut SeqOp,
        range: &mut Range<()>,
        body: &mut Expr<()>,
    ) {
        self.visit_range_mut(context.clone(), range);
        self.locals
            .push((range.index_variable.clone(), TypeExpr::Nat));
        self.visit_expr_mut(context.with_range(range), body);
        self.locals.pop();
    }

    fn visit_logic_chain_mut(&mut self, context: VisitContext, chain: &mut LogicChain<()>) {
        // Name resolution does not depend on logical polarity.
        self.visit_expr_mut(context.clone(), &mut chain.start);
        for (_, expression) in &mut chain.assertions {
            self.visit_expr_mut(context.clone(), expression);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::type_resolver::{SymbolicTypeEnvironment, analyze_expression, analyze_quantifier};

    fn expr(source: &str) -> Expr<()> {
        crate::from_tex::expr(&ratex_parser::parse(source).unwrap()).unwrap()
    }

    #[test]
    fn quantifier_premises_bind_labels_or_sequences_before_resolving_the_body() {
        let mut types = SymbolicTypeEnvironment::default();
        types.types.insert(Variable::new("v"), TypeExpr::Real);
        let label = expr(r"v_{\text{1}}");
        let RawExpr::Variable(label_name) = &label.raw else {
            panic!("expected a label")
        };
        let labeled =
            analyze_quantifier(&expr(r"\forall v_1 \in \mathbb{R}, v_1 = v_1"), &types).unwrap();
        assert_eq!(
            labeled.bindings,
            [(label_name.clone(), TypeExpr::Real)].into()
        );
        assert_eq!(labeled.body, expr(r"v_{\text{1}} = v_{\text{1}}"));
        assert_eq!(expr(&label.as_latex().to_string()), label);

        let indexed = analyze_quantifier(
            &expr(r"\forall s \in \operatorname{Seq}_2(\mathbb{R}), s_1 = s_{1+1}"),
            &types,
        )
        .unwrap();
        assert!(matches!(
            indexed.bindings.get(&Variable::new("s")),
            Some(TypeExpr::Seq(..))
        ));
        assert_eq!(indexed.body, expr("s_1 = s_{1+1}"));
        assert_eq!(
            analyze_expression(&types, &expr("v_2")).unwrap_err(),
            TypeError::UndefinedVariable(match &expr(r"v_{\text{2}}").raw {
                RawExpr::Variable(label) => label.clone(),
                _ => unreachable!(),
            }),
        );
    }

    #[test]
    fn a_sequence_type_discovered_after_resolving_labels_reports_a_conflict() {
        let givens = [
            expr(r"a_1 \in \mathbb{R}"),
            expr(r"a_2 \in \mathbb{R}"),
            expr("v = a_1, a_2"),
            expr(r"v_1 \in \mathbb{R}"),
        ];
        let Err(ShapeError::InvalidTyping(message)) =
            crate::enumerable_envspec::infer_symbolic_type_environment(&givens)
        else {
            panic!("expected conflicting uses of v")
        };
        assert!(message.contains("numeric subscripts of v"), "{message}");
    }

    #[test]
    fn sequence_evidence_from_equalities_survives_numeric_label_resolution() {
        let givens = [expr("x = t_1"), expr("t = s"), expr("s = 2, 3")];
        let (types, resolved) =
            infer_declaration_types(&SymbolicTypeEnvironment::default(), &givens).unwrap();
        assert_eq!(resolved, givens);
        assert_eq!(types.types[&Variable::new("x")], TypeExpr::Nat);
    }
}
