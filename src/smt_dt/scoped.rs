use super::*;
use crate::{
    Binop,
    type_resolver::TypedMetadata,
    visit_mut::{self, VisitContext, VisitMut},
};
use std::collections::BTreeSet;

impl ExprDatatype {
    pub(crate) fn scoped(namespace: &str, arity: usize) -> Self {
        Self::build(namespace, Some(arity), true)
    }

    pub(crate) fn scoped_unbounded(namespace: &str) -> Self {
        Self::build(namespace, None, true)
    }

    pub(crate) fn register_nonces(&mut self, count: usize) {
        let mut used: BTreeSet<_> = self.variables.ids.keys().cloned().collect();
        let mut index = 1;
        self.nonce_names = (0..count)
            .map(|_| {
                loop {
                    let mut name = Variable::new("w");
                    name.non_numeric_subscript = index.to_string();
                    index += 1;
                    if used.insert(name.clone()) {
                        break name;
                    }
                }
            })
            .collect();
    }

    pub(crate) fn nonce(&self, slot: usize) -> Datatype {
        self.node("Nonce", &[self.schema.natural(slot as u64)])
    }

    pub(crate) fn nonce_name(&self, slot: usize) -> Result<&Variable, Error> {
        self.nonce_names
            .get(slot)
            .ok_or(Error::Malformed("unknown proof nonce"))
    }

    pub(crate) fn occurs(&self, value: &Datatype, slot: usize) -> Result<bool, Error> {
        fn visit(
            value: &Datatype,
            nonce: &Datatype,
            visited: &mut std::collections::HashSet<Datatype>,
        ) -> bool {
            value == nonce
                || (visited.insert(value.clone())
                    && value
                        .children()
                        .iter()
                        .filter_map(|child| child.as_datatype())
                        .any(|child| visit(&child, nonce, visited)))
        }
        self.nonce_name(slot)?;
        Ok(visit(
            value,
            &self.nonce(slot),
            &mut std::collections::HashSet::new(),
        ))
    }

    pub(crate) fn encode_checked(
        &mut self,
        expression: &Expr<TypedMetadata>,
    ) -> Result<Datatype, Error> {
        if !self.scoped {
            return self.encode(expression);
        }
        let mut expression = crate::deep_clone::deep_clone(expression);
        let mut lower = Lower::default();
        lower.visit_expr_mut(VisitContext::positive(), &mut expression);
        lower.error.map_or_else(|| self.encode(&expression), Err)
    }

    pub(crate) fn encode_scoped_type(&mut self, ty: &TypeExpr<()>) -> Result<Datatype, Error> {
        let mut ty = ty.with_default_metadata();
        let mut lower = Lower::default();
        lower.visit_type_expr_mut(VisitContext::positive(), &mut ty);
        lower.error.map_or_else(|| self.encode_type(&ty), Err)
    }

    pub(crate) fn surface(&self, value: &Datatype) -> Result<Expr<()>, Error> {
        let mut expression = self.decode(value)?;
        if self.scoped {
            let mut visitor = self.reifier();
            visitor.visit_expr_mut(VisitContext::positive(), &mut expression);
            if let Some(error) = visitor.error {
                return Err(error);
            }
        }
        Ok(expression)
    }

    pub(crate) fn surface_type(&self, value: &Datatype) -> Result<TypeExpr<()>, Error> {
        let mut ty = self.decode_type(value)?;
        let mut visitor = self.reifier();
        visitor.visit_type_expr_mut(VisitContext::positive(), &mut ty);
        visitor.error.map_or(Ok(ty), Err)
    }

    fn reifier(&self) -> Reify {
        Reify {
            binders: Vec::new(),
            used: self
                .variables
                .ids
                .keys()
                .chain(&self.nonce_names)
                .cloned()
                .collect(),
            error: None,
        }
    }

    pub(crate) fn replay_matches(
        &self,
        body: &Datatype,
        term: &Datatype,
        result: &Datatype,
    ) -> Result<bool, Error> {
        // Evaluate the host substitution in normalized syntax, independently of
        // the SMT transformed-value equations.
        let mut source = self.decode(body)?;
        let replacement = self.decode(term)?;
        Open {
            depth: 0,
            term: &replacement,
        }
        .visit_expr_mut(VisitContext::positive(), &mut source);
        Ok(source == self.decode(result)?)
    }

    pub(crate) fn binder(
        &self,
        value: &Datatype,
        op: Finop,
    ) -> Result<(Bool, Datatype, Datatype), Error> {
        let variant = self
            .schema
            .expr
            .variants
            .iter()
            .find(|v| v.constructor.name().ends_with(".Quantified"))
            .unwrap();
        let operator = variant.accessors[0].apply(&[value]).as_datatype().unwrap();
        let guard = Bool::and(&[
            variant.tester.apply(&[value]).as_bool().unwrap(),
            operator.eq(self.schema.quantifier.encode(op)?),
        ]);
        Ok((
            guard,
            variant.accessors[1].apply(&[value]).as_datatype().unwrap(),
            variant.accessors[2].apply(&[value]).as_datatype().unwrap(),
        ))
    }
}

#[derive(Default)]
struct Lower {
    /// None is a dependent sequence position, which has no surface name.
    binders: Vec<Option<Variable>>,
    error: Option<Error>,
}

fn logical_chain<M>(
    visitor: &mut impl VisitMut<M>,
    context: VisitContext,
    chain: &mut LogicChain<M>,
) {
    visitor.visit_expr_mut(context.clone(), &mut chain.start);
    for (_, expression) in &mut chain.assertions {
        visitor.visit_expr_mut(context.clone(), expression);
    }
}

impl VisitMut<TypedMetadata> for Lower {
    fn visit_expr_mut(&mut self, cx: VisitContext, expression: &mut Expr<TypedMetadata>) {
        match &expression.raw {
            RawExpr::Variable(v) => {
                if let Some(index) = self
                    .binders
                    .iter()
                    .rev()
                    .position(|b| b.as_ref() == Some(v))
                {
                    *expression = Expr::new(RawExpr::BoundNatural(DeBruijnIndex::new(index)));
                }
            }
            RawExpr::BoundNatural(index) => {
                let Some((depth, _)) = self
                    .binders
                    .iter()
                    .rev()
                    .enumerate()
                    .filter(|(_, b)| b.is_none())
                    .nth(index.get())
                else {
                    self.error = Some(Error::Malformed("unbound sequence position"));
                    return;
                };
                *expression = Expr::new(RawExpr::BoundNatural(DeBruijnIndex::new(depth)));
            }
            RawExpr::Finop(Finop::Forall | Finop::Exists, _) => {
                let Ok(spec) = crate::type_resolver::QuantifierSpec::from_analyzed(expression)
                else {
                    self.error = Some(Error::Malformed("quantifier without lexical analysis"));
                    return;
                };
                let RawExpr::Finop(op, values) = &expression.raw else {
                    unreachable!()
                };
                let op = *op;
                let mut remaining = spec.introduced.clone();
                let mut domains = Vec::new();
                while !remaining.is_empty() {
                    let Some(name) = remaining
                        .iter()
                        .find(|v| {
                            let domain = Expr::new(RawExpr::Type(spec.bindings[*v].clone()));
                            crate::formula::free_variables(std::iter::once(&domain))
                                .is_disjoint(&remaining)
                        })
                        .cloned()
                    else {
                        self.error = Some(Error::Malformed("cyclic binder domains"));
                        return;
                    };
                    remaining.remove(&name);
                    let mut domain = spec.bindings[&name].with_default_metadata();
                    self.visit_type_expr_mut(cx.clone(), &mut domain);
                    domains.push(domain);
                    self.binders.push(Some(name));
                }
                let (body, restrictions) = values.split_last().unwrap();
                let mut body = crate::deep_clone::deep_clone(body);
                self.visit_expr_mut(cx.clone(), &mut body);
                let mut restrictions = restrictions
                    .iter()
                    .zip(&spec.premises)
                    .filter(|(_, plain)| !spec.is_binder_declaration(plain))
                    .map(|(typed, _)| {
                        let mut typed = crate::deep_clone::deep_clone(typed);
                        self.visit_expr_mut(cx.clone(), &mut typed);
                        typed
                    })
                    .collect::<Vec<_>>();
                if !restrictions.is_empty() {
                    body = if op == Finop::Forall {
                        let start = if restrictions.len() == 1 {
                            restrictions.pop().unwrap()
                        } else {
                            Expr::new(RawExpr::Finop(Finop::And, restrictions))
                        };
                        Expr::new(RawExpr::LogicChain(LogicChain {
                            start,
                            assertions: vec![(Logic::Imp, body)],
                        }))
                    } else {
                        restrictions.push(body);
                        Expr::new(RawExpr::Finop(Finop::And, restrictions))
                    };
                }
                self.binders.truncate(self.binders.len() - domains.len());
                for domain in domains.into_iter().rev() {
                    body = Expr::new(RawExpr::Finop(
                        op,
                        vec![Expr::new(RawExpr::Type(domain)), body],
                    ));
                }
                *expression = body;
            }
            _ => visit_mut::visit_expr_mut(self, cx, expression),
        }
    }

    fn visit_raw_expr_logic_chain_mut(
        &mut self,
        cx: VisitContext,
        chain: &mut LogicChain<TypedMetadata>,
    ) {
        logical_chain(self, cx, chain);
    }

    fn visit_raw_expr_seqop_mut(
        &mut self,
        cx: VisitContext,
        _: &mut crate::SeqOp,
        range: &mut Range<TypedMetadata>,
        body: &mut Expr<TypedMetadata>,
    ) {
        self.visit_expr_mut(cx.clone(), &mut range.from);
        self.visit_expr_mut(cx.clone(), &mut range.to);
        self.binders.push(Some(range.index_variable.clone()));
        self.visit_expr_mut(cx, body);
        self.binders.pop();
    }

    fn visit_raw_expr_set_comprehension_mut(
        &mut self,
        cx: VisitContext,
        variable: &mut Variable,
        domain: &mut TypeExpr<TypedMetadata>,
        predicate: &mut Expr<TypedMetadata>,
    ) {
        self.visit_type_expr_mut(cx.clone(), domain);
        self.binders.push(Some(variable.clone()));
        self.visit_expr_mut(cx, predicate);
        self.binders.pop();
    }

    fn visit_type_expr_mut(&mut self, cx: VisitContext, ty: &mut TypeExpr<TypedMetadata>) {
        if let TypeExpr::Seq(element, length) = ty {
            self.visit_expr_mut(cx.clone(), length);
            self.binders.push(None);
            self.visit_expr_mut(cx, element);
            self.binders.pop();
        } else {
            visit_mut::visit_type_expr_mut(self, cx, ty);
        }
    }
}

struct Reify {
    binders: Vec<Option<Variable>>,
    used: BTreeSet<Variable>,
    error: Option<Error>,
}
impl Reify {
    fn leave(&mut self) {
        if let Some(Some(name)) = self.binders.pop() {
            self.used.remove(&name);
        }
    }

    fn name(&mut self) -> Variable {
        crate::expression_utils::fresh_variable_like(&Variable::new("x"), &mut self.used)
    }
}
impl VisitMut<()> for Reify {
    fn visit_expr_mut(&mut self, cx: VisitContext, expression: &mut Expr<()>) {
        if let RawExpr::BoundNatural(index) = expression.raw {
            let mut frames = self.binders.iter().rev();
            match frames.nth(index.get()) {
                Some(Some(variable)) => {
                    *expression = Expr::new(RawExpr::Variable(variable.clone()))
                }
                Some(None) => {
                    let depth = self
                        .binders
                        .iter()
                        .rev()
                        .take(index.get())
                        .filter(|b| b.is_none())
                        .count();
                    *expression = Expr::new(RawExpr::BoundNatural(DeBruijnIndex::new(depth)));
                }
                None => self.error = Some(Error::Malformed("unbound model index")),
            }
        } else {
            visit_mut::visit_expr_mut(self, cx, expression);
        }
    }

    fn visit_raw_expr_finop_mut(
        &mut self,
        cx: VisitContext,
        op: &mut Finop,
        values: &mut Vec<Expr<()>>,
    ) {
        if matches!(op, Finop::Forall | Finop::Exists) {
            let [domain, body] = values.as_mut_slice() else {
                unreachable!()
            };
            self.visit_expr_mut(cx.clone(), domain);
            let variable = self.name();
            self.binders.push(Some(variable.clone()));
            self.visit_expr_mut(cx, body);
            self.leave();
            *domain = Expr::new(RawExpr::Binop(
                Binop::ElementOf,
                Expr::new(RawExpr::Variable(variable)),
                domain.clone(),
            ));
        } else {
            visit_mut::visit_raw_expr_finop_mut(self, cx, op, values);
        }
    }

    fn visit_raw_expr_logic_chain_mut(&mut self, cx: VisitContext, chain: &mut LogicChain<()>) {
        logical_chain(self, cx, chain);
    }

    fn visit_raw_expr_seqop_mut(
        &mut self,
        cx: VisitContext,
        _: &mut crate::SeqOp,
        range: &mut Range<()>,
        body: &mut Expr<()>,
    ) {
        self.visit_expr_mut(cx.clone(), &mut range.from);
        self.visit_expr_mut(cx.clone(), &mut range.to);
        range.index_variable = self.name();
        self.binders.push(Some(range.index_variable.clone()));
        self.visit_expr_mut(cx, body);
        self.leave();
    }

    fn visit_raw_expr_set_comprehension_mut(
        &mut self,
        cx: VisitContext,
        variable: &mut Variable,
        domain: &mut TypeExpr<()>,
        predicate: &mut Expr<()>,
    ) {
        self.visit_type_expr_mut(cx.clone(), domain);
        *variable = self.name();
        self.binders.push(Some(variable.clone()));
        self.visit_expr_mut(cx, predicate);
        self.leave();
    }

    fn visit_type_expr_mut(&mut self, cx: VisitContext, ty: &mut TypeExpr<()>) {
        if let TypeExpr::Seq(element, length) = ty {
            self.visit_expr_mut(cx.clone(), length);
            self.binders.push(None);
            self.visit_expr_mut(cx, element);
            self.leave();
        } else {
            visit_mut::visit_type_expr_mut(self, cx, ty);
        }
    }
}

struct Open<'a> {
    depth: usize,
    term: &'a Expr<()>,
}
impl VisitMut<()> for Open<'_> {
    fn visit_expr_mut(&mut self, cx: VisitContext, expression: &mut Expr<()>) {
        if let RawExpr::BoundNatural(index) = expression.raw {
            if index.get() == self.depth {
                *expression = crate::deep_clone::deep_clone(self.term);
            } else if index.get() > self.depth {
                *expression = Expr::new(RawExpr::BoundNatural(DeBruijnIndex::new(index.get() - 1)));
            }
        } else {
            visit_mut::visit_expr_mut(self, cx, expression);
        }
    }
    fn visit_raw_expr_finop_mut(
        &mut self,
        cx: VisitContext,
        op: &mut Finop,
        values: &mut Vec<Expr<()>>,
    ) {
        if matches!(op, Finop::Forall | Finop::Exists) {
            let [domain, body] = values.as_mut_slice() else {
                unreachable!()
            };
            self.visit_expr_mut(cx.clone(), domain);
            self.depth += 1;
            self.visit_expr_mut(cx, body);
            self.depth -= 1;
        } else {
            visit_mut::visit_raw_expr_finop_mut(self, cx, op, values);
        }
    }
    fn visit_raw_expr_logic_chain_mut(&mut self, cx: VisitContext, chain: &mut LogicChain<()>) {
        logical_chain(self, cx, chain);
    }
    fn visit_raw_expr_seqop_mut(
        &mut self,
        cx: VisitContext,
        _: &mut crate::SeqOp,
        range: &mut Range<()>,
        body: &mut Expr<()>,
    ) {
        self.visit_expr_mut(cx.clone(), &mut range.from);
        self.visit_expr_mut(cx.clone(), &mut range.to);
        self.depth += 1;
        self.visit_expr_mut(cx, body);
        self.depth -= 1;
    }
    fn visit_raw_expr_set_comprehension_mut(
        &mut self,
        cx: VisitContext,
        _: &mut Variable,
        domain: &mut TypeExpr<()>,
        predicate: &mut Expr<()>,
    ) {
        self.visit_type_expr_mut(cx.clone(), domain);
        self.depth += 1;
        self.visit_expr_mut(cx, predicate);
        self.depth -= 1;
    }
    fn visit_type_expr_mut(&mut self, cx: VisitContext, ty: &mut TypeExpr<()>) {
        if let TypeExpr::Seq(element, length) = ty {
            self.visit_expr_mut(cx.clone(), length);
            self.depth += 1;
            self.visit_expr_mut(cx, element);
            self.depth -= 1;
        } else {
            visit_mut::visit_type_expr_mut(self, cx, ty);
        }
    }
}
