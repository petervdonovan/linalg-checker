//! Check substitution certificates on concrete scoped syntax. A field index
//! counts an immediate schema operand (including type and list fields).
use super::*;
use smt_dt::sat_schema::Part;

pub(super) struct Rewrite<'a> {
    syntax: &'a Syntax,
    codec: &'a ExprDatatype,
    lhs: Datatype,
    rhs: Datatype,
}

impl<'a> Rewrite<'a> {
    pub(super) fn new(
        syntax: &'a Syntax,
        codec: &'a ExprDatatype,
        equality: &Datatype,
    ) -> Result<Self, SearchError> {
        if let Part::Compound(Some(h), args) = syntax.split(codec, equality)?
            && h == syntax.connective("Compare", Some("Eq"))
            && let [lhs, rhs] = args.as_slice()
        {
            return Ok(Self {
                syntax,
                codec,
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            });
        }
        Err(invalid("subst requires a binary equality"))
    }

    pub(super) fn paths(
        &self,
        source: &Datatype,
        result: &Datatype,
    ) -> Result<Vec<Vec<usize>>, SearchError> {
        let mut paths = Vec::new();
        self.find(source, result, &mut Vec::new(), &mut paths)?;
        if paths.is_empty() {
            return Err(invalid("subst has no matching occurrence"));
        }
        Ok(paths)
    }

    fn find(
        &self,
        source: &Datatype,
        result: &Datatype,
        path: &mut Vec<usize>,
        out: &mut Vec<Vec<usize>>,
    ) -> Result<(), SearchError> {
        if source == &self.lhs && result == &self.rhs {
            out.push(path.clone());
            return Ok(());
        }
        if source == result && self.lhs != self.rhs {
            return Ok(());
        }
        match (
            self.syntax.split(self.codec, source)?,
            self.syntax.split(self.codec, result)?,
        ) {
            (Part::Compound(Some(a), source_fields), Part::Compound(Some(b), result_fields))
                if a == b && source_fields.len() == result_fields.len() =>
            {
                for (p, (from, to)) in source_fields.iter().zip(&result_fields).enumerate() {
                    path.push(p);
                    self.find(from, to, path, out)?;
                    path.pop();
                }
                Ok(())
            }
            _ if source == result => Ok(()),
            _ => Err(invalid("subst changed the surrounding formula")),
        }
    }

    pub(super) fn check(
        &self,
        source: &Datatype,
        result: &Datatype,
        paths: &[Vec<usize>],
    ) -> Result<(), SearchError> {
        let mut remaining = paths.iter().peekable();
        let rebuilt = self.apply(source, &mut Vec::new(), &mut remaining)?;
        if paths.is_empty() || remaining.next().is_some() || &rebuilt != result {
            return Err(invalid("incorrect subst paths or conclusion"));
        }
        Ok(())
    }

    fn apply(
        &self,
        value: &Datatype,
        path: &mut Vec<usize>,
        remaining: &mut std::iter::Peekable<std::slice::Iter<'_, Vec<usize>>>,
    ) -> Result<Datatype, SearchError> {
        let Some(next) = remaining.peek() else {
            return Ok(value.clone());
        };
        if next.as_slice() == path.as_slice() {
            if value != &self.lhs {
                return Err(invalid("subst path selects a different term"));
            }
            remaining.next();
            return Ok(self.rhs.clone());
        }
        if !next.starts_with(path) {
            return Ok(value.clone());
        }
        let Part::Compound(Some(h), mut fields) = self.syntax.split(self.codec, value)? else {
            return Err(invalid("subst path crosses a leaf"));
        };
        for (p, field) in fields.iter_mut().enumerate() {
            path.push(p);
            *field = self.apply(field, path, remaining)?;
            path.pop();
        }
        Ok(self.syntax.assemble(self.codec, h, &fields)?)
    }
}

#[cfg(test)]
pub(in super::super) fn check_evidence(
    context: &ProofContext,
    equality: &Expr<()>,
    source: &Expr<()>,
    result: &Expr<()>,
    paths: &[Vec<usize>],
) -> Result<(), SearchError> {
    use crate::visit::Visit;
    struct Arity(usize);
    impl Visit<()> for Arity {
        fn visit_expr(&mut self, node: &Expr<()>) {
            if let RawExpr::Finop(_, args) = &node.raw {
                self.0 = self.0.max(args.len());
            }
            crate::visit::visit_expr(self, node);
        }
    }
    let mut arity = Arity(0);
    for expr in [equality, source, result] {
        arity.visit_expr(expr);
    }
    let mut codec = ExprDatatype::scoped("subst_certificate", arity.0);
    let mut encode = |expr| {
        codec
            .encode_checked(
                context
                    .check(expr)
                    .map_err(SearchError::InvalidConclusion)?
                    .analyzed(),
            )
            .map_err(SearchError::from)
    };
    let eq = encode(equality)?;
    let from = encode(source)?;
    let to = encode(result)?;
    let cap = [&eq, &from, &to]
        .map(|v| codec.occurrence_count(v))
        .into_iter()
        .max()
        .unwrap();
    let syntax = Syntax::new(&codec, cap, 0);
    Rewrite::new(&syntax, &codec, &eq)?.check(&from, &to, paths)
}
