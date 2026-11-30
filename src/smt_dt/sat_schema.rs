//! Ground syntax bridge for the Boolean occurrence encoding. Datatypes here
//! are concrete syntax trees used by the scoped codec, never solver variables.
use super::*;
use crate::{Binop, Monop};
use schema::{
    BINOPS, COMPARISONS, EXTRA_BINOPS, EXTRA_FINOPS, EXTRA_MONOPS, FINOPS, MONOPS, QUANTIFIERS,
    SEQOPS,
};
use std::collections::HashSet;

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Operator {
    Unary(Monop),
    Binary(Binop),
    Finite(Finop),
}

#[derive(Default)]
pub(crate) struct QueryOperators(HashSet<Operator>);
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kind {
    Expr,
    Type,
    List(usize),
}
use Kind::{Expr, List, Type};
pub(crate) struct Head {
    pub name: &'static str,
    pub kind: Kind,
    pub fields: Vec<Kind>,
    pub binder: Option<usize>,
    pub variadic: bool,
    payload: Vec<Datatype>,
}
impl Operator {
    fn head(self, schema: &schema::Schema, arity: usize) -> Head {
        let (name, width, tag) = match self {
            Self::Unary(op) => ("Unary", 1, schema.monop.encode(op)),
            Self::Binary(op) => ("Binary", 2, schema.binop.encode(op)),
            Self::Finite(op) => ("Finite", arity, schema.finop.encode(op)),
        };
        Head {
            name,
            kind: Expr,
            fields: vec![Expr; width],
            binder: None,
            variadic: matches!(self, Self::Finite(_)),
            payload: vec![tag.unwrap()],
        }
    }
}
pub(crate) struct Syntax {
    pub leaves: Vec<(Kind, Datatype)>,
    pub heads: Vec<Head>,
    pub bound: std::ops::Range<usize>,
    pub nonce: std::ops::Range<usize>,
    pub literal: usize,
    pub width: usize,
    pub kinds: Vec<Kind>,
}
impl Syntax {
    #[cfg(test)]
    pub fn new(c: &ExprDatatype, cap: usize, n: usize) -> Self {
        Self::with_arity(
            c,
            cap,
            n,
            c.max_finop_arity().unwrap(),
            &QueryOperators::default(),
        )
    }

    pub fn with_arity(
        c: &ExprDatatype,
        cap: usize,
        n: usize,
        arity: usize,
        operators: &QueryOperators,
    ) -> Self {
        let s = &c.schema;
        let mut leaves = Vec::new();
        for name in ["BoolType", "NatType", "IntType", "RealType"] {
            leaves.push((Type, app(&s.ty, name, &[])));
        }
        leaves.push((List(0), app(&s.list, "ExprNil", &[])));
        leaves.push((Expr, c.node("EmptySet", &[])));
        for b in [false, true] {
            let value = s
                .expr
                .variants
                .iter()
                .find(|v| v.constructor.name().ends_with(".BoolLiteral"))
                .unwrap()
                .constructor
                .apply(&[&Bool::from_bool(b)])
                .as_datatype()
                .unwrap();
            leaves.push((Expr, value));
        }
        for i in 0..c.variables.values.len() {
            leaves.push((Expr, c.node("Var", &[c.natural(i as u64)])));
        }
        for i in 0..c.dimensions.values.len() {
            let id = c.natural(i as u64);
            for name in ["Implicit", "Identity"] {
                leaves.push((Expr, c.node(name, std::slice::from_ref(&id))));
            }
            for j in 0..c.dimensions.values.len() {
                leaves.push((Expr, c.node("Zero", &[id.clone(), c.natural(j as u64)])));
            }
        }
        let bound = leaves.len()..leaves.len() + cap;
        for i in 0..cap {
            leaves.push((Expr, c.node("Bound", &[c.natural(i as u64)])));
        }
        let nonce = leaves.len()..leaves.len() + n;
        for i in 0..n {
            leaves.push((Expr, c.nonce(i)));
        }
        let literal = leaves.len();
        leaves.push((Expr, c.node("NatLiteral", &[c.natural(0)])));
        let mut heads = Vec::new();
        let add = |heads: &mut Vec<Head>, name, kind, fields: Vec<Kind>, payload, binder| {
            heads.push(Head {
                name,
                kind,
                fields,
                payload,
                binder,
                variadic: false,
            })
        };
        add(&mut heads, "Implies", Expr, vec![Expr, Expr], vec![], None);
        for &(op, _) in FINOPS {
            heads.push(Operator::Finite(op).head(s, arity));
        }
        for &(op, _) in QUANTIFIERS {
            add(
                &mut heads,
                "Quantified",
                Expr,
                vec![Type, Expr],
                vec![s.quantifier.encode(op).unwrap()],
                Some(1),
            );
        }
        for &(op, _) in MONOPS {
            heads.push(Operator::Unary(op).head(s, arity));
        }
        for &(op, _) in BINOPS {
            heads.push(Operator::Binary(op).head(s, arity));
        }
        for &(op, _) in COMPARISONS {
            add(
                &mut heads,
                "Compare",
                Expr,
                vec![Expr, Expr],
                vec![s.comparison.encode(op).unwrap()],
                None,
            );
        }
        for &(op, _) in SEQOPS {
            add(
                &mut heads,
                "SequenceOp",
                Expr,
                vec![Expr; 3],
                vec![s.seqop.encode(op).unwrap()],
                Some(2),
            );
        }
        add(
            &mut heads,
            "Comprehension",
            Expr,
            vec![Type, Expr],
            vec![],
            Some(1),
        );
        add(&mut heads, "TypeValue", Expr, vec![Type], vec![], None);
        add(&mut heads, "SetType", Type, vec![Type], vec![], None);
        add(
            &mut heads,
            "MatrixType",
            Type,
            vec![Expr, Expr],
            vec![],
            None,
        );
        add(
            &mut heads,
            "SequenceType",
            Type,
            vec![Expr, Expr],
            vec![],
            Some(0),
        );
        for i in 0..c.dimensions.values.len() {
            add(
                &mut heads,
                "Basis",
                Expr,
                vec![Expr],
                vec![c.natural(i as u64)],
                None,
            );
        }
        for len in 0..=cap {
            if len > 0 {
                add(
                    &mut heads,
                    "ExprCons",
                    List(len),
                    vec![Expr, List(len - 1)],
                    vec![],
                    None,
                );
            }
            if len >= 2 {
                add(
                    &mut heads,
                    "SequenceLiteral",
                    Expr,
                    vec![List(len)],
                    vec![],
                    None,
                );
            }
            let shapes = if len == 0 {
                vec![(0, 0)]
            } else {
                (1..=len)
                    .filter(|r| len % r == 0)
                    .map(|r| (r, len / r))
                    .collect()
            };
            for (r, k) in shapes {
                add(
                    &mut heads,
                    "MatrixLiteral",
                    Expr,
                    vec![List(len)],
                    vec![c.natural(r as u64), c.natural(k as u64)],
                    None,
                );
            }
        }
        // Keep baseline head indices stable and append only operators used by the query.
        heads.extend(
            EXTRA_MONOPS
                .iter()
                .map(|&(op, _)| Operator::Unary(op))
                .chain(EXTRA_BINOPS.iter().map(|&(op, _)| Operator::Binary(op)))
                .chain(EXTRA_FINOPS.iter().map(|&(op, _)| Operator::Finite(op)))
                .filter(|op| operators.0.contains(op))
                .map(|op| op.head(s, arity)),
        );
        Self {
            leaves,
            heads,
            bound,
            nonce,
            literal,
            width: arity.max(3),
            kinds: std::iter::once(Expr)
                .chain(std::iter::once(Type))
                .chain((0..=cap).map(List))
                .collect(),
        }
    }
    pub fn connective(&self, name: &str, op: Option<&str>) -> usize {
        self.heads
            .iter()
            .position(|h| {
                h.name == name && op.is_none_or(|op| h.payload[0].decl().name().ends_with(op))
            })
            .unwrap()
    }
    pub fn assemble(
        &self,
        c: &ExprDatatype,
        head: usize,
        args: &[Datatype],
    ) -> Result<Datatype, Error> {
        let h = &self.heads[head];
        let fields = match h.name {
            "Finite" => vec![h.payload[0].clone(), c.finite_list(args)?],
            "Basis" => vec![args[0].clone(), h.payload[0].clone()],
            _ => h.payload.iter().chain(args).cloned().collect(),
        };
        let sort = match h.kind {
            Expr => &c.schema.expr,
            Type => &c.schema.ty,
            List(_) => &c.schema.list,
        };
        Ok(app(sort, h.name, &fields))
    }
    pub fn split(&self, c: &ExprDatatype, v: &Datatype) -> Result<Part, Error> {
        let decl = v.decl().name();
        let name = decl.rsplit('.').next().unwrap();
        if name == "NatLiteral" {
            let n = c.read_natural(&field(v, 0)?)?;
            if n > 3 {
                return Err(Error::Unsupported(
                    "SAT natural literals require a value in 0..=3",
                ));
            }
            return Ok(Part::Leaf(self.literal, n as u8));
        }
        if let Some(i) = self.leaves.iter().position(|(_, leaf)| leaf == v) {
            return Ok(Part::Leaf(i, 0));
        }
        let args = c.sat_children(v, name == "Finite")?;
        // The list length refines the result sort of cons, and selects the
        // literal's legal shape. Large concrete inputs may exceed the budget.
        let list_len = |mut list: Datatype| -> Result<usize, Error> {
            let mut n = 0;
            while list.num_children() == 2 {
                n += 1;
                list = field(&list, 1)?;
            }
            Ok(n)
        };
        let length = match name {
            "ExprCons" => Some(list_len(v.clone())?),
            "SequenceLiteral" | "MatrixLiteral" => Some(list_len(args[0].clone())?),
            _ => None,
        };
        for (i, h) in self
            .heads
            .iter()
            .enumerate()
            .filter(|(_, h)| h.name == name)
        {
            if h.variadic && args.len() > h.fields.len() {
                continue;
            }
            if let Some(n) = length
                && !(h.kind == List(n) || h.fields.first() == Some(&List(n)))
            {
                continue;
            }
            if self.assemble(c, i, &args)? == *v {
                return Ok(Part::Compound(Some(i), args));
            }
        }
        if length.is_some() || matches!(name, "Bound" | "Finite") {
            return Ok(Part::Compound(None, args));
        }
        Err(Error::Malformed("unknown scoped SAT constructor"))
    }
}
pub(crate) enum Part {
    Leaf(usize, u8),
    Compound(Option<usize>, Vec<Datatype>),
}

impl ExprDatatype {
    pub(crate) fn reversed_equality(&self, value: &Datatype) -> Result<Option<Datatype>, Error> {
        if !value.decl().name().ends_with(".Compare") {
            return Ok(None);
        }
        let operator = field(value, 0)?;
        if self.schema.comparison.decode(&operator)? != crate::Cmp::Eq {
            return Ok(None);
        }
        let lhs = field(value, 1)?;
        let rhs = field(value, 2)?;
        Ok((lhs != rhs).then(|| self.node("Compare", &[operator, rhs, lhs])))
    }

    pub(crate) fn literal(&self, n: u64) -> Datatype {
        self.node("NatLiteral", &[self.natural(n)])
    }

    fn sat_children(&self, value: &Datatype, finite: bool) -> Result<Vec<Datatype>, Error> {
        if finite {
            let mut list = field(value, 1)?;
            let mut children = Vec::new();
            while list.num_children() == 2 {
                children.push(field(&list, 0)?);
                list = field(&list, 1)?;
            }
            return Ok(children);
        }
        Ok(value
            .children()
            .into_iter()
            .filter_map(|c| c.as_datatype())
            .filter(|c| {
                [&self.schema.expr, &self.schema.ty, &self.schema.list]
                    .iter()
                    .any(|s| s.sort == c.get_sort())
            })
            .collect())
    }

    pub(crate) fn sat_query_operators<'a>(
        &self,
        roots: impl IntoIterator<Item = &'a Datatype>,
    ) -> Result<QueryOperators, Error> {
        let mut operators = QueryOperators::default();
        let mut seen = HashSet::new();
        let mut pending: Vec<_> = roots.into_iter().cloned().collect();
        while let Some(value) = pending.pop() {
            if !seen.insert(value.clone()) {
                continue;
            }
            let declaration = value.decl().name();
            let name = declaration.rsplit('.').next().unwrap();
            let op = match name {
                "Unary" => {
                    let op = self.schema.monop.decode(&field(&value, 0)?)?;
                    (!MONOPS.iter().any(|&(baseline, _)| op == baseline))
                        .then_some(Operator::Unary(op))
                }
                "Binary" => {
                    let op = self.schema.binop.decode(&field(&value, 0)?)?;
                    (!BINOPS.iter().any(|&(baseline, _)| op == baseline))
                        .then_some(Operator::Binary(op))
                }
                "Finite" => {
                    let op = self.schema.finop.decode(&field(&value, 0)?)?;
                    (!FINOPS.iter().any(|&(baseline, _)| op == baseline))
                        .then_some(Operator::Finite(op))
                }
                _ => None,
            };
            operators.0.extend(op);
            pending.extend(self.sat_children(&value, name == "Finite")?);
        }
        Ok(operators)
    }

    pub(crate) fn sat_size(&self, value: &Datatype) -> Result<SatSize, Error> {
        let finite = value.decl().name().ends_with(".Finite");
        let children = self.sat_children(value, finite)?;
        let mut size = SatSize {
            occurrences: usize::from(finite || !children.is_empty()),
            finop_arity: if finite { children.len() } else { 0 },
            type_occurrences: 0,
        };
        for child in children {
            let child = self.sat_size(&child)?;
            size.occurrences += child.occurrences;
            size.finop_arity = size.finop_arity.max(child.finop_arity);
            size.type_occurrences = size.type_occurrences.max(child.type_occurrences);
        }
        if self.schema.ty.sort == value.get_sort() {
            size.type_occurrences = size.occurrences;
        }
        Ok(size)
    }

    #[cfg(test)]
    pub(crate) fn occurrence_count(&self, value: &Datatype) -> usize {
        self.sat_size(value).unwrap().occurrences
    }
}

#[derive(Default)]
pub(crate) struct SatSize {
    pub occurrences: usize,
    pub finop_arity: usize,
    pub type_occurrences: usize,
}
