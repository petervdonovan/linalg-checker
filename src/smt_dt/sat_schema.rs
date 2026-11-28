//! Ground syntax bridge for the Boolean occurrence encoding. Datatypes here
//! are concrete syntax trees used by the scoped codec, never solver variables.
use super::*;
use schema::{BINOPS, COMPARISONS, FINOPS, MONOPS, QUANTIFIERS, SEQOPS};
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
    pub fn new(c: &ExprDatatype, cap: usize, n: usize) -> Self {
        let s = &c.schema;
        let arity = c.max_finop_arity().unwrap();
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
        let mut add = |name, kind, fields: Vec<Kind>, payload, binder, variadic| {
            heads.push(Head {
                name,
                kind,
                fields,
                payload,
                binder,
                variadic,
            })
        };
        add("Implies", Expr, vec![Expr, Expr], vec![], None, false);
        for &(op, _) in FINOPS {
            add(
                "Finite",
                Expr,
                vec![Expr; arity],
                vec![s.finop.encode(op).unwrap()],
                None,
                true,
            );
        }
        for &(op, _) in QUANTIFIERS {
            add(
                "Quantified",
                Expr,
                vec![Type, Expr],
                vec![s.quantifier.encode(op).unwrap()],
                Some(1),
                false,
            );
        }
        for &(op, _) in MONOPS {
            add(
                "Unary",
                Expr,
                vec![Expr],
                vec![s.monop.encode(op).unwrap()],
                None,
                false,
            );
        }
        for &(op, _) in BINOPS {
            add(
                "Binary",
                Expr,
                vec![Expr, Expr],
                vec![s.binop.encode(op).unwrap()],
                None,
                false,
            );
        }
        for &(op, _) in COMPARISONS {
            add(
                "Compare",
                Expr,
                vec![Expr, Expr],
                vec![s.comparison.encode(op).unwrap()],
                None,
                false,
            );
        }
        for &(op, _) in SEQOPS {
            add(
                "SequenceOp",
                Expr,
                vec![Expr; 3],
                vec![s.seqop.encode(op).unwrap()],
                Some(2),
                false,
            );
        }
        add(
            "Comprehension",
            Expr,
            vec![Type, Expr],
            vec![],
            Some(1),
            false,
        );
        add("TypeValue", Expr, vec![Type], vec![], None, false);
        add("SetType", Type, vec![Type], vec![], None, false);
        add("MatrixType", Type, vec![Expr, Expr], vec![], None, false);
        add(
            "SequenceType",
            Type,
            vec![Expr, Expr],
            vec![],
            Some(0),
            false,
        );
        for i in 0..c.dimensions.values.len() {
            add(
                "Basis",
                Expr,
                vec![Expr],
                vec![c.natural(i as u64)],
                None,
                false,
            );
        }
        for len in 0..=cap {
            if len > 0 {
                add(
                    "ExprCons",
                    List(len),
                    vec![Expr, List(len - 1)],
                    vec![],
                    None,
                    false,
                );
            }
            if len >= 2 {
                add(
                    "SequenceLiteral",
                    Expr,
                    vec![List(len)],
                    vec![],
                    None,
                    false,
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
                    "MatrixLiteral",
                    Expr,
                    vec![List(len)],
                    vec![c.natural(r as u64), c.natural(k as u64)],
                    None,
                    false,
                );
            }
        }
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
        let mut args = Vec::new();
        if name == "Finite" {
            let mut list = field(v, 1)?;
            while list.num_children() == 2 {
                args.push(field(&list, 0)?);
                list = field(&list, 1)?;
            }
        } else {
            for node in v.children() {
                let Some(child) = node.as_datatype() else {
                    continue;
                };
                if [&c.schema.expr, &c.schema.ty, &c.schema.list]
                    .iter()
                    .any(|sort| sort.sort == child.get_sort())
                {
                    args.push(child);
                }
            }
        }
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
            if let Some(n) = length
                && !(h.kind == List(n) || h.fields.first() == Some(&List(n)))
            {
                continue;
            }
            if self.assemble(c, i, &args)? == *v {
                return Ok(Part::Compound(Some(i), args));
            }
        }
        if length.is_some() || name == "Bound" {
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
    pub(crate) fn literal(&self, n: u64) -> Datatype {
        self.node("NatLiteral", &[self.natural(n)])
    }
}

#[cfg(test)]
impl ExprDatatype {
    pub(crate) fn occurrence_count(&self, value: &Datatype) -> usize {
        let name = value.decl().name();
        if name.ends_with(".Finite") {
            let mut args = field(value, 1).unwrap();
            let mut count = 1;
            while args.num_children() == 2 {
                count += self.occurrence_count(&field(&args, 0).unwrap());
                args = field(&args, 1).unwrap();
            }
            return count;
        }
        let children = value
            .children()
            .into_iter()
            .filter_map(|c| c.as_datatype())
            .filter(|c| {
                [&self.schema.expr, &self.schema.ty, &self.schema.list]
                    .iter()
                    .any(|s| s.sort == c.get_sort())
            })
            .collect::<Vec<_>>();
        usize::from(!children.is_empty())
            + children
                .iter()
                .map(|c| self.occurrence_count(c))
                .sum::<usize>()
    }
}
