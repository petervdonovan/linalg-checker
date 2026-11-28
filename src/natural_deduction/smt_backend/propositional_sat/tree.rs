//! Canonical BFS occurrence records. Label zero denotes a compound occurrence and
//! the other one-hot tags denote leaves. Two additional bits carry a natural literal.
//! An absent field has all bits false.
use super::*;
use smt_dt::sat_schema::{Kind, Part, Syntax};

type Label = Vec<Bool>;
#[derive(Clone)]
struct Row {
    tag: Vec<Bool>,
    fields: Vec<Label>,
}
type Edges = Vec<Vec<Vec<Bool>>>;
#[derive(Clone, Copy)]
pub(super) enum Connective {
    Imp,
    And,
    Or,
    Forall,
    Exists,
}

impl Row {
    fn fresh(s: &Syntax) -> Self {
        Self {
            tag: (0..s.heads.len())
                .map(|_| Bool::fresh_const("connective"))
                .collect(),
            fields: (0..s.width)
                .map(|_| fresh_label(s.leaves.len() + 2))
                .collect(),
        }
    }
    fn absent(&self) -> Bool {
        let mut bits = self.tag.clone();
        bits.extend(self.fields.iter().flatten().cloned());
        Bool::or(&bits).not()
    }
}

#[derive(Clone)]
pub(super) struct Tree {
    root: Label,
    rows: Vec<Row>,
}

fn label(atoms: usize, selected: Option<usize>) -> Label {
    (0..=atoms)
        .map(|v| Bool::from_bool(Some(v) == selected))
        .collect()
}

fn fresh_label(atoms: usize) -> Label {
    (0..=atoms)
        .map(|_| Bool::fresh_const("formula_field"))
        .collect()
}

fn same_label(a: &Label, b: &Label) -> Bool {
    Bool::and(
        &a.iter()
            .zip(b)
            .map(|(left, right)| left.eq(right))
            .collect::<Vec<_>>(),
    )
}

fn same_row(a: &Row, b: &Row) -> Bool {
    Bool::and(
        &std::iter::once(same_label(&a.tag, &b.tag))
            .chain(
                a.fields
                    .iter()
                    .zip(&b.fields)
                    .map(|(left, right)| same_label(left, right)),
            )
            .collect::<Vec<_>>(),
    )
}

pub(super) fn operands(formula: &Expr<()>) -> Option<(&Expr<()>, &Expr<()>)> {
    if let RawExpr::LogicChain(chain) = &formula.raw
        && let [(Logic::Imp, right)] = chain.assertions.as_slice()
    {
        Some((&chain.start, right))
    } else {
        None
    }
}

#[cfg(test)]
pub(super) fn implication(left: Expr<()>, right: Expr<()>) -> Expr<()> {
    Expr::new(RawExpr::LogicChain(crate::LogicChain {
        start: left,
        assertions: vec![(Logic::Imp, right)],
    }))
}

impl Tree {
    pub(super) fn ground(
        v: &Datatype,
        c: &ExprDatatype,
        s: &Syntax,
        cap: usize,
    ) -> Result<Option<Self>, SearchError> {
        let mut pending = std::collections::VecDeque::new();
        fn field(
            v: &Datatype,
            c: &ExprDatatype,
            s: &Syntax,
            pending: &mut std::collections::VecDeque<(Option<usize>, Vec<Datatype>)>,
        ) -> Result<Label, SearchError> {
            let mut out = label(s.leaves.len() + 2, None);
            match s.split(c, v)? {
                Part::Leaf(i, n) => {
                    out[i + 1] = Bool::from_bool(true);
                    let end = out.len();
                    for b in 0..2 {
                        out[end - 2 + b] = Bool::from_bool(n & (1 << b) != 0);
                    }
                }
                Part::Compound(h, args) => {
                    out[0] = Bool::from_bool(true);
                    pending.push_back((h, args));
                }
            }
            Ok(out)
        }
        let root = field(v, c, s, &mut pending)?;
        let mut rows = Vec::new();
        let mut fits = true;
        while let Some((head, args)) = pending.pop_front() {
            let mut fields = args
                .iter()
                .map(|v| field(v, c, s, &mut pending))
                .collect::<Result<Vec<_>, _>>()?;
            fits &= head.is_some() && rows.len() < cap;
            if fits {
                fields.resize_with(s.width, || label(s.leaves.len() + 2, None));
                rows.push(Row {
                    tag: label(s.heads.len() - 1, head),
                    fields,
                });
            }
        }
        if !fits {
            return Ok(None);
        }
        rows.resize_with(cap, || Row {
            tag: label(s.heads.len() - 1, None),
            fields: vec![label(s.leaves.len() + 2, None); s.width],
        });
        Ok(Some(Self { root, rows }))
    }

    pub(super) fn symbolic(
        solver: &Solver,
        enabled: &Bool,
        s: &Syntax,
        cap: usize,
        kind: Kind,
    ) -> (Self, Edges) {
        let tree = Self::record(s, cap);
        let tags = |field: &Label| field[..=s.leaves.len()].to_vec();
        let valid_payload = |field: &Label| {
            for bit in &field[s.leaves.len() + 1..] {
                solver.assert(bit.implies(&field[1 + s.literal]));
            }
        };
        choose(solver, enabled, &tags(&tree.root));
        valid_payload(&tree.root);
        let kinds = &s.kinds;
        let result: Vec<Vec<_>> = tree
            .rows
            .iter()
            .map(|row| {
                kinds
                    .iter()
                    .map(|k| {
                        Bool::or(
                            &s.heads
                                .iter()
                                .zip(&row.tag)
                                .filter(|(h, _)| h.kind == *k)
                                .map(|(_, t)| t.clone())
                                .collect::<Vec<_>>(),
                        )
                    })
                    .collect()
            })
            .collect();
        for (i, (leaf_kind, _)) in s.leaves.iter().enumerate() {
            if *leaf_kind != kind {
                solver.assert(tree.root[i + 1].not());
            }
        }
        let mut assigned = vec![Bool::from_bool(false); cap];
        if cap > 0 {
            assigned[0] = tree.root[0].clone();
            solver.assert(
                tree.root[0].implies(&result[0][kinds.iter().position(|k| *k == kind).unwrap()]),
            );
        } else {
            solver.assert(tree.root[0].not());
        }
        let mut edges = Vec::new();
        for (i, row) in tree.rows.iter().enumerate() {
            let active = assigned[i].clone();
            choose(solver, &active, &row.tag);
            let mut previous = active;
            let mut destinations = Vec::new();
            for (p, field) in row.fields.iter().enumerate() {
                let choices = tags(field);
                let present = Bool::or(&choices);
                solver.assert(at_most(&choices, 1));
                valid_payload(field);
                solver.assert(present.implies(&previous));
                previous = present.clone();
                let mut allowed = Vec::new();
                for (k, kind) in kinds.iter().enumerate() {
                    let expected = Bool::or(
                        &s.heads
                            .iter()
                            .zip(&row.tag)
                            .filter(|(h, _)| h.fields.get(p) == Some(kind))
                            .map(|(_, tag)| tag.clone())
                            .collect::<Vec<_>>(),
                    );
                    allowed.push(expected.clone());
                    let leaf = Bool::or(
                        &s.leaves
                            .iter()
                            .enumerate()
                            .filter(|(_, (t, _))| t == kind)
                            .map(|(i, _)| field[i + 1].clone())
                            .collect::<Vec<_>>(),
                    );
                    solver.assert(leaf.implies(&expected));
                    for j in i + 1..cap {
                        solver.assert(
                            Bool::and(&[
                                expected.clone(),
                                field[0].clone(),
                                assigned[j - 1].clone(),
                                assigned[j].not(),
                            ])
                            .implies(&result[j][k]),
                        );
                    }
                }
                solver.assert(present.implies(Bool::or(&allowed)));
                solver.assert(
                    Bool::or(
                        &s.heads
                            .iter()
                            .zip(&row.tag)
                            .filter(|(h, _)| !h.variadic && p < h.fields.len())
                            .map(|(_, t)| t.clone())
                            .collect::<Vec<_>>(),
                    )
                    .implies(&present),
                );
                solver.assert(field[0].implies(assigned[cap - 1].not()));
                let dest: Vec<_> = (0..cap)
                    .map(|j| {
                        if j <= i {
                            Bool::from_bool(false)
                        } else {
                            Bool::and(&[
                                field[0].clone(),
                                assigned[j - 1].clone(),
                                assigned[j].not(),
                            ])
                        }
                    })
                    .collect();
                for j in i + 1..cap {
                    assigned[j] = Bool::or(&[assigned[j].clone(), dest[j].clone()]);
                }
                destinations.push(dest);
            }
            edges.push(destinations);
        }
        let depths = tree.depths(s, &edges);
        for k in s.bound.clone() {
            solver.assert(tree.root[k + 1].not());
        }
        for (row, fields) in tree.rows.iter().zip(depths) {
            for (field, depth) in row.fields.iter().zip(fields) {
                for (idx, k) in s.bound.clone().enumerate() {
                    solver.assert(field[k + 1].implies(Bool::or(&depth[idx + 1..])));
                }
            }
        }
        (tree, edges)
    }
    fn depths(&self, s: &Syntax, edges: &Edges) -> Vec<Vec<Vec<Bool>>> {
        let count = s.bound.len() + 1;
        let mut incoming = vec![vec![Vec::new(); count]; self.rows.len()];
        if !incoming.is_empty() {
            incoming[0][0].push(self.root[0].clone());
        }
        let mut depths = Vec::new();
        for (i, row) in self.rows.iter().enumerate() {
            let parent = incoming[i]
                .iter()
                .map(|bits| Bool::or(bits))
                .collect::<Vec<_>>();
            let mut fields = Vec::new();
            for (p, dest) in edges[i].iter().enumerate() {
                let enters = Bool::or(
                    &s.heads
                        .iter()
                        .zip(&row.tag)
                        .filter(|(h, _)| h.binder == Some(p))
                        .map(|(_, t)| t.clone())
                        .collect::<Vec<_>>(),
                );
                let depth: Vec<_> = (0..count)
                    .map(|d| {
                        enters.ite(
                            &if d == 0 {
                                Bool::from_bool(false)
                            } else {
                                parent[d - 1].clone()
                            },
                            &parent[d],
                        )
                    })
                    .collect();
                for j in i + 1..self.rows.len() {
                    for d in 0..count {
                        incoming[j][d].push(Bool::and(&[dest[j].clone(), depth[d].clone()]));
                    }
                }
                fields.push(depth);
            }
            depths.push(fields);
        }
        depths
    }
    /// Depths include the outer quantifier, so index d is replaced at depth d+1.
    pub(super) fn opened_body(
        &self,
        s: &Syntax,
        edges: &Edges,
        nonce: &[Bool],
        solver: &Solver,
    ) -> Self {
        let enabled = Bool::or(nonce);
        let mut transformed = self.clone();
        for (row, fields) in transformed.rows.iter_mut().zip(self.depths(s, edges)) {
            for (field, depth) in row.fields.iter_mut().zip(fields) {
                let original = field.clone();
                let mut replace = Vec::new();
                for (i, k) in s.bound.clone().enumerate() {
                    replace.push(Bool::and(&[original[k + 1].clone(), depth[i + 1].clone()]));
                    let keep = Bool::and(&[
                        original[k + 1].clone(),
                        Bool::or(depth.get(i + 2..).unwrap_or(&[])),
                    ]);
                    let decrement = if i + 1 < s.bound.len() {
                        Bool::and(&[original[k + 2].clone(), Bool::or(&depth[1..=i + 1])])
                    } else {
                        Bool::from_bool(false)
                    };
                    field[k + 1] = enabled.ite(&Bool::or(&[keep, decrement]), &original[k + 1]);
                }
                for (k, pick) in s.nonce.clone().zip(nonce) {
                    field[k + 1] = Bool::or(&[
                        original[k + 1].clone(),
                        Bool::and(&[Bool::or(&replace), pick.clone()]),
                    ]);
                }
            }
        }
        transformed.operand(1, edges, solver)
    }
    pub(super) fn occurs(&self, s: &Syntax, nonce: usize) -> Bool {
        let bit = 1 + s.nonce.start + nonce;
        Bool::or(
            &std::iter::once(self.root[bit].clone())
                .chain(
                    self.rows
                        .iter()
                        .flat_map(|r| r.fields.iter().map(|f| f[bit].clone())),
                )
                .collect::<Vec<_>>(),
        )
    }
    pub(super) fn same(&self, other: &Self) -> Bool {
        let mut bits = vec![same_label(&self.root, &other.root)];
        bits.extend(
            self.rows
                .iter()
                .zip(&other.rows)
                .map(|(a, b)| same_row(a, b)),
        );
        let common = self.rows.len().min(other.rows.len());
        bits.extend(
            self.rows[common..]
                .iter()
                .chain(&other.rows[common..])
                .map(Row::absent),
        );
        Bool::and(&bits)
    }

    // A routed view is defined by its selected source; it needs no BFS circuitry.
    pub(super) fn record(s: &Syntax, cap: usize) -> Self {
        Self {
            root: fresh_label(s.leaves.len() + 2),
            rows: (0..cap).map(|_| Row::fresh(s)).collect(),
        }
    }
    pub(super) fn capacity(&self) -> usize {
        self.rows.len()
    }

    pub(super) fn has_tag(&self, s: &Syntax, tag: Connective) -> Bool {
        self.rows
            .first()
            .map(|row| {
                row.tag[match tag {
                    Connective::Imp => s.connective("Implies", None),
                    Connective::And => s.connective("Finite", Some("And")),
                    Connective::Or => s.connective("Finite", Some("Or")),
                    Connective::Forall => s.connective("Quantified", Some("Forall")),
                    Connective::Exists => s.connective("Quantified", Some("Exists")),
                }]
                .clone()
            })
            .unwrap_or_else(|| Bool::from_bool(false))
    }
    #[cfg(test)]
    pub(super) fn restrict_propositional(
        &self,
        solver: &Solver,
        s: &Syntax,
        variables: &[Datatype],
    ) {
        let allowed = [
            s.connective("Implies", None),
            s.connective("Finite", Some("And")),
            s.connective("Finite", Some("Or")),
        ];
        for row in &self.rows {
            for (i, tag) in row.tag.iter().enumerate() {
                if !allowed.contains(&i) {
                    solver.assert(tag.not());
                }
            }
        }
        for (i, (_, value)) in s.leaves.iter().enumerate() {
            if !variables.contains(value) {
                for field in
                    std::iter::once(&self.root).chain(self.rows.iter().flat_map(|r| &r.fields))
                {
                    solver.assert(field[i + 1].not());
                }
            }
        }
    }

    pub(super) fn present(&self) -> Bool {
        Bool::or(&self.root)
    }
    /// Extract a standalone canonical sequence for one immediate operand.
    pub(super) fn operand(&self, position: usize, edges: &Edges, solver: &Solver) -> Self {
        let cap = self.rows.len();
        let atoms = self.root.len() - 1;
        // These are derived records. The operand root and the membership/count
        // equations determine every bit, so no second BFS circuit is needed.
        let root = self
            .rows
            .first()
            .map(|row| row.fields[position].clone())
            .unwrap_or_else(|| label(atoms, None));
        let rows = self
            .rows
            .iter()
            .map(|row| Row {
                tag: (0..row.tag.len())
                    .map(|_| Bool::fresh_const("aligned_tag"))
                    .collect(),
                fields: (0..row.fields.len()).map(|_| fresh_label(atoms)).collect(),
            })
            .collect();
        let out = Self { root, rows };
        let mut members: Vec<Bool> = Vec::with_capacity(cap);
        let mut count = label(cap, Some(0));
        for (i, row) in self.rows.iter().enumerate() {
            let mut incoming = vec![edges[0][position][i].clone()];
            for (h, member) in members.iter().enumerate() {
                let child = Bool::or(
                    &edges[h]
                        .iter()
                        .map(|field| field[i].clone())
                        .collect::<Vec<_>>(),
                );
                incoming.push(Bool::and(&[member.clone(), child]));
            }
            let member = Bool::or(&incoming);
            for (j, prior) in count.iter().take(i + 1).enumerate() {
                solver.assert(
                    Bool::and(&[prior.clone(), member.clone()])
                        .implies(same_row(row, &out.rows[j])),
                );
            }
            count = (0..=cap)
                .map(|j| {
                    let increment = j
                        .checked_sub(1)
                        .map(|k| count[k].clone())
                        .unwrap_or_else(|| Bool::from_bool(false));
                    member.ite(&increment, &count[j])
                })
                .collect();
            members.push(member);
        }
        // count[k] means exactly k members. All rows at or beyond k are absent.
        let mut absent = Bool::from_bool(false);
        for (end, row) in count.iter().zip(&out.rows) {
            absent = Bool::or(&[absent, end.clone()]);
            solver.assert(absent.implies(row.absent()));
        }
        out
    }

    pub(super) fn read(
        &self,
        model: &z3::Model,
        s: &Syntax,
        c: &ExprDatatype,
    ) -> Result<Datatype, SearchError> {
        // Reverse BFS consumes the highest-numbered remaining children first.
        let mut pending = std::collections::VecDeque::new();
        let selected = |bits: &[Bool]| -> Result<Option<usize>, SearchError> {
            let mut picks = bits
                .iter()
                .enumerate()
                .filter(|(_, b)| truth(model, b))
                .map(|(i, _)| i);
            let first = picks.next();
            if picks.next().is_some() {
                Err(invalid("multiple expression tags"))
            } else {
                Ok(first)
            }
        };
        let resolve = |field: &Label,
                       pending: &mut std::collections::VecDeque<(Kind, Datatype)>|
         -> Result<Option<(Kind, Datatype)>, SearchError> {
            let index = selected(&field[..=s.leaves.len()])?;
            let literal = field[s.leaves.len() + 1..]
                .iter()
                .enumerate()
                .fold(0, |v, (i, b)| v | ((truth(model, b) as u64) << i));
            if index == Some(s.literal + 1) {
                return Ok(Some((Kind::Expr, c.literal(literal))));
            }
            if literal != 0 {
                return Err(invalid("literal payload on a different constructor"));
            }
            match index {
                Some(0) => Ok(Some(
                    pending
                        .pop_back()
                        .ok_or_else(|| invalid("invalid expression edge"))?,
                )),
                Some(i) => Ok(Some(s.leaves[i - 1].clone())),
                None => Ok(None),
            }
        };
        let mut active = false;
        for row in self.rows.iter().rev() {
            let Some(tag) = selected(&row.tag)? else {
                if active || !truth(model, &row.absent()) {
                    return Err(invalid("invalid expression padding"));
                }
                continue;
            };
            active = true;
            let head = &s.heads[tag];
            let mut args = Vec::new();
            for (pos, field) in row.fields.iter().enumerate().rev() {
                match resolve(field, &mut pending)? {
                    Some((kind, value)) if head.fields.get(pos) == Some(&kind) => args.push(value),
                    None if args.is_empty() && (head.variadic || pos >= head.fields.len()) => (),
                    _ => return Err(invalid("invalid expression field sort or arity")),
                }
            }
            args.reverse();
            pending.push_front((head.kind, s.assemble(c, tag, &args)?));
        }
        let (_, root) =
            resolve(&self.root, &mut pending)?.ok_or_else(|| invalid("missing expression root"))?;
        if !pending.is_empty() {
            return Err(invalid("unreachable expression rows"));
        }
        Ok(root)
    }
}
