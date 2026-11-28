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
pub(super) type Edges = Vec<Vec<Vec<Bool>>>;
#[derive(Clone, Copy)]
pub(super) enum Connective {
    Imp,
    And,
    Or,
    Forall,
    Exists,
    Equality,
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

    /// BFS destinations depend only on the root and the compound-field bits.
    /// Routed copies can use these gates without reasserting source validity.
    fn topology(&self, mut before_field: impl FnMut(&[Bool])) -> (Vec<Bool>, Edges) {
        let cap = self.capacity();
        let mut assigned = vec![Bool::from_bool(false); cap];
        if let Some(first) = assigned.first_mut() {
            *first = self.root[0].clone();
        }
        let mut active = Vec::with_capacity(cap);
        let mut edges = Vec::with_capacity(cap);
        for (i, row) in self.rows.iter().enumerate() {
            active.push(assigned[i].clone());
            let mut fields = Vec::with_capacity(row.fields.len());
            for field in &row.fields {
                before_field(&assigned);
                let mut targets = vec![Bool::from_bool(false); cap];
                for j in (i + 1..cap).rev() {
                    targets[j] =
                        Bool::and(&[field[0].clone(), assigned[j - 1].clone(), assigned[j].not()]);
                    assigned[j] = Bool::or(&[assigned[j].clone(), targets[j].clone()]);
                }
                fields.push(targets);
            }
            edges.push(fields);
        }
        (active, edges)
    }
    pub(super) fn symbolic(
        solver: &Solver,
        enabled: &Bool,
        s: &Syntax,
        cap: usize,
        kind: Kind,
        shortcuts: bool,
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
        let mut history = Vec::new();
        let (active, edges) = tree.topology(|assigned| {
            if shortcuts {
                propagation::record_discovery(&mut history, assigned, solver);
            }
        });
        if shortcuts {
            propagation::active_shortcuts(&active, solver);
        }
        if cap > 0 {
            solver.assert(
                tree.root[0].implies(&result[0][kinds.iter().position(|k| *k == kind).unwrap()]),
            );
        } else {
            solver.assert(tree.root[0].not());
        }
        for (i, row) in tree.rows.iter().enumerate() {
            choose(solver, &active[i], &row.tag);
            let mut previous = active[i].clone();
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
                            Bool::and(&[expected.clone(), edges[i][p][j].clone()])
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
                solver.assert(field[0].implies(Bool::or(&edges[i][p])));
            }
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
    #[cfg(test)]
    pub(super) fn opened_body(
        &self,
        s: &Syntax,
        edges: &Edges,
        nonce: &[Bool],
        solver: &Solver,
    ) -> Self {
        let root = Self::nonce_label(s, nonce);
        self.open_operand(s, edges, &Bool::or(nonce), &root, solver)
    }

    fn nonce_label(s: &Syntax, nonce: &[Bool]) -> Label {
        let mut root = label(s.leaves.len() + 2, None);
        for (i, b) in s.nonce.clone().zip(nonce) {
            root[i + 1] = b.clone();
        }
        root
    }

    pub(super) fn nonce_term(s: &Syntax, nonce: &[Bool]) -> Self {
        Self {
            root: Self::nonce_label(s, nonce),
            rows: vec![],
        }
    }

    /// Depths include the outer quantifier, so index d is replaced at depth d+1.
    pub(super) fn open_operand(
        &self,
        s: &Syntax,
        edges: &Edges,
        enabled: &Bool,
        replacement: &Label,
        solver: &Solver,
    ) -> Self {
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
                let insert = Bool::and(&[enabled.clone(), Bool::or(&replace)]);
                for (bit, new) in field.iter_mut().zip(replacement) {
                    *bit = insert.ite(new, &*bit);
                }
            }
        }
        transformed.operand(1, edges, solver)
    }
    /// A compound insertion appears as an impossible (all-true) field in both
    /// aligned outer trees. The original source edges still describe the body.
    pub(super) fn replacement_label(
        &self,
        s: &Syntax,
        owner_nonce: &[Bool],
        instantiates: &Bool,
    ) -> Label {
        Self::nonce_label(s, owner_nonce)
            .iter()
            .zip(&self.root)
            .map(|(owner, bit)| {
                instantiates.ite(&Bool::or(&[self.root[0].clone(), bit.clone()]), owner)
            })
            .collect()
    }

    pub(super) fn compound(&self) -> &Bool {
        &self.root[0]
    }

    /// Grid entry (i,j) compares replacement row i with result row j. The
    /// first child lookup is shared across all result parents at that position.
    fn subtree_matches(&self, edges: &Edges, result: &Tree, result_edges: &Edges) -> Vec<Bool> {
        let mut grid: Vec<Vec<Bool>> = vec![Vec::new(); self.rows.len()];
        for i in (0..self.rows.len()).rev() {
            let row = &self.rows[i];
            let lookup: Vec<Vec<_>> = edges[i]
                .iter()
                .map(|targets| {
                    (0..result.rows.len())
                        .map(|l| {
                            Bool::or(
                                &(i + 1..self.rows.len())
                                    .map(|k| Bool::and(&[targets[k].clone(), grid[k][l].clone()]))
                                    .collect::<Vec<_>>(),
                            )
                        })
                        .collect()
                })
                .collect();
            grid[i] = result
                .rows
                .iter()
                .enumerate()
                .map(|(j, other)| {
                    let mut checks = vec![Bool::or(&row.tag), same_row(row, other)];
                    for (p, field) in row.fields.iter().enumerate() {
                        let children = Bool::or(
                            &(j + 1..result.rows.len())
                                .map(|l| {
                                    Bool::and(&[
                                        result_edges[j][p][l].clone(),
                                        lookup[p][l].clone(),
                                    ])
                                })
                                .collect::<Vec<_>>(),
                        );
                        checks.push(field[0].implies(children));
                    }
                    Bool::and(&checks)
                })
                .collect();
        }
        grid.into_iter().next().unwrap_or_default()
    }

    /// Replace each selected occurrence of the entire term by the marker used
    /// by open_operand. Alignment with the source fixes precisely which
    /// occurrences are insertion sites (an equal subtree may occur elsewhere).
    pub(super) fn outer_result(&self, term: &Tree, solver: &Solver) -> Self {
        let (_, edges) = self.topology(|_| {});
        let matches = term.subtree_matches(&term.topology(|_| {}).1, self, &edges);
        if matches.is_empty() {
            return self.clone();
        }
        let sites: Vec<_> = matches
            .iter()
            .map(|equal| {
                let site = Bool::fresh_const("inserted_term");
                solver.assert(site.implies(Bool::and(&[term.root[0].clone(), equal.clone()])));
                site
            })
            .collect();
        let mut outer = self.clone();
        let mut incoming = vec![vec![]; sites.len()];
        incoming[0].push(self.root[0].clone());
        let mut members = Vec::with_capacity(sites.len());
        for (i, site) in sites.iter().enumerate() {
            let reachable = Bool::or(&incoming[i]);
            solver.assert(site.implies(&reachable));
            let member = Bool::and(&[reachable, site.not()]);
            for (p, field) in outer.rows[i].fields.iter_mut().enumerate() {
                let mut inserted = Vec::new();
                for j in i + 1..sites.len() {
                    let edge = &edges[i][p][j];
                    incoming[j].push(Bool::and(&[member.clone(), edge.clone()]));
                    inserted.push(Bool::and(&[edge.clone(), sites[j].clone()]));
                }
                let mark = Bool::or(&inserted);
                for bit in field {
                    *bit = Bool::or(&[mark.clone(), bit.clone()]);
                }
            }
            members.push(member);
        }
        let root = self
            .root
            .iter()
            .map(|bit| Bool::or(&[sites[0].clone(), bit.clone()]))
            .collect();
        outer.filtered(root, &members, solver)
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
    pub(super) fn labels(&self) -> impl Iterator<Item = &[Bool]> {
        std::iter::once(&self.root)
            .chain(self.rows.iter().flat_map(|row| &row.fields))
            .map(Vec::as_slice)
    }
    pub(super) fn head_tags(&self) -> impl Iterator<Item = &[Bool]> {
        self.rows.iter().map(|row| row.tag.as_slice())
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
                    Connective::Equality => s.connective("Compare", Some("Eq")),
                    Connective::Exists => s.connective("Quantified", Some("Exists")),
                }]
                .clone()
            })
            .unwrap_or_else(|| Bool::from_bool(false))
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
        let mut members: Vec<Bool> = Vec::with_capacity(cap);
        for i in 0..cap {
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
            members.push(member);
        }
        self.filtered(root, &members, solver)
    }
    fn filtered(&self, root: Label, members: &[Bool], solver: &Solver) -> Self {
        let cap = self.rows.len();
        let atoms = root.len() - 1;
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
        let mut count = label(cap, Some(0));
        for (i, (row, member)) in self.rows.iter().zip(members).enumerate() {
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

#[test]
fn expression_shortcuts_follow_from_baseline_and_use_pre_field_state() {
    use super::super::tests::{and, atom};

    let solver = z3::Tactic::new("sat").solver();
    let mut codec = ExprDatatype::scoped("shortcut_tree", 3);
    // The two compound fields of the root are separated by an inline leaf.
    let value = codec
        .encode(&and(vec![
            and(vec![atom("p")]),
            atom("q"),
            and(vec![atom("r")]),
        ]))
        .unwrap();
    let syntax = Syntax::new(&codec, 4, 0);
    let expected = Tree::ground(&value, &codec, &syntax, 4).unwrap().unwrap();
    let (tree, _) = Tree::symbolic(
        &solver,
        &Bool::fresh_const("enabled"),
        &syntax,
        4,
        Kind::Expr,
        false,
    );
    let shortcuts = Solver::new();
    let mut history = Vec::new();
    let (active, _) =
        tree.topology(|assigned| propagation::record_discovery(&mut history, assigned, &shortcuts));
    assert_eq!(history.len(), tree.capacity() * syntax.width);
    propagation::active_shortcuts(&active, &shortcuts);
    let clauses = shortcuts.get_assertions();
    assert!(!clauses.is_empty());
    assert_eq!(
        solver.check_assumptions(&[Bool::and(&clauses).not()]),
        SatResult::Unsat
    );

    solver.assert(tree.same(&expected));
    assert_eq!(solver.check(), SatResult::Sat);
    let model = solver.get_model().unwrap();
    for (before, count) in history.iter().zip([1, 2, 2, 3]) {
        for (j, bit) in before.iter().enumerate() {
            assert_eq!(truth(&model, bit), j < count);
        }
    }
}
