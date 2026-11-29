//! Canonical preorder occurrence records. Label zero denotes a compound occurrence and
//! the other one-hot tags denote leaves. Two additional bits carry a natural literal.
//! An absent field has all bits false.
mod assoc;
mod comm;
use super::*;
use smt_dt::sat_schema::{Kind, Part, Syntax};

type Label = Vec<Bool>;
#[derive(Clone)]
struct Row {
    tag: Vec<Bool>,
    fields: Vec<Label>,
}
type Edges = Vec<Vec<Vec<Bool>>>;

// Little-endian Boolean indices keep the entire query in the SAT fragment.
type Index = Vec<Bool>;
pub(super) struct Layout {
    edges: Edges,
    ends: Vec<Index>,
    root_fields: Vec<(Index, Index)>,
    depths: Vec<Vec<Vec<Bool>>>,
}

fn index(value: usize, width: usize) -> Index {
    (0..width)
        .map(|b| Bool::from_bool(value & (1 << b) != 0))
        .collect()
}

fn at(bits: &[Bool], value: usize) -> Bool {
    Bool::and(
        &bits
            .iter()
            .enumerate()
            .map(|(b, bit)| {
                if value & (1 << b) == 0 {
                    bit.not()
                } else {
                    bit.clone()
                }
            })
            .collect::<Vec<_>>(),
    )
}

// Strict comparison with a host constant.
fn after(bits: &[Bool], value: usize) -> Bool {
    let mut greater = Bool::from_bool(false);
    for (b, bit) in bits.iter().enumerate() {
        greater = if value & (1 << b) == 0 {
            Bool::or(&[bit.clone(), greater])
        } else {
            Bool::and(&[bit.clone(), greater])
        };
    }
    greater
}

fn select_label(test: &Bool, yes: &Label, no: &Label) -> Label {
    yes.iter().zip(no).map(|(a, b)| test.ite(a, b)).collect()
}

fn select_row(test: &Bool, yes: &Row, no: &Row) -> Row {
    if let Some(t) = test.as_bool() {
        return if t { yes } else { no }.clone();
    }
    Row {
        tag: select_label(test, &yes.tag, &no.tag),
        fields: yes
            .fields
            .iter()
            .zip(&no.fields)
            .map(|(a, b)| select_label(test, a, b))
            .collect(),
    }
}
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

fn selected_match(targets: &[Bool], values: &[Bool]) -> Bool {
    Bool::or(
        &targets
            .iter()
            .zip(values)
            .map(|(edge, value)| Bool::and(&[edge.clone(), value.clone()]))
            .collect::<Vec<_>>(),
    )
}

// Look up the selected source child across all result columns once per field.
fn child_matches(targets: &[Bool], i: usize, grid: &[Vec<Bool>], columns: usize) -> Vec<Bool> {
    (0..columns)
        .map(|l| {
            Bool::or(
                &(i + 1..grid.len())
                    .map(|k| Bool::and(&[targets[k].clone(), grid[k][l].clone()]))
                    .collect::<Vec<_>>(),
            )
        })
        .collect::<Vec<_>>()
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
        let empty_label = || label(s.leaves.len() + 2, None);
        let mut root = empty_label();
        let mut rows: Vec<Row> = Vec::new();
        let mut pending: Vec<(Datatype, Option<(usize, usize)>)> = vec![(v.clone(), None)];
        let mut fits = true;
        while let Some((value, parent)) = pending.pop() {
            let mut out = empty_label();
            match s.split(c, &value)? {
                Part::Leaf(i, n) => {
                    out[i + 1] = Bool::from_bool(true);
                    let end = out.len();
                    for b in 0..2 {
                        out[end - 2 + b] = Bool::from_bool(n & (1 << b) != 0);
                    }
                }
                Part::Compound(head, args) => {
                    out[0] = Bool::from_bool(true);
                    let i = rows.len();
                    fits &= i < cap && head.is_some();
                    if fits {
                        rows.push(Row {
                            tag: label(s.heads.len() - 1, head),
                            fields: vec![empty_label(); s.width],
                        });
                    }
                    // Visit even over-budget children to diagnose unsupported syntax.
                    pending.extend(
                        args.into_iter()
                            .enumerate()
                            .rev()
                            .map(|(p, child)| (child, Some((i, p)))),
                    );
                }
            }
            if fits {
                if let Some((i, p)) = parent {
                    rows[i].fields[p] = out;
                } else {
                    root = out;
                }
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

    // A field consumes its child's entire interval. Child ends are available
    // when visiting rows in reverse; C+1 is an absorbing overflow sentinel.
    fn layout(&self) -> Layout {
        let cap = self.capacity();
        let width = (cap + 1).ilog2() as usize + 1;
        let overflow = cap + 1;
        let mut ends: Vec<Index> = vec![Vec::new(); cap];
        let mut edges = vec![Vec::new(); cap];
        let mut root_fields = Vec::new();
        for i in (0..cap).rev() {
            let mut cursor = index(i + 1, width);
            for field in &self.rows[i].fields {
                let starts: Vec<_> = (i + 1..cap).map(|j| at(&cursor, j)).collect();
                let invalid = after(&cursor, cap - 1);
                let child_end: Index = (0..width)
                    .map(|b| {
                        let mut choices: Vec<_> = starts
                            .iter()
                            .zip(&ends[i + 1..])
                            .map(|(hit, end)| Bool::and(&[hit.clone(), end[b].clone()]))
                            .collect();
                        if overflow & (1 << b) != 0 {
                            choices.push(invalid.clone());
                        }
                        Bool::or(&choices)
                    })
                    .collect();
                let next = select_label(&field[0], &child_end, &cursor);
                if i == 0 {
                    root_fields.push((cursor.clone(), next.clone()));
                }
                let mut targets = vec![Bool::from_bool(false); i + 1];
                targets.extend(
                    starts
                        .into_iter()
                        .map(|hit| Bool::and(&[field[0].clone(), hit])),
                );
                edges[i].push(targets);
                cursor = next;
            }
            ends[i] = cursor;
        }
        Layout {
            ends,
            edges,
            root_fields,
            depths: Vec::new(),
        }
    }
    pub(super) fn symbolic(
        solver: &Solver,
        enabled: &Bool,
        s: &Syntax,
        cap: usize,
        kind: Kind,
        shortcuts: bool,
    ) -> (Self, Layout) {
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
        let mut layout = tree.layout();
        let active: Vec<_> = (0..cap)
            .map(|i| Bool::and(&[tree.root[0].clone(), after(&layout.ends[0], i)]))
            .collect();
        if cap > 0 {
            solver.assert(tree.root[0].implies(after(&layout.ends[0], cap).not()));
        }
        let edges = &layout.edges;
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
        layout.depths = tree.depths(s, edges);
        for k in s.bound.clone() {
            solver.assert(tree.root[k + 1].not());
        }
        for (row, fields) in tree.rows.iter().zip(&layout.depths) {
            for (field, depth) in row.fields.iter().zip(fields) {
                for (idx, k) in s.bound.clone().enumerate() {
                    solver.assert(field[k + 1].implies(Bool::or(&depth[idx + 1..])));
                }
            }
        }
        (tree, layout)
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
    pub(super) fn opened_body(&self, s: &Syntax, layout: &Layout, nonce: &[Bool]) -> Self {
        self.opening_fields(s, layout, &Bool::or(nonce), &Self::nonce_label(s, nonce))
            .0
            .operand(1, layout)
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
    pub(super) fn opening_fields(
        &self,
        s: &Syntax,
        layout: &Layout,
        enabled: &Bool,
        replacement: &Label,
    ) -> (Self, Vec<Vec<Bool>>) {
        let mut sites = Vec::new();
        let mut transformed = self.clone();
        for (row, fields) in transformed.rows.iter_mut().zip(&layout.depths) {
            let mut row_sites = Vec::new();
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
                row_sites.push(insert.clone());
                for (bit, new) in field.iter_mut().zip(replacement) {
                    *bit = insert.ite(new, &*bit);
                }
            }
            sites.push(row_sites);
        }
        (transformed, sites)
    }
    pub(super) fn replacement_label(
        &self,
        s: &Syntax,
        owner_nonce: &[Bool],
        instantiates: &Bool,
    ) -> Label {
        select_label(instantiates, &self.root, &Self::nonce_label(s, owner_nonce))
    }

    pub(super) fn compound(&self) -> &Bool {
        &self.root[0]
    }

    // Each candidate has a fixed base j. Equality of the interval length
    // and of all active term rows determines the entire replacement subtree.
    fn replacement_matches(&self, result: &Tree, layout: &Layout) -> Vec<Bool> {
        (0..result.capacity())
            .map(|j| {
                let mut checks = vec![self.root[0].clone(), Bool::or(&result.rows[j].tag)];
                for (t, row) in self.rows.iter().enumerate() {
                    let active = Bool::or(&row.tag);
                    if let Some(other) = result.rows.get(j + t) {
                        checks.push(active.eq(after(&layout.ends[j], j + t)));
                        checks.push(active.implies(same_row(row, other)));
                    } else {
                        checks.push(active.not());
                    }
                }
                if j + self.capacity() < result.capacity() {
                    checks.push(after(&layout.ends[j], j + self.capacity()).not());
                }
                Bool::and(&checks)
            })
            .collect()
    }

    /// Root and field matches for one equality operand. Inline fields have no
    /// row of their own; compound fields select the matching preorder interval.
    fn occurrence_matches(&self, pattern: &Tree, layout: &Layout) -> (Bool, Vec<Vec<Bool>>) {
        let rows = pattern.replacement_matches(self, layout);
        let leaf =
            |label: &Label| Bool::and(&[pattern.root[0].not(), same_label(&pattern.root, label)]);
        let root = Bool::or(&[
            leaf(&self.root),
            rows.first()
                .cloned()
                .unwrap_or_else(|| Bool::from_bool(false)),
        ]);
        let fields = self
            .rows
            .iter()
            .zip(&layout.edges)
            .map(|(row, edges)| {
                row.fields
                    .iter()
                    .zip(edges)
                    .map(|(field, targets)| {
                        Bool::or(&[leaf(field), selected_match(targets, &rows)])
                    })
                    .collect()
            })
            .collect();
        (root, fields)
    }

    /// Equality elimination with simultaneous replacement at a nonempty set
    /// of disjoint expression positions. Descending preserves the constructor;
    /// replacing a pair of roots consumes both complete subtrees.
    pub(super) fn substitution(&self, lhs: &Tree, rhs: &Tree, result: &Tree) -> Bool {
        let source_layout = self.layout();
        let result_layout = result.layout();
        let (source_root, left) = self.occurrence_matches(lhs, &source_layout);
        let (result_root, right) = result.occurrence_matches(rhs, &result_layout);
        let mut grid = vec![Vec::<Bool>::new(); self.capacity()];
        for i in (0..self.capacity()).rev() {
            let children: Vec<Vec<Bool>> = source_layout.edges[i]
                .iter()
                .map(|targets| child_matches(targets, i, &grid, result.capacity()))
                .collect();
            grid[i] = result
                .rows
                .iter()
                .enumerate()
                .map(|(j, other)| {
                    let row = &self.rows[i];
                    let mut checks = vec![same_label(&row.tag, &other.tag)];
                    for (p, field) in row.fields.iter().enumerate() {
                        let replace = Bool::and(&[left[i][p].clone(), right[j][p].clone()]);
                        let keep = Bool::and(&[
                            same_label(field, &other.fields[p]),
                            field[0]
                                .implies(selected_match(&result_layout.edges[j][p], &children[p])),
                        ]);
                        checks.push(Bool::or(&[replace, keep]));
                    }
                    Bool::and(&checks)
                })
                .collect();
        }
        let descendants = grid
            .first()
            .and_then(|r| r.first())
            .cloned()
            .unwrap_or_else(|| Bool::from_bool(false));
        let keep = Bool::and(&[
            same_label(&self.root, &result.root),
            self.root[0].implies(descendants),
        ]);
        let replace = Bool::and(&[source_root.clone(), result_root]);
        // Distinct ordered trees require a replacement. For identical trees,
        // a nonempty rewrite is possible exactly when lhs == rhs and lhs occurs.
        let occurs = Bool::or(
            &std::iter::once(source_root)
                .chain(left.into_iter().flatten())
                .collect::<Vec<_>>(),
        );
        Bool::and(&[
            Bool::or(&[keep, replace]),
            Bool::or(&[self.same(result).not(), Bool::and(&[lhs.same(rhs), occurs])]),
        ])
    }

    // Source edges and substitution sites refer to the original enclosing
    // binder. Opening changes leaf labels but never the source edge relation.
    pub(super) fn compound_opening(
        &self,
        layout: &Layout,
        sites: &[Vec<Bool>],
        term: &Tree,
        result: &Tree,
    ) -> Bool {
        if self.rows.is_empty() {
            return Bool::from_bool(false);
        }
        let dest = result.layout();
        let matches = term.replacement_matches(result, &dest);
        let mut grid = vec![Vec::<Bool>::new(); self.capacity()];
        // Compare a source field with a result field. Ordinary compound fields
        // descend on both sides. A bound leaf switches to whole-term equality.
        let field_matches =
            |i: usize, p: usize, other: &Label, targets: &[Bool], child_matches: &[Bool]| {
                sites[i][p].ite(
                    &selected_match(targets, &matches),
                    &Bool::and(&[
                        same_label(&self.rows[i].fields[p], other),
                        // The transformed label may be compound at a substitution site.
                        self.rows[i].fields[p][0].implies(selected_match(targets, child_matches)),
                    ]),
                )
            };
        // Row zero is the enclosing quantifier. Only its body participates.
        for i in (1..self.capacity()).rev() {
            let children: Vec<_> = layout.edges[i]
                .iter()
                .map(|targets| child_matches(targets, i, &grid, result.capacity()))
                .collect();
            grid[i] = result
                .rows
                .iter()
                .enumerate()
                .map(|(j, row)| {
                    let mut checks = vec![same_label(&self.rows[i].tag, &row.tag)];
                    for (p, other) in row.fields.iter().enumerate() {
                        checks.push(field_matches(i, p, other, &dest.edges[j][p], &children[p]));
                    }
                    Bool::and(&checks)
                })
                .collect();
        }
        let children = child_matches(&layout.edges[0][1], 0, &grid, result.capacity());
        let mut root_target = vec![Bool::from_bool(false); result.capacity()];
        if let Some(first) = root_target.first_mut() {
            *first = result.root[0].clone();
        }
        field_matches(0, 1, &result.root, &root_target, &children)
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

    // A routed view is defined by its selected source; it needs no topology circuitry.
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
    // A generated disjunction may have unconstrained disjuncts. Keep known
    // non-Boolean leaves out of proposition positions even on unused branches.
    pub(super) fn require_formula_leaves(
        &self,
        s: &Syntax,
        non_boolean: &[usize],
        solver: &Solver,
    ) {
        let eligible = |field: &Label| {
            Bool::or(
                &non_boolean
                    .iter()
                    .map(|&i| field[i].clone())
                    .collect::<Vec<_>>(),
            )
            .not()
        };
        solver.assert(eligible(&self.root));
        let logical_heads = [
            s.connective("Implies", None),
            s.connective("Finite", Some("And")),
            s.connective("Finite", Some("Or")),
            s.connective("Unary", Some("Not")),
        ];
        for row in &self.rows {
            let logical = Bool::or(&logical_heads.map(|h| row.tag[h].clone()));
            for field in &row.fields {
                solver.assert(logical.implies(eligible(field)));
            }
            let binder = Bool::or(&[
                row.tag[s.connective("Quantified", Some("Forall"))].clone(),
                row.tag[s.connective("Quantified", Some("Exists"))].clone(),
            ]);
            solver.assert(binder.implies(eligible(&row.fields[1])));
        }
    }
    pub(super) fn present(&self) -> Bool {
        Bool::or(&self.root)
    }
    /// Extract a standalone canonical sequence for one immediate operand.
    pub(super) fn operand(&self, position: usize, layout: &Layout) -> Self {
        let Some(first) = self.rows.first() else {
            return Self {
                root: label(self.root.len() - 1, None),
                rows: Vec::new(),
            };
        };
        let root = first.fields[position].clone();
        let (base, end) = &layout.root_fields[position];
        let empty = Row {
            tag: label(first.tag.len() - 1, None),
            fields: vec![label(root.len() - 1, None); first.fields.len()],
        };
        // Row zero belongs to the enclosing expression. Shifting rows 1..C
        // by base-1 avoids a layer of payload muxes when C is a power of two.
        let mut rows: Vec<_> = self
            .rows
            .iter()
            .enumerate()
            .skip(1)
            .map(|(i, row)| select_row(&after(end, i), row, &empty))
            .collect();
        if position != 0 {
            // Subtract one bitwise. The first operand always starts at row 1.
            let mut borrow = Bool::from_bool(true);
            for (b, bit) in base.iter().enumerate() {
                let stride = 1 << b;
                if stride > rows.len() {
                    break;
                }
                let shift = bit.xor(&borrow);
                borrow = Bool::and(&[borrow, bit.not()]);
                rows = (0..rows.len())
                    .map(|i| select_row(&shift, rows.get(i + stride).unwrap_or(&empty), &rows[i]))
                    .collect();
            }
        }
        rows.push(empty);
        Self { root, rows }
    }

    pub(super) fn read(
        &self,
        model: &z3::Model,
        s: &Syntax,
        c: &ExprDatatype,
    ) -> Result<Datatype, SearchError> {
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
        fn consume(
            field: &Label,
            rows: &mut std::slice::Iter<'_, Row>,
            model: &z3::Model,
            s: &Syntax,
            c: &ExprDatatype,
            selected: &impl Fn(&[Bool]) -> Result<Option<usize>, SearchError>,
        ) -> Result<Option<(Kind, Datatype)>, SearchError> {
            let tag = selected(&field[..=s.leaves.len()])?;
            let literal = field[s.leaves.len() + 1..]
                .iter()
                .enumerate()
                .fold(0, |v, (i, b)| v | ((truth(model, b) as u64) << i));
            if tag == Some(s.literal + 1) {
                return Ok(Some((Kind::Expr, c.literal(literal))));
            }
            if literal != 0 {
                return Err(invalid("literal payload on a different constructor"));
            }
            match tag {
                None => Ok(None),
                Some(0) => {
                    let row = rows
                        .next()
                        .ok_or_else(|| invalid("missing preorder child"))?;
                    let tag =
                        selected(&row.tag)?.ok_or_else(|| invalid("missing expression tag"))?;
                    let head = &s.heads[tag];
                    let mut args = Vec::new();
                    for (p, field) in row.fields.iter().enumerate() {
                        match consume(field, rows, model, s, c, selected)? {
                            Some((kind, value))
                                if p == args.len() && head.fields.get(p) == Some(&kind) =>
                            {
                                args.push(value)
                            }
                            None if head.variadic || p >= head.fields.len() => (),
                            _ => return Err(invalid("invalid expression field sort or arity")),
                        }
                    }
                    Ok(Some((head.kind, s.assemble(c, tag, &args)?)))
                }
                Some(i) => Ok(Some(s.leaves[i - 1].clone())),
            }
        }
        let mut rows = self.rows.iter();
        let (_, root) = consume(&self.root, &mut rows, model, s, c, &selected)?
            .ok_or_else(|| invalid("missing expression root"))?;
        if rows.any(|row| !truth(model, &row.absent())) {
            return Err(invalid("unreachable expression rows"));
        }
        Ok(root)
    }
}

#[test]
fn preorder_intervals_fix_the_layout_and_bound_operand_alignment() {
    use super::super::tests::atom;
    let left = implication(atom("p"), implication(atom("q"), atom("r")));
    let right = implication(implication(atom("s"), atom("t")), atom("u"));
    let formula = implication(left.clone(), right.clone());
    let cap = 6; // Five occurrences followed by padding.
    let mut codec = ExprDatatype::scoped("preorder", 2);
    let raw = codec.encode(&formula).unwrap();
    let syntax = Syntax::new(&codec, cap, 0);
    let ground = Tree::ground(&raw, &codec, &syntax, cap).unwrap().unwrap();
    let solver = z3::Tactic::new("sat").solver();
    let (tree, layout) = Tree::symbolic(
        &solver,
        &Bool::from_bool(true),
        &syntax,
        cap,
        Kind::Expr,
        false,
    );
    let active: Vec<_> = tree.rows.iter().map(|row| Bool::or(&row.tag)).collect();
    let shortcuts = Solver::new();
    propagation::active_shortcuts(&active, &shortcuts);
    assert_eq!(
        solver.check_assumptions(&[Bool::and(&shortcuts.get_assertions()).not()]),
        SatResult::Unsat
    );

    solver.assert(tree.has_tag(&syntax, Connective::Imp));
    for (p, expr) in [left, right].iter().enumerate() {
        let raw = codec.encode(expr).unwrap();
        let expected = Tree::ground(&raw, &codec, &syntax, 2).unwrap().unwrap();
        solver.assert(tree.operand(p, &layout).same(&expected));
    }
    assert_eq!(solver.check(), SatResult::Sat);
    assert_eq!(
        tree.read(&solver.get_model().unwrap(), &syntax, &codec)
            .unwrap(),
        raw
    );
    assert_eq!(
        solver.check_assumptions(&[tree.same(&ground).not()]),
        SatResult::Unsat
    );
    let mut bfs = ground.clone();
    bfs.rows.swap(2, 3);
    assert_eq!(
        solver.check_assumptions(&[tree.same(&bfs)]),
        SatResult::Unsat
    );
    for (i, end) in [5, 3, 3, 5, 5].into_iter().enumerate() {
        assert_eq!(
            solver.check_assumptions(&[at(&layout.ends[i], end).not()]),
            SatResult::Unsat
        );
    }

    // The decoder checks the record independently of the interval gates.
    assert_eq!(solver.check(), SatResult::Sat);
    let model = solver.get_model().unwrap();
    let mut truncated = ground.clone();
    truncated.rows.truncate(4);
    assert!(truncated.read(&model, &syntax, &codec).is_err());
    let mut trailing = ground;
    trailing.rows[5] = trailing.rows[4].clone();
    assert!(trailing.read(&model, &syntax, &codec).is_err());
}
