//! Canonical BFS occurrence records. Label zero denotes implication and
//! labels 1..=atoms denote variables. An absent field has all bits false.
use super::*;

type Label = Vec<Bool>;
type Row = [Label; 2];
type Edges = Vec<[Vec<Bool>; 2]>;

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

fn same_label(a: &Label, b: &Label) -> Bool {
    Bool::and(
        &a.iter()
            .zip(b)
            .map(|(left, right)| left.eq(right))
            .collect::<Vec<_>>(),
    )
}

fn same_row(a: &Row, b: &Row) -> Bool {
    Bool::and(&[same_label(&a[0], &b[0]), same_label(&a[1], &b[1])])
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

pub(super) fn implication(left: Expr<()>, right: Expr<()>) -> Expr<()> {
    Expr::new(RawExpr::LogicChain(crate::LogicChain {
        start: left,
        assertions: vec![(Logic::Imp, right)],
    }))
}

impl Tree {
    // Validate the whole input, including descendants beyond the capacity.
    pub(super) fn ground(
        formula: &Expr<()>,
        atoms: &[Variable],
        cap: usize,
    ) -> Result<Option<Self>, SearchError> {
        let mut pending = std::collections::VecDeque::new();
        fn field<'a>(
            value: &'a Expr<()>,
            atoms: &[Variable],
            pending: &mut std::collections::VecDeque<(&'a Expr<()>, &'a Expr<()>)>,
        ) -> Result<Label, SearchError> {
            let index = if let Some(children) = operands(value) {
                pending.push_back(children);
                0
            } else if let RawExpr::Variable(v) = &value.raw
                && let Ok(i) = atoms.binary_search(v)
            {
                i + 1
            } else {
                return Err(smt_dt::Error::Unsupported(
                    "implication SAT requires Boolean variables and binary implication",
                )
                .into());
            };
            Ok(label(atoms.len(), Some(index)))
        }
        let root = field(formula, atoms, &mut pending)?;
        let mut rows = Vec::new();
        let mut size = 0;
        while let Some((a, b)) = pending.pop_front() {
            let row = [
                field(a, atoms, &mut pending)?,
                field(b, atoms, &mut pending)?,
            ];
            size += 1;
            if size <= cap {
                rows.push(row);
            }
        }
        if size > cap {
            return Ok(None);
        }
        rows.resize_with(cap, || std::array::from_fn(|_| label(atoms.len(), None)));
        Ok(Some(Self { root, rows }))
    }

    pub(super) fn symbolic(
        solver: &Solver,
        enabled: &Bool,
        atoms: usize,
        cap: usize,
    ) -> (Self, Edges) {
        let fresh = || {
            (0..=atoms)
                .map(|_| Bool::fresh_const("formula_tag"))
                .collect::<Label>()
        };
        let root = fresh();
        choose(solver, enabled, &root);
        // The true prefix denotes all compound occurrences assigned so far.
        let mut assigned = vec![Bool::from_bool(false); cap];
        if let Some(first) = assigned.first_mut() {
            *first = root[0].clone();
        } else {
            solver.assert(root[0].not());
        }
        let mut rows = Vec::with_capacity(cap);
        let mut edges = Vec::with_capacity(cap);
        for i in 0..cap {
            let active = assigned[i].clone();
            let row: Row = std::array::from_fn(|_| fresh());
            let destinations = row.each_ref().map(|field| {
                choose(solver, &active, field);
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
                dest
            });
            rows.push(row);
            edges.push(destinations);
        }
        (Self { root, rows }, edges)
    }

    pub(super) fn same(&self, other: &Self) -> Bool {
        debug_assert_eq!(self.rows.len(), other.rows.len());
        let mut bits = vec![same_label(&self.root, &other.root)];
        bits.extend(
            self.rows
                .iter()
                .zip(&other.rows)
                .map(|(a, b)| same_row(a, b)),
        );
        Bool::and(&bits)
    }

    pub(super) fn capacity(&self) -> usize {
        self.rows.len()
    }

    pub(super) fn compound(&self) -> &Bool {
        &self.root[0]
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
            .map(|row| row[position].clone())
            .unwrap_or_else(|| label(atoms, None));
        let rows = (0..cap)
            .map(|_| {
                std::array::from_fn(|_| {
                    (0..=atoms)
                        .map(|_| Bool::fresh_const("aligned_field"))
                        .collect()
                })
            })
            .collect();
        let out = Self { root, rows };
        let mut members: Vec<Bool> = Vec::with_capacity(cap);
        let mut count = label(cap, Some(0));
        for (i, row) in self.rows.iter().enumerate() {
            let mut incoming = vec![edges[0][position][i].clone()];
            for (h, member) in members.iter().enumerate() {
                let child = Bool::or(&[edges[h][0][i].clone(), edges[h][1][i].clone()]);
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
            solver.assert(
                absent.implies(Bool::or(&row.iter().flatten().cloned().collect::<Vec<_>>()).not()),
            );
        }
        out
    }

    pub(super) fn read(
        &self,
        model: &z3::Model,
        atoms: &[Variable],
    ) -> Result<Expr<()>, SearchError> {
        enum Child {
            Compound(usize),
            Atom(Expr<()>),
        }
        let mut next = 0;
        let mut resolve = |field: &Label| -> Result<Child, SearchError> {
            let mut indices = (0..field.len()).filter(|&i| truth(model, &field[i]));
            let tag = indices
                .next()
                .ok_or_else(|| invalid("missing expression tag"))?;
            if indices.next().is_some() {
                return Err(invalid("ambiguous expression tag"));
            }
            if tag == 0 {
                let i = next;
                next += 1;
                Ok(Child::Compound(i))
            } else {
                Ok(Child::Atom(Expr::new(RawExpr::Variable(
                    atoms[tag - 1].clone(),
                ))))
            }
        };
        let root = resolve(&self.root)?;
        let mut rows = Vec::new();
        for row in &self.rows {
            if row[0].iter().all(|b| !truth(model, b)) {
                break;
            }
            rows.push([resolve(&row[0])?, resolve(&row[1])?]);
        }
        if next != rows.len() {
            return Err(invalid("incorrect number of compound occurrences"));
        }
        let mut values: Vec<Option<Expr<()>>> = vec![None; rows.len()];
        fn take(value: Child, values: &mut [Option<Expr<()>>]) -> Result<Expr<()>, SearchError> {
            match value {
                Child::Atom(atom) => Ok(atom),
                Child::Compound(i) => values
                    .get_mut(i)
                    .and_then(Option::take)
                    .ok_or_else(|| invalid("invalid occurrence edge")),
            }
        }
        for (i, [left, right]) in rows.into_iter().enumerate().rev() {
            values[i] = Some(implication(
                take(left, &mut values)?,
                take(right, &mut values)?,
            ));
        }
        take(root, &mut values)
    }
}
