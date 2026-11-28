//! Canonical BFS occurrence records. Label zero denotes a compound occurrence and
//! labels 1..=atoms denote variables. An absent field has all bits false.
use super::*;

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
}
use Connective::*;

impl Row {
    fn fresh(atoms: usize, width: usize) -> Self {
        Self {
            tag: (0..3).map(|_| Bool::fresh_const("connective")).collect(),
            fields: (0..width).map(|_| fresh_label(atoms)).collect(),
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
        arity: usize,
    ) -> Result<Option<Self>, SearchError> {
        let width = arity.max(2);
        let mut pending = std::collections::VecDeque::new();
        fn field<'a>(
            value: &'a Expr<()>,
            atoms: &[Variable],
            arity: usize,
            pending: &mut std::collections::VecDeque<(Connective, Vec<&'a Expr<()>>)>,
        ) -> Result<Label, SearchError> {
            let unsupported = || {
                smt_dt::Error::Unsupported(
                    "propositional SAT requires Boolean variables, implication, conjunction or disjunction",
                )
            };
            let (tag, children) = match &value.raw {
                RawExpr::Variable(v) => {
                    let index = atoms.binary_search(v).map_err(|_| unsupported())?;
                    return Ok(label(atoms.len(), Some(index + 1)));
                }
                RawExpr::Finop(op @ (Finop::And | Finop::Or), args) => {
                    if args.len() > arity {
                        return Err(smt_dt::Error::ArityLimit {
                            actual: args.len(),
                            limit: arity,
                        }
                        .into());
                    }
                    (
                        if *op == Finop::And { And } else { Or },
                        args.iter().collect(),
                    )
                }
                _ => {
                    let (left, right) = operands(value).ok_or_else(unsupported)?;
                    (Imp, vec![left, right])
                }
            };
            pending.push_back((tag, children));
            Ok(label(atoms.len(), Some(0)))
        }
        let root = field(formula, atoms, arity, &mut pending)?;
        let mut rows = Vec::new();
        let mut size = 0;
        while let Some((tag, children)) = pending.pop_front() {
            let mut fields = children
                .into_iter()
                .map(|v| field(v, atoms, arity, &mut pending))
                .collect::<Result<Vec<_>, _>>()?;
            size += 1;
            if size <= cap {
                fields.resize_with(width, || label(atoms.len(), None));
                rows.push(Row {
                    tag: label(2, Some(tag as usize)),
                    fields,
                });
            }
        }
        if size > cap {
            return Ok(None);
        }
        rows.resize_with(cap, || Row {
            tag: label(2, None),
            fields: vec![label(atoms.len(), None); width],
        });
        Ok(Some(Self { root, rows }))
    }

    pub(super) fn symbolic(
        solver: &Solver,
        enabled: &Bool,
        atoms: usize,
        cap: usize,
        arity: usize,
    ) -> (Self, Edges) {
        let tree = Self::record(atoms, cap, arity);
        let root = &tree.root;
        choose(solver, enabled, root);
        // The true prefix denotes all compound occurrences assigned so far.
        let mut assigned = vec![Bool::from_bool(false); cap];
        if let Some(first) = assigned.first_mut() {
            *first = root[0].clone();
        } else {
            solver.assert(root[0].not());
        }
        let mut edges = Vec::with_capacity(cap);
        for (i, row) in tree.rows.iter().enumerate() {
            let active = assigned[i].clone();
            choose(solver, &active, &row.tag);
            let mut destinations = Vec::with_capacity(row.fields.len());
            let mut previous = active.clone();
            for (p, field) in row.fields.iter().enumerate() {
                let present = Bool::or(field);
                solver.assert(at_most(field, 1));
                solver.assert(present.implies(&previous));
                solver.assert(row.tag[Imp as usize].implies(if p < 2 {
                    present.clone()
                } else {
                    present.not()
                }));
                if p >= arity {
                    solver.assert(present.implies(&row.tag[Imp as usize]));
                }
                previous = present;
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
        (tree, edges)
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

    // A routed view is defined by its selected source; it needs no BFS circuitry.
    pub(super) fn record(atoms: usize, cap: usize, arity: usize) -> Self {
        Self {
            root: fresh_label(atoms),
            rows: (0..cap).map(|_| Row::fresh(atoms, arity.max(2))).collect(),
        }
    }

    pub(super) fn capacity(&self) -> usize {
        self.rows.len()
    }

    pub(super) fn has_tag(&self, tag: Connective) -> Bool {
        self.rows
            .first()
            .map(|row| row.tag[tag as usize].clone())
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
        let rows = self
            .rows
            .iter()
            .map(|row| Row::fresh(atoms, row.fields.len()))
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
            let Some(tag) = row.tag.iter().position(|bit| truth(model, bit)) else {
                break;
            };
            let children = row
                .fields
                .iter()
                .take_while(|field| field.iter().any(|b| truth(model, b)))
                .map(&mut resolve)
                .collect::<Result<Vec<_>, _>>()?;
            rows.push((tag, children));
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
        for (i, (tag, children)) in rows.into_iter().enumerate().rev() {
            let args = children
                .into_iter()
                .map(|v| take(v, &mut values))
                .collect::<Result<Vec<_>, _>>()?;
            values[i] = Some(if tag == Imp as usize {
                let [left, right] = args
                    .try_into()
                    .map_err(|_| invalid("invalid implication arity"))?;
                implication(left, right)
            } else {
                Expr::new(RawExpr::Finop(
                    if tag == And as usize {
                        Finop::And
                    } else {
                        Finop::Or
                    },
                    args,
                ))
            });
        }
        take(root, &mut values)
    }
}
