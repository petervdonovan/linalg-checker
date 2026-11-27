//! Canonical expression coverage, lexical scope and finite substitution.
mod tree;
use super::*;
use std::collections::HashSet;
use z3::{DatatypeAccessor, DatatypeBuilder, ast::Dynamic};

const ARITY: usize = 3;

pub(crate) struct Traversal<'a> {
    codec: &'a ExprDatatype,
    nonce_guards: Vec<Bool>,
    kinds: Vec<&'a DatatypeSort>,
    value: DatatypeSort,
    formula_trees: bool,
}

struct Case {
    kind: usize,
    constructor: usize,
    guard: Bool,
    fields: Vec<Dynamic>,
    children: Vec<(usize, usize, bool)>,
}

struct Node {
    compound: Bool,
    children: [Datatype; ARITY],
    enters_binder: [Bool; ARITY],
    cases: Vec<Case>,
}

#[derive(Clone)]
pub(crate) struct Group {
    pub(crate) slots: Vec<Datatype>,
    children: Vec<[Datatype; ARITY]>,
    edges: Vec<[Vec<Bool>; ARITY]>,
    pub(crate) concrete: bool,
}

impl Group {
    pub(crate) fn routed(slots: Vec<Datatype>) -> Self {
        Self {
            slots,
            children: Vec::new(),
            edges: Vec::new(),
            concrete: false,
        }
    }
}

impl<'a> Traversal<'a> {
    pub(crate) fn new(codec: &'a ExprDatatype, namespace: &str) -> Self {
        let mut kinds = vec![&codec.schema.expr, &codec.schema.ty, &codec.schema.list];
        kinds.extend(&codec.schema.finite_lists);
        let mut builder = DatatypeBuilder::new(format!("{namespace}.Value"))
            .variant(&format!("{namespace}.Absent"), vec![]);
        for (i, kind) in kinds.iter().enumerate() {
            builder = builder.variant(
                &format!("{namespace}.Value{i}"),
                vec![(
                    &format!("{namespace}.value{i}"),
                    DatatypeAccessor::sort(kind.sort.clone()),
                )],
            );
        }
        Self {
            codec,
            nonce_guards: Vec::new(),
            kinds,
            value: builder.finish(),
            formula_trees: false,
        }
    }

    pub(crate) fn with_nonces(mut self, guards: Vec<Bool>) -> Self {
        self.nonce_guards = guards;
        self
    }

    pub(crate) fn with_formula_trees(mut self, enabled: bool) -> Self {
        self.formula_trees = enabled;
        self
    }

    pub(crate) fn formula_trees(&self) -> bool {
        self.formula_trees
    }

    pub(crate) fn concrete_formula(&self, root: &Datatype, capacity: usize) -> Option<Group> {
        if self.formula_trees {
            self.concrete_tree(root, capacity)
        } else {
            self.concrete(root, capacity)
        }
    }

    /// Exact occurrence summaries indexed by nonce slot. Lexical binders
    /// affect de Bruijn indices only, so shared values need no depth index.
    pub(crate) fn occurrences(
        &self,
        root: &Datatype,
        group: &Group,
        enabled: &Bool,
        constraints: &mut Vec<Bool>,
    ) -> Vec<Bool> {
        if !group.edges.is_empty() {
            return self.tree_occurrences(root, group, enabled);
        }
        let slots = &group.slots;
        let empty = self.empty();
        let children = &group.children;
        debug_assert_eq!(children.len(), slots.len());
        let root = self.wrap(root);
        self.nonce_guards
            .iter()
            .enumerate()
            .map(|(index, available)| {
                let nonce = self.wrap(&self.codec.nonce(index));
                let bits = slots
                    .iter()
                    .map(|_| Bool::fresh_const("nonce_in_expression"))
                    .collect::<Vec<_>>();
                let occurs = |value: &Datatype| {
                    let mut matches = vec![value.eq(&nonce)];
                    matches.extend(
                        slots
                            .iter()
                            .zip(&bits)
                            .map(|(slot, bit)| Bool::and(&[value.eq(slot), bit.clone()])),
                    );
                    Bool::or(&matches)
                };
                for ((value, children), bit) in slots.iter().zip(children).zip(&bits) {
                    constraints.push(bit.eq(Bool::and(&[
                        enabled.clone(),
                        available.clone(),
                        value.eq(&empty).not(),
                        Bool::or(&children.iter().map(occurs).collect::<Vec<_>>()),
                    ])));
                }
                Bool::and(&[enabled.clone(), available.clone(), occurs(&root)])
            })
            .collect()
    }

    pub(crate) fn empty(&self) -> Datatype {
        self.value.variants[0]
            .constructor
            .apply(&[])
            .as_datatype()
            .unwrap()
    }

    fn wrap_at(&self, kind: usize, value: &Dynamic) -> Datatype {
        self.value.variants[kind + 1]
            .constructor
            .apply(&[value])
            .as_datatype()
            .unwrap()
    }

    fn unwrap_at(&self, kind: usize, value: &Datatype) -> Dynamic {
        self.value.variants[kind + 1].accessors[0].apply(&[value])
    }

    pub(crate) fn wrap(&self, value: &Datatype) -> Datatype {
        let kind = self
            .kinds
            .iter()
            .position(|kind| kind.sort == value.get_sort())
            .unwrap();
        self.wrap_at(kind, &Dynamic::from_ast(value))
    }

    pub(crate) fn fresh(&self, prefix: &str) -> Datatype {
        Datatype::fresh_const(prefix, &self.value.sort)
    }

    fn cases(&self, value: &Datatype) -> Vec<Case> {
        let mut result = Vec::new();
        for (kind, sort) in self.kinds.iter().enumerate() {
            let tagged = self.value.variants[kind + 1]
                .tester
                .apply(&[value])
                .as_bool()
                .unwrap();
            let payload = self.unwrap_at(kind, value);
            for (constructor, variant) in sort.variants.iter().enumerate() {
                let fields = variant
                    .accessors
                    .iter()
                    .map(|a| a.apply(&[&payload]))
                    .collect::<Vec<_>>();
                let name = variant.constructor.name();
                let children = fields
                    .iter()
                    .enumerate()
                    .filter_map(|(field, accessor)| {
                        let child_kind = self
                            .kinds
                            .iter()
                            .position(|k| k.sort == accessor.get_sort())?;
                        let bind = (name.ends_with(".Quantified") && field == 2)
                            || (name.ends_with(".SequenceOp") && field == 3)
                            || (name.ends_with(".Comprehension") && field == 1)
                            || (name.ends_with(".SequenceType") && field == 0);
                        Some((field, child_kind, bind))
                    })
                    .collect::<Vec<_>>();
                assert!(
                    children.len() <= ARITY,
                    "expression constructor exceeds traversal arity"
                );
                result.push(Case {
                    kind,
                    constructor,
                    fields,
                    children,
                    guard: Bool::and(&[
                        tagged.clone(),
                        variant.tester.apply(&[&payload]).as_bool().unwrap(),
                    ]),
                });
            }
        }
        result
    }

    fn inspect(&self, value: &Datatype, constraints: &mut Vec<Bool>) -> Node {
        let mut cases = self.cases(value);
        cases.retain_mut(|case| {
            case.guard = case.guard.simplify();
            case.guard.as_bool() != Some(false)
        });
        if value == &self.empty() || (cases.len() == 1 && cases[0].guard.as_bool() == Some(true)) {
            let selected = cases.first();
            let children = std::array::from_fn(|position| {
                selected
                    .and_then(|case| {
                        let &(field, kind, _) = case.children.get(position)?;
                        Some(self.wrap_at(kind, &case.fields[field].simplify()))
                    })
                    .unwrap_or_else(|| self.empty())
            });
            let enters_binder = std::array::from_fn(|position| {
                Bool::from_bool(selected.is_some_and(|case| {
                    case.children
                        .get(position)
                        .is_some_and(|&(_, _, bind)| bind)
                }))
            });
            let compound = Bool::from_bool(selected.is_some_and(|case| !case.children.is_empty()));
            return Node {
                compound,
                children,
                enters_binder,
                cases,
            };
        }
        let children = std::array::from_fn(|_| self.fresh("expr_child"));
        let mut binder_guards = std::array::from_fn::<_, ARITY, _>(|_| Vec::new());
        let mut compound = Vec::new();
        let empty = self.empty();
        for case in &cases {
            if !case.children.is_empty() {
                compound.push(case.guard.clone());
            }
            for (position, child) in children.iter().enumerate() {
                let selected = if let Some(&(field, kind, bind)) = case.children.get(position) {
                    if bind {
                        binder_guards[position].push(case.guard.clone());
                    }
                    self.wrap_at(kind, &case.fields[field])
                } else {
                    empty.clone()
                };
                constraints.push(case.guard.implies(child.eq(selected)));
            }
        }
        for child in &children {
            constraints.push(value.eq(&empty).implies(child.eq(&empty)));
        }
        Node {
            compound: Bool::or(&compound),
            children,
            enters_binder: binder_guards.map(|g| Bool::or(&g)),
            cases,
        }
    }

    // Concrete contextual values use the same ordered child relation and budget.
    pub(crate) fn concrete(&self, root: &Datatype, capacity: usize) -> Option<Group> {
        let mut pending = vec![self.wrap(root)];
        let mut slots = Vec::new();
        let mut seen = HashSet::new();
        let mut index = 0;
        while index < pending.len() {
            let value = &pending[index];
            index += 1;
            if !seen.insert(value.clone()) {
                continue;
            }
            let case = self
                .cases(value)
                .into_iter()
                .find(|case| case.guard.simplify().as_bool() == Some(true))?;
            if !case.children.is_empty() {
                if slots.len() == capacity {
                    return None;
                }
                slots.push(value.clone());
            }
            pending.extend(
                case.children
                    .into_iter()
                    .map(|(field, kind, _)| self.wrap_at(kind, &case.fields[field].simplify())),
            );
        }
        slots.resize(capacity, self.empty());
        Some(Group::routed(slots))
    }

    pub(crate) fn symbolic(
        &self,
        root: &Datatype,
        enabled: &Bool,
        capacity: usize,
        constraints: &mut Vec<Bool>,
    ) -> Group {
        let slots = (0..capacity)
            .map(|_| self.fresh("expression_slot"))
            .collect::<Vec<_>>();
        let empty = self.empty();
        let root = self.wrap(root);
        let active = slots.iter().map(|s| s.eq(&empty).not()).collect::<Vec<_>>();
        let root_present = Bool::and(&[enabled.clone(), self.compound(&root)]);
        if let Some(first) = slots.first() {
            constraints.push(root_present.eq(&active[0]));
            constraints.push(active[0].implies(first.eq(&root)));
        } else {
            constraints.push(root_present.not());
        }

        let nodes = slots
            .iter()
            .map(|s| self.inspect(s, constraints))
            .collect::<Vec<_>>();
        let mut discovered = (0..capacity)
            .map(|i| Bool::from_bool(i == 0))
            .collect::<Vec<_>>();
        for i in 0..capacity {
            constraints.push(active[i].implies(Bool::and(&[
                enabled.clone(),
                nodes[i].compound.clone(),
                discovered[i].clone(),
            ])));
            if i > 0 {
                constraints.push(active[i].implies(&active[i - 1]));
            }
            for j in 0..i {
                constraints.push(active[i].implies(slots[i].eq(&slots[j]).not()));
            }
            for child in &nodes[i].children {
                let edges = slots
                    .iter()
                    .zip(&active)
                    .map(|(slot, active)| Bool::and(&[active.clone(), child.eq(slot)]))
                    .collect::<Vec<_>>();
                let compound = self.compound(child);
                constraints
                    .push(Bool::and(&[active[i].clone(), compound]).implies(Bool::or(&edges)));
                for j in 1..capacity {
                    constraints.push(edges[j].implies(&discovered[j - 1]));
                }
                discovered = discovered
                    .into_iter()
                    .zip(edges)
                    .map(|(old, edge)| {
                        let next = Bool::fresh_const("expression_discovered");
                        constraints.push(next.eq(Bool::or(&[old, edge])));
                        next
                    })
                    .collect();
            }
        }

        self.scope(&root, enabled, &slots, &nodes, constraints);
        Group {
            slots,
            children: nodes.into_iter().map(|node| node.children).collect(),
            edges: Vec::new(),
            concrete: false,
        }
    }

    fn compound(&self, value: &Datatype) -> Bool {
        Bool::or(
            &self
                .cases(value)
                .into_iter()
                .filter(|c| !c.children.is_empty())
                .map(|c| c.guard)
                .collect::<Vec<_>>(),
        )
        .simplify()
    }

    fn bound(&self, value: &Datatype) -> (Bool, Datatype) {
        let payload = self.unwrap_at(0, value);
        let variant = self.kinds[0]
            .variants
            .iter()
            .find(|v| v.constructor.name().ends_with(".Bound"))
            .unwrap();
        (
            Bool::and(&[
                self.value.variants[1]
                    .tester
                    .apply(&[value])
                    .as_bool()
                    .unwrap(),
                variant.tester.apply(&[&payload]).as_bool().unwrap(),
            ]),
            variant.accessors[0]
                .apply(&[&payload])
                .as_datatype()
                .unwrap(),
        )
    }

    fn scope(
        &self,
        root: &Datatype,
        enabled: &Bool,
        slots: &[Datatype],
        nodes: &[Node],
        constraints: &mut Vec<Bool>,
    ) {
        let capacity = slots.len();
        let bounds = (0..capacity)
            .map(|d| self.codec.schema.natural(d as u64))
            .collect::<Vec<_>>();
        // A shared node can occur under several lexical contexts. Its chosen
        // depth is at most every incoming depth. The minimum is always a
        // witness when all occurrences are locally closed.
        let depths = (0..capacity)
            .map(|_| {
                std::iter::once(Bool::from_bool(true))
                    .chain((0..capacity).map(|_| Bool::fresh_const("expression_depth_at_least")))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        constraints.push(enabled.implies(self.bound(root).0.not()));
        for (i, slot) in slots.iter().enumerate() {
            constraints
                .push(Bool::and(&[enabled.clone(), root.eq(slot)]).implies(depths[i][1].not()));
            for pair in depths[i].windows(2) {
                constraints.push(pair[1].implies(&pair[0]));
            }
            let active = slot.eq(self.empty()).not();
            constraints.push(active.not().implies(depths[i][1].not()));
            constraints.push(active.implies(self.valid_list_payload(slot, capacity)));
            for (child, enters_binder) in nodes[i].children.iter().zip(&nodes[i].enters_binder) {
                let (is_bound, index) = self.bound(child);
                let parent_supports = |depth: usize| {
                    Bool::or(&[
                        depths[i][depth].clone(),
                        Bool::and(&[enters_binder.clone(), depths[i][depth - 1].clone()]),
                    ])
                };
                let allowed = bounds
                    .iter()
                    .enumerate()
                    .map(|(index_value, bound)| {
                        Bool::and(&[index.eq(bound), parent_supports(index_value + 1)])
                    })
                    .collect::<Vec<_>>();
                constraints.push(active.implies(self.known_atoms(child)));
                constraints
                    .push(Bool::and(&[active.clone(), is_bound]).implies(Bool::or(&allowed)));
                for (j, other) in slots.iter().enumerate() {
                    let edge = Bool::and(&[child.eq(other), other.eq(self.empty()).not()]);
                    for depth in 1..=capacity {
                        constraints.push(
                            Bool::and(&[edge.clone(), depths[j][depth].clone()])
                                .implies(parent_supports(depth)),
                        );
                    }
                }
            }
        }
        constraints.push(enabled.implies(self.known_atoms(root)));
    }

    fn valid_list_payload(&self, value: &Datatype, capacity: usize) -> Bool {
        let mut checks = Vec::new();
        for case in self.cases(value).into_iter().filter(|case| case.kind == 0) {
            let name = self.kinds[0].variants[case.constructor].constructor.name();
            if name.ends_with(".MatrixLiteral") {
                let mut cases = Vec::new();
                let mut remaining = case.fields[2].clone();
                let list = &self.codec.schema.list;
                let zero = self.codec.schema.natural(0);
                let mut prefix = Bool::from_bool(true);
                for length in 0..=capacity {
                    let nil = list.variants[0]
                        .tester
                        .apply(&[&remaining])
                        .as_bool()
                        .unwrap();
                    let dimensions = if length == 0 {
                        vec![Bool::and(&[
                            case.fields[0].eq(&zero),
                            case.fields[1].eq(&zero),
                        ])]
                    } else {
                        (1..=length)
                            .filter(|rows| length % rows == 0)
                            .map(|rows| {
                                Bool::and(&[
                                    case.fields[0].eq(self.codec.schema.natural(rows as u64)),
                                    case.fields[1]
                                        .eq(self.codec.schema.natural((length / rows) as u64)),
                                ])
                            })
                            .collect::<Vec<_>>()
                    };
                    cases.push(Bool::and(&[prefix.clone(), nil, Bool::or(&dimensions)]));
                    let cons = &list.variants[1];
                    prefix =
                        Bool::and(&[prefix, cons.tester.apply(&[&remaining]).as_bool().unwrap()]);
                    remaining = cons.accessors[1].apply(&[&remaining]);
                }
                checks.push(case.guard.implies(Bool::or(&cases)));
                continue;
            }
            if name.ends_with(".SequenceLiteral") {
                let cons = &self.codec.schema.list.variants[1];
                let list = &case.fields[0];
                let tail = cons.accessors[1].apply(&[list]);
                checks.push(case.guard.implies(Bool::and(&[
                    cons.tester.apply(&[list]).as_bool().unwrap(),
                    cons.tester.apply(&[&tail]).as_bool().unwrap(),
                ])));
                continue;
            }
        }
        Bool::and(&checks)
    }

    fn known_atoms(&self, value: &Datatype) -> Bool {
        let mut checks = Vec::new();
        for case in self.cases(value).into_iter().filter(|case| case.kind == 0) {
            let name = self.kinds[0].variants[case.constructor].constructor.name();
            if name.ends_with(".Nonce") {
                checks.push(
                    case.guard.implies(Bool::or(
                        &self
                            .nonce_guards
                            .iter()
                            .enumerate()
                            .map(|(slot, guard)| {
                                Bool::and(&[
                                    case.fields[0].eq(self.codec.schema.natural(slot as u64)),
                                    guard.clone(),
                                ])
                            })
                            .collect::<Vec<_>>(),
                    )),
                );
                continue;
            }
            let (fields, count): (&[usize], usize) = if name.ends_with(".Var") {
                (&[0], self.codec.variables.values.len())
            } else if name.ends_with(".Implicit") || name.ends_with(".Identity") {
                (&[0], self.codec.dimensions.values.len())
            } else if name.ends_with(".Zero") {
                (&[0, 1], self.codec.dimensions.values.len())
            } else if name.ends_with(".Basis") {
                (&[1], self.codec.dimensions.values.len())
            } else {
                continue;
            };
            for &field in fields {
                let ids = (0..count)
                    .map(|id| case.fields[field].eq(self.codec.schema.natural(id as u64)))
                    .collect::<Vec<_>>();
                checks.push(case.guard.implies(Bool::or(&ids)));
            }
        }
        Bool::and(&checks)
    }

    pub(crate) fn opening(
        &self,
        enabled: &Bool,
        group: &Group,
        body: &Datatype,
        term: &Datatype,
        result: &Datatype,
        constraints: &mut Vec<Bool>,
    ) {
        let body = self.wrap(body);
        let term = self.wrap(term);
        let result = self.wrap(result);
        let slots = &group.slots;
        let capacity = slots.len();
        let absent = self.empty();
        let nodes = slots
            .iter()
            .map(|s| self.inspect(s, constraints))
            .collect::<Vec<_>>();
        let states = (0..capacity)
            .map(|_| {
                (0..=capacity)
                    .map(|_| {
                        (
                            Bool::fresh_const("substitution_relevant"),
                            self.fresh("substituted_value"),
                        )
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let indices = (0..=capacity)
            .map(|d| self.codec.schema.natural(d as u64))
            .collect::<Vec<_>>();

        let leaf_result = |value: &Datatype, depth: usize| {
            let (bound, index) = self.bound(value);
            let mut replacement = value.clone();
            for k in depth..=capacity {
                let output = if k == depth {
                    term.clone()
                } else {
                    self.wrap(&self.codec.node("Bound", &[indices[k - 1].clone()]))
                };
                replacement = index.eq(&indices[k]).ite(&output, &replacement);
            }
            bound.ite(&replacement, value)
        };

        let route = |value: &Datatype,
                     output: &Datatype,
                     depth: usize,
                     guard: &Bool,
                     assertions: &mut Vec<Bool>| {
            let compound = self.compound(value);
            let mut matches = Vec::new();
            for (slot, states) in slots.iter().zip(&states) {
                let found = slot.eq(value);
                let (relevant, computed) = &states[depth];
                assertions.push(
                    Bool::and(&[guard.clone(), compound.clone(), found.clone()])
                        .implies(Bool::and(&[relevant.clone(), output.eq(computed)])),
                );
                matches.push(found);
            }
            assertions
                .push(Bool::and(&[guard.clone(), compound.clone()]).implies(Bool::or(&matches)));
            assertions.push(
                Bool::and(&[guard.clone(), compound.not()])
                    .implies(output.eq(leaf_result(value, depth))),
            );
        };
        route(&body, &result, 0, enabled, constraints);

        for i in 0..capacity {
            for (depth, (relevant, value)) in states[i].iter().enumerate() {
                constraints.push(
                    relevant.implies(Bool::and(&[enabled.clone(), slots[i].eq(&absent).not()])),
                );
                constraints.push(relevant.not().implies(value.eq(&absent)));
                let children =
                    std::array::from_fn::<_, ARITY, _>(|_| self.fresh("substituted_child"));
                for (position, (child, output)) in
                    nodes[i].children.iter().zip(&children).enumerate()
                {
                    let present = Bool::and(&[relevant.clone(), child.eq(&absent).not()]);
                    constraints.push(present.not().implies(output.eq(&absent)));
                    let bind = &nodes[i].enters_binder[position];
                    route(
                        child,
                        output,
                        depth,
                        &Bool::and(&[present.clone(), bind.not()]),
                        constraints,
                    );
                    let deeper = Bool::and(&[present, bind.clone()]);
                    if depth < capacity {
                        route(child, output, depth + 1, &deeper, constraints);
                    } else {
                        constraints.push(deeper.not());
                    }
                }
                for case in nodes[i].cases.iter().filter(|c| !c.children.is_empty()) {
                    let mut fields = case.fields.clone();
                    for (position, &(field, kind, _)) in case.children.iter().enumerate() {
                        fields[field] = self.unwrap_at(kind, &children[position]);
                    }
                    let fields = fields.iter().map(|f| f as &dyn Ast).collect::<Vec<_>>();
                    let rebuilt = self.kinds[case.kind].variants[case.constructor]
                        .constructor
                        .apply(&fields);
                    constraints.push(
                        Bool::and(&[relevant.clone(), case.guard.clone()])
                            .implies(value.eq(self.wrap_at(case.kind, &rebuilt))),
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Cmp, Monop};

    fn index(index: usize) -> Expr<()> {
        Expr::new(RawExpr::BoundNatural(DeBruijnIndex::new(index)))
    }

    fn quantifier(domain: TypeExpr<()>, body: Expr<()>) -> Expr<()> {
        Expr::new(RawExpr::Finop(
            Finop::Forall,
            vec![Expr::new(RawExpr::Type(domain)), body],
        ))
    }

    fn negation(body: Expr<()>) -> Expr<()> {
        Expr::new(RawExpr::Monop(Monop::Not, body))
    }

    fn and(values: Vec<Expr<()>>) -> Expr<()> {
        Expr::new(RawExpr::Finop(Finop::And, values))
    }

    #[test]
    fn formula_tree_edges_distinguish_equal_occurrences() {
        let mut codec = ExprDatatype::scoped("equal_occurrences", 0);
        let leaf = Expr::new(RawExpr::NatLiteral(1));
        let shared = negation(leaf);
        let value = codec
            .encode(&Expr::new(RawExpr::LogicChain(crate::LogicChain {
                start: shared.clone(),
                assertions: vec![(crate::Logic::Imp, shared)],
            })))
            .unwrap();
        let traversal =
            Traversal::new(&codec, "equal_occurrences.traversal").with_formula_trees(true);
        assert!(traversal.concrete_formula(&value, 2).is_none());
        let expected = traversal.concrete_formula(&value, 3).unwrap();
        let root = codec.constant("equal_occurrences.root");
        let mut assertions = Vec::new();
        let group = traversal.symbolic_formula(&root, &Bool::from_bool(true), 3, &mut assertions);
        let solver = Solver::new_for_logic("QF_DT").unwrap();
        solver.assert(root.eq(value));
        for assertion in assertions {
            solver.assert(assertion);
        }
        assert_eq!(solver.check(), z3::SatResult::Sat);
        let differences = group
            .edges
            .iter()
            .flatten()
            .flatten()
            .zip(expected.edges.iter().flatten().flatten())
            .map(|(edge, expected)| edge.eq(expected).not())
            .collect::<Vec<_>>();
        solver.assert(Bool::or(&differences));
        assert_eq!(solver.check(), z3::SatResult::Unsat);
    }

    #[test]
    fn tree_opening_aligns_a_body_below_a_domain_and_nested_binder() {
        let mut codec = ExprDatatype::scoped("tree_body_rank", 2);
        let one = Expr::new(RawExpr::NatLiteral(1));
        let two = Expr::new(RawExpr::NatLiteral(2));
        let domain = TypeExpr::Matrix(one.clone(), one.clone());
        let inner = quantifier(TypeExpr::Matrix(index(0), one), negation(index(0)));
        let source_value = codec
            .encode(&quantifier(domain, and(vec![negation(index(0)), inner])))
            .unwrap();
        let expected = codec
            .encode(&and(vec![
                negation(two.clone()),
                quantifier(
                    TypeExpr::Matrix(two.clone(), Expr::new(RawExpr::NatLiteral(1))),
                    negation(index(0)),
                ),
            ]))
            .unwrap();
        let term = codec.encode(&two).unwrap();
        let traversal = Traversal::new(&codec, "tree_body_rank.traversal").with_formula_trees(true);
        let result = codec.constant("tree_body_rank.result");
        let enabled = Bool::from_bool(true);
        let (_, _, body) = codec.binder(&source_value, Finop::Forall).unwrap();
        let body = body.simplify();
        assert!(codec.replay_matches(&body, &term, &expected).unwrap());
        let source = traversal.concrete_formula(&source_value, 9).unwrap();
        let mut assertions = Vec::new();
        let output = traversal.symbolic_formula(&result, &enabled, 8, &mut assertions);
        traversal.tree_opening(
            &enabled,
            &source,
            &body,
            &term,
            &result,
            &output,
            &mut assertions,
        );
        let solver = Solver::new_for_logic("QF_DT").unwrap();
        for assertion in assertions {
            solver.assert(assertion);
        }
        assert_eq!(
            solver.check_assumptions(&[result.eq(&expected)]),
            z3::SatResult::Sat
        );
        assert_eq!(
            solver.check_assumptions(&[result.eq(&expected).not()]),
            z3::SatResult::Unsat
        );
    }

    #[test]
    fn symbolic_opening_splits_shared_subtrees_by_depth() {
        let mut codec = ExprDatatype::scoped("split_opening", 2);
        let shared = negation(index(0));
        let inner = quantifier(TypeExpr::Bool, shared.clone());
        let replacement = quantifier(TypeExpr::Bool, index(0));
        let body = and(vec![shared, inner.clone()]);
        let expected = and(vec![negation(replacement.clone()), inner]);
        let incorrect = and(vec![
            negation(replacement.clone()),
            quantifier(TypeExpr::Bool, negation(replacement.clone())),
        ]);
        let source_value = codec.encode(&quantifier(TypeExpr::Bool, body)).unwrap();
        let correct = codec.encode(&expected).unwrap();
        let incorrect = codec.encode(&incorrect).unwrap();
        let replacement_value = codec.encode(&replacement).unwrap();

        let solver = Solver::new_for_logic("QF_DT").unwrap();
        let source = codec.constant("split_source");
        let result = codec.constant("split_result");
        let traversal = Traversal::new(&codec, "split_opening.traversal");
        let mut assertions = Vec::new();
        let (forall, _, body) = codec.binder(&source, Finop::Forall).unwrap();
        let group = traversal.symbolic(&source, &forall, 6, &mut assertions);
        let term = codec.constant("split_replacement");
        traversal.symbolic(&term, &forall, 1, &mut assertions);
        traversal.opening(&forall, &group, &body, &term, &result, &mut assertions);
        for assertion in assertions {
            solver.assert(assertion);
        }

        // Only now constrain the body. It was a selector on a symbolic source
        // when the substitution relation was built.
        solver.assert(forall);
        solver.assert(source.eq(source_value));
        solver.push();
        solver.assert(term.eq(codec.node("Bound", &[codec.schema.natural(0)])));
        assert_eq!(solver.check(), z3::SatResult::Unsat);
        solver.pop(1);
        solver.assert(term.eq(replacement_value));
        solver.push();
        solver.assert(result.eq(incorrect));
        assert_eq!(solver.check(), z3::SatResult::Unsat);
        solver.pop(1);
        solver.assert(result.eq(correct));
        assert_eq!(solver.check(), z3::SatResult::Sat);
    }

    #[test]
    fn opening_a_universal_binder_preserves_body_occurrence_count_across_depths() {
        let mut codec = ExprDatatype::scoped("opening_size", 2);
        codec.register_nonces(1);
        let equality = Expr::new(RawExpr::CmpChain(CmpChain {
            start: index(0),
            assertions: vec![(Cmp::Eq, index(0))],
        }));
        let shared = Expr::new(RawExpr::LogicChain(crate::LogicChain {
            start: equality.clone(),
            assertions: vec![(crate::Logic::Imp, equality)],
        }));
        let inner = quantifier(TypeExpr::Nat, shared.clone());
        let source = codec
            .encode(&quantifier(TypeExpr::Nat, and(vec![shared, inner.clone()])))
            .unwrap();
        let inner = codec.encode(&inner).unwrap();
        let one = codec.nonce(0);
        let opened_equality = codec.node(
            "Compare",
            &[
                codec.schema.comparison.encode(Cmp::Eq).unwrap(),
                one.clone(),
                one.clone(),
            ],
        );
        let opened_implication = codec
            .implication(&opened_equality, &opened_equality)
            .unwrap();
        let result = codec
            .finite(Finop::And, &[opened_implication, inner])
            .unwrap();
        let (_, _, body) = codec.binder(&source, Finop::Forall).unwrap();
        assert!(
            codec
                .replay_matches(&body.simplify(), &one, &result)
                .unwrap()
        );

        let traversal = Traversal::new(&codec, "opening_size.traversal").with_formula_trees(true);
        assert!(traversal.concrete_formula(&source, 10).is_none());
        assert!(traversal.concrete_formula(&source, 11).is_some());
        assert!(traversal.concrete_formula(&result, 9).is_none());
        assert!(traversal.concrete_formula(&result, 10).is_some());
    }

    #[test]
    fn symbolic_opening_substitutes_through_a_dependent_domain() {
        fn compare(left: Expr<()>, right: Expr<()>) -> Expr<()> {
            Expr::new(RawExpr::CmpChain(CmpChain {
                start: left,
                assertions: vec![(Cmp::Eq, right)],
            }))
        }
        fn literal(n: u64) -> Expr<()> {
            Expr::new(RawExpr::NatLiteral(n))
        }
        let mut codec = ExprDatatype::scoped("dependent_opening", 2);
        let ty = TypeExpr::Matrix(index(0), literal(1));
        let inner = quantifier(ty, compare(index(0), index(0)));
        let source_value = codec.encode(&quantifier(TypeExpr::Nat, inner)).unwrap();
        let replacement = codec.encode(&literal(2)).unwrap();
        let expected = codec
            .encode(&quantifier(
                TypeExpr::Matrix(literal(2), literal(1)),
                compare(index(0), index(0)),
            ))
            .unwrap();

        let solver = Solver::new_for_logic("QF_DT").unwrap();
        let source = codec.constant("dependent_source");
        let result = codec.constant("dependent_result");
        let traversal = Traversal::new(&codec, "dependent_opening.traversal");
        let mut assertions = Vec::new();
        let (forall, _, body) = codec.binder(&source, Finop::Forall).unwrap();
        let group = traversal.symbolic(&source, &forall, 4, &mut assertions);
        traversal.opening(
            &forall,
            &group,
            &body,
            &replacement,
            &result,
            &mut assertions,
        );
        for assertion in assertions {
            solver.assert(assertion);
        }
        solver.assert(forall);
        solver.assert(source.eq(source_value));
        solver.push();
        solver.assert(result.eq(&expected).not());
        assert_eq!(solver.check(), z3::SatResult::Unsat);
        solver.pop(1);
        solver.assert(result.eq(expected));
        assert_eq!(solver.check(), z3::SatResult::Sat);
    }

    #[test]
    fn nonce_occurrences_include_dependent_type_fields() {
        let mut codec = ExprDatatype::scoped("dependent_nonce", 0);
        codec.register_nonces(2);
        let matrix = app(
            &codec.schema.ty,
            "MatrixType",
            &[
                codec.nonce(0),
                codec.node("NatLiteral", &[codec.natural(1)]),
            ],
        );
        let root = Datatype::new_const("dependent_type", &codec.schema.ty.sort);
        let solver = Solver::new_for_logic("QF_DT").unwrap();
        let enabled = Bool::from_bool(true);
        let traversal = Traversal::new(&codec, "dependent_nonce.traversal")
            .with_nonces(vec![enabled.clone(), enabled.clone()]);
        let mut assertions = Vec::new();
        let group = traversal.symbolic(&root, &enabled, 1, &mut assertions);
        let occurs = traversal.occurrences(&root, &group, &enabled, &mut assertions);
        for assertion in assertions {
            solver.assert(assertion);
        }
        solver.assert(root.eq(&matrix));
        assert_eq!(
            solver.check_assumptions(&[occurs[0].not()]),
            z3::SatResult::Unsat
        );
        assert_eq!(
            solver.check_assumptions(&[occurs[1].clone()]),
            z3::SatResult::Unsat
        );
        assert_eq!(
            solver.check_assumptions(&[occurs[0].clone(), occurs[1].not()]),
            z3::SatResult::Sat
        );
        assert!(codec.occurs(&matrix, 0).unwrap());
        assert!(!codec.occurs(&matrix, 1).unwrap());
    }
}
