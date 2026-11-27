//! BFS slot assignment for non-leaf formula occurrences.
use super::*;

impl Traversal<'_> {
    pub(crate) fn is_leaf(&self, value: &Datatype) -> Bool {
        self.compound(&self.wrap(value)).not()
    }

    pub(super) fn concrete_tree(&self, root: &Datatype, capacity: usize) -> Option<Group> {
        let mut group = Group::routed(Vec::new());
        group.concrete = true;
        let root = self.wrap(root);
        let mut assertions = Vec::new();
        if self.inspect(&root, &mut assertions).compound.as_bool()? {
            if capacity == 0 {
                return None;
            }
            group.slots.push(root);
        }
        let mut index = 0;
        while index < group.slots.len() {
            let node = self.inspect(&group.slots[index], &mut assertions);
            let mut edges = std::array::from_fn(|_| vec![Bool::from_bool(false); capacity]);
            for (child, targets) in node.children.iter().zip(&mut edges) {
                if self.compound(child).as_bool()? {
                    let next = group.slots.len();
                    if next == capacity {
                        return None;
                    }
                    targets[next] = Bool::from_bool(true);
                    group.slots.push(child.clone());
                }
            }
            group.children.push(node.children);
            group.edges.push(edges);
            index += 1;
        }
        debug_assert!(assertions.is_empty());
        group.slots.resize(capacity, self.empty());
        group
            .children
            .resize_with(capacity, || std::array::from_fn(|_| self.empty()));
        group.edges.resize_with(capacity, || {
            std::array::from_fn(|_| vec![Bool::from_bool(false); capacity])
        });
        Some(group)
    }

    pub(crate) fn symbolic_formula(
        &self,
        root: &Datatype,
        enabled: &Bool,
        capacity: usize,
        assertions: &mut Vec<Bool>,
    ) -> Group {
        if !self.formula_trees {
            return self.symbolic(root, enabled, capacity, assertions);
        }
        let mut group = self.routed_formula(capacity);
        let absent = self.empty();
        let root = self.wrap(root);
        let active = group
            .slots
            .iter()
            .map(|slot| slot.ne(&absent))
            .collect::<Vec<_>>();
        let root_present = Bool::and(&[enabled.clone(), self.compound(&root)]);
        let mut discovered = vec![Bool::from_bool(false); capacity];
        if let Some(first) = group.slots.first() {
            assertions.push(active[0].eq(&root_present));
            assertions.push(active[0].implies(first.eq(&root)));
            discovered[0] = active[0].clone();
        } else {
            assertions.push(root_present.not());
        }

        let nodes = group
            .slots
            .iter()
            .map(|slot| self.inspect(slot, assertions))
            .collect::<Vec<_>>();
        for (i, node) in nodes.iter().enumerate() {
            assertions.push(active[i].eq(&discovered[i]));
            assertions.push(active[i].implies(&node.compound));
            assertions.push(active[i].implies(self.valid_list_payload(&group.slots[i], capacity)));
            for (child, edges) in node.children.iter().zip(&group.edges[i]) {
                let needs_slot = Bool::and(&[active[i].clone(), self.compound(child)]);
                assertions.push(needs_slot.eq(Bool::or(edges)));
                for (j, edge) in edges.iter().enumerate().skip(i + 1) {
                    // The discovered prefix has exactly one first unused slot.
                    assertions.push(edge.implies(Bool::and(&[
                        discovered[j - 1].clone(),
                        discovered[j].not(),
                        child.eq(&group.slots[j]),
                    ])));
                }
                for (prior, edge) in discovered.iter_mut().zip(edges).skip(i + 1) {
                    let next = Bool::fresh_const("formula_discovered");
                    assertions.push(next.eq(Bool::or(&[prior.clone(), edge.clone()])));
                    *prior = next;
                }
                assertions.push(active[i].implies(self.known_atoms(child)));
            }
        }
        let child_depths = self.child_depths(&group, &nodes, assertions);
        let indices = self.indices(capacity);
        assertions.push(enabled.implies(self.bound(&root).0.not()));
        assertions.push(enabled.implies(self.known_atoms(&root)));
        for (i, node) in nodes.iter().enumerate() {
            for (child, depth) in node.children.iter().zip(&child_depths[i]) {
                let (is_bound, index) = self.bound(child);
                let mut in_scope = Bool::from_bool(false);
                let mut choices = Vec::new();
                for (level, natural) in indices.iter().enumerate().rev() {
                    choices.push(Bool::and(&[index.eq(natural), in_scope.clone()]));
                    if level > 0 {
                        in_scope = Bool::or(&[in_scope, depth.eq(natural)]);
                    }
                }
                assertions
                    .push(Bool::and(&[active[i].clone(), is_bound]).implies(Bool::or(&choices)));
            }
        }
        group.children = nodes.into_iter().map(|node| node.children).collect();
        group
    }

    pub(crate) fn routed_formula(&self, capacity: usize) -> Group {
        let mut group = Group::routed(
            (0..capacity)
                .map(|_| {
                    self.fresh(if self.formula_trees {
                        "formula_slot"
                    } else {
                        "substitution_source"
                    })
                })
                .collect(),
        );
        if self.formula_trees {
            group.edges = (0..capacity)
                .map(|i| {
                    std::array::from_fn(|_| {
                        (0..capacity)
                            .map(|j| {
                                if j > i {
                                    Bool::fresh_const("formula_edge")
                                } else {
                                    Bool::from_bool(false)
                                }
                            })
                            .collect()
                    })
                })
                .collect();
        }
        group
    }

    pub(crate) fn route_formula(
        &self,
        guard: &Bool,
        selected: &Group,
        source: &Group,
        assertions: &mut Vec<Bool>,
    ) {
        for (value, source) in selected.slots.iter().zip(&source.slots) {
            assertions.push(guard.implies(value.eq(source)));
        }
        for (children, source) in selected.children.iter().zip(&source.children) {
            for (child, source) in children.iter().zip(source) {
                assertions.push(guard.implies(child.eq(source)));
            }
        }
        for (row, source) in selected.edges.iter().zip(&source.edges) {
            for (targets, source) in row.iter().zip(source) {
                for (edge, source) in targets.iter().zip(source) {
                    if edge != source {
                        assertions.push(guard.implies(edge.eq(source)));
                    }
                }
            }
        }
    }

    pub(crate) fn routed_result(&self, capacity: usize) -> Group {
        let mut group = Group::routed(
            (0..capacity)
                .map(|_| self.fresh("substitution_result"))
                .collect(),
        );
        group.children = (0..capacity)
            .map(|_| std::array::from_fn(|_| self.fresh("substitution_result_child")))
            .collect();
        group
    }

    pub(crate) fn disable_formula(
        &self,
        enabled: &Bool,
        group: &Group,
        assertions: &mut Vec<Bool>,
    ) {
        let disabled = enabled.not();
        let absent = self.empty();
        assertions.extend(
            group
                .slots
                .iter()
                .map(|slot| disabled.implies(slot.eq(&absent))),
        );
        for edge in group.edges.iter().flatten().flatten() {
            if edge.as_bool() != Some(false) {
                assertions.push(edge.implies(enabled));
            }
        }
        assertions.extend(
            group
                .children
                .iter()
                .flatten()
                .map(|child| disabled.implies(child.eq(&absent))),
        );
    }

    pub(super) fn tree_occurrences(
        &self,
        root: &Datatype,
        group: &Group,
        enabled: &Bool,
    ) -> Vec<Bool> {
        let root = self.wrap(root);
        self.nonce_guards
            .iter()
            .enumerate()
            .map(|(index, available)| {
                let nonce = self.wrap(&self.codec.nonce(index));
                let mut occurrences = vec![root.eq(&nonce)];
                for (slot, children) in group.slots.iter().zip(&group.children) {
                    occurrences.push(Bool::and(&[
                        slot.ne(self.empty()),
                        Bool::or(
                            &children
                                .iter()
                                .map(|child| child.eq(&nonce))
                                .collect::<Vec<_>>(),
                        ),
                    ]));
                }
                Bool::and(&[enabled.clone(), available.clone(), Bool::or(&occurrences)])
            })
            .collect()
    }

    fn indices(&self, capacity: usize) -> Vec<Datatype> {
        (0..=capacity)
            .map(|i| self.codec.natural(i as u64))
            .collect()
    }

    // One exact depth per occurrence. Share the successor lookup across the
    // outgoing edges so the depth routing needs one equation per edge.
    fn child_depths(
        &self,
        group: &Group,
        nodes: &[Node],
        assertions: &mut Vec<Bool>,
    ) -> Vec<[Datatype; ARITY]> {
        let indices = self.indices(nodes.len());
        let mut depth = (0..nodes.len())
            .map(|i| {
                if i == 0 || group.concrete {
                    indices[0].clone()
                } else {
                    Datatype::fresh_const("formula_depth", &indices[0].get_sort())
                }
            })
            .collect::<Vec<_>>();
        let mut result = Vec::new();
        for (i, node) in nodes.iter().enumerate() {
            if i > 0 && !group.concrete {
                assertions.push(
                    group.slots[i]
                        .eq(self.empty())
                        .implies(depth[i].eq(&indices[0])),
                );
            }
            let mut successor = indices[0].clone();
            for pair in indices.windows(2).rev() {
                successor = depth[i].eq(&pair[0]).ite(&pair[1], &successor);
            }
            let children = node.enters_binder.each_ref().map(|bind| {
                let child = bind.ite(&successor, &depth[i]);
                if group.concrete {
                    child.simplify()
                } else {
                    child
                }
            });
            for (targets, child_depth) in group.edges[i].iter().zip(&children) {
                for (j, edge) in targets.iter().enumerate().skip(i + 1) {
                    if group.concrete {
                        if edge.as_bool() == Some(true) {
                            depth[j] = child_depth.clone();
                        }
                    } else {
                        assertions.push(edge.implies(depth[j].eq(child_depth)));
                    }
                }
            }
            result.push(children);
        }
        result
    }
}

impl Traversal<'_> {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn tree_opening(
        &self,
        enabled: &Bool,
        source: &Group,
        body: &Datatype,
        term: &Datatype,
        result: &Datatype,
        output_group: &Group,
        assertions: &mut Vec<Bool>,
    ) {
        let capacity = source.slots.len();
        let absent = self.empty();
        let body = self.wrap(body);
        let term = self.wrap(term);
        let result = self.wrap(result);
        let leaf = self.compound(&term).not().simplify();
        let direct = Bool::and(&[enabled.clone(), leaf.clone()]).simplify();
        let rebuild = Bool::and(&[enabled.clone(), leaf.not()]).simplify();
        let compound_body = self.compound(&body);
        let indices = self.indices(capacity + 1);
        // The outer binder counts toward scope depth. Substitution starts
        // at depth zero inside the body.
        assertions.push(
            Bool::and(&[enabled.clone(), compound_body.not()]).implies(result.eq(self.open_leaf(
                &body,
                &indices[1],
                &term,
                &indices,
            ))),
        );
        if compound_body.as_bool() == Some(false) {
            return;
        }
        let nodes = source
            .slots
            .iter()
            .map(|slot| self.inspect(slot, assertions))
            .collect::<Vec<_>>();
        let depths = self.child_depths(source, &nodes, assertions);

        let mut in_body = vec![Bool::from_bool(false)];
        for i in 1..capacity {
            let mut incoming = Vec::new();
            for (j, member) in in_body.iter().enumerate().skip(1) {
                incoming.extend(
                    source.edges[j]
                        .iter()
                        .map(|edges| Bool::and(&[member.clone(), edges[i].clone()])),
                );
            }
            // Quantified nodes order their domain before the body.
            incoming.push(source.edges[0][1][i].clone());
            let member = Bool::or(&incoming);
            let member = if source.concrete {
                member.simplify()
            } else {
                let bit = Bool::fresh_const("in_quantifier_body");
                assertions.push(bit.eq(member));
                bit
            };
            in_body.push(member);
        }

        let mut ranks = vec![Bool::from_bool(false); capacity + 1];
        ranks[0] = Bool::from_bool(true);
        let transformed = (0..capacity)
            .map(|_| self.fresh("substituted_occurrence"))
            .collect::<Vec<_>>();
        for (i, node) in nodes.iter().enumerate().skip(1) {
            let member = &in_body[i];
            if member.as_bool() == Some(false) {
                continue;
            }
            let align = Bool::and(&[direct.clone(), member.clone()]);
            let change = Bool::and(&[rebuild.clone(), member.clone()]);
            let mut output = absent.clone();
            let mut output_children = std::array::from_fn(|_| absent.clone());
            for ((rank, value), children) in ranks
                .iter()
                .zip(&output_group.slots)
                .zip(&output_group.children)
                .rev()
            {
                output = rank.ite(value, &output);
                for (selected, child) in output_children.iter_mut().zip(children) {
                    *selected = rank.ite(child, selected);
                }
            }
            self.reconstruct_node(node, &output_children, &output, &align, assertions);

            let mut children = std::array::from_fn(|_| absent.clone());
            for (p, child) in node.children.iter().enumerate() {
                let edges = &source.edges[i][p];
                let compound = Bool::or(edges);
                let opened = self.open_leaf(child, &depths[i][p], &term, &indices);
                let output_child = &output_children[p];
                assertions.push(align.implies(compound.eq(self.compound(output_child))));
                assertions.push(
                    Bool::and(&[align.clone(), compound.not()]).implies(output_child.eq(&opened)),
                );

                let mut value = opened;
                for (j, edge) in edges.iter().enumerate().skip(i + 1).rev() {
                    value = edge.ite(&transformed[j], &value);
                }
                children[p] = value;
            }
            self.reconstruct_node(node, &children, &transformed[i], &change, assertions);
            assertions.push(change.not().implies(transformed[i].eq(&absent)));
            assertions.push(
                Bool::and(&[rebuild.clone(), source.edges[0][1][i].clone()])
                    .implies(result.eq(&transformed[i])),
            );

            // Filtering a BFS to a single subtree preserves its BFS order.
            // Maintain a one-hot count of the preceding body occurrences.
            for rank in (0..ranks.len()).rev() {
                let previous = rank.checked_sub(1).map_or_else(
                    || Bool::from_bool(false),
                    |previous| ranks[previous].clone(),
                );
                let next = member.ite(&previous, &ranks[rank]);
                ranks[rank] = if source.concrete {
                    next.simplify()
                } else {
                    let bit = Bool::fresh_const("quantifier_body_rank");
                    assertions.push(bit.eq(next));
                    bit
                };
            }
        }
        for (i, output) in output_group.slots.iter().enumerate() {
            let sizes = ranks.get(i + 1..).unwrap_or_default();
            assertions.push(direct.implies(output.ne(&absent).eq(Bool::or(sizes))));
        }
    }

    fn open_leaf(
        &self,
        value: &Datatype,
        depth: &Datatype,
        term: &Datatype,
        indices: &[Datatype],
    ) -> Datatype {
        let (bound, index) = self.bound(value);
        if bound.as_bool() == Some(false) {
            return value.clone();
        }
        let mut decrease = Bool::from_bool(false);
        let mut replacement = value.clone();
        for (k, pair) in indices.windows(2).enumerate() {
            decrease = Bool::or(&[decrease, depth.eq(&pair[0])]);
            let mut opened = value.clone();
            if k > 0 {
                let decremented = self.wrap(&self.codec.node("Bound", &[indices[k - 1].clone()]));
                opened = decrease.ite(&decremented, &opened);
            }
            opened = depth.eq(&pair[1]).ite(term, &opened);
            replacement = index.eq(&pair[0]).ite(&opened, &replacement);
        }
        bound.ite(&replacement, value)
    }

    fn reconstruct_node(
        &self,
        source: &Node,
        children: &[Datatype; ARITY],
        result: &Datatype,
        enabled: &Bool,
        assertions: &mut Vec<Bool>,
    ) {
        for case in source.cases.iter().filter(|case| !case.children.is_empty()) {
            let mut fields = case.fields.clone();
            for (position, &(field, kind, _)) in case.children.iter().enumerate() {
                fields[field] = self.unwrap_at(kind, &children[position]);
            }
            let fields = fields
                .iter()
                .map(|field| field as &dyn Ast)
                .collect::<Vec<_>>();
            let rebuilt = self.kinds[case.kind].variants[case.constructor]
                .constructor
                .apply(&fields);
            assertions.push(
                Bool::and(&[enabled.clone(), case.guard.clone()])
                    .implies(result.eq(self.wrap_at(case.kind, &rebuilt))),
            );
        }
    }
}
