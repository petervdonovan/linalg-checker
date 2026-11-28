//! Source selection for the experimental topological proof-slot layouts.
use super::*;

#[derive(Clone, Copy)]
pub(super) enum ProofLayout {
    Bfs,
    #[cfg_attr(not(test), allow(dead_code))]
    Topological {
        distinct: bool,
    },
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum SourceIndex {
    Slot(usize),
    Leaf(usize),
    Judgment(usize),
}

#[derive(Clone, Copy)]
pub(super) struct SourceRef<'a> {
    pub(super) index: SourceIndex,
    pub(super) value: &'a Datatype,
}

type Picks = BTreeMap<SourceIndex, Bool>;
/// An ordered premise position `(parent_slot, premise_index)`, or the root.
pub(super) type Position = Option<(usize, usize)>;

#[derive(Clone, Copy)]
pub(super) struct Route<'a> {
    value: &'a Datatype,
    picks: Option<&'a Picks>,
}

impl Route<'_> {
    /// BFS identifies sources by value under its proof-value distinctness constraint.
    pub(super) fn matches(self, source: SourceRef<'_>) -> Bool {
        match self.picks {
            Some(picks) => picks
                .get(&source.index)
                .cloned()
                .unwrap_or_else(|| Bool::from_bool(false)),
            None => self.value.eq(source.value),
        }
    }

    pub(super) fn can_select(self, source: SourceIndex) -> bool {
        self.picks.is_none_or(|picks| picks.contains_key(&source))
    }
}

pub(super) fn route<'a>(
    routing: Option<&'a Routing>,
    position: Position,
    value: &'a Datatype,
) -> Route<'a> {
    Route {
        value,
        picks: routing.map(|routing| routing.picks(position)),
    }
}

pub(super) struct Routing {
    root: Picks,
    premises: Vec<Vec<Picks>>,
}

impl Routing {
    pub(super) fn new(slots: usize, width: usize, leaves: usize, judgments: usize) -> Self {
        let picks = |sources: Vec<SourceIndex>| {
            sources
                .into_iter()
                .map(|index| (index, Bool::fresh_const("proof_source")))
                .collect()
        };
        let root = picks(
            (0..slots.min(1))
                .map(SourceIndex::Slot)
                .chain((0..leaves).map(SourceIndex::Leaf))
                .collect(),
        );
        let premises = (0..slots)
            .map(|i| {
                (0..width)
                    .map(|_| {
                        picks(
                            (i + 1..slots)
                                .map(SourceIndex::Slot)
                                .chain((0..leaves).map(SourceIndex::Leaf))
                                .chain((0..judgments).map(SourceIndex::Judgment))
                                .collect(),
                        )
                    })
                    .collect()
            })
            .collect();
        Self { root, premises }
    }

    pub(super) fn picks(&self, position: Position) -> &Picks {
        match position {
            Some((parent, position)) => &self.premises[parent][position],
            None => &self.root,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn constraints<'a>(
        &self,
        proofs: &ProofDatatype,
        root: &Datatype,
        slots: &[Datatype],
        allowed: &[SourceIndex],
        value: impl Fn(SourceIndex) -> &'a Datatype,
        distinct: bool,
    ) -> Result<Bool, smt_dt::Error> {
        let eligible = allowed.iter().copied().collect::<BTreeSet<_>>();
        let active = slots
            .iter()
            .map(|slot| proofs.is_unused(slot).map(|unused| unused.not()))
            .collect::<Result<Vec<_>, _>>()?;
        let mut constraints = Vec::new();
        let mut incoming = vec![Vec::new(); slots.len()];
        let lasts = {
            let mut select = |picks: &Picks, present: &Bool, child: &Datatype, is_root: bool| {
                let mut choices = Vec::new();
                for (&source, pick) in picks {
                    if let SourceIndex::Slot(j) = source {
                        constraints.push(if is_root {
                            pick.eq(&active[j])
                        } else {
                            incoming[j].push(pick.clone());
                            pick.implies(&active[j])
                        });
                    } else if !eligible.contains(&source) {
                        constraints.push(pick.not());
                        continue;
                    }
                    constraints.push(pick.implies(child.eq(value(source))));
                    choices.push(pick.clone());
                }
                constraints.push(present.eq(Bool::or(&choices)));
                constraints.push(at_most(&choices, 1));
            };
            select(&self.root, &Bool::from_bool(true), root, true);
            let mut lasts = Vec::new();
            for (slot, row) in slots.iter().zip(&self.premises) {
                let positions = proofs.premise_positions(slot, row.len())?;
                for (position, picks) in positions.iter().zip(row) {
                    select(picks, &position.present, &position.child, false);
                }
                lasts.push(Bool::or(
                    &positions.into_iter().map(|p| p.last).collect::<Vec<_>>(),
                ));
            }
            lasts
        };
        for (i, slot) in slots.iter().enumerate() {
            constraints.push(active[i].implies(proofs.needs_slot(slot)?));
            if i == 0 {
                constraints.push(active[i].implies(proofs.is_inference(slot)?));
            } else {
                constraints.push(active[i].implies(&active[i - 1]));
                constraints.push(active[i].implies(Bool::or(&incoming[i])));
            }
            if distinct {
                for j in 0..i {
                    constraints.push(
                        Bool::and(&[active[i].clone(), active[j].clone()])
                            .implies(slot.eq(&slots[j]).not()),
                    );
                }
            }
            let reflexivity = proofs.applies_rule(slot, ProofRule::EqualityReflexivity)?;
            constraints.push(reflexivity.implies(proofs.empty_premises(slot)));
            let has_children = Bool::and(&[proofs.is_inference(slot)?, reflexivity.not()]);
            constraints.push(has_children.implies(&lasts[i]));
        }
        Ok(Bool::and(&constraints))
    }

    pub(super) fn selected(
        &self,
        model: &z3::Model,
        position: Position,
    ) -> Result<SourceIndex, SearchError> {
        let mut selected = None;
        for (&source, pick) in self.picks(position) {
            match model.eval(pick, true).and_then(|value| value.as_bool()) {
                Some(false) => (),
                Some(true) if selected.is_none() => selected = Some(source),
                _ => {
                    return Err(SearchError::InvalidModel(
                        "invalid proof source choices".into(),
                    ));
                }
            }
        }
        selected.ok_or_else(|| SearchError::InvalidModel("missing proof source choice".into()))
    }

    #[cfg(test)]
    pub(super) fn pick(&self, position: Position, source: SourceIndex) -> &Bool {
        &self.picks(position)[&source]
    }
}
