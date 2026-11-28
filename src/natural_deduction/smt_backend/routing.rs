//! Boolean source choices for bounded, topologically ordered proof slots.
use super::*;
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum SourceIndex {
    Slot(usize),
    Leaf(usize),
    Judgment(usize),
}

type Picks = BTreeMap<SourceIndex, Bool>;
/// An ordered premise position `(parent_slot, premise_index)`, or the root.
pub(super) type Position = Option<(usize, usize)>;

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
}
