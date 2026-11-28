//! Shortcuts across aligned intervals of the monotone slot and discovery prefixes.
use super::*;

fn aligned_predecessors(end: usize) -> impl Iterator<Item = usize> {
    let powers = if end == 0 { 0 } else { end.trailing_zeros() };
    (1..=powers).map(move |power| end - (1 << power))
}

pub(super) fn active_shortcuts(active: &[Bool], solver: &Solver) {
    for (end, later) in active.iter().enumerate() {
        for start in aligned_predecessors(end) {
            solver.assert(later.implies(&active[start]));
        }
    }
}

pub(super) fn record_discovery(history: &mut Vec<Vec<Bool>>, assigned: &[Bool], solver: &Solver) {
    for start in aligned_predecessors(history.len()) {
        for (earlier, later) in history[start].iter().zip(assigned) {
            solver.assert(earlier.implies(later));
        }
    }
    history.push(assigned.to_vec());
}

#[test]
fn aligned_shortcut_endpoints() {
    let pairs = |length| {
        (0..length)
            .flat_map(|end| aligned_predecessors(end).map(move |start| (start, end)))
            .collect::<Vec<_>>()
    };
    for length in 0..=2 {
        assert!(pairs(length).is_empty());
    }
    assert_eq!(
        pairs(11),
        [
            (0, 2),
            (2, 4),
            (0, 4),
            (4, 6),
            (6, 8),
            (4, 8),
            (0, 8),
            (8, 10)
        ]
    );
}
