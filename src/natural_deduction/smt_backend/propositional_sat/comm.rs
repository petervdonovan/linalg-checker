//! Replay on scoped syntax using ordered keys for individual subtrees.
use super::*;
use smt_dt::sat_schema::Part;

pub(super) fn heads(s: &Syntax) -> [usize; 3] {
    ["Plus", "And", "Or"].map(|op| s.connective("Finite", Some(op)))
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Key {
    Leaf(usize, u8),
    Node(usize, Vec<Key>),
}

fn key(
    s: &Syntax,
    codec: &ExprDatatype,
    commutative: &[usize],
    value: &Datatype,
) -> Result<Key, SearchError> {
    match s.split(codec, value)? {
        Part::Leaf(tag, payload) => Ok(Key::Leaf(tag, payload)),
        Part::Compound(None, _) => Err(invalid("comm operand outside the scoped schema")),
        Part::Compound(Some(head), args) => {
            let mut children = args
                .iter()
                .map(|v| key(s, codec, commutative, v))
                .collect::<Result<Vec<_>, _>>()?;
            if commutative.contains(&head) {
                children.sort_unstable();
            }
            Ok(Key::Node(head, children))
        }
    }
}

pub(super) fn check(
    s: &Syntax,
    codec: &ExprDatatype,
    source: &Datatype,
    result: &Datatype,
) -> Result<(), SearchError> {
    let commutative = heads(s);
    if source == result
        || key(s, codec, &commutative, source)? != key(s, codec, &commutative, result)?
    {
        return Err(invalid(
            "comm requires a nontrivial permutation of commutative operands",
        ));
    }
    Ok(())
}
