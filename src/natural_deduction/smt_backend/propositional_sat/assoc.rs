//! Independent replay on concrete scoped syntax. Flattened runs may exceed
//! the arity of any individual finite operator in the SAT schema.
use super::*;
use smt_dt::sat_schema::Part;

pub(super) fn associative_heads(s: &Syntax) -> [usize; 4] {
    ["Plus", "Times", "And", "Or"].map(|op| s.connective("Finite", Some(op)))
}

#[derive(PartialEq, Eq)]
enum Canonical {
    Leaf(usize, u8),
    Node(usize, Vec<Self>),
}

fn canonical(
    s: &Syntax,
    codec: &ExprDatatype,
    associative: &[usize],
    value: &Datatype,
) -> Result<Canonical, SearchError> {
    match s.split(codec, value)? {
        Part::Leaf(tag, payload) => Ok(Canonical::Leaf(tag, payload)),
        Part::Compound(None, _) => Err(invalid("assoc operand outside the scoped schema")),
        Part::Compound(Some(head), args) => {
            let flatten = associative.contains(&head) && args.len() >= 2;
            let mut children = Vec::new();
            for arg in args {
                match canonical(s, codec, associative, &arg)? {
                    Canonical::Node(h, fields) if flatten && head == h && fields.len() >= 2 => {
                        children.extend(fields);
                    }
                    child => children.push(child),
                }
            }
            Ok(Canonical::Node(head, children))
        }
    }
}

pub(super) fn check(
    s: &Syntax,
    codec: &ExprDatatype,
    source: &Datatype,
    result: &Datatype,
) -> Result<(), SearchError> {
    let associative = associative_heads(s);
    if source == result
        || canonical(s, codec, &associative, source)? != canonical(s, codec, &associative, result)?
    {
        return Err(invalid(
            "assoc requires a nontrivial regrouping of ordered operands",
        ));
    }
    Ok(())
}
