//! Exact occurrence summaries and the proof-rule implications they entail.
use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in super::super) enum Bos {
    Off,
    Leaves,
    Extended,
}
impl Bos {
    pub const PRODUCTION: Self = Self::Leaves;
    #[cfg(test)]
    pub fn name(self) -> &'static str {
        match self {
            Self::Off => "off",
            Self::Leaves => "leaves",
            Self::Extended => "leaves-and-constructors",
        }
    }
}

enum Symbol {
    Leaf(usize),
    Numeral(u8),
    Head(Vec<usize>),
}

struct Vocabulary {
    symbols: Vec<Symbol>,
    and: Option<usize>,
    implies: Option<usize>,
}

impl Vocabulary {
    fn new(s: &Syntax, mode: Bos) -> Self {
        let mut symbols = Vec::new();
        for (i, (kind, _)) in s.leaves.iter().enumerate() {
            if *kind == Kind::List(0) {
                continue;
            }
            if i == s.literal {
                symbols.extend((0..4).map(Symbol::Numeral));
            } else {
                symbols.push(Symbol::Leaf(i));
            }
        }
        let mut and = None;
        let mut implies = None;
        if mode == Bos::Extended {
            let mut groups: BTreeMap<(&str, Option<usize>), Vec<usize>> = BTreeMap::new();
            for (i, h) in s.heads.iter().enumerate() {
                // These families have one schema head per distinct operator.
                // Other refinements (shape, dimension or list length) share a symbol.
                let operator = matches!(
                    h.name,
                    "Finite" | "Quantified" | "Unary" | "Binary" | "Compare" | "SequenceOp"
                )
                .then_some(i);
                groups.entry((h.name, operator)).or_default().push(i);
            }
            let and_tag = s.connective("Finite", Some("And"));
            let imp_tag = s.connective("Implies", None);
            for indices in groups.into_values() {
                if indices.contains(&and_tag) {
                    and = Some(symbols.len());
                }
                if indices.contains(&imp_tag) {
                    implies = Some(symbols.len());
                }
                symbols.push(Symbol::Head(indices));
            }
        }
        Self {
            symbols,
            and,
            implies,
        }
    }

    fn summarize(&self, t: &Tree, s: &Syntax, solver: &Solver) -> Summary {
        let available = t.present().simplify();
        let bits = self
            .symbols
            .iter()
            .map(|symbol| {
                let occurrences = match symbol {
                    Symbol::Leaf(i) => t.labels().map(|f| f[1 + i].clone()).collect(),
                    Symbol::Numeral(n) => t
                        .labels()
                        .map(|f| {
                            let payload = &f[1 + s.leaves.len()..];
                            let mut matches = vec![f[1 + s.literal].clone()];
                            matches.extend(payload.iter().enumerate().map(|(b, v)| {
                                if n & (1 << b) != 0 {
                                    v.clone()
                                } else {
                                    v.not()
                                }
                            }));
                            Bool::and(&matches)
                        })
                        .collect(),
                    Symbol::Head(indices) => t
                        .head_tags()
                        .flat_map(|row| indices.iter().map(move |&i| row[i].clone()))
                        .collect::<Vec<_>>(),
                };
                let definition = Bool::and(&[available.clone(), Bool::or(&occurrences)]).simplify();
                if definition.as_bool().is_some() {
                    return definition;
                }
                let bit = Bool::fresh_const("bos_present");
                solver.assert(bit.eq(definition));
                bit
            })
            .collect();
        Summary { available, bits }
    }
}

enum Relation {
    Subset,
    Equal,
}

struct Summary {
    available: Bool,
    bits: Vec<Bool>,
}
impl Summary {
    fn routed(sources: &[(&Bool, &Summary)], width: usize) -> Self {
        let available = Bool::or(
            &sources
                .iter()
                .map(|(pick, s)| Bool::and(&[*pick, &s.available]))
                .collect::<Vec<_>>(),
        );
        let bits = (0..width)
            .map(|index| {
                Bool::or(
                    &sources
                        .iter()
                        .map(|(pick, s)| Bool::and(&[*pick, &s.bits[index]]))
                        .collect::<Vec<_>>(),
                )
            })
            .collect();
        Self { available, bits }
    }

    fn compare(&self, to: &Self, rule: &Bool, relation: Relation, clauses: &mut Vec<Bool>) {
        let guard = Bool::and(&[rule, &self.available, &to.available]);
        clauses.extend(self.bits.iter().zip(&to.bits).map(|(a, b)| {
            guard.implies(match relation {
                Relation::Subset => a.implies(b),
                Relation::Equal => a.eq(b),
            })
        }));
    }

    fn union(&self, parts: &[&Self], head: Option<usize>, guard: &Bool, clauses: &mut Vec<Bool>) {
        let guard = Bool::and(&[guard, &self.available]);
        for (i, bit) in self.bits.iter().enumerate() {
            let rhs = if Some(i) == head {
                Bool::from_bool(true)
            } else {
                Bool::or(&parts.iter().map(|s| &s.bits[i]).collect::<Vec<_>>())
            };
            clauses.push(guard.implies(bit.eq(rhs)));
        }
    }
}

impl SatQuery<'_> {
    /// Definitions always hold; returning propagation clauses separately lets
    /// the entailment test ask for a counterexample under just the definitions.
    pub(super) fn bos_clauses(&self, mode: Bos) -> Vec<Bool> {
        let vocab = Vocabulary::new(&self.syntax, mode);
        let summarize = |tree: &Tree| vocab.summarize(tree, &self.syntax, &self.solver);
        let outputs = self
            .slots
            .iter()
            .map(|s| summarize(&s.output))
            .collect::<Vec<_>>();
        let leaves = self
            .inputs
            .iter()
            .map(|s| s.formula.as_ref().map(summarize))
            .collect::<Vec<_>>();
        let mut clauses = Vec::new();
        for (i, output) in outputs.iter().enumerate() {
            let mut inputs = Vec::new();
            let mut ready = Vec::new();
            for p in 0..premise_width(self.limits) {
                let picks = self.routing.picks(Some((i, p)));
                let sources = picks
                    .iter()
                    .filter_map(|(src, pick)| {
                        let s = match *src {
                            SourceIndex::Slot(j) => &outputs[j],
                            SourceIndex::Leaf(k) => leaves[k].as_ref()?,
                            SourceIndex::Judgment(_) => return None,
                        };
                        Some((pick, s))
                    })
                    .collect::<Vec<_>>();
                let input = Summary::routed(&sources, vocab.symbols.len());
                let present = Bool::or(&picks.values().collect::<Vec<_>>());
                ready.push(present.implies(&input.available));
                inputs.push(input);
            }
            let Some(first) = inputs.first() else {
                continue;
            };
            let rule = |r| self.rule(i, r);
            output.union(
                &inputs.iter().collect::<Vec<_>>(),
                vocab.and,
                &Bool::and(&[rule(AndIntroduction), &Bool::and(&ready)]),
                &mut clauses,
            );
            output.compare(first, rule(Comm), Relation::Equal, &mut clauses);
            output.compare(first, rule(Assoc), Relation::Equal, &mut clauses);
            output.compare(first, rule(AndElimination), Relation::Subset, &mut clauses);
            for r in [OrIntroduction, ImplicationIntroduction] {
                first.compare(output, rule(r), Relation::Subset, &mut clauses);
            }
            if let Some(minor) = inputs.get(1) {
                let guard = Bool::and(&[
                    rule(ImplicationElimination),
                    &minor.available,
                    &output.available,
                ]);
                first.union(&[minor, output], vocab.implies, &guard, &mut clauses);
            }
            for case in inputs.iter().skip(1) {
                case.compare(output, rule(OrElimination), Relation::Equal, &mut clauses);
            }
            if let Some(case) = inputs.get(2) {
                case.compare(
                    output,
                    rule(ExistentialElimination),
                    Relation::Equal,
                    &mut clauses,
                );
            }
        }
        clauses
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::tests::{and, atom, context, quantified_limits, typed_quantifier};
    use super::super::tree::implication;
    use super::*;

    #[test]
    fn exact_presence_in_symbolic_ground_and_disabled_groups() {
        let mut codec = ExprDatatype::scoped("bos_presence", 2);
        let p = codec.encode(&atom("p")).unwrap();
        let numeral = |n| Expr::<()>::new(RawExpr::NatLiteral(n));
        let list = Expr::new(RawExpr::Finop(
            Finop::SeqLiteral,
            vec![numeral(2), numeral(3)],
        ));
        let list = codec.encode(&list).unwrap();
        let ty = codec
            .encode_type(&TypeExpr::<()>::Matrix(numeral(1), numeral(1)))
            .unwrap();
        let repeated = codec
            .encode(&and(vec![and(vec![atom("p"); 2]), atom("p")]))
            .unwrap();
        let syntax = Syntax::new(&codec, 3, 0);
        for mode in [Bos::Leaves, Bos::Extended] {
            let vocab = Vocabulary::new(&syntax, mode);
            for (value, kind, cap, heads, nums, has_p) in [
                (codec.literal(0), Kind::Expr, 0, vec![], vec![0], false),
                (
                    list.clone(),
                    Kind::Expr,
                    3,
                    vec!["ExprCons", "SequenceLiteral"],
                    vec![2, 3],
                    false,
                ),
                (
                    ty.clone(),
                    Kind::Type,
                    1,
                    vec!["MatrixType"],
                    vec![1],
                    false,
                ),
                (
                    repeated.clone(),
                    Kind::Expr,
                    2,
                    vec!["Finite"],
                    vec![],
                    true,
                ),
            ] {
                let solver = z3::Tactic::new("sat").solver();
                let enabled = Bool::fresh_const("output_available");
                let (tree, _) = Tree::symbolic(&solver, &enabled, &syntax, cap, kind, true);
                let symbolic = vocab.summarize(&tree, &syntax, &solver);
                let concrete = Tree::ground(&value, &codec, &syntax, cap).unwrap().unwrap();
                let ground = vocab.summarize(&concrete, &syntax, &solver);
                let mut differences = Vec::new();
                for (i, symbol) in vocab.symbols.iter().enumerate() {
                    let expected = match symbol {
                        Symbol::Leaf(k) => has_p && syntax.leaves[*k].1 == p,
                        Symbol::Numeral(n) => nums.contains(n),
                        Symbol::Head(group) => {
                            heads.contains(&syntax.heads[group[0]].name)
                                && (syntax.heads[group[0]].name != "Finite" || Some(i) == vocab.and)
                        }
                    };
                    assert_eq!(ground.bits[i].as_bool(), Some(expected));
                    differences.push(symbolic.bits[i].eq(Bool::from_bool(expected)).not());
                }
                assert_eq!(
                    solver.check_assumptions(&[enabled.not(), Bool::or(&symbolic.bits)]),
                    SatResult::Unsat
                );
                solver.assert(tree.same(&concrete));
                assert_eq!(solver.check(), SatResult::Sat);
                assert_eq!(
                    solver.check_assumptions(&[Bool::or(&differences)]),
                    SatResult::Unsat
                );
            }
            assert_eq!(vocab.symbols.iter().filter(|s|matches!(s,Symbol::Head(group) if syntax.heads[group[0]].name=="ExprCons")).count(),usize::from(mode==Bos::Extended));
        }
    }

    #[test]
    fn exact_union_requires_all_and_only_the_expected_symbols() {
        let summary = |bits: &[bool]| Summary {
            available: Bool::from_bool(true),
            bits: bits.iter().copied().map(Bool::from_bool).collect(),
        };
        let operand = summary(&[true, false, false]);
        for (bits, expected) in [
            ([true, true, false], true),
            ([true, false, false], false),
            ([false, true, false], false),
            ([true, true, true], false),
        ] {
            let mut clauses = Vec::new();
            summary(&bits).union(&[&operand], Some(1), &Bool::from_bool(true), &mut clauses);
            assert_eq!(Bool::and(&clauses).simplify().as_bool(), Some(expected));
        }
    }

    #[test]
    fn baseline_entails_rule_propagation_in_both_vocabularies() {
        let p = atom("p");
        let q = atom("q");
        let pair = and(vec![p.clone(), q.clone()]);
        let either = |args| Expr::new(RawExpr::Finop(Finop::Or, args));
        for (rule, facts, goal, slots, capacity) in [
            (
                AndIntroduction,
                vec![pair.clone()],
                and(vec![pair.clone()]),
                1,
                2,
            ),
            (AndElimination, vec![pair.clone()], p.clone(), 1, 1),
            (
                OrIntroduction,
                vec![p.clone()],
                either(vec![p.clone(), q.clone()]),
                1,
                1,
            ),
            (
                ImplicationIntroduction,
                vec![],
                implication(p.clone(), p.clone()),
                1,
                1,
            ),
            (
                ImplicationElimination,
                vec![implication(p.clone(), q.clone()), p.clone()],
                q.clone(),
                1,
                1,
            ),
            (OrElimination, vec![either(vec![pair.clone()])], pair, 1, 2),
            (
                ExistentialElimination,
                vec![typed_quantifier(
                    Finop::Exists,
                    "x",
                    TypeExpr::Bool,
                    p.clone(),
                )],
                p,
                2,
                1,
            ),
        ] {
            let c = context(&facts);
            let mut limits = quantified_limits(slots, capacity);
            limits.max_premises = 3;
            let query = SatQuery::build_with_options(
                &c,
                &goal,
                &SurfaceInterpreter,
                limits,
                SolverOptions {
                    bos: Bos::Off,
                    ..SolverOptions::production()
                },
                None,
            )
            .unwrap();
            query.solver.assert(query.rule(0, rule));
            for mode in [Bos::Leaves, Bos::Extended] {
                let clauses = query.bos_clauses(mode);
                assert!(!clauses.is_empty());
                assert_eq!(query.solver.check(), SatResult::Sat, "{rule:?} fixture");
                assert_eq!(
                    query.solver.check_assumptions(&[Bool::and(&clauses).not()]),
                    SatResult::Unsat,
                    "{rule:?} BoS violation"
                );
            }
        }
    }
}
