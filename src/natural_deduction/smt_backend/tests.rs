use super::*;
use crate::{Cmp, CmpChain, Monop};

pub(super) fn atom(name: &str) -> Expr<()> {
    Expr::new(RawExpr::Variable(Variable::new(name)))
}
fn or(xs: Vec<Expr<()>>) -> Expr<()> {
    Expr::new(RawExpr::Finop(Finop::Or, xs))
}
pub(super) fn and(xs: Vec<Expr<()>>) -> Expr<()> {
    Expr::new(RawExpr::Finop(Finop::And, xs))
}
pub(super) fn context(facts: &[Expr<()>]) -> ProofContext {
    context_with_naturals(facts, &[])
}

fn context_with_naturals(facts: &[Expr<()>], naturals: &[&str]) -> ProofContext {
    let mut c = ProofContext::default();
    for &name in naturals {
        c.declare_parameter(Variable::new(name), TypeExpr::Nat);
    }
    for name in ["p", "q", "r", "s"] {
        c.declare_parameter(Variable::new(name), TypeExpr::Bool);
    }
    for fact in facts {
        let checked = c.check(fact).unwrap();
        c.assume(checked, vec![]).unwrap();
    }
    c
}
fn limits(n: usize, capacity: usize) -> SearchLimits {
    SearchLimits {
        max_rule_slots: n,
        max_premises: capacity,
        max_finop_arity: 3,
        expressions: ExpressionLimits {
            formula: 2,
            term: 0,
            ty: 0,
        },
        max_root_dependencies: None,
        timeout_ms: None,
    }
}
// Fixture budgets use the maximum normalized occurrence count among the inputs.
fn input_limits(c: &ProofContext, goal: &Expr<()>, n: usize, capacity: usize) -> SearchLimits {
    let mut options = limits(n, capacity);
    let mut codec = ExprDatatype::scoped("fixture_size", options.max_finop_arity);
    let checked = c.check(goal);
    let size = checked
        .iter()
        .chain(c.facts().iter().map(|f| f.formula()))
        .filter_map(|f| {
            let v = codec.encode_checked(f.analyzed()).ok()?;
            Some(codec.occurrence_count(&v))
        })
        .max()
        .unwrap_or(0);
    options.expressions.formula = size;
    options
}
fn search(
    c: &ProofContext,
    goal: &Expr<()>,
    n: usize,
    capacity: usize,
) -> Result<(CheckedFormula, Derivation), SearchError> {
    find_proof(
        c,
        goal,
        &SurfaceInterpreter,
        input_limits(c, goal, n, capacity),
        &Timings::default(),
    )
}
#[test]
fn rule_selection_controls_implication_elimination() {
    let p = atom("p");
    let q = atom("q");
    let c = context(&[implication(p.clone(), q.clone()), p]);
    let search = |goal: &Expr<()>, rules| {
        find_proof_with_rules(
            &c,
            goal,
            &SurfaceInterpreter,
            limits(1, 2).into(),
            rules,
            &Timings::default(),
        )
    };
    let mut rules = ProofRuleSet::none();
    for disabled in [rules, ProofRuleSet::rewriting()] {
        assert!(matches!(
            search(&q, disabled),
            Err(SearchError::NoProofWithinBounds(_))
        ));
    }
    search(&atom("p"), rules).unwrap();
    rules.insert(ProofRule::ImplicationElimination);
    for enabled in [rules, ProofRuleSet::default()] {
        let (_, proof) = search(&q, enabled).unwrap();
        assert_eq!(replay(&c, &proof.proof, &q), proof.assumptions);
    }
    rules.remove(ProofRule::ImplicationElimination);
    assert_eq!(rules, ProofRuleSet::none());
}

fn replay_input(c: &ProofContext, input: &ProofInput) -> (Expr<()>, BTreeSet<AssumptionId>) {
    match input {
        ProofInput::Context(p) => {
            let fact = c
                .facts()
                .iter()
                .find(|f| f.id() == p.fact)
                .expect("visible source");
            let d = fact
                .derivations()
                .find(|d| d.id == p.derivation)
                .expect("visible derivation");
            assert_eq!(p.expression, *fact.formula().written());
            assert_eq!(p.conjunct, 0);
            assert_eq!(p.alternative, None);
            (fact.formula().meaning(), d.assumptions.clone())
        }
        ProofInput::Local { conclusion, proof } => {
            (conclusion.clone(), replay(c, proof, conclusion))
        }
    }
}
pub(super) fn replay(
    c: &ProofContext,
    proof: &NaturalDeductionProof,
    conclusion: &Expr<()>,
) -> BTreeSet<AssumptionId> {
    match proof {
        NaturalDeductionProof::Comm { premise } => {
            let (source, deps) = replay_input(c, premise);
            propositional_sat::check_comm(c, &source, conclusion);
            deps
        }
        NaturalDeductionProof::Assoc { premise } => {
            let (source, deps) = replay_input(c, premise);
            propositional_sat::check_assoc(c, &source, conclusion);
            deps
        }
        NaturalDeductionProof::Subst {
            equality,
            source,
            paths,
        } => {
            let (eq, mut deps) = replay_input(c, equality);
            let (from, other) = replay_input(c, source);
            propositional_sat::subst::check_evidence(c, &eq, &from, conclusion, paths).unwrap();
            deps.extend(other);
            deps
        }
        NaturalDeductionProof::EqualitySymmetry { premise } => {
            let (source, deps) = replay_input(c, premise);
            let RawExpr::CmpChain(chain) = &source.raw else {
                panic!("expected equality")
            };
            let [(Cmp::Eq, rhs)] = chain.assertions.as_slice() else {
                panic!("expected binary equality")
            };
            assert_eq!(
                *conclusion,
                Expr::new(RawExpr::CmpChain(CmpChain {
                    start: rhs.clone(),
                    assertions: vec![(Cmp::Eq, chain.start.clone())],
                }))
            );
            deps
        }
        NaturalDeductionProof::EqualityReflexivity => {
            let RawExpr::CmpChain(chain) = &conclusion.raw else {
                panic!("expected equality")
            };
            assert_eq!(chain.assertions, vec![(Cmp::Eq, chain.start.clone())]);
            BTreeSet::new()
        }
        NaturalDeductionProof::Assumption { assumption } => BTreeSet::from([*assumption]),
        NaturalDeductionProof::Reuse { premise, .. } => {
            let (p, set) = replay_input(c, premise);
            assert_eq!(p, *conclusion);
            set
        }
        NaturalDeductionProof::ConjunctionIntroduction { premises } => {
            assert!(!premises.is_empty());
            let mut formulas = Vec::new();
            let mut all = BTreeSet::new();
            for p in premises {
                let (formula, set) = replay_input(c, p);
                formulas.push(formula);
                all.extend(set);
            }
            assert_eq!(and(formulas), *conclusion);
            all
        }
        NaturalDeductionProof::ConjunctionElimination { premise, operand } => {
            let (formula, set) = replay_input(c, premise);
            let RawExpr::Finop(Finop::And, values) = &formula.raw else {
                panic!()
            };
            assert_eq!(values[*operand], *conclusion);
            set
        }
        NaturalDeductionProof::DisjunctionIntroduction { premise, operand } => {
            let (formula, set) = replay_input(c, premise);
            let RawExpr::Finop(Finop::Or, values) = &conclusion.raw else {
                panic!()
            };
            assert_eq!(values[*operand], formula);
            set
        }
        NaturalDeductionProof::DisjunctionElimination { disjunction, cases } => {
            let (formula, mut all) = replay_input(c, disjunction);
            let RawExpr::Finop(Finop::Or, operands) = &formula.raw else {
                panic!()
            };
            assert!(!operands.is_empty());
            assert_eq!(operands.len(), cases.len());
            for (case, operand) in cases.iter().zip(operands.iter().cloned()) {
                let (formula, mut set) = replay_input(c, &case.premise);
                assert_eq!(formula, *conclusion);
                assert_eq!(case.discharged.len(), case.discharged_formulas.len());
                for id in &case.discharged {
                    assert_eq!(case.discharged_formulas[id], operand);
                    assert!(set.remove(id));
                }
                all.extend(set);
            }
            all
        }
        NaturalDeductionProof::ImplicationElimination {
            implication,
            antecedent,
        } => {
            let (formula, mut deps) = replay_input(c, implication);
            let (argument, argument_deps) = replay_input(c, antecedent);
            let RawExpr::LogicChain(chain) = &formula.raw else {
                panic!()
            };
            assert_eq!(chain.start, argument);
            assert_eq!(chain.assertions, vec![(Logic::Imp, conclusion.clone())]);
            deps.extend(argument_deps);
            deps
        }
        NaturalDeductionProof::ImplicationIntroduction {
            premise,
            discharged,
            discharged_formulas,
        } => {
            let RawExpr::LogicChain(chain) = &conclusion.raw else {
                panic!()
            };
            let [(Logic::Imp, body)] = chain.assertions.as_slice() else {
                panic!()
            };
            let (formula, mut set) = replay_input(c, premise);
            assert_eq!(formula, *body);
            for a in discharged {
                assert_eq!(discharged_formulas[a], chain.start);
                assert!(set.remove(a));
            }
            set
        }
        other => panic!("unexpected rule: {other:?}"),
    }
}

#[test]
fn search_returns_local_existing_evidence_and_does_not_commit_it() {
    let mut c = context(&[atom("p")]);
    // External facts include facts a validator admitted as likely: verification
    // qualifications intentionally are not stored or propagated in ProofContext.
    let checked = c.check(&atom("q")).unwrap();
    c.record_external(checked, vec![]).unwrap();
    let before = c.store_counts();
    let goal = and(vec![atom("p"), atom("q")]);
    let (checked, d) = search(&c, &goal, 1, 3).unwrap();
    assert!(matches!(
        d.proof,
        NaturalDeductionProof::ConjunctionIntroduction { .. }
    ));
    replay(&c, &d.proof, &goal);
    assert_eq!(d.assumptions, c.assumptions().keys().copied().collect());
    assert_eq!(c.store_counts(), before);
    assert_eq!(c.facts().len(), 2);
    c.record(checked, vec![], vec![d]).unwrap();
    assert_eq!(c.facts().len(), 3);
    let (_, reuse) = search(&c, &goal, 0, 0).unwrap();
    assert!(matches!(
        reuse.proof,
        NaturalDeductionProof::Reuse {
            kind: ReuseKind::Literal,
            ..
        }
    ));
    assert!(!reuse.proof.details(&goal).contains("Proof tree:"));
}

#[test]
fn source_selection_preserves_whole_fact_identity_and_bindings() {
    let c = context(&[atom("p"), atom("p")]);
    let (_, d) = search(&c, &atom("p"), 0, 3).unwrap();
    let selected = c.derivation(d.proof.leaves()[0].derivation).unwrap();
    assert_eq!(d.assumptions, selected.assumptions);
    let mut c = context(&[]);
    let written = atom("q");
    let checked = CheckedFormula::from_interpreted(&c, &written, atom("p")).unwrap();
    c.assume(checked, vec![]).unwrap();
    let (_, d) = search(&c, &atom("p"), 0, 3).unwrap();
    assert!(matches!(
        d.proof,
        NaturalDeductionProof::Reuse {
            kind: ReuseKind::Resolved,
            ..
        }
    ));
    assert_eq!(d.proof.supporting_facts(), vec![written]);
    let checked = c.check(&atom("q")).unwrap();
    let view = c.check(&atom("r")).unwrap();
    c.assume(checked, vec![view]).unwrap();
    assert!(matches!(
        search(&c, &atom("r"), 2, 3),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    let mut child = c.clone();
    child.enter_scope();
    let new = child.check(&atom("s")).unwrap();
    child.assume(new, vec![]).unwrap();
    assert!(search(&child, &atom("s"), 0, 3).is_ok());
    assert!(matches!(
        search(&c, &atom("s"), 0, 3),
        Err(SearchError::NoProofWithinBounds(_))
    ));
}

#[test]
fn sharing_counts_each_reachable_inference_once() {
    let c = context(&[atom("p"), atom("q"), atom("r"), atom("s")]);
    let shared = and(vec![atom("p"), atom("q")]);
    let twice = and(vec![shared.clone(), shared.clone()]);
    assert!(matches!(
        search(&c, &twice, 1, 3),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    let (_, d) = search(&c, &twice, 2, 3).unwrap();
    replay(&c, &d.proof, &twice);
    let goal = and(vec![
        and(vec![shared.clone(), atom("r")]),
        and(vec![shared, atom("s")]),
    ]);
    // Both branches can select the same later proof slot.
    assert!(matches!(
        search(&c, &goal, 3, 3),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    let (_, d) = search(&c, &goal, 4, 3).unwrap();
    replay(&c, &d.proof, &goal);
}

#[test]
fn bounds_preserve_nary_structure_and_allow_explicit_elimination() {
    let c = context(&[atom("p"), atom("q"), atom("r")]);
    let flat = and(vec![atom("p"), atom("q"), atom("r")]);
    assert!(matches!(
        search(&c, &flat, 3, 2),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    replay(&c, &search(&c, &flat, 1, 3).unwrap().1.proof, &flat);
    let nested = and(vec![atom("p"), and(vec![atom("q"), atom("r")])]);
    assert!(matches!(
        search(&c, &nested, 1, 3),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    replay(&c, &search(&c, &nested, 2, 3).unwrap().1.proof, &nested);
    assert!(matches!(
        search(&c, &and(vec![atom("p"), atom("s")]), 3, 3),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    let c = context(&[and(vec![atom("p"), atom("q")])]);
    // With spare slots the solver can wrap elimination in another valid inference.
    let p = atom("p");
    let derivation = search(&c, &p, 3, 3).unwrap().1;
    assert_eq!(replay(&c, &derivation.proof, &p), derivation.assumptions);
    assert!(matches!(
        search(&c, &p, 1, 3).unwrap().1.proof,
        NaturalDeductionProof::ConjunctionElimination { .. }
    ));
    // A whole contextual formula needs no construction capacity.
    assert!(search(&c, &and(vec![atom("p"), atom("q")]), 0, 0).is_ok());
}

#[test]
fn options_analysis_encoding_and_solver_failures_are_distinct() {
    let c = context(&[]);
    let timings = Timings::new("Invalid options", 0);
    assert!(matches!(
        find_proof(
            &c,
            &atom("p"),
            &SurfaceInterpreter,
            SearchLimits {
                timeout_ms: Some(0),
                ..limits(1, 3)
            },
            &timings,
        ),
        Err(SearchError::InvalidOptions(_))
    ));
    let measured = timings.times();
    assert!(measured.contains_key("total_ms"));
    assert!(measured.contains_key("query_ms"));
    assert!(!measured.contains_key("z3_sat_ms"));
    assert!(!measured.contains_key("decode_ms"));
    assert!(matches!(
        search(&c, &atom("undefined"), 1, 3),
        Err(SearchError::InvalidConclusion(_))
    ));
    let large_literal = Expr::new(RawExpr::NatLiteral(4));
    let equality = Expr::new(RawExpr::CmpChain(CmpChain {
        start: large_literal.clone(),
        assertions: vec![(Cmp::Eq, large_literal)],
    }));
    assert!(matches!(
        search(&c, &equality, 1, 3),
        Err(SearchError::Encoding(smt_dt::Error::Unsupported(_)))
    ));
    let l = limits(1, 3);
    assert!(
        matches!(check_status(SatResult::Unsat,None,l),Err(SearchError::NoProofWithinBounds(found)) if found==l)
    );
    assert!(
        matches!(check_status(SatResult::Unknown,Some("timeout".into()),l),Err(SearchError::Timeout { reason }) if reason=="timeout")
    );
    assert!(
        matches!(check_status(SatResult::Unknown,Some("resource limit".into()),l),Err(SearchError::Unknown { reason }) if reason=="resource limit")
    );
    assert!(matches!(
        check_status(SatResult::Unknown, None, l),
        Err(SearchError::Unknown { .. })
    ));
    assert!(check_status(SatResult::Sat, None, l).is_ok());
}

#[test]
fn norm_assumption_allows_reusing_an_unrelated_premise() {
    let mut c = context(&[atom("p")]);
    c.declare_parameter(
        Variable::new("v"),
        TypeExpr::Matrix(
            Expr::new(RawExpr::NatLiteral(2)),
            Expr::new(RawExpr::NatLiteral(1)),
        ),
    );
    let norm = Expr::new(RawExpr::Monop(Monop::Norm2, atom("v")));
    let formula = Expr::new(RawExpr::CmpChain(CmpChain {
        start: norm.clone(),
        assertions: vec![(Cmp::Eq, norm)],
    }));
    let checked = c.check(&formula).unwrap();
    c.assume(checked, vec![]).unwrap();
    let before = c.store_counts();
    let p = atom("p");
    let (_, derivation) = search(&c, &p, 0, 3).unwrap();
    assert!(matches!(
        derivation.proof,
        NaturalDeductionProof::Reuse {
            kind: ReuseKind::Literal,
            ..
        }
    ));
    assert_eq!(replay(&c, &derivation.proof, &p), derivation.assumptions);
    let (_, derivation) = search(&c, &formula, 0, 3).unwrap();
    assert_eq!(
        replay(&c, &derivation.proof, &formula),
        derivation.assumptions
    );
    assert_eq!(c.store_counts(), before);
}

#[test]
fn contextual_equalities_replay_in_both_orientations() {
    let parse = |tex| crate::from_tex::expr(&ratex_parser::parse(tex).unwrap()).unwrap();
    let mut c = context_with_naturals(&[], &["x", "y"]);
    let equality = c.assume(c.check(&parse("x=y")).unwrap(), vec![]).unwrap();
    let reverse = parse("y=x");
    let (_, derivation) = search(&c, &reverse, 0, 0).unwrap();
    assert!(matches!(
        derivation.proof,
        NaturalDeductionProof::EqualitySymmetry { .. }
    ));
    assert_eq!(
        replay(&c, &derivation.proof, &reverse),
        BTreeSet::from([equality])
    );
    assert_eq!(derivation.assumptions, BTreeSet::from([equality]));

    let inequality = c.assume(c.check(&parse("y<1")).unwrap(), vec![]).unwrap();
    let goal = parse("x<1");
    let (_, derivation) = find_proof_with_rules(
        &c,
        &goal,
        &SurfaceInterpreter,
        input_limits(&c, &goal, 1, 2).into(),
        ProofRuleSet::rewriting(),
        &Timings::default(),
    )
    .unwrap();
    assert!(matches!(derivation.proof, NaturalDeductionProof::Subst {
        equality: ProofInput::Local { ref proof, .. }, ..
    } if matches!(**proof, NaturalDeductionProof::EqualitySymmetry { .. })));
    assert_eq!(
        replay(&c, &derivation.proof, &goal),
        BTreeSet::from([equality, inequality])
    );
    assert_eq!(
        derivation.assumptions,
        BTreeSet::from([equality, inequality])
    );
}

#[test]
fn substitutes_equal_vectors_under_norm_in_fixed_and_adaptive_search() {
    let mut c = context(&[]);
    for name in ["u", "v"] {
        c.declare_parameter(
            Variable::new(name),
            TypeExpr::Matrix(
                Expr::new(RawExpr::NatLiteral(2)),
                Expr::new(RawExpr::NatLiteral(1)),
            ),
        );
    }
    let equal = |start, end| {
        Expr::new(RawExpr::CmpChain(CmpChain {
            start,
            assertions: vec![(Cmp::Eq, end)],
        }))
    };
    let norm = |name| Expr::new(RawExpr::Monop(Monop::Norm2, atom(name)));
    let equality = c.check(&equal(atom("u"), atom("v"))).unwrap();
    let assumption = c.assume(equality, vec![]).unwrap();
    let goal = equal(norm("u"), norm("v"));
    let fixed = input_limits(&c, &goal, 2, 3);
    for sizing in [fixed.into(), SearchSizing::Adaptive("0".parse().unwrap())] {
        let (_, derivation) = find_proof_with_rules(
            &c,
            &goal,
            &SurfaceInterpreter,
            sizing,
            ProofRuleSet::all(),
            &Timings::default(),
        )
        .unwrap();
        assert!(matches!(
            derivation.proof,
            NaturalDeductionProof::Subst { .. }
        ));
        assert_eq!(derivation.assumptions, BTreeSet::from([assumption]));
        assert_eq!(replay(&c, &derivation.proof, &goal), derivation.assumptions);
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ReferenceProof {
    Leaf {
        formula: Expr<()>,
        source: usize,
    },
    And(Vec<ReferenceProof>),
    Comm {
        conclusion: Expr<()>,
        premise: Box<ReferenceProof>,
    },
    Or {
        conclusion: Expr<()>,
        premise: Box<ReferenceProof>,
    },
    Elim {
        premise: Box<ReferenceProof>,
        operand: usize,
    },
    Cases {
        conclusion: Expr<()>,
        disjunction: Box<ReferenceProof>,
        cases: Vec<ReferenceProof>,
    },
    Apply {
        implication: Box<ReferenceProof>,
        antecedent: Box<ReferenceProof>,
    },
    Imp {
        antecedent: Expr<()>,
        body: Box<ReferenceProof>,
    },
}
fn reference_proofs(
    goal: &Expr<()>,
    assumptions: &[Expr<()>],
    capacity: usize,
    depth: usize,
) -> Vec<ReferenceProof> {
    let mut result = assumptions
        .iter()
        .enumerate()
        .filter(|(_, a)| *a == goal)
        .map(|(source, formula)| ReferenceProof::Leaf {
            formula: formula.clone(),
            source,
        })
        .collect::<Vec<_>>();
    if depth == 0 {
        return result;
    }
    // Normal proofs need elimination chains from assumptions, not introduction-
    // elimination detours. Keep this finite oracle restriction out of production.
    fn projections(
        formula: &Expr<()>,
        proof: ReferenceProof,
        goal: &Expr<()>,
        result: &mut Vec<ReferenceProof>,
    ) {
        if let RawExpr::Finop(Finop::And, operands) = &formula.raw {
            for (operand, value) in operands.iter().enumerate() {
                let projected = ReferenceProof::Elim {
                    premise: Box::new(proof.clone()),
                    operand,
                };
                if value == goal {
                    result.push(projected.clone());
                }
                projections(value, projected, goal, result);
            }
        }
    }
    if capacity > 0 {
        for (source, formula) in assumptions.iter().enumerate() {
            // The reference corpus has commuted conjunctions/disjunctions of
            // contextual operands. Compare the two multisets with multiplicity.
            if let (RawExpr::Finop(op, from), RawExpr::Finop(other, to)) = (&formula.raw, &goal.raw)
                && matches!(op, Finop::And | Finop::Or)
                && op == other
                && from != to
                && from.len() == to.len()
                && from.iter().all(|v| {
                    from.iter().filter(|x| *x == v).count() == to.iter().filter(|x| *x == v).count()
                })
            {
                result.push(ReferenceProof::Comm {
                    conclusion: goal.clone(),
                    premise: Box::new(ReferenceProof::Leaf {
                        formula: formula.clone(),
                        source,
                    }),
                });
            }
            projections(
                formula,
                ReferenceProof::Leaf {
                    formula: formula.clone(),
                    source,
                },
                goal,
                &mut result,
            );
        }
    }
    if let RawExpr::Finop(Finop::And, operands) = &goal.raw
        && !operands.is_empty()
        && operands.len() <= capacity
    {
        let mut products = vec![vec![]];
        for operand in operands {
            let choices = reference_proofs(operand, assumptions, capacity, depth - 1);
            products = products
                .into_iter()
                .flat_map(|prefix| {
                    choices.iter().map(move |child| {
                        let mut p = prefix.clone();
                        p.push(child.clone());
                        p
                    })
                })
                .collect();
        }
        result.extend(products.into_iter().map(ReferenceProof::And));
    }
    if capacity > 0
        && let RawExpr::Finop(Finop::Or, operands) = &goal.raw
    {
        for (index, operand) in operands.iter().enumerate() {
            // The wire proof stores the premise and complete conclusion, not a
            // positional choice. Duplicate disjuncts cannot create distinct nodes.
            if operands[..index].contains(operand) {
                continue;
            }
            result.extend(
                reference_proofs(operand, assumptions, capacity, depth - 1)
                    .into_iter()
                    .map(|premise| ReferenceProof::Or {
                        conclusion: goal.clone(),
                        premise: Box::new(premise),
                    }),
            );
        }
    }
    if capacity > 0
        && let RawExpr::LogicChain(chain) = &goal.raw
        && let [(Logic::Imp, body)] = chain.assertions.as_slice()
    {
        result.extend(
            reference_proofs(body, assumptions, capacity, depth - 1)
                .into_iter()
                .map(|p| ReferenceProof::Imp {
                    antecedent: chain.start.clone(),
                    body: Box::new(p),
                }),
        );
    }
    if capacity >= 2 {
        fn implications(formula: &Expr<()>, output: &mut Vec<Expr<()>>) {
            match &formula.raw {
                RawExpr::Finop(Finop::And | Finop::Or, operands) => {
                    for operand in operands {
                        implications(operand, output);
                    }
                }
                RawExpr::LogicChain(chain) => {
                    if let [(Logic::Imp, body)] = chain.assertions.as_slice() {
                        if !output.contains(formula) {
                            output.push(formula.clone());
                        }
                        implications(&chain.start, output);
                        implications(body, output);
                    }
                }
                _ => (),
            }
        }
        let mut candidates = Vec::new();
        for formula in assumptions.iter().chain(std::iter::once(goal)) {
            implications(formula, &mut candidates);
        }
        for candidate in candidates {
            let RawExpr::LogicChain(chain) = &candidate.raw else {
                unreachable!()
            };
            let [(Logic::Imp, body)] = chain.assertions.as_slice() else {
                unreachable!()
            };
            if body != goal {
                continue;
            }
            let sources = reference_proofs(&candidate, assumptions, capacity, depth - 1);
            let arguments = reference_proofs(&chain.start, assumptions, capacity, depth - 1);
            for source in sources {
                for argument in &arguments {
                    result.push(ReferenceProof::Apply {
                        implication: Box::new(source.clone()),
                        antecedent: Box::new(argument.clone()),
                    });
                }
            }
        }
    }
    // Normal case-analysis sources are disjunction subformulas of assumptions.
    // Recursive generation is depth bounded, then the BFS check counts shared nodes.
    fn disjunctions(formula: &Expr<()>, output: &mut Vec<Expr<()>>) {
        if let RawExpr::Finop(Finop::And | Finop::Or, operands) = &formula.raw {
            if matches!(&formula.raw, RawExpr::Finop(Finop::Or, _))
                && !operands.is_empty()
                && !output.contains(formula)
            {
                output.push(formula.clone());
            }
            for operand in operands {
                disjunctions(operand, output);
            }
        }
    }
    let mut sources = Vec::new();
    for formula in assumptions {
        disjunctions(formula, &mut sources);
    }
    for source in sources {
        let RawExpr::Finop(Finop::Or, operands) = &source.raw else {
            unreachable!()
        };
        if operands.len() + 1 > capacity {
            continue;
        }
        let source_proofs = reference_proofs(&source, assumptions, capacity, depth - 1);
        if source_proofs.is_empty() {
            continue;
        }
        // All branch conclusions are equal, but evidence/dependencies may differ.
        let choices = reference_proofs(goal, assumptions, capacity, depth - 1);
        let mut products = vec![vec![]];
        for _ in operands {
            products = products
                .into_iter()
                .flat_map(|prefix| {
                    choices.iter().map(move |child| {
                        let mut p = prefix.clone();
                        p.push(child.clone());
                        p
                    })
                })
                .collect();
        }
        for disjunction in source_proofs {
            for cases in &products {
                result.push(ReferenceProof::Cases {
                    conclusion: goal.clone(),
                    disjunction: Box::new(disjunction.clone()),
                    cases: cases.clone(),
                });
            }
        }
    }
    result
}
fn reference_formula(proof: &ReferenceProof) -> Expr<()> {
    match proof {
        ReferenceProof::Leaf { formula, .. }
        | ReferenceProof::Comm {
            conclusion: formula,
            ..
        }
        | ReferenceProof::Or {
            conclusion: formula,
            ..
        }
        | ReferenceProof::Cases {
            conclusion: formula,
            ..
        } => formula.clone(),
        ReferenceProof::And(children) => and(children.iter().map(reference_formula).collect()),
        ReferenceProof::Elim { premise, operand } => {
            let RawExpr::Finop(Finop::And, values) = &reference_formula(premise).raw else {
                panic!()
            };
            values[*operand].clone()
        }
        ReferenceProof::Apply { implication, .. } => {
            let RawExpr::LogicChain(chain) = &reference_formula(implication).raw else {
                panic!()
            };
            chain.assertions[0].1.clone()
        }
        ReferenceProof::Imp { antecedent, body } => {
            implication(antecedent.clone(), reference_formula(body))
        }
    }
}
fn reference_search(
    goal: &Expr<()>,
    facts: &[Expr<()>],
    n: usize,
    capacity: usize,
    bound: Option<usize>,
) -> bool {
    // Normal proofs in these finite fixtures have the subformula property.
    // One temporary identity per distinct antecedent is enough: merging equal
    // temporary formulas cannot increase proof size or change ambient support.
    fn antecedents(goal: &Expr<()>, output: &mut Vec<Expr<()>>) {
        match &goal.raw {
            RawExpr::Finop(Finop::And | Finop::Or, values) => {
                for v in values {
                    if matches!(&goal.raw, RawExpr::Finop(Finop::Or, _)) && !output.contains(v) {
                        output.push(v.clone());
                    }
                    antecedents(v, output)
                }
            }
            RawExpr::LogicChain(chain) => {
                if let [(Logic::Imp, body)] = chain.assertions.as_slice() {
                    if !output.contains(&chain.start) {
                        output.push(chain.start.clone());
                    }
                    antecedents(&chain.start, output);
                    antecedents(body, output);
                }
            }
            _ => (),
        }
    }
    fn dependencies(proof: &ReferenceProof, assumptions: &[Expr<()>]) -> BTreeSet<usize> {
        match proof {
            ReferenceProof::Leaf { source, .. } => BTreeSet::from([*source]),
            ReferenceProof::Elim { premise, .. }
            | ReferenceProof::Comm { premise, .. }
            | ReferenceProof::Or { premise, .. } => dependencies(premise, assumptions),
            ReferenceProof::And(children) => children
                .iter()
                .flat_map(|c| dependencies(c, assumptions))
                .collect(),
            ReferenceProof::Cases {
                disjunction, cases, ..
            } => {
                let RawExpr::Finop(Finop::Or, operands) = &reference_formula(disjunction).raw
                else {
                    panic!()
                };
                let mut all = dependencies(disjunction, assumptions);
                for (case, operand) in cases.iter().zip(operands.iter().cloned()) {
                    all.extend(
                        dependencies(case, assumptions)
                            .into_iter()
                            .filter(|a| assumptions[*a] != operand),
                    );
                }
                all
            }
            ReferenceProof::Apply {
                implication,
                antecedent,
            } => {
                let mut deps = dependencies(implication, assumptions);
                deps.extend(dependencies(antecedent, assumptions));
                deps
            }
            ReferenceProof::Imp { antecedent, body } => dependencies(body, assumptions)
                .into_iter()
                .filter(|a| assumptions[*a] != *antecedent)
                .collect(),
        }
    }
    fn children(proof: &ReferenceProof) -> Vec<&ReferenceProof> {
        match proof {
            ReferenceProof::Leaf { .. } => vec![],
            ReferenceProof::And(c) => c.iter().collect(),
            ReferenceProof::Elim { premise, .. }
            | ReferenceProof::Comm { premise, .. }
            | ReferenceProof::Or { premise, .. } => {
                vec![premise]
            }
            ReferenceProof::Cases {
                disjunction, cases, ..
            } => std::iter::once(disjunction.as_ref()).chain(cases).collect(),
            ReferenceProof::Imp { body, .. } => vec![body],
            ReferenceProof::Apply {
                implication,
                antecedent,
            } => vec![implication, antecedent],
        }
    }
    let mut temporary = Vec::new();
    antecedents(goal, &mut temporary);
    for fact in facts {
        antecedents(fact, &mut temporary);
    }
    let all = facts.iter().chain(&temporary).cloned().collect::<Vec<_>>();
    reference_proofs(goal, &all, capacity, n)
        .into_iter()
        .any(|root| {
            let deps = dependencies(&root, &all);
            if deps.iter().any(|a| *a >= facts.len()) || bound.is_some_and(|b| deps.len() > b) {
                return false;
            }
            let mut queue = Vec::new();
            if !matches!(root, ReferenceProof::Leaf { .. }) {
                queue.push(root);
            }
            let mut cursor = 0;
            while cursor < queue.len() {
                let next = children(&queue[cursor])
                    .into_iter()
                    .cloned()
                    .collect::<Vec<_>>();
                for child in next {
                    if !matches!(child, ReferenceProof::Leaf { .. }) && !queue.contains(&child) {
                        queue.push(child);
                    }
                }
                cursor += 1;
            }
            queue.len() <= n
        })
}

#[test]
fn small_generated_queries_match_independent_search_dependencies_and_replay() {
    let pair = and(vec![atom("p"), atom("q")]);
    let contexts = [
        vec![],
        vec![atom("p")],
        vec![atom("p"), atom("q")],
        vec![pair.clone()],
        vec![atom("p"), atom("q"), pair.clone()],
    ];
    let goals = [
        atom("p"),
        atom("q"),
        atom("s"),
        pair.clone(),
        and(vec![atom("q"), atom("p")]),
        and(vec![atom("p"), atom("p")]),
        and(vec![atom("p"), pair]),
        and(vec![atom("p"), atom("q"), atom("p")]),
        implication(atom("p"), atom("p")),
        implication(atom("p"), atom("q")),
        implication(atom("p"), and(vec![atom("p"), atom("p")])),
        implication(atom("p"), implication(atom("q"), atom("p"))),
        and(vec![implication(atom("p"), atom("p")), atom("p")]),
        or(vec![atom("p"), atom("q")]),
        or(vec![atom("p"), atom("p")]),
        or(vec![atom("p"), or(vec![atom("q"), atom("r")])]),
        implication(atom("p"), or(vec![atom("p"), atom("q")])),
        or(vec![implication(atom("p"), atom("p")), atom("q")]),
    ];
    let mut successes = 0;
    let mut failures = 0;
    for facts in contexts {
        let c = context(&facts);
        let before = c.store_counts();
        for goal in &goals {
            for n in 0..=2 {
                for capacity in [1, 3] {
                    for bound in [None, Some(0), Some(1)] {
                        let expected = reference_search(goal, &facts, n, capacity, bound);
                        match find_proof(
                            &c,
                            goal,
                            &SurfaceInterpreter,
                            SearchLimits {
                                max_root_dependencies: bound,
                                ..input_limits(&c, goal, n, capacity)
                            },
                            &Timings::default(),
                        ) {
                            Ok((_, d)) => {
                                assert!(
                                    expected,
                                    "unexpected proof for {facts:?}, {goal:?}, {n}, {capacity}, {bound:?}"
                                );
                                assert_eq!(replay(&c, &d.proof, goal), d.assumptions);
                                assert!(bound.is_none_or(|b| d.assumptions.len() <= b));
                                successes += 1;
                            }
                            Err(SearchError::NoProofWithinBounds(_)) => {
                                assert!(
                                    !expected,
                                    "missing proof for {facts:?}, {goal:?}, {n}, {capacity}, {bound:?}"
                                );
                                failures += 1;
                            }
                            Err(e) => panic!(
                                "unexpected search error for {facts:?}, {goal:?}, {n}, {capacity}, {bound:?}: {e}"
                            ),
                        }
                    }
                }
            }
        }
        assert_eq!(c.store_counts(), before);
    }
    assert!(successes > 0 && failures > 0);
}

#[test]
fn backend_proof_snapshots() {
    proof_report(Report::Production);
}

#[test]
#[ignore = "baseline for the diameter-reduction comparison"]
fn proof_report_without_shortcuts() {
    proof_report(Report::WithoutShortcuts);
}

#[test]
#[ignore = "BoS timing baseline"]
fn proof_report_bos_off() {
    proof_report(Report::Bos(propositional_sat::Bos::Off));
}
#[test]
#[ignore = "leaf presence timing"]
fn proof_report_bos_leaves() {
    proof_report(Report::Bos(propositional_sat::Bos::Leaves));
}
#[test]
#[ignore = "leaf and constructor presence timing"]
fn proof_report_bos_extended() {
    proof_report(Report::Bos(propositional_sat::Bos::Extended));
}

#[test]
#[ignore = "per-invocation SAT thread timing"]
fn proof_report_sat_threads() {
    let threads = std::env::var("SAT_BENCH_THREADS")
        .unwrap()
        .parse::<std::num::NonZeroU32>()
        .unwrap();
    let round = std::env::var("SAT_BENCH_ROUND")
        .unwrap()
        .parse::<usize>()
        .unwrap();
    assert!(matches!(threads.get(), 1 | 6) && (1..=3).contains(&round));
    let name = std::env::var("SAT_BENCH_CASE").expect("benchmark case name");
    proof_report(Report::Threads {
        threads,
        round,
        name,
    });
}

enum Report {
    Production,
    WithoutShortcuts,
    Bos(propositional_sat::Bos),
    Threads {
        threads: std::num::NonZeroU32,
        round: usize,
        name: String,
    },
}

impl Report {
    fn solver_options(&self) -> Option<propositional_sat::SolverOptions> {
        let mut options = propositional_sat::SolverOptions::production();
        match self {
            Self::Production => return None,
            Self::WithoutShortcuts => {
                options.shortcuts = false;
                options.bos = propositional_sat::Bos::Off;
            }
            Self::Bos(bos) => options.bos = *bos,
            Self::Threads { threads, .. } => options.threads = *threads,
        }
        Some(options)
    }
}

// Linux procfs reports user and system CPU ticks for the whole process,
// including SAT worker threads. Skip the command name, which can contain spaces.
fn process_cpu_ticks() -> Option<u64> {
    let stat = std::fs::read_to_string("/proc/self/stat").ok()?;
    let mut fields = stat.rsplit_once(") ")?.1.split_whitespace().skip(11);
    Some(fields.next()?.parse::<u64>().ok()? + fields.next()?.parse::<u64>().ok()?)
}

fn proof_report(report: Report) {
    let p = atom("p");
    let q = atom("q");
    let r = atom("r");
    let pair = and(vec![p.clone(), q.clone()]);
    let flat = crate::from_tex::expr(&ratex_parser::parse(r"p \land q \land r").unwrap()).unwrap();
    let nested = and(vec![p.clone(), and(vec![q.clone(), r.clone()])]);
    let diamond = and(vec![
        and(vec![pair.clone(), r.clone()]),
        and(vec![pair.clone(), atom("s")]),
    ]);
    let cases = [
        ("Contextual reuse", vec![p.clone()], p.clone(), 0, 3, None),
        (
            "Binary introduction",
            vec![p.clone(), q.clone()],
            pair.clone(),
            1,
            3,
            None,
        ),
        (
            "Three-premise introduction",
            vec![p.clone(), q.clone(), r.clone()],
            flat.clone(),
            1,
            3,
            None,
        ),
        (
            "Nested introduction: insufficient slots",
            vec![p.clone(), q.clone(), r.clone()],
            nested.clone(),
            1,
            3,
            None,
        ),
        (
            "Nested introduction: sufficient slots",
            vec![p.clone(), q.clone(), r.clone()],
            nested,
            2,
            3,
            None,
        ),
        (
            "Flat conjunction: capacity two",
            vec![p.clone(), q.clone(), r.clone()],
            flat.clone(),
            4,
            2,
            None,
        ),
        (
            "Flat conjunction: capacity three",
            vec![p.clone(), q.clone(), r.clone()],
            flat,
            1,
            3,
            None,
        ),
        (
            "Repeated subproof",
            vec![p.clone(), q.clone()],
            and(vec![pair.clone(), pair.clone()]),
            2,
            3,
            None,
        ),
        (
            "Shared descendant: insufficient distinct-node budget",
            vec![p.clone(), q.clone(), r.clone(), atom("s")],
            diamond.clone(),
            3,
            3,
            None,
        ),
        (
            "Shared descendant: four distinct nodes",
            vec![p.clone(), q.clone(), r, atom("s")],
            diamond,
            4,
            3,
            None,
        ),
        (
            "Missing contextual premise",
            vec![p.clone()],
            pair.clone(),
            2,
            3,
            None,
        ),
        ("Conjunction elimination", vec![pair], p.clone(), 2, 3, None),
        (
            "Third conjunct of an n-ary assumption",
            vec![and(vec![p.clone(), q.clone(), atom("r")])],
            atom("r"),
            1,
            1,
            Some(1),
        ),
        (
            "Nested conjunction elimination",
            vec![and(vec![p.clone(), and(vec![q.clone(), atom("r")])])],
            atom("r"),
            2,
            1,
            Some(1),
        ),
        (
            "Projection under implication introduction",
            vec![],
            implication(and(vec![p.clone(), q.clone()]), q.clone()),
            2,
            1,
            Some(0),
        ),
        (
            "Temporary assumption identity",
            vec![],
            implication(p.clone(), p.clone()),
            1,
            3,
            Some(0),
        ),
        (
            "One temporary assumption used twice",
            vec![],
            implication(p.clone(), and(vec![p.clone(), p.clone()])),
            2,
            3,
            Some(0),
        ),
        (
            "Vacuous inner discharge",
            vec![],
            implication(p.clone(), implication(q.clone(), p.clone())),
            2,
            3,
            Some(0),
        ),
        (
            "Nested discharges",
            vec![],
            implication(
                p.clone(),
                implication(q.clone(), and(vec![p.clone(), q.clone()])),
            ),
            3,
            3,
            Some(0),
        ),
        (
            "Independent closed branches",
            vec![],
            and(vec![
                implication(p.clone(), p.clone()),
                implication(q.clone(), q.clone()),
            ]),
            3,
            3,
            Some(0),
        ),
        (
            "Temporary assumption cannot escape a sibling",
            vec![],
            and(vec![implication(p.clone(), p.clone()), p.clone()]),
            3,
            3,
            None,
        ),
        (
            "Remaining ambient dependency",
            vec![q.clone()],
            implication(p.clone(), and(vec![p.clone(), q.clone()])),
            2,
            3,
            Some(1),
        ),
        (
            "Root dependency bound zero",
            vec![q.clone()],
            implication(p.clone(), and(vec![p.clone(), q])),
            2,
            3,
            Some(0),
        ),
        (
            "One ambient assumption used twice",
            vec![p.clone()],
            and(vec![p.clone(), p]),
            1,
            3,
            Some(1),
        ),
    ];
    let disjunction_cases = [
        (
            "First disjunct",
            vec![atom("p")],
            or(vec![atom("p"), atom("q"), atom("r")]),
            1,
            1,
            Some(1),
        ),
        (
            "Middle disjunct",
            vec![atom("q")],
            or(vec![atom("p"), atom("q"), atom("r")]),
            1,
            1,
            Some(1),
        ),
        (
            "Last disjunct",
            vec![atom("r")],
            or(vec![atom("p"), atom("q"), atom("r")]),
            1,
            1,
            Some(1),
        ),
        (
            "Nested disjunction introduction",
            vec![atom("q")],
            or(vec![atom("p"), or(vec![atom("q"), atom("r")])]),
            2,
            1,
            Some(1),
        ),
        (
            "Disjunction under implication introduction",
            vec![],
            implication(atom("p"), or(vec![atom("p"), atom("q")])),
            2,
            1,
            Some(0),
        ),
        (
            "Closed implication as a disjunct",
            vec![],
            or(vec![implication(atom("p"), atom("p")), atom("q")]),
            2,
            1,
            Some(0),
        ),
        (
            "Disjunction has no established operand",
            vec![],
            or(vec![atom("p"), atom("q")]),
            2,
            1,
            None,
        ),
        (
            "Disjunction does not eliminate",
            vec![or(vec![atom("p"), atom("q")])],
            atom("p"),
            2,
            1,
            None,
        ),
    ];
    let elimination_cases = [
        (
            "Binary disjunction case analysis",
            vec![or(vec![atom("p"), atom("q")])],
            or(vec![atom("q"), atom("p")]),
            3,
            3,
            None,
        ),
        (
            "Ternary disjunction case analysis",
            vec![or(vec![atom("p"), atom("q"), atom("r")])],
            or(vec![atom("r"), atom("q"), atom("p")]),
            4,
            4,
            None,
        ),
        (
            "Nested case analysis",
            vec![or(vec![atom("p"), or(vec![atom("q"), atom("p")])])],
            or(vec![atom("p"), atom("q")]),
            4,
            3,
            None,
        ),
        (
            "Repeated disjuncts",
            vec![or(vec![atom("p"), atom("p")])],
            atom("p"),
            1,
            3,
            None,
        ),
        (
            "Case conclusion already in context",
            vec![or(vec![atom("p"), atom("q")]), atom("r")],
            atom("r"),
            1,
            3,
            None,
        ),
        (
            "Case analysis retains source dependencies",
            vec![or(vec![atom("p"), atom("p")])],
            atom("p"),
            1,
            3,
            Some(0),
        ),
    ];
    let application_cases = [
        (
            "Implication elimination",
            vec![implication(atom("p"), atom("q")), atom("p")],
            atom("q"),
            1,
            2,
            None,
        ),
        (
            "Chained implication elimination",
            vec![
                implication(atom("p"), atom("q")),
                implication(atom("q"), atom("r")),
                atom("p"),
            ],
            atom("r"),
            2,
            2,
            None,
        ),
        (
            "Implication elimination under introduction",
            vec![implication(atom("p"), atom("q"))],
            implication(and(vec![atom("p"), atom("r")]), atom("q")),
            3,
            2,
            Some(1),
        ),
        (
            "Closed modus ponens",
            vec![],
            implication(
                and(vec![implication(atom("p"), atom("q")), atom("p")]),
                atom("q"),
            ),
            4,
            2,
            Some(0),
        ),
        (
            "Implication elimination blocked by dependency bound",
            vec![implication(atom("p"), atom("q")), atom("p")],
            atom("q"),
            1,
            2,
            Some(1),
        ),
    ];
    let parse = |tex| crate::from_tex::expr(&ratex_parser::parse(tex).unwrap()).unwrap();
    let p = atom("p");
    let quantifier_cases = [
        (
            "Universal elimination at a natural number",
            vec![parse(
                r"\forall x^{\prime} \in \mathbb{N}, x^{\prime} \leq x^{\prime}",
            )],
            implication(p.clone(), parse(r"2 \leq 2")),
            quantified_limits(2, 2),
            true,
        ),
        (
            "Existential introduction with a natural witness",
            vec![implication(p.clone(), parse(r"2 \leq 3")), p.clone()],
            parse(r"\exists x^{\prime} \in \mathbb{N}, x^{\prime} \leq 3"),
            quantified_limits(2, 2),
            true,
        ),
        (
            "Universal introduction after discharging a local assumption",
            vec![],
            Expr::new(RawExpr::Finop(
                Finop::Forall,
                vec![
                    parse(r"x^{\prime} \in \mathbb{N}"),
                    implication(parse(r"x^{\prime} = 2"), parse(r"x^{\prime} = 2")),
                ],
            )),
            quantified_limits(3, 4),
            true,
        ),
        (
            "Universal reflexivity",
            vec![],
            parse(r"\forall x^{\prime} \in \mathbb{N}, x^{\prime} = x^{\prime}"),
            quantified_limits(3, 2),
            true,
        ),
        (
            "Existential elimination with a local case proof",
            vec![
                parse(r"\exists x^{\prime} \in \mathbb{N}, x^{\prime} = 2"),
                Expr::new(RawExpr::Finop(
                    Finop::Forall,
                    vec![
                        parse(r"x^{\prime} \in \mathbb{N}"),
                        implication(parse(r"x^{\prime} = 2"), p.clone()),
                    ],
                )),
            ],
            p.clone(),
            SearchLimits {
                max_premises: 3,
                ..quantified_limits(4, 3)
            },
            true,
        ),
        (
            "Existential introduction blocked by the exact type requirement",
            vec![parse("2 = 2")],
            parse(r"\exists x^{\prime} \in \mathbb{R}, x^{\prime} = 2"),
            quantified_limits(1, 2),
            false,
        ),
        (
            "Equality reflexivity with no premises",
            vec![],
            parse("2 = 2"),
            input_limits(&context(&[]), &parse("2 = 2"), 1, 0),
            false,
        ),
    ];

    let substitution_cases = [
        (
            "Substitution into both bounds of an interval",
            vec![
                parse("x = y"),
                and(vec![parse(r"1 \leq x"), parse(r"x \leq 3")]),
            ],
            and(vec![parse(r"1 \leq y"), parse(r"y \leq 3")]),
            1,
        ),
        (
            "Substitution into a sum using a derived equality",
            vec![
                implication(p.clone(), parse("x = y")),
                p.clone(),
                parse(r"x + 1 \leq 3"),
            ],
            parse(r"y + 1 \leq 3"),
            2,
        ),
        (
            "Substitution of one addend in a repeated sum",
            vec![parse("x = y"), parse(r"x + x = 2")],
            parse(r"x + y = 2"),
            1,
        ),
    ];

    // Accept every matched side condition so failure here demonstrates the
    // direct backend's inability to find the logical premises.
    struct PermitInstantiation;
    impl SideConditionChecker for PermitInstantiation {
        fn check_instantiation(
            &mut self,
            _: &QuantifierSpec,
            _: &BTreeMap<Variable, Expr<()>>,
            _: &BTreeSet<(ImplicitDimension, ImplicitDimension)>,
            _: &[Expr<()>],
        ) -> SideConditionResult {
            SideConditionResult::Valid
        }
    }
    let propositional_cases = cases
        .into_iter()
        .chain(disjunction_cases)
        .chain(elimination_cases)
        .chain(application_cases)
        .map(|(name, facts, goal, n, capacity, bound)| {
            let search_limits = SearchLimits {
                max_root_dependencies: bound,
                ..input_limits(&context(&facts), &goal, n, capacity)
            };
            (name, facts, goal, search_limits, false)
        });
    let report_cases =
        propositional_cases
            .chain(quantifier_cases)
            .map(|(name, facts, goal, limits, compare)| {
                let c = context(&facts);
                (name, c, facts, goal, limits, compare)
            });
    let substitution_cases = substitution_cases
        .into_iter()
        .map(|(name, facts, goal, slots)| {
            let c = context_with_naturals(&facts, &["x", "y"]);
            let limits = input_limits(&c, &goal, slots, 2);
            (name, c, facts, goal, limits, false)
        });
    let bound = parse(r"a + b + c + d \leq u");
    let equality = parse("b + c = t");
    let rewritten = parse(r"a + t + d \leq u");
    let comm_equality = parse("b + a = t");
    let comm_source = parse(r"a + b \leq u");
    let comm_goal = parse(r"t \leq u");
    let regrouping_and_equality_cases = [
        (
            "Regroup a conjunction",
            vec![and(vec![p.clone(), and(vec![atom("q"), atom("r")])])],
            and(vec![p.clone(), atom("q"), atom("r")]),
            1,
            1,
            3,
            2,
        ),
        (
            "Regroup a sum before substitution",
            vec![equality.clone(), bound.clone()],
            rewritten.clone(),
            2,
            2,
            4,
            3,
        ),
        (
            "Regrouping and substitution need two slots",
            vec![equality, bound],
            rewritten,
            1,
            2,
            4,
            3,
        ),
        (
            "Regroup and substitute twice in a sum bound",
            vec![
                parse("a + b = t"),
                parse("c = d"),
                parse(r"a + b + c \leq u"),
            ],
            parse(r"t + d \leq u"),
            3,
            2,
            3,
            3,
        ),
        (
            "Equality of sums by reflexivity and two substitutions",
            vec![parse("a = b"), parse("c = d")],
            parse("a + c = b + d"),
            3,
            2,
            2,
            3,
        ),
        (
            "Permute a conjunction",
            vec![and(vec![p.clone(), atom("q")])],
            and(vec![atom("q"), p.clone()]),
            1,
            1,
            2,
            1,
        ),
        (
            "Permute a sum before substitution",
            vec![comm_equality.clone(), comm_source.clone()],
            comm_goal.clone(),
            2,
            2,
            2,
            2,
        ),
        (
            "Permutation and substitution need two slots",
            vec![comm_equality, comm_source],
            comm_goal,
            1,
            2,
            2,
            2,
        ),
    ]
    .into_iter()
    .map(|(name, facts, goal, slots, premises, arity, formula)| {
        let c = context_with_naturals(&facts, &["a", "b", "c", "d", "t", "u"]);
        let limits = SearchLimits {
            max_finop_arity: arity,
            expressions: ExpressionLimits {
                formula,
                term: 0,
                ty: 0,
            },
            ..limits(slots, premises)
        };
        (name, c, facts, goal, limits, false)
    });
    let options = report.solver_options();
    let mut sections = Vec::new();
    let mut records = Vec::new();
    let mut rows = Vec::new();
    let mut timing_rows = Vec::new();
    for (name, c, facts, goal, mut search_limits, compare_direct) in report_cases
        .chain(substitution_cases)
        .chain(regrouping_and_equality_cases)
    {
        if matches!(&report,Report::Threads{name:case,..} if case != name) {
            continue;
        }
        search_limits.timeout_ms = Some(30_000);
        let timing = Timings::new(name, 0);
        let SearchLimits {
            max_rule_slots: n,
            max_premises: capacity,
            max_finop_arity,
            max_root_dependencies: bound,
            expressions,
            ..
        } = search_limits;
        let sample_cpu = matches!(report, Report::Threads { .. })
            && name == "Existential elimination with a local case proof";
        let before = sample_cpu.then(process_cpu_ticks).flatten();
        let result = if let Some(options) = options {
            propositional_sat::find_proof_with_options(
                &c,
                &goal,
                &SurfaceInterpreter,
                search_limits,
                &timing,
                options,
                None,
            )
        } else {
            find_proof(&c, &goal, &SurfaceInterpreter, search_limits, &timing)
        };
        let used_cpu = before.and_then(|start| process_cpu_ticks().map(|end| end - start));
        if compare_direct {
            assert!(
                matches!(
                    follows_from_natural_deduction(
                        &c,
                        &goal,
                        &SurfaceInterpreter,
                        &mut PermitInstantiation
                    ),
                    NaturalDeductionResult::NoMatch { .. }
                ),
                "{name}"
            );
        }
        let status = match &result {
            Ok(_) => "SAT",
            Err(SearchError::NoProofWithinBounds(_)) => "UNSAT",
            Err(SearchError::Timeout { .. }) => "Timeout",
            Err(SearchError::Unknown { .. }) => "Unknown",
            Err(SearchError::InvalidModel(e)) if matches!(report, Report::Threads { .. }) => {
                eprintln!("{name}: {e}");
                "InvalidModel"
            }
            Err(e) => panic!("{name}: {e}"),
        };
        if let Report::Threads { threads, round, .. } = &report {
            let times = timing.times();
            let elapsed = |key| times.get(key).map_or(0.0, |d| d.as_secs_f64() * 1000.);
            println!(
                "SAT_BENCH_ROW {}",
                serde_json::json!({
                    "test_case":name,"max_dimension":0,"threads":threads.get(),"round":round,
                    "outcome":status,"query_ms":elapsed("query_ms"),"z3_sat_ms":elapsed("z3_sat_ms"),
                    "decode_ms":elapsed("decode_ms"),"total_ms":elapsed("total_ms"),"cpu_ticks":used_cpu
                })
            );
            return;
        }
        rows.push(format!("| {name} | {status} |"));
        if matches!(report, Report::Bos(_) | Report::WithoutShortcuts) {
            let times = timing.times();
            let ms = |key: &str| {
                times.get(key).map_or_else(
                    || "—".to_owned(),
                    |v| format!("{:.3}", v.as_secs_f64() * 1000.),
                )
            };
            timing_rows.push(format!(
                "| {name} | {status} | {} | {} | {} | {} |",
                ms("query_ms"),
                ms("z3_sat_ms"),
                ms("decode_ms"),
                ms("total_ms")
            ));
        }
        records.push(timing);
        let outcome = match result {
            Ok((_, d)) => {
                // find_proof independently replays every satisfying model.
                let open = if d.assumptions.is_empty() {
                    "none".to_owned()
                } else {
                    d.assumptions
                        .iter()
                        .map(|a| format!("${}$", c.assumptions[a].expression.as_latex()))
                        .collect::<Vec<_>>()
                        .join(", ")
                };
                let direct_search = if compare_direct {
                    "The non-SMT backend found no direct proof from this context.\n\n"
                } else {
                    ""
                };
                format!(
                    "Found proof.\n\n{direct_search}Remaining assumptions ({}): {open}.\n\n{}",
                    d.assumptions.len(),
                    d.proof.details(&goal)
                )
            }
            Err(
                e @ (SearchError::NoProofWithinBounds(_)
                | SearchError::Timeout { .. }
                | SearchError::Unknown { .. }),
            ) => e.to_string(),
            Err(e) => panic!("{name}: {e}"),
        };
        let bound = bound
            .map(|b| b.to_string())
            .unwrap_or_else(|| "unbounded".into());
        let expression_limits = format!(
            ", expression slots {} formula, {} term, {} type",
            expressions.formula, expressions.term, expressions.ty
        );
        let timeout = search_limits
            .timeout_ms
            .map_or_else(String::new, |ms| format!(", {ms} ms solver timeout"));
        sections.push(format!("# {name}\n\nContext:\n\n{}\n\nGoal: ${}$\n\nLimits: {n} rule slots, {capacity} premises per inference, finop arity {max_finop_arity}, {bound} root dependencies{expression_limits}{timeout}.\n\n{outcome}",if facts.is_empty(){"(empty)".to_owned()}else{facts.iter().map(|e|format!("- ${}$",e.as_latex())).collect::<Vec<_>>().join("\n")},goal.as_latex()));
    }
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("src/natural_deduction/snapshots/smt_backend.md");
    assert!(
        !matches!(report, Report::Threads { .. }),
        "unknown benchmark case"
    );
    assert_eq!(rows.len(), 61);
    if let Report::Bos(mode) = report {
        std::fs::write(
            path.with_extension(format!("bos-{}.timing.csv", mode.name())),
            crate::timing::to_csv(records).unwrap(),
        )
        .unwrap();
        println!("{}", timing_rows.join("\n"));
        return;
    }
    if matches!(report, Report::WithoutShortcuts) {
        println!("{}", timing_rows.join("\n"));
        return;
    }
    let report = format!(
        "# SAT proof search results

| Case | Outcome |
|---|---|
{}

{}
",
        rows.join("\n"),
        sections.join("\n\n")
    );
    if std::env::var("REFRESH_SMT_REPORT").as_deref() == Ok("1") {
        std::fs::write(
            path.with_extension("timing.csv"),
            crate::timing::to_csv(records).unwrap(),
        )
        .unwrap();
        std::fs::write(&path, report).unwrap();
    } else {
        let saved = std::fs::read_to_string(&path).unwrap();
        assert_eq!(
            saved, report,
            "refresh using REFRESH_SMT_REPORT=1 after reviewing changed proof results"
        );
    }
}

#[test]
fn frozen_comparison_chain_leaves_keep_literal_and_resolved_evidence() {
    let mut c = context(&[]);
    c.declare_parameter(Variable::new("x"), TypeExpr::Real);
    let parse = |tex| crate::from_tex::expr(&ratex_parser::parse(tex).unwrap()).unwrap();
    let chain = parse("0<x<2");
    let checked = c.check(&chain).unwrap();
    c.assume(checked, vec![]).unwrap();
    let (_, literal) = search(&c, &chain, 0, 3).unwrap();
    assert!(matches!(
        literal.proof,
        NaturalDeductionProof::Reuse {
            kind: ReuseKind::Literal,
            ..
        }
    ));
    let target = and(vec![parse("0<x"), parse("x<2")]);
    let (_, resolved) = search(&c, &target, 0, 3).unwrap();
    assert!(matches!(
        resolved.proof,
        NaturalDeductionProof::Reuse {
            kind: ReuseKind::Resolved,
            ..
        }
    ));
    assert_eq!(resolved.proof.supporting_facts(), vec![chain]);
}

#[test]
fn inferred_dependencies_reuse_existing_witness_discharge_and_scope_policy() {
    let mut c = context(&[atom("p")]);
    let existential =
        crate::from_tex::expr(&ratex_parser::parse(r"\exists x \in \mathbb{R}, x>0").unwrap())
            .unwrap();
    let checked = c.check(&existential).unwrap();
    c.assume(checked, vec![]).unwrap();
    let mut child = c.clone();
    child.enter_scope();
    struct Checks;
    impl SideConditionChecker for Checks {
        fn check_instantiation(
            &mut self,
            _: &QuantifierSpec,
            _: &BTreeMap<Variable, Expr<()>>,
            _: &BTreeSet<(ImplicitDimension, ImplicitDimension)>,
            _: &[Expr<()>],
        ) -> SideConditionResult {
            SideConditionResult::Valid
        }
    }
    let witness = crate::from_tex::expr(&ratex_parser::parse("a>0").unwrap()).unwrap();
    let NaturalDeductionResult::Established {
        conclusion,
        mut derivations,
    } = follows_from_natural_deduction(&child, &witness, &SurfaceInterpreter, &mut Checks)
    else {
        panic!()
    };
    child
        .open_witness(conclusion, vec![], derivations.remove(0))
        .unwrap();
    let goal = and(vec![atom("p"), witness]);
    let dependency = child.witnesses[0].assumption;
    let selected = child
        .assumptions
        .keys()
        .copied()
        .filter(|id| *id != dependency)
        .collect();
    let (_, d) = find_proof_with_assumptions(
        &child,
        &goal,
        &SurfaceInterpreter,
        input_limits(&child, &goal, 1, 3).into(),
        ProofRuleSet::all(),
        Default::default(),
        &Timings::default(),
        Some(&selected),
        3,
    )
    .unwrap();
    assert!(d.assumptions.contains(&dependency));
    assert_eq!(replay(&child, &d.proof, &goal), d.assumptions);
    assert!(d.required_variables.contains(&Variable::new("a")));
    // Its witness parameter is still local; no export is made by finding a proof.
    assert_eq!(c.facts().len(), 2);
    let closed = child.check(&and(vec![atom("p"), atom("p")])).unwrap();
    // A legitimate externally checked p ∧ p is conservatively dependent on
    // every active assumption. Acceptance performs the existing witness discharge.
    child.record_external(closed, vec![]).unwrap();
    let external = child
        .facts()
        .iter()
        .find(|f| f.formula().meaning() == and(vec![atom("p"), atom("p")]))
        .unwrap();
    assert!(
        external
            .derivations()
            .any(|d| !d.witness_discharges.is_empty())
    );
    let goal = and(vec![and(vec![atom("p"), atom("p")]), atom("p")]);
    let (checked, d) = search(&child, &goal, 1, 3).unwrap();
    assert!(!d.assumptions.contains(&child.witnesses[0].assumption));
    assert!(!d.required_variables.contains(&Variable::new("a")));
    child.record(checked, vec![], vec![d]).unwrap();
    assert!(!child.export_delta(&c).unwrap().is_empty());
}

#[test]
fn saved_binder_scopes_survive_later_same_named_parameter_declarations() {
    let mut c = context(&[]);
    let formula =
        crate::from_tex::expr(&ratex_parser::parse(r"\sum_{i=1}^{2} i = 3").unwrap()).unwrap();
    let checked = c.check(&formula).unwrap();
    c.assume(checked, vec![]).unwrap();
    c.declare_parameter(Variable::new("i"), TypeExpr::Nat);
    let mut index = Variable::new("i");
    index.annotations.push(crate::Annotation::Prime);
    let renamed = Expr::new(RawExpr::CmpChain(CmpChain {
        start: Expr::new(RawExpr::Seqop(
            crate::SeqOp::Sum,
            crate::Range {
                index_variable: index.clone(),
                from: Expr::new(RawExpr::NatLiteral(1)),
                to: Expr::new(RawExpr::NatLiteral(2)),
            },
            Expr::new(RawExpr::Variable(index)),
        )),
        assertions: vec![(Cmp::Eq, Expr::new(RawExpr::NatLiteral(3)))],
    }));
    let (_, d) = search(&c, &renamed, 0, 3).unwrap();
    assert!(matches!(
        d.proof,
        NaturalDeductionProof::Reuse {
            kind: ReuseKind::Resolved,
            ..
        }
    ));
    assert!(!d.required_variables.contains(&Variable::new("i")));
    assert_eq!(d.proof.supporting_facts(), vec![formula]);
}

fn implication(p: Expr<()>, q: Expr<()>) -> Expr<()> {
    Expr::new(RawExpr::LogicChain(crate::LogicChain {
        start: p,
        assertions: vec![(Logic::Imp, q)],
    }))
}
fn bounded(
    c: &ProofContext,
    goal: &Expr<()>,
    slots: usize,
    bound: Option<usize>,
) -> Result<(CheckedFormula, Derivation), SearchError> {
    find_proof(
        c,
        goal,
        &SurfaceInterpreter,
        SearchLimits {
            max_root_dependencies: bound,
            ..input_limits(c, goal, slots, 3)
        },
        &Timings::default(),
    )
}

#[test]
fn implication_introduction_closes_temporary_assumptions_and_records_without_mutation() {
    let mut c = context(&[]);
    for (goal, slots) in [
        (implication(atom("p"), atom("p")), 1),
        (implication(atom("p"), and(vec![atom("p"), atom("p")])), 2),
        (implication(atom("p"), implication(atom("q"), atom("p"))), 2),
        (
            implication(
                atom("p"),
                implication(atom("q"), and(vec![atom("p"), atom("q")])),
            ),
            3,
        ),
        (
            and(vec![
                implication(atom("p"), atom("p")),
                implication(atom("q"), atom("q")),
            ]),
            3,
        ),
    ] {
        let before = c.store_counts();
        let (checked, d) = bounded(&c, &goal, slots, Some(0)).unwrap();
        assert!(d.assumptions.is_empty());
        replay(&c, &d.proof, &goal);
        assert_eq!(c.store_counts(), before);
        let mut accepting = c.clone();
        accepting.record(checked, vec![], vec![d]).unwrap();
    }
    let goal = implication(atom("p"), atom("p"));
    assert!(matches!(
        bounded(&c, &goal, 0, Some(0)),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    let (checked, d) = bounded(&c, &goal, 1, Some(0)).unwrap();
    c.record(checked, vec![], vec![d]).unwrap();
    assert!(bounded(&c, &goal, 0, Some(0)).is_ok());
}

#[test]
fn temporary_dependencies_cannot_escape_through_a_sibling_or_be_assumed_at_root() {
    let c = context(&[]);
    for goal in [
        atom("p"),
        and(vec![implication(atom("p"), atom("p")), atom("p")]),
    ] {
        assert!(matches!(
            bounded(&c, &goal, 4, None),
            Err(SearchError::NoProofWithinBounds(_))
        ));
    }
    // Projecting the temporary conjunction is now an explicit inference before discharge.
    let goal = implication(and(vec![atom("p"), atom("q")]), atom("p"));
    assert!(bounded(&c, &goal, 3, Some(0)).is_ok());
}

#[test]
fn root_cardinality_counts_identities_not_uses_and_enables_source_selection() {
    let c = context(&[atom("p"), atom("q")]);
    let repeated = and(vec![atom("p"), atom("p")]);
    let (_, d) = bounded(&c, &repeated, 1, Some(1)).unwrap();
    assert_eq!(d.assumptions.len(), 1);
    assert!(matches!(
        bounded(&c, &repeated, 1, Some(0)),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    let pair = and(vec![atom("p"), atom("q")]);
    assert!(matches!(
        bounded(&c, &pair, 1, Some(1)),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    for bound in [None, Some(2), Some(99)] {
        assert_eq!(bounded(&c, &pair, 1, bound).unwrap().1.assumptions.len(), 2);
    }
    let mut c = context(&[atom("p"), atom("r")]);
    let p = *c.assumptions.keys().next().unwrap();
    let r = *c.assumptions.keys().next_back().unwrap();
    let q = c.check(&atom("q")).unwrap();
    let mut first = Derivation::new(NaturalDeductionProof::External);
    first.assumptions.insert(r);
    let mut second = Derivation::new(NaturalDeductionProof::External);
    second.assumptions.insert(p);
    c.record(q, vec![], vec![first, second]).unwrap();
    let fact = c
        .facts()
        .iter()
        .find(|f| f.formula().meaning() == atom("q"))
        .unwrap();
    let alternatives = fact.derivations().collect::<Vec<_>>();
    assert_eq!(alternatives.len(), 2);
    let expected = alternatives[1].id;
    let (_, d) = bounded(&c, &implication(atom("p"), atom("q")), 1, Some(0)).unwrap();
    assert!(d.assumptions.is_empty());
    assert_eq!(d.proof.leaves()[0].derivation, expected);
}

#[test]
fn shared_premises_keep_dependencies_on_each_path() {
    let c = context(&[atom("p"), atom("q")]);
    let body = and(vec![atom("p"), atom("q")]);
    let goal = and(vec![
        implication(atom("p"), body.clone()),
        implication(atom("q"), body),
    ]);
    assert!(matches!(
        bounded(&c, &goal, 4, Some(1)),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    let (_, d) = bounded(&c, &goal, 4, Some(2)).unwrap();
    assert_eq!(d.assumptions.len(), 2);
    replay(&c, &d.proof, &goal);
}

#[test]
fn established_independent_facts_support_zero_dependency_and_vacuous_discharge() {
    let mut c = context(&[]);
    let checked = c.check(&atom("q")).unwrap();
    c.record_external(checked, vec![]).unwrap();
    assert!(
        bounded(&c, &atom("q"), 0, Some(0))
            .unwrap()
            .1
            .assumptions
            .is_empty()
    );
    let (_, d) = bounded(&c, &implication(atom("p"), atom("q")), 1, Some(0)).unwrap();
    assert!(
        matches!(&d.proof,NaturalDeductionProof::ImplicationIntroduction {discharged,..} if discharged.is_empty())
    );
}

#[test]
fn nested_and_sibling_discharge_labels_follow_the_ancestor_path() {
    let c = context(&[]);
    let goal = implication(atom("p"), implication(atom("q"), atom("p")));
    let (_, d) = bounded(&c, &goal, 2, Some(0)).unwrap();
    let tex = d.proof.to_tex(&goal);
    assert_eq!(tex.matches(r"\Rightarrow I\,[a_{1}]").count(), 1);
    assert!(tex.contains(r"\left[p\right]^{a_{1}}"));
    assert!(tex.contains(r"\Rightarrow I)"));
    let goal = and(vec![
        implication(atom("p"), atom("p")),
        implication(atom("q"), atom("q")),
    ]);
    let (_, d) = bounded(&c, &goal, 3, Some(0)).unwrap();
    let tex = d.proof.to_tex(&goal);
    assert!(tex.contains(r"\left[p\right]^{a_{1}}"));
    assert!(tex.contains(r"\left[q\right]^{a_{2}}"));
    let c = context(&[atom("p"), atom("q")]);
    let body = and(vec![atom("p"), atom("q")]);
    let goal = and(vec![
        implication(atom("p"), body.clone()),
        implication(atom("q"), body),
    ]);
    let (_, d) = bounded(&c, &goal, 4, Some(2)).unwrap();
    let tex = d.proof.to_tex(&goal);
    assert!(tex.contains(r"\left[p\right]^{a_{1}} \qquad q"));
    assert!(tex.contains(r"p \qquad \left[q\right]^{a_{2}}"));
    assert!(!tex.contains(r"\Rightarrow I\,[a_{1},a_{2}]"));
}

#[test]
fn root_bound_applies_before_recording_witness_discharge_alternatives() {
    let mut c = context(&[atom("r"), atom("r")]);
    let original = c.assumptions.keys().copied().collect::<BTreeSet<_>>();
    let parse = |tex| crate::from_tex::expr(&ratex_parser::parse(tex).unwrap()).unwrap();
    let source = c
        .check(&parse(r"\exists x \in \mathbb{R}, x=x \land p"))
        .unwrap();
    c.record_external(source, vec![]).unwrap();
    struct Checks;
    impl SideConditionChecker for Checks {
        fn check_instantiation(
            &mut self,
            _: &QuantifierSpec,
            _: &BTreeMap<Variable, Expr<()>>,
            _: &BTreeSet<(ImplicitDimension, ImplicitDimension)>,
            _: &[Expr<()>],
        ) -> SideConditionResult {
            SideConditionResult::Valid
        }
    }
    let NaturalDeductionResult::Established {
        conclusion,
        mut derivations,
    } = follows_from_natural_deduction(
        &c,
        &parse(r"a=a \land p"),
        &SurfaceInterpreter,
        &mut Checks,
    )
    else {
        panic!()
    };
    c.open_witness(conclusion, vec![], derivations.remove(0))
        .unwrap();
    let witness = c.witnesses[0].assumption;
    let goal = implication(atom("r"), atom("p"));
    // Existing accepted local evidence can have incomparable witness-local and
    // discharged supports. Recording retains both alternatives.
    let checked = c.check(&goal).unwrap();
    let mut local = Derivation::new(NaturalDeductionProof::External);
    local.assumptions.insert(witness);
    c.record(checked, vec![], vec![local]).unwrap();
    let before = c.store_counts();
    let (checked, d) = bounded(&c, &goal, 0, Some(1)).unwrap();
    assert_eq!(d.assumptions, BTreeSet::from([witness]));
    assert!(d.witness_discharges.is_empty());
    assert_eq!(c.store_counts(), before);
    assert!(matches!(
        bounded(&c, &goal, 0, Some(0)),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    c.record(checked, vec![], vec![d]).unwrap();
    let fact = c
        .facts()
        .iter()
        .find(|f| f.formula().meaning() == goal)
        .unwrap();
    assert!(
        fact.derivations()
            .any(|d| d.assumptions == original && !d.witness_discharges.is_empty())
    );
}

#[test]
fn implication_introduction_requires_one_premise() {
    let c = context(&[]);
    let goal = implication(atom("p"), atom("p"));
    assert!(matches!(
        find_proof(
            &c,
            &goal,
            &SurfaceInterpreter,
            SearchLimits {
                max_premises: 0,
                max_root_dependencies: Some(0),
                ..limits(1, 3)
            },
            &Timings::default()
        ),
        Err(SearchError::NoProofWithinBounds(_))
    ));
}

#[test]
fn nary_elimination_uses_one_premise_and_preserves_the_whole_dependency_set() {
    let mut c = context(&[]);
    c.declare_parameter(Variable::new("t"), TypeExpr::Bool);
    let operands = ["p", "q", "r", "s", "t"].map(atom).to_vec();
    let source = and(operands.clone());
    let checked = c.check(&source).unwrap();
    let a = c.assume(checked, vec![]).unwrap();
    for (index, goal) in operands.iter().enumerate() {
        let limits = SearchLimits {
            max_finop_arity: 5,
            ..limits(1, 1)
        };
        let (_, d) =
            find_proof(&c, goal, &SurfaceInterpreter, limits, &Timings::default()).unwrap();
        assert!(
            matches!(&d.proof,NaturalDeductionProof::ConjunctionElimination {operand,..} if *operand==index)
        );
        assert_eq!(d.assumptions, BTreeSet::from([a]));
        assert_eq!(replay(&c, &d.proof, goal), d.assumptions);
    }
    assert!(matches!(
        search(&c, &atom("p"), 1, 1),
        Err(SearchError::Encoding(smt_dt::Error::ArityLimit {
            actual: 5,
            limit: 3
        }))
    ));
}

#[test]
fn elimination_is_immediate_and_requires_a_conjunction() {
    let nested = and(vec![atom("p"), and(vec![atom("q"), atom("r")])]);
    let c = context(&[nested]);
    assert!(matches!(
        search(&c, &atom("r"), 1, 1),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    let (_, d) = search(&c, &atom("r"), 2, 1).unwrap();
    assert_eq!(replay(&c, &d.proof, &atom("r")), d.assumptions);
    let c = context(&[Expr::new(RawExpr::Finop(
        Finop::Or,
        vec![atom("p"), atom("q")],
    ))]);
    assert!(matches!(
        search(&c, &atom("p"), 1, 1),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    let c = context(&[]);
    let goal = implication(and(vec![atom("p"), atom("q")]), atom("p"));
    assert!(
        bounded(&c, &goal, 2, Some(0))
            .unwrap()
            .1
            .assumptions
            .is_empty()
    );
    let c = context(&[and(vec![atom("p"), atom("p")])]);
    let (_, d) = search(&c, &atom("p"), 1, 1).unwrap();
    assert!(matches!(
        d.proof,
        NaturalDeductionProof::ConjunctionElimination { operand: 0, .. }
    ));
    let c = context(&[]);
    let goal = implication(atom("p"), atom("p"));
    assert!(
        find_proof(
            &c,
            &goal,
            &SurfaceInterpreter,
            SearchLimits {
                max_finop_arity: 0,
                ..limits(1, 1)
            },
            &Timings::default()
        )
        .is_ok()
    );
}

#[test]
fn disjunction_introduction_selects_each_nary_operand_without_other_proofs() {
    let values = ["p", "q", "r", "s"].map(atom).to_vec();
    let goal = or(values.clone());
    for (index, premise) in values.iter().enumerate() {
        let c = context(std::slice::from_ref(premise));
        let before = c.store_counts();
        let (checked, d) = find_proof(
            &c,
            &goal,
            &SurfaceInterpreter,
            SearchLimits {
                max_finop_arity: 4,
                max_root_dependencies: Some(1),
                ..limits(1, 1)
            },
            &Timings::default(),
        )
        .unwrap();
        assert!(
            matches!(&d.proof,NaturalDeductionProof::DisjunctionIntroduction {operand,..} if *operand==index)
        );
        assert_eq!(replay(&c, &d.proof, &goal), d.assumptions);
        assert_eq!(d.assumptions.len(), 1);
        assert_eq!(c.store_counts(), before);
        let mut accepted = c.clone();
        accepted.record(checked, vec![], vec![d]).unwrap();
    }
    let c = context(&[atom("p")]);
    for goal in [or(vec![atom("p")]), or(vec![atom("p"), atom("p")])] {
        let (_, d) = bounded(&c, &goal, 1, Some(1)).unwrap();
        assert!(matches!(
            d.proof,
            NaturalDeductionProof::DisjunctionIntroduction { operand: 0, .. }
        ));
    }
    let repeated = or(vec![atom("p"), atom("p")]);
    let shared = and(vec![repeated.clone(), repeated]);
    assert!(matches!(
        bounded(&c, &shared, 1, Some(1)),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    let (_, d) = bounded(&c, &shared, 2, Some(1)).unwrap();
    assert_eq!(replay(&c, &d.proof, &shared), d.assumptions);
    assert!(matches!(
        find_proof(
            &c,
            &goal,
            &SurfaceInterpreter,
            limits(1, 1),
            &Timings::default()
        ),
        Err(SearchError::Encoding(smt_dt::Error::ArityLimit {
            actual: 4,
            limit: 3
        }))
    ));
}

#[test]
fn disjunction_introduction_respects_nesting_and_does_not_eliminate_or_create_assumptions() {
    let c = context(&[atom("q")]);
    let goal = or(vec![atom("p"), or(vec![atom("q"), atom("r")])]);
    assert!(matches!(
        search(&c, &goal, 1, 1),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    let (_, d) = search(&c, &goal, 2, 1).unwrap();
    assert_eq!(replay(&c, &d.proof, &goal), d.assumptions);
    let c = context(&[]);
    assert!(matches!(
        search(&c, &or(vec![atom("p"), atom("q")]), 2, 1),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    let c = context(&[or(vec![atom("p"), atom("q")])]);
    assert!(matches!(
        search(&c, &atom("p"), 2, 1),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    let c = context(&[atom("p")]);
    assert!(matches!(
        bounded(&c, &or(vec![atom("p"), atom("q")]), 1, Some(0)),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    let c = context(&[]);
    for goal in [
        implication(atom("p"), or(vec![atom("p"), atom("q")])),
        or(vec![implication(atom("p"), atom("p")), atom("q")]),
    ] {
        let (checked, d) = bounded(&c, &goal, 2, Some(0)).unwrap();
        assert!(d.assumptions.is_empty());
        assert_eq!(replay(&c, &d.proof, &goal), d.assumptions);
        assert!(d.proof.to_tex(&goal).contains(r"\lor I"));
        assert!(d.proof.to_tex(&goal).contains(r"\left[p\right]^{a_{1}}"));
        let mut accepting = c.clone();
        accepting.record(checked, vec![], vec![d]).unwrap();
    }
}

#[test]
fn disjunction_dependencies_are_copied_and_root_bound_selects_an_independent_source() {
    let goal = or(vec![atom("p"), atom("q")]);
    let mut c = context(&[atom("p")]);
    let checked = c.check(&atom("q")).unwrap();
    c.record(
        checked,
        vec![],
        vec![Derivation::new(NaturalDeductionProof::External)],
    )
    .unwrap();
    let (_, d) = bounded(&c, &goal, 1, Some(0)).unwrap();
    assert!(matches!(
        &d.proof,
        NaturalDeductionProof::DisjunctionIntroduction { operand: 1, .. }
    ));
    assert!(d.assumptions.is_empty());
    assert_eq!(d.proof.supporting_facts(), vec![atom("q")]);
}

#[test]
fn case_analysis_matches_reference_and_replays_with_capacity_and_dependency_bounds() {
    let p = atom("p");
    let q = atom("q");
    for (facts, goal, slots, capacity, bound, expected) in [
        (
            vec![or(vec![p.clone(), q.clone()])],
            or(vec![q.clone(), p.clone(), atom("r")]),
            3,
            3,
            None,
            true,
        ),
        (
            vec![or(vec![p.clone(), q.clone()])],
            or(vec![q.clone(), p.clone(), atom("r")]),
            3,
            2,
            None,
            false,
        ),
        (
            vec![or(vec![p.clone(), q.clone()])],
            or(vec![q.clone(), p.clone(), atom("r")]),
            2,
            3,
            None,
            false,
        ),
        (vec![or(vec![p.clone()])], p.clone(), 1, 2, None, true),
        (
            vec![or(vec![p.clone(), p.clone()])],
            p.clone(),
            1,
            3,
            Some(1),
            true,
        ),
        (
            vec![or(vec![p.clone(), p.clone()])],
            p.clone(),
            1,
            3,
            Some(0),
            false,
        ),
        (
            vec![or(vec![p.clone(), q.clone()])],
            p.clone(),
            2,
            3,
            None,
            false,
        ),
    ] {
        assert_eq!(
            reference_search(&goal, &facts, slots, capacity, bound),
            expected
        );
        let c = context(&facts);
        let before = c.store_counts();
        match find_proof(
            &c,
            &goal,
            &SurfaceInterpreter,
            SearchLimits {
                max_root_dependencies: bound,
                ..input_limits(&c, &goal, slots, capacity)
            },
            &Timings::default(),
        ) {
            Ok((checked, d)) => {
                assert!(expected);
                assert_eq!(replay(&c, &d.proof, &goal), d.assumptions);
                assert!(matches!(
                    d.proof,
                    NaturalDeductionProof::DisjunctionElimination { .. }
                ));
                assert_eq!(c.store_counts(), before);
                let mut accepting = c.clone();
                accepting.record(checked, vec![], vec![d]).unwrap();
                assert_eq!(c.facts().len(), facts.len());
            }
            Err(SearchError::NoProofWithinBounds(_)) => assert!(!expected),
            other => panic!("unexpected result: {other:?}"),
        }
        assert_eq!(c.facts().len(), facts.len());
    }
}

#[test]
fn case_analysis_closed_commutativity_and_nested_cases() {
    let p = atom("p");
    let q = atom("q");
    let c = context(&[]);
    let goal = implication(
        or(vec![p.clone(), q.clone()]),
        or(vec![q.clone(), p.clone()]),
    );
    let (_, d) = find_proof(
        &c,
        &goal,
        &SurfaceInterpreter,
        SearchLimits {
            max_root_dependencies: Some(0),
            ..input_limits(&c, &goal, 4, 3)
        },
        &Timings::default(),
    )
    .unwrap();
    assert!(d.assumptions.is_empty());
    assert_eq!(replay(&c, &d.proof, &goal), d.assumptions);
    let c = context(&[or(vec![p.clone(), or(vec![q.clone(), p.clone()])])]);
    let goal = or(vec![p, q]);
    let (_, d) = search(&c, &goal, 4, 3).unwrap();
    assert_eq!(replay(&c, &d.proof, &goal), d.assumptions);
}

#[test]
fn modus_ponens_matches_reference_bounds_and_replays_without_changing_context() {
    let p = atom("p");
    let q = atom("q");
    let r = atom("r");
    let pq = implication(p.clone(), q.clone());
    for (facts, goal, slots, capacity, bound, expected) in [
        (vec![pq.clone(), p.clone()], q.clone(), 1, 2, None, true),
        (vec![pq.clone(), p.clone()], q.clone(), 0, 2, None, false),
        (vec![pq.clone(), p.clone()], q.clone(), 1, 1, None, false),
        (vec![pq.clone()], q.clone(), 1, 2, None, false),
        (vec![pq.clone(), r.clone()], q.clone(), 1, 2, None, false),
        (vec![pq.clone(), p.clone()], q.clone(), 1, 2, Some(1), false),
        (vec![pq.clone(), p.clone()], q.clone(), 1, 2, Some(2), true),
        (
            vec![pq.clone(), implication(q.clone(), r.clone()), p.clone()],
            r.clone(),
            1,
            2,
            None,
            false,
        ),
        (
            vec![pq.clone(), implication(q.clone(), r.clone()), p.clone()],
            r.clone(),
            2,
            2,
            None,
            true,
        ),
        (
            vec![
                implication(
                    and(vec![p.clone(), q.clone()]),
                    or(vec![q.clone(), r.clone()]),
                ),
                and(vec![p.clone(), q.clone()]),
            ],
            or(vec![q.clone(), r.clone()]),
            1,
            2,
            None,
            true,
        ),
    ] {
        assert_eq!(
            reference_search(&goal, &facts, slots, capacity, bound),
            expected
        );
        let c = context(&facts);
        let before = c.store_counts();
        let result = find_proof(
            &c,
            &goal,
            &SurfaceInterpreter,
            SearchLimits {
                max_root_dependencies: bound,
                ..input_limits(&c, &goal, slots, capacity)
            },
            &Timings::default(),
        );
        match result {
            Ok((_, d)) => {
                assert!(expected);
                assert!(matches!(
                    d.proof,
                    NaturalDeductionProof::ImplicationElimination { .. }
                ));
                assert_eq!(replay(&c, &d.proof, &goal), d.assumptions);
                assert!(bound.is_none_or(|b| d.assumptions.len() <= b));
            }
            Err(SearchError::NoProofWithinBounds(_)) => assert!(!expected),
            other => panic!("unexpected result: {other:?}"),
        }
        assert_eq!(c.store_counts(), before);
    }
}

#[test]
fn modus_ponens_combines_dependencies_and_root_bound_selects_independent_source() {
    let mut c = context(&[atom("p"), atom("r")]);
    let p_id = *c.assumptions.keys().next().unwrap();
    let r_id = *c.assumptions.keys().next_back().unwrap();
    let formula = implication(atom("p"), atom("q"));
    let mut first = Derivation::new(NaturalDeductionProof::External);
    first.assumptions.insert(r_id);
    let mut second = Derivation::new(NaturalDeductionProof::External);
    second.assumptions.insert(p_id);
    c.record(c.check(&formula).unwrap(), vec![], vec![first, second])
        .unwrap();
    let (_, d) = bounded(&c, &atom("q"), 1, Some(1)).unwrap();
    assert_eq!(d.assumptions, BTreeSet::from([p_id]));
    assert_eq!(d.assumptions, replay(&c, &d.proof, &atom("q")));
}

#[test]
fn modus_ponens_closed_proof_discharges_the_temporary_conjunction_and_can_be_recorded() {
    let mut c = context(&[]);
    let antecedent = and(vec![implication(atom("p"), atom("q")), atom("p")]);
    let goal = implication(antecedent, atom("q"));
    assert!(reference_search(&goal, &[], 4, 2, Some(0)));
    assert!(!reference_search(&goal, &[], 3, 2, Some(0)));
    let before = c.store_counts();
    let (checked, d) = find_proof(
        &c,
        &goal,
        &SurfaceInterpreter,
        SearchLimits {
            max_root_dependencies: Some(0),
            ..input_limits(&c, &goal, 4, 2)
        },
        &Timings::default(),
    )
    .unwrap();
    assert_eq!(c.store_counts(), before);
    assert!(d.assumptions.is_empty());
    assert_eq!(replay(&c, &d.proof, &goal), d.assumptions);
    assert!(d.proof.to_tex(&goal).contains(r"\Rightarrow E"));
    assert!(d.proof.to_tex(&goal).contains(r"\left["));
    c.record(checked, vec![], vec![d]).unwrap();
    assert!(search(&c, &goal, 0, 0).unwrap().1.assumptions.is_empty());
}

pub(super) fn typed_quantifier(
    op: Finop,
    name: &str,
    ty: TypeExpr<()>,
    body: Expr<()>,
) -> Expr<()> {
    let domain = Expr::new(RawExpr::Binop(
        crate::Binop::ElementOf,
        atom(name),
        Expr::new(RawExpr::Type(ty)),
    ));
    Expr::new(RawExpr::Finop(op, vec![domain, body]))
}

pub(super) fn quantified_limits(proof: usize, formula: usize) -> SearchLimits {
    SearchLimits {
        expressions: ExpressionLimits {
            formula,
            term: 2,
            ty: 1,
        },
        timeout_ms: Some(30_000),
        ..limits(proof, 2)
    }
}

#[test]
fn smt_quantifier_rules_via_find_proof() {
    let universal = typed_quantifier(Finop::Forall, "x", TypeExpr::Bool, atom("x"));
    let c = context(&[universal]);
    let goal = atom("p");
    let (_, elimination) = find_proof(
        &c,
        &goal,
        &SurfaceInterpreter,
        quantified_limits(1, 1),
        &Timings::default(),
    )
    .unwrap();
    assert!(matches!(
        elimination.proof,
        NaturalDeductionProof::UniversalElimination { .. }
    ));
    assert_eq!(elimination.assumptions.len(), 1);

    let c = context(&[goal]);
    let existential = typed_quantifier(Finop::Exists, "x", TypeExpr::Bool, atom("x"));
    let (_, introduction) = find_proof(
        &c,
        &existential,
        &SurfaceInterpreter,
        quantified_limits(1, 1),
        &Timings::default(),
    )
    .unwrap();
    assert!(matches!(
        introduction.proof,
        NaturalDeductionProof::ExistentialIntroduction { .. }
    ));
    assert_eq!(introduction.assumptions.len(), 1);
    assert!(matches!(
        find_proof(
            &c,
            &existential,
            &SurfaceInterpreter,
            quantified_limits(1, 0),
            &Timings::default(),
        ),
        Err(SearchError::NoProofWithinBounds(_))
    ));
}

#[test]
fn smt_quantifier_opening_uses_an_inference_major_premise_and_exact_types() {
    let universal = typed_quantifier(Finop::Forall, "x", TypeExpr::Bool, atom("x"));
    let c = context(&[implication(atom("q"), universal), atom("q")]);
    let goal = atom("p");
    let timed = Timings::new(
        "Symbolic forall elimination after implication elimination",
        0,
    );
    let (_, proof) = find_proof(
        &c,
        &goal,
        &SurfaceInterpreter,
        quantified_limits(2, 2),
        &timed,
    )
    .unwrap();
    let NaturalDeductionProof::UniversalElimination { source, .. } = proof.proof else {
        panic!("expected universal elimination");
    };
    assert!(matches!(source, ProofInput::Local { proof, .. }
        if matches!(*proof, NaturalDeductionProof::ImplicationElimination { .. })));
    let insufficient = Timings::new(
        "Insufficient proof slots for symbolic forall elimination",
        0,
    );
    assert!(matches!(
        find_proof(
            &c,
            &goal,
            &SurfaceInterpreter,
            quantified_limits(1, 2),
            &insufficient,
        ),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    eprintln!(
        "{}",
        crate::timing::to_csv(vec![timed, insufficient]).unwrap()
    );

    let c = context(&[atom("p")]);
    let goal = typed_quantifier(Finop::Exists, "x", TypeExpr::Real, atom("p"));
    assert!(matches!(
        find_proof(
            &c,
            &goal,
            &SurfaceInterpreter,
            quantified_limits(1, 1),
            &Timings::default(),
        ),
        Err(SearchError::NoProofWithinBounds(_))
    ));
}

#[test]
fn smt_quantifier_restrictions_use_opened_propositional_structure() {
    let p = atom("p");
    let not_p = Expr::new(RawExpr::Monop(Monop::Not, p.clone()));
    let bound = atom("x");
    let mut existential = typed_quantifier(Finop::Exists, "x", TypeExpr::Bool, bound.clone());
    let RawExpr::Finop(_, fields) = &mut existential.get_mut().unwrap().raw else {
        unreachable!();
    };
    fields.insert(1, Expr::new(RawExpr::Monop(Monop::Not, bound)));
    // The instance is already available. Both the source body and the opened
    // instance contain finite list cells which count toward the expression bound.
    let c = context(&[and(vec![not_p, p.clone()])]);
    let (_, proof) = find_proof(
        &c,
        &existential,
        &SurfaceInterpreter,
        quantified_limits(1, 5),
        &Timings::default(),
    )
    .unwrap();
    let NaturalDeductionProof::ExistentialIntroduction { premises, .. } = proof.proof else {
        panic!("expected existential introduction");
    };
    assert_eq!(premises.len(), 2);
    assert_eq!(proof.assumptions.len(), 1);
    assert!(matches!(
        find_proof(
            &c,
            &existential,
            &SurfaceInterpreter,
            SearchLimits {
                max_root_dependencies: Some(0),
                ..quantified_limits(1, 5)
            },
            &Timings::default(),
        ),
        Err(SearchError::NoProofWithinBounds(_))
    ));
}

#[test]
fn smt_vacuous_existential_requires_a_judgment_even_with_a_leaf_body() {
    let p = atom("p");
    let goal = typed_quantifier(Finop::Exists, "x", TypeExpr::Bool, p.clone());
    let c = context(&[p]);
    let bounds = SearchLimits {
        expressions: ExpressionLimits {
            formula: 1,
            term: 0,
            ty: 0,
        },
        ..quantified_limits(1, 1)
    };
    let (_, proof) =
        find_proof(&c, &goal, &SurfaceInterpreter, bounds, &Timings::default()).unwrap();
    let NaturalDeductionProof::ExistentialIntroduction { assignments, .. } = proof.proof else {
        panic!("expected existential introduction");
    };
    assert_eq!(assignments.len(), 1);
    assert!(matches!(
        find_proof(
            &c,
            &goal,
            &SurfaceInterpreter,
            SearchLimits {
                max_premises: 1,
                ..bounds
            },
            &Timings::default(),
        ),
        Err(SearchError::NoProofWithinBounds(_))
    ));
}

#[test]
fn smt_eigenvariable_rules_use_local_judgments_without_ambient_witnesses() {
    let p = atom("p");
    let inner = typed_quantifier(Finop::Exists, "z", TypeExpr::Nat, p.clone());
    let goal = typed_quantifier(Finop::Forall, "x", TypeExpr::Nat, inner);
    let c = context(std::slice::from_ref(&p));
    let options = SearchLimits {
        max_finop_arity: 0,
        timeout_ms: Some(30_000),
        ..quantified_limits(3, 2)
    };
    let (_, proof) =
        find_proof(&c, &goal, &SurfaceInterpreter, options, &Timings::default()).unwrap();
    let NaturalDeductionProof::UniversalIntroduction {
        premise,
        discharged,
        ..
    } = proof.proof
    else {
        panic!("expected universal introduction");
    };
    assert_eq!(discharged.len(), 1);
    assert!(
        matches!(premise, ProofInput::Local { proof, .. } if matches!(*proof, NaturalDeductionProof::ExistentialIntroduction { .. }))
    );
    assert_eq!(proof.assumptions.len(), 1);

    let inner = typed_quantifier(Finop::Forall, "z", TypeExpr::Nat, p.clone());
    let source = typed_quantifier(Finop::Exists, "x", TypeExpr::Nat, inner);
    let c = context(&[source]);
    let options = SearchLimits {
        max_premises: 3,
        ..options
    };
    let (_, proof) = find_proof(&c, &p, &SurfaceInterpreter, options, &Timings::default()).unwrap();
    let NaturalDeductionProof::ExistentialCaseElimination {
        case, discharged, ..
    } = proof.proof
    else {
        panic!("expected existential case elimination");
    };
    assert_eq!(discharged.len(), 2);
    assert!(
        matches!(case, ProofInput::Local { proof, .. } if matches!(*proof, NaturalDeductionProof::UniversalElimination { .. }))
    );
    assert_eq!(proof.assumptions.len(), 1);
}

#[test]
fn smt_eigenvariable_rules_find_vacuous_cases_and_count_declarations() {
    let p = atom("p");
    let ordinary = context(std::slice::from_ref(&p));
    let goal = typed_quantifier(Finop::Forall, "x", TypeExpr::Nat, p.clone());
    let limits = SearchLimits {
        max_finop_arity: 0,
        ..quantified_limits(2, 1)
    };
    let (_, result) = find_proof(
        &ordinary,
        &goal,
        &SurfaceInterpreter,
        limits,
        &Timings::default(),
    )
    .unwrap();
    assert!(
        matches!(result.proof, NaturalDeductionProof::UniversalIntroduction { discharged, .. } if discharged.is_empty())
    );
    assert!(matches!(
        find_proof(
            &ordinary,
            &goal,
            &SurfaceInterpreter,
            SearchLimits {
                max_rule_slots: 1,
                ..limits
            },
            &Timings::default()
        ),
        Err(SearchError::NoProofWithinBounds(_))
    ));

    let source = typed_quantifier(Finop::Exists, "x", TypeExpr::Nat, p.clone());
    let ordinary = context(&[source]);
    let limits = SearchLimits {
        max_premises: 3,
        ..limits
    };
    let (_, result) = find_proof(
        &ordinary,
        &p,
        &SurfaceInterpreter,
        limits,
        &Timings::default(),
    )
    .unwrap();
    assert!(
        matches!(result.proof, NaturalDeductionProof::ExistentialCaseElimination { discharged, .. } if discharged.len() == 1)
    );
    assert_eq!(result.assumptions.len(), 1);
    assert!(matches!(
        find_proof(
            &ordinary,
            &p,
            &SurfaceInterpreter,
            SearchLimits {
                max_rule_slots: 1,
                ..limits
            },
            &Timings::default()
        ),
        Err(SearchError::NoProofWithinBounds(_))
    ));
}

#[test]
fn smt_owner_declaration_must_fit_the_type_group() {
    let p = atom("p");
    let dimension = Expr::new(RawExpr::NatLiteral(2));
    let goal = typed_quantifier(
        Finop::Forall,
        "x",
        TypeExpr::Matrix(dimension.clone(), dimension),
        p.clone(),
    );
    let c = context(&[p]);
    let limits = SearchLimits {
        max_finop_arity: 0,
        ..quantified_limits(2, 2)
    };
    find_proof(&c, &goal, &SurfaceInterpreter, limits, &Timings::default()).unwrap();
    let smaller = SearchLimits {
        expressions: ExpressionLimits {
            ty: 0,
            ..limits.expressions
        },
        ..limits
    };
    assert!(matches!(
        find_proof(&c, &goal, &SurfaceInterpreter, smaller, &Timings::default()),
        Err(SearchError::NoProofWithinBounds(_))
    ));
}

#[test]
fn smt_reflexivity_requires_literal_equality_without_premises() {
    let parse = |tex| crate::from_tex::expr(&ratex_parser::parse(tex).unwrap()).unwrap();
    let c = context(&[atom("p")]);
    let goal = parse("2 = 2");
    let bounds = SearchLimits {
        expressions: ExpressionLimits {
            formula: 3,
            term: 0,
            ty: 0,
        },
        max_root_dependencies: Some(0),
        ..limits(1, 0)
    };
    let check = |goal: &Expr<()>, bounds| {
        find_proof(&c, goal, &SurfaceInterpreter, bounds, &Timings::default())
    };
    let (_, derivation) = check(&goal, bounds).unwrap();
    assert_eq!(derivation.proof, NaturalDeductionProof::EqualityReflexivity);
    assert!(derivation.assumptions.is_empty());
    assert!(matches!(
        check(
            &goal,
            SearchLimits {
                max_rule_slots: 0,
                ..bounds
            }
        ),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    for negative in ["2 = 3", r"2 \leq 2", "2 + 0 = 2"] {
        assert!(
            matches!(
                check(&parse(negative), bounds),
                Err(SearchError::NoProofWithinBounds(_))
            ),
            "{negative}"
        );
    }
}

#[test]
fn smt_reflexivity_is_slotted_and_can_be_shared() {
    let c = context(&[]);
    let equality = crate::from_tex::expr(&ratex_parser::parse("2 = 2").unwrap()).unwrap();
    let goal = and(vec![equality.clone(), equality.clone()]);
    let (_, proof) = search(&c, &goal, 2, 2).unwrap();
    let NaturalDeductionProof::ConjunctionIntroduction { premises } = proof.proof else {
        panic!("expected conjunction introduction");
    };
    assert_eq!(premises.len(), 2);
    assert_eq!(premises[0], premises[1]);
    assert!(
        matches!(&premises[0], ProofInput::Local { proof, .. } if matches!(**proof, NaturalDeductionProof::EqualityReflexivity))
    );
    assert!(matches!(
        search(&c, &goal, 1, 2),
        Err(SearchError::NoProofWithinBounds(_))
    ));
}

fn repeated_witness_fixture() -> (Vec<Expr<()>>, Expr<()>) {
    let x = atom("x");
    let forall = typed_quantifier(Finop::Forall, "x", TypeExpr::Bool, and(vec![x.clone(), x]));
    let witness = Expr::new(RawExpr::Monop(Monop::Not, atom("p")));
    (vec![forall], and(vec![witness.clone(), witness]))
}

#[test]
fn formula_tree_substitutes_a_compound_witness_at_each_occurrence() {
    let (facts, goal) = repeated_witness_fixture();
    let c = context(&facts);
    let (_, proof) = find_proof(
        &c,
        &goal,
        &SurfaceInterpreter,
        quantified_limits(1, 5),
        &Timings::default(),
    )
    .unwrap();
    assert!(matches!(
        proof.proof,
        NaturalDeductionProof::UniversalElimination { .. }
    ));
    assert_eq!(proof.assumptions.len(), 1);
}

#[test]
fn case_analysis_renderer_has_branch_local_labels_even_for_shared_assumptions() {
    let c = context(&[or(vec![atom("p"), atom("q")])]);
    let id = AssumptionId(super::super::context::fresh());
    let local_p = ProofInput::local(
        atom("p"),
        NaturalDeductionProof::Assumption { assumption: id },
    );
    // The same assumption can be discharged in one branch and open in another.
    let source = ProofInput::Context(context_sources(&c).next().unwrap().0);
    let proof = NaturalDeductionProof::DisjunctionElimination {
        disjunction: source,
        cases: vec![
            DisjunctionCase {
                premise: local_p.clone(),
                discharged: BTreeSet::from([id]),
                discharged_formulas: BTreeMap::from([(id, atom("p"))]),
            },
            DisjunctionCase {
                premise: local_p,
                discharged: BTreeSet::new(),
                discharged_formulas: BTreeMap::new(),
            },
        ],
    };
    assert_eq!(
        proof.to_tex(&atom("p")),
        r"\dfrac{p \lor q \qquad \left[p\right]^{a_{1}} \qquad p}{p}\;(\lor E\,[a_{1}])"
    );
}
