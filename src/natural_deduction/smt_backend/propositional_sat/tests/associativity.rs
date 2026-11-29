use super::super::super::tests::{and, typed_quantifier};
use super::*;

fn finite(op: Finop, args: Vec<Expr<()>>) -> Expr<()> {
    Expr::new(RawExpr::Finop(op, args))
}

#[test]
fn child_position_grid_agrees_with_scoped_canonical_forms() {
    let vars = ["p", "q", "r", "s"].map(Variable::new);
    let [a, b, c, d] = vars.clone().map(|v| Expr::new(RawExpr::Variable(v)));
    let (mut codec, syntax) = test_codec(&vars, 4, 4);
    let mut corpus = vec![a.clone()];
    for op in [Finop::And, Finop::Or, Finop::Plus, Finop::Times] {
        let node = |args| finite(op, args);
        corpus.extend([
            node(vec![]),
            node(vec![a.clone()]),
            node(vec![node(vec![]), a.clone()]),
            node(vec![node(vec![a.clone()]), b.clone()]),
            node(vec![a.clone(), b.clone()]),
            node(vec![a.clone(), b.clone(), a.clone()]),
            node(vec![node(vec![a.clone(), b.clone()]), a.clone()]),
            node(vec![a.clone(), node(vec![b.clone(), a.clone()])]),
            node(vec![a.clone(), a.clone(), b.clone()]),
        ]);
    }
    let plus = |args| finite(Finop::Plus, args);
    let times = |args| finite(Finop::Times, args);
    corpus.extend([
        // The common flattened sum has five operands at an arity limit of four.
        plus(vec![
            times(vec![a.clone(), b.clone()]),
            plus(vec![b.clone(), c.clone(), d.clone()]),
            a.clone(),
        ]),
        plus(vec![
            times(vec![a.clone(), b.clone()]),
            b.clone(),
            plus(vec![c.clone(), d.clone(), a.clone()]),
        ]),
        times(vec![plus(vec![a.clone(), b.clone()]), c.clone(), d.clone()]),
        times(vec![plus(vec![a.clone(), b.clone(), c.clone()]), d.clone()]),
        times(vec![
            plus(vec![a.clone(), plus(vec![b.clone(), c.clone()])]),
            d.clone(),
        ]),
        times(vec![
            plus(vec![a.clone(), b.clone(), c.clone()]),
            Expr::new(RawExpr::NatLiteral(1)),
        ]),
        times(vec![plus(vec![a, b, c]), Expr::new(RawExpr::NatLiteral(2))]),
    ]);
    let solver = z3::Tactic::new("sat").solver();
    let on = Bool::from_bool(true);
    let (left, _) = Tree::symbolic(&solver, &on, &syntax, 3, Kind::Expr, true);
    let (right, _) = Tree::symbolic(&solver, &on, &syntax, 4, Kind::Expr, true);
    left.constrain_assoc(&right, &syntax, &solver, &on);
    let examples: Vec<_> = corpus
        .iter()
        .map(|expr| {
            let value = codec.encode(expr).unwrap();
            let ground = Tree::ground(&value, &codec, &syntax, 3).unwrap().unwrap();
            (left.same(&ground), right.same(&ground), value)
        })
        .collect();
    // Check all accepted partners and, in one query, the disjunction of
    // all rejected partners for each source.
    for (from, _, source) in &examples {
        let mut rejected = Vec::new();
        for (_, to, result) in &examples {
            if assoc::check(&syntax, &codec, source, result).is_ok() {
                assert_eq!(
                    solver.check_assumptions(&[from.clone(), to.clone()]),
                    SatResult::Sat,
                    "{source} -> {result}"
                );
            } else {
                rejected.push(to);
            }
        }
        assert_eq!(
            solver.check_assumptions(&[from.clone(), Bool::or(&rejected)]),
            SatResult::Unsat,
            "{source}"
        );
    }
}

#[test]
fn assoc_under_a_binder_replays_and_keeps_the_premise_dependency() {
    let quantified = |body| typed_quantifier(Finop::Forall, "x", TypeExpr::Bool, body);
    let fact = quantified(and(vec![atom("x"), and(vec![atom("p"), atom("q")])]));
    let goal = quantified(and(vec![atom("x"), atom("p"), atom("q")]));
    let c = context(&[fact]);
    let mut limits = quantified_limits(1, 3);
    limits.max_premises = 1;
    let search = |limits| find_proof(&c, &goal, &SurfaceInterpreter, limits, &Timings::default());
    let (_, d) = search(limits).unwrap();
    assert!(matches!(
        d.proof.inference(),
        NaturalDeductionProof::Assoc { .. }
    ));
    assert_eq!(d.assumptions.len(), 1);
    limits.max_root_dependencies = Some(0);
    assert!(matches!(
        search(limits),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    limits.max_premises = 0;
    limits.max_root_dependencies = None;
    assert!(matches!(
        search(limits),
        Err(SearchError::NoProofWithinBounds(_))
    ));
}

#[test]
#[ignore = "measure the standalone associativity circuit"]
fn assoc_grid_sizes() {
    for (capacity, arity) in [(2, 3), (3, 3), (4, 3), (4, 4)] {
        let (_, syntax) = test_codec(&[], capacity, arity);
        let solver = z3::Tactic::new("sat").solver();
        let source = Tree::record(&syntax, capacity);
        let output = Tree::record(&syntax, capacity);
        source.constrain_assoc(&output, &syntax, &solver, &Bool::fresh_const("assoc"));
        let mut pending = solver.get_assertions();
        let mut seen = std::collections::HashSet::new();
        while let Some(bit) = pending.pop() {
            if seen.insert(bit.clone()) {
                pending.extend(bit.children().into_iter().map(|b| b.as_bool().unwrap()));
            }
        }
        let cells = (2 + capacity * syntax.width).pow(2);
        println!(
            "F={capacity} d={arity}: {cells} suffix cells, {} distinct Boolean AST nodes",
            seen.len()
        );
    }
}
