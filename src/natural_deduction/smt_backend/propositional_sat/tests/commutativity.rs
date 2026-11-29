use super::super::super::tests::typed_quantifier;
use super::*;

#[test]
fn permutation_grid_and_scoped_replay_agree_with_expected_classes() {
    let vars = ["a", "b", "c", "d"].map(Variable::new);
    let (mut codec, syntax) = test_codec(&vars, 4, 3);
    let parse = |tex| crate::from_tex::expr(&ratex_parser::parse(tex).unwrap()).unwrap();
    let f = |op, args| Expr::new(RawExpr::Finop(op, args));
    let a = atom("a");
    let b = atom("b");
    let c = atom("c");
    let mut classes = vec![
        vec![parse("a")],
        vec![parse("a + b + c"), parse("c + a + b")],
        vec![parse("a + a + b"), parse("b + a + a")],
        vec![parse("b + b + a")],
        vec![parse("1 + a"), parse("a + 1")],
        vec![parse("2 + a")],
        vec![parse("a = b")],
        vec![parse("b = a")],
    ];
    let plus = |args| f(Finop::Plus, args);
    let times = |args| f(Finop::Times, args);
    let ab = plus(vec![a.clone(), b.clone()]);
    let ba = plus(vec![b.clone(), a.clone()]);
    let cd = plus(vec![c.clone(), atom("d")]);
    let dc = plus(vec![atom("d"), c.clone()]);
    classes.extend([
        vec![
            times(vec![ab.clone(), cd.clone()]),
            times(vec![ba.clone(), dc]),
        ],
        vec![times(vec![cd, ab.clone()])],
        vec![
            plus(vec![ab.clone(), c.clone()]),
            plus(vec![c.clone(), ba.clone()]),
        ],
        vec![
            plus(vec![ab.clone(), ab.clone()]),
            plus(vec![ba.clone(), ab]),
        ],
        vec![plus(vec![ba.clone(), b.clone()])],
        vec![plus(vec![])],
        vec![plus(vec![a.clone()])],
    ]);
    for op in [Finop::And, Finop::Or] {
        classes.push(vec![
            f(op, vec![a.clone(), b.clone()]),
            f(op, vec![b.clone(), a.clone()]),
        ]);
    }
    let solver = z3::Tactic::new("sat").solver();
    let on = Bool::from_bool(true);
    let (left, _) = Tree::symbolic(&solver, &on, &syntax, 3, Kind::Expr, true);
    let (right, _) = Tree::symbolic(&solver, &on, &syntax, 4, Kind::Expr, true);
    left.constrain_comm(&right, &syntax, &solver, &on);
    let mut examples = Vec::new();
    for (class, members) in classes.iter().enumerate() {
        for expr in members {
            let value = codec.encode(expr).unwrap();
            let ground = Tree::ground(&value, &codec, &syntax, 3).unwrap().unwrap();
            examples.push((class, value, left.same(&ground), right.same(&ground)));
        }
    }
    for (class, source, from, _) in &examples {
        let mut rejected = Vec::new();
        for (other, result, _, to) in &examples {
            let expected = class == other && source != result;
            assert_eq!(
                comm::check(&syntax, &codec, source, result).is_ok(),
                expected,
                "{source} -> {result}"
            );
            if expected {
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
fn comm_under_a_binder_replays_with_one_premise_and_its_dependency() {
    let quantified = |body| typed_quantifier(Finop::Forall, "x", TypeExpr::Bool, body);
    let source = quantified(and(vec![atom("x"), atom("p")]));
    let goal = quantified(and(vec![atom("p"), atom("x")]));
    let c = context(&[source]);
    let limits = bounds(1, 2, 2, 1);
    let search = |limits| {
        let query = SatQuery::build(&c, &goal, &SurfaceInterpreter, limits).unwrap();
        query.solver.assert(query.rule(0, Comm));
        match query.solver.check() {
            SatResult::Sat => Some(query.decode(&query.solver.get_model().unwrap()).unwrap()),
            SatResult::Unsat => None,
            result => panic!("unexpected solver result {result:?}"),
        }
    };
    let proof = search(limits).unwrap();
    assert!(matches!(
        proof.proof.inference(),
        NaturalDeductionProof::Comm { .. }
    ));
    assert_eq!(proof.assumptions.len(), 1);
    assert!(
        search(SearchLimits {
            max_root_dependencies: Some(0),
            ..limits
        })
        .is_none()
    );
    assert!(
        search(SearchLimits {
            max_premises: 0,
            ..limits
        })
        .is_none()
    );
}

#[test]
#[ignore = "measure the standalone commutativity circuit"]
fn comm_grid_sizes() {
    for (capacity, arity) in [(2, 3), (3, 3), (4, 3), (4, 4)] {
        let (_, syntax) = test_codec(&[], capacity, arity);
        let solver = z3::Tactic::new("sat").solver();
        let source = Tree::record(&syntax, capacity);
        let output = Tree::record(&syntax, capacity);
        source.constrain_comm(&output, &syntax, &solver, &Bool::fresh_const("comm"));
        println!(
            "F={capacity} d={arity}: {} permutation bits, {} subtree cells, {} distinct Boolean AST nodes",
            capacity * syntax.width.pow(2),
            capacity.pow(2),
            boolean_ast_size(&solver)
        );
    }
}
