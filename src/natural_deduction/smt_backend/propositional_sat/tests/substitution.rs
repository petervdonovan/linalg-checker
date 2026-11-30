use super::super::super::tests::typed_quantifier;
use super::*;

fn equal(lhs: Expr<()>, rhs: Expr<()>) -> Expr<()> {
    Expr::new(RawExpr::CmpChain(crate::CmpChain {
        start: lhs,
        assertions: vec![(crate::Cmp::Eq, rhs)],
    }))
}

// Isolate this inference even when the requested result is already a fact.
fn step(c: &ProofContext, goal: &Expr<()>, cap: usize) -> Option<Derivation> {
    let query = SatQuery::build(c, goal, &SurfaceInterpreter, bounds(1, cap, 3, 2)).unwrap();
    query.solver.assert(query.rule(0, Subst));
    let original = query
        .inputs
        .iter()
        .enumerate()
        .filter_map(|(index, input)| {
            (matches!(input.origin, InputOrigin::Context(_)) && input.symmetry_source.is_none())
                .then_some(index)
        });
    for (p, leaf) in original.enumerate() {
        query
            .solver
            .assert(&query.routing.picks(Some((0, p)))[&SourceIndex::Leaf(leaf)]);
    }
    match query.solver.check() {
        SatResult::Sat => Some(query.decode(&query.solver.get_model().unwrap()).unwrap()),
        SatResult::Unsat => None,
        SatResult::Unknown => panic!("indeterminate substitution"),
    }
}

#[test]
fn subsets_agree_with_concrete_reference_and_replay() {
    let (p, q) = (atom("p"), atom("q"));
    let eq = equal(p.clone(), q.clone());
    let source = and(vec![p.clone(), p.clone(), q.clone()]);
    let c = context(&[eq.clone(), source.clone()]);
    let negate = |formula| Expr::new(RawExpr::Monop(crate::Monop::Not, formula));
    let opaque = context(&[eq.clone(), negate(source.clone())]);
    for mask in 0usize..8 {
        let operands = (0..3)
            .map(|i| {
                if mask & (1 << i) == 0 {
                    p.clone()
                } else {
                    q.clone()
                }
            })
            .collect();
        let goal = and(operands);
        let proof = step(&c, &goal, 1);
        let indices: Vec<_> = (0..2)
            .filter(|i| mask & (1 << i) != 0)
            .map(|i| vec![i])
            .collect();
        assert_eq!(proof.is_some(), mask & 4 != 0 && !indices.is_empty());
        // Commutativity can move the single q, and the reversed equality can
        // replace it with p.
        let reachable = mask == 0 || mask & 4 != 0 || mask.count_ones() == 1;
        match run(&opaque, &negate(goal.clone()), bounds(1, 2, 3, 2)) {
            Ok(_) => assert!(reachable),
            Err(SearchError::NoProofWithinBounds(_)) => assert!(!reachable),
            Err(e) => panic!("unexpected error for occurrence mask {mask}: {e}"),
        }
        if let Some(d) = proof {
            assert_eq!(replay(&c, &d.proof, &goal), d.assumptions);
            let NaturalDeductionProof::Subst { paths, .. } = d.proof else {
                panic!()
            };
            assert_eq!(paths, indices);
            for bad in [
                vec![],
                vec![vec![2]],
                vec![vec![0], vec![0]],
                vec![vec![], vec![0]],
            ] {
                assert!(
                    super::super::subst::check_evidence(&c, &eq, &source, &goal, &bad).is_err()
                );
            }
        }
    }
}

#[test]
fn root_identity_direction_and_shape_changes() {
    let (p, q, r) = (atom("p"), atom("q"), atom("r"));
    let complex = implication(q.clone(), r.clone());
    for (lhs, rhs) in [(p.clone(), complex.clone()), (complex.clone(), p.clone())] {
        let eq = equal(lhs.clone(), rhs.clone());
        let c = context(&[eq.clone(), lhs.clone()]);
        let d = step(&c, &rhs, 2).unwrap();
        assert!(
            matches!(d.proof,NaturalDeductionProof::Subst {ref paths,..} if paths == &[Vec::<usize>::new()])
        );
        assert!(step(&c, &rhs, 1).is_none());
        assert!(step(&context(&[eq, rhs]), &lhs, 2).is_none());
    }
    let rhs = and(vec![p.clone(), q.clone()]);
    let c = context(&[equal(p.clone(), rhs.clone()), p.clone()]);
    assert!(step(&c, &and(vec![rhs, q.clone()]), 2).is_none());
    let eq = equal(p.clone(), p.clone());
    assert!(step(&context(&[eq.clone(), q.clone()]), &q, 1).is_none());
    assert!(step(&context(&[eq, p.clone()]), &p, 1).is_some());
    let eq = equal(p.clone(), complex.clone());
    let source = and(vec![p.clone(), complex.clone()]);
    let c = context(&[eq, source]);
    assert!(step(&c, &and(vec![complex.clone(), complex.clone()]), 3).is_some());
    assert!(step(&c, &and(vec![complex, r]), 3).is_none());
}

#[test]
fn scoped_substitution_preserves_binders_and_rewrites_dimensions() {
    let forall = |name, body| typed_quantifier(Finop::Forall, name, TypeExpr::Bool, body);
    let p = atom("p");
    let q = atom("q");
    let eq = equal(p.clone(), q.clone());
    let source = forall("x", and(vec![p.clone(), atom("x")]));
    let c = context(&[eq.clone(), source]);
    assert!(step(&c, &forall("y", and(vec![q.clone(), atom("y")])), 2).is_some());
    assert!(step(&c, &forall("y", and(vec![atom("y"), atom("y")])), 2).is_none());
    let shadow = forall("x", atom("x"));
    assert!(step(&context(&[eq, shadow]), &forall("x", q.clone()), 2).is_none());
    let closed = forall("x", atom("x"));
    let alpha = forall("y", atom("y"));
    assert!(step(&context(&[equal(closed, p.clone()), alpha]), &p, 2).is_some());
    // Keep a checked binder in the context, then introduce a free parameter
    // with the very same written name as the saved binder.
    let mut saved = context(&[]);
    let checked = saved
        .check(&forall("x", and(vec![p.clone(), atom("x")])))
        .unwrap();
    saved.assume(checked, vec![]).unwrap();
    saved.declare_parameter(Variable::new("x"), TypeExpr::Bool);
    let checked = saved.check(&equal(p.clone(), atom("x"))).unwrap();
    saved.assume(checked, vec![]).unwrap();
    let goal = forall("z", and(vec![atom("x"), atom("z")]));
    let (_, d) = find_proof(
        &saved,
        &goal,
        &SurfaceInterpreter,
        bounds(1, 2, 2, 2),
        &Timings::default(),
    )
    .unwrap();
    assert!(
        matches!(d.proof.inference(),NaturalDeductionProof::Subst{paths,..} if paths==&[vec![1,0]])
    );
    let lit = |n| Expr::new(RawExpr::NatLiteral(n));
    let domain = |n, m| {
        typed_quantifier(
            Finop::Forall,
            "A",
            TypeExpr::Matrix(lit(n), lit(m)),
            p.clone(),
        )
    };
    let c = context(&[equal(lit(1), lit(2)), domain(1, 1)]);
    assert!(step(&c, &domain(2, 1), 2).is_some());
    assert!(step(&c, &domain(3, 1), 2).is_none());
}

#[test]
fn synthesis_routes_derived_premises_and_unions_dependencies() {
    let (p, q, r) = (atom("p"), atom("q"), atom("r"));
    let eq = equal(p.clone(), q.clone());
    let mut c = context(&[and(vec![eq, r.clone()]), and(vec![p, r])]);
    let mut limits = bounds(3, 2, 2, 2);
    let (checked, d) =
        find_proof(&c, &q, &SurfaceInterpreter, limits, &Timings::default()).unwrap();
    assert_eq!(replay(&c, &d.proof, &q), d.assumptions);
    assert_eq!(d.assumptions.len(), 2);
    assert!(d.proof.to_tex(&q).contains("subst"));
    limits.max_root_dependencies = Some(1);
    assert!(matches!(
        find_proof(&c, &q, &SurfaceInterpreter, limits, &Timings::default()),
        Err(SearchError::NoProofWithinBounds(_))
    ));
    c.record(checked, vec![], vec![d]).unwrap();
    assert!(
        find_proof(
            &c,
            &q,
            &SurfaceInterpreter,
            bounds(0, 2, 2, 2),
            &Timings::default()
        )
        .is_ok()
    );
}

#[test]
fn both_premises_are_required_and_replayed() {
    let (p, q) = (atom("p"), atom("q"));
    let c = context(&[equal(p.clone(), q.clone()), p]);
    let mut query = SatQuery::build(&c, &q, &SurfaceInterpreter, bounds(1, 1, 2, 2)).unwrap();
    query.solver.assert(query.rule(0, Subst));
    assert_eq!(query.solver.check(), SatResult::Sat);
    let model = query.solver.get_model().unwrap();
    assert_eq!(query.decode(&model).unwrap().assumptions.len(), 2);
    query.slots[0].dependencies[0] = Bool::from_bool(false);
    assert!(matches!(
        query.decode(&model),
        Err(SearchError::InvalidModel(_))
    ));
    assert!(matches!(
        run(&c, &q, bounds(1, 1, 2, 1)),
        Err(SearchError::NoProofWithinBounds(_))
    ));
}
