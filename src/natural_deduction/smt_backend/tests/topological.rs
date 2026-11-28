use super::*;

fn build<'a>(
    context: &'a ProofContext,
    goal: &Expr<()>,
    limits: SearchLimits,
    distinct: bool,
) -> Query<'a> {
    Query::build_with_layouts(
        context,
        goal,
        &SurfaceInterpreter,
        limits,
        "topological",
        true,
        true,
        ProofLayout::Topological { distinct },
    )
    .unwrap()
}

fn pick(query: &Query<'_>, parent: usize, position: usize, source: SourceIndex) {
    query.solver.assert(
        query
            .routing
            .as_ref()
            .unwrap()
            .pick(Some((parent, position)), source),
    );
}

fn commit_slots(query: &Query<'_>, values: &[Datatype]) {
    assert_eq!(query.slots.len(), values.len());
    for (slot, value) in query.slots.iter().zip(values) {
        query.solver.assert(slot.eq(value));
    }
}

fn decode(query: &Query<'_>) -> Derivation {
    assert_eq!(
        query.solver.check(),
        SatResult::Sat,
        "{:?}",
        query.solver.get_reason_unknown()
    );
    query.decode(&query.solver.get_model().unwrap()).unwrap()
}

#[test]
fn topological_root_reuses_a_leaf_at_zero_budget() {
    let p = atom("p");
    let c = context(&[p.clone(), p.clone()]);
    let query = build(&c, &p, quantified_limits(0, 0), false);
    let routing = query.routing.as_ref().unwrap();
    for (i, leaf) in query.leaves.iter().enumerate() {
        let source = SourceIndex::Leaf(i);
        let pick = routing.pick(None, source);
        assert_eq!(
            query.solver.check_assumptions(&[pick.clone()]),
            SatResult::Sat
        );
        let model = query.solver.get_model().unwrap();
        assert_eq!(routing.selected(&model, None).unwrap(), source);
        let d = query.decode(&model).unwrap();
        assert_eq!(d.assumptions, replay(&c, &d.proof, &p));
        assert_eq!(
            d.assumptions,
            leaf.dependencies
                .iter()
                .map(|&index| query.ambient[index])
                .collect(),
        );
    }
}

#[test]
fn topological_shared_premise_keeps_the_root_premise_order() {
    let p = atom("p");
    let disjunction = or(vec![p.clone(), atom("r")]);
    let goal = and(vec![p.clone(), disjunction.clone()]);
    let c = context(&[and(vec![p.clone(), atom("q")])]);
    // Isolate the proof DAG routing in this fixed-model test.
    let query = build(&c, &goal, limits(3, 2), true);
    let operands = query
        .expressions
        .finop_choices(&query.target, Finop::And)
        .unwrap();
    let a = query
        .proofs
        .inference(
            &operands[0].1.simplify(),
            ProofRule::AndElimination,
            &[query.leaves[0].value.clone()],
        )
        .unwrap();
    let b = query
        .proofs
        .inference(
            &operands[1].1.simplify(),
            ProofRule::OrIntroduction,
            std::slice::from_ref(&a),
        )
        .unwrap();
    let root = query
        .proofs
        .inference(
            &query.target,
            ProofRule::AndIntroduction,
            &[a.clone(), b.clone()],
        )
        .unwrap();
    commit_slots(&query, &[root, b, a]);
    pick(&query, 0, 0, SourceIndex::Slot(2));
    pick(&query, 0, 1, SourceIndex::Slot(1));
    pick(&query, 1, 0, SourceIndex::Slot(2));
    pick(&query, 2, 0, SourceIndex::Leaf(0));
    let d = decode(&query);
    assert_eq!(d.assumptions, replay(&c, &d.proof, &goal));
}

#[test]
fn topological_duplicate_records_are_controlled_by_picks_and_distinctness() {
    let c = context(&[]);
    let equality = crate::from_tex::expr(&ratex_parser::parse("2 = 2").unwrap()).unwrap();
    let goal = and(vec![equality.clone(), equality]);
    for (n, distinct, right, expected) in [
        (2, false, 1, SatResult::Sat),
        (3, false, 2, SatResult::Sat),
        (3, true, 2, SatResult::Unsat),
        (3, false, 1, SatResult::Unsat),
    ] {
        let query = build(&c, &goal, limits(n, 2), distinct);
        let operand = query
            .expressions
            .finop_choices(&query.target, Finop::And)
            .unwrap()[0]
            .1
            .simplify();
        let rfl = query
            .proofs
            .inference(&operand, ProofRule::EqualityReflexivity, &[])
            .unwrap();
        let root = query
            .proofs
            .inference(
                &query.target,
                ProofRule::AndIntroduction,
                &[rfl.clone(), rfl.clone()],
            )
            .unwrap();
        let mut values = vec![root, rfl.clone()];
        if n == 3 {
            values.push(rfl);
        }
        commit_slots(&query, &values);
        pick(&query, 0, 0, SourceIndex::Slot(1));
        pick(&query, 0, 1, SourceIndex::Slot(right));
        if expected == SatResult::Sat {
            let d = decode(&query);
            assert_eq!(d.assumptions, replay(&c, &d.proof, &goal));
            let model = query.solver.get_model().unwrap();
            assert_eq!(
                query
                    .routing
                    .as_ref()
                    .unwrap()
                    .selected(&model, Some((0, 1)))
                    .unwrap(),
                SourceIndex::Slot(right),
            );
        } else {
            assert_eq!(query.solver.check(), expected);
        }
    }
}

#[test]
fn topological_universal_owner_can_follow_the_body_inference() {
    let p = atom("p");
    let inner = typed_quantifier(Finop::Exists, "z", TypeExpr::Nat, p.clone());
    let goal = typed_quantifier(Finop::Forall, "x", TypeExpr::Nat, inner);
    let c = context(&[p]);
    let query = build(
        &c,
        &goal,
        SearchLimits {
            max_finop_arity: 0,
            ..quantified_limits(3, 2)
        },
        false,
    );
    let (_, domain, body) = query
        .expressions
        .binder(&query.target, Finop::Forall)
        .unwrap();
    let declaration = query
        .proofs
        .variable_declaration(&query.expressions.nonce(2), &domain.simplify());
    let inner = query
        .proofs
        .inference(
            &body.simplify(),
            ProofRule::ExistentialIntroduction,
            &[query.leaves[0].value.clone(), declaration.clone()],
        )
        .unwrap();
    let root = query
        .proofs
        .inference(
            &query.target,
            ProofRule::UniversalIntroduction,
            &[declaration.clone(), inner.clone()],
        )
        .unwrap();
    commit_slots(&query, &[root, inner, declaration]);
    pick(&query, 0, 0, SourceIndex::Slot(2));
    pick(&query, 0, 1, SourceIndex::Slot(1));
    pick(&query, 1, 0, SourceIndex::Leaf(0));
    pick(&query, 1, 1, SourceIndex::Slot(2));
    let d = decode(&query);
    let NaturalDeductionProof::UniversalIntroduction { discharged, .. } = d.proof else {
        panic!("expected universal introduction");
    };
    assert_eq!(discharged.len(), 1);
    assert_eq!(d.assumptions, c.assumptions.keys().copied().collect());
}

#[test]
fn topological_case_declaration_routes_and_discharges_both_outputs() {
    let goal = typed_quantifier(Finop::Exists, "x", TypeExpr::Nat, atom("p"));
    let c = context(std::slice::from_ref(&goal));
    let query = build(
        &c,
        &goal,
        SearchLimits {
            max_finop_arity: 0,
            max_premises: 3,
            ..quantified_limits(3, 1)
        },
        false,
    );
    let (_, domain, body) = query
        .expressions
        .binder(&query.target, Finop::Exists)
        .unwrap();
    let declaration = query.proofs.case_declaration(
        &body.simplify(),
        &query.expressions.nonce(0),
        &domain.simplify(),
    );
    let branch = query
        .proofs
        .inference(
            &query.target,
            ProofRule::ExistentialIntroduction,
            &[declaration.clone(), declaration.clone()],
        )
        .unwrap();
    let root = query
        .proofs
        .inference(
            &query.target,
            ProofRule::ExistentialElimination,
            &[
                query.leaves[0].value.clone(),
                declaration.clone(),
                branch.clone(),
            ],
        )
        .unwrap();
    commit_slots(&query, &[root, branch, declaration]);
    pick(&query, 0, 0, SourceIndex::Leaf(0));
    pick(&query, 0, 1, SourceIndex::Slot(2));
    pick(&query, 0, 2, SourceIndex::Slot(1));
    pick(&query, 1, 0, SourceIndex::Slot(2));
    pick(&query, 1, 1, SourceIndex::Slot(2));
    let d = decode(&query);
    let NaturalDeductionProof::ExistentialCaseElimination { discharged, .. } = d.proof else {
        panic!("expected existential elimination");
    };
    assert_eq!(discharged.len(), 2);
    assert_eq!(d.assumptions, c.assumptions.keys().copied().collect());
}

#[test]
#[ignore = "paired unhinted proof layout timing"]
fn compare_proof_layout_times() {
    println!("case,layout,formula_slots,result,reason,build_ms,solve_ms");
    let cases = [
        "leaf",
        "inferred_major",
        "inferred_major_short_budget",
        "leaf_witness_shared_body",
        "repeated_compound_witness",
        "shared_conjunct",
        "independent_implications",
    ];
    let selected = std::env::var("LINALG_PROOF_LAYOUT_CASE").ok();
    if let Some(case) = selected.as_deref() {
        assert!(cases.contains(&case), "unknown proof-layout case: {case}");
    }
    for case in cases
        .into_iter()
        .filter(|case| selected.as_deref().is_none_or(|selected| selected == *case))
    {
        for (label, layout) in [
            ("bfs", ProofLayout::Bfs),
            ("topological", ProofLayout::Topological { distinct: false }),
            (
                "topological_distinct",
                ProofLayout::Topological { distinct: true },
            ),
        ] {
            std::thread::spawn(move || {
                let (formula, status, reason, build_ms, solve_ms) =
                    measure_layout(case, true, layout);
                println!(
                    "{case},{label},{formula},{status:?},{reason},{build_ms:.2},{solve_ms:.2}"
                );
            })
            .join()
            .unwrap();
        }
    }
}
