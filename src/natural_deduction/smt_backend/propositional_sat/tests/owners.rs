use super::super::super::tests::typed_quantifier;
use super::*;

fn equal(left: Expr<()>, right: Expr<()>) -> Expr<()> {
    Expr::new(RawExpr::CmpChain(crate::CmpChain {
        start: left,
        assertions: vec![(crate::Cmp::Eq, right)],
    }))
}
fn owner_fixture(exists: bool) -> (ProofContext, Expr<()>, SearchLimits) {
    let eq = equal(atom("n"), atom("n"));
    let p = atom("p");
    if exists {
        let major = typed_quantifier(Finop::Exists, "n", TypeExpr::Nat, and(vec![p.clone(), eq]));
        (context(&[major]), p, bounds(3, 3, 2, 3))
    } else {
        let goal = typed_quantifier(
            Finop::Forall,
            "n",
            TypeExpr::Nat,
            implication(eq.clone(), eq),
        );
        (context(&[]), goal, bounds(3, 4, 2, 2))
    }
}

#[test]
fn eigenvariable_rules_nonvacuous() {
    for exists in [false, true] {
        let (c, goal, limits) = owner_fixture(exists);
        let (_, d) =
            find_proof(&c, &goal, &SurfaceInterpreter, limits, &Timings::default()).unwrap();
        if exists {
            let NaturalDeductionProof::ExistentialCaseElimination {
                witness_type,
                discharged,
                case,
                ..
            } = d.proof
            else {
                panic!("expected existential case")
            };
            assert_eq!(witness_type, TypeExpr::Nat);
            assert_eq!(discharged.len(), 1);
            assert!(
                matches!(case,ProofInput::Local{proof,..} if matches!(*proof,NaturalDeductionProof::ConjunctionElimination{..}))
            );
        } else {
            let NaturalDeductionProof::UniversalIntroduction { premise, .. } = d.proof else {
                panic!("expected universal introduction")
            };
            assert!(
                matches!(premise,ProofInput::Local{proof,..} if matches!(*proof,NaturalDeductionProof::ImplicationIntroduction{..}))
            );
        }
        assert!(matches!(
            find_proof(
                &c,
                &goal,
                &SurfaceInterpreter,
                SearchLimits {
                    max_rule_slots: 2,
                    ..limits
                },
                &Timings::default()
            ),
            Err(SearchError::NoProofWithinBounds(_))
        ));
    }
}

#[test]
fn two_bit_literals_including_ineligible_sources() {
    for n in [0, 1, 2, 3, 4, u64::MAX] {
        let literal = Expr::new(RawExpr::NatLiteral(n));
        let formula = equal(literal.clone(), literal);
        let c = context(std::slice::from_ref(&formula));
        let result = find_proof(
            &c,
            &formula,
            &SurfaceInterpreter,
            bounds(0, 1, 0, 0),
            &Timings::default(),
        );
        if n <= 3 {
            assert!(result.is_ok());
        } else {
            assert!(matches!(
                result,
                Err(SearchError::Encoding(smt_dt::Error::Unsupported(_)))
            ));
            let c = context(&[atom("p"), formula]);
            assert!(matches!(
                find_proof(
                    &c,
                    &atom("p"),
                    &SurfaceInterpreter,
                    bounds(0, 0, 0, 0),
                    &Timings::default()
                ),
                Err(SearchError::Encoding(smt_dt::Error::Unsupported(_)))
            ));
        }
    }
}

#[test]
fn full_constructor_roundtrip() {
    let mut c = ExprDatatype::scoped("constructor_roundtrip", 2);
    c.encode(&atom("p")).unwrap();
    c.encode(&Expr::<()>::new(RawExpr::ImplicitDimension(
        ImplicitDimension::fresh(),
    )))
    .unwrap();
    c.register_nonces(2);
    let cap = 4;
    let s = Syntax::new(&c, cap, 2);
    let solver = z3::Tactic::new("sat").solver();
    let mut lists = vec![
        s.leaves
            .iter()
            .find(|(k, _)| *k == Kind::List(0))
            .unwrap()
            .1
            .clone(),
    ];
    for n in 1..=cap {
        let tag = s
            .heads
            .iter()
            .position(|h| h.kind == Kind::List(n))
            .unwrap();
        lists.push(
            s.assemble(&c, tag, &[c.literal(3), lists[n - 1].clone()])
                .unwrap(),
        );
    }
    for kind in [Kind::Expr, Kind::Type] {
        let (symbol, ..) = Tree::symbolic(&solver, &Bool::from_bool(true), &s, cap + 1, kind);
        for (tag, h) in s.heads.iter().enumerate().filter(|(_, h)| h.kind == kind) {
            let args = h
                .fields
                .iter()
                .map(|k| match k {
                    Kind::List(n) => lists[*n].clone(),
                    Kind::Expr => c.literal(2),
                    Kind::Type => c.encode_type(&TypeExpr::<()>::Nat).unwrap(),
                })
                .collect::<Vec<_>>();
            let concrete = s.assemble(&c, tag, &args).unwrap();
            let ground = Tree::ground(&concrete, &c, &s, cap + 1).unwrap().unwrap();
            assert_eq!(
                solver.check_assumptions(&[symbol.same(&ground)]),
                SatResult::Sat,
                "{}",
                h.name
            );
            assert_eq!(
                symbol.read(&solver.get_model().unwrap(), &s, &c).unwrap(),
                concrete
            );
        }
        for (k, value) in &s.leaves {
            if *k != kind || s.bound.clone().any(|idx| s.leaves[idx].1 == *value) {
                continue;
            }
            let ground = Tree::ground(value, &c, &s, cap + 1).unwrap().unwrap();
            assert_eq!(
                solver.check_assumptions(&[symbol.same(&ground)]),
                SatResult::Sat
            );
            assert_eq!(
                symbol.read(&solver.get_model().unwrap(), &s, &c).unwrap(),
                *value
            );
        }
    }
}

#[test]
fn dependent_nested_opening_agrees_with_host() {
    let c = context(&[]);
    let nested = typed_quantifier(
        Finop::Forall,
        "A",
        TypeExpr::Matrix(atom("n"), atom("n")),
        equal(atom("A"), atom("A")),
    );
    let outer = typed_quantifier(Finop::Forall, "n", TypeExpr::Nat, nested);
    let mut codec = ExprDatatype::scoped("dependent_sat", 2);
    let value = codec
        .encode_checked(c.check(&outer).unwrap().analyzed())
        .unwrap();
    codec.register_nonces(2);
    let s = Syntax::new(&codec, 4, 2);
    let solver = z3::Tactic::new("sat").solver();
    let (tree, edges) = Tree::symbolic(&solver, &Bool::from_bool(true), &s, 4, Kind::Expr);
    solver.assert(tree.same(&Tree::ground(&value, &codec, &s, 4).unwrap().unwrap()));
    let opened = tree.opened_body(
        &s,
        &edges,
        &[Bool::from_bool(false), Bool::from_bool(true)],
        &solver,
    );
    assert_eq!(solver.check(), SatResult::Sat);
    let output = opened
        .read(&solver.get_model().unwrap(), &s, &codec)
        .unwrap();
    let (_, _, body) = codec.binder(&value, Finop::Forall).unwrap();
    assert!(
        codec
            .replay_matches(&body.simplify(), &codec.nonce(1), &output)
            .unwrap()
    );
    let check = Tree::ground(&output, &codec, &s, 4).unwrap().unwrap();
    assert_eq!(
        solver.check_assumptions(&[opened.same(&check).not()]),
        SatResult::Unsat
    );
    assert_eq!(
        solver.check_assumptions(&[opened.occurs(&s, 1).not()]),
        SatResult::Unsat
    );
    assert_eq!(
        solver.check_assumptions(&[opened.occurs(&s, 0)]),
        SatResult::Unsat
    );
}

#[test]
fn declaration_type_budget_and_wrong_edges() {
    let dim = Expr::new(RawExpr::NatLiteral(2));
    let p = atom("p");
    let goal = typed_quantifier(
        Finop::Forall,
        "m",
        TypeExpr::Matrix(dim.clone(), dim),
        p.clone(),
    );
    let c = context(&[p]);
    let mut limits = bounds(2, 2, 0, 2);
    limits.expressions.as_mut().unwrap().term = 0;
    let q = SatQuery::build(&c, &goal, &SurfaceInterpreter, limits).unwrap();
    assert_eq!(q.solver.check(), SatResult::Sat);
    q.decode(&q.solver.get_model().unwrap()).unwrap();
    for bit in [
        &q.slots[0].case,
        &q.slots[0].variable,
        &q.slots[1].case,
        &q.routing.picks(Some((0, 1)))[&SourceIndex::Slot(1)],
    ] {
        assert_eq!(
            q.solver.check_assumptions(std::slice::from_ref(bit)),
            SatResult::Unsat
        );
    }
    let nat = q
        .syntax
        .leaves
        .iter()
        .find(|(_, v)| v.decl().name().ends_with(".NatType"))
        .unwrap();
    let wrong = Tree::ground(&nat.1, &q.codec, &q.syntax, 1)
        .unwrap()
        .unwrap();
    assert_eq!(
        q.solver.check_assumptions(&[q.slots[1].ty.same(&wrong)]),
        SatResult::Unsat
    );
    limits.expressions.as_mut().unwrap().ty = 0;
    assert!(matches!(
        find_proof(&c, &goal, &SurfaceInterpreter, limits, &Timings::default()),
        Err(SearchError::NoProofWithinBounds(_))
    ));
}

#[test]
fn owner_clause_rejects_case_dependent_major_and_escaping_nonce() {
    // Isolate the rule equations so both forbidden major bits and retained judgment
    // bits can be exercised even without an ordinary judgment-consuming rule.
    let (c, goal, limits) = owner_fixture(true);
    let mut q = SatQuery::build(&c, &goal, &SurfaceInterpreter, limits).unwrap();
    q.solver = z3::Tactic::new("sat").solver();
    let cap = limits.expressions.unwrap().formula;
    let major = Tree::record(&q.syntax, cap);
    let domain = Tree::record(&q.syntax, cap);
    let deps = (0..3)
        .map(|_| {
            (0..q.assumptions.len())
                .map(|_| Bool::fresh_const("input_dependency"))
                .collect()
        })
        .collect::<Vec<_>>();
    let tag = q.rule(0, ExistentialElimination);
    q.owner_constraints(0, ExistentialElimination, tag, &domain, &major, &deps);
    q.solver.assert(tag);
    let declaration = 2;
    q.solver
        .assert(q.owns(0, declaration, ExistentialElimination));
    q.solver.assert(q.owns(0, 1, ExistentialElimination).not());
    assert_eq!(q.solver.check(), SatResult::Sat);
    let start = q.declaration_start + 2 * declaration;
    for bit in &deps[0][start..start + 2] {
        assert_eq!(
            q.solver.check_assumptions(std::slice::from_ref(bit)),
            SatResult::Unsat
        );
    }
    for tree in [&major, &q.slots[0].output] {
        assert_eq!(
            q.solver.check_assumptions(&[tree.occurs(&q.syntax, 0)]),
            SatResult::Unsat
        );
    }
    let other = q.declaration_start + 3;
    assert_eq!(
        q.solver
            .check_assumptions(&[deps[2][other].clone(), q.slots[1].ty.occurs(&q.syntax, 0)]),
        SatResult::Unsat
    );
    assert_eq!(
        q.solver.check_assumptions(&[
            deps[2][other].clone(),
            q.slots[1].ty.occurs(&q.syntax, 0).not()
        ]),
        SatResult::Sat
    );
}

#[test]
fn eigenvariable_differential() {
    for exists in [false, true] {
        let p = atom("p");
        let (c, goal) = if exists {
            (
                context(&[typed_quantifier(
                    Finop::Exists,
                    "x",
                    TypeExpr::Nat,
                    p.clone(),
                )]),
                p,
            )
        } else {
            (
                context(std::slice::from_ref(&p)),
                typed_quantifier(Finop::Forall, "x", TypeExpr::Nat, p),
            )
        };
        for slots in [1, 2] {
            let limits = bounds(slots, 1, 0, if exists { 3 } else { 2 });
            let old = reference_rules(&c, &goal, limits, true).unwrap();
            let new = SatQuery::build(&c, &goal, &SurfaceInterpreter, limits).unwrap();
            // Compare the two encodings of the owner rule itself. At this
            // budget any such proof has the owner at the root and a leaf branch.
            let rule = if exists {
                ExistentialElimination
            } else {
                UniversalIntroduction
            };
            old.solver
                .assert(old.proofs.applies_rule(&old.root, rule).unwrap());
            new.solver.assert(new.rule(0, rule));
            if slots == 2 {
                let decl_pos = usize::from(exists);
                old.solver.assert(
                    old.routing
                        .as_ref()
                        .unwrap()
                        .pick(Some((0, decl_pos)), SourceIndex::Slot(1)),
                );
                new.solver
                    .assert(&new.routing.picks(Some((0, decl_pos)))[&SourceIndex::Slot(1)]);
                for (p, source) in if exists {
                    vec![(0, SourceIndex::Leaf(0)), (2, SourceIndex::Slot(1))]
                } else {
                    vec![(1, SourceIndex::Leaf(0))]
                } {
                    old.solver
                        .assert(old.routing.as_ref().unwrap().pick(Some((0, p)), source));
                    new.solver.assert(&new.routing.picks(Some((0, p)))[&source]);
                }
            }
            let expected = if slots == 1 {
                SatResult::Unsat
            } else {
                SatResult::Sat
            };
            assert_eq!(new.solver.check(), expected);
            assert_eq!(
                old.solver.check(),
                expected,
                "exists={exists} slots={slots}"
            );
            if slots == 2 {
                let expected = old.decode(&old.solver.get_model().unwrap()).unwrap();
                let actual = new.decode(&new.solver.get_model().unwrap()).unwrap();
                assert_eq!(expected.assumptions, actual.assumptions);
            }
        }
    }
}

#[test]
#[ignore = "paired unhinted eigenvariable timings"]
fn compare_eigenvariable_sat_times() {
    println!("rule,solver,proof_slots,formula_slots,status,build_ms,solve_ms,replay_ms");
    for exists in [false, true] {
        let (c, goal, limits) = owner_fixture(exists);
        for n in [2, 3] {
            for sat in [true, false] {
                let mut limits = SearchLimits {
                    max_rule_slots: n,
                    ..limits
                };
                if exists && !sat {
                    limits.expressions.as_mut().unwrap().formula += 2;
                } // two conjunction list cells
                let start = Instant::now();
                let measure=|solver:&Solver,decode:&dyn Fn(&z3::Model)->Result<Derivation,SearchError>|{
                let built=Instant::now();
                let status=solver.check();
                let solved=Instant::now();
                if status==SatResult::Sat{decode(&solver.get_model().unwrap()).unwrap();}
                let millis=|d:std::time::Duration|d.as_secs_f64()*1000.;
                println!("{},{},{n},{},{status:?},{:.2},{:.2},{:.2}",if exists{"exists_elim"}else{"forall_intro"},if sat{"SAT"}else{"QF_DT"},limits.expressions.unwrap().formula,millis(built-start),millis(solved-built),millis(solved.elapsed()));
                if status==SatResult::Unknown{println!("solver diagnostic: {:?}",solver.get_reason_unknown());}else{
                    assert_eq!(status,if n==3{SatResult::Sat}else{SatResult::Unsat});
                }
            };
                if sat {
                    let query = SatQuery::build(&c, &goal, &SurfaceInterpreter, limits).unwrap();
                    measure(&query.solver, &|m| query.decode(m));
                } else {
                    let query = reference_rules(&c, &goal, limits, true).unwrap();
                    measure(&query.solver, &|m| query.decode(m));
                }
            }
        }
    }
}

#[test]
fn restricted_binder_and_shadowing() {
    let c = context(&[]);
    let relation = equal(atom("n"), atom("n"));
    let mut restricted = typed_quantifier(Finop::Forall, "n", TypeExpr::Nat, relation.clone());
    let RawExpr::Finop(_, fields) = &mut restricted.get_mut().unwrap().raw else {
        unreachable!()
    };
    fields.insert(1, relation.clone());
    let (_, proof) = find_proof(
        &c,
        &restricted,
        &SurfaceInterpreter,
        bounds(3, 4, 1, 2),
        &Timings::default(),
    )
    .unwrap();
    assert!(matches!(
        proof.proof,
        NaturalDeductionProof::UniversalIntroduction { .. }
    ));
    let inner = typed_quantifier(Finop::Forall, "n", TypeExpr::Nat, relation);
    let shadowed = typed_quantifier(Finop::Forall, "n", TypeExpr::Nat, inner.clone());
    let c = context(std::slice::from_ref(&inner));
    assert!(matches!(
        find_proof(
            &c,
            &shadowed,
            &SurfaceInterpreter,
            bounds(2, 3, 1, 2),
            &Timings::default()
        ),
        Err(SearchError::InvalidConclusion(_))
    ));
    let outer = typed_quantifier(Finop::Forall, "k", TypeExpr::Nat, inner);
    let (_, d) = find_proof(
        &c,
        &outer,
        &SurfaceInterpreter,
        bounds(2, 3, 1, 2),
        &Timings::default(),
    )
    .unwrap();
    assert!(matches!(
        d.proof,
        NaturalDeductionProof::UniversalIntroduction { .. }
    ));
}

#[test]
fn distinct_owners_cannot_share_a_declaration() {
    let (c, goal, limits) = owner_fixture(false);
    let mut q = SatQuery::build(&c, &goal, &SurfaceInterpreter, limits).unwrap();
    q.solver = z3::Tactic::new("sat").solver();
    q.ownership();
    let owner0 = q.owns(0, 2, UniversalIntroduction);
    let owner1 = q.owns(1, 2, UniversalIntroduction);
    assert_eq!(
        q.solver.check_assumptions(std::slice::from_ref(&owner0)),
        SatResult::Sat
    );
    assert_eq!(
        q.solver.check_assumptions(&[owner0, owner1]),
        SatResult::Unsat
    );
}
