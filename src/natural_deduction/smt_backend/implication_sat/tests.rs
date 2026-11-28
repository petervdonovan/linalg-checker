use super::super::tests::{atom, context, quantified_limits, replay};
use super::tree::implication;
use super::*;
use std::time::Instant;

fn run(c: &ProofContext, goal: &Expr<()>, limits: SearchLimits) -> Result<Derivation, SearchError> {
    let (_, d) = find_proof(c, goal, &SurfaceInterpreter, limits, &Timings::default())?;
    assert_eq!(d.assumptions, replay(c, &d.proof, goal));
    Ok(d)
}

#[test]
fn implication_sat_alignment() {
    let atoms = ["p", "q", "r", "s"].map(Variable::new);
    let left = implication(atom("p"), implication(atom("q"), atom("q")));
    let right = implication(implication(atom("r"), atom("r")), atom("s"));
    let formula = implication(left.clone(), right.clone());
    let solver = z3::Tactic::new("sat").solver();
    let cap = 5;
    let ground = |expr| Tree::ground(expr, &atoms, cap).unwrap().unwrap();
    let (source, edges) = Tree::symbolic(&solver, &Bool::from_bool(true), atoms.len(), cap);
    solver.assert(source.same(&ground(&formula)));
    let a = source.operand(0, &edges, &solver);
    let b = source.operand(1, &edges, &solver);
    assert_eq!(solver.check(), SatResult::Sat);
    assert_eq!(
        solver.check_assumptions(&[a.same(&ground(&left)).not()]),
        SatResult::Unsat
    );
    assert_eq!(
        solver.check_assumptions(&[b.same(&ground(&right)).not()]),
        SatResult::Unsat
    );
    assert!(Tree::ground(&formula, &atoms, cap - 1).unwrap().is_none());
}

#[test]
fn implication_sat_examples_and_limits() {
    let p = atom("p");
    let q = atom("q");
    let r = atom("r");
    let imp = implication;
    let c = context(&[]);
    run(&c, &imp(p.clone(), p.clone()), quantified_limits(1, 1)).unwrap();
    run(
        &c,
        &imp(p.clone(), imp(q.clone(), p.clone())),
        quantified_limits(2, 2),
    )
    .unwrap();
    let fails = |result| assert!(matches!(result, Err(SearchError::NoProofWithinBounds(_))));
    fails(run(&c, &p, quantified_limits(2, 2)));
    fails(run(&c, &imp(p.clone(), p.clone()), quantified_limits(1, 0)));
    let c = context(&[
        imp(p.clone(), q.clone()),
        imp(q.clone(), r.clone()),
        p.clone(),
    ]);
    run(&c, &r, quantified_limits(2, 1)).unwrap();
    fails(run(&c, &r, quantified_limits(1, 1)));
    let mut limits = quantified_limits(2, 1);
    limits.max_premises = 1;
    fails(run(&c, &r, limits));
    limits.max_premises = 2;
    limits.max_root_dependencies = Some(2);
    fails(run(&c, &r, limits));
    let compound = imp(p.clone(), q.clone());
    let c = context(&[compound.clone(), imp(compound, r.clone())]);
    run(&c, &r, quantified_limits(1, 2)).unwrap();
    assert!(matches!(
        run(&c, &super::super::tests::and(vec![p, q]), limits),
        Err(SearchError::Encoding(smt_dt::Error::Unsupported(_)))
    ));
}

#[test]
fn implication_sat_boolean_assertions_and_provenance() {
    let p = atom("p");
    let c = context(&[p.clone(), p.clone()]);
    let q = SatQuery::build(&c, &p, &SurfaceInterpreter, quantified_limits(0, 0)).unwrap();
    for i in 0..2 {
        let pick = &q.routing.picks(None)[&SourceIndex::Leaf(i)];
        assert_eq!(
            q.solver.check_assumptions(std::slice::from_ref(pick)),
            SatResult::Sat
        );
        let d = q.decode(&q.solver.get_model().unwrap()).unwrap();
        assert_eq!(d.assumptions, replay(&c, &d.proof, &p));
        assert_eq!(
            d.assumptions,
            q.inputs[i]
                .dependencies
                .iter()
                .map(|&a| q.ambient[a])
                .collect()
        );
    }
    let q = SatQuery::build(
        &c,
        &implication(p.clone(), p),
        &SurfaceInterpreter,
        quantified_limits(2, 2),
    )
    .unwrap();
    let mut pending = q.solver.get_assertions();
    let mut seen = std::collections::HashSet::new();
    while let Some(node) = pending.pop() {
        if !seen.insert(node.clone()) {
            continue;
        }
        use z3::DeclKind;
        match node.decl().kind() {
            DeclKind::Uninterpreted => assert_eq!(node.num_children(), 0),
            DeclKind::True
            | DeclKind::False
            | DeclKind::And
            | DeclKind::Or
            | DeclKind::Not
            | DeclKind::Eq
            | DeclKind::Ite
            | DeclKind::Implies
            | DeclKind::Iff => (),
            op => panic!("non-propositional operation {op:?}"),
        }
        pending.extend(
            node.children()
                .into_iter()
                .map(|child| child.as_bool().expect("non-Boolean operand")),
        );
    }
}

// Restrict the reference's intermediate expressions too. Each choice below
// denotes an atom or an implication over previously defined terms. Any tree
// within the occurrence budget can be ordered bottom-up in this many rows.
fn reference<'a>(
    c: &'a ProofContext,
    goal: &Expr<()>,
    limits: SearchLimits,
) -> Result<Query<'a>, SearchError> {
    let mut q = Query::build_with_layouts(
        c,
        goal,
        &SurfaceInterpreter,
        limits,
        "imp_ref",
        true,
        true,
        ProofLayout::Topological { distinct: false },
    )?;
    let mut variables: Vec<_> = c
        .types
        .types
        .iter()
        .filter(|(_, ty)| **ty == TypeExpr::Bool)
        .map(|(variable, _)| variable)
        .collect();
    variables.sort();
    let atoms = variables
        .into_iter()
        .map(|variable| {
            q.expressions
                .encode(&Expr::<()>::new(RawExpr::Variable(variable.clone())))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let constrain = |formula: &Datatype| {
        let mut choices = atoms.clone();
        for _ in 0..limits.expressions.unwrap().formula {
            let child = || {
                let v = Datatype::fresh_const("ref_child", &q.expressions.sort().sort);
                q.solver.assert(Bool::or(
                    &choices.iter().map(|c| v.eq(c)).collect::<Vec<_>>(),
                ));
                v
            };
            choices.push(q.expressions.implication(&child(), &child()).unwrap());
        }
        q.solver.assert(Bool::or(
            &choices.iter().map(|c| formula.eq(c)).collect::<Vec<_>>(),
        ));
    };
    for slot in &q.slots {
        q.solver.assert(Bool::or(&[
            q.proofs.is_unused(slot)?,
            q.proofs
                .applies_rule(slot, ProofRule::ImplicationIntroduction)?,
            q.proofs
                .applies_rule(slot, ProofRule::ImplicationElimination)?,
        ]));
        constrain(&q.proofs.conclusion(slot)?);
    }
    for leaf in q.leaves.iter().filter(|leaf| leaf.premise.is_none()) {
        constrain(&q.proofs.conclusion(&leaf.value)?);
    }
    Ok(q)
}

#[test]
fn implication_sat_differential() {
    let p = atom("p");
    let q = atom("q");
    let atoms = [p.clone(), q.clone()];
    let mut goals = atoms.to_vec();
    for antecedent in &atoms {
        for consequent in &atoms {
            goals.push(implication(antecedent.clone(), consequent.clone()));
        }
    }
    for facts in [
        vec![],
        vec![p.clone()],
        vec![p.clone(), implication(p.clone(), q.clone())],
    ] {
        let c = context(&facts);
        for goal in &goals {
            for n in 0..=2 {
                let limits = quantified_limits(n, 1);
                let baseline = reference(&c, goal, limits).unwrap();
                let status = baseline.solver.check();
                if status == SatResult::Sat {
                    let d = baseline
                        .decode(&baseline.solver.get_model().unwrap())
                        .unwrap();
                    assert_eq!(d.assumptions, replay(&c, &d.proof, goal));
                }
                let actual = match run(&c, goal, limits) {
                    Ok(_) => SatResult::Sat,
                    Err(SearchError::NoProofWithinBounds(_)) => SatResult::Unsat,
                    Err(e) => panic!("{e}"),
                };
                assert_eq!(actual, status, "facts={facts:?}, goal={goal:?}, slots={n}");
            }
        }
    }
}

#[test]
#[ignore = "paired implication-only query timings"]
fn compare_implication_sat_times() {
    let p = atom("p");
    let q = atom("q");
    let r = atom("r");
    let c = context(&[
        p.clone(),
        implication(p, q.clone()),
        implication(q, r.clone()),
    ]);
    println!("solver,slots,result,build_ms,solve_ms,replay_ms");
    for n in [1, 2] {
        let limits = quantified_limits(n, 1);
        for use_sat in [false, true] {
            let start = Instant::now();
            let measure =
                |solver: &Solver,
                 decode: &dyn Fn(&z3::Model) -> Result<Derivation, SearchError>| {
                    let built = Instant::now();
                    let status = solver.check();
                    let solved = Instant::now();
                    assert_eq!(
                        status,
                        if n == 1 {
                            SatResult::Unsat
                        } else {
                            SatResult::Sat
                        }
                    );
                    if status == SatResult::Sat {
                        let d = decode(&solver.get_model().unwrap()).unwrap();
                        assert_eq!(d.assumptions, replay(&c, &d.proof, &r));
                    }
                    (built, solved, status, solved.elapsed())
                };
            let (built, solved, status, replay_time) = if use_sat {
                let query = SatQuery::build(&c, &r, &SurfaceInterpreter, limits).unwrap();
                measure(&query.solver, &|model| query.decode(model))
            } else {
                let query = reference(&c, &r, limits).unwrap();
                measure(&query.solver, &|model| query.decode(model))
            };
            let ms = |d: std::time::Duration| d.as_secs_f64() * 1000.;
            println!(
                "{},{n},{status:?},{:.2},{:.2},{:.2}",
                if use_sat { "sat" } else { "qf_dt" },
                ms(built - start),
                ms(solved - built),
                ms(replay_time)
            );
        }
    }
}
