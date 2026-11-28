use super::super::tests::{atom, context, quantified_limits, replay};
use super::tree::implication;
use super::*;
use std::time::Instant;

fn run(c: &ProofContext, goal: &Expr<()>, limits: SearchLimits) -> Result<Derivation, SearchError> {
    let (_, d) = find_proof(c, goal, &SurfaceInterpreter, limits, &Timings::default())?;
    assert_eq!(d.assumptions, replay(c, &d.proof, goal));
    Ok(d)
}

fn test_codec(vars: &[Variable], cap: usize, arity: usize) -> (ExprDatatype, Syntax) {
    let mut codec = ExprDatatype::scoped("tree_test", arity);
    for v in vars {
        codec
            .encode(&Expr::<()>::new(RawExpr::Variable(v.clone())))
            .unwrap();
    }
    let syntax = Syntax::new(&codec, cap, 0);
    (codec, syntax)
}
#[test]
fn implication_sat_alignment() {
    let atoms = ["p", "q", "r", "s"].map(Variable::new);
    let left = implication(atom("p"), implication(atom("q"), atom("q")));
    let right = implication(implication(atom("r"), atom("r")), atom("s"));
    let formula = implication(left.clone(), right.clone());
    let solver = z3::Tactic::new("sat").solver();
    let cap = 5;
    let (mut codec, syntax) = test_codec(&atoms, cap, 3);
    let mut ground = |expr: &Expr<()>| {
        let v = codec.encode(expr).unwrap();
        Tree::ground(&v, &codec, &syntax, cap).unwrap().unwrap()
    };
    let (source, edges) = Tree::symbolic(&solver, &Bool::from_bool(true), &syntax, cap, Kind::Expr);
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
    assert!(
        Tree::ground(&codec.encode(&formula).unwrap(), &codec, &syntax, cap - 1)
            .unwrap()
            .is_none()
    );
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
        run(
            &c,
            &Expr::new(RawExpr::CmpChain(crate::CmpChain {
                start: Expr::new(RawExpr::NatLiteral(4)),
                assertions: vec![(crate::Cmp::Eq, Expr::new(RawExpr::NatLiteral(4)))]
            })),
            limits
        ),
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

// All ordered argument lists with a given total number of connective occurrences.
fn tuples(by_size: &[Vec<Datatype>], length: usize, size: usize) -> Vec<Vec<Datatype>> {
    if length == 0 {
        return if size == 0 { vec![vec![]] } else { vec![] };
    }
    let mut lists = Vec::new();
    for head_size in 0..=size {
        for tail in tuples(by_size, length - 1, size - head_size) {
            for head in &by_size[head_size] {
                lists.push(
                    std::iter::once(head.clone())
                        .chain(tail.iter().cloned())
                        .collect(),
                );
            }
        }
    }
    lists
}

fn native_reference<'a>(
    c: &'a ProofContext,
    goal: &Expr<()>,
    limits: SearchLimits,
) -> Result<Query<'a>, SearchError> {
    reference_rules(c, goal, limits, false)
}
fn reference_rules<'a>(
    c: &'a ProofContext,
    goal: &Expr<()>,
    limits: SearchLimits,
    owners: bool,
) -> Result<Query<'a>, SearchError> {
    let query = Query::build_with_layouts(
        c,
        goal,
        &SurfaceInterpreter,
        limits,
        "prop_ref",
        true,
        true,
        ProofLayout::Topological { distinct: false },
    )?;
    for slot in &query.slots {
        let mut choices = vec![query.proofs.is_unused(slot)?];
        if owners {
            choices.extend([
                query.proofs.is_variable_declaration(slot)?,
                query.proofs.is_case_declaration(slot)?,
            ]);
        }
        for rule in RULES {
            if !owners
                && !matches!(
                    rule,
                    ImplicationIntroduction
                        | ImplicationElimination
                        | AndIntroduction
                        | AndElimination
                        | OrIntroduction
                        | OrElimination
                )
            {
                continue;
            }
            choices.push(query.proofs.applies_rule(slot, rule)?);
        }
        query.solver.assert(Bool::or(&choices));
    }
    Ok(query)
}

fn reference<'a>(
    c: &'a ProofContext,
    goal: &Expr<()>,
    limits: SearchLimits,
) -> Result<Query<'a>, SearchError> {
    let cap = limits.expressions.unwrap().formula;
    let mut native = limits;
    // The explicit finite domain below supplies the full occurrence bound for
    // this propositional oracle. Its unused quantifier branches would only add
    // unconstrained selectors and model-search work.
    native.expressions = None;
    let mut q = native_reference(c, goal, native)?;
    let mut variables: Vec<_> = c
        .types
        .types
        .iter()
        .filter(|(_, ty)| **ty == TypeExpr::Bool)
        .map(|(v, _)| v.clone())
        .collect();
    variables.sort();
    let mut by_size = vec![
        variables
            .iter()
            .map(|v| {
                q.expressions
                    .encode(&Expr::<()>::new(RawExpr::Variable(v.clone())))
            })
            .collect::<Result<Vec<_>, _>>()?,
    ];
    for size in 1..=cap {
        let mut values = Vec::new();
        for args in tuples(&by_size, 2, size - 1) {
            values.push(q.expressions.implication(&args[0], &args[1])?);
        }
        for len in 0..=limits.max_finop_arity {
            for args in tuples(&by_size, len, size - 1) {
                for op in [Finop::And, Finop::Or] {
                    values.push(q.expressions.finite(op, &args)?);
                }
            }
        }
        by_size.push(values);
    }
    let member = |formula: &Datatype| {
        Bool::or(
            &by_size
                .iter()
                .flatten()
                .map(|v| formula.eq(v))
                .collect::<Vec<_>>(),
        )
    };
    q.solver.assert(member(&q.target));
    for slot in &q.slots {
        q.solver.assert(
            q.proofs
                .is_unused(slot)?
                .not()
                .implies(member(&q.proofs.conclusion(slot)?)),
        );
    }
    for (k, leaf) in q.leaves.iter().enumerate() {
        let allowed = member(&q.proofs.conclusion(&leaf.value)?);
        // Oversized context leaves can be present in the context but never selected.
        for position in std::iter::once(None).chain(
            (0..q.slots.len()).flat_map(|i| (0..limits.max_premises).map(move |p| Some((i, p)))),
        ) {
            q.solver.assert(
                q.routing.as_ref().unwrap().picks(position)[&SourceIndex::Leaf(k)]
                    .implies(&allowed),
            );
        }
    }
    Ok(q)
}
fn propositional_query<'a>(
    c: &'a ProofContext,
    goal: &Expr<()>,
    limits: SearchLimits,
) -> Result<SatQuery<'a>, SearchError> {
    let mut q = SatQuery::build(c, goal, &SurfaceInterpreter, limits)?;
    let variables = c
        .types
        .types
        .iter()
        .filter(|(_, ty)| **ty == TypeExpr::Bool)
        .map(|(v, _)| {
            q.codec
                .encode(&Expr::<()>::new(RawExpr::Variable(v.clone())))
        })
        .collect::<Result<Vec<_>, _>>()?;
    for (i, slot) in q.slots.iter().enumerate() {
        for rule in [
            UniversalIntroduction,
            ExistentialElimination,
            UniversalElimination,
            ExistentialIntroduction,
            EqualityReflexivity,
        ] {
            q.solver.assert(q.rule(i, rule).not());
        }
        slot.output
            .restrict_propositional(&q.solver, &q.syntax, &variables);
    }
    for temp in q.inputs.iter().filter(|input| input.premise.is_none()) {
        temp.formula
            .as_ref()
            .unwrap()
            .restrict_propositional(&q.solver, &q.syntax, &variables);
    }
    Ok(q)
}
fn compare(c: &ProofContext, goal: &Expr<()>, limits: SearchLimits) {
    let status = match reference(c, goal, limits) {
        Ok(baseline) => {
            let status = baseline.solver.check();
            if status == SatResult::Sat {
                let d = baseline
                    .decode(&baseline.solver.get_model().unwrap())
                    .unwrap();
                assert_eq!(d.assumptions, replay(c, &d.proof, goal));
            }
            status
        }
        Err(SearchError::NoProofWithinBounds(_)) => SatResult::Unsat,
        Err(e) => panic!("{e}"),
    };
    let actual = match propositional_query(c, goal, limits) {
        Ok(q) => {
            let status = q.solver.check();
            if status == SatResult::Sat {
                let d = q.decode(&q.solver.get_model().unwrap()).unwrap();
                assert_eq!(replay(c, &d.proof, goal), d.assumptions);
            }
            status
        }
        Err(SearchError::NoProofWithinBounds(_)) => SatResult::Unsat,
        Err(e) => panic!("{e}"),
    };
    assert_eq!(actual, status, "goal={goal:?}, limits={limits:?}");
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
                let limits = SearchLimits {
                    max_finop_arity: 0,
                    ..quantified_limits(n, 1)
                };
                compare(&c, goal, limits);
            }
        }
    }
}

#[test]
fn differential_direct_connectives() {
    let p = atom("p");
    let q = atom("q");
    for make in [and, or] {
        for args in [
            vec![],
            vec![p.clone()],
            vec![p.clone(), q.clone()],
            vec![q.clone(), q.clone()],
        ] {
            let value = make(args);
            for slots in 0..=1 {
                let limits = bounds(slots, 1, 2, 3);
                compare(&context(&[p.clone(), q.clone()]), &value, limits);
                compare(&context(std::slice::from_ref(&value)), &q, limits);
            }
        }
    }
    // Large concrete leaves can remain available in the reference's physical
    // storage while exceeding the direct budget.
    let large = and(vec![and(vec![]), p.clone()]);
    compare(&context(&[large]), &p, bounds(1, 1, 2, 1));
}

#[test]
#[ignore = "paired propositional query timings"]
fn compare_propositional_sat_times() {
    let p = atom("p");
    let q = atom("q");
    let r = atom("r");
    let s = atom("s");
    let chain = vec![
        p.clone(),
        implication(p.clone(), q.clone()),
        implication(q.clone(), r.clone()),
    ];
    let shared = vec![p.clone(), implication(p.clone(), q.clone())];
    let case = vec![or(vec![p.clone(), p.clone()])];
    let fixtures = [
        (
            "chained",
            chain.clone(),
            r.clone(),
            bounds(2, 1, 2, 2),
            1,
            true,
        ),
        (
            "chained_short",
            chain,
            r.clone(),
            bounds(1, 1, 2, 2),
            1,
            false,
        ),
        (
            "wide_projection",
            vec![and(vec![p.clone(), q.clone(), r, s.clone()])],
            s,
            bounds(1, 1, 4, 1),
            5,
            true,
        ),
        (
            "shared_conjunction",
            shared,
            and(vec![q.clone(), q]),
            bounds(2, 1, 2, 2),
            3,
            true,
        ),
        ("case", case.clone(), p.clone(), bounds(1, 1, 2, 3), 3, true),
        ("case_short", case, p, bounds(1, 1, 2, 2), 3, false),
    ];
    println!("case,solver,proof_slots,formula_slots,result,build_ms,solve_ms,replay_ms");
    for (name, facts, goal, limits, native_cap, expected) in fixtures {
        let c = context(&facts);
        for sat in [true, false] {
            let mut limits = limits;
            if !sat {
                limits.expressions.as_mut().unwrap().formula = native_cap;
            }
            let start = Instant::now();
            let measure =
                |solver: &Solver,
                 decode: &dyn Fn(&z3::Model) -> Result<Derivation, SearchError>| {
                    let built = Instant::now();
                    let status = solver.check();
                    let solved = Instant::now();
                    if status == SatResult::Sat {
                        let d = decode(&solver.get_model().unwrap()).unwrap();
                        assert_eq!(d.assumptions, replay(&c, &d.proof, &goal));
                    }
                    let ms = |d: std::time::Duration| d.as_secs_f64() * 1000.;
                    println!(
                        "{name},{},{},{},{status:?},{:.2},{:.2},{:.2}",
                        if sat { "sat" } else { "qf_dt" },
                        limits.max_rule_slots,
                        limits.expressions.unwrap().formula,
                        ms(built - start),
                        ms(solved - built),
                        ms(solved.elapsed())
                    );
                    assert_eq!(
                        status,
                        if expected {
                            SatResult::Sat
                        } else {
                            SatResult::Unsat
                        },
                        "{name}: {:?}",
                        solver.get_reason_unknown()
                    );
                };
            if sat {
                let query = propositional_query(&c, &goal, limits).unwrap();
                measure(&query.solver, &|model| query.decode(model));
            } else {
                let query = native_reference(&c, &goal, limits).unwrap();
                measure(&query.solver, &|model| query.decode(model));
            }
        }
    }
}

fn and(args: Vec<Expr<()>>) -> Expr<()> {
    Expr::new(RawExpr::Finop(Finop::And, args))
}
fn or(args: Vec<Expr<()>>) -> Expr<()> {
    Expr::new(RawExpr::Finop(Finop::Or, args))
}
fn bounds(slots: usize, formula: usize, arity: usize, premises: usize) -> SearchLimits {
    SearchLimits {
        max_finop_arity: arity,
        max_premises: premises,
        ..quantified_limits(slots, formula)
    }
}
fn unsat(c: &ProofContext, goal: &Expr<()>, limits: SearchLimits) {
    assert!(matches!(
        run(c, goal, limits),
        Err(SearchError::NoProofWithinBounds(_))
    ));
}

#[test]
fn direct_operand_records_and_capacity() {
    let p = atom("p");
    let q = atom("q");
    for make in [and, or] {
        let empty = make(vec![]);
        let c = context(std::slice::from_ref(&empty));
        run(&c, &empty, bounds(0, 1, 0, 0)).unwrap();
        unsat(&c, &empty, bounds(0, 0, 0, 0));
        unsat(&context(&[]), &empty, bounds(1, 1, 0, 0));
        let singleton = make(vec![p.clone()]);
        run(
            &context(std::slice::from_ref(&singleton)),
            &singleton,
            bounds(0, 1, 1, 0),
        )
        .unwrap();
        unsat(
            &context(std::slice::from_ref(&singleton)),
            &p,
            bounds(0, 1, 1, 0),
        );
    }
    let nested = or(vec![p.clone(), q.clone()]);
    let repeated = and(vec![nested.clone(), nested.clone()]);
    let c = context(std::slice::from_ref(&repeated));
    run(&c, &repeated, bounds(0, 3, 2, 0)).unwrap();
    unsat(&c, &repeated, bounds(0, 2, 2, 0));
    let atoms = ["p", "q"].map(Variable::new);
    let solver = z3::Tactic::new("sat").solver();
    let (mut codec, syntax) = test_codec(&atoms, 3, 3);
    let (source, edges) = Tree::symbolic(&solver, &Bool::from_bool(true), &syntax, 3, Kind::Expr);
    solver.assert(
        source.same(
            &Tree::ground(&codec.encode(&repeated).unwrap(), &codec, &syntax, 3)
                .unwrap()
                .unwrap(),
        ),
    );
    let operand = Tree::ground(&codec.encode(&nested).unwrap(), &codec, &syntax, 3)
        .unwrap()
        .unwrap();
    for i in 0..2 {
        let arg = source.operand(i, &edges, &solver);
        solver.assert(arg.same(&operand));
    }
    let missing = source.operand(2, &edges, &solver);
    assert_eq!(solver.check(), SatResult::Sat);
    assert_eq!(
        solver.check_assumptions(&[missing.present()]),
        SatResult::Unsat
    );
    assert!(matches!(
        run(&c, &repeated, bounds(1, 3, 1, 1)),
        Err(SearchError::Encoding(smt_dt::Error::ArityLimit {
            actual: 2,
            limit: 1
        }))
    ));
}

#[test]
fn nary_rule_arity_and_immediate_operands() {
    let p = atom("p");
    let q = atom("q");
    let r = atom("r");
    let triple = and(vec![r.clone(), p.clone(), q.clone()]);
    let c = context(&[p.clone(), q.clone(), r.clone()]);
    run(&c, &triple, bounds(1, 1, 3, 3)).unwrap();
    unsat(&c, &triple, bounds(1, 1, 3, 2));
    let c = context(std::slice::from_ref(&triple));
    let d = run(&c, &q, bounds(1, 1, 3, 1)).unwrap();
    assert!(matches!(
        d.proof,
        NaturalDeductionProof::ConjunctionElimination { operand: 2, .. }
    ));
    let repeated = and(vec![r.clone(), q.clone(), q.clone()]);
    let d = run(&context(&[repeated]), &q, bounds(1, 1, 3, 1)).unwrap();
    assert!(matches!(
        d.proof,
        NaturalDeductionProof::ConjunctionElimination { operand: 1, .. }
    ));
    let c = context(std::slice::from_ref(&q));
    let d = run(
        &c,
        &or(vec![r.clone(), q.clone(), q.clone()]),
        bounds(1, 1, 3, 1),
    )
    .unwrap();
    assert!(matches!(
        d.proof,
        NaturalDeductionProof::DisjunctionIntroduction { operand: 1, .. }
    ));
    let nested = and(vec![p.clone(), and(vec![q.clone(), r])]);
    let c = context(&[nested]);
    unsat(&c, &q, bounds(1, 2, 2, 1));
    run(&c, &q, bounds(2, 2, 2, 1)).unwrap();
    let cases = or(vec![p.clone(); 3]);
    let c = context(&[cases]);
    run(&c, &p, bounds(1, 1, 3, 4)).unwrap();
    unsat(&c, &p, bounds(1, 1, 3, 3));
}

#[test]
fn pinned_cases_preserve_major_and_other_branches() {
    let p = atom("p");
    let q = atom("q");
    // Test support from the major alone, the other branch alone, and both.
    for (major_needs_p, second_needs_p) in
        [(true, false), (false, true), (true, true), (false, false)]
    {
        let mut c = context(&[p.clone(), q.clone()]);
        let id = *c.assumptions.keys().next().unwrap();
        let mut external = Derivation::new(NaturalDeductionProof::External);
        if major_needs_p {
            external.assumptions.insert(id);
        }
        let source = or(vec![p.clone(), q.clone()]);
        c.record(c.check(&source).unwrap(), vec![], vec![external])
            .unwrap();
        // Incomparable dependency sets keep both derivations in the context.
        let q_id = *c.assumptions.keys().nth(1).unwrap();
        let mut from_q = Derivation::new(NaturalDeductionProof::External);
        from_q.assumptions.insert(q_id);
        c.record(c.check(&p).unwrap(), vec![], vec![from_q])
            .unwrap();
        let query = SatQuery::build(&c, &p, &SurfaceInterpreter, bounds(1, 1, 2, 3)).unwrap();
        assert_eq!(
            query.assumptions.len(),
            query.ambient.len() + 2 + 2 * query.slots.len()
        );
        let leaf = |formula: &Expr<()>, needs_p: bool| {
            query
                .inputs
                .iter()
                .position(|s| {
                    s.premise.as_ref().is_some_and(|p| p.expression == *formula)
                        && s.dependencies.contains(&0) == needs_p
                })
                .unwrap()
        };
        let picks = [
            leaf(&source, major_needs_p),
            leaf(&p, true),
            leaf(&p, second_needs_p),
        ];
        query
            .solver
            .assert(&query.routing.picks(None)[&SourceIndex::Slot(0)]);
        query.solver.assert(
            &query.slots[0]
                .rules
                .iter()
                .find(|(rule, _)| *rule == OrElimination)
                .unwrap()
                .1,
        );
        for (pos, k) in picks.into_iter().enumerate() {
            query
                .solver
                .assert(&query.routing.picks(Some((0, pos)))[&SourceIndex::Leaf(k)]);
        }
        assert_eq!(query.solver.check(), SatResult::Sat);
        let d = query.decode(&query.solver.get_model().unwrap()).unwrap();
        let NaturalDeductionProof::DisjunctionElimination { cases, .. } = &d.proof else {
            panic!("expected case analysis")
        };
        assert_eq!(cases[0].discharged, BTreeSet::from([id]));
        assert_eq!(
            cases[1].discharged,
            if second_needs_p {
                BTreeSet::new()
            } else {
                BTreeSet::from([q_id])
            }
        );
        assert_eq!(d.assumptions.contains(&id), major_needs_p || second_needs_p);
        assert_eq!(d.assumptions, replay(&c, &d.proof, &p));
        query.solver.assert(
            query.root_dependencies[0].eq(Bool::from_bool(!(major_needs_p || second_needs_p))),
        );
        assert_eq!(query.solver.check(), SatResult::Unsat);
    }
}

#[test]
fn disjunction_introduction_inside_both_cases_closes_the_proof() {
    let p = atom("p");
    let q = atom("q");
    let goal = implication(or(vec![p.clone(), q.clone()]), or(vec![q, p]));
    let limits = SearchLimits {
        max_root_dependencies: Some(0),
        ..bounds(4, 3, 2, 3)
    };
    let proof = run(&context(&[]), &goal, limits).unwrap();
    assert!(proof.assumptions.is_empty());
}

mod owners;

mod instantiation;
