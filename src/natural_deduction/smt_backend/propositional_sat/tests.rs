use super::super::tests::{atom, context, quantified_limits, replay, typed_quantifier};
use super::tree::implication;
use super::*;
use crate::{Binop, Cmp, CmpChain, Monop};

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
fn baseline_query_preserves_sat_head_inventory_and_order() {
    let c = context(&[atom("p")]);
    let query =
        SatQuery::build(&c, &atom("p"), &SurfaceInterpreter, quantified_limits(0, 2)).unwrap();
    let expected = [
        ("Implies", None),
        ("Finite", Some("Plus")),
        ("Finite", Some("Times")),
        ("Finite", Some("And")),
        ("Finite", Some("Or")),
        ("Quantified", Some("Forall")),
        ("Quantified", Some("Exists")),
        ("Unary", Some("Neg")),
        ("Unary", Some("Not")),
        ("Unary", Some("Transpose")),
        ("Unary", Some("Diag")),
        ("Unary", Some("Trace")),
        ("Unary", Some("Det")),
        ("Binary", Some("Div")),
        ("Binary", Some("Power")),
        ("Binary", Some("Cast")),
        ("Binary", Some("ElementOf")),
        ("Binary", Some("InDomain")),
        ("Binary", Some("SingleSubscript")),
        ("Compare", Some("Eq")),
        ("Compare", Some("Ne")),
        ("Compare", Some("Lt")),
        ("Compare", Some("Gt")),
        ("Compare", Some("Le")),
        ("Compare", Some("Ge")),
        ("SequenceOp", Some("Sum")),
        ("SequenceOp", Some("Prod")),
        ("SequenceOp", Some("BigOr")),
        ("SequenceOp", Some("Map")),
        ("Comprehension", None),
        ("TypeValue", None),
        ("SetType", None),
        ("MatrixType", None),
        ("SequenceType", None),
        ("MatrixLiteral", None),
        ("ExprCons", None),
        ("MatrixLiteral", None),
        ("ExprCons", None),
        ("SequenceLiteral", None),
        ("MatrixLiteral", None),
        ("MatrixLiteral", None),
    ];
    assert_eq!(query.syntax.heads.len(), expected.len());
    for (i, (name, tag)) in expected.into_iter().enumerate() {
        assert_eq!(query.syntax.heads[i].name, name);
        if tag.is_some() {
            assert_eq!(query.syntax.connective(name, tag), i);
        }
    }
}

#[test]
fn query_appends_extra_heads_from_assumptions_premise_views_and_judgment_types() {
    let mut c = context(&[]);
    let nat = |n| Expr::new(RawExpr::NatLiteral(n));
    let vector = TypeExpr::Matrix(nat(2), nat(1));
    let dependent_vector = TypeExpr::Matrix(
        Expr::new(RawExpr::Finop(Finop::Max, vec![nat(1), nat(2)])),
        nat(1),
    );
    c.declare_parameter(Variable::new("u"), vector.clone());
    c.declare_parameter(Variable::new("v"), dependent_vector.clone());
    let equal_to_self = |term: Expr<()>| {
        Expr::new(RawExpr::CmpChain(CmpChain {
            start: term.clone(),
            assertions: vec![(Cmp::Eq, term)],
        }))
    };
    let goal = equal_to_self(atom("v"));
    let mut limits = quantified_limits(0, 4);
    limits.expressions.ty = 4;

    let norm = Expr::new(RawExpr::Monop(Monop::Norm2, atom("u")));
    c.assume(c.check(&equal_to_self(norm)).unwrap(), vec![])
        .unwrap();
    // Retain the ambient assumption while excluding its premise view and seed terms.
    c.facts.clear();

    let product = Expr::new(RawExpr::Binop(Binop::InnerProd, atom("x"), atom("u")));
    let premise = typed_quantifier(Finop::Forall, "x", vector, equal_to_self(product));
    // The body supplies a premise operator. Judgment seed collection skips binder bodies.
    c.record_external(c.check(&premise).unwrap(), vec![])
        .unwrap();

    for sizing in [limits.into(), SearchSizing::Adaptive("0".parse().unwrap())] {
        let query = SatQuery::build_with_options(
            &c,
            &goal,
            &SurfaceInterpreter,
            sizing,
            SolverOptions::production(),
            None,
        )
        .unwrap();
        let baseline_len = Syntax::with_arity(
            &query.codec,
            [
                query.limits.expressions.formula,
                query.limits.expressions.ty,
                query.limits.expressions.term,
            ]
            .into_iter()
            .max()
            .unwrap(),
            query.limits.max_rule_slots,
            query.limits.max_finop_arity,
            &Default::default(),
        )
        .heads
        .len();
        let expected = [
            ("Unary", "Norm2"),
            ("Binary", "InnerProd"),
            ("Finite", "Max"),
        ];
        assert_eq!(query.syntax.heads.len(), baseline_len + expected.len());
        for (i, (name, tag)) in expected.into_iter().enumerate() {
            assert_eq!(query.syntax.connective(name, Some(tag)), baseline_len + i);
        }
        let mut codec = query.codec;
        let term = codec.encode(&atom("v")).unwrap();
        let ty = codec.encode_scoped_type(&dependent_vector).unwrap();
        assert!(quantifier::checked_judgment_formula(&c, &codec, &term, &ty).is_ok());
    }
}

#[test]
fn focused_adaptive_bounds_exclude_omitted_fact_and_reflexivity_has_one_source() {
    let reflexive = Expr::new(RawExpr::CmpChain(CmpChain {
        start: Expr::new(RawExpr::NatLiteral(1)),
        assertions: vec![(Cmp::Eq, Expr::new(RawExpr::NatLiteral(1)))],
    }));
    let mut context = context(&[reflexive.clone()]);
    let focused = context.clone();
    let large = implication(
        atom("p"),
        implication(atom("q"), implication(atom("r"), atom("s"))),
    );
    context
        .record_external(context.check(&large).unwrap(), vec![])
        .unwrap();
    let given = focused.assumptions.keys().copied().collect();
    let sizing = SearchSizing::AdaptiveWithTimeout {
        headroom: "0".parse().unwrap(),
        timeout_ms: 30_000,
    };
    let first = SatQuery::build_with_options(
        &focused,
        &reflexive,
        &SurfaceInterpreter,
        sizing,
        SolverOptions {
            adaptive_slots: 2,
            ..SolverOptions::production()
        },
        Some(&given),
    )
    .unwrap();
    assert_eq!(first.slots.len(), 2);
    assert_eq!(first.limits.timeout_ms, Some(30_000));
    assert_eq!(first.limits.expressions.formula, 1);
    assert_eq!(
        first
            .inputs
            .iter()
            .filter(|input| matches!(input.origin, InputOrigin::Context(_)))
            .count(),
        1
    );
    let full = SatQuery::build_with_options(
        &context,
        &reflexive,
        &SurfaceInterpreter,
        sizing,
        SolverOptions::production(),
        None,
    )
    .unwrap();
    assert_eq!(full.slots.len(), 3);
    assert_eq!(full.limits.expressions.formula, 3);
}

#[test]
fn adaptive_bounds_fit_premises_and_judgment_types() {
    let mut codec = ExprDatatype::scoped_unbounded("adaptive_size");
    let p = atom("p");
    let q = atom("q");
    let conclusion = codec.encode(&p).unwrap();
    let premise = codec
        .encode(&Expr::<()>::new(RawExpr::Finop(
            Finop::Or,
            vec![
                p.clone(),
                q.clone(),
                atom("r"),
                atom("s"),
                implication(p, q),
            ],
        )))
        .unwrap();
    let ty = TypeExpr::Set(Box::new(TypeExpr::Set(Box::new(TypeExpr::Real))));
    let seed = quantifier::Seed {
        term: conclusion.clone(),
        ty: codec.encode_scoped_type(&ty).unwrap(),
        variables: BTreeSet::new(),
        dependencies: BTreeSet::new(),
    };
    let seeds = [seed];
    let limits = |headroom| {
        adaptive_limits(
            &codec,
            [&conclusion, &premise].into_iter(),
            &seeds,
            headroom,
            3,
            ADAPTIVE_TIMEOUT_MS,
        )
        .unwrap()
    };

    let default = limits(SmtHeadroom::default());
    assert_eq!(
        default.expressions,
        ExpressionLimits {
            formula: 3,
            term: 2,
            ty: 3
        }
    );
    assert_eq!(default.max_finop_arity, 6);
    assert_eq!(premise_width(default), 7);
    assert_eq!(default.max_rule_slots, 3);
    assert_eq!(default.timeout_ms, Some(15_000));
    assert_eq!(default.max_root_dependencies, None);

    let zero = limits("0".parse().unwrap());
    assert_eq!(
        zero.expressions,
        ExpressionLimits {
            formula: 2,
            term: 2,
            ty: 2
        }
    );
    assert_eq!(zero.max_finop_arity, 5);
    assert_eq!(premise_width(zero), 6);
    assert_eq!(
        "0.07".parse::<SmtHeadroom>().unwrap().expand(100).unwrap(),
        107
    );
}

#[test]
fn adaptive_search_can_use_three_premises_in_one_rule() {
    let premises = vec![atom("p"), atom("q"), atom("r")];
    let context = context(&premises);
    let goal = and(premises);
    let (_, derivation) = find_proof_with_rules(
        &context,
        &goal,
        &SurfaceInterpreter,
        SearchSizing::Adaptive("0".parse().unwrap()),
        ProofRuleSet::all(),
        &Timings::default(),
    )
    .unwrap();
    assert!(matches!(
        &derivation.proof,
        NaturalDeductionProof::ConjunctionIntroduction { premises } if premises.len() == 3
    ));
    assert_eq!(
        derivation.assumptions,
        replay(&context, &derivation.proof, &goal)
    );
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
    let (source, edges) = Tree::symbolic(
        &solver,
        &Bool::from_bool(true),
        &syntax,
        cap,
        Kind::Expr,
        true,
    );
    solver.assert(source.same(&ground(&formula)));
    let a = source.operand(0, &edges);
    let b = source.operand(1, &edges);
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
            | DeclKind::Xor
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
    let (source, edges) = Tree::symbolic(
        &solver,
        &Bool::from_bool(true),
        &syntax,
        3,
        Kind::Expr,
        true,
    );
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
        let arg = source.operand(i, &edges);
        solver.assert(arg.same(&operand));
    }
    let missing = source.operand(2, &edges);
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
                    matches!(&s.origin, InputOrigin::Context(p) if p.expression == *formula)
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

#[test]
fn shared_conjuncts_retain_distinct_source_bits_and_reject_a_tampered_witness() {
    let p = atom("p");
    let c = context(&[p.clone(), p.clone()]);
    let goal = and(vec![p; 2]);
    let mut q = SatQuery::build(&c, &goal, &SurfaceInterpreter, bounds(1, 1, 2, 2)).unwrap();
    for i in 0..2 {
        q.solver
            .assert(&q.routing.picks(Some((0, i)))[&SourceIndex::Leaf(i)]);
    }
    q.solver.assert(q.rule(0, AndIntroduction));
    assert_eq!(q.solver.check(), SatResult::Sat);
    let model = q.solver.get_model().unwrap();
    assert_eq!(q.decode(&model).unwrap().assumptions.len(), 2);
    for i in 0..2 {
        assert_eq!(
            q.solver.check_assumptions(&[q.root_dependencies[i].not()]),
            SatResult::Unsat
        );
    }
    q.slots[0].dependencies[0] = Bool::from_bool(false);
    assert!(matches!(
        q.decode(&model),
        Err(SearchError::InvalidModel(_))
    ));
}

#[test]
fn projection_checks_discarded_intermediate_formulas() {
    let p = atom("p");
    let c = context(std::slice::from_ref(&p));
    for ill_typed in [false, true] {
        let mut q = SatQuery::build(&c, &p, &SurfaceInterpreter, bounds(3, 3, 2, 2)).unwrap();
        let left = if ill_typed {
            Expr::new(RawExpr::Monop(
                crate::Monop::Neg,
                Expr::new(RawExpr::NatLiteral(1)),
            ))
        } else {
            atom("r")
        };
        let introduced = implication(left, p.clone());
        // A proof may generate a predicate using a parameter absent from the
        // input facts. A compound numeric antecedent exercises replay beyond
        // the SAT constraints on inline leaves.
        let compound = and(vec![p.clone(), introduced.clone()]);
        for (i, rule, formula) in [
            (0, AndElimination, &p),
            (1, AndIntroduction, &compound),
            (2, ImplicationIntroduction, &introduced),
        ] {
            let raw = q.codec.encode(formula).unwrap();
            let tree = Tree::ground(&raw, &q.codec, &q.syntax, 3).unwrap().unwrap();
            q.solver.assert(q.slots[i].output.same(&tree));
            q.solver.assert(q.rule(i, rule));
        }
        for (slot, pos, source) in [
            (0, 0, SourceIndex::Slot(1)),
            (1, 0, SourceIndex::Leaf(0)),
            (1, 1, SourceIndex::Slot(2)),
            (2, 0, SourceIndex::Leaf(0)),
        ] {
            q.solver
                .assert(&q.routing.picks(Some((slot, pos)))[&source]);
        }
        assert_eq!(q.solver.check(), SatResult::Sat);
        let result = q.decode(&q.solver.get_model().unwrap());
        if ill_typed {
            assert!(matches!(result, Err(SearchError::InvalidModel(_))));
        } else {
            assert_eq!(result.unwrap().assumptions.len(), 1);
        }
    }
}

#[test]
fn proof_active_shortcuts_follow_from_baseline() {
    let c = context(&[atom("p")]);
    let goal = and(vec![atom("p"); 2]);
    let query = SatQuery::build_with_options(
        &c,
        &goal,
        &SurfaceInterpreter,
        bounds(3, 1, 2, 2),
        SolverOptions {
            shortcuts: false,
            bos: Bos::Off,
            ..SolverOptions::production()
        },
        None,
    )
    .unwrap();
    let active = query
        .slots
        .iter()
        .map(|s| s.active.clone())
        .collect::<Vec<_>>();
    let shortcuts = Solver::new();
    propagation::active_shortcuts(&active, &shortcuts);
    let clauses = shortcuts.get_assertions();
    assert_eq!(clauses.len(), 1);
    assert_eq!(
        query.solver.check_assumptions(&[Bool::and(&clauses).not()]),
        SatResult::Unsat
    );
    assert_eq!(
        query
            .solver
            .check_assumptions(&[active[0].clone(), active[2].not()]),
        SatResult::Sat
    );
}

#[test]
fn generated_disjunction_requires_boolean_literal_operands() {
    let p = atom("p");
    let q = atom("q");
    let context = context(&[p.clone(), q.clone()]);
    let mut query = SatQuery::build(&context, &q, &SurfaceInterpreter, bounds(2, 1, 2, 3)).unwrap();
    query.solver.assert(query.rule(0, OrElimination));
    query.solver.assert(query.rule(1, OrIntroduction));
    query
        .solver
        .assert(&query.routing.picks(Some((0, 0)))[&SourceIndex::Slot(1)]);
    for (left, expected) in [
        (p, SatResult::Sat),
        (Expr::new(RawExpr::NatLiteral(1)), SatResult::Unsat),
    ] {
        let expr = query.codec.encode(&or(vec![left, q.clone()])).unwrap();
        let value = Tree::ground(&expr, &query.codec, &query.syntax, 1)
            .unwrap()
            .unwrap();
        assert_eq!(
            query
                .solver
                .check_assumptions(&[query.slots[1].output.same(&value)]),
            expected
        );
    }
}

mod associativity;
mod commutativity;
mod substitution;

pub(super) fn certificate_values(
    context: &ProofContext,
    expressions: &[&Expr<()>],
) -> Result<(ExprDatatype, Syntax, Vec<Datatype>), SearchError> {
    use crate::visit::Visit;
    struct Arity(usize);
    impl Visit<()> for Arity {
        fn visit_expr(&mut self, node: &Expr<()>) {
            if let RawExpr::Finop(_, args) = &node.raw {
                self.0 = self.0.max(args.len());
            }
            crate::visit::visit_expr(self, node);
        }
    }
    let mut arity = Arity(0);
    for expr in expressions {
        arity.visit_expr(expr);
    }
    let mut codec = ExprDatatype::scoped("proof_certificate", arity.0);
    let encode = |expr| {
        codec
            .encode_checked(
                context
                    .check(expr)
                    .map_err(SearchError::InvalidConclusion)?
                    .analyzed(),
            )
            .map_err(SearchError::from)
    };
    let values = expressions
        .iter()
        .copied()
        .map(encode)
        .collect::<Result<Vec<_>, _>>()?;
    let cap = values
        .iter()
        .map(|v| codec.occurrence_count(v))
        .max()
        .unwrap_or(0);
    let operators = codec.sat_query_operators(&values)?;
    let syntax = Syntax::with_arity(&codec, cap, 0, arity.0, &operators);
    Ok((codec, syntax, values))
}
pub(in super::super) fn check_assoc(c: &ProofContext, source: &Expr<()>, goal: &Expr<()>) {
    let (codec, syntax, values) = certificate_values(c, &[source, goal]).unwrap();
    assoc::check(&syntax, &codec, &values[0], &values[1]).unwrap();
}

pub(in super::super) fn check_comm(c: &ProofContext, source: &Expr<()>, goal: &Expr<()>) {
    let (codec, syntax, values) = certificate_values(c, &[source, goal]).unwrap();
    comm::check(&syntax, &codec, &values[0], &values[1]).unwrap();
}

fn boolean_ast_size(solver: &Solver) -> usize {
    let mut pending = solver.get_assertions();
    let mut seen = std::collections::HashSet::new();
    while let Some(bit) = pending.pop() {
        if seen.insert(bit.clone()) {
            pending.extend(bit.children().into_iter().map(|b| b.as_bool().unwrap()));
        }
    }
    seen.len()
}
