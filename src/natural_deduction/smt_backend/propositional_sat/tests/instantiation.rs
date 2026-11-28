use super::super::super::tests::typed_quantifier;
use super::*;
use crate::{Cmp, CmpChain, Monop};

fn prove(c: &ProofContext, g: &Expr<()>, limits: SearchLimits) -> Result<Derivation, SearchError> {
    find_proof(c, g, &SurfaceInterpreter, limits, &Timings::default()).map(|(_, d)| d)
}
fn comparison(a: Expr<()>, op: Cmp, b: Expr<()>) -> Expr<()> {
    Expr::new(RawExpr::CmpChain(CmpChain {
        start: a,
        assertions: vec![(op, b)],
    }))
}
fn not(name: &str) -> Expr<()> {
    Expr::new(RawExpr::Monop(Monop::Not, atom(name)))
}
fn repeated() -> (Expr<()>, Expr<()>) {
    (
        typed_quantifier(Finop::Forall, "x", TypeExpr::Bool, and(vec![atom("x"); 2])),
        and(vec![not("p"); 2]),
    )
}
fn no_proof(c: &ProofContext, g: &Expr<()>, limits: SearchLimits) {
    assert!(matches!(
        prove(c, g, limits),
        Err(SearchError::NoProofWithinBounds(_))
    ));
}

#[test]
fn reflexivity_search_and_sharing() {
    let c = context(&[]);
    let one = Expr::new(RawExpr::NatLiteral(1));
    let eq = comparison(one.clone(), Cmp::Eq, one.clone());
    let d = prove(&c, &eq, bounds(1, 1, 0, 0)).unwrap();
    assert!(matches!(
        d.proof,
        NaturalDeductionProof::EqualityReflexivity
    ));
    assert!(d.assumptions.is_empty());
    no_proof(&c, &eq, bounds(0, 1, 0, 0));
    no_proof(
        &c,
        &comparison(one.clone(), Cmp::Le, one.clone()),
        bounds(1, 1, 0, 0),
    );
    no_proof(
        &c,
        &comparison(one, Cmp::Eq, Expr::new(RawExpr::NatLiteral(2))),
        bounds(1, 1, 0, 0),
    );
    let compound = comparison(not("p"), Cmp::Eq, not("p"));
    prove(&c, &compound, bounds(1, 3, 0, 0)).unwrap();
    no_proof(&c, &compound, bounds(1, 2, 0, 0));
    let conjunction = and(vec![eq; 2]);
    let d = prove(&c, &conjunction, bounds(2, 3, 2, 2)).unwrap();
    let NaturalDeductionProof::ConjunctionIntroduction { premises } = d.proof else {
        panic!("expected conjunction")
    };
    assert_eq!(premises.len(), 2);
    assert_eq!(premises[0], premises[1]);
    no_proof(&c, &conjunction, bounds(1, 3, 2, 2));
    let goal = typed_quantifier(
        Finop::Forall,
        "n",
        TypeExpr::Nat,
        comparison(atom("n"), Cmp::Eq, atom("n")),
    );
    let d = prove(&c, &goal, bounds(3, 2, 0, 2)).unwrap();
    assert!(
        matches!(d.proof,NaturalDeductionProof::UniversalIntroduction{premise: ProofInput::Local{proof,..},..} if matches!(*proof,NaturalDeductionProof::EqualityReflexivity))
    );
}

#[test]
fn compound_witness_both_directions_and_exact_budgets() {
    let (forall, opened) = repeated();
    let c = context(std::slice::from_ref(&forall));
    let mut limits = bounds(1, 3, 2, 2);
    limits.expressions.term = 1;
    let d = prove(&c, &opened, limits).unwrap();
    assert!(
        matches!(d.proof,NaturalDeductionProof::UniversalElimination{assignments,..} if assignments.values().eq([&not("p")]))
    );
    assert!(d.required_variables.contains(&Variable::new("p")));
    no_proof(&c, &and(vec![not("p"), not("q")]), limits);
    no_proof(&c, &opened, bounds(0, 3, 2, 2));
    no_proof(&c, &opened, bounds(1, 2, 2, 2));
    let c = context(std::slice::from_ref(&opened));
    let exists = typed_quantifier(Finop::Exists, "x", TypeExpr::Bool, and(vec![atom("x"); 2]));
    let d = prove(&c, &exists, limits).unwrap();
    assert!(
        matches!(d.proof,NaturalDeductionProof::ExistentialIntroduction{assignments,..} if assignments.values().eq([&not("p")]))
    );
    limits.expressions.term = 0;
    no_proof(&c, &exists, limits);
    no_proof(&context(&[forall]), &opened, limits);
}

#[test]
fn insertion_positions_and_closed_nested_terms() {
    let goal = and(vec![not("p"); 2]);
    let mixed = typed_quantifier(
        Finop::Forall,
        "x",
        TypeExpr::Bool,
        and(vec![atom("x"), not("p")]),
    );
    prove(&context(&[mixed]), &goal, bounds(1, 3, 2, 2)).unwrap();
    let witness = typed_quantifier(Finop::Exists, "y", TypeExpr::Bool, atom("y"));
    let under = |body| typed_quantifier(Finop::Forall, "z", TypeExpr::Nat, body);
    let major = typed_quantifier(Finop::Forall, "x", TypeExpr::Bool, under(atom("x")));
    let c = context(&[major, witness.clone()]);
    let d = prove(&c, &under(witness.clone()), bounds(1, 2, 0, 2)).unwrap();
    assert!(matches!(
        d.proof,
        NaturalDeductionProof::UniversalElimination { .. }
    ));
    // An entire leaf body can be replaced by a compound term.
    let major = typed_quantifier(Finop::Forall, "x", TypeExpr::Bool, atom("x"));
    prove(&context(&[major]), &not("p"), bounds(1, 1, 0, 2)).unwrap();
}

#[test]
fn vacuous_opening_requires_exact_domain_evidence() {
    let p = atom("p");
    let c = context(std::slice::from_ref(&p));
    let exists = |ty| typed_quantifier(Finop::Exists, "x", ty, p.clone());
    no_proof(&c, &exists(TypeExpr::Nat), bounds(1, 1, 0, 2));
    prove(&c, &exists(TypeExpr::Bool), bounds(1, 1, 0, 2)).unwrap();
    no_proof(&c, &exists(TypeExpr::Bool), bounds(1, 1, 0, 1));
    // Only the matrix-typed contextual source can instantiate this binder.
    let two = Expr::new(RawExpr::NatLiteral(2));
    let ty = TypeExpr::Matrix(two.clone(), two);
    let mut c = context(std::slice::from_ref(&p));
    c.declare_parameter(Variable::new("A"), ty.clone());
    let eq = comparison(atom("A"), Cmp::Eq, atom("A"));
    c.assume(c.check(&eq).unwrap(), vec![]).unwrap();
    let goal = exists(ty);
    let mut limits = bounds(1, 2, 0, 2);
    limits.expressions.term = 0;
    let q = SatQuery::build(&c, &goal, &SurfaceInterpreter, limits).unwrap();
    assert_eq!(q.solver.check(), SatResult::Sat);
    for (k, j) in q.judgments.iter().enumerate() {
        let matches = q.codec.surface(&j.seed.term).unwrap() == atom("A");
        assert_eq!(
            q.solver.check_assumptions(&[
                q.routing.picks(Some((0, 1)))[&SourceIndex::Judgment(k)].clone()
            ]),
            if matches {
                SatResult::Sat
            } else {
                SatResult::Unsat
            }
        );
    }
    limits.expressions.ty = 0;
    no_proof(&c, &goal, limits);
}

#[test]
fn local_judgments_have_their_own_dependency_identity() {
    let p = atom("p");
    let exists = typed_quantifier(Finop::Exists, "z", TypeExpr::Nat, p.clone());
    let goal = typed_quantifier(Finop::Forall, "x", TypeExpr::Nat, exists);
    let d = prove(
        &context(std::slice::from_ref(&p)),
        &goal,
        bounds(3, 2, 0, 2),
    )
    .unwrap();
    assert!(
        matches!(d.proof,NaturalDeductionProof::UniversalIntroduction{discharged,premise:ProofInput::Local{proof,..},..} if discharged.len()==1 && matches!(*proof,NaturalDeductionProof::ExistentialIntroduction{..}))
    );
    let forall = typed_quantifier(Finop::Forall, "z", TypeExpr::Nat, p.clone());
    let source = typed_quantifier(Finop::Exists, "x", TypeExpr::Nat, forall);
    let d = prove(&context(&[source]), &p, bounds(3, 2, 0, 3)).unwrap();
    assert!(
        matches!(d.proof,NaturalDeductionProof::ExistentialCaseElimination{discharged,case:ProofInput::Local{proof,..},..} if discharged.len()==2 && matches!(*proof,NaturalDeductionProof::UniversalElimination{..}))
    );
}

#[test]
fn instantiated_dependent_domain_under_inner_binder() {
    let one = Expr::new(RawExpr::NatLiteral(1));
    let term = Expr::new(RawExpr::Finop(Finop::Plus, vec![one.clone(), one.clone()]));
    let inner = |size: Expr<()>| {
        typed_quantifier(
            Finop::Exists,
            "A",
            TypeExpr::Matrix(size, one.clone()),
            comparison(atom("A"), Cmp::Eq, atom("A")),
        )
    };
    let major = typed_quantifier(Finop::Forall, "n", TypeExpr::Nat, inner(atom("n")));
    // The witness is seeded from an ambient expression, since occurrences
    // under the existential in the goal do not supply contextual judgments.
    let term_fact = comparison(term.clone(), Cmp::Eq, term.clone());
    let c = context(&[major, term_fact]);
    let goal = inner(term.clone());
    let q = SatQuery::build(&c, &goal, &SurfaceInterpreter, bounds(1, 4, 2, 2)).unwrap();
    q.solver.assert(q.rule(0, UniversalElimination));
    assert_eq!(q.solver.check(), SatResult::Sat);
    let d = q.decode(&q.solver.get_model().unwrap()).unwrap();
    assert!(
        matches!(d.proof,NaturalDeductionProof::UniversalElimination{assignments,..} if assignments.values().eq([&term]))
    );
}

#[test]
fn inferred_major_supplies_the_opened_body() {
    let forall = typed_quantifier(Finop::Forall, "x", TypeExpr::Bool, atom("x"));
    let c = context(&[and(vec![atom("p"), forall])]);
    let goal = not("r");
    let d = prove(&c, &goal, bounds(2, 2, 2, 2)).unwrap();
    assert!(
        matches!(d.proof,NaturalDeductionProof::UniversalElimination{source:ProofInput::Local{proof,..},..} if matches!(*proof,NaturalDeductionProof::ConjunctionElimination{operand:1,..}))
    );
    no_proof(&c, &goal, bounds(1, 2, 2, 2));
}

#[test]
fn contextual_witness_judgment_preserves_scope_and_dependencies() {
    let p = atom("p");
    let mut c = context(std::slice::from_ref(&p));
    let p_id = *c.assumptions.keys().next().unwrap();
    let positive = |v| comparison(atom(v), Cmp::Gt, Expr::new(RawExpr::NatLiteral(0)));
    let source = typed_quantifier(Finop::Exists, "x", TypeExpr::Real, positive("x"));
    c.assume(c.check(&source).unwrap(), vec![]).unwrap();
    c.enter_scope();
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
    } = follows_from_natural_deduction(&c, &positive("a"), &SurfaceInterpreter, &mut Checks)
    else {
        panic!("expected witness")
    };
    c.open_witness(conclusion, vec![], derivations.remove(0))
        .unwrap();
    let goal = typed_quantifier(Finop::Exists, "z", TypeExpr::Real, p);
    let mut limits = bounds(1, 1, 0, 2);
    limits.expressions.term = 0;
    let d = prove(&c, &goal, limits).unwrap();
    assert_eq!(
        d.assumptions,
        BTreeSet::from([p_id, c.witnesses[0].assumption])
    );
    assert!(d.required_variables.contains(&Variable::new("a")));
    limits.max_root_dependencies = Some(1);
    no_proof(&c, &goal, limits);
}

#[test]
fn literal_replacement_copies_both_payload_bits() {
    let num = |n| Expr::new(RawExpr::NatLiteral(n));
    let body = and(vec![
        comparison(atom("x"), Cmp::Eq, num(0)),
        comparison(atom("x"), Cmp::Eq, num(3)),
    ]);
    let c = context(&[typed_quantifier(Finop::Forall, "x", TypeExpr::Nat, body)]);
    let goal = |left, right| {
        and(vec![
            comparison(num(left), Cmp::Eq, num(0)),
            comparison(num(right), Cmp::Eq, num(3)),
        ])
    };
    let limits = bounds(1, 4, 2, 2);
    for n in 0..=3 {
        prove(&c, &goal(n, n), limits).unwrap();
        no_proof(&c, &goal(n, n ^ 2), limits);
    }
}
