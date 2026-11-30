//! Query-local, shape-specialized schemas. Only dimensions are chosen here.
//! All value binders remain in the formula consumed by universal elimination.
use super::*;
use crate::{
    Annotation, Binop, Cmp, Monop,
    type_resolver::{MaybeTyped, TypedMetadata},
    visit::{self, Visit},
    visit_mut::{self, VisitContext, VisitMut},
};

/// Full SMT search unions explicit families with those triggered by query operators.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SmtAxiomSet {
    families: u8,
    automatic: bool,
}
impl Default for SmtAxiomSet {
    fn default() -> Self {
        Self {
            families: 0,
            automatic: true,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Family {
    Transpose,
    Inner,
    Algebra,
    Subspaces,
}

impl SmtAxiomSet {
    /// Use only families explicitly added with `insert`.
    pub fn explicit_only(mut self) -> Self {
        self.automatic = false;
        self
    }
    /// True if this selection disables all families for every input.
    pub fn is_empty(self) -> bool {
        !self.automatic && self.families == 0
    }
    pub fn insert(&mut self, family: &str) -> Result<(), &'static str> {
        self.families |= match family {
            "transpose" => 1 << Family::Transpose as u8,
            "inner-product" => 1 << Family::Inner as u8,
            "algebra" => 1 << Family::Algebra as u8,
            "subspaces" => 1 << Family::Subspaces as u8,
            "all" => 15,
            _ => return Err("unknown SMT axiom family"),
        };
        Ok(())
    }

    pub(super) fn resolve(
        self,
        context: &ProofContext,
        goal: &CheckedFormula,
        selected: Option<&BTreeSet<AssumptionId>>,
        rules: ProofRuleSet,
    ) -> Self {
        let mut result = self.explicit_only();
        if self.automatic && rules.contains(ProofRule::UniversalElimination) {
            result.visit_expr(goal.analyzed());
            for fact in context.facts() {
                result.visit_expr(fact.formula().analyzed());
            }
            for (id, assumption) in &context.assumptions {
                if selected.is_none_or(|ids| ids.contains(id)) {
                    result.visit_expr(assumption.formula.analyzed());
                }
            }
        }
        result
    }
}

impl Visit<TypedMetadata> for SmtAxiomSet {
    // Arithmetic in binder dimensions is type syntax, not an algebraic premise.
    fn visit_type_expr(&mut self, _: &TypeExpr<TypedMetadata>) {}

    fn visit_expr(&mut self, expr: &Expr<TypedMetadata>) {
        fn column(term: &Expr<TypedMetadata>) -> bool {
            matches!(term.meta.get_type(),Ok(TypeExpr::Matrix(_,cols)) if cols==one())
        }
        let family = match &expr.raw {
            RawExpr::Monop(Monop::Transpose, _) => Some(Family::Transpose),
            RawExpr::Monop(Monop::Nul | Monop::Range, _) => Some(Family::Subspaces),
            RawExpr::Monop(Monop::Norm2, _) | RawExpr::Binop(Binop::InnerProd, _, _) => {
                Some(Family::Inner)
            }
            RawExpr::ZeroMatrix { .. } | RawExpr::IdentityMatrix { .. } => Some(Family::Algebra),
            RawExpr::Finop(Finop::Times, factors) => {
                // Products may be flattened, including (Qx)^T Q x.
                let mut transposed_column = false;
                for factor in factors {
                    if transposed_column && column(factor) {
                        self.families |= 1 << Family::Inner as u8;
                        break;
                    }
                    transposed_column |= matches!(&factor.raw, RawExpr::Monop(Monop::Transpose, operand) if column(operand));
                }
                matches!(
                    expr.meta.get_type(),
                    Ok(TypeExpr::Matrix(_, _) | TypeExpr::Real)
                )
                .then_some(Family::Algebra)
            }
            RawExpr::Finop(Finop::Plus, _) | RawExpr::Monop(Monop::Neg, _) => matches!(
                expr.meta.get_type(),
                Ok(TypeExpr::Matrix(_, _) | TypeExpr::Real)
            )
            .then_some(Family::Algebra),
            RawExpr::CmpChain(chain)
                if chain
                    .assertions
                    .iter()
                    .any(|(op, _)| matches!(op, Cmp::Ge | Cmp::Ne))
                    && std::iter::once(&chain.start)
                        .chain(chain.assertions.iter().map(|(_, term)| term))
                        .any(|t| t.meta.get_type() == Ok(TypeExpr::Real)) =>
            {
                Some(Family::Algebra)
            }
            _ => None,
        };
        if let Some(family) = family {
            self.families |= 1 << family as u8;
        }
        visit::visit_expr(self, expr);
    }
}

#[derive(Clone, Copy)]
enum Shape {
    Scalar,
    Vector,
    Matrix,
    Product,
}
use Family::*;
use Shape::*;

// A : m×n, B : n×k, C : m×n, u/v/w/x : n×1, y : m×1, a/b : real.
// Z and W denote zeros of lengths n and m. J and K are identities of order m and n.
struct Schema {
    name: &'static str,
    family: Family,
    shape: Shape,
    binders: &'static str,
    body: &'static str,
}
macro_rules! catalog {
    ($(($family:ident,$shape:ident,$name:literal,$binders:literal,$body:literal)),* $(,)?) => {
        &[$(Schema { family: $family, shape: $shape, name: $name, binders: $binders, body: $body }),*]
    }
}
const LAWS: &[Schema] = catalog![
    (
        Transpose,
        Matrix,
        "transpose involution",
        "A",
        r"\left(A^\top\right)^\top=A"
    ),
    (
        Transpose,
        Product,
        "transpose product",
        "AB",
        r"\left(AB\right)^\top=B^\top A^\top"
    ),
    (
        Transpose,
        Matrix,
        "transpose scaling",
        "aA",
        r"\left(aA\right)^\top=aA^\top"
    ),
    (
        Transpose,
        Matrix,
        "transpose sum",
        "AC",
        r"\left(A+C\right)^\top=A^\top+C^\top"
    ),
    (
        Transpose,
        Matrix,
        "transpose difference",
        "AC",
        r"\left(A-C\right)^\top=A^\top-C^\top"
    ),
    (
        Inner,
        Vector,
        "self product nonnegative",
        "u",
        r"u^\top u\ge0"
    ),
    (
        Inner,
        Vector,
        "zero self product",
        "u",
        r"u^\top u=0\implies u=Z"
    ),
    (
        Inner,
        Vector,
        "squared Euclidean norm",
        "u",
        r"u^\top u=\left\lVert u \right\rVert_2^2"
    ),
    (
        Inner,
        Vector,
        "inner product symmetry",
        "uv",
        r"u^\top v=v^\top u"
    ),
    (
        Inner,
        Vector,
        "inner product left sum",
        "uvw",
        r"\left(u+v\right)^\top w=u^\top w+v^\top w"
    ),
    (
        Inner,
        Vector,
        "inner product right sum",
        "uvw",
        r"u^\top\left(v+w\right)=u^\top v+u^\top w"
    ),
    (
        Inner,
        Vector,
        "inner product left difference",
        "uvw",
        r"\left(u-v\right)^\top w=u^\top w-v^\top w"
    ),
    (
        Inner,
        Vector,
        "inner product right difference",
        "uvw",
        r"u^\top\left(v-w\right)=u^\top v-u^\top w"
    ),
    (
        Inner,
        Vector,
        "inner product left scaling",
        "auv",
        r"\left(au\right)^\top v=a\left(u^\top v\right)"
    ),
    (
        Inner,
        Vector,
        "inner product right scaling",
        "auv",
        r"u^\top\left(av\right)=a\left(u^\top v\right)"
    ),
    (
        Algebra,
        Matrix,
        "matrix vector sum",
        "Auv",
        r"A\left(u+v\right)=Au+Av"
    ),
    (
        Algebra,
        Matrix,
        "matrix vector difference",
        "Auv",
        r"A\left(u-v\right)=Au-Av"
    ),
    (
        Algebra,
        Matrix,
        "matrix vector scaling",
        "Aau",
        r"A\left(au\right)=a\left(Au\right)"
    ),
    (Algebra, Matrix, "matrix times zero", "A", r"AZ=W"),
    (Algebra, Matrix, "left identity", "A", r"JA=A"),
    (Algebra, Matrix, "right identity", "A", r"AK=A"),
    (
        Algebra,
        Scalar,
        "nonzero scalar cancellation",
        "ab",
        r"\left(a\ne0\land ab=0\right)\implies b=0"
    ),
    (
        Algebra,
        Scalar,
        "zero difference implies equality",
        "ab",
        r"a-b=0\implies a=b"
    ),
    (
        Algebra,
        Scalar,
        "equality implies zero difference",
        "ab",
        r"a=b\implies a-b=0"
    ),
    (
        Algebra,
        Scalar,
        "add nonnegative scalar",
        "ab",
        r"b\ge0\implies a+b\ge a"
    ),
    (
        Subspaces,
        Matrix,
        "null membership implies zero",
        "Ax",
        r"x\in\operatorname{Nul}(A)\implies Ax=W"
    ),
    (
        Subspaces,
        Matrix,
        "zero implies null membership",
        "Ax",
        r"Ax=W\implies x\in\operatorname{Nul}(A)"
    ),
    (
        Subspaces,
        Matrix,
        "range membership implies preimage",
        "Ay",
        r"y\in\operatorname{Range}(A)\implies\left(\exists x\in\mathbb R^{n}, Ax=y\right)"
    ),
    (
        Subspaces,
        Matrix,
        "preimage implies range membership",
        "Ay",
        r"\left(\exists x\in\mathbb R^{n}, Ax=y\right)\implies y\in\operatorname{Range}(A)"
    ),
];

type Term = Expr<()>;
fn one() -> Term {
    Expr::new(RawExpr::NatLiteral(1))
}

#[derive(Clone)]
pub(super) struct Instance {
    schema: &'static Schema,
    // Scalar [], vector [n], matrix [m,n], product [m,n,k].
    dimensions: Vec<Term>,
    constants: BTreeMap<char, Term>,
    pub(super) shape_sources: BTreeSet<DerivationId>,
}

impl Instance {
    pub fn depth(&self) -> usize {
        self.schema.binders.len()
    }

    // A structural filter for a speculative forall-elimination chain. Holes
    // match independently; only SAT enforces consistent typed assignments.
    pub fn resembles(&self, goal: &Term) -> Result<bool, SearchError> {
        fn similar(pattern: &Term, goal: &Term) -> bool {
            match (&pattern.raw, &goal.raw) {
                (RawExpr::Variable(_), _) => true,
                (RawExpr::Monop(op, operand), RawExpr::Monop(other, target)) => {
                    op == other && similar(operand, target)
                }
                (RawExpr::Finop(op, operands), RawExpr::Finop(other, targets)) => {
                    op == other
                        && (operands.len() != targets.len()
                            || operands
                                .iter()
                                .zip(targets)
                                .all(|(operand, target)| similar(operand, target)))
                }
                (RawExpr::CmpChain(lhs), RawExpr::CmpChain(rhs)) => {
                    similar(&lhs.start, &rhs.start)
                        && lhs.assertions.len() == rhs.assertions.len()
                        && lhs.assertions.iter().zip(&rhs.assertions).all(
                            |((op, operand), (other, target))| {
                                op == other && similar(operand, target)
                            },
                        )
                }
                _ => pattern == goal,
            }
        }
        Ok(similar(&self.body()?, goal))
    }

    fn body(&self) -> Result<Term, SearchError> {
        let parsed = ratex_parser::parse(self.schema.body)
            .map_err(|_| SearchError::InvalidOptions("invalid library schema syntax"))?;
        crate::from_tex::expr(&parsed)
            .map_err(|e| SearchError::InvalidModel(format!("{} schema: {e}", self.name())))
    }

    pub fn name(&self) -> &'static str {
        self.schema.name
    }

    pub fn replay(
        &self,
        context: &ProofContext,
        meaning: &Term,
    ) -> Result<CheckedFormula, SearchError> {
        let formula = self.check(context)?;
        let actual = crate::type_resolver::analyze_formula(context.types(), meaning)
            .map_err(|_| SearchError::InvalidModel("ill-typed axiom leaf".into()))?;
        let mut codec = ExprDatatype::scoped_unbounded("axiom_replay");
        if codec.encode_checked(formula.analyzed())? != codec.encode_checked(&actual)? {
            return Err(SearchError::InvalidModel(
                "axiom formula disagrees with schema".into(),
            ));
        }
        Ok(formula)
    }

    pub fn check(&self, context: &ProofContext) -> Result<CheckedFormula, SearchError> {
        let (m, n, k) = match self.dimensions.as_slice() {
            [] => (one(), one(), one()),
            [n] => (one(), n.clone(), one()),
            [m, n] => (m.clone(), n.clone(), one()),
            [m, n, k] => (m.clone(), n.clone(), k.clone()),
            _ => unreachable!(),
        };
        let mut occupied: BTreeSet<_> = context.types.types.keys().cloned().collect();
        occupied.extend(free_variables(self.dimensions.iter()));
        let mut replacements = BTreeMap::from([(Variable::new("n"), n.clone())]);
        for (&name, value) in &self.constants {
            replacements.insert(Variable::new(name.to_string()), value.clone());
        }
        // Include the existential preimage binder when building the renaming.
        for name in self.schema.binders.chars().chain(std::iter::once('x')) {
            let original = Variable::new(name.to_string());
            if replacements.contains_key(&original) {
                continue;
            }
            let mut fresh = original.clone();
            while !occupied.insert(fresh.clone()) {
                fresh.annotations.push(Annotation::Prime);
            }
            replacements.insert(original, Expr::new(RawExpr::Variable(fresh)));
        }
        struct Replace(BTreeMap<Variable, Term>);
        impl VisitMut<()> for Replace {
            fn visit_expr_mut(&mut self, cx: VisitContext, term: &mut Term) {
                if let RawExpr::Variable(v) = &term.raw
                    && let Some(value) = self.0.get(v)
                {
                    *term = value.clone();
                } else {
                    visit_mut::visit_expr_mut(self, cx, term);
                }
            }
        }
        let mut body = self.body()?;
        let mut rename = Replace(replacements);
        rename.visit_expr_mut(VisitContext::positive(), &mut body);
        for name in self.schema.binders.chars().rev() {
            let domain = match name {
                'A' | 'C' => TypeExpr::Matrix(m.clone(), n.clone()),
                'B' => TypeExpr::Matrix(n.clone(), k.clone()),
                'u' | 'v' | 'w' | 'x' => TypeExpr::Matrix(n.clone(), one()),
                'y' => TypeExpr::Matrix(m.clone(), one()),
                'a' | 'b' => TypeExpr::Real,
                _ => unreachable!(),
            };
            let variable = rename.0[&Variable::new(name.to_string())].clone();
            let declaration = Expr::new(RawExpr::Binop(
                Binop::ElementOf,
                variable,
                Expr::new(RawExpr::Type(domain)),
            ));
            body = Expr::new(RawExpr::Finop(Finop::Forall, vec![declaration, body]));
        }
        context.check(&body).map_err(SearchError::InvalidConclusion)
    }
}

#[derive(Default)]
struct Constants(BTreeSet<Term>);
impl Visit<TypedMetadata> for Constants {
    fn visit_expr(&mut self, expr: &Expr<TypedMetadata>) {
        if matches!(
            expr.raw,
            RawExpr::ZeroMatrix { .. } | RawExpr::IdentityMatrix { .. }
        ) {
            self.0.insert(expr.with_default_metadata());
        } else {
            visit::visit_expr(self, expr);
        }
    }
}

/// The original nonce can be reused once its occurrence fixes its shape.
/// Retain the premise that established that typing if it came from a fact.
struct ConstantSource {
    terms: BTreeSet<Term>,
    query: crate::enumerable_envspec::DimensionEquivalenceQuery,
    proof: Option<DerivationId>,
}

impl ConstantSource {
    fn new(
        context: &ProofContext,
        formula: &CheckedFormula,
        proof: Option<DerivationId>,
    ) -> Option<Self> {
        let mut constants = Constants::default();
        constants.visit_expr(formula.analyzed());
        if constants.0.is_empty() {
            return None;
        }
        let normalized = crate::type_resolver::avoid_bound_collisions(
            formula.analyzed(),
            &context.types.types.keys().cloned().collect(),
        );
        let prepared = crate::preprocessing::prepare_expression(
            context.types(),
            &normalized,
            VisitContext::positive(),
        )
        .ok()?;
        // Required context provides typing constraints only, without asserting
        // the truth of the goal or any proposed constant/dimension equality.
        let query = crate::enumerable_envspec::dimension_equivalence_query(
            context.types(),
            &[],
            &[prepared],
            &Timings::default(),
        )
        .ok()?;
        Some(Self {
            terms: constants.0,
            query,
            proof,
        })
    }
    fn matching(
        &mut self,
        identity: bool,
        length: &Term,
        matches: &mut BTreeMap<Term, Option<DerivationId>>,
    ) {
        let mut same = |id, len: &Term| {
            self.query
                .necessarily_equal_expressions(&Expr::new(RawExpr::ImplicitDimension(id)), len)
                == Some(true)
        };
        for value in &self.terms {
            let fits = match value.raw {
                RawExpr::IdentityMatrix { dimension } => identity && same(dimension, length),
                RawExpr::ZeroMatrix { rows, cols } => {
                    !identity && same(rows, length) && same(cols, &one())
                }
                _ => unreachable!(),
            };
            if fits {
                matches.entry(value.clone()).or_insert(self.proof);
            }
        }
    }
}
// Instantiation judgments intentionally omit terms inside binders. Their
// matrix domains can still specialize a law if its dimensions live outside
// the binder, for example when the requested goal is itself a universal law.
struct Domains<'a> {
    ambient: &'a BTreeSet<Variable>,
    shapes: &'a mut BTreeSet<(Term, Term)>,
}
impl Visit<TypedMetadata> for Domains<'_> {
    fn visit_type_expr(&mut self, ty: &TypeExpr<TypedMetadata>) {
        if let TypeExpr::Matrix(rows, cols) = ty {
            let dimensions = [rows, cols];
            if free_variables(dimensions.into_iter()).is_subset(self.ambient) {
                struct Position(bool);
                impl Visit<TypedMetadata> for Position {
                    fn visit_raw_expr_bound_natural(&mut self, _: &crate::DeBruijnIndex) {
                        self.0 = true;
                    }
                }
                let mut position = Position(false);
                for dim in dimensions {
                    position.visit_expr(dim);
                }
                if !position.0 {
                    self.shapes
                        .insert((rows.with_default_metadata(), cols.with_default_metadata()));
                }
            }
        }
        visit::visit_type_expr(self, ty);
    }
}
pub(super) fn instances(
    families: SmtAxiomSet,
    context: &ProofContext,
    goal: &CheckedFormula,
    seeds: &[quantifier::Seed],
    codec: &ExprDatatype,
) -> Result<Vec<Instance>, SearchError> {
    if families.is_empty() {
        return Ok(vec![]);
    }
    let mut shapes = BTreeSet::new();
    for seed in seeds {
        if let TypeExpr::Matrix(r, c) = codec.surface_type(&seed.ty)? {
            shapes.insert((r, c));
        }
    }
    let ambient = context.types.types.keys().cloned().collect();
    let mut domains = Domains {
        ambient: &ambient,
        shapes: &mut shapes,
    };
    for formula in std::iter::once(goal).chain(context.facts().iter().map(Fact::formula)) {
        if crate::formula::contains_quantifier(formula.analyzed()) {
            domains.visit_expr(&crate::type_resolver::avoid_bound_collisions(
                formula.analyzed(),
                &ambient,
            ));
        }
    }
    let mut sources = Vec::new();
    if families.families != 1 << Family::Transpose as u8 {
        sources.extend(ConstantSource::new(context, goal, None));
        for fact in context.facts() {
            sources.extend(ConstantSource::new(
                context,
                fact.formula(),
                Some(fact.derivations[0].id),
            ));
        }
    }
    // Private dimension identities represent library constants that have no
    // written occurrence. Each shape gets one identity throughout this query.
    let mut private = BTreeMap::new();
    let mut nonce = |dimension: &Term| {
        *private
            .entry(dimension.clone())
            .or_insert_with(ImplicitDimension::fresh)
    };
    let mut known = BTreeMap::new();
    let mut result = Vec::new();
    for schema in LAWS {
        if families.families & (1 << schema.family as u8) == 0 {
            continue;
        }
        let tuples: BTreeSet<Vec<Term>> = match schema.shape {
            Scalar => BTreeSet::from([vec![]]),
            Vector => shapes
                .iter()
                .filter(|(_, c)| *c == one())
                .map(|(r, _)| vec![r.clone()])
                .collect(),
            Matrix => shapes
                .iter()
                .map(|(r, c)| vec![r.clone(), c.clone()])
                .collect(),
            Product => shapes
                .iter()
                .flat_map(|(r, c)| {
                    shapes
                        .iter()
                        .filter(move |(s, _)| s == c)
                        .map(move |(_, k)| vec![r.clone(), c.clone(), k.clone()])
                })
                .collect(),
        };
        for tuple in tuples {
            let mut variants = vec![(BTreeMap::new(), BTreeSet::new())];
            for key in ['Z', 'W', 'J', 'K']
                .into_iter()
                .filter(|c| schema.body.contains(*c))
            {
                let length = match key {
                    'W' | 'J' => &tuple[0],
                    _ => tuple.last().unwrap(),
                };
                let identity = matches!(key, 'J' | 'K');
                let matches = known.entry((identity, length.clone())).or_insert_with(|| {
                    let mut matches = BTreeMap::new();
                    for source in &mut sources {
                        source.matching(identity, length, &mut matches);
                    }
                    if matches.is_empty() {
                        let dimension = nonce(length);
                        let value = if identity {
                            RawExpr::IdentityMatrix { dimension }
                        } else {
                            RawExpr::ZeroMatrix {
                                rows: dimension,
                                cols: nonce(&one()),
                            }
                        };
                        matches.insert(Expr::new(value), None);
                    }
                    matches
                });
                let mut next = Vec::new();
                for (value, source) in matches.iter() {
                    for (prior, evidence) in &variants {
                        let mut map = prior.clone();
                        map.insert(key, value.clone());
                        let mut evidence = evidence.clone();
                        evidence.extend(source);
                        next.push((map, evidence));
                    }
                }
                variants = next;
            }
            result.extend(
                variants
                    .into_iter()
                    .map(|(constants, shape_sources)| Instance {
                        schema,
                        dimensions: tuple.clone(),
                        constants,
                        shape_sources,
                    }),
            );
        }
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn atom(name: &str) -> Term {
        Expr::new(RawExpr::Variable(Variable::new(name)))
    }

    fn setup(goal: &str) -> (ProofContext, CheckedFormula) {
        let mut context = ProofContext::default();
        for dim in ["m", "n", "k"] {
            context.declare_parameter(Variable::new(dim), TypeExpr::Nat);
        }
        for (name, rows, cols) in [
            ("A", atom("m"), atom("n")),
            ("B", atom("n"), atom("k")),
            ("x", atom("n"), one()),
        ] {
            context.declare_parameter(Variable::new(name), TypeExpr::Matrix(rows, cols));
        }
        let goal = crate::from_tex::expr(&ratex_parser::parse(goal).unwrap()).unwrap();
        let checked = context.check(&goal).unwrap();
        (context, checked)
    }

    #[test]
    fn operators_select_only_the_related_families() {
        for (goal, families) in [
            ("A=A", vec![]),
            (r"\langle x, x \rangle=0", vec!["inner-product"]),
            (r"\forall a\in\mathbb R, a\ge0", vec!["algebra"]),
            (r"\forall U\in\mathbb R^{m+n}, U=U", vec![]),
            ("A+A=A", vec!["algebra"]),
            (r"A^\top=A^\top", vec!["transpose"]),
            (r"\left\lVert x\right\rVert_2=0", vec!["inner-product"]),
            (r"x^\top x=0", vec!["transpose", "algebra", "inner-product"]),
            (r"x\in\operatorname{Nul}(A)", vec!["subspaces"]),
            (r"x\in\operatorname{Range}(A)", vec!["subspaces"]),
        ] {
            let (context, checked) = setup(goal);
            let mut expected = SmtAxiomSet::default().explicit_only();
            for family in families {
                expected.insert(family).unwrap();
            }
            assert_eq!(
                SmtAxiomSet::default().resolve(&context, &checked, None, ProofRuleSet::all()),
                expected,
                "{goal}"
            );
        }
    }

    #[test]
    fn focused_premises_and_explicit_additions_control_activation() {
        let (mut context, premise) = setup(r"x\in\operatorname{Nul}(A)");
        let id = context.assume(premise, vec![]).unwrap();
        let goal = context
            .check(&crate::from_tex::expr(&ratex_parser::parse("A=A").unwrap()).unwrap())
            .unwrap();
        let mut options = SmtAxiomSet::default();
        options.insert("transpose").unwrap();
        let manual = options.explicit_only();
        let mut both = manual;
        both.insert("subspaces").unwrap();
        assert_eq!(
            options.resolve(&context, &goal, None, ProofRuleSet::all()),
            both
        );
        assert_eq!(
            manual.resolve(&context, &goal, None, ProofRuleSet::all()),
            manual
        );
        context.facts.clear();
        assert_eq!(
            options.resolve(&context, &goal, Some(&BTreeSet::new()), ProofRuleSet::all()),
            manual
        );
        assert_eq!(
            options.resolve(
                &context,
                &goal,
                Some(&BTreeSet::from([id])),
                ProofRuleSet::all()
            ),
            both
        );
    }

    fn catalog_for(context: &ProofContext, goal: &CheckedFormula) -> Vec<Instance> {
        let mut codec = ExprDatatype::scoped_unbounded("axiom_catalog");
        let seeds =
            quantifier::judgment_seeds(context, goal, &mut codec, &Default::default()).unwrap();
        instances(
            SmtAxiomSet {
                families: 15,
                automatic: false,
            },
            context,
            goal,
            &seeds,
            &codec,
        )
        .unwrap()
    }

    #[test]
    fn catalog_round_trips_with_rectangular_shapes_and_shadowing() {
        let (context, goal) = setup(r"Ax=Ax\land AB=AB");
        let catalog = catalog_for(&context, &goal);
        let names: BTreeSet<_> = catalog.iter().map(Instance::name).collect();
        assert_eq!(names.len(), LAWS.len());
        let products: BTreeSet<_> = catalog
            .iter()
            .filter(|i| matches!(i.schema.shape, Product))
            .map(|i| i.dimensions.clone())
            .collect();
        assert_eq!(
            products,
            BTreeSet::from([
                vec![atom("m"), atom("n"), atom("k")],
                vec![atom("m"), atom("n"), one()]
            ])
        );
        let mut codec = ExprDatatype::scoped_unbounded("axiom_test");
        for instance in catalog {
            let formula = instance
                .check(&context)
                .unwrap_or_else(|e| panic!("{}: {e}", instance.name()));
            let mut body = codec.encode_checked(formula.analyzed()).unwrap();
            for _ in instance.schema.binders.chars() {
                let (test, _, opened) = codec.binder(&body, Finop::Forall).unwrap();
                assert_eq!(test.simplify().as_bool(), Some(true), "{}", instance.name());
                body = opened.simplify();
            }
            if instance.schema.family == Subspaces {
                assert!(body.decl().name().ends_with(".Implies"));
                if instance.name().contains("preimage") {
                    let index = usize::from(instance.name().starts_with("range"));
                    let (is_exists, _, _) = codec
                        .binder(
                            &body.nth_child(index).unwrap().as_datatype().unwrap(),
                            Finop::Exists,
                        )
                        .unwrap();
                    assert_eq!(is_exists.simplify().as_bool(), Some(true));
                }
            }
        }
    }

    #[test]
    fn universal_goal_reuses_only_the_enabled_library_leaf() {
        let (context, goal) =
            setup(r"\forall T\in\mathbb R^{m\times n}, \left(T^\top\right)^\top=T");
        let limits = SearchLimits {
            max_rule_slots: 0,
            max_premises: 2,
            max_finop_arity: 2,
            expressions: ExpressionLimits {
                formula: 16,
                term: 2,
                ty: 3,
            },
            max_root_dependencies: Some(0),
            timeout_ms: Some(1000),
        };
        let search = |axioms| {
            find_proof_with_assumptions(
                &context,
                goal.written(),
                &SurfaceInterpreter,
                limits.into(),
                ProofRuleSet::none(),
                axioms,
                &Timings::default(),
                None,
                0,
            )
        };
        assert!(matches!(
            search(SmtAxiomSet::default().explicit_only()),
            Err(SearchError::NoProofWithinBounds(_))
        ));
        let mut axioms = SmtAxiomSet::default();
        axioms.insert("transpose").unwrap();
        let (_, proof) = search(axioms).unwrap();
        assert!(matches!(
            proof.proof,
            NaturalDeductionProof::Axiom {
                name: "transpose involution"
            }
        ));
        assert!(proof.assumptions.is_empty());
        assert!(
            proof
                .required_variables
                .is_superset(&BTreeSet::from([Variable::new("m"), Variable::new("n")]))
        );
    }

    #[test]
    fn replay_rejects_a_different_law_or_shape() {
        let (context, goal) = setup(r"Ax=Ax");
        let catalog = catalog_for(&context, &goal);
        let law = catalog
            .iter()
            .find(|i| i.name() == "transpose involution" && i.dimensions == [atom("m"), atom("n")])
            .unwrap();
        let original = law.check(&context).unwrap();
        for wrong in catalog.iter().filter(|i| {
            i.name() == "transpose sum" || i.name() == law.name() && i.dimensions != law.dimensions
        }) {
            assert!(matches!(
                wrong.replay(&context, &original.meaning()),
                Err(SearchError::InvalidModel(_))
            ));
        }
    }

    #[test]
    fn premise_shape_evidence_survives_replay() {
        let (mut context, premise) = setup(r"Ax=\mathbb{0}");
        let mut constants = Constants::default();
        constants.visit_expr(premise.analyzed());
        let assumption = context.assume(premise, vec![]).unwrap();
        let goal = context
            .check(
                &crate::from_tex::expr(&ratex_parser::parse(r"x\in\operatorname{Nul}(A)").unwrap())
                    .unwrap(),
            )
            .unwrap();
        let catalog = catalog_for(&context, &goal);
        let law = catalog
            .iter()
            .find(|i| {
                i.name() == "zero implies null membership" && i.dimensions == [atom("m"), atom("n")]
            })
            .unwrap();
        assert!(constants.0.contains(&law.constants[&'W']));
        assert_eq!(law.shape_sources.len(), 1);
        assert!(
            context
                .derivation(*law.shape_sources.first().unwrap())
                .unwrap()
                .assumptions
                .contains(&assumption)
        );
        let checked = law.check(&context).unwrap();
        assert_eq!(
            law.replay(&context, &checked.meaning()).unwrap().meaning(),
            checked.meaning()
        );
    }

    #[test]
    fn rectangular_identity_uses_the_dimension_on_its_side() {
        for (goal, side, key, other, other_key) in [
            ("IA=A", "left identity", 'J', "right identity", 'K'),
            ("AI=A", "right identity", 'K', "left identity", 'J'),
        ] {
            let (context, goal) = setup(goal);
            let mut constants = Constants::default();
            constants.visit_expr(goal.analyzed());
            let catalog = catalog_for(&context, &goal);
            let identity = |name| {
                catalog
                    .iter()
                    .find(|i| i.name() == name && i.dimensions == [atom("m"), atom("n")])
                    .unwrap()
            };
            assert!(constants.0.contains(&identity(side).constants[&key]));
            assert!(!constants.0.contains(&identity(other).constants[&other_key]));
        }
    }

    #[test]
    fn written_zero_reused_only_at_its_proven_shape() {
        let (context, goal) = setup(r"Ax=\mathbb{0}");
        let mut constants = Constants::default();
        constants.visit_expr(goal.analyzed());
        let written = constants.0.first().unwrap();
        let catalog = catalog_for(&context, &goal);
        let law = catalog
            .iter()
            .find(|i| i.name() == "matrix times zero" && i.dimensions == [atom("m"), atom("n")])
            .unwrap();
        assert_eq!(&law.constants[&'W'], written);
        assert_ne!(&law.constants[&'Z'], written);
    }
}
