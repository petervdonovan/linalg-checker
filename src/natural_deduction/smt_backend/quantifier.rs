use super::*;
use crate::{
    Binop, Range, SeqOp,
    smt_dt::bounded::{Group, Traversal},
    type_resolver::{MaybeTyped, TypedMetadata, analyze_expression},
    visit::{self, Visit},
};

pub(super) struct Judgment {
    pub(super) value: Datatype,
    pub(super) dependencies: BTreeSet<usize>,
    variables: BTreeSet<Variable>,
    domain_size: usize,
}

#[derive(Default)]
struct Terms(Vec<Expr<TypedMetadata>>);

impl Visit<TypedMetadata> for Terms {
    fn visit_expr(&mut self, term: &Expr<TypedMetadata>) {
        if !matches!(term.raw, RawExpr::Type(_) | RawExpr::BoundNatural(_))
            && term.meta.get_type().is_ok()
        {
            self.0.push(term.clone());
        }
        if !matches!(term.raw, RawExpr::Finop(Finop::Forall | Finop::Exists, _)) {
            visit::visit_expr(self, term);
        }
    }

    fn visit_raw_expr_seqop(
        &mut self,
        _: &SeqOp,
        range: &Range<TypedMetadata>,
        _: &Expr<TypedMetadata>,
    ) {
        self.visit_expr(&range.from);
        self.visit_expr(&range.to);
    }

    fn visit_raw_expr_set_comprehension(
        &mut self,
        _: &Variable,
        domain: &TypeExpr<TypedMetadata>,
        _: &Expr<TypedMetadata>,
    ) {
        self.visit_type_expr(domain);
    }

    fn visit_type_expr(&mut self, ty: &TypeExpr<TypedMetadata>) {
        if let TypeExpr::Seq(_, length) = ty {
            self.visit_expr(length);
        } else {
            visit::visit_type_expr(self, ty);
        }
    }
}

pub(super) struct Seed {
    pub term: Datatype,
    pub ty: Datatype,
    pub variables: BTreeSet<Variable>,
    pub dependencies: BTreeSet<usize>,
}

pub(super) fn judgment_seeds(
    context: &ProofContext,
    goal: &CheckedFormula,
    expressions: &mut ExprDatatype,
    ambient: &BTreeMap<AssumptionId, usize>,
) -> Result<Vec<Seed>, SearchError> {
    let mut terms = Terms::default();
    let occupied = context.types.types.keys().cloned().collect();
    terms.visit_expr(goal.analyzed());
    for fact in context.facts() {
        terms.visit_expr(&crate::type_resolver::avoid_bound_collisions(
            fact.formula().analyzed(),
            &occupied,
        ));
    }

    let mut seen = std::collections::HashSet::new();
    let mut rows = Vec::new();
    for term in terms.0 {
        let written = term.with_default_metadata();
        if !seen.insert(written.clone()) {
            continue;
        }
        // Recompute the type in the ambient environment. A type inherited from
        // analysis inside a binder is never promoted into a contextual fact.
        let Ok(ty) = analyze_expression(context.types(), &written).and_then(|t| t.meta.get_type())
        else {
            continue;
        };
        let term = match expressions.encode_checked(&term) {
            Ok(term) => term,
            Err(smt_dt::Error::Unsupported(_) | smt_dt::Error::ArityLimit { .. }) => continue,
            Err(error) => return Err(error.into()),
        };
        let ty_expression = Expr::new(RawExpr::Type(ty.clone()));
        let variables = context.variables_with_types(crate::formula::free_variables(
            [&written, &ty_expression].into_iter(),
        ));
        let mut dependencies = BTreeSet::new();
        for witness in &context.witnesses {
            if !variables.is_disjoint(&witness.variables) {
                dependencies.insert(ambient[&witness.assumption]);
            }
        }
        let ty = expressions.encode_scoped_type(&ty)?;
        rows.push(Seed {
            term,
            ty,
            variables,
            dependencies,
        });
    }

    Ok(rows)
}

pub(super) fn judgments(
    context: &ProofContext,
    goal: &CheckedFormula,
    expressions: &mut ExprDatatype,
    proofs: &ProofDatatype,
    bounds: ExpressionLimits,
    ambient: &BTreeMap<AssumptionId, usize>,
    namespace: &str,
) -> Result<Vec<Judgment>, SearchError> {
    let rows = judgment_seeds(context, goal, expressions, ambient)?;
    let traversal = Traversal::new(expressions, &format!("{namespace}.judgments"));
    let mut judgments = Vec::new();
    let mut encoded = std::collections::HashSet::new();
    for Seed {
        term,
        ty,
        variables,
        dependencies,
    } in rows
    {
        let value = proofs.judgment(&term, &ty);
        if traversal.concrete(&term, bounds.term).is_none() {
            continue;
        }
        if let Some(group) = traversal.concrete(&ty, bounds.ty)
            && encoded.insert(value.clone())
        {
            let absent = traversal.empty();
            let domain_size = group
                .slots
                .iter()
                .take_while(|slot| **slot != absent)
                .count();
            judgments.push(Judgment {
                value,
                dependencies,
                variables,
                domain_size,
            });
        }
    }
    Ok(judgments)
}

#[derive(Clone)]
pub(super) struct Occurrence {
    pub(super) available: Bool,
    pub(super) bits: Vec<Bool>,
}

impl Occurrence {
    fn absent(n: usize) -> Self {
        Self {
            available: Bool::from_bool(true),
            bits: vec![Bool::from_bool(false); n],
        }
    }
}

pub(super) struct OwnerRule {
    pub(super) guard: Bool,
    pub(super) declaration: Datatype,
    pub(super) branch: Datatype,
    pub(super) major: Option<Datatype>,
    pub(super) nonce_choices: Vec<Bool>,
}

#[derive(Default)]
pub(super) struct RuleSet {
    pub(super) union: Vec<Bool>,
    pub(super) owners: Vec<Vec<OwnerRule>>,
    pub(super) assumptions: Vec<Occurrence>,
}

struct FormulaGroup {
    root: Datatype,
    group: Group,
    occurrence: Occurrence,
}

struct Opening<'a> {
    guard: Bool,
    source: Option<Route<'a>>,
    body: Datatype,
    term: Datatype,
    result: Datatype,
    result_source: Option<Route<'a>>,
    binder: Finop,
}

fn route_output(
    traversal: &Traversal<'_>,
    candidates: &[&(SourceRef<'_>, FormulaGroup)],
    selected: &Group,
    guard: &Bool,
    source: Route<'_>,
    assertions: &mut Vec<Bool>,
) {
    let mut sources = Vec::new();
    for (candidate, group) in candidates {
        let matches = source.matches(*candidate);
        let pick = Bool::and(&[guard.clone(), matches.clone()]);
        assertions.push(pick.implies(&group.occurrence.available));
        traversal.route_formula(&pick, selected, &group.group, assertions);
        sources.push(matches);
    }
    assertions.push(guard.implies(Bool::or(&sources)));
}

#[allow(clippy::too_many_arguments)]
pub(super) fn constraints(
    solver: &Solver,
    expressions: &ExprDatatype,
    proofs: &ProofDatatype,
    traversal: &Traversal<'_>,
    target: &Datatype,
    target_group: &Group,
    slots: &[Datatype],
    leaves: &[Leaf],
    judgments: &[Judgment],
    bounds: ExpressionLimits,
    max_premises: usize,
    ambient_count: usize,
    size_constraints: bool,
    routing: Option<&Routing>,
) -> Result<(RuleSet, Vec<SourceIndex>, Vec<Bool>), SearchError> {
    let n = slots.len();
    let universal_target = expressions
        .binder(target, Finop::Forall)?
        .0
        .simplify()
        .as_bool()
        == Some(true);
    // With two slots the owner must be the root and the other slot its declaration.
    let freshness =
        n >= 2 && max_premises >= 2 && (n >= 3 || universal_target || max_premises >= 3);
    let mut assertions = Vec::new();
    let mut candidates = Vec::new();
    let mut allowed = Vec::new();
    let mut rules = RuleSet {
        assumptions: vec![Occurrence::absent(n); ambient_count],
        ..RuleSet::default()
    };

    let symbolic = |root: Datatype, available: Bool, capacity, assertions: &mut Vec<Bool>| {
        let group = traversal.symbolic_formula(&root, &available, capacity, assertions);
        let bits = if freshness {
            traversal.occurrences(&root, &group, &available, assertions)
        } else {
            vec![Bool::from_bool(false); n]
        };
        FormulaGroup {
            root,
            group,
            occurrence: Occurrence { available, bits },
        }
    };
    for (index, leaf) in leaves.iter().enumerate() {
        let source = SourceRef {
            index: SourceIndex::Leaf(index),
            value: &leaf.value,
        };
        let root = proofs.conclusion(&leaf.value)?.simplify();
        if leaf.premise.is_some() {
            if let Some(group) = traversal.concrete_formula(&root, bounds.formula) {
                allowed.push(source.index);
                candidates.push((
                    source,
                    FormulaGroup {
                        root,
                        group,
                        occurrence: Occurrence::absent(n),
                    },
                ));
            }
        } else {
            allowed.push(source.index);
            if freshness || (n >= 2 && max_premises >= 2 && !judgments.is_empty()) {
                let selected = Bool::fresh_const("temporary_formula_group_used");
                let formula = symbolic(root, selected, bounds.formula, &mut assertions);
                rules.assumptions.push(formula.occurrence.clone());
                candidates.push((source, formula));
            } else {
                rules.assumptions.push(Occurrence::absent(n));
            }
        }
    }
    allowed.extend((0..judgments.len()).map(SourceIndex::Judgment));

    let mut domain_sizes = Vec::new();
    if size_constraints {
        domain_sizes.extend(judgments.iter().enumerate().map(|(index, judgment)| {
            (
                SourceRef {
                    index: SourceIndex::Judgment(index),
                    value: &judgment.value,
                },
                formula_size::Size::concrete(judgment.domain_size),
            )
        }));
    }
    let mut groups = Vec::new();
    for (index, slot) in slots.iter().enumerate() {
        let declaration = proofs.is_case_declaration(slot)?;
        let local_judgment = if freshness && index > 0 {
            Bool::or(&[proofs.is_variable_declaration(slot)?, declaration.clone()])
        } else {
            Bool::from_bool(false)
        };
        let formula = if index == 0 {
            // Proof BFS fixes an active slot zero to the query root.
            FormulaGroup {
                root: target.clone(),
                group: target_group.clone(),
                occurrence: Occurrence::absent(n),
            }
        } else {
            symbolic(
                proofs.conclusion(slot)?,
                Bool::or(&[proofs.is_inference(slot)?, declaration.clone()]),
                bounds.formula,
                &mut assertions,
            )
        };
        if freshness {
            let (term, ty) = proofs.judgment_fields(slot);
            // Every enabled local term group is rooted at a nonce leaf.
            // The owner equations fix that root, so the group uses zero slots.
            let term_bits = (0..n)
                .map(|nonce| term.eq(expressions.nonce(nonce)))
                .collect::<Vec<_>>();
            let type_group = traversal.symbolic(&ty, &local_judgment, bounds.ty, &mut assertions);
            let type_occurrences =
                traversal.occurrences(&ty, &type_group, &local_judgment, &mut assertions);
            if size_constraints && index > 0 {
                domain_sizes.push((
                    SourceRef {
                        index: SourceIndex::Slot(index),
                        value: slot,
                    },
                    formula_size::Size::from_group(traversal, &type_group, local_judgment.clone()),
                ));
            }
            rules.assumptions.push(Occurrence {
                available: declaration,
                bits: formula.occurrence.bits.clone(),
            });
            rules.assumptions.push(Occurrence {
                available: local_judgment,
                bits: term_bits
                    .iter()
                    .zip(type_occurrences)
                    .map(|(term, ty)| Bool::or(&[term.clone(), ty]))
                    .collect(),
            });
        }
        groups.push(formula);
    }
    candidates.extend(
        slots
            .iter()
            .zip(&groups)
            .enumerate()
            .map(|(index, (slot, group))| {
                (
                    SourceRef {
                        index: SourceIndex::Slot(index),
                        value: slot,
                    },
                    FormulaGroup {
                        root: group.root.clone(),
                        group: group.group.clone(),
                        occurrence: group.occurrence.clone(),
                    },
                )
            }),
    );

    let mut owners_by_declaration = vec![Vec::new(); n];
    let mut all_rules = Vec::new();
    for (index, (slot, own_group)) in slots.iter().zip(&groups).enumerate() {
        let mut ordinary = Vec::new();
        let mut owners = Vec::new();
        let mut openings = Vec::new();
        let conclusion = &own_group.root;
        let premise_candidates = candidates
            .iter()
            .filter(|(candidate, _)| {
                if routing.is_some() && matches!(candidate.index, SourceIndex::Slot(j) if j <= index) {
                    return false;
                }
                if !traversal.formula_trees() {
                    return true;
                }
                // A root quantifier rule cannot discharge a direct temporary
                // premise. Neither the root nor the parent can be its child.
                candidate.value != slot
                    && candidate.value != &slots[0]
                    && !(index == 0 && matches!(candidate.index, SourceIndex::Leaf(i) if leaves[i].premise.is_none()))
            })
            .collect::<Vec<_>>();
        let premise_route =
            |position, value| routing::route(routing, Some((index, position)), value);
        let premise_cases = proofs.premise_cases(slot, max_premises.min(3))?;
        let has_local_judgment = n >= 3; // a consuming inference, an owner and a declaration
        let mut application_checks = Vec::new();
        let mut application = |shape: &Bool,
                               rule,
                               premises: &[Datatype],
                               conditions: &[Bool]|
         -> Result<Bool, smt_dt::Error> {
            let mut guards = vec![
                shape.clone(),
                slot.eq(proofs.inference(conclusion, rule, premises)?),
            ];
            guards.extend_from_slice(conditions);
            let conditions = Bool::and(&guards).simplify();
            let guard = proofs.applies_rule(slot, rule)?;
            application_checks.push(guard.implies(&conditions));
            if conditions.as_bool() == Some(false) {
                Ok(conditions)
            } else {
                Ok(guard)
            }
        };

        if let Some((shape, premises)) = premise_cases.get(1) {
            let major = proofs.conclusion(&premises[0])?;
            if !judgments.is_empty() || has_local_judgment {
                let (term, ty) = proofs.judgment_fields(&premises[1]);
                let (forall, forall_domain, forall_body) =
                    expressions.binder(&major, Finop::Forall)?;
                let (exists, exists_domain, exists_body) =
                    expressions.binder(conclusion, Finop::Exists)?;
                let formula = proofs.has_formula(&premises[0])?;
                let evidence = proofs.has_judgment(&premises[1])?;
                let elimination = application(
                    shape,
                    ProofRule::UniversalElimination,
                    premises,
                    &[
                        formula.clone(),
                        evidence.clone(),
                        forall,
                        ty.eq(forall_domain),
                    ],
                )?;
                let introduction = application(
                    shape,
                    ProofRule::ExistentialIntroduction,
                    premises,
                    &[formula, evidence, exists, ty.eq(exists_domain)],
                )?;
                ordinary.extend([elimination.clone(), introduction.clone()]);
                openings.push(Opening {
                    guard: elimination,
                    source: Some(premise_route(0, &premises[0])),
                    body: forall_body,
                    term: term.clone(),
                    result: conclusion.clone(),
                    result_source: None,
                    binder: Finop::Forall,
                });
                openings.push(Opening {
                    guard: introduction,
                    source: None,
                    body: exists_body,
                    term,
                    result: major,
                    result_source: Some(premise_route(0, &premises[0])),
                    binder: Finop::Exists,
                });
            }
            if freshness {
                let (forall, domain, body) = expressions.binder(conclusion, Finop::Forall)?;
                let declaration = &premises[0];
                let (term, _) = proofs.judgment_fields(declaration);
                let guard = application(
                    shape,
                    ProofRule::UniversalIntroduction,
                    premises,
                    &[
                        forall,
                        proofs.is_variable_declaration(declaration)?,
                        proofs.has_formula(&premises[1])?,
                    ],
                )?;
                if guard.as_bool() != Some(false) {
                    let choices = slots
                        .iter()
                        .enumerate()
                        .map(|(j, candidate)| {
                            premise_route(0, declaration).matches(SourceRef {
                                index: SourceIndex::Slot(j),
                                value: candidate,
                            })
                        })
                        .collect::<Vec<_>>();
                    if index == 0 && routing.is_none() {
                        assertions.push(guard.implies(&choices[1]));
                    }
                    for (j, choice) in choices.iter().enumerate().skip(1) {
                        if choice.as_bool() == Some(false) {
                            continue;
                        }
                        let owns = Bool::and(&[guard.clone(), choice.clone()]);
                        assertions.push(owns.implies(declaration.eq(proofs.variable_declaration(&expressions.nonce(j), &domain))));
                        assertions.push(owns.implies(own_group.occurrence.bits[j].not()));
                        owners_by_declaration[j].push(owns);
                    }
                    owners.push(OwnerRule {
                        guard: guard.clone(),
                        declaration: declaration.clone(),
                        branch: premises[1].clone(),
                        major: None,
                        nonce_choices: choices,
                    });
                    openings.push(Opening {
                        guard,
                        source: None,
                        body,
                        term,
                        result: proofs.conclusion(&premises[1])?,
                        result_source: Some(premise_route(1, &premises[1])),
                        binder: Finop::Forall,
                    });
                }
            }
        }

        if freshness && let Some((shape, premises)) = premise_cases.get(2) {
            let major_formula = proofs.conclusion(&premises[0])?;
            let (exists, domain, body) = expressions.binder(&major_formula, Finop::Exists)?;
            let declaration = &premises[1];
            let term = expressions.nonce(index);
            let opened_formula = proofs.conclusion(declaration)?;
            let guard = application(
                shape,
                ProofRule::ExistentialElimination,
                premises,
                &[
                    exists,
                    proofs.has_formula(&premises[0])?,
                    proofs.is_case_declaration(declaration)?,
                    proofs.has_formula(&premises[2])?,
                    conclusion.eq(proofs.conclusion(&premises[2])?),
                    declaration.eq(proofs.case_declaration(&opened_formula, &term, &domain)),
                ],
            )?;
            for (j, candidate) in slots.iter().enumerate().skip(1) {
                let choice = premise_route(1, declaration).matches(SourceRef {
                    index: SourceIndex::Slot(j),
                    value: candidate,
                });
                if choice.as_bool() != Some(false) {
                    owners_by_declaration[j].push(Bool::and(&[guard.clone(), choice]));
                }
            }
            assertions.push(guard.implies(own_group.occurrence.bits[index].not()));
            for (candidate, group) in &candidates {
                assertions.push(
                    Bool::and(&[
                        guard.clone(),
                        premise_route(0, &premises[0]).matches(*candidate),
                    ])
                    .implies(group.occurrence.bits[index].not()),
                );
            }
            owners.push(OwnerRule {
                guard: guard.clone(),
                declaration: declaration.clone(),
                branch: premises[2].clone(),
                major: Some(premises[0].clone()),
                nonce_choices: (0..n).map(|j| Bool::from_bool(j == index)).collect(),
            });
            openings.push(Opening {
                guard,
                source: Some(premise_route(0, &premises[0])),
                body,
                term,
                result: opened_formula,
                result_source: Some(premise_route(1, declaration)),
                binder: Finop::Exists,
            });
        }

        assertions.extend(application_checks);
        openings.retain(|opening| opening.guard.as_bool() != Some(false));
        if traversal.formula_trees() {
            let mut symbolic_openings = Vec::new();
            for opening in openings.drain(..) {
                let grounded = if let Some(source) = opening.source {
                    let mut possible = Vec::new();
                    for (candidate, group) in &premise_candidates {
                        let (binder, _, body) = expressions.binder(&group.root, opening.binder)?;
                        if binder.simplify().as_bool() != Some(false) {
                            possible.push((source.matches(*candidate), group, body));
                        }
                    }
                    assertions.push(
                        opening.guard.implies(Bool::or(
                            &possible
                                .iter()
                                .map(|(pick, _, _)| pick.clone())
                                .collect::<Vec<_>>(),
                        )),
                    );
                    if let [(_, group, body)] = possible.as_slice()
                        && group.group.concrete
                    {
                        Some((&group.group, body.simplify()))
                    } else if possible.is_empty() {
                        continue;
                    } else {
                        None
                    }
                } else if own_group.group.concrete {
                    Some((&own_group.group, opening.body.simplify()))
                } else {
                    None
                };
                let Some((source, body)) = grounded else {
                    symbolic_openings.push(opening);
                    continue;
                };
                let result_group;
                let output = if let Some(result) = opening.result_source {
                    result_group = traversal.routed_result(bounds.formula);
                    route_output(
                        traversal,
                        &premise_candidates,
                        &result_group,
                        &opening.guard,
                        result,
                        &mut assertions,
                    );
                    &result_group
                } else {
                    &own_group.group
                };
                traversal.tree_opening(
                    &opening.guard,
                    source,
                    &body,
                    &opening.term,
                    &opening.result,
                    output,
                    &mut assertions,
                );
            }
            openings = symbolic_openings;
        }
        // An introduction at the root uses the concrete target slots, with
        // the same SMT equations and a symbolic term.
        openings.retain(|opening| {
            if !traversal.formula_trees() && index == 0 && opening.source.is_none() {
                traversal.opening(
                    &opening.guard,
                    &own_group.group,
                    &opening.body.simplify(),
                    &opening.term,
                    &opening.result,
                    &mut assertions,
                );
                false
            } else {
                true
            }
        });
        if let Some(first) = openings.first() {
            let enabled = Bool::or(
                &openings
                    .iter()
                    .map(|operation| operation.guard.clone())
                    .collect::<Vec<_>>(),
            );
            let selected = traversal.routed_formula(bounds.formula);
            let result_group = traversal
                .formula_trees()
                .then(|| traversal.routed_result(bounds.formula));
            traversal.disable_formula(&enabled, &selected, &mut assertions);
            if let Some(group) = &result_group {
                traversal.disable_formula(&enabled, group, &mut assertions);
            }
            let mut body = first.body.clone();
            let mut term = first.term.clone();
            let mut result = first.result.clone();
            for opening in &openings {
                let mut route = |selected: &Group, source: Option<Route<'_>>| {
                    if let Some(source) = source {
                        route_output(
                            traversal,
                            &premise_candidates,
                            selected,
                            &opening.guard,
                            source,
                            &mut assertions,
                        );
                    } else {
                        traversal.route_formula(
                            &opening.guard,
                            selected,
                            &own_group.group,
                            &mut assertions,
                        );
                    }
                };
                route(&selected, opening.source);
                if let Some(group) = &result_group {
                    route(group, opening.result_source);
                }
                body = opening.guard.ite(&opening.body, &body);
                term = opening.guard.ite(&opening.term, &term);
                result = opening.guard.ite(&opening.result, &result);
            }
            if let Some(group) = &result_group {
                traversal.tree_opening(
                    &enabled,
                    &selected,
                    &body,
                    &term,
                    &result,
                    group,
                    &mut assertions,
                );
            } else {
                traversal.opening(&enabled, &selected, &body, &term, &result, &mut assertions);
            }
        }

        let union = Bool::or(&ordinary);
        all_rules.push(Bool::or(&[
            union.clone(),
            Bool::or(
                &owners
                    .iter()
                    .map(|rule| rule.guard.clone())
                    .collect::<Vec<_>>(),
            ),
        ]));
        rules.union.push(union);
        rules.owners.push(owners);
    }
    for (slot, owners) in slots.iter().zip(owners_by_declaration) {
        let declaration = Bool::or(&[
            proofs.is_case_declaration(slot)?,
            proofs.is_variable_declaration(slot)?,
        ]);
        assertions.push(declaration.eq(Bool::or(&owners)));
        assertions.push(smt_dt::at_most(&owners, 1));
    }
    if size_constraints {
        let formula_sizes = candidates
            .iter()
            .map(|(source, formula)| {
                let available = Bool::and(&[
                    formula.occurrence.available.clone(),
                    proofs.has_formula(source.value)?,
                ])
                .simplify();
                Ok((
                    *source,
                    formula_size::Size::from_group(traversal, &formula.group, available),
                ))
            })
            .collect::<Result<Vec<_>, smt_dt::Error>>()?;
        formula_size::constrain(
            expressions,
            traversal,
            proofs,
            slots,
            &formula_sizes,
            &domain_sizes,
            max_premises,
            routing,
            &mut assertions,
        )?;
    }
    for assertion in assertions {
        solver.assert(assertion);
    }
    Ok((rules, allowed, all_rules))
}

pub(super) fn decode_judgment(
    decoder: &mut Decoder<'_, '_>,
    value: &Datatype,
    term: &Datatype,
    ty: &Datatype,
    selected: Option<SourceIndex>,
) -> Result<(ProofInput, BTreeSet<usize>), SearchError> {
    let query = decoder.query;
    let invalid = || SearchError::InvalidModel("invalid type judgment".into());
    let registered = match selected {
        Some(SourceIndex::Judgment(index)) => query.judgments.get(index),
        Some(_) => None,
        None => query.judgments.iter().find(|j| j.value == *value),
    }
    .filter(|j| j.value == *value)
    .ok_or_else(invalid)?;
    let meaning = checked_judgment_formula(query.context, &query.expressions, term, ty)?;
    decoder
        .judgment_variables
        .extend(registered.variables.iter().cloned());
    Ok((
        ProofInput::local(meaning, NaturalDeductionProof::External),
        registered.dependencies.clone(),
    ))
}

pub(super) fn checked_judgment_formula(
    context: &ProofContext,
    codec: &ExprDatatype,
    term: &Datatype,
    ty: &Datatype,
) -> Result<Expr<()>, SearchError> {
    let invalid = || SearchError::InvalidModel("invalid type judgment".into());
    let term = codec.surface(term).map_err(model_error)?;
    let ty = codec.surface_type(ty).map_err(model_error)?;
    let actual = analyze_expression(context.types(), &term)
        .and_then(|t| t.meta.get_type())
        .map_err(|_| invalid())?;
    // The registered judgment carries the authoritative normalized roots.
    // Compare types in that syntax so alpha-renaming of internal binders is immaterial.
    let mut codec = ExprDatatype::scoped("nd_judgment_replay", codec.max_finop_arity().unwrap());
    if codec.encode_scoped_type(&actual)? != codec.encode_scoped_type(&ty)? {
        return Err(invalid());
    }
    let meaning = Expr::new(RawExpr::Binop(
        Binop::ElementOf,
        term,
        Expr::new(RawExpr::Type(ty)),
    ));
    Ok(meaning)
}

pub(super) fn replay(
    query: &Query<'_>,
    rule: ProofRule,
    conclusion: &Datatype,
    meaning: &Expr<()>,
    children: &[Datatype],
    mut inputs: Vec<ProofInput>,
) -> Result<NaturalDeductionProof, SearchError> {
    let invalid = || SearchError::InvalidModel("invalid quantified inference".into());
    let [formula_child, judgment_child] = children else {
        return Err(invalid());
    };
    let (term, ty) = query.proofs.judgment_fields(judgment_child);
    let major = query.proofs.conclusion(formula_child)?.simplify();
    let judgment = inputs.pop().unwrap();
    let formula = inputs.pop().unwrap();
    instantiated_proof(
        &query.expressions,
        rule,
        conclusion,
        meaning,
        &major,
        &term,
        &ty,
        formula,
        judgment,
    )
}
#[allow(clippy::too_many_arguments)]
pub(super) fn instantiated_proof(
    codec: &ExprDatatype,
    rule: ProofRule,
    conclusion: &Datatype,
    meaning: &Expr<()>,
    major: &Datatype,
    term: &Datatype,
    ty: &Datatype,
    formula: ProofInput,
    judgment: ProofInput,
) -> Result<NaturalDeductionProof, SearchError> {
    let invalid = || SearchError::InvalidModel("invalid quantified inference".into());
    let (quantified, opened, op) = if rule == ProofRule::UniversalElimination {
        (major, conclusion, Finop::Forall)
    } else {
        (conclusion, major, Finop::Exists)
    };
    let (guard, domain, body) = codec.binder(quantified, op)?;
    if guard.simplify().as_bool() != Some(true)
        || domain.simplify() != ty.simplify()
        || !codec
            .replay_matches(&body.simplify(), &term.simplify(), opened)
            .map_err(model_error)?
    {
        return Err(invalid());
    }
    let quantified = if op == Finop::Forall {
        formula.conclusion()
    } else {
        meaning
    };
    let RawExpr::Finop(_, values) = &quantified.raw else {
        return Err(invalid());
    };
    let RawExpr::Binop(Binop::ElementOf, variable, _) = &values.first().ok_or_else(invalid)?.raw
    else {
        return Err(invalid());
    };
    let RawExpr::Variable(variable) = &variable.raw else {
        return Err(invalid());
    };
    let assignments = BTreeMap::from([(
        variable.clone(),
        codec.surface(&term.simplify()).map_err(model_error)?,
    )]);
    if op == Finop::Forall {
        Ok(NaturalDeductionProof::UniversalElimination {
            source: formula,
            premises: vec![judgment],
            assignments,
        })
    } else {
        Ok(NaturalDeductionProof::ExistentialIntroduction {
            premises: vec![formula, judgment],
            assignments,
        })
    }
}

pub(super) fn decode_owners(
    query: &Query<'_>,
    slots: &[Datatype],
    model: Option<&z3::Model>,
) -> Result<BTreeMap<usize, usize>, SearchError> {
    let invalid = || SearchError::InvalidModel("invalid declaration ownership".into());
    let mut owners = BTreeMap::new();
    let mut declarations = BTreeSet::new();
    for (index, slot) in slots.iter().enumerate() {
        match query
            .proofs
            .inspect(slot, &query.expressions)
            .map_err(model_error)?
        {
            ProofNode::VariableDeclaration { .. } | ProofNode::CaseDeclaration { .. } => {
                declarations.insert(index);
            }
            ProofNode::Inference { rule, premises, .. } => {
                let edges = query
                    .proofs
                    .read_edges(&premises, query.limits.max_premises)
                    .map_err(model_error)?;
                let expected = match rule {
                    ProofRule::UniversalIntroduction => Some((0, 2)),
                    ProofRule::ExistentialElimination => Some((1, 3)),
                    _ => None,
                };
                if expected.is_some_and(|(_, count)| edges.len() != count) {
                    return Err(invalid());
                }
                for (position, (use_as, child)) in edges.iter().enumerate() {
                    if *use_as != rule.premise_use(position) {
                        return Err(invalid());
                    }
                    if expected.is_some_and(|(owner, _)| position == owner) {
                        let child_index = if query.routing.is_some() {
                            let model = model.ok_or_else(invalid)?;
                            let Some(SourceIndex::Slot(child_index)) =
                                query.selected_source(model, Some((index, position)), child)?
                            else {
                                return Err(invalid());
                            };
                            child_index
                        } else {
                            slots
                                .iter()
                                .position(|slot| slot == child)
                                .ok_or_else(invalid)?
                        };
                        let kind = query
                            .proofs
                            .inspect(child, &query.expressions)
                            .map_err(model_error)?;
                        if !matches!(
                            (rule, kind),
                            (
                                ProofRule::UniversalIntroduction,
                                ProofNode::VariableDeclaration { .. }
                            ) | (
                                ProofRule::ExistentialElimination,
                                ProofNode::CaseDeclaration { .. }
                            )
                        ) || owners.insert(child_index, index).is_some()
                        {
                            return Err(invalid());
                        }
                    }
                }
            }
            ProofNode::Unused => (),
            _ => return Err(invalid()),
        }
    }
    if declarations.contains(&0) || declarations != owners.keys().copied().collect() {
        return Err(invalid());
    }
    Ok(owners)
}

pub(super) fn judgment_formula(
    expressions: &ExprDatatype,
    term: &Datatype,
    ty: &Datatype,
) -> Result<Expr<()>, SearchError> {
    Ok(Expr::new(RawExpr::Binop(
        Binop::ElementOf,
        expressions.surface(term).map_err(model_error)?,
        Expr::new(RawExpr::Type(
            expressions.surface_type(ty).map_err(model_error)?,
        )),
    )))
}

pub(super) fn decode_declaration_use(
    decoder: &mut Decoder<'_, '_>,
    value: &Datatype,
    output: PremiseUse,
    formula: Expr<()>,
    selected: Option<SourceIndex>,
) -> Result<(ProofInput, BTreeSet<usize>), SearchError> {
    let slot = decoder
        .slot_of(value, selected)
        .filter(|slot| decoder.owners.contains_key(slot))
        .ok_or_else(|| SearchError::InvalidModel("local declaration has no owner".into()))?;
    let identity = decoder.query.declaration_identity(slot, output);
    let assumption = decoder.assumption_id(identity);
    Ok((
        ProofInput::local(formula, NaturalDeductionProof::Assumption { assumption }),
        BTreeSet::from([identity]),
    ))
}

pub(super) fn decode_owner(
    decoder: &mut Decoder<'_, '_>,
    owner: usize,
    rule: ProofRule,
    conclusion: &Datatype,
    children: &[Datatype],
    sources: &[Option<SourceIndex>],
    remaining: usize,
) -> Result<(ProofInput, BTreeSet<usize>), SearchError> {
    let query = decoder.query;
    let codec = &query.expressions;
    let invalid = || SearchError::InvalidModel("invalid eigenvariable inference".into());
    let (major, declaration, branch, operator) = match (rule, children) {
        (ProofRule::UniversalIntroduction, [declaration, branch]) => {
            (None, declaration, branch, Finop::Forall)
        }
        (ProofRule::ExistentialElimination, [major, declaration, branch]) => {
            (Some(major), declaration, branch, Finop::Exists)
        }
        _ => return Err(invalid()),
    };
    let declaration_position = usize::from(major.is_some());
    let decl_slot = decoder
        .slot_of(declaration, sources[declaration_position])
        .filter(|slot| decoder.owners.get(slot) == Some(&owner))
        .ok_or_else(invalid)?;
    let nonce_slot = if major.is_some() { owner } else { decl_slot };
    let witness = codec.nonce_name(nonce_slot).map_err(model_error)?.clone();
    let (term, ty, case_formula) = match query
        .proofs
        .inspect(declaration, codec)
        .map_err(model_error)?
    {
        ProofNode::VariableDeclaration { term, ty } if major.is_none() => (term, ty, None),
        ProofNode::CaseDeclaration {
            conclusion,
            term,
            ty,
        } if major.is_some() => (term, ty, Some(conclusion)),
        _ => return Err(invalid()),
    };
    let branch_formula = query.proofs.conclusion(branch)?.simplify();
    let quantified = major
        .map(|proof| query.proofs.conclusion(proof).map(|expr| expr.simplify()))
        .transpose()?
        .unwrap_or_else(|| conclusion.clone());
    let (guard, domain, body) = codec.binder(&quantified, operator)?;
    let opened = case_formula.as_ref().unwrap_or(&branch_formula);
    if guard.simplify().as_bool() != Some(true)
        || term != codec.nonce(nonce_slot)
        || domain.simplify() != ty
        || !codec
            .replay_matches(&body.simplify(), &term, opened)
            .map_err(model_error)?
        || codec.occurs(&quantified, nonce_slot).map_err(model_error)?
        || codec.occurs(conclusion, nonce_slot).map_err(model_error)?
        || (major.is_some() && branch_formula != *conclusion)
    {
        return Err(invalid());
    }

    let (branch, mut dependencies) = decoder.decode_routed(
        branch,
        remaining - 1,
        PremiseUse::Formula,
        sources[declaration_position + 1],
    )?;
    let formula_identity = query.declaration_identity(decl_slot, PremiseUse::Formula);
    let judgment_identity = query.declaration_identity(decl_slot, PremiseUse::Judgment);
    let mut discharged_formulas = BTreeMap::new();
    if let Some(formula) = case_formula
        && dependencies.remove(&formula_identity)
    {
        discharged_formulas.insert(
            decoder.assumption_id(formula_identity),
            codec.surface(&formula).map_err(model_error)?,
        );
    }
    if dependencies.remove(&judgment_identity) {
        discharged_formulas.insert(
            decoder.assumption_id(judgment_identity),
            judgment_formula(codec, &term, &ty)?,
        );
    }
    let source = major
        .map(|major| decoder.decode_routed(major, remaining - 1, PremiseUse::Formula, sources[0]))
        .transpose()?;
    if let Some((_, major_dependencies)) = &source {
        if major_dependencies.contains(&formula_identity)
            || major_dependencies.contains(&judgment_identity)
        {
            return Err(invalid());
        }
        dependencies.extend(major_dependencies);
    }
    for &identity in &dependencies {
        let roots = if query.formula_assumption(identity) {
            vec![decoder.evaluate(&query.assumption_formulas[identity])?]
        } else {
            let slot = &decoder.slot_values[(identity - query.declaration_start) / 2];
            let (term, ty) = query.proofs.judgment_fields(slot);
            vec![term.simplify(), ty.simplify()]
        };
        for root in roots {
            if codec.occurs(&root, nonce_slot).map_err(model_error)? {
                return Err(SearchError::InvalidModel(
                    "eigenvariable occurs in an undischarged assumption".into(),
                ));
            }
        }
    }
    if decoder.read_bits(&query.dependencies[owner])? != dependencies {
        return Err(invalid());
    }
    let discharged = discharged_formulas.keys().copied().collect();
    let meaning = codec.surface(conclusion).map_err(model_error)?;
    let proof = if let Some((source, _)) = source {
        NaturalDeductionProof::ExistentialCaseElimination {
            source,
            case: branch,
            witness,
            witness_type: codec.surface_type(&ty).map_err(model_error)?,
            discharged,
            discharged_formulas,
        }
    } else {
        let RawExpr::Finop(_, fields) = &meaning.raw else {
            return Err(invalid());
        };
        let RawExpr::Binop(Binop::ElementOf, declaration, _) = &fields[0].raw else {
            return Err(invalid());
        };
        let RawExpr::Variable(variable) = &declaration.raw else {
            return Err(invalid());
        };
        NaturalDeductionProof::UniversalIntroduction {
            premise: branch,
            assignments: BTreeMap::from([(variable.clone(), witness)]),
            discharged,
            discharged_formulas,
        }
    };
    Ok((ProofInput::local(meaning, proof), dependencies))
}
