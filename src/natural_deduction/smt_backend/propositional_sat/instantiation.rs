//! The single source pick at premise 1 supplies both roots and the dependency
//! identity of its judgment. A declaration supplies a nonce leaf as its term.
use super::*;

pub(super) struct Judgment {
    pub seed: quantifier::Seed,
    pub term: Tree,
    ty: Tree,
}

impl Judgment {
    pub(super) fn bounded(
        seeds: Vec<quantifier::Seed>,
        codec: &ExprDatatype,
        syntax: &Syntax,
        bounds: ExpressionLimits,
    ) -> Result<Vec<Self>, SearchError> {
        let mut judgments = Vec::new();
        let mut seen = std::collections::HashSet::new();
        for seed in seeds {
            let term = Tree::ground(&seed.term, codec, syntax, bounds.term)?;
            let ty = Tree::ground(&seed.ty, codec, syntax, bounds.ty)?;
            if let (Some(term), Some(ty)) = (term, ty)
                && seen.insert((seed.term.clone(), seed.ty.clone()))
            {
                judgments.push(Self { seed, term, ty });
            }
        }
        Ok(judgments)
    }
}

impl SatQuery<'_> {
    /// Operand 1 is shared across ordinary comparisons and the binder-body
    /// opening. The source of its replacement is selected by the proof rule.
    pub(super) fn rule_operands(
        &self,
        i: usize,
        instantiate: &Bool,
        major: &Tree,
        layout: &tree::Layout,
        inputs: &[(Bool, Tree)],
    ) -> Vec<Tree> {
        let solver = &self.solver;
        let arity = self.limits.max_finop_arity;
        let cap = major.capacity();
        let slot = &self.slots[i];
        if inputs.len() < 2
            || ![
                UniversalElimination,
                ExistentialIntroduction,
                UniversalIntroduction,
                ExistentialElimination,
            ]
            .into_iter()
            .any(|rule| self.enabled_rules.contains(rule))
        {
            return (0..arity.max(2))
                .map(|p| major.operand(p, layout))
                .collect();
        }
        let witness = (0..self.slots.len())
            .map(|j| {
                if j == i {
                    self.rule(i, ExistentialElimination).clone()
                } else {
                    self.owns(i, j, UniversalIntroduction)
                }
            })
            .collect::<Vec<_>>();
        let bounds = self.limits.expressions;
        // Both roots are fixed by the same certified or local judgment pick.
        let term = Tree::record(&self.syntax, bounds.term);
        let domain = Tree::record(&self.syntax, bounds.ty);
        self.route_judgment(i, instantiate, &term, &domain);
        let opening = Bool::or(&[instantiate.clone(), Bool::or(&witness)]);
        let replacement = term.replacement_label(&self.syntax, &witness, instantiate);
        let (opened, sites) = major.opening_fields(&self.syntax, layout, &opening, &replacement);
        let args = (0..arity.max(2))
            .map(|p| {
                if p == 1 {
                    opened.operand(p, layout)
                } else {
                    major.operand(p, layout)
                }
            })
            .collect::<Vec<_>>();
        solver.assert(instantiate.implies(args[0].same(&domain)));
        let result = Tree::record(&self.syntax, cap);
        solver.assert(
            self.rule(i, UniversalElimination)
                .implies(result.same(&slot.output)),
        );
        solver.assert(
            self.rule(i, ExistentialIntroduction)
                .implies(result.same(&inputs[0].1)),
        );
        let leaf_match = args[1].same(&result);
        let matches = if self
            .judgments
            .iter()
            .any(|j| j.term.compound().as_bool() == Some(true))
        {
            term.compound().ite(
                &opened.compound_opening(layout, &sites, &term, &result),
                &leaf_match,
            )
        } else {
            leaf_match
        };
        solver.assert(instantiate.implies(matches));

        args
    }

    pub(super) fn route_judgment(&self, i: usize, enabled: &Bool, term: &Tree, ty: &Tree) {
        for (&source, pick) in self.routing.picks(Some((i, 1))) {
            let guard = Bool::and(&[enabled.clone(), pick.clone()]);
            let matches = match source {
                SourceIndex::Leaf(_) => continue, // routed_bits excludes formula leaves
                SourceIndex::Judgment(k) => {
                    let j = &self.judgments[k];
                    Bool::and(&[term.same(&j.term), ty.same(&j.ty)])
                }
                SourceIndex::Slot(j) => {
                    let nonces = (0..self.slots.len())
                        .map(|k| self.term_nonce(j, k))
                        .collect::<Vec<_>>();
                    Bool::and(&[
                        term.same(&Tree::nonce_term(&self.syntax, &nonces)),
                        ty.same(&self.slots[j].ty),
                    ])
                }
            };
            self.solver.assert(guard.implies(matches));
        }
    }

    pub(super) fn read_judgment(
        &self,
        model: &z3::Model,
        source: SourceIndex,
        owners: &[Option<(usize, ProofRule)>],
        ids: &mut BTreeMap<usize, AssumptionId>,
        variables: &mut BTreeSet<Variable>,
    ) -> Result<(Datatype, Datatype, ProofInput, BTreeSet<usize>), SearchError> {
        match source {
            SourceIndex::Judgment(k) => {
                let seed = &self.judgments[k].seed;
                let meaning = quantifier::checked_judgment_formula(
                    self.context,
                    &self.codec,
                    &seed.term,
                    &seed.ty,
                )?;
                variables.extend(seed.variables.iter().cloned());
                Ok((
                    seed.term.clone(),
                    seed.ty.clone(),
                    ProofInput::local(meaning, NaturalDeductionProof::External),
                    seed.dependencies.clone(),
                ))
            }
            SourceIndex::Slot(j) => {
                let (owner, rule) = owners[j]
                    .ok_or_else(|| invalid("judgment source must be an owned declaration"))?;
                let term = self.codec.nonce(if rule == UniversalIntroduction {
                    j
                } else {
                    owner
                });
                let ty = self.slots[j].ty.read(model, &self.syntax, &self.codec)?;
                let index = self.declaration_start + 2 * j + 1;
                let id = *ids
                    .entry(index)
                    .or_insert_with(|| AssumptionId(super::super::super::context::fresh()));
                let meaning = quantifier::judgment_formula(&self.codec, &term, &ty)?;
                Ok((
                    term,
                    ty,
                    ProofInput::local(
                        meaning,
                        NaturalDeductionProof::Assumption { assumption: id },
                    ),
                    BTreeSet::from([index]),
                ))
            }
            SourceIndex::Leaf(_) => Err(invalid("expected a judgment premise")),
        }
    }
}
