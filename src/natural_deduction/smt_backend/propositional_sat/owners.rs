//! Constraints and independent replay for the two declaration-owning inferences.
use super::*;
impl SatQuery<'_> {
    pub(super) fn owns(&self, i: usize, j: usize, rule: ProofRule) -> Bool {
        let p = usize::from(rule == ExistentialElimination);
        if j <= i || p >= premise_width(self.limits) {
            return Bool::from_bool(false);
        }
        Bool::and(&[
            self.rule(i, rule).clone(),
            self.routing.picks(Some((i, p)))[&SourceIndex::Slot(j)].clone(),
        ])
    }
    // A declaration's judgment term is always a leaf, including at term budget
    // zero. Its value is fixed by its unique owner and needs no occurrence row.
    pub(super) fn term_nonce(&self, decl: usize, nonce: usize) -> Bool {
        if decl == nonce {
            self.slots[decl].variable.clone()
        } else {
            self.owns(nonce, decl, ExistentialElimination)
        }
    }
    pub(super) fn ownership(&self) {
        for (j, slot) in self.slots.iter().enumerate() {
            for (rule, decl) in [
                (UniversalIntroduction, &slot.variable),
                (ExistentialElimination, &slot.case),
            ] {
                let owners = (0..j).map(|i| self.owns(i, j, rule)).collect::<Vec<_>>();
                choose(&self.solver, decl, &owners);
            }
            let declaration = Bool::or(&[slot.case.clone(), slot.variable.clone()]);
            for (a, bit) in slot.dependencies.iter().enumerate() {
                let expected = if a == self.declaration_start + 2 * j {
                    slot.case.clone()
                } else {
                    Bool::from_bool(false)
                };
                self.solver.assert(declaration.implies(bit.eq(expected)));
            }
            let available = Bool::or(&[
                slot.variable.clone(),
                self.rule(j, ExistentialElimination).clone(),
            ]);
            for tree in self
                .assumptions
                .iter()
                .flatten()
                .chain(self.slots.iter().map(|s| &s.ty))
            {
                self.solver
                    .assert(tree.occurs(&self.syntax, j).implies(&available));
            }
        }
    }
    pub(super) fn owner_constraints(
        &self,
        i: usize,
        rule: ProofRule,
        tag: &Bool,
        domain: &Tree,
        major: &Tree,
        deps: &[Vec<Bool>],
    ) {
        let exists = rule == ExistentialElimination;
        // The premise-shape clauses already disable rules wider than the query.
        if deps.len() < if exists { 3 } else { 2 } {
            return;
        }
        let owner_position = usize::from(exists);
        let owners: Vec<_> = (0..self.slots.len())
            .map(|j| self.owns(i, j, rule))
            .collect();
        self.solver.assert(tag.implies(Bool::or(&owners)));
        for (j, owns) in owners.iter().enumerate() {
            self.solver
                .assert(owns.implies(domain.same(&self.slots[j].ty)));
        }
        let slot = &self.slots[i];
        for (nonce, owns) in owners.iter().enumerate() {
            let pick = if exists {
                Bool::from_bool(i == nonce)
            } else {
                owns.clone()
            };
            let guard = Bool::and(&[tag.clone(), pick]);
            self.solver
                .assert(guard.implies(slot.output.occurs(&self.syntax, nonce).not()));
            if exists {
                self.solver
                    .assert(guard.implies(major.occurs(&self.syntax, nonce).not()));
            }
            for (a, bit) in slot.dependencies.iter().enumerate() {
                let occurs = if a >= self.declaration_start && (a - self.declaration_start) % 2 == 1
                {
                    let j = (a - self.declaration_start) / 2;
                    Bool::or(&[
                        self.term_nonce(j, nonce),
                        self.slots[j].ty.occurs(&self.syntax, nonce),
                    ])
                } else {
                    self.assumptions[a]
                        .as_ref()
                        .map(|t| t.occurs(&self.syntax, nonce))
                        .unwrap_or_else(|| Bool::from_bool(false))
                };
                self.solver
                    .assert(Bool::and(&[guard.clone(), bit.clone()]).implies(occurs.not()));
            }
        }
        for (a, bit) in slot.dependencies.iter().enumerate() {
            let local = a.checked_sub(self.declaration_start);
            let discharged = local
                .filter(|v| exists || v % 2 == 1)
                .map(|v| owners[v / 2].clone())
                .unwrap_or_else(|| Bool::from_bool(false));
            let branch = Bool::and(&[deps[owner_position + 1][a].clone(), discharged.not()]);
            let retained = if exists {
                self.solver
                    .assert(Bool::and(&[tag.clone(), discharged]).implies(deps[0][a].not()));
                Bool::or(&[branch, deps[0][a].clone()])
            } else {
                branch
            };
            self.solver.assert(tag.implies(bit.eq(retained)));
        }
    }

    pub(super) fn decode_owners(
        &self,
        model: &z3::Model,
    ) -> Result<Vec<Option<(usize, ProofRule)>>, SearchError> {
        let mut owners = vec![None; self.slots.len()];
        for (i, slot) in self.slots.iter().enumerate() {
            for (rule, position) in [(UniversalIntroduction, 0), (ExistentialElimination, 1)] {
                if !truth(model, self.rule(i, rule)) {
                    continue;
                }
                let count = if rule == UniversalIntroduction { 2 } else { 3 };
                if count > premise_width(self.limits) {
                    return Err(invalid("missing owner position"));
                }
                for p in 0..premise_width(self.limits) {
                    if self
                        .routing
                        .picks(Some((i, p)))
                        .values()
                        .any(|bit| truth(model, bit))
                        != (p < count)
                    {
                        return Err(invalid("incorrect owner arity"));
                    }
                }
                let SourceIndex::Slot(j) = self.routing.selected(model, Some((i, position)))?
                else {
                    return Err(invalid("owner requires declaration"));
                };
                let correct = if rule == UniversalIntroduction {
                    &self.slots[j].variable
                } else {
                    &self.slots[j].case
                };
                if j <= i || !truth(model, correct) || owners[j].replace((i, rule)).is_some() {
                    return Err(invalid("invalid declaration owner"));
                }
            }
            if truth(model, &slot.case) || truth(model, &slot.variable) {
                if (0..premise_width(self.limits)).any(|p| {
                    self.routing
                        .picks(Some((i, p)))
                        .values()
                        .any(|pick| truth(model, pick))
                }) {
                    return Err(invalid("declaration has children"));
                }
                if i == 0 || owners[i].is_none() {
                    return Err(invalid("unowned declaration"));
                }
            }
        }
        Ok(owners)
    }
    #[allow(clippy::too_many_arguments)]
    pub(super) fn replay_owner(
        &self,
        model: &z3::Model,
        i: usize,
        j: usize,
        rule: ProofRule,
        raw: &Datatype,
        conclusion: &Expr<()>,
        branch_raw: Datatype,
        (branch, mut deps): Evidence,
        major: Option<Evidence>,
        owners: &[Option<(usize, ProofRule)>],
        ids: &mut BTreeMap<usize, AssumptionId>,
    ) -> Result<(NaturalDeductionProof, BTreeSet<usize>), SearchError> {
        let exists = rule == ExistentialElimination;
        let quantified = if exists {
            self.selected_formula(model, Some((i, 0)))?
        } else {
            raw.clone()
        };
        let (guard, domain, body) = self.codec.binder(
            &quantified,
            if exists { Finop::Exists } else { Finop::Forall },
        )?;
        let ty = self.slots[j].ty.read(model, &self.syntax, &self.codec)?;
        let opened = if exists {
            self.slots[j]
                .output
                .read(model, &self.syntax, &self.codec)?
        } else {
            branch_raw.clone()
        };
        let nonce = if exists { i } else { j };
        if guard.simplify().as_bool() != Some(true)
            || domain.simplify() != ty
            || !self
                .codec
                .replay_matches(&body.simplify(), &self.codec.nonce(nonce), &opened)?
            || self.codec.occurs(raw, nonce)?
            || self.codec.occurs(&quantified, nonce)?
            || (exists && branch_raw != raw)
        {
            return Err(invalid("invalid binder opening, domain or freshness"));
        }
        let a = self.declaration_start + 2 * j;
        let mut discharged_formulas = BTreeMap::new();
        if exists && deps.remove(&a) {
            discharged_formulas.insert(ids[&a], self.codec.surface(&opened)?);
        }
        if deps.remove(&(a + 1)) {
            let id = *ids
                .entry(a + 1)
                .or_insert_with(|| AssumptionId(super::super::context::fresh()));
            discharged_formulas.insert(
                id,
                quantifier::judgment_formula(&self.codec, &self.codec.nonce(nonce), &ty)?,
            );
        }
        let discharged = discharged_formulas.keys().copied().collect();
        let witness = self.codec.nonce_name(nonce)?.clone();
        let proof = if let Some((source, set)) = major {
            if set.contains(&a) || set.contains(&(a + 1)) {
                return Err(invalid("case-dependent existential major"));
            }
            deps.extend(set);
            NaturalDeductionProof::ExistentialCaseElimination {
                source,
                case: branch,
                witness,
                witness_type: self.codec.surface_type(&ty)?,
                discharged,
                discharged_formulas,
            }
        } else {
            let RawExpr::Finop(_, fields) = &conclusion.raw else {
                return Err(invalid("expected universal binder"));
            };
            let RawExpr::Binop(_, name, _) = &fields[0].raw else {
                return Err(invalid("expected typed declaration"));
            };
            let RawExpr::Variable(v) = &name.raw else {
                return Err(invalid("expected binder name"));
            };
            NaturalDeductionProof::UniversalIntroduction {
                premise: branch,
                assignments: BTreeMap::from([(v.clone(), witness)]),
                discharged,
                discharged_formulas,
            }
        };
        for &id in &deps {
            if let Some(tree) = &self.assumptions[id] {
                if self
                    .codec
                    .occurs(&tree.read(model, &self.syntax, &self.codec)?, nonce)?
                {
                    return Err(invalid("escaping nonce in assumption"));
                }
            } else if id >= self.declaration_start {
                let index = (id - self.declaration_start) / 2;
                let (owner, rule) =
                    owners[index].ok_or_else(|| invalid("invalid retained judgment"))?;
                if (if rule == UniversalIntroduction {
                    index
                } else {
                    owner
                }) == nonce
                    || self.codec.occurs(
                        &self.slots[index]
                            .ty
                            .read(model, &self.syntax, &self.codec)?,
                        nonce,
                    )?
                {
                    return Err(invalid("escaping nonce in judgment"));
                }
            }
        }
        Ok((proof, deps))
    }
}
