//! Datatype-only fragments for bounded proof DAGs with canonical BFS slots. These helpers build
//! constraints but do not assert them, invoke a solver, or establish premises.
use super::{
    Error, ExprDatatype,
    schema::{app, field, tag},
};
use crate::Finop;
use z3::{
    DatatypeAccessor, DatatypeBuilder, DatatypeSort, Symbol,
    ast::{Ast, Bool, Datatype, Dynamic},
    datatype_builder::create_datatypes,
};

/// Immediate selector edges, guarded by the constructor owning each selector.
/// A missing result-sort match is false; an unregistered parent sort is an error.
pub fn selector_child(
    datatypes: &[&DatatypeSort],
    parent: &Dynamic,
    child: &Dynamic,
) -> Result<Bool, Error> {
    let sort = datatypes
        .iter()
        .find(|s| s.sort == parent.get_sort())
        .ok_or(Error::UnregisteredDatatype)?;
    let mut cases = Vec::new();
    for variant in &sort.variants {
        let guard = variant.tester.apply(&[parent]).as_bool().unwrap();
        for selector in &variant.accessors {
            let selected = selector.apply(&[parent]);
            if selected.get_sort() == child.get_sort() {
                cases.push(Bool::and(&[guard.clone(), selected.eq(child)]));
            }
        }
    }
    Ok(Bool::or(&cases))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofRule {
    AndIntroduction,
    AndElimination,
    OrIntroduction,
    OrElimination,
    ImplicationIntroduction,
    ImplicationElimination,
    UniversalElimination,
    ExistentialIntroduction,
    UniversalIntroduction,
    ExistentialElimination,
    EqualityReflexivity,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PremiseUse {
    Formula,
    Judgment,
    Owner,
}

impl ProofRule {
    pub(crate) fn premise_use(self, position: usize) -> PremiseUse {
        match (self, position) {
            (Self::UniversalElimination | Self::ExistentialIntroduction, 1) => PremiseUse::Judgment,
            (Self::UniversalIntroduction, 0) | (Self::ExistentialElimination, 1) => {
                PremiseUse::Owner
            }
            _ => PremiseUse::Formula,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssumptionRef {
    Ambient(u64),
    Temporary(u64),
}

/// One evaluated constructor layer; children remain SMT values.
#[derive(Clone, Debug)]
pub enum ProofNode {
    Unused,
    Assumption {
        conclusion: Datatype,
        source: AssumptionRef,
    },
    Established {
        conclusion: Datatype,
        source: u64,
    },
    Judgment {
        term: Datatype,
        ty: Datatype,
    },
    VariableDeclaration {
        term: Datatype,
        ty: Datatype,
    },
    CaseDeclaration {
        conclusion: Datatype,
        term: Datatype,
        ty: Datatype,
    },
    Inference {
        conclusion: Datatype,
        rule: ProofRule,
        premises: Datatype,
    },
}

/// Pure Boolean sequential threshold counter, retaining QF_DT.
pub fn at_most(bits: &[Bool], bound: usize) -> Bool {
    if bound >= bits.len() {
        return Bool::from_bool(true);
    }
    if bound == 0 {
        return Bool::and(&bits.iter().map(Bool::not).collect::<Vec<_>>());
    }
    let mut thresholds = vec![Bool::from_bool(false); bound + 2];
    thresholds[0] = Bool::from_bool(true);
    let mut constraints = Vec::new();
    for bit in bits {
        let mut next = vec![Bool::from_bool(true)];
        for k in 1..thresholds.len() {
            let value = Bool::fresh_const("dependency_threshold");
            constraints.push(value.eq(Bool::or(&[
                thresholds[k].clone(),
                Bool::and(&[bit.clone(), thresholds[k - 1].clone()]),
            ])));
            next.push(value);
        }
        thresholds = next;
    }
    constraints.push(thresholds[bound + 1].not());
    Bool::and(&constraints)
}

pub(crate) struct PremisePosition {
    pub(crate) present: Bool,
    pub(crate) child: Datatype,
    pub(crate) last: Bool,
}

pub struct ProofDatatype {
    proof: DatatypeSort,
    list: DatatypeSort,
    rule: DatatypeSort,
    expression: z3::Sort,
    assumption: DatatypeSort,
    edge_tags: Option<[Datatype; 3]>,
}
impl ProofDatatype {
    pub fn new(namespace: &str, expressions: &ExprDatatype) -> Self {
        let proof_name = format!("{namespace}.Proof");
        let list_name = format!("{namespace}.ProofList");
        let rule_name = format!("{namespace}.ProofRule");
        let assumption_name = format!("{namespace}.AssumptionRef");
        let proof = DatatypeBuilder::new(proof_name.clone())
            .variant(&format!("{namespace}.Unused"), vec![])
            .variant(
                &format!("{namespace}.Assumption"),
                vec![
                    (
                        &format!("{namespace}.Assumption_conclusion"),
                        DatatypeAccessor::sort(expressions.sort().sort.clone()),
                    ),
                    (
                        &format!("{namespace}.Assumption_source"),
                        DatatypeAccessor::datatype(assumption_name.clone()),
                    ),
                ],
            )
            .variant(
                &format!("{namespace}.Established"),
                vec![
                    (
                        &format!("{namespace}.Established_conclusion"),
                        DatatypeAccessor::sort(expressions.sort().sort.clone()),
                    ),
                    (
                        &format!("{namespace}.Established_source"),
                        DatatypeAccessor::sort(expressions.schema.natural.sort.clone()),
                    ),
                ],
            )
            .variant(
                &format!("{namespace}.Inference"),
                vec![
                    (
                        &format!("{namespace}.Inference_conclusion"),
                        DatatypeAccessor::sort(expressions.sort().sort.clone()),
                    ),
                    (
                        &format!("{namespace}.Inference_rule"),
                        DatatypeAccessor::datatype(rule_name.clone()),
                    ),
                    (
                        &format!("{namespace}.Inference_premises"),
                        DatatypeAccessor::datatype(list_name.clone()),
                    ),
                ],
            );
        let assumption = DatatypeBuilder::new(assumption_name)
            .variant(
                &format!("{namespace}.Ambient"),
                vec![(
                    &format!("{namespace}.Ambient_index"),
                    DatatypeAccessor::sort(expressions.schema.natural.sort.clone()),
                )],
            )
            .variant(
                &format!("{namespace}.Temporary"),
                vec![(
                    &format!("{namespace}.Temporary_index"),
                    DatatypeAccessor::sort(expressions.schema.natural.sort.clone()),
                )],
            );
        let proof = if expressions.is_scoped() {
            proof
                .variant(
                    &format!("{namespace}.Judgment"),
                    vec![
                        (
                            &format!("{namespace}.Judgment_term"),
                            DatatypeAccessor::sort(expressions.sort().sort.clone()),
                        ),
                        (
                            &format!("{namespace}.Judgment_type"),
                            DatatypeAccessor::sort(expressions.schema.ty.sort.clone()),
                        ),
                    ],
                )
                .variant(
                    &format!("{namespace}.VariableDeclaration"),
                    vec![
                        (
                            &format!("{namespace}.VariableDeclaration_term"),
                            DatatypeAccessor::sort(expressions.sort().sort.clone()),
                        ),
                        (
                            &format!("{namespace}.VariableDeclaration_type"),
                            DatatypeAccessor::sort(expressions.schema.ty.sort.clone()),
                        ),
                    ],
                )
                .variant(
                    &format!("{namespace}.CaseDeclaration"),
                    vec![
                        (
                            &format!("{namespace}.CaseDeclaration_formula"),
                            DatatypeAccessor::sort(expressions.sort().sort.clone()),
                        ),
                        (
                            &format!("{namespace}.CaseDeclaration_term"),
                            DatatypeAccessor::sort(expressions.sort().sort.clone()),
                        ),
                        (
                            &format!("{namespace}.CaseDeclaration_type"),
                            DatatypeAccessor::sort(expressions.schema.ty.sort.clone()),
                        ),
                    ],
                )
        } else {
            proof
        };
        let head = format!("{namespace}.Cons_head");
        let tail = format!("{namespace}.Cons_tail");
        let role = format!("{namespace}.Cons_output");
        let mut fields = vec![
            (head.as_str(), DatatypeAccessor::datatype(proof_name)),
            (tail.as_str(), DatatypeAccessor::datatype(list_name.clone())),
        ];
        let edge_tags = expressions.is_scoped().then(|| {
            fields.push((
                role.as_str(),
                DatatypeAccessor::sort(expressions.schema.natural.sort.clone()),
            ));
            [
                expressions.natural(0),
                expressions.natural(1),
                expressions.natural(2),
            ]
        });
        let list = DatatypeBuilder::new(list_name)
            .variant(&format!("{namespace}.Nil"), vec![])
            .variant(&format!("{namespace}.Cons"), fields);
        let rule = DatatypeBuilder::new(rule_name)
            .variant(&format!("{namespace}.AndIntroduction"), vec![])
            .variant(&format!("{namespace}.AndElimination"), vec![])
            .variant(&format!("{namespace}.OrIntroduction"), vec![])
            .variant(&format!("{namespace}.OrElimination"), vec![])
            .variant(&format!("{namespace}.ImplicationIntroduction"), vec![])
            .variant(&format!("{namespace}.ImplicationElimination"), vec![]);
        let rule = rule.variant(&format!("{namespace}.EqualityReflexivity"), vec![]);
        let rule = if expressions.is_scoped() {
            rule.variant(&format!("{namespace}.UniversalElimination"), vec![])
                .variant(&format!("{namespace}.ExistentialIntroduction"), vec![])
                .variant(&format!("{namespace}.UniversalIntroduction"), vec![])
                .variant(&format!("{namespace}.ExistentialElimination"), vec![])
        } else {
            rule
        };
        let mut sorts = create_datatypes(vec![proof, list, rule, assumption]).into_iter();
        Self {
            proof: sorts.next().unwrap(),
            list: sorts.next().unwrap(),
            rule: sorts.next().unwrap(),
            assumption: sorts.next().unwrap(),
            expression: expressions.sort().sort.clone(),
            edge_tags,
        }
    }
    pub fn sort(&self) -> &DatatypeSort {
        &self.proof
    }
    pub fn datatypes(&self) -> [&DatatypeSort; 4] {
        [&self.proof, &self.list, &self.rule, &self.assumption]
    }
    pub fn constant(&self, name: impl Into<Symbol>) -> Datatype {
        Datatype::new_const(name, &self.proof.sort)
    }
    fn check(&self, node: &Datatype) -> Result<(), Error> {
        if node.get_sort() == self.proof.sort {
            Ok(())
        } else {
            Err(Error::WrongSort)
        }
    }
    fn tester(&self, node: &Datatype, variant: usize) -> Result<Bool, Error> {
        self.check(node)?;
        Ok(self.proof.variants[variant]
            .tester
            .apply(&[node])
            .as_bool()
            .unwrap())
    }
    pub fn is_unused(&self, node: &Datatype) -> Result<Bool, Error> {
        self.tester(node, 0)
    }
    pub fn is_leaf(&self, node: &Datatype) -> Result<Bool, Error> {
        let mut guards = vec![self.tester(node, 1)?, self.tester(node, 2)?];
        if self.proof.variants.len() > 4 {
            guards.push(self.is_judgment(node)?);
        }
        Ok(Bool::or(&guards))
    }
    pub fn is_inference(&self, node: &Datatype) -> Result<Bool, Error> {
        self.tester(node, 3)
    }
    pub(crate) fn is_judgment(&self, node: &Datatype) -> Result<Bool, Error> {
        if self.proof.variants.len() > 4 {
            self.tester(node, 4)
        } else {
            Ok(Bool::from_bool(false))
        }
    }

    pub(crate) fn applies_rule(&self, node: &Datatype, rule: ProofRule) -> Result<Bool, Error> {
        self.check(node)?;
        let tag = self.proof.variants[3].accessors[1]
            .apply(&[node])
            .as_datatype()
            .unwrap();
        Ok(Bool::and(&[
            self.is_inference(node)?,
            tag.eq(self.rule_value(rule)),
        ]))
    }

    pub(crate) fn is_variable_declaration(&self, node: &Datatype) -> Result<Bool, Error> {
        if self.proof.variants.len() > 5 {
            self.tester(node, 5)
        } else {
            Ok(Bool::from_bool(false))
        }
    }

    pub(crate) fn is_case_declaration(&self, node: &Datatype) -> Result<Bool, Error> {
        if self.proof.variants.len() > 6 {
            self.tester(node, 6)
        } else {
            Ok(Bool::from_bool(false))
        }
    }

    pub(crate) fn needs_slot(&self, node: &Datatype) -> Result<Bool, Error> {
        if self.proof.variants.len() == 4 {
            return self.is_inference(node);
        }
        Ok(Bool::or(&[
            self.is_inference(node)?,
            self.is_variable_declaration(node)?,
            self.is_case_declaration(node)?,
        ]))
    }

    pub(crate) fn has_formula(&self, node: &Datatype) -> Result<Bool, Error> {
        Ok(Bool::or(&[
            self.tester(node, 1)?,
            self.tester(node, 2)?,
            self.is_inference(node)?,
            self.is_case_declaration(node)?,
        ]))
    }

    pub(crate) fn has_judgment(&self, node: &Datatype) -> Result<Bool, Error> {
        Ok(Bool::or(&[
            self.is_judgment(node)?,
            self.is_variable_declaration(node)?,
            self.is_case_declaration(node)?,
        ]))
    }

    pub(crate) fn variable_declaration(&self, term: &Datatype, ty: &Datatype) -> Datatype {
        app(
            &self.proof,
            "VariableDeclaration",
            &[term.clone(), ty.clone()],
        )
    }

    pub(crate) fn case_declaration(
        &self,
        formula: &Datatype,
        term: &Datatype,
        ty: &Datatype,
    ) -> Datatype {
        app(
            &self.proof,
            "CaseDeclaration",
            &[formula.clone(), term.clone(), ty.clone()],
        )
    }

    pub(crate) fn judgment(&self, term: &Datatype, ty: &Datatype) -> Datatype {
        app(&self.proof, "Judgment", &[term.clone(), ty.clone()])
    }

    pub(crate) fn judgment_fields(&self, value: &Datatype) -> (Datatype, Datatype) {
        let select = |variant: usize, field: usize| {
            self.proof.variants[variant].accessors[field]
                .apply(&[value])
                .as_datatype()
                .unwrap()
        };
        let variable = self.is_variable_declaration(value).unwrap();
        let case = self.is_case_declaration(value).unwrap();
        (
            variable.ite(&select(5, 0), &case.ite(&select(6, 1), &select(4, 0))),
            variable.ite(&select(5, 1), &case.ite(&select(6, 2), &select(4, 1))),
        )
    }

    pub fn unused(&self) -> Datatype {
        app(&self.proof, "Unused", &[])
    }
    pub fn assumption(
        &self,
        conclusion: &Datatype,
        source: AssumptionRef,
        expressions: &ExprDatatype,
    ) -> Result<Datatype, Error> {
        self.check_expression(conclusion, expressions)?;
        let (name, index) = match source {
            AssumptionRef::Ambient(i) => ("Ambient", i),
            AssumptionRef::Temporary(i) => ("Temporary", i),
        };
        let reference = app(&self.assumption, name, &[expressions.natural(index)]);
        Ok(app(
            &self.proof,
            "Assumption",
            &[conclusion.clone(), reference],
        ))
    }
    pub fn established(
        &self,
        conclusion: &Datatype,
        source: u64,
        expressions: &ExprDatatype,
    ) -> Result<Datatype, Error> {
        self.check_expression(conclusion, expressions)?;
        Ok(app(
            &self.proof,
            "Established",
            &[conclusion.clone(), expressions.natural(source)],
        ))
    }
    fn check_expression(&self, value: &Datatype, expressions: &ExprDatatype) -> Result<(), Error> {
        if value.get_sort() == self.expression && expressions.sort().sort == self.expression {
            Ok(())
        } else {
            Err(Error::WrongSort)
        }
    }
    pub fn inference(
        &self,
        conclusion: &Datatype,
        rule: ProofRule,
        premises: &[Datatype],
    ) -> Result<Datatype, Error> {
        if conclusion.get_sort() != self.expression {
            return Err(Error::WrongSort);
        }
        if self.proof.variants.len() == 4
            && matches!(
                rule,
                ProofRule::UniversalElimination
                    | ProofRule::ExistentialIntroduction
                    | ProofRule::UniversalIntroduction
                    | ProofRule::ExistentialElimination
            )
        {
            return Err(Error::Unsupported(
                "quantifier rules require expression bounds",
            ));
        }
        let mut list = app(&self.list, "Nil", &[]);
        for (index, premise) in premises.iter().enumerate().rev() {
            self.check(premise)?;
            let mut fields = vec![premise.clone(), list];
            if let Some(tags) = &self.edge_tags {
                fields.push(tags[rule.premise_use(index) as usize].clone());
            }
            list = app(&self.list, "Cons", &fields);
        }
        let rule = self.rule_value(rule);
        Ok(app(
            &self.proof,
            "Inference",
            &[conclusion.clone(), rule, list],
        ))
    }
    fn rule_value(&self, rule: ProofRule) -> Datatype {
        match rule {
            ProofRule::EqualityReflexivity => app(&self.rule, "EqualityReflexivity", &[]),
            ProofRule::UniversalIntroduction => app(&self.rule, "UniversalIntroduction", &[]),
            ProofRule::ExistentialElimination => app(&self.rule, "ExistentialElimination", &[]),
            ProofRule::UniversalElimination => app(&self.rule, "UniversalElimination", &[]),
            ProofRule::ExistentialIntroduction => app(&self.rule, "ExistentialIntroduction", &[]),
            ProofRule::AndIntroduction => app(&self.rule, "AndIntroduction", &[]),
            ProofRule::AndElimination => app(&self.rule, "AndElimination", &[]),
            ProofRule::OrIntroduction => app(&self.rule, "OrIntroduction", &[]),
            ProofRule::OrElimination => app(&self.rule, "OrElimination", &[]),
            ProofRule::ImplicationIntroduction => app(&self.rule, "ImplicationIntroduction", &[]),
            ProofRule::ImplicationElimination => app(&self.rule, "ImplicationElimination", &[]),
        }
    }

    /// Symbolic conclusion selector. Callers must constrain the node not to be
    /// Unused; selectors on inapplicable constructors otherwise have no meaning.
    pub fn conclusion(&self, node: &Datatype) -> Result<Datatype, Error> {
        self.check(node)?;
        let select = |variant: usize| {
            self.proof.variants[variant].accessors[0]
                .apply(&[node])
                .as_datatype()
                .unwrap()
        };
        let ordinary = self.tester(node, 1)?.ite(
            &select(1),
            &self.tester(node, 2)?.ite(&select(2), &select(3)),
        );
        if self.proof.variants.len() == 4 {
            Ok(ordinary)
        } else {
            Ok(self.is_case_declaration(node)?.ite(&select(6), &ordinary))
        }
    }
    pub fn inspect(
        &self,
        value: &Datatype,
        expressions: &ExprDatatype,
    ) -> Result<ProofNode, Error> {
        if expressions.sort().sort != self.expression {
            return Err(Error::WrongSort);
        }
        match tag(value, &self.proof)?.as_str() {
            "Unused" => Ok(ProofNode::Unused),
            "Assumption" => {
                let reference = field(value, 1)?;
                let index = expressions.read_natural(&field(&reference, 0)?)?;
                let source = match tag(&reference, &self.assumption)?.as_str() {
                    "Ambient" => AssumptionRef::Ambient(index),
                    "Temporary" => AssumptionRef::Temporary(index),
                    _ => return Err(Error::Malformed("unknown assumption reference")),
                };
                Ok(ProofNode::Assumption {
                    conclusion: field(value, 0)?,
                    source,
                })
            }
            "Established" => Ok(ProofNode::Established {
                conclusion: field(value, 0)?,
                source: expressions.read_natural(&field(value, 1)?)?,
            }),
            "Judgment" => Ok(ProofNode::Judgment {
                term: field(value, 0)?,
                ty: field(value, 1)?,
            }),
            "VariableDeclaration" => Ok(ProofNode::VariableDeclaration {
                term: field(value, 0)?,
                ty: field(value, 1)?,
            }),
            "CaseDeclaration" => Ok(ProofNode::CaseDeclaration {
                conclusion: field(value, 0)?,
                term: field(value, 1)?,
                ty: field(value, 2)?,
            }),
            "Inference" => {
                let rule = match tag(&field(value, 1)?, &self.rule)?.as_str() {
                    "EqualityReflexivity" => ProofRule::EqualityReflexivity,
                    "UniversalIntroduction" => ProofRule::UniversalIntroduction,
                    "ExistentialElimination" => ProofRule::ExistentialElimination,
                    "UniversalElimination" => ProofRule::UniversalElimination,
                    "ExistentialIntroduction" => ProofRule::ExistentialIntroduction,
                    "AndIntroduction" => ProofRule::AndIntroduction,
                    "AndElimination" => ProofRule::AndElimination,
                    "OrIntroduction" => ProofRule::OrIntroduction,
                    "OrElimination" => ProofRule::OrElimination,
                    "ImplicationIntroduction" => ProofRule::ImplicationIntroduction,
                    "ImplicationElimination" => ProofRule::ImplicationElimination,
                    _ => return Err(Error::Malformed("unknown proof rule")),
                };
                Ok(ProofNode::Inference {
                    conclusion: field(value, 0)?,
                    rule,
                    premises: field(value, 2)?,
                })
            }
            _ => Err(Error::Malformed("unknown proof constructor")),
        }
    }
    /// Inspect an evaluated premise list without allowing an unbounded tail.
    pub fn read_premises(&self, value: &Datatype, capacity: usize) -> Result<Vec<Datatype>, Error> {
        Ok(self
            .read_edges(value, capacity)?
            .into_iter()
            .map(|(_, proof)| proof)
            .collect())
    }

    pub(crate) fn read_edges(
        &self,
        value: &Datatype,
        capacity: usize,
    ) -> Result<Vec<(PremiseUse, Datatype)>, Error> {
        let mut tail = value.clone();
        let mut result = Vec::new();
        loop {
            match tag(&tail, &self.list)?.as_str() {
                "Nil" => return Ok(result),
                "Cons" => (),
                _ => return Err(Error::Malformed("unknown premise-list constructor")),
            }
            let kind = if let Some(tags) = &self.edge_tags {
                let output = field(&tail, 2)?;
                [PremiseUse::Formula, PremiseUse::Judgment, PremiseUse::Owner]
                    .into_iter()
                    .zip(tags)
                    .find_map(|(role, tag)| (&output == tag).then_some(role))
                    .ok_or(Error::Malformed("unknown premise output"))?
            } else {
                PremiseUse::Formula
            };
            if result.len() == capacity {
                return Err(Error::Malformed("proof premise capacity exceeded"));
            }
            result.push((kind, field(&tail, 0)?));
            tail = field(&tail, 1)?;
        }
    }
    /// One local rule application; does not check how the premises were proved.
    pub fn and_introduction(
        &self,
        expressions: &ExprDatatype,
        premises: &[Datatype],
        parent: &Datatype,
    ) -> Result<Bool, Error> {
        self.check(parent)?;
        if expressions.sort().sort != self.expression {
            return Err(Error::WrongSort);
        }
        if premises.is_empty() {
            return Err(Error::Malformed(
                "conjunction introduction requires premises",
            ));
        }
        if expressions
            .max_finop_arity()
            .is_some_and(|max| premises.len() > max)
        {
            return Ok(Bool::from_bool(false));
        }
        let mut guards = Vec::new();
        let mut conclusions = Vec::new();
        for p in premises {
            guards.push(self.is_unused(p)?.not());
            conclusions.push(self.conclusion(p)?);
        }
        let conclusion = expressions.finite(Finop::And, &conclusions)?;
        guards.push(parent.eq(self.inference(
            &conclusion,
            ProofRule::AndIntroduction,
            premises,
        )?));
        Ok(Bool::and(&guards))
    }
    /// One n-ary conjunction-elimination rule, selecting any immediate operand.
    pub fn and_elimination(
        &self,
        expressions: &ExprDatatype,
        premise: &Datatype,
        parent: &Datatype,
    ) -> Result<Bool, Error> {
        let conclusion = self.conclusion(parent)?;
        let choices = expressions.finop_choices(&self.conclusion(premise)?, Finop::And)?;
        let member = Bool::or(
            &choices
                .into_iter()
                .map(|(present, value)| Bool::and(&[present, value.eq(&conclusion)]))
                .collect::<Vec<_>>(),
        );
        Ok(Bool::and(&[
            self.is_unused(premise)?.not(),
            member,
            parent.eq(self.inference(
                &conclusion,
                ProofRule::AndElimination,
                std::slice::from_ref(premise),
            )?),
        ]))
    }
    /// One n-ary disjunction-introduction rule, establishing any immediate disjunct.
    pub fn or_introduction(
        &self,
        expressions: &ExprDatatype,
        premise: &Datatype,
        parent: &Datatype,
    ) -> Result<Bool, Error> {
        let conclusion = self.conclusion(parent)?;
        let premise_conclusion = self.conclusion(premise)?;
        let choices = expressions.finop_choices(&conclusion, Finop::Or)?;
        let member = Bool::or(
            &choices
                .into_iter()
                .map(|(present, value)| Bool::and(&[present, value.eq(&premise_conclusion)]))
                .collect::<Vec<_>>(),
        );
        Ok(Bool::and(&[
            self.is_unused(premise)?.not(),
            member,
            parent.eq(self.inference(
                &conclusion,
                ProofRule::OrIntroduction,
                std::slice::from_ref(premise),
            )?),
        ]))
    }
    /// Case analysis over every immediate disjunct, in operand order.
    pub fn or_elimination(
        &self,
        expressions: &ExprDatatype,
        disjunction: &Datatype,
        cases: &[Datatype],
        parent: &Datatype,
    ) -> Result<Bool, Error> {
        self.check(parent)?;
        if cases.is_empty() {
            return Err(Error::Malformed("disjunction elimination requires cases"));
        }
        if expressions
            .max_finop_arity()
            .is_some_and(|max| cases.len() > max)
        {
            return Ok(Bool::from_bool(false));
        }
        let conclusion = self.conclusion(parent)?;
        let operands = expressions.finop_choices(&self.conclusion(disjunction)?, Finop::Or)?;
        let mut guards = vec![self.is_unused(disjunction)?.not()];
        for (index, (present, _)) in operands.iter().enumerate() {
            guards.push(if index < cases.len() {
                present.clone()
            } else {
                present.not()
            });
        }
        for case in cases {
            guards.push(self.is_unused(case)?.not());
            guards.push(self.conclusion(case)?.eq(&conclusion));
        }
        let premises = std::iter::once(disjunction.clone())
            .chain(cases.iter().cloned())
            .collect::<Vec<_>>();
        guards.push(parent.eq(self.inference(&conclusion, ProofRule::OrElimination, &premises)?));
        Ok(Bool::and(&guards))
    }
    pub fn implication_introduction(
        &self,
        expressions: &ExprDatatype,
        premise: &Datatype,
        parent: &Datatype,
    ) -> Result<Bool, Error> {
        self.check(parent)?;
        let antecedent = expressions.antecedent(&self.conclusion(parent)?)?;
        let formula = expressions.implication(&antecedent, &self.conclusion(premise)?)?;
        Ok(Bool::and(&[
            self.is_unused(premise)?.not(),
            parent.eq(self.inference(
                &formula,
                ProofRule::ImplicationIntroduction,
                std::slice::from_ref(premise),
            )?),
        ]))
    }
    /// Modus ponens, with the implication first and its antecedent second.
    pub fn implication_elimination(
        &self,
        expressions: &ExprDatatype,
        implication: &Datatype,
        antecedent: &Datatype,
        parent: &Datatype,
    ) -> Result<Bool, Error> {
        let conclusion = self.conclusion(parent)?;
        let formula = expressions.implication(&self.conclusion(antecedent)?, &conclusion)?;
        Ok(Bool::and(&[
            self.is_unused(implication)?.not(),
            self.is_unused(antecedent)?.not(),
            self.conclusion(implication)?.eq(formula),
            parent.eq(self.inference(
                &conclusion,
                ProofRule::ImplicationElimination,
                &[implication.clone(), antecedent.clone()],
            )?),
        ]))
    }
    pub(crate) fn empty_premises(&self, node: &Datatype) -> Bool {
        let premises = self.proof.variants[3].accessors[2].apply(&[node]);
        self.list.variants[0]
            .tester
            .apply(&[&premises])
            .as_bool()
            .unwrap()
    }

    /// Unroll semantic proof-premise positions once, guarding every list selector.
    /// `last` also checks termination, so a tail cannot hide additional children.
    pub(crate) fn premise_positions(
        &self,
        node: &Datatype,
        capacity: usize,
    ) -> Result<Vec<PremisePosition>, Error> {
        self.check(node)?;
        let mut tail = self.proof.variants[3].accessors[2]
            .apply(&[node])
            .as_datatype()
            .unwrap();
        let mut present = self.is_inference(node)?;
        let mut positions = Vec::new();
        for _ in 0..capacity {
            let cons = &self.list.variants[1];
            present = Bool::and(&[present, cons.tester.apply(&[&tail]).as_bool().unwrap()]);
            let child = cons.accessors[0].apply(&[&tail]).as_datatype().unwrap();
            tail = cons.accessors[1].apply(&[&tail]).as_datatype().unwrap();
            let last = Bool::and(&[
                present.clone(),
                self.list.variants[0]
                    .tester
                    .apply(&[&tail])
                    .as_bool()
                    .unwrap(),
            ]);
            positions.push(PremisePosition {
                present: present.clone(),
                child,
                last,
            });
        }
        Ok(positions)
    }
    /// Guarded, exactly terminated list cases of lengths 1..=capacity.
    pub(crate) fn premise_cases(
        &self,
        node: &Datatype,
        capacity: usize,
    ) -> Result<Vec<(Bool, Vec<Datatype>)>, Error> {
        let mut heads = Vec::new();
        Ok(self
            .premise_positions(node, capacity)?
            .into_iter()
            .map(|position| {
                heads.push(position.child);
                (position.last, heads.clone())
            })
            .collect())
    }
    /// Canonical BFS numbering of distinct reachable non-leaf proof values.
    /// Leaves consume no slots; repeated edges share one slot. See
    /// docs/symmetry-breaking.md for the discovery and coverage constraints.
    pub fn bounded_structure(
        &self,
        root: &Datatype,
        slots: &[Datatype],
        contextual_leaves: &[Datatype],
        max_premises: usize,
    ) -> Result<Bool, Error> {
        self.check(root)?;
        let mut constraints = contextual_leaves
            .iter()
            .map(|p| self.is_leaf(p))
            .collect::<Result<Vec<_>, _>>()?;
        let leaf_member = |p: &Datatype| {
            Bool::or(
                &contextual_leaves
                    .iter()
                    .map(|leaf| p.eq(leaf))
                    .collect::<Vec<_>>(),
            )
        };
        if slots.is_empty() {
            constraints.push(leaf_member(root));
            return Ok(Bool::and(&constraints));
        }
        let active = slots
            .iter()
            .map(|s| self.is_unused(s).map(|unused| unused.not()))
            .collect::<Result<Vec<_>, _>>()?;
        constraints.push(Bool::or(&[leaf_member(root), self.is_inference(root)?]));
        constraints.push(self.is_inference(root)?.eq(&active[0]));
        constraints.push(active[0].implies(root.eq(&slots[0])));
        for (i, slot) in slots.iter().enumerate() {
            constraints.push(active[i].implies(self.needs_slot(slot)?));
            if i > 0 {
                constraints.push(active[i].implies(&active[i - 1]));
            }
            for j in 0..i {
                constraints.push(
                    Bool::and(&[active[i].clone(), active[j].clone()])
                        .implies(slot.eq(&slots[j]).not()),
                );
            }
        }
        // D at each position means "discovered strictly before this position".
        // Fresh names isolate separate fragments even when they share a codec.
        let mut before = (0..slots.len())
            .map(|j| Bool::from_bool(j == 0))
            .collect::<Vec<_>>();
        for (i, slot) in slots.iter().enumerate() {
            let positions = self.premise_positions(slot, max_premises)?;
            let reflexivity = self.applies_rule(slot, ProofRule::EqualityReflexivity)?;
            constraints.push(reflexivity.implies(self.empty_premises(slot)));
            let has_children = Bool::and(&[self.is_inference(slot)?, reflexivity.not()]);
            constraints.push(has_children.implies(Bool::or(
                &positions.iter().map(|p| p.last.clone()).collect::<Vec<_>>(),
            )));
            if i > 0 {
                constraints.push(active[i].implies(&before[i]));
            }
            for position in positions {
                let discovered = (0..slots.len())
                    .map(|_| Bool::fresh_const("proof_discovered"))
                    .collect::<Vec<_>>();
                let edges = (0..slots.len())
                    .map(|_| Bool::fresh_const("proof_edge"))
                    .collect::<Vec<_>>();
                for j in 0..slots.len() {
                    constraints.push(discovered[j].eq(&before[j]));
                    constraints.push(edges[j].eq(Bool::and(&[
                        position.present.clone(),
                        active[j].clone(),
                        position.child.eq(&slots[j]),
                    ])));
                    if j > 0 {
                        constraints.push(edges[j].implies(&discovered[j - 1]));
                    }
                }
                let internal = self.needs_slot(&position.child)?;
                constraints.push(
                    position
                        .present
                        .implies(Bool::or(&[leaf_member(&position.child), internal.clone()])),
                );
                constraints
                    .push(Bool::and(&[position.present, internal]).implies(Bool::or(&edges)));
                before = discovered
                    .into_iter()
                    .zip(edges)
                    .map(|(d, e)| Bool::or(&[d, e]))
                    .collect();
            }
        }
        Ok(Bool::and(&constraints))
    }
    /// Rule-policy disjunction, independent of the ordering constraints.
    pub fn rule_constraints(
        &self,
        expressions: &ExprDatatype,
        slots: &[Datatype],
        max_premises: usize,
    ) -> Result<Bool, Error> {
        self.rule_constraints_with(expressions, slots, max_premises, &[])
    }

    pub(crate) fn rule_constraints_with(
        &self,
        expressions: &ExprDatatype,
        slots: &[Datatype],
        max_premises: usize,
        extra: &[Bool],
    ) -> Result<Bool, Error> {
        if expressions.max_finop_arity().is_none() {
            return Err(Error::Unsupported(
                "proof rule search requires a finite finop arity bound",
            ));
        }
        let mut constraints = Vec::new();
        for (index, slot) in slots.iter().enumerate() {
            let conclusion = self.conclusion(slot)?;
            let (equality, left, right) = expressions.equality_operands(&conclusion)?;
            let reflexivity = self.applies_rule(slot, ProofRule::EqualityReflexivity)?;
            constraints.push(reflexivity.implies(Bool::and(&[
                self.empty_premises(slot),
                equality,
                left.eq(right),
            ])));
            let mut rules = vec![reflexivity];
            for (shape, premises) in self.premise_cases(slot, max_premises)? {
                let mut applications = vec![self.and_introduction(expressions, &premises, slot)?];
                if premises.len() == 2 {
                    applications.push(self.implication_elimination(
                        expressions,
                        &premises[0],
                        &premises[1],
                        slot,
                    )?);
                }
                if premises.len() >= 2 {
                    applications.push(self.or_elimination(
                        expressions,
                        &premises[0],
                        &premises[1..],
                        slot,
                    )?);
                }
                if premises.len() == 1 {
                    applications.push(self.and_elimination(expressions, &premises[0], slot)?);
                    applications.push(self.or_introduction(expressions, &premises[0], slot)?);
                    applications.push(self.implication_introduction(
                        expressions,
                        &premises[0],
                        slot,
                    )?);
                }
                let mut propositional = vec![shape, Bool::or(&applications)];
                if expressions.is_scoped() {
                    for premise in &premises {
                        propositional.push(self.has_formula(premise)?);
                    }
                }
                rules.push(Bool::and(&propositional));
            }
            if let Some(extra) = extra.get(index) {
                rules.push(extra.clone());
            }
            constraints.push(self.is_inference(slot)?.implies(Bool::or(&rules)));
        }
        Ok(Bool::and(&constraints))
    }
}
