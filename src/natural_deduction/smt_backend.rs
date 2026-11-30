//! Bounded propositional and typed quantifier proof search with exact assumption
//! dependencies. Inferences and local declarations occupy proof slots.
//! Contextual facts stay leaves, and finding a proof leaves recording to the caller.
use super::*;
mod axioms;
pub use axioms::SmtAxiomSet;
mod propositional_sat;
pub(crate) use propositional_sat::find_proof_with_assumptions;
pub use propositional_sat::{find_proof, find_proof_with_rules};
mod quantifier;
mod routing;
use crate::smt_dt::{self, ExprDatatype};
use crate::timing::Timings;
use routing::{Position, Routing, SourceIndex};
use std::fmt;
use z3::{
    Params, SatResult, Solver,
    ast::{Ast, Bool, Datatype},
};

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
    Subst,
    Assoc,
    Comm,
}

impl ProofRule {
    const ALL: [ProofRule; 14] = [
        Self::ImplicationIntroduction,
        Self::ImplicationElimination,
        Self::AndIntroduction,
        Self::AndElimination,
        Self::OrIntroduction,
        Self::OrElimination,
        Self::UniversalIntroduction,
        Self::ExistentialElimination,
        Self::UniversalElimination,
        Self::ExistentialIntroduction,
        Self::EqualityReflexivity,
        Self::Subst,
        Self::Assoc,
        Self::Comm,
    ];
}

/// Selectable SMT inferences. Context premises and their symmetric equality
/// views remain available independently of the enabled rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofRuleSet([bool; ProofRule::ALL.len()]);

impl ProofRuleSet {
    pub const fn all() -> Self {
        Self([true; ProofRule::ALL.len()])
    }

    pub const fn none() -> Self {
        Self([false; ProofRule::ALL.len()])
    }

    pub const fn rewriting() -> Self {
        use ProofRule::*;
        let mut rules = Self::none();
        rules.insert(Subst);
        rules.insert(EqualityReflexivity);
        rules.insert(Assoc);
        rules.insert(Comm);
        rules
    }

    pub const fn insert(&mut self, rule: ProofRule) {
        self.0[rule as usize] = true;
    }

    pub const fn remove(&mut self, rule: ProofRule) {
        self.0[rule as usize] = false;
    }

    pub const fn contains(self, rule: ProofRule) -> bool {
        self.0[rule as usize]
    }
}

impl Default for ProofRuleSet {
    fn default() -> Self {
        Self::all()
    }
}

fn at_most(bits: &[Bool], bound: usize) -> Bool {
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SearchLimits {
    /// Maximum occupied inference and declaration slots. Shared references count once.
    pub max_rule_slots: usize,
    /// Maximum premises at an inference; list cells do not consume slots.
    pub max_premises: usize,
    /// Maximum operands of any encoded Plus, Times, And, or Or at every depth.
    pub max_finop_arity: usize,
    /// Independent occurrence budgets for formula, judgment term, and judgment type trees.
    pub expressions: ExpressionLimits,
    /// Maximum true ambient dependency bits at the root; None is unrestricted.
    pub max_root_dependencies: Option<usize>,
    /// None is unlimited. Some(0) is rejected to avoid Z3's unlimited-zero policy.
    pub timeout_ms: Option<u32>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExpressionLimits {
    /// Non-leaf formula occurrences, including ordinary list cells. Finite operators have direct operands.
    pub formula: usize,
    /// Judgment term occurrence capacity.
    pub term: usize,
    /// Judgment type occurrence capacity.
    pub ty: usize,
}

/// The fractional headroom added to adaptive SMT bounds, represented exactly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SmtHeadroom {
    numerator: u64,
    denominator: u64,
}

impl Default for SmtHeadroom {
    fn default() -> Self {
        Self {
            numerator: 2,
            denominator: 10,
        }
    }
}

impl std::str::FromStr for SmtHeadroom {
    type Err = &'static str;

    fn from_str(value: &str) -> Result<Self, Self::Err> {
        const INVALID: &str = "expected a nonnegative decimal fraction in range";
        let (whole, fraction) = value.split_once('.').unwrap_or((value, ""));
        let fraction = fraction.trim_end_matches('0');
        if value.is_empty()
            || value == "."
            || !whole
                .bytes()
                .chain(fraction.bytes())
                .all(|c| c.is_ascii_digit())
        {
            return Err(INVALID);
        }
        let denominator = 10u64
            .checked_pow(fraction.len().try_into().map_err(|_| INVALID)?)
            .ok_or(INVALID)?;
        let whole = if whole.is_empty() {
            0
        } else {
            whole.parse::<u64>().map_err(|_| INVALID)?
        };
        let fraction = if fraction.is_empty() {
            0
        } else {
            fraction.parse::<u64>().map_err(|_| INVALID)?
        };
        let numerator = whole
            .checked_mul(denominator)
            .and_then(|whole| whole.checked_add(fraction))
            .ok_or(INVALID)?;
        Ok(Self {
            numerator,
            denominator,
        })
    }
}

impl SmtHeadroom {
    fn expand(self, size: usize) -> Result<usize, SearchError> {
        let extra = (size as u128 * self.numerator as u128).div_ceil(self.denominator as u128);
        let extra = usize::try_from(extra).ok();
        extra
            .and_then(|extra| size.checked_add(extra))
            .ok_or(SearchError::InvalidOptions(
                "adaptive search bounds overflow",
            ))
    }
}

/// Select fixed bounds or size each query using the supplied headroom.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SearchSizing {
    Fixed(SearchLimits),
    Adaptive(SmtHeadroom),
    AdaptiveWithTimeout {
        headroom: SmtHeadroom,
        timeout_ms: u32,
    },
}

impl From<SearchLimits> for SearchSizing {
    fn from(limits: SearchLimits) -> Self {
        Self::Fixed(limits)
    }
}

#[derive(Debug)]
pub enum SearchError {
    InvalidConclusion(crate::type_resolver::TypeError),
    Encoding(smt_dt::Error),
    InvalidOptions(&'static str),
    NoProofWithinBounds(SearchLimits),
    Timeout { reason: String },
    Unknown { reason: String },
    InvalidModel(String),
}
impl fmt::Display for SearchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidConclusion(e) => write!(f, "invalid conclusion: {e}"),
            Self::Encoding(e) => e.fmt(f),
            Self::InvalidOptions(s) => write!(f, "invalid search options: {s}"),
            Self::NoProofWithinBounds(l) => {
                write!(
                    f,
                    "no proof within encoding and budget ({} rule slots, {} premises, finop arity {}, root dependencies {}",
                    l.max_rule_slots,
                    l.max_premises,
                    l.max_finop_arity,
                    l.max_root_dependencies
                        .map(|n| n.to_string())
                        .unwrap_or_else(|| "unbounded".into()),
                )?;
                let bounds = l.expressions;
                write!(
                    f,
                    ", expression slots {} formula, {} term, {} type)",
                    bounds.formula, bounds.term, bounds.ty
                )
            }
            Self::Timeout { reason } => write!(f, "proof search timed out: {reason}"),
            Self::Unknown { reason } => write!(f, "proof search returned unknown: {reason}"),
            Self::InvalidModel(s) => write!(f, "invalid proof model: {s}"),
        }
    }
}
impl std::error::Error for SearchError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::InvalidConclusion(e) => Some(e),
            Self::Encoding(e) => Some(e),
            _ => None,
        }
    }
}
impl From<smt_dt::Error> for SearchError {
    fn from(value: smt_dt::Error) -> Self {
        Self::Encoding(value)
    }
}
fn model_error(e: smt_dt::Error) -> SearchError {
    SearchError::InvalidModel(e.to_string())
}
fn check_status(
    result: SatResult,
    reason: Option<String>,
    limits: SearchLimits,
) -> Result<(), SearchError> {
    match result {
        SatResult::Sat => Ok(()),
        SatResult::Unsat => Err(SearchError::NoProofWithinBounds(limits)),
        SatResult::Unknown => {
            let reason = reason.unwrap_or_else(|| "no diagnostic supplied".into());
            if reason.to_ascii_lowercase().contains("timeout") {
                Err(SearchError::Timeout { reason })
            } else {
                Err(SearchError::Unknown { reason })
            }
        }
    }
}

fn context_sources(context: &ProofContext) -> impl Iterator<Item = (Premise, &Derivation)> {
    context.facts().iter().flat_map(|fact| {
        fact.derivations().map(move |derivation| {
            let premise = Premise {
                fact: fact.id(),
                derivation: derivation.id,
                assumption: match derivation.proof {
                    NaturalDeductionProof::Assumption { assumption } => Some(assumption),
                    _ => None,
                },
                expression: fact.formula().written().clone(),
                alternative: None,
                conjunct: 0,
            };
            (premise, derivation)
        })
    })
}

fn finish_derivation(
    context: &ProofContext,
    checked: &CheckedFormula,
    input: ProofInput,
    ambient: &[AssumptionId],
    dependencies: &BTreeSet<usize>,
    judgment_variables: BTreeSet<Variable>,
) -> Derivation {
    let mut proof = match input {
        ProofInput::Context(premise) => NaturalDeductionProof::Reuse {
            premise: ProofInput::Context(premise),
            kind: ReuseKind::Resolved,
        },
        ProofInput::Local { proof, .. } => *proof,
    };
    if let NaturalDeductionProof::Reuse {
        premise: ProofInput::Context(p),
        kind,
    } = &mut proof
    {
        *kind = if p.expression == *checked.written() {
            ReuseKind::Literal
        } else {
            ReuseKind::Resolved
        };
    }
    let mut derivation = super::proof::derived(context, proof);
    derivation.assumptions = dependencies.iter().map(|a| ambient[*a]).collect();
    derivation.required_variables.extend(judgment_variables);
    context.refresh_scopes(&mut derivation, checked.free_variables());
    derivation
}

#[cfg(test)]
mod tests;
