//! Compare identical Markdown goals with explicit and library premises.
//! Run with an optional case name and per-stage solver timeout in milliseconds.
use linalg_sandbox::{
    natural_deduction::{
        NaturalDeductionProof, ProofInput,
        smt_backend::{SearchLimits, SearchSizing, SmtAxiomSet},
    },
    timing::Timings,
    validate_argument::{Arguments, StepCheck, ValidationOptions},
};
use std::{env, error::Error, io};

struct Probe {
    name: &'static str,
    source: &'static str,
    family: &'static str,
    explicit: &'static str,
    slots: usize,
    expected_law: Option<&'static str>,
}
const PROBES: &[Probe] = &[
    Probe {
        name: "transpose-involution",
        source: include_str!("smt_axioms/transpose-involution.md"),
        family: "transpose",
        explicit: r"- $\forall U\in\mathbb R^{m\times n}, \left(U^\top\right)^\top=U$",
        slots: 1,
        expected_law: Some("transpose involution"),
    },
    Probe {
        name: "transpose-product",
        source: include_str!("smt_axioms/transpose-product.md"),
        family: "transpose",
        explicit: r"- $\forall U\in\mathbb R^{m\times n}, V\in\mathbb R^{n\times k}, \left(UV\right)^\top=V^\top U^\top$",
        slots: 2,
        expected_law: Some("transpose product"),
    },
    Probe {
        name: "transpose-vector",
        source: include_str!("smt_axioms/transpose-vector.md"),
        family: "transpose",
        explicit: r"- $\forall U\in\mathbb R^{m\times n}, v\in\mathbb R^n, \left(Uv\right)^\top=v^\top U^\top$",
        slots: 2,
        expected_law: Some("transpose product"),
    },
    Probe {
        name: "left-identity",
        source: include_str!("smt_axioms/left-identity.md"),
        family: "algebra",
        explicit: r"- $\forall U\in\mathbb R^{m\times n}, IU=U$",
        slots: 1,
        expected_law: Some("left identity"),
    },
    Probe {
        name: "self-dot-zero",
        source: include_str!("smt_axioms/self-dot-zero.md"),
        family: "inner-product",
        explicit: r"- $\forall u\in\mathbb R^n, u^\top u=0\implies u=\mathbb{0}$",
        slots: 2,
        expected_law: None,
    },
    Probe {
        name: "null-membership",
        source: include_str!("smt_axioms/null-membership.md"),
        family: "subspaces",
        explicit: r"- $\forall B\in\mathbb R^{m\times n}, y\in\mathbb R^n, y\in\operatorname{Nul}(B)\implies By=\mathbb{0}$",
        slots: 3,
        expected_law: None,
    },
    Probe {
        name: "scalar-cancel",
        source: include_str!("smt_axioms/scalar-cancel.md"),
        family: "algebra",
        explicit: r"- $\forall s\in\mathbb R, t\in\mathbb R, \left(s\ne0\land st=0\right)\implies t=0$",
        slots: 4,
        expected_law: None,
    },
    Probe {
        name: "norm-compound",
        source: include_str!("smt_axioms/norm-compound.md"),
        family: "inner-product",
        explicit: r"- $\forall u\in\mathbb R^m, u^\top u\ge0$",
        slots: 2,
        expected_law: Some("self product nonnegative"),
    },
    Probe {
        name: "transpose-composed",
        source: include_str!("smt_axioms/transpose-composed.md"),
        family: "transpose",
        explicit: r"- $\forall U\in\mathbb R^{n\times m}, V\in\mathbb R^{m\times n}, \left(UV\right)^\top=V^\top U^\top$
- $\forall U\in\mathbb R^{m\times n}, \left(U^\top\right)^\top=U$",
        slots: 5,
        expected_law: None,
    },
];
fn main() -> Result<(), Box<dyn Error>> {
    let mut args = env::args().skip(1);
    let case = args.next().unwrap_or_else(|| "positive".into());
    let timeout_ms = args
        .next()
        .map(|s| s.parse::<u32>())
        .transpose()?
        .unwrap_or(15_000);
    if args.next().is_some()
        || timeout_ms == 0
        || (!matches!(case.as_str(), "all" | "positive") && !PROBES.iter().any(|p| p.name == case))
    {
        return Err("expected [positive|all|probe-name] [positive timeout-ms]".into());
    }
    run_suite(&case, timeout_ms, io::stdout())
}

fn uses_axiom(proof: &NaturalDeductionProof, law: &str) -> bool {
    matches!(proof, NaturalDeductionProof::Axiom {name} if *name == law)
        || proof
            .inputs()
            .into_iter()
            .any(|input| matches!(input, ProofInput::Local {proof,..} if uses_axiom(proof,law)))
}

fn run_suite(case: &str, timeout_ms: u32, output: impl io::Write) -> Result<(), Box<dyn Error>> {
    let mut csv = csv::Writer::from_writer(output);
    csv.write_record([
        "probe",
        "configuration",
        "query",
        "slots",
        "premises",
        "arity",
        "formula",
        "term",
        "type",
        "timeout_ms",
        "axiom_leaves",
        "build_ms",
        "solve_ms",
        "query_outcome",
        "validator_outcome",
    ])?;
    let modes: &[&str] = if case == "positive" {
        &["auto"]
    } else {
        &["off", "given", "family", "all", "fixed-family"]
    };
    for probe in PROBES.iter().filter(|p| {
        case == "all" || case == p.name || (case == "positive" && p.expected_law.is_some())
    }) {
        let mut family_limits: Option<SearchLimits> = None;
        for &mode in modes {
            let source = if mode == "given" {
                probe
                    .source
                    .replace("\nWTS", &format!("{}\n\nWTS", probe.explicit))
                    .replace("\n\n- $\\forall", "\n- $\\forall")
            } else {
                probe.source.to_owned()
            };
            let mut arguments = Arguments::try_parse_str(&source).map_err(|e| format!("{e:?}"))?;
            let mut axioms = SmtAxiomSet::default();
            if mode != "auto" {
                axioms = axioms.explicit_only();
            }
            if mode == "all" {
                axioms.insert("all")?;
            } else if mode.contains("family") {
                axioms.insert(probe.family)?;
            }
            let sizing = if mode == "fixed-family" {
                let mut limits = family_limits.ok_or("family probe failed before SAT encoding")?;
                limits.max_rule_slots = probe.slots;
                SearchSizing::Fixed(limits)
            } else {
                SearchSizing::AdaptiveWithTimeout {
                    headroom: Default::default(),
                    timeout_ms,
                }
            };
            let config = ValidationOptions {
                qf_ra: false,
                natural_deduction: false,
                natural_deduction_smt: Some(sizing),
                smt_axioms: axioms,
                ..Default::default()
            };
            let record = arguments
                .validate_with_options(2, &Timings::new(probe.name, 2), config, None)
                .pop()
                .unwrap();
            let argument = &arguments.0[0];
            if let Some(error) = &argument.error {
                return Err(format!("{}: {error}", probe.name).into());
            }
            let proof = argument
                .root
                .validation
                .checks
                .iter()
                .find_map(|check| match check {
                    StepCheck::NaturalDeduction { proof, .. } => Some(proof),
                    _ => None,
                });
            let status = if proof.is_some() {
                "verified"
            } else {
                "inconclusive"
            };
            let queries = record.smt_queries();
            if queries.is_empty() {
                return Err(format!(
                    "{} {mode} failed before query construction: {arguments}",
                    probe.name
                )
                .into());
            }
            for query in queries {
                let l = query.limits;
                if mode == "family" {
                    family_limits = Some(l);
                }
                csv.serialize((
                    probe.name,
                    mode,
                    if query.direct_axioms {
                        "direct"
                    } else if query.context_rewrite {
                        "context rewrite"
                    } else {
                        "full search"
                    },
                    l.max_rule_slots,
                    l.max_premises,
                    l.max_finop_arity,
                    l.expressions.formula,
                    l.expressions.term,
                    l.expressions.ty,
                    timeout_ms,
                    query.axiom_leaves,
                    query.build.as_millis(),
                    query.solve.as_millis(),
                    query.outcome,
                    status,
                ))?;
            }
            csv.flush()?;
            if case == "positive" {
                let law = probe.expected_law.expect("positive probe");
                if !proof.is_some_and(|proof| uses_axiom(proof, law)) {
                    return Err(
                        format!("{}: expected a verified proof using {law}", probe.name).into(),
                    );
                }
            }
        }
    }
    Ok(())
}

#[test]
fn positive_probes_replay_the_expected_axioms_within_stage_budget() {
    run_suite("positive", 15_000, io::sink()).unwrap();
}
