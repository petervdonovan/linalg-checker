use std::{
    env,
    fmt::Display,
    fs,
    num::NonZeroU32,
    path::{Path, PathBuf},
    process::ExitCode,
};

use linalg_sandbox::{
    natural_deduction::smt_backend::{ProofRuleSet, SearchSizing, SmtHeadroom},
    timing::{self, Timings},
    validate_argument::{Arguments, StepCheck, ValidationOptions, ValidationProgress},
};

const DEFAULT_MAX_DIMENSION: u64 = 2;

const HELP: &str = "\
Usage: validate_arguments INPUT.md --output OUTPUT.md [OPTIONS]
       validate_arguments INPUT.md --parse-only

Options:
  --output PATH            Write the annotated Markdown to PATH
  --timings PATH           Write per-argument timing CSV to PATH
  -v, --verbose            Print proof step and goal results to stderr as they finish
  --parse-only             Report parse errors without running validation
  --validated-premises-only  Only use earlier claims as premises if they validated
  --qf-ra                  Enable concrete-environment counterexample search
  --natural-deduction      Enable local natural deduction
  --natural-deduction-smt  Enable bounded SMT natural deduction proof search
  --natural-deduction-smt-rewrite
                           Enable SMT search with subst, rfl, assoc, and comm
  --no-auto-smt-axioms     Select only explicitly requested families
  --smt-axioms FAMILY       Add transpose, inner-product, algebra, subspaces, or all (repeatable)
  --smt-headroom FRACTION  Add this fraction to adaptive SMT bounds (default: 0.2)
  --smt-timeout-ms MS      Set the per-stage solver timeout in milliseconds (default: 30000)
  --smt-max-proof-slots N  Set the maximum number of SMT proof slots (default: 3)
  --max-dimension N        Set the maximum dimension (default: 2)
  -h, --help               Print help

With no backend flags, QF_RA and local natural deduction are enabled.
If any backend flags are present, only the named backends are enabled.
Full SMT selects axiom families from operators in the goal and visible premises.
SMT proof search tries up to 2 rule slots with focused premises, then the
configured maximum with focused premises and, if different, the full context.
Each stage defaults to a 30-second solver timeout. Formula
slots, type slots, and finite-operator arity grow with the inputs to each stage.
Proof width supports all rule inputs at that arity. Use --smt-headroom 0
to size the adaptive bounds without extra capacity. These SMT search options
require either SMT backend. The two SMT backend flags are mutually exclusive.
Parse-only mode takes no validation options.
";

struct Validation {
    output: PathBuf,
    timings: Option<PathBuf>,
    verbose: bool,
    max_dimension: u64,
    config: ValidationOptions,
}

struct Command {
    input: PathBuf,
    validation: Option<Validation>,
}

fn parse_command() -> Result<Option<Command>, String> {
    let mut args = env::args_os().skip(1);
    let mut input = None;
    let mut output = None;
    let mut timings = None;
    let mut verbose = false;
    let mut max_dimension = None;
    let mut smt_headroom = None;
    let mut smt_timeout_ms = None;
    let mut smt_max_proof_slots = None;
    let mut smt = false;
    let mut rewrite = false;
    let mut parse_only = false;
    let mut positional_only = false;
    let mut config = ValidationOptions {
        qf_ra: false,
        natural_deduction: false,
        ..ValidationOptions::default()
    };
    while let Some(arg) = args.next() {
        if !positional_only {
            match arg.to_str() {
                Some("-h" | "--help") => return Ok(None),
                Some("--") => {
                    positional_only = true;
                    continue;
                }
                Some(option @ ("--output" | "--timings")) => {
                    let path = args
                        .next()
                        .filter(|path| !path.as_encoded_bytes().starts_with(b"-"))
                        .ok_or_else(|| format!("{option} requires a path"))?;
                    let destination = if option == "--output" {
                        &mut output
                    } else {
                        &mut timings
                    };
                    if destination.replace(PathBuf::from(path)).is_some() {
                        return Err(format!("{option} may be specified once"));
                    }
                    continue;
                }
                Some("-v" | "--verbose") => {
                    verbose = true;
                    continue;
                }
                Some("--max-dimension") => {
                    let value = args.next().ok_or("--max-dimension requires a value")?;
                    let dimension = value
                        .to_str()
                        .and_then(|value| value.parse::<u64>().ok())
                        .ok_or("--max-dimension must be an unsigned integer")?;
                    if max_dimension.replace(dimension).is_some() {
                        return Err("--max-dimension may be specified once".into());
                    }
                    continue;
                }
                Some("--parse-only") => {
                    parse_only = true;
                    continue;
                }
                Some("--validated-premises-only") => {
                    config.validated_premises_only = true;
                    continue;
                }
                Some("--qf-ra") => {
                    config.qf_ra = true;
                    continue;
                }
                Some("--natural-deduction") => {
                    config.natural_deduction = true;
                    continue;
                }
                Some("--natural-deduction-smt") => {
                    smt = true;
                    continue;
                }
                Some("--natural-deduction-smt-rewrite") => {
                    rewrite = true;
                    config.smt_rules = ProofRuleSet::rewriting();
                    continue;
                }
                Some("--no-auto-smt-axioms") => {
                    config.smt_axioms = config.smt_axioms.explicit_only();
                    continue;
                }
                Some("--smt-axioms") => {
                    let family = args.next().ok_or("--smt-axioms requires a family")?;
                    config
                        .smt_axioms
                        .insert(family.to_str().ok_or("invalid axiom family")?)?;
                    continue;
                }
                Some("--smt-headroom") => {
                    let value = args.next().ok_or("--smt-headroom requires a value")?;
                    let headroom = value
                        .to_str()
                        .ok_or("--smt-headroom expects a nonnegative decimal fraction")?
                        .parse::<SmtHeadroom>()
                        .map_err(|error| format!("--smt-headroom: {error}"))?;
                    if smt_headroom.replace(headroom).is_some() {
                        return Err("--smt-headroom may be specified once".into());
                    }
                    continue;
                }
                Some("--smt-timeout-ms") => {
                    let value = args.next().ok_or("--smt-timeout-ms requires a value")?;
                    let timeout = value
                        .to_str()
                        .and_then(|value| value.parse::<NonZeroU32>().ok())
                        .ok_or("--smt-timeout-ms must be a positive integer in range")?;
                    if smt_timeout_ms.replace(timeout).is_some() {
                        return Err("--smt-timeout-ms may be specified once".into());
                    }
                    continue;
                }
                Some("--smt-max-proof-slots") => {
                    let value = args
                        .next()
                        .ok_or("--smt-max-proof-slots requires a value")?;
                    let slots = value
                        .to_str()
                        .and_then(|value| value.parse::<usize>().ok())
                        .ok_or("--smt-max-proof-slots must be an unsigned integer in range")?;
                    if smt_max_proof_slots.replace(slots).is_some() {
                        return Err("--smt-max-proof-slots may be specified once".into());
                    }
                    continue;
                }
                Some(option) if option.starts_with('-') => {
                    return Err(format!("unknown option {option}"));
                }
                _ => {}
            }
        }
        if input.replace(PathBuf::from(arg)).is_some() {
            return Err("expected one input path".into());
        }
    }

    let input = input.ok_or("missing input path")?;
    let has_backend_flags = config.qf_ra || config.natural_deduction || smt || rewrite;
    if config.smt_axioms != Default::default() && !smt {
        return Err("axiom selection requires --natural-deduction-smt".into());
    }
    let smt_search_option = [
        smt_headroom.map(|_| "--smt-headroom"),
        smt_timeout_ms.map(|_| "--smt-timeout-ms"),
        smt_max_proof_slots.map(|_| "--smt-max-proof-slots"),
    ]
    .into_iter()
    .flatten()
    .next();
    let validation = if parse_only {
        if output.is_some()
            || timings.is_some()
            || verbose
            || max_dimension.is_some()
            || config.validated_premises_only
            || has_backend_flags
            || smt_search_option.is_some()
        {
            return Err("--parse-only cannot be combined with validation options".into());
        }
        None
    } else {
        if smt && rewrite {
            return Err("--natural-deduction-smt and --natural-deduction-smt-rewrite are mutually exclusive".into());
        }
        if let Some(option) = smt_search_option
            && !smt
            && !rewrite
        {
            return Err(format!(
                "{option} requires --natural-deduction-smt or --natural-deduction-smt-rewrite"
            ));
        }
        if smt || rewrite {
            config.natural_deduction_smt = Some(SearchSizing::AdaptiveWithTimeout {
                headroom: smt_headroom.unwrap_or_default(),
                timeout_ms: smt_timeout_ms.map_or(30_000, NonZeroU32::get),
            });
            config.smt_max_proof_slots = smt_max_proof_slots.unwrap_or(config.smt_max_proof_slots);
        }
        let output = output.ok_or("validation requires --output PATH")?;
        if timings
            .as_ref()
            .is_some_and(|path| same_destination(&output, path))
        {
            return Err("--output and --timings require different paths".into());
        }
        Some(Validation {
            output,
            timings,
            verbose,
            max_dimension: max_dimension.unwrap_or(DEFAULT_MAX_DIMENSION),
            config: if has_backend_flags {
                config
            } else {
                ValidationOptions {
                    validated_premises_only: config.validated_premises_only,
                    ..ValidationOptions::default()
                }
            },
        })
    };
    Ok(Some(Command { input, validation }))
}

fn same_destination(left: &Path, right: &Path) -> bool {
    fn resolved(path: &Path) -> Option<PathBuf> {
        let mut path = path.to_owned();
        // Follow the final component even when it is a symlink to a missing file.
        for _ in 0..40 {
            if let Ok(real) = fs::canonicalize(&path) {
                return Some(real);
            }
            let parent = path
                .parent()
                .filter(|parent| !parent.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            match fs::read_link(&path) {
                Ok(target) => path = parent.join(target),
                Err(_) => return Some(fs::canonicalize(parent).ok()?.join(path.file_name()?)),
            }
        }
        None
    }
    #[cfg(unix)]
    if let (Ok(left), Ok(right)) = (fs::metadata(left), fs::metadata(right)) {
        use std::os::unix::fs::MetadataExt;
        if (left.dev(), left.ino()) == (right.dev(), right.ino()) {
            return true;
        }
    }
    left == right || resolved(left).is_some_and(|left| resolved(right).as_ref() == Some(&left))
}

fn report_io(path: &Path, operation: &str, error: &dyn Display) -> ExitCode {
    eprintln!("{}: could not {operation}: {error}", path.display());
    ExitCode::FAILURE
}

fn report_progress(progress: ValidationProgress<'_>) {
    let location = if progress.step_path.is_empty() {
        "root goal".to_owned()
    } else {
        let indices = progress
            .step_path
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>();
        let kind = if progress.is_goal { "goal" } else { "step" };
        format!("{kind} {}", indices.join("."))
    };
    let status = if let Some(error) = progress.error {
        format!("error: {error}")
    } else {
        let exhaustive = progress.validation.environments_exhaustive;
        let mut result = (5, "inconclusive".to_owned());
        for check in &progress.validation.checks {
            let (priority, status) = match check {
                StepCheck::Counterexample { .. } => (0, "counterexample found".into()),
                StepCheck::Error { error, .. } => (1, format!("error: {error}")),
                StepCheck::DimensionallyInvalid { .. } => (1, "dimensionally invalid".into()),
                StepCheck::InvalidTactic { message }
                | StepCheck::InvalidExistentialElimination { message } => (1, message.clone()),
                StepCheck::InconsistentGivens { .. } => (1, "inconsistent givens".into()),
                StepCheck::MayBeUndefined { .. } | StepCheck::AssumedExistence { .. } => {
                    (2, "conditional".into())
                }
                StepCheck::IncompleteSubgoals { .. } => (2, "incomplete subgoals".into()),
                StepCheck::NaturalDeduction { .. } | StepCheck::TacticEstablished => {
                    (3, "verified".into())
                }
                StepCheck::Unsat { .. } if exhaustive => (3, "verified".into()),
                StepCheck::Unsat { .. } => (3, "likely within the dimension bound".into()),
                StepCheck::BackendInconclusive { message }
                | StepCheck::QuantifierInconclusive { message } => {
                    (4, format!("inconclusive: {message}"))
                }
                _ => continue,
            };
            if priority < result.0 {
                result = (priority, status);
            }
        }
        result.1
    };
    let line = format!(
        "{} | {location} | ${}$ | {status}",
        progress.argument,
        progress.claim.as_latex()
    );
    eprintln!("{}", line.replace(['\r', '\n'], " "));
    for check in &progress.validation.checks {
        if let StepCheck::SmtSearchStage(stage) = check {
            eprintln!("  SMT: {}", stage.to_string().replace(['\r', '\n'], " "));
        }
    }
}

impl Command {
    fn run(self) -> ExitCode {
        let source = match fs::read_to_string(&self.input) {
            Ok(source) => source,
            Err(error) => return report_io(&self.input, "read input", &error),
        };
        let mut arguments = match Arguments::try_parse_str(&source) {
            Ok(arguments) => arguments,
            Err(errors) => {
                for error in errors {
                    let message = error.message.replace(['\r', '\n'], " ");
                    eprintln!(
                        "{}:{}:{}: {message}",
                        self.input.display(),
                        error.line,
                        error.column,
                    );
                }
                return ExitCode::FAILURE;
            }
        };
        if let Some(validation) = self.validation {
            let timings = Timings::default();
            timings.set_enabled(validation.timings.is_some());
            let observer: Option<&mut dyn FnMut(ValidationProgress<'_>)> = if validation.verbose {
                Some(&mut report_progress)
            } else {
                None
            };
            let records = arguments.validate_with_options(
                validation.max_dimension,
                &timings,
                validation.config,
                observer,
            );
            if let Err(error) = fs::write(&validation.output, format!("{arguments}\n")) {
                return report_io(&validation.output, "write output", &error);
            }
            if let Some(path) = validation.timings {
                let csv = match timing::to_csv(records) {
                    Ok(csv) => csv,
                    Err(error) => return report_io(&path, "serialize timings", &error),
                };
                if let Err(error) = fs::write(&path, csv) {
                    return report_io(&path, "write timings", &error);
                }
            }
        }
        ExitCode::SUCCESS
    }
}

fn main() -> ExitCode {
    match parse_command() {
        Ok(Some(command)) => command.run(),
        Ok(None) => {
            print!("{HELP}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("validate_arguments: {error}. See --help for usage.");
            ExitCode::from(2)
        }
    }
}
