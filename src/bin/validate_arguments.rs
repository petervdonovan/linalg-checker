use std::{
    env, fs,
    path::{Path, PathBuf},
    process::ExitCode,
};

use linalg_sandbox::{
    natural_deduction::smt_backend::{ExpressionLimits, SearchLimits},
    timing::Timings,
    validate_argument::{Arguments, ValidationConfig},
};

const DEFAULT_MAX_DIMENSION: u64 = 2;
const SMT_LIMITS: SearchLimits = SearchLimits {
    max_rule_slots: 2,
    max_premises: 2,
    max_finop_arity: 2,
    expressions: ExpressionLimits {
        formula: 3,
        term: 2,
        ty: 1,
    },
    max_root_dependencies: None,
    timeout_ms: Some(5_000),
};

const HELP: &str = "\
Usage: validate_arguments INPUT.md --output OUTPUT.md [OPTIONS]
       validate_arguments INPUT.md --parse-only

Options:
  --output PATH            Write the annotated Markdown to PATH
  --parse-only             Report parse errors without running validation
  --qf-ra                  Enable concrete-environment counterexample search
  --natural-deduction      Enable local natural deduction
  --natural-deduction-smt  Enable bounded SMT natural deduction proof search
  --max-dimension N        Set the maximum dimension (default: 2)
  -h, --help               Print help

With no backend flags, QF_RA and local natural deduction are enabled.
If any backend flags are present, only the named backends are enabled.
SMT proof search uses a 5000 ms timeout, 2 rule slots, 2 premises, finop arity 2,
expression limits of 3 formula, 2 term, and 1 type occurrences, and unlimited root
dependencies. Parse-only mode takes no validation options.
";

struct Validation {
    output: PathBuf,
    max_dimension: u64,
    config: ValidationConfig,
}

struct Command {
    input: PathBuf,
    validation: Option<Validation>,
}

fn parse_command() -> Result<Option<Command>, String> {
    let mut args = env::args_os().skip(1);
    let mut input = None;
    let mut output = None;
    let mut max_dimension = None;
    let mut parse_only = false;
    let mut positional_only = false;
    let mut config = ValidationConfig {
        qf_ra: false,
        natural_deduction: false,
        natural_deduction_smt: None,
    };
    while let Some(arg) = args.next() {
        if !positional_only {
            match arg.to_str() {
                Some("-h" | "--help") => return Ok(None),
                Some("--") => {
                    positional_only = true;
                    continue;
                }
                Some("--output") => {
                    let path = args
                        .next()
                        .filter(|path| !path.as_encoded_bytes().starts_with(b"-"))
                        .ok_or("--output requires a path")?;
                    if output.replace(PathBuf::from(path)).is_some() {
                        return Err("--output may be specified once".into());
                    }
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
                Some("--qf-ra") => {
                    config.qf_ra = true;
                    continue;
                }
                Some("--natural-deduction") => {
                    config.natural_deduction = true;
                    continue;
                }
                Some("--natural-deduction-smt") => {
                    config.natural_deduction_smt = Some(SMT_LIMITS);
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
    let has_backend_flags =
        config.qf_ra || config.natural_deduction || config.natural_deduction_smt.is_some();
    let validation = if parse_only {
        if output.is_some() || max_dimension.is_some() || has_backend_flags {
            return Err("--parse-only cannot be combined with validation options".into());
        }
        None
    } else {
        Some(Validation {
            output: output.ok_or("validation requires --output PATH")?,
            max_dimension: max_dimension.unwrap_or(DEFAULT_MAX_DIMENSION),
            config: if has_backend_flags {
                config
            } else {
                ValidationConfig::default()
            },
        })
    };
    Ok(Some(Command { input, validation }))
}

fn report_io(path: &Path, operation: &str, error: &std::io::Error) -> ExitCode {
    eprintln!("{}: could not {operation}: {error}", path.display());
    ExitCode::FAILURE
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
            arguments.validate_with_config(
                validation.max_dimension,
                &Timings::default(),
                validation.config,
            );
            if let Err(error) = fs::write(&validation.output, format!("{arguments}\n")) {
                return report_io(&validation.output, "write output", &error);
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
