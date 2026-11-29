use std::{
    fs,
    path::{Path, PathBuf},
    process::{self, Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

const INPUT: &str = include_str!("fixtures/validate_arguments_input.md");
const EXPECTED: &str = include_str!("fixtures/validate_arguments_output.md");
const SMT_INPUT: &str = include_str!("fixtures/validate_arguments_naturaldeductionsmt_input.md");
const SMT_EXPECTED: &str =
    include_str!("fixtures/validate_arguments_naturaldeductionsmt_output.md");

const MALFORMED: &str = r"# First

Given:

- Missing inline math
- $x +$

WTS $x +$ by induction on $x + 1$

1. WTS $x +$

   1. Missing claim
   2. $x +$
2. Missing outer claim

# Second

WTS $\frac{$
";

struct Workspace(PathBuf);

impl Workspace {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path =
                std::env::temp_dir().join(format!("validate_arguments-{}-{id}", process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("could not create test directory: {error}"),
            }
        }
    }

    fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    fn input(&self, source: &str) -> PathBuf {
        let path = self.path("arguments.md");
        fs::write(&path, source).unwrap();
        path
    }
}

impl Drop for Workspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn cli() -> Command {
    Command::new(env!("CARGO_BIN_EXE_validate_arguments"))
}

fn validate(input: &Path, output: &Path, options: &[&str]) -> Output {
    cli()
        .arg(input)
        .arg("--output")
        .arg(output)
        .args(options)
        .output()
        .unwrap()
}

fn status(run: &Output, expected: i32) -> &str {
    let stderr = std::str::from_utf8(&run.stderr).unwrap();
    assert_eq!(run.status.code(), Some(expected), "{stderr}");
    stderr
}

#[test]
fn default_and_smt_only_match_validation_fixtures() {
    let dir = Workspace::new();
    let output = dir.path("report.md");
    for (source, options, expected) in [
        (INPUT, &[][..], EXPECTED),
        (SMT_INPUT, &["--natural-deduction-smt"][..], SMT_EXPECTED),
    ] {
        let run = validate(&dir.input(source), &output, options);
        assert!(status(&run, 0).is_empty());
        assert_eq!(fs::read_to_string(&output).unwrap(), expected);
    }
}

#[test]
fn backend_flags_select_exactly_the_requested_backends() {
    let dir = Workspace::new();
    let input = dir.input(SMT_INPUT);
    let output = dir.path("report.md");
    status(
        &validate(&input, &output, &["--qf-ra", "--max-dimension", "0"]),
        0,
    );
    let qf_ra = fs::read_to_string(&output).unwrap();
    assert!(qf_ra.contains("counterexample found"));
    assert!(!qf_ra.contains("Proof tree:"));

    status(&validate(&input, &output, &["--natural-deduction"]), 0);
    let local = fs::read_to_string(&output).unwrap();
    assert!(local.contains("<summary>Inconclusive</summary>"));
    assert!(!local.contains("counterexample found"));
    assert!(!local.contains("SMT proof search:"));

    status(
        &validate(
            &input,
            &output,
            &["--qf-ra", "--natural-deduction", "--natural-deduction-smt"],
        ),
        0,
    );
    let combined = fs::read_to_string(&output).unwrap();
    assert!(combined.contains("counterexample found"));
    assert!(combined.contains("verified by implication elimination"));
}

#[test]
fn parse_only_reports_independent_errors_and_creates_no_report() {
    let dir = Workspace::new();
    let input = dir.input(INPUT);
    let run = cli().arg(&input).arg("--parse-only").output().unwrap();
    assert!(status(&run, 0).is_empty());
    assert!(run.stdout.is_empty());
    assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 1);

    let input = dir.input(MALFORMED);
    let run = cli().arg(&input).arg("--parse-only").output().unwrap();
    let stderr = status(&run, 1);
    assert!(run.stdout.is_empty());
    let expected = [
        "5:1: expression list item must contain exactly one inline math expression",
        "6:3: unsupported TeX in Given expression",
        "8:5: unsupported TeX in WTS expression",
        "8:27: induction target must be a variable",
        "10:8: unsupported TeX in WTS expression",
        "12:4: proof sentence must contain exactly one inline math expression",
        "13:7: unsupported TeX in proof sentence",
        "14:1: proof sentence must contain exactly one inline math expression",
        "18:5: invalid TeX in WTS expression",
    ];
    assert_eq!(stderr.lines().count(), expected.len(), "{stderr}");
    for (line, diagnostic) in stderr.lines().zip(expected) {
        assert!(
            line.starts_with(&format!("{}:{diagnostic}", input.display())),
            "{line}"
        );
    }
    assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 1);

    let output = dir.path("report.md");
    assert_eq!(status(&validate(&input, &output, &[]), 1), stderr);
    assert!(!output.exists());
    fs::write(&output, "existing report").unwrap();
    status(&validate(&input, &output, &[]), 1);
    assert_eq!(fs::read_to_string(output).unwrap(), "existing report");
}

#[test]
fn parse_only_recovers_after_malformed_goal_structure() {
    let input = Workspace::new();
    let path = input.input(
        "# Missing givens list\n\nGiven:\n\nUnexpected paragraph\n\nWTS $x +$\n\n1. Missing claim\n",
    );
    let run = cli().arg(&path).arg("--parse-only").output().unwrap();
    let stderr = status(&run, 1);
    for message in [
        "3:1: Given must be followed by an unordered expression list",
        "5:1: unexpected content before WTS",
        "7:5: unsupported TeX in WTS expression",
        "9:1: proof sentence must contain exactly one inline math expression",
    ] {
        assert!(stderr.contains(message), "{stderr}");
    }
}

#[test]
fn command_line_and_io_failures_have_distinct_statuses() {
    let dir = Workspace::new();
    let input = dir.input("# Reflexivity\n\nWTS $1 = 1$\n");
    let output = dir.path("report.md");
    let run = cli().arg("--help").output().unwrap();
    assert!(status(&run, 0).is_empty());
    assert!(
        String::from_utf8(run.stdout)
            .unwrap()
            .contains("--parse-only")
    );
    assert!(
        status(&cli().arg(&input).output().unwrap(), 2).contains("validation requires --output")
    );
    assert!(status(&validate(&input, &output, &["--parse-only"]), 2).contains("--parse-only"));
    for option in ["--qf-ra", "--natural-deduction", "--natural-deduction-smt"] {
        let run = cli()
            .arg(&input)
            .args(["--parse-only", option])
            .output()
            .unwrap();
        assert!(status(&run, 2).contains("--parse-only"));
    }
    assert!(
        status(&validate(&input, &output, &["--max-dimension", "-1"]), 2)
            .contains("unsigned integer")
    );
    assert!(!output.exists());
    let run = cli()
        .arg(dir.path("missing.md"))
        .arg("--parse-only")
        .output()
        .unwrap();
    assert!(status(&run, 1).contains("could not read input"));
    assert!(
        status(&validate(&input, &dir.path("missing/report.md"), &[]), 1)
            .contains("could not write output")
    );
}
