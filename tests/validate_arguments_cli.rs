use std::{
    fs,
    path::{Path, PathBuf},
    process::{self, Command, Output},
    sync::atomic::{AtomicUsize, Ordering},
};

const INPUT: &str = include_str!("fixtures/validate_arguments_input.md");
const EXPECTED: &str = include_str!("fixtures/validate_arguments_output.md");
const SMT_INPUT: &str = include_str!("fixtures/validate_arguments_naturaldeductionsmt_input.md");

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
fn default_validation_matches_the_fixture() {
    let dir = Workspace::new();
    let output = dir.path("report.md");
    let run = validate(&dir.input(INPUT), &output, &[]);
    assert!(status(&run, 0).is_empty());
    assert_eq!(fs::read_to_string(&output).unwrap(), EXPECTED);
}

#[test]
fn premise_policy_applies_to_sentences_and_scoped_subgoals() {
    let dir = Workspace::new();
    let output = dir.path("report.md");
    let input = dir.input(
        r"# Sentence

Given:

- $x \in \mathbb{R}$

WTS $x = 0$

1. $x = 0$

# Subgoal

Given:

- $x \in \mathbb{R}$

WTS $x > 0 \implies x = 1$

1. Given:

   - $x > 0$

   WTS $x = 1$
",
    );
    for backend in [None, Some("--qf-ra")] {
        for strict in [false, true] {
            let mut options = vec!["--verbose"];
            options.extend(backend);
            if strict {
                options.push("--validated-premises-only");
            }
            let run = validate(&input, &output, &options);
            let log = status(&run, 0);
            assert!(
                log.contains("Sentence | step 1 | $x = 0$ | counterexample found"),
                "{log}"
            );
            assert!(
                log.contains("Subgoal | goal 1 | $x = 1$ | counterexample found"),
                "{log}"
            );
            let roots: Vec<_> = log
                .lines()
                .filter(|line| line.contains("root goal"))
                .collect();
            assert_eq!(roots.len(), 2);
            let expected = if strict {
                "counterexample found"
            } else {
                "verified"
            };
            assert!(roots.iter().all(|line| line.ends_with(expected)), "{log}");
        }
    }
}

#[test]
fn adaptive_smt_search_accepts_zero_headroom() {
    let dir = Workspace::new();
    let input = dir.input("# Reflexivity\n\nWTS $1 = 1$\n\n1. $1 = 0$\n");
    let output = dir.path("report.md");
    for (options, cap) in [
        (&["--natural-deduction-smt"][..], 2),
        (&["--natural-deduction-smt-rewrite"][..], 2),
        (
            &["--natural-deduction-smt-rewrite", "--smt-headroom", "0"][..],
            1,
        ),
        (&["--natural-deduction-smt", "--smt-headroom", "0"][..], 1),
    ] {
        let run = validate(&input, &output, options);
        assert!(status(&run, 0).is_empty());
        let rendered = fs::read_to_string(&output).unwrap();
        assert!(
            rendered.contains("<summary>✅ verified</summary>"),
            "{rendered}"
        );
        let first = rendered.find("No proof within 2 slots").unwrap();
        let second = rendered.find("No proof within 3 slots").unwrap();
        assert!(first < second, "{rendered}");
        assert!(
            rendered.contains("Found a proof within 2 slots"),
            "{rendered}"
        );
        assert!(!rendered.contains("using the full context"), "{rendered}");
        assert!(rendered.contains("3 rule slots, 3 premises, finop arity 2"));
        assert!(
            rendered.contains(&format!("expression slots {cap} formula, 2 term, 1 type")),
            "{rendered}"
        );
    }
    let run = validate(&input, &output, &["--natural-deduction-smt", "--verbose"]);
    let stderr = status(&run, 0);
    assert!(
        stderr.find("No proof within 2 slots").unwrap()
            < stderr.find("No proof within 3 slots").unwrap()
    );
    let help = cli().arg("--help").output().unwrap();
    assert!(String::from_utf8_lossy(&help.stdout).contains("30-second solver timeout"));
}

#[test]
fn adaptive_smt_search_respects_the_configured_slot_limit() {
    let dir = Workspace::new();
    let input = dir.input("# False claim\n\nWTS $1 = 0$\n");
    let output = dir.path("report.md");
    for backend in ["--natural-deduction-smt", "--natural-deduction-smt-rewrite"] {
        for (limit, expected) in [
            ("0", &["0"][..]),
            ("1", &["1"][..]),
            ("2", &["2"][..]),
            ("4", &["2", "4"][..]),
        ] {
            let run = validate(
                &input,
                &output,
                &[
                    backend,
                    "--smt-timeout-ms",
                    "50",
                    "--smt-max-proof-slots",
                    limit,
                ],
            );
            status(&run, 0);
            let report = fs::read_to_string(&output).unwrap();
            let attempted_slots: Vec<_> = report
                .lines()
                .filter_map(|line| line.split_once(" slots using the givens and previous step"))
                .map(|(stage, _)| stage.split_whitespace().last().unwrap())
                .collect();
            assert_eq!(attempted_slots, expected, "{report}");
        }
    }
}

#[test]
fn timings_and_verbose_are_independent_of_validation_output() {
    let dir = Workspace::new();
    let input = dir.input(
        "# Nested\n\nWTS $1 = 1$\n\n1. WTS $1 = 1$\n\n   1. $1 = 1$\n2. $1 = 0$\n\n# Second\n\nWTS $2 = 2$\n",
    );
    let output = dir.path("report.md");
    let timing = dir.path("report.timing.csv");
    let timing_path = timing.to_str().unwrap();
    let run = validate(&input, &output, &["--timings", timing_path]);
    assert!(status(&run, 0).is_empty());
    let baseline = fs::read_to_string(&output).unwrap();
    let mut reader = csv::Reader::from_path(&timing).unwrap();
    let headers = reader.headers().unwrap();
    assert_eq!(&headers[0], "test_case");
    assert_eq!(&headers[1], "max_dimension");
    let total = headers
        .iter()
        .position(|field| field == "total_ms")
        .unwrap();
    let rows: Vec<_> = reader.records().map(Result::unwrap).collect();
    assert_eq!(rows.len(), 2);
    assert_eq!(&rows[0][0], "Nested");
    assert_eq!(&rows[1][0], "Second");
    assert!(rows[0][total].parse::<f64>().unwrap() > 0.0);

    let run = validate(&input, &output, &["--timings", timing_path, "--verbose"]);
    let stderr = status(&run, 0);
    assert!(run.stdout.is_empty());
    assert_eq!(
        stderr.lines().collect::<Vec<_>>(),
        [
            "Nested | step 1.1 | $1 = 1$ | verified",
            "Nested | goal 1 | $1 = 1$ | verified",
            "Nested | step 2 | $1 = 0$ | counterexample found",
            "Nested | root goal | $1 = 1$ | verified",
            "Second | root goal | $2 = 2$ | verified",
        ]
    );
    assert_eq!(fs::read_to_string(&output).unwrap(), baseline);
}

#[test]
fn validation_options_reject_conflicts_and_parse_errors_preserve_outputs() {
    let dir = Workspace::new();
    let input = dir.input(MALFORMED);
    let output = dir.path("report.md");
    let timing = dir.path("report.timing.csv");
    let timing_path = timing.to_str().unwrap();
    for flags in [
        &["--verbose"][..],
        &["--validated-premises-only"][..],
        &["--timings", timing_path][..],
        &["--smt-headroom", "0"][..],
        &["--smt-timeout-ms", "1"][..],
        &["--smt-max-proof-slots", "1"][..],
    ] {
        let run = cli()
            .arg(&input)
            .arg("--parse-only")
            .args(flags)
            .output()
            .unwrap();
        assert!(status(&run, 2).contains("--parse-only"));
    }
    for flags in [
        ["--natural-deduction-smt", "--natural-deduction-smt-rewrite"],
        ["--natural-deduction-smt-rewrite", "--natural-deduction-smt"],
    ] {
        assert!(status(&validate(&input, &output, &flags), 2).contains("mutually exclusive"));
    }
    let alias = dir.path("./report.md");
    let run = validate(&input, &output, &["--timings", alias.to_str().unwrap()]);
    assert!(status(&run, 2).contains("different paths"));
    let run = validate(&input, &output, &["--smt-headroom", "0"]);
    assert!(status(&run, 2).contains("requires --natural-deduction-smt"));
    for (option, bad, diagnostic) in [
        ("--smt-timeout-ms", "0", "positive integer"),
        ("--smt-max-proof-slots", "-1", "unsigned integer"),
    ] {
        let run = validate(&input, &output, &[option, "1"]);
        assert!(status(&run, 2).contains("requires --natural-deduction-smt"));
        let backend = "--natural-deduction-smt";
        let run = validate(&input, &output, &[backend, option, bad]);
        assert!(status(&run, 2).contains(diagnostic));
        let run = validate(&input, &output, &[backend, option, "1", option, "2"]);
        assert!(status(&run, 2).contains("may be specified once"));
    }
    for bad in ["-0.1", "NaN", "inf"] {
        let run = validate(
            &input,
            &output,
            &["--natural-deduction-smt", "--smt-headroom", bad],
        );
        assert!(status(&run, 2).contains("nonnegative decimal"));
    }
    assert!(!output.exists());
    assert!(!timing.exists());
    let run = validate(&input, &output, &["--timings", timing_path, "-v"]);
    assert!(status(&run, 1).contains("unsupported TeX"));
    assert!(!output.exists());
    assert!(!timing.exists());
    fs::write(&output, "existing report").unwrap();
    fs::write(&timing, "existing timings").unwrap();
    status(&validate(&input, &output, &["--timings", timing_path]), 1);
    assert_eq!(fs::read_to_string(output).unwrap(), "existing report");
    assert_eq!(fs::read_to_string(timing).unwrap(), "existing timings");
}

#[cfg(unix)]
#[test]
fn timing_path_cannot_alias_the_markdown_report() {
    let dir = Workspace::new();
    let input = dir.input("# Reflexivity\n\nWTS $1 = 1$\n");
    let output = dir.path("report.md");
    let timing = dir.path("report.timing.csv");
    let options = ["--timings", timing.to_str().unwrap()];
    std::os::unix::fs::symlink("report.md", &timing).unwrap();
    assert!(status(&validate(&input, &output, &options), 2).contains("different paths"));
    assert!(!output.exists());

    fs::remove_file(&timing).unwrap();
    fs::write(&output, "existing report").unwrap();
    fs::hard_link(&output, &timing).unwrap();
    assert!(status(&validate(&input, &output, &options), 2).contains("different paths"));
    assert_eq!(fs::read_to_string(output).unwrap(), "existing report");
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
    status(
        &validate(&input, &output, &["--natural-deduction-smt-rewrite"]),
        0,
    );
    let restricted = fs::read_to_string(&output).unwrap();
    let chain = restricted.split_once("# Chained implications").unwrap().1;
    assert!(chain.contains("No proof within 3 slots"), "{chain}");
    assert!(
        !chain.contains("verified by implication elimination"),
        "{chain}"
    );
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
    for option in [
        "--qf-ra",
        "--natural-deduction",
        "--natural-deduction-smt",
        "--natural-deduction-smt-rewrite",
    ] {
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

#[test]
fn automatic_axioms_replay_through_the_validator() {
    let dir = Workspace::new();
    let output = dir.path("proof.md");
    for (source, law, eliminations) in [
        (
            include_str!("../examples/smt_axioms/transpose-involution.md"),
            "transpose involution",
            1,
        ),
        (
            include_str!("../examples/smt_axioms/transpose-product.md"),
            "transpose product",
            2,
        ),
        (
            include_str!("../examples/smt_axioms/transpose-vector.md"),
            "transpose product",
            2,
        ),
        (
            include_str!("../examples/smt_axioms/left-identity.md"),
            "left identity",
            1,
        ),
        (
            include_str!("../examples/smt_axioms/norm-compound.md"),
            "self product nonnegative",
            1,
        ),
    ] {
        let run = validate(&dir.input(source), &output, &["--natural-deduction-smt"]);
        status(&run, 0);
        let report = fs::read_to_string(&output).unwrap();
        assert!(
            report.contains("✅ verified") && report.contains(law),
            "{report}"
        );
        assert_eq!(
            report.matches(r"(\forall E)").count(),
            eliminations,
            "{report}"
        );
        assert!(!report.contains("Supporting facts:"));
        if law == "self product nonnegative" {
            assert!(report.contains(r"Q x \in") && report.contains(r"\mathrm{assoc}"));
        }
    }
}

#[test]
fn axiom_flags_require_full_smt_and_known_families() {
    let dir = Workspace::new();
    let input = dir.input("# Axiom options\n\nWTS $1=1$\n");
    for options in [
        vec!["--smt-axioms", "all"],
        vec![
            "--natural-deduction-smt-rewrite",
            "--smt-axioms",
            "transpose",
        ],
        vec!["--natural-deduction-smt", "--smt-axioms", "unknown"],
    ] {
        assert!(
            !validate(&input, &dir.path("proof.md"), &options)
                .status
                .success()
        );
    }
    status(
        &validate(
            &input,
            &dir.path("proof.md"),
            &[
                "--natural-deduction-smt",
                "--smt-axioms",
                "transpose",
                "--smt-axioms",
                "subspaces",
            ],
        ),
        0,
    );
}

#[test]
fn concrete_transpose_control_replays_with_library_off() {
    let dir = Workspace::new();
    let output = dir.path("control.md");
    status(
        &validate(
            &dir.input(include_str!("../examples/smt_axioms/transpose-concrete.md")),
            &output,
            &["--natural-deduction-smt", "--no-auto-smt-axioms"],
        ),
        0,
    );
    let report = fs::read_to_string(output).unwrap();
    assert!(report.contains("✅ verified") && report.contains(r"\mathrm{subst}"));
    assert!(!report.contains("transpose product"));
}
