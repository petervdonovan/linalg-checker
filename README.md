This work-in-progress tool validates assertions involving finite-dimensional linear algebra on a best-effort basis using a combination of SMT solving and searching for counterexamples.

For design docs, see `docs/`.

For input/output examples, see `tests/fixtures`. For example, `tests/fixtures/validate_arguments_input.md` is an input to this system with `tests/fixtures/validate_arguments_output.md` as a corresponding output.

## Validate an argument file

```sh
cargo run --bin validate_arguments -- input.md --output output.md
cargo run --bin validate_arguments -- input.md --parse-only
```

Validation requires an output path and defaults to QF_RA and local natural
deduction. Pass any combination of `--qf-ra`, `--natural-deduction`, and
`--natural-deduction-smt` to run exactly those backends. The maximum dimension
defaults to 2 and can be set with `--max-dimension N`. SMT natural deduction
uses bounded proof search with a five-second timeout. See `--help` for its
search limits.

Parse-only mode prints diagnostics with file, line, and column to stderr and
exits silently for valid input. A parse error leaves any output path untouched.
Exit codes are 0 for a completed run (including reports with counterexamples),
1 for parse or file errors, and 2 for invalid command-line usage.
