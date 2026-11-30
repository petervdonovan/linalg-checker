This work-in-progress tool validates assertions involving finite-dimensional linear algebra on a best-effort basis using a combination of SMT solving and searching for counterexamples.

For design docs, see `docs/`.

For input/output examples, see `tests/fixtures`. For example, `tests/fixtures/validate_arguments_input.md` is an input to this system with `tests/fixtures/validate_arguments_output.md` as a corresponding output.

## Validate an argument file

```sh
cargo run --bin validate_arguments -- input.md --output output.md
cargo run --bin validate_arguments -- input.md --output output.md --timings timing.csv --verbose
cargo run --bin validate_arguments -- input.md --parse-only
```

Validation requires an output path and defaults to QF_RA and local natural
deduction. Pass any combination of `--qf-ra`, `--natural-deduction`, and
`--natural-deduction-smt` to run exactly those backends. The maximum dimension
defaults to 2 and can be set with `--max-dimension N`. SMT natural deduction
tries two and then three rule slots with the givens and previous step, followed
by three slots with the full context when it differs. Each stage has a 30-second
solver timeout. The report includes each attempted stage. Formula slots, type
slots, and finite-operator arity adapt to that stage's inputs, with 20% headroom
rounded up. Proof inputs are sized to support the
rules at that arity. With `--natural-deduction-smt`, use `--smt-headroom 0`
for no extra capacity or pass another nonnegative decimal fraction.

`--timings PATH` writes timing measurements in milliseconds to a CSV file with
one row per argument. `-v` or `--verbose` streams completed proof steps and goals
to stderr. When both options are enabled, validation time includes progress
reporting.

Parse-only mode prints diagnostics with file, line, and column to stderr and
exits silently for valid input. A parse error leaves any output path untouched.
Exit codes are 0 for a completed run (including reports with counterexamples),
1 for parse or file errors, and 2 for invalid command-line usage.
