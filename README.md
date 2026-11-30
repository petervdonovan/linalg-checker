This work-in-progress tool validates assertions involving finite-dimensional linear algebra on a best-effort basis using a combination of SMT solving and searching for counterexamples.

For design docs, see `docs/`.

For input/output examples, see `tests/fixtures`. For example, `tests/fixtures/validate_arguments_input.md` is an input to this system with `tests/fixtures/validate_arguments_output.md` as a corresponding output.

## Validate an argument file

```sh
cargo run --bin validate_arguments -- input.md --output output.md
cargo run --bin validate_arguments -- input.md --output output.md --timings timing.csv --verbose
cargo run --bin validate_arguments -- input.md --parse-only
```

Each step is checked against the preceding claims. Later steps can use a claim
even when its check found a counterexample or was inconclusive. A completed
subgoal contributes its statement under its givens. Pass
`--validated-premises-only` to require a successful check before using a claim.

Validation requires an output path and defaults to QF_RA and local natural
deduction. Pass any combination of `--qf-ra`, `--natural-deduction`, and
`--natural-deduction-smt` to run exactly those backends. Select `--natural-deduction-smt-rewrite` in
place of `--natural-deduction-smt` to limit SMT inferences to substitution,
equality reflexivity, associativity, and commutativity. Either SMT mode can use
a given equality in both directions. The maximum dimension
defaults to 2 and can be set with `--max-dimension N`. SMT natural deduction
tries up to two rule slots with the givens and previous step, then the maximum
with those premises and, if the context differs, with the full context. The
maximum defaults to three and can be set with `--smt-max-proof-slots N`. Each
stage defaults to a 30-second solver timeout, configurable in milliseconds with
`--smt-timeout-ms MS`. Both options apply to either SMT mode. The timeout must
be positive, and a zero slot limit allows only proofs without inference slots.
The report includes each attempted stage. Formula slots, type
slots, and finite-operator arity adapt to that stage's inputs, with 20% headroom
rounded up. Proof inputs are sized to support the
rules at that arity. With either SMT mode, use `--smt-headroom 0`
for no extra capacity or pass another nonnegative decimal fraction.

Full SMT natural deduction selects axiom families from the checked goal and
visible premises at each search stage. Selections accumulate across operators.

| Input | Family |
| --- | --- |
| Transpose | `transpose` |
| Euclidean norm, inner product, or a transposed column vector multiplied by a column vector | `inner-product` |
| Real or matrix addition, negation, or multiplication; a zero matrix or identity; real ≥ or ≠ | `algebra` |
| Null space or range | `subspaces` |

Arithmetic inside type dimensions does not trigger algebra. Use the repeatable
`--smt-axioms FAMILY` option to add families, or `--smt-axioms all` for all four.
Use `--no-auto-smt-axioms` for explicit selection or a library-off control.
The rewrite-only SMT preset keeps automatic selection disabled.
Proof trees show each library law by name and the typed instantiations used.
Run a rectangular transpose proof and compare the benchmark configurations with

```sh
cargo run --bin validate_arguments -- examples/smt_axioms/transpose-product.md --output /tmp/product.md --natural-deduction-smt
cargo run --release --example benchmark_smt_axioms -- positive 15000 > /tmp/axioms.csv
```

The default `positive` suite requires each goal to verify using its named library axiom, with a 15-second solver budget per stage. It exits with an error if a proof is missing.
Use `all` to compare library-off, explicit-given, selected-family, all-family,
and fixed-depth runs. Replace `all` with a probe name such as `scalar-cancel`
to measure one case. Rows report the SAT bounds, axiom leaves, build and solve
times, replay result, and final validator outcome. The timeout is per stage
and applies to solving. Building a large query can take longer.

`--timings PATH` writes timing measurements in milliseconds to a CSV file with
one row per argument. `-v` or `--verbose` streams completed proof steps and goals
to stderr. When both options are enabled, validation time includes progress
reporting.

Parse-only mode prints diagnostics with file, line, and column to stderr and
exits silently for valid input. A parse error leaves any output path untouched.
Exit codes are 0 for a completed run (including reports with counterexamples),
1 for parse or file errors, and 2 for invalid command-line usage.
