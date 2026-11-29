# One-step natural deduction

`follows_from_natural_deduction(context, written, interpreter, checks)` checks a
single principal inference with conjunction preparation against the visible context. The interpreter resolves the
new occurrence in its lexical scope. The returned established result contains
both its `CheckedFormula` and derivation proposals; acceptance uses that checked
conclusion directly. Facts accepted as verified or likely are equally available.

The supported rules are existential introduction, witness opening, universal
introduction/elimination, implication introduction, conjunction introduction/elimination,
and contextual reuse. Conjunction premises may be assembled from contextual views;
missing premises are not proved by another implication or quantifier rule. Dimension evidence retains scope dependencies
without propagating verification statuses.

## Immutable interpretations

`CheckedFormula` has private contents and is created only by successful central
formula analysis. It keeps the written expression, an analyzed interpreted
meaning, and the identities/types of its free parameters. The natural deduction
context accepts checked formulas and checked alternatives, never optional analysis.

Contextual surface interpretation (including ellipses) precedes matching and
preserves logical quantifiers. Identical text in a stronger local scope can acquire
a different meaning and must be justified again. Reuse compares frozen meanings;
the proof records whether it is a literal repetition or a resolved contextual view.

Concrete lowering is a separate consumer. The validator's append-only cache is
keyed by interpretation identity, including unsupported-lowering results. It lowers
frozen meanings without resynthesizing contextual notation. Child occurrences and
automatic implication exports cannot overwrite a parent's prepared interpretation.

## Bindings and acceptance

Typed formulas retain lexical quantifier bindings. Capture-safe renaming reserves
all names, including names in type annotations, and respects sequence and set
binders. Domains and endpoints use the outer scope; bodies use their own binding.
Value annotations are reconstructed from frozen lexical free types and saved
binder maps, rather than re-inferring binders against a later context.

Checking is read-only. Witness candidates are first interpreted in provisional
typing scopes and rematched against the selected source. Acceptance explicitly
chooses the first suitable source and commits one opening. Failed checks and
foreign proof references cannot partially register assumptions or witnesses.

Witness discharge replaces the local payload assumption with the source
existential's dependencies when its variables are absent from the conclusion,
remaining assumptions, and dependent types. Goals use the same inference rules;
a locally valid witness-bearing conclusion may be ineligible for export.

## Shared storage and scoped visibility

Each root owns an append-only `ProofStore` shared through `Rc` by child contexts.
Immutable fact contents and derivations are stored once. Contexts clone only their
visibility/active-derivation handles and scoped typing state. Inspecting a stored
proof does not make it available as a premise in another scope.

Scope exit creates an `ExportDelta` containing newly eligible facts/derivations,
excluding unchanged inherited entries. Applying it updates visibility without
copying or reregistering records. Superseded derivations remain inspectable through
stable IDs. Deltas and checked formulas from another root store are rejected.

Assumption dependencies describe scope only. Independent facts from failed goals
may export; facts requiring local assumptions or free parameters remain local.
Externally checked SMT facts retain the existing conservative dependency policy.

## Local evidence and rendering

`ProofInput` distinguishes contextual leaves from intermediate conclusions and
local rule applications. Conjunction projections record immediate operand indices;
nested projections form explicit elimination chains. Conjunction introduction
preserves operand order and nesting. Neither operation admits intermediate facts.
`ReuseKind` distinguishes literal repetitions, resolved meanings, and checked
elaborated views rather than using a conjunction projection as generic reuse.

`NaturalDeductionProof::to_tex(conclusion)` renders a math-mode proof tree, and
`details(conclusion)` provides shared Markdown explanations plus that tree,
omitting trees consisting only of literal or resolved contextual reuse. Neither
operation accesses the proof store: contextual facts remain leaves even when their
archived proofs are long. Discharged formulas are saved with the local evidence
and assigned deterministic presentation labels. The validator supplies summaries,
HTML wrappers, and validation-specific warnings only. A final elaborated view is
shown explicitly, including when a witness proves an existential equivalent to a
surface membership statement.

## Standalone SMT proof search

`smt_backend::find_proof(context, conclusion, interpreter, limits, timings)` uses
Z3's SAT tactic. It returns a checked goal and one independently replayed
derivation for the caller to record. The Boolean query supports introduction
and elimination for conjunction, disjunction, implication, universal and
existential quantification, equality reflexivity, and forward equality substitution
(`subst`). From `p = q` and `P(p,p)`, one substitution can derive `P(q,p)`,
`P(p,q)`, or `P(q,q)`. It consumes two formula premises and one proof slot.
The proof records the replaced occurrence paths, including an empty path for
a whole-formula replacement. Replay checks them in scoped syntax so that
substitution under a binder preserves free variables.

One `assoc` inference regroups addition, multiplication, conjunction, or
disjunction anywhere in a formula while preserving operand order and the
dependencies of its single premise. For example, regrouping a flat sum as
`a + (b + c) + d` exposes the middle sum to an ordinary `subst` step using
`b + c = t`. Each step occupies a proof slot. Empty and unary operators
retain their explicit grouping.

One `comm` inference permutes the immediate operands of addition, conjunction,
or disjunction. It uses one formula premise and one proof slot. Several
occurrences can change in the same inference, preserving grouping and repeated
operands. For example, `(a + b)(c + d)` can become `(b + a)(d + c)`.
Multiplication keeps its factors in order. The scoped premise and conclusion
suffice to replay the rule independently of the SAT permutation choices.

### Search limits

Supply all three `ExpressionLimits` in `SearchLimits::expressions`. Each
capacity counts compound occurrences per formula, judgment term, or judgment
type. Leaves cost zero. Finite operators have direct ordered operands, so
`And(p,q,r)` costs one formula slot, and `And(Or(p,q),Or(p,q))` costs three.
Ordinary nonempty list cells, including matrix cell lists, count as compound
occurrences. A quantified formula includes its domain and body. A declaration's
type also has to fit its independent type budget. Natural literal values have
two payload bits, covering 0 through 3. Larger input literals return an encoding error.

Proof slots have topological order. Each active inference selects ordered
premises from later slots or contextual sources. Several premises can select
the same slot. Contextual reuse requires zero proof slots. A local declaration
uses one slot. Reflexivity uses one slot and zero premises.
`max_finop_arity` limits finite-operator operands at any expression depth.
`max_premises` limits proof inputs independently, so projecting a conjunct
requires one premise even when the conjunction is wide.

Each contextual derivation and temporary assumption has its own source
identity. Replayed dependency sets track these identities through sharing and
discharge. Disjunction elimination discharges assumptions separately in each
case and retains dependencies of its major premise. A declaration's formula
and judgment outputs have separate identities. Universal elimination and
existential introduction select a term and its type from the same judgment.
Owner rules check freshness at the conclusion and all retained assumptions.
`max_root_dependencies: Some(0)` requires a closed proof; `None` permits
any set of ambient dependencies. A successful search leaves recording and
witness discharge to the caller.

`NoProofWithinBounds` reports exhausted budgets. Timeout, unknown, unsupported
input, invalid goal, and replay failure have distinct error results. The
scoped expression codec supplies concrete syntax and binding information for
construction and replay. Solver assertions contain only Boolean operations.

### Results and timings

The [SAT proof-search report](snapshots/smt_backend.md) lists the
benchmark cases, their effective bounds, outcomes, and decoded proofs. Each
case has a 30-second solver timeout. The timing CSV gives query construction
(`query_ms`), solving (`z3_sat_ms`), model decoding and replay (`decode_ms`),
and total search time (`total_ms`) in milliseconds. Context setup and report
rendering are outside the timers.

Refresh the Markdown and its adjacent ignored `smt_backend.timing.csv` together:

```sh
REFRESH_SMT_REPORT=1 cargo test --lib backend_proof_snapshots -- --test-threads=1
```

An ordinary run of that test compares the generated Markdown with the committed snapshot. The [diameter-reduction comparison](../../docs/sat-diameter-reduction.md) gives per-case timings with the production shortcuts enabled and disabled.

### Commutativity circuit size

For two formula groups of capacity $F$ and schema field width $d$, the
`comm` circuit has $F^2$ subtree comparisons and $Fd^2$ permutation bits.
Each premise row's permutation is shared across every candidate conclusion
row. Run `cargo test --lib comm_grid_sizes -- --ignored --nocapture` to
count distinct reachable Boolean AST nodes before SAT preprocessing.

| Compound rows | Field width | Permutation bits | Subtree cells | Boolean AST nodes |
|---:|---:|---:|---:|---:|
| 2 | 3 | 18 | 4 | 1,577 |
| 3 | 3 | 27 | 9 | 2,871 |
| 4 | 3 | 36 | 16 | 4,614 |
| 4 | 4 | 64 | 16 | 6,334 |

### Bag-of-symbols experiment

The production encoding summarizes each formula group by the set of leaf values
it contains. Presence includes leaves under binders, inside types and in lists.
For example, conjunction introduction equates the result's leaf set with the
union of its present premises' sets. The extended experimental vocabulary also
tracks compound constructors and operators. In that vocabulary the union for
conjunction introduction includes the conjunction symbol itself.

Each configuration below ran once in a fresh process on the same 50 cases with
diameter shortcuts enabled. All three proved 39 cases and returned bounded UNSAT
on 11, with no timeouts. Times are summed seconds.

| Vocabulary | Build | Solve | Replay | Total |
|---|---:|---:|---:|---:|
| Off | 3.15 | 44.23 | 0.44 | 48.06 |
| Leaves | 3.38 | 35.62 | 0.44 | 39.67 |
| Leaves and constructors | 3.49 | 52.42 | 0.45 | 56.62 |

The four-slot shared-descendant case accounts for most of the leaves-only gain:
solve time fell from 9.88 s to 1.21 s. Adding constructors raised that case to
16.27 s, although it improved nested case analysis from 8.05 s with leaves to
6.07 s. Leaves only is the default based on aggregate total time.

The comparison CSVs are saved alongside the [production report](snapshots/smt_backend.md).
To repeat the experiment, run the ignored tests `proof_report_bos_off`,
`proof_report_bos_leaves`, and `proof_report_bos_extended` in separate,
sequential invocations of `cargo test --lib TEST_NAME -- --ignored --test-threads=1`.

### Parallel SAT experiment

The SAT tactic accepts a per-invocation `threads` parameter. Production uses
one solver thread. On a Ryzen 5 5500U with Z3 5.0.0, six threads used multiple
cores but took longer across the 50 report cases in each of three rounds.

| Round | Run order | Solve, 1 thread | Solve, 6 threads | Total, 1 thread | Total, 6 threads |
|---|---|---:|---:|---:|---:|
| 1 | 1, 6 | 36.06 s | 45.94 s | 40.45 s | 50.33 s |
| 2 | 6, 1 | 41.00 s | 55.17 s | 45.75 s | 59.63 s |
| 3 | 1, 6 | 41.12 s | 59.08 s | 45.88 s | 63.88 s |

Each configuration produced 39 SAT and 11 bounded UNSAT results in every
round. All witnesses passed replay. The median aggregate total increased by
30% with six threads. Median solve time for existential elimination with a
local case proof improved from 15.42 s to 9.20 s. Process CPU time on that
fixture averaged 4.34–4.52 cores across the six-thread invocations. The
four-slot shared-descendant case slowed from 1.36 s to 9.18 s, the insufficient
shared-descendant budget from 3.92 s to 6.29 s, and closed modus ponens from
2.01 s to 3.96 s.

The Linux benchmark runs one case at a time in a fresh process, with affinity
to one logical CPU per physical core across six cores. Both configurations
have a 5 GiB virtual address-space limit per case, two glibc allocation arenas,
and a 30-second solver timeout. No case hit the memory or time limit. Phase
timings exclude launching the process and setting up the fixture. Fresh
processes also reset Z3's state for each case, so use the paired CSVs for this
comparison. CPU samples use Linux process ticks over the timed query (100
ticks per second on this host).

Reproduce the six runs with `python3 scripts/benchmark_sat_threads.py`. The
`--summarize-only` option regenerates per-case medians from the saved raw
CSVs. To compare the median solve and total times from the repository root:

```sh
d=src/natural_deduction/snapshots/smt_backend.threads
uv run scripts/compare_timings.py "$d-1.median.timing.csv" "$d-6.median.timing.csv" --column z3_sat_ms
uv run scripts/compare_timings.py "$d-1.median.timing.csv" "$d-6.median.timing.csv" --column total_ms
```
