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
existential quantification, plus equality reflexivity.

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

The [SAT proof-search report](snapshots/smt_backend.md) contains the 50
benchmark cases, their effective bounds, outcomes, and decoded proofs. Each
case has a 30-second solver timeout. Its timing row gives query construction
(`query_ms`), solving (`z3_sat_ms`), model decoding and replay (`decode_ms`),
and total search time (`total_ms`) in milliseconds. Context setup and report
rendering are outside the timers.

Refresh the Markdown and its adjacent ignored `smt_backend.timing.csv` together:

```sh
REFRESH_SMT_REPORT=1 cargo test --lib backend_proof_snapshots -- --test-threads=1
```

An ordinary run of that test checks the report while allowing elapsed times to vary. The [diameter-reduction comparison](../../docs/sat-diameter-reduction.md) gives per-case timings with the production shortcuts enabled and disabled.
