# Migrating bounded proof search from QF_DT to SAT

> Historical design note. The SAT-only backend and its current budgets are documented in the [proof-search README](../src/natural_deduction/README.md#standalone-smt-proof-search). The earlier QF_DT implementation is available in Git at `baf9d2f`.

The proposed Boolean backend covers search with explicit formula, judgment-term and judgment-type capacities. Proof slots have topological numbering and optional sharing. Formulas use BFS occurrence trees, and judgment expressions use BFS DAGs. The acceptance criterion is agreement with the corresponding QF_DT query on proof existence at the **same bounds**, plus independent replay of every returned SAT witness. Total search time measures the effect of removing the datatype solver.

The working tree already has `ProofLayout::Topological { distinct: false }`, indexed root and premise picks, and a paired proof-layout timing test. That path is the reference for comparison. Its selection constraints still connect picks to recursive proof values through datatype equality. Its expression slots, SMT rule applications and decoder still use datatypes. The migration starts at those connections. `SearchLimits::expressions = None` has no expression-slot budgets. Covering that mode would require a separate finite-model argument or an explicit change to its search contract. [Proof-slot design](topological-proof-slots.md) · [Current routing](../src/natural_deduction/smt_backend/routing.rs) · [Query entry point](../src/natural_deduction/smt_backend.rs)

## 1. Boolean solver boundary

The proposed implementation uses the existing Z3 dependency, its SAT tactic, Boolean constants and propositional connectives. Rust supplies the finite domains and bounds. Each constructor choice, edge and summary is a Boolean literal or a shared Boolean circuit. For a position with presence bit `P` and source picks `S`, the constraints are `P ↔ OR(S)` and `at_most(S, 1)`. If the set is empty, `P` is false. The existing Boolean cardinality encoding also covers dependency limits. Several clauses may refer to the same named gate.

The model reader needs the variables for slot tags, roots, ordered fields, payloads, picks and dependencies. The Boolean-only acceptance test checks the sort and operation at every subexpression of every assertion. This catches a datatype equality or tester nested under a Boolean connective. The search interface retains its SAT, UNSAT, timeout, unknown and invalid-model outcomes.

## 2. Expression schema and ground inputs

The scoped codec, Boolean builder and model reader need a common host description of each constructor: its result sort, nonrecursive payload fields, and ordered recursive fields with their sorts and binder-depth increments. This preserves existing binder lowering, input type checking, contextual judgment seeding and provenance. The codec distinguishes expression, type, ordinary list and each bounded finite-operator list sort. Recursive children include dimensions inside types, list cells, and the element of a dependent sequence type. [Datatype schema](../src/smt_dt/schema.rs) · [Scoped codec](../src/smt_dt/scoped.rs) · Traversal and validity checks (`src/smt_dt/bounded.rs` at `baf9d2f`)

The target and ground contextual values have immutable host records. Formula size counts compound occurrences. Judgment size counts distinct compound values per root. An oversized target rules out the bounded query. An oversized contextual source loses the uses for which it is ineligible. Different proof sources can have equal formulas.

| Payload | Constraint or representation |
|---|---|
| Operator, Boolean literal, variable ID, implicit dimension ID | The constructor determines the legal alternatives. Identifier domains come from the scoped encoder's context. A dimension ID names a symbolic dimension. |
| Bound variable index | The finite index is strictly smaller than the lexical depth at every use in a closed group. |
| Nonce | The nonce names a proof slot with the appropriate introducing tag. Section 5 gives the slot for each introducing rule. |
| Matrix literal shape | The cell-list length constrains the row and column counts to the existing factor-pair cases, including the zero-length case. Sequence literals retain their minimum-length constraint. |
| Natural literal | A leaf costs zero slots regardless of magnitude. The host's decodable literals have an exact 64-bit representation. A smaller encoding is possible when every observation is a copy, equality or disequality: the domain contains every distinguished query literal and up to one fresh code per symbolic literal position. Each used fresh code denotes a distinct representable value. |

The SMT `Natural` datatype can denote values beyond the host decoder's range. For satisfiability parity with the equality-only literal field, a model using unnamed large values can be renamed while fixing all observed constants, provided enough distinct host values remain for the finitely many observed classes. A capacity-based cutoff such as “literals up to the formula budget” already fails for a concrete large literal at capacity zero. [Natural representation and decoder](../src/smt_dt/schema.rs)

## 3. Expression slots and edges

An enabled group has one root choice, either an inline well-sorted leaf or its first compound slot. Each active slot selects exactly one compatible compound constructor. Each recursive field present under that tag picks exactly one compatible inline leaf or active slot in the same group. Absent fields have no picks. A disabled group has no available root or active rows. A payload comparison applies only under its owning tag. For a bounded operator list, the head and tail must have the schema's specified sorts, and the tail capacity decreases. A nonempty list cell counts toward the group budget.

**Formula occurrences.** Slot 0 represents the compound root. Child positions have lexicographic order by parent slot index and field index. For each compound child position, its destination index equals one plus the number of compound child positions strictly earlier in that order. The existing discovery-prefix bits encode this relation. Leaf fields have no destination. Each active nonroot slot must be the destination of an edge from a lower-indexed parent. These constraints fix BFS numbering and exclude cycles. Equal compound operands at different positions therefore occupy distinct slots. If the formula has more compound occurrences than the group has slots, no assignment satisfies the constraints. Formula-tree implementation (`src/smt_dt/bounded/tree.rs` at `baf9d2f`)

**Judgment terms and types.** Symbolic DAG slots have BFS first-discovery order. Several fields may refer to a single slot. An edge may point to a lower-indexed slot when the child also occurs on another path. For capacity `m > 1`, each active slot has a binary rank in `0..m-1`. If any field of slot `i` refers to slot `k`, then `rank[k] < rank[i]`. All fields of that parent can share the comparator for that child. At capacity one the only possible slot-to-slot edge is forbidden. At capacity zero only a leaf root is possible. Concrete contextual DAGs admit host-side deduplication and checking. Local declaration term roots are nonce leaves in the current rules.

Within one judgment DAG, every pair of active slots must differ in at least one of sort, constructor, payload or ordered child choice. An internal child choice is its destination index, and an inline child choice is its full leaf value. To see why this suffices, consider two slots denoting the same term of minimum height among all duplicates. Their corresponding compound children have smaller height, so each such pair already refers to a single slot. The two parent rows would agree in every field, violating the constraint. This preserves the distinct-value judgment size metric. Proof slots and formula occurrence slots permit duplicate values.

## 4. Structural equality between expression groups

### The general slot-pair grid

For expression groups $G$ and $H$, let $Q_{ij}$ mean **slot $i$ of $G$ and slot $j$ of $H$ are both active and denote equal terms**. The general encoding has one such bit per relevant pair of compound slots, conceptually a grid with the capacity of $G$ rows and the capacity of $H$ columns. Several entries in a row or column can be true. For example, two occurrences of the same term in a formula tree can both equal a single shared value in a judgment DAG.

The defining constraint for each cell is an equivalence:

$$
Q_{ij} \iff
  \mathrm{active}_G(i) \land \mathrm{active}_H(j)
  \land \mathrm{sameHeader}(i,j)
  \land \bigwedge_p \mathrm{sameField}(i,j,p).
$$

The header consists of the sort, constructor and payloads meaningful for that constructor. Under a matching header, the two slots have the same ordered recursive fields. The conjunction ranges over those fields. For a given field $p$, its selected alternatives determine the meaning of $\mathrm{sameField}$:

| Field of $G_i$ | Field of $H_j$ | Required value of $\mathrm{sameField}(i,j,p)$ |
|---|---|---|
| Inline leaf | Inline leaf | True iff the leaf sorts, constructors and payloads agree |
| Inline leaf | Compound reference (or conversely) | False |
| Edge to slot $k$ | Edge to slot $l$ | $Q_{kl}$ |

For the last row, the clause schema is $(E^G_{i,p,k} \land E^H_{j,p,l}) \Rightarrow (\mathrm{sameField}(i,j,p) \leftrightarrow Q_{kl})$. Exactly one alternative is present on each side. A leaf root uses the same leaf cases directly because it has no compound slot.

**Which indices are later?** For two formula trees, $k>i$ and $l>j$ on every selected pair of compound edges. For example, if the left fields of slots 1 and 4 point to slots 3 and 6, the left-field conjunct of $Q_{1,4}$ equals $Q_{3,6}$. For a judgment DAG a shared child can have a smaller BFS index. Its acyclicity rank is strictly smaller than its parent's, so the same equation still characterizes structural equality by induction on term height. All the equivalences hold simultaneously. Their meaning is independent of the order in which a solver considers them.

A grid for the relevant group pair suffices for arbitrary subtree equality, including a formula subtree against an entire formula. Only cells reachable through possible comparisons need variables. Known concrete tags, edges and payloads can simplify their equations. A bit used for disequality needs both directions of its equivalence. For example, implication introduction retains a live formula dependency exactly when its formula differs from the discharged antecedent. Any rule guard on the definition must also hold at every use.

### Two special cases for canonically numbered formula trees

The proposal also describes smaller comparisons that exploit BFS occurrence numbering. They express the same structural equality as the grid. Their use for ordinary equality is an implementation choice. The subtree alignment is also useful for the shape-preserving binder opening in section 6.

- **Whole tree against whole tree.** Two compound roots are equal iff the trees have the same number of active rows and, at every active index, the two headers agree and corresponding fields have equal inline leaves or are both compound. Section 3's destination-index equation then fixes the same compound destination on both sides. Rows beyond a group's capacity count as inactive.
- **Subtree against a whole tree.** Suppose the selected subtree root is compound. Let $R_i$ mean it is slot $i$ and $M_i$ mean slot $i$ belongs to that subtree. The membership constraint is $M_i \leftrightarrow R_i \lor \bigvee_{h<i,p}(M_h \land E^G_{h,p,i})$. Each $M_i$ is thus true exactly for the root and its descendants. For a member $i$, its zero-based BFS index within the subtree is $t_i=\sum_{h<i}[M_h]$. The sum is a finite Boolean prefix count. The subtree and output tree are equal iff the output has exactly as many active rows as there are members, and each member row $i$ agrees with output row $t_i$ on the same fields as in the whole-tree case. This correspondence excludes unrelated siblings interleaved in the enclosing BFS order. An inline subtree root uses leaf equality directly.

The two kinds of bits answer different questions. $M_i$ identifies an **occurrence in one chosen subtree**. $Q_{ij}$ identifies **equality of values across two slots**, including occurrences elsewhere with the same value.

## 5. Proof slots, rule obligations and dependencies

The topological source domains and their exactly-one, availability, incoming-edge and root constraints also apply to the Boolean proof slots. Each slot has one tag drawn from unused, declaration kinds and enabled inference rules. Its tag determines the available output groups and the ordered premise uses. For a variable-arity rule the present positions form a prefix of a permitted length. Reflexivity has zero premises and costs one slot. The root denotes an eligible formula leaf at zero proof cost or the inference in slot 0. A premise's source pick fixes its output records, assumption IDs and dependency bits. A judgment's term and type come from the same source. These picks suffice for optional proof sharing without all-pairs proof distinctness or recursive proof-value equality. Proof constructors and rules (`src/smt_dt/proof.rs` at `baf9d2f`) · [Routing](../src/natural_deduction/smt_backend/routing.rs)

| Selected rule | Obligations over the routed values |
|---|---|
| Implication introduction and elimination | Introduction requires result `A → B` and premise conclusion `B`. Elimination requires the first premise to be `A → B`, the second to equal `A`, and the result to equal `B`. |
| Conjunction introduction and elimination | Introduction equates the entire ordered operand list with the premise outputs, including length and repeats. Elimination selects an immediate operand of the major conjunction equal to the result. |
| Disjunction introduction and elimination | Introduction selects an immediate result disjunct equal to the premise. Elimination requires exactly one case per major disjunct, in order. Every case concludes the result. |
| Equality reflexivity | The conclusion has the equality comparison constructor and structurally equal operands. The dependency row is empty. |
| Universal elimination and existential introduction | The selected judgment type equals the binder domain, and its term is the replacement. For universal elimination the opened major equals the result. For existential introduction the opened result equals the formula premise. |
| Universal introduction and existential elimination | The opening relation uses the rule's nonce and ties its result to the body premise (universal introduction) or the owned case declaration's formula (existential elimination). The ownership, freshness and discharge constraints apply. Existential elimination also equates the case conclusion with the inference result. Universal introduction uses the owned variable declaration's slot as nonce. Existential elimination uses the owning inference's slot as nonce and supplies both the opened formula and witness judgment. |

Each output dependency bit is equivalent to its rule-specific condition for that assumption identity. For ordinary combining rules this is the disjunction of the corresponding selected premise bits. Implication introduction excludes dependencies on formulas equal to the antecedent. Disjunction elimination retains the major's dependencies and excludes matching formula dependencies separately in each case. Judgment identities survive propositional formula discharge. An owning edge contributes no ordinary dependency. Universal introduction discharges the owned judgment identity. Existential elimination requires both case bits false on the major, retains its dependencies, and discharges both identities from the case branch. Only ambient bits may be true at the root, subject to its optional cardinality limit. [Dependency construction and replay](../src/natural_deduction/smt_backend.rs) · [Owner rules](../src/natural_deduction/smt_backend/quantifier.rs)

A temporary assumption has one symbolic formula per **identity**, common to all uses. A used temporary identity can have a bounded formula tree because its dependency must be discharged before the root. Its formula therefore equals the antecedent or case operand of a bounded formula in the proof. Unused identities can have inert storage. A ground ambient assumption still has a host value for discharge and freshness tests even if its source exceeds a group budget. Output availability and the truth of a property of an available output are separate bits.

## 6. Binder opening, scope and freshness

An enabled opening relates three values: the source body, a locally closed replacement and the expected result. Body-relative lexical depth is zero at the body root. For each source edge the child's depth equals the parent's depth plus the field's schema increment. For an inline child the same equation gives the depth at the field. At depth `d` the image of `Bound(k)` is `Bound(k)` for `k < d`, the replacement for `k = d`, and `Bound(k-1)` for `k > d`. Internal binders in a locally closed replacement retain their indices. Scope validity for a shared judgment value must hold at every incoming depth. The existing minimum-depth witness or constraints for each reachable depth express this condition. Scope checks (`src/smt_dt/bounded.rs` at `baf9d2f`) · Existing opening implementation (`src/smt_dt/bounded/tree.rs` at `baf9d2f`)

**Leaf replacement.** The opened body and result have the same compound shape. The membership and prefix-count equations in section 4 align each compound body occurrence to a result row. Corresponding headers and compound positions agree. Each corresponding output leaf equals the image of the source leaf at that position's body-relative depth. If the body itself is a leaf, this equation applies directly at the result root.

**Compound replacement.** For a fixed opening, a second grid bit `O[i,j]` means that the value of result occurrence `j` is the opened image of source body occurrence `i`. Its defining equivalence for two compound occurrences requires matching headers and the opening relation at each pair of corresponding fields. The equation for each selected pair of fields has three cases:

- Two compound references to `k` and `l` contribute `O[k,l]`. An ordinary compound source paired with a result leaf gives false.
- A source leaf `Bound(d)` at depth `d` contributes ordinary structural equality between the **whole replacement** and the selected result value. This is the equality relation in section 4, including when the replacement is a judgment DAG and the result value is a formula subtree.
- Any other source leaf requires a result leaf equal to its adjusted value under the depth equation above.

The opening relation must hold at the body and result roots, including the direct leaf case. Each source occurrence has one body-relative depth, and the bits are specific to this opening and its replacement. Every occurrence of an inserted compound term belongs to the bounded result tree, so two insertions count twice even when they match the same replacement.

A nonce occurrence bit is true iff the nonce occurs in the enabled value, including its root, inline leaves, list descendants and types. For a retained judgment the freshness condition covers both roots. The rule's nonce must be absent from the conclusion and every remaining dependency, and existential elimination also requires absence from the entire major formula. The existing size-threshold implications depend on the rule tag and availability of the selected groups. They count repeated operands separately in formula trees and use the binder-domain DAG size as a lower bound. [Quantifier constraints](../src/natural_deduction/smt_backend/quantifier.rs) · Size clauses (`src/natural_deduction/smt_backend/formula_size.rs` at `baf9d2f`)

## 7. Model decoding and validation

Decoding and replay are host procedures performed on a satisfying assignment. The decoder reconstructs formula trees and judgment DAGs from the selected tags, payloads and edges under the original capacities. Replay follows source picks from the root and checks the target, source provenance, dependencies, rule equations, declaration ownership, scope and freshness independently of SAT summary bits. The SAT and QF_DT decoders can share semantic replay and return the existing derivation and error types. The public entry point retains its reference path while experimental rules are incomplete.

| Milestone | Differential check against topological QF_DT with optional sharing |
|---|---|
| Implication slice | Restrict **both** backends to the same rule set. Include a leaf-root proof, modus ponens with a compound antecedent, discharge with equal and unequal assumptions, and an insufficient proof budget. |
| Full propositional rules | Include repeated operands, operand order, lists at the arity limit, identical formulas from distinct assumption IDs, reflexivity, duplicate inference records and shared subproofs. |
| Quantified rules | Exercise dependent domains, bound indices under nested binders, one compound replacement inserted twice at the exact occurrence budget, a shared judgment child at different depths, a leaf-body opening, and both case outputs. Reject mismatched domain evidence, escaping nonces and wrong declaration identities. |
| Full bounded backend | Run existing bounded-search fixtures and small generated queries at zero, exact and one-below capacities. Compare SAT/UNSAT and replay proofs from both solvers. Pin malformed records to test rejection of cycles, unreachable nodes, invalid payloads, and false equality or dependency summaries. Check the Boolean-only assertion invariant. |

Extend the paired harness used by `cargo test --lib compare_proof_layout_times -- --ignored --nocapture`. Fix formula layout, proof order, optional sharing, rule set, size clauses, bounds, timeout and inputs across treatments. Record construction, solving and replay separately, plus SAT/UNSAT/timeout outcomes. Include counts of proof picks, expression edges, equality pairs and opening comparisons so a regression can be attributed to a particular part of the encoding. Report propositional and quantified cases separately. Promote the bounded SAT path only after semantic parity and representative timing results are available. [Search tests and timing harness](../src/natural_deduction/smt_backend/tests.rs)
