# Summary of the bounded encoding

> Historical design note. The SAT-only backend and its current budgets are documented in the [proof-search README](../src/natural_deduction/README.md#standalone-smt-proof-search). The earlier QF_DT implementation is available in Git at `baf9d2f`.

**Group** · ***SMT variable*** · *Fixed input or identity*

- **Query**
  - *Input premises*, *type facts* (one per eligible subterm), one *target*
  - *Bounds* \(n\) proof slots, \(m_F,m_t,m_T\) non-leaf slots per formula, judgment term and judgment type group respectively, proof and expression arities \(a,b\)
  - One ***proof root*** \(r\), one ***dependency bit*** per assumption identity \(a\in\mathcal A\)
  - Both BFS levels use \(E_{i,\ell,j},D_{i,\ell,j}\) per parent, child position, and target slot
  - Per traversal, active prefix, coverage and BFS order. Value distinctness applies to DAG traversals.
- **Proof DAG** (one per query)
  - **Proof BFS** (one traversal)
    - ***Edge bits*** and ***discovery bits*** (up to \(an^2\) each)
  - **Proof slots** (\(n\), indexed by \(0\le i<n\))
    - One ***proof value*** \(s_i\) per slot (inference, declaration, unused)
    - One *nonce* \(\nu_i\) per slot (arbitrary variable or witness when needed)
    - ***Dependency bits*** \(D(s_i,a)\) (\(|\mathcal A|\) per slot)
    - Per declaration, one owning edge and zero or more premise-use edges
    - An ordinary premise selects the source's formula or its entire judgment \(t:T\). Both judgment roots come from that source. Proof BFS counts the source once across all uses.
    - **Expression groups** enabled by the proof constructor
      - Formula inference enables the formula group. A future type deduction enables the term and type groups.
      - A universal variable declaration supplies \(y:T\). An existential case declaration supplies both the opened body \(P(w)\) and \(w:T\) with separate assumption identities. A premise use contributes the bit for its selected output. Unused slots disable all three groups.
      - Independent BFS per enabled group, with root and child constructors constrained by position sort, including term-valued dimensions inside types
      - Up to \(n(m_F+m_t+m_T)\) expression slots and \(O(nb(m_F^2+m_t^2+m_T^2))\) edge and discovery bits across the query
      - Formula slots form a tree. A compound child uses the next undiscovered slot even when its value equals an earlier slot. Judgment term and type slots retain structural sharing.
      - The formula's nonce summary checks its root and the children of every active slot. Judgment occurrence summaries also cover both roots.
    - Per eigenvariable rule, check its conclusion and every root of each remaining assumption for nonce escape. Existential elimination also checks freshness against the entire major formula and requires both case-dependency bits false on the major proof. It retains the major dependencies and discharges both case identities from the case proof.
- **Formula size constraints**
  - An active slot at index \(k-1\) represents size at least \(k\). Formula groups count non-leaf occurrences, including list cells. Judgment groups count distinct non-leaf values. A leaf has size zero.
  - Guard each comparison by its proof rule and the availability of the groups it reads. A gap \(A \ge B+d\) gives \(B \ge k \Rightarrow A \ge k+d\) for every threshold, including zero. Thresholds above a group's capacity are false.
  - Conjunction introduction counts one operator, one list cell per premise, and the size of every premise occurrence. Implication elimination counts one operator and both operands in its major premise. With all sizes available, encode both lower and upper bounds on these totals.
  - Conjunction elimination and disjunction introduction count the operator and all present list cells toward the gap between the containing formula and the selected operand. The major premise of disjunction elimination also budgets for its operator and all list cells. Implication introduction retains the one-slot minimum gap.
  - With a leaf replacement, the quantified formula contains the entire opened body's occurrence count, plus one binder slot and at least the size of its binder-domain judgment group. This applies to universal introduction and existential elimination and is guarded by a leaf witness for the other two quantifier rules. The domain group is DAG-based, so this is a lower bound. The case proof's conclusion and the result of disjunction or existential elimination have equal size thresholds.
  - These redundant clauses use Boolean threshold implications. Rust computes threshold indices and combines conjunction premises pairwise, with an overflow threshold beyond the formula capacity.
- **Quantifier representation**
  - One typed binder per variable. Lower universal restrictions to implication and existential restrictions to conjunction inside the relevant binders.
  - Universal elimination and existential introduction take a judgment premise. Its term root supplies the replacement and its type root must be structurally equal to the opened binder domain.
- **Substitution computations** (one per binder opening)
  - One locally closed replacement per opening
    - Local-closure summary per symbolic replacement slot and binder depth
  - For a leaf replacement, align the body and result in body-local BFS order. Match constructor payloads and child positions, and substitute at leaves according to lexical depth.
  - For a compound replacement, reconstruct one transformed value per body occurrence. The result group enforces its own formula occurrence bound.
  - One depth-zero result per opening
