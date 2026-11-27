# Summary of the bounded encoding

**Group** · ***SMT variable*** · *Fixed input or identity*

- **Query**
  - *Input premises*, *type facts* (one per eligible subterm), one *target*
  - *Bounds* \(n\) proof slots, \(m_F,m_t,m_T\) non-leaf slots per formula, judgment term and judgment type group respectively, proof and expression arities \(a,b\)
  - One ***proof root*** \(r\), one ***dependency bit*** per assumption identity \(a\in\mathcal A\)
  - Both BFS levels use \(E_{i,\ell,j},D_{i,\ell,j}\) per parent, child position, and target slot
  - Per traversal, active prefix, distinctness, coverage, first-encounter order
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
      - One ***expression value*** and one ***occurrence bit*** per relevant nonce per active expression slot, with direct checks for leaves
    - Per eigenvariable rule, check its conclusion and every root of each remaining assumption for nonce escape. Existential elimination also checks freshness against the entire major formula and requires both case-dependency bits false on the major proof. It retains the major dependencies and discharges both case identities from the case proof.
- **Quantifier representation**
  - One typed binder per variable. Lower universal restrictions to implication and existential restrictions to conjunction inside the relevant binders.
  - Universal elimination and existential introduction take a judgment premise. Its term root supplies the replacement and its type root must be structurally equal to the opened binder domain.
- **Substitution computations** (one per binder opening)
  - One locally closed replacement per opening
    - Local-closure summary per symbolic replacement slot and binder depth
  - ***Transformed values*** \(u_{j,d}\) (one per relevant source slot and depth, at most \(mD\) for source capacity \(m\) and \(D\) depths)
  - Relevance guard per source slot and depth
  - One depth-zero result per opening
