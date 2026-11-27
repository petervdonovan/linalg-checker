# Summary of the bounded encoding

**Group** · ***SMT variable*** · *Fixed input or identity*

- **Query**
  - *Input premises*, *type facts* (one per eligible subterm), one *target*
  - *Bounds* \(n\) proof slots, \(m\) expression slots per group, proof and expression arities \(a,b\)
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
    - **Conclusion formula groups** (one per proof slot, \(n\) total)
      - **Expression BFS** (one independent traversal per group)
        - ***Edge bits*** and ***discovery bits*** (up to \(bm^2\) each per group, \(nbm^2\) each overall)
      - **Expression slots** (\(0\le j<m\) per group, \(nm\) total)
        - One ***expression value*** per slot (distinct non-leaf when active)
        - One ***occurrence bit*** per relevant *nonce* \(\nu_k\) per expression slot
    - Per eigenvariable rule, check conclusion and each remaining dependency for nonce escape
- **Substitution computations** (one per binder opening)
  - One locally closed replacement per opening
    - Local-closure summary per symbolic replacement slot and binder depth
  - ***Transformed values*** \(u_{j,d}\) (one per relevant source slot and depth, at most \(mD\) for \(D\) depths)
  - Relevance guard per source slot and depth
  - One depth-zero result per opening
