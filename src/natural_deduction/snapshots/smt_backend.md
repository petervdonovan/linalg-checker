# SAT proof search results

| Case | Outcome |
|---|---|
| Contextual reuse | SAT |
| Binary introduction | SAT |
| Three-premise introduction | SAT |
| Nested introduction: insufficient slots | UNSAT |
| Nested introduction: sufficient slots | SAT |
| Flat conjunction: capacity two | UNSAT |
| Flat conjunction: capacity three | SAT |
| Repeated subproof | SAT |
| Shared descendant: insufficient distinct-node budget | UNSAT |
| Shared descendant: four distinct nodes | SAT |
| Missing contextual premise | UNSAT |
| Conjunction elimination | SAT |
| Third conjunct of an n-ary assumption | SAT |
| Nested conjunction elimination | SAT |
| Projection under implication introduction | SAT |
| Temporary assumption identity | SAT |
| One temporary assumption used twice | SAT |
| Vacuous inner discharge | SAT |
| Nested discharges | SAT |
| Independent closed branches | SAT |
| Temporary assumption cannot escape a sibling | UNSAT |
| Remaining ambient dependency | SAT |
| Root dependency bound zero | UNSAT |
| One ambient assumption used twice | SAT |
| First disjunct | SAT |
| Middle disjunct | SAT |
| Last disjunct | SAT |
| Nested disjunction introduction | SAT |
| Disjunction under implication introduction | SAT |
| Closed implication as a disjunct | SAT |
| Disjunction has no established operand | UNSAT |
| Disjunction does not eliminate | UNSAT |
| Binary disjunction case analysis | SAT |
| Ternary disjunction case analysis | SAT |
| Nested case analysis | SAT |
| Repeated disjuncts | SAT |
| Case conclusion already in context | SAT |
| Case analysis retains source dependencies | UNSAT |
| Implication elimination | SAT |
| Chained implication elimination | SAT |
| Implication elimination under introduction | SAT |
| Closed modus ponens | SAT |
| Implication elimination blocked by dependency bound | UNSAT |
| Universal elimination at a natural number | SAT |
| Existential introduction with a natural witness | SAT |
| Universal introduction after discharging a local assumption | SAT |
| Universal reflexivity | SAT |
| Existential elimination with a local case proof | SAT |
| Existential introduction blocked by the exact type requirement | UNSAT |
| Equality reflexivity with no premises | SAT |
| Substitution into both bounds of an interval | SAT |
| Substitution into a sum using a derived equality | SAT |
| Substitution of one addend in a repeated sum | SAT |
| Regroup a conjunction | SAT |
| Regroup a sum before substitution | SAT |
| Regrouping and substitution need two slots | UNSAT |
| Regroup and substitute twice in a sum bound | SAT |
| Equality of sums by reflexivity and two substitutions | SAT |
| Permute a conjunction | SAT |
| Permute a sum before substitution | SAT |
| Permutation and substitution need two slots | UNSAT |

# Contextual reuse

Context:

- $p$

Goal: $p$

Limits: 0 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 0 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $p$.

This statement is already established in the current context.

# Binary introduction

Context:

- $p$
- $q$

Goal: $p \land q$

Limits: 1 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (2): $p$, $q$.

Combined the established conjuncts.

Supporting facts:

- $p$
- $q$

Proof tree:

$$
\dfrac{p \qquad q}{p \land q}\;(\land I)
$$

# Three-premise introduction

Context:

- $p$
- $q$
- $r$

Goal: $p \land q \land r$

Limits: 1 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (3): $p$, $q$, $r$.

Combined the established conjuncts.

Supporting facts:

- $p$
- $q$
- $r$

Proof tree:

$$
\dfrac{p \qquad q \qquad r}{p \land q \land r}\;(\land I)
$$

# Nested introduction: insufficient slots

Context:

- $p$
- $q$
- $r$

Goal: $p \land \left(q \land r\right)$

Limits: 1 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

no proof within encoding and budget (1 rule slots, 3 premises, finop arity 3, root dependencies unbounded, expression slots 2 formula, 0 term, 0 type)

# Nested introduction: sufficient slots

Context:

- $p$
- $q$
- $r$

Goal: $p \land \left(q \land r\right)$

Limits: 2 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (3): $p$, $q$, $r$.

Combined the established conjuncts.

Supporting facts:

- $p$
- $q$
- $r$

Proof tree:

$$
\dfrac{p \qquad \dfrac{q \qquad r}{q \land r}\;(\land I)}{p \land \left(q \land r\right)}\;(\land I)
$$

# Flat conjunction: capacity two

Context:

- $p$
- $q$
- $r$

Goal: $p \land q \land r$

Limits: 4 rule slots, 2 premises per inference, finop arity 3, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

no proof within encoding and budget (4 rule slots, 2 premises, finop arity 3, root dependencies unbounded, expression slots 1 formula, 0 term, 0 type)

# Flat conjunction: capacity three

Context:

- $p$
- $q$
- $r$

Goal: $p \land q \land r$

Limits: 1 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (3): $p$, $q$, $r$.

Combined the established conjuncts.

Supporting facts:

- $p$
- $q$
- $r$

Proof tree:

$$
\dfrac{p \qquad q \qquad r}{p \land q \land r}\;(\land I)
$$

# Repeated subproof

Context:

- $p$
- $q$

Goal: $\left(p \land q\right) \land \left(p \land q\right)$

Limits: 2 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 3 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (2): $p$, $q$.

Combined the established conjuncts.

Supporting facts:

- $p$
- $q$

Proof tree:

$$
\dfrac{\dfrac{p \qquad q}{p \land q}\;(\land I) \qquad \dfrac{p \qquad q}{p \land q}\;(\land I)}{\left(p \land q\right) \land \left(p \land q\right)}\;(\land I)
$$

# Shared descendant: insufficient distinct-node budget

Context:

- $p$
- $q$
- $r$
- $s$

Goal: $\left(\left(p \land q\right) \land r\right) \land \left(\left(p \land q\right) \land s\right)$

Limits: 3 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 5 formula, 0 term, 0 type, 30000 ms solver timeout.

no proof within encoding and budget (3 rule slots, 3 premises, finop arity 3, root dependencies unbounded, expression slots 5 formula, 0 term, 0 type)

# Shared descendant: four distinct nodes

Context:

- $p$
- $q$
- $r$
- $s$

Goal: $\left(\left(p \land q\right) \land r\right) \land \left(\left(p \land q\right) \land s\right)$

Limits: 4 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 5 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (4): $p$, $q$, $r$, $s$.

Regrouped operands by associativity.

Supporting facts:

- $p$
- $q$
- $r$
- $s$

Proof tree:

$$
\dfrac{\dfrac{\dfrac{p \qquad q \qquad \dfrac{r \qquad p}{r \land p}\;(\land I)}{p \land q \land \left(r \land p\right)}\;(\land I) \qquad q \qquad s}{\left(p \land q \land \left(r \land p\right)\right) \land q \land s}\;(\land I)}{\left(\left(p \land q\right) \land r\right) \land \left(\left(p \land q\right) \land s\right)}\;(\mathrm{assoc})
$$

# Missing contextual premise

Context:

- $p$

Goal: $p \land q$

Limits: 2 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

no proof within encoding and budget (2 rule slots, 3 premises, finop arity 3, root dependencies unbounded, expression slots 1 formula, 0 term, 0 type)

# Conjunction elimination

Context:

- $p \land q$

Goal: $p$

Limits: 2 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $p \land q$.

Selected conjunct 2.

Supporting facts:

- $p \land q$

Proof tree:

$$
\dfrac{\dfrac{p \land q}{q \land p}\;(\mathrm{comm})}{p}\;(\land E_{2})
$$

# Third conjunct of an n-ary assumption

Context:

- $p \land q \land r$

Goal: $r$

Limits: 1 rule slots, 1 premises per inference, finop arity 3, 1 root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $p \land q \land r$.

Selected conjunct 3.

Supporting facts:

- $p \land q \land r$

Proof tree:

$$
\dfrac{p \land q \land r}{r}\;(\land E_{3})
$$

# Nested conjunction elimination

Context:

- $p \land \left(q \land r\right)$

Goal: $r$

Limits: 2 rule slots, 1 premises per inference, finop arity 3, 1 root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $p \land \left(q \land r\right)$.

Selected conjunct 2.

Supporting facts:

- $p \land \left(q \land r\right)$

Proof tree:

$$
\dfrac{\dfrac{p \land \left(q \land r\right)}{q \land r}\;(\land E_{2})}{r}\;(\land E_{2})
$$

# Projection under implication introduction

Context:

(empty)

Goal: $\left(p \land q\right) \implies q$

Limits: 2 rule slots, 1 premises per inference, finop arity 3, 0 root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (0): none.

Discharged 1 assumption(s).

Discharged assumptions:

- $a_{1}$: $p \land q$

Proof tree:

$$
\dfrac{\dfrac{\left[p \land q\right]^{a_{1}}}{q}\;(\land E_{2})}{\left(p \land q\right) \implies q}\;(\Rightarrow I\,[a_{1}])
$$

# Temporary assumption identity

Context:

(empty)

Goal: $p \implies p$

Limits: 1 rule slots, 3 premises per inference, finop arity 3, 0 root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (0): none.

Discharged 1 assumption(s).

Discharged assumptions:

- $a_{1}$: $p$

Proof tree:

$$
\dfrac{\left[p\right]^{a_{1}}}{p \implies p}\;(\Rightarrow I\,[a_{1}])
$$

# One temporary assumption used twice

Context:

(empty)

Goal: $p \implies \left(p \land p\right)$

Limits: 2 rule slots, 3 premises per inference, finop arity 3, 0 root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (0): none.

Discharged 2 assumption(s).

Discharged assumptions:

- $a_{1}$: $p$
- $a_{2}$: $p$

Proof tree:

$$
\dfrac{\dfrac{\left[p\right]^{a_{1}} \qquad \left[p\right]^{a_{2}}}{p \land p}\;(\land I)}{p \implies \left(p \land p\right)}\;(\Rightarrow I\,[a_{1},a_{2}])
$$

# Vacuous inner discharge

Context:

(empty)

Goal: $p \implies \left(q \implies p\right)$

Limits: 2 rule slots, 3 premises per inference, finop arity 3, 0 root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (0): none.

Discharged 1 assumption(s).

Discharged assumptions:

- $a_{1}$: $p$

Proof tree:

$$
\dfrac{\dfrac{\left[p\right]^{a_{1}}}{q \implies p}\;(\Rightarrow I)}{p \implies \left(q \implies p\right)}\;(\Rightarrow I\,[a_{1}])
$$

# Nested discharges

Context:

(empty)

Goal: $p \implies \left(q \implies \left(p \land q\right)\right)$

Limits: 3 rule slots, 3 premises per inference, finop arity 3, 0 root dependencies, expression slots 3 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (0): none.

Discharged 1 assumption(s) at the final inference.

Discharged assumptions:

- $a_{1}$: $p$
- $a_{2}$: $q$

Proof tree:

$$
\dfrac{\dfrac{\dfrac{\left[p\right]^{a_{1}} \qquad \left[q\right]^{a_{2}}}{p \land q}\;(\land I)}{q \implies \left(p \land q\right)}\;(\Rightarrow I\,[a_{2}])}{p \implies \left(q \implies \left(p \land q\right)\right)}\;(\Rightarrow I\,[a_{1}])
$$

# Independent closed branches

Context:

(empty)

Goal: $\left(p \implies p\right) \land \left(q \implies q\right)$

Limits: 3 rule slots, 3 premises per inference, finop arity 3, 0 root dependencies, expression slots 3 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (0): none.

Combined the established conjuncts.

Discharged assumptions:

- $a_{1}$: $p$
- $a_{2}$: $q$

Proof tree:

$$
\dfrac{\dfrac{\left[p\right]^{a_{1}}}{p \implies p}\;(\Rightarrow I\,[a_{1}]) \qquad \dfrac{\left[q\right]^{a_{2}}}{q \implies q}\;(\Rightarrow I\,[a_{2}])}{\left(p \implies p\right) \land \left(q \implies q\right)}\;(\land I)
$$

# Temporary assumption cannot escape a sibling

Context:

(empty)

Goal: $\left(p \implies p\right) \land p$

Limits: 3 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

no proof within encoding and budget (3 rule slots, 3 premises, finop arity 3, root dependencies unbounded, expression slots 2 formula, 0 term, 0 type)

# Remaining ambient dependency

Context:

- $q$

Goal: $p \implies \left(p \land q\right)$

Limits: 2 rule slots, 3 premises per inference, finop arity 3, 1 root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $q$.

Discharged 1 assumption(s).

Discharged assumptions:

- $a_{1}$: $p$

Supporting facts:

- $q$

Proof tree:

$$
\dfrac{\dfrac{\left[p\right]^{a_{1}} \qquad q}{p \land q}\;(\land I)}{p \implies \left(p \land q\right)}\;(\Rightarrow I\,[a_{1}])
$$

# Root dependency bound zero

Context:

- $q$

Goal: $p \implies \left(p \land q\right)$

Limits: 2 rule slots, 3 premises per inference, finop arity 3, 0 root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

no proof within encoding and budget (2 rule slots, 3 premises, finop arity 3, root dependencies 0, expression slots 2 formula, 0 term, 0 type)

# One ambient assumption used twice

Context:

- $p$

Goal: $p \land p$

Limits: 1 rule slots, 3 premises per inference, finop arity 3, 1 root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $p$.

Combined the established conjuncts.

Supporting facts:

- $p$

Proof tree:

$$
\dfrac{p \qquad p}{p \land p}\;(\land I)
$$

# First disjunct

Context:

- $p$

Goal: $p \lor q \lor r$

Limits: 1 rule slots, 1 premises per inference, finop arity 3, 1 root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $p$.

Established disjunct 1.

Supporting facts:

- $p$

Proof tree:

$$
\dfrac{p}{p \lor q \lor r}\;(\lor I_{1})
$$

# Middle disjunct

Context:

- $q$

Goal: $p \lor q \lor r$

Limits: 1 rule slots, 1 premises per inference, finop arity 3, 1 root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $q$.

Established disjunct 2.

Supporting facts:

- $q$

Proof tree:

$$
\dfrac{q}{p \lor q \lor r}\;(\lor I_{2})
$$

# Last disjunct

Context:

- $r$

Goal: $p \lor q \lor r$

Limits: 1 rule slots, 1 premises per inference, finop arity 3, 1 root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $r$.

Established disjunct 3.

Supporting facts:

- $r$

Proof tree:

$$
\dfrac{r}{p \lor q \lor r}\;(\lor I_{3})
$$

# Nested disjunction introduction

Context:

- $q$

Goal: $p \lor \left(q \lor r\right)$

Limits: 2 rule slots, 1 premises per inference, finop arity 3, 1 root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $q$.

Regrouped operands by associativity.

Supporting facts:

- $q$

Proof tree:

$$
\dfrac{\dfrac{q}{p \lor q \lor r}\;(\lor I_{2})}{p \lor \left(q \lor r\right)}\;(\mathrm{assoc})
$$

# Disjunction under implication introduction

Context:

(empty)

Goal: $p \implies \left(p \lor q\right)$

Limits: 2 rule slots, 1 premises per inference, finop arity 3, 0 root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (0): none.

Discharged 1 assumption(s).

Discharged assumptions:

- $a_{1}$: $p$

Proof tree:

$$
\dfrac{\dfrac{\left[p\right]^{a_{1}}}{p \lor q}\;(\lor I_{1})}{p \implies \left(p \lor q\right)}\;(\Rightarrow I\,[a_{1}])
$$

# Closed implication as a disjunct

Context:

(empty)

Goal: $\left(p \implies p\right) \lor q$

Limits: 2 rule slots, 1 premises per inference, finop arity 3, 0 root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (0): none.

Established disjunct 1.

Discharged assumptions:

- $a_{1}$: $p$

Proof tree:

$$
\dfrac{\dfrac{\left[p\right]^{a_{1}}}{p \implies p}\;(\Rightarrow I\,[a_{1}])}{\left(p \implies p\right) \lor q}\;(\lor I_{1})
$$

# Disjunction has no established operand

Context:

(empty)

Goal: $p \lor q$

Limits: 2 rule slots, 1 premises per inference, finop arity 3, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

no proof within encoding and budget (2 rule slots, 1 premises, finop arity 3, root dependencies unbounded, expression slots 1 formula, 0 term, 0 type)

# Disjunction does not eliminate

Context:

- $p \lor q$

Goal: $p$

Limits: 2 rule slots, 1 premises per inference, finop arity 3, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

no proof within encoding and budget (2 rule slots, 1 premises, finop arity 3, root dependencies unbounded, expression slots 1 formula, 0 term, 0 type)

# Binary disjunction case analysis

Context:

- $p \lor q$

Goal: $q \lor p$

Limits: 3 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $p \lor q$.



Supporting facts:

- $p \lor q$

Proof tree:

$$
\dfrac{\dfrac{}{q = q}\;(\mathrm{rfl}) \qquad \dfrac{p \lor q}{q \lor p}\;(\mathrm{comm})}{q \lor p}\;(\mathrm{subst})
$$

# Ternary disjunction case analysis

Context:

- $p \lor q \lor r$

Goal: $r \lor q \lor p$

Limits: 4 rule slots, 4 premises per inference, finop arity 3, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $p \lor q \lor r$.

- Case 1 ($p$): discharged 0 assumption(s) (vacuous discharge).
- Case 2 ($q$): discharged 0 assumption(s) (vacuous discharge).
- Case 3 ($r$): discharged 0 assumption(s) (vacuous discharge).

Supporting facts:

- $p \lor q \lor r$

Proof tree:

$$
\dfrac{p \lor q \lor r \qquad \dfrac{p \lor q \lor r}{r \lor q \lor p}\;(\mathrm{comm}) \qquad \dfrac{p \lor q \lor r}{r \lor q \lor p}\;(\mathrm{comm}) \qquad \dfrac{p \lor q \lor r}{r \lor q \lor p}\;(\mathrm{comm})}{r \lor q \lor p}\;(\lor E)
$$

# Nested case analysis

Context:

- $p \lor \left(q \lor p\right)$

Goal: $p \lor q$

Limits: 4 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $p \lor \left(q \lor p\right)$.

- Case 1 ($p$): discharged 0 assumption(s) (vacuous discharge).
- Case 2 ($q$): discharged 0 assumption(s) (vacuous discharge).

Discharged assumptions:

- $a_{1}$: $p$
- $a_{2}$: $p \lor q$

Supporting facts:

- $p \lor \left(q \lor p\right)$

Proof tree:

$$
\dfrac{\dfrac{\dfrac{p \lor \left(q \lor p\right)}{p \lor \left(p \lor q\right)}\;(\mathrm{comm}) \qquad \dfrac{\left[p\right]^{a_{1}}}{p \lor q}\;(\lor I_{1}) \qquad \left[p \lor q\right]^{a_{2}}}{p \lor q}\;(\lor E\,[a_{1},a_{2}]) \qquad \dfrac{\dfrac{p \lor \left(q \lor p\right)}{p \lor \left(p \lor q\right)}\;(\mathrm{comm}) \qquad \dfrac{\left[p\right]^{a_{1}}}{p \lor q}\;(\lor I_{1}) \qquad \left[p \lor q\right]^{a_{2}}}{p \lor q}\;(\lor E\,[a_{1},a_{2}]) \qquad \dfrac{\dfrac{p \lor \left(q \lor p\right)}{p \lor \left(p \lor q\right)}\;(\mathrm{comm}) \qquad \dfrac{\left[p\right]^{a_{1}}}{p \lor q}\;(\lor I_{1}) \qquad \left[p \lor q\right]^{a_{2}}}{p \lor q}\;(\lor E\,[a_{1},a_{2}])}{p \lor q}\;(\lor E)
$$

# Repeated disjuncts

Context:

- $p \lor p$

Goal: $p$

Limits: 1 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $p \lor p$.

- Case 1 ($p$): discharged 1 assumption(s).
- Case 2 ($p$): discharged 1 assumption(s).

Discharged assumptions:

- $a_{1}$: $p$

Supporting facts:

- $p \lor p$

Proof tree:

$$
\dfrac{p \lor p \qquad \left[p\right]^{a_{1}} \qquad \left[p\right]^{a_{1}}}{p}\;(\lor E\,[a_{1}])
$$

# Case conclusion already in context

Context:

- $p \lor q$
- $r$

Goal: $r$

Limits: 1 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (2): $p \lor q$, $r$.

- Case 1 ($p$): discharged 0 assumption(s) (vacuous discharge).
- Case 2 ($q$): discharged 0 assumption(s) (vacuous discharge).

Supporting facts:

- $p \lor q$
- $r$

Proof tree:

$$
\dfrac{p \lor q \qquad r \qquad r}{r}\;(\lor E)
$$

# Case analysis retains source dependencies

Context:

- $p \lor p$

Goal: $p$

Limits: 1 rule slots, 3 premises per inference, finop arity 3, 0 root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

no proof within encoding and budget (1 rule slots, 3 premises, finop arity 3, root dependencies 0, expression slots 1 formula, 0 term, 0 type)

# Implication elimination

Context:

- $p \implies q$
- $p$

Goal: $q$

Limits: 1 rule slots, 2 premises per inference, finop arity 3, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (2): $p \implies q$, $p$.

Applied the established implication to its established antecedent.

Supporting facts:

- $p \implies q$
- $p$

Proof tree:

$$
\dfrac{p \implies q \qquad p}{q}\;(\Rightarrow E)
$$

# Chained implication elimination

Context:

- $p \implies q$
- $q \implies r$
- $p$

Goal: $r$

Limits: 2 rule slots, 2 premises per inference, finop arity 3, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (3): $p \implies q$, $q \implies r$, $p$.

Applied the established implication to its established antecedent.

Supporting facts:

- $q \implies r$
- $p \implies q$
- $p$

Proof tree:

$$
\dfrac{q \implies r \qquad \dfrac{p \implies q \qquad p}{q}\;(\Rightarrow E)}{r}\;(\Rightarrow E)
$$

# Implication elimination under introduction

Context:

- $p \implies q$

Goal: $\left(p \land r\right) \implies q$

Limits: 3 rule slots, 2 premises per inference, finop arity 3, 1 root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $p \implies q$.

Discharged 1 assumption(s).

Discharged assumptions:

- $a_{1}$: $p \land r$

Supporting facts:

- $p \implies q$

Proof tree:

$$
\dfrac{\dfrac{p \implies q \qquad \dfrac{\left[p \land r\right]^{a_{1}}}{p}\;(\land E_{1})}{q}\;(\Rightarrow E)}{\left(p \land r\right) \implies q}\;(\Rightarrow I\,[a_{1}])
$$

# Closed modus ponens

Context:

(empty)

Goal: $\left(\left(p \implies q\right) \land p\right) \implies q$

Limits: 4 rule slots, 2 premises per inference, finop arity 3, 0 root dependencies, expression slots 3 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (0): none.

Discharged 1 assumption(s).

Discharged assumptions:

- $a_{1}$: $\left(p \implies q\right) \land p$

Proof tree:

$$
\dfrac{\dfrac{\dfrac{\left[\left(p \implies q\right) \land p\right]^{a_{1}}}{p \implies q}\;(\land E_{1}) \qquad \dfrac{\left[\left(p \implies q\right) \land p\right]^{a_{1}}}{p}\;(\land E_{2})}{q}\;(\Rightarrow E)}{\left(\left(p \implies q\right) \land p\right) \implies q}\;(\Rightarrow I\,[a_{1}])
$$

# Implication elimination blocked by dependency bound

Context:

- $p \implies q$
- $p$

Goal: $q$

Limits: 1 rule slots, 2 premises per inference, finop arity 3, 1 root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

no proof within encoding and budget (1 rule slots, 2 premises, finop arity 3, root dependencies 1, expression slots 1 formula, 0 term, 0 type)

# Universal elimination at a natural number

Context:

- $\forall x^{\prime} \in \mathbb{N}, x^{\prime} \le x^{\prime}$

Goal: $p \implies 2 \le 2$

Limits: 2 rule slots, 2 premises per inference, finop arity 3, unbounded root dependencies, expression slots 2 formula, 2 term, 1 type, 30000 ms solver timeout.

Found proof.

The non-SMT backend found no direct proof from this context.

Remaining assumptions (1): $\forall x^{\prime} \in \mathbb{N}, x^{\prime} \le x^{\prime}$.

Discharged 0 assumption(s).

Supporting facts:

- $\forall x^{\prime} \in \mathbb{N}, x^{\prime} \le x^{\prime}$

Proof tree:

$$
\dfrac{\dfrac{\forall x^{\prime} \in \mathbb{N}, x^{\prime} \le x^{\prime} \qquad 2 \in \mathbb{N}}{2 \le 2}\;(\forall E)}{p \implies 2 \le 2}\;(\Rightarrow I)
$$

# Existential introduction with a natural witness

Context:

- $p \implies 2 \le 3$
- $p$

Goal: $\exists x^{\prime} \in \mathbb{N}, x^{\prime} \le 3$

Limits: 2 rule slots, 2 premises per inference, finop arity 3, unbounded root dependencies, expression slots 2 formula, 2 term, 1 type, 30000 ms solver timeout.

Found proof.

The non-SMT backend found no direct proof from this context.

Remaining assumptions (2): $p \implies 2 \le 3$, $p$.

Witness:

- $x^{\prime} = 2$

Matched facts:

- $p \implies 2 \le 3$
- $p$

Proof tree:

$$
\dfrac{\dfrac{p \implies 2 \le 3 \qquad p}{2 \le 3}\;(\Rightarrow E) \qquad 2 \in \mathbb{N}}{\exists x^{\prime} \in \mathbb{N}, x^{\prime} \le 3}\;(\exists I)
$$

# Universal introduction after discharging a local assumption

Context:

(empty)

Goal: $\forall x^{\prime} \in \mathbb{N}, \left(x^{\prime} = 2 \implies x^{\prime} = 2\right)$

Limits: 3 rule slots, 2 premises per inference, finop arity 3, unbounded root dependencies, expression slots 4 formula, 2 term, 1 type, 30000 ms solver timeout.

Found proof.

The non-SMT backend found no direct proof from this context.

Remaining assumptions (0): none.

Generalized 1 parameter(s), discharging 0 assumption(s).

- $w_{\text{2}}$ generalized as $x^{\prime}$

Discharged assumptions:

- $a_{1}$: $w_{\text{2}} = 2$

Proof tree:

$$
\dfrac{\dfrac{\left[w_{\text{2}} = 2\right]^{a_{1}}}{w_{\text{2}} = 2 \implies w_{\text{2}} = 2}\;(\Rightarrow I\,[a_{1}])}{\forall x^{\prime} \in \mathbb{N}, \left(x^{\prime} = 2 \implies x^{\prime} = 2\right)}\;(\forall I)
$$

# Universal reflexivity

Context:

(empty)

Goal: $\forall x^{\prime} \in \mathbb{N}, x^{\prime} = x^{\prime}$

Limits: 3 rule slots, 2 premises per inference, finop arity 3, unbounded root dependencies, expression slots 2 formula, 2 term, 1 type, 30000 ms solver timeout.

Found proof.

The non-SMT backend found no direct proof from this context.

Remaining assumptions (0): none.

Generalized 1 parameter(s), discharging 0 assumption(s).

- $w_{\text{2}}$ generalized as $x^{\prime}$

Proof tree:

$$
\dfrac{\dfrac{}{w_{\text{2}} = w_{\text{2}}}\;(\mathrm{rfl})}{\forall x^{\prime} \in \mathbb{N}, x^{\prime} = x^{\prime}}\;(\forall I)
$$

# Existential elimination with a local case proof

Context:

- $\exists x^{\prime} \in \mathbb{N}, x^{\prime} = 2$
- $\forall x^{\prime} \in \mathbb{N}, \left(x^{\prime} = 2 \implies p\right)$

Goal: $p$

Limits: 4 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 3 formula, 2 term, 1 type, 30000 ms solver timeout.

Found proof.

The non-SMT backend found no direct proof from this context.

Remaining assumptions (2): $\exists x^{\prime} \in \mathbb{N}, x^{\prime} = 2$, $\forall x^{\prime} \in \mathbb{N}, \left(x^{\prime} = 2 \implies p\right)$.

Closed the case for $w_{\text{1}} \in \mathbb{N}$.

Discharged assumptions:

- $a_{1}$: $w_{\text{1}} = 2$
- $a_{2}$: $w_{\text{1}} \in \mathbb{N}$

Supporting facts:

- $\exists x^{\prime} \in \mathbb{N}, x^{\prime} = 2$
- $\forall x^{\prime} \in \mathbb{N}, \left(x^{\prime} = 2 \implies p\right)$

Proof tree:

$$
\dfrac{\exists x^{\prime} \in \mathbb{N}, x^{\prime} = 2 \qquad \dfrac{\dfrac{\forall x^{\prime} \in \mathbb{N}, \left(x^{\prime} = 2 \implies p\right) \qquad \left[w_{\text{1}} \in \mathbb{N}\right]^{a_{2}}}{w_{\text{1}} = 2 \implies p}\;(\forall E) \qquad \left[w_{\text{1}} = 2\right]^{a_{1}}}{p}\;(\Rightarrow E)}{p}\;(\exists E\,[a_{1},a_{2}])
$$

# Existential introduction blocked by the exact type requirement

Context:

- $2 = 2$

Goal: $\exists x^{\prime} \in \mathbb{R}, x^{\prime} = 2$

Limits: 1 rule slots, 2 premises per inference, finop arity 3, unbounded root dependencies, expression slots 2 formula, 2 term, 1 type, 30000 ms solver timeout.

no proof within encoding and budget (1 rule slots, 2 premises, finop arity 3, root dependencies unbounded, expression slots 2 formula, 2 term, 1 type)

# Equality reflexivity with no premises

Context:

(empty)

Goal: $2 = 2$

Limits: 1 rule slots, 0 premises per inference, finop arity 3, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (0): none.



Proof tree:

$$
\dfrac{}{2 = 2}\;(\mathrm{rfl})
$$

# Substitution into both bounds of an interval

Context:

- $x = y$
- $1 \le x \land x \le 3$

Goal: $1 \le y \land y \le 3$

Limits: 1 rule slots, 2 premises per inference, finop arity 3, unbounded root dependencies, expression slots 3 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (2): $x = y$, $1 \le x \land x \le 3$.



Supporting facts:

- $x = y$
- $1 \le x \land x \le 3$

Proof tree:

$$
\dfrac{x = y \qquad 1 \le x \land x \le 3}{1 \le y \land y \le 3}\;(\mathrm{subst})
$$

# Substitution into a sum using a derived equality

Context:

- $p \implies x = y$
- $p$
- $x + 1 \le 3$

Goal: $y + 1 \le 3$

Limits: 2 rule slots, 2 premises per inference, finop arity 3, unbounded root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (3): $p \implies x = y$, $p$, $x + 1 \le 3$.



Supporting facts:

- $p \implies x = y$
- $p$
- $x + 1 \le 3$

Proof tree:

$$
\dfrac{\dfrac{p \implies x = y \qquad p}{x = y}\;(\Rightarrow E) \qquad x + 1 \le 3}{y + 1 \le 3}\;(\mathrm{subst})
$$

# Substitution of one addend in a repeated sum

Context:

- $x = y$
- $x + x = 2$

Goal: $x + y = 2$

Limits: 1 rule slots, 2 premises per inference, finop arity 3, unbounded root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (2): $x = y$, $x + x = 2$.



Supporting facts:

- $x = y$
- $x + x = 2$

Proof tree:

$$
\dfrac{x = y \qquad x + x = 2}{x + y = 2}\;(\mathrm{subst})
$$

# Regroup a conjunction

Context:

- $p \land \left(q \land r\right)$

Goal: $p \land q \land r$

Limits: 1 rule slots, 1 premises per inference, finop arity 3, unbounded root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $p \land \left(q \land r\right)$.

Regrouped operands by associativity.

Supporting facts:

- $p \land \left(q \land r\right)$

Proof tree:

$$
\dfrac{p \land \left(q \land r\right)}{p \land q \land r}\;(\mathrm{assoc})
$$

# Regroup a sum before substitution

Context:

- $b + c = t$
- $a + b + c + d \le u$

Goal: $a + t + d \le u$

Limits: 2 rule slots, 2 premises per inference, finop arity 4, unbounded root dependencies, expression slots 3 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (2): $b + c = t$, $a + b + c + d \le u$.



Supporting facts:

- $b + c = t$
- $a + b + c + d \le u$

Proof tree:

$$
\dfrac{b + c = t \qquad \dfrac{a + b + c + d \le u}{a + \left(b + c\right) + d \le u}\;(\mathrm{assoc})}{a + t + d \le u}\;(\mathrm{subst})
$$

# Regrouping and substitution need two slots

Context:

- $b + c = t$
- $a + b + c + d \le u$

Goal: $a + t + d \le u$

Limits: 1 rule slots, 2 premises per inference, finop arity 4, unbounded root dependencies, expression slots 3 formula, 0 term, 0 type, 30000 ms solver timeout.

no proof within encoding and budget (1 rule slots, 2 premises, finop arity 4, root dependencies unbounded, expression slots 3 formula, 0 term, 0 type)

# Regroup and substitute twice in a sum bound

Context:

- $a + b = t$
- $c = d$
- $a + b + c \le u$

Goal: $t + d \le u$

Limits: 3 rule slots, 2 premises per inference, finop arity 3, unbounded root dependencies, expression slots 3 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (3): $a + b = t$, $c = d$, $a + b + c \le u$.



Supporting facts:

- $a + b = t$
- $c = d$
- $a + b + c \le u$

Proof tree:

$$
\dfrac{a + b = t \qquad \dfrac{c = d \qquad \dfrac{a + b + c \le u}{\left(a + b\right) + c \le u}\;(\mathrm{assoc})}{\left(a + b\right) + d \le u}\;(\mathrm{subst})}{t + d \le u}\;(\mathrm{subst})
$$

# Equality of sums by reflexivity and two substitutions

Context:

- $a = b$
- $c = d$

Goal: $a + c = b + d$

Limits: 3 rule slots, 2 premises per inference, finop arity 2, unbounded root dependencies, expression slots 3 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (2): $a = b$, $c = d$.



Supporting facts:

- $a = b$
- $c = d$

Proof tree:

$$
\dfrac{\dfrac{a = b}{b = a}\;(\mathrm{symm}) \qquad \dfrac{\dfrac{c = d}{d = c}\;(\mathrm{symm}) \qquad \dfrac{}{b + d = b + d}\;(\mathrm{rfl})}{b + c = b + d}\;(\mathrm{subst})}{a + c = b + d}\;(\mathrm{subst})
$$

# Permute a conjunction

Context:

- $p \land q$

Goal: $q \land p$

Limits: 1 rule slots, 1 premises per inference, finop arity 2, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $p \land q$.

Permuted operands by commutativity.

Supporting facts:

- $p \land q$

Proof tree:

$$
\dfrac{p \land q}{q \land p}\;(\mathrm{comm})
$$

# Permute a sum before substitution

Context:

- $b + a = t$
- $a + b \le u$

Goal: $t \le u$

Limits: 2 rule slots, 2 premises per inference, finop arity 2, unbounded root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (2): $b + a = t$, $a + b \le u$.



Supporting facts:

- $b + a = t$
- $a + b \le u$

Proof tree:

$$
\dfrac{b + a = t \qquad \dfrac{a + b \le u}{b + a \le u}\;(\mathrm{comm})}{t \le u}\;(\mathrm{subst})
$$

# Permutation and substitution need two slots

Context:

- $b + a = t$
- $a + b \le u$

Goal: $t \le u$

Limits: 1 rule slots, 2 premises per inference, finop arity 2, unbounded root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

no proof within encoding and budget (1 rule slots, 2 premises, finop arity 2, root dependencies unbounded, expression slots 2 formula, 0 term, 0 type)
