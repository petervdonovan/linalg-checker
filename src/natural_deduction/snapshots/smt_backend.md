# SAT proof search timings

All times are milliseconds. A dash means the phase did not run.

| Case | Outcome | Build | Solve | Replay | Total |
|---|---|---:|---:|---:|---:|
| Contextual reuse | SAT | 2.355 | 9.127 | 2.279 | 14.514 |
| Binary introduction | SAT | 14.960 | 22.070 | 2.483 | 40.391 |
| Three-premise introduction | SAT | 12.534 | 17.025 | 2.551 | 33.094 |
| Nested introduction: insufficient slots | UNSAT | 23.106 | 37.220 | — | 62.325 |
| Nested introduction: sufficient slots | SAT | 71.515 | 109.821 | 8.371 | 193.691 |
| Flat conjunction: capacity two | UNSAT | 47.554 | 154.623 | — | 207.129 |
| Flat conjunction: capacity three | SAT | 14.918 | 23.178 | 2.668 | 42.089 |
| Repeated subproof | SAT | 91.819 | 273.480 | 17.245 | 391.962 |
| Shared descendant: insufficient distinct-node budget | UNSAT | 340.152 | 4480.054 | — | 4841.403 |
| Shared descendant: four distinct nodes | SAT | 491.393 | 10624.727 | 65.879 | 11218.254 |
| Missing contextual premise | UNSAT | 27.503 | 89.865 | — | 120.254 |
| Conjunction elimination | SAT | 26.985 | 50.300 | 4.779 | 84.710 |
| Third conjunct of an n-ary assumption | SAT | 7.991 | 18.469 | 2.053 | 29.354 |
| Nested conjunction elimination | SAT | 28.620 | 44.945 | 6.468 | 82.772 |
| Projection under implication introduction | SAT | 27.103 | 46.756 | 6.714 | 82.852 |
| Temporary assumption identity | SAT | 10.684 | 24.801 | 2.855 | 40.378 |
| One temporary assumption used twice | SAT | 50.791 | 97.059 | 11.831 | 163.912 |
| Vacuous inner discharge | SAT | 44.652 | 92.238 | 8.911 | 149.696 |
| Nested discharges | SAT | 142.943 | 1684.693 | 23.768 | 1861.722 |
| Independent closed branches | SAT | 124.179 | 373.049 | 23.541 | 531.624 |
| Temporary assumption cannot escape a sibling | UNSAT | 79.600 | 257.197 | — | 344.601 |
| Remaining ambient dependency | SAT | 47.831 | 112.202 | 9.315 | 173.403 |
| Root dependency bound zero | UNSAT | 47.542 | 104.155 | — | 156.140 |
| One ambient assumption used twice | SAT | 11.431 | 23.167 | 2.722 | 38.376 |
| First disjunct | SAT | 7.583 | 13.693 | 2.029 | 24.037 |
| Middle disjunct | SAT | 7.604 | 12.700 | 2.058 | 23.078 |
| Last disjunct | SAT | 7.695 | 12.292 | 2.166 | 22.892 |
| Nested disjunction introduction | SAT | 27.419 | 39.282 | 6.063 | 75.104 |
| Disjunction under implication introduction | SAT | 28.322 | 39.585 | 6.248 | 76.410 |
| Closed implication as a disjunct | SAT | 29.338 | 40.864 | 6.300 | 78.821 |
| Disjunction has no established operand | UNSAT | 14.335 | 20.877 | — | 36.624 |
| Disjunction does not eliminate | UNSAT | 14.735 | 21.081 | — | 37.198 |
| Binary disjunction case analysis | SAT | 48.951 | 127.661 | 7.907 | 188.284 |
| Ternary disjunction case analysis | SAT | 120.790 | 1429.909 | 13.539 | 1571.942 |
| Nested case analysis | SAT | 125.091 | 10446.120 | 22.973 | 10604.549 |
| Repeated disjuncts | SAT | 11.788 | 30.931 | 3.098 | 47.143 |
| Case conclusion already in context | SAT | 12.472 | 19.882 | 2.615 | 36.228 |
| Case analysis retains source dependencies | UNSAT | 11.727 | 18.310 | — | 31.272 |
| Implication elimination | SAT | 9.653 | 16.028 | 2.304 | 28.961 |
| Chained implication elimination | SAT | 19.731 | 32.382 | 4.070 | 57.878 |
| Implication elimination under introduction | SAT | 60.518 | 142.067 | 11.511 | 218.589 |
| Closed modus ponens | SAT | 144.794 | 498.920 | 26.044 | 679.859 |
| Implication elimination blocked by dependency bound | UNSAT | 9.721 | 25.351 | — | 36.083 |
| Universal elimination at a natural number | SAT | 46.522 | 82.418 | 9.848 | 142.582 |
| Existential introduction with a natural witness | SAT | 44.198 | 93.787 | 13.993 | 156.614 |
| Universal introduction after discharging a local assumption | SAT | 145.727 | 422.756 | 27.510 | 606.241 |
| Universal reflexivity | SAT | 68.217 | 172.056 | 14.424 | 260.644 |
| Existential elimination with a local case proof | SAT | 289.751 | 12595.226 | 39.936 | 12943.033 |
| Existential introduction blocked by the exact type requirement | UNSAT | 25.845 | 51.543 | — | 79.517 |
| Equality reflexivity with no premises | SAT | 6.412 | 14.778 | 1.700 | 23.576 |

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

Goal: $p \land q \land r$

Limits: 1 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

no proof within encoding and budget (1 rule slots, 3 premises, finop arity 3, root dependencies unbounded, expression slots 2 formula, 0 term, 0 type)

# Nested introduction: sufficient slots

Context:

- $p$
- $q$
- $r$

Goal: $p \land q \land r$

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
\dfrac{p \qquad \dfrac{q \qquad r}{q \land r}\;(\land I)}{p \land q \land r}\;(\land I)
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

Goal: $p \land q \land p \land q$

Limits: 2 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 3 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (2): $p$, $q$.

Combined the established conjuncts.

Supporting facts:

- $p$
- $q$

Proof tree:

$$
\dfrac{\dfrac{p \qquad q}{p \land q}\;(\land I) \qquad \dfrac{p \qquad q}{p \land q}\;(\land I)}{p \land q \land p \land q}\;(\land I)
$$

# Shared descendant: insufficient distinct-node budget

Context:

- $p$
- $q$
- $r$
- $s$

Goal: $p \land q \land r \land p \land q \land s$

Limits: 3 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 5 formula, 0 term, 0 type, 30000 ms solver timeout.

no proof within encoding and budget (3 rule slots, 3 premises, finop arity 3, root dependencies unbounded, expression slots 5 formula, 0 term, 0 type)

# Shared descendant: four distinct nodes

Context:

- $p$
- $q$
- $r$
- $s$

Goal: $p \land q \land r \land p \land q \land s$

Limits: 4 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 5 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (4): $p$, $q$, $r$, $s$.

Combined the established conjuncts.

Supporting facts:

- $p$
- $q$
- $r$
- $s$

Proof tree:

$$
\dfrac{\dfrac{\dfrac{p \qquad q}{p \land q}\;(\land I) \qquad r}{p \land q \land r}\;(\land I) \qquad \dfrac{\dfrac{p \qquad q}{p \land q}\;(\land I) \qquad s}{p \land q \land s}\;(\land I)}{p \land q \land r \land p \land q \land s}\;(\land I)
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

Selected conjunct 1.

Supporting facts:

- $p \land q$

Proof tree:

$$
\dfrac{p \land q}{p}\;(\land E_{1})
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

- $p \land q \land r$

Goal: $r$

Limits: 2 rule slots, 1 premises per inference, finop arity 3, 1 root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $p \land q \land r$.

Selected conjunct 2.

Supporting facts:

- $p \land q \land r$

Proof tree:

$$
\dfrac{\dfrac{p \land q \land r}{q \land r}\;(\land E_{2})}{r}\;(\land E_{2})
$$

# Projection under implication introduction

Context:

(empty)

Goal: $p \land q \implies q$

Limits: 2 rule slots, 1 premises per inference, finop arity 3, 0 root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (0): none.

Discharged 1 assumption(s).

Discharged assumptions:

- $a_{1}$: $p \land q$

Proof tree:

$$
\dfrac{\dfrac{\left[p \land q\right]^{a_{1}}}{q}\;(\land E_{2})}{p \land q \implies q}\;(\Rightarrow I\,[a_{1}])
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

Goal: $p \implies p \land p$

Limits: 2 rule slots, 3 premises per inference, finop arity 3, 0 root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (0): none.

Discharged 2 assumption(s).

Discharged assumptions:

- $a_{1}$: $p$
- $a_{2}$: $p$

Proof tree:

$$
\dfrac{\dfrac{\left[p\right]^{a_{1}} \qquad \left[p\right]^{a_{2}}}{p \land p}\;(\land I)}{p \implies p \land p}\;(\Rightarrow I\,[a_{1},a_{2}])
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

Goal: $p \implies \left(q \implies p \land q\right)$

Limits: 3 rule slots, 3 premises per inference, finop arity 3, 0 root dependencies, expression slots 3 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (0): none.

Discharged 1 assumption(s) at the final inference.

Discharged assumptions:

- $a_{1}$: $p$
- $a_{2}$: $q$

Proof tree:

$$
\dfrac{\dfrac{\dfrac{\left[p\right]^{a_{1}} \qquad \left[q\right]^{a_{2}}}{p \land q}\;(\land I)}{q \implies p \land q}\;(\Rightarrow I\,[a_{2}])}{p \implies \left(q \implies p \land q\right)}\;(\Rightarrow I\,[a_{1}])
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

Goal: $p \implies p \land q$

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
\dfrac{\dfrac{\left[p\right]^{a_{1}} \qquad q}{p \land q}\;(\land I)}{p \implies p \land q}\;(\Rightarrow I\,[a_{1}])
$$

# Root dependency bound zero

Context:

- $q$

Goal: $p \implies p \land q$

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

Goal: $p \lor q \lor r$

Limits: 2 rule slots, 1 premises per inference, finop arity 3, 1 root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $q$.

Established disjunct 2.

Supporting facts:

- $q$

Proof tree:

$$
\dfrac{\dfrac{q}{q \lor r}\;(\lor I_{1})}{p \lor q \lor r}\;(\lor I_{2})
$$

# Disjunction under implication introduction

Context:

(empty)

Goal: $p \implies p \lor q$

Limits: 2 rule slots, 1 premises per inference, finop arity 3, 0 root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (0): none.

Discharged 1 assumption(s).

Discharged assumptions:

- $a_{1}$: $p$

Proof tree:

$$
\dfrac{\dfrac{\left[p\right]^{a_{1}}}{p \lor q}\;(\lor I_{1})}{p \implies p \lor q}\;(\Rightarrow I\,[a_{1}])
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

- Case 1 ($p$): discharged 1 assumption(s).
- Case 2 ($q$): discharged 1 assumption(s).

Discharged assumptions:

- $a_{1}$: $p$
- $a_{2}$: $q$

Supporting facts:

- $p \lor q$

Proof tree:

$$
\dfrac{p \lor q \qquad \dfrac{\left[p\right]^{a_{1}}}{q \lor p}\;(\lor I_{2}) \qquad \dfrac{\left[q\right]^{a_{2}}}{q \lor p}\;(\lor I_{1})}{q \lor p}\;(\lor E\,[a_{1},a_{2}])
$$

# Ternary disjunction case analysis

Context:

- $p \lor q \lor r$

Goal: $r \lor q \lor p$

Limits: 4 rule slots, 4 premises per inference, finop arity 3, unbounded root dependencies, expression slots 1 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $p \lor q \lor r$.

- Case 1 ($p$): discharged 1 assumption(s).
- Case 2 ($q$): discharged 1 assumption(s).
- Case 3 ($r$): discharged 1 assumption(s).

Discharged assumptions:

- $a_{1}$: $p$
- $a_{2}$: $q$
- $a_{3}$: $r$

Supporting facts:

- $p \lor q \lor r$

Proof tree:

$$
\dfrac{p \lor q \lor r \qquad \dfrac{\left[p\right]^{a_{1}}}{r \lor q \lor p}\;(\lor I_{3}) \qquad \dfrac{\left[q\right]^{a_{2}}}{r \lor q \lor p}\;(\lor I_{2}) \qquad \dfrac{\left[r\right]^{a_{3}}}{r \lor q \lor p}\;(\lor I_{1})}{r \lor q \lor p}\;(\lor E\,[a_{1},a_{2},a_{3}])
$$

# Nested case analysis

Context:

- $p \lor q \lor p$

Goal: $p \lor q$

Limits: 4 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 2 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (1): $p \lor q \lor p$.

- Case 1 ($p$): discharged 1 assumption(s).
- Case 2 ($q \lor p$): discharged 1 assumption(s).

Discharged assumptions:

- $a_{1}$: $p$
- $a_{2}$: $q \lor p$
- $a_{3}$: $q$

Supporting facts:

- $p \lor q \lor p$

Proof tree:

$$
\dfrac{p \lor q \lor p \qquad \dfrac{\left[p\right]^{a_{1}}}{p \lor q}\;(\lor I_{1}) \qquad \dfrac{\left[q \lor p\right]^{a_{2}} \qquad \dfrac{\left[q\right]^{a_{3}}}{p \lor q}\;(\lor I_{2}) \qquad \dfrac{\left[p\right]^{a_{1}}}{p \lor q}\;(\lor I_{1})}{p \lor q}\;(\lor E\,[a_{3},a_{1}])}{p \lor q}\;(\lor E\,[a_{1},a_{2}])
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

Remaining assumptions (1): $r$.

This statement is already established in the current context.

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

Goal: $p \land r \implies q$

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
\dfrac{\dfrac{p \implies q \qquad \dfrac{\left[p \land r\right]^{a_{1}}}{p}\;(\land E_{1})}{q}\;(\Rightarrow E)}{p \land r \implies q}\;(\Rightarrow I\,[a_{1}])
$$

# Closed modus ponens

Context:

(empty)

Goal: $\left(p \implies q\right) \land p \implies q$

Limits: 4 rule slots, 2 premises per inference, finop arity 3, 0 root dependencies, expression slots 3 formula, 0 term, 0 type, 30000 ms solver timeout.

Found proof.

Remaining assumptions (0): none.

Discharged 2 assumption(s).

Discharged assumptions:

- $a_{1}$: $\left(p \implies q\right) \land p$
- $a_{2}$: $\left(p \implies q\right) \land p$

Proof tree:

$$
\dfrac{\dfrac{\dfrac{\left[\left(p \implies q\right) \land p\right]^{a_{2}}}{p \implies q}\;(\land E_{1}) \qquad \dfrac{\left[\left(p \implies q\right) \land p\right]^{a_{1}}}{p}\;(\land E_{2})}{q}\;(\Rightarrow E)}{\left(p \implies q\right) \land p \implies q}\;(\Rightarrow I\,[a_{1},a_{2}])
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

Goal: $\forall x^{\prime} \in \mathbb{N}, x^{\prime} = 2 \implies x^{\prime} = 2$

Limits: 3 rule slots, 2 premises per inference, finop arity 3, unbounded root dependencies, expression slots 4 formula, 2 term, 1 type, 30000 ms solver timeout.

Found proof.

The non-SMT backend found no direct proof from this context.

Remaining assumptions (0): none.

Generalized 1 parameter(s), discharging 0 assumption(s).

- $w_{3}$ generalized as $x^{\prime}$

Discharged assumptions:

- $a_{1}$: $w_{\text{3}} = 2$

Proof tree:

$$
\dfrac{\dfrac{\left[w_{\text{3}} = 2\right]^{a_{1}}}{w_{\text{3}} = 2 \implies w_{\text{3}} = 2}\;(\Rightarrow I\,[a_{1}])}{\forall x^{\prime} \in \mathbb{N}, x^{\prime} = 2 \implies x^{\prime} = 2}\;(\forall I)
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

- $w_{3}$ generalized as $x^{\prime}$

Proof tree:

$$
\dfrac{\dfrac{}{w_{\text{3}} = w_{\text{3}}}\;(\mathrm{rfl})}{\forall x^{\prime} \in \mathbb{N}, x^{\prime} = x^{\prime}}\;(\forall I)
$$

# Existential elimination with a local case proof

Context:

- $\exists x^{\prime} \in \mathbb{N}, x^{\prime} = 2$
- $\forall x^{\prime} \in \mathbb{N}, x^{\prime} = 2 \implies p$

Goal: $p$

Limits: 4 rule slots, 3 premises per inference, finop arity 3, unbounded root dependencies, expression slots 3 formula, 2 term, 1 type, 30000 ms solver timeout.

Found proof.

The non-SMT backend found no direct proof from this context.

Remaining assumptions (2): $\exists x^{\prime} \in \mathbb{N}, x^{\prime} = 2$, $\forall x^{\prime} \in \mathbb{N}, x^{\prime} = 2 \implies p$.

Closed the case for $w_{1} \in \mathbb{N}$.

Discharged assumptions:

- $a_{1}$: $w_{\text{1}} = 2$
- $a_{2}$: $w_{\text{1}} \in \mathbb{N}$

Supporting facts:

- $\exists x^{\prime} \in \mathbb{N}, x^{\prime} = 2$
- $\forall x^{\prime} \in \mathbb{N}, x^{\prime} = 2 \implies p$

Proof tree:

$$
\dfrac{\exists x^{\prime} \in \mathbb{N}, x^{\prime} = 2 \qquad \dfrac{\dfrac{\forall x^{\prime} \in \mathbb{N}, x^{\prime} = 2 \implies p \qquad \left[w_{\text{1}} \in \mathbb{N}\right]^{a_{2}}}{w_{\text{1}} = 2 \implies p}\;(\forall E) \qquad \left[w_{\text{1}} = 2\right]^{a_{1}}}{p}\;(\Rightarrow E)}{p}\;(\exists E\,[a_{1},a_{2}])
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
