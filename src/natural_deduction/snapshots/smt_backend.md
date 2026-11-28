# SAT proof search timings

All times are milliseconds. A dash means the phase did not run.

| Case | Outcome | Build | Solve | Replay | Total |
|---|---|---:|---:|---:|---:|
| Contextual reuse | SAT | 1.690 | 6.564 | 0.262 | 8.602 |
| Binary introduction | SAT | 13.707 | 17.221 | 2.250 | 34.098 |
| Three-premise introduction | SAT | 13.953 | 13.854 | 2.590 | 31.394 |
| Nested introduction: insufficient slots | UNSAT | 26.284 | 32.326 | — | 61.804 |
| Nested introduction: sufficient slots | SAT | 70.164 | 110.422 | 6.959 | 191.136 |
| Flat conjunction: capacity two | UNSAT | 48.701 | 91.177 | — | 143.340 |
| Flat conjunction: capacity three | SAT | 13.878 | 13.852 | 2.221 | 30.895 |
| Repeated subproof | SAT | 82.862 | 163.899 | 14.160 | 271.157 |
| Shared descendant: insufficient distinct-node budget | UNSAT | 341.075 | 3787.013 | — | 4151.603 |
| Shared descendant: four distinct nodes | SAT | 386.601 | 1304.663 | 54.661 | 1780.407 |
| Missing contextual premise | UNSAT | 29.758 | 67.005 | — | 99.429 |
| Conjunction elimination | SAT | 28.710 | 44.161 | 4.394 | 80.307 |
| Third conjunct of an n-ary assumption | SAT | 8.788 | 19.568 | 1.887 | 31.146 |
| Nested conjunction elimination | SAT | 28.061 | 41.499 | 5.194 | 77.519 |
| Projection under implication introduction | SAT | 26.788 | 42.753 | 5.627 | 77.653 |
| Temporary assumption identity | SAT | 12.332 | 20.871 | 2.576 | 37.059 |
| One temporary assumption used twice | SAT | 54.113 | 109.856 | 9.889 | 178.514 |
| Vacuous inner discharge | SAT | 48.319 | 92.656 | 8.568 | 154.323 |
| Nested discharges | SAT | 154.796 | 1696.171 | 20.448 | 1884.391 |
| Independent closed branches | SAT | 123.351 | 379.331 | 19.938 | 535.408 |
| Temporary assumption cannot escape a sibling | UNSAT | 82.008 | 211.395 | — | 302.114 |
| Remaining ambient dependency | SAT | 54.196 | 104.476 | 8.743 | 172.372 |
| Root dependency bound zero | UNSAT | 56.035 | 100.048 | — | 161.402 |
| One ambient assumption used twice | SAT | 13.025 | 22.679 | 2.571 | 39.473 |
| First disjunct | SAT | 8.232 | 14.250 | 1.931 | 25.220 |
| Middle disjunct | SAT | 8.381 | 11.907 | 2.019 | 23.171 |
| Last disjunct | SAT | 8.412 | 11.381 | 1.952 | 22.623 |
| Nested disjunction introduction | SAT | 27.335 | 38.889 | 5.136 | 73.719 |
| Disjunction under implication introduction | SAT | 26.965 | 40.840 | 5.178 | 75.574 |
| Closed implication as a disjunct | SAT | 27.072 | 37.490 | 5.119 | 72.124 |
| Disjunction has no established operand | UNSAT | 15.220 | 19.741 | — | 36.415 |
| Disjunction does not eliminate | UNSAT | 15.545 | 18.595 | — | 35.649 |
| Binary disjunction case analysis | SAT | 46.555 | 346.670 | 7.219 | 404.071 |
| Ternary disjunction case analysis | SAT | 108.566 | 1754.648 | 17.279 | 1889.386 |
| Nested case analysis | SAT | 158.795 | 6649.692 | 21.283 | 6839.679 |
| Repeated disjuncts | SAT | 13.014 | 26.443 | 2.667 | 43.282 |
| Case conclusion already in context | SAT | 13.620 | 15.797 | 2.251 | 32.876 |
| Case analysis retains source dependencies | UNSAT | 12.648 | 15.800 | — | 29.637 |
| Implication elimination | SAT | 11.157 | 18.152 | 2.008 | 32.241 |
| Chained implication elimination | SAT | 21.492 | 23.263 | 3.661 | 50.037 |
| Implication elimination under introduction | SAT | 64.195 | 469.963 | 9.369 | 547.822 |
| Closed modus ponens | SAT | 147.120 | 1984.893 | 23.075 | 2165.558 |
| Implication elimination blocked by dependency bound | UNSAT | 10.910 | 23.350 | — | 35.221 |
| Universal elimination at a natural number | SAT | 41.156 | 111.614 | 16.294 | 173.228 |
| Existential introduction with a natural witness | SAT | 50.145 | 65.502 | 8.269 | 127.356 |
| Universal introduction after discharging a local assumption | SAT | 142.048 | 260.941 | 23.309 | 436.282 |
| Universal reflexivity | SAT | 64.006 | 111.246 | 11.266 | 191.892 |
| Existential elimination with a local case proof | SAT | 299.829 | 10267.752 | 39.090 | 10624.296 |
| Existential introduction blocked by the exact type requirement | UNSAT | 27.041 | 47.617 | — | 76.650 |
| Equality reflexivity with no premises | SAT | 6.728 | 13.716 | 1.489 | 22.621 |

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

- $w_{2}$ generalized as $x^{\prime}$

Discharged assumptions:

- $a_{1}$: $w_{\text{2}} = 2$

Proof tree:

$$
\dfrac{\dfrac{\left[w_{\text{2}} = 2\right]^{a_{1}}}{w_{\text{2}} = 2 \implies w_{\text{2}} = 2}\;(\Rightarrow I\,[a_{1}])}{\forall x^{\prime} \in \mathbb{N}, x^{\prime} = 2 \implies x^{\prime} = 2}\;(\forall I)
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

- $w_{2}$ generalized as $x^{\prime}$

Proof tree:

$$
\dfrac{\dfrac{}{w_{\text{2}} = w_{\text{2}}}\;(\mathrm{rfl})}{\forall x^{\prime} \in \mathbb{N}, x^{\prime} = x^{\prime}}\;(\forall I)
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
