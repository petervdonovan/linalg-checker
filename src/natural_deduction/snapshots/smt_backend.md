# SAT proof search timings

All times are milliseconds. A dash means the phase did not run.

| Case | Outcome | Build | Solve | Replay | Total |
|---|---|---:|---:|---:|---:|
| Contextual reuse | SAT | 1.164 | 6.541 | 0.300 | 8.093 |
| Binary introduction | SAT | 12.970 | 19.242 | 2.373 | 35.506 |
| Three-premise introduction | SAT | 12.226 | 15.977 | 2.451 | 31.555 |
| Nested introduction: insufficient slots | UNSAT | 22.459 | 30.821 | — | 55.277 |
| Nested introduction: sufficient slots | SAT | 57.482 | 117.729 | 8.201 | 187.166 |
| Flat conjunction: capacity two | UNSAT | 48.139 | 117.983 | — | 170.772 |
| Flat conjunction: capacity three | SAT | 12.595 | 18.500 | 2.564 | 34.645 |
| Repeated subproof | SAT | 83.539 | 199.693 | 14.605 | 304.711 |
| Shared descendant: insufficient distinct-node budget | UNSAT | 343.393 | 3552.665 | — | 3924.315 |
| Shared descendant: four distinct nodes | SAT | 518.473 | 8523.090 | 75.824 | 9148.921 |
| Missing contextual premise | UNSAT | 30.966 | 91.909 | — | 125.830 |
| Conjunction elimination | SAT | 27.201 | 51.678 | 5.048 | 86.819 |
| Third conjunct of an n-ary assumption | SAT | 8.919 | 19.976 | 2.011 | 31.750 |
| Nested conjunction elimination | SAT | 29.223 | 45.904 | 6.224 | 83.801 |
| Projection under implication introduction | SAT | 27.528 | 43.535 | 6.281 | 79.697 |
| Temporary assumption identity | SAT | 10.866 | 22.012 | 2.629 | 36.622 |
| One temporary assumption used twice | SAT | 50.897 | 93.991 | 9.064 | 158.236 |
| Vacuous inner discharge | SAT | 49.346 | 104.345 | 9.276 | 167.134 |
| Nested discharges | SAT | 137.704 | 1888.854 | 25.214 | 2062.776 |
| Independent closed branches | SAT | 129.967 | 1702.685 | 28.014 | 1872.563 |
| Temporary assumption cannot escape a sibling | UNSAT | 85.060 | 287.473 | — | 380.974 |
| Remaining ambient dependency | SAT | 49.098 | 125.720 | 9.706 | 189.556 |
| Root dependency bound zero | UNSAT | 49.941 | 134.398 | — | 189.409 |
| One ambient assumption used twice | SAT | 11.667 | 24.753 | 2.853 | 40.471 |
| First disjunct | SAT | 8.213 | 15.460 | 2.269 | 26.744 |
| Middle disjunct | SAT | 8.442 | 16.296 | 2.474 | 28.860 |
| Last disjunct | SAT | 8.466 | 15.501 | 2.373 | 27.215 |
| Nested disjunction introduction | SAT | 29.737 | 47.004 | 6.761 | 85.943 |
| Disjunction under implication introduction | SAT | 27.454 | 43.629 | 7.010 | 80.421 |
| Closed implication as a disjunct | SAT | 29.407 | 46.913 | 8.137 | 87.307 |
| Disjunction has no established operand | UNSAT | 15.934 | 32.106 | — | 50.036 |
| Disjunction does not eliminate | UNSAT | 16.477 | 24.199 | — | 42.341 |
| Binary disjunction case analysis | SAT | 55.971 | 175.158 | 11.743 | 247.494 |
| Ternary disjunction case analysis | SAT | 124.276 | 2763.756 | 14.875 | 2910.584 |
| Nested case analysis | SAT | 127.780 | 8283.045 | 23.390 | 8444.635 |
| Repeated disjuncts | SAT | 12.013 | 27.062 | 3.107 | 43.366 |
| Case conclusion already in context | SAT | 13.212 | 21.248 | 2.653 | 38.456 |
| Case analysis retains source dependencies | UNSAT | 12.306 | 18.952 | — | 32.510 |
| Implication elimination | SAT | 9.700 | 16.219 | 2.694 | 29.725 |
| Chained implication elimination | SAT | 20.520 | 33.337 | 4.107 | 59.699 |
| Implication elimination under introduction | SAT | 62.282 | 671.118 | 13.295 | 751.408 |
| Closed modus ponens | SAT | 142.581 | 2177.230 | 25.487 | 2355.316 |
| Implication elimination blocked by dependency bound | UNSAT | 12.984 | 26.878 | — | 40.889 |
| Universal elimination at a natural number | SAT | 47.347 | 85.465 | 9.991 | 146.545 |
| Existential introduction with a natural witness | SAT | 47.687 | 94.513 | 11.875 | 157.831 |
| Universal introduction after discharging a local assumption | SAT | 139.827 | 1592.542 | 33.887 | 1776.906 |
| Universal reflexivity | SAT | 76.847 | 171.878 | 15.830 | 270.372 |
| Existential elimination with a local case proof | SAT | 289.212 | 12652.885 | 52.851 | 13018.675 |
| Existential introduction blocked by the exact type requirement | UNSAT | 30.375 | 66.683 | — | 100.578 |
| Equality reflexivity with no premises | SAT | 8.168 | 14.815 | 1.748 | 25.443 |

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
