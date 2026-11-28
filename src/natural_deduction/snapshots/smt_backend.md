# SAT proof search timings

All times are milliseconds. A dash means the phase did not run.

| Case | Outcome | Build | Solve | Replay | Total |
|---|---|---:|---:|---:|---:|
| Contextual reuse | SAT | 1.504 | 6.584 | 0.263 | 8.442 |
| Binary introduction | SAT | 14.796 | 20.704 | 2.409 | 38.980 |
| Three-premise introduction | SAT | 15.104 | 23.549 | 3.518 | 43.397 |
| Nested introduction: insufficient slots | UNSAT | 27.120 | 34.679 | — | 64.134 |
| Nested introduction: sufficient slots | SAT | 77.786 | 112.878 | 10.487 | 205.049 |
| Flat conjunction: capacity two | UNSAT | 58.208 | 125.911 | — | 188.909 |
| Flat conjunction: capacity three | SAT | 16.543 | 20.953 | 2.833 | 41.463 |
| Repeated subproof | SAT | 96.107 | 187.376 | 14.981 | 305.185 |
| Shared descendant: insufficient distinct-node budget | UNSAT | 369.421 | 4098.091 | — | 4490.612 |
| Shared descendant: four distinct nodes | SAT | 566.587 | 1297.736 | 71.943 | 1970.472 |
| Missing contextual premise | UNSAT | 35.609 | 93.819 | — | 133.271 |
| Conjunction elimination | SAT | 34.091 | 88.077 | 8.683 | 134.143 |
| Third conjunct of an n-ary assumption | SAT | 16.923 | 23.422 | 2.159 | 43.415 |
| Nested conjunction elimination | SAT | 35.285 | 52.309 | 6.884 | 96.981 |
| Projection under implication introduction | SAT | 31.627 | 48.329 | 8.012 | 90.966 |
| Temporary assumption identity | SAT | 13.669 | 24.480 | 2.636 | 41.972 |
| One temporary assumption used twice | SAT | 67.219 | 144.432 | 14.508 | 232.777 |
| Vacuous inner discharge | SAT | 70.572 | 124.106 | 11.279 | 210.109 |
| Nested discharges | SAT | 158.683 | 2246.538 | 28.913 | 2446.941 |
| Independent closed branches | SAT | 148.224 | 393.039 | 32.545 | 586.982 |
| Temporary assumption cannot escape a sibling | UNSAT | 97.635 | 304.268 | — | 410.942 |
| Remaining ambient dependency | SAT | 59.135 | 118.034 | 11.028 | 192.674 |
| Root dependency bound zero | UNSAT | 58.824 | 126.379 | — | 190.482 |
| One ambient assumption used twice | SAT | 14.567 | 26.595 | 2.926 | 45.652 |
| First disjunct | SAT | 9.418 | 15.650 | 2.603 | 28.448 |
| Middle disjunct | SAT | 9.394 | 12.772 | 2.649 | 25.613 |
| Last disjunct | SAT | 9.409 | 12.857 | 2.396 | 25.614 |
| Nested disjunction introduction | SAT | 33.403 | 46.562 | 9.044 | 91.323 |
| Disjunction under implication introduction | SAT | 33.469 | 46.335 | 7.623 | 89.764 |
| Closed implication as a disjunct | SAT | 34.569 | 46.900 | 8.153 | 92.797 |
| Disjunction has no established operand | UNSAT | 18.017 | 30.069 | — | 49.589 |
| Disjunction does not eliminate | UNSAT | 18.470 | 22.942 | — | 43.209 |
| Binary disjunction case analysis | SAT | 59.737 | 465.537 | 9.552 | 538.739 |
| Ternary disjunction case analysis | SAT | 150.008 | 1893.007 | 16.001 | 2068.091 |
| Nested case analysis | SAT | 143.419 | 9373.344 | 27.257 | 9556.125 |
| Repeated disjuncts | SAT | 15.398 | 34.763 | 3.422 | 54.889 |
| Case conclusion already in context | SAT | 15.235 | 21.408 | 2.943 | 40.915 |
| Case analysis retains source dependencies | UNSAT | 14.191 | 20.496 | — | 36.227 |
| Implication elimination | SAT | 11.580 | 17.737 | 2.321 | 32.834 |
| Chained implication elimination | SAT | 23.968 | 36.851 | 5.370 | 68.494 |
| Implication elimination under introduction | SAT | 72.170 | 598.948 | 13.886 | 689.964 |
| Closed modus ponens | SAT | 171.922 | 2045.962 | 29.634 | 2259.047 |
| Implication elimination blocked by dependency bound | UNSAT | 11.924 | 23.976 | — | 37.149 |
| Universal elimination at a natural number | SAT | 54.368 | 80.943 | 11.839 | 151.685 |
| Existential introduction with a natural witness | SAT | 51.230 | 79.512 | 10.922 | 146.144 |
| Universal introduction after discharging a local assumption | SAT | 153.771 | 289.460 | 32.314 | 487.665 |
| Universal reflexivity | SAT | 81.614 | 195.079 | 17.419 | 300.647 |
| Existential elimination with a local case proof | SAT | 315.951 | 16274.868 | 45.927 | 16665.683 |
| Existential introduction blocked by the exact type requirement | UNSAT | 32.202 | 56.369 | — | 90.898 |
| Equality reflexivity with no premises | SAT | 7.859 | 16.480 | 1.909 | 27.012 |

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
\dfrac{\dfrac{\dfrac{\left[\left(p \implies q\right) \land p\right]^{a_{1}}}{p \implies q}\;(\land E_{1}) \qquad \dfrac{\left[\left(p \implies q\right) \land p\right]^{a_{2}}}{p}\;(\land E_{2})}{q}\;(\Rightarrow E)}{\left(p \implies q\right) \land p \implies q}\;(\Rightarrow I\,[a_{1},a_{2}])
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
