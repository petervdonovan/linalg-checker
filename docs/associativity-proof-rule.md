# Implementing the `assoc` proof rule

## Rule and proof budget

From an established formula $P$, infer a formula $Q$ by regrouping ordered operands of the same associative operator anywhere inside $P$. The rule consumes one formula premise and one proof slot and inherits exactly the premise's dependencies. Use the four finite operators supported by the SAT schema, namely addition, multiplication, conjunction, and disjunction. Require a structural change for an `assoc` inference. Exact contextual reuse already costs zero slots.

For example, the equality `b + c = t` lets a two-slot proof rewrite the middle two terms of a bound.

| Rule | Established bound |
|---|---|
| Premise | `Plus(a,b,c,d) ≤ u` |
| `assoc` | `Plus(a,Plus(b,c),d) ≤ u` |
| `subst` | `Plus(a,t,d) ≤ u` |

The middle formula must fit the compound-row budget, and each actual finite operator must fit the arity budget. A flat list used as a mathematical description of equivalence may be longer than any single encoded row. Keep the existing exact comparators for routing, reflexivity, and substitution.

## Positions in a formula group

Use the current preorder compound rows, ordered fields, and selected child edges in [the tree encoding](../src/natural_deduction/smt_backend/propositional_sat/tree.rs). For a group with capacity $F$ and schema field width $d$, the position domain contains the root, one position $(r,p)$ for each field, and an end sentinel. A present field denotes exactly one occurrence, whether its value is an inline leaf or a compound rooted at the selected destination row. The root can itself be a leaf, including at capacity zero.

Define these shared Boolean relations once per group. Their definitions apply to present positions in a well-formed active tree.

- **Header** is the full inline leaf label including its payload, or the selected compound's schema head including operator and constructor payload. The root uses its own label and, when compound, row zero.
- **Transparent** holds for a compound field whose parent and child carry the same allowed associative head. For ordinary associativity require at least two operands on both nodes. This preserves any encoded empty or unary forms literally and avoids introducing an identity or singleton law. The root is always retained.
- **After** gives the first occurrence outside a position's subtree. For the root this is the sentinel. For field $(r,p)$ it is the next present sibling, if any, and otherwise the after-position of the occurrence owning row $r$. Row zero is owned by the root. For every other active row the incoming child edge identifies its unique owner. The compound-row end index alone cannot identify an inline sibling.
- **Next** gives the next occurrence in global preorder. For a compound with operands this is its first field. For a leaf or a zero-field compound it equals **after**. Consequently the suffix starting at the last child in a nested sum includes subsequent siblings of the enclosing sum.

Express successor choices as Boolean selectors. Presence is prefix-ordered within a row, and parent rows precede their compound children. These invariants determine the selectors uniquely. Padded fields have no position in a live suffix. The sentinel represents exhaustion.

## Suffix correspondence

Build one grid for the routed formula premise and the slot output. Let `E[x,y]` mean that the retained preorder suffixes agree in labels and in the subtree boundaries of corresponding retained nodes. Impose equivalences for the following cases in priority order. Write `N(x)` for **next** and `A(x)` for **after**.

| Condition | Required value of `E[x,y]` |
|---|---|
| Either position is padding | False |
| Left position is transparent | `E[N(x),y]` |
| Right position is transparent | `E[x,N(y)]` |
| Either position is the sentinel | True exactly when both are the sentinel |
| Both positions are leaves | Full labels agree and `E[N(x),N(y)]` |
| Both positions are retained compounds | Heads agree and `E[N(x),N(y)]` and `E[A(x),A(y)]` |
| Otherwise | False |

The rule guard requires the root/root cell and structural disequality of the two original trees. Encode lookups at selected positions as Boolean multiplexers. Factor a two-sided lookup into left and right selections and reuse the one-sided selections across cells. With symbolic layouts, use named cell bits constrained by equations. Numeric order of the physical field addresses need not coincide with preorder. In every well-formed selected layout the successors in these equations are strictly later in logical preorder, so the equations determine all live cells by induction on remaining suffix length.

For the positive example, the transparent inner `Plus` has first operand `b`. The suffix after `b` begins at `c`, and the suffix after `c` begins at the enclosing sum's `d`. The leaves may all be inline. For a boundary counterexample, compare `Times(Plus(a,b),c,d)` with `Times(Plus(a,b,c),d)`. Their retained preorder labels agree. At the paired `Plus` occurrences, however, the after-suffixes differ in length. In general, matching the next-suffix fixes the ordered labels and matching the after-suffix fixes where that subtree ends among those labels. Together these characterize the ordered tree obtained by splicing transparent nodes into their parents.

The grid has at most $(F_P d+2)(F_Q d+2)$ cells for premise and conclusion capacities $F_P, F_Q$. This counts correspondence bits. Report selector and multiplexer costs separately when measuring the circuit. The encoding uses the existing tree groups directly.

## Proof search and independent replay

1. Add the unary rule tag and an `Assoc` proof node carrying its premise. Give it a dedicated constraint in the [slot rule dispatch](../src/natural_deduction/smt_backend/propositional_sat.rs). Its outer head can be any formula constructor, as the inequality example demonstrates. Require exactly one routed formula input and guard the grid's acceptance by the rule tag. Apply the usual dependency and root bounds. No discharge, witness, or second premise is involved.
2. On decode, independently compare the scoped, concrete source and conclusion. Define a host-side canonical tree by recursively splicing precisely the transparent children into each parent's ordered operands. Determine transparency from the original parent and child arities. Preserve all other constructors, payloads, and scoped variable identities. Use growable host operand lists so replay can compare a flattened run wider than the SAT arity budget. Require equal canonical trees and unequal original trees. Reject a bad premise count, conclusion, or dependency set as an invalid model.
3. Render the inference as `assoc` with its one supporting fact. Add it to proof-tree input enumeration and the test replay matcher. Keep associativity evidence in the premise and conclusion themselves. Existing `subst` paths still point into the exact regrouped premise.

## Verification

- Force the `assoc` tag and compare the Boolean relation against the concrete canonical-tree oracle for all pairs in a small generated corpus. Include both regrouping directions, mixed inline and compound siblings, repeated operands, empty and unary forms, leaf roots, and unequal capacities. Reject permutations, changes of operator or literal payload, and the boundary counterexample above. Include examples under a comparison and a binder.
- Add an end-to-end snapshot for the two-slot proof above. Construct the nested AST explicitly so parser flattening cannot erase the test. Verify that one slot is insufficient, both ambient dependencies survive replay, and the decoded intermediate exposes the exact subtree used by `subst`. Include a direct one-slot regrouping of a logical connective.
- Run the natural-deduction tests and compare the full snapshot before and after enabling the rule. Review changed outcomes, including formerly slot-limited cases that now have a shorter proof. Use the existing timing harness to compare query construction and SAT time on the same bounds and cases. Record cell counts and Boolean expression sizes at increasing $F$ and $d$ to distinguish grid growth from selector overhead.

## Implementation measurements

The standalone `assoc_grid_sizes` test counts distinct Boolean AST nodes reachable from the rule's assertions over two symbolic records, before SAT preprocessing. Both records use the indicated capacity. The count includes header comparisons, selector logic, and the cell equations.

| Compound rows per formula | Field width | Suffix cells including sentinels | Distinct Boolean AST nodes |
|---:|---:|---:|---:|
| 2 | 3 | 64 | 2,574 |
| 3 | 3 | 121 | 5,421 |
| 4 | 3 | 196 | 9,526 |
| 4 | 4 | 324 | 15,029 |

Across the 53 pre-existing proof-report cases, the saved baseline and one local run with `assoc` gave 3.41 s and 4.17 s for query construction, and 43.43 s and 45.87 s for SAT solving, respectively. All 53 retained their SAT or UNSAT outcome. These are single-run totals. The three added cases exercise logical regrouping, arithmetic regrouping followed by substitution, and the insufficient one-slot budget.
