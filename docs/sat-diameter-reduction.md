# Diameter reduction in bounded SAT proof search

The two runs used the same 50 cases in the same order, each in a fresh process with Z3’s `sat` tactic and a 30-second solver timeout per case. The baseline ran first. The enabled run adds the aligned power-of-two implications from `2b7a470` to active proof and expression slots and to expression discovery. Proof slots use topological numbering. Discovery shortcuts apply only to BFS expression trees.

Commit `f35e49d` changed the old SMT pipeline from repeated `simplify → propagate-values → solve-eqs` followed by `smt` to plain `smt`. Both runs here use the production SAT configuration.

## Aggregate timings

| Phase | Shortcuts off (s) | Shortcuts on (s) | Change |
|---|---:|---:|---:|
| Construction | 3.188 | 3.127 | -1.9% |
| Solve | 47.388 | 45.191 | -4.6% |
| Replay | 0.459 | 0.431 | -6.1% |
| Total | 51.288 | 48.992 | -4.5% |

Both configurations proved the same 39 cases and returned UNSAT within bounds on the other 11. Every SAT witness passed replay, and neither run timed out.

The largest solve-time reductions were **Closed modus ponens** (2.353 s → 0.499 s), **Independent closed branches** (1.662 s → 0.373 s), **Ternary disjunction case analysis** (2.495 s → 1.430 s). The largest increases were **Shared descendant: four distinct nodes** (7.931 s → 10.625 s), **Nested case analysis** (9.211 s → 10.446 s), **Shared descendant: insufficient distinct-node budget** (3.828 s → 4.480 s). These timings are one paired observation per case.

## Per-case timings

Times are milliseconds. A negative solve delta means the enabled run finished sooner. The production report includes the limits and replayed proof for each case. [SAT proof-search report](../src/natural_deduction/snapshots/smt_backend.md)

| Case | Off outcome | On outcome | Off build | On build | Off solve | On solve | Solve delta |
|---|---|---|---:|---:|---:|---:|---:|
| Contextual reuse | SAT | SAT | 5.185 | 2.355 | 14.351 | 9.127 | -5.224 |
| Binary introduction | SAT | SAT | 13.762 | 14.960 | 21.918 | 22.070 | +0.152 |
| Three-premise introduction | SAT | SAT | 12.428 | 12.534 | 18.452 | 17.025 | -1.427 |
| Nested introduction: insufficient slots | UNSAT | UNSAT | 24.021 | 23.106 | 36.659 | 37.220 | +0.561 |
| Nested introduction: sufficient slots | SAT | SAT | 67.863 | 71.515 | 138.422 | 109.821 | -28.601 |
| Flat conjunction: capacity two | UNSAT | UNSAT | 68.552 | 47.554 | 189.428 | 154.623 | -34.805 |
| Flat conjunction: capacity three | SAT | SAT | 12.776 | 14.918 | 19.002 | 23.178 | +4.176 |
| Repeated subproof | SAT | SAT | 86.803 | 91.819 | 265.390 | 273.480 | +8.090 |
| Shared descendant: insufficient distinct-node budget | UNSAT | UNSAT | 362.342 | 340.152 | 3828.099 | 4480.054 | +651.955 |
| Shared descendant: four distinct nodes | SAT | SAT | 498.876 | 491.393 | 7931.102 | 10624.727 | +2693.625 |
| Missing contextual premise | UNSAT | UNSAT | 29.114 | 27.503 | 94.248 | 89.865 | -4.383 |
| Conjunction elimination | SAT | SAT | 27.633 | 26.985 | 53.588 | 50.300 | -3.288 |
| Third conjunct of an n-ary assumption | SAT | SAT | 8.070 | 7.991 | 20.133 | 18.469 | -1.664 |
| Nested conjunction elimination | SAT | SAT | 32.962 | 28.620 | 49.760 | 44.945 | -4.815 |
| Projection under implication introduction | SAT | SAT | 26.875 | 27.103 | 43.015 | 46.756 | +3.741 |
| Temporary assumption identity | SAT | SAT | 10.576 | 10.684 | 20.900 | 24.801 | +3.901 |
| One temporary assumption used twice | SAT | SAT | 49.828 | 50.791 | 89.221 | 97.059 | +7.838 |
| Vacuous inner discharge | SAT | SAT | 44.058 | 44.652 | 99.009 | 92.238 | -6.771 |
| Nested discharges | SAT | SAT | 142.556 | 142.943 | 1901.266 | 1684.693 | -216.573 |
| Independent closed branches | SAT | SAT | 125.245 | 124.179 | 1661.734 | 373.049 | -1288.685 |
| Temporary assumption cannot escape a sibling | UNSAT | UNSAT | 78.339 | 79.600 | 279.919 | 257.197 | -22.722 |
| Remaining ambient dependency | SAT | SAT | 49.658 | 47.831 | 140.029 | 112.202 | -27.827 |
| Root dependency bound zero | UNSAT | UNSAT | 50.243 | 47.542 | 131.458 | 104.155 | -27.303 |
| One ambient assumption used twice | SAT | SAT | 12.370 | 11.431 | 26.185 | 23.167 | -3.018 |
| First disjunct | SAT | SAT | 8.458 | 7.583 | 14.944 | 13.693 | -1.251 |
| Middle disjunct | SAT | SAT | 7.841 | 7.604 | 14.489 | 12.700 | -1.789 |
| Last disjunct | SAT | SAT | 7.881 | 7.695 | 16.498 | 12.292 | -4.206 |
| Nested disjunction introduction | SAT | SAT | 28.996 | 27.419 | 46.941 | 39.282 | -7.659 |
| Disjunction under implication introduction | SAT | SAT | 29.834 | 28.322 | 49.769 | 39.585 | -10.184 |
| Closed implication as a disjunct | SAT | SAT | 27.315 | 29.338 | 39.852 | 40.864 | +1.012 |
| Disjunction has no established operand | UNSAT | UNSAT | 14.112 | 14.335 | 20.500 | 20.877 | +0.377 |
| Disjunction does not eliminate | UNSAT | UNSAT | 14.625 | 14.735 | 23.744 | 21.081 | -2.663 |
| Binary disjunction case analysis | SAT | SAT | 49.688 | 48.951 | 127.795 | 127.661 | -0.134 |
| Ternary disjunction case analysis | SAT | SAT | 119.348 | 120.790 | 2494.565 | 1429.909 | -1064.656 |
| Nested case analysis | SAT | SAT | 131.787 | 125.091 | 9211.090 | 10446.120 | +1235.030 |
| Repeated disjuncts | SAT | SAT | 11.861 | 11.788 | 30.167 | 30.931 | +0.764 |
| Case conclusion already in context | SAT | SAT | 12.368 | 12.472 | 20.749 | 19.882 | -0.867 |
| Case analysis retains source dependencies | UNSAT | UNSAT | 11.818 | 11.727 | 19.188 | 18.310 | -0.878 |
| Implication elimination | SAT | SAT | 9.698 | 9.653 | 17.127 | 16.028 | -1.099 |
| Chained implication elimination | SAT | SAT | 21.649 | 19.731 | 36.843 | 32.382 | -4.461 |
| Implication elimination under introduction | SAT | SAT | 79.500 | 60.518 | 732.048 | 142.067 | -589.981 |
| Closed modus ponens | SAT | SAT | 156.066 | 144.794 | 2352.913 | 498.920 | -1853.993 |
| Implication elimination blocked by dependency bound | UNSAT | UNSAT | 9.683 | 9.721 | 25.731 | 25.351 | -0.380 |
| Universal elimination at a natural number | SAT | SAT | 49.300 | 46.522 | 86.570 | 82.418 | -4.152 |
| Existential introduction with a natural witness | SAT | SAT | 44.039 | 44.198 | 89.475 | 93.787 | +4.312 |
| Universal introduction after discharging a local assumption | SAT | SAT | 133.008 | 145.727 | 1437.805 | 422.756 | -1015.049 |
| Universal reflexivity | SAT | SAT | 66.618 | 68.217 | 170.939 | 172.056 | +1.117 |
| Existential elimination with a local case proof | SAT | SAT | 270.669 | 289.751 | 13167.472 | 12595.226 | -572.246 |
| Existential introduction blocked by the exact type requirement | UNSAT | UNSAT | 25.637 | 25.845 | 52.546 | 51.543 | -1.003 |
| Equality reflexivity with no premises | SAT | SAT | 6.344 | 6.412 | 15.286 | 14.778 | -0.508 |

## Reproduction

Run these commands sequentially. The first prints the baseline rows and the second refreshes the production report and its timing CSV.

```sh
cargo test --lib proof_report_without_shortcuts -- --ignored --nocapture --test-threads=1
REFRESH_SMT_REPORT=1 cargo test --lib backend_proof_snapshots -- --test-threads=1
```
