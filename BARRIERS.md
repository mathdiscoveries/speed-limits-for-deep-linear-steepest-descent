# Formalization Status (`SteepestDescentDeepLinearNetworksAttainsSpeed`)

**Remaining barriers: 0 of 10 compared theorems. External hypotheses: 0.**

All 10 theorems in `comparator.json` are proved without a cited hypothesis. The proofs contain no `sorry` and no `native_decide`, and use only the axioms `propext`, `Classical.choice` and `Quot.sound`. `SteepestDescentDeepLinearNetworksAttainsSpeed/Verify.lean` prints the axioms of the public library theorems.

| # | Compared theorem | Status | Module with the proof |
|---|---|---|---|
| 1 | `speed_limit_classification` | proved | `Main` |
| 2 | `speed_ratio_is_limit` | proved | `Ratio` |
| 3 | `speed_limit` | proved | `SpeedBound` |
| 4 | `speed_limit_attained` | proved | `Attained` |
| 5 | `straight_line_uniform` | proved | `Line` |
| 6 | `threshold_is_optimal` | proved | `Stalling` |
| 7 | `stalling_solution` | proved | `Stalling` |
| 8 | `loss_derivative` | proved | `FlowFacts` |
| 9 | `solutions_exist` | proved | `FlowFacts` |
| 10 | `solutions_not_unique` | proved | `FlowFacts` |

## Outside the compared theorems

- The classification assumes `1 < p_l ≤ ∞` for every layer. It does not cover networks in which some layer has the exponent `1`.
- `R = 1` is a statement about the best starts as they tend to zero, not about every small start.
- When `R > 1`, no explicit lower bound for `R - 1` is given.
- For `1/p_1 + ⋯ + 1/p_L = 1/2`, the convergence to the straight line is proved from every start with alignment above the threshold, without a rate in `ε`. Starts with alignment at or below the threshold are not classified. For a target of rank at least 2, one start exactly at the threshold is shown not to follow the line.
- Time is continuous. Descent with a positive step size is not treated.
