# How the Lean proof follows `proof.md`

All 10 theorems of `Challenge.lean` are proved in the library `SteepestDescentDeepLinearNetworksAttainsSpeed`, without a cited result as a hypothesis. This file goes through `proof.md` from start to end and names the Lean theorem for each lemma and each separate argument. All names are in the namespace `SteepestDescentDeepLinearNetworksAttainsSpeed`, and the module with the proof is given in brackets.

- **proved** means that the Lean theorem states the step, or a more general form of it.
- **replaced** means that the Lean proof reaches the same conclusion by another argument, or needs less than the written step. The text says what Lean proves.

Unless a row says otherwise, the exponents satisfy `1 < p_l <= infinity`, as in `proof.md`.

## Notation

- `net W` is `P(W)`, `lay W l` is the layer `W_l` as a matrix, `frob` is the inner product, `schatten p` the Schatten norm, and `sval A i` are the singular values in descending order, counted from `0`.
- `recipSum p` is `S` and `rcp (p l)` is the real number `1/p_l`, with `1/infinity = 0`.
- `grad R W l` is `(W_L...W_{l+1})^T R (W_{l-1}...W_1)^T`. So `G_l` is `grad (M - P) W l`.
- `res M c W` is `M - c P(W)`, and `pot M c W` is `<M,P> - (c/2)||P||_F^2`.
- `GFlow p M c W` is the inclusion `(I_c)` on `[0,infinity)`. For `c = 1` it is `Flow` (`flow_iff_gflow` [Energy]).
- `dnorm p` is the dual norm `||.||_{p*}`, and `rate p M c W` is `sum_l ||grad (M - c P) W l||_{p_l*}`.
- `dec U a V` is `U diag(a) V^T`.
- `ActsOn W Q w` is (1.1): `W_l` maps the `i`-th column of `Q_{l-1}` to `w_{l,i}` times the `i`-th column of `Q_l`, and `W_l^T` maps back with the same factor.
- `IsSingularFrame M d Q` says that every `Q_l` has orthonormal columns and that the columns `v_i` of `Q_0` and `u_i` of `Q_L` satisfy `M v_i = d_i u_i` and `M^T u_i = d_i v_i`.
- `growthBound p W t_0 t` is `rho(t) = prod_l (t - t_0 + ||W_l(t_0)||_{p_l})`.

## Introduction and Section 1

| Step | Status | Lean |
|---|---|---|
| (0.1) | proved | `speed_of_hasUnitSpeed` [Energy], `Speed.schatten_le` [SpeedBound]: `n_l(t) <= t - s + n_l(s)` for `0 <= s <= t`. This one-sided bound is the one that is used |
| Lemma 1 (a) | proved | `steepest_direction_unique` [Steepest], with the maximiser written as `U diag(g_i^{1/(p-1)}) V^T / (sum g_i^{p/(p-1)})^{1/p}`, for at least one `g_i`, all positive. That it attains the dual norm is `sdir_spec` [Duality]. The proof uses an identity for Hoelder's inequality (`holder_identity` [Schatten]) in place of the strict convexity of the norm |
| Lemma 1 (b) | proved | `steepest_top_iff` [Steepest], from `rigid_pair` [Steepest] |
| Lemma 2 | replaced | `exists_limit_of_bounded` [Compactness], for solutions on `[0,infinity)`, with convergence that is uniform on every `[0,T]`. It is not stated for solutions on a finite interval only. Instead of weak limits of the derivatives the proof uses the energy form of the flow: a curve is a solution if and only if every layer moves at most at unit speed and `pot` grows from time `0` by at least the integral of `rate` (`GFlow.energy`, `Energy.gflow` [Energy]). This property passes to limits (`energy_of_limit`, `exists_limit_gflow` [Limits]) |
| Lemma 2a (existence) | replaced | `exists_gflow` [Scheme]: if `1 < p_l <= infinity` for every layer, then for every real `c` the inclusion `(I_c)` has a solution on `[0,infinity)` from all weights. `solutions_exist` [FlowFacts] states this for the flow, the case `c = 1`, with `L >= 2`. As in `proof.md`, each step goes along a maximiser for the gradient at its beginning. But the approximating curves are constant during each step (`stepCurve` [Scheme]) and not affine, and the proof does not use weak limits of the derivatives. The proof of `scheme_limit` [Scheme] shows that along these curves `pot` grows from time `0` by at least the integral of `rate`, up to an error that tends to `0` with the step size. A subsequence converges uniformly on every `[0,T]`, the energy form passes to the limit (`energy_of_limit` [Limits]), and by `Energy.gflow` [Energy] the limit is a solution |
| Lemma 3, the inequality | proved | `schatten_net_le` [Products], for exponents `0 < p_l <= infinity`, and for `S = 0` too |
| Lemma 3, Horn's inequality | proved | `horn` for two matrices [Horn], `horn_net` for all layers [Products] |
| Lemma 3, the convexity step with Abel summation, and Hoelder's inequality, both with the case of equality | proved | `sum_rpow_le_of_prod_le` and `holder_layers` [Products]. The first has products of nonnegative numbers in place of sums of logarithms |
| (1.2), and `sigma_i(W_l) = n_l theta_i^{1/p_l}` | proved | `sval_of_equality` [Products]. For `p_l < infinity` it holds for all `i`, so the singular values vanish beyond the rank |
| Lemma 3, alignment | replaced | `frames_of_equality` and `product_equality` [Equality]. Lean does not use exterior powers. The product of the squares of the first `k` stretching factors is a Gram determinant, `det_gram_mul_le` [Horn] bounds it, and in the case of equality `eigen_of_det` [Eigen] shows by induction on `k` that the vectors `f^{l-1}_1, ..., f^{l-1}_r` are eigenvectors of `W_l^T W_l` for its `r` largest eigenvalues. The conclusion is that of Lemma 3: (1.1), `f^0_i = v_i`, `f^L_i = u_i`, and the formula for `W_l` if `p_l < infinity` |

## Section 2

| Step | Status | Lean |
|---|---|---|
| `||P^eps(t)||_{1/S} <= (eps+t)^L` | proved | `Speed.net_le` [SpeedBound], for `S = 0` too, and part 1 of `speed_limit` [SpeedBound] |
| `phi(delta) -> ||M||_{1/S}` and `R >= 1` | replaced | `one_le_ratio` [Ratio], for `L >= 1` and `M != 0`, by the continuity of the quasi-norm at `M`, without the minimum `phi(delta)` |
| The limit in `delta` exists | proved | `speed_ratio_is_limit` [Ratio], for all exponents |

Part 2 of `speed_limit` is not a step of `proof.md`. For `0 <= eps <= T_*` it considers the absolutely continuous paths that start with `||W_l(0)||_{p_l} <= eps` and move with speed at most one in every layer, and says that the least time `t >= 0` at which such a path can be at `M` is exactly `T_* - eps`. The lower bound comes from part 1, and a path along the ray of `exists_ray` [SpeedBound] attains it.

## Section 3

| Step | Status | Lean |
|---|---|---|
| The choice of the vectors `f^l_i` | proved | `exists_singular_frame` [Frames], `exists_target_frame` [SpeedBound] |
| `theta_i`, `||X_l||_{p_l} = 1` and `P(X) = M/||M||_q`, for `S > 0` | replaced | `theta_spec` [SpeedBound] for the numbers `theta_i`, `schatten_wt_le` [Explicit] for the bound `||X_l||_{p_l} <= 1`, and `exists_ray` [SpeedBound] for a tuple with norms at most `1` and the product `M/T_*^L`. For general `S > 0` Lean does not state that the norms are equal to `1`, and does not need it. If `S > 0`, and `S = 1/2` or all `s_i` are equal, `exists_critical_ray` [Attained] gives a critical tuple with this product, and by `IsCritical.schatten_eq` [Critical] its layers have norm `1` |
| (3.1) | proved | `grad_diag` [Frames], for every residual with matching singular vectors |
| (3.2), and `X_l` is a maximiser in the cases with equality | replaced | `diag_critical` [Explicit]. Instead of comparing exponents Lean computes the dual norm of the gradient (`dnorm_wt_le` [Explicit]) and shows that `X_l` attains it |
| The solution `min(eps+t, T_*) X` | proved | `ray_flow` [Explicit] |
| The solution for `S = 0` | proved | `top_flow` [Explicit] |
| `R <= 1` in the three cases | proved | `speed_limit_attained` and `ratio_le_one` [Attained] |

## Section 4

| Step | Status | Lean |
|---|---|---|
| `R = 1` gives a solution from `0` that is at `M` at the time `T_*`, with all `n_l(T_*) = T_*` | proved | `exists_tight_flow` [Converse], from `R <= 1` |
| Layers with `p_l < infinity` | replaced | `straight_of_tight` [Converse]. A norming functional shows that `W_l(t)/t` is a maximiser for every `0 < t <= T`, and the maximiser is unique. The derivative is not needed |
| Layers with `p_l = infinity` | replaced | `frame_of_tight` [Converse], for the times `0 < u < T`, by bounds for the increments instead of the derivative |
| `W_l(t)` acts on the frames by `t theta_i^{1/p_l}` | proved | `tight_acts` [Converse], for `S > 0` and `0 < t < T_*` |
| `P(W(t)) = (t/T)^L M`, the comparison of the singular values of `X_j` and of the maximiser, and the conclusion | proved | `case_of_ratio_le_one` [Converse]: if `R <= 1`, `S > 0` and `S != 1/2`, all nonzero singular values of `M` are equal. It is proved with (3.1) in the form `ActsOn.grad_eq` [Frames] and with `ActsOn.net_eq` [Frames] |

## Section 5

| Step | Status | Lean |
|---|---|---|
| (5.1) | proved | `schatten_two_net_le`, `align_le` [Growth] |
| `||A_l X B_l||_F <= (Q/n_l)||X||_{p_l}` | replaced | It is used only in Lemma 5, which is replaced below, and has no separate Lean theorem. For the weights with layer `l` replaced by `X` it is `schatten_two_net_le` [Growth] |
| Lemma 4, the matrices `N_l` and their eigenvectors | proved | `mid`, `critical_diag` [Critical], from `critical_grad`, `critical_base` and `critical_step` [CriticalStep]. The eigenvectors are carried from layer to layer as frames |
| Lemma 4, `P(X) = M Pi/||M Pi||_F` and `a = ||M Pi||_F` | proved | `critical_frame`, `critical_half` [Critical]. The projection `Pi` is given by the frame `Q_0`, whose columns are right singular vectors of `M` for distinct indices `e_i` of nonzero singular values. Lean states `a^2 = sum_i s_{e_i}^2` and `a P(X) = sum_i s_{e_i} u_i v_i^T`. That `Pi = Q_0 Q_0^T` commutes with `M^T M` is not stated separately |
| Lemma 4, `a = ||M||_F` or `a <= theta_M` | proved | `critical_half` [Critical]. The distinct indices come from `frame_index` [Frames] |

## Section 6

Lean does not prove Lemma 5, (6.1) or Lemma 6. One monotone quantity takes their place, and the place of the comparison in Step 3 of Section 7.

| Step | Status | Lean |
|---|---|---|
| Lemma 5 and (6.1) | replaced | `certificate` [Growth]. Let `S = 1/2`, let `W` solve `(I_c)` with `c >= 0`, and let all layers be nonzero at a time `t_0 >= 0`. Then `(<M,P> - (c/2)||P||_F^2)/rho + (c/2) rho` is nondecreasing on `[t_0,infinity)`, where `rho` is `growthBound`. The proof bounds the dual norm of `grad (M - cP) W l` at the time `t` from below by `<M - cP, P>/(t - t_0 + n_l(t_0))` (`le_dnorm_grad` [Growth]), where Lemma 5 has `n_l(t)` in the denominator, and uses `||P||_F <= rho` (`Speed.net_le_growthBound` [Growth]) |
| Lemma 6 | replaced | `GFlow.growth` [Growth]: for `S = 1/2`, a solution of `(I_c)` with `c >= 0`, and `0 <= a <= b`: if all layers are nonzero at the time `a`, then `<M,P(W(b))>` is at least `J(W(a)) rho(b) - (c/2) rho(b)^2 + (c/2)||P(W(b))||_F^2`, with `rho` started at `a`. With `a = 0` the bound still involves the norms of the layers at the start through `rho`. In `align_uniform` [BlowUp], `growthBound_bounds` [Growth] bounds `rho(b)` in terms of `b` and one common upper bound for these norms. The lower bound for `J` in Lemma 6 is not proved |

## Section 7

Lean applies the blow-up directly to the rescaled solutions `u -> W^eps(eta u)/eta`, for small `eta`, and not first to a limit of the solutions `W^eps`. So (7.1) and (7.2) for a limit curve are not separate theorems.

| Step | Status | Lean |
|---|---|---|
| Step 1 | replaced | Inside `align_uniform` [BlowUp], with `GFlow.growth` [Growth]: a limit `Z` of rescaled solutions with `J >= vartheta > theta_M` at the start satisfies `<M,P(Z(u))> >= vartheta u^L` for `u > 0`. Lean does not prove that `J + 2t^L` is nondecreasing |
| Step 2, the rescaled curves | proved | `GFlow.rescale` [Rescale] |
| Step 2, `J' >= 0` along `(I_0)` | proved | `GFlow.ratio_le`, `GFlow.align_le` [BlowUp], in integrated form, at times from which on `<M,P> > 0` |
| Step 2, equality gives a critical tuple | proved | `critical_of_const` [BlowUp]: if a solution of `(I_0)` from `0` has `<M,P> > 0` and constant `J` at all times `u > 0`, its value at the time `1` satisfies the hypotheses of Lemma 4 |
| Step 2, the conclusion `J_* = ||M||_F` | replaced | `align_eq_of_early` [BlowUp]: a solution `Z` of `(I_0)` from `0` with `<M,P(Z(u))> >= vartheta u^L` for `u > 0` and `vartheta > theta_M` has `J(Z(1)) >= ||M||_F`. The proof blows `Z` up once more at time `0`, which gives a solution with constant `J`. The uniform form is `align_uniform` [BlowUp]: for every `e > 0` there is `kappa > 0` such that `J(Y(1)) > ||M||_F - e` for all solutions `Y` of `(I_c)`, `0 <= c < kappa`, whose layers at time `0` have norms at most `kappa` and which start with `J >= vartheta` |
| Step 3 | replaced | `GFlow.dist_le` and `GFlow.dist_line_le` [Growth]. Let `W` solve the flow, let all layers be nonzero at a time `t_0 >= 0`, and let `rho(t_0) <= ||M||_F`. Then for all `t >= t_0` the distance from `P(W(t))` to `min(1, rho(t)/||M||_F) M` is at most `(2(1 - J(W(t_0))/||M||_F))^{1/2} ||M||_F` |
| Step 4, the case of an empty family | replaced | `straight_line_uniform` [Line] is stated with quantifiers over the starts and the solutions, and not with a supremum. For `eta > ||M||_F - theta_M` no start satisfies its hypothesis, by `align_le` [Growth], so it holds trivially. Lean does not state for which `eta` the family is nonempty, and does not need it |
| Step 4, part (4) | replaced | `straight_line_uniform` [Line], with an explicit choice of `eps_0` from `align_uniform` and `GFlow.dist_line_le` instead of a contradiction. `growthBound_bounds` [Growth] and `clip_pow` [Line] compare `rho(t)` with `t^L` |
| Step 4, part (3) | proved | `followsLine_of_threshold` [Line] |
| Step 5 | proved | `threshold_lt`, `exists_open_starts` [Line]. The open set is the interior of the set of starts with `J > theta_M`, and it contains `X/2`. Where `J > theta_M`, all layers are nonzero, because `J` is `0` by convention if a layer vanishes |

## Section 8

| Step | Status | Lean |
|---|---|---|
| `theta_M^2 = s_1^2 + ... + s_{r-1}^2 > 0` | proved | `threshold_sq` [Stalling] |
| The start, its norms, `P(X)` and `J(X) = theta_M` | proved | `stallStart_eq`, `stalling_solution` [Stalling], with `diag_critical` [Explicit]. In the notation there the weight `theta_r` is `0` |
| The solution | proved | `stalling_solution` [Stalling], with `ray_flow` [Explicit] |
| `||P^eps(t) - M||_F >= s_r` | proved | `sval_le_of_entry`, `threshold_is_optimal` [Stalling] |
| The convergence in (3) fails | proved | the last part of `threshold_is_optimal` [Stalling] |

## Sections 9 and 10

These sections explain the result, report numerical tests and compare with earlier work. The rigidity statement of Section 9 is the content of Section 4 above. The numerical tests are illustrations and are not formalized. Section 9 also shows that the inner lower limit in the definition of `R`, as `eps -> 0`, is a limit. Lean does not state this. `target.md` and Lean define `R` with the lower limit, so no proof needs it. For the outer limit see `speed_ratio_is_limit` in Section 2 above.

## Facts about the flow

`target.md` states that solutions exist and need not be unique, and that the flow is steepest descent on the loss. Lemma 2a of `proof.md` proves the existence. `proof.md` does not prove the other two facts separately.

- `loss_derivative` [FlowFacts] computes the derivative of the loss when one layer moves.
- `solutions_exist` [FlowFacts] follows from `exists_gflow` [Scheme]. For convergent initial weights and positive step sizes that tend to zero, the curves that take steps in almost steepest directions have a subsequence that converges, uniformly on bounded time intervals, to a solution (`scheme_limit` [Scheme]).
- `solutions_not_unique` [FlowFacts] uses the constant curve `0` and the ray `min(t, T_*) X` of Section 3, by `exists_critical_ray` [Attained] and `ray_flow` [Explicit].

## The main theorem

`speed_limit_classification` [Main] combines `one_le_ratio` [Ratio], `ratio_le_one` [Attained], `case_of_ratio_le_one` [Converse], `followsLine_of_threshold` and `exists_open_starts` [Line].
