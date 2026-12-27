/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# When steepest descent on deep linear networks attains its speed limit

A deep linear network with `L ≥ 2` layers is a product `P(W) = W_L ⋯ W_1` of real matrices. It is fitted
to a target matrix `M ≠ 0` by steepest descent on `(1/2) ‖M - P(W)‖_F²` in continuous time, where layer `l`
moves with speed at most one in the Schatten norm with its own exponent `p_l`, `1 < p_l ≤ ∞`. The starts are
`ε` times weights with `‖W̄_l‖_{p_l} ≤ 1`, and `ε → 0`. With `S = ∑ 1/p_l`, the speed limit is the time
`T_* = ‖M‖_{1/S} ^ (1/L)`. The speed ratio `R` compares the best arrival time near `M` with `T_*`. The hidden
widths are at least the rank of `M`.

* `speed_limit_classification`: `R ≥ 1`, and `R = 1` if and only if `S = 1/2`, or all nonzero singular
  values of `M` are equal, or every `p_l` is `∞`. At `S = 1/2`, from every start whose alignment with `M`
  exceeds an explicit threshold, the product follows the straight line `min(1, t ^ L / ‖M‖_F) M`, and such
  starts contain a nonempty open set.
* `speed_limit`, `speed_limit_attained`, `speed_ratio_is_limit`: the meaning of `T_*` and of `R`.
* `straight_line_uniform`: at `S = 1/2` the convergence is uniform over all starts whose alignment exceeds
  the threshold by a fixed amount.
* `threshold_is_optimal`, `stalling_solution`: at `S = 1/2`, if `M` has rank at least two, some start exactly
  at the threshold has solutions that never come close to `M`.
* `loss_derivative`, `solutions_exist`, `solutions_not_unique`: facts about the flow itself.

In the comments the nonzero singular values are `s_1 ≥ s_2 ≥ … ≥ s_r`, `r` is the rank of `M`, and layers and
singular values are counted from `1`, unless a comment says otherwise. In Lean they are numbered from `0`: the
layer `W l` has `h (l + 1)` rows and `h l` columns, `sval M 0` is the largest singular value, and
`sval M (M.rank - 1)` is the smallest nonzero one.

The proofs in this file are placeholders.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

/-! ## Matrices -/

/-- The inner product `⟨A, B⟩ = trace (Aᵀ B)` of two real matrices of the same size. -/
def frob {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ := (Aᵀ * B).trace

/-- The singular values of `A`: the square roots of the eigenvalues of `Aᵀ A` in descending order, with
multiplicity and counted from `0`, and then zeros. The nonzero ones are those with index below the rank. -/
def sval {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues i

/-- The Schatten functional `‖A‖_p` for `0 < p ≤ ∞` applies the `ℓ^p` functional to the singular values.
For `p = ∞` it is the largest singular value, which is the operator norm. For `p = 2` it is the Frobenius norm.
For `0 < p < 1` it is a quasi-norm, and it is not a norm when both dimensions are at least two. -/
def schatten {m n : ℕ} (p : ℝ≥0∞) (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if p = ∞ then sval A 0 else (∑ i : Fin n, sval A i ^ p.toReal) ^ (1 / p.toReal)

/-- `M = U diag(s) Vᵀ` is a compact singular value decomposition with `r` positive singular values in
descending order `s 0 ≥ s 1 ≥ …`: the columns of `U` are orthonormal, and so are those of `V`. In
particular `r` is the rank of `M`. -/
def IsCompactSVD {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ Antitone s ∧ (∀ i, 0 < s i) ∧ M = U * Matrix.diagonal s * Vᵀ

/-! ## Networks and their training -/

/-- The weights of a linear network with `L` layers and widths `h 0, …, h L`. Layer `l` is a real matrix
with `h (l + 1)` rows and `h l` columns, given by its entries. -/
abbrev Layers {L : ℕ} (h : Fin (L + 1) → ℕ) : Type :=
  (l : Fin L) → Fin (h l.succ) → Fin (h l.castSucc) → ℝ

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- The product `P(W) = W_L ⋯ W_1` of all layers, the last layer on the left. -/
def net (W : Layers h) : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ :=
  Fin.induction (motive := fun k => Matrix (Fin (h k)) (Fin (h 0)) ℝ) 1
    (fun l Q => Matrix.of (W l) * Q) (Fin.last L)

/-- The square loss `(1/2) ‖M - P(W)‖_F²`. -/
def loss (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) : ℝ :=
  schatten 2 (M - net W) ^ 2 / 2

/-- `⟨R, P(W with layer l replaced by X)⟩`. It is linear in `X`, and equal to `⟨G, X⟩` for the matrix
`G = (W_L ⋯ W_{l+1})ᵀ R (W_{l-1} ⋯ W_1)ᵀ`, where layers are counted from `1`. For `R = M - P(W)` this `G` is
the matrix `G_l`, the negative gradient of the square loss in layer `l`. -/
def layerPairing (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L)
    (X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) : ℝ :=
  frob R (net (Function.update W l X))

/-- `X` is a steepest direction in layer `l` for the exponent `p` of that layer: it maximises `⟨G, X⟩`, with
`G` as in `layerPairing`, over the unit ball `‖X‖_p ≤ 1`. If `G = 0`, every `X` in the ball is one. -/
def IsSteepest (p : ℝ≥0∞) (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L)
    (X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) : Prop :=
  schatten p (Matrix.of X) ≤ 1 ∧
    ∀ Y : Fin (h l.succ) → Fin (h l.castSucc) → ℝ, schatten p (Matrix.of Y) ≤ 1 →
      layerPairing R W l Y ≤ layerPairing R W l X

/-- `W` is absolutely continuous on every interval `[0, T]`, so it is differentiable at almost every time
`t ≥ 0` and the integral of its derivative. All curves of weights are functions on the real line, but
their values at negative times play no part. -/
def IsPath (W : ℝ → Layers h) : Prop :=
  ∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval W 0 T

/-- The entrywise derivative `dW/dt` at time `t`. An entry without a derivative at `t` gets the value `0`; for
the curves of `IsPath` this happens only on a set of times `t ≥ 0` of measure zero. -/
def velocity (W : ℝ → Layers h) (t : ℝ) : Layers h :=
  fun l i j => deriv (fun τ => W τ l i j) t

/-- At almost every time `t ≥ 0` every layer `l` moves with speed at most one in the Schatten norm with the
exponent `p l`. -/
def HasUnitSpeed (p : Fin L → ℝ≥0∞) (W : ℝ → Layers h) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ l, schatten (p l) (Matrix.of (velocity W t l)) ≤ 1

/-- `W` is a solution on `[0, ∞)` of layerwise steepest descent on the square loss, with the Schatten exponent
`p l` in layer `l`: it is absolutely continuous, and at almost every time the velocity of every layer is a
steepest direction for the negative gradient. A start may have several solutions. -/
def Flow (p : Fin L → ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : ℝ → Layers h) : Prop :=
  IsPath W ∧ ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ l,
    IsSteepest (p l) (M - net (W t)) (W t) l (velocity W t l)

/-! ## The speed limit -/

/-- `S = 1/p_1 + ⋯ + 1/p_L`, where `1/∞ = 0`. -/
def recipSum (p : Fin L → ℝ≥0∞) : ℝ≥0∞ := ∑ l, (p l)⁻¹

/-- `W̄` is a start: `‖W̄_l‖_{p_l} ≤ 1` for every layer `l`. The flow is started at `ε W̄` with `ε > 0`. -/
def UnitStart (p : Fin L → ℝ≥0∞) (Wbar : Layers h) : Prop :=
  ∀ l, schatten (p l) (Matrix.of (Wbar l)) ≤ 1

/-- The speed limit `T_* = ‖M‖_{1/S} ^ (1/L)`, where `1/S = ∞` if `S = 0`. -/
def speedLimit (p : Fin L → ℝ≥0∞) {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  schatten (recipSum p)⁻¹ M ^ (1 / (L : ℝ))

/-- The arrival time `τ(ε, δ)`: the infimum of the times `t ≥ 0` with `‖M - P(W(t))‖_F ≤ δ ‖M‖_F`, over all
starts `W̄` and all solutions `W` of the flow with `W(0) = ε W̄`. It is `∞` if there is no such time. -/
def arrivalTime (p : Fin L → ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (ε δ : ℝ) : ℝ≥0∞ :=
  ⨅ (Wbar : Layers h) (_ : UnitStart p Wbar) (W : ℝ → Layers h) (_ : Flow p M W ∧ W 0 = ε • Wbar) (t : ℝ≥0)
    (_ : schatten 2 (M - net (W t)) ≤ δ * schatten 2 M), (t : ℝ≥0∞)

/-- The speed ratio `R`: the lower limit as `δ → 0+` of the lower limit as `ε → 0+` of `τ(ε, δ) / T_*`. The
outer lower limit is a limit (`speed_ratio_is_limit`). The speed limit is attained if `R = 1`. -/
def speedRatio (p : Fin L → ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) : ℝ≥0∞ :=
  liminf (fun δ : ℝ => liminf (fun ε : ℝ =>
    arrivalTime p M ε δ / ENNReal.ofReal (speedLimit p M)) (𝓝[>] 0)) (𝓝[>] 0)

/-! ## The straight line and the alignment -/

/-- The Frobenius distance at time `t` between the product `P(W(t))` and the point
`min(1, t ^ L / ‖M‖_F) M` of the straight line from `0` to `M`. -/
def lineDist (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : ℝ → Layers h) (t : ℝ) : ℝ :=
  schatten 2 (net (W t) - min 1 (t ^ L / schatten 2 M) • M)

/-- From the start `W̄` the product follows the straight line: `sup_{t ≥ 0}` of `lineDist` tends to `0` as
`ε → 0+`, uniformly over all solutions of the flow from `ε W̄`. This is the same as convergence for every
choice of one solution for each `ε`. -/
def FollowsLine (p : Fin L → ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (Wbar : Layers h) :
    Prop :=
  ∀ η > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ W : ℝ → Layers h,
    Flow p M W → W 0 = ε • Wbar → ∀ t : ℝ, 0 ≤ t → lineDist M W t ≤ η

/-- The alignment functional `J(W) = ⟨M, P(W)⟩ / ∏_l ‖W_l‖_{p_l}`. It is meant for weights with all layers
nonzero; otherwise the quotient is `0` by convention. -/
def align (p : Fin L → ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) : ℝ :=
  frob M (net W) / ∏ l, schatten (p l) (Matrix.of (W l))

/-- The threshold `θ_M = (‖M‖_F² - s_r²) ^ (1/2)`, where `s_r` is the smallest nonzero singular value of
`M ≠ 0`. It is `0` if `M` has rank one. Since `θ_M ≥ 0`, weights with `J(W) > θ_M` have only nonzero layers. -/
def threshold {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  √(schatten 2 M ^ 2 - sval M (M.rank - 1) ^ 2)

/-! ## Weights with prescribed singular vectors -/

/-- The weights `W_l = Q_l diag(w_l) Q_{l-1}ᵀ`, with one matrix `Q_j` with `h j` rows and `k`
columns for every `j = 0, …, L`, and one vector `w_l` of length `k` for every layer. -/
def diagLayers {k : ℕ} (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) (w : Fin L → Fin k → ℝ) :
    Layers h :=
  fun l i j => (Q l.succ * Matrix.diagonal (w l) * (Q l.castSucc)ᵀ) i j

/-- The matrices `Q_0, …, Q_L` have orthonormal columns, `Q_0 = V` and `Q_L = U`. For a compact singular
value decomposition `M = U diag(s) Vᵀ`, the columns `f^l_1, …, f^l_r` of `Q_l` are then orthonormal vectors
with `f^0_i = v_i` and `f^L_i = u_i`. -/
def IsAlignedFrame {r : ℕ} (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) : Prop :=
  (∀ j, (Q j)ᵀ * Q j = 1) ∧ Q 0 = V ∧ Q (Fin.last L) = U

/-- The start `W̄_l = ∑_{i ≤ r-1} (s_i / θ) ^ (2/p_l) f^l_i (f^{l-1}_i)ᵀ`, where `f^l_i` is the `i`-th column of
`Q_l` and `2/∞ = 0`. The last of the `r` directions is left out. It is used with `θ = θ_M`. -/
def stallStart {r : ℕ} (p : Fin L → ℝ≥0∞) (θ : ℝ) (s : Fin r → ℝ)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) : Layers h :=
  diagLayers Q fun l i => if (i : ℕ) + 1 = r then 0 else (s i / θ) ^ (2 * (p l)⁻¹.toReal)

/-! ## The classification -/

/-- **Main theorem.** Let `L ≥ 2`, `M ≠ 0`, let all hidden widths be at least the rank of `M`, and let
`1 < p_l ≤ ∞` for every layer. Put `S = ∑ 1/p_l`.
1. The speed ratio `R` is at least `1`.
2. `R = 1` if and only if `S = 1/2`, or all nonzero singular values of `M` are equal, or every `p_l` is `∞`
   (that is, `S = 0`). With part 1, `R > 1` in every other case.
3. If `S = 1/2`, then from every start `W̄` with `J(W̄) > θ_M` the product follows the straight line
   `min(1, t ^ L / ‖M‖_F) M`, whichever solutions are chosen. The set of these starts contains a nonempty
   open set of weights. -/
theorem speed_limit_classification {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0)
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) (p : Fin L → ℝ≥0∞) (hp : ∀ l, 1 < p l) :
    1 ≤ speedRatio p M ∧
    (speedRatio p M = 1 ↔ recipSum p = 1 / 2 ∨
      (∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j) ∨ ∀ l, p l = ∞) ∧
    (recipSum p = 1 / 2 →
      (∀ Wbar : Layers h, UnitStart p Wbar → threshold M < align p M Wbar → FollowsLine p M Wbar) ∧
      ∃ O : Set (Layers h), IsOpen O ∧ O.Nonempty ∧
        ∀ Wbar ∈ O, UnitStart p Wbar ∧ threshold M < align p M Wbar) := by
  sorry

/-! ## The speed limit and the speed ratio -/

/-- **The outer limit in the speed ratio.** For every `M` and all exponents, the lower limit as `ε → 0+` of
`τ(ε, δ) / T_*` tends to `R` as `δ → 0+`. -/
theorem speed_ratio_is_limit {L : ℕ} {h : Fin (L + 1) → ℕ} (p : Fin L → ℝ≥0∞)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) :
    Tendsto (fun δ : ℝ => liminf (fun ε : ℝ =>
      arrivalTime p M ε δ / ENNReal.ofReal (speedLimit p M)) (𝓝[>] 0)) (𝓝[>] 0) (𝓝 (speedRatio p M)) := by
  sorry

/-- **`T_*` is the fastest conceivable time.** Let `L ≥ 2`, `M ≠ 0`, let all hidden widths be at least the rank
of `M`, and let `1 < p_l ≤ ∞` for every layer. Only the speed of the layers is restricted here; the paths need
not solve the flow.
1. If `‖W_l(0)‖_{p_l} ≤ ε` for every `l` and every layer moves with speed at most one in its norm, then
   `‖P(W(t))‖_{1/S} ≤ (ε + t) ^ L` for all `t ≥ 0`.
2. For `0 ≤ ε ≤ T_*`, the least time at which such a path can be at `M` is exactly `T_* - ε`. -/
theorem speed_limit {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0)
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) (p : Fin L → ℝ≥0∞) (hp : ∀ l, 1 < p l) :
    (∀ (ε : ℝ) (W : ℝ → Layers h), IsPath W → HasUnitSpeed p W →
      (∀ l, schatten (p l) (Matrix.of (W 0 l)) ≤ ε) →
        ∀ t : ℝ, 0 ≤ t → schatten (recipSum p)⁻¹ (net (W t)) ≤ (ε + t) ^ L) ∧
    (∀ ε ∈ Icc 0 (speedLimit p M), IsLeast {T : ℝ | 0 ≤ T ∧ ∃ W : ℝ → Layers h, IsPath W ∧
      HasUnitSpeed p W ∧ (∀ l, schatten (p l) (Matrix.of (W 0 l)) ≤ ε) ∧ net (W T) = M}
        (speedLimit p M - ε)) := by
  sorry

/-- **Steepest descent that attains the limit.** Let `L ≥ 2`, `M ≠ 0`, let all hidden widths be at least the
rank of `M`, and let `1 < p_l ≤ ∞` for every layer. If `S = 1/2`, or all nonzero singular values of `M` are
equal, or every `p_l` is `∞`, then for `ε ≥ 0` with `ε ^ L < s_r` some solution of the flow from `ε` times
a start is exactly at `M` at the time `T_* - ε`. -/
theorem speed_limit_attained {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0)
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) (p : Fin L → ℝ≥0∞) (hp : ∀ l, 1 < p l)
    (hcase : recipSum p = 1 / 2 ∨
      (∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j) ∨ ∀ l, p l = ∞)
    (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ^ L < sval M (M.rank - 1)) :
    ∃ (Wbar : Layers h) (W : ℝ → Layers h), UnitStart p Wbar ∧ Flow p M W ∧ W 0 = ε • Wbar ∧
      0 ≤ speedLimit p M - ε ∧ net (W (speedLimit p M - ε)) = M := by
  sorry

/-! ## The straight line at `S = 1/2` -/

/-- **Uniformity.** Let `L ≥ 2`, `M ≠ 0`, let all hidden widths be at least the rank of `M`, let
`1 < p_l ≤ ∞` for every layer, and let `S = 1/2`. For every `η > 0`, the distance between the product and the
straight line tends to `0` as `ε → 0+`, uniformly in `t ≥ 0`, over all starts `W̄` with `J(W̄) ≥ θ_M + η`, and
over all solutions from `ε W̄`. The bound `ε₀` depends on `η` and `γ` but not on the norms of the layers of
`W̄`. -/
theorem straight_line_uniform {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0)
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) (p : Fin L → ℝ≥0∞) (hp : ∀ l, 1 < p l)
    (hS : recipSum p = 1 / 2) (η : ℝ) (hη : 0 < η) :
    ∀ γ > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ Wbar : Layers h, UnitStart p Wbar →
      threshold M + η ≤ align p M Wbar → ∀ W : ℝ → Layers h, Flow p M W → W 0 = ε • Wbar →
        ∀ t : ℝ, 0 ≤ t → lineDist M W t ≤ γ := by
  sorry

/-- **The threshold is optimal.** Let `L ≥ 2`, let `M` have rank `r ≥ 2`, let all hidden widths be at least `r`,
let `1 < p_l ≤ ∞` for every layer, and let `S = 1/2`. Then there is a start `W̄` with `J(W̄) = θ_M` such that
for every `0 < ε < θ_M ^ (1/L)` some solution from `ε W̄` satisfies `‖P(W(t)) - M‖_F ≥ s_r` for all `t ≥ 0`. In
particular the product does not follow the straight line from `W̄`, so the strict inequality `J(W̄) > θ_M` in
`speed_limit_classification` cannot be replaced by `J(W̄) ≥ θ_M`. -/
theorem threshold_is_optimal {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hr : 2 ≤ M.rank)
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) (p : Fin L → ℝ≥0∞) (hp : ∀ l, 1 < p l)
    (hS : recipSum p = 1 / 2) :
    ∃ Wbar : Layers h, UnitStart p Wbar ∧ align p M Wbar = threshold M ∧
      (∀ ε ∈ Ioo 0 (threshold M ^ (1 / (L : ℝ))), ∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = ε • Wbar ∧
        ∀ t : ℝ, 0 ≤ t → sval M (M.rank - 1) ≤ schatten 2 (net (W t) - M)) ∧
      ¬ FollowsLine p M Wbar := by
  sorry

/-- **The solution that stalls, in explicit form.** Let `L ≥ 2`, let `M = U diag(s) Vᵀ` be a compact singular
value decomposition with `r ≥ 2` singular values, let `Q_0 = V, Q_1, …, Q_L = U` have orthonormal columns, let
`1 < p_l ≤ ∞` for every layer, and let `S = 1/2`. Let `W̄` be the weights `stallStart` with `θ = θ_M`. Every layer
of `W̄` has norm `1`, and `J(W̄) = θ_M`. For `0 < ε < θ_M ^ (1/L)` the curve
`W(t) = min(ε + t, θ_M ^ (1/L)) W̄` is a solution from `ε W̄`. Its product is
`(min(ε + t, θ_M ^ (1/L)) ^ L / θ_M) ∑_{i ≤ r-1} s_i u_i v_iᵀ`, so it equals `∑_{i ≤ r-1} s_i u_i v_iᵀ` from the time
`θ_M ^ (1/L) - ε` on, and the direction `u_r v_rᵀ` never appears. -/
theorem stalling_solution {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ} {r : ℕ} (hr : 2 ≤ r)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
    (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (hsvd : IsCompactSVD M U s V)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (hQ : IsAlignedFrame U V Q)
    (p : Fin L → ℝ≥0∞) (hp : ∀ l, 1 < p l) (hS : recipSum p = 1 / 2) :
    (∀ l, schatten (p l) (Matrix.of (stallStart p (threshold M) s Q l)) = 1) ∧
    align p M (stallStart p (threshold M) s Q) = threshold M ∧
    ∀ ε ∈ Ioo 0 (threshold M ^ (1 / (L : ℝ))),
      Flow p M (fun t => min (ε + t) (threshold M ^ (1 / (L : ℝ))) • stallStart p (threshold M) s Q) ∧
      ∀ t : ℝ, 0 ≤ t →
        net (min (ε + t) (threshold M ^ (1 / (L : ℝ))) • stallStart p (threshold M) s Q) =
          (min (ε + t) (threshold M ^ (1 / (L : ℝ))) ^ L / threshold M) •
            (U * Matrix.diagonal (fun i : Fin r => if (i : ℕ) + 1 = r then 0 else s i) * Vᵀ) := by
  sorry

/-! ## The flow -/

/-- **The pairing in the flow is the descent rate of the square loss.** If layer `l` moves from `W_l` in the
direction `X`, the derivative of `(1/2) ‖M - P(W)‖_F²` is `-⟨G_l, X⟩`, with `G_l` as in `layerPairing` for
`R = M - P(W)`. So the maximisers in `Flow` are the directions of steepest descent of the loss. -/
theorem loss_derivative {L : ℕ} {h : Fin (L + 1) → ℕ} (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (W : Layers h) (l : Fin L) (X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) :
    HasDerivAt (fun τ : ℝ => loss M (Function.update W l (W l + τ • X)))
      (-layerPairing (M - net W) W l X) 0 := by
  sorry

/-- **Solutions exist.** Let `L ≥ 2` and `1 < p_l ≤ ∞` for every layer. For all widths and every `M`, the flow
has a solution on `[0, ∞)` from all weights. -/
theorem solutions_exist {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (p : Fin L → ℝ≥0∞) (hp : ∀ l, 1 < p l) :
    ∀ W₀ : Layers h, ∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = W₀ := by
  sorry

/-- **Solutions need not be unique.** Let `L ≥ 2`, `M ≠ 0`, let all hidden widths be at least the rank of `M`, let
`1 < p_l ≤ ∞` for every layer, and let `S = 1/2`. From zero weights one solution of the flow stays at zero, and
another one is at `M` at the time `T_*`. -/
theorem solutions_not_unique {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0)
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) (p : Fin L → ℝ≥0∞) (hp : ∀ l, 1 < p l)
    (hS : recipSum p = 1 / 2) :
    Flow p M (fun _ => (0 : Layers h)) ∧
      ∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = 0 ∧ net (W (speedLimit p M)) = M := by
  sorry

end SteepestDescentDeepLinearNetworksAttainsSpeed
