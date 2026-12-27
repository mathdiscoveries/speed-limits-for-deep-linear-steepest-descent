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
# Definitions

The objects of `Challenge.lean`: Schatten norms, products of layers, layerwise steepest descent with one
Schatten exponent for every layer, the speed limit and the speed ratio, the alignment functional and its
threshold, and the weights used at the threshold.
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

end SteepestDescentDeepLinearNetworksAttainsSpeed
