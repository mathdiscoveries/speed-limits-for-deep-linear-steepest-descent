/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Attained
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Facts about the flow

For all widths and every target: the pairing in the flow is the rate of descent of the square loss, and for `L ≥ 2` and
`1 < p_l ≤ ∞` the flow has a solution from all weights. If moreover `M ≠ 0`, `∑ 1/p_l = 1/2` and the hidden widths are at
least the rank of `M`, two solutions start at zero weights.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

set_option linter.unusedVariables false

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- **The pairing in the flow is the descent rate of the square loss.** If layer `l` moves from `W_l` in the
direction `X`, the derivative of `(1/2) ‖M - P(W)‖_F²` is `-⟨G_l, X⟩`, with `G_l` as in `layerPairing` for
`R = M - P(W)`. So the maximisers in `Flow` are the directions of steepest descent of the loss. -/
theorem loss_derivative {L : ℕ} {h : Fin (L + 1) → ℕ} (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (W : Layers h) (l : Fin L) (X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) :
    HasDerivAt (fun τ : ℝ => loss M (Function.update W l (W l + τ • X)))
      (-layerPairing (M - net W) W l X) 0 := by
  have h1 : ∀ τ : ℝ, loss M (Function.update W l (W l + τ • X)) =
      frob (M - net W) (M - net W) / 2 - τ * layerPairing (M - net W) W l X +
        τ ^ 2 * (frob (net (Function.update W l X)) (net (Function.update W l X)) / 2) := fun τ => by
    have h2 : net (Function.update W l (W l + τ • X)) = net W + τ • net (Function.update W l X) := by
      have h3 := net_update W l (W l)
      rw [Function.update_eq_self] at h3
      rw [net_update, net_update, h3]
      have h4 : Matrix.of (W l + τ • X) = Matrix.of (W l) + τ • Matrix.of X := rfl
      rw [h4, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [loss, h2, ← frob_self_eq_sq, ← sub_sub, frob_sub_self, frob_smul_right, frob_smul_right, frob_smul_left,
      layerPairing]
    ring
  rw [funext h1]
  have h5 : HasDerivAt (fun τ : ℝ => frob (M - net W) (M - net W) / 2 - τ * layerPairing (M - net W) W l X +
      τ ^ 2 * (frob (net (Function.update W l X)) (net (Function.update W l X)) / 2))
      (0 - 1 * layerPairing (M - net W) W l X +
        (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1)) * (frob (net (Function.update W l X)) (net (Function.update W l X)) / 2)) 0 :=
    ((hasDerivAt_const _ _).sub ((hasDerivAt_id _).mul_const _)).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)
  refine h5.congr_deriv ?_
  simp

/-- **Solutions exist.** Let `L ≥ 2` and `1 < p_l ≤ ∞` for every layer. For all widths and every `M`, the flow
has a solution on `[0, ∞)` from all weights. -/
theorem solutions_exist {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (p : Fin L → ℝ≥0∞) (hp : ∀ l, 1 < p l) :
    ∀ W₀ : Layers h, ∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = W₀ := by
  intro W₀
  obtain ⟨W, h1, h2⟩ := exists_gflow hp M 1 W₀
  exact ⟨W, flow_iff_gflow.2 h1, h2⟩

/-- **Solutions need not be unique.** Let `L ≥ 2`, `M ≠ 0`, let all hidden widths be at least the rank of `M`, let
`1 < p_l ≤ ∞` for every layer, and let `S = 1/2`. From zero weights one solution of the flow stays at zero, and
another one is at `M` at the time `T_*`. -/
theorem solutions_not_unique {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0)
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) (p : Fin L → ℝ≥0∞) (hp : ∀ l, 1 < p l)
    (hS : recipSum p = 1 / 2) :
    Flow p M (fun _ => (0 : Layers h)) ∧
      ∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = 0 ∧ net (W (speedLimit p M)) = M := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  have hT := speedLimit_pos hp0 hM
  constructor
  · have h1 : IsPath fun _ : ℝ => (0 : Layers h) := isPath_of_lipschitz (K := 0) (LipschitzWith.const _)
    refine ⟨h1, Eventually.of_forall fun t l => ?_⟩
    have h2 : velocity (fun _ : ℝ => (0 : Layers h)) t l = 0 := by
      funext i j
      exact deriv_const _ _
    rw [h2]
    have h3 : grad (M - net (0 : Layers h)) (0 : Layers h) l = 0 := by
      have h4 := grad_smul (M - net (0 : Layers h)) 0 (0 : Layers h) l
      rwa [zero_smul, zero_pow (by omega), zero_smul] at h4
    refine (isSteepest_iff _ _ _ _ _).2 ⟨?_, fun Y _ => ?_⟩
    · change schatten (p l) (0 : Matrix _ _ ℝ) ≤ 1
      rw [schatten_zero (hp0 l)]; exact zero_le_one
    · rw [h3, frob_zero_left, frob_zero_left]
  · obtain ⟨V, hV, hnet⟩ := exists_critical_ray hL hp (half_ne_zero hS) hM hw (Or.inl hS)
    refine ⟨_, ray_flow hL hp hV hT (fun l => by rw [hnet, sub_self, grad_zero]) le_rfl, ?_, ?_⟩
    · simp only [add_zero, min_eq_left hT.le, zero_smul]
    · simp only [zero_add, min_self]
      rw [net_smul, hnet]

end SteepestDescentDeepLinearNetworksAttainsSpeed
