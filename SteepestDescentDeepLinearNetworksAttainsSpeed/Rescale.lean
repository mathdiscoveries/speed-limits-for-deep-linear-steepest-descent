/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Scheme

/-!
# Rescaled solutions

Homogeneity of the product and of the gradients. For `L ≥ 1`, `1 < p ≤ ∞` and `a > 0`, the curve `u
↦ W(a u) / a` of a solution `W` is a solution, with the parameter `c a ^ L` instead of `c` in the
potential.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

theorem pre_smul (a : ℝ) (W : Layers h) (k : Fin (L + 1)) : pre (a • W) k = a ^ (k : ℕ) • pre W k := by
  induction k using Fin.induction with
  | zero => simp
  | succ l ih =>
    have h1 : lay (a • W) l = a • lay W l := rfl
    rw [pre_succ, pre_succ, ih, h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fin.val_succ, pow_succ',
      Fin.val_castSucc]

theorem suf_smul (a : ℝ) (W : Layers h) (k : Fin (L + 1)) : suf (a • W) k = a ^ (L - (k : ℕ)) • suf W k := by
  induction k using Fin.reverseInduction with
  | last => simp
  | cast l ih =>
    have h1 : lay (a • W) l = a • lay W l := rfl
    have h2 : L - (l.castSucc : ℕ) = (L - (l.succ : ℕ)) + 1 := by
      have := l.2
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [suf_castSucc, suf_castSucc, ih, h1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2, pow_succ]

theorem net_smul (a : ℝ) (W : Layers h) : net (a • W) = a ^ L • net W := by
  rw [net_eq_pre, net_eq_pre, pre_smul, Fin.val_last]

theorem grad_smul (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (a : ℝ) (W : Layers h) (l : Fin L) :
    grad R (a • W) l = a ^ (L - 1) • grad R W l := by
  have h2 : (L - (l.succ : ℕ)) + (l.castSucc : ℕ) = L - 1 := by
    have := l.2
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  rw [grad, grad, pre_smul, suf_smul, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, h2]

theorem grad_res_smul (c : ℝ) (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L) :
    grad (c • R) W l = c • grad R W l := by
  rw [grad, grad, Matrix.mul_smul, Matrix.smul_mul]

theorem res_smul (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) {a : ℝ} (ha : a ≠ 0) (W : Layers h) :
    res M (c * a ^ L) (a⁻¹ • W) = res M c W := by
  rw [res, res, net_smul, smul_smul, mul_assoc, ← mul_pow, mul_inv_cancel₀ ha, one_pow, mul_one]

theorem rate_smul {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) {a : ℝ}
    (ha : 0 < a) (W : Layers h) : rate p M (c * a ^ L) (a⁻¹ • W) = a⁻¹ ^ (L - 1) * rate p M c W := by
  rw [rate, rate, Finset.mul_sum, res_smul M c ha.ne']
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [grad_smul, dnorm_smul (hp _) (by positivity)]

theorem pot_smul (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) {a : ℝ}
    (ha : 0 < a) (W : Layers h) : pot M (c * a ^ L) (a⁻¹ • W) = a⁻¹ ^ L * pot M c W := by
  rw [pot, pot, net_smul, frob_smul_right, frob_smul_left, frob_smul_right]
  have h1 : a ^ L * a⁻¹ ^ L = 1 := by rw [← mul_pow, mul_inv_cancel₀ ha.ne', one_pow]
  linear_combination (-(c / 2) * a⁻¹ ^ L * frob (net W) (net W)) * h1

/-- The blow-up in Step 2 of Section 7 of the written proof. -/
theorem GFlow.rescale (hL : 0 < L) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {c : ℝ} {W : ℝ → Layers h} (hW : GFlow p M c W) {a : ℝ} (ha : 0 < a) :
    GFlow p M (c * a ^ L) fun u => a⁻¹ • W (a * u) := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  have hE := hW.energy hp
  refine Energy.gflow hp ⟨fun s t hs hst l => ?_, fun t ht => ?_⟩
  · have h1 : lay (a⁻¹ • W (a * t)) l - lay (a⁻¹ • W (a * s)) l = a⁻¹ • (lay (W (a * t)) l - lay (W (a * s)) l) := by
      rw [smul_sub]; rfl
    rw [h1, schatten_smul (hp0 _) (inv_nonneg.2 ha.le), inv_mul_le_iff₀ ha, mul_sub]
    exact hE.1 (a * s) (a * t) (mul_nonneg ha.le hs) (mul_le_mul_of_nonneg_left hst ha.le) l
  · simp only [rate_smul hp M c ha, pot_smul M c ha, mul_zero]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun s => rate p M c (W s)) ha.ne',
      mul_zero, smul_eq_mul, ← mul_assoc, ← mul_sub, ← pow_succ, Nat.sub_add_cancel hL]
    exact mul_le_mul_of_nonneg_left (hE.2 (a * t) (mul_nonneg ha.le ht)) (by positivity)

end SteepestDescentDeepLinearNetworksAttainsSpeed
