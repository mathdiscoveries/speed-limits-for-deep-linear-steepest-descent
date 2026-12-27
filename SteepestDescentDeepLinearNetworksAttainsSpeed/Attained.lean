/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Ratio

/-!
# The cases in which the speed limit is attained

Section 3 of the written proof, for `L ≥ 2`, `M ≠ 0`, `1 < p_l ≤ ∞` and hidden widths at least the rank of `M`. If
`∑ 1/p_l = 1/2`, or all nonzero singular values of `M` are equal, or every `p_l` is `∞`, then explicit solutions
from `ε` times a start are at `M` at the time `T_* - ε`, for `ε ≥ 0` with `ε ^ L < s_r`, and so `R ≤ 1`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {k r : ℕ}

theorem grad_zero (W : Layers h) (l : Fin L) : grad (0 : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) W l = 0 := by
  rw [grad, Matrix.mul_zero, Matrix.zero_mul]

theorem speedLimit_half {p : Fin L → ℝ≥0∞} (hS : recipSum p = 1 / 2) {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    speedLimit p M = schatten 2 M ^ (1 / (L : ℝ)) := by rw [speedLimit, invS_half hS]

/-- For `S > 0`, if `S = 1/2` or all nonzero singular values of `M` are equal, there is a critical tuple on the ray
to `M`. -/
theorem exists_critical_ray (hL : 2 ≤ L) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p ≠ 0)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0)
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k)
    (hcase : recipSum p = 1 / 2 ∨ ∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j) :
    ∃ V : Layers h, IsCritical p M V ∧ speedLimit p M ^ L • net V = M := by
  have hL0 : 0 < L := by omega
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  obtain ⟨Q, hQ, hMQ⟩ := exists_target_frame hL0 hw
  rw [speedLimit_pow hL0]
  obtain ⟨h1, h2, h3⟩ := theta_spec hp0 hS hM
  have hN : 0 < schatten (recipSum p)⁻¹ M := schatten_pos (invS_ne_zero hp0) hM
  have hθeq : ∀ i j : Fin (svdK M), sval M i = sval M j →
      (sval M i / schatten (recipSum p)⁻¹ M) ^ (1 / ∑ l, rcp (p l)) =
        (sval M j / schatten (recipSum p)⁻¹ M) ^ (1 / ∑ l, rcp (p l)) := fun i j hij => by rw [hij]
  set θ : Fin (svdK M) → ℝ := fun i => (sval M i / schatten (recipSum p)⁻¹ M) ^ (1 / ∑ l, rcp (p l))
  obtain ⟨c, hc, hcs⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i : Fin (svdK M), sval M i = c * θ i ^ (1 - ∑ l, rcp (p l)) := by
    rcases hcase with hS | heq
    · refine ⟨_, hN, fun i => ?_⟩
      rw [← h3 i, sum_rcp_half hp hS]; norm_num
    · have hr := svdK_pos_of_ne hM
      have hpos := fun i : Fin (svdK M) => svdK_pos M i.2
      refine ⟨sval M (⟨0, hr⟩ : Fin (svdK M)) / θ ⟨0, hr⟩ ^ (1 - ∑ l, rcp (p l)),
        div_pos (hpos _) (Real.rpow_pos_of_pos (h1 _) _), fun i => ?_⟩
      have h4 := heq i (⟨0, hr⟩ : Fin (svdK M)) (hpos i).ne' (hpos ⟨0, hr⟩).ne'
      have h5 : θ i = θ ⟨0, hr⟩ := hθeq _ _ h4
      rw [h5, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (h1 _) _).ne', h4]
  refine ⟨diagLayers Q (wt p θ), (diag_critical hL hp hQ (fun i => (h1 i).le) h2 hc fun i _ => hcs i).1, ?_⟩
  rw [net_diag hL0 hQ.1, ← dec_smul]
  conv_rhs => rw [hMQ]
  congr 1
  ext i
  rw [prod_wt hL0 p (fun i => (h1 i).le), ite_eq_right (h1 i).ne', h3]

theorem IsCritical.unitStart {p : Fin L → ℝ≥0∞} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {V : Layers h}
    (hV : IsCritical p M V) : UnitStart p V := fun l => (hV.2 l).1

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
  have hL0 : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  have hT := speedLimit_pos hp0 hM
  have hεT : ε ≤ speedLimit p M := by
    refine ((pow_le_pow_iff_left₀ hε hT.le hL0.ne').1 ?_)
    rw [speedLimit_pow hL0]
    exact hε'.le.trans (sval_le_schatten (invS_ne_zero hp0) M _)
  by_cases hS : recipSum p = 0
  · have hpt := recipSum_eq_zero.1 hS
    obtain ⟨Q, hQ, hMQ⟩ := exists_target_frame hL0 hw
    have hpos := fun i : Fin (svdK M) => svdK_pos M i.2
    set b : Fin (svdK M) → ℝ := fun i => sval M i ^ (1 / (L : ℝ)) with hbd
    have hb : ∀ i, 0 < b i := fun i => Real.rpow_pos_of_pos (hpos i) _
    have hbL : ∀ i, b i ^ L = sval M i := fun i => by
      rw [hbd]; simp only
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos i).le, one_div_mul_cancel hLr.ne', Real.rpow_one]
    have hbT : ∀ i, b i ≤ speedLimit p M := fun i => by
      rw [speedLimit, hS, ENNReal.inv_zero, schatten_top]
      exact Real.rpow_le_rpow (hpos i).le (sval_antitone _ (Nat.zero_le _)) (by positivity)
    have hεb : ∀ i, ε ≤ b i := fun i => by
      refine (pow_le_pow_iff_left₀ hε (hb i).le hL0.ne').1 ?_
      rw [hbL]
      refine hε'.le.trans (sval_antitone _ ?_)
      rw [(isCompactSVD_svd M).rank_eq]; omega
    refine ⟨diagLayers Q fun _ _ => 1, _, fun l => ?_, top_flow hL hpt hQ hb hbL hε, ?_, sub_nonneg.2 hεT, ?_⟩
    · change schatten (p l) (lay (diagLayers Q fun _ _ => 1) l) ≤ 1
      rw [lay_diagLayers, hpt, schatten_top, sval_zero_dec_le (hQ.1 _) (hQ.1 _) (fun _ => zero_le_one) zero_le_one]
      exact fun _ => le_rfl
    · have h1 := (diagLin Q).map_smul ε fun _ _ => 1
      rw [diagLin_apply, diagLin_apply] at h1
      rw [← h1]
      congr 1
      funext l i
      simp only [add_zero, Pi.smul_apply, smul_eq_mul, mul_one]
      exact min_eq_left (hεb i)
    · rw [net_diag hL0 hQ.1]
      conv_rhs => rw [hMQ]
      congr 1
      ext i
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, add_sub_cancel, min_eq_right (hbT i), hbL]
  · obtain ⟨V, hV, hnet⟩ := exists_critical_ray hL hp hS hM hw (by
      rcases hcase with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · exact absurd (recipSum_eq_zero.2 h1) hS)
    refine ⟨V, _, hV.unitStart, ray_flow hL hp hV hT (fun l => by rw [hnet, sub_self, grad_zero]) hε, ?_,
      sub_nonneg.2 hεT, ?_⟩
    · simp only [add_zero, min_eq_left hεT]
    · simp only [add_sub_cancel, min_self]
      rw [net_smul, hnet]

/-- Section 3 of the written proof: `R ≤ 1` in the three cases. -/
theorem ratio_le_one (hL : 2 ≤ L) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0)
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k)
    (hcase : recipSum p = 1 / 2 ∨
      (∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j) ∨ ∀ l, p l = ∞) : speedRatio p M ≤ 1 := by
  have hL0 : 0 < L := by omega
  have hr : 0 < sval M (M.rank - 1) := by
    have := svdK_pos_of_ne hM
    rw [(isCompactSVD_svd M).rank_eq]; exact svdK_pos M (by omega)
  refine ratio_le ⟨min 1 (sval M (M.rank - 1)), lt_min one_pos hr, fun ε hε => ?_⟩
  have h1 : ε ^ L < sval M (M.rank - 1) :=
    ((pow_le_of_le_one hε.1.le (hε.2.le.trans (min_le_left _ _)) hL0.ne')).trans_lt (hε.2.trans_le (min_le_right _ _))
  obtain ⟨Wbar, W, h2, h3, h4, h5, h6⟩ := speed_limit_attained hL M hM hw p hp hcase ε hε.1.le h1
  exact ⟨Wbar, W, h2, h3, h4, _, h5, sub_le_self _ hε.1.le, h6⟩

end SteepestDescentDeepLinearNetworksAttainsSpeed
