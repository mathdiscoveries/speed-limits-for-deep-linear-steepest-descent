/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Attained

/-!
# The threshold is optimal

Section 8 of the written proof, for `L ≥ 2`, a target `M` of rank `r ≥ 2`, `1 < p_l ≤ ∞`, `∑ 1/p_l = 1/2` and
hidden widths at least `r`. For an explicit start `W̄` with alignment exactly `θ_M` and `0 < ε < θ_M ^ (1/L)`, an
explicit solution from `ε W̄` never leaves the first `r - 1` singular directions of `M`. So the product does not
follow the straight line to `M` from `W̄`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ}

theorem threshold_sq {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ}
    {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ} (hr : 2 ≤ r) (hM : IsCompactSVD M U s V) :
    0 < threshold M ∧ threshold M ^ 2 = ∑ i : Fin r, if (i : ℕ) + 1 = r then 0 else s i ^ 2 := by
  have h1 : sval M (M.rank - 1) = s ⟨r - 1, by omega⟩ := by
    rw [hM.rank_eq, hM.sval_eq, dite_eq_left (by omega)]
  have h2 : schatten 2 M ^ 2 - sval M (M.rank - 1) ^ 2 = ∑ i : Fin r, if (i : ℕ) + 1 = r then 0 else s i ^ 2 := by
    rw [hM.sq_eq, h1, sub_eq_iff_eq_add]
    have h3 : s ⟨r - 1, by omega⟩ ^ 2 = ∑ i : Fin r, if (i : ℕ) + 1 = r then s i ^ 2 else 0 := by
      rw [Finset.sum_eq_single (⟨r - 1, by omega⟩ : Fin r)]
      · rw [ite_eq_left]; simp only; omega
      · intro i _ hi
        rw [ite_eq_right]
        intro h4
        exact hi (Fin.ext (by simp only; omega))
      · intro h4; exact absurd (Finset.mem_univ _) h4
    rw [h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have h4 : 0 < ∑ i : Fin r, if (i : ℕ) + 1 = r then 0 else s i ^ 2 := by
    refine Finset.sum_pos' (fun i _ => ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    · rw [ite_eq_right (by simp only; omega)]
      exact pow_pos (hM.2.2.2.1 _) 2
  rw [threshold, h2]
  exact ⟨Real.sqrt_pos.2 h4, Real.sq_sqrt h4.le⟩

/-- The start of Section 8 of the written proof has the form of the critical tuples of Section 3. -/
theorem stallStart_eq (p : Fin L → ℝ≥0∞) {ϑ : ℝ} (hϑ : 0 < ϑ) {s : Fin r → ℝ} (hs : ∀ i, 0 < s i)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) :
    stallStart p ϑ s Q = diagLayers Q (wt p fun i => if (i : ℕ) + 1 = r then 0 else (s i / ϑ) ^ 2) := by
  rw [stallStart]
  congr 1
  funext l i
  rw [wt]
  by_cases hi : (i : ℕ) + 1 = r
  · simp [hi]
  · have h1 : 0 < s i / ϑ := div_pos (hs i) hϑ
    rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right (pow_pos h1 2).ne', Real.rpow_mul h1.le, Real.rpow_two]
    rfl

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
  have hL0 : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  obtain ⟨hb, hb2⟩ := threshold_sq hr hsvd
  obtain ⟨hQ1, hQ0, hQL⟩ := hQ
  have hs := hsvd.2.2.2.1
  set b := threshold M
  set θ : Fin r → ℝ := fun i => if (i : ℕ) + 1 = r then 0 else (s i / b) ^ 2 with hθd
  have hθ : ∀ i, 0 ≤ θ i := fun i => by
    simp only [hθd]; split_ifs
    · exact le_rfl
    · positivity
  have hsum : ∑ i, θ i = 1 := by
    have h1 : ∀ i, θ i = (if (i : ℕ) + 1 = r then 0 else s i ^ 2) / b ^ 2 := fun i => by
      simp only [hθd]; split_ifs
      · rw [zero_div]
      · rw [div_pow]
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_div, ← hb2, div_self (pow_pos hb 2).ne']
  have hsqrt : ∀ i, θ i ≠ 0 → θ i ^ (1 / 2 : ℝ) = s i / b := fun i hi => by
    have h1 : ¬ (i : ℕ) + 1 = r := fun h0 => hi (by simp only [hθd, ite_eq_left h0])
    simp only [hθd, ite_eq_right h1]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (div_pos (hs i) hb).le]
  have hhalf := sum_rcp_half hp hS
  have hMd : M = dec (Q (Fin.last L)) s (Q 0) := by rw [hQ0, hQL]; exact hsvd.2.2.2.2
  have hF : IsSingularFrame M s Q := ⟨hQ1, by
    conv_lhs => rw [hMd]
    exact dec_mul_frame (hQ1 0) _, by
    conv_lhs => rw [hMd, dec_transpose]
    exact dec_mul_frame (hQ1 _) _⟩
  obtain ⟨hcrit, hval⟩ := diag_critical hL hp hF hθ hsum hb fun i hi => by
    rw [hhalf, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hsqrt i hi, mul_div_cancel₀ _ hb.ne']
  rw [← stallStart_eq p hb hs Q] at hcrit hval
  set X := stallStart p b s Q with hX
  have hnetX : net X = b⁻¹ • dec U (fun i : Fin r => if (i : ℕ) + 1 = r then 0 else s i) V := by
    rw [hX, stallStart_eq p hb hs Q, net_diag hL0 hQ1, ← dec_smul, hQ0, hQL]
    congr 1
    ext i
    rw [prod_wt hL0 p hθ, hhalf]
    by_cases hi : (i : ℕ) + 1 = r
    · simp [hθd, hi]
    · have h1 : θ i ≠ 0 := by
        simp only [hθd, ite_eq_right hi]
        exact (pow_pos (div_pos (hs i) hb) 2).ne'
      rw [ite_eq_right h1, ite_eq_right hi, hsqrt i h1]; ring
  set τ := b ^ (1 / (L : ℝ)) with hτd
  have hτ : 0 < τ := Real.rpow_pos_of_pos hb _
  have hτL : τ ^ L = b := by
    rw [hτd, ← Real.rpow_natCast, ← Real.rpow_mul hb.le, one_div_mul_cancel hLr.ne', Real.rpow_one]
  refine ⟨fun l => hcrit.schatten_eq hp l, (hcrit.align_eq hp).trans hval, fun ε hε => ⟨?_, fun t _ => ?_⟩⟩
  · refine ray_flow hL hp hcrit hτ (fun l => ?_) hε.1.le
    -- the part of `M` that is left out does not act on the layers
    have h1 : M - τ ^ L • net X = dec (Q (Fin.last L)) (fun i : Fin r => if (i : ℕ) + 1 = r then s i else 0) (Q 0) := by
      rw [hτL, hnetX, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
      conv_lhs => lhs; rw [hMd]
      rw [← hQ0, ← hQL, sub_eq_iff_eq_add, ← dec_add]
      congr 1
      ext i
      split_ifs <;> simp
    have h2 : ∀ i : Fin r, (if (i : ℕ) + 1 = r then s i else 0) * ∏ j ∈ Finset.univ.erase l, wt p θ j i = 0 := by
      intro i
      by_cases hi : (i : ℕ) + 1 = r
      · obtain ⟨j, hj⟩ : ∃ j : Fin L, j ≠ l := by
          have : Nontrivial (Fin L) := Fin.nontrivial_iff_two_le.2 hL
          exact exists_ne l
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) (by simp [wt, hθd, hi]), mul_zero]
      · rw [ite_eq_right hi, zero_mul]
    rw [h1, hX, stallStart_eq p hb hs Q, (actsOn_diagLayers hQ1 (wt p θ)).grad_eq]
    simp only [h2]
    have h4 : Matrix.diagonal (fun _ : Fin r => (0 : ℝ)) = 0 := Matrix.diagonal_zero
    rw [dec, h4, Matrix.mul_zero, Matrix.zero_mul]
  · rw [net_smul, hnetX, smul_smul, div_eq_mul_inv]; rfl

theorem sval_le_of_entry {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hr : 2 ≤ r)
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (c : ℝ) :
    sval M (M.rank - 1) ≤
      schatten 2 (c • dec U (fun i : Fin r => if (i : ℕ) + 1 = r then 0 else s i) V - M) := by
  have h1 : sval M (M.rank - 1) = s ⟨r - 1, by omega⟩ := by
    rw [hM.rank_eq, hM.sval_eq, dite_eq_left (by omega)]
  have h2 : M - c • dec U (fun i : Fin r => if (i : ℕ) + 1 = r then 0 else s i) V =
      dec U (fun i : Fin r => s i - c * if (i : ℕ) + 1 = r then 0 else s i) V := by
    conv_lhs => lhs; rw [show M = dec U s V from hM.2.2.2.2]
    rw [sub_eq_iff_eq_add, ← dec_smul, ← dec_add]
    congr 1
    ext i; ring
  refine le_of_sq_le_sq ?_ (schatten_nonneg _ _)
  rw [← neg_sub, schatten_neg, h2, ← frob_self_eq_sq, frob_dec_same hM.1 hM.2.1, h1]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ (⟨r - 1, by omega⟩ : Fin r)))
  rw [ite_eq_left (by simp only; omega)]; ring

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
  have hL0 : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hC := isCompactSVD_svd M
  have hrk := hC.rank_eq
  have hr' : 2 ≤ svdK M := hrk ▸ hr
  have hM : M ≠ 0 := hC.ne_zero (by omega)
  obtain ⟨Q, hQ, hQ0, hQL⟩ := exists_singular_frame hL0 hC (Function.Embedding.refl _) (rank_le_width hw)
  obtain ⟨h1, h2, h3⟩ := stalling_solution hL hr' M _ _ _ hC Q ⟨hQ.1, hQ0, hQL⟩ p hp hS
  obtain ⟨hb, -⟩ := threshold_sq hr' hC
  have hsr : 0 < sval M (M.rank - 1) := by rw [hrk]; exact svdK_pos M (by omega)
  set X := stallStart p (threshold M) (fun i : Fin (svdK M) => sval M i) Q
  have key : ∀ ε ∈ Ioo 0 (threshold M ^ (1 / (L : ℝ))), ∃ W : ℝ → Layers h, Flow p M W ∧ W 0 = ε • X ∧
      ∀ t : ℝ, 0 ≤ t → sval M (M.rank - 1) ≤ schatten 2 (net (W t) - M) := fun ε hε => by
    obtain ⟨h4, h5⟩ := h3 ε hε
    refine ⟨_, h4, ?_, fun t ht => ?_⟩
    · simp only [add_zero, min_eq_left hε.2.le]
    · rw [h5 t ht]
      exact sval_le_of_entry hr' hC _
  refine ⟨X, fun l => (h1 l).le, h2, key, fun hline => ?_⟩
  obtain ⟨ε₀, hε₀, h6⟩ := hline (sval M (M.rank - 1) / 2) (half_pos hsr)
  have hτ : 0 < threshold M ^ (1 / (L : ℝ)) := Real.rpow_pos_of_pos hb _
  set ε := min ε₀ (threshold M ^ (1 / (L : ℝ))) / 2
  have hmin : 0 < min ε₀ (threshold M ^ (1 / (L : ℝ))) := lt_min hε₀ hτ
  have hε1 : ε < min ε₀ (threshold M ^ (1 / (L : ℝ))) := half_lt_self hmin
  obtain ⟨W, h7, h8, h9⟩ := key ε ⟨half_pos hmin, hε1.trans_le (min_le_right _ _)⟩
  -- at the time `T` the point of the line is `M`
  have hm : 0 < schatten 2 M := schatten_pos (by norm_num) hM
  set T := schatten 2 M ^ (1 / (L : ℝ))
  have hT : 0 ≤ T := (Real.rpow_pos_of_pos hm _).le
  have h10 := h6 ε ⟨half_pos hmin, hε1.trans_le (min_le_left _ _)⟩ W h7 h8 T hT
  have hTL : T ^ L = schatten 2 M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le, one_div_mul_cancel hLr.ne', Real.rpow_one]
  rw [lineDist, hTL, div_self hm.ne', min_self, one_smul] at h10
  linarith [h9 T hT]

end SteepestDescentDeepLinearNetworksAttainsSpeed
