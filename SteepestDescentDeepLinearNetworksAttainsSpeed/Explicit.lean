/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Critical

/-!
# Explicit solutions

The solutions of the flow in Sections 3 and 8 of the written proof, for `L ≥ 2` and `1 < p_l ≤ ∞`: rays through
critical tuples, and, if every `p_l` is `∞`, weights that are diagonal in frames of singular vectors of the target,
where each diagonal coefficient grows with speed one until its mode is complete.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {k r : ℕ}

theorem grad_sub (R R' : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L) :
    grad (R - R') W l = grad R W l - grad R' W l := by
  rw [grad, grad, grad, Matrix.mul_sub, Matrix.sub_mul]

/-! ## Curves of diagonal weights -/

theorem dec_apply {m n : ℕ} (U : Matrix (Fin m) (Fin k) ℝ) (a : Fin k → ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (x : Fin m) (y : Fin n) : dec U a V x y = ∑ i, U x i * a i * V y i := by
  rw [dec, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

theorem hasDerivAt_diagLayers (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) {v : ℝ → Fin L → Fin k → ℝ}
    {v' : Fin L → Fin k → ℝ} {t : ℝ} (hv : ∀ l i, HasDerivAt (fun s => v s l i) (v' l i) t) (l : Fin L)
    (i : Fin (h l.succ)) (j : Fin (h l.castSucc)) :
    HasDerivAt (fun s => diagLayers Q (v s) l i j) (diagLayers Q v' l i j) t := by
  have e : ∀ w : Fin L → Fin k → ℝ, diagLayers Q w l i j = ∑ a, Q l.succ i a * w l a * Q l.castSucc j a :=
    fun w => dec_apply _ _ _ _ _
  simp only [e]
  exact HasDerivAt.fun_sum fun a _ => ((hv l a).const_mul _).mul_const _

theorem velocity_diagLayers (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) {v : ℝ → Fin L → Fin k → ℝ}
    {v' : Fin L → Fin k → ℝ} {t : ℝ} (hv : ∀ l i, HasDerivAt (fun s => v s l i) (v' l i) t) :
    velocity (fun s => diagLayers Q (v s)) t = diagLayers Q v' := by
  funext l i j
  exact (hasDerivAt_diagLayers Q hv l i j).deriv

/-- The diagonal weights as a linear map. -/
def diagLin (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) : (Fin L → Fin k → ℝ) →ₗ[ℝ] Layers h where
  toFun := diagLayers Q
  map_add' v w := by
    funext l i j
    have e : ∀ w : Fin L → Fin k → ℝ, diagLayers Q w l i j = ∑ a, Q l.succ i a * w l a * Q l.castSucc j a :=
      fun w => dec_apply _ _ _ _ _
    simp only [Pi.add_apply, e, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  map_smul' c w := by
    funext l i j
    have e : ∀ w : Fin L → Fin k → ℝ, diagLayers Q w l i j = ∑ a, Q l.succ i a * w l a * Q l.castSucc j a :=
      fun w => dec_apply _ _ _ _ _
    simp only [Pi.smul_apply, e, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun a _ => by ring

theorem diagLin_apply (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) (w : Fin L → Fin k → ℝ) :
    diagLin Q w = diagLayers Q w := rfl

theorem isPath_diagLayers (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) {v : ℝ → Fin L → Fin k → ℝ}
    {K : ℝ≥0} (hv : LipschitzWith K v) : IsPath fun t => diagLayers Q (v t) := by
  have h1 : LipschitzWith ‖LinearMap.toContinuousLinearMap (diagLin Q)‖₊ (diagLin Q) :=
    (LinearMap.toContinuousLinearMap (diagLin Q)).lipschitzWith
  exact isPath_of_lipschitz (h1.comp hv)

/-- Lets the results on frames of singular vectors apply to the residual. -/
theorem frame_res (hL : 0 < L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {d : Fin k → ℝ}
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} (hQ : IsSingularFrame M d Q) (c : ℝ)
    (v : Fin L → Fin k → ℝ) : IsSingularFrame (res M c (diagLayers Q v)) (fun i => d i - c * ∏ l, v l i) Q := by
  obtain ⟨h1, h2⟩ := frame_sub hQ.1 hQ.2.1 hQ.2.2 c fun i => ∏ l, v l i
  rw [res, net_diag hL hQ.1]
  exact ⟨hQ.1, h1, h2⟩

theorem grad_res_diag (hL : 2 ≤ L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {d : Fin k → ℝ}
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} (hQ : IsSingularFrame M d Q) (c : ℝ)
    (v : Fin L → Fin k → ℝ) (l : Fin L) :
    grad (res M c (diagLayers Q v)) (diagLayers Q v) l =
      dec (Q l.succ) (fun i => (d i - c * ∏ j, v j i) * ∏ j ∈ Finset.univ.erase l, v j i) (Q l.castSucc) := by
  have h1 := frame_res (by omega) hQ c v
  exact grad_diag hL h1.1 h1.2.1 h1.2.2 v l

/-! ## Critical tuples that are diagonal in a frame -/

/-- The entries `θ_i ^ (1/p_l)`, with the value `0` for `θ_i = 0` also when `p_l = ∞`. -/
def wt (p : Fin L → ℝ≥0∞) (θ : Fin k → ℝ) (l : Fin L) (i : Fin k) : ℝ := if θ i = 0 then 0 else θ i ^ rcp (p l)

theorem wt_nonneg (p : Fin L → ℝ≥0∞) {θ : Fin k → ℝ} (hθ : ∀ i, 0 ≤ θ i) (l : Fin L) (i : Fin k) :
    0 ≤ wt p θ l i := by
  unfold wt; split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (hθ i) _

theorem le_one_of_sum {θ : Fin k → ℝ} (hθ : ∀ i, 0 ≤ θ i) (hs : ∑ i, θ i = 1) (i : Fin k) : θ i ≤ 1 := by
  rw [← hs]; exact Finset.single_le_sum (fun i _ => hθ i) (Finset.mem_univ i)

/-- `‖X_l‖_{p_l} ≤ 1` in Section 3 of the written proof. -/
theorem schatten_wt_le {m n : ℕ} {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {θ : Fin k → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (hs : ∑ i, θ i = 1) {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) (l : Fin L) : schatten (p l) (dec U (wt p θ l) V) ≤ 1 := by
  by_cases hq : p l = ∞
  · rw [hq, schatten_top, sval_zero_dec_le hU hV (wt_nonneg p hθ l) zero_le_one]
    intro i
    unfold wt; split_ifs
    · exact zero_le_one
    · exact Real.rpow_le_one (hθ i) (le_one_of_sum hθ hs i) (rcp_nonneg _)
  · have hp0 : p l ≠ 0 := (zero_lt_one.trans (hp l)).ne'
    have hP := ENNReal.toReal_pos hp0 hq
    rw [schatten_dec hp0 hq hU hV (wt_nonneg p hθ l)]
    have e : ∀ i, wt p θ l i ^ (p l).toReal = θ i := fun i => by
      unfold wt; split_ifs with h0
      · rw [h0, Real.zero_rpow hP.ne']
      · rw [← Real.rpow_mul (hθ i), rcp_eq, one_div_mul_cancel hP.ne', Real.rpow_one]
    simp only [e, hs, Real.one_rpow, le_refl]

/-- The dual norm of the gradients (3.1) in Section 3 of the written proof, in the three cases with equality. -/
theorem dnorm_wt_le {m n : ℕ} {q : ℝ≥0∞} (hq : 1 < q) {θ : Fin k → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (hs : ∑ i, θ i = 1) {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) : dnorm q (dec U (fun i => if θ i = 0 then 0 else θ i ^ (1 - rcp q)) V) ≤ 1 := by
  have hnn : ∀ i, 0 ≤ if θ i = 0 then 0 else θ i ^ (1 - rcp q) := fun i => by
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (hθ i) _
  by_cases hq' : q = ∞
  · subst hq'
    rw [dnorm_top_dec hU hV hnn]
    refine le_trans ?_ hs.le
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h0
    · exact hθ i
    · rw [rcp_top, sub_zero, Real.rpow_one]
  · have h1 := one_lt_toReal hq hq'
    rw [dnorm_dec hq hq' hU hV hnn]
    set P := q.toReal with hPd
    have hP1 : 0 < P - 1 := by linarith
    have hP : 0 < P := by linarith
    have e : ∀ i, (if θ i = 0 then 0 else θ i ^ (1 - rcp q)) ^ (P / (P - 1)) = θ i := fun i => by
      split_ifs with h0
      · rw [h0, Real.zero_rpow (div_pos hP hP1).ne']
      · rw [← Real.rpow_mul (hθ i), rcp_eq, ← hPd]
        have : (1 - 1 / P) * (P / (P - 1)) = 1 := by field_simp
        rw [this, Real.rpow_one]
    simp only [e, hs, Real.one_rpow, le_refl]

theorem prod_wt (hL : 0 < L) (p : Fin L → ℝ≥0∞) {θ : Fin k → ℝ} (hθ : ∀ i, 0 ≤ θ i) (i : Fin k) :
    ∏ l, wt p θ l i = if θ i = 0 then 0 else θ i ^ ∑ l, rcp (p l) := by
  split_ifs with h0
  · exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hL⟩) (by rw [wt, ite_eq_left h0])
  · rw [Real.rpow_sum_of_pos (lt_of_le_of_ne (hθ i) (Ne.symm h0))]
    exact Finset.prod_congr rfl fun l _ => by rw [wt, ite_eq_right h0]

/-- The tuple `X` of Section 3 of the written proof is critical in the cases with equality. With some `θ_i = 0` this
is the tuple of Section 8. -/
theorem diag_critical (hL : 2 ≤ L) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {s : Fin k → ℝ}
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} (hQ : IsSingularFrame M s Q) {θ : Fin k → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hs : ∑ i, θ i = 1) {c : ℝ} (hc : 0 < c)
    (hsθ : ∀ i, θ i ≠ 0 → s i = c * θ i ^ (1 - ∑ l, rcp (p l))) :
    IsCritical p M (diagLayers Q (wt p θ)) ∧ frob M (net (diagLayers Q (wt p θ))) = c := by
  have hL0 : 0 < L := by omega
  set S := ∑ l, rcp (p l) with hSd
  have hfr : frob M (net (diagLayers Q (wt p θ))) = c := by
    rw [frob_net_diag hL0 hQ.1 hQ.2.2, ← mul_one c, ← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [prod_wt hL0 p hθ]
    split_ifs with h0
    · rw [h0, mul_zero, mul_zero]
    · rw [hsθ i h0, mul_assoc, ← Real.rpow_add (lt_of_le_of_ne (hθ i) (Ne.symm h0)), sub_add_cancel, Real.rpow_one]
  refine ⟨⟨by rwa [hfr], fun l => ⟨schatten_wt_le hp hθ hs (hQ.1 _) (hQ.1 _) l, ?_⟩⟩, hfr⟩
  rw [hfr, grad_diag hL hQ.1 hQ.2.1 hQ.2.2]
  have e : (fun i => s i * ∏ j ∈ Finset.univ.erase l, wt p θ j i) =
      fun i => c * if θ i = 0 then 0 else θ i ^ (1 - rcp (p l)) := by
    ext i
    split_ifs with h0
    · obtain ⟨j, hj⟩ : ∃ j : Fin L, j ≠ l := by
        by_cases hl : l = ⟨0, hL0⟩
        · exact ⟨⟨1, by omega⟩, by rw [hl]; simp⟩
        · exact ⟨⟨0, hL0⟩, Ne.symm hl⟩
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) (by rw [wt, ite_eq_left h0]), mul_zero, mul_zero]
    · have hpos := lt_of_le_of_ne (hθ i) (Ne.symm h0)
      have h1 : ∏ j ∈ Finset.univ.erase l, wt p θ j i = θ i ^ (S - rcp (p l)) := by
        have h2 : S - rcp (p l) = ∑ j ∈ Finset.univ.erase l, rcp (p j) := by
          rw [hSd, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]; ring
        rw [h2, Real.rpow_sum_of_pos hpos]
        exact Finset.prod_congr rfl fun j _ => by rw [wt, ite_eq_right h0]
      rw [h1, hsθ i h0, mul_assoc, ← Real.rpow_add hpos]
      congr 2; ring
  rw [e, dec_smul, dnorm_smul (hp l) hc.le]
  exact mul_le_of_le_one_right hc.le (dnorm_wt_le (hp l) hθ hs (hQ.1 _) (hQ.1 _))

/-! ## Explicit solutions -/

/-- The solutions `min(ε + t, T) V` in Section 3 and in Section 8 of the written proof. In Section 8 the product
`T ^ L P(V)` is not `M`, but the gradient of `⟨M - T ^ L P(V), P⟩` vanishes at `V`. -/
theorem ray_flow (hL : 2 ≤ L) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {V : Layers h} (hV : IsCritical p M V) {T : ℝ} (hT : 0 < T)
    (hnet : ∀ l, grad (M - T ^ L • net V) V l = 0) {ε : ℝ}
    (hε : 0 ≤ ε) : Flow p M fun t => min (ε + t) T • V := by
  have hL0 : 0 < L := by omega
  obtain ⟨h1, h2⟩ := hV
  rw [flow_iff_gflow]
  refine ⟨isPath_of_lipschitz (K := ‖V‖₊) ?_, ?_⟩
  · have h3 : LipschitzWith 1 fun t : ℝ => min (ε + t) T := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      have := abs_min_sub_min_le_max (ε + x) T (ε + y) T
      simpa using this
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, mul_comm]
    have := h3.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  · have hne : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), t ≠ T - ε :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (μ := volume) (T - ε)))
    filter_upwards [hne, ae_pos] with t ht ht0
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hx : 0 < ε + t := by linarith
      have hvel : velocity (fun t => min (ε + t) T • V) t = V := by
        funext l i j
        have h4 : HasDerivAt (fun s => (min (ε + s) T • V) l i j) (V l i j) t := by
          have h5 : HasDerivAt (fun s => (ε + s) * V l i j) (1 * V l i j) t :=
            ((hasDerivAt_id t).const_add ε).mul_const _
          rw [one_mul] at h5
          refine h5.congr_of_eventuallyEq ?_
          filter_upwards [gt_mem_nhds hlt] with s hs
          change min (ε + s) T * V l i j = _
          rw [min_eq_left (by linarith)]
        exact h4.deriv
      rw [hvel]
      have hmin : min (ε + t) T = ε + t := min_eq_left (by linarith)
      simp only [hmin]
      refine (forall_isSteepest_iff hp M 1 _ V).2 ⟨fun l => (h2 l).1, ?_⟩
      have h6 : ∀ l, grad (res M 1 ((ε + t) • V)) V l = (1 - ((ε + t) / T) ^ L) • grad M V l := fun l => by
        have h8 := hnet l
        rw [grad_sub, grad_res_smul, sub_eq_zero] at h8
        rw [res, net_smul, one_smul, grad_sub, grad_res_smul, sub_smul, one_smul, h8, smul_smul, div_pow,
          div_mul_cancel₀ _ (pow_pos hT L).ne']
      have h7 : 0 ≤ 1 - ((ε + t) / T) ^ L :=
        sub_nonneg.2 (pow_le_one₀ (by positivity) ((div_le_one hT).2 (by linarith)))
      rw [rate, dpot]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [grad_smul, h6, dnorm_smul (hp l) (by positivity), dnorm_smul (hp l) h7, frob_smul_left, frob_smul_left,
        frob_grad_lay]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 l).2 h7) (by positivity)
    · have hvel : velocity (fun t => min (ε + t) T • V) t = 0 := by
        funext l i j
        have h4 : HasDerivAt (fun s => (min (ε + s) T • V) l i j) 0 t := by
          refine (hasDerivAt_const t (T * V l i j)).congr_of_eventuallyEq ?_
          filter_upwards [lt_mem_nhds hgt] with s hs
          change min (ε + s) T * V l i j = _
          rw [min_eq_right (by linarith)]
        exact h4.deriv
      rw [hvel]
      have hmin : min (ε + t) T = T := min_eq_right (by linarith)
      simp only [hmin]
      have h6 : ∀ l, grad (res M 1 (T • V)) (T • V) l = 0 := fun l => by
        rw [grad_smul, res, net_smul, one_smul, hnet, smul_zero]
      refine (forall_isSteepest_iff hp M 1 _ 0).2 ⟨fun l => ?_, ?_⟩
      · have : lay (0 : Layers h) l = 0 := rfl
        rw [this, schatten_zero (zero_lt_one.trans (hp l)).ne']; exact zero_le_one
      · rw [rate, dpot]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [h6, dnorm_zero (hp l), frob_zero_left]

/-- The solutions for `S = 0` in Section 3 of the written proof. -/
theorem top_flow (hL : 2 ≤ L) {p : Fin L → ℝ≥0∞} (hpt : ∀ l, p l = ∞) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {s : Fin k → ℝ}
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} (hQ : IsSingularFrame M s Q) {b : Fin k → ℝ}
    (hb : ∀ i, 0 < b i) (hbs : ∀ i, b i ^ L = s i) {ε : ℝ} (hε : 0 ≤ ε) :
    Flow p M fun t => diagLayers Q fun _ i => min (ε + t) (b i) := by
  have hL0 : 0 < L := by omega
  have hp : ∀ l, 1 < p l := fun l => by rw [hpt]; simp
  rw [flow_iff_gflow]
  refine ⟨isPath_diagLayers Q (v := fun t _ i => min (ε + t) (b i)) (K := 1) ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun l => (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    rw [Real.dist_eq, Real.dist_eq]
    have := abs_min_sub_min_le_max (ε + x) (b i) (ε + y) (b i)
    simpa using this
  · have hne : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ i, t ≠ b i - ε := by
      rw [ae_all_iff]
      exact fun i => ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (μ := volume) (b i - ε)))
    filter_upwards [hne, ae_pos] with t ht ht0
    let e : Fin k → ℝ := fun i => if ε + t < b i then 1 else 0
    have hvel : velocity (fun t => diagLayers Q fun _ i => min (ε + t) (b i)) t = diagLayers Q fun _ => e := by
      refine velocity_diagLayers Q (v := fun t _ i => min (ε + t) (b i)) fun l i => ?_
      rcases lt_or_gt_of_ne (ht i) with hlt | hgt
      · have he : e i = 1 := ite_eq_left (by linarith)
        rw [he]
        refine ((hasDerivAt_id t).const_add ε).congr_of_eventuallyEq ?_
        filter_upwards [gt_mem_nhds hlt] with s hs
        exact min_eq_left (by change ε + s ≤ b i; linarith)
      · have he : e i = 0 := ite_eq_right (by linarith)
        rw [he]
        refine (hasDerivAt_const t (b i)).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds hgt] with s hs
        exact min_eq_right (by linarith)
    rw [hvel]
    have he0 : ∀ i, 0 ≤ e i := fun i => by simp only [e]; split_ifs <;> norm_num
    refine (forall_isSteepest_iff hp M 1 _ _).2 ⟨fun l => ?_, ?_⟩
    · rw [lay_diagLayers, hpt, schatten_top, sval_zero_dec_le (hQ.1 _) (hQ.1 _) he0 zero_le_one]
      intro i
      change (if ε + t < b i then (1 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num
    · rw [rate, dpot]
      refine Finset.sum_le_sum fun l _ => ?_
      have hu : ∀ i, 0 ≤ min (ε + t) (b i) := fun i => le_min (by linarith) (hb i).le
      rw [grad_res_diag hL hQ 1, hpt, dnorm_top_dec (hQ.1 _) (hQ.1 _), lay_diagLayers, frob_dec_same (hQ.1 _) (hQ.1 _)]
      · refine Finset.sum_le_sum fun i _ => ?_
        change _ ≤ _ * (if ε + t < b i then (1 : ℝ) else 0)
        split_ifs with hlt
        · rw [mul_one]
        · have h1 : min (ε + t) (b i) = b i := min_eq_right (not_lt.1 hlt)
          rw [h1, mul_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hbs, one_mul, sub_self, zero_mul]
      · intro i
        refine mul_nonneg ?_ (Finset.prod_nonneg fun _ _ => hu i)
        have := pow_le_pow_left₀ (hu i) (min_le_right (ε + t) (b i)) L
        rw [hbs] at this
        simpa using this

end SteepestDescentDeepLinearNetworksAttainsSpeed
