/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.BlowUp

/-!
# The straight line at `S = 1/2`

Parts (3) and (4) of the written proof, for `L ≥ 2`, `M ≠ 0`, `1 < p_l ≤ ∞`, `S = ∑ 1/p_l = 1/2` and hidden widths
at least the rank of `M`. For every `η > 0`, the product tends to the straight line `min(1, t ^ L / ‖M‖_F) M` as `ε
→ 0+`, uniformly over all starts with alignment at least `θ_M + η`, all solutions and all times `t ≥ 0`. The starts
with alignment above `θ_M` contain a nonempty open set.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

set_option linter.unusedVariables false

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

theorem min_div_mul {m x : ℝ} (hm : 0 < m) : min 1 (x / m) * m = min m x := by
  rw [min_mul_of_nonneg _ _ hm.le, one_mul, div_mul_cancel₀ _ hm.ne']

/-- Changes the growth bound into the power of the time in Step 4 of Section 7 of the written proof. -/
theorem clip_pow (hL : 0 < L) {m : ℝ} (hm : 0 < m) :
    ∃ C > (0 : ℝ), ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |min m (x ^ L) - min m (y ^ L)| ≤ C * |x - y| := by
  set R := m ^ (1 / (L : ℝ)) with hR
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hR0 : 0 < R := Real.rpow_pos_of_pos hm _
  have hRL : R ^ L = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le, one_div_mul_cancel hLr.ne', Real.rpow_one]
  have h1 : ∀ x : ℝ, 0 ≤ x → min m (x ^ L) = (min R x) ^ L := fun x hx => by
    rcases le_total R x with h | h
    · rw [min_eq_left h, hRL, min_eq_left]; rw [← hRL]; exact pow_le_pow_left₀ hR0.le h L
    · rw [min_eq_right h, min_eq_right]; rw [← hRL]; exact pow_le_pow_left₀ hx h L
  refine ⟨L * R ^ (L - 1), by positivity, fun x y hx hy => ?_⟩
  rw [h1 x hx, h1 y hy]
  refine (abs_pow_sub_pow_le _ _ _).trans ?_
  have h2 : max |min R x| |min R y| ≤ R := by
    rw [abs_of_nonneg (le_min hR0.le hx), abs_of_nonneg (le_min hR0.le hy)]
    exact max_le (min_le_left _ _) (min_le_left _ _)
  have h3 : |min R x - min R y| ≤ |x - y| := by
    have := abs_min_sub_min_le_max R x R y
    simpa using this
  calc |min R x - min R y| * L * max |min R x| |min R y| ^ (L - 1) ≤ |x - y| * L * R ^ (L - 1) := by
        have h4 : 0 ≤ max |min R x| |min R y| := le_max_of_le_left (abs_nonneg _)
        gcongr
    _ = _ := by ring

theorem schatten_two_sub_smul {m n : ℕ} (A M : Matrix (Fin m) (Fin n) ℝ) (a b : ℝ) :
    schatten 2 (A - a • M) ≤ schatten 2 (A - b • M) + |b - a| * schatten 2 M := by
  have h1 : A - a • M = (A - b • M) + (b - a) • M := by rw [sub_smul]; abel
  have h2 : schatten 2 ((b - a) • M) = |b - a| * schatten 2 M := by
    rcases le_total 0 (b - a) with h | h
    · rw [schatten_smul (by norm_num) h, abs_of_nonneg h]
    · have : (b - a) • M = -((-(b - a)) • M) := by rw [neg_smul, neg_neg]
      rw [this, schatten_neg, schatten_smul (by norm_num) (by linarith), abs_of_nonpos h]
  rw [h1, ← h2]
  exact schatten_add_le (by norm_num) _ _

theorem lay_ne_zero_of_align {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {W : Layers h} (hW : 0 < align p M W) (l : Fin L) : lay W l ≠ 0 := fun h0 => by
  rw [align, Finset.prod_eq_zero (Finset.mem_univ l) (by
    change schatten (p l) (lay W l) = 0
    rw [h0, schatten_zero (hp l)]), div_zero] at hW
  exact lt_irrefl _ hW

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
  have hL0 : 0 < L := by omega
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  set m := schatten 2 M with hmdef
  have hm : 0 < m := schatten_pos (by norm_num) hM
  intro γ hγ
  -- the size of the defect of the alignment
  set e : ℝ := (γ / (2 * m)) ^ 2 / 2 * m with he
  have he0 : 0 < e := by positivity
  obtain ⟨κ, hκ, huni⟩ := align_uniform hL0 hp hS M (show threshold M < threshold M + η by linarith) he0
  obtain ⟨C, hC, hclip⟩ := clip_pow hL0 hm
  -- the time from which the certificate is used
  have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ^ L < κ ∧ C * (2 * d) ≤ γ / 2 ∧ (2 * d) ^ L ≤ min m (γ / 2) := by
    have h1 : Tendsto (fun d : ℝ => d ^ L) (𝓝 0) (𝓝 0) := by simpa [hL0.ne'] using (continuous_pow L).tendsto (0 : ℝ)
    have h2 : Tendsto (fun d : ℝ => 2 * d) (𝓝 0) (𝓝 0) := by
      have h2 : Continuous fun d : ℝ => 2 * d := by fun_prop
      simpa using h2.tendsto 0
    have h3 := h2.const_mul C
    have h4 := h1.comp h2
    rw [mul_zero] at h3
    exact (((h1.eventually (gt_mem_nhds hκ)).and ((h3.eventually (ge_mem_nhds (half_pos hγ))).and
      (h4.eventually (ge_mem_nhds (lt_min hm (half_pos hγ)))))).filter_mono nhdsWithin_le_nhds)
  obtain ⟨d, ⟨hs1, hs2, hs3⟩, hd⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hd0 : 0 < d := hd
  refine ⟨min d (κ * d), lt_min hd0 (mul_pos hκ hd0), fun ε hε Wbar hWbar hJ W hWf hW0 t ht => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hεd : ε ≤ d := hε.2.le.trans (min_le_left _ _)
  have hG := flow_iff_gflow.1 hWf
  have hSp := hG.speed hp
  have hb : ∀ l, schatten (p l) (lay (W 0) l) ≤ ε := fun l => by
    rw [hW0]; exact start_le hp hWbar hε0.le l
  rw [lineDist]
  change schatten 2 (net (W t) - min 1 (t ^ L / m) • M) ≤ γ
  rcases le_total t d with hcase | hcase
  · have h1 := hSp.net_le hp hb ht
    rw [invS_half hS] at h1
    have h2 : (ε + t) ^ L ≤ (2 * d) ^ L := pow_le_pow_left₀ (by positivity) (by linarith) L
    have h3 : t ^ L ≤ (2 * d) ^ L := pow_le_pow_left₀ ht (by linarith) L
    have h4 := schatten_two_sub_smul (net (W t)) M (min 1 (t ^ L / m)) 0
    rw [zero_smul, sub_zero, zero_sub, abs_neg, abs_of_nonneg (le_min zero_le_one (by positivity)),
      min_div_mul hm] at h4
    have h5 := min_le_right m (t ^ L)
    have h6 := min_le_right m (γ / 2)
    linarith
  · have hY := hG.rescale hL0 hp hd0
    have h1 := huni (1 * d ^ L) ⟨by positivity, by rwa [one_mul]⟩ _ hY (fun l => by
        simp only [mul_zero]
        have h2 : schatten (p l) (lay (d⁻¹ • W 0) l) = d⁻¹ * schatten (p l) (lay (W 0) l) :=
          schatten_smul (hp0 l) (inv_pos.2 hd0).le (lay (W 0) l)
        rw [h2, inv_mul_le_iff₀ hd0, mul_comm]
        exact (hb l).trans (hε.2.le.trans (min_le_right _ _))) (by
      simp only [mul_zero, hW0]
      rw [align_smul hp0 M (inv_pos.2 hd0), align_smul hp0 M hε0]; exact hJ)
    simp only [mul_one, net_smul, frob_smul_right, align_smul hp0 M (inv_pos.2 hd0)] at h1
    have h2 : frob M (net (W d)) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at h1; exact lt_irrefl _ h1.1
    have hne : ∀ l, lay (W d) l ≠ 0 := fun l => (grad_ne_zero_lay h2 l).2
    have hle : growthBound p W d d ≤ m := by
      refine (growthBound_bounds hp hSp hd0.le le_rfl hb).2.trans ?_
      exact (pow_le_pow_left₀ (by positivity) (by linarith) L).trans (hs3.trans (min_le_left _ _))
    have h3 := hG.dist_line_le hp hS hM hd0.le hcase hne hle
    have h4 : √(2 * (1 - align p M (W d) / m)) * m ≤ γ / 2 := by
      have h5 : √(2 * (1 - align p M (W d) / m)) ≤ γ / (2 * m) := by
        rw [Real.sqrt_le_left (by positivity)]
        have h6 : 1 - (γ / (2 * m)) ^ 2 / 2 ≤ align p M (W d) / m := by
          rw [le_div_iff₀ hm]
          have := h1.2.le
          rw [he] at this
          linarith
        linarith
      calc _ ≤ γ / (2 * m) * m := mul_le_mul_of_nonneg_right h5 hm.le
        _ = γ / 2 := by field_simp
    have h5 := schatten_two_sub_smul (net (W t)) M (min 1 (t ^ L / m)) (min 1 (growthBound p W d t / m))
    have h6 : |min 1 (growthBound p W d t / m) - min 1 (t ^ L / m)| * m =
        |min m (growthBound p W d t) - min m (t ^ L)| := by
      rw [← min_div_mul hm, ← min_div_mul hm, ← sub_mul, abs_mul, abs_of_pos hm]
    have h7 : |min m (growthBound p W d t) - min m (t ^ L)| ≤ C * (2 * d) := by
      obtain ⟨g1, g2⟩ := growthBound_bounds hp hSp hd0.le hcase hb
      have h8 := hclip (t - d) t (sub_nonneg.2 hcase) ht
      have h9 := hclip (t + ε) t (by linarith) ht
      rw [show t - d - t = -d by ring, abs_neg, abs_of_pos hd0] at h8
      rw [show t + ε - t = ε by ring, abs_of_pos hε0] at h9
      have h10 := min_le_min_left m g1
      have h11 := min_le_min_left m g2
      have h12 : C * d ≤ C * (2 * d) := mul_le_mul_of_nonneg_left (by linarith) hC.le
      have h13 : C * ε ≤ C * (2 * d) := mul_le_mul_of_nonneg_left (by linarith) hC.le
      rw [abs_le] at h8 h9 ⊢
      constructor <;> linarith [h8.1, h9.2]
    rw [h6] at h5
    linarith

/-- Part (3) of the written proof, from the uniform statement with `η = J(W̄) - θ_M`. -/
theorem followsLine_of_threshold (hL : 2 ≤ L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0)
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l)
    (hS : recipSum p = 1 / 2) {Wbar : Layers h} (hW : UnitStart p Wbar) (hJ : threshold M < align p M Wbar) :
    FollowsLine p M Wbar := by
  intro γ hγ
  obtain ⟨ε₀, h1, h2⟩ := straight_line_uniform hL M hM hw p hp hS _ (sub_pos.2 hJ) γ hγ
  exact ⟨ε₀, h1, fun ε hε W hWf hW0 t ht => h2 ε hε Wbar hW (by linarith) W hWf hW0 t ht⟩

theorem threshold_lt {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) : threshold M < schatten 2 M := by
  have hr := svdK_pos_of_ne hM
  have h1 : 0 < sval M (M.rank - 1) := by
    rw [(isCompactSVD_svd M).rank_eq]; exact svdK_pos M (by omega)
  rw [threshold, Real.sqrt_lt' (schatten_pos (by norm_num) hM)]
  have := pow_pos h1 2
  linarith

/-- Step 5 of Section 7 of the written proof. -/
theorem exists_open_starts (hL : 2 ≤ L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0)
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l)
    (hS : recipSum p = 1 / 2) : ∃ O : Set (Layers h), IsOpen O ∧ O.Nonempty ∧
      ∀ Wbar ∈ O, UnitStart p Wbar ∧ threshold M < align p M Wbar := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  have hL0 : 0 < L := by omega
  have hT := pow_pos (speedLimit_pos hp0 hM) L
  obtain ⟨V, hV, hnet⟩ := exists_critical_ray hL hp (half_ne_zero hS) hM hw (Or.inl hS)
  have hm : 0 < schatten 2 M := schatten_pos (by norm_num) hM
  have hTm : speedLimit p M ^ L = schatten 2 M := by rw [speedLimit_pow hL0, invS_half hS]
  have hJ : align p M V = schatten 2 M := by
    rw [hV.align_eq hp]
    have h1 : frob M M = schatten 2 M * frob M (net V) := by rw [← hTm, ← frob_smul_right, hnet]
    rw [frob_self_eq_sq, sq] at h1
    exact (mul_left_cancel₀ hm.ne' h1).symm
  refine ⟨interior {W | UnitStart p W ∧ threshold M < align p M W}, isOpen_interior, ⟨(1 / 2 : ℝ) • V, ?_⟩,
    fun W hW => (interior_subset hW : W ∈ {W | UnitStart p W ∧ threshold M < align p M W})⟩
  rw [mem_interior_iff_mem_nhds]
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : ∀ᶠ W in 𝓝 ((1 / 2 : ℝ) • V), ∀ l, schatten (p l) (lay W l) < 1 := by
    refine eventually_all.2 fun l => ?_
    refine ((continuous_schatten_lay (hp0 l) l).tendsto _).eventually (gt_mem_nhds ?_)
    have h2 : schatten (p l) (lay ((1 / 2 : ℝ) • V) l) = 1 / 2 * schatten (p l) (lay V l) :=
      schatten_smul (hp0 l) hhalf.le (lay V l)
    rw [h2, hV.schatten_eq hp l]; norm_num
  have hf : frob M (net ((1 / 2 : ℝ) • V)) ≠ 0 := by
    rw [net_smul, frob_smul_right]
    exact (mul_pos (pow_pos hhalf L) hV.1).ne'
  have h2 : ∀ᶠ W in 𝓝 ((1 / 2 : ℝ) • V), threshold M < align p M W := by
    refine (continuousAt_align hp0 hf).eventually (lt_mem_nhds ?_)
    rw [align_smul hp0 M hhalf, hJ]
    exact threshold_lt hM
  filter_upwards [h1, h2] with W h3 h4
  exact ⟨fun l => (h3 l).le, h4⟩

end SteepestDescentDeepLinearNetworksAttainsSpeed
