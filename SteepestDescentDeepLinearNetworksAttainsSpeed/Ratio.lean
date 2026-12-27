/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.SpeedBound

/-!
# The speed ratio

Bounds for the speed ratio `R` from bounds for the times of arrival, the inequality `R ≥ 1` of part (1) for `L ≥ 1`,
`1 < p_l ≤ ∞` and `M ≠ 0`, and the existence of the outer limit in the definition of `R`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- Unfolds the two lower limits and the infimum in the definition of `R`, from below. -/
theorem le_ratio {p : Fin L → ℝ≥0∞} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hT : 0 < speedLimit p M)
    (c : ℝ) (hc : 0 ≤ c)
    (H : ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo 0 δ₀, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ∀ Wbar : Layers h, UnitStart p Wbar →
      ∀ W, Flow p M W → W 0 = ε • Wbar → ∀ t : ℝ, 0 ≤ t → schatten 2 (M - net (W t)) ≤ δ * schatten 2 M →
        c * speedLimit p M ≤ t) : ENNReal.ofReal c ≤ speedRatio p M := by
  obtain ⟨δ₀, hδ₀, H⟩ := H
  rw [speedRatio]
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  obtain ⟨ε₀, hε₀, H⟩ := H δ hδ
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hT).ne') (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hc, arrivalTime]
  refine le_iInf fun Wbar => le_iInf fun hWbar => ?_
  refine le_iInf fun W => le_iInf fun hW => le_iInf fun t => le_iInf fun ht => ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (H ε hε Wbar hWbar W hW.1 hW.2 t t.2 ht)

/-- Unfolds the definition of `R` from above. -/
theorem ratio_le {p : Fin L → ℝ≥0∞} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (H : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioo 0 ε₀, ∃ (Wbar : Layers h) (W : ℝ → Layers h), UnitStart p Wbar ∧
      Flow p M W ∧ W 0 = ε • Wbar ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ speedLimit p M ∧ net (W t) = M) :
    speedRatio p M ≤ 1 := by
  obtain ⟨ε₀, hε₀, H⟩ := H
  rw [speedRatio]
  have key : ∀ᶠ δ in 𝓝[>] (0 : ℝ), liminf (fun ε : ℝ =>
      arrivalTime p M ε δ / ENNReal.ofReal (speedLimit p M)) (𝓝[>] 0) ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), arrivalTime p M ε δ / ENNReal.ofReal (speedLimit p M) ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      obtain ⟨Wbar, W, h1, h2, h3, t, ht, htT, h4⟩ := H ε hε
      refine ENNReal.div_le_of_le_mul ?_
      rw [one_mul, arrivalTime]
      refine (iInf₂_le Wbar h1).trans ?_
      refine (iInf₂_le W ⟨h2, h3⟩).trans ((iInf₂_le ⟨t, ht⟩ ?_).trans ?_)
      · change schatten 2 (M - net (W t)) ≤ _
        rw [h4, sub_self, schatten_zero (by norm_num)]
        exact mul_nonneg (le_of_lt hδ) (schatten_nonneg _ _)
      · exact (ENNReal.ofReal_eq_coe_nnreal ht).symm.trans_le (ENNReal.ofReal_le_ofReal htT)
    exact (liminf_le_liminf h1).trans (liminf_const _).le
  exact (liminf_le_liminf key).trans (liminf_const _).le

/-- Used for the limit of the products of almost optimal solutions. -/
theorem near_of_schatten {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {O : Set (Matrix (Fin m) (Fin n) ℝ)} (hO : O ∈ 𝓝 M) :
    ∃ ρ > (0 : ℝ), ∀ P, schatten 2 (M - P) ≤ ρ → P ∈ O := by
  by_contra! hcon
  choose P h1 h2 using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  have h3 : Tendsto P atTop (𝓝 M) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    rw [tendsto_iff_dist_tendsto_zero]
    have h4 : Tendsto (fun k : ℕ => √n * (1 / ((k : ℝ) + 1))) atTop (𝓝 (√n * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
    rw [mul_zero] at h4
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) h4
    rw [dist_comm, Real.dist_eq]
    exact (abs_entry_le (p := 2) (by norm_num) (M - P k) i j).trans (mul_le_mul_of_nonneg_left (h1 k) (Real.sqrt_nonneg _))
  obtain ⟨k, hk⟩ := (h3.eventually hO).exists
  exact h2 k hk

/-- Starts are bounded in the norms of the layers. -/
theorem start_le {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {Wbar : Layers h} (hW : UnitStart p Wbar) {ε : ℝ} (hε : 0 ≤ ε)
    (l : Fin L) : schatten (p l) (lay (ε • Wbar) l) ≤ ε := by
  have h6 : schatten (p l) (lay (ε • Wbar) l) = ε * schatten (p l) (lay Wbar l) :=
    schatten_smul (zero_lt_one.trans (hp l)).ne' hε (lay Wbar l)
  rw [h6]
  exact mul_le_of_le_one_right hε (hW l)

/-- Part (1) of the written proof. -/
theorem one_le_ratio (hL : 0 < L) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0) : 1 ≤ speedRatio p M := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  have hq := invS_ne_zero hp0
  have hT := speedLimit_pos hp0 hM
  have hm : 0 < schatten 2 M := schatten_pos (by norm_num) hM
  have key : ∀ c ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal c ≤ speedRatio p M := by
    intro c hc
    refine le_ratio hT c hc.1.le ?_
    set c' := (c + 1) / 2 with hc'
    have hc1 : c < c' := by rw [hc']; linarith [hc.2]
    have hc2 : c' < 1 := by rw [hc']; linarith [hc.2]
    have hc0 : 0 < c' := hc.1.trans hc1
    have h1 : (c' * speedLimit p M) ^ L < schatten (recipSum p)⁻¹ M := by
      rw [← speedLimit_pow hL]
      exact pow_lt_pow_left₀ (by nlinarith) (by positivity) hL.ne'
    obtain ⟨ρ, hρ, hnear⟩ := near_of_schatten ((continuous_schatten hq).continuousAt.eventually (lt_mem_nhds h1))
    refine ⟨ρ / schatten 2 M, by positivity, fun δ hδ => ⟨(c' - c) * speedLimit p M,
      mul_pos (by linarith) hT, fun ε hε Wbar hWbar W hW hW0 t ht hhit => ?_⟩⟩
    have h2 := hnear (net (W t)) (hhit.trans (by
      calc δ * schatten 2 M ≤ ρ / schatten 2 M * schatten 2 M := mul_le_mul_of_nonneg_right hδ.2.le hm.le
        _ = ρ := div_mul_cancel₀ _ hm.ne'))
    have h3 := ((flow_iff_gflow.1 hW).speed hp).net_le hp (fun l => by rw [hW0]; exact start_le hp hWbar hε.1.le l) ht
    have h4 := lt_of_pow_lt_pow_left₀ L (by linarith [hε.1]) (lt_of_lt_of_le h2 h3)
    have h5 := hε.2
    nlinarith
  refine le_of_forall_lt fun a ha => ?_
  obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
  obtain ⟨hc3, hc4⟩ := hc2
  have hc5 : c < 1 := by rwa [ENNReal.ofReal_lt_one] at hc4
  have hc6 : 0 < c := by
    by_contra h0
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h0)] at hc3
    exact not_lt_zero hc3
  exact hc3.trans_le (key c ⟨hc6, hc5⟩)

/-- **The outer limit in the speed ratio.** For every `M` and all exponents, the lower limit as `ε → 0+` of
`τ(ε, δ) / T_*` tends to `R` as `δ → 0+`. -/
theorem speed_ratio_is_limit {L : ℕ} {h : Fin (L + 1) → ℕ} (p : Fin L → ℝ≥0∞)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) :
    Tendsto (fun δ : ℝ => liminf (fun ε : ℝ =>
      arrivalTime p M ε δ / ENNReal.ofReal (speedLimit p M)) (𝓝[>] 0)) (𝓝[>] 0) (𝓝 (speedRatio p M)) := by
  have hanti : Antitone fun δ : ℝ => liminf (fun ε : ℝ =>
      arrivalTime p M ε δ / ENNReal.ofReal (speedLimit p M)) (𝓝[>] 0) := by
    intro δ δ' hδ
    refine liminf_le_liminf (Eventually.of_forall fun ε => ENNReal.div_le_div_right ?_ _)
    rw [arrivalTime, arrivalTime]
    refine iInf₂_mono fun Wbar _ => iInf₂_mono fun W _ => iInf_mono fun t => le_iInf fun ht => ?_
    exact iInf_le_of_le (ht.trans (mul_le_mul_of_nonneg_right hδ (schatten_nonneg _ _))) le_rfl
  have h1 := hanti.tendsto_nhdsGT 0
  rw [speedRatio, h1.liminf_eq]
  exact h1

end SteepestDescentDeepLinearNetworksAttainsSpeed
