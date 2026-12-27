/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Attained
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Gronwall
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Growth of the alignment at `S = 1/2`

For `1 < p_l ≤ ∞` and `S = ∑ 1/p_l = 1/2`: the bounds `‖P(W)‖_F ≤ ∏_l ‖W_l‖_{p_l}` and `J(W) ≤ ‖M‖_F`, a quantity
that is nondecreasing along the flow and all its rescaled forms after a time at which all layers are nonzero, and
what it gives: a lower bound for the growth of `⟨M, P⟩`, and a bound for the distance between the product and the
straight line.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- The bound `ρ(t) = ∏_l (t - t₀ + ‖W_l(t₀)‖_{p_l})` for the growth of the product of the norms of the layers after the
time `t₀`, along a curve whose layers move with speed at most one. -/
def growthBound (p : Fin L → ℝ≥0∞) (W : ℝ → Layers h) (t₀ t : ℝ) : ℝ :=
  ∏ l, (t - t₀ + schatten (p l) (lay (W t₀) l))

/-- Used in the derivative of the certificate. -/
theorem le_dnorm_grad {p : ℝ≥0∞} (hp : 1 < p) (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h)
    (l : Fin L) {τ : ℝ} (hτ : 0 < τ) (hW : schatten p (lay W l) ≤ τ) :
    frob R (net W) / τ ≤ dnorm p (grad R W l) := by
  rw [div_le_iff₀ hτ, ← frob_grad_lay R W l]
  exact (frob_le_mul hp _ _).trans (mul_le_mul_of_nonneg_left hW (dnorm_nonneg _ _))

theorem GFlow.mono_pot {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {c : ℝ} {W : ℝ → Layers h} (hW : GFlow p M c W) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pot M c (W a) ≤ pot M c (W b) := by
  have h1 := hW.pot_sub hp ha hab
  have h2 : 0 ≤ ∫ s in a..b, rate p M c (W s) :=
    intervalIntegral.integral_nonneg hab fun s _ => rate_nonneg _ _ _ _
  linarith

theorem growthBound_pos {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {W : ℝ → Layers h} {t₀ t : ℝ}
    (hne : ∀ l, lay (W t₀) l ≠ 0) (ht : t₀ ≤ t) : 0 < growthBound p W t₀ t :=
  Finset.prod_pos fun l _ => by
    have : 0 < schatten (p l) (lay (W t₀) l) := schatten_pos (hp l) (hne l)
    linarith

theorem Speed.prod_le_growthBound {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {W : ℝ → Layers h} (hW : Speed p W)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ∏ l, schatten (p l) (lay (W b) l) ≤ growthBound p W a b :=
  Finset.prod_le_prod₀ (fun _ _ => schatten_nonneg _ _) fun l _ => hW.schatten_le hp ha hab l

/-- (5.1) of the written proof: at `S = 1/2` the Frobenius norm of the product is at most the product of the norms
of the layers. -/
theorem schatten_two_net_le {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p = 1 / 2) (W : Layers h) :
    schatten 2 (net W) ≤ ∏ l, schatten (p l) (lay W l) := by
  have h1 := schatten_net_le (fun l => (zero_lt_one.trans (hp l)).ne') W
  rwa [invS_half hS] at h1

theorem abs_frob_two_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : |frob A B| ≤ schatten 2 A * schatten 2 B := by
  rw [← Real.sqrt_sq (schatten_nonneg 2 A), ← Real.sqrt_sq (schatten_nonneg 2 B), ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.abs_le_sqrt ?_
  rw [← frob_self_eq_sq, ← frob_self_eq_sq, frob_eq_sum, frob_eq_sum, frob_eq_sum]
  simp only [← Finset.sum_product', ← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The second half of (5.1) of the written proof. -/
theorem align_le {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p = 1 / 2)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) : align p M W ≤ schatten 2 M := by
  have h0 : 0 ≤ ∏ l, schatten (p l) (lay W l) := Finset.prod_nonneg fun _ _ => schatten_nonneg _ _
  refine div_le_of_le_mul₀ h0 (schatten_nonneg _ _) ?_
  exact ((le_abs_self _).trans (abs_frob_two_le M (net W))).trans
    (mul_le_mul_of_nonneg_left (schatten_two_net_le hp hS W) (schatten_nonneg _ _))

theorem Speed.net_le_growthBound {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p = 1 / 2)
    {W : ℝ → Layers h} (hW : Speed p W) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) :
    schatten 2 (net (W t)) ≤ growthBound p W t₀ t :=
  (schatten_two_net_le hp hS (W t)).trans (hW.prod_le_growthBound hp ht₀ ht)

theorem contDiff_growthBound (p : Fin L → ℝ≥0∞) (W : ℝ → Layers h) (t₀ : ℝ) :
    ContDiff ℝ 1 (growthBound p W t₀) := by
  unfold growthBound
  exact contDiff_prod fun l _ => by fun_prop

theorem hasDerivAt_growthBound {p : Fin L → ℝ≥0∞} {W : ℝ → Layers h} {t₀ t : ℝ}
    (hpos : ∀ l, t - t₀ + schatten (p l) (lay (W t₀) l) ≠ 0) :
    HasDerivAt (growthBound p W t₀)
      ((∑ l, (t - t₀ + schatten (p l) (lay (W t₀) l))⁻¹) * growthBound p W t₀ t) t := by
  have h1 := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin L)))
    (f := fun l s => s - t₀ + schatten (p l) (lay (W t₀) l)) (f' := fun _ => 1) (x := t)
    fun l _ => ((hasDerivAt_id t).sub_const t₀).add_const _
  refine h1.congr_deriv ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [growthBound, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), smul_eq_mul, mul_one]
  exact (inv_mul_cancel_left₀ (hpos l) _).symm

/-- **The certificate.** Let `1 < p_l ≤ ∞` and `S = ∑ 1/p_l = 1/2`, let `c ≥ 0`, let `W` be a solution of layerwise
steepest ascent of `⟨M, P⟩ - (c/2) ‖P‖_F²`, and let all layers be nonzero at the time `t₀ ≥ 0`. Then
`(⟨M, P⟩ - (c/2) ‖P‖_F²) / ρ + (c/2) ρ` is nondecreasing on `[t₀, ∞)`, where `ρ` is `growthBound`. It replaces Lemmas 5
and 6 and the comparison in Step 3 of Section 7 of the written proof. -/
theorem certificate {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p = 1 / 2)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ} (hc : 0 ≤ c) {W : ℝ → Layers h} (hG : GFlow p M c W)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hne : ∀ l, lay (W t₀) l ≠ 0) :
    MonotoneOn (fun t => pot M c (W t) / growthBound p W t₀ t + c * growthBound p W t₀ t / 2) (Ici t₀) := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  have hSp := hG.speed hp
  have hτ : ∀ t, t₀ ≤ t → ∀ l, 0 < t - t₀ + schatten (p l) (lay (W t₀) l) := fun t ht l => by
    have : 0 < schatten (p l) (lay (W t₀) l) := schatten_pos (hp0 l) (hne l)
    linarith
  have hρ : ∀ t, t₀ ≤ t → 0 < growthBound p W t₀ t := fun t ht => growthBound_pos hp0 hne ht
  have hn : ∀ t, t₀ ≤ t → frob (net (W t)) (net (W t)) ≤ growthBound p W t₀ t ^ 2 := fun t ht => by
    rw [frob_self_eq_sq]
    exact pow_le_pow_left₀ (schatten_nonneg _ _) (hSp.net_le_growthBound hp hS ht₀ ht) 2
  intro a ha b hb hab
  have ha' : t₀ ≤ a := ha
  refine ac_mono (f := fun t => pot M c (W t) / growthBound p W t₀ t + c * growthBound p W t₀ t / 2) hab ?_ ?_
  · have h1 : AbsolutelyContinuousOnInterval (fun t => pot M c (W t)) a b :=
      (isAC_pot M c hG.1).on (ht₀.trans ha') hab
    have h2 : AbsolutelyContinuousOnInterval (fun t => (growthBound p W t₀ t)⁻¹) a b := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      intro t ht
      rw [uIcc_of_le hab] at ht
      exact (contDiff_growthBound p W t₀).contDiffWithinAt.inv (hρ t (ha'.trans ht.1)).ne'
    have h3 : AbsolutelyContinuousOnInterval (fun t => c * growthBound p W t₀ t / 2) a b :=
      ((contDiff_const.mul (contDiff_growthBound p W t₀)).div_const 2).contDiffOn.absolutelyContinuousOnInterval
    exact (h1.fun_mul h2).fun_add h3
  · filter_upwards [ae_Ioo_of_ae (hG.ae_hasDerivAt_pot hp) (ht₀.trans ha') (b := b)] with t ht htab
    have hta : t₀ ≤ t := ha'.trans htab.1.le
    have h1 := ht htab
    have h2 := hasDerivAt_growthBound (p := p) (W := W) (t₀ := t₀) (t := t) fun l => (hτ t hta l).ne'
    refine ⟨_, (h1.div h2 (hρ t hta).ne').add ((h2.const_mul c).div_const 2), ?_⟩
    set ρ := growthBound p W t₀ t
    set σ := ∑ l, (t - t₀ + schatten (p l) (lay (W t₀) l))⁻¹
    have hσ : 0 ≤ σ := Finset.sum_nonneg fun l _ => (inv_pos.2 (hτ t hta l)).le
    have hr : frob (res M c (W t)) (net (W t)) * σ ≤ rate p M c (W t) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => le_dnorm_grad (hp l) _ _ l (hτ t hta l) (hSp.schatten_le hp ht₀ hta l)
    have hD : frob (res M c (W t)) (net (W t)) = pot M c (W t) - c * frob (net (W t)) (net (W t)) / 2 := by
      rw [res, frob_sub_left, frob_smul_left, pot]; ring
    have hρt := hρ t hta
    have hnt := hn t hta
    have e : (rate p M c (W t) * ρ - pot M c (W t) * (σ * ρ)) / ρ ^ 2 + c * (σ * ρ) / 2 =
        ((rate p M c (W t) - pot M c (W t) * σ) + c * σ * ρ ^ 2 / 2) / ρ := by field_simp
    rw [e]
    apply div_nonneg _ hρt.le
    rw [hD] at hr
    have h5 := mul_le_mul_of_nonneg_left hnt (mul_nonneg hc hσ)
    nlinarith

theorem align_eq (p : Fin L → ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : ℝ → Layers h) (t : ℝ) :
    align p M (W t) = frob M (net (W t)) / growthBound p W t t := by
  rw [align, growthBound]
  simp only [sub_self, zero_add]

/-- The growth of `⟨M, P⟩`, in place of the lower bounds of Lemma 6 of the written proof. -/
theorem GFlow.growth {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p = 1 / 2)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ} (hc : 0 ≤ c) {W : ℝ → Layers h} (hG : GFlow p M c W)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hne : ∀ l, lay (W a) l ≠ 0) :
    align p M (W a) * growthBound p W a b - c * growthBound p W a b ^ 2 / 2 +
      c * schatten 2 (net (W b)) ^ 2 / 2 ≤ frob M (net (W b)) := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  have h1 := certificate hp hS hc hG ha hne self_mem_Ici (show b ∈ Ici a from hab) hab
  have hρ₀ := growthBound_pos hp0 hne le_rfl
  have hρt := growthBound_pos hp0 hne hab
  have h0 : frob (net (W a)) (net (W a)) ≤ growthBound p W a a ^ 2 := by
    rw [frob_self_eq_sq]
    exact pow_le_pow_left₀ (schatten_nonneg _ _) ((hG.speed hp).net_le_growthBound hp hS ha le_rfl) 2
  have h3 : align p M (W a) ≤ pot M c (W b) / growthBound p W a b + c * growthBound p W a b / 2 := by
    refine le_trans ?_ h1
    rw [align_eq]
    simp only [pot]
    rw [div_add' _ _ _ hρ₀.ne']
    refine div_le_div_of_nonneg_right ?_ hρ₀.le
    have := mul_le_mul_of_nonneg_left h0 hc
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h3 hρt.le
  have h6 : growthBound p W a b * (pot M c (W b) / growthBound p W a b + c * growthBound p W a b / 2) =
      pot M c (W b) + c * growthBound p W a b ^ 2 / 2 := by field_simp
  rw [h6, pot, frob_self_eq_sq] at h5
  linarith

/-- The distance to the ray through `M` while `ρ ≤ ‖M‖_F`. -/
theorem GFlow.dist_le {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p = 1 / 2)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0) {W : ℝ → Layers h} (hG : GFlow p M 1 W)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (hne : ∀ l, lay (W t₀) l ≠ 0)
    (hle : growthBound p W t₀ t ≤ schatten 2 M) :
    schatten 2 (net (W t) - (growthBound p W t₀ t / schatten 2 M) • M) ^ 2 ≤
      2 * growthBound p W t₀ t ^ 2 * (1 - align p M (W t₀) / schatten 2 M) := by
  have hm : 0 < schatten 2 M := schatten_pos (by norm_num) hM
  have h4 := hG.growth hp hS zero_le_one ht₀ ht hne
  have hnt : schatten 2 (net (W t)) ^ 2 ≤ growthBound p W t₀ t ^ 2 :=
    pow_le_pow_left₀ (schatten_nonneg _ _) ((hG.speed hp).net_le_growthBound hp hS ht₀ ht) 2
  have hρt := growthBound_pos (fun l => (zero_lt_one.trans (hp l)).ne') hne ht
  rw [← frob_self_eq_sq, frob_sub_self, frob_smul_left, frob_smul_right, frob_smul_right, frob_self_eq_sq M,
    frob_self_eq_sq (net (W t)), frob_comm (net (W t)) M]
  set ρ := growthBound p W t₀ t
  set m := schatten 2 M
  set J := align p M (W t₀)
  set n := schatten 2 (net (W t)) ^ 2
  set a := frob M (net (W t))
  have h7 : 0 ≤ (1 - ρ / m) * (ρ ^ 2 - n) :=
    mul_nonneg (sub_nonneg.2 ((div_le_one hm).2 hle)) (by linarith)
  have h8 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * (ρ / m) by positivity)
  have e1 : ρ / m * (ρ / m * m ^ 2) = ρ ^ 2 := by field_simp
  have e2 : 2 * (ρ / m) * (J * ρ - 1 * ρ ^ 2 / 2 + 1 * n / 2) =
    2 * ρ ^ 2 * (J / m) - ρ / m * ρ ^ 2 + ρ / m * n := by field_simp
  rw [e1]
  rw [e2] at h8
  nlinarith

/-- The distance to the straight line also after `ρ` has reached `‖M‖_F`. -/
theorem GFlow.dist_line_le {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p = 1 / 2)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0) {W : ℝ → Layers h} (hG : GFlow p M 1 W)
    {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (hne : ∀ l, lay (W t₀) l ≠ 0)
    (hle : growthBound p W t₀ t₀ ≤ schatten 2 M) :
    schatten 2 (net (W t) - min 1 (growthBound p W t₀ t / schatten 2 M) • M) ≤
      √(2 * (1 - align p M (W t₀) / schatten 2 M)) * schatten 2 M := by
  set m := schatten 2 M with hmdef
  have hm : 0 < m := schatten_pos (by norm_num) hM
  have hJ : 0 ≤ 2 * (1 - align p M (W t₀) / m) := by
    have := (div_le_one hm).2 (align_le hp hS M (W t₀))
    linarith
  have key : ∀ t, t₀ ≤ t → growthBound p W t₀ t ≤ m →
      schatten 2 (net (W t) - (growthBound p W t₀ t / m) • M) ≤ √(2 * (1 - align p M (W t₀) / m)) * m := by
    intro t ht hρ
    have h1 := hG.dist_le hp hS hM ht₀ ht hne hρ
    have hρ0 := growthBound_pos (fun l => (zero_lt_one.trans (hp l)).ne') hne ht
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hJ]
    refine h1.trans ?_
    have : growthBound p W t₀ t ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hρ0.le hρ 2
    calc _ = 2 * (1 - align p M (W t₀) / m) * growthBound p W t₀ t ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hJ
  by_cases hρ : growthBound p W t₀ t ≤ m
  · rw [min_eq_right ((div_le_one hm).2 hρ)]
    exact key t ht hρ
  · push Not at hρ
    rw [min_eq_left ((one_le_div hm).2 hρ.le), one_smul]
    obtain ⟨t₁, ht₁, hρ₁⟩ := intermediate_value_Icc ht (contDiff_growthBound p W t₀).continuous.continuousOn
      (show m ∈ Icc _ _ from ⟨hle, hρ.le⟩)
    have h1 := key t₁ ht₁.1 hρ₁.le
    rw [hρ₁, div_self hm.ne', one_smul] at h1
    refine le_trans ?_ h1
    have h2 := hG.mono_pot hp (ht₀.trans ht₁.1) ht₁.2
    have h3 : ∀ t, schatten 2 (net (W t) - M) ^ 2 = frob M M - 2 * pot M 1 (W t) := fun t => by
      rw [← frob_self_eq_sq, frob_sub_self, pot, frob_comm (net (W t)) M]; ring
    refine le_of_sq_le_sq ?_ (schatten_nonneg _ _)
    rw [h3, h3]; linarith

/-- Compares the growth bound with powers of the time. -/
theorem growthBound_bounds {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {W : ℝ → Layers h} (hS : Speed p W) {t₀ t b : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) (hb : ∀ l, schatten (p l) (lay (W 0) l) ≤ b) :
    (t - t₀) ^ L ≤ growthBound p W t₀ t ∧ growthBound p W t₀ t ≤ (t + b) ^ L := by
  constructor
  · calc (t - t₀) ^ L = ∏ _l : Fin L, (t - t₀) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.2 ht) fun l _ =>
          le_add_of_nonneg_right (schatten_nonneg _ _)
  · calc growthBound p W t₀ t ≤ ∏ _l : Fin L, (t + b) := by
          refine Finset.prod_le_prod₀ (fun l _ => add_nonneg (sub_nonneg.2 ht) (schatten_nonneg _ _)) fun l _ => ?_
          linarith [hS.schatten_le hp le_rfl ht₀ l, hb l]
      _ = _ := by simp

end SteepestDescentDeepLinearNetworksAttainsSpeed
