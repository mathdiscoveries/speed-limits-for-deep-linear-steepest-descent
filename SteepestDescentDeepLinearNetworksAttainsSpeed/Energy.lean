/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Potential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The energy form of steepest ascent

For `1 < p ≤ ∞`, a curve solves layerwise steepest ascent on `[0, ∞)` exactly if it moves at most at unit speed and
the potential grows from time `0` at least by the integral of the largest rate. This form contains no derivative,
so it passes to limits.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- Layerwise steepest ascent of the potential with parameter `c`. -/
def GFlow (p : Fin L → ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) (W : ℝ → Layers h) : Prop :=
  IsPath W ∧ ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ l,
    IsSteepest (p l) (res M c (W t)) (W t) l (velocity W t l)

theorem flow_iff_gflow {p : Fin L → ℝ≥0∞} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {W : ℝ → Layers h} :
    Flow p M W ↔ GFlow p M 1 W := by
  simp only [Flow, GFlow, res, one_smul]

/-- Every layer moves at most at unit speed between any two times in `[0, ∞)`. -/
def Speed (p : Fin L → ℝ≥0∞) (W : ℝ → Layers h) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ l, schatten (p l) (lay (W t) l - lay (W s) l) ≤ t - s

/-- Unit speed, and growth of the potential from time `0` by at least the integral of the largest rate.
-/
def Energy (p : Fin L → ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) (W : ℝ → Layers h) : Prop :=
  Speed p W ∧ ∀ t : ℝ, 0 ≤ t → ∫ s in (0 : ℝ)..t, rate p M c (W s) ≤ pot M c (W t) - pot M c (W 0)

/-! ### Entries against norms -/

theorem abs_entry_le {m n : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0) (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    |A i j| ≤ √n * schatten p A := by
  have h1 : A i j ^ 2 ≤ frob A A := by
    rw [frob_eq_sum, sq]
    exact (Finset.single_le_sum (f := fun j => A i j * A i j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, A i j * A i j)
        (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Finset.mem_univ i))
  have h2 : frob A A ≤ n * schatten p A ^ 2 := by
    rw [← sum_sval_sq]
    calc ∑ i : Fin n, sval A i ^ 2 ≤ ∑ _i : Fin n, schatten p A ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (sval_nonneg _ _) (sval_le_schatten hp A i) 2
      _ = n * schatten p A ^ 2 := by simp
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (schatten_nonneg p A))
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact h1.trans h2

/-- A constant that bounds the norm of `Layers h` by the Schatten norms of the layers. -/
def layBound (h : Fin (L + 1) → ℕ) : ℝ := ∑ l : Fin L, √(h l.castSucc)

theorem layBound_nonneg (h : Fin (L + 1) → ℕ) : 0 ≤ layBound h :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem norm_le_of_schatten {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {c : ℝ} (hc : 0 ≤ c) {X : Layers h}
    (hX : ∀ l, schatten (p l) (lay X l) ≤ c) : ‖X‖ ≤ layBound h * c := by
  have h0 : 0 ≤ layBound h * c := mul_nonneg (layBound_nonneg h) hc
  refine (pi_norm_le_iff_of_nonneg h0).2 fun l => (pi_norm_le_iff_of_nonneg h0).2 fun i =>
    (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  rw [Real.norm_eq_abs]
  refine (abs_entry_le (hp _) (lay X l) i j).trans (mul_le_mul ?_ (hX l) (schatten_nonneg _ _) (layBound_nonneg h))
  exact Finset.single_le_sum (f := fun l : Fin L => √(h l.castSucc)) (fun _ _ => Real.sqrt_nonneg _)
    (Finset.mem_univ l)

theorem Speed.norm_sub_le {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {W : ℝ → Layers h} (hW : Speed p W) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : ‖W t - W s‖ ≤ layBound h * (t - s) :=
  norm_le_of_schatten hp (sub_nonneg.2 hst) (hW s t hs hst)

theorem Speed.lipschitzOnWith {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {W : ℝ → Layers h} (hW : Speed p W) :
    LipschitzOnWith (Real.toNNReal (layBound h)) W (Ici 0) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rw [Real.coe_toNNReal _ (layBound_nonneg h), dist_eq_norm, Real.dist_eq]
  rcases le_total s t with hst | hst
  · rw [← norm_neg, neg_sub, ← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.2 hst)]
    exact hW.norm_sub_le hp hs hst
  · rw [abs_of_nonneg (sub_nonneg.2 hst)]
    exact hW.norm_sub_le hp ht hst

theorem Speed.isPath {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {W : ℝ → Layers h} (hW : Speed p W) : IsPath W :=
  fun T hT => ((hW.lipschitzOnWith hp).mono (by
    rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).absolutelyContinuousOnInterval

theorem Speed.continuousOn {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {W : ℝ → Layers h} (hW : Speed p W) :
    ContinuousOn W (Ici 0) := (hW.lipschitzOnWith hp).continuousOn

/-! ### Derivatives along a path -/

theorem IsPath.ae_hasDerivAt {W : ℝ → Layers h} (hW : IsPath W) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ l i j,
      HasDerivAt (fun s => W s l i j) (velocity W t l i j) t := by
  have h1 := fun l => fun i => fun j => (hW.entry l i j).ae_differentiableAt
  have h2 : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ l i j, DifferentiableAt ℝ (fun s => W s l i j) t :=
    ae_all_iff.2 fun l => ae_all_iff.2 fun i => ae_all_iff.2 fun j => h1 l i j
  filter_upwards [h2] with t ht l i j
  exact (ht l i j).hasDerivAt

theorem ae_pos : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), 0 < t := by
  rw [ae_restrict_iff' measurableSet_Ici]
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [h0] with t ht h1
  exact lt_of_le_of_ne h1 (Ne.symm ht)

theorem deriv_le_of_right {f : ℝ → ℝ} {f' t c : ℝ} (hf : HasDerivAt f f' t)
    (h : ∀ s > t, f s - f t ≤ c * (s - t)) : f' ≤ c := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsGT_le_nhdsNE t)
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s - t := sub_pos.2 hs
  rw [slope_def_field, div_le_iff₀ hs']
  exact h s hs

theorem Speed.hasUnitSpeed {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {W : ℝ → Layers h} (hW : Speed p W) : HasUnitSpeed p W := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  filter_upwards [(hW.isPath hp0).ae_hasDerivAt, ae_pos] with t ht h0 l
  rw [schatten_le_iff (hp _) _ zero_le_one]
  intro G
  have h1 := hasDerivAt_frob (A := fun _ => G) (A' := 0) (B := fun s => lay (W s) l)
    (B' := lay (velocity W t) l) (fun i j => hasDerivAt_const t (G i j)) (ht l)
  rw [frob_zero_left, zero_add] at h1
  rw [one_mul]
  refine deriv_le_of_right h1 fun s hs => ?_
  rw [← frob_sub_right]
  exact (frob_le_mul (hp _) G _).trans (mul_le_mul_of_nonneg_left (hW t s h0.le (le_of_lt hs) l) (dnorm_nonneg _ G))

theorem speed_of_hasUnitSpeed {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {W : ℝ → Layers h} (hW : IsPath W)
    (hs : HasUnitSpeed p W) : Speed p W := by
  intro s t h0 hst l
  rw [schatten_le_iff (hp _) _ (sub_nonneg.2 hst)]
  intro G
  have h1 : IsAC fun s => frob G (lay (W s) l) :=
    isAC_frob (A := fun _ => G) (fun i j => IsAC.const _) (fun i j => hW.entry l i j)
  have h2 := h1.sub_le (c := dnorm (p l) G) h0 hst (by
    filter_upwards [hW.ae_hasDerivAt, hs] with t ht hst _
    have h1 := hasDerivAt_frob (A := fun _ => G) (A' := 0) (B := fun s => lay (W s) l)
      (B' := lay (velocity W t) l) (fun i j => hasDerivAt_const t (G i j)) (ht l)
    rw [h1.deriv, frob_zero_left, zero_add]
    exact frob_le_dnorm (hp _) G (hst l))
  rw [frob_sub_right, mul_comm]
  exact h2

theorem GFlow.hasUnitSpeed {p : Fin L → ℝ≥0∞} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ}
    {W : ℝ → Layers h} (hW : GFlow p M c W) : HasUnitSpeed p W := by
  filter_upwards [hW.2] with t ht l
  exact (ht l).1

theorem GFlow.speed {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ}
    {W : ℝ → Layers h} (hW : GFlow p M c W) : Speed p W :=
  speed_of_hasUnitSpeed hp hW.1 hW.hasUnitSpeed

/-- Along a solution the potential grows at the largest rate. -/
theorem GFlow.ae_hasDerivAt_pot {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {c : ℝ} {W : ℝ → Layers h} (hW : GFlow p M c W) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      HasDerivAt (fun s => pot M c (W s)) (rate p M c (W t)) t := by
  filter_upwards [hW.1.ae_hasDerivAt, hW.2] with t ht h2
  have h3 := (forall_isSteepest_iff hp M c (W t) (velocity W t)).1 h2
  have h4 := hasDerivAt_pot M c ht
  rwa [le_antisymm (dpot_le_rate hp M c (W t) h3.1) h3.2] at h4

theorem rate_nonneg (p : Fin L → ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) (W : Layers h) :
    0 ≤ rate p M c W := Finset.sum_nonneg fun _ _ => dnorm_nonneg _ _

theorem Speed.continuousOn_rate {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (c : ℝ) {W : ℝ → Layers h} (hW : Speed p W) : ContinuousOn (fun s => rate p M c (W s)) (Ici 0) := by
  have h2 := (continuous_rate_right hp M c).comp_continuousOn (hW.continuousOn fun l => (zero_lt_one.trans (hp l)).ne')
  exact h2

theorem Speed.intervalIntegrable_rate {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (c : ℝ) {W : ℝ → Layers h} (hW : Speed p W) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s => rate p M c (W s)) volume a b :=
  ((hW.continuousOn_rate hp M c).mono fun _ hx => (le_min ha hb).trans hx.1).intervalIntegrable

/-- The increments of the potential along a solution. -/
theorem GFlow.pot_sub {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ}
    {W : ℝ → Layers h} (hW : GFlow p M c W) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, rate p M c (W s) = pot M c (W b) - pot M c (W a) := by
  rw [← ((isAC_pot M c hW.1).on ha hab).integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  have h1 := hW.ae_hasDerivAt_pot hp
  rw [ae_restrict_iff' measurableSet_Ici] at h1
  filter_upwards [h1] with t ht hmem
  rw [uIoc_of_le hab] at hmem
  exact (ht (ha.trans hmem.1.le)).deriv.symm

theorem GFlow.energy {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ}
    {W : ℝ → Layers h} (hW : GFlow p M c W) : Energy p M c W :=
  ⟨hW.speed hp, fun _ ht => (hW.pot_sub hp le_rfl ht).le⟩

theorem Energy.gflow {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {c : ℝ}
    {W : ℝ → Layers h} (hW : Energy p M c W) : GFlow p M c W := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  have hpath := hW.1.isPath hp0
  have hu := hW.1.hasUnitSpeed hp
  refine ⟨hpath, ?_⟩
  have h1 : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), HasDerivAt (fun s => pot M c (W s))
      (dpot M c (W t) (velocity W t)) t ∧ dpot M c (W t) (velocity W t) ≤ rate p M c (W t) := by
    filter_upwards [hpath.ae_hasDerivAt, hu] with t ht h2
    exact ⟨hasDerivAt_pot M c ht, dpot_le_rate hp M c (W t) h2⟩
  have h2 : ∀ n : ℕ, ∀ᵐ t : ℝ, t ∈ Ioc (0 : ℝ) n →
      rate p M c (W t) - deriv (fun s => pot M c (W s)) t = 0 := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hac := (isAC_pot M c hpath).on le_rfl hn
    have hi : IntervalIntegrable (fun t => rate p M c (W t) - deriv (fun s => pot M c (W s)) t) volume 0 n :=
      (hW.1.intervalIntegrable_rate hp M c le_rfl hn).sub hac.intervalIntegrable_deriv
    have h0 : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) n)),
        0 ≤ rate p M c (W t) - deriv (fun s => pot M c (W s)) t := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      rw [ae_restrict_iff' measurableSet_Ici] at h1
      filter_upwards [h1] with t ht hmem
      obtain ⟨h2, h3⟩ := ht hmem.1.le
      rw [h2.deriv]
      exact sub_nonneg.2 h3
    have h3 : ∫ t in (0 : ℝ)..n, (rate p M c (W t) - deriv (fun s => pot M c (W s)) t) = 0 := by
      refine le_antisymm ?_ (intervalIntegral.integral_nonneg_of_ae_restrict hn ?_)
      · rw [intervalIntegral.integral_sub (hW.1.intervalIntegrable_rate hp M c le_rfl hn)
          hac.intervalIntegrable_deriv, hac.integral_deriv_eq_sub]
        exact sub_nonpos.2 (hW.2 n hn)
      · rwa [Measure.restrict_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))] at h0
    rw [intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hn h0 hi] at h3
    have := (ae_restrict_iff' measurableSet_Ioc).1 h3
    exact this
  rw [ae_restrict_iff' measurableSet_Ici] at h1 ⊢
  have hu' := (ae_restrict_iff' measurableSet_Ici).1 hu
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [h1, hu', ae_all_iff.2 h2, h0] with t ht h3 h4 h5 hmem
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have h6 := h4 n ⟨lt_of_le_of_ne hmem (Ne.symm h5), hn⟩
  rw [(ht hmem).1.deriv] at h6
  exact (forall_isSteepest_iff hp M c (W t) (velocity W t)).2 ⟨h3 hmem, (sub_eq_zero.1 h6).le⟩

end SteepestDescentDeepLinearNetworksAttainsSpeed
