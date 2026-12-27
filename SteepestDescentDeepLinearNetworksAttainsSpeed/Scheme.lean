/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Limits
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Step schemes

For `1 < p ≤ ∞`: a scheme that moves by small steps in directions of almost steepest ascent, from
convergent starting points, converges along a subsequence to a solution as the steps tend to zero.
This gives the existence of solutions, also inside a linear space of weights that contains a
steepest direction at each of its points.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- The positions of a scheme with step `d` and directions `X`, after `k` steps from `w`. -/
def orbit (d : ℝ) (X : Layers h → Layers h) (w : Layers h) (k : ℕ) : Layers h :=
  (fun x => x + d • X x)^[k] w

theorem orbit_succ (d : ℝ) (X : Layers h → Layers h) (w : Layers h) (k : ℕ) :
    orbit d X w (k + 1) = orbit d X w k + d • X (orbit d X w k) :=
  Function.iterate_succ_apply' _ _ _

/-- The scheme as a curve that is constant during each step. -/
def stepCurve (d : ℝ) (X : Layers h → Layers h) (w : Layers h) (t : ℝ) : Layers h := orbit d X w ⌊t / d⌋₊

theorem stepCurve_zero (d : ℝ) (X : Layers h → Layers h) (w : Layers h) : stepCurve d X w 0 = w := by
  simp [stepCurve, orbit]

theorem orbit_sub_le {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {d : ℝ} (hd : 0 ≤ d) {X : Layers h → Layers h}
    (hX : ∀ x l, schatten (p l) (lay (X x) l) ≤ 1) (w : Layers h) (k j : ℕ) (l : Fin L) :
    schatten (p l) (lay (orbit d X w (k + j)) l - lay (orbit d X w k) l) ≤ j * d := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  induction j with
  | zero => simp [schatten_zero (hp0 _)]
  | succ j ih =>
    have h1 : lay (orbit d X w (k + (j + 1))) l - lay (orbit d X w k) l =
        (lay (orbit d X w (k + j)) l - lay (orbit d X w k) l) + d • lay (X (orbit d X w (k + j))) l := by
      rw [← add_assoc, orbit_succ]
      ext a b
      simp [lay]; ring
    rw [h1]
    refine (schatten_add_le (hp _) _ _).trans ?_
    rw [schatten_smul (hp0 _) hd]
    have h2 := mul_le_mul_of_nonneg_left (hX (orbit d X w (k + j)) l) hd
    push_cast
    linarith

theorem stepCurve_near {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {d : ℝ} (hd : 0 < d) {X : Layers h → Layers h}
    (hX : ∀ x l, schatten (p l) (lay (X x) l) ≤ 1) (w : Layers h) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (l : Fin L) :
    schatten (p l) (lay (stepCurve d X w t) l - lay (stepCurve d X w s) l) ≤ t - s + d := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.floor_le_floor (div_le_div_of_nonneg_right hst hd.le))
  have h1 := orbit_sub_le hp hd.le hX w ⌊s / d⌋₊ j l
  rw [← hj] at h1
  refine h1.trans ?_
  have h2 : ((⌊t / d⌋₊ : ℕ) : ℝ) * d ≤ t := by
    rw [← le_div_iff₀ hd]; exact Nat.floor_le (div_nonneg (hs.trans hst) hd.le)
  have h3 : s < ((⌊s / d⌋₊ : ℕ) + 1 : ℝ) * d := by
    rw [← div_lt_iff₀ hd]; exact Nat.lt_floor_add_one _
  rw [hj] at h2
  push_cast at h2
  linarith

theorem measurable_stepCurve (d : ℝ) (X : Layers h → Layers h) (w : Layers h) (f : Layers h → ℝ) :
    Measurable fun t => f (stepCurve d X w t) :=
  (measurable_from_nat (f := fun k => f (orbit d X w k))).comp
    (Nat.measurable_floor.comp (measurable_id.div_const d))

/-- One step of the scheme in the energy form. -/
theorem pot_step {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c R : ℝ)
    {η : ℝ} (hη : 0 < η) : ∃ d₀ > (0 : ℝ), ∀ x X : Layers h, ‖x‖ ≤ R → (∀ l, schatten (p l) (lay X l) ≤ 1) →
      ∀ d ∈ Icc (0 : ℝ) d₀, d * (dpot M c x X - η) ≤ pot M c (x + d • X) - pot M c x := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  set B := layBound h
  have hB : 0 ≤ B := layBound_nonneg h
  have hK : IsCompact ((Metric.closedBall (0 : Layers h) (R + B)) ×ˢ (Metric.closedBall (0 : Layers h) B)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hF : Continuous fun q : Layers h × Layers h => dpot M c q.1 q.2 := by
    have h1 : Continuous fun q : Layers h × Layers h => ((c, q.1), q.2) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    have h2 := (continuous_dpot M).comp h1
    exact h2
  obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hF.continuousOn) η hη
  refine ⟨min 1 (ρ / (2 * (B + 1))), lt_min one_pos (by positivity), fun x X hx hX d hd => ?_⟩
  have hXn : ‖X‖ ≤ B := by simpa using norm_le_of_schatten hp0 zero_le_one hX
  have hder : ∀ s, HasDerivAt (fun s => pot M c (x + s • X)) (dpot M c (x + s • X) X) s := fun s =>
    hasDerivAt_pot M c (W := fun s => x + s • X) fun l i j => by
      simpa using ((hasDerivAt_id s).mul_const (X l i j)).const_add (x l i j)
  have hbd : ∀ s ∈ Icc (0 : ℝ) d, dpot M c x X - η ≤ dpot M c (x + s • X) X := by
    intro s hs
    have hs1 : s ≤ 1 := hs.2.trans (hd.2.trans (min_le_left _ _))
    have hsX : ‖s • X‖ ≤ s * B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_left hXn hs.1
    have h1 : ‖x + s • X‖ ≤ R + B := (norm_add_le _ _).trans
      (add_le_add hx (hsX.trans (mul_le_of_le_one_left hB hs1)))
    have h2 := hu (x + s • X, X) ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 hXn⟩ (x, X)
      ⟨mem_closedBall_zero_iff.2 (hx.trans (le_add_of_nonneg_right hB)), mem_closedBall_zero_iff.2 hXn⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, add_sub_cancel_left]
        refine hsX.trans_lt ?_
        have h3 : s ≤ ρ / (2 * (B + 1)) := hs.2.trans (hd.2.trans (min_le_right _ _))
        calc s * B ≤ ρ / (2 * (B + 1)) * (B + 1) := mul_le_mul h3 (by linarith) hB (by positivity)
          _ = ρ / 2 := by field_simp
          _ < ρ := by linarith)
    rw [Real.dist_eq] at h2
    linarith [(abs_lt.1 h2).1]
  have h1 := (convex_Icc (0 : ℝ) d).mul_sub_le_image_sub_of_le_deriv
    (f := fun s => pot M c (x + s • X)) (C := dpot M c x X - η)
    (fun s _ => (hder s).continuousAt.continuousWithinAt)
    (fun s _ => (hder s).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hder s).deriv]; exact hbd s (interior_subset hs))
    0 ⟨le_rfl, hd.1⟩ d ⟨hd.1, le_rfl⟩ hd.1
  simp only [sub_zero, zero_smul, add_zero] at h1
  rw [mul_comm]
  exact h1

/-- The energy form along a scheme. -/
theorem integral_stepCurve {d : ℝ} (hd : 0 < d) (X : Layers h → Layers h) (w : Layers h) (f : Layers h → ℝ)
    (K : ℕ) {t : ℝ} (ht : (K : ℝ) * d ≤ t) (ht' : t ≤ (K + 1) * d) :
    IntervalIntegrable (fun s => f (stepCurve d X w s)) volume 0 t ∧
    ∫ s in (0 : ℝ)..t, f (stepCurve d X w s) =
      ∑ k ∈ Finset.range K, d * f (orbit d X w k) + (t - K * d) * f (orbit d X w K) := by
  have hcell : ∀ (k : ℕ) (b : ℝ), (k : ℝ) * d ≤ b → b ≤ (k + 1) * d →
      IntervalIntegrable (fun s => f (stepCurve d X w s)) volume (k * d) b ∧
      ∫ s in (k * d : ℝ)..b, f (stepCurve d X w s) = (b - k * d) * f (orbit d X w k) := by
    intro k b hb hb'
    have h1 : ∀ᵐ s : ℝ, s ∈ uIoc (k * d) b → f (orbit d X w k) = f (stepCurve d X w s) := by
      have h0 : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
      filter_upwards [h0] with s hs hmem
      rw [uIoc_of_le hb] at hmem
      have h2 : ⌊s / d⌋₊ = k := by
        rw [Nat.floor_eq_iff (div_nonneg ((mul_nonneg (Nat.cast_nonneg k) hd.le).trans hmem.1.le) hd.le)]
        constructor
        · rw [le_div_iff₀ hd]; exact hmem.1.le
        · rw [div_lt_iff₀ hd]; exact (lt_of_le_of_ne hmem.2 hs).trans_le hb'
      rw [stepCurve, h2]
    constructor
    · exact (intervalIntegrable_const (c := f (orbit d X w k))).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).2 h1)
    · rw [← intervalIntegral.integral_congr_ae h1, intervalIntegral.integral_const, smul_eq_mul]
  have hK : ∀ K : ℕ, IntervalIntegrable (fun s => f (stepCurve d X w s)) volume 0 (K * d) ∧
      ∫ s in (0 : ℝ)..(K * d), f (stepCurve d X w s) = ∑ k ∈ Finset.range K, d * f (orbit d X w k) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have h1 := hcell K ((K + 1 : ℕ) * d) (by push_cast; nlinarith) (by push_cast; exact le_rfl)
      refine ⟨ih.1.trans h1.1, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 h1.1, ih.2, h1.2, Finset.sum_range_succ]
      push_cast; ring
  have h1 := hcell K t ht ht'
  exact ⟨(hK K).1.trans h1.1, by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hK K).1 h1.1, (hK K).2, h1.2]⟩

/-- The compactness step for schemes, in place of the existence theorem for differential inclusions. -/
theorem scheme_limit {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0)) {X : ℕ → Layers h → Layers h}
    (hX : ∀ n x l, schatten (p l) (lay (X n x) l) ≤ 1)
    (happ : ∀ R η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x, ‖x‖ ≤ R → rate p M c x - η ≤ dpot M c x (X n x))
    {w : ℕ → Layers h} {w₀ : Layers h} (hw : Tendsto w atTop (𝓝 w₀)) :
    ∃ (φ : ℕ → ℕ) (Y : ℝ → Layers h), StrictMono φ ∧ GFlow p M c Y ∧ Y 0 = w₀ ∧
      ∀ T : ℝ, TendstoUniformlyOn (fun n => stepCurve (d (φ n)) (X (φ n)) (w (φ n))) Y atTop (Icc 0 T) := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  have hs : NearSpeed p (fun n => stepCurve (d n) (X n) (w n)) d := fun n s t h1 h2 l =>
    stepCurve_near hp (hd n) (hX n) (w n) h1 h2 l
  obtain ⟨φ, Y, hφ, hY, hY0, hu⟩ := exists_limit hp0 _ d hd0 (fun n => (hd n).le) hs w₀
    (by simpa only [stepCurve_zero] using hw)
  refine ⟨φ, Y, hφ, ?_, hY0, hu⟩
  obtain ⟨R0, hR0⟩ := hw.norm.bddAbove_range
  obtain ⟨R1, hR1⟩ := hd0.bddAbove_range
  have hbd : ∀ T : ℝ, ∀ n, ∀ t ∈ Icc 0 T, ‖stepCurve (d n) (X n) (w n) t‖ ≤ R0 + layBound h * (T + R1) := by
    intro T n t ht
    have h1 := hs.norm_sub_le hp0 (fun n => (hd n).le) n le_rfl ht.1
    rw [stepCurve_zero, sub_zero, abs_of_nonneg ht.1] at h1
    have h2 : ‖w n‖ ≤ R0 := hR0 ⟨n, rfl⟩
    have h3 : d n ≤ R1 := hR1 ⟨n, rfl⟩
    have h4 := norm_le_norm_add_norm_sub' (stepCurve (d n) (X n) (w n) t) (w n)
    have h5 : layBound h * (t + d n) ≤ layBound h * (T + R1) :=
      mul_le_mul_of_nonneg_left (add_le_add ht.2 h3) (layBound_nonneg h)
    linarith
  refine (energy_of_limit hp M (c := fun _ => c) tendsto_const_nhds hY
    (fun t ht => (hu t).tendsto_at ⟨ht, le_rfl⟩)
    (fun n t _ => (measurable_stepCurve _ _ _ (rate p M c)).aestronglyMeasurable)
    (fun T _ => ⟨_, fun n t ht => hbd T (φ n) t ht⟩) fun t ht => ?_).gflow hp
  set z := fun n => stepCurve (d n) (X n) (w n) with hz
  set E : ℕ → ℝ := fun n => (∫ s in (0 : ℝ)..t, rate p M c (z n s)) - (pot M c (z n t) - pot M c (z n 0)) with hE
  refine ⟨fun n => max 0 (E (φ n)), ?_, Eventually.of_forall fun n => by
    have := le_max_right 0 (E (φ n))
    simp only [hE] at this ⊢
    linarith⟩
  suffices hmain : ∀ η > 0, ∀ᶠ n in atTop, E n ≤ η by
    have h1 : Tendsto (fun n => max 0 (E n)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [hmain (η / 2) (by positivity)] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
      exact max_lt hη (by linarith)
    exact h1.comp hφ.tendsto_atTop
  intro η hη
  set R := R0 + layBound h * (t + R1) with hR
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Layers h) R).exists_bound_of_continuousOn
    (continuous_rate_right hp M c).continuousOn
  set η' := η / (4 * (t + 1)) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨d₀, hd₀, hstep⟩ := pot_step hp M c R hη'0
  have hBp : 0 < |B| + 1 := by positivity
  filter_upwards [happ R η' hη'0, hd0.eventually (gt_mem_nhds hd₀),
    hd0.eventually (gt_mem_nhds (show 0 < η / (4 * (|B| + 1)) by positivity))] with n h1 h2 h3
  set K := ⌊t / d n⌋₊ with hKdef
  have hKt : (K : ℝ) * d n ≤ t := by
    rw [← le_div_iff₀ (hd n)]; exact Nat.floor_le (div_nonneg ht (hd n).le)
  have hKt' : t ≤ (K + 1) * d n := by
    rw [← div_le_iff₀ (hd n)]; exact (Nat.lt_floor_add_one _).le
  have hint := (integral_stepCurve (hd n) (X n) (w n) (rate p M c) K hKt hKt').2
  have horb : ∀ k ≤ K, ‖orbit (d n) (X n) (w n) k‖ ≤ R := by
    intro k hk
    have h4 : ⌊(k * d n) / d n⌋₊ = k := by rw [mul_div_cancel_right₀ _ (hd n).ne', Nat.floor_natCast]
    have h5 : (k : ℝ) * d n ≤ t :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (hd n).le).trans hKt
    have := hbd t n (k * d n) ⟨mul_nonneg (Nat.cast_nonneg k) (hd n).le, h5⟩
    rwa [stepCurve, h4] at this
  have hsum : ∀ k ≤ K, ∑ j ∈ Finset.range k, d n * rate p M c (orbit (d n) (X n) (w n) j) - k * d n * (2 * η') ≤
      pot M c (orbit (d n) (X n) (w n) k) - pot M c (w n) := by
    intro k
    induction k with
    | zero => intro _; simp [orbit]
    | succ k ih =>
      intro hk
      have h4 := ih (by omega)
      have h5 := horb k (by omega)
      have h6 := hstep _ (X n (orbit (d n) (X n) (w n) k)) h5 (hX n _) (d n) ⟨(hd n).le, h2.le⟩
      rw [← orbit_succ] at h6
      have h7 := mul_le_mul_of_nonneg_left (h1 _ h5) (hd n).le
      rw [Finset.sum_range_succ]
      push_cast
      nlinarith
  have h4 := hsum K le_rfl
  have h5 : rate p M c (orbit (d n) (X n) (w n) K) ≤ |B| + 1 := by
    have := hB _ (mem_closedBall_zero_iff.2 (horb K le_rfl))
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (rate p M c (orbit (d n) (X n) (w n) K)), le_abs_self B]
  have h6 : (t - K * d n) * rate p M c (orbit (d n) (X n) (w n) K) ≤ η / 4 := by
    calc _ ≤ η / (4 * (|B| + 1)) * (|B| + 1) :=
          mul_le_mul (by linarith) h5 (rate_nonneg _ _ _ _) (by positivity)
      _ = η / 4 := by field_simp
  have h7 : K * d n * (2 * η') ≤ η / 2 := by
    calc K * d n * (2 * η') ≤ (t + 1) * (2 * η') := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = η / 2 := by rw [hη']; field_simp; ring
  simp only [hE, hz]
  rw [hint, stepCurve_zero, stepCurve, ← hKdef]
  linarith

/-- Existence of solutions, also inside invariant spaces of weights. -/
theorem exists_gflow_mem {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ)
    (D : Submodule ℝ (Layers h)) (hD : ∀ x ∈ D, ∃ X ∈ D, (∀ l, schatten (p l) (lay X l) ≤ 1) ∧
      rate p M c x ≤ dpot M c x X) {w : Layers h} (hw : w ∈ D) :
    ∃ Y : ℝ → Layers h, GFlow p M c Y ∧ Y 0 = w ∧ ∀ t, 0 ≤ t → Y t ∈ D := by
  classical
  choose! X hXD hX1 hX2 using hD
  have hsd : ∀ x : Layers h, (∀ l, schatten (p l) (lay (fun l => (sdir (p l) (grad (res M c x) x l) : Matrix _ _ ℝ)) l) ≤ 1) ∧
      rate p M c x ≤ dpot M c x (fun l => (sdir (p l) (grad (res M c x) x l) : Matrix _ _ ℝ)) := fun x =>
    ⟨fun l => (sdir_spec (hp _) _).1, Finset.sum_le_sum fun l _ => (sdir_spec (hp _) _).2.ge⟩
  set X' : Layers h → Layers h := fun x => if x ∈ D then X x else
    fun l => (sdir (p l) (grad (res M c x) x l) : Matrix _ _ ℝ) with hX'
  have e1 : ∀ x l, schatten (p l) (lay (X' x) l) ≤ 1 := by
    intro x l
    by_cases hx : x ∈ D
    · simp only [hX', hx]; exact hX1 x hx l
    · simp only [hX', hx]; exact (hsd x).1 l
  have e2 : ∀ x, rate p M c x ≤ dpot M c x (X' x) := by
    intro x
    by_cases hx : x ∈ D
    · simp only [hX', hx]; exact hX2 x hx
    · simp only [hX', hx]; exact (hsd x).2
  have e3 : ∀ x ∈ D, X' x ∈ D := by
    intro x hx
    simp only [hX', hx]; exact hXD x hx
  obtain ⟨φ, Y, -, hY, hY0, hu⟩ := scheme_limit hp M c (d := fun n => 1 / ((n : ℝ) + 1))
    (fun n => by positivity) tendsto_one_div_add_atTop_nhds_zero_nat (X := fun _ => X') (fun _ => e1)
    (fun R η hη => Eventually.of_forall fun n x _ => by linarith [e2 x]) (w := fun _ => w) tendsto_const_nhds
  refine ⟨Y, hY, hY0, fun t ht => ?_⟩
  have hcl : IsClosed (D : Set (Layers h)) := D.closed_of_finiteDimensional
  refine hcl.mem_of_tendsto ((hu t).tendsto_at ⟨ht, le_rfl⟩) (Eventually.of_forall fun n => ?_)
  have : ∀ (d : ℝ) (k : ℕ), orbit d X' w k ∈ D := by
    intro d k
    induction k with
    | zero => exact hw
    | succ k ih =>
      rw [orbit_succ]
      refine D.add_mem ih (D.smul_mem _ ?_)
      exact e3 _ ih
  exact this _ _

theorem exists_gflow {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ)
    (w : Layers h) : ∃ Y : ℝ → Layers h, GFlow p M c Y ∧ Y 0 = w := by
  obtain ⟨Y, h1, h2, -⟩ := exists_gflow_mem hp M c ⊤ (fun x _ =>
    ⟨fun l => (sdir (p l) (grad (res M c x) x l) : Matrix _ _ ℝ), trivial, fun l => (sdir_spec (hp _) _).1,
      Finset.sum_le_sum fun l _ => (sdir_spec (hp _) _).2.ge⟩) (w := w) trivial
  exact ⟨Y, h1, h2⟩

end SteepestDescentDeepLinearNetworksAttainsSpeed
