/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Energy
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Limits of solutions

For exponents `1 < p_l ≤ ∞`: curves of weights on `[0, ∞)` that move at most at unit speed, up to an error that
tends to zero, and whose starting points converge have a subsequence that converges uniformly on bounded time
intervals, and limits of solutions with convergent parameters `c` are solutions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- Unit speed of a whole sequence of curves up to errors `δ n`. -/
def NearSpeed (p : Fin L → ℝ≥0∞) (z : ℕ → ℝ → Layers h) (δ : ℕ → ℝ) : Prop :=
  ∀ n s t, 0 ≤ s → s ≤ t → ∀ l, schatten (p l) (lay (z n t) l - lay (z n s) l) ≤ t - s + δ n

theorem NearSpeed.norm_sub_le {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {z : ℕ → ℝ → Layers h} {δ : ℕ → ℝ}
    (hz : NearSpeed p z δ) (hδ0 : ∀ n, 0 ≤ δ n) (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖z n t - z n s‖ ≤ layBound h * (|t - s| + δ n) := by
  have h1 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ‖z n b - z n a‖ ≤ layBound h * (|b - a| + δ n) := by
    intro a b ha hab
    rw [abs_of_nonneg (sub_nonneg.2 hab)]
    exact norm_le_of_schatten hp (add_nonneg (sub_nonneg.2 hab) (hδ0 n)) (hz n a b ha hab)
  rcases le_total s t with hst | hst
  · exact h1 s t hs hst
  · rw [norm_sub_rev, abs_sub_comm]
    exact h1 t s ht hst

theorem exists_limit {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) (z : ℕ → ℝ → Layers h) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ n, 0 ≤ δ n) (hz : NearSpeed p z δ) (w : Layers h)
    (h0 : Tendsto (fun n => z n 0) atTop (𝓝 w)) :
    ∃ (φ : ℕ → ℕ) (Y : ℝ → Layers h), StrictMono φ ∧ Speed p Y ∧ Y 0 = w ∧
      ∀ T : ℝ, TendstoUniformlyOn (fun n => z (φ n)) Y atTop (Icc 0 T) := by
  set C := layBound h with hC
  have hC0 : 0 ≤ C := layBound_nonneg h
  have hzn := fun n {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) => hz.norm_sub_le hp hδ0 n hs ht
  obtain ⟨R0, hR0⟩ := h0.norm.bddAbove_range
  obtain ⟨R1, hR1⟩ := hδ.bddAbove_range
  have hb : ∀ n (t : ℝ), 0 ≤ t → ‖z n t‖ ≤ R0 + C * (t + R1) := by
    intro n t ht
    have h1 := hzn n le_rfl ht
    have h2 : ‖z n 0‖ ≤ R0 := hR0 ⟨n, rfl⟩
    have h3 : δ n ≤ R1 := hR1 ⟨n, rfl⟩
    rw [sub_zero, abs_of_nonneg ht] at h1
    have h4 := norm_le_norm_add_norm_sub' (z n t) (z n 0)
    have h5 : C * (t + δ n) ≤ C * (t + R1) := mul_le_mul_of_nonneg_left (by linarith) hC0
    linarith
  -- a subsequence that converges at all nonnegative rational times
  set K : Set (ℚ → Layers h) := Set.pi univ fun q => Metric.closedBall 0 (R0 + C * (|(q : ℝ)| + R1))
  have hK : IsCompact K := isCompact_univ_pi fun q => isCompact_closedBall _ _
  have hx : ∀ n, (fun q : ℚ => z n |(q : ℝ)|) ∈ K := fun n q _ => by
    rw [mem_closedBall_zero_iff]
    exact hb n _ (abs_nonneg _)
  obtain ⟨g, -, φ, hφ, hg⟩ := hK.tendsto_subseq hx
  have hgq : ∀ q : ℚ, Tendsto (fun n => z (φ n) |(q : ℝ)|) atTop (𝓝 (g q)) := fun q =>
    (tendsto_pi_nhds.1 hg) q
  have hδφ : Tendsto (fun n => δ (φ n)) atTop (𝓝 0) := hδ.comp hφ.tendsto_atTop
  -- convergence at all nonnegative times
  have hall : ∀ t : ℝ, 0 ≤ t → ∃ y, Tendsto (fun n => z (φ n) t) atTop (𝓝 y) := by
    intro t ht
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun η hη => ?_)
    have hC1 : 0 < C + 1 := by linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + η / (16 * (C + 1)) by
      have : 0 < η / (16 * (C + 1)) := by positivity
      linarith)
    have hq0 : 0 ≤ (q : ℝ) := ht.trans hq1.le
    have e1 := Metric.cauchySeq_iff'.1 (hgq q).cauchySeq (η / 4) (by positivity)
    obtain ⟨N1, hN1⟩ := e1
    obtain ⟨N2, hN2⟩ := eventually_atTop.1
      (hδφ.eventually (gt_mem_nhds (show 0 < η / (16 * (C + 1)) by positivity)))
    set N := max N1 N2
    have hcl : ∀ n ≥ N, ‖z (φ n) t - z (φ n) (|(q : ℝ)|)‖ ≤ η / 8 := by
      intro n hn
      refine (hzn (φ n) (abs_nonneg _) ht).trans ?_
      have h1 : |t - (|(q : ℝ)|)| ≤ η / (16 * (C + 1)) := by
        rw [abs_of_nonneg hq0, abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      have h2 := (hN2 n (le_trans (le_max_right _ _) hn)).le
      calc C * (|t - (|(q : ℝ)|)| + δ (φ n)) ≤ (C + 1) * (η / (16 * (C + 1)) + η / (16 * (C + 1))) := by
            refine mul_le_mul (by linarith) (add_le_add h1 h2) (add_nonneg (abs_nonneg _) (hδ0 _)) hC1.le
        _ = η / 8 := by field_simp; ring
    refine ⟨N, fun n hn => ?_⟩
    have a1 := hcl n hn
    have a2 := hcl N le_rfl
    have a3 := hN1 n (le_trans (le_max_left _ _) hn)
    have a4 := hN1 N (le_max_left _ _)
    rw [dist_eq_norm] at a3 a4 ⊢
    calc ‖z (φ n) t - z (φ N) t‖ = ‖(z (φ n) t - z (φ n) |(q : ℝ)|) + (z (φ n) |(q : ℝ)| - z (φ N1) |(q : ℝ)|) -
          (z (φ N) |(q : ℝ)| - z (φ N1) |(q : ℝ)|) - (z (φ N) t - z (φ N) |(q : ℝ)|)‖ := by
            congr 1; abel
      _ ≤ ‖z (φ n) t - z (φ n) (|(q : ℝ)|)‖ + ‖z (φ n) |(q : ℝ)| - z (φ N1) |(q : ℝ)|‖ +
          ‖z (φ N) |(q : ℝ)| - z (φ N1) |(q : ℝ)|‖ + ‖z (φ N) t - z (φ N) |(q : ℝ)|‖ :=
        (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
      _ < η := by linarith
  choose! Y hY using hall
  have hYs : Speed p Y := by
    intro s t hs hst l
    have h1 : Tendsto (fun n => schatten (p l) (lay (z (φ n) t) l - lay (z (φ n) s) l)) atTop
        (𝓝 (schatten (p l) (lay (Y t) l - lay (Y s) l))) := by
      have c1 := ((continuous_lay l).tendsto (Y t)).comp (hY t (hs.trans hst))
      have c2 := ((continuous_lay l).tendsto (Y s)).comp (hY s hs)
      have c3 := ((continuous_schatten (hp l)).tendsto _).comp (c1.sub c2)
      exact c3
    have h2 : Tendsto (fun n => t - s + δ (φ n)) atTop (𝓝 (t - s)) := by
      simpa using hδφ.const_add (t - s)
    exact le_of_tendsto_of_tendsto' h1 h2 fun n => hz (φ n) s t hs hst l
  refine ⟨φ, Y, hφ, hYs, tendsto_nhds_unique (hY 0 le_rfl) (h0.comp hφ.tendsto_atTop), fun T => ?_⟩
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    Metric.tendstoLocallyUniformlyOn_iff]
  intro η hη t ht
  have hC1 : 0 < C + 1 := by linarith
  set ρ := η / (8 * (C + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨Metric.ball t ρ ∩ Icc 0 T, Filter.inter_mem
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hρ0)) self_mem_nhdsWithin, ?_⟩
  filter_upwards [(Metric.tendsto_nhds.1 (hY t ht.1)) (η / 4) (by positivity),
    hδφ.eventually (gt_mem_nhds hρ0)] with n hn1 hn2 s hs
  have hs0 : 0 ≤ s := hs.2.1
  have hst : |s - t| ≤ ρ := by
    have := hs.1; rw [Metric.mem_ball, Real.dist_eq] at this; exact this.le
  have a1 := hzn (φ n) hs0 ht.1
  have a2 : ‖Y s - Y t‖ ≤ C * |s - t| := by
    rcases le_total s t with hst | hst
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      exact hYs.norm_sub_le hp hs0 hst
    · rw [abs_of_nonneg (sub_nonneg.2 hst)]
      exact hYs.norm_sub_le hp ht.1 hst
  rw [abs_sub_comm] at a1
  have b1 : C * (|s - t| + δ (φ n)) ≤ (C + 1) * (ρ + ρ) :=
    mul_le_mul (by linarith) (add_le_add hst hn2.le) (add_nonneg (abs_nonneg _) (hδ0 _)) hC1.le
  have b2 : C * |s - t| ≤ (C + 1) * ρ := mul_le_mul (by linarith) hst (abs_nonneg _) hC1.le
  have b3 : (C + 1) * ρ = η / 8 := by rw [hρ]; field_simp
  rw [dist_eq_norm] at hn1 ⊢
  calc ‖Y s - z (φ n) s‖ = ‖(Y s - Y t) - (z (φ n) t - Y t) + (z (φ n) t - z (φ n) s)‖ := by
        congr 1; abel
    _ ≤ ‖Y s - Y t‖ + ‖z (φ n) t - Y t‖ + ‖z (φ n) t - z (φ n) s‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ < η := by linarith

/-- The passage to the limit in the energy form. -/
theorem energy_of_limit {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) {z : ℕ → ℝ → Layers h} {Y : ℝ → Layers h}
    (hY : Speed p Y) (hlim : ∀ t, 0 ≤ t → Tendsto (fun n => z n t) atTop (𝓝 (Y t)))
    (hmeas : ∀ n (t : ℝ), 0 ≤ t → AEStronglyMeasurable (fun s => rate p M (c n) (z n s)) (volume.restrict (Ioc 0 t)))
    (hb : ∀ T : ℝ, 0 ≤ T → ∃ R, ∀ n, ∀ t ∈ Icc 0 T, ‖z n t‖ ≤ R)
    (he : ∀ t : ℝ, 0 ≤ t → ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∫ s in (0 : ℝ)..t, rate p M (c n) (z n s) ≤ pot M (c n) (z n t) - pot M (c n) (z n 0) + e n) :
    Energy p M c₀ Y := by
  refine ⟨hY, fun t ht => ?_⟩
  obtain ⟨R, hR⟩ := hb t ht
  obtain ⟨R', hR'⟩ := hc.norm.bddAbove_range
  have hK : IsCompact ((Metric.closedBall (0 : ℝ) R') ×ˢ (Metric.closedBall (0 : Layers h) R)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_rate hp M).continuousOn
  have h1 : Tendsto (fun n => ∫ s in (0 : ℝ)..t, rate p M (c n) (z n s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, rate p M c₀ (Y s))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n => ?_
      rw [uIoc_of_le ht]
      exact hmeas n t ht
    · refine Eventually.of_forall fun n => Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le ht] at hs
      exact hB (c n, z n s) ⟨mem_closedBall_zero_iff.2 (hR' ⟨n, rfl⟩),
        mem_closedBall_zero_iff.2 (hR n s ⟨hs.1.le, hs.2⟩)⟩
    · refine Eventually.of_forall fun s hs => ?_
      rw [uIoc_of_le ht] at hs
      have h2 := ((continuous_rate hp M).tendsto (c₀, Y s)).comp (hc.prodMk_nhds (hlim s hs.1.le))
      exact h2
  obtain ⟨e, he0, he1⟩ := he t ht
  have h2 : ∀ s : ℝ, 0 ≤ s → Tendsto (fun n => pot M (c n) (z n s)) atTop (𝓝 (pot M c₀ (Y s))) := fun s hs => by
    have h3 := ((continuous_pot M).tendsto (c₀, Y s)).comp (hc.prodMk_nhds (hlim s hs))
    exact h3
  have h3 := ((h2 t ht).sub (h2 0 le_rfl)).add he0
  rw [add_zero] at h3
  exact le_of_tendsto_of_tendsto h1 h3 he1

/-- The core of Lemma 2 of the written proof. It is used for the solution that attains the limit in Section 4 and
for the rescaled solutions in Section 7. -/
theorem exists_limit_gflow {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) {z : ℕ → ℝ → Layers h} (hz : ∀ n, GFlow p M (c n) (z n))
    {w : Layers h} (h0 : Tendsto (fun n => z n 0) atTop (𝓝 w)) :
    ∃ (φ : ℕ → ℕ) (Y : ℝ → Layers h), StrictMono φ ∧ GFlow p M c₀ Y ∧ Y 0 = w ∧
      ∀ T : ℝ, TendstoUniformlyOn (fun n => z (φ n)) Y atTop (Icc 0 T) := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  have hs : NearSpeed p z fun _ => 0 := fun n s t h1 h2 l => by
    rw [add_zero]; exact (hz n).speed hp s t h1 h2 l
  obtain ⟨φ, Y, hφ, hY, hY0, hu⟩ := exists_limit hp0 z _ tendsto_const_nhds (fun _ => le_rfl) hs w h0
  refine ⟨φ, Y, hφ, ?_, hY0, hu⟩
  have hc' := hc.comp hφ.tendsto_atTop
  refine (energy_of_limit hp M hc' hY (z := fun n => z (φ n))
    (fun t ht => (hu t).tendsto_at ⟨ht, le_rfl⟩) (fun n t ht => ?_) (fun T hT => ?_)
    fun t ht => ⟨fun _ => 0, tendsto_const_nhds, Eventually.of_forall fun n => ?_⟩).gflow hp
  · exact ((((hz (φ n)).speed hp).continuousOn_rate hp M _).mono
      (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioc
  · obtain ⟨R0, hR0⟩ := h0.norm.bddAbove_range
    refine ⟨R0 + layBound h * T, fun n t ht => ?_⟩
    have h1 := ((hz (φ n)).speed hp).norm_sub_le hp0 le_rfl ht.1
    have h2 : ‖z (φ n) 0‖ ≤ R0 := hR0 ⟨φ n, rfl⟩
    have h3 := norm_le_norm_add_norm_sub' (z (φ n) t) (z (φ n) 0)
    have h4 : layBound h * (t - 0) ≤ layBound h * T :=
      mul_le_mul_of_nonneg_left (by linarith [ht.2]) (layBound_nonneg h)
    linarith
  · rw [add_zero]
    exact ((hz (φ n)).energy hp).2 t ht

end SteepestDescentDeepLinearNetworksAttainsSpeed
