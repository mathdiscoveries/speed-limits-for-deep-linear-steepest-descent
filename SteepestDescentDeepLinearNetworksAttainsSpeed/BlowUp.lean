/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Growth
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The alignment at small times

Step 2 of Section 7 of the written proof, for `1 < p_l ≤ ∞` and `S = ∑ 1/p_l = 1/2`. Along the early flow, the steepest
ascent of `⟨M, P⟩`, the alignment is nondecreasing from every time at which `⟨M, P⟩ > 0`. If an early flow from zero
has `⟨M, P⟩ > 0` and constant alignment at all positive times, its value at the time `1` is a critical tuple. Together
with the gap between the values `‖M‖_F` and `θ_M` this gives a uniform statement for a fixed `ϑ > θ_M`: for solutions
of steepest ascent of `⟨M, P⟩ - (c/2) ‖P‖_F²` that start with alignment at least `ϑ`, the alignment at the time `1`
comes close to `‖M‖_F` as `c ≥ 0` and the norms of the layers at the start tend to zero.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

theorem pot_zero (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) : pot M 0 W = frob M (net W) := by
  rw [pot]; ring

theorem rate_zero (p : Fin L → ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) :
    rate p M 0 W = ∑ l, dnorm (p l) (grad M W l) := by
  rw [rate, res, zero_smul, sub_zero]

theorem prod_schatten_pos {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {W : Layers h} (hf : frob M (net W) ≠ 0) : 0 < ∏ l, schatten (p l) (lay W l) :=
  Finset.prod_pos fun l _ => schatten_pos (hp l) (grad_ne_zero_lay hf l).2

theorem frob_eq_align {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {W : Layers h} (hf : frob M (net W) ≠ 0) :
    frob M (net W) = align p M W * ∏ l, schatten (p l) (lay W l) :=
  (div_mul_cancel₀ _ (prod_schatten_pos hp hf).ne').symm

theorem align_smul {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {a : ℝ}
    (ha : 0 < a) (W : Layers h) : align p M (a • W) = align p M W := by
  rw [align, align, net_smul, frob_smul_right]
  have h7 : ∏ l, schatten (p l) (Matrix.of ((a • W) l)) = a ^ L * ∏ l, schatten (p l) (Matrix.of (W l)) := by
    have : ∀ l, schatten (p l) (Matrix.of ((a • W) l)) = a * schatten (p l) (Matrix.of (W l)) := fun l =>
      schatten_smul (hp l) ha.le (Matrix.of (W l))
    simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h7, mul_div_mul_left _ _ (by positivity)]

theorem continuous_f (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) :
    Continuous fun W : Layers h => frob M (net W) := continuous_const.frob continuous_net

theorem continuous_schatten_lay {p : ℝ≥0∞} (hp : p ≠ 0) (l : Fin L) :
    Continuous fun W : Layers h => schatten p (lay W l) := (continuous_schatten hp).comp (continuous_lay l)

theorem continuousAt_align {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {V : Layers h} (hV : frob M (net V) ≠ 0) : ContinuousAt (align p M) V := by
  have h1 : Continuous fun W : Layers h => ∏ l, schatten (p l) (lay W l) :=
    continuous_finsetProd _ fun l _ => continuous_schatten_lay (hp l) l
  exact (continuous_f M).continuousAt.div h1.continuousAt (prod_schatten_pos hp hV).ne'

/-- The inequality `J' ≥ 0` along the early flow in Step 2 of Section 7 of the written proof, in integrated form. -/
theorem GFlow.ratio_le {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p = 1 / 2)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {W : ℝ → Layers h} (hW : GFlow p M 0 W) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : 0 < frob M (net (W a))) :
    align p M (W a) * growthBound p W a b ≤ frob M (net (W b)) := by
  have h1 := hW.growth hp hS le_rfl ha hab fun l => (grad_ne_zero_lay hf.ne' l).2
  linarith

theorem GFlow.frob_pos {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {W : ℝ → Layers h} (hW : GFlow p M 0 W) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : 0 < frob M (net (W a))) : 0 < frob M (net (W b)) := by
  have := hW.mono_pot hp ha hab
  rw [pot_zero, pot_zero] at this
  linarith

theorem GFlow.align_le {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p = 1 / 2)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {W : ℝ → Layers h} (hW : GFlow p M 0 W) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : 0 < frob M (net (W a))) : align p M (W a) ≤ align p M (W b) := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  have h1 := prod_schatten_pos hp0 (hW.frob_pos hp ha hab hf).ne'
  have h2 := hW.ratio_le hp hS ha hab hf
  have h3 : 0 ≤ align p M (W a) :=
    div_nonneg hf.le (Finset.prod_nonneg fun _ _ => schatten_nonneg _ _)
  rw [align, align, le_div_iff₀ h1]
  exact (mul_le_mul_of_nonneg_left ((hW.speed hp).prod_le_growthBound hp ha hab) h3).trans h2

/-- The equality discussion in Step 2 of Section 7 of the written proof. -/
theorem critical_of_const (hL : 0 < L) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p = 1 / 2)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {Y : ℝ → Layers h} (hY : GFlow p M 0 Y) (hY0 : Y 0 = 0) {j : ℝ}
    (hf : ∀ u, 0 < u → 0 < frob M (net (Y u))) (hj : ∀ u, 0 < u → align p M (Y u) = j) :
    IsCritical p M (Y 1) := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  have hSp := hY.speed hp
  have hjpos : 0 < j := by
    rw [← hj 1 one_pos]
    exact div_pos (hf 1 one_pos) (prod_schatten_pos hp0 (hf 1 one_pos).ne')
  have h1 : ∀ a b, 0 < a → a ≤ b → ∀ l, schatten (p l) (lay (Y b) l) = b - a + schatten (p l) (lay (Y a) l) := by
    intro a b ha hab l
    have hb := ha.trans_le hab
    have h2 := hY.ratio_le hp hS ha.le hab (hf a ha)
    have h3 := prod_schatten_pos hp0 (hf b hb).ne'
    have h4 : frob M (net (Y b)) = j * ∏ l, schatten (p l) (lay (Y b) l) := by
      rw [← hj b hb, align]; exact (div_mul_cancel₀ _ h3.ne').symm
    rw [hj a ha, h4] at h2
    have h5 := le_of_mul_le_mul_left h2 hjpos
    refine le_antisymm (hSp.schatten_le hp ha.le hab l) ?_
    by_contra hlt
    push Not at hlt
    refine absurd h5 (not_le.2 ?_)
    refine Finset.prod_lt_prod₀ (fun i _ => schatten_pos (hp0 i) (grad_ne_zero_lay (hf b hb).ne' i).2)
      (fun i _ => hSp.schatten_le hp ha.le hab i) ⟨l, Finset.mem_univ l, hlt⟩
  have h2 : ∀ b, 0 < b → ∀ l, schatten (p l) (lay (Y b) l) = b := by
    intro b hb l
    have hc : Tendsto (fun a => b - a + schatten (p l) (lay (Y a) l)) (𝓝[>] 0) (𝓝 (b - 0 + schatten (p l) (lay (Y 0) l))) := by
      have h3 : Tendsto Y (𝓝[>] 0) (𝓝 (Y 0)) :=
        ((hSp.continuousOn hp0) 0 self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
      exact (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).add
        (((continuous_schatten_lay (hp0 l) l).tendsto _).comp h3)
    have h4 : Tendsto (fun a => b - a + schatten (p l) (lay (Y a) l)) (𝓝[>] 0) (𝓝 (schatten (p l) (lay (Y b) l))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hb] with a ha
      exact h1 a b ha.1 ha.2.le l
    rw [tendsto_nhds_unique h4 hc, hY0]
    have : lay (0 : Layers h) l = 0 := rfl
    rw [this, schatten_zero (hp0 l)]; ring
  have h3 : ∀ b, 0 < b → frob M (net (Y b)) = j * b ^ L := by
    intro b hb
    have h4 := prod_schatten_pos hp0 (hf b hb).ne'
    have h5 : ∏ l, schatten (p l) (lay (Y b) l) = b ^ L := by simp [h2 b hb]
    rw [← h5, ← hj b hb, align]; exact (div_mul_cancel₀ _ h4.ne').symm
  have hge : ∀ u, 0 < u → ∀ l, j * u ^ (L - 1) ≤ dnorm (p l) (grad M (Y u) l) := by
    intro u hu l
    have := le_dnorm_grad (hp l) M (Y u) l hu (h2 u hu l).le
    rw [h3 u hu] at this
    refine le_trans (le_of_eq ?_) this
    rw [eq_div_iff hu.ne', mul_assoc, ← pow_succ]
    congr 2; omega
  have hrate : rate p M 0 (Y 1) ≤ L * j := by
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    have hcont := (hSp.continuousOn_rate hp M 0) 1 zero_le_one
    have h4 : ∀ᶠ u in 𝓝[≥] (1 : ℝ), c < rate p M 0 (Y u) := by
      have := hcont.mono (Set.Ici_subset_Ici.2 zero_le_one)
      exact this.eventually (lt_mem_nhds hc2)
    have h5 : HasDerivWithinAt (fun u : ℝ => j * u ^ L) (j * (L * 1 ^ (L - 1))) (Ioi 1) 1 :=
      ((hasDerivAt_pow L 1).const_mul j).hasDerivWithinAt
    have h6 : ∀ᶠ u in 𝓝[>] (1 : ℝ), (j * u ^ L - j) / (u - 1) < c := by
      have := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h5
      have h7 := this.eventually (gt_mem_nhds (show j * (L * 1 ^ (L - 1)) < c by simpa [mul_comm] using hc1))
      filter_upwards [h7] with u hu
      rwa [slope_def_field, one_pow, mul_one] at hu
    obtain ⟨ε, hε, h7⟩ := (mem_nhdsGE_iff_exists_Icc_subset.1 h4)
    obtain ⟨u, hu1, hu2⟩ := (h6.and (Ioc_mem_nhdsGT (show (1 : ℝ) < ε from hε))).exists
    have h8 := hY.pot_sub hp zero_le_one hu2.1.le
    rw [pot_zero, pot_zero, h3 u (by linarith [hu2.1]), h3 1 one_pos, one_pow, mul_one] at h8
    have h9 : c * (u - 1) ≤ ∫ s in (1 : ℝ)..u, rate p M 0 (Y s) := by
      have := intervalIntegral.integral_mono_on (μ := volume) hu2.1.le (f := fun _ => c)
        (g := fun s => rate p M 0 (Y s)) intervalIntegrable_const
        (hSp.intervalIntegrable_rate hp M 0 zero_le_one (by linarith [hu2.1])) fun s hs =>
          (h7 ⟨hs.1, hs.2.trans hu2.2⟩ : c < _).le
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    rw [h8] at h9
    rw [div_lt_iff₀ (by linarith [hu2.1])] at hu1
    linarith
  refine ⟨hf 1 one_pos, fun l => ⟨(h2 1 one_pos l).le, ?_⟩⟩
  have h4 : ∀ l, j ≤ dnorm (p l) (grad M (Y 1) l) := fun l => by simpa using hge 1 one_pos l
  rw [h3 1 one_pos, one_pow, mul_one]
  rw [rate_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hrate
  have h5 : ((L : ℝ) - 1) * j ≤ ∑ i ∈ Finset.univ.erase l, dnorm (p i) (grad M (Y 1) i) := by
    have := Finset.card_nsmul_le_sum (Finset.univ.erase l) (fun i => dnorm (p i) (grad M (Y 1) i)) j fun i _ => h4 i
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub hL, Nat.cast_one] at this
    exact this
  linarith

/-- Step 2 of Section 7 of the written proof, applied to the limit of the rescaled solutions. -/
theorem align_eq_of_early (hL : 0 < L) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p = 1 / 2)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {Z : ℝ → Layers h} (hZ : GFlow p M 0 Z) (hZ0 : Z 0 = 0)
    {ϑ : ℝ} (hϑ : threshold M < ϑ) (hf : ∀ u, 0 < u → ϑ * u ^ L ≤ frob M (net (Z u))) :
    schatten 2 M ≤ align p M (Z 1) := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  have hϑ0 : 0 < ϑ := (threshold_nonneg M).trans_lt hϑ
  have hpos : ∀ u, 0 < u → 0 < frob M (net (Z u)) := fun u hu => (by positivity : 0 < ϑ * u ^ L).trans_le (hf u hu)
  have hZS := hZ.speed hp
  have hprod : ∀ u, 0 < u → ∏ l, schatten (p l) (lay (Z u) l) ≤ u ^ L := fun u hu => by
    calc _ ≤ ∏ _l : Fin L, u := Finset.prod_le_prod₀ (fun _ _ => schatten_nonneg _ _) fun l _ => by
          have h1 := hZS.schatten_le hp le_rfl hu.le l
          have h2 : lay (Z 0) l = 0 := by rw [hZ0]; rfl
          rw [h2, schatten_zero (hp0 l)] at h1
          linarith
      _ = u ^ L := by simp
  have hlow : ∀ u, 0 < u → ϑ ≤ align p M (Z u) := fun u hu => by
    have h1 := prod_schatten_pos hp0 (hpos u hu).ne'
    refine (le_div_iff₀ h1).2 ((mul_le_mul_of_nonneg_left (hprod u hu) hϑ0.le).trans (hf u hu))
  have hmono : MonotoneOn (fun u => align p M (Z u)) (Ioi 0) := fun a ha b _ hab =>
    hZ.align_le hp hS (le_of_lt ha) hab (hpos a ha)
  have hbdd : BddBelow ((fun u => align p M (Z u)) '' Ioi 0) := ⟨ϑ, by rintro _ ⟨u, hu, rfl⟩; exact hlow u hu⟩
  have hlim := hmono.tendsto_nhdsGT hbdd
  set J := sInf ((fun u => align p M (Z u)) '' Ioi 0)
  have hJ1 : J ≤ align p M (Z 1) := csInf_le hbdd ⟨1, one_pos, rfl⟩
  have hJϑ : ϑ ≤ J := le_csInf ⟨_, 1, one_pos, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hlow u hu)
  -- the blow-up at time zero
  set a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with had
  have ha : ∀ n, 0 < a n := fun n => by positivity
  have ha0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz : ∀ n, GFlow p M 0 fun u => (a n)⁻¹ • Z (a n * u) := fun n => by
    simpa only [zero_mul] using hZ.rescale hL hp (ha n)
  obtain ⟨φ, Y, hφ, hY, hY0, hYlim⟩ := exists_limit_gflow hp M (c := fun _ => 0) tendsto_const_nhds hz (w := 0) (by
    simp only [mul_zero, hZ0, smul_zero]; exact tendsto_const_nhds)
  have hpt : ∀ u, 0 ≤ u → Tendsto (fun n => (a (φ n))⁻¹ • Z (a (φ n) * u)) atTop (𝓝 (Y u)) := fun u hu =>
    (hYlim u).tendsto_at ⟨hu, le_rfl⟩
  have hYf : ∀ u, 0 < u → 0 < frob M (net (Y u)) := fun u hu => by
    refine (by positivity : 0 < ϑ * u ^ L).trans_le
      (ge_of_tendsto (((continuous_f M).tendsto _).comp (hpt u hu.le)) (Eventually.of_forall fun n => ?_))
    have h6 := ha (φ n)
    simp only [Function.comp]
    rw [net_smul, frob_smul_right]
    calc ϑ * u ^ L = (a (φ n))⁻¹ ^ L * (ϑ * (a (φ n) * u) ^ L) := by
          rw [mul_left_comm, ← mul_pow, inv_mul_cancel_left₀ h6.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hf _ (mul_pos h6 hu)) (by positivity)
  have hYj : ∀ u, 0 < u → align p M (Y u) = J := fun u hu => by
    have h1 := ((continuousAt_align hp0 (hYf u hu).ne').tendsto).comp (hpt u hu.le)
    have h2 : Tendsto (fun n => a (φ n) * u) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => mul_pos (ha _) hu⟩
      simpa using (ha0.comp hφ.tendsto_atTop).mul_const u
    refine tendsto_nhds_unique h1 ((hlim.comp h2).congr fun n => ?_)
    exact (align_smul hp0 M (inv_pos.2 (ha _)) _).symm
  have hcrit := critical_of_const hL hp hS hY hY0 hYf hYj
  have h1 := (critical_half hL hp hS hcrit).2
  rw [← hcrit.align_eq hp, hYj 1 one_pos] at h1
  rcases h1 with h1 | h1
  · rw [← h1]; exact hJ1
  · linarith

/-- The uniform form of Steps 1 and 2 of Section 7 of the written proof, for the rescaled solutions at the time `1`. -/
theorem align_uniform (hL : 0 < L) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p = 1 / 2)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {ϑ : ℝ} (hϑ : threshold M < ϑ) {e : ℝ} (he : 0 < e) :
    ∃ κ > (0 : ℝ), ∀ c ∈ Ico 0 κ, ∀ Y : ℝ → Layers h, GFlow p M c Y → (∀ l, schatten (p l) (lay (Y 0) l) ≤ κ) →
      ϑ ≤ align p M (Y 0) → 0 < frob M (net (Y 1)) ∧ schatten 2 M - e < align p M (Y 1) := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  have hϑ0 : 0 < ϑ := (threshold_nonneg M).trans_lt hϑ
  by_contra! hcon
  have hκ : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose c hc Y h1 h2 h3 h4 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (hκ n)
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc0 : Tendsto c atTop (𝓝 0) := squeeze_zero (fun n => (hc n).1) (fun n => (hc n).2.le) hlim0
  have hY0 : Tendsto (fun n => Y n 0) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h5 : Tendsto (fun n : ℕ => layBound h * (1 / ((n : ℝ) + 1))) atTop (𝓝 (layBound h * 0)) := hlim0.const_mul _
    rw [mul_zero] at h5
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => norm_le_of_schatten hp0 (hκ n).le (h2 n)) h5
  obtain ⟨φ, Z, hφ, hZ, hZ0, hlim⟩ := exists_limit_gflow hp M hc0 h1 hY0
  have hpt : ∀ u, 0 ≤ u → Tendsto (fun n => Y (φ n) u) atTop (𝓝 (Z u)) := fun u hu =>
    (hlim u).tendsto_at ⟨hu, le_rfl⟩
  have hf : ∀ u, 0 < u → ϑ * u ^ L ≤ frob M (net (Z u)) := fun u hu => by
    have h5 : Tendsto (fun n => ϑ * u ^ L - c (φ n) * ((u + 1 / ((φ n : ℝ) + 1)) ^ L) ^ 2 / 2) atTop
        (𝓝 (ϑ * u ^ L - 0 * ((u + 0) ^ L) ^ 2 / 2)) :=
      tendsto_const_nhds.sub (((hc0.comp hφ.tendsto_atTop).mul
        (((hlim0.comp hφ.tendsto_atTop).const_add u).pow L |>.pow 2)).div_const 2)
    rw [zero_mul, zero_div, sub_zero] at h5
    refine le_of_tendsto_of_tendsto h5 (((continuous_f M).tendsto _).comp (hpt u hu.le)) (Eventually.of_forall fun n => ?_)
    have hne : ∀ l, lay (Y (φ n) 0) l ≠ 0 := fun l h0 => by
      have h6 := h3 (φ n)
      rw [align, Finset.prod_eq_zero (Finset.mem_univ l) (by
        change schatten (p l) (lay (Y (φ n) 0) l) = 0
        rw [h0, schatten_zero (hp0 l)]), div_zero] at h6
      linarith
    have h7 := (h1 (φ n)).growth hp hS (hc (φ n)).1 le_rfl hu.le hne
    obtain ⟨h8, h9⟩ := growthBound_bounds hp ((h1 (φ n)).speed hp) le_rfl hu.le (h2 (φ n))
    rw [sub_zero] at h8
    have h10 : ϑ * u ^ L ≤ align p M (Y (φ n) 0) * growthBound p (Y (φ n)) 0 u :=
      mul_le_mul (h3 _) h8 (by positivity) (hϑ0.le.trans (h3 _))
    have h11 : growthBound p (Y (φ n)) 0 u ^ 2 ≤ ((u + 1 / ((φ n : ℝ) + 1)) ^ L) ^ 2 :=
      pow_le_pow_left₀ (growthBound_pos hp0 hne hu.le).le h9 2
    have h12 := mul_le_mul_of_nonneg_left h11 (hc (φ n)).1
    have h13 := mul_nonneg (hc (φ n)).1 (sq_nonneg (schatten 2 (net (Y (φ n) u))))
    simp only [Function.comp]
    linarith
  have hZ1 := align_eq_of_early hL hp hS hZ hZ0 hϑ hf
  have hZf : 0 < frob M (net (Z 1)) := (by positivity : 0 < ϑ * (1 : ℝ) ^ L).trans_le (hf 1 one_pos)
  have h5 := (((continuous_f M).tendsto (Z 1)).comp (hpt 1 zero_le_one)).eventually (lt_mem_nhds hZf)
  have h6 := ((continuousAt_align hp0 hZf.ne').tendsto.comp (hpt 1 zero_le_one)).eventually
    (lt_mem_nhds (show schatten 2 M - e < align p M (Z 1) by linarith))
  obtain ⟨n, h7, h8⟩ := (h5.and h6).exists
  exact absurd (h4 (φ n) h7) (not_le.2 h8)

end SteepestDescentDeepLinearNetworksAttainsSpeed
