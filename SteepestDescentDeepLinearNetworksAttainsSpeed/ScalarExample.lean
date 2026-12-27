/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Scalar
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Schatten
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Objects for the tests

For the scalar network of `Scalar.lean`: distances, alignment, the solution that stays at zero, the straight
line from the start `(1, 1)`, the arrival time, and the speed ratio `1` for all nonzero exponents `p_1` and
`p_2`. Also the target `diag(2, 1)` with its singular values,
and the exponents `p_1 = 3` and `p_2 = 6`, for which `1/p_1 + 1/p_2 = 1/2`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

/-- The widths `2, 2, 2`. -/
abbrev twos : Fin (2 + 1) → ℕ := fun _ => 2

/-- The target `diag(2, 1)`. -/
abbrev diagTarget : Matrix (Fin (twos (Fin.last 2))) (Fin (twos 0)) ℝ :=
  (Matrix.diagonal ![2, 1] : Matrix (Fin 2) (Fin 2) ℝ)

theorem diagTarget_svd : IsCompactSVD diagTarget (1 : Matrix (Fin 2) (Fin 2) ℝ) ![2, 1]
    (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨by simp, by simp, ?_, ?_, by simp⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp

theorem twos_frame : IsAlignedFrame (h := twos) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  ⟨fun _ => by simp, rfl, rfl⟩

theorem diagTarget_ne_zero : diagTarget ≠ 0 := fun H => by
  have := congrFun (congrFun H 0) 0
  simp at this

theorem diagTarget_rank_le (k : Fin (2 + 1)) : diagTarget.rank ≤ twos k :=
  (Matrix.rank_le_width diagTarget)

theorem diagLayers_ones (w : Fin 2 → Fin 1 → ℝ) :
    diagLayers (h := ones) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) w = pair (w 0 0) (w 1 0) := by
  rw [eq_pair (diagLayers (h := ones) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) w)]
  simp [diagLayers]

theorem unitTarget_apply (i : Fin (ones (Fin.last 2))) (j : Fin (ones 0)) : unitTarget i j = 1 := by
  fin_cases i
  fin_cases j
  simp

theorem residual_ones {p : ℝ≥0∞} (hp : p ≠ 0) (W : Layers ones) :
    schatten p (unitTarget - net W) = |1 - W 1 0 0 * W 0 0 0| := by
  rw [schatten_ones hp, Matrix.sub_apply, net_apply, unitTarget_apply]

theorem norm_unitTarget {p : ℝ≥0∞} (hp : p ≠ 0) : schatten p unitTarget = 1 := by
  rw [schatten_ones hp, unitTarget_apply, abs_one]

theorem lineDist_ones (W : ℝ → Layers ones) (t : ℝ) :
    lineDist unitTarget W t = |W t 1 0 0 * W t 0 0 0 - min 1 (t ^ 2)| := by
  rw [lineDist, schatten_ones two_ne_zero, schatten_ones two_ne_zero, Matrix.sub_apply, net_apply]
  simp

theorem loss_ones (W : Layers ones) : loss unitTarget W = (1 - W 1 0 0 * W 0 0 0) ^ 2 / 2 := by
  rw [loss, residual_ones two_ne_zero, sq_abs]

theorem align_ones {p : Fin 2 → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) (W : Layers ones) :
    align p unitTarget W = W 1 0 0 * W 0 0 0 / (|W 0 0 0| * |W 1 0 0|) := by
  rw [align, frob_ones, net_apply, Fin.prod_univ_two, schatten_layer (hp _), schatten_layer (hp _)]
  simp

theorem align_ones_pos {p : Fin 2 → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    align p unitTarget (pair a b) = 1 := by
  rw [align_ones hp, pair_zero, pair_one, abs_of_pos ha, abs_of_pos hb, mul_comm]
  exact div_self (by positivity)

/-- Some time satisfies a property that holds at almost every time. -/
theorem exists_time {P : ℝ → Prop} (H : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), P t) : ∃ t, P t := by
  have : (ae (volume.restrict (Ici (0 : ℝ)))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ici]
    exact ENNReal.top_ne_zero
  exact H.exists

/-- At zero weights every gradient vanishes, so staying there is a solution. -/
theorem steepest_at_zero {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ) (t : ℝ) (l : Fin 2) :
    IsSteepest p (c • unitTarget) (pair 0 0) l (velocity (fun _ => pair 0 0) t l) := by
  rw [velocity_pair (fun _ => 0) (fun _ => 0), scalar_isSteepest_iff hp]
  refine ⟨?_, fun y _ => ?_⟩ <;> fin_cases l <;> simp [pair]

theorem flow_zero {p : Fin 2 → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) : Flow p unitTarget (fun _ => pair 0 0) :=
  ⟨isPath_pair (LipschitzWith.const' 0) (LipschitzWith.const' 0), Eventually.of_forall fun t l => by
    rw [unitTarget_sub_net]
    exact steepest_at_zero (hp _) _ t l⟩

theorem line_bound {ε t : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (ht : 0 ≤ t) :
    |min ((ε + t) ^ 2) 1 - min 1 (t ^ 2)| ≤ 3 * ε := by
  have h1 : t ^ 2 ≤ (ε + t) ^ 2 := by nlinarith
  rw [min_comm 1, abs_of_nonneg (sub_nonneg.2 (min_le_min_right 1 h1))]
  rcases le_total (t ^ 2) 1 with h | h
  · rw [min_eq_left h]
    have : t ≤ 1 := by nlinarith
    have h2 := min_le_left ((ε + t) ^ 2) 1
    nlinarith
  · rw [min_eq_right h]
    have h2 := min_le_right ((ε + t) ^ 2) 1
    linarith

theorem followsLine_ones {p : Fin 2 → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) : FollowsLine p unitTarget (pair 1 1) := by
  intro η hη
  refine ⟨min 1 (η / 3), by positivity, fun ε hε W hW h0 t ht => ?_⟩
  have h1 := hε.2.trans_le (min_le_left _ _)
  have h2 := hε.2.trans_le (min_le_right _ _)
  rw [smul_pair, mul_one] at h0
  rw [lineDist_ones, flow_product hp hW hε.1 h1 h0 ht]
  linarith [line_bound hε.1 h1 ht]

theorem liminf_le_one {f : ℝ → ℝ≥0∞} {F : Filter ℝ} [F.NeBot] (H : ∀ᶠ x in F, f x ≤ 1) :
    liminf f F ≤ 1 := by
  have h1 : liminf f F ≤ liminf (fun _ => (1 : ℝ≥0∞)) F := liminf_le_liminf H
  rwa [liminf_const] at h1

theorem speedLimit_entry {p : Fin 2 → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) (A : Matrix (Fin 1) (Fin 1) ℝ) :
    speedLimit p A = √|A 0 0| := by
  have h0 : (recipSum p)⁻¹ ≠ 0 := by
    rw [ENNReal.inv_ne_zero, recipSum, Fin.sum_univ_two]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 (hp 0), ENNReal.inv_ne_top.2 (hp 1)⟩
  rw [speedLimit, Real.sqrt_eq_rpow, Nat.cast_ofNat, schatten_one h0]

theorem speedLimit_unit {p : Fin 2 → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) : speedLimit p unitTarget = 1 := by
  rw [speedLimit_entry hp]
  simp

/-- Every layer of a solution from `ε` times a start is at most `ε + t` at the time `t`. -/
theorem layer_le {p : Fin 2 → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {ε : ℝ} (hε : 0 < ε) {Wbar : Layers ones}
    (hbar : UnitStart p Wbar) {W : ℝ → Layers ones} (hW : Flow p unitTarget W) (h0 : W 0 = ε • Wbar)
    (l : Fin 2) {t : ℝ} (ht : 0 ≤ t) : |W t l 0 0| ≤ ε + t := by
  have hb := hbar l
  rw [schatten_layer (hp l)] at hb
  have h0 : W 0 l 0 0 = ε * Wbar l 0 0 := by rw [h0]; rfl
  have h1 : |W 0 l 0 0| ≤ ε := by
    rw [h0, abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le hb
  have up := speed_le hp hW.1 hW.2 l ht
  have lo := (hW.1.entry l 0 0).sub_ge (c := -1) le_rfl ht (by
    filter_upwards [hW.2] with r hr _
    have h1 := (hr l).1
    rw [schatten_layer (hp l)] at h1
    exact (abs_le.1 h1).1)
  have := abs_le.1 h1
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A lower bound for the arrival time of the scalar network. -/
theorem le_arrivalTime {p : Fin 2 → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {ε δ : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (√(1 - δ) - ε) ≤ arrivalTime p unitTarget ε δ := by
  refine le_iInf fun Wbar => le_iInf fun hbar => le_iInf fun W => le_iInf fun hW => le_iInf fun t =>
    le_iInf fun ht => ?_
  rw [residual_ones two_ne_zero, norm_unitTarget two_ne_zero, mul_one] at ht
  have hsp := fun l => layer_le hp hε hbar hW.1 hW.2 l t.coe_nonneg
  have hP : W t 1 0 0 * W t 0 0 0 ≤ (ε + t) ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, sq]
    exact mul_le_mul (hsp 1) (hsp 0) (abs_nonneg _) (add_nonneg hε.le t.coe_nonneg)
  have h1 : 1 - δ ≤ (ε + t) ^ 2 := by have := (abs_le.1 ht).2; linarith
  have h2 : √(1 - δ) ≤ ε + t := Real.sqrt_le_iff.2 ⟨add_nonneg hε.le t.coe_nonneg, h1⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem arrivalTime_le {p : Fin 2 → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 ≤ δ) : arrivalTime p unitTarget ε δ ≤ ENNReal.ofReal (1 - ε) := by
  refine iInf_le_of_le (pair 1 1) (iInf_le_of_le (fun l => ?_) (iInf_le_of_le _
    (iInf_le_of_le ⟨flow_pair hp hε.le, ?_⟩ (iInf_le_of_le (1 - ε).toNNReal (iInf_le_of_le ?_ le_rfl)))))
  · rw [schatten_layer (hp l)]
    fin_cases l <;> simp [pair]
  · rw [smul_pair, mul_one, add_zero, min_eq_left hε1.le]
  · have hv : min (ε + ((1 - ε).toNNReal : ℝ)) 1 = 1 := by
      rw [Real.coe_toNNReal _ (by linarith)]
      exact min_eq_right (by linarith)
    rw [hv, residual_ones two_ne_zero, norm_unitTarget two_ne_zero, pair_zero, pair_one]
    simpa using hδ

/-- The arrival time at the target itself. -/
theorem arrivalTime_ones {p : Fin 2 → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    arrivalTime p unitTarget ε 0 = ENNReal.ofReal (1 - ε) := by
  refine le_antisymm (arrivalTime_le hp hε hε1 le_rfl) ?_
  have := le_arrivalTime hp (δ := 0) hε
  rwa [sub_zero, Real.sqrt_one] at this

theorem speedRatio_ones {p : Fin 2 → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) : speedRatio p unitTarget = 1 := by
  have hT : ENNReal.ofReal (speedLimit p unitTarget) = 1 := by rw [speedLimit_unit hp, ENNReal.ofReal_one]
  unfold speedRatio
  rw [hT]
  simp only [div_one]
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using hε
  have lower : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal √(1 - δ) ≤
      liminf (fun ε : ℝ => arrivalTime p unitTarget ε δ) (𝓝[>] 0) := by
    intro δ hδ
    have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (√(1 - δ) - ε)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal √(1 - δ))) := by
      have h1 : Tendsto (fun ε : ℝ => √(1 - δ) - ε) (𝓝[>] 0) (𝓝 (√(1 - δ) - 0)) :=
        tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
      rw [sub_zero] at h1
      exact ENNReal.tendsto_ofReal h1
    rw [← hlim.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [hsmall] with ε hε using le_arrivalTime hp hε.1
  have upper : ∀ δ : ℝ, 0 < δ → liminf (fun ε : ℝ => arrivalTime p unitTarget ε δ) (𝓝[>] 0) ≤ 1 := by
    intro δ hδ
    refine liminf_le_one ?_
    filter_upwards [hsmall] with ε hε
    refine (arrivalTime_le hp hε.1 hε.2 hδ.le).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [hε.1])
  refine le_antisymm ?_ ?_
  · refine liminf_le_one ?_
    filter_upwards [hsmall] with δ hδ using upper δ hδ.1
  · have hlim : Tendsto (fun δ : ℝ => ENNReal.ofReal √(1 - δ)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun δ : ℝ => √(1 - δ)) (𝓝 0) (𝓝 √(1 - 0)) :=
        ((continuous_const.sub continuous_id).sqrt).tendsto 0
      rw [sub_zero, Real.sqrt_one] at h1
      have h2 := ENNReal.tendsto_ofReal (h1.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      rwa [ENNReal.ofReal_one] at h2
    rw [← hlim.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [hsmall] with δ hδ using lower δ hδ.1

/-! ### Exponents with `1/p_1 + 1/p_2 = 1/2` -/

/-- The exponents `p_1 = 3` and `p_2 = 6`. -/
abbrev threeSix : Fin 2 → ℝ≥0∞ := ![3, 6]

theorem one_lt_threeSix (l : Fin 2) : 1 < threeSix l := by
  fin_cases l <;> norm_num [threeSix]

theorem threeSix_ne_zero (l : Fin 2) : threeSix l ≠ 0 := (zero_lt_one.trans (one_lt_threeSix l)).ne'

theorem recipSum_threeSix : recipSum threeSix = 1 / 2 := by
  have h3 : (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 3) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h6 : (6 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 6) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h2 : (1 : ℝ≥0∞) / 2 = ENNReal.ofReal (1 / 2) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [recipSum, Fin.sum_univ_two, h2]
  change (3 : ℝ≥0∞)⁻¹ + 6⁻¹ = _
  rw [h3, h6, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-! ### The target `diag(2, 1)` -/

theorem diagTarget_sval (i : ℕ) : sval diagTarget i = if h : i < 2 then ![2, 1] ⟨i, h⟩ else 0 := by
  have h := sval_dec (U := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (V := (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (a := ![2, 1]) (by simp) (by simp) (fun i => (diagTarget_svd.2.2.2.1 i).le) diagTarget_svd.2.2.1 i
  rw [← h, dec, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]

theorem diagTarget_rank : diagTarget.rank = 2 := by
  have h : IsUnit diagTarget := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp
  rw [Matrix.rank_of_isUnit _ h]
  simp

theorem diagTarget_threshold : threshold diagTarget = 2 := by
  have h0 : frob diagTarget diagTarget = 5 := by
    rw [frob_eq_sum]
    simp [Fin.sum_univ_two]
    norm_num
  have h1 : schatten 2 diagTarget ^ 2 = 5 := by
    rw [schatten_two, h0, Real.sq_sqrt (by norm_num)]
  rw [threshold, h1, diagTarget_rank, diagTarget_sval, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num

end SteepestDescentDeepLinearNetworksAttainsSpeed
