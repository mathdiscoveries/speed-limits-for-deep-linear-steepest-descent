/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Main
public import SteepestDescentDeepLinearNetworksAttainsSpeed.ScalarExample

/-!
# Sanity tests

1. For each compared theorem, objects that satisfy its hypotheses.
2. For each definition of `Challenge.lean`, a test that holds and a test that fails.

The networks have two layers. The target is `diag(2, 1)` with all widths `2`, or the `1 × 1` matrix `1` with
all widths `1`; the second one is used wherever a solution of the flow is needed. The exponents are mostly
`p_1 = 3` and `p_2 = 6`, for which `1/p_1 + 1/p_2 = 1/2`. The solutions of the scalar network come from
`Scalar.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

namespace Sanity

/-! ## Hypotheses of the compared theorems -/

theorem speed_limit_classification_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M ≠ 0) (_ : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) (p : Fin L → ℝ≥0∞) (_ : ∀ l, 1 < p l),
      True :=
  ⟨2, le_rfl, twos, diagTarget, diagTarget_ne_zero, fun k _ _ => diagTarget_rank_le k, threeSix,
    one_lt_threeSix, trivial⟩

theorem speed_ratio_is_limit_nonvacuous :
    ∃ (L : ℕ) (h : Fin (L + 1) → ℕ) (_ : Fin L → ℝ≥0∞) (_ : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ),
      True :=
  ⟨2, twos, threeSix, diagTarget, trivial⟩

theorem speed_limit_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M ≠ 0) (_ : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) (p : Fin L → ℝ≥0∞) (_ : ∀ l, 1 < p l),
      True :=
  speed_limit_classification_nonvacuous

theorem speed_limit_attained_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M ≠ 0) (_ : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) (p : Fin L → ℝ≥0∞) (_ : ∀ l, 1 < p l)
      (_ : recipSum p = 1 / 2 ∨
        (∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j) ∨ ∀ l, p l = ∞)
      (ε : ℝ) (_ : 0 ≤ ε) (_ : ε ^ L < sval M (M.rank - 1)), True := by
  refine ⟨2, le_rfl, twos, diagTarget, diagTarget_ne_zero, fun k _ _ => diagTarget_rank_le k, threeSix,
    one_lt_threeSix, Or.inl recipSum_threeSix, 1 / 2, by norm_num, ?_, trivial⟩
  rw [diagTarget_rank, diagTarget_sval]
  norm_num

theorem straight_line_uniform_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M ≠ 0) (_ : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) (p : Fin L → ℝ≥0∞) (_ : ∀ l, 1 < p l)
      (_ : recipSum p = 1 / 2) (η : ℝ) (_ : 0 < η) (γ : ℝ) (_ : γ > 0), True :=
  ⟨2, le_rfl, twos, diagTarget, diagTarget_ne_zero, fun k _ _ => diagTarget_rank_le k, threeSix,
    one_lt_threeSix, recipSum_threeSix, 1, one_pos, 1, one_pos, trivial⟩

theorem threshold_is_optimal_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : 2 ≤ M.rank) (_ : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) (p : Fin L → ℝ≥0∞)
      (_ : ∀ l, 1 < p l) (_ : recipSum p = 1 / 2), True :=
  ⟨2, le_rfl, twos, diagTarget, diagTarget_rank.ge, fun k _ _ => diagTarget_rank_le k, threeSix,
    one_lt_threeSix, recipSum_threeSix, trivial⟩

theorem stalling_solution_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (r : ℕ) (_ : 2 ≤ r)
      (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ)
      (s : Fin r → ℝ) (V : Matrix (Fin (h 0)) (Fin r) ℝ) (_ : IsCompactSVD M U s V)
      (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ) (_ : IsAlignedFrame U V Q)
      (p : Fin L → ℝ≥0∞) (_ : ∀ l, 1 < p l) (_ : recipSum p = 1 / 2), True :=
  ⟨2, le_rfl, twos, 2, le_rfl, diagTarget, 1, ![2, 1], 1, diagTarget_svd, fun _ => 1, twos_frame, threeSix,
    one_lt_threeSix, recipSum_threeSix, trivial⟩

theorem loss_derivative_nonvacuous :
    ∃ (L : ℕ) (h : Fin (L + 1) → ℕ) (_ : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (_ : Layers h)
      (l : Fin L) (_ : Fin (h l.succ) → Fin (h l.castSucc) → ℝ), True :=
  ⟨2, twos, diagTarget, 0, 0, 0, trivial⟩

theorem solutions_exist_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (_ : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (p : Fin L → ℝ≥0∞) (_ : ∀ l, 1 < p l) (_ : Layers h), True :=
  ⟨2, le_rfl, twos, diagTarget, threeSix, one_lt_threeSix, 0, trivial⟩

theorem solutions_not_unique_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (h : Fin (L + 1) → ℕ) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
      (_ : M ≠ 0) (_ : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) (p : Fin L → ℝ≥0∞) (_ : ∀ l, 1 < p l)
      (_ : recipSum p = 1 / 2), True :=
  ⟨2, le_rfl, twos, diagTarget, diagTarget_ne_zero, fun k _ _ => diagTarget_rank_le k, threeSix,
    one_lt_threeSix, recipSum_threeSix, trivial⟩

/-! ## Matrices -/

theorem frob_holds : frob !![1, 2; 3, 4] !![1, 0; 0, 1] = 5 := by
  rw [frob_eq_sum]
  simp [Fin.sum_univ_two]
  norm_num

theorem frob_fails : frob !![1, 2; 3, 4] !![1, 0; 0, 1] ≠ 10 := by
  rw [frob_holds]
  norm_num

theorem sval_holds : sval diagTarget 1 = 1 := by
  rw [diagTarget_sval]
  norm_num

theorem sval_fails : sval !![-3] 0 ≠ -3 := by
  rw [sval_one]
  norm_num

theorem schatten_two_holds : schatten 2 !![3, 4] = 5 := by
  rw [schatten_two, frob_eq_sum, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  simp [Fin.sum_univ_two]
  norm_num

theorem schatten_top_holds : schatten ∞ diagTarget = 2 := by
  rw [schatten_top, diagTarget_sval]
  norm_num

theorem schatten_fails : schatten 2 !![3, 4] ≠ 7 := by
  rw [schatten_two_holds]
  norm_num

theorem isCompactSVD_holds : IsCompactSVD (Matrix.diagonal ![2, 1]) (1 : Matrix (Fin 2) (Fin 2) ℝ) ![2, 1]
    (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  diagTarget_svd

theorem isCompactSVD_fails : ¬ IsCompactSVD (Matrix.diagonal ![2, 1]) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ![1, 1] (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun H => by
  have := congrFun (congrFun H.2.2.2.2 0) 0
  simp at this

/-! ## Networks and their training -/

theorem layers_holds : Subsingleton (Layers (L := 2) fun _ => 0) :=
  ⟨fun _ _ => funext fun _ => funext fun i => Fin.elim0 i⟩

theorem layers_fails : ¬ Subsingleton (Layers ones) := fun H => by
  have := H.elim (pair 0 0) (pair 1 1)
  rw [pair_inj] at this
  exact zero_ne_one this.1

theorem net_holds : net (pair 2 3) = (6 : ℝ) • unitTarget := by
  rw [net_pair]
  norm_num

theorem net_fails : net (pair 2 3) ≠ (5 : ℝ) • unitTarget := fun H => by
  have := congrFun (congrFun H 0) 0
  rw [net_apply, Matrix.smul_apply, unitTarget_apply, pair_zero, pair_one] at this
  norm_num at this

theorem loss_holds : loss unitTarget (pair 1 3) = 2 := by
  rw [loss_ones, pair_zero, pair_one]
  norm_num

theorem loss_fails : loss unitTarget (pair 1 3) ≠ 0 := by
  rw [loss_holds]
  norm_num

theorem layerPairing_holds : layerPairing ((1 : ℝ) • unitTarget) (pair 2 3) 0 (fun _ _ => 5) = 15 := by
  rw [layerPairing_zero, pair_one]
  norm_num

theorem layerPairing_fails : layerPairing ((1 : ℝ) • unitTarget) (pair 2 3) 0 (fun _ _ => 5) ≠ 10 := by
  rw [layerPairing_holds]
  norm_num

theorem isSteepest_holds : IsSteepest 4 ((1 : ℝ) • unitTarget) (pair 1 1) 0 (pair 1 1 0) := by
  rw [scalar_isSteepest_iff (by norm_num)]
  exact ⟨by simp [pair_zero], fun y hy => steepest_one zero_le_one zero_le_one y hy⟩

theorem isSteepest_fails : ¬ IsSteepest 4 ((1 : ℝ) • unitTarget) (pair 1 1) 0 (pair 0 0 0) := fun H => by
  rw [scalar_isSteepest_iff (by norm_num)] at H
  have := steepest_eq_one one_pos one_pos H.1 H.2
  rw [pair_zero] at this
  exact zero_ne_one this

theorem isPath_holds : IsPath (fun t => pair (min (1 / 2 + t) 1) (min (1 / 2 + t) 1)) :=
  (flow_pair threeSix_ne_zero (by norm_num)).1

theorem isPath_fails : ¬ IsPath (fun t => pair (if t ≤ 1 then 0 else 1) 0) := fun H => by
  have hc := (H.entry 0 0 0).continuousOn le_rfl (zero_le_two (α := ℝ))
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (zero_le_two (α := ℝ)) hc
    (show (1 / 2 : ℝ) ∈ Icc _ _ by simp only [pair_zero]; norm_num)
  simp only [pair_zero] at ht
  split_ifs at ht <;> norm_num at ht

theorem velocity_holds : velocity (fun t => pair (3 * t) 0) 0 = pair 3 0 := by
  rw [velocity_pair (fun t => 3 * t) (fun _ => 0), pair_inj]
  constructor
  · simp
  · simp

theorem velocity_fails : velocity (fun t => pair (3 * t) 0) 0 ≠ pair 0 0 := by
  rw [velocity_holds, Ne, pair_inj]
  norm_num

theorem hasUnitSpeed_holds : HasUnitSpeed threeSix (fun t => pair (min (1 / 2 + t) 1) (min (1 / 2 + t) 1)) := by
  filter_upwards [(flow_pair threeSix_ne_zero (a := 1 / 2) (by norm_num)).2] with t ht l using (ht l).1

theorem hasUnitSpeed_fails : ¬ HasUnitSpeed threeSix (fun t => pair (3 * t) 0) := fun H => by
  obtain ⟨t, ht⟩ := exists_time H
  have h1 := ht 0
  rw [schatten_layer (threeSix_ne_zero _), velocity_pair (fun t => 3 * t) (fun _ => 0), pair_zero] at h1
  have h2 : deriv (fun t : ℝ => 3 * t) t = 3 := by simp
  rw [h2] at h1
  norm_num at h1

theorem flow_holds : Flow threeSix unitTarget (fun t => pair (min (1 / 2 + t) 1) (min (1 / 2 + t) 1)) :=
  flow_pair threeSix_ne_zero (by norm_num)

theorem flow_fails : ¬ Flow threeSix unitTarget (fun _ => pair (1 / 2) (1 / 2)) := fun H => by
  have := flow_product threeSix_ne_zero H (by norm_num) (by norm_num) rfl zero_le_one
  rw [pair_zero, pair_one] at this
  norm_num at this

/-! ## The speed limit -/

theorem recipSum_holds : recipSum ![3, 6] = 1 / 2 := recipSum_threeSix

theorem recipSum_top_holds : recipSum (fun _ : Fin 2 => ∞) = 0 := by
  simp [recipSum]

theorem recipSum_fails : recipSum ![3, 6] ≠ 0 := by
  rw [recipSum_holds]
  norm_num

theorem unitStart_holds : UnitStart threeSix (pair 1 (-1)) := fun l => by
  rw [schatten_layer (threeSix_ne_zero l)]
  fin_cases l <;> simp [pair]

theorem unitStart_fails : ¬ UnitStart threeSix (pair 2 0) := fun H => by
  have := H 0
  rw [schatten_layer (threeSix_ne_zero _), pair_zero] at this
  norm_num at this

theorem speedLimit_holds : speedLimit threeSix !![9] = 3 := by
  rw [speedLimit_entry threeSix_ne_zero, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num

theorem speedLimit_fails : speedLimit threeSix !![9] ≠ 9 := by
  rw [speedLimit_holds]
  norm_num

theorem arrivalTime_holds : arrivalTime threeSix unitTarget (1 / 4) 0 = ENNReal.ofReal (3 / 4) := by
  rw [arrivalTime_ones threeSix_ne_zero (by norm_num) (by norm_num)]
  norm_num

theorem arrivalTime_fails : arrivalTime threeSix unitTarget (1 / 4) 0 ≠ 0 := by
  rw [arrivalTime_holds, Ne, ENNReal.ofReal_eq_zero]
  norm_num

theorem speedRatio_holds : speedRatio threeSix unitTarget = 1 := speedRatio_ones threeSix_ne_zero

theorem speedRatio_fails : speedRatio threeSix unitTarget ≠ 2 := by
  rw [speedRatio_holds]
  norm_num

/-! ## The straight line and the alignment -/

theorem lineDist_holds : lineDist unitTarget (fun t => pair t t) (1 / 2) = 0 := by
  rw [lineDist_ones, pair_zero, pair_one]
  norm_num

theorem lineDist_fails : lineDist unitTarget (fun _ => pair 0 0) 1 ≠ 0 := by
  rw [lineDist_ones, pair_zero, pair_one]
  norm_num

theorem followsLine_holds : FollowsLine threeSix unitTarget (pair 1 1) := followsLine_ones threeSix_ne_zero

theorem followsLine_fails : ¬ FollowsLine threeSix unitTarget (pair 0 0) := fun H => by
  obtain ⟨ε₀, h0, H⟩ := H (1 / 2) (by norm_num)
  have := H (ε₀ / 2) ⟨half_pos h0, half_lt_self h0⟩ _ (flow_zero threeSix_ne_zero)
    (by rw [smul_pair, mul_zero]) 1 zero_le_one
  rw [lineDist_ones, pair_zero, pair_one] at this
  norm_num at this

theorem align_holds : align threeSix unitTarget (pair 2 3) = 1 :=
  align_ones_pos threeSix_ne_zero two_pos three_pos

theorem align_fails : align threeSix unitTarget (pair 2 3) ≠ 6 := by
  rw [align_holds]
  norm_num

theorem threshold_holds : threshold diagTarget = 2 := diagTarget_threshold

theorem threshold_fails : threshold diagTarget ≠ 1 := by
  rw [threshold_holds]
  norm_num

/-! ## Weights with prescribed singular vectors -/

theorem diagLayers_holds :
    diagLayers (h := ones) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun l _ => ![2, 3] l) = pair 2 3 :=
  diagLayers_ones _

theorem diagLayers_fails :
    diagLayers (h := ones) (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun l _ => ![2, 3] l) ≠ pair 3 2 := by
  rw [diagLayers_holds, Ne, pair_inj]
  norm_num

theorem isAlignedFrame_holds : IsAlignedFrame (h := twos) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  twos_frame

theorem isAlignedFrame_fails : ¬ IsAlignedFrame (h := twos) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (-1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) := fun H => by
  have := congrFun (congrFun H.2.1 0) 0
  norm_num at this

theorem stallStart_holds (l : Fin 2) : Matrix.of (stallStart (h := twos) (fun _ => 2) 1 ![4, 1]
    (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) l) = (Matrix.diagonal ![4, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h1 : (2 : ℝ) * (2 : ℝ≥0∞)⁻¹.toReal = 1 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  ext i j
  change ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (Matrix.diagonal (fun i : Fin 2 => if (i : ℕ) + 1 = 2 then 0 else
    (![(4 : ℝ), 1] i / 1) ^ ((2 : ℝ) * (2 : ℝ≥0∞)⁻¹.toReal)) : Matrix (Fin 2) (Fin 2) ℝ) *
      (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ : Matrix (Fin 2) (Fin 2) ℝ) i j = _
  rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, h1]
  fin_cases i <;> fin_cases j <;> simp

theorem stallStart_fails : Matrix.of (stallStart (h := twos) (fun _ => 2) 1 ![4, 1]
    (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0) ≠ (Matrix.diagonal ![4, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [stallStart_holds]
  intro H
  have := congrFun (congrFun H 1) 1
  simp at this

end Sanity

end SteepestDescentDeepLinearNetworksAttainsSpeed
