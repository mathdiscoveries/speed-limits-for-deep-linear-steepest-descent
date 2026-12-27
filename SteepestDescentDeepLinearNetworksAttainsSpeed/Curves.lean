/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Curves of weights

Absolutely continuous real functions on `[0, ∞)`, compared through their derivatives, and the entries of
a curve of weights.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

/-- A real function that is absolutely continuous on every interval `[0, T]`. -/
def IsAC (f : ℝ → ℝ) : Prop := ∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval f 0 T

theorem IsAC.on {f : ℝ → ℝ} (hf : IsAC f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval f a b :=
  (hf b (ha.trans hab)).mono (by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans hab)]
    exact Icc_subset_Icc_left ha)

theorem IsAC.continuousOn {f : ℝ → ℝ} (hf : IsAC f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ContinuousOn f (Icc a b) := by
  have := (hf.on ha hab).continuousOn
  rwa [uIcc_of_le hab] at this

theorem IsAC.mul {f g : ℝ → ℝ} (hf : IsAC f) (hg : IsAC g) : IsAC (fun t => f t * g t) :=
  fun T hT => (hf T hT).fun_mul (hg T hT)

theorem IsAC.ae_differentiableAt {f : ℝ → ℝ} (hf : IsAC f) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), DifferentiableAt ℝ f t := by
  rw [ae_restrict_iff' measurableSet_Ici]
  have h : ∀ n : ℕ, ∀ᵐ t : ℝ, t ∈ uIcc (0 : ℝ) n → DifferentiableAt ℝ f t :=
    fun n => (hf n (Nat.cast_nonneg n)).ae_differentiableAt
  filter_upwards [ae_all_iff.2 h] with t ht h0
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact ht n (by rw [uIcc_of_le (Nat.cast_nonneg n)]; exact ⟨h0, hn⟩)

/-- Comparison of increments: the derivative is bounded below on the interval between the two times. -/
theorem IsAC.sub_ge {f : ℝ → ℝ} (hf : IsAC f) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), t ∈ Ioo a b → c ≤ deriv f t) :
    c * (b - a) ≤ f b - f a := by
  have hac := hf.on ha hab
  rw [← hac.integral_deriv_eq_sub]
  have h1 : ∫ _ in a..b, c = c * (b - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [← h1]
  refine intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const
    hac.intervalIntegrable_deriv ?_
  rw [ae_restrict_iff' measurableSet_Ici] at h
  have hb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  have ha' : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h, hb, ha'] with t ht htb hta hmem
  exact ht (ha.trans hmem.1) ⟨lt_of_le_of_ne hmem.1 (Ne.symm hta), lt_of_le_of_ne hmem.2 htb⟩

theorem IsAC.neg {f : ℝ → ℝ} (hf : IsAC f) : IsAC (fun t => - f t) := fun T hT => (hf T hT).neg

/-- The companion of `IsAC.sub_ge` for an upper bound of the derivative. -/
theorem IsAC.sub_le {f : ℝ → ℝ} (hf : IsAC f) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), t ∈ Ioo a b → deriv f t ≤ c) :
    f b - f a ≤ c * (b - a) := by
  have := hf.neg.sub_ge (c := -c) ha hab (by
    filter_upwards [h] with t ht hmem
    have h2 : deriv (fun t => - f t) t = - deriv f t := by simp
    rw [h2]
    exact neg_le_neg (ht hmem))
  linarith

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

theorem IsPath.entry {W : ℝ → Layers h} (hW : IsPath W) (l : Fin L) (i : Fin (h l.succ))
    (j : Fin (h l.castSucc)) : IsAC (fun t => W t l i j) := by
  intro T hT
  have h1 : LipschitzWith 1 (fun V : Layers h => V l i j) :=
    LipschitzWith.of_dist_le_mul fun V V' => by
      rw [NNReal.coe_one, one_mul]
      exact (dist_le_pi_dist (V l i) (V' l i) j).trans
        ((dist_le_pi_dist (V l) (V' l) i).trans (dist_le_pi_dist V V' l))
  exact h1.comp_absolutelyContinuousOnInterval (hW T hT)

theorem isPath_of_lipschitz {W : ℝ → Layers h} {K : ℝ≥0} (hW : LipschitzWith K W) : IsPath W :=
  fun _ _ => hW.lipschitzOnWith.absolutelyContinuousOnInterval

end SteepestDescentDeepLinearNetworksAttainsSpeed
