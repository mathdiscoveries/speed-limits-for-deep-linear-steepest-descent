/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Curves
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Differential inequalities for absolutely continuous functions

Monotonicity and Gronwall's inequality under hypotheses that hold at almost every time, with an
integrable coefficient.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

theorem ac_mono {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    (h : ∀ᵐ t : ℝ, t ∈ Ioo a b → ∃ f', HasDerivAt f f' t ∧ 0 ≤ f') : f a ≤ f b := by
  rw [← sub_nonneg, ← hf.integral_deriv_eq_sub]
  refine intervalIntegral.integral_nonneg_of_ae_restrict hab ?_
  have hb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
  have ha : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h, hb, ha] with t ht htb hta hmem
  obtain ⟨f', h1, h2⟩ := ht ⟨lt_of_le_of_ne hmem.1 (Ne.symm hta), lt_of_le_of_ne hmem.2 htb⟩
  rw [h1.deriv]; exact h2

theorem ac_anti {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    (h : ∀ᵐ t : ℝ, t ∈ Ioo a b → ∃ f', HasDerivAt f f' t ∧ f' ≤ 0) : f b ≤ f a := by
  have h1 := ac_mono hab hf.neg (by
    filter_upwards [h] with t ht hmem
    obtain ⟨f', h1, h2⟩ := ht hmem
    exact ⟨-f', h1.neg, neg_nonneg.2 h2⟩)
  simpa using h1

theorem ac_sub {f : ℝ → ℝ} {a b s t : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) (hs : a ≤ s)
    (hst : s ≤ t) (ht : t ≤ b) : AbsolutelyContinuousOnInterval f s t :=
  hf.mono (by rw [uIcc_of_le hst, uIcc_of_le (hs.trans (hst.trans ht))]; exact Icc_subset_Icc hs ht)

/-- A continuously differentiable function of an absolutely continuous one. -/
theorem ac_comp {f g : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : ContDiffOn ℝ 1 g (Icc c d)) (hm : ∀ t ∈ Icc a b, f t ∈ Icc c d) :
    AbsolutelyContinuousOnInterval (fun t => g (f t)) a b := by
  obtain ⟨K, hK⟩ := hg.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  exact hK.comp_absolutelyContinuousOnInterval (by rwa [uIcc_of_le hab]) hf

/-- **Gronwall's inequality** for an absolutely continuous function and an integrable coefficient. -/
theorem ac_gronwall {f k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hk : IntervalIntegrable k volume a b)
    (h : ∀ᵐ t : ℝ, t ∈ Ioo a b → ∃ f', HasDerivAt f f' t ∧ f' ≤ k t * f t) (h0 : f a ≤ 0) :
    ∀ t ∈ Icc a b, f t ≤ 0 := by
  intro t ht
  set F : ℝ → ℝ := fun x => ∫ v in a..x, k v with hF
  have hFac : AbsolutelyContinuousOnInterval F a b :=
    hk.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (by have := hFac.continuousOn; rwa [uIcc_of_le hab] at this)
  have hE : AbsolutelyContinuousOnInterval (fun x => Real.exp (-F x)) a b :=
    ac_comp hab hFac.neg (g := Real.exp) (c := -B) (d := B) Real.contDiff_exp.contDiffOn fun x hx => by
      have := hB x hx
      rw [Real.norm_eq_abs, abs_le] at this
      exact ⟨by change -B ≤ -F x; linarith [this.2], by change -F x ≤ B; linarith [this.1]⟩
  have hprod := hf.fun_mul hE
  have h1 := ac_anti ht.1 (ac_sub hprod le_rfl ht.1 ht.2) (by
    filter_upwards [h, hk.ae_hasDerivAt_integral] with x hx hx2 hmem
    have hx' : x ∈ Ioo a b := ⟨hmem.1, hmem.2.trans_le ht.2⟩
    obtain ⟨f', h1, h2⟩ := hx hx'
    have h3 : HasDerivAt F (k x) x := hx2 (by rw [uIcc_of_le hab]; exact ⟨hx'.1.le, hx'.2.le⟩) a left_mem_uIcc
    refine ⟨_, h1.fun_mul h3.neg.exp, ?_⟩
    have h4 := Real.exp_pos (-F x)
    simp only [Pi.neg_apply]
    nlinarith)
  have h2 : F a = 0 := intervalIntegral.integral_same
  simp only [h2, neg_zero, Real.exp_zero, mul_one] at h1
  exact nonpos_of_mul_nonpos_left (h1.trans h0) (Real.exp_pos _)

/-- Almost every time of `[0, ∞)`, as a statement about an interval. -/
theorem ae_Ioo_of_ae {P : ℝ → Prop} (h : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), P t) {a b : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ t : ℝ, t ∈ Ioo a b → P t := by
  rw [ae_restrict_iff' measurableSet_Ici] at h
  filter_upwards [h] with t ht hmem
  exact ht (ha.trans hmem.1.le)

end SteepestDescentDeepLinearNetworksAttainsSpeed
