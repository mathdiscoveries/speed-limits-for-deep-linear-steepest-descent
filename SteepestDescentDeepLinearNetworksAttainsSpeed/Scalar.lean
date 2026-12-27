/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Curves
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Frobenius
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-!
# The scalar network with two layers

The worked example behind the tests in `Sanity.lean`: `L = 2`, all widths are `1` and the target is the
`1 × 1` matrix `1`. Weights are pairs `(a, b)` of real numbers, with product `b a`. For all nonzero exponents
`p_1` and `p_2` there is an explicit solution of the flow from `(a, a)` for `0 ≤ a ≤ 1`, and a formula for the
product along every solution from `(a, a)` for `0 < a < 1`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

/-- The widths `1, 1, 1` of the scalar network with two layers. -/
abbrev ones : Fin (2 + 1) → ℕ := fun _ => 1

/-- The weights with the entry `a` in the first and `b` in the second layer. -/
def pair (a b : ℝ) : Layers ones := fun l _ _ => ![a, b] l

/-- The target `1`. -/
abbrev unitTarget : Matrix (Fin (ones (Fin.last 2))) (Fin (ones 0)) ℝ := (1 : Matrix (Fin 1) (Fin 1) ℝ)

theorem pair_zero (a b : ℝ) (i j) : pair a b 0 i j = a := rfl

theorem pair_one (a b : ℝ) (i j) : pair a b 1 i j = b := rfl

theorem eq_pair (W : Layers ones) : W = pair (W 0 0 0) (W 1 0 0) := by
  funext l i j
  fin_cases l <;> fin_cases i <;> fin_cases j <;> rfl

theorem pair_inj {a b c d : ℝ} : pair a b = pair c d ↔ a = c ∧ b = d := by
  refine ⟨fun H => ⟨congrFun (congrFun (congrFun H 0) 0) 0, congrFun (congrFun (congrFun H 1) 0) 0⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  rfl

theorem smul_pair (c a b : ℝ) : c • pair a b = pair (c * a) (c * b) := by
  rw [eq_pair (c • pair a b)]
  rfl

theorem net_apply (W : Layers ones) (i : Fin (ones (Fin.last 2))) (j : Fin (ones 0)) :
    net W i j = W 1 0 0 * W 0 0 0 := by
  fin_cases i
  fin_cases j
  change (Matrix.of (W 1) * (Matrix.of (W 0) * (1 : Matrix (Fin 1) (Fin 1) ℝ))) 0 0 = _
  rw [Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_one]
  rfl

theorem net_pair (a b : ℝ) : net (pair a b) = (b * a) • unitTarget := by
  ext i j
  rw [net_apply]
  fin_cases i
  fin_cases j
  simp [pair_zero, pair_one]

theorem schatten_ones {p : ℝ≥0∞} (hp : p ≠ 0)
    (A : Matrix (Fin (ones (Fin.last 2))) (Fin (ones 0)) ℝ) : schatten p A = |A 0 0| :=
  schatten_one hp A

theorem schatten_layer {p : ℝ≥0∞} (hp : p ≠ 0) (l : Fin 2)
    (X : Fin (ones l.succ) → Fin (ones l.castSucc) → ℝ) : schatten p (Matrix.of X) = |X 0 0| :=
  schatten_one hp (Matrix.of X)

theorem frob_ones (A B : Matrix (Fin (ones (Fin.last 2))) (Fin (ones 0)) ℝ) :
    frob A B = A 0 0 * B 0 0 := by
  rw [frob_eq_sum]
  simp

theorem layerPairing_zero (c : ℝ) (W : Layers ones) (X : Fin 1 → Fin 1 → ℝ) :
    layerPairing (c • unitTarget) W 0 X = c * (W 1 0 0 * X 0 0) := by
  rw [layerPairing, frob_ones, net_apply, Function.update_self, Function.update_of_ne (by decide)]
  simp

theorem layerPairing_one (c : ℝ) (W : Layers ones) (X : Fin 1 → Fin 1 → ℝ) :
    layerPairing (c • unitTarget) W 1 X = c * (X 0 0 * W 0 0 0) := by
  rw [layerPairing, frob_ones, net_apply, Function.update_self, Function.update_of_ne (by decide)]
  simp

/-- Steepest directions of the scalar network, for a residual `c`. -/
theorem scalar_isSteepest_iff {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℝ) (W : Layers ones) :
    (∀ l, ∀ X : Layers ones, IsSteepest p (c • unitTarget) W l (X l) ↔
      |X l 0 0| ≤ 1 ∧ ∀ y : ℝ, |y| ≤ 1 → c * (W l.rev 0 0 * y) ≤ c * (W l.rev 0 0 * X l 0 0)) := by
  intro l X
  unfold IsSteepest
  rw [schatten_layer hp]
  refine and_congr_right fun _ => ⟨fun H y hy => ?_, fun H Y hY => ?_⟩
  · have := H (fun _ _ => y) (by rw [schatten_layer hp]; exact hy)
    fin_cases l
    · simp only [Fin.zero_eta, layerPairing_zero] at this
      exact this
    · have h2 : c * (y * W 0 0 0) ≤ c * (X 1 0 0 * W 0 0 0) := by
        simpa only [Fin.mk_one, layerPairing_one] using this
      rw [mul_comm y, mul_comm (X 1 0 0)] at h2
      exact h2
  · rw [schatten_layer hp] at hY
    have := H (Y 0 0) hY
    fin_cases l
    · simp only [Fin.zero_eta, layerPairing_zero]
      exact this
    · simp only [Fin.mk_one, layerPairing_one]
      rw [mul_comm (Y 0 0), mul_comm (X 1 0 0)]
      exact this

/-- If the residual and the other layer are positive, the steepest direction is `1`. -/
theorem steepest_eq_one {c w x : ℝ} (hc : 0 < c) (hw : 0 < w) (hx : |x| ≤ 1)
    (H : ∀ y : ℝ, |y| ≤ 1 → c * (w * y) ≤ c * (w * x)) : x = 1 := by
  have h1 := H 1 (by simp)
  have h2 : 1 ≤ x := le_of_mul_le_mul_left (le_of_mul_le_mul_left h1 hc) hw
  exact le_antisymm (abs_le.1 hx).2 h2

theorem steepest_one {c w : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w) (y : ℝ) (hy : |y| ≤ 1) :
    c * (w * y) ≤ c * (w * 1) :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_le.1 hy).2 hw) hc

theorem unitTarget_sub_net (W : Layers ones) :
    unitTarget - net W = (1 - W 1 0 0 * W 0 0 0) • unitTarget := by
  conv_lhs => rw [eq_pair W, net_pair]
  rw [sub_smul, one_smul]

theorem ae_pos_time : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), 0 < t := by
  rw [ae_restrict_iff' measurableSet_Ici]
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [h0] with t ht hmem
  exact lt_of_le_of_ne hmem (Ne.symm ht)

theorem velocity_pair (f g : ℝ → ℝ) (t : ℝ) :
    velocity (fun t => pair (f t) (g t)) t = pair (deriv f t) (deriv g t) := by
  rw [eq_pair (velocity (fun t => pair (f t) (g t)) t)]
  rfl

theorem isPath_pair {f g : ℝ → ℝ} (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) :
    IsPath fun t => pair (f t) (g t) := by
  refine isPath_of_lipschitz (K := 1) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun l => (dist_pi_le_iff dist_nonneg).2 fun i =>
    (dist_pi_le_iff dist_nonneg).2 fun j => ?_
  have h1 := hf.dist_le_mul x y
  have h2 := hg.dist_le_mul x y
  rw [NNReal.coe_one, one_mul] at h1 h2
  fin_cases l
  · exact h1
  · exact h2

/-- An explicit solution of the flow. It starts at `(a, a)` if `a ≤ 1`, and stays at the target `(1, 1)` if `a ≥ 1`. -/
theorem flow_pair {p : Fin 2 → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    Flow p unitTarget (fun t => pair (min (a + t) 1) (min (a + t) 1)) := by
  have hl : LipschitzWith 1 fun t : ℝ => min (a + t) 1 :=
    LipschitzWith.min_const (LipschitzWith.of_dist_le_mul fun x y => by simp) 1
  refine ⟨isPath_pair hl hl, ?_⟩
  have hne : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), t ≠ 1 - a :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  filter_upwards [ae_pos_time, hne] with t ht htne l
  rw [unitTarget_sub_net, velocity_pair (fun t => min (a + t) 1) (fun t => min (a + t) 1),
    scalar_isSteepest_iff (hp _)]
  rcases lt_or_gt_of_ne htne with hlt | hgt
  · have hev : (fun t : ℝ => min (a + t) 1) =ᶠ[𝓝 t] fun t => a + t := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact min_eq_left (by linarith [show x < 1 - a from hx])
    have hd : deriv (fun t : ℝ => min (a + t) 1) t = 1 := by rw [hev.deriv_eq]; simp
    have hv : min (a + t) 1 = a + t := min_eq_left (by linarith)
    rw [hd]
    simp only [pair_zero, pair_one, hv]
    have h0 : 0 ≤ a + t := by positivity
    have hc : 0 ≤ 1 - (a + t) * (a + t) := by nlinarith
    fin_cases l
    · exact ⟨by simp [pair_zero], fun y hy => steepest_one hc h0 y hy⟩
    · exact ⟨by simp [pair_one], fun y hy => steepest_one hc h0 y hy⟩
  · have hev : (fun t : ℝ => min (a + t) 1) =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      exact min_eq_right (by linarith [show 1 - a < x from hx])
    have hd : deriv (fun t : ℝ => min (a + t) 1) t = 0 := by rw [hev.deriv_eq]; simp
    have hv : min (a + t) 1 = 1 := min_eq_right (by linarith)
    rw [hd]
    simp only [pair_zero, pair_one, hv]
    refine ⟨?_, fun y _ => by simp⟩
    fin_cases l <;> simp [pair]

/-- Used in `flow_product`: the product never moves away from the target. -/
theorem residual_mul_deriv_nonneg {p : Fin 2 → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {W : ℝ → Layers ones} {c : ℝ → ℝ}
    (hpath : IsPath W) (H : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ l,
      IsSteepest (p l) (c t • unitTarget) (W t) l (velocity W t l)) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      0 ≤ c t * deriv (fun t => W t 1 0 0 * W t 0 0 0) t := by
  filter_upwards [H, (hpath.entry 0 0 0).ae_differentiableAt, (hpath.entry 1 0 0).ae_differentiableAt]
    with t ht h0 h1
  have e0 := ((scalar_isSteepest_iff (hp _) _ _ _ _).1 (ht 0)).2 0 (by simp)
  have e1 := ((scalar_isSteepest_iff (hp _) _ _ _ _).1 (ht 1)).2 0 (by simp)
  have hd : deriv (fun t => W t 1 0 0 * W t 0 0 0) t =
      velocity W t 1 0 0 * W t 0 0 0 + W t 1 0 0 * velocity W t 0 0 0 := deriv_fun_mul h1 h0
  have r0 : c t * (W t 1 0 0 * 0) ≤ c t * (W t 1 0 0 * velocity W t 0 0 0) := e0
  have r1 : c t * (W t 0 0 0 * 0) ≤ c t * (W t 0 0 0 * velocity W t 1 0 0) := e1
  rw [hd]
  linarith

theorem speed_le {p : Fin 2 → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {W : ℝ → Layers ones} {R : ℝ → Matrix _ _ ℝ}
    (hpath : IsPath W) (H : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ l,
      IsSteepest (p l) (R t) (W t) l (velocity W t l)) (l : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    W t l 0 0 ≤ W 0 l 0 0 + t := by
  have := (hpath.entry l 0 0).sub_le (c := 1) le_rfl ht (by
    filter_upwards [H] with t ht _
    have h1 := (ht l).1
    rw [schatten_layer (hp _)] at h1
    exact (abs_le.1 h1).2)
  linarith

/-- Used in `flow_product`, for the weights before the target is reached. -/
theorem pos_of_ne_zero {f : ℝ → ℝ} (hf : IsAC f) (h0 : 0 < f 0) {t : ℝ} (ht : 0 ≤ t)
    (hne : ∀ s ∈ Icc 0 t, f s ≠ 0) : 0 < f t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht (hf.continuousOn le_rfl ht) ⟨hcon, h0.le⟩
  exact hne s hs hs0

/-- The product along every solution of the flow from an equal positive pair. -/
theorem flow_product {p : Fin 2 → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {W : ℝ → Layers ones} (hW : Flow p unitTarget W)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (h0 : W 0 = pair a a) {t : ℝ} (ht : 0 ≤ t) :
    W t 1 0 0 * W t 0 0 0 = min ((a + t) ^ 2) 1 := by
  set P : ℝ → ℝ := fun t => W t 1 0 0 * W t 0 0 0 with hP
  have H : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ l,
      IsSteepest (p l) ((1 - P t) • unitTarget) (W t) l (velocity W t l) := by
    filter_upwards [hW.2] with t ht l
    rw [← unitTarget_sub_net]
    exact ht l
  have hA := hW.1.entry 0 0 0
  have hB := hW.1.entry 1 0 0
  have a0 : W 0 0 0 0 = a := by rw [h0]; rfl
  have b0 : W 0 1 0 0 = a := by rw [h0]; rfl
  have hPac : IsAC P := hB.mul hA
  have hP0 : P 0 = a ^ 2 := by simp only [hP, a0, b0]; ring
  -- the squared residual is nonincreasing
  have hres : ∀ s r : ℝ, 0 ≤ s → s ≤ r → (1 - P r) ^ 2 ≤ (1 - P s) ^ 2 := fun s r hs hsr => by
    have hac : IsAC fun t => (1 - P t) * (1 - P t) := by
      have h1 : IsAC fun t => 1 - P t := fun T hT =>
        ((LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval).fun_sub (hPac T hT)
      exact h1.mul h1
    have := hac.sub_le (c := 0) hs hsr (by
      filter_upwards [residual_mul_deriv_nonneg hp hW.1 H, hPac.ae_differentiableAt] with t ht hd _
      have hd1 : HasDerivAt (fun t => 1 - P t) (- deriv P t) t := by
        simpa using hd.hasDerivAt.const_sub 1
      rw [(hd1.fun_mul hd1).deriv]
      have : 0 ≤ (1 - P t) * deriv P t := ht
      linarith)
    simp only [zero_mul] at this
    rw [sq, sq]
    linarith
  have hPpos : ∀ s, 0 ≤ s → 0 < P s := fun s hs => by
    have h1 := hres 0 s le_rfl hs
    rw [hP0] at h1
    have h2 : 0 < a ^ 2 := by positivity
    have h3 : a ^ 2 < 1 := by nlinarith
    nlinarith [abs_le_of_sq_le_sq h1 (by linarith : (0 : ℝ) ≤ 1 - a ^ 2)]
  have stay : ∀ s r : ℝ, 0 ≤ s → s ≤ r → P s = 1 → P r = 1 := fun s r hs hsr h1 => by
    have := hres s r hs hsr
    rw [h1, sub_self] at this
    nlinarith [sq_nonneg (1 - P r)]
  have reach : ∀ s : ℝ, 0 ≤ s → 1 ≤ P s → ∃ r ∈ Icc 0 s, P r = 1 := fun s hs h1 => by
    obtain ⟨r, hr, hr1⟩ := intermediate_value_Icc hs (hPac.continuousOn le_rfl hs)
      (show (1 : ℝ) ∈ Icc (P 0) (P s) from ⟨by rw [hP0]; nlinarith, h1⟩)
    exact ⟨r, hr, hr1⟩
  have posA : ∀ s, 0 ≤ s → 0 < W s 0 0 0 := fun s hs => pos_of_ne_zero hA (by rw [a0]; exact ha) hs
    fun r hr h => by have := hPpos r hr.1; simp only [hP, h, mul_zero] at this; exact lt_irrefl _ this
  have posB : ∀ s, 0 ≤ s → 0 < W s 1 0 0 := fun s hs => pos_of_ne_zero hB (by rw [b0]; exact ha) hs
    fun r hr h => by have := hPpos r hr.1; simp only [hP, h, zero_mul] at this; exact lt_irrefl _ this
  have upA := speed_le hp hW.1 hW.2 0 ht
  have upB := speed_le hp hW.1 hW.2 1 ht
  rw [a0] at upA
  rw [b0] at upB
  have hupper : P t ≤ (a + t) ^ 2 := by
    rw [sq]
    exact mul_le_mul upB upA (posA t ht).le (by positivity)
  change P t = _
  rcases lt_or_ge (P t) 1 with hlt | hge
  · have hbelow : ∀ s ∈ Icc 0 t, P s < 1 := fun s hs => by
      by_contra hcon
      obtain ⟨r, hr, hr1⟩ := reach s hs.1 (not_lt.1 hcon)
      exact hlt.ne (stay r t hr.1 (hr.2.trans hs.2) hr1)
    have key : ∀ l : Fin 2, W 0 l 0 0 + t ≤ W t l 0 0 := fun l => by
      have := (hW.1.entry l 0 0).sub_ge (c := 1) le_rfl ht (by
        filter_upwards [H] with s hs hmem
        have e := (scalar_isSteepest_iff (hp _) _ _ _ _).1 (hs l)
        have hw : 0 < W s l.rev 0 0 := by
          fin_cases l
          · exact posB s hmem.1.le
          · exact posA s hmem.1.le
        exact (steepest_eq_one (sub_pos.2 (hbelow s ⟨hmem.1.le, hmem.2.le⟩)) hw e.1 e.2).ge)
      linarith
    have kA := key 0
    have kB := key 1
    rw [a0] at kA
    rw [b0] at kB
    have hEq : P t = (a + t) ^ 2 := by
      simp only [hP, le_antisymm upA kA, le_antisymm upB kB]
      ring
    rw [hEq, min_eq_left (hEq ▸ hlt.le)]
  · obtain ⟨r, hr, hr1⟩ := reach t ht hge
    have h1 := stay r t hr.1 hr.2 hr1
    rw [h1, min_eq_right (h1 ▸ hupper)]

end SteepestDescentDeepLinearNetworksAttainsSpeed
