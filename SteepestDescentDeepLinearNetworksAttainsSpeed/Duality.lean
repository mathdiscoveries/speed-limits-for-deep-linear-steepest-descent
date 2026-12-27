/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Schatten
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Hölder's inequality and steepest directions

Hölder's inequality for the pairing of matrices with respect to dual Schatten norms with exponent in
`(1, ∞]`, a steepest direction that attains it, the uniqueness of this direction for finite
exponents and nonzero matrices, norming matrices, and the triangle inequality.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {m n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem dnorm_dec {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {U : Matrix (Fin m) ι ℝ} {V : Matrix (Fin n) ι ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    dnorm p (dec U a V) = (∑ i, a i ^ (p.toReal / (p.toReal - 1))) ^ ((p.toReal - 1) / p.toReal) := by
  have h1 := one_lt_toReal hp hp'
  have h2 : p.toReal / (p.toReal - 1) ≠ 0 := (conj_real h1).pos.ne'
  rw [dnorm, ite_eq_right hp', sum_sval_dec hU hV ha (fun x => x ^ (p.toReal / (p.toReal - 1)))
    (Real.zero_rpow h2)]

theorem dnorm_top_dec {U : Matrix (Fin m) ι ℝ} {V : Matrix (Fin n) ι ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    dnorm ∞ (dec U a V) = ∑ i, a i := by
  rw [dnorm, ite_eq_left rfl]
  exact sum_sval_dec hU hV ha (fun x => x) rfl

theorem dnorm_eq_schatten_one (G : Matrix (Fin m) (Fin n) ℝ) : dnorm ∞ G = schatten 1 G := by
  rw [dnorm, ite_eq_left rfl, schatten, ite_eq_right ENNReal.one_ne_top]
  simp

theorem sval_le_dnorm {p : ℝ≥0∞} (hp : 1 < p) (G : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    sval G i ≤ dnorm p G := by
  by_cases hi : i < n
  · by_cases hp' : p = ∞
    · rw [dnorm, ite_eq_left hp']
      exact Finset.single_le_sum (f := fun i : Fin n => sval G i) (fun i _ => sval_nonneg G i)
        (Finset.mem_univ ⟨i, hi⟩)
    · have h1 := one_lt_toReal hp hp'
      have h2 : 0 < p.toReal / (p.toReal - 1) := (conj_real h1).pos
      have h3 : (p.toReal - 1) / p.toReal = (p.toReal / (p.toReal - 1))⁻¹ := (inv_div _ _).symm
      refine (Real.rpow_le_rpow_iff (sval_nonneg G i) (dnorm_nonneg p G) h2).1 ?_
      rw [dnorm, ite_eq_right hp', h3, Real.rpow_inv_rpow
        (sum_rpow_nonneg (fun i : Fin n => sval_nonneg G i) _) h2.ne']
      exact Finset.single_le_sum (f := fun i : Fin n => sval G i ^ (p.toReal / (p.toReal - 1)))
        (fun i _ => Real.rpow_nonneg (sval_nonneg G i) _) (Finset.mem_univ ⟨i, hi⟩)
  · rw [sval_of_le G (not_lt.1 hi)]
    exact dnorm_nonneg p G

theorem dnorm_zero {p : ℝ≥0∞} (hp : 1 < p) : dnorm p (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  unfold dnorm
  simp only [sval_zero_matrix]
  split_ifs with hp'
  · simp
  · have h1 := one_lt_toReal hp hp'
    have h2 : p.toReal / (p.toReal - 1) ≠ 0 := (conj_real h1).pos.ne'
    simp only [Real.zero_rpow h2, Finset.sum_const_zero]
    exact Real.zero_rpow (by have := (conj_real h1).symm.pos; have : 0 < p.toReal - 1 := by linarith
                             positivity)

theorem dnorm_eq_zero {p : ℝ≥0∞} (hp : 1 < p) {G : Matrix (Fin m) (Fin n) ℝ} : dnorm p G = 0 ↔ G = 0 := by
  constructor
  · intro h
    exact eq_zero_of_sval (le_antisymm (h ▸ sval_le_dnorm hp G 0) (sval_nonneg G 0))
  · rintro rfl
    exact dnorm_zero hp

theorem dnorm_pos {p : ℝ≥0∞} (hp : 1 < p) {G : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0) : 0 < dnorm p G :=
  lt_of_le_of_ne (dnorm_nonneg p G) fun h => hG ((dnorm_eq_zero hp).1 h.symm)

theorem dnorm_smul {p : ℝ≥0∞} (hp : 1 < p) {c : ℝ} (hc : 0 ≤ c) (G : Matrix (Fin m) (Fin n) ℝ) :
    dnorm p (c • G) = c * dnorm p G := by
  unfold dnorm
  split_ifs with hp'
  · simp only [sval_smul hc, ← Finset.mul_sum]
  · have h1 := one_lt_toReal hp hp'
    have h2 : p.toReal / (p.toReal - 1) ≠ 0 := (conj_real h1).pos.ne'
    simp only [sval_smul hc, Real.mul_rpow hc (sval_nonneg G _), ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg hc _) (sum_rpow_nonneg (fun i : Fin n => sval_nonneg G i) _),
      ← inv_div p.toReal, Real.rpow_rpow_inv hc h2]

/-- The steepest direction attains the dual norm. -/
theorem sdir_spec {p : ℝ≥0∞} (hp : 1 < p) (G : Matrix (Fin m) (Fin n) ℝ) :
    schatten p (sdir p G) ≤ 1 ∧ frob G (sdir p G) = dnorm p G := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  by_cases hp' : p = ∞
  · subst hp'
    rw [sdir, ite_eq_left rfl]
    constructor
    · rw [schatten_top, sfun, sval_zero_dec_le (svdU_orth G) (svdV_orth G) _ zero_le_one]
      · intro i; split_ifs <;> norm_num
      · intro i; split_ifs <;> norm_num
    · rw [dnorm, ite_eq_left rfl, sum_sval_svd G (f := fun x => x) rfl, sfun, frob_svd]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ite_eq_left (svdK_pos G i.2), mul_one]
  · have h1 := one_lt_toReal hp hp'
    set P := p.toReal
    have hP : 0 < P := by linarith
    have hP1 : 0 < P - 1 := by linarith
    have hq : P / (P - 1) ≠ 0 := by positivity
    rw [sdir, ite_eq_right hp']
    set D := ∑ i : Fin n, sval G i ^ (P / (P - 1)) with hD
    have hDs : D = ∑ i : Fin (svdK G), sval G i ^ (P / (P - 1)) :=
      sum_sval_svd G (f := fun x => x ^ (P / (P - 1))) (Real.zero_rpow hq)
    have hD0 : 0 ≤ D := sum_rpow_nonneg (fun i : Fin n => sval_nonneg G i) _
    have hc : 0 ≤ (D ^ (1 / P))⁻¹ := inv_nonneg.2 (Real.rpow_nonneg hD0 _)
    have e1 : ∀ i : Fin (svdK G), (sval G i ^ (1 / (P - 1))) ^ P = sval G i ^ (P / (P - 1)) := fun i => by
      rw [← Real.rpow_mul (sval_nonneg G i)]; congr 1; field_simp
    have e2 : ∀ i : Fin (svdK G), sval G i * sval G i ^ (1 / (P - 1)) = sval G i ^ (P / (P - 1)) := fun i => by
      have h0 := svdK_pos G i.2
      rw [← Real.rpow_one_add' h0.le (by positivity)]; congr 1; field_simp; ring
    constructor
    · rw [schatten_smul hp0 hc, sfun, schatten_dec hp0 hp' (svdU_orth G) (svdV_orth G)
        (fun i => Real.rpow_nonneg (sval_nonneg G i) _)]
      change (D ^ (1 / P))⁻¹ * (∑ i : Fin (svdK G), (sval G i ^ (1 / (P - 1))) ^ P) ^ (1 / P) ≤ 1
      simp only [e1]
      rw [← hDs]
      exact inv_mul_le_one
    · rw [frob_smul_right, sfun, frob_svd, dnorm, ite_eq_right hp']
      change (D ^ (1 / P))⁻¹ * ∑ i : Fin (svdK G), sval G i * sval G i ^ (1 / (P - 1)) = D ^ ((P - 1) / P)
      simp only [e2]
      rw [← hDs]
      rcases hD0.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero, Real.zero_rpow (by positivity)]
      · rw [← Real.rpow_neg h0.le]
        nth_rewrite 2 [← Real.rpow_one D]
        rw [← Real.rpow_add h0]
        congr 1
        field_simp; ring

theorem frob_le_dnorm_and {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {G : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0)
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : schatten p X ≤ 1) :
    frob G X ≤ dnorm p G ∧ (dnorm p G ≤ frob G X → X = sdir p G) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have h1 := one_lt_toReal hp hp'
  set P := p.toReal with hPdef
  have hP : 0 < P := by linarith
  have hP1 : 0 < P - 1 := by linarith
  have hq : P / (P - 1) ≠ 0 := by positivity
  have hδ := dnorm_pos hp hG
  set δ := dnorm p G with hδdef
  set D := ∑ i : Fin n, sval G i ^ (P / (P - 1)) with hD
  have hDs : D = ∑ i : Fin (svdK G), sval G i ^ (P / (P - 1)) :=
    sum_sval_svd G (f := fun x => x ^ (P / (P - 1))) (Real.zero_rpow hq)
  have hD0 : 0 ≤ D := sum_rpow_nonneg (fun i : Fin n => sval_nonneg G i) _
  have hδD : δ = D ^ (P / (P - 1))⁻¹ := by
    rw [hδdef, dnorm, ite_eq_right hp', inv_div]
  have hDpos : 0 < D := by
    rcases hD0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (inv_ne_zero hq)] at hδD
      exact absurd hδD hδ.ne'
    · exact h0
  have hδq : δ ^ (P / (P - 1)) = D := by rw [hδD, Real.rpow_inv_rpow hD0 hq]
  have hco : Coupled (svdU G) (svdV G) (svdU X) (svdV X) :=
    ⟨svdU_orth _, svdV_orth _, svdU_orth _, svdV_orth _⟩
  have key := holder_normalized h1 hco (a := fun i => δ⁻¹ * sval G i) (b := fun j => sval X j)
    (fun i => mul_nonneg (inv_nonneg.2 hδ.le) (sval_nonneg G i)) (fun j => sval_nonneg X j)
    (by
      simp only [Real.mul_rpow (inv_nonneg.2 hδ.le) (sval_nonneg G _), ← Finset.mul_sum]
      rw [← hDs, Real.inv_rpow hδ.le, hδq, inv_mul_cancel₀ hDpos.ne'])
    (by
      rw [← sum_sval_svd X (f := fun x => x ^ P) (Real.zero_rpow hP.ne'), ← schatten_rpow hp0 hp' X]
      exact Real.rpow_le_one (schatten_nonneg p X) hX hP.le)
  rw [dec_smul, svd_eq, svd_eq, frob_smul_left] at key
  refine ⟨?_, fun h => ?_⟩
  · have := key.1
    rwa [inv_mul_le_iff₀ hδ, mul_one] at this
  · have h2 := key.2 (by rwa [le_inv_mul_iff₀ hδ, mul_one])
    rw [h2, sdir, ite_eq_right hp', sfun, ← dec_smul]
    congr 1
    ext i
    rw [Real.mul_rpow (inv_nonneg.2 hδ.le) (sval_nonneg G i), Real.inv_rpow hδ.le]
    congr 2
    rw [hδD, ← Real.rpow_mul hD0]
    change D ^ ((P / (P - 1))⁻¹ * (1 / (P - 1))) = D ^ (1 / P)
    congr 1
    field_simp

/-- Hölder's inequality in the form used for steepest ascent. -/
theorem frob_le_dnorm {p : ℝ≥0∞} (hp : 1 < p) (G : Matrix (Fin m) (Fin n) ℝ) {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : schatten p X ≤ 1) : frob G X ≤ dnorm p G := by
  by_cases hG : G = 0
  · rw [hG, frob_zero_left]
    exact dnorm_nonneg p 0
  by_cases hp' : p = ∞
  · subst hp'
    have hco : Coupled (svdU G) (svdV G) (svdU X) (svdV X) :=
      ⟨svdU_orth _, svdV_orth _, svdU_orth _, svdV_orth _⟩
    rw [schatten_top] at hX
    have hX' : ∀ j : ℕ, sval X j ≤ 1 := fun j => (sval_antitone X (Nat.zero_le j)).trans hX
    conv_lhs => rw [← svd_eq G, ← svd_eq X]
    rw [frob_dec_weights, dnorm, ite_eq_left rfl, sum_sval_svd G (f := fun x => x) rfl]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hco.rowDefect_nonneg i
    unfold rowDefect at h1
    calc _ ≤ ∑ j, sval G i * (wpos (svdU G) (svdV G) (svdU X) (svdV X) i j +
          wneg (svdU G) (svdV G) (svdU X) (svdV X) i j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have w1 := wpos_nonneg (U := svdU G) (V := svdV G) (U' := svdU X) (V' := svdV X) i j
          have w2 := wneg_nonneg (U := svdU G) (V := svdV G) (U' := svdU X) (V' := svdV X) i j
          have g0 := sval_nonneg G i
          have x0 := sval_nonneg X j
          have x1 := hX' j
          have hgx : sval G i * sval X j ≤ sval G i := mul_le_of_le_one_right g0 x1
          have hgx0 : 0 ≤ sval G i * sval X j := mul_nonneg g0 x0
          nlinarith [mul_le_mul_of_nonneg_right hgx w1, mul_nonneg hgx0 w2, mul_nonneg g0 w2]
      _ ≤ sval G i := by
          rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right (sval_nonneg G i) (by linarith)
  · exact (frob_le_dnorm_and hp hp' hG hX).1

/-- The uniqueness of the steepest direction. -/
theorem eq_sdir {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {G : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0)
    {X : Matrix (Fin m) (Fin n) ℝ} (hX : schatten p X ≤ 1) (h : dnorm p G ≤ frob G X) : X = sdir p G :=
  (frob_le_dnorm_and hp hp' hG hX).2 h

theorem frob_le_mul {p : ℝ≥0∞} (hp : 1 < p) (G X : Matrix (Fin m) (Fin n) ℝ) :
    frob G X ≤ dnorm p G * schatten p X := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  by_cases hX : X = 0
  · rw [hX, frob_zero_right, schatten_zero hp0, mul_zero]
  · have h1 := schatten_pos hp0 hX
    have h2 := frob_le_dnorm hp G (X := (schatten p X)⁻¹ • X) (by
      rw [schatten_smul hp0 (inv_nonneg.2 h1.le), inv_mul_cancel₀ h1.ne'])
    rwa [frob_smul_right, inv_mul_le_iff₀ h1, mul_comm] at h2

/-- Used for the triangle inequality and for limits of curves of unit speed. -/
theorem exists_norming {p : ℝ≥0∞} (hp : 1 < p) (X : Matrix (Fin m) (Fin n) ℝ) :
    ∃ G : Matrix (Fin m) (Fin n) ℝ, dnorm p G ≤ 1 ∧ frob G X = schatten p X := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  by_cases hX : X = 0
  · exact ⟨0, by rw [dnorm_zero hp]; exact zero_le_one, by rw [hX, frob_zero_right, schatten_zero hp0]⟩
  have hK : 0 < svdK X := by
    by_contra h0
    exact hX (eq_zero_of_sval (svdK_zero X (not_lt.1 h0)))
  by_cases hp' : p = ∞
  · subst hp'
    set f : Fin (svdK X) → ℝ := fun i => if i = ⟨0, hK⟩ then 1 else 0 with hf
    have hf0 : ∀ i, 0 ≤ f i := fun i => by simp only [hf]; split_ifs <;> norm_num
    refine ⟨dec (svdU X) f (svdV X), ?_, ?_⟩
    · rw [dnorm_top_dec (svdU_orth X) (svdV_orth X) hf0]
      simp [hf]
    · rw [frob_comm, frob_svd, schatten_top]
      simp [hf]
  · have h1 := one_lt_toReal hp hp'
    set P := p.toReal with hPdef
    have hP : 0 < P := by linarith
    have hP1 : 0 < P - 1 := by linarith
    have hN := schatten_pos hp0 hX
    set N := schatten p X with hNdef
    have hNp : N ^ P = ∑ i : Fin (svdK X), sval X i ^ P := by
      rw [hNdef, schatten_rpow hp0 hp']
      exact sum_sval_svd X (f := fun x => x ^ P) (Real.zero_rpow hP.ne')
    refine ⟨dec (svdU X) (fun i => (N ^ (P - 1))⁻¹ * sval X i ^ (P - 1)) (svdV X), ?_, ?_⟩
    · rw [dec_smul, dnorm_smul hp (inv_nonneg.2 (Real.rpow_nonneg hN.le _)),
        dnorm_dec hp hp' (svdU_orth X) (svdV_orth X) (fun i => Real.rpow_nonneg (sval_nonneg X i) _)]
      have e1 : ∀ i : Fin (svdK X), (sval X i ^ (P - 1)) ^ (P / (P - 1)) = sval X i ^ P := fun i => by
        rw [← Real.rpow_mul (sval_nonneg X i)]; congr 1; field_simp
      change (N ^ (P - 1))⁻¹ * (∑ i : Fin (svdK X), (sval X i ^ (P - 1)) ^ (P / (P - 1))) ^ ((P - 1) / P) ≤ 1
      simp only [e1]
      rw [← hNp, ← Real.rpow_mul hN.le, mul_div_cancel₀ _ hP.ne']
      exact inv_mul_le_one
    · rw [dec_smul, frob_smul_left, frob_comm, frob_svd]
      have e2 : ∀ i : Fin (svdK X), sval X i * sval X i ^ (P - 1) = sval X i ^ P := fun i => by
        rw [mul_comm, ← Real.rpow_add_one (svdK_pos X i.2).ne']; congr 1; ring
      simp only [e2]
      rw [← hNp, inv_mul_eq_iff_eq_mul₀ (Real.rpow_pos_of_pos hN _).ne', ← Real.rpow_add_one hN.ne']
      congr 1; ring

/-- Used to pass bounds of norms through derivatives and integrals. -/
theorem schatten_le_iff {p : ℝ≥0∞} (hp : 1 < p) (X : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    schatten p X ≤ c ↔ ∀ G, frob G X ≤ c * dnorm p G := by
  constructor
  · intro h G
    exact (frob_le_mul hp G X).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right h (dnorm_nonneg p G))
  · intro h
    obtain ⟨G, h1, h2⟩ := exists_norming hp X
    rw [← h2]
    exact (h G).trans (mul_le_of_le_one_right hc h1)

theorem schatten_add_le {p : ℝ≥0∞} (hp : 1 < p) (X Y : Matrix (Fin m) (Fin n) ℝ) :
    schatten p (X + Y) ≤ schatten p X + schatten p Y := by
  rw [schatten_le_iff hp _ (add_nonneg (schatten_nonneg p X) (schatten_nonneg p Y))]
  intro G
  rw [frob_add_right, add_mul]
  exact add_le_add ((frob_le_mul hp G X).trans (mul_comm _ _).le)
    ((frob_le_mul hp G Y).trans (mul_comm _ _).le)

theorem schatten_sub_le {p : ℝ≥0∞} (hp : 1 < p) (X Y : Matrix (Fin m) (Fin n) ℝ) :
    schatten p (X - Y) ≤ schatten p X + schatten p Y := by
  rw [sub_eq_add_neg, ← schatten_neg Y]
  exact schatten_add_le hp X (-Y)

theorem dnorm_add_le {p : ℝ≥0∞} (hp : 1 < p) (G H : Matrix (Fin m) (Fin n) ℝ) :
    dnorm p (G + H) ≤ dnorm p G + dnorm p H := by
  obtain ⟨h1, h2⟩ := sdir_spec hp (G + H)
  rw [← h2, frob_add_left]
  exact add_le_add (frob_le_dnorm hp G h1) (frob_le_dnorm hp H h1)

theorem dnorm_neg {p : ℝ≥0∞} (hp : 1 < p) (G : Matrix (Fin m) (Fin n) ℝ) : dnorm p (-G) = dnorm p G := by
  have h : ∀ H : Matrix (Fin m) (Fin n) ℝ, dnorm p (-H) ≤ dnorm p H := by
    intro H
    obtain ⟨h1, h2⟩ := sdir_spec hp (-H)
    rw [← h2, frob_neg_left, ← frob_neg_right]
    exact frob_le_dnorm hp H (by rwa [schatten_neg])
  exact le_antisymm (h G) (by simpa using h (-G))

end SteepestDescentDeepLinearNetworksAttainsSpeed
