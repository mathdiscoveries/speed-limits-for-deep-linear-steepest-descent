/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.SVD
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Basic.Real.ConjExponents

/-!
# Schatten norms and duality

Functions of the singular values, Hölder's inequality for the pairing of two matrices with dual
Schatten norms equal to one and at most one, a matrix that attains it, and the uniqueness of that
matrix, for a finite exponent above one.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {m n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-! ### Functions of the singular values -/

/-- The number of nonzero singular values of `A`. -/
def svdK (A : Matrix (Fin m) (Fin n) ℝ) : ℕ := (exists_svd A).choose

theorem svdK_spec (A : Matrix (Fin m) (Fin n) ℝ) : ∃ (_ : svdK A ≤ n) (U : Matrix (Fin m) (Fin (svdK A)) ℝ)
    (V : Matrix (Fin n) (Fin (svdK A)) ℝ), Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, i < svdK A → 0 < sval A i) ∧
      (∀ i, svdK A ≤ i → sval A i = 0) ∧ A = dec U (fun i : Fin (svdK A) => sval A i) V :=
  (exists_svd A).choose_spec

/-- Left singular vectors of `A` for its nonzero singular values, chosen once for all. -/
def svdU (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin (svdK A)) ℝ :=
  (svdK_spec A).choose_spec.choose

/-- Right singular vectors of `A` for its nonzero singular values, matching `svdU`. -/
def svdV (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin (svdK A)) ℝ :=
  (svdK_spec A).choose_spec.choose_spec.choose

theorem svdK_le (A : Matrix (Fin m) (Fin n) ℝ) : svdK A ≤ n := (svdK_spec A).choose

theorem svdU_orth (A : Matrix (Fin m) (Fin n) ℝ) : (svdU A)ᵀ * svdU A = 1 :=
  (svdK_spec A).choose_spec.choose_spec.choose_spec.1

theorem svdV_orth (A : Matrix (Fin m) (Fin n) ℝ) : (svdV A)ᵀ * svdV A = 1 :=
  (svdK_spec A).choose_spec.choose_spec.choose_spec.2.1

theorem svdK_pos (A : Matrix (Fin m) (Fin n) ℝ) {i : ℕ} (hi : i < svdK A) : 0 < sval A i :=
  (svdK_spec A).choose_spec.choose_spec.choose_spec.2.2.1 i hi

theorem svdK_zero (A : Matrix (Fin m) (Fin n) ℝ) {i : ℕ} (hi : svdK A ≤ i) : sval A i = 0 :=
  (svdK_spec A).choose_spec.choose_spec.choose_spec.2.2.2.1 i hi

theorem svd_eq (A : Matrix (Fin m) (Fin n) ℝ) :
    dec (svdU A) (fun i : Fin (svdK A) => sval A i) (svdV A) = A :=
  (svdK_spec A).choose_spec.choose_spec.choose_spec.2.2.2.2.symm

/-- The matrix `U diag(f (σ_i)) Vᵀ`, where `A = U diag(σ_i) Vᵀ` is a compact singular value decomposition of
`A` with its nonzero singular values `σ_i`. The coefficients `f (σ_i)` may be zero or negative. -/
def sfun (f : ℝ → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  dec (svdU A) (fun i : Fin (svdK A) => f (sval A i)) (svdV A)

theorem sfun_dec {U : Matrix (Fin m) ι ℝ} {V : Matrix (Fin n) ι ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {f : ℝ → ℝ} (hf : f 0 = 0) :
    sfun f (dec U a V) = dec U (fun i => f (a i)) V :=
  (Coupled.mk (svdU_orth _) (svdV_orth _) hU hV).dec_eq (fun i => (svdK_pos _ i.2).le) ha
    (svd_eq _) f hf

theorem frob_svd (A : Matrix (Fin m) (Fin n) ℝ) (f : Fin (svdK A) → ℝ) :
    frob A (dec (svdU A) f (svdV A)) = ∑ i : Fin (svdK A), sval A i * f i := by
  have h := frob_dec_same (svdU_orth A) (svdV_orth A) (fun i => sval A i) f
  rwa [svd_eq] at h

theorem sum_sval_svd (A : Matrix (Fin m) (Fin n) ℝ) {f : ℝ → ℝ} (hf : f 0 = 0) :
    ∑ i : Fin n, f (sval A i) = ∑ i : Fin (svdK A), f (sval A i) :=
  (sum_castLE (svdK_le A) (fun i : Fin n => f (sval A i)) fun i hi => by rw [svdK_zero A hi, hf]).symm

/-! ### Schatten norms from a decomposition -/

theorem schatten_dec {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) {U : Matrix (Fin m) ι ℝ} {V : Matrix (Fin n) ι ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    schatten p (dec U a V) = (∑ i, a i ^ p.toReal) ^ (1 / p.toReal) := by
  rw [schatten, ite_eq_right hp', sum_sval_dec hU hV ha (fun x => x ^ p.toReal)
    (Real.zero_rpow (ENNReal.toReal_pos hp hp').ne')]

theorem sval_zero_dec_le {U : Matrix (Fin m) ι ℝ} {V : Matrix (Fin n) ι ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {c : ℝ} (hc : 0 ≤ c) :
    sval (dec U a V) 0 ≤ c ↔ ∀ i, a i ≤ c := by
  have h := sum_sval_dec hU hV ha (fun x => if c < x then (1 : ℝ) else 0) (by simp [hc])
  constructor
  · intro h1 i
    have h2 : ∑ i : Fin n, (if c < sval (dec U a V) i then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [ite_eq_right (not_lt.2 ((sval_antitone _ (Nat.zero_le i)).trans h1))]
    rw [h2] at h
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> simp)).1 h.symm i
      (Finset.mem_univ i)
    by_contra hlt
    rw [ite_eq_left (not_le.1 hlt)] at h3
    exact one_ne_zero h3
  · intro h1
    by_contra hlt
    push Not at hlt
    have h2 : ∑ i, (if c < a i then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (not_lt.2 (h1 i))]
    rw [h2] at h
    have hn : 0 < n := by
      by_contra h0
      rw [sval_of_le _ (by omega)] at hlt
      linarith
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by split_ifs <;> simp)).1 h ⟨0, hn⟩
      (Finset.mem_univ _)
    simp [hlt] at h3

theorem sum_rpow_nonneg {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (r : ℝ) : 0 ≤ ∑ i, a i ^ r :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) r

theorem schatten_nonneg (p : ℝ≥0∞) (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ schatten p A := by
  unfold schatten
  split_ifs
  · exact sval_nonneg A 0
  · exact Real.rpow_nonneg (sum_rpow_nonneg (fun i : Fin n => sval_nonneg A i) _) _

theorem schatten_rpow {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) (A : Matrix (Fin m) (Fin n) ℝ) :
    schatten p A ^ p.toReal = ∑ i : Fin n, sval A i ^ p.toReal := by
  rw [schatten, ite_eq_right hp', one_div, Real.rpow_inv_rpow _ (ENNReal.toReal_pos hp hp').ne']
  exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (sval_nonneg A i) _

theorem schatten_top (A : Matrix (Fin m) (Fin n) ℝ) : schatten ∞ A = sval A 0 := by
  rw [schatten, ite_eq_left rfl]

/-- Every singular value is at most every Schatten norm. -/
theorem sval_le_schatten {p : ℝ≥0∞} (hp : p ≠ 0) (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    sval A i ≤ schatten p A := by
  by_cases hp' : p = ∞
  · rw [hp', schatten_top]
    exact sval_antitone A (Nat.zero_le i)
  · by_cases hi : i < n
    · have h0 := ENNReal.toReal_pos hp hp'
      refine (Real.rpow_le_rpow_iff (sval_nonneg A i) (schatten_nonneg p A) h0).1 ?_
      rw [schatten_rpow hp hp']
      exact Finset.single_le_sum (f := fun i : Fin n => sval A i ^ p.toReal)
        (fun i _ => Real.rpow_nonneg (sval_nonneg A i) _) (Finset.mem_univ ⟨i, hi⟩)
    · rw [sval_of_le A (not_lt.1 hi)]
      exact schatten_nonneg p A

theorem sval_zero_matrix (i : ℕ) : sval (0 : Matrix (Fin m) (Fin n) ℝ) i = 0 := by
  have h := sval_le_schatten (p := 2) (by simp) (0 : Matrix (Fin m) (Fin n) ℝ) i
  rw [schatten_two, frob_zero_left, Real.sqrt_zero] at h
  exact le_antisymm h (sval_nonneg _ _)

theorem eq_zero_of_sval {A : Matrix (Fin m) (Fin n) ℝ} (h : sval A 0 = 0) : A = 0 := by
  rw [← frob_self_eq_zero, ← sum_sval_sq]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [le_antisymm ((sval_antitone A (Nat.zero_le i)).trans h.le) (sval_nonneg A i)]
  simp

theorem schatten_zero {p : ℝ≥0∞} (hp : p ≠ 0) : schatten p (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  unfold schatten
  split_ifs with h
  · exact sval_zero_matrix 0
  · have h0 := ENNReal.toReal_pos hp h
    simp only [sval_zero_matrix, Real.zero_rpow h0.ne', Finset.sum_const_zero]
    exact Real.zero_rpow (by positivity)

theorem schatten_eq_zero {p : ℝ≥0∞} (hp : p ≠ 0) {A : Matrix (Fin m) (Fin n) ℝ} :
    schatten p A = 0 ↔ A = 0 := by
  constructor
  · intro h
    exact eq_zero_of_sval (le_antisymm (h ▸ sval_le_schatten hp A 0) (sval_nonneg A 0))
  · rintro rfl
    exact schatten_zero hp

theorem schatten_pos {p : ℝ≥0∞} (hp : p ≠ 0) {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) :
    0 < schatten p A :=
  lt_of_le_of_ne (schatten_nonneg p A) fun h => hA ((schatten_eq_zero hp).1 h.symm)

theorem sval_smul {c : ℝ} (hc : 0 ≤ c) (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    sval (c • A) i = c * sval A i := by
  have h := sval_dec (svdU_orth A) (svdV_orth A) (a := fun i : Fin (svdK A) => c * sval A i)
    (fun i => mul_nonneg hc (sval_nonneg A i))
    (fun i j hij => mul_le_mul_of_nonneg_left (sval_antitone A hij) hc) i
  rw [dec_smul, svd_eq] at h
  rw [h]
  split_ifs with hi
  · rfl
  · rw [svdK_zero A (not_lt.1 hi), mul_zero]

theorem schatten_smul {p : ℝ≥0∞} (hp : p ≠ 0) {c : ℝ} (hc : 0 ≤ c) (A : Matrix (Fin m) (Fin n) ℝ) :
    schatten p (c • A) = c * schatten p A := by
  unfold schatten
  split_ifs with h
  · exact sval_smul hc A 0
  · have h0 := ENNReal.toReal_pos hp h
    simp only [sval_smul hc, Real.mul_rpow hc (sval_nonneg A _), ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg hc _)
      (sum_rpow_nonneg (fun i : Fin n => sval_nonneg A i) _), one_div,
      Real.rpow_rpow_inv hc h0.ne']

theorem schatten_neg {p : ℝ≥0∞} (A : Matrix (Fin m) (Fin n) ℝ) : schatten p (-A) = schatten p A := by
  have h : ∀ i, sval (-A) i = sval A i := by
    intro i
    have h1 : -A = dec (-svdU A) (fun i : Fin (svdK A) => sval A i) (svdV A) := by
      conv_lhs => rw [← svd_eq A]
      simp only [dec, Matrix.neg_mul]
    have h2 := sval_dec (U := -svdU A) (by simp [svdU_orth A]) (svdV_orth A)
      (fun i : Fin (svdK A) => sval_nonneg A i) (fun i j hij => sval_antitone A hij) i
    rw [← h1] at h2
    rw [h2]
    split_ifs with hi
    · rfl
    · rw [svdK_zero A (not_lt.1 hi)]
  simp only [schatten, h]

/-! ### Duality -/

/-- The norm dual to the Schatten-`p` norm, for `1 < p ≤ ∞`: the Schatten norm for the exponent `p/(p-1)`,
which is `1` for `p = ∞`. -/
def dnorm (p : ℝ≥0∞) (G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  if p = ∞ then ∑ i : Fin n, sval G i
  else (∑ i : Fin n, sval G i ^ (p.toReal / (p.toReal - 1))) ^ ((p.toReal - 1) / p.toReal)

/-- A steepest direction for `G`, for `1 < p ≤ ∞`. If `p < ∞` and `G ≠ 0`, it has the singular vectors of `G`
and the singular values `σ_i ^ (1/(p-1))`, scaled to norm one, for the nonzero singular values `σ_i` of `G`. If
`p = ∞`, all nonzero singular values are replaced by one. For `G = 0` it is `0`. -/
def sdir (p : ℝ≥0∞) (G : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  if p = ∞ then sfun (fun x => if 0 < x then 1 else 0) G
  else ((∑ i : Fin n, sval G i ^ (p.toReal / (p.toReal - 1))) ^ (1 / p.toReal))⁻¹ •
    sfun (fun x => x ^ (1 / (p.toReal - 1))) G

theorem one_lt_toReal {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) : 1 < p.toReal := by
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp

theorem conj_real {p : ℝ} (hp : 1 < p) : (p / (p - 1)).HolderConjugate p :=
  (Real.HolderConjugate.conjExponent hp).symm

theorem dnorm_nonneg (p : ℝ≥0∞) (G : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ dnorm p G := by
  unfold dnorm
  split_ifs
  · exact Finset.sum_nonneg fun i _ => sval_nonneg G i
  · exact Real.rpow_nonneg (sum_rpow_nonneg (fun i : Fin n => sval_nonneg G i) _) _

/-- The identity behind Hölder's inequality and its equality case. -/
theorem holder_identity {U : Matrix (Fin m) ι ℝ} {V : Matrix (Fin n) ι ℝ} {U' : Matrix (Fin m) κ ℝ}
    {V' : Matrix (Fin n) κ ℝ} (a : ι → ℝ) (b : κ → ℝ) (p : ℝ) :
    ∑ i, a i ^ (p / (p - 1)) / (p / (p - 1)) + ∑ j, b j ^ p / p - frob (dec U a V) (dec U' b V') =
      ∑ i, ∑ j, ((a i ^ (p / (p - 1)) / (p / (p - 1)) + b j ^ p / p - a i * b j) * wpos U V U' V' i j +
        (a i ^ (p / (p - 1)) / (p / (p - 1)) + b j ^ p / p + a i * b j) * wneg U V U' V' i j) +
      ∑ i, a i ^ (p / (p - 1)) / (p / (p - 1)) * rowDefect U V U' V' i +
      ∑ j, b j ^ p / p * colDefect U V U' V' j := by
  rw [frob_dec_weights, sum_row (U := U) (V := V) (U' := U') (V' := V')
      (fun i => a i ^ (p / (p - 1)) / (p / (p - 1))),
    sum_col (U := U) (V := V) (U' := U') (V' := V') (fun j => b j ^ p / p)]
  have : ∀ x y z u v : ℝ, x + y + (z + u) - v = (x + z - v) + y + u := by intros; ring
  rw [this]
  congr 2
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Hölder's inequality with the first norm equal to one and the second at most one, and its equality case. -/
theorem holder_normalized {p : ℝ} (hp : 1 < p) {U : Matrix (Fin m) ι ℝ} {V : Matrix (Fin n) ι ℝ}
    {U' : Matrix (Fin m) κ ℝ} {V' : Matrix (Fin n) κ ℝ} (h : Coupled U V U' V') {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (ha1 : ∑ i, a i ^ (p / (p - 1)) = 1) (hb1 : ∑ j, b j ^ p ≤ 1) :
    frob (dec U a V) (dec U' b V') ≤ 1 ∧ (1 ≤ frob (dec U a V) (dec U' b V') →
      dec U' b V' = dec U (fun i => a i ^ (1 / (p - 1))) V) := by
  set q := p / (p - 1) with hq
  have hc : q.HolderConjugate p := conj_real hp
  have hq0 : 0 < q := hc.pos
  have hp0 : 0 < p := by linarith
  have id1 := holder_identity (U := U) (V := V) (U' := U') (V' := V') a b p
  rw [← hq] at id1
  have hsum : 1 / q + 1 / p = 1 := by simpa [one_div] using hc.inv_add_inv_eq_one
  have hA : ∑ i, a i ^ q / q = 1 / q := by rw [← Finset.sum_div, ha1]
  have hB : ∑ j, b j ^ p / p ≤ 1 / p := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hb1 hp0.le
  have y1 : ∀ i j, 0 ≤ a i ^ q / q + b j ^ p / p - a i * b j := fun i j =>
    sub_nonneg.2 (Real.young_inequality_of_nonneg (ha i) (hb j) hc)
  have a0 : ∀ i, 0 ≤ a i ^ q / q := fun i => div_nonneg (Real.rpow_nonneg (ha i) _) hq0.le
  have b0 : ∀ j, 0 ≤ b j ^ p / p := fun j => div_nonneg (Real.rpow_nonneg (hb j) _) hp0.le
  have p1 : ∀ i j, 0 ≤ (a i ^ q / q + b j ^ p / p - a i * b j) * wpos U V U' V' i j +
        (a i ^ q / q + b j ^ p / p + a i * b j) * wneg U V U' V' i j := fun i j =>
    add_nonneg (mul_nonneg (y1 i j) (wpos_nonneg i j))
      (mul_nonneg (add_nonneg (add_nonneg (a0 i) (b0 j)) (mul_nonneg (ha i) (hb j))) (wneg_nonneg i j))
  have p2 : ∀ i, 0 ≤ a i ^ q / q * rowDefect U V U' V' i := fun i => mul_nonneg (a0 i) (h.rowDefect_nonneg i)
  have p3 : ∀ j, 0 ≤ b j ^ p / p * colDefect U V U' V' j := fun j => mul_nonneg (b0 j) (h.colDefect_nonneg j)
  have q1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => p1 i j
  have q2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => p2 i
  have q3 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => p3 j
  refine ⟨by linarith, fun hge => ?_⟩
  have r1 : ∀ i j, (a i ^ q / q + b j ^ p / p - a i * b j) * wpos U V U' V' i j +
        (a i ^ q / q + b j ^ p / p + a i * b j) * wneg U V U' V' i j = 0 := by
    intro i j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => p1 i j)).1
      (le_antisymm (by linarith) q1) i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => p1 i j)).1 this j (Finset.mem_univ j)
  have r2 : ∀ i, a i ^ q / q * rowDefect U V U' V' i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => p2 i)).1 (le_antisymm (by linarith) q2) i
      (Finset.mem_univ i)
  have r3 : ∀ j, b j ^ p / p * colDefect U V U' V' j = 0 := fun j =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => p3 j)).1 (le_antisymm (by linarith) q3) j
      (Finset.mem_univ j)
  have za : ∀ i, a i ^ q / q = 0 → a i = 0 := fun i hi => by
    rcases div_eq_zero_iff.1 hi with h0 | h0
    · exact (Real.rpow_eq_zero (ha i) hq0.ne').1 h0
    · exact absurd h0 hq0.ne'
  have zb : ∀ j, b j ^ p / p = 0 → b j = 0 := fun j hj => by
    rcases div_eq_zero_iff.1 hj with h0 | h0
    · exact (Real.rpow_eq_zero (hb j) hp0.ne').1 h0
    · exact absurd h0 hp0.ne'
  have hr0 : 1 / (p - 1) ≠ 0 := by
    have : 0 < p - 1 := by linarith
    positivity
  rw [← sub_eq_zero, ← frob_self_eq_zero, (Coupled.mk h.hU' h.hV' h.hU h.hV).frob_sub]
  have sw : ∀ i j, wpos U' V' U V j i = wpos U V U' V' i j := by
    intro i j
    have e1 : ∀ {k : ℕ} (X : Matrix (Fin k) ι ℝ) (Y : Matrix (Fin k) κ ℝ), (Yᵀ * X) j i = (Xᵀ * Y) i j := by
      intro k X Y
      rw [← Matrix.transpose_apply (Yᵀ * X), Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [wpos, e1 U U', e1 V V']
  have sw' : ∀ i j, wneg U' V' U V j i = wneg U V U' V' i j := by
    intro i j
    have e1 : ∀ {k : ℕ} (X : Matrix (Fin k) ι ℝ) (Y : Matrix (Fin k) κ ℝ), (Yᵀ * X) j i = (Xᵀ * Y) i j := by
      intro k X Y
      rw [← Matrix.transpose_apply (Yᵀ * X), Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [wneg, e1 U U', e1 V V']
  have sr : ∀ j, rowDefect U' V' U V j = colDefect U V U' V' j := fun j => by
    simp only [rowDefect, colDefect, sw, sw']
  have sc : ∀ i, colDefect U' V' U V i = rowDefect U V U' V' i := fun i => by
    simp only [rowDefect, colDefect, sw, sw']
  simp only [sw, sw', sr, sc]
  have e1 : ∀ i j, (b j - a i ^ (1 / (p - 1))) * (b j - a i ^ (1 / (p - 1))) * wpos U V U' V' i j +
      (b j + a i ^ (1 / (p - 1))) * (b j + a i ^ (1 / (p - 1))) * wneg U V U' V' i j = 0 := by
    intro i j
    have s1 := mul_nonneg (y1 i j) (wpos_nonneg (U := U) (V := V) (U' := U') (V' := V') i j)
    have s2 := mul_nonneg (add_nonneg (add_nonneg (a0 i) (b0 j)) (mul_nonneg (ha i) (hb j)))
      (wneg_nonneg (U := U) (V := V) (U' := U') (V' := V') i j)
    have t1 : (b j - a i ^ (1 / (p - 1))) * (b j - a i ^ (1 / (p - 1))) * wpos U V U' V' i j = 0 := by
      rcases mul_eq_zero.1 (le_antisymm (by linarith [r1 i j]) s1) with h0 | h0
      · have h1 : a i * b j = a i ^ q / q + b j ^ p / p := by linarith
        have h2 := (Real.young_inequality_eq_iff_of_nonneg (ha i) (hb j) hc).1 h1
        have h3 : b j = a i ^ (1 / (p - 1)) := by
          rw [← Real.rpow_rpow_inv (hb j) hp0.ne', ← h2, ← Real.rpow_mul (ha i)]
          congr 1
          have : p - 1 ≠ 0 := by linarith
          rw [hq]; field_simp
        rw [h3, sub_self, zero_mul, zero_mul]
      · rw [h0, mul_zero]
    have t2 : (b j + a i ^ (1 / (p - 1))) * (b j + a i ^ (1 / (p - 1))) * wneg U V U' V' i j = 0 := by
      rcases mul_eq_zero.1 (le_antisymm (by linarith [r1 i j]) s2) with h0 | h0
      · have h1 := mul_nonneg (ha i) (hb j)
        rw [za i (by linarith [a0 i, b0 j]), zb j (by linarith [a0 i, b0 j]), Real.zero_rpow hr0]
        simp
      · rw [h0, mul_zero]
    rw [t1, t2, add_zero]
  have e2 : ∀ i, a i ^ (1 / (p - 1)) * a i ^ (1 / (p - 1)) * rowDefect U V U' V' i = 0 := by
    intro i
    rcases mul_eq_zero.1 (r2 i) with h0 | h0
    · rw [za i h0, Real.zero_rpow hr0]; simp
    · rw [h0, mul_zero]
  have e3 : ∀ j, b j * b j * colDefect U V U' V' j = 0 := by
    intro j
    rcases mul_eq_zero.1 (r3 j) with h0 | h0
    · rw [zb j h0]; simp
    · rw [h0, mul_zero]
  simp only [e1, e2, e3, Finset.sum_const_zero, add_zero]

end SteepestDescentDeepLinearNetworksAttainsSpeed
