/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Frobenius
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Two singular value decompositions side by side

For matrices `U a Vᵀ` and `U' b V'ᵀ` with orthonormal columns, the inner product is a sum of `a i * b j`
against the difference of two nonnegative weights whose row and column sums are at most one. This turns
statements about matrices that share no singular vectors into statements about pairs of real numbers.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {m n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The matrix `U diag(a) Vᵀ`. -/
def dec (U : Matrix (Fin m) ι ℝ) (a : ι → ℝ) (V : Matrix (Fin n) ι ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  U * Matrix.diagonal a * Vᵀ

theorem frob_comm (A B : Matrix (Fin m) (Fin n) ℝ) : frob A B = frob B A := by
  simp only [frob_eq_sum, mul_comm]

theorem frob_add_left (A B C : Matrix (Fin m) (Fin n) ℝ) : frob (A + B) C = frob A C + frob B C := by
  simp only [frob_eq_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem frob_add_right (A B C : Matrix (Fin m) (Fin n) ℝ) : frob A (B + C) = frob A B + frob A C := by
  rw [frob_comm, frob_add_left, frob_comm B, frob_comm C]

theorem frob_smul_left (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) : frob (c • A) B = c * frob A B := by
  simp only [frob_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem frob_smul_right (c : ℝ) (A B : Matrix (Fin m) (Fin n) ℝ) : frob A (c • B) = c * frob A B := by
  rw [frob_comm, frob_smul_left, frob_comm]

theorem frob_neg_left (A B : Matrix (Fin m) (Fin n) ℝ) : frob (-A) B = -frob A B := by
  rw [← neg_one_smul ℝ A, frob_smul_left, neg_one_mul]

theorem frob_neg_right (A B : Matrix (Fin m) (Fin n) ℝ) : frob A (-B) = -frob A B := by
  rw [frob_comm, frob_neg_left, frob_comm]

theorem frob_sub_left (A B C : Matrix (Fin m) (Fin n) ℝ) : frob (A - B) C = frob A C - frob B C := by
  rw [sub_eq_add_neg, frob_add_left, frob_neg_left, sub_eq_add_neg]

theorem frob_sub_right (A B C : Matrix (Fin m) (Fin n) ℝ) : frob A (B - C) = frob A B - frob A C := by
  rw [frob_comm, frob_sub_left, frob_comm B, frob_comm C]

@[simp] theorem frob_zero_left (B : Matrix (Fin m) (Fin n) ℝ) : frob 0 B = 0 := by
  simp [frob_eq_sum]

@[simp] theorem frob_zero_right (B : Matrix (Fin m) (Fin n) ℝ) : frob B 0 = 0 := by
  simp [frob_eq_sum]

theorem frob_self_nonneg (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frob A A := by
  rw [frob_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

theorem frob_self_eq_zero {A : Matrix (Fin m) (Fin n) ℝ} : frob A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [frob_eq_sum] at h
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun i => ∑ j, A i j * A i j)
      (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _)).1 h i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun j => A i j * A i j)
      (fun j _ => mul_self_nonneg _)).1 h1 j (Finset.mem_univ j)
    exact mul_self_eq_zero.1 h2
  · rintro rfl
    simp

theorem frob_sub_self (A B : Matrix (Fin m) (Fin n) ℝ) :
    frob (A - B) (A - B) = frob A A + frob B B - 2 * frob A B := by
  rw [frob_sub_left, frob_sub_right, frob_sub_right, frob_comm B A]
  ring

/-- `⟨A, X B⟩ = ⟨Xᵀ A, B⟩`. -/
theorem frob_mul_left {k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin m) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) : frob A (X * B) = frob (Xᵀ * A) B := by
  simp only [frob, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- `⟨A, B X⟩ = ⟨A Xᵀ, B⟩`. -/
theorem frob_mul_right {k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin m) (Fin k) ℝ)
    (X : Matrix (Fin k) (Fin n) ℝ) : frob A (B * X) = frob (A * Xᵀ) B := by
  simp only [frob, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem frob_transpose (A B : Matrix (Fin m) (Fin n) ℝ) : frob Aᵀ Bᵀ = frob A B := by
  simp only [frob_eq_sum, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- The overlaps of two decompositions, summed against the two sets of singular values. -/
theorem frob_dec (U : Matrix (Fin m) ι ℝ) (a : ι → ℝ) (V : Matrix (Fin n) ι ℝ)
    (U' : Matrix (Fin m) κ ℝ) (b : κ → ℝ) (V' : Matrix (Fin n) κ ℝ) :
    frob (dec U a V) (dec U' b V') = ∑ i, ∑ j, a i * b j * ((Uᵀ * U') i j * (Vᵀ * V') i j) := by
  have h1 : frob (dec U a V) (dec U' b V') =
      ((Matrix.diagonal a * (Uᵀ * U') * Matrix.diagonal b) * (Vᵀ * V')ᵀ).trace := by
    simp only [frob, dec, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := Matrix.diagonal a * (Uᵀ * U') * Matrix.diagonal b),
    Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem frob_dec_same {U : Matrix (Fin m) ι ℝ} {V : Matrix (Fin n) ι ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (a b : ι → ℝ) : frob (dec U a V) (dec U b V) = ∑ i, a i * b i := by
  rw [frob_dec, hU, hV]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.one_apply_ne' hj]) (by simp)]
  simp

/-- Bessel's inequality for the columns of `U`. -/
theorem bessel {U : Matrix (Fin m) ι ℝ} (hU : Uᵀ * U = 1) (x : Fin m → ℝ) :
    ∑ i, (Uᵀ *ᵥ x) i ^ 2 ≤ ∑ k, x k ^ 2 := by
  have h1 : 0 ≤ ∑ k, (x k - (U *ᵥ (Uᵀ *ᵥ x)) k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ k, x k * (U *ᵥ (Uᵀ *ᵥ x)) k = ∑ i, (Uᵀ *ᵥ x) i ^ 2 := by
    have : x ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simpa [dotProduct, sq] using this
  have h3 : ∑ k, (U *ᵥ (Uᵀ *ᵥ x)) k ^ 2 = ∑ i, (Uᵀ *ᵥ x) i ^ 2 := by
    have : (U *ᵥ (Uᵀ *ᵥ x)) ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) = (Uᵀ *ᵥ x) ⬝ᵥ (Uᵀ *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
        Matrix.one_mulVec]
    simpa [dotProduct, sq] using this
  have h4 : ∑ k, (x k - (U *ᵥ (Uᵀ *ᵥ x)) k) ^ 2 =
      ∑ k, x k ^ 2 - 2 * ∑ k, x k * (U *ᵥ (Uᵀ *ᵥ x)) k + ∑ k, (U *ᵥ (Uᵀ *ᵥ x)) k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h4, h2, h3] at h1
  linarith

theorem overlap_row {U : Matrix (Fin m) ι ℝ} {U' : Matrix (Fin m) κ ℝ} (hU : Uᵀ * U = 1)
    (hU' : U'ᵀ * U' = 1) (i : ι) : ∑ j, (Uᵀ * U') i j ^ 2 ≤ 1 := by
  have h := bessel hU' (fun k => U k i)
  have h1 : ∑ k, U k i ^ 2 = 1 := by
    have := congrFun (congrFun hU i) i
    simpa [Matrix.mul_apply, sq] using this
  rw [h1] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) h
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem overlap_col {U : Matrix (Fin m) ι ℝ} {U' : Matrix (Fin m) κ ℝ} (hU : Uᵀ * U = 1)
    (hU' : U'ᵀ * U' = 1) (j : κ) : ∑ i, (Uᵀ * U') i j ^ 2 ≤ 1 := by
  have h := overlap_row hU' hU j
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
  have : (Uᵀ * U') i j = (U'ᵀ * U) j i := by
    rw [← Matrix.transpose_apply (U'ᵀ * U), Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [this]

/-- The weight of the pair `(i, j)` for singular vectors that agree. -/
def wpos (U : Matrix (Fin m) ι ℝ) (V : Matrix (Fin n) ι ℝ) (U' : Matrix (Fin m) κ ℝ)
    (V' : Matrix (Fin n) κ ℝ) (i : ι) (j : κ) : ℝ := (((Uᵀ * U') i j + (Vᵀ * V') i j) / 2) ^ 2

/-- The weight of the pair `(i, j)` for singular vectors that agree up to one sign. -/
def wneg (U : Matrix (Fin m) ι ℝ) (V : Matrix (Fin n) ι ℝ) (U' : Matrix (Fin m) κ ℝ)
    (V' : Matrix (Fin n) κ ℝ) (i : ι) (j : κ) : ℝ := (((Uᵀ * U') i j - (Vᵀ * V') i j) / 2) ^ 2

/-- Two decompositions with orthonormal columns, as a pair of hypotheses about both. -/
structure Coupled (U : Matrix (Fin m) ι ℝ) (V : Matrix (Fin n) ι ℝ) (U' : Matrix (Fin m) κ ℝ)
    (V' : Matrix (Fin n) κ ℝ) : Prop where
  hU : Uᵀ * U = 1
  hV : Vᵀ * V = 1
  hU' : U'ᵀ * U' = 1
  hV' : V'ᵀ * V' = 1

section
variable {U : Matrix (Fin m) ι ℝ} {V : Matrix (Fin n) ι ℝ} {U' : Matrix (Fin m) κ ℝ}
  {V' : Matrix (Fin n) κ ℝ}

theorem wpos_nonneg (i : ι) (j : κ) : 0 ≤ wpos U V U' V' i j := sq_nonneg _

theorem wneg_nonneg (i : ι) (j : κ) : 0 ≤ wneg U V U' V' i j := sq_nonneg _

theorem wpos_add_wneg (i : ι) (j : κ) :
    wpos U V U' V' i j + wneg U V U' V' i j = ((Uᵀ * U') i j ^ 2 + (Vᵀ * V') i j ^ 2) / 2 := by
  unfold wpos wneg; ring

theorem frob_dec_weights (a : ι → ℝ) (b : κ → ℝ) :
    frob (dec U a V) (dec U' b V') =
      ∑ i, ∑ j, a i * b j * (wpos U V U' V' i j - wneg U V U' V' i j) := by
  rw [frob_dec]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold wpos wneg; ring

/-- The part of the direction `i` that the second decomposition does not see. -/
def rowDefect (U : Matrix (Fin m) ι ℝ) (V : Matrix (Fin n) ι ℝ) (U' : Matrix (Fin m) κ ℝ)
    (V' : Matrix (Fin n) κ ℝ) (i : ι) : ℝ := 1 - ∑ j, (wpos U V U' V' i j + wneg U V U' V' i j)

/-- The part of the direction `j` that the first decomposition does not see. -/
def colDefect (U : Matrix (Fin m) ι ℝ) (V : Matrix (Fin n) ι ℝ) (U' : Matrix (Fin m) κ ℝ)
    (V' : Matrix (Fin n) κ ℝ) (j : κ) : ℝ := 1 - ∑ i, (wpos U V U' V' i j + wneg U V U' V' i j)

theorem Coupled.rowDefect_nonneg (h : Coupled U V U' V') (i : ι) : 0 ≤ rowDefect U V U' V' i := by
  unfold rowDefect
  simp only [wpos_add_wneg]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith [overlap_row h.hU h.hU' i, overlap_row h.hV h.hV' i]

theorem Coupled.colDefect_nonneg (h : Coupled U V U' V') (j : κ) : 0 ≤ colDefect U V U' V' j := by
  unfold colDefect
  simp only [wpos_add_wneg]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith [overlap_col h.hU h.hU' j, overlap_col h.hV h.hV' j]

/-- A sum over the directions of the first decomposition, spread over the pairs. -/
theorem sum_row (f : ι → ℝ) : ∑ i, f i =
    ∑ i, ∑ j, f i * (wpos U V U' V' i j + wneg U V U' V' i j) + ∑ i, f i * rowDefect U V U' V' i := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, rowDefect]; ring

/-- A sum over the directions of the second decomposition, spread over the pairs. -/
theorem sum_col (f : κ → ℝ) : ∑ j, f j =
    ∑ i, ∑ j, f j * (wpos U V U' V' i j + wneg U V U' V' i j) + ∑ j, f j * colDefect U V U' V' j := by
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, colDefect]; ring

/-- The basic identity for differences of functions of singular values: it turns matrix estimates into
estimates for pairs of numbers. -/
theorem Coupled.frob_sub (h : Coupled U V U' V') (a c : ι → ℝ) (b d : κ → ℝ) :
    frob (dec U a V - dec U' b V') (dec U c V - dec U' d V') =
      ∑ i, ∑ j, ((a i - b j) * (c i - d j) * wpos U V U' V' i j +
        (a i + b j) * (c i + d j) * wneg U V U' V' i j) +
      ∑ i, a i * c i * rowDefect U V U' V' i + ∑ j, b j * d j * colDefect U V U' V' j := by
  rw [frob_sub_left, frob_sub_right, frob_sub_right, frob_dec_same h.hU h.hV, frob_dec_same h.hU' h.hV',
    frob_comm (dec U' b V') (dec U c V), frob_dec_weights, frob_dec_weights,
    sum_row (U := U) (V := V) (U' := U') (V' := V') (fun i => a i * c i),
    sum_col (U := U) (V := V) (U' := U') (V' := V') (fun j => b j * d j)]
  have : ∀ x y z u v x' : ℝ, x + y - z - (u - (v + x')) = (x - z - u + v) + y + x' := by
    intros; ring
  rw [this]
  congr 2
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem Coupled.weight_le_one (h : Coupled U V U' V') (i : ι) (j : κ) :
    wpos U V U' V' i j + wneg U V U' V' i j ≤ 1 := by
  have h1 := h.rowDefect_nonneg i
  have h2 : wpos U V U' V' i j + wneg U V U' V' i j ≤ ∑ j, (wpos U V U' V' i j + wneg U V U' V' i j) :=
    Finset.single_le_sum (f := fun j => wpos U V U' V' i j + wneg U V U' V' i j)
      (fun j _ => add_nonneg (wpos_nonneg i j) (wneg_nonneg i j)) (Finset.mem_univ j)
  unfold rowDefect at h1
  linarith

/-- Comparison of two quadratic expressions of the form of `Coupled.frob_sub`, term by term. -/
theorem Coupled.frob_sub_le (h : Coupled U V U' V') {a c a' c' : ι → ℝ} {b d b' d' : κ → ℝ}
    (h1 : ∀ i j, (a i - b j) * (c i - d j) ≤ (a' i - b' j) * (c' i - d' j))
    (h2 : ∀ i j, (a i + b j) * (c i + d j) ≤ (a' i + b' j) * (c' i + d' j))
    (h3 : ∀ i, a i * c i ≤ a' i * c' i) (h4 : ∀ j, b j * d j ≤ b' j * d' j) :
    frob (dec U a V - dec U' b V') (dec U c V - dec U' d V') ≤
      frob (dec U a' V - dec U' b' V') (dec U c' V - dec U' d' V') := by
  rw [h.frob_sub, h.frob_sub]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      add_le_add (mul_le_mul_of_nonneg_right (h1 i j) (wpos_nonneg i j))
        (mul_le_mul_of_nonneg_right (h2 i j) (wneg_nonneg i j))
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h3 i) (h.rowDefect_nonneg i)
  · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h4 j) (h.colDefect_nonneg j)

end

theorem dec_smul (c : ℝ) (U : Matrix (Fin m) ι ℝ) (a : ι → ℝ) (V : Matrix (Fin n) ι ℝ) :
    dec U (fun i => c * a i) V = c • dec U a V := by
  unfold dec
  have : Matrix.diagonal (fun i => c * a i) = c • Matrix.diagonal a := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [this, Matrix.mul_smul, Matrix.smul_mul]

theorem dec_add (U : Matrix (Fin m) ι ℝ) (a b : ι → ℝ) (V : Matrix (Fin n) ι ℝ) :
    dec U (fun i => a i + b i) V = dec U a V + dec U b V := by
  unfold dec
  rw [← Matrix.diagonal_add, Matrix.mul_add, Matrix.add_mul]

end SteepestDescentDeepLinearNetworksAttainsSpeed
