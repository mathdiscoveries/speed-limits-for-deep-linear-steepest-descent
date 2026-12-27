/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Schatten
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Horn's inequality

The product of the `k` largest singular values of a product of two matrices is at most the product
of the corresponding products for the factors. The proof compares Gram determinants, and uses that
multiplication on the right by a matrix with orthonormal columns does not raise singular values.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {m n k : ℕ}

theorem sq_norm_mulVec (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∑ a, (A *ᵥ x) a ^ 2 = x ⬝ᵥ ((Aᵀ * A) *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, sq]

/-- Used for the Gram determinants in `det_gram_mul_le`. The proof picks a vector in the span of the
first `i + 1` singular directions of `A X` whose image is orthogonal to the first `i` singular directions
of `A`. -/
theorem sval_mul_orth_le (A : Matrix (Fin m) (Fin n) ℝ) {X : Matrix (Fin n) (Fin k) ℝ} (hX : Xᵀ * X = 1)
    (i : ℕ) : sval (A * X) i ≤ sval A i := by
  by_contra hlt
  push Not at hlt
  have hik : i < k := by
    by_contra h
    rw [sval_of_le (A * X) (not_lt.1 h)] at hlt
    exact absurd hlt (not_lt.2 (sval_nonneg A i))
  obtain ⟨W, hW, -, hWd⟩ := exists_gram_diag (A * X)
  obtain ⟨V, hV, hV', hVd⟩ := exists_gram_diag A
  set ι : Fin (i + 1) → Fin k := Fin.castLE hik with hι
  set W' : Matrix (Fin k) (Fin (i + 1)) ℝ := W.submatrix id ι with hW'
  have hW'o : W'ᵀ * W' = 1 := by
    ext a b
    have h6 := congrFun (congrFun hW (ι a)) (ι b)
    rw [Matrix.mul_apply] at h6 ⊢
    simp only [hW', Matrix.transpose_apply, Matrix.submatrix_apply, id] at h6 ⊢
    rw [h6]
    simp [Matrix.one_apply, Fin.ext_iff, hι]
  -- the linear map that reads the first `i` coordinates
  set Φ : (Fin (i + 1) → ℝ) →ₗ[ℝ] (Fin i → ℝ) :=
    { toFun := fun c j => if h : (j : ℕ) < n then (Vᵀ *ᵥ (X *ᵥ (W' *ᵥ c))) ⟨j, h⟩ else 0
      map_add' := by
        intro c d
        ext j
        by_cases h : (j : ℕ) < n <;> simp [h, Matrix.mulVec_add]
      map_smul' := by
        intro r c
        ext j
        by_cases h : (j : ℕ) < n <;> simp [h, Matrix.mulVec_smul] } with hΦ
  have hker : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  set y := W' *ᵥ c with hy
  set x := X *ᵥ y with hx
  have hcc : 0 < c ⬝ᵥ c := by
    have h0 : 0 ≤ c ⬝ᵥ c := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact lt_of_le_of_ne h0 fun h => hc0 (dotProduct_self_eq_zero.1 h.symm)
  have hyy : y ⬝ᵥ y = c ⬝ᵥ c := by
    rw [hy, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hW'o,
      Matrix.one_mulVec]
  have hxx : x ⬝ᵥ x = c ⬝ᵥ c := by
    rw [hx, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hX,
      Matrix.one_mulVec, hyy]
  -- lower bound
  have hWy : ∀ j : Fin k, i < j → (Wᵀ *ᵥ y) j = 0 := by
    intro j hj
    rw [hy, Matrix.mulVec_mulVec]
    have : ∀ b, (Wᵀ * W') j b = 0 := by
      intro b
      have h6 := congrFun (congrFun hW j) (ι b)
      have h7 : j ≠ ι b := by
        intro h
        have := b.2
        have h8 := congrArg Fin.val h
        simp only [hι, Fin.val_castLE] at h8
        omega
      rw [Matrix.one_apply_ne h7] at h6
      rw [← h6]
      rfl
    simp [Matrix.mulVec, dotProduct, this]
  have hWn : ∑ j, (Wᵀ *ᵥ y) j ^ 2 = c ⬝ᵥ c := by
    have h1 : (Wᵀ *ᵥ y) ⬝ᵥ (Wᵀ *ᵥ y) = y ⬝ᵥ y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, mul_eq_one_comm.1 hW, Matrix.one_mulVec]
    rw [← hyy, ← h1]
    simp [dotProduct, sq]
  have low : sval (A * X) i ^ 2 * (c ⬝ᵥ c) ≤ ∑ a, (A *ᵥ x) a ^ 2 := by
    have h1 : A *ᵥ x = (A * X) *ᵥ y := by rw [hx, Matrix.mulVec_mulVec]
    rw [h1, sq_norm_mulVec, hWd, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← hWn, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.mulVec_diagonal]
    by_cases hj : i < j
    · rw [hWy j hj]; simp
    · have h2 : sval (A * X) i ^ 2 ≤ sval (A * X) j ^ 2 :=
        pow_le_pow_left₀ (sval_nonneg _ _) (sval_antitone _ (not_lt.1 hj)) 2
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ((Wᵀ *ᵥ y) j))]
  have hVx : ∀ j : Fin n, (j : ℕ) < i → (Vᵀ *ᵥ x) j = 0 := by
    intro j hj
    have h1 := congrFun (LinearMap.mem_ker.1 hc) ⟨j, hj⟩
    simp only [hΦ, LinearMap.coe_mk, AddHom.coe_mk, j.2, dite_true] at h1
    exact h1
  have hVn : ∑ j, (Vᵀ *ᵥ x) j ^ 2 = c ⬝ᵥ c := by
    have h1 : (Vᵀ *ᵥ x) ⬝ᵥ (Vᵀ *ᵥ x) = x ⬝ᵥ x := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hV', Matrix.one_mulVec]
    rw [← hxx, ← h1]
    simp [dotProduct, sq]
  have up : ∑ a, (A *ᵥ x) a ^ 2 ≤ sval A i ^ 2 * (c ⬝ᵥ c) := by
    rw [sq_norm_mulVec, hVd, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← hVn, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.mulVec_diagonal]
    by_cases hj : (j : ℕ) < i
    · rw [hVx j hj]; simp
    · have h2 : sval A j ^ 2 ≤ sval A i ^ 2 :=
        pow_le_pow_left₀ (sval_nonneg _ _) (sval_antitone _ (not_lt.1 hj)) 2
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ((Vᵀ *ᵥ x) j))]
  have h1 := le_of_mul_le_mul_right (low.trans up) hcc
  have h2 : sval A i ^ 2 < sval (A * X) i ^ 2 := pow_lt_pow_left₀ hlt (sval_nonneg _ _) two_ne_zero
  linarith

/-- The Gram determinant is the product of the squares of all singular values. -/
theorem det_gram (C : Matrix (Fin m) (Fin k) ℝ) : (Cᵀ * C).det = ∏ i : Fin k, sval C i ^ 2 := by
  obtain ⟨V, hV, -, hVd⟩ := exists_gram_diag C
  rw [hVd, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, ← Matrix.det_mul,
    mul_eq_one_comm.1 hV, Matrix.det_one, one_mul]

/-- The determinant form of Horn's inequality. -/
theorem det_gram_mul_le (A : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin k) ℝ) :
    ((A * Y)ᵀ * (A * Y)).det ≤ (∏ i : Fin k, sval A i ^ 2) * (Yᵀ * Y).det := by
  obtain ⟨W, hW, hW', hWd⟩ := exists_gram_diag Y
  have hdet : 0 ≤ (Yᵀ * Y).det := by rw [det_gram]; exact Finset.prod_nonneg fun _ _ => sq_nonneg _
  by_cases h0 : ∃ i : Fin k, sval Y i = 0
  · obtain ⟨i, hi⟩ := h0
    have h1 : ((A * Y)ᵀ * (A * Y)).det = 0 := by
      apply Matrix.exists_mulVec_eq_zero_iff.1
      refine ⟨W *ᵥ Pi.single i 1, ?_, ?_⟩
      · intro h
        have h2 := congrArg (fun v => Wᵀ *ᵥ v) h
        simp only [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
        have := congrFun h2 i
        simp at this
      · have h2 : ∑ a, (Y *ᵥ (W *ᵥ Pi.single i 1)) a ^ 2 = 0 := by
          rw [sq_norm_mulVec, hWd]
          simp only [Matrix.mulVec_mulVec]
          rw [Matrix.mul_assoc, hW, Matrix.mul_one, ← Matrix.mulVec_mulVec]
          have : (Matrix.diagonal fun i : Fin k => sval Y i ^ 2) *ᵥ (Pi.single i 1 : Fin k → ℝ) = 0 := by
            ext j
            rw [Matrix.mulVec_diagonal]
            by_cases hj : j = i
            · subst hj; simp [hi]
            · simp [hj]
          rw [this, Matrix.mulVec_zero, dotProduct_zero]
        have h3 : Y *ᵥ (W *ᵥ Pi.single i 1) = 0 := by
          ext a
          exact pow_eq_zero_iff two_ne_zero |>.1
            ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 h2 a (Finset.mem_univ a))
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_zero, Matrix.mulVec_zero]
    rw [h1]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) hdet
  · push Not at h0
    set D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i => sval Y i with hD
    set D' : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i => (sval Y i)⁻¹ with hD'
    have hDD : D' * D = 1 := by
      rw [hD, hD', Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; exact inv_mul_cancel₀ (h0 i)
    have hDt : Dᵀ = D := Matrix.diagonal_transpose _
    have hDt' : D'ᵀ = D' := Matrix.diagonal_transpose _
    have hDsq : (Matrix.diagonal fun i : Fin k => sval Y i ^ 2) = D * D := by
      rw [hD, Matrix.diagonal_mul_diagonal]; congr 1; ext i; rw [sq]
    set X := Y * W * D' with hX
    have hXo : Xᵀ * X = 1 := by
      have : Xᵀ * X = D' * (Wᵀ * (Yᵀ * Y) * W) * D' := by
        rw [hX]; simp only [Matrix.transpose_mul, hDt', Matrix.mul_assoc]
      rw [this, hWd]
      have h2 : Wᵀ * (W * (Matrix.diagonal fun i : Fin k => sval Y i ^ 2) * Wᵀ) * W = D * D := by
        rw [← hDsq]
        simp only [Matrix.mul_assoc]
        rw [hW, Matrix.mul_one, ← Matrix.mul_assoc, hW, Matrix.one_mul]
      rw [h2, ← Matrix.mul_assoc, hDD, Matrix.one_mul, mul_eq_one_comm.1 hDD]
    have hY : Y = X * (D * Wᵀ) := by
      rw [hX]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc D', hDD, Matrix.one_mul, hW', Matrix.mul_one]
    have e1 : ((A * Y)ᵀ * (A * Y)).det = ((A * X)ᵀ * (A * X)).det * (D * Wᵀ).det ^ 2 := by
      have : (A * Y)ᵀ * (A * Y) = (D * Wᵀ)ᵀ * ((A * X)ᵀ * (A * X)) * (D * Wᵀ) := by
        conv_lhs => rw [hY]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    have e2 : (Yᵀ * Y).det = (D * Wᵀ).det ^ 2 := by
      have : Yᵀ * Y = (D * Wᵀ)ᵀ * (Xᵀ * X) * (D * Wᵀ) := by
        conv_lhs => rw [hY]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [this, hXo, Matrix.mul_one, Matrix.det_mul, Matrix.det_transpose]; ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [det_gram]
    exact Finset.prod_le_prod₀ (fun i _ => sq_nonneg (sval (A * X) i)) fun i _ =>
      pow_le_pow_left₀ (sval_nonneg _ _) (sval_mul_orth_le A hXo i) 2

/-- **Horn's inequality**, which the proof of Lemma 3 of the written proof uses as a known result. -/
theorem horn (A : Matrix (Fin m) (Fin n) ℝ) {l : ℕ} (B : Matrix (Fin n) (Fin l) ℝ) (k : ℕ) :
    ∏ i ∈ Finset.range k, sval (A * B) i ≤ ∏ i ∈ Finset.range k, (sval A i * sval B i) := by
  have r0 : 0 ≤ ∏ i ∈ Finset.range k, (sval A i * sval B i) :=
    Finset.prod_nonneg fun i _ => mul_nonneg (sval_nonneg A i) (sval_nonneg B i)
  by_cases hk : k ≤ l
  · obtain ⟨W, hW, -, hWd⟩ := exists_gram_diag (A * B)
    set Z : Matrix (Fin l) (Fin k) ℝ := W.submatrix id (Fin.castLE hk) with hZ
    have hZo : Zᵀ * Z = 1 := by
      ext a b
      have h6 := congrFun (congrFun hW (Fin.castLE hk a)) (Fin.castLE hk b)
      rw [Matrix.mul_apply] at h6 ⊢
      simp only [hZ, Matrix.transpose_apply, Matrix.submatrix_apply, id] at h6 ⊢
      rw [h6]
      simp [Matrix.one_apply, Fin.ext_iff]
    have hG : (A * B * Z)ᵀ * (A * B * Z) = Matrix.diagonal fun i : Fin k => sval (A * B) i ^ 2 := by
      have h1 : (A * B * W)ᵀ * (A * B * W) = Matrix.diagonal fun i : Fin l => sval (A * B) i ^ 2 := by
        have : (A * B * W)ᵀ * (A * B * W) = Wᵀ * ((A * B)ᵀ * (A * B)) * W := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        rw [this, hWd]
        simp only [Matrix.mul_assoc]
        rw [hW, Matrix.mul_one, ← Matrix.mul_assoc, hW, Matrix.one_mul]
      ext a b
      have h2 := congrFun (congrFun h1 (Fin.castLE hk a)) (Fin.castLE hk b)
      have h3 : ((A * B * Z)ᵀ * (A * B * Z)) a b =
          ((A * B * W)ᵀ * (A * B * W)) (Fin.castLE hk a) (Fin.castLE hk b) := rfl
      rw [h3, h2]
      simp [Matrix.diagonal_apply, Fin.ext_iff]
    have h1 : (∏ i : Fin k, sval (A * B) i ^ 2) ≤
        (∏ i : Fin k, sval A i ^ 2) * ∏ i : Fin k, sval B i ^ 2 := by
      have e1 := det_gram_mul_le A (B * Z)
      rw [← Matrix.mul_assoc A B Z, hG, Matrix.det_diagonal] at e1
      have e2 := det_gram_mul_le B Z
      rw [hZo, Matrix.det_one, mul_one] at e2
      exact e1.trans (mul_le_mul_of_nonneg_left e2 (Finset.prod_nonneg fun _ _ => sq_nonneg _))
    rw [Fin.prod_univ_eq_prod_range (fun i => sval (A * B) i ^ 2), Fin.prod_univ_eq_prod_range
      (fun i => sval A i ^ 2), Fin.prod_univ_eq_prod_range (fun i => sval B i ^ 2), ← Finset.prod_mul_distrib]
      at h1
    simp only [← mul_pow, Finset.prod_pow] at h1
    exact le_of_sq_le_sq h1 r0
  · refine le_trans (le_of_eq ?_) r0
    exact Finset.prod_eq_zero (Finset.mem_range.2 (not_le.1 hk)) (sval_of_le _ le_rfl)

end SteepestDescentDeepLinearNetworksAttainsSpeed
