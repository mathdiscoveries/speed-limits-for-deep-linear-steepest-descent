/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Horn

/-!
# The case of equality in Horn's inequality for one matrix

Let `X` have `r` orthonormal columns, and suppose that for every `k ≤ r` the matrix `A` stretches the volume
spanned by the first `k` columns by at least the product of the `k` largest singular values of `A`, which are
positive. Then the columns of `X` are right singular vectors of `A` for its `r` largest singular values, in
descending order. This takes the place of the exterior powers in the proof of Lemma 3.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {m n k r : ℕ}

theorem gram_apply (A : Matrix (Fin m) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin k) ℝ) (a b : Fin k) :
    ((A * Z)ᵀ * (A * Z)) a b = Z.col a ⬝ᵥ ((Aᵀ * A) *ᵥ Z.col b) := by
  have e : (A * Z)ᵀ * (A * Z) = Zᵀ * ((Aᵀ * A) * Z) := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [e, Matrix.mul_apply]
  rfl

theorem symm_dot (A : Matrix (Fin m) (Fin n) ℝ) (x y : Fin n → ℝ) :
    x ⬝ᵥ ((Aᵀ * A) *ᵥ y) = ((Aᵀ * A) *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The columns `x_0, …, x_{k-1}, y`. -/
def addCol (x : Fin k → Fin n → ℝ) (y : Fin n → ℝ) : Matrix (Fin n) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j => (Fin.snoc (α := fun _ => Fin n → ℝ) x y : Fin (k + 1) → Fin n → ℝ) j i

theorem addCol_castSucc (x : Fin k → Fin n → ℝ) (y : Fin n → ℝ) (a : Fin k) :
    (addCol x y).col a.castSucc = x a := by
  funext i
  change (Fin.snoc (α := fun _ => Fin n → ℝ) x y : Fin (k + 1) → Fin n → ℝ) a.castSucc i = _
  rw [Fin.snoc_castSucc]

theorem addCol_last (x : Fin k → Fin n → ℝ) (y : Fin n → ℝ) : (addCol x y).col (Fin.last k) = y := by
  funext i
  change (Fin.snoc (α := fun _ => Fin n → ℝ) x y : Fin (k + 1) → Fin n → ℝ) (Fin.last k) i = _
  rw [Fin.snoc_last]

theorem addCol_apply_last (x : Fin k → Fin n → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    addCol x y i (Fin.last k) = y i := congrFun (addCol_last x y) i

theorem addCol_apply_castSucc (x : Fin k → Fin n → ℝ) (y : Fin n → ℝ) (i : Fin n) (a : Fin k) :
    addCol x y i a.castSucc = x a i := congrFun (addCol_castSucc x y a) i

/-- The squared volume after applying `A` to `k` orthonormal eigenvectors of `Aᵀ A` and one more vector orthogonal to
them. -/
theorem det_addCol (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin k → Fin n → ℝ} {y : Fin n → ℝ} {σ : Fin k → ℝ}
    (hx : ∀ a b, x a ⬝ᵥ x b = if a = b then 1 else 0) (hxy : ∀ a, x a ⬝ᵥ y = 0)
    (hσ : ∀ a, (Aᵀ * A) *ᵥ x a = σ a • x a) :
    ((A * addCol x y)ᵀ * (A * addCol x y)).det = (∏ a, σ a) * (y ⬝ᵥ ((Aᵀ * A) *ᵥ y)) := by
  have e : (A * addCol x y)ᵀ * (A * addCol x y) =
      Matrix.diagonal (Fin.snoc (α := fun _ => ℝ) σ (y ⬝ᵥ ((Aᵀ * A) *ᵥ y)) : Fin (k + 1) → ℝ) := by
    ext a b
    rw [gram_apply]
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rw [addCol_last, Matrix.diagonal_apply_eq, Fin.snoc_last]
      | cast b =>
        rw [addCol_last, addCol_castSucc, hσ, dotProduct_smul, dotProduct_comm, hxy,
          Matrix.diagonal_apply_ne _ (Fin.castSucc_lt_last b).ne', smul_zero]
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        rw [addCol_last, addCol_castSucc, symm_dot, hσ, smul_dotProduct, hxy,
          Matrix.diagonal_apply_ne _ (Fin.castSucc_lt_last a).ne, smul_zero]
      | cast b =>
        rw [addCol_castSucc, addCol_castSucc, hσ, dotProduct_smul, hx]
        by_cases hab : a = b
        · subst hab
          rw [Matrix.diagonal_apply_eq, Fin.snoc_castSucc]; simp
        · rw [Matrix.diagonal_apply_ne _ fun h0 => hab (Fin.castSucc_injective _ h0)]; simp [hab]
  rw [e, Matrix.det_diagonal, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem det_addCol_one {x : Fin k → Fin n → ℝ} {y : Fin n → ℝ}
    (hx : ∀ a b, x a ⬝ᵥ x b = if a = b then 1 else 0) (hxy : ∀ a, x a ⬝ᵥ y = 0) :
    ((addCol x y)ᵀ * addCol x y).det = y ⬝ᵥ y := by
  have h1 := det_addCol (1 : Matrix (Fin n) (Fin n) ℝ) (σ := fun _ => 1) hx hxy (by simp)
  simpa using h1

/-- One step of the induction in `eigen_of_det`. -/
theorem eigen_step (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin k → Fin n → ℝ} {y : Fin n → ℝ}
    (hx : ∀ a b, x a ⬝ᵥ x b = if a = b then 1 else 0) (hxy : ∀ a, x a ⬝ᵥ y = 0) (hy : y ⬝ᵥ y = 1)
    (hσ : ∀ a : Fin k, (Aᵀ * A) *ᵥ x a = sval A a ^ 2 • x a) (hpos : ∀ a : Fin k, 0 < sval A a)
    (hdet : ∏ i : Fin (k + 1), sval A i ^ 2 ≤ ((A * addCol x y)ᵀ * (A * addCol x y)).det) :
    (Aᵀ * A) *ᵥ y = sval A k ^ 2 • y := by
  have hP : 0 < ∏ a : Fin k, sval A a ^ 2 := Finset.prod_pos fun a _ => pow_pos (hpos a) 2
  have hsplit : ∏ i : Fin (k + 1), sval A i ^ 2 = (∏ a : Fin k, sval A a ^ 2) * sval A k ^ 2 := by
    rw [Fin.prod_univ_castSucc]; rfl
  have hbound : ∀ z : Fin n → ℝ, (∀ a, x a ⬝ᵥ z = 0) → z ⬝ᵥ ((Aᵀ * A) *ᵥ z) ≤ sval A k ^ 2 * (z ⬝ᵥ z) := by
    intro z hz
    have h1 := det_gram_mul_le A (addCol x z)
    rw [det_addCol A hx hz hσ, det_addCol_one hx hz, hsplit, mul_assoc] at h1
    exact le_of_mul_le_mul_left h1 hP
  have hge : sval A k ^ 2 ≤ y ⬝ᵥ ((Aᵀ * A) *ᵥ y) := by
    rw [det_addCol A hx hxy hσ, hsplit] at hdet
    exact le_of_mul_le_mul_left hdet hP
  set c := sval A k ^ 2 with hc
  set v := (Aᵀ * A) *ᵥ y - c • y with hv
  have hxv : ∀ a, x a ⬝ᵥ v = 0 := fun a => by
    rw [hv, dotProduct_sub, symm_dot, hσ, smul_dotProduct, dotProduct_smul, hxy]; simp
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hBv : v ⬝ᵥ ((Aᵀ * A) *ᵥ y) = v ⬝ᵥ v + c * (v ⬝ᵥ y) := by
    have : (Aᵀ * A) *ᵥ y = v + c • y := by rw [hv]; simp
    conv_lhs => rw [this]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hBnn : 0 ≤ v ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by
    rw [← sq_norm_mulVec]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key : ∀ t : ℝ, 0 ≤ t → 2 * t * (v ⬝ᵥ v) ≤ t ^ 2 * (c * (v ⬝ᵥ v)) := by
    intro t ht
    have h1 := hbound (y + t • v) fun a => by rw [dotProduct_add, dotProduct_smul, hxy, hxv]; simp
    have e1 : y ⬝ᵥ ((Aᵀ * A) *ᵥ v) = v ⬝ᵥ ((Aᵀ * A) *ᵥ y) := by rw [symm_dot, dotProduct_comm]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, e1, hBv, dotProduct_comm y v, hy] at h1
    have h2 : 0 ≤ t ^ 2 * (v ⬝ᵥ ((Aᵀ * A) *ᵥ v)) := by positivity
    nlinarith
  have hv0 : v ⬝ᵥ v = 0 := by
    by_contra hne
    have hvp : 0 < v ⬝ᵥ v := lt_of_le_of_ne hvv (Ne.symm hne)
    have hc0 : 0 ≤ c := sq_nonneg _
    have h1 := key (1 / (c + 1)) (by positivity)
    have h2 : 1 / (c + 1) * (c + 1) = 1 := by field_simp
    set t := 1 / (c + 1)
    have ht : 0 < t := by positivity
    have h3 : 2 * t ≤ t ^ 2 * c := by
      have := le_of_mul_le_mul_right (h1.trans_eq (mul_assoc _ _ _).symm) hvp
      exact this
    nlinarith
  have h4 : v = 0 := dotProduct_self_eq_zero.1 hv0
  rw [hv, sub_eq_zero] at h4
  exact h4

/-- The first `k` columns. -/
def cols (hk : k ≤ r) (X : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin k) ℝ := X.submatrix id (Fin.castLE hk)

theorem mul_cols (hk : k ≤ r) (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) :
    A * cols hk X = cols hk (A * X) := by
  ext i j; simp [cols, Matrix.mul_apply]

/-- This replaces the argument with exterior powers in the proof of Lemma 3. -/
theorem eigen_of_det (A : Matrix (Fin m) (Fin n) ℝ) {X : Matrix (Fin n) (Fin r) ℝ} (hX : Xᵀ * X = 1)
    (hpos : ∀ i : Fin r, 0 < sval A i)
    (hdet : ∀ k (hk : k ≤ r), ∏ i : Fin k, sval A i ^ 2 ≤ ((A * cols hk X)ᵀ * (A * cols hk X)).det) :
    (Aᵀ * A) * X = X * Matrix.diagonal fun i : Fin r => sval A i ^ 2 := by
  have hXX : ∀ a b : Fin r, X.col a ⬝ᵥ X.col b = if a = b then 1 else 0 := fun a b => by
    have := congrFun (congrFun hX a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  have key : ∀ k (hk : k ≤ r), ∀ a : Fin k, (Aᵀ * A) *ᵥ X.col (Fin.castLE hk a) =
      sval A a ^ 2 • X.col (Fin.castLE hk a) := by
    intro k
    induction k with
    | zero => exact fun _ a => a.elim0
    | succ k ih =>
      intro hk a
      have ih' := ih (by omega)
      have h1 : ∀ a b : Fin k, X.col (Fin.castLE (by omega : k ≤ r) a) ⬝ᵥ X.col (Fin.castLE (by omega : k ≤ r) b) =
          if a = b then 1 else 0 := fun a b => by
        rw [hXX]; simp
      have hcol : cols hk X = addCol (fun a : Fin k => X.col (Fin.castLE (by omega : k ≤ r) a))
          (X.col (Fin.castLE hk (Fin.last k))) := by
        ext i j
        induction j using Fin.lastCases with
        | last =>
          rw [addCol_apply_last]; rfl
        | cast j =>
          rw [addCol_apply_castSucc]; rfl
      have h2 := hdet (k + 1) hk
      rw [hcol] at h2
      have h3 := eigen_step A h1 (fun a => by
          rw [hXX, ite_eq_right]
          intro h0
          have := congrArg Fin.val h0
          simp at this; omega) (by rw [hXX, ite_eq_left rfl]) ih' (fun a => hpos (Fin.castLE (by omega) a)) h2
      induction a using Fin.lastCases with
      | last => exact h3
      | cast a => exact ih' a
  ext i j
  have h1 := congrFun (key r le_rfl j) i
  rw [Matrix.mul_diagonal, mul_comm (X i j)]
  exact h1

end SteepestDescentDeepLinearNetworksAttainsSpeed
