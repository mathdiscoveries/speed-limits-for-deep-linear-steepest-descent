/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Coupling
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Singular value decompositions

Every real matrix has a compact singular value decomposition with the positive values of `sval`. A
sum of a function `f` with `f 0 = 0` over the singular values, so every Schatten norm with a
positive finite exponent, can be read off from any decomposition `U diag(a) Vᵀ` with orthonormal columns and `a ≥
0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {m n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A sum over the first `k` indices, if the other terms vanish. -/
theorem sum_castLE {k n : ℕ} (hk : k ≤ n) (g : Fin n → ℝ) (hg : ∀ i : Fin n, k ≤ i → g i = 0) :
    ∑ i : Fin k, g (Fin.castLE hk i) = ∑ i, g i := by
  have h := Finset.sum_map Finset.univ (Fin.castLEEmb hk) g
  simp only [Fin.castLEEmb_apply] at h
  rw [← h]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hg i ?_
  by_contra hlt
  exact hi (Finset.mem_map.2 ⟨⟨i, not_le.1 hlt⟩, Finset.mem_univ _, by ext; simp⟩)

theorem sval_antitone (A : Matrix (Fin m) (Fin n) ℝ) : Antitone (sval A) :=
  LinearMap.singularValues_antitone _

theorem sval_of_le (A : Matrix (Fin m) (Fin n) ℝ) {i : ℕ} (hi : n ≤ i) : sval A i = 0 :=
  LinearMap.singularValues_of_finrank_le _ (by simpa using hi)

/-- The spectral theorem for `Aᵀ A`, with the eigenvalues written as squares of singular values. -/
theorem exists_gram_diag (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ V : Matrix (Fin n) (Fin n) ℝ, Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      Aᵀ * A = V * Matrix.diagonal (fun i : Fin n => sval A i ^ 2) * Vᵀ := by
  set T := Matrix.toEuclideanLin A
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  set V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i => b i j with hV
  have h1 : Vᵀ * V = 1 := by
    ext i j
    have := orthonormal_iff_ite.1 b.orthonormal i j
    rw [PiLp.inner_apply] at this
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hV, Matrix.of_apply, Matrix.one_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  have h2 : V * Vᵀ = 1 := mul_eq_one_comm.1 h1
  have h4 : T.adjoint = Matrix.toEuclideanLin Aᵀ := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]
  have h5 : Aᵀ * A * V = V * Matrix.diagonal (fun i : Fin n => sval A i ^ 2) := by
    ext j i
    have h6 : Matrix.toEuclideanLin Aᵀ (T (b i)) = (sval A i ^ 2) • b i := by
      rw [← h4]
      have := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i
      rw [← T.sq_singularValues_fin hn i] at this
      exact this
    have h7 := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x j) h6
    rw [Matrix.mul_diagonal, Matrix.mul_assoc]
    have h8 : (Matrix.toEuclideanLin Aᵀ (T (b i))) j = (Aᵀ * (A * V)) j i := by
      simp only [T, Matrix.toEuclideanLin]
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, hV]
    rw [← h8, h7]
    simp [hV, mul_comm]
  refine ⟨V, h1, h2, ?_⟩
  rw [← h5, Matrix.mul_assoc, h2, Matrix.mul_one]

/-- The decomposition from which `sfun` and the steepest direction are built. -/
theorem exists_svd (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (k : ℕ) (_ : k ≤ n) (U : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin n) (Fin k) ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, i < k → 0 < sval A i) ∧ (∀ i, k ≤ i → sval A i = 0) ∧
      A = dec U (fun i : Fin k => sval A i) V := by
  obtain ⟨W, h1, h2, h3⟩ := exists_gram_diag A
  set k := Module.finrank ℝ (Matrix.toEuclideanLin A).range
  have hpos : ∀ i, i < k → 0 < sval A i := fun i hi =>
    (LinearMap.singularValues_pos_iff_lt_finrank_range _).2 hi
  have hzero : ∀ i, k ≤ i → sval A i = 0 := fun i hi =>
    (LinearMap.singularValues_eq_zero_iff_le_finrank_range _).2 hi
  have hkn : k ≤ n := by
    by_contra hlt
    exact absurd (sval_of_le A (le_refl n)) (hpos n (not_le.1 hlt)).ne'
  have h4 : (A * W)ᵀ * (A * W) = Matrix.diagonal (fun i : Fin n => sval A i ^ 2) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, h3, Matrix.mul_assoc,
      Matrix.mul_assoc, h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h5 : ∀ (a : Fin m) (i : Fin n), k ≤ i → (A * W) a i = 0 := by
    intro a i hi
    have h6 : ∑ c, (A * W) c i * (A * W) c i = 0 := by
      have := congrFun (congrFun h4 i) i
      rw [Matrix.mul_apply] at this
      simpa [hzero i hi] using this
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun c _ => mul_self_nonneg _)).1 h6 a
      (Finset.mem_univ a))
  set V : Matrix (Fin n) (Fin k) ℝ := W.submatrix id (Fin.castLE hkn) with hV
  set U : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun a i => (A * W) a (Fin.castLE hkn i) * (sval A i)⁻¹
    with hU
  refine ⟨k, hkn, U, V, ?_, ?_, hpos, hzero, ?_⟩
  · ext i j
    have h6 := congrFun (congrFun h4 (Fin.castLE hkn i)) (Fin.castLE hkn j)
    rw [Matrix.mul_apply] at h6
    simp only [Matrix.transpose_apply] at h6
    have h7 : (Uᵀ * U) i j = (sval A i)⁻¹ * (sval A j)⁻¹ *
        ∑ c, (A * W) c (Fin.castLE hkn i) * (A * W) c (Fin.castLE hkn j) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by simp only [hU, Matrix.transpose_apply, Matrix.of_apply]; ring
    rw [h7, h6]
    by_cases hij : i = j
    · subst hij
      have := (hpos i i.2).ne'
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Fin.val_castLE]
      field_simp
    · rw [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ (fun h => hij (by simpa [Fin.ext_iff] using h)),
        mul_zero]
  · ext i j
    have h6 := congrFun (congrFun h1 (Fin.castLE hkn i)) (Fin.castLE hkn j)
    rw [Matrix.mul_apply] at h6 ⊢
    simp only [hV, Matrix.transpose_apply, Matrix.submatrix_apply, id] at h6 ⊢
    rw [h6]
    simp [Matrix.one_apply, Fin.ext_iff]
  · have h6 : A = (A * W) * Wᵀ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
    ext a b
    have h7 : A a b = ∑ i, (A * W) a i * W b i := by
      conv_lhs => rw [h6]
      rw [Matrix.mul_apply]
      rfl
    have h8 : ∑ i : Fin n, (A * W) a i * W b i =
        ∑ i : Fin k, (A * W) a (Fin.castLE hkn i) * W b (Fin.castLE hkn i) :=
      (sum_castLE hkn (fun i => (A * W) a i * W b i) fun i hi => by rw [h5 a i hi, zero_mul]).symm
    rw [h7, h8, dec, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hpos i i.2).ne'
    simp only [Matrix.mul_diagonal, hU, hV, Matrix.of_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id]
    field_simp

section
variable {U : Matrix (Fin m) ι ℝ} {V : Matrix (Fin n) ι ℝ} {U' : Matrix (Fin m) κ ℝ}
  {V' : Matrix (Fin n) κ ℝ}

/-- The reason why functions of singular values are well defined. -/
theorem Coupled.rigid (h : Coupled U V U' V') {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ j, 0 ≤ b j) (hab : dec U a V = dec U' b V') :
    (∀ i j, wpos U V U' V' i j = 0 ∨ a i = b j) ∧ (∀ i j, wneg U V U' V' i j = 0 ∨ (a i = 0 ∧ b j = 0)) ∧
      (∀ i, rowDefect U V U' V' i = 0 ∨ a i = 0) ∧ ∀ j, colDefect U V U' V' j = 0 ∨ b j = 0 := by
  have h1 := h.frob_sub a a b b
  rw [hab, sub_self, frob_zero_left] at h1
  have p1 : ∀ i j, 0 ≤ (a i - b j) * (a i - b j) * wpos U V U' V' i j +
      (a i + b j) * (a i + b j) * wneg U V U' V' i j := fun i j =>
    add_nonneg (mul_nonneg (mul_self_nonneg _) (wpos_nonneg i j))
      (mul_nonneg (mul_self_nonneg _) (wneg_nonneg i j))
  have p2 : ∀ i, 0 ≤ a i * a i * rowDefect U V U' V' i := fun i =>
    mul_nonneg (mul_self_nonneg _) (h.rowDefect_nonneg i)
  have p3 : ∀ j, 0 ≤ b j * b j * colDefect U V U' V' j := fun j =>
    mul_nonneg (mul_self_nonneg _) (h.colDefect_nonneg j)
  have q1 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => p1 i j
  have q2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => p2 i
  have q3 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => p3 j
  have r1 : ∀ i j, (a i - b j) * (a i - b j) * wpos U V U' V' i j +
      (a i + b j) * (a i + b j) * wneg U V U' V' i j = 0 := by
    intro i j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => p1 i j)).1
      (le_antisymm (by linarith) q1) i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => p1 i j)).1 this j (Finset.mem_univ j)
  refine ⟨fun i j => ?_, fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · have := mul_nonneg (mul_self_nonneg (a i + b j)) (wneg_nonneg (U := U) (V := V) (U' := U') (V' := V') i j)
    have s1 := le_antisymm (by linarith [r1 i j])
      (mul_nonneg (mul_self_nonneg (a i - b j)) (wpos_nonneg (U := U) (V := V) (U' := U') (V' := V') i j))
    rcases mul_eq_zero.1 s1 with h0 | h0
    · exact Or.inr (sub_eq_zero.1 (mul_self_eq_zero.1 h0))
    · exact Or.inl h0
  · have := mul_nonneg (mul_self_nonneg (a i - b j)) (wpos_nonneg (U := U) (V := V) (U' := U') (V' := V') i j)
    have s1 := le_antisymm (by linarith [r1 i j])
      (mul_nonneg (mul_self_nonneg (a i + b j)) (wneg_nonneg (U := U) (V := V) (U' := U') (V' := V') i j))
    rcases mul_eq_zero.1 s1 with h0 | h0
    · have h1 := mul_self_eq_zero.1 h0
      exact Or.inr ⟨by linarith [ha i, hb j], by linarith [ha i, hb j]⟩
    · exact Or.inl h0
  · rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => p2 i)).1
      (le_antisymm (by linarith) q2) i (Finset.mem_univ i)) with h0 | h0
    · exact Or.inr (mul_self_eq_zero.1 h0)
    · exact Or.inl h0
  · rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => p3 j)).1
      (le_antisymm (by linarith) q3) j (Finset.mem_univ j)) with h0 | h0
    · exact Or.inr (mul_self_eq_zero.1 h0)
    · exact Or.inl h0

/-- Symmetric functions of the singular values are well defined. -/
theorem Coupled.sum_eq (h : Coupled U V U' V') {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ j, 0 ≤ b j) (hab : dec U a V = dec U' b V') (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (a i) = ∑ j, f (b j) := by
  obtain ⟨r1, r2, r3, r4⟩ := h.rigid ha hb hab
  rw [sum_row (U := U) (V := V) (U' := U') (V' := V') (fun i => f (a i)),
    sum_col (U := U) (V := V) (U' := U') (V' := V') (fun j => f (b j))]
  have e2 : ∀ i, f (a i) * rowDefect U V U' V' i = 0 := by
    intro i
    rcases r3 i with h0 | h0 <;> simp [h0, hf]
  have e3 : ∀ j, f (b j) * colDefect U V U' V' j = 0 := by
    intro j
    rcases r4 j with h0 | h0 <;> simp [h0, hf]
  simp only [e2, e3, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have t1 : f (a i) * wpos U V U' V' i j = f (b j) * wpos U V U' V' i j := by
    rcases r1 i j with h0 | h0 <;> simp [h0]
  have t2 : f (a i) * wneg U V U' V' i j = f (b j) * wneg U V U' V' i j := by
    rcases r2 i j with h0 | ⟨h0, h0'⟩
    · simp [h0]
    · simp [h0, h0']
  rw [mul_add, mul_add, t1, t2]

/-- Functions of a matrix through its singular values are well defined. -/
theorem Coupled.dec_eq (h : Coupled U V U' V') {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ j, 0 ≤ b j) (hab : dec U a V = dec U' b V') (f : ℝ → ℝ) (hf : f 0 = 0) :
    dec U (fun i => f (a i)) V = dec U' (fun j => f (b j)) V' := by
  obtain ⟨r1, r2, r3, r4⟩ := h.rigid ha hb hab
  rw [← sub_eq_zero, ← frob_self_eq_zero, h.frob_sub]
  have e1 : ∀ i j, (f (a i) - f (b j)) * (f (a i) - f (b j)) * wpos U V U' V' i j +
      (f (a i) + f (b j)) * (f (a i) + f (b j)) * wneg U V U' V' i j = 0 := by
    intro i j
    have t1 : (f (a i) - f (b j)) * (f (a i) - f (b j)) * wpos U V U' V' i j = 0 := by
      rcases r1 i j with h0 | h0 <;> simp [h0]
    have t2 : (f (a i) + f (b j)) * (f (a i) + f (b j)) * wneg U V U' V' i j = 0 := by
      rcases r2 i j with h0 | ⟨h0, h0'⟩
      · simp [h0]
      · simp [h0, h0', hf]
    rw [t1, t2, add_zero]
  have e2 : ∀ i, f (a i) * f (a i) * rowDefect U V U' V' i = 0 := by
    intro i
    rcases r3 i with h0 | h0 <;> simp [h0, hf]
  have e3 : ∀ j, f (b j) * f (b j) * colDefect U V U' V' j = 0 := by
    intro j
    rcases r4 j with h0 | h0 <;> simp [h0, hf]
  simp only [e1, e2, e3, Finset.sum_const_zero, add_zero]

theorem dec_transpose (U : Matrix (Fin m) ι ℝ) (a : ι → ℝ) (V : Matrix (Fin n) ι ℝ) :
    (dec U a V)ᵀ = dec V a U := by
  simp only [dec, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

theorem dec_mul_transpose {U : Matrix (Fin m) ι ℝ} {V : Matrix (Fin n) ι ℝ} {a : ι → ℝ} (hV : Vᵀ * V = 1) :
    dec U a V * (dec U a V)ᵀ = dec U (fun i => a i * a i) U := by
  rw [dec_transpose]
  simp only [dec]
  rw [← Matrix.diagonal_mul_diagonal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᵀ V, hV, Matrix.one_mul]

/-- The same for the left singular vectors alone. -/
theorem Coupled.left_eq (h : Coupled U V U' V') {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ j, 0 ≤ b j) (hab : dec U a V = dec U' b V') (f : ℝ → ℝ) (hf : f 0 = 0) :
    dec U (fun i => f (a i)) U = dec U' (fun j => f (b j)) U' := by
  have h2 := (Coupled.mk h.hU h.hU h.hU' h.hU').dec_eq (a := fun i => a i * a i) (b := fun j => b j * b j)
    (fun i => mul_self_nonneg _) (fun j => mul_self_nonneg _) (by
      rw [← dec_mul_transpose h.hV, ← dec_mul_transpose h.hV', hab]) (fun x => f √x) (by simp [hf])
  simpa only [Real.sqrt_mul_self (ha _), Real.sqrt_mul_self (hb _)] using h2

/-- The companion of `Coupled.left_eq` for the right singular vectors. -/
theorem Coupled.right_eq (h : Coupled U V U' V') {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ j, 0 ≤ b j) (hab : dec U a V = dec U' b V') (f : ℝ → ℝ) (hf : f 0 = 0) :
    dec V (fun i => f (a i)) V = dec V' (fun j => f (b j)) V' :=
  (Coupled.mk h.hV h.hU h.hV' h.hU').left_eq ha hb
    (by rw [← dec_transpose U, ← dec_transpose U', hab]) f hf

end

/-- Used to compute norms from any decomposition. -/
theorem sum_sval_dec {U : Matrix (Fin m) ι ℝ} {V : Matrix (Fin n) ι ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i : Fin n, f (sval (dec U a V) i) = ∑ i, f (a i) := by
  obtain ⟨k, hk, U', V', h1, h2, h3, h4, h5⟩ := exists_svd (dec U a V)
  have h6 := (Coupled.mk hU hV h1 h2).sum_eq ha (fun j => (h3 j j.2).le) h5 f hf
  rw [h6]
  exact (sum_castLE hk (fun i : Fin n => f (sval (dec U a V) i)) fun i hi => by rw [h4 i hi, hf]).symm

/-- Used to compare two descending sequences with the same counts. -/
theorem le_of_count {g g' : ℕ → ℝ} (hg : Antitone g) (hg' : Antitone g') {N i : ℕ} (hi : i < N)
    (h0 : 0 ≤ g' i) (h : ∀ c > 0, ((Finset.range N).filter fun j => c ≤ g j).card =
      ((Finset.range N).filter fun j => c ≤ g' j).card) : g i ≤ g' i := by
  by_contra hlt
  push Not at hlt
  have h1 := h (g i) (h0.trans_lt hlt)
  have h2 : Finset.range (i + 1) ⊆ (Finset.range N).filter fun j => g i ≤ g j := by
    intro j hj
    have := Finset.mem_range.1 hj
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hg (by omega)⟩
  have h3 : ((Finset.range N).filter fun j => g i ≤ g' j) ⊆ Finset.range i := by
    intro j hj
    have := (Finset.mem_filter.1 hj).2
    refine Finset.mem_range.2 (not_le.1 fun hij => ?_)
    linarith [hg' hij]
  have h4 := Finset.card_le_card h2
  have h5 := Finset.card_le_card h3
  rw [Finset.card_range] at h4 h5
  omega

/-- Identifies `sval` with the entries of a decomposition. -/
theorem sval_dec {k : ℕ} {U : Matrix (Fin m) (Fin k) ℝ} {V : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (hanti : Antitone a) (i : ℕ) :
    sval (dec U a V) i = if h : i < k then a ⟨i, h⟩ else 0 := by
  set g : ℕ → ℝ := fun i => if h : i < k then a ⟨i, h⟩ else 0 with hg
  have g0 : ∀ i, 0 ≤ g i := by
    intro i
    simp only [hg]
    split_ifs with h
    · exact ha _
    · exact le_refl _
  have gA : Antitone g := by
    intro i j hij
    simp only [hg]
    split_ifs with h h' h'
    · exact hanti (by simpa using hij)
    · omega
    · exact ha _
    · exact le_refl _
  set A := dec U a V
  have hc : ∀ N, n ≤ N → k ≤ N → ∀ c > 0, ((Finset.range N).filter fun j => c ≤ sval A j).card =
      ((Finset.range N).filter fun j => c ≤ g j).card := by
    intro N hN hk c hc
    have e := sum_sval_dec hU hV ha (fun x => if c ≤ x then (1 : ℝ) else 0) (by simp [hc])
    have e1 : ∑ i : Fin n, (if c ≤ sval A i then (1 : ℝ) else 0) =
        ∑ i ∈ Finset.range N, (if c ≤ sval A i then (1 : ℝ) else 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => if c ≤ sval A i then (1 : ℝ) else 0) n]
      refine Finset.sum_subset (Finset.range_mono hN) fun i _ hi => ?_
      rw [sval_of_le A (not_lt.1 fun h => hi (Finset.mem_range.2 h)), ite_eq_right (not_le.2 hc)]
    have e2 : ∑ i : Fin k, (if c ≤ a i then (1 : ℝ) else 0) =
        ∑ i ∈ Finset.range N, (if c ≤ g i then (1 : ℝ) else 0) := by
      have : ∀ i : Fin k, a i = g i := fun i => by simp [hg]
      simp only [this]
      rw [Fin.sum_univ_eq_sum_range (fun i => if c ≤ g i then (1 : ℝ) else 0) k]
      refine Finset.sum_subset (Finset.range_mono hk) fun i _ hi => ?_
      have : g i = 0 := by simp [hg, show ¬ i < k from fun h => hi (Finset.mem_range.2 h)]
      rw [this, ite_eq_right (not_le.2 hc)]
    rw [e1, e2, Finset.sum_ite, Finset.sum_ite] at e
    simpa using e
  set N := max n k + i + 1
  have h1 := hc N (by omega) (by omega)
  exact le_antisymm
    (le_of_count (sval_antitone A) gA (N := N) (by omega) (g0 i) h1)
    (le_of_count gA (sval_antitone A) (N := N) (by omega) (sval_nonneg A i) fun c hc => (h1 c hc).symm)

end SteepestDescentDeepLinearNetworksAttainsSpeed
