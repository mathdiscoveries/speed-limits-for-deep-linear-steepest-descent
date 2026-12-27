/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Defs
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Singular values and the Frobenius norm

The sum of the squares of the singular values is the sum of the squares of the entries, so the
Schatten-`2` norm is the Frobenius norm. For a matrix of size `1 × 1` every Schatten norm with a
nonzero exponent is the absolute value of the entry.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

theorem frob_eq_sum {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frob A B = ∑ i, ∑ j, A i j * B i j := by
  simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem sval_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) : 0 ≤ sval A i :=
  LinearMap.singularValues_nonneg _ i

theorem sum_sval_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin n, sval A i ^ 2 = frob A A := by
  set T := Matrix.toEuclideanLin A
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have h1 := T.isSymmetric_adjoint_comp_self.trace_eq_sum_eigenvalues hn
  have h2 : ∑ i : Fin n, sval A i ^ 2 = LinearMap.trace ℝ _ (T.adjoint ∘ₗ T) := by
    rw [h1]
    push_cast
    exact Finset.sum_congr rfl fun i _ => T.sq_singularValues_fin hn i
  rw [h2]
  have h3 : T.adjoint ∘ₗ T = Matrix.toEuclideanLin (Aᵀ * A) := by
    have h4 : T.adjoint = Matrix.toEuclideanLin Aᵀ := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [h4]
    ext v i
    simp [T, Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  rw [h3, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
  rfl

theorem schatten_two {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : schatten 2 A = √(frob A A) := by
  rw [schatten, ite_eq_right (by simp), ← sum_sval_sq, Real.sqrt_eq_rpow]
  simp

/-- The form of a singular value of a `1 × 1` matrix. -/
theorem sval_one {A : Matrix (Fin 1) (Fin 1) ℝ} : sval A 0 = |A 0 0| := by
  have h := sum_sval_sq A
  rw [frob_eq_sum] at h
  simp only [Fin.sum_univ_one, Fin.val_zero] at h
  rw [← abs_of_nonneg (sval_nonneg A 0)]
  exact abs_eq_abs.2 (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [h, sq]))

theorem schatten_one {p : ℝ≥0∞} (hp : p ≠ 0) (A : Matrix (Fin 1) (Fin 1) ℝ) :
    schatten p A = |A 0 0| := by
  unfold schatten
  split_ifs with h
  · exact sval_one
  · have h0 : p.toReal ≠ 0 := (ENNReal.toReal_pos hp h).ne'
    simp only [Fin.sum_univ_one, Fin.val_zero, sval_one]
    rw [one_div, Real.rpow_rpow_inv (abs_nonneg _) h0]

end SteepestDescentDeepLinearNetworksAttainsSpeed
