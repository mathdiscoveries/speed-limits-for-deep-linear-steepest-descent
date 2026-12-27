/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Eigen
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Rescale

/-!
# Steepest directions

Lemma 1 of the written proof, on the maximisers of `X ↦ ⟨G, X⟩` over the unit ball of a Schatten norm with
exponent `1 < p ≤ ∞`, for `G ≠ 0`. For `p < ∞` the maximiser is unique. For `p = ∞` it is determined only on the
singular vectors of `G`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {m n k : ℕ}

/-! ## The operator norm -/

theorem quad_le (A : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ) :
    (A *ᵥ z) ⬝ᵥ (A *ᵥ z) ≤ sval A 0 ^ 2 * (z ⬝ᵥ z) := by
  have h1 := det_gram_mul_le A (addCol (fun a : Fin 0 => a.elim0) z)
  rw [det_addCol A (σ := fun a : Fin 0 => a.elim0) (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0),
    det_addCol_one (fun a => a.elim0) (fun a => a.elim0)] at h1
  have e : ∏ i : Fin (0 + 1), sval A i ^ 2 = sval A 0 ^ 2 := Fin.prod_univ_one _
  rw [e, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at h1
  rw [symm_dot, ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec] at h1
  exact h1

/-- Equality in the bound by the operator norm, for one pair of unit vectors. It is used for Lemma 1 (b) and for
the layers with `p_l = ∞` in Section 4 of the written proof. -/
theorem rigid_pair (A : Matrix (Fin m) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t) (hA : sval A 0 ≤ t) {x : Fin n → ℝ}
    {y : Fin m → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : t ≤ y ⬝ᵥ (A *ᵥ x)) :
    A *ᵥ x = t • y ∧ Aᵀ *ᵥ y = t • x := by
  have hb : ∀ z, (A *ᵥ z) ⬝ᵥ (A *ᵥ z) ≤ t ^ 2 * (z ⬝ᵥ z) := fun z =>
    (quad_le A z).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sval_nonneg _ _) hA 2)
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  have hnn : ∀ {j : ℕ} (v : Fin j → ℝ), 0 ≤ v ⬝ᵥ v := fun v => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hsq : ∀ {j : ℕ} (u v : Fin j → ℝ) (c : ℝ), (u - c • v) ⬝ᵥ (u - c • v) =
      u ⬝ᵥ u - 2 * c * (v ⬝ᵥ u) + c ^ 2 * (v ⬝ᵥ v) := fun u v c => by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm u v]
    ring
  constructor
  · rw [← sub_eq_zero, ← dotProduct_self_eq_zero]
    refine le_antisymm ?_ (hnn _)
    have h1 := hb x
    rw [hsq, hy]
    rw [hx] at h1
    nlinarith
  · have e : x ⬝ᵥ (Aᵀ *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
      rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
    set w := Aᵀ *ᵥ y with hw
    have h2 : y ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ w := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hw]
    have h3 : ∀ c : ℝ, 0 ≤ t ^ 2 * (w ⬝ᵥ w) - 2 * c * (w ⬝ᵥ w) + c ^ 2 := fun c => by
      have h4 := hnn (A *ᵥ w - c • y)
      rw [hsq, hy, h2] at h4
      linarith [hb w]
    have h5 : w ⬝ᵥ w ≤ t ^ 2 := by
      have h6 := h3 (t ^ 2)
      have h7 := h3 (w ⬝ᵥ w)
      have h8 := hnn w
      by_contra! hlt
      nlinarith [sq_nonneg t]
    rw [← sub_eq_zero, ← dotProduct_self_eq_zero]
    refine le_antisymm ?_ (hnn _)
    rw [hsq, hx, e]
    nlinarith

theorem diag_apply_eq (Y : Matrix (Fin m) (Fin k) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin k) ℝ)
    (i : Fin k) : (Yᵀ * A * X) i i = Y.col i ⬝ᵥ (A *ᵥ X.col i) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]; rfl

theorem col_unit {X : Matrix (Fin n) (Fin k) ℝ} (hX : Xᵀ * X = 1) (i : Fin k) : X.col i ⬝ᵥ X.col i = 1 := by
  have := congrFun (congrFun hX i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
  exact this

/-- `rigid_pair` for all columns of a frame. -/
theorem rigid_frame (A : Matrix (Fin m) (Fin n) ℝ) {t : ℝ} (ht : 0 ≤ t) (hA : sval A 0 ≤ t)
    {X : Matrix (Fin n) (Fin k) ℝ} {Y : Matrix (Fin m) (Fin k) ℝ} (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1)
    (hXY : ∀ i, t ≤ (Yᵀ * A * X) i i) :
    A * X = Y * Matrix.diagonal (fun _ => t) ∧ Aᵀ * Y = X * Matrix.diagonal fun _ => t := by
  have h1 := fun i => rigid_pair A ht hA (col_unit hX i) (col_unit hY i) ((hXY i).trans_eq (diag_apply_eq Y A X i))
  constructor
  · ext a i
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrFun (h1 i).1 a
  · ext a i
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrFun (h1 i).2 a

theorem diag_le_one (A : Matrix (Fin m) (Fin n) ℝ) (hA : sval A 0 ≤ 1) {X : Matrix (Fin n) (Fin k) ℝ}
    {Y : Matrix (Fin m) (Fin k) ℝ} (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1) (i : Fin k) : (Yᵀ * A * X) i i ≤ 1 := by
  rw [diag_apply_eq]
  have h1 := quad_le A (X.col i)
  rw [col_unit hX] at h1
  have h2 : sval A 0 ^ 2 ≤ 1 := pow_le_one₀ (sval_nonneg _ _) hA
  have h3 : 0 ≤ (A *ᵥ X.col i - Y.col i) ⬝ᵥ (A *ᵥ X.col i - Y.col i) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (A *ᵥ X.col i) (Y.col i), col_unit hY] at h3
  linarith

theorem frob_dec_right (Y : Matrix (Fin m) (Fin k) ℝ) (g : Fin k → ℝ) (Z : Matrix (Fin n) (Fin k) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : frob (dec Y g Z) A = ∑ i, g i * (Yᵀ * A * Z) i i := by
  rw [frob, dec_transpose, dec, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul]

/-- **Lemma 1 (b).** Let `G = Y diag(g) Zᵀ`, where `Y` and `Z` have orthonormal columns and all `g_i` are positive. A
matrix `X` maximises `⟨G, X⟩` over the unit ball of the operator norm if and only if it is in this ball and
`X z_i = y_i` for all `i`, and then also `Xᵀ y_i = z_i` for all `i`. -/
theorem steepest_top_iff {Y : Matrix (Fin m) (Fin k) ℝ} {Z : Matrix (Fin n) (Fin k) ℝ} (hY : Yᵀ * Y = 1)
    (hZ : Zᵀ * Z = 1) {g : Fin k → ℝ} (hg : ∀ i, 0 < g i) (X : Matrix (Fin m) (Fin n) ℝ) :
    ((schatten ∞ X ≤ 1 ∧ ∀ X' : Matrix (Fin m) (Fin n) ℝ, schatten ∞ X' ≤ 1 →
        frob (Y * Matrix.diagonal g * Zᵀ) X' ≤ frob (Y * Matrix.diagonal g * Zᵀ) X) ↔
      schatten ∞ X ≤ 1 ∧ X * Z = Y) ∧
    (schatten ∞ X ≤ 1 → X * Z = Y → Xᵀ * Y = Z) := by
  have hd1 : (Matrix.diagonal fun _ : Fin k => (1 : ℝ)) = 1 := Matrix.diagonal_one
  have hdn : dnorm ∞ (dec Y g Z) = ∑ i, g i := dnorm_top_dec hY hZ fun i => (hg i).le
  refine ⟨and_congr_right fun hX => ⟨fun h1 => ?_, fun h1 X' hX' => ?_⟩, fun hX h1 => ?_⟩
  · have h2 := h1 _ (sdir_spec (by simp : (1 : ℝ≥0∞) < ∞) (dec Y g Z)).1
    change frob (dec Y g Z) _ ≤ frob (dec Y g Z) X at h2
    rw [(sdir_spec (by simp : (1 : ℝ≥0∞) < ∞) (dec Y g Z)).2, hdn, frob_dec_right] at h2
    rw [schatten_top] at hX
    have h3 : ∑ i, g i * (1 - (Yᵀ * X * Z) i i) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hg i).le (sub_nonneg.2 (diag_le_one X hX hZ hY i)))
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]; linarith
    have h4 := fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hg i).le (sub_nonneg.2 (diag_le_one X hX hZ hY i))).1 h3 i (Finset.mem_univ i)
    have h5 := (rigid_frame X zero_le_one hX hZ hY fun i => by
      rcases mul_eq_zero.1 (h4 i) with h0 | h0
      · exact absurd h0 (hg i).ne'
      · linarith).1
    rw [h5, hd1, Matrix.mul_one]
  · refine (frob_le_dnorm (by simp) (dec Y g Z) hX').trans (le_of_eq ?_)
    change _ = frob (dec Y g Z) X
    rw [hdn, frob_dec_right, Matrix.mul_assoc]
    simp only [h1, hY, Matrix.one_apply_eq, mul_one]
  · rw [schatten_top] at hX
    have h5 := (rigid_frame X zero_le_one hX hZ hY fun i => by
      rw [Matrix.mul_assoc, h1, hY, Matrix.one_apply_eq]).2
    rw [h5, hd1, Matrix.mul_one]

/-! ## Finite exponents -/

theorem toReal_nn (p : ℝ≥0) : ((p : ℝ≥0∞)).toReal = p := ENNReal.coe_toReal p

theorem coe_gt {p : ℝ≥0} (hp : 1 < p) : (1 : ℝ≥0∞) < p := by exact_mod_cast hp

theorem sdir_dec {m n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ≥0} (hp : 1 < p)
    {U : Matrix (Fin m) ι ℝ} {V : Matrix (Fin n) ι ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    sdir p (dec U a V) = ((∑ i, a i ^ ((p : ℝ) / (p - 1))) ^ (1 / (p : ℝ)))⁻¹ •
      dec U (fun i => a i ^ (1 / ((p : ℝ) - 1))) V := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  have h2 : (0 : ℝ) < p - 1 := by linarith
  have h3 : (p : ℝ) / (p - 1) ≠ 0 := by positivity
  rw [sdir, ite_eq_right ENNReal.coe_ne_top, toReal_nn, sum_sval_dec hU hV ha
    (fun x => x ^ ((p : ℝ) / (p - 1))) (Real.zero_rpow h3),
    sfun_dec hU hV ha (f := fun x => x ^ (1 / ((p : ℝ) - 1))) (Real.zero_rpow (by positivity))]

/-- **Lemma 1 (a), the steepest direction.** Let `1 < p < ∞` and `G = A diag(g) Bᵀ ≠ 0`, where `A` and `B` have
orthonormal columns and all `g_i` are positive. Then `X = A diag(g ^ (1/(p-1))) Bᵀ / ‖g ^ (1/(p-1))‖_p`
is the only maximiser of `⟨G, X⟩` over the unit ball `‖X‖_p ≤ 1`. Here `‖g ^ (1/(p-1))‖_p = (∑ g_i ^
(p/(p-1))) ^ (1/p)`. -/
theorem steepest_direction_unique {m n k : ℕ} (hk : 0 < k) (p : ℝ≥0) (hp : 1 < p)
    (A : Matrix (Fin m) (Fin k) ℝ) (g : Fin k → ℝ) (B : Matrix (Fin n) (Fin k) ℝ)
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (hg : ∀ i, 0 < g i) (X : Matrix (Fin m) (Fin n) ℝ) :
    (schatten p X ≤ 1 ∧ ∀ Y : Matrix (Fin m) (Fin n) ℝ, schatten p Y ≤ 1 →
        frob (A * Matrix.diagonal g * Bᵀ) Y ≤ frob (A * Matrix.diagonal g * Bᵀ) X) ↔
      X = ((∑ i, g i ^ ((p : ℝ) / (p - 1))) ^ (1 / (p : ℝ)))⁻¹ •
        (A * Matrix.diagonal (fun i => g i ^ (1 / ((p : ℝ) - 1))) * Bᵀ) := by
  have hp1 : (1 : ℝ≥0∞) < p := coe_gt hp
  have hG : dec A g B ≠ 0 := by
    intro h
    have h1 := frob_dec_same hA hB g g
    rw [h, frob_zero_left] at h1
    have h2 := Finset.sum_pos (fun i (_ : i ∈ Finset.univ) => mul_pos (hg i) (hg i)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    linarith
  have hs := sdir_dec hp hA hB fun i => (hg i).le
  have hspec := sdir_spec hp1 (dec A g B)
  change _ ↔ X = _ • dec A _ B
  rw [← hs]
  constructor
  · rintro ⟨h1, h2⟩
    exact eq_sdir hp1 ENNReal.coe_ne_top hG h1 (hspec.2 ▸ h2 _ hspec.1)
  · rintro rfl
    exact ⟨hspec.1, fun Y hY => (frob_le_dnorm hp1 _ hY).trans hspec.2.ge⟩

end SteepestDescentDeepLinearNetworksAttainsSpeed
