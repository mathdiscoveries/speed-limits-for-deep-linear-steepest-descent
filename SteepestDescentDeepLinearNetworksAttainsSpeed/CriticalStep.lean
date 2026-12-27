/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Steepest
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Frames
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Products

/-!
# One layer of a critical tuple

The matrix part of the proof of Lemma 4. Let `1 < q ≤ ∞` and `f > 0`, and let `B` and `G` satisfy `‖B‖_q ≤ 1`,
`‖G‖_{q*} ≤ f` and `⟨G, B⟩ = f`, where `‖.‖_{q*}` is the dual norm. Then `B` maps the eigenvectors of `Bᵀ G` with
positive eigenvalues to nonzero multiples of eigenvectors of `G Bᵀ` with the same eigenvalues.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {m n k : ℕ}

theorem eq_smul_sfun_sdir_dec {m n : ℕ} {p : ℝ≥0} (hp : 1 < p) {U : Matrix (Fin m) (Fin k) ℝ}
    {V : Matrix (Fin n) (Fin k) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {a : Fin k → ℝ} (hapos : ∀ i, 0 < a i)
    (hK : 0 < k) :
    dec U a V = dnorm p (dec U a V) • sfun (fun x => x ^ ((p : ℝ) - 1)) (sdir p (dec U a V)) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  have h2 : (0 : ℝ) < p - 1 := by linarith
  have hpp : (0 : ℝ) < p := by linarith
  have ha0 : ∀ i, 0 ≤ a i := fun i => (hapos i).le
  set N := ∑ i, a i ^ ((p : ℝ) / (p - 1)) with hN
  have hNpos : 0 < N := Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hapos i) _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hd : dnorm p (dec U a V) = N ^ (((p : ℝ) - 1) / p) := by
    rw [dnorm_dec (coe_gt hp) ENNReal.coe_ne_top hU hV ha0]; rfl
  have hs : sdir p (dec U a V) = dec U (fun i => (N ^ (1 / (p : ℝ)))⁻¹ * a i ^ (1 / ((p : ℝ) - 1))) V := by
    rw [sdir_dec hp hU hV ha0, dec_smul]
  rw [hs, sfun_dec hU hV (fun i => by have := hapos i; positivity) (f := fun x : ℝ => x ^ ((p : ℝ) - 1))
    (Real.zero_rpow h2.ne'), hd, ← dec_smul]
  congr 1
  ext i
  have h3 := hapos i
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h3.le, ← Real.rpow_neg hNpos.le,
    ← Real.rpow_mul hNpos.le, ← mul_assoc, ← Real.rpow_add hNpos]
  have e1 : ((p : ℝ) - 1) / p + -(1 / (p : ℝ)) * (p - 1) = 0 := by ring
  have e2 : 1 / ((p : ℝ) - 1) * (p - 1) = 1 := by field_simp
  rw [e1, e2, Real.rpow_zero, one_mul, Real.rpow_one]

/-- Recovers `G` from `Φ_p(G)` together with the dual norm of `G`, for Lemma 4. -/
theorem eq_smul_sfun_sdir {m n : ℕ} {p : ℝ≥0} (hp : 1 < p) {G : Matrix (Fin m) (Fin n) ℝ} (hG : G ≠ 0) :
    G = dnorm p G • sfun (fun x => x ^ ((p : ℝ) - 1)) (sdir p G) := by
  have h1 := eq_smul_sfun_sdir_dec hp (svdU_orth G) (svdV_orth G) (fun i => svdK_pos G i.2) (svdK_pos_of_ne hG)
  rwa [svd_eq] at h1

/-- What the hypotheses of Lemma 4 say about one layer `B` with `p < ∞` and its gradient `G`. -/
theorem critical_grad {q : ℝ≥0∞} (hq : 1 < q) (hq' : q ≠ ∞) {B G : Matrix (Fin m) (Fin n) ℝ} {f : ℝ} (hf : 0 < f)
    (hB : schatten q B ≤ 1) (hG : dnorm q G ≤ f) (hGB : frob G B = f) :
    G = f • dec (svdU B) (fun i : Fin (svdK B) => sval B i ^ (q.toReal - 1)) (svdV B) := by
  lift q to ℝ≥0 using hq'
  have hG0 : G ≠ 0 := by rintro rfl; rw [frob_zero_left] at hGB; exact hf.ne hGB
  have h3 : B = sdir q G := eq_sdir hq ENNReal.coe_ne_top hG0 hB (hG.trans hGB.ge)
  have h4 : dnorm q G = f := le_antisymm hG (by rw [← hGB]; exact frob_le_dnorm hq G hB)
  have h5 := eq_smul_sfun_sdir (by exact_mod_cast hq : 1 < q) hG0
  rw [← h3, h4] at h5
  exact h5

theorem gram_layer {q : ℝ≥0∞} (hq : 1 < q) (hq' : q ≠ ∞) {B G : Matrix (Fin m) (Fin n) ℝ} {f : ℝ} (hf : 0 < f)
    (hB : schatten q B ≤ 1) (hG : dnorm q G ≤ f) (hGB : frob G B = f) :
    Bᵀ * G = dec (svdV B) (fun i : Fin (svdK B) => f * sval B i ^ q.toReal) (svdV B) := by
  have e : Bᵀ = dec (svdV B) (fun i : Fin (svdK B) => sval B i) (svdU B) := by rw [← dec_transpose, svd_eq]
  rw [critical_grad hq hq' hf hB hG hGB, Matrix.mul_smul, e, dec_mul_dec (svdU_orth B), dec_smul]
  congr 2
  ext i
  rw [Real.rpow_sub_one (svdK_pos B i.2).ne']
  have := (svdK_pos B i.2).ne'
  field_simp

/-- The first frame in the proof of Lemma 4. -/
theorem critical_base {q : ℝ≥0∞} (hq : 1 < q) {B G : Matrix (Fin m) (Fin n) ℝ} {f : ℝ} (hf : 0 < f)
    (hB : schatten q B ≤ 1) (hG : dnorm q G ≤ f) (hGB : frob G B = f) :
    ∃ (k : ℕ) (lam : Fin k → ℝ) (X : Matrix (Fin n) (Fin k) ℝ), 0 < k ∧ (∀ i, 0 < lam i) ∧ Xᵀ * X = 1 ∧
      Bᵀ * G = dec X lam X := by
  by_cases hq' : q = ∞
  · have hG0 : G ≠ 0 := by rintro rfl; rw [frob_zero_left] at hGB; exact hf.ne hGB
    subst hq'
    have h1 := steepest_top_iff (svdU_orth G) (svdV_orth G) (fun i => svdK_pos G i.2) B
    have h2 : B * svdV G = svdU G := by
      refine (h1.1.1 ⟨hB, fun X' hX' => ?_⟩).2
      change frob (dec _ _ _) _ ≤ frob (dec _ _ _) _
      rw [svd_eq]
      exact (frob_le_dnorm hq G hX').trans (hG.trans hGB.ge)
    refine ⟨svdK G, fun i => sval G i, svdV G, svdK_pos_of_ne hG0, fun i => svdK_pos G i.2, svdV_orth G, ?_⟩
    conv_lhs => rw [← svd_eq G]
    rw [dec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1.2 hB h2, dec]
  · have hB0 : B ≠ 0 := by rintro rfl; rw [frob_zero_right] at hGB; exact hf.ne hGB
    exact ⟨svdK B, _, svdV B, svdK_pos_of_ne hB0, fun i => mul_pos hf (Real.rpow_pos_of_pos (svdK_pos B i.2) _),
      svdV_orth B, gram_layer hq hq' hf hB hG hGB⟩

/-- One layer in the proof of Lemma 4: the eigenvectors on one side are mapped to those on the other side. -/
theorem critical_step {q : ℝ≥0∞} (hq : 1 < q) {B G : Matrix (Fin m) (Fin n) ℝ} {f : ℝ} (hf : 0 < f)
    (hB : schatten q B ≤ 1) (hG : dnorm q G ≤ f) (hGB : frob G B = f) {lam : Fin k → ℝ} (hlam : ∀ i, 0 < lam i)
    {X : Matrix (Fin n) (Fin k) ℝ} (hX : Xᵀ * X = 1) (hXG : Bᵀ * G = dec X lam X) :
    ∃ Y : Matrix (Fin m) (Fin k) ℝ, Yᵀ * Y = 1 ∧ G * Bᵀ = dec Y lam Y ∧
      B * X = Y * Matrix.diagonal (fun i => (lam i / f) ^ rcp q) ∧
      Bᵀ * Y = X * Matrix.diagonal (fun i => (lam i / f) ^ rcp q) ∧
      (q ≠ ∞ → B = dec Y (fun i => (lam i / f) ^ rcp q) X) := by
  by_cases hq' : q = ∞
  · subst hq'
    have h1 := steepest_top_iff (svdU_orth G) (svdV_orth G) (fun i => svdK_pos G i.2) B
    have h2 : B * svdV G = svdU G := by
      refine (h1.1.1 ⟨hB, fun X' hX' => ?_⟩).2
      change frob (dec _ _ _) _ ≤ frob (dec _ _ _) _
      rw [svd_eq]
      exact (frob_le_dnorm hq G hX').trans (hG.trans hGB.ge)
    have h3 := h1.2 hB h2
    have h4 : Bᵀ * G = dec (svdV G) (fun i : Fin (svdK G) => sval G i) (svdV G) := by
      conv_lhs => rw [← svd_eq G]
      rw [dec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, dec]
    have h5 := (Coupled.mk hX hX (svdV_orth G) (svdV_orth G)).dec_eq (fun i => (hlam i).le)
      (fun i => sval_nonneg _ _) (hXG.symm.trans h4) (fun x => if x = 0 then 0 else 1) (by simp)
    have e1 : (fun i => if lam i = 0 then (0 : ℝ) else 1) = fun _ => 1 := funext fun i => ite_eq_right (hlam i).ne'
    have e2 : (fun i : Fin (svdK G) => if sval G i = 0 then (0 : ℝ) else 1) = fun _ => 1 :=
      funext fun i => ite_eq_right (svdK_pos G i.2).ne'
    rw [e1, e2] at h5
    have hX2 : X = svdV G * ((svdV G)ᵀ * X) := by
      have h6 := congrArg (fun Z => Z * X) h5
      simp only [dec, Matrix.diagonal_one, Matrix.mul_one, Matrix.mul_assoc, hX] at h6
      exact h6
    have hBB : Bᵀ * (B * X) = X := by
      conv_lhs => rw [hX2]
      rw [← Matrix.mul_assoc B, h2, ← Matrix.mul_assoc, h3, ← hX2]
    have hd1 : (Matrix.diagonal fun i => (lam i / f) ^ rcp ∞) = 1 := by
      simp only [rcp_top, Real.rpow_zero, Matrix.diagonal_one]
    refine ⟨B * X, ?_, ?_, ?_, ?_, fun h0 => absurd rfl h0⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, hBB, hX]
    · have e1 : dec (B * X) lam (B * X) = B * dec X lam X * Bᵀ := by
        simp only [dec, Matrix.transpose_mul, Matrix.mul_assoc]
      have e2 : B * dec (svdV G) (fun i : Fin (svdK G) => sval G i) (svdV G) =
          dec (svdU G) (fun i : Fin (svdK G) => sval G i) (svdV G) := by
        simp only [dec, ← Matrix.mul_assoc, h2]
      rw [e1, ← hXG, h4, e2, svd_eq]
    · rw [hd1, Matrix.mul_one]
    · rw [hd1, Matrix.mul_one, hBB]
  · have hP : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq).ne' hq'
    have h1 := one_lt_toReal hq hq'
    set P := q.toReal
    have hr : rcp q = 1 / P := rcp_eq
    have hBe := svd_eq B
    have hb0 : ∀ i : Fin (svdK B), 0 ≤ sval B i := fun i => sval_nonneg _ _
    have h5 := (Coupled.mk hX hX (svdV_orth B) (svdV_orth B)).dec_eq (fun i => (hlam i).le)
      (fun i => mul_nonneg hf.le (Real.rpow_nonneg (hb0 i) _))
      (hXG.symm.trans (gram_layer hq hq' hf hB hG hGB)) (fun x => ((x / f) ^ rcp q) ^ 2)
      (by rw [zero_div, hr, Real.zero_rpow (one_div_pos.2 hP).ne']; norm_num)
    have e : (fun i : Fin (svdK B) => ((f * sval B i ^ P / f) ^ rcp q) ^ 2) = fun i : Fin (svdK B) => sval B i * sval B i := by
      ext i
      rw [mul_div_cancel_left₀ _ hf.ne', hr, ← Real.rpow_mul (hb0 i), mul_one_div_cancel hP.ne', Real.rpow_one, sq]
    rw [e] at h5
    have h6 : Bᵀ * B = dec X (fun i => ((lam i / f) ^ rcp q) ^ 2) X := by
      rw [h5]
      conv_lhs => rw [← hBe]
      rw [dec_transpose, dec_mul_dec (svdU_orth B)]
    have hσ : ∀ i, 0 < (lam i / f) ^ rcp q := fun i => Real.rpow_pos_of_pos (div_pos (hlam i) hf) _
    obtain ⟨Y, hY1, hY2⟩ := exists_next_frame hX hσ h6
    refine ⟨Y, hY1, ?_, ?_, ?_, fun _ => hY2⟩
    · have h7 : G = f • dec Y (fun i => ((lam i / f) ^ rcp q) ^ (P - 1)) X := by
        rw [critical_grad hq hq' hf hB hG hGB]
        congr 1
        exact ((Coupled.mk hY1 hX (svdU_orth B) (svdV_orth B)).dec_eq (fun i => (hσ i).le) hb0
          (hY2.symm.trans hBe.symm) (fun x => x ^ (P - 1)) (Real.zero_rpow (by linarith))).symm
      have h8 : Bᵀ = dec X (fun i => (lam i / f) ^ rcp q) Y := by rw [← dec_transpose, ← hY2]
      rw [h7, h8, Matrix.smul_mul, dec_mul_dec hX, ← dec_smul]
      congr 1
      ext i
      have h9 := div_pos (hlam i) hf
      rw [hr, ← Real.rpow_mul h9.le, ← Real.rpow_add h9]
      have : 1 / P * (P - 1) + 1 / P = 1 := by field_simp; ring
      rw [this, Real.rpow_one, mul_div_cancel₀ _ hf.ne']
    · conv_lhs => rw [hY2]
      exact dec_mul_frame hX _
    · conv_lhs => rw [hY2]
      rw [dec_transpose]
      exact dec_mul_frame hY1 _

end SteepestDescentDeepLinearNetworksAttainsSpeed
