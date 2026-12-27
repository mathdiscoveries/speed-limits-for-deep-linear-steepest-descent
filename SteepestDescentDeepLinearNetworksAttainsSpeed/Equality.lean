/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Products
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Eigen
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Frames

/-!
# The case of equality in the product inequality

The second half of Lemma 3 of the written proof. Let `0 < p_l ≤ ∞` and `S = ∑ 1/p_l > 0`, and suppose that `P(W) ≠
0` and `∏ ‖W_l‖_{p_l} ≤ ‖P(W)‖_{1/S}`. Then every layer maps a frame of orthonormal vectors to multiples of the
next frame. The first and the last frame are the singular vectors of `P(W)`. A layer with `p_l < ∞` vanishes
orthogonally to its frame.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {r : ℕ}

/-- Horn's inequality for the layers above a width, used for the last factors in the proof of Lemma 3. -/
theorem horn_suf (W : Layers h) (k : ℕ) (j : Fin (L + 1)) : ∏ i ∈ Finset.range k, sval (suf W j) i ≤
    ∏ i ∈ Finset.range k, psuf (fun l => sval (lay W l) i) j := by
  induction j using Fin.reverseInduction with
  | last =>
    rw [suf_last]
    refine (Finset.prod_le_one₀ (fun i _ => sval_nonneg _ i) fun i _ => sval_one_le _ i).trans ?_
    simp [psuf_last]
  | cast l ih =>
    rw [suf_castSucc]
    refine (horn _ _ k).trans ?_
    simp only [psuf_castSucc]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right ih (Finset.prod_nonneg fun i _ => sval_nonneg _ i)

theorem det_gram_diag {m k : ℕ} (B : Matrix (Fin m) (Fin k) ℝ) (a : Fin k → ℝ) :
    ((B * Matrix.diagonal a)ᵀ * (B * Matrix.diagonal a)).det = (Bᵀ * B).det * ∏ i, a i ^ 2 := by
  have : (B * Matrix.diagonal a)ᵀ * (B * Matrix.diagonal a) = Matrix.diagonal a * (Bᵀ * B) * Matrix.diagonal a := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose]; simp only [Matrix.mul_assoc]
  rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_pow]; ring

theorem cols_mul_diag {m k : ℕ} (hk : k ≤ r) (B : Matrix (Fin m) (Fin r) ℝ) (a : Fin r → ℝ) :
    cols hk (B * Matrix.diagonal a) = cols hk B * Matrix.diagonal fun i => a (Fin.castLE hk i) := by
  ext i j; simp [cols, Matrix.mul_diagonal]

theorem cols_orth {m k : ℕ} (hk : k ≤ r) {B : Matrix (Fin m) (Fin r) ℝ} (hB : Bᵀ * B = 1) :
    (cols hk B)ᵀ * cols hk B = 1 := by
  ext i j
  have := congrFun (congrFun hB (Fin.castLE hk i)) (Fin.castLE hk j)
  rw [Matrix.mul_apply] at this ⊢
  simp only [Matrix.transpose_apply, cols, Matrix.submatrix_apply, id] at this ⊢
  rw [this]
  simp [Matrix.one_apply]

/-- The alignment part of Lemma 3. -/
theorem frames_of_equality (W : Layers h) {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ}
    {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ} (hM : IsCompactSVD (net W) U s V)
    (hσ : ∀ i : Fin r, s i = ∏ l, sval (lay W l) i) :
    ∃ Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ, (∀ j, (Q j)ᵀ * Q j = 1) ∧ Q 0 = V ∧
      Q (Fin.last L) = U ∧ ActsOn W Q fun l i => sval (lay W l) i := by
  obtain ⟨hU, hV, -, hspos, hMe⟩ := hM
  have hpos : ∀ l (i : Fin r), 0 < sval (lay W l) i := fun l i => lt_of_le_of_ne (sval_nonneg _ _) fun h0 =>
    (hspos i).ne' ((hσ i).trans (Finset.prod_eq_zero (Finset.mem_univ l) h0.symm))
  let α : Fin (L + 1) → Fin r → ℝ := fun j i => ppre (fun l => sval (lay W l) i) j
  have hα : ∀ j i, 0 < α j i := fun j i => Finset.prod_pos fun l _ => by
    split_ifs
    · exact hpos l i
    · exact one_pos
  have hβ : ∀ j (i : Fin r), 0 < psuf (fun l => sval (lay W l) i) j := fun j i => Finset.prod_pos fun l _ => by
    split_ifs
    · exact hpos l i
    · exact one_pos
  let Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ := fun j =>
    pre W j * V * Matrix.diagonal fun i => (α j i)⁻¹
  have hpre : ∀ j, pre W j * V = Q j * Matrix.diagonal (α j) := fun j => by
    simp only [Q]
    rw [Matrix.mul_assoc _ (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    simp [fun i => inv_mul_cancel₀ (hα j i).ne']
  have hnetV : net W * V = U * Matrix.diagonal s := by
    conv_lhs => rw [hMe]
    rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  have hstep : ∀ l : Fin L, lay W l * Q l.castSucc = Q l.succ * Matrix.diagonal fun i : Fin r => sval (lay W l) i := fun l => by
    simp only [Q]
    rw [pre_succ, Matrix.mul_assoc _ (Matrix.diagonal _), Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
    congr 2
    ext i
    simp only [α, ppre_succ]
    have h1 := (hpos l i).ne'
    have h2 : ppre (fun l => sval (lay W l) i) l.castSucc ≠ 0 := (hα l.castSucc i).ne'
    field_simp
  have heig : ∀ l : Fin L, (Q l.castSucc)ᵀ * Q l.castSucc = 1 →
      ((lay W l)ᵀ * lay W l) * Q l.castSucc = Q l.castSucc * Matrix.diagonal fun i : Fin r => sval (lay W l) i ^ 2 := by
    intro l hl
    refine eigen_of_det _ hl (hpos l) fun k hk => ?_
    have h1 := det_gram_mul_le (suf W l.succ) (lay W l * (cols hk (Q l.castSucc) *
      Matrix.diagonal fun i => α l.castSucc (Fin.castLE hk i)))
    have h2 : suf W l.succ * (lay W l * (cols hk (Q l.castSucc) *
        Matrix.diagonal fun i => α l.castSucc (Fin.castLE hk i))) =
        cols hk U * Matrix.diagonal fun i => s (Fin.castLE hk i) := by
      rw [← cols_mul_diag, ← hpre, ← cols_mul_diag, ← hnetV, mul_cols, mul_cols, ← suf_mul_pre W l.succ, pre_succ]
      simp only [Matrix.mul_assoc]
    rw [h2, det_gram_diag, cols_orth hk hU, Matrix.det_one, one_mul, ← Matrix.mul_assoc (lay W l), det_gram_diag] at h1
    have h3 : ∏ i : Fin k, sval (suf W l.succ) i ^ 2 ≤
        ∏ i : Fin k, psuf (fun l => sval (lay W l) i) l.succ ^ 2 := by
      have h4 := horn_suf W k l.succ
      rw [← Fin.prod_univ_eq_prod_range (fun i => sval (suf W l.succ) i),
        ← Fin.prod_univ_eq_prod_range (fun i => psuf (fun l => sval (lay W l) i) l.succ)] at h4
      rw [Finset.prod_pow, Finset.prod_pow]
      exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => sval_nonneg _ _) h4 2
    have h5 : 0 < ∏ i : Fin k, psuf (fun l => sval (lay W l) i) l.succ ^ 2 :=
      Finset.prod_pos fun i _ => pow_pos (hβ _ (Fin.castLE hk i)) 2
    have h6 : 0 < ∏ i : Fin k, α l.castSucc (Fin.castLE hk i) ^ 2 := Finset.prod_pos fun i _ => pow_pos (hα _ _) 2
    have h7 : ∏ i : Fin k, s (Fin.castLE hk i) ^ 2 = (∏ i : Fin k, psuf (fun l => sval (lay W l) i) l.succ ^ 2) *
        ((∏ i : Fin k, sval (lay W l) i ^ 2) * ∏ i : Fin k, α l.castSucc (Fin.castLE hk i) ^ 2) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hσ, ← ppre_mul_psuf (fun j => sval (lay W j) (Fin.castLE hk i)) l.succ, ppre_succ]
      simp only [α, Fin.val_castLE]; ring
    rw [h7] at h1
    have h8 : 0 ≤ ((lay W l * cols hk (Q l.castSucc))ᵀ * (lay W l * cols hk (Q l.castSucc))).det := by
      rw [det_gram]; exact Finset.prod_nonneg fun _ _ => sq_nonneg _
    have h9 := h1.trans (mul_le_mul_of_nonneg_right h3 (mul_nonneg h8 h6.le))
    exact le_of_mul_le_mul_right (le_of_mul_le_mul_left h9 h5) h6
  have hσinv : ∀ l, (Matrix.diagonal fun i : Fin r => sval (lay W l) i) *
      (Matrix.diagonal fun i : Fin r => (sval (lay W l) i)⁻¹) = 1 := fun l => diag_mul_inv (hpos l)
  have hsucc : ∀ l : Fin L, Q l.succ = lay W l * Q l.castSucc * Matrix.diagonal fun i : Fin r => (sval (lay W l) i)⁻¹ :=
    fun l => by rw [hstep, Matrix.mul_assoc, hσinv, Matrix.mul_one]
  have hback : ∀ l : Fin L, (Q l.castSucc)ᵀ * Q l.castSucc = 1 →
      (lay W l)ᵀ * Q l.succ = Q l.castSucc * Matrix.diagonal fun i : Fin r => sval (lay W l) i := fun l hl => by
    rw [hsucc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, heig l hl, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 2
    ext i
    have := (hpos l i).ne'
    field_simp
  have horth : ∀ j, (Q j)ᵀ * Q j = 1 := by
    intro j
    induction j using Fin.induction with
    | zero =>
      have : Q 0 = V := by simp [Q, α, pre_zero, ppre_zero]
      rw [this, hV]
    | succ l ih =>
      have h1 := hback l ih
      have h2 : (Q l.succ)ᵀ * (lay W l * Q l.castSucc) = Matrix.diagonal fun i : Fin r => sval (lay W l) i := by
        have h3 : (Q l.succ)ᵀ * lay W l = (Matrix.diagonal fun i : Fin r => sval (lay W l) i) * (Q l.castSucc)ᵀ := by
          have h4 : (Q l.succ)ᵀ * lay W l = ((lay W l)ᵀ * Q l.succ)ᵀ := by
            rw [Matrix.transpose_mul (lay W l)ᵀ (Q l.succ), Matrix.transpose_transpose (lay W l)]
          rw [h4, h1, Matrix.transpose_mul (Q l.castSucc), Matrix.diagonal_transpose]
        rw [← Matrix.mul_assoc, h3, Matrix.mul_assoc, ih, Matrix.mul_one]
      calc (Q l.succ)ᵀ * Q l.succ = (Q l.succ)ᵀ * (lay W l * Q l.castSucc) *
            Matrix.diagonal fun i : Fin r => (sval (lay W l) i)⁻¹ := by
              rw [Matrix.mul_assoc]; congr 1; exact hsucc l
        _ = 1 := by rw [h2, hσinv]
  refine ⟨Q, horth, by simp [Q, α, pre_zero, ppre_zero], ?_, fun l => ⟨hstep l, hback l (horth _)⟩⟩
  simp only [Q]
  rw [← net_eq_pre, hnetV, Matrix.mul_assoc]
  have : α (Fin.last L) = s := by ext i; simp only [α, ppre_last]; exact (hσ i).symm
  rw [this, diag_mul_inv hspos, Matrix.mul_one]

/-- The last sentence in the proof of Lemma 3. -/
theorem eq_dec_of_acts {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin r) ℝ}
    {Y : Matrix (Fin m) (Fin r) ℝ} (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1)
    (h2 : Aᵀ * Y = X * Matrix.diagonal fun i : Fin r => sval A i) (h0 : ∀ i, r ≤ i → sval A i = 0) :
    A = dec Y (fun i : Fin r => sval A i) X := by
  have h3 : frob A A = ∑ i : Fin r, sval A i * sval A i := by
    rw [frob_self_eq_sq, schatten_two, Real.sq_sqrt (frob_self_nonneg A), ← sum_sval_sq]
    rw [Fin.sum_univ_eq_sum_range (fun i => sval A i ^ 2) n]
    simp only [← sq]
    rw [Fin.sum_univ_eq_sum_range (fun i => sval A i ^ 2) r]
    have e : ∀ a b : ℕ, (∀ i, a ≤ i → sval A i = 0) → a ≤ b →
        ∑ i ∈ Finset.range a, sval A i ^ 2 = ∑ i ∈ Finset.range b, sval A i ^ 2 := fun a b ha hab =>
      Finset.sum_subset (Finset.range_mono hab) fun i _ hi => by
        rw [ha i (not_lt.1 fun h => hi (Finset.mem_range.2 h))]; norm_num
    rcases le_total n r with hnr | hnr
    · exact e n r (fun i hi => sval_of_le A hi) hnr
    · exact (e r n h0 hnr).symm
  have h4 : frob A (dec Y (fun i : Fin r => sval A i) X) = ∑ i : Fin r, sval A i * sval A i := by
    rw [frob, dec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.mul_assoc X, Matrix.diagonal_mul_diagonal,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hX, Matrix.one_mul, Matrix.trace_diagonal]
  rw [← sub_eq_zero, ← frob_self_eq_zero, frob_sub_self, h3, h4, frob_dec_same hY hX]
  ring

/-- **Lemma 3, the case of equality.** Let `0 < p_l ≤ ∞` with `S = ∑ 1/p_l > 0`, let `P(W) ≠ 0` have the compact
singular value decomposition `U diag(s) Vᵀ`, and let `∏ ‖W_l‖_{p_l} ≤ ‖P(W)‖_{1/S}`. Put
`θ_i = (s_i / ‖P(W)‖_{1/S}) ^ (1/S)`. There are frames `Q_0 = V, …, Q_L = U` such that every layer acts on them by
the scalars `‖W_l‖_{p_l} θ_i ^ (1/p_l)`, and a layer with `p_l < ∞` vanishes orthogonally to its frame. -/
theorem product_equality {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) (hS : recipSum p ≠ 0) {W : Layers h}
    (hr : 0 < r) {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ}
    {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ} (hM : IsCompactSVD (net W) U s V)
    (heq : ∏ l, schatten (p l) (lay W l) ≤ schatten (recipSum p)⁻¹ (net W)) :
    ∃ Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin r) ℝ, (∀ j, (Q j)ᵀ * Q j = 1) ∧ Q 0 = V ∧
      Q (Fin.last L) = U ∧ (ActsOn W Q fun l i => schatten (p l) (lay W l) *
        ((s i / schatten (recipSum p)⁻¹ (net W)) ^ (1 / ∑ l, rcp (p l))) ^ rcp (p l)) ∧
      ∀ l, p l ≠ ∞ → lay W l = dec (Q l.succ) (fun i => schatten (p l) (lay W l) *
        ((s i / schatten (recipSum p)⁻¹ (net W)) ^ (1 / ∑ l, rcp (p l))) ^ rcp (p l)) (Q l.castSucc) := by
  have hne := hM.ne_zero hr
  have hs : ∀ i : Fin r, s i = sval (net W) i := fun i => by rw [hM.sval_eq, dite_eq_left i.2]
  have h1 := sval_of_equality hp hS hne heq
  obtain ⟨Q, hQ, hQ0, hQL, hact⟩ := frames_of_equality W hM fun i => (hs i).trans (h1 i).1
  have h2 : ∀ l (i : Fin r), sval (lay W l) i = schatten (p l) (lay W l) *
      ((s i / schatten (recipSum p)⁻¹ (net W)) ^ (1 / ∑ l, rcp (p l))) ^ rcp (p l) := fun l i => by
    rw [hs]
    exact (h1 i).2.2 (by rw [← hs]; exact (hM.2.2.2.1 i).ne') l
  refine ⟨Q, hQ, hQ0, hQL, ?_, fun l hl => ?_⟩
  · simp only [← h2]; exact hact
  · simp only [← h2]
    refine eq_dec_of_acts (hQ _) (hQ _) (hact l).2 fun i hi => ?_
    have h3 : sval (net W) i = 0 := by rw [hM.sval_eq, dite_eq_right (not_lt.2 hi)]
    rw [(h1 i).2.1 l hl, h3, zero_div, Real.zero_rpow (one_div_pos.2 (sum_rcp_pos hp hS)).ne',
      Real.zero_rpow (rcp_pos (hp l) hl).ne', mul_zero]

end SteepestDescentDeepLinearNetworksAttainsSpeed
