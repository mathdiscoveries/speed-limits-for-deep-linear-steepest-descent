/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.CriticalStep

/-!
# Critical tuples

Lemma 4 of the written proof, for `L ≥ 1` and `1 < p_l ≤ ∞`. In a critical tuple every layer is a steepest direction for
the gradient of `W ↦ ⟨M, P(W)⟩`, with a positive value of `⟨M, P⟩`. Its layers act on frames of eigenvectors of the
matrices `N_j` of Lemma 4. For `S = ∑ 1/p_l > 0` the first and the last frame consist of matching singular vectors of
`M`. For `S = 1/2` the value of `⟨M, P⟩` is `‖M‖_F` or at most the threshold.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {k r : ℕ}

theorem grad_ne_zero_lay {R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {W : Layers h}
    (hf : frob R (net W) ≠ 0) (l : Fin L) : grad R W l ≠ 0 ∧ lay W l ≠ 0 := by
  constructor
  · intro h0
    apply hf
    rw [← frob_grad_lay R W l, h0, frob_zero_left]
  · intro h0
    apply hf
    rw [← frob_grad_lay R W l, h0, frob_zero_right]

/-- Weights `V` as in Lemma 4 of the written proof, for exponents `1 < p_l ≤ ∞`: `⟨M, P(V)⟩ > 0`, every layer has
`‖V_l‖_{p_l} ≤ 1`, and the dual norm of the gradient `G_l` of `⟨M, P⟩` in layer `l` is at most `⟨M, P(V)⟩ = ⟨G_l,
V_l⟩`. So every `V_l` maximises `⟨G_l, X⟩` over the unit ball, all these maxima are equal, and all norms are `1`
(`IsCritical.schatten_eq`). -/
def IsCritical (p : Fin L → ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (V : Layers h) : Prop :=
  0 < frob M (net V) ∧ ∀ l, schatten (p l) (lay V l) ≤ 1 ∧ dnorm (p l) (grad M V l) ≤ frob M (net V)

theorem IsCritical.schatten_eq {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {V : Layers h} (hV : IsCritical p M V) (l : Fin L) :
    schatten (p l) (lay V l) = 1 := by
  obtain ⟨h1, h2⟩ := hV
  refine le_antisymm (h2 l).1 ?_
  have h3 := frob_le_mul (hp l) (grad M V l) (lay V l)
  rw [frob_grad_lay] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_right (h2 l).2 (schatten_nonneg _ _))
  exact (le_mul_iff_one_le_right h1).1 h4

theorem IsCritical.align_eq {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {V : Layers h} (hV : IsCritical p M V) :
    align p M V = frob M (net V) := by
  have : ∏ l, schatten (p l) (Matrix.of (V l)) = 1 := Finset.prod_eq_one fun l _ => hV.schatten_eq hp l
  rw [align, this, div_one]

/-- The matrix `N_j = (W_L ⋯ W_{j+1})ᵀ M (W_j ⋯ W_1)ᵀ` in the proof of Lemma 4. -/
def mid (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (j : Fin (L + 1)) :
    Matrix (Fin (h j)) (Fin (h j)) ℝ := (suf W j)ᵀ * M * (pre W j)ᵀ

theorem mid_succ (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L) :
    mid M W l.succ = grad M W l * (lay W l)ᵀ := by
  rw [mid, grad, pre_succ, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

theorem mid_castSucc (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L) :
    mid M W l.castSucc = (lay W l)ᵀ * grad M W l := by
  rw [mid, grad, suf_castSucc, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- The induction over the layers in the proof of Lemma 4. All matrices `N_j` have the same positive eigenvalues
`f θ_i`, and every layer maps the eigenvectors of one to multiples of those of the next. -/
theorem critical_diag (hL : 0 < L) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {V : Layers h} (hV : IsCritical p M V) :
    ∃ (k : ℕ) (θ : Fin k → ℝ) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ), 0 < k ∧ (∀ i, 0 < θ i) ∧
      (∀ j, (Q j)ᵀ * Q j = 1) ∧ (∀ j, mid M V j = dec (Q j) (fun i => frob M (net V) * θ i) (Q j)) ∧
      ActsOn V Q (fun l i => θ i ^ rcp (p l)) ∧
      ∀ l, p l ≠ ∞ → lay V l = dec (Q l.succ) (fun i => θ i ^ rcp (p l)) (Q l.castSucc) := by
  obtain ⟨hf, h2⟩ := hV
  set f := frob M (net V) with hfd
  have hbase : ∀ j : Fin (L + 1), j = (⟨0, hL⟩ : Fin L).castSucc → ∃ (k : ℕ) (lam : Fin k → ℝ)
      (X : Matrix (Fin (h j)) (Fin k) ℝ), 0 < k ∧ (∀ i, 0 < lam i) ∧ Xᵀ * X = 1 ∧ mid M V j = dec X lam X := by
    rintro _ rfl
    obtain ⟨k, lam, X, h3, h4, h5, h6⟩ := critical_base (hp ⟨0, hL⟩) hf (h2 _).1 (h2 _).2 (frob_grad_lay M V _)
    exact ⟨k, lam, X, h3, h4, h5, by rw [mid_castSucc, h6]⟩
  obtain ⟨k, lam, X, hk, hlam, hX, hXm⟩ := hbase 0 rfl
  have hstep : ∀ (l : Fin L) (X : {X : Matrix (Fin (h l.castSucc)) (Fin k) ℝ // Xᵀ * X = 1 ∧
      mid M V l.castSucc = dec X lam X}), ∃ Y : Matrix (Fin (h l.succ)) (Fin k) ℝ, (Yᵀ * Y = 1 ∧
      mid M V l.succ = dec Y lam Y) ∧
      lay V l * X.1 = Y * Matrix.diagonal (fun i => (lam i / f) ^ rcp (p l)) ∧
      (lay V l)ᵀ * Y = X.1 * Matrix.diagonal (fun i => (lam i / f) ^ rcp (p l)) ∧
      (p l ≠ ∞ → lay V l = dec Y (fun i => (lam i / f) ^ rcp (p l)) X.1) := by
    rintro l ⟨X, hX, hXm⟩
    rw [mid_castSucc] at hXm
    obtain ⟨Y, h3, h4, h5⟩ := critical_step (hp l) hf (h2 l).1 (h2 l).2 (frob_grad_lay M V l) hlam hX hXm
    exact ⟨Y, ⟨h3, by rw [mid_succ, h4]⟩, h5⟩
  let Q' : (j : Fin (L + 1)) → {X : Matrix (Fin (h j)) (Fin k) ℝ // Xᵀ * X = 1 ∧ mid M V j = dec X lam X} :=
    Fin.induction (motive := fun j => {X : Matrix (Fin (h j)) (Fin k) ℝ // Xᵀ * X = 1 ∧ mid M V j = dec X lam X})
      ⟨X, hX, hXm⟩ (fun l Y => ⟨(hstep l Y).choose, (hstep l Y).choose_spec.1⟩)
  have hQs := fun l : Fin L => (hstep l (Q' l.castSucc)).choose_spec.2
  have hcancel : ∀ i, f * (lam i / f) = lam i := fun i => mul_div_cancel₀ _ hf.ne'
  refine ⟨k, fun i => lam i / f, fun j => (Q' j).1, hk, fun i => div_pos (hlam i) hf, fun j => (Q' j).2.1,
    fun j => ?_, fun l => ⟨(hQs l).1, (hQs l).2.1⟩, fun l => (hQs l).2.2⟩
  simp only [hcancel]
  exact (Q' j).2.2

/-- The end of the proof of Lemma 4 for general exponents with `S = ∑ 1/p_l > 0`: the frames consist of singular
vectors of `M`. -/
theorem critical_frame (hL : 0 < L) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p ≠ 0)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {V : Layers h} (hV : IsCritical p M V) :
    ∃ (k : ℕ) (θ : Fin k → ℝ) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ), 0 < k ∧ (∀ i, 0 < θ i) ∧
      ∑ i, θ i = 1 ∧ net V = dec (Q (Fin.last L)) (fun i => θ i ^ ∑ l, rcp (p l)) (Q 0) ∧
      IsSingularFrame M (fun i => frob M (net V) * θ i ^ (1 - ∑ l, rcp (p l))) Q := by
  obtain ⟨k, θ, Q, hk, hθ, hQ, hmid, hact, hfin⟩ := critical_diag hL hp hV
  obtain ⟨l, hl⟩ : ∃ l, p l ≠ ∞ := by
    by_contra! h0
    exact hS (recipSum_eq_zero.2 h0)
  set S := ∑ l, rcp (p l) with hSd
  have hnet : net V = dec (Q (Fin.last L)) (fun i => θ i ^ S) (Q 0) := by
    rw [hact.net_eq (hfin l hl)]
    congr 1; ext i
    rw [← Real.rpow_sum_of_pos (hθ i)]
  have hf := hV.1
  set F := frob M (net V)
  have hcancel : ∀ i, F * θ i * (θ i ^ S)⁻¹ = F * θ i ^ (1 - S) := fun i => by
    rw [Real.rpow_sub (hθ i), Real.rpow_one]; ring
  have hinv : Matrix.diagonal (fun i => θ i ^ S) * Matrix.diagonal (fun i => (θ i ^ S)⁻¹) = 1 :=
    diag_mul_inv fun i => Real.rpow_pos_of_pos (hθ i) _
  have hfr : IsSingularFrame M (fun i => F * θ i ^ (1 - S)) Q := by
    refine ⟨hQ, ?_, ?_⟩
    · have h3 : M * (net V)ᵀ = dec (Q (Fin.last L)) (fun i => F * θ i) (Q (Fin.last L)) := by
        rw [← hmid, mid, suf_last, Matrix.transpose_one, Matrix.one_mul, net_eq_pre]
      have h4 := congrArg (fun Z => Z * Q (Fin.last L) * Matrix.diagonal (fun i => (θ i ^ S)⁻¹)) h3
      simp only [hnet, dec_transpose] at h4
      rw [dec_mul_frame (hQ _), Matrix.mul_assoc M, dec_mul_frame (hQ _), Matrix.mul_assoc M, Matrix.mul_assoc (Q 0),
        hinv, Matrix.mul_one, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal] at h4
      simp only [hcancel] at h4
      exact h4
    · have h3 : Mᵀ * net V = dec (Q 0) (fun i => F * θ i) (Q 0) := by
        have h5 := congrArg Matrix.transpose (hmid 0)
        rw [mid, pre_zero, Matrix.transpose_one, Matrix.mul_one, dec_transpose, Matrix.transpose_mul,
          Matrix.transpose_transpose] at h5
        have h6 : suf V 0 = net V := by rw [← suf_mul_pre V 0, pre_zero, Matrix.mul_one]
        rw [h6] at h5; exact h5
      have h4 := congrArg (fun Z => Z * Q 0 * Matrix.diagonal (fun i => (θ i ^ S)⁻¹)) h3
      simp only [hnet] at h4
      rw [dec_mul_frame (hQ _), Matrix.mul_assoc Mᵀ, dec_mul_frame (hQ _), Matrix.mul_assoc Mᵀ,
        Matrix.mul_assoc (Q (Fin.last L)), hinv, Matrix.mul_one, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal] at h4
      simp only [hcancel] at h4
      exact h4
  refine ⟨k, θ, Q, hk, hθ, ?_, hnet, hfr⟩
  have h7 : F = ∑ i, F * θ i ^ (1 - S) * θ i ^ S := by
    conv_lhs => rw [show F = frob M (net V) from rfl, hnet]
    exact frob_dec_frame (hQ 0) hfr.2.2 _
  have h8 : ∀ i, F * θ i ^ (1 - S) * θ i ^ S = F * θ i := fun i => by
    rw [mul_assoc, ← Real.rpow_add (hθ i), sub_add_cancel, Real.rpow_one]
  simp only [h8, ← Finset.mul_sum] at h7
  exact (mul_right_injective₀ hf.ne' (h7.symm.trans (mul_one F).symm))

/-- `S = 1/2` as an equation between real numbers. -/
theorem sum_rcp_half {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p = 1 / 2) : ∑ l, rcp (p l) = 1 / 2 := by
  rw [← toReal_recipSum fun l => (zero_lt_one.trans (hp l)).ne', hS]
  simp

theorem invS_half {p : Fin L → ℝ≥0∞} (hS : recipSum p = 1 / 2) : (recipSum p)⁻¹ = 2 := by
  rw [hS, one_div, inv_inv]

theorem half_ne_zero {p : Fin L → ℝ≥0∞} (hS : recipSum p = 1 / 2) : recipSum p ≠ 0 := by
  rw [hS]; simp

theorem threshold_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ threshold M := Real.sqrt_nonneg _

/-- **Lemma 4.** Let `L ≥ 1`, `1 < p_l ≤ ∞` and `S = ∑ 1/p_l = 1/2`, and let `V` be a critical tuple for `M`. There are
`k ≥ 1` pairwise distinct indices `e i` of nonzero singular values of `M` with orthonormal matching singular vectors,
the columns of `Q 0` and of `Q (Fin.last L)`, such that `⟨M, P(V)⟩² = ∑ s_{e i}²` and
`⟨M, P(V)⟩ P(V) = ∑ s_{e i} u_i v_iᵀ`. Either `⟨M, P(V)⟩ = ‖M‖_F`, or `⟨M, P(V)⟩ ≤ θ_M`. -/
theorem critical_half (hL : 0 < L) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p = 1 / 2)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {V : Layers h} (hV : IsCritical p M V) :
    (∃ (k : ℕ) (e : Fin k ↪ ℕ) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ), 0 < k ∧ (∀ i, e i < M.rank) ∧
      IsSingularFrame M (fun i => sval M (e i)) Q ∧ frob M (net V) ^ 2 = ∑ i, sval M (e i) ^ 2 ∧
      frob M (net V) • net V = dec (Q (Fin.last L)) (fun i => sval M (e i)) (Q 0)) ∧
    (frob M (net V) = schatten 2 M ∨ frob M (net V) ≤ threshold M) := by
  obtain ⟨k, θ, Q, hk, hθ, hsum, hnet, hQ⟩ := critical_frame hL hp (half_ne_zero hS) hV
  rw [sum_rcp_half hp hS] at hnet hQ
  have hf := hV.1
  set F := frob M (net V)
  have hC := isCompactSVD_svd M
  have hd : ∀ i, 0 < F * θ i ^ (1 - 1 / 2 : ℝ) := fun i => mul_pos hf (Real.rpow_pos_of_pos (hθ i) _)
  obtain ⟨e, he⟩ := frame_index hC hd hQ
  have he' : (fun i => sval M (e i)) = fun i => F * θ i ^ (1 - 1 / 2 : ℝ) := funext he
  have hsq : F ^ 2 = ∑ i, sval M (e i) ^ 2 := by
    have h1 : ∀ i, sval M (e i) ^ 2 = F ^ 2 * θ i := fun i => by
      rw [he i, mul_pow, ← Real.rpow_natCast (θ i ^ _), ← Real.rpow_mul (hθ i).le]
      norm_num
    simp only [h1, ← Finset.mul_sum, hsum, mul_one]
  refine ⟨⟨k, e.trans Fin.valEmbedding, Q, hk, fun i => ?_, ?_, hsq, ?_⟩, ?_⟩
  · rw [hC.rank_eq]; exact (e i).2
  · change IsSingularFrame M (fun i => sval M (e i)) Q
    rw [he']; exact hQ
  · change _ = dec _ (fun i => sval M (e i)) _
    rw [he', hnet, ← dec_smul]
    norm_num
  · have hm := hC.sq_eq
    have hM0 : (0 : ℕ) < svdK M := (Nat.zero_le _).trans_lt (e ⟨0, hk⟩).2
    by_cases hall : ∀ j, j ∈ Finset.univ.map e
    · left
      have h7 : ∑ i, sval M (e i) ^ 2 = ∑ x : Fin (svdK M), sval M x ^ 2 := by
        rw [← Finset.eq_univ_iff_forall.2 hall, Finset.sum_map]
      rw [← hsq, ← hm] at h7
      exact (pow_left_inj₀ hf.le (schatten_nonneg _ _) two_ne_zero).1 h7
    · right
      push Not at hall
      obtain ⟨j, hj⟩ := hall
      have h4 : ∑ i, sval M (e i) ^ 2 = ∑ x ∈ Finset.univ.map e, sval M x ^ 2 := by rw [Finset.sum_map]
      have h5 : ∑ x ∈ Finset.univ.map e, sval M x ^ 2 + sval M j ^ 2 ≤ ∑ x : Fin (svdK M), sval M x ^ 2 := by
        rw [add_comm, ← Finset.sum_insert (f := fun x : Fin (svdK M) => sval M x ^ 2) hj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
      have h6 : sval M (M.rank - 1) ^ 2 ≤ sval M j ^ 2 := by
        rw [hC.rank_eq]
        exact pow_le_pow_left₀ (sval_nonneg _ _) (sval_antitone _ (by omega)) 2
      refine Real.le_sqrt_of_sq_le ?_
      rw [hsq, h4, hm]
      linarith

end SteepestDescentDeepLinearNetworksAttainsSpeed
