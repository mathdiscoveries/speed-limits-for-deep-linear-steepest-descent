/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Rescale
public import Mathlib.Combinatorics.Hall.Basic

/-!
# Frames of singular vectors

Matrices `Q_0, …, Q_L` with orthonormal columns, and the products and gradients of weights that are diagonal
in such frames, or that map the columns of each frame to multiples of the columns of the next one. The last
part finds such frames for the singular vectors of a target.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

section

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {k : ℕ}

/-- The matrices `Q_0, …, Q_L` have `k` orthonormal columns, and the columns of `Q_0` and `Q_L` are matching
right and left singular vectors of `M`: `M v_i = d_i u_i` and `Mᵀ u_i = d_i v_i` for the `i`-th column `v_i`
of `Q_0` and the `i`-th column `u_i` of `Q_L`. -/
def IsSingularFrame {k : ℕ} (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (d : Fin k → ℝ)
    (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) : Prop :=
  (∀ j, (Q j)ᵀ * Q j = 1) ∧ M * Q 0 = Q (Fin.last L) * Matrix.diagonal d ∧
    Mᵀ * Q (Fin.last L) = Q 0 * Matrix.diagonal d

/-- The product of the entries before the position `k`. -/
def ppre (z : Fin L → ℝ) (k : Fin (L + 1)) : ℝ := ∏ l : Fin L, if l.castSucc < k then z l else 1

/-- The product of the entries from the position `k` on. -/
def psuf (z : Fin L → ℝ) (k : Fin (L + 1)) : ℝ := ∏ l : Fin L, if k ≤ l.castSucc then z l else 1

theorem ppre_zero (z : Fin L → ℝ) : ppre z 0 = 1 := by simp [ppre]

theorem psuf_last (z : Fin L → ℝ) : psuf z (Fin.last L) = 1 :=
  Finset.prod_eq_one fun l _ => ite_eq_right (not_le.2 (Fin.castSucc_lt_last l))

theorem ppre_last (z : Fin L → ℝ) : ppre z (Fin.last L) = ∏ l, z l :=
  Finset.prod_congr rfl fun l _ => ite_eq_left (Fin.castSucc_lt_last l)

theorem ppre_mul_psuf (z : Fin L → ℝ) (k : Fin (L + 1)) : ppre z k * psuf z k = ∏ l, z l := by
  rw [ppre, psuf, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases h1 : l.castSucc < k
  · rw [ite_eq_left h1, ite_eq_right (not_le.2 h1), mul_one]
  · rw [ite_eq_right h1, ite_eq_left (not_lt.1 h1), one_mul]

theorem ppre_succ (z : Fin L → ℝ) (l : Fin L) : ppre z l.succ = z l * ppre z l.castSucc := by
  rw [ppre, ppre, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l),
    ← Finset.mul_prod_erase (f := fun j : Fin L => if j.castSucc < l.castSucc then z j else 1)
      Finset.univ (h := Finset.mem_univ l)]
  rw [ite_eq_left Fin.castSucc_lt_succ, ite_eq_right (lt_irrefl _), one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have h1 : (j : ℕ) ≠ l := fun e => Finset.ne_of_mem_erase hj (Fin.ext e)
  have h2 : j.castSucc < l.succ ↔ j.castSucc < l.castSucc := by
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
  simp only [h2]

theorem psuf_castSucc (z : Fin L → ℝ) (l : Fin L) : psuf z l.castSucc = psuf z l.succ * z l := by
  rw [psuf, psuf, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l),
    ← Finset.mul_prod_erase (f := fun j : Fin L => if l.succ ≤ j.castSucc then z j else 1)
      Finset.univ (h := Finset.mem_univ l)]
  rw [ite_eq_left le_rfl, ite_eq_right (not_le.2 Fin.castSucc_lt_succ), one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have h1 : (j : ℕ) ≠ l := fun e => Finset.ne_of_mem_erase hj (Fin.ext e)
  have h2 : l.castSucc ≤ j.castSucc ↔ l.succ ≤ j.castSucc := by
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
  simp only [h2]

theorem ppre_mul_psuf_succ (z : Fin L → ℝ) (l : Fin L) :
    ppre z l.castSucc * psuf z l.succ = ∏ j ∈ Finset.univ.erase l, z j := by
  rw [ppre, psuf, ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l),
    ite_eq_right (lt_irrefl _), ite_eq_right (not_le.2 Fin.castSucc_lt_succ), one_mul, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  have h1 : (j : ℕ) ≠ l := fun e => Finset.ne_of_mem_erase hj (Fin.ext e)
  by_cases h2 : j.castSucc < l.castSucc
  · have h3 : ¬ l.succ ≤ j.castSucc := by
      simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h2 ⊢; omega
    rw [ite_eq_left h2, ite_eq_right h3, mul_one]
  · have h3 : l.succ ≤ j.castSucc := by
      simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h2 ⊢; omega
    rw [ite_eq_right h2, ite_eq_left h3, one_mul]

variable {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ}

theorem lay_diagLayers (w : Fin L → Fin k → ℝ) (l : Fin L) :
    lay (diagLayers Q w) l = dec (Q l.succ) (w l) (Q l.castSucc) := rfl

theorem dec_mul_frame {m n : ℕ} {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hB : Bᵀ * B = 1)
    (a : Fin k → ℝ) : dec A a B * B = A * Matrix.diagonal a := by
  rw [dec, Matrix.mul_assoc, hB, Matrix.mul_one]

theorem dec_mul_dec {m n l : ℕ} {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ}
    {C : Matrix (Fin l) (Fin k) ℝ} (hB : Bᵀ * B = 1) (a b : Fin k → ℝ) :
    dec A a B * dec B b C = dec A (fun i => a i * b i) C := by
  rw [dec, dec, dec, ← Matrix.diagonal_mul_diagonal]
  calc _ = A * Matrix.diagonal a * (Bᵀ * B) * Matrix.diagonal b * Cᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hB, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem pre_diag_mul (hQ : ∀ j, (Q j)ᵀ * Q j = 1) (w : Fin L → Fin k → ℝ) (j : Fin (L + 1)) :
    pre (diagLayers Q w) j * Q 0 = Q j * Matrix.diagonal fun i => ppre (fun l => w l i) j := by
  induction j using Fin.induction with
  | zero => simp [pre_zero, ppre_zero]
  | succ l ih =>
    rw [pre_succ, Matrix.mul_assoc, ih, lay_diagLayers, ← Matrix.mul_assoc, dec_mul_frame (hQ _),
      Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    simp only [ppre_succ]

theorem suf_diag_mul (hQ : ∀ j, (Q j)ᵀ * Q j = 1) (w : Fin L → Fin k → ℝ) (j : Fin (L + 1)) :
    (Q (Fin.last L))ᵀ * suf (diagLayers Q w) j =
      (Matrix.diagonal fun i => psuf (fun l => w l i) j) * (Q j)ᵀ := by
  induction j using Fin.reverseInduction with
  | last => simp [suf_last, psuf_last]
  | cast l ih =>
    rw [suf_castSucc, ← Matrix.mul_assoc, ih, lay_diagLayers, dec, Matrix.mul_assoc, ← Matrix.mul_assoc (Q l.succ)ᵀ,
      ← Matrix.mul_assoc (Q l.succ)ᵀ, hQ, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    simp only [psuf_castSucc]

theorem pre_diag (hQ : ∀ j, (Q j)ᵀ * Q j = 1) (w : Fin L → Fin k → ℝ) (l : Fin L) :
    pre (diagLayers Q w) l.succ = dec (Q l.succ) (fun i => ppre (fun l => w l i) l.succ) (Q 0) := by
  have key : ∀ n (hn : n < L), pre (diagLayers Q w) (⟨n, hn⟩ : Fin L).succ =
      dec (Q (⟨n, hn⟩ : Fin L).succ) (fun i => ppre (fun l => w l i) (⟨n, hn⟩ : Fin L).succ) (Q 0) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have e : ∀ j : Fin (L + 1), j = 0 → ∀ (m : ℕ) (A : Matrix (Fin m) (Fin k) ℝ) (a : Fin k → ℝ),
          dec A a (Q j) * pre (diagLayers Q w) j = dec A a (Q 0) := by
        rintro _ rfl m A a
        exact Matrix.mul_one _
      rw [pre_succ, lay_diagLayers, e (⟨0, hn⟩ : Fin L).castSucc rfl]
      congr 1
      ext i
      have e2 : ppre (fun l => w l i) (⟨0, hn⟩ : Fin L).castSucc = 1 := ppre_zero _
      rw [ppre_succ, e2, mul_one]
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 : (⟨n, by omega⟩ : Fin L).succ = (⟨n + 1, hn⟩ : Fin L).castSucc := rfl
      rw [h2] at h1
      rw [pre_succ, h1, lay_diagLayers, dec_mul_dec (hQ _)]
      simp only [ppre_succ]
  exact key l l.2

theorem net_diag (hL : 0 < L) (hQ : ∀ j, (Q j)ᵀ * Q j = 1) (w : Fin L → Fin k → ℝ) :
    net (diagLayers Q w) = dec (Q (Fin.last L)) (fun i => ∏ l, w l i) (Q 0) := by
  have h1 := pre_diag hQ w ⟨L - 1, by omega⟩
  have h2 : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := Fin.ext (by simp; omega)
  rw [h2] at h1
  rw [net_eq_pre, h1]
  simp only [ppre_last]

/-- The formula (3.1) of the written proof, for a residual `R` with matching singular vectors. -/
theorem grad_diag (hL : 2 ≤ L) (hQ : ∀ j, (Q j)ᵀ * Q j = 1) {R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {d : Fin k → ℝ} (h1 : R * Q 0 = Q (Fin.last L) * Matrix.diagonal d)
    (h2 : Rᵀ * Q (Fin.last L) = Q 0 * Matrix.diagonal d) (w : Fin L → Fin k → ℝ) (l : Fin L) :
    grad R (diagLayers Q w) l =
      dec (Q l.succ) (fun i => d i * ∏ j ∈ Finset.univ.erase l, w j i) (Q l.castSucc) := by
  have hs := congrArg Matrix.transpose (suf_diag_mul hQ w l.succ)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
    Matrix.diagonal_transpose] at hs
  have hp := congrArg Matrix.transpose (pre_diag_mul hQ w l.castSucc)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose] at hp
  have fin : ∀ a b c : Fin k → ℝ, (∀ i, a i * b i * c i = d i * ∏ j ∈ Finset.univ.erase l, w j i) →
      Q l.succ * Matrix.diagonal a * (Matrix.diagonal b * (Matrix.diagonal c * (Q l.castSucc)ᵀ)) =
        dec (Q l.succ) (fun i => d i * ∏ j ∈ Finset.univ.erase l, w j i) (Q l.castSucc) := by
    intro a b c habc
    rw [dec, ← Matrix.mul_assoc (Matrix.diagonal b), Matrix.diagonal_mul_diagonal, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal a), Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]
    simp only [← mul_assoc, habc]
  rcases Nat.eq_zero_or_pos (l : ℕ) with h0 | h0
  · -- the first layer is not the last one
    obtain ⟨l', hl'⟩ : ∃ l' : Fin L, l.succ = l'.castSucc := ⟨⟨l + 1, by omega⟩, rfl⟩
    have hl0 : l.castSucc = 0 := Fin.ext h0
    have hsuf : suf (diagLayers Q w) l.succ =
        dec (Q (Fin.last L)) (fun i => psuf (fun j => w j i) l.succ) (Q l.succ) := by
      have key : ∀ n (hn : n < L), suf (diagLayers Q w) (⟨L - 1 - n, by omega⟩ : Fin L).castSucc =
          dec (Q (Fin.last L)) (fun i => psuf (fun j => w j i) (⟨L - 1 - n, by omega⟩ : Fin L).castSucc)
            (Q (⟨L - 1 - n, by omega⟩ : Fin L).castSucc) := by
        intro n
        induction n with
        | zero =>
          intro hn
          have e : ∀ j : Fin (L + 1), j = Fin.last L → ∀ (m : ℕ) (A : Matrix (Fin m) (Fin k) ℝ) (a : Fin k → ℝ),
              suf (diagLayers Q w) j * dec (Q j) a A = dec (Q (Fin.last L)) a A := by
            rintro _ rfl m A a
            rw [suf_last, Matrix.one_mul]
          have hlast : (⟨L - 1 - 0, by omega⟩ : Fin L).succ = Fin.last L := Fin.ext (by simp; omega)
          rw [suf_castSucc, lay_diagLayers, e _ hlast]
          congr 1
          ext i
          rw [psuf_castSucc, hlast, psuf_last, one_mul]
        | succ n ih =>
          intro hn
          have h3 := ih (by omega)
          have h4 : (⟨L - 1 - (n + 1), by omega⟩ : Fin L).succ = (⟨L - 1 - n, by omega⟩ : Fin L).castSucc :=
            Fin.ext (by simp; omega)
          rw [← h4] at h3
          rw [suf_castSucc, h3, lay_diagLayers, dec_mul_dec (hQ _)]
          simp only [psuf_castSucc]
      have h5 := key (L - 1 - l') (by omega)
      have h6 : (⟨L - 1 - (L - 1 - l'), by omega⟩ : Fin L) = l' := Fin.ext (by simp; omega)
      rw [h6, ← hl'] at h5
      exact h5
    have hprod : ∀ i, d i * ∏ j ∈ Finset.univ.erase l, w j i = psuf (fun j => w j i) l.succ * d i := by
      intro i
      have h3 := ppre_mul_psuf_succ (fun j => w j i) l
      rw [hl0, ppre_zero, one_mul] at h3
      rw [← h3, mul_comm]
    have e : ∀ j : Fin (L + 1), j = 0 → ∀ (m : ℕ) (X : Matrix (Fin m) (Fin (h 0)) ℝ) (A : Matrix (Fin m) (Fin k) ℝ)
        (a : Fin k → ℝ), X = dec A a (Q 0) → X * (pre (diagLayers Q w) j)ᵀ = dec A a (Q j) := by
      rintro _ rfl m X A a rfl
      rw [pre_zero, Matrix.transpose_one, Matrix.mul_one]
    rw [grad]
    refine e _ hl0 _ _ _ _ ?_
    rw [hsuf, dec_transpose, dec, Matrix.mul_assoc]
    have h3 := congrArg Matrix.transpose h2
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose] at h3
    rw [h3, dec, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal d),
      Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]
    simp only [hprod]
  · obtain ⟨l', hl'⟩ : ∃ l' : Fin L, l.castSucc = l'.succ := ⟨⟨l - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    have hpre : pre (diagLayers Q w) l.castSucc =
        dec (Q l.castSucc) (fun i => ppre (fun j => w j i) l.castSucc) (Q 0) := by
      have h3 := pre_diag hQ w l'
      rwa [← hl'] at h3
    rw [grad, hpre, dec_transpose, dec, Matrix.mul_assoc, ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, h1,
      Matrix.mul_assoc (Q (Fin.last L)), Matrix.mul_assoc (Q (Fin.last L)), ← Matrix.mul_assoc, hs, Matrix.mul_assoc (Matrix.diagonal d)]
    refine fin _ _ _ fun i => ?_
    rw [← ppre_mul_psuf_succ (fun j => w j i) l]; ring

theorem frob_dec_frame {R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {d : Fin k → ℝ}
    (hQ : (Q 0)ᵀ * Q 0 = 1) (h2 : Rᵀ * Q (Fin.last L) = Q 0 * Matrix.diagonal d) (a : Fin k → ℝ) :
    frob R (dec (Q (Fin.last L)) a (Q 0)) = ∑ i, d i * a i := by
  rw [frob, dec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.mul_assoc (Q 0), Matrix.diagonal_mul_diagonal,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul, Matrix.trace_diagonal]

theorem frob_net_diag (hL : 0 < L) (hQ : ∀ j, (Q j)ᵀ * Q j = 1) {R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {d : Fin k → ℝ} (h2 : Rᵀ * Q (Fin.last L) = Q 0 * Matrix.diagonal d) (w : Fin L → Fin k → ℝ) :
    frob R (net (diagLayers Q w)) = ∑ i, d i * ∏ l, w l i := by
  rw [net_diag hL hQ, frob_dec_frame (hQ 0) h2]

/-- Lets the results on frames of singular vectors apply to `M - P`. -/
theorem frame_sub (hQ : ∀ j, (Q j)ᵀ * Q j = 1) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} {d : Fin k → ℝ}
    (h1 : M * Q 0 = Q (Fin.last L) * Matrix.diagonal d)
    (h2 : Mᵀ * Q (Fin.last L) = Q 0 * Matrix.diagonal d) (c : ℝ) (a : Fin k → ℝ) :
    (M - c • dec (Q (Fin.last L)) a (Q 0)) * Q 0 =
        Q (Fin.last L) * Matrix.diagonal (fun i => d i - c * a i) ∧
      (M - c • dec (Q (Fin.last L)) a (Q 0))ᵀ * Q (Fin.last L) =
        Q 0 * Matrix.diagonal (fun i => d i - c * a i) := by
  have e : Matrix.diagonal (fun i => d i - c * a i) = Matrix.diagonal d - c • Matrix.diagonal a := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  constructor
  · rw [Matrix.sub_mul, h1, Matrix.smul_mul, dec_mul_frame (hQ 0), e, Matrix.mul_sub, Matrix.mul_smul]
  · rw [Matrix.transpose_sub, Matrix.transpose_smul, dec_transpose, Matrix.sub_mul, h2, Matrix.smul_mul,
      dec_mul_frame (hQ _), e, Matrix.mul_sub, Matrix.mul_smul]

/-! ## Weights that act on a frame by scalars -/

/-- Every layer `l` maps the columns of `Q_l` to the multiples by `w_l` of the columns of `Q_{l+1}`, and its
transpose maps the columns of `Q_{l+1}` to the same multiples of the columns of `Q_l`. This is (1.1) of the
written proof. The layer may be nonzero on the vectors orthogonal to the frame. -/
def ActsOn (W : Layers h) (Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ) (w : Fin L → Fin k → ℝ) : Prop :=
  ∀ l, lay W l * Q l.castSucc = Q l.succ * Matrix.diagonal (w l) ∧
    (lay W l)ᵀ * Q l.succ = Q l.castSucc * Matrix.diagonal (w l)

variable {W : Layers h} {w : Fin L → Fin k → ℝ}

theorem ActsOn.pre_mul (hW : ActsOn W Q w) (j : Fin (L + 1)) :
    pre W j * Q 0 = Q j * Matrix.diagonal fun i => ppre (fun l => w l i) j := by
  induction j using Fin.induction with
  | zero => simp [pre_zero, ppre_zero]
  | succ l ih =>
    rw [pre_succ, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, (hW l).1, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    simp only [ppre_succ]

theorem ActsOn.pre_transpose_mul (hW : ActsOn W Q w) (j : Fin (L + 1)) :
    (pre W j)ᵀ * Q j = Q 0 * Matrix.diagonal fun i => ppre (fun l => w l i) j := by
  induction j using Fin.induction with
  | zero => simp [pre_zero, ppre_zero]
  | succ l ih =>
    rw [pre_succ, Matrix.transpose_mul, Matrix.mul_assoc, (hW l).2, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal]
    simp only [ppre_succ, mul_comm]

theorem ActsOn.suf_mul (hW : ActsOn W Q w) (j : Fin (L + 1)) :
    suf W j * Q j = Q (Fin.last L) * Matrix.diagonal fun i => psuf (fun l => w l i) j := by
  induction j using Fin.reverseInduction with
  | last => simp [suf_last, psuf_last]
  | cast l ih =>
    rw [suf_castSucc, Matrix.mul_assoc, (hW l).1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal]
    simp only [psuf_castSucc]

theorem ActsOn.suf_transpose_mul (hW : ActsOn W Q w) (j : Fin (L + 1)) :
    (suf W j)ᵀ * Q (Fin.last L) = Q j * Matrix.diagonal fun i => psuf (fun l => w l i) j := by
  induction j using Fin.reverseInduction with
  | last => simp [suf_last, psuf_last]
  | cast l ih =>
    rw [suf_castSucc, Matrix.transpose_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, (hW l).2, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal]
    simp only [psuf_castSucc, mul_comm]

/-- One layer that vanishes orthogonally to the frame makes the whole product diagonal in it. -/
theorem ActsOn.net_eq (hW : ActsOn W Q w) {l : Fin L} (hl : lay W l = dec (Q l.succ) (w l) (Q l.castSucc)) :
    net W = dec (Q (Fin.last L)) (fun i => ∏ l, w l i) (Q 0) := by
  have h1 := congrArg Matrix.transpose (hW.pre_transpose_mul l.castSucc)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose] at h1
  rw [← suf_mul_pre W l.succ, pre_succ, hl, dec, Matrix.mul_assoc (Q l.succ * _), h1, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW.suf_mul, Matrix.mul_assoc (Q (Fin.last L)), Matrix.diagonal_mul_diagonal,
    Matrix.mul_assoc (Q (Fin.last L)), Matrix.diagonal_mul_diagonal, dec]
  congr 3
  ext i
  rw [← ppre_mul_psuf (fun l => w l i) l.succ, ppre_succ]; ring

/-- The formula (3.1) of the written proof for weights that act on a frame, with a residual that vanishes
orthogonally to the frame. -/
theorem ActsOn.grad_eq (hW : ActsOn W Q w) (d : Fin k → ℝ) (l : Fin L) :
    grad (dec (Q (Fin.last L)) d (Q 0)) W l =
      dec (Q l.succ) (fun i => d i * ∏ j ∈ Finset.univ.erase l, w j i) (Q l.castSucc) := by
  have h1 := congrArg Matrix.transpose (hW.pre_mul l.castSucc)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose] at h1
  rw [grad, dec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW.suf_transpose_mul, Matrix.mul_assoc _ (Q 0)ᵀ, h1,
    Matrix.mul_assoc (Q l.succ), Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc, Matrix.mul_assoc (Q l.succ),
    Matrix.diagonal_mul_diagonal, dec]
  congr 3
  ext i
  rw [← ppre_mul_psuf_succ (fun j => w j i) l]; ring

theorem actsOn_diagLayers (hQ : ∀ j, (Q j)ᵀ * Q j = 1) (w : Fin L → Fin k → ℝ) : ActsOn (diagLayers Q w) Q w :=
  fun l => ⟨dec_mul_frame (hQ _) _, by rw [lay_diagLayers, dec_transpose, dec_mul_frame (hQ _)]⟩

end

section

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {k r : ℕ}

theorem IsCompactSVD.sval_eq {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hM : IsCompactSVD M U s V) (i : ℕ) :
    sval M i = if h : i < r then s ⟨i, h⟩ else 0 := by
  have h1 := hM.2.2.2.2
  change M = dec U s V at h1
  rw [h1]
  exact sval_dec hM.1 hM.2.1 (fun i => (hM.2.2.2.1 i).le) hM.2.2.1 i

theorem rank_dec {m n : ℕ} {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (hV : Vᵀ * V = 1) {a : Fin r → ℝ} (ha : ∀ i, a i ≠ 0) : (dec U a V).rank = r := by
  refine le_antisymm ?_ ?_
  · rw [dec, Matrix.mul_assoc]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))
  · have h1 : Uᵀ * dec U a V * V = Matrix.diagonal a := by
      rw [Matrix.mul_assoc, dec_mul_frame hV, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    have h2 : (Matrix.diagonal a).rank = r := by
      rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 _), Fintype.card_fin]
      rw [Matrix.det_diagonal]
      exact (Finset.prod_ne_zero_iff.2 fun i _ => ha i).isUnit
    calc r = (Matrix.diagonal a).rank := h2.symm
      _ = (Uᵀ * dec U a V * V).rank := by rw [h1]
      _ ≤ (Uᵀ * dec U a V).rank := Matrix.rank_mul_le_left _ _
      _ ≤ _ := Matrix.rank_mul_le_right _ _

theorem IsCompactSVD.rank_eq {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hM : IsCompactSVD M U s V) : M.rank = r := by
  rw [show M = dec U s V from hM.2.2.2.2]
  exact rank_dec hM.1 hM.2.1 fun i => (hM.2.2.2.1 i).ne'

/-- The choice of the vectors `f^l_i` in Section 3 of the written proof. -/
theorem exists_singular_frame (hL : 0 < L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) (e : Fin k ↪ Fin r) (hk : ∀ j, k ≤ h j) :
    ∃ Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ, IsSingularFrame M (fun i => s (e i)) Q ∧
      Q 0 = V.submatrix id e ∧ Q (Fin.last L) = U.submatrix id e := by
  obtain ⟨hU, hV, -, -, hMe⟩ := hM
  have hsub : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin r) ℝ), Aᵀ * A = 1 →
      (A.submatrix id e)ᵀ * A.submatrix id e = 1 := by
    intro m A hA
    ext i j
    have := congrFun (congrFun hA (e i)) (e j)
    rw [Matrix.mul_apply] at this ⊢
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    simp
  let Q₀ : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ := fun j =>
    (1 : Matrix (Fin (h j)) (Fin (h j)) ℝ).submatrix id (Fin.castLE (hk j))
  let Q := Function.update (Function.update Q₀ 0 (V.submatrix id e)) (Fin.last L) (U.submatrix id e)
  have h0 : (0 : Fin (L + 1)) ≠ Fin.last L := fun h0 => by
    have := congrArg Fin.val h0; simp at this; omega
  have hQ0 : Q 0 = V.submatrix id e := by
    simp only [Q]; rw [Function.update_of_ne h0, Function.update_self]
  have hQL : Q (Fin.last L) = U.submatrix id e := by simp only [Q]; rw [Function.update_self]
  refine ⟨Q, ⟨fun j => ?_, ?_, ?_⟩, hQ0, hQL⟩
  · by_cases hj : j = Fin.last L
    · subst hj; rw [hQL]; exact hsub U hU
    by_cases hj0 : j = 0
    · subst hj0; rw [hQ0]; exact hsub V hV
    have : Q j = Q₀ j := by simp only [Q]; rw [Function.update_of_ne hj, Function.update_of_ne hj0]
    rw [this]
    ext a b
    rw [Matrix.mul_apply]
    simp only [Q₀, Matrix.transpose_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
    simp [eq_comm]
  · rw [hQ0, hQL]
    have h1 : M * V = U * Matrix.diagonal s := by
      rw [hMe, Matrix.mul_assoc, hV, Matrix.mul_one]
    ext a b
    have := congrFun (congrFun h1 a) (e b)
    rw [Matrix.mul_diagonal, Matrix.mul_apply] at this
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    exact this
  · rw [hQ0, hQL]
    have h1 : Mᵀ * U = V * Matrix.diagonal s := by
      have : Mᵀ = dec V s U := by rw [hMe]; exact dec_transpose U s V
      rw [this, dec_mul_frame hU]
    ext a b
    have := congrFun (congrFun h1 a) (e b)
    rw [Matrix.mul_diagonal, Matrix.mul_apply] at this
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    exact this

theorem frob_self_eq_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : frob A A = schatten 2 A ^ 2 := by
  rw [schatten_two, Real.sq_sqrt (frob_self_nonneg A)]

theorem IsCompactSVD.sq_eq {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hM : IsCompactSVD M U s V) : schatten 2 M ^ 2 = ∑ i, s i ^ 2 := by
  rw [← frob_self_eq_sq, show M = dec U s V from hM.2.2.2.2, frob_dec_same hM.1 hM.2.1]
  simp only [sq]

theorem IsCompactSVD.ne_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin r) ℝ} {s : Fin r → ℝ}
    {V : Matrix (Fin n) (Fin r) ℝ} (hM : IsCompactSVD M U s V) (hr : 0 < r) : M ≠ 0 := by
  intro h0
  have := hM.sval_eq 0
  rw [h0, sval_zero_matrix, dite_eq_left hr] at this
  exact (hM.2.2.2.1 ⟨0, hr⟩).ne this

theorem isCompactSVD_svd {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsCompactSVD M (svdU M) (fun i : Fin (svdK M) => sval M i) (svdV M) :=
  ⟨svdU_orth M, svdV_orth M, fun _ _ hij => sval_antitone M hij, fun i => svdK_pos M i.2, (svd_eq M).symm⟩

theorem svdK_pos_of_ne {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) : 0 < svdK M := by
  by_contra h0
  exact hM (eq_zero_of_sval (svdK_zero M (by omega)))

theorem diag_mul_inv {a : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    Matrix.diagonal a * Matrix.diagonal (fun i => (a i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  simp [fun i => mul_inv_cancel₀ (ha i).ne']

/-- The polar decomposition step in the proof of Lemma 4. -/
theorem exists_next_frame {m n : ℕ} {X : Matrix (Fin n) (Fin k) ℝ} (hX : Xᵀ * X = 1) {σ : Fin k → ℝ}
    (hσ : ∀ i, 0 < σ i) {V : Matrix (Fin m) (Fin n) ℝ} (hV : Vᵀ * V = dec X (fun i => σ i ^ 2) X) :
    ∃ Y : Matrix (Fin m) (Fin k) ℝ, Yᵀ * Y = 1 ∧ V = dec Y σ X := by
  set D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i => (σ i)⁻¹ with hD
  have hDt : Dᵀ = D := Matrix.diagonal_transpose _
  refine ⟨V * X * D, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, hDt]
    calc D * (Xᵀ * Vᵀ) * (V * X * D) = D * (Xᵀ * (Vᵀ * V) * X) * D := by simp only [Matrix.mul_assoc]
      _ = D * Matrix.diagonal (fun i => σ i ^ 2) * D := by
          rw [hV, dec]
          congr 2
          calc Xᵀ * (X * Matrix.diagonal (fun i => σ i ^ 2) * Xᵀ) * X =
                (Xᵀ * X) * Matrix.diagonal (fun i => σ i ^ 2) * (Xᵀ * X) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hX, Matrix.one_mul, Matrix.mul_one]
      _ = 1 := by
          rw [hD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1
          ext i
          have := (hσ i).ne'
          field_simp
  · set Z := V - V * X * Xᵀ with hZ
    have h1 : Zᵀ * Z = 0 := by
      have h2 : V * X * Xᵀ = V * (X * Xᵀ) := Matrix.mul_assoc _ _ _
      have h3 : Z = V * (1 - X * Xᵀ) := by rw [Matrix.mul_sub, Matrix.mul_one, hZ, h2]
      have h4 : (Vᵀ * V) * (1 - X * Xᵀ) = 0 := by
        rw [hV, dec, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc _ Xᵀ, ← Matrix.mul_assoc Xᵀ, hX,
          Matrix.one_mul, sub_self]
      rw [h3, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, h4, Matrix.mul_zero]
    have h2 : Z = 0 := frob_self_eq_zero.1 (by rw [frob, h1, Matrix.trace_zero])
    have h3 : dec (V * X * D) σ X = V * X * Xᵀ := by
      rw [dec, Matrix.mul_assoc _ D, hD, Matrix.diagonal_mul_diagonal]
      simp [fun i => inv_mul_cancel₀ (hσ i).ne']
    rw [h3]
    exact (sub_eq_zero.1 h2)

/-- Matches the entries in Lemma 4 with singular values of the target. The choice of the indices uses
Hall's marriage theorem. -/
theorem frame_index {r : ℕ} {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    {U : Matrix (Fin (h (Fin.last L))) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin (h 0)) (Fin r) ℝ}
    (hM : IsCompactSVD M U s V) {d : Fin k → ℝ} (hd : ∀ i, 0 < d i)
    {Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin k) ℝ} (hQ : IsSingularFrame M d Q) :
    ∃ e : Fin k ↪ Fin r, ∀ i, s (e i) = d i := by
  classical
  obtain ⟨hU, hV, hs, hpos, hMe⟩ := hM
  obtain ⟨hQ0, hQ1, hQ2⟩ := hQ
  have hMd : M = dec U s V := hMe
  set C : Matrix (Fin r) (Fin k) ℝ := Vᵀ * Q 0 with hC
  have h1 : V * Matrix.diagonal (fun i => s i ^ 2) * C = Q 0 * Matrix.diagonal (fun i => d i ^ 2) := by
    have h2 : Mᵀ * (M * Q 0) = Q 0 * Matrix.diagonal (fun i => d i ^ 2) := by
      rw [hQ1, ← Matrix.mul_assoc, hQ2, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      simp only [sq]
    rw [← h2, ← Matrix.mul_assoc Mᵀ, hMd, dec_transpose, dec_mul_dec hU, dec, hC]
    simp only [Matrix.mul_assoc, sq]
  have h2 : Matrix.diagonal (fun i => s i ^ 2) * C = C * Matrix.diagonal (fun i => d i ^ 2) := by
    have h3 := congrArg (fun Z => Vᵀ * Z) h1
    simp only [← Matrix.mul_assoc] at h3
    rwa [hV, Matrix.one_mul] at h3
  have hent : ∀ a i, C a i ≠ 0 → s a = d i := by
    intro a i hne
    have h3 := congrFun (congrFun h2 a) i
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at h3
    exact (pow_left_inj₀ (hpos a).le (hd i).le two_ne_zero).1 (mul_left_cancel₀ hne h3)
  have hrange : V * C = Q 0 := by
    have h3 : Q 0 = V * (Matrix.diagonal (fun i => s i ^ 2) * C * Matrix.diagonal (fun i => (d i ^ 2)⁻¹)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, diag_mul_inv fun i => pow_pos (hd i) 2,
        Matrix.mul_one]
    calc V * C = V * (Vᵀ * Q 0) := rfl
      _ = V * (Vᵀ * (V * (Matrix.diagonal (fun i => s i ^ 2) * C * Matrix.diagonal (fun i => (d i ^ 2)⁻¹)))) := by
          rw [← h3]
      _ = _ := by rw [← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul, ← h3]
  have hrow : ∀ a, ∑ i, C a i ^ 2 ≤ 1 := fun a => overlap_row hV (hQ0 0) a
  clear_value C
  have hCC : Cᵀ * C = 1 := by
    calc Cᵀ * C = Cᵀ * (Vᵀ * V) * C := by rw [hV, Matrix.mul_one]
      _ = (V * C)ᵀ * (V * C) := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc Cᵀ (Vᵀ * V) C, Matrix.mul_assoc Vᵀ V C,
            Matrix.mul_assoc Cᵀ Vᵀ (V * C)]
      _ = _ := by rw [hrange, hQ0]
  have hcol : ∀ i, ∑ a, C a i ^ 2 = 1 := by
    intro i
    have := congrFun (congrFun hCC i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.transpose_apply, sq]
  set t : Fin k → Finset (Fin r) := fun i => Finset.univ.filter fun a => C a i ≠ 0 with ht
  obtain ⟨e, he, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 fun A => by
    have h3 : (A.card : ℝ) ≤ ((A.biUnion t).card : ℝ) := by
      calc (A.card : ℝ) = ∑ i ∈ A, ∑ a, C a i ^ 2 := by simp [hcol]
        _ = ∑ i ∈ A, ∑ a ∈ A.biUnion t, C a i ^ 2 := by
            refine Finset.sum_congr rfl fun i hi => (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_).symm
            by_contra hne
            exact ha (Finset.mem_biUnion.2 ⟨i, hi, by
              rw [ht, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, fun h0 => hne (by rw [h0]; ring)⟩⟩)
        _ = ∑ a ∈ A.biUnion t, ∑ i ∈ A, C a i ^ 2 := Finset.sum_comm
        _ ≤ ∑ a ∈ A.biUnion t, (1 : ℝ) := Finset.sum_le_sum fun a _ =>
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ => sq_nonneg _).trans (hrow a)
        _ = _ := by simp
    exact_mod_cast h3
  refine ⟨⟨e, he⟩, fun i => hent _ _ ?_⟩
  exact (Finset.mem_filter.1 (hmem i)).2

end

end SteepestDescentDeepLinearNetworksAttainsSpeed
