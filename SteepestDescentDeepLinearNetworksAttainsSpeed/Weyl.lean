/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.SVD

/-!
# Weyl's inequality

Each singular value moves by at most the Frobenius norm of a perturbation.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {m n : ℕ}

/-- Weyl's inequality in one direction, with the Frobenius norm on the right. The first `k + 1` singular
directions of `A`, with singular values at least `sval A k`, outnumber the first `k` of `B`. -/
theorem weyl_aux (A B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (hlt : sval B k < sval A k) :
    (sval A k - sval B k) ^ 2 ≤ frob (A - B) (A - B) := by
  obtain ⟨r, hr, U, V, hU, hV, hpos, hzero, hA⟩ := exists_svd A
  obtain ⟨r', hr', U', V', hU', hV', hpos', hzero', hB⟩ := exists_svd B
  have h : Coupled U V U' V' := ⟨hU, hV, hU', hV'⟩
  have hk : k < r := by
    by_contra hk
    linarith [hzero k (not_lt.1 hk), sval_nonneg B k]
  set α := sval A k
  set β := sval B k
  have hβ : 0 ≤ β := sval_nonneg B k
  set I : Finset (Fin r) := Finset.univ.filter fun i => (i : ℕ) ≤ k with hI
  set J : Finset (Fin r') := Finset.univ.filter fun j => (j : ℕ) < k with hJ
  have hIc : I.card = k + 1 := by
    have : I = Finset.univ.map (Fin.castLEEmb hk) := by
      ext i
      simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hi
        exact ⟨⟨i, by omega⟩, by ext; simp⟩
      · rintro ⟨j, rfl⟩
        have := j.2
        simp only [Fin.castLEEmb_apply, Fin.val_castLE]
        omega
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hJc : J.card ≤ k := by
    have : J.card ≤ (Finset.range k).card :=
      Finset.card_le_card_of_injOn (fun j => (j : ℕ))
        (fun j hj => by simpa [hJ] using hj) (fun i _ j _ hij => Fin.ext hij)
    simpa using this
  set w : Fin r → Fin r' → ℝ := fun i j => wpos U V U' V' i j + wneg U V U' V' i j with hw
  have w0 : ∀ i j, 0 ≤ w i j := fun i j => add_nonneg (wpos_nonneg i j) (wneg_nonneg i j)
  have hrow : ∀ i, 1 = ∑ j ∈ J, w i j + ∑ j ∈ Jᶜ, w i j + rowDefect U V U' V' i := by
    intro i
    rw [Finset.sum_add_sum_compl, rowDefect]
    ring
  have hcol : ∑ i ∈ I, ∑ j ∈ J, w i j ≤ k := by
    rw [Finset.sum_comm]
    calc ∑ j ∈ J, ∑ i ∈ I, w i j ≤ ∑ j ∈ J, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := h.colDefect_nonneg j
          have h2 : ∑ i ∈ I, w i j ≤ ∑ i, w i j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => w0 i j
          unfold colDefect at h1
          linarith
      _ ≤ k := by simpa using hJc
  have hmass : 1 ≤ ∑ i ∈ I, (∑ j ∈ Jᶜ, w i j + rowDefect U V U' V' i) := by
    have h1 : ∑ i ∈ I, (1 : ℝ) = ∑ i ∈ I, ∑ j ∈ J, w i j +
        ∑ i ∈ I, (∑ j ∈ Jᶜ, w i j + rowDefect U V U' V' i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← add_assoc]; exact hrow i
    rw [Finset.sum_const, hIc] at h1
    simp only [nsmul_eq_mul, mul_one] at h1
    push_cast at h1
    linarith
  have hAk : ∀ i ∈ I, α ≤ sval A i := fun i hi => sval_antitone A (by simpa [hI] using hi)
  have hBk : ∀ j ∈ Jᶜ, sval B j ≤ β := fun j hj => sval_antitone B (by simpa [hJ] using hj)
  have hd : ∀ i, 0 ≤ rowDefect U V U' V' i := h.rowDefect_nonneg
  have key : (α - β) ^ 2 * ∑ i ∈ I, (∑ j ∈ Jᶜ, w i j + rowDefect U V U' V' i) ≤ frob (A - B) (A - B) := by
    conv_rhs => rw [hA, hB]
    rw [h.frob_sub]
    have t3 : 0 ≤ ∑ j : Fin r', sval B j * sval B j * colDefect U V U' V' j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (mul_self_nonneg _) (h.colDefect_nonneg j)
    refine le_trans ?_ (le_add_of_nonneg_right t3)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    have p0 : ∀ (i : Fin r) (j : Fin r'), 0 ≤ (sval A i - sval B j) * (sval A i - sval B j) * wpos U V U' V' i j +
        (sval A i + sval B j) * (sval A i + sval B j) * wneg U V U' V' i j := fun i j =>
      add_nonneg (mul_nonneg (mul_self_nonneg _) (wpos_nonneg i j))
        (mul_nonneg (mul_self_nonneg _) (wneg_nonneg i j))
    refine le_trans (Finset.sum_le_sum fun i hi => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ =>
        add_nonneg (Finset.sum_nonneg fun j _ => p0 i j) (mul_nonneg (mul_self_nonneg _) (hd i)))
    have ai := hAk i hi
    rw [mul_add, Finset.mul_sum]
    refine add_le_add ?_ ?_
    · refine le_trans (Finset.sum_le_sum fun j hj => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Jᶜ) fun j _ _ => p0 i j)
      have bj := hBk j hj
      have bj0 := sval_nonneg B j
      rw [hw, mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (wpos_nonneg i j))
        (mul_le_mul_of_nonneg_right ?_ (wneg_nonneg i j)) <;> nlinarith
    · exact mul_le_mul_of_nonneg_right (by nlinarith) (hd i)
  refine le_trans ?_ key
  nlinarith [sq_nonneg (α - β)]

/-- Weyl's inequality for singular values, with the Frobenius norm on the right. -/
theorem weyl (A B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    |sval A k - sval B k| ≤ √(frob (A - B) (A - B)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  rcases lt_trichotomy (sval A k) (sval B k) with h | h | h
  · have := weyl_aux B A k h
    rw [← neg_sub A B, frob_neg_left, frob_neg_right, neg_neg] at this
    linarith [sq_nonneg (sval A k - sval B k), (by ring : (sval A k - sval B k) ^ 2 = (sval B k - sval A k) ^ 2)]
  · rw [h, sub_self]
    simpa using frob_self_nonneg (A - B)
  · exact weyl_aux A B k h

end SteepestDescentDeepLinearNetworksAttainsSpeed
