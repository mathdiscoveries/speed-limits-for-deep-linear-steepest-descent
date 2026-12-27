/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Horn
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Chain
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Weyl
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Products in Schatten classes

The inequality of Lemma 3 of the written proof, and the values of the singular values in its case of
equality. For exponents `0 < p_l ≤ ∞` with `S = ∑ 1/p_l`, the Schatten quasi-norm with exponent `1/S` of a
product of matrices is at most the product of their Schatten norms with the exponents `p_l`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

/-- The Abel summation step in the proof of Lemma 3, with the discussion of equality. -/
theorem sum_rpow_le_of_prod_le {x y : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxa : Antitone x)
    (n : ℕ) (hxy : ∀ k ≤ n, ∏ i ∈ Finset.range k, x i ≤ ∏ i ∈ Finset.range k, y i) {c : ℝ} (hc : 0 < c) :
    ∑ i ∈ Finset.range n, x i ^ c ≤ ∑ i ∈ Finset.range n, y i ^ c ∧
      (∑ i ∈ Finset.range n, x i ^ c = ∑ i ∈ Finset.range n, y i ^ c → ∀ i < n, x i = y i) := by
  -- the positive terms of `x` are the first `m` ones
  obtain ⟨m, hmn, hpos, hzero⟩ : ∃ m ≤ n, (∀ i < m, 0 < x i) ∧ ∀ i, m ≤ i → i < n → x i = 0 := by
    induction n with
    | zero => exact ⟨0, le_rfl, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨m, h1, h2, h3⟩ := ih fun k hk => hxy k (hk.trans (Nat.le_succ n))
      by_cases hn : 0 < x n
      · exact ⟨n + 1, le_rfl, fun i hi => hn.trans_le (hxa (Nat.lt_succ_iff.1 hi)), fun i h h' => by omega⟩
      · refine ⟨m, h1.trans (Nat.le_succ n), h2, fun i hi hi' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
        · exact h3 i hi h
        · rw [h]; exact le_antisymm (not_lt.1 hn) (hx n)
  have hypos : ∀ i < m, 0 < y i := by
    intro i hi
    have h1 : 0 < ∏ i ∈ Finset.range m, y i :=
      (Finset.prod_pos fun i hi => hpos i (Finset.mem_range.1 hi)).trans_le (hxy m hmn)
    refine lt_of_le_of_ne (hy i) fun h => ?_
    rw [Finset.prod_eq_zero (Finset.mem_range.2 hi) h.symm] at h1
    exact lt_irrefl _ h1
  set d : ℕ → ℝ := fun i => Real.log (y i) - Real.log (x i) with hd
  have hD : ∀ k ≤ m, 0 ≤ ∑ i ∈ Finset.range k, d i := by
    intro k hk
    have hxk : ∀ i ∈ Finset.range k, x i ≠ 0 := fun i hi =>
      (hpos i ((Finset.mem_range.1 hi).trans_le hk)).ne'
    have hyk : ∀ i ∈ Finset.range k, y i ≠ 0 := fun i hi =>
      (hypos i ((Finset.mem_range.1 hi).trans_le hk)).ne'
    rw [hd, Finset.sum_sub_distrib, ← Real.log_prod hyk, ← Real.log_prod hxk, sub_nonneg]
    exact Real.log_le_log (Finset.prod_pos fun i hi => lt_of_le_of_ne (hx i) (hxk i hi).symm)
      (hxy k (hk.trans hmn))
  have hAbel : ∀ k ≤ m, x k ^ c * ∑ i ∈ Finset.range k, d i ≤ ∑ i ∈ Finset.range k, x i ^ c * d i := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : x (k + 1) ^ c ≤ x k ^ c := Real.rpow_le_rpow (hx _) (hxa (Nat.le_succ k)) hc.le
      have h3 := mul_le_mul_of_nonneg_right h2 (hD (k + 1) hk)
      rw [Finset.sum_range_succ _ k] at h3 ⊢
      rw [Finset.sum_range_succ _ k]
      linarith [mul_add (x k ^ c) (∑ i ∈ Finset.range k, d i) (d k)]
  have hstep : ∀ i < m, x i ^ c + c * (x i ^ c * d i) ≤ y i ^ c ∧
      (y i ^ c = x i ^ c + c * (x i ^ c * d i) → x i = y i) := by
    intro i hi
    have hyx : y i ^ c = x i ^ c * Real.exp (c * d i) := by
      rw [Real.rpow_def_of_pos (hypos i hi), Real.rpow_def_of_pos (hpos i hi), ← Real.exp_add]
      congr 1; simp only [hd]; ring
    have hxc : 0 < x i ^ c := Real.rpow_pos_of_pos (hpos i hi) c
    constructor
    · rw [hyx]
      nlinarith [Real.add_one_le_exp (c * d i)]
    · intro h
      by_contra hne
      have hdne : c * d i ≠ 0 := by
        refine mul_ne_zero hc.ne' fun h0 => hne ?_
        exact (Real.log_injOn_pos (hypos i hi) (hpos i hi) (sub_eq_zero.1 h0)).symm
      have := Real.add_one_lt_exp hdne
      rw [hyx] at h
      nlinarith
  have hsplit : ∀ z : ℕ → ℝ, ∑ i ∈ Finset.range n, z i =
      ∑ i ∈ Finset.range m, z i + ∑ i ∈ Finset.Ico m n, z i := fun z =>
    (Finset.sum_range_add_sum_Ico z hmn).symm
  have hxt : ∑ i ∈ Finset.Ico m n, x i ^ c = 0 := Finset.sum_eq_zero fun i hi => by
    rw [hzero i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2, Real.zero_rpow hc.ne']
  have hyt : 0 ≤ ∑ i ∈ Finset.Ico m n, y i ^ c := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hy i) c
  have h1 := Finset.sum_le_sum fun i (hi : i ∈ Finset.range m) => (hstep i (Finset.mem_range.1 hi)).1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have h2 : 0 ≤ c * ∑ i ∈ Finset.range m, x i ^ c * d i :=
    mul_nonneg hc.le ((mul_nonneg (Real.rpow_nonneg (hx m) c) (hD m le_rfl)).trans (hAbel m le_rfl))
  constructor
  · rw [hsplit, hsplit (fun i => y i ^ c), hxt]
    linarith
  · intro h i hi
    rw [hsplit, hsplit (fun i => y i ^ c), hxt] at h
    by_cases him : i < m
    · refine (hstep i him).2 ?_
      have h3 : ∑ i ∈ Finset.range m, (y i ^ c - (x i ^ c + c * (x i ^ c * d i))) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
        sub_nonneg.2 (hstep i (Finset.mem_range.1 hi)).1).1 h3 i (Finset.mem_range.2 him)
      linarith
    · have h3 : ∑ i ∈ Finset.Ico m n, y i ^ c = 0 := by linarith
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Real.rpow_nonneg (hy i) c).1 h3 i
        (Finset.mem_Ico.2 ⟨not_lt.1 him, hi⟩)
      rw [hzero i (not_lt.1 him) hi, (Real.rpow_eq_zero (hy i) hc.ne').1 h4]

/-- The Hölder step in the proof of Lemma 3, with the discussion of equality. The number `r l` is `1/p_l`,
and layers with `r l = 0` enter through a supremum. -/
theorem holder_layers {ι : Type*} (s : Finset ι) {L : ℕ} {r N : Fin L → ℝ} {x : Fin L → ι → ℝ}
    (hr : ∀ l, 0 ≤ r l) (hS : 0 < ∑ l, r l) (hN : ∀ l, 0 < N l) (hx : ∀ l i, 0 ≤ x l i)
    (h0 : ∀ l, r l = 0 → ∀ i ∈ s, x l i ≤ N l)
    (h1 : ∀ l, 0 < r l → ∑ i ∈ s, x l i ^ (1 / r l) ≤ N l ^ (1 / r l)) :
    ∑ i ∈ s, (∏ l, x l i) ^ (1 / ∑ l, r l) ≤ (∏ l, N l) ^ (1 / ∑ l, r l) ∧
      (∑ i ∈ s, (∏ l, x l i) ^ (1 / ∑ l, r l) = (∏ l, N l) ^ (1 / ∑ l, r l) → ∀ i ∈ s,
        (∀ l, 0 < r l → x l i = N l * (((∏ l, x l i) / ∏ l, N l) ^ (1 / ∑ l, r l)) ^ r l) ∧
        (0 < ∏ l, x l i → ∀ l, x l i = N l * (((∏ l, x l i) / ∏ l, N l) ^ (1 / ∑ l, r l)) ^ r l)) := by
  set S := ∑ l, r l with hSd
  set K := ∏ l, N l with hK
  have hKpos : 0 < K := Finset.prod_pos fun l _ => hN l
  have hq : 0 < 1 / S := by positivity
  let w : Fin L → ℝ := fun l => r l / S
  have hw0 : ∀ l ∈ Finset.univ, 0 ≤ w l := fun l _ => div_nonneg (hr l) hS.le
  have hw1 : ∑ l, w l = 1 := by simp only [w, ← Finset.sum_div, ← hSd, div_self hS.ne']
  let y : Fin L → ι → ℝ := fun l i => x l i / N l
  have hy : ∀ l i, 0 ≤ y l i := fun l i => div_nonneg (hx l i) (hN l).le
  let z : Fin L → ι → ℝ := fun l i => if r l = 0 then 1 else y l i ^ (1 / r l)
  have hz : ∀ l i, 0 ≤ z l i := fun l i => by
    simp only [z]; split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg (hy l i) _
  let u : ι → ℝ := fun i => ((∏ l, x l i) / K) ^ (1 / S)
  let A : ι → ℝ := fun i => ∑ l, w l * z l i
  have hu : ∀ i, u i = ∏ l, y l i ^ (1 / S) := fun i => by
    simp only [u, y, hK]
    rw [Real.finsetProd_rpow _ _ fun l _ => div_nonneg (hx l i) (hN l).le, Finset.prod_div_distrib]
  have hzpos : ∀ l, r l ≠ 0 → ∀ i, y l i ^ (1 / S) = z l i ^ w l := fun l hl i => by
    simp only [z, ite_eq_right hl, w]
    rw [← Real.rpow_mul (hy l i)]; congr 1; field_simp
  have hyz : ∀ l, ∀ i ∈ s, y l i ^ (1 / S) ≤ z l i ^ w l := fun l i hi => by
    by_cases hl : r l = 0
    · simp only [z, ite_eq_left hl, Real.one_rpow]
      exact Real.rpow_le_one (hy l i) ((div_le_one (hN l)).2 (h0 l hl i hi)) hq.le
    · exact (hzpos l hl i).le
  have hB : ∀ i ∈ s, u i ≤ ∏ l, z l i ^ w l := fun i hi => by
    rw [hu]
    exact Finset.prod_le_prod₀ (fun l _ => Real.rpow_nonneg (hy l i) _) fun l _ => hyz l i hi
  have hBA : ∀ i, ∏ l, z l i ^ w l ≤ A i := fun i =>
    Real.geom_mean_le_arith_mean_weighted Finset.univ w (fun l => z l i) hw0 hw1 fun l _ => hz l i
  have hA : ∑ i ∈ s, A i ≤ 1 := by
    simp only [A]
    rw [Finset.sum_comm, ← hw1]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← Finset.mul_sum]
    by_cases hl : r l = 0
    · simp only [w, hl, zero_div, zero_mul, le_refl]
    · refine mul_le_of_le_one_right (hw0 l (Finset.mem_univ l)) ?_
      have hrl : 0 < r l := lt_of_le_of_ne (hr l) (Ne.symm hl)
      have e : ∀ i, z l i = x l i ^ (1 / r l) / N l ^ (1 / r l) := fun i => by
        simp only [z, ite_eq_right hl, y]
        rw [Real.div_rpow (hx l i) (hN l).le]
      simp only [e, ← Finset.sum_div]
      exact (div_le_one (Real.rpow_pos_of_pos (hN l) _)).2 (h1 l hrl)
  have hsum : ∑ i ∈ s, (∏ l, x l i) ^ (1 / S) = K ^ (1 / S) * ∑ i ∈ s, u i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u]
    rw [← Real.mul_rpow hKpos.le (div_nonneg (Finset.prod_nonneg fun l _ => hx l i) hKpos.le),
      mul_div_cancel₀ _ hKpos.ne']
  have hKq : 0 < K ^ (1 / S) := Real.rpow_pos_of_pos hKpos _
  have huA := Finset.sum_le_sum fun i hi => (hB i hi).trans (hBA i)
  rw [hsum]
  refine ⟨mul_le_of_le_one_right hKq.le (huA.trans hA), fun heq i hi => ?_⟩
  have h2 : ∑ i ∈ s, u i = 1 := mul_left_cancel₀ hKq.ne' (heq.trans (mul_one _).symm)
  have h3 : ∑ i ∈ s, (A i - u i) = 0 := by
    rw [Finset.sum_sub_distrib]; linarith
  have h4 : A i - u i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
    sub_nonneg.2 ((hB i hi).trans (hBA i))).1 h3 i hi
  have h5 : u i = ∏ l, z l i ^ w l := le_antisymm (hB i hi) (by linarith [hBA i])
  have h6 : ∏ l, z l i ^ w l = A i := le_antisymm (hBA i) (by linarith [hB i hi])
  have h7 := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' Finset.univ w (fun l => z l i) hw0 hw1
    fun l _ => hz l i).1 h6
  have hfin : ∀ l, 0 < r l → x l i = N l * u i ^ r l := fun l hl => by
    have h8 : z l i = u i := (h7 l (Finset.mem_univ l) (div_pos hl hS).ne').trans (by linarith)
    simp only [z, ite_eq_right hl.ne'] at h8
    rw [← h8, ← Real.rpow_mul (hy l i), one_div_mul_cancel hl.ne', Real.rpow_one]
    exact (mul_div_cancel₀ _ (hN l).ne').symm
  refine ⟨hfin, fun hpos l => ?_⟩
  by_cases hl : r l = 0
  · rw [hl, Real.rpow_zero, mul_one]
    have hupos : 0 < u i := Real.rpow_pos_of_pos (div_pos hpos hKpos) _
    have h9 : ∀ l, 0 < y l i := fun l => div_pos (lt_of_le_of_ne (hx l i) fun h =>
      hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ l) h.symm)) (hN l)
    refine le_antisymm (h0 l hl i hi) ?_
    by_contra! hlt
    have h10 : y l i ^ (1 / S) < z l i ^ w l := by
      simp only [z, ite_eq_left hl, Real.one_rpow]
      exact Real.rpow_lt_one (hy l i) ((div_lt_one (hN l)).2 hlt) hq
    have h11 := Finset.prod_lt_prod₀ (s := Finset.univ) (f := fun l => y l i ^ (1 / S))
      (g := fun l => z l i ^ w l) (fun l _ => Real.rpow_pos_of_pos (h9 l) _) (fun l _ => hyz l i hi)
      ⟨l, Finset.mem_univ l, h10⟩
    rw [← hu, h5] at h11
    exact lt_irrefl _ h11
  · exact hfin l (lt_of_le_of_ne (hr l) (Ne.symm hl))

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

theorem sval_one_le (n i : ℕ) : sval (1 : Matrix (Fin n) (Fin n) ℝ) i ≤ 1 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) =
      dec (1 : Matrix (Fin n) (Fin n) ℝ) (fun _ => 1) (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp [dec]
  refine (sval_antitone _ (Nat.zero_le i)).trans ?_
  rw [h1, sval_zero_dec_le (by simp) (by simp) (fun _ => zero_le_one) zero_le_one]
  exact fun _ => le_rfl

/-- Horn's inequality for all layers, in the proof of Lemma 3. -/
theorem horn_net (W : Layers h) (k : ℕ) :
    ∏ i ∈ Finset.range k, sval (net W) i ≤ ∏ i ∈ Finset.range k, ∏ l, sval (lay W l) i := by
  have key : ∀ j : Fin (L + 1), ∏ i ∈ Finset.range k, sval (pre W j) i ≤
      ∏ i ∈ Finset.range k, ∏ l : Fin L, if l.castSucc < j then sval (lay W l) i else 1 := by
    intro j
    induction j using Fin.induction with
    | zero =>
      rw [pre_zero]
      refine (Finset.prod_le_one₀ (fun i _ => sval_nonneg _ i) fun i _ => sval_one_le _ i).trans ?_
      simp
    | succ j ih =>
      rw [pre_succ]
      refine (horn _ _ k).trans ?_
      rw [Finset.prod_mul_distrib]
      refine (mul_le_mul_of_nonneg_left ih (Finset.prod_nonneg fun i _ => sval_nonneg _ i)).trans
        (le_of_eq ?_)
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase (Finset.univ) (fun l : Fin L => if l.castSucc < j.succ then _ else _)
          (Finset.mem_univ j)]
      rw [ite_eq_right (lt_irrefl _), ite_eq_left j.castSucc_lt_succ, one_mul]
      congr 1
      refine Finset.prod_congr rfl fun l hl => ?_
      have hlj : l ≠ j := Finset.ne_of_mem_erase hl
      have : l.castSucc < j.succ ↔ l.castSucc < j.castSucc := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        have := Fin.val_ne_of_ne hlj
        omega
      simp only [this]
  have h1 := key (Fin.last L)
  rw [net_eq_pre]
  simpa [Fin.castSucc_lt_last] using h1

/-! ## Reciprocal exponents -/

/-- The real number `1/p`, with `1/∞ = 0`. -/
def rcp (p : ℝ≥0∞) : ℝ := p⁻¹.toReal

theorem rcp_nonneg (p : ℝ≥0∞) : 0 ≤ rcp p := ENNReal.toReal_nonneg

theorem rcp_top : rcp ∞ = 0 := by simp [rcp]

theorem rcp_eq {p : ℝ≥0∞} : rcp p = 1 / p.toReal := by rw [rcp, ENNReal.toReal_inv, one_div]

theorem rcp_pos {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) : 0 < rcp p := by
  rw [rcp_eq]; exact one_div_pos.2 (ENNReal.toReal_pos hp hp')

theorem rcp_eq_zero {p : ℝ≥0∞} (hp : p ≠ 0) : rcp p = 0 ↔ p = ∞ := by
  constructor
  · intro h0
    by_contra h1
    exact (rcp_pos hp h1).ne' h0
  · rintro rfl; exact rcp_top

theorem rcp_lt_one {p : ℝ≥0∞} (hp : 1 < p) : rcp p < 1 := by
  by_cases hp' : p = ∞
  · rw [hp', rcp_top]; exact one_pos
  · rw [rcp_eq, div_lt_one (ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp')]
    exact one_lt_toReal hp hp'

theorem recipSum_ne_top {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) : recipSum p ≠ ∞ := by
  rw [recipSum, ENNReal.sum_ne_top]
  exact fun l _ => ENNReal.inv_ne_top.2 (hp l)

theorem toReal_recipSum {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) : (recipSum p).toReal = ∑ l, rcp (p l) :=
  ENNReal.toReal_sum fun l _ => ENNReal.inv_ne_top.2 (hp l)

theorem recipSum_eq_zero {p : Fin L → ℝ≥0∞} : recipSum p = 0 ↔ ∀ l, p l = ∞ := by
  rw [recipSum, Finset.sum_eq_zero_iff]
  simp

theorem sum_rcp_pos {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) (hS : recipSum p ≠ 0) : 0 < ∑ l, rcp (p l) := by
  rw [← toReal_recipSum hp]; exact ENNReal.toReal_pos hS (recipSum_ne_top hp)

theorem invS_ne_zero {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) : (recipSum p)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.2 (recipSum_ne_top hp)

theorem invS_toReal {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) :
    ((recipSum p)⁻¹).toReal = 1 / ∑ l, rcp (p l) := by
  rw [ENNReal.toReal_inv, toReal_recipSum hp, one_div]

/-! ## The product inequality -/

/-- Lets sums over the singular values of matrices of different sizes run over the same range. -/
theorem sum_sval_range {m n N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {r : ℝ} (hr : 0 < r) (hn : n ≤ N) :
    ∑ i : Fin n, sval A i ^ r = ∑ i ∈ Finset.range N, sval A i ^ r := by
  rw [Fin.sum_univ_eq_sum_range (fun i => sval A i ^ r) n]
  refine Finset.sum_subset (Finset.range_mono hn) fun i _ hi => ?_
  rw [sval_of_le A (not_lt.1 fun h => hi (Finset.mem_range.2 h)), Real.zero_rpow hr.ne']

theorem widths_le (h : Fin (L + 1) → ℕ) (k : Fin (L + 1)) : h k ≤ ∑ k, h k :=
  Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

theorem schatten_rpow_range {m n N : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) (A : Matrix (Fin m) (Fin n) ℝ)
    (hn : n ≤ N) : ∑ i ∈ Finset.range N, sval A i ^ (1 / rcp p) = schatten p A ^ (1 / rcp p) := by
  have h1 := ENNReal.toReal_pos hp hp'
  rw [rcp_eq, one_div_one_div, schatten_rpow hp hp', sum_sval_range A h1 hn]

/-- **Lemma 3, the product inequality.** For `0 < p_l ≤ ∞` and `S = ∑ 1/p_l`, the Schatten quasi-norm of the
product with exponent `1/S` is at most `∏ ‖W_l‖_{p_l}`. -/
theorem schatten_net_le {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) (W : Layers h) :
    schatten (recipSum p)⁻¹ (net W) ≤ ∏ l, schatten (p l) (lay W l) := by
  have hprod : 0 ≤ ∏ l, schatten (p l) (lay W l) := Finset.prod_nonneg fun l _ => schatten_nonneg _ _
  by_cases hS : recipSum p = 0
  · rw [hS, ENNReal.inv_zero, schatten_top]
    have h1 := horn_net W 1
    simp only [Finset.prod_range_one] at h1
    exact h1.trans (Finset.prod_le_prod₀ (fun l _ => sval_nonneg _ _) fun l _ => sval_le_schatten (hp l) _ 0)
  by_cases hN : ∃ l, schatten (p l) (lay W l) = 0
  · obtain ⟨l, hl⟩ := hN
    have h1 : net W = 0 := by
      have h2 := horn_net W 1
      simp only [Finset.prod_range_one] at h2
      refine eq_zero_of_sval (le_antisymm (h2.trans (le_of_eq ?_)) (sval_nonneg _ _))
      refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
      rw [(schatten_eq_zero (hp l)).1 hl, sval_zero_matrix]
    rw [h1, schatten_zero (invS_ne_zero hp)]; exact hprod
  push Not at hN
  have hNpos : ∀ l, 0 < schatten (p l) (lay W l) := fun l => lt_of_le_of_ne (schatten_nonneg _ _) (hN l).symm
  have hSp := sum_rcp_pos hp hS
  have hq : 0 < 1 / ∑ l, rcp (p l) := one_div_pos.2 hSp
  refine (Real.rpow_le_rpow_iff (schatten_nonneg _ _) hprod hq).1 ?_
  have e1 := schatten_rpow (invS_ne_zero hp) (ENNReal.inv_ne_top.2 hS) (net W)
  rw [invS_toReal hp] at e1
  rw [e1, sum_sval_range _ hq (widths_le h 0)]
  refine (sum_rpow_le_of_prod_le (sval_nonneg _) (y := fun i => ∏ l, sval (lay W l) i)
    (fun i => Finset.prod_nonneg fun l _ => sval_nonneg _ _) (sval_antitone _) (∑ k, h k)
    (fun k _ => horn_net W k) hq).1.trans ?_
  refine (holder_layers _ (r := fun l => rcp (p l)) (x := fun l i => sval (lay W l) i) (fun l => rcp_nonneg _) hSp
    hNpos (fun l i => sval_nonneg _ _) (fun l _ i _ => sval_le_schatten (hp l) _ i) fun l hl => ?_).1
  refine (schatten_rpow_range (hp l) (fun h0 => ?_) _ (widths_le h _)).le
  rw [h0, rcp_top] at hl
  exact lt_irrefl _ hl

/-- The singular values in the case of equality of Lemma 3: (1.2) and the formula for `σ_i(W_l)`. -/
theorem sval_of_equality {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) (hS : recipSum p ≠ 0) {W : Layers h}
    (hW : net W ≠ 0) (heq : ∏ l, schatten (p l) (lay W l) ≤ schatten (recipSum p)⁻¹ (net W)) (i : ℕ) :
    sval (net W) i = ∏ l, sval (lay W l) i ∧
    (∀ l, p l ≠ ∞ → sval (lay W l) i = schatten (p l) (lay W l) *
      ((sval (net W) i / schatten (recipSum p)⁻¹ (net W)) ^ (1 / ∑ l, rcp (p l))) ^ rcp (p l)) ∧
    (sval (net W) i ≠ 0 → ∀ l, sval (lay W l) i = schatten (p l) (lay W l) *
      ((sval (net W) i / schatten (recipSum p)⁻¹ (net W)) ^ (1 / ∑ l, rcp (p l))) ^ rcp (p l)) := by
  have heq' := le_antisymm heq (schatten_net_le hp W)
  have hPpos : 0 < schatten (recipSum p)⁻¹ (net W) := schatten_pos (invS_ne_zero hp) hW
  have hNpos : ∀ l, 0 < schatten (p l) (lay W l) := fun l => lt_of_le_of_ne (schatten_nonneg _ _) fun h0 => by
    rw [← heq', Finset.prod_eq_zero (Finset.mem_univ l) h0.symm] at hPpos
    exact lt_irrefl _ hPpos
  have hSp := sum_rcp_pos hp hS
  have hq : 0 < 1 / ∑ l, rcp (p l) := one_div_pos.2 hSp
  set N := (∑ k, h k) + (i + 1) with hNd
  have hhN : ∀ k, h k ≤ N := fun k => (widths_le h k).trans (Nat.le_add_right _ _)
  have h1 := sum_rpow_le_of_prod_le (sval_nonneg (net W)) (y := fun i => ∏ l, sval (lay W l) i)
    (fun i => Finset.prod_nonneg fun l _ => sval_nonneg _ _) (sval_antitone _) N
    (fun k _ => horn_net W k) hq
  have h2 := holder_layers (Finset.range N) (r := fun l => rcp (p l)) (x := fun l i => sval (lay W l) i)
    (N := fun l => schatten (p l) (lay W l)) (fun l => rcp_nonneg _) hSp
    hNpos (fun l i => sval_nonneg _ _) (fun l _ i _ => sval_le_schatten (hp l) _ i) (fun l hl => by
      refine (schatten_rpow_range (hp l) (fun h0 => ?_) _ (hhN _)).le
      rw [h0, rcp_top] at hl
      exact lt_irrefl _ hl)
  have e1 := schatten_rpow (invS_ne_zero hp) (ENNReal.inv_ne_top.2 hS) (net W)
  rw [invS_toReal hp, sum_sval_range _ hq (hhN 0)] at e1
  rw [← e1, ← heq'] at h1
  have h3 : ∑ i ∈ Finset.range N, (∏ l, sval (lay W l) i) ^ (1 / ∑ l, rcp (p l)) =
      (∏ l, schatten (p l) (lay W l)) ^ (1 / ∑ l, rcp (p l)) := le_antisymm h2.1 h1.1
  have hiN : i < N := by omega
  have h4 : sval (net W) i = ∏ l, sval (lay W l) i := h1.2 h3.symm i hiN
  obtain ⟨h5, h6⟩ := h2.2 h3 i (Finset.mem_range.2 hiN)
  rw [← heq', h4]
  refine ⟨rfl, fun l hl => h5 l (rcp_pos (hp l) hl), fun hne => h6 ?_⟩
  exact lt_of_le_of_ne (Finset.prod_nonneg fun l _ => sval_nonneg _ _) hne.symm

end SteepestDescentDeepLinearNetworksAttainsSpeed
