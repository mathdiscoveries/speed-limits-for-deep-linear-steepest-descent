/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Chain
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Curves
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Duality
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Weyl
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The potential along a path

Continuity of the singular values and of the gradients, absolute continuity and the derivative of the
product along a path, and the potential whose layerwise steepest ascent is the flow, the early flow and
all rescaled flows between them.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

/-! ### Continuity -/

theorem continuous_frob {m n : ℕ} :
    Continuous fun q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ => frob q.1 q.2 := by
  simp only [frob_eq_sum]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_fst.matrix_elem i j).mul (continuous_snd.matrix_elem i j)

theorem _root_.Continuous.frob {X : Type*} [TopologicalSpace X] {m n : ℕ} {A B : X → Matrix (Fin m) (Fin n) ℝ}
    (hA : Continuous A) (hB : Continuous B) : Continuous fun x => SteepestDescentDeepLinearNetworksAttainsSpeed.frob (A x) (B x) :=
  continuous_frob.comp (hA.prodMk hB)

theorem continuous_sval {m n : ℕ} (i : ℕ) : Continuous fun A : Matrix (Fin m) (Fin n) ℝ => sval A i := by
  rw [continuous_iff_continuousAt]
  intro A
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun B : Matrix (Fin m) (Fin n) ℝ => √(frob (B - A) (B - A))) (𝓝 A) (𝓝 0) := by
    have : Continuous fun B : Matrix (Fin m) (Fin n) ℝ => √(frob (B - A) (B - A)) :=
      ((continuous_id.sub continuous_const).frob (continuous_id.sub continuous_const)).sqrt
    have h2 := this.tendsto A
    simpa using h2
  exact squeeze_zero (fun _ => norm_nonneg _) (fun B => weyl B A i) h1

theorem continuous_sum_rpow {m n : ℕ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Continuous fun A : Matrix (Fin m) (Fin n) ℝ => (∑ i : Fin n, sval A i ^ r) ^ s := by
  have h1 : Continuous fun A : Matrix (Fin m) (Fin n) ℝ => ∑ i : Fin n, sval A i ^ r :=
    continuous_finsetSum _ fun i _ => (continuous_sval (i : ℕ)).rpow_const fun _ => Or.inr hr
  exact h1.rpow_const fun _ => Or.inr hs

theorem continuous_schatten {m n : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0) :
    Continuous fun A : Matrix (Fin m) (Fin n) ℝ => schatten p A := by
  unfold schatten
  split_ifs with h
  · exact continuous_sval 0
  · have h0 := ENNReal.toReal_pos hp h
    exact continuous_sum_rpow h0.le (by positivity)

theorem continuous_dnorm {m n : ℕ} {p : ℝ≥0∞} (hp : 1 < p) :
    Continuous fun A : Matrix (Fin m) (Fin n) ℝ => dnorm p A := by
  unfold dnorm
  split_ifs with h
  · exact continuous_finsetSum _ fun i _ => continuous_sval (i : ℕ)
  · have h1 := one_lt_toReal hp h
    have h0 : 0 < p.toReal - 1 := by linarith
    exact continuous_sum_rpow (by positivity) (by positivity)

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

theorem continuous_lay (l : Fin L) : Continuous fun W : Layers h => lay W l :=
  continuous_matrix fun i j => (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply l))

theorem continuous_pre (k : Fin (L + 1)) : Continuous fun W : Layers h => pre W k := by
  induction k using Fin.induction with
  | zero => exact continuous_const
  | succ l ih =>
    simp only [pre_succ]
    exact (continuous_lay l).matrix_mul ih

theorem continuous_suf (k : Fin (L + 1)) : Continuous fun W : Layers h => suf W k := by
  induction k using Fin.reverseInduction with
  | last => simp only [suf_last]; exact continuous_const
  | cast l ih =>
    simp only [suf_castSucc]
    exact ih.matrix_mul (continuous_lay l)

theorem continuous_net : Continuous fun W : Layers h => net W := continuous_pre (Fin.last L)

theorem continuous_grad (l : Fin L) :
    Continuous fun q : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ × Layers h => grad q.1 q.2 l := by
  unfold grad
  exact (((continuous_suf _).comp continuous_snd).matrix_transpose.matrix_mul continuous_fst).matrix_mul
    ((continuous_pre _).comp continuous_snd).matrix_transpose

/-! ### The derivative of the product -/

theorem IsAC.const (c : ℝ) : IsAC fun _ => c := fun _ _ =>
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

theorem IsAC.add {f g : ℝ → ℝ} (hf : IsAC f) (hg : IsAC g) : IsAC fun t => f t + g t :=
  fun T hT => (hf T hT).fun_add (hg T hT)

theorem IsAC.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IsAC (f i)) :
    IsAC fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsAC.const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- The derivative of the product in the direction `X`. -/
def dpre (W X : Layers h) (k : Fin (L + 1)) : Matrix (Fin (h k)) (Fin (h 0)) ℝ :=
  Fin.induction (motive := fun k => Matrix (Fin (h k)) (Fin (h 0)) ℝ) 0
    (fun l Q => lay X l * pre W l.castSucc + lay W l * Q) k

theorem dpre_succ (W X : Layers h) (l : Fin L) :
    dpre W X l.succ = lay X l * pre W l.castSucc + lay W l * dpre W X l.castSucc :=
  Fin.induction_succ (motive := fun k => Matrix (Fin (h k)) (Fin (h 0)) ℝ) _ _ l

/-- The product rule over the layers. -/
theorem suf_mul_dpre (W X : Layers h) (k : Fin (L + 1)) :
    suf W k * dpre W X k = ∑ l : Fin L, if l.castSucc < k then
      suf W l.succ * lay X l * pre W l.castSucc else 0 := by
  induction k using Fin.induction with
  | zero =>
    have : dpre W X 0 = 0 := rfl
    rw [this, Matrix.mul_zero]
    simp
  | succ j ih =>
    rw [dpre_succ, Matrix.mul_add, ← Matrix.mul_assoc _ (lay W j), ← suf_castSucc, ih,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ (fun l : Fin L => if l.castSucc < j.succ then _ else _)
        (Finset.mem_univ j), ite_eq_right (lt_irrefl _), ite_eq_left j.castSucc_lt_succ, zero_add,
      ← Matrix.mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlj : l ≠ j := Finset.ne_of_mem_erase hl
    have : l.castSucc < j.succ ↔ l.castSucc < j.castSucc := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      have := Fin.val_ne_of_ne hlj
      omega
    simp only [this]

theorem frob_sum_right {m n : ℕ} {ι : Type*} (s : Finset ι) (A : Matrix (Fin m) (Fin n) ℝ)
    (B : ι → Matrix (Fin m) (Fin n) ℝ) : frob A (∑ i ∈ s, B i) = ∑ i ∈ s, frob A (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, frob_add_right, ih]

theorem frob_dpre (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W X : Layers h) :
    frob R (dpre W X (Fin.last L)) = ∑ l, frob (grad R W l) (lay X l) := by
  have h1 := suf_mul_dpre W X (Fin.last L)
  rw [suf_last, Matrix.one_mul] at h1
  rw [h1, frob_sum_right]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ite_eq_left l.castSucc_lt_last, frob_mul_right, frob_mul_left, grad, Matrix.mul_assoc]

theorem hasDerivAt_pre {W : ℝ → Layers h} {X : Layers h} {t : ℝ}
    (hW : ∀ l i j, HasDerivAt (fun s => W s l i j) (X l i j) t) (k : Fin (L + 1)) :
    ∀ i j, HasDerivAt (fun s => pre (W s) k i j) (dpre (W t) X k i j) t := by
  induction k using Fin.induction with
  | zero => intro i j; exact hasDerivAt_const t _
  | succ l ih =>
    intro i j
    simp only [pre_succ, dpre_succ, Matrix.add_apply, Matrix.mul_apply]
    rw [← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun a _ => (hW l i a).fun_mul (ih a j)

theorem isAC_pre {W : ℝ → Layers h} (hW : IsPath W) (k : Fin (L + 1)) :
    ∀ i j, IsAC fun s => pre (W s) k i j := by
  induction k using Fin.induction with
  | zero => intro i j; exact IsAC.const _
  | succ l ih =>
    intro i j
    simp only [pre_succ, Matrix.mul_apply]
    exact IsAC.sum _ fun a _ => (hW.entry l i a).mul (ih a j)

theorem hasDerivAt_frob {m n : ℕ} {A B : ℝ → Matrix (Fin m) (Fin n) ℝ} {A' B' : Matrix (Fin m) (Fin n) ℝ}
    {t : ℝ} (hA : ∀ i j, HasDerivAt (fun s => A s i j) (A' i j) t)
    (hB : ∀ i j, HasDerivAt (fun s => B s i j) (B' i j) t) :
    HasDerivAt (fun s => frob (A s) (B s)) (frob A' (B t) + frob (A t) B') t := by
  simp only [frob_eq_sum]
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (hA i j).fun_mul (hB i j)

theorem isAC_frob {m n : ℕ} {A B : ℝ → Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, IsAC fun s => A s i j)
    (hB : ∀ i j, IsAC fun s => B s i j) : IsAC fun s => frob (A s) (B s) := by
  simp only [frob_eq_sum]
  exact IsAC.sum _ fun i _ => IsAC.sum _ fun j _ => (hA i j).mul (hB i j)

/-! ### The potential -/

/-- The potential `⟨M, P⟩ - (c/2) ‖P‖_F²`. Its steepest ascent is the early flow for `c = 0` and the flow for
`c = 1`. -/
def pot (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) (W : Layers h) : ℝ :=
  frob M (net W) - c / 2 * frob (net W) (net W)

/-- The residual `M - c P`. -/
def res (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) (W : Layers h) :
    Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ := M - c • net W

/-- The derivative of the potential in the direction `X`. -/
def dpot (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) (W X : Layers h) : ℝ :=
  ∑ l, frob (grad (res M c W) W l) (lay X l)

/-- The largest derivative of the potential over all directions in the product of the unit balls. -/
def rate (p : Fin L → ℝ≥0∞) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) (W : Layers h) : ℝ :=
  ∑ l, dnorm (p l) (grad (res M c W) W l)

theorem continuous_pot (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) :
    Continuous fun q : ℝ × Layers h => pot M q.1 q.2 := by
  have h1 : Continuous fun q : ℝ × Layers h => net q.2 := continuous_net.comp continuous_snd
  exact (continuous_const.frob h1).sub ((continuous_fst.div_const 2).mul (h1.frob h1))

theorem continuous_res (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) :
    Continuous fun q : ℝ × Layers h => res M q.1 q.2 :=
  continuous_const.sub (continuous_fst.smul (continuous_net.comp continuous_snd))

theorem continuous_grad_res (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (l : Fin L) :
    Continuous fun q : ℝ × Layers h => grad (res M q.1 q.2) q.2 l := by
  have h1 : Continuous fun q : ℝ × Layers h => (suf q.2 l.succ)ᵀ :=
    ((continuous_suf _).comp continuous_snd).matrix_transpose
  have h2 : Continuous fun q : ℝ × Layers h => (pre q.2 l.castSucc)ᵀ :=
    ((continuous_pre _).comp continuous_snd).matrix_transpose
  exact (h1.matrix_mul (continuous_res M)).matrix_mul h2

theorem continuous_rate {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) :
    Continuous fun q : ℝ × Layers h => rate p M q.1 q.2 :=
  continuous_finsetSum _ fun l _ => (continuous_dnorm (hp _)).comp (continuous_grad_res M l)

theorem continuous_dpot (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) :
    Continuous fun q : (ℝ × Layers h) × Layers h => dpot M q.1.1 q.1.2 q.2 :=
  continuous_finsetSum _ fun l _ => ((continuous_grad_res M l).comp continuous_fst).frob
    ((continuous_lay l).comp continuous_snd)

theorem continuous_rate_right {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (c : ℝ) : Continuous fun W : Layers h => rate p M c W := by
  have h2 := (continuous_rate hp M).comp (Continuous.prodMk_right c)
  exact h2

theorem continuous_pot_right (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) :
    Continuous fun W : Layers h => pot M c W := by
  have h2 := (continuous_pot M).comp (Continuous.prodMk_right c)
  exact h2

theorem hasDerivAt_pot (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) {W : ℝ → Layers h}
    {X : Layers h} {t : ℝ} (hW : ∀ l i j, HasDerivAt (fun s => W s l i j) (X l i j) t) :
    HasDerivAt (fun s => pot M c (W s)) (dpot M c (W t) X) t := by
  have h1 := hasDerivAt_pre hW (Fin.last L)
  have h2 := hasDerivAt_frob (A := fun _ => M) (A' := 0) (fun i j => hasDerivAt_const t (M i j)) h1
  have h3 := hasDerivAt_frob h1 h1
  have h4 := h2.sub (h3.const_mul (c / 2))
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => rfl)
  rw [frob_zero_left, zero_add, dpot, ← frob_dpre, res, frob_sub_left, frob_smul_left,
    frob_comm (dpre (W t) X (Fin.last L)), net_eq_pre]
  ring

theorem isAC_pot (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ) {W : ℝ → Layers h}
    (hW : IsPath W) : IsAC fun s => pot M c (W s) := by
  have h1 := isAC_pre hW (Fin.last L)
  have h2 := (isAC_frob (A := fun _ => M) (fun i j => IsAC.const (M i j)) h1).add
    ((IsAC.const (-(c / 2))).mul (isAC_frob h1 h1))
  refine fun T hT => ?_
  have h3 := h2 T hT
  convert h3 using 2
  rw [pot, net_eq_pre]; ring

theorem dpot_le_rate {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (c : ℝ)
    (W : Layers h) {X : Layers h} (hX : ∀ l, schatten (p l) (lay X l) ≤ 1) : dpot M c W X ≤ rate p M c W :=
  Finset.sum_le_sum fun l _ => frob_le_dnorm (hp _) _ (hX l)

theorem isSteepest_iff_dnorm {p : ℝ≥0∞} (hp : 1 < p) (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (W : Layers h) (l : Fin L) (X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) :
    IsSteepest p R W l X ↔ schatten p (Matrix.of X) ≤ 1 ∧
      dnorm p (grad R W l) ≤ frob (grad R W l) (Matrix.of X) := by
  rw [isSteepest_iff]
  refine and_congr_right fun hX => ⟨fun h1 => ?_, fun h1 Y hY => (frob_le_dnorm hp _ hY).trans h1⟩
  obtain ⟨h2, h3⟩ := sdir_spec hp (grad R W l)
  rw [← h3]
  exact h1 _ h2

/-- The energy form at one time. -/
theorem forall_isSteepest_iff {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ)
    (c : ℝ) (W X : Layers h) :
    (∀ l, IsSteepest (p l) (res M c W) W l (X l)) ↔ (∀ l, schatten (p l) (lay X l) ≤ 1) ∧
      rate p M c W ≤ dpot M c W X := by
  simp only [isSteepest_iff_dnorm (hp _)]
  constructor
  · intro h1
    exact ⟨fun l => (h1 l).1, Finset.sum_le_sum fun l _ => (h1 l).2⟩
  · rintro ⟨h1, h2⟩ l
    refine ⟨h1 l, ?_⟩
    have h3 : ∑ l, (dnorm (p l) (grad (res M c W) W l) - frob (grad (res M c W) W l) (lay X l)) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun l _ => sub_nonneg.2 (frob_le_dnorm (hp _) _ (h1 l)))
      rw [Finset.sum_sub_distrib]
      exact sub_nonpos.2 h2
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sub_nonneg.2 (frob_le_dnorm (hp _) _ (h1 l))).1 h3 l
      (Finset.mem_univ l)
    linarith

end SteepestDescentDeepLinearNetworksAttainsSpeed
