/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Coupling

/-!
# Partial products of a network

The product of the layers below a given width, the product of the layers above it, the product of
the network as one times the other, and the gradient of `W ↦ ⟨R, P(W)⟩` in one layer.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- Layer `l` as a matrix. -/
abbrev lay (W : Layers h) (l : Fin L) : Matrix (Fin (h l.succ)) (Fin (h l.castSucc)) ℝ := Matrix.of (W l)

/-- The product of the layers below width `k`, the matrix `B` of the written proof. -/
def pre (W : Layers h) (k : Fin (L + 1)) : Matrix (Fin (h k)) (Fin (h 0)) ℝ :=
  Fin.induction (motive := fun k => Matrix (Fin (h k)) (Fin (h 0)) ℝ) 1
    (fun l Q => Matrix.of (W l) * Q) k

/-- The product of the layers above width `k`, the matrix `A` of the written proof. -/
def suf (W : Layers h) (k : Fin (L + 1)) : Matrix (Fin (h (Fin.last L))) (Fin (h k)) ℝ :=
  Fin.reverseInduction (motive := fun k => Matrix (Fin (h (Fin.last L))) (Fin (h k)) ℝ) 1
    (fun l Q => Q * Matrix.of (W l)) k

theorem net_eq_pre (W : Layers h) : net W = pre W (Fin.last L) := rfl

@[simp] theorem pre_zero (W : Layers h) : pre W 0 = 1 := rfl

theorem pre_succ (W : Layers h) (l : Fin L) : pre W l.succ = lay W l * pre W l.castSucc :=
  Fin.induction_succ (motive := fun k => Matrix (Fin (h k)) (Fin (h 0)) ℝ) _ _ l

@[simp] theorem suf_last (W : Layers h) : suf W (Fin.last L) = 1 := Fin.reverseInduction_last

theorem suf_castSucc (W : Layers h) (l : Fin L) : suf W l.castSucc = suf W l.succ * lay W l :=
  Fin.reverseInduction_castSucc l

theorem suf_mul_pre (W : Layers h) (k : Fin (L + 1)) : suf W k * pre W k = net W := by
  induction k using Fin.reverseInduction with
  | last => rw [suf_last, Matrix.one_mul, net_eq_pre]
  | cast l ih => rw [suf_castSucc, Matrix.mul_assoc, ← pre_succ, ih]

theorem net_eq_suf (W : Layers h) : net W = suf W 0 := by
  rw [← suf_mul_pre W 0, pre_zero, Matrix.mul_one]

theorem pre_congr {W W' : Layers h} (k : Fin (L + 1)) (hW : ∀ l : Fin L, l.castSucc < k → W l = W' l) :
    pre W k = pre W' k := by
  induction k using Fin.induction with
  | zero => rfl
  | succ l ih =>
    rw [pre_succ, pre_succ, ih fun j hj => hW j (hj.trans l.castSucc_lt_succ), lay, lay,
      hW l l.castSucc_lt_succ]

theorem suf_congr {W W' : Layers h} (k : Fin (L + 1)) (hW : ∀ l : Fin L, k ≤ l.castSucc → W l = W' l) :
    suf W k = suf W' k := by
  induction k using Fin.reverseInduction with
  | last => rw [suf_last, suf_last]
  | cast l ih =>
    rw [suf_castSucc, suf_castSucc, ih fun j hj => hW j (l.castSucc_lt_succ.le.trans hj), lay, lay,
      hW l le_rfl]

/-- Reduces the definition `layerPairing` to a gradient. -/
theorem net_update (W : Layers h) (l : Fin L) (X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) :
    net (Function.update W l X) = suf W l.succ * Matrix.of X * pre W l.castSucc := by
  rw [← suf_mul_pre _ l.succ, pre_succ, ← Matrix.mul_assoc]
  congr 1
  · congr 1
    · refine suf_congr _ fun j hj => Function.update_of_ne (fun h => ?_) _ _
      subst h
      exact absurd hj (not_le.2 j.castSucc_lt_succ)
    · simp [lay]
  · refine pre_congr _ fun j hj => Function.update_of_ne (fun h => ?_) _ _
    subst h
    exact lt_irrefl _ hj

/-- The gradient `G_l = (W_L ⋯ W_{l+1})ᵀ R (W_{l-1} ⋯ W_1)ᵀ`. -/
def grad (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L) :
    Matrix (Fin (h l.succ)) (Fin (h l.castSucc)) ℝ :=
  (suf W l.succ)ᵀ * R * (pre W l.castSucc)ᵀ

theorem layerPairing_eq (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L)
    (X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) :
    layerPairing R W l X = frob (grad R W l) (Matrix.of X) := by
  rw [layerPairing, net_update, frob_mul_right, frob_mul_left, grad, Matrix.mul_assoc]

/-- `⟨G_l, W_l⟩ = ⟨R, P(W)⟩` in every layer. -/
theorem frob_grad_lay (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h) (l : Fin L) :
    frob (grad R W l) (lay W l) = frob R (net W) := by
  rw [← layerPairing_eq, layerPairing, Function.update_eq_self]

theorem isSteepest_iff (p : ℝ≥0∞) (R : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (W : Layers h)
    (l : Fin L) (X : Fin (h l.succ) → Fin (h l.castSucc) → ℝ) :
    IsSteepest p R W l X ↔ schatten p (Matrix.of X) ≤ 1 ∧
      ∀ Y : Matrix (Fin (h l.succ)) (Fin (h l.castSucc)) ℝ, schatten p Y ≤ 1 →
        frob (grad R W l) Y ≤ frob (grad R W l) (Matrix.of X) := by
  simp only [IsSteepest, layerPairing_eq]
  exact Iff.rfl

end SteepestDescentDeepLinearNetworksAttainsSpeed
