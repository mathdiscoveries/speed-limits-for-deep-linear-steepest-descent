/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Converse
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Line
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Stalling
public import SteepestDescentDeepLinearNetworksAttainsSpeed.FlowFacts
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Compactness

/-!
# The classification

The main theorem, for `L ≥ 2`, a target `M ≠ 0`, hidden widths at least the rank of `M`, and exponents `1 < p_l ≤ ∞`
with `S = ∑ 1/p_l`: the speed ratio `R` is at least `1`, it is `1` exactly if `S = 1/2`, or all nonzero singular values
of `M` are equal, or every `p_l` is `∞`, and for `S = 1/2` the product follows the straight line from every start with
alignment above `θ_M`. The other compared theorems are in the imported modules.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

/-- **Main theorem.** Let `L ≥ 2`, `M ≠ 0`, let all hidden widths be at least the rank of `M`, and let
`1 < p_l ≤ ∞` for every layer. Put `S = ∑ 1/p_l`.
1. The speed ratio `R` is at least `1`.
2. `R = 1` if and only if `S = 1/2`, or all nonzero singular values of `M` are equal, or every `p_l` is `∞`
   (that is, `S = 0`). With part 1, `R > 1` in every other case.
3. If `S = 1/2`, then from every start `W̄` with `J(W̄) > θ_M` the product follows the straight line
   `min(1, t ^ L / ‖M‖_F) M`, whichever solutions are chosen. The set of these starts contains a nonempty
   open set of weights. -/
theorem speed_limit_classification {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0)
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) (p : Fin L → ℝ≥0∞) (hp : ∀ l, 1 < p l) :
    1 ≤ speedRatio p M ∧
    (speedRatio p M = 1 ↔ recipSum p = 1 / 2 ∨
      (∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j) ∨ ∀ l, p l = ∞) ∧
    (recipSum p = 1 / 2 →
      (∀ Wbar : Layers h, UnitStart p Wbar → threshold M < align p M Wbar → FollowsLine p M Wbar) ∧
      ∃ O : Set (Layers h), IsOpen O ∧ O.Nonempty ∧
        ∀ Wbar ∈ O, UnitStart p Wbar ∧ threshold M < align p M Wbar) := by
  have hL0 : 0 < L := by omega
  refine ⟨one_le_ratio hL0 hp hM, ⟨fun h1 => ?_, fun h1 =>
    le_antisymm (ratio_le_one hL hp hM hw h1) (one_le_ratio hL0 hp hM)⟩, fun hS =>
    ⟨fun Wbar h1 h2 => followsLine_of_threshold hL hM hw hp hS h1 h2, exists_open_starts hL hM hw hp hS⟩⟩
  by_cases hS : recipSum p = 0
  · exact Or.inr (Or.inr (recipSum_eq_zero.1 hS))
  · by_cases hS2 : recipSum p = 1 / 2
    · exact Or.inl hS2
    · exact Or.inr (Or.inl (case_of_ratio_le_one hL hp hM h1.le hS hS2))

end SteepestDescentDeepLinearNetworksAttainsSpeed
