/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Limits

/-!
# Compactness of solutions

Lemma 2 of the written proof, for `1 < p_l ≤ ∞`: solutions of layerwise steepest ascent of
`⟨M, P⟩ - (c_n/2) ‖P‖_F²` on `[0, ∞)`, with `c_n` convergent and bounded starts, have a subsequence that converges
uniformly on every interval `[0, T]` to a solution for the limit of the `c_n`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- **Lemma 2.** Let `1 < p_l ≤ ∞` for every layer, let `c_n → c`, and let `z_n` be solutions on `[0, ∞)` of layerwise
steepest ascent of `⟨M, P⟩ - (c_n/2) ‖P‖_F²` whose starts `z_n(0)` are bounded. A subsequence converges, uniformly on
every interval `[0, T]`, to a solution of layerwise steepest ascent of `⟨M, P⟩ - (c/2) ‖P‖_F²`. -/
theorem exists_limit_of_bounded {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l)
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀))
    {z : ℕ → ℝ → Layers h} (hz : ∀ n, GFlow p M (c n) (z n)) {B : ℝ} (hB : ∀ n, ‖z n 0‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (Y : ℝ → Layers h), StrictMono φ ∧ GFlow p M c₀ Y ∧
      ∀ T : ℝ, TendstoUniformlyOn (fun n => z (φ n)) Y atTop (Icc 0 T) := by
  obtain ⟨w, -, ψ, hψ, hw⟩ := (isCompact_closedBall (0 : Layers h) B).tendsto_subseq
    (x := fun n => z n 0) fun n => mem_closedBall_zero_iff.2 (hB n)
  obtain ⟨φ, Y, h1, h2, -, h3⟩ := exists_limit_gflow hp M (hc.comp hψ.tendsto_atTop) (fun n => hz (ψ n)) hw
  exact ⟨ψ ∘ φ, Y, hψ.comp h1, h2, h3⟩

end SteepestDescentDeepLinearNetworksAttainsSpeed
