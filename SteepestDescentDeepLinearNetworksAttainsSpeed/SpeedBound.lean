/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Explicit

/-!
# The speed limit

Part (1) of the written proof for paths of unit speed, with `1 < p_l ≤ ∞` and `S = ∑ 1/p_l`: starting with norms at
most `ε`, the product is bounded by `(ε + t) ^ L` in the Schatten quasi-norm with exponent `1/S`. For `L ≥ 2`, `M ≠
0` and hidden widths at least the rank of `M`, the time `T_* - ε` is the least possible time of arrival at `M` if
`0 ≤ ε ≤ T_*`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {L : ℕ} {h : Fin (L + 1) → ℕ} {k r : ℕ}

/-- (0.1) of the written proof. -/
theorem Speed.schatten_le {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {W : ℝ → Layers h} (hW : Speed p W) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (l : Fin L) :
    schatten (p l) (lay (W t) l) ≤ t - s + schatten (p l) (lay (W s) l) := by
  have h1 := schatten_add_le (hp l) (lay (W t) l - lay (W s) l) (lay (W s) l)
  rw [sub_add_cancel] at h1
  linarith [hW s t hs hst l]

/-- The bound for the product in Section 2 of the written proof. -/
theorem Speed.net_le {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {W : ℝ → Layers h} (hW : Speed p W) {ε : ℝ}
    (h0 : ∀ l, schatten (p l) (lay (W 0) l) ≤ ε) {t : ℝ} (ht : 0 ≤ t) :
    schatten (recipSum p)⁻¹ (net (W t)) ≤ (ε + t) ^ L := by
  refine (schatten_net_le (fun l => (zero_lt_one.trans (hp l)).ne') (W t)).trans ?_
  calc ∏ l, schatten (p l) (lay (W t) l) ≤ ∏ _l : Fin L, (ε + t) :=
        Finset.prod_le_prod₀ (fun l _ => schatten_nonneg _ _) fun l _ => by
          linarith [hW.schatten_le hp le_rfl ht l, h0 l]
    _ = _ := by simp

theorem speedLimit_pos {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : M ≠ 0) : 0 < speedLimit p M := Real.rpow_pos_of_pos (schatten_pos (invS_ne_zero hp) hM) _

theorem speedLimit_pow (hL : 0 < L) (p : Fin L → ℝ≥0∞) {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    speedLimit p M ^ L = schatten (recipSum p)⁻¹ M := by
  rw [speedLimit, ← Real.rpow_natCast, ← Real.rpow_mul (schatten_nonneg _ _),
    one_div_mul_cancel (by exact_mod_cast hL.ne'), Real.rpow_one]

/-- The widths `h 0` and `h L` are at least the rank by themselves. -/
theorem rank_le_width {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) (k : Fin (L + 1)) : svdK M ≤ h k := by
  rw [← (isCompactSVD_svd M).rank_eq]
  by_cases h0 : k = 0
  · rw [h0]; exact (Matrix.rank_le_card_width M).trans (by simp)
  · by_cases h1 : k = Fin.last L
    · rw [h1]; exact (Matrix.rank_le_card_height M).trans (by simp)
    · exact hw k h0 h1

/-- The choice of the vectors `f^l_i` in Section 3 of the written proof, for the target itself. -/
theorem exists_target_frame (hL : 0 < L) {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ}
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) :
    ∃ Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin (svdK M)) ℝ,
      IsSingularFrame M (fun i : Fin (svdK M) => sval M i) Q ∧
      M = dec (Q (Fin.last L)) (fun i : Fin (svdK M) => sval M i) (Q 0) := by
  have hC := isCompactSVD_svd M
  obtain ⟨Q, hQ, hQ0, hQL⟩ := exists_singular_frame hL hC (Function.Embedding.refl _) (rank_le_width hw)
  exact ⟨Q, hQ, by rw [hQ0, hQL]; exact hC.2.2.2.2⟩

/-- The numbers `θ_i = (s_i / ‖M‖_q) ^ q` with `q = 1/S` in Section 3 of the written proof. -/
theorem theta_spec {p : Fin L → ℝ≥0∞} (hp : ∀ l, p l ≠ 0) (hS : recipSum p ≠ 0) {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) :
    let θ : Fin (svdK M) → ℝ := fun i => (sval M i / schatten (recipSum p)⁻¹ M) ^ (1 / ∑ l, rcp (p l))
    (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1 ∧ ∀ i, schatten (recipSum p)⁻¹ M * θ i ^ ∑ l, rcp (p l) = sval M i := by
  intro θ
  have hN : 0 < schatten (recipSum p)⁻¹ M := schatten_pos (invS_ne_zero hp) hM
  have hSp := sum_rcp_pos hp hS
  have hq : 0 < 1 / ∑ l, rcp (p l) := one_div_pos.2 hSp
  have hpos : ∀ i : Fin (svdK M), 0 < sval M i := fun i => svdK_pos M i.2
  refine ⟨fun i => Real.rpow_pos_of_pos (div_pos (hpos i) hN) _, ?_, fun i => ?_⟩
  · have h1 := schatten_rpow (invS_ne_zero hp) (ENNReal.inv_ne_top.2 hS) M
    rw [invS_toReal hp, sum_sval_svd M (f := fun x => x ^ (1 / ∑ l, rcp (p l))) (Real.zero_rpow hq.ne')] at h1
    simp only [θ, fun i => Real.div_rpow (hpos i).le hN.le, ← Finset.sum_div]
    rw [← h1, div_self (Real.rpow_pos_of_pos hN _).ne']
  · simp only [θ]
    rw [← Real.rpow_mul (div_pos (hpos i) hN).le, one_div_mul_cancel hSp.ne', Real.rpow_one, mul_div_cancel₀ _ hN.ne']

/-- A ray that moves with speed at most one from zero to the target in the time `T_*`. For `S > 0` it is the tuple `X`
of Section 3 of the written proof. -/
theorem exists_ray (hL : 0 < L) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0)
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) :
    ∃ V : Layers h, (∀ l, schatten (p l) (lay V l) ≤ 1) ∧ speedLimit p M ^ L • net V = M := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  obtain ⟨Q, hQ, hMQ⟩ := exists_target_frame hL hw
  rw [speedLimit_pow hL]
  by_cases hS : recipSum p = 0
  · have hpt := recipSum_eq_zero.1 hS
    have hN : 0 < sval M 0 := svdK_pos M (svdK_pos_of_ne hM)
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    have hx : ∀ i : Fin (svdK M), 0 ≤ sval M i / sval M 0 := fun i => div_nonneg (sval_nonneg _ _) hN.le
    refine ⟨diagLayers Q fun _ i => (sval M i / sval M 0) ^ (1 / (L : ℝ)), fun l => ?_, ?_⟩
    · rw [lay_diagLayers, hpt, schatten_top, sval_zero_dec_le (hQ.1 _) (hQ.1 _)
        (fun i => Real.rpow_nonneg (hx i) _) zero_le_one]
      exact fun i => Real.rpow_le_one (hx i) ((div_le_one hN).2 (sval_antitone _ (Nat.zero_le _))) (by positivity)
    · rw [hS, ENNReal.inv_zero, schatten_top, net_diag hL hQ.1, ← dec_smul]
      conv_rhs => rw [hMQ]
      congr 1
      ext i
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul (hx i),
        one_div_mul_cancel hLr.ne', Real.rpow_one, mul_div_cancel₀ _ hN.ne']
  · obtain ⟨h1, h2, h3⟩ := theta_spec hp0 hS hM
    set θ : Fin (svdK M) → ℝ := fun i => (sval M i / schatten (recipSum p)⁻¹ M) ^ (1 / ∑ l, rcp (p l))
    refine ⟨diagLayers Q (wt p θ), fun l => schatten_wt_le hp (fun i => (h1 i).le) h2 (hQ.1 _) (hQ.1 _) l, ?_⟩
    rw [net_diag hL hQ.1, ← dec_smul]
    conv_rhs => rw [hMQ]
    congr 1
    ext i
    rw [prod_wt hL p (fun i => (h1 i).le), ite_eq_right (h1 i).ne', h3]

theorem Speed.ray {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) {V : Layers h} (hV : ∀ l, schatten (p l) (lay V l) ≤ 1)
    (ε T : ℝ) : Speed p fun t => min (ε + t) T • V := by
  intro s t _ hst l
  have h1 : 0 ≤ min (ε + t) T - min (ε + s) T := sub_nonneg.2 (min_le_min_right _ (by linarith))
  have e : lay (min (ε + t) T • V) l - lay (min (ε + s) T • V) l = (min (ε + t) T - min (ε + s) T) • lay V l := by
    rw [sub_smul]; rfl
  rw [e, schatten_smul (zero_lt_one.trans (hp l)).ne' h1]
  refine (mul_le_of_le_one_right h1 (hV l)).trans ?_
  have h2 := abs_min_sub_min_le_max (ε + t) T (ε + s) T
  rw [sub_self, abs_zero, add_sub_add_left_eq_sub, max_eq_left (abs_nonneg _), abs_of_nonneg (sub_nonneg.2 hst)] at h2
  exact (le_abs_self _).trans h2

/-- **`T_*` is the fastest conceivable time.** Let `L ≥ 2`, `M ≠ 0`, let all hidden widths be at least the rank
of `M`, and let `1 < p_l ≤ ∞` for every layer. Only the speed of the layers is restricted here; the paths need
not solve the flow.
1. If `‖W_l(0)‖_{p_l} ≤ ε` for every `l` and every layer moves with speed at most one in its norm, then
   `‖P(W(t))‖_{1/S} ≤ (ε + t) ^ L` for all `t ≥ 0`.
2. For `0 ≤ ε ≤ T_*`, the least time at which such a path can be at `M` is exactly `T_* - ε`. -/
theorem speed_limit {L : ℕ} (hL : 2 ≤ L) {h : Fin (L + 1) → ℕ}
    (M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ) (hM : M ≠ 0)
    (hw : ∀ k, k ≠ 0 → k ≠ Fin.last L → M.rank ≤ h k) (p : Fin L → ℝ≥0∞) (hp : ∀ l, 1 < p l) :
    (∀ (ε : ℝ) (W : ℝ → Layers h), IsPath W → HasUnitSpeed p W →
      (∀ l, schatten (p l) (Matrix.of (W 0 l)) ≤ ε) →
        ∀ t : ℝ, 0 ≤ t → schatten (recipSum p)⁻¹ (net (W t)) ≤ (ε + t) ^ L) ∧
    (∀ ε ∈ Icc 0 (speedLimit p M), IsLeast {T : ℝ | 0 ≤ T ∧ ∃ W : ℝ → Layers h, IsPath W ∧
      HasUnitSpeed p W ∧ (∀ l, schatten (p l) (Matrix.of (W 0 l)) ≤ ε) ∧ net (W T) = M}
        (speedLimit p M - ε)) := by
  have hL0 : 0 < L := by omega
  have key : ∀ (ε : ℝ) (W : ℝ → Layers h), IsPath W → HasUnitSpeed p W →
      (∀ l, schatten (p l) (Matrix.of (W 0 l)) ≤ ε) →
        ∀ t : ℝ, 0 ≤ t → schatten (recipSum p)⁻¹ (net (W t)) ≤ (ε + t) ^ L := fun ε W hW hu h0 t ht =>
    (speed_of_hasUnitSpeed hp hW hu).net_le hp h0 ht
  refine ⟨key, fun ε hε => ⟨⟨sub_nonneg.2 hε.2, ?_⟩, ?_⟩⟩
  · obtain ⟨V, hV, hnet⟩ := exists_ray hL0 hp hM hw
    have hS := Speed.ray hp hV ε (speedLimit p M)
    refine ⟨_, hS.isPath fun l => (zero_lt_one.trans (hp l)).ne', hS.hasUnitSpeed hp, fun l => ?_, ?_⟩
    · simp only [add_zero, min_eq_left hε.2]
      have e : schatten (p l) (Matrix.of ((ε • V) l)) = ε * schatten (p l) (lay V l) :=
        schatten_smul (zero_lt_one.trans (hp l)).ne' hε.1 (lay V l)
      rw [e]
      exact mul_le_of_le_one_right hε.1 (hV l)
    · simp only [add_sub_cancel, min_self]
      rw [net_smul, hnet]
  · rintro T' ⟨hT', W, hW, hu, h0, hM'⟩
    have h1 := key ε W hW hu h0 T' hT'
    rw [hM', ← speedLimit_pow hL0] at h1
    have h2 := (pow_le_pow_iff_left₀ (hε.1.trans hε.2) (add_nonneg hε.1 hT') hL0.ne').1 h1
    linarith

end SteepestDescentDeepLinearNetworksAttainsSpeed
