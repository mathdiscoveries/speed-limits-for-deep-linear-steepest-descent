/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SteepestDescentDeepLinearNetworksAttainsSpeed.Attained
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Gronwall
public import SteepestDescentDeepLinearNetworksAttainsSpeed.Equality

/-!
# In all other cases the speed limit is not attained

Section 4 of the written proof, for `L ≥ 2`, `M ≠ 0` and `1 < p_l ≤ ∞`. If `R ≤ 1`, some solution runs from zero weights
to `M` in the time `T_*`. If moreover `S = ∑ 1/p_l > 0`, equality in the product inequality fixes how every layer acts
on frames of singular vectors of `M` at the times `0 < t < T_*`, and the unique steepest direction of a layer with
finite exponent forces `S = 1/2` or equal nonzero singular values. If `S = 0`, every `p_l` is `∞`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace SteepestDescentDeepLinearNetworksAttainsSpeed

variable {L : ℕ} {h : Fin (L + 1) → ℕ}

/-- The argument with a norming functional in Section 4 of the written proof, for a layer with finite exponent. -/
theorem straight_of_tight {m n : ℕ} {p : ℝ≥0∞} (hp1 : 1 < p) (hp' : p ≠ ∞) {Y : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hY : ∀ s t : ℝ, 0 ≤ s → s ≤ t → schatten p (Y t - Y s) ≤ t - s) (hY0 : Y 0 = 0) {T : ℝ} (hT : 0 < T)
    (hYT : schatten p (Y T) = T) : ∃ V, ∀ t ∈ Ioc 0 T, Y t = t • V := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  obtain ⟨G, hG1, hG2⟩ := exists_norming hp1 (Y T)
  have hG0 : G ≠ 0 := by
    rintro rfl
    rw [frob_zero_left, hYT] at hG2
    exact hT.ne hG2
  refine ⟨sdir p G, fun t ht => ?_⟩
  have h1 : schatten p (Y t) ≤ t := by simpa [hY0] using hY 0 t le_rfl ht.1.le
  have h2 := frob_le_mul hp1 G (Y T - Y t)
  have h3 : dnorm p G * schatten p (Y T - Y t) ≤ 1 * (T - t) :=
    mul_le_mul hG1 (hY t T ht.1.le ht.2) (schatten_nonneg _ _) zero_le_one
  rw [frob_sub_right, hG2, hYT] at h2
  have h4 : t ≤ frob G (Y t) := by linarith
  have h5 : t⁻¹ • Y t = sdir p G := by
    refine eq_sdir hp1 hp' hG0 ?_ ?_
    · rw [schatten_smul hp0 (inv_pos.2 ht.1).le, inv_mul_le_iff₀ ht.1, mul_one]; exact h1
    · rw [frob_smul_right, le_inv_mul_iff₀ ht.1]
      nlinarith [ht.1]
  rw [← h5, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul]

theorem diag_le {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {c : ℝ} (hc : 0 < c) (hA : sval A 0 ≤ c)
    {X : Matrix (Fin n) (Fin k) ℝ} {Y : Matrix (Fin m) (Fin k) ℝ} (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1) (i : Fin k) :
    (Yᵀ * A * X) i i ≤ c := by
  have h1 : sval (c⁻¹ • A) 0 ≤ 1 := by
    have := schatten_smul (p := ∞) (by simp) (inv_pos.2 hc).le A
    rw [schatten_top, schatten_top] at this
    rw [this, inv_mul_le_iff₀ hc, mul_one]; exact hA
  have h2 := diag_le_one _ h1 hX hY i
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hc, mul_one] at h2
  exact h2

/-- The argument for a layer with exponent `∞` in Section 4 of the written proof. -/
theorem frame_of_tight {m n k : ℕ} {Y : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hY : ∀ s t : ℝ, 0 ≤ s → s ≤ t → schatten ∞ (Y t - Y s) ≤ t - s) (hY0 : Y 0 = 0) {T : ℝ}
    {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1)
    (hT : Y T * B = A * Matrix.diagonal fun _ => T) {u : ℝ} (hu : u ∈ Ioo 0 T) :
    Y u * B = A * Matrix.diagonal (fun _ => u) ∧ (Y u)ᵀ * A = B * Matrix.diagonal fun _ => u := by
  have h1 : sval (Y u) 0 ≤ u := by
    have := hY 0 u le_rfl hu.1.le
    rwa [hY0, sub_zero, sub_zero, schatten_top] at this
  refine rigid_frame _ hu.1.le h1 hB hA fun i => ?_
  have h2 := hY u T hu.1.le hu.2.le
  rw [schatten_top] at h2
  have h3 := diag_le _ (sub_pos.2 hu.2) h2 hB hA i
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Matrix.mul_assoc Aᵀ (Y T), hT, ← Matrix.mul_assoc, hA,
    Matrix.one_mul, Matrix.diagonal_apply_eq] at h3
  linarith

theorem dec_inj {m n k : ℕ} {A : Matrix (Fin m) (Fin k) ℝ} {B : Matrix (Fin n) (Fin k) ℝ} (hA : Aᵀ * A = 1)
    (hB : Bᵀ * B = 1) {a b : Fin k → ℝ} (hab : dec A a B = dec A b B) (i : Fin k) : a i = b i := by
  have h1 := congrArg (fun Z => Aᵀ * (Z * B)) hab
  simp only [dec_mul_frame hB, ← Matrix.mul_assoc, hA, Matrix.one_mul] at h1
  simpa using congrFun (congrFun h1 i) i

/-- A solution that starts at zero and is at `M` at the time `T_*`, if `R ≤ 1`. -/
theorem exists_tight_flow (hL : 2 ≤ L) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0) (hR : speedRatio p M ≤ 1) :
    ∃ Y : ℝ → Layers h, GFlow p M 1 Y ∧ Y 0 = 0 ∧ net (Y (speedLimit p M)) = M ∧
      ∀ l, schatten (p l) (lay (Y (speedLimit p M)) l) = speedLimit p M := by
  have hL0 : 0 < L := by omega
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  have hT := speedLimit_pos hp0 hM
  have hTL := speedLimit_pow hL0 p M
  have hm : 0 < schatten 2 M := schatten_pos (by norm_num) hM
  set T := speedLimit p M with hTd
  have hseq : ∀ n : ℕ, ∃ (ε : ℝ) (Wbar : Layers h) (W : ℝ → Layers h) (t : ℝ), ε ∈ Ioo 0 (1 / ((n : ℝ) + 1)) ∧
      UnitStart p Wbar ∧ Flow p M W ∧ W 0 = ε • Wbar ∧ 0 ≤ t ∧
      schatten 2 (M - net (W t)) ≤ 1 / ((n : ℝ) + 1) * schatten 2 M ∧ t < (1 + 1 / ((n : ℝ) + 1)) * T := by
    intro n
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    by_contra! hno
    have h1 : ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) ≤ speedRatio p M :=
      le_ratio hT (1 + 1 / ((n : ℝ) + 1)) (by positivity) ⟨1 / ((n : ℝ) + 1), hn, fun δ hδ =>
        ⟨1 / ((n : ℝ) + 1), hn, fun ε hε Wbar hWbar W hW hW0 t ht hhit =>
          hno ε Wbar W t hε hWbar hW hW0 ht (hhit.trans (mul_le_mul_of_nonneg_right hδ.2.le hm.le))⟩⟩
    have h2 := h1.trans hR
    rw [ENNReal.ofReal_le_one] at h2
    linarith
  choose ε Wbar W t hε hWbar hW hW0 ht hhit htT using hseq
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hε0 : Tendsto ε atTop (𝓝 0) := squeeze_zero (fun n => (hε n).1.le) (fun n => (hε n).2.le) hlim0
  have hstart : Tendsto (fun n => W n 0) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun n => layBound h * ε n) atTop (𝓝 (layBound h * 0)) := hε0.const_mul _
    rw [mul_zero] at h1
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h1
    refine norm_le_of_schatten hp0 (hε n).1.le fun l => ?_
    rw [hW0]
    exact start_le hp (hWbar n) (hε n).1.le l
  obtain ⟨φ, Y, hφ, hY, hY0, hlim⟩ := exists_limit_gflow hp M (c := fun _ => 1) tendsto_const_nhds
    (fun n => flow_iff_gflow.1 (hW n)) hstart
  have htb : ∀ n, t (φ n) ∈ Icc 0 (2 * T) := fun n => ⟨ht _, (htT _).le.trans (by
    have : 1 / ((φ n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (φ n)]
    nlinarith)⟩
  obtain ⟨t₀, ht₀, ψ, hψ, htlim⟩ := isCompact_Icc.tendsto_subseq htb
  have hS := hY.speed hp
  have hnetT : net (Y t₀) = M := by
    have h1 : Tendsto (fun n => W (φ (ψ n)) (t (φ (ψ n)))) atTop (𝓝 (Y t₀)) := by
      refine TendstoUniformlyOn.tendsto_comp (f := Y) (s := Icc 0 (2 * T)) ?_
        ((hS.continuousOn hp0).mono (fun x hx => hx.1) t₀ ht₀)
        (tendsto_nhdsWithin_iff.2 ⟨htlim, Eventually.of_forall fun n => htb _⟩)
      exact fun u hu => (hψ.tendsto_atTop).eventually ((hlim (2 * T)) u hu)
    have h2 := ((continuous_net (h := h)).tendsto _).comp h1
    have h3 : Tendsto (fun n => net (W (φ (ψ n)) (t (φ (ψ n))))) atTop (𝓝 M) := by
      intro O hO
      obtain ⟨ρ, hρ, hnear⟩ := near_of_schatten hO
      have h4 : Tendsto (fun n => 1 / ((φ (ψ n) : ℝ) + 1) * schatten 2 M) atTop (𝓝 (0 * schatten 2 M)) :=
        (hlim0.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)).mul_const _
      rw [zero_mul] at h4
      have h5 : ∀ᶠ n in atTop, net (W (φ (ψ n)) (t (φ (ψ n)))) ∈ O := by
        filter_upwards [h4.eventually (ge_mem_nhds hρ)] with n hn
        exact hnear _ ((hhit _).trans hn)
      exact h5
    exact tendsto_nhds_unique h2 h3
  have ht₀T : t₀ ≤ T := by
    have h1 : Tendsto (fun n => (1 + 1 / ((φ (ψ n) : ℝ) + 1)) * T) atTop (𝓝 ((1 + 0) * T)) :=
      ((hlim0.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)).const_add 1).mul_const _
    rw [add_zero, one_mul] at h1
    exact le_of_tendsto_of_tendsto htlim h1 (Eventually.of_forall fun n => (htT _).le)
  have hYle : ∀ u, 0 ≤ u → ∀ l, schatten (p l) (lay (Y u) l) ≤ u := fun u hu l => by
    have h1 := hS.schatten_le hp le_rfl hu l
    have h2 : lay (Y 0) l = 0 := by rw [hY0]; rfl
    rw [h2, schatten_zero (hp0 l)] at h1
    linarith
  have hprod : T ^ L ≤ ∏ l, schatten (p l) (lay (Y t₀) l) := by
    rw [hTL, ← hnetT]; exact schatten_net_le hp0 _
  have hall : ∀ l, T ≤ schatten (p l) (lay (Y t₀) l) := by
    intro l
    by_contra! hlt
    refine absurd hprod (not_le.2 ?_)
    have hpos : ∀ i ∈ Finset.univ, 0 < schatten (p i) (lay (Y t₀) i) := fun i _ => by
      refine schatten_pos (hp0 i) fun h0 => ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, schatten_zero (hp0 i)])] at hprod
      exact absurd hprod (not_le.2 (pow_pos hT L))
    calc ∏ l, schatten (p l) (lay (Y t₀) l) < ∏ _l : Fin L, T :=
          Finset.prod_lt_prod₀ hpos (fun i _ => (hYle t₀ ht₀.1 i).trans ht₀T) ⟨l, Finset.mem_univ l, hlt⟩
      _ = T ^ L := by simp
  have ht₀e : t₀ = T := le_antisymm ht₀T ((hall ⟨0, hL0⟩).trans (hYle t₀ ht₀.1 _))
  rw [ht₀e] at hnetT hall
  exact ⟨Y, hY, hY0, hnetT, fun l => le_antisymm (hYle T hT.le l) (hall l)⟩

/-- The behaviour of all layers on the singular vectors of `M` in Section 4 of the written proof. -/
theorem tight_acts {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l) (hS : recipSum p ≠ 0)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0) (hL0 : 0 < L) {Y : ℝ → Layers h} (hY : Speed p Y)
    (hY0 : Y 0 = 0) (hnet : net (Y (speedLimit p M)) = M)
    (hall : ∀ l, schatten (p l) (lay (Y (speedLimit p M)) l) = speedLimit p M) :
    ∃ Q : (j : Fin (L + 1)) → Matrix (Fin (h j)) (Fin (svdK M)) ℝ, (∀ j, (Q j)ᵀ * Q j = 1) ∧
      M = dec (Q (Fin.last L)) (fun i : Fin (svdK M) => sval M i) (Q 0) ∧
      ∀ u ∈ Ioo 0 (speedLimit p M),
        ActsOn (Y u) Q (fun l i => u * ((sval M i / schatten (recipSum p)⁻¹ M) ^ (1 / ∑ l, rcp (p l))) ^ rcp (p l)) ∧
        ∀ l, p l ≠ ∞ → lay (Y u) l = u • dec (Q l.succ)
          (fun i => ((sval M i / schatten (recipSum p)⁻¹ M) ^ (1 / ∑ l, rcp (p l))) ^ rcp (p l)) (Q l.castSucc) := by
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  have hT := speedLimit_pos hp0 hM
  have hTL := speedLimit_pow hL0 p M
  set T := speedLimit p M with hTd
  have hC : IsCompactSVD (net (Y T)) (svdU M) (fun i : Fin (svdK M) => sval M i) (svdV M) := by
    rw [hnet]; exact isCompactSVD_svd M
  obtain ⟨Q, hQ, hQ0, hQL, hact, hfin⟩ := product_equality hp0 hS (svdK_pos_of_ne hM) hC (by
    simp only [hall]; rw [hnet, ← hTL]; simp)
  rw [hnet] at hact hfin
  simp only [hall] at hact hfin
  refine ⟨Q, hQ, by rw [hQ0, hQL]; exact (isCompactSVD_svd M).2.2.2.2, fun u hu => ?_⟩
  have hlay0 : ∀ l, lay (Y 0) l = 0 := fun l => by rw [hY0]; rfl
  have key : ∀ l, p l ≠ ∞ → lay (Y u) l = u • dec (Q l.succ)
      (fun i => ((sval M i / schatten (recipSum p)⁻¹ M) ^ (1 / ∑ l, rcp (p l))) ^ rcp (p l)) (Q l.castSucc) := by
    intro l hl
    obtain ⟨V, hV⟩ := straight_of_tight (hp l) hl (Y := fun u => lay (Y u) l) (fun s t hs hst => hY s t hs hst l)
      (hlay0 l) hT (hall l)
    have h1 := (hV T ⟨hT, le_rfl⟩).symm.trans (hfin l hl)
    rw [dec_smul] at h1
    rw [← smul_right_injective _ hT.ne' h1]
    exact hV u ⟨hu.1, hu.2.le⟩
  refine ⟨fun l => ?_, key⟩
  by_cases hl : p l = ∞
  · have h1 : rcp (p l) = 0 := by rw [hl, rcp_top]
    have h2 := (hact l).1
    simp only [h1, Real.rpow_zero, mul_one] at h2 ⊢
    refine frame_of_tight (Y := fun u => lay (Y u) l) (fun s t hs hst => ?_) (hlay0 l) (hQ _) (hQ _) h2 hu
    rw [← hl]; exact hY s t hs hst l
  · rw [key l hl, ← dec_smul]
    exact ⟨dec_mul_frame (hQ _) _, by rw [dec_transpose, dec_mul_frame (hQ _)]⟩

/-- Section 4 of the written proof: `R ≤ 1` only in the three cases. -/
theorem case_of_ratio_le_one (hL : 2 ≤ L) {p : Fin L → ℝ≥0∞} (hp : ∀ l, 1 < p l)
    {M : Matrix (Fin (h (Fin.last L))) (Fin (h 0)) ℝ} (hM : M ≠ 0) (hR : speedRatio p M ≤ 1)
    (hS : recipSum p ≠ 0) (hS2 : recipSum p ≠ 1 / 2) :
    ∀ i j : ℕ, sval M i ≠ 0 → sval M j ≠ 0 → sval M i = sval M j := by
  have hL0 : 0 < L := by omega
  have hp0 : ∀ l, p l ≠ 0 := fun l => (zero_lt_one.trans (hp l)).ne'
  obtain ⟨Y, hY, hY0, hnet, hall⟩ := exists_tight_flow hL hp hM hR
  obtain ⟨Q, hQ, hMQ, hact⟩ := tight_acts hp hS hM hL0 (hY.speed hp) hY0 hnet hall
  have hT := speedLimit_pos hp0 hM
  have hTL := speedLimit_pow hL0 p M
  obtain ⟨hθ, -, hθs⟩ := theta_spec hp0 hS hM
  set θ : Fin (svdK M) → ℝ := fun i => (sval M i / schatten (recipSum p)⁻¹ M) ^ (1 / ∑ l, rcp (p l)) with hθd
  change ∀ u ∈ Ioo 0 (speedLimit p M), ActsOn (Y u) Q (fun l i => u * θ i ^ rcp (p l)) ∧
    ∀ l, p l ≠ ∞ → lay (Y u) l = u • dec (Q l.succ) (fun i => θ i ^ rcp (p l)) (Q l.castSucc) at hact
  set T := speedLimit p M with hTd
  rw [← hTL] at hθs
  -- a layer with finite exponent
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ ∞ := by
    by_contra! hno
    exact hS (recipSum_eq_zero.2 hno)
  obtain ⟨q, hq⟩ : ∃ q : ℝ≥0, (q : ℝ≥0∞) = p j := WithTop.ne_top_iff_exists.1 hj
  have hq1 : 1 < q := by have := hp j; rw [← hq] at this; exact ENNReal.one_lt_coe_iff.1 this
  have hqr : (1 : ℝ) < q := by exact_mod_cast hq1
  have hrj : rcp (p j) = 1 / (q : ℝ) := by rw [rcp_eq, ← hq]; rfl
  -- a time at which the velocity is a steepest direction
  obtain ⟨u, hu, hst⟩ : ∃ u ∈ Ioo 0 T, ∀ l, IsSteepest (p l) (res M 1 (Y u)) (Y u) l (velocity Y u l) := by
    have h1 := ae_Ioo_of_ae hY.2 le_rfl (b := T)
    by_contra! hno
    have h3 : ∀ᵐ u : ℝ, u ∉ Ioo 0 T := by
      filter_upwards [h1] with u hu hmem
      obtain ⟨l, hl⟩ := hno u hmem
      exact hl (hu hmem l)
    have h4 : volume (Ioo 0 T) = 0 := by
      have h5 := ae_iff.1 h3
      have h6 : {u : ℝ | ¬ u ∉ Ioo 0 T} = Ioo 0 T := by ext u; exact not_not
      rwa [h6] at h5
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h4
    linarith
  have hvel : Matrix.of (velocity Y u j) = dec (Q j.succ) (fun i => θ i ^ rcp (p j)) (Q j.castSucc) := by
    set V := dec (Q j.succ) (fun i => θ i ^ rcp (p j)) (Q j.castSucc)
    ext a b
    have h4 : HasDerivAt (fun s => Y s j a b) (V a b) u := by
      have h5 : HasDerivAt (fun s => s * V a b) (1 * V a b) u := (hasDerivAt_id u).mul_const _
      rw [one_mul] at h5
      refine h5.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
      exact congrFun (congrFun ((hact s hs).2 j hj) a) b
    exact h4.deriv
  -- the gradient of that layer
  have hSp := sum_rcp_pos hp0 hS
  set σ := ∑ l, rcp (p l) with hσ
  have hprodall : ∀ i, ∏ l, u * θ i ^ rcp (p l) = u ^ L * θ i ^ σ := fun i => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_sum_of_pos (hθ i)]
  have hprodj : ∀ i, ∏ l ∈ Finset.univ.erase j, u * θ i ^ rcp (p l) = u ^ (L - 1) * θ i ^ (σ - rcp (p j)) := fun i => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, ← Real.rpow_sum_of_pos (hθ i), hσ, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      add_sub_cancel_left]
  have hact' := hact u hu
  have hres : res M 1 (Y u) = dec (Q (Fin.last L)) (fun i => (T ^ L - u ^ L) * θ i ^ σ) (Q 0) := by
    rw [res, one_smul, hact'.1.net_eq (l := j) (by rw [hact'.2 j hj, ← dec_smul])]
    conv_lhs => lhs; rw [hMQ]
    rw [sub_eq_iff_eq_add, ← dec_add]
    congr 1
    ext i
    rw [hprodall, ← hθs i]; ring
  set κ := (T ^ L - u ^ L) * u ^ (L - 1) with hκd
  have hκ : 0 < κ := mul_pos (sub_pos.2 (pow_lt_pow_left₀ hu.2 hu.1.le hL0.ne')) (pow_pos hu.1 _)
  have hgrad : grad (res M 1 (Y u)) (Y u) j =
      dec (Q j.succ) (fun i => κ * θ i ^ (2 * σ - rcp (p j))) (Q j.castSucc) := by
    rw [hres, hact'.1.grad_eq]
    congr 1
    ext i
    rw [hprodj, hκd, show 2 * σ - rcp (p j) = σ + (σ - rcp (p j)) by ring, Real.rpow_add (hθ i)]; ring
  generalize rcp (p j) = r at hrj hgrad hvel hprodj
  have hg : ∀ i, 0 < κ * θ i ^ (2 * σ - r) := fun i => mul_pos hκ (Real.rpow_pos_of_pos (hθ i) _)
  have h1 := (isSteepest_iff _ _ _ _ _).1 (hst j)
  rw [hgrad, hvel, ← hq] at h1
  have h2 := (steepest_direction_unique (svdK_pos_of_ne hM) q hq1 (Q j.succ) _ (Q j.castSucc) (hQ _) (hQ _) hg _).1
    ⟨h1.1, fun Z hZ => h1.2 Z hZ⟩
  set C := ((∑ i, (κ * θ i ^ (2 * σ - r)) ^ ((q : ℝ) / (q - 1))) ^ (1 / (q : ℝ)))⁻¹
  have h3 : dec (Q j.succ) (fun i => θ i ^ r) (Q j.castSucc) =
      dec (Q j.succ) (fun i => C * (κ * θ i ^ (2 * σ - r)) ^ (1 / ((q : ℝ) - 1))) (Q j.castSucc) := by
    rw [dec_smul]; exact h2
  have h4 := dec_inj (hQ _) (hQ _) h3
  have hC0 : 0 < C := by
    have h5 := h4 ⟨0, svdK_pos_of_ne hM⟩
    have h6 := Real.rpow_pos_of_pos (hθ ⟨0, svdK_pos_of_ne hM⟩) (r)
    rw [h5] at h6
    exact pos_of_mul_pos_left h6 (Real.rpow_nonneg (hg _).le _)
  have hq0 : (0 : ℝ) < q - 1 := by linarith
  have h5 : ∀ i, θ i ^ (1 - 2 * σ) = C ^ ((q : ℝ) - 1) * κ := fun i => by
    have h6 := congrArg (fun x : ℝ => x ^ ((q : ℝ) - 1)) (h4 i)
    rw [Real.mul_rpow hC0.le (Real.rpow_nonneg (hg i).le _), ← Real.rpow_mul (hg i).le,
      one_div_mul_cancel hq0.ne', Real.rpow_one, ← Real.rpow_mul (hθ i).le] at h6
    have h7 : θ i ^ (1 - 2 * σ) * θ i ^ (2 * σ - r) = θ i ^ (r * ((q : ℝ) - 1)) := by
      rw [← Real.rpow_add (hθ i)]
      congr 1
      rw [hrj]; field_simp; ring
    rw [h6, ← mul_assoc] at h7
    exact mul_right_cancel₀ (Real.rpow_pos_of_pos (hθ i) _).ne' h7
  have hσ2 : 1 - 2 * σ ≠ 0 := by
    intro h0
    apply hS2
    have h6 := toReal_recipSum hp0
    rw [← hσ, show σ = 1 / 2 by linarith] at h6
    rw [← ENNReal.ofReal_toReal (recipSum_ne_top hp0), h6, ENNReal.ofReal_div_of_pos two_pos]
    simp
  have hconst : ∀ i j, θ i = θ j := fun i j =>
    (Real.rpow_left_inj (hθ i).le (hθ j).le hσ2).1 ((h5 i).trans (h5 j).symm)
  have hval : ∀ a, sval M a ≠ 0 → sval M a = T ^ L * θ ⟨0, svdK_pos_of_ne hM⟩ ^ σ := by
    intro a ha
    have hak : a < svdK M := by
      by_contra h0
      exact ha (svdK_zero M (not_lt.1 h0))
    rw [← hconst ⟨a, hak⟩]
    exact (hθs ⟨a, hak⟩).symm
  exact fun a b ha hb => (hval a ha).trans (hval b hb).symm

end SteepestDescentDeepLinearNetworksAttainsSpeed
