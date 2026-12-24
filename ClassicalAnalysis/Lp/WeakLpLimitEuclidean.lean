/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Lp.WeakLpLimit
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Weak limits of bounded families in `Lᵖ(ℝⁿ)`, `1 < p < ∞`

On a finite-dimensional real normed space `E` with an additive Haar measure `μ` (e.g. `ℝⁿ` with
Lebesgue measure), a family `(g_{i,k})` of real functions, `k` in any index type, with
`‖g_{i,k}‖_p ≤ M`, `1 < p < ∞`, has along an ultrafilter finer than a given filter a limit `h_k`
with `‖h_k‖_p ≤ 2M`, tested on `L^q`, `1/p + 1/q = 1`: `∫ ψ g_{i,k} dμ → ∫ ψ h_k dμ` for every
`ψ ∈ L^q(μ)` (`exists_ultrafilter_tendsto_integral_mul_euclidean`), the weak compactness of balls
of `Lᵖ(ℝⁿ)`.

## The argument

Fix an ultrafilter `U` finer than the filter. On every closed ball `B_R`, `R ∈ ℕ`, the compact case
(`exists_ultrafilter_tendsto_integral_mul_eLpNorm_le`, on the subtype `B_R` with the induced
measure) gives limits `H_{R,k}` with `‖H_{R,k}‖_{Lᵖ(B_R)} ≤ 2M` against bounded continuous
functions, along an ultrafilter finer than `U`, hence equal to `U`. Two limits `H_{R,k}`,
`H_{R',k}`, `R ≤ R'`, have the same integrals against smooth functions with compact support in the
open ball of radius `R`, so agree a.e. there
(`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`); `h_k(x)` is `H_{N,k}(x)` for the least
`N > ‖x‖`. The bound `‖h_k‖_p ≤ 2M` follows by monotone convergence over the balls, the limit
against continuous functions with compact support from the balls, and the limit against
`ψ ∈ L^q` by density (`MemLp.exists_hasCompactSupport_eLpNorm_sub_le`) and Hölder's inequality
with the uniform bounds.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ClassicalAnalysis

/-- **Hölder's inequality** for a real integral, `|∫ ψ g| ≤ ‖ψ‖_q C` when `‖g‖_p ≤ C`. -/
private theorem abs_integral_mul_le {p q : ℝ} (hpq : p.HolderConjugate q) {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {ψ g : α → ℝ}
    (hψ : MemLp ψ (ENNReal.ofReal q) μ) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hg : eLpNorm g (ENNReal.ofReal p) μ ≤ C) :
    |∫ x, ψ x * g x ∂μ| ≤ (eLpNorm ψ (ENNReal.ofReal q) μ).toReal * C.toReal := by
  have := hpq.symm.ennrealOfReal
  have hgm : MemLp g (ENNReal.ofReal p) μ := hg.trans_lt hC.lt_top
  have h : ‖∫ x, ψ x * g x ∂μ‖ₑ ≤ eLpNorm ψ (ENNReal.ofReal q) μ * C :=
    calc ‖∫ x, ψ x * g x ∂μ‖ₑ ≤ ∫⁻ x, ‖ψ x * g x‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ = eLpNorm (ψ • g) 1 μ := (eLpNorm_one_eq_lintegral_eNorm
          (hψ.aestronglyMeasurable.smul hgm.aestronglyMeasurable)).symm
      _ ≤ eLpNorm ψ (ENNReal.ofReal q) μ * eLpNorm g (ENNReal.ofReal p) μ :=
        eLpNorm_smul_le_mul_eLpNorm hψ.aestronglyMeasurable hgm.aestronglyMeasurable
      _ ≤ _ := by gcongr
  calc |∫ x, ψ x * g x ∂μ| = ‖∫ x, ψ x * g x ∂μ‖ₑ.toReal := by rw [toReal_eNorm, Real.norm_eq_abs]
    _ ≤ (eLpNorm ψ (ENNReal.ofReal q) μ * C).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top hψ.eLpNorm_ne_top hC) h
    _ = _ := ENNReal.toReal_mul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {p q : ℝ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The compact case on a compact set `s`, along a given ultrafilter: limits `H_k` with
`‖H_k‖_{Lᵖ(s)} ≤ 2M` of `∫_s ψ g_{i,k}` for bounded continuous `ψ`. -/
private theorem exists_tendsto_setIntegral_mul_of_isCompact (hpq : p.HolderConjugate q)
    {ι : Type*} (U : Ultrafilter ι) {κ : Type*} (g : ι → κ → E → ℝ)
    (hg : ∀ i k, Measurable (g i k)) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hb : ∀ i k, eLpNorm (g i k) (ENNReal.ofReal p) μ ≤ M) {s : Set E} (hs : IsCompact s)
    (hsm : MeasurableSet s) :
    ∃ H : κ → E → ℝ, (∀ k, Measurable (H k) ∧
      eLpNorm (H k) (ENNReal.ofReal p) (μ.restrict s) ≤ 2 * M) ∧
      ∀ k (ψ : E →ᵇ ℝ), Tendsto (fun i => ∫ x in s, ψ x * g i k x ∂μ) U
        (𝓝 (∫ x in s, ψ x * H k x ∂μ)) := by
  have : CompactSpace s := isCompact_iff_compactSpace.1 hs
  have he : MeasurableEmbedding (Subtype.val : s → E) := MeasurableEmbedding.subtype_coe hsm
  set ν : Measure s := μ.comap Subtype.val
  have : IsFiniteMeasure ν := ⟨by
    rw [he.comap_apply, image_univ, Subtype.range_coe]; exact hs.measure_lt_top⟩
  have hmap : ν.map Subtype.val = μ.restrict s := map_comap_subtype_coe hsm μ
  have hnorm : ∀ f : E → ℝ, Measurable f →
      eLpNorm (f ∘ Subtype.val) (ENNReal.ofReal p) ν =
        eLpNorm f (ENNReal.ofReal p) (μ.restrict s) := fun f hf => by
    rw [← hmap]; exact (eLpNorm_map_measure hf.aestronglyMeasurable he.measurable.aemeasurable).symm
  obtain ⟨U', hU', h, hh, hlim⟩ := exists_ultrafilter_tendsto_integral_mul_eLpNorm_le (μ := ν) hpq
    (U : Filter ι) (fun i k => g i k ∘ Subtype.val) (fun i k => (hg i k).comp he.measurable) hM
    (fun i k => (hnorm _ (hg i k)).trans_le ((eLpNorm_restrict_le _ _ _ _).trans (hb i k)))
  obtain rfl := Ultrafilter.eq_of_le hU'
  have hHm : ∀ k, Measurable (Function.extend Subtype.val (h k) 0) := fun k =>
    he.measurable_extend (hh k).1 measurable_const
  have hext : ∀ k, Function.extend Subtype.val (h k) 0 ∘ Subtype.val = h k := fun k =>
    funext fun x => Subtype.val_injective.extend_apply _ _ x
  refine ⟨fun k => Function.extend Subtype.val (h k) 0, fun k => ⟨hHm k, ?_⟩, fun k ψ => ?_⟩
  · rw [← hnorm _ (hHm k), hext]; exact (hh k).2
  · have h1 := hlim k (ψ.compContinuous ⟨Subtype.val, continuous_subtype_val⟩)
    have h2 : ∫ x in s, ψ x * Function.extend Subtype.val (h k) 0 x ∂μ =
        ∫ x, ψ.compContinuous ⟨Subtype.val, continuous_subtype_val⟩ x * h k x ∂ν := by
      rw [← integral_subtype_comap hsm]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp
    rw [h2]
    refine h1.congr fun i => ?_
    exact integral_subtype_comap hsm (fun x => ψ x * g i k x)

/-- **Weak limits of bounded families in `Lᵖ(ℝⁿ)`, `1 < p < ∞`, tested on `L^q`**: on a
finite-dimensional real normed space with an additive Haar measure `μ` (e.g. `ℝⁿ` with Lebesgue
measure), a family `g_i` of `κ`-indexed real functions with `‖g_{i,k}‖_p ≤ M` has, along an
ultrafilter finer than any given filter, a limit `h` with `‖h_k‖_p ≤ 2M`:
`∫ ψ g_{i,k} → ∫ ψ h_k` for every `ψ ∈ L^q`, `1/p + 1/q = 1`. The limits on the closed balls
(`exists_ultrafilter_tendsto_integral_mul_eLpNorm_le`) agree a.e. on overlaps and glue; `L^q` is
reached from continuous functions with compact support by density and Hölder's inequality. -/
theorem exists_ultrafilter_tendsto_integral_mul_euclidean (hpq : p.HolderConjugate q)
    {ι : Type*} (l : Filter ι) [l.NeBot] {κ : Type*} (g : ι → κ → E → ℝ)
    (hg : ∀ i k, Measurable (g i k)) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hb : ∀ i k, eLpNorm (g i k) (ENNReal.ofReal p) μ ≤ M) :
    ∃ U : Ultrafilter ι, (U : Filter ι) ≤ l ∧ ∃ h : κ → E → ℝ,
      (∀ k, Measurable (h k) ∧ MemLp (h k) (ENNReal.ofReal p) μ ∧
        eLpNorm (h k) (ENNReal.ofReal p) μ ≤ 2 * M) ∧
      ∀ k (ψ : E → ℝ), MemLp ψ (ENNReal.ofReal q) μ →
        Tendsto (fun i => ∫ x, ψ x * g i k x ∂μ) U (𝓝 (∫ x, ψ x * h k x ∂μ)) := by
  classical
  have hp0 : 0 < p := hpq.pos
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hpq.lt.le
  have hM2 : 2 * M ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hM
  set U : Ultrafilter ι := Ultrafilter.of l
  choose H hH hlimH using fun R : ℕ => exists_tendsto_setIntegral_mul_of_isCompact (μ := μ) hpq U
    g hg hM hb (isCompact_closedBall (0 : E) R) measurableSet_closedBall
  -- integrability of `H_{R,k}` on smaller balls
  have hint : ∀ R R' : ℕ, R ≤ R' → ∀ k, IntegrableOn (H R' k) (closedBall (0 : E) R) μ := by
    intro R R' hRR' k
    have : IsFiniteMeasure (μ.restrict (closedBall (0 : E) R)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    refine MemLp.integrable hp1 ((eLpNorm_mono_measure _ (Measure.restrict_mono
      (closedBall_subset_closedBall (Nat.cast_le.2 hRR')) le_rfl)).trans_lt
      ((hH R' k).2.trans_lt hM2.lt_top))
  -- the limit against continuous functions vanishing off a smaller ball
  have hcont : ∀ (R R' : ℕ), R ≤ R' → ∀ k (φ : E → ℝ), Continuous φ →
      (∀ x, x ∉ closedBall (0 : E) R → φ x = 0) →
      Integrable (fun x => φ x * H R' k x) μ ∧
        Tendsto (fun i => ∫ x, φ x * g i k x ∂μ) U (𝓝 (∫ x, φ x * H R' k x ∂μ)) := by
    intro R R' hRR' k φ hφ hφ0
    have hsub : closedBall (0 : E) R ⊆ closedBall 0 R' :=
      closedBall_subset_closedBall (Nat.cast_le.2 hRR')
    have hφ0' : ∀ x, x ∉ closedBall (0 : E) R' → φ x = 0 := fun x hx =>
      hφ0 x fun h => hx (hsub h)
    obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support
      (HasCompactSupport.intro (isCompact_closedBall (0 : E) R) hφ0)
    refine ⟨?_, ?_⟩
    · refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := closedBall (0 : E) R') ?_
        fun x hx => by rw [hφ0' x hx, zero_mul]
      exact (hint R' R' le_rfl k).bdd_mul hφ.aestronglyMeasurable (Eventually.of_forall hC)
    · have h := hlimH R' k (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ C hC)
      simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hx => by rw [hφ0' x hx, zero_mul]] at h
      exact h.congr fun i => setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hx => by rw [hφ0' x hx, zero_mul]
  -- the limits on two balls agree a.e. on the smaller one
  have hcons : ∀ R R' : ℕ, ∀ k, ∀ᵐ x ∂μ, R ≤ R' → x ∈ ball (0 : E) R → H R k x = H R' k x := by
    intro R R' k
    rcases le_or_gt R R' with hRR' | hRR'
    · have hloc : LocallyIntegrableOn (fun x => H R k x - H R' k x) (ball (0 : E) R) μ :=
        (((hint R R le_rfl k).sub (hint R R' hRR' k)).mono_set
          ball_subset_closedBall).locallyIntegrableOn
      have h0 := isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
        fun φ hφd hφc hφs => by
          have hφ0 : ∀ x, x ∉ closedBall (0 : E) R → φ x = 0 := fun x hx =>
            image_eq_zero_of_notMem_tsupport fun h => hx (ball_subset_closedBall (hφs h))
          obtain ⟨hi1, hl1⟩ := hcont R R le_rfl k φ hφd.continuous hφ0
          obtain ⟨hi2, hl2⟩ := hcont R R' hRR' k φ hφd.continuous hφ0
          simp only [smul_eq_mul, mul_sub]
          rw [integral_sub hi1 hi2, tendsto_nhds_unique hl1 hl2, sub_self]
      filter_upwards [h0] with x hx _ hxR
      exact sub_eq_zero.1 (hx hxR)
    · exact Eventually.of_forall fun x h => absurd h (not_le.2 hRR')
  -- the glued limit
  have hex : ∀ x : E, ∃ n : ℕ, ‖x‖ < n := fun x => exists_nat_gt ‖x‖
  set h : κ → E → ℝ := fun k x => H (Nat.find (hex x)) k x
  have hhm : ∀ k, Measurable (h k) := fun k =>
    Measurable.find (p := fun n x => ‖x‖ < n) (fun n => (hH n k).1)
      (fun n => measurableSet_lt measurable_norm measurable_const) hex
  have hae : ∀ k (R : ℕ), ∀ᵐ x ∂μ, x ∈ ball (0 : E) R → h k x = H R k x := by
    intro k R
    have hall : ∀ᵐ x ∂μ, ∀ m : ℕ, m ≤ R → x ∈ ball (0 : E) m → H m k x = H R k x :=
      ae_all_iff.2 fun m => hcons m R k
    filter_upwards [hall] with x hx hxR
    rw [mem_ball_zero_iff] at hxR
    exact hx _ (Nat.find_min' (hex x) hxR) (mem_ball_zero_iff.2 (Nat.find_spec (hex x)))
  -- the bound
  have hhb : ∀ k, eLpNorm (h k) (ENNReal.ofReal p) μ ≤ 2 * M := by
    intro k
    have hpow : ∀ (f : E → ℝ) (ν : Measure E), Measurable f →
        (eLpNorm f (ENNReal.ofReal p) ν ≤ 2 * M ↔ ∫⁻ x, ‖f x‖ₑ ^ p ∂ν ≤ (2 * M) ^ p) :=
      fun f ν hf => by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
          hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, one_div,
          ENNReal.rpow_inv_le_iff hp0]
    have hball : ∀ R : ℕ, eLpNorm (h k) (ENNReal.ofReal p) (μ.restrict (ball (0 : E) R)) ≤
        2 * M := fun R =>
      calc eLpNorm (h k) (ENNReal.ofReal p) (μ.restrict (ball (0 : E) R))
          = eLpNorm (H R k) (ENNReal.ofReal p) (μ.restrict (ball (0 : E) R)) :=
            eLpNorm_congr_ae ((ae_restrict_iff' measurableSet_ball).2 (hae k R))
        _ ≤ eLpNorm (H R k) (ENNReal.ofReal p) (μ.restrict (closedBall (0 : E) R)) :=
            eLpNorm_mono_measure _ (Measure.restrict_mono ball_subset_closedBall le_rfl)
        _ ≤ 2 * M := (hH R k).2
    rw [hpow _ _ (hhm k), ← setLIntegral_univ, ← iUnion_ball_nat (0 : E),
      setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun a b hab =>
        ball_subset_ball (Nat.cast_le.2 hab))]
    exact iSup_le fun R => (hpow _ _ (hhm k)).1 (hball R)
  refine ⟨U, Ultrafilter.of_le l, h, fun k => ⟨hhm k, (hhb k).trans_lt hM2.lt_top, hhb k⟩,
    fun k ψ hψ => ?_⟩
  -- the limit against continuous functions with compact support
  have hcpt : ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun i => ∫ x, φ x * g i k x ∂μ) U (𝓝 (∫ x, φ x * h k x ∂μ)) := by
    intro φ hφ hφs
    obtain ⟨r, hr⟩ := hφs.isCompact.isBounded.subset_closedBall (0 : E)
    obtain ⟨R, hR⟩ := exists_nat_ge r
    have hφ0 : ∀ x, x ∉ closedBall (0 : E) R → φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (closedBall_subset_closedBall hR (hr h))
    have hl := (hcont R (R + 1) (Nat.le_succ R) k φ hφ hφ0).2
    refine hl.trans (le_of_eq (congrArg 𝓝 (integral_congr_ae ?_)))
    filter_upwards [hae k (R + 1)] with x hx
    by_cases hxR : x ∈ closedBall (0 : E) R
    · rw [hx (closedBall_subset_ball (by push_cast; linarith) hxR)]
    · rw [hφ0 x hxR, zero_mul, zero_mul]
  -- density and Hölder
  have hgL : ∀ i, eLpNorm (g i k) (ENNReal.ofReal p) μ ≤ 2 * M := fun i =>
    (hb i k).trans (le_mul_of_one_le_left zero_le (by norm_num))
  have hgm : ∀ i, MemLp (g i k) (ENNReal.ofReal p) μ := fun i => (hgL i).trans_lt hM2.lt_top
  have hhL : MemLp (h k) (ENNReal.ofReal p) μ := (hhb k).trans_lt hM2.lt_top
  have := hpq.symm.ennrealOfReal
  set C := (2 * M).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (3 * (C + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨φ, hφs, hψφ, hφc, hφm⟩ := hψ.exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 hδ).ne'
  have hd : (eLpNorm (ψ - φ) (ENNReal.ofReal q) μ).toReal ≤ δ :=
    ENNReal.toReal_le_of_le_ofReal hδ.le hψφ
  have hψφm : MemLp (ψ - φ) (ENNReal.ofReal q) μ := hψ.sub hφm
  have hδC : δ * C < ε / 3 := by
    have h3 : δ * (C + 1) = ε / 3 := by
      simp only [δ]; field_simp
    nlinarith
  filter_upwards [Metric.tendsto_nhds.1 (hcpt φ hφc hφs) (ε / 3) (by positivity)] with i hi
  have hsplit : ∫ x, ψ x * g i k x ∂μ - ∫ x, ψ x * h k x ∂μ =
      ∫ x, (ψ - φ) x * g i k x ∂μ + (∫ x, φ x * g i k x ∂μ - ∫ x, φ x * h k x ∂μ) -
        ∫ x, (ψ - φ) x * h k x ∂μ := by
    simp only [Pi.sub_apply, sub_mul]
    have hi : ∀ (a : E → ℝ) (b : E → ℝ), MemLp a (ENNReal.ofReal q) μ →
        MemLp b (ENNReal.ofReal p) μ → Integrable (fun x => a x * b x) μ :=
      fun a b ha hb => ha.integrable_mul hb
    rw [integral_sub (hi _ _ hψ (hgm i)) (hi _ _ hφm (hgm i)),
      integral_sub (hi _ _ hψ hhL) (hi _ _ hφm hhL)]
    ring
  have e1 := abs_integral_mul_le hpq hψφm hM2 (hgL i)
  have e2 := abs_integral_mul_le hpq hψφm hM2 (hhb k)
  rw [Real.dist_eq] at hi ⊢
  rw [hsplit]
  calc |∫ x, (ψ - φ) x * g i k x ∂μ + (∫ x, φ x * g i k x ∂μ - ∫ x, φ x * h k x ∂μ) -
        ∫ x, (ψ - φ) x * h k x ∂μ|
      ≤ |∫ x, (ψ - φ) x * g i k x ∂μ| + |∫ x, φ x * g i k x ∂μ - ∫ x, φ x * h k x ∂μ| +
        |∫ x, (ψ - φ) x * h k x ∂μ| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ < ε := by nlinarith [mul_le_mul_of_nonneg_right hd hC]

end ClassicalAnalysis
