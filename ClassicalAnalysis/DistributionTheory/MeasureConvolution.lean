/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.CompactConvolution
public import ClassicalAnalysis.DistributionTheory.MeasureTestFunction

/-!
# The convolution of a locally integrable function with a measure of compact support

For `f` locally integrable on a finite-dimensional real space `E` with an additive Haar measure
`μ`, and `ρ` a finite measure carried by a compact set `K`, the function `x ↦ ∫ f(x − t) dρ(t)`
[DB79, §4, p. 28]:

* `ae_integrable_comp_sub` — `t ↦ f(x − t)` is `ρ`-integrable for almost every `x`;
* `locallyIntegrable_integral_comp_sub` — `x ↦ ∫ f(x − t) dρ(t)` is locally integrable
  (Tonelli: on a compact `L` only `f` on the compact `L − K` is seen);
* `distConv_ofFun_measure` — it is the convolution `f ∗ ρ` of the distributions of `f` and `ρ`
  ([Sch66, VI §3, p. 157], Fubini);
* `continuousOn_integral_comp_sub_compl` — it is continuous off `K` when `f` is continuous off `0`
  (dominated convergence);
* `integral_eq_of_forall_contDiff_tsupport_subset` — two finite measures that agree on the smooth
  functions with compact support in an open `U` agree on every function with compact support in
  `U` (`ψ` replaced by `χψ`, `χ` a cut-off of `supp ψ` in `U`, and the finite measures `χρᵢ`
  compared by `ext_of_forall_integral_contDiff_eq`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric TopologicalSpace MeasureTheory
open scoped Distributions ContDiff Pointwise ENNReal NNReal

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Convolution

variable (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : Measure E} [IsFiniteMeasure ρ] {K : Set E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [IsFiniteMeasure ρ] in
theorem ae_mem_of_measure_compl_eq_zero (hρK : ρ Kᶜ = 0) : ∀ᵐ t ∂ρ, t ∈ K :=
  (measure_eq_zero_iff_ae_notMem.1 hρK).mono fun t ht => by simpa using ht

omit [NormedSpace ℝ F] in
/-- The truncation `(x, t) ↦ (1_{L − K} f)(x − t)` is integrable for `μ × ρ`. -/
theorem integrable_indicator_comp_sub_prod {f : E → F} (hf : LocallyIntegrable f μ)
    (hfm : StronglyMeasurable f) (hK : IsCompact K) {L : Set E} (hL : IsCompact L) :
    Integrable (fun p : E × E => (L - K).indicator f (p.1 - p.2)) (μ.prod ρ) := by
  set fL := (L - K).indicator f
  have hLK := isCompact_sub hL hK
  have hfL : Integrable fL μ :=
    (integrable_indicator_iff hLK.measurableSet).2 (hf.integrableOn_isCompact hLK)
  refine (integrable_prod_iff' ?_).2 ⟨Eventually.of_forall fun t => hfL.comp_sub_right t, ?_⟩
  · exact ((hfm.indicator hLK.measurableSet).comp_measurable measurable_sub).aestronglyMeasurable
  · have : ∀ t, ∫ x, ‖fL (x - t)‖ ∂μ = ∫ x, ‖fL x‖ ∂μ := fun t =>
      integral_sub_right_eq_self (fun x => ‖fL x‖) t
    simp_rw [this]
    exact integrable_const _

omit [NormedSpace ℝ F] in
/-- **`t ↦ f(x − t)` is `ρ`-integrable for almost every `x`.** -/
theorem ae_integrable_comp_sub {f : E → F} (hf : LocallyIntegrable f μ)
    (hfm : StronglyMeasurable f) (hK : IsCompact K) (hρK : ρ Kᶜ = 0) :
    ∀ᵐ x ∂μ, Integrable (fun t => f (x - t)) ρ := by
  have hρae := ae_mem_of_measure_compl_eq_zero hρK
  have h : ∀ N : ℕ, ∀ᵐ x ∂μ, x ∈ closedBall (0 : E) N → Integrable (fun t => f (x - t)) ρ := by
    intro N
    filter_upwards [(integrable_indicator_comp_sub_prod μ hf hfm hK (ρ := ρ)
      (isCompact_closedBall (0 : E) N)).prod_right_ae] with x hx hxL
    refine hx.congr ?_
    filter_upwards [hρae] with t ht
    exact indicator_of_mem (show x - t ∈ closedBall (0 : E) N - K from ⟨x, hxL, t, ht, rfl⟩) f
  filter_upwards [ae_all_iff.2 h] with x hx
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  exact hx N (mem_closedBall_zero_iff.2 hN)

/-- **`x ↦ ∫ f(x − t) dρ(t)` is locally integrable.** -/
theorem locallyIntegrable_integral_comp_sub {f : E → F}
    (hf : LocallyIntegrable f μ) (hfm : StronglyMeasurable f) (hK : IsCompact K)
    (hρK : ρ Kᶜ = 0) : LocallyIntegrable (fun x => ∫ t, f (x - t) ∂ρ) μ := by
  have hρae := ae_mem_of_measure_compl_eq_zero hρK
  refine (locallyIntegrable_iff (μ := μ)).2 fun L hL => ?_
  have h := (integrable_indicator_comp_sub_prod μ hf hfm hK (ρ := ρ) hL).integral_prod_left
  refine (h.integrableOn (s := L)).congr_fun (fun x hx => ?_) hL.measurableSet
  refine integral_congr_ae ?_
  filter_upwards [hρae] with t ht
  exact indicator_of_mem (show x - t ∈ L - K from ⟨x, hx, t, ht, rfl⟩) f

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A finite measure carried by a closed set `K` is supported in `K` as a distribution. -/
theorem dsupport_ofFun_measure_subset (hK : IsClosed K) (hρK : ρ Kᶜ = 0) :
    Distribution.dsupport (Distribution.ofFun (⊤ : Opens E) (fun _ => (1 : ℝ)) ρ ⊤) ⊆ K := by
  intro x hx
  refine (Distribution.mem_dsupport_iff x).1 hx K (fun φ hφ => ?_) hK
  rw [Distribution.ofFun_apply (locallyIntegrableOn_const _)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_mem_of_measure_compl_eq_zero hρK] with y hy
  simp [image_eq_zero_of_notMem_tsupport fun h => hφ h hy]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A finite measure carried by a compact set has compact support as a distribution. -/
theorem isCompact_dsupport_ofFun_measure (hK : IsCompact K) (hρK : ρ Kᶜ = 0) :
    IsCompact (Distribution.dsupport (Distribution.ofFun (⊤ : Opens E) (fun _ => (1 : ℝ)) ρ ⊤)) :=
  hK.of_isClosed_subset Distribution.isClosed_dsupport
    (dsupport_ofFun_measure_subset hK.isClosed hρK)

/-- **`f ∗ ρ` as distributions is the function `x ↦ ∫ f(x − t) dρ(t)`** [Sch66, VI §3, p. 157],
for `f` locally integrable and `ρ` a finite measure carried by a compact set. -/
theorem distConv_ofFun_measure {f : E → ℝ} (hf : LocallyIntegrable f μ)
    (hfm : StronglyMeasurable f) (hK : IsCompact K) (hρK : ρ Kᶜ = 0) :
    distConv (Distribution.ofFun (⊤ : Opens E) f μ ⊤)
        (Distribution.ofFun (⊤ : Opens E) (fun _ => (1 : ℝ)) ρ ⊤) =
      Distribution.ofFun (⊤ : Opens E) (fun x => ∫ t, f (x - t) ∂ρ) μ ⊤ := by
  have hρae := ae_mem_of_measure_compl_eq_zero hρK
  have hloc := locallyIntegrable_integral_comp_sub μ hf hfm hK hρK
  have hTK := dsupport_ofFun_measure_subset (ρ := ρ) hK.isClosed hρK
  have hTc : IsCompact (Distribution.dsupport
      (Distribution.ofFun (⊤ : Opens E) (fun _ => (1 : ℝ)) ρ ⊤)) :=
    hK.of_isClosed_subset Distribution.isClosed_dsupport hTK
  have hfloc : LocallyIntegrableOn f (⊤ : Opens E) μ := by
    simpa using hf.locallyIntegrableOn univ
  obtain ⟨V, hV, hKV, hχ⟩ := compactCutoff_spec hK
  ext φ
  rw [distConv_apply_of_cutoff _ hTc hV (hTK.trans hKV) hχ,
    Distribution.ofFun_apply (locallyIntegrableOn_const _),
    Distribution.ofFun_apply (by simpa using hloc.locallyIntegrableOn univ)]
  set KL := tsupport φ
  have hKL : IsCompact KL := φ.hasCompactSupport.isCompact
  set fL := (KL - K).indicator f
  -- the left side
  have hleft : ∀ᵐ y ∂ρ, (cutoffConvTest (Distribution.ofFun (⊤ : Opens E) f μ ⊤)
      (compactCutoff hK) φ) y • (1 : ℝ) = ∫ x, φ (x + y) * fL x ∂μ := by
    filter_upwards [hρae] with y hy
    rw [cutoffConvTest_apply, hχ y (hKV hy), one_mul, smul_eq_mul, mul_one,
      Distribution.ofFun_apply hfloc]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x + y ∈ KL
    · simp only [testTranslate_apply, smul_eq_mul, fL]
      rw [indicator_of_mem (show x ∈ KL - K from ⟨x + y, hx, y, hy, add_sub_cancel_right x y⟩)]
    · simp [testTranslate_apply, image_eq_zero_of_notMem_tsupport hx]
  rw [integral_congr_ae hleft]
  -- the right side
  have hright : ∀ z, φ z • ∫ t, f (z - t) ∂ρ = ∫ t, φ z * fL (z - t) ∂ρ := by
    intro z
    by_cases hz : z ∈ KL
    · rw [integral_const_mul, smul_eq_mul]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hρae] with t ht
      exact (indicator_of_mem (show z - t ∈ KL - K from ⟨z, hz, t, ht, rfl⟩) f).symm
    · simp [image_eq_zero_of_notMem_tsupport hz]
  simp_rw [hright]
  -- Fubini
  have hP := integrable_indicator_comp_sub_prod μ hf hfm hK (ρ := ρ) hKL
  obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hint : Integrable (Function.uncurry fun z t => φ z * fL (z - t)) (μ.prod ρ) := by
    refine (hP.norm.const_mul C).mono' ((φ.continuous.comp continuous_fst).aestronglyMeasurable.mul
      hP.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC p.1) (norm_nonneg _)
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [← integral_add_right_eq_self (μ := μ) (fun x => φ x * fL (x - t)) t]
  simp [add_sub_cancel_right]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
/-- A function continuous off `0` is bounded on the shell `r ≤ ‖z‖ ≤ R`. -/
theorem exists_bound_of_continuousOn_compl_zero [ProperSpace E] {f : E → F}
    (hf : ContinuousOn f {0}ᶜ) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ C, ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ R → ‖f z‖ ≤ C := by
  have hA : IsCompact (closedBall (0 : E) R ∩ (ball 0 r)ᶜ) :=
    (isCompact_closedBall 0 R).inter_right isOpen_ball.isClosed_compl
  obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn (hf.mono fun z hz => by
    have : r ≤ ‖z‖ := by simpa using hz.2
    simp only [mem_compl_iff, mem_singleton_iff]
    rintro rfl
    simp at this; linarith)
  exact ⟨C, fun z h1 h2 => hC z ⟨mem_closedBall_zero_iff.2 h2, by simpa using h1⟩⟩

/-- **`x ↦ ∫ f(x − t) dρ(t)` is continuous off `K`** when `f` is continuous off `0`. -/
theorem continuousOn_integral_comp_sub_compl [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] {f : E → F} (hf : ContinuousOn f {0}ᶜ)
    (hK : IsCompact K) (hρK : ρ Kᶜ = 0) : ContinuousOn (fun x => ∫ t, f (x - t) ∂ρ) Kᶜ := by
  have hfm : Measurable f := measurable_of_continuousOn_compl_singleton 0 hf
  have hρae := ae_mem_of_measure_compl_eq_zero hρK
  intro x₀ hx₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl x₀ hx₀
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := exists_bound_of_continuousOn_compl_zero hf (half_pos hε) (‖x₀‖ + ε + M)
  have hnear : ∀ x ∈ ball x₀ (ε / 2), ∀ t ∈ K, ε / 2 ≤ ‖x - t‖ ∧ ‖x - t‖ ≤ ‖x₀‖ + ε + M := by
    intro x hx t ht
    have hxt : ε ≤ dist x₀ t := by
      by_contra h
      exact hball (mem_ball'.2 (lt_of_not_ge h)) ht
    have hx' : dist x x₀ < ε / 2 := hx
    have htM : ‖t‖ ≤ M := mem_closedBall_zero_iff.1 (hM ht)
    constructor
    · rw [← dist_eq_norm]
      linarith [dist_triangle x₀ x t, dist_comm x x₀]
    · calc ‖x - t‖ ≤ ‖x‖ + ‖t‖ := norm_sub_le x t
        _ ≤ (‖x₀‖ + ε) + M := by
          gcongr
          have := norm_sub_le_norm_sub_add_norm_sub x x₀ 0
          rw [sub_zero, sub_zero] at this
          rw [dist_eq_norm] at hx'
          linarith
        _ = ‖x₀‖ + ε + M := rfl
  refine (continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_).continuousWithinAt
  · exact Eventually.of_forall fun x =>
      (hfm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds x₀ (half_pos hε)] with x hx
    filter_upwards [hρae] with t ht
    exact hC _ (hnear x hx t ht).1 (hnear x hx t ht).2
  · filter_upwards [hρae] with t ht
    have h0 : x₀ - t ≠ 0 := by
      intro h
      have := (hnear x₀ (mem_ball_self (half_pos hε)) t ht).1
      rw [h, norm_zero] at this
      linarith
    exact ContinuousAt.comp (g := f) (f := fun x => x - t)
      (hf.continuousAt (isOpen_compl_singleton.mem_nhds h0))
      (continuous_id.sub continuous_const).continuousAt

end Convolution

section Vanishing

/-- **Finite measures agreeing on the smooth functions with compact support in an open `U` agree
on every function with compact support in `U`.** -/
theorem integral_eq_of_forall_contDiff_tsupport_subset {ρ₁ ρ₂ : Measure E}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] {U : Set E} (hU : IsOpen U)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, φ x ∂ρ₁ = ∫ x, φ x ∂ρ₂)
    {ψ : E → F} (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    ∫ x, ψ x ∂ρ₁ = ∫ x, ψ x ∂ρ₂ := by
  obtain ⟨χ, hχU, ⟨V, -, hKV, hχ1⟩, hχ01⟩ :=
    exists_testCutoff (Ω := ⊤) hψc.isCompact hU hψU (subset_univ U)
  set w : E → ℝ≥0 := fun x => (χ x).toNNReal
  have hwm : Measurable w := χ.continuous.measurable.real_toNNReal
  have hw : ∀ x, (w x : ℝ) = χ x := fun x => Real.coe_toNNReal _ (hχ01 x).1
  have hint : ∀ (ρ : Measure E) (g : E → ℝ),
      ∫ x, g x ∂(ρ.withDensity fun x => (w x : ℝ≥0∞)) = ∫ x, χ x • g x ∂ρ := by
    intro ρ g
    rw [integral_withDensity_eq_integral_smul hwm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [NNReal.smul_def, hw]
  have hintF : ∀ (ρ : Measure E) (g : E → F),
      ∫ x, g x ∂(ρ.withDensity fun x => (w x : ℝ≥0∞)) = ∫ x, χ x • g x ∂ρ := by
    intro ρ g
    rw [integral_withDensity_eq_integral_smul hwm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [NNReal.smul_def, hw]
  have hfin : ∀ (ρ : Measure E) [IsFiniteMeasure ρ],
      IsFiniteMeasure (ρ.withDensity fun x => (w x : ℝ≥0∞)) := by
    intro ρ _
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ]
    calc ∫⁻ x in univ, (w x : ℝ≥0∞) ∂ρ ≤ ∫⁻ _ in univ, 1 ∂ρ := by
          refine lintegral_mono fun x => ?_
          rw [ENNReal.coe_le_one_iff, ← NNReal.coe_le_one, hw]
          exact (hχ01 x).2
      _ < ⊤ := by simp
  have hcarry : ∀ ρ : Measure E,
      (ρ.withDensity fun x => (w x : ℝ≥0∞)) (tsupport χ)ᶜ = 0 := by
    intro ρ
    rw [withDensity_apply _ (isClosed_tsupport _).isOpen_compl.measurableSet]
    refine nonpos_iff_eq_zero.1 ?_
    calc ∫⁻ x in (tsupport χ)ᶜ, (w x : ℝ≥0∞) ∂ρ ≤ ∫⁻ _ in (tsupport χ)ᶜ, 0 ∂ρ := by
          refine setLIntegral_mono measurable_const fun x hx => ?_
          simp [w, image_eq_zero_of_notMem_tsupport hx]
      _ = 0 := by simp
  have : IsFiniteMeasure (ρ₁.withDensity fun x => (w x : ℝ≥0∞)) := hfin ρ₁
  have : IsFiniteMeasure (ρ₂.withDensity fun x => (w x : ℝ≥0∞)) := hfin ρ₂
  have heq : ρ₁.withDensity (fun x => (w x : ℝ≥0∞)) = ρ₂.withDensity fun x => (w x : ℝ≥0∞) := by
    refine ext_of_forall_integral_contDiff_eq χ.hasCompactSupport.isCompact (hcarry ρ₁)
      (hcarry ρ₂) fun φ hφ hφc => ?_
    rw [hint, hint]
    exact h (fun x => χ x • φ x) (χ.contDiff.smul hφ) (χ.hasCompactSupport.smul_right)
      ((tsupport_smul_subset_left _ _).trans hχU)
  have hψχ : ∀ x, χ x • ψ x = ψ x := fun x => by
    by_cases hx : x ∈ tsupport ψ
    · rw [hχ1 x (hKV hx), one_smul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  calc ∫ x, ψ x ∂ρ₁ = ∫ x, χ x • ψ x ∂ρ₁ := by simp_rw [hψχ]
    _ = ∫ x, χ x • ψ x ∂ρ₂ := by rw [← hintF, ← hintF, heq]
    _ = ∫ x, ψ x ∂ρ₂ := by simp_rw [hψχ]

end Vanishing

end ClassicalAnalysis
