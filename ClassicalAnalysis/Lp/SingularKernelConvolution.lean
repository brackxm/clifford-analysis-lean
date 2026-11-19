/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.Lp.TranslationContinuity
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Convolution with a kernel smooth off the origin

For `K` smooth on `V ∖ {0}`, `V` a finite-dimensional real normed space of dimension at least `2`
with an additive Haar measure, and `ρ` bounded with compact support, the convolution
`Φ(x) = ∫ B(K(x − y), ρ(y)) dy` is of class `C^j` as soon as `DⁱK ∈ L¹_loc` for `i ≤ j`, with
`DΦ(x) = ∫ B(DK(x − y)·, ρ(y)) dy` (`contDiff_kernelConvolution`): [BP82, Property 2 (iii)].

## The argument

`Φ` is continuous when `K ∈ L¹_loc`, by the continuity of translation in `L¹`
(`continuous_kernelConvolution`). For the derivative, off the line through `x` in the direction `h`,
a null set in dimension `≥ 2`, `K(z + h) − K(z) − DK(z)h = ∫₀¹ (DK(z + th) − DK(z))h dt`
(`norm_sub_sub_fderiv_le`), so
`‖Φ(x + h) − Φ(x) − DΦ(x)h‖ ≤ ‖B‖ C ‖h‖ ∫₀¹ ∫ |DK(z + th) − DK(z)| dz dt`, which is `o(‖h‖)` by
the continuity of translation applied to `DK` cut off to a compact set
(`hasFDerivAt_kernelConvolution`). Induction on `j`, with `DK` in place of `K`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set Module
open scoped ContDiff Convolution

namespace ClassicalAnalysis

variable {V F G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] [μ.IsNegInvariant]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The convolution `Φ(x) = ∫ B(K(x − y), ρ(y)) dy`. -/
def kernelConvolution (μ : Measure V) (B : F →L[ℝ] G →L[ℝ] H) (K : V → F) (ρ : V → G) (x : V) :
    H :=
  ∫ y, B (K (x - y)) (ρ y) ∂μ

variable {B : F →L[ℝ] G →L[ℝ] H} {K : V → F} {ρ : V → G}

/-- `y ↦ B(K(x − y), ρ(y))` is integrable for `K ∈ L¹_loc` and `ρ` bounded with compact support. -/
theorem integrable_kernelConvolution (hK : LocallyIntegrable K μ) (hρ : AEStronglyMeasurable ρ μ)
    {C : ℝ} (hC : ∀ᵐ y ∂μ, ‖ρ y‖ ≤ C) (hρc : HasCompactSupport ρ) (x : V) :
    Integrable (fun y => B (K (x - y)) (ρ y)) μ := by
  set S := tsupport ρ
  have hT : IsCompact ((fun y => x - y) '' S) := hρc.image (continuous_const.sub continuous_id)
  have hKT : IntegrableOn K ((fun y => x - y) '' S) μ := hK.integrableOn_isCompact hT
  have hKS : IntegrableOn (fun y => K (x - y)) S μ := by
    have := (Measure.measurePreserving_sub_left μ x).integrableOn_comp_preimage
      (measurableEmbedding_subLeft x) (f := K) (s := (fun y => x - y) '' S)
    rw [← this] at hKT
    exact hKT.mono_set fun y hy => ⟨y, hy, rfl⟩
  have hmeas : AEStronglyMeasurable (fun y => B (K (x - y)) (ρ y)) μ :=
    B.aestronglyMeasurable_comp₂
      (hK.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving) hρ
  refine Integrable.mono' (IntegrableOn.integrable_indicator (hKS.norm.const_mul (‖B‖ * max C 0))
    hρc.isCompact.measurableSet) hmeas ?_
  filter_upwards [hC] with y hy
  by_cases hyS : y ∈ S
  · rw [indicator_of_mem hyS]
    calc ‖B (K (x - y)) (ρ y)‖ ≤ ‖B‖ * ‖K (x - y)‖ * ‖ρ y‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * ‖K (x - y)‖ * max C 0 :=
        mul_le_mul_of_nonneg_left (hy.trans (le_max_left _ _)) (by positivity)
      _ = ‖B‖ * max C 0 * ‖K (x - y)‖ := by ring
  · rw [indicator_of_notMem hyS, image_eq_zero_of_notMem_tsupport hyS, map_zero, norm_zero]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedSpace ℝ G] in
/-- A compact `L` containing the points `x − y + h`, `y ∈ tsupport ρ`, `‖h‖ ≤ 1`. -/
theorem exists_isCompact_sub_add_mem [ProperSpace V] (hρc : HasCompactSupport ρ) (x : V) :
    ∃ L : Set V, IsCompact L ∧ ∀ y ∈ tsupport ρ, ∀ h : V, ‖h‖ ≤ 1 → x - y + h ∈ L := by
  have hT : IsCompact ((fun y => x - y) '' tsupport ρ) :=
    hρc.image (continuous_const.sub continuous_id)
  refine ⟨cthickening 1 ((fun y => x - y) '' tsupport ρ), hT.cthickening, fun y hy h hh => ?_⟩
  refine mem_cthickening_of_dist_le _ (x - y) 1 _ ⟨y, hy, rfl⟩ ?_
  rw [dist_eq_norm, add_sub_cancel_left]; exact hh

omit [μ.IsAddHaarMeasure] [μ.IsNegInvariant] [NormedSpace ℝ G] in
/-- `K` cut off to a compact set: integrable, and equal to `K` at the points `x − y + h`,
`y ∈ tsupport ρ`, `‖h‖ ≤ 1`. -/
theorem exists_cutoff {E : Type} [NormedAddCommGroup E] {K : V → E} (hK : LocallyIntegrable K μ)
    (hρc : HasCompactSupport ρ) (x : V) :
    ∃ f : V → E, Integrable f μ ∧
      ∀ y ∈ tsupport ρ, ∀ h : V, ‖h‖ ≤ 1 → f (x - y + h) = K (x - y + h) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨L, hL, hmem⟩ := exists_isCompact_sub_add_mem hρc x
  exact ⟨L.indicator K, (hK.integrableOn_isCompact hL).integrable_indicator hL.measurableSet,
    fun y hy h hh => indicator_of_mem (hmem y hy h hh) _⟩

/-- **`Φ` is continuous** for `K ∈ L¹_loc` and `ρ` bounded with compact support. -/
theorem continuous_kernelConvolution (hK : LocallyIntegrable K μ)
    (hρ : AEStronglyMeasurable ρ μ) {C : ℝ} (hC : ∀ᵐ y ∂μ, ‖ρ y‖ ≤ C) (hρc : HasCompactSupport ρ) :
    Continuous (kernelConvolution μ B K ρ) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨f, hf, hfK⟩ := exists_cutoff hK hρc x
  set C' := max C 0
  have hlim := Metric.tendsto_nhds.1 (tendsto_integral_norm_comp_add_sub (μ := μ) hf)
    (ε / (‖B‖ * C' + 1)) (by positivity)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hlim
  refine ⟨min δ 1, by positivity, fun x' hx' => ?_⟩
  set h := x' - x
  have hh : ‖h‖ < min δ 1 := by rwa [← dist_eq_norm]
  have hω := hδ' (show dist h 0 < δ by rw [dist_zero_right]; exact hh.trans_le (min_le_left _ _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hω
  have hI := fun z => integrable_kernelConvolution (B := B) hK hρ hC hρc z
  rw [dist_eq_norm, kernelConvolution, kernelConvolution, ← integral_sub (hI x') (hI x)]
  have hbound : ∀ᵐ y ∂μ, ‖B (K (x' - y)) (ρ y) - B (K (x - y)) (ρ y)‖ ≤
      ‖B‖ * C' * ‖f (x - y + h) - f (x - y)‖ := by
    filter_upwards [hC] with y hy
    rw [← sub_apply, ← map_sub]
    by_cases hyS : y ∈ tsupport ρ
    · have e1 : x' - y = x - y + h := by simp only [h]; abel
      rw [e1, ← hfK y hyS h (hh.le.trans (min_le_right _ _)),
        show f (x - y) = K (x - y) by simpa using hfK y hyS 0 (by simp)]
      calc ‖B (f (x - y + h) - K (x - y)) (ρ y)‖ ≤ ‖B‖ * ‖f (x - y + h) - K (x - y)‖ * ‖ρ y‖ :=
            B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * ‖f (x - y + h) - K (x - y)‖ * C' :=
          mul_le_mul_of_nonneg_left (hy.trans (le_max_left _ _)) (by positivity)
        _ = ‖B‖ * C' * ‖f (x - y + h) - K (x - y)‖ := by ring
    · rw [image_eq_zero_of_notMem_tsupport hyS, map_zero, norm_zero]; positivity
  have hint : Integrable (fun y => ‖B‖ * C' * ‖f (x - y + h) - f (x - y)‖) μ :=
    (((hf.comp_add_right h).sub hf).comp_sub_left x).norm.const_mul (‖B‖ * C')
  calc ‖∫ y, (B (K (x' - y)) (ρ y) - B (K (x - y)) (ρ y)) ∂μ‖
      ≤ ∫ y, ‖B‖ * C' * ‖f (x - y + h) - f (x - y)‖ ∂μ := norm_integral_le_of_norm_le hint hbound
    _ = ‖B‖ * C' * ∫ z, ‖f (z + h) - f z‖ ∂μ := by
      rw [integral_const_mul, integral_sub_left_eq_self (fun z => ‖f (z + h) - f z‖) μ x]
    _ ≤ ‖B‖ * C' * (ε / (‖B‖ * C' + 1)) := mul_le_mul_of_nonneg_left hω.le (by positivity)
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg B, le_max_right C 0]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [μ.IsAddHaarMeasure]
  [μ.IsNegInvariant] in
/-- **`|K(z + h) − K(z) − DK(z)h| ≤ |h| ∫₀¹ |DK(z + th) − DK(z)| dt`** for `K` of class `C¹` off `0`
and a segment `z + [0, 1]h` avoiding `0`. -/
theorem norm_sub_sub_fderiv_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : V → E}
    (hK : ContDiffOn ℝ 1 K {0}ᶜ) {z h : V} (hz : ∀ t : ℝ, z + t • h ≠ 0) :
    ‖K (z + h) - K z - fderiv ℝ K z h‖ ≤
      ‖h‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ K (z + t • h) - fderiv ℝ K z‖ := by
  have hdiff : ∀ t : ℝ, HasFDerivAt K (fderiv ℝ K (z + t • h)) (z + t • h) := fun t =>
    ((hK.contDiffAt (isOpen_compl_singleton.mem_nhds (hz t))).differentiableAt
      one_ne_zero).hasFDerivAt
  have hcont : Continuous fun t : ℝ => fderiv ℝ K (z + t • h) :=
    (hK.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl).comp_continuous
      (by fun_prop) hz
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => K (z + s • h) - s • fderiv ℝ K z h)
      (fderiv ℝ K (z + t • h) h - fderiv ℝ K z h) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => z + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add z
    have h2 : HasDerivAt (fun s : ℝ => s • fderiv ℝ K z h) (fderiv ℝ K z h) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ K z h)
    exact ((hdiff t).comp_hasDerivAt t h1).sub h2
  have hint : IntervalIntegrable (fun t => fderiv ℝ K (z + t • h) h - fderiv ℝ K z h) volume 0 1 :=
    ((hcont.clm_apply continuous_const).sub continuous_const).intervalIntegrable 0 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [one_smul, zero_smul, add_zero, sub_zero] at hFTC
  rw [show K (z + h) - K z - fderiv ℝ K z h = K (z + h) - fderiv ℝ K z h - K z by abel, ← hFTC]
  calc ‖∫ t in (0 : ℝ)..1, (fderiv ℝ K (z + t • h) h - fderiv ℝ K z h)‖
      ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ K (z + t • h) h - fderiv ℝ K z h‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, ‖h‖ * ‖fderiv ℝ K (z + t • h) - fderiv ℝ K z‖ := by
        refine intervalIntegral.integral_mono_on zero_le_one hint.norm
          ((continuous_const.mul (hcont.sub continuous_const).norm).intervalIntegrable 0 1)
          fun t _ => ?_
        rw [← sub_apply, mul_comm]
        exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖h‖ * ∫ t in (0 : ℝ)..1, ‖fderiv ℝ K (z + t • h) - fderiv ℝ K z‖ :=
        intervalIntegral.integral_const_mul _ _

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsNegInvariant] in
/-- In dimension at least `2`, almost every `y` has `x − y` off the line `ℝh`. -/
theorem ae_sub_add_smul_ne_zero [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V]
    (hdim : 1 < finrank ℝ V) (x h : V) :
    ∀ᵐ y ∂μ, ∀ t : ℝ, x - y + t • h ≠ 0 := by
  have hs : Submodule.span ℝ {h} ≠ ⊤ := by
    intro htop
    have := finrank_span_le_card (R := ℝ) ({h} : Set V)
    rw [htop, finrank_top] at this
    simp at this
    omega
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_)
    ((measure_preimage_add_right μ (-x) _).trans (Measure.addHaar_submodule μ _ hs))
  obtain ⟨t, ht⟩ : ∃ t : ℝ, x - y + t • h = 0 := by simpa using hy
  have : y + -x = t • h := by
    rw [← sub_eq_add_neg, ← sub_eq_zero, ← neg_eq_zero, ← ht]; abel
  show y + -x ∈ (Submodule.span ℝ {h} : Set V)
  rw [this]
  exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self h)

/-- **`Φ` is differentiable**, `DΦ(x) = ∫ B(DK(x − y)·, ρ(y)) dy`, for `K` of class `C¹` off `0`
with `K, DK ∈ L¹_loc` and `ρ` bounded with compact support, in dimension at least `2`. -/
theorem hasFDerivAt_kernelConvolution [FiniteDimensional ℝ F]
    (hdim : 1 < finrank ℝ V) (hK : ContDiffOn ℝ 1 K {0}ᶜ) (hKi : LocallyIntegrable K μ)
    (hDK : LocallyIntegrable (fderiv ℝ K) μ) (hρ : AEStronglyMeasurable ρ μ) {C : ℝ}
    (hC : ∀ᵐ y ∂μ, ‖ρ y‖ ≤ C) (hρc : HasCompactSupport ρ) (x : V) :
    HasFDerivAt (kernelConvolution μ B K ρ)
      (kernelConvolution μ (B.precompL V) (fderiv ℝ K) ρ x) x := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have hI := fun z => integrable_kernelConvolution (B := B) hKi hρ hC hρc z
  have hI' := integrable_kernelConvolution (B := B.precompL V) hDK hρ hC hρc x
  have hΦ' : ∀ h, kernelConvolution μ (B.precompL V) (fderiv ℝ K) ρ x h =
      ∫ y, B (fderiv ℝ K (x - y) h) (ρ y) ∂μ := fun h => by
    rw [kernelConvolution, ContinuousLinearMap.integral_apply hI']
    rfl
  -- `DK` cut off to a compact set
  obtain ⟨L, hL, hmem⟩ := exists_isCompact_sub_add_mem hρc x
  set g := L.indicator (fderiv ℝ K) with hgdef
  have hg : Integrable g μ :=
    (hDK.integrableOn_isCompact hL).integrable_indicator hL.measurableSet
  have hgK : ∀ y ∈ tsupport ρ, ∀ h : V, ‖h‖ ≤ 1 → g (x - y + h) = fderiv ℝ K (x - y + h) :=
    fun y hy h hh => indicator_of_mem (hmem y hy h hh) _
  have hgm : StronglyMeasurable g := by
    let : MeasurableSpace (V →L[ℝ] F) := borel _
    have : BorelSpace (V →L[ℝ] F) := ⟨rfl⟩
    have : ProperSpace (V →L[ℝ] F) := FiniteDimensional.proper ℝ _
    exact (measurable_fderiv ℝ K).stronglyMeasurable.indicator hL.measurableSet
  set C' := max C 0
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hlim := Metric.tendsto_nhds.1 (tendsto_integral_norm_comp_add_sub (μ := μ) hg)
    (c / (‖B‖ * C' + 1)) (by positivity)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hlim
  filter_upwards [Metric.ball_mem_nhds (0 : V) (show 0 < min δ 1 by positivity)] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh1 : ‖h‖ ≤ 1 := hh.le.trans (min_le_right _ _)
  have hth : ∀ t ∈ Ioc (0 : ℝ) 1, ‖t • h‖ ≤ ‖h‖ := fun t ht => by
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  -- the modulus of continuity of translation along the segment
  have hω : ∀ t ∈ Ioc (0 : ℝ) 1, ∫ z, ‖g (z + t • h) - g z‖ ∂μ ≤ c / (‖B‖ * C' + 1) :=
    fun t ht => by
      have := hδ' (show dist (t • h) 0 < δ by
        rw [dist_zero_right]
        exact ((hth t ht).trans_lt hh).trans_le (min_le_left _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at this
      exact this.le
  -- Fubini on `(0, 1] × V`
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  set Fn : ℝ × V → ℝ := fun p => ‖g (x - p.2 + p.1 • h) - g (x - p.2)‖ with hFn
  have hFm : StronglyMeasurable Fn :=
    ((hgm.comp_measurable (by fun_prop)).sub (hgm.comp_measurable (by fun_prop))).norm
  have hsec : ∀ t : ℝ, Integrable (fun y => Fn (t, y)) μ := fun t =>
    (((hg.comp_add_right (t • h)).sub hg).comp_sub_left x).norm
  have hsecI : ∀ t : ℝ, ∫ y, Fn (t, y) ∂μ = ∫ z, ‖g (z + t • h) - g z‖ ∂μ := fun t =>
    integral_sub_left_eq_self (fun z => ‖g (z + t • h) - g z‖) μ x
  have hFi : Integrable Fn (ν.prod μ) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hsec, Integrable.mono' (integrable_const (2 * ∫ z, ‖g z‖ ∂μ))
      hFm.norm.aestronglyMeasurable.integral_prod_right' (Eventually.of_forall fun t => ?_)⟩
    have hn : ∀ y, ‖Fn (t, y)‖ = Fn (t, y) := fun y => norm_norm _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [hn]
    rw [hsecI]
    calc ∫ z, ‖g (z + t • h) - g z‖ ∂μ ≤ ∫ z, (‖g (z + t • h)‖ + ‖g z‖) ∂μ :=
          integral_mono ((hg.comp_add_right _).sub hg).norm
            ((hg.comp_add_right _).norm.add hg.norm) fun z => norm_sub_le _ _
      _ = 2 * ∫ z, ‖g z‖ ∂μ := by
        rw [integral_add (hg.comp_add_right _).norm hg.norm,
          integral_add_right_eq_self (fun z => ‖g z‖) (t • h)]
        ring
  have hΨ : Integrable (fun y => ∫ t, Fn (t, y) ∂ν) μ := hFi.integral_prod_right
  have hswap : ∫ y, ∫ t, Fn (t, y) ∂ν ∂μ = ∫ t, ∫ y, Fn (t, y) ∂μ ∂ν :=
    (integral_integral_swap (f := fun t y => Fn (t, y)) hFi).symm
  have htot : ∫ t, ∫ y, Fn (t, y) ∂μ ∂ν ≤ c / (‖B‖ * C' + 1) := by
    have hint : IntegrableOn (fun t => ∫ y, Fn (t, y) ∂μ) (Ioc (0 : ℝ) 1) volume :=
      hFi.integral_prod_left
    calc ∫ t, ∫ y, Fn (t, y) ∂μ ∂ν ≤ ∫ t in Ioc (0 : ℝ) 1, c / (‖B‖ * C' + 1) :=
          setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioc
            fun t ht => (hsecI t).trans_le (hω t ht)
      _ = c / (‖B‖ * C' + 1) := by simp
  -- the pointwise bound
  have hpt : ∀ᵐ y ∂μ, ‖B (K (x + h - y) - K (x - y) - fderiv ℝ K (x - y) h) (ρ y)‖ ≤
      ‖B‖ * C' * ‖h‖ * ∫ t, Fn (t, y) ∂ν := by
    filter_upwards [hC, ae_sub_add_smul_ne_zero (μ := μ) hdim x h] with y hy hline
    by_cases hyS : y ∈ tsupport ρ
    · have hFTC := norm_sub_sub_fderiv_le hK hline
      have hg0 : g (x - y) = fderiv ℝ K (x - y) := by simpa using hgK y hyS 0 (by simp)
      have heq : ∫ t in (0 : ℝ)..1, ‖fderiv ℝ K (x - y + t • h) - fderiv ℝ K (x - y)‖ =
          ∫ t, Fn (t, y) ∂ν := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        simp only [hFn]
        rw [hgK y hyS (t • h) ((hth t ht).trans hh1), hg0]
      rw [heq] at hFTC
      rw [show x + h - y = x - y + h by abel]
      calc ‖B (K (x - y + h) - K (x - y) - fderiv ℝ K (x - y) h) (ρ y)‖
          ≤ ‖B‖ * ‖K (x - y + h) - K (x - y) - fderiv ℝ K (x - y) h‖ * ‖ρ y‖ := B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * (‖h‖ * ∫ t, Fn (t, y) ∂ν) * C' := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hFTC (ContinuousLinearMap.opNorm_nonneg B))
            (hy.trans (le_max_left _ _)) (norm_nonneg _) ?_
          exact mul_nonneg (ContinuousLinearMap.opNorm_nonneg B)
            (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
        _ = ‖B‖ * C' * ‖h‖ * ∫ t, Fn (t, y) ∂ν := by ring
    · rw [image_eq_zero_of_notMem_tsupport hyS, map_zero, norm_zero]
      exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have hdiff : kernelConvolution μ B K ρ (x + h) - kernelConvolution μ B K ρ x -
      kernelConvolution μ (B.precompL V) (fderiv ℝ K) ρ x h =
      ∫ y, B (K (x + h - y) - K (x - y) - fderiv ℝ K (x - y) h) (ρ y) ∂μ := by
    have e : ∀ y, B (K (x + h - y) - K (x - y) - fderiv ℝ K (x - y) h) (ρ y) =
        (B (K (x + h - y)) (ρ y) - B (K (x - y)) (ρ y)) - B (fderiv ℝ K (x - y) h) (ρ y) :=
      fun y => by simp only [map_sub, sub_apply]
    simp_rw [e]
    rw [integral_sub, integral_sub, hΦ', kernelConvolution, kernelConvolution]
    · exact hI _
    · exact hI x
    · exact (hI _).sub (hI x)
    · exact hI'.apply_continuousLinearMap h
  rw [hdiff]
  have hq : ‖B‖ * C' / (‖B‖ * C' + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  calc ‖∫ y, B (K (x + h - y) - K (x - y) - fderiv ℝ K (x - y) h) (ρ y) ∂μ‖
      ≤ ∫ y, ‖B‖ * C' * ‖h‖ * ∫ t, Fn (t, y) ∂ν ∂μ :=
        norm_integral_le_of_norm_le (hΨ.const_mul _) hpt
    _ = ‖B‖ * C' * ‖h‖ * ∫ t, ∫ y, Fn (t, y) ∂μ ∂ν := by rw [integral_const_mul, hswap]
    _ ≤ ‖B‖ * C' * ‖h‖ * (c / (‖B‖ * C' + 1)) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = c * ‖h‖ * (‖B‖ * C' / (‖B‖ * C' + 1)) := by ring
    _ ≤ c * ‖h‖ * 1 := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = c * ‖h‖ := mul_one _

omit [μ.IsNegInvariant] [NormedSpace ℝ G] in
/-- A function continuous off `0` with locally integrable norm is locally integrable, in positive
dimension. -/
theorem locallyIntegrable_of_continuousOn_compl_zero {E : Type} [NormedAddCommGroup E]
    [Nontrivial V] {f : V → E} (hf : ContinuousOn f {0}ᶜ)
    (hn : LocallyIntegrable (fun z => ‖f z‖) μ) : LocallyIntegrable f μ := by
  have hne : ∀ᵐ z ∂μ, z ∈ ({0}ᶜ : Set V) := by
    rw [ae_iff]; simp
  have hmeas : AEStronglyMeasurable f μ := by
    have := hf.aestronglyMeasurable (μ := μ) isOpen_compl_singleton.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hne] at this
  exact locallyIntegrable_iff.2 fun k hk =>
    (integrable_norm_iff hmeas.restrict).1 (hn.integrableOn_isCompact hk)

/-- **`Φ` is of class `C^j`** for `K` smooth off `0` with `DⁱK ∈ L¹_loc`, `i ≤ j`, and `ρ` bounded
with compact support, in dimension at least `2` [BP82, Property 2 (iii)]. -/
theorem contDiff_kernelConvolution [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]
    (hdim : 1 < finrank ℝ V) (hρ : AEStronglyMeasurable ρ μ) {C : ℝ} (hC : ∀ᵐ y ∂μ, ‖ρ y‖ ≤ C)
    (hρc : HasCompactSupport ρ) (j : ℕ) (hK : ContDiffOn ℝ ∞ K {0}ᶜ)
    (hKi : ∀ i ≤ j, LocallyIntegrable (fun z => ‖iteratedFDeriv ℝ i K z‖) μ) :
    ContDiff ℝ j (kernelConvolution μ B K ρ) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (M := V) (by omega)
  induction j generalizing F H with
  | zero =>
    have hK0 : LocallyIntegrable K μ := locallyIntegrable_of_continuousOn_compl_zero hK.continuousOn
      (by simpa using hKi 0 le_rfl)
    simpa using continuous_kernelConvolution (B := B) hK0 hρ hC hρc
  | succ j ih =>
    have hK0 : LocallyIntegrable K μ := locallyIntegrable_of_continuousOn_compl_zero hK.continuousOn
      (by simpa using hKi 0 (Nat.zero_le _))
    have hDc : ContinuousOn (fderiv ℝ K) {0}ᶜ :=
      hK.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
    have hDK : LocallyIntegrable (fderiv ℝ K) μ := locallyIntegrable_of_continuousOn_compl_zero hDc
      (by simpa [norm_iteratedFDeriv_fderiv] using hKi 1 (by omega))
    have hd : ∀ x, HasFDerivAt (kernelConvolution μ B K ρ)
        (kernelConvolution μ (B.precompL V) (fderiv ℝ K) ρ x) x := fun x =>
      hasFDerivAt_kernelConvolution hdim (hK.of_le (by simp)) hK0 hDK hρ hC hρc x
    rw [show ((j + 1 : ℕ) : WithTop ℕ∞) = (j : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (kernelConvolution μ B K ρ) =
      kernelConvolution μ (B.precompL V) (fderiv ℝ K) ρ from funext fun x => (hd x).fderiv]
    refine ih (B := B.precompL V) (K := fderiv ℝ K) (hK.fderiv_of_isOpen isOpen_compl_singleton (by simp)) fun i hi => ?_
    simpa [norm_iteratedFDeriv_fderiv] using hKi (i + 1) (by omega)

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] in
/-- `Φ` is the convolution `K ⋆ ρ`. -/
theorem kernelConvolution_eq_convolution [BorelSpace V] [μ.IsAddLeftInvariant] :
    kernelConvolution μ B K ρ = K ⋆[B, μ] ρ := by
  funext x
  rw [kernelConvolution, convolution, ← integral_sub_left_eq_self _ μ x]
  simp only [sub_sub_cancel]

/-- **`Φ` is of class `C^{j+r}`** for `ρ` of class `C^r` with compact support and `K` as in
`contDiff_kernelConvolution`: the `r` further derivatives fall on `ρ`. -/
theorem contDiff_kernelConvolution_of_contDiff [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]
    (hdim : 1 < finrank ℝ V) (j r : ℕ) (hK : ContDiffOn ℝ ∞ K {0}ᶜ)
    (hKi : ∀ i ≤ j, LocallyIntegrable (fun z => ‖iteratedFDeriv ℝ i K z‖) μ)
    (hρ : ContDiff ℝ r ρ) (hρc : HasCompactSupport ρ) :
    ContDiff ℝ (j + r : ℕ) (kernelConvolution μ B K ρ) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (M := V) (by omega)
  have hK0 : LocallyIntegrable K μ := locallyIntegrable_of_continuousOn_compl_zero hK.continuousOn
    (by simpa using hKi 0 (Nat.zero_le _))
  induction r generalizing G H with
  | zero =>
    obtain ⟨C, hC⟩ := hρ.continuous.bounded_above_of_compact_support hρc
    simpa using contDiff_kernelConvolution (B := B) hdim hρ.continuous.aestronglyMeasurable
      (C := C) (Eventually.of_forall hC) hρc j hK hKi
  | succ r ih =>
    have hd : ∀ x, HasFDerivAt (kernelConvolution μ B K ρ)
        (kernelConvolution μ (B.precompR V) K (fderiv ℝ ρ) x) x := fun x => by
      rw [kernelConvolution_eq_convolution, kernelConvolution_eq_convolution]
      exact hρc.hasFDerivAt_convolution_right B hK0 (hρ.of_le (by simp)) x
    rw [show ((j + (r + 1) : ℕ) : WithTop ℕ∞) = ((j + r : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (kernelConvolution μ B K ρ) =
      kernelConvolution μ (B.precompR V) K (fderiv ℝ ρ) from funext fun x => (hd x).fderiv]
    exact ih (B := B.precompR V) (hρ.fderiv_right (by norm_cast)) (hρc.fderiv (𝕜 := ℝ))

end ClassicalAnalysis
