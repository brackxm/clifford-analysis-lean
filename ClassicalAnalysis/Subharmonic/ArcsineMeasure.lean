/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Subharmonic.Joukowski
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-!
# The arcsine measure and its logarithmic potential

The arcsine measure `μ = dt / (π √(1 − t²))` on `[−1, 1]` (`arcsineMeasure`), the equilibrium
measure of `[−1, 1]` [Ran95], is the image of the normalised arc length `dθ / 2π` on `(0, 2π]`
under `θ ↦ cos θ` (`arcsineMeasure_eq_map`), hence a probability measure.  Its logarithmic
potential `U(z) = ∫ log |z − t| dμ(t)` (`logPotential`) is `log ρ(z) − log 2`, `ρ` the Joukowski
radius (`logPotential_arcsineMeasure`): writing `z = (ζ + ζ⁻¹)/2`, `‖ζ‖ ≥ 1`, and
`w = e^{iθ}`, `2ζ (z − cos θ) = (ζ − w)(ζ − w̄)`, and Jensen's formula averages `log ‖w − a‖`
over the unit circle to `log⁺ ‖a‖`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal Interval

namespace ClassicalAnalysis

/-- The arcsine measure `dt / (π √(1 − t²))` on `[−1, 1]`: the equilibrium measure of `[−1, 1]`,
the image of the normalised arc length on the circle under `θ ↦ cos θ`. -/
def arcsineMeasure : Measure ℝ :=
  (volume.restrict (Icc (-1) 1)).withDensity fun t ↦ ENNReal.ofReal (1 / (π * √(1 - t ^ 2)))

/-- The logarithmic potential `U_μ(z) = ∫ log |z − t| dμ(t)` of a measure on the real line. -/
def logPotential (μ : Measure ℝ) (z : ℂ) : ℝ :=
  ∫ t, Real.log ‖z - t‖ ∂μ

/-- The arcsine density `1 / (π √(1 − t²))`. -/
def arcsineDensity (t : ℝ) : ℝ :=
  1 / (π * √(1 - t ^ 2))

theorem arcsineMeasure_def :
    arcsineMeasure = (volume.restrict (Icc (-1) 1)).withDensity
      fun t ↦ ENNReal.ofReal (arcsineDensity t) := rfl

@[fun_prop]
theorem measurable_arcsineDensity : Measurable arcsineDensity := by
  unfold arcsineDensity; fun_prop

theorem arcsineDensity_nonneg (t : ℝ) : 0 ≤ arcsineDensity t := by
  unfold arcsineDensity; positivity

/-- `|sin θ| · ρ(cos θ) = 1/π` off the zeros of `sin`. -/
theorem abs_sin_mul_arcsineDensity_cos {θ : ℝ} (h : Real.sin θ ≠ 0) :
    |-Real.sin θ| * arcsineDensity (Real.cos θ) = 1 / π := by
  have hs : √(1 - Real.cos θ ^ 2) = |Real.sin θ| := by
    rw [← Real.sin_sq, Real.sqrt_sq_eq_abs]
  have ha : |Real.sin θ| ≠ 0 := abs_ne_zero.2 h
  rw [arcsineDensity, hs, abs_neg]
  field_simp

/-- One half of the change of variables `t = cos θ`, on an open interval `J` of `θ` on which `cos`
is injective with image `(−1, 1)` and `sin` does not vanish. -/
theorem setLIntegral_arcsineDensity_eq {J : Set ℝ} (hJ : MeasurableSet J) (hinj : InjOn Real.cos J)
    (himg : Real.cos '' J = Ioo (-1) 1) (hsin : ∀ θ ∈ J, Real.sin θ ≠ 0) {s : Set ℝ}
    (hs : MeasurableSet s) :
    ∫⁻ t in Ioo (-1) 1 ∩ s, ENNReal.ofReal (arcsineDensity t) =
      ENNReal.ofReal (1 / π) * volume (J ∩ Real.cos ⁻¹' s) := by
  have himg' : Real.cos '' (J ∩ Real.cos ⁻¹' s) = Ioo (-1) 1 ∩ s := by
    rw [image_inter_preimage, himg]
  rw [← himg', lintegral_image_eq_lintegral_abs_deriv_mul
    (hJ.inter (Real.continuous_cos.measurable hs))
    (fun x _ ↦ (Real.hasDerivAt_cos x).hasDerivWithinAt) (hinj.mono inter_subset_left)]
  rw [← setLIntegral_const]
  refine setLIntegral_congr_fun (hJ.inter (Real.continuous_cos.measurable hs)) fun θ hθ ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_sin_mul_arcsineDensity_cos (hsin θ hθ.1)]

theorem cos_image_Ioo_zero_pi : Real.cos '' Ioo 0 π = Ioo (-1) 1 := by
  ext t
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have h1 := Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le) (Ioo_subset_Icc_self hθ)
      hθ.1
    have h2 := Real.strictAntiOn_cos (Ioo_subset_Icc_self hθ)
      (right_mem_Icc.2 Real.pi_pos.le) hθ.2
    simp only [Real.cos_zero, Real.cos_pi] at h1 h2
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨Real.arccos t, ⟨Real.arccos_pos.2 h2, Real.arccos_lt_pi.2 h1⟩, Real.cos_arccos h1.le
      h2.le⟩

theorem injOn_cos_Ioo_pi_two_pi : InjOn Real.cos (Ioo π (2 * π)) := by
  intro a ha b hb hab
  have ha' : 2 * π - a ∈ Icc 0 π := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' : 2 * π - b ∈ Icc 0 π := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have := Real.injOn_cos ha' hb' (by
    rw [Real.cos_two_pi_sub, Real.cos_two_pi_sub]; exact hab)
  linarith

theorem cos_image_Ioo_pi_two_pi : Real.cos '' Ioo π (2 * π) = Ioo (-1) 1 := by
  rw [← cos_image_Ioo_zero_pi]
  ext t
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨2 * π - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, Real.cos_two_pi_sub θ⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨2 * π - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, Real.cos_two_pi_sub θ⟩

/-- The arcsine measure is the image of `dθ / 2π` on `(0, 2π]` under `cos`. -/
theorem arcsineMeasure_eq_map :
    arcsineMeasure =
      (ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc 0 (2 * π))).map Real.cos := by
  ext s hs
  have hcs : MeasurableSet (Real.cos ⁻¹' s) := Real.continuous_cos.measurable hs
  rw [Measure.map_apply Real.continuous_cos.measurable hs, Measure.smul_apply,
    Measure.restrict_apply hcs, arcsineMeasure_def, withDensity_apply _ hs,
    Measure.restrict_restrict hs, smul_eq_mul]
  -- the endpoints are null
  have e1 : ∫⁻ t in s ∩ Icc (-1) 1, ENNReal.ofReal (arcsineDensity t) =
      ∫⁻ t in Ioo (-1) 1 ∩ s, ENNReal.ofReal (arcsineDensity t) := by
    rw [inter_comm]
    exact setLIntegral_congr (Ioo_ae_eq_Icc.symm.inter (ae_eq_refl s))
  have hsub : Ioo 0 π ∪ Ioo π (2 * π) ⊆ Ioc 0 (2 * π) := by
    rintro x (hx | hx)
    · exact ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
    · exact ⟨by linarith [hx.1, Real.pi_pos], hx.2.le⟩
  have hdiff : Ioc 0 (2 * π) \ (Ioo 0 π ∪ Ioo π (2 * π)) ⊆ {π, 2 * π} := by
    rintro x ⟨hx, hx'⟩
    simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hx'
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases hx with ⟨h1, h2⟩
    rcases hx'.1 with h | h
    · linarith
    · rcases hx'.2 with h' | h'
      · left; linarith
      · right; linarith
  have hU : Ioc 0 (2 * π) =ᵐ[volume] (Ioo 0 π ∪ Ioo π (2 * π)) := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · exact measure_mono_null hdiff ((Set.toFinite _).measure_zero volume)
    · simp [sdiff_eq_empty.2 hsub]
  have hdisj : Disjoint (Ioo 0 π ∩ Real.cos ⁻¹' s) (Ioo π (2 * π) ∩ Real.cos ⁻¹' s) :=
    Disjoint.mono inter_subset_left inter_subset_left
      (disjoint_left.2 fun x h1 h2 ↦ by linarith [h1.2, h2.1])
  have hsplit : volume (Real.cos ⁻¹' s ∩ Ioc 0 (2 * π)) =
      volume (Ioo 0 π ∩ Real.cos ⁻¹' s) + volume (Ioo π (2 * π) ∩ Real.cos ⁻¹' s) := by
    rw [measure_congr ((Filter.EventuallyEqSet.rfl (s := Real.cos ⁻¹' s)).inter hU),
      inter_union_distrib_left, inter_comm _ (Ioo 0 π), inter_comm _ (Ioo π (2 * π)),
      measure_union hdisj (measurableSet_Ioo.inter hcs)]
  have hπ : ∀ θ ∈ Ioo 0 π, Real.sin θ ≠ 0 := fun θ hθ ↦ (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have h2π : ∀ θ ∈ Ioo π (2 * π), Real.sin θ ≠ 0 := fun θ hθ ↦ by
    have : Real.sin (θ - π) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
      (by linarith [hθ.2])
    rw [Real.sin_sub_pi] at this
    linarith
  have A := setLIntegral_arcsineDensity_eq measurableSet_Ioo
    (Real.injOn_cos.mono Ioo_subset_Icc_self) cos_image_Ioo_zero_pi hπ hs
  have B := setLIntegral_arcsineDensity_eq measurableSet_Ioo injOn_cos_Ioo_pi_two_pi
    cos_image_Ioo_pi_two_pi h2π hs
  rw [e1, hsplit]
  set X := ∫⁻ t in Ioo (-1) 1 ∩ s, ENNReal.ofReal (arcsineDensity t)
  have h2 : ENNReal.ofReal (1 / π) = 2 * ENNReal.ofReal (2 * π)⁻¹ := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    have := Real.pi_pos.ne'
    congr 1
    field_simp
  rw [h2, mul_assoc] at A B
  have : 2 * X = 2 * (ENNReal.ofReal (2 * π)⁻¹ *
      (volume (Ioo 0 π ∩ Real.cos ⁻¹' s) + volume (Ioo π (2 * π) ∩ Real.cos ⁻¹' s))) := by
    rw [two_mul X]
    nth_rewrite 1 [A]
    rw [B, mul_add, mul_add]
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 this

instance isProbabilityMeasure_arcsineMeasure : IsProbabilityMeasure arcsineMeasure := by
  constructor
  rw [arcsineMeasure_eq_map, Measure.map_apply Real.continuous_cos.measurable MeasurableSet.univ,
    preimage_univ, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), sub_zero,
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- Integrals against the arcsine measure through `t = cos θ`. -/
theorem integral_arcsineMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : AEStronglyMeasurable f arcsineMeasure) :
    ∫ t, f t ∂arcsineMeasure = (2 * π)⁻¹ • ∫ θ in 0..2 * π, f (Real.cos θ) := by
  rw [arcsineMeasure_eq_map] at hf ⊢
  rw [integral_map Real.continuous_cos.aemeasurable hf, integral_smul_measure,
    intervalIntegral.integral_of_le (by positivity), ENNReal.toReal_ofReal (by positivity)]

theorem ae_arcsineMeasure_mem_Icc : ∀ᵐ t ∂arcsineMeasure, t ∈ Icc (-1 : ℝ) 1 := by
  rw [arcsineMeasure_def]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)

/-- The values of `θ` with `e^{iθ} = a` form a countable set. -/
theorem countable_setOf_exp_mul_I_eq (a : ℂ) :
    {θ : ℝ | Complex.exp (θ * Complex.I) = a}.Countable := by
  rcases eq_empty_or_nonempty {θ : ℝ | Complex.exp (θ * Complex.I) = a} with h | ⟨θ₀, hθ₀⟩
  · rw [h]; exact countable_empty
  refine (countable_range fun n : ℤ ↦ θ₀ + n * (2 * π)).mono fun θ hθ ↦ ?_
  simp only [mem_ofPred_eq] at hθ hθ₀
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hθ.trans hθ₀.symm)
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

/-- **The arcsine potential**: `U(z) = log ρ(z) − log 2`, constant `−log 2` on `[−1, 1]`.
From `t = cos θ`, `z = (ζ + ζ⁻¹)/2`, `2ζ(z − cos θ) = (ζ − e^{iθ})(ζ − e^{−iθ})` and Jensen's
`⨍ log |e^{iθ} − a| dθ = log⁺ |a|`. -/
theorem logPotential_arcsineMeasure (z : ℂ) :
    logPotential arcsineMeasure z = Real.log (joukowskiRadius z) - Real.log 2 := by
  obtain ⟨ζ, hζ, rfl⟩ := exists_joukowski z
  rw [joukowskiRadius_eq_norm hζ]
  have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  have hr : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  rw [logPotential, integral_arcsineMeasure (Measurable.log (by fun_prop)).aestronglyMeasurable]
  -- the pointwise factorisation, off a countable set of `θ`
  have hae : ∀ᵐ θ : ℝ, θ ∈ Ι 0 (2 * π) →
      Real.log ‖(ζ + ζ⁻¹) / 2 - ((Real.cos θ : ℝ) : ℂ)‖ =
        (Real.log ‖circleMap 0 1 θ - ζ‖ + Real.log ‖circleMap 0 1 θ - (starRingEnd ℂ) ζ‖) -
          Real.log (2 * ‖ζ‖) := by
    have h1 := (countable_setOf_exp_mul_I_eq ζ).measure_zero volume
    have h2 := (countable_setOf_exp_mul_I_eq ((starRingEnd ℂ) ζ)).measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 h2]
      with θ hθ1 hθ2 _
    replace hθ1 : Complex.exp (θ * Complex.I) ≠ ζ := hθ1
    replace hθ2 : Complex.exp (θ * Complex.I) ≠ (starRingEnd ℂ) ζ := hθ2
    set w := Complex.exp (θ * Complex.I) with hw
    have hcm : circleMap 0 1 θ = w := by simp [circleMap, hw]
    have hcos : ((Real.cos θ : ℝ) : ℂ) = (w + w⁻¹) / 2 := by
      rw [hw, ← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
      ring_nf
    have hw0 : w ≠ 0 := Complex.exp_ne_zero _
    have hnw : ‖w‖ = 1 := by rw [hw, Complex.norm_exp_ofReal_mul_I]
    have hconj : ‖ζ - w⁻¹‖ = ‖w - (starRingEnd ℂ) ζ‖ := by
      have hwinv : w⁻¹ = (starRingEnd ℂ) w := by
        rw [hw, ← Complex.exp_neg, ← Complex.exp_conj]
        congr 1
        simp
      rw [hwinv, ← Complex.norm_conj, map_sub, Complex.conj_conj, norm_sub_rev]
    have hfac : (ζ + ζ⁻¹) / 2 - (w + w⁻¹) / 2 = (ζ - w) * (ζ - w⁻¹) / (2 * ζ) := by
      field_simp
      ring
    rw [hcm, hcos, hfac, norm_div, norm_mul, norm_mul, hconj, Complex.norm_ofNat,
      norm_sub_rev ζ w]
    have ha : ‖w - ζ‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hθ1)
    have hb : ‖w - (starRingEnd ℂ) ζ‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hθ2)
    rw [Real.log_div (mul_ne_zero ha hb) (mul_pos two_pos hr).ne', Real.log_mul ha hb]
  rw [intervalIntegral.integral_congr_ae hae]
  have i1 : IntervalIntegrable (fun θ ↦ Real.log ‖circleMap 0 1 θ - ζ‖) volume 0 (2 * π) :=
    circleIntegrable_log_norm_sub_const (c := 0) (a := ζ) 1
  have i2 : IntervalIntegrable (fun θ ↦ Real.log ‖circleMap 0 1 θ - (starRingEnd ℂ) ζ‖) volume 0
      (2 * π) :=
    circleIntegrable_log_norm_sub_const (c := 0) (a := (starRingEnd ℂ) ζ) 1
  rw [intervalIntegral.integral_sub (i1.add i2) intervalIntegrable_const,
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  have a1 := circleAverage_log_norm_sub_const_eq_posLog (a := ζ)
  have a2 := circleAverage_log_norm_sub_const_eq_posLog (a := (starRingEnd ℂ) ζ)
  rw [Real.circleAverage_def, smul_eq_mul] at a1 a2
  have hζ' : 1 ≤ |‖ζ‖| := by rwa [abs_of_nonneg (norm_nonneg _)]
  rw [Complex.norm_conj, Real.posLog_eq_log hζ'] at a2
  rw [Real.posLog_eq_log hζ'] at a1
  have hπ : (2 * π)⁻¹ * (2 * π) = 1 := inv_mul_cancel₀ (by positivity)
  rw [Real.log_mul two_ne_zero hr.ne']
  linear_combination a1 + a2 - (Real.log 2 + Real.log ‖ζ‖) * hπ

end ClassicalAnalysis
