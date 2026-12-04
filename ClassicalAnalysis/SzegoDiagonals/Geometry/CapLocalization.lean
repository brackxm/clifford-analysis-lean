/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

/-!
# Localization of probability integrals on shrinking caps

This module proves the shrinking-support limit, rather than assuming weak
convergence of the measures or the desired convergence of their integrals.
It uses actual Mathlib measures, almost-everywhere support bounds, and Bochner
integrals.  There are no admitted proofs.

The main theorem applies to the four-fold product of cap probability measures
by taking `E` to be the product space and `x` to be the tuple of cap centers.
Only continuity at that tuple is required.  Global continuity or global
boundedness of the kernel expression is unnecessary: almost-everywhere
measurability and the shrinking support imply eventual integrability.

This checks the final localization step after the exact fourth-variation
integral formula has been proved for the genuine Szegő kernel.  It does not
assert that analytic identity or construct the particular cap measures.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace ClassicalAnalysis.SzegoDiagonals.CapLocalization

variable {E : Type*} [MeasurableSpace E]

/-- An a.e. bound relative to a constant implies integrability on a finite
measure, provided the integrand is a.e. strongly measurable. -/
theorem integrable_of_ae_abs_sub_le
    {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ} {c ε : ℝ}
    (hf : AEStronglyMeasurable f μ)
    (hbound : ∀ᵐ y ∂μ, |f y - c| ≤ ε) : Integrable f μ := by
  apply Integrable.of_bound hf (|c| + ε)
  filter_upwards [hbound] with y hy
  rw [Real.norm_eq_abs]
  calc
    |f y| = |f y - c + c| := by rw [sub_add_cancel]
    _ ≤ |f y - c| + |c| := abs_add_le _ _
    _ ≤ ε + |c| := add_le_add hy le_rfl
    _ = |c| + ε := add_comm _ _

/-- Quantitative localization estimate for an actual probability integral.
The probability normalization is what removes the total-mass factor. -/
theorem abs_integral_sub_const_le
    {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ} {c ε : ℝ}
    (hf : Integrable f μ)
    (hbound : ∀ᵐ y ∂μ, |f y - c| ≤ ε) :
    |(∫ y, f y ∂μ) - c| ≤ ε := by
  have hnorm : ∀ᵐ y ∂μ, ‖f y - c‖ ≤ ε := by
    simpa only [Real.norm_eq_abs] using hbound
  have h := norm_integral_le_of_norm_le_const
    (μ := μ) (f := fun y => f y - c) hnorm
  simpa [integral_sub hf (integrable_const c), Real.norm_eq_abs] using h

section Metric

variable [PseudoMetricSpace E]
variable {ι : Type*} {l : Filter ι}
variable {μ : ι → Measure E} {r : ι → ℝ} {f : E → ℝ} {x : E}

/-- Probability measures supported a.e. inside balls of radius tending to
zero integrate a function continuous at the center to its value there.

The hypotheses permit finitely many or filter-negligible exceptional indices.
Integrability is derived in the proof from local continuity, the support
bound, finite measure, and eventual a.e. strong measurability.
-/
theorem tendsto_integral_of_shrinking_support
    (hprob : ∀ i, IsProbabilityMeasure (μ i))
    (hf : ContinuousAt f x)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable f (μ i))
    (hr : Tendsto r l (𝓝 0))
    (hsupport : ∀ᶠ i in l, ∀ᵐ y ∂μ i, dist y x ≤ r i) :
    Tendsto (fun i => ∫ y, f y ∂μ i) l (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ :=
    Metric.continuousAt_iff.mp hf (ε / 2) (half_pos hε)
  have hrδ : ∀ᶠ i in l, r i < δ := hr (Iio_mem_nhds hδ)
  filter_upwards [hmeas, hsupport, hrδ] with i hmi hsi hri
  have : IsProbabilityMeasure (μ i) := hprob i
  have hbound : ∀ᵐ y ∂μ i, |f y - f x| ≤ ε / 2 := by
    filter_upwards [hsi] with y hy
    have hc := hδf (lt_of_le_of_lt hy hri)
    simpa only [Real.dist_eq] using hc.le
  have hi : Integrable f (μ i) := integrable_of_ae_abs_sub_le hmi hbound
  have hle := abs_integral_sub_const_le hi hbound
  simpa only [Real.dist_eq] using lt_of_le_of_lt hle (half_lt_self hε)

/-- Version for families whose integrability is already known. -/
theorem tendsto_integral_of_shrinking_support_of_integrable
    (hprob : ∀ i, IsProbabilityMeasure (μ i))
    (hf : ContinuousAt f x)
    (hint : ∀ᶠ i in l, Integrable f (μ i))
    (hr : Tendsto r l (𝓝 0))
    (hsupport : ∀ᶠ i in l, ∀ᵐ y ∂μ i, dist y x ≤ r i) :
    Tendsto (fun i => ∫ y, f y ∂μ i) l (𝓝 (f x)) :=
  tendsto_integral_of_shrinking_support hprob hf
    (hint.mono fun _ hi => hi.aestronglyMeasurable) hr hsupport

/-- Multiplying by a fixed kernel-normalization factor commutes with the
localization limit; in the application the factor is `σ_m⁻⁵`. -/
theorem tendsto_scaled_integral_of_shrinking_support
    (c : ℝ) (hprob : ∀ i, IsProbabilityMeasure (μ i))
    (hf : ContinuousAt f x)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable f (μ i))
    (hr : Tendsto r l (𝓝 0))
    (hsupport : ∀ᶠ i in l, ∀ᵐ y ∂μ i, dist y x ≤ r i) :
    Tendsto (fun i => c * ∫ y, f y ∂μ i) l (𝓝 (c * f x)) :=
  tendsto_const_nhds.mul
    (tendsto_integral_of_shrinking_support hprob hf hmeas hr hsupport)

/-- Positive values of the localized integrals eventually follow from a
positive center value, rather than being assumed as part of localization. -/
theorem eventually_pos_integral_of_shrinking_support
    (hprob : ∀ i, IsProbabilityMeasure (μ i))
    (hf : ContinuousAt f x) (hfx : 0 < f x)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable f (μ i))
    (hr : Tendsto r l (𝓝 0))
    (hsupport : ∀ᶠ i in l, ∀ᵐ y ∂μ i, dist y x ≤ r i) :
    ∀ᶠ i in l, 0 < ∫ y, f y ∂μ i :=
  (tendsto_integral_of_shrinking_support hprob hf hmeas hr hsupport)
    (Ioi_mem_nhds hfx)

end Metric

end ClassicalAnalysis.SzegoDiagonals.CapLocalization
