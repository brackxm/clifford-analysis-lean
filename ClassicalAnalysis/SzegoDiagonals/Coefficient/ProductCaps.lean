/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.CapLocalization

@[expose] public section

/-!
# Localization for finite products of cap probability measures

The support of the actual Mathlib product measure is controlled from the
individual almost-everywhere cap-support bounds.  A finite nonempty product
has the supremum metric, so the same radius bounds the distance of the full
configuration from its tuple of centers.  The intended index type is `Fin 4`.

The integral limit then follows from the proved probability-integral
localization theorem.  Neither product support nor integral convergence is
assumed.  Integrability follows eventually from continuity at the center and
almost-everywhere strong measurability.  This module contains no admitted proofs.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace ClassicalAnalysis.SzegoDiagonals.ProductCaps

variable {J X : Type*} [Fintype J] [MeasurableSpace X]

/-- An explicit family of probability-measure proofs gives probability
normalization of Mathlib's finite product measure. -/
theorem pi_isProbabilityMeasure {μ : J → Measure X}
    (hprob : ∀ j, IsProbabilityMeasure (μ j)) :
    IsProbabilityMeasure (Measure.pi μ) := by
  have : ∀ j, IsProbabilityMeasure (μ j) := hprob
  infer_instance

variable [Nonempty J] [PseudoMetricSpace X]

/-- Individual a.e. cap bounds imply the corresponding joint a.e. bound in
the finite product's supremum metric.  The radius need not be assumed positive:
the assertion remains valid even when a negative-radius support is impossible. -/
theorem ae_pi_dist_le {μ : J → Measure X} [∀ j, SigmaFinite (μ j)]
    {x : J → X} {r : ℝ}
    (hsupport : ∀ j, ∀ᵐ y ∂μ j, dist y (x j) ≤ r) :
    ∀ᵐ y ∂Measure.pi μ, dist y x ≤ r := by
  have hcoordinates : ∀ j, ∀ᵐ y ∂Measure.pi μ, dist (y j) (x j) ≤ r :=
    fun j => (Measure.tendsto_eval_ae_ae (μ := μ) (i := j)).eventually (hsupport j)
  exact (Filter.eventually_all.mpr hcoordinates).mono fun _ hy =>
    dist_pi_le_iff'.mpr hy

variable {ι : Type*} {l : Filter ι}
variable {μ : ι → J → Measure X} {r : ι → ℝ}
variable {f : (J → X) → ℝ} {x : J → X}

/-- Finitely many eventual coordinate-support statements hold jointly
eventually, and hence control the product-measure support. -/
theorem eventually_ae_pi_dist_le
    (hprob : ∀ i j, IsProbabilityMeasure (μ i j))
    (hsupport : ∀ j, ∀ᶠ i in l, ∀ᵐ y ∂μ i j, dist y (x j) ≤ r i) :
    ∀ᶠ i in l, ∀ᵐ y ∂Measure.pi (μ i), dist y x ≤ r i := by
  filter_upwards [Filter.eventually_all.mpr hsupport] with i hi
  have : ∀ j, IsProbabilityMeasure (μ i j) := hprob i
  exact ae_pi_dist_le hi

/-- Continuous integrands localize under finite products of shrinking cap
probability measures.  Only the individual cap-support bounds are hypotheses. -/
theorem tendsto_integral_pi_of_shrinking_support
    (hprob : ∀ i j, IsProbabilityMeasure (μ i j))
    (hf : ContinuousAt f x)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable f (Measure.pi (μ i)))
    (hr : Tendsto r l (𝓝 0))
    (hsupport : ∀ j, ∀ᶠ i in l, ∀ᵐ y ∂μ i j, dist y (x j) ≤ r i) :
    Tendsto (fun i => ∫ y, f y ∂Measure.pi (μ i)) l (𝓝 (f x)) :=
  CapLocalization.tendsto_integral_of_shrinking_support
    (fun i => pi_isProbabilityMeasure (hprob i)) hf hmeas hr
    (eventually_ae_pi_dist_le hprob hsupport)

/-- A fixed scalar normalization, such as the inverse fifth power of sphere
area, can be kept outside the product integral. -/
theorem tendsto_scaled_integral_pi_of_shrinking_support
    (c : ℝ) (hprob : ∀ i j, IsProbabilityMeasure (μ i j))
    (hf : ContinuousAt f x)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable f (Measure.pi (μ i)))
    (hr : Tendsto r l (𝓝 0))
    (hsupport : ∀ j, ∀ᶠ i in l, ∀ᵐ y ∂μ i j, dist y (x j) ≤ r i) :
    Tendsto (fun i => c * ∫ y, f y ∂Measure.pi (μ i)) l (𝓝 (c * f x)) :=
  tendsto_const_nhds.mul
    (tendsto_integral_pi_of_shrinking_support hprob hf hmeas hr hsupport)

/-- A positive value at the center forces the localized product integrals
to be positive eventually. -/
theorem eventually_pos_integral_pi_of_shrinking_support
    (hprob : ∀ i j, IsProbabilityMeasure (μ i j))
    (hf : ContinuousAt f x) (hfx : 0 < f x)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable f (Measure.pi (μ i)))
    (hr : Tendsto r l (𝓝 0))
    (hsupport : ∀ j, ∀ᶠ i in l, ∀ᵐ y ∂μ i j, dist y (x j) ≤ r i) :
    ∀ᶠ i in l, 0 < ∫ y, f y ∂Measure.pi (μ i) :=
  (tendsto_integral_pi_of_shrinking_support hprob hf hmeas hr hsupport)
    (Ioi_mem_nhds hfx)

end ClassicalAnalysis.SzegoDiagonals.ProductCaps
