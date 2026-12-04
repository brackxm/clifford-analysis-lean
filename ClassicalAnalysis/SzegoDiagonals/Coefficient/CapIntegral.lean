/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.Centers
public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialFamily
public import ClassicalAnalysis.SzegoDiagonals.Coefficient.ProductCaps

@[expose] public section

/-!
# Localization of the explicit coefficient on the actual Euclidean sphere

This module integrates the scalar four-point coefficient against finite
products of actual sphere probability measures. Individual shrinking-cap
supports imply convergence to the explicit positive center coefficient.
Measurability is proved from the coordinate formula; it is not a hypothesis.

The remaining identification with the fourth variation of the genuine Szegő
kernel is a separate analytic statement. No such identification is assumed
or asserted in this module, and there are no admitted proofs.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingCapIntegral

/-- The explicit scalar coefficient evaluated on actual Euclidean sphere points. -/
def sphereIntegrand (m : ℕ) (hm : 4 ≤ m) (σ : ℝ) :
    (Fin 4 → unitSphere m) → ℝ :=
  fun u => CapCoefficient.integrand hm σ (ExistingCenters.configuration u)

/-- The coefficient integral against four cap marginals. -/
def capIntegral (m : ℕ) (hm : 4 ≤ m) (σ : ℝ)
    (μ : Fin 4 → Measure (unitSphere m)) : ℝ :=
  ∫ u, sphereIntegrand m hm σ u ∂Measure.pi μ

theorem measurable_sphereIntegrand (m : ℕ) (hm : 4 ≤ m) (σ : ℝ) :
    Measurable (sphereIntegrand m hm σ) :=
  (CapCoefficient.measurable_integrand hm σ).comp
    (ExistingCenters.continuous_configuration m).measurable

theorem continuousAt_sphereIntegrand (d : ℕ) (hm : 4 ≤ 4 + d) (σ : ℝ) :
    ContinuousAt (sphereIntegrand (4 + d) hm σ) (ExistingCenters.sphere d) :=
  ExistingCenters.continuousAt_integrand_on_sphere d hm σ

theorem sphereIntegrand_centers (d : ℕ) (hm : 4 ≤ 4 + d) (σ : ℝ) :
    sphereIntegrand (4 + d) hm σ (ExistingCenters.sphere d) =
      GeneralDimension.normalizedCenterCoefficient (4 + d) σ :=
  ExistingCenters.integrand_sphere d hm σ

/-- The cap-integral limit follows from actual probability marginals and their
individual Euclidean support bounds. No separate measurability or integrability
assumptions are needed. -/
theorem tendsto_capIntegral
    (d : ℕ) (hm : 4 ≤ 4 + d) (σ : ℝ)
    {ι : Type*} {l : Filter ι}
    {μ : ι → Fin 4 → Measure (unitSphere (4 + d))} {r : ι → ℝ}
    (hprob : ∀ i j, IsProbabilityMeasure (μ i j))
    (hr : Tendsto r l (𝓝 0))
    (hsupport : ∀ j, ∀ᶠ i in l,
      ∀ᵐ y ∂μ i j, dist y (ExistingCenters.sphere d j) ≤ r i) :
    Tendsto (fun i => capIntegral (4 + d) hm σ (μ i)) l
      (𝓝 (GeneralDimension.normalizedCenterCoefficient (4 + d) σ)) := by
  rw [← sphereIntegrand_centers d hm σ]
  exact ProductCaps.tendsto_integral_pi_of_shrinking_support hprob
    (continuousAt_sphereIntegrand d hm σ)
    (Filter.Eventually.of_forall fun _ =>
      (measurable_sphereIntegrand (4 + d) hm σ).aestronglyMeasurable) hr hsupport

/-- A positive sphere-area normalization gives eventually positive actual
cap integrals, since the computed center coefficient is strictly positive. -/
theorem eventually_pos_capIntegral
    (d : ℕ) (hm : 4 ≤ 4 + d) {σ : ℝ} (hσ : 0 < σ)
    {ι : Type*} {l : Filter ι}
    {μ : ι → Fin 4 → Measure (unitSphere (4 + d))} {r : ι → ℝ}
    (hprob : ∀ i j, IsProbabilityMeasure (μ i j))
    (hr : Tendsto r l (𝓝 0))
    (hsupport : ∀ j, ∀ᶠ i in l,
      ∀ᵐ y ∂μ i j, dist y (ExistingCenters.sphere d j) ≤ r i) :
    ∀ᶠ i in l, 0 < capIntegral (4 + d) hm σ (μ i) :=
  (tendsto_capIntegral d hm σ hprob hr hsupport)
    (Ioi_mem_nhds (GeneralDimension.normalizedCenterCoefficient_pos hm hσ))

/-- In particular, the normalization provided by the existing library's
actual Euclidean sphere area satisfies the required positivity. -/
theorem eventually_pos_capIntegral_actualArea
    (d : ℕ) (hm : 4 ≤ 4 + d)
    {ι : Type*} {l : Filter ι}
    {μ : ι → Fin 4 → Measure (unitSphere (4 + d))} {r : ι → ℝ}
    (hprob : ∀ i j, IsProbabilityMeasure (μ i j))
    (hr : Tendsto r l (𝓝 0))
    (hsupport : ∀ j, ∀ᶠ i in l,
      ∀ᵐ y ∂μ i j, dist y (ExistingCenters.sphere d j) ≤ r i) :
    ∀ᶠ i in l,
      0 < capIntegral (4 + d) hm ((sphereMeasure (4 + d)).real Set.univ) (μ i) :=
  eventually_pos_capIntegral d hm
    (sphereMeasure_real_univ_pos
      (lt_of_lt_of_le (by decide : 0 < 4) (Nat.le_add_right 4 d)))
    hprob hr hsupport

section ConcreteCaps

open ExistingRadialFamily

variable {m : ℕ}

/-- The actual normalized cap probability measure, obtained by multiplying
the existing sphere measure by the smooth nonnegative cap profile. -/
def capMeasure (v : unitSphere m) (r : ℝ) : Measure (unitSphere m) :=
  (sphereMeasure m).withDensity
    (fun θ => ENNReal.ofReal (capProfile v r (θ : Ambient m)))

theorem continuous_capProfile_on_sphere (v : unitSphere m) (r : ℝ) :
    Continuous (fun θ : unitSphere m => capProfile v r (θ : Ambient m)) :=
  (smooth_capProfile v r).continuous.comp continuous_subtype_val

/-- Probability normalization follows from the proved real surface integral
of the normalized bump, via the Bochner-to-Lebesgue integral identity. -/
theorem capMeasure_isProbabilityMeasure (v : unitSphere m) {r : ℝ}
    (hr : 0 < r) : IsProbabilityMeasure (capMeasure v r) := by
  refine ⟨?_⟩
  have hi := integrable_sphereMeasure_of_continuous
    (continuous_capProfile_on_sphere v r)
  have hnonneg : ∀ᵐ θ : unitSphere m ∂sphereMeasure m,
      0 ≤ capProfile v r (θ : Ambient m) :=
    Filter.Eventually.of_forall fun θ => capProfile_nonneg v hr θ
  rw [capMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hnonneg, integral_capProfile v hr]
  norm_num

/-- The measure is concentrated in the actual Euclidean spherical cap of
radius `2 * r`, as follows from the smooth profile's support theorem. -/
theorem ae_capMeasure_dist_le (v : unitSphere m) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ θ ∂capMeasure v r, dist θ v ≤ 2 * r := by
  rw [capMeasure,
    ae_withDensity_iff (continuous_capProfile_on_sphere v r).measurable.ennreal_ofReal]
  apply Filter.Eventually.of_forall
  intro θ hθ
  have hprofile : capProfile v r (θ : Ambient m) ≠ 0 := by
    intro hzero
    apply hθ
    simp only [hzero, ENNReal.ofReal_zero]
  exact (show dist (θ : Ambient m) (v : Ambient m) < 2 * r from
    support_capProfile_subset v hr hprofile).le

/-- Four concrete normalized cap marginals at the prescribed centers. -/
def capMeasures (v : Fin 4 → unitSphere m) (k : ℕ) :
    Fin 4 → Measure (unitSphere m) :=
  fun j => capMeasure (v j) (capWidth k)

theorem capMeasures_isProbabilityMeasure (v : Fin 4 → unitSphere m) (k : ℕ)
    (j : Fin 4) : IsProbabilityMeasure (capMeasures v k j) :=
  capMeasure_isProbabilityMeasure (v j) (capWidth_pos k)

theorem ae_capMeasures_dist_le (v : Fin 4 → unitSphere m) (k : ℕ) (j : Fin 4) :
    ∀ᵐ θ ∂capMeasures v k j, dist θ (v j) ≤ 2 * capWidth k :=
  ae_capMeasure_dist_le (v j) (capWidth_pos k)

/-- The explicit fourth-order scalar integral for the same normalized cap
profiles that define the genuine radial domain family. -/
def localizedCapIntegral (hm : 4 ≤ m) (σ : ℝ)
    (v : Fin 4 → unitSphere m) (k : ℕ) : ℝ :=
  capIntegral m hm σ (capMeasures v k)

/-- The fully concrete cap limit, with actual sphere measure and normalized
smooth bump marginals. Every measure and support hypothesis is discharged. -/
theorem tendsto_localizedCapIntegral (d : ℕ) (hm : 4 ≤ 4 + d) (σ : ℝ) :
    Tendsto
      (fun k => localizedCapIntegral hm σ (ExistingCenters.sphere d) k) atTop
      (𝓝 (GeneralDimension.normalizedCenterCoefficient (4 + d) σ)) := by
  exact tendsto_capIntegral d hm σ
    (capMeasures_isProbabilityMeasure (ExistingCenters.sphere d))
    (by simpa only [mul_zero] using capWidth_tendsto.const_mul (2 : ℝ))
    (fun j => Filter.Eventually.of_forall fun k =>
      ae_capMeasures_dist_le (ExistingCenters.sphere d) k j)

/-- The same concrete limit in ambient-dimension notation, using the proved
transport of the explicit centers. -/
theorem tendsto_localizedCapIntegral_inDimension
    (m : ℕ) (hm : 4 ≤ m) (σ : ℝ) :
    Tendsto
      (fun k => localizedCapIntegral hm σ (ExistingCenters.sphereInDimension m hm) k)
      atTop (𝓝 (GeneralDimension.normalizedCenterCoefficient m σ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa only [ExistingCenters.sphereInDimension_four_add] using
    tendsto_localizedCapIntegral d hm σ

/-- The concrete scalar cap integrals are eventually strictly positive. -/
theorem eventually_pos_localizedCapIntegral
    (d : ℕ) (hm : 4 ≤ 4 + d) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ k in atTop,
      0 < localizedCapIntegral hm σ (ExistingCenters.sphere d) k :=
  (tendsto_localizedCapIntegral d hm σ)
    (Ioi_mem_nhds (GeneralDimension.normalizedCenterCoefficient_pos hm hσ))

/-- Concrete eventual positivity with the existing sphere-area normalization. -/
theorem eventually_pos_localizedCapIntegral_actualArea (d : ℕ) (hm : 4 ≤ 4 + d) :
    ∀ᶠ k in atTop,
      0 < localizedCapIntegral hm ((sphereMeasure (4 + d)).real Set.univ)
        (ExistingCenters.sphere d) k :=
  eventually_pos_localizedCapIntegral d hm
    (sphereMeasure_real_univ_pos
      (lt_of_lt_of_le (by decide : 0 < 4) (Nat.le_add_right 4 d)))

/-- Ambient-dimension form of concrete positivity with the actual sphere area. -/
theorem eventually_pos_localizedCapIntegral_inDimension
    (m : ℕ) (hm : 4 ≤ m) :
    ∀ᶠ k in atTop,
      0 < localizedCapIntegral hm ((sphereMeasure m).real Set.univ)
        (ExistingCenters.sphereInDimension m hm) k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa only [ExistingCenters.sphereInDimension_four_add] using
    eventually_pos_localizedCapIntegral_actualArea d hm

end ConcreteCaps

end ClassicalAnalysis.SzegoDiagonals.ExistingCapIntegral
