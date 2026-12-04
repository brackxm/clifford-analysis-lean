/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.SmoothSurfaceVariation

@[expose] public section

/-!
# Exact transport of the moving surface measure to the sphere

The previous change-of-variables identity concerned continuous tests.  Here it is promoted to
equality of the actual measures: the surface measure of the radial domain is the image of the
sphere measure with the Jacobian weight under the radial map, which is measure preserving with a
measurable inverse.  The `L²` isometries of the Clifford-valued boundary spaces built on it are
`CliffordAnalysis/Hardy/SzegoDiagonals/Geometry/RadialSurfaceMeasure.lean`.
-/

noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff

set_option maxRecDepth 4096

namespace ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingRadialWeight ExistingRadialPairing
open ExistingRadialJacobian ExistingSurfaceVariation ExistingSmoothSurfaceVariation
open ExistingShapeBridge
open RadialGramDensity ReproducingDifferentiation

/-- The radial parametrization `θ ↦ (1 + ∑ᵢ tᵢ φᵢ(θ)) θ` of the perturbed boundary by the sphere. -/
def sphereMap (m : ℕ) (_hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (θ : unitSphere m) : Ambient m :=
  (1 + (P).radialIncrement t θ) • θ.1

/-- The surface Jacobian of the radial parametrization, `ρ^{m-1} √(1 + |∇_T ρ|²/ρ²)`. -/
def jacobianWeight (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (θ : unitSphere m) : ℝ :=
  profileDensity m hm P (m - 1) θ t

/-- The sphere measure weighted by the surface Jacobian of the radial parametrization. -/
def weightedSphereMeasure (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters) :
    Measure (unitSphere m) :=
  (sphereMeasure m).withDensity (fun θ => ENNReal.ofReal (jacobianWeight m hm P t θ))

theorem sphereMap_eq_diffeo (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) (θ : unitSphere m) :
    sphereMap m hm P t θ = ((P).diffeo t ht).toHomeomorph θ :=
  ((P).diffeo_apply t ht θ).symm

theorem continuous_sphereMap (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    Continuous (sphereMap m hm P t) := by
  have he : sphereMap m hm P t =
      ((P).diffeo t ht).toHomeomorph ∘ Subtype.val := by
    funext θ
    exact sphereMap_eq_diffeo m hm P t ht θ
  rw [he]
  exact ((P).diffeo t ht).toHomeomorph.continuous.comp continuous_subtype_val

theorem sphereMap_mem_boundary (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) (θ : unitSphere m) :
    sphereMap m hm P t θ ∈ ((P).domain (unitBallDomain m) t).boundary := by
  rw [(P).domain_boundary (unitBallDomain m) ht]
  refine ⟨θ.1, ?_, rfl⟩
  simp [SmoothDomain.boundary, unitBallDomain, unitBallDefining]

theorem jacobianWeight_pos (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) (θ : unitSphere m) :
    0 < jacobianWeight m hm P t θ := by
  have hθ : (θ : Ambient m) ∈ (unitBallDomain m).boundary := by
    simp [SmoothDomain.boundary, unitBallDomain, unitBallDefining]
  have hr : 0 < RadialGramDensity.radius (fun i => (P).bump i θ) t := by
    rw [profile_radius_eq m hm P θ t]
    exact radialRadius_pos (P) t ht hθ
  unfold jacobianWeight profileDensity RadialGramDensity.density
  apply mul_pos (pow_pos hr _)
  apply Real.sqrt_pos.2
  exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
    (div_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem continuous_jacobianWeight (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    Continuous (jacobianWeight m hm P t) := by
  apply (smooth_densityKernel m (m - 1)).continuousOn.comp_continuous
    (continuous_const.prodMk (continuous_profileData m hm P))
  intro θ
  change RadialGramDensity.radius (fun i => (P).bump i θ) t ≠ 0
  rw [profile_radius_eq m hm P θ t]
  apply ne_of_gt (radialRadius_pos (P) t ht ?_)
  simp [SmoothDomain.boundary, unitBallDomain, unitBallDefining]

theorem weightedSphereMeasure_isFinite (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    IsFiniteMeasure (weightedSphereMeasure m hm P t) :=
  isFiniteMeasure_withDensity_ofReal
    (integrable_sphereMeasure_of_continuous (continuous_jacobianWeight m hm P t ht)).2

theorem integral_weightedSphereMeasure (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) (g : unitSphere m → ℝ) :
    (∫ θ, g θ ∂weightedSphereMeasure m hm P t) =
      ∫ θ, jacobianWeight m hm P t θ * g θ ∂sphereMeasure m := by
  rw [weightedSphereMeasure, integral_withDensity_eq_integral_toReal_smul
    (continuous_jacobianWeight m hm P t ht).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [ENNReal.toReal_ofReal (jacobianWeight_pos m hm P t ht θ).le]
  rfl

/-- Equality of the actual moving surface measure with the pushforward of
the explicit positive radial Jacobian weight. -/
theorem surfaceMeasure_eq_map_weightedSphereMeasure
    (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    ((P).domain (unitBallDomain m) t).surfaceMeasure =
      (weightedSphereMeasure m hm P t).map (sphereMap m hm P t) := by
  let := weightedSphereMeasure_isFinite m hm P t ht
  have hmap := continuous_sphereMap m hm P t ht
  let D := (P).domain (unitBallDomain m) t
  apply ext_of_forall_integral_contDiff_eq D.isCompact_boundary
    D.surfaceMeasure_compl_boundary
  · rw [Measure.map_apply hmap.measurable D.isClosed_boundary.measurableSet.compl]
    have he : sphereMap m hm P t ⁻¹' D.boundaryᶜ = ∅ := by
      ext θ
      constructor
      · intro hθ
        exact (hθ (sphereMap_mem_boundary m hm P t ht θ)).elim
      · intro hθ
        exact False.elim hθ
    rw [he, measure_empty]
  · intro φ hφ _
    rw [integral_map hmap.measurable.aemeasurable hφ.continuous.aestronglyMeasurable,
      integral_weightedSphereMeasure m hm P t ht]
    change surfaceIntegral m hm P φ t = _
    rw [surfaceIntegral_eq_smoothTestPairing m hm P hφ.continuous t ht]
    apply integral_congr_ae
    filter_upwards [] with θ
    change φ (RadialGramDensity.radius (fun i => (P).bump i θ) t • θ.1) *
        jacobianWeight m hm P t θ =
      jacobianWeight m hm P t θ * φ (sphereMap m hm P t θ)
    rw [profile_radius_eq m hm P θ t]
    exact mul_comm _ _

/-- The actual sphere parametrization is measure preserving from the
weighted sphere to the moving boundary. -/
theorem sphereMap_measurePreserving (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    MeasurePreserving (sphereMap m hm P t) (weightedSphereMeasure m hm P t)
      ((P).domain (unitBallDomain m) t).surfaceMeasure :=
  ⟨(continuous_sphereMap m hm P t ht).measurable,
    (surfaceMeasure_eq_map_weightedSphereMeasure m hm P t ht).symm⟩

/-- The inverse of the radial parametrization, from the perturbed boundary to the sphere. -/
def sphereInverse (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) (x : Ambient m) : unitSphere m :=
  ExistingSphereTransport.sphereRetraction m (by omega)
    (((P).diffeo t ht).toHomeomorph.symm x)

theorem sphereInverse_sphereMap (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) (θ : unitSphere m) :
    sphereInverse m hm P t ht (sphereMap m hm P t θ) = θ := by
  rw [sphereInverse, sphereMap_eq_diffeo m hm P t ht θ,
    Homeomorph.symm_apply_apply, ExistingSphereTransport.sphereRetraction_coe]

theorem measurable_sphereInverse (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    Measurable (sphereInverse m hm P t ht) :=
  (ExistingSphereTransport.measurable_sphereRetraction m (by omega)).comp
    ((P).diffeo t ht).toHomeomorph.symm.continuous.measurable

theorem sphereInverse_measurePreserving (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    MeasurePreserving (sphereInverse m hm P t ht)
      ((P).domain (unitBallDomain m) t).surfaceMeasure
      (weightedSphereMeasure m hm P t) := by
  refine ⟨measurable_sphereInverse m hm P t ht, ?_⟩
  rw [surfaceMeasure_eq_map_weightedSphereMeasure m hm P t ht,
    Measure.map_map (measurable_sphereInverse m hm P t ht)
      (continuous_sphereMap m hm P t ht).measurable]
  have he : sphereInverse m hm P t ht ∘ sphereMap m hm P t = id :=
    funext (sphereInverse_sphereMap m hm P t ht)
  rw [he, Measure.map_id]

end ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace ClassicalAnalysis.SzegoDiagonals.ExistingRadialSurfaceMeasure

open ExistingRadialFamily ExistingLocalizedFamilies ExistingRadialWeight
open ExistingRadialPairing ExistingRadialJacobian ExistingSurfaceVariation
open ExistingSmoothSurfaceVariation

/-- The radial parametrization `θ ↦ (1 + ∑ᵢ tᵢ φᵢ(θ)) θ` of the plateau boundary by the sphere. -/
def sphereMap (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (θ : unitSphere m) : Ambient m :=
  (1 + (profiles m hm k).radialIncrement t θ) • θ.1

/-- The surface Jacobian of the plateau radial parametrization, `ρ^{m-1} √(1 + |∇_T ρ|²/ρ²)`. -/
def jacobianWeight (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (θ : unitSphere m) : ℝ :=
  profileDensity m hm k (m - 1) θ t

/-- The sphere measure weighted by the surface Jacobian of the plateau radial parametrization. -/
def weightedSphereMeasure (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters) :
    Measure (unitSphere m) :=
  (sphereMeasure m).withDensity (fun θ => ENNReal.ofReal (jacobianWeight m hm k t θ))

theorem sphereMap_eq_diffeo (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) (θ : unitSphere m) :
    sphereMap m hm k t θ = ((profiles m hm k).diffeo t ht).toHomeomorph θ :=
  ExistingGeneralRadial.sphereMap_eq_diffeo m hm (profiles m hm k) t ht θ

theorem continuous_sphereMap (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) :
    Continuous (sphereMap m hm k t) :=
  ExistingGeneralRadial.continuous_sphereMap m hm (profiles m hm k) t ht

theorem sphereMap_mem_boundary (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) (θ : unitSphere m) :
    sphereMap m hm k t θ ∈ ((profiles m hm k).domain (unitBallDomain m) t).boundary :=
  ExistingGeneralRadial.sphereMap_mem_boundary m hm (profiles m hm k) t ht θ

theorem jacobianWeight_pos (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) (θ : unitSphere m) :
    0 < jacobianWeight m hm k t θ :=
  ExistingGeneralRadial.jacobianWeight_pos m hm (profiles m hm k) t ht θ

theorem continuous_jacobianWeight (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) :
    Continuous (jacobianWeight m hm k t) :=
  ExistingGeneralRadial.continuous_jacobianWeight m hm (profiles m hm k) t ht

theorem weightedSphereMeasure_isFinite (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) :
    IsFiniteMeasure (weightedSphereMeasure m hm k t) :=
  ExistingGeneralRadial.weightedSphereMeasure_isFinite m hm (profiles m hm k) t ht

theorem integral_weightedSphereMeasure (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) (g : unitSphere m → ℝ) :
    (∫ θ, g θ ∂weightedSphereMeasure m hm k t) =
      ∫ θ, jacobianWeight m hm k t θ * g θ ∂sphereMeasure m :=
  ExistingGeneralRadial.integral_weightedSphereMeasure m hm (profiles m hm k) t ht g

/-- Equality of the actual moving surface measure with the pushforward of
the explicit positive radial Jacobian weight. -/
theorem surfaceMeasure_eq_map_weightedSphereMeasure
    (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) :
    ((profiles m hm k).domain (unitBallDomain m) t).surfaceMeasure =
      (weightedSphereMeasure m hm k t).map (sphereMap m hm k t) :=
  ExistingGeneralRadial.surfaceMeasure_eq_map_weightedSphereMeasure m hm (profiles m hm k) t ht

/-- The actual sphere parametrization is measure preserving from the
weighted sphere to the moving boundary. -/
theorem sphereMap_measurePreserving (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) :
    MeasurePreserving (sphereMap m hm k t) (weightedSphereMeasure m hm k t)
      ((profiles m hm k).domain (unitBallDomain m) t).surfaceMeasure :=
  ExistingGeneralRadial.sphereMap_measurePreserving m hm (profiles m hm k) t ht

/-- The inverse of the plateau radial parametrization, from the boundary to the sphere. -/
def sphereInverse (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) (x : Ambient m) : unitSphere m :=
  ExistingSphereTransport.sphereRetraction m (by omega)
    (((profiles m hm k).diffeo t ht).toHomeomorph.symm x)

theorem sphereInverse_sphereMap (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) (θ : unitSphere m) :
    sphereInverse m hm k t ht (sphereMap m hm k t θ) = θ :=
  ExistingGeneralRadial.sphereInverse_sphereMap m hm (profiles m hm k) t ht θ

theorem measurable_sphereInverse (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) :
    Measurable (sphereInverse m hm k t ht) :=
  ExistingGeneralRadial.measurable_sphereInverse m hm (profiles m hm k) t ht

theorem sphereInverse_measurePreserving (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) :
    MeasurePreserving (sphereInverse m hm k t ht)
      ((profiles m hm k).domain (unitBallDomain m) t).surfaceMeasure
      (weightedSphereMeasure m hm k t) :=
  ExistingGeneralRadial.sphereInverse_measurePreserving m hm (profiles m hm k) t ht

end ClassicalAnalysis.SzegoDiagonals.ExistingRadialSurfaceMeasure
