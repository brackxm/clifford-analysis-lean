/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialSurfaceMeasure
public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.LocalizedFamilies
public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.SphereTransport

@[expose] public section

/-!
# Exact transport of the moving surface measure to the sphere

The previous change-of-variables identity concerned continuous tests.  Here
it is promoted to equality of the actual measures.  Thus measurable and L²
functions can be transported as well; no additional change-of-variables
identity for rough functions is assumed.

Clifford-free, the transport of the surface measure itself:
`ClassicalAnalysis/SzegoDiagonals/Geometry/RadialSurfaceMeasure.lean`.
-/

noncomputable section

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingRadialWeight ExistingRadialPairing
open ExistingRadialJacobian ExistingSurfaceVariation ExistingSmoothSurfaceVariation
open ExistingShapeBridge
open RadialGramDensity ReproducingDifferentiation

set_option maxRecDepth 4096

/-- The pullback is an actual linear isometry on L², not only a rule for
continuous representatives.  Its codomain carries the Jacobian weight. -/
def boundaryToWeightedSphereL2 (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    HypersurfaceL2 ((P).domain (unitBallDomain m) t) →ₗᵢ[ℝ]
      Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (weightedSphereMeasure m hm P t) :=
  Lp.compMeasurePreservingₗᵢ ℝ (sphereMap m hm P t)
    (sphereMap_measurePreserving m hm P t ht)

/-- Pulling back by the actual radial map identifies the moving boundary
L² space with the sphere L² space carrying the explicit Jacobian weight.
Removing that weight by multiplication by its square root is a separate
identification needed for a fixed Hilbert-space operator family. -/
def boundaryWeightedSphereL2Equiv (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    HypersurfaceL2 ((P).domain (unitBallDomain m) t) ≃ₗᵢ[ℝ]
      Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (weightedSphereMeasure m hm P t) := by
  apply LinearIsometryEquiv.ofSurjective (boundaryToWeightedSphereL2 m hm P t ht)
  intro f
  refine ⟨Lp.compMeasurePreserving (sphereInverse m hm P t ht)
    (sphereInverse_measurePreserving m hm P t ht) f, ?_⟩
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = f
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : sphereInverse m hm P t ht ∘ sphereMap m hm P t = id :=
    funext (sphereInverse_sphereMap m hm P t ht)
  simp only [he, Lp.compMeasurePreserving_id_apply]

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingRadialSurfaceMeasure

open ClassicalAnalysis.SzegoDiagonals.ExistingRadialSurfaceMeasure

open ExistingRadialFamily ExistingLocalizedFamilies ExistingRadialWeight
open ExistingRadialPairing ExistingRadialJacobian ExistingSurfaceVariation
open ExistingSmoothSurfaceVariation

/-- The pullback is an actual linear isometry on L², not only a rule for
continuous representatives.  Its codomain carries the Jacobian weight. -/
def boundaryToWeightedSphereL2 (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) :
    HypersurfaceL2 ((profiles m hm k).domain (unitBallDomain m) t) →ₗᵢ[ℝ]
      Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (weightedSphereMeasure m hm k t) :=
  Lp.compMeasurePreservingₗᵢ ℝ (sphereMap m hm k t)
    (sphereMap_measurePreserving m hm k t ht)

/-- Pulling back by the actual radial map identifies the moving boundary
L² space with the sphere L² space carrying the explicit Jacobian weight.
Removing that weight by multiplication by its square root is a separate
identification needed for a fixed Hilbert-space operator family. -/
def boundaryWeightedSphereL2Equiv (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) :
    HypersurfaceL2 ((profiles m hm k).domain (unitBallDomain m) t) ≃ₗᵢ[ℝ]
      Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (weightedSphereMeasure m hm k t) := by
  apply LinearIsometryEquiv.ofSurjective (boundaryToWeightedSphereL2 m hm k t ht)
  intro f
  refine ⟨Lp.compMeasurePreserving (sphereInverse m hm k t ht)
    (sphereInverse_measurePreserving m hm k t ht) f, ?_⟩
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = f
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : sphereInverse m hm k t ht ∘ sphereMap m hm k t = id :=
    funext (sphereInverse_sphereMap m hm k t ht)
  simp only [he, Lp.compMeasurePreserving_id_apply]

end CliffordAnalysis.SzegoDiagonals.ExistingRadialSurfaceMeasure
