/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.RadialSurfaceMeasure
public import ClassicalAnalysis.SzegoDiagonals.Analysis.WeightedL2

@[expose] public section

/-!
# Explicit unitary change of a positive density on L2

For a measurable strictly positive real weight, multiplication by its square
root identifies the weighted and unweighted L2 spaces isometrically.  Both
directions below are constructed from actual pointwise representatives.
No abstract choice of an isomorphism of Hilbert spaces is used.

Clifford-free, the square-root density isometry for a general weight:
`ClassicalAnalysis/SzegoDiagonals/Analysis/WeightedL2.lean`; here its instances for the
Clifford-valued boundary and sphere spaces `HypersurfaceL2`, `CliffordSphereL2`.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis CliffordAnalysis
open ExistingRadialFamily ExistingWeightedL2

/-- Remove the actual radial surface Jacobian by multiplication by its
square root.  The resulting Hilbert space is independent of the parameter. -/
def weightedSphereL2Equiv (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (weightedSphereMeasure m hm P t)
      ≃ₗᵢ[ℝ] CliffordSphereL2 m :=
  sqrtDensityL2Equiv (continuous_jacobianWeight m hm P t ht).measurable
    (jacobianWeight_pos m hm P t ht)

/-- The fixed-Hilbert-space transport for the actual moving boundary:
pull back along the radial parametrization and multiply by the square root
of its surface Jacobian. -/
def radialBoundarySphereL2Equiv (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    HypersurfaceL2 ((P).domain (unitBallDomain m) t)
      ≃ₗᵢ[ℝ] CliffordSphereL2 m :=
  (boundaryWeightedSphereL2Equiv m hm P t ht).trans
    (weightedSphereL2Equiv m hm P t ht)

theorem boundaryWeightedSphereL2Equiv_ae (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (f : HypersurfaceL2 ((P).domain (unitBallDomain m) t)) :
    boundaryWeightedSphereL2Equiv m hm P t ht f =ᵐ[weightedSphereMeasure m hm P t]
      fun θ => f (sphereMap m hm P t θ) :=
  Lp.coeFn_compMeasurePreserving f (sphereMap_measurePreserving m hm P t ht)

/-- The forward transport acts on actual L² representatives by the
Jacobian square-root formula. -/
theorem radialBoundarySphereL2Equiv_ae (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (f : HypersurfaceL2 ((P).domain (unitBallDomain m) t)) :
    radialBoundarySphereL2Equiv m hm P t ht f =ᵐ[sphereMeasure m]
      fun θ => Real.sqrt (jacobianWeight m hm P t θ) • f (sphereMap m hm P t θ) := by
  have h1 := sqrtDensityL2Equiv_ae
    (continuous_jacobianWeight m hm P t ht).measurable
    (jacobianWeight_pos m hm P t ht) (boundaryWeightedSphereL2Equiv m hm P t ht f)
  have h2 := (absolutelyContinuous_weighted
    (continuous_jacobianWeight m hm P t ht).measurable
    (jacobianWeight_pos m hm P t ht)).ae_eq
      (boundaryWeightedSphereL2Equiv_ae m hm P t ht f)
  filter_upwards [h1, h2] with θ hθ1 hθ2
  exact hθ1.trans (congrArg (fun v => Real.sqrt (jacobianWeight m hm P t θ) • v) hθ2)

/-- The inverse of the geometric pullback is composition with the actual
inverse radial parametrization. -/
theorem boundaryWeightedSphereL2Equiv_symm (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (f : Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (weightedSphereMeasure m hm P t)) :
    (boundaryWeightedSphereL2Equiv m hm P t ht).symm f =
      Lp.compMeasurePreserving (sphereInverse m hm P t ht)
        (sphereInverse_measurePreserving m hm P t ht) f := by
  apply (boundaryWeightedSphereL2Equiv m hm P t ht).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change f = Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f)
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : sphereInverse m hm P t ht ∘ sphereMap m hm P t = id :=
    funext (sphereInverse_sphereMap m hm P t ht)
  simp only [he, Lp.compMeasurePreserving_id_apply]

theorem boundaryWeightedSphereL2Equiv_symm_ae (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (f : Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (weightedSphereMeasure m hm P t)) :
    (boundaryWeightedSphereL2Equiv m hm P t ht).symm f =ᵐ[
      ((P).domain (unitBallDomain m) t).surfaceMeasure]
      fun x => f (sphereInverse m hm P t ht x) := by
  rw [boundaryWeightedSphereL2Equiv_symm m hm P t ht f]
  exact Lp.coeFn_compMeasurePreserving f (sphereInverse_measurePreserving m hm P t ht)

/-- The inverse transport acts by inverse radial composition and the
reciprocal square root of the exact surface Jacobian. -/
theorem radialBoundarySphereL2Equiv_symm_ae (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (f : CliffordSphereL2 m) :
    (radialBoundarySphereL2Equiv m hm P t ht).symm f =ᵐ[
      ((P).domain (unitBallDomain m) t).surfaceMeasure]
      fun x => (Real.sqrt (jacobianWeight m hm P t (sphereInverse m hm P t ht x)))⁻¹ •
        f (sphereInverse m hm P t ht x) := by
  have h1 := boundaryWeightedSphereL2Equiv_symm_ae m hm P t ht
    ((weightedSphereL2Equiv m hm P t ht).symm f)
  have h2 := (sphereInverse_measurePreserving m hm P t ht).quasiMeasurePreserving.ae_eq_comp
    (sqrtDensityL2Equiv_symm_ae (continuous_jacobianWeight m hm P t ht).measurable
      (jacobianWeight_pos m hm P t ht) f)
  filter_upwards [h1, h2] with x hx1 hx2
  exact hx1.trans hx2

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingWeightedL2

open ClassicalAnalysis.SzegoDiagonals.ExistingWeightedL2

/-! ## The actual moving radial boundaries -/

open ClassicalAnalysis CliffordAnalysis
open ExistingRadialFamily ExistingLocalizedFamilies ExistingRadialSurfaceMeasure

/-- Remove the actual radial surface Jacobian by multiplication by its
square root.  The resulting Hilbert space is independent of the parameter. -/
def weightedSphereL2Equiv (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) :
    Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (weightedSphereMeasure m hm k t)
      ≃ₗᵢ[ℝ] CliffordSphereL2 m :=
  sqrtDensityL2Equiv (continuous_jacobianWeight m hm k t ht).measurable
    (jacobianWeight_pos m hm k t ht)

/-- The fixed-Hilbert-space transport for the actual moving boundary:
pull back along the radial parametrization and multiply by the square root
of its surface Jacobian. -/
def radialBoundarySphereL2Equiv (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) :
    HypersurfaceL2 ((profiles m hm k).domain (unitBallDomain m) t)
      ≃ₗᵢ[ℝ] CliffordSphereL2 m :=
  (boundaryWeightedSphereL2Equiv m hm k t ht).trans
    (weightedSphereL2Equiv m hm k t ht)

theorem boundaryWeightedSphereL2Equiv_ae (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (ht : ((profiles m hm k).lipSum t : ℝ) < 1)
    (f : HypersurfaceL2 ((profiles m hm k).domain (unitBallDomain m) t)) :
    boundaryWeightedSphereL2Equiv m hm k t ht f =ᵐ[weightedSphereMeasure m hm k t]
      fun θ => f (sphereMap m hm k t θ) :=
  ExistingGeneralRadial.boundaryWeightedSphereL2Equiv_ae m hm (profiles m hm k) t ht f

/-- The forward transport acts on actual L² representatives by the
Jacobian square-root formula. -/
theorem radialBoundarySphereL2Equiv_ae (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (ht : ((profiles m hm k).lipSum t : ℝ) < 1)
    (f : HypersurfaceL2 ((profiles m hm k).domain (unitBallDomain m) t)) :
    radialBoundarySphereL2Equiv m hm k t ht f =ᵐ[sphereMeasure m]
      fun θ => Real.sqrt (jacobianWeight m hm k t θ) • f (sphereMap m hm k t θ) :=
  ExistingGeneralRadial.radialBoundarySphereL2Equiv_ae m hm (profiles m hm k) t ht f

/-- The inverse of the geometric pullback is composition with the actual
inverse radial parametrization. -/
theorem boundaryWeightedSphereL2Equiv_symm (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (ht : ((profiles m hm k).lipSum t : ℝ) < 1)
    (f : Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (weightedSphereMeasure m hm k t)) :
    (boundaryWeightedSphereL2Equiv m hm k t ht).symm f =
      Lp.compMeasurePreserving (sphereInverse m hm k t ht)
        (sphereInverse_measurePreserving m hm k t ht) f :=
  ExistingGeneralRadial.boundaryWeightedSphereL2Equiv_symm m hm (profiles m hm k) t ht f

theorem boundaryWeightedSphereL2Equiv_symm_ae (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (ht : ((profiles m hm k).lipSum t : ℝ) < 1)
    (f : Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (weightedSphereMeasure m hm k t)) :
    (boundaryWeightedSphereL2Equiv m hm k t ht).symm f =ᵐ[
      ((profiles m hm k).domain (unitBallDomain m) t).surfaceMeasure]
      fun x => f (sphereInverse m hm k t ht x) :=
  ExistingGeneralRadial.boundaryWeightedSphereL2Equiv_symm_ae m hm (profiles m hm k) t ht f

/-- The inverse transport acts by inverse radial composition and the
reciprocal square root of the exact surface Jacobian. -/
theorem radialBoundarySphereL2Equiv_symm_ae (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (ht : ((profiles m hm k).lipSum t : ℝ) < 1)
    (f : CliffordSphereL2 m) :
    (radialBoundarySphereL2Equiv m hm k t ht).symm f =ᵐ[
      ((profiles m hm k).domain (unitBallDomain m) t).surfaceMeasure]
      fun x => (Real.sqrt (jacobianWeight m hm k t (sphereInverse m hm k t ht x)))⁻¹ •
        f (sphereInverse m hm k t ht x) :=
  ExistingGeneralRadial.radialBoundarySphereL2Equiv_symm_ae m hm (profiles m hm k) t ht f

end CliffordAnalysis.SzegoDiagonals.ExistingWeightedL2
