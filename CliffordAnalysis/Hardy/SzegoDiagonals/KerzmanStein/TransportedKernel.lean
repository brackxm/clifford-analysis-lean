/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Analysis.WeightedL2
public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialNormal
public import CliffordAnalysis.Hardy.SzegoDiagonals.KerzmanStein.MovingKernel

@[expose] public section

/-!
# The actual Kerzman--Stein operator on the fixed sphere

The radial boundary isometry is given by composition with the boundary
parametrization followed by multiplication by the square root of its
surface Jacobian.  Here that explicit action is used to identify the
transported, actual Kerzman--Stein operator with its fixed-sphere integral
kernel, including arbitrary L² inputs.

This file establishes a change-of-variables identity.  Parameter
regularity of the singular kernel and the fourth-variation formula are
separate obligations.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open InnerProductSpace Metric ExistingRadialFamily ExistingRadialWeight ExistingRadialPairing
open ExistingRadialJacobian ExistingRadialNormal ExistingSmoothSurfaceVariation
open ExistingWeightedL2 ExistingShapeBridge ExistingMovingKernel
open RadialGramDensity

set_option maxRecDepth 4096

/-- The actual parametrization is a closed embedding of the compact
sphere.  Consequently its integral change of variables applies to all
representatives, rather than only continuous test functions. -/
theorem sphereMap_isClosedEmbedding (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    Topology.IsClosedEmbedding (sphereMap m hm P t) := by
  apply (continuous_sphereMap m hm P t ht).isClosedEmbedding
  intro θ η h
  have he := congrArg (sphereInverse m hm P t ht) h
  simpa only [sphereInverse_sphereMap] using he

section SurfaceIntegrals

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact vector-valued change of variables for the actual surface
measure, with its explicit radial Jacobian. -/
theorem integral_surfaceMeasure_eq_sphere (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (g : Ambient m → V) :
    (∫ x, g x ∂((P).domain (unitBallDomain m) t).surfaceMeasure) =
      ∫ θ, jacobianWeight m hm P t θ • g (sphereMap m hm P t θ) ∂sphereMeasure m := by
  rw [surfaceMeasure_eq_map_weightedSphereMeasure m hm P t ht,
    (sphereMap_isClosedEmbedding m hm P t ht).integral_map,
    weightedSphereMeasure, integral_withDensity_eq_integral_toReal_smul
      (continuous_jacobianWeight m hm P t ht).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [ENNReal.toReal_ofReal (jacobianWeight_pos m hm P t ht θ).le]

/-- Integrability is preserved by the same exact change of variables. -/
theorem integrable_surfaceMeasure_iff (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (g : Ambient m → V) :
    Integrable g ((P).domain (unitBallDomain m) t).surfaceMeasure ↔
      Integrable (fun θ => jacobianWeight m hm P t θ • g (sphereMap m hm P t θ))
        (sphereMeasure m) := by
  rw [surfaceMeasure_eq_map_weightedSphereMeasure m hm P t ht,
    (sphereMap_isClosedEmbedding m hm P t ht).measurableEmbedding.integrable_map_iff,
    weightedSphereMeasure, integrable_withDensity_iff_integrable_smul'
      (continuous_jacobianWeight m hm P t ht).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (jacobianWeight_pos m hm P t ht _).le,
    Function.comp_apply]

end SurfaceIntegrals

/-- The inverse unitary, evaluated at the actual boundary parametrization,
is multiplication by the reciprocal Jacobian square root. -/
theorem inverse_transport_comp_sphereMap_ae (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (f : CliffordSphereL2 m) :
    (fun θ => (radialBoundarySphereL2Equiv m hm P t ht).symm f (sphereMap m hm P t θ))
      =ᵐ[sphereMeasure m] fun θ => (Real.sqrt (jacobianWeight m hm P t θ))⁻¹ • f θ := by
  have h := (absolutelyContinuous_weighted
    (continuous_jacobianWeight m hm P t ht).measurable
    (jacobianWeight_pos m hm P t ht)).ae_eq
      ((sphereMap_measurePreserving m hm P t ht).quasiMeasurePreserving.ae_eq_comp
        (radialBoundarySphereL2Equiv_symm_ae m hm P t ht f))
  filter_upwards [h] with θ hθ
  simpa only [Function.comp_apply, sphereInverse_sphereMap] using hθ

/-- The explicit operator-valued kernel of the unitarily transported
Kerzman--Stein operator. -/
def radialKerzmanSteinKernelCLM (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (t : Parameters)
    (θ η : unitSphere (n + 1)) :
    EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
  (Real.sqrt (jacobianWeight (n + 1) hm P t θ) *
    Real.sqrt (jacobianWeight (n + 1) hm P t η)) •
    kerzmanSteinKernelCLM ((P).domain (unitBallDomain (n + 1)) t)
      (sphereMap (n + 1) hm P t θ) (sphereMap (n + 1) hm P t η)

theorem radialKerzmanSteinKernelCLM_apply (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (θ η : unitSphere (n + 1))
    (v : EuclideanSpace ℝ (Finset (Fin (n + 1)))) :
    radialKerzmanSteinKernelCLM n hm P t θ η v =
      Real.sqrt (jacobianWeight (n + 1) hm P t θ) •
        kerzmanSteinKernelCLM ((P).domain (unitBallDomain (n + 1)) t)
          (sphereMap (n + 1) hm P t θ) (sphereMap (n + 1) hm P t η)
          (Real.sqrt (jacobianWeight (n + 1) hm P t η) • v) := by
  simp only [radialKerzmanSteinKernelCLM, smul_apply, map_smul, smul_smul]

theorem measurable_radialKerzmanSteinKernelCLM (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1) :
    Measurable (Function.uncurry (radialKerzmanSteinKernelCLM n hm P t)) := by
  have hF := (continuous_sphereMap (n + 1) hm P t ht).measurable
  have hJ := (continuous_jacobianWeight (n + 1) hm P t ht).sqrt.measurable
  exact ((hJ.comp measurable_fst).mul (hJ.comp measurable_snd)).smul
    ((measurable_kerzmanSteinKernelCLM
      ((P).domain (unitBallDomain (n + 1)) t)).comp
      ((hF.comp measurable_fst).prodMk (hF.comp measurable_snd)))

/-- The actual bounded operator, conjugated by the explicit radial
boundary isometry. -/
def radialKerzmanSteinOp (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    CliffordSphereL2 (n + 1) →L[ℝ] CliffordSphereL2 (n + 1) :=
  transportedKerzmanSteinOp (by omega)
    (radialBoundarySphereL2Equiv (n + 1) hm P t ht)

/-- The inner integral after inverse transport and exact surface
change of variables. -/
theorem integral_kernel_inverse_transport (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (f : CliffordSphereL2 (n + 1)) (ξ : Ambient (n + 1)) :
    (∫ ζ, kerzmanSteinKernelCLM
      ((P).domain (unitBallDomain (n + 1)) t) ξ ζ
        ((radialBoundarySphereL2Equiv (n + 1) hm P t ht).symm f ζ)
      ∂((P).domain (unitBallDomain (n + 1)) t).surfaceMeasure) =
      ∫ η, Real.sqrt (jacobianWeight (n + 1) hm P t η) •
        kerzmanSteinKernelCLM
          ((P).domain (unitBallDomain (n + 1)) t) ξ
          (sphereMap (n + 1) hm P t η) (f η) ∂sphereMeasure (n + 1) := by
  rw [integral_surfaceMeasure_eq_sphere (n + 1) hm P t ht]
  apply integral_congr_ae
  filter_upwards [inverse_transport_comp_sphereMap_ae (n + 1) hm P t ht f] with η hη
  rw [hη, map_smul, smul_smul, ← div_eq_mul_inv, Real.div_sqrt]

/-- Absolute integrability of an actual kernel row is preserved by the
inverse transport and the exact surface change of variables. -/
theorem integrable_kernel_inverse_transport (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (f : CliffordSphereL2 (n + 1)) (ξ : Ambient (n + 1))
    (hi : Integrable (fun ζ => kerzmanSteinKernelCLM
      ((P).domain (unitBallDomain (n + 1)) t) ξ ζ
        ((radialBoundarySphereL2Equiv (n + 1) hm P t ht).symm f ζ))
      ((P).domain (unitBallDomain (n + 1)) t).surfaceMeasure) :
    Integrable (fun η => Real.sqrt (jacobianWeight (n + 1) hm P t η) •
      kerzmanSteinKernelCLM
        ((P).domain (unitBallDomain (n + 1)) t) ξ
        (sphereMap (n + 1) hm P t η) (f η)) (sphereMeasure (n + 1)) := by
  apply ((integrable_surfaceMeasure_iff (n + 1) hm P t ht _).mp hi).congr
  filter_upwards [inverse_transport_comp_sphereMap_ae (n + 1) hm P t ht f] with η hη
  rw [hη, map_smul, smul_smul, ← div_eq_mul_inv, Real.div_sqrt]

/-- The actual transported operator has the explicit fixed-sphere kernel
for every L² input, in the almost-everywhere sense. -/
theorem radialKerzmanSteinOp_ae_eq (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (f : CliffordSphereL2 (n + 1)) :
    radialKerzmanSteinOp n hm P t ht f =ᵐ[sphereMeasure (n + 1)]
      fun θ => ∫ η, radialKerzmanSteinKernelCLM n hm P t θ η (f η)
        ∂sphereMeasure (n + 1) := by
  let D := (P).domain (unitBallDomain (n + 1)) t
  let e := radialBoundarySphereL2Equiv (n + 1) hm P t ht
  let g := e.symm f
  have h1 := radialBoundarySphereL2Equiv_ae (n + 1) hm P t ht
    (kerzmanSteinOp D (by omega) g)
  have h2 := (absolutelyContinuous_weighted
    (continuous_jacobianWeight (n + 1) hm P t ht).measurable
    (jacobianWeight_pos (n + 1) hm P t ht)).ae_eq
      ((sphereMap_measurePreserving (n + 1) hm P t ht).quasiMeasurePreserving.ae_eq_comp
        (kerzmanSteinOp_ae_eq D (by omega) g))
  filter_upwards [h1, h2] with θ hθ1 hθ2
  calc
    radialKerzmanSteinOp n hm P t ht f θ =
        Real.sqrt (jacobianWeight (n + 1) hm P t θ) •
          kerzmanSteinOp D (by omega) g (sphereMap (n + 1) hm P t θ) := hθ1
    _ = Real.sqrt (jacobianWeight (n + 1) hm P t θ) •
        (∫ ζ, kerzmanSteinKernelCLM D (sphereMap (n + 1) hm P t θ) ζ (g ζ)
          ∂D.surfaceMeasure) := congrArg (fun v =>
            Real.sqrt (jacobianWeight (n + 1) hm P t θ) • v) hθ2
    _ = Real.sqrt (jacobianWeight (n + 1) hm P t θ) •
        (∫ η, Real.sqrt (jacobianWeight (n + 1) hm P t η) •
          kerzmanSteinKernelCLM D (sphereMap (n + 1) hm P t θ)
            (sphereMap (n + 1) hm P t η) (f η) ∂sphereMeasure (n + 1)) := by
      rw [integral_kernel_inverse_transport n hm P t ht f]
    _ = ∫ η, radialKerzmanSteinKernelCLM n hm P t θ η (f η)
        ∂sphereMeasure (n + 1) := by
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [] with η
      simp only [radialKerzmanSteinKernelCLM, smul_apply, smul_smul, D]

/-- The integrals in the transported kernel formula are absolutely
integrable for almost every output point, for every L² input. -/
theorem ae_integrable_radialKerzmanSteinKernelCLM (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (f : CliffordSphereL2 (n + 1)) :
    ∀ᵐ θ ∂sphereMeasure (n + 1),
      Integrable (fun η => radialKerzmanSteinKernelCLM n hm P t θ η (f η))
        (sphereMeasure (n + 1)) := by
  let D := (P).domain (unitBallDomain (n + 1)) t
  let g := (radialBoundarySphereL2Equiv (n + 1) hm P t ht).symm f
  have hsource := ae_integrable_schurIntegral (aestronglyMeasurable_kerzmanSteinKernelCLM D)
    (exists_schur_bounds_kerzmanSteinKernelCLM D (by omega)).choose_spec.1
    (exists_schur_bounds_kerzmanSteinKernelCLM D (by omega)).choose_spec.2 (Lp.memLp g)
  have hpull := (absolutelyContinuous_weighted
    (continuous_jacobianWeight (n + 1) hm P t ht).measurable
    (jacobianWeight_pos (n + 1) hm P t ht)).ae_le
      ((sphereMap_measurePreserving (n + 1) hm P t ht).quasiMeasurePreserving.ae hsource)
  filter_upwards [hpull] with θ hθ
  have hi := (integrable_kernel_inverse_transport n hm P t ht f
    (sphereMap (n + 1) hm P t θ) hθ).smul
      (Real.sqrt (jacobianWeight (n + 1) hm P t θ))
  simpa only [radialKerzmanSteinKernelCLM, smul_apply, Pi.smul_def, smul_smul] using hi

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingTransportedKernel

open ExistingRadialFamily ExistingLocalizedFamilies ExistingRadialSurfaceMeasure
open ExistingWeightedL2 ExistingMovingKernel

/-- The actual parametrization is a closed embedding of the compact
sphere.  Consequently its integral change of variables applies to all
representatives, rather than only continuous test functions. -/
theorem sphereMap_isClosedEmbedding (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) :
    Topology.IsClosedEmbedding (sphereMap m hm k t) :=
  ExistingGeneralRadial.sphereMap_isClosedEmbedding m hm (profiles m hm k) t ht

section SurfaceIntegrals

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact vector-valued change of variables for the actual surface
measure, with its explicit radial Jacobian. -/
theorem integral_surfaceMeasure_eq_sphere (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (ht : ((profiles m hm k).lipSum t : ℝ) < 1)
    (g : Ambient m → V) :
    (∫ x, g x ∂((profiles m hm k).domain (unitBallDomain m) t).surfaceMeasure) =
      ∫ θ, jacobianWeight m hm k t θ • g (sphereMap m hm k t θ) ∂sphereMeasure m :=
  ExistingGeneralRadial.integral_surfaceMeasure_eq_sphere m hm (profiles m hm k) t ht g

/-- Integrability is preserved by the same exact change of variables. -/
theorem integrable_surfaceMeasure_iff (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (ht : ((profiles m hm k).lipSum t : ℝ) < 1)
    (g : Ambient m → V) :
    Integrable g ((profiles m hm k).domain (unitBallDomain m) t).surfaceMeasure ↔
      Integrable (fun θ => jacobianWeight m hm k t θ • g (sphereMap m hm k t θ))
        (sphereMeasure m) :=
  ExistingGeneralRadial.integrable_surfaceMeasure_iff m hm (profiles m hm k) t ht g

end SurfaceIntegrals

/-- The inverse unitary, evaluated at the actual boundary parametrization,
is multiplication by the reciprocal Jacobian square root. -/
theorem inverse_transport_comp_sphereMap_ae (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (ht : ((profiles m hm k).lipSum t : ℝ) < 1)
    (f : CliffordSphereL2 m) :
    (fun θ => (radialBoundarySphereL2Equiv m hm k t ht).symm f (sphereMap m hm k t θ))
      =ᵐ[sphereMeasure m] fun θ => (Real.sqrt (jacobianWeight m hm k t θ))⁻¹ • f θ :=
  ExistingGeneralRadial.inverse_transport_comp_sphereMap_ae m hm (profiles m hm k) t ht f

/-- The explicit operator-valued kernel of the unitarily transported
Kerzman--Stein operator. -/
def radialKerzmanSteinKernelCLM (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (t : Parameters)
    (θ η : unitSphere (n + 1)) :
    EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
  (Real.sqrt (jacobianWeight (n + 1) hm k t θ) *
    Real.sqrt (jacobianWeight (n + 1) hm k t η)) •
    kerzmanSteinKernelCLM ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t)
      (sphereMap (n + 1) hm k t θ) (sphereMap (n + 1) hm k t η)

theorem radialKerzmanSteinKernelCLM_apply (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) (θ η : unitSphere (n + 1))
    (v : EuclideanSpace ℝ (Finset (Fin (n + 1)))) :
    radialKerzmanSteinKernelCLM n hm k t θ η v =
      Real.sqrt (jacobianWeight (n + 1) hm k t θ) •
        kerzmanSteinKernelCLM ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t)
          (sphereMap (n + 1) hm k t θ) (sphereMap (n + 1) hm k t η)
          (Real.sqrt (jacobianWeight (n + 1) hm k t η) • v) :=
  ExistingGeneralRadial.radialKerzmanSteinKernelCLM_apply n hm (profiles (n+1) hm k) t θ η v

theorem measurable_radialKerzmanSteinKernelCLM (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) (ht : ((profiles (n + 1) hm k).lipSum t : ℝ) < 1) :
    Measurable (Function.uncurry (radialKerzmanSteinKernelCLM n hm k t)) :=
  ExistingGeneralRadial.measurable_radialKerzmanSteinKernelCLM n hm (profiles (n+1) hm k) t ht

/-- The actual bounded operator, conjugated by the explicit radial
boundary isometry. -/
def radialKerzmanSteinOp (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (t : Parameters)
    (ht : ((profiles (n + 1) hm k).lipSum t : ℝ) < 1) :
    CliffordSphereL2 (n + 1) →L[ℝ] CliffordSphereL2 (n + 1) :=
  transportedKerzmanSteinOp (by omega)
    (radialBoundarySphereL2Equiv (n + 1) hm k t ht)

/-- The inner integral after inverse transport and exact surface
change of variables. -/
theorem integral_kernel_inverse_transport (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) (ht : ((profiles (n + 1) hm k).lipSum t : ℝ) < 1)
    (f : CliffordSphereL2 (n + 1)) (ξ : Ambient (n + 1)) :
    (∫ ζ, kerzmanSteinKernelCLM
      ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t) ξ ζ
        ((radialBoundarySphereL2Equiv (n + 1) hm k t ht).symm f ζ)
      ∂((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t).surfaceMeasure) =
      ∫ η, Real.sqrt (jacobianWeight (n + 1) hm k t η) •
        kerzmanSteinKernelCLM
          ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t) ξ
          (sphereMap (n + 1) hm k t η) (f η) ∂sphereMeasure (n + 1) :=
  ExistingGeneralRadial.integral_kernel_inverse_transport n hm (profiles (n+1) hm k) t ht f ξ

/-- Absolute integrability of an actual kernel row is preserved by the
inverse transport and the exact surface change of variables. -/
theorem integrable_kernel_inverse_transport (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) (ht : ((profiles (n + 1) hm k).lipSum t : ℝ) < 1)
    (f : CliffordSphereL2 (n + 1)) (ξ : Ambient (n + 1))
    (hi : Integrable (fun ζ => kerzmanSteinKernelCLM
      ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t) ξ ζ
        ((radialBoundarySphereL2Equiv (n + 1) hm k t ht).symm f ζ))
      ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t).surfaceMeasure) :
    Integrable (fun η => Real.sqrt (jacobianWeight (n + 1) hm k t η) •
      kerzmanSteinKernelCLM
        ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t) ξ
        (sphereMap (n + 1) hm k t η) (f η)) (sphereMeasure (n + 1)) :=
  ExistingGeneralRadial.integrable_kernel_inverse_transport n hm (profiles (n+1) hm k) t ht f ξ hi

/-- The actual transported operator has the explicit fixed-sphere kernel
for every L² input, in the almost-everywhere sense. -/
theorem radialKerzmanSteinOp_ae_eq (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) (ht : ((profiles (n + 1) hm k).lipSum t : ℝ) < 1)
    (f : CliffordSphereL2 (n + 1)) :
    radialKerzmanSteinOp n hm k t ht f =ᵐ[sphereMeasure (n + 1)]
      fun θ => ∫ η, radialKerzmanSteinKernelCLM n hm k t θ η (f η)
        ∂sphereMeasure (n + 1) :=
  ExistingGeneralRadial.radialKerzmanSteinOp_ae_eq n hm (profiles (n+1) hm k) t ht f

/-- The integrals in the transported kernel formula are absolutely
integrable for almost every output point, for every L² input. -/
theorem ae_integrable_radialKerzmanSteinKernelCLM (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) (ht : ((profiles (n + 1) hm k).lipSum t : ℝ) < 1)
    (f : CliffordSphereL2 (n + 1)) :
    ∀ᵐ θ ∂sphereMeasure (n + 1),
      Integrable (fun η => radialKerzmanSteinKernelCLM n hm k t θ η (f η))
        (sphereMeasure (n + 1)) :=
  ExistingGeneralRadial.ae_integrable_radialKerzmanSteinKernelCLM n hm (profiles (n+1) hm k) t ht f

end CliffordAnalysis.SzegoDiagonals.ExistingTransportedKernel
