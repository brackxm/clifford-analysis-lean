/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Analysis.WeightedL2
public import ClassicalAnalysis.SzegoDiagonals.Cauchy.CauchyColumn

@[expose] public section

/-!
# The actual Cauchy column in fixed sphere coordinates

An explicit smooth finite-dimensional formula represents the transported
Cauchy evaluation column at the origin.  Its identification uses the actual
normal, actual fundamental solution, and actual surface-measure isometry.

Clifford-free, the joint radius, slope and conormal and the Cauchy region:
`ClassicalAnalysis/SzegoDiagonals/Cauchy/CauchyColumn.lean`.
-/

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingCauchyColumn

open ClassicalAnalysis.SzegoDiagonals.ExistingCauchyColumn

open ExistingRadialFamily ExistingLocalizedFamilies ExistingShapeBridge
open ExistingRadialJacobian ExistingRadialNormal ExistingRadialWeight
open ExistingRadialPairing ExistingSmoothSurfaceVariation
open ExistingRadialSurfaceMeasure ExistingWeightedL2 RadialGramDensity

/-- The Clifford coordinates of the vector `∑ xⱼ eⱼ` of a point `x ∈ ℝᵐ`, as a continuous linear
map. -/
def vectorCoordinates (m : ℕ) :
    Ambient m →L[ℝ] EuclideanSpace ℝ (Finset (Fin m)) :=
  (cliffordCoordinatesEuclideanEquiv m).toContinuousLinearMap.comp (normalCoordMap m)

theorem vectorCoordinates_apply (m : ℕ) (v : Ambient m) :
    vectorCoordinates m v = cliffordEuclideanCoord m
      (CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m v)) := rfl

/-- The finite-dimensional formula includes the square root of the actual
surface Jacobian, as required by the fixed-space isometry. -/
def cauchyColumnKernel (n : ℕ) (q : Parameters × SurfaceData (n + 1)) :
    EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
  (Real.sqrt (density n q.2.1.1 q.2.1.2 q.1) *
    (-((sphereMeasure (n + 1)).real univ)⁻¹ * (jointRadius (n + 1) q ^ (n + 1))⁻¹)) •
    cliffordMulE2 (n + 1)
      (vectorCoordinates (n + 1) (‖jointConormal (n + 1) q‖⁻¹ • jointConormal (n + 1) q))
      (vectorCoordinates (n + 1) (jointRadius (n + 1) q • q.2.2))

theorem smooth_cauchyColumnKernel (n : ℕ) :
    ContDiffOn ℝ ∞ (cauchyColumnKernel n) (cauchyRegion (n + 1)) := by
  intro q hq
  have hR := (smooth_jointRadius (n + 1)).contDiffAt (x := q)
  have hS := (smooth_jointSlope (n + 1)).contDiffAt (x := q)
  have hC := (smooth_jointConormal (n + 1)).contDiffAt (x := q)
  have hq' : 0 < jointRadius (n + 1) q ∧ jointConormal (n + 1) q ≠ 0 := hq
  have hQ := (hS.norm_sq (𝕜 := ℝ)).div (hR.pow 2) (pow_ne_zero 2 hq'.1.ne')
  have hpos : 0 < 1 + ‖jointSlope (n + 1) q‖ ^ 2 / jointRadius (n + 1) q ^ 2 := by
    positivity
  have hD : ContDiffAt ℝ ∞
      (fun q : Parameters × SurfaceData (n + 1) => density n q.2.1.1 q.2.1.2 q.1) q :=
    (hR.pow n).mul ((contDiffAt_const.add hQ).sqrt hpos.ne')
  have hDpos : 0 < density n q.2.1.1 q.2.1.2 q.1 :=
    mul_pos (pow_pos hq'.1 n) (Real.sqrt_pos.2 hpos)
  have hN := ((hC.norm ℝ hq'.2).inv (norm_ne_zero_iff.mpr hq'.2)).smul hC
  have hNC := (vectorCoordinates (n + 1)).contDiff.contDiffAt.comp q hN
  have hX := (vectorCoordinates (n + 1)).contDiff.contDiffAt.comp q
    (hR.smul (contDiff_snd.snd.contDiffAt))
  have hM := ((cliffordMulE2 (n + 1)).contDiff.contDiffAt.comp q hNC).clm_apply hX
  exact ((hD.sqrt hDpos.ne').mul
    (contDiffAt_const.mul ((hR.pow (n + 1)).inv (pow_ne_zero _ hq'.1.ne')))).smul hM
      |>.contDiffWithinAt

end CliffordAnalysis.SzegoDiagonals.ExistingCauchyColumn

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingRadialWeight ExistingRadialPairing
open ExistingRadialJacobian ExistingRadialNormal ExistingSmoothSurfaceVariation
open ExistingWeightedL2 ExistingShapeBridge ExistingCauchyColumn
open RadialGramDensity

set_option maxRecDepth 4096

/-- Exact pointwise identification with the actual Cauchy kernel. -/
theorem cauchyColumnKernel_eq (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (θ : unitSphere (n + 1)) :
    cauchyColumnKernel n (t, surfaceData (n + 1) hm P θ) =
      Real.sqrt (jacobianWeight (n + 1) hm P t θ) • cliffordEuclideanCoord (n + 1)
        (cauchyKernelFun ((P).domain (unitBallDomain (n + 1)) t) 0
          (sphereMap (n + 1) hm P t θ)) := by
  have hθ : (θ : Ambient (n + 1)) ∈ (unitBallDomain (n + 1)).boundary := by
    simp [SmoothDomain.boundary, unitBallDomain, unitBallDefining]
  have hR := radialRadius_pos (P) t ht hθ
  have hnorm : ‖sphereMap (n + 1) hm P t θ‖ = 1 + (P).radialIncrement t θ := by
    rw [sphereMap, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      norm_eq_one_of_mem_unitBall_boundary hθ, mul_one]
  rw [cauchyKernelFun_eq_normal_mul, sub_zero, fundamentalSolution_eq_smul_ι,
    euclideanNorm_euclideanSpaceEquiv, hnorm, cliffordNormal, sphereMap,
    normal_radialDomain _ t ht hθ, mul_smul_comm, map_smul, smul_smul]
  simp only [cauchyColumnKernel, jointRadius_surfaceData, jointConormal_surfaceData,
    vectorCoordinates_apply, cliffordMulE2_apply]
  rfl

/-- Complete the actual radial boundary isometry at every parameter.
Outside the admissible region the existing domain itself is the unit ball,
so the existing unit-ball isometry supplies the remaining values. -/
def radialBoundaryTransport (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters) :
    HypersurfaceL2 ((P).domain (unitBallDomain m) t)
      ≃ₗᵢ[ℝ] CliffordSphereL2 m := by
  classical
  exact if ht : ((P).lipSum t : ℝ) < 1 then
    radialBoundarySphereL2Equiv m hm P t ht else by
      have hD : (P).domain (unitBallDomain m) t = unitBallDomain m := by
        simp only [RadialProfiles.domain, dite_eq_right ht]
      rw [hD]
      exact ExistingSphereTransport.unitBallSphereL2Equiv m (by omega)

theorem radialBoundaryTransport_eq (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    radialBoundaryTransport m hm P t = radialBoundarySphereL2Equiv m hm P t ht := by
  simp only [radialBoundaryTransport, dite_eq_left ht]

theorem zero_mem_radial_domainInner (m : ℕ) (_hm : 4 ≤ m) (P : RadialProfiles m) (t : Parameters) :
    (0 : EuclideanPoint m) ∈ domainInner ((P).domain (unitBallDomain m) t) := by
  change (euclideanSpaceEquiv m).symm 0 ∈ ((P).domain (unitBallDomain m) t).inner
  rw [map_zero]
  apply (P).zero_mem_domain
  change ‖(0 : Ambient m)‖ ^ 2 - 1 < 0
  norm_num

/-- This is the actual Cauchy column at every parameter, expressed in the
fixed sphere Hilbert space. -/
def radialCauchyColumn (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (t : Parameters) :
    CliffordSphereL2 (n + 1) :=
  radialBoundaryTransport (n + 1) hm P t
    (cauchyKernelL2 ((P).domain (unitBallDomain (n + 1)) t) 0)

/-- The explicit smooth kernel is an almost-everywhere representative of
the actual transported evaluation column, with no extra identity assumed. -/
theorem radialCauchyColumn_ae_eq (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1) :
    radialCauchyColumn n hm P t =ᵐ[sphereMeasure (n + 1)]
      fun θ => cauchyColumnKernel n (t, surfaceData (n + 1) hm P θ) := by
  have hmem := memLp_cauchyKernelFun
    ((P).domain (unitBallDomain (n + 1)) t)
    (notMem_domainBoundary_of_mem_domainInner _ (zero_mem_radial_domainInner (n + 1) hm P t))
  have hc := boundaryL2_ae_eq hmem
  have hpull := (absolutelyContinuous_weighted
    (continuous_jacobianWeight (n + 1) hm P t ht).measurable
    (jacobianWeight_pos (n + 1) hm P t ht)).ae_eq
      ((sphereMap_measurePreserving (n + 1) hm P t ht).quasiMeasurePreserving.ae_eq_comp hc)
  rw [radialCauchyColumn, radialBoundaryTransport_eq _ _ _ _ ht]
  filter_upwards [radialBoundarySphereL2Equiv_ae (n + 1) hm P t ht
    (cauchyKernelL2 ((P).domain (unitBallDomain (n + 1)) t) 0), hpull]
    with θ hθ hcol
  rw [cauchyColumnKernel_eq n hm P t ht θ, hθ]
  exact congrArg (fun v => Real.sqrt (jacobianWeight (n + 1) hm P t θ) • v) hcol

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

set_option maxRecDepth 2000

namespace CliffordAnalysis.SzegoDiagonals.ExistingCauchyColumn

open ClassicalAnalysis.SzegoDiagonals.ExistingCauchyColumn

open ExistingRadialFamily ExistingLocalizedFamilies ExistingShapeBridge
open ExistingRadialJacobian ExistingRadialNormal ExistingRadialWeight
open ExistingRadialPairing ExistingSmoothSurfaceVariation
open ExistingRadialSurfaceMeasure ExistingWeightedL2 RadialGramDensity

theorem jointRadius_surfaceData (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (θ : unitSphere m) :
    jointRadius m (t, surfaceData m hm k θ) = 1 + (profiles m hm k).radialIncrement t θ :=
  ExistingGeneralRadial.jointRadius_surfaceData m hm (profiles m hm k) t θ

theorem jointConormal_surfaceData (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (θ : unitSphere m) :
    jointConormal m (t, surfaceData m hm k θ) = radialConormal (profiles m hm k) t θ :=
  ExistingGeneralRadial.jointConormal_surfaceData m hm (profiles m hm k) t θ

theorem surfaceData_mem_cauchyRegion (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (ht : ((profiles m hm k).lipSum t : ℝ) < 1) (θ : unitSphere m) :
    (t, surfaceData m hm k θ) ∈ cauchyRegion m :=
  ExistingGeneralRadial.surfaceData_mem_cauchyRegion m hm (profiles m hm k) t ht θ

/-- Exact pointwise identification with the actual Cauchy kernel. -/
theorem cauchyColumnKernel_eq (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) (ht : ((profiles (n + 1) hm k).lipSum t : ℝ) < 1)
    (θ : unitSphere (n + 1)) :
    cauchyColumnKernel n (t, surfaceData (n + 1) hm k θ) =
      Real.sqrt (jacobianWeight (n + 1) hm k t θ) • cliffordEuclideanCoord (n + 1)
        (cauchyKernelFun ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t) 0
          (sphereMap (n + 1) hm k t θ)) :=
  ExistingGeneralRadial.cauchyColumnKernel_eq n hm (profiles (n+1) hm k) t ht θ

/-- Complete the actual radial boundary isometry at every parameter.
Outside the admissible region the existing domain itself is the unit ball,
so the existing unit-ball isometry supplies the remaining values. -/
def radialBoundaryTransport (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters) :
    HypersurfaceL2 ((profiles m hm k).domain (unitBallDomain m) t)
      ≃ₗᵢ[ℝ] CliffordSphereL2 m := by
  classical
  exact if ht : ((profiles m hm k).lipSum t : ℝ) < 1 then
    radialBoundarySphereL2Equiv m hm k t ht else by
      have hD : (profiles m hm k).domain (unitBallDomain m) t = unitBallDomain m := by
        simp only [RadialProfiles.domain, dite_eq_right ht]
      rw [hD]
      exact ExistingSphereTransport.unitBallSphereL2Equiv m (by omega)

theorem radialBoundaryTransport_eq (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters)
    (ht : ((profiles m hm k).lipSum t : ℝ) < 1) :
    radialBoundaryTransport m hm k t = radialBoundarySphereL2Equiv m hm k t ht :=
  ExistingGeneralRadial.radialBoundaryTransport_eq m hm (profiles m hm k) t ht

theorem zero_mem_radial_domainInner (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (t : Parameters) :
    (0 : EuclideanPoint m) ∈ domainInner ((profiles m hm k).domain (unitBallDomain m) t) :=
  ExistingGeneralRadial.zero_mem_radial_domainInner m hm (profiles m hm k) t

/-- This is the actual Cauchy column at every parameter, expressed in the
fixed sphere Hilbert space. -/
def radialCauchyColumn (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (t : Parameters) :
    CliffordSphereL2 (n + 1) :=
  radialBoundaryTransport (n + 1) hm k t
    (cauchyKernelL2 ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t) 0)

/-- The explicit smooth kernel is an almost-everywhere representative of
the actual transported evaluation column, with no extra identity assumed. -/
theorem radialCauchyColumn_ae_eq (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) (ht : ((profiles (n + 1) hm k).lipSum t : ℝ) < 1) :
    radialCauchyColumn n hm k t =ᵐ[sphereMeasure (n + 1)]
      fun θ => cauchyColumnKernel n (t, surfaceData (n + 1) hm k θ) :=
  ExistingGeneralRadial.radialCauchyColumn_ae_eq n hm (profiles (n+1) hm k) t ht

end CliffordAnalysis.SzegoDiagonals.ExistingCauchyColumn
