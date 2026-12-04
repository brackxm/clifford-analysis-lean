/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Cauchy.CauchyColumn
public import ClassicalAnalysis.SzegoDiagonals.KerzmanStein.KernelSmoothness

@[expose] public section

/-!
# Smooth finite-data formula for the actual transported Kerzman--Stein kernel

The formula includes both square-root surface-Jacobian factors.  It is
jointly smooth off the diagonal and agrees with the actual operator-valued
kernel on the constructed radial domains.  This establishes pointwise
parameter regularity; uniform singular-kernel estimates require a separate
argument.

Clifford-free, the surface position, unit normal and square-root Jacobian:
`ClassicalAnalysis/SzegoDiagonals/KerzmanStein/KernelSmoothness.lean`.
-/

noncomputable section

set_option maxRecDepth 2000

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingKernelSmoothness

open ClassicalAnalysis.SzegoDiagonals.ExistingKernelSmoothness

open ExistingRadialFamily ExistingLocalizedFamilies ExistingShapeBridge
open ExistingRadialJacobian ExistingRadialNormal ExistingRadialWeight
open ExistingRadialPairing ExistingSmoothSurfaceVariation
open ExistingRadialSurfaceMeasure ExistingCauchyColumn RadialGramDensity

theorem smooth_surfacePosition (m : ℕ) : ContDiff ℝ ∞ (surfacePosition m) :=
  (smooth_jointRadius m).smul contDiff_snd.snd

theorem smooth_surfaceUnitNormal (m : ℕ) :
    ContDiffOn ℝ ∞ (surfaceUnitNormal m) (cauchyRegion m) := by
  intro q hq
  have hC := (smooth_jointConormal m).contDiffAt (x := q)
  exact (((hC.norm ℝ hq.2).inv (norm_ne_zero_iff.mpr hq.2)).smul hC).contDiffWithinAt

/-- The parameters together with the surface data of two sphere points, the variables of the
Kerzman–Stein kernel. -/
abbrev KernelData (m : ℕ) := Parameters × (SurfaceData m × SurfaceData m)

/-- The parameters and the surface data of the first point of a kernel datum. -/
def leftData (m : ℕ) (q : KernelData m) : Parameters × SurfaceData m := (q.1, q.2.1)

/-- The parameters and the surface data of the second point of a kernel datum. -/
def rightData (m : ℕ) (q : KernelData m) : Parameters × SurfaceData m := (q.1, q.2.2)

theorem smooth_leftData (m : ℕ) : ContDiff ℝ ∞ (leftData m) :=
  contDiff_fst.prodMk contDiff_snd.fst

theorem smooth_rightData (m : ℕ) : ContDiff ℝ ∞ (rightData m) :=
  contDiff_fst.prodMk contDiff_snd.snd

/-- The open set of kernel data where both points lie in the Cauchy region and their boundary
positions are distinct. -/
def kernelRegion (m : ℕ) : Set (KernelData m) :=
  {q | leftData m q ∈ cauchyRegion m ∧ rightData m q ∈ cauchyRegion m ∧
    surfacePosition m (leftData m q) ≠ surfacePosition m (rightData m q)}

theorem kernelRegion_isOpen (m : ℕ) : IsOpen (kernelRegion m) :=
  ((cauchyRegion_isOpen m).preimage (smooth_leftData m).continuous).inter
    (((cauchyRegion_isOpen m).preimage (smooth_rightData m).continuous).inter
      (isOpen_ne_fun ((smooth_surfacePosition m).comp (smooth_leftData m)).continuous
        ((smooth_surfacePosition m).comp (smooth_rightData m)).continuous))

/-- The transported Clifford-valued kernel in finite-dimensional data. -/
def weightedKSKernel (n : ℕ) (q : KernelData (n + 1)) :
    EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
  ((sqrtJacobian n (leftData (n + 1) q) * sqrtJacobian n (rightData (n + 1) q)) *
    (((sphereMeasure (n + 1)).real univ)⁻¹ *
      ‖surfacePosition (n + 1) (leftData (n + 1) q) -
        surfacePosition (n + 1) (rightData (n + 1) q)‖ ^ (-((n + 1 : ℕ) : ℝ)))) •
    (cliffordMulE2 (n + 1)
      (vectorCoordinates (n + 1) (surfacePosition (n + 1) (leftData (n + 1) q) -
        surfacePosition (n + 1) (rightData (n + 1) q)))
      (vectorCoordinates (n + 1) (surfaceUnitNormal (n + 1) (rightData (n + 1) q))) +
    cliffordMulE2 (n + 1)
      (vectorCoordinates (n + 1) (surfaceUnitNormal (n + 1) (leftData (n + 1) q)))
      (vectorCoordinates (n + 1) (surfacePosition (n + 1) (leftData (n + 1) q) -
        surfacePosition (n + 1) (rightData (n + 1) q))))

theorem smooth_weightedKSKernel (n : ℕ) :
    ContDiffOn ℝ ∞ (weightedKSKernel n) (kernelRegion (n + 1)) := by
  have hL := (smooth_leftData (n + 1)).contDiffOn (s := kernelRegion (n + 1))
  have hR := (smooth_rightData (n + 1)).contDiffOn (s := kernelRegion (n + 1))
  have hNL := (smooth_surfaceUnitNormal (n + 1)).comp hL (fun _ hq => hq.1)
  have hNR := (smooth_surfaceUnitNormal (n + 1)).comp hR (fun _ hq => hq.2.1)
  have hJL := (smooth_sqrtJacobian n).comp hL (fun _ hq => hq.1)
  have hJR := (smooth_sqrtJacobian n).comp hR (fun _ hq => hq.2.1)
  have hD := ((smooth_surfacePosition (n + 1)).comp (smooth_leftData (n + 1))).sub
    ((smooth_surfacePosition (n + 1)).comp (smooth_rightData (n + 1)))
  have hDne : ∀ q ∈ kernelRegion (n + 1),
      surfacePosition (n + 1) (leftData (n + 1) q) -
        surfacePosition (n + 1) (rightData (n + 1) q) ≠ 0 :=
    fun _ hq => sub_ne_zero.mpr hq.2.2
  have hnorm := (hD.contDiffOn.norm ℝ hDne).rpow_const_of_ne
    (p := -((n + 1 : ℕ) : ℝ)) (fun q hq => norm_ne_zero_iff.mpr (hDne q hq))
  have hVC := (vectorCoordinates (n + 1)).contDiff (n := ∞)
  have hDL := hVC.comp_contDiffOn (hD.contDiffOn (s := kernelRegion (n + 1)))
  have hVL := hVC.comp_contDiffOn hNL
  have hVR := hVC.comp_contDiffOn hNR
  have hM := (cliffordMulE2 (n + 1)).contDiff (n := ∞)
  exact ((hJL.mul hJR).mul (contDiffOn_const.mul hnorm)).smul
    (((hM.comp_contDiffOn hDL).clm_apply hVR).add
      ((hM.comp_contDiffOn hVL).clm_apply hDL))

/-- Operator-valued form of the finite-data expression. -/
def weightedKSKernelCLM (n : ℕ) (q : KernelData (n + 1)) :
    EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
  cliffordMulE2 (n + 1) (weightedKSKernel n q)

theorem smooth_weightedKSKernelCLM (n : ℕ) :
    ContDiffOn ℝ ∞ (weightedKSKernelCLM n) (kernelRegion (n + 1)) :=
  (cliffordMulE2 (n + 1)).contDiff.comp_contDiffOn (smooth_weightedKSKernel n)

end CliffordAnalysis.SzegoDiagonals.ExistingKernelSmoothness

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open Metric ExistingRadialFamily ExistingRadialWeight ExistingRadialPairing
open ExistingRadialJacobian ExistingRadialNormal ExistingSmoothSurfaceVariation
open ExistingWeightedL2 ExistingShapeBridge ExistingCauchyColumn
open ExistingKernelSmoothness RadialGramDensity

set_option maxRecDepth 4096

theorem surfacePosition_surfaceData (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (θ : unitSphere m) :
    surfacePosition m (t, surfaceData m hm P θ) = sphereMap m hm P t θ := by
  rw [surfacePosition, ExistingGeneralRadial.jointRadius_surfaceData]
  rfl

theorem surfaceUnitNormal_surfaceData (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (θ : unitSphere m) :
    surfaceUnitNormal m (t, surfaceData m hm P θ) =
      ((P).domain (unitBallDomain m) t).normal (sphereMap m hm P t θ) := by
  have hθ : (θ : Ambient m) ∈ (unitBallDomain m).boundary := by
    simp [SmoothDomain.boundary, unitBallDomain, unitBallDefining]
  rw [surfaceUnitNormal, ExistingGeneralRadial.jointConormal_surfaceData, sphereMap,
    normal_radialDomain _ t ht hθ]

theorem sqrtJacobian_surfaceData (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (θ : unitSphere (n + 1)) :
    sqrtJacobian n (t, surfaceData (n + 1) hm P θ) =
      Real.sqrt (jacobianWeight (n + 1) hm P t θ) := rfl

/-- Distinct sphere points remain off the diagonal under the actual global
diffeomorphism. -/
theorem surfaceData_mem_kernelRegion (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    {θ η : unitSphere m} (hne : θ ≠ η) :
    (t, (surfaceData m hm P θ, surfaceData m hm P η)) ∈ kernelRegion m := by
  refine ⟨surfaceData_mem_cauchyRegion m hm P t ht θ,
    surfaceData_mem_cauchyRegion m hm P t ht η, ?_⟩
  change surfacePosition m (t, surfaceData m hm P θ) ≠
    surfacePosition m (t, surfaceData m hm P η)
  rw [surfacePosition_surfaceData, surfacePosition_surfaceData]
  intro he
  apply hne
  have hi := congrArg (sphereInverse m hm P t ht) he
  simpa only [sphereInverse_sphereMap] using hi

/-- The finite-data expression is exactly the actual radial kernel, with
the two square-root Jacobian factors required by isometric transport. -/
theorem weightedKSKernel_eq (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (θ η : unitSphere (n + 1)) :
    weightedKSKernel n (t, (surfaceData (n + 1) hm P θ, surfaceData (n + 1) hm P η)) =
      (Real.sqrt (jacobianWeight (n + 1) hm P t θ) *
        Real.sqrt (jacobianWeight (n + 1) hm P t η)) • cliffordEuclideanCoord (n + 1)
          (kerzmanSteinKernel ((P).domain (unitBallDomain (n + 1)) t)
            (sphereMap (n + 1) hm P t θ) (sphereMap (n + 1) hm P t η)) := by
  simp only [weightedKSKernel, leftData, rightData, sqrtJacobian_surfaceData,
    surfacePosition_surfaceData, surfaceUnitNormal_surfaceData n.succ hm P t ht,
    vectorCoordinates_apply, cliffordMulE2_apply]
  rw [kerzmanSteinKernel_eq, map_smul, map_add, smul_smul]
  rfl

/-- The actual surface kernel pulled back to the sphere, with the density
factors from the fixed Hilbert-space isometry. -/
def radialKSKernel (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (t : Parameters)
    (θ η : unitSphere (n + 1)) :
    EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
  (Real.sqrt (jacobianWeight (n + 1) hm P t θ) *
    Real.sqrt (jacobianWeight (n + 1) hm P t η)) •
      kerzmanSteinKernelCLM ((P).domain (unitBallDomain (n + 1)) t)
        (sphereMap (n + 1) hm P t θ) (sphereMap (n + 1) hm P t η)

theorem weightedKSKernelCLM_eq (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (θ η : unitSphere (n + 1)) :
    weightedKSKernelCLM n
      (t, (surfaceData (n + 1) hm P θ, surfaceData (n + 1) hm P η)) =
      radialKSKernel n hm P t θ η := by
  rw [weightedKSKernelCLM, weightedKSKernel_eq n hm P t ht, map_smul,
    radialKSKernel, kerzmanSteinKernelCLM,
    indicator_of_mem (mk_mem_prod (sphereMap_mem_boundary (n + 1) hm P t ht θ)
      (sphereMap_mem_boundary (n + 1) hm P t ht η))]

/-- Actual parameter smoothness off the diagonal; this does not assume
operator-norm smoothness of the associated singular integral. -/
theorem smoothOn_radialKSKernel (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    {θ η : unitSphere (n + 1)} (hne : θ ≠ η) :
    ContDiffOn ℝ ∞ (fun t => radialKSKernel n hm P t θ η)
      {t | ((P).lipSum t : ℝ) < 1} := by
  have hc : ContDiff ℝ ∞ (fun t : Parameters =>
      (t, (surfaceData (n + 1) hm P θ, surfaceData (n + 1) hm P η))) :=
    contDiff_id.prodMk contDiff_const
  have h := (smooth_weightedKSKernelCLM n).comp
    (hc.contDiffOn (s := {t | ((P).lipSum t : ℝ) < 1}))
    (fun t ht => surfaceData_mem_kernelRegion (n + 1) hm P t ht hne)
  apply h.congr
  intro t ht
  exact (weightedKSKernelCLM_eq n hm P t ht θ η).symm

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

set_option maxRecDepth 2000

namespace CliffordAnalysis.SzegoDiagonals.ExistingKernelSmoothness

open ClassicalAnalysis.SzegoDiagonals.ExistingKernelSmoothness

open ExistingRadialFamily ExistingLocalizedFamilies ExistingShapeBridge
open ExistingRadialJacobian ExistingRadialNormal ExistingRadialWeight
open ExistingRadialPairing ExistingSmoothSurfaceVariation
open ExistingRadialSurfaceMeasure ExistingCauchyColumn RadialGramDensity

theorem surfacePosition_surfaceData (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (θ : unitSphere m) :
    surfacePosition m (t, surfaceData m hm k θ) = sphereMap m hm k t θ :=
  ExistingGeneralRadial.surfacePosition_surfaceData m hm (profiles m hm k) t θ

theorem surfaceUnitNormal_surfaceData (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (ht : ((profiles m hm k).lipSum t : ℝ) < 1)
    (θ : unitSphere m) :
    surfaceUnitNormal m (t, surfaceData m hm k θ) =
      ((profiles m hm k).domain (unitBallDomain m) t).normal (sphereMap m hm k t θ) :=
  ExistingGeneralRadial.surfaceUnitNormal_surfaceData m hm (profiles m hm k) t ht θ

theorem sqrtJacobian_surfaceData (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) (θ : unitSphere (n + 1)) :
    sqrtJacobian n (t, surfaceData (n + 1) hm k θ) =
      Real.sqrt (jacobianWeight (n + 1) hm k t θ) :=
  ExistingGeneralRadial.sqrtJacobian_surfaceData n hm (profiles (n+1) hm k) t θ

/-- Distinct sphere points remain off the diagonal under the actual global
diffeomorphism. -/
theorem surfaceData_mem_kernelRegion (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (ht : ((profiles m hm k).lipSum t : ℝ) < 1)
    {θ η : unitSphere m} (hne : θ ≠ η) :
    (t, (surfaceData m hm k θ, surfaceData m hm k η)) ∈ kernelRegion m :=
  ExistingGeneralRadial.surfaceData_mem_kernelRegion m hm (profiles m hm k) t ht hne

/-- The finite-data expression is exactly the actual radial kernel, with
the two square-root Jacobian factors required by isometric transport. -/
theorem weightedKSKernel_eq (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) (ht : ((profiles (n + 1) hm k).lipSum t : ℝ) < 1)
    (θ η : unitSphere (n + 1)) :
    weightedKSKernel n (t, (surfaceData (n + 1) hm k θ, surfaceData (n + 1) hm k η)) =
      (Real.sqrt (jacobianWeight (n + 1) hm k t θ) *
        Real.sqrt (jacobianWeight (n + 1) hm k t η)) • cliffordEuclideanCoord (n + 1)
          (kerzmanSteinKernel ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t)
            (sphereMap (n + 1) hm k t θ) (sphereMap (n + 1) hm k t η)) :=
  ExistingGeneralRadial.weightedKSKernel_eq n hm (profiles (n+1) hm k) t ht θ η

/-- The actual surface kernel pulled back to the sphere, with the density
factors from the fixed Hilbert-space isometry. -/
def radialKSKernel (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (t : Parameters)
    (θ η : unitSphere (n + 1)) :
    EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
  (Real.sqrt (jacobianWeight (n + 1) hm k t θ) *
    Real.sqrt (jacobianWeight (n + 1) hm k t η)) •
      kerzmanSteinKernelCLM ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t)
        (sphereMap (n + 1) hm k t θ) (sphereMap (n + 1) hm k t η)

theorem weightedKSKernelCLM_eq (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) (ht : ((profiles (n + 1) hm k).lipSum t : ℝ) < 1)
    (θ η : unitSphere (n + 1)) :
    weightedKSKernelCLM n
      (t, (surfaceData (n + 1) hm k θ, surfaceData (n + 1) hm k η)) =
      radialKSKernel n hm k t θ η :=
  ExistingGeneralRadial.weightedKSKernelCLM_eq n hm (profiles (n+1) hm k) t ht θ η

/-- Actual parameter smoothness off the diagonal; this does not assume
operator-norm smoothness of the associated singular integral. -/
theorem smoothOn_radialKSKernel (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    {θ η : unitSphere (n + 1)} (hne : θ ≠ η) :
    ContDiffOn ℝ ∞ (fun t => radialKSKernel n hm k t θ η)
      {t | ((profiles (n + 1) hm k).lipSum t : ℝ) < 1} :=
  ExistingGeneralRadial.smoothOn_radialKSKernel n hm (profiles (n+1) hm k) hne

end CliffordAnalysis.SzegoDiagonals.ExistingKernelSmoothness
