/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Cauchy.CauchyColumn
public import CliffordAnalysis.Hardy.SzegoDiagonals.KerzmanStein.TransportedKernel
public import ClassicalAnalysis.SzegoDiagonals.Cauchy.CauchyRegularity

@[expose] public section

/-!
# Actual norm regularity of the moving Cauchy evaluation columns

The compact smooth-kernel theorem is applied to the explicit radial
Cauchy column.  Hence its smooth dependence holds in the actual fixed L²
norm.  The remaining regularity premise for the actual Szegő column is the
operator-norm regularity of the transported Kerzman--Stein family.

Clifford-free, the admissible amplitudes:
`ClassicalAnalysis/SzegoDiagonals/Cauchy/CauchyRegularity.lean`.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open Metric ExistingRadialFamily ExistingRadialWeight ExistingRadialPairing
open ExistingRadialJacobian ExistingRadialNormal ExistingSmoothSurfaceVariation
open ExistingWeightedL2 ExistingShapeBridge ExistingCauchyColumn
open ExistingParametricL2 ExistingMovingKernel
open RadialGramDensity

set_option maxRecDepth 4096

theorem zero_mem_admissibleParameters (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) :
    (0 : Parameters) ∈ admissibleParameters m hm P := by
  simp [admissibleParameters, RadialProfiles.lipSum]

theorem radialCauchyColumn_eq_kernelL2 (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm P) :
    radialCauchyColumn n hm P t = kernelL2 (sphereMeasure (n + 1))
      (cauchyColumnKernel n) (surfaceData (n + 1) hm P) t := by
  apply Lp.ext
  exact (radialCauchyColumn_ae_eq n hm P t ht).trans
    (kernelL2_ae_eq (sphereMeasure (n + 1)) (smooth_cauchyColumnKernel n).continuousOn
      (continuous_surfaceData (n + 1) hm P) (surfaceData_mem_cauchyRegion (n + 1) hm P t ht)).symm

/-- The actual transported Cauchy column is C∞ in the Hilbert-space norm. -/
theorem smooth_radialCauchyColumn (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) :
    ContDiffOn ℝ ∞ (radialCauchyColumn n hm P) (admissibleParameters (n + 1) hm P) := by
  have h := smoothOn_kernelL2 (sphereMeasure (n + 1)) (cauchyRegion_isOpen (n + 1))
    (smooth_cauchyColumnKernel n) (continuous_surfaceData (n + 1) hm P)
    (admissibleParameters_isOpen (n + 1) hm P)
    (fun t ht θ => surfaceData_mem_cauchyRegion (n + 1) hm P t ht θ)
  exact h.congr fun t ht => radialCauchyColumn_eq_kernelL2 n hm P t ht

/-- The genuine Hilbert-space derivative is represented by differentiating
the explicit finite-dimensional kernel in its parameter variables. -/
theorem fderiv_radialCauchyColumn_ae_eq (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm P) (v : Parameters) :
    fderiv ℝ (radialCauchyColumn n hm P) t v =ᵐ[sphereMeasure (n + 1)]
      fun θ => fderiv ℝ (cauchyColumnKernel n) (t, surfaceData (n + 1) hm P θ) (v, 0) := by
  have hmem : ∀ᶠ s in 𝓝 t, s ∈ admissibleParameters (n + 1) hm P :=
    (admissibleParameters_isOpen (n + 1) hm P).mem_nhds ht
  have heq : radialCauchyColumn n hm P =ᶠ[𝓝 t]
      kernelL2 (sphereMeasure (n + 1)) (cauchyColumnKernel n) (surfaceData (n + 1) hm P) :=
    hmem.mono fun s hs => radialCauchyColumn_eq_kernelL2 n hm P s hs
  rw [heq.fderiv_eq]
  exact fderiv_kernelL2_ae_eq (sphereMeasure (n + 1)) (cauchyRegion_isOpen (n + 1))
    ((smooth_cauchyColumnKernel n).of_le (by simp)) (continuous_surfaceData (n + 1) hm P)
    (admissibleParameters_isOpen (n + 1) hm P)
    (fun s hs θ => surfaceData_mem_cauchyRegion (n + 1) hm P s hs θ) ht v

/-- Geometric transport commutes with right multiplication by a fixed
Clifford number, including arbitrary L² inputs. -/
theorem radialBoundaryTransport_mulRightL2 (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (ht : t ∈ admissibleParameters m hm P)
    (a : EuclideanCliffordAlgebra m)
    (f : HypersurfaceL2 ((P).domain (unitBallDomain m) t)) :
    radialBoundaryTransport m hm P t
      (mulRightL2 ((P).domain (unitBallDomain m) t) a f) =
      (mulRightE2 a).compLpL 2 (sphereMeasure m) (radialBoundaryTransport m hm P t f) := by
  rw [radialBoundaryTransport_eq m hm P t ht]
  have hpull := (absolutelyContinuous_weighted
    (continuous_jacobianWeight m hm P t ht).measurable
    (jacobianWeight_pos m hm P t ht)).ae_eq
      ((sphereMap_measurePreserving m hm P t ht).quasiMeasurePreserving.ae_eq_comp
        (mulRightL2_ae_eq ((P).domain (unitBallDomain m) t) a f))
  apply Lp.ext
  filter_upwards [radialBoundarySphereL2Equiv_ae m hm P t ht
      (mulRightL2 ((P).domain (unitBallDomain m) t) a f),
    radialBoundarySphereL2Equiv_ae m hm P t ht f,
    (mulRightE2 a).coeFn_compLpL (radialBoundarySphereL2Equiv m hm P t ht f), hpull]
    with θ h1 h2 h3 h4
  rw [h1, h3, h2, map_smul]
  exact congrArg (fun v => Real.sqrt (jacobianWeight m hm P t θ) • v) h4

/-- The additional columns used to recover all Clifford coordinates of
the Szegő diagonal satisfy the same actual norm regularity. -/
theorem smooth_radialCauchyColumn_right (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (a : EuclideanCliffordAlgebra (n + 1)) :
    ContDiffOn ℝ ∞ (fun t => radialBoundaryTransport (n + 1) hm P t
      (mulRightL2 ((P).domain (unitBallDomain (n + 1)) t) a
        (cauchyKernelL2 ((P).domain (unitBallDomain (n + 1)) t) 0)))
      (admissibleParameters (n + 1) hm P) := by
  have h := ((mulRightE2 a).compLpL 2 (sphereMeasure (n + 1))).contDiff.comp_contDiffOn
    (smooth_radialCauchyColumn n hm P)
  exact h.congr fun t ht => radialBoundaryTransport_mulRightL2 (n + 1) hm P t ht a _

/-- The actual operator family, defined using the actual boundary
isometry at every parameter. -/
def radialKerzmanSteinFamily (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (t : Parameters) :
    CliffordSphereL2 (n + 1) →L[ℝ] CliffordSphereL2 (n + 1) :=
  transportedKerzmanSteinOp (by omega) (radialBoundaryTransport (n + 1) hm P t)

theorem radialKerzmanSteinFamily_eq (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm P) :
    radialKerzmanSteinFamily n hm P t = radialKerzmanSteinOp n hm P t ht := by
  simp only [radialKerzmanSteinFamily, radialKerzmanSteinOp,
    radialBoundaryTransport_eq _ _ _ _ ht]

theorem radialKerzmanSteinFamily_zero (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) :
    radialKerzmanSteinFamily n hm P 0 = 0 := by
  have hA : kerzmanSteinOp
      ((P).domain (unitBallDomain (n + 1)) 0) (by omega) = 0 := by
    rw [RadialProfiles.domain_zero]
    exact kerzmanSteinOp_unitBall_eq_zero n (by omega)
  simp only [radialKerzmanSteinFamily, transportedKerzmanSteinOp, hA,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

/-- All column-regularity premises in the general resolvent argument are
now discharged for the actual radial family.  The sole remaining premise
here is operator-norm regularity of its singular integral operator. -/
theorem contDiffOn_radialSzegoColumn_of_operator (n : ℕ) (hm : 4 ≤ n + 1)
    (P : RadialProfiles (n + 1)) (q : ℕ)
    (hA : ContDiffOn ℝ q (radialKerzmanSteinFamily n hm P)
      (admissibleParameters (n + 1) hm P)) :
    ContDiffOn ℝ q (fun t => radialBoundaryTransport (n + 1) hm P t
      (szegoKernelL2 ((P).domain (unitBallDomain (n + 1)) t)
        (by omega) 0)) (admissibleParameters (n + 1) hm P) := by
  exact contDiffOn_transported_szegoKernelL2 (by omega)
    (fun t => (P).domain (unitBallDomain (n + 1)) t)
    (radialBoundaryTransport (n + 1) hm P) 0
    (fun t _ => zero_mem_radial_domainInner (n + 1) hm P t) hA
    ((smooth_radialCauchyColumn n hm P).of_le (by simp))

/-- In particular the actual diagonal has C⁴ coordinates as soon as the
explicit transported Kerzman--Stein family has operator-norm C⁴ regularity. -/
theorem contDiffOn_radialDiagonal_of_operator (n : ℕ) (hm : 4 ≤ n + 1)
    (P : RadialProfiles (n + 1)) (q : ℕ) (T : Finset (Fin (n + 1)))
    (hA : ContDiffOn ℝ q (radialKerzmanSteinFamily n hm P)
      (admissibleParameters (n + 1) hm P)) :
    ContDiffOn ℝ q (fun t => euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceSzegoKernel
        ((P).domain (unitBallDomain (n + 1)) t) (by omega) 0 0) T)
      (admissibleParameters (n + 1) hm P) := by
  exact contDiffOn_diagonal_coordinate_of_transported_data (by omega)
    (fun t => (P).domain (unitBallDomain (n + 1)) t)
    (radialBoundaryTransport (n + 1) hm P) 0 T
    (fun t _ => zero_mem_radial_domainInner (n + 1) hm P t) hA
    ((smooth_radialCauchyColumn n hm P).of_le (by simp))
    ((smooth_radialCauchyColumn_right n hm P _).of_le (by simp))

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingCauchyRegularity

open ClassicalAnalysis.SzegoDiagonals.ExistingCauchyRegularity

open ExistingRadialFamily ExistingLocalizedFamilies ExistingRadialSurfaceMeasure
open ExistingWeightedL2 ExistingCauchyColumn ExistingSmoothSurfaceVariation
open ExistingParametricL2 ExistingMovingKernel ExistingTransportedKernel

theorem admissibleParameters_isOpen (m : ℕ) (hm : 4 ≤ m) (k : ℕ) :
    IsOpen (admissibleParameters m hm k) :=
  ExistingGeneralRadial.admissibleParameters_isOpen m hm (profiles m hm k)

theorem zero_mem_admissibleParameters (m : ℕ) (hm : 4 ≤ m) (k : ℕ) :
    (0 : Parameters) ∈ admissibleParameters m hm k :=
  ExistingGeneralRadial.zero_mem_admissibleParameters m hm (profiles m hm k)

theorem radialCauchyColumn_eq_kernelL2 (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm k) :
    radialCauchyColumn n hm k t = kernelL2 (sphereMeasure (n + 1))
      (cauchyColumnKernel n) (surfaceData (n + 1) hm k) t :=
  ExistingGeneralRadial.radialCauchyColumn_eq_kernelL2 n hm (profiles (n+1) hm k) t ht

/-- The actual transported Cauchy column is C∞ in the Hilbert-space norm. -/
theorem smooth_radialCauchyColumn (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) :
    ContDiffOn ℝ ∞ (radialCauchyColumn n hm k) (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.smooth_radialCauchyColumn n hm (profiles (n+1) hm k)

/-- The genuine Hilbert-space derivative is represented by differentiating
the explicit finite-dimensional kernel in its parameter variables. -/
theorem fderiv_radialCauchyColumn_ae_eq (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm k) (v : Parameters) :
    fderiv ℝ (radialCauchyColumn n hm k) t v =ᵐ[sphereMeasure (n + 1)]
      fun θ => fderiv ℝ (cauchyColumnKernel n) (t, surfaceData (n + 1) hm k θ) (v, 0) :=
  ExistingGeneralRadial.fderiv_radialCauchyColumn_ae_eq n hm (profiles (n+1) hm k) t ht v

/-- Geometric transport commutes with right multiplication by a fixed
Clifford number, including arbitrary L² inputs. -/
theorem radialBoundaryTransport_mulRightL2 (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (ht : t ∈ admissibleParameters m hm k)
    (a : EuclideanCliffordAlgebra m)
    (f : HypersurfaceL2 ((profiles m hm k).domain (unitBallDomain m) t)) :
    radialBoundaryTransport m hm k t
      (mulRightL2 ((profiles m hm k).domain (unitBallDomain m) t) a f) =
      (mulRightE2 a).compLpL 2 (sphereMeasure m) (radialBoundaryTransport m hm k t f) :=
  ExistingGeneralRadial.radialBoundaryTransport_mulRightL2 m hm (profiles m hm k) t ht a f

/-- The additional columns used to recover all Clifford coordinates of
the Szegő diagonal satisfy the same actual norm regularity. -/
theorem smooth_radialCauchyColumn_right (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (a : EuclideanCliffordAlgebra (n + 1)) :
    ContDiffOn ℝ ∞ (fun t => radialBoundaryTransport (n + 1) hm k t
      (mulRightL2 ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t) a
        (cauchyKernelL2 ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t) 0)))
      (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.smooth_radialCauchyColumn_right n hm (profiles (n+1) hm k) a

/-- The actual operator family, defined using the actual boundary
isometry at every parameter. -/
def radialKerzmanSteinFamily (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (t : Parameters) :
    CliffordSphereL2 (n + 1) →L[ℝ] CliffordSphereL2 (n + 1) :=
  transportedKerzmanSteinOp (by omega) (radialBoundaryTransport (n + 1) hm k t)

theorem radialKerzmanSteinFamily_eq (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm k) :
    radialKerzmanSteinFamily n hm k t = radialKerzmanSteinOp n hm k t ht :=
  ExistingGeneralRadial.radialKerzmanSteinFamily_eq n hm (profiles (n+1) hm k) t ht

theorem radialKerzmanSteinFamily_zero (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) :
    radialKerzmanSteinFamily n hm k 0 = 0 :=
  ExistingGeneralRadial.radialKerzmanSteinFamily_zero n hm (profiles (n+1) hm k)

/-- All column-regularity premises in the general resolvent argument are
now discharged for the actual radial family.  The sole remaining premise
here is operator-norm regularity of its singular integral operator. -/
theorem contDiffOn_radialSzegoColumn_of_operator (n : ℕ) (hm : 4 ≤ n + 1)
    (k q : ℕ)
    (hA : ContDiffOn ℝ q (radialKerzmanSteinFamily n hm k)
      (admissibleParameters (n + 1) hm k)) :
    ContDiffOn ℝ q (fun t => radialBoundaryTransport (n + 1) hm k t
      (szegoKernelL2 ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t)
        (by omega) 0)) (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.contDiffOn_radialSzegoColumn_of_operator n hm (profiles (n+1) hm k) q hA

/-- In particular the actual diagonal has C⁴ coordinates as soon as the
explicit transported Kerzman--Stein family has operator-norm C⁴ regularity. -/
theorem contDiffOn_radialDiagonal_of_operator (n : ℕ) (hm : 4 ≤ n + 1)
    (k q : ℕ) (T : Finset (Fin (n + 1)))
    (hA : ContDiffOn ℝ q (radialKerzmanSteinFamily n hm k)
      (admissibleParameters (n + 1) hm k)) :
    ContDiffOn ℝ q (fun t => euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceSzegoKernel
        ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t) (by omega) 0 0) T)
      (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.contDiffOn_radialDiagonal_of_operator n hm (profiles (n+1) hm k) q T hA

end CliffordAnalysis.SzegoDiagonals.ExistingCauchyRegularity
