/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.KerzmanStein.ResolventDiagonalPairing

@[expose] public section

/-!
# The actual Cauchy endpoint columns at the round sphere

At zero deformation every radial domain is the unit ball, and its
Cauchy evaluation kernel at the origin is the scalar constant
`(sphere area)⁻¹`. This is an existing proved library fact, not an
asymptotic kernel replacement.

We transport that fact into the *actual* fixed-sphere L² family.
Consequently the undifferentiated Cauchy endpoint columns in all
24 maximal first-order KS chains are independent of cap width.
This isolates the cap-width dependence in the genuine first-order
Kerzman--Stein operator jets.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory
open scoped Topology
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingCauchyColumn ExistingKernelSmoothness
open ExistingSmoothSurfaceVariation

theorem cauchyColumnKernel_zero_constant
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (θ : unitSphere (n + 1)) :
    cauchyColumnKernel n
      (0, surfaceData (n + 1) hm Pprof θ) =
      ((sphereMeasure (n + 1)).real Set.univ)⁻¹ •
        cliffordEuclideanCoord (n + 1) 1 := by
  have ht := zero_mem_admissibleParameters (n + 1) hm Pprof
  have hD :
      (Pprof).domain (unitBallDomain (n + 1)) 0 =
        unitBallDomain (n + 1) :=
    (Pprof).domain_zero (unitBallDomain (n + 1))
  have hmap : sphereMap (n + 1) hm Pprof 0 θ = θ.1 := by
    simp [sphereMap, RadialProfiles.radialIncrement]
  have hweight :
      Real.sqrt (jacobianWeight (n + 1) hm Pprof 0 θ) = 1 := by
    have h := sqrtJacobian_surfaceData n hm Pprof 0 θ
    simpa only [sqrtJacobian, RadialGramDensity.density_zero,
      Real.sqrt_one] using h.symm
  have hθ : (θ : Ambient (n + 1)) ∈
      (unitBallDomain (n + 1)).boundary := by
    simp [SmoothDomain.boundary, unitBallDomain, unitBallDefining]
  rw [cauchyColumnKernel_eq n hm Pprof 0 ht θ,
    hD, hmap, hweight, one_smul,
    ExistingShapeBridge.cauchyKernelFun_unitBall_zero hθ,
    map_smul]

/-- The genuine L² Cauchy evaluation column at the round sphere has
a constant scalar representative. This is stronger than merely
asserting it is independent of the cap width. -/
theorem radialCauchyColumn_zero_ae_eq_constant
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) :
    radialCauchyColumn n hm Pprof 0
      =ᵐ[sphereMeasure (n + 1)] fun _ =>
        ((sphereMeasure (n + 1)).real Set.univ)⁻¹ •
          cliffordEuclideanCoord (n + 1) 1 := by
  filter_upwards [radialCauchyColumn_ae_eq n hm Pprof 0
    (zero_mem_admissibleParameters (n + 1) hm Pprof)]
    with θ hθ
  rw [hθ, cauchyColumnKernel_zero_constant n hm Pprof θ]

theorem radialRightCauchyColumn_zero_eq_fixedOperator
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n + 1))) :
    radialRightCauchyColumn n hm Pprof T 0 =
      (mulRightE2 (euclideanCliffordMonomial (n + 1) T)).compLpL
        2 (sphereMeasure (n + 1))
        (radialCauchyColumn n hm Pprof 0) := by
  unfold radialRightCauchyColumn
  exact radialBoundaryTransport_mulRightL2 (n + 1) hm Pprof 0
    (zero_mem_admissibleParameters (n + 1) hm Pprof)
    (euclideanCliffordMonomial (n + 1) T) _

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingRoundSphereEndpoints

open ExistingLocalizedFamilies ExistingRadialFamily
open ExistingCauchyColumn ExistingCauchyRegularity
open ExistingKernelSmoothness ExistingRadialSurfaceMeasure
open ExistingSmoothSurfaceVariation
open ExistingResolventJets

/-- Exact pointwise Cauchy kernel value at the undeformed sphere,
including the correct reciprocal sphere-area normalization. -/
theorem cauchyColumnKernel_zero_constant
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (θ : unitSphere (n + 1)) :
    cauchyColumnKernel n
      (0, surfaceData (n + 1) hm k θ) =
      ((sphereMeasure (n + 1)).real Set.univ)⁻¹ •
        cliffordEuclideanCoord (n + 1) 1 :=
  ExistingGeneralRadial.cauchyColumnKernel_zero_constant n hm (profiles (n+1) hm k) θ

/-- The genuine L² Cauchy evaluation column at the round sphere has
a constant scalar representative. This is stronger than merely
asserting it is independent of the cap width. -/
theorem radialCauchyColumn_zero_ae_eq_constant
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) :
    radialCauchyColumn n hm k 0
      =ᵐ[sphereMeasure (n + 1)] fun _ =>
        ((sphereMeasure (n + 1)).real Set.univ)⁻¹ •
          cliffordEuclideanCoord (n + 1) 1 :=
  ExistingGeneralRadial.radialCauchyColumn_zero_ae_eq_constant n hm (profiles (n+1) hm k)

/-- At zero deformation the actual transported Cauchy column is
exactly the same L² class for every pair of cap widths. -/
theorem radialCauchyColumn_zero_independent_of_cap
    (n : ℕ) (hm : 4 ≤ n + 1) (k l : ℕ) :
    radialCauchyColumn n hm k 0 =
      radialCauchyColumn n hm l 0 := by
  apply Lp.ext
  filter_upwards [
    radialCauchyColumn_zero_ae_eq_constant n hm k,
    radialCauchyColumn_zero_ae_eq_constant n hm l]
    with θ hk hl
  exact hk.trans hl.symm

/-- The right-Clifford-multiplied Cauchy endpoint at the round sphere
is the image of the ordinary Cauchy endpoint under one fixed bounded
operator, independent of the cap width. -/
theorem radialRightCauchyColumn_zero_eq_fixedOperator
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (T : Finset (Fin (n + 1))) :
    radialRightCauchyColumn n hm k T 0 =
      (mulRightE2 (euclideanCliffordMonomial (n + 1) T)).compLpL
        2 (sphereMeasure (n + 1))
        (radialCauchyColumn n hm k 0) :=
  ExistingGeneralRadial.radialRightCauchyColumn_zero_eq_fixedOperator n hm (profiles (n+1) hm k) T

/-- The second genuine L² endpoint of the maximal KS chains is also
independent of cap width. This requires no pointwise multiplication
of arbitrary L² representatives. -/
theorem radialRightCauchyColumn_zero_independent_of_cap
    (n : ℕ) (hm : 4 ≤ n + 1) (k l : ℕ)
    (T : Finset (Fin (n + 1))) :
    radialRightCauchyColumn n hm k T 0 =
      radialRightCauchyColumn n hm l T 0 := by
  rw [radialRightCauchyColumn_zero_eq_fixedOperator,
    radialRightCauchyColumn_zero_eq_fixedOperator,
    radialCauchyColumn_zero_independent_of_cap n hm k l]

/-- In every one of the 24 actual ordered first-jet Hilbert pairings,
both endpoint L² norms are independent of the chosen cap width. -/
theorem orderedFirstJet_endpointNorms_independent_of_cap
    (n : ℕ) (hm : 4 ≤ n + 1) (k l : ℕ) :
    ‖radialCauchyColumn n hm k 0‖ =
      ‖radialCauchyColumn n hm l 0‖ ∧
    ‖radialRightCauchyColumn n hm k
        (ExistingClifford.firstFourBlade (n + 1) hm) 0‖ =
      ‖radialRightCauchyColumn n hm l
        (ExistingClifford.firstFourBlade (n + 1) hm) 0‖ := by
  constructor
  · exact congrArg norm
      (radialCauchyColumn_zero_independent_of_cap n hm k l)
  · exact congrArg norm
      (radialRightCauchyColumn_zero_independent_of_cap n hm k l
        (ExistingClifford.firstFourBlade (n + 1) hm))

end CliffordAnalysis.SzegoDiagonals.ExistingRoundSphereEndpoints
