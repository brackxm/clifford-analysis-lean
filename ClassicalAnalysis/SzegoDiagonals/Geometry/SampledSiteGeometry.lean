/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Cauchy.CauchyJetSupportCore

@[expose] public section

/-!
# Sampled one-site geometry

The radius and slope determine all normal, position and density data.
These statements need no two-site KS kernel jets.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingTwoSiteKernelSupport

open ExistingRadialFamily ExistingCauchyColumn ExistingKernelSmoothness
open ExistingRadialPairing ExistingRadialSurfaceMeasure ExistingRadialWeight
open ExistingSmoothSurfaceVariation RadialGramDensity ReproducingDifferentiation

/-- Equality of the local radius and slope entails equality of all
three geometric quantities seen by the weighted kernel at that site:
the square-root Jacobian, surface position and unit normal. -/
theorem siteGeometry_eq_of_radiusSlope_eq
    (n : ℕ) (q : SurfaceData (n + 1))
    (t s : Parameters)
    (hr : jointRadius (n + 1) (t, q) =
      jointRadius (n + 1) (s, q))
    (hs : jointSlope (n + 1) (t, q) =
      jointSlope (n + 1) (s, q)) :
    sqrtJacobian n (t, q) = sqrtJacobian n (s, q) ∧
      surfacePosition (n + 1) (t, q) =
        surfacePosition (n + 1) (s, q) ∧
      surfaceUnitNormal (n + 1) (t, q) =
        surfaceUnitNormal (n + 1) (s, q) := by
  have hr' : radius q.1.1 t = radius q.1.1 s := hr
  have hs' : slopeLinear q.1.2 t = slopeLinear q.1.2 s := hs
  constructor
  · simp only [sqrtJacobian, density, hr', hs']
  constructor
  · simp only [surfacePosition, jointRadius, hr']
  · simp only [surfaceUnitNormal, jointConormal,
      jointRadius, jointSlope, hr', hs']

end ClassicalAnalysis.SzegoDiagonals.ExistingTwoSiteKernelSupport

namespace ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingCauchyColumn ExistingKernelSmoothness
open ExistingTwoSiteKernelSupport ExistingSmoothSurfaceVariation
open ExistingRadialWeight ExistingRadialPairing RadialGramDensity ReproducingDifferentiation

theorem siteRadiusSlope_single_coordinate
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (θ : unitSphere (n + 1)) :
    ∃ i : Fin 4, ∀ t s : Parameters, t i = s i →
      jointRadius (n + 1) (t, surfaceData (n + 1) hm Pprof θ) =
        jointRadius (n + 1) (s, surfaceData (n + 1) hm Pprof θ) ∧
      jointSlope (n + 1) (t, surfaceData (n + 1) hm Pprof θ) =
        jointSlope (n + 1) (s, surfaceData (n + 1) hm Pprof θ) := by
  obtain ⟨i, hi⟩ := sampledRadiusSlope_single_coordinate n hm Pprof θ
  exact ⟨i, fun t s hts => ⟨congrArg Prod.fst (hi t s hts),
    congrArg Prod.snd (hi t s hts)⟩⟩

theorem siteGeometry_single_coordinate
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (θ : unitSphere (n + 1)) :
    ∃ i : Fin 4, ∀ t s : Parameters, t i = s i →
      sqrtJacobian n (t, surfaceData (n + 1) hm Pprof θ) =
        sqrtJacobian n (s, surfaceData (n + 1) hm Pprof θ) ∧
      surfacePosition (n + 1) (t, surfaceData (n + 1) hm Pprof θ) =
        surfacePosition (n + 1) (s, surfaceData (n + 1) hm Pprof θ) ∧
      surfaceUnitNormal (n + 1) (t, surfaceData (n + 1) hm Pprof θ) =
        surfaceUnitNormal (n + 1) (s, surfaceData (n + 1) hm Pprof θ) := by
  obtain ⟨i, hi⟩ := siteRadiusSlope_single_coordinate n hm Pprof θ
  refine ⟨i, ?_⟩
  intro t s hts
  exact siteGeometry_eq_of_radiusSlope_eq n
    (surfaceData (n + 1) hm Pprof θ) t s
    (hi t s hts).1 (hi t s hts).2

end ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial
