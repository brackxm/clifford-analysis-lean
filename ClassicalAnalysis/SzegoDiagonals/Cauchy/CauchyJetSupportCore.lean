/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.KerzmanStein.KernelSmoothness
public import ClassicalAnalysis.SzegoDiagonals.Analysis.ParametricL2

@[expose] public section

/-!
# The sampled radius slope

The radius and slope of the radial family sampled at a sphere point, and its dependence on a
single amplitude when the other bumps vanish there.  The Clifford jet support of the Cauchy
column built on it is `CliffordAnalysis/Hardy/SzegoDiagonals/Cauchy/CauchyJetSupportCore.lean`.
-/

noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff

set_option maxRecDepth 4096

namespace ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open Metric ExistingRadialFamily ExistingCauchyColumn ExistingKernelSmoothness
open ExistingParametricL2
open ExistingSmoothSurfaceVariation ExistingRadialWeight ExistingRadialPairing
open RadialGramDensity ReproducingDifferentiation

/-- The radius `1 + ∑ᵢ tᵢ φᵢ(θ)` and the tangential slope `∑ᵢ tᵢ ∇_T φᵢ(θ)` of the perturbed
boundary at the sphere point `θ`. -/
def sampledRadiusSlope
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (θ : unitSphere (n + 1)) (t : Parameters) :
    ℝ × Ambient (n + 1) :=
  (jointRadius (n + 1) (t, surfaceData (n + 1) hm Pprof θ),
   jointSlope (n + 1) (t, surfaceData (n + 1) hm Pprof θ))

theorem sampledRadiusSlope_depends_on_of_other_bumps_zero
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (θ : unitSphere (n + 1)) (i : Fin 4)
    (hzero : ∀ a : Fin 4, a ≠ i →
      (Pprof).bump a θ = 0) :
    ∀ t s : Parameters, t i = s i →
      sampledRadiusSlope n hm Pprof θ t =
        sampledRadiusSlope n hm Pprof θ s := by
  let h : Fin 4 → ℝ :=
    fun a => (Pprof).bump a θ
  let G : Fin 4 → Ambient (n + 1) :=
    fun a => tangentialGradient ((Pprof).bump a) θ
  have hh : ∀ a, a ≠ i → h a = 0 := hzero
  have hG : ∀ a, a ≠ i → G a = 0 := by
    intro a ha
    exact tangentialGradient_eq_zero_of_fderiv_eq_zero θ
      (fderiv_eq_zero_of_nonneg
        (SeparatedProfileAssumptions.nonneg (P := Pprof) a) (hzero a ha))
  intro t s hts
  unfold sampledRadiusSlope
  apply Prod.ext
  · change radius h t = radius h s
    simp only [radius, radiusLinear_eq_of_single h i hh, hts]
  · change slopeLinear G t = slopeLinear G s
    simp only [slopeLinear_eq_of_single G i hG, hts]

/-- The complete sampled radius/slope data have a common active
coordinate at each site of any separated nonnegative radial family. -/
theorem sampledRadiusSlope_single_coordinate
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (θ : unitSphere (n + 1)) :
    ∃ i : Fin 4, ∀ t s : Parameters, t i = s i →
      sampledRadiusSlope n hm Pprof θ t = sampledRadiusSlope n hm Pprof θ s := by
  obtain ⟨i, hi⟩ := exists_single_active_profile
    (Pprof).bump (SeparatedProfileAssumptions.nonneg (P := Pprof))
    (SeparatedProfileAssumptions.disjoint (P := Pprof)) θ.1
  exact ⟨i, sampledRadiusSlope_depends_on_of_other_bumps_zero n hm Pprof θ i
    (fun j hj => (hi j hj).1)⟩

end ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial
