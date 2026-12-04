/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Cauchy.RoundSphereEndpointsCore
public import ClassicalAnalysis.SzegoDiagonals.Cauchy.CauchyJetSupportCore

@[expose] public section

/-!
# Distinct mixed Cauchy-column variations vanish for disjoint caps

At each sphere point the actual transported Cauchy evaluation
column depends on a single active radial deformation coordinate.
This follows from the already proved separation and nonnegativity
of the four profile supports, not from a postulated shape identity.

We carry this pointwise statement to the actual L² parameter
derivatives by differentiating the finite-dimensional continuous
kernel family in the continuous-map norm and passing to L².
The right-multiplied Cauchy endpoint inherits the same conclusion
because its multiplier is a fixed bounded operator.

No assertion is made that two-parameter Kerzman–Stein kernel
jets vanish: they can see two distinct active caps at the two
boundary points.

Clifford-free, the sampled radius slope:
`ClassicalAnalysis/SzegoDiagonals/Cauchy/CauchyJetSupportCore.lean`.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingCauchyJetSupport

open ExistingLocalizedFamilies ExistingRadialFamily
open ExistingCauchyColumn ExistingCauchyRegularity
open ExistingParametricL2 ExistingResolventJets
open ExistingRadialPairing ExistingSmoothSurfaceVariation
open ExistingRadialSurfaceMeasure ExistingRadialWeight RadialGramDensity
open ReproducingDifferentiation

end CliffordAnalysis.SzegoDiagonals.ExistingCauchyJetSupport

namespace CliffordAnalysis.SzegoDiagonals.ExistingRightCauchyJetPointwise

/-- The actual fixed bounded right multiplication map on
Clifford coordinates associated with the grade-four test. -/
def rightJetCoordinateMap (n : ℕ)
    (T : Finset (Fin (n + 1))) : (EuclideanSpace ℝ (Finset (Fin (n + 1)))) →L[ℝ] (EuclideanSpace ℝ (Finset (Fin (n + 1)))) :=
  mulRightE2 (euclideanCliffordMonomial (n + 1) T)

end CliffordAnalysis.SzegoDiagonals.ExistingRightCauchyJetPointwise

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRightCauchyJetPointwise
open Metric ExistingRadialFamily ExistingCauchyColumn ExistingKernelSmoothness
open ExistingParametricL2 ExistingWeightedL2
open ExistingSmoothSurfaceVariation ExistingRadialWeight ExistingRadialPairing
open RadialGramDensity ReproducingDifferentiation

theorem cauchyColumnKernel_eq_of_sampledRadiusSlope_eq
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (θ : unitSphere (n + 1)) (t s : Parameters)
    (h : sampledRadiusSlope n hm Pprof θ t =
      sampledRadiusSlope n hm Pprof θ s) :
    cauchyColumnKernel n (t, surfaceData (n + 1) hm Pprof θ) =
      cauchyColumnKernel n (s, surfaceData (n + 1) hm Pprof θ) := by
  have hr : jointRadius (n + 1)
      (t, surfaceData (n + 1) hm Pprof θ) =
      jointRadius (n + 1)
        (s, surfaceData (n + 1) hm Pprof θ) :=
    congrArg Prod.fst h
  have hs : jointSlope (n + 1)
      (t, surfaceData (n + 1) hm Pprof θ) =
      jointSlope (n + 1)
        (s, surfaceData (n + 1) hm Pprof θ) :=
    congrArg Prod.snd h
  have hr' : radius (surfaceData (n + 1) hm Pprof θ).1.1 t =
      radius (surfaceData (n + 1) hm Pprof θ).1.1 s := hr
  have hs' : slopeLinear (surfaceData (n + 1) hm Pprof θ).1.2 t =
      slopeLinear (surfaceData (n + 1) hm Pprof θ).1.2 s := hs
  simp only [cauchyColumnKernel, density, jointConormal,
    jointRadius, jointSlope, hr', hs']

theorem cauchyColumnJet_zero_of_inactive_site_label
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (θ : unitSphere (n + 1)) (i : Fin 4)
    (hi : ∀ t s : Parameters, t i = s i →
      sampledRadiusSlope n hm Pprof θ t =
        sampledRadiusSlope n hm Pprof θ s)
    (w : List (Fin 4))
    (hinactive : ∃ a ∈ w, a ≠ i) :
    iterDirection coordinateDirection w
      (fun t => cauchyColumnKernel n
        (t, surfaceData (n + 1) hm Pprof θ)) 0 = 0 := by
  have hdep : DependsOnCoordinates {i}
      (fun t => cauchyColumnKernel n (t, surfaceData (n + 1) hm Pprof θ)) := by
    intro t s hts
    exact cauchyColumnKernel_eq_of_sampledRadiusSlope_eq
      n hm Pprof θ t s (hi t s (hts i (by simp)))
  exact congrFun (hdep.iterDirection_eq_zero w (by simpa using hinactive)) 0

theorem cauchyColumnKernel_single_coordinate
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (θ : unitSphere (n + 1)) :
    ∃ i : Fin 4, ∀ t s : Parameters, t i = s i →
      cauchyColumnKernel n (t, surfaceData (n + 1) hm Pprof θ) =
        cauchyColumnKernel n (s, surfaceData (n + 1) hm Pprof θ) := by
  obtain ⟨i, hi⟩ := sampledRadiusSlope_single_coordinate n hm Pprof θ
  exact ⟨i, fun t s hts => cauchyColumnKernel_eq_of_sampledRadiusSlope_eq
    n hm Pprof θ t s (hi t s hts)⟩

/-- With two or more distinct cap labels, the pointwise actual
weighted Cauchy evaluation kernel has zero mixed Fréchet jet. -/
theorem cauchyColumnKernel_distinct_mixed_zero
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (θ : unitSphere (n + 1))
    (w : List (Fin 4)) (hnd : w.Nodup) (hlen : 2 ≤ w.length) :
    iterDirection coordinateDirection w
      (fun t => cauchyColumnKernel n
        (t, surfaceData (n + 1) hm Pprof θ)) 0 = 0 := by
  obtain ⟨i, hi⟩ := sampledRadiusSlope_single_coordinate n hm Pprof θ
  apply cauchyColumnJet_zero_of_inactive_site_label n hm Pprof θ i hi w
  have hinactive := exists_inactive_of_card_lt_length {i} w hnd
    (by simpa only [Finset.card_singleton] using (Nat.lt_of_succ_le hlen))
  simpa using hinactive

/-- Actual all-order L² Cauchy jets agree almost everywhere with
finite-dimensional parameter jets of the genuine Cauchy kernel.
The differentiation is performed first in the continuous-map norm,
not directly on arbitrary pointwise representatives of L² classes. -/
theorem iterDirection_radialCauchyColumn_ae_eq
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (w : List (Fin 4))
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm Pprof) :
    iterDirection coordinateDirection w (radialCauchyColumn n hm Pprof) t
      =ᵐ[sphereMeasure (n + 1)] fun θ =>
        iterDirection coordinateDirection w
          (fun s => cauchyColumnKernel n
            (s, surfaceData (n + 1) hm Pprof θ)) t := by
  exact iterDirection_kernelL2_ae_eq (sphereMeasure (n + 1))
    (cauchyRegion_isOpen (n + 1)) (continuous_surfaceData (n + 1) hm Pprof)
    (admissibleParameters_isOpen (n + 1) hm Pprof)
    (fun s hs θ => surfaceData_mem_cauchyRegion (n + 1) hm Pprof s hs θ)
    (fun s hs => radialCauchyColumn_eq_kernelL2 n hm Pprof s hs)
    coordinateDirection w ((smooth_cauchyColumnKernel n).of_le (by simp)) ht

/-- The actual transported L² Cauchy-column jet vanishes for every
mixed word containing at least two different cap labels (and no
repeated labels). -/
theorem cauchyJet_distinct_mixed_zero
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (w : List (Fin 4)) (hnd : w.Nodup) (hlen : 2 ≤ w.length) :
    cauchyJet n hm Pprof w 0 = 0 := by
  unfold cauchyJet
  apply Lp.ext
  have hrep := iterDirection_radialCauchyColumn_ae_eq
    n hm Pprof w 0 (zero_mem_admissibleParameters (n + 1) hm Pprof)
  filter_upwards [hrep,
    (Lp.coeFn_zero (E := EuclideanSpace ℝ (Finset (Fin (n + 1))))
      (p := 2) (μ := sphereMeasure (n + 1)))]
    with θ hθ hz
  rw [cauchyColumnKernel_distinct_mixed_zero n hm Pprof θ w hnd hlen] at hθ
  exact hθ.trans hz.symm

/-- Right multiplication by a fixed Clifford monomial is a bounded,
parameter-independent operator on the transported sphere L² space.
It therefore preserves all the distinct-mixed Cauchy jet vanishings. -/
theorem rightCauchyJet_eq_compLpL_cauchyJet
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n + 1))) (w : List (Fin 4)) :
    rightCauchyJet n hm Pprof T w 0 =
      (rightJetCoordinateMap n T).compLpL
        2 (sphereMeasure (n + 1)) (cauchyJet n hm Pprof w 0) := by
  let U := admissibleParameters (n + 1) hm Pprof
  let L := (rightJetCoordinateMap n T).compLpL
    2 (sphereMeasure (n + 1))
  have hU := admissibleParameters_isOpen (n + 1) hm Pprof
  have hbase : EqOn (radialRightCauchyColumn n hm Pprof T)
      (fun t => L (radialCauchyColumn n hm Pprof t)) U := by
    intro t ht
    unfold radialRightCauchyColumn
    exact radialBoundaryTransport_mulRightL2 (n + 1) hm Pprof t ht
      (euclideanCliffordMonomial (n + 1) T) _
  have hcongr := iterDirection_congr_on hU hbase
    coordinateDirection w
    (zero_mem_admissibleParameters (n + 1) hm Pprof)
  have hcomm := iterDirection_comp_clm hU
    (smooth_radialCauchyColumn n hm Pprof)
    coordinateDirection w L
    (zero_mem_admissibleParameters (n + 1) hm Pprof)
  change iterDirection coordinateDirection w
    (radialRightCauchyColumn n hm Pprof T) 0 =
      L (iterDirection coordinateDirection w
        (radialCauchyColumn n hm Pprof) 0)
  rw [hcongr, hcomm]

theorem rightCauchyJet_distinct_mixed_zero
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (T : Finset (Fin (n + 1)))
    (w : List (Fin 4)) (hnd : w.Nodup) (hlen : 2 ≤ w.length) :
    rightCauchyJet n hm Pprof T w 0 = 0 := by
  rw [rightCauchyJet_eq_compLpL_cauchyJet,
    cauchyJet_distinct_mixed_zero n hm Pprof w hnd hlen, map_zero]

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingCauchyJetSupport

open ExistingLocalizedFamilies ExistingRadialFamily
open ExistingCauchyColumn ExistingCauchyRegularity
open ExistingParametricL2 ExistingResolventJets
open ExistingRadialPairing ExistingSmoothSurfaceVariation
open ExistingRadialSurfaceMeasure ExistingRadialWeight RadialGramDensity
open ReproducingDifferentiation

/-- At each fixed boundary point the genuine weighted Cauchy kernel
depends on at most one of the four deformation parameters, globally
in the amplitude parameter. -/
theorem cauchyColumnKernel_single_coordinate
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (θ : unitSphere (n + 1)) :
    ∃ i : Fin 4, ∀ t s : Parameters, t i = s i →
      cauchyColumnKernel n (t, surfaceData (n + 1) hm k θ) =
        cauchyColumnKernel n (s, surfaceData (n + 1) hm k θ) := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.cauchyColumnKernel_single_coordinate n hm (profiles (n+1) hm k) θ

/-- With two or more distinct cap labels, the pointwise actual
weighted Cauchy evaluation kernel has zero mixed Fréchet jet. -/
theorem cauchyColumnKernel_distinct_mixed_zero
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (θ : unitSphere (n + 1))
    (w : List (Fin 4)) (hnd : w.Nodup) (hlen : 2 ≤ w.length) :
    iterDirection coordinateDirection w
      (fun t => cauchyColumnKernel n
        (t, surfaceData (n + 1) hm k θ)) 0 = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.cauchyColumnKernel_distinct_mixed_zero n hm (profiles (n+1) hm k) θ w hnd hlen

/-- Actual all-order L² Cauchy jets agree almost everywhere with
finite-dimensional parameter jets of the genuine Cauchy kernel.
The differentiation is performed first in the continuous-map norm,
not directly on arbitrary pointwise representatives of L² classes. -/
theorem iterDirection_radialCauchyColumn_ae_eq
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4))
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm k) :
    iterDirection coordinateDirection w (radialCauchyColumn n hm k) t
      =ᵐ[sphereMeasure (n + 1)] fun θ =>
        iterDirection coordinateDirection w
          (fun s => cauchyColumnKernel n
            (s, surfaceData (n + 1) hm k θ)) t :=
  ExistingGeneralRadial.iterDirection_radialCauchyColumn_ae_eq n hm (profiles (n+1) hm k) w t ht

/-- The actual transported L² Cauchy-column jet vanishes for every
mixed word containing at least two different cap labels (and no
repeated labels). -/
theorem cauchyJet_distinct_mixed_zero
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (hnd : w.Nodup) (hlen : 2 ≤ w.length) :
    cauchyJet n hm k w 0 = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.cauchyJet_distinct_mixed_zero n hm (profiles (n+1) hm k) w hnd hlen

/-- Right multiplication by a fixed Clifford monomial is a bounded,
parameter-independent operator on the transported sphere L² space.
It therefore preserves all the distinct-mixed Cauchy jet vanishings. -/
theorem rightCauchyJet_distinct_mixed_zero
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (T : Finset (Fin (n + 1)))
    (w : List (Fin 4)) (hnd : w.Nodup) (hlen : 2 ≤ w.length) :
    rightCauchyJet n hm k T w 0 = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.rightCauchyJet_distinct_mixed_zero n hm (profiles (n+1) hm k) T w hnd hlen

end CliffordAnalysis.SzegoDiagonals.ExistingCauchyJetSupport
