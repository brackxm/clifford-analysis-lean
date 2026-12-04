/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Hardy.TransportedTests
public import ClassicalAnalysis.SzegoDiagonals.Geometry.SampledSiteGeometry
public import CliffordAnalysis.Hardy.SphereHilbertTransform
public import CliffordAnalysis.Hardy.SzegoDiagonals.Cauchy.CauchyJetSupportCore

@[expose] public section

/-!
# Differentiated reproduction for the actual moving Szegő kernel

The released hypersurface Szegő kernel reproduces every globally smooth
monogenic test. The actual moving Szegő column and the actual transported
fixed test are both C-infinity in the same fixed sphere L² Hilbert space.

Thus their real reproducing pairing is a constant function of the
deformation parameters, and the genuine mixed Fréchet Leibniz rule
applies. This supplies an actual (rather than postulated) fourth-order
reproducing identity. Identification of the test jets with Eulerian
degree operators and evaluation of the resulting chains are still
separate obligations.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingCauchyColumn ExistingKernelSmoothness
open ExistingSmoothSurfaceVariation ExistingParametricL2 ExistingWeightedL2
open ExistingRadialWeight ExistingRadialPairing RadialGramDensity
open ExistingTransportedTests ReproducingDifferentiation


/-- The boundary trace of a global test function `g`, transported to the sphere `L²` space of the
unit ball along the perturbation with amplitudes `t`. -/
def radialMonogenicTest (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (t : Parameters) : CliffordSphereL2 (n + 1) :=
  radialSmoothTest n hm Pprof
    (fun ζ => g (euclideanSpaceEquiv (n + 1) ζ)) t

/-- Smooth global test functions have genuinely C-infinity transported
L² representatives, regardless of whether they are monogenic. -/
theorem radialMonogenicTest_smooth
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hgSmooth : ContDiff ℝ ∞ (fun ζ : Ambient (n + 1) =>
      cliffordEuclideanCoord (n + 1)
        (g (euclideanSpaceEquiv (n + 1) ζ)))) :
    ContDiffOn ℝ ∞ (radialMonogenicTest n hm Pprof g)
      (admissibleParameters (n + 1) hm Pprof) :=
  smooth_radialSmoothTest n hm Pprof _ hgSmooth

/-- The actual Szegő kernel reproduces every fixed globally smooth
monogenic test, expressed as an exact real Hilbert pairing of its
transported boundary data. This is the true library kernel and
real boundary transport, not a model reproducing identity. -/
theorem radialSzego_reproduces_monogenic_real
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (t : Parameters)
    (hg : g ∈ monogenicInner
      ((Pprof).domain (unitBallDomain (n + 1)) t)) :
    inner ℝ (radialSzegoColumn n hm Pprof t)
      (radialMonogenicTest n hm Pprof g t) =
      cliffordScalarCoord (n + 1) (g 0) := by
  unfold radialSzegoColumn radialMonogenicTest radialSmoothTest
  rw [(radialBoundaryTransport (n + 1) hm Pprof t).inner_map_map,
    ← cliffordScalarCoord_cliffordInnerL2]
  exact congrArg (cliffordScalarCoord (n + 1))
    (cliffordInnerL2_szegoKernelL2_monogenicInner
      (D := (Pprof).domain (unitBallDomain (n + 1)) t)
      (hn := by omega)
      (zero_mem_radial_domainInner (n + 1) hm Pprof t) hg)

/-- The actual Szegő column, paired with any fixed globally smooth
monogenic test, obeys the complete all-order mixed Leibniz identity.
There is no shape-calculus axiom, no weak derivative substituted for a
strong one, and no additional factorial. -/
theorem differentiated_radialSzego_reproduction
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hgSmooth : ContDiff ℝ ∞ (fun ζ : Ambient (n + 1) =>
      cliffordEuclideanCoord (n + 1)
        (g (euclideanSpaceEquiv (n + 1) ζ))))
    (hgMonogenic : ∀ t ∈ admissibleParameters (n + 1) hm Pprof,
      g ∈ monogenicInner
        ((Pprof).domain (unitBallDomain (n + 1)) t))
    (w : List (Fin 4)) (hw : w ≠ []) :
    ((splits w).map (fun p =>
      iterDirection coordinateDirection p.1
        (fun t => innerSL ℝ (radialMonogenicTest n hm Pprof g t)) 0
        (szegoJet n hm Pprof p.2 0))).sum = 0 := by
  let U := admissibleParameters (n + 1) hm Pprof
  let A : Parameters →
      CliffordSphereL2 (n + 1) →L[ℝ] ℝ :=
    fun t => innerSL ℝ (radialMonogenicTest n hm Pprof g t)
  have hA : ContDiffOn ℝ ∞ A U :=
    (innerSL ℝ).contDiff.comp_contDiffOn
      (radialMonogenicTest_smooth n hm Pprof g hgSmooth)
  have hS : ContDiffOn ℝ ∞
      (radialSzegoColumn n hm Pprof) U :=
    radialSzegoColumn_smooth n hm Pprof
  have hreproduce : ∀ t ∈ U,
      A t (radialSzegoColumn n hm Pprof t) =
        cliffordScalarCoord (n + 1) (g 0) := by
    intro t ht
    change inner ℝ (radialMonogenicTest n hm Pprof g t)
      (radialSzegoColumn n hm Pprof t) = _
    rw [real_inner_comm]
    exact radialSzego_reproduces_monogenic_real n hm Pprof g t
      (hgMonogenic t ht)
  have h := differentiated_reproduction
    (admissibleParameters_isOpen (n + 1) hm Pprof)
    hA hS hreproduce coordinateDirection w hw
    (zero_mem_admissibleParameters (n + 1) hm Pprof)
  simpa only [A, szegoJet] using h

/-- The fourth-order mixed reproduction formula specialized to the exact
four coordinate directions of the counterexample family. -/
theorem fourth_radialSzego_reproduction
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hgSmooth : ContDiff ℝ ∞ (fun ζ : Ambient (n + 1) =>
      cliffordEuclideanCoord (n + 1)
        (g (euclideanSpaceEquiv (n + 1) ζ))))
    (hgMonogenic : ∀ t ∈ admissibleParameters (n + 1) hm Pprof,
      g ∈ monogenicInner
        ((Pprof).domain (unitBallDomain (n + 1)) t)) :
    ((splits [0, 1, 2, 3]).map (fun p =>
      iterDirection coordinateDirection p.1
        (fun t => innerSL ℝ (radialMonogenicTest n hm Pprof g t)) 0
        (szegoJet n hm Pprof p.2 0))).sum = 0 :=
  differentiated_radialSzego_reproduction n hm Pprof g hgSmooth
    hgMonogenic [0, 1, 2, 3] (by decide)

/-- When the fixed test is globally monogenic, the domain-specific
monogenicity premise used by the actual reproducing theorem is automatic.
This form applies to globally smooth monogenic polynomials and does not
postulate Eulerian kernel-jet regularity. -/
theorem fourth_radialSzego_reproduction_of_globalMonogenic
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hgSmooth : ContDiff ℝ ∞ (fun ζ : Ambient (n + 1) =>
      cliffordEuclideanCoord (n + 1)
        (g (euclideanSpaceEquiv (n + 1) ζ))))
    (hgCliffordSmooth : CliffordSmooth g)
    (hgDirac : ∀ x, smoothDirac g x = 0) :
    ((splits [0, 1, 2, 3]).map (fun p =>
      iterDirection coordinateDirection p.1
        (fun t => innerSL ℝ (radialMonogenicTest n hm Pprof g t)) 0
        (szegoJet n hm Pprof p.2 0))).sum = 0 := by
  apply fourth_radialSzego_reproduction n hm Pprof g hgSmooth
  intro t ht
  exact ⟨hgCliffordSmooth, fun x hx => hgDirac x⟩

/-- The actual moving-domain Szegő column obeys the subset recurrence
against every globally smooth monogenic test. All higher mixed
test-operator derivatives disappear by the proved separated-cap L²
cancellation; only first test derivatives remain.

Unlike an abstract recurrence assumption, this uses the genuine
Szegő reproducing identity and actual parameter-smooth boundary
transport. It is still a weak pairing recurrence, not yet the Eulerian
L_i recurrence on a strong Hardy graph domain. -/
theorem actual_subset_reproduction_recurrence
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hgSmooth : ContDiff ℝ ∞ (fun ζ : Ambient (n + 1) =>
      cliffordEuclideanCoord (n + 1)
        (g (euclideanSpaceEquiv (n + 1) ζ))))
    (hgMonogenic : ∀ t ∈ admissibleParameters (n + 1) hm Pprof,
      g ∈ monogenicInner
        ((Pprof).domain (unitBallDomain (n + 1)) t))
    (J : Finset (Fin 4)) (hJ : J.Nonempty) :
    (innerSL ℝ (radialMonogenicTest n hm Pprof g 0))
        (kernelJet coordinateDirection (radialSzegoColumn n hm Pprof) 0 J) +
      ∑ i ∈ J, direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialMonogenicTest n hm Pprof g t)) 0
        (kernelJet coordinateDirection (radialSzegoColumn n hm Pprof)
          0 (J.erase i)) = 0 := by
  let U := admissibleParameters (n + 1) hm Pprof
  let A : Parameters → CliffordSphereL2 (n + 1) →L[ℝ] ℝ :=
    fun t => innerSL ℝ (radialMonogenicTest n hm Pprof g t)
  have hU := admissibleParameters_isOpen (n + 1) hm Pprof
  have h0 := zero_mem_admissibleParameters (n + 1) hm Pprof
  have htest : ContDiffOn ℝ ∞ (radialMonogenicTest n hm Pprof g) U :=
    radialMonogenicTest_smooth n hm Pprof g hgSmooth
  have hA : ContDiffOn ℝ ∞ A U :=
    (innerSL ℝ).contDiff.comp_contDiffOn htest
  have hs := radialSzegoColumn_smooth n hm Pprof
  have hrep : ∀ t ∈ U,
      A t (radialSzegoColumn n hm Pprof t) =
      cliffordScalarCoord (n + 1) (g 0) := by
    intro t ht
    change inner ℝ (radialMonogenicTest n hm Pprof g t)
      (radialSzegoColumn n hm Pprof t) = _
    rw [real_inner_comm]
    exact radialSzego_reproduces_monogenic_real
      n hm Pprof g t (hgMonogenic t ht)
  have hhigh : ∀ w : List (Fin 4), w.Nodup →
      2 ≤ w.length → iterDirection coordinateDirection w A 0 = 0 := by
    intro w hnd hlen
    have hv := (iterDirection_comp_clm hU htest coordinateDirection
      w (innerSL ℝ)) h0
    have hz : iterDirection coordinateDirection w
        (radialMonogenicTest n hm Pprof g) 0 = 0 := by
      exact radialSmoothTest_distinct_mixed_zero n hm Pprof
        (fun ζ => g (euclideanSpaceEquiv (n + 1) ζ))
        hgSmooth w hnd hlen
    change iterDirection coordinateDirection w
      (fun t => innerSL ℝ (radialMonogenicTest n hm Pprof g t)) 0 = 0
    rw [hv]
    change innerSL ℝ (iterDirection coordinateDirection w
      (radialMonogenicTest n hm Pprof g) 0) = 0
    rw [hz, map_zero]
  have hrec := subset_pairing_identity hU
    (hA.of_le (by simp)) (hs.of_le (by simp)) hrep
    coordinateDirection h0 hhigh J hJ
  exact hrec

/-- Concrete fourth-index instance of the genuine weak Szegő
reproduction recurrence, using the four distinct radial cap labels. -/
theorem actual_fourth_subset_reproduction
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hgSmooth : ContDiff ℝ ∞ (fun ζ : Ambient (n + 1) =>
      cliffordEuclideanCoord (n + 1)
        (g (euclideanSpaceEquiv (n + 1) ζ))))
    (hgMonogenic : ∀ t ∈ admissibleParameters (n + 1) hm Pprof,
      g ∈ monogenicInner
        ((Pprof).domain (unitBallDomain (n + 1)) t)) :
    (innerSL ℝ (radialMonogenicTest n hm Pprof g 0))
        (kernelJet coordinateDirection (radialSzegoColumn n hm Pprof) 0
          (Finset.univ : Finset (Fin 4))) +
      ∑ i ∈ (Finset.univ : Finset (Fin 4)),
        direction (coordinateDirection i)
          (fun t => innerSL ℝ (radialMonogenicTest n hm Pprof g t)) 0
          (kernelJet coordinateDirection (radialSzegoColumn n hm Pprof)
            0 ((Finset.univ : Finset (Fin 4)).erase i)) = 0 :=
  actual_subset_reproduction_recurrence n hm Pprof g hgSmooth
    hgMonogenic Finset.univ Finset.univ_nonempty

/-- The genuine moving Szegő kernel satisfies the *explicit*
Eulerian weak subset recurrence. All higher distinct variations
of the transported fixed test have been cancelled using disjoint caps.
The only remaining terms are the round-sphere evaluation of the
Szegő column jet and weighted first radial-derivative pairings. -/
theorem actual_subset_reproduction_integral_recurrence
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hgSmooth : ContDiff ℝ ∞ (fun ζ : Ambient (n + 1) =>
      cliffordEuclideanCoord (n + 1)
        (g (euclideanSpaceEquiv (n + 1) ζ))))
    (hgMonogenic : ∀ t ∈ admissibleParameters (n + 1) hm Pprof,
      g ∈ monogenicInner
        ((Pprof).domain (unitBallDomain (n + 1)) t))
    (J : Finset (Fin 4)) (hJ : J.Nonempty) :
    inner ℝ (radialMonogenicTest n hm Pprof g 0)
      (kernelJet coordinateDirection (radialSzegoColumn n hm Pprof) 0 J) +
    ∑ i ∈ J, ∫ θ : unitSphere (n + 1),
      (Pprof).bump i θ *
        ⟪(fderiv ℝ (fun ζ : Ambient (n + 1) =>
            cliffordEuclideanCoord (n + 1)
              (g (euclideanSpaceEquiv (n + 1) ζ))) θ.1 θ.1 +
          ((n : ℝ) / 2) • cliffordEuclideanCoord (n + 1)
            (g (euclideanSpaceEquiv (n + 1) θ.1))),
          (kernelJet coordinateDirection (radialSzegoColumn n hm Pprof)
            0 (J.erase i)) θ⟫_ℝ ∂sphereMeasure (n + 1) = 0 := by
  have htest := radialMonogenicTest_smooth n hm Pprof g hgSmooth
  have hU := admissibleParameters_isOpen (n + 1) hm Pprof
  have h0 := zero_mem_admissibleParameters (n + 1) hm Pprof
  have hfirst (i : Fin 4) (z : CliffordSphereL2 (n + 1)) :
      direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialMonogenicTest n hm Pprof g t)) 0 z =
      inner ℝ (direction (coordinateDirection i)
        (radialMonogenicTest n hm Pprof g) 0) z := by
    have h := (iterDirection_comp_clm hU htest coordinateDirection
      [i] (innerSL ℝ)) h0
    have he : direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialMonogenicTest n hm Pprof g t)) 0 =
      innerSL ℝ (direction (coordinateDirection i)
        (radialMonogenicTest n hm Pprof g) 0) := by
      simpa only [iterDirection] using h
    exact congrArg (fun L : CliffordSphereL2 (n + 1) →L[ℝ] ℝ => L z) he
  have hintegral (i : Fin 4) (z : CliffordSphereL2 (n + 1)) :
      direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialMonogenicTest n hm Pprof g t)) 0 z =
      ∫ θ : unitSphere (n + 1),
        (Pprof).bump i θ *
          ⟪(fderiv ℝ (fun ζ : Ambient (n + 1) =>
              cliffordEuclideanCoord (n + 1)
                (g (euclideanSpaceEquiv (n + 1) ζ))) θ.1 θ.1 +
            ((n : ℝ) / 2) • cliffordEuclideanCoord (n + 1)
              (g (euclideanSpaceEquiv (n + 1) θ.1))),
            z θ⟫_ℝ ∂sphereMeasure (n + 1) := by
    rw [hfirst]
    exact inner_direction_radialSmoothTest_zero n hm Pprof
      (fun ζ => g (euclideanSpaceEquiv (n + 1) ζ)) hgSmooth i z
  calc
    _ = inner ℝ (radialMonogenicTest n hm Pprof g 0)
          (kernelJet coordinateDirection (radialSzegoColumn n hm Pprof) 0 J) +
        ∑ i ∈ J,
          direction (coordinateDirection i)
            (fun t => innerSL ℝ (radialMonogenicTest n hm Pprof g t)) 0
            (kernelJet coordinateDirection (radialSzegoColumn n hm Pprof)
              0 (J.erase i)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact (hintegral i _).symm
    _ = 0 :=
      actual_subset_reproduction_recurrence n hm Pprof
        g hgSmooth hgMonogenic J hJ

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial


namespace CliffordAnalysis.SzegoDiagonals.ExistingMonogenicReproduction

open ExistingLocalizedFamilies ExistingCauchyRegularity
open ExistingCauchyColumn ExistingResolventJets
open ExistingTransportedTests ReproducingDifferentiation
open ExistingRadialFamily
open ExistingKernelSmoothness ExistingSmoothSurfaceVariation ExistingParametricL2
open ExistingRadialSurfaceMeasure ExistingWeightedL2 ExistingBoundaryPairingVariation
open ExistingTwoSiteKernelSupport
open ExistingRadialPairing RadialGramDensity

/-- A fixed globally defined Clifford-valued function, transported
from the actual moving boundary to the fixed unit sphere. -/
def radialMonogenicTest (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (t : Parameters) : CliffordSphereL2 (n + 1) :=
  radialSmoothTest n hm k
    (fun ζ => g (euclideanSpaceEquiv (n + 1) ζ)) t

/-- Smooth global test functions have genuinely C-infinity transported
L² representatives, regardless of whether they are monogenic. -/
theorem radialMonogenicTest_smooth
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hgSmooth : ContDiff ℝ ∞ (fun ζ : Ambient (n + 1) =>
      cliffordEuclideanCoord (n + 1)
        (g (euclideanSpaceEquiv (n + 1) ζ)))) :
    ContDiffOn ℝ ∞ (radialMonogenicTest n hm k g)
      (admissibleParameters (n + 1) hm k) :=
  smooth_radialSmoothTest n hm k _ hgSmooth

/-- The actual Szegő kernel reproduces every fixed globally smooth
monogenic test, expressed as an exact real Hilbert pairing of its
transported boundary data. This is the true library kernel and
real boundary transport, not a model reproducing identity. -/
theorem radialSzego_reproduces_monogenic_real
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (t : Parameters)
    (hg : g ∈ monogenicInner
      ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t)) :
    inner ℝ (radialSzegoColumn n hm k t)
      (radialMonogenicTest n hm k g t) =
      cliffordScalarCoord (n + 1) (g 0) :=
  ExistingGeneralRadial.radialSzego_reproduces_monogenic_real n hm (profiles (n+1) hm k) g t hg

/-- The actual Szegő column, paired with any fixed globally smooth
monogenic test, obeys the complete all-order mixed Leibniz identity.
There is no shape-calculus axiom, no weak derivative substituted for a
strong one, and no additional factorial. -/
theorem differentiated_radialSzego_reproduction
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hgSmooth : ContDiff ℝ ∞ (fun ζ : Ambient (n + 1) =>
      cliffordEuclideanCoord (n + 1)
        (g (euclideanSpaceEquiv (n + 1) ζ))))
    (hgMonogenic : ∀ t ∈ admissibleParameters (n + 1) hm k,
      g ∈ monogenicInner
        ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t))
    (w : List (Fin 4)) (hw : w ≠ []) :
    ((splits w).map (fun p =>
      iterDirection coordinateDirection p.1
        (fun t => innerSL ℝ (radialMonogenicTest n hm k g t)) 0
        (szegoJet n hm k p.2 0))).sum = 0 :=
  ExistingGeneralRadial.differentiated_radialSzego_reproduction n hm (profiles (n+1) hm k) g hgSmooth hgMonogenic w hw

/-- The fourth-order mixed reproduction formula specialized to the exact
four coordinate directions of the counterexample family. -/
theorem fourth_radialSzego_reproduction
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hgSmooth : ContDiff ℝ ∞ (fun ζ : Ambient (n + 1) =>
      cliffordEuclideanCoord (n + 1)
        (g (euclideanSpaceEquiv (n + 1) ζ))))
    (hgMonogenic : ∀ t ∈ admissibleParameters (n + 1) hm k,
      g ∈ monogenicInner
        ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t)) :
    ((splits [0, 1, 2, 3]).map (fun p =>
      iterDirection coordinateDirection p.1
        (fun t => innerSL ℝ (radialMonogenicTest n hm k g t)) 0
        (szegoJet n hm k p.2 0))).sum = 0 :=
  differentiated_radialSzego_reproduction n hm k g hgSmooth
    hgMonogenic [0, 1, 2, 3] (by decide)

/-- When the fixed test is globally monogenic, the domain-specific
monogenicity premise used by the actual reproducing theorem is automatic.
This form applies to globally smooth monogenic polynomials and does not
postulate Eulerian kernel-jet regularity. -/
theorem fourth_radialSzego_reproduction_of_globalMonogenic
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hgSmooth : ContDiff ℝ ∞ (fun ζ : Ambient (n + 1) =>
      cliffordEuclideanCoord (n + 1)
        (g (euclideanSpaceEquiv (n + 1) ζ))))
    (hgCliffordSmooth : CliffordSmooth g)
    (hgDirac : ∀ x, smoothDirac g x = 0) :
    ((splits [0, 1, 2, 3]).map (fun p =>
      iterDirection coordinateDirection p.1
        (fun t => innerSL ℝ (radialMonogenicTest n hm k g t)) 0
        (szegoJet n hm k p.2 0))).sum = 0 :=
  ExistingGeneralRadial.fourth_radialSzego_reproduction_of_globalMonogenic n hm (profiles (n+1) hm k) g hgSmooth hgCliffordSmooth hgDirac

/-- The actual moving-domain Szegő column obeys the subset recurrence
against every globally smooth monogenic test. All higher mixed
test-operator derivatives disappear by the proved separated-cap L²
cancellation; only first test derivatives remain.

Unlike an abstract recurrence assumption, this uses the genuine
Szegő reproducing identity and actual parameter-smooth boundary
transport. It is still a weak pairing recurrence, not yet the Eulerian
L_i recurrence on a strong Hardy graph domain. -/
theorem actual_subset_reproduction_recurrence
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hgSmooth : ContDiff ℝ ∞ (fun ζ : Ambient (n + 1) =>
      cliffordEuclideanCoord (n + 1)
        (g (euclideanSpaceEquiv (n + 1) ζ))))
    (hgMonogenic : ∀ t ∈ admissibleParameters (n + 1) hm k,
      g ∈ monogenicInner
        ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t))
    (J : Finset (Fin 4)) (hJ : J.Nonempty) :
    (innerSL ℝ (radialMonogenicTest n hm k g 0))
        (kernelJet coordinateDirection (radialSzegoColumn n hm k) 0 J) +
      ∑ i ∈ J, direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialMonogenicTest n hm k g t)) 0
        (kernelJet coordinateDirection (radialSzegoColumn n hm k)
          0 (J.erase i)) = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.actual_subset_reproduction_recurrence n hm (profiles (n+1) hm k) g hgSmooth hgMonogenic J hJ

/-- Concrete fourth-index instance of the genuine weak Szegő
reproduction recurrence, using the four distinct radial cap labels. -/
theorem actual_fourth_subset_reproduction
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hgSmooth : ContDiff ℝ ∞ (fun ζ : Ambient (n + 1) =>
      cliffordEuclideanCoord (n + 1)
        (g (euclideanSpaceEquiv (n + 1) ζ))))
    (hgMonogenic : ∀ t ∈ admissibleParameters (n + 1) hm k,
      g ∈ monogenicInner
        ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t)) :
    (innerSL ℝ (radialMonogenicTest n hm k g 0))
        (kernelJet coordinateDirection (radialSzegoColumn n hm k) 0
          (Finset.univ : Finset (Fin 4))) +
      ∑ i ∈ (Finset.univ : Finset (Fin 4)),
        direction (coordinateDirection i)
          (fun t => innerSL ℝ (radialMonogenicTest n hm k g t)) 0
          (kernelJet coordinateDirection (radialSzegoColumn n hm k)
            0 ((Finset.univ : Finset (Fin 4)).erase i)) = 0 :=
  actual_subset_reproduction_recurrence n hm k g hgSmooth
    hgMonogenic Finset.univ Finset.univ_nonempty

/-- The genuine moving Szegő kernel satisfies the *explicit*
Eulerian weak subset recurrence. All higher distinct variations
of the transported fixed test have been cancelled using disjoint caps.
The only remaining terms are the round-sphere evaluation of the
Szegő column jet and weighted first radial-derivative pairings. -/
theorem actual_subset_reproduction_integral_recurrence
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hgSmooth : ContDiff ℝ ∞ (fun ζ : Ambient (n + 1) =>
      cliffordEuclideanCoord (n + 1)
        (g (euclideanSpaceEquiv (n + 1) ζ))))
    (hgMonogenic : ∀ t ∈ admissibleParameters (n + 1) hm k,
      g ∈ monogenicInner
        ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t))
    (J : Finset (Fin 4)) (hJ : J.Nonempty) :
    inner ℝ (radialMonogenicTest n hm k g 0)
      (kernelJet coordinateDirection (radialSzegoColumn n hm k) 0 J) +
    ∑ i ∈ J, ∫ θ : unitSphere (n + 1),
      (profiles (n + 1) hm k).bump i θ *
        ⟪(fderiv ℝ (fun ζ : Ambient (n + 1) =>
            cliffordEuclideanCoord (n + 1)
              (g (euclideanSpaceEquiv (n + 1) ζ))) θ.1 θ.1 +
          ((n : ℝ) / 2) • cliffordEuclideanCoord (n + 1)
            (g (euclideanSpaceEquiv (n + 1) θ.1))),
          (kernelJet coordinateDirection (radialSzegoColumn n hm k)
            0 (J.erase i)) θ⟫_ℝ ∂sphereMeasure (n + 1) = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.actual_subset_reproduction_integral_recurrence n hm (profiles (n+1) hm k) g hgSmooth hgMonogenic J hJ

/-- Finite-data formula including the actual moving normal. -/
def normalTestKernel (n : ℕ)
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (q : Parameters × SurfaceData (n+1)) :
    EuclideanSpace ℝ (Finset (Fin (n+1))) :=
  cliffordMulE2 (n+1) (vectorCoordinates (n+1) (surfaceUnitNormal (n+1) q))
    (smoothTestKernel n (fun x => g (euclideanSpaceEquiv (n+1) x)) q)

theorem smooth_normalTestKernel (n : ℕ)
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x)))) :
    ContDiffOn ℝ ∞ (normalTestKernel n g) (cauchyRegion (n+1)) :=
  ((cliffordMulE2 (n+1)).contDiff.comp_contDiffOn
    ((vectorCoordinates (n+1)).contDiff.comp_contDiffOn
      (smooth_surfaceUnitNormal (n+1)))).clm_apply
    (smooth_smoothTestKernel n _ hg)

/-- Homogeneous monogenic polynomials are globally admissible
tests. Their finite-coordinate realization is smooth in the
actual ambient Euclidean topology used by the moving sphere. -/
theorem polynomial_test_smooth (n : ℕ)
    (P : CliffordPolynomial (n+1)) :
    ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1)
        (cliffordPolynomialRealize (n+1) P (euclideanSpaceEquiv (n+1) x))) := by
  have h : ContDiff ℝ ∞ (fun x : EuclideanPoint (n+1) =>
      euclideanCliffordCoordinateEquiv (n+1) (cliffordPolynomialRealize (n+1) P x)) :=
    cliffordPolynomialRealize_smooth P
  exact (cliffordCoordinatesEuclideanEquiv (n+1)).contDiff.comp
    (h.comp (euclideanSpaceEquiv (n+1)).contDiff)

end CliffordAnalysis.SzegoDiagonals.ExistingMonogenicReproduction
