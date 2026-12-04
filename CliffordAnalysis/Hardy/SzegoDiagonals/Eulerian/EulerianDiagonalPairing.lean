/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Eulerian.EulerianSubsetRecurrence

@[expose] public section

/-!
# Actual diagonal coefficient as the corrected Eulerian evaluation

The moving right-Cauchy column reproduces the corresponding Clifford
coordinate of every fixed monogenic polynomial. Its first variation
therefore cancels precisely the first transport correction of the
input. Extend this cancellation by the genuine Hardy spectral sum,
as for the normal test. Its first derivative is supported on its
own physical cap, and higher distinct derivatives vanish.

Consequently the actual fourth diagonal coefficient is the round
Cauchy evaluation of the corrected fourth Eulerian jet, and hence
the sum of the 24 ordered genuine Eulerian operator pairings.
The identification of those pairings with the separated Abel cap
integrals remains a separate analytic task.

Source candidates only; compilation and axiom audit required.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingAbelRegularity ExistingEulerianTransportCorrection
open ExistingEulerianSubsetRecurrence ExistingSecondEulerianJet
open ExistingSmoothMultiplierDegree ExistingMonogenicReproduction
open ExistingCauchyColumn ExistingSmoothSurfaceVariation ExistingRadialPairing
open ExistingKernelSmoothness ExistingRightCauchyJetPointwise
open ExistingTransportedTests ReproducingDifferentiation RadialGramDensity OrderedVariation


/-- Pairing with the Cauchy column of the domain perturbed by `P` at amplitudes `t`, multiplied on
the right by the basis monomial `e_T` and transported to the sphere. -/
def cauchyEvaluation (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n+1))) (t : Parameters) : CliffordSphereL2 (n+1) →L[ℝ] ℝ :=
  innerSL ℝ (radialRightCauchyColumn n hm Pprof T t)

theorem cauchyEvaluation_smooth (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n+1))) :
    ContDiffOn ℝ ∞ (cauchyEvaluation n hm Pprof T) (admissibleParameters (n+1) hm Pprof) :=
  (innerSL ℝ).contDiff.comp_contDiffOn (radialRightCauchyColumn_smooth n hm Pprof T)

/-- Genuine Cauchy reproduction in the exact coordinate convention
used for the moving diagonal. This is just the equality of Cauchy
and Szegő pairings on the released moving Hardy space. -/
theorem cauchyEvaluation_polynomial
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (T : Finset (Fin (n+1)))
    (P : CliffordPolynomial (n+1)) (hP : PolynomialMonogenic P) (t : Parameters) :
    cauchyEvaluation n hm Pprof T t
      (radialMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) P) t) =
      euclideanCliffordCoordinateEquiv (n+1) (cliffordPolynomialRealize (n+1) P 0) T := by
  let D := (Pprof).domain (unitBallDomain (n+1)) t
  let g := cliffordPolynomialRealize (n+1) P
  let b := boundaryL2 D (fun x => g (euclideanSpaceEquiv (n+1) x))
  have hg : g ∈ monogenicInner D :=
    polynomial_monogenic_on_every_domain n hm Pprof P hP t
  have hb : b ∈ hardyPlusBoundary D :=
    Submodule.le_topologicalClosure _ ⟨⟨g,hg⟩,rfl⟩
  have hn : 2 ≤ n+1 := by omega
  have hx := zero_mem_radial_domainInner (n+1) hm Pprof t
  have hrep := cliffordInnerL2_szegoKernelL2_monogenicInner (D := D) hn hx hg
  have hC := cliffordInnerL2_szegoKernelL2 (D := D) hn 0 hb
  change inner ℝ (radialRightCauchyColumn n hm Pprof T t)
    (radialMonogenicTest n hm Pprof g t) = _
  unfold radialRightCauchyColumn radialMonogenicTest radialSmoothTest
  rw [(radialBoundaryTransport (n+1) hm Pprof t).inner_map_map,← coord_cliffordInnerL2]
  change euclideanCliffordCoordinateEquiv (n+1)
    (cliffordInnerL2 D (cauchyKernelL2 D 0) b) T =
    euclideanCliffordCoordinateEquiv (n+1) (g 0) T
  rw [← hC,hrep]

/-- The first derivative of the actual evaluation cancels the
half-density transport variation of a fixed homogeneous polynomial. -/
theorem cauchyEvaluation_derivative_homogeneous
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (T : Finset (Fin (n+1)))
    (i : Fin 4) (d : ℕ) (P : CliffordPolynomial (n+1))
    (hP : P ∈ homogeneousMonogenicSubmodule (n+1) d) :
    direction (coordinateDirection i) (cauchyEvaluation n hm Pprof T) 0
        (sphereRestrictL2 (n+1) P) +
      cauchyEvaluation n hm Pprof T 0
        (capMultiplier n hm Pprof i (((d : ℝ)+(n : ℝ)/2) • sphereRestrictL2 (n+1) P)) = 0 := by
  exact polynomial_transport_pairing_derivative_zero n hm Pprof i d P hP
    (cauchyEvaluation n hm Pprof T) (cauchyEvaluation_smooth n hm Pprof T)
    (euclideanCliffordCoordinateEquiv (n+1) (cliffordPolynomialRealize (n+1) P 0) T)
    (fun t _ => cauchyEvaluation_polynomial n hm Pprof T P
      ((mem_homogeneousMonogenicSubmodule P).mp hP).2 t)

/-- Extend the exact cancellation to every Hardy input in the
first degree domain by the two genuine norm-convergent sums. -/
theorem cauchyEvaluation_derivative_degreeDomain
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (T : Finset (Fin (n+1)))
    (i : Fin 4) (f : Rapid (n+1)) :
    direction (coordinateDirection i) (cauchyEvaluation n hm Pprof T) 0 f.1 +
      cauchyEvaluation n hm Pprof T 0 (transportCorrection n hm Pprof i f) = 0 := by
  exact shiftedDegree_pairing_zero_of_homogeneous ((n : ℝ)/2)
    (direction (coordinateDirection i) (cauchyEvaluation n hm Pprof T) 0)
    ((cauchyEvaluation n hm Pprof T 0).comp (capMultiplier n hm Pprof i))
    (fun d P hP => cauchyEvaluation_derivative_homogeneous n hm Pprof T i d P hP)
    f.1 (rapid_mem f).1 ((rapid_mem f).2 1)

theorem cauchyEvaluation_direction_apply
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (T : Finset (Fin (n+1)))
    (i : Fin 4) (z : CliffordSphereL2 (n+1)) :
    direction (coordinateDirection i) (cauchyEvaluation n hm Pprof T) 0 z =
      inner ℝ (rightCauchyJet n hm Pprof T [i] 0) z := by
  have h := (iterDirection_comp_clm (admissibleParameters_isOpen (n+1) hm Pprof)
    (radialRightCauchyColumn_smooth n hm Pprof T) coordinateDirection [i] (innerSL ℝ))
    (zero_mem_admissibleParameters (n+1) hm Pprof)
  change direction (coordinateDirection i) (cauchyEvaluation n hm Pprof T) 0 =
    innerSL ℝ (rightCauchyJet n hm Pprof T [i] 0) at h
  rw [h] ; rfl

/-- The actual right-Cauchy first derivative annihilates every
different cap multiplier, by physical support. -/
theorem cauchyEvaluation_derivative_capMultiplier_zero
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof] (T : Finset (Fin (n+1)))
    (i j : Fin 4) (hij : i ≠ j) (z : CliffordSphereL2 (n+1)) :
    direction (coordinateDirection i) (cauchyEvaluation n hm Pprof T) 0
      (capMultiplier n hm Pprof j z) = 0 := by
  rw [cauchyEvaluation_direction_apply,rightCauchyJet_eq_compLpL_cauchyJet,L2.inner_def]
  have hLp := (rightJetCoordinateMap n T).coeFn_compLpL (cauchyJet n hm Pprof [i] 0)
  have hPoint := iterDirection_radialCauchyColumn_ae_eq
    n hm Pprof [i] 0 (zero_mem_admissibleParameters (n+1) hm Pprof)
  calc
    _ = ∫ _ : unitSphere (n+1), (0 : ℝ) ∂sphereMeasure (n+1) := by
      apply integral_congr_ae
      filter_upwards [hLp,hPoint,capMultiplier_ae n hm Pprof j z] with θ h₁ h₂ h₃
      change (cauchyJet n hm Pprof [i] 0) θ =
        iterDirection coordinateDirection [i]
          (fun t => cauchyColumnKernel n (t,surfaceData (n+1) hm Pprof θ)) 0 at h₂
      rw [h₁,h₂,h₃]
      by_cases hi : (Pprof).bump i θ = 0
      · obtain ⟨a,hai,ha⟩ := exists_siteWitness_ne_of_bump_zero n hm Pprof θ i hi
        rw [cauchyColumnJet_zero_of_inactive_site_label n hm Pprof θ a ha [i]
          ⟨i,by simp,hai.symm⟩,map_zero,inner_zero_left]
      · rw [bump_zero_of_other_nonzero n hm Pprof i j hij θ hi,zero_smul,inner_zero_right]
    _ = 0 := by simp

/-- Fourth derivative of the true diagonal as the zero/first
evaluation-jet subset sum. All higher distinct Cauchy derivatives
vanish, exactly, with no numerical factorial. -/
theorem fourth_diagonal_eq_subset_evaluation
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof] (T : Finset (Fin (n+1))) :
    mixedDirectional fourDirections (diagonalCoordinate n hm Pprof T) 0 =
      cauchyEvaluation n hm Pprof T 0
        (kernelJet coordinateDirection (radialSzegoColumn n hm Pprof) 0 Finset.univ) +
      ∑ i ∈ (Finset.univ : Finset (Fin 4)),
        direction (coordinateDirection i) (cauchyEvaluation n hm Pprof T) 0
          (kernelJet coordinateDirection (radialSzegoColumn n hm Pprof) 0 (Finset.univ.erase i)) := by
  rw [fourth_mixedDiagonal_zero]
  have hk (J : Finset (Fin 4)) :
      kernelJet coordinateDirection (radialSzegoColumn n hm Pprof) 0 J =
        szegoJet n hm Pprof (indices J) 0 := rfl
  have hu : indices (Finset.univ : Finset (Fin 4)) = [0,1,2,3] := by decide
  simp_rw [hk, cauchyEvaluation_direction_apply]
  rw [hu]
  change _ = inner ℝ (rightCauchyJet n hm Pprof T [] 0)
      (szegoJet n hm Pprof [0,1,2,3] 0) +
    ∑ i ∈ (Finset.univ : Finset (Fin 4)),
      inner ℝ (rightCauchyJet n hm Pprof T [i] 0)
        (szegoJet n hm Pprof (indices (Finset.univ.erase i)) 0)
  simpa only [hu] using
    (splits_sum_first_only_fin4 (Finset.univ : Finset (Fin 4))
      (fun l r => inner ℝ (rightCauchyJet n hm Pprof T l 0) (szegoJet n hm Pprof r 0))
      (fun l r hnd hlen => by
        rw [rightCauchyJet_distinct_mixed_zero n hm Pprof T l hnd hlen, inner_zero_left]))

/-- For every grade coordinate, the genuine fourth diagonal
derivative equals round evaluation of the genuine corrected jet.
All transport contributions have cancelled by actual reproduction. -/
theorem fourth_diagonal_eq_eulerian_evaluation
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof] (T : Finset (Fin (n+1))) :
    mixedDirectional fourDirections (diagonalCoordinate n hm Pprof T) 0 =
      cauchyEvaluation n hm Pprof T 0 (subsetEulerianJet n hm Pprof Finset.univ).1 := by
  rw [fourth_diagonal_eq_subset_evaluation]
  simp_rw [← reconstructedTransportedJet_eq_actual n hm Pprof]
  rw [reconstructed_pairing_reduce n hm Pprof Finset.univ (cauchyEvaluation n hm Pprof T 0)
    (fun i => direction (coordinateDirection i) (cauchyEvaluation n hm Pprof T) 0)
    (fun i j hij z => cauchyEvaluation_derivative_capMultiplier_zero n hm Pprof T i j hij z)]
  have hz : (∑ i ∈ (Finset.univ : Finset (Fin 4)),
      (cauchyEvaluation n hm Pprof T 0
          (transportCorrection n hm Pprof i (subsetEulerianJet n hm Pprof (Finset.univ.erase i))) +
        direction (coordinateDirection i) (cauchyEvaluation n hm Pprof T) 0
          (subsetEulerianJet n hm Pprof (Finset.univ.erase i)).1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h := cauchyEvaluation_derivative_degreeDomain n hm Pprof T i
      (subsetEulerianJet n hm Pprof (Finset.univ.erase i))
    exact (add_comm _ _).trans h
  rw [hz,add_zero]

theorem mixedDiagonal_eq_eulerian_orderedPairings
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof] :
    mixedDirectional fourDirections (diagonalCoordinate n hm Pprof (ExistingClifford.firstFourBlade (n+1) hm)) 0 =
      (FiniteCoefficient.orders.map (fun o =>
        cauchyEvaluation n hm Pprof (ExistingClifford.firstFourBlade (n+1) hm) 0
          (OrderedVariation.orderedChain (rapidEulerianL n hm Pprof) (ballRapid n) o).1)).sum := by
  rw [fourth_diagonal_eq_eulerian_evaluation,
    fourthEulerianJet_eq_ordered_sum]
  let B : Rapid (n+1) →+ ℝ :=
    (cauchyEvaluation n hm Pprof (ExistingClifford.firstFourBlade (n+1) hm) 0).toLinearMap.toAddMonoidHom.comp
      (rapidSpace (n+1)).subtype.toAddMonoidHom
  change B ((FiniteCoefficient.orders.map (OrderedVariation.orderedChain
    (rapidEulerianL n hm Pprof) (ballRapid n))).sum) =
    (FiniteCoefficient.orders.map (fun o => B (OrderedVariation.orderedChain
      (rapidEulerianL n hm Pprof) (ballRapid n) o))).sum
  rw [map_list_sum,List.map_map] ; rfl

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial


namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianDiagonalPairing

open ExistingEulerianSubsetRecurrence ExistingEulerianTransportSupport
open ExistingEulerianTransportCorrection ExistingEulerianDegreeRecurrence
open ExistingMonogenicReproduction ExistingAbelRegularity ExistingSecondEulerianJet
open ExistingSmoothMultiplierDegree ExistingLocalizedFamilies ExistingRadialFamily
open ExistingResolventJets ExistingCauchyColumn ExistingCauchyRegularity
open ExistingCauchyJetSupport ExistingRightCauchyJetPointwise
open ExistingTransportedTests ExistingSmoothSurfaceVariation ExistingRadialPairing
open ExistingRadialSurfaceMeasure ExistingMovingKernel ExistingTransportedKernel
open RadialGramDensity ReproducingDifferentiation OrderedVariation

/-- Pairing with the Cauchy column of the domain perturbed by the profiles of cap index `k` at
amplitudes `t`, multiplied on the right by `e_T` and transported to the sphere. -/
def cauchyEvaluation (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (T : Finset (Fin (n+1))) (t : Parameters) : CliffordSphereL2 (n+1) →L[ℝ] ℝ :=
  innerSL ℝ (radialRightCauchyColumn n hm k T t)

theorem cauchyEvaluation_smooth (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (T : Finset (Fin (n+1))) :
    ContDiffOn ℝ ∞ (cauchyEvaluation n hm k T) (admissibleParameters (n+1) hm k) :=
  (innerSL ℝ).contDiff.comp_contDiffOn (radialRightCauchyColumn_smooth n hm k T)

/-- Genuine Cauchy reproduction in the exact coordinate convention
used for the moving diagonal. This is just the equality of Cauchy
and Szegő pairings on the released moving Hardy space. -/
theorem cauchyEvaluation_polynomial
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (T : Finset (Fin (n+1)))
    (P : CliffordPolynomial (n+1)) (hP : PolynomialMonogenic P) (t : Parameters) :
    cauchyEvaluation n hm k T t
      (radialMonogenicTest n hm k (cliffordPolynomialRealize (n+1) P) t) =
      euclideanCliffordCoordinateEquiv (n+1) (cliffordPolynomialRealize (n+1) P 0) T :=
  ExistingGeneralRadial.cauchyEvaluation_polynomial n hm (profiles (n+1) hm k) T P hP t

/-- The first derivative of the actual evaluation cancels the
half-density transport variation of a fixed homogeneous polynomial. -/
theorem cauchyEvaluation_derivative_homogeneous
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (T : Finset (Fin (n+1)))
    (i : Fin 4) (d : ℕ) (P : CliffordPolynomial (n+1))
    (hP : P ∈ homogeneousMonogenicSubmodule (n+1) d) :
    direction (coordinateDirection i) (cauchyEvaluation n hm k T) 0
        (sphereRestrictL2 (n+1) P) +
      cauchyEvaluation n hm k T 0
        (capMultiplier n hm k i (((d : ℝ)+(n : ℝ)/2) • sphereRestrictL2 (n+1) P)) = 0 :=
  ExistingGeneralRadial.cauchyEvaluation_derivative_homogeneous n hm (profiles (n+1) hm k) T i d P hP

/-- Extend the exact cancellation to every Hardy input in the
first degree domain by the two genuine norm-convergent sums. -/
theorem cauchyEvaluation_derivative_degreeDomain
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (T : Finset (Fin (n+1)))
    (i : Fin 4) (f : Rapid (n+1)) :
    direction (coordinateDirection i) (cauchyEvaluation n hm k T) 0 f.1 +
      cauchyEvaluation n hm k T 0 (transportCorrection n hm k i f) = 0 :=
  ExistingGeneralRadial.cauchyEvaluation_derivative_degreeDomain n hm (profiles (n+1) hm k) T i f

theorem cauchyEvaluation_direction_apply
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (T : Finset (Fin (n+1)))
    (i : Fin 4) (z : CliffordSphereL2 (n+1)) :
    direction (coordinateDirection i) (cauchyEvaluation n hm k T) 0 z =
      inner ℝ (rightCauchyJet n hm k T [i] 0) z :=
  ExistingGeneralRadial.cauchyEvaluation_direction_apply n hm (profiles (n+1) hm k) T i z

/-- The actual right-Cauchy first derivative annihilates every
different cap multiplier, by physical support. -/
theorem cauchyEvaluation_derivative_capMultiplier_zero
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (T : Finset (Fin (n+1)))
    (i j : Fin 4) (hij : i ≠ j) (z : CliffordSphereL2 (n+1)) :
    direction (coordinateDirection i) (cauchyEvaluation n hm k T) 0
      (capMultiplier n hm k j z) = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.cauchyEvaluation_derivative_capMultiplier_zero n hm (profiles (n+1) hm k) T i j hij z

/-- Fourth derivative of the true diagonal as the zero/first
evaluation-jet subset sum. All higher distinct Cauchy derivatives
vanish, exactly, with no numerical factorial. -/
theorem fourth_diagonal_eq_subset_evaluation
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (T : Finset (Fin (n+1))) :
    mixedDirectional fourDirections (diagonalCoordinate n hm k T) 0 =
      cauchyEvaluation n hm k T 0
        (kernelJet coordinateDirection (radialSzegoColumn n hm k) 0 Finset.univ) +
      ∑ i ∈ (Finset.univ : Finset (Fin 4)),
        direction (coordinateDirection i) (cauchyEvaluation n hm k T) 0
          (kernelJet coordinateDirection (radialSzegoColumn n hm k) 0 (Finset.univ.erase i)) := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.fourth_diagonal_eq_subset_evaluation n hm (profiles (n+1) hm k) T

/-- For every grade coordinate, the genuine fourth diagonal
derivative equals round evaluation of the genuine corrected jet.
All transport contributions have cancelled by actual reproduction. -/
theorem fourth_diagonal_eq_eulerian_evaluation
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (T : Finset (Fin (n+1))) :
    mixedDirectional fourDirections (diagonalCoordinate n hm k T) 0 =
      cauchyEvaluation n hm k T 0 (subsetEulerianJet n hm k Finset.univ).1 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.fourth_diagonal_eq_eulerian_evaluation n hm (profiles (n+1) hm k) T

/-- The original genuine grade-four mixed coefficient now has a
24-chain expression on the actual rapid Hardy domain. No assumed
KS-to-Abel equality or a new shape derivative axiom occurs. -/
theorem mixedCoefficient_eq_eulerian_orderedPairings
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) :
    mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
      (localizedBumpFamilies n hm) k =
      (FiniteCoefficient.orders.map (fun o =>
        cauchyEvaluation n hm k (ExistingClifford.firstFourBlade (n+1) hm) 0
          (OrderedVariation.orderedChain (rapidEulerianL n hm k) (ballRapid n) o).1)).sum := by
  rw [mixedCoefficient_eq_fourth_diagonal]
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.mixedDiagonal_eq_eulerian_orderedPairings n hm (profiles (n+1) hm k)

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianDiagonalPairing
