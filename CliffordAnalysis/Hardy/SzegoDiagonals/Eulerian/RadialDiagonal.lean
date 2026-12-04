/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Symmetry.ExponentialSymmetryCore

@[expose] public section

/-!
# All-subset Eulerian reconstruction and actual fourth diagonal

Reconstruct every genuine transported subset derivative using the
rapid-Hardy Eulerian recurrence plus the explicit first transport
corrections. Both differentiated test identities determine the
reconstruction uniquely. The actual Cauchy evaluation has its own
differentiated cancellation identity, which eliminates all corrections
from the fourth mixed diagonal derivative. This proves the exact
24-chain representation for arbitrary nonnegative separated smooth
profiles, and specializes it to small positive exponential widths.

The remaining task is evaluating those chains by the ordered Abel
integrals for the supplied profile marginals.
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

open Metric ExistingPaperExponentialCaps ExistingPaperExponentialSymmetry
open ExistingPaperEqualAmplitude ExistingPaperDiagonalForm ExistingCenters ExistingClifford CapCoefficient

theorem exponentialProfiles_separated (m : ℕ) (hm : 4 ≤ m) {δ : ℝ}
    (hδ : 0 < δ) (hsmall : δ ≤ 1/2) :
    SeparatedProfileAssumptions (exponentialProfiles (ExistingCenters.sphereInDimension m hm) δ hδ) where
  nonneg := fun _i x => exponentialProfile_nonneg _ δ x
  disjoint := fun _ _ hij => exponentialProfiles_disjoint m hm hδ hsmall hij

/-- The new exponential family has the actual transported Cauchy-column
smoothness, at every fixed positive width, on its own admissible set. -/
theorem smooth_exponentialCauchyColumn (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ) :
    let P := ExistingPaperExponentialCaps.exponentialProfiles
      (ExistingCenters.sphereInDimension (n+1) hm) δ hδ
    ContDiffOn ℝ ∞ (radialCauchyColumn n hm P) (admissibleParameters (n+1) hm P) :=
  smooth_radialCauchyColumn n hm _

/-- The actual grade-four coordinate of the exponential family is
smooth on the entire admissible parameter region at each positive width. -/
theorem smoothOn_exponentialGradeFour (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ) :
    let P := exponentialProfiles (sphereInDimension (n+1) hm) δ hδ
    ContDiffOn ℝ ∞ (exponentialGradeFour n hm δ hδ)
      (admissibleParameters (n+1) hm P) := by
  exact smoothOn_radialDiagonal n hm _ (firstFourBlade (n+1) hm)

/-- The open admissible region contains an amplitude ball of actual
kernel-coordinate smoothness. No shape-regularity hypothesis remains. -/
theorem exists_exponentialGradeFour_smooth_ball (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧
      ContDiffOn ℝ ∞ (exponentialGradeFour n hm δ hδ) (ball 0 R) := by
  let P := exponentialProfiles (sphereInDimension (n+1) hm) δ hδ
  obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp
    (admissibleParameters_isOpen (n+1) hm P) 0
    (zero_mem_admissibleParameters (n+1) hm P)
  exact ⟨R,hR,(smoothOn_exponentialGradeFour n hm δ hδ).mono hsub⟩

/-- Unconditional equal-amplitude ratio limit to the actual mixed
derivative of the exponential family. Identifying that derivative
with the explicit positive cap integral is the remaining step. -/
theorem exponential_equalAmplitude_ratio_limit (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun s : ℝ => exponentialGradeFour n hm δ hδ (equalAmplitude s) / s^4)
      (𝓝[>] 0) (𝓝 (mixedDirectional fourDirections (exponentialGradeFour n hm δ hδ) 0)) := by
  obtain ⟨R,hR,hf⟩ := exists_exponentialGradeFour_smooth_ball n hm δ hδ
  exact exponential_equalAmplitude_ratio_of_smooth n hm δ hδ hR hf

/-- The fixed-width conclusion now requires only the actual mixed
derivative identity and the positivity of its explicit integral. -/
theorem exponential_counterexample_of_mixed_identity (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ)
    (hid : mixedDirectional fourDirections (exponentialGradeFour n hm δ hδ) 0 =
      exponentialCapIntegral (n+1) hm ((sphereMeasure (n+1)).real univ) δ)
    (hc : 0 < exponentialCapIntegral (n+1) hm ((sphereMeasure (n+1)).real univ) δ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      let t := equalAmplitude s
      let D := exponentialDomain (n+1) hm δ hδ t
      ((exponentialProfiles (sphereInDimension (n+1) hm) δ hδ).lipSum t : ℝ) < 1 ∧
      StrictConvex ℝ (closure D.inner) ∧
      (0 : EuclideanPoint (n+1)) ∈ domainInner D ∧
      ∃ a b : ℝ, 0 < b ∧ b < a ∧ b = exponentialGradeFour n hm δ hδ t ∧
        1 / D.surfaceMeasure.real D.boundary ≤ a-b ∧
        exponentialDiagonal n hm δ hδ t =
          a • (1 : EuclideanCliffordAlgebra (n+1)) + b • bladeFour (n+1) hm := by
  obtain ⟨R,hR,hf⟩ := exists_exponentialGradeFour_smooth_ball n hm δ hδ
  exact exponential_counterexample_of_variation n hm δ hδ hR hf hid hc

/-- The fourth actual grade-four derivative for the exponential profile
is the 24-chain rapid-Hardy expression, with no further shape premise.
The profile separation follows from the previously proved cap geometry. -/
theorem exponential_mixedDerivative_eq_orderedPairings
    (n : ℕ) (hm : 4 ≤ n+1) (δ : ℝ) (hδ : 0 < δ) (hsmall : δ ≤ 1/2) :
    let Pprof := ExistingPaperExponentialCaps.exponentialProfiles
      (ExistingCenters.sphereInDimension (n+1) hm) δ hδ
    mixedDirectional fourDirections
      (ExistingPaperExponentialSymmetry.exponentialGradeFour n hm δ hδ) 0 =
      (FiniteCoefficient.orders.map (fun o =>
        cauchyEvaluation n hm Pprof (ExistingClifford.firstFourBlade (n+1) hm) 0
          (OrderedVariation.orderedChain (rapidEulerianL n hm Pprof) (ballRapid n) o).1)).sum := by
  let Pprof := ExistingPaperExponentialCaps.exponentialProfiles
    (ExistingCenters.sphereInDimension (n+1) hm) δ hδ
  let : SeparatedProfileAssumptions Pprof := exponentialProfiles_separated (n+1) hm hδ hsmall
  exact mixedDiagonal_eq_eulerian_orderedPairings n hm Pprof

/-! ## Compatibility with the original plateau construction

These identities identify the two actual-domain implementations at the
plateau profiles, before replacing any of the original public declarations
by specializations. In particular, equality of recursively defined jets
follows from their equations, not an assumed identification of kernels.
-/

theorem plateau_boundaryTransport_eq (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) :
    radialBoundaryTransport m hm (ExistingLocalizedFamilies.profiles m hm k) t =
      ExistingCauchyColumn.radialBoundaryTransport m hm k t := by
  rfl

theorem plateau_szegoColumn_eq (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) :
    radialSzegoColumn n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) =
      ExistingResolventJets.radialSzegoColumn n hm k := by
  funext t
  unfold radialSzegoColumn ExistingResolventJets.radialSzegoColumn
  rw [plateau_boundaryTransport_eq]

theorem plateau_capMultiplier_eq (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) :
    capMultiplier n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) i =
      ExistingEulerianTransportCorrection.capMultiplier n hm k i := by
  rfl

theorem plateau_eulerianL_eq (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (f : CliffordSphereL2 (n+1)) (hf : RapidHardy (n+1) f) :
    eulerianL n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) i f hf =
      ExistingEulerianDegreeRecurrence.eulerianL n hm k i f hf := by
  rfl

theorem plateau_rapidEulerianL_eq (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) :
    rapidEulerianL n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) i =
      ExistingEulerianSubsetRecurrence.rapidEulerianL n hm k i := by
  rfl

theorem plateau_subsetEulerianJet_eq (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (J : Finset (Fin 4)) :
    subsetEulerianJet n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) J =
      ExistingEulerianSubsetRecurrence.subsetEulerianJet n hm k J := by
  rfl

theorem plateau_transportCorrection_eq (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (i : Fin 4) (f : Rapid (n+1)) :
    transportCorrection n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) i f =
      ExistingEulerianSubsetRecurrence.transportCorrection n hm k i f := by
  rfl

theorem plateau_reconstructedTransportedJet_eq (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (J : Finset (Fin 4)) :
    reconstructedTransportedJet n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) J =
      ExistingEulerianSubsetRecurrence.reconstructedTransportedJet n hm k J := by
  rfl

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial
