/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.KerzmanStein.ResolventJetRecurrence
public import CliffordAnalysis.Hardy.SzegoDiagonals.Coefficient.ChainIntegral

@[expose] public section

/-!
# Actual diagonal evaluation from resolvent jets

Right-multiplied Cauchy columns, diagonal jet pairings and their finite
resolvent expansions. The cap-integral identities are kept in their
original statement namespaces, after the genuine jet recurrence.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open InnerProductSpace ExistingRadialFamily ExistingCauchyColumn ExistingMovingKernel
open ExistingJetBounds ExistingParametricSchur ReproducingDifferentiation
open ExistingSmoothSurfaceVariation ExistingKernelSmoothness


/-- The actual Cauchy evaluation column multiplied on the right by a
fixed Clifford basis monomial, then transported to the sphere. -/
def radialRightCauchyColumn (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n + 1))) (t : Parameters) : CliffordSphereL2 (n + 1) :=
  radialBoundaryTransport (n + 1) hm Pprof t
    (mulRightL2 ((Pprof).domain (unitBallDomain (n + 1)) t)
      (euclideanCliffordMonomial (n + 1) T)
      (cauchyKernelL2 ((Pprof).domain (unitBallDomain (n + 1)) t) 0))

theorem radialRightCauchyColumn_smooth (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n + 1))) :
    ContDiffOn ℝ ∞ (radialRightCauchyColumn n hm Pprof T)
      (admissibleParameters (n + 1) hm Pprof) :=
  smooth_radialCauchyColumn_right n hm Pprof (euclideanCliffordMonomial (n + 1) T)

/-- The parameter derivative along the word `w` of the transported Cauchy column multiplied on
the right by the basis monomial `e_T`. -/
def rightCauchyJet (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n + 1))) (w : List (Fin 4)) (t : Parameters) :
    CliffordSphereL2 (n + 1) :=
  iterDirection coordinateDirection w (radialRightCauchyColumn n hm Pprof T) t

/-- A literal coordinate of the actual moving Szegő kernel diagonal. -/
def diagonalCoordinate (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n + 1))) (t : Parameters) : ℝ :=
  euclideanCliffordCoordinateEquiv (n + 1)
    (hypersurfaceSzegoKernel
      ((Pprof).domain (unitBallDomain (n + 1)) t) (by omega) 0 0) T

theorem diagonalCoordinate_smooth (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n + 1))) :
    ContDiffOn ℝ ∞ (diagonalCoordinate n hm Pprof T)
      (admissibleParameters (n + 1) hm Pprof) :=
  smoothOn_radialDiagonal n hm Pprof T

/-- The actual coordinate is its released real Hilbert-space pairing;
the boundary isometry preserves this pairing exactly. -/
theorem diagonalCoordinate_eq_inner (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n + 1))) (t : Parameters) :
    diagonalCoordinate n hm Pprof T t =
      inner ℝ (radialRightCauchyColumn n hm Pprof T t) (radialSzegoColumn n hm Pprof t) := by
  unfold diagonalCoordinate radialRightCauchyColumn radialSzegoColumn
  rw [(radialBoundaryTransport (n + 1) hm Pprof t).inner_map_map,
    hypersurfaceSzegoKernel, coord_cliffordInnerL2]

/-- Every actual mixed derivative of a diagonal coordinate is a finite
sum of pairings of the actual Cauchy and Szegő column jets. -/
theorem diagonalJet_pairing (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n + 1))) (w : List (Fin 4)) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm Pprof) :
    iterDirection coordinateDirection w (diagonalCoordinate n hm Pprof T) t =
      ((splits w).map (fun p =>
        inner ℝ (rightCauchyJet n hm Pprof T p.1 t) (szegoJet n hm Pprof p.2 t))).sum := by
  have hU := admissibleParameters_isOpen (n + 1) hm Pprof
  have hc := radialRightCauchyColumn_smooth n hm Pprof T
  have hs := radialSzegoColumn_smooth n hm Pprof
  have hp : EqOn (diagonalCoordinate n hm Pprof T)
      (fun s => innerSL ℝ (radialRightCauchyColumn n hm Pprof T s)
        (radialSzegoColumn n hm Pprof s)) (admissibleParameters (n + 1) hm Pprof) :=
    fun s _ => diagonalCoordinate_eq_inner n hm Pprof T s
  rw [iterDirection_congr_on hU hp coordinateDirection w ht]
  have hleft : ContDiffOn ℝ ∞
      (fun s => innerSL ℝ (radialRightCauchyColumn n hm Pprof T s))
      (admissibleParameters (n + 1) hm Pprof) :=
    (innerSL ℝ).contDiff.comp_contDiffOn hc
  rw [iterDirection_clm_apply hU hleft hs coordinateDirection w ht]
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [iterDirection_comp_clm hU hc coordinateDirection p.1 (innerSL ℝ) ht]
  rfl

/-- The fourth derivative in the original affine-line convention has
the same actual finite-pairing formula, without a factorial adjustment. -/
theorem fourth_mixedDiagonal_zero (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (T : Finset (Fin (n + 1))) :
    mixedDirectional fourDirections (diagonalCoordinate n hm Pprof T) 0 =
      ((splits [0, 1, 2, 3]).map (fun p =>
        inner ℝ (rightCauchyJet n hm Pprof T p.1 0) (szegoJet n hm Pprof p.2 0))).sum := by
  have ht := zero_mem_admissibleParameters (n + 1) hm Pprof
  have hdir := mixedDirectional_eq_iterDirection
    (admissibleParameters_isOpen (n + 1) hm Pprof) (diagonalCoordinate_smooth n hm Pprof T)
    coordinateDirection [0, 1, 2, 3] ht
  have he : mixedDirectional fourDirections (diagonalCoordinate n hm Pprof T) 0 =
      iterDirection coordinateDirection [0, 1, 2, 3] (diagonalCoordinate n hm Pprof T) 0 := by
    simpa only [fourDirections, List.map_cons, List.map_nil] using hdir
  exact he.trans (diagonalJet_pairing n hm Pprof T [0, 1, 2, 3] 0 ht)

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial


namespace CliffordAnalysis.SzegoDiagonals.ExistingResolventJets

open ExistingLocalizedFamilies ExistingCauchyColumn ExistingCauchyRegularity
open ExistingMovingKernel ExistingUniformKernel ExistingJetBounds
open ReproducingDifferentiation ExistingSmoothSurfaceVariation
open ExistingParametricSchur ExistingKernelJets

/-- The actual Cauchy evaluation column multiplied on the right by a
fixed Clifford basis monomial, then transported to the sphere. -/
def radialRightCauchyColumn (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (T : Finset (Fin (n + 1))) (t : Parameters) : CliffordSphereL2 (n + 1) :=
  radialBoundaryTransport (n + 1) hm k t
    (mulRightL2 ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t)
      (euclideanCliffordMonomial (n + 1) T)
      (cauchyKernelL2 ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t) 0))

theorem radialRightCauchyColumn_smooth (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (T : Finset (Fin (n + 1))) :
    ContDiffOn ℝ ∞ (radialRightCauchyColumn n hm k T)
      (admissibleParameters (n + 1) hm k) :=
  smooth_radialCauchyColumn_right n hm k (euclideanCliffordMonomial (n + 1) T)

/-- The parameter derivative along the word `w` of the transported Cauchy column multiplied on
the right by the basis monomial `e_T`, for the localized profile family of index `k`. -/
def rightCauchyJet (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (T : Finset (Fin (n + 1))) (w : List (Fin 4)) (t : Parameters) :
    CliffordSphereL2 (n + 1) :=
  iterDirection coordinateDirection w (radialRightCauchyColumn n hm k T) t

/-- A literal coordinate of the actual moving Szegő kernel diagonal. -/
def diagonalCoordinate (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (T : Finset (Fin (n + 1))) (t : Parameters) : ℝ :=
  euclideanCliffordCoordinateEquiv (n + 1)
    (hypersurfaceSzegoKernel
      ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t) (by omega) 0 0) T

theorem diagonalCoordinate_smooth (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (T : Finset (Fin (n + 1))) :
    ContDiffOn ℝ ∞ (diagonalCoordinate n hm k T)
      (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.diagonalCoordinate_smooth n hm (profiles (n+1) hm k) T

/-- The actual coordinate is its released real Hilbert-space pairing;
the boundary isometry preserves this pairing exactly. -/
theorem diagonalCoordinate_eq_inner (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (T : Finset (Fin (n + 1))) (t : Parameters) :
    diagonalCoordinate n hm k T t =
      inner ℝ (radialRightCauchyColumn n hm k T t) (radialSzegoColumn n hm k t) :=
  ExistingGeneralRadial.diagonalCoordinate_eq_inner n hm (profiles (n+1) hm k) T t

/-- Every actual mixed derivative of a diagonal coordinate is a finite
sum of pairings of the actual Cauchy and Szegő column jets. -/
theorem diagonalJet_pairing (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (T : Finset (Fin (n + 1))) (w : List (Fin 4)) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm k) :
    iterDirection coordinateDirection w (diagonalCoordinate n hm k T) t =
      ((splits w).map (fun p =>
        inner ℝ (rightCauchyJet n hm k T p.1 t) (szegoJet n hm k p.2 t))).sum :=
  ExistingGeneralRadial.diagonalJet_pairing n hm (profiles (n+1) hm k) T w t ht

/-- The fourth derivative in the original affine-line convention has
the same actual finite-pairing formula, without a factorial adjustment. -/
theorem fourth_mixedDiagonal_zero (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (T : Finset (Fin (n + 1))) :
    mixedDirectional fourDirections (diagonalCoordinate n hm k T) 0 =
      ((splits [0, 1, 2, 3]).map (fun p =>
        inner ℝ (rightCauchyJet n hm k T p.1 0) (szegoJet n hm k p.2 0))).sum :=
  ExistingGeneralRadial.fourth_mixedDiagonal_zero n hm (profiles (n+1) hm k) T

/-- The abstract mixed coefficient used by the counterexample criterion is
definitionally the fourth mixed derivative of the actual grade-four diagonal
coordinate for the concrete localized radial family. -/
theorem mixedCoefficient_eq_fourth_diagonal (n : ℕ) (hm : 4 ≤ n + 1)
    (k : ℕ) :
    mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
      (ExistingLocalizedFamilies.localizedBumpFamilies n hm) k =
    mixedDirectional fourDirections
      (diagonalCoordinate n hm k
        (ExistingClifford.firstFourBlade (n + 1) hm)) 0 := by
  rfl

/-- The exact mixed coefficient in the counterexample statement is a finite
sum of Hilbert-space pairings of actual operator and column derivatives.
The remaining fourth-variation problem is to identify this expression with
the explicit localized cap integral, not to justify its differentiation. -/
theorem mixedCoefficient_eq_actualJetPairings (n : ℕ) (hm : 4 ≤ n + 1)
    (k : ℕ) :
    mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
      (ExistingLocalizedFamilies.localizedBumpFamilies n hm) k =
      ((splits [0, 1, 2, 3]).map (fun p =>
        inner ℝ
          (rightCauchyJet n hm k
            (ExistingClifford.firstFourBlade (n + 1) hm) p.1 0)
          (szegoJet n hm k p.2 0))).sum := by
  rw [mixedCoefficient_eq_fourth_diagonal]
  exact fourth_mixedDiagonal_zero n hm k
    (ExistingClifford.firstFourBlade (n + 1) hm)

/-- First resolvent expansion of the *actual* fourth diagonal derivative.
Every Szegő-column jet in the outer fourth-order pairing is replaced by
its Cauchy-column jet and an explicit sum of nonempty operator words.
This is an identity of the actual kernel, without a formal shape identity
or an assumed cap-chain cancellation. -/
theorem mixedCoefficient_eq_expandedActualJetPairings (n : ℕ)
    (hm : 4 ≤ n + 1) (k : ℕ) :
    mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
      (ExistingLocalizedFamilies.localizedBumpFamilies n hm) k =
      ((splits [0, 1, 2, 3]).map (fun p =>
        inner ℝ
          (rightCauchyJet n hm k
            (ExistingClifford.firstFourBlade (n + 1) hm) p.1 0)
          (cauchyJet n hm k p.2 0 +
            ((activeSplits p.2).map (fun q =>
              operatorJet n hm k q.1 0 (szegoJet n hm k q.2 0))).sum))).sum := by
  rw [mixedCoefficient_eq_actualJetPairings]
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [szegoJet_zero_recurrence]

/-- A closed, finite fourth-order resolvent expansion of the actual
grade-four diagonal coefficient. The right side uses only actual Cauchy
jets and actual Kerzman–Stein operator jets; no Szegő jets remain. -/
theorem mixedCoefficient_eq_finiteResolvedPairings (n : ℕ)
    (hm : 4 ≤ n + 1) (k : ℕ) :
    mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
      (ExistingLocalizedFamilies.localizedBumpFamilies n hm) k =
      ((splits [0, 1, 2, 3]).map (fun p =>
        inner ℝ
          (rightCauchyJet n hm k
            (ExistingClifford.firstFourBlade (n + 1) hm) p.1 0)
          (finiteResolvedJet n hm k 5 p.2))).sum := by
  rw [mixedCoefficient_eq_actualJetPairings]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hlen := splits_length hp
  rw [szegoJet_eq_finiteResolvedJet n hm k 5 p.2 (by simp at hlen; omega)]

/-- An explicit formulation of the only remaining analytic identification:
the actual fourth-order Hilbert-space jet pairings must equal the separately
verified differentiated-cap integral at every cap width. -/
def HasActualJetPairingCapIdentity (n : ℕ) (hm : 4 ≤ n + 1) : Prop :=
  ∀ k : ℕ,
    ((splits [0, 1, 2, 3]).map (fun p =>
      inner ℝ
        (rightCauchyJet n hm k
          (ExistingClifford.firstFourBlade (n + 1) hm) p.1 0)
        (szegoJet n hm k p.2 0))).sum =
      ExistingCapIntegral.localizedCapIntegral hm
        ((sphereMeasure (n + 1)).real Set.univ)
        (ExistingCenters.sphereInDimension (n + 1) hm) k

/-- Eliminating the original fourth-variation admission is exactly equivalent
to proving the actual operator-jet/cap-chain identity above. No shape-calculus
assumptions or admitted identities are used by this reduction. -/
theorem fourthVariationIdentity_iff_actualJetPairingCapIdentity
    (n : ℕ) (hm : 4 ≤ n + 1) :
    ExistingLocalizedFamilies.HasFourthVariationIntegralIdentity n hm ↔
      HasActualJetPairingCapIdentity n hm := by
  unfold ExistingLocalizedFamilies.HasFourthVariationIntegralIdentity
    HasActualJetPairingCapIdentity
  constructor
  · intro h k
    rw [← mixedCoefficient_eq_actualJetPairings]
    exact h k
  · intro h k
    rw [mixedCoefficient_eq_actualJetPairings]
    exact h k

/-- The remaining mathematical identity, now expressed entirely as a
finite, actual Cauchy/operator resolvent calculation against the already
verified explicit differentiated-chain integral. The definition contains no
Szegő-column jets and uses no admitted proof. -/
def HasFiniteResolvedChainIdentity (n : ℕ) (hm : 4 ≤ n + 1) : Prop :=
  ∀ k : ℕ,
    ((splits [0, 1, 2, 3]).map (fun p =>
      inner ℝ
        (rightCauchyJet n hm k
          (ExistingClifford.firstFourBlade (n + 1) hm) p.1 0)
        (finiteResolvedJet n hm k 5 p.2))).sum =
      ExistingChainIntegral.localizedChainIntegral hm
        ((sphereMeasure (n + 1)).real Set.univ) k

/-- Once the concrete finite resolvent chains are identified with the
differentiated Clifford chains, the original fourth variation follows
without any further analytic assumption or limit argument. -/
theorem fourthVariationIdentity_of_finiteResolvedChainIdentity
    (n : ℕ) (hm : 4 ≤ n + 1)
    (hchain : HasFiniteResolvedChainIdentity n hm) :
    ExistingLocalizedFamilies.HasFourthVariationIntegralIdentity n hm := by
  intro k
  rw [mixedCoefficient_eq_finiteResolvedPairings]
  exact (hchain k).trans
    (ExistingChainIntegral.localizedChainIntegral_eq_capIntegral hm
      ((sphereMeasure (n + 1)).real Set.univ) k)

/-- Conversely, the admitted exact fourth variation entails precisely the
same finite resolvent-chain identity. This pins down the mathematical gap
without replacing it with a stronger or unrelated hypothesis. -/
theorem finiteResolvedChainIdentity_of_fourthVariationIdentity
    (n : ℕ) (hm : 4 ≤ n + 1)
    (hidentity : ExistingLocalizedFamilies.HasFourthVariationIntegralIdentity n hm) :
    HasFiniteResolvedChainIdentity n hm := by
  intro k
  rw [← mixedCoefficient_eq_finiteResolvedPairings]
  exact (hidentity k).trans
    (ExistingChainIntegral.localizedChainIntegral_eq_capIntegral hm
      ((sphereMeasure (n + 1)).real Set.univ) k).symm

theorem fourthVariationIdentity_iff_finiteResolvedChainIdentity
    (n : ℕ) (hm : 4 ≤ n + 1) :
    ExistingLocalizedFamilies.HasFourthVariationIntegralIdentity n hm ↔
      HasFiniteResolvedChainIdentity n hm :=
  ⟨finiteResolvedChainIdentity_of_fourthVariationIdentity n hm,
    fourthVariationIdentity_of_finiteResolvedChainIdentity n hm⟩

end CliffordAnalysis.SzegoDiagonals.ExistingResolventJets
