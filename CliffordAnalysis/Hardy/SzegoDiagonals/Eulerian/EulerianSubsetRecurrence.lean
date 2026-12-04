/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Eulerian.EulerianTransportSupportCore

@[expose] public section

/-!
# Eulerian subset recurrence on the genuine rapid Hardy domain

Construct the entire finite family by the actual L_i operators on
the intersection of finite spectral domains. The transported candidate
is x_J + sum_{i in J} M_i(N+n/2)x_{J.erase i}. All cross-cap terms
in the first derivatives of both ordinary and normal tests vanish.

The resulting candidate satisfies the same two actual differentiated
test equations as the genuine transported Szegő jets. Homogeneous
polynomial and normal polynomial tests suffice by the complete
orthogonal spherical decomposition. Thus the third and fourth
corrected jets are identified without assuming any exterior extension
of a rapid Hardy vector or higher norm regularity of a moving kernel.

Source candidates: compilation and transitive axiom audit required.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianSubsetRecurrence

open ExistingEulerianTransportSupport ExistingEulerianDegreeRecurrence
open ExistingEulerianTransportCorrection ExistingSmoothMultiplierDegree
open ExistingSecondEulerianJet ExistingMonogenicReproduction ExistingAbelRegularity
open ExistingLocalizedFamilies ExistingRadialFamily ExistingCauchyRegularity
open ExistingResolventJets ExistingCauchyColumn ExistingSmoothSurfaceVariation
open ExistingRadialPairing RadialGramDensity ReproducingDifferentiation
open OrderedVariation

/-- A genuine algebraic submodule; no normed-space boundedness of N
on L² is postulated. -/
def rapidSpace (m : ℕ) : Submodule ℝ (CliffordSphereL2 m) where
  carrier := {f | RapidHardy m f}
  zero_mem' := ⟨(hardyL2 m).zero_mem,fun s => (diagonalDomain _ _).zero_mem⟩
  add_mem' := by
    intro f g hf hg
    exact RapidHardy.add hf hg
  smul_mem' := by
    intro a f hf
    exact RapidHardy.smul hf a

/-- The rapid Hardy functions on the sphere, those in every finite degree domain, as a type. -/
abbrev Rapid (m : ℕ) := rapidSpace m

theorem rapid_mem {m : ℕ} (f : Rapid m) : RapidHardy m f.1 := f.2

theorem shiftedDegree_zero_zero (m : ℕ)
    (h : (0 : CliffordSphereL2 m) ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m 1)) :
    shiftedDegree 0 0 h = 0 := by
  apply eq_of_starProjection_eq sphericalDiracPiece_isHilbertSum
  intro a
  simp only [starProjection_shiftedDegree,map_zero,smul_zero]

theorem shiftedDegree_add {m : ℕ} (c : ℝ) (f g : CliffordSphereL2 m)
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m 1))
    (hg : g ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m 1))
    (hfg : f+g ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m 1)) :
    shiftedDegree c (f+g) hfg = shiftedDegree c f hf + shiftedDegree c g hg := by
  apply eq_of_starProjection_eq sphericalDiracPiece_isHilbertSum
  intro a
  simp only [starProjection_shiftedDegree,map_add,smul_add]

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianSubsetRecurrence

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingAbelRegularity ExistingEulerianTransportCorrection
open ExistingEulerianDegreeRecurrence ExistingEulerianSubsetRecurrence
open ExistingSmoothMultiplierDegree
open ExistingMonogenicReproduction ExistingSecondEulerianJet

/-- The first Eulerian operator of the `i`-th cap of `P`, as an additive endomorphism of the rapid
Hardy functions. -/
def rapidEulerianL (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) :
    Rapid (n+1) →+ Rapid (n+1) where
  toFun := fun f => ⟨eulerianL n hm Pprof i f.1 (rapid_mem f),
    rapidHardy_eulerianL n hm Pprof i f.1 (rapid_mem f)⟩
  map_zero' := by
    apply Subtype.ext
    have hf : RapidHardy (n+1) (0 : CliffordSphereL2 (n+1)) :=
      ⟨(hardyL2 (n+1)).zero_mem, fun s => (diagonalDomain _ _).zero_mem⟩
    change eulerianL n hm Pprof i 0 hf = 0
    simp only [eulerianL, projectedCapMultiplier, map_zero,
      shiftedDegree_zero_zero, smul_zero, add_zero]
  map_add' := by
    intro f g
    apply Subtype.ext
    have hfg : RapidHardy (n+1) (f.1+g.1) :=
      (rapid_mem f).add (rapid_mem g)
    change eulerianL n hm Pprof i (f.1+g.1) hfg =
      eulerianL n hm Pprof i f.1 (rapid_mem f) + eulerianL n hm Pprof i g.1 (rapid_mem g)
    let p := projectedCapMultiplier n hm Pprof i
    have hp (z : Rapid (n+1)) :
        RapidHardy (n+1) (p z.1) :=
      rapidHardy_projectedCapMultiplier n hm Pprof i z.1 (rapid_mem z)
    have hsum := shiftedDegree_add 0 (p f.1) (p g.1)
      ((hp f).2 1) ((hp g).2 1) (((hp f).add (hp g)).2 1)
    have hfg' := shiftedDegree_add 0 f.1 g.1
      ((rapid_mem f).2 1) ((rapid_mem g).2 1) (hfg.2 1)
    simp only [p, projectedCapMultiplier] at hsum
    simp only [eulerianL, projectedCapMultiplier, map_add, smul_add, hsum, hfg']
    ; abel

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianSubsetRecurrence

open ExistingEulerianTransportSupport ExistingEulerianDegreeRecurrence
open ExistingEulerianTransportCorrection ExistingSmoothMultiplierDegree
open ExistingSecondEulerianJet ExistingMonogenicReproduction ExistingAbelRegularity
open ExistingLocalizedFamilies ExistingRadialFamily ExistingCauchyRegularity
open ExistingResolventJets ExistingCauchyColumn ExistingSmoothSurfaceVariation
open ExistingRadialPairing RadialGramDensity ReproducingDifferentiation
open OrderedVariation

/-- Additive realization of the exact Eulerian operator on RapidHardy.
This is the domain required by the existing finite OrderedVariation
theorem; it is not an additive extension of N to arbitrary L². -/
def rapidEulerianL (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) :
    Rapid (n+1) →+ Rapid (n+1) :=
  ExistingGeneralRadial.rapidEulerianL n hm (profiles (n+1) hm k) i

/-- The constant Szegő column `|Sⁿ|⁻¹` of the unit ball at the origin, as a rapid Hardy function. -/
def ballRapid (n : ℕ) : Rapid (n+1) :=
  ⟨sphereRestrictL2 (n+1) (CliffordPolynomial.ofClifford (ballKernelConstant n)),
    by
      have h : sphereRestrictL2 (n+1) (CliffordPolynomial.ofClifford (ballKernelConstant n)) ∈
          sphericalDiracPiece (n+1) (.inl 0) :=
        sphereRestrictL2_ofClifford_mem _
      exact ⟨sphericalMonogenicL2_le_hardyL2 0 h,fun s =>
        mem_diagonalDomain_of_mem sphericalDiracPiece_isHilbertSum.OrthogonalFamily
          (degreeWeight (n+1) s) h⟩⟩

theorem ballRapid_eq_actual (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) :
    (ballRapid n).1 = radialSzegoColumn n hm k 0 := by
  rw [radialSzegoColumn_zero_eq_constantTest]
  have h : cliffordPolynomialRealize (n+1)
      (CliffordPolynomial.ofClifford (ballKernelConstant n)) =
      fun _ => ballKernelConstant n := by
    funext x
    simp [CliffordPolynomial.ofClifford,cliffordPolynomialRealize_tmul]
  rw [← h,radialMonogenicTest_zero_polynomial] ; rfl

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianSubsetRecurrence

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingEulerianTransportCorrection
open ExistingEulerianSubsetRecurrence ReproducingDifferentiation OrderedVariation

/-- Well-founded recursion on the true subset cardinality. -/
def subsetEulerianJet (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (J : Finset (Fin 4)) : Rapid (n+1) :=
  if J.Nonempty then
    -∑ i ∈ J.attach, rapidEulerianL n hm Pprof i.1
      (subsetEulerianJet n hm Pprof (J.erase i.1))
  else ballRapid n
termination_by J.card
decreasing_by exact Finset.card_erase_lt_of_mem i.2

theorem subsetEulerianJet_empty (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) :
    subsetEulerianJet n hm Pprof ∅ = ballRapid n := by
  rw [subsetEulerianJet] ; simp

theorem subsetEulerianJet_recurrence (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) :
    OrderedVariation.Recurrence (rapidEulerianL n hm Pprof) (subsetEulerianJet n hm Pprof) := by
  intro J hJ
  rw [subsetEulerianJet,ite_eq_left hJ]
  rw [Finset.sum_attach J (fun i =>
    rapidEulerianL n hm Pprof i (subsetEulerianJet n hm Pprof (J.erase i)))]

/-- The half-density first transport correction is defined on
the actual finite degree domain of the rapid input. -/
def transportCorrection (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4)
    (f : Rapid (n+1)) : CliffordSphereL2 (n+1) :=
  capMultiplier n hm Pprof i (shiftedDegree ((n : ℝ)/2) f.1 ((rapid_mem f).2 1))

/-- The transported jet over a set `J` of caps of `P`: the subset Eulerian jet plus, for each `i ∈
J`, the transport correction of cap `i` applied to the jet over `J \ {i}`. -/
def reconstructedTransportedJet (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (J : Finset (Fin 4)) : CliffordSphereL2 (n+1) :=
  (subsetEulerianJet n hm Pprof J).1 +
    ∑ i ∈ J, transportCorrection n hm Pprof i (subsetEulerianJet n hm Pprof (J.erase i))

/-- Generic cross-cap elimination for any linear test derivative
that annihilates the range of every other cap multiplier. -/
theorem derivative_reconstructed_eq (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (i : Fin 4) (J : Finset (Fin 4)) (hi : i ∉ J)
    (D : CliffordSphereL2 (n+1) →L[ℝ] ℝ)
    (hD : ∀ j : Fin 4, i ≠ j → ∀ f, D (capMultiplier n hm Pprof j f) = 0) :
    D (reconstructedTransportedJet n hm Pprof J) =
      D (subsetEulerianJet n hm Pprof J).1 := by
  exact map_reconstruction_eq (fun K => (subsetEulerianJet n hm Pprof K).1)
    (reconstructedTransportedJet n hm Pprof)
    (fun j K => transportCorrection n hm Pprof j (subsetEulerianJet n hm Pprof K))
    (fun _ => rfl) i J hi D.toLinearMap.toAddMonoidHom (fun j hj _ => hD j hj _)

/-- Apply the actual test functional to the reconstructed subset.
All first-transport contributions combine with the corresponding
first-test derivative on the corrected lower subset. -/
theorem reconstructed_pairing_reduce (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (J : Finset (Fin 4))
    (A : CliffordSphereL2 (n+1) →L[ℝ] ℝ)
    (D : Fin 4 → CliffordSphereL2 (n+1) →L[ℝ] ℝ)
    (hD : ∀ i j : Fin 4, i ≠ j → ∀ f, D i (capMultiplier n hm Pprof j f) = 0) :
    A (reconstructedTransportedJet n hm Pprof J) +
      (∑ i ∈ J, D i (reconstructedTransportedJet n hm Pprof (J.erase i))) =
      A (subsetEulerianJet n hm Pprof J).1 +
        ∑ i ∈ J, (A (transportCorrection n hm Pprof i
            (subsetEulerianJet n hm Pprof (J.erase i))) +
          D i (subsetEulerianJet n hm Pprof (J.erase i)).1) := by
  exact reconstruction_pairing_reduce (fun K => (subsetEulerianJet n hm Pprof K).1)
    (reconstructedTransportedJet n hm Pprof)
    (fun j K => transportCorrection n hm Pprof j (subsetEulerianJet n hm Pprof K))
    (fun _ => rfl) J A.toLinearMap.toAddMonoidHom
    (fun i => (D i).toLinearMap.toAddMonoidHom) (fun i j hij _ => hD i j hij _)

open ExistingAbelRegularity ExistingSecondEulerianJet
open ExistingSmoothMultiplierDegree ExistingMonogenicReproduction
open ExistingCauchyColumn ExistingSmoothSurfaceVariation ExistingRadialPairing
open ExistingKernelSmoothness ExistingTransportedTests RadialGramDensity


theorem ballRapid_eq_actual (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) :
    (ballRapid n).1 = radialSzegoColumn n hm Pprof 0 := by
  rw [radialSzegoColumn_zero_eq_constantTest]
  have h : cliffordPolynomialRealize (n+1)
      (CliffordPolynomial.ofClifford (ballKernelConstant n)) =
      fun _ => ballKernelConstant n := by
    funext x
    simp [CliffordPolynomial.ofClifford,cliffordPolynomialRealize_tmul]
  rw [← h,radialMonogenicTest_zero_polynomial] ; rfl

theorem reconstructedTransportedJet_empty (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) :
    reconstructedTransportedJet n hm Pprof ∅ =
      kernelJet coordinateDirection (radialSzegoColumn n hm Pprof) 0 ∅ := by
  simp [reconstructedTransportedJet,subsetEulerianJet_empty,
    kernelJet,indices,iterDirection]
  exact ballRapid_eq_actual n hm Pprof

/-- A fixed homogeneous polynomial test sees exactly the degree-d
matrix element of the genuine Eulerian operator. -/
theorem ordinary_transport_pairing_eulerianL
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4)
    (d : ℕ) (Q : CliffordPolynomial (n+1))
    (hQ : Q ∈ homogeneousMonogenicSubmodule (n+1) d) (f : Rapid (n+1)) :
    inner ℝ (radialMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) Q) 0)
        (transportCorrection n hm Pprof i f) +
      direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialMonogenicTest n hm Pprof
          (cliffordPolynomialRealize (n+1) Q) t)) 0 f.1 =
      inner ℝ (radialMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) Q) 0)
        (rapidEulerianL n hm Pprof i f).1 := by
  let p := sphereRestrictL2 (n+1) Q
  let K := sphericalDiracPiece (n+1) (.inl d)
  have hp : p ∈ K := ⟨Q,hQ,rfl⟩
  have hproj (z : CliffordSphereL2 (n+1)) :
      inner ℝ p (K.starProjection z) = inner ℝ p z := by
    rw [← K.inner_starProjection_left_eq_right,K.starProjection_eq_self_iff.mpr hp]
  rw [radialMonogenicTest_zero_polynomial,
    ordinary_derivative_homogeneous n hm Pprof i d Q hQ]
  change inner ℝ p (transportCorrection n hm Pprof i f) +
      ((d : ℝ)+(n : ℝ)/2) * inner ℝ p (capMultiplier n hm Pprof i f.1) =
    inner ℝ p (eulerianL n hm Pprof i f.1 (rapid_mem f))
  rw [← hproj (eulerianL n hm Pprof i f.1 (rapid_mem f))]
  change _ = inner ℝ p ((sphericalDiracPiece (n+1) (.inl d)).starProjection
    (eulerianL n hm Pprof i f.1 (rapid_mem f)))
  rw [starProjection_eulerianL_inl,inner_add_right,real_inner_smul_right]
  change _ = ((d : ℝ)+(n : ℝ)) * inner ℝ p
    (K.starProjection (capMultiplier n hm Pprof i f.1)) +
    inner ℝ p (K.starProjection
      (capMultiplier n hm Pprof i (shiftedDegree 0 f.1 ((rapid_mem f).2 1))))
  rw [hproj,hproj,transportCorrection,shiftedDegree_eq_add,map_add,map_smul,
    inner_add_right,real_inner_smul_right]
  ring

theorem normal_pairing_rapid_zero
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (d : ℕ)
    (Q : CliffordPolynomial (n+1)) (hQ : Q ∈ homogeneousMonogenicSubmodule (n+1) d)
    (f : Rapid (n+1)) :
    inner ℝ (radialNormalMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) Q) 0) f.1 = 0 := by
  exact (mem_hardyL2_iff_homogeneous_normal_pairings n hm Pprof f.1).1
    (rapid_mem f).1 d Q hQ

/-- Both actual differentiated test identities hold for the reconstructed
family. Only homogeneous ordinary tests are needed; no density
assumption beyond the released complete spherical decomposition. -/
theorem reconstructed_ordinary_recurrence
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof] (d : ℕ)
    (Q : CliffordPolynomial (n+1)) (hQ : Q ∈ homogeneousMonogenicSubmodule (n+1) d)
    (J : Finset (Fin 4)) (hJ : J.Nonempty) :
    (innerSL ℝ (radialMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) Q) 0))
      (reconstructedTransportedJet n hm Pprof J) +
      ∑ i ∈ J, direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialMonogenicTest n hm Pprof
          (cliffordPolynomialRealize (n+1) Q) t)) 0
          (reconstructedTransportedJet n hm Pprof (J.erase i)) = 0 := by
  let A := fun t => innerSL ℝ (radialMonogenicTest n hm Pprof
    (cliffordPolynomialRealize (n+1) Q) t)
  let D := fun i => direction (coordinateDirection i) A 0
  have hD : ∀ i j : Fin 4, i ≠ j → ∀ f, D i (capMultiplier n hm Pprof j f) = 0 :=
    fun i j hij f => ordinary_derivative_capMultiplier_zero n hm Pprof i j hij d Q hQ f
  change A 0 (reconstructedTransportedJet n hm Pprof J) +
    (∑ i ∈ J, D i (reconstructedTransportedJet n hm Pprof (J.erase i))) = 0
  rw [reconstructed_pairing_reduce n hm Pprof J (A 0) D hD]
  have hsum :
      (∑ i ∈ J, (A 0 (transportCorrection n hm Pprof i
        (subsetEulerianJet n hm Pprof (J.erase i))) +
        D i (subsetEulerianJet n hm Pprof (J.erase i)).1)) =
      ∑ i ∈ J, A 0 (rapidEulerianL n hm Pprof i
        (subsetEulerianJet n hm Pprof (J.erase i))).1 := by
    apply Finset.sum_congr rfl
    intro i hi
    exact ordinary_transport_pairing_eulerianL n hm Pprof i d Q hQ _
  rw [hsum]
  have hrec := subsetEulerianJet_recurrence n hm Pprof J hJ
  have hx := congrArg (fun f : Rapid (n+1) => f.1) hrec
  change (subsetEulerianJet n hm Pprof J).1 =
    -(∑ i ∈ J, rapidEulerianL n hm Pprof i (subsetEulerianJet n hm Pprof (J.erase i))).1 at hx
  have hx' : (subsetEulerianJet n hm Pprof J).1 =
      -∑ i ∈ J, (rapidEulerianL n hm Pprof i (subsetEulerianJet n hm Pprof (J.erase i))).1 := by
    simpa only [Submodule.coe_neg,Submodule.coe_sum] using hx
  rw [hx',map_neg,map_sum,neg_add_cancel]

theorem reconstructed_normal_recurrence
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof] (d : ℕ)
    (Q : CliffordPolynomial (n+1)) (hQ : Q ∈ homogeneousMonogenicSubmodule (n+1) d)
    (J : Finset (Fin 4)) :
    (innerSL ℝ (radialNormalMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) Q) 0))
      (reconstructedTransportedJet n hm Pprof J) +
      ∑ i ∈ J, direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialNormalMonogenicTest n hm Pprof
          (cliffordPolynomialRealize (n+1) Q) t)) 0
          (reconstructedTransportedJet n hm Pprof (J.erase i)) = 0 := by
  let A := fun t => innerSL ℝ (radialNormalMonogenicTest n hm Pprof
    (cliffordPolynomialRealize (n+1) Q) t)
  let D := fun i => direction (coordinateDirection i) A 0
  have hD : ∀ i j : Fin 4, i ≠ j → ∀ f, D i (capMultiplier n hm Pprof j f) = 0 :=
    fun i j hij f => normal_derivative_capMultiplier_zero n hm Pprof i j hij Q f
  change A 0 (reconstructedTransportedJet n hm Pprof J) +
    (∑ i ∈ J, D i (reconstructedTransportedJet n hm Pprof (J.erase i))) = 0
  rw [reconstructed_pairing_reduce n hm Pprof J (A 0) D hD]
  have hz : A 0 (subsetEulerianJet n hm Pprof J).1 = 0 :=
    normal_pairing_rapid_zero n hm Pprof d Q hQ _
  have hsum : (∑ i ∈ J, (A 0 (transportCorrection n hm Pprof i
      (subsetEulerianJet n hm Pprof (J.erase i))) +
      D i (subsetEulerianJet n hm Pprof (J.erase i)).1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    let f := subsetEulerianJet n hm Pprof (J.erase i)
    have h := normal_derivative_degreeDomain n hm Pprof i Q
      ((mem_homogeneousMonogenicSubmodule Q).mp hQ).2 f.1 (rapid_mem f).1 ((rapid_mem f).2 1)
    change D i f.1 + A 0 (transportCorrection n hm Pprof i f) = 0 at h
    exact (add_comm _ _).trans h
  rw [hz,hsum,add_zero]

/-- Genuine all-subset identification: the reconstructed jets are the
actual derivatives of the moving Szegő column. This includes all four
third-order subsets and the full fourth-order subset. -/
theorem reconstructedTransportedJet_eq_actual
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof] (J : Finset (Fin 4)) :
    reconstructedTransportedJet n hm Pprof J =
      kernelJet coordinateDirection (radialSzegoColumn n hm Pprof) 0 J := by
  let X := reconstructedTransportedJet n hm Pprof
  let Y := kernelJet coordinateDirection (radialSzegoColumn n hm Pprof) 0
  let T := Σ d : ℕ, {Q : CliffordPolynomial (n+1) // Q ∈ homogeneousMonogenicSubmodule (n+1) d}
  let A : T → Parameters → CliffordSphereL2 (n+1) →L[ℝ] ℝ := fun a t =>
    innerSL ℝ (radialMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) a.2.1) t)
  let B : T → Parameters → CliffordSphereL2 (n+1) →L[ℝ] ℝ := fun a t =>
    innerSL ℝ (radialNormalMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) a.2.1) t)
  refine subset_jets_unique_of_pairings X Y (fun a => A a 0) (fun a => B a 0)
    (fun a i z => direction (E := CliffordSphereL2 (n+1) →L[ℝ] ℝ)
      (coordinateDirection i) (A a) 0 z)
    (fun a i z => direction (E := CliffordSphereL2 (n+1) →L[ℝ] ℝ)
      (coordinateDirection i) (B a) 0 z)
    (reconstructedTransportedJet_empty n hm Pprof) ?_ ?_ ?_ J
  · intro z hz
    apply eq_zero_of_homogeneous_polynomial_pairings n hm Pprof
    intro d Q hQ
    exact hz ⟨d, Q, hQ⟩
  · intro a K hK
    rcases a with ⟨d, Q, hQ⟩
    exact ⟨reconstructed_ordinary_recurrence n hm Pprof d Q hQ K hK,
      reconstructed_normal_recurrence n hm Pprof d Q hQ K⟩
  · intro a K hK
    rcases a with ⟨d, Q, hQ⟩
    let g := cliffordPolynomialRealize (n+1) Q
    have hmono := fun t (_ : t ∈ admissibleParameters (n+1) hm Pprof) =>
      polynomial_monogenic_on_every_domain n hm Pprof Q
        ((mem_homogeneousMonogenicSubmodule Q).mp hQ).2 t
    exact ⟨actual_subset_reproduction_recurrence n hm Pprof g
      (polynomial_test_smooth n Q) hmono K hK,
      actual_subset_normal_test_recurrence n hm Pprof g
        (polynomial_test_smooth n Q) hmono K hK⟩

/-- The genuine transported jet minus its explicit first transport
corrections is the rapid Hardy Eulerian subset jet. -/
theorem subsetEulerianJet_eq_corrected_actual
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof] (J : Finset (Fin 4)) :
    (subsetEulerianJet n hm Pprof J).1 =
      kernelJet coordinateDirection (radialSzegoColumn n hm Pprof) 0 J -
        ∑ i ∈ J, transportCorrection n hm Pprof i (subsetEulerianJet n hm Pprof (J.erase i)) := by
  rw [← reconstructedTransportedJet_eq_actual n hm Pprof J,reconstructedTransportedJet]
  abel

/-- The actual corrected fourth Eulerian jet is the sum of all 24
ordered applications of the genuine L_i on the genuine ball column.
This is still a Hardy-space identity, not the scalar Abel cap integral. -/
theorem fourthEulerianJet_eq_ordered_sum (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) :
    subsetEulerianJet n hm Pprof Finset.univ =
      (FiniteCoefficient.orders.map (OrderedVariation.orderedChain
        (rapidEulerianL n hm Pprof) (ballRapid n))).sum := by
  simpa only [subsetEulerianJet_empty] using
    OrderedVariation.fourfold_recurrence_eq_ordered_sum
      (rapidEulerianL n hm Pprof) (subsetEulerianJet n hm Pprof)
      (subsetEulerianJet_recurrence n hm Pprof)


end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianSubsetRecurrence

open ExistingEulerianTransportSupport ExistingEulerianDegreeRecurrence
open ExistingEulerianTransportCorrection ExistingSmoothMultiplierDegree
open ExistingSecondEulerianJet ExistingMonogenicReproduction ExistingAbelRegularity
open ExistingLocalizedFamilies ExistingRadialFamily ExistingCauchyRegularity
open ExistingResolventJets ExistingCauchyColumn ExistingSmoothSurfaceVariation
open ExistingRadialPairing RadialGramDensity ReproducingDifferentiation
open OrderedVariation

/-- Well-founded recursion on the true subset cardinality. -/
def subsetEulerianJet (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (J : Finset (Fin 4)) : Rapid (n+1) :=
  ExistingGeneralRadial.subsetEulerianJet n hm (profiles (n+1) hm k) J

theorem subsetEulerianJet_empty (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) :
    subsetEulerianJet n hm k ∅ = ballRapid n :=
  ExistingGeneralRadial.subsetEulerianJet_empty n hm (profiles (n+1) hm k)

theorem subsetEulerianJet_recurrence (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) :
    OrderedVariation.Recurrence (rapidEulerianL n hm k) (subsetEulerianJet n hm k) :=
  ExistingGeneralRadial.subsetEulerianJet_recurrence n hm (profiles (n+1) hm k)

/-- The half-density first transport correction is defined on
the actual finite degree domain of the rapid input. -/
def transportCorrection (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (f : Rapid (n+1)) : CliffordSphereL2 (n+1) :=
  capMultiplier n hm k i (shiftedDegree ((n : ℝ)/2) f.1 ((rapid_mem f).2 1))

/-- The transported jet over a set `J` of caps of cap index `k`: the subset Eulerian jet plus, for
each `i ∈ J`, the transport correction of cap `i` applied to the jet over `J \ {i}`. -/
def reconstructedTransportedJet (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (J : Finset (Fin 4)) : CliffordSphereL2 (n+1) :=
  (subsetEulerianJet n hm k J).1 +
    ∑ i ∈ J, transportCorrection n hm k i (subsetEulerianJet n hm k (J.erase i))

theorem reconstructedTransportedJet_empty (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) :
    reconstructedTransportedJet n hm k ∅ =
      kernelJet coordinateDirection (radialSzegoColumn n hm k) 0 ∅ :=
  ExistingGeneralRadial.reconstructedTransportedJet_empty n hm (profiles (n+1) hm k)

/-- Generic cross-cap elimination for any linear test derivative
that annihilates the range of every other cap multiplier. -/
theorem derivative_reconstructed_eq (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (i : Fin 4) (J : Finset (Fin 4)) (hi : i ∉ J)
    (D : CliffordSphereL2 (n+1) →L[ℝ] ℝ)
    (hD : ∀ j : Fin 4, i ≠ j → ∀ f, D (capMultiplier n hm k j f) = 0) :
    D (reconstructedTransportedJet n hm k J) =
      D (subsetEulerianJet n hm k J).1 :=
  ExistingGeneralRadial.derivative_reconstructed_eq n hm (profiles (n+1) hm k) i J hi D hD

/-- Apply the actual test functional to the reconstructed subset.
All first-transport contributions combine with the corresponding
first-test derivative on the corrected lower subset. -/
theorem reconstructed_pairing_reduce (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (J : Finset (Fin 4))
    (A : CliffordSphereL2 (n+1) →L[ℝ] ℝ)
    (D : Fin 4 → CliffordSphereL2 (n+1) →L[ℝ] ℝ)
    (hD : ∀ i j : Fin 4, i ≠ j → ∀ f, D i (capMultiplier n hm k j f) = 0) :
    A (reconstructedTransportedJet n hm k J) +
      (∑ i ∈ J, D i (reconstructedTransportedJet n hm k (J.erase i))) =
      A (subsetEulerianJet n hm k J).1 +
        ∑ i ∈ J, (A (transportCorrection n hm k i
            (subsetEulerianJet n hm k (J.erase i))) +
          D i (subsetEulerianJet n hm k (J.erase i)).1) :=
  ExistingGeneralRadial.reconstructed_pairing_reduce n hm (profiles (n+1) hm k) J A D hD

/-- A fixed homogeneous polynomial test sees exactly the degree-d
matrix element of the genuine Eulerian operator. -/
theorem ordinary_transport_pairing_eulerianL
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (d : ℕ) (Q : CliffordPolynomial (n+1))
    (hQ : Q ∈ homogeneousMonogenicSubmodule (n+1) d) (f : Rapid (n+1)) :
    inner ℝ (radialMonogenicTest n hm k (cliffordPolynomialRealize (n+1) Q) 0)
        (transportCorrection n hm k i f) +
      direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialMonogenicTest n hm k
          (cliffordPolynomialRealize (n+1) Q) t)) 0 f.1 =
      inner ℝ (radialMonogenicTest n hm k (cliffordPolynomialRealize (n+1) Q) 0)
        (rapidEulerianL n hm k i f).1 :=
  ExistingGeneralRadial.ordinary_transport_pairing_eulerianL n hm (profiles (n+1) hm k) i d Q hQ f

theorem normal_pairing_rapid_zero
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (d : ℕ)
    (Q : CliffordPolynomial (n+1)) (hQ : Q ∈ homogeneousMonogenicSubmodule (n+1) d)
    (f : Rapid (n+1)) :
    inner ℝ (radialNormalMonogenicTest n hm k (cliffordPolynomialRealize (n+1) Q) 0) f.1 = 0 :=
  ExistingGeneralRadial.normal_pairing_rapid_zero n hm (profiles (n+1) hm k) d Q hQ f

/-- Both actual differentiated test identities hold for the reconstructed
family. Only homogeneous ordinary tests are needed; no density
assumption beyond the released complete spherical decomposition. -/
theorem reconstructed_ordinary_recurrence
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (d : ℕ)
    (Q : CliffordPolynomial (n+1)) (hQ : Q ∈ homogeneousMonogenicSubmodule (n+1) d)
    (J : Finset (Fin 4)) (hJ : J.Nonempty) :
    (innerSL ℝ (radialMonogenicTest n hm k (cliffordPolynomialRealize (n+1) Q) 0))
      (reconstructedTransportedJet n hm k J) +
      ∑ i ∈ J, direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialMonogenicTest n hm k
          (cliffordPolynomialRealize (n+1) Q) t)) 0
          (reconstructedTransportedJet n hm k (J.erase i)) = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.reconstructed_ordinary_recurrence n hm (profiles (n+1) hm k) d Q hQ J hJ

theorem reconstructed_normal_recurrence
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (d : ℕ)
    (Q : CliffordPolynomial (n+1)) (hQ : Q ∈ homogeneousMonogenicSubmodule (n+1) d)
    (J : Finset (Fin 4)) :
    (innerSL ℝ (radialNormalMonogenicTest n hm k (cliffordPolynomialRealize (n+1) Q) 0))
      (reconstructedTransportedJet n hm k J) +
      ∑ i ∈ J, direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialNormalMonogenicTest n hm k
          (cliffordPolynomialRealize (n+1) Q) t)) 0
          (reconstructedTransportedJet n hm k (J.erase i)) = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.reconstructed_normal_recurrence n hm (profiles (n+1) hm k) d Q hQ J

/-- Homogeneous tests of both types separate all vectors in the actual
sphere L² space. This is the same complete spectral argument as the
earlier uniqueness theorem, with a weaker test hypothesis. -/
theorem eq_zero_of_homogeneous_test_pairings
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (z : CliffordSphereL2 (n+1))
    (h : ∀ (d : ℕ) (Q : CliffordPolynomial (n+1)),
      Q ∈ homogeneousMonogenicSubmodule (n+1) d →
      inner ℝ (radialMonogenicTest n hm k (cliffordPolynomialRealize (n+1) Q) 0) z = 0 ∧
      inner ℝ (radialNormalMonogenicTest n hm k (cliffordPolynomialRealize (n+1) Q) 0) z = 0) :
    z = 0 :=
  ExistingGeneralRadial.eq_zero_of_homogeneous_polynomial_pairings n hm (profiles (n+1) hm k) z h

/-- Genuine all-subset identification: the reconstructed jets are the
actual derivatives of the moving Szegő column. This includes all four
third-order subsets and the full fourth-order subset. -/
theorem reconstructedTransportedJet_eq_actual
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (J : Finset (Fin 4)) :
    reconstructedTransportedJet n hm k J =
      kernelJet coordinateDirection (radialSzegoColumn n hm k) 0 J := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.reconstructedTransportedJet_eq_actual n hm (profiles (n+1) hm k) J

/-- The genuine transported jet minus its explicit first transport
corrections is the rapid Hardy Eulerian subset jet. -/
theorem subsetEulerianJet_eq_corrected_actual
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (J : Finset (Fin 4)) :
    (subsetEulerianJet n hm k J).1 =
      kernelJet coordinateDirection (radialSzegoColumn n hm k) 0 J -
        ∑ i ∈ J, transportCorrection n hm k i (subsetEulerianJet n hm k (J.erase i)) := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.subsetEulerianJet_eq_corrected_actual n hm (profiles (n+1) hm k) J

/-- The actual corrected fourth Eulerian jet is the sum of all 24
ordered applications of the genuine L_i on the genuine ball column.
This is still a Hardy-space identity, not the scalar Abel cap integral. -/
theorem fourthEulerianJet_eq_ordered_sum (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) :
    subsetEulerianJet n hm k Finset.univ =
      (FiniteCoefficient.orders.map (OrderedVariation.orderedChain
        (rapidEulerianL n hm k) (ballRapid n))).sum :=
  ExistingGeneralRadial.fourthEulerianJet_eq_ordered_sum n hm (profiles (n+1) hm k)

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianSubsetRecurrence
