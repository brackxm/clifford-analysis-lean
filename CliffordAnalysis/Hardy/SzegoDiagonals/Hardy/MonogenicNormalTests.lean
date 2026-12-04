/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Hardy.MonogenicReproductionBase
public import CliffordAnalysis.Hardy.SzegoDiagonals.Abel.AbelRegularity

@[expose] public section

/-!
# Normal-test recurrence and Hardy spectral separation

Actual moving normal traces, their differentiated pairings, and the
homogeneous polynomial separation argument. Both general radial and
plateau specializations retain their original declaration namespaces.
-/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingCauchyColumn ExistingKernelSmoothness
open ExistingSmoothSurfaceVariation ExistingParametricL2 ExistingWeightedL2
open ExistingRadialWeight ExistingRadialPairing RadialGramDensity
open ExistingTransportedTests ExistingMonogenicReproduction ReproducingDifferentiation

set_option maxHeartbeats 1800000

/-- The actual normal-multiplied trace of a fixed smooth interior
test. At each t this lies in the orthogonal complement of the
moving Hardy space if the test is monogenic. -/
def radialNormalMonogenicTest (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (t : Parameters) : CliffordSphereL2 (n+1) :=
  let D := (Pprof).domain (unitBallDomain (n+1)) t
  radialBoundaryTransport (n+1) hm Pprof t
    (normalMul D (boundaryL2 D (fun x => g (euclideanSpaceEquiv (n+1) x))))

theorem normalTestKernel_single_coordinate
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (θ : unitSphere (n+1)) :
    ∃ i : Fin 4, ∀ t s : Parameters, t i = s i →
      normalTestKernel n g (t, surfaceData (n+1) hm Pprof θ) =
      normalTestKernel n g (s, surfaceData (n+1) hm Pprof θ) := by
  obtain ⟨i, hi⟩ := siteGeometry_single_coordinate n hm Pprof θ
  refine ⟨i, ?_⟩
  intro t s hts
  obtain ⟨hJ, hX, hN⟩ := hi t s hts
  simp only [normalTestKernel, smoothTestKernel, hJ, hX, hN]

/-- Identification of the normal test formula with the actual
boundary isometry, using the released a.e. normal multiplier. -/
theorem radialNormalMonogenicTest_eq_kernelL2
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (t : Parameters) (ht : t ∈ admissibleParameters (n+1) hm Pprof) :
    radialNormalMonogenicTest n hm Pprof g t =
      kernelL2 (sphereMeasure (n+1)) (normalTestKernel n g)
        (surfaceData (n+1) hm Pprof) t := by
  let D := (Pprof).domain (unitBallDomain (n+1)) t
  let u := fun x : Ambient (n+1) => g (euclideanSpaceEquiv (n+1) x)
  let f := boundaryL2 D u
  have hmem := ExistingBoundaryPairingVariation.memLp_boundary_of_continuous_coordinates D hg.continuous
  have hn : normalMul D f =ᵐ[D.surfaceMeasure]
      fun x => cliffordEuclideanCoord (n+1) (cliffordNormal D x * u x) := by
    filter_upwards [normalMul_ae_eq D f, boundaryL2_ae_eq hmem] with x hx hy
    rw [hx, hy, normalMulE2_apply]
  have hpull := (absolutelyContinuous_weighted
    (continuous_jacobianWeight (n+1) hm Pprof t ht).measurable
    (jacobianWeight_pos (n+1) hm Pprof t ht)).ae_eq
      ((sphereMap_measurePreserving (n+1) hm Pprof t ht).quasiMeasurePreserving.ae_eq_comp hn)
  have hK := kernelL2_ae_eq (sphereMeasure (n+1))
    (smooth_normalTestKernel n g hg).continuousOn
    (continuous_surfaceData (n+1) hm Pprof)
    (surfaceData_mem_cauchyRegion (n+1) hm Pprof t ht)
  unfold radialNormalMonogenicTest
  rw [radialBoundaryTransport_eq (n+1) hm Pprof t ht]
  apply Lp.ext
  filter_upwards [radialBoundarySphereL2Equiv_ae (n+1) hm Pprof t ht
    (normalMul D f), hpull, hK] with θ hθ hp hk
  simp only [Function.comp_apply] at hp
  rw [hθ, hp, hk]
  simp only [normalTestKernel, smoothTestKernel, sqrtJacobian_surfaceData,
    surfacePosition_surfaceData, surfaceUnitNormal_surfaceData (n+1) hm Pprof t ht,
    vectorCoordinates_apply, map_smul, cliffordMulE2_apply, cliffordNormal, u, D]

theorem smooth_radialNormalMonogenicTest
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x)))) :
    ContDiffOn ℝ ∞ (radialNormalMonogenicTest n hm Pprof g)
      (admissibleParameters (n+1) hm Pprof) := by
  have h := smoothOn_kernelL2 (sphereMeasure (n+1))
    (cauchyRegion_isOpen (n+1)) (smooth_normalTestKernel n g hg)
    (continuous_surfaceData (n+1) hm Pprof)
    (admissibleParameters_isOpen (n+1) hm Pprof)
    (fun t ht θ => surfaceData_mem_cauchyRegion (n+1) hm Pprof t ht θ)
  exact h.congr fun t ht => radialNormalMonogenicTest_eq_kernelL2 n hm Pprof g hg t ht

/-- The second family of genuine weak equations: normal times
an interior test is orthogonal to the actual Szegő column.
Unlike an Eulerian regularity assumption, this holds already
in the released moving-domain Hilbert space. -/
theorem radialSzego_normalMonogenicTest_inner_zero
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (t : Parameters)
    (hg : g ∈ monogenicInner
      ((Pprof).domain (unitBallDomain (n+1)) t)) :
    inner ℝ (radialNormalMonogenicTest n hm Pprof g t)
      (radialSzegoColumn n hm Pprof t) = 0 := by
  let D := (Pprof).domain (unitBallDomain (n+1)) t
  have hn : 2 ≤ n+1 := by omega
  have hb : boundaryL2 D (fun x => g (euclideanSpaceEquiv (n+1) x)) ∈
      hardyPlusBoundary D :=
    Submodule.le_topologicalClosure _ ⟨⟨g, hg⟩, rfl⟩
  have hν : normalMul D (boundaryL2 D (fun x => g (euclideanSpaceEquiv (n+1) x))) ∈
      (hardyPlusBoundary D)ᗮ := by
    rw [hardyPlusBoundary_eq hn] at hb ⊢
    exact (hypersurfaceHilbertData D hn).ν_mem_hardyPlus_orthogonal hb
  unfold radialNormalMonogenicTest radialSzegoColumn
  rw [(radialBoundaryTransport (n+1) hm Pprof t).inner_map_map]
  exact ((Submodule.mem_orthogonal' _ _).mp hν) _ (szegoKernelL2_mem hn 0)

/-- First differentiated complementary pairing. Together with
actual_subset_reproduction_recurrence for singleton subsets,
this constrains both components of the transported first jet.
No smooth Eulerian extension of the actual kernel is required. -/
theorem first_radialSzego_normal_test_recurrence
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (hmono : ∀ t ∈ admissibleParameters (n+1) hm Pprof,
      g ∈ monogenicInner ((Pprof).domain (unitBallDomain (n+1)) t))
    (i : Fin 4) :
    inner ℝ (radialNormalMonogenicTest n hm Pprof g 0)
      (direction (coordinateDirection i) (radialSzegoColumn n hm Pprof) 0) +
    inner ℝ (direction (coordinateDirection i) (radialNormalMonogenicTest n hm Pprof g) 0)
      (radialSzegoColumn n hm Pprof 0) = 0 := by
  let U := admissibleParameters (n+1) hm Pprof
  let A := fun t => innerSL ℝ (radialNormalMonogenicTest n hm Pprof g t)
  let S := radialSzegoColumn n hm Pprof
  have hU := admissibleParameters_isOpen (n+1) hm Pprof
  have h0 := zero_mem_admissibleParameters (n+1) hm Pprof
  have hT := smooth_radialNormalMonogenicTest n hm Pprof g hg
  have hA : ContDiffOn ℝ ∞ A U := (innerSL ℝ).contDiff.comp_contDiffOn hT
  have hS := radialSzegoColumn_smooth n hm Pprof
  have hzero : EqOn (fun t => A t (S t)) (fun _ => (0 : ℝ)) U :=
    fun t ht => radialSzego_normalMonogenicTest_inner_zero n hm Pprof g t (hmono t ht)
  have hder := direction_congr_on hU hzero (coordinateDirection i) h0
  rw [direction_clm_apply hU (hA.of_le (by simp)) (hS.of_le (by simp))
    (coordinateDirection i) h0] at hder
  have hcomm := iterDirection_comp_clm hU hT coordinateDirection [i] (innerSL ℝ) h0
  change direction (coordinateDirection i) A 0 =
    innerSL ℝ (direction (coordinateDirection i) (radialNormalMonogenicTest n hm Pprof g) 0) at hcomm
  rw [hcomm] at hder
  simpa [A, S, direction, add_comm] using hder

/-- Distinct-label jets of the complementary test vanish for
the same physical reason as the ordinary test jets: every
sampled radius, Jacobian and normal depends on one coordinate.
Prove the cancellation in the continuous-map norm first,
then transport it through the bounded map to sphere L². -/
theorem radialNormalMonogenicTest_distinct_mixed_zero
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (w : List (Fin 4)) (hnd : w.Nodup) (hlen : 2 ≤ w.length) :
    iterDirection coordinateDirection w (radialNormalMonogenicTest n hm Pprof g) 0 = 0 := by
  let μ := sphereMeasure (n+1)
  let K := normalTestKernel n g
  let j := surfaceData (n+1) hm Pprof
  let U := admissibleParameters (n+1) hm Pprof
  let E := EuclideanSpace ℝ (Finset (Fin (n+1)))
  have hU := admissibleParameters_isOpen (n+1) hm Pprof
  have h0 := zero_mem_admissibleParameters (n+1) hm Pprof
  have hK := smooth_normalTestKernel n g hg
  have hj := continuous_surfaceData (n+1) hm Pprof
  have hregion (t : Parameters) (ht : t ∈ U) (θ : unitSphere (n+1)) :
      (t, j θ) ∈ cauchyRegion (n+1) :=
    surfaceData_mem_cauchyRegion (n+1) hm Pprof t ht θ
  have hCM := smoothOn_kernelCM (cauchyRegion_isOpen (n+1)) hK hj hU hregion
  have hbase : EqOn (radialNormalMonogenicTest n hm Pprof g) (kernelL2 μ K j) U :=
    fun t ht => radialNormalMonogenicTest_eq_kernelL2 n hm Pprof g hg t ht
  have hvan : iterDirection coordinateDirection w (kernelCM K j) 0 = 0 := by
    ext θ T
    have heval := iterDirection_comp_clm hU hCM coordinateDirection w
      (ContinuousMap.evalCLM ℝ θ) h0
    have heq : EqOn (fun t => kernelCM K j t θ) (fun t => K (t, j θ)) U :=
      fun t ht => kernelCM_apply hK.continuousOn hj (hregion t ht) θ
    have hpoint := iterDirection_congr_on hU heq coordinateDirection w h0
    have hs : ContDiffOn ℝ ∞ (fun t => K (t, j θ)) U :=
      hK.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun t ht => hregion t ht θ)
    obtain ⟨i, hi⟩ := normalTestKernel_single_coordinate n hm Pprof g θ
    let L : E →L[ℝ] ℝ := EuclideanSpace.proj T
    have hdep : RadialGramDensity.DependsOn i (fun t => L (K (t, j θ))) :=
      fun t s hts => congrArg L (hi t s hts)
    have hz := congrFun (hdep.mixedDirectional_nodup_eq_zero w hnd hlen) 0
    have hscalar := (mixedDirectional_comp_clm_of_contDiffOn hU
      coordinateDirection w (hs.of_le (by simp)) L) h0
    have hv : L (iterDirection coordinateDirection w (fun t => K (t, j θ)) 0) = 0 :=
      hscalar.symm.trans hz
    have he := heval.symm.trans hpoint
    have hcoord := (congrArg L he).trans hv
    change ((iterDirection coordinateDirection w (kernelCM K j) 0) θ) T = 0 at hcoord
    simpa only [ContinuousMap.zero_apply, PiLp.zero_apply] using hcoord
  rw [iterDirection_congr_on hU hbase coordinateDirection w h0]
  change iterDirection coordinateDirection w
    (fun t => ContinuousMap.toLp (E := E) 2 μ ℝ (kernelCM K j t)) 0 = 0
  rw [iterDirection_comp_clm hU hCM coordinateDirection w
    (ContinuousMap.toLp (E := E) 2 μ ℝ) h0]
  change ContinuousMap.toLp (E := E) 2 μ ℝ
    (iterDirection coordinateDirection w (kernelCM K j) 0) = 0
  rw [hvan, map_zero]

/-- Differentiate a vanishing pairing with the actual transported normal
test. The smooth vector family may be the Szegő column or a fixed
transported interior test; only the normal test needs the distinct-label
higher-derivative cancellation. -/
theorem normal_test_subset_recurrence_of_pairing_zero
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (F : Parameters → CliffordSphereL2 (n+1))
    (hs : ContDiffOn ℝ ∞ F (admissibleParameters (n+1) hm Pprof))
    (hrep : ∀ t ∈ admissibleParameters (n+1) hm Pprof,
      (innerSL ℝ (radialNormalMonogenicTest n hm Pprof g t)) (F t) = 0)
    (J : Finset (Fin 4)) (hJ : J.Nonempty) :
    (innerSL ℝ (radialNormalMonogenicTest n hm Pprof g 0))
        (kernelJet coordinateDirection F 0 J) +
      ∑ i ∈ J, direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialNormalMonogenicTest n hm Pprof g t)) 0
        (kernelJet coordinateDirection F
          0 (J.erase i)) = 0 := by
  let U := admissibleParameters (n+1) hm Pprof
  let A : Parameters → CliffordSphereL2 (n+1) →L[ℝ] ℝ :=
    fun t => innerSL ℝ (radialNormalMonogenicTest n hm Pprof g t)
  have hU := admissibleParameters_isOpen (n+1) hm Pprof
  have h0 := zero_mem_admissibleParameters (n+1) hm Pprof
  have ht := smooth_radialNormalMonogenicTest n hm Pprof g hg
  have hA : ContDiffOn ℝ ∞ A U := (innerSL ℝ).contDiff.comp_contDiffOn ht
  have hhigh : ∀ w : List (Fin 4), w.Nodup → 2 ≤ w.length →
      iterDirection coordinateDirection w A 0 = 0 := by
    intro w hnd hlen
    change iterDirection coordinateDirection w
      (fun t => innerSL ℝ (radialNormalMonogenicTest n hm Pprof g t)) 0 = 0
    rw [iterDirection_comp_clm hU ht coordinateDirection w (innerSL ℝ) h0]
    change innerSL ℝ (iterDirection coordinateDirection w
      (radialNormalMonogenicTest n hm Pprof g) 0) = 0
    rw [radialNormalMonogenicTest_distinct_mixed_zero n hm Pprof g hg w hnd hlen, map_zero]
  exact subset_pairing_identity hU (hA.of_le (by simp)) (hs.of_le (by simp))
    hrep coordinateDirection h0 hhigh J hJ

/-- Complementary weak subset recurrence for every nonempty
subset, with exactly the same multiplicities as the ordinary
reproducing test recurrence. This is an identity of actual
transported Szegő jets, not an assumed Eulerian recurrence. -/
theorem actual_subset_normal_test_recurrence
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (hmono : ∀ t ∈ admissibleParameters (n+1) hm Pprof,
      g ∈ monogenicInner ((Pprof).domain (unitBallDomain (n+1)) t))
    (J : Finset (Fin 4)) (hJ : J.Nonempty) :
    (innerSL ℝ (radialNormalMonogenicTest n hm Pprof g 0))
        (kernelJet coordinateDirection (radialSzegoColumn n hm Pprof) 0 J) +
      ∑ i ∈ J, direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialNormalMonogenicTest n hm Pprof g t)) 0
        (kernelJet coordinateDirection (radialSzegoColumn n hm Pprof)
          0 (J.erase i)) = 0 := by
  exact normal_test_subset_recurrence_of_pairing_zero n hm Pprof g hg
    (radialSzegoColumn n hm Pprof) (radialSzegoColumn_smooth n hm Pprof)
    (fun t ht => radialSzego_normalMonogenicTest_inner_zero n hm Pprof g t (hmono t ht))
    J hJ

theorem radialMonogenicTest_zero_polynomial
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (P : CliffordPolynomial (n+1)) :
    radialMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) P) 0 =
      sphereRestrictL2 (n+1) P := by
  let g := cliffordPolynomialRealize (n+1) P
  let u := fun x : Ambient (n+1) => g (euclideanSpaceEquiv (n+1) x)
  have hs := polynomial_test_smooth n P
  have h0 := zero_mem_admissibleParameters (n+1) hm Pprof
  unfold radialMonogenicTest
  rw [radialSmoothTest_eq_kernelL2 n hm Pprof u hs 0 h0]
  apply Lp.ext
  filter_upwards [kernelL2_ae_eq (sphereMeasure (n+1))
      (smooth_smoothTestKernel n u hs).continuousOn
      (continuous_surfaceData (n+1) hm Pprof)
      (surfaceData_mem_cauchyRegion (n+1) hm Pprof 0 h0),
    sphereRestrictL2_ae_eq P] with θ hθ hP
  rw [hθ, hP]
  simp only [smoothTestKernel, sqrtJacobian, surfacePosition, jointRadius,
    radius_zero, density_zero, Real.sqrt_one, one_smul,
    ExistingGeneralRadial.surfaceData, u, g, sphereRestrict_apply] ; rfl

/-- At the round sphere the actual normal is the position vector,
so the complementary polynomial test is exactly position
multiplication of the ordinary polynomial restriction. -/
theorem radialNormalMonogenicTest_zero_polynomial
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (P : CliffordPolynomial (n+1)) :
    radialNormalMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) P) 0 =
      spherePositionL2 (n+1) (sphereRestrictL2 (n+1) P) := by
  let g := cliffordPolynomialRealize (n+1) P
  have hs := polynomial_test_smooth n P
  have h0 := zero_mem_admissibleParameters (n+1) hm Pprof
  rw [radialNormalMonogenicTest_eq_kernelL2 n hm Pprof g hs 0 h0]
  apply Lp.ext
  filter_upwards [kernelL2_ae_eq (sphereMeasure (n+1))
      (smooth_normalTestKernel n g hs).continuousOn
      (continuous_surfaceData (n+1) hm Pprof)
      (surfaceData_mem_cauchyRegion (n+1) hm Pprof 0 h0),
    spherePositionL2_ae_eq (sphereRestrictL2 (n+1) P),
    sphereRestrictL2_ae_eq P] with θ hθ hN hP
  have hnorm : ‖(θ : Ambient (n+1))‖ = 1 := mem_unitSphere_iff.mp θ.2
  have hnormal : surfaceUnitNormal (n+1)
      (0, surfaceData (n+1) hm Pprof θ) = θ.1 := by
    simp [surfaceUnitNormal, jointConormal, jointRadius, jointSlope,
      ExistingGeneralRadial.surfaceData, radius_zero, hnorm]
  rw [hθ, hN, hP]
  change normalTestKernel n g (0, surfaceData (n+1) hm Pprof θ) =
    cliffordMulLeftIsometry (spherePointUnitary θ)
      (cliffordEuclideanCoord (n+1) (sphereRestrict (n+1) P θ))
  unfold normalTestKernel
  rw [hnormal]
  simp only [smoothTestKernel, sqrtJacobian,
    surfacePosition, jointRadius, radius_zero, density_zero, Real.sqrt_one,
    one_smul, ExistingGeneralRadial.surfaceData, g, vectorCoordinates_apply, sphereRestrict_apply,
    cliffordMulE2_apply, cliffordMulLeftIsometry_cliffordEuclideanCoord,
    coe_spherePointUnitary]

/-- Equality against every homogeneous monogenic polynomial of
degree d determines the genuine degree-d Hardy projection. -/
theorem starProjection_inl_eq_of_homogeneous_pairings
    {m : ℕ} (d : ℕ) (x y : CliffordSphereL2 m)
    (h : ∀ Q : CliffordPolynomial m, Q ∈ homogeneousMonogenicSubmodule m d →
      inner ℝ (sphereRestrictL2 m Q) x = inner ℝ (sphereRestrictL2 m Q) y) :
    (sphericalDiracPiece m (.inl d)).starProjection x =
      (sphericalDiracPiece m (.inl d)).starProjection y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (Submodule.starProjection_apply_eq_zero_iff _).2
  rw [Submodule.mem_orthogonal]
  intro f hf
  change f ∈ sphericalMonogenicL2 m d at hf
  obtain ⟨Q,hQ,rfl⟩ := hf
  rw [inner_sub_right,h Q hQ,sub_self]

/-- The actual homogeneous normal polynomial tests characterize Hardy
membership of an arbitrary L² vector. This uses the complementary
pieces of the released spherical spectral decomposition. -/
theorem mem_hardyL2_iff_homogeneous_normal_pairings
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (z : CliffordSphereL2 (n+1)) :
    z ∈ hardyL2 (n+1) ↔
      ∀ (d : ℕ) (Q : CliffordPolynomial (n+1)),
        Q ∈ homogeneousMonogenicSubmodule (n+1) d →
        inner ℝ (radialNormalMonogenicTest n hm Pprof
          (cliffordPolynomialRealize (n+1) Q) 0) z = 0 := by
  constructor
  · intro hz d Q hQ
    rw [radialNormalMonogenicTest_zero_polynomial]
    let p := spherePositionL2 (n+1) (sphereRestrictL2 (n+1) Q)
    let K := sphericalDiracPiece (n+1) (.inr d)
    have hp : p ∈ K := by
      change p ∈ sphericalMonogenicPositionL2 (n+1) d
      rw [← map_spherePositionL2_sphericalMonogenicL2]
      exact ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
    change inner ℝ p z = 0
    rw [← K.starProjection_eq_self_iff.mpr hp,K.inner_starProjection_left_eq_right]
    have hzero : K.starProjection z = 0 :=
      ExistingAbelRegularity.starProjection_inr_eq_zero_of_mem_hardyL2 hz d
    rw [hzero,inner_zero_right]
  · intro hz
    apply mem_hardyL2_of_forall_inr
    intro d
    apply (Submodule.starProjection_apply_eq_zero_iff _).2
    rw [Submodule.mem_orthogonal]
    intro f hf
    change f ∈ sphericalMonogenicPositionL2 (n+1) d at hf
    rw [← map_spherePositionL2_sphericalMonogenicL2] at hf
    obtain ⟨p,hp,rfl⟩ := hf
    obtain ⟨Q,hQ,rfl⟩ := hp
    change inner ℝ (spherePositionL2 (n+1) (sphereRestrictL2 (n+1) Q)) z = 0
    rw [← radialNormalMonogenicTest_zero_polynomial n hm Pprof Q]
    exact hz d Q hQ

/-- Homogeneous ordinary and normal polynomial tests separate every
spherical L² vector, with no Hardy or smoothness assumption. -/
theorem eq_zero_of_homogeneous_polynomial_pairings
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (z : CliffordSphereL2 (n+1))
    (h : ∀ (d : ℕ) (Q : CliffordPolynomial (n+1)),
      Q ∈ homogeneousMonogenicSubmodule (n+1) d →
      inner ℝ (radialMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) Q) 0) z = 0 ∧
      inner ℝ (radialNormalMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) Q) 0) z = 0) :
    z = 0 := by
  have hz : z ∈ hardyL2 (n+1) :=
    (mem_hardyL2_iff_homogeneous_normal_pairings n hm Pprof z).2
      (fun d Q hQ => (h d Q hQ).2)
  apply eq_of_starProjection_eq sphericalDiracPiece_isHilbertSum
  intro a
  cases a with
  | inl d =>
      apply starProjection_inl_eq_of_homogeneous_pairings
      intro Q hQ
      rw [← radialMonogenicTest_zero_polynomial n hm Pprof Q,inner_zero_right]
      exact (h d Q hQ).1
  | inr d =>
      rw [map_zero]
      exact ExistingAbelRegularity.starProjection_inr_eq_zero_of_mem_hardyL2 hz d

/-- Completeness of the two actual polynomial test families.
This is a genuine separation theorem on all of sphere L²,
not merely on the Hardy subspace or on smooth traces. -/
theorem eq_zero_of_polynomial_test_pairings
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (z : CliffordSphereL2 (n+1))
    (h : ∀ P : CliffordPolynomial (n+1), PolynomialMonogenic P →
      inner ℝ (radialMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) P) 0) z = 0 ∧
      inner ℝ (radialNormalMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) P) 0) z = 0) :
    z = 0 := by
  exact eq_zero_of_homogeneous_polynomial_pairings n hm Pprof z
    (fun d Q hQ => h Q ((mem_homogeneousMonogenicSubmodule Q).1 hQ).2)

/-- The two differentiated test recurrences uniquely determine
every actual transported mixed jet. A proposed Eulerian
construction needs to match these identities and the base
column, but need not establish regularity of the actual moving
kernel in any stronger norm. -/
theorem actual_transportedJets_unique
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (X : Finset (Fin 4) → CliffordSphereL2 (n+1))
    (hbase : X ∅ = kernelJet coordinateDirection (radialSzegoColumn n hm Pprof) 0 ∅)
    (hordinary : ∀ (P : CliffordPolynomial (n+1)), PolynomialMonogenic P →
      ∀ (J : Finset (Fin 4)), J.Nonempty →
      (innerSL ℝ (radialMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) P) 0)) (X J) +
      ∑ i ∈ J, direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialMonogenicTest n hm Pprof
          (cliffordPolynomialRealize (n+1) P) t)) 0 (X (J.erase i)) = 0)
    (hnormal : ∀ (P : CliffordPolynomial (n+1)), PolynomialMonogenic P →
      ∀ (J : Finset (Fin 4)), J.Nonempty →
      (innerSL ℝ (radialNormalMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) P) 0)) (X J) +
      ∑ i ∈ J, direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialNormalMonogenicTest n hm Pprof
          (cliffordPolynomialRealize (n+1) P) t)) 0 (X (J.erase i)) = 0) :
    ∀ J, X J = kernelJet coordinateDirection (radialSzegoColumn n hm Pprof) 0 J := by
  let Y := kernelJet coordinateDirection (radialSzegoColumn n hm Pprof) 0
  intro J
  let T := {Q : CliffordPolynomial (n+1) // PolynomialMonogenic Q}
  let A : T → Parameters → CliffordSphereL2 (n+1) →L[ℝ] ℝ := fun a t =>
    innerSL ℝ (radialMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) a.1) t)
  let B : T → Parameters → CliffordSphereL2 (n+1) →L[ℝ] ℝ := fun a t =>
    innerSL ℝ (radialNormalMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) a.1) t)
  refine subset_jets_unique_of_pairings X Y (fun a => A a 0) (fun a => B a 0)
    (fun a i z => direction (E := CliffordSphereL2 (n+1) →L[ℝ] ℝ)
      (coordinateDirection i) (A a) 0 z)
    (fun a i z => direction (E := CliffordSphereL2 (n+1) →L[ℝ] ℝ)
      (coordinateDirection i) (B a) 0 z)
    hbase ?_ ?_ ?_ J
  · intro z hz
    apply eq_zero_of_polynomial_test_pairings n hm Pprof
    intro Q hQ
    exact hz ⟨Q, hQ⟩
  · intro a K hK
    rcases a with ⟨Q, hQ⟩
    exact ⟨hordinary Q hQ K hK, hnormal Q hQ K hK⟩
  · intro a K hK
    rcases a with ⟨Q, hQ⟩
    let g := cliffordPolynomialRealize (n+1) Q
    have hmono : ∀ t ∈ admissibleParameters (n+1) hm Pprof,
        g ∈ monogenicInner (Pprof.domain (unitBallDomain (n+1)) t) := by
      have hg := polynomialMonogenic_realize_smoothMonogenic hQ
      intro t ht
      exact ⟨hg.1, fun x hx => congrFun hg.2 x⟩
    exact ⟨actual_subset_reproduction_recurrence n hm Pprof g
      (polynomial_test_smooth n Q) hmono K hK,
      actual_subset_normal_test_recurrence n hm Pprof g
        (polynomial_test_smooth n Q) hmono K hK⟩

/-- Normal multiplication of a fixed interior test is orthogonal
to every other fixed interior test, not just to the Szegő column.
This is the moving-domain Green pairing in the released library.
It gives a useful subtraction argument for the Eulerian first jet. -/
theorem radialNormalTest_inner_monogenicTest_zero
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (f g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (t : Parameters)
    (hf : f ∈ monogenicInner
      ((Pprof).domain (unitBallDomain (n+1)) t))
    (hg : g ∈ monogenicInner
      ((Pprof).domain (unitBallDomain (n+1)) t)) :
    inner ℝ (radialNormalMonogenicTest n hm Pprof g t)
      (radialMonogenicTest n hm Pprof f t) = 0 := by
  let D := (Pprof).domain (unitBallDomain (n+1)) t
  have hn : 2 ≤ n+1 := by omega
  have hmem (p : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
      (hp : p ∈ monogenicInner D) :
      boundaryL2 D (fun x => p (euclideanSpaceEquiv (n+1) x)) ∈
        hardyPlusBoundary D :=
    Submodule.le_topologicalClosure _ ⟨⟨p,hp⟩, rfl⟩
  have hν : normalMul D (boundaryL2 D
      (fun x => g (euclideanSpaceEquiv (n+1) x))) ∈ (hardyPlusBoundary D)ᗮ := by
    have hb := hmem g hg
    rw [hardyPlusBoundary_eq hn] at hb ⊢
    exact (hypersurfaceHilbertData D hn).ν_mem_hardyPlus_orthogonal hb
  unfold radialNormalMonogenicTest radialMonogenicTest radialSmoothTest
  rw [(radialBoundaryTransport (n+1) hm Pprof t).inner_map_map]
  exact ((Submodule.mem_orthogonal' _ _).mp hν) _ (hmem f hf)

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

set_option maxHeartbeats 800000

namespace CliffordAnalysis.SzegoDiagonals.ExistingMonogenicReproduction

open ExistingLocalizedFamilies ExistingCauchyRegularity
open ExistingCauchyColumn ExistingResolventJets
open ExistingTransportedTests ReproducingDifferentiation
open ExistingRadialFamily
open ExistingKernelSmoothness ExistingSmoothSurfaceVariation ExistingParametricL2
open ExistingRadialSurfaceMeasure ExistingWeightedL2 ExistingBoundaryPairingVariation
open ExistingTwoSiteKernelSupport
open ExistingRadialPairing RadialGramDensity

/-- The actual normal-multiplied trace of a fixed smooth interior
test. At each t this lies in the orthogonal complement of the
moving Hardy space if the test is monogenic. -/
def radialNormalMonogenicTest (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (t : Parameters) : CliffordSphereL2 (n+1) :=
  let D := (profiles (n+1) hm k).domain (unitBallDomain (n+1)) t
  radialBoundaryTransport (n+1) hm k t
    (normalMul D (boundaryL2 D (fun x => g (euclideanSpaceEquiv (n+1) x))))

/-- Both the normal and the test pullback at a fixed site
depend on the same active cap coordinate, not on independent
choices of coordinates. -/
theorem normalTestKernel_single_coordinate
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (θ : unitSphere (n+1)) :
    ∃ i : Fin 4, ∀ t s : Parameters, t i = s i →
      normalTestKernel n g (t, surfaceData (n+1) hm k θ) =
      normalTestKernel n g (s, surfaceData (n+1) hm k θ) := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.normalTestKernel_single_coordinate n hm (profiles (n+1) hm k) g θ

/-- Identification of the normal test formula with the actual
boundary isometry, using the released a.e. normal multiplier. -/
theorem radialNormalMonogenicTest_eq_kernelL2
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (t : Parameters) (ht : t ∈ admissibleParameters (n+1) hm k) :
    radialNormalMonogenicTest n hm k g t =
      kernelL2 (sphereMeasure (n+1)) (normalTestKernel n g)
        (surfaceData (n+1) hm k) t :=
  ExistingGeneralRadial.radialNormalMonogenicTest_eq_kernelL2 n hm (profiles (n+1) hm k) g hg t ht

theorem smooth_radialNormalMonogenicTest
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x)))) :
    ContDiffOn ℝ ∞ (radialNormalMonogenicTest n hm k g)
      (admissibleParameters (n+1) hm k) :=
  ExistingGeneralRadial.smooth_radialNormalMonogenicTest n hm (profiles (n+1) hm k) g hg

/-- The second family of genuine weak equations: normal times
an interior test is orthogonal to the actual Szegő column.
Unlike an Eulerian regularity assumption, this holds already
in the released moving-domain Hilbert space. -/
theorem radialSzego_normalMonogenicTest_inner_zero
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (t : Parameters)
    (hg : g ∈ monogenicInner
      ((profiles (n+1) hm k).domain (unitBallDomain (n+1)) t)) :
    inner ℝ (radialNormalMonogenicTest n hm k g t)
      (radialSzegoColumn n hm k t) = 0 :=
  ExistingGeneralRadial.radialSzego_normalMonogenicTest_inner_zero n hm (profiles (n+1) hm k) g t hg

/-- First differentiated complementary pairing. Together with
actual_subset_reproduction_recurrence for singleton subsets,
this constrains both components of the transported first jet.
No smooth Eulerian extension of the actual kernel is required. -/
theorem first_radialSzego_normal_test_recurrence
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (hmono : ∀ t ∈ admissibleParameters (n+1) hm k,
      g ∈ monogenicInner ((profiles (n+1) hm k).domain (unitBallDomain (n+1)) t))
    (i : Fin 4) :
    inner ℝ (radialNormalMonogenicTest n hm k g 0)
      (direction (coordinateDirection i) (radialSzegoColumn n hm k) 0) +
    inner ℝ (direction (coordinateDirection i) (radialNormalMonogenicTest n hm k g) 0)
      (radialSzegoColumn n hm k 0) = 0 :=
  ExistingGeneralRadial.first_radialSzego_normal_test_recurrence n hm (profiles (n+1) hm k) g hg hmono i

/-- Distinct-label jets of the complementary test vanish for
the same physical reason as the ordinary test jets: every
sampled radius, Jacobian and normal depends on one coordinate.
Prove the cancellation in the continuous-map norm first,
then transport it through the bounded map to sphere L². -/
theorem radialNormalMonogenicTest_distinct_mixed_zero
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (w : List (Fin 4)) (hnd : w.Nodup) (hlen : 2 ≤ w.length) :
    iterDirection coordinateDirection w (radialNormalMonogenicTest n hm k g) 0 = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.radialNormalMonogenicTest_distinct_mixed_zero n hm (profiles (n+1) hm k) g hg w hnd hlen

/-- Complementary weak subset recurrence for every nonempty
subset, with exactly the same multiplicities as the ordinary
reproducing test recurrence. This is an identity of actual
transported Szegő jets, not an assumed Eulerian recurrence. -/
theorem actual_subset_normal_test_recurrence
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (hmono : ∀ t ∈ admissibleParameters (n+1) hm k,
      g ∈ monogenicInner ((profiles (n+1) hm k).domain (unitBallDomain (n+1)) t))
    (J : Finset (Fin 4)) (hJ : J.Nonempty) :
    (innerSL ℝ (radialNormalMonogenicTest n hm k g 0))
        (kernelJet coordinateDirection (radialSzegoColumn n hm k) 0 J) +
      ∑ i ∈ J, direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialNormalMonogenicTest n hm k g t)) 0
        (kernelJet coordinateDirection (radialSzegoColumn n hm k)
          0 (J.erase i)) = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.actual_subset_normal_test_recurrence n hm (profiles (n+1) hm k) g hg hmono J hJ

/-- The ordinary transported polynomial test at the ball is
exactly the library's spherical polynomial restriction. -/
theorem radialMonogenicTest_zero_polynomial
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (P : CliffordPolynomial (n+1)) :
    radialMonogenicTest n hm k (cliffordPolynomialRealize (n+1) P) 0 =
      sphereRestrictL2 (n+1) P :=
  ExistingGeneralRadial.radialMonogenicTest_zero_polynomial n hm (profiles (n+1) hm k) P

/-- At the round sphere the actual normal is the position vector,
so the complementary polynomial test is exactly position
multiplication of the ordinary polynomial restriction. -/
theorem radialNormalMonogenicTest_zero_polynomial
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (P : CliffordPolynomial (n+1)) :
    radialNormalMonogenicTest n hm k (cliffordPolynomialRealize (n+1) P) 0 =
      spherePositionL2 (n+1) (sphereRestrictL2 (n+1) P) :=
  ExistingGeneralRadial.radialNormalMonogenicTest_zero_polynomial n hm (profiles (n+1) hm k) P

/-- Completeness of the two actual polynomial test families.
This is a genuine separation theorem on all of sphere L²,
not merely on the Hardy subspace or on smooth traces. -/
theorem eq_zero_of_polynomial_test_pairings
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (z : CliffordSphereL2 (n+1))
    (h : ∀ P : CliffordPolynomial (n+1), PolynomialMonogenic P →
      inner ℝ (radialMonogenicTest n hm k (cliffordPolynomialRealize (n+1) P) 0) z = 0 ∧
      inner ℝ (radialNormalMonogenicTest n hm k (cliffordPolynomialRealize (n+1) P) 0) z = 0) :
    z = 0 :=
  ExistingGeneralRadial.eq_zero_of_polynomial_test_pairings n hm (profiles (n+1) hm k) z h

/-- The two differentiated test recurrences uniquely determine
every actual transported mixed jet. A proposed Eulerian
construction needs to match these identities and the base
column, but need not establish regularity of the actual moving
kernel in any stronger norm. -/
theorem actual_transportedJets_unique
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (X : Finset (Fin 4) → CliffordSphereL2 (n+1))
    (hbase : X ∅ = kernelJet coordinateDirection (radialSzegoColumn n hm k) 0 ∅)
    (hordinary : ∀ (P : CliffordPolynomial (n+1)), PolynomialMonogenic P →
      ∀ (J : Finset (Fin 4)), J.Nonempty →
      (innerSL ℝ (radialMonogenicTest n hm k (cliffordPolynomialRealize (n+1) P) 0)) (X J) +
      ∑ i ∈ J, direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialMonogenicTest n hm k
          (cliffordPolynomialRealize (n+1) P) t)) 0 (X (J.erase i)) = 0)
    (hnormal : ∀ (P : CliffordPolynomial (n+1)), PolynomialMonogenic P →
      ∀ (J : Finset (Fin 4)), J.Nonempty →
      (innerSL ℝ (radialNormalMonogenicTest n hm k (cliffordPolynomialRealize (n+1) P) 0)) (X J) +
      ∑ i ∈ J, direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialNormalMonogenicTest n hm k
          (cliffordPolynomialRealize (n+1) P) t)) 0 (X (J.erase i)) = 0) :
    ∀ J, X J = kernelJet coordinateDirection (radialSzegoColumn n hm k) 0 J := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.actual_transportedJets_unique n hm (profiles (n+1) hm k) X hbase hordinary hnormal

/-- Normal multiplication of a fixed interior test is orthogonal
to every other fixed interior test, not just to the Szegő column.
This is the moving-domain Green pairing in the released library.
It gives a useful subtraction argument for the Eulerian first jet. -/
theorem radialNormalTest_inner_monogenicTest_zero
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (f g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (t : Parameters)
    (hf : f ∈ monogenicInner
      ((profiles (n+1) hm k).domain (unitBallDomain (n+1)) t))
    (hg : g ∈ monogenicInner
      ((profiles (n+1) hm k).domain (unitBallDomain (n+1)) t)) :
    inner ℝ (radialNormalMonogenicTest n hm k g t)
      (radialMonogenicTest n hm k f t) = 0 :=
  ExistingGeneralRadial.radialNormalTest_inner_monogenicTest_zero n hm (profiles (n+1) hm k) f g t hf hg

/-- Fixed genuine constant kernel at the origin of the unit ball. -/
def ballKernelConstant (n : ℕ) : EuclideanCliffordAlgebra (n+1) :=
  ((sphereMeasure (n+1)).real Set.univ)⁻¹ • 1

/-- Radial differentiation of the actual coordinate realization
of a homogeneous monogenic polynomial gives its degree. The
homogeneity comes from the released polynomial scaling theorem. -/
theorem polynomial_test_radialDerivative
    (n d : ℕ) (P : CliffordPolynomial (n+1))
    (hP : P ∈ homogeneousMonogenicSubmodule (n+1) d)
    (x : Ambient (n+1)) :
    fderiv ℝ (fun y : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1)
        (cliffordPolynomialRealize (n+1) P (euclideanSpaceEquiv (n+1) y))) x x =
      (d : ℝ) • cliffordEuclideanCoord (n+1)
        (cliffordPolynomialRealize (n+1) P (euclideanSpaceEquiv (n+1) x)) := by
  apply ExistingEulerianPairing.radialDerivative_of_positive_homogeneity
  · exact (polynomial_test_smooth n P).differentiable (by simp) x
  · intro t ht
    rw [map_smul, cliffordPolynomialRealize_smul_of_mem_homogeneous
      ((mem_homogeneousMonogenicSubmodule P).1 hP).1,
      map_smul, Real.rpow_natCast]

/-- The projection of a sphere vector onto a homogeneous Hardy
piece is unchanged by first projecting onto the full Hardy space. -/
theorem starProjection_inl_hardyProjection
    (m d : ℕ) (f : CliffordSphereL2 m) :
    (sphericalDiracPiece m (.inl d)).starProjection (hardyProjection m f) =
      (sphericalDiracPiece m (.inl d)).starProjection f := by
  let K := sphericalMonogenicL2 m d
  have h : K.starProjection ∘L (hardyL2 m).starProjection = K.starProjection :=
    Submodule.starProjection_comp_starProjection_of_le
      (sphericalMonogenicL2_le_hardyL2 d)
  exact congrArg (fun L : CliffordSphereL2 m →L[ℝ] CliffordSphereL2 m => L f) h

end CliffordAnalysis.SzegoDiagonals.ExistingMonogenicReproduction
