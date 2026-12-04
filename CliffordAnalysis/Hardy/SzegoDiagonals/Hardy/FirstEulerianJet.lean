/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Hardy.MonogenicNormalTests
public import CliffordAnalysis.Hardy.SzegoDiagonals.Analysis.SphereCasimirRegularity

@[expose] public section

/-!
# First Eulerian jet and its spectral identification

Subtract the actual transported constant, identify the resulting Hardy
jet by homogeneous polynomial tests, and establish its degree-domain
regularity. Both radial interfaces retain their original declarations.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open Metric ExistingRadialFamily ExistingCauchyColumn ExistingKernelSmoothness
open ExistingSmoothSurfaceVariation ExistingParametricL2 ExistingWeightedL2
open ExistingRadialWeight ExistingRadialPairing RadialGramDensity
open ExistingTransportedTests ExistingMonogenicReproduction ReproducingDifferentiation


theorem radialMonogenicTest_constant_zero_ae
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (a : EuclideanCliffordAlgebra (n+1)) :
    radialMonogenicTest n hm Pprof (fun _ => a) 0 =ᵐ[sphereMeasure (n+1)]
      fun _ => cliffordEuclideanCoord (n+1) a := by
  let u : Ambient (n+1) → EuclideanCliffordAlgebra (n+1) := fun _ => a
  have hs : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord (n+1) (u x)) := by
    change ContDiff ℝ ∞ (fun _ : Ambient (n+1) => cliffordEuclideanCoord (n+1) a)
    exact contDiff_const
  have h0 := zero_mem_admissibleParameters (n+1) hm Pprof
  change radialSmoothTest n hm Pprof u 0 =ᵐ[sphereMeasure (n+1)] _
  rw [radialSmoothTest_eq_kernelL2 n hm Pprof u hs 0 h0]
  filter_upwards [kernelL2_ae_eq (sphereMeasure (n+1))
    (smooth_smoothTestKernel n u hs).continuousOn
    (continuous_surfaceData (n+1) hm Pprof)
    (surfaceData_mem_cauchyRegion (n+1) hm Pprof 0 h0)] with θ hθ
  rw [hθ]
  simp [smoothTestKernel, sqrtJacobian, u]

/-- The actual zeroth Szegő jet equals the transported fixed
constant at zero deformation. This is an L² identity, not an
assumption of a smooth family of Eulerian traces. -/
theorem radialSzegoColumn_zero_eq_constantTest
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) :
    radialSzegoColumn n hm Pprof 0 =
      radialMonogenicTest n hm Pprof (fun _ => ballKernelConstant n) 0 := by
  rw [radialSzegoColumn_zero]
  apply Lp.ext
  exact (radialCauchyColumn_zero_ae_eq_constant n hm Pprof).trans
    (by
      simpa only [ballKernelConstant, map_smul] using
        (radialMonogenicTest_constant_zero_ae n hm Pprof (ballKernelConstant n)).symm)

/-- First Eulerian jet candidate obtained by subtracting the
motion/weight derivative of the genuine constant ball kernel.
The radial derivative of that constant is zero, so the
subtracted term is exactly (m-1)/2 times h_i times k_empty. -/
def firstEulerianJet (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) :
    CliffordSphereL2 (n+1) :=
  direction (coordinateDirection i) (radialSzegoColumn n hm Pprof) 0 -
    direction (coordinateDirection i)
      (radialMonogenicTest n hm Pprof (fun _ => ballKernelConstant n)) 0

theorem firstEulerianJet_ae_eq
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) :
    firstEulerianJet n hm Pprof i =ᵐ[sphereMeasure (n+1)]
      fun θ => (direction (coordinateDirection i) (radialSzegoColumn n hm Pprof) 0) θ -
        (Pprof).bump i θ •
          (((n : ℝ)/2) • cliffordEuclideanCoord (n+1) (ballKernelConstant n)) := by
  let a := ballKernelConstant n
  let u : Ambient (n+1) → EuclideanCliffordAlgebra (n+1) := fun _ => a
  have hs : ContDiff ℝ ∞ (fun x => cliffordEuclideanCoord (n+1) (u x)) := by
    change ContDiff ℝ ∞ (fun _ : Ambient (n+1) => cliffordEuclideanCoord (n+1) a)
    exact contDiff_const
  let S := direction (coordinateDirection i) (radialSzegoColumn n hm Pprof) 0
  let T := direction (coordinateDirection i) (radialSmoothTest n hm Pprof u) 0
  change S - T =ᵐ[sphereMeasure (n+1)] _
  filter_upwards [Lp.coeFn_sub S T,
    direction_radialSmoothTest_zero_coordinate_ae_eq n hm Pprof u hs i] with θ hθ ht
  rw [hθ, Pi.sub_apply, ht]
  simp [u, a, S]

/-- The corrected first jet is orthogonal to the normal
polynomial tests. Subtract the moving normal Green pairing
against the fixed constant from the moving Szegő orthogonality
identity before differentiating. Their difference is zero at
t=0, so the derivative of the normal test drops out altogether.
No formula for that derivative or Sobolev estimate is needed. -/
theorem firstEulerianJet_normal_pairing_zero
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4)
    (P : CliffordPolynomial (n+1)) (hP : PolynomialMonogenic P) :
    inner ℝ (radialNormalMonogenicTest n hm Pprof
      (cliffordPolynomialRealize (n+1) P) 0) (firstEulerianJet n hm Pprof i) = 0 := by
  let g := cliffordPolynomialRealize (n+1) P
  let a := ballKernelConstant n
  let U := admissibleParameters (n+1) hm Pprof
  let A := fun t => innerSL ℝ (radialNormalMonogenicTest n hm Pprof g t)
  let S := radialSzegoColumn n hm Pprof
  let T := radialMonogenicTest n hm Pprof (fun _ => a)
  let Z := fun t => S t - T t
  have hU := admissibleParameters_isOpen (n+1) hm Pprof
  have h0 := zero_mem_admissibleParameters (n+1) hm Pprof
  have hA : ContDiffOn ℝ ∞ A U :=
    (innerSL ℝ).contDiff.comp_contDiffOn
      (smooth_radialNormalMonogenicTest n hm Pprof g (polynomial_test_smooth n P))
  have hS := radialSzegoColumn_smooth n hm Pprof
  have hT : ContDiffOn ℝ ∞ T U :=
    radialMonogenicTest_smooth n hm Pprof (fun _ => a) contDiff_const
  have hZ : ContDiffOn ℝ ∞ Z U := hS.sub hT
  have hg (t : Parameters) :
      g ∈ monogenicInner ((Pprof).domain (unitBallDomain (n+1)) t) := by
    have hp := polynomialMonogenic_realize_smoothMonogenic hP
    exact ⟨hp.1, fun x hx => congrFun hp.2 x⟩
  have ha (t : Parameters) :
      (fun _ : EuclideanPoint (n+1) => a) ∈
        monogenicInner ((Pprof).domain (unitBallDomain (n+1)) t) := by
    exact ⟨contDiff_const, fun x _ => congrFun (smoothDirac_const (n := n) a) x⟩
  have hzero : EqOn (fun t => A t (Z t)) (fun _ => (0 : ℝ)) U := by
    intro t ht
    change inner ℝ (radialNormalMonogenicTest n hm Pprof g t) (S t - T t) = 0
    rw [inner_sub_right,
      radialSzego_normalMonogenicTest_inner_zero n hm Pprof g t (hg t),
      radialNormalTest_inner_monogenicTest_zero n hm Pprof (fun _ => a) g t (ha t) (hg t),
      sub_self]
  have hz0 : Z 0 = 0 :=
    sub_eq_zero.mpr (radialSzegoColumn_zero_eq_constantTest n hm Pprof)
  have hdiff := direction_congr_on hU hzero (coordinateDirection i) h0
  rw [direction_clm_apply hU (hA.of_le (by simp)) (hZ.of_le (by simp))
    (coordinateDirection i) h0, hz0, map_zero, zero_add] at hdiff
  have hSd := (hS.differentiableOn (by simp) 0 h0).differentiableAt (hU.mem_nhds h0)
  have hTd := (hT.differentiableOn (by simp) 0 h0).differentiableAt (hU.mem_nhds h0)
  have he : direction (coordinateDirection i) Z 0 = firstEulerianJet n hm Pprof i := by
    change DifferentiableAt ℝ S 0 at hSd
    change fderiv ℝ (fun t => S t - T t) 0 (coordinateDirection i) = _
    rw [fderiv_fun_sub hSd hTd]
    rfl
  rw [he] at hdiff
  have hconst : direction (coordinateDirection i) (fun _ : Parameters => (0 : ℝ)) 0 = 0 := by
    simp [direction]
  rw [hconst] at hdiff
  exact hdiff

/-- First-order Hardy identification in the actual sphere L²
space, with no Eulerian smooth-extension assumption. The
normal polynomial tests span the complementary spectral pieces. -/
theorem firstEulerianJet_mem_hardyL2
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) :
    firstEulerianJet n hm Pprof i ∈ hardyL2 (n+1) := by
  apply (mem_hardyL2_iff_homogeneous_normal_pairings n hm Pprof _).2
  intro d P hP
  exact firstEulerianJet_normal_pairing_zero n hm Pprof i P
    ((mem_homogeneousMonogenicSubmodule P).1 hP).2

/-- Ordinary weak equation for the corrected first jet.
Subtract the pairing of the same fixed constant from the
reproducing identity. Since the resulting column vanishes at
zero, the derivative of the transported test cancels here too.
The remaining term is the actual fixed-function Gram variation. -/
theorem firstEulerianJet_weak_pairing
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4)
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (hmono : ∀ t ∈ admissibleParameters (n+1) hm Pprof,
      g ∈ monogenicInner ((Pprof).domain (unitBallDomain (n+1)) t)) :
    inner ℝ (radialMonogenicTest n hm Pprof g 0) (firstEulerianJet n hm Pprof i) +
      direction (coordinateDirection i)
        (boundaryRealPairing (n+1) hm Pprof (fun x => g (euclideanSpaceEquiv (n+1) x))
          (fun _ => ballKernelConstant n)) 0 = 0 := by
  let a := ballKernelConstant n
  let U := admissibleParameters (n+1) hm Pprof
  let A := fun t => innerSL ℝ (radialMonogenicTest n hm Pprof g t)
  let S := radialSzegoColumn n hm Pprof
  let T := radialMonogenicTest n hm Pprof (fun _ => a)
  let Z := fun t => S t - T t
  let B := boundaryRealPairing (n+1) hm Pprof
    (fun x => g (euclideanSpaceEquiv (n+1) x)) (fun _ => a)
  have hU := admissibleParameters_isOpen (n+1) hm Pprof
  have h0 := zero_mem_admissibleParameters (n+1) hm Pprof
  have hA : ContDiffOn ℝ ∞ A U :=
    (innerSL ℝ).contDiff.comp_contDiffOn (radialMonogenicTest_smooth n hm Pprof g hg)
  have hS := radialSzegoColumn_smooth n hm Pprof
  have hT : ContDiffOn ℝ ∞ T U :=
    radialMonogenicTest_smooth n hm Pprof (fun _ => a) contDiff_const
  have hZ : ContDiffOn ℝ ∞ Z U := hS.sub hT
  have hB (t : Parameters) : A t (T t) = B t := by
    unfold A T B radialMonogenicTest radialSmoothTest boundaryRealPairing
    exact (radialBoundaryTransport (n+1) hm Pprof t).inner_map_map _ _
  have hrep : EqOn (fun t => A t (Z t))
      (fun t => cliffordScalarCoord (n+1) (g 0) - B t) U := by
    intro t ht
    change A t (S t - T t) = _
    rw [map_sub, hB]
    congr 1
    change inner ℝ (radialMonogenicTest n hm Pprof g t) (S t) = _
    rw [real_inner_comm]
    exact radialSzego_reproduces_monogenic_real n hm Pprof g t (hmono t ht)
  have hz0 : Z 0 = 0 :=
    sub_eq_zero.mpr (radialSzegoColumn_zero_eq_constantTest n hm Pprof)
  have hd := direction_congr_on hU hrep (coordinateDirection i) h0
  rw [direction_clm_apply hU (hA.of_le (by simp)) (hZ.of_le (by simp))
    (coordinateDirection i) h0, hz0, map_zero, zero_add] at hd
  have hSd := (hS.differentiableOn (by simp) 0 h0).differentiableAt (hU.mem_nhds h0)
  have hTd := (hT.differentiableOn (by simp) 0 h0).differentiableAt (hU.mem_nhds h0)
  have he : direction (coordinateDirection i) Z 0 = firstEulerianJet n hm Pprof i := by
    change DifferentiableAt ℝ S 0 at hSd
    change fderiv ℝ (fun t => S t - T t) 0 (coordinateDirection i) = _
    rw [fderiv_fun_sub hSd hTd]
    rfl
  rw [he] at hd
  have hBd : DifferentiableAt ℝ B 0 := by
    have hsm := smooth_boundaryRealPairing (n+1) hm Pprof hg
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Ambient (n+1) =>
        cliffordEuclideanCoord (n+1) a))
    exact (hsm.differentiableOn (by simp) 0
      (zero_mem_surfaceNeighborhood (n+1) hm Pprof)).differentiableAt
        ((surfaceNeighborhood_isOpen (n+1) hm Pprof).mem_nhds
          (zero_mem_surfaceNeighborhood (n+1) hm Pprof))
  have hneg : direction (coordinateDirection i)
      (fun t => cliffordScalarCoord (n+1) (g 0) - B t) 0 =
      -direction (coordinateDirection i) B 0 := by
    unfold direction
    rw [fderiv_fun_sub (differentiableAt_const _) hBd]
    simp
  rw [hneg] at hd
  change inner ℝ (radialMonogenicTest n hm Pprof g 0) (firstEulerianJet n hm Pprof i) =
    -direction (coordinateDirection i) B 0 at hd
  change inner ℝ (radialMonogenicTest n hm Pprof g 0) (firstEulerianJet n hm Pprof i) +
    direction (coordinateDirection i) B 0 = 0
  rw [hd, neg_add_cancel]

/-- With the fixed-function variation evaluated, the corrected
first jet satisfies precisely the Eulerian weak equation with
the full area term n=m-1, not the half-density coefficient.
This identifies its matrix elements without bounding N on L². -/
theorem firstEulerianJet_weak_integral
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4)
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (hmono : ∀ t ∈ admissibleParameters (n+1) hm Pprof,
      g ∈ monogenicInner ((Pprof).domain (unitBallDomain (n+1)) t)) :
    inner ℝ (radialMonogenicTest n hm Pprof g 0) (firstEulerianJet n hm Pprof i) +
      ∫ θ : unitSphere (n+1), (Pprof).bump i θ *
        (⟪fderiv ℝ (fun x => cliffordEuclideanCoord (n+1)
            (g (euclideanSpaceEquiv (n+1) x))) θ.1 θ.1,
          cliffordEuclideanCoord (n+1) (ballKernelConstant n)⟫_ℝ +
         (n : ℝ) * ⟪cliffordEuclideanCoord (n+1)
            (g (euclideanSpaceEquiv (n+1) θ.1)),
          cliffordEuclideanCoord (n+1) (ballKernelConstant n)⟫_ℝ)
        ∂sphereMeasure (n+1) = 0 := by
  have hrec := firstEulerianJet_weak_pairing n hm Pprof i g hg hmono
  have ha : ContDiff ℝ ∞ (fun _ : Ambient (n+1) =>
    cliffordEuclideanCoord (n+1) (ballKernelConstant n)) := contDiff_const
  have hsm := smooth_boundaryRealPairing (n+1) hm Pprof hg ha
  have hd := (hsm.differentiableOn (by simp) 0
    (zero_mem_surfaceNeighborhood (n+1) hm Pprof)).differentiableAt
      ((surfaceNeighborhood_isOpen (n+1) hm Pprof).mem_nhds
        (zero_mem_surfaceNeighborhood (n+1) hm Pprof))
  rw [← directionalDerivative_eq_direction hd,
    boundaryRealPairing_first_variation (n+1) hm Pprof hg ha i] at hrec
  simpa using hrec

/-! ## Spectral identification of the corrected first jet -/

/-- The actual cap bump times the constant ball kernel, in the
fixed sphere Hilbert space. Use the continuous representative,
rather than an unbounded multiplication operator on L². -/
def firstBumpColumn (n : ℕ) (_hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) :
    CliffordSphereL2 (n+1) :=
  ContinuousMap.toLp
    (E := EuclideanSpace ℝ (Finset (Fin (n+1))))
    2 (sphereMeasure (n+1)) ℝ
    { toFun := fun θ : unitSphere (n+1) =>
        (Pprof).bump i θ •
          cliffordEuclideanCoord (n+1) (ballKernelConstant n)
      continuous_toFun :=
        (((Pprof).smooth i).continuous.comp
          continuous_subtype_val).smul continuous_const }

theorem firstBumpColumn_ae_eq
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) :
    firstBumpColumn n hm Pprof i =ᵐ[sphereMeasure (n+1)]
      fun θ => (Pprof).bump i θ •
        cliffordEuclideanCoord (n+1) (ballKernelConstant n) := by
  unfold firstBumpColumn
  exact ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (sphereMeasure (n+1)) _

theorem firstEulerianJet_homogeneous_pairing
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4)
    (d : ℕ) (P : CliffordPolynomial (n+1))
    (hP : P ∈ homogeneousMonogenicSubmodule (n+1) d) :
    inner ℝ (sphereRestrictL2 (n+1) P) (firstEulerianJet n hm Pprof i) =
      -((d : ℝ) + (n : ℝ)) *
        inner ℝ (sphereRestrictL2 (n+1) P) (firstBumpColumn n hm Pprof i) := by
  let g := cliffordPolynomialRealize (n+1) P
  have hmono : ∀ t ∈ admissibleParameters (n+1) hm Pprof,
      g ∈ monogenicInner
        ((Pprof).domain (unitBallDomain (n+1)) t) := by
    have hp := polynomialMonogenic_realize_smoothMonogenic
      ((mem_homogeneousMonogenicSubmodule P).1 hP).2
    intro t ht
    exact ⟨hp.1, fun x hx => congrFun hp.2 x⟩
  have h := firstEulerianJet_weak_integral n hm Pprof i g
    (polynomial_test_smooth n P) hmono
  rw [radialMonogenicTest_zero_polynomial n hm Pprof P] at h
  have hInt :
      (∫ θ : unitSphere (n+1), (Pprof).bump i θ *
        (⟪fderiv ℝ (fun x => cliffordEuclideanCoord (n+1)
            (g (euclideanSpaceEquiv (n+1) x))) θ.1 θ.1,
          cliffordEuclideanCoord (n+1) (ballKernelConstant n)⟫_ℝ +
         (n : ℝ) * ⟪cliffordEuclideanCoord (n+1)
            (g (euclideanSpaceEquiv (n+1) θ.1)),
          cliffordEuclideanCoord (n+1) (ballKernelConstant n)⟫_ℝ)
        ∂sphereMeasure (n+1)) =
        ((d : ℝ) + (n : ℝ)) *
          inner ℝ (sphereRestrictL2 (n+1) P) (firstBumpColumn n hm Pprof i) := by
    rw [L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [sphereRestrictL2_ae_eq P, firstBumpColumn_ae_eq n hm Pprof i]
      with θ hθ hb
    rw [hθ, hb, show fderiv ℝ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))) θ.1 θ.1 =
      (d : ℝ) • cliffordEuclideanCoord (n+1)
        (g (euclideanSpaceEquiv (n+1) θ.1)) from
          polynomial_test_radialDerivative n d P hP θ.1]
    change _ = ((d : ℝ) + (n : ℝ)) *
      ⟪cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) θ.1)),
        (Pprof).bump i θ •
          cliffordEuclideanCoord (n+1) (ballKernelConstant n)⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hInt] at h
  linarith only [h]

/-- The genuine corrected first jet, projected onto one actual
homogeneous Hardy piece, is minus (degree+n) times the projection
of the genuine normalized bump column. This is the first spectral
Eulerian recurrence on the released spherical decomposition. -/
theorem firstEulerianJet_starProjection_inl
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) (d : ℕ) :
    (sphericalDiracPiece (n+1) (.inl d)).starProjection
        (firstEulerianJet n hm Pprof i) =
      (-((d : ℝ) + (n : ℝ))) •
        (sphericalDiracPiece (n+1) (.inl d)).starProjection
          (firstBumpColumn n hm Pprof i) := by
  rw [← map_smul]
  apply starProjection_inl_eq_of_homogeneous_pairings
  intro Q hQ
  rw [real_inner_smul_right]
  exact firstEulerianJet_homogeneous_pairing n hm Pprof i d Q hQ

theorem firstBumpColumn_mem_hardyDegreeGraph_one
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) :
    let p := hardyProjection (n+1) (firstBumpColumn n hm Pprof i)
    (p, -firstEulerianJet n hm Pprof i - ((n : ℝ)-1) • p) ∈
      ExistingAbelRegularity.hardyDegreeGraph (n+1) 1 := by
  let p := hardyProjection (n+1) (firstBumpColumn n hm Pprof i)
  let x := firstEulerianJet n hm Pprof i
  let y := -x - ((n : ℝ)-1) • p
  have hp : p ∈ hardyL2 (n+1) :=
    (hardyL2 (n+1)).starProjection_apply_mem _
  have hx : x ∈ hardyL2 (n+1) := firstEulerianJet_mem_hardyL2 n hm Pprof i
  have hy : y ∈ hardyL2 (n+1) :=
    (hardyL2 (n+1)).sub_mem ((hardyL2 (n+1)).neg_mem hx)
      ((hardyL2 (n+1)).smul_mem _ hp)
  have hproj (j : ℕ ⊕ ℕ) :
      (sphericalDiracPiece (n+1) j).starProjection y =
        ExistingAbelRegularity.degreeWeight (n+1) 1 j •
          (sphericalDiracPiece (n+1) j).starProjection p := by
    cases j with
    | inl d =>
        have h := firstEulerianJet_starProjection_inl n hm Pprof i d
        change (sphericalDiracPiece (n+1) (.inl d)).starProjection x = _ at h
        rw [← starProjection_inl_hardyProjection (n+1) d (firstBumpColumn n hm Pprof i)] at h
        change (sphericalDiracPiece (n+1) (.inl d)).starProjection x =
          (-((d : ℝ)+(n : ℝ))) •
            (sphericalDiracPiece (n+1) (.inl d)).starProjection p at h
        simp only [y, map_sub, map_neg, map_smul, h,
          ExistingAbelRegularity.degreeWeight_inl, pow_one]
        module
    | inr d =>
        rw [ExistingAbelRegularity.starProjection_inr_eq_zero_of_mem_hardyL2 hy,
          ExistingAbelRegularity.starProjection_inr_eq_zero_of_mem_hardyL2 hp,
          smul_zero]
  change (p,y) ∈ ExistingAbelRegularity.hardyDegreeGraph (n+1) 1
  refine ⟨?_, hp, hy⟩
  change (p,y) ∈ ExistingAbelRegularity.diagonalGraph (n+1)
    (ExistingAbelRegularity.degreeWeight (n+1) 1)
  rw [mem_graph_diagonalOperator_iff _ sphericalDiracPiece_isHilbertSum]
  refine ⟨?_, hproj⟩
  rw [mem_diagonalDomain]
  simpa only [← hproj] using
    (hasSum_norm_sq_starProjection_of_isHilbertSum
      sphericalDiracPiece_isHilbertSum y).summable

/-- Apply the smooth-trace degree-domain estimate to the actual
normalized bump multiplying the constant ball kernel. -/
theorem firstBumpColumn_hardyProjection_mem_degreeDomain
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) (s : ℕ) :
    hardyProjection (n+1) (firstBumpColumn n hm Pprof i) ∈
      diagonalDomain (sphericalDiracPiece (n+1))
        (ExistingAbelRegularity.degreeWeight (n+1) s) := by
  let f : Ambient (n+1) → EuclideanSpace ℝ (Finset (Fin (n+1))) :=
    fun x => (Pprof).bump i x •
      cliffordEuclideanCoord (n+1) (ballKernelConstant n)
  have hf : ContDiff ℝ ∞ f :=
    ((Pprof).smooth i).smul contDiff_const
  have htrace : firstBumpColumn n hm Pprof i =
      ExistingSphereGradientIBP.smoothSphereTrace f hf := by
    apply Lp.ext
    exact (firstBumpColumn_ae_eq n hm Pprof i).trans
      (ExistingSphereGradientIBP.smoothSphereTrace_ae f hf).symm
  rw [htrace]
  exact ExistingSphereGradientIBP.hardyProjection_smoothSphereTrace_mem_degreeDomain
    (by omega) s f hf

/-- The corrected first jet belongs to every finite degree domain.
Its exact spectral formula costs only one additional degree weight
on the smooth projected bump. This is a square-summability statement
about the actual first jet, not a smoothness assumption about the
moving Szegő column. -/
theorem firstEulerianJet_mem_degreeDomain
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) (s : ℕ) :
    firstEulerianJet n hm Pprof i ∈
      diagonalDomain (sphericalDiracPiece (n+1))
        (ExistingAbelRegularity.degreeWeight (n+1) s) := by
  let x := firstEulerianJet n hm Pprof i
  let p := hardyProjection (n+1) (firstBumpColumn n hm Pprof i)
  have hx := firstEulerianJet_mem_hardyL2 n hm Pprof i
  have hp : p ∈ hardyL2 (n+1) := (hardyL2 (n+1)).starProjection_apply_mem _
  have hsum := firstBumpColumn_hardyProjection_mem_degreeDomain n hm Pprof i (s+1)
  change p ∈ diagonalDomain (sphericalDiracPiece (n+1))
    (ExistingAbelRegularity.degreeWeight (n+1) (s+1)) at hsum
  rw [mem_diagonalDomain] at hsum ⊢
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    (hsum.mul_left ((n : ℝ)^2))
  intro j
  cases j with
  | inr d =>
      rw [ExistingAbelRegularity.starProjection_inr_eq_zero_of_mem_hardyL2 hx,
        ExistingAbelRegularity.starProjection_inr_eq_zero_of_mem_hardyL2 hp]
      simp
  | inl d =>
      have h := firstEulerianJet_starProjection_inl n hm Pprof i d
      rw [← starProjection_inl_hardyProjection (n+1) d
        (firstBumpColumn n hm Pprof i)] at h
      change (sphericalDiracPiece (n+1) (.inl d)).starProjection x =
        (-((d : ℝ)+(n : ℝ))) •
          (sphericalDiracPiece (n+1) (.inl d)).starProjection p at h
      rw [ExistingAbelRegularity.degreeWeight_inl,
        ExistingAbelRegularity.degreeWeight_inl,h,smul_smul]
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have hw : 0 ≤ (1+(d : ℝ))^s := by positivity
      have hcoeff : (d : ℝ)+n ≤ (n : ℝ)*(1+(d : ℝ)) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hn) hd]
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg hw, abs_of_nonneg (add_nonneg hd (Nat.cast_nonneg n)),
        abs_of_nonneg (pow_nonneg (by positivity : 0 ≤ 1+(d : ℝ)) _)]
      rw [← mul_pow, pow_succ (1+(d : ℝ)) s]
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ ((1+(d : ℝ))^s * ((n : ℝ)*(1+(d : ℝ)))) *
            ‖(sphericalDiracPiece (n+1) (.inl d)).starProjection p‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hw)
            (norm_nonneg _)
        _ = _ := by ring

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

theorem radialMonogenicTest_constant_zero_ae
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (a : EuclideanCliffordAlgebra (n+1)) :
    radialMonogenicTest n hm k (fun _ => a) 0 =ᵐ[sphereMeasure (n+1)]
      fun _ => cliffordEuclideanCoord (n+1) a :=
  ExistingGeneralRadial.radialMonogenicTest_constant_zero_ae n hm (profiles (n+1) hm k) a

/-- The actual zeroth Szegő jet equals the transported fixed
constant at zero deformation. This is an L² identity, not an
assumption of a smooth family of Eulerian traces. -/
theorem radialSzegoColumn_zero_eq_constantTest
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) :
    radialSzegoColumn n hm k 0 =
      radialMonogenicTest n hm k (fun _ => ballKernelConstant n) 0 :=
  ExistingGeneralRadial.radialSzegoColumn_zero_eq_constantTest n hm (profiles (n+1) hm k)

/-- First Eulerian jet candidate obtained by subtracting the
motion/weight derivative of the genuine constant ball kernel.
The radial derivative of that constant is zero, so the
subtracted term is exactly (m-1)/2 times h_i times k_empty. -/
def firstEulerianJet (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) :
    CliffordSphereL2 (n+1) :=
  direction (coordinateDirection i) (radialSzegoColumn n hm k) 0 -
    direction (coordinateDirection i)
      (radialMonogenicTest n hm k (fun _ => ballKernelConstant n)) 0

theorem firstEulerianJet_ae_eq
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) :
    firstEulerianJet n hm k i =ᵐ[sphereMeasure (n+1)]
      fun θ => (direction (coordinateDirection i) (radialSzegoColumn n hm k) 0) θ -
        (profiles (n+1) hm k).bump i θ •
          (((n : ℝ)/2) • cliffordEuclideanCoord (n+1) (ballKernelConstant n)) :=
  ExistingGeneralRadial.firstEulerianJet_ae_eq n hm (profiles (n+1) hm k) i

/-- The corrected first jet is orthogonal to the normal
polynomial tests. Subtract the moving normal Green pairing
against the fixed constant from the moving Szegő orthogonality
identity before differentiating. Their difference is zero at
t=0, so the derivative of the normal test drops out altogether.
No formula for that derivative or Sobolev estimate is needed. -/
theorem firstEulerianJet_normal_pairing_zero
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (P : CliffordPolynomial (n+1)) (hP : PolynomialMonogenic P) :
    inner ℝ (radialNormalMonogenicTest n hm k
      (cliffordPolynomialRealize (n+1) P) 0) (firstEulerianJet n hm k i) = 0 :=
  ExistingGeneralRadial.firstEulerianJet_normal_pairing_zero n hm (profiles (n+1) hm k) i P hP

/-- First-order Hardy identification in the actual sphere L²
space, with no Eulerian smooth-extension assumption. The
normal polynomial tests span the complementary spectral pieces. -/
theorem firstEulerianJet_mem_hardyL2
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) :
    firstEulerianJet n hm k i ∈ hardyL2 (n+1) :=
  ExistingGeneralRadial.firstEulerianJet_mem_hardyL2 n hm (profiles (n+1) hm k) i

/-- Ordinary weak equation for the corrected first jet.
Subtract the pairing of the same fixed constant from the
reproducing identity. Since the resulting column vanishes at
zero, the derivative of the transported test cancels here too.
The remaining term is the actual fixed-function Gram variation. -/
theorem firstEulerianJet_weak_pairing
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (hmono : ∀ t ∈ admissibleParameters (n+1) hm k,
      g ∈ monogenicInner ((profiles (n+1) hm k).domain (unitBallDomain (n+1)) t)) :
    inner ℝ (radialMonogenicTest n hm k g 0) (firstEulerianJet n hm k i) +
      direction (coordinateDirection i)
        (boundaryRealPairing (n+1) hm k (fun x => g (euclideanSpaceEquiv (n+1) x))
          (fun _ => ballKernelConstant n)) 0 = 0 :=
  ExistingGeneralRadial.firstEulerianJet_weak_pairing n hm (profiles (n+1) hm k) i g hg hmono

/-- With the fixed-function variation evaluated, the corrected
first jet satisfies precisely the Eulerian weak equation with
the full area term n=m-1, not the half-density coefficient.
This identifies its matrix elements without bounding N on L². -/
theorem firstEulerianJet_weak_integral
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (hmono : ∀ t ∈ admissibleParameters (n+1) hm k,
      g ∈ monogenicInner ((profiles (n+1) hm k).domain (unitBallDomain (n+1)) t)) :
    inner ℝ (radialMonogenicTest n hm k g 0) (firstEulerianJet n hm k i) +
      ∫ θ : unitSphere (n+1), (profiles (n+1) hm k).bump i θ *
        (⟪fderiv ℝ (fun x => cliffordEuclideanCoord (n+1)
            (g (euclideanSpaceEquiv (n+1) x))) θ.1 θ.1,
          cliffordEuclideanCoord (n+1) (ballKernelConstant n)⟫_ℝ +
         (n : ℝ) * ⟪cliffordEuclideanCoord (n+1)
            (g (euclideanSpaceEquiv (n+1) θ.1)),
          cliffordEuclideanCoord (n+1) (ballKernelConstant n)⟫_ℝ)
        ∂sphereMeasure (n+1) = 0 :=
  ExistingGeneralRadial.firstEulerianJet_weak_integral n hm (profiles (n+1) hm k) i g hg hmono

/-- The actual cap bump times the constant ball kernel, in the
fixed sphere Hilbert space. Use the continuous representative,
rather than an unbounded multiplication operator on L². -/
def firstBumpColumn (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) :
    CliffordSphereL2 (n+1) :=
  ContinuousMap.toLp
    (E := EuclideanSpace ℝ (Finset (Fin (n+1))))
    2 (sphereMeasure (n+1)) ℝ
    { toFun := fun θ : unitSphere (n+1) =>
        (profiles (n+1) hm k).bump i θ •
          cliffordEuclideanCoord (n+1) (ballKernelConstant n)
      continuous_toFun :=
        (((profiles (n+1) hm k).smooth i).continuous.comp
          continuous_subtype_val).smul continuous_const }

theorem firstBumpColumn_ae_eq
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) :
    firstBumpColumn n hm k i =ᵐ[sphereMeasure (n+1)]
      fun θ => (profiles (n+1) hm k).bump i θ •
        cliffordEuclideanCoord (n+1) (ballKernelConstant n) :=
  ExistingGeneralRadial.firstBumpColumn_ae_eq n hm (profiles (n+1) hm k) i

/-- Exact degree-d matrix elements of the corrected first Eulerian
jet. The two half-Jacobian contributions have combined to n=m-1.
There is no degree truncation or implicit L² boundedness of N. -/
theorem firstEulerianJet_homogeneous_pairing
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (d : ℕ) (P : CliffordPolynomial (n+1))
    (hP : P ∈ homogeneousMonogenicSubmodule (n+1) d) :
    inner ℝ (sphereRestrictL2 (n+1) P) (firstEulerianJet n hm k i) =
      -((d : ℝ) + (n : ℝ)) *
        inner ℝ (sphereRestrictL2 (n+1) P) (firstBumpColumn n hm k i) :=
  ExistingGeneralRadial.firstEulerianJet_homogeneous_pairing n hm (profiles (n+1) hm k) i d P hP

/-- The genuine corrected first jet, projected onto one actual
homogeneous Hardy piece, is minus (degree+n) times the projection
of the genuine normalized bump column. This is the first spectral
Eulerian recurrence on the released spherical decomposition. -/
theorem firstEulerianJet_starProjection_inl
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) (d : ℕ) :
    (sphericalDiracPiece (n+1) (.inl d)).starProjection
        (firstEulerianJet n hm k i) =
      (-((d : ℝ) + (n : ℝ))) •
        (sphericalDiracPiece (n+1) (.inl d)).starProjection
          (firstBumpColumn n hm k i) :=
  ExistingGeneralRadial.firstEulerianJet_starProjection_inl n hm (profiles (n+1) hm k) i d

/-- The actual projected bump is in the first degree graph.
This uses the actual first-jet spectral formula: writing
p = P₀(h_i k₀), the second graph component is
(1+N)p = -k_i - (n-1)p. Thus one degree of graph regularity
follows unconditionally from the existence of the first L² jet.
This does not assert higher graph regularity of k_i. -/
theorem firstBumpColumn_mem_hardyDegreeGraph_one
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) :
    let p := hardyProjection (n+1) (firstBumpColumn n hm k i)
    (p, -firstEulerianJet n hm k i - ((n : ℝ)-1) • p) ∈
      ExistingAbelRegularity.hardyDegreeGraph (n+1) 1 :=
  ExistingGeneralRadial.firstBumpColumn_mem_hardyDegreeGraph_one n hm (profiles (n+1) hm k) i

/-- Apply the smooth-trace degree-domain estimate to the actual
normalized bump multiplying the constant ball kernel. -/
theorem firstBumpColumn_hardyProjection_mem_degreeDomain
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) (s : ℕ) :
    hardyProjection (n+1) (firstBumpColumn n hm k i) ∈
      diagonalDomain (sphericalDiracPiece (n+1))
        (ExistingAbelRegularity.degreeWeight (n+1) s) :=
  ExistingGeneralRadial.firstBumpColumn_hardyProjection_mem_degreeDomain n hm (profiles (n+1) hm k) i s

/-- The corrected first jet belongs to every finite degree domain.
Its exact spectral formula costs only one additional degree weight
on the smooth projected bump. This is a square-summability statement
about the actual first jet, not a smoothness assumption about the
moving Szegő column. -/
theorem firstEulerianJet_mem_degreeDomain
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) (s : ℕ) :
    firstEulerianJet n hm k i ∈
      diagonalDomain (sphericalDiracPiece (n+1))
        (ExistingAbelRegularity.degreeWeight (n+1) s) :=
  ExistingGeneralRadial.firstEulerianJet_mem_degreeDomain n hm (profiles (n+1) hm k) i s

end CliffordAnalysis.SzegoDiagonals.ExistingMonogenicReproduction
