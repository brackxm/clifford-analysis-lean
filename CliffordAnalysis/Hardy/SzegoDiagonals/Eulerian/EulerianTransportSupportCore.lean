/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Eulerian.EulerianDegreeRecurrence

@[expose] public section

/-!
# Exact cross-cap transport cancellation for the genuine test derivatives

Ordinary and normal transported test variations are supported on the
actual cap that is differentiated. At a zero of the nonnegative bump
its gradient also vanishes, so the moving normal has zero variation
there. In particular a first test derivative annihilates a first
transport correction on a different cap, even if the corrected input
is merely in L². This is the cancellation needed in every subset
recurrence, not a formal smooth continuation of a Hardy vector.

Uncompiled source candidates; kernel verification is still required.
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
open ExistingMonogenicReproduction ExistingSecondEulerianJet
open ExistingSmoothMultiplierDegree ExistingEulerianDegreeRecurrence
open ExistingCauchyColumn ExistingSmoothSurfaceVariation ExistingRadialPairing
open ExistingRadialWeight ExistingKernelSmoothness ExistingParametricL2
open ExistingTransportedTests ExistingTwoSiteKernelSupport
open RadialGramDensity ReproducingDifferentiation

/-- If a particular label's bump vanishes at a site, the site
has a valid active-coordinate witness DIFFERENT from that label.
Nonnegative profiles have zero derivative at a zero of the bump. -/
theorem exists_siteWitness_ne_of_bump_zero
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (θ : unitSphere (n + 1)) (a : Fin 4)
    (ha : (Pprof).bump a θ = 0) :
    ∃ i : Fin 4, i ≠ a ∧
      ∀ t s : Parameters, t i = s i →
        sampledRadiusSlope n hm Pprof θ t =
          sampledRadiusSlope n hm Pprof θ s := by
  obtain ⟨i, hi⟩ := exists_single_active_profile
    (Pprof).bump
    (SeparatedProfileAssumptions.nonneg (P := Pprof))
    (SeparatedProfileAssumptions.disjoint (P := Pprof)) θ.1
  by_cases hia : i = a
  · subst i
    have hall : ∀ b : Fin 4,
        (Pprof).bump b θ = 0 := by
      intro b
      by_cases hba : b = a
      · simpa only [hba] using ha
      · exact (hi b hba).1
    have hex : ∃ j : Fin 4, j ≠ a := by
      by_cases h : a = 0
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨0, Ne.symm h⟩
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, hj,
      sampledRadiusSlope_depends_on_of_other_bumps_zero n hm Pprof θ j
        (fun b _ => hall b)⟩
  · exact ⟨i, hia,
      sampledRadiusSlope_depends_on_of_other_bumps_zero n hm Pprof θ i
        (fun b hb => (hi b hb).1)⟩

theorem bump_zero_of_other_nonzero
    (n : ℕ) (_hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof] (i j : Fin 4) (hij : i ≠ j)
    (θ : unitSphere (n+1))
    (hi : (Pprof).bump i θ ≠ 0) :
    (Pprof).bump j θ = 0 := by
  by_contra hj
  exact Set.disjoint_left.mp (SeparatedProfileAssumptions.disjoint (P := Pprof) i j hij)
    (show θ.1 ∈ Function.support ((Pprof).bump i) from hi)
    (show θ.1 ∈ Function.support ((Pprof).bump j) from hj)

theorem capMultiplier_disjoint_apply
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof] (i j : Fin 4) (hij : i ≠ j)
    (f : CliffordSphereL2 (n+1)) :
    capMultiplier n hm Pprof i (capMultiplier n hm Pprof j f) = 0 := by
  apply Lp.ext
  filter_upwards [capMultiplier_ae n hm Pprof i (capMultiplier n hm Pprof j f),
    capMultiplier_ae n hm Pprof j f,
    (Lp.coeFn_zero (E := E (n+1)) (p := 2) (μ := sphereMeasure (n+1)))]
    with θ h₁ h₂ h₀
  rw [h₁,h₂,h₀]
  by_cases hi : (Pprof).bump i θ = 0
  · simp [hi]
  · simp [bump_zero_of_other_nonzero n hm Pprof i j hij θ hi]

/-- The actual first normal-test variation has the differentiated
finite-data representative on the sphere. -/
theorem normalTest_direction_ae_eq
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (i : Fin 4) :
    direction (coordinateDirection i) (radialNormalMonogenicTest n hm Pprof g) 0
      =ᵐ[sphereMeasure (n+1)] fun θ =>
        direction (coordinateDirection i)
          (fun t => normalTestKernel n g (t,surfaceData (n+1) hm Pprof θ)) 0 := by
  exact iterDirection_kernelL2_ae_eq (sphereMeasure (n + 1))
    (cauchyRegion_isOpen (n + 1)) (continuous_surfaceData (n + 1) hm Pprof)
    (admissibleParameters_isOpen (n + 1) hm Pprof)
    (fun t ht θ => surfaceData_mem_cauchyRegion (n + 1) hm Pprof t ht θ)
    (fun t ht => radialNormalMonogenicTest_eq_kernelL2 n hm Pprof g hg t ht)
    coordinateDirection [i] ((smooth_normalTestKernel n g hg).of_le (by simp))
    (zero_mem_admissibleParameters (n + 1) hm Pprof)

/-- At a physical zero of the actual bump, the normal test has
zero parameter derivative, including the normal motion term. -/
theorem normalTestKernel_direction_zero_of_bump_zero
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (_hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (i : Fin 4) (θ : unitSphere (n+1))
    (hi : (Pprof).bump i θ = 0) :
    direction (coordinateDirection i)
      (fun t => normalTestKernel n g (t,surfaceData (n+1) hm Pprof θ)) 0 = 0 := by
  obtain ⟨a,hai,ha⟩ := exists_siteWitness_ne_of_bump_zero n hm Pprof θ i hi
  let F := fun t => normalTestKernel n g (t,surfaceData (n+1) hm Pprof θ)
  have hdep : DependsOnCoordinates {a} F := by
    intro t s hts
    have h := ha t s (hts a (by simp))
    obtain ⟨hJ,hX,hN⟩ := siteGeometry_eq_of_radiusSlope_eq n
      (surfaceData (n+1) hm Pprof θ) t s (congrArg Prod.fst h) (congrArg Prod.snd h)
    simp only [F,normalTestKernel,smoothTestKernel,hJ,hX,hN]
  exact congrFun (hdep.iterDirection_eq_zero [i]
    ⟨i, by simp, by simpa using hai.symm⟩) 0

/-- For any different cap, the normal derivative pairing
annihilates the entire range of its bounded multiplier. -/
theorem normal_derivative_capMultiplier_zero
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof] (i j : Fin 4) (hij : i ≠ j)
    (Q : CliffordPolynomial (n+1)) (f : CliffordSphereL2 (n+1)) :
    direction (coordinateDirection i)
      (fun t => innerSL ℝ (radialNormalMonogenicTest n hm Pprof
        (cliffordPolynomialRealize (n+1) Q) t)) 0
      (capMultiplier n hm Pprof j f) = 0 := by
  let g := cliffordPolynomialRealize (n+1) Q
  have ht := smooth_radialNormalMonogenicTest n hm Pprof g (polynomial_test_smooth n Q)
  have he := (iterDirection_comp_clm (admissibleParameters_isOpen (n+1) hm Pprof)
    ht coordinateDirection [i] (innerSL ℝ) (zero_mem_admissibleParameters (n+1) hm Pprof))
  change direction (coordinateDirection i)
      (fun t => innerSL ℝ (radialNormalMonogenicTest n hm Pprof g t)) 0 =
    innerSL ℝ (direction (coordinateDirection i) (radialNormalMonogenicTest n hm Pprof g) 0) at he
  rw [he]
  change inner ℝ (direction (coordinateDirection i) (radialNormalMonogenicTest n hm Pprof g) 0)
    (capMultiplier n hm Pprof j f) = 0
  rw [L2.inner_def]
  calc
    _ = ∫ _ : unitSphere (n+1), (0 : ℝ) ∂sphereMeasure (n+1) := by
      apply integral_congr_ae
      filter_upwards [normalTest_direction_ae_eq n hm Pprof g (polynomial_test_smooth n Q) i,
        capMultiplier_ae n hm Pprof j f] with θ hθ hf
      rw [hθ,hf]
      by_cases hi : (Pprof).bump i θ = 0
      · rw [normalTestKernel_direction_zero_of_bump_zero n hm Pprof g
          (polynomial_test_smooth n Q) i θ hi,inner_zero_left]
      · rw [bump_zero_of_other_nonzero n hm Pprof i j hij θ hi,zero_smul,inner_zero_right]
    _ = 0 := by simp

/-- The ordinary test derivative has the same cross-cap
annihilation, now directly from the homogeneous matrix element. -/
theorem ordinary_derivative_capMultiplier_zero
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof] (i j : Fin 4) (hij : i ≠ j)
    (d : ℕ) (Q : CliffordPolynomial (n+1))
    (hQ : Q ∈ homogeneousMonogenicSubmodule (n+1) d) (f : CliffordSphereL2 (n+1)) :
    direction (coordinateDirection i)
      (fun t => innerSL ℝ (radialMonogenicTest n hm Pprof
        (cliffordPolynomialRealize (n+1) Q) t)) 0
      (capMultiplier n hm Pprof j f) = 0 := by
  rw [ordinary_derivative_homogeneous n hm Pprof i d Q hQ,
    capMultiplier_disjoint_apply n hm Pprof i j hij,inner_zero_right,mul_zero]

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianTransportSupport

open ExistingEulerianTransportCorrection ExistingMonogenicReproduction
open ExistingSecondEulerianJet ExistingEulerianDegreeRecurrence
open ExistingSmoothMultiplierDegree ExistingAbelRegularity
open ExistingLocalizedFamilies ExistingRadialFamily ExistingCauchyRegularity
open ExistingCauchyColumn ExistingKernelSmoothness ExistingParametricL2
open ExistingSmoothSurfaceVariation ExistingRadialPairing ExistingTransportedTests
open ExistingTwoSiteKernelSupport
open RadialGramDensity ReproducingDifferentiation

theorem bump_zero_of_other_nonzero
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i j : Fin 4) (hij : i ≠ j)
    (θ : unitSphere (n+1))
    (hi : (profiles (n+1) hm k).bump i θ ≠ 0) :
    (profiles (n+1) hm k).bump j θ = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.bump_zero_of_other_nonzero n hm (profiles (n+1) hm k) i j hij θ hi

theorem capMultiplier_disjoint_apply
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i j : Fin 4) (hij : i ≠ j)
    (f : CliffordSphereL2 (n+1)) :
    capMultiplier n hm k i (capMultiplier n hm k j f) = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.capMultiplier_disjoint_apply n hm (profiles (n+1) hm k) i j hij f

/-- The actual first normal-test variation has the differentiated
finite-data representative on the sphere. -/
theorem normalTest_direction_ae_eq
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (i : Fin 4) :
    direction (coordinateDirection i) (radialNormalMonogenicTest n hm k g) 0
      =ᵐ[sphereMeasure (n+1)] fun θ =>
        direction (coordinateDirection i)
          (fun t => normalTestKernel n g (t,surfaceData (n+1) hm k θ)) 0 := by
  exact ExistingGeneralRadial.normalTest_direction_ae_eq n hm (profiles (n+1) hm k) g hg i

/-- At a physical zero of the actual bump, the normal test has
zero parameter derivative, including the normal motion term. -/
theorem normalTestKernel_direction_zero_of_bump_zero
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (g : EuclideanPoint (n+1) → EuclideanCliffordAlgebra (n+1))
    (hg : ContDiff ℝ ∞ (fun x : Ambient (n+1) =>
      cliffordEuclideanCoord (n+1) (g (euclideanSpaceEquiv (n+1) x))))
    (i : Fin 4) (θ : unitSphere (n+1))
    (hi : (profiles (n+1) hm k).bump i θ = 0) :
    direction (coordinateDirection i)
      (fun t => normalTestKernel n g (t,surfaceData (n+1) hm k θ)) 0 = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.normalTestKernel_direction_zero_of_bump_zero n hm (profiles (n+1) hm k) g hg i θ hi

/-- For any different cap, the normal derivative pairing
annihilates the entire range of its bounded multiplier. -/
theorem normal_derivative_capMultiplier_zero
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i j : Fin 4) (hij : i ≠ j)
    (Q : CliffordPolynomial (n+1)) (f : CliffordSphereL2 (n+1)) :
    direction (coordinateDirection i)
      (fun t => innerSL ℝ (radialNormalMonogenicTest n hm k
        (cliffordPolynomialRealize (n+1) Q) t)) 0
      (capMultiplier n hm k j f) = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.normal_derivative_capMultiplier_zero n hm (profiles (n+1) hm k) i j hij Q f

/-- The ordinary test derivative has the same cross-cap
annihilation, now directly from the homogeneous matrix element. -/
theorem ordinary_derivative_capMultiplier_zero
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i j : Fin 4) (hij : i ≠ j)
    (d : ℕ) (Q : CliffordPolynomial (n+1))
    (hQ : Q ∈ homogeneousMonogenicSubmodule (n+1) d) (f : CliffordSphereL2 (n+1)) :
    direction (coordinateDirection i)
      (fun t => innerSL ℝ (radialMonogenicTest n hm k
        (cliffordPolynomialRealize (n+1) Q) t)) 0
      (capMultiplier n hm k j f) = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.ordinary_derivative_capMultiplier_zero n hm (profiles (n+1) hm k) i j hij d Q hQ f

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianTransportSupport
