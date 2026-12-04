/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Hardy.FirstEulerianJet
public import CliffordAnalysis.Hardy.SzegoDiagonals.Hardy.DegreeScale

@[expose] public section

/-!
# The first transport correction on the actual Hardy degree domain

A smooth bump is a bounded multiplication operator on sphere L².
The radial plus half-density correction of a homogeneous Hardy test is
multiplication by h_i after the spectral multiplier N+n/2. The derivative
of the moving normal Green pairing extends from homogeneous polynomial
tests to every Hardy vector in the first degree domain by its actual
orthogonal spectral sum. No smooth extension across the sphere is assumed.

-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianTransportCorrection

open ExistingMonogenicReproduction ExistingLocalizedFamilies ExistingRadialFamily
open ExistingCauchyRegularity ExistingResolventJets ExistingTransportedTests
open ExistingAbelRegularity ReproducingDifferentiation RadialGramDensity
open ExistingCauchyColumn ExistingSmoothSurfaceVariation ExistingRadialPairing

/-- The real Hilbert space `L²` of Clifford-valued functions on the unit sphere. -/
abbrev H (m : ℕ) := CliffordSphereL2 m
/-- The Euclidean coordinate space of the Clifford algebra `ℝ_{0,m}`, indexed by blades. -/
abbrev E (m : ℕ) := EuclideanSpace ℝ (Finset (Fin m))

/-- A scalar continuous multiplier on actual spherical L². -/
theorem scalarMultiplier_memLp {m : ℕ} (h : C(unitSphere m, ℝ)) (f : H m) :
    MemLp (fun θ : unitSphere m => h θ • f θ) 2 (sphereMeasure m) := by
  apply ((Lp.memLp f).const_smul ‖h‖).of_le
    (h.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
  filter_upwards [] with θ
  change ‖h θ • f θ‖ ≤ ‖‖h‖ • f θ‖
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg h)]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [Real.norm_eq_abs] using h.norm_coe_le_norm θ) (norm_nonneg _)

/-- The product `h f` of an `L²` function `f` on the sphere with a continuous scalar function
`h`. -/
def scalarMultiplierValue {m : ℕ} (h : C(unitSphere m, ℝ)) (f : H m) : H m :=
  (scalarMultiplier_memLp h f).toLp _

theorem scalarMultiplierValue_ae {m : ℕ} (h : C(unitSphere m, ℝ)) (f : H m) :
    scalarMultiplierValue h f =ᵐ[sphereMeasure m] fun θ => h θ • f θ :=
  MemLp.coeFn_toLp _

/-- Multiplication by a continuous scalar function `h`, as a bounded operator on `L²` of the
sphere of norm at most `‖h‖`. -/
def scalarMultiplier {m : ℕ} (h : C(unitSphere m, ℝ)) : H m →L[ℝ] H m := by
  let L : H m →ₗ[ℝ] H m :=
    { toFun := scalarMultiplierValue h
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [scalarMultiplierValue_ae h (f+g), Lp.coeFn_add f g,
          Lp.coeFn_add (scalarMultiplierValue h f) (scalarMultiplierValue h g),
          scalarMultiplierValue_ae h f, scalarMultiplierValue_ae h g]
          with θ ha hb hc hd he
        rw [ha,hc,Pi.add_apply,hb,Pi.add_apply,hd,he,smul_add]
      map_smul' := fun a f => by
        simp only [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [scalarMultiplierValue_ae h (a • f), Lp.coeFn_smul a f,
          Lp.coeFn_smul a (scalarMultiplierValue h f), scalarMultiplierValue_ae h f]
          with θ ha hb hc hd
        rw [ha,hc,Pi.smul_apply,hb,Pi.smul_apply,hd,smul_comm] }
  refine L.mkContinuous ‖h‖ (fun f => ?_)
  change ‖scalarMultiplierValue h f‖ ≤ ‖h‖ * ‖f‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [scalarMultiplierValue_ae h f] with θ hθ
  rw [hθ,norm_smul]
  exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm θ) (norm_nonneg _)

theorem scalarMultiplier_ae {m : ℕ} (h : C(unitSphere m, ℝ)) (f : H m) :
    scalarMultiplier h f =ᵐ[sphereMeasure m] fun θ => h θ • f θ :=
  scalarMultiplierValue_ae h f

theorem inner_scalarMultiplier {m : ℕ} (h : C(unitSphere m, ℝ)) (f g : H m) :
    inner ℝ (scalarMultiplier h f) g = inner ℝ f (scalarMultiplier h g) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [scalarMultiplier_ae h f, scalarMultiplier_ae h g] with θ hf hg
  rw [hf,hg,real_inner_smul_left,real_inner_smul_right]

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianTransportCorrection

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingEulerianTransportCorrection

/-- Multiplication by the bump `h_i` of the radial profiles on `L²` of the sphere. -/
def capMultiplier (n : ℕ) (_hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) : H (n+1) →L[ℝ] H (n+1) :=
  scalarMultiplier
    ⟨fun θ => (Pprof).bump i θ,
      ((Pprof).smooth i).continuous.comp continuous_subtype_val⟩

theorem capMultiplier_ae (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) (f : H (n+1)) :
    capMultiplier n hm Pprof i f =ᵐ[sphereMeasure (n+1)]
      fun θ => (Pprof).bump i θ • f θ :=
  scalarMultiplier_ae _ _

theorem inner_capMultiplier (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) (f g : H (n+1)) :
    inner ℝ (capMultiplier n hm Pprof i f) g = inner ℝ f (capMultiplier n hm Pprof i g) :=
  inner_scalarMultiplier _ _ _

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianTransportCorrection

open ExistingMonogenicReproduction ExistingLocalizedFamilies ExistingRadialFamily
open ExistingCauchyRegularity ExistingResolventJets ExistingTransportedTests
open ExistingAbelRegularity ReproducingDifferentiation RadialGramDensity
open ExistingCauchyColumn ExistingSmoothSurfaceVariation ExistingRadialPairing

/-- Multiplication by the bump `h_i` of the localized profile family of index `k` on `L²` of
the sphere. -/
def capMultiplier (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) : H (n+1) →L[ℝ] H (n+1) :=
  scalarMultiplier
    ⟨fun θ => (profiles (n+1) hm k).bump i θ,
      ((profiles (n+1) hm k).smooth i).continuous.comp continuous_subtype_val⟩

theorem capMultiplier_ae (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) (f : H (n+1)) :
    capMultiplier n hm k i f =ᵐ[sphereMeasure (n+1)]
      fun θ => (profiles (n+1) hm k).bump i θ • f θ :=
  scalarMultiplier_ae _ _

theorem inner_capMultiplier (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) (f g : H (n+1)) :
    inner ℝ (capMultiplier n hm k i f) g = inner ℝ f (capMultiplier n hm k i g) :=
  inner_scalarMultiplier _ _ _

/-- The shifted degree is only defined on the genuine first degree domain. -/
def shiftCoeff (m : ℕ) (c : ℝ) (j : ℕ ⊕ ℕ) : ℝ :=
  -sphericalDiracEigenvalue m j + c

theorem shiftCoeff_inl (m d : ℕ) (c : ℝ) : shiftCoeff m c (.inl d) = (d : ℝ)+c := by
  simp [shiftCoeff,sphericalDiracEigenvalue]

theorem mem_shiftDomain {m : ℕ} (c : ℝ) {f : H m}
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m 1)) :
    f ∈ diagonalDomain (sphericalDiracPiece m) (shiftCoeff m c) := by
  refine mem_diagonalDomain_of_abs_le (shiftCoeff m c)
    sphericalDiracPiece_isHilbertSum (ν := degreeWeight m 1) (l := degreeWeight m 1)
    (a := 1) (b := 0) (c := |c|) zero_le_one le_rfl ?_ hf hf
  intro j
  calc
    |shiftCoeff m c j| ≤ |-sphericalDiracEigenvalue m j| + |c| := abs_add_le _ _
    _ ≤ _ := by
      simp only [abs_neg,degreeWeight,pow_one,one_mul,zero_mul,add_zero]
      rw [abs_of_nonneg (by positivity : 0 ≤ 1 + |sphericalDiracEigenvalue m j|)]
      linarith

/-- The shifted degree operator `N + c`, defined on the first degree domain by its spectral
sum `∑_j (d_j + c) P_j f`. -/
def shiftedDegree {m : ℕ} (c : ℝ) (f : H m)
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m 1)) : H m :=
  diagonalOperator sphericalDiracPiece_isHilbertSum.OrthogonalFamily (shiftCoeff m c)
    ⟨f,mem_shiftDomain c hf⟩

theorem hasSum_shiftedDegree {m : ℕ} (c : ℝ) (f : H m)
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m 1)) :
    HasSum (fun j => shiftCoeff m c j • (sphericalDiracPiece m j).starProjection f)
      (shiftedDegree c f hf) :=
  hasSum_diagonalOperator sphericalDiracPiece_isHilbertSum.OrthogonalFamily
    (shiftCoeff m c) ⟨f,mem_shiftDomain c hf⟩

theorem starProjection_shiftedDegree {m : ℕ} (c : ℝ) (f : H m)
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m 1)) (j : ℕ ⊕ ℕ) :
    (sphericalDiracPiece m j).starProjection (shiftedDegree c f hf) =
      shiftCoeff m c j • (sphericalDiracPiece m j).starProjection f :=
  starProjection_diagonalOperator sphericalDiracPiece_isHilbertSum.OrthogonalFamily
    (shiftCoeff m c) ⟨f,mem_shiftDomain c hf⟩ j

theorem shiftedDegree_mem_hardyL2 {m : ℕ} (c : ℝ) (f : H m)
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m 1))
    (hH : f ∈ hardyL2 m) : shiftedDegree c f hf ∈ hardyL2 m := by
  apply mem_hardyL2_of_forall_inr
  intro j
  rw [starProjection_shiftedDegree,starProjection_inr_eq_zero_of_mem_hardyL2 hH,smul_zero]

/-- The unshifted degree multiplier is exactly the negative of the
released unbounded angular operator, on the genuine first degree domain. -/
theorem shiftedDegree_zero_realizes_negative_angular {m : ℕ} (f : H m)
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m 1)) :
    (f,-shiftedDegree 0 f hf) ∈ (sphereAngularL2 m).graph := by
  change (f,-shiftedDegree 0 f hf) ∈
    (diagonalOperator sphericalDiracPiece_isHilbertSum.OrthogonalFamily
      (sphericalDiracEigenvalue m)).graph
  rw [mem_graph_diagonalOperator_iff (sphericalDiracEigenvalue m)
    sphericalDiracPiece_isHilbertSum]
  refine ⟨?_,fun j => ?_⟩
  · have hd := mem_shiftDomain 0 hf
    rw [mem_diagonalDomain] at hd ⊢
    simpa only [shiftCoeff,add_zero,neg_smul,norm_neg] using hd
  · rw [map_neg,starProjection_shiftedDegree]
    simp only [shiftCoeff,add_zero,neg_smul,neg_neg]

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianTransportCorrection

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingAbelRegularity ExistingEulerianTransportCorrection
open ExistingMonogenicReproduction ExistingCauchyColumn
open ExistingSmoothSurfaceVariation ExistingRadialPairing ExistingTransportedTests
open ExistingCauchyRegularity ExistingResolventJets ExistingLocalizedFamilies
open RadialGramDensity ReproducingDifferentiation

/-- First motion of a homogeneous polynomial including its half-density. -/
theorem polynomial_transport_derivative
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) (d : ℕ)
    (P : CliffordPolynomial (n+1)) (hP : P ∈ homogeneousMonogenicSubmodule (n+1) d) :
    direction (coordinateDirection i)
      (radialMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) P)) 0 =
    ((d : ℝ)+(n : ℝ)/2) • capMultiplier n hm Pprof i (sphereRestrictL2 (n+1) P) := by
  let g := cliffordPolynomialRealize (n+1) P
  let u := fun x : Ambient (n+1) => g (euclideanSpaceEquiv (n+1) x)
  let f := sphereRestrictL2 (n+1) P
  let c : ℝ := (d : ℝ)+(n : ℝ)/2
  change direction (coordinateDirection i) (radialSmoothTest n hm Pprof u) 0 =
    c • capMultiplier n hm Pprof i f
  apply Lp.ext
  filter_upwards [direction_radialSmoothTest_zero_coordinate_ae_eq n hm Pprof u
      (polynomial_test_smooth n P) i, Lp.coeFn_smul c (capMultiplier n hm Pprof i f),
      capMultiplier_ae n hm Pprof i f,sphereRestrictL2_ae_eq P] with θ h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.smul_apply,h₃,h₄]
  change (Pprof).bump i θ •
    (fderiv ℝ (fun x => cliffordEuclideanCoord (n+1) (u x)) θ.1 θ.1 +
      ((n : ℝ)/2) • cliffordEuclideanCoord (n+1) (u θ.1)) =
      c • ((Pprof).bump i θ • cliffordEuclideanCoord (n+1) (u θ.1))
  rw [polynomial_test_radialDerivative n d P hP θ.1,← add_smul,smul_comm]

theorem polynomial_monogenic_on_every_domain
    (n : ℕ) (_hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (P : CliffordPolynomial (n+1))
    (hP : PolynomialMonogenic P) (t : Parameters) :
    cliffordPolynomialRealize (n+1) P ∈
      monogenicInner ((Pprof).domain (unitBallDomain (n+1)) t) := by
  have h := polynomialMonogenic_realize_smoothMonogenic hP
  exact ⟨h.1, fun x hx => congrFun h.2 x⟩

/-- Differentiating any constant pairing against a transported homogeneous
polynomial yields the same first transport cancellation. -/
theorem polynomial_transport_pairing_derivative_zero
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1))
    (i : Fin 4) (d : ℕ) (P : CliffordPolynomial (n+1))
    (hP : P ∈ homogeneousMonogenicSubmodule (n+1) d)
    (A : Parameters → H (n+1) →L[ℝ] ℝ)
    (hA : ContDiffOn ℝ ∞ A (admissibleParameters (n+1) hm Pprof))
    (a : ℝ)
    (hrep : EqOn (fun t => A t
      (radialMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) P) t))
      (fun _ => a) (admissibleParameters (n+1) hm Pprof)) :
    direction (coordinateDirection i) A 0 (sphereRestrictL2 (n+1) P) +
      A 0 (capMultiplier n hm Pprof i (((d : ℝ)+(n : ℝ)/2) • sphereRestrictL2 (n+1) P)) = 0 := by
  let U := admissibleParameters (n+1) hm Pprof
  let F := radialMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) P)
  have hU := admissibleParameters_isOpen (n+1) hm Pprof
  have h0 := zero_mem_admissibleParameters (n+1) hm Pprof
  have hF : ContDiffOn ℝ ∞ F U :=
    radialMonogenicTest_smooth n hm Pprof _ (polynomial_test_smooth n P)
  have hrep' : EqOn (fun t => A t (F t)) (fun _ => a) U := hrep
  have h := direction_congr_on hU hrep' (coordinateDirection i) h0
  rw [direction_clm_apply hU (hA.of_le (by simp)) (hF.of_le (by simp))
    (coordinateDirection i) h0] at h
  have hconst : direction (coordinateDirection i) (fun _ : Parameters => a) 0 = 0 := by
    simp [direction]
  rw [hconst] at h
  dsimp only [F] at h
  rw [radialMonogenicTest_zero_polynomial n hm Pprof P,
    polynomial_transport_derivative n hm Pprof i d P hP] at h
  simpa only [map_smul] using h

/-- Differentiate the genuine moving Green pairing of two fixed
monogenic polynomials. The normal derivative is left as its actual CLM. -/
theorem normal_derivative_homogeneous
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4)
    (Q : CliffordPolynomial (n+1)) (hQ : PolynomialMonogenic Q)
    (d : ℕ) (P : CliffordPolynomial (n+1))
    (hP : P ∈ homogeneousMonogenicSubmodule (n+1) d) :
    direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialNormalMonogenicTest n hm Pprof
          (cliffordPolynomialRealize (n+1) Q) t)) 0 (sphereRestrictL2 (n+1) P) +
      inner ℝ (radialNormalMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) Q) 0)
        (capMultiplier n hm Pprof i (((d : ℝ)+(n : ℝ)/2) • sphereRestrictL2 (n+1) P)) = 0 := by
  apply polynomial_transport_pairing_derivative_zero n hm Pprof i d P hP
    (fun t => innerSL ℝ (radialNormalMonogenicTest n hm Pprof
      (cliffordPolynomialRealize (n+1) Q) t))
    ((innerSL ℝ).contDiff.comp_contDiffOn
      (smooth_radialNormalMonogenicTest n hm Pprof _ (polynomial_test_smooth n Q))) 0
  intro t ht
  exact radialNormalTest_inner_monogenicTest_zero n hm Pprof _ _ t
    (polynomial_monogenic_on_every_domain n hm Pprof P
      ((mem_homogeneousMonogenicSubmodule P).1 hP).2 t)
    (polynomial_monogenic_on_every_domain n hm Pprof Q hQ t)

/-- Extend a cancellation between two bounded linear functionals on
homogeneous Hardy modes to the actual first degree domain. The two
spectral sums converge in norm before the functionals are applied. -/
theorem shiftedDegree_pairing_zero_of_homogeneous {m : ℕ} (c : ℝ)
    (D B : H m →L[ℝ] ℝ)
    (h : ∀ (d : ℕ) (P : CliffordPolynomial m),
      P ∈ homogeneousMonogenicSubmodule m d →
      D (sphereRestrictL2 m P) + B (((d : ℝ)+c) • sphereRestrictL2 m P) = 0)
    (f : H m) (hH : f ∈ hardyL2 m)
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m 1)) :
    D f + B (shiftedDegree c f hf) = 0 := by
  have hsum := ((hasSum_starProjection_of_isHilbertSum
    sphericalDiracPiece_isHilbertSum f).mapL D).add
      ((hasSum_shiftedDegree c f hf).mapL B)
  have hterm (j : ℕ ⊕ ℕ) :
      D ((sphericalDiracPiece m j).starProjection f) +
      B (shiftCoeff m c j • (sphericalDiracPiece m j).starProjection f) = 0 := by
    cases j with
    | inr d =>
        rw [starProjection_inr_eq_zero_of_mem_hardyL2 hH,smul_zero,map_zero,map_zero,add_zero]
    | inl d =>
        have hp : (sphericalDiracPiece m (.inl d)).starProjection f ∈
            sphericalMonogenicL2 m d :=
          (sphericalDiracPiece m (.inl d)).starProjection_apply_mem f
        obtain ⟨P,hP,hEq⟩ := hp
        rw [← hEq,shiftCoeff_inl]
        exact h d P hP
  change HasSum (fun j => D ((sphericalDiracPiece m j).starProjection f) +
    B (shiftCoeff m c j • (sphericalDiracPiece m j).starProjection f))
    (D f + B (shiftedDegree c f hf)) at hsum
  have hz : HasSum (fun _ : ℕ ⊕ ℕ => (0 : ℝ)) (D f + B (shiftedDegree c f hf)) :=
    hsum.congr_fun fun j => (hterm j).symm
  change D f + B (shiftedDegree c f hf) = 0
  exact hz.unique (by simp)

/-- Extend the differentiated normal Green identity from homogeneous
polynomials to the entire actual first Hardy degree domain. Both
series are norm-convergent, and both test maps are bounded linear.
This avoids assuming that the first Eulerian jet has a monogenic
extension to an exterior collar. -/
theorem normal_derivative_degreeDomain
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4)
    (Q : CliffordPolynomial (n+1)) (hQ : PolynomialMonogenic Q)
    (f : H (n+1)) (hH : f ∈ hardyL2 (n+1))
    (hf : f ∈ diagonalDomain (sphericalDiracPiece (n+1)) (degreeWeight (n+1) 1)) :
    direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialNormalMonogenicTest n hm Pprof
          (cliffordPolynomialRealize (n+1) Q) t)) 0 f +
      inner ℝ (radialNormalMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) Q) 0)
        (capMultiplier n hm Pprof i (shiftedDegree ((n : ℝ)/2) f hf)) = 0 := by
  exact shiftedDegree_pairing_zero_of_homogeneous ((n : ℝ)/2)
    (direction (coordinateDirection i) (fun t => innerSL ℝ
      (radialNormalMonogenicTest n hm Pprof (cliffordPolynomialRealize (n+1) Q) t)) 0)
    ((innerSL ℝ (radialNormalMonogenicTest n hm Pprof
      (cliffordPolynomialRealize (n+1) Q) 0)).comp (capMultiplier n hm Pprof i))
    (fun d P hP => normal_derivative_homogeneous n hm Pprof i Q hQ d P hP)
    f hH hf

theorem ordinary_derivative_homogeneous
    (n : ℕ) (hm : 4 ≤ n+1) (Pprof : RadialProfiles (n + 1)) (i : Fin 4) (d : ℕ)
    (Q : CliffordPolynomial (n+1)) (hQ : Q ∈ homogeneousMonogenicSubmodule (n+1) d)
    (z : H (n+1)) :
    direction (coordinateDirection i)
      (fun t => innerSL ℝ (radialMonogenicTest n hm Pprof
        (cliffordPolynomialRealize (n+1) Q) t)) 0 z =
    ((d : ℝ)+(n : ℝ)/2) *
      inner ℝ (sphereRestrictL2 (n+1) Q) (capMultiplier n hm Pprof i z) := by
  let g := cliffordPolynomialRealize (n+1) Q
  have ht := radialMonogenicTest_smooth n hm Pprof g (polynomial_test_smooth n Q)
  have hv := iterDirection_comp_clm (admissibleParameters_isOpen (n+1) hm Pprof)
    ht coordinateDirection [i] (innerSL ℝ) (zero_mem_admissibleParameters (n+1) hm Pprof)
  have h : direction (coordinateDirection i)
      (fun t => innerSL ℝ (radialMonogenicTest n hm Pprof g t)) 0 =
    innerSL ℝ (direction (coordinateDirection i) (radialMonogenicTest n hm Pprof g) 0) := by
    simpa only [iterDirection] using hv
  rw [h]
  change inner ℝ (direction (coordinateDirection i)
    (radialMonogenicTest n hm Pprof g) 0) z = _
  rw [polynomial_transport_derivative n hm Pprof i d Q hQ,
    real_inner_smul_left,inner_capMultiplier]

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingEulerianTransportCorrection

open ExistingMonogenicReproduction ExistingLocalizedFamilies ExistingRadialFamily
open ExistingCauchyRegularity ExistingResolventJets ExistingTransportedTests
open ExistingAbelRegularity ReproducingDifferentiation RadialGramDensity
open ExistingCauchyColumn ExistingSmoothSurfaceVariation ExistingRadialPairing

/-- First motion of a homogeneous polynomial including its half-density. -/
theorem polynomial_transport_derivative
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) (d : ℕ)
    (P : CliffordPolynomial (n+1)) (hP : P ∈ homogeneousMonogenicSubmodule (n+1) d) :
    direction (coordinateDirection i)
      (radialMonogenicTest n hm k (cliffordPolynomialRealize (n+1) P)) 0 =
    ((d : ℝ)+(n : ℝ)/2) • capMultiplier n hm k i (sphereRestrictL2 (n+1) P) := by
  exact ExistingGeneralRadial.polynomial_transport_derivative n hm (profiles (n+1) hm k) i d P hP

theorem polynomial_monogenic_on_every_domain
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (P : CliffordPolynomial (n+1))
    (hP : PolynomialMonogenic P) (t : Parameters) :
    cliffordPolynomialRealize (n+1) P ∈
      monogenicInner ((profiles (n+1) hm k).domain (unitBallDomain (n+1)) t) := by
  exact ExistingGeneralRadial.polynomial_monogenic_on_every_domain n hm (profiles (n+1) hm k) P hP t

/-- Differentiate the genuine moving Green pairing of two fixed
monogenic polynomials. The normal derivative is left as its actual CLM. -/
theorem normal_derivative_homogeneous
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (Q : CliffordPolynomial (n+1)) (hQ : PolynomialMonogenic Q)
    (d : ℕ) (P : CliffordPolynomial (n+1))
    (hP : P ∈ homogeneousMonogenicSubmodule (n+1) d) :
    direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialNormalMonogenicTest n hm k
          (cliffordPolynomialRealize (n+1) Q) t)) 0 (sphereRestrictL2 (n+1) P) +
      inner ℝ (radialNormalMonogenicTest n hm k (cliffordPolynomialRealize (n+1) Q) 0)
        (capMultiplier n hm k i (((d : ℝ)+(n : ℝ)/2) • sphereRestrictL2 (n+1) P)) = 0 := by
  exact ExistingGeneralRadial.normal_derivative_homogeneous n hm (profiles (n+1) hm k) i Q hQ d P hP

/-- Extend the differentiated normal Green identity from homogeneous
polynomials to the entire actual first Hardy degree domain. Both
series are norm-convergent, and both test maps are bounded linear.
This avoids assuming that the first Eulerian jet has a monogenic
extension to an exterior collar. -/
theorem normal_derivative_degreeDomain
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4)
    (Q : CliffordPolynomial (n+1)) (hQ : PolynomialMonogenic Q)
    (f : H (n+1)) (hH : f ∈ hardyL2 (n+1))
    (hf : f ∈ diagonalDomain (sphericalDiracPiece (n+1)) (degreeWeight (n+1) 1)) :
    direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialNormalMonogenicTest n hm k
          (cliffordPolynomialRealize (n+1) Q) t)) 0 f +
      inner ℝ (radialNormalMonogenicTest n hm k (cliffordPolynomialRealize (n+1) Q) 0)
        (capMultiplier n hm k i (shiftedDegree ((n : ℝ)/2) f hf)) = 0 := by
  exact ExistingGeneralRadial.normal_derivative_degreeDomain n hm (profiles (n+1) hm k) i Q hQ f hH hf

end CliffordAnalysis.SzegoDiagonals.ExistingEulerianTransportCorrection
