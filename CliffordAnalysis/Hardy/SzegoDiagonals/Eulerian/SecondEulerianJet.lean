/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Eulerian.EulerianTransportCorrection

@[expose] public section

/-!
# The actual corrected second Eulerian jet

For two distinct cap labels i,j subtract from the actual transported
mixed jet the two first transport corrections of the genuine first
Eulerian jets. The fixed constant has no distinct second transport
variation. Its moving normal Green pairing is zero, so subtracting
its differentiated recurrence eliminates the two spurious first
constant transport terms. The normal derivative identity on the
first Hardy degree domain then proves that the corrected second jet
is Hardy.

The ordinary weak recurrence combines the two half-density factors
into the full area multiplier n.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingSecondEulerianJet

open ExistingEulerianTransportCorrection ExistingMonogenicReproduction
open ExistingLocalizedFamilies ExistingRadialFamily ExistingCauchyRegularity
open ExistingResolventJets ExistingTransportedTests ExistingAbelRegularity
open ReproducingDifferentiation RadialGramDensity
open ExistingCauchyColumn ExistingSmoothSurfaceVariation ExistingRadialPairing

theorem kernelJet_singleton (f : Parameters → H m) (i : Fin 4) :
    kernelJet coordinateDirection f 0 ({i} : Finset (Fin 4)) =
      direction (coordinateDirection i) f 0 := by
  have h : indices ({i} : Finset (Fin 4)) = [i] := by
    fin_cases i <;> decide
  simp only [kernelJet,h,iterDirection]

theorem indices_pair_nodup_length (i j : Fin 4) (hij : i ≠ j) :
    (indices ({i,j} : Finset (Fin 4))).Nodup ∧
      (indices ({i,j} : Finset (Fin 4))).length = 2 := by
  revert i j
  decide

theorem pair_erase_sum (i j : Fin 4) (hij : i ≠ j)
    (F : Fin 4 → Finset (Fin 4) → ℝ) :
    (∑ a ∈ ({i,j} : Finset (Fin 4)), F a (({i,j} : Finset (Fin 4)).erase a)) =
      F i {j} + F j {i} := by
  have hi : ({i,j} : Finset (Fin 4)).erase i = {j} := by
    ext a
    simp [hij]
  have hj : ({i,j} : Finset (Fin 4)).erase j = {i} := by
    ext a
    simp [Finset.mem_erase] ; aesop
  rw [Finset.sum_insert (by simpa using hij), Finset.sum_singleton, hi, hj]

/-- The mixed second derivative at `t = 0`, in the directions `i` and `j`, of the moving Szegő
column transported to the sphere. -/
def secondTransportedJet (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i j : Fin 4) : H (n+1) :=
  kernelJet coordinateDirection (radialSzegoColumn n hm k) 0 {i,j}

/-- The first motion/half-density correction of the actual first
Eulerian jet j in direction i, well-defined in actual L². -/
def firstJetTransportCorrection (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i j : Fin 4) : H (n+1) :=
  capMultiplier n hm k i
    (shiftedDegree ((n : ℝ)/2) (firstEulerianJet n hm k j)
      (firstEulerianJet_mem_degreeDomain n hm k j 1))

/-- The second Eulerian jet: the transported mixed jet minus the transport corrections of the two
first Eulerian jets. -/
def secondEulerianJet (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i j : Fin 4) : H (n+1) :=
  secondTransportedJet n hm k i j -
    firstJetTransportCorrection n hm k i j -
    firstJetTransportCorrection n hm k j i

/-- For distinct directions the fixed constant has no second
transported test derivative. -/
theorem constant_pair_transport_zero (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (i j : Fin 4) (hij : i ≠ j) :
    kernelJet coordinateDirection
      (radialMonogenicTest n hm k (fun _ => ballKernelConstant n)) 0 {i,j} = 0 := by
  obtain ⟨hnd,hlen⟩ := indices_pair_nodup_length i j hij
  unfold kernelJet radialMonogenicTest
  exact radialSmoothTest_distinct_mixed_zero n hm k
    (fun _ => ballKernelConstant n) contDiff_const
    (indices {i,j}) hnd (by omega)

/-- The actual moving normal pairing of the constant ball kernel
with a fixed monogenic polynomial has the same subset recurrence
as the moving Szegő column. It is obtained from Green orthogonality,
not from a postulated Eulerian trace family. -/
theorem constant_normal_subset_recurrence
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (Q : CliffordPolynomial (n+1)) (hQ : PolynomialMonogenic Q)
    (J : Finset (Fin 4)) (hJ : J.Nonempty) :
    (innerSL ℝ (radialNormalMonogenicTest n hm k
      (cliffordPolynomialRealize (n+1) Q) 0))
        (kernelJet coordinateDirection
          (radialMonogenicTest n hm k (fun _ => ballKernelConstant n)) 0 J) +
      ∑ i ∈ J, direction (coordinateDirection i)
        (fun t => innerSL ℝ (radialNormalMonogenicTest n hm k
          (cliffordPolynomialRealize (n+1) Q) t)) 0
        (kernelJet coordinateDirection
          (radialMonogenicTest n hm k (fun _ => ballKernelConstant n)) 0 (J.erase i)) = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  let a := ballKernelConstant n
  let g := cliffordPolynomialRealize (n+1) Q
  have ha (t : Parameters) :
      (fun _ : EuclideanPoint (n+1) => a) ∈
        monogenicInner ((profiles (n+1) hm k).domain (unitBallDomain (n+1)) t) := by
    exact ⟨contDiff_const, fun x _ => congrFun (smoothDirac_const (n := n) a) x⟩
  exact ExistingGeneralRadial.normal_test_subset_recurrence_of_pairing_zero n hm
    (profiles (n+1) hm k) g (polynomial_test_smooth n Q)
    (radialMonogenicTest n hm k (fun _ => a))
    (radialMonogenicTest_smooth n hm k (fun _ => a) contDiff_const)
    (fun t _ => radialNormalTest_inner_monogenicTest_zero n hm k _ _ t
      (ha t) (polynomial_monogenic_on_every_domain n hm k Q hQ t)) J hJ

/-- The genuine corrected second jet is orthogonal to every
normal polynomial test. The first jet correction is made on the
spectral domain, without assuming an exterior smooth extension. -/
theorem secondEulerianJet_normal_pairing_zero
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i j : Fin 4) (hij : i ≠ j)
    (Q : CliffordPolynomial (n+1)) (hQ : PolynomialMonogenic Q) :
    inner ℝ (radialNormalMonogenicTest n hm k (cliffordPolynomialRealize (n+1) Q) 0)
      (secondEulerianJet n hm k i j) = 0 := by
  let g := cliffordPolynomialRealize (n+1) Q
  let A := fun t => innerSL ℝ (radialNormalMonogenicTest n hm k g t)
  let S := radialSzegoColumn n hm k
  let T := radialMonogenicTest n hm k (fun _ => ballKernelConstant n)
  let J : Finset (Fin 4) := {i,j}
  have hJ : J.Nonempty := ⟨i,by simp [J]⟩
  have hS := actual_subset_normal_test_recurrence n hm k g
    (polynomial_test_smooth n Q)
    (fun t _ => polynomial_monogenic_on_every_domain n hm k Q hQ t) J hJ
  have hT := constant_normal_subset_recurrence n hm k Q hQ J hJ
  change A 0 (kernelJet coordinateDirection S 0 {i,j}) +
    (∑ a ∈ ({i,j} : Finset (Fin 4)), direction (coordinateDirection a) A 0
      (kernelJet coordinateDirection S 0 (({i,j} : Finset (Fin 4)).erase a))) = 0 at hS
  change A 0 (kernelJet coordinateDirection T 0 {i,j}) +
    (∑ a ∈ ({i,j} : Finset (Fin 4)), direction (coordinateDirection a) A 0
      (kernelJet coordinateDirection T 0 (({i,j} : Finset (Fin 4)).erase a))) = 0 at hT
  have hZ : A 0 (kernelJet coordinateDirection S 0 {i,j} -
      kernelJet coordinateDirection T 0 {i,j}) +
      (∑ a ∈ ({i,j} : Finset (Fin 4)), direction (coordinateDirection a) A 0
        (kernelJet coordinateDirection S 0 (({i,j} : Finset (Fin 4)).erase a) -
          kernelJet coordinateDirection T 0 (({i,j} : Finset (Fin 4)).erase a))) = 0 := by
    simp only [map_sub, Finset.sum_sub_distrib]
    linarith only [hS,hT]
  have hzero : kernelJet coordinateDirection T 0 {i,j} = 0 :=
    constant_pair_transport_zero n hm k i j hij
  rw [hzero,sub_zero,
    pair_erase_sum i j hij (fun a I => direction (coordinateDirection a) A 0
      (kernelJet coordinateDirection S 0 I - kernelJet coordinateDirection T 0 I))] at hZ
  simp only [kernelJet_singleton] at hZ
  change A 0 (kernelJet coordinateDirection S 0 {i,j}) +
    (direction (coordinateDirection i) A 0 (firstEulerianJet n hm k j) +
      direction (coordinateDirection j) A 0 (firstEulerianJet n hm k i)) = 0 at hZ
  have hi := normal_derivative_degreeDomain n hm k i Q hQ
    (firstEulerianJet n hm k j) (firstEulerianJet_mem_hardyL2 n hm k j)
    (firstEulerianJet_mem_degreeDomain n hm k j 1)
  have hj := normal_derivative_degreeDomain n hm k j Q hQ
    (firstEulerianJet n hm k i) (firstEulerianJet_mem_hardyL2 n hm k i)
    (firstEulerianJet_mem_degreeDomain n hm k i 1)
  change direction (coordinateDirection i) A 0 (firstEulerianJet n hm k j) +
    A 0 (firstJetTransportCorrection n hm k i j) = 0 at hi
  change direction (coordinateDirection j) A 0 (firstEulerianJet n hm k i) +
    A 0 (firstJetTransportCorrection n hm k j i) = 0 at hj
  change A 0 (kernelJet coordinateDirection S 0 {i,j} -
    firstJetTransportCorrection n hm k i j - firstJetTransportCorrection n hm k j i) = 0
  rw [map_sub,map_sub]
  linarith only [hZ,hi,hj]

/-- The corrected genuine second mixed jet is in the actual Hardy space. -/
theorem secondEulerianJet_mem_hardyL2
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i j : Fin 4) (hij : i ≠ j) :
    secondEulerianJet n hm k i j ∈ hardyL2 (n+1) := by
  apply (ExistingGeneralRadial.mem_hardyL2_iff_homogeneous_normal_pairings n hm
    (profiles (n+1) hm k) _).2
  intro d Q hQ
  exact secondEulerianJet_normal_pairing_zero n hm k i j hij Q
    ((mem_homogeneousMonogenicSubmodule Q).1 hQ).2

/-- A first test derivative paired with arbitrary actual L² input:
move the scalar cap multiplier to the other argument. -/
theorem ordinary_derivative_homogeneous
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) (d : ℕ)
    (Q : CliffordPolynomial (n+1)) (hQ : Q ∈ homogeneousMonogenicSubmodule (n+1) d)
    (z : H (n+1)) :
    direction (coordinateDirection i)
      (fun t => innerSL ℝ (radialMonogenicTest n hm k
        (cliffordPolynomialRealize (n+1) Q) t)) 0 z =
    ((d : ℝ)+(n : ℝ)/2) *
      inner ℝ (sphereRestrictL2 (n+1) Q) (capMultiplier n hm k i z) := by
  exact ExistingGeneralRadial.ordinary_derivative_homogeneous n hm (profiles (n+1) hm k) i d Q hQ z

/-- Disjoint physical supports remove the first constant transport
correction when it is multiplied by any different cap. -/
theorem capMultiplier_firstTransported_eq
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i j : Fin 4) (hij : i ≠ j) :
    capMultiplier n hm k i (direction (coordinateDirection j)
      (radialSzegoColumn n hm k) 0) =
    capMultiplier n hm k i (firstEulerianJet n hm k j) := by
  apply Lp.ext
  filter_upwards [capMultiplier_ae n hm k i (direction (coordinateDirection j)
      (radialSzegoColumn n hm k) 0),
    capMultiplier_ae n hm k i (firstEulerianJet n hm k j),
    firstEulerianJet_ae_eq n hm k j] with θ h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  by_cases hi : (profiles (n+1) hm k).bump i θ = 0
  · simp [hi]
  · have hj : (profiles (n+1) hm k).bump j θ = 0 := by
      by_contra hne
      exact Set.disjoint_left.mp (profiles_disjoint (n+1) hm k hij)
        (show θ.1 ∈ Function.support ((profiles (n+1) hm k).bump i) from hi)
        (show θ.1 ∈ Function.support ((profiles (n+1) hm k).bump j) from hne)
    simp [hj]

/-- The shifted spectral multiplier is N+c, with N represented only
on the actual degree domain. -/
theorem shiftedDegree_eq_add {m : ℕ} (c : ℝ) (f : H m)
    (hf : f ∈ diagonalDomain (sphericalDiracPiece m) (degreeWeight m 1)) :
    shiftedDegree c f hf = shiftedDegree 0 f hf + c • f := by
  apply eq_of_starProjection_eq sphericalDiracPiece_isHilbertSum
  intro a
  rw [starProjection_shiftedDegree,map_add,map_smul,starProjection_shiftedDegree]
  simp only [shiftCoeff,add_zero,add_smul]

/-- The degree operator `N` applied to the first Eulerian jet in direction `i`. -/
def firstJetDegree (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i : Fin 4) : H (n+1) :=
  shiftedDegree 0 (firstEulerianJet n hm k i)
    (firstEulerianJet_mem_degreeDomain n hm k i 1)

theorem firstJetTransportCorrection_eq
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i j : Fin 4) :
    firstJetTransportCorrection n hm k i j =
      capMultiplier n hm k i (firstJetDegree n hm k j) +
        ((n : ℝ)/2) • capMultiplier n hm k i (firstEulerianJet n hm k j) := by
  unfold firstJetTransportCorrection firstJetDegree
  rw [shiftedDegree_eq_add,map_add,map_smul]

/-- Exact second Eulerian weak recurrence. For a degree-d test p
the two actual first jets occur with the full Gram variation
(d+n) M_i x_j + M_i N x_j and its i/j interchange.
This is the degree-matrix-element form of -L_i x_j - L_j x_i,
without assuming L_i is bounded on unweighted Hardy L². -/
theorem secondEulerianJet_homogeneous_pairing
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i j : Fin 4) (hij : i ≠ j)
    (d : ℕ) (Q : CliffordPolynomial (n+1)) (hQ : Q ∈ homogeneousMonogenicSubmodule (n+1) d) :
    inner ℝ (sphereRestrictL2 (n+1) Q) (secondEulerianJet n hm k i j) +
      (((d : ℝ)+(n : ℝ)) *
        inner ℝ (sphereRestrictL2 (n+1) Q)
          (capMultiplier n hm k i (firstEulerianJet n hm k j)) +
        inner ℝ (sphereRestrictL2 (n+1) Q)
          (capMultiplier n hm k i (firstJetDegree n hm k j))) +
      (((d : ℝ)+(n : ℝ)) *
        inner ℝ (sphereRestrictL2 (n+1) Q)
          (capMultiplier n hm k j (firstEulerianJet n hm k i)) +
        inner ℝ (sphereRestrictL2 (n+1) Q)
          (capMultiplier n hm k j (firstJetDegree n hm k i))) = 0 := by
  let g := cliffordPolynomialRealize (n+1) Q
  let S := radialSzegoColumn n hm k
  let A := fun t => innerSL ℝ (radialMonogenicTest n hm k g t)
  let J : Finset (Fin 4) := {i,j}
  have hJ : J.Nonempty := ⟨i,by simp [J]⟩
  have h := actual_subset_reproduction_recurrence n hm k g
    (polynomial_test_smooth n Q)
    (fun t _ => polynomial_monogenic_on_every_domain n hm k Q
      ((mem_homogeneousMonogenicSubmodule Q).1 hQ).2 t) J hJ
  change A 0 (kernelJet coordinateDirection S 0 {i,j}) +
    (∑ a ∈ ({i,j} : Finset (Fin 4)), direction (coordinateDirection a) A 0
      (kernelJet coordinateDirection S 0 (({i,j} : Finset (Fin 4)).erase a))) = 0 at h
  rw [pair_erase_sum i j hij (fun a I => direction (coordinateDirection a) A 0
    (kernelJet coordinateDirection S 0 I))] at h
  simp only [kernelJet_singleton] at h
  dsimp only [A,g] at h
  rw [radialMonogenicTest_zero_polynomial n hm k Q,
    ordinary_derivative_homogeneous n hm k i d Q hQ,
    ordinary_derivative_homogeneous n hm k j d Q hQ,
    capMultiplier_firstTransported_eq n hm k i j hij,
    capMultiplier_firstTransported_eq n hm k j i hij.symm] at h
  change inner ℝ (sphereRestrictL2 (n+1) Q)
    (kernelJet coordinateDirection (radialSzegoColumn n hm k) 0 {i,j}) + _ = 0 at h
  unfold secondEulerianJet secondTransportedJet
  rw [inner_sub_right,inner_sub_right,
    firstJetTransportCorrection_eq,firstJetTransportCorrection_eq,
    inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linear_combination h

/-- Exact degree-d forcing of the second corrected jet, assembled
from the two actual first jets and their unbounded degrees. -/
def secondEulerianForcing (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ)
    (i j : Fin 4) (d : ℕ) : H (n+1) :=
  ((d : ℝ)+(n : ℝ)) •
    (capMultiplier n hm k i (firstEulerianJet n hm k j) +
      capMultiplier n hm k j (firstEulerianJet n hm k i)) +
    capMultiplier n hm k i (firstJetDegree n hm k j) +
    capMultiplier n hm k j (firstJetDegree n hm k i)

/-- Actual degree-by-degree second Eulerian identification. This is
the spectral form of the two ordered L_i L_j contributions. The
forcing depends on d; this is not a bounded operator on bare L². -/
theorem secondEulerianJet_starProjection_inl
    (n : ℕ) (hm : 4 ≤ n+1) (k : ℕ) (i j : Fin 4) (hij : i ≠ j) (d : ℕ) :
    (sphericalDiracPiece (n+1) (.inl d)).starProjection
        (secondEulerianJet n hm k i j) =
      -(sphericalDiracPiece (n+1) (.inl d)).starProjection
        (secondEulerianForcing n hm k i j d) := by
  rw [← map_neg]
  apply ExistingGeneralRadial.starProjection_inl_eq_of_homogeneous_pairings
  intro Q hQ
  have h := secondEulerianJet_homogeneous_pairing n hm k i j hij d Q hQ
  simp only [secondEulerianForcing,inner_neg_right,inner_add_right,real_inner_smul_right]
  linear_combination h

end CliffordAnalysis.SzegoDiagonals.ExistingSecondEulerianJet
