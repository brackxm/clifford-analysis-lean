/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Theorems.PlateauCounterexample
public import CliffordAnalysis.Hardy.SzegoDiagonals.Theorems.LowerBound

@[expose] public section

/-!
# Two-component form of the actual Szego diagonal

The reference library already proves evenness, self-conjugacy and strict
positivity of the genuine diagonal, and hence vanishing of grades 1--3.
If no coefficient contains an index outside the first four-plane, the
only possible coefficients are the scalar and the first four-blade.
This support condition is automatic in ambient dimension four.

The eigenvector tests 1 + I4 and 1 - I4 give the reciprocal-area
lower bound and hence a > |b|. No reflection covariance is assumed
for the dimension-four result.
-/

noncomputable section

set_option maxRecDepth 4096

open Set
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperDiagonalForm

open ExistingClifford ExistingLibrary

/-- The first four-blade `e₁e₂e₃e₄`. -/
def bladeFour (m : ℕ) (hm : 4 ≤ m) : EuclideanCliffordAlgebra m :=
  euclideanCliffordMonomial m (firstFourBlade m hm)

theorem bladeFour_mul_self (m : ℕ) (hm : 4 ≤ m) :
    bladeFour m hm * bladeFour m hm = 1 := by
  unfold bladeFour
  rw [euclideanCliffordMonomial_mul_self,firstFourBlade_card,
    show Nat.choose 4 2 = 6 by decide]
  norm_num

theorem cliffordConj_bladeFour (m : ℕ) (hm : 4 ≤ m) :
    cliffordConj (bladeFour m hm) = bladeFour m hm := by
  unfold bladeFour
  rw [cliffordConj_euclideanCliffordMonomial,firstFourBlade_card,
    show Nat.choose 4 2 = 6 by decide]
  norm_num

theorem scalarCoord_bladeFour (m : ℕ) (hm : 4 ≤ m) :
    cliffordScalarCoord m (bladeFour m hm) = 0 := by
  unfold bladeFour
  simp [cliffordScalarCoord_euclideanCliffordMonomial,firstFourBlade_ne_empty]

theorem coordinate_twoComponent (m : ℕ) (hm : 4 ≤ m) (a b : ℝ)
    (T : Finset (Fin m)) :
    euclideanCliffordCoordinateEquiv m (a • (1 : EuclideanCliffordAlgebra m) +
      b • bladeFour m hm) T =
      a * (if ∅ = T then 1 else 0) + b * (if firstFourBlade m hm = T then 1 else 0) := by
  classical
  simp only [bladeFour,map_add,map_smul,Pi.add_apply,Pi.smul_apply,
    ← euclideanCliffordBasis_empty,← euclideanCliffordBasis_eq_monomial,
    euclideanCliffordCoordinateEquiv_basis_apply,smul_eq_mul]

/-- For a value with only scalar and first-four-blade coordinates,
scalarity is equivalent to vanishing of the latter coordinate. -/
theorem scalar_iff_gradeFour_zero_of_twoComponent (m : ℕ) (hm : 4 ≤ m)
    (S : EuclideanCliffordAlgebra m)
    (hform : S = euclideanCliffordCoordinateEquiv m S ∅ •
      (1 : EuclideanCliffordAlgebra m) + gradeFourCoefficient m hm S • bladeFour m hm) :
    (∃ r : ℝ, S = algebraMap ℝ (EuclideanCliffordAlgebra m) r) ↔
      gradeFourCoefficient m hm S = 0 := by
  constructor
  · rintro ⟨r, hr⟩
    rw [hr, gradeFourCoefficient_scalar]
  · intro h
    refine ⟨euclideanCliffordCoordinateEquiv m S ∅, ?_⟩
    calc
      S = euclideanCliffordCoordinateEquiv m S ∅ •
          (1 : EuclideanCliffordAlgebra m) := by
        simpa only [h, zero_smul, add_zero] using hform
      _ = _ := (Algebra.algebraMap_eq_smul_one _).symm

/-- The scalar and first four-blade are the only coefficients allowed
once the actual diagonal has support inside the first four-plane. -/
theorem diagonal_eq_twoComponent_of_support {n : ℕ} (hm : 4 ≤ n+1)
    (D : SmoothDomain (n+1)) {x : EuclideanPoint (n+1)} (hx : x ∈ domainInner D)
    (hsupp : ∀ T : Finset (Fin (n+1)), ¬ T ⊆ firstFourBlade (n+1) hm →
      euclideanCliffordCoordinateEquiv (n+1)
        (hypersurfaceSzegoKernel D (kernel_dimension_bound hm) x x) T = 0) :
    let S := hypersurfaceSzegoKernel D (kernel_dimension_bound hm) x x
    S = euclideanCliffordCoordinateEquiv (n+1) S ∅ • (1 : EuclideanCliffordAlgebra (n+1)) +
      gradeFourCoefficient (n+1) hm S • bladeFour (n+1) hm := by
  classical
  dsimp only
  let S := hypersurfaceSzegoKernel D (kernel_dimension_bound hm) x x
  let B := firstFourBlade (n+1) hm
  apply (euclideanCliffordCoordinateEquiv (n+1)).injective
  funext T
  rw [coordinate_twoComponent]
  change euclideanCliffordCoordinateEquiv (n+1) S T =
    euclideanCliffordCoordinateEquiv (n+1) S ∅ * (if ∅ = T then 1 else 0) +
      euclideanCliffordCoordinateEquiv (n+1) S B * (if B = T then 1 else 0)
  have hB : B ≠ ∅ := firstFourBlade_ne_empty _ _
  by_cases hT : T = ∅
  · subst T
    simp [hB]
  by_cases hTB : T = B
  · subst T
    simp [hB.symm]
  have hzero : euclideanCliffordCoordinateEquiv (n+1) S T = 0 := by
    by_cases hsub : T ⊆ B
    · have hpos : 1 ≤ T.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
      have hlt : T.card ≤ 3 := by
        by_contra! hc
        apply hTB
        apply Finset.eq_of_subset_of_card_le hsub
        change (firstFourBlade (n+1) hm).card ≤ T.card
        rw [firstFourBlade_card]
        omega
      exact coord_hypersurfaceSzegoKernel_self_eq_zero (kernel_dimension_bound hm)
        (notMem_domainBoundary_of_mem_domainInner D hx) hpos hlt
    · exact hsupp T hsub
  rw [hzero,ite_eq_right (Ne.symm hT),ite_eq_right (Ne.symm hTB)]
  ring

/-- In dimension four the support premise is automatic. -/
theorem firstFourBlade_four_eq_univ : firstFourBlade 4 (by decide) = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [firstFourBlade_card]
  simp

theorem diagonal_four_eq_twoComponent (D : SmoothDomain 4)
    {x : EuclideanPoint 4} (hx : x ∈ domainInner D) :
    let S := hypersurfaceSzegoKernel D (by decide) x x
    S = euclideanCliffordCoordinateEquiv 4 S ∅ • (1 : EuclideanCliffordAlgebra 4) +
      gradeFourCoefficient 4 (by decide) S • bladeFour 4 (by decide) := by
  apply diagonal_eq_twoComponent_of_support (n := 3) (by decide) D hx
  intro T hT
  rw [firstFourBlade_four_eq_univ] at hT
  exact (hT (Finset.subset_univ T)).elim

end CliffordAnalysis.SzegoDiagonals.ExistingPaperDiagonalForm

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperQuantitative

open MeasureTheory
open ExistingClifford ExistingLibrary ExistingLowerBound ExistingPaperDiagonalForm

variable {m : ℕ}

/-- The two eigenvector tests are the values at ±1 of a single
quadratic polynomial in the coefficient of the self-conjugate blade. -/
theorem scalarCoord_test_twoComponent (hm : 4 ≤ m) (a b t : ℝ) :
    cliffordScalarCoord m
      (cliffordConj (1 + t • bladeFour m hm) *
        (a • (1 : EuclideanCliffordAlgebra m) + b • bladeFour m hm) *
        (1 + t • bladeFour m hm)) = (1 + t^2)*a + 2*t*b := by
  simp only [map_add,map_smul,cliffordConj_one,cliffordConj_bladeFour,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    bladeFour_mul_self,smul_eq_mul,cliffordScalarCoord_one,scalarCoord_bladeFour]
  ring

theorem scalarCoord_testPlus_twoComponent (hm : 4 ≤ m) (a b : ℝ) :
    cliffordScalarCoord m
      (cliffordConj (1 + bladeFour m hm) *
        (a • (1 : EuclideanCliffordAlgebra m) + b • bladeFour m hm) *
        (1 + bladeFour m hm)) = 2 * (a+b) := by
  have h := scalarCoord_test_twoComponent hm a b 1
  simp only [one_smul] at h
  convert h using 1 ; ring

theorem scalarCoord_testMinus_twoComponent (hm : 4 ≤ m) (a b : ℝ) :
    cliffordScalarCoord m
      (cliffordConj (1 - bladeFour m hm) *
        (a • (1 : EuclideanCliffordAlgebra m) + b • bladeFour m hm) *
        (1 - bladeFour m hm)) = 2 * (a-b) := by
  have h := scalarCoord_test_twoComponent hm a b (-1)
  simp only [neg_one_smul, ← sub_eq_add_neg] at h
  convert h using 1 ; ring

theorem scalarCoord_testPlus_norm (hm : 4 ≤ m) :
    cliffordScalarCoord m
      (cliffordConj (1 + bladeFour m hm) * (1 + bladeFour m hm)) = 2 := by
  simpa using scalarCoord_testPlus_twoComponent hm 1 0

theorem scalarCoord_testMinus_norm (hm : 4 ≤ m) :
    cliffordScalarCoord m
      (cliffordConj (1 - bladeFour m hm) * (1 - bladeFour m hm)) = 2 := by
  simpa using scalarCoord_testMinus_twoComponent hm 1 0

/-- The manuscript's reciprocal-area bound, for both eigenvalues and
therefore also for the smaller one a - |b|. -/
theorem twoComponent_quantitative_lower_bound {n : ℕ} (hm : 4 ≤ n+1)
    (D : SmoothDomain (n+1)) {x : EuclideanPoint (n+1)}
    (hx : x ∈ domainInner D) {a b : ℝ}
    (hform : hypersurfaceSzegoKernel D (kernel_dimension_bound hm) x x =
      a • (1 : EuclideanCliffordAlgebra (n+1)) + b • bladeFour (n+1) hm) :
    1 / D.surfaceMeasure.real univ ≤ a - |b| := by
  have hp := clifford_quadratic_lower_bound D (kernel_dimension_bound hm) hx
    (1 + bladeFour (n+1) hm)
  have hn := clifford_quadratic_lower_bound D (kernel_dimension_bound hm) hx
    (1 - bladeFour (n+1) hm)
  rw [hform,scalarCoord_testPlus_norm,scalarCoord_testPlus_twoComponent] at hp
  rw [hform,scalarCoord_testMinus_norm,scalarCoord_testMinus_twoComponent] at hn
  have hdiv : 2 / D.surfaceMeasure.real univ =
      2 * (1 / D.surfaceMeasure.real univ) := by ring
  rw [hdiv] at hp hn
  by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg hb]
    linarith
  · rw [abs_of_neg (lt_of_not_ge hb)]
    linarith

end CliffordAnalysis.SzegoDiagonals.ExistingPaperQuantitative

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperDiagonalForm

open ExistingClifford ExistingLibrary ExistingLowerBound

/-- The two Clifford test vectors give the two real eigenvalue signs.
This applies in all dimensions whenever the two-component form is known. -/
theorem twoComponent_abs_lt_scalar {n : ℕ} (hm : 4 ≤ n+1)
    (D : SmoothDomain (n+1)) {x : EuclideanPoint (n+1)} (hx : x ∈ domainInner D)
    {a b : ℝ}
    (hform : hypersurfaceSzegoKernel D (kernel_dimension_bound hm) x x =
      a • (1 : EuclideanCliffordAlgebra (n+1)) + b • bladeFour (n+1) hm) :
    |b| < a := by
  have h := ExistingPaperQuantitative.twoComponent_quantitative_lower_bound hm D hx hform
  have hp := one_div_pos.mpr (surface_area_pos D (kernel_dimension_bound hm) hx)
  linarith

/-- The already proved genuine counterexample in dimension four has
an exact two-component diagonal with a nonzero four-blade coefficient
and strict positivity of both eigenvalues. The sign b > 0 for the
specified positive equal-amplitude family is a further obligation. -/
theorem actual_counterexample_four_twoComponent :
    ∃ D : SmoothDomain 4, (0 : EuclideanPoint 4) ∈ domainInner D ∧
      ∃ a b : ℝ, b ≠ 0 ∧ |b| < a ∧
        hypersurfaceSzegoKernel D (by decide) 0 0 =
          a • (1 : EuclideanCliffordAlgebra 4) + b • bladeFour 4 (by decide) := by
  obtain ⟨D,hD,hne⟩ := ExistingDependencies.actual_counterexample_dimension_four
  let S := hypersurfaceSzegoKernel D (by decide) 0 0
  let a := euclideanCliffordCoordinateEquiv 4 S ∅
  let b := gradeFourCoefficient 4 (by decide) S
  have hform : S = a • (1 : EuclideanCliffordAlgebra 4) + b • bladeFour 4 (by decide) :=
    diagonal_four_eq_twoComponent D hD
  have hb : b ≠ 0 := by
    intro hb
    have hscalar := (scalar_iff_gradeFour_zero_of_twoComponent 4 (by decide)
      S hform).2 hb
    obtain ⟨r,hr⟩ := hscalar
    exact hne r hr
  exact ⟨D,hD,a,b,hb,twoComponent_abs_lt_scalar (n := 3) (by decide) D hD hform,hform⟩

end CliffordAnalysis.SzegoDiagonals.ExistingPaperDiagonalForm
