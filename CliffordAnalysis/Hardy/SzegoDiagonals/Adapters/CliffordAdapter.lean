/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Smooth.Basic

/-!
# Concrete Clifford coefficient adapter for the existing project

This module uses the definitions and proved basis theorems of
`brackxm/clifford-analysis-lean`, at commit
`b8821803fae474bd8c3a867d72232c25fc237843`.

It does not replace or modify those definitions.  In particular, its coefficient
is a coordinate of the existing `EuclideanCliffordAlgebra`, using the existing
canonical monomial basis, rather than an abstract postulated grade map.

The four-dimensional oriented blade has indices `0,1,2,3` in Lean's `Fin m`
convention.  These are the manuscript's `e₁,e₂,e₃,e₄`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis.SzegoDiagonals.ExistingClifford

open CliffordAnalysis

/-- The first four coordinate indices, embedded into the ambient dimension. -/
def firstFourBlade (m : ℕ) (hm : 4 ≤ m) : Finset (Fin m) :=
  (Finset.univ : Finset (Fin 4)).map (Fin.castLEEmb hm)

@[simp]
theorem firstFourBlade_card (m : ℕ) (hm : 4 ≤ m) :
    (firstFourBlade m hm).card = 4 := by
  simp [firstFourBlade]

theorem firstFourBlade_ne_empty (m : ℕ) (hm : 4 ≤ m) :
    firstFourBlade m hm ≠ ∅ := by
  intro h
  have hcard := firstFourBlade_card m hm
  rw [h, Finset.card_empty] at hcard
  norm_num at hcard

/-- The actual real linear coordinate of the first four-generator blade. -/
def gradeFourCoefficient (m : ℕ) (hm : 4 ≤ m) :
    EuclideanCliffordAlgebra m →ₗ[ℝ] ℝ :=
  (LinearMap.proj (firstFourBlade m hm)).comp
    (euclideanCliffordCoordinateEquiv m).toLinearMap

@[simp]
theorem gradeFourCoefficient_apply (m : ℕ) (hm : 4 ≤ m)
    (a : EuclideanCliffordAlgebra m) :
    gradeFourCoefficient m hm a =
      euclideanCliffordCoordinateEquiv m a (firstFourBlade m hm) := rfl

/-- Every nonempty existing Clifford coordinate annihilates scalar embeddings.
The proof uses the existing theorem that the empty basis vector is `1`. -/
theorem nonempty_coordinate_scalar (m : ℕ) (T : Finset (Fin m))
    (hT : T ≠ ∅) (r : ℝ) :
    euclideanCliffordCoordinateEquiv m
      (algebraMap ℝ (EuclideanCliffordAlgebra m) r) T = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply,
    ← euclideanCliffordBasis_empty,
    euclideanCliffordCoordinateEquiv_basis_apply, smul_eq_mul]
  rw [ite_eq_right_iff.2 fun h => absurd h.symm hT, mul_zero]

theorem gradeFourCoefficient_scalar (m : ℕ) (hm : 4 ≤ m) (r : ℝ) :
    gradeFourCoefficient m hm
      (algebraMap ℝ (EuclideanCliffordAlgebra m) r) = 0 :=
  nonempty_coordinate_scalar m (firstFourBlade m hm)
    (firstFourBlade_ne_empty m hm) r

/-- The selected oriented monomial has grade-four coefficient one.  Its
identification as an ordered Clifford product is already proved upstream. -/
theorem gradeFourCoefficient_monomial (m : ℕ) (hm : 4 ≤ m) :
    gradeFourCoefficient m hm
      (euclideanCliffordMonomial m (firstFourBlade m hm)) = 1 := by
  rw [gradeFourCoefficient_apply, ← euclideanCliffordBasis_eq_monomial,
    euclideanCliffordCoordinateEquiv_basis_apply]
  simp

/-- A nonzero value of the concrete grade-four coordinate proves that an actual
Clifford value is not any real scalar. -/
theorem not_scalar_of_gradeFourCoefficient_ne_zero
    (m : ℕ) (hm : 4 ≤ m) (a : EuclideanCliffordAlgebra m)
    (ha : gradeFourCoefficient m hm a ≠ 0) :
    ¬ ∃ r : ℝ, a = algebraMap ℝ (EuclideanCliffordAlgebra m) r := by
  rintro ⟨r, hr⟩
  apply ha
  rw [hr, gradeFourCoefficient_scalar]

end CliffordAnalysis.SzegoDiagonals.ExistingClifford
