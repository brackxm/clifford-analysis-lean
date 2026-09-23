/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Polynomial.HomogeneousDirac

/-!
# The polynomial position-vector operator

The Euclidean position vector is

`X = ∑ i, eᵢ xᵢ`.

Coordinate multiplication acts only on the scalar polynomial tensor factor and is
therefore Clifford-linear. Multiplication by the Clifford generator on the left is
only real-linear, so the full position-vector operator is packaged as a real-linear map.

The position operator raises homogeneous degree by one.

## References

For the vector variable `X = ∑ eₐ Xₐ` and `X² = −‖X‖²` see [BDS10, §2] and [BCRS89, p. 299]. Its
interaction with polynomial degree is [DSS92, II.1.12.1, (1.39) and Proposition 4, pp. 215–220].
All verified; see the reference key in the repository README.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- The `i`th standard Clifford generator. -/
def euclideanCliffordGenerator {n : ℕ} (i : Fin n) : EuclideanCliffordAlgebra n :=
  CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)

@[simp]
theorem euclideanCliffordGenerator_sq {n : ℕ} (i : Fin n) :
    euclideanCliffordGenerator i * euclideanCliffordGenerator i = -1 := by
  exact (standardCliffordFrame n).gen_sq i

/-- Distinct standard Euclidean Clifford generators anticommute. -/
theorem euclideanCliffordGenerator_anticommute
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    euclideanCliffordGenerator i * euclideanCliffordGenerator j +
      euclideanCliffordGenerator j * euclideanCliffordGenerator i = 0 := by
  exact (standardCliffordFrame n).gen_anticommute hij

/-- Multiplication by the `i`th coordinate on Clifford-valued polynomials. -/
def polynomialCoordinateMultiplication {n : ℕ} (i : Fin n) :
    CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n)
    (LinearMap.mulLeft ℝ (MvPolynomial.X i))

/-- Value of coordinate multiplication on a pure tensor.  True by `rfl`:
`polynomialCoordinateMultiplication i` is *defined* as `lTensor` of
`LinearMap.mulLeft ℝ (X i)`. -/
@[simp]
theorem polynomialCoordinateMultiplication_tmul
    {n : ℕ} (i : Fin n)
    (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialCoordinateMultiplication i (CliffordPolynomial.tmul a p) =
      CliffordPolynomial.tmul a (MvPolynomial.X i * p) := by
  rfl

/-- The `i`th summand `eᵢ xᵢ` of the position-vector operator, as a real-linear map. -/
def polynomialPositionTermLinearMap {n : ℕ} (i : Fin n) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  (leftCliffordMulRealLinear (euclideanCliffordGenerator i)).comp
    ((polynomialCoordinateMultiplication i).restrictScalars ℝ)

/-- The Euclidean position-vector operator `X = ∑ i, eᵢ xᵢ`. -/
def polynomialPositionLinearMap {n : ℕ} :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  ∑ i, polynomialPositionTermLinearMap i

/-- Apply the Euclidean position-vector operator to a Clifford polynomial. -/
def polynomialPosition {n : ℕ} (f : CliffordPolynomial n) : CliffordPolynomial n :=
  polynomialPositionLinearMap f

/-- The position-vector operator unfolds to the coordinate sum `∑ i, eᵢ xᵢ`.  Definitional:
`polynomialPositionLinearMap` is *defined* as that sum of term maps, and the proof only
unfolds it.  The pure-tensor value `polynomialPosition_tmul` is the form downstream
computations use. -/
theorem polynomialPosition_eq_sum
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialPosition f =
      ∑ i, euclideanCliffordGenerator i • polynomialCoordinateMultiplication i f := by
  classical
  simp [polynomialPosition, polynomialPositionLinearMap,
    polynomialPositionTermLinearMap, leftCliffordMulRealLinear]

/-- Pure-tensor formula for the position-vector operator. -/
theorem polynomialPosition_tmul
    {n : ℕ}
    (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialPosition (CliffordPolynomial.tmul a p) =
      ∑ i, CliffordPolynomial.tmul
        (euclideanCliffordGenerator i * a) (MvPolynomial.X i * p) := by
  classical
  rw [polynomialPosition_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change
    euclideanCliffordGenerator i •
        (a ⊗ₜ[ℝ] (MvPolynomial.X i * p)) =
      (euclideanCliffordGenerator i * a) ⊗ₜ[ℝ] (MvPolynomial.X i * p)
  rw [TensorProduct.smul_tmul', smul_eq_mul]

/-- Multiplication by a coordinate restricted between scalar homogeneous pieces. -/
def scalarHomogeneousCoordinateMultiplication
    {n k : ℕ} (i : Fin n) :
    ScalarHomogeneousPolynomial n k →ₗ[ℝ]
      ScalarHomogeneousPolynomial n (k + 1) :=
  ((LinearMap.mulLeft ℝ (MvPolynomial.X i)).domRestrict
    (MvPolynomial.homogeneousSubmodule (Fin n) ℝ k)).codRestrict
      (MvPolynomial.homogeneousSubmodule (Fin n) ℝ (k + 1))
      (fun p => by
        change (MvPolynomial.X i * p.1).IsHomogeneous (k + 1)
        simpa [Nat.add_comm] using
          (MvPolynomial.isHomogeneous_X (R := ℝ) i).mul p.2)

/-- Coordinate multiplication on the tensor presentation of homogeneous Clifford polynomials. -/
def homogeneousTensorCoordinateMultiplication
    {n k : ℕ} (i : Fin n) :
    HomogeneousCliffordTensor n k →ₗ[EuclideanCliffordAlgebra n]
      HomogeneousCliffordTensor n (k + 1) :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n)
    (scalarHomogeneousCoordinateMultiplication (k := k) i)

/-- Coordinate multiplication commutes with the inclusions of homogeneous pieces. -/
theorem polynomialCoordinateMultiplication_comp_homogeneousCliffordInclusion
    {n k : ℕ} (i : Fin n) :
    (polynomialCoordinateMultiplication i).comp (homogeneousCliffordInclusion n k) =
      (homogeneousCliffordInclusion n (k + 1)).comp
        (homogeneousTensorCoordinateMultiplication (k := k) i) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a p
  rfl

/-- Multiplication by a coordinate raises homogeneous degree by one. -/
theorem polynomialCoordinateMultiplication_mem_homogeneous
    {n k : ℕ} (i : Fin n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialCoordinateMultiplication i f ∈ homogeneousCliffordSubmodule n (k + 1) := by
  rcases hf with ⟨z, rfl⟩
  refine ⟨homogeneousTensorCoordinateMultiplication (k := k) i z, ?_⟩
  simpa [LinearMap.comp_apply] using congrArg
    (fun T : HomogeneousCliffordTensor n k →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n =>
      T z)
    (polynomialCoordinateMultiplication_comp_homogeneousCliffordInclusion (k := k) i).symm

/-- The position-vector operator raises homogeneous degree by one. -/
theorem polynomialPosition_mem_homogeneous
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialPosition f ∈ homogeneousCliffordSubmodule n (k + 1) := by
  classical
  rw [polynomialPosition_eq_sum]
  apply Submodule.sum_mem
  intro i hi
  exact (homogeneousCliffordSubmodule n (k + 1)).smul_mem _
    (polynomialCoordinateMultiplication_mem_homogeneous i hf)

/-- The position operator between consecutive homogeneous Clifford pieces. -/
def homogeneousPolynomialPosition
    {n k : ℕ} :
    HomogeneousCliffordPolynomial n k → HomogeneousCliffordPolynomial n (k + 1) :=
  fun f => ⟨polynomialPosition f.1, polynomialPosition_mem_homogeneous f.2⟩

end CliffordAnalysis
