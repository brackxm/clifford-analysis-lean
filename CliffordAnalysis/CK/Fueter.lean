/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Uniqueness

/-!
# Degree-one Fueter variables

The first constructive monogenic polynomials obtained from CK extension are
the degree-one Fueter variables. For the `i`th spatial coordinate their
boundary value is `xᵢ`, and the CK equation gives the explicit polynomial
`xᵢ - x₀ eᵢ`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

/-- Negation in the scalar tensor factor agrees with negation of the CK
polynomial. -/
@[simp]
theorem ckPolynomial_tmul_neg
    {n : ℕ} (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Option (Fin n)) ℝ) :
    CKPolynomial.tmul a (-p) = -CKPolynomial.tmul a p := by
  change a ⊗ₜ[ℝ] (-p) = -(a ⊗ₜ[ℝ] p)
  exact TensorProduct.tmul_neg a p

/-- The degree-one Fueter variable associated to the `i`th spatial coordinate,
defined as the CK partial series through order one. -/
def ckFueterVariable {n : ℕ} (i : Fin n) : CKPolynomial n :=
  ckPartialSeries 1 (CliffordPolynomial.coordinate i)

/-- A Fueter variable is CK-monogenic. -/
@[simp]
theorem ckDirac_ckFueterVariable
    {n : ℕ} (i : Fin n) :
    ckDirac (ckFueterVariable i) = 0 := by
  unfold ckFueterVariable
  exact ckDirac_partialSeries_eq_zero_of_iterate_succ_eq_zero
    1 (CliffordPolynomial.coordinate i)
    (polynomialDiracIterate_two_coordinate i)

/-- A Fueter variable has the expected spatial coordinate as boundary value. -/
@[simp]
theorem ckBoundaryEval_ckFueterVariable
    {n : ℕ} (i : Fin n) :
    ckBoundaryEval (ckFueterVariable i) =
      CliffordPolynomial.coordinate i := by
  unfold ckFueterVariable
  exact ckBoundaryEval_partialSeries 1 (CliffordPolynomial.coordinate i)

/-- The degree-one Fueter variable is the canonical CK extension of the
corresponding coordinate polynomial. -/
theorem ckFueterVariable_eq_ckExtension_coordinate
    {n : ℕ} (i : Fin n) :
    ckFueterVariable i = ckExtension (CliffordPolynomial.coordinate i) := by
  exact ckExtension_unique
    (CliffordPolynomial.coordinate i) (ckFueterVariable i)
    (ckDirac_ckFueterVariable i) (ckBoundaryEval_ckFueterVariable i)

/-- Explicit CK formula for a degree-one Clifford monomial:
`CK(a xᵢ) = a xᵢ - x₀ eᵢ a`. -/
theorem ckExtension_tmul_X
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (i : Fin n) :
    ckExtension (CliffordPolynomial.tmul a (MvPolynomial.X i)) =
      CKPolynomial.tmul a (MvPolynomial.X (some i)) -
        CKPolynomial.tmul
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * a)
          (MvPolynomial.X none) := by
  let f := CliffordPolynomial.tmul a (MvPolynomial.X i)
  have hmon : ckDirac (ckPartialSeries 1 f) = 0 :=
    ckDirac_partialSeries_eq_zero_of_iterate_succ_eq_zero
      1 f (polynomialDiracIterate_two_tmul_X a i)
  have hboundary : ckBoundaryEval (ckPartialSeries 1 f) = f :=
    ckBoundaryEval_partialSeries 1 f
  have hcanonical : ckPartialSeries 1 f = ckExtension f :=
    ckExtension_unique f (ckPartialSeries 1 f) hmon hboundary
  rw [← hcanonical]
  dsimp [f]
  rw [show 1 = 0 + 1 by decide, ckPartialSeries_succ, ckPartialSeries_zero]
  simp only [ckSeriesTerm, polynomialDiracIterate_zero,
    polynomialDiracIterate_succ, polynomialDirac_tmul_X]
  simp_rw [ckBoundaryLift_tmul, ckScalarPolynomialMul_tmul]
  simp [ckSeriesScalar, ckSeriesCoefficient,
    CliffordPolynomial.ofClifford, ckPolynomial_tmul_neg, sub_eq_add_neg]

/-- The canonical CK extension of a coordinate polynomial has the classical
Fueter-variable formula. -/
theorem ckExtension_coordinate_eq_spatial_sub_time_generator
    {n : ℕ} (i : Fin n) :
    ckExtension (CliffordPolynomial.coordinate i) =
      CKPolynomial.spatialCoordinate i -
        CKPolynomial.tmul
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))
          (MvPolynomial.X none) := by
  change ckExtension (CliffordPolynomial.tmul 1 (MvPolynomial.X i)) =
    CKPolynomial.tmul 1 (MvPolynomial.X (some i)) -
      CKPolynomial.tmul
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))
        (MvPolynomial.X none)
  simpa using (ckExtension_tmul_X (n := n) (1 : EuclideanCliffordAlgebra n) i)

/-- Concrete formula for the degree-one Fueter variable:
`xᵢ - x₀ eᵢ`. -/
theorem ckFueterVariable_eq_spatial_sub_time_generator
    {n : ℕ} (i : Fin n) :
    ckFueterVariable i =
      CKPolynomial.spatialCoordinate i -
        CKPolynomial.tmul
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))
          (MvPolynomial.X none) := by
  rw [ckFueterVariable_eq_ckExtension_coordinate,
    ckExtension_coordinate_eq_spatial_sub_time_generator]

end CliffordAnalysis
