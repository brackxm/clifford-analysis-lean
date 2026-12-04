/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Polynomial
public import CliffordAnalysis.Polynomial.Dirac

/-!
# Polynomial Cauchy–Kovalevskaya Dirac operator

The CK polynomial space keeps the spatial Clifford algebra fixed while adding
a distinguished commuting scalar coordinate.  This file defines the spatial
Dirac operator on CK polynomials and the full CK operator
`∂₀ + D̲`, and proves compatibility of the spatial operator with lifting
boundary data.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

/-- The spatial Euclidean Dirac operator acting on CK polynomials. -/
def ckSpatialDirac {n : ℕ} (f : CKPolynomial n) : CKPolynomial n :=
  euclideanDirac (fun i => ckSpatialPartialDerivative i) f

/-- The spatial CK Dirac operator unfolds to the coordinate sum `∑ i, eᵢ ∂ᵢ`.

**True by `rfl`, because the operator was defined this way**: `ckSpatialDirac` is
`euclideanDirac`, which is `dirac` over `standardCliffordFrame`, which *is* this sum.
An unfolding lemma for rewriting.  The first statement here with content is
`ckSpatialDirac_boundaryLift`. -/
theorem ckSpatialDirac_eq_sum
    {n : ℕ} (f : CKPolynomial n) :
    ckSpatialDirac f =
      ∑ i,
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
          ckSpatialPartialDerivative i f := by
  rfl

/-- The spatial CK Dirac operator is additive. -/
theorem ckSpatialDirac_add {n : ℕ} (f g : CKPolynomial n) :
    ckSpatialDirac (f + g) = ckSpatialDirac f + ckSpatialDirac g := by
  simp only [ckSpatialDirac_eq_sum, map_add, smul_add, Finset.sum_add_distrib]

/-- Spatial CK Dirac differentiation commutes with lifting boundary data. -/
theorem ckSpatialDirac_boundaryLift
    {n : ℕ} (f : CliffordPolynomial n) :
    ckSpatialDirac (ckBoundaryLift f) =
      ckBoundaryLift (polynomialDirac f) := by
  calc
    ckSpatialDirac (ckBoundaryLift f) =
        ∑ i,
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
            ckSpatialPartialDerivative i (ckBoundaryLift f) := by
              rw [ckSpatialDirac_eq_sum]
    _ = ∑ i,
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
            ckBoundaryLift (polynomialPartialDerivative i f) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [ckSpatialPartialDerivative_boundaryLift]
    _ = ∑ i,
          ckBoundaryLift
            (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
              polynomialPartialDerivative i f) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [map_smul]
    _ = ckBoundaryLift
          (∑ i,
            CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
              polynomialPartialDerivative i f) := by
              rw [map_sum]
    _ = ckBoundaryLift (polynomialDirac f) := by
          rw [polynomialDirac_eq_sum]

/-- The full polynomial CK operator `∂₀ + D̲`. -/
def ckDirac {n : ℕ} (f : CKPolynomial n) : CKPolynomial n :=
  ckTimeDerivative f + ckSpatialDirac f

/-- On lifted boundary data the CK operator reduces to the lifted spatial
Dirac operator, since the distinguished derivative vanishes. -/
theorem ckDirac_boundaryLift
    {n : ℕ} (f : CliffordPolynomial n) :
    ckDirac (ckBoundaryLift f) = ckBoundaryLift (polynomialDirac f) := by
  rw [ckDirac, ckTimeDerivative_boundaryLift, zero_add,
    ckSpatialDirac_boundaryLift]

end CliffordAnalysis
