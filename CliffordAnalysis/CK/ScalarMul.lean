/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Dirac

/-!
# Scalar multiplication for polynomial CK extension

This file provides the scalar multiplication operation needed for the finite
Cauchy–Kovalevskaya series.  Multiplication acts only on the commuting scalar
polynomial tensor factor, so the spatial Clifford algebra remains fixed.

The distinguished time coordinate enters the series through the scalar
polynomials `ckSeriesScalar` built in `CliffordAnalysis.CK.Series`, which are
multiplied in with `ckScalarPolynomialMul`.  No time power is formed *here*:
this file was named `TimePower.lean` until 2026-09-22, which audit part 8
recorded as `P16`, because the name described the consumer rather than the
contents.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- Multiply the scalar polynomial tensor factor of a CK polynomial on the left
by `q`. -/
def ckScalarPolynomialMul {n : ℕ}
    (q : MvPolynomial (Option (Fin n)) ℝ) :
    CKPolynomial n →ₗ[EuclideanCliffordAlgebra n] CKPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n)
    (LinearMap.mulLeft ℝ q)

/-- Value of scalar multiplication of the polynomial factor on a pure tensor.  True by
`rfl`: `ckScalarPolynomialMul q` is *defined* as `lTensor` of `LinearMap.mulLeft ℝ q`. -/
@[simp]
theorem ckScalarPolynomialMul_tmul
    {n : ℕ} (q : MvPolynomial (Option (Fin n)) ℝ)
    (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckScalarPolynomialMul q (CKPolynomial.tmul a p) =
      CKPolynomial.tmul a (q * p) := by
  rfl

end CliffordAnalysis
