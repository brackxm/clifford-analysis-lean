/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Polynomial.Basic

/-!
# Coordinate derivatives of Clifford-valued polynomials

The partial derivative acts on the scalar polynomial tensor factor and leaves the
Clifford coefficient unchanged. Mathlib's heterobasic tensor-product `lTensor`
packages this directly as a Clifford-linear endomorphism.
-/

noncomputable section

namespace CliffordAnalysis

/-- Partial differentiation with respect to the `i`th Euclidean coordinate. -/
def polynomialPartialDerivative {n : ℕ} (i : Fin n) :
    CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n)
    (MvPolynomial.pderiv i).toLinearMap

/-- Value of coordinate differentiation on a pure tensor.  True by `rfl`:
`polynomialPartialDerivative i` is *defined* as `lTensor` of `MvPolynomial.pderiv i`,
which acts on the scalar factor and leaves the Clifford factor alone.  An interface
lemma for rewriting, not a computation. -/
@[simp]
theorem polynomialPartialDerivative_tmul
    {n : ℕ} (i : Fin n)
    (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialPartialDerivative i (CliffordPolynomial.tmul a p) =
      CliffordPolynomial.tmul a (MvPolynomial.pderiv i p) := by
  rfl

/-- Formal partial derivatives of scalar multivariate polynomials commute, over any set of
variables.  Stated for an arbitrary `σ` because the CK layer needs it on `Option (Fin n)`
(`ckPartialDerivative_comm_apply`); mathlib has no such lemma. -/
theorem mvPolynomial_pderiv_comm
    {σ : Type*} (i j : σ) (p : MvPolynomial σ ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  classical
  by_cases hij : i = j
  · subst j
    rfl
  ext m
  simp [MvPolynomial.coeff_pderiv, hij, Ne.symm hij,
    add_comm, add_left_comm, mul_comm, mul_left_comm]

/-- The Clifford-linear coordinate derivatives commute as linear maps. -/
theorem polynomialPartialDerivative_comm
    {n : ℕ} (i j : Fin n) :
    (polynomialPartialDerivative i).comp (polynomialPartialDerivative j) =
      (polynomialPartialDerivative j).comp (polynomialPartialDerivative i) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a p
  simp only [LinearMap.comp_apply, polynomialPartialDerivative,
    TensorProduct.AlgebraTensorModule.lTensor_tmul]
  exact congrArg
    (fun q : MvPolynomial (Fin n) ℝ => a ⊗ₜ[ℝ] q)
    (mvPolynomial_pderiv_comm i j p)

/-- Pointwise form of commutation, suitable for the abstract Dirac-square theorem. -/
theorem polynomialPartialDerivative_comm_apply
    {n : ℕ} (i j : Fin n) (f : CliffordPolynomial n) :
    polynomialPartialDerivative i (polynomialPartialDerivative j f) =
      polynomialPartialDerivative j (polynomialPartialDerivative i f) := by
  have h := congrArg
    (fun T : CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n => T f)
    (polynomialPartialDerivative_comm i j)
  simpa using h

/-- Coordinate differentiation of a scalar polynomial embedded as `1 ⊗ p`.  True by
`rfl`: this is `polynomialPartialDerivative_tmul` at `a = 1`, and
`CliffordPolynomial.ofMvPolynomial` is by definition `1 ⊗ -`. -/
@[simp]
theorem polynomialPartialDerivative_ofMvPolynomial
    {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    polynomialPartialDerivative i (CliffordPolynomial.ofMvPolynomial p) =
      CliffordPolynomial.ofMvPolynomial (MvPolynomial.pderiv i p) := by
  rfl

@[simp]
theorem polynomialPartialDerivative_ofClifford
    {n : ℕ} (i : Fin n) (a : EuclideanCliffordAlgebra n) :
    polynomialPartialDerivative i (CliffordPolynomial.ofClifford a) = 0 := by
  simp [CliffordPolynomial.ofClifford]

@[simp]
theorem polynomialPartialDerivative_coordinate_self
    {n : ℕ} (i : Fin n) :
    polynomialPartialDerivative i (CliffordPolynomial.coordinate i) =
      CliffordPolynomial.ofMvPolynomial 1 := by
  simp [CliffordPolynomial.coordinate]

@[simp]
theorem polynomialPartialDerivative_coordinate_of_ne
    {n : ℕ} {i j : Fin n} (hji : j ≠ i) :
    polynomialPartialDerivative i (CliffordPolynomial.coordinate j) = 0 := by
  simp [CliffordPolynomial.coordinate, MvPolynomial.pderiv_X_of_ne hji]

end CliffordAnalysis
