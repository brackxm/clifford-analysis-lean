/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Boundary
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Time coefficients of polynomial Cauchy–Kovalevskaya polynomials

A scalar polynomial in variables indexed by `Option (Fin n)` is canonically a
univariate polynomial in the distinguished variable `x₀`, with coefficients in
the spatial polynomial ring.  Tensoring this coordinate decomposition with the
spatial Clifford algebra gives a finite coefficient representation of every CK
polynomial.

This file exposes the resulting time-coefficient maps and proves that the zeroth
coefficient is exactly CK boundary evaluation.  The coefficient representation
is injective, which will be the algebraic separation principle used for CK
uniqueness.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- Scalar CK polynomials, viewed as finitely supported sequences of spatial
polynomial coefficients in powers of `x₀`. -/
noncomputable def ckTimeScalarEquiv (n : ℕ) :
    MvPolynomial (Option (Fin n)) ℝ ≃ₗ[ℝ]
      (ℕ →₀ MvPolynomial (Fin n) ℝ) :=
  (MvPolynomial.optionEquivLeft ℝ (Fin n)).toLinearEquiv ≪≫ₗ
    ((Polynomial.basisMonomials (MvPolynomial (Fin n) ℝ)).repr).restrictScalars ℝ

/-- The `j`th spatial scalar coefficient in the distinguished variable `x₀`. -/
def ckTimeScalarCoefficient (n : ℕ) (j : ℕ) :
    MvPolynomial (Option (Fin n)) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ((Polynomial.lcoeff (MvPolynomial (Fin n) ℝ) j).restrictScalars ℝ).comp
    (MvPolynomial.optionEquivLeft ℝ (Fin n)).toLinearMap

/-- Value of the `j`th time coefficient; true by `rfl`, since the map is *defined* as
`Polynomial.lcoeff j` composed with `MvPolynomial.optionEquivLeft`. -/
@[simp]
theorem ckTimeScalarCoefficient_apply
    {n : ℕ} (j : ℕ) (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckTimeScalarCoefficient n j p =
      (MvPolynomial.optionEquivLeft ℝ (Fin n) p).coeff j := by
  rfl

/-- The coefficient coordinate of the scalar equivalence agrees with the direct
coefficient map. -/
theorem ckTimeScalarEquiv_apply
    {n : ℕ} (p : MvPolynomial (Option (Fin n)) ℝ) (j : ℕ) :
    ckTimeScalarEquiv n p j = ckTimeScalarCoefficient n j p := by
  simp [ckTimeScalarEquiv, ckTimeScalarCoefficient,
    Polynomial.basisMonomials, Polynomial.coeff]

/-- The `j`th Clifford-valued spatial coefficient in the distinguished
variable `x₀`. -/
def ckTimeCoefficient {n : ℕ} (j : ℕ) :
    CKPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n)
    (ckTimeScalarCoefficient n j)

@[simp]
theorem ckTimeCoefficient_tmul
    {n : ℕ} (j : ℕ) (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckTimeCoefficient j (CKPolynomial.tmul a p) =
      CliffordPolynomial.tmul a
        ((MvPolynomial.optionEquivLeft ℝ (Fin n) p).coeff j) := by
  change CliffordPolynomial.tmul a (ckTimeScalarCoefficient n j p) = _
  rw [ckTimeScalarCoefficient_apply]

/-- All time coefficients at once.  This is a linear equivalence from CK
polynomials to finitely supported families of spatial Clifford polynomials. -/
noncomputable def ckTimeCoefficientEquiv {n : ℕ} :
    CKPolynomial n ≃ₗ[ℝ] (ℕ →₀ CliffordPolynomial n) :=
  (ckTimeScalarEquiv n).lTensor (EuclideanCliffordAlgebra n) ≪≫ₗ
    TensorProduct.finsuppRight
      ℝ ℝ
      (EuclideanCliffordAlgebra n)
      (MvPolynomial (Fin n) ℝ)
      ℕ

/-- The coordinate of the coefficient equivalence is the corresponding bundled
time-coefficient map. -/
theorem ckTimeCoefficientEquiv_apply
    {n : ℕ} (f : CKPolynomial n) (j : ℕ) :
    ckTimeCoefficientEquiv f j = ckTimeCoefficient j f := by
  rcases f with f
  induction f using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul a p =>
      change
        (TensorProduct.finsuppRight
          ℝ ℝ
          (EuclideanCliffordAlgebra n)
          (MvPolynomial (Fin n) ℝ)
          ℕ
          ((ckTimeScalarEquiv n).lTensor
            (EuclideanCliffordAlgebra n) (a ⊗ₜ[ℝ] p))) j =
          (ckTimeScalarCoefficient n j).lTensor
            (EuclideanCliffordAlgebra n) (a ⊗ₜ[ℝ] p)
      rw [LinearEquiv.lTensor_tmul,
        TensorProduct.finsuppRight_apply_tmul_apply,
        LinearMap.lTensor_tmul, ckTimeScalarEquiv_apply]

/-- CK polynomials are determined by all of their `x₀` coefficients. -/
theorem ckTimeCoefficient_ext
    {n : ℕ} {f g : CKPolynomial n}
    (h : ∀ j, ckTimeCoefficient j f = ckTimeCoefficient j g) :
    f = g := by
  apply ckTimeCoefficientEquiv.injective
  ext j
  simpa only [ckTimeCoefficientEquiv_apply] using h j

/-- The constant `x₀` coefficient of a scalar CK polynomial is boundary
evaluation at `x₀ = 0`. -/
theorem ckTimeScalarCoefficient_zero_eq_ckBoundaryScalarEval
    {n : ℕ} (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckTimeScalarCoefficient n 0 p = ckBoundaryScalarEval n p := by
  rw [ckTimeScalarCoefficient_apply]
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp [ckBoundaryScalarEval]
  | add p q hp hq =>
      simp only [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p i hp =>
      cases i with
      | none =>
          simp [ckBoundaryScalarEval_mul, hp]
      | some i =>
          simp [ckBoundaryScalarEval_mul, hp]

/-- The zeroth Clifford-valued time coefficient is exactly boundary evaluation. -/
theorem ckTimeCoefficient_zero_eq_ckBoundaryEval
    {n : ℕ} (f : CKPolynomial n) :
    ckTimeCoefficient 0 f = ckBoundaryEval f := by
  rcases f with f
  induction f using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, hx, hy]
  | tmul a p =>
      change ckTimeCoefficient 0 (CKPolynomial.tmul a p) =
        ckBoundaryEval (CKPolynomial.tmul a p)
      rw [ckTimeCoefficient_tmul, ckBoundaryEval_tmul,
        ← ckTimeScalarCoefficient_zero_eq_ckBoundaryScalarEval p,
        ckTimeScalarCoefficient_apply]

end CliffordAnalysis
