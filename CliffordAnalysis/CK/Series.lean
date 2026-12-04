/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.ScalarMul
public import CliffordAnalysis.Polynomial.DiracIterate

/-!
# Finite polynomial Cauchy–Kovalevskaya series

This file builds the algebraic summands of the terminating polynomial CK
extension.  The scalar CK coefficient is defined recursively by

`c₀ = 1`, `c_{j+1} = -c_j/(j+1)`,

so mathematically `c_j = (-1)^j/j!`.  This recursion makes the cancellation
between the distinguished derivative of the `(j+1)`st summand and the spatial
Dirac derivative of the `j`th summand explicit.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

/-- Leibniz rule for multiplying the scalar tensor factor of a CK polynomial. -/
theorem ckPartialDerivative_scalarPolynomialMul
    {n : ℕ} (v : Option (Fin n))
    (q : MvPolynomial (Option (Fin n)) ℝ) (f : CKPolynomial n) :
    ckPartialDerivative v (ckScalarPolynomialMul q f) =
      ckScalarPolynomialMul (MvPolynomial.pderiv v q) f +
        ckScalarPolynomialMul q (ckPartialDerivative v f) := by
  rcases f with f
  induction f using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, hx, hy]
      abel
  | tmul a p =>
      change ckPartialDerivative v
          (ckScalarPolynomialMul q (CKPolynomial.tmul a p)) =
        ckScalarPolynomialMul (MvPolynomial.pderiv v q)
            (CKPolynomial.tmul a p) +
          ckScalarPolynomialMul q
            (ckPartialDerivative v (CKPolynomial.tmul a p))
      rw [ckScalarPolynomialMul_tmul, ckPartialDerivative_tmul,
        ckScalarPolynomialMul_tmul, ckPartialDerivative_tmul,
        ckScalarPolynomialMul_tmul, MvPolynomial.pderiv_mul]
      change a ⊗ₜ[ℝ]
          (MvPolynomial.pderiv v q * p + q * MvPolynomial.pderiv v p) =
        a ⊗ₜ[ℝ] (MvPolynomial.pderiv v q * p) +
          a ⊗ₜ[ℝ] (q * MvPolynomial.pderiv v p)
      rw [TensorProduct.tmul_add]

/-- The zero scalar polynomial acts as zero on CK polynomials. -/
theorem ckScalarPolynomialMul_zero
    {n : ℕ} (f : CKPolynomial n) :
    ckScalarPolynomialMul (0 : MvPolynomial (Option (Fin n)) ℝ) f = 0 := by
  rcases f with f
  induction f using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, hx, hy, add_zero]
  | tmul a p =>
      change ckScalarPolynomialMul (0 : MvPolynomial (Option (Fin n)) ℝ)
          (CKPolynomial.tmul a p) = 0
      rw [ckScalarPolynomialMul_tmul]
      simp [CKPolynomial.tmul]

/-- The time derivative of a scalar CK factor times lifted boundary data only
differentiates the scalar factor. -/
theorem ckTimeDerivative_scalarPolynomialMul_boundaryLift
    {n : ℕ} (q : MvPolynomial (Option (Fin n)) ℝ)
    (f : CliffordPolynomial n) :
    ckTimeDerivative (ckScalarPolynomialMul q (ckBoundaryLift f)) =
      ckScalarPolynomialMul (MvPolynomial.pderiv none q) (ckBoundaryLift f) := by
  change ckPartialDerivative none (ckScalarPolynomialMul q (ckBoundaryLift f)) =
    ckScalarPolynomialMul (MvPolynomial.pderiv none q) (ckBoundaryLift f)
  rw [ckPartialDerivative_scalarPolynomialMul]
  have h : ckPartialDerivative none (ckBoundaryLift f) = 0 := by
    exact ckTimeDerivative_boundaryLift f
  rw [h, map_zero, add_zero]

/-- A spatial partial derivative commutes with a scalar factor having zero
partial derivative in that spatial coordinate. -/
theorem ckSpatialPartialDerivative_scalarPolynomialMul_of_pderiv_eq_zero
    {n : ℕ} (i : Fin n) (q : MvPolynomial (Option (Fin n)) ℝ)
    (hq : MvPolynomial.pderiv (some i) q = 0) (f : CKPolynomial n) :
    ckSpatialPartialDerivative i (ckScalarPolynomialMul q f) =
      ckScalarPolynomialMul q (ckSpatialPartialDerivative i f) := by
  change ckPartialDerivative (some i) (ckScalarPolynomialMul q f) =
    ckScalarPolynomialMul q (ckPartialDerivative (some i) f)
  rw [ckPartialDerivative_scalarPolynomialMul, hq,
    ckScalarPolynomialMul_zero, zero_add]

/-- The spatial CK Dirac operator commutes with scalar polynomial factors that
are independent of all spatial variables. -/
theorem ckSpatialDirac_scalarPolynomialMul_of_spatialConstant
    {n : ℕ} (q : MvPolynomial (Option (Fin n)) ℝ)
    (hq : ∀ i : Fin n, MvPolynomial.pderiv (some i) q = 0)
    (f : CKPolynomial n) :
    ckSpatialDirac (ckScalarPolynomialMul q f) =
      ckScalarPolynomialMul q (ckSpatialDirac f) := by
  rw [ckSpatialDirac_eq_sum, ckSpatialDirac_eq_sum]
  calc
    (∑ i,
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
          ckSpatialPartialDerivative i (ckScalarPolynomialMul q f)) =
      ∑ i,
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
          ckScalarPolynomialMul q (ckSpatialPartialDerivative i f) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [ckSpatialPartialDerivative_scalarPolynomialMul_of_pderiv_eq_zero
              i q (hq i)]
    _ = ∑ i,
        ckScalarPolynomialMul q
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
            ckSpatialPartialDerivative i f) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [map_smul]
    _ = ckScalarPolynomialMul q
        (∑ i,
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
            ckSpatialPartialDerivative i f) := by
          rw [map_sum]

/-- Negating a scalar polynomial factor negates the resulting CK polynomial. -/
theorem ckScalarPolynomialMul_neg
    {n : ℕ} (q : MvPolynomial (Option (Fin n)) ℝ) (f : CKPolynomial n) :
    ckScalarPolynomialMul (-q) f = -ckScalarPolynomialMul q f := by
  rcases f with f
  induction f using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, hx, hy, neg_add_rev, add_comm]
  | tmul a p =>
      change ckScalarPolynomialMul (-q) (CKPolynomial.tmul a p) =
        -ckScalarPolynomialMul q (CKPolynomial.tmul a p)
      rw [ckScalarPolynomialMul_tmul, ckScalarPolynomialMul_tmul, neg_mul]
      change a ⊗ₜ[ℝ] (-(q * p)) = -(a ⊗ₜ[ℝ] (q * p))
      rw [TensorProduct.tmul_neg]

/-- Recursive real coefficient of the polynomial CK series. -/
def ckSeriesCoefficient : ℕ → ℝ
  | 0 => 1
  | j + 1 => -ckSeriesCoefficient j / (j + 1)

/-- Defining equation of `ckSeriesCoefficient` at `0`; true by `rfl`. -/
@[simp]
theorem ckSeriesCoefficient_zero : ckSeriesCoefficient 0 = 1 := by
  rfl

/-- Defining equation of `ckSeriesCoefficient` at a successor; true by `rfl`.  The form the
differentiation argument actually uses is `ckSeriesCoefficient_succ_mul`. -/
@[simp]
theorem ckSeriesCoefficient_succ (j : ℕ) :
    ckSeriesCoefficient (j + 1) = -ckSeriesCoefficient j / (j + 1) := by
  rfl

/-- The coefficient recursion in the cancellation form used by differentiation. -/
theorem ckSeriesCoefficient_succ_mul (j : ℕ) :
    ckSeriesCoefficient (j + 1) * (j + 1 : ℝ) = -ckSeriesCoefficient j := by
  have h : (j + 1 : ℝ) ≠ 0 := by positivity
  simp [ckSeriesCoefficient, h]

/-- The CK coefficient recursion has the classical closed form `c_j = (-1)^j/j!`.
This identifies the finite CK series of this file with the classical Cauchy–Kovalevskaya
series `∑ (-x₀)^j/j! D^j f`. -/
theorem ckSeriesCoefficient_eq (j : ℕ) :
    ckSeriesCoefficient j = (-1) ^ j / (Nat.factorial j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [ckSeriesCoefficient_succ, ih, Nat.factorial_succ]
      push_cast
      field_simp
      ring

/-- The scalar polynomial `c_j x₀^j` occurring in the `j`th CK summand. -/
def ckSeriesScalar {n : ℕ} (j : ℕ) :
    MvPolynomial (Option (Fin n)) ℝ :=
  MvPolynomial.C (ckSeriesCoefficient j) * (MvPolynomial.X none) ^ j

/-- A CK series scalar depends only on the distinguished coordinate. -/
private theorem mvPolynomial_pderiv_some_ckSeriesScalar
    {n : ℕ} (i : Fin n) (j : ℕ) :
    MvPolynomial.pderiv (some i) (ckSeriesScalar (n := n) j) = 0 := by
  simp [ckSeriesScalar]

/-- Distinguished differentiation of consecutive CK scalar coefficients. -/
theorem pderiv_none_ckSeriesScalar_succ
    {n : ℕ} (j : ℕ) :
    MvPolynomial.pderiv none (ckSeriesScalar (n := n) (j + 1)) =
      -ckSeriesScalar (n := n) j := by
  simp only [ckSeriesScalar, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
    zero_mul, zero_add, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self, mul_one, Nat.add_sub_cancel]
  rw [← mul_assoc]
  rw [← map_natCast
    (MvPolynomial.C : ℝ →+* MvPolynomial (Option (Fin n)) ℝ) (j + 1)]
  rw [← MvPolynomial.C_mul]
  rw [Nat.cast_add, Nat.cast_one]
  rw [ckSeriesCoefficient_succ_mul]
  simp

/-- The `j`th CK summand for boundary datum `f`. -/
def ckSeriesTerm {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) : CKPolynomial n :=
  ckScalarPolynomialMul (ckSeriesScalar (n := n) j)
    (ckBoundaryLift (polynomialDiracIterate j f))

/-- The spatial CK Dirac derivative of a summand advances the iterated boundary
Dirac derivative by one. -/
theorem ckSpatialDirac_seriesTerm
    {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    ckSpatialDirac (ckSeriesTerm j f) =
      ckScalarPolynomialMul (ckSeriesScalar (n := n) j)
        (ckBoundaryLift (polynomialDiracIterate (j + 1) f)) := by
  rw [ckSeriesTerm,
    ckSpatialDirac_scalarPolynomialMul_of_spatialConstant
      (ckSeriesScalar (n := n) j)
      (fun i => mvPolynomial_pderiv_some_ckSeriesScalar i j),
    ckSpatialDirac_boundaryLift, polynomialDiracIterate_succ]

/-- Adjacent CK summands cancel under time and spatial Dirac differentiation. -/
theorem ckTimeDerivative_seriesTerm_succ
    {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    ckTimeDerivative (ckSeriesTerm (j + 1) f) =
      -ckSpatialDirac (ckSeriesTerm j f) := by
  rw [ckSeriesTerm, ckTimeDerivative_scalarPolynomialMul_boundaryLift,
    pderiv_none_ckSeriesScalar_succ,
    ckScalarPolynomialMul_neg, ckSpatialDirac_seriesTerm]

end CliffordAnalysis
