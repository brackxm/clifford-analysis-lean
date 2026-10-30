/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.FiniteSeries

/-!
# Boundary evaluation for polynomial Cauchy–Kovalevskaya extension

Boundary evaluation sets the distinguished scalar variable `x₀` to zero and
retains the spatial variables.  It maps CK polynomials back to ordinary spatial
Clifford-valued polynomials and is a left inverse to `ckBoundaryLift`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- Scalar assignment used for CK boundary evaluation: `x₀ ↦ 0` and
`xᵢ ↦ xᵢ`. -/
def ckBoundaryScalarAssignment (n : ℕ) :
    Option (Fin n) → MvPolynomial (Fin n) ℝ
  | none => 0
  | some i => MvPolynomial.X i

/-- Evaluate a scalar CK polynomial on the boundary `x₀ = 0`. -/
def ckBoundaryScalarEval (n : ℕ) :
    MvPolynomial (Option (Fin n)) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  (MvPolynomial.aeval (R := ℝ) (ckBoundaryScalarAssignment n)).toLinearMap

@[simp]
theorem ckBoundaryScalarEval_X_none {n : ℕ} :
    ckBoundaryScalarEval n (MvPolynomial.X none) = 0 := by
  simp [ckBoundaryScalarEval, ckBoundaryScalarAssignment]

@[simp]
theorem ckBoundaryScalarEval_X_some
    {n : ℕ} (i : Fin n) :
    ckBoundaryScalarEval n (MvPolynomial.X (some i)) = MvPolynomial.X i := by
  simp [ckBoundaryScalarEval, ckBoundaryScalarAssignment]

@[simp]
theorem ckBoundaryScalarEval_mul
    {n : ℕ} (p q : MvPolynomial (Option (Fin n)) ℝ) :
    ckBoundaryScalarEval n (p * q) =
      ckBoundaryScalarEval n p * ckBoundaryScalarEval n q := by
  change MvPolynomial.aeval (ckBoundaryScalarAssignment n) (p * q) =
    MvPolynomial.aeval (ckBoundaryScalarAssignment n) p *
      MvPolynomial.aeval (ckBoundaryScalarAssignment n) q
  rw [map_mul]

/-- Renaming a spatial polynomial into CK variables and then evaluating at the
boundary returns the original polynomial. -/
@[simp]
theorem ckBoundaryScalarEval_rename_some
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ckBoundaryScalarEval n
        (MvPolynomial.rename (fun i : Fin n => some i) p) = p := by
  change MvPolynomial.aeval (ckBoundaryScalarAssignment n)
      (MvPolynomial.rename (fun i : Fin n => some i) p) = p
  rw [MvPolynomial.aeval_rename]
  change MvPolynomial.aeval (fun i : Fin n => MvPolynomial.X i) p = p
  change MvPolynomial.eval₂ MvPolynomial.C MvPolynomial.X p = p
  exact MvPolynomial.eval₂_eta p

/-- Evaluate a CK polynomial at `x₀ = 0`, retaining its spatial variables. -/
def ckBoundaryEval {n : ℕ} :
    CKPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n)
    (ckBoundaryScalarEval n)

/-- Value of CK boundary evaluation on a pure tensor.  True by `rfl`: `ckBoundaryEval` is
*defined* as `lTensor` of the scalar evaluation `ckBoundaryScalarEval`. -/
@[simp]
theorem ckBoundaryEval_tmul
    {n : ℕ} (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckBoundaryEval (CKPolynomial.tmul a p) =
      CliffordPolynomial.tmul a (ckBoundaryScalarEval n p) := by
  rfl

/-- Boundary evaluation is a left inverse to the lift of spatial boundary data. -/
@[simp]
theorem ckBoundaryEval_boundaryLift
    {n : ℕ} (f : CliffordPolynomial n) :
    ckBoundaryEval (ckBoundaryLift f) = f := by
  rcases f with f
  induction f using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, hx, hy]
  | tmul a p =>
      change ckBoundaryEval
          (ckBoundaryLift (CliffordPolynomial.tmul a p)) =
        CliffordPolynomial.tmul a p
      rw [ckBoundaryLift_tmul, ckBoundaryEval_tmul,
        ckBoundaryScalarEval_rename_some]

/-- A scalar factor whose boundary evaluation vanishes kills lifted boundary
data after boundary evaluation. -/
theorem ckBoundaryEval_scalarPolynomialMul_boundaryLift_eq_zero
    {n : ℕ} (q : MvPolynomial (Option (Fin n)) ℝ)
    (hq : ckBoundaryScalarEval n q = 0)
    (f : CliffordPolynomial n) :
    ckBoundaryEval (ckScalarPolynomialMul q (ckBoundaryLift f)) = 0 := by
  rcases f with f
  induction f using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, hx, hy, add_zero]
  | tmul a p =>
      change ckBoundaryEval
          (ckScalarPolynomialMul q
            (ckBoundaryLift (CliffordPolynomial.tmul a p))) = 0
      rw [ckBoundaryLift_tmul, ckScalarPolynomialMul_tmul,
        ckBoundaryEval_tmul, ckBoundaryScalarEval_mul, hq, zero_mul]
      simp

/-- A scalar factor whose boundary evaluation is one leaves lifted boundary
data unchanged after boundary evaluation. -/
theorem ckBoundaryEval_scalarPolynomialMul_boundaryLift_eq_self
    {n : ℕ} (q : MvPolynomial (Option (Fin n)) ℝ)
    (hq : ckBoundaryScalarEval n q = 1)
    (f : CliffordPolynomial n) :
    ckBoundaryEval (ckScalarPolynomialMul q (ckBoundaryLift f)) = f := by
  rcases f with f
  induction f using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, hx, hy]
  | tmul a p =>
      change ckBoundaryEval
          (ckScalarPolynomialMul q
            (ckBoundaryLift (CliffordPolynomial.tmul a p))) =
        CliffordPolynomial.tmul a p
      rw [ckBoundaryLift_tmul, ckScalarPolynomialMul_tmul,
        ckBoundaryEval_tmul, ckBoundaryScalarEval_mul, hq, one_mul,
        ckBoundaryScalarEval_rename_some]

@[simp]
theorem ckBoundaryScalarEval_ckSeriesScalar_zero {n : ℕ} :
    ckBoundaryScalarEval n (ckSeriesScalar (n := n) 0) = 1 := by
  simp [ckSeriesScalar, ckBoundaryScalarEval]

@[simp]
theorem ckBoundaryScalarEval_ckSeriesScalar_succ
    {n : ℕ} (j : ℕ) :
    ckBoundaryScalarEval n (ckSeriesScalar (n := n) (j + 1)) = 0 := by
  simp [ckSeriesScalar, ckBoundaryScalarEval, ckBoundaryScalarAssignment]

/-- The zeroth CK summand recovers the boundary datum. -/
@[simp]
theorem ckBoundaryEval_seriesTerm_zero
    {n : ℕ} (f : CliffordPolynomial n) :
    ckBoundaryEval (ckSeriesTerm 0 f) = f := by
  rw [ckSeriesTerm, polynomialDiracIterate_zero]
  apply ckBoundaryEval_scalarPolynomialMul_boundaryLift_eq_self
  simp

/-- Every positive-order CK summand vanishes on the boundary. -/
@[simp]
theorem ckBoundaryEval_seriesTerm_succ
    {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    ckBoundaryEval (ckSeriesTerm (j + 1) f) = 0 := by
  rw [ckSeriesTerm]
  apply ckBoundaryEval_scalarPolynomialMul_boundaryLift_eq_zero
  simp

/-- Every finite CK partial sum has the prescribed boundary value. -/
@[simp]
theorem ckBoundaryEval_partialSeries
    {n : ℕ} (N : ℕ) (f : CliffordPolynomial n) :
    ckBoundaryEval (ckPartialSeries N f) = f := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      rw [ckPartialSeries_succ, map_add, ih,
        ckBoundaryEval_seriesTerm_succ, add_zero]

end CliffordAnalysis
