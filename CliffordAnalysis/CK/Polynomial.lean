/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Derivative
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Polynomial Cauchy–Kovalevskaya coordinate splitting

For the polynomial CK extension we keep the spatial Clifford algebra
`Cl_{0,n}` fixed and add one distinguished commuting scalar variable `x₀`.
Thus a CK polynomial is a Clifford-valued polynomial in variables indexed by
`Option (Fin n)`, where `none` denotes `x₀` and `some i` denotes the spatial
coordinate `xᵢ`.

This file only builds the coordinate-splitting API: the ambient polynomial
space, the lift of spatial boundary data, and the distinguished/spatial
partial derivatives. The finite CK extension itself is constructed later.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- Clifford-valued polynomials in the distinguished variable `x₀` and `n`
spatial commuting variables, still valued in the spatial Clifford algebra
`Cl_{0,n}`. -/
abbrev CKPolynomial (n : ℕ) :=
  TensorProduct ℝ (EuclideanCliffordAlgebra n)
    (MvPolynomial (Option (Fin n)) ℝ)

namespace CKPolynomial

/-- A pure tensor in the CK polynomial realization.

Reducible for the same reason as `CliffordPolynomial.tmul`: it keeps `simp` lemmas
stated with `tmul` applicable to the `⊗ₜ` goals that `TensorProduct.inductionOn`
produces. -/
@[reducible]
def tmul {n : ℕ}
    (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Option (Fin n)) ℝ) : CKPolynomial n :=
  a ⊗ₜ[ℝ] p

/-- Embed a scalar polynomial in the CK polynomial space. -/
def ofMvPolynomial {n : ℕ}
    (p : MvPolynomial (Option (Fin n)) ℝ) : CKPolynomial n :=
  tmul 1 p

/-- The distinguished scalar coordinate `x₀`. -/
def timeCoordinate {n : ℕ} : CKPolynomial n :=
  ofMvPolynomial (MvPolynomial.X none)

/-- The `i`th spatial scalar coordinate. -/
def spatialCoordinate {n : ℕ} (i : Fin n) : CKPolynomial n :=
  ofMvPolynomial (MvPolynomial.X (some i))

end CKPolynomial

/-- Rename the spatial polynomial variables into the CK variable set. -/
def ckBoundaryRename (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Option (Fin n)) ℝ :=
  (MvPolynomial.rename (fun i : Fin n => some i)).toLinearMap

/-- Lift spatial Clifford-valued polynomial boundary data to a CK polynomial
that is independent of the distinguished variable `x₀`. -/
def ckBoundaryLift {n : ℕ} :
    CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CKPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n)
    (ckBoundaryRename n)

/-- Value of the boundary lift on a pure tensor.  True by `rfl`: `ckBoundaryLift` is
*defined* as `lTensor` of the variable renaming `ckBoundaryRename`. -/
@[simp]
theorem ckBoundaryLift_tmul
    {n : ℕ} (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    ckBoundaryLift (CliffordPolynomial.tmul a p) =
      CKPolynomial.tmul a
        (MvPolynomial.rename (fun i : Fin n => some i) p) := by
  rfl

/-- Partial differentiation in any CK coordinate. -/
def ckPartialDerivative {n : ℕ} (v : Option (Fin n)) :
    CKPolynomial n →ₗ[EuclideanCliffordAlgebra n] CKPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n)
    (MvPolynomial.pderiv v).toLinearMap

/-- Partial differentiation in the distinguished variable `x₀`. -/
def ckTimeDerivative {n : ℕ} :
    CKPolynomial n →ₗ[EuclideanCliffordAlgebra n] CKPolynomial n :=
  ckPartialDerivative none

/-- Partial differentiation in the `i`th spatial variable. -/
def ckSpatialPartialDerivative {n : ℕ} (i : Fin n) :
    CKPolynomial n →ₗ[EuclideanCliffordAlgebra n] CKPolynomial n :=
  ckPartialDerivative (some i)

/-- Value of CK coordinate differentiation on a pure tensor.  True by `rfl`:
`ckPartialDerivative v` is *defined* as `lTensor` of `MvPolynomial.pderiv v`. -/
@[simp]
theorem ckPartialDerivative_tmul
    {n : ℕ} (v : Option (Fin n))
    (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckPartialDerivative v (CKPolynomial.tmul a p) =
      CKPolynomial.tmul a (MvPolynomial.pderiv v p) := by
  rfl

/-- Value of the distinguished derivative on a pure tensor; true by `rfl`, since
`ckTimeDerivative` is *defined* as `ckPartialDerivative none`. -/
@[simp]
theorem ckTimeDerivative_tmul
    {n : ℕ} (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckTimeDerivative (CKPolynomial.tmul a p) =
      CKPolynomial.tmul a (MvPolynomial.pderiv none p) := by
  rfl

/-- Value of a spatial derivative on a pure tensor; true by `rfl`, since
`ckSpatialPartialDerivative i` is *defined* as `ckPartialDerivative (some i)`. -/
@[simp]
theorem ckSpatialPartialDerivative_tmul
    {n : ℕ} (i : Fin n)
    (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckSpatialPartialDerivative i (CKPolynomial.tmul a p) =
      CKPolynomial.tmul a (MvPolynomial.pderiv (some i) p) := by
  rfl

@[simp]
theorem ckTimeDerivative_timeCoordinate {n : ℕ} :
    ckTimeDerivative (CKPolynomial.timeCoordinate (n := n)) =
      CKPolynomial.ofMvPolynomial 1 := by
  change ckTimeDerivative
      (CKPolynomial.tmul 1 (MvPolynomial.X none)) =
    CKPolynomial.tmul 1 1
  rw [ckTimeDerivative_tmul, MvPolynomial.pderiv_X_self]

@[simp]
theorem ckTimeDerivative_spatialCoordinate
    {n : ℕ} (i : Fin n) :
    ckTimeDerivative (CKPolynomial.spatialCoordinate i) = 0 := by
  change ckTimeDerivative
      (CKPolynomial.tmul 1 (MvPolynomial.X (some i))) = 0
  rw [ckTimeDerivative_tmul,
    MvPolynomial.pderiv_X_of_ne (by simp)]
  simp [CKPolynomial.tmul]

@[simp]
theorem ckSpatialPartialDerivative_timeCoordinate
    {n : ℕ} (i : Fin n) :
    ckSpatialPartialDerivative i (CKPolynomial.timeCoordinate (n := n)) = 0 := by
  change ckSpatialPartialDerivative i
      (CKPolynomial.tmul 1 (MvPolynomial.X none)) = 0
  rw [ckSpatialPartialDerivative_tmul,
    MvPolynomial.pderiv_X_of_ne (by simp)]
  simp [CKPolynomial.tmul]

@[simp]
theorem ckSpatialPartialDerivative_spatialCoordinate_self
    {n : ℕ} (i : Fin n) :
    ckSpatialPartialDerivative i (CKPolynomial.spatialCoordinate i) =
      CKPolynomial.ofMvPolynomial 1 := by
  change ckSpatialPartialDerivative i
      (CKPolynomial.tmul 1 (MvPolynomial.X (some i))) =
    CKPolynomial.tmul 1 1
  rw [ckSpatialPartialDerivative_tmul, MvPolynomial.pderiv_X_self]

/-- Spatial differentiation commutes with lifting boundary data. -/
theorem ckSpatialPartialDerivative_boundaryLift
    {n : ℕ} (i : Fin n) (f : CliffordPolynomial n) :
    ckSpatialPartialDerivative i (ckBoundaryLift f) =
      ckBoundaryLift (polynomialPartialDerivative i f) := by
  rcases f with f
  induction f using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, hx, hy]
  | tmul a p =>
      change ckSpatialPartialDerivative i
          (ckBoundaryLift (CliffordPolynomial.tmul a p)) =
        ckBoundaryLift
          (polynomialPartialDerivative i (CliffordPolynomial.tmul a p))
      rw [ckBoundaryLift_tmul, ckSpatialPartialDerivative_tmul,
        polynomialPartialDerivative_tmul, ckBoundaryLift_tmul]
      rw [MvPolynomial.pderiv_rename
        (f := fun i : Fin n => some i)
        (by
          intro j k h
          exact Option.some.inj h)
        i p]

/-- Scalar boundary polynomials contain no `x₀`, so their distinguished
partial derivative vanishes. -/
private theorem mvPolynomial_pderiv_none_rename_some
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.pderiv none
        (MvPolynomial.rename (fun i : Fin n => some i) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
      simp [hp]

/-- Lifted boundary data is independent of the distinguished variable. -/
theorem ckTimeDerivative_boundaryLift
    {n : ℕ} (f : CliffordPolynomial n) :
    ckTimeDerivative (ckBoundaryLift f) = 0 := by
  rcases f with f
  induction f using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, hx, hy, add_zero]
  | tmul a p =>
      change ckTimeDerivative
          (ckBoundaryLift (CliffordPolynomial.tmul a p)) = 0
      rw [ckBoundaryLift_tmul, ckTimeDerivative_tmul,
        mvPolynomial_pderiv_none_rename_some]
      simp [CKPolynomial.tmul]

end CliffordAnalysis
