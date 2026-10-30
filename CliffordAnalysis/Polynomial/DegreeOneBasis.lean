/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.HomogeneousBasis
public import Mathlib.LinearAlgebra.Basis.Submodule

/-!
# Explicit degree-one bases of Clifford-valued polynomials

The degree-one scalar homogeneous polynomials have the coordinate basis `xᵢ`,
which is smaller and more usable than the general monomial basis specialized to
`d = 1`.  Tensoring with the canonical Clifford basis gives the degree-one
homogeneous Clifford boundary basis `e_S xᵢ`.

Nothing here mentions the Cauchy–Kovalevskaya extension.  The CK layer
transports this basis to the degree-one Fueter basis in
`CliffordAnalysis.CK.FueterBasis`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- The coordinate basis of scalar homogeneous polynomials of degree one. -/
noncomputable def scalarHomogeneousLinearBasis (n : ℕ) :
    Module.Basis (Fin n) ℝ (ScalarHomogeneousPolynomial n 1) :=
  (Module.Basis.span (MvPolynomial.linearIndependent_X (Fin n) ℝ)).map
    (LinearEquiv.ofEq _ _
      (MvPolynomial.homogeneousSubmodule_one_eq_span_X
        (σ := Fin n) (R := ℝ)).symm)

/-- A degree-one scalar basis vector is the corresponding coordinate. -/
@[simp]
theorem scalarHomogeneousLinearBasis_apply
    {n : ℕ} (i : Fin n) :
    (scalarHomogeneousLinearBasis n i).1 = MvPolynomial.X i := by
  simp [scalarHomogeneousLinearBasis, Module.Basis.span_apply]

/-- The degree-one Clifford-coordinate tensor basis. -/
noncomputable def degreeOneCliffordTensorBasis (n : ℕ) :
    Module.Basis (Finset (Fin n) × Fin n) ℝ
      (HomogeneousCliffordTensor n 1) :=
  (euclideanCliffordBasis n).tensorProduct
    (scalarHomogeneousLinearBasis n)

/-- A degree-one tensor basis vector is `e_S ⊗ xᵢ`. -/
@[simp]
theorem degreeOneCliffordTensorBasis_apply
    {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    degreeOneCliffordTensorBasis n (s, i) =
      (euclideanCliffordBasis n s) ⊗ₜ[ℝ]
        (⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℝ i⟩ :
          ScalarHomogeneousPolynomial n 1) := by
  rw [degreeOneCliffordTensorBasis, Module.Basis.tensorProduct_apply]
  congr 1
  apply Subtype.ext
  exact scalarHomogeneousLinearBasis_apply i

/-- Explicit degree-one homogeneous Clifford boundary basis. -/
noncomputable def degreeOneCliffordBasis (n : ℕ) :
    Module.Basis (Finset (Fin n) × Fin n) ℝ
      (HomogeneousCliffordPolynomial n 1) :=
  (degreeOneCliffordTensorBasis n).map
    (homogeneousCliffordTensorRealEquiv n 1)

/-- A degree-one homogeneous Clifford basis vector is `e_S xᵢ`. -/
@[simp]
theorem degreeOneCliffordBasis_apply
    {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    (degreeOneCliffordBasis n (s, i)).1 =
      CliffordPolynomial.tmul
        (euclideanCliffordBasis n s) (MvPolynomial.X i) := by
  rw [degreeOneCliffordBasis, Module.Basis.map_apply]
  change homogeneousCliffordInclusion n 1
      (degreeOneCliffordTensorBasis n (s, i)) = _
  rw [degreeOneCliffordTensorBasis_apply,
    homogeneousCliffordInclusion_tmul]

end CliffordAnalysis
