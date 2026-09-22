/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.CK.Polynomial
import CliffordAnalysis.Polynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous CK polynomials

This file introduces total-degree homogeneous pieces for CK polynomials.  The
distinguished variable `x₀` and all spatial variables have degree one.  Boundary
lifting preserves total degree, providing the graded setting needed to show
that the finite CK extension of homogeneous boundary data is homogeneous of the
same total degree.
-/

noncomputable section

namespace CliffordAnalysis

/-- Scalar CK polynomials homogeneous of total degree `d`. -/
abbrev CKScalarHomogeneousPolynomial (n d : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Option (Fin n)) ℝ d

/-- Tensor presentation of degree-`d` Clifford-valued CK polynomials. -/
abbrev HomogeneousCKTensor (n d : ℕ) :=
  TensorProduct ℝ (EuclideanCliffordAlgebra n)
    (CKScalarHomogeneousPolynomial n d)

/-- Include a homogeneous CK tensor into the full CK polynomial space. -/
def homogeneousCKInclusion (n d : ℕ) :
    HomogeneousCKTensor n d →ₗ[EuclideanCliffordAlgebra n] CKPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n)
    (CKScalarHomogeneousPolynomial n d).subtype

/-- The degree-`d` homogeneous CK polynomial submodule. -/
def homogeneousCKSubmodule (n d : ℕ) :
    Submodule (EuclideanCliffordAlgebra n) (CKPolynomial n) :=
  LinearMap.range (homogeneousCKInclusion n d)

/-- Clifford-valued CK polynomials homogeneous of total degree `d`. -/
abbrev HomogeneousCKPolynomial (n d : ℕ) :=
  ↥(homogeneousCKSubmodule n d)

/-- Value of the homogeneous CK inclusion on a pure tensor.  True by `rfl`: the inclusion
is *defined* as `lTensor` of the submodule coercion, which only forgets the homogeneity
proof. -/
@[simp]
theorem homogeneousCKInclusion_tmul
    {n d : ℕ} (a : EuclideanCliffordAlgebra n)
    (p : CKScalarHomogeneousPolynomial n d) :
    homogeneousCKInclusion n d (a ⊗ₜ[ℝ] p) = CKPolynomial.tmul a p.1 := by
  rfl

/-- A pure CK tensor with homogeneous scalar factor lies in the homogeneous CK
piece of the same total degree. -/
theorem CKPolynomial.tmul_mem_homogeneous
    {n d : ℕ} (a : EuclideanCliffordAlgebra n)
    {p : MvPolynomial (Option (Fin n)) ℝ}
    (hp : p.IsHomogeneous d) :
    CKPolynomial.tmul a p ∈ homogeneousCKSubmodule n d := by
  refine ⟨a ⊗ₜ[ℝ]
    (⟨p, hp⟩ : CKScalarHomogeneousPolynomial n d), ?_⟩
  rfl

/-- Rename a homogeneous spatial scalar polynomial into the CK variable set. -/
def scalarHomogeneousBoundaryRename
    {n d : ℕ} :
    ScalarHomogeneousPolynomial n d →ₗ[ℝ]
      CKScalarHomogeneousPolynomial n d where
  toFun p :=
    ⟨MvPolynomial.rename (fun i : Fin n => some i) p.1,
      p.2.rename_isHomogeneous⟩
  map_add' p q := by
    ext
    simp
  map_smul' c p := by
    ext
    simp

/-- Boundary lifting on the tensor presentations of homogeneous pieces. -/
def homogeneousCKBoundaryLift
    {n d : ℕ} :
    HomogeneousCliffordTensor n d →ₗ[EuclideanCliffordAlgebra n]
      HomogeneousCKTensor n d :=
  TensorProduct.AlgebraTensorModule.lTensor
    (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n)
    (scalarHomogeneousBoundaryRename (n := n) (d := d))

/-- Boundary lifting commutes with the inclusions of homogeneous pieces. -/
theorem ckBoundaryLift_comp_homogeneousCliffordInclusion
    {n d : ℕ} :
    (ckBoundaryLift (n := n)).comp (homogeneousCliffordInclusion n d) =
      (homogeneousCKInclusion n d).comp
        (homogeneousCKBoundaryLift (n := n) (d := d)) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a p
  rfl

/-- Lifting homogeneous spatial boundary data to CK variables preserves total
degree. -/
theorem ckBoundaryLift_mem_homogeneous
    {n d : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    ckBoundaryLift f ∈ homogeneousCKSubmodule n d := by
  rcases hf with ⟨z, rfl⟩
  refine ⟨homogeneousCKBoundaryLift (n := n) (d := d) z, ?_⟩
  simpa [LinearMap.comp_apply] using congrArg
    (fun T : HomogeneousCliffordTensor n d →ₗ[EuclideanCliffordAlgebra n]
        CKPolynomial n => T z)
    (ckBoundaryLift_comp_homogeneousCliffordInclusion
      (n := n) (d := d)).symm

end CliffordAnalysis
