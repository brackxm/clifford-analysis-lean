/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.HomogeneousEquivalence
public import CliffordAnalysis.CK.RightModule

/-!
# The Cauchy–Kovalevskaya correspondence as a right-module isomorphism

The central equivalence of the CK layer — boundary data on `ℝⁿ` against CK-monogenic
polynomials on `ℝ^{n+1}` — is stated in `CK.LinearEquivalence` and `CK.HomogeneousEquivalence`
as an equivalence of **real** vector spaces.  Classically it is an isomorphism of **right**
Clifford modules, and that is the form in which it is used: a Fueter expansion reads off the
boundary Taylor coefficients as Clifford numbers multiplying on the right.

This file upgrades both equivalences.  Nothing about the underlying maps changes; the content
is that they are `Cl_{0,n}ᵐᵒᵖ`-linear, which is `ckExtension_ckRightMul` and
`ckBoundaryEval_ckRightMul` from `CK.RightModule`.

## Why the *left* action would not do

`ckExtension` is **not** left Clifford-linear: the CK series applies iterated spatial Dirac
operators to the boundary datum, and `D` multiplies by the generators on the left, so
`D (a f) ≠ a (D f)` in general.  The right action is the one that commutes, which is exactly
why the classical statements put the Clifford coefficients on the right.  The real-linear
equivalences already in the library are therefore the largest *symmetric* statement available,
and these are the largest statement, full stop.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-! ## The global correspondence -/

/-- Boundary evaluation on CK-monogenic polynomials, as a map of right Clifford modules. -/
def ckBoundaryEvalRightLinearMap (n : ℕ) :
    ↥(ckMonogenicRightSubmodule n) →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ]
      CliffordPolynomial n where
  toFun F := ckBoundaryEval F.1
  map_add' F G := by
    exact ((ckBoundaryEval (n := n)).restrictScalars ℝ).map_add F.1 G.1
  map_smul' a F := ckBoundaryEval_ckRightMul a.unop F.1

/-- Value of the right-linear boundary evaluation; true by `rfl`, since bundling attaches only the
linearity proofs. -/
@[simp]
theorem ckBoundaryEvalRightLinearMap_apply
    {n : ℕ} (F : ↥(ckMonogenicRightSubmodule n)) :
    ckBoundaryEvalRightLinearMap n F = ckBoundaryEval F.1 :=
  rfl

/-- Boundary evaluation is injective on CK-monogenic polynomials; the proof is the real-linear one,
since the underlying function is the same. -/
theorem ckBoundaryEvalRightLinearMap_injective (n : ℕ) :
    Function.Injective (ckBoundaryEvalRightLinearMap n) := by
  intro F G hboundary
  refine Subtype.ext (eq_of_ckDirac_eq_zero_of_ckBoundaryEval_eq ?_ ?_ hboundary)
  · exact mem_ckMonogenicSubmodule.mp F.2
  · exact mem_ckMonogenicSubmodule.mp G.2

/-- Boundary evaluation is surjective from CK-monogenic polynomials, with the CK extension as the
section. -/
theorem ckBoundaryEvalRightLinearMap_surjective (n : ℕ) :
    Function.Surjective (ckBoundaryEvalRightLinearMap n) := by
  intro f
  exact ⟨⟨ckExtension f, mem_ckMonogenicSubmodule.mpr (ckDirac_ckExtension f)⟩,
    ckBoundaryEval_ckExtension f⟩

/-- **The CK correspondence is an isomorphism of right Clifford modules**: boundary evaluation
identifies the CK-monogenic polynomials with arbitrary boundary data, compatibly with
multiplication by Clifford constants on the right. -/
def ckBoundaryRightLinearEquiv (n : ℕ) :
    ↥(ckMonogenicRightSubmodule n) ≃ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ]
      CliffordPolynomial n :=
  LinearEquiv.ofBijective (ckBoundaryEvalRightLinearMap n)
    ⟨ckBoundaryEvalRightLinearMap_injective n, ckBoundaryEvalRightLinearMap_surjective n⟩

/-- The right-module boundary equivalence has boundary evaluation as its value, by `rfl`:
`LinearEquiv.ofBijective` changes no value. -/
@[simp]
theorem ckBoundaryRightLinearEquiv_apply
    {n : ℕ} (F : ↥(ckMonogenicRightSubmodule n)) :
    ckBoundaryRightLinearEquiv n F = ckBoundaryEval F.1 :=
  rfl

/-- The CK extension direction of the right-module isomorphism. -/
def ckExtensionRightLinearEquiv (n : ℕ) :
    CliffordPolynomial n ≃ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ]
      ↥(ckMonogenicRightSubmodule n) :=
  (ckBoundaryRightLinearEquiv n).symm

/-- The inverse of the right-module equivalence is the CK extension, by CK uniqueness. -/
@[simp]
theorem ckExtensionRightLinearEquiv_apply
    {n : ℕ} (f : CliffordPolynomial n) :
    (ckExtensionRightLinearEquiv n f).1 = ckExtension f := by
  refine ckExtension_unique f (ckExtensionRightLinearEquiv n f).1
    (mem_ckMonogenicSubmodule.mp (ckExtensionRightLinearEquiv n f).2) ?_
  exact (ckBoundaryRightLinearEquiv n).apply_symm_apply f

/-! ## The degreewise correspondence -/

/-- Degree-`d` CK extension as a map of right Clifford modules. -/
def homogeneousCKExtensionRightLinearMap (n d : ℕ) :
    ↥(homogeneousCliffordRightSubmodule n d) →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ]
      ↥(homogeneousCKMonogenicRightSubmodule n d) where
  toFun f :=
    ⟨ckExtension f.1,
      (mem_homogeneousCKMonogenicSubmodule (n := n) (d := d) _).2
        ⟨ckExtension_mem_homogeneous f.2, ckDirac_ckExtension f.1⟩⟩
  map_add' f g := Subtype.ext (ckExtension_add f.1 g.1)
  map_smul' a f := Subtype.ext (ckExtension_ckRightMul a.unop f.1)

/-- Value of the degreewise right-linear CK extension; true by `rfl`, since bundling attaches only
the degree and linearity proofs. -/
@[simp]
theorem homogeneousCKExtensionRightLinearMap_apply
    {n d : ℕ} (f : ↥(homogeneousCliffordRightSubmodule n d)) :
    (homogeneousCKExtensionRightLinearMap n d f).1 = ckExtension f.1 :=
  rfl

/-- Degree-`d` boundary evaluation as a map of right Clifford modules. -/
def homogeneousCKBoundaryEvalRightLinearMap (n d : ℕ) :
    ↥(homogeneousCKMonogenicRightSubmodule n d) →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ]
      ↥(homogeneousCliffordRightSubmodule n d) where
  toFun F :=
    ⟨ckBoundaryEval F.1,
      ckBoundaryEval_mem_homogeneous
        ((mem_homogeneousCKMonogenicSubmodule F.1).mp F.2).1⟩
  map_add' F G :=
    Subtype.ext (((ckBoundaryEval (n := n)).restrictScalars ℝ).map_add F.1 G.1)
  map_smul' a F := Subtype.ext (ckBoundaryEval_ckRightMul a.unop F.1)

/-- Value of the degreewise right-linear boundary evaluation; true by `rfl`, for the same reason. -/
@[simp]
theorem homogeneousCKBoundaryEvalRightLinearMap_apply
    {n d : ℕ} (F : ↥(homogeneousCKMonogenicRightSubmodule n d)) :
    (homogeneousCKBoundaryEvalRightLinearMap n d F).1 = ckBoundaryEval F.1 :=
  rfl

/-- **The degreewise CK correspondence is an isomorphism of right Clifford modules.**  In
degree `d` the boundary polynomials and the CK-monogenic polynomials are the same right
`Cl_{0,n}`-module, which is the sense in which "the CK extension transports a basis" should be
read: the transported basis is a basis for the right action, not merely for the real one. -/
def homogeneousCKExtensionRightLinearEquiv (n d : ℕ) :
    ↥(homogeneousCliffordRightSubmodule n d) ≃ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ]
      ↥(homogeneousCKMonogenicRightSubmodule n d) where
  toFun := homogeneousCKExtensionRightLinearMap n d
  invFun := homogeneousCKBoundaryEvalRightLinearMap n d
  left_inv f := Subtype.ext (ckBoundaryEval_ckExtension f.1)
  right_inv F := by
    refine Subtype.ext ?_
    change ckExtension (ckBoundaryEval F.1) = F.1
    exact (eq_ckExtension_ckBoundaryEval_of_ckDirac_eq_zero F.1
      ((mem_homogeneousCKMonogenicSubmodule F.1).mp F.2).2).symm
  map_add' := (homogeneousCKExtensionRightLinearMap n d).map_add
  map_smul' := (homogeneousCKExtensionRightLinearMap n d).map_smul

/-- The degreewise right-module equivalence has the CK extension as its value, by `rfl`. -/
@[simp]
theorem homogeneousCKExtensionRightLinearEquiv_apply
    {n d : ℕ} (f : ↥(homogeneousCliffordRightSubmodule n d)) :
    (homogeneousCKExtensionRightLinearEquiv n d f).1 = ckExtension f.1 :=
  rfl

/-- Its inverse has boundary evaluation as its value, by `rfl`. -/
@[simp]
theorem homogeneousCKExtensionRightLinearEquiv_symm_apply
    {n d : ℕ} (F : ↥(homogeneousCKMonogenicRightSubmodule n d)) :
    ((homogeneousCKExtensionRightLinearEquiv n d).symm F).1 = ckBoundaryEval F.1 :=
  rfl

end CliffordAnalysis
