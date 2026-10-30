/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Uniqueness

/-!
# Polynomial Cauchy–Kovalevskaya equivalence

The polynomial Cauchy–Kovalevskaya theorem identifies boundary polynomials with
polynomial solutions of the CK Dirac equation.  Existence is provided by
`ckExtension`; uniqueness is provided by
`eq_ckExtension_ckBoundaryEval_of_ckDirac_eq_zero`.

This file packages those two directions as an equivalence.  It is intentionally
an ordinary equivalence at this stage: linearity of the canonical extension is
a separate structural result and is not needed for the existence/uniqueness
bijection.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- Polynomial solutions of the Cauchy–Kovalevskaya Dirac equation. -/
def CKMonogenicPolynomial (n : ℕ) :=
  {F : CKPolynomial n // ckDirac F = 0}

/-- Send boundary data to its canonical polynomial CK-monogenic extension. -/
def ckExtensionToMonogenic {n : ℕ} (f : CliffordPolynomial n) :
    CKMonogenicPolynomial n :=
  ⟨ckExtension f, ckDirac_ckExtension f⟩

/-- The underlying CK polynomial of `ckExtensionToMonogenic f` is `ckExtension f`, by
`rfl`: the construction only pairs it with the proof `ckDirac_ckExtension f`. -/
@[simp]
theorem ckExtensionToMonogenic_val
    {n : ℕ} (f : CliffordPolynomial n) :
    (ckExtensionToMonogenic f).1 = ckExtension f :=
  rfl

/-- Recover the boundary datum of a polynomial CK-monogenic solution. -/
def ckBoundaryEvalMonogenic {n : ℕ} (F : CKMonogenicPolynomial n) :
    CliffordPolynomial n :=
  ckBoundaryEval F.1

@[simp]
theorem ckBoundaryEvalMonogenic_ckExtensionToMonogenic
    {n : ℕ} (f : CliffordPolynomial n) :
    ckBoundaryEvalMonogenic (ckExtensionToMonogenic f) = f := by
  exact ckBoundaryEval_ckExtension f

@[simp]
theorem ckExtensionToMonogenic_ckBoundaryEvalMonogenic
    {n : ℕ} (F : CKMonogenicPolynomial n) :
    ckExtensionToMonogenic (ckBoundaryEvalMonogenic F) = F := by
  apply Subtype.ext
  exact (eq_ckExtension_ckBoundaryEval_of_ckDirac_eq_zero F.1 F.2).symm

/-- Polynomial Cauchy–Kovalevskaya extension is a bijection between boundary
polynomials and polynomial solutions of the CK Dirac equation. -/
def ckExtensionEquiv (n : ℕ) :
    CliffordPolynomial n ≃ CKMonogenicPolynomial n where
  toFun := ckExtensionToMonogenic
  invFun := ckBoundaryEvalMonogenic
  left_inv := ckBoundaryEvalMonogenic_ckExtensionToMonogenic
  right_inv := ckExtensionToMonogenic_ckBoundaryEvalMonogenic

/-- The CK bijection is `ckExtensionToMonogenic` on the nose, by `rfl`: it is its `toFun`
field.  The content is in the two inverse laws, which use CK uniqueness. -/
@[simp]
theorem ckExtensionEquiv_apply
    {n : ℕ} (f : CliffordPolynomial n) :
    ckExtensionEquiv n f = ckExtensionToMonogenic f :=
  rfl

/-- The inverse of the CK bijection is `ckBoundaryEvalMonogenic`, by `rfl`: it is its
`invFun` field. -/
@[simp]
theorem ckExtensionEquiv_symm_apply
    {n : ℕ} (F : CKMonogenicPolynomial n) :
    (ckExtensionEquiv n).symm F = ckBoundaryEvalMonogenic F :=
  rfl

end CliffordAnalysis
