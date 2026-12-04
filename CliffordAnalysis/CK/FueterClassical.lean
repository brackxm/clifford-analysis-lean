/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.FueterRightBasis
public import CliffordAnalysis.CK.SymmetrizedGeneral

/-!
# The Fueter expansion in the classical Fueter polynomials

`CK/FueterExpansion.lean` and `CK/FueterRightBasis.lean` prove the Fueter expansion and the
right-module basis for `F_{1,α} = CK(x^α)`, and say in their docstrings that these are not, by
definition, the classical symmetrized products `V_α`.  `CK/SymmetrizedGeneral.lean` proves
`V_α = CK(x^α)` for every `α`.  This file only puts the two together, so that the classical
statements can be quoted verbatim:

* `ckDirac_ckFueterPolynomial`: every `V_α` is CK-monogenic;
* `ckFueter_rightExpansion_classical`, `exists_unique_ckFueter_rightExpansion_classical`: a
  degree-`d` CK-monogenic polynomial is uniquely `∑_{|α| = d} V_α a_α`, coefficients on the
  right;
* `homogeneousCKMonogenicRightBasis_apply_classical`: the `V_α` are a basis of the degree-`d`
  CK-monogenic polynomials as a right `Cl_{0,n}`-module.

Every proof is a rewrite along `ckFueterPolynomial_eq_ckFueterMonomial`; nothing new is
computed here.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open ClassicalAnalysis

/-- Every classical Fueter polynomial is CK-monogenic. -/
theorem ckDirac_ckFueterPolynomial {n : ℕ} (α : Fin n →₀ ℕ) :
    ckDirac (ckFueterPolynomial α) = 0 :=
  ckDirac_ckFueterSymmetrized (ckFueterExponentWord α)

/-- **The classical Fueter expansion.**  A degree-`d` CK-monogenic polynomial is the sum of the
classical Fueter polynomials `V_α`, `|α| = d`, with Clifford coefficients on the right. -/
theorem ckFueter_rightExpansion_classical
    {n d : ℕ} (F : ↥(homogeneousCKMonogenicSubmodule n d)) :
    F.1 = ∑ α : HomogeneousExponent n d,
      ckRightMul (ckFueterCoeff F α) (ckFueterPolynomial α.1) := by
  rw [ckFueter_rightExpansion F]
  exact Finset.sum_congr rfl fun α _ => by rw [ckFueterPolynomial_eq_ckFueterMonomial]

/-- The classical Fueter expansion, with uniqueness of the coefficients. -/
theorem exists_unique_ckFueter_rightExpansion_classical
    {n d : ℕ} (F : ↥(homogeneousCKMonogenicSubmodule n d)) :
    ∃! a : HomogeneousExponent n d → EuclideanCliffordAlgebra n,
      F.1 = ∑ α : HomogeneousExponent n d, ckRightMul (a α) (ckFueterPolynomial α.1) := by
  simp only [ckFueterPolynomial_eq_ckFueterMonomial]
  exact exists_unique_ckFueter_rightExpansion F

/-- **The classical Fueter polynomials are a right-module basis** of the degree-`d` CK-monogenic
polynomials: the vectors of `homogeneousCKMonogenicRightBasis` are the `V_α`. -/
theorem homogeneousCKMonogenicRightBasis_apply_classical
    {n d : ℕ} (α : HomogeneousExponent n d) :
    (homogeneousCKMonogenicRightBasis n d α).1 = ckFueterPolynomial α.1 := by
  rw [homogeneousCKMonogenicRightBasis_apply, ckFueterPolynomial_eq_ckFueterMonomial]

end CliffordAnalysis
