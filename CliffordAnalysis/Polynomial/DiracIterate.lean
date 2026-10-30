/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Dirac

/-!
# Iterated polynomial Dirac differentiation

Repeated application of the polynomial Dirac operator, together with the
computation rules that evaluate the low iterates on concrete data.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- Iterated spatial polynomial Dirac differentiation. -/
def polynomialDiracIterate {n : ℕ} :
    ℕ → CliffordPolynomial n → CliffordPolynomial n
  | 0, f => f
  | j + 1, f => polynomialDirac (polynomialDiracIterate j f)

/-- Defining equation of `polynomialDiracIterate` at `0`; true by `rfl`. -/
@[simp]
theorem polynomialDiracIterate_zero
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialDiracIterate 0 f = f := by
  rfl

/-- Defining equation of `polynomialDiracIterate` at a successor; true by `rfl`. -/
@[simp]
theorem polynomialDiracIterate_succ
    {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    polynomialDiracIterate (j + 1) f =
      polynomialDirac (polynomialDiracIterate j f) := by
  rfl

/-- The second iterated Dirac derivative of a coordinate polynomial vanishes. -/
theorem polynomialDiracIterate_two_coordinate
    {n : ℕ} (i : Fin n) :
    polynomialDiracIterate 2 (CliffordPolynomial.coordinate i) = 0 := by
  rw [show 2 = 1 + 1 by decide, polynomialDiracIterate_succ,
    show 1 = 0 + 1 by decide, polynomialDiracIterate_succ,
    polynomialDiracIterate_zero, polynomialDirac_coordinate,
    polynomialDirac_ofClifford]

/-- Every degree-one pure Clifford monomial has vanishing second Dirac
iterate. -/
theorem polynomialDiracIterate_two_tmul_X
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (i : Fin n) :
    polynomialDiracIterate 2
        (CliffordPolynomial.tmul a (MvPolynomial.X i)) = 0 := by
  rw [show 2 = 1 + 1 by decide, polynomialDiracIterate_succ,
    show 1 = 0 + 1 by decide, polynomialDiracIterate_succ,
    polynomialDiracIterate_zero, polynomialDirac_tmul_X,
    polynomialDirac_ofClifford]

end CliffordAnalysis
