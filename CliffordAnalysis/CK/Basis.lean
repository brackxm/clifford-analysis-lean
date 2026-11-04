/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.LinearEquivalence
public import CliffordAnalysis.Polynomial.MonomialBasis

/-!
# Explicit polynomial CK-monogenic bases

Transporting the concrete Clifford-monomial basis of boundary polynomials,
built in `CliffordAnalysis.Polynomial.MonomialBasis`, through the linear CK
equivalence gives an explicit basis of polynomial CK-monogenic solutions.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- The explicit CK-monogenic basis obtained by extending the concrete
Clifford-monomial boundary basis. -/
def ckMonogenicMonomialBasis (n : ℕ) :
    Module.Basis (Finset (Fin n) × (Fin n →₀ ℕ)) ℝ
      (ckMonogenicSubmodule n) :=
  ckExtensionBasis (cliffordPolynomialMonomialBasis n)

/-- Each vector of the explicit CK-monogenic basis is the finite CK extension
of the corresponding Clifford-monomial boundary basis vector. -/
@[simp]
theorem ckMonogenicMonomialBasis_apply
    {n : ℕ} (s : Finset (Fin n)) (a : Fin n →₀ ℕ) :
    (ckMonogenicMonomialBasis n (s, a)).1 =
      ckExtension
        (CliffordPolynomial.tmul
          (euclideanCliffordBasis n s)
          (MvPolynomial.monomial a 1)) := by
  classical
  rw [ckMonogenicMonomialBasis, ckExtensionBasis_apply,
    cliffordPolynomialMonomialBasis_apply]

end CliffordAnalysis
