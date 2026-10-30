/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Boundary
public import CliffordAnalysis.Polynomial.DiracTermination

/-!
# Finite polynomial Cauchy–Kovalevskaya extension

The polynomial CK extension is the finite partial series truncated at a
Dirac-nilpotence index.  Termination makes the construction entirely algebraic:
there is no convergence or infinite-series machinery.

The index is chosen with `Nat.find` (`polynomialDiracNilpotenceIndex`), so the truncation is the
least `N` with `D^{N+1} f = 0`. The explicit finite formula (`ckExtension_eq_sum`) and the
linear-map face of CK (`ckExtensionLinearEquiv`) are connected through uniqueness
(`ckExtension_unique`, used in `ckExtensionLinearEquiv_apply`), not definitionally; in particular
additivity (`ckExtension_add`) is recovered that way.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- The finite polynomial Cauchy–Kovalevskaya extension. -/
def ckExtension {n : ℕ} (f : CliffordPolynomial n) : CKPolynomial n :=
  ckPartialSeries (polynomialDiracNilpotenceIndex f) f

/-- Explicit finite-sum formula for the polynomial CK extension. -/
theorem ckExtension_eq_sum
    {n : ℕ} (f : CliffordPolynomial n) :
    ckExtension f =
      ∑ j ∈ Finset.range (polynomialDiracNilpotenceIndex f + 1),
        ckSeriesTerm j f := by
  exact ckPartialSeries_eq_sum (polynomialDiracNilpotenceIndex f) f

/-- The polynomial CK extension is monogenic for the full CK Dirac operator. -/
theorem ckDirac_ckExtension
    {n : ℕ} (f : CliffordPolynomial n) :
    ckDirac (ckExtension f) = 0 := by
  unfold ckExtension
  exact ckDirac_partialSeries_eq_zero_of_iterate_succ_eq_zero
    (polynomialDiracNilpotenceIndex f) f
    (polynomialDiracNilpotenceIndex_spec f)

/-- The polynomial CK extension recovers its prescribed boundary datum. -/
@[simp]
theorem ckBoundaryEval_ckExtension
    {n : ℕ} (f : CliffordPolynomial n) :
    ckBoundaryEval (ckExtension f) = f := by
  unfold ckExtension
  exact ckBoundaryEval_partialSeries (polynomialDiracNilpotenceIndex f) f

end CliffordAnalysis
