/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.CK.Series

/-!
# Finite polynomial CK telescoping

This file packages finite CK partial sums and proves the telescoping identity for
the full CK operator.  No convergence or infinite-series machinery is involved.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- The spatial CK Dirac operator is additive. -/
theorem ckSpatialDirac_add
    {n : ℕ} (F G : CKPolynomial n) :
    ckSpatialDirac (F + G) = ckSpatialDirac F + ckSpatialDirac G := by
  simp only [ckSpatialDirac_eq_sum, map_add, smul_add,
    Finset.sum_add_distrib]

/-- The full CK operator is additive. -/
theorem ckDirac_add
    {n : ℕ} (F G : CKPolynomial n) :
    ckDirac (F + G) = ckDirac F + ckDirac G := by
  rw [ckDirac, map_add, ckSpatialDirac_add, ckDirac, ckDirac]
  abel

/-- The zeroth CK series term has zero distinguished derivative. -/
theorem ckTimeDerivative_seriesTerm_zero
    {n : ℕ} (f : CliffordPolynomial n) :
    ckTimeDerivative (ckSeriesTerm 0 f) = 0 := by
  rw [ckSeriesTerm, ckTimeDerivative_scalarPolynomialMul_boundaryLift]
  simp [ckSeriesScalar, ckScalarPolynomialMul_zero]

/-- Finite CK partial sum through order `N`. -/
def ckPartialSeries {n : ℕ} :
    ℕ → CliffordPolynomial n → CKPolynomial n
  | 0, f => ckSeriesTerm 0 f
  | N + 1, f => ckPartialSeries N f + ckSeriesTerm (N + 1) f

/-- Defining equation of `ckPartialSeries` at `0`; true by `rfl`. -/
@[simp]
theorem ckPartialSeries_zero
    {n : ℕ} (f : CliffordPolynomial n) :
    ckPartialSeries 0 f = ckSeriesTerm 0 f := by
  rfl

/-- Defining equation of `ckPartialSeries` at a successor; true by `rfl`. -/
@[simp]
theorem ckPartialSeries_succ
    {n : ℕ} (N : ℕ) (f : CliffordPolynomial n) :
    ckPartialSeries (N + 1) f =
      ckPartialSeries N f + ckSeriesTerm (N + 1) f := by
  rfl

/-- Recursive partial sums agree with the usual finite range sum. -/
theorem ckPartialSeries_eq_sum
    {n : ℕ} (N : ℕ) (f : CliffordPolynomial n) :
    ckPartialSeries N f =
      ∑ j ∈ Finset.range (N + 1), ckSeriesTerm j f := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      rw [ckPartialSeries_succ, ih]
      exact (Finset.sum_range_succ (fun j => ckSeriesTerm j f) (N + 1)).symm

/-- Applying the full CK operator to a partial sum leaves only the final
uncancelled spatial Dirac term. -/
theorem ckDirac_partialSeries
    {n : ℕ} (N : ℕ) (f : CliffordPolynomial n) :
    ckDirac (ckPartialSeries N f) =
      ckSpatialDirac (ckSeriesTerm N f) := by
  induction N with
  | zero =>
      rw [ckPartialSeries_zero, ckDirac,
        ckTimeDerivative_seriesTerm_zero, zero_add]
  | succ N ih =>
      rw [ckPartialSeries_succ, ckDirac_add, ih, ckDirac,
        ckTimeDerivative_seriesTerm_succ]
      abel

/-- A finite CK partial sum is monogenic as soon as the next iterated boundary
Dirac derivative vanishes. -/
theorem ckDirac_partialSeries_eq_zero_of_iterate_succ_eq_zero
    {n : ℕ} (N : ℕ) (f : CliffordPolynomial n)
    (h : polynomialDiracIterate (N + 1) f = 0) :
    ckDirac (ckPartialSeries N f) = 0 := by
  rw [ckDirac_partialSeries, ckSpatialDirac_seriesTerm, h]
  simp

end CliffordAnalysis
