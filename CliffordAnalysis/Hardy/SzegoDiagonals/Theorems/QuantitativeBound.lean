/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Symmetry.PlateauDiagonal

@[expose] public section

/-!
# Quantitative eigenvalue lower bounds for the actual two-component diagonal

The original verified Clifford quadratic-form bound is stronger than
strict positivity. Test it on 1 + I4 and 1 - I4, whose squared Clifford
norms are two. Both real eigenvalues of the two-component diagonal
are bounded below by the reciprocal of the actual boundary area.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperQuantitative

open ExistingClifford ExistingLibrary ExistingLowerBound
open ExistingPaperDiagonalForm ExistingPaperSymmetryConclusion
open ExistingPaperEqualAmplitude ExistingCauchyRegularity

/-- The same statement with the exact measure of the boundary, as
printed in the manuscript. This applies at every formal parameter. -/
theorem paperDiagonal_quantitative_lower_bound (n : ℕ) (hm : 4 ≤ n+1)
    (k : ℕ) (t : Parameters) :
    1 / (paperDomain n hm k t).surfaceMeasure.real (paperDomain n hm k t).boundary ≤
      euclideanCliffordCoordinateEquiv (n+1) (paperDiagonal n hm k t) ∅ -
        |paperGradeFour n hm k t| := by
  rw [← surface_area_eq_boundary]
  exact twoComponent_quantitative_lower_bound hm (paperDomain n hm k t)
    (paperDomain_zero_inner n hm k t) (actual_diagonal_twoComponent n hm k t)

/-- For the positive equal-amplitude family, the smaller eigenvalue
a-b is bounded below by the positive reciprocal boundary area. -/
theorem eventual_paper_eigenvalue_bound (n : ℕ) (hm : 4 ≤ n+1) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
      let t := equalAmplitude s
      let D := paperDomain n hm k t
      let a := euclideanCliffordCoordinateEquiv (n+1) (paperDiagonal n hm k t) ∅
      let b := paperGradeFour n hm k t
      0 < b ∧ 0 < 1 / D.surfaceMeasure.real D.boundary ∧
        1 / D.surfaceMeasure.real D.boundary ≤ a-b := by
  filter_upwards [eventually_positive_equalAmplitude n hm] with k hk
  filter_upwards [hk] with s hs
  dsimp only
  refine ⟨hs,?_,?_⟩
  · rw [← surface_area_eq_boundary]
    exact one_div_pos.mpr (surface_area_pos _ (kernel_dimension_bound hm)
      (paperDomain_zero_inner n hm k (equalAmplitude s)))
  · simpa only [abs_of_pos hs] using
      paperDiagonal_quantitative_lower_bound n hm k (equalAmplitude s)

end CliffordAnalysis.SzegoDiagonals.ExistingPaperQuantitative
