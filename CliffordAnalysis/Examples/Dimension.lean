/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.HomogeneousDimension

/-!
# Worked examples: dimension counts at small `n` and `d`

Concrete evaluations of `finrank_homogeneousCKMonogenic_closedForm` and of its
boundary-data counterpart `finrank_homogeneousCliffordPolynomial_closedForm`.

Each statement is a numeric identity about a `Module.finrank`, so it pins down
the closed formula `2 ^ n * (n + d - 1).choose d` against arithmetic that a
reader can check by hand, and it regresses the two `Nat`-subtraction edge cases
at `n = 0` and `d = 0` where `n + d - 1` truncates.

**Read the dimension formula with care.** As recorded in `docs/audit.md` (`F1`),
`2 ^ n * (n + d - 1).choose d` is *not* the classical dimension of the space of
spherical monogenics. It is the real dimension of the degree-`d` homogeneous
*boundary-data* space `HomogeneousCliffordPolynomial n d`, transported across
the CK isomorphism. The ambient dimension of the CK picture is `n + 1`, and the
values lie in `Cl_{0,n}`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

namespace Examples

/-! ### Boundary data

The two closed formulas agree because the CK extension is a linear isomorphism
onto the monogenic subspace; these examples evaluate the boundary-data side.
-/

/-- Degree-`0` boundary data in `n` spatial variables is just `Cl_{0,n}`, of real
dimension `2 ^ n`; here `n = 3`. -/
theorem finrank_homogeneousCliffordPolynomial_three_zero :
    Module.finrank ℝ (HomogeneousCliffordPolynomial 3 0) = 8 := by
  rw [finrank_homogeneousCliffordPolynomial_closedForm]
  decide

/-- Degree-`1` boundary data in `3` spatial variables: `2 ^ 3 * 3 = 24`. -/
theorem finrank_homogeneousCliffordPolynomial_three_one :
    Module.finrank ℝ (HomogeneousCliffordPolynomial 3 1) = 24 := by
  rw [finrank_homogeneousCliffordPolynomial_closedForm]
  decide

/-! ### CK-monogenic polynomials -/

/-- `n = 1`, `d = 1`: the two-dimensional space spanned by the Fueter variable
`x₁ - x₀ e₁` and `e₁ x₁ - x₀ e₁ e₁ = e₁ x₁ + x₀`. -/
theorem finrank_homogeneousCKMonogenic_one_one :
    Module.finrank ℝ ↥(homogeneousCKMonogenicSubmodule 1 1) = 2 := by
  rw [finrank_homogeneousCKMonogenic_closedForm]
  decide

/-- `n = 2`, `d = 1`: `2 ^ 2 * C(2, 1) = 8`. -/
theorem finrank_homogeneousCKMonogenic_two_one :
    Module.finrank ℝ ↥(homogeneousCKMonogenicSubmodule 2 1) = 8 := by
  rw [finrank_homogeneousCKMonogenic_closedForm]
  decide

/-- `n = 2`, `d = 2`: `2 ^ 2 * C(3, 2) = 12`. -/
theorem finrank_homogeneousCKMonogenic_two_two :
    Module.finrank ℝ ↥(homogeneousCKMonogenicSubmodule 2 2) = 12 := by
  rw [finrank_homogeneousCKMonogenic_closedForm]
  decide

/-- `n = 3`, `d = 2`: `2 ^ 3 * C(4, 2) = 48`. -/
theorem finrank_homogeneousCKMonogenic_three_two :
    Module.finrank ℝ ↥(homogeneousCKMonogenicSubmodule 3 2) = 48 := by
  rw [finrank_homogeneousCKMonogenic_closedForm]
  decide

/-- `n = 4`, `d = 3`: `2 ^ 4 * C(6, 3) = 320`. -/
theorem finrank_homogeneousCKMonogenic_four_three :
    Module.finrank ℝ ↥(homogeneousCKMonogenicSubmodule 4 3) = 320 := by
  rw [finrank_homogeneousCKMonogenic_closedForm]
  decide

/-! ### Edge cases of the `Nat`-subtraction in `n + d - 1`

The closed form is stated with truncated subtraction, so the reader should see
what it returns at the two boundaries. -/

/-- Constants: at `d = 0` the formula collapses to `2 ^ n`, the dimension of
`Cl_{0,n}` itself. -/
theorem finrank_homogeneousCKMonogenic_degree_zero :
    Module.finrank ℝ ↥(homogeneousCKMonogenicSubmodule 3 0) = 8 := by
  rw [finrank_homogeneousCKMonogenic_closedForm]
  decide

/-- At `n = 0` there are no spatial variables, and only the constants survive:
the formula gives `2 ^ 0 * C(d - 1, d) = 0` for every `d > 0`. This is the one
place where the truncated `n + d - 1` is load-bearing. -/
theorem finrank_homogeneousCKMonogenic_zero_dim_positive_degree :
    Module.finrank ℝ ↥(homogeneousCKMonogenicSubmodule 0 2) = 0 := by
  rw [finrank_homogeneousCKMonogenic_closedForm]
  decide

/-- At `n = 0` and `d = 0` the truncated subtraction gives `C(0, 0) = 1`, and the
space is the one-dimensional `Cl_{0,0} = ℝ`. -/
theorem finrank_homogeneousCKMonogenic_zero_zero :
    Module.finrank ℝ ↥(homogeneousCKMonogenicSubmodule 0 0) = 1 := by
  rw [finrank_homogeneousCKMonogenic_closedForm]
  decide

/-- The counts of monogenic polynomials and of their boundary data agree, as the
CK isomorphism demands. -/
theorem finrank_ck_eq_finrank_boundary_three_two :
    Module.finrank ℝ ↥(homogeneousCKMonogenicSubmodule 3 2) =
      Module.finrank ℝ (HomogeneousCliffordPolynomial 3 2) := by
  rw [finrank_homogeneousCKMonogenic_closedForm,
    finrank_homogeneousCliffordPolynomial_closedForm]

end Examples

end CliffordAnalysis
