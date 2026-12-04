/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.MultiPowerSeriesOfAnalytic

/-!
# The restriction of a monogenic function to `x₀ = 0` is analytic

[BDS84, Proposition 1], the converse direction of the Cauchy–Kowalewski theorem: for `F`
monogenic (`(∂₀ + D) F = 0`) on an open `Ω ⊆ ℝ × ℝⁿ`, `n ≥ 1`, the function `x ↦ F(0, x)` is
given near every point of `{x : (0, x) ∈ Ω}` by a convergent multiple power series
(`hasMultiPowerSeriesAt_ckRestriction`): the coordinates of `F` are analytic
(`analyticOnNhd_ckCoordinates`), so is their composition with `x ↦ (0, x)`, and an analytic
function has a multiple power series (`hasMultiPowerSeriesAt_of_analyticAt`).

The paper's own statements: `Literature/BrackxEtAl1984CauchyKowalewski.lean`.
-/

@[expose] public section

noncomputable section

open Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **[BDS84, Proposition 1]**: the restriction of a monogenic function to `x₀ = 0` is
real-analytic, as a multiple power series near every point. -/
theorem hasMultiPowerSeriesAt_ckRestriction (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) {y : EuclideanPoint n}
    (hy : ((0 : ℝ), y) ∈ Ω) : HasMultiPowerSeriesAt (fun x => F (0, x)) y := by
  apply hasMultiPowerSeriesAt_of_analyticAt
  have h := analyticOnNhd_ckCoordinates hn hΩ hF _ hy
  exact h.comp (analyticAt_const.prod analyticAt_id)

end CliffordAnalysis
