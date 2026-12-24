/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.PotentialTheory.BallPotentialSeries

/-!
# The comparator challenge: [BDH]

Generated from `CliffordAnalysis/Literature/BrackxEtAl1987GeneralizedInverses.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Real

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDH

/-- **[BDH, 3.2], p. 5**: the potential vanishing on `∂B` of the field `g = r e_r` is
`V = (6/π²) ∑_{k≥1} ((−1)^{k+1}/k²) sin(kπr)/(kπr)`, which converges to `(1 − r²)/2`. -/
theorem section_3_2 {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    HasSum (fun k : ℕ => 6 / π ^ 2 * ((-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ 2) *
      (sin (k * π * r) / (k * π * r))) ((1 - r ^ 2) / 2) := sorry

/-- **[BDH, 3.2], p. 5**: the series is uniformly convergent in `]0, 1]`. -/
theorem section_3_2_uniform :
    TendstoUniformlyOn (fun N r => ∑ k ∈ Finset.range N, 6 / π ^ 2 *
      ((-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ 2) * (sin (k * π * r) / (k * π * r)))
      (fun r => (1 - r ^ 2) / 2) Filter.atTop (Set.Ioc 0 1) := sorry

end CliffordAnalysis.Comparator.BDH
