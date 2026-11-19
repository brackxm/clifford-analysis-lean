/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.BallPotentialSeries

/-!
# [BDH]: Generalized inverses of elliptic systems of differential operators

F. Brackx, R. Delanghe and J. Van hamme, "Generalized inverses of elliptic systems of
differential operators with constant coefficients and related REDUCE programs for explicit
calculations," in *Geometry and Physics* (Winter School, Srní, 1987), *Supplemento ai Rendiconti
del Circolo Matematico di Palermo*, Serie II, 16, 21–28, 1987 (Zbl 0651.35027); read from the
typescript, 7 pp., which cites REDUCE 3.2, April 1985.

The paper's numbered results the library proves, each stated as the paper states it and proved by
one declaration of the library: the series for the potential of the uniformly charged unit ball
of §3.2, against which the REDUCE programs were checked.

Where the formal statement departs from the paper: the series is stated for `0 < r ≤ 1`, the
terms `sin(kπr)/(kπr)` being undefined at `r = 0`.  Not stated: the Theorem and Corollary of §1
(the generalized inverse of a closed densely defined operator through the spectral measure of
`ℓ*ℓ`) and §2, which need unbounded operators between Hilbert spaces and their spectral
decompositions; §3.1's eigenfunction expansion in spherical Bessel functions; §3.3's numerical
check.

Each declaration's docstring gives the page. This file is [BDH]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open Real

open ClassicalAnalysis

namespace CliffordAnalysis.BDH

/-- **[BDH, 3.2], p. 5**: the potential vanishing on `∂B` of the field `g = r e_r` is
`V = (6/π²) ∑_{k≥1} ((−1)^{k+1}/k²) sin(kπr)/(kπr)`, which converges to `(1 − r²)/2`. -/
theorem section_3_2 {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    HasSum (fun k : ℕ => 6 / π ^ 2 * ((-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ 2) *
      (sin (k * π * r) / (k * π * r))) ((1 - r ^ 2) / 2) :=
  hasSum_ballPotential hr hr1

/-- **[BDH, 3.2], p. 5**: the series is uniformly convergent in `]0, 1]`. -/
theorem section_3_2_uniform :
    TendstoUniformlyOn (fun N r => ∑ k ∈ Finset.range N, 6 / π ^ 2 *
      ((-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ 2) * (sin (k * π * r) / (k * π * r)))
      (fun r => (1 - r ^ 2) / 2) Filter.atTop (Set.Ioc 0 1) :=
  tendstoUniformlyOn_ballPotential

end CliffordAnalysis.BDH
