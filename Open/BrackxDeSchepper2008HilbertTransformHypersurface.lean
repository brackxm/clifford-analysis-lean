/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Literature.BrackxDeSchepper2008HilbertTransformHypersurface

/-!
# [BDeS08], the open results

The results of [BDeS08] that
`CliffordAnalysis/Literature/BrackxDeSchepper2008HilbertTransformHypersurface.lean` does not yet
prove, stated as the paper states them and proved by `sorry`: the specification of what is left.
The setting is that file's. When a result here is proved, it moves to the `Literature` file
(decision D24).

One statement: Proposition 6.3 as printed, `S(x, x) > 0` read as "`S(x, x)` is a positive real
number", for `m ≥ 4`. The Literature file proves it for `m ≤ 3` (`proposition_6_3_scalar`) and,
for every `m`, in the Clifford `*`-order (`proposition_6_3`): `S(x, x)` is even, self-conjugate,
without parts of grade `1`, `2`, `3`, with positive scalar part; what is open for `m ≥ 4` is the
vanishing of its parts of grade `4k`, `k ≥ 1`. The paper's argument (`S̄ S = |S|²` for a
parabivector `S`) fails for `m ≥ 4` (`proposition_6_3_printed`).

What is known about the open case (2026-11-17, not formalized). For `m = 4`,
`S(x, x) = a + b e₁₂₃₄`. With `P± = (1 ± e₁₂₃₄)/2`, the Hardy space splits orthogonally as
`P⁺H² ⊕ P⁻H²` (`∂` exchanges the half-spinors), and `S(x, x) = c⁺P⁺ + c⁻P⁻` with `c±` the
diagonal Szegő kernels of the two halves (in `ℍ`, the Fueter-regular and the anti-regular
functions). The statement is `c⁺ = c⁻`. No algebraic symmetry gives it: one-sided
multiplications, conjugation, the quaternionic structure and conjugation by `e₁₂₃₄` all preserve
chirality; only a reflection exchanges the halves, and `f ↦ e₁ f(ρx) e₁⁻¹` maps `(Ω, x)` to
`(ρΩ, ρx)` and `b` to `−b`. For `r(ω) = 1 + ε p(ω)` the first- and second-order variations of `b`
vanish (at most three vectors in `ℝ⁴` are fixed by a hyperplane reflection), so `b = O(ε³)`.
Numerically, the projection onto the monogenic polynomials of degree `< D`, on a ball perturbed
by a random quadratic and cubic `p` without symmetry, gives `|b|` = `7·10⁻⁸`, `1.9·10⁻⁸`,
`3.3·10⁻⁹`, `2.8·10⁻¹⁰` for `D = 4, 6, 8, 10` (`ε = 0.3`, `S(x, x) ≈ 0.066`), and for a stronger
deformation (`ε = 0.6`, `S(x, x) ≈ 0.187`) `1.4·10⁻⁶`, `1.3·10⁻⁶`, `6.6·10⁻⁷`, `2.6·10⁻⁷` for
`D = 6, 8, 10, 12`, still decreasing but not converged; on the ball the method reproduces
`1/(2π²(1 − |x|²)³)` to eight digits. Pointwise on `∂Ω`, `[S̄ S]₄` does not tend to `0`: the
cancellation is in the integral only, so a proof needs a global identity, not the printed
pointwise one. The numerics do not settle it: at the stronger deformation `|b|` is not converged.
The author judges the statement likely false for `m ≥ 4` (2026-11-23), so a refutation, a domain
with `b ≠ 0`, is as much the open task as a proof; it stays here as printed until one is found.

This module is not part of the library: it lives in the `Open` library, outside the default build
target, and nothing imports it.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis.BDeS08.Open

/-- **[BDeS08, Proposition 6.3], p. 10**, as printed, `m ≥ 4`: `S(x, x)` is a positive real number
for every `x ∈ Ω⁺`. -/
theorem proposition_6_3_positive_real {n : ℕ} (D : ClassicalAnalysis.SmoothDomain (n + 1))
    (hn : 2 ≤ n + 1) (hm : 4 ≤ n + 1) {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    ∃ r : ℝ, 0 < r ∧ hypersurfaceSzegoKernel D hn x x = algebraMap ℝ _ r := sorry
