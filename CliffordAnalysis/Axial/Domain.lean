/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Axial.FueterSceLocal
public import CliffordAnalysis.Spherical.Spin.Rotation

/-!
# The Fueter–Sce and Sommen theorems on rotation-invariant open sets

`Axial/FueterSceLocal.lean` proves the Fueter–Sce and Sommen theorems on
`axialDomain n U = {(x₀, x) : (x₀, |x|²) ∈ U}` for an open set `U` of the coefficient plane
`(x₀, s)`.  These are exactly the open sets of `ℝ^{n+1} = ℝ × ℝⁿ` invariant under the orthogonal
group acting on `x` (`exists_isOpen_axialDomain_eq_iff`, with `Ω = axialDomain n (axialProfile n Ω)`,
in `ClassicalAnalysis/Sphere/AxialDomain.lean`, split from this file on 2026-12-02, decision D26).
This file restates both theorems for such sets:

* `smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial_of_invariant`,
  `smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial_of_invariant`
  — **the Fueter–Sce theorem and Sommen's theorem on an arbitrary rotation-invariant open set**
  `Ω ⊆ ℝ^{n+1}`, `n = 2m + 1`, with the coefficients given on the open profile
  `axialProfile n Ω`.

The profile uses the first basis vector `e₁ = Pi.single 0 1`, so it needs `n ≥ 1`, stated as
`[NeZero n]` (an instance for `n = 2m + 1`).  The profile contains the points `(u, s)`, `s < 0`,
with `(u, 0) ∈ Ω`; they are invisible in `axialDomain n U`, which only reads `s = |x|² ≥ 0`, and
the Cauchy–Riemann hypotheses of the corollaries are asked there too.  For coefficients given
only on some other open `U` with `Ω ⊆ axialDomain n U`, the theorems of
`Axial/FueterSceLocal.lean` apply directly, with `SmoothCKMonogenicOnNhd.mono`.

[DDG23, Theorem 3.2, p. 8] states the Fueter–Sce theorem on the axially symmetric sets
`Ω₂ × S^{m−1} = {(x₀, x) : (x₀, |x|) ∈ Ω₂}`.

See the reference key in `references.md`.
-/

@[expose] public section

open scoped BigOperators ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### Invariance under `O(n)` and axial symmetry -/

/-! ### The profile of an axially symmetric set -/

/-! ### The Fueter–Sce and Sommen theorems on rotation-invariant open sets -/

section Corollaries

variable {a b : ℝ × ℝ → ℝ}

/-- **The Fueter–Sce theorem on a rotation-invariant open set**, for odd `n = 2m + 1`: if
`Ω ⊆ ℝ^{n+1}` is open and invariant under `x ↦ A x`, `A ∈ O(n)`, and `a`, `b` are smooth on the
profile `axialProfile n Ω` and satisfy the axial Cauchy–Riemann equations of
`axial_cauchyRiemann` there, then `Δ_{n+1}ᵐ (a(x₀, |x|²) + x b(x₀, |x|²))` is monogenic on `Ω`.
`smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial` with `U = axialProfile n Ω`. -/
theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial_of_invariant
    (m : ℕ) {Ω : Set (ℝ × EuclideanPoint (2 * m + 1))} (hΩ : IsOpen Ω)
    (hinv : OrthogonalInvariant Ω)
    (ha : ContDiffOn ℝ ∞ a (axialProfile (2 * m + 1) Ω))
    (hb : ContDiffOn ℝ ∞ b (axialProfile (2 * m + 1) Ω))
    (h₀ : ∀ q ∈ axialProfile (2 * m + 1) Ω,
      axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q ∈ axialProfile (2 * m + 1) Ω, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) a b)) Ω := by
  have h := smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial m
    (isOpen_axialProfile hΩ) ha hb h₀ h₁
  rwa [axialDomain_axialProfile (orthogonalInvariant_iff_axiallySymmetric.1 hinv)] at h

/-- **Sommen's theorem on a rotation-invariant open set** [Som00, Theorem 1, p. 900], for odd
`n = 2m + 1` and `Pₖ` homogeneous monogenic of degree `k`: if `Ω ⊆ ℝ^{n+1}` is open and
`O(n)`-invariant and `a`, `b` are smooth on `axialProfile n Ω` and satisfy the axial
Cauchy–Riemann equations there, then `Δ_{n+1}^{k+m} [(a(x₀, |x|²) + x b(x₀, |x|²)) Pₖ(x)]` is
monogenic on `Ω`. -/
theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial_of_invariant
    (m : ℕ) {k : ℕ} {Ω : Set (ℝ × EuclideanPoint (2 * m + 1))} (hΩ : IsOpen Ω)
    (hinv : OrthogonalInvariant Ω)
    (ha : ContDiffOn ℝ ∞ a (axialProfile (2 * m + 1) Ω))
    (hb : ContDiffOn ℝ ∞ b (axialProfile (2 * m + 1) Ω))
    (h₀ : ∀ q ∈ axialProfile (2 * m + 1) Ω,
      axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q ∈ axialProfile (2 * m + 1) Ω, axialTimeDeriv b q = -(2 * axialRadialDeriv a q))
    {P : CliffordPolynomial (2 * m + 1)} (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[k + m]
      (smoothAxialMul (2 * m + 1) a b (cliffordPolynomialRealize (2 * m + 1) P))) Ω := by
  have h := smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial m
    (isOpen_axialProfile hΩ) ha hb h₀ h₁ hP hmono
  rwa [axialDomain_axialProfile (orthogonalInvariant_iff_axiallySymmetric.1 hinv)] at h

end Corollaries

end CliffordAnalysis
