/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Axial.FueterSceLocal
public import CliffordAnalysis.Spherical.Spin.Rotation

/-!
# Rotation-invariant open sets are the axially symmetric ones

`Axial/FueterSceLocal.lean` proves the Fueter–Sce and Sommen theorems on
`axialDomain n U = {(x₀, x) : (x₀, |x|²) ∈ U}` for an open set `U` of the coefficient plane
`(x₀, s)`.  This file shows that these are exactly the open sets of `ℝ^{n+1} = ℝ × ℝⁿ` invariant
under the orthogonal group acting on `x`, and restates both theorems for such sets.

## Main results

* `orthogonalInvariant_iff_axiallySymmetric` — a set `Ω ⊆ ℝ × ℝⁿ` is invariant under
  `(x₀, x) ↦ (x₀, A x)` for every `A ∈ O(n)` (`OrthogonalInvariant`) iff membership of `(x₀, x)`
  depends only on `x₀` and `|x|` (`AxiallySymmetric`).  The nontrivial direction is that `O(n)`
  acts transitively on each sphere `|x| = r`: for `|x| = |y|`, `x ≠ y`, the reflection in
  `(x − y)^⊥` maps `x` to `y` (`exists_orthogonal_linearSubstMap_eq`).  Every `n`, `n = 0`
  included.
* `axialDomain_axialProfile` — for `n ≥ 1` and `Ω` axially symmetric,
  `Ω = axialDomain n (axialProfile n Ω)` with the profile
  `axialProfile n Ω = {(u, s) : (u, √s e₁) ∈ Ω}` (`Real.sqrt` is `0` on `s ≤ 0`), which is open
  when `Ω` is: it is the preimage of `Ω` under the continuous map `(u, s) ↦ (u, √s e₁)`
  (`isOpen_axialProfile`).
* `exists_isOpen_axialDomain_eq_iff` — **the open sets `axialDomain n U`, `U` open, are exactly
  the open `O(n)`-invariant sets**, for every `n`.  At `n = 0` the space `ℝ⁰` is a point, `e₁`
  does not exist, every set is invariant, and `Ω = axialDomain 0 {(u, s) : (u, 0) ∈ Ω}`
  (`axialDomain_zero`).
* `smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial_of_invariant`,
  `smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial_of_invariant`
  — **the Fueter–Sce theorem and Sommen's theorem on an arbitrary rotation-invariant open set**
  `Ω ⊆ ℝ^{n+1}`, `n = 2m + 1`, with the coefficients given on the open profile
  `axialProfile n Ω`.

## Conventions

`O(n)` is mathlib's `Matrix.orthogonalGroup (Fin n) ℝ`, acting on `EuclideanPoint n` in the
library's convention `x ↦ linearSubstMap (orthogonalMatrix A) x` of `Spherical/Spin/Rotation.lean`.
The profile uses the first basis vector `e₁ = Pi.single 0 1`, so it needs `n ≥ 1`, stated as
`[NeZero n]` (an instance for `n = 2m + 1`).  The profile contains the points `(u, s)`, `s < 0`,
with `(u, 0) ∈ Ω`; they are invisible in `axialDomain n U`, which only reads `s = |x|² ≥ 0`, and
the Cauchy–Riemann hypotheses of the corollaries are asked there too.  For coefficients given
only on some other open `U` with `Ω ⊆ axialDomain n U`, the theorems of
`Axial/FueterSceLocal.lean` apply directly, with `SmoothCKMonogenicOnNhd.mono`.

## References

[DDG23, Theorem 3.2, p. 8] states the Fueter–Sce theorem on the axially symmetric sets
`Ω₂ × S^{m−1} = {(x₀, x) : (x₀, |x|) ∈ Ω₂}`; this file shows that the open ones are exactly the
open sets invariant under the orthogonal group of the `x`-variables, which is not in the source.

See the reference key in `references.md`.
-/

@[expose] public section

open scoped BigOperators ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### Invariance under `O(n)` and axial symmetry -/

/-- **Invariance under the orthogonal group of `x`**: `(x₀, x) ∈ Ω` implies `(x₀, A x) ∈ Ω` for
every `A ∈ O(n)`. -/
def OrthogonalInvariant (Ω : Set (ℝ × EuclideanPoint n)) : Prop :=
  ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, ∀ p ∈ Ω,
    (p.1, linearSubstMap (orthogonalMatrix A) p.2) ∈ Ω

/-- **Axial symmetry**: whether `(x₀, x) ∈ Ω` depends only on `x₀` and `|x|`. -/
def AxiallySymmetric (Ω : Set (ℝ × EuclideanPoint n)) : Prop :=
  ∀ (u : ℝ) (x y : EuclideanPoint n), euclideanSqNorm x = euclideanSqNorm y → (u, x) ∈ Ω →
    (u, y) ∈ Ω

/-- **`O(n)` is transitive on the spheres `|x| = r`**: for `|x|² = |y|²` some `A ∈ O(n)` maps
`x` to `y`; for `x ≠ y`, the reflection in `(x − y)^⊥`. -/
theorem exists_orthogonal_linearSubstMap_eq {x y : EuclideanPoint n}
    (hxy : euclideanSqNorm x = euclideanSqNorm y) :
    ∃ A : Matrix.orthogonalGroup (Fin n) ℝ, linearSubstMap (orthogonalMatrix A) x = y := by
  obtain ⟨A, hA, -⟩ := exists_reflection_linearSubstMap_eq (n := n) hxy
  exact ⟨A, hA⟩

/-- `O(n)` preserves `|x|²`. -/
theorem euclideanSqNorm_linearSubstMap_orthogonalMatrix (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanPoint n) :
    euclideanSqNorm (linearSubstMap (orthogonalMatrix A) x) = euclideanSqNorm x :=
  euclideanNormSq_linearSubstMap A x

/-- **Invariance under `O(n)` is axial symmetry**, for every `n`: `O(n)` preserves `|x|` and is
transitive on each sphere (`exists_orthogonal_linearSubstMap_eq`). -/
theorem orthogonalInvariant_iff_axiallySymmetric {Ω : Set (ℝ × EuclideanPoint n)} :
    OrthogonalInvariant Ω ↔ AxiallySymmetric Ω := by
  constructor
  · intro h u x y hxy hx
    obtain ⟨A, hA⟩ := exists_orthogonal_linearSubstMap_eq hxy
    simpa [hA] using h A (u, x) hx
  · intro h A p hp
    exact h p.1 p.2 _ (euclideanSqNorm_linearSubstMap_orthogonalMatrix A p.2).symm hp

/-- `axialDomain n U` is axially symmetric, for every `U`. -/
theorem axiallySymmetric_axialDomain (U : Set (ℝ × ℝ)) : AxiallySymmetric (axialDomain n U) :=
  fun u x y hxy hx => by
    rw [mem_axialDomain] at hx ⊢
    rwa [← hxy]

/-- **`axialDomain n U` is invariant under `O(n)`**, for every `U`. -/
theorem orthogonalInvariant_axialDomain (U : Set (ℝ × ℝ)) :
    OrthogonalInvariant (axialDomain n U) :=
  orthogonalInvariant_iff_axiallySymmetric.2 (axiallySymmetric_axialDomain U)

/-! ### The profile of an axially symmetric set -/

/-- The point `√s e₁` of `ℝⁿ`, `n ≥ 1`; `Real.sqrt s = 0` for `s ≤ 0`. -/
noncomputable def axialProfilePoint (n : ℕ) [NeZero n] (s : ℝ) : EuclideanPoint n :=
  Real.sqrt s • Pi.single 0 1

theorem euclideanSqNorm_axialProfilePoint [NeZero n] {s : ℝ} (hs : 0 ≤ s) :
    euclideanSqNorm (axialProfilePoint n s) = s := by
  have h : euclideanSqNorm (axialProfilePoint n s) = Real.sqrt s ^ 2 := by
    simp only [euclideanSqNorm, euclideanNormSq, axialProfilePoint, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_pow, zero_pow two_ne_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  rw [h, Real.sq_sqrt hs]

theorem continuous_axialProfilePoint [NeZero n] : Continuous (axialProfilePoint n) :=
  Real.continuous_sqrt.smul continuous_const

/-- **The profile of `Ω ⊆ ℝ × ℝⁿ`** in the coefficient plane, `n ≥ 1`:
`{(u, s) : (u, √s e₁) ∈ Ω}`. -/
def axialProfile (n : ℕ) [NeZero n] (Ω : Set (ℝ × EuclideanPoint n)) : Set (ℝ × ℝ) :=
  {q | (q.1, axialProfilePoint n q.2) ∈ Ω}

theorem mem_axialProfile [NeZero n] {Ω : Set (ℝ × EuclideanPoint n)} {q : ℝ × ℝ} :
    q ∈ axialProfile n Ω ↔ (q.1, axialProfilePoint n q.2) ∈ Ω :=
  Iff.rfl

/-- **The profile of an open set is open**: it is the preimage under the continuous map
`(u, s) ↦ (u, √s e₁)`. -/
theorem isOpen_axialProfile [NeZero n] {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) :
    IsOpen (axialProfile n Ω) :=
  hΩ.preimage (continuous_fst.prodMk (continuous_axialProfilePoint.comp continuous_snd))

/-- **An axially symmetric set is the axial domain over its profile**, `n ≥ 1`:
`Ω = axialDomain n (axialProfile n Ω)`. -/
theorem axialDomain_axialProfile [NeZero n] {Ω : Set (ℝ × EuclideanPoint n)}
    (h : AxiallySymmetric Ω) : axialDomain n (axialProfile n Ω) = Ω := by
  ext p
  rw [mem_axialDomain, mem_axialProfile]
  have hp := euclideanSqNorm_axialProfilePoint (n := n) (euclideanSqNorm_nonneg p.2)
  exact ⟨fun hq => h p.1 _ _ hp hq, fun hq => h p.1 _ _ hp.symm hq⟩

/-- The profile of `axialDomain n U` is `U` on the closed half-plane `s ≥ 0`. -/
theorem mem_axialProfile_axialDomain [NeZero n] {U : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : 0 ≤ q.2) :
    q ∈ axialProfile n (axialDomain n U) ↔ q ∈ U := by
  rw [mem_axialProfile, mem_axialDomain, euclideanSqNorm_axialProfilePoint hq]

/-- **`n = 0`**: `ℝ⁰` is a point, `e₁` does not exist and the profile is not defined; still every
`Ω ⊆ ℝ × ℝ⁰` is `axialDomain 0 {(u, s) : (u, 0) ∈ Ω}`, over a set that is open when `Ω` is. -/
theorem axialDomain_zero (Ω : Set (ℝ × EuclideanPoint 0)) :
    axialDomain 0 {q | (q.1, (0 : EuclideanPoint 0)) ∈ Ω} = Ω := by
  ext p
  rw [mem_axialDomain, Set.mem_ofPred_eq, Subsingleton.elim (0 : EuclideanPoint 0) p.2]

theorem isOpen_axialDomain_zero_profile {Ω : Set (ℝ × EuclideanPoint 0)} (hΩ : IsOpen Ω) :
    IsOpen {q : ℝ × ℝ | (q.1, (0 : EuclideanPoint 0)) ∈ Ω} :=
  hΩ.preimage (continuous_fst.prodMk continuous_const)

/-- **The open sets `axialDomain n U`, `U` open, are exactly the open `O(n)`-invariant sets of
`ℝ × ℝⁿ`**, for every `n`. -/
theorem exists_isOpen_axialDomain_eq_iff {Ω : Set (ℝ × EuclideanPoint n)} :
    (∃ U : Set (ℝ × ℝ), IsOpen U ∧ axialDomain n U = Ω) ↔ IsOpen Ω ∧ OrthogonalInvariant Ω := by
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact ⟨isOpen_axialDomain hU, orthogonalInvariant_axialDomain U⟩
  · rintro ⟨hΩ, hinv⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨_, isOpen_axialDomain_zero_profile hΩ, axialDomain_zero Ω⟩
    · have : NeZero n := ⟨hn.ne'⟩
      exact ⟨axialProfile n Ω, isOpen_axialProfile hΩ,
        axialDomain_axialProfile (orthogonalInvariant_iff_axiallySymmetric.1 hinv)⟩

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
