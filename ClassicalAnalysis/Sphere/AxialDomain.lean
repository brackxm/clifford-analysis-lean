/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module
public import ClassicalAnalysis.SphericalHarmonics.Rotation

/-!
# Axial domains, and the rotation-invariant open sets

The axial domain `axialDomain n U = {(x₀, x) : (x₀, |x|²) ∈ U}` of a set `U` of the coefficient
plane `(x₀, s)`, open when `U` is (`isOpen_axialDomain`), and the theorem that these are exactly
the open sets of `ℝ^{n+1} = ℝ × ℝⁿ` invariant under the orthogonal group acting on `x`.

## Main results

* `orthogonalInvariant_iff_axiallySymmetric` — a set `Ω ⊆ ℝ × ℝⁿ` is invariant under
  `(x₀, x) ↦ (x₀, A x)` for every `A ∈ O(n)` (`OrthogonalInvariant`) iff membership of `(x₀, x)`
  depends only on `x₀` and `|x|` (`AxiallySymmetric`).  The nontrivial direction is that `O(n)`
  acts transitively on each sphere `|x| = r`: for `|x| = |y|`, `x ≠ y`, the reflection in
  `(x − y)^⊥` maps `x` to `y` (`exists_orthogonal_linearSubstMap_eq`).  Every `n`, `n = 0`
  included.
* `axialDomain_axialProfile` — for `n ≥ 1` and `Ω` axially symmetric,
  `Ω = axialDomain n (axialProfile n Ω)` with the profile
  `axialProfile n Ω = {(u, s) : (u, √s e₁) ∈ Ω}`, which is open when `Ω` is (`isOpen_axialProfile`).
* `exists_isOpen_axialDomain_eq_iff` — **the open sets `axialDomain n U`, `U` open, are exactly
  the open `O(n)`-invariant sets**, for every `n` (at `n = 0`, `axialDomain_zero`).

[DDG23, Theorem 3.2, p. 8] states the Fueter–Sce theorem on the axially symmetric sets
`Ω₂ × S^{m−1} = {(x₀, x) : (x₀, |x|) ∈ Ω₂}`; that the open ones are exactly the open sets invariant
under the orthogonal group of the `x`-variables is not in the source.  Split out of
`CliffordAnalysis/Axial/FueterSceLocal.lean` and `Axial/Domain.lean` on 2026-12-02 (decision D26),
where the Fueter–Sce and Sommen theorems on these sets stay.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff Topology

namespace ClassicalAnalysis

variable {n : ℕ}

/-- **The axially symmetric set over `U`**: the points `(x₀, x)` of `ℝ^{n+1}` with
`(x₀, |x|²) ∈ U`, for `U` a set of the coefficient plane `(x₀, s)`. -/
def axialDomain (n : ℕ) (U : Set (ℝ × ℝ)) : Set (ℝ × EuclideanPoint n) :=
  {p | (p.1, euclideanNormSq p.2) ∈ U}

theorem mem_axialDomain {U : Set (ℝ × ℝ)} {p : ℝ × EuclideanPoint n} :
    p ∈ axialDomain n U ↔ (p.1, euclideanNormSq p.2) ∈ U :=
  Iff.rfl

@[simp]
theorem axialDomain_univ : axialDomain n Set.univ = Set.univ :=
  rfl

/-- The map `(x₀, x) ↦ (x₀, |x|²)` to the coefficient plane is smooth. -/
theorem contDiff_axialPoint :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanPoint n => (p.1, euclideanNormSq p.2)) :=
  contDiff_fst.prodMk (contDiff_euclideanNormSq.comp contDiff_snd)

/-- `axialDomain n U` is open when `U` is. -/
theorem isOpen_axialDomain {U : Set (ℝ × ℝ)} (hU : IsOpen U) : IsOpen (axialDomain n U) :=
  hU.preimage contDiff_axialPoint.continuous

/-- `axialDomain n U` is invariant under every map of `x` preserving `|x|²`, in particular under
the rotations of `x`. -/
theorem axialDomain_invariant {U : Set (ℝ × ℝ)} {T : EuclideanPoint n → EuclideanPoint n}
    (hT : ∀ x, euclideanNormSq (T x) = euclideanNormSq x) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialDomain n U) : (p.1, T p.2) ∈ axialDomain n U := by
  rw [mem_axialDomain, hT]
  exact hp

/-- **Invariance under the orthogonal group of `x`**: `(x₀, x) ∈ Ω` implies `(x₀, A x) ∈ Ω` for
every `A ∈ O(n)`. -/
def OrthogonalInvariant (Ω : Set (ℝ × EuclideanPoint n)) : Prop :=
  ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, ∀ p ∈ Ω,
    (p.1, linearSubstMap (orthogonalMatrix A) p.2) ∈ Ω

/-- **Axial symmetry**: whether `(x₀, x) ∈ Ω` depends only on `x₀` and `|x|`. -/
def AxiallySymmetric (Ω : Set (ℝ × EuclideanPoint n)) : Prop :=
  ∀ (u : ℝ) (x y : EuclideanPoint n), euclideanNormSq x = euclideanNormSq y → (u, x) ∈ Ω →
    (u, y) ∈ Ω

/-- **`O(n)` is transitive on the spheres `|x| = r`**: for `|x|² = |y|²` some `A ∈ O(n)` maps
`x` to `y`; for `x ≠ y`, the reflection in `(x − y)^⊥`. -/
theorem exists_orthogonal_linearSubstMap_eq {x y : EuclideanPoint n}
    (hxy : euclideanNormSq x = euclideanNormSq y) :
    ∃ A : Matrix.orthogonalGroup (Fin n) ℝ, linearSubstMap (orthogonalMatrix A) x = y := by
  obtain ⟨A, hA, -⟩ := exists_reflection_linearSubstMap_eq (n := n) hxy
  exact ⟨A, hA⟩

/-- **Invariance under `O(n)` is axial symmetry**, for every `n`: `O(n)` preserves `|x|` and is
transitive on each sphere (`exists_orthogonal_linearSubstMap_eq`). -/
theorem orthogonalInvariant_iff_axiallySymmetric {Ω : Set (ℝ × EuclideanPoint n)} :
    OrthogonalInvariant Ω ↔ AxiallySymmetric Ω := by
  constructor
  · intro h u x y hxy hx
    obtain ⟨A, hA⟩ := exists_orthogonal_linearSubstMap_eq hxy
    simpa [hA] using h A (u, x) hx
  · intro h A p hp
    exact h p.1 p.2 _ (euclideanNormSq_linearSubstMap A p.2).symm hp

/-- `axialDomain n U` is axially symmetric, for every `U`. -/
theorem axiallySymmetric_axialDomain (U : Set (ℝ × ℝ)) : AxiallySymmetric (axialDomain n U) :=
  fun u x y hxy hx => by
    rw [mem_axialDomain] at hx ⊢
    rwa [← hxy]

/-- **`axialDomain n U` is invariant under `O(n)`**, for every `U`. -/
theorem orthogonalInvariant_axialDomain (U : Set (ℝ × ℝ)) :
    OrthogonalInvariant (axialDomain n U) :=
  orthogonalInvariant_iff_axiallySymmetric.2 (axiallySymmetric_axialDomain U)

/-- The point `√s e₁` of `ℝⁿ`, `n ≥ 1`; `Real.sqrt s = 0` for `s ≤ 0`. -/
noncomputable def axialProfilePoint (n : ℕ) [NeZero n] (s : ℝ) : EuclideanPoint n :=
  Real.sqrt s • Pi.single 0 1

theorem euclideanNormSq_axialProfilePoint [NeZero n] {s : ℝ} (hs : 0 ≤ s) :
    euclideanNormSq (axialProfilePoint n s) = s := by
  have h : euclideanNormSq (axialProfilePoint n s) = Real.sqrt s ^ 2 := by
    simp only [euclideanNormSq, axialProfilePoint, Pi.smul_apply,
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
  have hp := euclideanNormSq_axialProfilePoint (n := n) (euclideanNormSq_nonneg p.2)
  exact ⟨fun hq => h p.1 _ _ hp hq, fun hq => h p.1 _ _ hp.symm hq⟩

/-- The profile of `axialDomain n U` is `U` on the closed half-plane `s ≥ 0`. -/
theorem mem_axialProfile_axialDomain [NeZero n] {U : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : 0 ≤ q.2) :
    q ∈ axialProfile n (axialDomain n U) ↔ q ∈ U := by
  rw [mem_axialProfile, mem_axialDomain, euclideanNormSq_axialProfilePoint hq]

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

end ClassicalAnalysis
