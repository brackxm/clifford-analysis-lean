/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.CK.ConjugateHarmonic
import CliffordAnalysis.Polynomial.FischerClassical
import CliffordAnalysis.Polynomial.FischerScalarPart
import CliffordAnalysis.Scalar.Almansi

/-!
# Unique inverses of `D` and `Δ` on polynomials

[BCRS89, §5, p. 302]: for a Clifford-valued polynomial `f` there is exactly one `g ∈ x P` with `D g = f`, and exactly
one `g ∈ |x|² P` with `Δ g = f`, `n ≥ 1`.

* `exists_polynomialMonogenic_add_polynomialPosition` — every polynomial is `m + x q`, `m` monogenic: the classical
  Fischer expansion `∑ₛ xˢ Mₛ` of each homogeneous component (`homogeneousCliffordFischer_classical_exists`).
* `polynomialPosition_eq_zero_of_polynomialDirac_eq_zero`, `polynomialRadiusSquared_eq_zero_of_polynomialLaplacian_eq_zero`
  — `D (x q) = 0` forces `x q = 0`, and `Δ (|x|² q) = 0` forces `|x|² q = 0`: the Fischer adjointness
  `⟨x q, x q⟩ = −⟨q, D (x q)⟩`, `⟨|x|² q, |x|² q⟩ = ⟨q, Δ (|x|² q)⟩`, and definiteness.
* `existsUnique_polynomialDirac_eq` — **the unique `g ∈ x P` with `D g = f`**: `D` is onto (`polynomialDirac_surjective`)
  and `D g₀ = D (x q)` for `g₀ = m + x q`.
* `exists_polynomialHarmonic_add_polynomialRadiusSquared` — every polynomial is `h + |x|² q`, `h` harmonic.
* `existsUnique_polynomialLaplacian_eq` — **the unique `g ∈ |x|² P` with `Δ g = f`**: `Δ = −D²` is onto, and
  `Δ g₀ = Δ (|x|² q)` for `g₀ = h + |x|² q`.

See the reference key in `references.md`.
-/

namespace CliffordAnalysis

variable {n : ℕ}

/-- **Every polynomial is a monogenic polynomial plus an `x`-multiple**, `n ≥ 1`: the classical Fischer expansion
`f = ∑ₛ xˢ Mₛ` of each homogeneous component, `M₀` monogenic and the rest divisible by `x`. -/
theorem exists_polynomialMonogenic_add_polynomialPosition (hn : 0 < n) (g : CliffordPolynomial n) :
    ∃ m q : CliffordPolynomial n, PolynomialMonogenic m ∧ g = m + polynomialPosition q := by
  set K : Submodule ℝ (CliffordPolynomial n) :=
    LinearMap.ker (polynomialDiracLinearMap (n := n)) ⊔ LinearMap.range (polynomialPositionLinearMap (n := n))
  have hK : ∀ d, ∀ f ∈ homogeneousCliffordSubmodule n d, f ∈ K := by
    intro d f hf
    obtain ⟨M, hM, hsum⟩ := homogeneousCliffordFischer_classical_exists hn ⟨f, hf⟩
    have hf' : f = ∑ s ∈ Finset.range (d + 1), polynomialPositionPower s (M s) := hsum
    rw [hf', Finset.sum_range_succ']
    refine K.add_mem (Submodule.mem_sup_right ⟨∑ s ∈ Finset.range d, polynomialPositionPower s (M (s + 1)), ?_⟩)
      (Submodule.mem_sup_left ?_)
    · rw [map_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [polynomialPositionPower_succ]; rfl
    · have h0 := ((mem_homogeneousMonogenicSubmodule _).1 (hM 0 (by simp))).2
      rw [LinearMap.mem_ker, polynomialDiracLinearMap_apply]
      exact h0
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent g
  have hg : g ∈ K := by
    rw [← hN N le_rfl]
    exact K.sum_mem fun d _ => hK d _ (cliffordHomogeneousComponent_mem d g)
  obtain ⟨m, hm, y, ⟨q, rfl⟩, hmy⟩ := Submodule.mem_sup.1 hg
  refine ⟨m, q, ?_, hmy.symm⟩
  rw [LinearMap.mem_ker, polynomialDiracLinearMap_apply] at hm
  exact hm

/-- `D (x q) = 0` forces `x q = 0`: `⟨x q, x q⟩ = −⟨q, D (x q)⟩` and the Fischer form is definite. -/
theorem polynomialPosition_eq_zero_of_polynomialDirac_eq_zero {q : CliffordPolynomial n}
    (h : polynomialDirac (polynomialPosition q) = 0) : polynomialPosition q = 0 := by
  rw [← cliffordScalarCoord_cliffordFischerInner_self_eq_zero_iff, cliffordFischerInner_polynomialPosition, h,
    cliffordFischerInner_zero_right, neg_zero, map_zero]

/-- `Δ (|x|² q) = 0` forces `|x|² q = 0`: `⟨|x|² q, |x|² q⟩ = ⟨q, Δ (|x|² q)⟩` and the Fischer form is definite. -/
theorem polynomialRadiusSquared_eq_zero_of_polynomialLaplacian_eq_zero {q : CliffordPolynomial n}
    (h : polynomialLaplacian (polynomialRadiusSquared q) = 0) : polynomialRadiusSquared q = 0 := by
  rw [← cliffordScalarCoord_cliffordFischerInner_self_eq_zero_iff, cliffordFischerInner_polynomialRadiusSquared, h,
    cliffordFischerInner_zero_right, map_zero]

/-- **The unique inverse of `D` in `x P`** [BCRS89, §5, p. 302], `n ≥ 1`: for every polynomial `f` exactly one `x`-multiple
`g` has `D g = f`. -/
theorem existsUnique_polynomialDirac_eq (hn : 0 < n) (f : CliffordPolynomial n) :
    ∃! g : CliffordPolynomial n, (∃ q, g = polynomialPosition q) ∧ polynomialDirac g = f := by
  obtain ⟨g₀, hg₀⟩ := polynomialDirac_surjective hn f
  obtain ⟨m, q, hm, rfl⟩ := exists_polynomialMonogenic_add_polynomialPosition hn g₀
  refine ⟨polynomialPosition q, ⟨⟨q, rfl⟩, ?_⟩, ?_⟩
  · rw [← hg₀, ← polynomialDiracLinearMap_apply, ← polynomialDiracLinearMap_apply, map_add,
      polynomialDiracLinearMap_apply m, show polynomialDirac m = 0 from hm, zero_add]
  · rintro g ⟨⟨q', rfl⟩, hq'⟩
    have hD : polynomialDirac (polynomialPosition (q' - q)) = 0 := by
      have h1 : polynomialDirac (polynomialPosition q) = f := by
        rw [← hg₀, ← polynomialDiracLinearMap_apply, ← polynomialDiracLinearMap_apply, map_add,
          polynomialDiracLinearMap_apply m, show polynomialDirac m = 0 from hm, zero_add,
          polynomialDiracLinearMap_apply]
      rw [polynomialPosition, map_sub, ← polynomialDiracLinearMap_apply, map_sub, polynomialDiracLinearMap_apply,
        polynomialDiracLinearMap_apply]
      change polynomialDirac (polynomialPosition q') - polynomialDirac (polynomialPosition q) = 0
      rw [hq', h1, sub_self]
    have h0 := polynomialPosition_eq_zero_of_polynomialDirac_eq_zero hD
    rw [polynomialPosition, map_sub, sub_eq_zero] at h0
    exact h0

/-- The homogeneous components of degree `0` and `1` are harmonic. -/
theorem polynomialLaplacian_cliffordHomogeneousComponent_eq_zero_of_lt_two {k : ℕ} (hk : k < 2)
    (P : CliffordPolynomial n) : polynomialLaplacian (cliffordHomogeneousComponent k P) = 0 := by
  have htm : ∀ (a : EuclideanCliffordAlgebra n) (p : MvPolynomial (Fin n) ℝ),
      polynomialLaplacian (CliffordPolynomial.tmul a p) = CliffordPolynomial.tmul a (scalarLaplacian p) :=
    fun a p => by
      rw [polynomialLaplacian_eq_sum, scalarLaplacian_apply]
      simp only [polynomialPartialDerivative_tmul]
      exact (TensorProduct.tmul_sum _ _ _).symm
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      change polynomialLaplacian (cliffordHomogeneousComponent k (CliffordPolynomial.tmul a p)) = 0
      rw [cliffordHomogeneousComponent_tmul, htm,
        scalarLaplacian_eq_zero_of_isHomogeneous_lt_two (MvPolynomial.homogeneousComponent_isHomogeneous k p) hk,
        CliffordPolynomial.tmul_zero]
  | add P Q hP hQ => rw [map_add, polynomialLaplacian_add, hP, hQ, add_zero]

/-- **Every polynomial is a harmonic polynomial plus an `|x|²`-multiple**, `n ≥ 1`: each homogeneous component of degree
at least `2` splits (`homogeneous_exists_harmonic_add_radiusSquared`), and those of degree `0`, `1` are harmonic. -/
theorem exists_polynomialHarmonic_add_polynomialRadiusSquared (hn : 0 < n) (g : CliffordPolynomial n) :
    ∃ h q : CliffordPolynomial n, PolynomialHarmonic h ∧ g = h + polynomialRadiusSquared q := by
  set K : Submodule ℝ (CliffordPolynomial n) :=
    LinearMap.ker ((polynomialLaplacianLinearMap (n := n)).restrictScalars ℝ) ⊔
      LinearMap.range (polynomialRadiusSquaredLinearMap (n := n))
  have hK : ∀ d, cliffordHomogeneousComponent d g ∈ K := by
    intro d
    rcases Nat.lt_or_ge d 2 with hd | hd
    · refine Submodule.mem_sup_left ?_
      rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, polynomialLaplacianLinearMap_apply]
      exact polynomialLaplacian_cliffordHomogeneousComponent_eq_zero_of_lt_two hd g
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
      obtain ⟨h, q, hhq⟩ := homogeneous_exists_harmonic_add_radiusSquared hn
        ⟨_, cliffordHomogeneousComponent_mem (d' + 2) g⟩
      rw [show cliffordHomogeneousComponent (d' + 2) g = h.1 + polynomialRadiusSquared q.1 from hhq]
      refine K.add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ⟨q.1, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, polynomialLaplacianLinearMap_apply]
      exact ((mem_homogeneousHarmonicSubmodule _).1 h.2).2
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent g
  have hg : g ∈ K := by
    rw [← hN N le_rfl]
    exact K.sum_mem fun d _ => hK d
  obtain ⟨h, hh, y, ⟨q, rfl⟩, hhy⟩ := Submodule.mem_sup.1 hg
  refine ⟨h, q, ?_, hhy.symm⟩
  rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, polynomialLaplacianLinearMap_apply] at hh
  exact hh

/-- **The unique inverse of `Δ` in `|x|² P`** [BCRS89, §5, p. 302], `n ≥ 1`: for every polynomial `f` exactly one
`|x|²`-multiple `g` has `Δ g = f`. `Δ = −D²` is onto, and `g₀ = h + |x|² q` with `h` harmonic. -/
theorem existsUnique_polynomialLaplacian_eq (hn : 0 < n) (f : CliffordPolynomial n) :
    ∃! g : CliffordPolynomial n, (∃ q, g = polynomialRadiusSquared q) ∧ polynomialLaplacian g = f := by
  obtain ⟨g₁, h₁⟩ := polynomialDirac_surjective hn (-f)
  obtain ⟨g₂, h₂⟩ := polynomialDirac_surjective hn g₁
  have hΔ : polynomialLaplacian g₂ = f := by
    have h := polynomialDirac_sq g₂
    rw [h₂, h₁] at h
    exact neg_inj.1 h.symm
  obtain ⟨h, q, hh, rfl⟩ := exists_polynomialHarmonic_add_polynomialRadiusSquared hn g₂
  have hq : polynomialLaplacian (polynomialRadiusSquared q) = f := by
    rw [← hΔ, polynomialLaplacian_add, show polynomialLaplacian h = 0 from hh, zero_add]
  refine ⟨polynomialRadiusSquared q, ⟨⟨q, rfl⟩, hq⟩, ?_⟩
  rintro g ⟨⟨q', rfl⟩, hq'⟩
  have hL : polynomialLaplacian (polynomialRadiusSquared (q' - q)) = 0 := by
    rw [polynomialRadiusSquared, map_sub, ← polynomialRadiusSquared, ← polynomialRadiusSquared,
      ← polynomialLaplacianLinearMap_apply, map_sub, polynomialLaplacianLinearMap_apply,
      polynomialLaplacianLinearMap_apply, hq', hq, sub_self]
  have h0 := polynomialRadiusSquared_eq_zero_of_polynomialLaplacian_eq_zero hL
  rw [polynomialRadiusSquared, map_sub, sub_eq_zero] at h0
  exact h0

end CliffordAnalysis
