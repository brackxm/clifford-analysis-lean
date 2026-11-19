/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CK.ConjugateHarmonic

/-!
# Unique inverses of `D` and `Δ` on polynomials

[BCRS89, §5, p. 302]: for a Clifford-valued polynomial `f` there is exactly one `g ∈ x P` with `D g = f`, and exactly
one `g ∈ |x|² P` with `Δ g = f`, `n ≥ 1`.

* `exists_polynomialMonogenic_add_polynomialPosition` — every polynomial is `m + x q`, `m` monogenic: the classical
  Fischer expansion `∑ₛ xˢ Mₛ` of each homogeneous component (`homogeneousCliffordFischer_classical_exists`).
* `polynomialPosition_eq_zero_of_polynomialDirac_eq_zero`, `polynomialRadiusSq_eq_zero_of_polynomialLaplacian_eq_zero`
  — `D (x q) = 0` forces `x q = 0`, and `Δ (|x|² q) = 0` forces `|x|² q = 0`: the Fischer adjointness
  `⟨x q, x q⟩ = −⟨q, D (x q)⟩`, `⟨|x|² q, |x|² q⟩ = ⟨q, Δ (|x|² q)⟩`, and definiteness.
* `existsUnique_polynomialDirac_eq` — **the unique `g ∈ x P` with `D g = f`**: `D` is onto (`polynomialDirac_surjective`)
  and `D g₀ = D (x q)` for `g₀ = m + x q`.
* `exists_polynomialHarmonic_add_polynomialRadiusSq` — every polynomial is `h + |x|² q`, `h` harmonic.
* `existsUnique_polynomialLaplacian_eq` — **the unique `g ∈ |x|² P` with `Δ g = f`**: `Δ = −D²` is onto, and
  `Δ g₀ = Δ (|x|² q)` for `g₀ = h + |x|² q`.
* `exists_scalarHarmonic_expansion` — a real polynomial of degree at most `m` is `∑_{j ≤ m/2} |x|^{2j} hⱼ`, `hⱼ`
  harmonic of degree at most `m − 2j` [BCRS89, (2)]: the harmonic decompositions (1) of its homogeneous components.
* `homogeneousClifford_eq_monogenic_sup_position` — `P_{k+1} = M_{k+1} ⊕ x P_k` [BCRS89, §2, Proposition].
* `mem_homogeneous_of_polynomialDirac_eq` — for `f` homogeneous of degree `m`, the unique `g = x g'` with `D g = f` is
  homogeneous of degree `m + 1` [BCRS89, §5 (a)], through the Euler operator.

See the reference key in `references.md`.
-/

@[expose] public section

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
theorem polynomialRadiusSq_eq_zero_of_polynomialLaplacian_eq_zero {q : CliffordPolynomial n}
    (h : polynomialLaplacian (polynomialRadiusSq q) = 0) : polynomialRadiusSq q = 0 := by
  rw [← cliffordScalarCoord_cliffordFischerInner_self_eq_zero_iff, cliffordFischerInner_polynomialRadiusSq, h,
    cliffordFischerInner_zero_right, map_zero]

@[deprecated (since := "2026-11-18")]
alias polynomialRadiusSquared_eq_zero_of_polynomialLaplacian_eq_zero :=
  polynomialRadiusSq_eq_zero_of_polynomialLaplacian_eq_zero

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

/-- **Every polynomial is a harmonic polynomial plus an `|x|²`-multiple**, `n ≥ 1`: each homogeneous component of degree
at least `2` splits (`homogeneous_exists_harmonic_add_radiusSq`), and those of degree `0`, `1` are harmonic. -/
theorem exists_polynomialHarmonic_add_polynomialRadiusSq (hn : 0 < n) (g : CliffordPolynomial n) :
    ∃ h q : CliffordPolynomial n, PolynomialHarmonic h ∧ g = h + polynomialRadiusSq q := by
  set K : Submodule ℝ (CliffordPolynomial n) :=
    LinearMap.ker ((polynomialLaplacianLinearMap (n := n)).restrictScalars ℝ) ⊔
      LinearMap.range (polynomialRadiusSqLinearMap (n := n))
  have hK : ∀ d, cliffordHomogeneousComponent d g ∈ K := by
    intro d
    rcases Nat.lt_or_ge d 2 with hd | hd
    · refine Submodule.mem_sup_left ?_
      rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, polynomialLaplacianLinearMap_apply]
      exact polynomialLaplacian_cliffordHomogeneousComponent_eq_zero_of_lt_two hd g
    · obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
      obtain ⟨h, q, hhq⟩ := homogeneous_exists_harmonic_add_radiusSq hn
        ⟨_, cliffordHomogeneousComponent_mem (d' + 2) g⟩
      rw [show cliffordHomogeneousComponent (d' + 2) g = h.1 + polynomialRadiusSq q.1 from hhq]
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

@[deprecated (since := "2026-11-18")]
alias exists_polynomialHarmonic_add_polynomialRadiusSquared :=
  exists_polynomialHarmonic_add_polynomialRadiusSq

/-- **The unique inverse of `Δ` in `|x|² P`** [BCRS89, §5, p. 302], `n ≥ 1`: for every polynomial `f` exactly one
`|x|²`-multiple `g` has `Δ g = f`. `Δ = −D²` is onto, and `g₀ = h + |x|² q` with `h` harmonic. -/
theorem existsUnique_polynomialLaplacian_eq (hn : 0 < n) (f : CliffordPolynomial n) :
    ∃! g : CliffordPolynomial n, (∃ q, g = polynomialRadiusSq q) ∧ polynomialLaplacian g = f := by
  obtain ⟨g₁, h₁⟩ := polynomialDirac_surjective hn (-f)
  obtain ⟨g₂, h₂⟩ := polynomialDirac_surjective hn g₁
  have hΔ : polynomialLaplacian g₂ = f := by
    have h := polynomialDirac_sq g₂
    rw [h₂, h₁] at h
    exact neg_inj.1 h.symm
  obtain ⟨h, q, hh, rfl⟩ := exists_polynomialHarmonic_add_polynomialRadiusSq hn g₂
  have hq : polynomialLaplacian (polynomialRadiusSq q) = f := by
    rw [← hΔ, polynomialLaplacian_add, show polynomialLaplacian h = 0 from hh, zero_add]
  refine ⟨polynomialRadiusSq q, ⟨⟨q, rfl⟩, hq⟩, ?_⟩
  rintro g ⟨⟨q', rfl⟩, hq'⟩
  have hL : polynomialLaplacian (polynomialRadiusSq (q' - q)) = 0 := by
    rw [polynomialRadiusSq, map_sub, ← polynomialRadiusSq, ← polynomialRadiusSq,
      ← polynomialLaplacianLinearMap_apply, map_sub, polynomialLaplacianLinearMap_apply,
      polynomialLaplacianLinearMap_apply, hq', hq, sub_self]
  have h0 := polynomialRadiusSq_eq_zero_of_polynomialLaplacian_eq_zero hL
  rw [polynomialRadiusSq, map_sub, sub_eq_zero] at h0
  exact h0

/-! ### The decompositions of [BCRS89, §§1–2] and the degree of the inverse of `D` -/

open MvPolynomial in
/-- **The harmonic decomposition of a general polynomial** [BCRS89, §1, (2), p. 298], `n ≥ 1`: a real
polynomial of degree at most `m` is `∑_{j ≤ m/2} |x|^{2j} hⱼ` with every `hⱼ` harmonic of degree at most
`m − 2j`, the sum over its homogeneous components of their harmonic decompositions (1). -/
theorem exists_scalarHarmonic_expansion (hn : 0 < n) {m : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ m) :
    ∃ h : ℕ → MvPolynomial (Fin n) ℝ,
      (∀ j, ScalarHarmonic (h j) ∧ (h j).totalDegree ≤ m - 2 * j) ∧
        p = ∑ j ∈ Finset.range (m / 2 + 1), scalarRadiusSq n ^ j * h j := by
  classical
  choose H hH hsum using fun d =>
    exists_scalarHarmonicFischer_decomposition hn (homogeneousComponent_isHomogeneous d p)
  refine ⟨fun j => ∑ d ∈ Finset.range (m + 1), if 2 * j ≤ d then H d j else 0, fun j => ⟨?_, ?_⟩, ?_⟩
  · unfold ScalarHarmonic
    rw [map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    split_ifs with hj
    · exact (hH d j (Finset.mem_range.mpr (by omega))).2
    · exact map_zero _
  · refine totalDegree_finsetSum_le fun d hd => ?_
    split_ifs with hj
    · exact ((hH d j (Finset.mem_range.mpr (by omega))).1.totalDegree_le).trans
        (by have := Finset.mem_range.mp hd; omega)
    · simp
  · have hp' : p = ∑ d ∈ Finset.range (m + 1), homogeneousComponent d p := by
      conv_lhs => rw [← sum_homogeneousComponent p]
      refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun d hd hd' => ?_
      exact homogeneousComponent_eq_zero d p (by simp at hd hd'; omega)
    have hd : ∀ d ∈ Finset.range (m + 1), homogeneousComponent d p =
        ∑ j ∈ Finset.range (m / 2 + 1),
          if 2 * j ≤ d then scalarRadiusSq n ^ j * H d j else 0 := by
      intro d hdm
      rw [hsum d, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [Finset.mem_range, Finset.mem_filter] at hdm ⊢
      omega
    rw [hp', Finset.sum_congr rfl hd, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp

/-- **The monogenic decomposition** `P_{k+1} = M_{k+1} ⊕ x P_k` [BCRS89, §2, Proposition, p. 299], `n ≥ 1`:
the first term of the classical Fischer expansion (3) and `x` times the rest, the sum direct since `D (x q) = 0`
forces `x q = 0`. -/
theorem homogeneousClifford_eq_monogenic_sup_position (hn : 0 < n) (k : ℕ) :
    (homogeneousCliffordSubmodule n (k + 1)).restrictScalars ℝ =
        homogeneousMonogenicSubmodule n (k + 1) ⊔
          ((homogeneousCliffordSubmodule n k).restrictScalars ℝ).map (polynomialPositionLinearMap (n := n)) ∧
      Disjoint (homogeneousMonogenicSubmodule n (k + 1))
        (((homogeneousCliffordSubmodule n k).restrictScalars ℝ).map (polynomialPositionLinearMap (n := n))) := by
  refine ⟨le_antisymm (fun f hf => ?_) (sup_le (fun f hf => ?_) ?_), ?_⟩
  · obtain ⟨M, hM, hsum⟩ := homogeneousCliffordFischer_classical_exists hn ⟨f, hf⟩
    have hf' : f = M 0 + polynomialPositionLinearMap
        (∑ s ∈ Finset.range (k + 1), polynomialPositionPower s (M (s + 1))) := by
      rw [show f = _ from hsum, Finset.sum_range_succ', map_sum, add_comm]
      rfl
    rw [hf']
    refine Submodule.add_mem_sup (by simpa using hM 0 (by simp)) ⟨_, ?_, rfl⟩
    refine Submodule.sum_mem _ fun s hs => ?_
    have hs' := Finset.mem_range.mp hs
    have hmem := ((mem_homogeneousMonogenicSubmodule _).1 (hM (s + 1) (by simp; omega))).1
    have hpow := polynomialPositionPower_mem_homogeneous s hmem
    rwa [show k + 1 - (s + 1) + s = k by omega] at hpow
  · exact ((mem_homogeneousMonogenicSubmodule f).1 hf).1
  · rintro _ ⟨q, hq, rfl⟩
    exact polynomialPosition_mem_homogeneous hq
  · rw [Submodule.disjoint_def]
    rintro _ hfM ⟨q, -, rfl⟩
    exact polynomialPosition_eq_zero_of_polynomialDirac_eq_zero
      ((mem_homogeneousMonogenicSubmodule _).1 hfM).2

/-- **The degree of the inverse of `D` (§5 (a))** [BCRS89, §5, (a), p. 302], `n ≥ 1`: for `f` homogeneous of
degree `m`, the unique `g = x g'` with `D g = f` is homogeneous of degree `m + 1`. `g₂ = E g − (m + 1) g` is again
`x (E g' − m g')` and `D g₂ = E f + f − (m + 1) f = 0`, so `g₂ = 0` by uniqueness. -/
theorem mem_homogeneous_of_polynomialDirac_eq (hn : 0 < n) {m : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n m) {g g' : CliffordPolynomial n}
    (hg : g = polynomialPosition g') (hD : polynomialDirac g = f) :
    g ∈ homogeneousCliffordSubmodule n (m + 1) := by
  set g₂ := polynomialEuler g - ((m + 1 : ℕ) : ℝ) • g with hg₂
  have hform : g₂ = polynomialPosition (polynomialEuler g' - (m : ℝ) • g') := by
    rw [hg₂, hg, polynomialEuler_polynomialPosition, polynomialPosition, polynomialPosition,
      polynomialPosition, map_sub, map_smul]
    push_cast
    module
  have hD₂ : polynomialDirac g₂ = 0 := by
    have hE := polynomialEuler_dirac g
    rw [hD, polynomialEuler_eq_nsmul_of_mem_homogeneous hf] at hE
    rw [eq_sub_iff_add_eq, eq_comm] at hE
    rw [hg₂, ← polynomialDiracLinearMap_apply, map_sub, map_smul, polynomialDiracLinearMap_apply,
      polynomialDiracLinearMap_apply, hD, hE, ← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    module
  have h0 := (existsUnique_polynomialDirac_eq hn 0).unique ⟨⟨_, hform⟩, hD₂⟩
    ⟨⟨0, by rw [polynomialPosition, map_zero]⟩, by rw [← polynomialDiracLinearMap_apply, map_zero]⟩
  by_cases hg0 : g = 0
  · rw [hg0]; exact zero_mem _
  obtain ⟨l, hl, hmem⟩ := exists_mem_homogeneous_of_polynomialEuler_eq_smul hg0
    (c := ((m + 1 : ℕ) : ℝ)) (by rw [hg₂, sub_eq_zero] at h0; exact h0)
  rwa [Nat.cast_injective hl] at hmem

end CliffordAnalysis
