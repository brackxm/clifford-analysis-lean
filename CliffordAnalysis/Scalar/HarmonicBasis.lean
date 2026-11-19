/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Scalar.HarmonicDimension
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# An explicit basis of the homogeneous harmonic polynomials

For `n > 0` the harmonic projections of the monomials in which the first variable occurs at
most once,

`{ H₀(x^α) : |α| = k, α₀ ≤ 1 }`,

form a basis of the degree-`k` homogeneous harmonic polynomials `H_k`
(`scalarHarmonicBasis`).  Here `H₀ = scalarHarmonicProjection` is the degree-`k` harmonic
Fischer component, `p = H₀ p + |x|² q`, which is the explicit
`scalarHarmonicFischerComponent n k 0` (`scalarHarmonicProjection_apply`) and fixes every
harmonic polynomial (`scalarHarmonicProjection_of_mem`).

## Proof

* **Independence.**  A combination of the chosen monomials has every exponent `α₀ ≤ 1`, so its
  degree in `x₀` is at most one.  If its harmonic projection vanishes it is `|x|² q`
  (`exists_eq_scalarRadiusSq_mul_of_scalarHarmonicProjection_eq_zero`), whose degree in
  `x₀` is `2 + deg_{x₀} q` unless `q = 0` (mathlib's `MvPolynomial.degreeOf_mul_eq`).  So it is
  `0`, and the monomials are independent.
* **Count.**  Removing `x₀²` is a bijection from the exponents of degree `k + 2` with `α₀ ≥ 2`
  onto all exponents of degree `k`, so the chosen exponents number `dim P_{k+2} − dim P_k`, which
  is `dim H_{k+2}` (`finrank_scalarHarmonic_eq_sub`); in degrees `0` and `1` every exponent is
  chosen and `P_k = H_k`.

Independence and count give a basis (`basisOfLinearIndependentOfCardEqFinrank'`); no division
algorithm by `|x|²` is formalized, and spanning is not proved directly.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The harmonic projection -/

/-- **The harmonic projection** `P_k → H_k`: the degree-`k` coefficient of the harmonic Fischer
decomposition `p = ∑ⱼ |x|^{2j} Hⱼ`, read off the Fischer equivalence. -/
def scalarHarmonicProjection (hn : 0 < n) (k : ℕ) :
    ScalarHomogeneousPolynomial n k →ₗ[ℝ] ↥(scalarHarmonicSubmodule n k) :=
  (LinearMap.proj (R := ℝ) (φ := fun j : Fin (k / 2 + 1) =>
      ↥(scalarHarmonicSubmodule n (k - 2 * (j : ℕ)))) 0).comp
    (scalarFischerAssemblyEquiv (n := n) (d := k) hn).symm.toLinearMap

/-- The Fischer equivalence inverts to the explicit Fischer components. -/
theorem scalarFischerAssemblyEquiv_symm_apply (hn : 0 < n) {k : ℕ}
    (p : ScalarHomogeneousPolynomial n k) (j : Fin (k / 2 + 1)) :
    ((scalarFischerAssemblyEquiv hn).symm p j).1 =
      scalarHarmonicFischerComponent n k j p.1 := by
  have hp : p.1.IsHomogeneous k := (MvPolynomial.mem_homogeneousSubmodule k p.1).mp p.2
  set H : ScalarHarmonicTuple n k := fun j => ⟨scalarHarmonicFischerComponent n k j p.1,
    scalarHarmonicFischerComponent_mem_scalarHarmonicSubmodule hn hp j
      (Finset.mem_range.mpr j.2)⟩ with hH
  have hassembly : scalarFischerAssemblyEquiv hn H = p := by
    refine Subtype.ext ?_
    change ∑ j : Fin (k / 2 + 1), scalarRadiusSq n ^ (j : ℕ) * (H j).1 = p.1
    rw [scalarHarmonicFischer_reconstruction (d := k) p.1]
    exact Fin.sum_univ_eq_sum_range
      (fun j => scalarRadiusSq n ^ j * scalarHarmonicFischerComponent n k j p.1) (k / 2 + 1)
  calc ((scalarFischerAssemblyEquiv hn).symm p j).1
      = ((scalarFischerAssemblyEquiv hn).symm (scalarFischerAssemblyEquiv hn H) j).1 := by
        rw [hassembly]
    _ = (H j).1 := by rw [LinearEquiv.symm_apply_apply]
    _ = scalarHarmonicFischerComponent n k j p.1 := rfl

/-- **The harmonic projection is explicit**: it is the Fischer component
`scalarHarmonicFischerComponent n k 0`. -/
theorem scalarHarmonicProjection_apply (hn : 0 < n) {k : ℕ}
    (p : ScalarHomogeneousPolynomial n k) :
    (scalarHarmonicProjection hn k p).1 = scalarHarmonicFischerComponent n k 0 p.1 :=
  scalarFischerAssemblyEquiv_symm_apply hn p 0

/-- The harmonic projection fixes the harmonic polynomials. -/
theorem scalarHarmonicProjection_of_mem (hn : 0 < n) {k : ℕ}
    (p : ScalarHomogeneousPolynomial n k) (hp : p.1 ∈ scalarHarmonicSubmodule n k) :
    (scalarHarmonicProjection hn k p).1 = p.1 := by
  obtain ⟨hhom, hharm⟩ := (mem_scalarHarmonicSubmodule _).mp hp
  rw [scalarHarmonicProjection_apply,
    scalarHarmonicFischerComponent_of_harmonic hn hhom hharm 0 (by simp)]
  simp

/-- **`p − H₀ p` is divisible by `|x|²`.** -/
theorem exists_sub_scalarHarmonicProjection_eq_mul (hn : 0 < n) {k : ℕ}
    (p : ScalarHomogeneousPolynomial n k) :
    ∃ q : MvPolynomial (Fin n) ℝ,
      p.1 - (scalarHarmonicProjection hn k p).1 = scalarRadiusSq n * q := by
  refine ⟨∑ j ∈ Finset.range (k / 2),
    scalarRadiusSq n ^ j * scalarHarmonicFischerComponent n k (j + 1) p.1, ?_⟩
  rw [scalarHarmonicProjection_apply]
  have hrec := scalarHarmonicFischer_reconstruction (d := k) p.1
  set C : ℕ → MvPolynomial (Fin n) ℝ := fun j => scalarHarmonicFischerComponent n k j p.1
    with hC
  change p.1 - C 0 = scalarRadiusSq n * ∑ j ∈ Finset.range (k / 2),
    scalarRadiusSq n ^ j * C (j + 1)
  change p.1 = ∑ j ∈ Finset.range (k / 2 + 1), scalarRadiusSq n ^ j * C j at hrec
  rw [hrec, Finset.sum_range_succ', pow_zero, one_mul, add_sub_cancel_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ, mul_comm (scalarRadiusSq n ^ j), mul_assoc]

/-- If the harmonic projection of `p` vanishes, `p` is divisible by `|x|²`. -/
theorem exists_eq_scalarRadiusSq_mul_of_scalarHarmonicProjection_eq_zero (hn : 0 < n)
    {k : ℕ} {p : ScalarHomogeneousPolynomial n k} (hp : scalarHarmonicProjection hn k p = 0) :
    ∃ q : MvPolynomial (Fin n) ℝ, p.1 = scalarRadiusSq n * q := by
  obtain ⟨q, hq⟩ := exists_sub_scalarHarmonicProjection_eq_mul hn p
  rw [hp, Submodule.coe_zero, sub_zero] at hq
  exact ⟨q, hq⟩

@[deprecated (since := "2026-11-18")]
alias exists_eq_scalarRadiusSquared_mul_of_scalarHarmonicProjection_eq_zero :=
  exists_eq_scalarRadiusSq_mul_of_scalarHarmonicProjection_eq_zero

/-! ## Degree in the first variable -/

/-- `|x|²` has degree two in each variable. -/
theorem two_le_degreeOf_scalarRadiusSq (i : Fin n) :
    2 ≤ (scalarRadiusSq n).degreeOf i := by
  classical
  refine MvPolynomial.monomial_le_degreeOf i (m := Finsupp.single i 2) ?_ |>.trans_eq' (by simp)
  rw [MvPolynomial.mem_support_iff, scalarRadiusSq, ClassicalAnalysis.polyRadiusSq, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single i]
  · simp [MvPolynomial.coeff_X_pow]
  · intro j _ hji
    rw [MvPolynomial.coeff_X_pow, ite_eq_right_iff]
    intro h
    exact absurd ((Finsupp.single_left_inj (by norm_num : (2 : ℕ) ≠ 0)).mp h) hji
  · simp

@[deprecated (since := "2026-11-18")]
alias two_le_degreeOf_scalarRadiusSquared := two_le_degreeOf_scalarRadiusSq

/-- **A multiple of `|x|²` of degree at most one in some variable is zero.** -/
theorem eq_zero_of_scalarRadiusSq_mul_of_degreeOf_le_one {i : Fin n}
    {q : MvPolynomial (Fin n) ℝ} (h : (scalarRadiusSq n * q).degreeOf i ≤ 1) : q = 0 := by
  by_contra hq
  have hR : scalarRadiusSq n ≠ 0 := by
    intro h0
    have := two_le_degreeOf_scalarRadiusSq i
    rw [h0, MvPolynomial.degreeOf_zero] at this
    omega
  rw [MvPolynomial.degreeOf_mul_eq hR hq] at h
  have := two_le_degreeOf_scalarRadiusSq i
  omega

@[deprecated (since := "2026-11-18")]
alias eq_zero_of_scalarRadiusSquared_mul_of_degreeOf_le_one :=
  eq_zero_of_scalarRadiusSq_mul_of_degreeOf_le_one

/-! ## The basis -/

/-- The exponents of degree `k` in which the first variable occurs at most once. -/
abbrev ScalarHarmonicBasisIndex (hn : 0 < n) (k : ℕ) :=
  {α : HomogeneousExponent n k // α.1 ⟨0, hn⟩ ≤ 1}

/-- A combination of the chosen monomials has degree at most one in the first variable. -/
theorem degreeOf_le_one_of_mem_span (hn : 0 < n) {k : ℕ} {p : ScalarHomogeneousPolynomial n k}
    (hp : p ∈ Submodule.span ℝ (Set.range fun α : ScalarHarmonicBasisIndex hn k =>
      scalarHomogeneousMonomialBasis n k α.1)) :
    p.1.degreeOf ⟨0, hn⟩ ≤ 1 := by
  classical
  induction hp using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨α, rfl⟩ := hx
      rw [scalarHomogeneousMonomialBasis_apply, MvPolynomial.degreeOf_le_iff]
      intro m hm
      rw [MvPolynomial.support_monomial, ite_eq_right_of_eq_false _ _ (eq_false one_ne_zero),
        Finset.mem_singleton] at hm
      exact hm ▸ α.2
  | zero => simp
  | add x y _ _ hx hy =>
      exact (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le hx hy)
  | smul c x _ hx =>
      rw [Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans hx

/-- **The harmonic projections of the chosen monomials are linearly independent.** -/
theorem linearIndependent_scalarHarmonicProjection (hn : 0 < n) (k : ℕ) :
    LinearIndependent ℝ (fun α : ScalarHarmonicBasisIndex hn k =>
      scalarHarmonicProjection hn k (scalarHomogeneousMonomialBasis n k α.1)) := by
  have hv : LinearIndependent ℝ (fun α : ScalarHarmonicBasisIndex hn k =>
      scalarHomogeneousMonomialBasis n k α.1) :=
    (scalarHomogeneousMonomialBasis n k).linearIndependent.comp _ Subtype.val_injective
  refine hv.map (f := scalarHarmonicProjection hn k) ?_
  rw [Submodule.disjoint_def]
  intro p hspan hker
  obtain ⟨q, hq⟩ :=
    exists_eq_scalarRadiusSq_mul_of_scalarHarmonicProjection_eq_zero hn hker
  have hdeg := degreeOf_le_one_of_mem_span hn hspan
  rw [hq] at hdeg
  have hq0 := eq_zero_of_scalarRadiusSq_mul_of_degreeOf_le_one hdeg
  refine Subtype.ext ?_
  rw [hq, hq0, mul_zero, Submodule.coe_zero]

/-- Removing `x₀²`: the degree-`k+2` exponents with `α₀ ≥ 2` correspond to all degree-`k`
exponents. -/
def homogeneousExponentRemoveSq (hn : 0 < n) (k : ℕ) :
    {α : HomogeneousExponent n (k + 2) // ¬ α.1 ⟨0, hn⟩ ≤ 1} ≃ HomogeneousExponent n k where
  toFun α := ⟨α.1.1 - Finsupp.single ⟨0, hn⟩ 2, by
    have hle : Finsupp.single ⟨0, hn⟩ 2 ≤ α.1.1 := by
      rw [Finsupp.single_le_iff]
      omega
    have h := α.1.2
    rw [← tsub_add_cancel_of_le hle, map_add, Finsupp.degree_single] at h
    omega⟩
  invFun β := ⟨⟨β.1 + Finsupp.single ⟨0, hn⟩ 2, by
    rw [map_add, Finsupp.degree_single, β.2]⟩, by simp⟩
  left_inv α := by
    have hle : Finsupp.single ⟨0, hn⟩ 2 ≤ α.1.1 := by
      rw [Finsupp.single_le_iff]
      omega
    exact Subtype.ext (Subtype.ext (tsub_add_cancel_of_le hle))
  right_inv β := Subtype.ext (add_tsub_cancel_right β.1 (Finsupp.single ⟨0, hn⟩ 2))

/-- **The count**: there are exactly `dim H_k` chosen exponents. -/
theorem natCard_scalarHarmonicBasisIndex (hn : 0 < n) (k : ℕ) :
    Nat.card (ScalarHarmonicBasisIndex hn k) =
      Module.finrank ℝ ↥(scalarHarmonicSubmodule n k) := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have hall : ∀ α : HomogeneousExponent n k, α.1 ⟨0, hn⟩ ≤ 1 := by
      intro α
      have h1 : α.1 ⟨0, hn⟩ ≤ α.1.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      rw [α.2] at h1
      omega
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
    have h := finrank_scalarHomogeneous_eq_sum_harmonic hn k
    rw [finrank_scalarHomogeneous] at h
    rw [h, show k / 2 + 1 = 1 by omega, Finset.sum_range_one]
    simp
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
    have hsplit : Nat.card (HomogeneousExponent n (d + 2)) =
        Nat.card (ScalarHarmonicBasisIndex hn (d + 2)) + Nat.card (HomogeneousExponent n d) := by
      rw [← Nat.card_congr (homogeneousExponentRemoveSq hn d), ← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl _).symm
    have h := finrank_scalarHomogeneous_add_two hn d
    simp only [finrank_scalarHomogeneous] at h
    omega

/-- **An explicit basis of the homogeneous harmonic polynomials**: for `n > 0`, the harmonic
projections `H₀(x^α)` of the degree-`k` monomials with `α₀ ≤ 1`. -/
def scalarHarmonicBasis (hn : 0 < n) (k : ℕ) :
    Module.Basis (ScalarHarmonicBasisIndex hn k) ℝ ↥(scalarHarmonicSubmodule n k) :=
  haveI : Fintype (ScalarHarmonicBasisIndex hn k) := Fintype.ofFinite _
  basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_scalarHarmonicProjection hn k)
    (by rw [← Nat.card_eq_fintype_card, natCard_scalarHarmonicBasisIndex])

/-- The basis vector of `α` is the harmonic projection of `x^α`. -/
@[simp]
theorem scalarHarmonicBasis_apply (hn : 0 < n) {k : ℕ} (α : ScalarHarmonicBasisIndex hn k) :
    scalarHarmonicBasis hn k α =
      scalarHarmonicProjection hn k (scalarHomogeneousMonomialBasis n k α.1) := by
  simp [scalarHarmonicBasis, basisOfLinearIndependentOfCardEqFinrank']

/-- In polynomial terms: the basis vector of `α` is `H₀(x^α)`, the explicit Fischer component
of the monomial, and it differs from `x^α` by a multiple of `|x|²`. -/
theorem scalarHarmonicBasis_apply_coe (hn : 0 < n) {k : ℕ} (α : ScalarHarmonicBasisIndex hn k) :
    (scalarHarmonicBasis hn k α).1 =
      scalarHarmonicFischerComponent n k 0 (MvPolynomial.monomial α.1.1 1) := by
  rw [scalarHarmonicBasis_apply, scalarHarmonicProjection_apply,
    scalarHomogeneousMonomialBasis_apply]

end CliffordAnalysis
