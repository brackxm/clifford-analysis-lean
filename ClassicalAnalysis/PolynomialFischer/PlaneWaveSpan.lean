/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module
public import ClassicalAnalysis.PolynomialFischer.FischerInner
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The powers `⟨t, x⟩ᵏ` span the homogeneous real polynomials

The multinomial expansion of a power of a linear form, `(∑ᵢ tᵢ xᵢ)^d = ∑_{|α| = d} (d!/α!) t^α x^α`
(`sum_smul_X_pow_eq_sum_monomial`), and the spanning theorem behind the plane waves of [Som88]: the
powers `⟨t, x⟩ᵏ`, `t ∈ ℝⁿ`, span the homogeneous polynomials of degree `k`
(`span_sum_smul_X_pow_eq_homogeneousSubmodule`), finitely many of them already
(`exists_finset_span_sum_smul_X_pow_eq_homogeneousSubmodule`); a homogeneous polynomial
Fischer-orthogonal to all of them is zero (`eq_zero_of_forall_fischerInner_sum_smul_X_pow_eq_zero`),
since `⟨p, ⟨t, ·⟩ᵏ⟩ = k! p(t)` for `p` homogeneous of degree `k` (`fischerInner_sum_smul_X_pow`).  Split out
of `CliffordAnalysis/CK/GeneratingFunction.lean` and `CK/PlaneWave.lean` on 2026-12-02 (decision D26),
where the CK-monogenic plane waves `(⟨x, t⟩ − x₀ t)ᵏ` and their spanning stay.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace ClassicalAnalysis

/-- A product of powers of the variables is a monomial. -/
theorem prod_X_pow_eq_monomial_equivFunOnFinite {n : ℕ} (k : Fin n → ℕ) :
    (∏ i, MvPolynomial.X i ^ k i : MvPolynomial (Fin n) ℝ) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp

/-- **The multinomial theorem on the boundary**: `⟨t,x⟩^d = ∑_{|k|=d} (d!/k!) t^k x^k`. -/
theorem sum_smul_X_pow_eq_sum_monomial {n : ℕ} (t : Fin n → ℝ) (d : ℕ) :
    (∑ i, t i • MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ d =
      ∑ k ∈ Finset.piAntidiag Finset.univ d,
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, t i ^ k i) •
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hprod : (∏ i, (t i • MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k i) =
      MvPolynomial.C (∏ i, t i ^ k i) *
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
    rw [← prod_X_pow_eq_monomial_equivFunOnFinite, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, mul_pow, map_pow]
  rw [hprod, ← MvPolynomial.C_eq_natCast, ← mul_assoc, ← map_mul, ← MvPolynomial.smul_eq_C_mul]

/-- Evaluating the monomial `x^k` of an exponent function `k` at `t` gives `t^k`. -/
theorem eval_monomial_equivFunOnFinite {n : ℕ} (t : Fin n → ℝ) (k : Fin n → ℕ) (c : ℝ) :
    eval t (monomial (Finsupp.equivFunOnFinite.symm k) c) = c * ∏ i, t i ^ k i := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp

/-- The coefficient of `x^k` in `⟨t,x⟩^d` is the multinomial coefficient times `t^k`. -/
theorem coeff_sum_smul_X_pow {n : ℕ} (t : Fin n → ℝ) (d : ℕ) {k : Fin n → ℕ}
    (hk : k ∈ Finset.piAntidiag Finset.univ d) :
    ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d).coeff (Finsupp.equivFunOnFinite.symm k) =
      (Nat.multinomial Finset.univ k : ℝ) * ∏ i, t i ^ k i := by
  classical
  rw [sum_smul_X_pow_eq_sum_monomial, coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero,
    (Finsupp.equivFunOnFinite (α := Fin n) (M := ℕ)).symm.injective.eq_iff]
  simp only [Finset.sum_ite_eq', hk, ↓reduceIte]

/-- A linear functional vanishing on every `⟨t,x⟩^d` vanishes on every monomial of degree `d`:
`f(⟨t,x⟩^d) = ∑_{|k|=d} (d!/k!) f(x^k) t^k` is a polynomial in `t` vanishing on `ℝⁿ`, hence zero,
and its coefficients are the `f(x^k)` up to nonzero multinomial factors. -/
theorem dual_monomial_eq_zero_of_forall_sum_smul_X_pow {n d : ℕ}
    (f : Module.Dual ℝ (MvPolynomial (Fin n) ℝ))
    (hf : ∀ t : Fin n → ℝ, f ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) = 0)
    {k : Fin n → ℕ} (hk : k ∈ Finset.piAntidiag Finset.univ d) :
    f (monomial (Finsupp.equivFunOnFinite.symm k) 1) = 0 := by
  classical
  set P : MvPolynomial (Fin n) ℝ := ∑ j ∈ Finset.piAntidiag Finset.univ d,
      monomial (Finsupp.equivFunOnFinite.symm j)
        ((Nat.multinomial Finset.univ j : ℝ) * f (monomial (Finsupp.equivFunOnFinite.symm j) 1))
    with hP
  have hzero : P = 0 := by
    refine MvPolynomial.funext fun t => ?_
    rw [map_zero, ← hf t, sum_smul_X_pow_eq_sum_monomial, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_monomial_equivFunOnFinite, map_smul, smul_eq_mul]
    ring
  have hcoeff :=
    congrArg (fun q : MvPolynomial (Fin n) ℝ => q.coeff (Finsupp.equivFunOnFinite.symm k)) hzero
  have hzero0 : (0 : MvPolynomial (Fin n) ℝ).coeff (Finsupp.equivFunOnFinite.symm k) = 0 := by
    simp
  simp only [hP, coeff_sum, coeff_monomial, hzero0,
    (Finsupp.equivFunOnFinite (α := Fin n) (M := ℕ)).symm.injective.eq_iff,
    Finset.sum_ite_eq', hk, ↓reduceIte] at hcoeff
  have hmult : (Nat.multinomial Finset.univ k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos Finset.univ k).ne'
  exact (mul_eq_zero.mp hcoeff).resolve_left hmult

/-- **Every monomial of degree `d` is a real combination of `d`-th powers of linear forms.** -/
theorem monomial_mem_span_sum_smul_X_pow {n d : ℕ} {α : Fin n →₀ ℕ} (hα : α.degree = d) :
    monomial α (1 : ℝ) ∈ Submodule.span ℝ
      (Set.range fun t : Fin n → ℝ => (∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) := by
  classical
  by_contra hmem
  obtain ⟨f, hfx, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
  have hf : ∀ t : Fin n → ℝ, f ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) = 0 := by
    intro t
    have h : f ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) ∈
        (Submodule.span ℝ (Set.range fun t : Fin n → ℝ =>
          (∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨t, rfl⟩)
    rwa [hW, Submodule.mem_bot] at h
  have hk : (⇑α : Fin n → ℕ) ∈ Finset.piAntidiag Finset.univ d := by
    rw [Finset.mem_piAntidiag, ← Finsupp.degree_eq_sum, hα]
    exact ⟨rfl, fun i _ => Finset.mem_univ i⟩
  apply hfx
  have h := dual_monomial_eq_zero_of_forall_sum_smul_X_pow f hf hk
  rwa [Finsupp.equivFunOnFinite_symm_coe] at h

/-- `⟨t,x⟩^d` is homogeneous of degree `d`. -/
theorem isHomogeneous_sum_smul_X_pow {n : ℕ} (t : Fin n → ℝ) (d : ℕ) :
    ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d).IsHomogeneous d := by
  have h1 : (∑ i, t i • X i : MvPolynomial (Fin n) ℝ).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => by
      rw [smul_eq_C_mul]
      exact isHomogeneous_C_mul_X (t i) i
  simpa using h1.pow d

/-- A homogeneous polynomial of degree `d` lies in any real span containing the monomials of
degree `d`: it is the sum of its terms. -/
theorem mem_span_of_isHomogeneous_of_monomial_mem {n d : ℕ}
    {W : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hW : ∀ α : Fin n →₀ ℕ, α.degree = d → monomial α (1 : ℝ) ∈ W)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) : p ∈ W := by
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  have hdeg : α.degree = d := by
    rw [Finsupp.degree_apply]
    exact (hp.degree_eq_sum_deg_support hα).symm
  rw [show monomial α (p.coeff α) = p.coeff α • monomial α (1 : ℝ) by
    rw [smul_monomial, smul_eq_mul, mul_one]]
  exact W.smul_mem _ (hW α hdeg)

/-- **Powers of linear forms span the homogeneous polynomials**: over `ℝ`, the real homogeneous
polynomials of degree `d` in `n` variables are exactly the real linear combinations of the
`⟨t,x⟩^d`, `t ∈ ℝⁿ`. -/
theorem span_sum_smul_X_pow_eq_homogeneousSubmodule (n d : ℕ) :
    Submodule.span ℝ
        (Set.range fun t : Fin n → ℝ => (∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) =
      homogeneousSubmodule (Fin n) ℝ d := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun p hp =>
    mem_span_of_isHomogeneous_of_monomial_mem (fun α hα => monomial_mem_span_sum_smul_X_pow hα) hp
  rintro _ ⟨t, rfl⟩
  exact isHomogeneous_sum_smul_X_pow t d

/-- **Finitely many directions suffice**: a finite set `T ⊆ ℝⁿ` whose powers `⟨t,x⟩^d`,
`t ∈ T`, already span the homogeneous polynomials of degree `d`.  Each of the finitely many
monomials of degree `d` is a finite combination. -/
theorem exists_finset_span_sum_smul_X_pow_eq_homogeneousSubmodule (n d : ℕ) :
    ∃ T : Finset (Fin n → ℝ),
      Submodule.span ℝ
          ((fun t : Fin n → ℝ => (∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) '' ↑T) =
        homogeneousSubmodule (Fin n) ℝ d := by
  classical
  have hc : ∀ α : Fin n →₀ ℕ, ∃ c : (Fin n → ℝ) →₀ ℝ, α.degree = d →
      (c.sum fun t a => a • (∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) =
        monomial α 1 := by
    intro α
    by_cases hα : α.degree = d
    · obtain ⟨c, hc⟩ :=
        Finsupp.mem_span_range_iff_exists_finsupp.mp (monomial_mem_span_sum_smul_X_pow hα)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hα⟩
  choose c hc using hc
  refine ⟨(Finset.piAntidiag Finset.univ d).biUnion
    fun k => (c (Finsupp.equivFunOnFinite.symm k)).support, le_antisymm
      (Submodule.span_le.mpr ?_) fun p hp => mem_span_of_isHomogeneous_of_monomial_mem ?_ hp⟩
  · rintro _ ⟨t, -, rfl⟩
    exact isHomogeneous_sum_smul_X_pow t d
  · intro α hα
    have hk : (⇑α : Fin n → ℕ) ∈ Finset.piAntidiag Finset.univ d := by
      rw [Finset.mem_piAntidiag, ← Finsupp.degree_eq_sum, hα]
      exact ⟨rfl, fun i _ => Finset.mem_univ i⟩
    rw [← hc α hα, Finsupp.sum]
    refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨t, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⇑α, hk, ?_⟩), rfl⟩
    rwa [Finsupp.equivFunOnFinite_symm_coe]

/-- **`⟨t,x⟩^d` reproduces evaluation at `t`** for the Fischer inner product:
`⟨p, ⟨t,x⟩^d⟩ = d! p(t)` for `p` homogeneous of degree `d`, because the Fischer weight `k!` and
the multinomial coefficient `d!/k!` of `⟨t,x⟩^d` multiply to `d!`. -/
theorem fischerInner_sum_smul_X_pow {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (t : Fin n → ℝ) :
    fischerInner p ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) =
      (Nat.factorial d : ℝ) * eval t p := by
  classical
  rw [fischerInner, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hsum : ∑ i, α i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hp.degree_eq_sum_deg_support hα).symm
  have hk : (⇑α : Fin n → ℕ) ∈ Finset.piAntidiag Finset.univ d := by
    rw [Finset.mem_piAntidiag, hsum]
    exact ⟨rfl, fun i _ => Finset.mem_univ i⟩
  have hcoeff := coeff_sum_smul_X_pow t d hk
  rw [Finsupp.equivFunOnFinite_symm_coe] at hcoeff
  have hspec := Nat.multinomial_spec Finset.univ (⇑α : Fin n → ℕ)
  rw [hsum] at hspec
  have hprod : ∏ i ∈ α.support, t i ^ α i = ∏ i, t i ^ α i :=
    Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hcoeff, fischerWeight_eq_prod (s := Finset.univ) (Finset.subset_univ _), hprod,
    ← hspec]
  push_cast
  ring

/-- **Fischer duality**: a homogeneous polynomial of degree `d` Fischer-orthogonal to every
`⟨t,x⟩^d` is zero, since it vanishes at every `t`. -/
theorem eq_zero_of_forall_fischerInner_sum_smul_X_pow_eq_zero {n d : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d)
    (h : ∀ t : Fin n → ℝ, fischerInner p ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) = 0) :
    p = 0 := by
  refine MvPolynomial.funext fun t => ?_
  have ht := h t
  rw [fischerInner_sum_smul_X_pow hp t] at ht
  rw [map_zero]
  exact (mul_eq_zero.mp ht).resolve_left (by positivity)

end ClassicalAnalysis
