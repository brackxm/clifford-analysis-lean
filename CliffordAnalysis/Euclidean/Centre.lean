/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.MonomialProduct
public import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# The centre and the even subalgebra of `Cl_{0,n}`

[DSS92, I.1.7.2, I.1.8–1.9, pp. 63–68] for `p = 0`, `q = n`: the centre of `Cl_{0,n}` is `ℝ` for
even `n` (`center_eq_bot_of_even`) and `ℝ ⊕ ℝ e_N` for odd `n` (`mem_center_iff_of_odd`),
`e_N = e₁ ⋯ eₙ` the pseudoscalar.  Since `e_N² = (-1)^{n(n+1)/2}`
(`euclideanPseudoscalar_mul_self`), for odd `n` the centre is `ℝ ⊕ ℝ` when `n ≡ 3 (mod 4)` and
`≅ ℂ` when `n ≡ 1 (mod 4)`; in the first case `(1 ± e_N)/2` are central, idempotent, mutually
annihilating and sum to `1`
(`centralIdempotents_of_mod_four_eq_three`), splitting `Cl_{0,n}` into two two-sided ideals.

For even `n` the roles pass to the even subalgebra [DSS92, I.1.8.2, I.1.9.1]: `e_N` is even
(`euclideanPseudoscalar_mem_even`) and anticommutes with every vector
(`ι_mul_euclideanPseudoscalar_of_even`), hence commutes with `Cl⁺_{0,n}`, as it does for odd `n`,
being central (`commute_euclideanPseudoscalar_of_mem_even`). The commutant of the bivectors
`eᵢ eⱼ` is `ℝ ⊕ ℝ e_N` (`exists_eq_of_forall_commute_gen_mul_gen`), so the centre of `Cl⁺_{0,n}` is
`ℝ ⊕ ℝ e_N` for even `n` (`forall_commute_even_iff`) and `ℝ` for odd `n`, `e_N` being odd
(`forall_commute_even_iff_of_odd`). `e_N² = 1` for `n ≡ 0 (mod 4)` and `-1` for
`n ≡ 2 (mod 4)`, and in the first case `(1 ± e_N)/2` are central idempotents of `Cl⁺_{0,n}`
(`euclideanPseudoscalar_evenIdempotents`).

Against a `p`-vector `v`, `e_N v = (−1)^{p(n−1)} v e_N`
(`euclideanPseudoscalar_mul_eq_of_grade`). Simplicity and the two-sided ideals are in
`Euclidean/Ideals.lean`.

## The argument

A generator moves past a monomial with the sign `eᵢ e_S = (-1)^{|S ∖ {i}|} e_S eᵢ`
(`gen_mul_euclideanCliffordMonomial_eq`, from the multiplication table of
`Euclidean/MonomialProduct.lean`).  Conjugating `x = ∑ x_S e_S` by `eᵢ` multiplies `x_S` by that
sign, so `x` is central exactly when `|S ∖ {i}|` is even for every `i` and every `S` with
`x_S ≠ 0` (`mem_center_iff_forall_even`); an element commuting with the generators commutes with
every monomial, their ordered product.  The sets `S` with all `|S ∖ {i}|` even are `∅` and, for
odd `n`, `{1, …, n}` (`forall_even_card_erase_iff`).

## The even subalgebra

The even subalgebra of `Cl_{0,m+1}` is `≅ Cl_{0,m}` [DSS92, I.1.7.2, Theorem, p. 63]
(`euclideanEvenEquiv`): mathlib's `CliffordAlgebra.equivEven` gives `Cl(Q) ≅ Cl⁺(Q ⊕ −r²)`, and
`(v, r) ↦ (r, v)` is an isometry of `Q_m ⊕ −r²` onto `Q_{m+1}` (`euclideanEvenIsometry`), which
carries even parts onto even parts (`evenOdd_map_equivOfIsometry`).  A generator `e` goes to
`e₀ e'`, `e'` its shift (`euclideanEvenEquiv_ι`): the source's bivectors `f_l = e_j e_l`, `j = 0`,
up to order. So the even and the odd part of `Cl_{0,m+1}` both have dimension `2^m` [BDS82, 1.7]
(`finrank_even_euclideanQuadraticForm`, `finrank_evenOdd_one_euclideanQuadraticForm`).
-/

@[expose] public section

open Finset
open scoped symmDiff

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-- The generator `eᵢ = ι(εᵢ)`. -/
local notation "𝔢" i:max => CliffordAlgebra.ι (euclideanQuadraticForm _) (standardBasisVector i)

/-- `e_S eᵢ = (-1)^{[i ∈ S] + #{s ∈ S : i < s}} e_{S ∆ {i}}`. -/
theorem euclideanCliffordMonomial_mul_gen (s : Finset (Fin n)) (i : Fin n) :
    euclideanCliffordMonomial n s * (𝔢 i) =
      ((-1 : ℝ) ^ ((if i ∈ s then 1 else 0) + (s.filter (i < ·)).card)) •
        euclideanCliffordMonomial n (s ∆ {i}) := by
  rw [← euclideanCliffordMonomial_singleton, euclideanCliffordMonomial_mul,
    euclideanMonomialSign]
  congr 2
  have h1 : (s ∩ {i}).card = if i ∈ s then 1 else 0 := by
    split_ifs with h
    · rw [inter_singleton_of_mem h, card_singleton]
    · rw [inter_singleton_of_notMem h, card_empty]
  have h2 : ∑ x ∈ s, (({i} : Finset (Fin n)).filter (· < x)).card = (s.filter (i < ·)).card := by
    rw [card_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [filter_singleton]
    split_ifs <;> simp
  rw [h1, h2]

/-- `|S ∖ {i}| = #{s ∈ S : s < i} + #{s ∈ S : i < s}`. -/
theorem card_erase_eq_card_filter_lt_add (s : Finset (Fin n)) (i : Fin n) :
    (s.erase i).card = (s.filter (· < i)).card + (s.filter (i < ·)).card := by
  have : s.erase i = s.filter (· < i) ∪ s.filter (i < ·) := by
    ext x
    simp only [mem_erase, mem_union, mem_filter]
    constructor
    · rintro ⟨hx, hs⟩
      rcases lt_or_gt_of_ne hx with h | h
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨hs, h⟩
    · rintro (⟨hs, h⟩ | ⟨hs, h⟩)
      · exact ⟨h.ne, hs⟩
      · exact ⟨h.ne', hs⟩
  rw [this, card_union_of_disjoint (disjoint_filter.mpr fun x _ h h' => lt_asymm h h')]

/-- **Moving a generator past a monomial**: `eᵢ e_S = (-1)^{|S ∖ {i}|} e_S eᵢ`. -/
theorem gen_mul_euclideanCliffordMonomial_eq (i : Fin n) (s : Finset (Fin n)) :
    (𝔢 i) * euclideanCliffordMonomial n s =
      ((-1 : ℝ) ^ (s.erase i).card) • (euclideanCliffordMonomial n s * (𝔢 i)) := by
  rw [gen_mul_euclideanCliffordMonomial, euclideanCliffordMonomial_mul_gen, smul_smul,
    card_erase_eq_card_filter_lt_add, ← pow_add]
  congr 1
  rw [show (s.filter (· < i)).card + (s.filter (i < ·)).card +
      ((if i ∈ s then 1 else 0) + (s.filter (i < ·)).card) =
      ((s.filter (· < i)).card + if i ∈ s then 1 else 0) + 2 * (s.filter (i < ·)).card by ring,
    pow_add _ (_ + _) (2 * _), pow_mul, neg_one_sq, one_pow, mul_one]

/-- `eᵢ` and `e_S` commute exactly when `|S ∖ {i}|` is even. -/
theorem commute_gen_euclideanCliffordMonomial_iff (i : Fin n) (s : Finset (Fin n)) :
    Commute (𝔢 i) (euclideanCliffordMonomial n s) ↔ Even (s.erase i).card := by
  have hne : euclideanCliffordMonomial n s * (𝔢 i) ≠ 0 := by
    rw [← euclideanCliffordMonomial_singleton]
    exact ((euclideanCliffordMonomial_isUnit s).mul
      (euclideanCliffordMonomial_isUnit {i})).ne_zero
  rw [Commute, SemiconjBy, gen_mul_euclideanCliffordMonomial_eq, ← neg_one_pow_eq_one_iff_even
    (R := ℝ) (by norm_num)]
  constructor
  · intro h
    have h' : ((-1 : ℝ) ^ (s.erase i).card - 1) • (euclideanCliffordMonomial n s * (𝔢 i)) = 0 := by
      rw [sub_smul, h, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hne)
  · intro h
    rw [h, one_smul]

/-- An element commuting with every generator is central. -/
theorem mem_center_of_forall_commute_gen {x : EuclideanCliffordAlgebra n}
    (hx : ∀ i, Commute (𝔢 i) x) : x ∈ Subalgebra.center ℝ (EuclideanCliffordAlgebra n) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  rw [← (euclideanCliffordBasis n).sum_repr y]
  refine (Commute.sum_left _ _ _ fun s _ => ?_).eq
  refine Commute.smul_left ?_ _
  rw [euclideanCliffordBasis_eq_monomial, euclideanCliffordMonomial]
  exact Commute.list_prod_left _ _ fun z hz => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
    exact hx i

/-- **The centre, coefficientwise**: `x` is central exactly when every basis monomial `e_S` with
a nonzero coefficient commutes with every generator. -/
theorem mem_center_iff_forall_even (x : EuclideanCliffordAlgebra n) :
    x ∈ Subalgebra.center ℝ (EuclideanCliffordAlgebra n) ↔
      ∀ s, (euclideanCliffordBasis n).repr x s ≠ 0 → ∀ i, Even (s.erase i).card := by
  constructor
  · intro hx s hs i
    have hc : (𝔢 i) * x * (𝔢 i) = -x := by
      rw [Subalgebra.mem_center_iff.mp hx, mul_assoc, gen_mul_gen_self, mul_neg_one]
    have hsum : (𝔢 i) * x * (𝔢 i) =
        ∑ t, ((euclideanCliffordBasis n).repr x t * -(-1 : ℝ) ^ (t.erase i).card) •
          euclideanCliffordBasis n t := by
      conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr x]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun t _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, euclideanCliffordBasis_eq_monomial,
        gen_mul_euclideanCliffordMonomial_eq, smul_mul_assoc, mul_assoc, gen_mul_gen_self,
        mul_neg_one]
      simp only [smul_neg, smul_smul, mul_neg, neg_smul]
    have hcoeff := congrArg (fun y => (euclideanCliffordBasis n).repr y s) (hc.symm.trans hsum)
    simp only [map_neg, Finsupp.neg_apply, map_sum, map_smul, Module.Basis.repr_self,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hcoeff
    rw [← neg_one_pow_eq_one_iff_even (R := ℝ) (by norm_num)]
    have : (euclideanCliffordBasis n).repr x s * ((-1 : ℝ) ^ (s.erase i).card - 1) = 0 := by
      linear_combination hcoeff
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hs)
  · intro h
    refine mem_center_of_forall_commute_gen fun i => ?_
    rw [← (euclideanCliffordBasis n).sum_repr x]
    refine Commute.sum_right _ _ _ fun s _ => ?_
    by_cases hs : (euclideanCliffordBasis n).repr x s = 0
    · rw [hs, zero_smul]
      exact Commute.zero_right _
    · refine Commute.smul_right ?_ _
      rw [euclideanCliffordBasis_eq_monomial, commute_gen_euclideanCliffordMonomial_iff]
      exact h s hs i

/-- The monomials commuting with every generator are `1` and, for odd `n`, `e_N`. -/
theorem forall_even_card_erase_iff (s : Finset (Fin n)) :
    (∀ i, Even (s.erase i).card) ↔ s = ∅ ∨ (s = univ ∧ Odd n) := by
  constructor
  · intro h
    by_cases hs : s = ∅
    · exact Or.inl hs
    right
    obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr hs
    have hodd : Odd s.card := by
      have := h j
      rw [card_erase_of_mem hj] at this
      have hpos := card_pos.mpr ⟨j, hj⟩
      rcases this with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    have huniv : s = univ := by
      by_contra hne
      obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
        by_contra hall
        simp only [not_exists, not_not] at hall
        exact hne (eq_univ_of_forall hall)
      have := h i
      rw [erase_eq_of_notMem hi] at this
      exact Nat.not_even_iff_odd.mpr hodd this
    refine ⟨huniv, ?_⟩
    rw [huniv, card_univ, Fintype.card_fin] at hodd
    exact hodd
  · rintro (rfl | ⟨rfl, hn⟩) i
    · simp
    · rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      rcases hn with ⟨m, rfl⟩
      exact ⟨m, by omega⟩

/-- **The centre of `Cl_{0,n}`** [DSS92, I.1.8.1, p. 66], coefficientwise: `x` is central exactly
when its only nonzero coefficients are those of `1` and, for odd `n`, of `e_N`. -/
theorem mem_center_iff (x : EuclideanCliffordAlgebra n) :
    x ∈ Subalgebra.center ℝ (EuclideanCliffordAlgebra n) ↔
      ∀ s, (euclideanCliffordBasis n).repr x s ≠ 0 → s = ∅ ∨ (s = univ ∧ Odd n) := by
  rw [mem_center_iff_forall_even]
  exact forall_congr' fun s => imp_congr_right fun _ => forall_even_card_erase_iff s

/-- **For even `n` the centre of `Cl_{0,n}` is `ℝ`** [DSS92, I.1.8.1 (1), p. 66]. -/
theorem center_eq_bot_of_even (hn : Even n) :
    Subalgebra.center ℝ (EuclideanCliffordAlgebra n) = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  rw [Algebra.mem_bot]
  refine ⟨(euclideanCliffordBasis n).repr x ∅, ?_⟩
  have hz : ∀ s, s ≠ ∅ → (euclideanCliffordBasis n).repr x s = 0 := fun s hs => by
    by_contra h
    rcases (mem_center_iff x).mp hx s h with h' | ⟨-, h'⟩
    · exact hs h'
    · exact (Nat.not_odd_iff_even.mpr hn) h'
  conv_rhs => rw [← (euclideanCliffordBasis n).sum_repr x]
  rw [Finset.sum_eq_single ∅ (fun s _ hs => by rw [hz s hs, zero_smul])
    (fun h => absurd (mem_univ _) h), euclideanCliffordBasis_empty, Algebra.algebraMap_eq_smul_one]

/-- The pseudoscalar `e_N = e₁ ⋯ eₙ`. -/
abbrev euclideanPseudoscalar (n : ℕ) : EuclideanCliffordAlgebra n :=
  euclideanCliffordMonomial n univ

/-- For odd `n` the pseudoscalar `e_N` is central. -/
theorem euclideanPseudoscalar_mem_center (hn : Odd n) :
    euclideanPseudoscalar n ∈ Subalgebra.center ℝ (EuclideanCliffordAlgebra n) := by
  rw [mem_center_iff, euclideanPseudoscalar, ← euclideanCliffordBasis_eq_monomial]
  intro s hs
  rw [Module.Basis.repr_self, Finsupp.single_apply] at hs
  split_ifs at hs with h
  · exact Or.inr ⟨h.symm, hn⟩
  · exact absurd rfl hs

/-- **For odd `n` the centre of `Cl_{0,n}` is `ℝ ⊕ ℝ e_N`** [DSS92, I.1.8.1 (2), p. 66]. -/
theorem mem_center_iff_of_odd (hn : Odd n) (x : EuclideanCliffordAlgebra n) :
    x ∈ Subalgebra.center ℝ (EuclideanCliffordAlgebra n) ↔
      ∃ a b : ℝ, x = algebraMap ℝ _ a + b • euclideanPseudoscalar n := by
  constructor
  · intro hx
    have hne : (∅ : Finset (Fin n)) ≠ univ := by
      obtain ⟨m, rfl⟩ := hn
      exact fun h => (notMem_empty (0 : Fin (2 * m + 1))) (h ▸ mem_univ _)
    refine ⟨(euclideanCliffordBasis n).repr x ∅, (euclideanCliffordBasis n).repr x univ, ?_⟩
    conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr x]
    rw [Fintype.sum_eq_add ∅ univ hne fun s ⟨h1, h2⟩ => by
        by_contra h
        rcases (mem_center_iff x).mp hx s (fun h0 => h (by rw [h0, zero_smul])) with h' | ⟨h', -⟩
        · exact h1 h'
        · exact h2 h',
      euclideanCliffordBasis_empty, euclideanCliffordBasis_eq_monomial,
      Algebra.algebraMap_eq_smul_one]
  · rintro ⟨a, b, rfl⟩
    exact add_mem (Subalgebra.algebraMap_mem _ a)
      (Subalgebra.smul_mem _ (euclideanPseudoscalar_mem_center hn) b)

/-- `e_N² = (-1)^{n(n+1)/2}` [DSS92, (1.10), p. 68, for `p = 0`]. -/
theorem euclideanPseudoscalar_mul_self (n : ℕ) :
    euclideanPseudoscalar n * euclideanPseudoscalar n =
      ((-1 : ℝ) ^ (n * (n + 1) / 2)) • (1 : EuclideanCliffordAlgebra n) := by
  rw [euclideanCliffordMonomial_mul_self, card_univ, Fintype.card_fin,
    euclideanCliffordMonomial_sq_sign]

/-- For `n ≡ 3 (mod 4)`, `e_N² = 1` [DSS92, I.1.8.1, p. 67: `p − q ≡ 1 (mod 4)`]. -/
theorem euclideanPseudoscalar_mul_self_of_mod_four_eq_three (hn : n % 4 = 3) :
    euclideanPseudoscalar n * euclideanPseudoscalar n = 1 := by
  rw [euclideanPseudoscalar_mul_self]
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 3 := ⟨n / 4, by omega⟩
  rw [show (4 * m + 3) * (4 * m + 3 + 1) / 2 = 2 * ((4 * m + 3) * (m + 1)) by
      rw [show (4 * m + 3) * (4 * m + 3 + 1) = 2 * (2 * ((4 * m + 3) * (m + 1))) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)],
    pow_mul, neg_one_sq, one_pow, one_smul]

/-- For `n ≡ 1 (mod 4)`, `e_N² = -1` [DSS92, I.1.8.1, p. 67: `p − q ≡ 3 (mod 4)`], so the centre is
`≅ ℂ`. -/
theorem euclideanPseudoscalar_mul_self_of_mod_four_eq_one (hn : n % 4 = 1) :
    euclideanPseudoscalar n * euclideanPseudoscalar n = -1 := by
  rw [euclideanPseudoscalar_mul_self]
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 1 := ⟨n / 4, by omega⟩
  rw [show (4 * m + 1) * (4 * m + 1 + 1) / 2 = 2 * (4 * m * m + 3 * m) + 1 by
      rw [show (4 * m + 1) * (4 * m + 1 + 1) = 2 * (2 * (4 * m * m + 3 * m) + 1) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)],
    pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_smul]

/-- **The central idempotents** [DSS92, I.1.9, pp. 67–68]: for `n ≡ 3 (mod 4)`,
`u = (1 + e_N)/2` and `v = (1 − e_N)/2` are central, idempotent, mutually annihilating, and sum
to `1`; so `Cl_{0,n} = u Cl_{0,n} ⊕ v Cl_{0,n}`, the two-sided ideals of 1.9.2 (2). -/
theorem centralIdempotents_of_mod_four_eq_three (hn : n % 4 = 3) :
    let u : EuclideanCliffordAlgebra n := (1 / 2 : ℝ) • (1 + euclideanPseudoscalar n)
    let v : EuclideanCliffordAlgebra n := (1 / 2 : ℝ) • (1 - euclideanPseudoscalar n)
    u ∈ Subalgebra.center ℝ (EuclideanCliffordAlgebra n) ∧
      v ∈ Subalgebra.center ℝ (EuclideanCliffordAlgebra n) ∧
      u * u = u ∧ v * v = v ∧ u * v = 0 ∧ v * u = 0 ∧ u + v = 1 := by
  intro u v
  have hodd : Odd n := ⟨n / 4 * 2 + 1, by omega⟩
  have hN := euclideanPseudoscalar_mem_center hodd
  have hsq := euclideanPseudoscalar_mul_self_of_mod_four_eq_three hn
  refine ⟨Subalgebra.smul_mem _ (add_mem (one_mem _) hN) _,
    Subalgebra.smul_mem _ (sub_mem (one_mem _) hN) _, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [u, v, smul_mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    hsq] <;>
  module

/-! ### The even subalgebra -/

section Even

open CliffordAlgebra

/-- The isometry `(ℝ^m × ℝ, Q_m − r²) ≅ (ℝ^{m+1}, Q_{m+1})`, `(v, r) ↦ (r, v)`. -/
def euclideanEvenIsometry (m : ℕ) :
    (EquivEven.Q' (euclideanQuadraticForm m)).IsometryEquiv (euclideanQuadraticForm (m + 1)) where
  toLinearEquiv := (LinearEquiv.prodComm ℝ (Fin m → ℝ) ℝ).trans
    (Fin.consLinearEquiv ℝ fun _ : Fin (m + 1) => ℝ)
  map_app' x := by
    obtain ⟨v, r⟩ := x
    simp [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ]

/-- An isometry equivalence carries the even part onto the even part. -/
theorem evenOdd_map_equivOfIsometry {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] {Q₁ : QuadraticForm ℝ M₁} {Q₂ : QuadraticForm ℝ M₂}
    (e : Q₁.IsometryEquiv Q₂) (i : ZMod 2) :
    (evenOdd Q₁ i).map
        (equivOfIsometry e : CliffordAlgebra Q₁ →ₐ[ℝ] CliffordAlgebra Q₂).toLinearMap =
      evenOdd Q₂ i := by
  have hr : (LinearMap.range (ι Q₁)).map
      (equivOfIsometry e : CliffordAlgebra Q₁ →ₐ[ℝ] CliffordAlgebra Q₂).toLinearMap =
      LinearMap.range (ι Q₂) := by
    change (LinearMap.range (ι Q₁)).map (map e.toIsometry).toLinearMap = _
    rw [ι_range_map_map, show e.toIsometry.range = ⊤ from
      LinearMap.range_eq_top.mpr e.toLinearEquiv.surjective, Submodule.map_top]
  simp_rw [evenOdd, Submodule.map_iSup, Submodule.map_pow, hr]

/-- **The even subalgebra of `Cl_{0,m+1}` is `Cl_{0,m}`** [DSS92, I.1.7.2, Theorem, p. 63]. -/
noncomputable def euclideanEvenEquiv (m : ℕ) :
    EuclideanCliffordAlgebra m ≃ₐ[ℝ] CliffordAlgebra.even (euclideanQuadraticForm (m + 1)) :=
  (equivEven (euclideanQuadraticForm m)).trans
    (((equivOfIsometry (euclideanEvenIsometry m)).subalgebraMap _).trans
      (Subalgebra.equivOfEq _ _ (Subalgebra.toSubmodule_injective (by
        rw [Subalgebra.map_toSubmodule, even_toSubmodule, even_toSubmodule]
        exact evenOdd_map_equivOfIsometry _ 0))))

/-- The generator `e` of `Cl_{0,m}` goes to `e₀ e'`, `e'` its shift to the indices `1, …, m`:
the source's `f_l = e_j e_l` with `j = 0`, in the other order. -/
theorem euclideanEvenEquiv_ι (m : ℕ) (v : Fin m → ℝ) :
    (euclideanEvenEquiv m (ι (euclideanQuadraticForm m) v) : CliffordAlgebra _) =
      ι (euclideanQuadraticForm (m + 1)) (Fin.cons 1 0) *
        ι (euclideanQuadraticForm (m + 1)) (Fin.cons 0 v) := by
  change equivOfIsometry (euclideanEvenIsometry m)
    (toEven (euclideanQuadraticForm m) (ι _ v) : CliffordAlgebra _) = _
  rw [toEven_ι, map_mul, equivOfIsometry_apply, equivOfIsometry_apply]
  simp only [EquivEven.e0, EquivEven.v, LinearMap.comp_apply, LinearMap.inl_apply, map_apply_ι]
  rfl

/-- **`Cl⁺_{0,m+1}` has dimension `2^m`** [BDS82, 1.7, p. 5]. -/
theorem finrank_even_euclideanQuadraticForm (m : ℕ) :
    Module.finrank ℝ (CliffordAlgebra.even (euclideanQuadraticForm (m + 1))) = 2 ^ m := by
  rw [← (euclideanEvenEquiv m).toLinearEquiv.finrank_eq, finrank_euclideanCliffordAlgebra]

/-- **The odd part of `Cl_{0,m+1}` has dimension `2^m`** [BDS82, 1.7, p. 5]: it complements the
even part in the `2^{m+1}`-dimensional algebra. -/
theorem finrank_evenOdd_one_euclideanQuadraticForm (m : ℕ) :
    Module.finrank ℝ (evenOdd (euclideanQuadraticForm (m + 1)) 1) = 2 ^ m := by
  have : FiniteDimensional ℝ (EuclideanCliffordAlgebra (m + 1)) :=
    Module.Finite.of_basis (euclideanCliffordBasis (m + 1))
  have h := Submodule.finrank_add_eq_of_isCompl (evenOdd_isCompl (euclideanQuadraticForm (m + 1)))
  rw [← even_toSubmodule, Subalgebra.finrank_toSubmodule, finrank_even_euclideanQuadraticForm,
    finrank_euclideanCliffordAlgebra, pow_succ] at h
  omega

end Even

/-! ### The centre of the even subalgebra [DSS92, I.1.8.2, I.1.9.1] -/

section EvenCentre

open CliffordAlgebra

/-- For even `n`, every vector anticommutes with the pseudoscalar: `v e_N = −e_N v`. -/
theorem ι_mul_euclideanPseudoscalar_of_even (hn : Even n) (v : Fin n → ℝ) :
    ι (euclideanQuadraticForm n) v * euclideanPseudoscalar n =
      -(euclideanPseudoscalar n * ι (euclideanQuadraticForm n) v) := by
  have hgen : ∀ i : Fin n,
      (𝔢 i) * euclideanPseudoscalar n = -(euclideanPseudoscalar n * (𝔢 i)) := by
    intro i
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne'
    rw [gen_mul_euclideanCliffordMonomial_eq, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin, Odd.neg_one_pow (by
        obtain ⟨m, rfl⟩ := hn
        exact ⟨m - 1, by omega⟩), neg_one_smul]
  have hv : v = ∑ i, v i • standardBasisVector i := by
    funext j
    simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_mul_assoc, hgen i, mul_smul_comm, smul_neg]

/-- **`e_N` commutes with the even subalgebra** [DSS92, I.1.8.2 (1), p. 67]: for even `n` it
commutes with every product of two vectors, hence with all of `Cl⁺_{0,n}`; for odd `n` it is
central (`euclideanPseudoscalar_mem_center`). -/
theorem commute_euclideanPseudoscalar_of_mem_even {x : EuclideanCliffordAlgebra n}
    (hx : x ∈ CliffordAlgebra.even (euclideanQuadraticForm n)) :
    Commute (euclideanPseudoscalar n) x := by
  rcases Nat.even_or_odd n with hn | hn
  swap
  · exact ((Subalgebra.mem_center_iff.mp (euclideanPseudoscalar_mem_center hn)) x).symm
  rw [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule] at hx
  induction x, hx using even_induction with
  | algebraMap r => exact Algebra.commutes r _ |>.symm
  | add x y _ _ hx hy => exact hx.add_right hy
  | ι_mul_ι_mul a b x _ hx =>
      refine Commute.mul_right ?_ hx
      show euclideanPseudoscalar n * (ι _ a * ι _ b) = ι _ a * ι _ b * euclideanPseudoscalar n
      rw [mul_assoc (ι _ a), ι_mul_euclideanPseudoscalar_of_even hn b, mul_neg,
        ← mul_assoc (ι _ a), ι_mul_euclideanPseudoscalar_of_even hn a, neg_mul, neg_neg,
        mul_assoc]

/-- A product of `l.length` vectors has parity `l.length`. -/
theorem list_prod_map_ι_mem_evenOdd (l : List (Fin n → ℝ)) :
    (l.map (ι (euclideanQuadraticForm n))).prod ∈
      evenOdd (euclideanQuadraticForm n) (l.length : ZMod 2) := by
  induction l with
  | nil => simpa using SetLike.GradedOne.one_mem (A := evenOdd (euclideanQuadraticForm n))
  | cons v l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_comm]
      exact SetLike.mul_mem_graded (ι_mem_evenOdd_one _ v) ih

/-- `e_N` has the parity of `n`. -/
theorem euclideanPseudoscalar_mem_evenOdd :
    euclideanPseudoscalar n ∈ evenOdd (euclideanQuadraticForm n) (n : ZMod 2) := by
  have h := list_prod_map_ι_mem_evenOdd ((univ.sort (· ≤ ·)).map (standardBasisVector (n := n)))
  rwa [List.map_map, List.length_map, Finset.length_sort, card_univ, Fintype.card_fin] at h

/-- For even `n`, `e_N` is itself even. -/
theorem euclideanPseudoscalar_mem_even (hn : Even n) :
    euclideanPseudoscalar n ∈ CliffordAlgebra.even (euclideanQuadraticForm n) := by
  rw [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule, SetLike.mem_coe,
    ← (ZMod.natCast_eq_zero_iff_even).mpr hn]
  exact euclideanPseudoscalar_mem_evenOdd

/-- Conjugation by a generator, coefficientwise: `[eᵢ y eᵢ]_S = −(-1)^{|S ∖ {i}|} y_S`. -/
theorem repr_gen_mul_mul_gen (i : Fin n) (y : EuclideanCliffordAlgebra n) (s : Finset (Fin n)) :
    (euclideanCliffordBasis n).repr ((𝔢 i) * y * (𝔢 i)) s =
      -((-1 : ℝ) ^ (s.erase i).card * (euclideanCliffordBasis n).repr y s) := by
  have hsum : (𝔢 i) * y * (𝔢 i) =
      ∑ t, ((euclideanCliffordBasis n).repr y t * -(-1 : ℝ) ^ (t.erase i).card) •
        euclideanCliffordBasis n t := by
    conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr y]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, euclideanCliffordBasis_eq_monomial,
      gen_mul_euclideanCliffordMonomial_eq, smul_mul_assoc, mul_assoc, gen_mul_gen_self,
      mul_neg_one]
    simp only [smul_neg, smul_smul, mul_neg, neg_smul]
  rw [hsum]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- **The commutant of the bivectors** [DSS92, I.1.8.2, p. 67]: for `n ≥ 1`, an element commuting
with every `eᵢ eⱼ` is `a + b e_N`. A monomial `e_S` with `∅ ≠ S ≠ N` fails to commute with
`eᵢ eⱼ`, `i ∈ S`, `j ∉ S`. -/
theorem exists_eq_of_forall_commute_gen_mul_gen (hn : n ≠ 0) {x : EuclideanCliffordAlgebra n}
    (hx : ∀ i j, Commute ((𝔢 i) * (𝔢 j)) x) :
    ∃ a b : ℝ, x = algebraMap ℝ _ a + b • euclideanPseudoscalar n := by
  have key : ∀ s, (euclideanCliffordBasis n).repr x s ≠ 0 → s = ∅ ∨ s = univ := by
    intro s hs
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne.1
    obtain ⟨j, hj⟩ : ∃ j, j ∉ s := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hne.2 (eq_univ_of_forall hall)
    have hbiv : ((𝔢 i) * (𝔢 j)) * ((𝔢 j) * (𝔢 i)) = 1 := by
      rw [mul_assoc, ← mul_assoc (𝔢 j) (𝔢 j) (𝔢 i), gen_mul_gen_self, neg_one_mul, mul_neg,
        gen_mul_gen_self, neg_neg]
    have hc : (𝔢 i) * ((𝔢 j) * x * (𝔢 j)) * (𝔢 i) = x := by
      calc (𝔢 i) * ((𝔢 j) * x * (𝔢 j)) * (𝔢 i)
          = ((𝔢 i) * (𝔢 j)) * x * ((𝔢 j) * (𝔢 i)) := by simp only [mul_assoc]
        _ = x := by rw [(hx i j).eq, mul_assoc, hbiv, mul_one]
    have h := congrArg (fun y => (euclideanCliffordBasis n).repr y s) hc
    rw [repr_gen_mul_mul_gen, repr_gen_mul_mul_gen, card_erase_of_mem hi,
      erase_eq_of_notMem hj] at h
    obtain ⟨c, hc'⟩ : ∃ c, s.card = c + 1 := ⟨s.card - 1, by
      have := card_pos.mpr ⟨i, hi⟩
      omega⟩
    rw [hc', Nat.add_sub_cancel, pow_succ] at h
    have hsq : ((-1 : ℝ) ^ c) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    exact hs (by linear_combination (-1 / 2 : ℝ) * h -
      ((euclideanCliffordBasis n).repr x s / 2) * hsq)
  have hne : (∅ : Finset (Fin n)) ≠ univ := fun h =>
    (notMem_empty (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n)) (h ▸ mem_univ _)
  refine ⟨(euclideanCliffordBasis n).repr x ∅, (euclideanCliffordBasis n).repr x univ, ?_⟩
  conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr x]
  rw [Fintype.sum_eq_add ∅ univ hne fun s ⟨h1, h2⟩ => by
      by_contra h
      rcases key s (fun h0 => h (by rw [h0, zero_smul])) with h' | h'
      · exact h1 h'
      · exact h2 h',
    euclideanCliffordBasis_empty, euclideanCliffordBasis_eq_monomial,
    Algebra.algebraMap_eq_smul_one]

/-- `eᵢ eⱼ` is even. -/
theorem gen_mul_gen_mem_even (i j : Fin n) :
    (𝔢 i) * (𝔢 j) ∈ CliffordAlgebra.even (euclideanQuadraticForm n) := by
  rw [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule, SetLike.mem_coe]
  exact ι_mul_ι_mem_evenOdd_zero _ _ _

/-- **The centre of `Cl⁺_{0,n}` for even `n` is `ℝ ⊕ ℝ e_N`** [DSS92, I.1.8.2 (1), p. 67]:
an element commutes with all of `Cl⁺_{0,n}` exactly when it is `a + b e_N`. Stated for every
`n ≥ 1`, as the commutant of `Cl⁺_{0,n}` in `Cl_{0,n}`; for even `n`, `e_N` is even. -/
theorem forall_commute_even_iff (hn0 : n ≠ 0)
    (x : EuclideanCliffordAlgebra n) :
    (∀ y ∈ CliffordAlgebra.even (euclideanQuadraticForm n), Commute x y) ↔
      ∃ a b : ℝ, x = algebraMap ℝ _ a + b • euclideanPseudoscalar n := by
  constructor
  · exact fun h => exists_eq_of_forall_commute_gen_mul_gen hn0 fun i j =>
      (h _ (gen_mul_gen_mem_even i j)).symm
  · rintro ⟨a, b, rfl⟩ y hy
    exact (Algebra.commute_algebraMap_left a y).add_left
      ((commute_euclideanPseudoscalar_of_mem_even hy).smul_left b)

/-- **The centre of `Cl⁺_{0,n}` for odd `n` is `ℝ`** [DSS92, I.1.8.2 (2), p. 67]: an even
element commuting with all of `Cl⁺_{0,n}` is a scalar. The commutant `ℝ ⊕ ℝ e_N` of the
bivectors meets `Cl⁺_{0,n}` in `ℝ`, `e_N` being odd. -/
theorem forall_commute_even_iff_of_odd (hn : Odd n) {x : EuclideanCliffordAlgebra n}
    (hx : x ∈ CliffordAlgebra.even (euclideanQuadraticForm n)) :
    (∀ y ∈ CliffordAlgebra.even (euclideanQuadraticForm n), Commute x y) ↔
      ∃ a : ℝ, x = algebraMap ℝ _ a := by
  constructor
  · intro h
    have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn
    obtain ⟨a, b, rfl⟩ := exists_eq_of_forall_commute_gen_mul_gen hn0 fun i j =>
      (h _ (gen_mul_gen_mem_even i j)).symm
    refine ⟨a, ?_⟩
    rw [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule, SetLike.mem_coe] at hx
    have h0 : b • euclideanPseudoscalar n ∈ evenOdd (euclideanQuadraticForm n) 0 := by
      have := sub_mem hx (show algebraMap ℝ (EuclideanCliffordAlgebra n) a ∈ _ from
        one_le_evenOdd_zero _ (Submodule.algebraMap_mem a))
      rwa [add_sub_cancel_left] at this
    have h1 : b • euclideanPseudoscalar n ∈ evenOdd (euclideanQuadraticForm n) 1 := by
      have := euclideanPseudoscalar_mem_evenOdd (n := n)
      rw [(ZMod.natCast_eq_one_iff_odd).mpr hn] at this
      exact Submodule.smul_mem _ b this
    have hz := Submodule.disjoint_def.mp (evenOdd_isCompl (euclideanQuadraticForm n)).disjoint _
      h0 h1
    rcases smul_eq_zero.mp hz with hb | he
    · rw [hb, zero_smul, add_zero]
    · exact absurd he (euclideanCliffordMonomial_isUnit univ).ne_zero
  · rintro ⟨a, rfl⟩ y _
    exact Algebra.commute_algebraMap_left a y

/-- For `n ≡ 0 (mod 4)`, `e_N² = 1` [DSS92, (1.10) and I.1.9.1 (2)₂, p. 68]. The source's
I.1.8.2 (1), p. 67, assigns `Z⁺ ≅ 2ℝ` to `p − q ≡ 2 (mod 4)` and `Z⁺ ≅ ℂ` to `p − q ≡ 0`; by (1.10)
and I.1.9.1 the two are swapped, and for `p = 0`, `q = n` the split case is `n ≡ 0 (mod 4)`. -/
theorem euclideanPseudoscalar_mul_self_of_mod_four_eq_zero (hn : n % 4 = 0) :
    euclideanPseudoscalar n * euclideanPseudoscalar n = 1 := by
  rw [euclideanPseudoscalar_mul_self]
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
  rw [show 4 * m * (4 * m + 1) / 2 = 2 * (m * (4 * m + 1)) by
      rw [show 4 * m * (4 * m + 1) = 2 * (2 * (m * (4 * m + 1))) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)],
    pow_mul, neg_one_sq, one_pow, one_smul]

/-- For `n ≡ 2 (mod 4)`, `e_N² = -1` [DSS92, (1.10) and I.1.9.1 (2)₁, p. 68], so `e_N` is a
central complex structure on `Cl⁺_{0,n}`. -/
theorem euclideanPseudoscalar_mul_self_of_mod_four_eq_two (hn : n % 4 = 2) :
    euclideanPseudoscalar n * euclideanPseudoscalar n = -1 := by
  rw [euclideanPseudoscalar_mul_self]
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 2 := ⟨n / 4, by omega⟩
  rw [show (4 * m + 2) * (4 * m + 2 + 1) / 2 = 2 * (4 * m * m + 5 * m + 1) + 1 by
      rw [show (4 * m + 2) * (4 * m + 2 + 1) = 2 * (2 * (4 * m * m + 5 * m + 1) + 1) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)],
    pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_smul]

/-- **The central idempotents of `Cl⁺_{0,n}`, `n ≡ 0 (mod 4)`** [DSS92, I.1.9.1 (2)₂, p. 68]:
`p± = (1 ± e_N)/2` are even, commute with all of `Cl⁺_{0,n}`, are idempotent and orthogonal, and
sum to `1`; so `Cl⁺_{0,n} = p₊ Cl⁺_{0,n} ⊕ p₋ Cl⁺_{0,n}` splits as a product of two algebras. -/
theorem euclideanPseudoscalar_evenIdempotents (hn : n % 4 = 0) :
    let p : EuclideanCliffordAlgebra n := (1 / 2 : ℝ) • (1 + euclideanPseudoscalar n)
    let q : EuclideanCliffordAlgebra n := (1 / 2 : ℝ) • (1 - euclideanPseudoscalar n)
    p ∈ CliffordAlgebra.even (euclideanQuadraticForm n) ∧
      q ∈ CliffordAlgebra.even (euclideanQuadraticForm n) ∧
      (∀ x ∈ CliffordAlgebra.even (euclideanQuadraticForm n), Commute p x ∧ Commute q x) ∧
      p * p = p ∧ q * q = q ∧ p * q = 0 ∧ p + q = 1 := by
  intro p q
  have he : Even n := ⟨2 * (n / 4), by omega⟩
  have h2 := euclideanPseudoscalar_mul_self_of_mod_four_eq_zero hn
  have hmem := euclideanPseudoscalar_mem_even he
  refine ⟨Subalgebra.smul_mem _ (add_mem (one_mem _) hmem) _,
    Subalgebra.smul_mem _ (sub_mem (one_mem _) hmem) _, fun x hx => ?_, ?_, ?_, ?_, ?_⟩
  · have hc := commute_euclideanPseudoscalar_of_mem_even hx
    exact ⟨((Commute.one_left x).add_left hc).smul_left _,
      ((Commute.one_left x).sub_left hc).smul_left _⟩
  · simp only [p, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, h2]
    rw [smul_add, smul_add, smul_add]
    module
  · simp only [q, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, h2]
    module
  · simp only [p, q, smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, h2]
    module
  · simp only [p, q]
    module

/-- **The printed I.1.8.2 (1) fails** [DSS92, I.1.8.2 (1), p. 67]: it gives `Z⁺ ≅ 2ℝ = ℝ ⊕ ℝ` for
`p − q ≡ 2 (mod 4)`, but for `p = 0`, `q = n ≡ 2 (mod 4)` the centre `Z⁺ = ℝ ⊕ ℝ e_N` of `Cl⁺_{0,n}`
has no idempotent besides `0` and `1`, `e_N² = −1` making it `ℂ`. -/
theorem not_exists_evenCentre_idempotent_of_mod_four_eq_two (hn : n % 4 = 2) :
    ¬ ∃ z : EuclideanCliffordAlgebra n,
      (∀ y ∈ CliffordAlgebra.even (euclideanQuadraticForm n), Commute z y) ∧
        z * z = z ∧ z ≠ 0 ∧ z ≠ 1 := by
  rintro ⟨z, hz, hzz, h0, h1⟩
  have hne : (1 : EuclideanCliffordAlgebra n) ≠ 0 := by
    rw [← euclideanCliffordBasis_empty]
    exact (euclideanCliffordBasis n).ne_zero ∅
  have hs : ∀ c : ℝ, c • (1 : EuclideanCliffordAlgebra n) = 0 → c = 0 := fun c h =>
    (smul_eq_zero.mp h).resolve_right hne
  obtain ⟨a, b, rfl⟩ := (forall_commute_even_iff (by omega) z).mp hz
  have he := euclideanPseudoscalar_mul_self_of_mod_four_eq_two hn
  set e := euclideanPseudoscalar n
  rw [Algebra.algebraMap_eq_smul_one] at hzz h0 h1
  have hzz' : (a ^ 2 - b ^ 2 - a) • (1 : EuclideanCliffordAlgebra n) + (2 * a * b - b) • e = 0 := by
    rw [← sub_eq_zero.mpr hzz]
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, he]
    module
  by_cases hc : 2 * a * b - b = 0
  · rw [hc, zero_smul, add_zero] at hzz'
    have ha := hs _ hzz'
    rcases mul_eq_zero.mp (show b * (2 * a - 1) = 0 by linear_combination hc) with hb | ha'
    · rcases mul_eq_zero.mp (show a * (a - 1) = 0 by linear_combination ha + b * hb) with h | h
      · exact h0 (by rw [h, hb, zero_smul, zero_smul, add_zero])
      · exact h1 (by rw [sub_eq_zero.mp h, hb, zero_smul, add_zero, one_smul])
    · nlinarith [sq_nonneg b]
  · have hce : (2 * a * b - b) • e = (-(a ^ 2 - b ^ 2 - a)) • (1 : EuclideanCliffordAlgebra n) := by
      linear_combination (norm := module) hzz'
    set d := (2 * a * b - b)⁻¹ * -(a ^ 2 - b ^ 2 - a)
    have hed : e = d • 1 := by rw [mul_smul, ← hce, inv_smul_smul₀ hc]
    rw [hed, smul_mul_smul_comm, one_mul] at he
    have := hs (d * d + 1) (by rw [add_smul, he, one_smul, neg_add_cancel])
    nlinarith [mul_self_nonneg d]

end EvenCentre

/-! ### The pseudoscalar against `p`-vectors -/

section PseudoscalarGrade

/-- `e_N eᵢ = (−1)^{n−1} eᵢ e_N`. -/
theorem euclideanPseudoscalar_mul_gen (i : Fin n) :
    euclideanPseudoscalar n * (𝔢 i) = ((-1 : ℝ) ^ (n - 1)) • ((𝔢 i) * euclideanPseudoscalar n) := by
  have h := gen_mul_euclideanCliffordMonomial_eq i univ
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h
  rw [h, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- **`e_N e_A = (−1)^{#A (n−1)} e_A e_N`**: the pseudoscalar commutes with every monomial for odd
`n`, and for even `n` commutes or anticommutes with `e_A` as `#A` is even or odd. -/
theorem euclideanPseudoscalar_mul_euclideanCliffordMonomial (s : Finset (Fin n)) :
    euclideanPseudoscalar n * euclideanCliffordMonomial n s =
      ((-1 : ℝ) ^ (s.card * (n - 1))) •
        (euclideanCliffordMonomial n s * euclideanPseudoscalar n) := by
  have key : ∀ l : List (Fin n), euclideanPseudoscalar n * (l.map fun i => 𝔢 i).prod =
      ((-1 : ℝ) ^ (l.length * (n - 1))) •
        ((l.map fun i => 𝔢 i).prod * euclideanPseudoscalar n) := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
        rw [List.map_cons, List.prod_cons, ← mul_assoc, euclideanPseudoscalar_mul_gen,
          smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul, List.length_cons, ← pow_add,
          mul_assoc, add_mul, one_mul, add_comm]
  simpa [euclideanCliffordMonomial] using key (s.sort (· ≤ ·))

/-- **`e_N v = (−1)^{p(n−1)} v e_N` for a `p`-vector `v`.** -/
theorem euclideanPseudoscalar_mul_eq_of_grade {v : EuclideanCliffordAlgebra n} {p : ℕ}
    (hv : ∀ S, (euclideanCliffordBasis n).repr v S ≠ 0 → S.card = p) :
    euclideanPseudoscalar n * v = ((-1 : ℝ) ^ (p * (n - 1))) • (v * euclideanPseudoscalar n) := by
  conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr v]
  conv_rhs => rw [← (euclideanCliffordBasis n).sum_repr v]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : (euclideanCliffordBasis n).repr v S = 0
  · simp [h]
  · rw [mul_smul_comm, smul_mul_assoc, euclideanCliffordBasis_eq_monomial,
      euclideanPseudoscalar_mul_euclideanCliffordMonomial, hv S h, smul_comm]

end PseudoscalarGrade

end CliffordAnalysis
