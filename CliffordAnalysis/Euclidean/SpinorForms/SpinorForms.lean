/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.Frame
public import CliffordAnalysis.Algebra.Frame

/-!
# Spinor-valued forms: `dx ∧ ·` and the contraction `∂_x ⌟ ·`

[DSS92, IV.1, pp. 359–366]: for a left module `S` over `Cl_{0,m}`, an `S`-valued form
`w = ∑_A w_A dx_A` on `ℝ^m` is the family of its coefficients `w_A ∈ S`, `A ⊆ {1, …, m}`, the
degree of `dx_A` being `|A|`. The invariant `1`-form `dx = ∑_i e_i dx_i` acts by
`dx ∧ w = ∑_{i, A} e_i w_A dx_i ∧ dx_A`, and the Dirac vector field `∂_x = ∑_i e_i ∂_{x_i}` by the
contraction `∂_x ⌟ w = ∑_{i, A} e_i w_A (∂_{x_i} ⌟ dx_A)` (Definition 1.5). With
`dx_i ∧ dx_A = (−1)^{|{a ∈ A : a < i}|} dx_{A ∪ {i}}` (`i ∉ A`) and
`∂_{x_i} ⌟ dx_B = (−1)^{|{b ∈ B : b < i}|} dx_{B ∖ {i}}` (`i ∈ B`), on coefficients:

`(dx ∧ w)_B = ∑_{i ∈ B} ε(i, B ∖ {i}) e_i w_{B∖{i}}`,
`(∂_x ⌟ w)_A = ∑_{i ∉ A} ε(i, A) e_i w_{A∪{i}}`,
`ε(i, A) = (−1)^{|{a ∈ A : a < i}|}`.

* `formSign`, `dxWedge`, `diracContract` — `ε(i, A)`, `dx ∧ ·`, `∂_x ⌟ ·`.
* `formSign_mul_self`, `commute_formSign`, `formSign_mul_formSign_insert` — the signs: `ε² = 1`,
  central, and `ε(i, A) ε(j, (A ∖ {j}) ∪ {i}) = −ε(j, A ∖ {j}) ε(i, A ∖ {j})` for `j ∈ A`, `i ∉ A`.
* `diracContract_dxWedge_one` — `∂_x ⌟ dx = −m` (the source's first example, p. 364).
* `diracContract_dxWedge_sub` — **Lemma 1.7**:
  `∂_x ⌟ (dx ∧ w) − dx ∧ (∂_x ⌟ w) = −(m − 2k) w` on the coefficients of degree `k`.

## Deviations from the source

The forms are constant-coefficient, i.e. the algebra at one point; the source's forms are smooth
families of these, and every statement here holds pointwise. A form is the family of all its
coefficients, of every degree, and Lemma 1.7 is stated coefficientwise, `k = |A|`.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

namespace CliffordAnalysis

variable {m : ℕ} {S : Type*} [AddCommGroup S] [Module (EuclideanCliffordAlgebra m) S]

/-- The generator `e_i` of `Cl_{0,m}`. -/
local notation "𝔢" i:max => CliffordAlgebra.ι (euclideanQuadraticForm _) (standardBasisVector i)

/-- The sign `ε(i, A) = (−1)^{|{a ∈ A : a < i}|}` of `dx_i ∧ dx_A = ε(i, A) dx_{A ∪ {i}}`. -/
def formSign (i : Fin m) (A : Finset (Fin m)) : EuclideanCliffordAlgebra m :=
  (-1) ^ (A.filter (· < i)).card

/-- **`dx ∧ w`**: `(dx ∧ w)_B = ∑_{i ∈ B} ε(i, B ∖ {i}) e_i w_{B∖{i}}`. -/
def dxWedge (w : Finset (Fin m) → S) (B : Finset (Fin m)) : S :=
  ∑ i ∈ B, (formSign i (B.erase i) * 𝔢 i) • w (B.erase i)

/-- **`∂_x ⌟ w`**: `(∂_x ⌟ w)_A = ∑_{i ∉ A} ε(i, A) e_i w_{A∪{i}}`. -/
def diracContract (w : Finset (Fin m) → S) (A : Finset (Fin m)) : S :=
  ∑ i ∈ univ \ A, (formSign i A * 𝔢 i) • w (insert i A)

theorem formSign_mul_self (i : Fin m) (A : Finset (Fin m)) : formSign i A * formSign i A = 1 := by
  rw [formSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem commute_formSign (i : Fin m) (A : Finset (Fin m)) (x : EuclideanCliffordAlgebra m) :
    Commute (formSign i A) x :=
  (Commute.neg_one_left x).pow_left _

/-- `ε(i, A ∪ {j}) = (−1)^{[j < i]} ε(i, A)` for `j ∉ A`. -/
theorem formSign_insert {i j : Fin m} {A : Finset (Fin m)} (hj : j ∉ A) :
    formSign i (insert j A) = (if j < i then -1 else 1) * formSign i A := by
  rw [formSign, formSign, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem fun h' => hj (mem_filter.1 h').1, pow_succ]
    exact ((Commute.neg_one_left _).eq).symm
  · rw [one_mul]

/-- **The sign identity behind Lemma 1.7**: for `j ∈ A`, `i ∉ A`,
`ε(i, A) ε(j, (A ∖ {j}) ∪ {i}) = −ε(j, A ∖ {j}) ε(i, A ∖ {j})`. -/
theorem formSign_mul_formSign_insert {i j : Fin m} {A : Finset (Fin m)} (hj : j ∈ A)
    (hi : i ∉ A) :
    formSign i A * formSign j (insert i (A.erase j)) =
      -(formSign j (A.erase j) * formSign i (A.erase j)) := by
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  have hA : A = insert j (A.erase j) := (insert_erase hj).symm
  have hiC : i ∉ A.erase j := fun h => hi (mem_of_mem_erase h)
  rw [show formSign i A = formSign i (insert j (A.erase j)) by rw [← hA]]
  rw [formSign_insert (notMem_erase j A), formSign_insert hiC]
  have hc : Commute (formSign i (A.erase j)) (if i < j then (-1 : EuclideanCliffordAlgebra m)
      else 1) := commute_formSign _ _ _
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ↓reduceIte, one_mul, neg_one_mul]
    rw [mul_neg, (commute_formSign i (A.erase j) _).eq]
  · simp only [h, not_lt_of_gt h, ↓reduceIte, one_mul, neg_one_mul]
    rw [neg_mul, (commute_formSign i (A.erase j) _).eq]

/-- `∂_x ⌟ dx = −m` ([DSS92, IV.1, Examples (1), p. 364]): `dx` has the coefficients
`dx_{{i}} = e_i`, and its contraction has the coefficient `−m` at `∅`. -/
theorem diracContract_dxWedge_one :
    diracContract (S := EuclideanCliffordAlgebra m)
      (dxWedge (m := m) (S := EuclideanCliffordAlgebra m)
        (fun A => if A = ∅ then (1 : EuclideanCliffordAlgebra m) else 0)) ∅ = -(m : _) := by
  simp only [diracContract, sdiff_empty, insert_empty]
  have h : ∀ i : Fin m, (formSign i (∅ : Finset (Fin m)) * 𝔢 i) •
      dxWedge (fun A => if A = ∅ then (1 : EuclideanCliffordAlgebra m) else 0) {i} = -1 := by
    intro i
    simp only [dxWedge, sum_singleton, erase_singleton, ↓reduceIte, formSign, filter_empty,
      card_empty, pow_zero, one_mul, smul_eq_mul, mul_one]
    exact gen_mul_gen_self i
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, mul_one]

/-- **Lemma 1.7** ([DSS92, IV.1, Lemma 1.7, p. 365]): on the coefficient of `dx_A`, `|A| = k`,
`∂_x ⌟ (dx ∧ w) − dx ∧ (∂_x ⌟ w) = −(m − 2k) w`. -/
theorem diracContract_dxWedge_sub (w : Finset (Fin m) → S) (A : Finset (Fin m)) :
    diracContract (dxWedge w) A - dxWedge (diracContract w) A =
      ((2 * A.card - m : ℤ) : EuclideanCliffordAlgebra m) • w A := by
  -- the expansion of `∂_x ⌟ (dx ∧ w)`
  have hYX : diracContract (dxWedge w) A =
      ∑ i ∈ univ \ A, ((-1 : EuclideanCliffordAlgebra m) • w A +
        ∑ j ∈ A, ((formSign i A * 𝔢 i) * (formSign j (insert i (A.erase j)) * 𝔢 j)) •
          w (insert i (A.erase j))) := by
    refine sum_congr rfl fun i hi => ?_
    have hiA : i ∉ A := (mem_sdiff.1 hi).2
    rw [dxWedge, sum_insert hiA, smul_add, erase_insert hiA, smul_smul, smul_sum]
    congr 1
    · congr 1
      rw [mul_assoc, ← mul_assoc (𝔢 i), ← (commute_formSign i A _).eq, mul_assoc,
        gen_mul_gen_self, ← mul_assoc, formSign_mul_self, one_mul]
    · refine sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := fun h => hiA (h ▸ hj)
      rw [erase_insert_of_ne hji.symm, smul_smul]
  -- the expansion of `dx ∧ (∂_x ⌟ w)`
  have hXY : dxWedge (diracContract w) A =
      ∑ j ∈ A, ((-1 : EuclideanCliffordAlgebra m) • w A +
        ∑ i ∈ univ \ A, ((formSign j (A.erase j) * 𝔢 j) * (formSign i (A.erase j) * 𝔢 i)) •
          w (insert i (A.erase j))) := by
    refine sum_congr rfl fun j hj => ?_
    have hsd : univ \ A.erase j = insert j (univ \ A) := by
      ext x
      by_cases hx : x = j
      · subst hx; simp [hj]
      · simp [hx]
    rw [diracContract, hsd, sum_insert (fun h => (mem_sdiff.1 h).2 hj), smul_add,
      insert_erase hj, smul_smul, smul_sum]
    congr 1
    · congr 1
      rw [mul_assoc, ← mul_assoc (𝔢 j), ← (commute_formSign j (A.erase j) _).eq, mul_assoc,
        gen_mul_gen_self, ← mul_assoc, formSign_mul_self, one_mul]
    · exact sum_congr rfl fun i _ => by rw [smul_smul]
  -- the cross terms agree
  have hcross : ∀ i ∈ univ \ A, ∀ j ∈ A,
      (formSign i A * 𝔢 i) * (formSign j (insert i (A.erase j)) * 𝔢 j) =
        (formSign j (A.erase j) * 𝔢 j) * (formSign i (A.erase j) * 𝔢 i) := by
    intro i hi j hj
    have hiA : i ∉ A := (mem_sdiff.1 hi).2
    have hij : i ≠ j := fun h => hiA (h ▸ hj)
    have h1 := formSign_mul_formSign_insert hj hiA
    calc (formSign i A * 𝔢 i) * (formSign j (insert i (A.erase j)) * 𝔢 j)
        = (formSign i A * formSign j (insert i (A.erase j))) * ((𝔢 i) * (𝔢 j)) := by
          rw [mul_assoc, ← mul_assoc (𝔢 i), (commute_formSign _ _ (𝔢 i)).eq.symm]
          simp only [mul_assoc]
      _ = (formSign j (A.erase j) * formSign i (A.erase j)) * ((𝔢 j) * (𝔢 i)) := by
          rw [h1, ι_standardBasisVector_mul_comm hij, neg_mul_neg]
      _ = (formSign j (A.erase j) * 𝔢 j) * (formSign i (A.erase j) * 𝔢 i) := by
          rw [mul_assoc, ← mul_assoc (formSign i (A.erase j)),
            (commute_formSign i (A.erase j) (𝔢 j)).eq]
          simp only [mul_assoc]
  rw [hYX, hXY, sum_add_distrib, sum_add_distrib, sum_comm (s := univ \ A) (t := A),
    sum_congr rfl fun j hj => sum_congr rfl fun i hi => by rw [hcross i hi j hj],
    sum_const, sum_const, card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
  have hcard : A.card ≤ m := (card_le_univ A).trans_eq (Fintype.card_fin m)
  rw [add_sub_add_right_eq_sub, ← Nat.cast_smul_eq_nsmul (EuclideanCliffordAlgebra m),
    ← Nat.cast_smul_eq_nsmul (EuclideanCliffordAlgebra m), smul_smul, smul_smul, ← sub_smul]
  congr 1
  rw [Nat.cast_sub hcard]
  push_cast
  simp only [mul_neg, mul_one, two_mul]
  abel

end CliffordAnalysis
