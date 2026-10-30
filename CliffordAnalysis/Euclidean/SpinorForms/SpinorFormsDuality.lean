/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsDecomposition
public import Mathlib.Tactic.LinearCombination

/-!
# The decomposition of `(m − k)`-forms and `ℰ^{m−k,k}`

[DSS92, IV.1, Theorem 1.4, p. 363; Theorem 1.6, p. 365]: for `2k ≤ m` every `(m − k)`-form is
uniquely `∑_{j ≤ k} (dx)^{m−k−j} p_j` with `p_j ∈ ℰ^{j,j}`, and
`ℰ^{m−k,k} = (dx)^{m−2k} ℰ^{k,k}` is the kernel of `(∂_x ⌟)^{m−2k+1}` on `(m − k)`-forms.

The surjectivity of `(dx)^{m−2k}` onto `(m − k)`-forms comes from a duality exchanging the two
operators: `(⋆w)_A = σ(A) w_{A^c}`, with `σ(A) = (−1)^{|{(a, b) ∈ A × A^c : b < a}|}` the sign of
`dx_A ∧ dx_{A^c} = σ(A) dx_1 ∧ ⋯ ∧ dx_m`, satisfies `∂_x ⌟ ⋆w = (−1)^{|A|} ⋆(dx ∧ w)` and
`dx ∧ ⋆w = (−1)^{|B|−1} ⋆(∂_x ⌟ w)` coefficientwise, so that `⋆` carries the surjectivity of
`(∂_x ⌟)^{m−2k}` onto `k`-forms (`exists_diracContract_iterate_eq`) to that of `(dx)^{m−2k}`.

* `hodgeExp`, `hodgeSign`, `formStar`, `formStarInv`, `formStar_formStarInv`,
  `hodgeSign_mul_self`, `commute_hodgeSign` — `σ`, `⋆`, and a right inverse.
* `hodgeExp_insert`, `formSignZ`, `hodgeSignZ`, `formSign_eq_cast`, `hodgeSign_eq_cast`,
  `hodgeSignZ_mul_self`, `formSignZ_mul_hodgeSignZ_insert`, `mul_gen_mul_intCast` — the sign
  identity `ε(i, A) σ(A ∪ {i}) = (−1)^{|A|} σ(A) ε(i, A^c ∖ {i})` for `i ∉ A`, in integers.
* `diracContract_formStar`, `dxWedge_formStar` — the duality relations.
* `dxWedge_iterate_sum`, `diracContract_iterate_sum`, `isHomogeneousForm_formStar`,
  `isHomogeneousForm_formStarInv`, `formStar_diracContract_of_isHomogeneousForm`,
  `exists_formStar_diracContract_iterate` —
  `⋆` maps `l`-forms to `(m − l)`-forms and `⋆ (∂_x ⌟)^n v = ± (dx)^n ⋆v`.
* `exists_dxWedge_iterate_eq` — every `(m − k)`-form, `2k ≤ m`, is `(dx)^{m−2k} v`, `v` a `k`-form.
* `exists_lefschetz_decomposition_compl`, `lefschetz_decomposition_compl_unique` —
  **Theorem 1.4 for `(m − k)`-forms**.
* `exists_dxWedge_iterate_primitive_iff_diracContract_iterate` — **Theorem 1.6, first
  statement**: an `(m − k)`-form is in `ℰ^{m−k,k} = (dx)^{m−2k} ℰ^{k,k}` exactly when
  `(∂_x ⌟)^{m−2k+1} w = 0`.
* `diracContract_iterate_dxWedge_iterate_ne_zero` — **the printed exponent fails**: for a nonzero
  primitive `k`-form `p`, `2k < m`, `(∂_x ⌟)^{m−2k−1} (dx)^{m−2k} p ≠ 0`.

## Deviations from the source

The source's proof of Theorem 1.4 for `(m − k)`-forms rests on Lemma 1.3 and dimensions; here the
duality `⋆` replaces the dimension count, for forms at one point with values in any left
`Cl_{0,m}`-module. The source prints the exponent of Theorem 1.6 as `m − 2k − 1`; the kernel of
`(∂_x ⌟)^{m−2k+1}` is the one that is `(dx)^{m−2k} ℰ^{k,k}`, since `(∂_x ⌟)^{m−2k}` maps
`(dx)^{m−2k} p` to a nonzero multiple of `p`.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

namespace CliffordAnalysis

variable {m : ℕ} {S : Type*} [AddCommGroup S] [Module (EuclideanCliffordAlgebra m) S]

/-- The generator `e_i` of `Cl_{0,m}`. -/
local notation "𝔢" i:max => CliffordAlgebra.ι (euclideanQuadraticForm _) (standardBasisVector i)

/-- The exponent `|{(a, b) ∈ A × A^c : b < a}|` of `σ(A)`. -/
def hodgeExp (A : Finset (Fin m)) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ Aᶜ, if b < a then 1 else 0

/-- The sign `σ(A)` of `dx_A ∧ dx_{A^c} = σ(A) dx_1 ∧ ⋯ ∧ dx_m`. -/
def hodgeSign (A : Finset (Fin m)) : EuclideanCliffordAlgebra m :=
  (-1) ^ hodgeExp A

/-- **The duality** `(⋆w)_A = σ(A) w_{A^c}`. -/
def formStar (w : Finset (Fin m) → S) (A : Finset (Fin m)) : S :=
  hodgeSign A • w Aᶜ

/-- A right inverse of `⋆`: `(⋆⁻¹w)_A = σ(A^c) w_{A^c}`. -/
def formStarInv (w : Finset (Fin m) → S) (A : Finset (Fin m)) : S :=
  hodgeSign Aᶜ • w Aᶜ

theorem hodgeSign_mul_self (A : Finset (Fin m)) : hodgeSign A * hodgeSign A = 1 := by
  rw [hodgeSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem commute_hodgeSign (A : Finset (Fin m)) (x : EuclideanCliffordAlgebra m) :
    Commute (hodgeSign A) x :=
  (Commute.neg_one_left x).pow_left _

theorem formStar_formStarInv (w : Finset (Fin m) → S) : formStar (formStarInv w) = w := by
  funext A
  rw [formStar, formStarInv, compl_compl, smul_smul, hodgeSign_mul_self, one_smul]

/-- The exponent identity behind `formSign_mul_hodgeSign_insert`. -/
theorem hodgeExp_insert {i : Fin m} {A : Finset (Fin m)} (hi : i ∉ A) :
    A.card + hodgeExp A + (∑ b ∈ Aᶜ.erase i, if b < i then 1 else 0) =
      (∑ a ∈ A, if a < i then 1 else 0) + hodgeExp (insert i A) +
        2 * ∑ a ∈ A, if i < a then 1 else 0 := by
  have hiC : i ∈ Aᶜ := mem_compl.2 hi
  have hC : Aᶜ = insert i (Aᶜ.erase i) := (insert_erase hiC).symm
  have hnC : i ∉ Aᶜ.erase i := notMem_erase i _
  have h1 : hodgeExp (insert i A) = (∑ b ∈ Aᶜ.erase i, if b < i then 1 else 0) +
      ∑ a ∈ A, ∑ b ∈ Aᶜ.erase i, if b < a then 1 else 0 := by
    rw [hodgeExp, compl_insert, sum_insert hi]
  have h2 : hodgeExp A = ∑ a ∈ A, ((if i < a then 1 else 0) +
      ∑ b ∈ Aᶜ.erase i, if b < a then 1 else 0) := by
    rw [hodgeExp]
    refine sum_congr rfl fun a _ => ?_
    conv_lhs => rw [hC]
    rw [sum_insert hnC]
  have h3 : A.card = ∑ a ∈ A, ((if a < i then 1 else 0) + if i < a then 1 else 0) := by
    rw [card_eq_sum_ones]
    refine sum_congr rfl fun a ha => ?_
    have hai : a ≠ i := fun h => hi (h ▸ ha)
    rcases lt_or_gt_of_ne hai with h | h <;> simp [h, not_lt_of_gt h]
  rw [h1, h2, h3]
  simp only [sum_add_distrib]
  ring

/-- The integer sign `ε(i, A)`. -/
def formSignZ (i : Fin m) (A : Finset (Fin m)) : ℤ := (-1) ^ (A.filter (· < i)).card

/-- The integer sign `σ(A)`. -/
def hodgeSignZ (A : Finset (Fin m)) : ℤ := (-1) ^ hodgeExp A

theorem formSign_eq_cast (i : Fin m) (A : Finset (Fin m)) :
    formSign i A = ((formSignZ i A : ℤ) : EuclideanCliffordAlgebra m) := by
  simp [formSign, formSignZ]

theorem hodgeSign_eq_cast (A : Finset (Fin m)) :
    hodgeSign A = ((hodgeSignZ A : ℤ) : EuclideanCliffordAlgebra m) := by
  simp [hodgeSign, hodgeSignZ]

theorem hodgeSignZ_mul_self (A : Finset (Fin m)) : hodgeSignZ A * hodgeSignZ A = 1 := by
  rw [hodgeSignZ, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- **The sign identity**: for `i ∉ A`,
`ε(i, A) σ(A ∪ {i}) = (−1)^{|A|} σ(A) ε(i, A^c ∖ {i})`. -/
theorem formSignZ_mul_hodgeSignZ_insert {i : Fin m} {A : Finset (Fin m)} (hi : i ∉ A) :
    formSignZ i A * hodgeSignZ (insert i A) =
      (-1) ^ A.card * (hodgeSignZ A * formSignZ i (Aᶜ.erase i)) := by
  have h := hodgeExp_insert hi
  simp only [formSignZ, hodgeSignZ, card_filter]
  rw [← pow_add, ← pow_add, ← pow_add, ← add_assoc, h, pow_add _ (_ + _) (2 * _), pow_mul,
    neg_one_sq, one_pow, mul_one]

/-- A sign `t` (an integer) commutes past `e_i`: `(s e_i) t = (s t) e_i`. -/
theorem mul_gen_mul_intCast (s : EuclideanCliffordAlgebra m) (i : Fin m) (t : ℤ) :
    (s * 𝔢 i) * (t : EuclideanCliffordAlgebra m) = (s * t) * 𝔢 i := by
  rw [mul_assoc, (Int.cast_commute t (𝔢 i)).eq.symm, mul_assoc]

/-- **`∂_x ⌟ ⋆w = (−1)^{|A|} ⋆(dx ∧ w)`** on the coefficient of `dx_A`. -/
theorem diracContract_formStar (w : Finset (Fin m) → S) (A : Finset (Fin m)) :
    diracContract (formStar w) A = ((-1) ^ A.card : EuclideanCliffordAlgebra m) •
      formStar (dxWedge w) A := by
  rw [diracContract, formStar, dxWedge, ← compl_eq_univ_sdiff, smul_sum, smul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hiA : i ∉ A := mem_compl.1 hi
  rw [formStar, compl_insert, smul_smul, smul_smul, smul_smul]
  congr 1
  have h := congrArg (fun z : ℤ => (z : EuclideanCliffordAlgebra m))
    (formSignZ_mul_hodgeSignZ_insert hiA)
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  rw [hodgeSign_eq_cast, hodgeSign_eq_cast, formSign_eq_cast, formSign_eq_cast,
    mul_gen_mul_intCast, h]
  simp only [mul_assoc]

/-- **`dx ∧ ⋆w = (−1)^{|B|−1} ⋆(∂_x ⌟ w)`** on the coefficient of `dx_B`. -/
theorem dxWedge_formStar (w : Finset (Fin m) → S) (B : Finset (Fin m)) :
    dxWedge (formStar w) B = ((-1) ^ (B.card - 1) : EuclideanCliffordAlgebra m) •
      formStar (diracContract w) B := by
  rw [dxWedge, formStar, diracContract, smul_sum, smul_sum,
    show univ \ Bᶜ = B by rw [← compl_eq_univ_sdiff, compl_compl]]
  refine sum_congr rfl fun i hi => ?_
  have hiA : i ∉ B.erase i := notMem_erase i B
  have h := formSignZ_mul_hodgeSignZ_insert hiA
  rw [insert_erase hi, compl_erase, erase_insert (notMem_compl.2 hi), card_erase_of_mem hi] at h
  have hs : formSignZ i (B.erase i) * hodgeSignZ (B.erase i) =
      (-1) ^ (B.card - 1) * (hodgeSignZ B * formSignZ i Bᶜ) := by
    linear_combination (hodgeSignZ B * hodgeSignZ (B.erase i)) * h -
      (formSignZ i (B.erase i) * hodgeSignZ (B.erase i)) * hodgeSignZ_mul_self B +
      ((-1) ^ (B.card - 1) * hodgeSignZ B * formSignZ i Bᶜ) * hodgeSignZ_mul_self (B.erase i)
  rw [formStar, compl_erase, smul_smul, smul_smul, smul_smul]
  congr 1
  have h' := congrArg (fun z : ℤ => (z : EuclideanCliffordAlgebra m)) hs
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at h'
  rw [hodgeSign_eq_cast, hodgeSign_eq_cast, formSign_eq_cast, formSign_eq_cast,
    mul_gen_mul_intCast, h']
  simp only [mul_assoc]

theorem dxWedge_iterate_sum {ι : Type*} (s : Finset ι) (f : ι → Finset (Fin m) → S) (n : ℕ) :
    dxWedge^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, dxWedge^[n] (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, dxWedge_sum]
    exact sum_congr rfl fun _ _ => (Function.iterate_succ_apply' _ _ _).symm

theorem diracContract_iterate_sum {ι : Type*} (s : Finset ι) (f : ι → Finset (Fin m) → S)
    (n : ℕ) : diracContract^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, diracContract^[n] (f i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, diracContract_sum]
    exact sum_congr rfl fun _ _ => (Function.iterate_succ_apply' _ _ _).symm

/-- `⋆` maps `l`-forms to `(m − l)`-forms. -/
theorem isHomogeneousForm_formStar {l : ℕ} {w : Finset (Fin m) → S} (hw : IsHomogeneousForm l w) :
    IsHomogeneousForm (m - l) (formStar w) := fun A hA => by
  have hc := card_compl A
  have := (card_le_univ A).trans_eq (Fintype.card_fin m)
  rw [Fintype.card_fin] at hc
  rw [formStar, hw Aᶜ (by omega), smul_zero]

/-- `⋆⁻¹` maps `(m − l)`-forms to `l`-forms. -/
theorem isHomogeneousForm_formStarInv {l : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm (m - l) w)
    (hl : l ≤ m) : IsHomogeneousForm l (formStarInv w) := fun A hA => by
  have hc := card_compl A
  have := (card_le_univ A).trans_eq (Fintype.card_fin m)
  rw [Fintype.card_fin] at hc
  rw [formStarInv, hw Aᶜ (by omega), smul_zero]

/-- For an `(l + 1)`-form `v`, `⋆(∂_x ⌟ v) = (−1)^{m−l−1} dx ∧ ⋆v`. -/
theorem formStar_diracContract_of_isHomogeneousForm {l : ℕ} {v : Finset (Fin m) → S}
    (hv : IsHomogeneousForm (l + 1) v) (hl : l + 1 ≤ m) :
    formStar (diracContract v) = ((-1 : ℤ) ^ (m - l - 1)) • dxWedge (formStar v) := by
  funext B
  rw [Pi.smul_apply]
  by_cases hB : B.card = m - l
  · rw [dxWedge_formStar, hB, ← Int.cast_smul_eq_zsmul (EuclideanCliffordAlgebra m), smul_smul,
      show m - l - 1 = m - l - 1 from rfl]
    push_cast
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  · have h1 : IsHomogeneousForm (m - l) (dxWedge (formStar v)) := by
      have := isHomogeneousForm_dxWedge (isHomogeneousForm_formStar hv)
      rwa [show m - (l + 1) + 1 = m - l by omega] at this
    have h2 : IsHomogeneousForm (m - l) (formStar (diracContract v)) :=
      isHomogeneousForm_formStar (isHomogeneousForm_diracContract hv)
    rw [h1 B hB, h2 B hB, smul_zero]

/-- `⋆ (∂_x ⌟)^n v = s (dx)^n ⋆v` for an `l`-form `v`, `n ≤ l`, with an integer `s`. -/
theorem exists_formStar_diracContract_iterate {l : ℕ} {v : Finset (Fin m) → S}
    (hv : IsHomogeneousForm l v) (hl : l ≤ m) :
    ∀ n ≤ l, ∃ s : ℤ, formStar (diracContract^[n] v) = s • dxWedge^[n] (formStar v)
  | 0, _ => ⟨1, by simp⟩
  | n + 1, hn => by
    obtain ⟨s, hs⟩ := exists_formStar_diracContract_iterate hv hl n (by omega)
    have hh := isHomogeneousForm_diracContract_iterate hv n (by omega)
    rw [show l - n = (l - n - 1) + 1 by omega] at hh
    refine ⟨(-1 : ℤ) ^ (m - (l - n - 1) - 1) * s, ?_⟩
    rw [Function.iterate_succ_apply', formStar_diracContract_of_isHomogeneousForm hh (by omega), hs,
      dxWedge_zsmul, smul_smul, ← Function.iterate_succ_apply' dxWedge n]

/-- **`(dx)^{m−2k}` is onto the `(m − k)`-forms**: every `(m − k)`-form, `2k ≤ m`, is
`(dx)^{m−2k} v` for a `k`-form `v`. -/
theorem exists_dxWedge_iterate_eq {k : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm (m - k) w) (hk : 2 * k ≤ m) :
    ∃ v : Finset (Fin m) → S, IsHomogeneousForm k v ∧ dxWedge^[m - 2 * k] v = w := by
  obtain ⟨v', hv', hv'eq⟩ :=
    exists_diracContract_iterate_eq (isHomogeneousForm_formStarInv hw (by omega)) hk
  obtain ⟨s, hs⟩ := exists_formStar_diracContract_iterate hv' (by omega) (m - 2 * k) (by omega)
  refine ⟨s • formStar v', fun A hA => ?_, ?_⟩
  · have := isHomogeneousForm_formStar hv'
    rw [show m - (m - k) = k by omega] at this
    rw [Pi.smul_apply, this A hA, smul_zero]
  · rw [dxWedge_iterate_zsmul, ← hs, hv'eq, formStar_formStarInv]

/-- **Theorem 1.4 for `(m − k)`-forms, existence** ([DSS92, IV.1, Theorem 1.4, p. 363]): for
`2k ≤ m`, every `(m − k)`-form is `∑_{j ≤ k} (dx)^{m−k−j} p_j` with `p_j` primitive `j`-forms. -/
theorem exists_lefschetz_decomposition_compl {k : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm (m - k) w) (hk : 2 * k ≤ m) :
    ∃ p : ℕ → Finset (Fin m) → S, (∀ j ≤ k, IsPrimitiveForm j (p j)) ∧
      w = ∑ j ∈ range (k + 1), dxWedge^[m - k - j] (p j) := by
  obtain ⟨v, hv, rfl⟩ := exists_dxWedge_iterate_eq hw hk
  obtain ⟨p, hp, rfl⟩ := exists_lefschetz_decomposition hv hk
  refine ⟨p, hp, ?_⟩
  rw [dxWedge_iterate_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [← Function.iterate_add_apply, show m - 2 * k + (k - j) = m - k - j by
    have := mem_range.1 hj; omega]

/-- **Theorem 1.4 for `(m − k)`-forms, uniqueness**: if `∑_{j ≤ k} (dx)^{m−k−j} p_j = 0` with
`p_j` primitive `j`-forms, `2k ≤ m`, every `p_j` vanishes. -/
theorem lefschetz_decomposition_compl_unique {k : ℕ} {p : ℕ → Finset (Fin m) → S}
    (hp : ∀ j ≤ k, IsPrimitiveForm j (p j)) (hk : 2 * k ≤ m)
    (h : ∑ j ∈ range (k + 1), dxWedge^[m - k - j] (p j) = 0) : ∀ j ≤ k, p j = 0 := by
  have hsum : ∑ j ∈ range (k + 1), dxWedge^[m - k - j] (p j) =
      dxWedge^[m - 2 * k] (∑ j ∈ range (k + 1), dxWedge^[k - j] (p j)) := by
    rw [dxWedge_iterate_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [← Function.iterate_add_apply, show m - 2 * k + (k - j) = m - k - j by
      have := mem_range.1 hj; omega]
  have ht : IsHomogeneousForm k (∑ j ∈ range (k + 1), dxWedge^[k - j] (p j)) :=
    isHomogeneousForm_sum _ fun j hj => by
      have h1 := isHomogeneousForm_dxWedge_iterate (hp j (by have := mem_range.1 hj; omega)).1
          (k - j)
      rwa [show j + (k - j) = k by have := mem_range.1 hj; omega] at h1
  rw [hsum] at h
  exact lefschetz_decomposition_unique hp hk (eq_zero_of_dxWedge_iterate_eq_zero k _ ht hk h)

/-- `(∂_x ⌟)^{n+1} (dx)^n p = 0` for a primitive form `p`. -/
private theorem diracContract_iterate_succ_dxWedge_iterate {j n : ℕ} {p : Finset (Fin m) → S}
    (hp : IsPrimitiveForm j p) : diracContract^[n + 1] (dxWedge^[n] p) = 0 := by
  have h := diracContract_iterate_dxWedge_iterate_of_primitive hp 0 n
  rw [zero_add] at h
  rw [Function.iterate_succ_apply', h, diracContract_zsmul, Function.iterate_zero, id_eq, hp.2,
    smul_zero]

/-- **Theorem 1.6, first statement** ([DSS92, IV.1, Theorem 1.6, p. 365]): for `2k ≤ m`, an
`(m − k)`-form is `(dx)^{m−2k} p` with `p` a primitive `k`-form (`ℰ^{m−k,k}`) exactly when
`(∂_x ⌟)^{m−2k+1} w = 0`. -/
theorem exists_dxWedge_iterate_primitive_iff_diracContract_iterate {k : ℕ}
    {w : Finset (Fin m) → S} (hw : IsHomogeneousForm (m - k) w) (hk : 2 * k ≤ m) :
    (∃ p, IsPrimitiveForm k p ∧ w = dxWedge^[m - 2 * k] p) ↔
      diracContract^[m - 2 * k + 1] w = 0 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact diracContract_iterate_succ_dxWedge_iterate hp
  · intro hY
    obtain ⟨p, hp, rfl⟩ := exists_lefschetz_decomposition_compl hw hk
    cases k with
    | zero => exact ⟨p 0, hp 0 le_rfl, by simp⟩
    | succ k =>
      -- the lower terms vanish
      have hterm : ∀ j ∈ range (k + 1), diracContract^[m - 2 * (k + 1) + 1]
          (dxWedge^[m - (k + 1) - j] (p j)) =
          dxWedge^[k - j] (lefschetzCoeff m j (k - j) (m - 2 * (k + 1) + 1) • p j) := by
        intro j hj
        have hj' := mem_range.1 hj
        rw [show m - (k + 1) - j = (k - j) + (m - 2 * (k + 1) + 1) by omega,
          diracContract_iterate_dxWedge_iterate_of_primitive (hp j (by omega)),
          dxWedge_iterate_zsmul]
      have htop : diracContract^[m - 2 * (k + 1) + 1]
          (dxWedge^[m - (k + 1) - (k + 1)] (p (k + 1))) = 0 := by
        rw [show m - (k + 1) - (k + 1) = m - 2 * (k + 1) by omega]
        exact diracContract_iterate_succ_dxWedge_iterate (hp (k + 1) le_rfl)
      rw [diracContract_iterate_sum, sum_range_succ, htop, add_zero,
        sum_congr rfl hterm] at hY
      have hzero := lefschetz_decomposition_unique (k := k)
        (p := fun j => lefschetzCoeff m j (k - j) (m - 2 * (k + 1) + 1) • p j)
        (fun j hj => ⟨fun A hA => by rw [Pi.smul_apply, (hp j (by omega)).1 A hA, smul_zero],
          by rw [diracContract_zsmul, (hp j (by omega)).2, smul_zero]⟩) (by omega) hY
      have hpj : ∀ j ≤ k, p j = 0 := fun j hj =>
        eq_zero_of_zsmul_fun_eq_zero m (lefschetzCoeff_ne_zero (by omega)) (hzero j hj)
      refine ⟨p (k + 1), hp (k + 1) le_rfl, ?_⟩
      rw [sum_range_succ, sum_eq_zero fun j hj => by
        rw [hpj j (by have := mem_range.1 hj; omega), dxWedge_iterate_zero], zero_add,
        show m - (k + 1) - (k + 1) = m - 2 * (k + 1) by omega]

/-- **The printed Theorem 1.6 fails** [DSS92, IV.1, Theorem 1.6, p. 365]: the source prints
`ℰ^{m−k,k} = {ω ∈ ℰ^k | (∂_x ⌟)^{m−2k−1} ω = 0}`; but for a nonzero primitive `k`-form `p`, `2k < m`,
`(dx)^{m−2k} p ∈ ℰ^{m−k,k}` has `(∂_x ⌟)^{m−2k−1} (dx)^{m−2k} p` a nonzero multiple of `dx ∧ p`
(Lemma 1.8), and `dx ∧ p ≠ 0` (Lemma 1.3). -/
theorem diracContract_iterate_dxWedge_iterate_ne_zero {k : ℕ} {p : Finset (Fin m) → S}
    (hp : IsPrimitiveForm k p) (hp0 : p ≠ 0) (hk : 2 * k < m) :
    diracContract^[m - 2 * k - 1] (dxWedge^[m - 2 * k] p) ≠ 0 := by
  intro h
  have key := diracContract_iterate_dxWedge_iterate_of_primitive hp 1 (m - 2 * k - 1)
  rw [show 1 + (m - 2 * k - 1) = m - 2 * k by omega, h] at key
  have h1 := eq_zero_of_zsmul_fun_eq_zero m (lefschetzCoeff_ne_zero (by omega)) key.symm
  refine hp0 (eq_zero_of_dxWedge_iterate_eq_zero k p hp.1 hk.le ?_)
  rw [show m - 2 * k = (m - 2 * k - 1) + 1 by omega, Function.iterate_add_apply, h1,
    dxWedge_iterate_zero]

end CliffordAnalysis
