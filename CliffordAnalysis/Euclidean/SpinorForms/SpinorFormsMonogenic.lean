/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsPieces

/-!
# Monogenic differential forms: the splitting `ℰ^k = ℰ^{k′} ⊕ ℰ^{k″}`, `d′`, `d″`

[DSS92, IV.3, Definitions 3.1, 3.3 and 3.4, pp. 374–376]: the `k`-forms split as
`ℰ^k = ℰ^{k′} ⊕ ℰ^{k″}`, each a sum of pieces `ℰ^{k,i}`. For `k < m/2`,
`ℰ^{k′} = ⊕_{k − i even} ℰ^{k,i}` and `ℰ^{k″} = ⊕_{k − i odd} ℰ^{k,i}` ((3.1), (3.3)); for
`k > m/2`, with `N = m − k`, `ℰ^{k′} = ⊕_{N − i odd} ℰ^{k,i}` and `ℰ^{k″} = ⊕_{N − i even} ℰ^{k,i}`
((3.2), (3.4)). For `m = 2l` the middle degree `k = l` has two choices: (3.3), giving the forms
`M`, or (3.4), giving `M̃` (Definition 3.3 (i), (ii)). With `π′`, `π″` the projections,
`d′ = π′ ∘ d`, `d″ = π″ ∘ d`, and the (left) monogenic `k`-forms are `M^k = {w ∈ ℰ^{k′} : d″ w = 0}`
(Definition 3.4).

* `primePieces`, `doublePrimePieces` — the indices `i` of the pieces `ℰ^{k,i}` in `ℰ^{k′}` and
  `ℰ^{k″}`; the flag `b` selects (3.3) (`false`, the forms `M`) or (3.4) (`true`, the forms `M̃`)
  in the middle degree of an even dimension.
* `formPrimeProj`, `formDoublePrimeProj`, `formPrimeProj_add_formDoublePrimeProj` — `π′`, `π″`,
  `w = π′ w + π″ w`; `formDoublePrimeProj_eq_zero_iff` — `π″ v = 0 ↔ v ∈ ℰ^{k′}`.
* `formDerivPrime`, `formDerivDoublePrime`, `formDeriv_eq_formDerivPrime_add` — `d′`, `d″`,
  `d = d′ + d″`; `formDerivDoublePrime_eq_sum` — `d″ = ∑_{i} d^{(i)}` over the pieces of
  `ℰ^{(k+1)″}`.
* `IsMonogenicForm` — **Definition 3.4**: `w ∈ ℰ^{k′}` and `d″ w = 0`.
* `isMonogenicForm_iff_isPieceSum_formDeriv` — the source's reformulation: for `w ∈ ℰ^{k′}`,
  `w ∈ M^k ↔ d w ∈ ℰ^{(k+1)′}`.
* `IsMonogenicForm.formDeriv` — **the complex of monogenic forms**: for commuting derivations,
  `d M^k ⊆ M^{k+1}` (by `d² = 0`; the first statement of [DSS92, IV.4, Theorem 4.4, p. 379]).
* `isMonogenicForm_zeroForm_iff` — **`M^0` is the space of monogenic functions**: for `m ≥ 3`, or
  `m = 2` with the forms `M`, a function `f` is a monogenic `0`-form exactly when `∂_x f = 0`.
* `primePieces_sub_one`, `primePieces_self`, `eq_zeroForm_of_isHomogeneousForm_zero`,
  `isPrimitiveForm_zeroForm`, `isMonogenicForm_sub_one_iff` — **`M^{m−1}`**: for `m ≥ 3`,
  `ℰ^{(m−1)′} = (dx)^{m−1} ℰ^0` and `ℰ^{m′} = 0`, so the monogenic `(m − 1)`-forms are exactly
  the `(dx)^{m−1} ∧ f` with `∂_x f = 0`.

## Deviations from the source

Definitions 3.1 and 3.3 are stated for `1 ≤ k ≤ l` and `m − k`; here one rule covers every degree
`k ≤ m`, agreeing with them there and with the source's diagrams for `m = 9` and `m = 8` at
`k = 0` (`ℰ^{0′} = ℰ^0`) and `k = m` (`ℰ^{m′} = 0`). The statement on `M^0` excludes `m = 1`, where
`ℰ^{1′} = 0` and `M^0` is the space of locally constant functions, and `m = 2` with the forms `M̃`,
where (3.4) puts `ℰ^{1,0}` in `ℰ^{1′}`; the source asserts it without the restriction. The
coefficients are an abstract Clifford module with commuting derivations (`SpinorFormsDifferential`).
The source describes `M^{m−1}` as the forms `dσ f`, `f` monogenic, with
`dσ = ∑_i (−1)^{i−1} e_i dx_{[m]∖{i}}`; here they are written `(dx)^{m−1} ∧ f`. Since
`(dx)^{m−1} = (m − 1)! ∑_i e_{[m]∖{i}} dx_{[m]∖{i}}` and `e_{[m]∖{i}} = ±e_i e_{[m]}`, the two
families differ by `f ↦ c e_{[m]} f` (`c` a nonzero constant), which preserves monogenicity.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

namespace CliffordAnalysis

variable {m : ℕ} {S : Type*} [AddCommGroup S] [Module (EuclideanCliffordAlgebra m) S]

/-- **The pieces of `ℰ^{k′}`** ([DSS92, IV.3, Definitions 3.1 and 3.3, pp. 374–375]): the
indices `i` with `k − i` even for `k < m/2`, and with `m − k − i` odd for `k > m/2`; in the middle
degree `2k = m` the first rule ((3.3), the forms `M`) for `b = false`, the second ((3.4), the
forms `M̃`) for `b = true`. -/
def primePieces (m : ℕ) (b : Bool) (k : ℕ) : Finset ℕ :=
  if 2 * k < m ∨ (2 * k = m ∧ b = false) then (range (k + 1)).filter (fun i => Even (k - i))
  else (range (m - k + 1)).filter (fun i => Odd (m - k - i))

/-- **The pieces of `ℰ^{k″}`**: the other pieces of `ℰ^k`. -/
def doublePrimePieces (m : ℕ) (b : Bool) (k : ℕ) : Finset ℕ :=
  range (min k (m - k) + 1) \ primePieces m b k

theorem primePieces_subset (b : Bool) (k : ℕ) :
    primePieces m b k ⊆ range (min k (m - k) + 1) := by
  intro i hi
  simp only [primePieces] at hi
  split_ifs at hi <;> exact mem_range.2 (by have := mem_range.1 (mem_filter.1 hi).1; omega)

/-- **`π′`**, the projection onto `ℰ^{k′}`. -/
noncomputable def formPrimeProj (b : Bool) (k : ℕ) (w : Finset (Fin m) → S) :
    Finset (Fin m) → S :=
  ∑ i ∈ primePieces m b k, formPieceProj k i w

/-- **`π″`**, the projection onto `ℰ^{k″}`. -/
noncomputable def formDoublePrimeProj (b : Bool) (k : ℕ) (w : Finset (Fin m) → S) :
    Finset (Fin m) → S :=
  ∑ i ∈ doublePrimePieces m b k, formPieceProj k i w

/-- `w = π′ w + π″ w` for a `k`-form. -/
theorem formPrimeProj_add_formDoublePrimeProj (b : Bool) {k : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm k w) : formPrimeProj b k w + formDoublePrimeProj b k w = w := by
  rw [formPrimeProj, formDoublePrimeProj, doublePrimePieces, add_comm,
    sum_sdiff (primePieces_subset b k), sum_formPieceProj hw]

/-- **`π″ v = 0` exactly when `v ∈ ℰ^{k′}`**, for a `k`-form `v`. -/
theorem formDoublePrimeProj_eq_zero_iff (b : Bool) {k : ℕ} {v : Finset (Fin m) → S}
    (hv : IsHomogeneousForm k v) :
    formDoublePrimeProj b k v = 0 ↔ IsPieceSum k (primePieces m b k) v := by
  constructor
  · intro h
    have hsum := formPrimeProj_add_formDoublePrimeProj b hv
    rw [h, add_zero] at hsum
    refine ⟨pieceFamily k v, fun l hl => ?_, ?_⟩
    · exact (pieceFamily_spec k v).1 l (primePieces_subset b k hl)
    · conv_lhs => rw [← hsum]
      rw [formPrimeProj]
      refine sum_congr rfl fun l hl => ?_
      have hl' : l ≤ min k (m - k) := by
        have := mem_range.1 (primePieces_subset b k hl); omega
      simp only [formPieceProj, hl', ↓reduceIte]
  · intro h
    exact sum_eq_zero fun i hi => h.formPieceProj_eq.1 i (mem_sdiff.1 hi).2

theorem formPieceProj_zero (k j : ℕ) : formPieceProj k j (0 : Finset (Fin m) → S) = 0 := by
  simpa using formPieceProj_of_eq_sum (k := k) (L := ∅) (q := fun _ => (0 : Finset (Fin m) → S))
    (by simp) j

variable (D : Fin m → S →ₗ[EuclideanCliffordAlgebra m] S)

/-- **`d′ = π′ ∘ d`** on `k`-forms. -/
noncomputable def formDerivPrime (b : Bool) (k : ℕ) (w : Finset (Fin m) → S) :
    Finset (Fin m) → S :=
  formPrimeProj b (k + 1) (formDeriv D w)

/-- **`d″ = π″ ∘ d`** on `k`-forms. -/
noncomputable def formDerivDoublePrime (b : Bool) (k : ℕ) (w : Finset (Fin m) → S) :
    Finset (Fin m) → S :=
  formDoublePrimeProj b (k + 1) (formDeriv D w)

/-- **`d = d′ + d″`** on `k`-forms. -/
theorem formDeriv_eq_formDerivPrime_add (b : Bool) {k : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm k w) :
    formDeriv D w = formDerivPrime D b k w + formDerivDoublePrime D b k w :=
  (formPrimeProj_add_formDoublePrimeProj b (isHomogeneousForm_formDeriv D hw)).symm

/-- `d″ = ∑ d^{(i)}` over the pieces `ℰ^{k+1,i}` of `ℰ^{(k+1)″}`. -/
theorem formDerivDoublePrime_eq_sum (b : Bool) (k : ℕ) (w : Finset (Fin m) → S) :
    formDerivDoublePrime D b k w = ∑ i ∈ doublePrimePieces m b (k + 1), formDerivComp D k i w :=
  rfl

/-- **Monogenic `k`-forms** ([DSS92, IV.3, Definition 3.4, p. 376]): `w ∈ ℰ^{k′}` and `d″ w = 0`;
`b = false` gives `M^k`, `b = true` gives `M̃^k`. -/
def IsMonogenicForm (b : Bool) (k : ℕ) (w : Finset (Fin m) → S) : Prop :=
  IsPieceSum k (primePieces m b k) w ∧ formDerivDoublePrime D b k w = 0

/-- **The reformulation of Definition 3.4** ([DSS92, IV.3, p. 376]): a form `w ∈ ℰ^{k′}` is
monogenic exactly when `d w ∈ ℰ^{(k+1)′}`. -/
theorem isMonogenicForm_iff_isPieceSum_formDeriv (b : Bool) {k : ℕ} {w : Finset (Fin m) → S}
    (hw : IsPieceSum k (primePieces m b k) w) :
    IsMonogenicForm D b k w ↔ IsPieceSum (k + 1) (primePieces m b (k + 1)) (formDeriv D w) := by
  rw [IsMonogenicForm, formDerivDoublePrime,
    formDoublePrimeProj_eq_zero_iff b (isHomogeneousForm_formDeriv D hw.isHomogeneousForm)]
  exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩

/-- **The complex of monogenic forms**: for commuting derivations, `d` maps monogenic `k`-forms
to monogenic `(k + 1)`-forms ([DSS92, IV.4, Theorem 4.4, p. 379]). -/
theorem IsMonogenicForm.formDeriv (hD : ∀ i j v, D i (D j v) = D j (D i v)) {b : Bool} {k : ℕ}
    {w : Finset (Fin m) → S} (hw : IsMonogenicForm D b k w) :
    IsMonogenicForm D b (k + 1) (formDeriv D w) := by
  refine ⟨(isMonogenicForm_iff_isPieceSum_formDeriv D b hw.1).1 hw, ?_⟩
  rw [formDerivDoublePrime, formDeriv_formDeriv D hD, formDoublePrimeProj]
  exact sum_eq_zero fun i _ => formPieceProj_zero _ _

/-- For `m ≥ 3`, or `m = 2` with the forms `M`, `ℰ^{1′} = ℰ^{1,1}` and `ℰ^{0′} = ℰ^0`. -/
theorem primePieces_one {b : Bool} (h : 3 ≤ m ∨ (m = 2 ∧ b = false)) :
    primePieces m b 1 = {1} := by
  have hc : 2 * 1 < m ∨ (2 * 1 = m ∧ b = false) :=
    h.imp (by omega) fun ⟨h1, h2⟩ => ⟨by omega, h2⟩
  rw [primePieces]
  split_ifs
  ext i
  simp only [mem_filter, mem_range, mem_singleton]
  refine ⟨fun ⟨h1, h2⟩ => ?_, by rintro rfl; exact ⟨by omega, by decide⟩⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  exacts [absurd h2 (by decide), rfl]

theorem primePieces_zero {b : Bool} (h : 1 ≤ m) : primePieces m b 0 = {0} := by
  have hc : 2 * 0 < m ∨ (2 * 0 = m ∧ b = false) := Or.inl (by omega)
  rw [primePieces]
  split_ifs
  ext i
  simp only [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨h1, -⟩; omega
  · rintro rfl; exact ⟨by omega, by decide⟩

/-- **`M^0` is the space of monogenic functions** ([DSS92, IV.3, p. 376]): for `m ≥ 3`, or `m = 2`
with the forms `M`, a function `f` is a monogenic `0`-form exactly when `∂_x f = 0`. -/
theorem isMonogenicForm_zeroForm_iff {b : Bool} (h : 3 ≤ m ∨ (m = 2 ∧ b = false)) (f : S) :
    IsMonogenicForm D b 0 (zeroForm f) ↔ euclideanDirac D f = 0 := by
  have hf0 : IsHomogeneousForm 0 (zeroForm (m := m) f) := fun A hA => by
    simp only [zeroForm, card_eq_zero.not.1 hA, ↓reduceIte]
  have hprim : IsPrimitiveForm 0 (zeroForm (m := m) f) :=
    ⟨hf0, diracContract_of_isHomogeneousForm_zero hf0⟩
  have hw : IsPieceSum 0 (primePieces m b 0) (zeroForm (m := m) f) := by
    rw [primePieces_zero (by rcases h with h | ⟨h, -⟩ <;> omega), isPieceSum_singleton_iff]
    exact ⟨le_rfl, _, hprim, rfl⟩
  rw [isMonogenicForm_iff_isPieceSum_formDeriv D b hw, zero_add, primePieces_one h,
    isPieceSum_singleton_iff]
  have hd1 : IsHomogeneousForm 1 (formDeriv D (zeroForm f)) := isHomogeneousForm_formDeriv D hf0
  have hc0 : IsHomogeneousForm 0 (diracContract (formDeriv D (zeroForm f))) :=
    isHomogeneousForm_diracContract hd1
  constructor
  · rintro ⟨-, p, hp, hdp⟩
    rw [← diracContract_formDeriv_zeroForm, hdp, Function.iterate_zero, id_eq, hp.2]
    rfl
  · intro hD
    refine ⟨le_rfl, _, ⟨hd1, ?_⟩, rfl⟩
    funext A
    by_cases hA : A = ∅
    · subst hA
      rw [diracContract_formDeriv_zeroForm, hD]
      rfl
    · exact hc0 A (card_eq_zero.not.2 hA)

/-- For `m ≥ 3`, `ℰ^{(m−1)′} = ℰ^{m−1,0} = (dx)^{m−1} ℰ^0`. -/
theorem primePieces_sub_one {b : Bool} (hm : 3 ≤ m) : primePieces m b (m - 1) = {0} := by
  rw [primePieces]
  split_ifs with h
  · exfalso
    rcases h with h | ⟨h, -⟩ <;> omega
  · rw [show m - (m - 1) = 1 by omega]
    ext i
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hi, hodd⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rfl
      · exact absurd hodd (by decide)
    · rintro rfl
      exact ⟨by omega, by decide⟩

/-- `ℰ^{m′} = 0`: the `m`-forms are all in `ℰ^{m″}`. -/
theorem primePieces_self {b : Bool} (hm : 1 ≤ m) : primePieces m b m = ∅ := by
  rw [primePieces]
  split_ifs with h
  · exfalso
    rcases h with h | ⟨h, -⟩ <;> omega
  · rw [Nat.sub_self]
    ext i
    simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and]
    intro hi
    obtain rfl : i = 0 := by omega
    decide

omit [Module (EuclideanCliffordAlgebra m) S] in
/-- A primitive `0`-form is a function. -/
theorem eq_zeroForm_of_isHomogeneousForm_zero {p : Finset (Fin m) → S}
    (hp : IsHomogeneousForm 0 p) :
    p = zeroForm (p ∅) := by
  funext A
  by_cases hA : A = ∅
  · subst hA; simp [zeroForm]
  · simp only [zeroForm, hA, ↓reduceIte]
    exact hp A (card_eq_zero.not.2 hA)

theorem isPrimitiveForm_zeroForm (f : S) : IsPrimitiveForm 0 (zeroForm (m := m) f) := by
  have hf0 : IsHomogeneousForm 0 (zeroForm (m := m) f) := fun A hA => by
    simp only [zeroForm, card_eq_zero.not.1 hA, ↓reduceIte]
  exact ⟨hf0, diracContract_of_isHomogeneousForm_zero hf0⟩

/-- **`M^{m−1}` consists of the forms `(dx)^{m−1} f`, `f` monogenic** ([DSS92, IV.3, p. 376]):
for `m ≥ 3`, an `(m − 1)`-form is monogenic exactly when it is `(dx)^{m−1} ∧ f` with
`∂_x f = 0`. -/
theorem isMonogenicForm_sub_one_iff {b : Bool} (hm : 3 ≤ m) {w : Finset (Fin m) → S} :
    IsMonogenicForm D b (m - 1) w ↔
      ∃ f : S, euclideanDirac D f = 0 ∧ w = dxWedge^[m - 1] (zeroForm f) := by
  have hpiece : IsPieceSum (m - 1) (primePieces m b (m - 1)) w ↔
      ∃ f : S, w = dxWedge^[m - 1] (zeroForm f) := by
    rw [primePieces_sub_one hm, isPieceSum_singleton_iff]
    constructor
    · rintro ⟨-, p, hp, rfl⟩
      exact ⟨p ∅, by rw [Nat.sub_zero, ← eq_zeroForm_of_isHomogeneousForm_zero hp.1]⟩
    · rintro ⟨f, rfl⟩
      exact ⟨Nat.zero_le _, zeroForm f, isPrimitiveForm_zeroForm f, by rw [Nat.sub_zero]⟩
  -- `d″ ((dx)^{m−1} f) = 0` exactly when `∂_x f = 0`
  have hd : ∀ f : S, formDerivDoublePrime D b (m - 1) (dxWedge^[m - 1] (zeroForm f)) = 0 ↔
      euclideanDirac D f = 0 := by
    intro f
    have hzf := isPrimitiveForm_zeroForm (m := m) f
    have hhom : IsHomogeneousForm m (formDeriv D (dxWedge^[m - 1] (zeroForm f))) := by
      have h := isHomogeneousForm_formDeriv D
          (hzf.isHomogeneousForm_dxWedge_iterate (Nat.zero_le (m - 1)))
      rwa [Nat.sub_zero, Nat.sub_add_cancel (by omega)] at h
    rw [formDerivDoublePrime, Nat.sub_add_cancel (by omega : 1 ≤ m),
      formDoublePrimeProj_eq_zero_iff b hhom, primePieces_self (by omega)]
    have hempty : IsPieceSum m (∅ : Finset ℕ) (formDeriv D (dxWedge^[m - 1] (zeroForm f))) ↔
        formDeriv D (dxWedge^[m - 1] (zeroForm f)) = 0 := by
      constructor
      · rintro ⟨q, -, h⟩; rw [h, sum_empty]
      · intro h; exact ⟨fun _ => 0, by simp, by rw [h, sum_empty]⟩
    rw [hempty, formDeriv_dxWedge_iterate]
    -- the decomposition `d f = dx ∧ q₀ + q₁`
    obtain ⟨q, hq, hdq⟩ := exists_isPieceSum_range (isHomogeneousForm_formDeriv D hzf.1)
    rw [show min (0 + 1) (m - (0 + 1)) = 1 by omega] at hq hdq
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
      Function.iterate_one, Function.iterate_zero, id_eq] at hdq
    have hq0 := (hq 0 (by simp)).2
    have hq1 := (hq 1 (by simp)).2
    have hdx : dxWedge^[m - 1] (formDeriv D (zeroForm f)) = dxWedge^[m] (q 0) := by
      rw [hdq, dxWedge_iterate_add, ← Function.iterate_succ_apply,
        Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ m),
        show m - 1 = m - 1 from rfl]
      have h1 := dxWedge_iterate_primitive_eq_zero (k := m) hq1 (by omega)
      rw [h1, add_zero]
    -- `∂_x ⌟ d f = −m q₀`
    have hcon : diracContract (formDeriv D (zeroForm f)) = (-(m : ℤ)) • q 0 := by
      rw [hdq, diracContract_add, hq1.2, add_zero,
        diracContract_dxWedge_of_isHomogeneousForm hq0.1, hq0.2, dxWedge_zero, zero_add]
      congr 1
      push_cast
      ring
    rw [hdx]
    constructor
    · intro h
      have h1 : dxWedge^[m] (q 0) = 0 :=
        eq_zero_of_zsmul_fun_eq_zero m (pow_ne_zero _ (by norm_num)) h
      have h2 := pieceSum_eq_zero (k := m) le_rfl (L := {0}) (q := q) (by simp)
        (by simpa using hq0) (by simpa using h1) 0 (mem_singleton_self 0)
      rw [← diracContract_formDeriv_zeroForm, hcon, h2, smul_zero]
      rfl
    · intro h
      have h0 : (-(m : ℤ)) • q 0 = 0 := by
        rw [← hcon]
        funext A
        by_cases hA : A = ∅
        · subst hA; rw [diracContract_formDeriv_zeroForm, h]; rfl
        · exact isHomogeneousForm_diracContract (isHomogeneousForm_formDeriv D hzf.1) A
            (card_eq_zero.not.2 hA)
      rw [eq_zero_of_zsmul_fun_eq_zero m (by omega) h0, dxWedge_iterate_zero, smul_zero]
  constructor
  · rintro ⟨hw, hdw⟩
    obtain ⟨f, rfl⟩ := hpiece.1 hw
    exact ⟨f, (hd f).1 hdw, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨hpiece.2 ⟨f, rfl⟩, (hd f).2 hf⟩

end CliffordAnalysis
