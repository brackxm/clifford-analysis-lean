/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsMonogenic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-!
# The Cauchy theorem for monogenic differential forms

[DSS92, IV.5, Theorem 5.1 and Lemmas 5.2–5.3, pp. 380–381]: the wedge product of a right
monogenic `k`-form and a left monogenic `(m − k − 1)`-form is closed, which for `k = 0` is the
Cauchy theorem for monogenic functions. The algebra behind it: pieces `ℰ^{k,i}_r` and
`ℰ^{m−k,j}_l` with `i ≠ j` wedge to zero (Lemma 5.2), so `ℰ^{k′}_r ∧ ℰ^{(m−k)′}_l = 0`, the two
spaces having no piece index in common (Lemma 5.3); with the Leibniz rule
`d(w ∧ v) = dw ∧ v + (−1)^k w ∧ dv` and the monogenicity `dw ∈ ℰ^{(k+1)′}`, `dv ∈ ℰ^{(m−k)′}`,
both terms vanish.

Forms with coefficients in two modules are paired through a biadditive `β : R × S → V`:
`(w ∧_β v)_C = ∑_{A ⊆ C} τ(A, C ∖ A) β(w_A, v_{C∖A})`, `τ(A, B)` the sign of
`dx_A ∧ dx_B = τ(A, B) dx_{A∪B}`. The source's right forms enter through reversion: a right form
`ω` with `Cl_{0,m}`-valued coefficients is paired with a left form `v` as `ω~ ∧_β v` for
`β(r, s) = r~ s`, which is balanced, `β(e_i r, s) = β(r, e_i s)`, and `ω ∧ dx`, `ω ⌞ ∂_x` reverse
to `± dx ∧ ω~`, `± ∂_x ⌟ ω~`. So a right monogenic form is one whose reversion is (left)
monogenic, and the theorem is stated for left forms in `R` and `S` and a balanced pairing.

* `wedgeExp`, `wedgeSignZ` — `τ(A, B) = (−1)^{|{(a, b) ∈ A × B : b < a}|}`;
  `wedgeSignZ_insert_mul_formSignZ`, `formSignZ_mul_wedgeSignZ_insert`,
  `formSignZ_union_mul_wedgeSignZ` — the sign identities of moving `dx_i` across `dx_A`.
* `sum_erase_powerset_comm`, `sum_powerset_sum_mem` — the reindexings of sums over subsets.
* `formPairing` — **the pairing** `w ∧_β v`; `formPairing_sum_left`, `formPairing_sum_right`,
  `formPairing_zero_left`, `formPairing_zero_right`.
* `formPairing_dxWedge`, `formPairing_dxWedge_iterate`, `formPairing_dxWedge_iterate_right` —
  for balanced `β` and `w` a `k`-form, `(dx ∧ w) ∧_β v = (−1)^k w ∧_β (dx ∧ v)`, the source's
  `(w ∧ dx) ∧ v = w ∧ (dx ∧ v)`, and its iterates up to sign.
* `formDeriv_formPairing` — **the Leibniz rule** `d(w ∧_β v) = dw ∧_β v + (−1)^k w ∧_β dv` for
  derivations with `D_i β(r, s) = β(D_i r, s) + β(r, D_i s)`.
* `formPairing_eq_zero_of_isFormPiece` — **Lemma 5.2**: `ℰ^{k,i} ∧_β ℰ^{m−k,j} = 0` for `i ≠ j`.
* `disjoint_primePieces`, `formPairing_eq_zero_of_isPieceSum`,
  `formPairing_eq_zero_of_primePieces` — **Lemma 5.3**: `ℰ^{k′} ∧_β ℰ^{(m−k)′} = 0`, for `m` even
  with the forms `M` against `M̃`.
* `formDeriv_formPairing_eq_zero` — **Theorem 5.1**: `d(w ∧_β v) = 0` for `w ∈ M^k`,
  `v ∈ M^{m−k−1}`, `k < m`, for `m` even with `M` against `M̃` or `M̃` against `M`.
* `dxWedgeRight`, `diracContractRight`, `reverse_dxWedgeRight`, `reverse_diracContractRight` —
  the right operators `w ∧ dx`, `w ⌞ ∂_x` on `Cl_{0,m}`-valued forms and their reversions,
  `(w ∧ dx)~ = (−1)^{|B|+1} dx ∧ w~` and `(w ⌞ ∂_x)~ = (−1)^{|A|} ∂_x ⌟ w~` coefficientwise.

## Deviations from the source

The source states the theorem for right forms `ω ∈ M^k_r` and left forms `τ ∈ M^{m−k−1}_l` with
values in the Clifford algebra or in spinor spaces; here the coefficients are two abstract left
`Cl_{0,m}`-modules with Clifford-linear derivations, paired by a balanced biadditive map obeying
the Leibniz rule, a right form entering through its reversion
(`Spherical/SpinorForms/SpinorFormsCauchySmooth.lean` is the smooth `Cl_{0,m}`-valued instance). The source's
`w ∧ τ` is `w~ ∧_β τ` for `β(r, s) = r~ s`.
Lemmas 5.2 and 5.3 are stated for `k ≤ m` rather than `1 ≤ k ≤ m − 1`; the theorem for
`0 ≤ k ≤ m − 1` as in the source. In the proof of Lemma 5.2 the source moves `(dx)^{k−i}` across
the product; here `(dx)^n` is moved one factor at a time, with a sign `(−1)^k` per step.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-- The generator `e_i` of `Cl_{0,m}`. -/
local notation "𝔢" i:max => CliffordAlgebra.ι (euclideanQuadraticForm _) (standardBasisVector i)

/-! ### The sign of `dx_A ∧ dx_B` -/

/-- The exponent `|{(a, b) ∈ A × B : b < a}|` of `dx_A ∧ dx_B = ± dx_{A ∪ B}`. -/
def wedgeExp (A B : Finset (Fin m)) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ B, if b < a then 1 else 0

/-- The sign `τ(A, B)` of `dx_A ∧ dx_B = τ(A, B) dx_{A ∪ B}` for disjoint `A`, `B`. -/
def wedgeSignZ (A B : Finset (Fin m)) : ℤ :=
  (-1) ^ wedgeExp A B

theorem wedgeExp_insert_left {i : Fin m} {A : Finset (Fin m)} (hi : i ∉ A) (B : Finset (Fin m)) :
    wedgeExp (insert i A) B = (∑ b ∈ B, if b < i then 1 else 0) + wedgeExp A B := by
  rw [wedgeExp, sum_insert hi, wedgeExp]

theorem wedgeExp_insert_right {i : Fin m} {B : Finset (Fin m)} (hi : i ∉ B) (A : Finset (Fin m)) :
    wedgeExp A (insert i B) = (∑ a ∈ A, if i < a then 1 else 0) + wedgeExp A B := by
  rw [wedgeExp, wedgeExp, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => sum_insert hi

theorem card_eq_sum_lt_add_sum_gt {i : Fin m} {A : Finset (Fin m)} (hi : i ∉ A) :
    A.card = (∑ a ∈ A, if a < i then 1 else 0) + ∑ a ∈ A, if i < a then 1 else 0 := by
  rw [card_eq_sum_ones, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  have hai : a ≠ i := fun h => hi (h ▸ ha)
  rcases lt_or_gt_of_ne hai with h | h <;> simp [h, not_lt_of_gt h]

theorem neg_one_pow_add_two_mul (a c : ℕ) : (-1 : ℤ) ^ (a + 2 * c) = (-1) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- **The sign identity of the transfer**: for `i ∉ A ∪ B`,
`τ(A ∪ {i}, B) ε(i, A) = (−1)^{|A|} τ(A, B ∪ {i}) ε(i, B)`. -/
theorem wedgeSignZ_insert_mul_formSignZ {i : Fin m} {A B : Finset (Fin m)} (hiA : i ∉ A)
    (hiB : i ∉ B) :
    wedgeSignZ (insert i A) B * formSignZ i A =
      (-1) ^ A.card * (wedgeSignZ A (insert i B) * formSignZ i B) := by
  simp only [wedgeSignZ, formSignZ, card_filter, ← pow_add]
  rw [wedgeExp_insert_left hiA, wedgeExp_insert_right hiB, card_eq_sum_lt_add_sum_gt hiA,
    ← neg_one_pow_add_two_mul _ (∑ a ∈ A, if i < a then 1 else 0)]
  congr 1
  ring

/-- **The sign identity of the Leibniz rule**: for `i ∉ A`, `A`, `B` disjoint,
`ε(i, A) τ(A ∪ {i}, B) = ε(i, A ∪ B) τ(A, B)`. -/
theorem formSignZ_mul_wedgeSignZ_insert {i : Fin m} {A B : Finset (Fin m)} (hiA : i ∉ A)
    (hAB : Disjoint A B) :
    formSignZ i A * wedgeSignZ (insert i A) B = formSignZ i (A ∪ B) * wedgeSignZ A B := by
  simp only [wedgeSignZ, formSignZ, ← pow_add]
  rw [wedgeExp_insert_left hiA, filter_union,
    card_union_of_disjoint (disjoint_filter_filter hAB), card_filter, card_filter, add_assoc]

/-- The second sign identity of the Leibniz rule: for `i ∉ A ∪ B`, `A`, `B` disjoint,
`ε(i, A ∪ B) τ(A, B) = (−1)^{|A|} τ(A, B ∪ {i}) ε(i, B)`. -/
theorem formSignZ_union_mul_wedgeSignZ {i : Fin m} {A B : Finset (Fin m)} (hiA : i ∉ A)
    (hiB : i ∉ B) (hAB : Disjoint A B) :
    formSignZ i (A ∪ B) * wedgeSignZ A B =
      (-1) ^ A.card * (wedgeSignZ A (insert i B) * formSignZ i B) := by
  rw [← formSignZ_mul_wedgeSignZ_insert hiA hAB, mul_comm,
    wedgeSignZ_insert_mul_formSignZ hiA hiB]

/-! ### Two reindexings of sums over subsets -/

/-- `∑_{i ∈ C} ∑_{A ⊆ C ∖ {i}} = ∑_{A ⊆ C} ∑_{i ∈ C ∖ A}`. -/
theorem sum_erase_powerset_comm {M : Type*} [AddCommMonoid M] (C : Finset (Fin m))
    (g : Finset (Fin m) → Fin m → M) :
    ∑ i ∈ C, ∑ A ∈ (C.erase i).powerset, g A i = ∑ A ∈ C.powerset, ∑ i ∈ C \ A, g A i := by
  refine sum_comm' fun i A => ?_
  simp only [mem_powerset, mem_sdiff]
  constructor
  · rintro ⟨hi, hA⟩
    exact ⟨⟨hi, fun h => notMem_erase i C (hA h)⟩, hA.trans (erase_subset i C)⟩
  · rintro ⟨⟨hi, hiA⟩, hA⟩
    exact ⟨hi, fun a ha => mem_erase.2 ⟨fun h => hiA (h ▸ ha), hA ha⟩⟩

/-- `∑_{A ⊆ C} ∑_{i ∈ A} g(A, i) = ∑_{A ⊆ C} ∑_{i ∈ C ∖ A} g(A ∪ {i}, i)`. -/
theorem sum_powerset_sum_mem {M : Type*} [AddCommMonoid M] (C : Finset (Fin m))
    (g : Finset (Fin m) → Fin m → M) :
    ∑ A ∈ C.powerset, ∑ i ∈ A, g A i = ∑ A ∈ C.powerset, ∑ i ∈ C \ A, g (insert i A) i := by
  rw [← sum_erase_powerset_comm, sum_comm' (t' := C) (s' := fun i => C.powerset.filter (i ∈ ·))
    (fun A i => by
      simp only [mem_powerset, mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, h1 h2⟩, fun ⟨h1, _⟩ => h1⟩)]
  refine sum_congr rfl fun i hi => ?_
  refine sum_nbij' (fun A => A.erase i) (fun A => insert i A) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_filter, mem_powerset] at hA
    simpa only [mem_powerset] using erase_subset_erase i hA.1
  · intro A hA
    simp only [mem_powerset] at hA
    simp only [mem_filter, mem_powerset, mem_insert_self, and_true]
    exact insert_subset hi (hA.trans (erase_subset i C))
  · intro A hA
    simp only [mem_filter] at hA
    exact insert_erase hA.2
  · intro A hA
    simp only [mem_powerset] at hA
    exact erase_insert fun h => (notMem_erase i C) (hA h)
  · intro A hA
    simp only [mem_filter] at hA
    rw [insert_erase hA.2]

/-! ### The pairing of forms -/

variable {R S V : Type*} [AddCommGroup R] [Module (EuclideanCliffordAlgebra m) R]
  [AddCommGroup S] [Module (EuclideanCliffordAlgebra m) S] [AddCommGroup V]

/-- **The pairing of forms** through a biadditive `β : R × S → V`:
`(w ∧_β v)_C = ∑_{A ⊆ C} τ(A, C ∖ A) β(w_A, v_{C∖A})`, the coefficient of `dx_C` in
`∑_{A, B} β(w_A, v_B) dx_A ∧ dx_B`. -/
def formPairing (β : R →+ S →+ V) (w : Finset (Fin m) → R) (v : Finset (Fin m) → S)
    (C : Finset (Fin m)) : V :=
  ∑ A ∈ C.powerset, wedgeSignZ A (C \ A) • β (w A) (v (C \ A))

theorem formSign_smul {M : Type*} [AddCommGroup M] [Module (EuclideanCliffordAlgebra m) M]
    (i : Fin m) (A : Finset (Fin m)) (x : M) : formSign i A • x = formSignZ i A • x := by
  rw [formSign_eq_cast, Int.cast_smul_eq_zsmul]

theorem pairing_formSign_gen_smul_left {β : R →+ S →+ V}
    (hβ : ∀ (i : Fin m) (r : R) (s : S), β (𝔢 i • r) s = β r (𝔢 i • s)) (i : Fin m)
    (A : Finset (Fin m)) (r : R) (s : S) :
    β ((formSign i A * 𝔢 i) • r) s = formSignZ i A • β r (𝔢 i • s) := by
  rw [mul_smul, formSign_smul, map_zsmul, AddMonoidHom.coe_smul, Pi.smul_apply, hβ]

omit [Module (EuclideanCliffordAlgebra m) R] in
theorem pairing_formSign_gen_smul_right (β : R →+ S →+ V) (i : Fin m) (A : Finset (Fin m))
    (r : R) (s : S) : β r ((formSign i A * 𝔢 i) • s) = formSignZ i A • β r (𝔢 i • s) := by
  rw [mul_smul, formSign_smul, map_zsmul]

/-- **`dx` passes through the pairing**: for `β` balanced, `β(e_i r, s) = β(r, e_i s)`, and `w` a
`k`-form, `(dx ∧ w) ∧_β v = (−1)^k w ∧_β (dx ∧ v)`. On the source's right forms, where `dx` acts
from the right, this is `(w ∧ dx) ∧ v = w ∧ (dx ∧ v)`. -/
theorem formPairing_dxWedge {β : R →+ S →+ V}
    (hβ : ∀ (i : Fin m) (r : R) (s : S), β (𝔢 i • r) s = β r (𝔢 i • s))
    {k : ℕ} {w : Finset (Fin m) → R} (hw : IsHomogeneousForm k w) (v : Finset (Fin m) → S) :
    formPairing β (dxWedge w) v = (-1 : ℤ) ^ k • formPairing β w (dxWedge v) := by
  funext C
  simp only [formPairing, dxWedge, Pi.smul_apply, map_sum, AddMonoidHom.finsetSum_apply,
    smul_sum, pairing_formSign_gen_smul_left hβ, pairing_formSign_gen_smul_right]
  rw [sum_powerset_sum_mem C (fun A i => wedgeSignZ A (C \ A) •
    formSignZ i (A.erase i) • β (w (A.erase i)) (𝔢 i • v (C \ A)))]
  refine sum_congr rfl fun A hA => sum_congr rfl fun i hi => ?_
  have hiA : i ∉ A := (mem_sdiff.1 hi).2
  have hiB : i ∉ (C \ A).erase i := notMem_erase i _
  rw [erase_insert hiA, sdiff_insert]
  by_cases hk : A.card = k
  · rw [smul_smul, smul_smul, smul_smul, wedgeSignZ_insert_mul_formSignZ hiA hiB, hk,
      insert_erase hi, mul_assoc]
  · simp only [hw A hk, map_zero, AddMonoidHom.zero_apply, smul_zero]

omit [Module (EuclideanCliffordAlgebra m) R] [Module (EuclideanCliffordAlgebra m) S] in
theorem formPairing_zero_left (β : R →+ S →+ V) (v : Finset (Fin m) → S) :
    formPairing β 0 v = 0 := by
  funext C
  simp [formPairing]

omit [Module (EuclideanCliffordAlgebra m) R] [Module (EuclideanCliffordAlgebra m) S] in
theorem formPairing_zero_right (β : R →+ S →+ V) (w : Finset (Fin m) → R) :
    formPairing β w 0 = 0 := by
  funext C
  simp [formPairing]

omit [Module (EuclideanCliffordAlgebra m) R] [Module (EuclideanCliffordAlgebra m) S] in
theorem formPairing_sum_left {ι : Type*} (β : R →+ S →+ V) (L : Finset ι)
    (f : ι → Finset (Fin m) → R) (v : Finset (Fin m) → S) :
    formPairing β (∑ l ∈ L, f l) v = ∑ l ∈ L, formPairing β (f l) v := by
  funext C
  simp only [formPairing, Finset.sum_apply, map_sum, AddMonoidHom.finsetSum_apply, smul_sum]
  exact sum_comm

omit [Module (EuclideanCliffordAlgebra m) R] [Module (EuclideanCliffordAlgebra m) S] in
theorem formPairing_sum_right {ι : Type*} (β : R →+ S →+ V) (L : Finset ι)
    (w : Finset (Fin m) → R) (f : ι → Finset (Fin m) → S) :
    formPairing β w (∑ l ∈ L, f l) = ∑ l ∈ L, formPairing β w (f l) := by
  funext C
  simp only [formPairing, Finset.sum_apply, map_sum, smul_sum]
  exact sum_comm

/-- `(dx)^n` passes through the pairing up to a sign: for `w` an `l`-form,
`(dx)^n w ∧_β v = ± w ∧_β (dx)^n v`. -/
theorem formPairing_dxWedge_iterate {β : R →+ S →+ V}
    (hβ : ∀ (i : Fin m) (r : R) (s : S), β (𝔢 i • r) s = β r (𝔢 i • s)) {l : ℕ}
    {w : Finset (Fin m) → R} (hw : IsHomogeneousForm l w) (v : Finset (Fin m) → S) (n : ℕ) :
    ∃ e : ℕ, formPairing β (dxWedge^[n] w) v = (-1 : ℤ) ^ e • formPairing β w (dxWedge^[n] v) := by
  induction n generalizing l w with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih (isHomogeneousForm_dxWedge hw)
    refine ⟨e + l, ?_⟩
    rw [Function.iterate_succ_apply, he, formPairing_dxWedge hβ hw, smul_smul, ← pow_add,
      ← Function.iterate_succ_apply' dxWedge]

/-- The same, moving `(dx)^n` from the right factor to the left one. -/
theorem formPairing_dxWedge_iterate_right {β : R →+ S →+ V}
    (hβ : ∀ (i : Fin m) (r : R) (s : S), β (𝔢 i • r) s = β r (𝔢 i • s)) {l : ℕ}
    {w : Finset (Fin m) → R} (hw : IsHomogeneousForm l w) (v : Finset (Fin m) → S) (n : ℕ) :
    ∃ e : ℕ, formPairing β w (dxWedge^[n] v) = (-1 : ℤ) ^ e • formPairing β (dxWedge^[n] w) v := by
  obtain ⟨e, he⟩ := formPairing_dxWedge_iterate hβ hw v n
  refine ⟨e, ?_⟩
  rw [he, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- **Lemma 5.2** ([DSS92, IV.5, Lemma 5.2, p. 380]): for `i ≠ j`, the pairing of
`w ∈ ℰ^{k,i}` with `v ∈ ℰ^{m−k,j}` vanishes. Writing `w = (dx)^{k−i} p`, `v = (dx)^{m−k−j} q`, it
is `± p ∧_β (dx)^{m−i−j} q` or `± (dx)^{m−i−j} p ∧_β q`, and `(dx)^{m−i−j}` kills the primitive form
of the larger degree. -/
theorem formPairing_eq_zero_of_isFormPiece {β : R →+ S →+ V}
    (hβ : ∀ (i : Fin m) (r : R) (s : S), β (𝔢 i • r) s = β r (𝔢 i • s)) {k i j : ℕ}
    (hk : k ≤ m) {w : Finset (Fin m) → R} {v : Finset (Fin m) → S} (hw : IsFormPiece k i w)
    (hv : IsFormPiece (m - k) j v) (hij : i ≠ j) : formPairing β w v = 0 := by
  obtain ⟨hik, p, hp, rfl⟩ := hw
  obtain ⟨hjk, q, hq, rfl⟩ := hv
  rcases lt_or_gt_of_ne hij with h | h
  · obtain ⟨e, he⟩ := formPairing_dxWedge_iterate hβ hp.1 (dxWedge^[m - k - j] q) (k - i)
    rw [he, ← Function.iterate_add_apply, show k - i + (m - k - j) = (m - i) - j by omega,
      dxWedge_iterate_primitive_eq_zero (k := m - i) hq (by omega), formPairing_zero_right,
      smul_zero]
  · obtain ⟨e, he⟩ := formPairing_dxWedge_iterate_right hβ
      (isHomogeneousForm_dxWedge_iterate hp.1 (k - i)) q (m - k - j)
    rw [he, ← Function.iterate_add_apply, show m - k - j + (k - i) = (m - j) - i by omega,
      dxWedge_iterate_primitive_eq_zero (k := m - j) hp (by omega), formPairing_zero_left,
      smul_zero]

/-- Sums of pieces with disjoint index sets pair to zero. -/
theorem formPairing_eq_zero_of_isPieceSum {β : R →+ S →+ V}
    (hβ : ∀ (i : Fin m) (r : R) (s : S), β (𝔢 i • r) s = β r (𝔢 i • s)) {k : ℕ}
    (hk : k ≤ m) {L L' : Finset ℕ} (hLL : Disjoint L L') {w : Finset (Fin m) → R}
    {v : Finset (Fin m) → S}
    (hw : IsPieceSum k L w) (hv : IsPieceSum (m - k) L' v) : formPairing β w v = 0 := by
  obtain ⟨q, hq, rfl⟩ := hw
  obtain ⟨q', hq', rfl⟩ := hv
  rw [formPairing_sum_left]
  refine sum_eq_zero fun l hl => ?_
  rw [formPairing_sum_right]
  refine sum_eq_zero fun l' hl' => ?_
  exact formPairing_eq_zero_of_isFormPiece hβ hk ⟨(hq l hl).1, q l, (hq l hl).2, rfl⟩
    ⟨(hq' l' hl').1, q' l', (hq' l' hl').2, rfl⟩ fun h => disjoint_left.1 hLL hl (h ▸ hl')

/-- `ℰ^{k′}` and `ℰ^{(m−k)′}` have no piece index in common, the second taken with the other
choice in the middle degree of an even dimension (the forms `M̃` against `M`). -/
theorem disjoint_primePieces (b : Bool) {k : ℕ} (hk : k ≤ m) :
    Disjoint (primePieces m b k) (primePieces m (!b) (m - k)) := by
  rw [disjoint_left]
  intro i h1 h2
  cases b <;>
  · simp only [primePieces, Bool.not_false, Bool.not_true] at h1 h2
    split_ifs at h1 h2 <;>
      simp only [mem_filter, mem_range, Nat.even_iff, Nat.odd_iff, and_true, and_false, or_false,
        not_or, not_and, not_lt] at * <;> omega

/-- **Lemma 5.3** ([DSS92, IV.5, Lemma 5.3, pp. 380–381]): the pairing of `w ∈ ℰ^{k′}` with
`v ∈ ℰ^{(m−k)′}` vanishes, for `m` even with the forms `M` against `M̃` or `M̃` against `M`. -/
theorem formPairing_eq_zero_of_primePieces {β : R →+ S →+ V}
    (hβ : ∀ (i : Fin m) (r : R) (s : S), β (𝔢 i • r) s = β r (𝔢 i • s)) (b : Bool) {k : ℕ}
    (hk : k ≤ m) {w : Finset (Fin m) → R} {v : Finset (Fin m) → S}
    (hw : IsPieceSum k (primePieces m b k) w)
    (hv : IsPieceSum (m - k) (primePieces m (!b) (m - k)) v) : formPairing β w v = 0 :=
  formPairing_eq_zero_of_isPieceSum hβ hk (disjoint_primePieces b hk) hw hv

theorem union_erase_sdiff {i : Fin m} {A C : Finset (Fin m)} (hA : A ⊆ C) (hiA : i ∉ A) :
    A ∪ (C \ A).erase i = C.erase i := by
  ext x
  simp only [mem_union, mem_erase, mem_sdiff]
  constructor
  · rintro (h | ⟨hx, hxC, _⟩)
    · exact ⟨fun h' => hiA (h' ▸ h), hA h⟩
    · exact ⟨hx, hxC⟩
  · rintro ⟨hx, hxC⟩
    by_cases h : x ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨hx, hxC, h⟩

theorem disjoint_erase_sdiff (i : Fin m) (A C : Finset (Fin m)) : Disjoint A ((C \ A).erase i) :=
  disjoint_sdiff.mono_right (erase_subset i _)

variable [Module (EuclideanCliffordAlgebra m) V]

/-- **The Leibniz rule for the pairing**: for coordinate derivatives with
`D^V_i β(r, s) = β(D^R_i r, s) + β(r, D^S_i s)` and `w` a `k`-form,
`d(w ∧_β v) = dw ∧_β v + (−1)^k w ∧_β dv`. -/
theorem formDeriv_formPairing (DR : Fin m → R →ₗ[EuclideanCliffordAlgebra m] R)
    (DS : Fin m → S →ₗ[EuclideanCliffordAlgebra m] S)
    (DV : Fin m → V →ₗ[EuclideanCliffordAlgebra m] V) {β : R →+ S →+ V}
    (hL : ∀ (i : Fin m) (r : R) (s : S), DV i (β r s) = β (DR i r) s + β r (DS i s)) {k : ℕ}
    {w : Finset (Fin m) → R} (hw : IsHomogeneousForm k w) (v : Finset (Fin m) → S) :
    formDeriv DV (formPairing β w v) =
      formPairing β (formDeriv DR w) v + (-1 : ℤ) ^ k • formPairing β w (formDeriv DS v) := by
  funext C
  simp only [formDeriv, formPairing, Pi.add_apply, Pi.smul_apply, formSign_smul, map_sum,
    map_zsmul, hL, smul_add, sum_add_distrib, AddMonoidHom.finsetSum_apply, smul_sum,
    AddMonoidHom.coe_smul, Pi.smul_apply]
  congr 1
  · rw [sum_erase_powerset_comm C (fun A i => formSignZ i (C.erase i) •
      wedgeSignZ A (C.erase i \ A) • β (DR i (w A)) (v (C.erase i \ A))),
      sum_powerset_sum_mem C (fun A i => wedgeSignZ A (C \ A) •
        formSignZ i (A.erase i) • β (DR i (w (A.erase i))) (v (C \ A)))]
    refine sum_congr rfl fun A hA => sum_congr rfl fun i hi => ?_
    have hiA : i ∉ A := (mem_sdiff.1 hi).2
    rw [erase_insert hiA, sdiff_insert, erase_sdiff_comm, smul_smul, smul_smul,
      mul_comm (wedgeSignZ (insert i A) _),
      formSignZ_mul_wedgeSignZ_insert hiA (disjoint_erase_sdiff i A C),
      union_erase_sdiff (mem_powerset.1 hA) hiA, mul_comm]
  · rw [sum_erase_powerset_comm C (fun A i => formSignZ i (C.erase i) •
      wedgeSignZ A (C.erase i \ A) • β (w A) (DS i (v (C.erase i \ A))))]
    refine sum_congr rfl fun A hA => sum_congr rfl fun i hi => ?_
    have hiA : i ∉ A := (mem_sdiff.1 hi).2
    have hiB : i ∉ (C \ A).erase i := notMem_erase i _
    rw [erase_sdiff_comm]
    by_cases hk : A.card = k
    · rw [smul_smul, smul_smul, smul_smul, mul_assoc,
        ← union_erase_sdiff (mem_powerset.1 hA) hiA,
        formSignZ_union_mul_wedgeSignZ hiA hiB (disjoint_erase_sdiff i A C), hk,
        insert_erase hi]
    · simp only [hw A hk, map_zero, AddMonoidHom.zero_apply, smul_zero]

/-- **The Cauchy theorem for monogenic forms** ([DSS92, IV.5, Theorem 5.1, p. 380]): for `w` a
monogenic `k`-form with coefficients in `R`, `v` a monogenic `(m − k − 1)`-form with coefficients
in `S`, `k < m`, and a balanced pairing obeying the Leibniz rule, `d(w ∧_β v) = 0`; for `m` even,
`w ∈ M^k` against `v ∈ M̃^{m−k−1}` or `w ∈ M̃^k` against `v ∈ M^{m−k−1}`. By the Leibniz rule
`d(w ∧ v) = dw ∧ v ± w ∧ dv`, and `dw ∈ ℰ^{(k+1)′}`, `dv ∈ ℰ^{(m−k)′}` (the monogenicity), so both
terms vanish by Lemma 5.3. -/
theorem formDeriv_formPairing_eq_zero (DR : Fin m → R →ₗ[EuclideanCliffordAlgebra m] R)
    (DS : Fin m → S →ₗ[EuclideanCliffordAlgebra m] S)
    (DV : Fin m → V →ₗ[EuclideanCliffordAlgebra m] V) {β : R →+ S →+ V}
    (hβ : ∀ (i : Fin m) (r : R) (s : S), β (𝔢 i • r) s = β r (𝔢 i • s))
    (hL : ∀ (i : Fin m) (r : R) (s : S), DV i (β r s) = β (DR i r) s + β r (DS i s))
    (b : Bool) {k : ℕ} (hk : k < m) {w : Finset (Fin m) → R} {v : Finset (Fin m) → S}
    (hw : IsMonogenicForm DR b k w) (hv : IsMonogenicForm DS (!b) (m - k - 1) v) :
    formDeriv DV (formPairing β w v) = 0 := by
  rw [formDeriv_formPairing DR DS DV hL hw.1.isHomogeneousForm v]
  have h1 := (isMonogenicForm_iff_isPieceSum_formDeriv DR b hw.1).1 hw
  have h2 := (isMonogenicForm_iff_isPieceSum_formDeriv DS (!b) hv.1).1 hv
  rw [show m - k - 1 + 1 = m - k by omega] at h2
  have hv' : IsPieceSum (m - (k + 1)) (primePieces m (!b) (m - (k + 1))) v := by
    rw [show m - (k + 1) = m - k - 1 by omega]
    exact hv.1
  rw [formPairing_eq_zero_of_primePieces hβ b hk h1 hv',
    formPairing_eq_zero_of_primePieces hβ b hk.le hw.1 h2, smul_zero, add_zero]

/-! ### Right forms through reversion -/

theorem wedgeSignZ_singleton_mul_formSignZ {i : Fin m} {A : Finset (Fin m)} (hi : i ∉ A) :
    wedgeSignZ A {i} * formSignZ i A = (-1) ^ A.card := by
  simp only [wedgeSignZ, formSignZ, wedgeExp, sum_singleton, card_filter, ← pow_add]
  rw [card_eq_sum_lt_add_sum_gt hi, add_comm]

/-- **`w ∧ dx` for a right form**: `(w ∧ dx)_B = ∑_{i ∈ B} τ(B ∖ {i}, {i}) w_{B∖{i}} e_i`, from
`w_A e_i dx_A ∧ dx_i`. -/
def dxWedgeRight (w : Finset (Fin m) → EuclideanCliffordAlgebra m) (B : Finset (Fin m)) :
    EuclideanCliffordAlgebra m :=
  ∑ i ∈ B, wedgeSignZ (B.erase i) {i} • (w (B.erase i) * 𝔢 i)

/-- **`w ⌞ ∂_x` for a right form**: `(w ⌞ ∂_x)_A = ∑_{i ∉ A} τ(A, {i}) w_{A∪{i}} e_i`, from
`dx_{A∪{i}} ⌞ ∂_{x_i} = τ(A, {i}) dx_A`. -/
def diracContractRight (w : Finset (Fin m) → EuclideanCliffordAlgebra m) (A : Finset (Fin m)) :
    EuclideanCliffordAlgebra m :=
  ∑ i ∈ univ \ A, wedgeSignZ A {i} • (w (insert i A) * 𝔢 i)

theorem formSignZ_mul_self (i : Fin m) (A : Finset (Fin m)) :
    formSignZ i A * formSignZ i A = 1 := by
  rw [formSignZ, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- **Reversion turns `w ∧ dx` into `dx ∧ ·`**: `(w ∧ dx)_B~ = (−1)^{|B|+1} (dx ∧ w~)_B`, with
`w~` the coefficientwise reversion. -/
theorem reverse_dxWedgeRight (w : Finset (Fin m) → EuclideanCliffordAlgebra m)
    (B : Finset (Fin m)) :
    CliffordAlgebra.reverse (dxWedgeRight w B) =
      (-1 : ℤ) ^ (B.card + 1) • dxWedge (fun A => CliffordAlgebra.reverse (w A)) B := by
  simp only [dxWedgeRight, dxWedge, map_sum, map_zsmul, smul_sum, CliffordAlgebra.reverse.map_mul,
    CliffordAlgebra.reverse_ι]
  refine sum_congr rfl fun i hi => ?_
  have h := wedgeSignZ_singleton_mul_formSignZ (notMem_erase i B)
  rw [card_erase_of_mem hi] at h
  rw [mul_smul, formSign_smul, smul_eq_mul, smul_smul]
  congr 1
  calc wedgeSignZ (B.erase i) {i}
      = wedgeSignZ (B.erase i) {i} * formSignZ i (B.erase i) * formSignZ i (B.erase i) := by
        rw [mul_assoc, formSignZ_mul_self, mul_one]
    _ = _ := by
        rw [h, show B.card + 1 = B.card - 1 + 2 * 1 by have := card_pos.2 ⟨i, hi⟩; omega,
          neg_one_pow_add_two_mul]

/-- **Reversion turns `w ⌞ ∂_x` into `∂_x ⌟ ·`**: `(w ⌞ ∂_x)_A~ = (−1)^{|A|} (∂_x ⌟ w~)_A`. -/
theorem reverse_diracContractRight (w : Finset (Fin m) → EuclideanCliffordAlgebra m)
    (A : Finset (Fin m)) :
    CliffordAlgebra.reverse (diracContractRight w A) =
      (-1 : ℤ) ^ A.card • diracContract (fun A => CliffordAlgebra.reverse (w A)) A := by
  simp only [diracContractRight, diracContract, map_sum, map_zsmul, smul_sum,
    CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_smul, formSign_smul, smul_eq_mul, smul_smul]
  congr 1
  rw [← wedgeSignZ_singleton_mul_formSignZ (mem_sdiff.1 hi).2, mul_assoc, formSignZ_mul_self,
    mul_one]

end CliffordAnalysis
