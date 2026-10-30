/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorForms

/-!
# `(dx)^{m−2j}` is injective on `j`-forms

[DSS92, IV.1, pp. 361–366]: on spinor-valued forms, `dx ∧ ·` raises the degree, `∂_x ⌟ ·` lowers
it, and on `k`-forms `∂_x ⌟ (dx ∧ w) − dx ∧ (∂_x ⌟ w) = −(m − 2k) w` (Lemma 1.7,
`diracContract_dxWedge_sub`). From this commutation relation alone:

* `IsHomogeneousForm` — `w` is a `k`-form: `w_A = 0` unless `|A| = k`.
* `isHomogeneousForm_dxWedge`, `isHomogeneousForm_diracContract`,
  `diracContract_of_isHomogeneousForm_zero` — `dx ∧ ·` maps `k`-forms to `(k+1)`-forms, `∂_x ⌟ ·`
  maps `(k+1)`-forms to `k`-forms and kills `0`-forms.
* `diracContract_dxWedge_of_isHomogeneousForm` — Lemma 1.7 as an identity of `k`-forms.
* `diracContract_dxWedge_iterate` — `∂_x ⌟ (dx)^{r+1} w = (dx)^{r+1} (∂_x ⌟ w) +
  (r + 1)(2j − m + r) (dx)^r w` for a `j`-form `w`.
* `diracContract_dxWedge_iterate_of_primitive`, `dxWedge_diracContract_dxWedge_iterate_of_primitive`
  — **Lemma 1.8**: for `w = (dx)^{k−j} w'`, `w'` a `j`-form with `∂_x ⌟ w' = 0`,
  `dx ∧ (∂_x ⌟ w) = (−m + k + j − 1)(k − j) w` and `∂_x ⌟ (dx ∧ w) = (−m + k + j)(k − j + 1) w`.
* `dxWedge_iterate_eq_zero_of_succ`, `eq_zero_of_diracContract_eq_zero` — the descent: a
  `j`-form with `∂_x ⌟ w = 0` and `(dx)^r w = 0`, `2j + r ≤ m`, vanishes; `dxWedge_add`,
  `dxWedge_zsmul`, `diracContract_add`, `diracContract_zsmul`, `eq_zero_of_zsmul_eq_zero` — the
  additivity of both operators, and the absence of `ℤ`-torsion in a `Cl_{0,m}`-module.
* `eq_zero_of_dxWedge_iterate_eq_zero` — **Lemma 1.3** (and Lemma 1.1, `j = 1`): for `2j ≤ m`
  and a `j`-form `w`, `(dx)^{m−2j} ∧ w = 0` implies `w = 0`.
* `diracContract_eq_zero_of_dxWedge_iterate_eq_zero` — a primitive `j`-form in the sense of
  Definition 1.2, `(dx)^{m−2j+1} ∧ w = 0`, has `∂_x ⌟ w = 0` (one half of the source's
  characterization `ℰ^{j,j} = {w : ∂_x ⌟ w = 0}`, Theorem 1.6, p. 366).

## Deviations from the source

The source proves Lemmas 1.1 and 1.3 by the regularity of the matrix of the linear system for
`e_A w_A`, by induction on `j`; here the injectivity follows from the commutation relation of
Lemma 1.7 alone (the `sl₂` argument): for a `j`-form `w` with `(dx)^{m−2j} w = 0`, first
`∂_x ⌟ w = 0` by induction, then `(dx)^r w = 0` descends to `w = 0`. The forms are taken at one
point, with values in any left `Cl_{0,m}`-module.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

namespace CliffordAnalysis

variable {m : ℕ} {S : Type*} [AddCommGroup S] [Module (EuclideanCliffordAlgebra m) S]

/-- `w` is a `k`-form: its coefficients vanish off `|A| = k`. -/
def IsHomogeneousForm (k : ℕ) (w : Finset (Fin m) → S) : Prop :=
  ∀ A : Finset (Fin m), A.card ≠ k → w A = 0

theorem dxWedge_add (w v : Finset (Fin m) → S) : dxWedge (w + v) = dxWedge w + dxWedge v := by
  funext B
  simp only [dxWedge, Pi.add_apply, smul_add, sum_add_distrib]

theorem dxWedge_zsmul (n : ℤ) (w : Finset (Fin m) → S) : dxWedge (n • w) = n • dxWedge w := by
  funext B
  simp only [dxWedge, Pi.smul_apply, smul_sum, smul_comm _ n]

theorem diracContract_add (w v : Finset (Fin m) → S) :
    diracContract (w + v) = diracContract w + diracContract v := by
  funext A
  simp only [diracContract, Pi.add_apply, smul_add, sum_add_distrib]

theorem diracContract_zsmul (n : ℤ) (w : Finset (Fin m) → S) :
    diracContract (n • w) = n • diracContract w := by
  funext A
  simp only [diracContract, Pi.smul_apply, smul_sum, smul_comm _ n]

theorem dxWedge_zero : dxWedge (0 : Finset (Fin m) → S) = 0 := by
  funext B
  simp [dxWedge]

theorem diracContract_zero : diracContract (0 : Finset (Fin m) → S) = 0 := by
  funext A
  simp [diracContract]

theorem dxWedge_iterate_zero (r : ℕ) : dxWedge^[r] (0 : Finset (Fin m) → S) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, dxWedge_zero]

theorem dxWedge_iterate_zsmul (n : ℤ) (w : Finset (Fin m) → S) (r : ℕ) :
    dxWedge^[r] (n • w) = n • dxWedge^[r] w := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, dxWedge_zsmul,
      Function.iterate_succ_apply']

/-- A module over `Cl_{0,m}` has no `ℤ`-torsion. -/
theorem eq_zero_of_zsmul_eq_zero (m : ℕ) {S : Type*} [AddCommGroup S]
    [Module (EuclideanCliffordAlgebra m) S] {n : ℤ} (hn : n ≠ 0) {v : S} (h : n • v = 0) :
    v = 0 := by
  have hc : (algebraMap ℝ (EuclideanCliffordAlgebra m) (n : ℝ)⁻¹) *
      ((n : ℤ) : EuclideanCliffordAlgebra m) = 1 := by
    rw [← map_intCast (algebraMap ℝ (EuclideanCliffordAlgebra m)), ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hn), map_one]
  rw [← one_smul (EuclideanCliffordAlgebra m) v, ← hc, mul_smul, Int.cast_smul_eq_zsmul, h,
    smul_zero]

theorem eq_zero_of_zsmul_fun_eq_zero (m : ℕ) {S : Type*} [AddCommGroup S]
    [Module (EuclideanCliffordAlgebra m) S] {n : ℤ} (hn : n ≠ 0) {w : Finset (Fin m) → S}
    (h : n • w = 0) : w = 0 :=
  funext fun A => eq_zero_of_zsmul_eq_zero m hn (congrFun h A)

/-- `dx ∧ ·` maps `k`-forms to `(k+1)`-forms. -/
theorem isHomogeneousForm_dxWedge {k : ℕ} {w : Finset (Fin m) → S} (hw : IsHomogeneousForm k w) :
    IsHomogeneousForm (k + 1) (dxWedge w) := by
  intro B hB
  refine sum_eq_zero fun i hi => ?_
  have := card_pos.2 ⟨i, hi⟩
  rw [hw (B.erase i) (by rw [card_erase_of_mem hi]; omega), smul_zero]

/-- `∂_x ⌟ ·` maps `(k+1)`-forms to `k`-forms. -/
theorem isHomogeneousForm_diracContract {k : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm (k + 1) w) : IsHomogeneousForm k (diracContract w) := by
  intro A hA
  refine sum_eq_zero fun i hi => ?_
  rw [hw (insert i A) (by rw [card_insert_of_notMem (mem_sdiff.1 hi).2]; omega), smul_zero]

/-- `∂_x ⌟ ·` kills `0`-forms. -/
theorem diracContract_of_isHomogeneousForm_zero {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm 0 w) :
    diracContract w = 0 := by
  funext A
  refine sum_eq_zero fun i hi => ?_
  rw [hw (insert i A) (by rw [card_insert_of_notMem (mem_sdiff.1 hi).2]; omega), smul_zero]

/-- `dx`-powers of a `j`-form are `(j + r)`-forms. -/
theorem isHomogeneousForm_dxWedge_iterate {j : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm j w)
    (r : ℕ) : IsHomogeneousForm (j + r) (dxWedge^[r] w) := by
  induction r with
  | zero => simpa using hw
  | succ r ih =>
    rw [Function.iterate_succ_apply', ← add_assoc]
    exact isHomogeneousForm_dxWedge ih

/-- **Lemma 1.7 for `k`-forms**: `∂_x ⌟ (dx ∧ w) = dx ∧ (∂_x ⌟ w) + (2k − m) w`. -/
theorem diracContract_dxWedge_of_isHomogeneousForm {k : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm k w) :
    diracContract (dxWedge w) = dxWedge (diracContract w) + (2 * k - m : ℤ) • w := by
  funext A
  have h := diracContract_dxWedge_sub w A
  rw [Int.cast_smul_eq_zsmul] at h
  rw [Pi.add_apply, Pi.smul_apply, ← sub_eq_iff_eq_add', h]
  by_cases hA : A.card = k
  · rw [hA]
  · rw [hw A hA, smul_zero, smul_zero]

/-- **The commutator with the powers of `dx`**: for a `j`-form `w`,
`∂_x ⌟ (dx)^{r+1} w = (dx)^{r+1} (∂_x ⌟ w) + (r + 1)(2j − m + r) (dx)^r w`. -/
theorem diracContract_dxWedge_iterate {j : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm j w) :
    ∀ r : ℕ, diracContract (dxWedge^[r + 1] w) =
      dxWedge^[r + 1] (diracContract w) + ((r + 1) * (2 * j - m + r) : ℤ) • dxWedge^[r] w
  | 0 => by
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq,
      diracContract_dxWedge_of_isHomogeneousForm hw]
    congr 2
    ring
  | r + 1 => by
    have hr := isHomogeneousForm_dxWedge_iterate hw (r + 1)
    rw [Function.iterate_succ_apply' dxWedge (r + 1), diracContract_dxWedge_of_isHomogeneousForm hr,
      diracContract_dxWedge_iterate hw r, dxWedge_add, dxWedge_zsmul,
      ← Function.iterate_succ_apply' dxWedge (r + 1), ← Function.iterate_succ_apply' dxWedge r,
      add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

/-- **Lemma 1.8, second identity**: for `w = (dx)^r w'`, `w'` a `j`-form with `∂_x ⌟ w' = 0`,
`∂_x ⌟ (dx ∧ w) = (r + 1)(2j − m + r) w`, i.e. `(−m + k + j)(k − j + 1) w` with `k = j + r`. -/
theorem diracContract_dxWedge_iterate_of_primitive {j : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm j w) (hp : diracContract w = 0) (r : ℕ) :
    diracContract (dxWedge (dxWedge^[r] w)) =
      ((r + 1) * (2 * j - m + r) : ℤ) • dxWedge^[r] w := by
  rw [← Function.iterate_succ_apply' dxWedge r, diracContract_dxWedge_iterate hw r, hp,
    dxWedge_iterate_zero, zero_add]

/-- **Lemma 1.8, first identity**: for `w = (dx)^r w'`, `w'` a `j`-form with `∂_x ⌟ w' = 0`,
`dx ∧ (∂_x ⌟ w) = r(2j − m + r − 1) w`, i.e. `(−m + k + j − 1)(k − j) w` with `k = j + r`. -/
theorem dxWedge_diracContract_dxWedge_iterate_of_primitive {j : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm j w) (hp : diracContract w = 0) (r : ℕ) :
    dxWedge (diracContract (dxWedge^[r] w)) =
      (r * (2 * j - m + r - 1) : ℤ) • dxWedge^[r] w := by
  cases r with
  | zero => simp [hp, dxWedge_zero]
  | succ r =>
    rw [diracContract_dxWedge_iterate hw r, hp, dxWedge_iterate_zero, zero_add, dxWedge_zsmul,
      ← Function.iterate_succ_apply' dxWedge r]
    congr 2
    push_cast
    ring

/-- A `Y`-primitive `j`-form, `∂_x ⌟ w = 0`, with `(dx)^r w = 0` for some `1 ≤ r ≤ m − 2j` has
`(dx)^{r−1} w = 0`. -/
theorem dxWedge_iterate_eq_zero_of_succ {j : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm j w)
    (hp : diracContract w = 0) {r : ℕ} (hr : 2 * j + r + 1 ≤ m)
    (h : dxWedge^[r + 1] w = 0) : dxWedge^[r] w = 0 := by
  have h1 := diracContract_dxWedge_iterate hw r
  rw [h, diracContract_zero, hp, dxWedge_iterate_zero, zero_add] at h1
  exact eq_zero_of_zsmul_fun_eq_zero m (mul_ne_zero (by omega) (by omega)) h1.symm

/-- The descent: a `j`-form with `∂_x ⌟ w = 0` and `(dx)^r w = 0`, `2j + r ≤ m`, vanishes. -/
theorem eq_zero_of_diracContract_eq_zero {j : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm j w) (hp : diracContract w = 0) :
    ∀ r : ℕ, 2 * j + r ≤ m → dxWedge^[r] w = 0 → w = 0
  | 0, _, h => h
  | r + 1, hr, h =>
    eq_zero_of_diracContract_eq_zero hw hp r (by omega)
      (dxWedge_iterate_eq_zero_of_succ hw hp (by omega) h)

/-- **Lemma 1.3** ([DSS92, IV.1, Lemma 1.3, p. 362]; Lemma 1.1 is `j = 1`, p. 361): for
`2j ≤ m` and a `j`-form `w`, `(dx)^{m−2j} ∧ w = 0` implies `w = 0`. -/
theorem eq_zero_of_dxWedge_iterate_eq_zero :
    ∀ (j : ℕ) (w : Finset (Fin m) → S), IsHomogeneousForm j w → 2 * j ≤ m →
      dxWedge^[m - 2 * j] w = 0 → w = 0
  | 0, w, hw, _, h =>
    eq_zero_of_diracContract_eq_zero hw (diracContract_of_isHomogeneousForm_zero hw) (m - 2 * 0)
      (by omega) h
  | j + 1, w, hw, hj, h => by
    have hu := isHomogeneousForm_diracContract hw
    have hp : diracContract w = 0 := by
      obtain ⟨n, hn⟩ | hN : (∃ n, m - 2 * (j + 1) = n + 1) ∨ m - 2 * (j + 1) = 0 := by
        rcases Nat.eq_zero_or_pos (m - 2 * (j + 1)) with h0 | h0
        · exact Or.inr h0
        · exact Or.inl ⟨m - 2 * (j + 1) - 1, by omega⟩
      · rw [hn] at h
        have h1 := diracContract_dxWedge_iterate hw n
        rw [h, diracContract_zero] at h1
        have hc : ((n + 1) * (2 * ((j + 1 : ℕ) : ℤ) - m + n) : ℤ) = -(n + 1) := by
          push_cast
          have : (m : ℤ) = 2 * (j + 1) + n + 1 := by omega
          rw [this]
          ring
        rw [hc] at h1
        have h2 : dxWedge^[n + 1] (diracContract w) = ((n + 1 : ℤ)) • dxWedge^[n] w := by
          rw [neg_smul] at h1
          exact add_neg_eq_zero.1 h1.symm
        have h3 : dxWedge^[m - 2 * j] (diracContract w) = 0 := by
          rw [show m - 2 * j = 2 + (n + 1) by omega, Function.iterate_add_apply, h2,
            dxWedge_iterate_zsmul, ← Function.iterate_add_apply,
            show 2 + n = n + 1 + 1 by omega, Function.iterate_succ_apply', h,
            dxWedge_zero, smul_zero]
        exact eq_zero_of_dxWedge_iterate_eq_zero j _ hu (by omega) h3
      · rw [hN, Function.iterate_zero, id_eq] at h
        rw [h, diracContract_zero]
    exact eq_zero_of_diracContract_eq_zero hw hp (m - 2 * (j + 1)) (by omega) h

/-- **Primitive forms are killed by `∂_x`** ([DSS92, IV.1, Definition 1.2, p. 361; Theorem 1.6,
p. 365]): a `j`-form with `(dx)^{m−2j+1} ∧ w = 0`, `2j ≤ m`, has `∂_x ⌟ w = 0`. -/
theorem diracContract_eq_zero_of_dxWedge_iterate_eq_zero {j : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm j w) (hj : 2 * j ≤ m) (h : dxWedge^[m - 2 * j + 1] w = 0) :
    diracContract w = 0 := by
  cases j with
  | zero => exact diracContract_of_isHomogeneousForm_zero hw
  | succ j =>
    have hu := isHomogeneousForm_diracContract hw
    have h1 := diracContract_dxWedge_iterate hw (m - 2 * (j + 1))
    rw [h, diracContract_zero] at h1
    have hc : (((m - 2 * (j + 1) : ℕ) : ℤ) + 1) *
        (2 * ((j + 1 : ℕ) : ℤ) - m + ((m - 2 * (j + 1) : ℕ) : ℤ)) = 0 := by
      push_cast [hj]
      ring
    rw [hc, zero_smul, add_zero] at h1
    refine eq_zero_of_dxWedge_iterate_eq_zero j _ hu (by omega) ?_
    rw [show m - 2 * j = (m - 2 * (j + 1) + 1) + 1 by omega, Function.iterate_succ_apply', ← h1,
      dxWedge_zero]

end CliffordAnalysis
