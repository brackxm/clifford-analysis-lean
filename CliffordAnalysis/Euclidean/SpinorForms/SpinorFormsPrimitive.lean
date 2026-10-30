/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsLefschetz

/-!
# Primitive spinor-valued forms and the splitting `ℰ^j = dx ∧ ℰ^{j−1} ⊕ ℰ^{j,j}`

[DSS92, IV.1, Definition 1.2, Theorem 1.4, Theorem 1.6, pp. 361–366]: a `j`-form, `2j ≤ m`, is
primitive if `(dx)^{m−2j+1} ∧ w = 0`; the source shows that the primitive `j`-forms are those with
`∂_x ⌟ w = 0` (Theorem 1.6, p. 366: `ℰ^{j,j} = {w ∈ ℰ^j : ∂_x ⌟ w = 0}`) and that
`ℰ^j = dx ∧ ℰ^{j−1} ⊕ ℰ^{j,j}` (the inductive step of Theorem 1.4).

* `isHomogeneousForm_eq_zero_of_lt` — there are no `k`-forms for `k > m`.
* `eq_zero_of_isHomogeneousForm_of_diracContract_eq_zero` — a `k`-form with `∂_x ⌟ w = 0` and
  `2k > m` vanishes.
* `dxWedge_iterate_eq_zero_of_diracContract_eq_zero`, `diracContract_eq_zero_iff` —
  **Theorem 1.6 for primitive forms**: for a `j`-form, `2j ≤ m`,
  `∂_x ⌟ w = 0 ↔ (dx)^{m−2j+1} ∧ w = 0`.
* `dxWedge_sum`, `diracContract_sum`, `dxWedge_algebraMap_smul`, `diracContract_algebraMap_smul`,
  `dxWedge_iterate_algebraMap_smul`, `zsmul_eq_algebraMap_smul`, `isHomogeneousForm_add`,
  `isHomogeneousForm_smul`, `isHomogeneousForm_sum`, `isHomogeneousForm_diracContract_iterate`,
  `diracContract_iterate_succ_eq_zero`, `primitiveCoeff_add_mul` — bookkeeping: additivity, real
  scalars, degrees, and the recurrence of the coefficients.
* `primitiveCoeff`, `primitivePart` — `P w = ∑_{i ≤ j} a_i (dx)^i (∂_x ⌟)^i w`, `a_0 = 1`,
  `a_{i+1} = −a_i/((i + 1)(2j − m − i − 2))`.
* `diracContract_primitivePart` — `∂_x ⌟ P w = 0`, by telescoping the commutator identity
  `diracContract_dxWedge_iterate`.
* `exists_primitive_add_dxWedge` — **the splitting, existence**: every `j`-form, `2j ≤ m`, is
  `p + dx ∧ t` with `p` a primitive `j`-form and `t` a `(j − 1)`-form.
* `eq_zero_of_primitive_add_dxWedge` — **the splitting, uniqueness**: if `p + dx ∧ t = 0` with `p`
  primitive, then `p = 0` and `t = 0`.

## Deviations from the source

The source proves the splitting by the isomorphism of Lemma 1.3 and a dimension count; here the
primitive part is the explicit polynomial `P` in `dx ∧ ·` and `∂_x ⌟ ·`, valid for forms with
values in any left `Cl_{0,m}`-module, and the forms are taken at one point. Only the inductive
step of Theorem 1.4 is stated; the full decomposition `ℰ^k = ⊕_j (dx)^{k−j} ℰ^{j,j}` follows by
iterating it and is not written out.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

namespace CliffordAnalysis

variable {m : ℕ} {S : Type*} [AddCommGroup S] [Module (EuclideanCliffordAlgebra m) S]

omit [Module (EuclideanCliffordAlgebra m) S] in
/-- There are no `k`-forms for `k > m`. -/
theorem isHomogeneousForm_eq_zero_of_lt {k : ℕ} (hk : m < k) {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm k w) : w = 0 := by
  funext A
  refine hw A fun h => ?_
  have := (card_le_univ A).trans_eq (Fintype.card_fin m)
  omega

/-- A `k`-form with `∂_x ⌟ w = 0` and `2k > m` vanishes. -/
theorem eq_zero_of_isHomogeneousForm_of_diracContract_eq_zero {k : ℕ} (hk : m < 2 * k)
    {w : Finset (Fin m) → S} (hw : IsHomogeneousForm k w) (hp : diracContract w = 0) : w = 0 := by
  have hdesc : ∀ r : ℕ, dxWedge^[r + 1] w = 0 → dxWedge^[r] w = 0 := fun r h => by
    have h1 := diracContract_dxWedge_iterate hw r
    rw [h, diracContract_zero, hp, dxWedge_iterate_zero, zero_add] at h1
    exact eq_zero_of_zsmul_fun_eq_zero m (mul_ne_zero (by omega) (by omega)) h1.symm
  have htop : dxWedge^[m + 1] w = 0 :=
    isHomogeneousForm_eq_zero_of_lt (by omega) (isHomogeneousForm_dxWedge_iterate hw (m + 1))
  have : ∀ r, dxWedge^[m + 1 - r] w = 0 := by
    intro r
    induction r with
    | zero => simpa using htop
    | succ r ih =>
      by_cases hr : r < m + 1
      · exact hdesc _ (by rwa [show m + 1 - r = m + 1 - (r + 1) + 1 by omega] at ih)
      · rwa [show m + 1 - (r + 1) = m + 1 - r by omega]
  simpa using this (m + 1)

/-- **`∂_x ⌟ w = 0` gives `(dx)^{m−2j+1} ∧ w = 0`** ([DSS92, IV.1, Theorem 1.6, p. 366]). -/
theorem dxWedge_iterate_eq_zero_of_diracContract_eq_zero {j : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm j w) (hj : 2 * j ≤ m) (hp : diracContract w = 0) :
    dxWedge^[m - 2 * j + 1] w = 0 := by
  refine eq_zero_of_isHomogeneousForm_of_diracContract_eq_zero (k := j + (m - 2 * j + 1)) (by omega)
    (isHomogeneousForm_dxWedge_iterate hw _) ?_
  rw [diracContract_dxWedge_iterate hw, hp, dxWedge_iterate_zero, zero_add]
  have hc : (((m - 2 * j : ℕ) : ℤ) + 1) * (2 * (j : ℤ) - m + ((m - 2 * j : ℕ) : ℤ)) = 0 := by
    push_cast [hj]
    ring
  rw [hc, zero_smul]

/-- **Theorem 1.6 for primitive forms** ([DSS92, IV.1, Definition 1.2, p. 361; Theorem 1.6,
p. 366]): for a `j`-form, `2j ≤ m`, `∂_x ⌟ w = 0 ↔ (dx)^{m−2j+1} ∧ w = 0`. -/
theorem diracContract_eq_zero_iff {j : ℕ} {w : Finset (Fin m) → S} (hw : IsHomogeneousForm j w)
    (hj : 2 * j ≤ m) : diracContract w = 0 ↔ dxWedge^[m - 2 * j + 1] w = 0 :=
  ⟨dxWedge_iterate_eq_zero_of_diracContract_eq_zero hw hj,
    diracContract_eq_zero_of_dxWedge_iterate_eq_zero hw hj⟩

/-- **The splitting, uniqueness**: for `2j ≤ m`, a primitive `j`-form `p` (`∂_x ⌟ p = 0`) and a
`(j − 1)`-form `t` with `p + dx ∧ t = 0` vanish. -/
theorem eq_zero_of_primitive_add_dxWedge {j : ℕ} {p t : Finset (Fin m) → S}
    (hp : IsHomogeneousForm (j + 1) p) (hj : 2 * (j + 1) ≤ m) (hpp : diracContract p = 0)
    (ht : IsHomogeneousForm j t) (h : p + dxWedge t = 0) : p = 0 ∧ t = 0 := by
  have hpt : p = -dxWedge t := eq_neg_of_add_eq_zero_left h
  have h1 := dxWedge_iterate_eq_zero_of_diracContract_eq_zero hp hj hpp
  have ht0 : t = 0 := by
    refine eq_zero_of_dxWedge_iterate_eq_zero j t ht (by omega) ?_
    have hneg : ∀ r : ℕ, dxWedge^[r] (-dxWedge t) = -dxWedge^[r] (dxWedge t) := fun r => by
      have := dxWedge_iterate_zsmul (-1) (dxWedge t) r
      simpa using this
    rw [hpt, hneg, neg_eq_zero, ← Function.iterate_succ_apply] at h1
    rwa [show m - 2 * j = (m - 2 * (j + 1) + 1).succ by omega]
  refine ⟨?_, ht0⟩
  rw [hpt, ht0, dxWedge_zero, neg_zero]

/-! ### The primitive part -/

/-- The real scalar `r` acting on forms through `ℝ → Cl_{0,m}`. -/
local notation "ρ" r:max => algebraMap ℝ (EuclideanCliffordAlgebra m) r

theorem dxWedge_sum {ι : Type*} (s : Finset ι) (f : ι → Finset (Fin m) → S) :
    dxWedge (∑ i ∈ s, f i) = ∑ i ∈ s, dxWedge (f i) := by
  funext B
  simp only [dxWedge, Finset.sum_apply, smul_sum]
  exact sum_comm

theorem diracContract_sum {ι : Type*} (s : Finset ι) (f : ι → Finset (Fin m) → S) :
    diracContract (∑ i ∈ s, f i) = ∑ i ∈ s, diracContract (f i) := by
  funext A
  simp only [diracContract, Finset.sum_apply, smul_sum]
  exact sum_comm

theorem dxWedge_algebraMap_smul (r : ℝ) (w : Finset (Fin m) → S) :
    dxWedge ((ρ r) • w) = (ρ r) • dxWedge w := by
  funext B
  simp only [dxWedge, Pi.smul_apply, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul, Algebra.commutes]

theorem diracContract_algebraMap_smul (r : ℝ) (w : Finset (Fin m) → S) :
    diracContract ((ρ r) • w) = (ρ r) • diracContract w := by
  funext A
  simp only [diracContract, Pi.smul_apply, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul, Algebra.commutes]

theorem dxWedge_iterate_algebraMap_smul (r : ℝ) (w : Finset (Fin m) → S) (n : ℕ) :
    dxWedge^[n] ((ρ r) • w) = (ρ r) • dxWedge^[n] w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, dxWedge_algebraMap_smul,
      Function.iterate_succ_apply']

theorem zsmul_eq_algebraMap_smul (n : ℤ) (w : Finset (Fin m) → S) : n • w = (ρ (n : ℝ)) • w := by
  rw [map_intCast, Int.cast_smul_eq_zsmul]

omit [Module (EuclideanCliffordAlgebra m) S] in
theorem isHomogeneousForm_add {k : ℕ} {w v : Finset (Fin m) → S} (hw : IsHomogeneousForm k w)
    (hv : IsHomogeneousForm k v) : IsHomogeneousForm k (w + v) := fun A hA => by
  rw [Pi.add_apply, hw A hA, hv A hA, add_zero]

theorem isHomogeneousForm_smul {k : ℕ} (c : EuclideanCliffordAlgebra m) {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm k w) : IsHomogeneousForm k (c • w) := fun A hA => by
  rw [Pi.smul_apply, hw A hA, smul_zero]

omit [Module (EuclideanCliffordAlgebra m) S] in
theorem isHomogeneousForm_sum {ι : Type*} (s : Finset ι) {k : ℕ} {f : ι → Finset (Fin m) → S}
    (hf : ∀ i ∈ s, IsHomogeneousForm k (f i)) : IsHomogeneousForm k (∑ i ∈ s, f i) := fun A hA => by
  rw [Finset.sum_apply]
  exact sum_eq_zero fun i hi => hf i hi A hA

/-- `(∂_x ⌟)^i` of a `j`-form is a `(j − i)`-form, `i ≤ j`. -/
theorem isHomogeneousForm_diracContract_iterate {j : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm j w) : ∀ i ≤ j, IsHomogeneousForm (j - i) (diracContract^[i] w)
  | 0, _ => by simpa using hw
  | i + 1, hi => by
    rw [Function.iterate_succ_apply']
    have h := isHomogeneousForm_diracContract_iterate hw i (by omega)
    rw [show j - i = (j - (i + 1)) + 1 by omega] at h
    exact isHomogeneousForm_diracContract h

/-- `(∂_x ⌟)^{j+1}` kills `j`-forms. -/
theorem diracContract_iterate_succ_eq_zero {j : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm j w) : diracContract^[j + 1] w = 0 := by
  rw [Function.iterate_succ_apply']
  have h := isHomogeneousForm_diracContract_iterate hw j le_rfl
  rw [Nat.sub_self] at h
  exact diracContract_of_isHomogeneousForm_zero h

/-- The coefficients `a_0 = 1`, `a_{i+1} = −a_i/((i + 1)(2j − m − i − 2))` of the primitive part. -/
noncomputable def primitiveCoeff (m j : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => -primitiveCoeff m j i / ((i + 1) * (2 * j - m - i - 2))

/-- The recurrence `a_i + a_{i+1} (i + 1)(2j − m − i − 2) = 0`, for `2j ≤ m`. -/
theorem primitiveCoeff_add_mul (hj : 2 * j ≤ m) (i : ℕ) :
    primitiveCoeff m j i + primitiveCoeff m j (i + 1) * (((i + 1 : ℕ) : ℤ) *
      (2 * (j : ℤ) - m - i - 2) : ℤ) = 0 := by
  have : (2 * j : ℝ) ≤ m := by exact_mod_cast hj
  have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (2 * j : ℝ) - m - i - 2 ≠ 0 := by linarith
  rw [primitiveCoeff]
  push_cast
  field_simp
  ring

/-- **The primitive part** `P w = ∑_{i ≤ j} a_i (dx)^i (∂_x ⌟)^i w` of a `j`-form. -/
noncomputable def primitivePart (j : ℕ) (w : Finset (Fin m) → S) : Finset (Fin m) → S :=
  ∑ i ∈ range (j + 1), (ρ (primitiveCoeff m j i)) • dxWedge^[i] (diracContract^[i] w)

/-- **`∂_x ⌟ P w = 0`** for a `j`-form `w`, `2j ≤ m`. -/
theorem diracContract_primitivePart {j : ℕ} {w : Finset (Fin m) → S} (hw : IsHomogeneousForm j w)
    (hj : 2 * j ≤ m) : diracContract (primitivePart j w) = 0 := by
  set T : ℕ → Finset (Fin m) → S := fun i => dxWedge^[i] (diracContract^[i + 1] w) with hT
  have hterm : ∀ r < j, diracContract (dxWedge^[r + 1] (diracContract^[r + 1] w)) =
      T (r + 1) + (ρ ((((r + 1 : ℕ) : ℤ) * (2 * (j : ℤ) - m - r - 2) : ℤ) : ℝ)) • T r := by
    intro r hr
    have hh := isHomogeneousForm_diracContract_iterate hw (r + 1) (by omega)
    rw [diracContract_dxWedge_iterate hh r, zsmul_eq_algebraMap_smul, hT]
    simp only
    rw [← Function.iterate_succ_apply' diracContract (r + 1)]
    congr 3
    push_cast
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [primitivePart, diracContract_sum, sum_range_succ']
  simp only [diracContract_algebraMap_smul]
  rw [sum_congr rfl fun r hr => by rw [hterm r (mem_range.1 hr)]]
  simp only [smul_add, smul_smul, ← map_mul, sum_add_distrib]
  have h0 : diracContract (dxWedge^[0] (diracContract^[0] w)) = T 0 := rfl
  rw [h0]
  -- collect `∑_{r<j} a_{r+1} T_{r+1} + a_0 T_0 = ∑_{i ≤ j} a_i T_i`
  have hcollect : ∑ r ∈ range j, (ρ (primitiveCoeff m j (r + 1))) • T (r + 1) +
      (ρ (primitiveCoeff m j 0)) • T 0 =
      ∑ r ∈ range j, (ρ (primitiveCoeff m j r)) • T r + (ρ (primitiveCoeff m j j)) • T j := by
    rw [← sum_range_succ' (fun i => (ρ (primitiveCoeff m j i)) • T i), sum_range_succ]
  have hTj : T j = 0 := by
    rw [hT]
    simp only
    rw [diracContract_iterate_succ_eq_zero hw, dxWedge_iterate_zero]
  rw [add_comm (∑ r ∈ range j, _) (∑ r ∈ range j, _), add_assoc, hcollect, hTj, smul_zero,
    add_zero, ← sum_add_distrib]
  refine sum_eq_zero fun r _ => ?_
  rw [← add_smul, ← map_add, add_comm, primitiveCoeff_add_mul hj r, map_zero, zero_smul]

/-- **The splitting, existence** ([DSS92, IV.1, Theorem 1.4, p. 363]): every `j`-form, `2j ≤ m`,
is `p + dx ∧ t` with `p` a primitive `j`-form (`∂_x ⌟ p = 0`) and `t` a `(j − 1)`-form. -/
theorem exists_primitive_add_dxWedge {j : ℕ} {w : Finset (Fin m) → S} (hw : IsHomogeneousForm j w)
    (hj : 2 * j ≤ m) :
    ∃ p t : Finset (Fin m) → S, IsHomogeneousForm j p ∧ diracContract p = 0 ∧
      IsHomogeneousForm (j - 1) t ∧ w = p + dxWedge t := by
  refine ⟨primitivePart j w, ∑ r ∈ range j, (ρ (-primitiveCoeff m j (r + 1))) •
    dxWedge^[r] (diracContract^[r + 1] w), ?_, diracContract_primitivePart hw hj, ?_, ?_⟩
  · refine isHomogeneousForm_sum _ fun i hi => isHomogeneousForm_smul _ ?_
    have h := isHomogeneousForm_dxWedge_iterate
      (isHomogeneousForm_diracContract_iterate hw i (by have := mem_range.1 hi; omega)) i
    rwa [Nat.sub_add_cancel (by have := mem_range.1 hi; omega)] at h
  · refine isHomogeneousForm_sum _ fun r hr => isHomogeneousForm_smul _ ?_
    have h := isHomogeneousForm_dxWedge_iterate
      (isHomogeneousForm_diracContract_iterate hw (r + 1) (by have := mem_range.1 hr; omega)) r
    rwa [show j - (r + 1) + r = j - 1 by have := mem_range.1 hr; omega] at h
  · have hsum : ∀ r : ℕ, dxWedge ((ρ (-primitiveCoeff m j (r + 1))) •
        dxWedge^[r] (diracContract^[r + 1] w)) =
        -((ρ (primitiveCoeff m j (r + 1))) • dxWedge^[r + 1] (diracContract^[r + 1] w)) := by
      intro r
      rw [dxWedge_algebraMap_smul, ← Function.iterate_succ_apply' dxWedge, map_neg, neg_smul]
    have ha0 : primitiveCoeff m j 0 = 1 := rfl
    rw [primitivePart, sum_range_succ', dxWedge_sum]
    simp only [hsum, sum_neg_distrib, ha0, map_one, one_smul, Function.iterate_zero, id_eq]
    abel

end CliffordAnalysis
