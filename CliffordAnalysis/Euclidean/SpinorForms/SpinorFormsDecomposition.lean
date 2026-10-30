/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsPrimitive

/-!
# The decomposition `ℰ^k = ⊕_j (dx)^{k−j} ℰ^{j,j}` for `k ≤ m/2`

[DSS92, IV.1, Theorem 1.4, p. 363; Theorem 1.6, p. 365]: with `ℰ^{j,j}` the primitive `j`-forms
(`∂_x ⌟ p = 0`, `primitivePart`), every `k`-form, `2k ≤ m`, is uniquely
`∑_{j ≤ k} (dx)^{k−j} p_j` with `p_j ∈ ℰ^{j,j}`; and `ℰ^{k,j} = (dx)^{k−j} ℰ^{j,j}` is also
`(∂_x ⌟)^{m−j−k} ℰ^{m−j,j}`.

* `IsPrimitiveForm` — `ℰ^{j,j}`: a `j`-form with `∂_x ⌟ p = 0`; `diracContract_iterate_zsmul`,
  `diracContract_iterate_algebraMap_smul` — scalars through `(∂_x ⌟)^r`.
* `lefschetzCoeff`, `diracContract_iterate_dxWedge_iterate_of_primitive` — for a primitive
  `j`-form `p`, `(∂_x ⌟)^n (dx)^{r+n} p = ∏_{i<n} (r + i + 1)(2j − m + r + i) · (dx)^r p`
  (Lemma 1.8 iterated); `lefschetzCoeff_ne_zero` — nonzero for `r + n ≤ m − 2j`.
* `exists_lefschetz_decomposition` — **Theorem 1.4, existence, `k ≤ m/2`**: every `k`-form is
  `∑_{j ≤ k} (dx)^{k−j} p_j`, `p_j` primitive `j`-forms (iterating
  `exists_primitive_add_dxWedge`).
* `lefschetz_decomposition_unique` — **uniqueness**: `∑_{j ≤ k} (dx)^{k−j} p_j = 0` forces every
  `p_j = 0` (iterating `eq_zero_of_primitive_add_dxWedge`).
* `exists_diracContract_iterate_eq` — every `k`-form, `2k ≤ m`, is `(∂_x ⌟)^{m−2k} v` for an
  `(m − k)`-form `v`.
* `exists_dxWedge_iterate_primitive_iff` — **Theorem 1.6, the description of `ℰ^{k,j}`**: for
  `j ≤ k ≤ m − j`, `w = (dx)^{k−j} p` with `p ∈ ℰ^{j,j}` exactly when
  `w = (∂_x ⌟)^{m−j−k} w'` with `w' = (dx)^{m−2j} p' ∈ ℰ^{m−j,j}`.

## Deviations from the source

The source obtains the decomposition from the isomorphisms of Lemma 1.3 and dimensions; here it
is built from the explicit primitive part, for forms at one point with values in any left
`Cl_{0,m}`-module. A decomposition is a family `p : ℕ → forms` read on `j ≤ k`.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

namespace CliffordAnalysis

variable {m : ℕ} {S : Type*} [AddCommGroup S] [Module (EuclideanCliffordAlgebra m) S]

/-- `w` is a primitive `j`-form: a `j`-form with `∂_x ⌟ w = 0` (`ℰ^{j,j}`, for `2j ≤ m`). -/
def IsPrimitiveForm (j : ℕ) (w : Finset (Fin m) → S) : Prop :=
  IsHomogeneousForm j w ∧ diracContract w = 0

theorem diracContract_iterate_zsmul (n : ℤ) (w : Finset (Fin m) → S) (r : ℕ) :
    diracContract^[r] (n • w) = n • diracContract^[r] w := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, diracContract_zsmul,
      Function.iterate_succ_apply']

theorem diracContract_iterate_algebraMap_smul (c : ℝ) (w : Finset (Fin m) → S) (r : ℕ) :
    diracContract^[r] ((algebraMap ℝ (EuclideanCliffordAlgebra m) c) • w) =
      (algebraMap ℝ (EuclideanCliffordAlgebra m) c) • diracContract^[r] w := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, diracContract_algebraMap_smul,
      Function.iterate_succ_apply']

/-- The constant `∏_{i<n} (r + i + 1)(2j − m + r + i)`. -/
def lefschetzCoeff (m j r n : ℕ) : ℤ :=
  ∏ i ∈ range n, (((r + i + 1 : ℕ) : ℤ) * (2 * (j : ℤ) - m + ((r + i : ℕ) : ℤ)))

theorem lefschetzCoeff_ne_zero {j r n : ℕ} (h : r + n + 2 * j ≤ m) :
    lefschetzCoeff m j r n ≠ 0 := by
  rw [lefschetzCoeff, prod_ne_zero_iff]
  intro i hi
  have := mem_range.1 hi
  exact mul_ne_zero (by positivity) (by push_cast; omega)

/-- **Lemma 1.8 iterated**: for a primitive `j`-form `p`,
`(∂_x ⌟)^n (dx)^{r+n} p = ∏_{i<n} (r + i + 1)(2j − m + r + i) · (dx)^r p`. -/
theorem diracContract_iterate_dxWedge_iterate_of_primitive {j : ℕ} {p : Finset (Fin m) → S}
    (hp : IsPrimitiveForm j p) (r : ℕ) :
    ∀ n : ℕ, diracContract^[n] (dxWedge^[r + n] p) = lefschetzCoeff m j r n • dxWedge^[r] p
  | 0 => by simp [lefschetzCoeff]
  | n + 1 => by
    rw [Function.iterate_succ_apply, show r + (n + 1) = (r + n) + 1 by omega,
      Function.iterate_succ_apply', diracContract_dxWedge_iterate_of_primitive hp.1 hp.2,
      diracContract_iterate_zsmul, diracContract_iterate_dxWedge_iterate_of_primitive hp r n,
      smul_smul]
    congr 1
    rw [lefschetzCoeff, lefschetzCoeff, prod_range_succ, mul_comm]
    congr 1

/-- **Theorem 1.4, existence, `k ≤ m/2`** ([DSS92, IV.1, Theorem 1.4, p. 363]): every `k`-form,
`2k ≤ m`, is `∑_{j ≤ k} (dx)^{k−j} p_j` with `p_j` primitive `j`-forms. -/
theorem exists_lefschetz_decomposition :
    ∀ {k : ℕ} {w : Finset (Fin m) → S}, IsHomogeneousForm k w → 2 * k ≤ m →
      ∃ p : ℕ → Finset (Fin m) → S, (∀ j ≤ k, IsPrimitiveForm j (p j)) ∧
        w = ∑ j ∈ range (k + 1), dxWedge^[k - j] (p j)
  | 0, w, hw, _ => ⟨fun _ => w, fun j hj => by
      obtain rfl : j = 0 := by omega
      exact ⟨hw, diracContract_of_isHomogeneousForm_zero hw⟩, by simp⟩
  | k + 1, w, hw, hk => by
    obtain ⟨q, t, hq, hqp, ht, rfl⟩ := exists_primitive_add_dxWedge hw hk
    obtain ⟨p, hp, rfl⟩ := exists_lefschetz_decomposition (k := k) ht (by omega)
    refine ⟨fun j => if j = k + 1 then q else p j, fun j hj => ?_, ?_⟩
    · by_cases h : j = k + 1
      · subst h
        simp only [↓reduceIte]
        exact ⟨hq, hqp⟩
      · simpa [h] using hp j (by omega)
    · have hsplit : ∑ j ∈ range (k + 1 + 1),
          dxWedge^[k + 1 - j] (if j = k + 1 then q else p j) =
          q + dxWedge (∑ j ∈ range (k + 1), dxWedge^[k - j] (p j)) := by
        rw [sum_range_succ (fun j => dxWedge^[k + 1 - j] (if j = k + 1 then q else p j)),
          dxWedge_sum, add_comm]
        simp only [Nat.sub_self, Function.iterate_zero, id_eq, ↓reduceIte]
        congr 1
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.1 hj
        simp only [show j ≠ k + 1 by omega, ↓reduceIte]
        rw [show k + 1 - j = (k - j) + 1 by omega, Function.iterate_succ_apply']
      exact hsplit.symm

/-- **Theorem 1.4, uniqueness, `k ≤ m/2`**: if `∑_{j ≤ k} (dx)^{k−j} p_j = 0` with `p_j`
primitive `j`-forms, every `p_j` vanishes. -/
theorem lefschetz_decomposition_unique :
    ∀ {k : ℕ} {p : ℕ → Finset (Fin m) → S}, (∀ j ≤ k, IsPrimitiveForm j (p j)) → 2 * k ≤ m →
      ∑ j ∈ range (k + 1), dxWedge^[k - j] (p j) = 0 → ∀ j ≤ k, p j = 0
  | 0, p, _, _, h => fun j hj => by
    obtain rfl : j = 0 := by omega
    simpa using h
  | k + 1, p, hp, hk, h => by
    have hsplit : ∑ j ∈ range (k + 2), dxWedge^[k + 1 - j] (p j) =
        p (k + 1) + dxWedge (∑ j ∈ range (k + 1), dxWedge^[k - j] (p j)) := by
      rw [sum_range_succ, dxWedge_sum, add_comm]
      simp only [Nat.sub_self, Function.iterate_zero, id_eq]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [show k + 1 - j = (k - j) + 1 by have := mem_range.1 hj; omega,
        Function.iterate_succ_apply']
    have ht : IsHomogeneousForm k (∑ j ∈ range (k + 1), dxWedge^[k - j] (p j)) :=
      isHomogeneousForm_sum _ fun j hj => by
        have h1 := isHomogeneousForm_dxWedge_iterate (hp j (by have := mem_range.1 hj; omega)).1
          (k - j)
        rwa [show j + (k - j) = k by have := mem_range.1 hj; omega] at h1
    rw [hsplit] at h
    obtain ⟨h1, h2⟩ := eq_zero_of_primitive_add_dxWedge (hp (k + 1) le_rfl).1 hk
      (hp (k + 1) le_rfl).2 ht h
    intro j hj
    rcases Nat.lt_or_ge j (k + 1) with hjk | hjk
    · exact lefschetz_decomposition_unique (k := k) (fun i hi => hp i (by omega)) (by omega) h2
        j (by omega)
    · obtain rfl : j = k + 1 := by omega
      exact h1

/-- Every `k`-form, `2k ≤ m`, is `(∂_x ⌟)^{m−2k} v` for an `(m − k)`-form `v`. -/
theorem exists_diracContract_iterate_eq {k : ℕ} {w : Finset (Fin m) → S}
    (hw : IsHomogeneousForm k w) (hk : 2 * k ≤ m) :
    ∃ v : Finset (Fin m) → S, IsHomogeneousForm (m - k) v ∧ diracContract^[m - 2 * k] v = w := by
  obtain ⟨p, hp, rfl⟩ := exists_lefschetz_decomposition hw hk
  set c : ℕ → ℝ := fun j => ((lefschetzCoeff m j (k - j) (m - 2 * k) : ℤ) : ℝ)⁻¹ with hc
  refine ⟨∑ j ∈ range (k + 1), (algebraMap ℝ (EuclideanCliffordAlgebra m) (c j)) •
    dxWedge^[k - j + (m - 2 * k)] (p j), ?_, ?_⟩
  · refine isHomogeneousForm_sum _ fun j hj => isHomogeneousForm_smul _ ?_
    have h1 := isHomogeneousForm_dxWedge_iterate (hp j (by have := mem_range.1 hj; omega)).1
      (k - j + (m - 2 * k))
    rwa [show j + (k - j + (m - 2 * k)) = m - k by have := mem_range.1 hj; omega] at h1
  · have hsum : ∀ n (f : ℕ → Finset (Fin m) → S), diracContract^[n] (∑ j ∈ range (k + 1), f j) =
        ∑ j ∈ range (k + 1), diracContract^[n] (f j) := by
      intro n f
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, diracContract_sum]
        exact sum_congr rfl fun _ _ => (Function.iterate_succ_apply' _ _ _).symm
    rw [hsum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [diracContract_iterate_algebraMap_smul,
      diracContract_iterate_dxWedge_iterate_of_primitive (hp j (by omega)),
      zsmul_eq_algebraMap_smul, smul_smul, ← map_mul, hc]
    simp only
    rw [inv_mul_cancel₀ (by exact_mod_cast lefschetzCoeff_ne_zero (by omega)), map_one, one_smul]

/-- **Theorem 1.6, the description of `ℰ^{k,j}`** ([DSS92, IV.1, Theorem 1.6, p. 365]): for
`j ≤ k ≤ m − j`, a form is `(dx)^{k−j} p` with `p` a primitive `j`-form exactly when it is
`(∂_x ⌟)^{m−j−k} w'` with `w' = (dx)^{m−2j} p'`, `p'` a primitive `j`-form. -/
theorem exists_dxWedge_iterate_primitive_iff {j k : ℕ} (hjk : j ≤ k) (hkm : k + j ≤ m)
    (w : Finset (Fin m) → S) :
    (∃ p, IsPrimitiveForm j p ∧ w = dxWedge^[k - j] p) ↔
      ∃ p', IsPrimitiveForm j p' ∧ w = diracContract^[m - j - k] (dxWedge^[m - 2 * j] p') := by
  have hkey : ∀ p : Finset (Fin m) → S, IsPrimitiveForm j p →
      diracContract^[m - j - k] (dxWedge^[m - 2 * j] p) =
      lefschetzCoeff m j (k - j) (m - j - k) • dxWedge^[k - j] p := fun p hp => by
    rw [show m - 2 * j = (k - j) + (m - j - k) by omega]
    exact diracContract_iterate_dxWedge_iterate_of_primitive hp _ _
  have hne : ((lefschetzCoeff m j (k - j) (m - j - k) : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast lefschetzCoeff_ne_zero (by omega)
  constructor
  · rintro ⟨p, hp, rfl⟩
    set c : ℝ := ((lefschetzCoeff m j (k - j) (m - j - k) : ℤ) : ℝ)⁻¹
    have hp2 : IsPrimitiveForm j ((algebraMap ℝ (EuclideanCliffordAlgebra m) c) • p) :=
      ⟨isHomogeneousForm_smul (algebraMap ℝ (EuclideanCliffordAlgebra m) c) hp.1,
        by rw [diracContract_algebraMap_smul, hp.2, smul_zero]⟩
    refine ⟨(algebraMap ℝ (EuclideanCliffordAlgebra m) c) • p, hp2, ?_⟩
    rw [hkey _ hp2, dxWedge_iterate_algebraMap_smul, zsmul_eq_algebraMap_smul, smul_smul,
      ← map_mul, mul_inv_cancel₀ hne, map_one, one_smul]
  · rintro ⟨p', hp', rfl⟩
    refine ⟨(lefschetzCoeff m j (k - j) (m - j - k)) • p',
      ⟨fun A hA => by rw [Pi.smul_apply, hp'.1 A hA, smul_zero], by
        rw [diracContract_zsmul, hp'.2, smul_zero]⟩, ?_⟩
    rw [hkey p' hp', dxWedge_iterate_zsmul]

end CliffordAnalysis
