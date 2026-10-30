/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsDimension

/-!
# The dimensions of `ℰ^{k′}` and `ℰ^{k″}` in every degree

[DSS92, IV.3, Lemma 3.2, pp. 374–375, and the remarks after Definition 3.3, p. 375]: for forms
at one point with values in a finite-dimensional real Clifford module `S`, `m ≥ 1`,

`dim ℰ^{k′} = C(m − 1, k) dim S` (`k ≤ m`), `dim ℰ^{k″} = C(m − 1, k − 1) dim S` (`1 ≤ k ≤ m`),

for both choices `M`, `M̃` of the middle splitting; in the middle degree `2k = m` the two pieces
have the same dimension `C(m − 1, k) = C(m − 1, k − 1)`.

* `pieceSumLinear`, `pieceSumSubmodule`, `pieceSumLinear_injective`,
  `finrank_pieceSumSubmodule` — `⊕_{i ∈ L} ℰ^{k,i}` as the image of `(p_i) ↦ ∑ (dx)^{k−i} p_i`,
  of dimension `∑_{i ∈ L} dim ℰ^{i,i}` for `L ⊆ {0, …, min(k, m − k)}`;
  `primeFormSubmodule_eq_pieceSumSubmodule`.
* `evenPieces`, `filter_not_even_eq_evenPieces`, `filter_odd_eq_evenPieces`,
  `range_sdiff_evenPieces`, `range_sdiff_filter_odd` — the index sets: `i ≤ N` with `N − i` even,
  and the shift of the odd ones to `N − 1`.
* `finrank_primitiveFormSubmodule_eq_int` — `dim ℰ^{i,i} = c_i dim S`, `2i ≤ m`.
* `sum_finrank_evenPieces` — `∑_{i ≤ N, N − i even} dim ℰ^{i,i} = C(m − 1, N) dim S`.
* `finrank_primeForms`, `finrank_doublePrimeForms` — **`dim ℰ^{k′} = C(m − 1, k) dim S`** and
  **`dim ℰ^{k″} = C(m − 1, k − 1) dim S`** in every degree.

## Deviations from the source

The source states `dim ℰ^{k′} = C(m − 1, k)` for `m` odd and `1 ≤ k ≤ (m − 1)/2` (Lemma 3.2) and
the equality of the middle dimensions for `m` even, counted in units of `dim S`; here the factor
`dim S` is explicit and every degree is covered.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset Module

namespace CliffordAnalysis

variable {m : ℕ} {S : Type*} [AddCommGroup S] [Module (EuclideanCliffordAlgebra m) S]
  [Module ℝ S] [IsScalarTower ℝ (EuclideanCliffordAlgebra m) S]

variable (m S) in
/-- `(p_i)_{i ∈ L} ↦ ∑_{i ∈ L} (dx)^{k−i} p_i`, `p_i ∈ ℰ^{i,i}`. -/
def pieceSumLinear (k : ℕ) (L : Finset ℕ) :
    ((i : ↥L) → primitiveFormSubmodule m S i) →ₗ[ℝ] (Finset (Fin m) → S) :=
  ∑ i : ↥L, (dxWedgeLinear m S ^ (k - i)) ∘ₗ
    (primitiveFormSubmodule m S i).subtype ∘ₗ LinearMap.proj i

variable (m S) in
/-- **`⊕_{i ∈ L} ℰ^{k,i}`** as a real subspace. -/
def pieceSumSubmodule (k : ℕ) (L : Finset ℕ) : Submodule ℝ (Finset (Fin m) → S) :=
  LinearMap.range (pieceSumLinear m S k L)

theorem primeFormSubmodule_eq_pieceSumSubmodule (b : Bool) (k : ℕ) :
    primeFormSubmodule m S b k = pieceSumSubmodule m S k (primePieces m b k) := rfl

theorem pieceSumLinear_injective {k : ℕ} (hkm : k ≤ m) {L : Finset ℕ}
    (hL : ∀ i ∈ L, i ≤ min k (m - k)) : Function.Injective (pieceSumLinear m S k L) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro p hp
  rw [LinearMap.mem_ker, pieceSumLinear, LinearMap.sum_apply] at hp
  have hp' : ∑ i ∈ L, dxWedge^[k - i]
      (if h : i ∈ L then (p ⟨i, h⟩ : Finset (Fin m) → S) else 0) = 0 := by
    rw [← hp, ← sum_coe_sort L]
    refine sum_congr rfl fun i _ => ?_
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_subtype,
      dxWedgeLinear_pow_apply, i.2, ↓reduceDIte]
  have h0 := pieceSum_eq_zero hkm hL
    (q := fun i => if h : i ∈ L then (p ⟨i, h⟩ : Finset (Fin m) → S) else 0)
    (fun l hl => by simp only [hl, ↓reduceDIte]; exact (p ⟨l, hl⟩).2) hp'
  funext i
  have := h0 i i.2
  simp only [i.2, ↓reduceDIte] at this
  exact Subtype.ext this

variable [FiniteDimensional ℝ S]

theorem finrank_pieceSumSubmodule {k : ℕ} (hkm : k ≤ m) {L : Finset ℕ}
    (hL : ∀ i ∈ L, i ≤ min k (m - k)) :
    finrank ℝ (pieceSumSubmodule m S k L) =
      ∑ i ∈ L, finrank ℝ (primitiveFormSubmodule m S i) := by
  rw [pieceSumSubmodule, LinearMap.finrank_range_of_inj (pieceSumLinear_injective hkm hL),
    Module.finrank_pi_fintype,
    sum_coe_sort L (fun i => finrank ℝ (primitiveFormSubmodule m S i))]

/-! ### The index sets -/

/-- The indices `i ≤ N` with `N − i` even. -/
def evenPieces (N : ℕ) : Finset ℕ := (range (N + 1)).filter (fun i => Even (N - i))

theorem filter_not_even_eq_evenPieces {N : ℕ} (hN : 1 ≤ N) :
    (range (N + 1)).filter (fun i => ¬Even (N - i)) = evenPieces (N - 1) := by
  ext i
  simp only [evenPieces, mem_filter, mem_range]
  constructor
  · rintro ⟨hi, he⟩
    have hiN : i ≠ N := by rintro rfl; exact he (by rw [Nat.sub_self]; decide)
    refine ⟨by omega, ?_⟩
    rw [show N - i = (N - 1 - i) + 1 by omega, Nat.even_add_one, not_not] at he
    exact he
  · rintro ⟨hi, he⟩
    refine ⟨by omega, ?_⟩
    rw [show N - i = (N - 1 - i) + 1 by omega, Nat.even_add_one, not_not]
    exact he

theorem filter_odd_eq_evenPieces {N : ℕ} (hN : 1 ≤ N) :
    (range (N + 1)).filter (fun i => Odd (N - i)) = evenPieces (N - 1) := by
  rw [← filter_not_even_eq_evenPieces hN]
  exact filter_congr fun i _ => Nat.not_even_iff_odd.symm

theorem range_sdiff_evenPieces {N : ℕ} (hN : 1 ≤ N) :
    range (N + 1) \ evenPieces N = evenPieces (N - 1) := by
  rw [← filter_not_even_eq_evenPieces hN, evenPieces]
  ext i
  simp only [mem_sdiff, mem_filter, mem_range]
  tauto

theorem range_sdiff_filter_odd (N : ℕ) :
    range (N + 1) \ (range (N + 1)).filter (fun i => Odd (N - i)) = evenPieces N := by
  rw [evenPieces]
  ext i
  simp only [mem_sdiff, mem_filter, mem_range, Nat.not_odd_iff_even.symm]
  tauto

/-! ### The dimensions -/

omit [FiniteDimensional ℝ S] in
theorem finrank_primitiveFormSubmodule_eq_int [FiniteDimensional ℝ S] {i : ℕ}
    (hi : 2 * i ≤ m) :
    (finrank ℝ (primitiveFormSubmodule m S i) : ℤ) =
      (if i = 0 then (1 : ℤ) else (m.choose i : ℤ) - (m.choose (i - 1) : ℤ)) * finrank ℝ S := by
  rcases i with _ | j
  · simp [finrank_primitiveFormSubmodule_zero]
  · have h := finrank_homogeneousFormSubmodule_succ (m := m) (S := S) (j := j) hi
    rw [finrank_homogeneousFormSubmodule, finrank_homogeneousFormSubmodule] at h
    simp only [show j + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
    have h' : (m.choose (j + 1) : ℤ) * finrank ℝ S =
        finrank ℝ (primitiveFormSubmodule m S (j + 1)) + (m.choose j : ℤ) * finrank ℝ S := by
      exact_mod_cast h
    linear_combination -h'

/-- `∑_{i ≤ N, N − i even} dim ℰ^{i,i} = C(m − 1, N) dim S`, `2N ≤ m`, `m ≥ 1`. -/
theorem sum_finrank_evenPieces (hm : 1 ≤ m) {N : ℕ} (hN : 2 * N ≤ m) :
    ∑ i ∈ evenPieces N, finrank ℝ (primitiveFormSubmodule m S i) =
      (m - 1).choose N * finrank ℝ S := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hZ : ((∑ i ∈ evenPieces N, finrank ℝ (primitiveFormSubmodule (n + 1) S i) : ℕ) : ℤ) =
      (n.choose N : ℤ) * finrank ℝ S := by
    push_cast
    rw [sum_congr rfl fun i hi => finrank_primitiveFormSubmodule_eq_int (by
      have := mem_range.1 (mem_filter.1 hi).1; omega), ← sum_mul, evenPieces,
      sum_primePieces_choose n N]
  rw [Nat.add_sub_cancel]
  exact_mod_cast hZ

/-- **`dim ℰ^{k′} = C(m − 1, k) dim S`** ([DSS92, IV.3, Lemma 3.2, p. 374]) for every `k ≤ m` and
both middle splittings, `m ≥ 1`. -/
theorem finrank_primeForms (hm : 1 ≤ m) (b : Bool) {k : ℕ} (hk : k ≤ m) :
    finrank ℝ (pieceSumSubmodule m S k (primePieces m b k)) =
      (m - 1).choose k * finrank ℝ S := by
  rw [finrank_pieceSumSubmodule hk fun i hi => by
    have := mem_range.1 (primePieces_subset b k hi); omega]
  by_cases hc : 2 * k < m ∨ (2 * k = m ∧ b = false)
  · have hset : primePieces m b k = evenPieces k := by
      rw [primePieces, evenPieces]
      split_ifs
      rfl
    rw [hset, sum_finrank_evenPieces hm (by rcases hc with h | ⟨h, -⟩ <;> omega)]
  · have hset : primePieces m b k = (range (m - k + 1)).filter (fun i => Odd (m - k - i)) := by
      rw [primePieces]
      split_ifs
      rfl
    rw [hset]
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rw [Nat.sub_self, show (range (0 + 1)).filter (fun i => Odd (0 - i)) = ∅ by decide,
        sum_empty, Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    · rw [filter_odd_eq_evenPieces (by omega), sum_finrank_evenPieces hm (by omega),
        show m - k - 1 = (m - 1) - k by omega, Nat.choose_symm (by omega)]

/-- **`dim ℰ^{k″} = C(m − 1, k − 1) dim S`** for every `1 ≤ k ≤ m` and both middle splittings,
`m ≥ 1`. -/
theorem finrank_doublePrimeForms (hm : 1 ≤ m) (b : Bool) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m) :
    finrank ℝ (pieceSumSubmodule m S k (doublePrimePieces m b k)) =
      (m - 1).choose (k - 1) * finrank ℝ S := by
  rw [finrank_pieceSumSubmodule hk fun i hi => by
    have := mem_range.1 (mem_sdiff.1 hi).1; omega]
  by_cases hc : 2 * k < m ∨ (2 * k = m ∧ b = false)
  · have hN : min k (m - k) = k := by rcases hc with h | ⟨h, -⟩ <;> omega
    have hset : doublePrimePieces m b k = evenPieces (k - 1) := by
      rw [doublePrimePieces, hN, ← range_sdiff_evenPieces hk1, primePieces, evenPieces]
      split_ifs
      rfl
    rw [hset, sum_finrank_evenPieces hm (by omega)]
  · have hN : min k (m - k) = m - k := by
      rcases Nat.lt_or_ge (2 * k) m with h | h
      · exact absurd (Or.inl h) hc
      · omega
    have hset : doublePrimePieces m b k = evenPieces (m - k) := by
      rw [doublePrimePieces, hN, ← range_sdiff_filter_odd, primePieces]
      split_ifs
      rfl
    rw [hset, sum_finrank_evenPieces hm (by
        rcases Nat.lt_or_ge (2 * k) m with h | h
        · exact absurd (Or.inl h) hc
        · omega),
      show m - k = (m - 1) - (k - 1) by omega, Nat.choose_symm (by omega)]

end CliffordAnalysis
