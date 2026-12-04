/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.GegenbauerVectorPolynomial

/-!
# The lifted Clifford–Hermite polynomials as real polynomials in the vector variable

Clifford-free.  With the Dirac operator `D_μ` on polynomials in the vector variable
(`ClassicalAnalysis/SpecialFunctions/GegenbauerVectorPolynomial.lean`, `D_μ Xʲ = −Bⱼ X^{j−1}`, `Bⱼ = j` for even `j`,
`j + μ − 1` for odd `j`, `μ = m + 2k`):

* `liftedHermiteVector μ ℓ s` — **the (generalized) lifted Clifford–Hermite polynomials** `H*_{s,ℓ,k}` of
  [BDeSDeSS08, §§7.1, 8.1]: `L₀ = Xˡ`, `L_{s+1} = X L_s − D_μ L_s`, the recurrence `(x − ∂)[H*_{s,ℓ,k} P_k]` of
  [BDeSDeSS08, (7)]; `μ = m` gives `H*_{s,ℓ}`;
* `liftedHermiteVector_one`, `liftedHermiteVector_two`, `liftedHermiteVector_three` — `H*_1`–`H*_3` as printed, with
  `C_j = Bⱼ` and the coefficients of negative powers zero (`C₀ = 0` carries them);
* `natDegree_liftedHermiteVector_le`, `coeff_liftedHermiteVector_self` — degree `s + ℓ`, top coefficient `1`;
* `coeff_liftedHermiteVector_sub`, `coeff_liftedHermiteVector_of_lt_sub` — for `s ≤ ℓ` the lowest coefficient, of
  `X^{ℓ−s}`, is `C_ℓ C_{ℓ−1} ⋯ C_{ℓ−s+1}`, and there is none below;
* `coeff_liftedHermiteVector_parity` — only powers of the parity of `s + ℓ`;
* `liftedHermiteVector_succ_of_even`, `liftedHermiteVector_succ_of_odd` — [BDeSDeSS08, Proposition 2] in the vector
  variable: `L_{s+1} = X L_s − D_m L_s` for `s + ℓ` even and `L_{s+1} = X L_s − D_m L_s + 2k L_s/X` for `s + ℓ` odd,
  `μ = m + 2k`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace ClassicalAnalysis

/-- **The (generalized) lifted Clifford–Hermite polynomials** in the vector variable of `ℝ^μ`:
`L₀ = Xˡ`, `L_{s+1} = X L_s − D_μ L_s`. -/
def liftedHermiteVector (μ : ℝ) (ℓ : ℕ) : ℕ → ℝ[X]
  | 0 => X ^ ℓ
  | s + 1 => X * liftedHermiteVector μ ℓ s - vectorDirac μ (liftedHermiteVector μ ℓ s)

theorem liftedHermiteVector_zero (μ : ℝ) (ℓ : ℕ) : liftedHermiteVector μ ℓ 0 = X ^ ℓ := rfl

theorem liftedHermiteVector_succ (μ : ℝ) (ℓ s : ℕ) :
    liftedHermiteVector μ ℓ (s + 1) =
      X * liftedHermiteVector μ ℓ s - vectorDirac μ (liftedHermiteVector μ ℓ s) := rfl

/-- **The coefficient recurrence** `(L_{s+1})ⱼ = (L_s)_{j−1} + B_{j+1} (L_s)_{j+1}`, the first term absent for
`j = 0`. -/
theorem coeff_liftedHermiteVector_succ (μ : ℝ) (ℓ s j : ℕ) :
    (liftedHermiteVector μ ℓ (s + 1)).coeff j =
      (if j = 0 then 0 else (liftedHermiteVector μ ℓ s).coeff (j - 1)) +
        vectorDiracConstant μ (j + 1) * (liftedHermiteVector μ ℓ s).coeff (j + 1) := by
  rw [liftedHermiteVector_succ, coeff_sub, coeff_vectorDirac]
  rcases j with _ | j
  · simp
  · rw [coeff_X_mul]; simp

/-- `L_s` has degree at most `s + ℓ`. -/
theorem coeff_liftedHermiteVector_eq_zero_of_lt (μ : ℝ) (ℓ : ℕ) {s j : ℕ} (h : s + ℓ < j) :
    (liftedHermiteVector μ ℓ s).coeff j = 0 := by
  induction s generalizing j with
  | zero => rw [liftedHermiteVector_zero, coeff_X_pow]; simp only [zero_add] at h; simp [h.ne']
  | succ s ih =>
    rw [coeff_liftedHermiteVector_succ, ih (by omega), ih (by omega)]
    split_ifs <;> ring

theorem natDegree_liftedHermiteVector_le (μ : ℝ) (ℓ s : ℕ) :
    (liftedHermiteVector μ ℓ s).natDegree ≤ s + ℓ :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ hj =>
    coeff_liftedHermiteVector_eq_zero_of_lt μ ℓ (by exact_mod_cast hj)

/-- **The top coefficient is one**: `(L_s)_{s+ℓ} = 1`. -/
theorem coeff_liftedHermiteVector_self (μ : ℝ) (ℓ s : ℕ) :
    (liftedHermiteVector μ ℓ s).coeff (s + ℓ) = 1 := by
  induction s with
  | zero => simp [liftedHermiteVector_zero]
  | succ s ih =>
    rw [coeff_liftedHermiteVector_succ]
    simp only [show s + 1 + ℓ ≠ 0 by omega, ↓reduceIte]
    rw [show s + 1 + ℓ - 1 = s + ℓ by omega, ih,
      coeff_liftedHermiteVector_eq_zero_of_lt μ ℓ (by omega : s + ℓ < s + 1 + ℓ + 1), mul_zero, add_zero]

/-- `L_s` has degree exactly `s + ℓ`. -/
theorem natDegree_liftedHermiteVector (μ : ℝ) (ℓ s : ℕ) :
    (liftedHermiteVector μ ℓ s).natDegree = s + ℓ :=
  le_antisymm (natDegree_liftedHermiteVector_le μ ℓ s)
    (le_natDegree_of_ne_zero (by rw [coeff_liftedHermiteVector_self]; exact one_ne_zero))

/-- `L_s` contains only powers of the parity of `s + ℓ`: `(L_s)ⱼ = 0` for `j + s + ℓ` odd. -/
theorem coeff_liftedHermiteVector_parity (μ : ℝ) (ℓ : ℕ) {s j : ℕ} (h : Odd (j + s + ℓ)) :
    (liftedHermiteVector μ ℓ s).coeff j = 0 := by
  induction s generalizing j with
  | zero =>
    rw [liftedHermiteVector_zero, coeff_X_pow]
    have : j ≠ ℓ := by rintro rfl; simp at h; exact (Nat.not_odd_iff_even.2 (by simp)) h
    simp [this]
  | succ s ih =>
    rw [coeff_liftedHermiteVector_succ, ih (j := j + 1) (by
      rw [show j + 1 + s + ℓ = j + (s + 1) + ℓ by ring]; exact h)]
    split_ifs with hj
    · ring
    · rw [ih (j := j - 1) (by
        rw [show j - 1 + s + ℓ = j + (s + 1) + ℓ - 2 by omega]
        exact Nat.Odd.sub_even (by omega) h even_two)]
      ring

/-- Below `X^{ℓ−s}` there is nothing: `(L_s)ⱼ = 0` for `j + s < ℓ`. -/
theorem coeff_liftedHermiteVector_of_lt_sub (μ : ℝ) (ℓ : ℕ) {s j : ℕ} (h : j + s < ℓ) :
    (liftedHermiteVector μ ℓ s).coeff j = 0 := by
  induction s generalizing j with
  | zero => rw [liftedHermiteVector_zero, coeff_X_pow]; simp [show j ≠ ℓ by omega]
  | succ s ih =>
    rw [coeff_liftedHermiteVector_succ, ih (j := j + 1) (by omega)]
    split_ifs with hj
    · ring
    · rw [ih (j := j - 1) (by omega)]; ring

/-- **The lowest coefficient**: for `s ≤ ℓ`, `(L_s)_{ℓ−s} = B_ℓ B_{ℓ−1} ⋯ B_{ℓ−s+1}`. -/
theorem coeff_liftedHermiteVector_sub (μ : ℝ) {ℓ s : ℕ} (h : s ≤ ℓ) :
    (liftedHermiteVector μ ℓ s).coeff (ℓ - s) = ∏ i ∈ range s, vectorDiracConstant μ (ℓ - i) := by
  induction s with
  | zero => simp [liftedHermiteVector_zero]
  | succ s ih =>
    rw [coeff_liftedHermiteVector_succ, show ℓ - (s + 1) + 1 = ℓ - s by omega, ih (by omega), prod_range_succ]
    split_ifs with hj
    · ring
    · rw [coeff_liftedHermiteVector_of_lt_sub μ ℓ (by omega)]; ring

/-- `B₀ = 0` in the vector variable. -/
theorem vectorDirac_X_pow_zero (μ : ℝ) : vectorDirac μ (X ^ 0) = 0 := by
  rw [pow_zero, vectorDirac_one]

/-- `D_μ Xʲ = −Bⱼ X^{j−1}` for every `j` (with `B₀ = 0`, `X^{0−1} = 1`). -/
theorem vectorDirac_X_pow' (μ : ℝ) (j : ℕ) :
    vectorDirac μ (X ^ j) = -(C (vectorDiracConstant μ j) * X ^ (j - 1)) := by
  rcases j with _ | j
  · rw [vectorDirac_X_pow_zero, vectorDiracConstant_zero, map_zero, zero_mul, neg_zero]
  · rw [vectorDirac_X_pow, Nat.add_sub_cancel, map_neg, neg_mul]

theorem vectorDirac_C_mul_X_pow_eq (μ c : ℝ) (j : ℕ) :
    vectorDirac μ (C c * X ^ j) = -(C (c * vectorDiracConstant μ j) * X ^ (j - 1)) := by
  rw [vectorDirac_C_mul, vectorDirac_X_pow', map_mul]; ring

/-- **`H*_1 = X^{ℓ+1} + C_ℓ X^{ℓ−1}`** ([BDeSDeSS08, §§7.1, 8.1]). -/
theorem liftedHermiteVector_one (μ : ℝ) (ℓ : ℕ) :
    liftedHermiteVector μ ℓ 1 = X ^ (ℓ + 1) + C (vectorDiracConstant μ ℓ) * X ^ (ℓ - 1) := by
  rw [liftedHermiteVector_succ, liftedHermiteVector_zero, vectorDirac_X_pow', pow_succ']
  ring

/-- **`H*_2 = X^{ℓ+2} + (C_ℓ + C_{ℓ+1}) Xˡ + C_ℓ C_{ℓ−1} X^{ℓ−2}`**. -/
theorem liftedHermiteVector_two (μ : ℝ) (ℓ : ℕ) :
    liftedHermiteVector μ ℓ 2 = X ^ (ℓ + 2) +
      C (vectorDiracConstant μ ℓ + vectorDiracConstant μ (ℓ + 1)) * X ^ ℓ +
      C (vectorDiracConstant μ ℓ * vectorDiracConstant μ (ℓ - 1)) * X ^ (ℓ - 2) := by
  rw [liftedHermiteVector_succ, liftedHermiteVector_one, vectorDirac_add, ← one_mul (X ^ (ℓ + 1)), ← map_one C,
    vectorDirac_C_mul_X_pow_eq, vectorDirac_C_mul_X_pow_eq]
  rcases ℓ with _ | _ | ℓ
  · simp [vectorDiracConstant_zero]; ring
  · simp [vectorDiracConstant_zero]; ring
  · simp only [Nat.add_sub_cancel, show ℓ + 1 + 1 - 2 = ℓ by omega,
      show ℓ + 1 + 1 - 1 = ℓ + 1 by omega, map_mul, map_add, map_one, one_mul]
    ring

/-- **`H*_3 = X^{ℓ+3} + (C_ℓ + C_{ℓ+1} + C_{ℓ+2}) X^{ℓ+1} + C_ℓ(C_{ℓ−1} + C_ℓ + C_{ℓ+1}) X^{ℓ−1}
+ C_ℓ C_{ℓ−1} C_{ℓ−2} X^{ℓ−3}`**. -/
theorem liftedHermiteVector_three (μ : ℝ) (ℓ : ℕ) :
    liftedHermiteVector μ ℓ 3 = X ^ (ℓ + 3) +
      C (vectorDiracConstant μ ℓ + vectorDiracConstant μ (ℓ + 1) + vectorDiracConstant μ (ℓ + 2)) * X ^ (ℓ + 1) +
      C (vectorDiracConstant μ ℓ * (vectorDiracConstant μ (ℓ - 1) + vectorDiracConstant μ ℓ +
        vectorDiracConstant μ (ℓ + 1))) * X ^ (ℓ - 1) +
      C (vectorDiracConstant μ ℓ * vectorDiracConstant μ (ℓ - 1) * vectorDiracConstant μ (ℓ - 2)) *
        X ^ (ℓ - 3) := by
  rw [liftedHermiteVector_succ, liftedHermiteVector_two, vectorDirac_add, vectorDirac_add,
    ← one_mul (X ^ (ℓ + 2)), ← map_one C, vectorDirac_C_mul_X_pow_eq, vectorDirac_C_mul_X_pow_eq,
    vectorDirac_C_mul_X_pow_eq]
  rcases ℓ with _ | _ | _ | ℓ
  · simp [vectorDiracConstant_zero]; ring
  · simp [vectorDiracConstant_zero]; ring
  · simp [vectorDiracConstant_zero]; ring
  · simp only [map_mul, map_add, map_one, one_mul]
    ring_nf
    simp only [Nat.add_sub_cancel_left, show 3 + ℓ - 1 = 2 + ℓ by omega,
      show 3 + ℓ - 2 = 1 + ℓ by omega, show 3 + ℓ - 3 = ℓ by omega, show 5 + ℓ - 1 = 4 + ℓ by omega]
    ring

/-- **[BDeSDeSS08, Proposition 2 A)]** in the vector variable: for `s + ℓ` even, `L_{s+1} = X L_s − D_m L_s`,
whatever the dimension `μ` of the recurrence. -/
theorem liftedHermiteVector_succ_of_even (μ ν : ℝ) (ℓ : ℕ) {s : ℕ} (hs : Even (s + ℓ)) :
    liftedHermiteVector μ ℓ (s + 1) =
      X * liftedHermiteVector μ ℓ s - vectorDirac ν (liftedHermiteVector μ ℓ s) := by
  rw [liftedHermiteVector_succ, vectorDirac_eq_of_odd_coeff_eq_zero (fun j hj =>
    coeff_liftedHermiteVector_parity μ ℓ (by rw [add_assoc]; exact hj.add_even hs)) μ ν]

/-- **[BDeSDeSS08, Proposition 2 B)]** in the vector variable: for `s + ℓ` odd,
`L_{s+1} = X L_s − D_ν L_s + c L_s/X`, `μ = ν + c` (`ν = m`, `c = 2k`). -/
theorem liftedHermiteVector_succ_of_odd (ν c : ℝ) (ℓ : ℕ) {s : ℕ} (hs : Odd (s + ℓ)) :
    liftedHermiteVector (ν + c) ℓ (s + 1) =
      X * liftedHermiteVector (ν + c) ℓ s - vectorDirac ν (liftedHermiteVector (ν + c) ℓ s) +
        C c * divX (liftedHermiteVector (ν + c) ℓ s) := by
  rw [liftedHermiteVector_succ, vectorDirac_add_eq_of_even_coeff_eq_zero (fun j hj =>
    coeff_liftedHermiteVector_parity (ν + c) ℓ (by rw [add_assoc]; exact hj.add_odd hs)) ν c]
  ring

end ClassicalAnalysis
