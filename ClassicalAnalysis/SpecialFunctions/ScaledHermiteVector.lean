/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.GegenbauerVectorPolynomial

/-!
# The scaled Clifford–Hermite polynomials as real polynomials in the vector variable

Clifford-free.  With the Dirac operator `D_μ` on polynomials in the vector variable
(`ClassicalAnalysis/SpecialFunctions/GegenbauerVectorPolynomial.lean`, `D_μ Xʲ = −Bⱼ X^{j−1}`, `Bⱼ = j` for even
`j`, `j + μ − 1` for odd `j`, `μ = p + 2k`):

* `scaledHermiteVector μ a s` — **the (generalized) Clifford–Hermite polynomials of the weight `e^{−a|x|²/2}`**
  `H_{s,p,a,k}` of [BDeSS03c, §§3.1, 4.1] in the vector variable: `H₀ = 1`, `H_{s+1} = a X H_s − D_μ H_s`;
* `scaledHermiteVector_one`, `scaledHermiteVector_two`, `scaledHermiteVector_three` — `H_1 = aX`,
  `H_2 = a²X² + aμ`, `H_3 = a³X³ + (aμ + 2a) a X`;
* `natDegree_scaledHermiteVector_le`, `coeff_scaledHermiteVector_self` — degree `s`, top coefficient `aˢ`;
* `coeff_scaledHermiteVector_parity` — only powers of the parity of `s`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace ClassicalAnalysis

/-- **The scaled Clifford–Hermite polynomials** in the vector variable of `ℝ^μ`:
`H₀ = 1`, `H_{s+1} = a X H_s − D_μ H_s`. -/
def scaledHermiteVector (μ a : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | s + 1 => C a * X * scaledHermiteVector μ a s - vectorDirac μ (scaledHermiteVector μ a s)

theorem scaledHermiteVector_zero (μ a : ℝ) : scaledHermiteVector μ a 0 = 1 := rfl

theorem scaledHermiteVector_succ (μ a : ℝ) (s : ℕ) :
    scaledHermiteVector μ a (s + 1) =
      C a * X * scaledHermiteVector μ a s - vectorDirac μ (scaledHermiteVector μ a s) := rfl

/-- **The coefficient recurrence** `(H_{s+1})ⱼ = a (H_s)_{j−1} + B_{j+1} (H_s)_{j+1}`, the first term absent for
`j = 0`. -/
theorem coeff_scaledHermiteVector_succ (μ a : ℝ) (s j : ℕ) :
    (scaledHermiteVector μ a (s + 1)).coeff j =
      (if j = 0 then 0 else a * (scaledHermiteVector μ a s).coeff (j - 1)) +
        vectorDiracConstant μ (j + 1) * (scaledHermiteVector μ a s).coeff (j + 1) := by
  rw [scaledHermiteVector_succ, coeff_sub, mul_assoc, coeff_C_mul, coeff_vectorDirac]
  rcases j with _ | j
  · simp
  · rw [coeff_X_mul]
    simp

/-- `H_s` has degree at most `s`. -/
theorem coeff_scaledHermiteVector_eq_zero_of_lt (μ a : ℝ) {s j : ℕ} (h : s < j) :
    (scaledHermiteVector μ a s).coeff j = 0 := by
  induction s generalizing j with
  | zero => rw [scaledHermiteVector_zero, coeff_one]; simp only [show j ≠ 0 by omega, ite_false]
  | succ s ih =>
    rw [coeff_scaledHermiteVector_succ, ih (by omega), ih (by omega)]
    split_ifs <;> ring

theorem natDegree_scaledHermiteVector_le (μ a : ℝ) (s : ℕ) : (scaledHermiteVector μ a s).natDegree ≤ s :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ hj => coeff_scaledHermiteVector_eq_zero_of_lt μ a
    (by exact_mod_cast hj)

/-- **The top coefficient** `(H_s)_s = aˢ`. -/
theorem coeff_scaledHermiteVector_self (μ a : ℝ) (s : ℕ) : (scaledHermiteVector μ a s).coeff s = a ^ s := by
  induction s with
  | zero => simp [scaledHermiteVector_zero]
  | succ s ih =>
    rw [coeff_scaledHermiteVector_succ]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [ih, coeff_scaledHermiteVector_eq_zero_of_lt μ a (by omega : s < s + 1 + 1), mul_zero, add_zero, pow_succ]
    ring

/-- `H_s` has degree exactly `s` for `a ≠ 0`. -/
theorem natDegree_scaledHermiteVector {μ a : ℝ} (ha : a ≠ 0) (s : ℕ) :
    (scaledHermiteVector μ a s).natDegree = s := by
  refine le_antisymm (natDegree_scaledHermiteVector_le μ a s) (le_natDegree_of_ne_zero ?_)
  rw [coeff_scaledHermiteVector_self]
  exact pow_ne_zero s ha

/-- `H_s` contains only powers of the parity of `s`: `(H_s)ⱼ = 0` for `j + s` odd. -/
theorem coeff_scaledHermiteVector_parity (μ a : ℝ) {s j : ℕ} (h : Odd (j + s)) :
    (scaledHermiteVector μ a s).coeff j = 0 := by
  induction s generalizing j with
  | zero =>
    rw [scaledHermiteVector_zero, coeff_one]
    have : j ≠ 0 := by rintro rfl; simp at h
    simp only [this, ite_false]
  | succ s ih =>
    rw [coeff_scaledHermiteVector_succ, ih (j := j + 1) (by rw [show j + 1 + s = j + (s + 1) by ring]; exact h)]
    split_ifs with hj
    · ring
    · rw [ih (j := j - 1) (by
        rw [show j - 1 + s = j + (s + 1) - 2 by omega]; exact Nat.Odd.sub_even (by omega) h even_two)]
      ring

/-- **`H_1 = aX`**. -/
theorem scaledHermiteVector_one (μ a : ℝ) : scaledHermiteVector μ a 1 = C a * X := by
  rw [scaledHermiteVector_succ, scaledHermiteVector_zero, vectorDirac_one, mul_one, sub_zero]

/-- **`H_2 = a²X² + aμ`**. -/
theorem scaledHermiteVector_two (μ a : ℝ) : scaledHermiteVector μ a 2 = C (a ^ 2) * X ^ 2 + C (a * μ) := by
  rw [scaledHermiteVector_succ, scaledHermiteVector_one, vectorDirac_C_mul, ← pow_one (X : ℝ[X]),
    vectorDirac_X_pow]
  have h1 : vectorDiracConstant μ (0 + 1) = μ := by rw [zero_add, vectorDiracConstant_one]
  rw [h1]
  simp only [pow_one, pow_zero, map_pow, map_mul, map_neg]
  ring

/-- **`H_3 = a³X³ + (aμ + 2a) a X`**. -/
theorem scaledHermiteVector_three (μ a : ℝ) :
    scaledHermiteVector μ a 3 = C (a ^ 3) * X ^ 3 + C ((a * μ + 2 * a) * a) * X := by
  rw [scaledHermiteVector_succ, scaledHermiteVector_two, vectorDirac_add, vectorDirac_C, vectorDirac_C_mul,
    vectorDirac_X_pow]
  have h2 : vectorDiracConstant μ (1 + 1) = 2 := vectorDiracConstant_two μ
  rw [h2]
  simp only [pow_one, map_pow, map_mul, map_add, map_neg, map_ofNat, add_zero]
  ring

end ClassicalAnalysis
