/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.Inductions

/-!
# The Clifford–Gegenbauer polynomials as real polynomials in the vector variable

Clifford-free.  In Clifford analysis a polynomial `∑ⱼ cⱼ xʲ` in the vector variable `x` of `ℝ^m`
(real `cⱼ`), multiplied on the right by a spherical monogenic `P_k`, is mapped by the Dirac operator to
`−∑ⱼ cⱼ Bⱼ x^{j−1} P_k` with `Bⱼ = j` for even `j` and `j + μ − 1` for odd `j`, `μ = m + 2k`.  This file
keeps the dimension `μ` as a real parameter and works with the coefficient polynomial in `ℝ[X]`:

* `vectorDirac μ` — `∑ cⱼ Xʲ ↦ −∑ cⱼ Bⱼ X^{j−1}` (`coeff_vectorDirac`);
* `gegenbauerVector μ α ℓ` — **the Clifford–Gegenbauer polynomials** of [BDeSS04b, §§4.1, 5.1]:
  `G₀ = 1`, `G_{ℓ+1} = −2(α − ℓ) X G_ℓ − (1 − X²) D_μ G_ℓ` (the recurrence of [BDeSS04b, p. 13],
  `1 + |x|² = 1 − x²`), so that `G_{ℓ,m,α} = gegenbauerVector m α ℓ` and
  `G_{ℓ,m,k,α} = gegenbauerVector (m + 2k) α ℓ`;
* `gegenbauerVector_one`, …, `gegenbauerVector_four` — `G₁`–`G₄` as printed;
* `coeff_gegenbauerVector_eq_zero_of_lt`, `coeff_gegenbauerVector_parity` — `G_ℓ` has degree at most
  `ℓ` and only powers of the parity of `ℓ`; `coeff_gegenbauerVector_self` — its top coefficient
  `∏_{i<ℓ} −(2(α − i) + Bᵢ)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace ClassicalAnalysis

/-- `Bⱼ = j` for even `j`, `j + μ − 1` for odd `j`: `∂(xʲ P_k) = −Bⱼ x^{j−1} P_k` with `μ = m + 2k`. -/
def vectorDiracConstant (μ : ℝ) (j : ℕ) : ℝ :=
  if Even j then j else j + μ - 1

theorem vectorDiracConstant_zero (μ : ℝ) : vectorDiracConstant μ 0 = 0 := by
  simp [vectorDiracConstant]

theorem vectorDiracConstant_even (μ : ℝ) (i : ℕ) : vectorDiracConstant μ (2 * i) = 2 * i := by
  simp [vectorDiracConstant]

theorem vectorDiracConstant_odd (μ : ℝ) (i : ℕ) :
    vectorDiracConstant μ (2 * i + 1) = 2 * i + μ := by
  simp only [vectorDiracConstant, Nat.not_even_bit1, ite_false]
  push_cast; ring

/-- **The Dirac operator on polynomials in the vector variable**:
`D_μ (∑ⱼ cⱼ Xʲ) = −∑ⱼ cⱼ Bⱼ X^{j−1}`. -/
def vectorDirac (μ : ℝ) (p : ℝ[X]) : ℝ[X] :=
  ∑ i ∈ range p.natDegree, C (-(vectorDiracConstant μ (i + 1) * p.coeff (i + 1))) * X ^ i

/-- The coefficients of `D_μ p`: `(D_μ p)ᵢ = −B_{i+1} p_{i+1}`. -/
theorem coeff_vectorDirac (μ : ℝ) (p : ℝ[X]) (i : ℕ) :
    (vectorDirac μ p).coeff i = -(vectorDiracConstant μ (i + 1) * p.coeff (i + 1)) := by
  rw [vectorDirac, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (range p.natDegree) i]
  split_ifs with h
  · rfl
  · rw [mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, neg_zero]

theorem vectorDirac_add (μ : ℝ) (p q : ℝ[X]) :
    vectorDirac μ (p + q) = vectorDirac μ p + vectorDirac μ q := by
  ext i; simp [coeff_vectorDirac]; ring

theorem vectorDirac_C_mul (μ c : ℝ) (p : ℝ[X]) :
    vectorDirac μ (C c * p) = C c * vectorDirac μ p := by
  ext i; simp [coeff_vectorDirac]; ring

theorem vectorDirac_neg (μ : ℝ) (p : ℝ[X]) : vectorDirac μ (-p) = -vectorDirac μ p := by
  ext i; simp [coeff_vectorDirac]

theorem vectorDirac_sub (μ : ℝ) (p q : ℝ[X]) :
    vectorDirac μ (p - q) = vectorDirac μ p - vectorDirac μ q := by
  ext i; simp [coeff_vectorDirac]; ring

theorem vectorDirac_X_pow (μ : ℝ) (j : ℕ) :
    vectorDirac μ (X ^ (j + 1)) = C (-vectorDiracConstant μ (j + 1)) * X ^ j := by
  ext i
  rw [coeff_vectorDirac, coeff_X_pow, coeff_C_mul_X_pow]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem vectorDirac_one (μ : ℝ) : vectorDirac μ 1 = 0 := by
  ext i; simp [coeff_vectorDirac, coeff_one]

theorem vectorDirac_C (μ c : ℝ) : vectorDirac μ (C c) = 0 := by
  ext i; simp [coeff_vectorDirac]

/-- **The Clifford–Gegenbauer polynomials** in the vector variable of `ℝ^μ`:
`G₀ = 1`, `G_{ℓ+1} = −2(α − ℓ) X G_ℓ − (1 − X²) D_μ G_ℓ`. -/
def gegenbauerVector (μ α : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | ℓ + 1 => -(C (2 * (α - ℓ)) * X * gegenbauerVector μ α ℓ) -
      (1 - X ^ 2) * vectorDirac μ (gegenbauerVector μ α ℓ)

theorem gegenbauerVector_zero (μ α : ℝ) : gegenbauerVector μ α 0 = 1 := rfl

theorem gegenbauerVector_succ (μ α : ℝ) (ℓ : ℕ) :
    gegenbauerVector μ α (ℓ + 1) = -(C (2 * (α - ℓ)) * X * gegenbauerVector μ α ℓ) -
      (1 - X ^ 2) * vectorDirac μ (gegenbauerVector μ α ℓ) := rfl

/-- **The coefficient recurrence**:
`(G_{ℓ+1})ⱼ = −(2(α − ℓ) + B_{j−1}) (G_ℓ)_{j−1} + B_{j+1} (G_ℓ)_{j+1}`, the first term absent for `j = 0`. -/
theorem coeff_gegenbauerVector_succ (μ α : ℝ) (ℓ j : ℕ) :
    (gegenbauerVector μ α (ℓ + 1)).coeff j =
      (if j = 0 then 0 else -(2 * (α - ℓ) + vectorDiracConstant μ (j - 1)) *
        (gegenbauerVector μ α ℓ).coeff (j - 1)) +
      vectorDiracConstant μ (j + 1) * (gegenbauerVector μ α ℓ).coeff (j + 1) := by
  rw [gegenbauerVector_succ, coeff_sub, coeff_neg, sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul]
  rcases j with _ | j
  · simp [coeff_vectorDirac]
  · rw [coeff_X_mul, coeff_X_pow_mul', coeff_vectorDirac, coeff_vectorDirac]
    rcases j with _ | j
    · simp [vectorDiracConstant_zero]
    · simp only [show 2 ≤ j + 1 + 1 by omega, ite_true, Nat.add_one_ne_zero, ite_false,
        show j + 1 + 1 - 2 + 1 = j + 1 by omega, Nat.add_sub_cancel]
      ring

/-- `G_ℓ` has degree at most `ℓ`. -/
theorem coeff_gegenbauerVector_eq_zero_of_lt (μ α : ℝ) {ℓ j : ℕ} (h : ℓ < j) :
    (gegenbauerVector μ α ℓ).coeff j = 0 := by
  induction ℓ generalizing j with
  | zero => rw [gegenbauerVector_zero, coeff_one]; simp only [show j ≠ 0 by omega, ite_false]
  | succ ℓ ih =>
    rw [coeff_gegenbauerVector_succ, ih (by omega), ih (by omega)]
    split_ifs <;> ring

theorem natDegree_gegenbauerVector_le (μ α : ℝ) (ℓ : ℕ) : (gegenbauerVector μ α ℓ).natDegree ≤ ℓ :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ hj => coeff_gegenbauerVector_eq_zero_of_lt μ α
    (by exact_mod_cast hj)

/-- `G_ℓ` contains only powers of the parity of `ℓ`: `(G_ℓ)ⱼ = 0` for `j + ℓ` odd. -/
theorem coeff_gegenbauerVector_parity (μ α : ℝ) {ℓ j : ℕ} (h : Odd (j + ℓ)) :
    (gegenbauerVector μ α ℓ).coeff j = 0 := by
  induction ℓ generalizing j with
  | zero =>
    rw [gegenbauerVector_zero, coeff_one]
    have : j ≠ 0 := by rintro rfl; simp at h
    simp only [this, ite_false]
  | succ ℓ ih =>
    rw [coeff_gegenbauerVector_succ, ih (j := j + 1) (by rw [show j + 1 + ℓ = j + (ℓ + 1) by ring]; exact h)]
    split_ifs with hj
    · ring
    · rw [ih (j := j - 1) (by rw [show j - 1 + ℓ = j + (ℓ + 1) - 2 by omega]; exact Nat.Odd.sub_even (by omega) h even_two)]
      ring

/-- **The top coefficient** `(G_ℓ)_ℓ = ∏_{i<ℓ} −(2(α − i) + Bᵢ)`. -/
theorem coeff_gegenbauerVector_self (μ α : ℝ) (ℓ : ℕ) :
    (gegenbauerVector μ α ℓ).coeff ℓ = ∏ i ∈ range ℓ, -(2 * (α - i) + vectorDiracConstant μ i) := by
  induction ℓ with
  | zero => simp [gegenbauerVector_zero]
  | succ ℓ ih =>
    rw [coeff_gegenbauerVector_succ]
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [ih,
      coeff_gegenbauerVector_eq_zero_of_lt μ α (by omega : ℓ < ℓ + 1 + 1), mul_zero, add_zero,
      prod_range_succ]
    ring

theorem vectorDiracConstant_one (μ : ℝ) : vectorDiracConstant μ 1 = μ := by
  simpa using vectorDiracConstant_odd μ 0

theorem vectorDiracConstant_two (μ : ℝ) : vectorDiracConstant μ 2 = 2 := by
  simpa using vectorDiracConstant_even μ 1

theorem vectorDiracConstant_three (μ : ℝ) : vectorDiracConstant μ 3 = μ + 2 := by
  have := vectorDiracConstant_odd μ 1; norm_num at this; linarith

theorem vectorDiracConstant_four (μ : ℝ) : vectorDiracConstant μ 4 = 4 := by
  have := vectorDiracConstant_even μ 2; norm_num at this; exact this

/-- **`G₁ = −2α X`**. -/
theorem gegenbauerVector_one (μ α : ℝ) : gegenbauerVector μ α 1 = C (-2 * α) * X := by
  rw [gegenbauerVector_succ, gegenbauerVector_zero, vectorDirac_one]
  simp only [Nat.cast_zero, sub_zero, mul_one, mul_zero, sub_zero, map_mul, map_neg]
  ring

/-- **`G₂ = 2α(2(α − 1) + μ) X² − 2αμ`**. -/
theorem gegenbauerVector_two (μ α : ℝ) :
    gegenbauerVector μ α 2 = C (2 * α * (2 * (α - 1) + μ)) * X ^ 2 - C (2 * α * μ) := by
  ext j
  rw [coeff_gegenbauerVector_succ, gegenbauerVector_one]
  simp only [coeff_C_mul_X, coeff_sub, coeff_C_mul_X_pow, coeff_C]
  rcases j with _ | _ | _ | j <;> simp [vectorDiracConstant_one, vectorDiracConstant_zero] <;> ring

/-- **`G₃ = −4α(α − 1)(2(α − 1) + μ) X³ + 4α(α − 1)(μ + 2) X`**. -/
theorem gegenbauerVector_three (μ α : ℝ) :
    gegenbauerVector μ α 3 = C (-4 * α * (α - 1) * (2 * (α - 1) + μ)) * X ^ 3 +
      C (4 * α * (α - 1) * (μ + 2)) * X := by
  ext j
  rw [coeff_gegenbauerVector_succ, gegenbauerVector_two]
  simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  rcases j with _ | _ | _ | _ | _ | j <;>
    simp [vectorDiracConstant_one, vectorDiracConstant_two, vectorDiracConstant_zero,
      vectorDiracConstant_three] <;> ring

/-- **`G₄ = 4α(α − 1)(2(α − 1) + μ)(2(α − 2) + μ) X⁴ − 8α(α − 1)(μ + 2)(2(α − 2) + μ) X²
+ 4α(α − 1)μ(μ + 2)`**. -/
theorem gegenbauerVector_four (μ α : ℝ) :
    gegenbauerVector μ α 4 = C (4 * α * (α - 1) * (2 * (α - 1) + μ) * (2 * (α - 2) + μ)) * X ^ 4 -
      C (8 * α * (α - 1) * (μ + 2) * (2 * (α - 2) + μ)) * X ^ 2 + C (4 * α * (α - 1) * μ * (μ + 2)) := by
  ext j
  rw [coeff_gegenbauerVector_succ, gegenbauerVector_three]
  simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  rcases j with _ | _ | _ | _ | _ | _ | j <;>
    simp [vectorDiracConstant_one, vectorDiracConstant_two, vectorDiracConstant_zero,
      vectorDiracConstant_three, vectorDiracConstant_four] <;> ring

/-- On a polynomial with only even powers the dimension does not enter: `D_μ p = D_ν p`. -/
theorem vectorDirac_eq_of_odd_coeff_eq_zero {p : ℝ[X]} (hp : ∀ j, Odd j → p.coeff j = 0) (μ ν : ℝ) :
    vectorDirac μ p = vectorDirac ν p := by
  ext i
  rw [coeff_vectorDirac, coeff_vectorDirac]
  rcases Nat.even_or_odd (i + 1) with h | h
  · simp [vectorDiracConstant, h]
  · rw [hp _ h]; ring

/-- On a polynomial with only odd powers: `D_{μ+2k} p = D_μ p − 2k p/X`. -/
theorem vectorDirac_add_eq_of_even_coeff_eq_zero {p : ℝ[X]} (hp : ∀ j, Even j → p.coeff j = 0) (μ c : ℝ) :
    vectorDirac (μ + c) p = vectorDirac μ p - C c * divX p := by
  ext i
  rw [coeff_sub, coeff_vectorDirac, coeff_vectorDirac, coeff_C_mul, coeff_divX]
  rcases Nat.even_or_odd (i + 1) with h | h
  · rw [hp _ h]; ring
  · simp only [vectorDiracConstant, Nat.not_even_iff_odd.2 h, ite_false]; ring

/-- An odd polynomial is `X` times `p/X`: `X p = X² (p/X)` when `p₀ = 0`. -/
theorem X_mul_eq_X_sq_mul_divX {p : ℝ[X]} (hp : p.coeff 0 = 0) : X * p = X ^ 2 * divX p := by
  conv_lhs => rw [← divX_mul_X_add p, hp, map_zero, add_zero]
  ring

/-- `G_{2ℓ}` has only even powers. -/
theorem coeff_gegenbauerVector_two_mul_odd (μ α : ℝ) (ℓ : ℕ) {j : ℕ} (hj : Odd j) :
    (gegenbauerVector μ α (2 * ℓ)).coeff j = 0 :=
  coeff_gegenbauerVector_parity μ α (Odd.add_even hj (even_two_mul ℓ))

/-- `G_{2ℓ+1}` has only odd powers. -/
theorem coeff_gegenbauerVector_two_mul_add_one_even (μ α : ℝ) (ℓ : ℕ) {j : ℕ} (hj : Even j) :
    (gegenbauerVector μ α (2 * ℓ + 1)).coeff j = 0 :=
  coeff_gegenbauerVector_parity μ α (Even.add_odd hj (odd_two_mul_add_one ℓ))

end ClassicalAnalysis
