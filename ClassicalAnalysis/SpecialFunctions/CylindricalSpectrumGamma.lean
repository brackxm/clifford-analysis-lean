/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.KummerSummation

/-!
# The Gamma coefficients of the odd cylindrical spectrum

Clifford-free.  The coefficient identities behind the `k`-odd series of [BDeSS09b, §6.3.3 B)]
(p. 88) and §6.3.5 B) (p. 93), the odd counterpart of `cylSpectrum_even_series_coeff`:

* `Gamma_neg_half_sub_nat_mul` — `Γ(−1/2 − j) (3/2)_j = −2√π (−1)ʲ`;
* `cylSpectrum_odd_series_coeff` — for `k = 2j + 1`, `ℓ = j + n`,
  `√(2π) 2^{k/2}/(Γ(−k/2) Γ((k + m)/2)) (−1)^ℓ 2^ℓ ℓ! Γ((2ℓ + m + 1)/2)/((2ℓ + 1)! Γ((2ℓ − k + 3)/2))
  = −((m + 1)/2 + j)_n/((3/2 + j)_n n!) (−1/2)ⁿ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Finset Polynomial
open scoped Nat

namespace ClassicalAnalysis

/-- `Γ(−1/2 − j) (3/2)_j = −2√π (−1)ʲ`. -/
theorem Gamma_neg_half_sub_nat_mul (j : ℕ) :
    Gamma (-1 / 2 - j) * (ascPochhammer ℝ j).eval (3 / 2) = -2 * √π * (-1) ^ j := by
  have h := Gamma_one_half_sub_nat_mul (j + 1)
  rw [ascPochhammer_eval_succ_left, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    show (1 / 2 : ℝ) - ((j + 1 : ℕ) : ℝ) = -1 / 2 - j by push_cast; ring, pow_succ] at h
  rcases neg_one_pow_eq_or ℝ j with hj | hj <;> rw [hj] at h ⊢ <;> linarith

/-- **The coefficients of the odd series** [BDeSS09b, §6.3.3 B), p. 88]: for `k = 2j + 1`,
`m ≥ 3`, `ℓ = j + n`, `√(2π) 2^{k/2}/(Γ(−k/2) Γ((k + m)/2)) (−1)^ℓ 2^ℓ ℓ! Γ((2ℓ + m + 1)/2)/
((2ℓ + 1)! Γ((2ℓ − k + 3)/2)) = −((m + 1)/2 + j)_n/((3/2 + j)_n n!) (−1/2)ⁿ`. -/
theorem cylSpectrum_odd_series_coeff {m : ℕ} (hm : 3 ≤ m) (j n : ℕ) :
    √(2 * π) * 2 ^ (((2 * j + 1 : ℕ) : ℝ) / 2) /
        (Gamma (-((2 * j + 1 : ℕ) : ℝ) / 2) * Gamma ((((2 * j + 1 : ℕ) : ℝ) + m) / 2)) *
      ((-1) ^ (j + n) * 2 ^ (j + n) * ((j + n) ! : ℝ) *
        Gamma ((2 * ((j + n : ℕ) : ℝ) + m + 1) / 2) /
        (((2 * (j + n) + 1) ! : ℝ) *
          Gamma ((2 * ((j + n : ℕ) : ℝ) - ((2 * j + 1 : ℕ) : ℝ) + 3) / 2))) =
      -((ascPochhammer ℝ n).eval (((m : ℝ) + 1) / 2 + j) /
        ((ascPochhammer ℝ n).eval (3 / 2 + (j : ℝ)) * (n ! : ℝ)) * (-1 / 2) ^ n) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hu : 0 < ((m : ℝ) + 1) / 2 := by linarith
  have e1 : (2 : ℝ) ^ (((2 * j + 1 : ℕ) : ℝ) / 2) = 2 ^ j * √2 := by
    rw [show ((2 * j + 1 : ℕ) : ℝ) / 2 = (j : ℝ) + 1 / 2 by push_cast; ring,
      Real.rpow_add two_pos, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have e2 : -((2 * j + 1 : ℕ) : ℝ) / 2 = -1 / 2 - j := by push_cast; ring
  have e3 : (((2 * j + 1 : ℕ) : ℝ) + m) / 2 = ((m : ℝ) + 1) / 2 + (j : ℝ) := by push_cast; ring
  have e4 : (2 * ((j + n : ℕ) : ℝ) + m + 1) / 2 = ((m : ℝ) + 1) / 2 + ((j + n : ℕ) : ℝ) := by
    push_cast; ring
  have e5 : (2 * ((j + n : ℕ) : ℝ) - ((2 * j + 1 : ℕ) : ℝ) + 3) / 2 = (n : ℝ) + 1 := by
    push_cast; ring
  have hΓ := Gamma_neg_half_sub_nat_mul j
  have hsq : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have h2π : √(2 * π) = √2 * √π := Real.sqrt_mul zero_le_two π
  have hGu := (Real.Gamma_pos_of_pos hu).ne'
  have hp1 := (ascPochhammer_pos j (3 / 2 : ℝ) (by norm_num)).ne'
  have hp3 := (ascPochhammer_pos j (((m : ℝ) + 1) / 2) hu).ne'
  have hp4 := (ascPochhammer_pos (j + n) (3 / 2 : ℝ) (by norm_num)).ne'
  have hfn' : (n ! : ℝ) ≠ 0 := by positivity
  have hfl : ((j + n) ! : ℝ) ≠ 0 := by positivity
  have hs : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  have hΓ' : Gamma (-1 / 2 - (j : ℝ)) =
      -2 * √π * (-1) ^ j / (ascPochhammer ℝ j).eval (3 / 2) := by
    rw [eq_div_iff hp1, hΓ]
  have h4 : (4 : ℝ) ^ (j + n) = 2 ^ j * 2 ^ n * (2 ^ j * 2 ^ n) := by
    rw [← pow_add, ← mul_pow]; norm_num
  have hK := kummer_coeff_normal_form (by norm_num : (0 : ℝ) < 3 / 2) hu j n
  rw [e1, e2, e3, e4, e5, hΓ', h2π, Gamma_add_nat_eq_ascPochhammer_mul hu,
    Gamma_add_nat_eq_ascPochhammer_mul hu, Real.Gamma_nat_eq_factorial,
    factorial_two_mul_add_one_eq, h4, ← hK, pow_add, pow_add]
  rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> field_simp <;> linear_combination
    (-(ascPochhammer ℝ (j + n)).eval (((m : ℝ) + 1) / 2)) * hs2

end ClassicalAnalysis
