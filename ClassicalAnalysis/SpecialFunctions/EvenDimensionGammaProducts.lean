/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Gamma products in even dimension

Clifford-free.  The eigenvalues of the Clifford–Fourier kernel in dimension `m` are quotients
`(−1)^{…} √π Γ((m − 1)/2) / (Γ(·) Γ(·))` of Gamma values at half-integers.  For even `m = 2n + 2`
these reduce, through (7), to the reciprocal of the polynomial

  `Q(k) = (k + 1)(k + 3)⋯(k + m − 3)` (`oddShiftProduct (m/2 − 1) k`, `n = m/2 − 1` factors)

times `c_m⁻¹ = 2^{m/2−1} Γ((m − 1)/2)/√π` (`evenDimConstant`); for odd `m` they are a ratio of
double factorials which is not a polynomial in `k` (Remark 1).

## Main results

* `Gamma_nat_add_eq_prod_mul`, `Gamma_half_add_mul_Gamma_half_sub`,
  `Gamma_half_add_mul_Gamma_half_sub_mul_cos` — (7): `Γ(n + z) = z(z + 1)⋯(z + n − 1)Γ(z)` off the
  poles, and `Γ(1/2 + z)Γ(1/2 − z) = π / cos(πz)` (cleared of the denominator when `cos(πz) ≠ 0`).
* `Gamma_mul_Gamma_even_eq_prod_mul`, `Gamma_mul_Gamma_even_even`,
  `oddShiftProduct_eq_doubleFactorial_div`, `eigenvalue_even_even` — `m`, `k` even:
  `Γ((k + m − 1)/2)Γ((−k + 1)/2) = 2^{1−m/2} Q(k) π (−1)^{k/2}`, `Q(k) = (k + m − 3)‼/(k − 1)‼`, and
  the eigenvalue `2^{m/2−1}Γ((m − 1)/2)/√π · Q(k)⁻¹`.
* `Gamma_mul_Gamma_even_odd_eq_prod_mul`, `Gamma_succ_half_mul_Gamma_neg_half`,
  `Gamma_mul_Gamma_even_odd`, `doubleFactorial_div_eq_oddShiftProduct_succ`, `eigenvalue_even_odd`,
  `eigenvalue_even_odd'` — `m` even, `k` odd, with `Q(k + 1) = (k + m − 2)‼/k‼`.
* `oddShiftProduct_reflect`, `oddShiftProduct_reflect_succ` — `Q(−k − m + 2) = (−1)^{m/2−1}Q(k)` and
  `Q(−(k + m − 1)) = (−1)^{m/2−1}Q(k + 1)`.
* `Gamma_half_sub_nat`, `Gamma_odd_dim_eq_factorial`, `factorial_half_eq_doubleFactorial_div`,
  `Gamma_mul_Gamma_odd_even`, `eigenvalue_odd_even` — Remark 1, `m` odd, `k` even:
  `Γ(1/2 − n) = (−1)ⁿ√π 2^{2n} n!/(2n)!` and the eigenvalue
  `Γ((m − 1)/2)(k − 1)‼/(k + m − 3)‼ · 2^{(m−3)/2}`.
* `not_exists_polynomial_eq_doubleFactorial_div` — **the method fails for `m` odd**: no polynomial
  agrees with `(k + m − 3)‼/(k − 1)‼` at every even `k`; against
  `exists_polynomial_eq_doubleFactorial_div` for `m` even, through `oddShiftPoly`
  (`eval_oddShiftPoly`, `natDegree_oddShiftPoly`).
* `evenDimConstant_pos`, `evenDimConstant_two`, `evenDimConstant_four`, `evenDimConstant_six`,
  `inv_evenDimConstant`, `oddShiftProduct_one`, `oddShiftProduct_two`, `complex_I_pow_of_even`,
  `complex_neg_I_pow_of_even` — small cases; `gamma_half_mul_two_rpow`,
  `gamma_three_halves_mul_two_rpow`, `gamma_five_halves_mul_two_rpow`,
  `gamma_seven_halves_mul_two_rpow` — `Γ(ν + 1) 2^ν = √(π/2), √(π/2), 3√(π/2), 15√(π/2)` for
  `ν = −1/2, 1/2, 3/2, 5/2`.
* `eigenvalue_pochhammer_even`, `eigenvalue_pochhammer_odd` — for every `m ≥ 2`, the eigenvalues in
  Pochhammer form `Γ(ν₁)(2j)!/(j! Γ(j + ν₁) 4ʲ)` and `−Γ(ν₁)(2j + 1)!/(2 j! Γ(j + ν₁ + 1) 4ʲ)`,
  `ν₁ = (m − 1)/2`.
* `cexp_neg_I_pi_div_two_mul_nat_sub`, `neg_I_pow_two_mul` — the phases
  `exp(−iπ/2 (a − b)) = (−i)ᵃ iᵇ` and `(−i)^{2p} = (−1)ᵖ`.
-/

@[expose] public section

noncomputable section

open Real Finset Polynomial
open scoped Nat

namespace ClassicalAnalysis

/-- The paper's `Q(k) = (k + 1)(k + 3)⋯(k + m − 3)`, with `n = m/2 − 1` factors. -/
def oddShiftProduct (n : ℕ) (k : ℝ) : ℝ :=
  ∏ j ∈ Finset.range n, (k + 2 * j + 1)

/-- The paper's constant `c_m = √π / (2^{m/2 − 1} Γ((m − 1)/2))`. -/
def evenDimConstant (m : ℕ) : ℝ :=
  √π / (2 ^ ((m : ℝ) / 2 - 1) * Real.Gamma ((m - 1) / 2))

/-- (7), first half: `Γ(n + z) = z(z + 1)⋯(z + n − 1) Γ(z)` away from the poles. -/
theorem Gamma_nat_add_eq_prod_mul (n : ℕ) {z : ℝ} (hz : ∀ m : ℕ, z ≠ -m) :
    Real.Gamma (n + z) = (∏ j ∈ Finset.range n, (z + j)) * Real.Gamma z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : (n : ℝ) + z ≠ 0 := fun h => hz n (by linarith)
    rw [Nat.cast_succ, show (n : ℝ) + 1 + z = (n + z) + 1 by ring, Real.Gamma_add_one hne, ih,
      Finset.prod_range_succ]
    ring

/-- (7), first half, for `z > 0`. -/
theorem Gamma_nat_add_eq_prod_mul_of_pos (n : ℕ) {z : ℝ} (hz : 0 < z) :
    Real.Gamma (n + z) = (∏ j ∈ Finset.range n, (z + j)) * Real.Gamma z :=
  Gamma_nat_add_eq_prod_mul n fun m h => by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith

/-- (7), second half: `Γ(1/2 + z) Γ(1/2 − z) = π / cos(πz)` for every real `z` (both sides vanish
when `cos(πz) = 0`, with mathlib's conventions). -/
theorem Gamma_half_add_mul_Gamma_half_sub (z : ℝ) :
    Real.Gamma (1 / 2 + z) * Real.Gamma (1 / 2 - z) = π / Real.cos (π * z) := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 2 + z)
  rw [show 1 - (1 / 2 + z) = 1 / 2 - z by ring,
    show π * (1 / 2 + z) = π * z + π / 2 by ring, Real.sin_add_pi_div_two] at h
  exact h

/-- (7), second half, cleared of the denominator: `Γ(1/2 + z) Γ(1/2 − z) cos(πz) = π` when
`cos(πz) ≠ 0`. -/
theorem Gamma_half_add_mul_Gamma_half_sub_mul_cos {z : ℝ} (hz : Real.cos (π * z) ≠ 0) :
    Real.Gamma (1 / 2 + z) * Real.Gamma (1 / 2 - z) * Real.cos (π * z) = π := by
  rw [Gamma_half_add_mul_Gamma_half_sub, div_mul_cancel₀ _ hz]

/-- `Q₀ = 1`. -/
@[simp] theorem oddShiftProduct_zero (k : ℝ) : oddShiftProduct 0 k = 1 := by
  simp [oddShiftProduct]

/-- `Q₁(k) = k + 1`. -/
theorem oddShiftProduct_one (k : ℝ) : oddShiftProduct 1 k = k + 1 := by
  simp [oddShiftProduct]

/-- `Q₂(k) = (k + 1)(k + 3)`. -/
theorem oddShiftProduct_two (k : ℝ) : oddShiftProduct 2 k = (k + 1) * (k + 3) := by
  simp only [oddShiftProduct, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]
  push_cast
  ring

/-- `Q_{n+1}(k) = Q_n(k)(k + 2n + 1)`. -/
theorem oddShiftProduct_succ (n : ℕ) (k : ℝ) :
    oddShiftProduct (n + 1) k = oddShiftProduct n k * (k + 2 * n + 1) := by
  simp [oddShiftProduct, Finset.prod_range_succ]

/-- `Q_{n+1}(k) = (k + 1) Q_n(k + 2)`. -/
theorem oddShiftProduct_succ' (n : ℕ) (k : ℝ) :
    oddShiftProduct (n + 1) k = oddShiftProduct n (k + 2) * (k + 1) := by
  simp only [oddShiftProduct, Finset.prod_range_succ']
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    ring
  · simp

/-- `Q_n(k) > 0` for `k > −1`. -/
theorem oddShiftProduct_pos (n : ℕ) {k : ℝ} (hk : -1 < k) : 0 < oddShiftProduct n k :=
  Finset.prod_pos fun j _ => by
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith

/-- The product `∏_{j<n} ((y + 1)/2 + j)` of (7) is `Q_n(y)/2ⁿ`. -/
theorem prod_half_add_eq_oddShiftProduct_div (n : ℕ) (y : ℝ) :
    ∏ j ∈ Finset.range n, ((y + 1) / 2 + j) = oddShiftProduct n y / 2 ^ n := by
  rw [oddShiftProduct, eq_div_iff (by positivity)]
  conv_lhs => rw [show (2 : ℝ) ^ n = ∏ _j ∈ Finset.range n, (2 : ℝ) by simp]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

/-- **Reflection of `Q`**: `Q_n(−k − m + 2) = (−1)^{m/2−1} Q_n(k)` with `m = 2n + 2`. -/
theorem oddShiftProduct_reflect (n : ℕ) (k : ℝ) :
    oddShiftProduct n (-k - (2 * n + 2) + 2) = (-1) ^ n * oddShiftProduct n k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have h := ih k
    rw [oddShiftProduct_succ', oddShiftProduct_succ, pow_succ]
    rw [show -k - (2 * ((n + 1 : ℕ) : ℝ) + 2) + 2 + 2 = -k - (2 * n + 2) + 2 by push_cast; ring, h]
    push_cast
    ring

/-- **Reflection of `Q`, odd shift**: `Q_n(−(k + m − 1)) = (−1)^{m/2−1} Q_n(k + 1)` with
`m = 2n + 2`. -/
theorem oddShiftProduct_reflect_succ (n : ℕ) (k : ℝ) :
    oddShiftProduct n (-(k + (2 * n + 2) - 1)) = (-1) ^ n * oddShiftProduct n (k + 1) := by
  rw [← oddShiftProduct_reflect]
  congr 1
  ring

/-- `(k − 1)‼ Q_n(k) = (k + 2n − 1)‼` for natural `k`. -/
theorem doubleFactorial_mul_oddShiftProduct (n k : ℕ) :
    ((k - 1)‼ : ℝ) * oddShiftProduct n k = ((k + 2 * n - 1)‼ : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [oddShiftProduct_succ, ← mul_assoc, ih]
    rcases Nat.eq_zero_or_pos (k + 2 * n) with h | h
    · obtain ⟨rfl, rfl⟩ : k = 0 ∧ n = 0 := by omega
      simp
    · rw [show k + 2 * (n + 1) - 1 = (k + 2 * n) + 1 by omega, Nat.doubleFactorial_add_one]
      push_cast
      ring

/-- `Q_n(k) = (k + 2n − 1)‼ / (k − 1)‼` for natural `k`. -/
theorem oddShiftProduct_natCast (n k : ℕ) :
    oddShiftProduct n k = ((k + 2 * n - 1)‼ : ℝ) / ((k - 1)‼ : ℝ) := by
  rw [← doubleFactorial_mul_oddShiftProduct, mul_div_cancel_left₀]
  exact_mod_cast (Nat.doubleFactorial_pos _).ne'

/-- `2^{1 − m/2} = 2^{−n}` for `m = 2n + 2`. -/
theorem two_rpow_one_sub_half (n : ℕ) :
    (2 : ℝ) ^ (1 - ((2 * n + 2 : ℕ) : ℝ) / 2) = ((2 : ℝ) ^ n)⁻¹ := by
  rw [show 1 - ((2 * n + 2 : ℕ) : ℝ) / 2 = -(n : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]

/-- `2^{m/2 − 1} = 2ⁿ` for `m = 2n + 2`. -/
theorem two_rpow_half_sub_one (n : ℕ) :
    (2 : ℝ) ^ (((2 * n + 2 : ℕ) : ℝ) / 2 - 1) = (2 : ℝ) ^ n := by
  rw [show ((2 * n + 2 : ℕ) : ℝ) / 2 - 1 = (n : ℝ) by push_cast; ring, Real.rpow_natCast]

/-- An even `m ≥ 2` is `2n + 2` with `n = m/2 − 1`. -/
theorem exists_eq_two_mul_add_two {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) :
    m = 2 * (m / 2 - 1) + 2 := by
  obtain ⟨r, rfl⟩ := hm
  omega

/-- `cos(πk/2) = (−1)^{k/2}` for even `k`. -/
theorem cos_pi_mul_half_of_even {k : ℕ} (hk : Even k) :
    Real.cos (π * ((k : ℝ) / 2)) = (-1) ^ (k / 2) := by
  obtain ⟨i, rfl⟩ := hk
  rw [show i + i = 2 * i by ring, Nat.mul_div_cancel_left _ two_pos, ← Real.cos_nat_mul_pi]
  congr 1
  push_cast
  ring

/-- `cos(π(k + 1)/2) = (−1)^{(k+1)/2}` for odd `k`. -/
theorem cos_pi_mul_succ_half_of_odd {k : ℕ} (hk : Odd k) :
    Real.cos (π * (((k : ℝ) + 1) / 2)) = (-1) ^ ((k + 1) / 2) := by
  have : Even (k + 1) := hk.add_one
  have h := cos_pi_mul_half_of_even this
  push_cast at h
  exact h

/-- The printed first step for even `m`: `Γ((k + m − 1)/2) Γ((−k + 1)/2)
= ((k + 1)/2)((k + 3)/2)⋯((k + m − 3)/2) Γ(1/2 + k/2) Γ(1/2 − k/2)`. -/
theorem Gamma_mul_Gamma_even_eq_prod_mul {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) (k : ℕ) :
    Real.Gamma (((k : ℝ) + m - 1) / 2) * Real.Gamma ((-(k : ℝ) + 1) / 2) =
      (∏ j ∈ Finset.range (m / 2 - 1), (((k : ℝ) + 1) / 2 + j)) *
        (Real.Gamma (1 / 2 + (k : ℝ) / 2) * Real.Gamma (1 / 2 - (k : ℝ) / 2)) := by
  have hm' := exists_eq_two_mul_add_two hm hm2
  generalize m / 2 - 1 = n at hm'
  subst hm'
  have hpos : (0 : ℝ) < ((k : ℝ) + 1) / 2 := by positivity
  rw [show (((k : ℝ) + ((2 * n + 2 : ℕ) : ℝ) - 1) / 2) = n + ((k : ℝ) + 1) / 2 by push_cast; ring,
    Gamma_nat_add_eq_prod_mul_of_pos n hpos, show ((k : ℝ) + 1) / 2 = 1 / 2 + (k : ℝ) / 2 by ring,
    show (-(k : ℝ) + 1) / 2 = 1 / 2 - (k : ℝ) / 2 by ring]
  ring

/-- **The Gamma product for `m` and `k` even**:
`Γ((k + m − 1)/2) Γ((−k + 1)/2) = 2^{1 − m/2} Q(k) π (−1)^{k/2}`. -/
theorem Gamma_mul_Gamma_even_even {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) {k : ℕ} (hk : Even k) :
    Real.Gamma (((k : ℝ) + m - 1) / 2) * Real.Gamma ((-(k : ℝ) + 1) / 2) =
      2 ^ (1 - (m : ℝ) / 2) * oddShiftProduct (m / 2 - 1) k * π * (-1) ^ (k / 2) := by
  rw [Gamma_mul_Gamma_even_eq_prod_mul hm hm2, Gamma_half_add_mul_Gamma_half_sub,
    cos_pi_mul_half_of_even hk, prod_half_add_eq_oddShiftProduct_div]
  have hm' := exists_eq_two_mul_add_two hm hm2
  generalize m / 2 - 1 = n at hm'
  subst hm'
  rw [two_rpow_one_sub_half]
  have hs : ((-1 : ℝ) ^ (k / 2)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hs0 : ((-1 : ℝ) ^ (k / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  generalize ((-1 : ℝ) ^ (k / 2)) = s at hs hs0 ⊢
  field_simp
  linear_combination (-oddShiftProduct n k) * hs

/-- `Q(k) = (k + m − 3)‼ / (k − 1)‼` for even `m ≥ 2` and natural `k`. -/
theorem oddShiftProduct_eq_doubleFactorial_div {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) (k : ℕ) :
    oddShiftProduct (m / 2 - 1) k = ((k + m - 3)‼ : ℝ) / ((k - 1)‼ : ℝ) := by
  rw [oddShiftProduct_natCast]
  have hm' := exists_eq_two_mul_add_two hm hm2
  congr 3
  omega

/-- **The eigenvalue for `m` and `k` even**:
`(−1)^{k/2} √π Γ((m − 1)/2) / (Γ((−k + 1)/2) Γ((k + m − 1)/2)) = 2^{m/2−1} Γ((m − 1)/2)/√π · Q(k)⁻¹`.
-/
theorem eigenvalue_even_even {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) {k : ℕ} (hk : Even k) :
    (-1) ^ (k / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma ((-(k : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + m - 1) / 2)) =
      2 ^ ((m : ℝ) / 2 - 1) * Real.Gamma (((m : ℝ) - 1) / 2) / √π *
        (oddShiftProduct (m / 2 - 1) k)⁻¹ := by
  rw [mul_comm (Real.Gamma ((-(k : ℝ) + 1) / 2)), Gamma_mul_Gamma_even_even hm hm2 hk]
  have hQ := oddShiftProduct_pos (m / 2 - 1) (k := k) (by have := k.cast_nonneg (α := ℝ); linarith)
  have hm' := exists_eq_two_mul_add_two hm hm2
  generalize m / 2 - 1 = n at hm' hQ ⊢
  subst hm'
  rw [two_rpow_one_sub_half, two_rpow_half_sub_one]
  have hs : ((-1 : ℝ) ^ (k / 2)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hs0 : ((-1 : ℝ) ^ (k / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpi : √π ^ 2 = π := Real.sq_sqrt pi_pos.le
  have hpi0 : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  generalize ((-1 : ℝ) ^ (k / 2)) = s at hs hs0 ⊢
  generalize Real.Gamma ((((2 * n + 2 : ℕ) : ℝ) - 1) / 2) = G
  field_simp
  linear_combination (2 ^ n * G * √π ^ 2 - G * π * 2 ^ n) * hs +
    (G * (1 + 2 ^ n) - 2 ^ n * G * s ^ 2) * hpi

/-- The printed first step for even `m` and odd `k`: `Γ((k + m)/2) Γ(−k/2)
= ((k + 2)/2)((k + 4)/2)⋯((k + m − 2)/2) Γ((k + 2)/2) Γ(−k/2)`. -/
theorem Gamma_mul_Gamma_even_odd_eq_prod_mul {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) (k : ℕ) :
    Real.Gamma (((k : ℝ) + m) / 2) * Real.Gamma (-(k : ℝ) / 2) =
      (∏ j ∈ Finset.range (m / 2 - 1), (((k : ℝ) + 2) / 2 + j)) *
        (Real.Gamma (((k : ℝ) + 2) / 2) * Real.Gamma (-(k : ℝ) / 2)) := by
  have hm' := exists_eq_two_mul_add_two hm hm2
  generalize m / 2 - 1 = n at hm'
  subst hm'
  have hpos : (0 : ℝ) < ((k : ℝ) + 2) / 2 := by positivity
  rw [show (((k : ℝ) + ((2 * n + 2 : ℕ) : ℝ)) / 2) = n + ((k : ℝ) + 2) / 2 by push_cast; ring,
    Gamma_nat_add_eq_prod_mul_of_pos n hpos]
  ring

/-- The printed second step for odd `k`: `Γ((k + 2)/2) Γ(−k/2) = π / cos(π(k + 1)/2)`. -/
theorem Gamma_succ_half_mul_Gamma_neg_half (k : ℝ) :
    Real.Gamma ((k + 2) / 2) * Real.Gamma (-k / 2) = π / Real.cos (π * ((k + 1) / 2)) := by
  rw [← Gamma_half_add_mul_Gamma_half_sub]
  congr 2 <;> ring

/-- `(k + m − 2)‼ / k‼ = Q(k + 1)` for even `m ≥ 2` and natural `k`. -/
theorem doubleFactorial_div_eq_oddShiftProduct_succ {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m)
    (k : ℕ) : ((k + m - 2)‼ : ℝ) / (k‼ : ℝ) = oddShiftProduct (m / 2 - 1) ((k : ℝ) + 1) := by
  have h := oddShiftProduct_natCast (m / 2 - 1) (k + 1)
  push_cast at h
  rw [h]
  have hm' := exists_eq_two_mul_add_two hm hm2
  congr 3
  omega

/-- **The Gamma product for `m` even and `k` odd**:
`Γ((k + m)/2) Γ(−k/2) = 2^{1 − m/2} ((k + m − 2)‼ / k‼) π (−1)^{(k+1)/2}`. -/
theorem Gamma_mul_Gamma_even_odd {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) {k : ℕ} (hk : Odd k) :
    Real.Gamma (((k : ℝ) + m) / 2) * Real.Gamma (-(k : ℝ) / 2) =
      2 ^ (1 - (m : ℝ) / 2) * (((k + m - 2)‼ : ℝ) / (k‼ : ℝ)) * π * (-1) ^ ((k + 1) / 2) := by
  rw [Gamma_mul_Gamma_even_odd_eq_prod_mul hm hm2, Gamma_succ_half_mul_Gamma_neg_half,
    cos_pi_mul_succ_half_of_odd hk, doubleFactorial_div_eq_oddShiftProduct_succ hm hm2,
    show ((k : ℝ) + 2) / 2 = (((k : ℝ) + 1) + 1) / 2 by ring, prod_half_add_eq_oddShiftProduct_div]
  have hm' := exists_eq_two_mul_add_two hm hm2
  generalize m / 2 - 1 = n at hm'
  subst hm'
  rw [two_rpow_one_sub_half]
  have hs : ((-1 : ℝ) ^ ((k + 1) / 2)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hs0 : ((-1 : ℝ) ^ ((k + 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  generalize ((-1 : ℝ) ^ ((k + 1) / 2)) = s at hs hs0 ⊢
  field_simp
  linear_combination (-oddShiftProduct n ((k : ℝ) + 1)) * hs

/-- The common computation behind the eigenvalues for `m` even and `k` odd. -/
theorem sqrt_pi_mul_Gamma_div_Gamma_mul_Gamma_of_even_of_odd {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m)
    {k : ℕ} (hk : Odd k) (e : ℕ) :
    (-1) ^ e * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma (-(k : ℝ) / 2) * Real.Gamma (((k : ℝ) + m) / 2)) =
      2 ^ ((m : ℝ) / 2 - 1) * Real.Gamma (((m : ℝ) - 1) / 2) / √π *
        ((-1) ^ e * (-1) ^ ((k + 1) / 2)) * (oddShiftProduct (m / 2 - 1) ((k : ℝ) + 1))⁻¹ := by
  rw [mul_comm (Real.Gamma (-(k : ℝ) / 2)), Gamma_mul_Gamma_even_odd hm hm2 hk,
    doubleFactorial_div_eq_oddShiftProduct_succ hm hm2]
  have hQ := oddShiftProduct_pos (m / 2 - 1) (k := (k : ℝ) + 1)
    (by have := k.cast_nonneg (α := ℝ); linarith)
  have hm' := exists_eq_two_mul_add_two hm hm2
  generalize m / 2 - 1 = n at hm' hQ ⊢
  subst hm'
  rw [two_rpow_one_sub_half, two_rpow_half_sub_one]
  have hs : ((-1 : ℝ) ^ ((k + 1) / 2)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hs0 : ((-1 : ℝ) ^ ((k + 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpi : √π ^ 2 = π := Real.sq_sqrt pi_pos.le
  have hpi0 : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  generalize ((-1 : ℝ) ^ ((k + 1) / 2)) = s at hs hs0 ⊢
  generalize Real.Gamma ((((2 * n + 2 : ℕ) : ℝ) - 1) / 2) = G
  generalize ((-1 : ℝ) ^ e) = t
  field_simp
  linear_combination (-(t * G * π)) * hs + (t * G) * hpi

@[deprecated (since := "2026-11-18")] alias eigenvalue_even_odd_aux :=
  sqrt_pi_mul_Gamma_div_Gamma_mul_Gamma_of_even_of_odd

/-- **The eigenvalue for `m` even and `k` odd, sign `(−1)^{(k−1)/2}`**:
`(−1)^{(k−1)/2} √π Γ((m − 1)/2) / (Γ(−k/2) Γ((k + m)/2)) = −2^{m/2−1} Γ((m − 1)/2)/√π · Q(k + 1)⁻¹`.
-/
theorem eigenvalue_even_odd {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) {k : ℕ} (hk : Odd k) :
    (-1) ^ ((k - 1) / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma (-(k : ℝ) / 2) * Real.Gamma (((k : ℝ) + m) / 2)) =
      2 ^ ((m : ℝ) / 2 - 1) * Real.Gamma (((m : ℝ) - 1) / 2) / √π * (-1) *
        (oddShiftProduct (m / 2 - 1) ((k : ℝ) + 1))⁻¹ := by
  rw [sqrt_pi_mul_Gamma_div_Gamma_mul_Gamma_of_even_of_odd hm hm2 hk]
  obtain ⟨i, rfl⟩ := hk
  rw [show (2 * i + 1 - 1) / 2 = i by omega, show (2 * i + 1 + 1) / 2 = i + 1 by omega, pow_succ]
  have h : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  linear_combination (-(2 ^ ((m : ℝ) / 2 - 1) * Real.Gamma (((m : ℝ) - 1) / 2) / √π *
    (oddShiftProduct (m / 2 - 1) ((2 * i + 1 : ℕ) + 1))⁻¹)) * h

/-- **The eigenvalue for `m` even and `k` odd, sign `(−1)^{(k+1)/2}`**:
`(−1)^{(k+1)/2} √π Γ((m − 1)/2) / (Γ(−k/2) Γ((k + m)/2)) = 2^{m/2−1} Γ((m − 1)/2)/√π · Q(k + 1)⁻¹`.
-/
theorem eigenvalue_even_odd' {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) {k : ℕ} (hk : Odd k) :
    (-1) ^ ((k + 1) / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma (-(k : ℝ) / 2) * Real.Gamma (((k : ℝ) + m) / 2)) =
      2 ^ ((m : ℝ) / 2 - 1) * Real.Gamma (((m : ℝ) - 1) / 2) / √π *
        (oddShiftProduct (m / 2 - 1) ((k : ℝ) + 1))⁻¹ := by
  rw [sqrt_pi_mul_Gamma_div_Gamma_mul_Gamma_of_even_of_odd hm hm2 hk, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-! ### Remark 1: odd `m` -/

/-- `(2n)! = 2ⁿ n! (2n − 1)‼`. -/
theorem factorial_two_mul_eq_doubleFactorial (n : ℕ) :
    ((2 * n)! : ℝ) = 2 ^ n * n ! * ((2 * n - 1)‼ : ℝ) := by
  rcases n with _ | n
  · simp
  · rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
      show 2 * n + 1 + 1 = 2 * (n + 1) by ring, Nat.doubleFactorial_two_mul,
      show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    push_cast
    ring

/-- `(2l + 1)! = 2ˡ l! (2l + 1)!!`. -/
theorem factorial_two_mul_add_one_eq_doubleFactorial (l : ℕ) :
    ((2 * l + 1)! : ℝ) = 2 ^ l * (l ! : ℝ) * ((2 * l + 1)‼ : ℝ) := by
  rw [Nat.factorial_eq_mul_doubleFactorial (2 * l), Nat.doubleFactorial_two_mul]
  push_cast; ring

/-- `Γ(1/2 − n) = (−1)ⁿ √π 2^{2n} n! / (2n)!`. -/
theorem Gamma_half_sub_nat (n : ℕ) :
    Real.Gamma (1 / 2 - n) = (-1) ^ n * √π * 2 ^ (2 * n) * n ! / (2 * n)! := by
  have h := Gamma_half_add_mul_Gamma_half_sub n
  rw [add_comm, Real.Gamma_nat_add_half, mul_comm π, Real.cos_nat_mul_pi] at h
  rw [factorial_two_mul_eq_doubleFactorial]
  have hD : (0 : ℝ) < ((2 * n - 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hpi : √π ^ 2 = π := Real.sq_sqrt pi_pos.le
  have hpi0 : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  have hs : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hs0 : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  generalize ((-1 : ℝ) ^ n) = s at hs hs0 h ⊢
  generalize Real.Gamma (1 / 2 - n) = G at h ⊢
  generalize ((2 * n - 1)‼ : ℝ) = D at hD h ⊢
  rw [pow_mul, show ((2 : ℝ) ^ 2) ^ n = 2 ^ n * 2 ^ n by rw [← pow_two, ← pow_mul, ← pow_mul,
    mul_comm]]
  field_simp at h ⊢
  refine mul_left_cancel₀ (mul_ne_zero hpi0 hs0) ?_
  linear_combination h - 2 ^ n * s ^ 2 * hpi - 2 ^ n * π * hs

/-- An odd `m ≥ 3` is `2n + 3`. -/
theorem exists_eq_two_mul_add_three {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) :
    m = 2 * ((m - 3) / 2) + 3 := by
  obtain ⟨r, rfl⟩ := hm
  omega

/-- The printed first step of Remark 1: for `m` odd and `k` even,
`Γ((k + m − 1)/2) = ((k + m − 3)/2)⋯2·1 = ((k + m − 3)/2)!`. -/
theorem Gamma_odd_dim_eq_factorial {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) {k : ℕ} (hk : Even k) :
    Real.Gamma (((k : ℝ) + m - 1) / 2) = ((k + m - 3) / 2)! := by
  obtain ⟨i, rfl⟩ := hk
  have hm' := exists_eq_two_mul_add_three hm hm3
  generalize (m - 3) / 2 = n at hm'
  subst hm'
  rw [show ((((i + i : ℕ) : ℝ) + ((2 * n + 3 : ℕ) : ℝ) - 1) / 2) = ((i + n : ℕ) : ℝ) + 1 by
    push_cast; ring, Real.Gamma_nat_eq_factorial]
  congr 2
  omega

/-- The printed double-factorial form: `((k + m − 3)/2)! = (k + m − 3)‼ / 2^{(k+m−3)/2}` for `m` odd
and `k` even. -/
theorem factorial_half_eq_doubleFactorial_div {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) {k : ℕ}
    (hk : Even k) :
    (((k + m - 3) / 2)! : ℝ) = ((k + m - 3)‼ : ℝ) / 2 ^ ((k + m - 3) / 2) := by
  obtain ⟨i, rfl⟩ := hk
  have hm' := exists_eq_two_mul_add_three hm hm3
  generalize (m - 3) / 2 = n at hm'
  subst hm'
  rw [show i + i + (2 * n + 3) - 3 = 2 * (i + n) by omega, Nat.mul_div_cancel_left _ two_pos,
    Nat.doubleFactorial_two_mul]
  push_cast
  field_simp

/-- **The Gamma product of Remark 1** (`m` odd, `k` even):
`Γ((k + m − 1)/2) Γ((−k + 1)/2) = 2^{(3−m)/2} (k + m − 3)‼ (−1)^{k/2} √π / (k − 1)‼`. -/
theorem Gamma_mul_Gamma_odd_even {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) {k : ℕ} (hk : Even k) :
    Real.Gamma (((k : ℝ) + m - 1) / 2) * Real.Gamma ((-(k : ℝ) + 1) / 2) =
      2 ^ ((3 - (m : ℝ)) / 2) * ((k + m - 3)‼ : ℝ) * (-1) ^ (k / 2) * √π / ((k - 1)‼ : ℝ) := by
  rw [Gamma_odd_dim_eq_factorial hm hm3 hk]
  obtain ⟨i, rfl⟩ := hk
  have hm' := exists_eq_two_mul_add_three hm hm3
  generalize (m - 3) / 2 = n at hm'
  subst hm'
  rw [show (-((i + i : ℕ) : ℝ) + 1) / 2 = 1 / 2 - i by push_cast; ring, Gamma_half_sub_nat,
    show i + i + (2 * n + 3) - 3 = 2 * (i + n) by omega, Nat.mul_div_cancel_left _ two_pos,
    Nat.doubleFactorial_two_mul, show i + i = 2 * i by ring, Nat.mul_div_cancel_left _ two_pos,
    factorial_two_mul_eq_doubleFactorial,
    show (3 - ((2 * n + 3 : ℕ) : ℝ)) / 2 = -(n : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hD : (0 : ℝ) < ((2 * i - 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hf : (0 : ℝ) < i ! := by exact_mod_cast Nat.factorial_pos i
  push_cast
  field_simp
  ring

/-- **The eigenvalue of Remark 1** (`m` odd, `k` even):
`(−1)^{k/2} √π Γ((m − 1)/2) / (Γ((−k + 1)/2) Γ((k + m − 1)/2))
= Γ((m − 1)/2) (k − 1)‼ / (k + m − 3)‼ · 2^{(m−3)/2}`. -/
theorem eigenvalue_odd_even {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) {k : ℕ} (hk : Even k) :
    (-1) ^ (k / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma ((-(k : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + m - 1) / 2)) =
      Real.Gamma (((m : ℝ) - 1) / 2) * ((k - 1)‼ : ℝ) / ((k + m - 3)‼ : ℝ) *
        2 ^ (((m : ℝ) - 3) / 2) := by
  rw [mul_comm (Real.Gamma ((-(k : ℝ) + 1) / 2)), Gamma_mul_Gamma_odd_even hm hm3 hk]
  have h2 : (2 : ℝ) ^ ((3 - (m : ℝ)) / 2) = ((2 : ℝ) ^ (((m : ℝ) - 3) / 2))⁻¹ := by
    rw [← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (((m : ℝ) - 3) / 2) := by positivity
  have hD : (0 : ℝ) < ((k - 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hE : (0 : ℝ) < ((k + m - 3)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hs0 : ((-1 : ℝ) ^ (k / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpi0 : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  rw [h2]
  generalize ((-1 : ℝ) ^ (k / 2)) = s at hs0 ⊢
  generalize (2 : ℝ) ^ (((m : ℝ) - 3) / 2) = T at h2pos ⊢
  field_simp

/-- The ratio `R(k) = (k + m − 3)‼ / (k − 1)‼` of Remark 1 satisfies
`R(k + 2)(k + 1) = R(k)(k + m − 1)` for `m ≥ 3`. -/
theorem doubleFactorial_ratio_recurrence {m : ℕ} (hm3 : 3 ≤ m) (k : ℕ) :
    ((k + 2 + m - 3)‼ : ℝ) / ((k + 2 - 1)‼ : ℝ) * ((k : ℝ) + 1) =
      ((k + m - 3)‼ : ℝ) / ((k - 1)‼ : ℝ) * ((k : ℝ) + m - 1) := by
  rw [show k + 2 + m - 3 = (k + m - 3) + 2 by omega, Nat.doubleFactorial_add_two,
    show k + 2 - 1 = k + 1 by omega, Nat.doubleFactorial_add_one,
    show k + m - 3 + 2 = k + m - 1 by omega]
  have hD : (0 : ℝ) < ((k - 1)‼ : ℝ) := by exact_mod_cast Nat.doubleFactorial_pos _
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
  push_cast
  field_simp

/-- **The method fails for `m` odd**: for odd `m ≥ 3` no polynomial agrees with
`(k + m − 3)‼ / (k − 1)‼` at every even `k`.  A polynomial `P` doing so satisfies
`P(X + 2)(X + 1) = P(X)(X + m − 1)` at every even natural number, hence identically; then
`P(−1) = P(−3) = ⋯ = 0` since `m − 2j − 4 ≠ 0`, so `P = 0`, against `P(0) = (m − 3)‼ > 0`. -/
theorem not_exists_polynomial_eq_doubleFactorial_div {m : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) :
    ¬ ∃ P : Polynomial ℝ, ∀ k : ℕ, Even k →
      P.eval (k : ℝ) = ((k + m - 3)‼ : ℝ) / ((k - 1)‼ : ℝ) := by
  rintro ⟨P, hP⟩
  set Q : Polynomial ℝ := P.comp (X + C 2) * (X + C 1) - P * (X + C ((m : ℝ) - 1)) with hQdef
  have hQroot : ∀ i : ℕ, Q.IsRoot ((2 * i : ℕ) : ℝ) := by
    intro i
    have h1 := hP (2 * i + 2) ⟨i + 1, by ring⟩
    have h0 := hP (2 * i) ⟨i, by ring⟩
    have hr := doubleFactorial_ratio_recurrence hm3 (2 * i)
    rw [← h0, ← h1] at hr
    simp only [Polynomial.IsRoot, hQdef, eval_sub, eval_mul, eval_comp, eval_add, eval_X, eval_C]
    push_cast at hr ⊢
    linear_combination hr
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Q ?_
    refine Set.infinite_of_injective_forall_mem (f := fun i : ℕ => ((2 * i : ℕ) : ℝ)) ?_ hQroot
    intro a b hab
    simp only at hab
    have : 2 * a = 2 * b := by exact_mod_cast hab
    omega
  have hid : ∀ x : ℝ, P.eval (x + 2) * (x + 1) = P.eval x * (x + m - 1) := by
    intro x
    have := congrArg (Polynomial.eval x) hQ
    simp only [hQdef, eval_sub, eval_mul, eval_comp, eval_add, eval_X, eval_C, eval_zero] at this
    linear_combination this
  have hodd : ∀ j : ℕ, (m : ℝ) ≠ 2 * j + 2 := by
    intro j h
    have : m = 2 * j + 2 := by exact_mod_cast h
    obtain ⟨r, rfl⟩ := hm
    omega
  have hroots : ∀ j : ℕ, P.IsRoot (-(2 * (j : ℝ) + 1)) := by
    intro j
    induction j with
    | zero =>
      have h := hid (-1)
      have hm2 : (m : ℝ) - 2 ≠ 0 := fun h0 => hodd 0 (by push_cast; linarith)
      simp only [Polynomial.IsRoot]
      norm_num at h ⊢
      rcases h with h | h
      · exact h
      · exact absurd (by linarith) hm2
    | succ j ih =>
      have h := hid (-(2 * (j : ℝ) + 3))
      rw [show -(2 * (j : ℝ) + 3) + 2 = -(2 * (j : ℝ) + 1) by ring, ih.eq_zero, zero_mul] at h
      have hne : -(2 * (j : ℝ) + 3) + m - 1 ≠ 0 := fun h0 => hodd (j + 1) (by push_cast; linarith)
      simp only [Polynomial.IsRoot]
      push_cast
      rw [show -(2 * ((j : ℝ) + 1) + 1) = -(2 * (j : ℝ) + 3) by ring]
      exact (mul_eq_zero.mp h.symm).resolve_right hne
  have hP0 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P ?_
    refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => -(2 * (j : ℝ) + 1)) ?_ hroots
    intro a b hab
    have : (a : ℝ) = b := by simp only at hab; linarith
    exact_mod_cast this
  have h0 := hP 0 ⟨0, rfl⟩
  rw [hP0, eval_zero] at h0
  have hpos : (0 : ℝ) < ((0 + m - 3)‼ : ℝ) / ((0 - 1)‼ : ℝ) := by
    have := Nat.doubleFactorial_pos (0 + m - 3)
    have := Nat.doubleFactorial_pos (0 - 1)
    positivity
  push_cast at h0 hpos
  linarith

/-! ### The polynomial `Q` -/

/-- The polynomial `(X + 1)(X + 3)⋯(X + 2n − 1)`, whose values are `Q_n`. -/
def oddShiftPoly (n : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.range n, (X + C (2 * (j : ℝ) + 1))

/-- `oddShiftPoly n` evaluates to `Q_n`. -/
@[simp] theorem eval_oddShiftPoly (n : ℕ) (k : ℝ) : (oddShiftPoly n).eval k = oddShiftProduct n k := by
  simp only [oddShiftPoly, oddShiftProduct, eval_prod, eval_add, eval_X, eval_C]
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

/-- `oddShiftPoly n` is monic. -/
theorem monic_oddShiftPoly (n : ℕ) : (oddShiftPoly n).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _

/-- `oddShiftPoly n` has degree `n`. -/
theorem natDegree_oddShiftPoly (n : ℕ) : (oddShiftPoly n).natDegree = n := by
  rw [oddShiftPoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]
  simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- **The method works for `m` even**: for even `m ≥ 2` the polynomial `oddShiftPoly (m/2 − 1)`
agrees with `(k + m − 3)‼ / (k − 1)‼` at every natural `k`. -/
theorem exists_polynomial_eq_doubleFactorial_div {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) :
    ∃ P : Polynomial ℝ, P.natDegree = m / 2 - 1 ∧ ∀ k : ℕ,
      P.eval (k : ℝ) = ((k + m - 3)‼ : ℝ) / ((k - 1)‼ : ℝ) :=
  ⟨oddShiftPoly (m / 2 - 1), natDegree_oddShiftPoly _, fun k => by
    rw [eval_oddShiftPoly, oddShiftProduct_eq_doubleFactorial_div hm hm2]⟩

/-! ### Small cases and the constant `c_m` -/

/-- `c_m⁻¹ = 2^{m/2−1} Γ((m − 1)/2) / √π`. -/
theorem inv_evenDimConstant (m : ℕ) :
    (evenDimConstant m)⁻¹ = 2 ^ ((m : ℝ) / 2 - 1) * Real.Gamma (((m : ℝ) - 1) / 2) / √π := by
  rw [evenDimConstant, inv_div]

/-- `c₂ = 1`. -/
theorem evenDimConstant_two : evenDimConstant 2 = 1 := by
  rw [evenDimConstant, show ((2 : ℕ) : ℝ) / 2 - 1 = 0 by norm_num,
    show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num, Real.rpow_zero, one_mul,
    Real.Gamma_one_half_eq, div_self (Real.sqrt_pos.mpr pi_pos).ne']

/-- `c₄ = 1`. -/
theorem evenDimConstant_four : evenDimConstant 4 = 1 := by
  have h := Real.Gamma_nat_add_half 1
  rw [evenDimConstant, show ((4 : ℕ) : ℝ) / 2 - 1 = (1 : ℕ) by norm_num,
    show (((4 : ℕ) : ℝ) - 1) / 2 = (1 : ℕ) + 1 / 2 by norm_num, Real.rpow_natCast, h]
  have hpi0 : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  norm_num
  field_simp

/-- `c₆ = 1/3`. -/
theorem evenDimConstant_six : evenDimConstant 6 = 1 / 3 := by
  have h := Real.Gamma_nat_add_half 2
  rw [evenDimConstant, show ((6 : ℕ) : ℝ) / 2 - 1 = (2 : ℕ) by norm_num,
    show (((6 : ℕ) : ℝ) - 1) / 2 = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_natCast, h]
  have hpi0 : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  norm_num [Nat.doubleFactorial]
  field_simp

/-- `iᵐ = (−1)^{m/2}` for even `m`. -/
theorem complex_I_pow_of_even {m : ℕ} (hm : Even m) : Complex.I ^ m = (-1) ^ (m / 2) := by
  obtain ⟨r, rfl⟩ := hm
  rw [show r + r = 2 * r by ring, Nat.mul_div_cancel_left _ two_pos, pow_mul, Complex.I_sq]

/-- `(−i)ᵐ = (−1)^{m/2}` for even `m`. -/
theorem complex_neg_I_pow_of_even {m : ℕ} (hm : Even m) : (-Complex.I) ^ m = (-1) ^ (m / 2) := by
  rw [hm.neg_pow, complex_I_pow_of_even hm]

/-! ### The eigenvalues in Pochhammer form -/

/-- **The even eigenvalue in Pochhammer form**: for every `m ≥ 2`, with `ν₁ = (m − 1)/2`,
`(−1)ʲ √π Γ(ν₁) / (Γ((−2j + 1)/2) Γ((2j + m − 1)/2)) = Γ(ν₁) (2j)! / (j! Γ(j + ν₁) 4ʲ)`. -/
theorem eigenvalue_pochhammer_even {m : ℕ} (hm2 : 2 ≤ m) (j : ℕ) :
    (-1) ^ j * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma ((-(2 * j : ℝ) + 1) / 2) * Real.Gamma ((2 * j + m - 1) / 2)) =
      Real.Gamma (((m : ℝ) - 1) / 2) * (2 * j)! /
        (j ! * Real.Gamma (j + ((m : ℝ) - 1) / 2) * 4 ^ j) := by
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hG : 0 < Real.Gamma (j + ((m : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (by
    have := j.cast_nonneg (α := ℝ); linarith)
  rw [show (-(2 * j : ℝ) + 1) / 2 = 1 / 2 - j by ring, Gamma_half_sub_nat,
    show (2 * j + m - 1 : ℝ) / 2 = j + ((m : ℝ) - 1) / 2 by ring, pow_mul]
  have hs : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hs0 : ((-1 : ℝ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpi0 : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  have hf : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
  have hf2 : (0 : ℝ) < (2 * j)! := by exact_mod_cast Nat.factorial_pos _
  generalize ((-1 : ℝ) ^ j) = s at hs hs0 ⊢
  field_simp
  norm_num

/-- **The odd eigenvalue in Pochhammer form**: for every `m ≥ 2`, with `ν₁ = (m − 1)/2`,
`(−1)ʲ √π Γ(ν₁) / (Γ(−(2j + 1)/2) Γ((2j + 1 + m)/2)) = −Γ(ν₁) (2j + 1)! / (2 j! Γ(j + ν₁ + 1) 4ʲ)`.
-/
theorem eigenvalue_pochhammer_odd {m : ℕ} (hm2 : 2 ≤ m) (j : ℕ) :
    (-1) ^ j * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma (-(2 * j + 1 : ℝ) / 2) * Real.Gamma ((2 * j + 1 + m) / 2)) =
      -(Real.Gamma (((m : ℝ) - 1) / 2) * (2 * j + 1)! /
        (2 * j ! * Real.Gamma (j + ((m : ℝ) - 1) / 2 + 1) * 4 ^ j)) := by
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hG : 0 < Real.Gamma (j + ((m : ℝ) - 1) / 2 + 1) := Real.Gamma_pos_of_pos (by
    have := j.cast_nonneg (α := ℝ); linarith)
  rw [show -(2 * j + 1 : ℝ) / 2 = 1 / 2 - ((j + 1 : ℕ) : ℝ) by push_cast; ring, Gamma_half_sub_nat,
    show (2 * j + 1 + m : ℝ) / 2 = j + ((m : ℝ) - 1) / 2 + 1 by ring, pow_mul,
    show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ (2 * j + 1), Nat.factorial_succ j,
    pow_succ (-1 : ℝ), pow_succ ((2 : ℝ) ^ 2)]
  have hs : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have hs0 : ((-1 : ℝ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpi0 : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  have hf : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
  have hf2 : (0 : ℝ) < (2 * j + 1)! := by exact_mod_cast Nat.factorial_pos _
  generalize ((-1 : ℝ) ^ j) = s at hs hs0 ⊢
  push_cast
  field_simp
  ring

/-- `c_m > 0` for `m ≥ 2`. -/
theorem evenDimConstant_pos {m : ℕ} (hm : 2 ≤ m) : 0 < evenDimConstant m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hG : 0 < Real.Gamma (((m : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [evenDimConstant]
  have := Real.sqrt_pos.2 pi_pos
  positivity

/-! ### Gamma at half-integers times powers of two -/

/-- `Γ(1/2) 2^{−1/2} = √(π/2)`. -/
theorem gamma_half_mul_two_rpow : Gamma (-1 / 2 + 1) * (2 : ℝ) ^ (-1 / 2 : ℝ) = √(π / 2) := by
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_div' π (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]

/-- `Γ(3/2) 2^{1/2} = √(π/2)`. -/
theorem gamma_three_halves_mul_two_rpow :
    Gamma (1 / 2 + 1) * (2 : ℝ) ^ (1 / 2 : ℝ) = √(π / 2) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
    Real.sqrt_div' π (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  linear_combination h2

/-- `Γ(5/2) 2^{3/2} = 3√(π/2)`. -/
theorem gamma_five_halves_mul_two_rpow :
    Gamma (3 / 2 + 1) * (2 : ℝ) ^ (3 / 2 : ℝ) = 3 * √(π / 2) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  rw [Real.Gamma_add_one (by norm_num), show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.rpow_add_one (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_div' π (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  linear_combination 3 * h2

/-- `Γ(7/2) 2^{5/2} = 15√(π/2)`. -/
theorem gamma_seven_halves_mul_two_rpow :
    Gamma (5 / 2 + 1) * (2 : ℝ) ^ (5 / 2 : ℝ) = 15 * √(π / 2) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  rw [Real.Gamma_add_one (by norm_num), show (5 / 2 : ℝ) = 1 / 2 + 1 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    Real.rpow_add_one (by norm_num), Real.rpow_add_one (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_div' π (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  linear_combination 15 * h2

/-! ## The phases of the eigenvalues -/

/-- `exp(−iπ/2 (a − b)) = (−i)ᵃ iᵇ` for natural `a`, `b`. -/
theorem cexp_neg_I_pi_div_two_mul_nat_sub (a b : ℕ) :
    Complex.exp (-(Complex.I * ((π / 2 * ((a : ℝ) - b) : ℝ) : ℂ))) =
      (-Complex.I) ^ a * Complex.I ^ b := by
  rw [show -(Complex.I * ((π / 2 * ((a : ℝ) - b) : ℝ) : ℂ)) =
      a * (-((π : ℂ) / 2 * Complex.I)) + b * ((π : ℂ) / 2 * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_neg,
    Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- `(−i)^{2p} = (−1)ᵖ`. -/
theorem neg_I_pow_two_mul (p : ℕ) : (-Complex.I) ^ (2 * p) = (-1) ^ p := by
  rw [pow_mul, neg_sq, Complex.I_sq]

end ClassicalAnalysis
