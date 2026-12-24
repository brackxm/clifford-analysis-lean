/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.BesselGegenbauerExpansion
public import ClassicalAnalysis.SpecialFunctions.CliffordFourierClassProfiles

/-!
# The Gegenbauer–Bessel series of the kernels of the class (Theorems 4.2 and 5.3)

Clifford-free.  [DBDS11, Theorem 4.2, pp. 15–16, and Theorem 5.3, p. 24].  With `s = zw`,
`t = z√(1 − w²)` (`z = |x||y| > 0`, `w = ⟨ξ, η⟩ ∈ [−1, 1]`), the profiles `f̃^i_m`, `f̂^i_m`,
`g^i_m`
of `ClassicalAnalysis/SpecialFunctions/CliffordFourierClassProfiles.lean` are the series of
products `z^{−λ} J_{k+λ}(z) C_k^λ(w)` printed in the two theorems, with the double-factorial
coefficients of the paper.  All twelve displays are instances of the master expansion
`hasSum_besselRatioProfile` of `ClassicalAnalysis/SpecialFunctions/BesselGegenbauerExpansion.lean`
(`H^n_{λ−1/2}` in `C^λ`), the coefficients rewritten by `sqrt_mul_besselGegenbauerCoeff_nat`
(even `m`, integer `λ`) and `besselGegenbauerCoeff_half` (odd `m`, half-integer `λ`).

For `m = 2` the printed constant `(m/2 − 2)! = (−1)!` of `f̂` is undefined; there `f̂^0_2 =
−√(π/2) J̃_{−1/2}(t) = −cos t` has the Chebyshev series `hasSum_cfClassHat_two`.

## Main results

* `hasSum_cfClassTilde_even_even`, `hasSum_cfClassHat_even_even`, `hasSum_cfClassG_even_even`,
  `hasSum_cfClassTilde_even_odd`, `hasSum_cfClassHat_even_odd`, `hasSum_cfClassG_even_odd` —
  **Theorem 4.2**, Cases 1 and 2, `m ≥ 4` even.
* `hasSum_cfClassTilde_odd_even`, …, `hasSum_cfClassG_odd_odd` — **Theorem 5.3**, `m ≥ 3` odd.
* `hasSum_cfClassHat_two`, `hasSum_cfClassG_two` — `m = 2`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Finset Polynomial
open scoped Nat

namespace ClassicalAnalysis

/-! ## The two parities -/

private theorem hasSum_even_dim {L n : ℕ} (hL : 1 ≤ L) (hn : n ≤ 2 * L) (c : ℝ) {z w : ℝ}
    (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => c * (Gamma L * 2 ^ L * (((2 * j + n % 2 : ℕ) : ℝ) + L) *
        (((2 * j + n % 2 + n - 1)‼ : ℕ) : ℝ) / (((2 * j + n % 2 + 2 * L - 1 - n)‼ : ℕ) : ℝ)) *
        besselGegenbauerTerm L (2 * j + n % 2) w z)
      (c * (√(π / 2) * besselRatioProfile n ((L : ℝ) - 1 / 2) (z * w) (z ^ 2 * (1 - w ^ 2)))) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h := (hasSum_besselRatioProfile hL0 (n := n) (by exact_mod_cast (by omega : n ≤ 2 * L))
    hz hw).mul_left (c * √(π / 2))
  convert h using 1
  · funext j
    rw [← sqrt_mul_besselGegenbauerCoeff_nat hL (by
      rw [Nat.even_iff]; omega) (by omega)]
    ring
  · ring

private theorem hasSum_odd_dim {L n : ℕ} (hn : n ≤ 2 * L + 1) (c : ℝ) {z w : ℝ}
    (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => c * (Gamma (L + 1 / 2) * 2 ^ ((L : ℝ) + 1 / 2) *
        (((2 * j + n % 2 : ℕ) : ℝ) + (L + 1 / 2)) *
        (((2 * j + n % 2 + n - 1)‼ : ℕ) : ℝ) / (((2 * j + n % 2 + 2 * L - n)‼ : ℕ) : ℝ)) *
        besselGegenbauerTerm (L + 1 / 2) (2 * j + n % 2) w z)
      (c * besselRatioProfile n (L : ℝ) (z * w) (z ^ 2 * (1 - w ^ 2))) := by
  have hL0 : (0 : ℝ) < L + 1 / 2 := by positivity
  have h := (hasSum_besselRatioProfile hL0 (n := n) (by
    have : (n : ℝ) ≤ 2 * L + 1 := by exact_mod_cast hn
    linarith) hz hw).mul_left c
  rw [show (L : ℝ) + 1 / 2 - 1 / 2 = L by ring] at h
  convert h using 1
  funext j
  rw [← besselGegenbauerCoeff_half (by rw [Nat.even_iff]; omega) (by omega)]
  ring

private theorem sq_mul_sqrt' {z w : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    (z * √(1 - w ^ 2)) ^ 2 = z ^ 2 * (1 - w ^ 2) := by
  have : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
  rw [mul_pow, sq_sqrt (by linarith)]

private theorem cfClassConst_even {m : ℕ} (hm : Even m) : cfClassConst m = √(π / 2) := by
  simp [cfClassConst, hm]

private theorem cfClassConst_odd {m : ℕ} (hm : Odd m) : cfClassConst m = 1 := by
  simp [cfClassConst, Nat.not_even_iff_odd.2 hm]

private theorem gamma_natCast_succ (M : ℕ) : Gamma ((M + 1 : ℕ) : ℝ) = (M ! : ℝ) := by
  rw [Nat.cast_add_one, Gamma_nat_eq_factorial]

private theorem two_rpow_nat_add_half (L : ℕ) : (2 : ℝ) ^ ((L : ℝ) + 1 / 2) = 2 ^ L * √2 := by
  rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.sqrt_eq_rpow]

private theorem two_rpow_odd_sub_one (M : ℕ) :
    (2 : ℝ) ^ (((2 * M + 3 : ℕ) : ℝ) / 2 - 1) = 2 ^ M * √2 := by
  rw [← two_rpow_nat_add_half]; congr 1; push_cast; ring

private theorem two_rpow_odd_sub_two (M : ℕ) :
    (2 : ℝ) ^ (((2 * M + 3 : ℕ) : ℝ) / 2 - 2) = 2 ^ M * √2 / 2 := by
  rw [show ((2 * M + 3 : ℕ) : ℝ) / 2 - 2 = ((M : ℝ) + 1 / 2) - 1 by push_cast; ring,
    Real.rpow_sub (by norm_num), two_rpow_nat_add_half, Real.rpow_one]

/-! ## Theorem 4.2: even `m ≥ 4` -/

/-- **[DBDS11, Theorem 4.2], Case 1, `f̃`**: for even `m ≥ 4` and even `i ≤ m − 2`,
`f̃^i_m = −i (m/2 − 2)! 2^{m/2−2} ∑ⱼ (4j + m) (2j + i − 1)‼/(2j + m − i − 1)‼
z^{−m/2+1} J_{2j+m/2}(z) C_{2j+1}^{m/2−1}(w)`. -/
theorem hasSum_cfClassTilde_even_even {m i : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hi : Even i)
    (him : i ≤ m - 2) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => -(i : ℝ) * ((m / 2 - 2) ! : ℝ) * 2 ^ (m / 2 - 2) * (4 * j + m) *
        (((2 * j + i - 1)‼ : ℕ) : ℝ) / (((2 * j + m - i - 1)‼ : ℕ) : ℝ) *
        (z ^ (-(m : ℝ) / 2 + 1) * besselJ (2 * j + (m : ℝ) / 2) z *
          (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (2 * j + 1)).eval w))
      (cfClassTilde m i (z * w) (z * √(1 - w ^ 2))) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 2 * M + 4 := ⟨m / 2 - 2, by obtain ⟨r, hr⟩ := hm; omega⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp [cfClassTilde]
  have h := hasSum_even_dim (L := M + 1) (n := i - 1) (by omega) (by omega) (-(i : ℝ)) hz hw
  rw [cfClassTilde, cfClassConst_even hm, sq_mul_sqrt' hw]
  convert h using 1
  · funext j
    rw [show (i - 1) % 2 = 1 by obtain ⟨r, hr⟩ := hi; omega,
      show 2 * j + 1 + (i - 1) - 1 = 2 * j + i - 1 by omega,
      show 2 * j + 1 + 2 * (M + 1) - 1 - (i - 1) = 2 * j + (2 * M + 4) - i - 1 by omega,
      show (2 * M + 4) / 2 - 2 = M by omega, gamma_natCast_succ]
    simp only [besselGegenbauerTerm]
    push_cast
    ring_nf
  · push_cast
    ring_nf

/-- **[DBDS11, Theorem 4.2], Case 1, `f̂`**: for even `m ≥ 4` and even `i ≤ m − 2`,
`f̂^i_m = (−1)^{m/2} (m/2 − 2)! 2^{m/2−1} ∑ⱼ (2j + m/2 − 1) (2j + i − 1)‼/(2j − i + m − 3)‼
z^{1−m/2} J_{2j+m/2−1}(z) C_{2j}^{m/2−1}(w)`. -/
theorem hasSum_cfClassHat_even_even {m i : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hi : Even i)
    (him : i ≤ m - 2) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => (-1) ^ (m / 2) * ((m / 2 - 2) ! : ℝ) * 2 ^ (m / 2 - 1) *
        (2 * j + (m : ℝ) / 2 - 1) *
        (((2 * j + i - 1)‼ : ℕ) : ℝ) / (((2 * j + m - 3 - i)‼ : ℕ) : ℝ) *
        (z ^ (1 - (m : ℝ) / 2) * besselJ (2 * j + (m : ℝ) / 2 - 1) z *
          (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (2 * j)).eval w))
      (cfClassHat m i (z * w) (z * √(1 - w ^ 2))) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 2 * M + 4 := ⟨m / 2 - 2, by obtain ⟨r, hr⟩ := hm; omega⟩
  obtain ⟨r, rfl⟩ := hi
  have h := hasSum_even_dim (L := M + 1) (n := r + r) (by omega) (by omega)
    ((-1) ^ ((2 * M + 4 + 1) / 2 + (r + r))) hz hw
  have hs : ((-1 : ℝ)) ^ ((2 * M + 4 + 1) / 2 + (r + r)) = (-1) ^ ((2 * M + 4) / 2) := by
    rw [show (2 * M + 4 + 1) / 2 + (r + r) = (2 * M + 4) / 2 + 2 * r by omega, pow_add, pow_mul]
    norm_num
  rw [cfClassHat, cfClassConst_even hm, sq_mul_sqrt' hw, hs]
  rw [hs] at h
  convert h using 1
  · funext j
    rw [show (r + r) % 2 = 0 by omega, show 2 * j + 0 + (r + r) - 1 = 2 * j + (r + r) - 1 by omega,
      show 2 * j + 0 + 2 * (M + 1) - 1 - (r + r) = 2 * j + (2 * M + 4) - 3 - (r + r) by omega,
      show (2 * M + 4) / 2 - 2 = M by omega, show (2 * M + 4) / 2 - 1 = M + 1 by omega,
      gamma_natCast_succ]
    simp only [besselGegenbauerTerm]
    push_cast
    ring_nf
  · push_cast
    ring_nf

/-- **[DBDS11, Theorem 4.2], Case 1, `g`**: for even `m ≥ 4` and even `i ≤ m − 2`,
`g^i_m = (m/2 − 1)! 2^{m/2−1} ∑ⱼ (4j + m) (2j + i − 1)‼/(2j + m − i − 1)‼
z^{−m/2} J_{2j+m/2}(z) C_{2j}^{m/2}(w)`. -/
theorem hasSum_cfClassG_even_even {m i : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hi : Even i)
    (him : i ≤ m - 2) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => ((m / 2 - 1) ! : ℝ) * 2 ^ (m / 2 - 1) * (4 * j + m) *
        (((2 * j + i - 1)‼ : ℕ) : ℝ) / (((2 * j + m - i - 1)‼ : ℕ) : ℝ) *
        (z ^ (-(m : ℝ) / 2) * besselJ (2 * j + (m : ℝ) / 2) z *
          (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval w))
      (cfClassG m i (z * w) (z * √(1 - w ^ 2))) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 2 * M + 4 := ⟨m / 2 - 2, by obtain ⟨r, hr⟩ := hm; omega⟩
  obtain ⟨r, rfl⟩ := hi
  have h := hasSum_even_dim (L := M + 2) (n := r + r) (by omega) (by omega) 1 hz hw
  rw [cfClassG, cfClassConst_even hm, sq_mul_sqrt' hw]
  convert h using 1
  · funext j
    rw [show (r + r) % 2 = 0 by omega, show 2 * j + 0 + (r + r) - 1 = 2 * j + (r + r) - 1 by omega,
      show 2 * j + 0 + 2 * (M + 2) - 1 - (r + r) = 2 * j + (2 * M + 4) - (r + r) - 1 by omega,
      show (2 * M + 4) / 2 - 1 = M + 1 by omega, gamma_natCast_succ]
    simp only [besselGegenbauerTerm]
    push_cast
    ring_nf
  · push_cast
    ring_nf

/-- **[DBDS11, Theorem 4.2], Case 2, `f̃`**: for even `m ≥ 4` and odd `i ≤ m − 3`,
`f̃^i_m = −i (m/2 − 2)! 2^{m/2−2} ∑ⱼ (4j + m − 2) (2j + i − 2)‼/(2j + m − i − 2)‼
z^{−m/2+1} J_{2j+m/2−1}(z) C_{2j}^{m/2−1}(w)`. -/
theorem hasSum_cfClassTilde_even_odd {m i : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hi : Odd i)
    (him : i ≤ m - 3) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => -(i : ℝ) * ((m / 2 - 2) ! : ℝ) * 2 ^ (m / 2 - 2) * (4 * j + m - 2) *
        (((2 * j + i - 2)‼ : ℕ) : ℝ) / (((2 * j + m - i - 2)‼ : ℕ) : ℝ) *
        (z ^ (-(m : ℝ) / 2 + 1) * besselJ (2 * j + (m : ℝ) / 2 - 1) z *
          (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (2 * j)).eval w))
      (cfClassTilde m i (z * w) (z * √(1 - w ^ 2))) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 2 * M + 4 := ⟨m / 2 - 2, by obtain ⟨r, hr⟩ := hm; omega⟩
  obtain ⟨r, rfl⟩ := hi
  have h := hasSum_even_dim (L := M + 1) (n := 2 * r + 1 - 1) (by omega) (by omega)
    (-((2 * r + 1 : ℕ) : ℝ)) hz hw
  rw [cfClassTilde, cfClassConst_even hm, sq_mul_sqrt' hw]
  convert h using 1
  · funext j
    rw [show (2 * r + 1 - 1) % 2 = 0 by omega,
      show 2 * j + 0 + (2 * r + 1 - 1) - 1 = 2 * j + (2 * r + 1) - 2 by omega,
      show 2 * j + 0 + 2 * (M + 1) - 1 - (2 * r + 1 - 1) = 2 * j + (2 * M + 4) - (2 * r + 1) - 2
        by omega,
      show (2 * M + 4) / 2 - 2 = M by omega, gamma_natCast_succ]
    simp only [besselGegenbauerTerm]
    push_cast
    ring_nf
  · push_cast
    ring_nf

/-- **[DBDS11, Theorem 4.2], Case 2, `f̂`**: for even `m ≥ 4` and odd `i ≤ m − 3`,
`f̂^i_m = (−1)^{m/2+1} (m/2 − 2)! 2^{m/2−1} ∑ⱼ (2j + m/2) (2j + i)‼/(2j + m − i − 2)‼
z^{1−m/2} J_{2j+m/2}(z) C_{2j+1}^{m/2−1}(w)`. -/
theorem hasSum_cfClassHat_even_odd {m i : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hi : Odd i)
    (him : i ≤ m - 3) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => (-1) ^ (m / 2 + 1) * ((m / 2 - 2) ! : ℝ) * 2 ^ (m / 2 - 1) *
        (2 * j + (m : ℝ) / 2) *
        (((2 * j + i)‼ : ℕ) : ℝ) / (((2 * j + m - i - 2)‼ : ℕ) : ℝ) *
        (z ^ (1 - (m : ℝ) / 2) * besselJ (2 * j + (m : ℝ) / 2) z *
          (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (2 * j + 1)).eval w))
      (cfClassHat m i (z * w) (z * √(1 - w ^ 2))) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 2 * M + 4 := ⟨m / 2 - 2, by obtain ⟨r, hr⟩ := hm; omega⟩
  obtain ⟨r, rfl⟩ := hi
  have h := hasSum_even_dim (L := M + 1) (n := 2 * r + 1) (by omega) (by omega)
    ((-1) ^ ((2 * M + 4 + 1) / 2 + (2 * r + 1))) hz hw
  have hs : ((-1 : ℝ)) ^ ((2 * M + 4 + 1) / 2 + (2 * r + 1)) = (-1) ^ ((2 * M + 4) / 2 + 1) := by
    rw [show (2 * M + 4 + 1) / 2 + (2 * r + 1) = (2 * M + 4) / 2 + 1 + 2 * r by omega, pow_add _
      ((2 * M + 4) / 2 + 1), pow_mul]
    norm_num
  rw [cfClassHat, cfClassConst_even hm, sq_mul_sqrt' hw, hs]
  rw [hs] at h
  convert h using 1
  · funext j
    rw [show (2 * r + 1) % 2 = 1 by omega,
      show 2 * j + 1 + (2 * r + 1) - 1 = 2 * j + (2 * r + 1) by omega,
      show 2 * j + 1 + 2 * (M + 1) - 1 - (2 * r + 1) = 2 * j + (2 * M + 4) - (2 * r + 1) - 2
        by omega,
      show (2 * M + 4) / 2 - 2 = M by omega, show (2 * M + 4) / 2 - 1 = M + 1 by omega,
      gamma_natCast_succ]
    simp only [besselGegenbauerTerm]
    push_cast
    ring_nf
  · push_cast
    ring_nf

/-- **[DBDS11, Theorem 4.2], Case 2, `g`**: for even `m ≥ 4` and odd `i ≤ m − 3`,
`g^i_m = (m/2 − 1)! 2^{m/2−1} ∑ⱼ (4j + m + 2) (2j + i)‼/(2j + m − i)‼
z^{−m/2} J_{2j+m/2+1}(z) C_{2j+1}^{m/2}(w)`. -/
theorem hasSum_cfClassG_even_odd {m i : ℕ} (hm : Even m) (hm4 : 4 ≤ m) (hi : Odd i)
    (him : i ≤ m - 3) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => ((m / 2 - 1) ! : ℝ) * 2 ^ (m / 2 - 1) * (4 * j + m + 2) *
        (((2 * j + i)‼ : ℕ) : ℝ) / (((2 * j + m - i)‼ : ℕ) : ℝ) *
        (z ^ (-(m : ℝ) / 2) * besselJ (2 * j + (m : ℝ) / 2 + 1) z *
          (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j + 1)).eval w))
      (cfClassG m i (z * w) (z * √(1 - w ^ 2))) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 2 * M + 4 := ⟨m / 2 - 2, by obtain ⟨r, hr⟩ := hm; omega⟩
  obtain ⟨r, rfl⟩ := hi
  have h := hasSum_even_dim (L := M + 2) (n := 2 * r + 1) (by omega) (by omega) 1 hz hw
  rw [cfClassG, cfClassConst_even hm, sq_mul_sqrt' hw]
  convert h using 1
  · funext j
    rw [show (2 * r + 1) % 2 = 1 by omega,
      show 2 * j + 1 + (2 * r + 1) - 1 = 2 * j + (2 * r + 1) by omega,
      show 2 * j + 1 + 2 * (M + 2) - 1 - (2 * r + 1) = 2 * j + (2 * M + 4) - (2 * r + 1) by omega,
      show (2 * M + 4) / 2 - 1 = M + 1 by omega, gamma_natCast_succ]
    simp only [besselGegenbauerTerm]
    push_cast
    ring_nf
  · push_cast
    ring_nf

/-! ## `m = 2` -/

/-- **[DBDS11, Theorem 4.2] at `m = 2`, `g`**: `g^0_2 = ∑ⱼ (4j + 2) (2j − 1)‼/(2j + 1)‼
z^{−1} J_{2j+1}(z) C_{2j}^1(w)`, the printed formula at `m = 2`. -/
theorem hasSum_cfClassG_two {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => ((2 / 2 - 1) ! : ℝ) * 2 ^ (2 / 2 - 1) * (4 * j + 2) *
        (((2 * j + 0 - 1)‼ : ℕ) : ℝ) / (((2 * j + 2 - 0 - 1)‼ : ℕ) : ℝ) *
        (z ^ (-(2 : ℝ) / 2) * besselJ (2 * j + (2 : ℝ) / 2) z *
          (gegenbauerPolynomial ((2 : ℝ) / 2) (2 * j)).eval w))
      (cfClassG 2 0 (z * w) (z * √(1 - w ^ 2))) := by
  have h := hasSum_even_dim (L := 1) (n := 0) le_rfl (by omega) 1 hz hw
  rw [cfClassG, cfClassConst_even even_two, sq_mul_sqrt' hw]
  convert h using 1
  · funext j
    simp only [besselGegenbauerTerm]
    norm_num
    ring_nf
    simp
  · norm_num

/-- **[DBDS11, Theorem 4.2] at `m = 2`, `f̂`**: the printed constant `(m/2 − 2)!` is `(−1)!` at
`m = 2`; read through `Γ(λ)(k + λ) C_k^λ → C_k^1 − C_{k−2}^1` (`= 2T_k`, `k ≥ 1`; `= 1`, `k = 0`),
`f̂^0_2 = −√(π/2) J̃_{−1/2}(t) = −∑_{k even} J_k(z) (C_k^1(w) − C_{k−2}^1(w))`. -/
theorem hasSum_cfClassHat_two {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ => if Even k then -(besselJ k z * ((gegenbauerPolynomial 1 k).eval w -
        if 2 ≤ k then (gegenbauerPolynomial 1 (k - 2)).eval w else 0)) else 0)
      (cfClassHat 2 0 (z * w) (z * √(1 - w ^ 2))) := by
  have h := (hasSum_besselRatio_neg_half hz hw).mul_left (-√(π / 2))
  rw [cfClassHat, cfClassConst_even even_two, sq_mul_sqrt' hw]
  have hπ : √(π / 2) * √(2 / π) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]; field_simp; simp
  convert h using 1
  · funext k
    by_cases hk : Even k
    · simp only [hk, ↓reduceIte]
      linear_combination (besselJ k z * ((gegenbauerPolynomial 1 k).eval w -
        if 2 ≤ k then (gegenbauerPolynomial 1 (k - 2)).eval w else 0)) * hπ
    · simp [hk]
  · simp [besselRatioProfile]
    ring_nf
    simp

/-! ## Theorem 5.3: odd `m ≥ 3` -/

/-- **[DBDS11, Theorem 5.3], Case 1, `f̃`**: for odd `m ≥ 3` and even `i ≤ m − 3`,
`f̃^i_m = −i 2^{m/2−2} Γ(m/2 − 1) ∑ⱼ (4j + m) (2j + i − 1)‼/(2j + m − i − 1)‼
z^{−m/2+1} J_{2j+m/2}(z) C_{2j+1}^{m/2−1}(w)`. -/
theorem hasSum_cfClassTilde_odd_even {m i : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (hi : Even i)
    (him : i ≤ m - 3) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => -(i : ℝ) * 2 ^ ((m : ℝ) / 2 - 2) * Gamma ((m : ℝ) / 2 - 1) * (4 * j + m) *
        (((2 * j + i - 1)‼ : ℕ) : ℝ) / (((2 * j + m - i - 1)‼ : ℕ) : ℝ) *
        (z ^ (-(m : ℝ) / 2 + 1) * besselJ (2 * j + (m : ℝ) / 2) z *
          (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (2 * j + 1)).eval w))
      (cfClassTilde m i (z * w) (z * √(1 - w ^ 2))) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 2 * M + 3 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hm; omega⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp [cfClassTilde]
  have h := hasSum_odd_dim (L := M) (n := i - 1) (by omega) (-(i : ℝ)) hz hw
  rw [cfClassTilde, cfClassConst_odd hm, sq_mul_sqrt' hw]
  convert h using 1
  · funext j
    rw [show (i - 1) % 2 = 1 by obtain ⟨r, hr⟩ := hi; omega,
      show 2 * j + 1 + (i - 1) - 1 = 2 * j + i - 1 by omega,
      show 2 * j + 1 + 2 * M - (i - 1) = 2 * j + (2 * M + 3) - i - 1 by omega,
      two_rpow_odd_sub_two, two_rpow_nat_add_half]
    simp only [besselGegenbauerTerm]
    push_cast
    ring_nf
  · push_cast
    ring_nf

/-- **[DBDS11, Theorem 5.3], Case 1, `f̂`**: for odd `m ≥ 3` and even `i ≤ m − 3`,
`f̂^i_m = (−1)^{(m+1)/2} 2^{m/2−1} Γ(m/2 − 1) ∑ⱼ (2j + m/2 − 1) (2j + i − 1)‼/(2j − i + m − 3)‼
z^{1−m/2} J_{2j+m/2−1}(z) C_{2j}^{m/2−1}(w)`. -/
theorem hasSum_cfClassHat_odd_even {m i : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (hi : Even i)
    (him : i ≤ m - 3) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => (-1) ^ ((m + 1) / 2) * 2 ^ ((m : ℝ) / 2 - 1) * Gamma ((m : ℝ) / 2 - 1) *
        (2 * j + (m : ℝ) / 2 - 1) *
        (((2 * j + i - 1)‼ : ℕ) : ℝ) / (((2 * j + m - 3 - i)‼ : ℕ) : ℝ) *
        (z ^ (1 - (m : ℝ) / 2) * besselJ (2 * j + (m : ℝ) / 2 - 1) z *
          (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (2 * j)).eval w))
      (cfClassHat m i (z * w) (z * √(1 - w ^ 2))) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 2 * M + 3 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hm; omega⟩
  obtain ⟨r, rfl⟩ := hi
  have h := hasSum_odd_dim (L := M) (n := r + r) (by omega)
    ((-1) ^ ((2 * M + 3 + 1) / 2 + (r + r))) hz hw
  have hs : ((-1 : ℝ)) ^ ((2 * M + 3 + 1) / 2 + (r + r)) = (-1) ^ ((2 * M + 3 + 1) / 2) := by
    rw [pow_add, show r + r = 2 * r by ring, pow_mul]
    norm_num
  rw [cfClassHat, cfClassConst_odd hm, sq_mul_sqrt' hw, hs]
  rw [hs] at h
  convert h using 1
  · funext j
    rw [show (r + r) % 2 = 0 by omega, show 2 * j + 0 + (r + r) - 1 = 2 * j + (r + r) - 1 by omega,
      show 2 * j + 0 + 2 * M - (r + r) = 2 * j + (2 * M + 3) - 3 - (r + r) by omega,
      two_rpow_odd_sub_one, two_rpow_nat_add_half]
    simp only [besselGegenbauerTerm]
    push_cast
    ring_nf
  · push_cast
    ring_nf

/-- **[DBDS11, Theorem 5.3], Case 1, `g`**: for odd `m ≥ 3` and even `i ≤ m − 3`,
`g^i_m = 2^{m/2−1} Γ(m/2) ∑ⱼ (4j + m) (2j + i − 1)‼/(2j + m − i − 1)‼
z^{−m/2} J_{2j+m/2}(z) C_{2j}^{m/2}(w)`. -/
theorem hasSum_cfClassG_odd_even {m i : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (hi : Even i)
    (him : i ≤ m - 3) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => 2 ^ ((m : ℝ) / 2 - 1) * Gamma ((m : ℝ) / 2) * (4 * j + m) *
        (((2 * j + i - 1)‼ : ℕ) : ℝ) / (((2 * j + m - i - 1)‼ : ℕ) : ℝ) *
        (z ^ (-(m : ℝ) / 2) * besselJ (2 * j + (m : ℝ) / 2) z *
          (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval w))
      (cfClassG m i (z * w) (z * √(1 - w ^ 2))) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 2 * M + 3 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hm; omega⟩
  obtain ⟨r, rfl⟩ := hi
  have h := hasSum_odd_dim (L := M + 1) (n := r + r) (by omega) 1 hz hw
  rw [cfClassG, cfClassConst_odd hm, sq_mul_sqrt' hw]
  convert h using 1
  · funext j
    rw [show (r + r) % 2 = 0 by omega, show 2 * j + 0 + (r + r) - 1 = 2 * j + (r + r) - 1 by omega,
      show 2 * j + 0 + 2 * (M + 1) - (r + r) = 2 * j + (2 * M + 3) - (r + r) - 1 by omega,
      two_rpow_odd_sub_one, two_rpow_nat_add_half]
    simp only [besselGegenbauerTerm]
    push_cast
    ring_nf
  · push_cast
    ring_nf

/-- **[DBDS11, Theorem 5.3], Case 2, `f̃`**: for odd `m ≥ 3` and odd `i ≤ m − 2`,
`f̃^i_m = −i 2^{m/2−2} Γ(m/2 − 1) ∑ⱼ (4j + m − 2) (2j + i − 2)‼/(2j + m − i − 2)‼
z^{−m/2+1} J_{2j+m/2−1}(z) C_{2j}^{m/2−1}(w)`. -/
theorem hasSum_cfClassTilde_odd_odd {m i : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (hi : Odd i)
    (him : i ≤ m - 2) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => -(i : ℝ) * 2 ^ ((m : ℝ) / 2 - 2) * Gamma ((m : ℝ) / 2 - 1) *
        (4 * j + m - 2) *
        (((2 * j + i - 2)‼ : ℕ) : ℝ) / (((2 * j + m - i - 2)‼ : ℕ) : ℝ) *
        (z ^ (-(m : ℝ) / 2 + 1) * besselJ (2 * j + (m : ℝ) / 2 - 1) z *
          (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (2 * j)).eval w))
      (cfClassTilde m i (z * w) (z * √(1 - w ^ 2))) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 2 * M + 3 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hm; omega⟩
  obtain ⟨r, rfl⟩ := hi
  have h := hasSum_odd_dim (L := M) (n := 2 * r + 1 - 1) (by omega)
    (-((2 * r + 1 : ℕ) : ℝ)) hz hw
  rw [cfClassTilde, cfClassConst_odd hm, sq_mul_sqrt' hw]
  convert h using 1
  · funext j
    rw [show (2 * r + 1 - 1) % 2 = 0 by omega,
      show 2 * j + 0 + (2 * r + 1 - 1) - 1 = 2 * j + (2 * r + 1) - 2 by omega,
      show 2 * j + 0 + 2 * M - (2 * r + 1 - 1) = 2 * j + (2 * M + 3) - (2 * r + 1) - 2 by omega,
      two_rpow_odd_sub_two, two_rpow_nat_add_half]
    simp only [besselGegenbauerTerm]
    push_cast
    ring_nf
  · push_cast
    ring_nf

/-- **[DBDS11, Theorem 5.3], Case 2, `f̂`**: for odd `m ≥ 3` and odd `i ≤ m − 2`,
`f̂^i_m = −(−1)^{(m+1)/2} 2^{m/2−1} Γ(m/2 − 1) ∑ⱼ (2j + m/2) (2j + i)‼/(2j + m − i − 2)‼
z^{1−m/2} J_{2j+m/2}(z) C_{2j+1}^{m/2−1}(w)`. -/
theorem hasSum_cfClassHat_odd_odd {m i : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (hi : Odd i)
    (him : i ≤ m - 2) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => -(-1) ^ ((m + 1) / 2) * 2 ^ ((m : ℝ) / 2 - 1) *
        Gamma ((m : ℝ) / 2 - 1) * (2 * j + (m : ℝ) / 2) *
        (((2 * j + i)‼ : ℕ) : ℝ) / (((2 * j + m - i - 2)‼ : ℕ) : ℝ) *
        (z ^ (1 - (m : ℝ) / 2) * besselJ (2 * j + (m : ℝ) / 2) z *
          (gegenbauerPolynomial ((m : ℝ) / 2 - 1) (2 * j + 1)).eval w))
      (cfClassHat m i (z * w) (z * √(1 - w ^ 2))) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 2 * M + 3 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hm; omega⟩
  obtain ⟨r, rfl⟩ := hi
  have h := hasSum_odd_dim (L := M) (n := 2 * r + 1) (by omega)
    ((-1) ^ ((2 * M + 3 + 1) / 2 + (2 * r + 1))) hz hw
  have hs : ((-1 : ℝ)) ^ ((2 * M + 3 + 1) / 2 + (2 * r + 1)) = -(-1) ^ ((2 * M + 3 + 1) / 2) := by
    rw [pow_add, pow_succ, pow_mul]
    norm_num
  rw [cfClassHat, cfClassConst_odd hm, sq_mul_sqrt' hw, hs]
  rw [hs] at h
  convert h using 1
  · funext j
    rw [show (2 * r + 1) % 2 = 1 by omega,
      show 2 * j + 1 + (2 * r + 1) - 1 = 2 * j + (2 * r + 1) by omega,
      show 2 * j + 1 + 2 * M - (2 * r + 1) = 2 * j + (2 * M + 3) - (2 * r + 1) - 2 by omega,
      two_rpow_odd_sub_one, two_rpow_nat_add_half]
    simp only [besselGegenbauerTerm]
    push_cast
    ring_nf
  · push_cast
    ring_nf

/-- **[DBDS11, Theorem 5.3], Case 2, `g`**: for odd `m ≥ 3` and odd `i ≤ m − 2`,
`g^i_m = 2^{m/2−1} Γ(m/2) ∑ⱼ (4j + m + 2) (2j + i)‼/(2j + m − i)‼
z^{−m/2} J_{2j+m/2+1}(z) C_{2j+1}^{m/2}(w)`. -/
theorem hasSum_cfClassG_odd_odd {m i : ℕ} (hm : Odd m) (hm3 : 3 ≤ m) (hi : Odd i)
    (him : i ≤ m - 2) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => 2 ^ ((m : ℝ) / 2 - 1) * Gamma ((m : ℝ) / 2) * (4 * j + m + 2) *
        (((2 * j + i)‼ : ℕ) : ℝ) / (((2 * j + m - i)‼ : ℕ) : ℝ) *
        (z ^ (-(m : ℝ) / 2) * besselJ (2 * j + (m : ℝ) / 2 + 1) z *
          (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j + 1)).eval w))
      (cfClassG m i (z * w) (z * √(1 - w ^ 2))) := by
  obtain ⟨M, rfl⟩ : ∃ M, m = 2 * M + 3 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hm; omega⟩
  obtain ⟨r, rfl⟩ := hi
  have h := hasSum_odd_dim (L := M + 1) (n := 2 * r + 1) (by omega) 1 hz hw
  rw [cfClassG, cfClassConst_odd hm, sq_mul_sqrt' hw]
  convert h using 1
  · funext j
    rw [show (2 * r + 1) % 2 = 1 by omega,
      show 2 * j + 1 + (2 * r + 1) - 1 = 2 * j + (2 * r + 1) by omega,
      show 2 * j + 1 + 2 * (M + 1) - (2 * r + 1) = 2 * j + (2 * M + 3) - (2 * r + 1) by omega,
      two_rpow_odd_sub_one, two_rpow_nat_add_half]
    simp only [besselGegenbauerTerm]
    push_cast
    ring_nf
  · push_cast
    ring_nf

end ClassicalAnalysis
