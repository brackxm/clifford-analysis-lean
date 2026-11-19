/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.PSeries

/-!
# The potential of the uniformly charged ball as a sine series

[BDH, 3.2]: the potential vanishing on the unit sphere of the radial field `g = r e_r` is
`V = (1 − r²)/2`, and its eigenfunction expansion is

`V = (6/π²) ∑_{k≥1} ((−1)^{k+1}/k²) sin(kπr)/(kπr)`,   `0 < r ≤ 1`

(`hasSum_ballPotential`): with `sin(kπr)(−1)^{k+1} = −sin(2πk(r+1)/2)`, it is the Fourier series of
the Bernoulli polynomial `B₃` (`hasSum_one_div_nat_pow_mul_sin`), `B₃((1+r)/2) = r(r² − 1)/8`.

The paper's own statements: `Literature/BrackxEtAl1987GeneralizedInverses.lean`.
-/

@[expose] public section

noncomputable section

open Real

namespace ClassicalAnalysis

/-- `∑_{k≥1} (−1)^{k+1} sin(kπr)/k³ = π³ r (1 − r²)/12`, `−1 ≤ r ≤ 1`. -/
theorem hasSum_neg_one_pow_mul_sin_div_cube {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ (k + 1) * sin (k * π * r) / (k : ℝ) ^ 3)
      (π ^ 3 * r * (1 - r ^ 2) / 12) := by
  have hx : (r + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h := (hasSum_one_div_nat_pow_mul_sin (k := 1) one_ne_zero hx).neg
  have hB : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 3)).eval ((r + 1) / 2) =
      r * (r ^ 2 - 1) / 8 := by
    simp [Polynomial.bernoulli, Finset.sum_range_succ,
      bernoulli, bernoulli'_one, bernoulli'_two, bernoulli'_three, Nat.choose]
    ring
  rw [hB] at h
  convert h using 1
  · funext k
    have hs : sin (2 * π * k * ((r + 1) / 2)) = (-1 : ℝ) ^ k * sin (k * π * r) := by
      rw [show 2 * π * k * ((r + 1) / 2) = k * π * r + k * π by ring, sin_add_nat_mul_pi]
    rw [hs]
    ring
  · norm_num [Nat.factorial]
    ring

/-- **[BDH, 3.2]**: `(1 − r²)/2 = (6/π²) ∑_{k≥1} ((−1)^{k+1}/k²) sin(kπr)/(kπr)`, `0 < r ≤ 1`. -/
theorem hasSum_ballPotential {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    HasSum (fun k : ℕ => 6 / π ^ 2 * ((-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ 2) *
      (sin (k * π * r) / (k * π * r))) ((1 - r ^ 2) / 2) := by
  have h := (hasSum_neg_one_pow_mul_sin_div_cube ⟨by linarith, hr1⟩).mul_left (6 / (π ^ 3 * r))
  have hπ : π ≠ 0 := pi_ne_zero
  convert h using 1
  · funext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
    field_simp
  · field_simp
    ring

/-- **[BDH, 3.2]**: the series converges uniformly in `]0, 1]`. -/
theorem tendstoUniformlyOn_ballPotential :
    TendstoUniformlyOn (fun N r => ∑ k ∈ Finset.range N, 6 / π ^ 2 *
      ((-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ 2) * (sin (k * π * r) / (k * π * r)))
      (fun r => (1 - r ^ 2) / 2) Filter.atTop (Set.Ioc 0 1) := by
  have hbound : ∀ (k : ℕ) (r : ℝ), r ∈ Set.Ioc (0 : ℝ) 1 →
      ‖6 / π ^ 2 * ((-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ 2) * (sin (k * π * r) / (k * π * r))‖ ≤
        6 / π ^ 2 * (1 / (k : ℝ) ^ 2) := by
    intro k r _
    have hs : |sin (k * π * r) / (k * π * r)| ≤ 1 := by
      rcases eq_or_ne (k * π * r) 0 with h0 | h0
      · rw [h0]; simp
      rw [abs_div]
      exact div_le_one_of_le₀ (abs_sin_le_abs) (abs_nonneg _)
    have h1 : |6 / π ^ 2 * ((-1 : ℝ) ^ (k + 1) / (k : ℝ) ^ 2)| = 6 / π ^ 2 * (1 / (k : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6 / π ^ 2), abs_div, abs_pow, abs_neg,
        abs_one, one_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)]
    rw [Real.norm_eq_abs, abs_mul, h1]
    calc 6 / π ^ 2 * (1 / (k : ℝ) ^ 2) * |sin (k * π * r) / (k * π * r)|
        ≤ 6 / π ^ 2 * (1 / (k : ℝ) ^ 2) * 1 := by gcongr
      _ = 6 / π ^ 2 * (1 / (k : ℝ) ^ 2) := mul_one _
  have hsum : Summable fun k : ℕ => 6 / π ^ 2 * (1 / (k : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
  refine (tendstoUniformlyOn_tsum_nat hsum hbound).congr_right fun r hr => ?_
  exact (hasSum_ballPotential hr.1 hr.2).tsum_eq

end ClassicalAnalysis
