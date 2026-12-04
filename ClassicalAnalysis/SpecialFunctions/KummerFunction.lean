/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.PochhammerVandermonde

/-!
# Kummer's confluent hypergeometric function

Clifford-free.  For real `a`, `b` with `(b)_n ≠ 0` for all `n` (e.g. `b > 0`) and real `z`,

`₁F₁(a; b; z) = ∑_n (a)_n/((b)_n n!) zⁿ`  (`kummerM`),

an entire function of `z` (`hasSum_kummerM`, absolutely by the ratio test:
`summable_norm_kummerM`), with **Kummer's transformation**
`e^{−z} ₁F₁(a; b; z) = ₁F₁(b − a; b; −z)` (`exp_neg_mul_kummerM`), by the Cauchy product of the two
series and the Chu–Vandermonde identity
`∑_{i ≤ n} C(n, i) (−1)^i (a)_i (b + i)_{n−i} = (b − a)_n`
(`sum_antidiagonal_choose_mul_ascPochhammer`, `PochhammerVandermonde.lean`).

[BDeSS10b, §4.3, pp. 9–10] writes the cylindrical Fourier spectrum of the Clifford–Hermite
functions through `₁F₁`.  See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Finset Polynomial
open scoped Nat

namespace ClassicalAnalysis

/-- **Kummer's function** `₁F₁(a; b; z) = ∑_n (a)_n/((b)_n n!) zⁿ`. -/
def kummerM (a b z : ℝ) : ℝ :=
  ∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * z ^ n

/-- The ratio of consecutive terms of the series of `₁F₁(a; b; z)`. -/
theorem kummerM_term_succ (a : ℝ) {b : ℝ} (hb : 0 < b) (z : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n + 1)).eval a / ((ascPochhammer ℝ (n + 1)).eval b * ((n + 1) ! : ℝ)) *
        z ^ (n + 1) =
      (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * z ^ n *
        ((a + n) * z / ((b + n) * (n + 1))) := by
  have h1 := (ascPochhammer_pos n b hb).ne'
  have h2 : b + n ≠ 0 := by positivity
  have h3 : (n ! : ℝ) ≠ 0 := by positivity
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The series of `₁F₁(a; b; z)` converges absolutely for `b > 0`. -/
theorem summable_norm_kummerM (a : ℝ) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    Summable (fun n : ℕ => ‖(ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b *
      (n ! : ℝ)) * z ^ n‖) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  refine Filter.eventually_atTop.mpr ⟨⌈|a| + 4 * |z|⌉₊, fun n hn => ?_⟩
  have hn' : |a| + 4 * |z| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [norm_norm, norm_norm, kummerM_term_succ a hb z n, norm_mul, mul_comm (1 / 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hz := abs_nonneg z
  have ha : |a + n| ≤ 2 * n := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le a, le_abs_self a]
  have hpos : 0 < (b + n) * (n + 1) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hpos, div_le_iff₀ hpos]
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have e1 : |a + n| * |z| ≤ 2 * n * |z| := mul_le_mul_of_nonneg_right ha hz
  have e2 : 0 ≤ (n : ℝ) * (n + 1 - 4 * |z|) := mul_nonneg hn0 (by linarith [abs_nonneg a])
  have e3 : 0 ≤ b * ((n : ℝ) + 1) := by positivity
  nlinarith

/-- The series of `₁F₁(a; b; z)` converges absolutely for `b > 0`. -/
theorem hasSum_kummerM (a : ℝ) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) *
      z ^ n) (kummerM a b z) :=
  (summable_norm_kummerM a hb z).of_norm.hasSum

/-- **Kummer's transformation** `e^{−z} ₁F₁(a; b; z) = ₁F₁(b − a; b; −z)`, `b > 0`. -/
theorem exp_neg_mul_kummerM (a : ℝ) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    Real.exp (-z) * kummerM a b z = kummerM (b - a) b (-z) := by
  have hexp : Real.exp (-z) = ∑' n : ℕ, (-z) ^ n / (n ! : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsum : Summable (fun n : ℕ => ‖(-z) ^ n / (n ! : ℝ)‖) := by
    simpa [norm_div, norm_pow] using Real.summable_pow_div_factorial |z|
  rw [hexp, kummerM, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum
    (summable_norm_kummerM a hb z), kummerM]
  refine tsum_congr fun n => ?_
  rw [← Finset.Nat.sum_antidiagonal_swap, ← sum_antidiagonal_choose_mul_ascPochhammer n a b,
    sum_div, sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  obtain ⟨i, j⟩ := ij
  rw [mem_antidiagonal] at hij
  subst hij
  have hP : (ascPochhammer ℝ (i + j)).eval b =
      (ascPochhammer ℝ i).eval b * (ascPochhammer ℝ j).eval (b + i) :=
    ascPochhammer_eval_add b i j
  have hF : (((i + j).choose i : ℕ) : ℝ) * (i ! : ℝ) * (j ! : ℝ) = ((i + j) ! : ℝ) := by
    have := Nat.add_choose_mul_factorial_mul_factorial i j
    rw [← Nat.choose_symm_add] at this
    exact_mod_cast this
  have hbi := (ascPochhammer_pos i b hb).ne'
  have hbj := (ascPochhammer_pos j (b + i) (by positivity)).ne'
  have hi : (i ! : ℝ) ≠ 0 := by positivity
  have hj : (j ! : ℝ) ≠ 0 := by positivity
  simp only [Prod.swap_prod_mk]
  rw [hP, ← hF, neg_pow z (i + j), neg_pow z j, pow_add, pow_add]
  have hc : (((i + j).choose i : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right i j)).ne'
  have hsq : ∀ m : ℕ, (-1 : ℝ) ^ m * (-1) ^ m = 1 := fun m => by
    rw [← mul_pow]; norm_num
  field_simp
  linear_combination (-(z ^ j * z ^ i * (ascPochhammer ℝ i).eval a)) * hsq i

/-- Kummer's transformation at `z = y²/2`: `₁F₁(a; b; y²/2) e^{−y²/2} = ₁F₁(b − a; b; −y²/2)`. -/
theorem kummerM_mul_exp_neg_half (a : ℝ) {b : ℝ} (hb : 0 < b) (y : ℝ) :
    kummerM a b (y ^ 2 / 2) * Real.exp (-y ^ 2 / 2) = kummerM (b - a) b (-y ^ 2 / 2) := by
  rw [mul_comm, show -y ^ 2 / 2 = -(y ^ 2 / 2) by ring, exp_neg_mul_kummerM a hb]

end ClassicalAnalysis
