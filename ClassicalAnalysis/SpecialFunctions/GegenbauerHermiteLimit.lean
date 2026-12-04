/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.RadialHermiteGegenbauer
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Polynomial

/-!
# The Clifford–Hermite polynomials as limits of Clifford–Gegenbauer polynomials

[DSS92, III.1.2.4, Theorem 1, p. 309]: `(−1/√(2α))^s C^α_s(P_k)(x/√(2α)) → H_s(P_k)(x)` as
`α → ∞`, the ball weight `(1 − |x|²/(2α))^α` tending to the Gaussian `e^{−|x|²/2}`. By the dimension
shifts `C^α_s(M) = g_α(x) M` and `H_s(M) = h(x) M` (`cliffordGegenbauer_eq_aeval_gegenbauerRadial`,
`cliffordHermite_eq_aeval_hermiteRadial`, real polynomials in `N = n + 2k`), the statement is
about `g_α` and `h`, and is proved on their closed-form coefficients: `ρ(2α + a, j)/(2α)ʲ → 1`.

## Main results

* `tendsto_gegenbauerEvenCoeff_div`, `tendsto_gegenbauerOddCoeff_div` — the coefficients,
  `e_{α,N}(p, i)/(2α)^{p+i} → c_N(p, i)` and `o_{α,N}(p, i)/(2α)^{p+i+1} → −c_{N+2}(p, i)`.
* `tendsto_gegenbauerRadial_eval` — **the limit**: `(−1/√(2α))^s g_α(t/√(2α)) → h(t)`.
* `tendsto_gegenbauerRadial_one_eval_one_atTop` — **the printed statement is wrong**: it has the
  argument `x` where its own derivation (1.29) rescales to `x/√(2α)`, and without the rescaling
  the expression diverges already at `s = 1`.

## What is not here

The source's route (Rodrigues' formula and `(1 + x²/(2α))^{α+n} → e^{x²/2}` uniformly on compacta)
is not followed; convergence is pointwise in `t`, which for polynomials of bounded degree is
coefficientwise.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace ClassicalAnalysis

/-- `ρ(2α + a, j) / (2α)ʲ → 1` as `α → ∞`. -/
theorem tendsto_gegenbauerRise_div (a : ℝ) (j : ℕ) :
    Tendsto (fun α : ℝ => gegenbauerRise (2 * α + a) j / (2 * α) ^ j) atTop (𝓝 1) := by
  have hinv : Tendsto (fun α : ℝ => (2 * α)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop two_pos)
  have hprod : Tendsto (fun α : ℝ => ∏ l ∈ range j, (1 + (a + 2 * l) * (2 * α)⁻¹)) atTop
      (𝓝 (∏ _l ∈ range j, (1 : ℝ))) :=
    tendsto_finsetProd _ fun l _ => by
      simpa using tendsto_const_nhds.add (hinv.const_mul (a + 2 * l))
  rw [prod_const_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with α hα
  rw [gegenbauerRise, show (2 * α) ^ j = ∏ _l ∈ range j, (2 * α) by simp, ← prod_div_distrib]
  refine prod_congr rfl fun l _ => ?_
  field_simp
  ring

/-- The even coefficients: `e_{α,N}(p, i) / (2α)^{p+i} → c_N(p, i)`. -/
theorem tendsto_gegenbauerEvenCoeff_div (N p i : ℕ) :
    Tendsto (fun α : ℝ => gegenbauerEvenCoeff α N p i / (2 * α) ^ (p + i)) atTop
      (𝓝 (hermiteCoeff N 0 p i)) := by
  have h1 := tendsto_gegenbauerRise_div (2 * p + 2) p
  have h2 := tendsto_gegenbauerRise_div (2 * p + N) i
  have h := (h1.mul_const (hermiteCoeff N 0 p i)).mul h2
  rw [one_mul, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with α hα
  rw [gegenbauerEvenCoeff, pow_add, show 2 * α + 2 * (p : ℝ) + 2 = 2 * α + (2 * p + 2) by ring,
    show 2 * α + 2 * (p : ℝ) + N = 2 * α + (2 * p + N) by ring]
  field_simp

/-- The odd coefficients: `o_{α,N}(p, i) / (2α)^{p+i+1} → −c_{N+2}(p, i)`. -/
theorem tendsto_gegenbauerOddCoeff_div (N p i : ℕ) :
    Tendsto (fun α : ℝ => gegenbauerOddCoeff α N p i / (2 * α) ^ (p + i + 1)) atTop
      (𝓝 (-hermiteCoeff N 1 p i)) := by
  have h1 := tendsto_gegenbauerRise_div (2 * p + 2) (p + 1)
  have h2 := tendsto_gegenbauerRise_div (2 * p + N + 2) i
  have h := ((h1.mul_const (hermiteCoeff N 1 p i)).mul h2).neg
  rw [one_mul, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with α hα
  rw [gegenbauerOddCoeff, show p + i + 1 = (p + 1) + i by ring, pow_add,
    show 2 * α + 2 * (p : ℝ) + 2 = 2 * α + (2 * p + 2) by ring,
    show 2 * α + 2 * (p : ℝ) + N + 2 = 2 * α + (2 * p + N + 2) by ring]
  field_simp
  ring

/-- **The Clifford–Hermite polynomials are limits of the Clifford–Gegenbauer polynomials**
[DSS92, III.1.2.4, Theorem 1, p. 309], in their radial form: with `C^α_s(M) = g_α(x) M` and
`H_s(M) = h(x) M` (`cliffordGegenbauer_eq_aeval_gegenbauerRadial`,
`cliffordHermite_eq_aeval_hermiteRadial`, `N = n + 2k`),
`(−1/√(2α))^s g_α(t/√(2α)) → h(t)` as `α → ∞`, for every real `t`. -/
theorem tendsto_gegenbauerRadial_eval (N s : ℕ) (t : ℝ) :
    Tendsto (fun α : ℝ => (-1 / √(2 * α)) ^ s *
        (gegenbauerRadial α N s).eval (t / √(2 * α))) atTop
      (𝓝 ((hermiteRadial N s).eval t)) := by
  obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' s
  · simp only [gegenbauerRadial, hermiteRadial, show 2 * p / 2 = p by omega,
      show 2 * p % 2 = 0 by omega, ↓reduceIte, add_zero, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_sum]
    refine tendsto_finsetSum _ fun i _ => ?_
    refine ((tendsto_gegenbauerEvenCoeff_div N p i).mul_const (t ^ (2 * i))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with α hα
    have hr : √(2 * α) ^ 2 = 2 * α := Real.sq_sqrt (by positivity)
    have hr0 : √(2 * α) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    set r := √(2 * α)
    rw [← hr, neg_div, Even.neg_pow ⟨p, by ring⟩, div_pow, div_pow, one_pow]
    field_simp
    ring
  · simp only [gegenbauerRadial, hermiteRadial, show (2 * p + 1) / 2 = p by omega,
      show (2 * p + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_sum]
    refine tendsto_finsetSum _ fun i _ => ?_
    have h := ((tendsto_gegenbauerOddCoeff_div N p i).mul_const (-t ^ (2 * i + 1)))
    rw [neg_mul_neg] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with α hα
    have hr : √(2 * α) ^ 2 = 2 * α := Real.sq_sqrt (by positivity)
    have hr0 : √(2 * α) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    set r := √(2 * α)
    rw [← hr, neg_div, Odd.neg_pow ⟨p, rfl⟩, div_pow, div_pow, one_pow]
    field_simp
    ring

/-- **The printed statement diverges**: [DSS92, III.1.2.4, Theorem 1, p. 309] prints the argument
`x` where its derivation (1.29) rescales to `x/√(2α)`; unrescaled, already at `s = 1`, `t = 1`,
`(−1/√(2α)) g_α(1) = (2α + 2)/√(2α) → ∞`. -/
theorem tendsto_gegenbauerRadial_one_eval_one_atTop (N : ℕ) :
    Tendsto (fun α : ℝ => (-1 / √(2 * α)) * (gegenbauerRadial α N 1).eval 1) atTop atTop := by
  have hsqrt : Tendsto (fun α : ℝ => √(2 * α)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop two_pos)
  refine tendsto_atTop_mono' atTop ?_ hsqrt
  filter_upwards [eventually_gt_atTop 0] with α hα
  have hr : √(2 * α) ^ 2 = 2 * α := Real.sq_sqrt (by positivity)
  have hr0 : 0 < √(2 * α) := Real.sqrt_pos.2 (by positivity)
  simp only [gegenbauerRadial, show 1 / 2 = 0 by rfl, show 1 % 2 = 1 by rfl, one_ne_zero,
    ↓reduceIte, zero_add, range_one, sum_singleton, mul_zero, pow_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_one, gegenbauerOddCoeff, gegenbauerRise_zero,
    hermiteCoeff_self]
  simp only [gegenbauerRise, range_one, prod_singleton, Nat.cast_zero, mul_zero, add_zero]
  rw [show -1 / √(2 * α) * -(2 * α + 2) = (2 * α + 2) / √(2 * α) by ring, le_div_iff₀ hr0, ← sq,
    hr]
  linarith

/-- **The printed limit fails** [DSS92, III.1.2.4, Theorem 1, p. 309]: with the argument unrescaled,
at `s = 1`, `t = 1`, `(−1/√(2α))¹ g_α(1)` does not tend to `h(1)`; it tends to `+∞`
(`tendsto_gegenbauerRadial_one_eval_one_atTop`). -/
theorem not_tendsto_gegenbauerRadial_one_eval_one_printed (N : ℕ) :
    ¬ Tendsto (fun α : ℝ => (-1 / √(2 * α)) ^ 1 * (gegenbauerRadial α N 1).eval 1) atTop
      (𝓝 ((hermiteRadial N 1).eval 1)) := by
  simp only [pow_one]
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_gegenbauerRadial_one_eval_one_atTop N) _

end ClassicalAnalysis
