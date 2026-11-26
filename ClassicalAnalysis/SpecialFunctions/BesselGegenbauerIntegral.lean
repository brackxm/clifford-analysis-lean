/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.BesselFunction
public import ClassicalAnalysis.Fourier.CylindricalSpectrumSeries

/-!
# The Gegenbauer integral of the Bessel function

Clifford-free.  [BDeSS09, (11)–(12)], [GR, p. 832, 7.333, formula 1 with `θ = π/2`]: for `ν ≥ −1/2`,
`a > 0` and `n = 2q` even,

`∫₀^π sin^{ν+1}x C_n^{ν+1/2}(cos x) J_ν(a sin x) dx = (−1)^{n/2} (2π/a)^{1/2} C_n^{ν+1/2}(0) J_{ν+1/2+n}(a)`

(`integral_sin_rpow_mul_gegenbauer_cos_mul_besselJ`), by the series of `J_ν`, integrated term by term
against the Gegenbauer weight (`hasSum_intervalIntegral_profile_series`): the terms below `q` vanish
by orthogonality, the others are the even moments of `ClassicalAnalysis/Gegenbauer/WeightedIntegral.lean`
and sum to the series of `J_{ν+1/2+2q}`.

## Main results

* `abs_besselProfileCoeff_le` — `|c_l| ≤ 1/(2l)!` for the coefficients of `Φ_ν`, `ν ≥ −1/2`.
* `hasSum_integral_besselProfile_mul_gegenbauer`, `integral_besselProfile_mul_gegenbauer` — the
  `t`-form `∫_{−1}^{1} Φ_ν(a²(1 − t²)) (1 − t²)^ν C_{2q}^{ν+1/2}(t) dt`.
* `integral_sin_rpow_mul_gegenbauer_cos_mul_besselJ` — **(12)**.
* `integral_rpow_mul_besselJ_mul_gegenbauer`, `integral_rpow_mul_besselJ_mul_gegenbauer_eq_sin` —
  the integral of (11) and the substitution `t = cos x`.
* `gegenbauerPolynomial_eval_zero_even_gamma` — `C_n^λ(0) = (−1)^{n/2} Γ(λ + n/2)/(Γ(λ) Γ(n/2 + 1))`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Polynomial
open scoped Nat

namespace ClassicalAnalysis

/-- `(1/2)_l ≤ (x)_l` for `x ≥ 1/2`. -/
theorem ascPochhammer_eval_half_le {x : ℝ} (hx : 1 / 2 ≤ x) (l : ℕ) :
    (ascPochhammer ℝ l).eval (1 / 2) ≤ (ascPochhammer ℝ l).eval x := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have h0 : 0 ≤ (ascPochhammer ℝ l).eval (1 / 2) := (ascPochhammer_pos l _ (by norm_num)).le
    have hl : (0 : ℝ) ≤ l := l.cast_nonneg
    exact mul_le_mul ih (by linarith) (by linarith) (h0.trans ih)

/-- `|c_l| ≤ 1/(2l)!` for the coefficients of `Φ_ν`, `ν ≥ −1/2`: `c_l = (−1/4)^l/(l! (ν + 1)_l)`
and `4^l l! (1/2)_l = (2l)!`. -/
theorem abs_besselProfileCoeff_le {ν : ℝ} (hν : -1 / 2 ≤ ν) (l : ℕ) :
    |besselProfileCoeff ν l| ≤ 1 / ((2 * l) ! : ℝ) := by
  have hν1 : 0 < ν + 1 := by linarith
  have hG := Gamma_pos_of_pos hν1
  have hGl := Gamma_add_nat_eq_ascPochhammer_mul hν1 l
  have hP := ascPochhammer_eval_half_le (x := ν + 1) (by linarith) l
  have hP0 : 0 < (ascPochhammer ℝ l).eval (1 / 2) := ascPochhammer_pos l _ (by norm_num)
  have hf : (0 : ℝ) < l ! := by positivity
  have hPν : 0 < (ascPochhammer ℝ l).eval (ν + 1) := ascPochhammer_pos l _ hν1
  rw [besselProfileCoeff, normalizedBesselCoeff, show (l : ℝ) + ν + 1 = ν + 1 + l by ring, hGl,
    factorial_two_mul_eq, abs_mul, abs_of_pos hG, abs_div, abs_pow, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos (mul_pos hf (mul_pos hPν hG))]
  rw [show Gamma (ν + 1) * ((1 / 4) ^ l / (l ! * ((ascPochhammer ℝ l).eval (ν + 1) *
      Gamma (ν + 1)))) = 1 / (4 ^ l * l ! * (ascPochhammer ℝ l).eval (ν + 1)) by
    rw [div_pow, one_pow]; field_simp]
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

/-- `(i + 1)_q = (q + i)!/i!`. -/
theorem ascPochhammer_eval_nat_succ (i q : ℕ) :
    (ascPochhammer ℝ q).eval ((i : ℝ) + 1) = ((q + i) ! : ℝ) / (i ! : ℝ) := by
  have h := Nat.factorial_mul_ascFactorial i q
  have hc : (ascPochhammer ℝ q).eval ((i : ℝ) + 1) = (((i + 1).ascFactorial q : ℕ) : ℝ) := by
    rw [show (i : ℝ) + 1 = ((i + 1 : ℕ) : ℝ) by push_cast; ring, ← ascPochhammer_eval_cast,
      ascPochhammer_nat_eq_ascFactorial]
  rw [hc, eq_div_iff (by positivity), add_comm q i]
  exact_mod_cast (by rw [mul_comm]; exact h)

/-- `(l + 1 − q)_q = 0` for `l < q`. -/
theorem ascPochhammer_eval_succ_sub_eq_zero {l q : ℕ} (h : l < q) :
    (ascPochhammer ℝ q).eval ((l : ℝ) + 1 - q) = 0 := by
  have e : (l : ℝ) + 1 - q = -((q - 1 - l : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [e]
  exact ascPochhammer_eval_neg_natCast_of_lt (by omega)

/-- **The Bessel profile against the Gegenbauer weight**: for `ν ≥ −1/2`, `λ = ν + 1/2`,
`∫_{−1}^{1} Φ_ν(a²(1 − t²)) (1 − t²)^ν C_{2q}^λ(t) dt
  = ∑ᵢ Γ(ν + 1) √π (λ)_q/q! (a²/4)^q (−a²/4)ⁱ/(i! Γ(i + λ + 2q + 1))`. -/
theorem hasSum_integral_besselProfile_mul_gegenbauer {ν : ℝ} (hν : -1 / 2 ≤ ν) (a : ℝ)
    (q : ℕ) :
    HasSum (fun i : ℕ => Gamma (ν + 1) * √π * (ascPochhammer ℝ q).eval (ν + 1 / 2) / (q ! : ℝ) *
        (a ^ 2 / 4) ^ q * ((-(a ^ 2 / 4)) ^ i / ((i ! : ℝ) * Gamma (i + (ν + 1 / 2 + 2 * q) + 1))))
      (∫ t in (-1 : ℝ)..1, besselProfile ν (a ^ 2 * (1 - t ^ 2)) *
        ((1 - t ^ 2) ^ ν * (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval t)) := by
  have hν' : -1 < ν := by linarith
  have hF : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ ν *
      (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval t) volume (-1) 1 :=
    (intervalIntegrable_gegenbauerWeight hν').mul_continuousOn (Polynomial.continuous _).continuousOn
  have key := hasSum_intervalIntegral_profile_series (c := besselProfileCoeff ν)
    (abs_besselProfileCoeff_le hν) (g := fun s => besselProfile ν (s ^ 2))
    (fun s => (hasSum_besselProfile hν' (s ^ 2)).congr_fun fun l => by rw [← pow_mul]) hF a
  have hint : ∫ t in (-1 : ℝ)..1, besselProfile ν ((a * √(1 - t ^ 2)) ^ 2) *
      ((1 - t ^ 2) ^ ν * (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval t) =
      ∫ t in (-1 : ℝ)..1, besselProfile ν (a ^ 2 * (1 - t ^ 2)) *
        ((1 - t ^ 2) ^ ν * (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    simp only [mul_pow, Real.sq_sqrt h0]
  rw [hint] at key
  have hterm : ∀ l : ℕ, besselProfileCoeff ν l * a ^ (2 * l) *
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l *
        ((1 - t ^ 2) ^ ν * (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval t) =
      Gamma (ν + 1) * √π * (ascPochhammer ℝ q).eval (ν + 1 / 2) * (-1) ^ q / (q ! : ℝ) *
        ((-(a ^ 2 / 4)) ^ l * (ascPochhammer ℝ q).eval ((l : ℝ) + 1 - q) /
          ((l ! : ℝ) * Gamma (l + (ν + 1 / 2) + q + 1))) := by
    intro l
    have e : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l *
        ((1 - t ^ 2) ^ ν * (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval t) =
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (ν + l) *
          (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      rw [← rpow_mul_pow_eq_rpow_add_of_nonneg h0 hν' l]; ring
    have hα : -1 < ν + l := by have := l.cast_nonneg (α := ℝ); linarith
    rw [e, integral_one_sub_sq_rpow_mul_gegenbauer_even hα]
    have hG : 0 < Gamma (ν + l + 1) := Gamma_pos_of_pos (by have := l.cast_nonneg (α := ℝ); linarith)
    have hG' : Gamma (ν + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    rw [besselProfileCoeff, normalizedBesselCoeff,
      show ν + l - (ν + 1 / 2) + 3 / 2 - q = (l : ℝ) + 1 - q by ring,
      show ν + l + 3 / 2 + q = l + (ν + 1 / 2) + q + 1 by ring,
      show (l : ℝ) + ν + 1 = ν + l + 1 by ring, pow_mul, neg_pow, neg_pow (a ^ 2 / 4), div_pow]
    field_simp
    simp only [div_pow, one_pow]
    field_simp
  rw [← hasSum_nat_add_iff' q, Finset.sum_eq_zero (fun l hl => by
      rw [hterm, ascPochhammer_eval_succ_sub_eq_zero (Finset.mem_range.1 hl)]; ring),
    sub_zero] at key
  refine key.congr_fun fun i => ?_
  rw [hterm]
  rw [show ((i + q : ℕ) : ℝ) + 1 - q = (i : ℝ) + 1 by push_cast; ring,
    ascPochhammer_eval_nat_succ, show q + i = i + q by ring, pow_add,
    show (((i + q : ℕ) : ℝ) + (ν + 1 / 2) + q + 1) = i + (ν + 1 / 2 + 2 * q) + 1 by
      push_cast; ring, neg_pow (a ^ 2 / 4) q]
  have hi : (i ! : ℝ) ≠ 0 := by positivity
  have hiq : ((i + q) ! : ℝ) ≠ 0 := by positivity
  field_simp
  rcases neg_one_pow_eq_or ℝ q with h | h <;> rw [h] <;> ring


/-- The value of the Gegenbauer-weight integral of `Φ_ν(a²(1 − t²))`, `a > 0`, `λ = ν + 1/2`:
`∫_{−1}^{1} Φ_ν(a²(1 − t²)) (1 − t²)^ν C_{2q}^λ(t) dt = Γ(ν + 1) √π (λ)_q/q! (a/2)^{−λ} J_{λ+2q}(a)`. -/
theorem integral_besselProfile_mul_gegenbauer {ν : ℝ} (hν : -1 / 2 ≤ ν) {a : ℝ} (ha : 0 < a)
    (q : ℕ) :
    ∫ t in (-1 : ℝ)..1, besselProfile ν (a ^ 2 * (1 - t ^ 2)) *
        ((1 - t ^ 2) ^ ν * (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval t) =
      Gamma (ν + 1) * √π * (ascPochhammer ℝ q).eval (ν + 1 / 2) / (q ! : ℝ) *
        ((a / 2) ^ (-(ν + 1 / 2)) * besselJ (ν + 1 / 2 + 2 * q) a) := by
  have h := hasSum_integral_besselProfile_mul_gegenbauer hν a q
  rw [← h.tsum_eq, tsum_mul_left, besselJ_eq_rpow_mul_tsum ha]
  have ha2 : 0 < a / 2 := by positivity
  have e : (a ^ 2 / 4) ^ q = (a / 2) ^ (ν + 1 / 2 + 2 * q) * (a / 2) ^ (-(ν + 1 / 2)) := by
    rw [← rpow_add ha2, show ν + 1 / 2 + 2 * q + -(ν + 1 / 2) = ((2 * q : ℕ) : ℝ) by push_cast; ring,
      rpow_natCast, pow_mul]; ring
  rw [e]
  have hs : (∑' i : ℕ, (-(a ^ 2 / 4)) ^ i / ((i ! : ℝ) * Gamma (i + (ν + 1 / 2 + 2 * q) + 1))) =
      ∑' k : ℕ, (-1) ^ k / ((k ! : ℝ) * Gamma (k + (ν + 1 / 2 + 2 * q) + 1)) * (a / 2) ^ (2 * k) := by
    refine tsum_congr fun i => ?_
    rw [show -(a ^ 2 / 4) = (-1) * (a / 2) ^ 2 by ring, mul_pow, ← pow_mul]; ring
  rw [hs]; ring

/-- **[GR, p. 832, 7.333, formula 1 with `θ = π/2`]**: for `ν ≥ −1/2`, `a > 0` and `n = 2q` even,
`∫₀^π sin^{ν+1}x C_n^{ν+1/2}(cos x) J_ν(a sin x) dx = (−1)^{n/2} (2π/a)^{1/2} C_n^{ν+1/2}(0)
J_{ν+1/2+n}(a)`. -/
theorem integral_sin_rpow_mul_gegenbauer_cos_mul_besselJ {ν : ℝ} (hν : -1 / 2 ≤ ν) {a : ℝ}
    (ha : 0 < a) (q : ℕ) :
    ∫ x in (0 : ℝ)..π, Real.sin x ^ (ν + 1) *
        (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval (Real.cos x) * besselJ ν (a * Real.sin x) =
      (-1) ^ q * (2 * π / a) ^ (1 / 2 : ℝ) * (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval 0 *
        besselJ (ν + 1 / 2 + 2 * q) a := by
  set f : ℝ → ℝ := fun t => besselProfile ν (a ^ 2 * (1 - t ^ 2)) *
    ((1 - t ^ 2) ^ ν * (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval t) with hf
  have hG : 0 < Gamma (ν + 1) := Gamma_pos_of_pos (by linarith)
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (f := Real.cos) (f' := fun x => -Real.sin x)
    (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt) Real.injOn_cos f
  rw [Real.bijOn_cos.image_eq, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)] at hcv
  have hpt : ∀ x ∈ Ioo 0 π, Real.sin x ^ (ν + 1) *
      (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval (Real.cos x) * besselJ ν (a * Real.sin x) =
      ((a / 2) ^ ν / Gamma (ν + 1)) * (|-Real.sin x| • f (Real.cos x)) := by
    intro x hx
    have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have h0 : 1 - Real.cos x ^ 2 = Real.sin x ^ 2 := by rw [Real.sin_sq]
    have h1 : (a * Real.sin x / 2) ^ ν = (a / 2) ^ ν * Real.sin x ^ ν := by
      rw [mul_div_right_comm, mul_rpow (by positivity) hs.le]
    have h2 : Real.sin x ^ (ν + 1) = Real.sin x ^ ν * Real.sin x := rpow_add_one hs.ne' ν
    have h3 : (Real.sin x ^ 2) ^ ν = Real.sin x ^ ν * Real.sin x ^ ν := by
      rw [sq, mul_rpow hs.le hs.le]
    rw [besselJ_eq_rpow_mul_normalizedBessel ν (by positivity), abs_neg, abs_of_pos hs,
      smul_eq_mul, hf]
    simp only
    rw [h0, h1, h2, h3, besselProfile, show (a * Real.sin x) ^ 2 = a ^ 2 * Real.sin x ^ 2 by ring]
    field_simp
  have hlhs : ∫ x in (0 : ℝ)..π, Real.sin x ^ (ν + 1) *
      (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval (Real.cos x) * besselJ ν (a * Real.sin x) =
      ((a / 2) ^ ν / Gamma (ν + 1)) * ∫ x in (0 : ℝ)..π, |-Real.sin x| • f (Real.cos x) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hpt
  rw [hlhs, intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Icc_eq_integral_Ioc, ← hcv,
    hf, integral_besselProfile_mul_gegenbauer hν ha q, gegenbauerPolynomial_eval_zero_even]
  have ha2 : 0 < a / 2 := by positivity
  have e : (a / 2) ^ ν * (a / 2) ^ (-(ν + 1 / 2)) * √π = (2 * π / a) ^ (1 / 2 : ℝ) := by
    rw [← rpow_add ha2, show ν + -(ν + 1 / 2) = -(1 / 2 : ℝ) by ring, rpow_neg ha2.le,
      ← inv_rpow ha2.le, inv_div, Real.sqrt_eq_rpow, ← mul_rpow (by positivity) Real.pi_pos.le]
    congr 1; ring
  rw [← e]
  field_simp
  rw [← pow_mul, show q * 2 = 2 * q by ring, pow_mul]; norm_num

/-- **The `t`-form of [GR, 7.333.1]**: for `ν ≥ −1/2`, `b > 0`,
`∫_{−1}^{1} (b√(1 − t²))^{−ν} J_ν(b√(1 − t²)) (1 − t²)^ν C_{2q}^{ν+1/2}(t) dt
  = b^{−ν} (−1)^q (2π/b)^{1/2} C_{2q}^{ν+1/2}(0) J_{ν+1/2+2q}(b)`. -/
theorem integral_rpow_mul_besselJ_mul_gegenbauer {ν : ℝ} (hν : -1 / 2 ≤ ν) {b : ℝ} (hb : 0 < b)
    (q : ℕ) :
    ∫ t in (-1 : ℝ)..1, (b * √(1 - t ^ 2)) ^ (-ν) * besselJ ν (b * √(1 - t ^ 2)) *
        (1 - t ^ 2) ^ ν * (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval t =
      b ^ (-ν) * ((-1) ^ q * (2 * π / b) ^ (1 / 2 : ℝ) *
        (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval 0 * besselJ (ν + 1 / 2 + 2 * q) b) := by
  have hG : 0 < Gamma (ν + 1) := Gamma_pos_of_pos (by linarith)
  have hpt : ∀ t ∈ Ioo (-1 : ℝ) 1, (b * √(1 - t ^ 2)) ^ (-ν) * besselJ ν (b * √(1 - t ^ 2)) *
      (1 - t ^ 2) ^ ν * (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval t =
      (2 ^ (-ν) / Gamma (ν + 1)) * (besselProfile ν (b ^ 2 * (1 - t ^ 2)) *
        ((1 - t ^ 2) ^ ν * (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval t)) := by
    intro t ht
    have h0 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hs : 0 < b * √(1 - t ^ 2) := mul_pos hb (Real.sqrt_pos.2 h0)
    rw [besselJ_eq_rpow_mul_normalizedBessel ν hs, besselProfile, mul_pow, Real.sq_sqrt h0.le,
      div_rpow hs.le (by norm_num : (0 : ℝ) ≤ 2), rpow_neg hs.le, rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have := rpow_pos_of_pos hs ν
    have := rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ν
    field_simp
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num), integral_besselProfile_mul_gegenbauer hν hb q,
    gegenbauerPolynomial_eval_zero_even]
  have hb2 : 0 < b / 2 := by positivity
  have e : (b / 2) ^ (-(ν + 1 / 2)) * √π = 2 ^ ν * b ^ (-ν) * (2 * π / b) ^ (1 / 2 : ℝ) := by
    rw [rpow_neg hb2.le, rpow_add hb2, div_rpow hb.le (by norm_num), div_rpow hb.le (by norm_num),
      div_rpow (by positivity) hb.le, mul_rpow (by norm_num) Real.pi_pos.le, rpow_neg hb.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have := rpow_pos_of_pos hb ν
    have := rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ν
    have := Real.sqrt_pos.2 hb
    have := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
    field_simp
  have h2 : (2 : ℝ) ^ (-ν) * 2 ^ ν = 1 := by
    rw [← rpow_add (by norm_num)]; simp
  have hsq : (-1 : ℝ) ^ q * (-1) ^ q = 1 := by rw [← mul_pow]; norm_num
  calc 2 ^ (-ν) / Gamma (ν + 1) * (Gamma (ν + 1) * √π * (ascPochhammer ℝ q).eval (ν + 1 / 2) /
        (q ! : ℝ) * ((b / 2) ^ (-(ν + 1 / 2)) * besselJ (ν + 1 / 2 + 2 * q) b))
      = 2 ^ (-ν) * ((b / 2) ^ (-(ν + 1 / 2)) * √π) * (ascPochhammer ℝ q).eval (ν + 1 / 2) /
          (q ! : ℝ) * besselJ (ν + 1 / 2 + 2 * q) b := by field_simp
    _ = _ := by
      rw [e]
      linear_combination (b ^ (-ν) * (2 * π / b) ^ (1 / 2 : ℝ) * (ascPochhammer ℝ q).eval (ν + 1 / 2) /
        (q ! : ℝ) * besselJ (ν + 1 / 2 + 2 * q) b) * (h2 - hsq)

/-- **(11)**, the substitution `t = cos x`: for `ν ≥ −1/2`, `b > 0`,
`∫_{−1}^{1} (b√(1 − t²))^{−ν} J_ν(b√(1 − t²)) (1 − t²)^ν C_{2q}^{ν+1/2}(t) dt
  = b^{−ν} ∫₀^π J_ν(b sin x) C_{2q}^{ν+1/2}(cos x) sin(x)^{ν+1} dx`. -/
theorem integral_rpow_mul_besselJ_mul_gegenbauer_eq_sin {ν : ℝ} (hν : -1 / 2 ≤ ν) {b : ℝ}
    (hb : 0 < b) (q : ℕ) :
    ∫ t in (-1 : ℝ)..1, (b * √(1 - t ^ 2)) ^ (-ν) * besselJ ν (b * √(1 - t ^ 2)) *
        (1 - t ^ 2) ^ ν * (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval t =
      b ^ (-ν) * ∫ x in (0 : ℝ)..π, besselJ ν (b * Real.sin x) *
        (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval (Real.cos x) * Real.sin x ^ (ν + 1) := by
  rw [integral_rpow_mul_besselJ_mul_gegenbauer hν hb q,
    ← integral_sin_rpow_mul_gegenbauer_cos_mul_besselJ hν hb q]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  ring

/-- `C_{2q}^λ(0) = (−1)^q Γ(λ + q)/(Γ(λ) Γ(q + 1))`, `λ > 0`. -/
theorem gegenbauerPolynomial_eval_zero_even_gamma {lam : ℝ} (hlam : 0 < lam) (q : ℕ) :
    (gegenbauerPolynomial lam (2 * q)).eval 0 =
      (-1) ^ q * Gamma (lam + q) / (Gamma lam * Gamma ((q : ℝ) + 1)) := by
  rw [gegenbauerPolynomial_eval_zero_even, Gamma_add_nat_eq_ascPochhammer_mul hlam q,
    Real.Gamma_nat_eq_factorial]
  have := (Gamma_pos_of_pos hlam).ne'
  field_simp

end ClassicalAnalysis
