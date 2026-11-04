/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.MehlerKernel
public import ClassicalAnalysis.Gaussian.HermiteSchwartzPointwise


/-!
# Mehler's formula

Mehler's kernel `Mₜ` of `ClassicalAnalysis/Gaussian/MehlerKernel.lean` is continuous in each variable, with Hermite
coefficients `∫ hₖ(z) Mₜ(x, z) dz = e^{−(2k+1)t} hₖ(x)`; by the pointwise expansion of
`ClassicalAnalysis/Gaussian/HermiteSchwartzPointwise.lean` (`hasSum_hermiteFunction_of_continuous`):

* `hasSum_mehlerKernel` — **Mehler's formula**
  `∑ₖ e^{−(2k+1)t} hₖ(x) hₖ(y)/(√π 2ᵏ k!) = Mₜ(x, y)` for every `x`, `y` and `t > 0`, the bilinear
  generating function of the Hermite functions;
* `integral_mehlerKernel_mul_mehlerKernel` — **the Chapman–Kolmogorov equation**
  `∫ Mₛ(x, z) Mₜ(z, y) dz = M_{s+t}(x, y)`, the kernel form of `e^{−sH} e^{−tH} = e^{−(s+t)H}`;
* `hasSum_hermite_mehler` — **Mehler's formula for the Hermite polynomials** `Heₖ`: for `0 < r < 1`,
  `∑ₖ rᵏ Heₖ(u) Heₖ(v)/k! = (1 − r²)^{−1/2} exp((2ruv − r²(u² + v²))/(2(1 − r²)))`, through
  `hₖ(u/√2) = √2ᵏ Heₖ(u) e^{−u²/4}` (`hermiteFunction_div_sqrt_two`) at `r = e^{−2t}`.

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology

namespace ClassicalAnalysis

theorem summable_exp_mul_add_two {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ => rexp (-((2 * k + 1) * t)) * (k + 2) := by
  have hq : ‖rexp (-(2 * t))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.2 (by linarith)
  have h := ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).add
    ((summable_geometric_of_norm_lt_one hq).mul_left 2)).mul_left (rexp (-t))
  refine h.congr fun k => ?_
  have e : rexp (-((2 * k + 1) * t)) = rexp (-t) * rexp (-(2 * t)) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [e, pow_one]; ring

theorem continuous_mehlerKernel (t x : ℝ) : Continuous fun y => mehlerKernel t x y := by
  unfold mehlerKernel; fun_prop

/-- **Mehler's formula**: for `t > 0` and all `x`, `y`,
`∑ₖ e^{−(2k+1)t} hₖ(x) hₖ(y)/(√π 2ᵏ k!) = Mₜ(x, y)`, the bilinear generating function of the
Hermite functions; `Mₜ(x, ·)` is continuous with Hermite coefficients `e^{−(2k+1)t} hₖ(x)`. -/
theorem hasSum_mehlerKernel {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasSum (fun k : ℕ => rexp (-((2 * k + 1) * t)) * hermiteFunction k x * hermiteFunction k y /
      (√π * 2 ^ k * k.factorial)) (mehlerKernel t x y) := by
  have hc : ∀ k : ℕ, ∫ z, hermiteFunction k z * mehlerKernel t x z =
      rexp (-((2 * k + 1) * t)) * hermiteFunction k x := fun k => by
    rw [← integral_mehlerKernel_mul_hermiteFunction ht x k]
    congr 1; funext z; ring
  have h := hasSum_hermiteFunction_of_continuous (memLp_mehlerKernel ht x)
    (continuous_mehlerKernel t x) ?_ y
  · refine h.congr_fun fun k => ?_
    rw [hc]; ring
  · refine (summable_exp_mul_add_two ht).of_nonneg_of_le (fun k => by positivity) fun k => ?_
    rw [hc, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hN : 0 < √(√π * 2 ^ k * k.factorial) := Real.sqrt_pos.2 (by positivity)
    have habs := abs_hermiteFunction_le k x
    calc rexp (-((2 * k + 1) * t)) * |hermiteFunction k x| / √(√π * 2 ^ k * k.factorial) *
          √(k + 2)
        ≤ rexp (-((2 * k + 1) * t)) * (√(k + 2) * √(√π * 2 ^ k * k.factorial)) /
            √(√π * 2 ^ k * k.factorial) * √(k + 2) := by gcongr
      _ = rexp (-((2 * k + 1) * t)) * (k + 2) := by
          have hs2 : √((k : ℝ) + 2) ^ 2 = k + 2 := Real.sq_sqrt (by positivity)
          field_simp
          rw [hs2]

/-- **The Chapman–Kolmogorov equation for Mehler's kernel**:
`∫ Mₛ(x, z) Mₜ(z, y) dz = M_{s+t}(x, y)` for `s, t > 0`. -/
theorem integral_mehlerKernel_mul_mehlerKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    ∫ z, mehlerKernel s x z * mehlerKernel t z y = mehlerKernel (s + t) x y := by
  have h := hasSum_integral_mehlerKernel_mul hs (mehlerKernelLp ht y) x
  have hF : ∫ z, mehlerKernel s x z * (mehlerKernelLp ht y : ℝ → ℝ) z =
      ∫ z, mehlerKernel s x z * mehlerKernel t z y := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_mehlerKernel ht y).coeFn_toLp] with z hz
    change mehlerKernel s x z * ((memLp_mehlerKernel ht y).toLp _ : ℝ → ℝ) z = _
    rw [hz, mehlerKernel_comm t y z]
  rw [hF] at h
  refine h.unique ((hasSum_mehlerKernel (add_pos hs ht) x y).congr_fun fun k => ?_)
  rw [inner_hermiteLpR_mehlerKernelLp, norm_hermiteLpR_sq]
  have e : rexp (-((2 * k + 1) * (s + t))) =
      rexp (-((2 * k + 1) * s)) * rexp (-((2 * k + 1) * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]
  ring

open Polynomial in
/-- The Hermite function at `u/√2` through the probabilists' Hermite polynomial:
`hₖ(u/√2) = √2ᵏ Heₖ(u) e^{−u²/4}`. -/
theorem hermiteFunction_div_sqrt_two (k : ℕ) (u : ℝ) :
    hermiteFunction k (u / √2) = √2 ^ k * aeval u (hermite k) * rexp (-(u ^ 2) / 4) := by
  have h2 : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [hermiteFunction, mul_div_cancel₀ _ h2, div_pow, hsq]
  congr 2; ring

open Polynomial in
/-- **Mehler's formula for the Hermite polynomials**: for `0 < r < 1` and all `u`, `v`,
`∑ₖ rᵏ Heₖ(u) Heₖ(v)/k! = (1 − r²)^{−1/2} exp((2ruv − r²(u² + v²))/(2(1 − r²)))`, the transition
density of the Ornstein–Uhlenbeck semigroup at `r = e^{−t}`. -/
theorem hasSum_hermite_mehler {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (u v : ℝ) :
    HasSum (fun k : ℕ => r ^ k * aeval u (hermite k) * aeval v (hermite k) / k.factorial)
      ((√(1 - r ^ 2))⁻¹ * rexp ((2 * r * u * v - r ^ 2 * (u ^ 2 + v ^ 2)) / (2 * (1 - r ^ 2)))) := by
  set s := -(Real.log r) / 2
  have hs : 0 < s := by
    have := Real.log_neg h0 h1
    simp only [s]; linarith
  have hr : rexp (-(2 * s)) = r := by
    simp only [s]; rw [show -(2 * (-Real.log r / 2)) = Real.log r by ring, Real.exp_log h0]
  have hr' : rexp (-s) ^ 2 = r := by rw [← Real.exp_nat_mul, ← hr]; congr 1; push_cast; ring
  have h := (hasSum_mehlerKernel hs (u / √2) (v / √2)).mul_left
    (√π * rexp s * rexp ((u ^ 2 + v ^ 2) / 4))
  convert h using 1
  · funext k
    rw [hermiteFunction_div_sqrt_two, hermiteFunction_div_sqrt_two]
    have e1 : rexp (-((2 * k + 1) * s)) = r ^ k * rexp (-s) := by
      rw [← hr, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have e2 : √2 ^ k * √2 ^ k = 2 ^ k := by
      rw [← mul_pow, Real.mul_self_sqrt zero_le_two]
    have e3 : rexp s * rexp (-s) = 1 := by rw [← Real.exp_add]; simp
    have e4 : rexp ((u ^ 2 + v ^ 2) / 4) * (rexp (-(u ^ 2) / 4) * rexp (-(v ^ 2) / 4)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
    have hpi : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [e1]
    field_simp
    have hsq2 : (√2 ^ k) ^ 2 = 2 ^ k := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt zero_le_two]
    have hexp : rexp s * rexp ((u ^ 2 + v ^ 2) / 4) * rexp (-s) * rexp (-(u ^ 2 / 4)) *
        rexp (-(v ^ 2 / 4)) = 1 := by
      simp only [← Real.exp_add]
      rw [show s + (u ^ 2 + v ^ 2) / 4 + -s + -(u ^ 2 / 4) + -(v ^ 2 / 4) = 0 by ring, Real.exp_zero]
    rw [hsq2]
    linear_combination (-(aeval u (hermite k) * aeval v (hermite k) * 2 ^ k)) * hexp
  · have hb : 0 < 1 - r ^ 2 := by nlinarith
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    have hsb : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 hb
    rw [mehlerKernel, hr, Real.sqrt_mul Real.pi_pos.le]
    have hexp : rexp s * rexp ((u ^ 2 + v ^ 2) / 4) * rexp (-s) *
        rexp (-((1 + r ^ 2) * ((u / √2) ^ 2 + (v / √2) ^ 2) - 4 * r * (u / √2) * (v / √2)) /
          (2 * (1 - r ^ 2))) =
        rexp ((2 * r * u * v - r ^ 2 * (u ^ 2 + v ^ 2)) / (2 * (1 - r ^ 2))) := by
      simp only [← Real.exp_add]
      congr 1
      have huv : 4 * r * (u / √2) * (v / √2) = 2 * r * u * v := by
        rw [show 4 * r * (u / √2) * (v / √2) = 4 * r * u * v / √2 ^ 2 by ring, hsq]; ring
      rw [div_pow, div_pow, hsq, huv]
      field_simp
      ring
    rw [← hexp]
    field_simp

end ClassicalAnalysis
