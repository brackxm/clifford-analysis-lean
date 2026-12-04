/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.Ferrers
public import ClassicalAnalysis.SpecialFunctions.BesselFunction

/-!
# The Laplace transform of `r^μ J_ν(ρr)` in Ferrers form

Clifford-free.  [BDeSS04, §4, pp. 10–11], citing [Ditkin–Prudnikov]: for `ρ > 0`, `ν ≥ −1/2` and
`μ + ν > −1`,

`∫₀^∞ e^{−r} r^μ J_ν(ρr) dr = Γ(μ + ν + 1) (1 + ρ²)^{−(μ+1)/2} P_μ^{−ν}((1 + ρ²)^{−1/2})`

(`integral_exp_neg_mul_rpow_mul_besselJ`), `P` the Ferrers function of
`ClassicalAnalysis/SpecialFunctions/Ferrers.lean`.  The proof:

* for `p > ρ` the series of `J_ν` integrates term by term against `e^{−pr}`
  (`integral_exp_mul_rpow_mul_normalizedBessel`):
  `∫₀^∞ e^{−pr} r^{a−1} Λ_ν(ρ²r²) dr = Γ(a) p^{−a}/Γ(ν + 1) ₂F₁(a/2, (a + 1)/2; ν + 1; −ρ²/p²)`,
  `a = μ + ν + 1`, `Λ_ν` the normalized Bessel function;
* with `x = p/√(p² + ρ²)` the quadratic transformation and Pfaff's transformation
  (`ClassicalAnalysis/SpecialFunctions/HypergeometricTransformations.lean`), applied at
  `z = −(1 − x)/(1 + x)`, give `₂F₁(a/2, (a + 1)/2; ν + 1; −(1 − x²)/x²)
  = (2x/(1 + x))^a ((1 + x)/2)^{μ+1} ₂F₁(−μ, μ + 1; ν + 1; (1 − x)/2)` for `x > 5/7`
  (`ordinaryHypergeometric_neg_one_sub_sq_div_sq`), which is the Ferrers form for `p > 2ρ`;
* both sides are real-analytic in `p > 0`: the left side as the restriction of the holomorphic
  Laplace transform `q ↦ ∫ e^{−qr} g(r) dr`, `Re q > 0` (`analyticOnNhd_laplace`, by
  differentiation under the integral sign), the right side as a composition of analytic functions;
  the identity theorem carries the identity from `p > 2ρ` down to `p = 1`.

`integral_exp_neg_mul_rpow_mul_besselJ_dim` and `integral_exp_neg_mul_rpow_mul_besselJ_dim_succ`
are the two displays of [BDeSS04, §4] with `μ = α + 2l + m/2` and `ν = m/2 − 1`, `ν = m/2`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Filter Topology Set MeasureTheory
open scoped Nat

namespace ClassicalAnalysis

/-! ### The series for `p > ρ` -/

/-- `c_k Γ(a + 2k) = Γ(a)/Γ(ν + 1) · (a/2)_k ((a + 1)/2)_k/((ν + 1)_k k!) (−1)ᵏ` for the
coefficients
`c_k` of `Λ_ν`. -/
theorem normalizedBesselCoeff_mul_Gamma {ν a : ℝ} (hν : -1 < ν) (ha : 0 < a) (k : ℕ) :
    normalizedBesselCoeff ν k * Gamma (a + 2 * k) =
      Gamma a / Gamma (ν + 1) *
        (ordinaryHypergeometricCoefficient (a / 2) ((a + 1) / 2) (ν + 1) k * (-1) ^ k) := by
  have hν1 : 0 < ν + 1 := by linarith
  have e1 : Gamma (a + 2 * k) = (ascPochhammer ℝ (2 * k)).eval a * Gamma a := by
    have := Gamma_add_nat_eq_ascPochhammer_mul ha (2 * k)
    push_cast at this
    exact this
  have e2 : Gamma (k + ν + 1) = (ascPochhammer ℝ k).eval (ν + 1) * Gamma (ν + 1) := by
    rw [show (k : ℝ) + ν + 1 = (ν + 1) + k by ring]
    exact Gamma_add_nat_eq_ascPochhammer_mul hν1 k
  have hdup := ascPochhammer_eval_two_mul (a / 2) k
  rw [show 2 * (a / 2) = a by ring, show a / 2 + 1 / 2 = (a + 1) / 2 by ring] at hdup
  have h4 : (-(1 / 4 : ℝ)) ^ k * 4 ^ k = (-1) ^ k := by
    rw [← mul_pow]
    norm_num
  rw [normalizedBesselCoeff, e1, e2, hdup, ordinaryHypergeometricCoefficient, ← h4]
  have := (ascPochhammer_pos k (ν + 1) hν1).ne'
  have := (Gamma_pos_of_pos hν1).ne'
  have : (k ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- `r ↦ r^{s−1} e^{−pr}` is integrable on `(0, ∞)` for `s, p > 0`. -/
theorem integrableOn_rpow_mul_exp_neg_mul {s p : ℝ} (hs : 0 < s) (hp : 0 < p) :
    IntegrableOn (fun r : ℝ => r ^ (s - 1) * Real.exp (-(p * r))) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := s - 1) (p := 1) (b := p) (by linarith)
    one_pos hp).congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp only [rpow_one, neg_mul]

/-- **The Laplace transform of the Bessel series** for `0 ≤ ρ < p`, `a > 0`, `ν > −1`:
`∫₀^∞ e^{−pr} r^{a−1} Λ_ν(ρ²r²) dr = Γ(a) p^{−a}/Γ(ν + 1) ₂F₁(a/2, (a + 1)/2; ν + 1; −(ρ/p)²)`. -/
theorem integral_exp_mul_rpow_mul_normalizedBessel {ν a ρ p : ℝ} (hν : -1 < ν) (ha : 0 < a)
    (hρ : 0 ≤ ρ) (hp : ρ < p) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-(p * r)) * (r ^ (a - 1) * normalizedBessel ν (ρ ^ 2 * r ^ 2)) =
      Gamma a * p ^ (-a) / Gamma (ν + 1) * ₂F₁ (a / 2) ((a + 1) / 2) (ν + 1) (-(ρ / p) ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hy : |-(ρ / p) ^ 2| < 1 := by
    rw [abs_neg, abs_of_nonneg (by positivity), div_pow, div_lt_one (by positivity)]
    exact pow_lt_pow_left₀ hp hρ two_ne_zero
  have hc : ∀ n : ℕ, (n : ℝ) ≠ -(ν + 1) := ne_neg_nat_of_pos (by linarith)
  set c := ordinaryHypergeometricCoefficient (a / 2) ((a + 1) / 2) (ν + 1) with hcdef
  set K := Gamma a * p ^ (-a) / Gamma (ν + 1) with hK
  have hK0 : 0 ≤ K := by
    have := Gamma_pos_of_pos ha
    have := Gamma_pos_of_pos (show 0 < ν + 1 by linarith)
    have := rpow_pos_of_pos hp0 (-a)
    positivity
  have has : ∀ k : ℕ, 0 < a + 2 * k := fun k => by positivity
  set F : ℕ → ℝ → ℝ := fun k r => normalizedBesselCoeff ν k * ρ ^ (2 * k) *
    (r ^ (a + 2 * k - 1) * Real.exp (-(p * r))) with hF
  have hint : ∀ k, Integrable (F k) (volume.restrict (Ioi 0)) := fun k =>
    (integrableOn_rpow_mul_exp_neg_mul (has k) hp0).const_mul _
  have hval : ∀ k, ∫ r in Ioi (0 : ℝ), F k r =
      normalizedBesselCoeff ν k * ρ ^ (2 * k) * (p ^ (-(a + 2 * k)) * Gamma (a + 2 * k)) := by
    intro k
    simp only [hF]
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (has k) hp0, one_div,
      inv_rpow hp0.le, ← rpow_neg hp0.le]
  have hterm : ∀ k, normalizedBesselCoeff ν k * ρ ^ (2 * k) *
      (p ^ (-(a + 2 * k)) * Gamma (a + 2 * k)) = K * (c k * (-(ρ / p) ^ 2) ^ k) := by
    intro k
    have e := normalizedBesselCoeff_mul_Gamma hν ha k
    have ep : p ^ (-(a + 2 * k)) = p ^ (-a) * (p ^ (2 * k))⁻¹ := by
      rw [neg_add, rpow_add hp0, show -(2 * (k : ℝ)) = -((2 * k : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hp0.le ((2 * k : ℕ) : ℝ), rpow_natCast]
    have ey : (-(ρ / p) ^ 2) ^ k = (-1) ^ k * (ρ ^ (2 * k) / p ^ (2 * k)) := by
      rw [neg_pow, div_pow, div_pow, ← pow_mul, ← pow_mul]
    rw [ep, ey, show normalizedBesselCoeff ν k * ρ ^ (2 * k) *
        (p ^ (-a) * (p ^ (2 * k))⁻¹ * Gamma (a + 2 * k)) =
        ρ ^ (2 * k) * p ^ (-a) * (p ^ (2 * k))⁻¹ * (normalizedBesselCoeff ν k * Gamma (a + 2 * k))
        by ring, e, hK, hcdef]
    ring
  have hnorm : ∀ k, ∫ r in Ioi (0 : ℝ), ‖F k r‖ = K * (|c k| * |-(ρ / p) ^ 2| ^ k) := by
    intro k
    have e : ∀ r ∈ Ioi (0 : ℝ), ‖F k r‖ = |normalizedBesselCoeff ν k| * ρ ^ (2 * k) *
        (r ^ (a + 2 * k - 1) * Real.exp (-(p * r))) := fun r hr => by
      have hr : (0 : ℝ) < r := hr
      simp only [hF, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hρ,
        abs_of_pos (Real.exp_pos _), abs_of_pos (rpow_pos_of_pos hr _)]
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (has k) hp0, one_div, inv_rpow hp0.le,
      ← rpow_neg hp0.le]
    have hG : (0 : ℝ) ≤ p ^ (-(a + 2 * k)) * Gamma (a + 2 * k) := by
      have := Gamma_pos_of_pos (has k)
      have := rpow_pos_of_pos hp0 (-(a + 2 * k))
      positivity
    calc |normalizedBesselCoeff ν k| * ρ ^ (2 * k) * (p ^ (-(a + 2 * k)) * Gamma (a + 2 * k))
        = |normalizedBesselCoeff ν k * ρ ^ (2 * k) * (p ^ (-(a + 2 * k)) * Gamma (a + 2 * k))| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ ^ (2 * k)),
            abs_of_nonneg hG]
      _ = |K * (c k * (-(ρ / p) ^ 2) ^ k)| := by rw [hterm k]
      _ = K * (|c k| * |-(ρ / p) ^ 2| ^ k) := by rw [abs_mul, abs_mul, abs_of_nonneg hK0, abs_pow]
  have hsum : Summable fun k => ∫ r in Ioi (0 : ℝ), ‖F k r‖ := by
    simp only [hnorm]
    exact (summable_abs_ordinaryHypergeometric (a / 2) ((a + 1) / 2) hc hy).mul_left K
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  simp only [hval, hterm] at h
  have h2 := (hasSum_ordinaryHypergeometric (a / 2) ((a + 1) / 2) hc hy).mul_left K
  rw [h2.unique h]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : (0 : ℝ) < r := hr
  simp only [hF]
  rw [normalizedBessel, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [show a + 2 * (k : ℝ) - 1 = a - 1 + ((2 * k : ℕ) : ℝ) by push_cast; ring,
    rpow_add_natCast hr.ne', mul_pow, ← pow_mul, ← pow_mul]
  ring

/-! ### The Ferrers form for `p > 2ρ` -/

/-- The quadratic transformation followed by Pfaff's, at `z = −(1 − x)/(1 + x)`: for `ν > −1`
and `5/7 < x ≤ 1`, with `a = μ + ν + 1`,
`₂F₁(a/2, (a + 1)/2; ν + 1; −(1 − x²)/x²)
= (2x/(1 + x))^a ((1 + x)/2)^{μ+1} ₂F₁(−μ, μ + 1; ν + 1; (1 − x)/2)`. -/
theorem ordinaryHypergeometric_neg_one_sub_sq_div_sq (μ : ℝ) {ν : ℝ} (hν : -1 < ν) {x : ℝ}
    (hx : 5 / 7 < x) (hx1 : x ≤ 1) :
    ₂F₁ ((μ + ν + 1) / 2) ((μ + ν + 1 + 1) / 2) (ν + 1) (-((1 - x ^ 2) / x ^ 2)) =
      (2 * x / (1 + x)) ^ (μ + ν + 1) * ((1 + x) / 2) ^ (μ + 1) *
        ₂F₁ (-μ) (μ + 1) (ν + 1) ((1 - x) / 2) := by
  set a := μ + ν + 1 with ha
  have hc : ∀ n : ℕ, (n : ℝ) ≠ -(ν + 1) := ne_neg_nat_of_pos (by linarith)
  have hx0 : 0 < x := by linarith
  have h1x : 0 < 1 + x := by linarith
  set z := -((1 - x) / (1 + x)) with hz
  have hz6 : |z| < 1 / 6 := by
    rw [hz, abs_neg, abs_of_nonneg (div_nonneg (by linarith) h1x.le), div_lt_iff₀ h1x]
    linarith
  have hz2 : |z| < 1 / 2 := by linarith
  have h1z : 1 + z = 2 * x / (1 + x) := by
    rw [hz]
    field_simp
    ring
  have h1z' : 1 - z = 2 / (1 + x) := by
    rw [hz]
    field_simp
    ring
  have hw : 4 * z / (1 + z) ^ 2 = -((1 - x ^ 2) / x ^ 2) := by
    rw [h1z, hz]
    field_simp
    ring
  have hzz : z / (z - 1) = (1 - x) / 2 := by
    rw [hz]
    have : -((1 - x) / (1 + x)) - 1 = -(2 / (1 + x)) := by
      field_simp
      ring
    rw [this, neg_div_neg_eq]
    field_simp
  have hab : a - (μ + 1) + 1 = ν + 1 := by rw [ha]; ring
  have hq := ordinaryHypergeometric_quadratic a (μ + 1) (by rw [hab]; exact hc) hz6
  rw [hab, hw] at hq
  have hp := ordinaryHypergeometric_pfaff (μ + 1) a hc hz2
  rw [show ν + 1 - a = -μ by rw [ha]; ring, hzz, h1z'] at hp
  have h1zpos : 0 < 1 + z := by rw [h1z]; positivity
  have e : ₂F₁ (a / 2) ((a + 1) / 2) (ν + 1) (-((1 - x ^ 2) / x ^ 2)) =
      (1 + z) ^ a * ₂F₁ a (μ + 1) (ν + 1) z := by
    rw [hq, ← mul_assoc, ← rpow_add h1zpos, add_neg_cancel, rpow_zero, one_mul]
  rw [e, ordinaryHypergeometric_comm a, hp, ordinaryHypergeometric_comm (μ + 1), h1z,
    show (2 / (1 + x)) ^ (-(μ + 1)) = ((1 + x) / 2) ^ (μ + 1) by
      rw [rpow_neg (by positivity), ← inv_rpow (by positivity), inv_div]]
  ring

/-- The prefactors: for `p, ρ > 0`, `x = p/√(p² + ρ²)` and `a = μ + ν + 1`,
`(ρ/2)^ν p^{−a} (2x/(1 + x))^a ((1 + x)/2)^{μ+1} = (p² + ρ²)^{−(μ+1)/2} ((1 + x)/(1 − x))^{−ν/2}`,
the exponents compared through `log(1 + x) + log(1 − x) = 2 log ρ − log(p² + ρ²)`. -/
theorem rpow_mul_rpow_ferrers_prefactor (μ ν : ℝ) {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p) :
    (ρ / 2) ^ ν * p ^ (-(μ + ν + 1)) *
      ((2 * (p / √(p ^ 2 + ρ ^ 2)) / (1 + p / √(p ^ 2 + ρ ^ 2))) ^ (μ + ν + 1) *
        ((1 + p / √(p ^ 2 + ρ ^ 2)) / 2) ^ (μ + 1)) =
    (p ^ 2 + ρ ^ 2) ^ (-(μ + 1) / 2) *
      ((1 + p / √(p ^ 2 + ρ ^ 2)) / (1 - p / √(p ^ 2 + ρ ^ 2))) ^ (-ν / 2) := by
  have hS2 : √(p ^ 2 + ρ ^ 2) ^ 2 = p ^ 2 + ρ ^ 2 := sq_sqrt (by positivity)
  set S := √(p ^ 2 + ρ ^ 2) with hS
  have hS0 : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hpS : p < S := by nlinarith
  set x := p / S with hx
  have hx0 : 0 < x := div_pos hp hS0
  have hx1 : x < 1 := (div_lt_one hS0).mpr hpS
  have hu : 0 < 1 + x := by linarith
  have hv : 0 < 1 - x := by linarith
  have hrel : (1 + x) * (1 - x) = ρ ^ 2 / S ^ 2 := by
    rw [hx]
    field_simp
    linear_combination hS2
  have hlog : Real.log (1 + x) + Real.log (1 - x) = 2 * Real.log ρ - 2 * Real.log S := by
    rw [← Real.log_mul hu.ne' hv.ne', hrel, Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlx : Real.log x = Real.log p - Real.log S := Real.log_div hp.ne' hS0.ne'
  rw [rpow_def_of_pos (by positivity : (0 : ℝ) < ρ / 2), rpow_def_of_pos hp,
    rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * x / (1 + x)),
    rpow_def_of_pos (by positivity : (0 : ℝ) < (1 + x) / 2),
    rpow_def_of_pos (by positivity : (0 : ℝ) < p ^ 2 + ρ ^ 2),
    rpow_def_of_pos (by positivity : (0 : ℝ) < (1 + x) / (1 - x)),
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.log_div hρ.ne' two_ne_zero, Real.log_div (by positivity) hu.ne',
    Real.log_mul two_ne_zero hx0.ne', Real.log_div hu.ne' two_ne_zero, ← hS2, Real.log_pow,
    Real.log_div hu.ne' hv.ne', hlx]
  push_cast
  linear_combination (-ν / 2) * hlog

/-! ### Real-analyticity of the Laplace transform -/

/-- **The Laplace transform is real-analytic**: if `g` is continuous on `(0, ∞)` with
`|g(r)| ≤ C r^s`, `s > −1`, then `p ↦ ∫₀^∞ e^{−pr} g(r) dr` is real-analytic on `p > 0`, the
restriction of the holomorphic `q ↦ ∫₀^∞ e^{−qr} g(r) dr` on `Re q > 0` (differentiation under the
integral sign, dominated on `Re q > δ` by `C r^{s+1} e^{−δr}`). -/
theorem analyticOnNhd_laplace {g : ℝ → ℝ} {C s : ℝ} (hs : -1 < s) (hg : ContinuousOn g (Ioi 0))
    (hgb : ∀ r ∈ Ioi (0 : ℝ), |g r| ≤ C * r ^ s) :
    AnalyticOnNhd ℝ (fun p : ℝ => ∫ r in Ioi (0 : ℝ), Real.exp (-(p * r)) * g r) (Ioi 0) := by
  set L : ℂ → ℂ := fun q => ∫ r in Ioi (0 : ℝ), Complex.exp (-(q * r)) * (g r : ℂ) with hL
  set U : Set ℂ := {q | 0 < q.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hC : 0 ≤ C := by
    have := hgb 1 (by norm_num : (0 : ℝ) < 1)
    rw [one_rpow, mul_one] at this
    exact (abs_nonneg _).trans this
  have hmaj : ∀ {δ : ℝ} (t : ℝ), 0 < δ → -1 < t →
      Integrable (fun r : ℝ => C * (r ^ t * Real.exp (-(δ * r)))) (volume.restrict (Ioi 0)) :=
    fun t hδ ht => ((integrableOn_rpow_mul_exp_neg_mul (s := t + 1) (by linarith) hδ).congr_fun
      (fun r _ => by simp only [add_sub_cancel_right]) measurableSet_Ioi).const_mul C
  have hcont : ∀ q : ℂ, ContinuousOn (fun r : ℝ => Complex.exp (-(q * r)) * (g r : ℂ)) (Ioi 0) :=
    fun q => ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).neg)).continuousOn).mul
        (Complex.continuous_ofReal.comp_continuousOn hg)
  have hnorm : ∀ (q : ℂ) (r : ℝ), 0 < r →
      ‖Complex.exp (-(q * r)) * (g r : ℂ)‖ ≤ C * (r ^ s * Real.exp (-(q.re * r))) := by
    intro q r hr
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      show (-(q * (r : ℂ))).re = -(q.re * r) by simp]
    have := hgb r hr
    have := Real.exp_pos (-(q.re * r))
    nlinarith
  have hD : DifferentiableOn ℂ L U := by
    intro q₀ hq₀
    have hq₀' : 0 < q₀.re := hq₀
    set δ := q₀.re / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    have hre : ∀ q ∈ Metric.ball q₀ δ, δ < q.re := by
      intro q hq
      rw [Metric.mem_ball, dist_eq_norm] at hq
      have h1 := Complex.abs_re_le_norm (q - q₀)
      rw [Complex.sub_re] at h1
      linarith [neg_abs_le (q.re - q₀.re)]
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun q r => Complex.exp (-(q * r)) * (g r : ℂ))
      (F' := fun q r => -(r : ℂ) * (Complex.exp (-(q * r)) * (g r : ℂ)))
      (bound := fun r => C * (r ^ (s + 1) * Real.exp (-(δ * r))))
      (Metric.ball_mem_nhds q₀ hδ0)
      (Eventually.of_forall fun q => (hcont q).aestronglyMeasurable measurableSet_Ioi)
      (Integrable.mono' (hmaj s hq₀' hs) ((hcont q₀).aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr =>
          hnorm q₀ r hr)))
      (((Complex.continuous_ofReal.neg.continuousOn).mul (hcont q₀)).aestronglyMeasurable
        measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r (hr : 0 < r) q hq => by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le]
        have h1 := hnorm q r hr
        have h2 : Real.exp (-(q.re * r)) ≤ Real.exp (-(δ * r)) :=
          Real.exp_le_exp.mpr (by nlinarith [hre q hq])
        have h3 : r ^ (s + 1) = r * r ^ s := by rw [rpow_add_one hr.ne', mul_comm]
        rw [h3]
        have := rpow_pos_of_pos hr s
        calc r * ‖Complex.exp (-(q * r)) * (g r : ℂ)‖
            ≤ r * (C * (r ^ s * Real.exp (-(q.re * r)))) := by gcongr
          _ ≤ C * (r * r ^ s * Real.exp (-(δ * r))) := by
            have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C * (r * r ^ s))
            nlinarith))
      (hmaj (s + 1) hδ0 (by linarith))
      (Eventually.of_forall fun r q _ => by
        have h1 : HasDerivAt (fun q : ℂ => -(q * r)) (-(r : ℂ)) q := by
          exact (hasDerivAt_mul_const (r : ℂ)).neg
        convert h1.cexp.mul_const (g r : ℂ) using 1
        ring)
    exact h.2.differentiableAt.differentiableWithinAt
  have hA := hD.analyticOnNhd hUo
  intro p (hp : 0 < p)
  have hLr : (fun p : ℝ => ∫ r in Ioi (0 : ℝ), Real.exp (-(p * r)) * g r) =
      fun p : ℝ => (L p).re := by
    funext p
    simp only [hL]
    rw [show (fun r : ℝ => Complex.exp (-((p : ℂ) * r)) * (g r : ℂ)) =
        fun r : ℝ => ((Real.exp (-(p * r)) * g r : ℝ) : ℂ) by
      funext r
      push_cast
      rfl, integral_complex_ofReal, Complex.ofReal_re]
  rw [hLr]
  exact (hA (p : ℂ) (by simpa [hU] using hp)).re_ofReal

/-! ### The Laplace–Bessel integral in Ferrers form -/

/-- `r^μ J_ν(ρr) = (ρ/2)^ν r^{μ+ν} Λ_ν(ρ²r²)` for `ρ, r > 0`. -/
theorem rpow_mul_besselJ_eq (μ ν : ℝ) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    r ^ μ * besselJ ν (ρ * r) =
      (ρ / 2) ^ ν * (r ^ (μ + ν) * normalizedBessel ν (ρ ^ 2 * r ^ 2)) := by
  rw [besselJ_eq_rpow_mul_normalizedBessel ν (mul_pos hρ hr), show ρ * r / 2 = ρ / 2 * r by ring,
    mul_rpow (by positivity) hr.le, rpow_add hr, mul_pow]
  ring

/-- `0 < p/√(p² + ρ²) < 1` for `p, ρ > 0`. -/
theorem div_sqrt_mem_Ioo {p ρ : ℝ} (hp : 0 < p) (hρ : 0 < ρ) :
    p / √(p ^ 2 + ρ ^ 2) ∈ Ioo (0 : ℝ) 1 := by
  have hS0 : 0 < √(p ^ 2 + ρ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨div_pos hp hS0, (div_lt_one hS0).mpr ?_⟩
  rw [Real.lt_sqrt hp.le]
  nlinarith

/-- **The Laplace–Bessel integral in Ferrers form** [BDeSS04, §4, pp. 10–11]: for `ρ > 0`,
`ν ≥ −1/2` and `μ + ν > −1`,
`∫₀^∞ e^{−r} r^μ J_ν(ρr) dr = Γ(μ + ν + 1) (1 + ρ²)^{−(μ+1)/2} P_μ^{−ν}((1 + ρ²)^{−1/2})`. -/
theorem integral_exp_neg_mul_rpow_mul_besselJ {μ ν ρ : ℝ} (hν : -1 / 2 ≤ ν)
    (hμν : -1 < μ + ν) (hρ : 0 < ρ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ μ * besselJ ν (ρ * r) =
      Gamma (μ + ν + 1) * (1 + ρ ^ 2) ^ (-(μ + 1) / 2) *
        ferrersP μ (-ν) ((1 + ρ ^ 2) ^ (-(1 / 2 : ℝ))) := by
  set a := μ + ν + 1 with ha
  have ha0 : 0 < a := by linarith
  have hν1 : -1 < ν := by linarith
  set g : ℝ → ℝ := fun r => r ^ μ * besselJ ν (ρ * r) with hg
  have hgeq : ∀ r ∈ Ioi (0 : ℝ),
      g r = (ρ / 2) ^ ν * (r ^ (a - 1) * normalizedBessel ν (ρ ^ 2 * r ^ 2)) := fun r hr => by
    simp only [hg]
    rw [rpow_mul_besselJ_eq μ ν hρ hr, show a - 1 = μ + ν by rw [ha]; ring]
  have hgc : ContinuousOn g (Ioi 0) := by
    refine ContinuousOn.congr ?_ hgeq
    have hΛ := (contDiff_normalizedBessel hν1).continuous
    exact continuousOn_const.mul ((continuousOn_id.rpow_const fun r hr => Or.inl (ne_of_gt hr)).mul
      (hΛ.comp (by fun_prop)).continuousOn)
  have hgb : ∀ r ∈ Ioi (0 : ℝ), |g r| ≤ (ρ / 2) ^ ν * (Gamma (ν + 1))⁻¹ * r ^ (a - 1) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    rw [hgeq r hr, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (ρ / 2) ^ ν),
      abs_of_pos (rpow_pos_of_pos hr0 _)]
    have h1 := abs_normalizedBessel_le_inv_gamma hν (u := ρ ^ 2 * r ^ 2) (by positivity)
    have h2 := rpow_pos_of_pos hr0 (a - 1)
    have h3 : 0 < (ρ / 2) ^ ν := by positivity
    calc (ρ / 2) ^ ν * (r ^ (a - 1) * |normalizedBessel ν (ρ ^ 2 * r ^ 2)|)
        ≤ (ρ / 2) ^ ν * (r ^ (a - 1) * (Gamma (ν + 1))⁻¹) := by gcongr
      _ = _ := by ring
  set Lf : ℝ → ℝ := fun p => ∫ r in Ioi (0 : ℝ), Real.exp (-(p * r)) * g r with hLf
  have hLa : AnalyticOnNhd ℝ Lf (Ioi 0) :=
    analyticOnNhd_laplace (by linarith : -1 < a - 1) hgc hgb
  set X : ℝ → ℝ := fun p => p / √(p ^ 2 + ρ ^ 2) with hX
  set Gf : ℝ → ℝ := fun p => Gamma a * (p ^ 2 + ρ ^ 2) ^ (-(μ + 1) / 2) * ferrersP μ (-ν) (X p)
    with hGf
  have hGa : AnalyticOnNhd ℝ Gf (Ioi 0) := by
    intro p (hp : 0 < p)
    have hq : AnalyticAt ℝ (fun p : ℝ => p ^ 2 + ρ ^ 2) p := by fun_prop
    have hpos : 0 < p ^ 2 + ρ ^ 2 := by positivity
    have hXa : AnalyticAt ℝ X p := by
      have e : X = fun p : ℝ => p / (p ^ 2 + ρ ^ 2) ^ (1 / 2 : ℝ) := by
        funext p
        simp only [hX]
        rw [Real.sqrt_eq_rpow]
      rw [e]
      exact analyticAt_id.div (analyticAt_rpow_const_of_pos hq hpos _)
        (rpow_pos_of_pos hpos _).ne'
    have hXm := div_sqrt_mem_Ioo hp hρ
    have hF := analyticAt_ferrersP μ (μ := -ν) (ne_neg_nat_of_pos (by linarith))
      (x := X p) ⟨by linarith [hXm.1], hXm.2⟩
    exact (analyticAt_const.mul (analyticAt_rpow_const_of_pos hq hpos _)).mul (hF.comp hXa)
  have heq : ∀ p, 2 * ρ < p → Lf p = Gf p := by
    intro p hp
    have hp0 : 0 < p := by linarith
    have hS2 : √(p ^ 2 + ρ ^ 2) ^ 2 = p ^ 2 + ρ ^ 2 := sq_sqrt (by positivity)
    have hS0 : 0 < √(p ^ 2 + ρ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h1 : Lf p = (ρ / 2) ^ ν * (Gamma a * p ^ (-a) / Gamma (ν + 1) *
        ₂F₁ (a / 2) ((a + 1) / 2) (ν + 1) (-(ρ / p) ^ 2)) := by
      simp only [hLf]
      rw [← integral_exp_mul_rpow_mul_normalizedBessel hν1 ha0 hρ.le (by linarith),
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [hgeq r hr]
      ring
    have hXm := div_sqrt_mem_Ioo hp0 hρ
    have hx57 : 5 / 7 < X p := by
      simp only [hX]
      rw [lt_div_iff₀ hS0]
      nlinarith
    have hy : -(ρ / p) ^ 2 = -((1 - X p ^ 2) / X p ^ 2) := by
      simp only [hX]
      rw [div_pow ρ, div_pow p, hS2]
      field_simp
      ring
    have h2 := ordinaryHypergeometric_neg_one_sub_sq_div_sq μ hν1 hx57 hXm.2.le
    have hpre := rpow_mul_rpow_ferrers_prefactor μ ν hρ hp0
    rw [h1, hy, h2]
    simp only [hGf, ferrersP, hX]
    rw [show 1 - -ν = ν + 1 by ring]
    linear_combination (Gamma a / Gamma (ν + 1) *
      ₂F₁ (-μ) (μ + 1) (ν + 1) ((1 - p / √(p ^ 2 + ρ ^ 2)) / 2)) * hpre
  have hev : Lf =ᶠ[𝓝 (3 * ρ)] Gf := by
    filter_upwards [Ioi_mem_nhds (show 2 * ρ < 3 * ρ by linarith)] with p hp using heq p hp
  have h := hLa.eqOn_of_preconnected_of_eventuallyEq hGa isPreconnected_Ioi
    (show 3 * ρ ∈ Ioi (0 : ℝ) by simp only [mem_Ioi]; linarith) hev
    (show (1 : ℝ) ∈ Ioi 0 by norm_num)
  simp only [hLf, hGf, hX, hg, one_mul, one_pow] at h
  rw [show (1 + ρ ^ 2) ^ (-(1 / 2 : ℝ)) = 1 / √(1 + ρ ^ 2) by
    rw [Real.sqrt_eq_rpow, rpow_neg (by positivity), inv_eq_one_div], ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  ring

/-- **[BDeSS04, §4, p. 10]** with `μ = α + 2l + m/2`, `ν = m/2 − 1`, `α > −m`:
`∫₀^∞ e^{−r} r^{α+2l+m/2} J_{m/2−1}(rρ) dr
= Γ(α + 2l + m) (1 + ρ²)^{−(α+2l+m/2+1)/2} P_{α+2l+m/2}^{1−m/2}((1 + ρ²)^{−1/2})`. -/
theorem integral_exp_neg_mul_rpow_mul_besselJ_dim {m : ℕ} (hm : 1 ≤ m) (l : ℕ) {α : ℝ}
    (hα : -(m : ℝ) < α) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (α + 2 * l + m / 2) * besselJ (m / 2 - 1) (r * ρ) =
      Gamma (α + 2 * l + m) * (1 + ρ ^ 2) ^ (-(α + 2 * l + m / 2 + 1) / 2) *
        ferrersP (α + 2 * l + m / 2) (1 - m / 2) ((1 + ρ ^ 2) ^ (-(1 / 2 : ℝ))) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl := l.cast_nonneg (α := ℝ)
  have h := integral_exp_neg_mul_rpow_mul_besselJ (μ := α + 2 * l + m / 2) (ν := m / 2 - 1)
    (by linarith) (by linarith) hρ
  rw [show α + 2 * l + m / 2 + (m / 2 - 1) + 1 = α + 2 * l + m by ring,
    show -((m : ℝ) / 2 - 1) = 1 - m / 2 by ring] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [mul_comm r ρ]

/-- **[BDeSS04, §4, p. 11]** with `μ = α + 2l + m/2`, `ν = m/2`, `α > −m`:
`∫₀^∞ e^{−r} r^{α+2l+m/2} J_{m/2}(ρr) dr
= Γ(α + 2l + m + 1) (1 + ρ²)^{−(α+2l+m/2+1)/2} P_{α+2l+m/2}^{−m/2}((1 + ρ²)^{−1/2})`. -/
theorem integral_exp_neg_mul_rpow_mul_besselJ_dim_succ (m l : ℕ) {α : ℝ}
    (hα : -(m : ℝ) < α) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (α + 2 * l + m / 2) * besselJ (m / 2) (ρ * r) =
      Gamma (α + 2 * l + m + 1) * (1 + ρ ^ 2) ^ (-(α + 2 * l + m / 2 + 1) / 2) *
        ferrersP (α + 2 * l + m / 2) (-(m / 2)) ((1 + ρ ^ 2) ^ (-(1 / 2 : ℝ))) := by
  have hm' : (0 : ℝ) ≤ m := m.cast_nonneg
  have hl := l.cast_nonneg (α := ℝ)
  have h := integral_exp_neg_mul_rpow_mul_besselJ (μ := α + 2 * l + m / 2) (ν := m / 2)
    (by linarith) (by linarith) hρ
  rwa [show α + 2 * l + m / 2 + m / 2 + 1 = α + 2 * l + m + 1 by ring] at h

end ClassicalAnalysis
