/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The Laplace transform of `ρⁿ` at a complex argument

`integral_pow_mul_cexp_neg_mul_Ioi` — **`𝓛[ρⁿ](z) = ∫₀^∞ ρⁿ e^{−zρ} dρ = n!/z^{n+1}`** for
`Re z > 0` (mathlib has the real case `integral_rpow_mul_exp_neg_mul_Ioi`), by induction through
integration by parts; with `n = m − 1` it is the `𝓛[ρ^{m−1}] = Γ(m)/z^m` of [BDKD10, §2.4].

Clifford-free.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Real

namespace ClassicalAnalysis

private theorem norm_ofReal_pow_mul_cexp_neg_mul {z : ℂ} (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖(ρ : ℂ) ^ n * Complex.exp (-z * ρ)‖ = ρ ^ (n : ℝ) * Real.exp (-z.re * ρ ^ (1 : ℝ)) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ, Complex.norm_exp,
    Real.rpow_natCast, Real.rpow_one]
  simp

/-- `ρⁿ e^{−zρ}` is integrable on `(0, ∞)`, `Re z > 0`. -/
theorem integrableOn_pow_mul_cexp_neg_mul {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    IntegrableOn (fun ρ : ℝ => (ρ : ℂ) ^ n * Complex.exp (-z * ρ)) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_rpow_mul_exp_neg_mul_rpow (s := n) (p := 1) (by
    have := n.cast_nonneg (α := ℝ); linarith) one_pos hz) (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun ρ hρ => ?_)
  rw [norm_ofReal_pow_mul_cexp_neg_mul n (le_of_lt hρ)]

/-- `ρⁿ e^{−zρ} → 0` as `ρ → ∞`, `Re z > 0`. -/
theorem tendsto_pow_mul_cexp_neg_mul_atTop {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    Tendsto (fun ρ : ℝ => (ρ : ℂ) ^ n * Complex.exp (-z * ρ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) z.re hz).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with ρ hρ
  rw [norm_ofReal_pow_mul_cexp_neg_mul n hρ, Real.rpow_one]

/-- **The Laplace transform of `ρⁿ`**: `∫₀^∞ ρⁿ e^{−zρ} dρ = n!/z^{n+1}`, `Re z > 0`. -/
theorem integral_pow_mul_cexp_neg_mul_Ioi {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ n * Complex.exp (-z * ρ) = n.factorial / z ^ (n + 1) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  induction n with
  | zero =>
    have h := integral_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [h]
    simp [neg_div_neg_eq]
  | succ n ih =>
    set v : ℝ → ℂ := fun ρ => -Complex.exp (-z * ρ) / z
    have hv : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivAt v (Complex.exp (-z * ρ)) ρ := fun ρ _ => by
      have h1 : HasDerivAt (fun w : ℂ => Complex.exp (-z * w)) (Complex.exp (-z * ρ) * (-z))
          (ρ : ℂ) := by
        simpa using ((hasDerivAt_id (ρ : ℂ)).const_mul (-z)).cexp
      have h2 := (h1.comp_ofReal).neg.div_const z
      convert h2 using 1
      field_simp
    have hu : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivAt (fun ρ : ℝ => (ρ : ℂ) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (ρ : ℂ) ^ n) ρ := fun ρ _ => by
      simpa using (hasDerivAt_pow (n + 1) (ρ : ℂ)).comp_ofReal
    have hint : IntegrableOn (fun ρ : ℝ => (((n + 1 : ℕ) : ℂ) * (ρ : ℂ) ^ n) * v ρ) (Ioi 0) := by
      refine IntegrableOn.congr_fun ((integrableOn_pow_mul_cexp_neg_mul hz n).const_mul
        (-(((n + 1 : ℕ) : ℂ)) / z)) (fun ρ _ => ?_) measurableSet_Ioi
      simp only [v]; ring
    have h0 : Tendsto (fun ρ : ℝ => (ρ : ℂ) ^ (n + 1) * v ρ) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun ρ : ℝ => (ρ : ℂ) ^ (n + 1) * v ρ := by fun_prop
      simpa [v] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hinf : Tendsto (fun ρ : ℝ => (ρ : ℂ) ^ (n + 1) * v ρ) atTop (𝓝 0) := by
      have := (tendsto_pow_mul_cexp_neg_mul_atTop hz (n + 1)).mul_const (-1 / z)
      rw [zero_mul] at this
      refine this.congr fun ρ => ?_
      simp only [v]; ring
    have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv
      (integrableOn_pow_mul_cexp_neg_mul hz (n + 1)) hint h0 hinf
    rw [h, sub_zero, zero_sub]
    have e : ∫ ρ in Ioi (0 : ℝ), ((n + 1 : ℕ) : ℂ) * (ρ : ℂ) ^ n * v ρ =
        -(((n + 1 : ℕ) : ℂ) / z) * ∫ ρ in Ioi (0 : ℝ), (ρ : ℂ) ^ n * Complex.exp (-z * ρ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
      simp only [v]; ring
    rw [e, ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring

end ClassicalAnalysis
