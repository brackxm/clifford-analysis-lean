/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gegenbauer.GeneratingFunction

/-!
# `C_k^μ(1)` from the generating function

A second proof of `C_k^μ(1) = (2μ)_k / k!` [DLMF, Table 18.6.1] (`gegenbauerPolynomial_eval_one`,
`ClassicalAnalysis/SphericalHarmonics/Zonal.lean`, by induction on the recurrence), independent of it: at `t = 1` the
generating function of `ClassicalAnalysis/Gegenbauer/GeneratingFunction.lean` is `(1 − 2z + z²)^{−μ} = (1 − z)^{−2μ}`,
whose Taylor coefficients are mathlib's binomial ones, and power-series coefficients at `0` are
unique.  It checks the generating function against a value computed without it.
-/

@[expose] public section

noncomputable section

open scoped Nat

namespace CliffordAnalysis

open ClassicalAnalysis

open Polynomial

/-- **The value at `1`** [DLMF, Table 18.6.1]: `C_k^μ(1) = (2μ)_k / k!`, read off the generating
function, which at `t = 1` is `(1 − z)^{−2μ}`, by uniqueness of power-series coefficients.  The
statement of `gegenbauerPolynomial_eval_one`. -/
theorem gegenbauerPolynomial_eval_one_of_generatingFunction (μ : ℝ) (k : ℕ) :
    (gegenbauerPolynomial μ k).eval 1 = (ascPochhammer ℝ k).eval (2 * μ) / (k ! : ℝ) := by
  have h1 := (hasFPowerSeriesOnBall_gegenbauerGeneratingFunction_real μ
    (t := 1) (by norm_num)).hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (fun z : ℝ => 1 / (1 - 2 * 1 * z + z ^ 2) ^ μ)
      (FormalMultilinearSeries.ofScalars ℝ fun n => Ring.choose (2 * μ + n - 1) n) 0 := by
    refine (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (2 * μ)).hasFPowerSeriesAt.congr
      ?_
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with z hz
    rw [show (1 : ℝ) - 2 * 1 * z + z ^ 2 = (1 - z) ^ (2 : ℕ) by ring,
      ← Real.rpow_natCast_mul (by linarith [Set.mem_Iio.mp hz])]
    norm_num
  have h := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p k fun _ => 1)
    (h1.eq_formalMultilinearSeries h2)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at h
  rw [h, ringChoose_add_sub_one_eq_ascPochhammer]

end CliffordAnalysis
