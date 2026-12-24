/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Complex.Liouville

/-!
# The derivatives of `exp(z²/2)/z` away from the origin

For `|z| ≥ R > 0`, the Cauchy estimate on the circle of radius `ρ = R/(2(1 + |z|))` gives

`|(exp(w²/2)/w)⁽ᵛ⁾(z)| ≤ ν! (2/R) e^{R/2 + R²/8} e^{Re(z²)/2} (2(1 + |z|)/R)ᵛ`

(`norm_iteratedDeriv_exp_half_sq_div_le`): the derivatives grow like `|exp(z²/2)|` times a
polynomial in `|z|`. Used for the Gaussian fundamental solution of [PS09, Proposition 3].
-/

@[expose] public section

noncomputable section

open Complex Metric

namespace ClassicalAnalysis

/-- `exp(z²/2)/z`. -/
def expHalfSqDiv (z : ℂ) : ℂ := Complex.exp (z ^ 2 / 2) / z

theorem differentiableAt_expHalfSqDiv {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℂ expHalfSqDiv z := by
  unfold expHalfSqDiv; fun_prop (disch := exact hz)

/-- **The Cauchy estimate for `exp(z²/2)/z`**: for `|z| ≥ R > 0`,
`|(exp(w²/2)/w)⁽ᵛ⁾(z)| ≤ ν! (2/R) e^{R/2 + R²/8} e^{Re(z²)/2} (2(1 + |z|)/R)ᵛ`. -/
theorem norm_iteratedDeriv_exp_half_sq_div_le {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : R ≤ ‖z‖)
    (ν : ℕ) :
    ‖iteratedDeriv ν expHalfSqDiv z‖ ≤ ν.factorial * (2 / R * Real.exp (R / 2 + R ^ 2 / 8) *
      Real.exp ((z ^ 2).re / 2)) * (2 * (1 + ‖z‖) / R) ^ ν := by
  set ρ := R / (2 * (1 + ‖z‖)) with hρ
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hρ0 : 0 < ρ := by positivity
  have hρR : ρ ≤ R / 2 := by
    rw [hρ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hρz : ρ * (2 * ‖z‖) ≤ R := by
    rw [hρ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have hfar : ∀ w ∈ closedBall z ρ, R / 2 ≤ ‖w‖ := fun w hw => by
    have := norm_sub_norm_le z w
    rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub] at hw
    linarith
  have hcont : DiffContOnCl ℂ expHalfSqDiv (ball z ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z hρ0.ne']
    intro w hw
    have := hfar w hw
    exact (differentiableAt_expHalfSqDiv (by
      intro h; rw [h, norm_zero] at this; linarith)).differentiableWithinAt
  have hbound : ∀ w ∈ sphere z ρ, ‖expHalfSqDiv w‖ ≤
      2 / R * Real.exp (R / 2 + R ^ 2 / 8) * Real.exp ((z ^ 2).re / 2) := fun w hw => by
    have hwR := hfar w (sphere_subset_closedBall hw)
    have hwz : ‖w - z‖ = ρ := by rw [← dist_eq_norm]; exact hw
    have hre : (w ^ 2).re ≤ (z ^ 2).re + ρ * (2 * ‖z‖ + ρ) := by
      have e : w ^ 2 = z ^ 2 + (w - z) * (w + z) := by ring
      have h1 : ((w - z) * (w + z)).re ≤ ‖(w - z) * (w + z)‖ := re_le_norm _
      have h2 : ‖w + z‖ ≤ 2 * ‖z‖ + ρ := by
        calc ‖w + z‖ = ‖(w - z) + 2 * z‖ := by ring_nf
          _ ≤ ‖w - z‖ + ‖2 * z‖ := norm_add_le _ _
          _ = 2 * ‖z‖ + ρ := by rw [hwz, norm_mul]; simp; ring
      rw [e, add_re]
      have : ‖(w - z) * (w + z)‖ ≤ ρ * (2 * ‖z‖ + ρ) := by
        rw [norm_mul, hwz]; exact mul_le_mul_of_nonneg_left h2 hρ0.le
      linarith
    rw [expHalfSqDiv, norm_div, Complex.norm_exp, div_re, show ((2 : ℂ)).re = 2 by norm_num,
      show ((2 : ℂ)).im = 0 by norm_num, normSq_ofNat]
    simp only [mul_zero, zero_div, add_zero]
    rw [show (w ^ 2).re * 2 / (2 * 2) = (w ^ 2).re / 2 by ring]
    have hexp : Real.exp ((w ^ 2).re / 2) ≤
        Real.exp (R / 2 + R ^ 2 / 8) * Real.exp ((z ^ 2).re / 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    calc Real.exp ((w ^ 2).re / 2) / ‖w‖
        ≤ Real.exp ((w ^ 2).re / 2) / (R / 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hwR
      _ ≤ Real.exp (R / 2 + R ^ 2 / 8) * Real.exp ((z ^ 2).re / 2) / (R / 2) :=
          div_le_div_of_nonneg_right hexp (by positivity)
      _ = _ := by rw [div_div_eq_mul_div]; ring
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le ν hρ0 hcont hbound
  calc ‖iteratedDeriv ν expHalfSqDiv z‖
      ≤ ν.factorial * (2 / R * Real.exp (R / 2 + R ^ 2 / 8) * Real.exp ((z ^ 2).re / 2)) / ρ ^ ν := h
    _ = _ := by rw [hρ, div_pow, div_div_eq_mul_div, mul_div_assoc, div_pow]

end ClassicalAnalysis
