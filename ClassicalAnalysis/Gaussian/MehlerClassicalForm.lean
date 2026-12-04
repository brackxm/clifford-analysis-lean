/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.FractionalFourier

/-!
# Mehler's formula in its classical normalization

`hasSum_physHermite_mehler_classical` — **Mehler's formula** as [BDeSS09b, §3.2, p. 25] prints it,
`∑ₙ wⁿ Hₙ(ξ)Hₙ(x)/(2ⁿ n!) = exp((2xξw − w²(ξ² + x²))/(1 − w²))/√(1 − w²)`, pointwise for `|w| < 1`:
the form `hasSum_physHermite_mehler` of `ClassicalAnalysis/Gaussian/FractionalFourier.lean` multiplied
by `√π`, the principal square root splitting as `√(π(1 − w²)) = √π √(1 − w²)`.

Classical (Mehler 1866). See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

/-- `√(π z) = √π √z` for the principal square roots. -/
theorem cpow_half_pi_mul (z : ℂ) :
    ((Real.pi : ℂ) * z) ^ (1 / 2 : ℂ) = ((√Real.pi : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) := by
  have harg : (Real.pi : ℂ).arg + z.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le, zero_add]
    exact Complex.arg_mem_Ioc z
  rw [Complex.mul_cpow harg, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
  norm_num

/-- **Mehler's formula**, `|w| < 1`: `∑ₙ wⁿ Hₙ(ξ) Hₙ(x)/(2ⁿ n!) =
exp((2xξw − w²(ξ² + x²))/(1 − w²))/√(1 − w²)`, pointwise. -/
theorem hasSum_physHermite_mehler_classical {w : ℂ} (hw : ‖w‖ < 1) (ξ x : ℝ) :
    HasSum (fun n => w ^ n * (physHermite n ξ * physHermite n x : ℝ) / ((2 ^ n * n.factorial : ℝ) : ℂ))
      (Complex.exp ((2 * x * ξ * w - w ^ 2 * (ξ ^ 2 + x ^ 2)) / (1 - w ^ 2)) / (1 - w ^ 2) ^ (1 / 2 : ℂ)) := by
  have hπ : ((√Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h := (hasSum_physHermite_mehler hw ξ x).mul_left ((√Real.pi : ℝ) : ℂ)
  rw [cpow_half_pi_mul] at h
  convert h using 1
  · funext n
    have : ((2 ^ n * n.factorial : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    push_cast at this ⊢
    field_simp
  · field_simp

end ClassicalAnalysis
