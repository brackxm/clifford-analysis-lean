/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.MehlerKernel
public import ClassicalAnalysis.Gaussian.HermiteSchwartzPointwise


/-!
# The oscillator semigroup is ultracontractive

With Mehler's kernel (`ClassicalAnalysis/Gaussian/MehlerKernel.lean`), `(e^{−tH} F)(x) = ∑ₖ e^{−(2k+1)t} ⟪hₖ, F⟫/‖hₖ‖² hₖ(x)`
almost everywhere, and `|hₖ(x)| ≤ √(k + 2) ‖hₖ‖` (`ClassicalAnalysis/Gaussian/HermiteSchwartzPointwise.lean`):

* `summable_exp_mul_sqrt` — `∑ₖ e^{−(2k+1)t} √(k + 2) < ∞` for `t > 0`;
* `ae_abs_oscillatorSemigroup_le` — **ultracontractivity**: `|(e^{−tH} F)(x)| ≤ Kₜ ‖F‖₂` for almost
  every `x`, `Kₜ = ∑ₖ e^{−(2k+1)t} √(k + 2)`; `e^{−tH}` maps `L²(ℝ)` boundedly into `L^∞(ℝ)`.

Classical; the sharp constant `(2π sinh 2t)^{−1/2}`, from `∫ Mₜ(x, y)² dy = M₂ₜ(x, x)`, is not
formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology

namespace ClassicalAnalysis

theorem summable_exp_mul_sqrt {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ => rexp (-((2 * k + 1) * t)) * √(k + 2) := by
  have hq : ‖rexp (-(2 * t))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.2 (by linarith)
  have h := ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).add
    ((summable_geometric_of_norm_lt_one hq).mul_left 2)).mul_left (rexp (-t))
  refine h.of_nonneg_of_le (fun k => by positivity) fun k => ?_
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have e : rexp (-((2 * k + 1) * t)) = rexp (-t) * rexp (-(2 * t)) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hs : √((k : ℝ) + 2) ≤ k + 2 := by
    calc √((k : ℝ) + 2) ≤ √(((k : ℝ) + 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = k + 2 := Real.sqrt_sq (by positivity)
  rw [e, pow_one]
  have hq0 : 0 ≤ rexp (-t) * rexp (-(2 * t)) ^ k := by positivity
  calc rexp (-t) * rexp (-(2 * t)) ^ k * √((k : ℝ) + 2)
      ≤ rexp (-t) * rexp (-(2 * t)) ^ k * (k + 2) := mul_le_mul_of_nonneg_left hs hq0
    _ = _ := by ring

/-- **The oscillator semigroup is ultracontractive**: for `t > 0` and `F ∈ L²(ℝ)`,
`|(e^{−tH} F)(x)| ≤ Kₜ ‖F‖₂` for almost every `x`, `Kₜ = ∑ₖ e^{−(2k+1)t} √(k + 2)`, from Mehler's
kernel and `hₖ(x)² ≤ (k + 2) √π 2ᵏ k!`. -/
theorem ae_abs_oscillatorSemigroup_le {t : ℝ} (ht : 0 < t) (F : Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ x ∂(volume : Measure ℝ), |(oscillatorSemigroup t F : ℝ → ℝ) x| ≤
      (∑' k : ℕ, rexp (-((2 * k + 1) * t)) * √(k + 2)) * ‖F‖ := by
  filter_upwards [oscillatorSemigroup_ae_eq_integral_mehlerKernel ht F] with x hx
  rw [hx]
  have h := hasSum_integral_mehlerKernel_mul ht F x
  have hb : ∀ k : ℕ, ‖rexp (-((2 * k + 1) * t)) * (inner ℝ (hermiteLpR k) F / ‖hermiteLpR k‖ ^ 2) *
      hermiteFunction k x‖ ≤ rexp (-((2 * k + 1) * t)) * √(k + 2) * ‖F‖ := fun k => by
    have hN : 0 < √π * 2 ^ k * k.factorial := by positivity
    have hn := norm_hermiteLpR_sq k
    have hnpos : 0 < ‖hermiteLpR k‖ := norm_pos_iff.2 (hermiteLpR_ne_zero k)
    have habs : |hermiteFunction k x| ≤ √(k + 2) * ‖hermiteLpR k‖ := by
      rw [← Real.sqrt_sq hnpos.le, ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs, hn]
      exact Real.sqrt_le_sqrt (sq_hermiteFunction_le k x)
    have hin := abs_real_inner_le_norm (hermiteLpR k) F
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : (0 : ℝ) < ‖hermiteLpR k‖ ^ 2)]
    calc rexp (-((2 * k + 1) * t)) * (|inner ℝ (hermiteLpR k) F| / ‖hermiteLpR k‖ ^ 2) *
          |hermiteFunction k x|
        ≤ rexp (-((2 * k + 1) * t)) * (‖hermiteLpR k‖ * ‖F‖ / ‖hermiteLpR k‖ ^ 2) *
          (√(k + 2) * ‖hermiteLpR k‖) := by gcongr
      _ = rexp (-((2 * k + 1) * t)) * √(k + 2) * ‖F‖ := by
          field_simp
  have hg := ((summable_exp_mul_sqrt ht).hasSum.mul_right ‖F‖)
  exact h.norm_le_of_bounded hg hb

end ClassicalAnalysis
