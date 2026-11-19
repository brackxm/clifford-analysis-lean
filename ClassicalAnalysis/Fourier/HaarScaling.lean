/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scaling for an additive Haar measure

The change of variables `u = c ξ` for an additive Haar measure `μ` on a finite-dimensional real
normed space `V`, in the form used to pass between the Fourier transform
`F̂(u) = ∫ e^{−i⟨x, u⟩} F(x) dx` of [BDeSSqh, §5.3] and mathlib's
`𝓕 f(ξ) = ∫ e^{−2πi⟨x, ξ⟩} f(x) dx` (`u = 2πξ`).

## Main results

* `integral_eq_pow_smul_integral_comp_smul` — `∫ h(u) du = c^d ∫ h(c ξ) dξ` for `c > 0`,
  `d = dim V` (mathlib's `Measure.integral_comp_smul` solved for `∫ h`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- **`∫ h(u) du = c^d ∫ h(c ξ) dξ`** for `c > 0`, `d = dim V`, with no hypothesis on `h`. -/
theorem integral_eq_pow_smul_integral_comp_smul {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (h : V → H) {c : ℝ} (hc : 0 < c) :
    ∫ u, h u ∂μ = (c ^ finrank ℝ V) • ∫ ξ, h (c • ξ) ∂μ := by
  rw [Measure.integral_comp_smul, smul_smul, abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity),
    one_smul]

end ClassicalAnalysis
