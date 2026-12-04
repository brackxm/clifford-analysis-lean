/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.GaborFilters

/-!
# Amplitude normalized Gabor filters and the printed sine transfer function in the angular frequency

[BDeSS09b, §5.3.1] writes the transfer function of the complex Gabor filter for the amplitude normalized
Gaussian, `N = 1/(√(2π)σ)`, both in the frequency `u` and in the angular frequency `ξ = 2πu`, and prints
the transfer functions of the real Gabor filters in the angular frequency without the factor `i` of the
sine filter (as [BDeSS06e, §5.1.2] does in the frequency `u`).

## Main results

* `gaborFourier_complexGabor_normalized` — `H(u) = (1/√(2π)) e^{−2π²σ²(u − u*)²}`;
* `gaborFourier_complexGabor_angular_normalized` — `H(ξ) = (1/√(2π)) e^{−σ²(ξ − ξ*)²/2}`;
* `gaborFourier_sinGabor_angular_printed` — the printed
  `H_s(ξ) = (Nσ/2)(e^{−σ²(ξ+ξ*)²/2} − e^{−σ²(ξ−ξ*)²/2})` is false.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Complex

namespace ClassicalAnalysis

/-- **The transfer function of the amplitude normalized complex Gabor filter**, `N = 1/(√(2π)σ)`:
`H(u) = (1/√(2π)) e^{−2π²σ²(u − u*)²}`. -/
theorem gaborFourier_complexGabor_normalized {σ : ℝ} (hσ : 0 < σ) (u₀ u : ℝ) :
    gaborFourier (complexGabor (1 / (√(2 * π) * σ)) σ u₀) u =
      (((√(2 * π))⁻¹ * Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u - u₀) ^ 2)) : ℝ) : ℂ) := by
  rw [gaborFourier_complexGabor hσ]
  congr 2
  field_simp

/-- **The same in the angular frequency** `ξ = 2πu`, `ξ* = 2πu*`: `H(ξ) = (1/√(2π)) e^{−σ²(ξ − ξ*)²/2}`. -/
theorem gaborFourier_complexGabor_angular_normalized {σ : ℝ} (hσ : 0 < σ) (y₀ y : ℝ) :
    gaborFourier (complexGabor (1 / (√(2 * π) * σ)) σ (y₀ / (2 * π))) (y / (2 * π)) =
      (((√(2 * π))⁻¹ * Real.exp (-(σ ^ 2 * (y - y₀) ^ 2 / 2)) : ℝ) : ℂ) := by
  rw [(gaborFourier_angular hσ _ y₀ y).1]
  congr 2
  field_simp

/-- **The printed transfer function of the sine Gabor filter in the angular frequency**,
`H_s(ξ) = (Nσ/2)(e^{−σ²(ξ+ξ*)²/2} − e^{−σ²(ξ−ξ*)²/2})`, without the factor `i`, is false
(`N = σ = 1`, `ξ = ξ* = 1`: the transform is purely imaginary, the printed value a nonzero real). -/
theorem gaborFourier_sinGabor_angular_printed :
    ¬ ∀ N σ y₀ y : ℝ, 0 < σ →
      gaborFourier (fun x => (sinGabor N σ (y₀ / (2 * π)) x : ℂ)) (y / (2 * π)) =
        ((N * σ / 2 * (Real.exp (-(σ ^ 2 * (y + y₀) ^ 2 / 2)) -
          Real.exp (-(σ ^ 2 * (y - y₀) ^ 2 / 2))) : ℝ) : ℂ) := by
  intro h
  have h1 := h 1 1 1 1 one_pos
  rw [(gaborFourier_angular one_pos 1 1 1).2.2] at h1
  have h2 := congrArg Complex.re h1
  simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, zero_mul,
    sub_zero, mul_zero] at h2
  have hE : Real.exp (-((1 : ℝ) ^ 2 * (1 + 1) ^ 2 / 2)) < Real.exp (-((1 : ℝ) ^ 2 * (1 - 1) ^ 2 / 2)) :=
    Real.exp_lt_exp.2 (by norm_num)
  linarith

end ClassicalAnalysis
