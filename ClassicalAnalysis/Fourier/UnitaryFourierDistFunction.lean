/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.TemperedProduct

/-!
# The unitary Fourier transform of a tempered distribution given by a function

On a finite-dimensional real inner product space `V` of dimension `d`:

* `unitaryFourier_eq_smul_fourier_dilation` — `F φ = (2π)^{d/2} 𝓕[φ(2π ·)]` for Schwartz `φ`, `F` the
  unitary transform `(2π)^{−d/2} ∫ e^{−i⟨x, y⟩}` and `𝓕` mathlib's `∫ e^{−2πi⟨x, ξ⟩}`;
* `isFunctionDist_unitaryFourierDist` — **if `𝓕 T` is the function `g`, then `F T` is the function
  `(2π)^{−d/2} g(y/(2π))`**; for `g` homogeneous of degree `0` this is `(2π)^{−d/2} g`: the factor that
  the normalization `(2π)^{−d/2}` of the transform puts on the symbol of a convolution kernel
  ([BDeSS09b, §2.5, p. 21]).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform SchwartzMap Module Real
open scoped RealInnerProductSpace

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem two_pi_ne_zero_dilation : (2 * π : ℝ) ≠ 0 := by positivity

/-- **`F φ = (2π)^{d/2} 𝓕[φ(2π ·)]`**. -/
theorem unitaryFourier_eq_smul_fourier_dilation (φ : 𝓢(V, ℂ)) (y : V) :
    unitaryFourier V ℂ φ y =
      (((2 * π) ^ ((finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) * 𝓕 (schwartzDilation V ℂ (2 * π) two_pi_ne_zero_dilation φ) y := by
  rw [unitaryFourier_apply, SchwartzMap.fourier_coe, Real.fourier_eq']
  simp only [schwartzDilation_apply]
  have h := Measure.integral_comp_smul (volume : Measure V)
    (fun u : V => Complex.exp (-(Complex.I * ⟪u, y⟫)) • φ u) (2 * π)
  have hfun : (fun x : V => Complex.exp (↑(-2 * π * ⟪x, y⟫) * Complex.I) • φ ((2 * π) • x)) =
      fun x : V => Complex.exp (-(Complex.I * ⟪(2 * π) • x, y⟫)) • φ ((2 * π) • x) := by
    funext x
    rw [real_inner_smul_left]
    push_cast
    ring_nf
  rw [hfun, h, abs_of_pos (by positivity), Complex.real_smul, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]
  ring_nf

/-- **The unitary Fourier transform of a function distribution**: if `𝓕 T = g`, then
`F T = (2π)^{−d/2} g(y/(2π))`. -/
theorem isFunctionDist_unitaryFourierDist {T : 𝓢'(V, ℂ)} {g : V → ℂ} (h : IsFunctionDist (𝓕 T) g) :
    IsFunctionDist (unitaryFourierDist V ℂ T)
      (fun y => (((2 * π) ^ (-(finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) * g ((2 * π)⁻¹ • y)) := fun φ => by
  set c : ℝ := 2 * π
  have hc : 0 < c := by positivity
  set ψ := schwartzDilation V ℂ c two_pi_ne_zero_dilation φ
  have hψ : ∀ x, ψ x = φ (c • x) := fun x => rfl
  have hint := h.integrable ψ
  have hcomp : Integrable (fun y : V => g (c⁻¹ • y) * φ y) := by
    have := (hint.comp_smul (μ := (volume : Measure V)) (inv_ne_zero hc.ne'))
    simpa only [hψ, smul_smul, mul_inv_cancel₀ hc.ne', one_smul] using this
  refine ⟨by simpa only [mul_assoc] using hcomp.const_mul _, ?_⟩
  have hUF : unitaryFourier V ℂ φ = (((c ^ ((finrank ℝ V : ℝ) / 2) : ℝ) : ℂ)) • 𝓕 ψ :=
    SchwartzMap.ext fun y => by rw [unitaryFourier_eq_smul_fourier_dilation]; rfl
  rw [unitaryFourierDist_apply, hUF, map_smul, ← TemperedDistribution.fourier_apply, h.apply ψ, smul_eq_mul]
  have h2 := Measure.integral_comp_smul (volume : Measure V) (fun y : V => g (c⁻¹ • y) * φ y) c
  simp only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, ← hψ] at h2
  rw [h2, abs_of_pos (by positivity), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    ← integral_const_mul]
  simp only [mul_assoc]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_neg hc.le, ← Real.rpow_add hc]
  ring_nf

end ClassicalAnalysis
