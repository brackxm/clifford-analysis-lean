/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.PlaneRotation

/-!
# The unitary Fourier integral: boundedness and the inversion formula

[BDeSS09b, Chapter 1, p. 3] recalls, for the Fourier transform
`F[f](ω) = (2π)^{−d/2} ∫ e^{−i⟨x, ω⟩} f(x) dx` (`unitaryFourierIntegral`) of an integrable `f`:

* `norm_unitaryFourierIntegral_le` — the spectrum is bounded,
  `|F[f](ω)| ≤ (2π)^{−d/2} ∫ |f|` (its continuity is `continuous_unitaryFourierIntegral`);
* `unitaryFourierIntegral_inversion` — **the inversion formula**: for `f` continuous and
  integrable with `F[f]` integrable, `f(x) = (2π)^{−d/2} ∫ e^{i⟨ω, x⟩} F[f](ω) dω`, from mathlib's
  `Continuous.fourierInv_fourier_eq` by the substitution `ω = 2π ξ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Module
open scoped RealInnerProductSpace FourierTransform

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- **The spectrum is bounded**: `|F[f](y)| ≤ (2π)^{−d/2} ∫ |f|`. -/
theorem norm_unitaryFourierIntegral_le (f : V → H) (y : V) :
    ‖unitaryFourierIntegral f y‖ ≤ (2 * π) ^ (-(finrank ℝ V : ℝ) / 2) * ∫ x, ‖f x‖ := by
  rw [unitaryFourierIntegral_eq_fourier, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
  exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm f _)
    (Real.rpow_pos_of_pos (by positivity) _).le

/-- **The inversion formula** for the unitary Fourier integral: for `f` continuous and integrable
with `F[f]` integrable, `f(x) = (2π)^{−d/2} ∫ e^{i⟨y, x⟩} F[f](y) dy`. -/
theorem unitaryFourierIntegral_inversion [CompleteSpace H] {f : V → H} (hc : Continuous f)
    (hf : Integrable f) (hF : Integrable (unitaryFourierIntegral f)) (x : V) :
    ((2 * π) ^ (-(finrank ℝ V : ℝ) / 2) : ℝ) •
        ∫ y, Complex.exp (Complex.I * ⟪y, x⟫) • unitaryFourierIntegral f y = f x := by
  set c : ℝ := (2 * π) ^ (-(finrank ℝ V : ℝ) / 2) with hc_def
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have hcpos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  -- `𝓕 f` is integrable
  have hFf : Integrable (𝓕 f) := by
    have h := (hF.comp_smul h2π).smul (c⁻¹ : ℝ)
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.smul_apply, unitaryFourierIntegral_eq_fourier, smul_smul, inv_mul_cancel₀ h2π,
      one_smul, ← hc_def, inv_mul_cancel₀ hcpos.ne']
  have hinv := congrFun (hc.fourierInv_fourier_eq hf hFf) x
  rw [Real.fourierInv_eq'] at hinv
  -- substitute `y = 2π z`
  have hsub := Measure.integral_comp_smul (μ := (volume : Measure V))
    (fun y => Complex.exp (Complex.I * ⟪y, x⟫) • unitaryFourierIntegral f y) (2 * π)
  have hpt : ∀ z : V, Complex.exp (Complex.I * ⟪(2 * π) • z, x⟫) •
      unitaryFourierIntegral f ((2 * π) • z) =
        c • (Complex.exp ((↑(2 * π * ⟪z, x⟫) * Complex.I)) • 𝓕 f z) := fun z => by
    rw [unitaryFourierIntegral_eq_fourier, smul_smul, inv_mul_cancel₀ h2π, one_smul,
      real_inner_smul_left, smul_comm]
    congr 2
    push_cast
    ring_nf
  simp_rw [hpt] at hsub
  rw [integral_smul, hinv] at hsub
  have hpow : |((2 * π) ^ finrank ℝ V)⁻¹| = c * c := by
    rw [abs_of_pos (by positivity), hc_def, ← Real.rpow_add (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_neg (by positivity)]
    congr 1
    ring
  rw [hpow] at hsub
  have hc2 : c * c ≠ 0 := by positivity
  have : ∫ y, Complex.exp (Complex.I * ⟪y, x⟫) • unitaryFourierIntegral f y = c⁻¹ • f x := by
    have h' := congrArg (fun v => (c * c)⁻¹ • v) hsub
    simp only [smul_smul, inv_mul_cancel₀ hc2, one_smul] at h'
    rw [← h']
    congr 1
    field_simp
  rw [this, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]

end ClassicalAnalysis
