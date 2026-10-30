/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.HermiteFunctions
public import Mathlib.Probability.Distributions.Gaussian.Real
public import CliffordAnalysis.Analysis.Gaussian.HarmonicOscillator


/-!
# The Hermite polynomials and the Gaussian measure

For mathlib's probabilists' Hermite polynomials `Heₙ` (`Polynomial.hermite`):

* `derivative_derivative_hermite_sub` — **Hermite's differential equation**
  `Heₙ″ − X Heₙ′ + n Heₙ = 0`, from `Heₙ₊₁′ = (n + 1) Heₙ` (`derivative_hermite_succ`) and
  mathlib's recurrence;
* `integral_aeval_hermite_mul_aeval_hermite_mul_exp` — **orthogonality**,
  `∫ Heⱼ Heₖ e^{−x²/2} dx = √(2π) k! δⱼₖ`, from that of the Hermite functions of
  `Analysis/Gaussian/HermiteFunctions.lean` by `x = √2 y`;
* `integral_aeval_hermite_mul_aeval_hermite_gaussianReal` — for the standard Gaussian measure `γ`
  (mathlib's `gaussianReal 0 1`), **`∫ Heⱼ Heₖ dγ = k! δⱼₖ`**.
* `ae_eq_zero_of_integral_aeval_hermite_mul_eq_zero` — **completeness in `L²(γ)`**: `F ∈ L²(γ)`
  with `∫ Heₖ F dγ = 0` for every `k` vanishes `γ`-a.e., by the completeness of the Hermite
  functions in `L²(ℝ)` (`Analysis/Gaussian/HarmonicOscillator.lean`) applied to `F(√2 y) e^{−y²/2}`; with
  the orthogonality, the `Heₖ/√k!` are a complete orthonormal system of `L²(γ)`.

Classical; mathlib has neither the differential equation nor the orthogonality nor the completeness.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial Real ProbabilityTheory

namespace CliffordAnalysis

/-- **Hermite's differential equation** `Heₙ″ − X Heₙ′ + n Heₙ = 0`. -/
theorem derivative_derivative_hermite_sub (n : ℕ) :
    derivative (derivative (hermite n)) - X * derivative (hermite n) + (n : ℤ[X]) * hermite n = 0 := by
  rcases n with _ | m
  · simp
  · rw [derivative_hermite_succ, derivative_mul, derivative_natCast, zero_mul, zero_add,
      hermite_succ m]
    push_cast
    ring

/-- **The orthogonality of the Hermite polynomials**:
`∫ Heⱼ(x) Heₖ(x) e^{−x²/2} dx = √(2π) k! δⱼₖ`, from that of the Hermite functions by `x = √2 y`. -/
theorem integral_aeval_hermite_mul_aeval_hermite_mul_exp (j k : ℕ) :
    ∫ x, aeval x (hermite j) * aeval x (hermite k) * rexp (-(x ^ 2) / 2) =
      if j = k then √(2 * π) * k.factorial else 0 := by
  set g : ℝ → ℝ := fun x => aeval x (hermite j) * aeval x (hermite k) * rexp (-(x ^ 2) / 2)
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hcomp : ∫ y, g (√2 * y) = (√2)⁻¹ * ∫ x, g x := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 h2), smul_eq_mul]
  have hfun : ∀ y, hermiteFunction j y * hermiteFunction k y = √2 ^ (j + k) * g (√2 * y) := fun y => by
    simp only [hermiteFunction, g, pow_add]
    rw [mul_pow, hsq, show -(2 * y ^ 2) / 2 = -(y ^ 2) / 2 + -(y ^ 2) / 2 by ring, Real.exp_add]
    ring
  have hI := integral_hermiteFunction_mul j k
  simp_rw [hfun] at hI
  rw [integral_const_mul, hcomp] at hI
  have hpos : (0 : ℝ) < √2 ^ (j + k) * (√2)⁻¹ := by positivity
  have hI' : ∫ x, g x = (if j = k then √π * 2 ^ k * k.factorial else 0) / (√2 ^ (j + k) * (√2)⁻¹) := by
    rw [← hI]; field_simp
  change ∫ x, g x = _
  rw [hI']
  split_ifs with hjk
  · subst hjk
    rw [← two_mul, pow_mul, hsq, Real.sqrt_mul zero_le_two]
    field_simp
  · simp

/-- **The Hermite polynomials are orthogonal for the standard Gaussian measure**:
`∫ Heⱼ Heₖ dγ = k! δⱼₖ`. -/
theorem integral_aeval_hermite_mul_aeval_hermite_gaussianReal (j k : ℕ) :
    ∫ x, aeval x (hermite j) * aeval x (hermite k) ∂(gaussianReal 0 1) =
      if j = k then (k.factorial : ℝ) else 0 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h := integral_aeval_hermite_mul_aeval_hermite_mul_exp j k
  have hpi : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have : ∫ x, gaussianPDFReal 0 1 x • (aeval x (hermite j) * aeval x (hermite k)) =
      (√(2 * π))⁻¹ * ∫ x, aeval x (hermite j) * aeval x (hermite k) * rexp (-(x ^ 2) / 2) := by
    rw [← integral_const_mul]
    congr 1; funext x
    simp [gaussianPDFReal, smul_eq_mul]
    ring
  rw [this, h]
  split_ifs
  · field_simp
  · simp

/-! ## Completeness -/

theorem gaussianPDFReal_zero_one (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * rexp (-(x ^ 2) / 2) := by
  simp [gaussianPDFReal]

theorem quasiMeasurePreserving_const_mul {r : ℝ} (hr : r ≠ 0) :
    QuasiMeasurePreserving (fun y : ℝ => r * y) volume volume :=
  Measure.quasiMeasurePreserving_smul volume hr

/-- **The Hermite polynomials are complete in `L²(γ)`**: an `F ∈ L²(γ)`, `γ` the standard Gaussian
measure, with `∫ Heₖ F dγ = 0` for every `k` vanishes `γ`-almost everywhere, through the Hermite
functions and `G(y) = F(√2 y) e^{−y²/2}`. -/
theorem ae_eq_zero_of_integral_aeval_hermite_mul_eq_zero {F : ℝ → ℝ}
    (hF : MemLp F 2 (gaussianReal 0 1))
    (h : ∀ k, ∫ x, aeval x (hermite k) * F x ∂(gaussianReal 0 1) = 0) :
    F =ᵐ[gaussianReal 0 1] 0 := by
  have hac := gaussianReal_absolutelyContinuous 0 (one_ne_zero (α := NNReal))
  have hac' := gaussianReal_absolutelyContinuous' 0 (one_ne_zero (α := NNReal))
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hFm : AEStronglyMeasurable F volume := hF.aestronglyMeasurable.mono_ac hac'
  have hint : Integrable (fun x => rexp (-(x ^ 2) / 2) * F x ^ 2) volume := by
    have h1 := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).1 hF
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    refine (h1.const_mul (√(2 * π))).congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [smul_eq_mul, gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      gaussianPDFReal_zero_one]
    have : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    field_simp
  set G : ℝ → ℝ := fun y => F (√2 * y) * rexp (-(y ^ 2) / 2)
  have hGm : AEStronglyMeasurable G volume :=
    (hFm.comp_quasiMeasurePreserving (quasiMeasurePreserving_const_mul h2)).mul
      (by fun_prop : Continuous fun y : ℝ => rexp (-(y ^ 2) / 2)).aestronglyMeasurable
  have hG : MemLp G 2 volume := by
    rw [memLp_two_iff_integrable_sq hGm]
    refine (hint.comp_mul_left' h2).congr (ae_of_all _ fun y => ?_)
    simp only [G, mul_pow]
    rw [← Real.exp_nat_mul, hsq]
    push_cast
    ring_nf
  have hzero : hG.toLp G = 0 := eq_zero_of_inner_hermiteLpR fun k => by
    rw [inner_hermiteLpR_toLp]
    have e : ∀ y, hermiteFunction k y * G y = √2 ^ k *
        (fun x => aeval x (hermite k) * F x * rexp (-(x ^ 2) / 2)) (√2 * y) := fun y => by
      simp only [hermiteFunction, G]
      rw [mul_pow, hsq, show -(2 * y ^ 2) / 2 = -(y ^ 2) / 2 + -(y ^ 2) / 2 by ring, Real.exp_add]
      ring
    simp_rw [e]
    have hc := Measure.integral_comp_mul_left
      (fun x => aeval x (hermite k) * F x * rexp (-(x ^ 2) / 2)) √2
    rw [integral_const_mul, hc]
    have hk := h k
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at hk
    have : ∫ x, aeval x (hermite k) * F x * rexp (-(x ^ 2) / 2) =
        √(2 * π) * ∫ x, gaussianPDFReal 0 1 x • (aeval x (hermite k) * F x) := by
      rw [← integral_const_mul]
      congr 1; funext x
      rw [gaussianPDFReal_zero_one, smul_eq_mul]
      have : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.2 (by positivity)
      field_simp
    rw [this, hk]
    simp
  have hG0 : G =ᵐ[volume] 0 := by
    have h1 := hG.coeFn_toLp
    rw [hzero] at h1
    filter_upwards [h1, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with y hy1 hy2
    rw [← hy1, hy2]
  have hF0 : (fun y => F (√2 * y)) =ᵐ[volume] 0 := hG0.mono fun y hy => by
    simp only [G, Pi.zero_apply] at hy ⊢
    exact (mul_eq_zero.1 hy).resolve_right (Real.exp_ne_zero _)
  have hF1 : F =ᵐ[volume] 0 := by
    have := (quasiMeasurePreserving_const_mul (inv_ne_zero h2)).ae_eq_comp hF0
    refine this.mono fun x hx => ?_
    simpa [← mul_assoc, mul_inv_cancel₀ h2] using hx
  exact hac hF1

end CliffordAnalysis
