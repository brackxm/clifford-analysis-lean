/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.GaborFilters
public import ClassicalAnalysis.Gaussian.HermiteAsymptotics
public import ClassicalAnalysis.Gaussian.GaussianSchwartz

/-!
# One-dimensional Gaussian derivative filters

The derivatives `D_n = dⁿ/dxⁿ (N e^{−ax²})` of the Gaussian on the line, as [BDeSS06e, §§3.1, 4.1, 6] uses them:

* `gaussDeriv N a n` — `D_n`; `gaussDeriv_eq` — `D_n(x) = (−1)ⁿ N (√a)ⁿ Hₙ(√a x) e^{−ax²}`;
* `integral_gauss_amplitude`, `integral_gauss_energy`, `integral_sq_mul_gauss_amplitude` — the amplitude and
  energy normalizations `N₁ = √(a/π)`, `N₂ = (2a/π)^{1/4}`, and the variance `σ²` of `N₁ e^{−x²/(2σ²)}`;
* `unitaryFourierIntegral_gaussDeriv` — `F[D_n](y) = (iy)ⁿ F[D_0](y) = N/√(2a) (iy)ⁿ e^{−y²/(4a)}`, through the
  Gaussian as a Schwartz function and `F[∂f] = iy F[f]`;
* `gaussDeriv_scale`, `integral_abs_gaussDeriv_amplitude`, `sqrt_integral_sq_gaussDeriv_energy` — with
  `a = 1/(2σ²)`, `D_n(x) = N σ^{−n} D_n^{(1)}(x/σ)`, so `‖D_n‖₁ = c σ^{−n}` for the amplitude and
  `‖D_n‖₂ = c σ^{−n}` for the energy normalized Gaussian;
* `cgdFilterOdd`, `cgdFilterEven` — the complex Gaussian derivative filters `D_{2s} + ikσ D_{2s+1}` and
  `D_{2s} − ikσ^{−1} D_{2s−1}`, and their Fourier transforms;
* `unitaryFourierIntegral_hermiteFilter` — the Fourier transform of Martens' Hermite filter,
  `F[d_n^σ](y) = σⁿ/√(2ⁿ n!) (iy)ⁿ (2π)^{−1/2} e^{−σ²y²/4}`;
* `unitaryFourierIntegral_hermiteFunction` — `F[hₖ] = (−i)ᵏ hₖ`; `spreadSq_hermiteFunction` — the spreads
  `(2k + 1)/2` of the Hermite functions;
* `abs_gaussDeriv_two_mul_sub_le`, `abs_gaussDeriv_two_mul_add_one_sub_le` — with `a = 1/σ_h²`,
  `D_{2s}(x) ≈ κ e^{−x²/(2σ_h²)} cos(√(4s+1) x/σ_h)` and `D_{2s+1}(x) ≈ κ′ e^{−x²/(2σ_h²)} sin(√(4s+3) x/σ_h)`
  up to `O(s^{−1/4})`, from the Hermite asymptotics;
* `exists_sinGabor_approx_gaussDeriv_one` — `D_1` is approximated in `L²` arbitrarily well by sine Gabor filters
  of the same scale.

Classical. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Complex SchwartzMap
open scoped RealInnerProductSpace ContDiff
open LineDeriv

namespace ClassicalAnalysis

/-- **The Gaussian derivatives** `D_n(x) = dⁿ/dxⁿ (N e^{−ax²})`. -/
def gaussDeriv (N a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv n (fun y => N * Real.exp (-a * y ^ 2)) x

/-- **`D_n(x) = (−1)ⁿ N (√a)ⁿ Hₙ(√a x) e^{−ax²}`**. -/
theorem gaussDeriv_eq {a : ℝ} (ha : 0 ≤ a) (N : ℝ) (n : ℕ) (x : ℝ) :
    gaussDeriv N a n x =
      (-1) ^ n * N * √a ^ n * physHermite n (√a * x) * Real.exp (-a * x ^ 2) := by
  have hf : (fun y : ℝ => Real.exp (-a * y ^ 2)) = fun y => (fun u : ℝ => Real.exp (-u ^ 2)) (√a * y) := by
    funext y; congr 1; rw [mul_pow, Real.sq_sqrt ha]; ring
  rw [gaussDeriv, iteratedDeriv_const_mul_field, hf,
    congrFun (iteratedDeriv_comp_const_mul (f := fun u : ℝ => Real.exp (-u ^ 2)) (by fun_prop) √a) x,
    iteratedDeriv_exp_neg_sq,
    mul_pow, Real.sq_sqrt ha]
  ring_nf

theorem contDiff_gauss (N a : ℝ) : ContDiff ℝ ∞ fun y : ℝ => N * Real.exp (-a * y ^ 2) := by fun_prop

/-! ### Normalizations -/

/-- **Amplitude normalization**: `∫ √(a/π) e^{−ax²} dx = 1`. -/
theorem integral_gauss_amplitude {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, √(a / π) * Real.exp (-a * x ^ 2) = 1 := by
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity)]
  rw [show a / π * (π / a) = 1 by field_simp, Real.sqrt_one]

/-- **Energy normalization**: `∫ ((2a/π)^{1/4} e^{−ax²})² dx = 1`. -/
theorem integral_gauss_energy {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, ((2 * a / π) ^ (1 / 4 : ℝ) * Real.exp (-a * x ^ 2)) ^ 2 = 1 := by
  have hc : ((2 * a / π) ^ (1 / 4 : ℝ)) ^ 2 = √(2 * a / π) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]; norm_num
  have he : ∀ x : ℝ, Real.exp (-a * x ^ 2) ^ 2 = Real.exp (-(2 * a) * x ^ 2) := by
    intro x; rw [← Real.exp_nat_mul]; ring_nf
  have e : (fun x : ℝ => ((2 * a / π) ^ (1 / 4 : ℝ) * Real.exp (-a * x ^ 2)) ^ 2) =
      fun x => √(2 * a / π) * Real.exp (-(2 * a) * x ^ 2) := by
    funext x; rw [mul_pow, hc, he]
  rw [e]
  exact integral_gauss_amplitude (a := 2 * a) (by positivity)

/-- With `a = 1/(2σ²)` the amplitude normalized Gaussian `N₁ e^{−ax²}`, `N₁ = √(a/π)`, has variance `σ²`. -/
theorem integral_sq_mul_gauss_amplitude {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, x ^ 2 * (√((2 * σ ^ 2)⁻¹ / π) * Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ 2)) = σ ^ 2 := by
  have ha : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have e : (fun x : ℝ => x ^ 2 * (√((2 * σ ^ 2)⁻¹ / π) * Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ 2))) =
      fun x => √((2 * σ ^ 2)⁻¹ / π) * (x ^ 2 * Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ 2)) := by
    funext x; ring
  rw [e, integral_const_mul, integral_sq_mul_exp_neg_mul_sq ha, ← mul_div_assoc,
    ← Real.sqrt_mul (by positivity)]
  rw [show (2 * σ ^ 2)⁻¹ / π * (π / (2 * σ ^ 2)⁻¹) = 1 by field_simp, Real.sqrt_one]
  field_simp

/-! ### The Fourier transform -/

/-- The Gaussian `N e^{−ax²}` as a complex Schwartz function. -/
def gaussLineSchwartz (N : ℝ) {a : ℝ} (ha : 0 < a) : 𝓢(ℝ, ℂ) :=
  (N : ℂ) • schwartzDilation ℝ ℂ √(2 * a) (Real.sqrt_pos.2 (by positivity)).ne'
    ((gaussianSchwartz ℝ).postcompCLM Complex.ofRealCLM)

theorem gaussLineSchwartz_apply (N : ℝ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    gaussLineSchwartz N ha x = ((N * Real.exp (-a * x ^ 2) : ℝ) : ℂ) := by
  simp only [gaussLineSchwartz, smul_apply, schwartzDilation_apply, postcompCLM_apply,
    gaussianSchwartz_apply, smul_eq_mul, Complex.ofRealCLM_apply, Real.norm_eq_abs, sq_abs]
  push_cast
  congr 2
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast; ring

/-- The `n`-th derivative of the Schwartz Gaussian is `D_n`. -/
theorem iterate_lineDerivOp_gaussLineSchwartz (N : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ) :
    ((fun φ : 𝓢(ℝ, ℂ) => ∂_{(1 : ℝ)} φ)^[n] (gaussLineSchwartz N ha)) x = (gaussDeriv N a n x : ℂ) := by
  induction n generalizing x with
  | zero => simp [gaussLineSchwartz_apply, gaussDeriv]
  | succ n ih =>
    rw [Function.iterate_succ_apply', lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
    have hf : ⇑((fun φ : 𝓢(ℝ, ℂ) => ∂_{(1 : ℝ)} φ)^[n] (gaussLineSchwartz N ha)) =
        fun y => (gaussDeriv N a n y : ℂ) := funext ih
    rw [hf, gaussDeriv, iteratedDeriv_succ]
    have hd : Differentiable ℝ (iteratedDeriv n fun y => N * Real.exp (-a * y ^ 2)) :=
      (contDiff_gauss N a).differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_top _)
    exact ((hd x).hasDerivAt.ofReal_comp).deriv

/-- **The Fourier transform of the Gaussian derivatives**:
`F[D_n](y) = (iy)ⁿ F[D_0](y) = N/√(2a) (iy)ⁿ e^{−y²/(4a)}`. -/
theorem unitaryFourierIntegral_gaussDeriv (N : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ) (y : ℝ) :
    unitaryFourierIntegral (fun x => (gaussDeriv N a n x : ℂ)) y =
      (I * y) ^ n * ((N / √(2 * a) * Real.exp (-y ^ 2 / (4 * a)) : ℝ) : ℂ) := by
  have hfun : (fun x => (gaussDeriv N a n x : ℂ)) =
      ⇑((fun φ : 𝓢(ℝ, ℂ) => ∂_{(1 : ℝ)} φ)^[n] (gaussLineSchwartz N ha)) :=
    funext fun x => (iterate_lineDerivOp_gaussLineSchwartz N ha n x).symm
  rw [hfun, ← unitaryFourier_eq_integral]
  have hu : (fun y : ℝ => ((⟪y, (1 : ℝ)⟫ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have key : ∀ k : ℕ, unitaryFourier ℝ ℂ ((fun φ : 𝓢(ℝ, ℂ) => ∂_{(1 : ℝ)} φ)^[k] (gaussLineSchwartz N ha)) y =
      (I * y) ^ k * unitaryFourier ℝ ℂ (gaussLineSchwartz N ha) y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', unitaryFourier_lineDerivOp, smul_apply, smulLeftCLM_apply_apply hu,
        ih, Real.inner_apply, mul_one, smul_eq_mul, smul_eq_mul, pow_succ]
      ring
  rw [key, unitaryFourier_eq_integral]
  congr 1
  have hσ : 0 < 1 / √(2 * a) := by positivity
  have h := unitaryFourierIntegral_complexGabor_line hσ N 0 y
  have e1 : (fun x : ℝ => ((N * Real.exp (-x ^ 2 / (2 * (1 / √(2 * a)) ^ 2)) : ℝ) : ℂ) *
      cexp ((0 * x : ℝ) * I)) = ⇑(gaussLineSchwartz N ha) := by
    funext x
    rw [gaussLineSchwartz_apply, zero_mul, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    congr 3
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [e1] at h
  rw [h]
  congr 2
  · rw [one_div]; ring
  · rw [sub_zero, div_pow, Real.sq_sqrt (by positivity)]; field_simp; ring_nf

/-! ### The dependence on `σ` -/

/-- With `a = 1/(2σ²)`: `D_n(x) = N σ^{−n} D_n^{(1)}(x/σ)`, `D_n^{(1)}` the derivative of `e^{−x²/2}`. -/
theorem gaussDeriv_scale {σ : ℝ} (hσ : 0 < σ) (N : ℝ) (n : ℕ) (x : ℝ) :
    gaussDeriv N (1 / (2 * σ ^ 2)) n x = N * σ⁻¹ ^ n * gaussDeriv 1 (1 / 2) n (x / σ) := by
  rw [gaussDeriv_eq (by positivity), gaussDeriv_eq (by positivity)]
  have h1 : √(1 / (2 * σ ^ 2)) = √(1 / 2) * σ⁻¹ := by
    rw [show 1 / (2 * σ ^ 2) = 1 / 2 * (σ⁻¹) ^ 2 by field_simp,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
  rw [h1]
  have e : √(1 / 2) * σ⁻¹ * x = √(1 / 2) * (x / σ) := by ring
  rw [e]
  have e2 : Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2) = Real.exp (-(1 / 2) * (x / σ) ^ 2) := by
    congr 1; field_simp
  rw [e2]
  ring

theorem integrable_gaussDeriv {a : ℝ} (ha : 0 < a) (N : ℝ) (n : ℕ) :
    Integrable (gaussDeriv N a n) := by
  have h := ((fun φ : 𝓢(ℝ, ℂ) => ∂_{(1 : ℝ)} φ)^[n] (gaussLineSchwartz N ha)).integrable (μ := volume)
  have hre := h.re
  refine hre.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [RCLike.re_to_complex, iterate_lineDerivOp_gaussLineSchwartz, Complex.ofReal_re]

theorem integrable_gaussDeriv_complex {a : ℝ} (ha : 0 < a) (N : ℝ) (n : ℕ) :
    Integrable fun x => (gaussDeriv N a n x : ℂ) :=
  (integrable_gaussDeriv ha N n).ofReal

theorem memLp_gaussDeriv {a : ℝ} (ha : 0 < a) (N : ℝ) (n : ℕ) :
    MemLp (gaussDeriv N a n) 2 := by
  have h := ((fun φ : 𝓢(ℝ, ℂ) => ∂_{(1 : ℝ)} φ)^[n] (gaussLineSchwartz N ha)).memLp 2 (μ := volume)
  have hre := h.re
  refine hre.congr_norm (by
    have := (contDiff_gauss N a).continuous_iteratedDeriv n (by exact_mod_cast le_top)
    exact this.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  simp only [RCLike.re_to_complex, iterate_lineDerivOp_gaussLineSchwartz, Complex.ofReal_re]

/-- **`‖D_n‖₁ = c σ^{−n}`** for the amplitude normalized Gaussian `N₁ = 1/(√(2π)σ)`, `a = 1/(2σ²)`. -/
theorem integral_abs_gaussDeriv_amplitude (n : ℕ) :
    ∃ c : ℝ, ∀ σ : ℝ, 0 < σ →
      ∫ x, |gaussDeriv (1 / (√(2 * π) * σ)) (1 / (2 * σ ^ 2)) n x| = c * σ⁻¹ ^ n := by
  refine ⟨(1 / √(2 * π)) * ∫ t, |gaussDeriv 1 (1 / 2) n t|, fun σ hσ => ?_⟩
  simp_rw [gaussDeriv_scale hσ, abs_mul]
  rw [integral_const_mul, Measure.integral_comp_div (fun t => |gaussDeriv 1 (1 / 2) n t|), smul_eq_mul]
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity), abs_of_pos hσ]
  have : 0 < √(2 * π) := by positivity
  field_simp

/-- **`‖D_n‖₂ = c σ^{−n}`** for the energy normalized Gaussian `N₂ = (1/(πσ²))^{1/4}`, `a = 1/(2σ²)`. -/
theorem sqrt_integral_sq_gaussDeriv_energy (n : ℕ) :
    ∃ c : ℝ, ∀ σ : ℝ, 0 < σ →
      √(∫ x, gaussDeriv ((1 / (π * σ ^ 2)) ^ (1 / 4 : ℝ)) (1 / (2 * σ ^ 2)) n x ^ 2) = c * σ⁻¹ ^ n := by
  refine ⟨√((1 / π) ^ (1 / 2 : ℝ) * ∫ t, gaussDeriv 1 (1 / 2) n t ^ 2), fun σ hσ => ?_⟩
  simp_rw [gaussDeriv_scale hσ, mul_pow]
  rw [integral_const_mul, Measure.integral_comp_div (fun t => gaussDeriv 1 (1 / 2) n t ^ 2),
    abs_of_pos hσ, smul_eq_mul]
  have hN : ((1 / (π * σ ^ 2)) ^ (1 / 4 : ℝ)) ^ 2 = (1 / π) ^ (1 / 2 : ℝ) * σ⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show 1 / (π * σ ^ 2) = (1 / π) * (σ⁻¹) ^ (2 : ℝ) by rw [Real.rpow_two]; field_simp,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hN]
  have e : (1 / π) ^ (1 / 2 : ℝ) * σ⁻¹ * (σ⁻¹ ^ n) ^ 2 * (σ * ∫ t, gaussDeriv 1 (1 / 2) n t ^ 2) =
      ((1 / π) ^ (1 / 2 : ℝ) * ∫ t, gaussDeriv 1 (1 / 2) n t ^ 2) * (σ⁻¹ ^ n) ^ 2 := by
    field_simp
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-! ### Complex Gaussian derivative filters -/

/-- **The complex Gaussian derivative filter with the odd part of higher order**:
`F(x) = D_{2s}(x) + ikσ D_{2s+1}(x)`. -/
def cgdFilterOdd (N σ k : ℝ) (s : ℕ) (x : ℝ) : ℂ :=
  (gaussDeriv N (1 / (2 * σ ^ 2)) (2 * s) x : ℂ) +
    I * (k * σ : ℝ) * (gaussDeriv N (1 / (2 * σ ^ 2)) (2 * s + 1) x : ℂ)

/-- **The complex Gaussian derivative filter with the even part of higher order**:
`F(x) = D_{2s}(x) − ikσ^{−1} D_{2s−1}(x)`, `s ≥ 1`, written with `2s = 2t + 2`. -/
def cgdFilterEven (N σ k : ℝ) (t : ℕ) (x : ℝ) : ℂ :=
  (gaussDeriv N (1 / (2 * σ ^ 2)) (2 * t + 2) x : ℂ) -
    I * (k * σ⁻¹ : ℝ) * (gaussDeriv N (1 / (2 * σ ^ 2)) (2 * t + 1) x : ℂ)

theorem unitaryFourierIntegral_add_mul {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (c : ℂ) (y : ℝ) :
    unitaryFourierIntegral (fun x => f x + c * g x) y =
      unitaryFourierIntegral f y + c * unitaryFourierIntegral g y := by
  simp only [unitaryFourierIntegral]
  have i1 := integrable_cexp_inner_smul hf y
  have i2 := (integrable_cexp_inner_smul hg y).const_mul c
  have e : (fun x : ℝ => cexp (-(I * ⟪x, y⟫)) • (f x + c * g x)) =
      fun x => cexp (-(I * ⟪x, y⟫)) • f x + c * (cexp (-(I * ⟪x, y⟫)) • g x) := by
    funext x; simp only [smul_eq_mul]; ring
  rw [e, integral_add i1 i2, integral_const_mul, smul_add]
  simp only [Complex.real_smul]
  ring

/-- **The Fourier transform of `D_{2s} + ikσD_{2s+1}`**: `(iy)^{2s}(1 − kσy) F[D_0](y)`. -/
theorem unitaryFourierIntegral_cgdFilterOdd {σ : ℝ} (hσ : 0 < σ) (N k : ℝ) (s : ℕ) (y : ℝ) :
    unitaryFourierIntegral (cgdFilterOdd N σ k s) y =
      (I * y) ^ (2 * s) * (1 - k * σ * y) *
        unitaryFourierIntegral (fun x => (gaussDeriv N (1 / (2 * σ ^ 2)) 0 x : ℂ)) y := by
  have ha : 0 < 1 / (2 * σ ^ 2) := by positivity
  unfold cgdFilterOdd
  have hadd := unitaryFourierIntegral_add_mul (integrable_gaussDeriv_complex ha N (2 * s))
    (integrable_gaussDeriv_complex ha N (2 * s + 1)) (I * (k * σ : ℝ)) y
  rw [hadd]
  rw [unitaryFourierIntegral_gaussDeriv N ha,
    unitaryFourierIntegral_gaussDeriv N ha, unitaryFourierIntegral_gaussDeriv N ha]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **The Fourier transform of `D_{2s} − ikσ^{−1}D_{2s−1}`**: `(iy)^{2s−1} i(y − k/σ) F[D_0](y)`. -/
theorem unitaryFourierIntegral_cgdFilterEven {σ : ℝ} (hσ : 0 < σ) (N k : ℝ) (t : ℕ) (y : ℝ) :
    unitaryFourierIntegral (cgdFilterEven N σ k t) y =
      (I * y) ^ (2 * t + 1) * (I * (y - k / σ)) *
        unitaryFourierIntegral (fun x => (gaussDeriv N (1 / (2 * σ ^ 2)) 0 x : ℂ)) y := by
  have ha : 0 < 1 / (2 * σ ^ 2) := by positivity
  unfold cgdFilterEven
  simp only [sub_eq_add_neg]
  have e : (fun x => (gaussDeriv N (1 / (2 * σ ^ 2)) (2 * t + 2) x : ℂ) +
      -(I * (k * σ⁻¹ : ℝ) * (gaussDeriv N (1 / (2 * σ ^ 2)) (2 * t + 1) x : ℂ))) =
      fun x => (gaussDeriv N (1 / (2 * σ ^ 2)) (2 * t + 2) x : ℂ) +
        (-(I * (k * σ⁻¹ : ℝ))) * (gaussDeriv N (1 / (2 * σ ^ 2)) (2 * t + 1) x : ℂ) := by
    funext x; ring
  have hadd := unitaryFourierIntegral_add_mul (integrable_gaussDeriv_complex ha N (2 * t + 2))
    (integrable_gaussDeriv_complex ha N (2 * t + 1)) (-(I * (k * σ⁻¹ : ℝ))) y
  rw [e]
  rw [hadd]
  rw [unitaryFourierIntegral_gaussDeriv N ha,
    unitaryFourierIntegral_gaussDeriv N ha, unitaryFourierIntegral_gaussDeriv N ha]
  push_cast
  ring_nf

/-! ### Martens' Hermite filters and the Hermite functions -/

/-- The Hermite filter is the Gaussian derivative with `N = 1/(σ√π)`, `a = 1/σ²`, up to `σⁿ/√(2ⁿ n!)`. -/
theorem hermiteFilter_eq_gaussDeriv {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    hermiteFilter σ n x = σ ^ n / √(2 ^ n * (n.factorial : ℝ)) * gaussDeriv (1 / (σ * √π)) (1 / σ ^ 2) n x := by
  have hg : (fun y : ℝ => 1 / (σ * √π) * Real.exp (-y ^ 2 / σ ^ 2)) =
      fun y => 1 / (σ * √π) * Real.exp (-(1 / σ ^ 2) * y ^ 2) := by
    funext t; congr 2; field_simp
  rw [hermiteFilter_eq_iteratedDeriv hσ, hg, gaussDeriv]

/-- **The Fourier transform of the Hermite filter**:
`F[d_n^σ](y) = σⁿ/√(2ⁿ n!) (iy)ⁿ (2π)^{−1/2} e^{−σ²y²/4}`. -/
theorem unitaryFourierIntegral_hermiteFilter {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (y : ℝ) :
    unitaryFourierIntegral (fun x => (hermiteFilter σ n x : ℂ)) y =
      ((σ ^ n / √(2 ^ n * (n.factorial : ℝ)) : ℝ) : ℂ) * (I * y) ^ n *
        (((√(2 * π))⁻¹ * Real.exp (-(σ ^ 2 * y ^ 2) / 4) : ℝ) : ℂ) := by
  have ha : 0 < 1 / σ ^ 2 := by positivity
  have hfun : (fun x => (hermiteFilter σ n x : ℂ)) = fun x =>
      ((σ ^ n / √(2 ^ n * (n.factorial : ℝ)) : ℝ) : ℂ) * (gaussDeriv (1 / (σ * √π)) (1 / σ ^ 2) n x : ℂ) := by
    funext x
    rw [hermiteFilter_eq_gaussDeriv hσ]
    push_cast; ring
  rw [hfun]
  have hlin : unitaryFourierIntegral (fun x => ((σ ^ n / √(2 ^ n * (n.factorial : ℝ)) : ℝ) : ℂ) *
      (gaussDeriv (1 / (σ * √π)) (1 / σ ^ 2) n x : ℂ)) y = ((σ ^ n / √(2 ^ n * (n.factorial : ℝ)) : ℝ) : ℂ) *
      unitaryFourierIntegral (fun x => (gaussDeriv (1 / (σ * √π)) (1 / σ ^ 2) n x : ℂ)) y := by
    simp only [unitaryFourierIntegral, smul_eq_mul]
    rw [show (fun x : ℝ => cexp (-(I * ⟪x, y⟫)) * (((σ ^ n / √(2 ^ n * (n.factorial : ℝ)) : ℝ) : ℂ) *
      (gaussDeriv (1 / (σ * √π)) (1 / σ ^ 2) n x : ℂ))) = fun x =>
      ((σ ^ n / √(2 ^ n * (n.factorial : ℝ)) : ℝ) : ℂ) * (cexp (-(I * ⟪x, y⟫)) *
        (gaussDeriv (1 / (σ * √π)) (1 / σ ^ 2) n x : ℂ)) by funext x; ring, integral_const_mul]
    simp only [Complex.real_smul]; ring
  rw [hlin, unitaryFourierIntegral_gaussDeriv _ ha]
  have hs : √(2 * (1 / σ ^ 2)) = √2 / σ := by
    rw [show 2 * (1 / σ ^ 2) = 2 * (σ⁻¹) ^ 2 by field_simp, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by positivity)]; ring
  have h2 : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) π
  have : 0 < √π := Real.sqrt_pos.2 pi_pos
  have : 0 < √(2 : ℝ) := by positivity
  have r1 : 1 / (σ * √π) / (√2 / σ) = (√(2 * π))⁻¹ := by rw [h2]; field_simp
  have r2 : -y ^ 2 / (4 * (1 / σ ^ 2)) = -(σ ^ 2 * y ^ 2) / 4 := by field_simp
  rw [hs, r1, r2]
  ring

/-- **The Fourier transform of the Hermite functions**: `F[hₖ] = (−i)ᵏ hₖ`, the unitary transform. -/
theorem unitaryFourierIntegral_hermiteFunction (k : ℕ) (y : ℝ) :
    unitaryFourierIntegral (fun x => (hermiteFunction k x : ℂ)) y = (-I) ^ k * (hermiteFunction k y : ℂ) := by
  rw [unitaryFourierIntegral_eq_fourier, fourier_hermiteFunction, Module.finrank_self]
  have h2 : ((2 * π) ^ (-((1 : ℕ) : ℝ) / 2) : ℝ) = (√(2 * π))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; norm_num
  rw [h2]
  simp only [Complex.real_smul, smul_eq_mul]
  have : 0 < √(2 * π) := by positivity
  have e : 2 * π * ((2 * π)⁻¹ * y) = y := by field_simp
  rw [e]
  push_cast
  field_simp

/-- **The spreads of the Hermite functions**: `Δx² = (2k + 1)/2` for `hₖ`, and the same for `F[hₖ]`. -/
theorem spreadSq_hermiteFunction (k : ℕ) :
    spreadSq (fun x => (hermiteFunction k x : ℂ)) 1 0 = (2 * k + 1) / 2 ∧
      spreadSq (unitaryFourierIntegral fun x => (hermiteFunction k x : ℂ)) 1 0 = (2 * k + 1) / 2 := by
  have hnorm : ∀ x, ‖(hermiteFunction k x : ℂ)‖ ^ 2 = hermiteFunction k x ^ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnormF : ∀ y, ‖unitaryFourierIntegral (fun x => (hermiteFunction k x : ℂ)) y‖ ^ 2 =
      hermiteFunction k y ^ 2 := fun y => by
    rw [unitaryFourierIntegral_hermiteFunction, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow,
      one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 := integral_hermiteFunction_mul k k
  rw [ite_eq_left rfl] at h1
  simp only [← sq] at h1
  have h2 := integral_sq_mul_hermiteFunction_sq k
  have hpos : 0 < √π * 2 ^ k * k.factorial := by have := Real.sqrt_pos.2 pi_pos; positivity
  have key : ∀ g : ℝ → ℂ, (∀ x, ‖g x‖ ^ 2 = hermiteFunction k x ^ 2) → spreadSq g 1 0 = (2 * k + 1) / 2 := by
    intro g hg
    rw [spreadSq]
    simp_rw [hg, Real.inner_apply, mul_one, sub_zero]
    rw [h1]
    rw [show (fun x : ℝ => x ^ 2 * hermiteFunction k x ^ 2) = fun x => (x * hermiteFunction k x) ^ 2 by
      funext x; ring, h2]
    field_simp
  exact ⟨key _ hnorm, key _ hnormF⟩

/-- **Erratum to [BDeSS06e, §3.1], p. 6**, as printed: `F[d_n^σ](y) = σⁿ/√(2ⁿ n!) (iy)ⁿ e^{−σ²y²/4}`, without
the factor `(2π)^{−1/2}` of the transform (2) — refuted at `σ = 1`, `n = 0`, `y = 0`, where `F[d_0](0) =
(2π)^{−1/2} ∫ d_0 = (2π)^{−1/2}`. -/
theorem unitaryFourierIntegral_hermiteFilter_printed :
    ¬ ∀ σ : ℝ, 0 < σ → ∀ (n : ℕ) (y : ℝ),
      unitaryFourierIntegral (fun x => (hermiteFilter σ n x : ℂ)) y =
        ((σ ^ n / √(2 ^ n * (n.factorial : ℝ)) : ℝ) : ℂ) * (I * y) ^ n *
          ((Real.exp (-(σ ^ 2 * y ^ 2) / 4) : ℝ) : ℂ) := by
  intro h
  have h1 := h 1 one_pos 0 0
  rw [unitaryFourierIntegral_hermiteFilter one_pos] at h1
  have h2 := congrArg Complex.re h1
  simp at h2
  have hπ : 1 < √π := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
  have h2' : √2 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hi : (√π)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hπ
  have hpos : 0 < (√π)⁻¹ := by positivity
  have hs2 : 0 ≤ √2 := Real.sqrt_nonneg 2
  nlinarith

/-- **The uncertainty products of the Hermite functions**: `Δx Δy = (2k + 1)/2` for `hₖ`, so the bound `1/2`
of (22) is attained by `h₀` only. -/
theorem sqrt_spreadSq_hermiteFunction (k : ℕ) :
    √(spreadSq (fun x => (hermiteFunction k x : ℂ)) 1 0) *
        √(spreadSq (unitaryFourierIntegral fun x => (hermiteFunction k x : ℂ)) 1 0) = (2 * k + 1) / 2 ∧
      ((2 * k + 1) / 2 = (1 / 2 : ℝ) ↔ k = 0) := by
  rw [(spreadSq_hermiteFunction k).1, (spreadSq_hermiteFunction k).2, Real.mul_self_sqrt (by positivity)]
  refine ⟨rfl, ?_⟩
  constructor
  · intro h; have : (k : ℝ) = 0 := by linarith
    exact_mod_cast this
  · rintro rfl; norm_num

/-! ### Gaussian derivatives as Gabor filters for large order -/

/-- With `a = 1/σ_h²`: `D_n(x) = (−1)ⁿ N σ_h^{−n} Hₙ(x/σ_h) e^{−x²/σ_h²}`. -/
theorem gaussDeriv_inv_sq {σ : ℝ} (hσ : 0 < σ) (N : ℝ) (n : ℕ) (x : ℝ) :
    gaussDeriv N (1 / σ ^ 2) n x = (-1) ^ n * N * σ⁻¹ ^ n * physHermite n (x / σ) * Real.exp (-x ^ 2 / σ ^ 2) := by
  rw [gaussDeriv_eq (by positivity)]
  have h : √(1 / σ ^ 2) = σ⁻¹ := by rw [one_div, ← inv_pow, Real.sqrt_sq (by positivity)]
  rw [h, show σ⁻¹ * x = x / σ by ring]
  congr 2; ring

theorem exp_sq_div_two_mul_exp (σ x : ℝ) (hσ : σ ≠ 0) :
    Real.exp ((x / σ) ^ 2 / 2) * Real.exp (-x ^ 2 / σ ^ 2) = Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
  rw [← Real.exp_add]; congr 1; field_simp; ring

/-- **`D_{2s}` for large `s`**: with `a = 1/σ_h²`, for every `X ≥ 0` there is `C` with
`|D_{2s}(x) − κ_s e^{−x²/(2σ_h²)} cos(√(4s+1) x/σ_h)| ≤ C s^{−1/4} |κ_s| e^{−x²/(2σ_h²)}` for `s ≥ 1`,
`|x/σ_h| ≤ X`, `κ_s = N σ_h^{−2s} (−1)ˢ 2ˢ (2s − 1)!!`. -/
theorem abs_gaussDeriv_two_mul_sub_le {σ : ℝ} (hσ : 0 < σ) (N : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    ∃ C, ∀ s : ℕ, 1 ≤ s → ∀ x : ℝ, |x / σ| ≤ X →
      |gaussDeriv N (1 / σ ^ 2) (2 * s) x - N * σ⁻¹ ^ (2 * s) * ((-1) ^ s * 2 ^ s * oddDoubleFactorial s) *
          Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.cos (√(4 * s + 1) * (x / σ))| ≤
        C * (s : ℝ) ^ (-(1 / 4 : ℝ)) *
          (|N * σ⁻¹ ^ (2 * s) * ((-1) ^ s * 2 ^ s * oddDoubleFactorial s)| * Real.exp (-x ^ 2 / (2 * σ ^ 2))) := by
  obtain ⟨C, hC⟩ := abs_physHermite_two_mul_sub_le hX
  refine ⟨C, fun s hs x hx => ?_⟩
  have h := hC s hs (x / σ) hx
  rw [gaussDeriv_inv_sq hσ]
  have hk : |N * σ⁻¹ ^ (2 * s) * ((-1) ^ s * 2 ^ s * oddDoubleFactorial s)| =
      |N * σ⁻¹ ^ (2 * s)| * (2 ^ s * oddDoubleFactorial s) := by
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_two,
      abs_of_pos (oddDoubleFactorial_pos s)]
  rw [hk]
  have e : (-1) ^ (2 * s) * N * σ⁻¹ ^ (2 * s) * physHermite (2 * s) (x / σ) * Real.exp (-x ^ 2 / σ ^ 2) -
      N * σ⁻¹ ^ (2 * s) * ((-1) ^ s * 2 ^ s * oddDoubleFactorial s) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) *
        Real.cos (√(4 * s + 1) * (x / σ)) =
      N * σ⁻¹ ^ (2 * s) * Real.exp (-x ^ 2 / σ ^ 2) * (physHermite (2 * s) (x / σ) -
        (-1) ^ s * 2 ^ s * oddDoubleFactorial s * Real.exp ((x / σ) ^ 2 / 2) * Real.cos (√(4 * s + 1) * (x / σ))) := by
    rw [← exp_sq_div_two_mul_exp σ x hσ.ne', pow_mul]; simp only [neg_one_sq, one_pow, one_mul]; ring
  rw [e, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |N * σ⁻¹ ^ (2 * s)| * Real.exp (-x ^ 2 / σ ^ 2) * |physHermite (2 * s) (x / σ) -
        (-1) ^ s * 2 ^ s * oddDoubleFactorial s * Real.exp ((x / σ) ^ 2 / 2) * Real.cos (√(4 * s + 1) * (x / σ))|
      ≤ |N * σ⁻¹ ^ (2 * s)| * Real.exp (-x ^ 2 / σ ^ 2) * (C * (s : ℝ) ^ (-(1 / 4 : ℝ)) *
          (2 ^ s * oddDoubleFactorial s * Real.exp ((x / σ) ^ 2 / 2))) := by gcongr
    _ = C * (s : ℝ) ^ (-(1 / 4 : ℝ)) * (|N * σ⁻¹ ^ (2 * s)| * (2 ^ s * oddDoubleFactorial s) *
          (Real.exp ((x / σ) ^ 2 / 2) * Real.exp (-x ^ 2 / σ ^ 2))) := by ring
    _ = _ := by rw [exp_sq_div_two_mul_exp σ x hσ.ne']

/-- **`D_{2s+1}` for large `s`**: with `a = 1/σ_h²`, for every `X ≥ 0` there is `C` with
`|D_{2s+1}(x) − κ′_s e^{−x²/(2σ_h²)} sin(√(4s+3) x/σ_h)| ≤ C s^{−1/4} |κ′_s| e^{−x²/(2σ_h²)}` for `s ≥ 1`,
`|x/σ_h| ≤ X`, `κ′_s = −N σ_h^{−2s−1} (−1)ˢ 2^{s+1/2} (2s − 1)!! √(2s+1)`. -/
theorem abs_gaussDeriv_two_mul_add_one_sub_le {σ : ℝ} (hσ : 0 < σ) (N : ℝ) {X : ℝ} (hX : 0 ≤ X) :
    ∃ C, ∀ s : ℕ, 1 ≤ s → ∀ x : ℝ, |x / σ| ≤ X →
      |gaussDeriv N (1 / σ ^ 2) (2 * s + 1) x -
          (-(N * σ⁻¹ ^ (2 * s + 1))) * ((-1) ^ s * (2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1)) *
            Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.sin (√(4 * s + 3) * (x / σ))| ≤
        C * (s : ℝ) ^ (-(1 / 4 : ℝ)) *
          (|(-(N * σ⁻¹ ^ (2 * s + 1))) * ((-1) ^ s * (2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1))| *
            Real.exp (-x ^ 2 / (2 * σ ^ 2))) := by
  obtain ⟨C, hC⟩ := abs_physHermite_two_mul_add_one_sub_le hX
  refine ⟨C, fun s hs x hx => ?_⟩
  have h := hC s hs (x / σ) hx
  rw [gaussDeriv_inv_sq hσ]
  have hk : |(-(N * σ⁻¹ ^ (2 * s + 1))) * ((-1) ^ s * (2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1))| =
      |N * σ⁻¹ ^ (2 * s + 1)| * ((2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1)) := by
    simp only [abs_mul, abs_neg, abs_pow, abs_one, one_pow, one_mul, abs_two,
      abs_of_pos (oddDoubleFactorial_pos s), abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [hk]
  have e : (-1) ^ (2 * s + 1) * N * σ⁻¹ ^ (2 * s + 1) * physHermite (2 * s + 1) (x / σ) *
        Real.exp (-x ^ 2 / σ ^ 2) -
      (-(N * σ⁻¹ ^ (2 * s + 1))) * ((-1) ^ s * (2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1)) *
        Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.sin (√(4 * s + 3) * (x / σ)) =
      -(N * σ⁻¹ ^ (2 * s + 1) * Real.exp (-x ^ 2 / σ ^ 2)) * (physHermite (2 * s + 1) (x / σ) -
        (-1) ^ s * (2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1) * Real.exp ((x / σ) ^ 2 / 2) *
          Real.sin (√(4 * s + 3) * (x / σ))) := by
    rw [← exp_sq_div_two_mul_exp σ x hσ.ne', pow_succ, pow_mul]
    simp only [neg_one_sq, one_pow, one_mul]; ring
  rw [e, abs_mul, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |N * σ⁻¹ ^ (2 * s + 1)| * Real.exp (-x ^ 2 / σ ^ 2) * |physHermite (2 * s + 1) (x / σ) -
        (-1) ^ s * (2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1) * Real.exp ((x / σ) ^ 2 / 2) *
          Real.sin (√(4 * s + 3) * (x / σ))|
      ≤ |N * σ⁻¹ ^ (2 * s + 1)| * Real.exp (-x ^ 2 / σ ^ 2) * (C * (s : ℝ) ^ (-(1 / 4 : ℝ)) *
          ((2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1) * Real.exp ((x / σ) ^ 2 / 2))) := by gcongr
    _ = C * (s : ℝ) ^ (-(1 / 4 : ℝ)) * (|N * σ⁻¹ ^ (2 * s + 1)| *
          ((2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1)) *
          (Real.exp ((x / σ) ^ 2 / 2) * Real.exp (-x ^ 2 / σ ^ 2))) := by ring
    _ = _ := by rw [exp_sq_div_two_mul_exp σ x hσ.ne']

/-- **`D_1` is approximated perfectly by sine Gabor filters**: for `a = 1/(2σ²)` and every `ε > 0` there are
`M` and `c > 0` such that the sine Gabor filter `h_s(x) = M e^{−x²/(2σ²)} sin(cx/σ)` of the same scale satisfies
`∫ (D_1 − h_s)² ≤ ε ∫ D_1²`. -/
theorem exists_sinGabor_approx_gaussDeriv_one {σ : ℝ} (hσ : 0 < σ) {N : ℝ} (hN : N ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ M c : ℝ, 0 < c ∧
      ∫ x, (gaussDeriv N (1 / (2 * σ ^ 2)) 1 x - M * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.sin (c * x / σ)) ^ 2 ≤
        ε * ∫ x, gaussDeriv N (1 / (2 * σ ^ 2)) 1 x ^ 2 := by
  have ha : 0 < 1 / (2 * σ ^ 2) := by positivity
  set b := 1 / σ ^ 2 with hb
  have hb0 : 0 < b := by positivity
  -- `D_1(x) = −(N/σ²) x e^{−x²/(2σ²)}`
  have hD : ∀ x, gaussDeriv N (1 / (2 * σ ^ 2)) 1 x = -(N / σ ^ 2) * x * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
    intro x
    rw [gaussDeriv, iteratedDeriv_one]
    have h1 : HasDerivAt (fun y : ℝ => -(1 / (2 * σ ^ 2)) * y ^ 2) (-(1 / (2 * σ ^ 2)) * (2 * x)) x := by
      convert (hasDerivAt_pow 2 x).const_mul (-(1 / (2 * σ ^ 2))) using 1; ring
    rw [((h1.exp).const_mul N).deriv, show -(1 / (2 * σ ^ 2)) * x ^ 2 = -x ^ 2 / (2 * σ ^ 2) by ring]
    field_simp
  have hexp2 : ∀ x : ℝ, Real.exp (-x ^ 2 / (2 * σ ^ 2)) ^ 2 = Real.exp (-b * x ^ 2) := fun x => by
    rw [← Real.exp_nat_mul]; congr 1; simp only [hb]; push_cast; field_simp
  -- the norm of `D_1`
  set I2 := ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)
  have hI2 : I2 = √(π / b) / (2 * b) := integral_sq_mul_exp_neg_mul_sq hb0
  have hI2pos : 0 < I2 := by rw [hI2]; have := Real.sqrt_pos.2 (div_pos pi_pos hb0); positivity
  have hnorm : ∫ x, gaussDeriv N (1 / (2 * σ ^ 2)) 1 x ^ 2 = (N / σ ^ 2) ^ 2 * I2 := by
    simp_rw [hD]
    rw [← integral_const_mul]; congr 1; funext x; rw [← hexp2]; ring
  -- the sixth moment is finite
  have hi6 : Integrable fun x : ℝ => x ^ 6 * Real.exp (-b * x ^ 2) := by
    have := integrable_rpow_mul_exp_neg_mul_sq hb0 (s := 6) (by norm_num)
    simpa only [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using this
  set I6 := ∫ x : ℝ, x ^ 6 * Real.exp (-b * x ^ 2)
  have hI6 : 0 ≤ I6 := integral_nonneg fun x => by positivity
  -- choose `c` with `c⁴ I6 ≤ 36 σ⁴ ε I2`
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 4 * I6 ≤ 36 * σ ^ 4 * ε * I2 := by
    by_cases h6 : I6 = 0
    · exact ⟨1, one_pos, by rw [h6, mul_zero]; positivity⟩
    · have h6p : 0 < I6 := lt_of_le_of_ne hI6 (Ne.symm h6)
      set t := 36 * σ ^ 4 * ε * I2 / I6
      have ht : 0 < t := by positivity
      refine ⟨min 1 t, lt_min one_pos ht, ?_⟩
      have h1 : min 1 t ^ 4 ≤ min 1 t := by
        have := min_le_left 1 t
        have h0 : 0 ≤ min 1 t := (lt_min one_pos ht).le
        calc min 1 t ^ 4 ≤ min 1 t ^ 1 := pow_le_pow_of_le_one h0 this (by norm_num)
          _ = min 1 t := pow_one _
      calc min 1 t ^ 4 * I6 ≤ t * I6 := mul_le_mul_of_nonneg_right (h1.trans (min_le_right 1 t)) hI6
        _ = 36 * σ ^ 4 * ε * I2 := by simp only [t]; field_simp
  refine ⟨-(N / σ ^ 2) * σ / c, c, hc0, ?_⟩
  -- the pointwise bound `(D_1 − h_s)² ≤ (N/σ²)² c⁴/(36σ⁴) x⁶ e^{−bx²}`
  have hpt : ∀ x : ℝ, (gaussDeriv N (1 / (2 * σ ^ 2)) 1 x -
      -(N / σ ^ 2) * σ / c * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.sin (c * x / σ)) ^ 2 ≤
      (N / σ ^ 2) ^ 2 * (c ^ 4 / (36 * σ ^ 4)) * (x ^ 6 * Real.exp (-b * x ^ 2)) := by
    intro x
    rw [hD]
    have e : -(N / σ ^ 2) * x * Real.exp (-x ^ 2 / (2 * σ ^ 2)) -
        -(N / σ ^ 2) * σ / c * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.sin (c * x / σ) =
        -(N / σ ^ 2) * (σ / c) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * (c * x / σ - Real.sin (c * x / σ)) := by
      field_simp
      ring
    rw [e, mul_pow, mul_pow, mul_pow, hexp2]
    have hs := Real.abs_sub_sin_le (c * x / σ)
    have hs2 : (c * x / σ - Real.sin (c * x / σ)) ^ 2 ≤ (|c * x / σ| ^ 3 / 6) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    have e2 : (σ / c) ^ 2 * (|c * x / σ| ^ 3 / 6) ^ 2 = c ^ 4 / (36 * σ ^ 4) * x ^ 6 := by
      rw [div_pow (|c * x / σ| ^ 3), ← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, sq_abs]
      field_simp
      ring
    calc (-(N / σ ^ 2)) ^ 2 * (σ / c) ^ 2 * Real.exp (-b * x ^ 2) * (c * x / σ - Real.sin (c * x / σ)) ^ 2
        ≤ (-(N / σ ^ 2)) ^ 2 * (σ / c) ^ 2 * Real.exp (-b * x ^ 2) * (|c * x / σ| ^ 3 / 6) ^ 2 := by gcongr
      _ = (N / σ ^ 2) ^ 2 * (c ^ 4 / (36 * σ ^ 4)) * (x ^ 6 * Real.exp (-b * x ^ 2)) := by
        rw [neg_sq, show (N / σ ^ 2) ^ 2 * (σ / c) ^ 2 * Real.exp (-b * x ^ 2) * (|c * x / σ| ^ 3 / 6) ^ 2 =
          (N / σ ^ 2) ^ 2 * Real.exp (-b * x ^ 2) * ((σ / c) ^ 2 * (|c * x / σ| ^ 3 / 6) ^ 2) by ring, e2]
        ring
  have hint := (hi6.const_mul ((N / σ ^ 2) ^ 2 * (c ^ 4 / (36 * σ ^ 4))))
  calc ∫ x, (gaussDeriv N (1 / (2 * σ ^ 2)) 1 x -
        -(N / σ ^ 2) * σ / c * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.sin (c * x / σ)) ^ 2
      ≤ ∫ x, (N / σ ^ 2) ^ 2 * (c ^ 4 / (36 * σ ^ 4)) * (x ^ 6 * Real.exp (-b * x ^ 2)) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) hint
          (Filter.Eventually.of_forall hpt)
    _ = (N / σ ^ 2) ^ 2 * (c ^ 4 * I6 / (36 * σ ^ 4)) := by rw [integral_const_mul]; ring
    _ ≤ (N / σ ^ 2) ^ 2 * (36 * σ ^ 4 * ε * I2 / (36 * σ ^ 4)) := by gcongr
    _ = ε * ∫ x, gaussDeriv N (1 / (2 * σ ^ 2)) 1 x ^ 2 := by rw [hnorm]; field_simp

end ClassicalAnalysis
