/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.UncertaintyPrinciple
public import ClassicalAnalysis.Fourier.PlaneRotation

/-!
# One- and two-dimensional complex and real Gabor filters

The classical Gabor filters as [BDeSS06e, §5.1] recalls them, with the Gaussian `g(x) = N e^{−x²/(2σ²)}`:

* `gaborFourier f u = (1/√(2π)) ∫ f(x) e^{−i2πux} dx` — the classical Fourier transform `F_cl` with the
  factor `2π` in the exponential;
* `integral_gauss_mul_cexp` — `∫ e^{−x²/(2σ²)} e^{−iωx} dx = √(2π) σ e^{−σ²ω²/2}`;
* `complexGabor N σ u₀` — **the complex Gabor filter** `h(x) = g(x) e^{i2πu₀x}`;
  `gaborFourier_complexGabor` — its transfer function `F_cl[h](u) = N σ e^{−2π²σ²(u − u₀)²}`;
* `cosGabor`, `sinGabor` — **the real Gabor filters** `g(x) cos(2πu₀x)`, `g(x) sin(2πu₀x)`, and their transfer
  functions `(Nσ/2)(e^{−2π²σ²(u+u₀)²} + e^{−2π²σ²(u−u₀)²})` and `i (Nσ/2)(e^{−2π²σ²(u+u₀)²} − e^{−2π²σ²(u−u₀)²})`;
* `unitaryFourierIntegral_complexGabor_line` — the unitary Fourier transform of `g(x) e^{iy₀x}`,
  `N σ e^{−σ²(y−y₀)²/2}`;
* `planeGabor σ y₀` — **the two-dimensional complex Gabor filter with a symmetric Gaussian**,
  `g(x) e^{i⟨y₀, x⟩}`, `g(x) = (1/2πσ²) e^{−|x|²/(2σ²)}`, and its Fourier transform
  `(1/2π) e^{−σ²|y−y₀|²/2}`;
* the spreads of these filters (`ClassicalAnalysis/Fourier/UncertaintyPrinciple.lean`): `σ²/2` in space,
  `1/(2σ²)` in frequency about `y₀` and `1/(2σ²) + y₀²` about `0`.

Classical (Gabor 1946). See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Complex
open scoped RealInnerProductSpace

namespace ClassicalAnalysis

/-- **The classical Fourier transform with `2π` in the exponential**:
`F_cl[f](u) = (1/√(2π)) ∫ f(x) e^{−i2πux} dx`. -/
def gaborFourier (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  ((√(2 * π))⁻¹ : ℝ) • ∫ x : ℝ, f x * cexp (-(2 * π * u * x : ℝ) * I)

/-- `∫ e^{−x²/(2σ²)} e^{−iωx} dx = √(2π) σ e^{−σ²ω²/2}`. -/
theorem integral_gauss_mul_cexp {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) :
    ∫ x : ℝ, ((Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * cexp (-(ω * x : ℝ) * I) =
      ((√(2 * π) * σ * Real.exp (-(σ ^ 2 * ω ^ 2) / 2) : ℝ) : ℂ) := by
  set b : ℂ := (((2 * σ ^ 2)⁻¹ : ℝ) : ℂ)
  have hb : 0 < b.re := by simp only [b, ofReal_re]; positivity
  have h := fourierIntegral_gaussian hb (-(ω : ℂ))
  have e : ∀ x : ℝ, ((Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * cexp (-(ω * x : ℝ) * I) =
      cexp (I * -(ω : ℂ) * x) * cexp (-b * x ^ 2) := by
    intro x
    rw [ofReal_exp, mul_comm]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; simp only [b]; push_cast; field_simp
  simp_rw [e]
  rw [h]
  have hpb : (π : ℂ) / b = ((2 * π * σ ^ 2 : ℝ) : ℂ) := by
    simp only [b]; push_cast; field_simp
  rw [hpb, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity),
    ← Real.sqrt_eq_rpow]
  have hs : √(2 * π * σ ^ 2) = √(2 * π) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [hs, show -(-(ω : ℂ)) ^ 2 / (4 * b) = ((-(σ ^ 2 * ω ^ 2) / 2 : ℝ) : ℂ) by
    simp only [b]; push_cast; field_simp; ring, ← ofReal_exp]
  push_cast; ring

/-- **The complex Gabor filter** `h(x) = g(x) e^{i2πu₀x}`, `g(x) = N e^{−x²/(2σ²)}`. -/
def complexGabor (N σ u₀ : ℝ) (x : ℝ) : ℂ :=
  ((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * cexp ((2 * π * u₀ * x : ℝ) * I)

/-- **The cosine Gabor filter** `h_c(x) = g(x) cos(2πu₀x)`. -/
def cosGabor (N σ u₀ : ℝ) (x : ℝ) : ℝ :=
  N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.cos (2 * π * u₀ * x)

/-- **The sine Gabor filter** `h_s(x) = g(x) sin(2πu₀x)`. -/
def sinGabor (N σ u₀ : ℝ) (x : ℝ) : ℝ :=
  N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.sin (2 * π * u₀ * x)

/-- The amplitude normalization `∫ N e^{−x²/(2σ²)} dx = N √(2π) σ`. -/
theorem integral_gaborGauss {σ : ℝ} (hσ : 0 < σ) (N : ℝ) :
    ∫ x : ℝ, N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) = N * (√(2 * π) * σ) := by
  rw [integral_const_mul]
  have e : (fun x : ℝ => Real.exp (-x ^ 2 / (2 * σ ^ 2))) = fun x => Real.exp (-(2 * σ ^ 2)⁻¹ * x ^ 2) := by
    funext x; congr 1; field_simp
  rw [e, integral_gaussian]
  congr 1
  rw [show π / (2 * σ ^ 2)⁻¹ = 2 * π * σ ^ 2 by field_simp, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hσ.le]

/-- `∫ g = 1` exactly for `N = 1/(√(2π) σ)`. -/
theorem integral_gaborGauss_eq_one_iff {σ : ℝ} (hσ : 0 < σ) (N : ℝ) :
    ∫ x : ℝ, N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) = 1 ↔ N = 1 / (√(2 * π) * σ) := by
  rw [integral_gaborGauss hσ]
  have : 0 < √(2 * π) * σ := by positivity
  constructor
  · intro h; rw [eq_div_iff this.ne']; exact h
  · intro h; rw [h]; field_simp

/-- The kernel computation: `F_cl` of `g(x) e^{iθx}` is `(N/√(2π)) √(2π) σ e^{−σ²(2πu − θ)²/2}`. -/
theorem gaborFourier_gauss_mul_cexp {σ : ℝ} (hσ : 0 < σ) (N θ u : ℝ) :
    gaborFourier (fun x => ((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * cexp ((θ * x : ℝ) * I)) u =
      ((N * σ * Real.exp (-(σ ^ 2 * (2 * π * u - θ) ^ 2) / 2) : ℝ) : ℂ) := by
  rw [gaborFourier]
  have e : ∀ x : ℝ, ((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * cexp ((θ * x : ℝ) * I) *
      cexp (-(2 * π * u * x : ℝ) * I) =
      (N : ℂ) * (((Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * cexp (-((2 * π * u - θ) * x : ℝ) * I)) := by
    intro x
    rw [mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  simp_rw [e]
  rw [integral_const_mul, integral_gauss_mul_cexp hσ, Complex.real_smul]
  have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  push_cast
  field_simp

/-- **The transfer function of the complex Gabor filter**: `F_cl[h](u) = N σ e^{−2π²σ²(u − u₀)²}`;
for the amplitude normalized `N = 1/(√(2π)σ)` it is `(1/√(2π)) e^{−2π²σ²(u − u₀)²}`. -/
theorem gaborFourier_complexGabor {σ : ℝ} (hσ : 0 < σ) (N u₀ u : ℝ) :
    gaborFourier (complexGabor N σ u₀) u =
      ((N * σ * Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u - u₀) ^ 2)) : ℝ) : ℂ) := by
  have h := gaborFourier_gauss_mul_cexp hσ N (2 * π * u₀) u
  simp only [mul_assoc] at h
  unfold complexGabor
  simp only [mul_assoc]
  rw [h]
  congr 3
  ring_nf

/-- The cosine Gabor filter is the real part of the complex one, the sine filter its imaginary part. -/
theorem complexGabor_eq (N σ u₀ x : ℝ) :
    complexGabor N σ u₀ x = (cosGabor N σ u₀ x : ℂ) + (sinGabor N σ u₀ x : ℂ) * I := by
  rw [complexGabor, Complex.exp_mul_I, cosGabor, sinGabor, ← ofReal_cos, ← ofReal_sin]
  push_cast; ring

theorem cosGabor_eq (N σ u₀ x : ℝ) :
    (cosGabor N σ u₀ x : ℂ) = (complexGabor N σ u₀ x + complexGabor N σ (-u₀) x) / 2 := by
  rw [complexGabor_eq, complexGabor_eq, cosGabor, cosGabor, sinGabor, sinGabor]
  simp only [neg_mul, mul_neg, Real.cos_neg, Real.sin_neg]
  push_cast; ring

theorem sinGabor_eq (N σ u₀ x : ℝ) :
    (sinGabor N σ u₀ x : ℂ) = (complexGabor N σ u₀ x - complexGabor N σ (-u₀) x) / (2 * I) := by
  rw [complexGabor_eq, complexGabor_eq, cosGabor, cosGabor, sinGabor, sinGabor]
  simp only [neg_mul, mul_neg, Real.cos_neg, Real.sin_neg]
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  push_cast
  field_simp
  ring_nf

theorem integrable_complexGabor {σ : ℝ} (hσ : 0 < σ) (N u₀ : ℝ) (u : ℝ) :
    Integrable fun x => complexGabor N σ u₀ x * cexp (-(2 * π * u * x : ℝ) * I) := by
  have hg : Integrable fun x : ℝ => N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
    have := (integrable_exp_neg_mul_sq (b := (2 * σ ^ 2)⁻¹) (by positivity)).const_mul N
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only; congr 2; field_simp
  refine (hg.ofReal (𝕜 := ℂ)).norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · unfold complexGabor; fun_prop
  · rw [complexGabor, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]; simp

/-- `F_cl` is linear on integrable functions. -/
theorem gaborFourier_add_smul {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (a b : ℂ) (u : ℝ) :
    gaborFourier (fun x => a * f x + b * g x) u = a * gaborFourier f u + b * gaborFourier g u := by
  have k : ∀ {h : ℝ → ℂ}, Integrable h → Integrable fun x => h x * cexp (-(2 * π * u * x : ℝ) * I) :=
    fun {h} hh => hh.norm.mono' (hh.1.mul (by fun_prop : Continuous fun x : ℝ =>
      cexp (-(2 * π * u * x : ℝ) * I)).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_exp]; simp)
  simp only [gaborFourier]
  have e : (fun x : ℝ => (a * f x + b * g x) * cexp (-(2 * π * u * x : ℝ) * I)) = fun x =>
      a * (f x * cexp (-(2 * π * u * x : ℝ) * I)) + b * (g x * cexp (-(2 * π * u * x : ℝ) * I)) := by
    funext x; ring
  rw [e, integral_add ((k hf).const_mul a) ((k hg).const_mul b), integral_const_mul, integral_const_mul,
    Complex.real_smul, Complex.real_smul, Complex.real_smul]
  ring

theorem integrable_gaborGauss_cexp {σ : ℝ} (hσ : 0 < σ) (N θ : ℝ) :
    Integrable fun x : ℝ => ((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * cexp ((θ * x : ℝ) * I) := by
  have hg : Integrable fun x : ℝ => N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
    have := (integrable_exp_neg_mul_sq (b := (2 * σ ^ 2)⁻¹) (by positivity)).const_mul N
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only; congr 2; field_simp
  refine (hg.ofReal (𝕜 := ℂ)).norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
  exact le_rfl

/-- **The transfer function of the cosine Gabor filter**:
`H_c(u) = (Nσ/2)(e^{−2π²σ²(u+u₀)²} + e^{−2π²σ²(u−u₀)²})`. -/
theorem gaborFourier_cosGabor {σ : ℝ} (hσ : 0 < σ) (N u₀ u : ℝ) :
    gaborFourier (fun x => (cosGabor N σ u₀ x : ℂ)) u =
      ((N * σ / 2 * (Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u + u₀) ^ 2)) +
        Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u - u₀) ^ 2))) : ℝ) : ℂ) := by
  have e : (fun x => (cosGabor N σ u₀ x : ℂ)) = fun x =>
      (1 / 2 : ℂ) * (((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * cexp (((2 * π * u₀) * x : ℝ) * I)) +
        (1 / 2 : ℂ) * (((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) *
          cexp (((-(2 * π * u₀)) * x : ℝ) * I)) := by
    funext x
    rw [cosGabor_eq, complexGabor, complexGabor]
    push_cast; ring_nf
  rw [e, gaborFourier_add_smul (integrable_gaborGauss_cexp hσ N _) (integrable_gaborGauss_cexp hσ N _),
    gaborFourier_gauss_mul_cexp hσ, gaborFourier_gauss_mul_cexp hσ]
  push_cast
  ring_nf

/-- **The transfer function of the sine Gabor filter**:
`H_s(u) = i (Nσ/2)(e^{−2π²σ²(u+u₀)²} − e^{−2π²σ²(u−u₀)²})`. -/
theorem gaborFourier_sinGabor {σ : ℝ} (hσ : 0 < σ) (N u₀ u : ℝ) :
    gaborFourier (fun x => (sinGabor N σ u₀ x : ℂ)) u =
      I * ((N * σ / 2 * (Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u + u₀) ^ 2)) -
        Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u - u₀) ^ 2))) : ℝ) : ℂ) := by
  have e : (fun x => (sinGabor N σ u₀ x : ℂ)) = fun x =>
      (1 / (2 * I)) * (((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) *
          cexp (((2 * π * u₀) * x : ℝ) * I)) +
        (-(1 / (2 * I))) * (((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) *
          cexp (((-(2 * π * u₀)) * x : ℝ) * I)) := by
    funext x
    rw [sinGabor_eq, complexGabor, complexGabor]
    push_cast; ring_nf
  rw [e, gaborFourier_add_smul (integrable_gaborGauss_cexp hσ N _) (integrable_gaborGauss_cexp hσ N _),
    gaborFourier_gauss_mul_cexp hσ, gaborFourier_gauss_mul_cexp hσ]
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring_nf

/-- **The transfer functions in the angular frequency** `y = 2πu`, `y₀ = 2πu₀`:
`H(y) = N σ e^{−σ²(y − y₀)²/2}`, `H_c(y) = (Nσ/2)(e^{−σ²(y+y₀)²/2} + e^{−σ²(y−y₀)²/2})` and
`H_s(y) = i (Nσ/2)(e^{−σ²(y+y₀)²/2} − e^{−σ²(y−y₀)²/2})`. -/
theorem gaborFourier_angular {σ : ℝ} (hσ : 0 < σ) (N y₀ y : ℝ) :
    gaborFourier (complexGabor N σ (y₀ / (2 * π))) (y / (2 * π)) =
        ((N * σ * Real.exp (-(σ ^ 2 * (y - y₀) ^ 2 / 2))) : ℝ) ∧
      gaborFourier (fun x => (cosGabor N σ (y₀ / (2 * π)) x : ℂ)) (y / (2 * π)) =
        ((N * σ / 2 * (Real.exp (-(σ ^ 2 * (y + y₀) ^ 2 / 2)) + Real.exp (-(σ ^ 2 * (y - y₀) ^ 2 / 2))) : ℝ) : ℂ) ∧
      gaborFourier (fun x => (sinGabor N σ (y₀ / (2 * π)) x : ℂ)) (y / (2 * π)) =
        I * ((N * σ / 2 * (Real.exp (-(σ ^ 2 * (y + y₀) ^ 2 / 2)) -
          Real.exp (-(σ ^ 2 * (y - y₀) ^ 2 / 2))) : ℝ) : ℂ) := by
  have hpi : π ≠ 0 := pi_ne_zero
  have e1 : ∀ a b : ℝ, 2 * π ^ 2 * σ ^ 2 * (a / (2 * π) + b / (2 * π)) ^ 2 = σ ^ 2 * (a + b) ^ 2 / 2 := by
    intro a b; field_simp
  have e2 : ∀ a b : ℝ, 2 * π ^ 2 * σ ^ 2 * (a / (2 * π) - b / (2 * π)) ^ 2 = σ ^ 2 * (a - b) ^ 2 / 2 := by
    intro a b; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [gaborFourier_complexGabor hσ, e2]
  · rw [gaborFourier_cosGabor hσ, e1, e2]
  · rw [gaborFourier_sinGabor hσ, e1, e2]

/-! ### The unitary Fourier transform of Gabor filters on the line and in the plane -/

/-- **`F[g(x) e^{iy₀x}](y) = N σ e^{−σ²(y−y₀)²/2}`**, `F` the unitary Fourier transform on the line. -/
theorem unitaryFourierIntegral_complexGabor_line {σ : ℝ} (hσ : 0 < σ) (N y₀ y : ℝ) :
    unitaryFourierIntegral
        (fun x : ℝ => ((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * cexp ((y₀ * x : ℝ) * I)) y =
      ((N * σ * Real.exp (-(σ ^ 2 * (y - y₀) ^ 2) / 2) : ℝ) : ℂ) := by
  rw [unitaryFourierIntegral]
  have e : ∀ x : ℝ, cexp (-(I * ⟪x, y⟫)) • (((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) *
      cexp ((y₀ * x : ℝ) * I)) =
      (N : ℂ) * (((Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * cexp (-((y - y₀) * x : ℝ) * I)) := by
    intro x
    rw [Real.inner_apply, smul_eq_mul]
    rw [show cexp (-(I * ((x * y : ℝ) : ℂ))) * (((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) *
      cexp ((y₀ * x : ℝ) * I)) = (N : ℂ) * ((Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) *
        (cexp (-(I * ((x * y : ℝ) : ℂ))) * cexp ((y₀ * x : ℝ) * I)) by push_cast; ring,
      ← Complex.exp_add]
    rw [mul_assoc]; congr 3; push_cast; ring
  simp_rw [e]
  rw [integral_const_mul, integral_gauss_mul_cexp hσ, Module.finrank_self]
  have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have h2 : ((2 * π) ^ (-((1 : ℕ) : ℝ) / 2) : ℝ) = (√(2 * π))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; norm_num
  rw [h2, Complex.real_smul]
  push_cast
  field_simp

/-- **The complex Gabor filter in the angular frequency** `h^{y₀}(x) = g(x) e^{iy₀x}`,
`g(x) = N e^{−x²/(2σ²)}`. -/
def complexGaborAngular (N σ y₀ : ℝ) (x : ℝ) : ℂ :=
  ((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * cexp ((y₀ * x : ℝ) * I)

/-- **The parameterizations** `h(x) = g(x) e^{i2πu₀x} = g(x) e^{iy₀x} = g(x) e^{icx/σ}`, `y₀ = 2πu₀` the angular
frequency and `c = y₀σ` the oscillation parameter. -/
theorem complexGabor_eq_angular {σ : ℝ} (hσ : σ ≠ 0) (N u₀ x : ℝ) :
    complexGabor N σ u₀ x = complexGaborAngular N σ (2 * π * u₀) x ∧
      complexGaborAngular N σ (2 * π * u₀) x =
        ((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * cexp (((2 * π * u₀ * σ) * x / σ : ℝ) * I) := by
  refine ⟨rfl, ?_⟩
  rw [complexGaborAngular]
  congr 4
  field_simp

/-- The real Gabor filters in the angular frequency and the oscillation parameter:
`h_c(x) = g(x) cos(y₀x) = g(x) cos(cx/σ)`, `h_s(x) = g(x) sin(y₀x) = g(x) sin(cx/σ)`. -/
theorem cosGabor_sinGabor_eq {σ : ℝ} (hσ : σ ≠ 0) (N u₀ x : ℝ) :
    cosGabor N σ u₀ x = N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.cos ((2 * π * u₀ * σ) * x / σ) ∧
      sinGabor N σ u₀ x = N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.sin ((2 * π * u₀ * σ) * x / σ) := by
  refine ⟨?_, ?_⟩ <;> [rw [cosGabor]; rw [sinGabor]] <;> congr 2 <;> field_simp

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **The two-dimensional complex Gabor filter with a symmetric Gaussian**:
`h(x) = g(x) e^{i⟨y₀, x⟩}`, `g(x) = (1/2πσ²) e^{−|x|²/(2σ²)}`. -/
def planeGabor (σ : ℝ) (y₀ : E2) (x : E2) : ℂ :=
  ((gaussDensityPlane σ x : ℝ) : ℂ) * cexp ((⟪y₀, x⟫ : ℝ) * I)

theorem planeGabor_eq (σ : ℝ) (y₀ x : E2) :
    planeGabor σ y₀ x =
      ((gaussDensityPlane σ x : ℝ) : ℂ) * cexp (I * ((y₀ 0 * x 0 + y₀ 1 * x 1 : ℝ) : ℂ)) := by
  rw [planeGabor, mul_comm I]
  congr 4
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

/-- **The Fourier transform of the two-dimensional complex Gabor filter**: `F[h](y) = (1/2π) e^{−σ²|y−y₀|²/2}`. -/
theorem unitaryFourierIntegral_planeGabor {σ : ℝ} (hσ : σ ≠ 0) (y₀ y : E2) :
    unitaryFourierIntegral (planeGabor σ y₀) y =
      (((2 * π)⁻¹ * Real.exp (-(σ ^ 2 / 2 * ‖y - y₀‖ ^ 2)) : ℝ) : ℂ) := by
  rw [← unitaryFourierIntegral_gaussianDensity hσ (y - y₀), unitaryFourierIntegral,
    unitaryFourierIntegral]
  congr 1
  congr 1
  funext x
  rw [planeGabor, smul_eq_mul, smul_eq_mul, inner_sub_right, real_inner_comm y₀ x]
  rw [show cexp (-(I * ((⟪x, y⟫ - ⟪y₀, x⟫ : ℝ) : ℂ))) =
    cexp (-(I * ((⟪x, y⟫ : ℝ) : ℂ))) * cexp ((⟪y₀, x⟫ : ℝ) * I) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
  ring

theorem norm_planeGabor_sq (σ : ℝ) (y₀ x : E2) :
    ‖planeGabor σ y₀ x‖ ^ 2 = ((2 * π * σ ^ 2)⁻¹) ^ 2 * Real.exp (-(σ ^ 2)⁻¹ * ‖x - 0‖ ^ 2) := by
  rw [planeGabor, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, gaussDensityPlane, mul_pow, ← Real.exp_nat_mul, sub_zero]
  congr 2
  push_cast
  field_simp

theorem norm_unitaryFourierIntegral_planeGabor_sq {σ : ℝ} (hσ : σ ≠ 0) (y₀ y : E2) :
    ‖unitaryFourierIntegral (planeGabor σ y₀) y‖ ^ 2 =
      ((2 * π)⁻¹) ^ 2 * Real.exp (-(σ ^ 2) * ‖y - y₀‖ ^ 2) := by
  rw [unitaryFourierIntegral_planeGabor hσ, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- **The spreads of the two-dimensional complex Gabor filter**: `(Δxⱼ)² = σ²/2` and, about `y₀ⱼ`,
`(Δyⱼ)² = 1/(2σ²)`; about `0`, `(Δyⱼ)² = 1/(2σ²) + y₀ⱼ²`. -/
theorem spreadSq_planeGabor {σ : ℝ} (hσ : σ ≠ 0) (y₀ : E2) (j : Fin 2) :
    spreadSq (planeGabor σ y₀) (EuclideanSpace.single j 1) 0 = σ ^ 2 / 2 ∧
      spreadSq (unitaryFourierIntegral (planeGabor σ y₀)) (EuclideanSpace.single j 1) (y₀ j) =
        1 / (2 * σ ^ 2) ∧
      spreadSq (unitaryFourierIntegral (planeGabor σ y₀)) (EuclideanSpace.single j 1) 0 =
        1 / (2 * σ ^ 2) + y₀ j ^ 2 := by
  have hs : 0 < σ ^ 2 := by positivity
  have h1 := spreadSq_gaussian_plane (b := (σ ^ 2)⁻¹) (by positivity) 0
    (A := ((2 * π * σ ^ 2)⁻¹) ^ 2) (by positivity) (norm_planeGabor_sq σ y₀) j
  have h2 := spreadSq_gaussian_plane (b := σ ^ 2) hs y₀ (A := ((2 * π)⁻¹) ^ 2) (by positivity)
    (norm_unitaryFourierIntegral_planeGabor_sq hσ y₀) j
  refine ⟨?_, h2.2, h2.1⟩
  rw [h1.1]
  simp only [PiLp.zero_apply]
  field_simp
  ring

/-- **The joint localization of the two-dimensional complex Gabor filter**: with the spectral spreads about
the means `y₀ⱼ`, `Δx₁ Δx₂ Δy₁ Δy₂ = 1/4`, the minimum in Daugman's relation. -/
theorem planeGabor_joint_localization {σ : ℝ} (hσ : σ ≠ 0) (y₀ : E2) :
    √(spreadSq (planeGabor σ y₀) (EuclideanSpace.single 0 1) 0) *
        √(spreadSq (planeGabor σ y₀) (EuclideanSpace.single 1 1) 0) *
        √(spreadSq (unitaryFourierIntegral (planeGabor σ y₀)) (EuclideanSpace.single 0 1) (y₀ 0)) *
        √(spreadSq (unitaryFourierIntegral (planeGabor σ y₀)) (EuclideanSpace.single 1 1) (y₀ 1)) = 1 / 4 := by
  rw [(spreadSq_planeGabor hσ y₀ 0).1, (spreadSq_planeGabor hσ y₀ 1).1, (spreadSq_planeGabor hσ y₀ 0).2.1,
    (spreadSq_planeGabor hσ y₀ 1).2.1]
  have hs2 : 0 < σ ^ 2 := by positivity
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  rw [show σ ^ 2 / 2 * (σ ^ 2 / 2) * (1 / (2 * σ ^ 2)) * (1 / (2 * σ ^ 2)) = (1 / 4) ^ 2 by field_simp; ring,
    Real.sqrt_sq (by norm_num)]

/-- **The spreads of the one-dimensional complex Gabor filter** `h(x) = g(x) e^{iy₀x}`, `g = N e^{−x²/(2σ²)}`,
`N ≠ 0`: `Δx² = σ²/2`; for `|F[h]|²` the mean is `y₀`, the variance (the spread about the mean) `1/(2σ²)` and the
spread about `0`, as the formula of `Δy` is printed, `1/(2σ²) + y₀²`. -/
theorem spreadSq_complexGaborAngular {σ : ℝ} (hσ : 0 < σ) {N : ℝ} (hN : N ≠ 0) (y₀ : ℝ) :
    spreadSq (complexGaborAngular N σ y₀) 1 0 = σ ^ 2 / 2 ∧
      (∫ y, y * ‖unitaryFourierIntegral (complexGaborAngular N σ y₀) y‖ ^ 2) /
          ∫ y, ‖unitaryFourierIntegral (complexGaborAngular N σ y₀) y‖ ^ 2 = y₀ ∧
      spreadSq (unitaryFourierIntegral (complexGaborAngular N σ y₀)) 1 y₀ = 1 / (2 * σ ^ 2) ∧
      spreadSq (unitaryFourierIntegral (complexGaborAngular N σ y₀)) 1 0 = 1 / (2 * σ ^ 2) + y₀ ^ 2 := by
  have hs2 : 0 < σ ^ 2 := by positivity
  have hx : ∀ x, ‖complexGaborAngular N σ y₀ x‖ ^ 2 = N ^ 2 * Real.exp (-(σ ^ 2)⁻¹ * (x - 0) ^ 2) := by
    intro x
    rw [complexGaborAngular, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_pow, ← Real.exp_nat_mul, sub_zero]
    congr 2; push_cast; field_simp
  have hy : ∀ y, ‖unitaryFourierIntegral (complexGaborAngular N σ y₀) y‖ ^ 2 =
      (N * σ) ^ 2 * Real.exp (-(σ ^ 2) * (y - y₀) ^ 2) := by
    intro y
    have h := unitaryFourierIntegral_complexGabor_line hσ N y₀ y
    rw [show (fun x : ℝ => ((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * cexp ((y₀ * x : ℝ) * I)) =
      complexGaborAngular N σ y₀ from rfl] at h
    rw [h, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul, ← mul_pow]
    congr 2; push_cast; ring
  have h1 := spreadSq_gaussian_line (b := (σ ^ 2)⁻¹) (by positivity) 0 (A := N ^ 2) (by positivity) hx
  have h2 := spreadSq_gaussian_line (b := σ ^ 2) hs2 y₀ (A := (N * σ) ^ 2) (by positivity) hy
  have hm := mean_gaussian_line (b := σ ^ 2) hs2 y₀ (A := (N * σ) ^ 2) (by positivity) hy
  refine ⟨?_, hm, h2.2, h2.1⟩
  rw [h1.1]
  field_simp
  ring

/-- **The joint localization of the complex Gabor filter**: `Δx Δy = (σ/√2)(1/(√2σ)) = 1/2` with the spectral
spread about the mean, the minimum in (22); with the spread about `0` the product is
`(σ/√2) √(1/(2σ²) + y₀²)`, larger than `1/2` for `y₀ ≠ 0`. -/
theorem complexGaborAngular_joint_localization {σ : ℝ} (hσ : 0 < σ) {N : ℝ} (hN : N ≠ 0) (y₀ : ℝ) :
    √(spreadSq (complexGaborAngular N σ y₀) 1 0) *
        √(spreadSq (unitaryFourierIntegral (complexGaborAngular N σ y₀)) 1 y₀) = 1 / 2 ∧
      (y₀ ≠ 0 → 1 / 2 < √(spreadSq (complexGaborAngular N σ y₀) 1 0) *
        √(spreadSq (unitaryFourierIntegral (complexGaborAngular N σ y₀)) 1 0)) := by
  obtain ⟨h1, -, h3, h4⟩ := spreadSq_complexGaborAngular hσ hN y₀
  have hs2 : 0 < σ ^ 2 := by positivity
  refine ⟨?_, fun hy => ?_⟩
  · have e : σ ^ 2 / 2 * (1 / (2 * σ ^ 2)) = (1 / 2) ^ 2 := by field_simp
    rw [h1, h3, ← Real.sqrt_mul (by positivity), e, Real.sqrt_sq (by norm_num)]
  · have e : (1 : ℝ) / 2 = √((1 / 2) ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
    rw [h1, h4, ← Real.sqrt_mul (by positivity), e]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    have : 0 < y₀ ^ 2 := by positivity
    have e : σ ^ 2 / 2 * (1 / (2 * σ ^ 2) + y₀ ^ 2) = 1 / 4 + σ ^ 2 / 2 * y₀ ^ 2 := by field_simp; ring
    rw [e]; nlinarith

/-- **Gabor filters are bandpass filters**: the transfer function `N σ e^{−2π²σ²(u − u₀)²}` (`N, σ > 0`) is
largest at `u₀`, and for `u₀ > 0` it is larger at every positive frequency than at its opposite. -/
theorem gaborFourier_complexGabor_bandpass {σ : ℝ} (hσ : 0 < σ) {N : ℝ} (hN : 0 < N) (u₀ : ℝ) :
    (∀ u, ‖gaborFourier (complexGabor N σ u₀) u‖ ≤ ‖gaborFourier (complexGabor N σ u₀) u₀‖) ∧
      (0 < u₀ → ∀ u, 0 < u →
        ‖gaborFourier (complexGabor N σ u₀) (-u)‖ < ‖gaborFourier (complexGabor N σ u₀) u‖) := by
  simp only [gaborFourier_complexGabor hσ, Complex.norm_real, Real.norm_eq_abs]
  have hpos : ∀ t, 0 < N * σ * Real.exp t := fun t => by positivity
  refine ⟨fun u => ?_, fun hu₀ u hu => ?_⟩
  · rw [abs_of_pos (hpos _), abs_of_pos (hpos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h0 := sq_nonneg (u - u₀)
    have hc : 0 ≤ 2 * π ^ 2 * σ ^ 2 := by positivity
    rw [sub_self]
    nlinarith
  · rw [abs_of_pos (hpos _), abs_of_pos (hpos _)]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) (by positivity)
    have h : (u - u₀) ^ 2 < (-u - u₀) ^ 2 := by nlinarith
    have hc : 0 < 2 * π ^ 2 * σ ^ 2 := by positivity
    nlinarith

/-- **Erratum to [BDeSS06e, §5.1.2], p. 14**, as printed: the transfer function of the sine Gabor filter
`H_s(u) = (Nσ/2)(e^{−2π²σ²(u+u₀)²} − e^{−2π²σ²(u−u₀)²})`, without the factor `i` — refuted at
`N = σ = u₀ = u = 1`: `H_s` is purely imaginary and nonzero there. -/
theorem gaborFourier_sinGabor_printed :
    ¬ ∀ N σ u₀ u : ℝ, 0 < σ →
      gaborFourier (fun x => (sinGabor N σ u₀ x : ℂ)) u =
        ((N * σ / 2 * (Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u + u₀) ^ 2)) -
          Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u - u₀) ^ 2))) : ℝ) : ℂ) := by
  intro h
  have h1 := h 1 1 1 1 one_pos
  rw [gaborFourier_sinGabor one_pos] at h1
  set r : ℝ := 1 * 1 / 2 * (Real.exp (-(2 * π ^ 2 * 1 ^ 2 * (1 + 1) ^ 2)) -
    Real.exp (-(2 * π ^ 2 * 1 ^ 2 * (1 - 1) ^ 2)))
  have hE : Real.exp (-(2 * π ^ 2 * 4)) < 1 := by
    have := Real.exp_lt_exp.2 (show -(2 * π ^ 2 * 4) < 0 by nlinarith [Real.pi_pos])
    rwa [Real.exp_zero] at this
  have hr : r ≠ 0 := by
    have : r < 0 := by
      simp only [r, sub_self]
      norm_num
      linarith
    exact this.ne
  have h2 := congrArg Complex.re h1
  simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, zero_mul,
    sub_zero, mul_zero] at h2
  exact hr (by linarith)

/-- **The two-dimensional Gabor filter is a product of one-dimensional ones**:
`g(x) e^{i⟨y₀, x⟩} = h^{y₀₁}(x₁) h^{y₀₂}(x₂)`, `h^w(t) = e^{−t²/(2σ²)} e^{iwt}/(√(2π)σ)`. -/
theorem planeGabor_eq_prod {σ : ℝ} (hσ : 0 < σ) (y₀ x : E2) :
    planeGabor σ y₀ x = complexGaborAngular (1 / (√(2 * π) * σ)) σ (y₀ 0) (x 0) *
      complexGaborAngular (1 / (√(2 * π) * σ)) σ (y₀ 1) (x 1) := by
  rw [planeGabor_eq, complexGaborAngular, complexGaborAngular, gaussDensityPlane, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  have hs : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have : 0 < √(2 * π) := by positivity
  simp only [Real.norm_eq_abs, sq_abs]
  rw [show cexp (I * ((y₀ 0 * x 0 + y₀ 1 * x 1 : ℝ) : ℂ)) =
    cexp (((y₀ 0 * x 0 : ℝ) : ℂ) * I) * cexp (((y₀ 1 * x 1 : ℝ) : ℂ) * I) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
  have e : (2 * π * σ ^ 2)⁻¹ * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * σ ^ 2)) =
      (1 / (√(2 * π) * σ) * Real.exp (-x 0 ^ 2 / (2 * σ ^ 2))) *
        (1 / (√(2 * π) * σ) * Real.exp (-x 1 ^ 2 / (2 * σ ^ 2))) := by
    rw [show 1 / (√(2 * π) * σ) * Real.exp (-x 0 ^ 2 / (2 * σ ^ 2)) *
      (1 / (√(2 * π) * σ) * Real.exp (-x 1 ^ 2 / (2 * σ ^ 2))) =
      1 / (√(2 * π) ^ 2 * σ ^ 2) * (Real.exp (-x 0 ^ 2 / (2 * σ ^ 2)) * Real.exp (-x 1 ^ 2 / (2 * σ ^ 2))) by
        field_simp, ← Real.exp_add, hs]
    congr 1
    · field_simp
    · congr 1; ring
  rw [e]
  push_cast
  ring

end ClassicalAnalysis
