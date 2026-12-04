/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.WaveletAdmissibility
public import ClassicalAnalysis.Gaussian.HermiteGaussian
public import ClassicalAnalysis.Gaussian.HermiteGeneratingFunction

/-!
# The Hermite wavelets on the real line

For mathlib's probabilists' Hermite polynomials `H_n` (`Polynomial.hermite`), the Hermite
wavelets `ψ_n(x) = e^{−x²/2} H_n(x) = (−1)ⁿ dⁿ/dxⁿ e^{−x²/2}` of [BSch, §1.1] (`hermiteWavelet`),
with the Fourier transform `ĝ(ξ) = ∫ e^{−iξx} g(x) dx` of `WaveletAdmissibility.lean`
(`waveletFourier`):

* `hasDerivAt_hermiteWavelet` — `ψ_n′ = −ψ_{n+1}`, and `hermiteWavelet_add_two` — the recurrence
  `ψ_{n+2}(x) = x ψ_{n+1}(x) − (n + 1) ψ_n(x)`;
* `integral_hermiteWavelet` — zero momentum `∫ ψ_n = 0`, `n > 0`, from the orthogonality;
* `waveletFourier_hermiteWavelet` — `ψ̂_n(ξ) = √(2π) (−i)ⁿ ξⁿ e^{−ξ²/2}`, by induction through
  `(g′)^ = iξ ĝ`;
* `waveletAdmissibilityConst_hermiteWavelet` — `C_n = ∫ |ψ̂_n(ξ)|²/|ξ| dξ = 2π (n − 1)!`, `n ≥ 1`;
* `hasSum_hermiteWavelet_generating` — `e^{−z²/2} = ∑ₙ ψ_n(x) (−iy)ⁿ/n!`, `z = x + iy`;
* `waveletFourier_waveletDilateTranslate` — `(g^{a,b})^(ξ) = √a e^{−ibξ} ĝ(aξ)`, `a > 0`;
* `hermitePhaseWavelet_equation` — **the wavelet equation on the line**: the wavelets
  `Ψ_n^{a,b,c}(x) = e^{inc} ψ_n^{a,b}(x)` satisfy
  `(∂_t − ∂_b² + (i/(2t)) ∂_c − 1/(4t)) Ψ_n^{√(2t),b,c}(x) = 0`, from
  `(∂_t − ∂_b²) ψ_n^{√(2t),b}(x) = (2n + 1)/(4t) ψ_n^{√(2t),b}(x)`
  (`hasDerivAt_hermiteWaveletFamily_sqrt`).

Classical. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial Real Complex Filter Topology Set
open scoped Nat FourierTransform

namespace ClassicalAnalysis

/-! ## The wavelets -/

/-- **The Hermite wavelets** `ψ_n(x) = e^{−x²/2} H_n(x)` on the real line. -/
def hermiteWavelet (n : ℕ) (x : ℝ) : ℝ :=
  rexp (-(x ^ 2) / 2) * aeval x (hermite n)

theorem hermiteWavelet_zero (x : ℝ) : hermiteWavelet 0 x = rexp (-(x ^ 2) / 2) := by
  simp [hermiteWavelet]

/-- `ψ_n(x) = (−1)ⁿ dⁿ/dxⁿ e^{−x²/2}`. -/
theorem hermiteWavelet_eq_iterate_deriv (n : ℕ) (x : ℝ) :
    hermiteWavelet n x = (-1 : ℝ) ^ n * deriv^[n] (fun y => rexp (-(y ^ 2 / 2))) x := by
  rw [hermiteWavelet, hermite_eq_deriv_gaussian']
  have h : rexp (-(x ^ 2) / 2) * rexp (x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  linear_combination ((-1 : ℝ) ^ n * deriv^[n] (fun y => rexp (-(y ^ 2 / 2))) x) * h

/-- `ψ_n′ = −ψ_{n+1}`, from `H_{n+1} = x H_n − H_n′`. -/
theorem hasDerivAt_hermiteWavelet (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteWavelet n) (-hermiteWavelet (n + 1) x) x := by
  have h1 : HasDerivAt (fun y : ℝ => aeval y (hermite n)) (aeval x (derivative (hermite n))) x :=
    (hermite n).hasDerivAt_aeval x
  have hq : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
    have := ((hasDerivAt_id x).mul (hasDerivAt_id x)).neg.div_const 2
    simp only [id, ← sq] at this
    exact this.congr_deriv (by ring)
  have h := hq.exp.mul h1
  refine h.congr_deriv ?_
  simp only [hermiteWavelet, hermite_succ, map_sub, map_mul, aeval_X]
  ring

/-- **The recurrence** `ψ_{n+2}(x) = x ψ_{n+1}(x) − (n + 1) ψ_n(x)`. -/
theorem hermiteWavelet_add_two (n : ℕ) (x : ℝ) :
    hermiteWavelet (n + 2) x = x * hermiteWavelet (n + 1) x - (n + 1) * hermiteWavelet n x := by
  simp only [hermiteWavelet, hermite_succ (n + 1), derivative_hermite_succ, map_sub, map_mul, aeval_X,
    map_natCast]
  push_cast
  ring

theorem integrable_hermiteWavelet (n : ℕ) : Integrable (hermiteWavelet n) :=
  (integrable_pow_mul_aeval_mul_gaussian 0 (hermite n) 1).congr
    (Eventually.of_forall fun y => by simp only [hermiteWavelet, pow_zero, one_mul]; ring)

theorem memLp_two_hermiteWavelet (n : ℕ) : MemLp (hermiteWavelet n) 2 volume :=
  (memLp_pow_mul_aeval_mul_gaussian 0 (hermite n) 1).ae_eq
    (Eventually.of_forall fun y => by simp only [hermiteWavelet, pow_zero, one_mul]; ring)

/-- **Zero momentum** `∫ ψ_n = ∫ e^{−x²/2} H_n(x) dx = 0` for `n > 0`. -/
theorem integral_hermiteWavelet {n : ℕ} (hn : n ≠ 0) : ∫ x, hermiteWavelet n x = 0 := by
  have h := integral_aeval_hermite_mul_aeval_hermite_mul_exp n 0
  simp only [hn, ↓reduceIte] at h
  rw [← h]
  congr 1
  funext x
  simp [hermiteWavelet, mul_comm]

/-! ## The Fourier transform -/

/-- `ĝ(ξ) = 𝓕g(ξ/(2π))`, mathlib's `𝓕g(η) = ∫ e^{−2πixη} g(x) dx`. -/
theorem waveletFourier_eq_fourier (g : ℝ → ℂ) (ξ : ℝ) : waveletFourier g ξ = 𝓕 g (ξ / (2 * π)) := by
  rw [waveletFourier, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext x
  rw [smul_eq_mul]
  congr 2
  push_cast
  field_simp

/-- `(g′)^(ξ) = iξ ĝ(ξ)` for `g`, `g′` integrable and `g` differentiable. -/
theorem waveletFourier_deriv {g : ℝ → ℂ} (hg : Integrable g) (hd : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) (ξ : ℝ) : waveletFourier (deriv g) ξ = I * ξ * waveletFourier g ξ := by
  rw [waveletFourier_eq_fourier, waveletFourier_eq_fourier, Real.fourier_deriv hg hd hg']
  simp only [smul_eq_mul]
  congr 1
  push_cast
  field_simp

theorem waveletFourier_neg (g : ℝ → ℂ) (ξ : ℝ) : waveletFourier (fun x => -g x) ξ = -waveletFourier g ξ := by
  simp only [waveletFourier, mul_neg, integral_neg]

/-- **`ψ̂_n(ξ) = √(2π) (−i)ⁿ ξⁿ e^{−ξ²/2}`**. -/
theorem waveletFourier_hermiteWavelet (n : ℕ) (ξ : ℝ) :
    waveletFourier (fun x => (hermiteWavelet n x : ℂ)) ξ =
      (√(2 * π) : ℂ) * (-I) ^ n * (ξ : ℂ) ^ n * (rexp (-(ξ ^ 2) / 2) : ℂ) := by
  induction n generalizing ξ with
  | zero =>
    have h0 : (fun x => (hermiteWavelet 0 x : ℂ)) = fun y => (hermiteFunction 0 y : ℂ) := by
      funext y; rw [hermiteWavelet_zero, hermiteFunction_zero]
    rw [waveletFourier_eq_fourier, h0, fourier_hermiteFunction_zero, hermiteFunction_zero]
    field_simp
  | succ n ih =>
    set A : ℝ → ℂ := fun x => (hermiteWavelet n x : ℂ)
    have hdA : ∀ y, HasDerivAt A ((-hermiteWavelet (n + 1) y : ℝ) : ℂ) y :=
      fun y => (hasDerivAt_hermiteWavelet n y).ofReal_comp
    have hD : deriv A = fun y => -(hermiteWavelet (n + 1) y : ℂ) :=
      funext fun y => by rw [(hdA y).deriv]; push_cast; ring
    have hA : Integrable A := (integrable_hermiteWavelet n).ofReal
    have hdiff : Differentiable ℝ A := fun y => (hdA y).differentiableAt
    have hDint : Integrable (deriv A) := by rw [hD]; exact (integrable_hermiteWavelet (n + 1)).ofReal.neg
    have h := waveletFourier_deriv hA hdiff hDint ξ
    rw [hD, waveletFourier_neg, ih] at h
    have h' : waveletFourier (fun x => (hermiteWavelet (n + 1) x : ℂ)) ξ =
        -(I * ξ * ((√(2 * π) : ℂ) * (-I) ^ n * (ξ : ℂ) ^ n * (rexp (-(ξ ^ 2) / 2) : ℂ))) := by
      rw [← h]; ring
    rw [h']
    ring

/-- `|ψ̂_n(ξ)| = √(2π) |ξ|ⁿ e^{−ξ²/2}`. -/
theorem norm_waveletFourier_hermiteWavelet (n : ℕ) (ξ : ℝ) :
    ‖waveletFourier (fun x => (hermiteWavelet n x : ℂ)) ξ‖ = √(2 * π) * |ξ| ^ n * rexp (-ξ ^ 2 / 2) := by
  rw [waveletFourier_hermiteWavelet]
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]

/-- `|ψ̂_n(ξ)|² = 2π ξ^{2n} e^{−ξ²}`. -/
theorem norm_sq_waveletFourier_hermiteWavelet (n : ℕ) (ξ : ℝ) :
    ‖waveletFourier (fun x => (hermiteWavelet n x : ℂ)) ξ‖ ^ 2 = 2 * π * (ξ ^ (2 * n) * rexp (-ξ ^ 2)) := by
  rw [waveletFourier_hermiteWavelet]
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have he : rexp (-ξ ^ 2 / 2) ^ 2 = rexp (-ξ ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _), mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), ← abs_pow, sq_abs, ← pow_mul, he, mul_comm n 2]
  ring

/-- The admissibility integrand of `ψ_n`, `n ≥ 1`: `|ψ̂_n(ξ)|²/|ξ| = 2π |ξ|^{2n−1} e^{−ξ²}`. -/
theorem norm_sq_waveletFourier_hermiteWavelet_div {n : ℕ} (hn : 1 ≤ n) (ξ : ℝ) :
    ‖waveletFourier (fun x => (hermiteWavelet n x : ℂ)) ξ‖ ^ 2 / |ξ| =
      2 * π * (|ξ| ^ (2 * n - 1) * rexp (-|ξ| ^ 2)) := by
  rw [norm_sq_waveletFourier_hermiteWavelet, sq_abs]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [show 2 * n - 1 ≠ 0 by omega, show 2 * n ≠ 0 by omega]
  · have h : ξ ^ (2 * n) = |ξ| ^ (2 * n - 1) * |ξ| := by
      rw [← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega, pow_mul, pow_mul, sq_abs]
    rw [h]
    field_simp

/-- `∫ |ξ|^{2n−1} e^{−ξ²} dξ = (n − 1)!`, `n ≥ 1`. -/
theorem integral_abs_pow_mul_exp_neg_sq {n : ℕ} (hn : 1 ≤ n) :
    ∫ ξ : ℝ, |ξ| ^ (2 * n - 1) * rexp (-|ξ| ^ 2) = (n - 1)! := by
  rw [integral_comp_abs (f := fun ξ => ξ ^ (2 * n - 1) * rexp (-ξ ^ 2))]
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := ((2 * n - 1 : ℕ) : ℝ)) two_pos
    (by have : (0 : ℝ) ≤ ((2 * n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
  have he : ∫ x in Ioi (0 : ℝ), x ^ (2 * n - 1) * rexp (-x ^ 2) =
      ∫ x in Ioi (0 : ℝ), x ^ (((2 * n - 1 : ℕ) : ℝ)) * rexp (-x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [Real.rpow_natCast, Real.rpow_two]
  rw [he, h]
  have hq : ((((2 * n - 1 : ℕ) : ℝ)) + 1) / 2 = ((n - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hn]; push_cast; ring
  rw [hq, Real.Gamma_nat_eq_factorial]
  ring

theorem integrable_abs_pow_mul_exp_neg_sq (k : ℕ) : Integrable fun ξ : ℝ => |ξ| ^ k * rexp (-|ξ| ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (k : ℝ))
    (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _; linarith)
  refine (h.norm).congr (Eventually.of_forall fun ξ => ?_)
  show ‖ξ ^ (k : ℝ) * rexp (-1 * ξ ^ 2)‖ = |ξ| ^ k * rexp (-|ξ| ^ 2)
  rw [Real.rpow_natCast, norm_mul, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (Real.exp_pos _).le, sq_abs,
    neg_one_mul]

/-- **The Hermite wavelets are admissible**, `n ≥ 1`. -/
theorem waveletAdmissible_hermiteWavelet {n : ℕ} (hn : 1 ≤ n) :
    WaveletAdmissible fun x => (hermiteWavelet n x : ℂ) := by
  rw [WaveletAdmissible]
  simp_rw [norm_sq_waveletFourier_hermiteWavelet_div hn]
  exact (integrable_abs_pow_mul_exp_neg_sq (2 * n - 1)).const_mul _

/-- **The admissibility constant** `C_n = ∫ |ψ̂_n(ξ)|²/|ξ| dξ = 2π (n − 1)!`, `n ≥ 1`. -/
theorem waveletAdmissibilityConst_hermiteWavelet {n : ℕ} (hn : 1 ≤ n) :
    waveletAdmissibilityConst (fun x => (hermiteWavelet n x : ℂ)) = 2 * π * (n - 1)! := by
  rw [waveletAdmissibilityConst]
  simp_rw [norm_sq_waveletFourier_hermiteWavelet_div hn]
  rw [integral_const_mul, integral_abs_pow_mul_exp_neg_sq hn]

/-- **The Marr wavelet ("Mexican hat")**: `ψ₂(x) = −(1 − x²) e^{−x²/2}`. -/
theorem hermiteWavelet_two (x : ℝ) : hermiteWavelet 2 x = -(1 - x ^ 2) * rexp (-(x ^ 2) / 2) := by
  simp only [hermiteWavelet, hermite_succ, hermite_zero, derivative_X, derivative_one, derivative_mul,
    map_sub, map_mul, aeval_X, map_one]
  simp
  ring

/-- `ψ̂₂(ξ) = −√(2π) ξ² e^{−ξ²/2}`. -/
theorem waveletFourier_hermiteWavelet_two (ξ : ℝ) :
    waveletFourier (fun x => (hermiteWavelet 2 x : ℂ)) ξ = -(√(2 * π) : ℂ) * (ξ : ℂ) ^ 2 * (rexp (-(ξ ^ 2) / 2) : ℂ) := by
  rw [waveletFourier_hermiteWavelet]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `C₂ = 2π`. -/
theorem waveletAdmissibilityConst_hermiteWavelet_two :
    waveletAdmissibilityConst (fun x => (hermiteWavelet 2 x : ℂ)) = 2 * π := by
  rw [waveletAdmissibilityConst_hermiteWavelet (by norm_num)]
  norm_num

/-- **The Mexican hat `g(x) = (1 − x²) e^{−x²/2}` is admissible**, `g = −ψ₂`. -/
theorem waveletAdmissible_mexicanHat :
    WaveletAdmissible fun x => (((1 - x ^ 2) * rexp (-(x ^ 2) / 2) : ℝ) : ℂ) := by
  have h := waveletAdmissible_hermiteWavelet (n := 2) (by norm_num)
  have e : (fun x : ℝ => (((1 - x ^ 2) * rexp (-(x ^ 2) / 2) : ℝ) : ℂ)) =
      fun x => -(hermiteWavelet 2 x : ℂ) := funext fun x => by rw [hermiteWavelet_two]; push_cast; ring
  rw [WaveletAdmissible, e]
  simp_rw [waveletFourier_neg, norm_neg]
  exact h

/-- **`∫ ψ₀ = ∫ e^{−x²/2} dx = √(2π)`**, so `ψ₀` is not admissible. -/
theorem integral_hermiteWavelet_zero :
    ∫ x, hermiteWavelet 0 x = √(2 * π) ∧ ¬ WaveletAdmissible fun x => (hermiteWavelet 0 x : ℂ) := by
  have h : ∫ x, hermiteWavelet 0 x = √(2 * π) := by
    simp_rw [hermiteWavelet_zero]
    have := integral_gaussian (1 / 2)
    simp only [neg_mul, one_div, div_inv_eq_mul] at this
    rw [show (fun x : ℝ => rexp (-(x ^ 2) / 2)) = fun x => rexp (-(2⁻¹ * x ^ 2)) from funext fun x => by ring_nf,
      this, mul_comm]
  refine ⟨h, fun hC => ?_⟩
  have h0 := integral_eq_zero_of_waveletAdmissible (integrable_hermiteWavelet 0).ofReal hC
  rw [integral_ofReal, h] at h0
  have : (0 : ℝ) < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  exact this.ne' (Complex.ofReal_eq_zero.1 h0)

/-- **The holomorphic extension**: `z ↦ e^{−z²/2}` is entire, with restriction `ψ₀` to the real line. -/
theorem differentiable_cexp_neg_sq_div_two :
    Differentiable ℂ (fun z : ℂ => cexp (-(z ^ 2) / 2)) ∧
      ∀ x : ℝ, cexp (-((x : ℂ) ^ 2) / 2) = (hermiteWavelet 0 x : ℂ) := by
  refine ⟨by fun_prop, fun x => ?_⟩
  rw [hermiteWavelet_zero, Complex.ofReal_exp]
  push_cast
  ring_nf

/-! ## The generating function -/

/-- **The generating function** `e^{−z²/2} = ∑ₙ ψ_n(x) (−iy)ⁿ/n! = ∑ₙ (−iy)ⁿ/n! e^{−x²/2} H_n(x)`,
`z = x + iy`. -/
theorem hasSum_hermiteWavelet_generating (x y : ℝ) :
    HasSum (fun n : ℕ => (1 / n ! : ℂ) * (hermiteWavelet n x : ℂ) * (-I * y) ^ n)
      (cexp (-((x + y * I) ^ 2) / 2)) := by
  have h := (hasSum_hermite_mul_pow_div_factorial (x : ℂ) (-I * y)).mul_left (rexp (-(x ^ 2) / 2) : ℂ)
  convert h using 1
  · funext n
    simp only [hermiteWavelet, Complex.ofReal_mul, ofReal_aeval_hermite]
    ring
  · rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-! ## The dilated translates -/

/-- **`(g^{a,b})^(ξ) = √a e^{−ibξ} ĝ(aξ)`**, `a > 0`. -/
theorem waveletFourier_waveletDilateTranslate (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (b ξ : ℝ) :
    waveletFourier (waveletDilateTranslate g a b) ξ =
      (√a : ℂ) * cexp (-(I * b * ξ)) * waveletFourier g (a * ξ) := by
  set G : ℝ → ℂ := fun y => cexp (-(I * ξ * (a * y + b))) * (((√a)⁻¹ : ℝ) : ℂ) * g y
  have h1 : waveletFourier (waveletDilateTranslate g a b) ξ = ∫ x, G ((x - b) / a) := by
    rw [waveletFourier]
    congr 1
    funext x
    simp only [G, waveletDilateTranslate, Complex.real_smul]
    have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have : (a : ℂ) * (((x - b) / a : ℝ) : ℂ) + b = x := by push_cast; field_simp; ring
    rw [this]
    ring
  rw [h1, integral_sub_right_eq_self (fun x => G (x / a)) b, Measure.integral_comp_div G a,
    abs_of_pos ha]
  simp only [G, waveletFourier]
  rw [← integral_smul, ← integral_const_mul]
  congr 1
  funext y
  rw [Complex.real_smul]
  have hs : (√a : ℝ) * √a = a := Real.mul_self_sqrt ha.le
  have hs0 : ((√a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 ha).ne'
  have ha' : (a : ℂ) = ((√a : ℝ) : ℂ) * ((√a : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, hs]
  have key : (a : ℂ) * ((√a : ℝ) : ℂ)⁻¹ = ((√a : ℝ) : ℂ) := by
    rw [ha']; field_simp
  have e1 : cexp (-(I * ξ * (a * y + b))) = cexp (-(I * (a * ξ) * y)) * cexp (-(I * b * ξ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  push_cast
  rw [e1]
  linear_combination (cexp (-(I * (a * ξ) * y)) * cexp (-(I * b * ξ)) * g y) * key

/-- **`ψ̂_n^{a,b}(ξ) = √(2πa) (−i)ⁿ aⁿ ξⁿ e^{−ibξ} e^{−a²ξ²/2}`**, `a > 0`. -/
theorem waveletFourier_waveletDilateTranslate_hermiteWavelet (n : ℕ) {a : ℝ} (ha : 0 < a) (b ξ : ℝ) :
    waveletFourier (waveletDilateTranslate (fun x => (hermiteWavelet n x : ℂ)) a b) ξ =
      (√(2 * π * a) : ℂ) * (-I) ^ n * (a : ℂ) ^ n * (ξ : ℂ) ^ n * cexp (-(I * b * ξ)) *
        (rexp (-(a ^ 2 * ξ ^ 2) / 2) : ℂ) := by
  rw [waveletFourier_waveletDilateTranslate _ ha, waveletFourier_hermiteWavelet,
    Real.sqrt_mul (by positivity) a]
  push_cast
  ring_nf

/-- **The printed Fourier transform of the family is false**, `n ≥ 1`:
`ψ̂_n^{a,b}(ξ) = √(2πa) iⁿ ξⁿ e^{−iabξ} e^{−a²ξ²/2}` fails at `a = 2`, `b = 0`, `ξ = 1`. -/
theorem not_forall_waveletFourier_waveletDilateTranslate_hermiteWavelet_printed {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ a : ℝ, 0 < a → ∀ b ξ : ℝ,
      waveletFourier (waveletDilateTranslate (fun x => (hermiteWavelet n x : ℂ)) a b) ξ =
        (√(2 * π * a) : ℂ) * I ^ n * (ξ : ℂ) ^ n * cexp (-(I * a * b * ξ)) *
          (rexp (-(a ^ 2 * ξ ^ 2) / 2) : ℂ) := by
  intro h
  have h1 := (waveletFourier_waveletDilateTranslate_hermiteWavelet n two_pos 0 1).symm.trans (h 2 two_pos 0 1)
  have h2 := congrArg norm h1
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one, Complex.ofReal_zero,
    mul_zero, neg_zero, Complex.exp_zero, Complex.ofReal_one, one_pow] at h2
  have hpos : 0 < ‖(√(2 * π * 2) : ℂ)‖ * ‖(rexp (-(2 ^ 2 * 1 ^ 2) / 2) : ℂ)‖ := by
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.2 (by positivity)), abs_of_pos (Real.exp_pos _)]
    positivity
  have h3 : ‖((2 : ℝ) : ℂ)‖ ^ n = 1 := by
    have := h2
    nlinarith [this, hpos]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos two_pos] at h3
  have : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
  linarith

/-! ## The wavelet equation on the line -/

/-- The dilated translates `ψ_n^{a,b}(x) = a^{−1/2} ψ_n((x − b)/a)`, real valued. -/
def hermiteWaveletFamily (n : ℕ) (a b x : ℝ) : ℝ := (√a)⁻¹ * hermiteWavelet n ((x - b) / a)

/-- `∂_b ψ_n^{a,b}(x) = a⁻¹ ψ_{n+1}^{a,b}(x)`. -/
theorem hasDerivAt_hermiteWaveletFamily_b (n : ℕ) (a b x : ℝ) :
    HasDerivAt (fun b' => hermiteWaveletFamily n a b' x) (a⁻¹ * hermiteWaveletFamily (n + 1) a b x) b := by
  have hy : HasDerivAt (fun b' : ℝ => (x - b') / a) (-a⁻¹) b := by
    have := ((hasDerivAt_const b x).sub (hasDerivAt_id b)).div_const a
    simpa [div_eq_mul_inv] using this
  have h := ((hasDerivAt_hermiteWavelet n ((x - b) / a)).comp b hy).const_mul (√a)⁻¹
  refine h.congr_deriv ?_
  simp only [hermiteWaveletFamily]
  ring

/-- `ψ_n^{√(2t),b}(x) = (2t)^{−1/4} ψ_n((2t)^{−1/2}(x − b))`, `t > 0`. -/
theorem hermiteWaveletFamily_sqrt_eq (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : ℝ) :
    hermiteWaveletFamily n √(2 * t) b x =
      (2 * t) ^ (-(1 : ℝ) / 4) * hermiteWavelet n ((2 * t) ^ (-(1 : ℝ) / 2) * (x - b)) := by
  have h2t : 0 ≤ 2 * t := by positivity
  have h1 : (√(√(2 * t)))⁻¹ = (2 * t) ^ (-(1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h2t, ← Real.rpow_neg h2t]; norm_num
  have h2 : (x - b) / √(2 * t) = (2 * t) ^ (-(1 : ℝ) / 2) * (x - b) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg h2t, mul_comm]; norm_num
  rw [hermiteWaveletFamily, h1, h2]

/-- **The heat-type equation of the family**: `∂_t ψ_n^{√(2t),b}(x) = (2n + 1)/(4t) ψ_n^{√(2t),b}(x) +
(2t)^{−1} ψ_{n+2}^{√(2t),b}(x)`, the last term `∂_b² ψ_n^{√(2t),b}(x)`, `t > 0`. -/
theorem hasDerivAt_hermiteWaveletFamily_sqrt (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : ℝ) :
    HasDerivAt (fun s => hermiteWaveletFamily n √(2 * s) b x)
      ((2 * n + 1) / (4 * t) * hermiteWaveletFamily n √(2 * t) b x +
        (2 * t)⁻¹ * hermiteWaveletFamily (n + 2) √(2 * t) b x) t := by
  have h2t : 0 < 2 * t := by positivity
  have hc : HasDerivAt (fun s : ℝ => (2 * s) ^ (-(1 : ℝ) / 4))
      (2 * (-(1 : ℝ) / 4) * (2 * t) ^ (-(1 : ℝ) / 4 - 1)) t := by
    have := ((hasDerivAt_id t).const_mul 2).rpow_const (p := -(1 : ℝ) / 4) (Or.inl h2t.ne')
    simpa using this
  have hs : HasDerivAt (fun s : ℝ => (2 * s) ^ (-(1 : ℝ) / 2) * (x - b))
      (2 * (-(1 : ℝ) / 2) * (2 * t) ^ (-(1 : ℝ) / 2 - 1) * (x - b)) t := by
    have := ((hasDerivAt_id t).const_mul 2).rpow_const (p := -(1 : ℝ) / 2) (Or.inl h2t.ne')
    simpa using this.mul_const (x - b)
  set y := (2 * t) ^ (-(1 : ℝ) / 2) * (x - b) with hy
  have h := hc.mul ((hasDerivAt_hermiteWavelet n y).comp t hs)
  have hev : (fun s => hermiteWaveletFamily n √(2 * s) b x) =ᶠ[𝓝 t]
      fun s => (2 * s) ^ (-(1 : ℝ) / 4) * hermiteWavelet n ((2 * s) ^ (-(1 : ℝ) / 2) * (x - b)) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [hermiteWaveletFamily_sqrt_eq n hs]
  have hy2 : (2 * t) ^ (-(1 : ℝ) / 2 - 1) * (x - b) = (2 * t)⁻¹ * y := by
    rw [Real.rpow_sub h2t, Real.rpow_one]; simp only [y]; field_simp
  have hc2 : (2 * t) ^ (-(1 : ℝ) / 4 - 1) = (2 * t)⁻¹ * (2 * t) ^ (-(1 : ℝ) / 4) := by
    rw [Real.rpow_sub h2t, Real.rpow_one]; field_simp
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [hermiteWaveletFamily_sqrt_eq n ht, hermiteWaveletFamily_sqrt_eq (n + 2) ht, hermiteWavelet_add_two, hc2,
    mul_assoc (2 * (-(1 : ℝ) / 2)), hy2, ← hy]
  field_simp
  ring

/-- **The phase wavelets** `Ψ_n^{a,b,c}(x) = e^{inc} ψ_n^{a,b}(x)` on the line. -/
def hermitePhaseWavelet (n : ℕ) (a b c x : ℝ) : ℂ := cexp (n * c * I) * hermiteWaveletFamily n a b x

/-- **The wavelet equation on the line**:
`(∂_t − ∂_b² + (i/(2t)) ∂_c − 1/(4t)) Ψ_n^{√(2t),b,c}(x) = 0`, `t > 0`. -/
theorem hermitePhaseWavelet_equation (n : ℕ) {t : ℝ} (ht : 0 < t) (b c x : ℝ) :
    deriv (fun s => hermitePhaseWavelet n √(2 * s) b c x) t -
        deriv^[2] (fun b' => hermitePhaseWavelet n √(2 * t) b' c x) b +
        I / (2 * t) * deriv (fun c' => hermitePhaseWavelet n √(2 * t) b c' x) c -
        1 / (4 * t) * hermitePhaseWavelet n √(2 * t) b c x = 0 := by
  have h2t : 0 < 2 * t := by positivity
  have ht' : (√(2 * t))⁻¹ * (√(2 * t))⁻¹ = (2 * t)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h2t.le]
  have hT : deriv (fun s => hermitePhaseWavelet n √(2 * s) b c x) t =
      cexp (n * c * I) * (((2 * n + 1) / (4 * t) * hermiteWaveletFamily n √(2 * t) b x +
        (2 * t)⁻¹ * hermiteWaveletFamily (n + 2) √(2 * t) b x : ℝ) : ℂ) :=
    (((hasDerivAt_hermiteWaveletFamily_sqrt n ht b x).ofReal_comp).const_mul _).deriv
  have hB1 : deriv (fun b' => hermitePhaseWavelet n √(2 * t) b' c x) =
      fun b' => cexp (n * c * I) * (((√(2 * t))⁻¹ * hermiteWaveletFamily (n + 1) √(2 * t) b' x : ℝ) : ℂ) :=
    funext fun b' => (((hasDerivAt_hermiteWaveletFamily_b n _ b' x).ofReal_comp).const_mul _).deriv
  have hB2 : deriv (fun b' => cexp (n * c * I) *
      (((√(2 * t))⁻¹ * hermiteWaveletFamily (n + 1) √(2 * t) b' x : ℝ) : ℂ)) b =
        cexp (n * c * I) * (((√(2 * t))⁻¹ * ((√(2 * t))⁻¹ *
          hermiteWaveletFamily (n + 1 + 1) √(2 * t) b x) : ℝ) : ℂ) :=
    (((((hasDerivAt_hermiteWaveletFamily_b (n + 1) _ b x).const_mul (√(2 * t))⁻¹).ofReal_comp)).const_mul _).deriv
  have hC : deriv (fun c' => hermitePhaseWavelet n √(2 * t) b c' x) c =
      n * I * cexp (n * c * I) * hermiteWaveletFamily n √(2 * t) b x := by
    have h1 : HasDerivAt (fun c' : ℝ => (n : ℂ) * c' * I) (n * I) c := by
      have := ((hasDerivAt_id (c : ℂ)).comp_ofReal (z := c)).const_mul ((n : ℂ)) |>.mul_const I
      simpa using this
    exact (h1.cexp.mul_const _).deriv.trans (by ring)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rw [hT, hB1, hB2, hC, hermitePhaseWavelet, show n + 1 + 1 = n + 2 by ring, ← mul_assoc (√(2 * t))⁻¹, ht']
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

end ClassicalAnalysis
