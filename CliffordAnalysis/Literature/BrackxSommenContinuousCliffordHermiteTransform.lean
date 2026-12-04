/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.HermiteWaveletLine
public import CliffordAnalysis.Transform.CliffordHermitePhaseCWT
public import CliffordAnalysis.Transform.CliffordHermiteWaveletSignals
public import CliffordAnalysis.Transform.CliffordWaveletSpin

/-!
# [BSch]: The continuous Clifford–Hermite wavelet transform

F. Brackx and F. Sommen, "The continuous Clifford–Hermite wavelet transform," manuscript, Ghent
University, undated (the PDF was produced from the authors' LaTeX source); no publication under this
title was found in zbMATH, Crossref or Biblio UGent.  It is a shorter companion of [BS00], whose
§§2–3 it repeats nearly word for word, with a section of its own on the Hermite wavelets of the real
line.  Read in full in the authors' LaTeX source and its PDF (15 pp.), whose page numbers the
docstrings give; every formula was checked on the rendered pages.  §0, p. 1: introduction.  §1.1,
pp. 2–4: the Hermite wavelets on the real line and their CWT.  §1.2, pp. 4–5: the heat equation on
the line.  §1.3, pp. 5–6: the wavelet equation on the line.  §2.1, pp. 6–7: Clifford analysis.
§2.2, pp. 7–8: radial wavelet functions.  §2.3, pp. 8–9: the radial Hermite polynomials.  §2.4,
pp. 9–11: the Clifford–Hermite wavelets and their CWT.  §3.1, pp. 11–12: the heat equation.  §3.2,
pp. 12–13: the wavelet equation.  §3.3, pp. 13–15: new continuous wavelet transforms.  The paper has
no numbered statements or displays; every claim-making display is stated.

The setting.  On the line, `H_n` is mathlib's `Polynomial.hermite n`, `ψ_n` is `hermiteWavelet n`,
`ψ_n^{a,b}` is `waveletDilateTranslate` (`hermiteWaveletFamily` real valued), `ĝ(ξ) = ∫ e^{−iξx} g(x) dx`
is `waveletFourier`, `C_n = ∫ |ψ̂_n(ξ)|²/|ξ| dξ` is `waveletAdmissibilityConst`.  In `ℝᵐ`, `ℝ_{0,m}` is
`EuclideanCliffordAlgebra m`, `ℂ_m` the coordinates `CliffordCoordVec m` with `λ ↦ λ†`; `H_n` is
`cliffordHermiteRadial m 0 n`, `ψ_n` is `cliffordHermiteWavelet m n` (in `ℂ_m`, `cliffordHermiteWaveletC m n`),
`ψ_n^{a,b}` is `cliffordHermiteWaveletFamily` (in `ℂ_m`, `cliffordWaveletFamily`), `T_n^{wav}` is
`cliffordWaveletTransform`, `[F, G]` is `cliffordWaveletBracket C_n`, `C_n` is
`cliffordHermiteAdmissibility m n`, `f̂` is `cliffordHat`; `G₀` is `cliffordHermiteGenerating m`, `h_t` is
`euclideanHeatKernel m t`, `G_t` is `gaborTransform`.  In §3.3, `Ψ_n^{a,b,c} = e^{inc} ψ_n^{a,b}` is
`cliffordPhaseWavelet` (`cliffordHermitePhaseWavelet` for the wavelet equation), `𝒯_n` is
`cliffordPhaseTransform`, `{𝓕, 𝓖}` is `cliffordPhaseBracket`, `Ψ^{a,b,c}` and `𝒯` are
`cliffordHermiteCombinedWavelet` and `cliffordHermiteCombinedTransform`.

Where the formal statement departs from the paper:

* the CWT of §1.1 is the case `m = 1` of the Clifford transform, on `ℝ¹ = EuclideanSpace ℝ (Fin 1)` with
  `ℂ₁`-valued Schwartz signals (complex signals are the scalar ones), `ψ_n` entering as the scalar
  wavelet `x ↦ ψ_n(x₀) · 1` (`hermiteWaveletLine`); its admissibility constant is `C = π (n − 1)!`, the
  measure of the transform space is read as `C^{−1} a^{−2} da db` (the same `L²` space as with `C_n`);
* the signals of the Parseval formulae, reconstructions and reproducing properties are Schwartz
  functions, the reconstructions stated weakly; the isometries are given by the integrals almost
  everywhere; the heat equations of §§1.2 and 3.1 are stated on `Fin m → ℝ` (`m = 1` on the line), the
  heat solution for integrable, its initial value for continuous bounded `f`;
* "a real-analytic function can be uniquely extended to a monogenic function" is read locally, near
  `{0} × Ω`; "the Fourier transform of a function of radial type is of radial type" for `A(|x|)` and
  `x B(|x|)` integrable; the derivatives `∂_t` are taken in the coordinates of `ℝ_{0,m}`;
* `G₀(e^{ic}, ·)`, the CK extension at the complex point `x₀ = e^{ic}`, is read as its generating series,
  as in [BS00]; "`h = (2π)^{−1/2} ψ₀` cannot be used as a basic wavelet" is stated for `ψ₀`;
* the transforms `𝓕_n(√(2t), b, c)` of §3.3 are those of signals with values in `ℝ_{0,m}` and
  integrable coordinates (`cliffordHermitePhaseRealTransform`); the combined transform `𝒯 f` of an
  integrable signal; the closing claim on `𝒯 f(√(2t), b, c)` is read termwise, as the paper derives it
  from the claim on the `𝓕_n`;
* typographical slips read as intended: `∑ⁿ_{j=1}` for `∑ᵐ_{j=1}` (pp. 7–8), `exp(−|x|²)` for the weight
  `exp(−|x|²/2)` (p. 8), `g_t` for `h_t` (p. 5), `ψ̂_n(a, u)` for `ψ̂_n(a u)`, `ψ̂_m` for `ψ̂_n`, `C^{−1}`
  for `C_n^{−1}` (p. 10), `L₂(ℝ)` for `L₂(ℝᵐ)` (p. 11), the `Ψ^{a,b,c}` in the second line of the
  combined transform for `Ψ_n^{a,b,c}` (p. 14), and the missing measure in the inversion formula of §3.3
  (p. 13).

Not stated: the remarks on applications and history (pp. 1, 5, 7, 9), which make no mathematical claim;
the definitions of the windowed Fourier transform in higher dimension ("can be defined in a similar
manner", p. 11), of monogenicity and of the CK product.

The section *Errata* states the printed forms that the library refutes, each proved by one
declaration (`decisions.md` D25).

This file is [BSch]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Polynomial Set
open scoped RealInnerProductSpace Nat
open ClassicalAnalysis

namespace CliffordAnalysis.BSch

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "V₁" => CliffordCoordVec 1

/-! ## §0: introduction (p. 1) -/

/-- **[BSch, §0]**, p. 1: an admissible `g ∈ L¹` on the line has mean value zero. -/
theorem section_0_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) : ∫ x, g x = 0 :=
  integral_eq_zero_of_waveletAdmissible hg hC

/-- **[BSch, §0]**, p. 1: an admissible real `g ∈ L¹`, not a.e. zero, changes sign. -/
theorem section_0_oscillating {g : ℝ → ℝ} (hg : Integrable g) (hC : WaveletAdmissible fun x => (g x : ℂ))
    (hne : ¬ g =ᵐ[volume] 0) : 0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} :=
  exists_pos_neg_of_waveletAdmissible hg hC hne

/-- **[BSch, §0]**, p. 1: `g ∈ L¹` decays to zero at infinity, `∫_{|x|>R} |g| → 0`. -/
theorem section_0_decay {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun R : ℝ => ∫ x in {x : ℝ | R < |x|}, ‖g x‖) atTop (𝓝 0) :=
  tendsto_integral_norm_abs_gt hg

/-- **[BSch, §0]**, p. 1: the Mexican hat `g(x) = (1 − x²) e^{−x²/2}` is a wavelet: it is admissible. -/
theorem section_0_mexican_hat : WaveletAdmissible fun x => (((1 - x ^ 2) * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ) :=
  waveletAdmissible_mexicanHat

/-! ## §1.1: the Hermite wavelets on the real line (pp. 2–4) -/

/-- **[BSch, §1.1]**, p. 2: `H_n(x) = (−1)ⁿ e^{x²/2} dⁿ/dxⁿ e^{−x²/2}`. -/
theorem section_1_1_hermite (n : ℕ) (x : ℝ) :
    aeval x (hermite n) = (-1 : ℝ) ^ n * deriv^[n] (fun y => Real.exp (-(y ^ 2 / 2))) x * Real.exp (x ^ 2 / 2) :=
  hermite_eq_deriv_gaussian' n x

/-- **[BSch, §1.1]**, p. 2: the `H_n` are an orthogonal basis of `L²(ℝ, e^{−x²/2})`: the `H_n/√n!` are a
Hilbert basis of `L²(γ)`, `γ` the standard Gaussian. -/
theorem section_1_1_basis :
    ⇑hermiteGaussHilbertBasis = fun n => (√(n ! : ℝ))⁻¹ • hermiteGaussLp n :=
  coe_hermiteGaussHilbertBasis

/-- **[BSch, §1.1]**, p. 2: `∫ e^{−x²/2} H_n(x) H_m(x) dx = √(2π) n! δ_{nm}`. -/
theorem section_1_1_orthogonality (n n' : ℕ) :
    ∫ x, aeval x (hermite n) * aeval x (hermite n') * Real.exp (-(x ^ 2) / 2) =
      if n = n' then √(2 * π) * n' ! else 0 :=
  integral_aeval_hermite_mul_aeval_hermite_mul_exp n n'

/-- **[BSch, §1.1]**, p. 2: zero momentum, `∫ ψ_n = ∫ e^{−x²/2} H_n(x) dx = 0` for `n > 0`. -/
theorem section_1_1_zero_momentum {n : ℕ} (hn : n ≠ 0) : ∫ x, hermiteWavelet n x = 0 :=
  integral_hermiteWavelet hn

/-- **[BSch, §1.1]**, p. 2: `ψ_n(x) = e^{−x²/2} H_n(x) = (−1)ⁿ dⁿ/dxⁿ e^{−x²/2}`. -/
theorem section_1_1_wavelet (n : ℕ) (x : ℝ) :
    hermiteWavelet n x = (-1 : ℝ) ^ n * deriv^[n] (fun y => Real.exp (-(y ^ 2 / 2))) x :=
  hermiteWavelet_eq_iterate_deriv n x

/-- **[BSch, §1.1]**, p. 2: `ψ_n ∈ L¹ ∩ L²(ℝ)`. -/
theorem section_1_1_integrable (n : ℕ) : Integrable (hermiteWavelet n) ∧ MemLp (hermiteWavelet n) 2 volume :=
  ⟨integrable_hermiteWavelet n, memLp_two_hermiteWavelet n⟩

/-- **[BSch, §1.1]**, p. 2: the admissibility condition `C_n = ∫ |ψ̂_n(ξ)|²/|ξ| dξ < ∞`, `n > 0`. -/
theorem section_1_1_admissible {n : ℕ} (hn : 1 ≤ n) : WaveletAdmissible fun x => (hermiteWavelet n x : ℂ) :=
  waveletAdmissible_hermiteWavelet hn

/-- **[BSch, §1.1]**, p. 2: `ψ̂_n(ξ) = √(2π) (−i)ⁿ ξⁿ e^{−ξ²/2}`. -/
theorem section_1_1_fourier (n : ℕ) (ξ : ℝ) :
    waveletFourier (fun x => (hermiteWavelet n x : ℂ)) ξ =
      (√(2 * π) : ℂ) * (-Complex.I) ^ n * (ξ : ℂ) ^ n * (Real.exp (-(ξ ^ 2) / 2) : ℂ) :=
  waveletFourier_hermiteWavelet n ξ

/-- **[BSch, §1.1]**, p. 3: the Mexican hat `ψ₂(x) = −(1 − x²) e^{−x²/2}`. -/
theorem section_1_1_mexican_hat (x : ℝ) : hermiteWavelet 2 x = -(1 - x ^ 2) * Real.exp (-(x ^ 2) / 2) :=
  hermiteWavelet_two x

/-- **[BSch, §1.1]**, p. 3: `ψ̂₂(ξ) = −√(2π) ξ² e^{−ξ²/2}`. -/
theorem section_1_1_mexican_hat_fourier (ξ : ℝ) :
    waveletFourier (fun x => (hermiteWavelet 2 x : ℂ)) ξ =
      -(√(2 * π) : ℂ) * (ξ : ℂ) ^ 2 * (Real.exp (-(ξ ^ 2) / 2) : ℂ) :=
  waveletFourier_hermiteWavelet_two ξ

/-- **[BSch, §1.1]**, p. 3: `C₂ = 2π`. -/
theorem section_1_1_mexican_hat_constant : waveletAdmissibilityConst (fun x => (hermiteWavelet 2 x : ℂ)) = 2 * π :=
  waveletAdmissibilityConst_hermiteWavelet_two

/-- **[BSch, §1.1]**, p. 3: the generating function, `z = x + iy`,
`e^{−z²/2} = ∑ₙ ψ_n(x) (−iy)ⁿ/n! = ∑ₙ (−iy)ⁿ/n! e^{−x²/2} H_n(x)`. -/
theorem section_1_1_generating (x y : ℝ) :
    HasSum (fun n : ℕ => (1 / n ! : ℂ) * (hermiteWavelet n x : ℂ) * (-Complex.I * y) ^ n)
      (Complex.exp (-((x + y * Complex.I) ^ 2) / 2)) :=
  hasSum_hermiteWavelet_generating x y

/-- **[BSch, §1.1]**, p. 3: the generating function is holomorphic, the extension of the weight
`ψ₀(x) = e^{−x²/2}`. -/
theorem section_1_1_holomorphic :
    Differentiable ℂ (fun z : ℂ => Complex.exp (-(z ^ 2) / 2)) ∧
      ∀ x : ℝ, Complex.exp (-((x : ℂ) ^ 2) / 2) = (hermiteWavelet 0 x : ℂ) :=
  differentiable_cexp_neg_sq_div_two

/-- **[BSch, §1.1]**, p. 3, corrected: `ψ̂_n^{a,b}(ξ) = √(2πa) (−i)ⁿ aⁿ ξⁿ e^{−ibξ} e^{−a²ξ²/2}`, `a > 0`. -/
theorem section_1_1_family_fourier (n : ℕ) {a : ℝ} (ha : 0 < a) (b ξ : ℝ) :
    waveletFourier (waveletDilateTranslate (fun x => (hermiteWavelet n x : ℂ)) a b) ξ =
      (√(2 * π * a) : ℂ) * (-Complex.I) ^ n * (a : ℂ) ^ n * (ξ : ℂ) ^ n * Complex.exp (-(Complex.I * b * ξ)) *
        (Real.exp (-(a ^ 2 * ξ ^ 2) / 2) : ℂ) :=
  waveletFourier_waveletDilateTranslate_hermiteWavelet n ha b ξ

/-- **[BSch, §1.1]**, p. 3: `ψ_n` as a wavelet of `ℝ¹`, `x ↦ ψ_n(x₀) · 1`, with `ψ̂_n(u₀) · 1`. -/
theorem section_1_1_line (n : ℕ) (x u : E₁) :
    hermiteWaveletLine n x = ((hermiteWavelet n (x 0) : ℝ) : ℂ) • cliffordC 1 1 ∧
      cliffordHat (hermiteWaveletLine n) u =
        waveletFourier (fun x => (hermiteWavelet n x : ℂ)) (u 0) • cliffordC 1 1 :=
  ⟨hermiteWaveletLine_apply n x, cliffordHat_hermiteWaveletLine n u⟩

/-- **[BSch, §1.1]**, p. 3: `ψ_n` is admissible for the CWT with the constant `C = π (n − 1)!`, `n ≥ 1`. -/
theorem section_1_1_admissible_line {n : ℕ} (hn : 1 ≤ n) :
    CliffordWaveletAdmissible (hermiteWaveletLine n) (cliffordHermiteAdmissibility 1 n) :=
  cliffordWaveletAdmissible_hermiteWaveletLine hn

/-- **[BSch, §1.1]**, p. 3: `C_n = ∫ |ψ̂_n(ξ)|²/|ξ| dξ = 2C`, `n ≥ 1`. -/
theorem section_1_1_constant {n : ℕ} (hn : 1 ≤ n) :
    waveletAdmissibilityConst (fun x => (hermiteWavelet n x : ℂ)) = 2 * cliffordHermiteAdmissibility 1 n :=
  waveletAdmissibilityConst_hermiteWavelet_eq_two_mul hn

/-- **[BSch, §1.1]**, p. 3: `T_n^{wav}` maps `L²(ℝ)` into `L²(ℝ₊ × ℝ, C^{−1} a^{−2})` (as an isometry, given by
the integral almost everywhere). -/
theorem section_1_1_maps {n : ℕ} (hn : 1 ≤ n) (f : Lp V₁ 2 (volume : Measure E₁)) :
    cliffordWaveletL2 one_pos (cliffordHermiteAdmissibility_pos one_pos hn) (cliffordWaveletAdmissible_hermiteWaveletLine hn) f
      =ᵐ[cliffordWaveletMeasure 1 (cliffordHermiteAdmissibility 1 n)]
        fun p => cliffordWaveletTransform (hermiteWaveletLine n) f p.1 p.2 :=
  cliffordWaveletL2_ae_eq one_pos _ _ f

/-- **[BSch, §1.1]**, p. 3: `F_n(a, b) = ∫ (ψ_n^{a,b})† f = (2π)^{−1} ∫ (ψ̂_n^{a,b})† f̂`, `a > 0`. -/
theorem section_1_1_transform_fourier (n : ℕ) (f : SchwartzMap E₁ V₁) {a : ℝ} (ha : 0 < a) (b : E₁) :
    cliffordWaveletTransform (hermiteWaveletLine n) f a b =
      (((2 * π) ^ 1)⁻¹ : ℝ) • ∫ u, cliffordPairingC 1
        (cliffordHat (cliffordWaveletFamily (hermiteWaveletLine n) a b) u) (cliffordHat f u) :=
  cliffordWaveletTransform_eq_cliffordHat _ f ha b

/-- **[BSch, §1.1]**, p. 4: the image of `L²(ℝ)` is a closed subspace. -/
theorem section_1_1_closed {n : ℕ} (hn : 1 ≤ n) :
    IsClosed (Set.range (cliffordWaveletL2 one_pos (cliffordHermiteAdmissibility_pos one_pos hn)
      (cliffordWaveletAdmissible_hermiteWaveletLine hn))) :=
  isClosed_range_cliffordWaveletL2 one_pos _ _

/-- **[BSch, §1.1]**, p. 4: the reproducing property `F_n(a, b) = [K_n(a, b; ·, ·), F_n]`,
`K_n(a, b; ã, b̃) = T_n ψ_n^{a,b}(ã, b̃)`, with the constant `C`, for a Schwartz signal. -/
theorem section_1_1_reproducing {n : ℕ} (hn : 1 ≤ n) (f : SchwartzMap E₁ V₁) {a : ℝ} (ha : 0 < a) (b : E₁) :
    cliffordWaveletTransform (hermiteWaveletLine n) f a b =
      cliffordWaveletBracket (cliffordHermiteAdmissibility 1 n)
        (cliffordWaveletKernelFunction (hermiteWaveletLine n) a b) (cliffordWaveletTransform (hermiteWaveletLine n) f) :=
  cliffordWaveletTransform_eq_cliffordWaveletBracket_kernel one_pos (cliffordWaveletAdmissible_hermiteWaveletLine hn)
    (cliffordHermiteAdmissibility_pos one_pos hn).ne' f ha b

/-- **[BSch, §1.1]**, p. 4: the Parseval formula `⟨f, g⟩ = [F_n, G_n]`, with the constant `C`. -/
theorem section_1_1_parseval {n : ℕ} (hn : 1 ≤ n) (f g : SchwartzMap E₁ V₁) :
    cliffordWaveletBracket (cliffordHermiteAdmissibility 1 n) (cliffordWaveletTransform (hermiteWaveletLine n) f)
        (cliffordWaveletTransform (hermiteWaveletLine n) g) = ∫ x, cliffordPairingC 1 (f x) (g x) :=
  cliffordWaveletBracket_eq (m := 1) one_pos (cliffordWaveletAdmissible_hermiteWaveletLine hn)
    (cliffordHermiteAdmissibility_pos one_pos hn).ne' f g

/-- **[BSch, §1.1]**, p. 4: the inversion formula `f = C^{−1} ∫∫ ψ_n^{a,b} F_n(a, b) da/a² db`, weakly. -/
theorem section_1_1_inversion {n : ℕ} (hn : 1 ≤ n) (f g : SchwartzMap E₁ V₁) :
    (cliffordHermiteAdmissibility 1 n)⁻¹ • ∫ b, ∫ a in Set.Ioi (0 : ℝ), ((a ^ (1 + 1))⁻¹ : ℝ) •
        cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger 1 (g x))
          (cliffordWaveletFamily (hermiteWaveletLine n) a b x)) (cliffordWaveletTransform (hermiteWaveletLine n) f a b) =
      ∫ x, cliffordPairingC 1 (g x) (f x) :=
  cliffordWaveletTransform_reconstruction (m := 1) one_pos (cliffordWaveletAdmissible_hermiteWaveletLine hn)
    (cliffordHermiteAdmissibility_pos one_pos hn).ne' f g

/-! ## §1.2: the heat equation on the real line (pp. 4–5) -/

/-- **[BSch, §1.2]**, pp. 4–5: `∫ ψ₀ = ∫ e^{−x²/2} dx = √(2π)`, a non-vanishing zero momentum, so `ψ₀`
cannot be used as a basic wavelet. -/
theorem section_1_2_integral :
    ∫ x, hermiteWavelet 0 x = √(2 * π) ∧ ¬ WaveletAdmissible fun x => (hermiteWavelet 0 x : ℂ) :=
  integral_hermiteWavelet_zero

/-- **[BSch, §1.2]**, p. 5: `h_t(x) = (2t)^{−1/2} h(x/√(2t)) = (2√(πt))^{−1} e^{−x²/(4t)}`. -/
theorem section_1_2_window {t : ℝ} (ht : 0 < t) (x : Fin 1 → ℝ) :
    euclideanHeatKernel 1 t x = (2 * t) ^ (-((1 : ℕ) : ℝ) / 2) *
        ((2 * π) ^ (-((1 : ℕ) : ℝ) / 2) * Real.exp (-sqSum ((√(2 * t))⁻¹ • x) / 2)) ∧
      euclideanHeatKernel 1 t x = (2 ^ 1 * (π * t) ^ (((1 : ℕ) : ℝ) / 2))⁻¹ * Real.exp (-sqSum x / (4 * t)) :=
  euclideanHeatKernel_eq ht x

/-- **[BSch, §1.2]**, p. 5: `∫ h_t = 1`. -/
theorem section_1_2_normalization {t : ℝ} (ht : 0 < t) : ∫ x : Fin 1 → ℝ, euclideanHeatKernel 1 t x = 1 :=
  integral_euclideanHeatKernel ht

/-- **[BSch, §1.2]**, p. 5: `h_t` is a fundamental solution of the heat operator `∂_t − ∂_u²`. -/
theorem section_1_2_fundamental {t : ℝ} (ht : 0 < t) (z : Fin 1 → ℝ) :
    HasDerivAt (fun s => euclideanHeatKernel 1 s z)
      (∑ i, coordLineDeriv i (coordLineDeriv i (euclideanHeatKernel 1 t)) z) t :=
  hasDerivAt_euclideanHeatKernel_eq_sum ht z

/-- **[BSch, §1.2]**, p. 5: `G_t f(0, u) = ∫ f(x) h_t(x − u) dx`. -/
theorem section_1_2_gabor_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (t : ℝ)
    (f : (Fin 1 → ℝ) → G) (u : Fin 1 → ℝ) :
    gaborTransform 1 t f 0 u = euclideanHeatSolution 1 f u t :=
  gaborTransform_zero t f u

/-- **[BSch, §1.2]**, p. 5: `y(u, t) = G_t f(0, u)` solves `y_{uu} = y_t`. -/
theorem section_1_2_heat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Fin 1 → ℝ) → F}
    (hf : Integrable f) {t : ℝ} (ht : 0 < t) (u : Fin 1 → ℝ) :
    HasDerivAt (fun s => euclideanHeatSolution 1 f u s)
      (∑ i, coordLineDeriv i (coordLineDeriv i (fun v => euclideanHeatSolution 1 f v t)) u) t :=
  hasDerivAt_euclideanHeatSolution hf ht u

/-- **[BSch, §1.2]**, p. 5: the initial value `y(u, +0) = f(u)`. -/
theorem section_1_2_initial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : (Fin 1 → ℝ) → F} (hfc : Continuous f) {M : ℝ} (hfb : ∀ x, ‖f x‖ ≤ M) (u : Fin 1 → ℝ) :
    Tendsto (fun t => euclideanHeatSolution 1 f u t) (𝓝[>] 0) (𝓝 (f u)) :=
  tendsto_euclideanHeatSolution hfc hfb u

/-! ## §1.3: the wavelet equation on the real line (pp. 5–6) -/

/-- **[BSch, §1.3]**, p. 6: the wavelets `Ψ_n^{a,b,c}(x) = e^{inc} ψ_n^{a,b}(x)` solve
`(∂_t − ∂_b² + (i/(2t)) ∂_c − 1/(4t)) Ψ_n^{√(2t),b,c}(x) = 0`, `t > 0`. -/
theorem section_1_3_wavelet_equation (n : ℕ) {t : ℝ} (ht : 0 < t) (b c x : ℝ) :
    deriv (fun s => hermitePhaseWavelet n √(2 * s) b c x) t -
        deriv^[2] (fun b' => hermitePhaseWavelet n √(2 * t) b' c x) b +
        Complex.I / (2 * t) * deriv (fun c' => hermitePhaseWavelet n √(2 * t) b c' x) c -
        1 / (4 * t) * hermitePhaseWavelet n √(2 * t) b c x = 0 :=
  hermitePhaseWavelet_equation n ht b c x

/-! ## §2.1: Clifford analysis (pp. 6–7) -/

/-- **[BSch, §2.1]**, p. 6: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_2_1_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[BSch, §2.1]**, p. 6: the conjugation is the anti-involution with `ēⱼ = −eⱼ`. -/
theorem section_2_1_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j :=
  cliffordConj_generator j

/-- **[BSch, §2.1]**, p. 6: in `ℂ_m` the conjugation is conjugate linear, `ī = −i`. -/
theorem section_2_1_conjugation_complex {m : ℕ} (c : ℂ) (v : CliffordCoordVec m) :
    cliffordDagger m (c • v) = (starRingEnd ℂ c) • cliffordDagger m v :=
  cliffordDagger_smul c v

/-- **[BSch, §2.1]**, p. 7: the Dirac operator splits the Laplacian, `Δ = −∂²`. -/
theorem section_2_1_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BSch, §2.1]**, p. 7: for `m = 1` the monogenicity operator is the Cauchy–Riemann operator
`∂_{x₀} + i ∂_{x₁}`, `e₁` read as `i`. -/
theorem section_2_1_cauchy_riemann {F : ℝ × EuclideanPoint 1 → EuclideanCliffordAlgebra 1} {z : ℂ}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (complexToCK z)) :
    smoothCKDirac F (complexToCK z) = 0 ↔ DifferentiableAt ℂ (fun w => cliffordComplexHom (F (complexToCK w))) z :=
  smoothCKDirac_eq_zero_iff_differentiableAt hF

/-- **[BSch, §2.1]**, p. 7: a real-analytic function has a monogenic (CK) extension, near `{0} × Ω`. -/
theorem section_2_1_ck_extension {m : ℕ} (hm : m ≠ 0) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ U : Set (ℝ × EuclideanPoint m), IsOpen U ∧ (∀ x ∈ Ω, ((0 : ℝ), x) ∈ U) ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x :=
  exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt hm hf

/-- **[BSch, §2.1]**, p. 7: the CK extension is unique. -/
theorem section_2_1_ck_unique {m : ℕ} (hm : 1 ≤ m) {F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω W : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (h₁ : SmoothCKMonogenicOnNhd F₁ Ω)
    (h₂ : SmoothCKMonogenicOnNhd F₂ Ω) (hW : IsOpen W) (hWΩ : W ⊆ Ω) {p₀ : ℝ × EuclideanPoint m} (hp₀W : p₀ ∈ W)
    (hp₀ : p₀.1 = 0) (h : ∀ p ∈ W, p.1 = 0 → F₁ p = F₂ p) : Set.EqOn F₁ F₂ Ω :=
  eqOn_of_smoothCKMonogenicOnNhd hm hΩ hΩc h₁ h₂ hW hWΩ hp₀W hp₀ h

/-- **[BSch, §2.1]**, p. 7: `zⱼ ⊙ zₖ = CK(xⱼxₖ) = ½ (zⱼ zₖ + zₖ zⱼ)`, `zⱼ = xⱼ − x₀eⱼ`. -/
theorem section_2_1_ck_product {m : ℕ} (j k : Fin m) :
    ckProduct (ckFueterVariable j) (ckFueterVariable k) =
        ckFueterMonomial 1 (Finsupp.single j 1 + Finsupp.single k 1) ∧
      ckProduct (ckFueterVariable j) (ckFueterVariable k) =
        (2 : ℝ)⁻¹ • (ckFueterVariable j * ckFueterVariable k + ckFueterVariable k * ckFueterVariable j) :=
  ckProduct_ckFueterVariable_eq_symmetrized j k

/-! ## §2.2: radial wavelet functions (pp. 7–8) -/

/-- **[BSch, §2.2]**, p. 7: `|x|² = −x²`. -/
theorem section_2_2_square {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      (-euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self x

/-- **[BSch, §2.2]**, p. 7: functions of radial type `A(|x|) + x B(|x|)` are invariant under `SO(m)`, the
rotations `x ↦ s x s̄`, `s ∈ Spin(m)`. -/
theorem section_2_2_radial {m : ℕ} (A B : ℝ → ℝ) (s : spinGroup (euclideanQuadraticForm m))
    (x : EuclideanSpace ℝ (Fin m)) :
    A (euclideanNormSq (WithLp.ofLp (spinSandwich s x))) • (1 : EuclideanCliffordAlgebra m) +
        B (euclideanNormSq (WithLp.ofLp (spinSandwich s x))) • euclideanVec (spinSandwich s x) =
      (s : EuclideanCliffordAlgebra m) * (A (euclideanNormSq (WithLp.ofLp x)) • 1 +
        B (euclideanNormSq (WithLp.ofLp x)) • euclideanVec x) * star (s : EuclideanCliffordAlgebra m) :=
  radialType_spinSandwich A B s x

/-- **[BSch, §2.2]**, p. 7: the Fourier transform of a function of radial type is of radial type. -/
theorem section_2_2_fourier {m : ℕ} (hm : 0 < m) (A B : ℝ → ℂ)
    (hA : Integrable fun x : EuclideanSpace ℝ (Fin m) => A ‖x‖)
    (hB : ∀ w : EuclideanSpace ℝ (Fin m), Integrable fun x : EuclideanSpace ℝ (Fin m) => B ‖x‖ * (⟪x, w⟫ : ℂ)) :
    ∃ A' B' : ℝ → ℂ, ∀ u : EuclideanSpace ℝ (Fin m),
      cliffordHat (fun x => A ‖x‖ • cliffordC m 1 +
          ∑ j, (B ‖x‖ * x j) • cliffordC m (euclideanCliffordGenerator j)) u =
        A' ‖u‖ • cliffordC m 1 + ∑ j, (B' ‖u‖ * u j) • cliffordC m (euclideanCliffordGenerator j) :=
  cliffordHat_radialType hm A B hA hB

/-! ## §2.3: the radial Hermite polynomials (pp. 8–9) -/

/-- **[BSch, §2.3]**, p. 8: the monogenic extension `G₀` of the weight: `(∂_{x₀} + ∂_x) G₀ = 0`. -/
theorem section_2_3_monogenic {m : ℕ} (hm : 1 ≤ m) :
    SmoothCKMonogenicOnNhd (cliffordHermiteGenerating m) Set.univ :=
  smoothCKMonogenicOnNhd_cliffordHermiteGenerating hm

/-- **[BSch, §2.3]**, p. 8: `G₀(0, x) = e^{−|x|²/2} = ∏ⱼ e^{−xⱼ²/2}`. -/
theorem section_2_3_restriction {m : ℕ} (hm : 1 ≤ m) (x : EuclideanPoint m) :
    cliffordHermiteGenerating m (0, x) = Real.exp (-euclideanNormSq x / 2) • 1 ∧
      Real.exp (-euclideanNormSq x / 2) = ∏ j, Real.exp (-x j ^ 2 / 2) :=
  cliffordHermiteGenerating_zero_fst hm x

/-- **[BSch, §2.3]**, p. 8: `G₀ = exp(−z₁²/2) ⊙ ⋯ ⊙ exp(−z_m²/2)`. -/
theorem section_2_3_ck_product {m : ℕ} (hm : 1 ≤ m) : cliffordHermiteGenerating m = ckGaussian (-1 / 2) :=
  cliffordHermiteGenerating_eq_ckGaussian hm

/-- **[BSch, §§2.3–2.4]**, pp. 8–9: `G₀(x₀, x) = e^{−|x|²/2} ∑ₙ x₀ⁿ/n! H_n(x) = ∑ₙ x₀ⁿ/n! ψ_n(x)`. -/
theorem section_2_3_series {m : ℕ} (hm : 1 ≤ m) (p : ℝ × EuclideanPoint m) :
    HasSum (fun n => (p.1 ^ n / n !) • euclideanCliffordCoordinateEquiv m (cliffordHermiteWavelet m n p.2))
      (euclideanCliffordCoordinateEquiv m (cliffordHermiteGenerating m p)) :=
  hasSum_hermiteGenerating_cliffordHermiteWavelet hm p

/-- **[BSch, §2.3]**, p. 8: `H_{n+1}(x) = (x − ∂_x) H_n(x)`. -/
theorem section_2_3_recurrence {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 (n + 1) x =
      CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordHermiteRadial m 0 n x -
        smoothDirac (cliffordHermiteRadial m 0 n) x :=
  cliffordHermiteRadial_succ n x

/-- **[BSch, §2.3]**, p. 8: `H₀ = 1`, `H₁ = x`, `H₂ = x² + m = −|x|² + m`, `H₃ = x³ + (m + 2) x = x(−|x|² + m + 2)`,
`H₄ = x⁴ + 2(m + 2) x² + m(m + 2)`. -/
theorem section_2_3_first {m : ℕ} (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 0 x = 1 ∧
      cliffordHermiteRadial m 0 1 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x ∧
      cliffordHermiteRadial m 0 2 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 2 + (m : ℝ) • 1 ∧
      cliffordHermiteRadial m 0 2 x = (-euclideanNormSq x + m) • 1 ∧
      cliffordHermiteRadial m 0 3 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 3 +
        ((m : ℝ) + 2) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ∧
      cliffordHermiteRadial m 0 3 x =
        CliffordAlgebra.ι (euclideanQuadraticForm m) x * ((-euclideanNormSq x + m + 2) • 1) ∧
      cliffordHermiteRadial m 0 4 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 4 +
        (2 * ((m : ℝ) + 2)) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 2 + ((m : ℝ) * (m + 2)) • 1 :=
  cliffordHermiteRadial_le_four x

/-- **[BSch, §2.3]**, p. 8: the `H_n` are alternately scalar and vector valued, `H_n(x) = h(|x|²) x^{n mod 2}`. -/
theorem section_2_3_parity {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 n x = hermiteRadialProfile (m + 2 * 0) n (euclideanNormSq x) •
      CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ (n % 2) :=
  cliffordHermiteRadial_eq_profile_smul 0 n x

/-- **[BSch, §2.3]**, p. 8: `H_n(x) = (−1)ⁿ e^{|x|²/2} ∂ⁿ e^{−|x|²/2}`. -/
theorem section_2_3_rodrigues {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 n x = ((-1) ^ n * Real.exp (euclideanNormSq x / 2)) •
      (smoothDirac^[n] (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m))) x :=
  cliffordHermiteRadial_zero_eq_rodrigues n x

/-- **[BSch, §2.3]**, p. 8: `∫ e^{−|x|²/2} x^{n'} H_n(x) dx = 0` for `n' < n`. -/
theorem section_2_3_orthogonal_powers {m n n' : ℕ} (h : n' < n) :
    cliffordIntegral (fun x : EuclideanPoint m =>
      Real.exp (-euclideanNormSq x / 2) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ n' *
        cliffordHermiteRadial m 0 n x)) = 0 :=
  cliffordIntegral_gaussian_smul_ι_pow_mul_cliffordHermiteRadial h

/-- **[BSch, §2.3]**, p. 9: `∫ e^{−|x|²/2} H_{n'}(x) H_n(x) dx = 0` for `n' < n`. -/
theorem section_2_3_orthogonal {m n n' : ℕ} (hm : 0 < m) (h : n' < n) :
    cliffordIntegral (fun x : EuclideanPoint m =>
      Real.exp (-euclideanNormSq x / 2) • (cliffordHermiteRadial m 0 n' x * cliffordHermiteRadial m 0 n x)) = 0 :=
  cliffordIntegral_gaussian_smul_cliffordHermiteRadial_mul hm h

/-! ## §2.4: the Clifford–Hermite wavelets (pp. 9–11) -/

/-- **[BSch, §2.4]**, p. 9: zero momentum, `∫ e^{−|x|²/2} H_n(x) dx = 0`, `n > 0`. -/
theorem section_2_4_zero_momentum {m n : ℕ} (hn : 0 < n) :
    cliffordIntegral (fun x : EuclideanPoint m =>
      Real.exp (-euclideanNormSq x / 2) • cliffordHermiteRadial m 0 n x) = 0 :=
  cliffordIntegral_cliffordHermiteWavelet hn

/-- **[BSch, §2.4]**, p. 9: `ψ_n = e^{−|x|²/2} H_n = (−1)ⁿ ∂ⁿ e^{−|x|²/2}`. -/
theorem section_2_4_wavelet {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteWavelet m n x = ((-1 : ℝ) ^ n) • smoothDirac^[n]
      (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) x :=
  cliffordHermiteWavelet_eq_iterate_smoothDirac n x

/-- **[BSch, §2.4]**, p. 9: `ψ_n ∈ L¹ ∩ L²`. -/
theorem section_2_4_integrable {m : ℕ} (n : ℕ) :
    Integrable (cliffordHermiteWaveletC m n) ∧ MemLp (cliffordHermiteWaveletC m n) 2 :=
  ⟨integrable_cliffordHermiteWaveletC n, memLp_two_cliffordHermiteWaveletC n⟩

/-- **[BSch, §2.4]**, p. 9: the wavelets are radial, `SO(m)`-invariant, `ψ_n(s x s̄) = s ψ_n(x) s̄`. -/
theorem section_2_4_invariant {m : ℕ} (n : ℕ) (s : spinGroup (euclideanQuadraticForm m))
    (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteWavelet m n (WithLp.ofLp (spinSandwich s x)) =
      (s : EuclideanCliffordAlgebra m) * cliffordHermiteWavelet m n (WithLp.ofLp x) *
        star (s : EuclideanCliffordAlgebra m) :=
  cliffordHermiteWavelet_spinSandwich n s x

/-- **[BSch, §2.4]**, p. 9: the wavelets are alternately scalar and vector valued. -/
theorem section_2_4_parity {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteWavelet m n x =
      if Even n then (Real.exp (-euclideanNormSq x / 2) * hermiteRadialProfile m n (euclideanNormSq x)) • 1
      else (Real.exp (-euclideanNormSq x / 2) * hermiteRadialProfile m n (euclideanNormSq x)) •
        CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordHermiteWavelet_radialType n x

/-- **[BSch, §2.4]**, p. 9: `ψ_{2N} = (−Δ)ᴺ e^{−|x|²/2}`. -/
theorem section_2_4_marr {m : ℕ} (N : ℕ) :
    cliffordHermiteWavelet m (2 * N) = (fun f => -smoothLaplacian f)^[N]
      (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) :=
  cliffordHermiteWavelet_two_mul N

/-- **[BSch, §2.4]**, p. 9: `ψ̂_n^{a,b}(u) = e^{−i⟨b, u⟩} ψ̂_n^{a,0}(u) = a^{m/2} e^{−i⟨b, u⟩} ψ̂_n(a u)`. -/
theorem section_2_4_family_fourier {m : ℕ} (n : ℕ) {a : ℝ} (ha : 0 < a) (b u : EuclideanSpace ℝ (Fin m)) :
    cliffordHat (cliffordWaveletFamily (cliffordHermiteWaveletC m n) a b) u =
        Complex.exp (-(Complex.I * ⟪b, u⟫)) • cliffordHat (cliffordWaveletFamily (cliffordHermiteWaveletC m n) a 0) u ∧
      cliffordHat (cliffordWaveletFamily (cliffordHermiteWaveletC m n) a b) u =
        (a ^ ((m : ℝ) / 2)) • (Complex.exp (-(Complex.I * ⟪b, u⟫)) • cliffordHat (cliffordHermiteWaveletC m n) (a • u)) :=
  cliffordHat_cliffordWaveletFamily _ ha b u

/-- **[BSch, §2.4]**, p. 10: `T_n^{wav}` maps `L²(ℝᵐ)` into `L²(ℝ₊ × ℝᵐ, C_n^{−1} a^{−(m+1)})`. -/
theorem section_2_4_maps {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    (f : Lp (CliffordCoordVec m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    cliffordWaveletL2 hm (cliffordHermiteAdmissibility_pos hm hn) (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn) f
      =ᵐ[cliffordWaveletMeasure m (cliffordHermiteAdmissibility m n)]
        fun p => cliffordWaveletTransform (cliffordHermiteWaveletC m n) f p.1 p.2 :=
  cliffordWaveletL2_ae_eq hm _ _ f

/-- **[BSch, §2.4]**, p. 10: `F_n(a, b) = a^{−m/2} ∫ e^{−|x − b|²/(2a²)} H̄_n((x − b)/a) f(x) dx`. -/
theorem section_2_4_transform {m : ℕ} (n : ℕ) (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    cliffordWaveletTransform (cliffordHermiteWaveletC m n) f a b =
      (a ^ (-(m : ℝ) / 2)) • ∫ x, Real.exp (-‖x - b‖ ^ 2 / (2 * a ^ 2)) •
        cliffordCoordMul (cliffordC m (cliffordConj (cliffordHermiteRadial m 0 n (WithLp.ofLp (a⁻¹ • (x - b))))))
          (f x) :=
  cliffordWaveletTransform_cliffordHermiteWaveletC_eq n f a b

/-- **[BSch, §2.4]**, p. 10, the first line: `F_n(a, b) = (2π)^{−m} ∫ (ψ̂_n^{a,b}(u))† f̂(u) du`. -/
theorem section_2_4_fourier_1 {m : ℕ} (n : ℕ) (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m))
    {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin m)) :
    cliffordWaveletTransform (cliffordHermiteWaveletC m n) f a b =
      (((2 * π) ^ m)⁻¹ : ℝ) • ∫ u, cliffordPairingC m
        (cliffordHat (cliffordWaveletFamily (cliffordHermiteWaveletC m n) a b) u) (cliffordHat f u) :=
  cliffordWaveletTransform_eq_cliffordHat _ f ha b

/-- **[BSch, §2.4]**, p. 10, the second and third lines:
`F_n(a, b) = a^{m/2}/(2π)ᵐ ∫ e^{i⟨b, u⟩} (ψ̂_n(a u))† f̂(u) du = a^{m/2}/(2π)ᵐ ((ψ̂_n(a ·))† f̂)^(−b)`. -/
theorem section_2_4_fourier_2 {m : ℕ} (n : ℕ) (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m))
    {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin m)) :
    cliffordWaveletTransform (cliffordHermiteWaveletC m n) f a b =
        ((a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ)) • ∫ u, Complex.exp (Complex.I * ⟪b, u⟫) •
          cliffordCoordMul (cliffordDagger m (cliffordHat (cliffordHermiteWaveletC m n) (a • u))) (cliffordHat f u) ∧
      cliffordWaveletTransform (cliffordHermiteWaveletC m n) f a b =
        ((a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ)) • cliffordHat (fun u =>
          cliffordCoordMul (cliffordDagger m (cliffordHat (cliffordHermiteWaveletC m n) (a • u))) (cliffordHat f u)) (-b) :=
  cliffordWaveletTransform_eq_cliffordHat_dilate _ f ha b

/-- **[BSch, §2.4]**, p. 10, the first line of the Parseval chain:
`[T_n f, T_n g] = C_n^{−1}/(2π)^{2m} ∫∫ ((ψ̂_n(a ·))† f̂)^(−b)† ((ψ̂_n(a ·))† ĝ)^(−b) da/a db`. -/
theorem section_2_4_parseval_1 {m : ℕ} (n : ℕ) (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    cliffordWaveletBracket (cliffordHermiteAdmissibility m n) (cliffordWaveletTransform (cliffordHermiteWaveletC m n) f)
        (cliffordWaveletTransform (cliffordHermiteWaveletC m n) g) =
      ((cliffordHermiteAdmissibility m n)⁻¹ * ((2 * π) ^ (2 * m))⁻¹) • ∫ b, ∫ a in Set.Ioi (0 : ℝ), a⁻¹ •
        cliffordPairingC m
          (cliffordHat (fun u => cliffordCoordMul (cliffordDagger m (cliffordHat (cliffordHermiteWaveletC m n) (a • u)))
            (cliffordHat f u)) (-b))
          (cliffordHat (fun u => cliffordCoordMul (cliffordDagger m (cliffordHat (cliffordHermiteWaveletC m n) (a • u)))
            (cliffordHat g u)) (-b)) :=
  cliffordWaveletBracket_eq_integral_cliffordHat_neg _ f g _

/-- **[BSch, §2.4]**, p. 10, the second line of the Parseval chain:
`[T_n f, T_n g] = C_n^{−1}/(2π)ᵐ ∫∫ f̂(u)† ψ̂_n(a u) ψ̂_n(a u)† ĝ(u) da/a du`. -/
theorem section_2_4_parseval_2 {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    cliffordWaveletBracket (cliffordHermiteAdmissibility m n) (cliffordWaveletTransform (cliffordHermiteWaveletC m n) f)
        (cliffordWaveletTransform (cliffordHermiteWaveletC m n) g) =
      ((cliffordHermiteAdmissibility m n)⁻¹ * ((2 * π) ^ m)⁻¹) • ∫ u, ∫ a in Set.Ioi (0 : ℝ), a⁻¹ •
        cliffordPairingC m (cliffordHat f u)
          (cliffordCoordMul (cliffordWaveletHatKernel (cliffordHermiteWaveletC m n) (a • u)) (cliffordHat g u)) :=
  cliffordWaveletBracket_eq_integral_cliffordHat hm (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn) f g

/-- **[BSch, §2.4]**, p. 10: `∫₀^∞ |ψ̂_n(a u)|² da/a = ∫₀^∞ |ψ̂_n(r ω)|² dr/r = A_m^{−1} ∫ |ψ̂_n(ξ)|²/|ξ|ᵐ dξ = C_n`. -/
theorem section_2_4_admissibility {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) {u : EuclideanSpace ℝ (Fin m)}
    (hu : u ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), ‖cliffordHat (cliffordHermiteWaveletC m n) (a • u)‖ ^ 2 / a =
        ∫ r in Set.Ioi (0 : ℝ), ‖cliffordHat (cliffordHermiteWaveletC m n) (r • (‖u‖⁻¹ • u))‖ ^ 2 / r ∧
      ∫ r in Set.Ioi (0 : ℝ), ‖cliffordHat (cliffordHermiteWaveletC m n) (r • (‖u‖⁻¹ • u))‖ ^ 2 / r =
        ((sphereMeasure m).real Set.univ)⁻¹ *
          ∫ ξ : EuclideanSpace ℝ (Fin m), ‖cliffordHat (cliffordHermiteWaveletC m n) ξ‖ ^ 2 / ‖ξ‖ ^ m ∧
      ((sphereMeasure m).real Set.univ)⁻¹ *
          ∫ ξ : EuclideanSpace ℝ (Fin m), ‖cliffordHat (cliffordHermiteWaveletC m n) ξ‖ ^ 2 / ‖ξ‖ ^ m =
        cliffordHermiteAdmissibility m n :=
  cliffordHermiteWaveletC_admissibility_chain hm hn hu

/-- **[BSch, §2.4]**, p. 10: the Parseval formula `[F_n, G_n] = ⟨f, g⟩`. -/
theorem section_2_4_parseval {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    cliffordWaveletBracket (cliffordHermiteAdmissibility m n) (cliffordWaveletTransform (cliffordHermiteWaveletC m n) f)
        (cliffordWaveletTransform (cliffordHermiteWaveletC m n) g) = ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordWaveletBracket_eq hm (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn)
    (cliffordHermiteAdmissibility_pos hm hn).ne' f g

/-- **[BSch, §2.4]**, p. 10: `(2π)^{−m} ⟨f̂, ĝ⟩ = ⟨f, g⟩`. -/
theorem section_2_4_plancherel {m : ℕ} (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    (((2 * π) ^ m)⁻¹ : ℝ) • ∫ u, cliffordPairingC m (cliffordHat f u) (cliffordHat g u) =
      ∫ x, cliffordPairingC m (f x) (g x) :=
  integral_cliffordPairingC_cliffordHat f g

/-- **[BSch, §2.4]**, p. 10: the inversion formula `f = C_n^{−1} ∫∫ ψ_n^{a,b} F_n(a, b) da/a^{m+1} db`, weakly. -/
theorem section_2_4_inversion {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    (cliffordHermiteAdmissibility m n)⁻¹ • ∫ b, ∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
        cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger m (g x))
          (cliffordWaveletFamily (cliffordHermiteWaveletC m n) a b x))
          (cliffordWaveletTransform (cliffordHermiteWaveletC m n) f a b) =
      ∫ x, cliffordPairingC m (g x) (f x) :=
  cliffordWaveletTransform_reconstruction hm (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn)
    (cliffordHermiteAdmissibility_pos hm hn).ne' f g

/-- **[BSch, §2.4]**, p. 11: the image is a closed subspace. -/
theorem section_2_4_closed {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    IsClosed (Set.range (cliffordWaveletL2 hm (cliffordHermiteAdmissibility_pos hm hn)
      (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn))) :=
  isClosed_range_cliffordWaveletL2 hm _ _

/-- **[BSch, §2.4]**, p. 11: the image is a Hilbert module: right multiplication by the `e_B` preserves it. -/
theorem section_2_4_module {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) (B : Finset (Fin m))
    {F : Lp (CliffordCoordVec m) 2 (cliffordWaveletMeasure m (cliffordHermiteAdmissibility m n))}
    (hF : F ∈ Set.range (cliffordWaveletL2 hm (cliffordHermiteAdmissibility_pos hm hn)
      (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn))) :
    mulUnitLp B F ∈ Set.range (cliffordWaveletL2 hm (cliffordHermiteAdmissibility_pos hm hn)
      (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn)) :=
  mulUnitLp_mem_range_cliffordWaveletL2 hm _ _ B hF

/-- **[BSch, §2.4]**, p. 11: the reproducing property `[K_n(a, b; ·, ·), F_n] = F_n(a, b)`. -/
theorem section_2_4_reproducing {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin m)) :
    cliffordWaveletTransform (cliffordHermiteWaveletC m n) f a b =
      cliffordWaveletBracket (cliffordHermiteAdmissibility m n)
        (cliffordWaveletKernelFunction (cliffordHermiteWaveletC m n) a b) (cliffordWaveletTransform (cliffordHermiteWaveletC m n) f) :=
  cliffordWaveletTransform_eq_cliffordWaveletBracket_kernel hm (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn)
    (cliffordHermiteAdmissibility_pos hm hn).ne' f ha b

/-! ## §3.1: the heat equation (pp. 11–12) -/

/-- **[BSch, §3.1]**, p. 11: `∫ ψ₀ = (2π)^{m/2}`. -/
theorem section_3_1_integral {m : ℕ} (hm : 0 < m) :
    ∫ x : EuclideanPoint m, gaussian x = Real.sqrt (2 * Real.pi) ^ m :=
  integral_gaussian_eq_sqrt_two_pi_pow hm

/-- **[BSch, §3.1]**, p. 11: `h = (2π)^{−m/2} ψ₀` cannot be used as a basic wavelet: `|ĥ(u)|²/|u|ᵐ` is not
integrable. -/
theorem section_3_1_not_admissible {m : ℕ} (hm : 0 < m) :
    ¬ Integrable fun u : EuclideanSpace ℝ (Fin m) => ‖cliffordHermiteWaveletFourier m 0 u‖ ^ 2 / ‖u‖ ^ m :=
  not_integrable_gaussian_admissibility hm

/-- **[BSch, §3.1]**, p. 11: `h_t(x) = (2t)^{−m/2} h(x/√(2t)) = (2ᵐ (πt)^{m/2})⁻¹ e^{−|x|²/(4t)}`. -/
theorem section_3_1_window {m : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin m → ℝ) :
    euclideanHeatKernel m t x = (2 * t) ^ (-(m : ℝ) / 2) *
        ((2 * π) ^ (-(m : ℝ) / 2) * Real.exp (-sqSum ((√(2 * t))⁻¹ • x) / 2)) ∧
      euclideanHeatKernel m t x = (2 ^ m * (π * t) ^ ((m : ℝ) / 2))⁻¹ * Real.exp (-sqSum x / (4 * t)) :=
  euclideanHeatKernel_eq ht x

/-- **[BSch, §3.1]**, p. 11: `∫ h_t = 1`. -/
theorem section_3_1_normalization {m : ℕ} {t : ℝ} (ht : 0 < t) : ∫ x : Fin m → ℝ, euclideanHeatKernel m t x = 1 :=
  integral_euclideanHeatKernel ht

/-- **[BSch, §3.1]**, p. 12: `h_t` is a fundamental solution of the heat operator `∂_t − Δ`. -/
theorem section_3_1_fundamental {m : ℕ} {t : ℝ} (ht : 0 < t) (z : Fin m → ℝ) :
    HasDerivAt (fun s => euclideanHeatKernel m s z)
      (∑ i, coordLineDeriv i (coordLineDeriv i (euclideanHeatKernel m t)) z) t :=
  hasDerivAt_euclideanHeatKernel_eq_sum ht z

/-! ## §3.2: the wavelet equation (pp. 12–13) -/

/-- **[BSch, §3.2]**, p. 12: for `n > 0` the wavelets are no longer solutions of the heat equation. -/
theorem section_3_2_not_heat {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ¬ ∀ t : ℝ, 0 < t → ∀ b x : EuclideanPoint m,
      HasDerivAt (fun s => euclideanCliffordCoordinateEquiv m (cliffordHermiteWaveletFamily n √(2 * s) b x))
        (euclideanCliffordCoordinateEquiv m
          (smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b)) t :=
  not_forall_hasDerivAt_cliffordHermiteWaveletFamily_heat hm n

/-- **[BSch, §3.2]**, p. 12: `∂ⁿ h_t(x − b)` is a null solution of the heat operator. -/
theorem section_3_2_null_solution {m : ℕ} (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun s => euclideanCliffordCoordinateEquiv m
        (smoothDirac^[n] (fun x' => euclideanHeatKernel m s (x' - b) • (1 : EuclideanCliffordAlgebra m)) x))
      (euclideanCliffordCoordinateEquiv m (smoothLaplacian (fun x'' => smoothDirac^[n]
        (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) x'') x)) t :=
  hasDerivAt_iterate_smoothDirac_euclideanHeatKernel n ht b x

/-- **[BSch, §3.2]**, p. 12, the first two lines of the display, the second corrected (`(−1)ⁿ`):
`∂ⁿ h_t(x − b) = (−1)ⁿ 2^{−(m+n/2)} π^{−m/2} t^{−(m+n)/2} e^{−|x−b|²/(4t)} H_n((x − b)/√(2t))
= (−1)ⁿ 2^{−(2m+n)/2} π^{−m/2} t^{−(m+n)/2} ψ_n((x − b)/√(2t))`. -/
theorem section_3_2_display {m : ℕ} (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    smoothDirac^[n] (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) x =
        ((-1) ^ n * (2 : ℝ) ^ (-((m : ℝ) + n / 2)) * π ^ (-(m : ℝ) / 2) * t ^ (-((m : ℝ) + n) / 2) *
          Real.exp (-euclideanNormSq (x - b) / (4 * t))) •
            cliffordHermiteRadial m 0 n (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b)) ∧
      smoothDirac^[n] (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) x =
        ((-1) ^ n * (2 : ℝ) ^ (-(2 * (m : ℝ) + n) / 2) * π ^ (-(m : ℝ) / 2) * t ^ (-((m : ℝ) + n) / 2)) •
          cliffordHermiteWavelet m n (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b)) :=
  iterate_smoothDirac_euclideanHeatKernel n ht b x

/-- **[BSch, §3.2]**, p. 12, the last line of the display, corrected:
`∂ⁿ h_t(x − b) = (−1)ⁿ 2^{−(3m+2n)/4} π^{−m/2} t^{−(m+2n)/4} ψ_n^{√(2t), b}(x)`. -/
theorem section_3_2_display_family {m : ℕ} (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    smoothDirac^[n] (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) x =
      ((-1) ^ n * (2 : ℝ) ^ (-(3 * (m : ℝ) + 2 * n) / 4) * π ^ (-(m : ℝ) / 2) * t ^ (-((m : ℝ) + 2 * n) / 4)) •
        cliffordHermiteWaveletFamily n √(2 * t) b x :=
  iterate_smoothDirac_euclideanHeatKernel_eq_family n ht b x

/-- **[BSch, §3.2]**, p. 12: `Δ_x ψ_n^{√(2t), b}(x) = Δ_b ψ_n^{√(2t), b}(x)`. -/
theorem section_3_2_laplacian {m : ℕ} (n : ℕ) (a : ℝ) (b x : EuclideanPoint m) :
    smoothLaplacian (fun x' => cliffordHermiteWaveletFamily n a b x') x =
      smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n a b' x) b :=
  smoothLaplacian_cliffordHermiteWaveletFamily_left_eq_right n a b x

/-- **[BSch, §3.2]**, p. 12: `(∂_t − Δ_b) ψ_n^{√(2t), b}(x) = (m + 2n)/(4t) ψ_n^{√(2t), b}(x)`. -/
theorem section_3_2_heat {m : ℕ} (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun s => euclideanCliffordCoordinateEquiv m (cliffordHermiteWaveletFamily n √(2 * s) b x))
      (euclideanCliffordCoordinateEquiv m (smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b +
        (((m : ℝ) + 2 * n) / (4 * t)) • cliffordHermiteWaveletFamily n √(2 * t) b x)) t :=
  hasDerivAt_cliffordHermiteWaveletFamily_sqrt n ht b x

/-- **[BSch, §3.2]**, p. 12: `(∂_t − Δ_b) e^{n x₀} ψ_n^{√(2t), b}(x) = (1/(4t)) (m + 2∂_{x₀})(e^{n x₀} ψ_n^{√(2t), b}(x))`,
`∂_{x₀}(e^{n x₀} ψ_n^{√(2t), b}(x)) = n e^{n x₀} ψ_n^{√(2t), b}(x)`. -/
theorem section_3_2_degree_free {m : ℕ} (n : ℕ) (x₀ : ℝ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun y => euclideanCliffordCoordinateEquiv m (Real.exp (n * y) • cliffordHermiteWaveletFamily n √(2 * t) b x))
        (euclideanCliffordCoordinateEquiv m ((n : ℝ) • (Real.exp (n * x₀) • cliffordHermiteWaveletFamily n √(2 * t) b x))) x₀ ∧
      HasDerivAt (fun s => euclideanCliffordCoordinateEquiv m (Real.exp (n * x₀) • cliffordHermiteWaveletFamily n √(2 * s) b x))
        (euclideanCliffordCoordinateEquiv m
          (smoothLaplacian (fun b' => Real.exp (n * x₀) • cliffordHermiteWaveletFamily n √(2 * t) b' x) b +
          (1 / (4 * t)) • ((m : ℝ) • (Real.exp (n * x₀) • cliffordHermiteWaveletFamily n √(2 * t) b x) +
            (2 : ℝ) • ((n : ℝ) • (Real.exp (n * x₀) • cliffordHermiteWaveletFamily n √(2 * t) b x))))) t :=
  hasDerivAt_exp_smul_cliffordHermiteWaveletFamily_real n x₀ ht b x

/-- **[BSch, §3.2]**, p. 13: the wavelets `Ψ_n^{a,b,c} = e^{inc} ψ_n^{a,b}` have `∂_c Ψ_n^{a,b,c} = in Ψ_n^{a,b,c}`. -/
theorem section_3_2_phase {m : ℕ} (n : ℕ) (a : ℝ) (b : EuclideanPoint m) (c : ℝ) (x : EuclideanPoint m) :
    HasDerivAt (fun c' => cliffordHermitePhaseWavelet n a b c' x)
      ((n * Complex.I) • cliffordHermitePhaseWavelet n a b c x) c :=
  hasDerivAt_cliffordHermitePhaseWavelet_c n a b c x

/-- **[BSch, §3.2]**, p. 13: the wavelet equation
`(∂_t − Δ_b + (i/(2t)) ∂_c − m/(4t)) Ψ_n^{√(2t), b, c}(x) = 0`, `t > 0`. -/
theorem section_3_2_wavelet_equation {m : ℕ} (n : ℕ) {t : ℝ} (ht : 0 < t) (b : EuclideanPoint m) (c : ℝ)
    (x : EuclideanPoint m) :
    HasDerivAt (fun s => cliffordHermitePhaseWavelet n √(2 * s) b c x)
      (Complex.exp (n * c * Complex.I) • cliffordC m (smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b) -
        (Complex.I / (2 * t)) • ((n * Complex.I) • cliffordHermitePhaseWavelet n √(2 * t) b c x) +
        ((m : ℂ) / (4 * t)) • cliffordHermitePhaseWavelet n √(2 * t) b c x) t :=
  hasDerivAt_cliffordHermitePhaseWavelet n ht b c x

/-! ## §3.3: new continuous wavelet transforms (pp. 13–15) -/

section Phase

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m

/-- **[BSch, §3.3]**, p. 13: `𝒯_n f(a, b, c) = ⟨Ψ_n^{a,b,c}, f⟩ = e^{−inc} ⟨ψ_n^{a,b}, f⟩ = e^{−inc} F_n(a, b)`. -/
theorem section_3_3_transform (n : ℕ) (f : E → V) (a : ℝ) (b : E) (c : ℝ) :
    cliffordPhaseTransform (cliffordHermiteWaveletC m n) f n a b c =
      Complex.exp (-(n * c * Complex.I)) • cliffordWaveletTransform (cliffordHermiteWaveletC m n) f a b :=
  cliffordPhaseTransform_eq _ f n a b c

/-- **[BSch, §3.3]**, p. 13: `𝒯_n` maps `L²(ℝᵐ)` into `L²([0, 2π[ × ℝ₊ × ℝᵐ, (2π)^{−1} C_n^{−1} a^{−(m+1)})`, an
isometry given by the integral almost everywhere. -/
theorem section_3_3_maps (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) (f : Lp V 2 (volume : Measure E)) :
    cliffordPhaseL2 hm (cliffordHermiteAdmissibility_pos hm hn) (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn) n f
      =ᵐ[cliffordPhaseMeasure m (cliffordHermiteAdmissibility m n)]
        fun p => cliffordPhaseTransform (cliffordHermiteWaveletC m n) f n p.2.1 p.2.2 p.1 :=
  cliffordPhaseL2_ae_eq hm _ _ n f

/-- **[BSch, §3.3]**, p. 13: … onto a closed subspace. -/
theorem section_3_3_closed (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    IsClosed (Set.range (cliffordPhaseL2 hm (cliffordHermiteAdmissibility_pos hm hn)
      (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn) n)) :=
  isClosed_range_cliffordPhaseL2 hm _ _ n

/-- **[BSch, §3.3]**, p. 13: the reproducing kernel, `𝒦_n(a, b, c; ã, b̃, c̃) = 𝒯_n Ψ_n^{a,b,c}(ã, b̃, c̃) =
e^{in(c − c̃)} K_n(a, b; ã, b̃)` (corrected, see the errata). -/
theorem section_3_3_kernel (n : ℕ) (a : ℝ) (b : E) (c a' : ℝ) (b' : E) (c' : ℝ) :
    cliffordPhaseKernel (cliffordHermiteWaveletC m n) n a b c a' b' c' =
      Complex.exp (n * (c - c') * Complex.I) • cliffordWaveletKernelFunction (cliffordHermiteWaveletC m n) a b a' b' :=
  cliffordPhaseKernel_eq _ n a b c a' b' c'

/-- **[BSch, §3.3]**, p. 13: the reproducing property `𝓕_n(a, b, c) = {𝒦_n(a, b, c; ·), 𝓕_n}`. -/
theorem section_3_3_reproducing (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) (f : SchwartzMap E V) {a : ℝ} (ha : 0 < a) (b : E)
    (c : ℝ) :
    cliffordPhaseTransform (cliffordHermiteWaveletC m n) f n a b c =
      cliffordPhaseBracket (cliffordHermiteAdmissibility m n) (cliffordPhaseKernel (cliffordHermiteWaveletC m n) n a b c)
        (cliffordPhaseTransform (cliffordHermiteWaveletC m n) f n) :=
  cliffordPhaseTransform_eq_cliffordPhaseBracket_kernel hm (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn)
    (cliffordHermiteAdmissibility_pos hm hn).ne' n f ha b c

/-- **[BSch, §3.3]**, p. 13: the Parseval formula `⟨f, g⟩ = {𝓕_n, 𝓖_n}`. -/
theorem section_3_3_parseval (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) (f g : SchwartzMap E V) :
    cliffordPhaseBracket (cliffordHermiteAdmissibility m n) (cliffordPhaseTransform (cliffordHermiteWaveletC m n) f n)
        (cliffordPhaseTransform (cliffordHermiteWaveletC m n) g n) = ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordPhaseBracket_eq hm (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn)
    (cliffordHermiteAdmissibility_pos hm hn).ne' n f g

/-- **[BSch, §3.3]**, p. 13: the inversion formula
`f = (2π)^{−1} C_n^{−1} ∫₀^{2π} ∫∫ Ψ_n^{a,b,c} 𝓕_n(a, b, c) da/a^{m+1} db dc`, weakly. -/
theorem section_3_3_inversion (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) (f g : SchwartzMap E V) :
    ((2 * π)⁻¹ : ℝ) • ∫ c in (0 : ℝ)..(2 * π), (cliffordHermiteAdmissibility m n)⁻¹ •
        ∫ b, ∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
          cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger m (g x))
            (cliffordPhaseWavelet (cliffordHermiteWaveletC m n) n a b c x))
            (cliffordPhaseTransform (cliffordHermiteWaveletC m n) f n a b c) =
      ∫ x, cliffordPairingC m (g x) (f x) :=
  cliffordPhaseTransform_reconstruction hm (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn)
    (cliffordHermiteAdmissibility_pos hm hn).ne' n f g

/-- **[BSch, §3.3]**, pp. 14–15: `𝒯 f = ∑_{n ≥ 1} 𝓕_n/n! = ∑_{n ≥ 1} e^{−inc} F_n/n!`, the combined
transform of an integrable signal. -/
theorem section_3_3_combined_transform (hm : 0 < m) {f : E → V} (hf : Integrable f) {a : ℝ} (ha : 0 < a) (b : E)
    (c : ℝ) :
    cliffordHermiteCombinedTransform f a b c =
        ∑' n : ℕ, (1 / (n + 1)! : ℂ) • cliffordPhaseTransform (cliffordHermiteWaveletC m (n + 1)) f (n + 1) a b c ∧
      cliffordHermiteCombinedTransform f a b c =
        ∑' n : ℕ, (1 / (n + 1)! : ℂ) • (Complex.exp (-((n + 1 : ℕ) * c * Complex.I)) •
          cliffordWaveletTransform (cliffordHermiteWaveletC m (n + 1)) f a b) :=
  cliffordHermiteCombinedTransform_eq hm hf ha b c

end Phase

/-- **[BSch, §3.3]**, p. 13: the transforms `𝓕_n(√(2t), b, c) = e^{−inc} F_n(√(2t), b)` solve
`(∂_t − Δ_b − (i/(2t)) ∂_c − m/(4t)) 𝓕 = 0` (corrected, see the errata), `∂_c 𝓕_n = −in 𝓕_n`. -/
theorem section_3_3_transform_equation {m : ℕ} (n : ℕ) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : Integrable (cliffordCoordinates f)) {t : ℝ} (ht : 0 < t) (b : EuclideanPoint m) (c : ℝ) :
    HasDerivAt (fun c' => cliffordHermitePhaseRealTransform n f √(2 * t) b c')
        ((-(n * Complex.I)) • cliffordHermitePhaseRealTransform n f √(2 * t) b c) c ∧
      HasDerivAt (fun s => cliffordHermitePhaseRealTransform n f √(2 * s) b c)
        (Complex.exp (-(n * c * Complex.I)) •
            cliffordC m (smoothLaplacian (fun b' => cliffordHermiteRealTransform n f √(2 * t) b') b) +
          (Complex.I / (2 * t)) • ((-(n * Complex.I)) • cliffordHermitePhaseRealTransform n f √(2 * t) b c) +
          ((m : ℂ) / (4 * t)) • cliffordHermitePhaseRealTransform n f √(2 * t) b c) t :=
  hasDerivAt_cliffordHermitePhaseRealTransform n hf ht b c

/-- **[BSch, §3.3]**, p. 14: the combined wavelet `Ψ^{a,b,c} = ∑_{n ≥ 1} Ψ_n^{a,b,c}/n!` converges, and
`a^{−m/2} G₀(e^{ic}, (x − b)/a) = a^{−m/2} ψ₀((x − b)/a) + Ψ^{a,b,c}(x)`, with `G₀(0, (x − b)/a) = ψ₀((x − b)/a)`;
whence `Ψ^{a,b,c}(x) = a^{−m/2} [G₀(e^{ic}, (x − b)/a) − G₀(0, (x − b)/a)]`. -/
theorem section_3_3_combined_wavelet {m : ℕ} (hm : 1 ≤ m) (a : ℝ) (b : EuclideanPoint m) (c : ℝ)
    (x : EuclideanPoint m) :
    Summable (fun n : ℕ => (1 / (n + 1)! : ℂ) • cliffordHermitePhaseWavelet (n + 1) a b c x) ∧
      (a ^ (-(m : ℝ) / 2) : ℝ) • ∑' n : ℕ, ((Complex.exp (c * Complex.I)) ^ n / n !) •
          cliffordC m (cliffordHermiteWavelet m n (a⁻¹ • (x - b))) =
        (a ^ (-(m : ℝ) / 2) : ℝ) • cliffordC m (cliffordHermiteWavelet m 0 (a⁻¹ • (x - b))) +
          ∑' n : ℕ, (1 / (n + 1)! : ℂ) • cliffordHermitePhaseWavelet (n + 1) a b c x ∧
      cliffordHermiteGenerating m (0, a⁻¹ • (x - b)) = cliffordHermiteWavelet m 0 (a⁻¹ • (x - b)) :=
  hasSum_cliffordHermiteCombinedPhaseWavelet hm a b c x

/-! ## Errata -/

/-- **[BSch, §1.1]**, p. 3, the Fourier transform of the family as printed,
`ψ̂_n^{a,b}(ξ) = √(2πa) iⁿ ξⁿ e^{−iabξ} e^{−a²ξ²/2}`, is false, `n ≥ 1`. -/
theorem section_1_1_family_fourier_printed {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ a : ℝ, 0 < a → ∀ b ξ : ℝ,
      waveletFourier (waveletDilateTranslate (fun x => (hermiteWavelet n x : ℂ)) a b) ξ =
        (√(2 * π * a) : ℂ) * Complex.I ^ n * (ξ : ℂ) ^ n * Complex.exp (-(Complex.I * a * b * ξ)) *
          (Real.exp (-(a ^ 2 * ξ ^ 2) / 2) : ℂ) :=
  not_forall_waveletFourier_waveletDilateTranslate_hermiteWavelet_printed hn

/-- **[BSch, §1.1]**, p. 4, the Parseval formula as printed, with `C_n = ∫ |ψ̂_n|²/|ξ| dξ`, is false: the
integral is `(C_n/2) ⟨f, g⟩`, `n ≥ 1`. -/
theorem section_1_1_parseval_printed {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ f g : SchwartzMap E₁ V₁,
      cliffordWaveletBracket (waveletAdmissibilityConst fun x => (hermiteWavelet n x : ℂ))
        (cliffordWaveletTransform (hermiteWaveletLine n) f) (cliffordWaveletTransform (hermiteWaveletLine n) g) =
        ∫ x, cliffordPairingC 1 (f x) (g x) :=
  not_forall_cliffordWaveletBracket_hermiteWaveletLine_printed hn

/-- **[BSch, §1.1]**, p. 4, the inversion formula as printed, with `C_n`, is false, `n ≥ 1`. -/
theorem section_1_1_inversion_printed {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ f g : SchwartzMap E₁ V₁, (waveletAdmissibilityConst fun x => (hermiteWavelet n x : ℂ))⁻¹ •
        ∫ b, ∫ a in Set.Ioi (0 : ℝ), ((a ^ (1 + 1))⁻¹ : ℝ) •
          cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger 1 (g x)) (cliffordWaveletFamily (hermiteWaveletLine n) a b x))
            (cliffordWaveletTransform (hermiteWaveletLine n) f a b) = ∫ x, cliffordPairingC 1 (g x) (f x) :=
  not_forall_reconstruction_hermiteWaveletLine_printed hn

/-- **[BSch, §1.1]**, p. 4, the reproducing property as printed, with `C_n`, is false, `n ≥ 1`. -/
theorem section_1_1_reproducing_printed {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ (f : SchwartzMap E₁ V₁) (a : ℝ), 0 < a → ∀ b : E₁, cliffordWaveletTransform (hermiteWaveletLine n) f a b =
      cliffordWaveletBracket (waveletAdmissibilityConst fun x => (hermiteWavelet n x : ℂ))
        (cliffordWaveletKernelFunction (hermiteWaveletLine n) a b) (cliffordWaveletTransform (hermiteWaveletLine n) f) :=
  not_forall_reproducing_hermiteWaveletLine_printed hn

/-- **[BSch, §3.2]**, p. 12, the second line of the display as printed, with `(−1)ᵐ` for `(−1)ⁿ`, is false
when `m + n` is odd. -/
theorem section_3_2_display_sign_printed {m : ℕ} (hm : 0 < m) {n : ℕ} (hmn : Odd (m + n)) :
    ¬ ∀ t : ℝ, 0 < t → ∀ b x : EuclideanPoint m,
      smoothDirac^[n] (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) x =
        ((-1) ^ m * (2 : ℝ) ^ (-(2 * (m : ℝ) + n) / 2) * π ^ (-(m : ℝ) / 2) * t ^ (-((m : ℝ) + n) / 2)) •
          cliffordHermiteWavelet m n (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b)) :=
  iterate_smoothDirac_euclideanHeatKernel_sign_printed hm hmn

/-- **[BSch, §3.2]**, p. 12, the last line of the display as printed, with `2^{−(2m+n)/2}` for
`2^{−(3m+2n)/4}`, is false (as in [BS00]). -/
theorem section_3_2_display_printed {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ¬ ∀ t : ℝ, 0 < t → ∀ b x : EuclideanPoint m,
      smoothDirac^[n] (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) x =
        ((-1) ^ n * (2 : ℝ) ^ (-(2 * (m : ℝ) + n) / 2) * π ^ (-(m : ℝ) / 2) * t ^ (-((m : ℝ) + 2 * n) / 4)) •
          cliffordHermiteWaveletFamily n √(2 * t) b x :=
  iterate_smoothDirac_euclideanHeatKernel_printed hm n

/-- **[BSch, §3.2]**, p. 13, the second form of `Ψ_n^{a,b,c}` as printed,
`e^{inc} ψ_n^{a,b}(x) = a^{−m/2} e^{−|x−b|²/(2a²)} H_n((x − b)/a)`, drops the phase and is false, `m, n ≥ 1`. -/
theorem section_3_2_phase_printed {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : n ≠ 0) :
    ¬ ∀ (a : ℝ), 0 < a → ∀ (b : EuclideanPoint m) (c : ℝ) (x : EuclideanPoint m),
      cliffordHermitePhaseWavelet n a b c x = cliffordC m ((a ^ (-(m : ℝ) / 2) *
        Real.exp (-euclideanNormSq (x - b) / (2 * a ^ 2))) • cliffordHermiteRadial m 0 n (a⁻¹ • (x - b))) :=
  not_forall_cliffordHermitePhaseWavelet_eq_printed hm hn

/-- **[BSch, §3.3]**, p. 13, the reproducing kernel as printed, `e^{in(c̃ − c)} K_n(a, b; ã, b̃)`, does not
reproduce, `n ≥ 1`. -/
theorem section_3_3_kernel_printed {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) (a : ℝ), 0 < a →
      ∀ (b : EuclideanSpace ℝ (Fin m)) (c : ℝ), cliffordPhaseTransform (cliffordHermiteWaveletC m n) f n a b c =
        cliffordPhaseBracket (cliffordHermiteAdmissibility m n) (fun a' b' c' => Complex.exp (n * (c' - c) * Complex.I) •
          cliffordWaveletKernelFunction (cliffordHermiteWaveletC m n) a b a' b')
          (cliffordPhaseTransform (cliffordHermiteWaveletC m n) f n) :=
  not_forall_cliffordPhaseReproducing_printed hm (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn)
    (cliffordHermiteAdmissibility_pos hm hn) (Nat.one_le_iff_ne_zero.1 hn)

/-- **[BSch, §3.3]**, pp. 13 and 15, the wavelet equation of the transforms as printed,
`(∂_t − Δ_b + (i/(2t)) ∂_c − m/(4t)) 𝓕_n(√(2t), b, c) = 0`, is false, `m, n ≥ 1`; with it falls the closing
claim on the combined transform `𝒯 f = ∑ 𝓕_n/n!`, read termwise. -/
theorem section_3_3_transform_equation_printed {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : n ≠ 0) :
    ¬ ∀ f : EuclideanPoint m → EuclideanCliffordAlgebra m, Integrable (cliffordCoordinates f) →
      ∀ t : ℝ, 0 < t → ∀ (b : EuclideanPoint m) (c : ℝ),
      HasDerivAt (fun s => cliffordHermitePhaseRealTransform n f √(2 * s) b c)
        (Complex.exp (-(n * c * Complex.I)) •
            cliffordC m (smoothLaplacian (fun b' => cliffordHermiteRealTransform n f √(2 * t) b') b) -
          (Complex.I / (2 * t)) • deriv (fun c' => cliffordHermitePhaseRealTransform n f √(2 * t) b c') c +
          ((m : ℂ) / (4 * t)) • cliffordHermitePhaseRealTransform n f √(2 * t) b c) t :=
  not_forall_hasDerivAt_cliffordHermitePhaseRealTransform_printed hm hn

end CliffordAnalysis.BSch
