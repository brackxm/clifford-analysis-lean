/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.WaveletAdmissibility
public import ClassicalAnalysis.Fourier.SimilitudeGroup
public import CliffordAnalysis.Transform.CliffordHermiteCombinedCWT
public import CliffordAnalysis.Transform.CliffordHermiteWaveletSignals
public import CliffordAnalysis.Transform.CliffordWaveletSpin

/-!
# [BS00]: Clifford–Hermite wavelets in Euclidean space

F. Brackx and F. Sommen, "Clifford–Hermite wavelets in Euclidean space," *J. Fourier Anal. Appl.*
**6** (2000), no. 3, 299–310 (doi:10.1007/BF02511157, Zbl 0961.42021).  Read in full in the authors'
LaTeX source and its 16-page preprint PDF, whose printed page numbers the docstrings give (the
journal's pages could not be mapped); the formulas were checked against the rendered pages.
§1, pp. 1–3: the one-dimensional continuous wavelet transform and the Marr wavelet.  §2.1, pp. 4–5:
Clifford analysis.  §2.2, p. 5: radial wavelets and admissibility.  §2.3, pp. 6–7: the radial Hermite
polynomials.  §2.4, pp. 7–8: the Clifford–Hermite wavelets.  §2.5, pp. 8–10: the Clifford–Hermite
CWT.  §2.6, pp. 10–11: vector signals.  §3.1, pp. 11–13: the heat equation and the windowed Fourier
transform.  §3.2, pp. 13–14: the wavelet equation.  §3.3, pp. 14–15: the combined CWT.  The paper
has no numbered statements; every claim-making display is stated.

The setting.  `ℝ_{0,m}` is `EuclideanCliffordAlgebra m` and its complexification `ℂ_m` the
coordinates `CliffordCoordVec m`, with the conjugation `λ ↦ λ†` (`ē_j = −e_j`, `ī = −i`); points are
`EuclideanPoint m` (Clifford layer) or `EuclideanSpace ℝ (Fin m)` (Fourier analysis).  `H_n` is
`cliffordHermiteRadial m 0 n`, `ψ_n` is `cliffordHermiteWavelet m n` (in `ℂ_m`,
`cliffordHermiteWaveletC m n`), `ψ_n^{a,b}` is `cliffordHermiteWaveletFamily` (in `ℂ_m`,
`cliffordWaveletFamily`), `T_n^{wav}` is `cliffordWaveletTransform (cliffordHermiteWaveletC m n)`, its
extension to `L²` `cliffordWaveletL2`, `[F, G]` is `cliffordWaveletBracket C_n`, the measure
`C_n^{−1} a^{−(m+1)} da db` is `cliffordWaveletMeasure m C_n`, `f̂(u) = ∫ e^{−i⟨x, u⟩} f(x) dx` is
`cliffordHat`; `G₀` is `cliffordHermiteGenerating m`; `h_t` is `euclideanHeatKernel m t`, `G_t` is
`gaborTransform`; `Ψ_n^{√(2t),b,c}` is `combinedWavelet`, `𝒯_n` is `combinedCWT`.

Where the formal statement departs from the paper:

* the CWT is stated for any mother wavelet admissible with constant `C`
  (`CliffordWaveletAdmissible`, Transform/CliffordWaveletTransform.lean), `ψ_n` being one for `n ≥ 1`;
  the Parseval formula, the reconstruction and the reproducing property for Schwartz signals, the
  isometry, the closed image and the reproducing characterization for signals in `L²`;
* "a real-analytic function in `ℝᵐ` can be uniquely extended to a monogenic function in `ℝ^{m+1}`"
  is read locally, on a neighbourhood of `{0} × Ω` (a global extension need not exist);
* the derivatives `∂_t` are taken in the coordinates of `ℝ_{0,m}`; `Δ_b` acts on the real wavelet,
  the factors `e^{inθ}` being constant in `b`; the heat equation for `y(u, t) = G_t f(0, u)` is
  proved for integrable `f` with the Laplacian `∑ᵢ ∂ᵢ∂ᵢ` along the axes, its initial value for
  continuous bounded `f`;
* the reproducing property is stated almost everywhere, as an identity in `L²`; "[F_n, G_n]" is
  read with the `b`-integral outside, as printed;
* "the Fourier transform of a function of radial type is of radial type" is stated for `A(|x|)` and
  `x B(|x|)` integrable, with complex `A'`, `B'`; the windowed Fourier transform and the heat
  equation live on `ℝᵐ = Fin m → ℝ`, its Fourier form for integrable `f`;
* `G₀(e^{iθ}, x)`, the CK extension at the complex point `x₀ = e^{iθ}`, is read as its generating
  series `∑ₙ e^{inθ} ψ_n(x)/n!`, which converges; the codomain `L²(ℝ₊ × ℝᵐ × [0, 2π[, …)` of `𝒯_n` is
  read through `𝒯_n g = e^{inc} T_n[ĝ_n]`, `ĝ_n = ∫ e^{−inθ} g(θ, ·) dθ`, and the isometry of `T_n`;
* "filters out polynomial behaviour in `x` up to order `n − 1`" is stated for `q(x) c`, `q` a real
  polynomial of degree `< n` (`polyBelow`) and `c ∈ ℂ_m`, which span the `ℂ_m`-valued polynomials;
* typographical slips read as intended: `exp(−|x|²)` for the weight `exp(−|x|²/2)` and
  `∏ⁿ_{j=1} exp(−x₁²/2)` for `∏ᵐ_{j=1} exp(−xⱼ²/2)` (p. 6); `ψ_n(a, u)`, `ψ̂_n(a, u)` for `ψ̂_n(a u)`,
  `ψ̂_m` for `ψ̂_n`, `C^{−1}` for `C_n^{−1}` (p. 9).

Not stated: the remarks on applications (data compression, image processing, DNA sequences,
directional wavelets, pp. 1–3, 8, 11), which make no mathematical claim.

The section *Errata* states the printed forms that the library refutes, each proved by one
declaration (`decisions.md` D25): the second line of the Parseval chain (p. 9), with `da/a^{m+1}` for
`da/a`, and the last line of the display of p. 13, with `2^{−(2m+n)/2}` for `2^{−(3m+2n)/4}`.

This file is [BS00]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace
open ClassicalAnalysis

namespace CliffordAnalysis.BS00

/-! ## §1: the one-dimensional CWT (p. 2) -/

/-- **[BS00, §1]**, p. 2: an admissible `g ∈ L¹` has mean value zero. -/
theorem section_1_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) : ∫ x, g x = 0 :=
  integral_eq_zero_of_waveletAdmissible hg hC

/-- **[BS00, §1]**, p. 2: an admissible real `g ∈ L¹`, not a.e. zero, is oscillating. -/
theorem section_1_oscillating {g : ℝ → ℝ} (hg : Integrable g) (hC : WaveletAdmissible fun x => (g x : ℂ))
    (hne : ¬ g =ᵐ[volume] 0) : 0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} :=
  exists_pos_neg_of_waveletAdmissible hg hC hne

/-- **[BS00, §1]**, p. 2: `g ∈ L¹` decays to zero at infinity, `∫_{|x|>R} |g| → 0`. -/
theorem section_1_decay {g : ℝ → ℂ} (hg : Integrable g) :
    Tendsto (fun R : ℝ => ∫ x in {x : ℝ | R < |x|}, ‖g x‖) atTop (𝓝 0) :=
  tendsto_integral_norm_abs_gt hg

/-- **[BS00, §1]**, p. 2: the Marr wavelet `−Δ e^{−|x|²/2} = (m − |x|²) e^{−|x|²/2}` is `ψ₂`. -/
theorem section_1_marr {m : ℕ} (x : EuclideanPoint m) :
    cliffordHermiteWavelet m 2 x =
        -smoothLaplacian (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) x ∧
      cliffordHermiteWavelet m 2 x = (((m : ℝ) - euclideanNormSq x) * Real.exp (-euclideanNormSq x / 2)) • 1 :=
  cliffordHermiteWavelet_two x

/-! ## §2.1: Clifford analysis (pp. 4–5) -/

/-- **[BS00, §2.1]**, p. 4: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_2_1_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[BS00, §2.1]**, p. 4: the conjugation is the anti-involution with `ēⱼ = −eⱼ`. -/
theorem section_2_1_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j :=
  cliffordConj_generator j

/-- **[BS00, §2.1]**, p. 4: the Dirac operator splits the Laplacian, `Δ = −∂²`. -/
theorem section_2_1_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BS00, §2.1]**, p. 4: for `m = 1` the monogenicity operator is the Cauchy–Riemann operator
`∂_{x₀} + i ∂_{x₁}`, `e₁` read as `i`. -/
theorem section_2_1_cauchy_riemann {F : ℝ × EuclideanPoint 1 → EuclideanCliffordAlgebra 1} {z : ℂ}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (complexToCK z)) :
    smoothCKDirac F (complexToCK z) = 0 ↔ DifferentiableAt ℂ (fun w => cliffordComplexHom (F (complexToCK w))) z :=
  smoothCKDirac_eq_zero_iff_differentiableAt hF

/-- **[BS00, §2.1]**, p. 4: a real-analytic function has a monogenic (CK) extension, near `{0} × Ω`. -/
theorem section_2_1_ck_extension {m : ℕ} (hm : m ≠ 0) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ U : Set (ℝ × EuclideanPoint m), IsOpen U ∧ (∀ x ∈ Ω, ((0 : ℝ), x) ∈ U) ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x :=
  exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt hm hf

/-- **[BS00, §2.1]**, p. 4: the CK extension is unique: two monogenic functions on a connected open set
that agree near a point of `x₀ = 0` on `x₀ = 0` agree. -/
theorem section_2_1_ck_unique {m : ℕ} (hm : 1 ≤ m) {F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω W : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (h₁ : SmoothCKMonogenicOnNhd F₁ Ω)
    (h₂ : SmoothCKMonogenicOnNhd F₂ Ω) (hW : IsOpen W) (hWΩ : W ⊆ Ω) {p₀ : ℝ × EuclideanPoint m} (hp₀W : p₀ ∈ W)
    (hp₀ : p₀.1 = 0) (h : ∀ p ∈ W, p.1 = 0 → F₁ p = F₂ p) : Set.EqOn F₁ F₂ Ω :=
  eqOn_of_smoothCKMonogenicOnNhd hm hΩ hΩc h₁ h₂ hW hWΩ hp₀W hp₀ h

/-- **[BS00, §2.1]**, p. 5: `zⱼ ⊙ zₖ` is the CK extension of `xⱼxₖ`, `j ≠ k`. -/
theorem section_2_1_ck_product {m : ℕ} {j k : Fin m} (hjk : j ≠ k) :
    ckProduct (ckFueterVariable j) (ckFueterVariable k) =
      ckBookFueterPolynomial (Finsupp.single j 1 + Finsupp.single k 1) :=
  ckProduct_ckFueterVariable_of_ne hjk

/-- **[BS00, §2.1]**, p. 5: `zⱼ ⊙ zₖ = CK(xⱼ xₖ) = ½ (zⱼ zₖ + zₖ zⱼ)`, the ambient product on the right. -/
theorem section_2_1_ck_product_ambient {m : ℕ} (j k : Fin m) :
    ckProduct (ckFueterVariable j) (ckFueterVariable k) =
        ckFueterMonomial 1 (Finsupp.single j 1 + Finsupp.single k 1) ∧
      ckProduct (ckFueterVariable j) (ckFueterVariable k) =
        (2 : ℝ)⁻¹ • (ckFueterVariable j * ckFueterVariable k + ckFueterVariable k * ckFueterVariable j) :=
  ckProduct_ckFueterVariable_eq_symmetrized j k

/-! ## §2.2: radial wavelet functions (p. 5) -/

/-- **[BS00, §2.2]**, p. 5: `x y = −⟨x, y⟩ + x ∧ y`. -/
theorem section_2_2_product {m : ℕ} (x y : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y =
      wedgeBivector x y - algebraMap ℝ (EuclideanCliffordAlgebra m) (x ⬝ᵥ y) :=
  ι_mul_ι_eq_wedgeBivector x y

/-- **[BS00, §2.2]**, p. 5: `x ∧ y = ∑_{j,k} xⱼyₖ eⱼ ∧ eₖ`. -/
theorem section_2_2_wedge {m : ℕ} (x y : EuclideanPoint m) :
    wedgeBivector x y = ∑ i, ∑ j, (x i * y j) • wedgeBivector (standardBasisVector i) (standardBasisVector j) :=
  wedgeBivector_eq_sum x y

/-- **[BS00, §2.2]**, p. 5: `x² = −|x|²`. -/
theorem section_2_2_square {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      (-euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self x

/-- **[BS00, §2.2]**, p. 5: functions of radial type `A(|x|) + x B(|x|)` are invariant under the
rotations `x ↦ s x s̄`, `s ∈ Spin(m)`. -/
theorem section_2_2_radial {m : ℕ} (A B : ℝ → ℝ) (s : spinGroup (euclideanQuadraticForm m))
    (x : EuclideanSpace ℝ (Fin m)) :
    A (euclideanNormSq (WithLp.ofLp (spinSandwich s x))) • (1 : EuclideanCliffordAlgebra m) +
        B (euclideanNormSq (WithLp.ofLp (spinSandwich s x))) • euclideanVec (spinSandwich s x) =
      (s : EuclideanCliffordAlgebra m) * (A (euclideanNormSq (WithLp.ofLp x)) • 1 +
        B (euclideanNormSq (WithLp.ofLp x)) • euclideanVec x) * star (s : EuclideanCliffordAlgebra m) :=
  radialType_spinSandwich A B s x


/-- **[BS00, §2.2]**, p. 5: the Fourier transform of a function of radial type
`ψ(x) = A(|x|) + x B(|x|)` is of radial type, `ψ̂(u) = A'(|u|) + u B'(|u|)`. -/
theorem section_2_2_fourier {m : ℕ} (hm : 0 < m) (A B : ℝ → ℂ)
    (hA : Integrable fun x : EuclideanSpace ℝ (Fin m) => A ‖x‖)
    (hB : ∀ w : EuclideanSpace ℝ (Fin m), Integrable fun x : EuclideanSpace ℝ (Fin m) => B ‖x‖ * (⟪x, w⟫ : ℂ)) :
    ∃ A' B' : ℝ → ℂ, ∀ u : EuclideanSpace ℝ (Fin m),
      cliffordHat (fun x => A ‖x‖ • cliffordC m 1 +
          ∑ j, (B ‖x‖ * x j) • cliffordC m (euclideanCliffordGenerator j)) u =
        A' ‖u‖ • cliffordC m 1 + ∑ j, (B' ‖u‖ * u j) • cliffordC m (euclideanCliffordGenerator j) :=
  cliffordHat_radialType hm A B hA hB

/-! ## §2.3: the radial Hermite polynomials (pp. 6–7) -/

/-- **[BS00, §2.3]**, p. 6: the monogenic extension `G₀` of `e^{−|x|²/2}`: `(∂_{x₀} + ∂_x) G₀ = 0` on
`ℝ^{m+1}`. -/
theorem section_2_3_monogenic {m : ℕ} (hm : 1 ≤ m) :
    SmoothCKMonogenicOnNhd (cliffordHermiteGenerating m) Set.univ :=
  smoothCKMonogenicOnNhd_cliffordHermiteGenerating hm

/-- **[BS00, §2.3]**, p. 6: `G₀(0, x) = e^{−|x|²/2} = ∏ⱼ e^{−xⱼ²/2}`. -/
theorem section_2_3_restriction {m : ℕ} (hm : 1 ≤ m) (x : EuclideanPoint m) :
    cliffordHermiteGenerating m (0, x) = Real.exp (-euclideanNormSq x / 2) • 1 ∧
      Real.exp (-euclideanNormSq x / 2) = ∏ j, Real.exp (-x j ^ 2 / 2) :=
  cliffordHermiteGenerating_zero_fst hm x

/-- **[BS00, §2.3]**, p. 6: `G₀ = exp(−z₁²/2) ⊙ ⋯ ⊙ exp(−z_m²/2)`. -/
theorem section_2_3_ck_product {m : ℕ} (hm : 1 ≤ m) : cliffordHermiteGenerating m = ckGaussian (-1 / 2) :=
  cliffordHermiteGenerating_eq_ckGaussian hm

/-- **[BS00, §§2.3–2.4]**, pp. 6, 8: `G₀(x₀, x) = e^{−|x|²/2} ∑ₙ x₀ⁿ/n! H_n(x) = ∑ₙ x₀ⁿ/n! ψ_n(x)`. -/
theorem section_2_3_series {m : ℕ} (hm : 1 ≤ m) (p : ℝ × EuclideanPoint m) :
    HasSum (fun n => (p.1 ^ n / n.factorial) • euclideanCliffordCoordinateEquiv m (cliffordHermiteWavelet m n p.2))
      (euclideanCliffordCoordinateEquiv m (cliffordHermiteGenerating m p)) :=
  hasSum_hermiteGenerating_cliffordHermiteWavelet hm p

/-- **[BS00, §2.3]**, p. 6: the recurrence `H_{n+1}(x) = (x − ∂_x) H_n(x)`. -/
theorem section_2_3_recurrence {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 (n + 1) x =
      CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordHermiteRadial m 0 n x -
        smoothDirac (cliffordHermiteRadial m 0 n) x :=
  cliffordHermiteRadial_succ n x

/-- **[BS00, §2.3]**, p. 6: `H₀ = 1`, `H₁ = x`, `H₂ = x² + m = −|x|² + m`,
`H₃ = x³ + (m + 2) x = x(−|x|² + m + 2)`, `H₄ = x⁴ + 2(m + 2) x² + m(m + 2)`. -/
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

/-- **[BS00, §2.3]**, p. 6: the radial Hermite polynomials are alternately scalar and vector valued,
`H_n(x) = h(|x|²) x^{n mod 2}`. -/
theorem section_2_3_parity {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 n x = hermiteRadialProfile (m + 2 * 0) n (euclideanNormSq x) •
      CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ (n % 2) :=
  cliffordHermiteRadial_eq_profile_smul 0 n x

/-- **[BS00, §2.3]**, p. 6: `H_n(x) = (−1)ⁿ e^{|x|²/2} ∂ⁿ e^{−|x|²/2}`. -/
theorem section_2_3_rodrigues {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m 0 n x = ((-1) ^ n * Real.exp (euclideanNormSq x / 2)) •
      (smoothDirac^[n] (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m))) x :=
  cliffordHermiteRadial_zero_eq_rodrigues n x

/-- **[BS00, §2.3]**, p. 6: `∫ e^{−|x|²/2} x^{n'} H_n(x) dx = 0` for `n' < n`. -/
theorem section_2_3_orthogonal_powers {m n n' : ℕ} (h : n' < n) :
    cliffordIntegral (fun x : EuclideanPoint m =>
      Real.exp (-euclideanNormSq x / 2) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ n' *
        cliffordHermiteRadial m 0 n x)) = 0 :=
  cliffordIntegral_gaussian_smul_ι_pow_mul_cliffordHermiteRadial h

/-- **[BS00, §2.3]**, p. 7: `∫ e^{−|x|²/2} H_{n'}(x) H_n(x) dx = 0` for `n' < n`. -/
theorem section_2_3_orthogonal {m n n' : ℕ} (hm : 0 < m) (h : n' < n) :
    cliffordIntegral (fun x : EuclideanPoint m =>
      Real.exp (-euclideanNormSq x / 2) • (cliffordHermiteRadial m 0 n' x * cliffordHermiteRadial m 0 n x)) = 0 :=
  cliffordIntegral_gaussian_smul_cliffordHermiteRadial_mul hm h

/-! ## §2.4: the Clifford–Hermite wavelets (pp. 7–8) -/

/-- **[BS00, §2.4]**, p. 7: zero momentum, `∫ e^{−|x|²/2} H_n(x) dx = 0` for `n > 0`. -/
theorem section_2_4_zero_momentum {m n : ℕ} (hn : 0 < n) :
    cliffordIntegral (fun x : EuclideanPoint m =>
      Real.exp (-euclideanNormSq x / 2) • cliffordHermiteRadial m 0 n x) = 0 :=
  cliffordIntegral_cliffordHermiteWavelet hn

/-- **[BS00, §2.4]**, p. 7: `ψ_n = e^{−|x|²/2} H_n = (−1)ⁿ ∂ⁿ e^{−|x|²/2}`. -/
theorem section_2_4_wavelet {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteWavelet m n x = ((-1 : ℝ) ^ n) • smoothDirac^[n]
      (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) x :=
  cliffordHermiteWavelet_eq_iterate_smoothDirac n x

/-- **[BS00, §2.4]**, p. 7: `ψ_n ∈ L¹ ∩ L²`. -/
theorem section_2_4_integrable {m : ℕ} (n : ℕ) :
    Integrable (cliffordHermiteWaveletC m n) ∧ MemLp (cliffordHermiteWaveletC m n) 2 :=
  ⟨integrable_cliffordHermiteWaveletC n, memLp_two_cliffordHermiteWaveletC n⟩

/-- **[BS00, §2.4]**, p. 7: `ψ̂_n(u) = (2π)^{m/2} (−i)ⁿ uⁿ e^{−|u|²/2}`. -/
theorem section_2_4_fourier {m : ℕ} (hm : 0 < m) (n : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    cliffordHat (cliffordHermiteWaveletC m n) u =
      (((2 * π) ^ ((m : ℝ) / 2) : ℝ) * (-Complex.I) ^ n *
          (Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp u) ^ n) :=
  cliffordHat_cliffordHermiteWaveletC hm n u

/-- **[BS00, §2.4]**, p. 7: `C_n = A_m^{−1} ∫ |ψ̂_n(u)|²/|u|ᵐ du = (2π)ᵐ (n − 1)!/2`, `n ≥ 1`. -/
theorem section_2_4_admissibility {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    cliffordHermiteAdmissibility m n = (2 * π) ^ m * (n - 1).factorial / 2 :=
  cliffordHermiteAdmissibility_eq hm hn

/-- **[BS00, §2.4]**, p. 7: the wavelets are `SO(m)`-invariant, `ψ_n(s x s̄) = s ψ_n(x) s̄`. -/
theorem section_2_4_invariant {m : ℕ} (n : ℕ) (s : spinGroup (euclideanQuadraticForm m))
    (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteWavelet m n (WithLp.ofLp (spinSandwich s x)) =
      (s : EuclideanCliffordAlgebra m) * cliffordHermiteWavelet m n (WithLp.ofLp x) *
        star (s : EuclideanCliffordAlgebra m) :=
  cliffordHermiteWavelet_spinSandwich n s x

/-- **[BS00, §2.4]**, p. 7: the wavelets are alternately scalar and vector valued. -/
theorem section_2_4_parity {m : ℕ} (n : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteWavelet m n x =
      if Even n then (Real.exp (-euclideanNormSq x / 2) * hermiteRadialProfile m n (euclideanNormSq x)) • 1
      else (Real.exp (-euclideanNormSq x / 2) * hermiteRadialProfile m n (euclideanNormSq x)) •
        CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordHermiteWavelet_radialType n x

/-- **[BS00, §2.4]**, p. 8: `ψ_{2N} = (−Δ)ᴺ e^{−|x|²/2}`, the Marr wavelets. -/
theorem section_2_4_marr {m : ℕ} (N : ℕ) :
    cliffordHermiteWavelet m (2 * N) = (fun f => -smoothLaplacian f)^[N]
      (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) :=
  cliffordHermiteWavelet_two_mul N

/-- **[BS00, §2.4]**, p. 8: `ψ_{2N+1} = −∂ ψ_N^{Marr}`. -/
theorem section_2_4_marr_odd {m : ℕ} (N : ℕ) :
    cliffordHermiteWavelet m (2 * N + 1) = -smoothDirac (cliffordHermiteWavelet m (2 * N)) :=
  cliffordHermiteWavelet_two_mul_add_one N

/-- **[BS00, §2.4]**, p. 8: the vanishing moments `∫ xʲ ψ_n(x) dx = 0`, `j = 0, …, n − 1`. -/
theorem section_2_4_moments {m n j : ℕ} (hj : j < n) :
    cliffordIntegral (fun x : EuclideanPoint m => CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ j *
      cliffordHermiteWavelet m n x) = 0 :=
  cliffordIntegral_ι_pow_mul_cliffordHermiteWavelet hj


/-! ## §2.5: the Clifford–Hermite CWT (pp. 8–10) -/

/-- **[BS00, §2.5]**, p. 8: `ψ̂_n^{a,b}(u) = e^{−i⟨b, u⟩} ψ̂_n^{a,0}(u) = a^{m/2} e^{−i⟨b, u⟩} ψ̂_n(a u)`. -/
theorem section_2_5_family_fourier {m : ℕ} (n : ℕ) {a : ℝ} (ha : 0 < a) (b u : EuclideanSpace ℝ (Fin m)) :
    cliffordHat (cliffordWaveletFamily (cliffordHermiteWaveletC m n) a b) u =
        Complex.exp (-(Complex.I * ⟪b, u⟫)) • cliffordHat (cliffordWaveletFamily (cliffordHermiteWaveletC m n) a 0) u ∧
      cliffordHat (cliffordWaveletFamily (cliffordHermiteWaveletC m n) a b) u =
        (a ^ ((m : ℝ) / 2)) • (Complex.exp (-(Complex.I * ⟪b, u⟫)) • cliffordHat (cliffordHermiteWaveletC m n) (a • u)) :=
  cliffordHat_cliffordWaveletFamily _ ha b u

/-- **[BS00, §2.5]**, p. 8: `T_n^{wav}` maps into `L²(ℝ₊ × ℝᵐ, C_n^{−1} a^{−(m+1)})` (for every signal
in `L²`, as the isometry `cliffordWaveletL2`, given by the integral almost everywhere). -/
theorem section_2_5_maps {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    (f : Lp (CliffordCoordVec m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    cliffordWaveletL2 hm (cliffordHermiteAdmissibility_pos hm hn) (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn) f
      =ᵐ[cliffordWaveletMeasure m (cliffordHermiteAdmissibility m n)]
        fun p => cliffordWaveletTransform (cliffordHermiteWaveletC m n) f p.1 p.2 :=
  cliffordWaveletL2_ae_eq hm _ _ f

/-- **[BS00, §2.5]**, p. 8: `F_n(a, b) = a^{−m/2} ∫ e^{−|x − b|²/(2a²)} H̄_n((x − b)/a) f(x) dx`. -/
theorem section_2_5_transform {m : ℕ} (n : ℕ) (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    cliffordWaveletTransform (cliffordHermiteWaveletC m n) f a b =
      (a ^ (-(m : ℝ) / 2)) • ∫ x, Real.exp (-‖x - b‖ ^ 2 / (2 * a ^ 2)) •
        cliffordCoordMul (cliffordC m (cliffordConj (cliffordHermiteRadial m 0 n (WithLp.ofLp (a⁻¹ • (x - b))))))
          (f x) :=
  cliffordWaveletTransform_cliffordHermiteWaveletC_eq n f a b

/-- **[BS00, §2.5]**, p. 9, the first line: `F_n(a, b) = (2π)^{−m} ∫ (ψ̂_n^{a,b}(u))† f̂(u) du`. -/
theorem section_2_5_fourier_1 {m : ℕ} (n : ℕ) (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m))
    {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin m)) :
    cliffordWaveletTransform (cliffordHermiteWaveletC m n) f a b =
      (((2 * π) ^ m)⁻¹ : ℝ) • ∫ u, cliffordPairingC m
        (cliffordHat (cliffordWaveletFamily (cliffordHermiteWaveletC m n) a b) u) (cliffordHat f u) :=
  cliffordWaveletTransform_eq_cliffordHat _ f ha b

/-- **[BS00, §2.5]**, p. 9, the second and third lines:
`F_n(a, b) = a^{m/2}/(2π)ᵐ ∫ e^{i⟨b, u⟩} (ψ̂_n(a u))† f̂(u) du = a^{m/2}/(2π)ᵐ ((ψ̂_n(a ·))† f̂)^(−b)`. -/
theorem section_2_5_fourier_2 {m : ℕ} (n : ℕ) (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m))
    {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin m)) :
    cliffordWaveletTransform (cliffordHermiteWaveletC m n) f a b =
        ((a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ)) • ∫ u, Complex.exp (Complex.I * ⟪b, u⟫) •
          cliffordCoordMul (cliffordDagger m (cliffordHat (cliffordHermiteWaveletC m n) (a • u))) (cliffordHat f u) ∧
      cliffordWaveletTransform (cliffordHermiteWaveletC m n) f a b =
        ((a ^ ((m : ℝ) / 2) / (2 * π) ^ m : ℝ)) • cliffordHat (fun u =>
          cliffordCoordMul (cliffordDagger m (cliffordHat (cliffordHermiteWaveletC m n) (a • u))) (cliffordHat f u)) (-b) :=
  cliffordWaveletTransform_eq_cliffordHat_dilate _ f ha b

/-- **[BS00, §2.5]**, p. 9, the first line of the Parseval chain, corrected (`da/a`):
`[T_n f, T_n g] = C_n^{−1}/(2π)^{2m} ∫∫ ((ψ̂_n(a ·))† f̂)^(−b)† ((ψ̂_n(a ·))† ĝ)^(−b) da/a db`. -/
theorem section_2_5_parseval_1 {m : ℕ} (n : ℕ) (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    cliffordWaveletBracket (cliffordHermiteAdmissibility m n) (cliffordWaveletTransform (cliffordHermiteWaveletC m n) f)
        (cliffordWaveletTransform (cliffordHermiteWaveletC m n) g) =
      ((cliffordHermiteAdmissibility m n)⁻¹ * ((2 * π) ^ (2 * m))⁻¹) • ∫ b, ∫ a in Set.Ioi (0 : ℝ), a⁻¹ •
        cliffordPairingC m
          (cliffordHat (fun u => cliffordCoordMul (cliffordDagger m (cliffordHat (cliffordHermiteWaveletC m n) (a • u)))
            (cliffordHat f u)) (-b))
          (cliffordHat (fun u => cliffordCoordMul (cliffordDagger m (cliffordHat (cliffordHermiteWaveletC m n) (a • u)))
            (cliffordHat g u)) (-b)) :=
  cliffordWaveletBracket_eq_integral_cliffordHat_neg _ f g _

/-- **[BS00, §2.5]**, p. 9, the second line of the Parseval chain, corrected (`da/a`):
`[T_n f, T_n g] = C_n^{−1}/(2π)ᵐ ∫∫ f̂(u)† ψ̂_n(a u) ψ̂_n(a u)† ĝ(u) da/a du`. -/
theorem section_2_5_parseval_2 {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    cliffordWaveletBracket (cliffordHermiteAdmissibility m n) (cliffordWaveletTransform (cliffordHermiteWaveletC m n) f)
        (cliffordWaveletTransform (cliffordHermiteWaveletC m n) g) =
      ((cliffordHermiteAdmissibility m n)⁻¹ * ((2 * π) ^ m)⁻¹) • ∫ u, ∫ a in Set.Ioi (0 : ℝ), a⁻¹ •
        cliffordPairingC m (cliffordHat f u)
          (cliffordCoordMul (cliffordWaveletHatKernel (cliffordHermiteWaveletC m n) (a • u)) (cliffordHat g u)) :=
  cliffordWaveletBracket_eq_integral_cliffordHat hm (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn) f g

/-- **[BS00, §2.5]**, p. 9: `∫₀^∞ |ψ̂_n(a u)|² da/a = ∫₀^∞ |ψ̂_n(r ω)|² dr/r = A_m^{−1} ∫ |ψ̂_n(ξ)|²/|ξ|ᵐ dξ
= C_n`, `u = |u| ω ≠ 0`. -/
theorem section_2_5_admissibility {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) {u : EuclideanSpace ℝ (Fin m)}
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

/-- **[BS00, §2.5]**, p. 9: the Parseval formula `[F_n, G_n] = ∫ f† g`. -/
theorem section_2_5_parseval {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    cliffordWaveletBracket (cliffordHermiteAdmissibility m n) (cliffordWaveletTransform (cliffordHermiteWaveletC m n) f)
        (cliffordWaveletTransform (cliffordHermiteWaveletC m n) g) = ∫ x, cliffordPairingC m (f x) (g x) :=
  cliffordWaveletBracket_eq hm (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn)
    (cliffordHermiteAdmissibility_pos hm hn).ne' f g

/-- **[BS00, §2.5]**, p. 9: `(2π)^{−m} ⟨f̂, ĝ⟩ = ⟨f, g⟩`. -/
theorem section_2_5_plancherel {m : ℕ} (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    (((2 * π) ^ m)⁻¹ : ℝ) • ∫ u, cliffordPairingC m (cliffordHat f u) (cliffordHat g u) =
      ∫ x, cliffordPairingC m (f x) (g x) :=
  integral_cliffordPairingC_cliffordHat f g

/-- **[BS00, §2.5]**, p. 10: the transform is by no means a surjection onto
`L²(ℝ₊ × ℝᵐ, C_n^{−1} a^{−(m+1)})`. -/
theorem section_2_5_not_surjective {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    ∃ G : Lp (CliffordCoordVec m) 2 (cliffordWaveletMeasure m (cliffordHermiteAdmissibility m n)),
      G ∉ Set.range (cliffordWaveletL2 hm (cliffordHermiteAdmissibility_pos hm hn)
        (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn)) :=
  exists_not_mem_range_cliffordWaveletL2 hm _ _

/-- **[BS00, §2.5]**, p. 10: the reconstruction `f = C_n^{−1} ∫∫ ψ_n^{a,b} F_n(a, b) da/a^{m+1} db`, weakly. -/
theorem section_2_5_reconstruction {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    (cliffordHermiteAdmissibility m n)⁻¹ • ∫ b, ∫ a in Set.Ioi (0 : ℝ), ((a ^ (m + 1))⁻¹ : ℝ) •
        cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger m (g x))
          (cliffordWaveletFamily (cliffordHermiteWaveletC m n) a b x))
          (cliffordWaveletTransform (cliffordHermiteWaveletC m n) f a b) =
      ∫ x, cliffordPairingC m (g x) (f x) :=
  cliffordWaveletTransform_reconstruction hm (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn)
    (cliffordHermiteAdmissibility_pos hm hn).ne' f g

/-- **[BS00, §2.5]**, p. 10: the image of `L²` is a closed subspace. -/
theorem section_2_5_closed {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    IsClosed (Set.range (cliffordWaveletL2 hm (cliffordHermiteAdmissibility_pos hm hn)
      (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn))) :=
  isClosed_range_cliffordWaveletL2 hm _ _

/-- **[BS00, §2.5]**, p. 10: the image is a Hilbert module: right multiplication by the `e_B`
preserves it. -/
theorem section_2_5_module {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) (B : Finset (Fin m))
    {F : Lp (CliffordCoordVec m) 2 (cliffordWaveletMeasure m (cliffordHermiteAdmissibility m n))}
    (hF : F ∈ Set.range (cliffordWaveletL2 hm (cliffordHermiteAdmissibility_pos hm hn)
      (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn))) :
    mulUnitLp B F ∈ Set.range (cliffordWaveletL2 hm (cliffordHermiteAdmissibility_pos hm hn)
      (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn)) :=
  mulUnitLp_mem_range_cliffordWaveletL2 hm _ _ B hF

/-- **[BS00, §2.5]**, p. 10: the reproducing property `F_n(a, b) = [K_n(a, b; ·, ·), F_n]`,
`K_n(a, b; ã, b̃) = T_n ψ_n^{a,b}(ã, b̃)`, for a Schwartz signal. -/
theorem section_2_5_reproducing {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin m)) :
    cliffordWaveletTransform (cliffordHermiteWaveletC m n) f a b =
      cliffordWaveletBracket (cliffordHermiteAdmissibility m n)
        (cliffordWaveletKernelFunction (cliffordHermiteWaveletC m n) a b) (cliffordWaveletTransform (cliffordHermiteWaveletC m n) f) :=
  cliffordWaveletTransform_eq_cliffordWaveletBracket_kernel hm (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn)
    (cliffordHermiteAdmissibility_pos hm hn).ne' f ha b

/-- **[BS00, §2.5]**, p. 10: `F ∈ L²(ℝ₊ × ℝᵐ, C_n^{−1} a^{−(m+1)})` is the CWT of a signal of `L²` iff it
has the reproducing property. -/
theorem section_2_5_characterization {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    (F : Lp (CliffordCoordVec m) 2 (cliffordWaveletMeasure m (cliffordHermiteAdmissibility m n))) :
    F ∈ Set.range (cliffordWaveletL2 hm (cliffordHermiteAdmissibility_pos hm hn)
        (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn)) ↔
      F =ᵐ[cliffordWaveletMeasure m (cliffordHermiteAdmissibility m n)]
        cliffordWaveletReproduce (cliffordHermiteWaveletC m n) (cliffordHermiteAdmissibility m n) F :=
  cliffordWaveletL2_mem_range_iff hm _ _ F

/-! ## §2.6: signal analysis of a vector field (pp. 10–11) -/

/-- **[BS00, §2.6]**, p. 11: the Fourier transform of a vector signal is a vector. -/
theorem section_2_6_fourier {m : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin m) → ℝ) (hf : ∀ j, Integrable (f j))
    (u : EuclideanSpace ℝ (Fin m)) :
    cliffordHat (fun x => ∑ j, ((f j x : ℝ) : ℂ) • cliffordC m (euclideanCliffordGenerator j)) u =
      ∑ j, (∫ x, Complex.exp (-(Complex.I * ⟪x, u⟫)) * f j x) • cliffordC m (euclideanCliffordGenerator j) :=
  cliffordHat_vector f hf u

/-- **[BS00, §2.6]**, p. 11: `ψ_{2N+1}(x) = e^{−|x|²/2} B_N(|x|²) x`, `B_N` of degree `N`. -/
theorem section_2_6_odd {m : ℕ} (N : ℕ) :
    (cliffordHermiteOddPoly m N).natDegree = N ∧ ∀ x : EuclideanPoint m,
      cliffordHermiteWavelet m (2 * N + 1) x =
        (Real.exp (-euclideanNormSq x / 2) * (cliffordHermiteOddPoly m N).eval (euclideanNormSq x)) •
          CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordHermiteWavelet_two_mul_add_one_eq N

/-- **[BS00, §2.6]**, p. 11: the transform of odd order of a vector signal splits into its scalar part
`∫ ψ̃ ⟨(x − b)/a, f⟩` and its bivector part `−∫ ψ̃ (x − b)/a ∧ f`. -/
theorem section_2_6_split {m : ℕ} (ψt : EuclideanPoint m → ℝ) (y f : EuclideanPoint m → EuclideanPoint m)
    (h0 : Integrable fun x => euclideanCliffordCoordinateEquiv m ((ψt x * (y x ⬝ᵥ f x)) • (1 : EuclideanCliffordAlgebra m)))
    (h2 : Integrable fun x => euclideanCliffordCoordinateEquiv m (ψt x • wedgeBivector (y x) (f x))) :
    cliffordIntegral (fun x => cliffordConj (ψt x • CliffordAlgebra.ι (euclideanQuadraticForm m) (y x)) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) (f x)) =
        cliffordIntegral (fun x => ψt x • (cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) (y x)) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) (f x))) ∧
      cliffordIntegral (fun x => cliffordConj (ψt x • CliffordAlgebra.ι (euclideanQuadraticForm m) (y x)) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) (f x)) =
        (∫ x, ψt x * (y x ⬝ᵥ f x)) • (1 : EuclideanCliffordAlgebra m) -
          cliffordIntegral (fun x => ψt x • wedgeBivector (y x) (f x)) :=
  cliffordIntegral_odd_vector_split ψt y f h0 h2


/-! ## §3.1: the heat equation and the windowed Fourier transform (pp. 11–13) -/

/-- **[BS00, §3.1]**, p. 12: `∫ ψ₀ = ∫ e^{−|x|²/2} dx = (2π)^{m/2}`. -/
theorem section_3_1_integral {m : ℕ} (hm : 0 < m) :
    ∫ x : EuclideanPoint m, gaussian x = Real.sqrt (2 * Real.pi) ^ m :=
  integral_gaussian_eq_sqrt_two_pi_pow hm

/-- **[BS00, §3.1]**, p. 12: `h = (2π)^{−m/2} e^{−|x|²/2}` cannot be used as a basic wavelet: it is
not admissible, `|ĥ(u)|²/|u|ᵐ` not being integrable. -/
theorem section_3_1_not_admissible {m : ℕ} (hm : 0 < m) :
    ¬ Integrable fun u : EuclideanSpace ℝ (Fin m) => ‖cliffordHermiteWaveletFourier m 0 u‖ ^ 2 / ‖u‖ ^ m :=
  not_integrable_gaussian_admissibility hm

/-- **[BS00, §3.1]**, p. 12: `h_t(x) = (2t)^{−m/2} h(x/√(2t)) = (2ᵐ (πt)^{m/2})⁻¹ e^{−|x|²/(4t)}`. -/
theorem section_3_1_window {m : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin m → ℝ) :
    euclideanHeatKernel m t x = (2 * t) ^ (-(m : ℝ) / 2) *
        ((2 * π) ^ (-(m : ℝ) / 2) * Real.exp (-sqSum ((√(2 * t))⁻¹ • x) / 2)) ∧
      euclideanHeatKernel m t x = (2 ^ m * (π * t) ^ ((m : ℝ) / 2))⁻¹ * Real.exp (-sqSum x / (4 * t)) :=
  euclideanHeatKernel_eq ht x

/-- **[BS00, §3.1]**, p. 12: the normalization `∫ h_t = 1`. -/
theorem section_3_1_normalization {m : ℕ} {t : ℝ} (ht : 0 < t) : ∫ x : Fin m → ℝ, euclideanHeatKernel m t x = 1 :=
  integral_euclideanHeatKernel ht

/-- **[BS00, §3.1]**, p. 12: `G_t f(ω, u) = (2π)^{−m} e^{−i⟨ω, u⟩} ∫ f̂(ξ) e^{i⟨u, ξ⟩} ĥ_t(ω − ξ) dξ`,
for integrable `f`. -/
theorem section_3_1_gabor_fourier {m : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {f : (Fin m → ℝ) → G} (hf : Integrable f) {t : ℝ} (ht : 0 < t) (ω u : Fin m → ℝ) :
    gaborTransform m t f ω u =
      (((2 * π) ^ m : ℝ) : ℂ)⁻¹ • Complex.exp (-(Complex.I * ∑ i, ω i * u i)) •
        ∫ ξ, Complex.exp (Complex.I * ∑ i, u i * ξ i) •
          fourierPi m (fun x => (euclideanHeatKernel m t x : ℂ)) (ω - ξ) • fourierPi m f ξ :=
  gaborTransform_eq_fourierPi hf ht ω u

/-- **[BS00, §3.1]**, p. 13: `h_t` is the fundamental solution of the heat operator: `∂_t h_t = Δ h_t`. -/
theorem section_3_1_heat_kernel {m : ℕ} {t : ℝ} (ht : 0 < t) (z : Fin m → ℝ) :
    HasDerivAt (fun s => euclideanHeatKernel m s z) (∑ i, coordLineDeriv i (coordLineDeriv i (euclideanHeatKernel m t)) z) t :=
  hasDerivAt_euclideanHeatKernel_eq_sum ht z

/-- **[BS00, §3.1]**, p. 13: `G_t f(0, u) = ∫ f(x) h_t(x − u) dx`. -/
theorem section_3_1_gabor_zero {m : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (t : ℝ)
    (f : (Fin m → ℝ) → G) (u : Fin m → ℝ) :
    gaborTransform m t f 0 u = euclideanHeatSolution m f u t :=
  gaborTransform_zero t f u

/-- **[BS00, §3.1]**, p. 13: `y(u, t) = G_t f(0, u)` solves `Δ_u y = y_t`. -/
theorem section_3_1_heat {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Fin m → ℝ) → F}
    (hf : Integrable f) {t : ℝ} (ht : 0 < t) (u : Fin m → ℝ) :
    HasDerivAt (fun s => euclideanHeatSolution m f u s) (∑ i, coordLineDeriv i (coordLineDeriv i (fun v => euclideanHeatSolution m f v t)) u) t :=
  hasDerivAt_euclideanHeatSolution hf ht u

/-- **[BS00, §3.1]**, p. 13: the initial value `y(u, +0) = f(u)`. -/
theorem section_3_1_initial {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : (Fin m → ℝ) → F} (hfc : Continuous f) {M : ℝ} (hfb : ∀ x, ‖f x‖ ≤ M) (u : Fin m → ℝ) :
    Tendsto (fun t => euclideanHeatSolution m f u t) (𝓝[>] 0) (𝓝 (f u)) :=
  tendsto_euclideanHeatSolution hfc hfb u

/-! ## §3.2: the wavelet equation (pp. 13–14) -/

/-- **[BS00, §3.2]**, p. 13: for `n > 0` the wavelets `ψ_n^{√(2t), b}` are no longer solutions of the
heat equation. -/
theorem section_3_2_not_heat {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ¬ ∀ t : ℝ, 0 < t → ∀ b x : EuclideanPoint m,
      HasDerivAt (fun s => euclideanCliffordCoordinateEquiv m (cliffordHermiteWaveletFamily n √(2 * s) b x))
        (euclideanCliffordCoordinateEquiv m
          (smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b)) t :=
  not_forall_hasDerivAt_cliffordHermiteWaveletFamily_heat hm n

/-- **[BS00, §3.2]**, p. 13: `∂ⁿ h_t(x − b)` is a null solution of the heat operator. -/
theorem section_3_2_null_solution {m : ℕ} (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun s => euclideanCliffordCoordinateEquiv m
        (smoothDirac^[n] (fun x' => euclideanHeatKernel m s (x' - b) • (1 : EuclideanCliffordAlgebra m)) x))
      (euclideanCliffordCoordinateEquiv m (smoothLaplacian (fun x'' => smoothDirac^[n]
        (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) x'') x)) t :=
  hasDerivAt_iterate_smoothDirac_euclideanHeatKernel n ht b x

/-- **[BS00, §3.2]**, p. 13, the first three lines of the display:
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

/-- **[BS00, §3.2]**, p. 13, the last line of the display, corrected:
`∂ⁿ h_t(x − b) = (−1)ⁿ 2^{−(3m+2n)/4} π^{−m/2} t^{−(m+2n)/4} ψ_n^{√(2t), b}(x)`. -/
theorem section_3_2_display_family {m : ℕ} (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    smoothDirac^[n] (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) x =
      ((-1) ^ n * (2 : ℝ) ^ (-(3 * (m : ℝ) + 2 * n) / 4) * π ^ (-(m : ℝ) / 2) * t ^ (-((m : ℝ) + 2 * n) / 4)) •
        cliffordHermiteWaveletFamily n √(2 * t) b x :=
  iterate_smoothDirac_euclideanHeatKernel_eq_family n ht b x

/-- **[BS00, §3.2]**, p. 13: `Δ_x ψ_n^{√(2t), b}(x) = Δ_b ψ_n^{√(2t), b}(x)`. -/
theorem section_3_2_laplacian {m : ℕ} (n : ℕ) (a : ℝ) (b x : EuclideanPoint m) :
    smoothLaplacian (fun x' => cliffordHermiteWaveletFamily n a b x') x =
      smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n a b' x) b :=
  smoothLaplacian_cliffordHermiteWaveletFamily_left_eq_right n a b x

/-- **[BS00, §3.2]**, p. 14: the wavelet equation
`(∂_t − Δ_b − (m + 2n)/(4t)) ψ_n^{√(2t), b}(x) = 0`. -/
theorem section_3_2_wavelet_equation {m : ℕ} (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun s => euclideanCliffordCoordinateEquiv m (cliffordHermiteWaveletFamily n √(2 * s) b x))
      (euclideanCliffordCoordinateEquiv m (smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b +
        (((m : ℝ) + 2 * n) / (4 * t)) • cliffordHermiteWaveletFamily n √(2 * t) b x)) t :=
  hasDerivAt_cliffordHermiteWaveletFamily_sqrt n ht b x

/-- **[BS00, §3.2]**, p. 14, the first equation of the first-order system:
`∂_b ψ_n^{a, b} = a⁻¹ ψ_{n+1}^{a, b}`, `a = √(2t)`. -/
theorem section_3_2_system_1 {m : ℕ} (n : ℕ) (a : ℝ) (b x : EuclideanPoint m) :
    smoothDirac (fun b' => cliffordHermiteWaveletFamily n a b' x) b = a⁻¹ • cliffordHermiteWaveletFamily (n + 1) a b x :=
  smoothDirac_cliffordHermiteWaveletFamily_right n a b x

/-- **[BS00, §3.2]**, p. 14, the second equation of the first-order system:
`(∂_t − (m + 2n)/(4t)) ψ_n^{√(2t), b} + (√(2t))⁻¹ ∂_b ψ_{n+1}^{√(2t), b} = 0`. -/
theorem section_3_2_system_2 {m : ℕ} (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun s => euclideanCliffordCoordinateEquiv m (cliffordHermiteWaveletFamily n √(2 * s) b x))
      (euclideanCliffordCoordinateEquiv m ((((m : ℝ) + 2 * n) / (4 * t)) • cliffordHermiteWaveletFamily n √(2 * t) b x -
        (√(2 * t))⁻¹ • smoothDirac (fun b' => cliffordHermiteWaveletFamily (n + 1) √(2 * t) b' x) b)) t :=
  hasDerivAt_cliffordHermiteWaveletFamily_sqrt_system n ht b x

/-! ## §3.3: a combined CWT (pp. 14–15) -/

/-- **[BS00, §3.3]**, p. 14: `(∂_t − Δ_b) e^{inθ} ψ_n^{√(2t), b} = (1/(4t)) (m − 2i∂_θ) e^{inθ} ψ_n^{√(2t), b}`,
`∂_θ e^{inθ} = in e^{inθ}`. -/
theorem section_3_3_equation {m : ℕ} (n : ℕ) (θ : ℝ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun s => Complex.exp (n * θ * Complex.I) • cliffordC m (cliffordHermiteWaveletFamily n √(2 * s) b x))
      (Complex.exp (n * θ * Complex.I) •
          cliffordC m (smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b) +
        ((1 / (4 * t) : ℝ) : ℂ) • ((m : ℂ) • (Complex.exp (n * θ * Complex.I) •
            cliffordC m (cliffordHermiteWaveletFamily n √(2 * t) b x)) -
          (2 * Complex.I) • ((n * Complex.I) • (Complex.exp (n * θ * Complex.I) •
            cliffordC m (cliffordHermiteWaveletFamily n √(2 * t) b x))))) t :=
  hasDerivAt_exp_smul_cliffordHermiteWaveletFamily n θ ht b x

/-- **[BS00, §3.3]**, p. 15: `G₀(e^{iθ}, x) = ψ₀(x) + ∑_{n ≥ 1} Ψ_n(θ, x)/n!`, the series converging. -/
theorem section_3_3_generating {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) (x : EuclideanPoint m) :
    Summable (fun n : ℕ => ((Complex.exp (θ * Complex.I)) ^ n / n.factorial) •
        cliffordC m (cliffordHermiteWavelet m n x)) ∧
      ∑' n : ℕ, ((Complex.exp (θ * Complex.I)) ^ n / n.factorial) • cliffordC m (cliffordHermiteWavelet m n x) =
        cliffordC m (cliffordHermiteWavelet m 0 x) + ∑' n : ℕ, (1 / (n + 1).factorial : ℂ) •
          (Complex.exp ((n + 1 : ℕ) * θ * Complex.I) • cliffordC m (cliffordHermiteWavelet m (n + 1) x)) :=
  summable_exp_smul_cliffordHermiteWavelet hm θ x

/-- **[BS00, §3.3]**, p. 15: `(∂_t − Δ_b − (i/(2t)) ∂_c − m/(4t)) Ψ_n^{√(2t), b, c} = 0`,
`∂_c Ψ_n^{√(2t), b, c} = −in Ψ_n^{√(2t), b, c}` (`hasDerivAt_combinedWavelet_c`). -/
theorem section_3_3_combined_equation {m : ℕ} (n : ℕ) {t : ℝ} (ht : 0 < t) (b : EuclideanPoint m) (c θ : ℝ)
    (x : EuclideanPoint m) :
    HasDerivAt (fun s => combinedWavelet n s b c θ x)
      (Complex.exp (n * (θ - c) * Complex.I) •
          cliffordC m (smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b) +
        (Complex.I / (2 * t)) • ((-(n * Complex.I)) • combinedWavelet n t b c θ x) +
        ((m : ℂ) / (4 * t)) • combinedWavelet n t b c θ x) t :=
  hasDerivAt_combinedWavelet n ht b c θ x

/-- **[BS00, §3.3]**, p. 15, the second form of `𝒯_n`:
`𝒯_n g(a, b, c) = ∫₀^{2π} e^{−in(θ − c)} ∫ (ψ_n^{a,b}(x))† g(θ, x) dx dθ`. -/
theorem section_3_3_transform {m : ℕ} (n : ℕ) (g : ℝ → EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    combinedCWT n g a b c = ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (-(n * (θ - c) * Complex.I)) •
      cliffordWaveletTransform (cliffordHermiteWaveletC m n) (g θ) a b :=
  combinedCWT_eq n g a b c

/-- **[BS00, §3.3]**, p. 15: `𝒯_n` combines the Clifford–Hermite CWT and the Fourier coefficients,
`𝒯_n g(a, b, c) = e^{inc} T_n[∫₀^{2π} e^{−inθ} g(θ, ·) dθ](a, b)`. -/
theorem section_3_3_fourier_coefficient {m : ℕ} (n : ℕ) {g : ℝ → EuclideanSpace ℝ (Fin m) → CliffordCoordVec m}
    (hg : Integrable (Function.uncurry g) ((volume.restrict (Set.Ioc 0 (2 * π))).prod volume))
    (a : ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    combinedCWT n g a b c = Complex.exp (n * c * Complex.I) • cliffordWaveletTransform (cliffordHermiteWaveletC m n)
      (fun x => ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (-(n * θ * Complex.I)) • g θ x) a b :=
  combinedCWT_eq_exp_smul n hg a b c

/-- **[BS00, §3.3]**, p. 15: `𝒯_n` filters out the polynomial behaviour in `x` up to order `n − 1`:
`𝒯_n[φ(θ) q(x) c] = 0` for every real polynomial `q` of degree `< n`. -/
theorem section_3_3_polynomial {m n : ℕ} {q : EuclideanSpace ℝ (Fin m) → ℝ} (hq : q ∈ polyBelow m n)
    (c : CliffordCoordVec m) (φ : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin m)) (c' : ℝ) :
    combinedCWT n (fun θ x => φ θ • (q x • c)) a b c' = 0 :=
  combinedCWT_polyBelow hq c φ ha b c'

/-- **[BS00, §3.3]**, p. 15: `𝒯_n` filters out the periodic behaviour in `θ` except the frequency
`n/(2π)`: `𝒯_n[e^{ikθ} φ(x)] = 0` for `k ≠ n`. -/
theorem section_3_3_periodic {m n : ℕ} {k : ℤ} (hk : k ≠ n) (φ : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (a : ℝ) (b : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    combinedCWT n (fun θ x => Complex.exp (k * θ * Complex.I) • φ x) a b c = 0 :=
  combinedCWT_exp_mul hk φ a b c

/-! ## Errata -/

/-- **[BS00, §2.5]**, p. 9, the second line of the Parseval chain as printed, with `da/a^{m+1}` for
`da/a`, is false: it is invariant under the dilations `f ↦ f(·/λ)` while `⟨f, f⟩` scales by `λᵐ`. -/
theorem section_2_5_parseval_printed {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m),
      cliffordWaveletBracket (cliffordHermiteAdmissibility m n) (cliffordWaveletTransform (cliffordHermiteWaveletC m n) f)
          (cliffordWaveletTransform (cliffordHermiteWaveletC m n) g) =
        cliffordWaveletPrintedParseval (cliffordHermiteWaveletC m n) (cliffordHermiteAdmissibility m n) f g :=
  not_forall_cliffordWaveletBracket_eq_printedParseval hm (cliffordWaveletAdmissible_cliffordHermiteWaveletC hm hn)
    (cliffordHermiteAdmissibility_pos hm hn).ne' (cliffordHermiteWaveletC_ne_zero hm n)

/-- **[BS00, §3.2]**, p. 13, the last line of the display as printed, with `2^{−(2m+n)/2}` for
`2^{−(3m+2n)/4}`, is false. -/
theorem section_3_2_display_printed {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ¬ ∀ t : ℝ, 0 < t → ∀ b x : EuclideanPoint m,
      smoothDirac^[n] (fun x' => euclideanHeatKernel m t (x' - b) • (1 : EuclideanCliffordAlgebra m)) x =
        ((-1) ^ n * (2 : ℝ) ^ (-(2 * (m : ℝ) + n) / 2) * π ^ (-(m : ℝ) / 2) * t ^ (-((m : ℝ) + 2 * n) / 4)) •
          cliffordHermiteWaveletFamily n √(2 * t) b x :=
  iterate_smoothDirac_euclideanHeatKernel_printed hm n

end CliffordAnalysis.BS00
