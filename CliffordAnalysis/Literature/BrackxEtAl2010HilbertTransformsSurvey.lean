/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.CliffordHeavisideRotator
public import CliffordAnalysis.Hardy.MetricHilbertPlaneWave
public import CliffordAnalysis.Hardy.MetricHilbertPrinted
public import CliffordAnalysis.Hardy.HalfSpaceConjugateHarmonic
public import CliffordAnalysis.Hardy.HarmonicPotentialGreen
public import CliffordAnalysis.Distribution.SignumHilbertTransform
public import CliffordAnalysis.Transform.HyperplaneRadonHilbert
public import ClassicalAnalysis.HalfSpace.UpperHalfPlaneLog
public import ClassicalAnalysis.Fourier.PlaneWaveLinearChange
public import CliffordAnalysis.Hardy.CauchyLaplaceRepresentation
public import CliffordAnalysis.Hardy.GeneralizedCauchyDecay
public import CliffordAnalysis.Spherical.PrincipalValueL2
public import CliffordAnalysis.CKSmooth.FourierKernelCK
public import CliffordAnalysis.Transform.CliffordLaguerreCK

/-!
# [BDKD10]: Hilbert transforms in Clifford analysis

F. Brackx, B. De Knock and H. De Schepper, "Hilbert transforms in Clifford analysis," in
E. Bayro-Corrochano and G. Scheuermann (eds.), *Geometric Algebra Computing in Engineering and
Computer Science*, Springer, London, 2010, 163–187, doi:10.1007/978-1-84996-108-0_9 (Crossref); a
survey, read in full in the authors' preprint (AGACSE 2008, LaTeX source and PDF, 26 pp.), whose
pages and equation numbers the docstrings give. §1, pp. 1–4: the Hilbert transform on the line,
Proposition 1. §2, pp. 4–14: the Clifford–Hilbert transform, Proposition 2, Lemmas 1–2, analytic
signals, monogenic extensions, Examples 1–2. §3, pp. 14–20: the generalized Hilbert transforms of
[BDKD05b], [BDKD07] (Propositions 3–5, Lemma 3, Corollary 1). §4, pp. 20–23: the anisotropic Hilbert
transform of [BDKD07b]. §5, pp. 23–24: conclusion.

The survey recalls results of [BDeS05], [BDKDE05], [BDKD05b], [BDKD07], [BDKD07b], [BDDeS12],
[BDeSS09b], [Bra24b] and [DDG23]; each statement here is read off the theorem the library proves for
the original (the same statement in that source's key file), in that source's setting: the line
`ℝ` as a one-dimensional space `V`; the Clifford–Hilbert transform on `L₂(ℝᵐ; ℂ_{m+1})` as
`ē₀H`, `H = ∑ ēⱼRⱼ` (`hilbertL2`, [BDDeS12]), or on test functions in the CK model of [BDeS05]
(`Cl_{0,m}`-valued functions, `∂₀ + ∂`, the factor `ē₀` read as the identity), or as the
distribution `hilbertKernelD` of [Bra24b]; the generalized kernels read through every functional
`ℓ` and in the CK model ([BDKD05b]); mathlib's Fourier transform `e^{−2πi⟨x, y⟩}`, under which the
symbols of degree `0` are the survey's and its plane waves are `e^{2πi⟨a, x⟩}`. New for the survey:
`C⁻` on `L₂` and the projections `C⁺`, `−C⁻` (`Hardy/MultivectorCauchyL2.lean`), Lemma 2, the clause `C⁻g = 0`
of Lemma 1; `ψ± = ½(1 ± ē₀iω)` in `ℂ ⊗ ℝ_{0,m+1}` and the rotator `ē₀α` with the analytic signals of
Example 2 (`Hardy/CliffordHeavisideRotator.lean`); on the line the reflection, the conjugation and the
Hilbert formulae (`ClassicalAnalysis/Fourier/MultiplierReflection.lean`), `t Pv(1/t) = 1`
(`pvInvLine_coord_smul`); the spectra `±ψ±` of `C^±`, the lower half of (38)–(39); the Laplace
transform of `ρⁿ` at complex `z` (`ClassicalAnalysis/Calculus/LaplaceTransformPower.lean`); the
symbol (123) and the printed (108), (116), (117) refuted (`Hardy/MetricHilbertPrinted.lean`); the
Cauchy integral through the Fourier transform and as Laplace transforms on rays, (38)–(39) in full,
(43)–(48) with (48) corrected, (60)–(63) and (66) (`Hardy/CauchyLaplaceRepresentation.lean`, on the
Clifford-free `ClassicalAnalysis/HalfSpace/FourierLaplacePolar.lean`); `exp(−ix₀ē₀y)ψ± = e^{∓x₀|y|}ψ±`
(45) and (64)–(65) (`Hardy/CliffordHeavisideRotator.lean`); the definitions (79)–(86) with the factor
`a_m` (`weightedFinitePart_eq_sphereArea_mul`); the `L₂` boundedness (94) of the four generalized
kernels with P(1)–P(3) (`Spherical/PrincipalValueL2.lean`, on `fourierMultiplierL2_temperedConvolve`)
with §3.1's "not unitary" refuted and its "does not commute with `∂`" proved; `E_p → 0` at infinity
for every `m` and the homogeneity of `𝓚_p` (`Hardy/GeneralizedCauchyDecay.lean`); (122), (125)
(`ClassicalAnalysis/Fourier/PlaneWaveLinearChange.lean`).

Where the formal statement departs from the survey:

* Proposition 1 on `L₂(ℝ)` is stated for `H = i𝓢` (`𝓢² = −1`, `𝓢*𝓢 = 1` follow from `H² = 1`,
  `H* = H`); P(7) through the Cauchy kernel and the limit of `1/(x + iy)`; P(2) for `a > 0` with
  the dilation `f ↦ f(a ·)` (the normalization `|a|^{−1/2}` commutes with `𝓢`) and, for `a < 0`,
  through the reflection; P(6) as the commutation with the `L₂` derivative (the limit of the
  difference quotients); in (6)–(9) `u = Re g = ½(g + ḡ)`, `iv = ½(g − ḡ)`, `sgn ξ = ⟨ξ, e₁⟩/|ξ|`;
* Proposition 2, P(6): `𝓢` commutes with `∂` (test functions), whence `H = ē₀𝓢` anticommutes;
  P(7) on test functions and, for `C⁺`, almost everywhere non-tangentially on `L₂`;
* Lemma 2 prints `H[g] = −g` for `H[h] = −h`;
* (19) in the CK model for polynomials; (58)–(59) as `𝓕[δ] = 1`, `𝓕[𝓚] = iξ`, `2ψ+ = 1 + iξ`;
* §2.5's `exp(−(ē₀α)θ)` is the image of `e^{−iθ}` under the `ℝ`-algebra map `i ↦ ē₀α`
  (`(ē₀α)² = −1`); (72) is read through `ℓ` on test functions with Fourier support off `0`;
* §3.2: "`p = 1` and `P₀ = 1`" (p. 18) is read as `p = 0`, the degree of `P₀ = 1`; Lemma 3 is
  restated with `P_p` inside the limit ([BDKD05b, (5.27)]), as printed it fails;
* §2: (29), (31) and (37) with the symbols `±ψ±` acting on `ℂ_{m+1}` through their matrices
  (`cauchyPlusSymbol`, `cauchyMinusSymbol`); the second formula of (26) as `H[𝓕f] = −𝓕[(iξ/|ξ|)f]`
  for `H = ∑ ēⱼRⱼ`; (57) as the decomposition with `H[δ] = 𝓚`, `H[𝓚] = δ`; (73)–(74) read through
  `ℓ` as (72);
* §2.3: (39)'s right half is stated as `C[−C⁻f] = C[f]` in `ℝ^{m+1}_−`, `C` the Cauchy integral (18)
  (the printed `−C[f]` is the extension of `−C⁻f` by the lower half space's Cauchy formula, the
  survey's `CK[−C⁻f]`); (40) and (41) in the CK model (`ē₀` read as the identity), (41) through
  the real and imaginary parts of the Fourier kernel; `CK[C⁺f]` of (43) is the Fourier integral, which
  is `C[f]` for `x₀ > 0` ((43) and the Laplace forms (44), (46), (47) are stated for `C[f]`); the
  Fourier transform `e^{−2πi⟨x, ξ⟩}` carries no `(2π)^{−m}` and puts `2π(x₀ − i⟨x, ω⟩)` in the Laplace
  transform, so that (62)–(63) hold as printed; (48) holds with the sign `−` (`equation_48_printed`);
  (60)–(63) are stated for `𝓕⁻(e^{−2π|ξ|x₀}ψ±)` applied to `w ∈ ℂ_{m+1}`, the extension of `−C⁻[δ]` to
  `x₀ < 0` being that of `ψ−` at `|x₀|`; (64)–(65) with the inverse of `(x₀ + tē₀ω)ᵐ` in `ℝ_{0,m+1}`
  (`Ring.inverse`), and (66) in the CK model, `(x₀ + ⟨x, ω⟩ω)^{−m} = ψ_ω((x₀ − i⟨x, ω⟩)^{−m})` as in
  (67)–(68);
* §3: (79)–(86) for real `λ`, `Fp` applied coordinatewise; (94) through every `ℓ`, the operator being
  the Fourier multiplier with the symbol (90)–(93) (which is `K ∗ f` on Schwartz `f`, `K` the tempered
  extension of the principal value); "it will not be unitary" is read on the symbol of `cT_{−m−p,p} ∗`,
  `σ^†σ = 1`, and refuted at `m = 2`, `p = 1`; "nor does it commute with the Dirac operator" on the
  symbols, `P_p(ω)ω ≠ ωP_p(ω)` for some `ω` when `P_p ≠ 0`; Proposition 3 (i)'s limit and the homogeneity of
  `𝓚_p` (`⟨𝓚_p, φ(a ·)⟩ = a^p⟨𝓚_p, φ⟩`) in the CK model through every `ℓ`;
* §4: (122) and (125) for an invertible linear `G` of a real inner product space, `δ(Gy − a)` read as
  the pull-back `ψ ↦ |det G|⁻¹ψ(G⁻¹a)` of `δ_a` (the change of variables for functions stated beside
  it), in the Fourier transform `e^{−2πi⟨x, ξ⟩}`;
* §4: (107) and (108) hold with the factor `ē₀e⁰` (and `1/√det G̃`); (116) is read with
  `|x|_G = √⟨x, x⟩_G` in the denominator, (117) with its constant `g⁰⁰ det G̃/det G = 1`, the printed
  (108), (116), (117) refuted (`equation_108_printed`, …); (123) is the symbol of `𝓗_ani` at the
  frequency `a` that `δ(Gy − a)` picks out;
* (P3) is the bounded `L₂` operator together with its agreement with the principal value on test
  functions (in the paper boundedness is a property of the singular integral itself).

The printed forms the library refutes are stated beside the corrected ones, each proved by one
declaration: `equation_30_v_printed`, `equation_48_printed`, `section_3_1_property_4_printed`,
`section_3_1_unitary_printed`, `proposition_3_i_printed`, `lemma_3_printed`, `equation_107_printed`,
`equation_108_printed`, `equation_116_printed`, `equation_117_printed`, `equation_120_printed` and
`equation_126_printed`.

Not stated: §3.1's "it turned out impossible to find a generalized Cauchy kernel" (a report on the
authors' search); the commentary of §§1–5 (signal processing, the
comparisons of the two generalizations, the conclusion); (41)'s "which takes its values in
`span_ℂ(ē₀e₁, …, ē₀eₘ)`", read as said of the exponent `−ix₀ē₀y` (the extension itself, at `x₀ = 0`
the scalar `e^{i⟨x, y⟩}`, takes its values in `span_ℂ(1, ē₀e₁, …, ē₀eₘ)`).

This file is [BDKD10]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Module Matrix TensorProduct Real
open scoped ContDiff Distributions SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian
open scoped ComplexInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis.BDKD10

/-! ### §1: the Hilbert transform on the real line -/

/-- **[BDKD10, (1), (2), (8)], pp. 2–3**: on the line `𝓢 = (1/π) Pv(1/t) ∗` and `H = i𝓢` has the
Fourier symbol `sgn ω`, on Schwartz functions. -/
theorem equation_1_2 (g : 𝓢(ℝ, ℂ)) (s : ℝ) :
    Complex.I * temperedConvolve (((1 / Real.pi : ℝ) : ℂ) • uStar ℝ 1 (-1)) g s =
      𝓕⁻ (fun q : ℝ => ((q / |q| : ℝ) : ℂ) * 𝓕 g q) s :=
  lineHilbert_eq_fourierInv g s

/-- **[BDKD10, §1], p. 2**: `d/dt ln|t| = Pv 1/t`, and `(1/π) Pv(1/t) ∗` maps `πδ` to `Pv 1/t` and
`Pv 1/t` to `−πδ`. -/
theorem section_1_pv (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    -∫ x, Complex.log ‖x‖ * (∂_{(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 1))} φ) x = pvInvLine φ ∧
    IsTemperedConvolution ((1 / Real.pi : ℂ) • pvInvLine)
      ((Real.pi : ℂ) • TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin 1))) pvInvLine ∧
    IsTemperedConvolution ((1 / Real.pi : ℂ) • pvInvLine) pvInvLine
      ((-(Real.pi : ℂ)) • TemperedDistribution.delta (0 : EuclideanSpace ℝ (Fin 1))) :=
  ⟨neg_integral_log_mul_deriv_line φ, isTemperedConvolution_hilbert_delta_line,
    isTemperedConvolution_hilbert_pv_line⟩

/-- **[BDKD10, Proposition 1, P(3)–P(5)], p. 2**: `H = i𝓢` on `L₂(ℝ)` is `i` times the Riesz transform,
the convolution `(1/π) Pv(1/t) ∗` on Schwartz functions, `H² = 1`, `H* = H`, `‖H f‖ = ‖f‖`; hence
`𝓢² = −1`, `𝓢*𝓢 = 1`. -/
theorem proposition_1 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (hV : finrank ℝ V = 1) {v : V}
    (hv : ‖v‖ = 1) :
    (∀ f : Lp ℂ 2 (volume : Measure V),
      lineHilbertL2 V v f = Complex.I • rieszTransformL2 V v f) ∧
      (∀ f : 𝓢(V, ℂ), (rieszTransformL2 V v (f.toLp 2) : V → ℂ) =ᵐ[volume] fun y =>
        temperedConvolve (((1 / Real.pi : ℝ) : ℂ) • uStar V v (-1)) f y) ∧
      (∀ f, lineHilbertL2 V v (lineHilbertL2 V v f) = f) ∧
      (∀ f g, ⟪lineHilbertL2 V v f, g⟫ = ⟪f, lineHilbertL2 V v g⟫) ∧
      ∀ f, ‖lineHilbertL2 V v f‖ = ‖f‖ :=
  lineHilbertL2_properties hV hv

/-- **[BDKD10, Proposition 1, P(7), (3)], p. 2**: the Cauchy kernel of the upper half plane,
`−1/(2πi((x − t) + iy)) = ½P(x − t, y) + (i/2)Q(x − t, y)`, Poisson and conjugate Poisson kernels. -/
theorem proposition_1_p7_kernel {a y : ℝ} (hy : 0 < y) :
    -1 / (2 * Real.pi * Complex.I * (a + y * Complex.I)) =
      (1 / 2 : ℂ) * ((y / (Real.pi * (a ^ 2 + y ^ 2)) : ℝ) : ℂ) +
        (Complex.I / 2) * ((a / (Real.pi * (a ^ 2 + y ^ 2)) : ℝ) : ℂ) :=
  neg_inv_two_pi_I_mul_eq hy

/-- **[BDKD10, Proposition 1, P(7), (5)], p. 2**: `lim_{y→0+} 1/(x + iy) = Pv 1/x − iπδ`, against
Schwartz functions: the Plemelj–Sokhotzki formula `C⁺[f] = ½f + ½iS[f]`. -/
theorem proposition_1_p7 (φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    Tendsto (fun y : ℝ => ∫ x : EuclideanSpace ℝ (Fin 1), (((x 0 : ℂ) + y * Complex.I)⁻¹) * φ x)
      (𝓝[>] 0) (𝓝 (pvInvLine φ - Real.pi * Complex.I * φ 0)) :=
  tendsto_integral_inv_upperHalfPlane φ

/-! ### §1: Proposition 1, P(1), P(2), P(6), and (6)–(9) on `L₂(ℝ)` -/

section line

local notation "𝔼₁" => EuclideanSpace ℝ (Fin 1)

local notation "e₁" => (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1))

/-- **[BDKD10, Proposition 1, P(1), P(2)], p. 2**: `𝓢` commutes with the translations `τ_a` and the
dilations `f ↦ f(a ·)`, `a > 0`, and anticommutes with the reflection `f ↦ f(−·)`: hence
`d_a[𝓢f] = sgn(a) 𝓢[d_a f]`, `a ≠ 0` (for `a < 0`, `d_a` is the reflection after a dilation). -/
theorem proposition_1_p1_p2 (g : Lp ℂ 2 (volume : Measure 𝔼₁)) :
    (∀ a : 𝔼₁, rieszTransformL2 𝔼₁ e₁ (translateL2 a g) = translateL2 a (rieszTransformL2 𝔼₁ e₁ g)) ∧
      (∀ {a : ℝ} (ha : 0 < a), rieszTransformL2 𝔼₁ e₁ (dilationL2 𝔼₁ ℂ ha g) =
        dilationL2 𝔼₁ ℂ ha (rieszTransformL2 𝔼₁ e₁ g)) ∧
      ∀ {a : ℝ} (ha : 0 < a), rieszTransformL2 𝔼₁ e₁ (reflectionL2 (dilationL2 𝔼₁ ℂ ha g)) =
        -reflectionL2 (dilationL2 𝔼₁ ℂ ha (rieszTransformL2 𝔼₁ e₁ g)) :=
  ⟨fun a => rieszTransformL2_translateL2 e₁ a g, fun ha => rieszTransformL2_dilationL2 e₁ ha g,
    fun ha => by rw [rieszTransformL2_reflectionL2, rieszTransformL2_dilationL2]⟩

/-- **[BDKD10, Proposition 1, P(6)], p. 2**: `𝓢` commutes with `d/dt`: if
`t⁻¹(f(· + t) − f) → f'` in `L₂(ℝ)`, then `t⁻¹(𝓢f(· + t) − 𝓢f) → 𝓢f'`. -/
theorem proposition_1_p6 {g g' : Lp ℂ 2 (volume : Measure 𝔼₁)}
    (h : Tendsto (fun t : ℝ => (t⁻¹ : ℂ) • (translateL2 (-(t • e₁)) g - g)) (𝓝[≠] 0) (𝓝 g')) :
    Tendsto (fun t : ℝ => (t⁻¹ : ℂ) • (translateL2 (-(t • e₁)) (rieszTransformL2 𝔼₁ e₁ g) -
      rieszTransformL2 𝔼₁ e₁ g)) (𝓝[≠] 0) (𝓝 (rieszTransformL2 𝔼₁ e₁ g')) :=
  opFourierMultiplierL2_tendsto_diffQuot (isL2Symbol_rieszL2Symbol e₁) e₁ h

/-- **[BDKD10, (6), (7)], p. 3**: the Hilbert formulae: for an analytic signal, `H[g] = g`,
`u = Re g = ½(g + ḡ)` and `iv = ½(g − ḡ)` satisfy `H[u] = iv`, `H[iv] = u`, and
`g = (1 + H)[u] = (1 + H)[iv]`. -/
theorem equation_6_7 {g : Lp ℂ 2 (volume : Measure 𝔼₁)} (hg : lineHilbertL2 𝔼₁ e₁ g = g) :
    lineHilbertL2 𝔼₁ e₁ ((1 / 2 : ℂ) • (g + conjL2 g)) = (1 / 2 : ℂ) • (g - conjL2 g) ∧
      lineHilbertL2 𝔼₁ e₁ ((1 / 2 : ℂ) • (g - conjL2 g)) = (1 / 2 : ℂ) • (g + conjL2 g) ∧
      g = (1 / 2 : ℂ) • (g + conjL2 g) + lineHilbertL2 𝔼₁ e₁ ((1 / 2 : ℂ) • (g + conjL2 g)) ∧
      g = (1 / 2 : ℂ) • (g - conjL2 g) + lineHilbertL2 𝔼₁ e₁ ((1 / 2 : ℂ) • (g - conjL2 g)) :=
  lineHilbertL2_hilbert_formulae e₁ hg

/-- **[BDKD10, (8)], p. 3, the second formula**: `H[𝓕f] = −𝓕[sgn t f(t)]`. -/
theorem equation_8_second (g : Lp ℂ 2 (volume : Measure 𝔼₁)) :
    lineHilbertL2 𝔼₁ e₁ (𝓕 g) = -𝓕 (symbolMulL2 (fun ξ : 𝔼₁ => ((⟪ξ, e₁⟫_ℝ / ‖ξ‖ : ℝ) : ℂ)) g) :=
  lineHilbertL2_fourier e₁ g

/-- **[BDKD10, (9)], p. 3**: the spectrum of an analytic signal `g ∈ H₂(ℝ)` is
`𝓕[g] = (1 + sgn ω)𝓕[u]`: `2𝓕[u]` for `ω > 0` and `0` for `ω < 0`, `u = Re g`. -/
theorem equation_9 {g : Lp ℂ 2 (volume : Measure 𝔼₁)} (hg : lineHilbertL2 𝔼₁ e₁ g = g) :
    (((𝓕 g : Lp ℂ 2 (volume : Measure 𝔼₁)) : 𝔼₁ → ℂ) =ᵐ[volume] fun w => (1 + ((w 0 / |w 0| : ℝ) : ℂ)) *
      ((𝓕 ((1 / 2 : ℂ) • (g + conjL2 g)) : Lp ℂ 2 (volume : Measure 𝔼₁)) : 𝔼₁ → ℂ) w) ∧
    (∀ᵐ w ∂volume, 0 < w 0 → ((𝓕 g : Lp ℂ 2 (volume : Measure 𝔼₁)) : 𝔼₁ → ℂ) w =
      2 * ((𝓕 ((1 / 2 : ℂ) • (g + conjL2 g)) : Lp ℂ 2 (volume : Measure 𝔼₁)) : 𝔼₁ → ℂ) w) ∧
    ∀ᵐ w ∂volume, w 0 < 0 → ((𝓕 g : Lp ℂ 2 (volume : Measure 𝔼₁)) : 𝔼₁ → ℂ) w = 0 :=
  fourier_eq_of_lineHilbertL2_eq_self hg

/-- **[BDKD10, §1], p. 2**: `t Pv(1/t) = 1`: `⟨Pv 1/t, t φ⟩ = ∫ φ`. -/
theorem section_1_t_pv (φ : 𝓢(𝔼₁, ℂ)) :
    pvInvLine (SchwartzMap.smulLeftCLM ℂ (fun x : 𝔼₁ => (x 0 : ℂ)) φ) = ∫ x, φ x :=
  pvInvLine_coord_smul φ

end line

/-! ### §2: the Clifford–Hilbert transform -/

/-- **[BDKD10, (10)], p. 4**: the Riesz transforms `Rⱼ = (2/a_{m+1}) Pv (xⱼ − yⱼ)/|x − y|^{m+1} ∗`,
the components of `𝓢 = ∑ eⱼRⱼ`, on Schwartz functions. -/
theorem equation_10 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (f : 𝓢(V, ℂ)) :
    (rieszTransformL2 V v (f.toLp 2) : V → ℂ) =ᵐ[volume] fun y =>
      temperedConvolve (((Real.Gamma ((finrank ℝ V + 1) / 2) /
        Real.pi ^ (((finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ))) f y :=
  rieszTransformL2_toLp v f

/-- **[BDKD10, (13)], p. 4**: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem equation_13 {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y +
        CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) :=
  ι_mul_ι_add_ι_mul_ι x y

/-- **[BDKD10, §2], p. 4**: `∂² = −Δ`. -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDKD10, (19)], p. 5**: `D_x D̄_x = Δ_{m+1}`, in the CK model, for polynomials. -/
theorem equation_19 {n : ℕ} (f : CKPolynomial n) :
    ckDirac (ckConjugateDirac f) = ckLaplacian f ∧ ckConjugateDirac (ckDirac f) = ckLaplacian f :=
  ⟨ckDirac_ckConjugateDirac f, ckConjugateDirac_ckDirac f⟩

/-- **[BDKD10, (18)], p. 5**: the Cauchy integral of `f ∈ L₂(ℝᵐ)` is monogenic in `ℝ^{m+1}_±`. -/
theorem equation_18 {m : ℕ} (hm : 0 < m)
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    IsMonogenicHS (cauchyTransformL2 m f) {q | q.2 ≠ 0} :=
  isMonogenic_cauchyTransformL2 hm f

/-- **[BDKD10, §2.1], p. 5**: the Cauchy integral is monogenic off `ℝᵐ` and tends to `0` at infinity,
for a continuous density with compact support. -/
theorem equation_18_decay {m : ℕ} (hm : 1 ≤ m) {f : EuclideanPoint m → EuclideanCliffordCoordinates m}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    SmoothCKMonogenicOnNhd (cliffordCauchyTransform f) ((fun t => ((0 : ℝ), t)) '' tsupport f)ᶜ ∧
      Tendsto (fun p => euclideanCliffordCoordinateEquiv m (cliffordCauchyTransform f p))
        (cocompact (ℝ × EuclideanPoint m)) (𝓝 0) :=
  ⟨smoothCKMonogenicOnNhd_cliffordCauchyTransform hf hfc, tendsto_cliffordCauchyTransform_cocompact hm hf hfc⟩

/-- **[BDKD10, (20) and §2.1], pp. 5–6**: `C[f] ∈ H₂(ℝ^{m+1}_+)` for `f ∈ L₂(ℝᵐ)`, and `C` is an
isomorphism of `H₂(ℝᵐ)` onto `H₂(ℝ^{m+1}_+)`. -/
theorem equation_20 {m : ℕ} (hm : 0 < m) :
    (∀ f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      IsHardyUpperHS (cauchyTransformL2 m f)) ∧
    (∀ F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsHardyUpperHS F →
      ∃ g ∈ euclideanHardyL2 m, ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → F q = cauchyTransformL2 m g q) ∧
    ∀ g ∈ euclideanHardyL2 m, ∀ g' ∈ euclideanHardyL2 m,
      (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → cauchyTransformL2 m g q = cauchyTransformL2 m g' q) → g = g' :=
  cauchyTransformL2_hardy_iso hm

/-- **[BDKD10, Proposition 2, P(1)–P(4)], p. 6**: `H` is translation and dilation invariant, norm
preserving and `H² = 1` on `L₂(ℝᵐ; ℂ_{m+1})`. -/
theorem proposition_2_p1_p4 {m : ℕ} (hm : 0 < m)
    (g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ‖hilbertL2 m g‖ = ‖g‖ ∧ hilbertL2 m (hilbertL2 m g) = g ∧
      (∀ a, hilbertL2 m (translateL2 a g) = translateL2 a (hilbertL2 m g)) ∧
      ∀ {l : ℝ} (hl : 0 < l), hilbertL2 m (dilationL2 (EuclideanSpace ℝ (Fin m)) (CliffordC m) hl g) =
        dilationL2 (EuclideanSpace ℝ (Fin m)) (CliffordC m) hl (hilbertL2 m g) :=
  ⟨norm_hilbertL2 hm g, hilbertL2_hilbertL2 hm g, fun a => hilbertL2_translateL2 a g,
    fun hl => hilbertL2_dilationL2 hl g⟩

/-- **[BDKD10, Proposition 2, P(5)], p. 6**: `H*H = HH* = 1`. -/
theorem proposition_2_p5 {m : ℕ} (hm : 0 < m) :
    ContinuousLinearMap.adjoint (hilbertL2 m) * hilbertL2 m = 1 ∧
      hilbertL2 m * ContinuousLinearMap.adjoint (hilbertL2 m) = 1 :=
  adjoint_hilbertL2_mul hm

/-- **[BDKD10, Proposition 2, P(5)], p. 6**: `H* = H`. -/
theorem proposition_2_p5_selfadjoint {m : ℕ} :
    IsSelfAdjoint (hilbertL2 m) ∧ ∀ f g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      inner ℂ (hilbertL2 m f) g = inner ℂ f (hilbertL2 m g) :=
  ⟨isSelfAdjoint_hilbertL2, inner_hilbertL2⟩

/-- **[BDKD10, Proposition 2, P(6)], p. 6**: `𝓢` commutes with `∂`, so `H = ē₀𝓢` anticommutes with
it, for a Clifford-valued test function. -/
theorem proposition_2_p6 {m : ℕ} (hm : 1 ≤ m)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f)
    (hfc : HasCompactSupport (cliffordCoordinates f)) :
    smoothDirac (hilbertTransform m f) = hilbertTransform m (smoothDirac f) :=
  smoothDirac_hilbertTransform hm hf hfc

/-- **[BDKD10, Proposition 2, P(7), (21)], p. 6**: `C^±[f] = ±½f + ½H[f]`, for a Clifford-valued
test function. -/
theorem proposition_2_p7 {m : ℕ} (hm : 1 ≤ m) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) (x : EuclideanPoint m) :
    ∃ h : EuclideanCliffordCoordinates m,
      Tendsto (fun ε : ℝ => ∫ u in {u : EuclideanPoint m | ε < euclideanNorm u},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m u * f (x - u))) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ y, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x - y) * f y))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (f x) + (1 / 2 : ℝ) • h)) ∧
      Tendsto (fun x₀ : ℝ => ∫ y, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x - y) * f y))
        (𝓝[<] 0) (𝓝 (-(1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (f x) + (1 / 2 : ℝ) • h)) :=
  tendsto_cauchyTransform_plemelj hm hf hfc x

/-- **[BDKD10, Proposition 2, P(7)], p. 6**: on `L₂(ℝᵐ)`, the non-tangential limit
`C⁺[f] = ½f + ½ē₀H[f]` almost everywhere. -/
theorem proposition_2_p7_L2 {m : ℕ}
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyTransformL2 m f) (coneHS y α)
      (𝓝 ((cauchyPlusL2 m f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) y))) ∧
    cauchyPlusL2 m f = (2⁻¹ : ℂ) • (f + cliffordL2 m (conjGenZeroOp m) (hilbertL2 m f)) ∧
    hilbertL2 m = ∑ j : Fin m, cliffordL2 m (conjGenOp m j.succ) * rieszL2 m j :=
  ⟨ae_tendsto_cauchyTransformL2 f, cauchyPlusL2_apply f, rfl⟩

/-- **[BDKD10, (22)], p. 6**: `E(0±, x) = ±½δ + ½𝓚`, on a Clifford-valued test function. -/
theorem equation_22 {m : ℕ} (hm : 1 ≤ m)
    {Ψ : EuclideanPoint m → EuclideanCliffordAlgebra m} (hΨ : CliffordSmooth Ψ)
    (hΨc : HasCompactSupport (cliffordCoordinates Ψ)) :
    ∃ h : EuclideanCliffordCoordinates m,
      Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm x},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m x * Ψ x)) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x) * Ψ x))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (Ψ 0) + (1 / 2 : ℝ) • h)) ∧
      Tendsto (fun x₀ : ℝ => ∫ x, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x) * Ψ x))
        (𝓝[<] 0) (𝓝 (-(1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (Ψ 0) + (1 / 2 : ℝ) • h)) :=
  tendsto_cauchyKernel_pairing hm hΨ hΨc

/-- **[BDKD10, (23)], p. 6**: `D_x E = δ`. -/
theorem equation_23 {m : ℕ} :
    ckDistributionalDirac m (ckOfFun (ckFundamentalSolution m)) = ckDelta m :=
  ckDistributionalDirac_ckFundamentalSolution

/-- **[BDKD10, (24)], p. 6**: the Hilbert kernel `𝓚 = (2/a_{m+1}) Pv x̄/|x|^{m+1}`. -/
theorem equation_24 {m : ℕ} :
    hilbertKernelD m = (-((2 / sphereArea (m + 1) : ℝ) : ℂ)) • distU m (-m) :=
  hilbertKernelD_eq_sphereArea

/-- **[BDKD10, (25)], p. 7**: `L₂(ℝᵐ) = H₂(ℝᵐ) ⊕ H₂(ℝᵐ)^⊥`, `H₂(ℝᵐ)` closed. -/
theorem equation_25 {m : ℕ} :
    IsClosed (euclideanHardyL2 m : Set (Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))))) ∧
      IsCompl (euclideanHardyL2 m) (euclideanHardyL2 m)ᗮ :=
  ⟨isClosed_euclideanHardyL2, isCompl_euclideanHardyL2⟩

/-- **[BDKD10, §2.1], p. 7**: `C⁺` and `−C⁻` are the orthogonal projections of
`L₂ = H₂(ℝᵐ) ⊕ H₂(ℝᵐ)^⊥`: `f = C⁺f − C⁻f`, `C⁺C⁺ = C⁺`, `(−C⁻)(−C⁻) = −C⁻`, `C⁺C⁻ = C⁻C⁺ = 0`,
`⟨C⁺f, C⁻f⟩ = 0`. -/
theorem section_2_1_projections {m : ℕ} (hm : 0 < m)
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    cauchyPlusL2 m f - cauchyMinusL2 m f = f ∧ cauchyPlusL2 m (cauchyPlusL2 m f) = cauchyPlusL2 m f ∧
      -cauchyMinusL2 m (-cauchyMinusL2 m f) = -cauchyMinusL2 m f ∧
      cauchyPlusL2 m (cauchyMinusL2 m f) = 0 ∧ cauchyMinusL2 m (cauchyPlusL2 m f) = 0 ∧
      inner ℂ (cauchyPlusL2 m f) (cauchyMinusL2 m f) = 0 :=
  ⟨cauchyPlusL2_sub_cauchyMinusL2 f, cauchyPlusL2_cauchyPlusL2 hm f,
    neg_cauchyMinusL2_neg_cauchyMinusL2 hm f, cauchyPlusL2_cauchyMinusL2 hm f,
    cauchyMinusL2_cauchyPlusL2 hm f, inner_cauchyPlusL2_cauchyMinusL2 hm f f⟩

/-- **[BDKD10, Lemma 1], p. 7**: `g ∈ H₂(ℝᵐ)` iff `H[g] = g` (`ē₀H[g] = g` for `H = ∑ ēⱼRⱼ`), iff
`C⁺[g] = g`, iff `C⁻[g] = 0`. -/
theorem lemma_1 {m : ℕ} (g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (g ∈ euclideanHardyL2 m ↔ cliffordL2 m (conjGenZeroOp m) (hilbertL2 m g) = g) ∧
      (g ∈ euclideanHardyL2 m ↔ cauchyPlusL2 m g = g) ∧ (g ∈ euclideanHardyL2 m ↔ cauchyMinusL2 m g = 0) :=
  ⟨mem_euclideanHardyL2, mem_euclideanHardyL2_iff_cauchyPlusL2, mem_euclideanHardyL2_iff_cauchyMinusL2⟩

/-- **[BDKD10, Lemma 2], p. 7**: `h ∈ H₂(ℝᵐ)^⊥` iff `H[h] = −h`, iff `C⁺[h] = 0`, iff `C⁻[h] = −h`. -/
theorem lemma_2 {m : ℕ} (hm : 0 < m)
    {h : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))} :
    (h ∈ (euclideanHardyL2 m)ᗮ ↔ cliffordL2 m (conjGenZeroOp m) (hilbertL2 m h) = -h) ∧
      (h ∈ (euclideanHardyL2 m)ᗮ ↔ cauchyPlusL2 m h = 0) ∧
      (h ∈ (euclideanHardyL2 m)ᗮ ↔ cauchyMinusL2 m h = -h) :=
  mem_orthogonal_euclideanHardyL2_iff hm

/-- **[BDKD10, (26), (28)], pp. 7–8**: `𝓕[H[f]] = iξ 𝓕[f]` on `L₂(ℝᵐ)`. -/
theorem equation_26 {m : ℕ}
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ((FourierTransform.fourier (hilbertL2 m f) : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
        EuclideanSpace ℝ (Fin m) → CliffordC m) =ᵐ[volume]
      fun ξ => hilbertSymbol m ξ (((FourierTransform.fourier f :
        Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
          EuclideanSpace ℝ (Fin m) → CliffordC m) ξ) :=
  coeFn_fourier_hilbertL2 f

/-- **[BDKD10, (26)], p. 7, the second formula**: `H[𝓕f] = −𝓕[(iξ/|ξ|) f]` on `L₂(ℝᵐ)`, the
survey's `ē₀H[𝓕f] = e₀𝓕[iωf]` for `H = ∑ ēⱼRⱼ`. -/
theorem equation_26_second {m : ℕ}
    (g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    hilbertL2 m (𝓕 g) = -𝓕 (opSymbolMulL2 (hilbertSymbol m) g) :=
  hilbertL2_fourier g

/-- **[BDKD10, (29), (31), (42)], pp. 8, 10**: `C^± = 𝓕⁻[±ψ± 𝓕f]` and `𝓕[C^±f] = ±ψ±𝓕[f]`, the
symbols `±ψ± = ½(±1 + ē₀ iξ/|ξ|)` acting on `ℂ_{m+1}`; (42) repeats (31). -/
theorem equation_29_31 {m : ℕ}
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    cauchyPlusL2 m f = opFourierMultiplierL2 (cauchyPlusSymbol m) f ∧
      cauchyMinusL2 m f = opFourierMultiplierL2 (cauchyMinusSymbol m) f ∧
      𝓕 (cauchyPlusL2 m f) = opSymbolMulL2 (cauchyPlusSymbol m) (𝓕 f) ∧
      𝓕 (cauchyMinusL2 m f) = opSymbolMulL2 (cauchyMinusSymbol m) (𝓕 f) :=
  ⟨cauchyPlusL2_eq_opFourierMultiplierL2 f, cauchyMinusL2_eq_opFourierMultiplierL2 f,
    fourier_cauchyPlusL2 f, fourier_cauchyMinusL2 f⟩

/-- **[BDKD10, (30), (i)–(v)], p. 8**: `ψ± = ½(1 ± ē₀iω)`: `ψ±² = ψ±`, `ψ+ψ− = ψ−ψ+ = 0`,
`ψ+ + ψ− = 1`, `ψ+ − ψ− = ē₀iω`, `iē₀ω ψ± = ±ψ±`. -/
theorem equation_30 {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) :
    heavisideEzeroPos m ξ * heavisideEzeroPos m ξ = heavisideEzeroPos m ξ ∧
      heavisideEzeroNeg m ξ * heavisideEzeroNeg m ξ = heavisideEzeroNeg m ξ ∧
      heavisideEzeroPos m ξ * heavisideEzeroNeg m ξ = 0 ∧
      heavisideEzeroNeg m ξ * heavisideEzeroPos m ξ = 0 ∧
      heavisideEzeroPos m ξ + heavisideEzeroNeg m ξ = 1 ∧
      heavisideEzeroPos m ξ - heavisideEzeroNeg m ξ = Complex.I ⊗ₜ ezeroSignum m ξ ∧
      (Complex.I ⊗ₜ ezeroSignum m ξ) * heavisideEzeroPos m ξ = heavisideEzeroPos m ξ ∧
      (Complex.I ⊗ₜ ezeroSignum m ξ) * heavisideEzeroNeg m ξ = -heavisideEzeroNeg m ξ :=
  heavisideEzero_relations hξ

/-- **[BDKD10, (30) (v)], p. 8**, as printed: `i e₀ ω ψ± = ±ψ±`, with the unbarred `e₀`, fails
(at `m = 1`, `ξ = e₁`; it is `∓ψ±`). -/
theorem equation_30_v_printed :
    ¬ ∀ (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m)), ξ ≠ 0 →
      (Complex.I ⊗ₜ[ℝ] (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (standardBasisVector 0) *
        CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (spatialVec (‖ξ‖⁻¹ • ξ)))) *
          heavisideEzeroPos m ξ = heavisideEzeroPos m ξ :=
  unbarred_mul_heavisideEzeroPos_ne

/-- **[BDKD10, (32), (33)], p. 8**: the spectra `ψ±𝓕[f]` are causal, `ψ∓ψ± = 0`. -/
theorem equation_32_33 {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) (y : CliffordCoordVec m) :
    cliffordCoordMul (heavisideNeg m ξ) (cliffordCoordMul (heavisidePos m ξ) y) = 0 ∧
      cliffordCoordMul (heavisidePos m ξ) (cliffordCoordMul (heavisideNeg m ξ) y) = 0 := by
  rw [← cliffordCoordMul_assoc, ← cliffordCoordMul_assoc, (heaviside_relations hξ).2.1, (heaviside_relations hξ).2.2.1]
  simp [cliffordCoordMul]

/-- **[BDKD10, (34)], p. 9**: `ℝ_{0,m+1} = ℝ_{0,m} ⊕ ē₀ℝ_{0,m}`. -/
theorem equation_34 {m : ℕ} :
    (∀ a : EuclideanCliffordAlgebra (m + 1), reOp m a ∈ cliffordSpatial m ∧
      imOp m a ∈ cliffordSpatial m ∧ reOp m a + cliffordConj (CliffordAlgebra.ι
        (euclideanQuadraticForm (m + 1)) (standardBasisVector 0)) * imOp m a = a) ∧
    ∀ a u v : EuclideanCliffordAlgebra (m + 1), u ∈ cliffordSpatial m → v ∈ cliffordSpatial m →
      a = u + cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
        (standardBasisVector 0)) * v → u = reOp m a ∧ v = imOp m a :=
  ⟨fun a => ⟨mem_cliffordSpatial_reOp a, mem_cliffordSpatial_imOp a,
    reOp_add_conj_gen_zero_mul_imOp a⟩, fun _ _ _ hu hv h => eq_reOp_of_eq_add hu hv h⟩

/-- **[BDKD10, (35), (36)], p. 9**: `g = (1 + H)[u] = (1 + H)[ē₀v]`, with `𝒜 = 1 + ē₀H`, `ℬ = H + ē₀`. -/
theorem equation_35_36 {m : ℕ} (hm : 0 < m) :
    (∀ g ∈ euclideanHardyL2 m, g = hardyAL2 m (cliffordL2 m (reOp m) g) ∧
      g = hardyBL2 m (cliffordL2 m (imOp m) g)) ∧
    ∀ u ∈ spatialL2 m, ∀ v ∈ spatialL2 m,
      hardyAL2 m u ∈ euclideanHardyL2 m ∧ hardyBL2 m v ∈ euclideanHardyL2 m :=
  ⟨fun _ hg => ⟨eq_hardyAL2_reL2 hg, eq_hardyBL2_imL2 hg⟩,
    fun u _ v _ => ⟨hardyAL2_mem_euclideanHardyL2 hm u, hardyBL2_mem_euclideanHardyL2 hm v⟩⟩

/-- **[BDKD10, (37)], p. 9**: an analytic signal `g = u + ē₀v ∈ H₂(ℝᵐ)` has the spectrum
`𝓕[g] = (1 + ē₀ iξ/|ξ|)𝓕[u] = 2ψ+𝓕[u]`. -/
theorem equation_37 {m : ℕ} {g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hg : g ∈ euclideanHardyL2 m) :
    𝓕 g = opSymbolMulL2 (fun ξ => 1 + cliffordLift m (conjGenZeroOp m) * hilbertSymbol m ξ)
        (𝓕 (cliffordL2 m (reOp m) g)) ∧
      𝓕 g = (2 : ℂ) • opSymbolMulL2 (cauchyPlusSymbol m) (𝓕 (cliffordL2 m (reOp m) g)) :=
  fourier_of_mem_euclideanHardyL2 hg

/-- **[BDKD10, (38), (39)], p. 9**: `C[C⁺f] = 0` in `ℝ^{m+1}_−` and `C[−C⁻f] = 0` in
`ℝ^{m+1}_+`. -/
theorem equation_38_39_zero {m : ℕ} (hm : 0 < m)
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, q.2 < 0 → cauchyTransformL2 m (cauchyPlusL2 m f) q = 0) ∧
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → cauchyTransformL2 m (-cauchyMinusL2 m f) q = 0 :=
  ⟨fun _ hq => cauchyTransformL2_cauchyPlusL2_of_neg hm f hq,
    fun _ hq => cauchyTransformL2_neg_cauchyMinusL2_of_pos hm f hq⟩

/-- **[BDKD10, (38), §2.1], pp. 6, 9**: an `F ∈ H₂(ℝ^{m+1}_+)` is the Cauchy integral of its boundary
value in `H₂(ℝᵐ)`. -/
theorem equation_38 {m : ℕ} (hm : 0 < m) :
    (∀ F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsHardyUpperHS F →
      ∃ g ∈ euclideanHardyL2 m, (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
        F q = cauchyTransformL2 m g q) ∧
        Tendsto (fun z => ∫ x, ‖F (x, z) - (g : EuclideanSpace ℝ (Fin m) → CliffordC m) x‖ ^ 2)
          (𝓝[>] 0) (𝓝 0) ∧
        ∀ᵐ y, ∀ α, 0 < α → Tendsto F (coneHS y α)
          (𝓝 ((g : EuclideanSpace ℝ (Fin m) → CliffordC m) y))) ∧
    (∀ g ∈ euclideanHardyL2 m, IsHardyUpperHS (cauchyTransformL2 m g) ∧
      Tendsto (fun z => ∫ x, ‖cauchyTransformL2 m g (x, z) -
        (g : EuclideanSpace ℝ (Fin m) → CliffordC m) x‖ ^ 2) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsHardyUpperHS F →
      ∀ g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      Tendsto (fun z => ∫ x, ‖F (x, z) - (g : EuclideanSpace ℝ (Fin m) → CliffordC m) x‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) →
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → F q = cauchyTransformL2 m g q :=
  ⟨fun _ hF => hF.exists_boundary hm, fun _ hg => ⟨isHardyUpperHS_cauchyTransformL2 hm _,
    tendsto_cauchyTransformL2 hg⟩, (hardyUpperHS_iso hm 1).2.2⟩

/-! ### §2.3: monogenic extensions of analytic signals -/

/-- **[BDKD10, (38), (39)], p. 9**: `C[C⁺f] = C[f]` in `ℝ^{m+1}_+` and `C[−C⁻f] = C[f]` in
`ℝ^{m+1}_−`, `C` the Cauchy integral (18) (the survey prints `−C[f]` in (39), the extension of `−C⁻f`
by the lower half space's Cauchy formula). -/
theorem equation_38_39 {m : ℕ} (hm : 0 < m) (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
      cauchyTransformL2 m (cauchyPlusL2 m f) q = cauchyTransformL2 m f q) ∧
    ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, q.2 < 0 →
      cauchyTransformL2 m (-cauchyMinusL2 m f) q = cauchyTransformL2 m f q :=
  ⟨fun _ hq => cauchyTransformL2_cauchyPlusL2_of_pos hm f hq,
    fun _ hq => cauchyTransformL2_neg_cauchyMinusL2_of_neg hm f hq⟩

/-- **[BDKD10, (40)], p. 9**: a real-analytic `φ` has a monogenic extension `CK[φ]` near `{0} × Ω`
(in the CK model, `ē₀` read as the identity). -/
theorem equation_40_extension {m : ℕ} (hm : m ≠ 0) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ U : Set (ℝ × EuclideanPoint m), IsOpen U ∧ (∀ x ∈ Ω, ((0 : ℝ), x) ∈ U) ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧
        ∀ x ∈ Ω, F (0, x) = f x :=
  exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt hm hf

/-- **[BDKD10, (40)], p. 9**: `CK[φ] = exp(−x₀∂)[φ] = ∑ⱼ (−1)ʲ/j! x₀ʲ ∂ʲ[φ]` near `x₀ = 0`, in
coordinates. -/
theorem equation_40 {m : ℕ} (hm : m ≠ 0) {U : Set (ℝ × EuclideanPoint m)} (hU : IsOpen U)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} (hF : SmoothCKMonogenicOnNhd F U)
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : ∀ y ∈ Ω, F (0, y) = f y) {x : EuclideanPoint m} (hx : x ∈ Ω) (hxU : ((0 : ℝ), x) ∈ U) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun k => (t ^ k / k.factorial) •
          euclideanCliffordCoordinateEquiv m ((fun g => -smoothDirac g)^[k] f x))
        (euclideanCliffordCoordinateEquiv m (F (t, x))) :=
  hasSum_iterate_neg_smoothDirac_of_smoothCKMonogenicOnNhd hm hU hF hΩ hf hx hxU

/-- **[BDKD10, (41)], p. 10**: the Fourier kernel `e^{i⟨x, y⟩}` extends to
`exp(−ix₀ē₀y)e^{i⟨x, y⟩}`, through its real and imaginary parts in the CK model, `y = rω`:
`cos(r⟨x, ω⟩) ch(rx₀) + sin(r⟨x, ω⟩) sh(rx₀) ω` and `sin(r⟨x, ω⟩) ch(rx₀) − cos(r⟨x, ω⟩) sh(rx₀) ω` are
monogenic on `ℝ^{m+1}` and the only monogenic functions with these values on `x₀ = 0`. -/
theorem equation_41 {n : ℕ} (hn : 1 ≤ n) (η : unitSphere n) (r : ℝ) :
    SmoothCKMonogenicOnNhd (fun p : ℝ × EuclideanPoint n =>
      (Real.cos (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : EuclideanSpace ℝ (Fin n)) j) *
          Real.cosh (r * p.1)) • 1 +
        (Real.sin (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : EuclideanSpace ℝ (Fin n)) j) *
          Real.sinh (r * p.1)) • CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η))
        Set.univ ∧
    SmoothCKMonogenicOnNhd (fun p : ℝ × EuclideanPoint n =>
      (Real.sin (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : EuclideanSpace ℝ (Fin n)) j) *
          Real.cosh (r * p.1)) • 1 -
        (Real.cos (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : EuclideanSpace ℝ (Fin n)) j) *
          Real.sinh (r * p.1)) • CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η))
        Set.univ ∧
    (∀ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n, SmoothCKMonogenicOnNhd G Set.univ →
      (∀ x : EuclideanPoint n, G (0, x) =
        Real.cos (r * ∑ j, x j * euclideanSpaceEquiv n (η : EuclideanSpace ℝ (Fin n)) j) • 1) → ∀ p,
      G p = (Real.cos (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : EuclideanSpace ℝ (Fin n)) j) *
          Real.cosh (r * p.1)) • 1 +
        (Real.sin (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : EuclideanSpace ℝ (Fin n)) j) *
          Real.sinh (r * p.1)) • CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)) ∧
    ∀ G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n, SmoothCKMonogenicOnNhd G Set.univ →
      (∀ x : EuclideanPoint n, G (0, x) =
        Real.sin (r * ∑ j, x j * euclideanSpaceEquiv n (η : EuclideanSpace ℝ (Fin n)) j) • 1) → ∀ p,
      G p = (Real.sin (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : EuclideanSpace ℝ (Fin n)) j) *
          Real.cosh (r * p.1)) • 1 -
        (Real.cos (r * ∑ j, p.2 j * euclideanSpaceEquiv n (η : EuclideanSpace ℝ (Fin n)) j) *
          Real.sinh (r * p.1)) • CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) :=
  ⟨smoothCKMonogenicOnNhd_planeWaveCos η r, smoothCKMonogenicOnNhd_planeWaveSin η r,
    fun _ hG h0 p => eqOn_planeWaveCos hn η r hG h0 p, fun _ hG h0 p => eqOn_planeWaveSin hn η r hG h0 p⟩

/-- **[BDKD10, (43), (45)], p. 10**: `CK[C⁺f](x₀, x) = 𝓕⁻(e^{−2π|ξ|x₀}ψ+(ξ)𝓕f(ξ))(x)` is the Cauchy
integral `C[f]` for `x₀ > 0`. -/
theorem equation_43 {m : ℕ} (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    cauchyTransformL2 m f q = 𝓕⁻ (fun ξ => rexp (-(2 * π * ‖ξ‖ * q.2)) •
      cauchyPlusSymbol m ξ (((𝓕 f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) : EuclideanSpace ℝ (Fin m) → CliffordC m) ξ)) q.1 :=
  cauchyTransformL2_eq_fourierInv f hq

/-- **[BDKD10, (45)], p. 10**: `K = iē₀ω` squares to `1` and `exp(−ix₀ē₀y) = ch(x₀|y|) − sh(x₀|y|)K`
acts on `ψ±` as `e^{∓x₀|y|}`, `y = |y|ω ≠ 0`. -/
theorem equation_45 {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) (s : ℝ) :
    (Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ) * (Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ) = 1 ∧
      (Real.cosh s • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (m + 1)) -
          Real.sinh s • (Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ)) * heavisideEzeroPos m ξ =
        Real.exp (-s) • heavisideEzeroPos m ξ ∧
      (Real.cosh s • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (m + 1)) -
          Real.sinh s • (Complex.I ⊗ₜ[ℝ] ezeroSignum m ξ)) * heavisideEzeroNeg m ξ =
        Real.exp s • heavisideEzeroNeg m ξ :=
  cosh_sub_sinh_mul_heavisideEzero hξ s

/-- **[BDKD10, (44), (46), (47)], p. 10**: for `x₀ > 0`,
`C[f](x₀, x) = ∫_{S^{m−1}} ψ+(ω) 𝓛[ρ^{m−1}𝓕f(ρω)](2π(x₀ − i⟨x, ω⟩)) dσ(ω)`. -/
theorem equation_44_47 {m : ℕ} (hm : 0 < m) (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) {q : EuclideanSpace ℝ (Fin m) × ℝ}
    (hq : 0 < q.2) :
    cauchyTransformL2 m f q = ∫ η, cauchyPlusSymbol m η (∫ ρ in Set.Ioi (0 : ℝ), ((ρ : ℂ) ^ (m - 1) *
      Complex.exp (-(2 * π * ((q.2 : ℂ) - ⟪q.1, (η : EuclideanSpace ℝ (Fin m))⟫_ℝ * Complex.I)) * ρ)) •
        ((𝓕 f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) : EuclideanSpace ℝ (Fin m) → CliffordC m) (ρ • (η : EuclideanSpace ℝ (Fin m))))
      ∂sphereMeasure m :=
  cauchyTransformL2_eq_integral_sphere hm f hq

/-- **[BDKD10, (48)], p. 10**, corrected: for `x₀ < 0`,
`C[f](x₀, x) = −∫_{S^{m−1}} ψ−(ω) 𝓛[ρ^{m−1}𝓕f(ρω)](2π(−x₀ − i⟨x, ω⟩)) dσ(ω)`, `ψ− = −cauchyMinusSymbol`. -/
theorem equation_48 {m : ℕ} (hm : 0 < m) (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) {q : EuclideanSpace ℝ (Fin m) × ℝ}
    (hq : q.2 < 0) :
    cauchyTransformL2 m f q = -∫ η, (-cauchyMinusSymbol m η) (∫ ρ in Set.Ioi (0 : ℝ),
      ((ρ : ℂ) ^ (m - 1) * Complex.exp (-(2 * π * (((-q.2 : ℝ) : ℂ) -
        ⟪q.1, (η : EuclideanSpace ℝ (Fin m))⟫_ℝ * Complex.I)) * ρ)) •
        ((𝓕 f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) : EuclideanSpace ℝ (Fin m) → CliffordC m) (ρ • (η : EuclideanSpace ℝ (Fin m))))
      ∂sphereMeasure m :=
  cauchyTransformL2_eq_integral_sphere_of_neg hm f hq

/-- **[BDKD10, (48)], p. 10**, as printed: without the sign `−` it fails (some `C[f] ≠ 0` in
`ℝ^{m+1}_−`, `m = 1`). -/
theorem equation_48_printed :
    ¬ ∀ (m : ℕ), 0 < m → ∀ (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) (q : EuclideanSpace ℝ (Fin m) × ℝ), q.2 < 0 →
      cauchyTransformL2 m f q = ∫ η, (-cauchyMinusSymbol m η) (∫ ρ in Set.Ioi (0 : ℝ),
        ((ρ : ℂ) ^ (m - 1) * Complex.exp (-(2 * π * (((-q.2 : ℝ) : ℂ) -
          ⟪q.1, (η : EuclideanSpace ℝ (Fin m))⟫_ℝ * Complex.I)) * ρ)) •
          ((𝓕 f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) : EuclideanSpace ℝ (Fin m) → CliffordC m) (ρ • (η : EuclideanSpace ℝ (Fin m))))
        ∂sphereMeasure m :=
  not_forall_cauchyTransformL2_eq_integral_sphere_of_neg_printed

/-! ### Examples 1 and 2 -/

/-- **[BDKD10, (56)], p. 11**: `𝓚 ∗ 𝓚 = δ`. -/
theorem equation_56 {m : ℕ} (hm : 0 < m) :
    IsConvolutionD (hilbertKernelD m) (hilbertKernelD m) (deltaD m) :=
  isConvolutionD_hilbertKernelD hm

/-- **[BDKD10, (58)], p. 12**: `𝓕[δ] = 1`, `H[δ] = 𝓚`. -/
theorem equation_58_delta {m : ℕ} (hm : 0 < m) :
    IsProductD (distU m 0) (oneD m) (distU m 0) ∧
      IsSProductR (distU m 0) (vee (oneD m)) (-signumT m 0) ∧
      vee (distU m 0) = -signumT m 0 ∧
      fourierD (deltaD m) = oneD m ∧ IsHilbertD (deltaD m) (hilbertKernelD m) ∧
      IsProductD (Complex.I • distU m 0) (oneD m) (Complex.I • distU m 0) ∧
      signumFourierD (vee (deltaD m)) = vee (oneD m) ∧
      IsSProductR (Complex.I • distU m 0) (vee (oneD m)) ((-Complex.I) • signumT m 0) ∧
      signumFourierD (vee (hilbertKernelD m)) = (-Complex.I) • signumT m 0 :=
  hilbert_diagram_deltaD hm

/-- **[BDKD10, (55), (58)], pp. 11–12**: `H[𝓚] = δ`, `𝓕[𝓚] = iξ`. -/
theorem equation_58 {m : ℕ} (hm : 0 < m) :
    IsHilbertD (hilbertKernelD m) (deltaD m) ∧
      fourierD (hilbertKernelD m) = Complex.I • distU m 0 ∧
      IsProductD (Complex.I • distU m 0) (Complex.I • distU m 0) (oneD m) ∧
      IsSProductR (Complex.I • distU m 0) ((-Complex.I) • signumT m 0) (vee (oneD m)) :=
  hilbert_diagram_hilbertKernelD hm

/-- **[BDKD10, (57)], p. 12**: `𝓚 = (½𝓚 + ½δ) + (½𝓚 − ½δ)`, with `H[δ] = 𝓚` and `H[𝓚] = δ`. -/
theorem equation_57 {m : ℕ} (hm : 0 < m) :
    hilbertKernelD m = ((1 / 2 : ℂ) • hilbertKernelD m + (1 / 2 : ℂ) • deltaD m) +
        ((1 / 2 : ℂ) • hilbertKernelD m - (1 / 2 : ℂ) • deltaD m) ∧
      IsHilbertD (deltaD m) (hilbertKernelD m) ∧ IsHilbertD (hilbertKernelD m) (deltaD m) :=
  ⟨by module, isHilbertD_deltaD hm, isHilbertD_hilbertKernelD hm⟩

/-- **[BDKD10, (59)], p. 12**: `𝓕[δ + 𝓚] = 1 + iξ/|ξ| = 2ψ+`. -/
theorem equation_59 {m : ℕ} (hm : 0 < m) :
    fourierD (deltaD m + hilbertKernelD m) = oneD m + Complex.I • distU m 0 := by
  rw [fourierD_add isTemperedD_deltaD (isTemperedD_hilbertKernelD hm),
    (equation_58_delta hm).2.2.2.1, (equation_58 hm).2.1]

/-- **[BDKD10, §2.4], p. 12**: `𝓛[ρ^{m−1}](z) = Γ(m)/z^m` for `Re z > 0`, here with `n = m − 1`:
`∫₀^∞ ρⁿ e^{−zρ} dρ = n!/z^{n+1}`. -/
theorem section_2_4_laplace {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ∫ ρ in Set.Ioi (0 : ℝ), (ρ : ℂ) ^ n * Complex.exp (-z * ρ) = n.factorial / z ^ (n + 1) :=
  integral_pow_mul_cexp_neg_mul_Ioi hz n

/-- **[BDKD10, (60)–(63)], pp. 12–13**: the Cauchy–Kowalewski extensions of `C⁺[δ] = 𝓕⁻[ψ+]` to
`x₀ > 0` and of `−C⁻[δ] = 𝓕⁻[ψ−]`, `ψ− = −cauchyMinusSymbol`: `𝓕⁻(e^{−2π|ξ|x₀}ψ±)(x) =
∫_{S^{m−1}} 𝓛[ρ^{m−1}](2π(x₀ − i⟨x, ω⟩))ψ±(ω) dσ(ω) = (m − 1)!/(2π)^m ∫_{S^{m−1}} (x₀ − i⟨x, ω⟩)^{−m}ψ±(ω)
dσ(ω)`, applied to `w ∈ ℂ_{m+1}` (for `−C⁻[δ]` the survey's `x₀ < 0` with `−x₀` is this at `|x₀|`). -/
theorem equation_60_63 {m : ℕ} (hm : 0 < m) (w : CliffordC m) (x : EuclideanSpace ℝ (Fin m)) {x₀ : ℝ}
    (hx₀ : 0 < x₀) :
    (𝓕⁻ (fun ξ => rexp (-(2 * π * ‖ξ‖ * x₀)) • cauchyPlusSymbol m ξ w) x =
        ∫ η, (∫ ρ in Set.Ioi (0 : ℝ), (ρ : ℂ) ^ (m - 1) *
          Complex.exp (-(2 * π * ((x₀ : ℂ) - ⟪x, (η : EuclideanSpace ℝ (Fin m))⟫_ℝ * Complex.I)) * ρ)) •
            cauchyPlusSymbol m η w ∂sphereMeasure m ∧
      𝓕⁻ (fun ξ => rexp (-(2 * π * ‖ξ‖ * x₀)) • cauchyPlusSymbol m ξ w) x =
        (((m - 1).factorial / (2 * π) ^ m : ℝ) : ℂ) • ∫ η, ((x₀ : ℂ) -
          ⟪x, (η : EuclideanSpace ℝ (Fin m))⟫_ℝ * Complex.I) ^ (-(m : ℤ)) • cauchyPlusSymbol m η w
          ∂sphereMeasure m) ∧
    (𝓕⁻ (fun ξ => rexp (-(2 * π * ‖ξ‖ * x₀)) • (-cauchyMinusSymbol m ξ) w) x =
        ∫ η, (∫ ρ in Set.Ioi (0 : ℝ), (ρ : ℂ) ^ (m - 1) *
          Complex.exp (-(2 * π * ((x₀ : ℂ) - ⟪x, (η : EuclideanSpace ℝ (Fin m))⟫_ℝ * Complex.I)) * ρ)) •
            (-cauchyMinusSymbol m η) w ∂sphereMeasure m ∧
      𝓕⁻ (fun ξ => rexp (-(2 * π * ‖ξ‖ * x₀)) • (-cauchyMinusSymbol m ξ) w) x =
        (((m - 1).factorial / (2 * π) ^ m : ℝ) : ℂ) • ∫ η, ((x₀ : ℂ) -
          ⟪x, (η : EuclideanSpace ℝ (Fin m))⟫_ℝ * Complex.I) ^ (-(m : ℤ)) • (-cauchyMinusSymbol m η) w
          ∂sphereMeasure m) :=
  fourierInv_exp_smul_cauchyPlusSymbol hm w x hx₀

/-- **[BDKD10, (64), (65)], p. 13**: `ψ+/(x₀ − it)ᵐ = ψ+/(x₀ + tē₀ω)ᵐ` and
`ψ−/(x₀ + it)ᵐ = ψ−/(x₀ + tē₀ω)ᵐ` in `ℂ ⊗ ℝ_{0,m+1}`, `t = ⟨x, ω⟩`, the inverse in `ℝ_{0,m+1}`. -/
theorem equation_64_65 {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) (x₀ t : ℝ) (k : ℕ) :
    ((((x₀ : ℂ) - t * Complex.I) ^ k)⁻¹ ⊗ₜ[ℝ] (1 : EuclideanCliffordAlgebra (m + 1))) *
        heavisideEzeroPos m ξ =
      ((1 : ℂ) ⊗ₜ[ℝ] Ring.inverse ((x₀ • (1 : EuclideanCliffordAlgebra (m + 1)) +
        t • ezeroSignum m ξ) ^ k)) * heavisideEzeroPos m ξ ∧
    ((((x₀ : ℂ) + t * Complex.I) ^ k)⁻¹ ⊗ₜ[ℝ] (1 : EuclideanCliffordAlgebra (m + 1))) *
        heavisideEzeroNeg m ξ =
      ((1 : ℂ) ⊗ₜ[ℝ] Ring.inverse ((x₀ • (1 : EuclideanCliffordAlgebra (m + 1)) +
        t • ezeroSignum m ξ) ^ k)) * heavisideEzeroNeg m ξ :=
  inv_pow_tmul_mul_heavisideEzero hξ x₀ t k

/-- **[BDKD10, (66)], p. 13**, in the CK model (`ē₀` read as the identity, as in (67)–(68)):
`∫_{S^{n−1}} ω (x₀ + ⟨x, ω⟩ω)^{−n} dσ(ω) = 0`. -/
theorem equation_66 {n : ℕ} (p : ℝ × EuclideanPoint n) :
    ∫ η, euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n)
        (spherePoint η) * planeWaveHom η (((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * Complex.I) ^
          (-(n : ℤ)))) ∂sphereMeasure n = 0 :=
  integral_ι_mul_planeWaveHom_eq_zero p

/-- **[BDKD10, (67), (68)], p. 13**: the plane wave formula of the Cauchy kernel,
`E = sgn(x₀)^{m+1}/(σ_m σ_{m+1}) ∫ (x₀ + ⟨x, ω⟩ω)^{−m} dS`. -/
theorem equation_67_68 {n : ℕ} (hn : n ≠ 0) {p : ℝ × EuclideanPoint n} (hp : p.1 ≠ 0) :
    ∫ η, euclideanCliffordCoordinateEquiv n
        (planeWaveHom η (((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * Complex.I) ^ (-(n : ℤ))))
        ∂sphereMeasure n = (SignType.sign p.1 : ℝ) ^ (n + 1) •
      (sphereMeasure n).real univ • euclideanCliffordCoordinateEquiv n (ckCauchyKernel n p) :=
  integral_planeWave_ckCauchyKernel_of_ne_zero hn hp

/-- **[BDKD10, (70)], p. 13**: `𝓕[exp(2πi⟨a, x⟩)] = δ_a`. -/
theorem equation_70 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {a : V} {T : 𝓢'(V, ℂ)}
    (hT : IsFunctionDist T fun x => Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I)) :
    𝓕 T = TemperedDistribution.delta a :=
  fourier_eq_delta_of_isFunctionDist_exp hT

/-- **[BDKD10, (72)], p. 13**: `H[e^{2πi⟨a, x⟩}] = i ē₀ (a/|a|) e^{2πi⟨a, x⟩}`, as distributions. -/
theorem equation_72 {m : ℕ} (hm : 0 < m) (a : EuclideanSpace ℝ (Fin m))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hφc : HasCompactSupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (hφ0 : (0 : EuclideanSpace ℝ (Fin m)) ∉ tsupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))) :
    -∫ x, Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I) *
        temperedConvolve (hilbertFamily m ℓ) φ x =
      ∫ x, Complex.I * (ℓ (vecAt m (‖a‖⁻¹ • a)) : ℂ) *
        Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I) * φ x :=
  integral_planeWave_mul_temperedConvolve_hilbertFamily hm a ℓ hφc hφ0

/-- **[BDKD10, (73), (74)], p. 14**: `H[cos⟨a, x⟩] = −(ē₀α) sin⟨a, x⟩` and
`H[sin⟨a, x⟩] = (ē₀α) cos⟨a, x⟩`, `α = a/|a|`, read as (72). -/
theorem equation_73_74 {m : ℕ} (hm : 0 < m) (a : EuclideanSpace ℝ (Fin m))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hφc : HasCompactSupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (hφ0 : (0 : EuclideanSpace ℝ (Fin m)) ∉ tsupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))) :
    -∫ x, Complex.cos ↑(2 * Real.pi * ⟪a, x⟫_ℝ) * temperedConvolve (hilbertFamily m ℓ) φ x =
        ∫ x, -(ℓ (vecAt m (‖a‖⁻¹ • a)) : ℂ) * Complex.sin ↑(2 * Real.pi * ⟪a, x⟫_ℝ) * φ x ∧
      -∫ x, Complex.sin ↑(2 * Real.pi * ⟪a, x⟫_ℝ) * temperedConvolve (hilbertFamily m ℓ) φ x =
        ∫ x, (ℓ (vecAt m (‖a‖⁻¹ • a)) : ℂ) * Complex.cos ↑(2 * Real.pi * ⟪a, x⟫_ℝ) * φ x :=
  integral_cos_sin_mul_temperedConvolve_hilbertFamily hm a ℓ hφc hφ0

/-- **[BDKD10, §2.5], p. 14**: `(ē₀α)² = −1`, `α = a/|a|`. -/
theorem section_2_5_square {m : ℕ} {a : EuclideanSpace ℝ (Fin m)} (ha : a ≠ 0) :
    ezeroSignum m a * ezeroSignum m a = -1 :=
  ezeroSignum_mul_self ha

/-- **[BDKD10, §2.5 (i)–(iii)], p. 14**: with `θ = ⟨a, x⟩` and `exp(−(ē₀α)θ)` the image of `e^{−iθ}`
under `i ↦ ē₀α`: `cos θ − (ē₀α) sin θ = exp(−(ē₀α)θ)`, `sin θ + (ē₀α) cos θ = (ē₀α) exp(−(ē₀α)θ)`,
`(1 + iē₀α)e^{iθ} = (1 + iē₀α) exp(−(ē₀α)θ)`. -/
theorem section_2_5_signals {m : ℕ} {a : EuclideanSpace ℝ (Fin m)} (ha : a ≠ 0) (θ : ℝ) :
    Real.cos θ • (1 : EuclideanCliffordAlgebra (m + 1)) - Real.sin θ • ezeroSignum m a =
        ezeroSignumLift m ha (Complex.exp (-(θ * Complex.I))) ∧
      Real.sin θ • (1 : EuclideanCliffordAlgebra (m + 1)) + Real.cos θ • ezeroSignum m a =
        ezeroSignum m a * ezeroSignumLift m ha (Complex.exp (-(θ * Complex.I))) ∧
      (1 + Complex.I ⊗ₜ[ℝ] ezeroSignum m a) *
          (Complex.exp (θ * Complex.I) ⊗ₜ[ℝ] (1 : EuclideanCliffordAlgebra (m + 1))) =
        (1 + Complex.I ⊗ₜ[ℝ] ezeroSignum m a) *
          ((1 : ℂ) ⊗ₜ[ℝ] ezeroSignumLift m ha (Complex.exp (-(θ * Complex.I)))) :=
  planeWave_signals ha θ

/-! ### §3.1: the first generalization -/

/-- **[BDKD10, (75)], p. 14**: `T*_{λ,p}`, `λ` regular. -/
theorem equation_75 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l) :
    sphericalTStarCoord m p P k s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        (weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (P k) φ : ℂ) :=
  hP.sphericalTStarCoord_testSchwartz_of_ne hb hφ hcs hm k hs

/-- **[BDKD10, (75)], p. 14**: `T*_{−m−2p−2l,p}`. -/
theorem equation_75_exceptional {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) (l : ℕ) :
    sphericalTStarCoord m p P k (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ l * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l)) : ℝ) : ℂ) *
          ((hessianTrace^[p + l] (fun x => P k x * φ x) 0 : ℝ) : ℂ) :=
  hP.sphericalTStarCoord_testSchwartz_exceptional hb hφ hcs hm k l

/-- **[BDKD10, (76)], p. 14**: `U*_{−m−2p−2l−1,p}`. -/
theorem equation_76_exceptional {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalUStarCoord m p P b ℓ (-(m : ℂ) - 2 * p - 2 * l - 1) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) : ℝ) :
          ℂ) * ((ℓ (∑ i, ∑ k, (-(-1) ^ (p + l) *
            coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
              (euclideanCliffordGenerator i * b k)) : ℝ) : ℂ) :=
  hP.sphericalUStarCoord_testSchwartz_exceptional hφ hcs hb hm ℓ l

/-- **[BDKD10, (77)], p. 14**: `V*_{−m−2p−2l−1,p}`. -/
theorem equation_77_exceptional {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalVStarCoord m p P b ℓ (-(m : ℂ) - 2 * p - 2 * l - 1) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) : ℝ) :
          ℂ) * ((ℓ (∑ i, ∑ k, (-(-1) ^ (p + l) *
            coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
              (b k * euclideanCliffordGenerator i)) : ℝ) : ℂ) :=
  hP.sphericalVStarCoord_testSchwartz_exceptional hφ hcs hb hm ℓ l

/-- **[BDKD10, (78)], p. 15**: `W*_{−m−2p−2l,p}`. -/
theorem equation_78_exceptional {m p : ℕ} (hm : 0 < m)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalWStarCoord m p P ℓ (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 2) * ((p + l + 1).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) :
          ℝ) : ℂ) * (((-1) ^ (p + l + 1) *
            hessianTrace^[p + l + 1] (fun x => weightW P ℓ x * φ x) 0 : ℝ) : ℂ) :=
  hP.sphericalWStarCoord_testSchwartz_exceptional' hφ hcs hm ℓ l

/-- **[BDKD10, (79), (83)], p. 15**: `⟨T_{λ,p}, φ⟩ = a_m⟨Fp r₊^{μ+p_e}, Σ⁽⁰⁾_p[φ]⟩`, `μ = λ + m − 1`,
`p_e = 2⌊p/2⌋`, `Σ⁽⁰⁾_p[φ] = (r^{p−p_e}/a_m) ∫_{S^{m−1}} P_p(ω)φ(rω) dS(ω)`, `P_p = ∑ₖPₖbₖ`, `λ` real. -/
theorem equation_79_83 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (s : ℝ) :
    cliffordSphericalT m p P b s φ = ∑ k, (sphereArea m * finitePartPow (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
      fun r => r ^ (p % 2) / sphereArea m * ∫ u, P k (euclideanSpaceEquiv m u) *
        φ (r • euclideanSpaceEquiv m u) ∂sphereMeasure m) • b k :=
  Finset.sum_congr rfl fun k _ => by
    rw [weightedFinitePart_eq_sphereArea_mul hm (hP.contDiff k).continuous hφ hcs]; rfl

/-- **[BDKD10, (80), (84)], p. 15**: `⟨U_{λ,p}, φ⟩ = a_m⟨Fp r₊^{μ+p_e}, Σ⁽¹⁾_p[φ]⟩`,
`Σ⁽¹⁾_p[φ] = (r^{p−p_e}/a_m) ∫_{S^{m−1}} ωP_p(ω)φ(rω) dS(ω)`. -/
theorem equation_80_84 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (s : ℝ) :
    cliffordSphericalU m p P b s φ = ∑ i, ∑ k, (sphereArea m *
      finitePartPow (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) fun r => r ^ (p % 2) / sphereArea m *
        ∫ u, (euclideanSpaceEquiv m u i * P k (euclideanSpaceEquiv m u)) *
          φ (r • euclideanSpaceEquiv m u) ∂sphereMeasure m) • (euclideanCliffordGenerator i * b k) :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
    rw [weightedFinitePart_eq_sphereArea_mul (w := fun x => x i * P k x) hm
      ((continuous_apply i).mul (hP.contDiff k).continuous) hφ hcs]; rfl

/-- **[BDKD10, (81), (86)], p. 15**: `⟨V_{λ,p}, φ⟩ = a_m⟨Fp r₊^{μ+p_e}, Σ⁽³⁾_p[φ]⟩`,
`Σ⁽³⁾_p[φ] = (r^{p−p_e}/a_m) ∫_{S^{m−1}} P_p(ω)ωφ(rω) dS(ω)`. -/
theorem equation_81_86 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (s : ℝ) :
    cliffordSphericalV m p P b s φ = ∑ i, ∑ k, (sphereArea m *
      finitePartPow (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) fun r => r ^ (p % 2) / sphereArea m *
        ∫ u, (euclideanSpaceEquiv m u i * P k (euclideanSpaceEquiv m u)) *
          φ (r • euclideanSpaceEquiv m u) ∂sphereMeasure m) • (b k * euclideanCliffordGenerator i) :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
    rw [weightedFinitePart_eq_sphereArea_mul (w := fun x => x i * P k x) hm
      ((continuous_apply i).mul (hP.contDiff k).continuous) hφ hcs]; rfl

/-- **[BDKD10, (82), (85)], p. 15**: `⟨W_{λ,p}, φ⟩ = a_m⟨Fp r₊^{μ+p_e}, Σ⁽²⁾_p[φ]⟩`,
`Σ⁽²⁾_p[φ] = (r^{p−p_e}/a_m) ∫_{S^{m−1}} ωP_p(ω)ωφ(rω) dS(ω)`. -/
theorem equation_82_85 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (s : ℝ) :
    cliffordSphericalW m p P b s φ = ∑ i, ∑ k, ∑ j, (sphereArea m *
      finitePartPow (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) fun r => r ^ (p % 2) / sphereArea m *
        ∫ u, (euclideanSpaceEquiv m u i * P k (euclideanSpaceEquiv m u) * euclideanSpaceEquiv m u j) *
          φ (r • euclideanSpaceEquiv m u) ∂sphereMeasure m) •
        (euclideanCliffordGenerator i * b k * euclideanCliffordGenerator j) :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
    rw [weightedFinitePart_eq_sphereArea_mul (w := fun x => x i * P k x * x j) hm
      (((continuous_apply i).mul (hP.contDiff k).continuous).mul (continuous_apply j)) hφ hcs]; rfl

/-- **[BDKD10, (88)], p. 16**: `T_{−m−p,p} = Pv P_p(ω)/r^m`. -/
theorem equation_88 {m p : ℕ} (hp : 1 ≤ p) (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ (∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicT m p P (-(m : ℝ) - p) φ))) :=
  hP.tendsto_dual_sphericalMonogenicT_principalValue hp hm hφ hcs ℓ

/-- **[BDKD10, (88)], p. 16**: `Pv S_{p+1}(ω)/r^m = −(U_{−m−p,p} + V_{−m−p,p})/(2(p + 1))`. -/
theorem equation_88_S {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ∞ S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    ∃ c : ℝ, Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) * (S ((euclideanNorm y)⁻¹ • y) * φ y)) (𝓝[>] 0) (𝓝 c) ∧
      sphericalMonogenicU m p P (-(m : ℝ) - p) φ + sphericalMonogenicV m p P (-(m : ℝ) - p) φ =
        (-2 * ((p : ℝ) + 1) * c) • (1 : EuclideanCliffordAlgebra m) :=
  hP.exists_tendsto_scalar_principalValue_U_add_V hm hpm hS hSs hSh hφ hcs

/-- **[BDKD10, (89)], p. 16**: the cancellation condition. -/
theorem equation_89 {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) :
    (1 ≤ p → ∑ k, (∫ u, P k (euclideanSpaceEquiv m u) ∂sphereMeasure m) •
        euclideanCliffordGenerator k = 0) ∧
      (1 < p + m → ∑ i, ∑ k, (∫ u, (euclideanSpaceEquiv m u) i * P k (euclideanSpaceEquiv m u)
        ∂sphereMeasure m) • (euclideanCliffordGenerator i * euclideanCliffordGenerator k) = 0) ∧
      (1 < p + m → ∑ i, ∑ k, (∫ u, (euclideanSpaceEquiv m u) i * P k (euclideanSpaceEquiv m u)
        ∂sphereMeasure m) • (euclideanCliffordGenerator k * euclideanCliffordGenerator i) = 0) ∧
      (1 ≤ p → ∑ i, ∑ k, ∑ j, (∫ u, (euclideanSpaceEquiv m u) i * P k (euclideanSpaceEquiv m u) *
        (euclideanSpaceEquiv m u) j ∂sphereMeasure m) •
          (euclideanCliffordGenerator i * euclideanCliffordGenerator k *
            euclideanCliffordGenerator j) = 0) :=
  sum_integral_sphere_sphericalMonogenicKernels hP

/-- **[BDKD10, (90)], p. 17**: `𝓕[T_{−m−p}]`. -/
theorem equation_90 {m p : ℕ} (hm : 0 < m) (hp : 1 ≤ p)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ (∑ k, P k x • euclideanCliffordGenerator k)) fun x =>
      (-Complex.I) ^ p * ((π ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
        Real.Gamma (((m : ℝ) + p) / 2) : ℝ) : ℂ) * ℓ (∑ k, P k x • euclideanCliffordGenerator k) :=
  hP.hasPrincipalValueFourier_T hm hp ℓ

/-- **[BDKD10, (91)], p. 17**: `𝓕[U_{−m−p}]`. -/
theorem equation_91 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        ∑ k, P k x • euclideanCliffordGenerator k)) fun x =>
      (-Complex.I) ^ (p + 1) * ((π ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
        Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
        ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) x * ∑ k, P k x • euclideanCliffordGenerator k) :=
  hP.hasPrincipalValueFourier_U hm ℓ

/-- **[BDKD10, (92)], p. 17**: `𝓕[V_{−m−p}]`. -/
theorem equation_92 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ ((∑ k, P k x • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x)) fun x =>
      (-Complex.I) ^ (p + 1) * ((π ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
        Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
        ℓ ((∑ k, P k x • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  hP.hasPrincipalValueFourier_V hm ℓ

/-- **[BDKD10, (93)], p. 17**: `𝓕[W_{−m−p}]`. -/
theorem equation_93 {m p : ℕ} (hm : 0 < m) (hp : 1 ≤ p)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    HasPrincipalValueFourier m (fun x => ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        (∑ k, P k x • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x))
      fun x => (-Complex.I) ^ p * ((π ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
        (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          (∑ k, P k x • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) +
          ((m : ℝ) - 2) • ∑ k, P k x • euclideanCliffordGenerator k) :=
  hP.hasPrincipalValueFourier_W hm hp ℓ

/-- **[BDKD10, (90), (94)], p. 17**: `T_{−m−p,p} ∗ f`, read through `ℓ`, is the Fourier multiplier with
the symbol (90) on `L₂(ℝᵐ)`: bounded, translation and dilation invariant (P(1)–P(3)). -/
theorem equation_94_T {m p : ℕ} (hm : 0 < m) (hp : 1 ≤ p) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ∃ K : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ),
      (∀ (φ : EuclideanPoint m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ),
        Tendsto (fun ε : ℝ => ((∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
            euclideanNorm y ^ (-(m : ℝ)) * (ℓ (∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) * φ y) :
              ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (K (testSchwartz hφ hcs)))) ∧
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ), (fourierMultiplierL2 (fun ξ => horvathConst m p *
        ℓ (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k)) (f.toLp 2) : EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume]
          temperedConvolve K f) ∧
      (∃ C, ∀ g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))), ‖fourierMultiplierL2 (fun ξ => horvathConst m p *
        ℓ (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k)) g‖ ≤ C * ‖g‖) ∧
      (∀ (a : EuclideanSpace ℝ (Fin m)) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))), fourierMultiplierL2 (fun ξ => horvathConst m p *
        ℓ (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k)) (translateL2 a g) =
        translateL2 a (fourierMultiplierL2 (fun ξ => horvathConst m p *
        ℓ (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k)) g)) ∧
      ∀ {a : ℝ} (ha : 0 < a) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))), fourierMultiplierL2 (fun ξ => horvathConst m p *
        ℓ (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k)) (dilationL2 (EuclideanSpace ℝ (Fin m)) ℂ ha g) =
        dilationL2 (EuclideanSpace ℝ (Fin m)) ℂ ha (fourierMultiplierL2 (fun ξ => horvathConst m p *
        ℓ (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k)) g) :=
  hP.l2_T hm hp ℓ

/-- **[BDKD10, (91), (94)], p. 17**: `U_{−m−p,p} ∗ f`, read through `ℓ`, is the Fourier multiplier with
the symbol (91) on `L₂(ℝᵐ)`: bounded, translation and dilation invariant (P(1)–P(3)). -/
theorem equation_94_U {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ∃ K : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ),
      (∀ (φ : EuclideanPoint m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ),
        Tendsto (fun ε : ℝ => ((∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
            euclideanNorm y ^ (-(m : ℝ)) * (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y) *
              ∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) * φ y) : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 (K (testSchwartz hφ hcs)))) ∧
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ), (fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) * ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k))
          (f.toLp 2) : EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume] temperedConvolve K f) ∧
      (∃ C, ∀ g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))), ‖fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) * ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k))
          g‖ ≤ C * ‖g‖) ∧
      (∀ (a : EuclideanSpace ℝ (Fin m)) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))), fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) * ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k))
          (translateL2 a g) =
        translateL2 a (fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) * ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k))
          g)) ∧
      ∀ {a : ℝ} (ha : 0 < a) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))), fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) * ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k))
          (dilationL2 (EuclideanSpace ℝ (Fin m)) ℂ ha g) =
        dilationL2 (EuclideanSpace ℝ (Fin m)) ℂ ha (fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) * ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k))
          g) :=
  hP.l2_U hm ℓ

/-- **[BDKD10, (92), (94)], p. 17**: `V_{−m−p,p} ∗ f`, read through `ℓ`, is the Fourier multiplier with
the symbol (92) on `L₂(ℝᵐ)`: bounded, translation and dilation invariant (P(1)–P(3)). -/
theorem equation_94_V {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ∃ K : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ),
      (∀ (φ : EuclideanPoint m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ),
        Tendsto (fun ε : ℝ => ((∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
            euclideanNorm y ^ (-(m : ℝ)) * (ℓ ((∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) *
              CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y)) * φ y) : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 (K (testSchwartz hφ hcs)))) ∧
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ), (fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ ((∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))))
          (f.toLp 2) : EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume] temperedConvolve K f) ∧
      (∃ C, ∀ g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))), ‖fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ ((∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))))
          g‖ ≤ C * ‖g‖) ∧
      (∀ (a : EuclideanSpace ℝ (Fin m)) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))), fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ ((∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))))
          (translateL2 a g) =
        translateL2 a (fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ ((∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))))
          g)) ∧
      ∀ {a : ℝ} (ha : 0 < a) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))), fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ ((∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))))
          (dilationL2 (EuclideanSpace ℝ (Fin m)) ℂ ha g) =
        dilationL2 (EuclideanSpace ℝ (Fin m)) ℂ ha (fourierMultiplierL2 (fun ξ => horvathConst m (p + 1) *
        ℓ ((∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))))
          g) :=
  hP.l2_V hm ℓ

/-- **[BDKD10, (93), (94)], p. 17**: `W_{−m−p,p} ∗ f`, read through `ℓ`, is the Fourier multiplier with
the symbol (93) on `L₂(ℝᵐ)`: bounded, translation and dilation invariant (P(1)–P(3)). -/
theorem equation_94_W {m p : ℕ} (hm : 0 < m) (hp : 1 ≤ p) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ∃ K : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ),
      (∀ (φ : EuclideanPoint m → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ),
        Tendsto (fun ε : ℝ => ((∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
            euclideanNorm y ^ (-(m : ℝ)) * (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y) *
              (∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y)) * φ y) :
                ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (K (testSchwartz hφ hcs)))) ∧
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ), (fourierMultiplierL2 (fun ξ => (-Complex.I) ^ p *
        ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) *
          (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) +
          ((m : ℝ) - 2) • ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k)) (f.toLp 2) : EuclideanSpace ℝ (Fin m) → ℂ)
          =ᵐ[volume] temperedConvolve K f) ∧
      (∃ C, ∀ g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))), ‖fourierMultiplierL2 (fun ξ => (-Complex.I) ^ p *
        ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) *
          (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) +
          ((m : ℝ) - 2) • ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k)) g‖ ≤ C * ‖g‖) ∧
      (∀ (a : EuclideanSpace ℝ (Fin m)) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))), fourierMultiplierL2 (fun ξ => (-Complex.I) ^ p *
        ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) *
          (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) +
          ((m : ℝ) - 2) • ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k)) (translateL2 a g) =
        translateL2 a (fourierMultiplierL2 (fun ξ => (-Complex.I) ^ p *
        ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) *
          (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) +
          ((m : ℝ) - 2) • ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k)) g)) ∧
      ∀ {a : ℝ} (ha : 0 < a) (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))), fourierMultiplierL2 (fun ξ => (-Complex.I) ^ p *
        ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) *
          (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) +
          ((m : ℝ) - 2) • ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k)) (dilationL2 (EuclideanSpace ℝ (Fin m)) ℂ ha g) =
        dilationL2 (EuclideanSpace ℝ (Fin m)) ℂ ha (fourierMultiplierL2 (fun ξ => (-Complex.I) ^ p *
        ((Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ℓ ((-(p : ℝ)) • (CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) *
          (∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ))) +
          ((m : ℝ) - 2) • ∑ k, P k (euclideanSpaceEquiv m (‖ξ‖⁻¹ • ξ)) • euclideanCliffordGenerator k)) g) :=
  hP.l2_W hm hp ℓ

/-- **[BDKD10, (95)], p. 17**: `T_{−m−p,p} ∗ T_{−m−p,p}`. -/
theorem equation_95 {m p : ℕ} (hm : 0 < m) (hp : 1 ≤ p) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) :
    IsCliffordConvolution m
      (fun ℓ => (Complex.Gamma ((p : ℂ) / 2) / (Real.pi : ℂ) ^ ((p : ℂ) / 2)) •
        sphericalTStarDual m p P b ℓ (-m - p))
      (fun ℓ => (Complex.Gamma ((p : ℂ) / 2) / (Real.pi : ℂ) ^ ((p : ℂ) / 2)) •
        sphericalTStarDual m p P b ℓ (-m - p))
      (fun ℓ => ((-1) ^ p / 2 ^ p * (Real.pi : ℂ) ^ ((m : ℂ) / 2) * Complex.Gamma ((m : ℂ) / 2) /
          Complex.Gamma p * (Complex.Gamma ((p : ℂ) / 2) / Complex.Gamma (((m : ℂ) + p) / 2)) ^ 2) •
        polyDerivRight m P b p (fun ℓ => (Complex.Gamma p / (Real.pi : ℂ) ^ p) •
          sphericalTStarDual m p P b ℓ (-m)) ℓ) :=
  hP.isCliffordConvolution_hilbertT hb hm hp

/-- **[BDKD10, §3.1], p. 17**: the operator coincides with its adjoint, up to a minus sign for even `p`. -/
theorem section_3_1_adjoint {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) :
    (∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m),
      IsFunctionDist (𝓕 (sphericalTStarDual m p P euclideanCliffordGenerator ℓ (-m - p)))
        (fun ξ => ((-Complex.I) ^ p * radialNormalizer (EuclideanSpace ℝ (Fin m)) p) *
          ((‖ξ‖ : ℂ) ^ (-(p : ℂ)) * (ℓ (polyAt m P euclideanCliffordGenerator ξ) : ℂ)))) ∧
    ∀ (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (ξ : EuclideanSpace ℝ (Fin m)),
      starRingEnd ℂ (((-Complex.I) ^ p * radialNormalizer (EuclideanSpace ℝ (Fin m)) p) *
          ((‖ξ‖ : ℂ) ^ (-(p : ℂ)) *
            ((ℓ ∘ₗ cliffordConj) (polyAt m P euclideanCliffordGenerator ξ) : ℂ))) =
        (-1) ^ (p + 1) * (((-Complex.I) ^ p * radialNormalizer (EuclideanSpace ℝ (Fin m)) p) *
          ((‖ξ‖ : ℂ) ^ (-(p : ℂ)) * (ℓ (polyAt m P euclideanCliffordGenerator ξ) : ℂ))) :=
  hP.isFunctionDist_fourier_tStar_adjoint hm

/-- **[BDKD10, §3.1], p. 17**, as printed: "`T_{−m−p,p} ∗ f` does not satisfy an analogue of P(4)" fails:
at `m = 2`, `p = 1` a multiple of `T_{−3,1}` convolves with itself to `δ`. -/
theorem section_3_1_property_4_printed :
    ¬ ∀ (m p : ℕ) (P : Fin m → EuclideanPoint m → ℝ), IsVectorMonogenicHomogeneous p P → 0 < m →
      1 ≤ p → ¬ ∃ c : ℂ, c ≠ 0 ∧
        IsCliffordConvolution m
          (fun ℓ => c • sphericalTStarDual m p P euclideanCliffordGenerator ℓ (-m - p))
          (fun ℓ => c • sphericalTStarDual m p P euclideanCliffordGenerator ℓ (-m - p))
          (deltaFamily m) :=
  fun h => not_forall_not_isCliffordConvolution_tStar_printed fun p P hP hp =>
    h 2 p P hP two_pos hp

/-- **[BDKD10, §3.1], p. 17**: "neither does it commute with the Dirac operator": the symbol `P_p(ω)` of
`T_{−m−p,p}` (90) does not commute with the symbol `ω` of `∂`, for `P_p ≠ 0`, `p + m ≥ 2`. -/
theorem section_3_1_dirac {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (hpm : 2 ≤ p + m) (hne : ∃ k x, P k x ≠ 0) :
    ∃ x : EuclideanPoint m, (∑ k, P k x • euclideanCliffordGenerator k) *
      CliffordAlgebra.ι (euclideanQuadraticForm m) x ≠
        CliffordAlgebra.ι (euclideanQuadraticForm m) x * ∑ k, P k x • euclideanCliffordGenerator k :=
  hP.exists_mul_ι_ne hpm hne

/-- **[BDKD10, §3.1], p. 17**, as printed: "it will not be unitary" fails (as the claimed failure of
P(4)): at `m = 2`, `p = 1`, `P = x₂e₁ + x₁e₂` the symbol `σ = c i^{−1}π Γ(1/2)/Γ(3/2) P(ω)` of
`cT_{−3,1} ∗`, `c ≠ 0` suitable, has `σ^†σ = 1` on the sphere. -/
theorem section_3_1_unitary_printed :
    ¬ ∀ (m p : ℕ) (P : Fin m → EuclideanPoint m → ℝ), IsVectorMonogenicHomogeneous p P → 0 < m →
      1 ≤ p → ¬ ∃ c : ℂ, c ≠ 0 ∧ ∀ x : EuclideanPoint m, euclideanNorm x = 1 →
        ‖c * horvathConst m p‖ ^ 2 • (cliffordConj (∑ k, P k x • euclideanCliffordGenerator k) *
          ∑ k, P k x • euclideanCliffordGenerator k) = 1 :=
  not_forall_not_unitary_hilbertT_printed

/-! ### §3.2: the second generalization -/

/-- **[BDKD10, Proposition 3 (ii)], p. 18**: `D_x E_p = P_p(∂)δ`. -/
theorem proposition_3_ii {m p : ℕ} {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint (m + 1) → ℝ} {b : ι → EuclideanCliffordAlgebra (m + 1)}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (h0 : ∀ k x, coordDeriv 0 (P k) x = 0) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1))) :
    cliffordDiracLeft (generalizedCauchyFamily m p P b)
        (ℓ ∘ₗ LinearMap.mulLeft ℝ (-euclideanCliffordGenerator 0)) =
      polyDerivLeft (m + 1) P b p (deltaFamily (m + 1)) ℓ :=
  hP.cauchyRiemann_generalizedCauchyFamily hb h0 ℓ

/-- **[BDKD10, §3.2], p. 18**: `E_0` with `P_0 = 1` is the Cauchy kernel. -/
theorem section_3_2_cauchy {m : ℕ} (z : ℝ × EuclideanSpace ℝ (Fin m)) :
    ckGeneralizedCauchyKernel m 0 onePoly oneCoeff z =
      cauchyKernelE m (z.1, euclideanSpaceEquiv m z.2) :=
  ckGeneralizedCauchyKernel_zero z

/-- **[BDKD10, Proposition 3 (i)], p. 18**, the limit: `lim_{|x|→∞} E_p(x) = 0`, every `p`, in the CK
model, read through `ℓ`, `m ≥ 1`. -/
theorem proposition_3_i {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun z : ℝ × EuclideanSpace ℝ (Fin m) => ℓ (ckGeneralizedCauchyKernel m p P b z))
      (cocompact _) (𝓝 0) :=
  hP.tendsto_ckGeneralizedCauchyKernel_cocompact hm ℓ

/-- **[BDKD10, Proposition 3 (i)], p. 18**, as printed: `E_p ∈ L₁^{loc}` fails for `p ≥ 1`. -/
theorem proposition_3_i_printed :
    ¬ ∀ (m p : ℕ) (ι : Type) [Fintype ι] (P : ι → EuclideanPoint (m + 1) → ℝ)
      (b : ι → EuclideanCliffordAlgebra (m + 1)), IsCliffordMonogenicHomogeneous p P b →
      LinearIndependent ℝ b → (∀ k x, coordDeriv 0 (P k) x = 0) →
      ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra (m + 1)),
        LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) => 1 / cauchyConst (m + 1) p *
          (‖x‖ ^ (-((m + 1 + 2 * p : ℕ) : ℝ)) *
            ℓ (-vecAt (m + 1) x * euclideanCliffordGenerator 0 * polyAt (m + 1) P b x))) volume :=
  fun h => not_forall_locallyIntegrable_generalizedCauchyKernel_printed fun p ι _ P b =>
    h 2 p ι P b

/-- **[BDKD10, Lemma 3, (98)], p. 18**, as printed: the limit of `x₀/|x₀ + x|^{m+1+2p}` does not exist
for `p ≥ 1`. -/
theorem lemma_3_printed :
    ¬ ∀ m p : ℕ, 0 < m → ∀ φ : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∃ L : ℝ, Tendsto (fun x₀ : ℝ => ∫ x, x₀ * (x₀ ^ 2 + ‖x‖ ^ 2) ^
        (-((finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) + 1 + 2 * p) / 2) * φ x) (𝓝[>] 0) (𝓝 L) :=
  not_forall_exists_tendsto_poissonPower_printed

/-- **[BDKD10, Lemma 3], p. 18**, corrected: `lim x₀P_p(x)/|x₀ + x|^{m+1+2p} = ±½a_{m+1,p}P_p(∂)δ`. -/
theorem lemma_3 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun x₀ : ℝ => ∫ x, (ℓ (((cauchyConst (m + 1) p)⁻¹ *
        (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(((m : ℝ) + 1) / 2 + p)) * x₀) • polyAt m P b x) : ℂ) * φ x)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * polyDerivLeft m P b p (deltaFamily m) ℓ φ)) ∧
    Tendsto (fun x₀ : ℝ => ∫ x, (ℓ (((cauchyConst (m + 1) p)⁻¹ *
        (x₀ ^ 2 + ‖x‖ ^ 2) ^ (-(((m : ℝ) + 1) / 2 + p)) * x₀) • polyAt m P b x) : ℂ) * φ x)
      (𝓝[<] 0) (𝓝 (-((1 / 2 : ℂ) * polyDerivLeft m P b p (deltaFamily m) ℓ φ))) :=
  hP.tendsto_poissonPart hb hm ℓ φ

/-- **[BDKD10, Proposition 4, (99)–(101)], pp. 18–19**: `E_p(0±) = ±½P_p(∂)δ + ½𝓚_p`. -/
theorem proposition_4 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun x₀ : ℝ => ∫ x, (ℓ (ckGeneralizedCauchyKernel m p P b (x₀, x)) : ℂ) * φ x)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * polyDerivLeft m P b p (deltaFamily m) ℓ φ +
        (1 / 2 : ℂ) * hilbertPFamily m p P b ℓ φ)) ∧
    Tendsto (fun x₀ : ℝ => ∫ x, (ℓ (ckGeneralizedCauchyKernel m p P b (x₀, x)) : ℂ) * φ x)
      (𝓝[<] 0) (𝓝 (-((1 / 2 : ℂ) * polyDerivLeft m P b p (deltaFamily m) ℓ φ) +
        (1 / 2 : ℂ) * hilbertPFamily m p P b ℓ φ)) :=
  hP.tendsto_ckGeneralizedCauchyKernel hb hm ℓ φ

/-- **[BDKD10, (103)], p. 19**: `𝓕[𝓚_p]`. -/
theorem equation_103 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    𝓕 (hilbertPFamily m p P b ℓ) =
      (-(2 / (cauchyConst (m + 1) p : ℂ)) * (-Complex.I) ^ (p + 1)) •
        sphericalUStarCoord m p P b ℓ 0 :=
  hP.fourier_hilbertPFamily hb hm ℓ

/-- **[BDKD10, Proposition 5], p. 19**: `C_p` maps `W₂ⁿ` into the Hardy space, `n ≥ p`. -/
theorem proposition_5 {m p n : ℕ} (hm : 0 < m) (hpn : p ≤ n) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {u : Finset (Fin m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)} (hu : IsCoordSobolev m n u) :
    ∃ W : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ),
      IsCliffordConvolution m (hilbertPFamily m p P b) (cliffordOfCoords m u) W ∧
      IsCliffordHardyBoundary m fun ℓ =>
        (1 / 2 : ℂ) • polyDerivLeft m P b p (cliffordOfCoords m u) ℓ + (1 / 2 : ℂ) • W ℓ :=
  hP.hilbertPFamily_conv_mem_hardy hb hm (by exact_mod_cast hpn) hu

/-- **[BDKD10, Corollary 1], p. 19**: `H_p : W₂ⁿ → W₂^{n−p}` is bounded, `n ≥ p`. -/
theorem corollary_1 {m p n : ℕ} (hm : 0 < m) (hpn : p ≤ n) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ∃ C, 0 ≤ C ∧ ∀ (u : Finset (Fin m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
      (û : Finset (Fin m) → EuclideanSpace ℝ (Fin m) → ℂ),
      (∀ J, IsFunctionDist (𝓕 (u J)) (û J)) →
      (∀ J, MemLp (fun ξ => (sobolevWeight n ξ : ℂ) * û J ξ) 2) →
      ∃ W : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ),
        IsCliffordConvolution m (hilbertPFamily m p P b) (cliffordOfCoords m u) W ∧
        (∀ ℓ', TemperedDistribution.MemSobolev ((n : ℝ) - p) 2 (W ℓ')) ∧
        ∃ ŵ : EuclideanSpace ℝ (Fin m) → ℂ, IsFunctionDist (𝓕 (W ℓ)) ŵ ∧
          eLpNorm (fun ξ => (sobolevWeight ((n : ℝ) - p) ξ : ℂ) * ŵ ξ) 2 ≤
            ENNReal.ofReal C * ∑ J, eLpNorm (fun ξ => (sobolevWeight n ξ : ℂ) * û J ξ) 2 :=
  hP.hilbertPFamily_conv_sobolev_bound hb hm (by exact_mod_cast hpn) ℓ

/-- **[BDKD10, §3.2], p. 20**: `𝓚_p` is homogeneous of degree `−m − p`: `⟨𝓚_p, φ(a ·)⟩ = a^p⟨𝓚_p, φ⟩`,
`a > 0`, read through `ℓ` (so `𝓗_p` is not dilation invariant). -/
theorem section_3_2_homogeneous {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {a : ℝ} (ha : 0 < a)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    hilbertPFamily m p P b ℓ (schwartzDilation _ ℂ a ha.ne' φ) = (a : ℂ) ^ p * hilbertPFamily m p P b ℓ φ :=
  hP.hilbertPFamily_schwartzDilation hb hm ℓ ha φ

/-! ### §4: the anisotropic Hilbert transform -/

section anisotropic

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (m + 1)

/-- **[BDKD10, (104)], p. 20**: `eˡ = ∑ gˡᵏ eₖ`. -/
theorem equation_104 {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (k : Fin n) : metricDualBasis Gt k = ∑ l, Gt⁻¹ k l • metricBasis Gt l :=
  metricDualBasis_eq_sum hG k

/-- **[BDKD10, (104)], p. 20**: `eₖ = ∑ gₖₗ eˡ`. -/
theorem equation_104_covariant {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (l : Fin n) : metricBasis Gt l = ∑ k, Gt l k • metricDualBasis Gt k :=
  metricBasis_eq_sum hG l

/-- **[BDKD10, (105)], p. 20**: the bilinear form `⟨x, y⟩_G̃`. -/
theorem equation_105 {n : ℕ} {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (x y : Fin n → ℝ) :
    metricVector Gt x * metricVector Gt y + metricVector Gt y * metricVector Gt x =
      algebraMap ℝ _ (-2 * metricInner Gt x y) :=
  metricVector_mul_add hG x y

/-- **[BDKD10, (107)], p. 20**, corrected: `D_G̃ = ē₀e⁰∂_{x⁰} + ē₀∂_G`. -/
theorem equation_107 {m : ℕ} (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) (x : EuclideanPoint (m + 1)) :
    metricCauchyRiemann Gt f x =
      cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0 * smoothPartial 0 f x +
        cliffordConj (metricBasis Gt 0) * metricSpatialDirac Gt f x :=
  metricCauchyRiemann_eq Gt f x

/-- **[BDKD10, (107)], p. 20**, as printed: `D_G̃ = ∂_{x⁰} + ē₀∂_G` fails. -/
theorem equation_107_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ f : EuclideanPoint (m + 1 + 1) → EuclideanCliffordAlgebra (m + 1 + 1),
        ContDiff ℝ ∞ (fun y => euclideanCliffordCoordinateEquiv (m + 1 + 1) (f y)) →
        ∀ x, metricCauchyRiemann Gt f x =
          smoothPartial 0 f x + cliffordConj (metricBasis Gt 0) * metricSpatialDirac Gt f x :=
  not_forall_metricCauchyRiemann_eq_printed

/-- **[BDKD10, (108)], p. 20**: `D_G̃ E_G̃ = ē₀e⁰δ/√det G̃`. -/
theorem equation_108 {m : ℕ} {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (φ : 𝓓(euclideanOpens (m + 1), ℝ)) :
    metricDistributionalCauchyRiemann Gt (cliffordOfFun (metricCauchyKernel Gt)) φ =
      ((√Gt.det)⁻¹ * φ 0) • euclideanCliffordCoordinateEquiv (m + 1)
        (cliffordConj (metricBasis Gt 0) * metricDualBasis Gt 0) :=
  metricDistributionalCauchyRiemann_cliffordOfFun_metricCauchyKernel hG φ

/-- **[BDKD10, (108)], p. 20**, as printed: "`E_G̃` is the fundamental solution of `D_G̃`",
`D_G̃E_G̃ = δ`, fails at `G̃ = 4·𝟏`, where `D_G̃E_G̃ = δ/2^{m+1}` (`equation_108`). -/
theorem equation_108_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, Gt.PosDef → ∀ φ : 𝓓(euclideanOpens (m + 1), ℝ),
      metricDistributionalCauchyRiemann Gt (cliffordOfFun (metricCauchyKernel Gt)) φ = φ 0 • 𝔈 1 :=
  not_forall_metricCauchyRiemann_metricCauchyKernel_eq_delta_printed

/-- **[BDKD10, (109)], p. 20**: `𝒞_G̃[f]` is monogenic off `ℝᵐ`. -/
theorem equation_109 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (hf : Continuous fun y => 𝔈 (f y))
    (hfc : HasCompactSupport fun y => 𝔈 (f y)) :
    MetricMonogenicOn Gt (metricCauchyIntegral Gt f) (offHyperplane m) :=
  metricMonogenicOn_metricCauchyIntegral hG hf hfc

/-- **[BDKD10, (110), (112)], pp. 20–21**: the anisotropic Plemelj–Sokhotski formulae. -/
theorem equation_110_112 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (hf : ContDiff ℝ 1 fun y => 𝔈 (f y))
    (hfc : HasCompactSupport fun y => 𝔈 (f y)) (x : EuclideanPoint m) :
    Tendsto (fun t => 𝔈 (metricCauchyIntegral Gt f (Fin.cons t x))) (𝓝[>] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ • ((1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • metricHilbertTransform Gt f x)))) ∧
      Tendsto (fun t => 𝔈 (metricCauchyIntegral Gt f (Fin.cons t x))) (𝓝[<] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ •
          (-((1 / 2 : ℝ) • f x) + (1 / 2 : ℝ) • metricHilbertTransform Gt f x)))) :=
  tendsto_metricCauchyIntegral hG hf hfc x

/-- **[BDKD10, (111)], p. 21**: the kernel `H_ani`. -/
theorem equation_111 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Tendsto (fun ε => ∫ z in metricOuter Gt ε, φ z • 𝔈 (metricHilbertKernel Gt z)) (𝓝[>] 0)
        (𝓝 (𝔈 (metricHilbertPairing Gt φ))) ∧
      𝔈 (metricHilbertPairing Gt φ) = ∑ k : Fin m, (√Gt.det * -(2 / sphereArea (m + 1)) *
        metricConjPoissonLimit (spatialBlock Gt) k φ) • 𝔈 (metricBasis Gt k.succ) :=
  tendsto_metricHilbertPairing hG hφ hc

/-- **[BDKD10, (115)], p. 21**: `𝓕_G[f](x) = 𝓕[f](Gx)`. -/
theorem equation_115 {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.IsHermitian)
    (f : EuclideanPoint m → ℂ) (x : EuclideanPoint m) :
    metricFourier G f x = euclidFourier f (G *ᵥ x) :=
  metricFourier_eq hG f x

/-- **[BDKD10, §4.2, (P1)], p. 21**: translation invariance. -/
theorem property_P1 (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)) (s x : EuclideanPoint m) :
    metricHilbertTransform Gt (fun y => f (y - s)) x = metricHilbertTransform Gt f (x - s) :=
  metricHilbertTransform_comp_sub Gt f s x

/-- **[BDKD10, §4.2, (P2)], p. 21**: dilation invariance. -/
theorem property_P2 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (hf : ContDiff ℝ 1 fun y => 𝔈 (f y))
    (hfc : HasCompactSupport fun y => 𝔈 (f y)) {a : ℝ} (ha : 0 < a) (x : EuclideanPoint m) :
    metricHilbertTransform Gt (fun y => f (a • y)) x = metricHilbertTransform Gt f (a • x) :=
  metricHilbertTransform_comp_smul hG hf hfc ha x

/-- **[BDKD10, §4.2, (P3)], p. 21**: boundedness on `L₂`: the bounded operator `metricHilbertL2` on
`L₂` agrees on test functions with the principal value `𝓗_G[f]`, `m ≥ 1`. -/
theorem property_P3 (hm : 0 < m) {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) :
    (∀ F : CliffordFrameL2 m, ‖metricHilbertL2 Gt F‖ ≤ ‖metricHilbertL2 Gt‖ * ‖F‖) ∧
    ∀ {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
      (hf : ContDiff ℝ ∞ fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y))
      (A : Finset (Fin (m + 1))),
      ((metricHilbertL2 Gt (cliffordTestL2 hf hfc)).ofLp A : EuclideanSpace ℝ (Fin m) → ℂ)
        =ᵐ[volume] fun y => ((𝔈 (metricHilbertTransform Gt f (euclideanSpaceEquiv m y)) A : ℝ) : ℂ) :=
  ⟨norm_metricHilbertL2_le Gt, fun hf hfc A => metricHilbertL2_cliffordTestL2 hm hG hf hfc A⟩

/-- **[BDKD10, (116)], p. 21**, read with `|x|_G`: the Fourier symbol `√(det G̃/det G) i x/|x|_G`. -/
theorem equation_116 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (x : EuclideanPoint m) :
    metricHilbertSymbol Gt (WithLp.toLp 2 (spatialBlock Gt *ᵥ x)) =
      (√(Gt.det / (spatialBlock Gt).det) / √(metricSq (spatialBlock Gt) x)) •
        (Complex.I ⊗ₜ[ℝ] metricVector Gt (Fin.cons 0 x)) :=
  metricHilbertSymbol_eq hG x

/-- **[BDKD10, (116)], p. 21**, as printed: the symbol `√(det G̃/det G) i x/⟨x, x⟩_G` fails at
`G̃ = 𝟏`, `x = 2e₁` (it is unbounded, against (P3)). -/
theorem equation_116_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef → ∀ x : EuclideanPoint (m + 1),
      metricHilbertSymbol Gt (WithLp.toLp 2 (spatialBlock Gt *ᵥ x)) =
        (√(Gt.det / (spatialBlock Gt).det) / metricSq (spatialBlock Gt) x) •
          (Complex.I ⊗ₜ[ℝ] metricVector Gt (Fin.cons 0 x)) :=
  not_forall_metricHilbertSymbol_eq_printed

/-- **[BDKD10, §4.2, (P4), (117)], p. 21**: `𝓗_ani² = g⁰⁰(det G̃/det G)`. -/
theorem property_P4 (hm : 0 < m) {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (F : CliffordFrameL2 m) :
    metricHilbertL2 Gt (metricHilbertL2 Gt F) =
      ((Gt⁻¹ 0 0 * (Gt.det / (spatialBlock Gt).det) : ℝ) : ℂ) • F :=
  metricHilbertL2_sq hm hG F

/-- **[BDKD10, §4.2, (P4)], p. 21**: `g⁰⁰ det G̃/det G = 1`, so `𝓗_ani² = 1`. -/
theorem property_P4_constant {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) :
    Gt⁻¹ 0 0 * (Gt.det / (spatialBlock Gt).det) = 1 :=
  inv_zero_zero_mul_det_div hG

/-- **[BDKD10, (117)], p. 21**, as printed: `𝓗_ani² = (det G̃/det G) 𝟏` fails at `G̃ = 4·𝟏`,
where `det G̃/det G = 4` and `𝓗_ani² = g⁰⁰(det G̃/det G) 𝟏 = 𝟏`. -/
theorem equation_117_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef → ∀ F : CliffordFrameL2 (m + 1),
      metricHilbertL2 Gt (metricHilbertL2 Gt F) = ((Gt.det / (spatialBlock Gt).det : ℝ) : ℂ) • F :=
  not_forall_metricHilbertL2_sq_printed

/-- **[BDKD10, §4.2, (P5)], p. 22**: `𝓗_ani` is self-adjoint. -/
theorem property_P5 (hm : 0 < m) {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (F F' : CliffordFrameL2 m) : ⟪metricHilbertL2 Gt F, F'⟫ = ⟪F, metricHilbertL2 Gt F'⟫ :=
  inner_metricHilbertL2 hm hG F F'

/-- **[BDKD10, §4.2, (P6)], p. 22**: the boundary values of `𝒞_G̃`. -/
theorem property_P6 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)} (hf : ContDiff ℝ 1 fun y => 𝔈 (f y))
    (hfc : HasCompactSupport fun y => 𝔈 (f y)) (x : EuclideanPoint m) :
    Tendsto (fun t => 𝔈 (metricCauchyIntegral Gt f (Fin.cons t x))) (𝓝[>] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ • ((1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • metricHilbertTransform Gt f x)))) ∧
      Tendsto (fun t => 𝔈 (metricCauchyIntegral Gt f (Fin.cons t x))) (𝓝[<] 0)
        (𝓝 (𝔈 ((√Gt.det)⁻¹ •
          (-((1 / 2 : ℝ) • f x) + (1 / 2 : ℝ) • metricHilbertTransform Gt f x)))) :=
  tendsto_metricCauchyIntegral hG hf hfc x

/-- **[BDKD10, (118)–(120)], p. 22**, corrected: `g₀₀ − uᵀG⁻¹u = c²/det G` gives the kernel `c H`. -/
theorem equation_118_120 {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {c : ℝ}
    (hc : 0 < c) {g₀₀ : ℝ} {u : Fin m → ℝ} (h : g₀₀ - u ⬝ᵥ (G⁻¹ *ᵥ u) = c ^ 2 / G.det) :
    (blockMetric g₀₀ u G).PosDef ∧ √(blockMetric g₀₀ u G).det = c ∧
      spatialBlock (blockMetric g₀₀ u G) = G ∧ ∀ z : EuclideanPoint m,
        metricHilbertKernel (blockMetric g₀₀ u G) z = c • ((2 / sphereArea (m + 1) *
          metricSq G z ^ (-((m : ℝ) + 1) / 2)) •
            cliffordConj (metricVector (blockMetric g₀₀ u G) (Fin.cons 0 z))) :=
  metricHilbertKernel_blockMetric hG hc h

/-- **[BDKD10, (120)], p. 22**: not unique. -/
theorem equation_120_nonunique (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (d : ℝ) :
    schurComplement (blockMetric (d / G.det) 0 G) = d / G.det ∧
      schurComplement (blockMetric (d / G.det + G⁻¹ 0 0) (Pi.single 0 1) G) = d / G.det ∧
      blockMetric (d / G.det) 0 G ≠ blockMetric (d / G.det + G⁻¹ 0 0) (Pi.single 0 1) G :=
  schurComplement_two_solutions G d

/-- **[BDKD10, (120)], p. 22**, as printed: `c/det G` fails. -/
theorem equation_120_printed :
    ¬ ∀ G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, G.PosDef → ∀ c : ℝ, 0 < c →
      ∀ (g₀₀ : ℝ) (u : Fin (m + 1) → ℝ), g₀₀ - u ⬝ᵥ (G⁻¹ *ᵥ u) = c / G.det →
        ∀ z : EuclideanPoint (m + 1),
          metricHilbertKernel (blockMetric g₀₀ u G) z = c • ((2 / sphereArea (m + 1 + 1) *
            metricSq G z ^ (-(((m + 1 : ℕ) : ℝ) + 1) / 2)) •
              cliffordConj (metricVector (blockMetric g₀₀ u G) (Fin.cons 0 z))) :=
  not_forall_metricHilbertKernel_blockMetric_printed

/-- **[BDKD10, (122)], p. 23**: `F_G[f](y) = F[f](Gy) = δ(Gy − a)` for `f = e^{2πi⟨a, x⟩}`: the
pull-back of `F[f]` by `y ↦ Gy`, `ψ ↦ |det G|⁻¹F[f](ψ ∘ G⁻¹)` (for a function `s`,
`∫ s(Gy)ψ(y) dy = |det G|⁻¹ ∫ s(y)ψ(G⁻¹y) dy`), pairs with `ψ` as `δ(Gy − a)`: `|det G|⁻¹ψ(G⁻¹a)`. -/
theorem equation_122 {a : EuclideanSpace ℝ (Fin m)} {T : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)}
    (hT : IsFunctionDist T fun x => Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I))
    (G : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin m))) (ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    (∀ s : (EuclideanSpace ℝ (Fin m)) → ℂ, ∫ y, s (G y) * ψ y = |LinearMap.det (G : (EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m)))|⁻¹ • ∫ y, s y * ψ (G.symm y)) ∧
      (|LinearMap.det (G : (EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m)))|⁻¹ : ℝ) •
          𝓕 T (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ G.symm ψ) =
        (|LinearMap.det (G : (EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m)))|⁻¹ : ℝ) • ψ (G.symm a) :=
  ⟨fun s => integral_comp_continuousLinearEquiv_mul G s ψ, fourier_planeWave_comp_symm hT G ψ⟩

/-- **[BDKD10, (123)], p. 23**: the symbol of `𝓗_ani = ē⁰H_ani ∗` at the frequency `a`, which
`δ(Gy − a)` picks out: `ē⁰ i √(det G̃/det G) G⁻¹a/|G⁻¹a|_G`. -/
theorem equation_123 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) (a : EuclideanPoint m) :
    ((1 : ℂ) ⊗ₜ[ℝ] cliffordConj (metricDualBasis Gt 0)) * metricHilbertSymbol Gt (WithLp.toLp 2 a) =
      (√(Gt.det / (spatialBlock Gt).det) /
          √(metricSq (spatialBlock Gt) ((spatialBlock Gt)⁻¹ *ᵥ a))) •
        (Complex.I ⊗ₜ[ℝ] (cliffordConj (metricDualBasis Gt 0) *
          metricVector Gt (Fin.cons 0 ((spatialBlock Gt)⁻¹ *ᵥ a)))) :=
  metricHilbertSymbol_inv_mulVec hG a

/-- **[BDKD10, (124)], p. 23**: `|G⁻¹a|_G² = aᵀG⁻¹a`. -/
theorem equation_124 {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (a : Fin m → ℝ) :
    metricSq G (G⁻¹ *ᵥ a) = metricSq G⁻¹ a :=
  metricSq_inv_mulVec hG a

/-- **[BDKD10, (125)], p. 23**: `∫ e^{2πi⟨x, Gy⟩}δ(Gy − a) dy = |det G|⁻¹ ∫ e^{2πi⟨x, y′⟩}δ(y′ − a) dy′ =
|det G|⁻¹e^{2πi⟨a, x⟩}`: the change of variables `y′ = Gy` for every `h` in place of `δ`; the second
conjunct is the arithmetic of the last step only: the pairing with `δ` is not formalized (the phase is not a Schwartz function). -/
theorem equation_125 (G : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (EuclideanSpace ℝ (Fin m))) (a x : EuclideanSpace ℝ (Fin m)) :
    (∀ h : (EuclideanSpace ℝ (Fin m)) → ℂ, ∫ y, Complex.exp (↑(2 * Real.pi * ⟪x, G y⟫_ℝ) * Complex.I) * h (G y - a) =
      |LinearMap.det (G : (EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m)))|⁻¹ • ∫ y, Complex.exp (↑(2 * Real.pi * ⟪x, y⟫_ℝ) * Complex.I) *
        h (y - a)) ∧
    (|LinearMap.det (G : (EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m)))|⁻¹ : ℝ) •
        Complex.exp (↑(2 * Real.pi * ⟪x, G (G.symm a)⟫_ℝ) * Complex.I) =
      (|LinearMap.det (G : (EuclideanSpace ℝ (Fin m)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin m)))|⁻¹ : ℝ) • Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I) :=
  integral_cexp_inner_comp_sub G a x

/-- **[BDKD10, (126)], p. 23**, corrected: `𝓗_ani[f] = i ē⁰ √(det G̃/det G) (G⁻¹a)/|G⁻¹a|_G f`. -/
theorem equation_126 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (a : EuclideanSpace ℝ (Fin m)) {φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hφc : HasCompactSupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)))
    (hφ0 : (0 : EuclideanSpace ℝ (Fin m)) ∉ tsupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))) :
    -∑ k : Fin m, (∫ x, Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I) *
        (metricRieszL2 (spatialBlock Gt) k (φ.toLp 2) : EuclideanSpace ℝ (Fin m) → ℂ) x) ⊗ₜ[ℝ]
          metricHilbertCoeff Gt k =
      (Complex.I * ∫ x, Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I) * φ x) ⊗ₜ[ℝ]
        ((√(Gt.det / (spatialBlock Gt).det) /
            √(metricSq (spatialBlock Gt) ((spatialBlock Gt)⁻¹ *ᵥ a.ofLp))) •
          (cliffordConj (metricDualBasis Gt 0) *
            metricVector Gt (Fin.cons 0 ((spatialBlock Gt)⁻¹ *ᵥ a.ofLp)))) :=
  metricHilbert_planeWave hG a hφc hφ0

/-- **[BDKD10, (126)], p. 23**, as printed: `√(det G̃/(det G)³)` fails. -/
theorem equation_126_printed :
    ¬ ∀ Gt : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℝ, Gt.PosDef →
      ∀ (a : EuclideanSpace ℝ (Fin (m + 1))) (φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
        HasCompactSupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) →
        (0 : EuclideanSpace ℝ (Fin (m + 1))) ∉
          tsupport ⇑(𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) →
        -∑ k : Fin (m + 1), (∫ x, Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I) *
            (metricRieszL2 (spatialBlock Gt) k (φ.toLp 2) :
              EuclideanSpace ℝ (Fin (m + 1)) → ℂ) x) ⊗ₜ[ℝ] metricHilbertCoeff Gt k =
          (Complex.I * ∫ x, Complex.exp (↑(2 * Real.pi * ⟪a, x⟫_ℝ) * Complex.I) * φ x) ⊗ₜ[ℝ]
            ((√(Gt.det / (spatialBlock Gt).det ^ 3) /
                √(metricSq (spatialBlock Gt) ((spatialBlock Gt)⁻¹ *ᵥ a.ofLp))) •
              (cliffordConj (metricDualBasis Gt 0) *
                metricVector Gt (Fin.cons 0 ((spatialBlock Gt)⁻¹ *ᵥ a.ofLp)))) :=
  not_forall_metricHilbert_planeWave_printed

end anisotropic

end CliffordAnalysis.BDKD10
