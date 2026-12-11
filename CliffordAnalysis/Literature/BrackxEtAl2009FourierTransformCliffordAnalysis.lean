/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.UnitaryFourierInversion
public import CliffordAnalysis.Smooth.ParavectorInverse
public import CliffordAnalysis.Transform.CliffordHermiteKummer
public import CliffordAnalysis.Spherical.InversionProjection
public import CliffordAnalysis.Transform.CliffordMehlerFormula
public import CliffordAnalysis.Transform.MetricCliffordHermite
public import ClassicalAnalysis.PotentialTheory.FischerConstantCoeff
public import CliffordAnalysis.FunctionTheory.NonMonogenicExamples
public import CliffordAnalysis.Transform.SpinHRepresentation
public import CliffordAnalysis.Transform.GaussianHarmonicFourierPolar
public import ClassicalAnalysis.Gaussian.MehlerClassicalForm
public import CliffordAnalysis.Hardy.MultivectorSzegoL2
public import CliffordAnalysis.Spherical.HilbertKernelUnitaryFourier
public import CliffordAnalysis.Transform.CliffordJacobiCWT
public import ClassicalAnalysis.Fourier.QuaternionFourierForms
public import CliffordAnalysis.Transform.CliffordProductKernel
public import CliffordAnalysis.Transform.CliffordHermiteMonogenicDecomposition
public import CliffordAnalysis.Transform.CliffordFourierPairCalculus
public import CliffordAnalysis.Transform.PlaneCliffordFourierRules
public import CliffordAnalysis.Spherical.CliffordHermiteTransformRadial
public import CliffordAnalysis.Spherical.HermiteFilterZonalExpansion
public import CliffordAnalysis.Spherical.GeneralizedCliffordHermiteFilters
public import CliffordAnalysis.Transform.CliffordGaussianDerivative
public import CliffordAnalysis.Transform.CKGeneratedWavelet
public import CliffordAnalysis.Transform.GeneralizedCliffordHermiteAdmissibility
public import ClassicalAnalysis.Fourier.WaveletAdmissibility
public import ClassicalAnalysis.Fourier.GaborFiltersNormalized
public import CliffordAnalysis.Transform.CylindricalFourierSeries
public import CliffordAnalysis.Transform.CylindricalFourierDiracDisplays

/-!
# [BDeSS09b]: The Fourier transform in Clifford analysis

F. Brackx, N. De Schepper and F. Sommen, "The Fourier transform in Clifford analysis," *Advances in
Imaging and Electron Physics* 156, Elsevier, 2009, 55–201 (doi:10.1016/S1076-5670(08)01402-X; no
zbMATH record found).  Read in full in the authors' 103-page preprint (PDF of 2008-07-30), whose
printed pages the docstrings give (printed page `p` is PDF page `p + 2`); no LaTeX source in the
corpus.  Chapter 1, pp. 3–4: introduction.  Chapter 2, pp. 5–22: the toolkit, §2.1 (pp. 5–7)
Clifford algebra, §2.2 (pp. 7–11) Clifford analysis, (2.1)–(2.5) and Theorem 2.1, §2.3 (pp. 11–14)
the Fourier transform and spherical harmonics, (2.6)–(2.8), Propositions 2.1–2.4, Theorems 2.2–2.4,
Corollary 2.1, §2.4 (pp. 14–20) the generalized Clifford–Hermite polynomials, (2.9)–(2.15),
Propositions 2.5–2.7, §2.5 (pp. 20–22) multidimensional analytic signals.  Chapter 3, pp. 23–28: the
fractional Fourier transform, (3.1)–(3.11), Proposition 3.1, Theorem 3.1.  Chapter 4, pp. 29–59: the
Clifford–Fourier transform, §4.1 (pp. 29–31) the overview, §4.2 (pp. 31–41) Clifford–Hermite-monogenic
operators, (4.1)–(4.8), Propositions 4.1–4.4, Definition 4.1, Theorem 4.1, Lemmas 4.1–4.3, §4.3
(pp. 41–42) (4.9)–(4.12), §4.4 (pp. 42–46) Definition 4.2, Propositions 4.5–4.8, Corollary 4.1,
(4.13), §4.5 (pp. 47–59) the two-dimensional case, Lemmas 4.4–4.8, (4.14)–(4.21), Theorems 4.2–4.5,
Propositions 4.9–4.11, Corollary 4.2, the box function.  Chapter 5, pp. 60–75: Clifford filters for
early vision, §5.2 (pp. 61–70) Hermite and generalized Clifford–Hermite filters, (5.1)–(5.10), §5.3
(pp. 70–75) Gabor and Clifford–Gabor filters, (5.11)–(5.14), Definition 5.1, Proposition 5.1.
Chapter 6, pp. 76–95: the cylindrical Fourier transform, Definition 6.1, Lemmas 6.1–6.2,
Propositions 6.1–6.5, Theorem 6.1, Conclusions 6.1–6.3, (6.1)–(6.14).  Bibliography pp. 96–101.

A survey of the authors' papers: Chapter 2 rests on [BDeSS05b], [BDeKS07], [BDeSS06d] and [BS01b],
Chapter 3 is [BDeKS07], §4.2 [BDeSS06b], §§4.3–4.4 [BDeSS05b], §4.5 [BDeSS06], Chapter 5 [BDeSS03],
[BS01b] and [BDeSS06e], Chapter 6 [BDeSS10b] and [BDeSS08].  Each statement is stated as the survey
prints it, in its numbering, and proved by one declaration of the library, most of them those the
sources' reference keys use; what the survey states beyond its sources is built in the layers
(listed in `references.md`).

The setting, as in the sources' reference keys: `ℝᵐ` is `EuclideanSpace ℝ (Fin m)`, `ℝ_{0,m}`
`EuclideanCliffordAlgebra m`, `ℂ_m` `CliffordCoordVec m` with `cliffordCoordMul`, `†` `cliffordDagger`,
`ℝ_{0,m} ↪ ℂ_m` `cliffordC m`; `Spin(m)` `spinGroup`, `s x s̄` `spinSandwich`.  `∂ₓ`, `x`, `Γ`, `E`,
`Δ`, `r²`, `𝓗`, `O₁`, `O₂` on `𝓢(ℝᵐ; ℂ_m)` are those of the Dirac–Weyl system `schwartzDiracWeyl m`,
on polynomials `polynomialDirac`, `polynomialPosition`, `polynomialAngular`, `polynomialEuler`; CK
extensions `CKPolynomial`, `ckDirac`, `zⱼ` `ckFueterVariable`.  `M⁺_ℓ(k)` is
`homogeneousMonogenicSubmodule m k`, `H_{ℓ,k}` `cliffordHermiteRadial m k ℓ`, `H_{ℓ,k}P_k`
`cliffordHermite ℓ P`, `ψ_{s,k,j} = e^{−|x|²/2}H_{s,k}(√2x)P_k(√2x)` `cliffordHermiteFunction m s P`,
`φ_{s,k,j}` `hermiteONBHilbertBasis`, `γ_{ℓ,k}` `cliffordHermiteTransformConst`, `a_{ℓ,k}`
`hermitePositionDiracConstant`, `C_{ℓ,k}` `positionPowerDiracConstant`, `₁F₁` `kummerM`, `L_ℓ^α`
`generalizedLaguerre`, `Heₙ` mathlib's `Polynomial.hermite`, `Hₙ` `physHermite`.  The transform (2.6) is
`unitaryFourierIntegral` (functions), `unitaryFourier` (`𝓢`), `fourierL2` / `unitaryFourierL2` (`L²`).
§2.5: the Cauchy kernel `cauchyKernelE`, the Hilbert kernel `hilbertKernel`, on `L²` the `ℂ_{m+1}`
objects of [BDDeS12] (`cauchyTransformL2`, `hilbertL2`, `cauchyPlusL2`, `euclideanHardyL2`,
`IsHardyUpperHS`), `P^±` `heavisidePos`, `heavisideNeg`, the Hardy components `hardyPart`.  Chapter 3:
`𝓕^a` `fractionalFourier`, `𝓕_C^a` `cliffordFractionalFourier`.  Chapter 4: `𝓜_{s,k}`, `𝓜`
`cliffordHermiteSpanPiece`, `cliffordHermiteSpan`, `χ^±_{λ,κ}` `chMonogenic`, `chAntiMonogenic`,
`𝓕_{𝓗±}` `evenCliffordFourierL2 hm (±1)` (power series on `𝓜`: `evenCliffordFourierSeries`), in the
plane `planeCliffordFourier σ`, `P^± = ½(1 ± ie₁₂)` `idemPlus`, `idemMinus`, `exp(t e₁₂)` `planeExp t`.
Chapter 5: [BDeSS03]'s Hermite-transform objects (`hermiteWindow`, `hermiteFilter`, …,
`genCliffordHermiteFilter`), the wavelet family `cliffordSpinWaveletFamily`, the Gabor filters of
[BDeSS06e] (`complexGabor`, `quatGabor`, `cliffordGaborFilter σ`, `spreadSq`).  Chapter 6: `𝓕_cyl`
`cylFourier m`, `exp(x ∧ ξ)` `cylKernelR`, `x ∧ ξ` `euclideanWedge`, `₂F₂`, `₁F₂` `hyp2F2`, `hyp1F2`.

Where the formal statement departs from the survey:

* Chapter 1, §2.3: `𝓕` on `L²` is the unitary extension, "homeomorphism" read as bicontinuous
  bijection, the inversion formula for integrable continuous `f`; Theorem 2.2 for the pairing
  `∫ f†g` on `L¹ ∩ L²` and for the complex inner product on `L²`; Funk–Hecke for `m ≥ 2`, (2.7) for
  `m ≥ 3`; the proof displays of Propositions 2.4 and 2.7 with `𝓕 = (2π)^{−m/2}∫` and
  `e^{−inπ/2} = (−i)ⁿ` written out;
* §§2.1–2.2: `ℝ_{0,1} ≅ ℂ`, `ℝ_{0,2} ≅ ℍ` on the generators; `h = f + xg` on star-like open sets;
  `dim M⁺(k)` as the real dimension `2ᵐC(m + k − 2, k)`; the right Hilbert module `L²(h dV)` as the
  library's left module (the mirror image, as in [BDeKS07]); the H-representation on the real `L²` of
  the coordinates of `ℝ_{0,m}`; Clifford–Stokes on balls; `E = r∂_r` and the Fischer inner product in
  coordinates; "powers of `x` and `x₀ + x`, products of monogenic functions are not monogenic" by `x`,
  `x²`, `x₀ + x` (`m ≥ 2`) and `z₁z₂`;
* §2.4: (2.11), (2.12) multiplied by `P_k`; `₁F₁` in Gamma form for `a, c > 0`; (2.13) with
  `γ_{ℓ,k}/A_m ∫_{S^{m−1}} P̄Q` (as [BDeKS07]); the bases as Hilbert sums; (2.14) with `C_{0,k} = 0`;
  the equivalent `₁F₁` basis reindexed `k − 1 → k`;
* §2.5, as [BDeSS06d]: `C^±`, the principal value, monogenicity and decay for test functions; on `L²`
  the `ℂ_{m+1}` setting of [BDDeS12] (`C⁺ = ½(1 + ē₀H)`), the upper half space only; the Clifford–
  Heaviside statements for Schwartz signals in `ℂ_m`; `P^∓𝓕[ℙ^±f] = 0` on the symbol;
* Chapter 3, as [BDeKS07]: `𝓕^a`, `𝓕_C^a` the unitary multipliers on `L²`, (3.7), (3.11) and the chirp
  form on `L¹ ∩ L²`; Mehler's formula and Theorem 3.1 pointwise for `|w| < 1` and as kernel identities
  at `w = e^{−iα}`; the bases `P_k^{(j)}` real sphere-orthonormal bases;
* §§4.2–4.4: endomorphisms of `𝓜` are `ℂ`-linear, `𝓜` the span of the `ψ` in `𝓢`; Theorem 4.1 as a
  locally finite sum over `ℤ × ℤ`; the unbounded operator identities ((4.9), (4.13), Proposition 4.7
  (iii)–(v)) on `𝓜` for the power series, the `L²` exponentials the multipliers of the Hilbert sum;
  Proposition 4.6 as symmetry and nonnegativity on `𝓜`; Proposition 4.8 for radial Schwartz functions
  and for `δ`, `1` on tempered distributions; the diagram as its edge identities.  The survey's
  `𝓗^+ = O₁`, `𝓗^− = O₂ − m` is the normalization of [BDeSS06] and [BDeSS10], `e^{∓iπm/4}` times that of
  its source [BDeSS05b] (`section_4_4_1_normalization`), in which Propositions 4.7 and 4.8 hold as
  printed: a departure, not an erratum;
* §4.5, as [BDeSS06]: `±` a sign `σ = ±1`; Lemma 4.5 for entire `f`; the derivative formulas of
  Theorem 4.3 as operator identities on `𝓢(ℝ²; ℂ₂)`; "Fourier-invertible" in Proposition 4.9 (vii) as
  `𝓕_σ[f] ∈ L¹` with `f = 𝓕_σ𝓕_σ[f]`; `Spin_ℝ(m)` in (viii) as `Spin(2)`; the box constant `A` on the
  right;
* Chapter 5, as [BDeSS03] and [BDeSS06e]: the expansions "under very general conditions" in `L²`;
  the zonal monogenics for `m ≥ 3`; "(·)_Fil" in (5.5), (5.10) read as a finite combination of the
  `K_{j,ℓ}^σ`; (5.8) weakly, for `n ≥ 1`, `m ≥ 2`, `P_kP̄_k` real valued and `C_{n,k} ≠ 0`; the wavelet
  family `s ψ(s̄(x − b)s/a) s̄` of [BDeSS04c]; `H(u)` with `N = 1/(√(2π)σ)`; the minimizers of the
  uncertainty products read as attaining the bound, with the bandwidth about the mean frequency;
* Chapter 6, as [BDeSS10b] and [BDeSS08]: `m ≥ 2`, the Funk–Hecke series for `m ≥ 3`; Proposition 6.1's
  `I` form where `x ∧ ξ ≠ 0`; the series at `ξ = ρη` with `k = 2j` or `2j + 1`; the hypergeometric
  integrals with real parameters.

Not stated: the history, motivation and applications, the figures, the commutative hypercomplex
transform `F^h` (commuting `ẽⱼ`, outside the library) and the other authors' three-dimensional
transforms and convolution theorems, the definition of (anti-)causality, the remark that CK products
build the Taylor series, the product-rule lines of the proof of Proposition 2.5 (i) on the
scalar factor `H_{ℓ,k}` (the library writes `H_{ℓ,k}P_k` as one polynomial; the end points are
stated) and the `L²` approximation lines of the proof of Proposition 2.6 (its end point, the
orthonormal basis, is stated), the informal comparisons of §5.2.4.

Errata (`_printed`): the Cauchy integral as an isomorphism `L² ≅ H²(ℝ^{m+1}_±)` (p. 21, as in
[BDeSS06d]); the transform of the Hilbert kernel `iξ/|ξ|` (p. 21), with the survey's own (2.6)
`(2π)^{−m/2}iξ/|ξ|`; Lemma 4.5 for real-analytic `f` (p. 48, as in [BDeSS06]); the sine Gabor
transfer function without `i` (p. 71, in `u` as in [BDeSS06e], and in `ξ`); `(Δξ₁)² = 1/(2σ²)` for
the Clifford–Gabor filters (p. 75, as in [BDeSS06e]).  The errata of [BDeSS03] and [BDeSS06e]'s
`𝓕[D_n^σ]` do not recur.

This file is [BDeSS09b]'s reference key: `references.md` points here and records how the survey
was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open ClassicalAnalysis

namespace CliffordAnalysis.BDeSS09b

section PartA

/-! ## Chapter 1: introduction -/

/-- **[BDeSS09b, Chapter 1]**, p. 3: the Fourier transform of `f` on the real line,
`F[f](ω) = (2π)^{−1/2} ∫ exp(−iωt) f(t) dt`. -/
theorem chapter_1_fourier (f : ℝ → ℂ) (ω : ℝ) :
    unitaryFourierIntegral f ω = ((2 * π) ^ (-(1 : ℝ) / 2) : ℝ) • ∫ t : ℝ, Complex.exp (-(Complex.I * ((ω * t
        : ℝ) : ℂ))) • f t := by
  simp [unitaryFourierIntegral, mul_comm]

/-- **[BDeSS09b, Chapter 1]**, p. 3: for `f` integrable, `F[f]` is a continuous and bounded function,
`|F[f](ω)| ≤ (2π)^{−1/2} ∫ |f|`. -/
theorem chapter_1_continuous_bounded {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (unitaryFourierIntegral f) ∧
      ∀ ω, ‖unitaryFourierIntegral f ω‖ ≤ (2 * π) ^ (-(1 : ℝ) / 2) * ∫ t, ‖f t‖ := by
  refine ⟨continuous_unitaryFourierIntegral hf, fun ω => ?_⟩
  simpa [Module.finrank_self] using norm_unitaryFourierIntegral_le f ω

/-- **[BDeSS09b, Chapter 1]**, p. 3, the inverse Fourier transform: for `f` continuous, bounded and
integrable with `F[f]` integrable, `f(t) = (2π)^{−1/2} ∫ exp(itω) F[f](ω) dω`. -/
theorem chapter_1_inversion {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (hF : Integrable (unitaryFourierIntegral f)) (t : ℝ) :
    ((2 * π) ^ (-(1 : ℝ) / 2) : ℝ) • ∫ ω : ℝ, Complex.exp (Complex.I * ((t * ω : ℝ) : ℂ)) •
        unitaryFourierIntegral f ω = f t := by
  simpa [mul_comm, Module.finrank_self] using unitaryFourierIntegral_inversion hc hf hF t

/-- **[BDeSS09b, Chapter 1]**, p. 3: on the space `𝓢` of rapidly decreasing functions the Fourier
transform is one-to-one. -/
theorem chapter_1_schwartz : Function.Injective (unitaryFourier ℝ ℂ) :=
  (unitaryFourier ℝ ℂ).injective

/-- **[BDeSS09b, Chapter 1]**, p. 3: by density `F` is defined on `L²(ℝ)`, where it is a bicontinuous
bijection preserving the `L²`-norm, extending `F` on `𝓢`. -/
theorem chapter_1_L2 :
    (∀ f : SchwartzMap ℝ ℂ, unitaryFourierL2 ℝ ℂ (f.toLp 2) = (unitaryFourier ℝ ℂ f).toLp 2) ∧
      Continuous (unitaryFourierL2 ℝ ℂ) ∧ Continuous (unitaryFourierL2 ℝ ℂ).symm ∧
      Function.Bijective (unitaryFourierL2 ℝ ℂ) ∧ ∀ f, ‖unitaryFourierL2 ℝ ℂ f‖ = ‖f‖ :=
  ⟨unitaryFourierL2_toLp, (unitaryFourierL2 ℝ ℂ).continuous, (unitaryFourierL2 ℝ ℂ).symm.continuous,
    (unitaryFourierL2 ℝ ℂ).bijective, (unitaryFourierL2 ℝ ℂ).norm_map⟩

/-- **[BDeSS09b, Chapter 1]**, p. 3, the Parseval formula: `⟨f, g⟩ = ⟨F[f], F[g]⟩` on `L²(ℝ)`. -/
theorem chapter_1_parseval (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℂ f g = inner ℂ (unitaryFourierL2 ℝ ℂ f) (unitaryFourierL2 ℝ ℂ g) :=
  ((unitaryFourierL2 ℝ ℂ).inner_map_map f g).symm

/-- **[BDeSS09b, Chapter 1]**, p. 3: the multidimensional Fourier transform
`F[f](ω) = (√(2π))^{−m} ∫ exp(−i⟨ω, x⟩) f(x) dV(x)`. -/
theorem chapter_1_multidimensional {m : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (f : EuclideanSpace ℝ (Fin m) → H) (ω : EuclideanSpace ℝ (Fin m)) :
    unitaryFourierIntegral f ω = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) • ∫ x, Complex.exp (-(Complex.I * ⟪ω, x⟫)) • f x := by
  simp [unitaryFourierIntegral, real_inner_comm]

/-- **[BDeSS09b, Chapter 1]**, pp. 3–4: the multidimensional transform is tensorial, its kernel the
product of the one-dimensional ones, `exp(−i⟨ω, x⟩) = ∏ⱼ exp(−iωⱼxⱼ)`. -/
theorem chapter_1_tensorial {m : ℕ} (ω x : EuclideanSpace ℝ (Fin m)) :
    Complex.exp (-(Complex.I * ⟪ω, x⟫)) = ∏ j, Complex.exp (-(Complex.I * (ω j * x j))) := by
  rw [← Complex.exp_sum]
  simp [PiLp.inner_apply, Finset.mul_sum, mul_comm]

/-! ## §2.1: Clifford algebra -/

/-- **[BDeSS09b, §2.1]**, p. 5: the rules of `ℝ_{p,q}`, `eⱼ² = 1` (`j ≤ p`), `e_{p+j}² = −1`,
`eⱼeₖ + eₖeⱼ = 0` (`j ≠ k`). -/
theorem section_2_1_rules (p q : ℕ) :
    (∀ a : Fin p, CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q (Fin.castAdd q a)) *
        CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q (Fin.castAdd q a)) = 1) ∧
      (∀ b : Fin q, CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q (Fin.natAdd p b)) *
        CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q (Fin.natAdd p b)) = -1) ∧
      ∀ i j : Fin (p + q), i ≠ j →
        CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q i) *
            CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q j) +
          CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q j) *
            CliffordAlgebra.ι (sigQuadraticForm p q) (sigVec p q i) = 0 :=
  sigClifford_rules p q

/-- **[BDeSS09b, §2.1]**, p. 6: the canonical basis `e_A = e_{j₁} ⋯ e_{jₕ}` of `ℝ_{p,q}`,
`A = {j₁ < ⋯ < jₕ}`, `e_∅ = 1`. -/
theorem section_2_1_basis {p q : ℕ} (S : Finset (Fin (p + q))) :
    sigCliffordBasis p q S = sigMonomial p q S :=
  sigCliffordBasis_eq_sigMonomial S

/-- **[BDeSS09b, §2.1]**, p. 6: `ℝ_{0,1} ≅ ℂ` via `e₁ ↔ i`. -/
theorem section_2_1_complex :
    euclideanComplexEquiv (CliffordAlgebra.ι (euclideanQuadraticForm 1) (Pi.single 0 1)) = Complex.I := by
  rw [euclideanComplexEquiv_ι]; simp

/-- **[BDeSS09b, §2.1]**, p. 6: `ℝ_{0,2} ≅ ℍ` via `e₁ ↔ i`, `e₂ ↔ j`, `e₁e₂ ↔ ij = k`. -/
theorem section_2_1_quaternion :
    cliffordQuaternionEquiv (CliffordAlgebra.ι (euclideanQuadraticForm 2) (Pi.single 0 1)) = ⟨0, 1, 0, 0⟩ ∧
      cliffordQuaternionEquiv (CliffordAlgebra.ι (euclideanQuadraticForm 2) (Pi.single 1 1)) = ⟨0, 0, 1, 0⟩ ∧
      cliffordQuaternionEquiv (CliffordAlgebra.ι (euclideanQuadraticForm 2) (Pi.single 0 1) *
        CliffordAlgebra.ι (euclideanQuadraticForm 2) (Pi.single 1 1)) = ⟨0, 0, 0, 1⟩ := by
  simp only [map_mul, cliffordQuaternionEquiv_ι]
  refine ⟨by ext <;> simp, by ext <;> simp, by ext <;> simp⟩

/-- **[BDeSS09b, §2.1]**, p. 6: the multi-vector structure `λ = ∑ₖ [λ]ₖ`. -/
theorem section_2_1_multivector {m : ℕ} (a : EuclideanCliffordAlgebra m) :
    ∑ r ∈ Finset.range (m + 1), gradeProj m r a = a :=
  sum_gradeProj a

/-- **[BDeSS09b, §2.1]**, p. 6: the pseudoscalar `e_M` squares to `±1`. -/
theorem section_2_1_pseudoscalar_sq (p q : ℕ) :
    sigPseudoscalar p q * sigPseudoscalar p q = algebraMap ℝ _ ((-1 : ℝ) ^ ((p + q).choose 2 + q)) :=
  sigPseudoscalar_mul_self p q

/-- **[BDeSS09b, §2.1]**, p. 6: the pseudoscalar commutes or anti-commutes with the `k`-vectors. -/
theorem section_2_1_pseudoscalar_commute {m p : ℕ} {v : EuclideanCliffordAlgebra m}
    (hv : ∀ S, (euclideanCliffordBasis m).repr v S ≠ 0 → S.card = p) :
    euclideanPseudoscalar m * v = ((-1 : ℝ) ^ (p * (m - 1))) • (v * euclideanPseudoscalar m) :=
  euclideanPseudoscalar_mul_eq_of_grade hv

/-- **[BDeSS09b, §2.1]**, p. 6: `ℂ_m = ℝ_{0,m} ⊕ i ℝ_{0,m}`: every `λ ∈ ℂ_m` is uniquely `a + ib`,
`a, b ∈ ℝ_{0,m}`. -/
theorem section_2_1_complexification {m : ℕ} (v : CliffordCoordVec m) :
    ∃! p : EuclideanCliffordAlgebra m × EuclideanCliffordAlgebra m,
      cliffordC m p.1 + Complex.I • cliffordC m p.2 = v :=
  existsUnique_cliffordC_add_I_smul v

/-- **[BDeSS09b, §2.1]**, p. 6: the Hermitean conjugation is an anti-automorphism,
`(λμ)† = μ†λ†`. -/
theorem section_2_1_dagger_mul {m : ℕ} (x y : CliffordCoordVec m) :
    cliffordDagger m (cliffordCoordMul x y) = cliffordCoordMul (cliffordDagger m y) (cliffordDagger m x) :=
  cliffordDagger_mul x y

/-- **[BDeSS09b, §2.1]**, p. 6: `(λ_A e_A)† = λ_A^c e_A†`. -/
theorem section_2_1_dagger_basis {m : ℕ} (c : ℂ) (A : Finset (Fin m)) :
    cliffordDagger m (c • cliffordC m (euclideanCliffordBasis m A)) =
      starRingEnd ℂ c • cliffordC m (cliffordConj (euclideanCliffordBasis m A)) :=
  cliffordDagger_smul_cliffordC c _

/-- **[BDeSS09b, §2.1]**, p. 6: `eⱼ† = −eⱼ`. -/
theorem section_2_1_dagger_generator {m : ℕ} (j : Fin m) :
    cliffordDagger m (cliffordC m (euclideanCliffordGenerator j)) = -cliffordC m (euclideanCliffordGenerator j) :=
  cliffordDagger_cliffordC_generator j

/-- **[BDeSS09b, §2.1]**, p. 6: on `ℝ_{0,m}` the Hermitean conjugation is the conjugation `ā`
(`ēⱼ = −eⱼ`), and `(a + ib)† = ā − ib̄`. -/
theorem section_2_1_dagger_real {m : ℕ} (a b : EuclideanCliffordAlgebra m) :
    cliffordDagger m (cliffordC m a) = cliffordC m (cliffordConj a) ∧
      cliffordDagger m (cliffordC m a + Complex.I • cliffordC m b) =
        cliffordC m (cliffordConj a) - Complex.I • cliffordC m (cliffordConj b) :=
  ⟨cliffordDagger_cliffordC a, cliffordDagger_cliffordC_add_I_smul a b⟩

/-- **[BDeSS09b, §2.1]**, p. 6: the Hermitean inner product `(λ, μ) = [λ†μ]₀`. -/
theorem section_2_1_inner {m : ℕ} (x y : CliffordCoordVec m) :
    inner ℂ x y = cliffordCoordMul (cliffordDagger m x) y ∅ :=
  inner_eq_cliffordDagger_mul x y

/-- **[BDeSS09b, §2.1]**, p. 6: `|λ|² = [λ†λ]₀ = ∑_A |λ_A|²`. -/
theorem section_2_1_norm {m : ℕ} (x : CliffordCoordVec m) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = cliffordCoordMul (cliffordDagger m x) x ∅ ∧ ‖x‖ ^ 2 = ∑ A, ‖x A‖ ^ 2 :=
  norm_sq_eq_cliffordDagger_mul_self_eq_sum x

/-- **[BDeSS09b, (2.1)]**, p. 6: `|λμ| ≤ 2ᵐ|λ||μ|` and `|λ + μ| ≤ |λ| + |μ|`. -/
theorem equation_2_1 {m : ℕ} (x y : CliffordCoordVec m) :
    ‖cliffordCoordMul x y‖ ≤ 2 ^ m * ‖x‖ * ‖y‖ ∧ ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  norm_cliffordCoordMul_le_and_add_le x y

/-- **[BDeSS09b, §2.1]**, p. 6: the vector variable `x = ∑ eⱼxⱼ`. -/
theorem section_2_1_vector {m : ℕ} (x : ClassicalAnalysis.EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      ∑ i, x i • CliffordAlgebra.ι (euclideanQuadraticForm m) (ClassicalAnalysis.standardBasisVector i) :=
  ι_eq_sum_smul_generator x

/-- **[BDeSS09b, §2.1]**, p. 6: `xy = x · y + x ∧ y`, `x · y = −⟨x, y⟩`, `x ∧ y = ½(xy − yx)`. -/
theorem section_2_1_product {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y =
      (-dotProduct x y) • (1 : EuclideanCliffordAlgebra m) +
        (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y -
          CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  ι_mul_ι_eq_dot_add_wedge x y

/-- **[BDeSS09b, §2.1]**, pp. 6–7: `x ∧ y = ∑_{i<j} eᵢeⱼ(xᵢyⱼ − xⱼyᵢ)`. -/
theorem section_2_1_wedge {m : ℕ} (x y : Fin m → ℝ) :
    ∑ i, ∑ j, (if i < j then (x i * y j - x j * y i) else 0) • euclideanCliffordMonomial m {i, j} =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y -
        CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  sum_sum_ite_smul_monomial_eq_wedgeBivector x y

/-- **[BDeSS09b, §2.1]**, p. 7: `x² = −⟨x, x⟩ = −|x|²`. -/
theorem section_2_1_sq {m : ℕ} (x : ClassicalAnalysis.EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(ClassicalAnalysis.euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDeSS09b, §2.1]**, p. 7: each non-zero vector is invertible, `x⁻¹ = −x/|x|²`. -/
theorem section_2_1_vector_inverse {m : ℕ} {x : ClassicalAnalysis.EuclideanPoint m} (hx : x ≠ 0) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        (-(ClassicalAnalysis.euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) x) = 1 ∧
      (-(ClassicalAnalysis.euclideanNormSq x)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x = 1 :=
  ⟨ι_mul_neg_inv_smul_ι hx, neg_inv_smul_ι_mul_ι (ClassicalAnalysis.euclideanNormSq_ne_zero hx)⟩

/-- **[BDeSS09b, §2.1]**, p. 7: each non-zero paravector `x₀ + x` is invertible,
`(x₀ + x)⁻¹ = (x₀ − x)/|x₀ + x|²`, `|x₀ + x|² = x₀² + |x|²`. -/
theorem section_2_1_paravector_inverse {m : ℕ} {x₀ : ℝ} {x : ClassicalAnalysis.EuclideanPoint m}
    (h : x₀ ^ 2 + ClassicalAnalysis.euclideanNormSq x ≠ 0) :
    (x₀ • (1 : EuclideanCliffordAlgebra m) + CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
        ((x₀ ^ 2 + ClassicalAnalysis.euclideanNormSq x)⁻¹ •
          (x₀ • (1 : EuclideanCliffordAlgebra m) - CliffordAlgebra.ι (euclideanQuadraticForm m) x)) = 1 ∧
      ((x₀ ^ 2 + ClassicalAnalysis.euclideanNormSq x)⁻¹ •
          (x₀ • (1 : EuclideanCliffordAlgebra m) - CliffordAlgebra.ι (euclideanQuadraticForm m) x)) *
        (x₀ • (1 : EuclideanCliffordAlgebra m) + CliffordAlgebra.ι (euclideanQuadraticForm m) x) = 1 :=
  ⟨paravector_mul_inv h, paravector_inv_mul h⟩

/-- **[BDeSS09b, §2.1]**, p. 7: every `s ∈ Spin(m)` is a product `ω₁ ⋯ ω₂ₗ` of an even number of
unit vectors. -/
theorem section_2_1_spin {m : ℕ} (hm : 0 < m) (s : spinGroup (euclideanQuadraticForm m)) :
    ∃ w : List (Fin m → ℝ), Even w.length ∧ (∀ u ∈ w, ∑ k, u k ^ 2 = 1) ∧
      (s : EuclideanCliffordAlgebra m) = (w.map (CliffordAlgebra.ι (euclideanQuadraticForm m))).prod :=
  exists_eq_prod_of_mem_spinGroup hm s

/-- **[BDeSS09b, §2.1]**, p. 7: conversely every product of an even number of unit vectors lies in
`Spin(m)`. -/
theorem section_2_1_spin_prod {m : ℕ} {w : List (Fin m → ℝ)} (he : Even w.length)
    (hw : ∀ u ∈ w, ∑ k, u k ^ 2 = 1) :
    (w.map (CliffordAlgebra.ι (euclideanQuadraticForm m))).prod ∈ spinGroup (euclideanQuadraticForm m) :=
  list_prod_map_ι_mem_spinGroup he hw

/-- **[BDeSS09b, §2.1]**, p. 7: `Spin(m)` covers `SO(m)`, the rotation of `s` being
`T(x) = s x s̄`. -/
theorem section_2_1_covering {m : ℕ} :
    Set.range (spinOrthogonal (n := m)) =
        {A : Matrix.orthogonalGroup (Fin m) ℝ | (A : Matrix (Fin m) (Fin m) ℝ).det = 1} ∧
      ∀ (s : spinGroup (euclideanQuadraticForm m)) (x : EuclideanSpace ℝ (Fin m)),
        euclideanVec (spinSandwich s x) =
          (s : EuclideanCliffordAlgebra m) * euclideanVec x * star (s : EuclideanCliffordAlgebra m) :=
  ⟨range_spinOrthogonal, euclideanVec_spinSandwich⟩

/-- **[BDeSS09b, §2.1]**, p. 7: the covering is double, `s` and `−s` giving the same rotation. -/
theorem section_2_1_double {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) :
    spinOrthogonal s = 1 ↔ (s : EuclideanCliffordAlgebra m) = 1 ∨ (s : EuclideanCliffordAlgebra m) = -1 :=
  spinOrthogonal_eq_one_iff_eq_one_or_eq_neg_one s

/-! ## §2.2: Clifford analysis -/

/-- **[BDeSS09b, (2.2)]**, p. 7: the Dirac operator is a square root of the Laplacian, `Δₘ = −∂ₓ²`. -/
theorem equation_2_2 {m : ℕ} {f : ClassicalAnalysis.EuclideanPoint m → EuclideanCliffordAlgebra m} (hf :
    CliffordSmooth f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDeSS09b, §2.2]**, p. 7: the Cauchy–Riemann operator factorizes the Laplacian of `ℝ^{m+1}`,
`Δ_{m+1} = (∂_{x₀} + ∂ₓ)(∂_{x₀} − ∂ₓ)`, on CK polynomials. -/
theorem section_2_2_cauchy_riemann {m : ℕ} (f : CKPolynomial m) : ckDirac (ckConjugateDirac f) = ckLaplacian f :=
  ckDirac_ckConjugateDirac f

/-- **[BDeSS09b, §2.2]**, p. 8: each monogenic function is harmonic. -/
theorem section_2_2_monogenic_harmonic {m : ℕ} {f : ClassicalAnalysis.EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : SmoothMonogenic f) : smoothLaplacian f = 0 :=
  hf.smoothLaplacian_eq_zero

/-- **[BDeSS09b, §2.2]**, p. 8: a harmonic function (`∂ₓ² h = 0`) splits as `h = f + x g` with `f`, `g`
monogenic, on a star-like open set. -/
theorem section_2_2_harmonic_split {m : ℕ} (hm : 0 < m) {Ω : Set (ClassicalAnalysis.EuclideanPoint m)} (hΩo : IsOpen Ω)
    (hΩ : StarConvex ℝ 0 Ω) {h : ClassicalAnalysis.EuclideanPoint m → EuclideanCliffordAlgebra m} (hh :
        CliffordSmoothOn h Ω) :
    (∀ y ∈ Ω, (smoothDirac^[2] h) y = 0) ↔
      ∃ g : ℕ → ClassicalAnalysis.EuclideanPoint m → EuclideanCliffordAlgebra m,
        (∀ j < 2, CliffordSmoothOn (g j) Ω ∧ ∀ y ∈ Ω, smoothDirac (g j) y = 0) ∧
        ∀ y ∈ Ω, h y = ∑ j ∈ Finset.range 2, posPow j (g j) y :=
  smoothDirac_iterate_eqOn_zero_iff hm hΩo hΩ 2 hh

/-- **[BDeSS09b, §2.2]**, p. 8: a real harmonic function `u` in `ℝ^{m+1}` is the real part of a
monogenic one, `u + V` with `V` vector-valued, on an open set containing with each `(x₀, x)` the
segment to `(0, x)`. -/
theorem section_2_2_real_part {n : ℕ} (hn : 2 ≤ n + 1) {Ω : Set (ℝ × ClassicalAnalysis.EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) p.1, (s, p.2) ∈ Ω) {u : ℝ ×
        ClassicalAnalysis.EuclideanPoint (n + 1) → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd (ckCoordinates (fun p => u p • (1 : EuclideanCliffordAlgebra (n + 1))) ∘
      ckSpaceEquiv (n + 1)) (ckSpaceEquiv (n + 1) ⁻¹' Ω)) :
    ∃ V : ℝ × ClassicalAnalysis.EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ p ∈ Ω, ∀ s : Finset (Fin (n + 1)), s.card ≠ 1 → euclideanCliffordCoordinateEquiv (n + 1) (V p) s = 0) ∧
      SmoothCKMonogenicOnNhd (fun p => u p • (1 : EuclideanCliffordAlgebra (n + 1)) + V p) Ω ∧
      ∀ p ∈ Ω, smoothCKTimeDerivative V p +
          smoothCKSpatialDirac (fun q => u q • (1 : EuclideanCliffordAlgebra (n + 1))) p = 0 ∧
        smoothCKSpatialDirac V p +
          smoothCKTimeDerivative (fun q => u q • (1 : EuclideanCliffordAlgebra (n + 1))) p = 0 :=
  exists_conjugateHarmonic_smooth_vector hn hΩ hseg hu

/-- **[BDeSS09b, §2.2]**, p. 8: if `F` is left monogenic, its conjugate `F̄ = F†` is right monogenic:
`F̄ ∂ₓ = −\overline{∂ₓ F}`. -/
theorem section_2_2_right_monogenic {m : ℕ} {h : ClassicalAnalysis.EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : ClassicalAnalysis.EuclideanPoint m} (hh : DifferentiableAt ℝ (cliffordCoordinates h) x) (h0 :
        smoothDirac h x = 0) :
    smoothRightDirac (fun y => cliffordConj (h y)) x = 0 := by
  rw [smoothRightDirac_cliffordConj hh, h0, map_zero, neg_zero]

/-- **[BDeSS09b, §2.2]**, p. 8: in spherical co-ordinates `x = rω`, `∂ₓ = ω(∂_r + Γ/r)`, at `x ≠ 0`. -/
theorem section_2_2_spherical {m : ℕ} (x : ClassicalAnalysis.EuclideanPoint m) (hx : x ≠ 0)
    {f : ClassicalAnalysis.EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : DifferentiableAt ℝ
        (cliffordCoordinates f) x) :
    smoothDirac f x = CliffordAlgebra.ι (euclideanQuadraticForm m) ((ClassicalAnalysis.euclideanNorm x)⁻¹ • x) *
      ((euclideanCliffordCoordinateEquiv m).symm (fderiv ℝ (cliffordCoordinates f) x
          ((ClassicalAnalysis.euclideanNorm x)⁻¹ • x)) + (ClassicalAnalysis.euclideanNorm x)⁻¹ • smoothAngular f x) :=
  smoothDirac_eq_ω_mul x hx hf

/-- **[BDeSS09b, §2.2]**, p. 8: the angular Dirac operator `Γ = −x ∧ ∂ₓ = −∑_{i<j} eᵢeⱼ Lᵢⱼ`,
`Lᵢⱼ = xᵢ∂ⱼ − xⱼ∂ᵢ`, as `−½ ∑_{i,j}`. -/
theorem section_2_2_angular {m : ℕ} (f : ClassicalAnalysis.EuclideanPoint m → EuclideanCliffordAlgebra m) (x
    : ClassicalAnalysis.EuclideanPoint m) :
    smoothAngular f x = -((1 / 2 : ℝ) • ∑ i, ∑ j,
      (CliffordAlgebra.ι (euclideanQuadraticForm m) (ClassicalAnalysis.standardBasisVector i) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) (ClassicalAnalysis.standardBasisVector j)) *
          smoothAngularPart i j f x) :=
  smoothAngular_eq_sum_smoothAngularPart f x

/-- **[BDeSS09b, §2.2]**, p. 8: the Euler operator `E = ∑ xᵢ ∂_{xᵢ}`, on Clifford polynomials. -/
theorem section_2_2_euler {m : ℕ} (f : CliffordPolynomial m) :
    polynomialEuler f = ∑ i, polynomialCoordinateMultiplication i (polynomialPartialDerivative i f) :=
  polynomialEuler_eq_sum f

/-- **[BDeSS09b, §2.2]**, p. 8: the homogeneous Clifford polynomials of degree `k` are eigenspaces of
the Euler operator, `E[R_k] = k R_k`. -/
theorem section_2_2_euler_eigen {m k : ℕ} {f : CliffordPolynomial m} (hf : f ∈ homogeneousCliffordSubmodule m k) :
    polynomialEuler f = k • f :=
  polynomialEuler_eq_nsmul_of_mem_homogeneous hf

/-- **[BDeSS09b, (2.3)]**, p. 8: every Clifford polynomial operator decomposes into homogeneous parts
`A = ∑ A_ℓ`, `A_ℓ[P_k] ⊂ P_{k+ℓ}`, determined by `[E, A_ℓ] = ℓA_ℓ`. -/
theorem equation_2_3 {m : ℕ} (A : Module.End ℝ (CliffordPolynomial m)) :
    ∃ Aℓ : ℤ → Module.End ℝ (CliffordPolynomial m),
      (∀ ℓ, polynomialEulerRealEnd m * Aℓ ℓ - Aℓ ℓ * polynomialEulerRealEnd m = ((ℓ : ℤ) : ℝ) • Aℓ ℓ) ∧
      (∀ ℓ k, ∀ v ∈ homogeneousCliffordRealSubmodule m k,
        Aℓ ℓ v ∈ ⨆ (j : ℕ) (_ : (j : ℤ) = k + ℓ), homogeneousCliffordRealSubmodule m j) ∧
      ∀ v, (Function.support fun ℓ => Aℓ ℓ v).Finite ∧ A v = ∑ᶠ ℓ, Aℓ ℓ v :=
  exists_homogeneous_decomposition A

/-- **[BDeSS09b, §2.2]**, p. 9: the algebra `D(ℂ_m)` generated by `eⱼ`, `xⱼ`, `∂_{xⱼ}` contains the
Dirac operator, the angular Dirac operator and the vector multiplication `f ↦ x f`. -/
theorem section_2_2_differential_operators {m : ℕ} :
    (∀ j, (schwartzDiracWeyl m).G j ∈ cliffordDiffOps m ∧ (schwartzDiracWeyl m).X j ∈ cliffordDiffOps m ∧
      (schwartzDiracWeyl m).D j ∈ cliffordDiffOps m) ∧
      (schwartzDiracWeyl m).dirac ∈ cliffordDiffOps m ∧ (schwartzDiracWeyl m).gamma ∈ cliffordDiffOps m ∧
      (schwartzDiracWeyl m).pos ∈ cliffordDiffOps m :=
  ⟨fun j => ⟨G_mem_cliffordDiffOps j, X_mem_cliffordDiffOps j, D_mem_cliffordDiffOps j⟩,
    dirac_mem_cliffordDiffOps, gamma_mem_cliffordDiffOps, pos_mem_cliffordDiffOps⟩

/-- **[BDeSS09b, (2.4)]**, p. 9: a real-analytic `f` on an open `Ω ⊆ ℝᵐ` has a monogenic CK extension
on an `x₀`-normal neighbourhood of `Ω`. -/
theorem equation_2_4_exists {m : ℕ} (hm : m ≠ 0) {f : ClassicalAnalysis.EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (ClassicalAnalysis.EuclideanPoint m)} (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ U, IsX0NormalNhd Ω U ∧ ∃ F : ℝ × ClassicalAnalysis.EuclideanPoint m → EuclideanCliffordAlgebra m,
      SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = f x :=
  exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq hm hΩ hf

/-- **[BDeSS09b, (2.4)]**, p. 9: the CK extension is unique on an `x₀`-normal neighbourhood. -/
theorem equation_2_4_unique {m : ℕ} (hm : 1 ≤ m) {Ω : Set (ClassicalAnalysis.EuclideanPoint m)} {U : Set (ℝ ×
    ClassicalAnalysis.EuclideanPoint m)}
    (hU : IsX0NormalNhd Ω U) {F₁ F₂ : ℝ × ClassicalAnalysis.EuclideanPoint m → EuclideanCliffordAlgebra m}
    (h₁ : SmoothCKMonogenicOnNhd F₁ U) (h₂ : SmoothCKMonogenicOnNhd F₂ U)
    (h : ∀ x ∈ Ω, F₁ (0, x) = F₂ (0, x)) : Set.EqOn F₁ F₂ U :=
  hU.eqOn_of_smoothCKMonogenicOnNhd hm h₁ h₂ h

/-- **[BDeSS09b, (2.4)]**, p. 9: `F(x₀, x) = ∑ₗ (−1)ˡ x₀ˡ/ℓ! ∂ₓˡ[f(x)] = exp(−x₀∂ₓ)[f(x)]` near
`x₀ = 0`, in coordinates. -/
theorem equation_2_4 {m : ℕ} (hm : m ≠ 0) {U : Set (ℝ × ClassicalAnalysis.EuclideanPoint m)} (hU : IsOpen U)
    {F : ℝ × ClassicalAnalysis.EuclideanPoint m → EuclideanCliffordAlgebra m} (hF : SmoothCKMonogenicOnNhd F U)
    {Ω : Set (ClassicalAnalysis.EuclideanPoint m)} (hΩ : IsOpen Ω) {f : ClassicalAnalysis.EuclideanPoint m →
        EuclideanCliffordAlgebra m}
    (hf : ∀ y ∈ Ω, F (0, y) = f y) {x : ClassicalAnalysis.EuclideanPoint m} (hx : x ∈ Ω) (hxU : ((0 : ℝ), x) ∈ U) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun k => (t ^ k / k.factorial) • euclideanCliffordCoordinateEquiv m ((fun g => -smoothDirac g)^[k] f x))
        (euclideanCliffordCoordinateEquiv m (F (t, x))) :=
  hasSum_iterate_neg_smoothDirac_of_smoothCKMonogenicOnNhd hm hU hF hΩ hf hx hxU

/-- **[BDeSS09b, §2.2]**, p. 9: the monogenic variables `zⱼ = xⱼ − x₀eⱼ`, the CK extensions of the
`xⱼ`. -/
theorem section_2_2_monogenic_variables {m : ℕ} (j : Fin m) (p : ℝ × ClassicalAnalysis.EuclideanPoint m) :
    ckRealize m (ckFueterVariable j) p =
        p.2 j • 1 - p.1 • CliffordAlgebra.ι (euclideanQuadraticForm m) (ClassicalAnalysis.standardBasisVector j) ∧
      ckDirac (ckFueterVariable j) = 0 ∧ ckFueterVariable j = ckExtension (CliffordPolynomial.coordinate j) :=
  ⟨ckRealize_ckFueterVariable j p, ckDirac_ckFueterVariable j, ckFueterVariable_eq_ckExtension_coordinate j⟩

/-- **[BDeSS09b, §2.2]**, p. 10: the CK-product of `zⱼ` and `zₖ` is `½(zⱼzₖ + zₖzⱼ)`, monogenic, the CK
extension of `xⱼxₖ`. -/
theorem section_2_2_ck_product {m : ℕ} (j k : Fin m) :
    ckFueterSymmetrized [j, k] = (2⁻¹ : ℝ) • (ckFueterVariable j * ckFueterVariable k +
        ckFueterVariable k * ckFueterVariable j) ∧
      ckDirac (ckFueterSymmetrized [j, k]) = 0 ∧
      ckFueterSymmetrized [j, k] = ckFueterMonomial 1 (ckWordExponent [j, k]) :=
  ⟨by simp [ckFueterSymmetrized, List.permutations], ckDirac_ckFueterSymmetrized _,
    ckFueterSymmetrized_eq_ckFueterMonomial _⟩

/-- **[BDeSS09b, §2.2]**, p. 10: `dim M⁺_ℓ(k) = (m + k − 2)!/((m − 2)! k!)`, as the real dimension
`2ᵐ C(m + k − 2, k)`. -/
theorem section_2_2_dim {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial m k) = 2 ^ m * (m + k - 2).choose k :=
  finrank_homogeneousMonogenic_closedForm hm k

/-- **[BDeSS09b, (2.5)]**, p. 10: `∂ₓ[xˢ P_k] = −s x^{s−1} P_k` for `s` even,
`−(s + 2k + m − 1) x^{s−1} P_k` for `s` odd (here at `s + 1`). -/
theorem equation_2_5 {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (s : ℕ) :
    polynomialDirac (polynomialPositionPower (s + 1) P) =
      -((if Even (s + 1) then ((s + 1 : ℕ) : ℝ) else ((s + 1 : ℕ) : ℝ) + 2 * k + m - 1) •
        polynomialPositionPower s P) :=
  polynomialDirac_polynomialPositionPower_succ hP hPm s

/-- **[BDeSS09b, §2.2]**, p. 10: `Γ[P_k] = −k P_k` for `P_k ∈ M⁺_ℓ(k)`. -/
theorem section_2_2_gamma {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) : polynomialAngular P = -(k : ℝ) • P :=
  polynomialAngular_of_homogeneous_monogenic hP hPm

/-- **[BDeSS09b, §2.2]**, p. 10: `M⁺_ℓ(k) ⊂ H(k)` and `M⁺_r(k) ⊂ H(k)`: left and right monogenic
polynomials are harmonic. -/
theorem section_2_2_monogenic_subset_harmonic {m : ℕ} (P : CliffordPolynomial m) :
    (PolynomialMonogenic P → PolynomialHarmonic P) ∧ (PolynomialRightMonogenic P → PolynomialHarmonic P) :=
  ⟨PolynomialMonogenic.polynomialHarmonic P, fun h => PolynomialRightMonogenic.polynomialHarmonic h⟩

/-- **[BDeSS09b, §2.2]**, pp. 10–11: `L₂(ℝᵐ, h(x) dV(x))` is a Hilbert Clifford-module with the
Clifford-valued inner product `⟨f, g⟩ = ∫ h f ḡ`, the axioms (i)–(iv), `(g, f) = \overline{(f, g)}`. -/
theorem section_2_2_hilbert_module {m : ℕ} (h : ClassicalAnalysis.EuclideanPoint m → ℝ≥0∞) :
    IsCliffordInner (cliffordL2Inner (n := m) ((volume : Measure (ClassicalAnalysis.EuclideanPoint m)).withDensity h)) ∧
      ∀ f g : CliffordL2 ((volume : Measure (ClassicalAnalysis.EuclideanPoint m)).withDensity h) m,
        cliffordL2Inner _ g f = cliffordConj (cliffordL2Inner _ f g) :=
  ⟨isCliffordInner_cliffordL2Inner _, cliffordL2Inner_comm _⟩

/-- **[BDeSS09b, Theorem 2.1]**, p. 11, the Clifford–Stokes theorem
`∫_{∂C} f dσₓ g = ∫_C [(f∂ₓ)g + f(∂ₓg)] dxₘ`, for `f, g ∈ C¹(Ω)` and `C ⊂ Ω` a ball. -/
theorem theorem_2_1 {n : ℕ} {c : ClassicalAnalysis.EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    {f g : ClassicalAnalysis.EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {Ω : Set
        (ClassicalAnalysis.EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hC : ClassicalAnalysis.euclideanClosedBall c R ⊆ Ω) (hf : CliffordContDiffOn 1 f Ω)
    (hg : CliffordContDiffOn 1 g Ω) :
    ballFluxMul c R f g = ∫ x in ClassicalAnalysis.euclideanBall c R,
      cliffordCoordinates (fun y => smoothRightDirac f y * g y + f y * smoothDirac g y) x :=
  ballFluxMul_eq_integral hR hΩ hC hf hg

/-- **[BDeSS09b, §2.2]**, p. 8: the Euler operator is `E = r∂_r`: in coordinates
`E f(x) = |x| ∂_r f(x)`, `∂_r` the derivative along `ω = x/|x|`, and `E f(x) = d/dt f(tx)|_{t=1}`. -/
theorem section_2_2_euler_radial {m : ℕ}
    {f : ClassicalAnalysis.EuclideanPoint m → EuclideanCliffordAlgebra m} {x : ClassicalAnalysis.EuclideanPoint m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) (hx : x ≠ 0) :
    euclideanCliffordCoordinateEquiv m (smoothEuler f x) = ClassicalAnalysis.euclideanNorm x •
        fderiv ℝ (cliffordCoordinates f) x ((ClassicalAnalysis.euclideanNorm x)⁻¹ • x) ∧
      HasDerivAt (fun t : ℝ => cliffordCoordinates f (t • x))
        (euclideanCliffordCoordinateEquiv m (smoothEuler f x)) 1 :=
  ⟨by rw [cliffordCoordinates_smoothEuler_apply hf, map_smul, smul_smul,
      mul_inv_cancel₀ (ClassicalAnalysis.euclideanNorm_ne_zero hx), one_smul],
    by rw [cliffordCoordinates_smoothEuler_apply hf]; exact DifferentiableAt.hasDerivAt_comp_smul_one hf⟩

/-- **[BDeSS09b, §2.2]**, p. 8: the Fischer inner product `⟨P, Q⟩ = P†(∂ₓ)[Q]|_{x=0}`: on real
polynomials `⟨p, q⟩ = (p(∂) q)(0)`, and for `P = ∑ e_S p_S`, `Q = ∑ e_T q_T`,
`⟨P, Q⟩ = ∑_{S,T} ē_S e_T (p_S(∂) q_T)(0)`. -/
theorem section_2_2_fischer {m : ℕ} (P Q : CliffordPolynomial m) :
    (∀ p q : MvPolynomial (Fin m) ℝ, fischerInner p q = MvPolynomial.constantCoeff (polyDiffOperator p q)) ∧
      cliffordFischerInner P Q = ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
        MvPolynomial.constantCoeff (polyDiffOperator (cliffordCoordinate m S P) (cliffordCoordinate m T Q)) •
          (cliffordConj (euclideanCliffordMonomial m S) * euclideanCliffordMonomial m T) := by
  refine ⟨fischerInner_eq_constantCoeff_polyDiffOperator, ?_⟩
  rw [cliffordFischerInner_eq_sum]; simp_rw [fischerInner_eq_constantCoeff_polyDiffOperator]

/-- **[BDeSS09b, §2.2]**, p. 9: the natural powers of `x` are not monogenic, `∂ₓ[x] = −m ≠ 0` and
`∂ₓ[x²] = −2x ≠ 0` (`m ≥ 1`). -/
theorem section_2_2_powers_not_monogenic {m : ℕ} (hm : 0 < m) :
    polynomialDirac (polynomialPosition (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m))) =
        -((m : ℝ) • CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) ∧
      polynomialDirac (polynomialPosition (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m))) ≠ 0 ∧
      polynomialDirac (polynomialPositionPower 2 (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m))) =
        -((2 : ℝ) • polynomialPosition (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m))) ∧
      polynomialDirac (polynomialPositionPower 2
        (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m))) ≠ 0 :=
  ⟨polynomialDirac_polynomialPosition_one, polynomialDirac_polynomialPosition_one_ne_zero hm,
    polynomialDirac_polynomialPositionPower_two_one, polynomialDirac_polynomialPositionPower_two_one_ne_zero hm⟩

/-- **[BDeSS09b, §2.2]**, p. 9: the paravector variable `x₀ + x` is not monogenic,
`(∂_{x₀} + ∂ₓ)(x₀ + ∑ eⱼxⱼ) ≠ 0`, `m ≥ 2`. -/
theorem section_2_2_paravector_not_monogenic {m : ℕ} (hm : 2 ≤ m) :
    ckDirac (ckParavectorField
      (fun v : Option (Fin m) => (MvPolynomial.X v : MvPolynomial (Option (Fin m)) ℝ))) ≠ 0 :=
  ckDirac_ckParavectorField_X_ne_zero hm

/-- **[BDeSS09b, §2.2]**, p. 9: the product of two monogenic functions is in general not monogenic:
`z₁ = x₁ − x₀e₁`, `z₂ = x₂ − x₀e₂` are monogenic, `z₁z₂` is not. -/
theorem section_2_2_product_not_monogenic :
    ckDirac (ckFueterVariable (0 : Fin 2)) = 0 ∧ ckDirac (ckFueterVariable (1 : Fin 2)) = 0 ∧
      ckDirac (ckFueterVariable (0 : Fin 2) * ckFueterVariable 1) ≠ 0 :=
  ckDirac_ckFueterVariable_mul_ne_zero

/-- **[BDeSS09b, §2.2]**, p. 11: the H-representation `H(s)f(x) = s f(s̄xs) s̄` is a representation of
`Spin(m)`: `H(st) = H(s)H(t)`, `H(1) = 1`, with `s̄xs = spinSandwich s̄ x`. -/
theorem section_2_2_h_representation {m : ℕ} (s t : spinGroup (euclideanQuadraticForm m))
    (f : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m) :
    spinHRep s f = (fun x => (s : EuclideanCliffordAlgebra m) * f (spinSandwich (star s) x) *
        star (s : EuclideanCliffordAlgebra m)) ∧
      spinHRep (s * t) f = spinHRep s (spinHRep t f) ∧ spinHRep 1 f = f :=
  ⟨rfl, spinHRep_mul s t f, spinHRep_one f⟩

/-- **[BDeSS09b, §2.2]**, p. 11: on `L²(ℝᵐ, dV(x))` (coordinates of `ℝ_{0,m}`) the H-representation
is represented by `x ↦ s f(s̄xs) s̄`, preserves the norm and is a representation. -/
theorem section_2_2_h_representation_L2 {m : ℕ} (s t : spinGroup (euclideanQuadraticForm m))
    (f : Lp (EuclideanSpace ℝ (Finset (Fin m))) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (spinHRepL2 s f =ᵐ[volume] fun x => spinConjIsometry s (f (spinSandwich (star s) x))) ∧
      ‖spinHRepL2 s f‖ = ‖f‖ ∧ spinHRepL2 (s * t) f = spinHRepL2 s (spinHRepL2 t f) ∧ spinHRepL2 1 f = f :=
  ⟨spinHRepL2_ae_eq s f, norm_spinHRepL2 s f, spinHRepL2_mul s t f, spinHRepL2_one f⟩

/-! ## §2.3: the Fourier transform and spherical harmonics -/

/-- **[BDeSS09b, (2.6)]**, p. 11: `𝓕[f](ξ) = (2π)^{−m/2} ∫ exp(−i⟨x, ξ⟩) f(x) dV(x)`, for `ℂ_m`-valued `f`. -/
theorem equation_2_6 {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (ξ : EuclideanSpace ℝ (Fin m)) :
    unitaryFourierIntegral f ξ = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) • ∫ x, Complex.exp (-(Complex.I * ⟪x, ξ⟫)) • f x := by
  simp [unitaryFourierIntegral]

/-- **[BDeSS09b, Proposition 2.1]**, p. 12: the Gaussian is an eigenfunction of the Fourier transform,
`𝓕[exp(−|x|²/2)](ξ) = exp(−|ξ|²/2)`. -/
theorem proposition_2_1 {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) :
    unitaryFourierIntegral (fun x : EuclideanSpace ℝ (Fin m) => ((Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ)) ξ =
      ((Real.exp (-(‖ξ‖ ^ 2) / 2) : ℝ) : ℂ) :=
  unitaryFourierIntegral_gaussian ξ

/-- **[BDeSS09b, Theorem 2.2]**, p. 12, the Parseval formula, for `f, g ∈ L¹ ∩ L²(ℝᵐ; ℂ_m)` where `𝓕`
is the integral: `⟨f, g⟩ = ⟨𝓕[f], 𝓕[g]⟩`, `⟨f, g⟩ = ∫ f† g`, and `‖f‖₂ = ‖𝓕[f]‖₂`. -/
theorem theorem_2_2 {m : ℕ} {f g : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hfm : Measurable f)
    (hf1 : Integrable f) (hf2 : MemLp f 2) (hgm : Measurable g) (hg1 : Integrable g) (hg2 : MemLp g 2) :
    ∫ x, cliffordPairingC m (f x) (g x) =
        ∫ ξ, cliffordPairingC m ((2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat f ξ)
          ((2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat g ξ) ∧
      ∫ x, ‖f x‖ ^ 2 = ∫ ξ, ‖(2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat f ξ‖ ^ 2 :=
  ⟨integral_cliffordPairingC_eq_normalizedCliffordHat hfm hf1 hf2 hgm hg1 hg2,
    integral_norm_sq_eq_normalizedCliffordHat hfm hf1 hf2⟩

/-- **[BDeSS09b, Theorem 2.2]**, p. 12: `𝓕` is an isometry of `L²(ℝᵐ, dV(x))`:
`(f, g) = (𝓕[f], 𝓕[g])` and `‖f‖₂ = ‖𝓕[f]‖₂`. -/
theorem theorem_2_2_L2 {m : ℕ}
    (f g : Lp (CliffordCoordVec m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    inner ℂ (unitaryFourierL2 _ _ f) (unitaryFourierL2 _ _ g) = inner ℂ f g ∧
      ‖unitaryFourierL2 _ _ f‖ = ‖f‖ :=
  ⟨(unitaryFourierL2 _ _).inner_map_map f g, (unitaryFourierL2 _ _).norm_map f⟩

/-- **[BDeSS09b, Proposition 2.2 (i)]**, p. 12, the multiplication rule `𝓕[x f(x)](ξ) = i∂_ξ 𝓕[f](ξ)`,
for `f` and `|x||f|` integrable. -/
theorem proposition_2_2_i {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf : Integrable f)
    (hxf : Integrable fun x => ‖x‖ * ‖f x‖) (ξ : EuclideanSpace ℝ (Fin m)) :
    (2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat (fun x => cliffordCoordMul (cliffordVecCL m x) (f x)) ξ =
      Complex.I • diracC m (fun ξ => (2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat f ξ) ξ :=
  normalizedCliffordHat_cliffordVecCL_mul hf hxf ξ

/-- **[BDeSS09b, Proposition 2.2 (ii)]**, p. 12, the differentiation rule `𝓕[∂ₓ f](ξ) = iξ 𝓕[f](ξ)`, for
`f` differentiable off the origin with `f`, `∂ⱼf` and `|x|^{−1}|f|` (near `0`) integrable. -/
theorem proposition_2_2_ii {m : ℕ} (hm : 0 < m) {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m}
    (hdiff : ∀ x ≠ 0, DifferentiableAt ℝ f x) (hint : Integrable f)
    (hint' : ∀ j : Fin m, Integrable fun x => fderiv ℝ f x (EuclideanSpace.single j 1))
    (h0 : IntegrableOn (fun x => ‖x‖⁻¹ * ‖f x‖) (Metric.ball 0 1)) (ξ : EuclideanSpace ℝ (Fin m)) :
    (2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat (diracC m f) ξ =
      Complex.I • cliffordCoordMul (cliffordVecCL m ξ) ((2 * π) ^ (-((m : ℝ) / 2)) • cliffordHat f ξ) :=
  normalizedCliffordHat_diracC hm hdiff hint hint' h0 ξ

/-- **[BDeSS09b, Theorem 2.3]**, p. 12, the Funk–Hecke theorem on the unit sphere:
`∫_{S^{m−1}} f(t_η) S_k(ω) dS(ω) = A_{m−1} (∫_{−1}^{1} f(t)(1 − t²)^{(m−3)/2} P_{k,m}(t) dt) S_k(η)`,
`A_{m−1} = 2π^{(m−1)/2}/Γ((m − 1)/2)`, `m ≥ 2`. -/
theorem theorem_2_3 {m : ℕ} (hm : 2 ≤ m) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) {k : ℕ}
    {p : MvPolynomial (Fin m) ℝ} (hp : p ∈ ClassicalAnalysis.scalarHarmonicSubmodule m k) (η :
        ClassicalAnalysis.unitSphere m) :
    ∫ ω : ClassicalAnalysis.unitSphere m, f ⟪(ω : EuclideanSpace ℝ (Fin m)), (η : EuclideanSpace ℝ (Fin m))⟫ *
        MvPolynomial.eval (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin m))) p ∂ClassicalAnalysis.sphereMeasure m =
      2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2) *
        MvPolynomial.eval (WithLp.ofLp (η : EuclideanSpace ℝ (Fin m))) p *
        ∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t :=
  integral_sphere_comp_inner_mul_solidHarmonic hm hf hp η

/-- **[BDeSS09b, Theorem 2.3]**, p. 12: `A_{m−1} = 2π^{(m−1)/2}/Γ((m − 1)/2)` is the area of `S^{m−2}`. -/
theorem theorem_2_3_area (m : ℕ) :
    (ClassicalAnalysis.sphereMeasure (m - 1)).real univ = 2 * √π ^ (m - 1) / Gamma (((m - 1 : ℕ) : ℝ) / 2) :=
  ClassicalAnalysis.sphereMeasure_real_univ_eq_two_mul

/-- **[BDeSS09b, Theorem 2.4]**, p. 12, the Funk–Hecke theorem in space:
`∫ g(r) f(t_η) S_k(ω) dV = A_{m−1} (∫₀^∞ g(r) r^{m−1} dr) (∫_{−1}^{1} f(t)(1 − t²)^{(m−3)/2} P_{k,m}(t) dt) S_k(η)`. -/
theorem theorem_2_4 {m : ℕ} (hm : 2 ≤ m) {g : ℝ → ℝ} (hg : IntegrableOn (fun r => r ^ (m - 1) * g r) (Ioi 0))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) {k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ∈ ClassicalAnalysis.scalarHarmonicSubmodule m k) {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) :
    ∫ x : EuclideanSpace ℝ (Fin m), g ‖x‖ * f (⟪x, η⟫ / ‖x‖) * (MvPolynomial.eval (WithLp.ofLp x) p / ‖x‖ ^ k) =
      2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2) * (∫ r in Ioi (0 : ℝ), g r * r ^ (m - 1)) *
        (∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) *
          MvPolynomial.eval (WithLp.ofLp η) p :=
  integral_funkHecke_space hm hg hf hp hη

/-- **[BDeSS09b, §2.3]**, p. 12: the Legendre polynomials are even or odd according to the parity of `k`. -/
theorem section_2_3_legendre_parity (m k : ℕ) (t : ℝ) :
    (legendreSpace m k).eval (-t) = (-1) ^ k * (legendreSpace m k).eval t :=
  legendreSpace_eval_neg m k t

/-- **[BDeSS09b, Corollary 2.1]**, p. 13: the integral of Theorem 2.4 is zero whenever `f` is odd and `k`
even, or `f` is even and `k` odd. -/
theorem corollary_2_1 {m : ℕ} (hm : 2 ≤ m) {g : ℝ → ℝ} (hg : IntegrableOn (fun r => r ^ (m - 1) * g r) (Ioi 0))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) {k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ∈ ClassicalAnalysis.scalarHarmonicSubmodule m k) {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1)
    (hpar : ((∀ t, f (-t) = -f t) ∧ Even k) ∨ ((∀ t, f (-t) = f t) ∧ Odd k)) :
    ∫ x : EuclideanSpace ℝ (Fin m), g ‖x‖ * f (⟪x, η⟫ / ‖x‖) * (MvPolynomial.eval (WithLp.ofLp x) p / ‖x‖ ^ k) = 0 :=
  integral_funkHecke_space_eq_zero hm hg hf hp hη hpar

/-- **[BDeSS09b, Proposition 2.3]**, p. 13: for `r, ρ > 0`,
`∫_{S^{m−1}} exp(−irρ⟨ω, η⟩) S_k(ω) dS(ω) = (−i)ᵏ (2π)^{m/2} S_k(η) (ρr)^{1−m/2} J_{k+m/2−1}(ρr)`. -/
theorem proposition_2_3 {m : ℕ} (hm : 2 ≤ m) {k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ∈ ClassicalAnalysis.scalarHarmonicSubmodule m k) (η : ClassicalAnalysis.unitSphere m) {r ρ : ℝ}
        (hr : 0 < r) (hρ : 0 < ρ) :
    ∫ ω : ClassicalAnalysis.unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : EuclideanSpace ℝ (Fin m)),
        (η : EuclideanSpace ℝ (Fin m))⟫))) *
        (MvPolynomial.eval (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin m))) p : ℂ) ∂ClassicalAnalysis.sphereMeasure m =
      (-Complex.I) ^ k * (((2 * π) ^ ((m : ℝ) / 2) * MvPolynomial.eval (WithLp.ofLp (η : EuclideanSpace ℝ (Fin m))) p *
        (ρ * r) ^ (1 - (m : ℝ) / 2) * besselJ (k + (m : ℝ) / 2 - 1) (ρ * r) : ℝ) : ℂ) :=
  integral_sphere_cexp_neg_inner_mul_solidHarmonic hm hp η hr hρ

/-- **[BDeSS09b, proof of Proposition 2.3]**, p. 13: the Funk–Hecke theorem gives
`∫_{S^{m−1}} exp(−irρ⟨ω, η⟩) S_k(ω) dS(ω) = A_{m−1} S_k(η) ∫_{−1}^{1} exp(−irρt)(1 − t²)^{(m−3)/2} P_{k,m}(t) dt`. -/
theorem proposition_2_3_funk_hecke {m : ℕ} (hm : 2 ≤ m) {k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ∈ ClassicalAnalysis.scalarHarmonicSubmodule m k) (η : ClassicalAnalysis.unitSphere m) (r ρ : ℝ) :
    ∫ ω : ClassicalAnalysis.unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : EuclideanSpace ℝ (Fin m)),
        (η : EuclideanSpace ℝ (Fin m))⟫))) *
        (MvPolynomial.eval (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin m))) p : ℂ) ∂ClassicalAnalysis.sphereMeasure m =
      ((2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2) *
        MvPolynomial.eval (WithLp.ofLp (η : EuclideanSpace ℝ (Fin m))) p : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (-(Complex.I * (r * ρ * t))) *
          (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t : ℝ) : ℂ) :=
  integral_sphere_cexp_neg_inner_mul_solidHarmonic_eq_legendre hm hp η r ρ

/-- **[BDeSS09b, (2.7)]**, p. 13: `P_{k,m}(t) = k!(m − 3)!/(k + m − 3)! C_k^{(m−2)/2}(t)`, `m ≥ 3`. -/
theorem equation_2_7 {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (t : ℝ) :
    (legendreSpace m k).eval t = ((k.factorial * (m - 3).factorial : ℕ) : ℝ) /
      ((k + m - 3).factorial : ℝ) * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t :=
  legendreSpace_eval hm k t

/-- **[BDeSS09b, proof of Proposition 2.3]**, p. 13: `C_k^λ(−x) = (−1)ᵏ C_k^λ(x)`. -/
theorem proposition_2_3_gegenbauer_parity (μ : ℝ) (k : ℕ) (t : ℝ) :
    (gegenbauerPolynomial μ k).eval (-t) = (-1) ^ k * (gegenbauerPolynomial μ k).eval t :=
  gegenbauerPolynomial_eval_neg μ k t

/-- **[BDeSS09b, (2.8)]**, p. 13:
`∫_{S^{m−1}} exp(−irρ⟨ω, η⟩) S_k(ω) dS(ω) = (−1)ᵏ A_{m−1} S_k(η) ∫_{−1}^{1} exp(irρt)(1 − t²)^{(m−3)/2}
P_{k,m}(t) dt`. -/
theorem equation_2_8 {m : ℕ} (hm : 2 ≤ m) {k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ∈ ClassicalAnalysis.scalarHarmonicSubmodule m k) (η : ClassicalAnalysis.unitSphere m) (r ρ : ℝ) :
    ∫ ω : ClassicalAnalysis.unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : EuclideanSpace ℝ (Fin m)),
        (η : EuclideanSpace ℝ (Fin m))⟫))) *
        (MvPolynomial.eval (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin m))) p : ℂ) ∂ClassicalAnalysis.sphereMeasure m =
      (-1) ^ k * ((2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2) *
        MvPolynomial.eval (WithLp.ofLp (η : EuclideanSpace ℝ (Fin m))) p : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * (r * ρ * t)) *
          (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t : ℝ) : ℂ) :=
  integral_sphere_cexp_neg_inner_mul_solidHarmonic_eq_neg_one_pow hm hp η r ρ

/-- **[BDeSS09b, proof of Proposition 2.3]**, p. 13, Hochstadt's integral: for `r, ρ > 0`,
`∫_{−1}^{1} exp(irρt)(1 − t²)^{(m−3)/2} P_{k,m}(t) dt = iᵏ 2^{m/2−1} √π Γ((m − 1)/2) (ρr)^{1−m/2} J_{k+m/2−1}(ρr)`. -/
theorem proposition_2_3_hochstadt {m : ℕ} (hm : 2 ≤ m) (k : ℕ) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * (r * ρ * t)) *
        (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t : ℝ) : ℂ) =
      Complex.I ^ k * ((2 ^ ((m : ℝ) / 2 - 1) * √π * Gamma (((m : ℝ) - 1) / 2) *
        (ρ * r) ^ (1 - (m : ℝ) / 2) * besselJ (k + (m : ℝ) / 2 - 1) (ρ * r) : ℝ) : ℂ) :=
  integral_cexp_mul_legendreSpace hm k hr hρ

/-- **[BDeSS09b, proof of Proposition 2.3]**, p. 13, (2.8) after Hochstadt's integral:
`∫_{S^{m−1}} exp(−irρ⟨ω, η⟩) S_k(ω) dS(ω) = (−i)ᵏ 2^{m/2−1} √π Γ((m − 1)/2) A_{m−1} S_k(η) (ρr)^{1−m/2}
J_{k+m/2−1}(ρr)`. -/
theorem proposition_2_3_combined {m : ℕ} (hm : 2 ≤ m) {k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ∈ ClassicalAnalysis.scalarHarmonicSubmodule m k) (η : ClassicalAnalysis.unitSphere m) {r ρ : ℝ}
        (hr : 0 < r) (hρ : 0 < ρ) :
    ∫ ω : ClassicalAnalysis.unitSphere m, Complex.exp (-(Complex.I * (r * ρ * ⟪(ω : EuclideanSpace ℝ (Fin m)),
        (η : EuclideanSpace ℝ (Fin m))⟫))) *
        (MvPolynomial.eval (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin m))) p : ℂ) ∂ClassicalAnalysis.sphereMeasure m =
      (-Complex.I) ^ k * ((2 ^ ((m : ℝ) / 2 - 1) * √π * Gamma (((m : ℝ) - 1) / 2) *
        (2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2)) *
        MvPolynomial.eval (WithLp.ofLp (η : EuclideanSpace ℝ (Fin m))) p *
        (ρ * r) ^ (1 - (m : ℝ) / 2) * besselJ (k + (m : ℝ) / 2 - 1) (ρ * r) : ℝ) : ℂ) := by
  rw [integral_sphere_cexp_neg_inner_mul_solidHarmonic_eq_neg_one_pow hm hp η r ρ,
    integral_cexp_mul_legendreSpace hm k hr hρ, neg_pow]
  push_cast; ring

/-- **[BDeSS09b, Proposition 2.4]**, p. 14: for `S_k ∈ H(k)`,
`S_k(∂ₓ)[exp(−|x|²/2)] = (−1)ᵏ S_k(x) exp(−|x|²/2)`. -/
theorem proposition_2_4 {m k : ℕ} {S : MvPolynomial (Fin m) ℝ} (hS : S.IsHomogeneous k)
    (hH : ClassicalAnalysis.ScalarHarmonic S) (x : ClassicalAnalysis.EuclideanPoint m) :
    ClassicalAnalysis.scalarPolynomialDiffOp S ClassicalAnalysis.gaussian x = (-1) ^ k * MvPolynomial.eval x
        S * ClassicalAnalysis.gaussian x :=
  ClassicalAnalysis.scalarPolynomialDiffOp_gaussian_of_harmonic hS hH x

/-- **[BDeSS09b, proof of Proposition 2.4]**, p. 14, first display, with `𝓕 = (2π)^{−m/2} ∫`:
`𝓕[S_k(x) exp(−|x|²/2)](ξ) = iᵏ S_k(∂_ξ) exp(−|ξ|²/2)`, here
`∫ exp(−i⟨x, ξ⟩) S_k(x) exp(−|x|²/2) dx = iᵏ (2π)^{m/2} S_k(∂_ξ) exp(−|ξ|²/2)`. -/
theorem proposition_2_4_fourier {m k : ℕ} (hm : 0 < m) {S : MvPolynomial (Fin m) ℝ}
    (hS : S.IsHomogeneous k) (hH : ClassicalAnalysis.ScalarHarmonic S) (y : EuclideanSpace ℝ (Fin m)) :
    ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, y⟫)) *
        ((ClassicalAnalysis.polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) =
      Complex.I ^ k * (((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
        ((ClassicalAnalysis.scalarPolynomialDiffOp S ClassicalAnalysis.gaussian (WithLp.ofLp y) : ℝ) : ℂ) :=
  integral_cexp_mul_polyEval_gaussian_eq_scalarPolynomialDiffOp hm hS hH y

/-- **[BDeSS09b, proof of Proposition 2.4]**, p. 14, second display:
`S_k(∂_ξ) exp(−|ξ|²/2) = (−i)ᵏ 𝓕[S_k(x) exp(−|x|²/2)](ξ)`, with `𝓕 = (2π)^{−m/2} ∫` written out. -/
theorem proposition_2_4_inverse {m k : ℕ} (hm : 0 < m) {S : MvPolynomial (Fin m) ℝ}
    (hS : S.IsHomogeneous k) (hH : ClassicalAnalysis.ScalarHarmonic S) (y : EuclideanSpace ℝ (Fin m)) :
    ((ClassicalAnalysis.scalarPolynomialDiffOp S ClassicalAnalysis.gaussian (WithLp.ofLp y) : ℝ) : ℂ) =
      1 / (Complex.I ^ k * (((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ)) *
        ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, y⟫)) *
          ((ClassicalAnalysis.polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) :=
  scalarPolynomialDiffOp_eq_integral_cexp hm hS hH y

/-- **[BDeSS09b, proof of Proposition 2.4]**, p. 14, in spherical co-ordinates `x = rω`, `ξ = ρη`,
with `𝓕 = (2π)^{−m/2} ∫` written out:
`∫ exp(−i⟨x, ξ⟩) S_k(x) exp(−|x|²/2) dx = ∫₀^∞ r^{k+m−1} exp(−r²/2) ∫_{S^{m−1}} exp(−irρ⟨ω, η⟩) S_k(ω) dS(ω) dr`. -/
theorem proposition_2_4_polar {m : ℕ} (hm : 0 < m) {k : ℕ} {S : MvPolynomial (Fin m) ℝ} (hS : S.IsHomogeneous k)
    (ρ : ℝ) (η : ClassicalAnalysis.unitSphere m) :
    ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, ρ • (η : EuclideanSpace ℝ (Fin m))⟫)) *
        ((ClassicalAnalysis.polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) =
      ∫ r in Ioi (0 : ℝ), ((r ^ (k + m - 1) * Real.exp (-r ^ 2 / 2) : ℝ) : ℂ) *
        ∫ ω : ClassicalAnalysis.unitSphere m, Complex.exp (-(Complex.I * (r * ρ *
          ⟪(ω : EuclideanSpace ℝ (Fin m)), (η : EuclideanSpace ℝ (Fin m))⟫))) *
          (MvPolynomial.eval (WithLp.ofLp (ω : EuclideanSpace ℝ (Fin m))) S : ℂ) ∂ClassicalAnalysis.sphereMeasure m :=
  integral_cexp_mul_polyEval_gaussian_polar hm hS ρ η

/-- **[BDeSS09b, proof of Proposition 2.4]**, p. 14, after Proposition 2.3:
`𝓕[S_k(x) exp(−|x|²/2)](ξ) = (−i)ᵏ ρ^{1−m/2} S_k(η) ∫₀^∞ r^{k+m/2} J_{k+m/2−1}(ρr) exp(−r²/2) dr`, here with
`𝓕 = (2π)^{−m/2} ∫` written out, `m ≥ 2`, `ρ > 0`. -/
theorem proposition_2_4_bessel_display {m : ℕ} (hm : 2 ≤ m) {k : ℕ} {S : MvPolynomial (Fin m) ℝ}
    (hS : S ∈ ClassicalAnalysis.scalarHarmonicSubmodule m k) {ρ : ℝ} (hρ : 0 < ρ)
    (η : ClassicalAnalysis.unitSphere m) :
    ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, ρ • (η : EuclideanSpace ℝ (Fin m))⟫)) *
        ((ClassicalAnalysis.polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) =
      (-Complex.I) ^ k * (((2 * π) ^ ((m : ℝ) / 2) * ρ ^ (1 - (m : ℝ) / 2) *
        MvPolynomial.eval (WithLp.ofLp (η : EuclideanSpace ℝ (Fin m))) S : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ), ((r ^ ((k : ℝ) + m / 2) * besselJ (k + (m : ℝ) / 2 - 1) (ρ * r) *
          Real.exp (-r ^ 2 / 2) : ℝ) : ℂ) :=
  integral_cexp_mul_polyEval_gaussian_bessel hm hS hρ η

/-- **[BDeSS09b, proof of Proposition 2.4]**, p. 14, from the theory of Bessel functions:
`∫₀^∞ r^{k+m/2} J_{k+m/2−1}(ρr) exp(−r²/2) dr = ρ^{k+m/2−1} exp(−ρ²/2)`, `ρ > 0`. -/
theorem proposition_2_4_bessel {m : ℕ} (hm : 0 < m) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ r in Ioi (0 : ℝ), r ^ ((k : ℝ) + m / 2) * besselJ (k + m / 2 - 1) (ρ * r) * Real.exp (-r ^ 2 / 2) =
      ρ ^ ((k : ℝ) + m / 2 - 1) * Real.exp (-ρ ^ 2 / 2) := by
  have h := integral_rpow_mul_besselJ_mul_exp_neg_sq_half (ν := k + m / 2 - 1)
    (by linarith [(Nat.cast_pos (α := ℝ)).2 hm, (k.cast_nonneg : (0 : ℝ) ≤ k)]) hρ
  rwa [sub_add_cancel] at h

/-- **[BDeSS09b, proof of Proposition 2.4]**, p. 14, last display:
`𝓕[S_k(x) exp(−|x|²/2)](ξ) = (−i)ᵏ S_k(ξ) exp(−|ξ|²/2)`, here
`∫ exp(−i⟨x, ξ⟩) S_k(x) exp(−|x|²/2) dx = (−i)ᵏ (2π)^{m/2} S_k(ξ) exp(−|ξ|²/2)`. -/
theorem proposition_2_4_fourier_last {m k : ℕ} (hm : 0 < m) {S : MvPolynomial (Fin m) ℝ}
    (hS : S.IsHomogeneous k) (hH : ClassicalAnalysis.ScalarHarmonic S) (y : EuclideanSpace ℝ (Fin m)) :
    ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ⟪x, y⟫)) *
        ((ClassicalAnalysis.polyEval S x * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) =
      (-Complex.I) ^ k * (((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
        ((ClassicalAnalysis.polyEval S y * Real.exp (-(‖y‖ ^ 2) / 2) : ℝ) : ℂ) :=
  integral_cexp_mul_polyEval_gaussian hm hS hH y

/-! ## §2.4: the generalized Clifford–Hermite polynomials -/

/-- **[BDeSS09b, §2.4]**, p. 14: the Rodrigues formula `Heₙ(x) = (−1)ⁿ e^{x²/2} dⁿ/dxⁿ e^{−x²/2}`. -/
theorem section_2_4_he_rodrigues (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite n) =
      (-1 : ℝ) ^ n * deriv^[n] (fun y => Real.exp (-(y ^ 2 / 2))) x * Real.exp (x ^ 2 / 2) :=
  Polynomial.hermite_eq_deriv_gaussian' n x

/-- **[BDeSS09b, §2.4]**, p. 14: `∫ e^{−x²/2} Heₙ Heₙ' dx = n! √(2π) δ_{n,n'}`. -/
theorem section_2_4_he_orthogonality (n n' : ℕ) :
    ∫ x, Polynomial.aeval x (Polynomial.hermite n) * Polynomial.aeval x (Polynomial.hermite n') *
        Real.exp (-(x ^ 2) / 2) = if n = n' then √(2 * π) * n'.factorial else 0 :=
  integral_aeval_hermite_mul_aeval_hermite_mul_exp n n'

/-- **[BDeSS09b, §2.4]**, p. 14: the `Heₙ` constitute an orthogonal basis of `L²(ℝ, e^{−x²/2} dx)`:
the `Heₙ/√n!` are a Hilbert basis of `L²(γ)`, `γ` the standard Gaussian measure. -/
theorem section_2_4_he_basis :
    ⇑hermiteGaussHilbertBasis = fun n => (√(n.factorial : ℝ))⁻¹ • hermiteGaussLp n :=
  coe_hermiteGaussHilbertBasis

/-- **[BDeSS09b, §2.4]**, p. 15: the recurrence `He_{n+1}(x) = x Heₙ(x) − (d/dx) Heₙ(x)`. -/
theorem section_2_4_he_recurrence (n : ℕ) :
    Polynomial.hermite (n + 1) = Polynomial.X * Polynomial.hermite n -
      Polynomial.derivative (Polynomial.hermite n) :=
  Polynomial.hermite_succ n

/-- **[BDeSS09b, §2.4]**, p. 15: `Heₙ(−x) = (−1)ⁿ Heₙ(x)`. -/
theorem section_2_4_he_parity (n : ℕ) (t : ℝ) :
    Polynomial.aeval (-t) (Polynomial.hermite n) = (-1) ^ n * Polynomial.aeval t (Polynomial.hermite n) :=
  aeval_neg_hermite n t

/-- **[BDeSS09b, §2.4.1]**, p. 15: the CK extension `G*` of `exp(−|x|²/2) P_k(x)` exists, is unique,
and is `G*(x₀, x) = exp(−|x|²/2) ∑ₗ x₀ˡ/ℓ! H_{ℓ,k}(x) P_k(x)`, `m ≥ 1`. -/
theorem section_2_4_1_generating {m : ℕ} (hm : 1 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    ∃! F : ℝ × ClassicalAnalysis.EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F univ ∧
      (∀ x, F (0, x) = ClassicalAnalysis.gaussian x • cliffordPolynomialRealize m P x) ∧
      ∀ p : ℝ × ClassicalAnalysis.EuclideanPoint m, HasSum (fun s => (p.1 ^ s / s.factorial) •
        euclideanCliffordCoordinateEquiv m (ClassicalAnalysis.gaussian p.2 • cliffordPolynomialRealize m
          (cliffordHermite s P) p.2))
        (euclideanCliffordCoordinateEquiv m (F p)) :=
  existsUnique_ckExtension_gaussian hm hP

/-- **[BDeSS09b, (2.9)]**, p. 15: `H_{ℓ+1,k} P_k = (x − ∂ₓ)[H_{ℓ,k} P_k]`. -/
theorem equation_2_9 {m : ℕ} (ℓ : ℕ) (P : CliffordPolynomial m) :
    cliffordHermite (ℓ + 1) P = polynomialPosition (cliffordHermite ℓ P) - polynomialDirac (cliffordHermite ℓ P) :=
  cliffordHermite_succ ℓ P

/-- **[BDeSS09b, §2.4.1]**, p. 15: `H_{2ℓ+1,k} = (x − ∂ₓ)[H_{2ℓ,k}]`. -/
theorem section_2_4_1_recurrence_odd {m : ℕ} (k n : ℕ) :
    (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y * cliffordHermiteRadial m k (2 * n) y -
      smoothDirac (cliffordHermiteRadial m k (2 * n)) y) = cliffordHermiteRadial m k (2 * n + 1) :=
  ι_mul_cliffordHermiteRadial_sub_smoothDirac k n

/-- **[BDeSS09b, §2.4.1]**, p. 15: `H_{2ℓ+2,k} = (x − ∂ₓ)[H_{2ℓ+1,k}] − 2k (x/|x|²) H_{2ℓ+1,k}`, `x ≠ 0`. -/
theorem section_2_4_1_recurrence_even {m : ℕ} {y : ClassicalAnalysis.EuclideanPoint m} (hy : y ≠ 0) (k n : ℕ) :
    cliffordHermiteRadial m k (2 * n + 2) y =
      CliffordAlgebra.ι (euclideanQuadraticForm m) y * cliffordHermiteRadial m k (2 * n + 1) y -
        smoothDirac (cliffordHermiteRadial m k (2 * n + 1)) y -
          (2 * (k : ℝ)) • (((ClassicalAnalysis.euclideanNormSq y)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) y) *
            cliffordHermiteRadial m k (2 * n + 1) y) :=
  cliffordHermiteRadial_two_mul_add_two_eq_sub hy k n

/-- **[BDeSS09b, §2.4.1]**, p. 15: `H_{0,k} = 1`, `H_{2,k} = x² + 2k + m`,
`H_{4,k} = x⁴ + 2(2k + m + 2)x² + (2k + m)(2k + m + 2)`. -/
theorem section_2_4_1_examples_even {m : ℕ} (k : ℕ) (x : ClassicalAnalysis.EuclideanPoint m) :
    cliffordHermiteRadial m k 0 x = 1 ∧
      cliffordHermiteRadial m k 2 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 2 + (2 * (k : ℝ) + m) • 1 ∧
      cliffordHermiteRadial m k 4 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 4 +
        (2 * (2 * (k : ℝ) + m + 2)) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 2 +
          ((2 * (k : ℝ) + m) * (2 * k + m + 2)) • 1 :=
  cliffordHermiteRadial_even_le_four k x

/-- **[BDeSS09b, §2.4.1]**, p. 15: `H_{1,k} = x`, `H_{3,k} = x³ + (2k + m + 2)x`,
`H_{5,k} = x⁵ + 2(2k + m + 4)x³ + (2k + m + 4)(2k + m + 2)x`. -/
theorem section_2_4_1_examples_odd {m : ℕ} (k : ℕ) (x : ClassicalAnalysis.EuclideanPoint m) :
    cliffordHermiteRadial m k 1 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x ∧
      cliffordHermiteRadial m k 3 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 3 +
        (2 * (k : ℝ) + m + 2) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ∧
      cliffordHermiteRadial m k 5 x = CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        (CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 4 +
          (2 * (2 * (k : ℝ) + m + 4)) • CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ 2 +
          ((2 * (k : ℝ) + m + 2) * (2 * k + m + 4)) • 1) :=
  ⟨(cliffordHermiteRadial_odd_le_five k x).2.1, cliffordHermiteRadial_three k x,
    (cliffordHermiteRadial_odd_le_five k x).2.2.2.2.2⟩

/-- **[BDeSS09b, §2.4.1]**, p. 15: `H_{2,k} = −|x|² + 2k + m` and `H_{3,k} = x(−|x|² + 2k + m + 2)`. -/
theorem section_2_4_1_examples_norm {m : ℕ} (k : ℕ) (x : ClassicalAnalysis.EuclideanPoint m) :
    cliffordHermiteRadial m k 2 x = (-ClassicalAnalysis.euclideanNormSq x + 2 * k + m) • 1 ∧
      cliffordHermiteRadial m k 3 x =
        CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          ((-ClassicalAnalysis.euclideanNormSq x + 2 * k + m + 2) • 1) := by
  rw [(cliffordHermiteRadial_even_le_four k x).2.1, (cliffordHermiteRadial_odd_le_five k x).2.2.2.1, pow_two,
    ι_mul_ι_self]
  exact ⟨by module, by congr 1; module⟩

/-- **[BDeSS09b, §2.4.1]**, p. 15: `H_{ℓ,k}` does not depend on the choice of `P_k`, only on `k`:
`H_{ℓ,k} P_k = h(x) P_k` with `h` the radial Hermite polynomial of `ℝ^{m+2k}`. -/
theorem section_2_4_1_independent {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    cliffordHermite s P = Polynomial.aeval (polynomialPositionLinearMap (n := m))
        (ClassicalAnalysis.hermiteRadial (m + 2 * k) s) P :=
  cliffordHermite_eq_aeval_hermiteRadial hP hPm s

/-- **[BDeSS09b, §2.4.1]**, p. 15: `H_{ℓ,k}` is of degree `ℓ` in `x` with real coefficients depending
on `k`. -/
theorem section_2_4_1_degree {m : ℕ} (k n : ℕ) (x : ClassicalAnalysis.EuclideanPoint m) :
    cliffordHermiteRadial m k n x =
        Polynomial.aeval (CliffordAlgebra.ι (euclideanQuadraticForm m) x) (ClassicalAnalysis.hermiteRadial (m
          + 2 * k) n) ∧
      (ClassicalAnalysis.hermiteRadial (m + 2 * k) n).coeff n = 1 ∧ (ClassicalAnalysis.hermiteRadial (m + 2 *
        k) n).natDegree ≤ n :=
  ⟨rfl, coeff_hermiteRadial_self (m + 2 * k) n, natDegree_hermiteRadial_le (m + 2 * k) n⟩

/-- **[BDeSS09b, §2.4.1]**, p. 15: `H_{2ℓ,k}` contains only even powers of `x`, `H_{2ℓ+1,k}` only odd
ones. -/
theorem section_2_4_1_parity {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (p : ℕ) :
    cliffordHermite (2 * p) P = hermiteEvenSum m k p P ∧ cliffordHermite (2 * p + 1) P = hermiteOddSum m k p P :=
  cliffordHermite_eq_hermiteSum hP hPm p

/-- **[BDeSS09b, §2.4.1]**, p. 15: `H_{2ℓ,k}` is scalar-valued, `H_{2ℓ+1,k}` vector-valued. -/
theorem section_2_4_1_scalar_vector {m n : ℕ} (k : ℕ) (x : ClassicalAnalysis.EuclideanPoint m) :
    (Even n → ∃ c : ℝ, cliffordHermiteRadial m k n x = algebraMap ℝ (EuclideanCliffordAlgebra m) c) ∧
      (Odd n → ∃ c : ℝ, cliffordHermiteRadial m k n x = c • CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  ⟨fun hn => cliffordHermiteRadial_even_eq_algebraMap hn k x, fun hn => cliffordHermiteRadial_odd_eq_smul hn k x⟩

/-- **[BDeSS09b, (2.10)]**, p. 15, the Rodrigues formula
`H_{ℓ,k}(x) P_k(x) = exp(|x|²/2) (−∂ₓ)ˡ [exp(−|x|²/2) P_k(x)]`. -/
theorem equation_2_10 {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (ℓ : ℕ) (x : ClassicalAnalysis.EuclideanPoint m) :
    Real.exp (ClassicalAnalysis.euclideanNormSq x / 2) •
        ((fun h => -smoothDirac h)^[ℓ] (fun y => ClassicalAnalysis.gaussian y • cliffordPolynomialRealize m P y)) x =
      cliffordHermiteRadial m k ℓ x * cliffordPolynomialRealize m P x :=
  exp_smul_iterate_neg_smoothDirac_gaussian_smul_realize hP hPm ℓ x

/-- **[BDeSS09b, §2.4.1]**, p. 16: the generalized Laguerre polynomials
`L_ℓ^α(u) = ∑ₛ (−1)ˢ Γ(ℓ + α + 1)/(Γ(ℓ − s + 1) Γ(α + s + 1)) uˢ/s!`, `α > −1`. -/
theorem section_2_4_1_laguerre {α : ℝ} (hα : -1 < α) (n : ℕ) (u : ℝ) :
    (generalizedLaguerre α n).eval u = ∑ s ∈ Finset.range (n + 1),
      (-1) ^ s * Gamma (n + α + 1) / (Gamma (((n - s : ℕ) : ℝ) + 1) * Gamma (α + s + 1)) * (u ^ s /
        (s.factorial : ℝ)) :=
  generalizedLaguerre_eval_eq_sum_Gamma hα n u

/-- **[BDeSS09b, (2.11)]**, p. 16: `H_{2p,k}(x) = 2ᵖ p! L_p^{m/2+k−1}(|x|²/2)`, times `P_k`. -/
theorem equation_2_11_even {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (p : ℕ) (x : ClassicalAnalysis.EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * p) P) x =
      (2 ^ p * p.factorial * (generalizedLaguerre ((k : ℝ) + (m : ℝ) / 2 - 1) p).eval
        (ClassicalAnalysis.euclideanNormSq x / 2)) •
        cliffordPolynomialRealize m P x :=
  cliffordPolynomialRealize_cliffordHermite_two_mul hP p x

/-- **[BDeSS09b, (2.11)]**, p. 16: `H_{2p+1,k}(x) = 2ᵖ p! L_p^{m/2+k}(|x|²/2) x`, times `P_k`. -/
theorem equation_2_11_odd {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (p : ℕ) (x : ClassicalAnalysis.EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * p + 1) P) x =
      (2 ^ p * p.factorial * (generalizedLaguerre ((k : ℝ) + (m : ℝ) / 2) p).eval
        (ClassicalAnalysis.euclideanNormSq x / 2)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordPolynomialRealize m P x) :=
  cliffordPolynomialRealize_cliffordHermite_two_mul_add_one hP p x

/-- **[BDeSS09b, §2.4.1]**, p. 16: `H_{2p+1,k}(x) = x H_{2p,k+1}(x)`. -/
theorem section_2_4_1_odd_shift {m : ℕ} (k p : ℕ) (x : ClassicalAnalysis.EuclideanPoint m) :
    cliffordHermiteRadial m k (2 * p + 1) x =
      CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordHermiteRadial m (k + 1) (2 * p) x :=
  cliffordHermiteRadial_two_mul_add_one k p x

/-- **[BDeSS09b, §2.4.1]**, p. 16: Kummer's function `₁F₁(a; c; u) = Γ(c)/Γ(a) ∑ₛ Γ(a + s)/Γ(c + s) uˢ/s!`,
for `a, c > 0`. -/
theorem section_2_4_1_kummer {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (u : ℝ) :
    HasSum (fun s : ℕ => Gamma c / Gamma a * (Gamma (a + s) / Gamma (c + s) * (u ^ s / (s.factorial : ℝ))))
      (kummerM a c u) :=
  hasSum_Gamma_kummerM ha hc u

/-- **[BDeSS09b, §2.4.1]**, p. 16: Kummer's function as the series
`₁F₁(a; c; u) = ∑ₛ (a)ₛ/((c)ₛ s!) uˢ`, `c > 0`, the form taken at `a = −p`. -/
theorem section_2_4_1_kummer_pochhammer (a : ℝ) {c : ℝ} (hc : 0 < c) (u : ℝ) :
    HasSum (fun s : ℕ => (ascPochhammer ℝ s).eval a / ((ascPochhammer ℝ s).eval c * (s.factorial : ℝ)) * u ^ s)
      (kummerM a c u) :=
  hasSum_kummerM a hc u

/-- **[BDeSS09b, §2.4.1]**, p. 16: `L_ℓ^α(u) = Γ(ℓ + α + 1)/(Γ(ℓ + 1) Γ(α + 1)) ₁F₁(−ℓ; α + 1; u)`, `α > −1`. -/
theorem section_2_4_1_laguerre_kummer {α : ℝ} (hα : -1 < α) (n : ℕ) (u : ℝ) :
    (generalizedLaguerre α n).eval u =
      Gamma (n + α + 1) / (Gamma (n + 1) * Gamma (α + 1)) * kummerM (-(n : ℝ)) (α + 1) u :=
  generalizedLaguerre_eval_eq_Gamma_mul_kummerM hα n u

/-- **[BDeSS09b, (2.12)]**, p. 16: `H_{2p,k}(x) = 2ᵖ Γ(p + m/2 + k)/Γ(m/2 + k) ₁F₁(−p; m/2 + k; |x|²/2)`,
times `P_k`, `m ≥ 1`. -/
theorem equation_2_12_even {m : ℕ} (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : ClassicalAnalysis.EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * p) P) x =
      (2 ^ p * Gamma (p + m / 2 + k) / Gamma (m / 2 + k) *
        kummerM (-(p : ℝ)) (m / 2 + k) (ClassicalAnalysis.euclideanNormSq x / 2)) • cliffordPolynomialRealize m P x :=
  cliffordPolynomialRealize_cliffordHermite_two_mul_kummerM hm hP p x

/-- **[BDeSS09b, (2.12)]**, p. 16: `H_{2p+1,k}(x) = 2ᵖ Γ(p + m/2 + k + 1)/Γ(m/2 + k + 1) x ₁F₁(−p; m/2 + k +
1; |x|²/2)`,
times `P_k`. -/
theorem equation_2_12_odd {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (p : ℕ) (x : ClassicalAnalysis.EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * p + 1) P) x =
      (2 ^ p * Gamma (p + m / 2 + k + 1) / Gamma (m / 2 + k + 1) *
        kummerM (-(p : ℝ)) (m / 2 + k + 1) (ClassicalAnalysis.euclideanNormSq x / 2)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordPolynomialRealize m P x) :=
  cliffordPolynomialRealize_cliffordHermite_two_mul_add_one_kummerM hP p x

/-- **[BDeSS09b, (2.13)]**, p. 16: the orthogonality
`∫ exp(−|x|²/2) (H_{ℓ,k₁}P_{k₁})† H_{t,k₂}P_{k₂} dV = γ_{ℓ,k₁} δ_{ℓ,t} δ_{k₁,k₂}`, for `P_{k₁}`, `P_{k₂}` with
`(1/A_m) ∫_{S^{m−1}} P̄_{k₁} P_{k₂} dσ` in place of `1`. -/
theorem equation_2_13 {m : ℕ} (hm : 0 < m) {k₁ k₂ : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k₁) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m k₂) (hQm : PolynomialMonogenic Q) (ℓ t : ℕ) :
    hermiteInner (cliffordHermite ℓ P) (cliffordHermite t Q) =
      if ℓ = t ∧ k₁ = k₂ then
        (cliffordHermiteTransformConst m ℓ k₁ / (ClassicalAnalysis.sphereMeasure m).real Set.univ) •
          sphereInner (sphereRestrict m P) (sphereRestrict m Q)
      else 0 :=
  hermiteInner_cliffordHermite_eq_transformConst hm hP hPm hQ hQm ℓ t

/-- **[BDeSS09b, §2.4.1]**, p. 16: `γ_{2p,k} = 2^{2p+m/2+k} p! π^{m/2} Γ(m/2 + k + p)/Γ(m/2)` and
`γ_{2p+1,k} = 2^{2p+m/2+k+1} p! π^{m/2} Γ(m/2 + k + p + 1)/Γ(m/2)`. -/
theorem section_2_4_1_gamma (m p k : ℕ) :
    cliffordHermiteTransformConst m (2 * p) k =
        2 ^ (2 * (p : ℝ) + m / 2 + k) * p.factorial * π ^ ((m : ℝ) / 2) *
          Real.Gamma ((m : ℝ) / 2 + k + p) / Real.Gamma ((m : ℝ) / 2) ∧
      cliffordHermiteTransformConst m (2 * p + 1) k =
        2 ^ (2 * (p : ℝ) + m / 2 + k + 1) * p.factorial * π ^ ((m : ℝ) / 2) *
          Real.Gamma ((m : ℝ) / 2 + k + p + 1) / Real.Gamma ((m : ℝ) / 2) :=
  ⟨cliffordHermiteTransformConst_two_mul p k, cliffordHermiteTransformConst_two_mul_add_one p k⟩

/-- **[BDeSS09b, §2.4.1]**, p. 16: the `γ_{t,k}^{−1/2} H_{t,k} P_k^{(j)}` form an orthonormal basis of
`L²(ℝᵐ, exp(−|x|²/2) dV(x))`: the Hilbert sum of the pieces `H_t(M⁺_ℓ(k))`; each `M⁺_ℓ(k)` has an
orthonormal basis `P_k^{(j)}`. -/
theorem section_2_4_1_basis {m : ℕ} (hm : 0 < m) :
    IsHilbertSum ℝ (fun i => cliffordHermiteL2 m i) (fun i => (cliffordHermiteL2 m i).subtypeₗᵢ) ∧
      ∀ k, ∃ (n : ℕ) (Q : Fin n → CliffordPolynomial m), IsSphereOrthonormalBasis k Q :=
  ⟨cliffordHermiteL2_isHilbertSum hm, exists_isSphereOrthonormalBasis hm⟩

/-- **[BDeSS09b, Proposition 2.5 (i)]**, p. 17: `(∂ₓx − x∂ₓ)[H_{ℓ,k}P_k] = a_{ℓ,k} H_{ℓ,k}P_k`. -/
theorem proposition_2_5_i {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (ℓ : ℕ) :
    polynomialDirac (polynomialPosition (cliffordHermite ℓ P)) =
      hermitePositionDiracConstant m k ℓ • cliffordHermite ℓ P + polynomialPosition (polynomialDirac
        (cliffordHermite ℓ P)) :=
  polynomialDirac_polynomialPosition_cliffordHermite hP hPm ℓ

/-- **[BDeSS09b, Proposition 2.5 (ii)]**, p. 17: `∂ₓ[H_{ℓ,k}P_k] = −C_{ℓ,k} H_{ℓ−1,k}P_k` (here at `ℓ = s + 1`). -/
theorem proposition_2_5_ii {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (s : ℕ) :
    polynomialDirac (cliffordHermite (s + 1) P) = -(positionPowerDiracConstant m k (s + 1) • cliffordHermite s P) :=
  polynomialDirac_cliffordHermite_succ hP hPm s

/-- **[BDeSS09b, Proposition 2.5 (iii)]**, p. 17:
`∂ₓ²[H_{ℓ,k}P_k] − x∂ₓ[H_{ℓ,k}P_k] − C_{ℓ,k} H_{ℓ,k}P_k = 0`. -/
theorem proposition_2_5_iii {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (ℓ : ℕ) :
    polynomialDirac (polynomialDirac (cliffordHermite ℓ P)) - polynomialPosition (polynomialDirac
        (cliffordHermite ℓ P)) -
      positionPowerDiracConstant m k ℓ • cliffordHermite ℓ P = 0 := by
  rw [polynomialDirac_sub_polynomialPosition_cliffordHermite hP hPm ℓ, sub_self]

/-- **[BDeSS09b, Proposition 2.5]**, p. 17: `a_{ℓ,k} = −(m + 2k)` for `ℓ` even, `m + 2k − 2` for `ℓ` odd;
`C_{ℓ,k} = ℓ` for `ℓ` even, `ℓ − 1 + m + 2k` for `ℓ` odd. -/
theorem proposition_2_5_constants {m k : ℕ} (ℓ : ℕ) :
    hermitePositionDiracConstant m k ℓ = (if Even ℓ then -((m : ℝ) + 2 * k) else (m : ℝ) + 2 * k - 2) ∧
      positionPowerDiracConstant m k ℓ = (if Even ℓ then (ℓ : ℝ) else (ℓ : ℝ) + 2 * k + m - 1) :=
  ⟨rfl, rfl⟩

/-- **[BDeSS09b, proof of Proposition 2.5 (i)]**, p. 17, `ℓ = 2p` even:
`∂ₓ[x H_{2p,k}P_k] = x∂ₓ[H_{2p,k}P_k] − (m + 2k) H_{2p,k}P_k`. -/
theorem proposition_2_5_proof_i_even {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (p : ℕ) :
    polynomialDirac (polynomialPosition (cliffordHermite (2 * p) P)) =
      polynomialPosition (polynomialDirac (cliffordHermite (2 * p) P)) - ((m : ℝ) + 2 * k) • cliffordHermite
        (2 * p) P := by
  rw [polynomialDirac_polynomialPosition_cliffordHermite hP hPm]
  simp only [hermitePositionDiracConstant, even_two_mul, ite_true]; module

/-- **[BDeSS09b, proof of Proposition 2.5 (i)]**, p. 17, `ℓ = 2p + 1` odd:
`∂ₓ[x H_{2p+1,k}P_k] = x∂ₓ[H_{2p+1,k}P_k] + (m + 2k − 2) H_{2p+1,k}P_k`. -/
theorem proposition_2_5_proof_i_odd {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (p : ℕ) :
    polynomialDirac (polynomialPosition (cliffordHermite (2 * p + 1) P)) =
      polynomialPosition (polynomialDirac (cliffordHermite (2 * p + 1) P)) +
        ((m : ℝ) + 2 * k - 2) • cliffordHermite (2 * p + 1) P := by
  rw [polynomialDirac_polynomialPosition_cliffordHermite hP hPm]
  simp [hermitePositionDiracConstant]; abel

/-- **[BDeSS09b, proof of Proposition 2.5 (ii)]**, p. 17, `ℓ = 1`:
`∂ₓ[H_{1,k}P_k] = ∂ₓ[xP_k] = −(m + 2k) P_k = −C_{1,k} H_{0,k}P_k`. -/
theorem proposition_2_5_proof_ii_one {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) :
    polynomialDirac (cliffordHermite 1 P) = -(((m : ℝ) + 2 * k) • cliffordHermite 0 P) ∧
      positionPowerDiracConstant m k 1 = (m : ℝ) + 2 * k := by
  have h : positionPowerDiracConstant m k 1 = (m : ℝ) + 2 * k := by simp [positionPowerDiracConstant]; ring_nf
  exact ⟨by rw [polynomialDirac_cliffordHermite_succ hP hPm 0, h], h⟩

/-- **[BDeSS09b, proof of Proposition 2.5 (ii)]**, p. 18, the last step: `a_{ℓ−1,k} − C_{ℓ−1,k} = −C_{ℓ,k}`
(here at `ℓ = s + 1`). -/
theorem proposition_2_5_proof_ii_constants (m k s : ℕ) :
    hermitePositionDiracConstant m k s - positionPowerDiracConstant m k s =
      -positionPowerDiracConstant m k (s + 1) :=
  hermitePositionDiracConstant_sub_positionPowerDiracConstant k s

/-- **[BDeSS09b, proof of Proposition 2.5 (ii)]**, p. 18, the induction step at `ℓ = s + 2`: by (2.9)
and the hypothesis `∂ₓ[H_{ℓ−1,k}P_k] = −C_{ℓ−1,k}H_{ℓ−2,k}P_k`,
`∂ₓ[H_{ℓ,k}P_k] = ∂ₓ[xH_{ℓ−1,k}P_k] − ∂ₓ²[H_{ℓ−1,k}P_k] = ∂ₓ[xH_{ℓ−1,k}P_k] + C_{ℓ−1,k}∂ₓ[H_{ℓ−2,k}P_k]`
and, by (i), `= a_{ℓ−1,k}H_{ℓ−1,k}P_k + x∂ₓ[H_{ℓ−1,k}P_k] + C_{ℓ−1,k}∂ₓ[H_{ℓ−2,k}P_k]
= a_{ℓ−1,k}H_{ℓ−1,k}P_k − C_{ℓ−1,k}(x − ∂ₓ)[H_{ℓ−2,k}P_k]
= a_{ℓ−1,k}H_{ℓ−1,k}P_k − C_{ℓ−1,k}H_{ℓ−1,k}P_k = −C_{ℓ,k}H_{ℓ−1,k}P_k`. -/
theorem proposition_2_5_proof_ii_induction {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    polynomialDirac (cliffordHermite (s + 2) P) =
        polynomialDirac (polynomialPosition (cliffordHermite (s + 1) P)) -
          polynomialDirac (polynomialDirac (cliffordHermite (s + 1) P)) ∧
      polynomialDirac (polynomialPosition (cliffordHermite (s + 1) P)) -
          polynomialDirac (polynomialDirac (cliffordHermite (s + 1) P)) =
        polynomialDirac (polynomialPosition (cliffordHermite (s + 1) P)) +
          positionPowerDiracConstant m k (s + 1) • polynomialDirac (cliffordHermite s P) ∧
      polynomialDirac (polynomialPosition (cliffordHermite (s + 1) P)) +
          positionPowerDiracConstant m k (s + 1) • polynomialDirac (cliffordHermite s P) =
        hermitePositionDiracConstant m k (s + 1) • cliffordHermite (s + 1) P +
          polynomialPosition (polynomialDirac (cliffordHermite (s + 1) P)) +
          positionPowerDiracConstant m k (s + 1) • polynomialDirac (cliffordHermite s P) ∧
      hermitePositionDiracConstant m k (s + 1) • cliffordHermite (s + 1) P +
          polynomialPosition (polynomialDirac (cliffordHermite (s + 1) P)) +
          positionPowerDiracConstant m k (s + 1) • polynomialDirac (cliffordHermite s P) =
        hermitePositionDiracConstant m k (s + 1) • cliffordHermite (s + 1) P -
          positionPowerDiracConstant m k (s + 1) •
            (polynomialPosition (cliffordHermite s P) - polynomialDirac (cliffordHermite s P)) ∧
      hermitePositionDiracConstant m k (s + 1) • cliffordHermite (s + 1) P -
          positionPowerDiracConstant m k (s + 1) •
            (polynomialPosition (cliffordHermite s P) - polynomialDirac (cliffordHermite s P)) =
        -(positionPowerDiracConstant m k (s + 2) • cliffordHermite (s + 1) P) :=
  polynomialDirac_cliffordHermite_add_two_chain hP hPm s

/-- **[BDeSS09b, proof of Proposition 2.5 (iii)]**, p. 18: by (ii) and (2.9),
`∂ₓ²[H_{ℓ,k}P_k] − x∂ₓ[H_{ℓ,k}P_k] = −C_{ℓ,k}∂ₓ[H_{ℓ−1,k}P_k] + C_{ℓ,k}xH_{ℓ−1,k}P_k
= C_{ℓ,k}(x − ∂ₓ)[H_{ℓ−1,k}P_k] = C_{ℓ,k}H_{ℓ,k}P_k` (here at `ℓ = s + 1`). -/
theorem proposition_2_5_proof_iii {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    polynomialDirac (polynomialDirac (cliffordHermite (s + 1) P)) -
        polynomialPosition (polynomialDirac (cliffordHermite (s + 1) P)) =
      -(positionPowerDiracConstant m k (s + 1) • polynomialDirac (cliffordHermite s P)) +
        positionPowerDiracConstant m k (s + 1) • polynomialPosition (cliffordHermite s P) ∧
    -(positionPowerDiracConstant m k (s + 1) • polynomialDirac (cliffordHermite s P)) +
        positionPowerDiracConstant m k (s + 1) • polynomialPosition (cliffordHermite s P) =
      positionPowerDiracConstant m k (s + 1) •
        (polynomialPosition (cliffordHermite s P) - polynomialDirac (cliffordHermite s P)) ∧
    positionPowerDiracConstant m k (s + 1) •
        (polynomialPosition (cliffordHermite s P) - polynomialDirac (cliffordHermite s P)) =
      positionPowerDiracConstant m k (s + 1) • cliffordHermite (s + 1) P :=
  polynomialDirac_sub_polynomialPosition_cliffordHermite_chain hP hPm s

/-- **[BDeSS09b, §2.4.2]**, p. 18: the classical `Heₙ″ − x Heₙ′ + n Heₙ = 0`. -/
theorem section_2_4_2_he_ode (n : ℕ) :
    Polynomial.derivative (Polynomial.derivative (Polynomial.hermite n)) -
        Polynomial.X * Polynomial.derivative (Polynomial.hermite n) + (n : Polynomial ℤ) * Polynomial.hermite n = 0 :=
  hermite_ode n

/-- **[BDeSS09b, (2.14)]**, p. 18: `H_{ℓ+1,k}P_k − x H_{ℓ,k}P_k − C_{ℓ,k} H_{ℓ−1,k}P_k = 0`. -/
theorem equation_2_14 {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (ℓ : ℕ) :
    cliffordHermite (ℓ + 1) P - polynomialPosition (cliffordHermite ℓ P) -
      positionPowerDiracConstant m k ℓ • cliffordHermite (ℓ - 1) P = 0 :=
  cliffordHermite_succ_sub hP hPm ℓ

/-- **[BDeSS09b, §2.4.2]**, p. 18: the classical `He_{n+1} − x Heₙ + n He_{n−1} = 0` (at `n + 1`). -/
theorem section_2_4_2_he_recurrence (n : ℕ) :
    Polynomial.hermite (n + 2) - Polynomial.X * Polynomial.hermite (n + 1) +
      ((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite n = 0 :=
  hermite_succ_succ_sub n

/-- **[BDeSS09b, Proposition 2.6]**, p. 18: `{γ_{s,k}^{−1/2} H_{s,k}(x) P_k^{(j)}(x) exp(−|x|²/4)}` is an
orthonormal basis of `L²(ℝᵐ, dV(x))`. -/
theorem proposition_2_6 {m : ℕ} (hm : 0 < m) {J : ℕ → Type*} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {Q : ∀ k, J k → CliffordPolynomial m} (hQ : ∀ k, IsSphereOrthonormalBasis k (Q k)) (σ : Σ p : ℕ × ℕ, J p.2) :
    (unscaledHermiteHilbertBasis hm hQ σ : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume]
      fun x => (((√(cliffordHermiteTransformConst m σ.1.1 σ.1.2))⁻¹ * Real.exp (-(‖x‖ ^ 2) / 4) : ℝ) : ℂ) •
        cliffordC m (cliffordPolynomialRealize m (cliffordHermite σ.1.1 (Q σ.1.2 σ.2)) fun j => x j) :=
  coeFn_unscaledHermiteHilbertBasis hm hQ σ

/-- **[BDeSS09b, proof of Proposition 2.6]**, pp. 18–19: `|f(x) exp(|x|²/4)|² exp(−|x|²/2) = |f(x)|²`, so that
`f ∈ L²(ℝᵐ)` iff `f exp(|x|²/4) ∈ L²(ℝᵐ, exp(−|x|²/2) dV)`, with the same distances. -/
theorem proposition_2_6_weight {m : ℕ} (v : CliffordCoordVec m) (x : EuclideanSpace ℝ (Fin m)) :
    ‖Real.exp (‖x‖ ^ 2 / 4) • v‖ ^ 2 * Real.exp (-(‖x‖ ^ 2) / 2) = ‖v‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, mul_right_comm, ← Real.exp_nat_mul, ← Real.exp_add]
  rw [show ((2 : ℕ) : ℝ) * (‖x‖ ^ 2 / 4) + -(‖x‖ ^ 2) / 2 = 0 by push_cast; ring, Real.exp_zero, one_mul]

/-- **[BDeSS09b, (2.15)]**, p. 19: after `x → √2 x`, the orthonormal basis of `L²(ℝᵐ, dV(x))`,
`φ_{s,k,j}(x) = 2^{m/4} γ_{s,k}^{−1/2} H_{s,k}(√2x) P_k^{(j)}(√2x) exp(−|x|²/2)`. -/
theorem equation_2_15 {m : ℕ} (hm : 0 < m) {J : ℕ → Type*} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {Q : ∀ k, J k → CliffordPolynomial m} (hQ : ∀ k, IsSphereOrthonormalBasis k (Q k)) :
    ⇑(hermiteONBHilbertBasis hm hQ) = (fun σ => hermiteONBVec σ.1.1 σ.1.2 (Q σ.1.2 σ.2)) ∧
      ∀ (ℓ k : ℕ) (P : CliffordPolynomial m) (z : EuclideanSpace ℝ (Fin m)),
        hermiteONBFun ℓ k P z = cliffordC m ((√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m ℓ k) *
          Real.exp (-(‖z‖ ^ 2) / 2)) • cliffordPolynomialRealize m (cliffordHermite ℓ P) fun j => √2 * z j) :=
  ⟨coe_hermiteONBHilbertBasis hm hQ, hermiteONBFun_eq_cliffordC⟩

/-- **[BDeSS09b, §2.4.4]**, p. 19: the equivalent orthogonal basis, even elements:
`exp(−|x|²/2) H_{2p,k}(√2x) P_k(√2x)` is a constant multiple of `₁F₁(−p; m/2 + k; |x|²) exp(−|x|²/2) P_k(x)`. -/
theorem section_2_4_4_kummer_even {m : ℕ} (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m (2 * p) P x =
      (2 ^ p * Gamma (p + m / 2 + k) / Gamma (m / 2 + k) * √2 ^ k *
          kummerM (-(p : ℝ)) (m / 2 + k) (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) :=
  cliffordHermiteFunction_two_mul_kummerM hm hP p x

/-- **[BDeSS09b, §2.4.4]**, p. 19: the equivalent orthogonal basis, odd elements (at order `k + 1`
for `P_{k}`): `exp(−|x|²/2) H_{2p+1,k}(√2x) P_k(√2x)` is a constant multiple of
`₁F₁(−p; m/2 + k + 1; |x|²) exp(−|x|²/2) x P_k(x)`. -/
theorem section_2_4_4_kummer_odd {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m (2 * p + 1) P x =
      (2 ^ p * Gamma (p + m / 2 + k + 1) / Gamma (m / 2 + k + 1) * √2 ^ (k + 1) *
          kummerM (-(p : ℝ)) (m / 2 + k + 1) (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp x) *
          cliffordPolynomialRealize m P (WithLp.ofLp x)) :=
  cliffordHermiteFunction_two_mul_add_one_kummerM hP p x

/-- **[BDeSS09b, Proposition 2.7]**, p. 19: `𝓕[exp(−|x|²/2) H_{s,k}(√2x) P_k(√2x)](ξ) =
exp(−i(s + k)π/2) exp(−|ξ|²/2) H_{s,k}(√2ξ) P_k(√2ξ)`. -/
theorem proposition_2_7 {m : ℕ} (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (s : ℕ) :
    unitaryFourier _ _ (cliffordHermiteFunction m s P) =
      Complex.exp (-(Complex.I * ((π / 2 * (s + k : ℕ) : ℝ) : ℂ))) • cliffordHermiteFunction m s P := by
  rw [cexp_neg_I_pi_div_two_mul_nat]; exact unitaryFourier_cliffordHermiteFunction_of_mem hm hP

/-- **[BDeSS09b, proof of Proposition 2.7]**, p. 19, by (2.14):
`exp(−|x|²/2) H_{s+1,k}(√2x)P_k(√2x) = √2 x exp(−|x|²/2) H_{s,k}(√2x)P_k(√2x) + C_{s,k} exp(−|x|²/2)
H_{s−1,k}(√2x)P_k(√2x)`. -/
theorem proposition_2_7_recurrence {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (s : ℕ) :
    cliffordHermiteFunction m (s + 1) P =
      (√2 : ℂ) • (schwartzDiracWeyl m).pos (cliffordHermiteFunction m s P) +
        (positionPowerDiracConstant m k s : ℂ) • cliffordHermiteFunction m (s - 1) P :=
  cliffordHermiteFunction_succ_eq_add hP hPm s

/-- **[BDeSS09b, proof of Proposition 2.7]**, p. 20, the Fourier transform of the recurrence:
`𝓕[φ_{s+1}] = √2 i ∂_ξ 𝓕[φ_s] + C_{s,k} 𝓕[φ_{s−1}]`, `φ_s = exp(−|x|²/2) H_{s,k}(√2x)P_k(√2x)`. -/
theorem proposition_2_7_fourier {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (s : ℕ) :
    unitaryFourier _ _ (cliffordHermiteFunction m (s + 1) P) =
      ((√2 : ℂ) * Complex.I) • (schwartzDiracWeyl m).dirac (unitaryFourier _ _ (cliffordHermiteFunction m s P)) +
        (positionPowerDiracConstant m k s : ℂ) • unitaryFourier _ _ (cliffordHermiteFunction m (s - 1) P) :=
  unitaryFourier_cliffordHermiteFunction_succ hP hPm s

/-- **[BDeSS09b, proof of Proposition 2.7]**, p. 20, by the induction hypothesis:
`𝓕[φ_{s+1}] = √2 i exp(−i(s + k)π/2) ∂_ξ φ_s + C_{s,k} exp(−i(s − 1 + k)π/2) φ_{s−1}`, with
`exp(−inπ/2) = (−i)ⁿ`. -/
theorem proposition_2_7_induction {m : ℕ} (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (s : ℕ) :
    unitaryFourier _ _ (cliffordHermiteFunction m (s + 1) P) =
      ((√2 : ℂ) * Complex.I * (-Complex.I) ^ (s + k)) • (schwartzDiracWeyl m).dirac (cliffordHermiteFunction m s P) +
        ((positionPowerDiracConstant m k s : ℂ) * (-Complex.I) ^ (s - 1 + k)) • cliffordHermiteFunction m (s - 1) P :=
  unitaryFourier_cliffordHermiteFunction_succ_of_mem hm hP s

/-- **[BDeSS09b, proof of Proposition 2.7]**, p. 20, by Proposition 2.5 (ii):
`∂_ξ φ_s = −ξ φ_s − √2 C_{s,k} φ_{s−1}`. -/
theorem proposition_2_7_dirac {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (s : ℕ) :
    (schwartzDiracWeyl m).dirac (cliffordHermiteFunction m s P) =
      -(schwartzDiracWeyl m).pos (cliffordHermiteFunction m s P) -
        ((√2 : ℂ) * (positionPowerDiracConstant m k s : ℂ)) • cliffordHermiteFunction m (s - 1) P :=
  dirac_cliffordHermiteFunction hP hPm s

/-- **[BDeSS09b, proof of Proposition 2.7]**, p. 20, the final display:
`𝓕[φ_{s+1}] = exp(−i(s + 1 + k)π/2)(√2 ξ φ_s + C_{s,k} φ_{s−1}) = exp(−i(s + 1 + k)π/2) φ_{s+1}`. -/
theorem proposition_2_7_final {m : ℕ} (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (s : ℕ) :
    unitaryFourier _ _ (cliffordHermiteFunction m (s + 1) P) =
        (-Complex.I) ^ (s + 1 + k) • ((√2 : ℂ) • (schwartzDiracWeyl m).pos (cliffordHermiteFunction m s P) +
          (positionPowerDiracConstant m k s : ℂ) • cliffordHermiteFunction m (s - 1) P) ∧
      unitaryFourier _ _ (cliffordHermiteFunction m (s + 1) P) =
        (-Complex.I) ^ (s + 1 + k) • cliffordHermiteFunction m (s + 1) P :=
  unitaryFourier_cliffordHermiteFunction_succ_eq_smul hm hP s

end PartA

section PartB

/-! ## §2.5: Multidimensional "analytic signals" -/

/-- **[BDeSS09b, §2.5]**, p. 20: the fundamental solution of the Cauchy–Riemann operator in `ℝ^{m+1}`,
`E(x₀, x) = (1/A_{m+1}) (x₀ − x)/|x₀ + x|^{m+1}`. -/
theorem section_2_5_fundamental_solution {m : ℕ} (p : ℝ × EuclideanPoint m) :
    cauchyKernelE m p = ((sphereMeasure (m + 1)).real univ)⁻¹ •
      (ckNormSq p ^ (-((m : ℝ) + 1) / 2) • ckParavectorConj p) := by
  rw [cauchyKernelE, ckCauchyKernel_eq_smul_conj]

/-- **[BDeSS09b, §2.5]**, p. 20: in the complement of the origin `E` is a strong null solution of
`∂_{x₀} + ∂ₓ`: a `C^∞` function with `(∂_{x₀} + ∂ₓ)E = 0`. -/
theorem section_2_5_null_solution {m : ℕ} : SmoothCKMonogenicOnNhd (cauchyKernelE m) {p | p ≠ 0} :=
  smoothCKMonogenicOnNhd_smul_ckCauchyKernel _

/-- **[BDeSS09b, §2.5]**, p. 20: as a distribution, `(∂_{x₀} + ∂ₓ)E = δ`. -/
theorem section_2_5_distribution {m : ℕ} :
    ckDistributionalDirac m (ckOfFun (ckFundamentalSolution m)) = ckDelta m :=
  ckDistributionalDirac_ckFundamentalSolution

/-- **[BDeSS09b, §2.5]**, p. 20: the Cauchy integral `C[f](x₀, x) = ∫ E(x₀, x − y) f(y) dV(y)`, the
Cauchy transform `∫ (x₀ − x + y)/|x₀ + x − y|^{m+1} f(y) dV(y)` times `1/A_{m+1}`. -/
theorem section_2_5_cauchy_integral {m : ℕ} (f : EuclideanPoint m → EuclideanCliffordAlgebra m) (x₀ : ℝ)
    (x : EuclideanPoint m) :
    ∫ y, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x - y) * f y) =
      ((sphereMeasure (m + 1)).real univ)⁻¹ •
      ckCoordinates (cliffordCauchyTransform (cliffordCoordinates f)) (x₀, x) :=
  cauchyTransform_eq_ckCoordinates x₀ x

/-- **[BDeSS09b, §2.5]**, p. 21: the Cauchy integral is left monogenic in `ℝ^{m+1}_±`; for `f ∈ L²(ℝᵐ)`,
`m ≥ 1`, with values in `ℂ_{m+1}`. -/
theorem section_2_5_monogenic {m : ℕ} (hm : 0 < m)
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    IsMonogenicHS (cauchyTransformL2 m f) {q | q.2 ≠ 0} :=
  isMonogenic_cauchyTransformL2 hm f

/-- **[BDeSS09b, §2.5]**, p. 21: the Cauchy integral is left monogenic off `ℝᵐ` and has limit zero at
infinity, for a continuous density `f` with compact support, `m ≥ 1`. -/
theorem section_2_5_monogenic_limit {m : ℕ} (hm : 1 ≤ m) {f : EuclideanPoint m → EuclideanCliffordCoordinates m}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    SmoothCKMonogenicOnNhd (cliffordCauchyTransform f) ((fun t => ((0 : ℝ), t)) '' tsupport f)ᶜ ∧
      Tendsto (fun p => euclideanCliffordCoordinateEquiv m (cliffordCauchyTransform f p))
        (cocompact (ℝ × EuclideanPoint m)) (𝓝 0) :=
  ⟨smoothCKMonogenicOnNhd_cliffordCauchyTransform hf hfc, tendsto_cliffordCauchyTransform_cocompact hm hf hfc⟩

/-- **[BDeSS09b, §2.5]**, p. 21: the Hardy space `H²(ℝ^{m+1}_+)`: the `F` left monogenic in `ℝ^{m+1}_+` with
`sup_{x₀>0} ∫ |F(x₀, x)|² dV(x) < +∞`. -/
theorem section_2_5_hardy_space {m : ℕ} (F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m) :
    IsHardyUpperHS F ↔ IsMonogenicHS F {q | 0 < q.2} ∧ (∀ z, 0 < z → MemLp (fun x => F (x, z)) 2) ∧
      BddAbove {r | ∃ z, 0 < z ∧ r = ∫ x, ‖F (x, z)‖ ^ 2} :=
  Iff.rfl

/-- **[BDeSS09b, §2.5]**, p. 21, corrected (see `section_2_5_cauchy_isomorphism_printed`): the Cauchy integral
maps `L²(ℝᵐ)` into `H²(ℝ^{m+1}_+)`, and it is an isomorphism of `H²(ℝᵐ)` onto `H²(ℝ^{m+1}_+)`, `m ≥ 1`. -/
theorem section_2_5_cauchy_isomorphism {m : ℕ} (hm : 0 < m) :
    (∀ f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      IsHardyUpperHS (cauchyTransformL2 m f)) ∧
    (∀ F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsHardyUpperHS F →
      ∃ g ∈ euclideanHardyL2 m, ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → F q = cauchyTransformL2 m g q) ∧
    ∀ g ∈ euclideanHardyL2 m, ∀ g' ∈ euclideanHardyL2 m,
      (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → cauchyTransformL2 m g q = cauchyTransformL2 m g' q) → g = g' :=
  cauchyTransformL2_hardy_iso hm

/-- **[BDeSS09b, §2.5]**, p. 21: the Cauchy transforms, the boundary values
`C⁺[f] = lim_{x₀→0+} C[f] = ½f + ½H[f]` and `C⁻[f] = lim_{x₀→0−} C[f] = −½f + ½H[f]`, where
`H[f] = −(2/A_{m+1}) lim_{ε→0+} ∫_{|x−y|>ε} (x − y)/|x − y|^{m+1} f(y) dV(y)` is the principal value, for a
Clifford-valued test function `f`, `m ≥ 1`. -/
theorem section_2_5_cauchy_transforms {m : ℕ} (hm : 1 ≤ m) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) (x : EuclideanPoint m) :
    ∃ h : EuclideanCliffordCoordinates m,
      Tendsto (fun ε : ℝ => ∫ u in {u : EuclideanPoint m | ε < euclideanNorm u},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m u * f (x - u))) (𝓝[>] 0) (𝓝 h) ∧
      Tendsto (fun x₀ : ℝ => ∫ y, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x - y) * f y))
        (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (f x) + (1 / 2 : ℝ) • h)) ∧
      Tendsto (fun x₀ : ℝ => ∫ y, euclideanCliffordCoordinateEquiv m (cauchyKernelE m (x₀, x - y) * f y))
        (𝓝[<] 0) (𝓝 (-(1 / 2 : ℝ) • euclideanCliffordCoordinateEquiv m (f x) + (1 / 2 : ℝ) • h)) :=
  tendsto_cauchyTransform_plemelj hm hf hfc x

/-- **[BDeSS09b, §2.5]**, p. 21: the Hilbert transform `H[f] = (2/A_{m+1}) Pv x̄/r^{m+1} ∗ f` is the principal
value `lim_{ε→0+} ∫_{|u|>ε} (2/A_{m+1}) ū/|u|^{m+1} f(x − u) dV(u)`, for a test function `f`, `m ≥ 1`. -/
theorem section_2_5_hilbert_transform {m : ℕ} (hm : 1 ≤ m) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) (x : EuclideanPoint m) :
    Tendsto (fun ε : ℝ => ∫ u in {u : EuclideanPoint m | ε < euclideanNorm u},
        euclideanCliffordCoordinateEquiv m (hilbertKernel m u * f (x - u))) (𝓝[>] 0)
      (𝓝 (euclideanCliffordCoordinateEquiv m (hilbertTransform m f x))) :=
  tendsto_hilbertTransform hm hf hfc x

/-- **[BDeSS09b, §2.5]**, p. 21: on `L²(ℝᵐ)`, `C⁺[f]` is the non-tangential limit of `C[f]` for `x₀ → 0+`,
almost everywhere, and `C⁺[f] = ½f + ½ē₀H[f]` (with values in `ℂ_{m+1}`), `H = ∑ⱼ ēⱼRⱼ`. -/
theorem section_2_5_cauchy_transform_L2 {m : ℕ}
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyTransformL2 m f) (coneHS y α)
      (𝓝 ((cauchyPlusL2 m f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) y))) ∧
    cauchyPlusL2 m f = (2⁻¹ : ℂ) • (f + cliffordL2 m (conjGenZeroOp m) (hilbertL2 m f)) :=
  ⟨ae_tendsto_cauchyTransformL2 f, cauchyPlusL2_apply f⟩

/-- **[BDeSS09b, §2.5]**, p. 21, property (i): the Hilbert transform is a bounded operator on `L²(ℝᵐ)`,
`‖H[f]‖ ≤ ‖f‖`, `m ≥ 1`. -/
theorem section_2_5_hilbert_i {m : ℕ} (hm : 0 < m)
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) : ‖hilbertL2 m f‖ ≤ ‖f‖ :=
  (norm_hilbertL2 hm f).le

/-- **[BDeSS09b, §2.5]**, p. 21, property (ii): `H` is unitary on `L²(ℝᵐ)`, `H*H = HH* = I`, `m ≥ 1`. -/
theorem section_2_5_hilbert_ii {m : ℕ} (hm : 0 < m) :
    ContinuousLinearMap.adjoint (hilbertL2 m) * hilbertL2 m = 1 ∧
      hilbertL2 m * ContinuousLinearMap.adjoint (hilbertL2 m) = 1 :=
  adjoint_hilbertL2_mul hm

/-- **[BDeSS09b, §2.5]**, p. 21, property (iii): the inverse of `H` is `H` itself, `H² = I`, `m ≥ 1`. -/
theorem section_2_5_hilbert_iii {m : ℕ} (hm : 0 < m)
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) : hilbertL2 m (hilbertL2 m f) = f :=
  hilbertL2_hilbertL2 hm f

/-- **[BDeSS09b, §2.5]**, p. 21, property (iv): `H* = H`, `⟨H[f], g⟩ = ⟨f, H[g]⟩` for `f, g ∈ L²(ℝᵐ)`. -/
theorem section_2_5_hilbert_iv {m : ℕ} :
    IsSelfAdjoint (hilbertL2 m) ∧ ∀ f g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      inner ℂ (hilbertL2 m f) g = inner ℂ f (hilbertL2 m g) :=
  ⟨isSelfAdjoint_hilbertL2, inner_hilbertL2⟩

/-- **[BDeSS09b, §2.5]**, p. 21: `H²(ℝᵐ)` is the closure in `L²(ℝᵐ)` of the non-tangential boundary values
for `x₀ → 0+` of the functions of `H²(ℝ^{m+1}_+)`, `m ≥ 1`. -/
theorem section_2_5_hardy_boundary {m : ℕ} (hm : 0 < m) :
    closure {g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) |
      ∃ F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsHardyUpperHS F ∧
        ∀ᵐ y, ∀ α, 0 < α → Tendsto F (coneHS y α) (𝓝 ((g : EuclideanSpace ℝ (Fin m) → CliffordC m) y))} =
      (euclideanHardyL2 m : Set (Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))))) :=
  closure_boundaryValues_eq_euclideanHardyL2 hm

/-- **[BDeSS09b, §2.5]**, p. 21: `H²(ℝᵐ)` is a closed subspace of `L²(ℝᵐ)` and
`L²(ℝᵐ) = H²(ℝᵐ) ⊕ H²(ℝᵐ)^⊥`. -/
theorem section_2_5_decomposition {m : ℕ} :
    IsClosed (euclideanHardyL2 m : Set (Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))))) ∧
      IsCompl (euclideanHardyL2 m) (euclideanHardyL2 m)ᗮ :=
  ⟨isClosed_euclideanHardyL2, isCompl_euclideanHardyL2⟩

/-- **[BDeSS09b, §2.5]**, p. 21: the Szegő projections `ℙ⁺`, `ℙ⁻` onto `H²(ℝᵐ)` and `H²(ℝᵐ)^⊥` coincide with
the Hardy projections `C⁺ = ½(1 + ē₀H)` and `−C⁻ = ½(1 − ē₀H)`, `m ≥ 1`. -/
theorem section_2_5_szego {m : ℕ} (hm : 0 < m)
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (euclideanHardyL2 m).starProjection f = cauchyPlusL2 m f ∧
      (euclideanHardyL2 m)ᗮ.starProjection f = (2⁻¹ : ℂ) • (f - cliffordL2 m (conjGenZeroOp m) (hilbertL2 m f)) :=
  ⟨starProjection_euclideanHardyL2 hm f, starProjection_orthogonal_euclideanHardyL2 hm f⟩

/-- **[BDeSS09b, §2.5]**, p. 21, corrected (see `section_2_5_hilbert_kernel_fourier_printed`): the Fourier
transform of the Hilbert kernel `(2/A_{m+1}) Pv x̄/|x|^{m+1}`, as a tempered distribution, is `iξ/|ξ|` for the
unnormalized transform (mathlib's, the symbol being homogeneous of degree `0`) and `(2π)^{−m/2} iξ/|ξ|` for the
transform (2.6) (read through `ℓ`). -/
theorem section_2_5_hilbert_kernel_fourier {m : ℕ} (hm : 0 < m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (FourierTransform.fourier (hilbertFamily m ℓ))
      (fun ξ => Complex.I * ((‖ξ‖ : ℂ) ^ (-1 : ℂ) * (ℓ (vecAt m ξ) : ℂ))) ∧
    IsFunctionDist (unitaryFourierDist _ ℂ (hilbertFamily m ℓ))
      (fun ξ => (((2 * π) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) * (Complex.I * ((‖ξ‖ : ℂ) ^ (-1 : ℂ) * (ℓ (vecAt m ξ) : ℂ)))) :=
  ⟨isFunctionDist_fourier_hilbertFamily hm ℓ, isFunctionDist_unitaryFourierDist_hilbertFamily hm ℓ⟩

/-- **[BDeSS09b, §2.5]**, p. 22: `𝓕[H[f]](ξ) = iη 𝓕[f](ξ)`, `η = ξ/|ξ|`, for `f ∈ L²(ℝᵐ)`. -/
theorem section_2_5_hilbert_fourier {m : ℕ}
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ((FourierTransform.fourier (hilbertL2 m f) : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
        EuclideanSpace ℝ (Fin m) → CliffordC m) =ᵐ[volume]
      fun ξ => hilbertSymbol m ξ (((FourierTransform.fourier f :
        Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
          EuclideanSpace ℝ (Fin m) → CliffordC m) ξ) :=
  coeFn_fourier_hilbertL2 f

/-- **[BDeSS09b, §2.5]**, p. 22: the symbol of `H` is `iη`: `(i/|ξ|) ξ`. -/
theorem section_2_5_hilbert_symbol {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) :
    hilbertSymbol m ξ = (Complex.I * ((‖ξ‖⁻¹ : ℝ) : ℂ)) • cliffordLift m (lmulι m (spatialVec ξ)) :=
  rfl

/-- **[BDeSS09b, §2.5]**, p. 22: `f = ℙ⁺[f] + ℙ⁻[f]` with `⟨ℙ⁺[f], ℙ⁻[g]⟩ = 0`, for Schwartz signals,
`m ≥ 1`. -/
theorem section_2_5_orthogonal_decomposition {m : ℕ} (hm : 0 < m)
    (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    (∀ x, hardyPart m 1 f x + hardyPart m (-1) f x = f x) ∧
      ∫ x, cliffordPairingC m (hardyPart m 1 f x) (hardyPart m (-1) g x) = 0 :=
  ⟨hardyPart_add f, integral_cliffordPairingC_hardyPart_one_neg hm f g⟩

/-- **[BDeSS09b, §2.5]**, p. 22: in frequency space,
`𝓕[f] = ½(1 + iη)𝓕[f] + ½(1 − iη)𝓕[f] = P⁺𝓕[f] + P⁻𝓕[f]`. -/
theorem section_2_5_frequency_decomposition {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) (y : CliffordCoordVec m) :
    cliffordCoordMul (heavisidePos m ξ) y + cliffordCoordMul (heavisideNeg m ξ) y = y := by
  rw [← cliffordCoordMul_add_left, heavisidePos, heavisideNeg, heavisideC_add, cliffordCoordMul_cliffordC_one_left]

/-- **[BDeSS09b, §2.5]**, p. 22: the Clifford–Heaviside functions `P^± = ½(1 ± iη)`, `η = ξ/|ξ|`. -/
theorem section_2_5_heaviside {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) :
    heavisidePos m ξ = (1 / 2 : ℂ) • (cliffordC m 1 + ((1 : ℝ) : ℂ) • (Complex.I •
      cliffordC m (euclideanVec (‖ξ‖⁻¹ • ξ)))) ∧
    heavisideNeg m ξ = (1 / 2 : ℂ) • (cliffordC m 1 + ((-1 : ℝ) : ℂ) • (Complex.I •
      cliffordC m (euclideanVec (‖ξ‖⁻¹ • ξ)))) :=
  ⟨rfl, rfl⟩

/-- **[BDeSS09b, §2.5]**, p. 22: the Clifford–Heaviside functions are mutually orthogonal idempotents,
`P⁺ + P⁻ = 1`, `P⁺P⁻ = P⁻P⁺ = 0`, `(P^±)² = P^±`, `ξ ≠ 0`. -/
theorem section_2_5_heaviside_relations {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) :
    heavisidePos m ξ + heavisideNeg m ξ = cliffordC m 1 ∧
      cliffordCoordMul (heavisidePos m ξ) (heavisideNeg m ξ) = 0 ∧
      cliffordCoordMul (heavisideNeg m ξ) (heavisidePos m ξ) = 0 ∧
      cliffordCoordMul (heavisidePos m ξ) (heavisidePos m ξ) = heavisidePos m ξ ∧
      cliffordCoordMul (heavisideNeg m ξ) (heavisideNeg m ξ) = heavisideNeg m ξ :=
  heaviside_relations hξ

/-- **[BDeSS09b, §2.5]**, p. 22: the Clifford–Heaviside functions are self-adjoint, `(P^±)† = P^±`. -/
theorem section_2_5_heaviside_dagger {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) :
    cliffordDagger m (heavisidePos m ξ) = heavisidePos m ξ ∧
      cliffordDagger m (heavisideNeg m ξ) = heavisideNeg m ξ := by
  simp only [heavisidePos_eq_axialC, heavisideNeg_eq_axialC, cliffordDagger_axialC, map_one, map_zero, and_self]

/-- **[BDeSS09b, §2.5]**, p. 22: the Hardy components `ℙ^±[f] = 𝓕⁻¹[P^± 𝓕[f]]`,
`ℙ^±[f](x) = (2π)^{−m} ∫ e^{i⟨x, ξ⟩} P^±(ξ) f̂(ξ) dV(ξ)`. -/
theorem section_2_5_hardy_components {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (x : EuclideanSpace ℝ (Fin m)) :
    hardyPart m 1 f x = (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, Complex.exp (Complex.I * ⟪x, ξ⟫) •
      cliffordCoordMul (heavisidePos m ξ) (cliffordHat f ξ) ∧
    hardyPart m (-1) f x = (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, Complex.exp (Complex.I * ⟪x, ξ⟫) •
      cliffordCoordMul (heavisideNeg m ξ) (cliffordHat f ξ) :=
  ⟨rfl, rfl⟩

/-- **[BDeSS09b, §2.5]**, p. 22: `P^∓𝓕[ℙ^±[f]] = 0`: the Fourier spectrum `P^±𝓕[f]` of the Hardy components
is (anti-)causal, `ξ ≠ 0`. -/
theorem section_2_5_causal {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) (y : CliffordCoordVec m) :
    cliffordCoordMul (heavisideNeg m ξ) (cliffordCoordMul (heavisidePos m ξ) y) = 0 ∧
      cliffordCoordMul (heavisidePos m ξ) (cliffordCoordMul (heavisideNeg m ξ) y) = 0 := by
  rw [← cliffordCoordMul_assoc, ← cliffordCoordMul_assoc, (heaviside_relations hξ).2.1, (heaviside_relations hξ).2.2.1]
  simp [cliffordCoordMul]

/-- **[BDeSS09b, §2.5]**, p. 22: the (anti-)analytic signals `ℙ^±[f] = ½(f ± H[f])`, i.e.
`H[f] = ℙ⁺[f] − ℙ⁻[f] = (2π)^{−m} ∫ e^{i⟨x, ξ⟩} iη f̂(ξ) dV(ξ)`, for Schwartz `f`. -/
theorem section_2_5_analytic_signal {m : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m))
    (x : EuclideanSpace ℝ (Fin m)) :
    hardyPart m 1 f x - hardyPart m (-1) f x = (((2 * π) ^ m)⁻¹ : ℝ) • ∫ ξ, Complex.exp (Complex.I * ⟪x, ξ⟫) •
      cliffordCoordMul (Complex.I • cliffordC m (euclideanVec (‖ξ‖⁻¹ • ξ))) (cliffordHat f ξ) :=
  hardyPart_sub f x

/-! ## Chapter 3: the Fractional Fourier transform -/

/-! ### §3.2: the classical Fractional Fourier transform -/

/-- **[BDeSS09b, (3.1)]**, p. 23: the normalized Hermite functions
`φₙ(x) = 2^{1/4}/√(2ⁿ n!) exp(−x²/2) Hₙ(x)`. -/
theorem equation_3_1 (n : ℕ) (x : ℝ) :
    hermiteGaussFunction n x =
      (2 : ℝ) ^ (1 / 4 : ℝ) / √(2 ^ n * n.factorial) * Real.exp (-(x ^ 2) / 2) * physHermite n x :=
  hermiteGaussFunction_eq n x

/-- **[BDeSS09b, (3.2)]**, p. 24: `Hₙ(x) = (−1)ⁿ exp(x²) dⁿ/dxⁿ exp(−x²)`. -/
theorem equation_3_2 (n : ℕ) (x : ℝ) :
    physHermite n x = (-1) ^ n * Real.exp (x ^ 2) * iteratedDeriv n (fun y => Real.exp (-y ^ 2)) x :=
  ClassicalAnalysis.physHermite_eq_iteratedDeriv n x

/-- **[BDeSS09b, §3.2]**, p. 24: `⟨φₙ, φₙ'⟩ = δ_{n,n'}` for `⟨f, g⟩ = (2π)^{−1/2} ∫ f g dx`. -/
theorem section_3_2_orthonormal (n k : ℕ) :
    (√(2 * Real.pi))⁻¹ * ∫ x, hermiteGaussFunction n x * hermiteGaussFunction k x = if n = k then 1 else 0 :=
  integral_hermiteGaussFunction_mul n k

/-- **[BDeSS09b, (3.3)]**, p. 24: `𝓕[φₙ] = exp(−inπ/2) φₙ`. -/
theorem equation_3_3 (n : ℕ) (ξ : ℝ) :
    unitaryFourierIntegral (fun x => (hermiteGaussFunction n x : ℂ)) ξ =
      Complex.exp (-(Complex.I * ((Real.pi / 2 * n : ℝ) : ℂ))) * (hermiteGaussFunction n ξ : ℂ) :=
  unitaryFourierIntegral_hermiteGaussFunction n ξ

/-- **[BDeSS09b, §3.2]**, p. 24: the eigenvalue `λₙ = λⁿ` with `λ = exp(−iπ/2)`. -/
theorem section_3_2_lambda (n : ℕ) :
    Complex.exp (-(Complex.I * ((Real.pi / 2 * n : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) ^ n := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- **[BDeSS09b, (3.4)]**, p. 24: `𝓕^a[φₙ] = exp(−inaπ/2) φₙ = λₐⁿ φₙ`, `λₐ = exp(−iα)`, `α = aπ/2`. -/
theorem equation_3_4 (α : ℝ) (n : ℕ) :
    fractionalFourier α (hermiteGaussFunctionLp n) = Complex.exp (-(Complex.I * n * α)) • hermiteGaussFunctionLp n ∧
      Complex.exp (-(Complex.I * n * α)) = Complex.exp (-(Complex.I * α)) ^ n :=
  ⟨fractionalFourier_hermiteGaussFunctionLp α n, by rw [← Complex.exp_nat_mul]; congr 1; ring⟩

/-- **[BDeSS09b, §3.2]**, p. 24: the classical Fourier transform is `𝓕¹`, on `L¹ ∩ L²`. -/
theorem section_3_2_fourier {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (fractionalFourier (Real.pi / 2) (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] unitaryFourierIntegral f :=
  fractionalFourier_pi_div_two_ae_eq hf1 hf2

/-- **[BDeSS09b, §3.2]**, p. 24: `𝓕⁰ = I`. -/
theorem section_3_2_identity : fractionalFourier 0 = ContinuousLinearMap.id ℂ _ :=
  fractionalFourier_zero

/-- **[BDeSS09b, §3.2]**, p. 24: for `α = π` (`a = 2`), `𝓕²[f](ξ) = f(−ξ)` is the parity operator. -/
theorem section_3_2_parity : fractionalFourier Real.pi = (parityL2 ℝ ℂ).toContinuousLinearMap :=
  fractionalFourier_pi

/-- **[BDeSS09b, §3.2]**, p. 24: `𝓕^a = exp(−iα𝓗)`:
`exp(−iα𝓗)[exp(−x²/2)Hₙ(x)] = exp(−inα) exp(−x²/2)Hₙ(x)`, the exponential being the power series. -/
theorem section_3_2_exp (α : ℝ) (n : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ => ((-(Complex.I * α)) ^ j / j.factorial) * ((halfOscillator^[j] (hermiteFunction n) x : ℝ) : ℂ))
      (Complex.exp (-(Complex.I * n * α)) * (hermiteFunction n x : ℂ)) :=
  hasSum_exp_halfOscillator_hermiteFunction α n x

/-- **[BDeSS09b, §3.2]**, p. 24: differentiating with respect to `α` at `α = 0` gives `−i𝓗`. -/
theorem section_3_2_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (fun α : ℝ => Complex.exp (-(Complex.I * n * α)) * (hermiteFunction n x : ℂ))
      (-(Complex.I * ((halfOscillator (hermiteFunction n) x : ℝ) : ℂ))) 0 :=
  hasDerivAt_exp_hermiteFunction n x

/-- **[BDeSS09b, §3.2]**, p. 24: the differential equation `Hₙ″ − 2xHₙ′ + 2nHₙ = 0`. -/
theorem section_3_2_ode (n : ℕ) (x : ℝ) :
    deriv (deriv (physHermite n)) x - 2 * x * deriv (physHermite n) x + 2 * n * physHermite n x = 0 :=
  physHermite_ode n x

/-- **[BDeSS09b, §3.2]**, p. 24: `𝓗 = −½(d²/dx² − x² + 1)` has `𝓗[exp(−x²/2)Hₙ] = n exp(−x²/2)Hₙ`. -/
theorem section_3_2_oscillator (n : ℕ) : halfOscillator (hermiteFunction n) = (n : ℝ) • hermiteFunction n :=
  halfOscillator_hermiteFunction n

/-- **[BDeSS09b, §3.2]**, p. 24: `𝓗 = −½(d²/dx² − x² + 1)`. -/
theorem section_3_2_oscillator_def (u : ℝ → ℝ) (x : ℝ) :
    halfOscillator u x = -(1 / 2) * (deriv (deriv u) x - x ^ 2 * u x + u x) :=
  rfl

/-- **[BDeSS09b, §3.2]**, p. 24: the `φₙ` are an orthonormal basis of `L²(ℝ)`: `f = ∑ₙ aₙ φₙ`, with
`aₙ = (2π)^{−1/2} ∫ φₙ f` (the first form of (3.5)). -/
theorem section_3_2_expansion (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n => hermiteGaussCoeff f n • hermiteGaussFunctionLp n) f :=
  hasSum_hermiteGaussCoeff f

/-- **[BDeSS09b, (3.5)]**, p. 24: `aₙ = (√(2ⁿ n! π √2))^{−1} ∫ Hₙ(x) exp(−x²/2) f(x) dx`. -/
theorem equation_3_5 (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    hermiteGaussCoeff f n = (((√(2 ^ n * n.factorial * Real.pi * √2))⁻¹ : ℝ) : ℂ) *
      ∫ x, ((physHermite n x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ) * f x :=
  hermiteGaussCoeff_eq f n

/-- **[BDeSS09b, (3.6)]**, p. 24: `𝓕^a[f] = ∑ₙ aₙ exp(−inaπ/2) φₙ`. -/
theorem equation_3_6 (α : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n => (hermiteGaussCoeff f n * Complex.exp (-(Complex.I * n * α))) • hermiteGaussFunctionLp n)
      (fractionalFourier α f) :=
  hasSum_fractionalFourier_hermiteGauss α f

/-- **[BDeSS09b, §3.2]**, p. 25: **Mehler's formula**, pointwise for `|w| < 1`:
`∑ₙ (1/(2ⁿ n!)) wⁿ Hₙ(ξ)Hₙ(x) = (1 − w²)^{−1/2} exp((2xξw − w²(ξ² + x²))/(1 − w²))`. -/
theorem section_3_2_mehler {w : ℂ} (hw : ‖w‖ < 1) (ξ x : ℝ) :
    HasSum (fun n => w ^ n * (physHermite n ξ * physHermite n x : ℝ) / ((2 ^ n * n.factorial : ℝ) : ℂ))
      (Complex.exp ((2 * x * ξ * w - w ^ 2 * (ξ ^ 2 + x ^ 2)) / (1 - w ^ 2)) / (1 - w ^ 2) ^ (1 / 2 : ℂ)) :=
  hasSum_physHermite_mehler_classical hw ξ x

/-- **[BDeSS09b, §3.2]**, p. 25: Mehler's formula at `w = exp(−iα)`, as an identity of kernels: for
`f, g ∈ L¹ ∩ L²(ℝ)`, `∑ₙ e^{−inα} ⟨g, ĥₙ⟩⟨ĥₙ, f⟩ = ∫ ḡ(ξ) ∫ K_a(ξ, x) f(x) dx dξ`. -/
theorem section_3_2_mehler_kernel (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1) {f g : ℝ → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2) (hg2 : MemLp g 2) :
    HasSum (fun n : ℕ => Complex.exp (-(Complex.I * n * α)) *
        (inner ℂ (hg2.toLp g) (hermiteHilbertBasis n) * inner ℂ (hermiteHilbertBasis n) (hf2.toLp f)))
      (∫ ξ, (starRingEnd ℂ) (g ξ) * complexMehlerTransform ℝ (Complex.exp (-(Complex.I * α))) f ξ) :=
  hasSum_fractionalFourier_inner α hα hf1 hf2 hg2

/-- **[BDeSS09b, (3.7)]**, p. 25: `𝓕^a[f](ξ) = ∫ K_a(ξ, x) f(x) dx`, for `f ∈ L¹ ∩ L²`, `e^{−2iα} ≠ 1`. -/
theorem equation_3_7 (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1) {f : ℝ → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (fractionalFourier α (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] complexMehlerTransform ℝ (Complex.exp (-(Complex.I * α))) f :=
  fractionalFourier_ae_eq α hα hf1 hf2

/-- **[BDeSS09b, (3.7)]**, p. 25: the kernel `K_a(ξ, x) = (√π √(1 − e^{−2iα}))^{−1}
exp((2xξe^{−iα} − e^{−2iα}(ξ² + x²))/(1 − e^{−2iα})) exp(−(ξ² + x²)/2)`, `w = e^{−iα}`. -/
theorem equation_3_7_kernel {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) (ξ x : ℝ) :
    complexMehlerKernel ℝ w ξ x = (((√Real.pi : ℝ) : ℂ) * (1 - w ^ 2) ^ (1 / 2 : ℂ))⁻¹ *
      Complex.exp ((2 * x * ξ * w - w ^ 2 * (ξ ^ 2 + x ^ 2)) / (1 - w ^ 2)) *
        Complex.exp (-(ξ ^ 2 + x ^ 2) / 2) :=
  complexMehlerKernel_real_eq hw ξ x

/-- **[BDeSS09b, §3.2]**, p. 25: for `0 < |α| < π`, `𝓕^a[f](ξ) = (2π|sin α|)^{−1/2} e^{−(i/2)(πα̂/2 − α)}
e^{(i/2)ξ² cot α} ∫ e^{−ixξ/sin α + (i/2)x² cot α} f(x) dx`, `α̂ = sgn(sin α)`. -/
theorem section_3_2_chirp {α : ℝ} (h0 : 0 < |α|) (h1 : |α| < Real.pi) {f : ℝ → ℂ} (hf1 : Integrable f)
    (hf2 : MemLp f 2) :
    (fractionalFourier α (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] fun ξ =>
      Complex.exp (-(Complex.I / 2 * (Real.pi / 2 * ((SignType.sign (Real.sin α) : SignType) : ℝ) - α))) *
        Complex.exp (Complex.I / 2 * ξ ^ 2 * Real.cot α) / ((√(2 * Real.pi * |Real.sin α|) : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp (-(Complex.I * (x * ξ / Real.sin α)) + Complex.I / 2 * x ^ 2 * Real.cot α) * f x :=
  fractionalFourier_ae_eq_chirp h0 h1 hf1 hf2

/-- **[BDeSS09b, §3.2]**, p. 25: `𝓕^{±π}[f](ξ) = f(−ξ)`. -/
theorem section_3_2_parity_pm :
    fractionalFourier Real.pi = (parityL2 ℝ ℂ).toContinuousLinearMap ∧
      fractionalFourier (-Real.pi) = (parityL2 ℝ ℂ).toContinuousLinearMap :=
  ⟨fractionalFourier_pi, fractionalFourier_neg_pi⟩

/-- **[BDeSS09b, §3.2]**, p. 25: for `|α| > π` the definition is taken modulo `2π`. -/
theorem section_3_2_periodic (α : ℝ) : fractionalFourier (α + 2 * Real.pi) = fractionalFourier α :=
  fractionalFourier_add_two_pi α

/-- **[BDeSS09b, §3.2]**, p. 25: the `m`-dimensional fractional Fourier transform `𝓕^{a₁,…,aₘ}` by tensor
products, `K_{a₁,…,aₘ}(ξ; x) = K_{a₁}(ξ₁, x₁) ⋯ K_{aₘ}(ξₘ, xₘ)`. -/
theorem section_3_2_tensor {m : ℕ} (α : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    tensorFractionalFourier α f ξ =
      ∫ x, (∏ j, complexMehlerKernel ℝ (Complex.exp (-(Complex.I * α j))) (ξ j) (x j)) • f x :=
  rfl

/-! ### §3.3: the multidimensional Fractional Fourier transform -/

/-- **[BDeSS09b, §3.3]**, p. 25: `𝓕[φ_{s,k,j}] = exp(−i(s + k)π/2) φ_{s,k,j}` (Section 2.4). -/
theorem section_3_3_fourier {m : ℕ} (hm : 0 < m) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    unitaryFourierL2 _ _ (hermiteONBVec s k P) =
      Complex.exp (-(Complex.I * ((Real.pi / 2 * (s + k : ℕ) : ℝ) : ℂ))) • hermiteONBVec s k P :=
  unitaryFourierL2_hermiteONBVec hm hP

/-- **[BDeSS09b, §3.3]**, p. 25: the definition `𝓕_C^a[φ_{s,k,j}] = exp(−i(s + k)aπ/2) φ_{s,k,j} =
exp(−i(s + k)α) φ_{s,k,j}`. -/
theorem section_3_3_definition {m : ℕ} (hm : 0 < m) (α : ℝ) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    cliffordFractionalFourier hm α (cliffordHermiteFunctionL2 m s P) =
      Complex.exp (-(Complex.I * ((α * oscillatorEigen (s, k) : ℝ) : ℂ))) • cliffordHermiteFunctionL2 m s P :=
  cliffordSpectralExp_cliffordHermiteFunctionL2 hm _ _ hP

/-- **[BDeSS09b, Proposition 3.1]**, p. 26: `𝓗_C = ½(∂ₓ² − x² − mI)`. -/
theorem proposition_3_1_oscillator {m : ℕ} :
    (schwartzDiracWeyl m).oscillator = (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac *
      (schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : _)) :=
  (schwartzDiracWeyl m).oscillator_eq

/-- **[BDeSS09b, Proposition 3.1]**, p. 26: `𝓗_C = −½(Δₘ − |x|² + mI)`. -/
theorem proposition_3_1_oscillator_laplace {m : ℕ} :
    (schwartzDiracWeyl m).oscillator = -((1 / 2 : ℂ) • ((schwartzDiracWeyl m).laplacian -
      (schwartzDiracWeyl m).normSq + (m : Module.End ℂ (CliffordSchwartz m)))) := by
  rw [DiracWeylSystem.oscillator, ← smul_neg]; congr 1; abel

/-- **[BDeSS09b, Proposition 3.1]**, p. 26: `𝓕_C^a = exp(−iα𝓗_C)`, `exp(−iα𝓗_C) = ∑ₙ (−iα)ⁿ 𝓗_Cⁿ/n!`:
on `φ = exp(−|x|²/2) H_{s,k}(√2x) P_k(√2x)` the series is `exp(−i(s + k)α) φ`. -/
theorem proposition_3_1_series {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (α : ℝ) (s : ℕ) :
    HasSum (fun n : ℕ => ((-(Complex.I * α)) ^ n / n.factorial : ℂ) •
        ((schwartzDiracWeyl m).oscillator ^ n) (cliffordHermiteFunction m s P))
      (Complex.exp (-(Complex.I * α) * ((s + k : ℕ) : ℂ)) • cliffordHermiteFunction m s P) :=
  hasSum_opExpSeries_of_eigen _ (oscillator_cliffordHermiteFunction hP hPm s)

/-- **[BDeSS09b, Proposition 3.1]**, p. 26: `𝓕_C^a = exp(−iα𝓗_C)` on `L²(ℝᵐ)`: the multiplier
`exp(−i(s + k)α)` is `w^{s+k}`, `w = exp(−iα)`. -/
theorem proposition_3_1 {m : ℕ} (hm : 0 < m) (α : ℝ) :
    cliffordFractionalFourier hm α =
      cliffordMehlerOp hm (Complex.exp (-(Complex.I * α))) (norm_cexp_neg_I_mul_le α) :=
  cliffordFractionalFourier_eq_cliffordMehlerOp hm α

/-- **[BDeSS09b, proof of Proposition 3.1]**, p. 26: differentiating at `α = 0`,
`𝓗_C[H_{s,k}(√2x) P_k(√2x) exp(−|x|²/2)] = (s + k) H_{s,k}(√2x) P_k(√2x) exp(−|x|²/2)`. -/
theorem proposition_3_1_eigen {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (s : ℕ) :
    (schwartzDiracWeyl m).oscillator (cliffordHermiteFunction m s P) =
      ((s + k : ℕ) : ℂ) • cliffordHermiteFunction m s P :=
  oscillator_cliffordHermiteFunction hP hPm s

/-- **[BDeSS09b, (3.8)]**, p. 26: `(∂ₓ² − x² − mI)[e^{−|x|²/2} g] = −e^{−|x|²/2}∂ₓ[x g] − x e^{−|x|²/2}∂ₓ g +
e^{−|x|²/2}∂ₓ² g − m e^{−|x|²/2} g`, `g(x) = Q(√2x)`, the derivatives taken through `Q`. -/
theorem equation_3_8 {m : ℕ} (Q : CliffordPolynomial m) :
    ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : Module.End ℂ (CliffordSchwartz m)))
        (gaussPoly m Q) =
      -gaussPoly m (polynomialDirac (polynomialPosition Q)) -
        gaussPoly m (polynomialPosition (polynomialDirac Q)) +
          (2 : ℂ) • gaussPoly m (polynomialDirac (polynomialDirac Q)) - (m : ℂ) • gaussPoly m Q :=
  dirac_sq_sub_pos_sq_gaussPoly Q

/-- **[BDeSS09b, proof of Proposition 3.1]**, p. 26, by Proposition 2.5 (i):
`∂ₓ[x H_{s,k}P_k] = a_{s,k} H_{s,k}P_k + x ∂ₓ[H_{s,k}P_k]`. -/
theorem proposition_3_1_proof_i {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (s : ℕ) :
    polynomialDirac (polynomialPosition (cliffordHermite s P)) =
      hermitePositionDiracConstant m k s • cliffordHermite s P +
        polynomialPosition (polynomialDirac (cliffordHermite s P)) :=
  polynomialDirac_polynomialPosition_cliffordHermite hP hPm s

/-- **[BDeSS09b, proof of Proposition 3.1]**, p. 26: (3.8) becomes
`(∂ₓ² − x² − mI)φ = e^{−|x|²/2}{∂ₓ²g − 2x∂ₓg − (a_{s,k} + m)g}`. -/
theorem proposition_3_1_proof_2 {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (s : ℕ) :
    ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : Module.End ℂ (CliffordSchwartz m)))
        (cliffordHermiteFunction m s P) =
      (2 : ℂ) • gaussPoly m (polynomialDirac (polynomialDirac (cliffordHermite s P))) -
        (2 : ℂ) • gaussPoly m (polynomialPosition (polynomialDirac (cliffordHermite s P))) -
          ((hermitePositionDiracConstant m k s + m : ℝ) : ℂ) • cliffordHermiteFunction m s P :=
  dirac_sq_sub_pos_sq_cliffordHermiteFunction hP hPm s

/-- **[BDeSS09b, proof of Proposition 3.1]**, p. 26, by Proposition 2.5 (iii):
`∂ₓ²[H_{s,k}P_k] − x∂ₓ[H_{s,k}P_k] = C_{s,k} H_{s,k}P_k` (in `√2x`: `∂ₓ²g − 2x∂ₓg = 2C_{s,k}g`). -/
theorem proposition_3_1_proof_iii {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (s : ℕ) :
    polynomialDirac (polynomialDirac (cliffordHermite s P)) -
        polynomialPosition (polynomialDirac (cliffordHermite s P)) =
      positionPowerDiracConstant m k s • cliffordHermite s P :=
  polynomialDirac_sub_polynomialPosition_cliffordHermite hP hPm s

/-- **[BDeSS09b, proof of Proposition 3.1]**, p. 27: `½(∂ₓ² − x² − mI)φ = ½(2C_{s,k} − a_{s,k} − m)φ =
(s + k)φ`. -/
theorem proposition_3_1_proof_3 {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (s : ℕ) :
    (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : Module.End ℂ (CliffordSchwartz m)))
        (cliffordHermiteFunction m s P) =
      (((1 / 2) * (2 * positionPowerDiracConstant m k s - hermitePositionDiracConstant m k s - m) : ℝ) : ℂ) •
        cliffordHermiteFunction m s P ∧
    (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : Module.End ℂ (CliffordSchwartz m)))
        (cliffordHermiteFunction m s P) = ((s + k : ℕ) : ℂ) • cliffordHermiteFunction m s P :=
  half_dirac_sq_sub_pos_sq_cliffordHermiteFunction hP hPm s

/-- **[BDeSS09b, proof of Proposition 3.1]**, p. 27: for all `s`, `2C_{s,k} − a_{s,k} − m = 2s + 2k`. -/
theorem proposition_3_1_proof_4 {m : ℕ} (k s : ℕ) :
    2 * positionPowerDiracConstant m k s - hermitePositionDiracConstant m k s - m = 2 * s + 2 * k :=
  two_mul_positionPowerDiracConstant_sub k s

/-- **[BDeSS09b, §3.3]**, p. 27: `𝓕_C^a` coincides with the tensorial `𝓕^{a,…,a}`. -/
theorem section_3_3_tensor {m : ℕ} (hm : 0 < m) (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1)
    {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (cliffordFractionalFourier hm α (hf2.toLp f) : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume]
      tensorFractionalFourier (fun _ => α) f :=
  cliffordFractionalFourier_ae_eq_tensor hm α hα hf1 hf2

/-! ### §3.4: the Mehler formula for the generalized Clifford–Hermite polynomials -/

/-- **[BDeSS09b, §3.4]**, p. 27: `f = ∑_{s,k,j} φ_{s,k,j} a_{s,k,j}` for `f ∈ L²(ℝᵐ)`. -/
theorem section_3_4_expansion {m : ℕ} (hm : 0 < m) {J : ℕ → Type*} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {Q : ∀ k, J k → CliffordPolynomial m} (hQ : ∀ k, IsSphereOrthonormalBasis k (Q k)) (f : ComplexCliffordL2 m) :
    HasSum (fun σ => (hermiteONBHilbertBasis hm hQ).repr f σ • hermiteONBHilbertBasis hm hQ σ) f :=
  (hermiteONBHilbertBasis hm hQ).hasSum_repr f

/-- **[BDeSS09b, (3.9)]**, p. 27: `a_{s,k,j} = ⟨φ_{s,k,j}, f⟩ = ∫ φ_{s,k,j}† f dV`. -/
theorem equation_3_9 {m : ℕ} (hm : 0 < m) {J : ℕ → Type*} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {Q : ∀ k, J k → CliffordPolynomial m} (hQ : ∀ k, IsSphereOrthonormalBasis k (Q k)) (f : ComplexCliffordL2 m)
    (σ : Σ p : ℕ × ℕ, J p.2) :
    (hermiteONBHilbertBasis hm hQ).repr f σ = inner ℂ (hermiteONBHilbertBasis hm hQ σ) f :=
  (hermiteONBHilbertBasis hm hQ).repr_apply_apply f σ

/-- **[BDeSS09b, §3.4]**, p. 27: the series form `𝓕_C^a[f] = ∑_{s,k,j} exp(−i(s + k)α) φ_{s,k,j} a_{s,k,j}`,
grouped as `∑_{s,k} exp(−i(s + k)α) P_{s,k} f`. -/
theorem section_3_4_series {m : ℕ} (hm : 0 < m) (α : ℝ) (f : ComplexCliffordL2 m) :
    HasSum (fun p : ℕ × ℕ => Complex.exp (-(Complex.I * ((p.1 + p.2 : ℕ) : ℂ) * α)) •
      (cliffordHermitePiece m p).starProjection f) (cliffordFractionalFourier hm α f) :=
  hasSum_cliffordFractionalFourier hm α f

/-- **[BDeSS09b, (3.10)]**, p. 27: with `a_{s,k,j}` replaced by (3.9),
`P_{s,k} f = ∑_j φ_{s,k,j} ∫ φ_{s,k,j}† f dV`, `φ_{s,k,j}(x) = 2^{m/4}γ_{s,k}^{−1/2} H_{s,k}(√2x)P_k^{(j)}(√2x)
exp(−|x|²/2)`. -/
theorem equation_3_10 {m : ℕ} (hm : 0 < m) {J : ℕ → Type*} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {Q : ∀ k, J k → CliffordPolynomial m} (hQ : ∀ k, IsSphereOrthonormalBasis k (Q k)) (s k : ℕ)
    (f : ComplexCliffordL2 m) :
    (cliffordHermitePiece m (s, k)).starProjection f =
      ∑ i, inner ℂ (hermiteONBVec s k (Q k i)) f • hermiteONBVec s k (Q k i) :=
  starProjection_cliffordHermitePiece hm (hQ k) s f

/-- **[BDeSS09b, (3.10)]**, p. 27: the basis functions
`φ_{s,k,j}(x) = 2^{m/4} γ_{s,k}^{−1/2} H_{s,k}(√2x) P_k^{(j)}(√2x) exp(−|x|²/2)`. -/
theorem equation_3_10_basis {m : ℕ} (s k : ℕ) (P : CliffordPolynomial m) (z : EuclideanSpace ℝ (Fin m)) :
    hermiteONBFun s k P z = cliffordC m ((√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m s k) *
      Real.exp (-(‖z‖ ^ 2) / 2)) • cliffordPolynomialRealize m (cliffordHermite s P) fun j => √2 * z j) :=
  hermiteONBFun_eq_cliffordC s k P z

/-- **[BDeSS09b, (3.11)]**, p. 28: `𝓕_C^a[f](ξ) = ∫ K_a(ξ₁, x₁) ⋯ K_a(ξₘ, xₘ) f(x) dV(x)`, for
`f ∈ L¹ ∩ L²`, `e^{−2iα} ≠ 1`. -/
theorem equation_3_11 {m : ℕ} (hm : 0 < m) (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1)
    {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (cliffordFractionalFourier hm α (hf2.toLp f) : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume]
      complexMehlerTransform _ (Complex.exp (-(Complex.I * α))) f :=
  cliffordFractionalFourier_ae_eq hm α hα hf1 hf2

/-- **[BDeSS09b, (3.11)]**, p. 28: `K_a(ξ₁, x₁) ⋯ K_a(ξₘ, xₘ) = (√π √(1 − e^{−2iα}))^{−m}
exp(2⟨x, ξ⟩e^{−iα}/(1 − e^{−2iα})) exp(−(|x|² + |ξ|²)e^{−2iα}/(1 − e^{−2iα})) exp(−(|x|² + |ξ|²)/2)`. -/
theorem equation_3_11_kernel {m : ℕ} (w : ℂ) (x ξ : EuclideanSpace ℝ (Fin m)) :
    ∏ j, complexMehlerKernel ℝ w (ξ j) (x j) = complexMehlerKernel (EuclideanSpace ℝ (Fin m)) w ξ x :=
  prod_complexMehlerKernel m w x ξ

/-- **[BDeSS09b, (3.11)]**, p. 28: the constant `(√π √(1 − e^{−2iα}))^{−m}`. -/
theorem equation_3_11_constant {m : ℕ} {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) :
    mehlerConst (EuclideanSpace ℝ (Fin m)) w =
      (((Real.sqrt Real.pi : ℝ) : ℂ) * (1 - w ^ 2) ^ (1 / 2 : ℂ))⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) :=
  mehlerConst_eq_inv_pow hw

/-- **[BDeSS09b, Theorem 3.1]**, p. 28, **the Mehler formula for the generalized Clifford–Hermite
polynomials**, `|w| < 1`: `∑_s ∑_k (w^{s+k}/γ_{s,k}) H_{s,k}(√2ξ) (∑_j P_k^{(j)}(√2ξ) (P_k^{(j)}(√2x))†)
(H_{s,k}(√2x))† = ((2π)^{−1/2}(1 − w²)^{−1/2})ᵐ exp((2⟨x, ξ⟩w − (|x|² + |ξ|²)w²)/(1 − w²))`. -/
theorem theorem_3_1 {m : ℕ} (hm : 0 < m) {J : ℕ → Type*} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    {Q : ∀ k, J k → CliffordPolynomial m} (hQ : ∀ k, IsSphereOrthonormalBasis k (Q k)) {w : ℂ} (hw : ‖w‖ < 1)
    (x ξ : EuclideanSpace ℝ (Fin m)) :
    (∀ s, Summable fun k => (w ^ (s + k) / (cliffordHermiteTransformConst m s k : ℂ)) •
        (((2 : ℂ) ^ m)⁻¹ • ∑ i, cliffordC m (hermitePsi s (Q k i) ξ * cliffordConj (hermitePsi s (Q k i) x)))) ∧
      HasSum (fun s => ∑' k, (w ^ (s + k) / (cliffordHermiteTransformConst m s k : ℂ)) •
        (((2 : ℂ) ^ m)⁻¹ • ∑ i, cliffordC m (hermitePsi s (Q k i) ξ * cliffordConj (hermitePsi s (Q k i) x))))
      ((((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (1 - w ^ 2) ^ (-(1 / 2 : ℂ))) ^ m *
        Complex.exp ((2 * (⟪x, ξ⟫ : ℂ) * w - ((‖x‖ ^ 2 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * w ^ 2) / (1 - w ^ 2))) •
          cliffordC m 1) :=
  hasSum_hermitePsi_mehler_iterated hm hQ hw x ξ

/-- **[BDeSS09b, Theorem 3.1]**, p. 28, at `w = exp(−iα)`, as an identity of kernels: for
`f, g ∈ L¹ ∩ L²(ℝᵐ)`, `∑_{s,k} exp(−i(s + k)α) ⟨P_{s,k} g, P_{s,k} f⟩ =
∫ ⟨g(ξ), ∫ K_{e^{−iα}}(ξ, x) f(x) dV(x)⟩ dV(ξ)`. -/
theorem theorem_3_1_kernel {m : ℕ} (hm : 0 < m) (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1)
    {f g : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg2 : MemLp g 2) :
    HasSum (fun p : ℕ × ℕ => Complex.exp (-(Complex.I * ((p.1 + p.2 : ℕ) : ℂ) * α)) *
        inner ℂ ((cliffordHermitePiece m p).starProjection (hg2.toLp g))
          ((cliffordHermitePiece m p).starProjection (hf2.toLp f)))
      (∫ y, inner ℂ (g y) (complexMehlerTransform _ (Complex.exp (-(Complex.I * α))) f y)) :=
  hasSum_cliffordFractionalFourier_inner hm α hα hf1 hf2 hg2

/-- **[BDeSS09b, Theorem 3.1]**, p. 28: the terms of the kernel identity in the basis,
`⟨P_{s,k} g, P_{s,k} f⟩ = ∑_j ⟨g, φ_{s,k,j}⟩⟨φ_{s,k,j}, f⟩`. -/
theorem theorem_3_1_kernel_terms {m : ℕ} (hm : 0 < m) {J : ℕ → Type*} [∀ k, Fintype (J k)]
    [∀ k, DecidableEq (J k)] {Q : ∀ k, J k → CliffordPolynomial m} (hQ : ∀ k, IsSphereOrthonormalBasis k (Q k))
    (s k : ℕ) (f g : ComplexCliffordL2 m) :
    inner ℂ ((cliffordHermitePiece m (s, k)).starProjection g) ((cliffordHermitePiece m (s, k)).starProjection f) =
      ∑ i, inner ℂ g (hermiteONBVec s k (Q k i)) * inner ℂ (hermiteONBVec s k (Q k i)) f :=
  inner_starProjection_cliffordHermitePiece hm (hQ k) s f g

/-! ### Errata -/

/-- **[BDeSS09b, §2.5]**, p. 21, as printed: "the Cauchy integral is a linear isomorphism between
`L₂(ℝᵐ, dV(x))` and `H²(ℝ^{m+1}_+)`" is false: some `f ≠ 0` in `L₂(ℝᵐ)` (in `H²(ℝᵐ)^⊥`) has `C[f] = 0` on
`x₀ > 0`, `m ≥ 1` (the isomorphism is `H²(ℝᵐ) ≅ H²(ℝ^{m+1}_+)`, `section_2_5_cauchy_isomorphism`). -/
theorem section_2_5_cauchy_isomorphism_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → cauchyTransformL2 m f q = 0) → f = 0 := fun h => by
  obtain ⟨f, hf, h0⟩ := exists_ne_zero_cauchyTransformL2_eq_zero hm
  exact hf (h f h0)

/-- **[BDeSS09b, §2.5]**, p. 21, as printed: `𝓕[(2/A_{m+1}) Pv x̄/|x|^{m+1}](ξ) = iξ/|ξ|`, with `𝓕` the transform
(2.6) normalized by `(2π)^{−m/2}`, is false: at `m = 1` the transform is `(2π)^{−1/2} iξ/|ξ|`
(`section_2_5_hilbert_kernel_fourier`); the printed value is that of the unnormalized transform, the one for which
the convolution theorem gives the next display `𝓕[H[f]] = iη 𝓕[f]`. -/
theorem section_2_5_hilbert_kernel_fourier_printed :
    ¬ ∀ m : ℕ, 0 < m → ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m),
      IsFunctionDist (unitaryFourierDist _ ℂ (hilbertFamily m ℓ))
        (fun ξ => Complex.I * ((‖ξ‖ : ℂ) ^ (-1 : ℂ) * (ℓ (vecAt m ξ) : ℂ))) :=
  not_forall_unitaryFourierDist_hilbertFamily_printed

end PartB

section PartC

variable {m : ℕ}

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ₂" => CliffordCoordVec 2

/-! ## §4.1: Introduction -/

/-- **[BDeSS09b, §4.1]**, p. 29: Bülow and Sommer's quaternionic Fourier transform
`F^q[f](u₁, u₂) = ∫ exp(−2πiu₁x₁) f(x₁, x₂) exp(−2πju₂x₂) dV(x)`. -/
theorem section_4_1_quaternionic (f : ℝ × ℝ → Quaternion ℝ) (u : ℝ × ℝ) :
    quatFourier f u =
      ∫ x : ℝ × ℝ, quatExpI (-(2 * π * u.1 * x.1)) * f x * quatExpJ (-(2 * π * u.2 * x.2)) :=
  rfl

/-- **[BDeSS09b, §4.1]**, p. 29: the Clifford–Fourier transform of Bülow and Sommer
`F^cl[f](u) = ∫ f(x) exp(−2πe₁u₁x₁) ⋯ exp(−2πe_m u_m x_m) dV(x)`, in `ℝ_{0,m}`. -/
theorem section_4_1_clifford (f : EuclideanPoint m → EuclideanCliffordCoordinates m) (u : EuclideanPoint m) :
    kernelTransformRight (List.finRange m) f (-(2 * π) • u) = ∫ x, cliffordMulCoord m (f x)
      (euclideanCliffordCoordinateEquiv m (cliffordExpProduct x (List.finRange m) (-(2 * π) • u))) :=
  rfl

/-- **[BDeSS09b, §4.1]**, p. 29: the kernel `exp(−2πe₁u₁x₁) ⋯ exp(−2πe_m u_m x_m)`,
`exp(θeⱼ) = cos θ + eⱼ sin θ`. -/
theorem section_4_1_clifford_kernel (x u : EuclideanPoint m) :
    cliffordExpProduct x (List.finRange m) (-(2 * π) • u) =
      (List.ofFn fun j : Fin m => Real.cos (2 * π * u j * x j) • (1 : EuclideanCliffordAlgebra m) -
        Real.sin (2 * π * u j * x j) • euclideanCliffordGenerator j).prod :=
  cliffordExpProduct_neg_two_pi x u

/-- **[BDeSS09b, §4.1]**, p. 29: "for `m = 1` this Clifford–Fourier transform reduces to the
standard Fourier transform on the real line" (`e₁` read as `i`). -/
theorem section_4_1_clifford_one (f : ℝ → EuclideanCliffordAlgebra 1) (u : ℝ) :
    ∫ x : ℝ, euclideanComplexEquiv (f x * cliffordExpProduct (fun _ => x) (List.finRange 1)
        (fun _ => -(2 * π * u))) =
      ∫ x : ℝ, Complex.exp (-(2 * π * u * x : ℝ) * Complex.I) * euclideanComplexEquiv (f x) :=
  integral_euclideanComplexEquiv_mul_cliffordExpProduct f u

/-- **[BDeSS09b, §4.1]**, p. 29: "for `m = 2` the quaternionic Fourier transform is reobtained when
restricting to real signals", under `ℝ_{0,2} ≅ ℍ`. -/
theorem section_4_1_clifford_two (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    ∫ x : ℝ × ℝ, cliffordQuaternionEquiv (algebraMap ℝ _ (f x) *
        cliffordExpProduct ![x.1, x.2] (List.finRange 2) ![-(2 * π * u.1), -(2 * π * u.2)]) =
      quatFourier (fun x => (f x : Quaternion ℝ)) u :=
  integral_cliffordQuaternionEquiv_mul_cliffordExpProduct f u

/-- **[BDeSS09b, §4.1]**, p. 30: Felsberg's kernel `exp(−2πI⟨u, x⟩)` uses the pseudoscalars
`I = e₁e₂` of `ℝ_{2,0}` and `I = e₁e₂e₃` of `ℝ_{3,0}`, both square roots of `−1`, the latter
central. -/
theorem section_4_1_felsberg :
    sigPseudoscalar 2 0 * sigPseudoscalar 2 0 = -1 ∧ sigPseudoscalar 3 0 * sigPseudoscalar 3 0 = -1 ∧
      sigPseudoscalar 3 0 ∈ Subalgebra.center ℝ (SigCliffordAlgebra 3 0) :=
  ⟨(sigPseudoscalar_mul_self_eq_neg_one_iff 2).2 (by norm_num),
    (sigPseudoscalar_mul_self_eq_neg_one_iff 3).2 (by norm_num), sigPseudoscalar_mem_center (by decide)⟩

/-- **[BDeSS09b, §4.1]**, p. 30: the two-dimensional Ebling–Scheuermann transform with the kernel
`exp(−e₁e₂(ξ₁x₁ + ξ₂x₂))`. -/
theorem section_4_1_ebling (f : E2 → ℂ₂) (y : E2) :
    eblingScheuermannFourier f y = ∫ x, cliffordMulC (planeExp (-⟪x, y⟫)) (f x) :=
  rfl

/-- **[BDeSS09b, §4.1]**, p. 30: the factorization of the Laplace operator, `Δ_m = −∂²`. -/
theorem section_4_1_laplace :
    (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac = -(schwartzDiracWeyl m).laplacian :=
  (schwartzDiracWeyl m).dirac_mul_dirac

/-- **[BDeSS09b, §4.1]**, p. 30: `𝓕 = exp(−iπ/2 𝓗)` on `L²(ℝᵐ; ℂ_m)`. -/
theorem section_4_1_exp (hm : 0 < m) : fourierL2 m = oscillatorExp hm :=
  fourierL2_eq_oscillatorExp hm

/-- **[BDeSS09b, §4.1]**, p. 30: `𝓕 = ∑ₖ (1/k!)(−iπ/2)ᵏ 𝓗ᵏ`, the series on the span of the
Clifford–Hermite functions. -/
theorem section_4_1_series (hm : 0 < m) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    HasSum (fun n : ℕ => ((-(Complex.I * ((π / 2 : ℝ) : ℂ))) ^ n / n.factorial : ℂ) •
      ((schwartzDiracWeyl m).oscillator ^ n) f) (unitaryFourier _ _ f) :=
  hasSum_oscillator_unitaryFourier hm hf

/-- **[BDeSS09b, §4.1]**, p. 30: `𝓗 = ½(−Δ_m + r² − m)`. -/
theorem section_4_1_oscillator :
    (schwartzDiracWeyl m).oscillator = (1 / 2 : ℂ) • (-(schwartzDiracWeyl m).laplacian +
      (schwartzDiracWeyl m).normSq - (m : _)) :=
  rfl

/-- **[BDeSS09b, §4.1]**, p. 30: `𝓗` splits into the Clifford-valued operators `𝓗^± = 𝓗 ± Γ`
containing `Γ`, `𝓗^+ + 𝓗^− = 2𝓗`. -/
theorem section_4_1_split :
    (schwartzDiracWeyl m).opOne + ((schwartzDiracWeyl m).opTwo - (m : _)) =
      (2 : ℂ) • (schwartzDiracWeyl m).oscillator :=
  (schwartzDiracWeyl m).opOne_add_opTwo_sub_natCast.1

/-- **[BDeSS09b, §4.1]**, p. 30: the pair `𝓕_{𝓗^±}`, "the harmonic average of which is precisely the
standard Fourier transform": `𝓕_{𝓗^+} 𝓕_{𝓗^−} = 𝓕_{𝓗^−} 𝓕_{𝓗^+} = 𝓕²`. -/
theorem section_4_1_harmonic_average (hm : 0 < m) :
    (evenCliffordFourierL2 hm 1).comp (evenCliffordFourierL2 hm (-1)) =
        (fourierL2 m).comp (fourierL2 m) ∧
      (evenCliffordFourierL2 hm (-1)).comp (evenCliffordFourierL2 hm 1) =
        (fourierL2 m).comp (fourierL2 m) :=
  evenCliffordFourierL2_comp hm

/-! ## §4.2.1: Monogenic operators -/

/-- **[BDeSS09b, §4.2.1]**, p. 31: the monogenic decomposition `R_k = ∑_{s=0}^k xˢ P_{k−s}`, the
pieces `xˢ M⁺_ℓ(k − s)` of the homogeneous polynomials of degree `k` independent and spanning. -/
theorem section_4_2_1_decomposition (hm : 0 < m) (k : ℕ) :
    iSupIndep (positionMonogenicPiece m k) ∧
      ⨆ s, positionMonogenicPiece m k s = (homogeneousCliffordSubmodule m k).restrictScalars ℝ :=
  cliffordFischer_internal_directSum hm k

/-- **[BDeSS09b, §4.2.1]**, pp. 31–32: `𝒫 = ⨁ M_{s,k}`, `M_{s,k} = {xˢ P_k : P_k ∈ M⁺_ℓ(k)}`, the
simultaneous eigenspaces of `E` and `Γ`. -/
theorem section_4_2_1_fischer (hm : 0 < m) :
    IsJointEigenDecomposition (polynomialEulerRealEnd m) polynomialAngularLinearMap
      (cliffordFischerPiece m) (cliffordFischerEigen m) :=
  isJointEigenDecomposition_fischer hm

/-- **[BDeSS09b, (4.1)]**, p. 32: the monogenic decomposition `A = ∑_{λ,κ} A_{λ,κ}` of a Clifford
polynomial operator, each `A_{λ,κ}` transforming every `M_{s,k}` into one `M_{s',k'}`. -/
theorem equation_4_1 (hm : 0 < m) (A : Module.End ℝ (CliffordPolynomial m)) :
    ∃ Ap : ℤ × ℤ → Module.End ℝ (CliffordPolynomial m),
      (∀ p : ℤ × ℤ, IsLadder (polynomialEulerRealEnd m) polynomialAngularLinearMap (Ap p)
        ((p.1 : ℤ) : ℝ) ((p.2 : ℤ) : ℝ)) ∧
      (∀ p i, ∀ v ∈ cliffordFischerPiece m i, Ap p v ∈ ⨆ (j) (_ : (((cliffordFischerEigen m j).1 : ℤ) : ℝ) =
        ((cliffordFischerEigen m i).1 : ℤ) + ((p.1 : ℤ) : ℝ) ∧
          (((cliffordFischerEigen m j).2 : ℤ) : ℝ) = ((cliffordFischerEigen m i).2 : ℤ) + ((p.2 : ℤ) : ℝ)),
            cliffordFischerPiece m j) ∧
      ∀ v, (Function.support fun p => Ap p v).Finite ∧ A v = ∑ᶠ p, Ap p v :=
  exists_monogenic_decomposition hm A

/-- **[BDeSS09b, §4.2.1]**, p. 32: `𝓜 = ∑_{s,k} ⊕ 𝓜_{s,k}`, the sum direct. -/
theorem section_4_2_1_space (hm : 0 < m) :
    cliffordHermiteSpan m = ⨆ i, cliffordHermiteSpanPiece m i ∧ DirectSum.IsInternal (pieceM m) :=
  ⟨cliffordHermiteSpan_eq_iSup, (isJointEigenDecomposition hm).isInternal⟩

/-- **[BDeSS09b, §4.2.1]**, p. 32: `ψ_{s,k,j}(x) = exp(−|x|²/2) H_{s,k}(√2x) P_k^{(j)}(√2x)`. -/
theorem section_4_2_1_basis_function (s : ℕ) (P : CliffordPolynomial m) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m s P x = Real.exp (-(‖x‖ ^ 2) / 2) •
      cliffordC m (cliffordPolynomialRealize m (cliffordHermite s P) (fun j => √2 * x j)) :=
  cliffordHermiteFunction_apply s P x

/-- **[BDeSS09b, (4.2)]**, p. 32: the `ψ_{s,k,j}` constitute an orthogonal basis of
`L²(ℝᵐ, dV(x))`, so that `𝓜̄ = L²(ℝᵐ, dV(x))`: `L²(ℝᵐ; ℂ_m)` is the Hilbert sum of the
`𝒱_{s,k} = span_ℂ {ψ_{s,P} : P ∈ M⁺_ℓ(k)}`. -/
theorem equation_4_2 (hm : 0 < m) :
    IsHilbertSum ℂ (fun i => cliffordHermitePiece m i) fun i => (cliffordHermitePiece m i).subtypeₗᵢ :=
  cliffordHermitePiece_isHilbertSum hm

/-- **[BDeSS09b, §4.2.1]**, p. 32: `O₁ = ½(∂ − x)(∂ + x)` and `O₂ = ½(∂ + x)(∂ − x)`. -/
theorem section_4_2_1_operators :
    (schwartzDiracWeyl m).opOne = (1 / 2 : ℂ) • (((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) *
        ((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos)) ∧
      (schwartzDiracWeyl m).opTwo = (1 / 2 : ℂ) • (((schwartzDiracWeyl m).dirac +
        (schwartzDiracWeyl m).pos) * ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos)) :=
  ⟨rfl, rfl⟩

/-- **[BDeSS09b, §4.2.1]**, p. 32 (and §4.2.2, p. 33): the `𝓜_{s,k}` are the simultaneous
eigenspaces of `O₁` and `O₂`, with distinct eigenvalue pairs `(C_{s,k}, C_{s+1,k})`. -/
theorem section_4_2_1_eigenspaces (hm : 0 < m) :
    IsJointEigenDecomposition (opOneM m) (opTwoM m) (pieceM m) (chEigen m) :=
  isJointEigenDecomposition hm

/-! ## §4.2.2: The operators `O₁` and `O₂` -/

/-- **[BDeSS09b, Proposition 4.1 (i)]**, p. 32: `O₁ = ½(∂² − x²) + (Γ − m/2)`. -/
theorem proposition_4_1_i :
    (schwartzDiracWeyl m).opOne = (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac *
      (schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos) +
        ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) :=
  (schwartzDiracWeyl m).opOne_eq

/-- **[BDeSS09b, Proposition 4.1 (ii)]**, p. 32: `O₂ = ½(∂² − x²) − (Γ − m/2)`. -/
theorem proposition_4_1_ii :
    (schwartzDiracWeyl m).opTwo = (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac *
      (schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos) -
        ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) :=
  (schwartzDiracWeyl m).opTwo_eq

/-- **[BDeSS09b, Proposition 4.1 (iii)]**, p. 32: `O₁ + O₂ = ∂² − x²`. -/
theorem proposition_4_1_iii :
    (schwartzDiracWeyl m).opOne + (schwartzDiracWeyl m).opTwo =
      (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos :=
  (schwartzDiracWeyl m).opOne_add_opTwo.1

/-- **[BDeSS09b, Proposition 4.1 (iv)]**, p. 32: `O₁ − O₂ = 2(Γ − m/2)`. -/
theorem proposition_4_1_iv :
    (schwartzDiracWeyl m).opOne - (schwartzDiracWeyl m).opTwo =
      (2 : ℂ) • ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) :=
  (schwartzDiracWeyl m).opOne_sub_opTwo

/-- **[BDeSS09b, Proposition 4.1 (v)]**, p. 33: `O₁` and `O₂` are commuting operators. -/
theorem proposition_4_1_v :
    (schwartzDiracWeyl m).opOne * (schwartzDiracWeyl m).opTwo =
      (schwartzDiracWeyl m).opTwo * (schwartzDiracWeyl m).opOne :=
  (schwartzDiracWeyl m).opOne_commute_opTwo

/-- **[BDeSS09b, Proposition 4.1 (vi)]**, p. 33: `O₁[ψ_{s,k,j}] = C_{s,k} ψ_{s,k,j}`. -/
theorem proposition_4_1_vi {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    (schwartzDiracWeyl m).opOne (cliffordHermiteFunction m s P) =
      (positionPowerDiracConstant m k s : ℂ) • cliffordHermiteFunction m s P :=
  opOne_cliffordHermiteFunction hP hPm s

/-- **[BDeSS09b, Proposition 4.1 (vii)]**, p. 33: `O₂[ψ_{s,k,j}] = C_{s+1,k} ψ_{s,k,j}`. -/
theorem proposition_4_1_vii {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    (schwartzDiracWeyl m).opTwo (cliffordHermiteFunction m s P) =
      (positionPowerDiracConstant m k (s + 1) : ℂ) • cliffordHermiteFunction m s P :=
  opTwo_cliffordHermiteFunction hP hPm s

/-- **[BDeSS09b, Proposition 4.1, proof of (i)(ii)]**, p. 33: `Γ = −½(x∂ − ∂x − m)`. -/
theorem proposition_4_1_proof_gamma :
    (schwartzDiracWeyl m).gamma = -((1 / 2 : ℂ) • ((schwartzDiracWeyl m).pos *
      (schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos - (m : _))) :=
  (schwartzDiracWeyl m).gamma_eq

/-- **[BDeSS09b, Proposition 4.1, proof of (v)]**, p. 33: `Γ` commutes with `Δ_m` and with `r`
(read as `r²`). -/
theorem proposition_4_1_proof_commute :
    (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).laplacian =
        (schwartzDiracWeyl m).laplacian * (schwartzDiracWeyl m).gamma ∧
      (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).normSq =
        (schwartzDiracWeyl m).normSq * (schwartzDiracWeyl m).gamma :=
  ⟨(schwartzDiracWeyl m).gamma_commute_laplacian, (schwartzDiracWeyl m).gamma_commute_normSq⟩

/-- **[BDeSS09b, Proposition 4.1, proof of (v)]**, p. 33: `[½(∂² − x²), Γ] = [½(−Δ_m + r²), Γ] = 0`. -/
theorem proposition_4_1_proof_halfOsc :
    (schwartzDiracWeyl m).halfOsc = (1 / 2 : ℂ) •
        (-(schwartzDiracWeyl m).laplacian + (schwartzDiracWeyl m).normSq) ∧
      Commute (schwartzDiracWeyl m).gamma (schwartzDiracWeyl m).halfOsc :=
  ⟨(schwartzDiracWeyl m).halfOsc_eq, (schwartzDiracWeyl m).gamma_commute_halfOsc⟩

/-- **[BDeSS09b, (4.3)]**, p. 33: `(∂ − x)[e^{−|x|²/2} Q(√2x)] = e^{−|x|²/2}(∂ − 2x)[Q(√2x)]
= −√2 e^{−|x|²/2} ((x − ∂)Q)(√2x)`, read through `Q ↦ e^{−|x|²/2} Q(√2x)`. -/
theorem equation_4_3 (Q : CliffordPolynomial m) :
    ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) (gaussPoly m Q) =
      -((√2 : ℂ) • gaussPoly m (cliffordHermiteStep m Q)) :=
  dirac_sub_pos_gaussPoly Q

/-- **[BDeSS09b, Proposition 4.1, proof]**, p. 33, with formula (2.9):
`(x − ∂)(H_{s,k} P_k) = H_{s+1,k} P_k`, which is `(2x − ∂)[H_{s,k}(√2x)P_k(√2x)] =
√2 H_{s+1,k}(√2x) P_k(√2x)` after the scaling. -/
theorem section_4_2_2_recurrence (s : ℕ) (f : CliffordPolynomial m) :
    cliffordHermite (s + 1) f =
      polynomialPosition (cliffordHermite s f) - polynomialDirac (cliffordHermite s f) :=
  cliffordHermite_succ s f

/-- **[BDeSS09b, (4.4)]**, p. 33: `(∂ − x)[ψ_{s,k,j}] = −√2 ψ_{s+1,k,j}`. -/
theorem equation_4_4 (s : ℕ) (P : CliffordPolynomial m) :
    ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m s P) =
      -((√2 : ℂ) • cliffordHermiteFunction m (s + 1) P) :=
  dirac_sub_pos_cliffordHermiteFunction s P

/-- **[BDeSS09b, Proposition 4.1, proof]**, p. 33: `(∂ + x)[e^{−|x|²/2} Q(√2x)] =
e^{−|x|²/2} ∂[Q(√2x)] = √2 e^{−|x|²/2} (∂Q)(√2x)`. -/
theorem section_4_2_2_annihilation_gauss (Q : CliffordPolynomial m) :
    ((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) (gaussPoly m Q) =
      (√2 : ℂ) • gaussPoly m (polynomialDirac Q) :=
  dirac_add_pos_gaussPoly Q

/-- **[BDeSS09b, Proposition 4.1, proof]**, p. 33, with Proposition 2.5 (ii):
`∂(H_{s,k} P_k) = −C_{s,k} H_{s−1,k} P_k`, i.e. `∂[H_{s,k}(√2x)P_k(√2x)] =
−√2 C_{s,k} H_{s−1,k}(√2x) P_k(√2x)` after the scaling. -/
theorem section_4_2_2_dirac {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (s : ℕ) :
    polynomialDirac (cliffordHermite (s + 1) M) =
      -(positionPowerDiracConstant m k (s + 1) • cliffordHermite s M) :=
  polynomialDirac_cliffordHermite_succ hM hmono s

/-- **[BDeSS09b, (4.5)]**, p. 33: `(∂ + x)[ψ_{s,k,j}] = −√2 C_{s,k} ψ_{s−1,k,j}`. -/
theorem equation_4_5 {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    ((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m s P) =
      -(((√2 * positionPowerDiracConstant m k s : ℝ) : ℂ) • cliffordHermiteFunction m (s - 1) P) :=
  dirac_add_pos_cliffordHermiteFunction hP hPm s

/-- **[BDeSS09b, Remark 4.1]**, p. 33: `∂ − x` is a creation operator, raising the degree of the
generalized Clifford–Hermite polynomial by one, `(x − ∂)(H_{s,k}P_k) = H_{s+1,k}P_k`; `∂ + x` an
annihilation operator, `(∂ + x)ψ_{s,k,j} = −√2 C_{s,k} ψ_{s−1,k,j}`. -/
theorem remark_4_1 {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m s P) =
        -((√2 : ℂ) • cliffordHermiteFunction m (s + 1) P) ∧
      ((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m s P) =
        -(((√2 * positionPowerDiracConstant m k s : ℝ) : ℂ) • cliffordHermiteFunction m (s - 1) P) :=
  ⟨dirac_sub_pos_cliffordHermiteFunction s P, dirac_add_pos_cliffordHermiteFunction hP hPm s⟩

/-! ## §4.2.3: CH-monogenic operators -/

/-- **[BDeSS09b, Definition 4.1 (i)]**, p. 34: `A ∈ χ⁺_{λ,κ}` iff `[O₁, A] = λA` and `[O₂, A] = κA`. -/
theorem definition_4_1_i {A : Module.End ℂ (cliffordHermiteSpan m)} {a b : ℂ} :
    A ∈ chMonogenic m a b ↔
      opOneM m * A - A * opOneM m = a • A ∧ opTwoM m * A - A * opTwoM m = b • A :=
  mem_chMonogenic_iff

/-- **[BDeSS09b, Definition 4.1 (ii)]**, p. 34: `B ∈ χ⁻_{λ,κ}` iff `O₁B = BO₂ + λB` and
`O₂B = BO₁ + κB`. -/
theorem definition_4_1_ii {B : Module.End ℂ (cliffordHermiteSpan m)} {a b : ℂ} :
    B ∈ chAntiMonogenic m a b ↔
      opOneM m * B = B * opTwoM m + a • B ∧ opTwoM m * B = B * opOneM m + b • B :=
  mem_chAntiMonogenic_iff

/-- **[BDeSS09b, Remark 4.2 (1)]**, p. 34: the `H_{s,k}(√2x) P_k^{(j)}(√2x)` constitute a basis for
the space of Clifford polynomials (stated unscaled, as the internal direct sum of the
`H_{s,k} M⁺_ℓ(k)`), and Clifford differential operators with polynomial coefficients belong to
the endomorphisms of `𝓜`. -/
theorem remark_4_2_1 (hm : 0 < m) :
    DirectSum.IsInternal (cliffordHermitePolyPiece m) ∧ cliffordDiffOps m ≤ spanStab m :=
  ⟨isInternal_cliffordHermitePolyPiece hm, cliffordDiffOps_le_spanStab hm⟩

/-- **[BDeSS09b, Remark 4.2 (2)]**, p. 34: `O₁` and `O₂` are CH-monogenic of degree `(0, 0)`. -/
theorem remark_4_2_2 : opOneM m ∈ chMonogenic m 0 0 ∧ opTwoM m ∈ chMonogenic m 0 0 :=
  opOneM_mem_chMonogenic

/-- **[BDeSS09b, Remark 4.2 (3)]**, p. 34: `A ∈ χ⁺_{λ,κ}` iff `[½(−Δ_m + r²), A] = ½(λ + κ)A` and
`[Γ − m/2, A] = ½(λ − κ)A`. -/
theorem remark_4_2_3 {A : Module.End ℂ (cliffordHermiteSpan m)} {a b : ℂ} :
    A ∈ chMonogenic m a b ↔
      halfOscM m * A - A * halfOscM m = ((a + b) / 2) • A ∧
        (gammaM m - ((m : ℂ) / 2) • 1) * A - A * (gammaM m - ((m : ℂ) / 2) • 1) =
          ((a - b) / 2) • A :=
  mem_chMonogenic_iff_half

/-- **[BDeSS09b, Remark 4.2 (4)]**, p. 34: `B ∈ χ⁻_{λ,κ}` iff `[½(−Δ_m + r²), B] = ½(λ + κ)B` and
`{Γ − m/2, B} = ½(λ − κ)B`. -/
theorem remark_4_2_4 {B : Module.End ℂ (cliffordHermiteSpan m)} {a b : ℂ} :
    B ∈ chAntiMonogenic m a b ↔
      halfOscM m * B = B * halfOscM m + ((a + b) / 2) • B ∧
        (gammaM m - ((m : ℂ) / 2) • 1) * B = -(B * (gammaM m - ((m : ℂ) / 2) • 1)) +
          ((a - b) / 2) • B :=
  mem_chAntiMonogenic_iff_half

/-- **[BDeSS09b, Proposition 4.2 (i)]**, p. 34: `A ∈ χ⁺_{λ,κ}`, `B ∈ χ⁺_{λ',κ'}` give
`AB, BA ∈ χ⁺_{λ+λ',κ+κ'}`. -/
theorem proposition_4_2_i {A B : Module.End ℂ (cliffordHermiteSpan m)} {a b c d : ℂ}
    (hA : A ∈ chMonogenic m a b) (hB : B ∈ chMonogenic m c d) :
    A * B ∈ chMonogenic m (a + c) (b + d) ∧ B * A ∈ chMonogenic m (a + c) (b + d) :=
  chMonogenic_mul hA hB

/-- **[BDeSS09b, Proposition 4.2 (ii)]**, p. 34: `A ∈ χ⁻_{λ,κ}`, `B ∈ χ⁻_{λ',κ'}` give
`AB ∈ χ⁺_{λ+κ',λ'+κ}` and `BA ∈ χ⁺_{λ'+κ,λ+κ'}`; the proof's displays
`O₁AB = ABO₁ + (λ + κ')AB`, `O₂AB = ABO₂ + (λ' + κ)AB`, `O₁BA = BAO₁ + (λ' + κ)BA`,
`O₂BA = BAO₂ + (λ + κ')BA` are these memberships. -/
theorem proposition_4_2_ii {A B : Module.End ℂ (cliffordHermiteSpan m)} {a b c d : ℂ}
    (hA : A ∈ chAntiMonogenic m a b) (hB : B ∈ chAntiMonogenic m c d) :
    A * B ∈ chMonogenic m (a + d) (c + b) ∧ B * A ∈ chMonogenic m (c + b) (a + d) :=
  chAntiMonogenic_mul hA hB

/-- **[BDeSS09b, Proposition 4.2 (iii)]**, p. 34: `A ∈ χ⁺_{λ,κ}`, `B ∈ χ⁻_{λ',κ'}` give
`AB ∈ χ⁻_{λ+λ',κ+κ'}` and `BA ∈ χ⁻_{λ'+κ,λ+κ'}`. -/
theorem proposition_4_2_iii {A B : Module.End ℂ (cliffordHermiteSpan m)} {a b c d : ℂ}
    (hA : A ∈ chMonogenic m a b) (hB : B ∈ chAntiMonogenic m c d) :
    A * B ∈ chAntiMonogenic m (a + c) (b + d) ∧ B * A ∈ chAntiMonogenic m (c + b) (a + d) :=
  chMonogenic_mul_chAntiMonogenic hA hB

/-- **[BDeSS09b, Proposition 4.3]**, p. 34: for `A ∈ χ⁺_{λ,κ}` and `f ∈ 𝓜_{s,k}`, `A[f] ∈ 𝓜_{s',k'}`
for some `s'`, `k'` depending on `s`, `k`, `λ`, `κ` and `m`. -/
theorem proposition_4_3 (hm : 0 < m) (s k : ℕ) (a b : ℂ) :
    ∃ s' k' : ℕ, ∀ A ∈ chMonogenic m a b, ∀ f : cliffordHermiteSpan m,
      (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k) →
        (A f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s', k') :=
  exists_chMonogenic_mapsTo hm s k a b

/-- **[BDeSS09b, Proposition 4.3, proof]**, pp. 34–35: `O₁A[f] = (C_{s,k} + λ)A[f]`,
`O₂A[f] = (C_{s+1,k} + κ)A[f]`, so the coefficients `a_{j,t,i}` vanish unless `C_{j,t} = C_{s,k} + λ`
and `C_{j+1,t} = C_{s+1,k} + κ`; this also covers case B (`s` odd). -/
theorem proposition_4_3_proof (hm : 0 < m) {a b : ℂ} {A : Module.End ℂ (cliffordHermiteSpan m)}
    (hA : A ∈ chMonogenic m a b) {i : ℕ × ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m i) :
    (A f : CliffordSchwartz m) ∈ ⨆ (j) (_ : (((chEigen m j).1 : ℤ) : ℂ) = ((chEigen m i).1 : ℤ) + a ∧
      (((chEigen m j).2 : ℤ) : ℂ) = ((chEigen m i).2 : ℤ) + b), cliffordHermiteSpanPiece m j :=
  chMonogenic_mem_iSup hm hA hf

/-- **[BDeSS09b, (4.6)]**, p. 35: at most one pair `(j, t)` satisfies `C_{j,t} = C_{s,k} + λ`,
`C_{j+1,t} = C_{s+1,k} + κ`. -/
theorem equation_4_6 (hm : 0 < m) (s k : ℕ) (a b : ℤ) (j j' : ℕ × ℕ)
    (hj : chConst m j.2 j.1 = chConst m k s + a ∧ chConst m j.2 (j.1 + 1) = chConst m k (s + 1) + b)
    (hj' : chConst m j'.2 j'.1 = chConst m k s + a ∧
      chConst m j'.2 (j'.1 + 1) = chConst m k (s + 1) + b) : j = j' :=
  chEigen_system_unique hm s k a b j j' hj hj'

/-- **[BDeSS09b, (4.7)]**, p. 35: for even `s`, (4.6) reads `C_{j,t} = s + λ`,
`C_{j+1,t} = s + m + 2k + κ`. -/
theorem equation_4_7 {s : ℕ} (hs : Even s) (k : ℕ) :
    chConst m k s = s ∧ chConst m k (s + 1) = s + m + 2 * k :=
  chConst_even hs k

/-- **[BDeSS09b, Proposition 4.3, case A.1]**, p. 35: `m` odd, `λ` odd, `s` even: `κ` must be odd,
`A : 𝓜_{s,k} → 0` for `2k > λ + 2 − 2m − κ`, `→ 𝓜_{s+m+2k+κ−1,(λ+2−2m−2k−κ)/2}` for
`2k ≤ λ + 2 − 2m − κ`. -/
theorem proposition_4_3_case_A_1 (hm : 0 < m) (hmo : Odd m) {a b : ℤ} (ha : Odd a)
    {A : Module.End ℂ (cliffordHermiteSpan m)} (hA : A ∈ chMonogenic m a b) {s k : ℕ} (hs : Even s)
    {f : cliffordHermiteSpan m} (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Even b → (A f : CliffordSchwartz m) = 0) ∧
    (Odd b → a + 2 - 2 * m - b < 2 * k → (A f : CliffordSchwartz m) = 0) ∧
    (Odd b → 2 * k ≤ a + 2 - 2 * m - b → (A f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s + m + 2 * k + b - 1) ((a + 2 - 2 * m - 2 * k - b) / 2)) :=
  chMonogenic_caseA1 hm hmo ha hA hs hf

/-- **[BDeSS09b, Proposition 4.3, case A.2]**, p. 36: `m` odd, `λ` even, `s` even: `κ` must be
even, `A : 𝓜_{s,k} → 0` for `2k < λ − κ`, `→ 𝓜_{s+λ,(2k+κ−λ)/2}` for `2k ≥ λ − κ`. -/
theorem proposition_4_3_case_A_2 (hm : 0 < m) (hmo : Odd m) {a b : ℤ} (ha : Even a)
    {A : Module.End ℂ (cliffordHermiteSpan m)} (hA : A ∈ chMonogenic m a b) {s k : ℕ} (hs : Even s)
    {f : cliffordHermiteSpan m} (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Odd b → (A f : CliffordSchwartz m) = 0) ∧
    (Even b → 2 * k < a - b → (A f : CliffordSchwartz m) = 0) ∧
    (Even b → a - b ≤ 2 * k → (A f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s + a) ((2 * k + b - a) / 2)) :=
  chMonogenic_caseA2 hm hmo ha hA hs hf

/-- **[BDeSS09b, Proposition 4.3, case A.3]**, p. 36: `m` even, `λ` odd, `s` even: `A : 𝓜_{s,k} → 0`. -/
theorem proposition_4_3_case_A_3 (hm : 0 < m) (hme : Even m) {a b : ℤ} (ha : Odd a)
    {A : Module.End ℂ (cliffordHermiteSpan m)} (hA : A ∈ chMonogenic m a b) {s k : ℕ} (hs : Even s)
    {f : cliffordHermiteSpan m} (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (A f : CliffordSchwartz m) = 0 :=
  chMonogenic_caseA3 hm hme ha hA hs hf

/-- **[BDeSS09b, Proposition 4.3, case A.4]**, p. 36: `m` even, `λ` even, `s` even: `A : 𝓜_{s,k} → 0`
for odd `κ`; for even `κ`, `→ 𝓜_{s+λ,(2k+κ−λ)/2}` for `2k ≥ λ − κ`, `→ 0` for
`λ − κ − (2m − 2) < 2k < λ − κ`, `→ 𝓜_{s+m+2k+κ−1,(λ−2m+2−2k−κ)/2}` for
`2k ≤ λ − κ − (2m − 2)`. -/
theorem proposition_4_3_case_A_4 (hm : 0 < m) (hme : Even m) {a b : ℤ} (ha : Even a)
    {A : Module.End ℂ (cliffordHermiteSpan m)} (hA : A ∈ chMonogenic m a b) {s k : ℕ} (hs : Even s)
    {f : cliffordHermiteSpan m} (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Odd b → (A f : CliffordSchwartz m) = 0) ∧
    (Even b → a - b ≤ 2 * k → (A f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s + a) ((2 * k + b - a) / 2)) ∧
    (Even b → a - b - (2 * m - 2) < 2 * k → 2 * k < a - b → (A f : CliffordSchwartz m) = 0) ∧
    (Even b → 2 * k ≤ a - b - (2 * m - 2) → (A f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s + m + 2 * k + b - 1) ((a - 2 * m + 2 - 2 * k - b) / 2)) :=
  chMonogenic_caseA4 hm hme ha hA hs hf

/-- **[BDeSS09b, Proposition 4.4]**, p. 36: for `B ∈ χ⁻_{λ,κ}` and `f ∈ 𝓜_{s,k}`, `B[f] ∈ 𝓜_{s',k'}`
for some `s'`, `k'` depending on `s`, `k`, `λ`, `κ` and `m`. -/
theorem proposition_4_4 (hm : 0 < m) (s k : ℕ) (a b : ℂ) :
    ∃ s' k' : ℕ, ∀ B ∈ chAntiMonogenic m a b, ∀ f : cliffordHermiteSpan m,
      (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k) →
        (B f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s', k') :=
  exists_chAntiMonogenic_mapsTo hm s k a b

/-- **[BDeSS09b, Theorem 4.1]**, p. 37: every Clifford endomorphism of `𝓜` admits a
CHM-decomposition `A = ∑_{λ,κ}(A⁺_{λ,κ} + A⁻_{λ,κ})`, `A^±_{λ,κ} ∈ χ^±_{λ,κ}`. -/
theorem theorem_4_1 (hm : 0 < m) (A : Module.End ℂ (cliffordHermiteSpan m)) :
    ∃ Ap Am : ℤ × ℤ → Module.End ℂ (cliffordHermiteSpan m),
      (∀ p : ℤ × ℤ, Ap p ∈ chMonogenic m p.1 p.2 ∧ Am p ∈ chAntiMonogenic m p.1 p.2) ∧
      ∀ f, (Function.support fun p => Ap p f + Am p f).Finite ∧ A f = ∑ᶠ p, (Ap p f + Am p f) :=
  exists_chm_decomposition hm A

/-- **[BDeSS09b, Theorem 4.1, proof]**, p. 37: `A = ∑_{s,k} A_{s,k}`, `A_{s,k}|_{𝓜_{s,k}} = A|_{𝓜_{s,k}}`,
`A_{s,k}|_{𝓜_{s',k'}} = 0`, `A_{s,k} = ∑_{s',k'} A^{s',k'}_{s,k}`, `A^{s',k'}_{s,k} : 𝓜_{s,k} → 𝓜_{s',k'}`,
`A^{s',k'}_{s,k}|_{𝓜_{s'',k''}} = 0`. -/
theorem theorem_4_1_proof_blocks (hm : 0 < m) (A : Module.End ℂ (cliffordHermiteSpan m))
    (f : cliffordHermiteSpan m) :
    ((Function.support fun i => A (chProj hm i f)).Finite ∧ A f = ∑ᶠ i, A (chProj hm i f)) ∧
    (∀ i, (Function.support fun i' => chBlock hm A i i' f).Finite ∧
      A (chProj hm i f) = ∑ᶠ i', chBlock hm A i i' f) ∧
    (∀ i j : ℕ × ℕ, (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m j →
      A (chProj hm i f) = if j = i then A f else 0) ∧
    (∀ i i', ((chBlock hm A i i' f : cliffordHermiteSpan m) : CliffordSchwartz m) ∈
      cliffordHermiteSpanPiece m i') ∧
    (∀ i i' j, j ≠ i → (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m j →
      chBlock hm A i i' f = 0) :=
  chBlock_decomposition hm A f

/-- **[BDeSS09b, Theorem 4.1, proof]**, p. 37: every `A^{s',k'}_{s,k}` is both CH-monogenic and
CH-anti-monogenic. -/
theorem theorem_4_1_proof_both (hm : 0 < m) (A : Module.End ℂ (cliffordHermiteSpan m)) (s k s' k' : ℕ) :
    chBlock hm A (s, k) (s', k') ∈
        chMonogenic m (chConst m k' s' - chConst m k s : ℤ)
          (chConst m k' (s' + 1) - chConst m k (s + 1) : ℤ) ∧
      chBlock hm A (s, k) (s', k') ∈
        chAntiMonogenic m (chConst m k' s' - chConst m k (s + 1) : ℤ)
          (chConst m k' (s' + 1) - chConst m k s : ℤ) :=
  chBlock_mem hm A s k s' k'

/-- **[BDeSS09b, Theorem 4.1, proof]**, p. 37: for even `s`, `s'`,
`A^{s',k'}_{s,k} ∈ χ⁺_{s'−s,s'−s+2(k'−k)}` and `A^{s',k'}_{s,k} ∈ χ⁻_{s'−s−m−2k,s'−s+m+2k'}`. -/
theorem theorem_4_1_proof_even (hm : 0 < m) (A : Module.End ℂ (cliffordHermiteSpan m)) {s s' : ℕ}
    (hs : Even s) (hs' : Even s') (k k' : ℕ) :
    chBlock hm A (s, k) (s', k') ∈ chMonogenic m ((s' : ℤ) - s) ((s' : ℤ) - s + 2 * (k' - k)) ∧
      chBlock hm A (s, k) (s', k') ∈
        chAntiMonogenic m ((s' : ℤ) - s - m - 2 * k) ((s' : ℤ) - s + m + 2 * k') :=
  chBlock_mem_even hm A hs hs' k k'

/-! ## §4.2.4: CHM-decomposition of Clifford differential operators with polynomial coefficients -/

/-- **[BDeSS09b, §4.2.4]**, p. 37: `𝒟(ℂ_m)` is the algebra generated by the `eⱼ`, `xⱼ`, `∂_{xⱼ}`. -/
theorem section_4_2_4_generators :
    cliffordDiffOps m = Algebra.adjoin ℂ (Set.range (schwartzDiracWeyl m).G ∪
      Set.range (schwartzDiracWeyl m).X ∪ Set.range (schwartzDiracWeyl m).D) :=
  rfl

/-- **[BDeSS09b, §4.2.4]**, p. 37: for `m = 2`, `[½(∂² − x²), eⱼ] = 0` and `Γeⱼ = −eⱼΓ`. -/
theorem section_4_2_4_two (j : Fin 2) :
    Commute ((schwartzDiracWeyl 2).G j) (schwartzDiracWeyl 2).halfOsc ∧
      (schwartzDiracWeyl 2).gamma * (schwartzDiracWeyl 2).G j =
        -((schwartzDiracWeyl 2).G j * (schwartzDiracWeyl 2).gamma) :=
  ⟨(schwartzDiracWeyl 2).G_commute_halfOsc j, (schwartzDiracWeyl 2).gamma_anticomm_G_two j⟩

/-- **[BDeSS09b, §4.2.4]**, p. 37: for `m = 2`, `O₁eⱼ = eⱼO₂ − meⱼ` and `O₂eⱼ = eⱼO₁ + meⱼ`. -/
theorem section_4_2_4_two_relations (j : Fin 2) :
    IsAntiLadder (schwartzDiracWeyl 2).opOne (schwartzDiracWeyl 2).opTwo ((schwartzDiracWeyl 2).G j)
      (-((2 : ℕ) : ℂ)) ((2 : ℕ) : ℂ) :=
  (schwartzDiracWeyl 2).isAntiLadder_G_of_anticomm j ((schwartzDiracWeyl 2).gamma_anticomm_G_two j)

/-- **[BDeSS09b, §4.2.4]**, p. 38: for `m = 2`, `eⱼ ∈ χ⁻_{−2,2}`. -/
theorem section_4_2_4_two_mem (j : Fin 2) : cliffordGenM two_pos j ∈ chAntiMonogenic 2 (-2) 2 :=
  cliffordGenM_mem_two j

/-- **[BDeSS09b, §4.2.4]**, p. 38: `τⱼ = −(Γeⱼ + eⱼ(Γ − m + 2))` and `δⱼ = [Γ, eⱼ] = Γeⱼ − eⱼΓ`. -/
theorem section_4_2_4_tau_delta (j : Fin m) :
    (schwartzDiracWeyl m).tau j = -((schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).G j +
        (schwartzDiracWeyl m).G j * ((schwartzDiracWeyl m).gamma - (m : _) + 2)) ∧
      (schwartzDiracWeyl m).delta j = (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).G j -
        (schwartzDiracWeyl m).G j * (schwartzDiracWeyl m).gamma :=
  ⟨rfl, rfl⟩

/-- **[BDeSS09b, Lemma 4.1]**, p. 38: `τⱼ ∈ χ⁺_{0,0}` and `δⱼ ∈ χ⁻_{−2,2}`. -/
theorem lemma_4_1 (hm : 0 < m) (j : Fin m) :
    tauM hm j ∈ chMonogenic m 0 0 ∧ deltaM hm j ∈ chAntiMonogenic m (-2) 2 :=
  ⟨tauM_mem hm j, deltaM_mem hm j⟩

/-- **[BDeSS09b, Lemma 4.1, proof]**, p. 38: `[½(∂² − x²), τⱼ] = 0` and `[½(∂² − x²), δⱼ] = 0`. -/
theorem lemma_4_1_proof_halfOsc (j : Fin m) :
    Commute (schwartzDiracWeyl m).halfOsc ((schwartzDiracWeyl m).tau j) ∧
      Commute (schwartzDiracWeyl m).halfOsc ((schwartzDiracWeyl m).delta j) :=
  ⟨(schwartzDiracWeyl m).halfOsc_commute_tau j, (schwartzDiracWeyl m).halfOsc_commute_delta j⟩

/-- **[BDeSS09b, Lemma 4.1, proof]**, p. 38: the Laplace–Beltrami operator `Δ*_ω = Γ(m − 2 − Γ)`
(`= r²Δ − E(E + m − 2)`) is a scalar operator, commuting with `eⱼ`. -/
theorem lemma_4_1_proof_laplaceBeltrami (j : Fin m) :
    (schwartzDiracWeyl m).gamma * ((m : _) - 2 - (schwartzDiracWeyl m).gamma) =
        (schwartzDiracWeyl m).normSq * (schwartzDiracWeyl m).laplacian -
          (schwartzDiracWeyl m).euler * ((schwartzDiracWeyl m).euler + (m : _) - 2) ∧
      Commute ((schwartzDiracWeyl m).G j)
        ((schwartzDiracWeyl m).gamma * ((m : _) - 2 - (schwartzDiracWeyl m).gamma)) :=
  ⟨(schwartzDiracWeyl m).laplaceBeltrami, (schwartzDiracWeyl m).G_commute_laplaceBeltrami j⟩

/-- **[BDeSS09b, Lemma 4.1, proof]**, p. 38: `[Γ, τⱼ] = [Δ*_ω, eⱼ]` (which is `0`). -/
theorem lemma_4_1_proof_gamma_tau (j : Fin m) :
    (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).tau j -
        (schwartzDiracWeyl m).tau j * (schwartzDiracWeyl m).gamma =
      (schwartzDiracWeyl m).gamma * ((m : _) - 2 - (schwartzDiracWeyl m).gamma) *
          (schwartzDiracWeyl m).G j -
        (schwartzDiracWeyl m).G j * ((schwartzDiracWeyl m).gamma * ((m : _) - 2 -
          (schwartzDiracWeyl m).gamma)) :=
  (schwartzDiracWeyl m).gamma_mul_tau_sub j

/-- **[BDeSS09b, Lemma 4.1, proof]**, p. 38: `O₁τⱼ = τⱼO₁` and `O₂τⱼ = τⱼO₂`. -/
theorem lemma_4_1_proof_tau (j : Fin m) :
    IsLadder (schwartzDiracWeyl m).opOne (schwartzDiracWeyl m).opTwo ((schwartzDiracWeyl m).tau j)
      (0 : ℂ) 0 :=
  (schwartzDiracWeyl m).isLadder_tau j

/-- **[BDeSS09b, Lemma 4.1, proof]**, p. 38: `Γδⱼ = (m − 2)δⱼ − δⱼΓ`. -/
theorem lemma_4_1_proof_gamma_delta (j : Fin m) :
    (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).delta j =
      ((m : _) - 2) * (schwartzDiracWeyl m).delta j -
        (schwartzDiracWeyl m).delta j * (schwartzDiracWeyl m).gamma :=
  (schwartzDiracWeyl m).gamma_mul_delta j

/-- **[BDeSS09b, Lemma 4.1, proof]**, p. 38: `O₁δⱼ = δⱼO₂ − 2δⱼ` and `O₂δⱼ = δⱼO₁ + 2δⱼ`. -/
theorem lemma_4_1_proof_delta (j : Fin m) :
    IsAntiLadder (schwartzDiracWeyl m).opOne (schwartzDiracWeyl m).opTwo
      ((schwartzDiracWeyl m).delta j) (-2 : ℂ) 2 :=
  (schwartzDiracWeyl m).isAntiLadder_delta j

/-- **[BDeSS09b, §4.2.4]**, p. 38: `τⱼ + δⱼ = eⱼ(m − 2 − 2Γ)`. -/
theorem section_4_2_4_sum (hm : 0 < m) (j : Fin m) :
    tauM hm j + deltaM hm j = cliffordGenM hm j * gammaShiftM hm :=
  tauM_add_deltaM hm j

/-- **[BDeSS09b, §4.2.4]**, p. 38: `m − 2 − 2Γ` has the eigenvalues `2k + m − 2` (`s` even) and
`−(m + 2k)` (`s` odd) on `𝓜_{s,k}`. -/
theorem section_4_2_4_eigenvalues (hm : 0 < m) (i : ℕ × ℕ) (f : cliffordHermiteSpan m)
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m i) :
    gammaShiftM hm f = chGammaShiftEigen m i • f :=
  gammaShiftM_piece hm i f hf

/-- **[BDeSS09b, §4.2.4]**, p. 38: for `m > 2` they are never zero, and `m − 2 − 2Γ` is invertible
in the endomorphisms of `𝓜`. -/
theorem section_4_2_4_invertible (hm : 2 < m) : IsUnit (gammaShiftM (Nat.zero_lt_of_lt hm)) :=
  isUnit_gammaShiftM hm

/-- **[BDeSS09b, §4.2.4]**, p. 38: `eⱼ = (τⱼ + δⱼ)(m − 2 − 2Γ)⁻¹ = E⁰ⱼ + E¹ⱼ`, `m > 2`. -/
theorem section_4_2_4_decomposition (hm : 2 < m) (j : Fin m) :
    cliffordGenM (Nat.zero_lt_of_lt hm) j = (tauM (Nat.zero_lt_of_lt hm) j +
        deltaM (Nat.zero_lt_of_lt hm) j) * gammaShiftInvM (Nat.zero_lt_of_lt hm) ∧
      cliffordGenM (Nat.zero_lt_of_lt hm) j =
        cliffordGenZeroM (Nat.zero_lt_of_lt hm) j + cliffordGenOneM (Nat.zero_lt_of_lt hm) j :=
  cliffordGenM_eq hm j

/-- **[BDeSS09b, §4.2.4]**, p. 38: `E⁰ⱼ = τⱼ(m − 2 − 2Γ)⁻¹` and `E¹ⱼ = δⱼ(m − 2 − 2Γ)⁻¹`. -/
theorem section_4_2_4_parts (hm : 0 < m) (j : Fin m) :
    cliffordGenZeroM hm j = tauM hm j * gammaShiftInvM hm ∧
      cliffordGenOneM hm j = deltaM hm j * gammaShiftInvM hm :=
  ⟨rfl, rfl⟩

/-- **[BDeSS09b, §4.2.4]**, p. 38: `m − 2 − 2Γ ∈ χ⁺_{0,0}`, hence `(m − 2 − 2Γ)⁻¹ ∈ χ⁺_{0,0}`, `m > 2`. -/
theorem section_4_2_4_inverse (hm : 2 < m) :
    gammaShiftM (Nat.zero_lt_of_lt hm) ∈ chMonogenic m 0 0 ∧
      gammaShiftInvM (Nat.zero_lt_of_lt hm) ∈ chMonogenic m 0 0 :=
  ⟨gammaShiftM_mem _, gammaShiftInvM_mem hm⟩

/-- **[BDeSS09b, §4.2.4]**, p. 38: `E⁰ⱼ ∈ χ⁺_{0,0}` and `E¹ⱼ ∈ χ⁻_{−2,2}`, `m > 2`. -/
theorem section_4_2_4_degrees (hm : 2 < m) (j : Fin m) :
    cliffordGenZeroM (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 0 0 ∧
      cliffordGenOneM (Nat.zero_lt_of_lt hm) j ∈ chAntiMonogenic m (-2) 2 :=
  ⟨cliffordGenZeroM_mem hm j, cliffordGenOneM_mem hm j⟩

/-- **[BDeSS09b, §4.2.4]**, p. 39: `E⁰ⱼ : 𝓜_{s,k} → 𝓜_{s,k}`, `m > 2`. -/
theorem section_4_2_4_action_zero (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (cliffordGenZeroM (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPiece m (s, k) :=
  cliffordGenZeroM_mapsTo hm j hf

/-- **[BDeSS09b, §4.2.4]**, p. 39: `E¹ⱼ : 𝓜_{s,k} → 𝓜_{s+1,k−1}` (`s` even, `k ≥ 1`), `0` (`s` even,
`k = 0`), `𝓜_{s−1,k+1}` (`s` odd), `m > 2`. -/
theorem section_4_2_4_action_one (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Even s → 1 ≤ k → (cliffordGenOneM (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s + 1) (k - 1)) ∧
    (Even s → k = 0 → (cliffordGenOneM (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) = 0) ∧
    (Odd s → (cliffordGenOneM (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s - 1) (k + 1)) :=
  cliffordGenOneM_mapsTo hm j hf

/-- **[BDeSS09b, (4.8)]**, p. 39: `Γx = x(m − 1 − Γ)` and `Γ∂ = ∂(m − 1 − Γ)`. -/
theorem equation_4_8 :
    (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).pos =
        (schwartzDiracWeyl m).pos * ((m : _) - 1 - (schwartzDiracWeyl m).gamma) ∧
      (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).dirac =
        (schwartzDiracWeyl m).dirac * ((m : _) - 1 - (schwartzDiracWeyl m).gamma) :=
  ⟨(schwartzDiracWeyl m).gamma_mul_pos, (schwartzDiracWeyl m).gamma_mul_dirac⟩

/-- **[BDeSS09b, Lemma 4.2]**, p. 39: `[½(∂² − x²), x] = −∂` and `[½(∂² − x²), ∂] = −x`. -/
theorem lemma_4_2 :
    (schwartzDiracWeyl m).halfOsc * (schwartzDiracWeyl m).pos -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).halfOsc = -(schwartzDiracWeyl m).dirac ∧
      (schwartzDiracWeyl m).halfOsc * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).halfOsc = -(schwartzDiracWeyl m).pos :=
  ⟨(schwartzDiracWeyl m).halfOsc_comm_pos, (schwartzDiracWeyl m).halfOsc_comm_dirac⟩

/-- **[BDeSS09b, Lemma 4.2, proof]**, p. 39: `∂²x − x∂² = −2∂` and `x²∂ − ∂x² = 2x`. -/
theorem lemma_4_2_proof :
    (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos -
        (schwartzDiracWeyl m).pos * ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac) =
          -(2 * (schwartzDiracWeyl m).dirac) ∧
      (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).dirac * ((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos) =
          2 * (schwartzDiracWeyl m).pos :=
  ⟨(schwartzDiracWeyl m).dirac_sq_mul_pos, (schwartzDiracWeyl m).pos_sq_mul_dirac⟩

/-- **[BDeSS09b, §4.2.4]**, p. 39: `O₁x = xO₂ − x − ∂` and `O₂x = xO₁ + x − ∂`. -/
theorem section_4_2_4_pos :
    (schwartzDiracWeyl m).opOne * (schwartzDiracWeyl m).pos =
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).opTwo - (schwartzDiracWeyl m).pos -
          (schwartzDiracWeyl m).dirac ∧
      (schwartzDiracWeyl m).opTwo * (schwartzDiracWeyl m).pos =
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).opOne + (schwartzDiracWeyl m).pos -
          (schwartzDiracWeyl m).dirac :=
  ⟨(schwartzDiracWeyl m).opOne_mul_pos, (schwartzDiracWeyl m).opTwo_mul_pos⟩

/-- **[BDeSS09b, §4.2.4]**, p. 39: `O₁∂ = ∂O₂ − ∂ − x` and `O₂∂ = ∂O₁ + ∂ − x`. -/
theorem section_4_2_4_dirac :
    (schwartzDiracWeyl m).opOne * (schwartzDiracWeyl m).dirac =
        (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).opTwo - (schwartzDiracWeyl m).dirac -
          (schwartzDiracWeyl m).pos ∧
      (schwartzDiracWeyl m).opTwo * (schwartzDiracWeyl m).dirac =
        (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).opOne + (schwartzDiracWeyl m).dirac -
          (schwartzDiracWeyl m).pos :=
  ⟨(schwartzDiracWeyl m).opOne_mul_dirac, (schwartzDiracWeyl m).opTwo_mul_dirac⟩

/-- **[BDeSS09b, §4.2.4]**, p. 39: `x` and `∂` are neither CH-monogenic nor CH-anti-monogenic. -/
theorem section_4_2_4_neither (hm : 0 < m) (a b : ℂ) :
    (posM hm ∉ chMonogenic m a b ∧ posM hm ∉ chAntiMonogenic m a b) ∧
      (diracM hm ∉ chMonogenic m a b ∧ diracM hm ∉ chAntiMonogenic m a b) :=
  ⟨posM_not_mem hm a b, diracM_not_mem hm a b⟩

/-- **[BDeSS09b, Lemma 4.3]**, p. 40: `x + ∂ ∈ χ⁻_{−2,0}` and `x − ∂ ∈ χ⁻_{0,2}`. -/
theorem lemma_4_3 (hm : 0 < m) :
    posM hm + diracM hm ∈ chAntiMonogenic m (-2) 0 ∧ posM hm - diracM hm ∈ chAntiMonogenic m 0 2 :=
  ⟨posAddDiracM_mem hm, posSubDiracM_mem hm⟩

/-- **[BDeSS09b, §4.2.4]**, p. 40: `x = X⁰ + X¹` and `∂ = D⁰ + D¹`, `X⁰ = ½(x − ∂) ∈ χ⁻_{0,2}`,
`X¹ = ½(x + ∂) ∈ χ⁻_{−2,0}`, `D⁰ = −½(x − ∂) ∈ χ⁻_{0,2}`, `D¹ = ½(x + ∂) ∈ χ⁻_{−2,0}`. -/
theorem section_4_2_4_X_D (hm : 0 < m) :
    posM hm = posZeroM hm + posOneM hm ∧ diracM hm = -posZeroM hm + posOneM hm ∧
      posZeroM hm ∈ chAntiMonogenic m 0 2 ∧ posOneM hm ∈ chAntiMonogenic m (-2) 0 ∧
      -posZeroM hm ∈ chAntiMonogenic m 0 2 :=
  posM_diracM_decomposition hm

/-- **[BDeSS09b, §4.2.4]**, p. 40: `xⱼ = −½(xeⱼ + eⱼx)`. -/
theorem section_4_2_4_coordinate (hm : 0 < m) (j : Fin m) :
    coordM hm j = -((1 / 2 : ℂ) • (posM hm * cliffordGenM hm j + cliffordGenM hm j * posM hm)) :=
  coordM_eq_half hm j

/-- **[BDeSS09b, §4.2.4]**, p. 40: `xⱼ = −½((X⁰ + X¹)(E⁰ⱼ + E¹ⱼ) + (E⁰ⱼ + E¹ⱼ)(X⁰ + X¹))
= x⁰ⱼ + x¹ⱼ + x²ⱼ + x³ⱼ + x⁴ⱼ + x⁵ⱼ`, `m > 2`. -/
theorem section_4_2_4_coordinate_decomposition (hm : 2 < m) (j : Fin m) :
    coordM (Nat.zero_lt_of_lt hm) j = -((1 / 2 : ℂ) •
        ((posZeroM (Nat.zero_lt_of_lt hm) + posOneM (Nat.zero_lt_of_lt hm)) *
            (cliffordGenZeroM (Nat.zero_lt_of_lt hm) j + cliffordGenOneM (Nat.zero_lt_of_lt hm) j) +
          (cliffordGenZeroM (Nat.zero_lt_of_lt hm) j + cliffordGenOneM (Nat.zero_lt_of_lt hm) j) *
            (posZeroM (Nat.zero_lt_of_lt hm) + posOneM (Nat.zero_lt_of_lt hm)))) ∧
      coordM (Nat.zero_lt_of_lt hm) j = coordPart0 (Nat.zero_lt_of_lt hm) j +
        coordPart1 (Nat.zero_lt_of_lt hm) j + coordPart2 (Nat.zero_lt_of_lt hm) j +
        coordPart3 (Nat.zero_lt_of_lt hm) j + coordPart4 (Nat.zero_lt_of_lt hm) j +
          coordPart5 (Nat.zero_lt_of_lt hm) j :=
  coordM_eq hm j

/-- **[BDeSS09b, §4.2.4]**, p. 40: `x⁰ⱼ = −½X⁰E¹ⱼ`, `x¹ⱼ = −½E¹ⱼX⁰`, `x²ⱼ = −½E¹ⱼX¹`,
`x³ⱼ = −½X¹E¹ⱼ`, `x⁴ⱼ = −½(X⁰E⁰ⱼ + E⁰ⱼX⁰)`, `x⁵ⱼ = −½(X¹E⁰ⱼ + E⁰ⱼX¹)`. -/
theorem section_4_2_4_coordinate_parts (hm : 0 < m) (j : Fin m) :
    coordPart0 hm j = (-(1 / 2) : ℂ) • (posZeroM hm * cliffordGenOneM hm j) ∧
      coordPart1 hm j = (-(1 / 2) : ℂ) • (cliffordGenOneM hm j * posZeroM hm) ∧
      coordPart2 hm j = (-(1 / 2) : ℂ) • (cliffordGenOneM hm j * posOneM hm) ∧
      coordPart3 hm j = (-(1 / 2) : ℂ) • (posOneM hm * cliffordGenOneM hm j) ∧
      coordPart4 hm j = (-(1 / 2) : ℂ) • (posZeroM hm * cliffordGenZeroM hm j +
        cliffordGenZeroM hm j * posZeroM hm) ∧
      coordPart5 hm j = (-(1 / 2) : ℂ) • (posOneM hm * cliffordGenZeroM hm j +
        cliffordGenZeroM hm j * posOneM hm) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **[BDeSS09b, §4.2.4]**, p. 40: `x⁰ⱼ ∈ χ⁺_{2,0}`, `x¹ⱼ ∈ χ⁺_{0,2}`, `x²ⱼ ∈ χ⁺_{−2,0}`,
`x³ⱼ ∈ χ⁺_{0,−2}`, `x⁴ⱼ ∈ χ⁻_{0,2}`, `x⁵ⱼ ∈ χ⁻_{−2,0}`, `m > 2`. -/
theorem section_4_2_4_coordinate_degrees (hm : 2 < m) (j : Fin m) :
    coordPart0 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 2 0 ∧
      coordPart1 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 0 2 ∧
      coordPart2 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m (-2) 0 ∧
      coordPart3 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 0 (-2) ∧
      coordPart4 (Nat.zero_lt_of_lt hm) j ∈ chAntiMonogenic m 0 2 ∧
      coordPart5 (Nat.zero_lt_of_lt hm) j ∈ chAntiMonogenic m (-2) 0 :=
  ⟨coordPart0_mem hm j, coordPart1_mem hm j, coordPart2_mem hm j, coordPart3_mem hm j,
    coordPart4_mem hm j, coordPart5_mem hm j⟩

/-- **[BDeSS09b, §4.2.4]**, p. 40: `x⁰ⱼ : 𝓜_{s,k} → 𝓜_{s+2,k−1}` (`s` even, `k ≥ 1`), `0` (`s` even,
`k = 0`), `𝓜_{s,k+1}` (`s` odd), `m > 2`. -/
theorem section_4_2_4_action_x0 (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Even s → 1 ≤ k → (coordPart0 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s + 2) (k - 1)) ∧
    (Even s → k = 0 → (coordPart0 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) = 0) ∧
    (Odd s → (coordPart0 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m s (k + 1)) :=
  chMonogenic_two_zero_mapsTo hm hf (coordPart0_mem hm j)

/-- **[BDeSS09b, §4.2.4]**, p. 40: `x¹ⱼ : 𝓜_{s,k} → 𝓜_{s,k+1}` (`s` even), `𝓜_{s+2,k−1}` (`s` odd,
`k ≥ 1`), `0` (`s` odd, `k = 0`), `m > 2`. -/
theorem section_4_2_4_action_x1 (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Even s → (coordPart1 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m s (k + 1)) ∧
    (Odd s → 1 ≤ k → (coordPart1 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s + 2) (k - 1)) ∧
    (Odd s → k = 0 → (coordPart1 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) = 0) :=
  chMonogenic_zero_two_mapsTo hm hf (coordPart1_mem hm j)

/-- **[BDeSS09b, §4.2.4]**, p. 40: `x²ⱼ : 𝓜_{s,k} → 𝓜_{s−2,k+1}` (`s` even), `𝓜_{s,k−1}` (`s` odd,
`k ≥ 1`), `0` (`s` odd, `k = 0`), `m > 2`. -/
theorem section_4_2_4_action_x2 (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Even s → (coordPart2 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s - 2) (k + 1)) ∧
    (Odd s → 1 ≤ k → (coordPart2 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m s (k - 1)) ∧
    (Odd s → k = 0 → (coordPart2 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) = 0) :=
  chMonogenic_neg_two_zero_mapsTo hm hf (coordPart2_mem hm j)

/-- **[BDeSS09b, §4.2.4]**, p. 40: `x³ⱼ : 𝓜_{s,k} → 𝓜_{s,k−1}` (`s` even, `k ≥ 1`), `0` (`s` even,
`k = 0`), `𝓜_{s−2,k+1}` (`s` odd), `m > 2`. -/
theorem section_4_2_4_action_x3 (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Even s → 1 ≤ k → (coordPart3 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m s (k - 1)) ∧
    (Even s → k = 0 → (coordPart3 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) = 0) ∧
    (Odd s → (coordPart3 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s - 2) (k + 1)) :=
  chMonogenic_zero_neg_two_mapsTo hm hf (coordPart3_mem hm j)

/-- **[BDeSS09b, §4.2.4]**, p. 41: `x⁴ⱼ : 𝓜_{s,k} → 𝓜_{s+1,k}` and `x⁵ⱼ : 𝓜_{s,k} → 𝓜_{s−1,k}`,
`m > 2`. -/
theorem section_4_2_4_action_x4_x5 (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (coordPart4 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
        cliffordHermiteSpanPieceZ m (s + 1) k ∧
      (coordPart5 (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
        cliffordHermiteSpanPieceZ m (s - 1) k :=
  ⟨chAntiMonogenic_zero_two_mapsTo hm hf (coordPart4_mem hm j),
    chAntiMonogenic_neg_two_zero_mapsTo hm hf (coordPart5_mem hm j)⟩

/-- **[BDeSS09b, §4.2.4]**, p. 41: `∂_{xⱼ} = −½(∂eⱼ + eⱼ∂)`. -/
theorem section_4_2_4_derivative (hm : 0 < m) (j : Fin m) :
    derivM hm j = -((1 / 2 : ℂ) • (diracM hm * cliffordGenM hm j + cliffordGenM hm j * diracM hm)) :=
  derivM_eq_half hm j

/-- **[BDeSS09b, §4.2.4]**, p. 41: the CHM-decomposition of `∂_{xⱼ}` follows from those of `eⱼ` and
`∂`, "completely similar" to that of `xⱼ`: `∂_{xⱼ} = ∂⁰ⱼ + ⋯ + ∂⁵ⱼ` with the same degrees, `m > 2`. -/
theorem section_4_2_4_derivative_decomposition (hm : 2 < m) (j : Fin m) :
    derivM (Nat.zero_lt_of_lt hm) j = derivPart0 (Nat.zero_lt_of_lt hm) j +
        derivPart1 (Nat.zero_lt_of_lt hm) j + derivPart2 (Nat.zero_lt_of_lt hm) j +
        derivPart3 (Nat.zero_lt_of_lt hm) j + derivPart4 (Nat.zero_lt_of_lt hm) j +
          derivPart5 (Nat.zero_lt_of_lt hm) j ∧
      (derivPart0 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 2 0 ∧
        derivPart1 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 0 2 ∧
        derivPart2 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m (-2) 0 ∧
        derivPart3 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 0 (-2) ∧
        derivPart4 (Nat.zero_lt_of_lt hm) j ∈ chAntiMonogenic m 0 2 ∧
        derivPart5 (Nat.zero_lt_of_lt hm) j ∈ chAntiMonogenic m (-2) 0) :=
  ⟨derivM_eq hm j, derivPart0_mem hm j, derivPart1_mem hm j, derivPart2_mem hm j,
    derivPart3_mem hm j, derivPart4_mem hm j, derivPart5_mem hm j⟩

/-! ## §4.3: Alternative representations of the classical Fourier transform -/

/-- **[BDeSS09b, (4.9)]**, p. 41: `𝓕 = exp(−iπ/2 𝓗)` on `L²(ℝᵐ; ℂ_m)`. -/
theorem equation_4_9 (hm : 0 < m) : fourierL2 m = oscillatorExp hm :=
  fourierL2_eq_oscillatorExp hm

/-- **[BDeSS09b, (4.9)]**, p. 41, the power series: `𝓕[f] = ∑ₙ (1/n!)(−iπ/2)ⁿ 𝓗ⁿ[f]` on the span of
the `ψ_{s,k,j}`. -/
theorem equation_4_9_series (hm : 0 < m) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    HasSum (fun n : ℕ => ((-(Complex.I * ((π / 2 : ℝ) : ℂ))) ^ n / n.factorial : ℂ) •
      ((schwartzDiracWeyl m).oscillator ^ n) f) (unitaryFourier _ _ f) :=
  hasSum_oscillator_unitaryFourier hm hf

/-- **[BDeSS09b, §4.3]**, p. 41: `𝓗 = ½(∂² − x² − m)`. -/
theorem section_4_3_oscillator :
    (schwartzDiracWeyl m).oscillator = (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac *
      (schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : _)) :=
  (schwartzDiracWeyl m).oscillator_eq

/-- **[BDeSS09b, §4.3]**, p. 41: `𝓗` is Fourier invariant, `𝓕𝓗 = 𝓗𝓕`. -/
theorem section_4_3_oscillator_invariant :
    (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).oscillator =
      (schwartzDiracWeyl m).oscillator * (schwartzDiracWeylFourier m).F :=
  (schwartzDiracWeylFourier m).F_oscillator

/-- **[BDeSS09b, §4.3]**, p. 41: `exp(−iπ/2 𝓗)` is Fourier invariant, on the span of the
`ψ_{s,k,j}`. -/
theorem section_4_3_exp_invariant (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    unitaryFourier _ _ (opExpSeries (schwartzDiracWeyl m).oscillator (π / 2) f) =
      opExpSeries (schwartzDiracWeyl m).oscillator (π / 2) (unitaryFourier _ _ f) :=
  unitaryFourier_opExpSeries_oscillator hm hf

/-- **[BDeSS09b, (4.10)]**, p. 41: `⟨ψ_{s,k₁,j₁}, ψ_{t,k₂,j₂}⟩ = (γ_{s,k₁}/2^{m/2}) δ_{s,t} δ_{k₁,k₂} δ_{j₁,j₂}`,
with `∫_{S^{m−1}} P̄ Q dσ` for `δ_{j₁,j₂}`. -/
theorem equation_4_10 (hm : 0 < m) {k l : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m l) (hQm : PolynomialMonogenic Q) (s t : ℕ) :
    cliffordIntegral (fun x => cliffordConj (gaussPolyReal m (cliffordHermite s P) x) *
        gaussPolyReal m (cliffordHermite t Q) x) =
      if s = t ∧ k = l then
        ((2 : ℝ) ^ (-(m : ℝ) / 2) * cliffordHermiteGamma m s k) •
          sphereInner (sphereRestrict m P) (sphereRestrict m Q)
      else 0 :=
  cliffordIntegral_cliffordConj_mul_cliffordHermite_eq hm hP hPm hQ hQm s t

/-- **[BDeSS09b, (4.11)]**, p. 41: `f ∈ L²(ℝᵐ)` is expanded in the basis functions,
`f = ∑_{s,k} P_{s,k} f`, `P_{s,k}f ∈ 𝒱_{s,k}`. -/
theorem equation_4_11 (hm : 0 < m) (f : ComplexCliffordL2 m) :
    HasSum (fun i => (cliffordHermitePiece m i).starProjection f) f :=
  hasSum_starProjection_of_isHilbertSum (cliffordHermitePiece_isHilbertSum hm) f

/-- **[BDeSS09b, (4.12)]**, p. 41: `b_{s,k,j} = (2^{m/2}/γ_{s,k}) ∫ ψ†_{s,k,j} f dV`, for a finite sum
`f = ∑ ψ_{sᵢ,Pᵢ} bᵢ` with `ℝ_{0,m}`-valued `bᵢ`. -/
theorem equation_4_12 (hm : 0 < m) {ι : Type*} [DecidableEq ι] (I : Finset ι) {s k : ι → ℕ}
    {P : ι → CliffordPolynomial m} (hP : ∀ i, P i ∈ homogeneousCliffordSubmodule m (k i))
    (hPm : ∀ i, PolynomialMonogenic (P i))
    (hON : ∀ i j, s i = s j → k i = k j →
      sphereInner (sphereRestrict m (P i)) (sphereRestrict m (P j)) = if i = j then 1 else 0)
    (a : ι → EuclideanCliffordAlgebra m) {j : ι} (hj : j ∈ I) :
    a j = ((2 : ℝ) ^ ((m : ℝ) / 2) / cliffordHermiteGamma m (s j) (k j)) •
      cliffordIntegral (fun x => cliffordConj (gaussPolyReal m (cliffordHermite (s j) (P j)) x) *
        ∑ i ∈ I, gaussPolyReal m (cliffordHermite (s i) (P i)) x * a i) :=
  eq_smul_cliffordIntegral_cliffordConj_mul_sum hm I hP hPm hON a hj

/-- **[BDeSS09b, §4.3]**, p. 41: `𝓕[ψ_{s,k,j}](ξ) = (2π)^{−m/2} ∫ exp(−i⟨x, ξ⟩) ψ_{s,k,j}(x) dV(x)
= exp(−i(s + k)π/2) ψ_{s,k,j}(ξ)`. -/
theorem section_4_3_fourier_eigen (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    unitaryFourier _ _ (cliffordHermiteFunction m s P) =
      (-Complex.I) ^ (s + k) • cliffordHermiteFunction m s P :=
  unitaryFourier_cliffordHermiteFunction hP hPm hm s

/-- **[BDeSS09b, §4.3]**, p. 41: the integral form `𝓕[f](ξ) = (2π)^{−m/2} ∫ exp(−i⟨x, ξ⟩) f(x) dV(x)`. -/
theorem section_4_3_fourier_integral (hm : 0 < m) (f : CliffordSchwartz m) (ξ : EuclideanSpace ℝ (Fin m)) :
    unitaryFourier _ _ f ξ = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) •
      ∫ x, Complex.exp (-(Complex.I * ⟪x, ξ⟫)) • f x :=
  (cliffordFourierPlus_toLp hm f).2 ξ

/-- **[BDeSS09b, §4.3]**, p. 42: `𝓗[ψ_{s,k,j}] = (s + k) ψ_{s,k,j}`. -/
theorem section_4_3_oscillator_eigen {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    (schwartzDiracWeyl m).oscillator (cliffordHermiteFunction m s P) =
      ((s + k : ℕ) : ℂ) • cliffordHermiteFunction m s P :=
  oscillator_cliffordHermiteFunction hP hPm s

/-- **[BDeSS09b, §4.3]**, p. 42: `exp(−iπ/2 𝓗)[ψ_{s,k,j}] = ∑ₙ (1/n!)(−iπ/2)ⁿ (s + k)ⁿ ψ_{s,k,j} =
exp(−iπ/2 (s + k)) ψ_{s,k,j}`. -/
theorem section_4_3_exp_eigen {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    HasSum (fun n : ℕ => ((-(Complex.I * ((π / 2 : ℝ) : ℂ))) ^ n / n.factorial : ℂ) •
        ((schwartzDiracWeyl m).oscillator ^ n) (cliffordHermiteFunction m s P))
      (Complex.exp (-(Complex.I * ((π / 2 : ℝ) : ℂ)) * ((s + k : ℕ) : ℂ)) •
        cliffordHermiteFunction m s P) :=
  hasSum_opExpSeries_of_eigen _ (oscillator_cliffordHermiteFunction hP hPm s)

/-- **[BDeSS09b, §4.3]**, p. 42: the series expansion
`𝓕[f] = ∑_{s,k} exp(−i(s + k)π/2) P_{s,k} f` on `L²`, the operator exponential (4.9) and the
integral form (2.6) agreeing there. -/
theorem section_4_3_series (hm : 0 < m) (f : ComplexCliffordL2 m) :
    HasSum (fun i => Complex.exp (-(Complex.I * ((π / 2 * oscillatorEigen i : ℝ) : ℂ))) •
      (cliffordHermitePiece m i).starProjection f) (fourierL2 m f) :=
  hasSum_fourierL2 hm f

/-! ## §4.4.1: The definition of the Clifford–Fourier transform -/

/-- **[BDeSS09b, §4.4.1]**, p. 42: `𝓕²[f](x) = f(−x)`, the parity operator. -/
theorem section_4_4_1_parity (u : ComplexCliffordL2 m) :
    fourierL2 m (fourierL2 m u) = parityL2 _ _ u :=
  unitaryFourierL2_unitaryFourierL2 u

/-- **[BDeSS09b, §4.4.1]**, p. 42: `𝓗^+ + 𝓗^− = 2𝓗 = ∂² − x² − m = O₁ + O₂ − m`, with
Definition 4.2 `𝓗^+ = O₁`, `𝓗^− = O₂ − m`. -/
theorem section_4_4_1_sum :
    (schwartzDiracWeyl m).opOne + ((schwartzDiracWeyl m).opTwo - (m : _)) =
        (2 : ℂ) • (schwartzDiracWeyl m).oscillator ∧
      (schwartzDiracWeyl m).opOne + ((schwartzDiracWeyl m).opTwo - (m : _)) =
        (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
          (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : _) ∧
      (schwartzDiracWeyl m).opOne + ((schwartzDiracWeyl m).opTwo - (m : _)) =
        (schwartzDiracWeyl m).opOne + (schwartzDiracWeyl m).opTwo - (m : _) :=
  (schwartzDiracWeyl m).opOne_add_opTwo_sub_natCast

/-- **[BDeSS09b, Definition 4.2]**, p. 42: `𝓕_{𝓗^±} = exp(−iπ/2 𝓗^±)`, `𝓗^+ = O₁`, `𝓗^− = O₂ − m`,
as the power series on the span of the `ψ_{s,k,j}`. -/
theorem definition_4_2 (σ : ℝ) :
    evenCliffordFourierSeries m σ = opExpSeries ((schwartzDiracWeyl m).oscillator +
      (σ : ℂ) • (schwartzDiracWeyl m).gamma) (π / 2) :=
  rfl

/-- **[BDeSS09b, Proposition 4.5 (i)]**, p. 43: `𝓗^± = 𝓗 ± Γ`, i.e. `O₁ = 𝓗 + Γ`, `O₂ − m = 𝓗 − Γ`. -/
theorem proposition_4_5_i :
    (schwartzDiracWeyl m).opOne = (schwartzDiracWeyl m).oscillator + (schwartzDiracWeyl m).gamma ∧
      (schwartzDiracWeyl m).opTwo - (m : _) =
        (schwartzDiracWeyl m).oscillator - (schwartzDiracWeyl m).gamma :=
  ⟨(schwartzDiracWeyl m).opOne_eq_oscillator_add, (schwartzDiracWeyl m).opTwo_sub_natCast⟩

/-- **[BDeSS09b, Proposition 4.5 (ii)]**, p. 43: `𝓗^+` and `𝓗^−` are Fourier invariant. -/
theorem proposition_4_5_ii :
    (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).opOne =
        (schwartzDiracWeyl m).opOne * (schwartzDiracWeylFourier m).F ∧
      (schwartzDiracWeylFourier m).F * ((schwartzDiracWeyl m).opTwo - (m : _)) =
        ((schwartzDiracWeyl m).opTwo - (m : _)) * (schwartzDiracWeylFourier m).F :=
  ⟨(schwartzDiracWeylFourier m).F_opOne, (schwartzDiracWeylFourier m).F_opTwo_sub_natCast⟩

/-- **[BDeSS09b, Proposition 4.5, proof of (ii)]**, p. 43: `𝓗` and `Γ` are Fourier invariant. -/
theorem proposition_4_5_proof_ii :
    (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).oscillator =
        (schwartzDiracWeyl m).oscillator * (schwartzDiracWeylFourier m).F ∧
      (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).gamma =
        (schwartzDiracWeyl m).gamma * (schwartzDiracWeylFourier m).F :=
  ⟨(schwartzDiracWeylFourier m).F_oscillator, (schwartzDiracWeylFourier m).F_gamma⟩

/-- **[BDeSS09b, Proposition 4.5 (iii)]**, p. 43: `𝓗^+[ψ_{s,k,j}] = C^+_{s,k} ψ_{s,k,j}`,
`C^+_{s,k} = C_{s,k}`. -/
theorem proposition_4_5_iii_plus {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    (schwartzDiracWeyl m).opOne (cliffordHermiteFunction m s P) =
      (positionPowerDiracConstant m k s : ℂ) • cliffordHermiteFunction m s P :=
  opOne_cliffordHermiteFunction hP hPm s

/-- **[BDeSS09b, Proposition 4.5 (iii)]**, p. 43: `𝓗^−[ψ_{s,k,j}] = C^−_{s,k} ψ_{s,k,j}`,
`C^−_{s,k} = C_{s+1,k} − m`. -/
theorem proposition_4_5_iii_minus {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    ((schwartzDiracWeyl m).opTwo - (m : _)) (cliffordHermiteFunction m s P) =
      ((positionPowerDiracConstant m k (s + 1) - m : ℝ) : ℂ) • cliffordHermiteFunction m s P :=
  opTwo_sub_natCast_cliffordHermiteFunction hP hPm s

/-- **[BDeSS09b, Proposition 4.5 (iii)]**, p. 43: `C^−_{s,k} = C_{s+1,k} − m = s + 2k` for even `s`,
`s + 1 − m` for odd `s`. -/
theorem proposition_4_5_iii_value (s k : ℕ) :
    positionPowerDiracConstant m k (s + 1) - m = if Even s then (s : ℝ) + 2 * k else (s : ℝ) + 1 - m :=
  positionPowerDiracConstant_succ_sub_natCast s k

/-- **[BDeSS09b, Corollary 4.1]**, p. 43: `𝓕_{𝓗^+}[ψ_{s,k,j}] = exp(−iπ/2 C^+_{s,k}) ψ_{s,k,j}`, in
`L²`. -/
theorem corollary_4_1_plus (hm : 0 < m) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierL2 hm 1 ((cliffordHermiteFunction m s P).toLp 2) =
      Complex.exp (-(Complex.I * ((π / 2 * positionPowerDiracConstant m k s : ℝ) : ℂ))) •
        (cliffordHermiteFunction m s P).toLp 2 :=
  evenCliffordFourierL2_one_cliffordHermiteFunction hm hP

/-- **[BDeSS09b, Corollary 4.1]**, p. 43: `𝓕_{𝓗^−}[ψ_{s,k,j}] = exp(−iπ/2 C^−_{s,k}) ψ_{s,k,j}`, in
`L²`. -/
theorem corollary_4_1_minus (hm : 0 < m) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierL2 hm (-1) ((cliffordHermiteFunction m s P).toLp 2) =
      Complex.exp (-(Complex.I * ((π / 2 * (positionPowerDiracConstant m k (s + 1) - m) : ℝ) : ℂ))) •
        (cliffordHermiteFunction m s P).toLp 2 :=
  evenCliffordFourierL2_neg_one_cliffordHermiteFunction hm hP

/-- **[BDeSS09b, Corollary 4.1]**, p. 43, for the power series of Definition 4.2:
`𝓕_{𝓗^±}[ψ_{s,k,j}] = exp(−iπ/2 C^±_{s,k}) ψ_{s,k,j}`. -/
theorem corollary_4_1_series {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierSeries m 1 (cliffordHermiteFunction m s P) =
        Complex.exp (-(Complex.I * ((π / 2 * positionPowerDiracConstant m k s : ℝ) : ℂ))) •
          cliffordHermiteFunction m s P ∧
      evenCliffordFourierSeries m (-1) (cliffordHermiteFunction m s P) =
        Complex.exp (-(Complex.I * ((π / 2 * (positionPowerDiracConstant m k (s + 1) - m) : ℝ) : ℂ))) •
          cliffordHermiteFunction m s P :=
  ⟨evenCliffordFourierSeries_one_cliffordHermiteFunction hP,
    evenCliffordFourierSeries_neg_one_cliffordHermiteFunction hP⟩

/-- **[BDeSS09b, §4.4.1]**, p. 43: the series representation
`𝓕_{𝓗^+}[f] = ∑_{s,k} exp(−iπ/2 C^+_{s,k}) P_{s,k} f`. -/
theorem section_4_4_1_series_plus (hm : 0 < m) (f : ComplexCliffordL2 m) :
    HasSum (fun i => Complex.exp (-(Complex.I *
      ((π / 2 * positionPowerDiracConstant m i.2 i.1 : ℝ) : ℂ))) •
      (cliffordHermitePiece m i).starProjection f) (evenCliffordFourierL2 hm 1 f) :=
  hasSum_evenCliffordFourierL2_one hm f

/-- **[BDeSS09b, §4.4.1]**, p. 43: the series representation
`𝓕_{𝓗^−}[f] = ∑_{s,k} exp(−iπ/2 C^−_{s,k}) P_{s,k} f`. -/
theorem section_4_4_1_series_minus (hm : 0 < m) (f : ComplexCliffordL2 m) :
    HasSum (fun i => Complex.exp (-(Complex.I *
      ((π / 2 * (positionPowerDiracConstant m i.2 (i.1 + 1) - m) : ℝ) : ℂ))) •
      (cliffordHermitePiece m i).starProjection f) (evenCliffordFourierL2 hm (-1) f) :=
  hasSum_evenCliffordFourierL2_neg_one hm f

/-- **[BDeSS09b, Proposition 4.6 (i)]**, p. 43: an operator `T` with `T ψ_{s,k,j} = μ_{s,k} ψ_{s,k,j}`,
`μ` real — `𝓗`, `Γ`, `O₁`, `O₂`, `𝓗^+`, `𝓗^−` — is self-adjoint, `⟨T[f], g⟩ = ⟨f, T[g]⟩`, in the scalar
part `⟪·,·⟫_{L²}` and on the span of the `ψ_{s,k,j}`. -/
theorem proposition_4_6_i (hm : 0 < m) {T : Module.End ℂ (CliffordSchwartz m)}
    {μ : ℕ × ℕ → ℝ} (hT : ∀ s k, ∀ P ∈ homogeneousMonogenicSubmodule m k,
      T (cliffordHermiteFunction m s P) = (μ (s, k) : ℂ) • cliffordHermiteFunction m s P)
    {f g : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) (hg : g ∈ cliffordHermiteSpan m) :
    inner ℂ ((T f).toLp 2) (g.toLp 2) = inner ℂ (f.toLp 2) ((T g).toLp 2) :=
  inner_toLp_map_eq_of_eigen hm hT hf hg

/-- **[BDeSS09b, Proposition 4.6 (ii)]**, p. 43: if moreover `μ ≥ 0` — `𝓗`, `O₁`, `O₂`, with the
eigenvalues `s + k`, `C_{s,k}`, `C_{s+1,k}` — then `[⟨T[f], f⟩]₀ ≥ 0`. -/
theorem proposition_4_6_ii (hm : 0 < m) {T : Module.End ℂ (CliffordSchwartz m)}
    {μ : ℕ × ℕ → ℝ} (hT : ∀ s k, ∀ P ∈ homogeneousMonogenicSubmodule m k,
      T (cliffordHermiteFunction m s P) = (μ (s, k) : ℂ) • cliffordHermiteFunction m s P)
    (hμ : ∀ i, 0 ≤ μ i) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    0 ≤ (inner ℂ ((T f).toLp 2) (f.toLp 2)).re ∧ (inner ℂ ((T f).toLp 2) (f.toLp 2)).im = 0 :=
  inner_toLp_map_self_nonneg_of_eigen hm hT hμ hf

/-- **[BDeSS09b, (4.13)]**, p. 43: `𝓕_{𝓗^±} = exp(−iπ/2 (𝓗 ± Γ)) = exp(∓iπ/2 Γ) exp(−iπ/2 𝓗)
= exp(∓iπ/2 Γ) 𝓕`, and `= 𝓕 exp(∓iπ/2 Γ)` (`𝓗` and `Γ` commute), `σ = ±1`. -/
theorem equation_4_13 (hm : 0 < m) (σ : ℝ) :
    evenCliffordFourierL2 hm σ = (cliffordSpectralExp hm
        (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (σ * (π / 2))).comp (fourierL2 m) ∧
      evenCliffordFourierL2 hm σ = (fourierL2 m).comp (cliffordSpectralExp hm
        (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (σ * (π / 2))) :=
  evenCliffordFourierL2_eq_comp hm σ

/-- **[BDeSS09b, §4.4.1]**, p. 43: `𝓗` and `Γ` commute. -/
theorem section_4_4_1_commute :
    (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).oscillator =
      (schwartzDiracWeyl m).oscillator * (schwartzDiracWeyl m).gamma :=
  (schwartzDiracWeyl m).gamma_commute_oscillator

/-- **[BDeSS09b, (4.13)]**, p. 43, with the operator exponential
`exp(∓iπ/2 Γ) = ∑ₖ (1/k!)(∓iπ/2)ᵏ Γᵏ` as power series, on the span of the `ψ_{s,k,j}`. -/
theorem equation_4_13_series (hm : 0 < m) (σ : ℝ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m σ f =
      opExpSeries (schwartzDiracWeyl m).gamma (σ * (π / 2)) (unitaryFourier _ _ f) :=
  evenCliffordFourierSeries_eq_opExpSeries hm σ hf

/-- **[BDeSS09b, §4.4.1]**, p. 44: the integral representation, read through (4.13),
`𝓕_{𝓗^±}[f] = exp(∓iπ/2 Γ_ξ)[(2π)^{−m/2} ∫ exp(−i⟨x, ξ⟩) f(x) dV(x)]`. -/
theorem section_4_4_1_integral (hm : 0 < m) (σ : ℝ) (f : CliffordSchwartz m) :
    evenCliffordFourierL2 hm σ (f.toLp 2) = cliffordSpectralExp hm
        (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (σ * (π / 2)) ((unitaryFourier _ _ f).toLp 2) ∧
      ∀ ξ, unitaryFourier _ _ f ξ = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) •
        ∫ x, Complex.exp (-(Complex.I * ⟪x, ξ⟫)) • f x :=
  evenCliffordFourierL2_toLp hm σ f

/-- **[BDeSS09b, §4.4.1]**, p. 44: `√𝓕_{𝓗^+} √𝓕_{𝓗^−} = √𝓕_{𝓗^−} √𝓕_{𝓗^+} = exp(−iπ/4 (𝓗^+ + 𝓗^−))
= exp(−iπ/2 𝓗) = 𝓕`, `√𝓕_{𝓗^±} = exp(−iπ/4 𝓗^±)` the square roots of `𝓕_{𝓗^±}`. -/
theorem section_4_4_1_square_roots (hm : 0 < m) (σ : ℝ) :
    (cliffordFourierSqrtL2 hm 1).comp (cliffordFourierSqrtL2 hm (-1)) =
        cliffordSpectralExp hm (fun i => (oscillatorEigen i + cliffordHermiteGammaEigenvalue m i.2 i.1) +
          (oscillatorEigen i - cliffordHermiteGammaEigenvalue m i.2 i.1)) (π / 4) ∧
      (cliffordFourierSqrtL2 hm (-1)).comp (cliffordFourierSqrtL2 hm 1) =
        cliffordSpectralExp hm (fun i => (oscillatorEigen i + cliffordHermiteGammaEigenvalue m i.2 i.1) +
          (oscillatorEigen i - cliffordHermiteGammaEigenvalue m i.2 i.1)) (π / 4) ∧
      cliffordSpectralExp hm (fun i => (oscillatorEigen i + cliffordHermiteGammaEigenvalue m i.2 i.1) +
          (oscillatorEigen i - cliffordHermiteGammaEigenvalue m i.2 i.1)) (π / 4) = fourierL2 m ∧
      (cliffordFourierSqrtL2 hm σ).comp (cliffordFourierSqrtL2 hm σ) = evenCliffordFourierL2 hm σ :=
  cliffordFourierSqrtL2_comp hm σ

/-- **[BDeSS09b, §4.4.1]**, p. 44: `Γ − m/2` is invariant and `E + m/2` anti-invariant under the
classical Fourier transform, and both commute with `Γ`. -/
theorem section_4_4_1_fourier_invariance :
    (schwartzDiracWeylFourier m).F * ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) =
        ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) * (schwartzDiracWeylFourier m).F ∧
      (schwartzDiracWeylFourier m).F * ((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) =
        -(((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) * (schwartzDiracWeylFourier m).F) ∧
      (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).euler =
        (schwartzDiracWeyl m).euler * (schwartzDiracWeyl m).gamma :=
  ⟨(schwartzDiracWeylFourier m).F_gamma_sub, (schwartzDiracWeylFourier m).F_euler_add,
    (schwartzDiracWeyl m).gamma_commute_euler⟩

/-- **[BDeSS09b, §4.4.1]**, p. 44: `Γ − m/2` is invariant under the Clifford–Fourier transform. -/
theorem section_4_4_1_gamma_invariant (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 (((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) f) =
        ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) (evenCliffordFourierSeries m 1 f) ∧
      evenCliffordFourierSeries m (-1) (((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) f) =
        ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) (evenCliffordFourierSeries m (-1) f) :=
  evenCliffordFourierSeries_gammaShift hm hf

/-- **[BDeSS09b, §4.4.1]**, p. 44: `E + m/2` is anti-invariant under the Clifford–Fourier transform. -/
theorem section_4_4_1_euler_invariant (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 (((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) f) =
        -(((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) (evenCliffordFourierSeries m 1 f)) ∧
      evenCliffordFourierSeries m (-1) (((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) f) =
        -(((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) (evenCliffordFourierSeries m (-1) f)) :=
  evenCliffordFourierSeries_eulerShift hm hf

/-- **[BDeSS09b, §4.4.1]**, p. 44: the inversion, `(𝓕_{𝓗^±})^{−1} = exp(iπ/2 𝓗^±) = exp(±iπ/2 Γ) 𝓕^{−1}`,
`σ = ±1`. -/
theorem section_4_4_1_inverse (hm : 0 < m) (σ : ℝ) :
    (evenCliffordFourierL2 hm σ).comp (cliffordSpectralExp hm
        (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1) (-(π / 2))) =
        ContinuousLinearMap.id ℂ _ ∧
      (cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
        (-(π / 2))).comp (evenCliffordFourierL2 hm σ) = ContinuousLinearMap.id ℂ _ ∧
      ∀ f, cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
          (-(π / 2)) f = cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1)
            (-(σ * (π / 2))) ((unitaryFourierL2 _ _).symm f) :=
  evenCliffordFourierL2_inverse hm σ

/-- **[BDeSS09b, §4.4.1]**, p. 44: the picture, with `𝒯_T = exp(−iπ/2 T)`: `𝒯_Γ 𝓕 = 𝓕_{𝓗^+}`,
`𝒯_{−Γ} 𝓕 = 𝓕_{𝓗^−}`, `𝒯_{−Γ} 𝓕_{𝓗^+} = 𝓕`, `𝒯_Γ 𝓕_{𝓗^−} = 𝓕`, `𝓕_{𝓗^−} 𝓕_{𝓗^+} = 𝓕²`,
`𝓕_{𝓗^+} 𝓕_{𝓗^−} = 𝓕²` (the edges `𝓕^{1/2}_{𝓗^±}` are `section_4_4_1_square_roots`). -/
theorem section_4_4_1_diagram (hm : 0 < m) :
    (cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (π / 2)).comp
        (fourierL2 m) = evenCliffordFourierL2 hm 1 ∧
      (cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (-(π / 2))).comp
        (fourierL2 m) = evenCliffordFourierL2 hm (-1) ∧
      (cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (-(π / 2))).comp
        (evenCliffordFourierL2 hm 1) = fourierL2 m ∧
      (cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (π / 2)).comp
        (evenCliffordFourierL2 hm (-1)) = fourierL2 m ∧
      (evenCliffordFourierL2 hm (-1)).comp (evenCliffordFourierL2 hm 1) =
        (fourierL2 m).comp (fourierL2 m) ∧
      (evenCliffordFourierL2 hm 1).comp (evenCliffordFourierL2 hm (-1)) =
        (fourierL2 m).comp (fourierL2 m) :=
  evenCliffordFourierL2_diagram hm

/-- **[BDeSS09b, §4.4.1]**, p. 42 (the survey attributes the transform to [BDeSS05b]): this
normalization is `e^{∓iπm/4}` times that of [BDeSS05b], `exp(∓iπ/2 (Γ − m/2)) 𝓕`. -/
theorem section_4_4_1_normalization (hm : 0 < m) :
    evenCliffordFourierL2 hm 1 =
        Complex.exp (-(Complex.I * ((π * m / 4 : ℝ) : ℂ))) • cliffordFourierPlus hm ∧
      evenCliffordFourierL2 hm (-1) =
        Complex.exp (Complex.I * ((π * m / 4 : ℝ) : ℂ)) • cliffordFourierMinus hm :=
  ⟨evenCliffordFourierL2_one_eq_smul hm, evenCliffordFourierL2_neg_one_eq_smul hm⟩

/-! ## §4.4.2: Operational calculus -/

/-- **[BDeSS09b, Proposition 4.7 (i)]**, p. 45: `𝓕_{𝓗^±}[fλ + gμ] = 𝓕_{𝓗^±}[f]λ + 𝓕_{𝓗^±}[g]μ`,
`λ, μ ∈ ℂ_m`. -/
theorem proposition_4_7_i (hm : 0 < m) (lam mu : CliffordCoordVec m) (f g : ComplexCliffordL2 m) :
    evenCliffordFourierL2 hm 1 (rightMulL2 lam f + rightMulL2 mu g) =
        rightMulL2 lam (evenCliffordFourierL2 hm 1 f) + rightMulL2 mu (evenCliffordFourierL2 hm 1 g) ∧
      evenCliffordFourierL2 hm (-1) (rightMulL2 lam f + rightMulL2 mu g) =
        rightMulL2 lam (evenCliffordFourierL2 hm (-1) f) +
          rightMulL2 mu (evenCliffordFourierL2 hm (-1) g) :=
  evenCliffordFourierL2_rightMul hm lam mu f g

/-- **[BDeSS09b, Proposition 4.7 (ii)]**, p. 45: `𝓕_{𝓗^±}[f(ax)](ξ) = a^{−m} 𝓕_{𝓗^±}[f](ξ/a)`,
`a > 0`. -/
theorem proposition_4_7_ii (hm : 0 < m) {a : ℝ} (ha : 0 < a) (u : ComplexCliffordL2 m) :
    evenCliffordFourierL2 hm 1 (dilationL2 _ _ ha u) =
        (((a ^ m)⁻¹ : ℝ) : ℂ) • dilationL2 _ _ (inv_pos.2 ha) (evenCliffordFourierL2 hm 1 u) ∧
      evenCliffordFourierL2 hm (-1) (dilationL2 _ _ ha u) =
        (((a ^ m)⁻¹ : ℝ) : ℂ) • dilationL2 _ _ (inv_pos.2 ha) (evenCliffordFourierL2 hm (-1) u) :=
  evenCliffordFourierL2_dilationL2 hm ha u

/-- **[BDeSS09b, Proposition 4.7, proof of (ii)]**, p. 45: `𝓕[f(ax)](ξ) = a^{−m} 𝓕[f](ξ/a)`. -/
theorem proposition_4_7_proof_ii_fourier {a : ℝ} (ha : 0 < a) (u : ComplexCliffordL2 m) :
    unitaryFourierL2 _ _ (dilationL2 (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m) ha u) =
      (((a ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))⁻¹ : ℝ) : ℂ) •
        dilationL2 _ _ (inv_pos.2 ha) (unitaryFourierL2 _ _ u) :=
  unitaryFourierL2_dilationL2 ha u

/-- **[BDeSS09b, Proposition 4.7, proof of (ii)]**, p. 45: `Γ_ξ` is homogeneous of degree zero,
`Γ_ξ = Γ_{ξ/a}` (it commutes with the dilations), as it commutes with `E`. -/
theorem proposition_4_7_proof_ii_gamma {a : ℝ} (ha : a ≠ 0) (f : CliffordSchwartz m) :
    (schwartzDiracWeyl m).gamma (schwartzDilation _ _ a ha f) =
      schwartzDilation _ _ a ha ((schwartzDiracWeyl m).gamma f) :=
  gamma_schwartzDilation ha f

/-- **[BDeSS09b, Proposition 4.7 (iii)]**, p. 45: `𝓕_{𝓗^±}[x f] = ∓(∓i)ᵐ ∂_ξ 𝓕_{𝓗^∓}[f]`. -/
theorem proposition_4_7_iii {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 ((schwartzDiracWeyl m).pos f) =
        -((-Complex.I) ^ m • (schwartzDiracWeyl m).dirac (evenCliffordFourierSeries m (-1) f)) ∧
      evenCliffordFourierSeries m (-1) ((schwartzDiracWeyl m).pos f) =
        Complex.I ^ m • (schwartzDiracWeyl m).dirac (evenCliffordFourierSeries m 1 f) :=
  evenCliffordFourierSeries_pos hf

/-- **[BDeSS09b, Proposition 4.7 (iii)]**, p. 45: `𝓕_{𝓗^±}[x^{2n} f] = (−1)ⁿ ∂_ξ^{2n} 𝓕_{𝓗^±}[f]`. -/
theorem proposition_4_7_iii_even (n : ℕ) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 (((schwartzDiracWeyl m).pos ^ (2 * n)) f) =
        (-1 : ℂ) ^ n • ((schwartzDiracWeyl m).dirac ^ (2 * n)) (evenCliffordFourierSeries m 1 f) ∧
      evenCliffordFourierSeries m (-1) (((schwartzDiracWeyl m).pos ^ (2 * n)) f) =
        (-1 : ℂ) ^ n • ((schwartzDiracWeyl m).dirac ^ (2 * n)) (evenCliffordFourierSeries m (-1) f) :=
  evenCliffordFourierSeries_pos_pow_two_mul n hf

/-- **[BDeSS09b, Proposition 4.7 (iii)]**, p. 45:
`𝓕_{𝓗^±}[x^{2n+1} f] = ∓(−1)ⁿ(∓i)ᵐ ∂_ξ^{2n+1} 𝓕_{𝓗^∓}[f]`. -/
theorem proposition_4_7_iii_odd (n : ℕ) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 (((schwartzDiracWeyl m).pos ^ (2 * n + 1)) f) =
        (-(-1 : ℂ) ^ n * (-Complex.I) ^ m) •
          ((schwartzDiracWeyl m).dirac ^ (2 * n + 1)) (evenCliffordFourierSeries m (-1) f) ∧
      evenCliffordFourierSeries m (-1) (((schwartzDiracWeyl m).pos ^ (2 * n + 1)) f) =
        ((-1 : ℂ) ^ n * Complex.I ^ m) •
          ((schwartzDiracWeyl m).dirac ^ (2 * n + 1)) (evenCliffordFourierSeries m 1 f) :=
  evenCliffordFourierSeries_pos_pow_two_mul_add_one n hf

/-- **[BDeSS09b, Proposition 4.7 (iv)]**, p. 45: `𝓕_{𝓗^±}[∂_x f] = ∓(∓i)ᵐ ξ 𝓕_{𝓗^∓}[f]`. -/
theorem proposition_4_7_iv {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 ((schwartzDiracWeyl m).dirac f) =
        -((-Complex.I) ^ m • (schwartzDiracWeyl m).pos (evenCliffordFourierSeries m (-1) f)) ∧
      evenCliffordFourierSeries m (-1) ((schwartzDiracWeyl m).dirac f) =
        Complex.I ^ m • (schwartzDiracWeyl m).pos (evenCliffordFourierSeries m 1 f) :=
  evenCliffordFourierSeries_dirac hf

/-- **[BDeSS09b, Proposition 4.7 (iv)]**, p. 45: `𝓕_{𝓗^±}[∂_x^{2n} f] = (−1)ⁿ ξ^{2n} 𝓕_{𝓗^±}[f]`. -/
theorem proposition_4_7_iv_even (n : ℕ) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 (((schwartzDiracWeyl m).dirac ^ (2 * n)) f) =
        (-1 : ℂ) ^ n • ((schwartzDiracWeyl m).pos ^ (2 * n)) (evenCliffordFourierSeries m 1 f) ∧
      evenCliffordFourierSeries m (-1) (((schwartzDiracWeyl m).dirac ^ (2 * n)) f) =
        (-1 : ℂ) ^ n • ((schwartzDiracWeyl m).pos ^ (2 * n)) (evenCliffordFourierSeries m (-1) f) :=
  evenCliffordFourierSeries_dirac_pow_two_mul n hf

/-- **[BDeSS09b, Proposition 4.7 (iv)]**, p. 45:
`𝓕_{𝓗^±}[∂_x^{2n+1} f] = ∓(−1)ⁿ(∓i)ᵐ ξ^{2n+1} 𝓕_{𝓗^∓}[f]`. -/
theorem proposition_4_7_iv_odd (n : ℕ) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 (((schwartzDiracWeyl m).dirac ^ (2 * n + 1)) f) =
        (-(-1 : ℂ) ^ n * (-Complex.I) ^ m) •
          ((schwartzDiracWeyl m).pos ^ (2 * n + 1)) (evenCliffordFourierSeries m (-1) f) ∧
      evenCliffordFourierSeries m (-1) (((schwartzDiracWeyl m).dirac ^ (2 * n + 1)) f) =
        ((-1 : ℂ) ^ n * Complex.I ^ m) •
          ((schwartzDiracWeyl m).pos ^ (2 * n + 1)) (evenCliffordFourierSeries m 1 f) :=
  evenCliffordFourierSeries_dirac_pow_two_mul_add_one n hf

/-- **[BDeSS09b, Proposition 4.7 (v)]**, p. 45: `𝓕_{𝓗^±}[(x∂_x)ⁿ f] = (−1)ⁿ (∂_ξ ξ)ⁿ 𝓕_{𝓗^±}[f]`. -/
theorem proposition_4_7_v_pos_dirac (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 ((((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) ^ n) f) =
        (-1 : ℂ) ^ n • (((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) ^ n)
          (evenCliffordFourierSeries m 1 f) ∧
      evenCliffordFourierSeries m (-1)
          ((((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) ^ n) f) =
        (-1 : ℂ) ^ n • (((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) ^ n)
          (evenCliffordFourierSeries m (-1) f) :=
  evenCliffordFourierSeries_pos_mul_dirac_pow n hf

/-- **[BDeSS09b, Proposition 4.7 (v)]**, p. 45: `𝓕_{𝓗^±}[(∂_x x)ⁿ f] = (−1)ⁿ (ξ∂_ξ)ⁿ 𝓕_{𝓗^±}[f]`. -/
theorem proposition_4_7_v_dirac_pos (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 ((((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) ^ n) f) =
        (-1 : ℂ) ^ n • (((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) ^ n)
          (evenCliffordFourierSeries m 1 f) ∧
      evenCliffordFourierSeries m (-1)
          ((((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) ^ n) f) =
        (-1 : ℂ) ^ n • (((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) ^ n)
          (evenCliffordFourierSeries m (-1) f) :=
  evenCliffordFourierSeries_dirac_mul_pos_pow n hf

/-- **[BDeSS09b, Proposition 4.7, proof of (iii)]**, p. 46: `𝓕[xf] = i∂_ξ 𝓕[f]` (Proposition 2.2). -/
theorem proposition_4_7_proof_iii_fourier :
    (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).pos =
      Complex.I • ((schwartzDiracWeyl m).dirac * (schwartzDiracWeylFourier m).F) :=
  (schwartzDiracWeylFourier m).F_pos

/-- **[BDeSS09b, Proposition 4.7, proof of (iii)]**, p. 46:
`𝓕_{𝓗^+}[xf](ξ) = i exp(−iπ/2 Γ_ξ) ∂_ξ 𝓕[f](ξ)`. -/
theorem proposition_4_7_proof_iii_first (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    evenCliffordFourierSeries m 1 ((schwartzDiracWeyl m).pos f) = Complex.I •
      opExpSeries (schwartzDiracWeyl m).gamma (π / 2)
        ((schwartzDiracWeyl m).dirac (unitaryFourier _ _ f)) :=
  evenCliffordFourierSeries_pos_eq hm hf

/-- **[BDeSS09b, Proposition 4.7, proof of (iii)]**, p. 46: `Γ_ξ∂_ξ = ∂_ξ(m − 1 − Γ_ξ)`, hence
`Γᵏ_ξ∂_ξ = ∂_ξ(m − 1 − Γ_ξ)ᵏ`. -/
theorem proposition_4_7_proof_iii_pow (k : ℕ) :
    (schwartzDiracWeyl m).gamma ^ k * (schwartzDiracWeyl m).dirac =
      (schwartzDiracWeyl m).dirac * ((m : _) - 1 - (schwartzDiracWeyl m).gamma) ^ k :=
  (schwartzDiracWeyl m).gamma_pow_mul_dirac k

/-- **[BDeSS09b, Proposition 4.7, proofs of (iii), (iv)]**, p. 46:
`exp(−iπ/2 Γ_ξ)∂_ξ = ∂_ξ exp(−iπ/2 (m − 1 − Γ_ξ))`, and likewise with `ξ` (by `Γ_ξ ξ = ξ(m − 1 − Γ_ξ)`),
on the span of the `ψ_{s,k,j}`. -/
theorem proposition_4_7_proof_iii_exp (t : ℝ) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    opExpSeries (schwartzDiracWeyl m).gamma t ((schwartzDiracWeyl m).dirac f) =
        (schwartzDiracWeyl m).dirac
          (opExpSeries ((m : Module.End ℂ (CliffordSchwartz m)) - 1 - (schwartzDiracWeyl m).gamma) t f) ∧
      opExpSeries (schwartzDiracWeyl m).gamma t ((schwartzDiracWeyl m).pos f) =
        (schwartzDiracWeyl m).pos
          (opExpSeries ((m : Module.End ℂ (CliffordSchwartz m)) - 1 - (schwartzDiracWeyl m).gamma) t f) :=
  opExpSeries_gamma_dirac_pos t hf

/-- **[BDeSS09b, Proposition 4.7, proof of (iii)]**, p. 46:
`exp(−iπ/2 (m − 1 − Γ_ξ)) = exp(−iπ/2 m) i exp(iπ/2 Γ_ξ)`, as `e^{−it(m−1)} exp(itΓ)` at `t = π/2`. -/
theorem proposition_4_7_proof_iii_shift (t : ℝ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    opExpSeries ((m : Module.End ℂ (CliffordSchwartz m)) - 1 - (schwartzDiracWeyl m).gamma) t f =
      Complex.exp (-(Complex.I * t) * ((m : ℂ) - 1)) •
        opExpSeries (schwartzDiracWeyl m).gamma (-t) f :=
  opExpSeries_natCast_sub_one_sub_gamma t hf

/-- **[BDeSS09b, Proposition 4.7, proof of (iv)]**, p. 46: `𝓕[∂_x f] = iξ 𝓕[f]` and
`Γ_ξ ξ = ξ(m − 1 − Γ_ξ)`. -/
theorem proposition_4_7_proof_iv :
    (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).dirac =
        Complex.I • ((schwartzDiracWeyl m).pos * (schwartzDiracWeylFourier m).F) ∧
      (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).pos =
        (schwartzDiracWeyl m).pos * ((m : _) - 1 - (schwartzDiracWeyl m).gamma) :=
  ⟨(schwartzDiracWeylFourier m).F_dirac, (schwartzDiracWeyl m).gamma_mul_pos⟩

/-- **[BDeSS09b, §4.4.2]**, p. 46: the Fourier transform of a radial function remains radial, and
`Γ` does not affect radial functions. -/
theorem section_4_4_2_radial {f : CliffordSchwartz m} (hf : IsRadial f) :
    IsRadial (unitaryFourier _ _ f) ∧ (schwartzDiracWeyl m).gamma f = 0 :=
  ⟨isRadial_unitaryFourier hf, gamma_eq_zero_of_isRadial hf⟩

/-- **[BDeSS09b, Proposition 4.8]**, p. 46: for a radial (Schwartz) function `f`, `𝓕_{𝓗^±}[f] = 𝓕[f]`. -/
theorem proposition_4_8 (hm : 0 < m) {f : CliffordSchwartz m} (hf : IsRadial f) :
    evenCliffordFourierL2 hm 1 (f.toLp 2) = fourierL2 m (f.toLp 2) ∧
      evenCliffordFourierL2 hm (-1) (f.toLp 2) = fourierL2 m (f.toLp 2) :=
  evenCliffordFourierL2_of_isRadial hm hf

/-- **[BDeSS09b, Proposition 4.8]**, p. 46: `𝓕_{𝓗^±}[δ] = (1/√(2π))ᵐ`, `σ = ±1`. -/
theorem proposition_4_8_delta (σ : ℝ) :
    cliffordFourierGammaDist m σ (TemperedDistribution.delta 0) = distScalar m
      ((((2 * π) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) •
        (volume : Measure (EuclideanSpace ℝ (Fin m))).toTemperedDistribution) :=
  cliffordFourierGammaDist_delta σ

/-- **[BDeSS09b, Proposition 4.8]**, p. 46: `𝓕_{𝓗^±}[1] = (√(2π))ᵐ δ`, `σ = ±1`. -/
theorem proposition_4_8_one (σ : ℝ) :
    cliffordFourierGammaDist m σ (volume : Measure (EuclideanSpace ℝ (Fin m))).toTemperedDistribution =
      distScalar m ((((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) • TemperedDistribution.delta 0) :=
  cliffordFourierGammaDist_one σ

end PartC

section PartD

  open scoped ContDiff

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ₂" => CliffordCoordVec 2

/-! ## §4.5.1: the two-dimensional case, the integral kernel -/

/-- **[BDeSS09b, Lemma 4.4 (i)]**, p. 47: `P^± = ½(1 ± ie₁₂)` satisfy `P^+ + P^− = 1`,
`(P^±)² = P^±`, `P^+P^− = P^−P^+ = 0`; they are self-adjoint. -/
theorem lemma_4_4_i :
    idemPlus + idemMinus = cliffordC 2 1 ∧
      cliffordCoordMul idemPlus idemPlus = idemPlus ∧
      cliffordCoordMul idemMinus idemMinus = idemMinus ∧
      cliffordCoordMul idemPlus idemMinus = 0 ∧ cliffordCoordMul idemMinus idemPlus = 0 ∧
      cliffordDagger 2 idemPlus = idemPlus ∧ cliffordDagger 2 idemMinus = idemMinus :=
  idem_relations

/-- **[BDeSS09b, Lemma 4.4 (ii)]**, p. 47: `P^+(ie₁₂) = P^+`, `P^+ i = P^+(−e₁₂) = (−e₁₂)P^+`,
`P^−(ie₁₂) = −P^−`, `P^− i = P^− e₁₂ = e₁₂ P^−`. -/
theorem lemma_4_4_ii :
    cliffordCoordMul idemPlus (Complex.I • cliffordC 2 bivector12) = idemPlus ∧
      cliffordCoordMul idemPlus (Complex.I • cliffordC 2 1) =
        cliffordCoordMul idemPlus (-cliffordC 2 bivector12) ∧
      cliffordCoordMul idemPlus (-cliffordC 2 bivector12) =
        cliffordCoordMul (-cliffordC 2 bivector12) idemPlus ∧
      cliffordCoordMul idemMinus (Complex.I • cliffordC 2 bivector12) = -idemMinus ∧
      cliffordCoordMul idemMinus (Complex.I • cliffordC 2 1) =
        cliffordCoordMul idemMinus (cliffordC 2 bivector12) ∧
      cliffordCoordMul idemMinus (cliffordC 2 bivector12) =
        cliffordCoordMul (cliffordC 2 bivector12) idemMinus :=
  idem_bivector12

/-- **[BDeSS09b, Lemma 4.4 (iii)]**, p. 47: `P^+(ie₁₂)ᵏ = P^+`, `P^+ e₁₂ᵏ = P^+(−i)ᵏ`,
`P^−(ie₁₂)ᵏ = (−1)ᵏP^−`, `P^− e₁₂ᵏ = P^− iᵏ`. -/
theorem lemma_4_4_iii (k : ℕ) :
    cliffordCoordMul idemPlus (Complex.I ^ k • cliffordC 2 (bivector12 ^ k)) = idemPlus ∧
      cliffordCoordMul idemPlus (cliffordC 2 (bivector12 ^ k)) = (-Complex.I) ^ k • idemPlus ∧
      cliffordCoordMul idemMinus (Complex.I ^ k • cliffordC 2 (bivector12 ^ k)) =
        (-1 : ℂ) ^ k • idemMinus ∧
      cliffordCoordMul idemMinus (cliffordC 2 (bivector12 ^ k)) = Complex.I ^ k • idemMinus :=
  idem_bivector12_pow k

/-- **[BDeSS09b, §4.5.1]**, p. 48: in the plane `Γ = −e₁₂ L₁₂`. -/
theorem section_4_5_1_gamma (φ : CliffordSchwartz 2) (y : E2) :
    (schwartzDiracWeyl 2).gamma φ y = -planeE (angularDerivPlane (φ : E2 → ℂ₂) y) :=
  schwartzDiracWeyl_two_gamma_apply φ y

/-- **[BDeSS09b, (4.14)]**, p. 48, termwise, with the series that follows it:
`exp(−iπ/2 Γ) = P^+ exp(iπ/2 e₁₂L₁₂) + P^− exp(iπ/2 e₁₂L₁₂)`,
`P^+ exp(iπ/2 e₁₂L₁₂) = P^+ ∑ (ie₁₂)ᵏ/k! (π/2)ᵏ L₁₂ᵏ = P^+ exp(π/2 L₁₂)`,
`P^− exp(iπ/2 e₁₂L₁₂) = P^− exp(−π/2 L₁₂)`. -/
theorem equation_4_14 {g : E2 → ℂ₂} (hg : ContDiff ℝ ∞ g) (k : ℕ) (y : E2) :
    (((k.factorial : ℂ))⁻¹ * (-(Complex.I * (π / 2 : ℝ))) ^ k) • (planeGamma^[k] g) y =
        cliffordCoordMul idemPlus ((((k.factorial : ℂ))⁻¹ * (Complex.I * (π / 2 : ℝ)) ^ k) •
          (planeE ^ k) ((angularDerivPlane^[k] g) y)) +
        cliffordCoordMul idemMinus ((((k.factorial : ℂ))⁻¹ * (Complex.I * (π / 2 : ℝ)) ^ k) •
          (planeE ^ k) ((angularDerivPlane^[k] g) y)) ∧
      cliffordCoordMul idemPlus ((((k.factorial : ℂ))⁻¹ * (Complex.I * (π / 2 : ℝ)) ^ k) •
          (planeE ^ k) ((angularDerivPlane^[k] g) y)) =
        cliffordCoordMul idemPlus (((π / 2) ^ k / k.factorial : ℝ) • (angularDerivPlane^[k] g) y) ∧
      cliffordCoordMul idemMinus ((((k.factorial : ℂ))⁻¹ * (Complex.I * (π / 2 : ℝ)) ^ k) •
          (planeE ^ k) ((angularDerivPlane^[k] g) y)) =
        cliffordCoordMul idemMinus (((-(π / 2)) ^ k / k.factorial : ℝ) •
          (angularDerivPlane^[k] g) y) :=
  planeGamma_series_term hg k y

/-- **[BDeSS09b, (4.15)]**, p. 48: `exp(−itΓ)[g] = P^+ exp(tL₁₂)[g] + P^− exp(−tL₁₂)[g]`, summed:
`= P^+ g(R_t y) + P^− g(R_{−t} y)` for `g` the restriction of an entire function (so for the plane
wave `e^{−i⟨x,ξ⟩}`). -/
theorem equation_4_15 {g : E2 → ℂ₂} (hg : ContDiff ℝ ∞ g) {G : ℂ × ℂ → ℂ₂}
    (hG : Differentiable ℂ G) (hgG : ∀ y : E2, g y = G ((y 0 : ℂ), (y 1 : ℂ))) (t : ℝ) (y : E2) :
    HasSum (fun k : ℕ => (((k.factorial : ℂ))⁻¹ * (-(Complex.I * t)) ^ k) • (planeGamma^[k] g) y)
      (cliffordCoordMul idemPlus (g (rotationPlane t y)) +
        cliffordCoordMul idemMinus (g (rotationPlane (-t) y))) :=
  hasSum_planeGamma_iterate hg hG hgG t y

/-- **[BDeSS09b, Lemma 4.5]**, p. 48: `R^± = exp(±π/2 L₁₂)`, `R^+[f](ξ₁, ξ₂) = f(−ξ₂, ξ₁)`,
`R^−[f](ξ₁, ξ₂) = f(ξ₂, −ξ₁)`, for `f` the restriction to `ℝ²` of an entire function on `ℂ²`. -/
theorem lemma_4_5 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E2 → F} (hf : ContDiff ℝ ∞ f) {G : ℂ × ℂ → F} (hG : Differentiable ℂ G)
    (hfG : ∀ y : E2, f y = G ((y 0 : ℂ), (y 1 : ℂ))) (y : E2) :
    HasSum (fun k : ℕ => ((π / 2) ^ k / k.factorial : ℝ) • (angularDerivPlane^[k] f) y)
        (f !₂[-y 1, y 0]) ∧
      HasSum (fun k : ℕ => ((-(π / 2)) ^ k / k.factorial : ℝ) • (angularDerivPlane^[k] f) y)
        (f !₂[y 1, -y 0]) :=
  hasSum_angularDerivPlane_iterate_pi_div_two hf hG hfG y

/-- **[BDeSS09b, Lemma 4.5]**, p. 48, the proof: in polar co-ordinates `L₁₂ = ∂_θ`,
`∂_ψᵏ f(r, θ + ψ) = (L₁₂ᵏ f)(R_ψ ξ)`. -/
theorem lemma_4_5_polar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E2 → F}
    (hf : ContDiff ℝ ∞ f) (y : E2) (k : ℕ) :
    iteratedDeriv k (fun t => f (rotationPlane t y)) =
      fun θ => (angularDerivPlane^[k] f) (rotationPlane θ y) :=
  iteratedDeriv_comp_rotationPlane hf y k

/-- **Erratum to [BDeSS09b, Lemma 4.5]**, p. 48 (from [BDeSS06, Lemma 4.2]), as printed:
`R^+[f](ξ₁, ξ₂) = f(−ξ₂, ξ₁)` for every real-analytic `f` on `ℝ²` fails: for
`f(y) = 1/(1 − 2(y₁ + iy₂)e^{−|y|²})` the series `∑ₖ (π/2)ᵏ/k! L₁₂ᵏ f(2^{−1/2}, 0)` diverges, the
Taylor series in `θ` having radius `< π/2` (`lemma_4_5`). -/
theorem lemma_4_5_printed :
    ¬ ∀ f : E2 → ℂ, AnalyticOnNhd ℝ f Set.univ → ∀ y : E2,
      HasSum (fun k : ℕ => ((π / 2) ^ k / k.factorial : ℝ) • (angularDerivPlane^[k] f) y)
        (f !₂[-y 1, y 0]) :=
  not_forall_hasSum_angularDerivPlane_iterate_of_analytic

/-- **[BDeSS09b, Remark 4.3]**, p. 49: `R^+` is the anti-clockwise rotation by a right angle,
`R_{π/2} ξ = (−ξ₂, ξ₁)`. -/
theorem remark_4_3 (y : E2) : rotationPlane (π / 2) y = quarterTurn y :=
  rotationPlane_pi_div_two y

/-- **[BDeSS09b, §4.5.1]**, p. 49: applying Lemma 4.5 to (4.15),
`exp(−iπ/2 Γ_ξ)[e^{−i⟨x,ξ⟩}] = P^+ e^{−i(x₂ξ₁ − x₁ξ₂)} + P^− e^{−i(x₁ξ₂ − x₂ξ₁)}`, the rotations being
`R_{±π/2} ξ = ±e₁₂ ξ`. -/
theorem section_4_5_1_kernel_rotated (y : E2) :
    rotationPlane (1 * (π / 2)) y = (1 : ℝ) • quarterTurn y ∧
      rotationPlane (-(1 * (π / 2))) y = -((1 : ℝ) • quarterTurn y) :=
  rotationPlane_sign_mul_pi_div_two (Or.inl rfl) y

/-- **[BDeSS09b, Lemma 4.6]**, p. 49: `P^+ e^{−i(x₂ξ₁ − x₁ξ₂)} = P^+ exp(ξ ∧ x)`,
`P^− e^{−i(x₁ξ₂ − x₂ξ₁)} = P^− exp(ξ ∧ x)`. -/
theorem lemma_4_6 (x y : E2) :
    cliffordCoordMul idemPlus (Complex.exp (-(Complex.I * (x 1 * y 0 - x 0 * y 1))) • cliffordC 2 1) =
        cliffordCoordMul idemPlus (cliffordC 2 (planeExp (wedge12 y x))) ∧
      cliffordCoordMul idemMinus (Complex.exp (-(Complex.I * (x 0 * y 1 - x 1 * y 0))) •
        cliffordC 2 1) = cliffordCoordMul idemMinus (cliffordC 2 (planeExp (wedge12 y x))) :=
  idem_cexp_eq_planeExp x y

/-- **[BDeSS09b, §4.5.1]**, p. 49: the closed form of the kernel of `𝓕_{𝓗^+}`,
`exp(−iπ/2 Γ_ξ)[e^{−i⟨x,ξ⟩}] = P^+ exp(ξ ∧ x) + P^− exp(ξ ∧ x) = exp(ξ ∧ x)`. -/
theorem section_4_5_1_kernel (x y : E2) :
    HasSum (fun k : ℕ => (((k.factorial : ℂ))⁻¹ * (-(Complex.I * ((1 * (π / 2) : ℝ) : ℂ))) ^ k) •
        (planeGamma^[k] (fun y => Complex.exp (-(Complex.I * ((1 : ℝ) * ⟪x, y⟫))) •
          cliffordC 2 1)) y)
      (cliffordC 2 (planeExp (1 * 1 * wedge12 y x))) :=
  hasSum_planeGamma_planeWave (Or.inl rfl) x y

/-- **[BDeSS09b, §4.5.1]**, p. 49: the integral representation
`𝓕_{𝓗^+}[f](ξ) = (1/2π) ∫ exp(ξ ∧ x) f(x) dV(x)`. -/
theorem section_4_5_1_integral (φ : CliffordSchwartz 2) :
    ∃ ψ : CliffordSchwartz 2, (ψ : E2 → ℂ₂) = planeCliffordFourier 1 φ ∧
      planeCliffordFourierL2 1 (φ.toLp 2) = ψ.toLp 2 :=
  planeCliffordFourierL2_toLp_eq_integral (Or.inl rfl) φ

/-- **[BDeSS09b, §4.5.1 B)]**, p. 49: the kernel of `𝓕_{𝓗^−}`,
`exp(iπ/2 Γ_ξ)[e^{−i⟨x,ξ⟩}] = exp(−(ξ ∧ x)) = exp(x ∧ ξ)`, and
`𝓕_{𝓗^−}[f](ξ) = (1/2π) ∫ exp(x ∧ ξ) f(x) dV(x)`. -/
theorem section_4_5_1_kernel_minus (φ : CliffordSchwartz 2) :
    (∀ x y : E2, HasSum (fun k : ℕ => (((k.factorial : ℂ))⁻¹ *
        (-(Complex.I * ((-1 * (π / 2) : ℝ) : ℂ))) ^ k) •
        (planeGamma^[k] (fun y => Complex.exp (-(Complex.I * ((1 : ℝ) * ⟪x, y⟫))) •
          cliffordC 2 1)) y) (cliffordC 2 (planeExp (wedge12 x y)))) ∧
      ∃ ψ : CliffordSchwartz 2, (ψ : E2 → ℂ₂) = (fun y => (2 * π)⁻¹ • ∫ x,
          cliffordMulC (planeExp (wedge12 x y)) (φ x)) ∧
        planeCliffordFourierL2 (-1) (φ.toLp 2) = ψ.toLp 2 :=
  planeCliffordFourierL2_neg_one_integral φ

/-- **[BDeSS09b, Remark 4.4 (1)]**, p. 49: the kernels are parabivectors,
`exp(t e₁₂) = cos t + e₁₂ sin t` as the exponential series. -/
theorem remark_4_4_i (t : ℝ) :
    HasSum (fun k : ℕ => cliffordC 2 ((k.factorial : ℝ)⁻¹ • (t • bivector12) ^ k))
      (cliffordC 2 (Real.cos t • 1 + Real.sin t • bivector12)) :=
  hasSum_planeExp t

/-- **[BDeSS09b, (4.16)]**, p. 49: `exp(±(ξ ∧ x)) = cos(ξ₁x₂ − ξ₂x₁) ± e₁₂ sin(ξ₁x₂ − ξ₂x₁)`,
`σ = ±1`. -/
theorem equation_4_16 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y x : E2) :
    planeExp (σ * wedge12 y x) = Real.cos (wedge12 y x) • 1 + σ • Real.sin (wedge12 y x) • bivector12 :=
  planeExp_sign_mul hσ (wedge12 y x)

/-- **[BDeSS09b, Remark 4.4 (2)]**, p. 49: in the plane `ξ ∧ x = (ξ₁x₂ − ξ₂x₁) e₁₂`, whose
coefficient is constant on the co-axial lines. -/
theorem remark_4_4_ii_coaxial (y x : E2) :
    (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp y) *
        CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp x) -
      CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp x) *
        CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp y)) =
      wedge12 y x • bivector12 :=
  wedge_eq_wedge12_smul y x

/-- **[BDeSS09b, Remark 4.4 (2)]**, p. 49: the Fourier cosine transform
`𝓕_cos[f](ξ) = (1/2π) ∫ cos(ξ₁x₂ − ξ₂x₁) f(x) dV(x)`. -/
theorem remark_4_4_ii_cos (f : E2 → ℂ₂) (y : E2) :
    planeFourierCos f y = (2 * π)⁻¹ • ∫ x, Real.cos (wedge12 y x) • f x :=
  rfl

/-- **[BDeSS09b, Remark 4.4 (2)]**, p. 49: the Fourier sine transform
`𝓕_sin[f](ξ) = (1/2π) ∫ sin(ξ₁x₂ − ξ₂x₁) f(x) dV(x)`. -/
theorem remark_4_4_ii_sin (f : E2 → ℂ₂) (y : E2) :
    planeFourierSin f y = (2 * π)⁻¹ • ∫ x, Real.sin (wedge12 y x) • f x :=
  rfl

/-- **[BDeSS09b, Remark 4.4 (2)]**, p. 49: `𝓕_{𝓗^±}[f] = 𝓕_cos[f] ± e₁₂ 𝓕_sin[f]`. -/
theorem remark_4_4_ii {f : E2 → ℂ₂} (hf : Integrable f) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : E2) :
    planeCliffordFourier σ f y = planeFourierCos f y + σ • planeE (planeFourierSin f y) :=
  planeCliffordFourier_eq_cos_add_sin hf hσ y

/-! ## §4.5.2: the two-dimensional Clifford–Fourier transform as a linear operator -/

/-- **[BDeSS09b, §4.5.2]**, p. 50: `exp(ξ ∧ x) f(x)` is integrable for `f ∈ L₁`, and
`|∫ exp(ξ ∧ x) f| ≤ ∫ |exp(ξ ∧ x) f| ≤ 4 ∫ |exp(ξ ∧ x)| |f| ≤ 8 ∫ |f|`. -/
theorem section_4_5_2_l1 {f : E2 → ℂ₂} (hf : Integrable f) (σ : ℝ) (y : E2) :
    Integrable (fun x => cliffordMulC (planeExp (σ * wedge12 y x)) (f x)) ∧
      ‖∫ x, cliffordMulC (planeExp (σ * wedge12 y x)) (f x)‖ ≤
        ∫ x, ‖cliffordMulC (planeExp (σ * wedge12 y x)) (f x)‖ ∧
      ∫ x, ‖cliffordMulC (planeExp (σ * wedge12 y x)) (f x)‖ ≤
        4 * ∫ x, ‖cliffordC 2 (planeExp (σ * wedge12 y x))‖ * ‖f x‖ ∧
      4 * ∫ x, ‖cliffordC 2 (planeExp (σ * wedge12 y x))‖ * ‖f x‖ ≤ 8 * ∫ x, ‖f x‖ :=
  norm_integral_planeKernel_le hf σ y

/-- **[BDeSS09b, §4.5.2]**, p. 50: `|exp(ξ ∧ x)| = |cos + e₁₂ sin| ≤ |cos| + |sin| ≤ 2`. -/
theorem section_4_5_2_kernel_bound (t : ℝ) :
    ‖cliffordC 2 (planeExp t)‖ ≤ |Real.cos t| + |Real.sin t| ∧ |Real.cos t| + |Real.sin t| ≤ 2 :=
  norm_cliffordC_planeExp_le t

/-- **[BDeSS09b, Theorem 4.2]**, p. 50: for `f ∈ L₁(ℝ²)`, `𝓕_{𝓗^±}[f] ∈ L_∞ ∩ C₀` and
`‖𝓕_{𝓗^±}[f]‖_∞ ≤ (4/π) ‖f‖₁`. -/
theorem theorem_4_2 {f : E2 → ℂ₂} (hf : Integrable f) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    MemLp (planeCliffordFourier σ f) ⊤ volume ∧ Continuous (planeCliffordFourier σ f) ∧
      Tendsto (planeCliffordFourier σ f) (cocompact E2) (𝓝 0) ∧
      ∀ y, ‖planeCliffordFourier σ f y‖ ≤ 4 / π * ∫ x, ‖f x‖ :=
  planeCliffordFourier_integrable hf hσ

/-- **[BDeSS09b, Theorem 4.2]**, p. 50, the proof: `|𝓕_{𝓗^±}[f](ξ) − 𝓕_{𝓗^±}[f](ξ')| ≤ (8/π) ‖f‖₁`. -/
theorem theorem_4_2_difference (σ : ℝ) (f : E2 → ℂ₂) (y y' : E2) :
    ‖planeCliffordFourier σ f y - planeCliffordFourier σ f y'‖ ≤ 8 / π * ∫ x, ‖f x‖ :=
  norm_planeCliffordFourier_sub_le σ f y y'

/-- **[BDeSS09b, Proposition 4.9 (i)]**, p. 50, the shift theorem:
`𝓕_{𝓗^±}[τ_h f](ξ) = exp(±(ξ ∧ h)) 𝓕_{𝓗^±}[f](ξ)`. -/
theorem proposition_4_9_i (σ : ℝ) (f : E2 → ℂ₂) (h y : E2) :
    planeCliffordFourier σ (fun x => f (x - h)) y =
      cliffordMulC (planeExp (σ * wedge12 y h)) (planeCliffordFourier σ f y) :=
  planeCliffordFourier_comp_sub σ f h y

/-- **[BDeSS09b, Proposition 4.9 (ii)]**, p. 50, frequency reversion:
`𝓕_{𝓗^±}[f](−ξ) = 𝓕_{𝓗^∓}[f](ξ)`. -/
theorem proposition_4_9_ii (σ : ℝ) (f : E2 → ℂ₂) (y : E2) :
    planeCliffordFourier σ f (-y) = planeCliffordFourier (-σ) f y :=
  planeCliffordFourier_neg σ f y

/-- **[BDeSS09b, Proposition 4.9 (iii)]**, p. 51, Hermitean conjugation:
`(𝓕_{𝓗^+}[f](ξ))† = (1/2π) ∫ f†(x) exp(x ∧ ξ) dV(x)`,
`(𝓕_{𝓗^−}[f](ξ))† = (1/2π) ∫ f†(x) exp(ξ ∧ x) dV(x)`. -/
theorem proposition_4_9_iii {f : E2 → ℂ₂} (hf : Integrable f) (σ : ℝ) (y : E2) :
    cliffordDagger 2 (planeCliffordFourier σ f y) =
      (2 * π)⁻¹ • ∫ x, cliffordMulRightC (planeExp (σ * wedge12 x y)) (cliffordDagger 2 (f x)) :=
  cliffordDagger_planeCliffordFourier hf σ y

/-- **[BDeSS09b, Proposition 4.9 (iv)]**, p. 51, the modulation theorem:
`𝓕_{𝓗^±}[exp(x ∧ h) f(x)](ξ) = τ_{±h} 𝓕_{𝓗^±}[f](ξ)`. -/
theorem proposition_4_9_iv {σ : ℝ} (hσ : σ * σ = 1) (f : E2 → ℂ₂) (h y : E2) :
    planeCliffordFourier σ (fun x => cliffordMulC (planeExp (wedge12 x h)) (f x)) y =
      planeCliffordFourier σ f (y - σ • h) :=
  planeCliffordFourier_modulation hσ f h y

/-- **[BDeSS09b, Proposition 4.9 (v)]**, p. 51, the transfer formula:
`∫ (𝓕_{𝓗^±}[f](ξ))† g(ξ) dV(ξ) = ∫ f†(ξ) 𝓕_{𝓗^±}[g](ξ) dV(ξ)`. -/
theorem proposition_4_9_v {f g : E2 → ℂ₂} (hf : Integrable f) (hg : Integrable g) (σ : ℝ) :
    ∫ y, cliffordCoordMul (cliffordDagger 2 (planeCliffordFourier σ f y)) (g y) =
      ∫ y, cliffordCoordMul (cliffordDagger 2 (f y)) (planeCliffordFourier σ g y) :=
  integral_dagger_planeCliffordFourier_mul hf hg σ

/-- **[BDeSS09b, Proposition 4.9 (vi)]**, p. 51, the convolution theorem for a parabivector-valued
`f^p = f₀ + f₁₂e₁₂`: `𝓕_{𝓗^±}[f^p ∗ g](ξ) = 2π 𝓕_{𝓗^±}[f^p](ξ) 𝓕_{𝓗^±}[g](ξ)`. -/
theorem proposition_4_9_vi_parabivector {f₀ f₁₂ : E2 → ℂ} {g : E2 → ℂ₂}
    (hf : Integrable fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)
    (hg : Integrable g) (σ : ℝ) (y : E2) :
    planeCliffordFourier σ
        (planeConvolution (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) g) y =
      (2 * π) • cliffordCoordMul
        (planeCliffordFourier σ (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) y)
        (planeCliffordFourier σ g y) :=
  planeCliffordFourier_convolution_parabivector hf hg σ y

/-- **[BDeSS09b, Proposition 4.9 (vi)]**, p. 51, the convolution theorem for a vector-valued
`f⃗ = f₁e₁ + f₂e₂`: `𝓕_{𝓗^±}[f⃗ ∗ g](ξ) = 2π 𝓕_{𝓗^±}[f⃗](ξ) 𝓕_{𝓗^∓}[g](ξ)`. -/
theorem proposition_4_9_vi_vector {f₁ f₂ : E2 → ℂ} {g : E2 → ℂ₂}
    (hf : Integrable fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
      f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))
    (hg : Integrable g) (σ : ℝ) (y : E2) :
    planeCliffordFourier σ (planeConvolution (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
        f₂ x • cliffordC 2 (euclideanCliffordGenerator 1)) g) y =
      (2 * π) • cliffordCoordMul
        (planeCliffordFourier σ (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
          f₂ x • cliffordC 2 (euclideanCliffordGenerator 1)) y)
        (planeCliffordFourier (-σ) g y) :=
  planeCliffordFourier_convolution_vector hf hg σ y

/-- **[BDeSS09b, Proposition 4.9 (vi)]**, p. 51: the Clifford convolution
`(f ∗ g)(x) = ∫ f(x − x') g(x') dV(x')`. -/
theorem proposition_4_9_vi_convolution (f g : E2 → ℂ₂) (x : E2) :
    planeConvolution f g x = ∫ x', cliffordCoordMul (f (x - x')) (g x') :=
  planeConvolution_eq f g x

/-- **[BDeSS09b, Proposition 4.9 (vii)]**, p. 51, the multiplication theorem for a Fourier-invertible
parabivector-valued `f^p`: `𝓕_{𝓗^±}[f^p g](ξ) = (1/2π)(𝓕_{𝓗^±}[f^p] ∗ 𝓕_{𝓗^±}[g])(ξ)`. -/
theorem proposition_4_9_vii_parabivector {f₀ f₁₂ : E2 → ℂ} {g : E2 → ℂ₂} {σ : ℝ}
    (hF : Integrable (planeCliffordFourier σ
      (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)))
    (hinv : ∀ x, f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12 = planeCliffordFourier σ
      (planeCliffordFourier σ (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)) x)
    (hg : Integrable g) (ξ : E2) :
    planeCliffordFourier σ
        (fun x => cliffordCoordMul (f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) (g x)) ξ =
      (2 * π)⁻¹ • planeConvolution (planeCliffordFourier σ
        (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)) (planeCliffordFourier σ g) ξ :=
  planeCliffordFourier_mul_parabivector hF hinv hg ξ

/-- **[BDeSS09b, Proposition 4.9 (vii)]**, p. 51, the multiplication theorem for a Fourier-invertible
vector-valued `f⃗`: `𝓕_{𝓗^±}[f⃗ g](ξ) = (1/2π)(𝓕_{𝓗^±}[f⃗] ∗ 𝓕_{𝓗^∓}[g])(ξ)`. -/
theorem proposition_4_9_vii_vector {f₁ f₂ : E2 → ℂ} {g : E2 → ℂ₂} {σ : ℝ}
    (hF : Integrable (planeCliffordFourier σ (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
      f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))))
    (hinv : ∀ x, f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
      f₂ x • cliffordC 2 (euclideanCliffordGenerator 1) = planeCliffordFourier σ (planeCliffordFourier σ
        (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
          f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))) x)
    (hg : Integrable g) (ξ : E2) :
    planeCliffordFourier σ (fun x => cliffordCoordMul (f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
        f₂ x • cliffordC 2 (euclideanCliffordGenerator 1)) (g x)) ξ =
      (2 * π)⁻¹ • planeConvolution (planeCliffordFourier σ
        (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
          f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))) (planeCliffordFourier (-σ) g) ξ :=
  planeCliffordFourier_mul_vector hF hinv hg ξ

/-- **[BDeSS09b, Proposition 4.9 (viii)]**, p. 51, the rotation rule:
`𝓕_{𝓗^±}[f(s x s̄)](ξ) = 𝓕_{𝓗^±}[f(x)](s ξ s̄)`, `s ∈ Spin(2)`. -/
theorem proposition_4_9_viii (s : spinGroup (euclideanQuadraticForm 2)) (σ : ℝ) (f : E2 → ℂ₂)
    (ξ : E2) :
    planeCliffordFourier σ (fun x => f (spinSandwich s x)) ξ =
      planeCliffordFourier σ f (spinSandwich s ξ) :=
  planeCliffordFourier_comp_spinSandwich s σ f ξ

/-- **[BDeSS09b, Proposition 4.9 (i)]**, p. 51, the proof:
`exp(ξ ∧ u + ξ ∧ h) = exp(ξ ∧ u) exp(ξ ∧ h) = exp(ξ ∧ h) exp(ξ ∧ u)`. -/
theorem proposition_4_9_i_proof (ξ u h : E2) :
    planeExp (wedge12 ξ u + wedge12 ξ h) = planeExp (wedge12 ξ u) * planeExp (wedge12 ξ h) ∧
      planeExp (wedge12 ξ u) * planeExp (wedge12 ξ h) = planeExp (wedge12 ξ h) * planeExp (wedge12 ξ u) :=
  planeExp_add_and_commute _ _

/-- **[BDeSS09b, Proposition 4.9 (ii)]**, p. 52, the proof: `exp((−ξ) ∧ x) = exp(x ∧ ξ)`. -/
theorem proposition_4_9_ii_proof (ξ x : E2) : planeExp (wedge12 (-ξ) x) = planeExp (wedge12 x ξ) :=
  planeExp_wedge12_neg_left ξ x

/-- **[BDeSS09b, Proposition 4.9 (iii)]**, p. 52, the proof: `(ξ ∧ x)‾ = x ∧ ξ` and
`exp(ξ ∧ x)‾ = exp(x ∧ ξ)`. -/
theorem proposition_4_9_iii_proof (ξ x : E2) :
    cliffordConj (wedge12 ξ x • bivector12) = wedge12 x ξ • bivector12 ∧
      cliffordConj (planeExp (wedge12 ξ x)) = planeExp (wedge12 x ξ) :=
  cliffordConj_wedge12_smul_bivector12 ξ x

/-- **[BDeSS09b, Proposition 4.9 (iv)]**, p. 52, the proof: `exp(ξ ∧ x) exp(x ∧ h) = exp((ξ − h) ∧ x)`. -/
theorem proposition_4_9_iv_proof (ξ x h : E2) :
    planeExp (wedge12 ξ x) * planeExp (wedge12 x h) = planeExp (wedge12 (ξ - h) x) :=
  planeExp_wedge12_mul_planeExp ξ x h

/-- **[BDeSS09b, Proposition 4.9 (vi)]**, p. 52, the proof: a parabivector commutes with the kernels,
`exp(±(ξ ∧ x)) f^p(u) = f^p(u) exp(±(ξ ∧ x))`. -/
theorem proposition_4_9_vi_parabivector_commute (t : ℝ) (a b : ℂ) :
    cliffordMulC (planeExp t) (a • cliffordC 2 1 + b • cliffordC 2 bivector12) =
      cliffordMulRightC (planeExp t) (a • cliffordC 2 1 + b • cliffordC 2 bivector12) :=
  cliffordMulC_planeExp_parabivector t a b

/-- **[BDeSS09b, Proposition 4.9 (vi)]**, p. 52, the proof: a vector transforms the kernel of
`𝓕_{𝓗^+}` into that of `𝓕_{𝓗^−}`, `exp(±(ξ ∧ x)) f⃗(u) = f⃗(u) exp(∓(ξ ∧ x))`. -/
theorem proposition_4_9_vi_vector_commute (t : ℝ) (a b : ℂ) :
    cliffordMulC (planeExp t) (a • cliffordC 2 (euclideanCliffordGenerator 0) +
        b • cliffordC 2 (euclideanCliffordGenerator 1)) =
      cliffordMulRightC (planeExp (-t)) (a • cliffordC 2 (euclideanCliffordGenerator 0) +
        b • cliffordC 2 (euclideanCliffordGenerator 1)) :=
  cliffordMulC_planeExp_vector t a b

/-- **[BDeSS09b, Proposition 4.9 (vi)]**, p. 53, the proof: for `f = f^p + f⃗`,
`𝓕_{𝓗^±}[f ∗ g] = 2π 𝓕_{𝓗^±}[f^p] 𝓕_{𝓗^±}[g] + 2π 𝓕_{𝓗^±}[f⃗] 𝓕_{𝓗^∓}[g]`. -/
theorem proposition_4_9_vi_general {f₀ f₁₂ f₁ f₂ : E2 → ℂ} {g : E2 → ℂ₂}
    (hp : Integrable fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)
    (hv : Integrable fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
      f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))
    (hg : Integrable g) (σ : ℝ) (y : E2) :
    planeCliffordFourier σ (planeConvolution (fun x => (f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) +
        (f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
          f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))) g) y =
      (2 * π) • cliffordCoordMul
          (planeCliffordFourier σ (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) y)
          (planeCliffordFourier σ g y) +
        (2 * π) • cliffordCoordMul
          (planeCliffordFourier σ (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
            f₂ x • cliffordC 2 (euclideanCliffordGenerator 1)) y)
          (planeCliffordFourier (-σ) g y) :=
  planeCliffordFourier_convolution_add hp hv hg σ y

/-- **[BDeSS09b, Proposition 4.9 (vii)]**, p. 53, the proof: `(𝓕_{𝓗^±})^{−1} = 𝓕_{𝓗^±}`, with
`exp(±iπ/2 Γ_ξ)[e^{i⟨x,ξ⟩}] = exp(±(ξ ∧ x))`. -/
theorem proposition_4_9_vii_inverse {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    cliffordSpectralExp two_pos
        (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue 2 i.2 i.1) (-(π / 2)) =
      planeCliffordFourierL2 σ ∧
    (∀ x y : E2, HasSum (fun k : ℕ => (((k.factorial : ℂ))⁻¹ *
        (-(Complex.I * ((-σ * (π / 2) : ℝ) : ℂ))) ^ k) •
        (planeGamma^[k] (fun y => Complex.exp (-(Complex.I * ((-1 : ℝ) * ⟪x, y⟫))) •
          cliffordC 2 1)) y) (cliffordC 2 (planeExp (σ * wedge12 y x)))) :=
  planeCliffordFourierL2_inverse hσ

/-- **[BDeSS09b, Proposition 4.9 (vii)]**, p. 53, the proof: the spectrum of a parabivector-valued
function is parabivector-valued, `𝓕_{𝓗^±}[f^p] = 𝓕_cos[f^p] ± e₁₂ 𝓕_sin[f^p]
= 𝓕_cos[f₀] + 𝓕_cos[f₁₂] e₁₂ ± e₁₂ 𝓕_sin[f₀] ∓ 𝓕_sin[f₁₂]`. -/
theorem proposition_4_9_vii_parabivector_spectrum {f₀ f₁₂ : E2 → ℂ} (h₀ : Integrable f₀)
    (h₁₂ : Integrable f₁₂) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : E2) :
    planeCliffordFourier σ (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) y =
        planeFourierCos (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) y +
          σ • planeE (planeFourierSin (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) y) ∧
      planeFourierCos (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) y +
          σ • planeE (planeFourierSin (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) y) =
        planeFourierCos f₀ y • cliffordC 2 1 + planeFourierCos f₁₂ y • cliffordC 2 bivector12 +
          σ • (planeFourierSin f₀ y • cliffordC 2 bivector12) - σ • (planeFourierSin f₁₂ y • cliffordC 2 1) :=
  planeCliffordFourier_parabivector h₀ h₁₂ hσ y

/-- **[BDeSS09b, Proposition 4.9 (vii)]**, p. 53, the proof: the spectrum of a vector-valued function
is vector-valued, `𝓕_{𝓗^±}[f⃗] = 𝓕_cos[f₁] e₁ + 𝓕_cos[f₂] e₂ ± e₂ 𝓕_sin[f₁] ∓ e₁ 𝓕_sin[f₂]`. -/
theorem proposition_4_9_vii_vector_spectrum {f₁ f₂ : E2 → ℂ} (h₁ : Integrable f₁) (h₂ : Integrable f₂)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : E2) :
    planeCliffordFourier σ (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
        f₂ x • cliffordC 2 (euclideanCliffordGenerator 1)) y =
      planeFourierCos f₁ y • cliffordC 2 (euclideanCliffordGenerator 0) +
        planeFourierCos f₂ y • cliffordC 2 (euclideanCliffordGenerator 1) +
        σ • (planeFourierSin f₁ y • cliffordC 2 (euclideanCliffordGenerator 1)) -
        σ • (planeFourierSin f₂ y • cliffordC 2 (euclideanCliffordGenerator 0)) :=
  planeCliffordFourier_vector h₁ h₂ hσ y

/-- **[BDeSS09b, Proposition 4.9 (vii)]**, p. 54, the proof: for `f = f^p + f⃗`,
`𝓕_{𝓗^±}[f g] = (1/2π) 𝓕_{𝓗^±}[f^p] ∗ 𝓕_{𝓗^±}[g] + (1/2π) 𝓕_{𝓗^±}[f⃗] ∗ 𝓕_{𝓗^∓}[g]`. -/
theorem proposition_4_9_vii_general {f₀ f₁₂ f₁ f₂ : E2 → ℂ} {g : E2 → ℂ₂} {σ : ℝ}
    (hFp : Integrable (planeCliffordFourier σ
      (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)))
    (hinvp : ∀ x, f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12 = planeCliffordFourier σ
      (planeCliffordFourier σ (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)) x)
    (hFv : Integrable (planeCliffordFourier σ (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
      f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))))
    (hinvv : ∀ x, f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
      f₂ x • cliffordC 2 (euclideanCliffordGenerator 1) = planeCliffordFourier σ (planeCliffordFourier σ
        (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
          f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))) x)
    (hg : Integrable g) (ξ : E2) :
    planeCliffordFourier σ (fun x => cliffordCoordMul ((f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) +
        (f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
          f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))) (g x)) ξ =
      (2 * π)⁻¹ • planeConvolution (planeCliffordFourier σ
          (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)) (planeCliffordFourier σ g) ξ +
        (2 * π)⁻¹ • planeConvolution (planeCliffordFourier σ
          (fun x => f₁ x • cliffordC 2 (euclideanCliffordGenerator 0) +
            f₂ x • cliffordC 2 (euclideanCliffordGenerator 1))) (planeCliffordFourier (-σ) g) ξ :=
  planeCliffordFourier_mul_add hFp hinvp hFv hinvv hg ξ

/-- **[BDeSS09b, Proposition 4.9 (viii)]**, p. 54, the proof: `s (u ∧ ξ) s̄ = (s u s̄) ∧ (s ξ s̄)`. -/
theorem proposition_4_9_viii_wedge {m : ℕ} (s : spinGroup (euclideanQuadraticForm m))
    (u ξ : EuclideanSpace ℝ (Fin m)) :
    (s : EuclideanCliffordAlgebra m) * euclideanWedge u ξ * star (s : EuclideanCliffordAlgebra m) =
      euclideanWedge (spinSandwich s u) (spinSandwich s ξ) :=
  euclideanWedge_spinSandwich s u ξ

/-- **[BDeSS09b, Proposition 4.9 (viii)]**, p. 54, the proof: `exp(ξ ∧ s̄us) = s̄ exp(sξs̄ ∧ u) s`. -/
theorem proposition_4_9_viii_kernel (s : spinGroup (euclideanQuadraticForm 2)) (ξ u : E2) :
    planeExp (wedge12 ξ ((spinSandwich s).symm u)) =
      star (s : EuclideanCliffordAlgebra 2) * planeExp (wedge12 (spinSandwich s ξ) u) * s :=
  planeExp_wedge12_spinSandwich_symm s ξ u

/-- **[BDeSS09b, Proposition 4.9 (viii)]**, p. 54, the proof: `e₁₂ ω = −ω e₁₂` for a vector `ω`. -/
theorem proposition_4_9_viii_anticommute (v : Fin 2 → ℝ) :
    bivector12 * CliffordAlgebra.ι (euclideanQuadraticForm 2) v =
      -(CliffordAlgebra.ι (euclideanQuadraticForm 2) v * bivector12) :=
  bivector12_mul_ι_anticomm v

/-- **[BDeSS09b, Proposition 4.9 (viii)]**, p. 54, the proof: `e₁₂ s = s e₁₂` for `s ∈ Spin(2)`. -/
theorem proposition_4_9_viii_commute (s : spinGroup (euclideanQuadraticForm 2)) :
    bivector12 * (s : EuclideanCliffordAlgebra 2) = (s : EuclideanCliffordAlgebra 2) * bivector12 :=
  bivector12_mul_spin s

/-- **[BDeSS09b, Remark 4.5 (2)]**, p. 54: `(𝓕_{𝓗^±}[f](ξ))† = [f†]𝓕_{𝓗^∓}(ξ)`, the transform
acting from the right. -/
theorem remark_4_5_ii {f : E2 → ℂ₂} (hf : Integrable f) (σ : ℝ) (y : E2) :
    cliffordDagger 2 (planeCliffordFourier σ f y) =
      planeCliffordFourierRight (-σ) (fun x => cliffordDagger 2 (f x)) y :=
  cliffordDagger_planeCliffordFourier_eq_right hf σ y

/-- **[BDeSS09b, Remark 4.5 (2)]**, p. 54: (iii) can not be rewritten as
`(𝓕_{𝓗^±}[f](ξ))† = 𝓕_{𝓗^∓}[f†](ξ)`. -/
theorem remark_4_5_ii_not {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ¬ ∀ f : E2 → ℂ₂, Integrable f → ∀ y : E2,
      cliffordDagger 2 (planeCliffordFourier σ f y) =
        planeCliffordFourier (-σ) (fun x => cliffordDagger 2 (f x)) y :=
  not_forall_cliffordDagger_planeCliffordFourier hσ

/-- **[BDeSS09b, Remark 4.5 (3)]**, p. 54: for a rotation-invariant `f`, `f(s x s̄) = f(x)`,
`𝓕_{𝓗^±}[f](s ξ s̄) = 𝓕_{𝓗^±}[f](ξ)`. -/
theorem remark_4_5_iii {f : E2 → ℂ₂}
    (hf : ∀ (s : spinGroup (euclideanQuadraticForm 2)) x, f (spinSandwich s x) = f x) (σ : ℝ)
    (s : spinGroup (euclideanQuadraticForm 2)) (ξ : E2) :
    planeCliffordFourier σ f (spinSandwich s ξ) = planeCliffordFourier σ f ξ :=
  planeCliffordFourier_spinSandwich_of_invariant hf σ s ξ

/-- **[BDeSS09b, Theorem 4.3]**, p. 54: `𝓕_{𝓗^±}[φ] ∈ 𝓢(ℝ²)` for `φ ∈ 𝓢(ℝ²)`. -/
theorem theorem_4_3 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (φ : CliffordSchwartz 2) :
    ∃ ψ : CliffordSchwartz 2, (ψ : E2 → ℂ₂) = planeCliffordFourier σ φ :=
  exists_schwartz_planeCliffordFourier hσ φ

/-- **[BDeSS09b, (4.17)]**, p. 54: `p*_{ℓ,k}(𝓕_{𝓗^±}[φ]) ≤ C p_{ℓ+2,k}(φ)`. -/
theorem equation_4_17 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ℓ k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : CliffordSchwartz 2,
      seminormStar ℓ k (planeCliffordFourierSchwartz σ φ) ≤ C * seminormP (ℓ + 2) k φ :=
  seminormStar_planeCliffordFourierSchwartz_le hσ ℓ k

/-- **[BDeSS09b, Theorem 4.3]**, p. 55, the proof: `{p*_{ℓ,k}}` is a system of seminorms on `𝓢(ℝ²)`. -/
theorem theorem_4_3_seminorms_star : WithSeminorms seminormStarSeminorm :=
  withSeminorms_seminormStar

/-- **[BDeSS09b, Theorem 4.3]**, p. 55, the proof: `{p_{ℓ,k}}` is an equivalent system of seminorms
on `𝓢(ℝ²)`. -/
theorem theorem_4_3_seminorms_p : WithSeminorms seminormPSeminorm :=
  withSeminorms_seminormP

/-- **[BDeSS09b, Theorem 4.3]**, p. 55, the proof:
`∂_ξ^α 𝓕_{𝓗^±}[φ](ξ) = (±e₁₂)^{α₁}(∓e₁₂)^{α₂} 𝓕_{𝓗^±}[x₁^{α₂}x₂^{α₁} φ(x)](ξ)`. -/
theorem theorem_4_3_derivative {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (α : ℕ × ℕ) :
    planePartialMonomial ℂ₂ α * ((planeCliffordFourierSchwartz σ : CliffordSchwartz 2 →L[ℂ]
        CliffordSchwartz 2) : Module.End ℂ (CliffordSchwartz 2)) =
      ((σ : ℂ) ^ α.1 * (-σ : ℂ) ^ α.2) • (schwartzE ^ (α.2 + α.1) *
        ((planeCliffordFourierSchwartz σ : CliffordSchwartz 2 →L[ℂ] CliffordSchwartz 2) :
          Module.End ℂ (CliffordSchwartz 2)) * (schwartzCoordOp 1 ^ α.1 * schwartzCoordOp 0 ^ α.2)) :=
  planePartialMonomial_mul_planeCliffordFourierSchwartz hσ α

/-- **[BDeSS09b, Theorem 4.3]**, p. 55, the proof:
`𝓕_{𝓗^±}[∂_x^α φ](ξ) = (±e₁₂)^{α₁}(∓e₁₂)^{α₂} ξ₁^{α₂}ξ₂^{α₁} 𝓕_{𝓗^±}[φ](ξ)`. -/
theorem theorem_4_3_multiplication {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (α : ℕ × ℕ) :
    ((planeCliffordFourierSchwartz σ : CliffordSchwartz 2 →L[ℂ] CliffordSchwartz 2) :
        Module.End ℂ (CliffordSchwartz 2)) * planePartialMonomial ℂ₂ α =
      ((σ : ℂ) ^ α.1 * (-σ : ℂ) ^ α.2) • (schwartzE ^ (α.2 + α.1) *
        (schwartzCoordOp 1 ^ α.1 * schwartzCoordOp 0 ^ α.2) *
        ((planeCliffordFourierSchwartz σ : CliffordSchwartz 2 →L[ℂ] CliffordSchwartz 2) :
          Module.End ℂ (CliffordSchwartz 2))) :=
  planeCliffordFourierSchwartz_mul_planePartialMonomial hσ α

/-- **[BDeSS09b, Theorem 4.3]**, p. 55, the proof:
`ξ^α ∂_ξ^β 𝓕_{𝓗^±}[φ] = (±e₁₂)^{β₁+α₁}(∓e₁₂)^{β₂+α₂} 𝓕_{𝓗^±}[∂_{x₁}^{α₂}∂_{x₂}^{α₁}[x₁^{β₂}x₂^{β₁}φ]]`. -/
theorem theorem_4_3_monomials {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (α β : ℕ × ℕ) :
    planeCoordMonomial ℂ₂ α * (planePartialMonomial ℂ₂ β *
        ((planeCliffordFourierSchwartz σ : CliffordSchwartz 2 →L[ℂ] CliffordSchwartz 2) :
          Module.End ℂ (CliffordSchwartz 2))) =
      ((σ : ℂ) ^ α.1 * ((-σ : ℂ) ^ α.2 * ((σ : ℂ) ^ β.1 * (-σ : ℂ) ^ β.2))) •
        (schwartzE ^ (β.2 + β.1 + α.2 + α.1) *
          ((planeCliffordFourierSchwartz σ : CliffordSchwartz 2 →L[ℂ] CliffordSchwartz 2) :
            Module.End ℂ (CliffordSchwartz 2)) *
          (planePartialMonomial ℂ₂ (α.2, α.1) * planeCoordMonomial ℂ₂ (β.2, β.1))) :=
  planeCoordMonomial_mul_planePartialMonomial_mul_planeCliffordFourierSchwartz hσ α β

/-- **[BDeSS09b, (4.18)]**, p. 55: with `|exp(±(ξ ∧ x))| ≤ 2`,
`|ξ^α ∂_ξ^β 𝓕_{𝓗^±}[φ](ξ)| ≤ 4 |(1/2π) ∫ exp(±(ξ ∧ x)) ∂_{x₁}^{α₂}∂_{x₂}^{α₁}[x₁^{β₂}x₂^{β₁}φ] dV(x)|
≤ (16/π) ∫ |∂_{x₁}^{α₂}∂_{x₂}^{α₁}[x₁^{β₂}x₂^{β₁}φ(x)]| dV(x)`. -/
theorem equation_4_18 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (α β : ℕ × ℕ) (φ : CliffordSchwartz 2)
    (y : E2) :
    ‖planeCoordMonomial ℂ₂ α (planePartialMonomial ℂ₂ β (planeCliffordFourierSchwartz σ φ)) y‖ ≤
        4 * ‖(2 * π)⁻¹ • ∫ x, cliffordMulC (planeExp (σ * wedge12 y x))
          (planePartialMonomial ℂ₂ (α.2, α.1) (planeCoordMonomial ℂ₂ (β.2, β.1) φ) x)‖ ∧
      4 * ‖(2 * π)⁻¹ • ∫ x, cliffordMulC (planeExp (σ * wedge12 y x))
          (planePartialMonomial ℂ₂ (α.2, α.1) (planeCoordMonomial ℂ₂ (β.2, β.1) φ) x)‖ ≤
        16 / π * ∫ x, ‖planePartialMonomial ℂ₂ (α.2, α.1) (planeCoordMonomial ℂ₂ (β.2, β.1) φ) x‖ :=
  norm_planeCoordMonomial_planePartialMonomial_planeCliffordFourierSchwartz_le hσ α β φ y

/-- **[BDeSS09b, Theorem 4.3]**, p. 55, the proof, the Leibniz estimate:
`|∂_{x₁}^{α₂}∂_{x₂}^{α₁}[x₁^{β₂}x₂^{β₁}φ(x)]| ≤ C' (1 + |x|²)^{|β|} ∑_{|γ| ≤ |α|} |∂_x^γ φ(x)|`. -/
theorem theorem_4_3_leibniz (α β : ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : CliffordSchwartz 2) (x : E2),
      ‖planePartialMonomial ℂ₂ (α.2, α.1) (planeCoordMonomial ℂ₂ (β.2, β.1) φ) x‖ ≤
        C * ((1 + ‖x‖ ^ 2) ^ (β.2 + β.1) *
          ∑ γ ∈ multiIndexSet (α.2 + α.1), ‖planePartialMonomial ℂ₂ γ φ x‖) :=
  exists_bound_planePartialMonomial_planeCoordMonomial α β

/-- **[BDeSS09b, Theorem 4.3]**, p. 55, the proof: `∫_{ℝ²} (1 + |x|²)^{−2} dV(x) < ∞`. -/
theorem theorem_4_3_weight : Integrable (fun x : E2 => ((1 + ‖x‖ ^ 2) ^ 2)⁻¹) volume :=
  integrable_inv_one_add_norm_sq_sq_plane

/-- **[BDeSS09b, Corollary 4.2]**, p. 55: `φⱼ → φ` in `𝓢` gives `𝓕_{𝓗^±}[φⱼ] → 𝓕_{𝓗^±}[φ]` in `𝓢`. -/
theorem corollary_4_2 (σ : ℝ) {φ : ℕ → CliffordSchwartz 2} {φ₀ : CliffordSchwartz 2}
    (h : Tendsto φ atTop (𝓝 φ₀)) :
    Tendsto (fun j => planeCliffordFourierSchwartz σ (φ j)) atTop
      (𝓝 (planeCliffordFourierSchwartz σ φ₀)) :=
  tendsto_planeCliffordFourierSchwartz σ h

/-- **[BDeSS09b, Remark 4.6]**, p. 55: `𝓕_{𝓗^±}` is a continuous operator on `𝓢(ℝ²)`. -/
theorem remark_4_6 (σ : ℝ) : Continuous (planeCliffordFourierSchwartz σ) :=
  (planeCliffordFourierSchwartz σ).continuous

/-- **[BDeSS09b, Proposition 4.10]**, p. 55: `𝓕_{𝓗^±}[𝓕_{𝓗^±}[φ]] = φ`, `(𝓕_{𝓗^±})² = I` on
`𝓢(ℝ²)`. -/
theorem proposition_4_10 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (φ : CliffordSchwartz 2) :
    planeCliffordFourierSchwartz σ (planeCliffordFourierSchwartz σ φ) = φ :=
  planeCliffordFourierSchwartz_involutive hσ φ

/-- **[BDeSS09b, Theorem 4.4]**, p. 56: `𝓕_{𝓗^±}` is a homeomorphism of the right `ℂ₂`-module
`𝓢(ℝ²)`. -/
theorem theorem_4_4 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ e : CliffordSchwartz 2 ≃L[ℂ] CliffordSchwartz 2,
      (∀ φ, (e φ : E2 → ℂ₂) = planeCliffordFourier σ φ) ∧ e.symm = e ∧
      ∀ (lam : ℂ₂) (φ : CliffordSchwartz 2),
        e (schwartzRightMulOp lam φ) = schwartzRightMulOp lam (e φ) :=
  exists_planeCliffordFourierSchwartzEquiv hσ

/-- **[BDeSS09b, Lemma 4.7]**, p. 56: `⟨φ, ψ⟩ = ⟨𝓕_{𝓗^±}[φ], 𝓕_{𝓗^±}[ψ]⟩`, `⟨f, g⟩ = ∫ f† g dV`. -/
theorem lemma_4_7 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (φ ψ : CliffordSchwartz 2) :
    ∫ y, cliffordCoordMul (cliffordDagger 2 (φ y)) (ψ y) =
      ∫ y, cliffordCoordMul (cliffordDagger 2 (planeCliffordFourier σ φ y))
        (planeCliffordFourier σ ψ y) :=
  integral_dagger_mul_planeCliffordFourier hσ φ ψ

/-- **[BDeSS09b, Lemma 4.7]**, p. 56, the proof:
`⟨φ, ψ⟩ = ∫ (𝓕_{𝓗^±}[𝓕_{𝓗^±}[φ]])† ψ dV = ∫ (𝓕_{𝓗^±}[φ])† 𝓕_{𝓗^±}[ψ] dV`. -/
theorem lemma_4_7_proof {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (φ ψ : CliffordSchwartz 2) :
    ∫ y, cliffordCoordMul (cliffordDagger 2 (φ y)) (ψ y) =
        ∫ y, cliffordCoordMul (cliffordDagger 2 (planeCliffordFourier σ (planeCliffordFourier σ φ) y))
          (ψ y) ∧
      ∫ y, cliffordCoordMul (cliffordDagger 2 (planeCliffordFourier σ (planeCliffordFourier σ φ) y))
          (ψ y) =
        ∫ y, cliffordCoordMul (cliffordDagger 2 (planeCliffordFourier σ φ y))
          (planeCliffordFourier σ ψ y) :=
  integral_dagger_mul_planeCliffordFourier_chain hσ φ ψ

/-- **[BDeSS09b, Lemma 4.8]**, p. 56: `‖φ‖₂ = ‖𝓕_{𝓗^±}[φ]‖₂`, as `∫ |φ|² = ∫ |𝓕_{𝓗^±}[φ]|²`. -/
theorem lemma_4_8 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (φ : CliffordSchwartz 2) :
    ∫ y, ‖φ y‖ ^ 2 = ∫ y, ‖planeCliffordFourier σ φ y‖ ^ 2 :=
  integral_norm_sq_planeCliffordFourier hσ φ

/-- **[BDeSS09b, §4.5.2]**, p. 56: `𝓕_{𝓗^±}` extends uniquely to `L₂(ℝ²)`. -/
theorem section_4_5_2_extension_unique (σ : ℝ)
    {T : ComplexCliffordL2 2 →L[ℂ] ComplexCliffordL2 2}
    (hT : ∀ φ : CliffordSchwartz 2, T (φ.toLp 2) = (planeCliffordFourierSchwartz σ φ).toLp 2) :
    T = planeCliffordFourierL2 σ :=
  eq_planeCliffordFourierL2 σ hT

/-- **[BDeSS09b, §4.5.2]**, p. 56: `𝔽_{𝓗^±}[f]` is the `L₂`-limit of `𝓕_{𝓗^±}[φⱼ]` for every
sequence `φⱼ → f` in `L₂`, independently of the sequence. -/
theorem section_4_5_2_extension_limit (σ : ℝ) {φ : ℕ → CliffordSchwartz 2}
    {f : ComplexCliffordL2 2} (h : Tendsto (fun j => (φ j).toLp 2) atTop (𝓝 f)) :
    Tendsto (fun j => (planeCliffordFourierSchwartz σ (φ j)).toLp 2) atTop
      (𝓝 (planeCliffordFourierL2 σ f)) :=
  tendsto_planeCliffordFourierL2 σ h

/-- **[BDeSS09b, Proposition 4.11 (i)]**, p. 56: `𝔽_{𝓗^±}[fλ + gμ] = 𝔽_{𝓗^±}[f]λ + 𝔽_{𝓗^±}[g]μ`. -/
theorem proposition_4_11_i (σ : ℝ) (lam mu : ℂ₂) (f g : ComplexCliffordL2 2) :
    planeCliffordFourierL2 σ (rightMulL2 lam f + rightMulL2 mu g) =
      rightMulL2 lam (planeCliffordFourierL2 σ f) + rightMulL2 mu (planeCliffordFourierL2 σ g) :=
  planeCliffordFourierL2_rightMul σ lam mu f g

/-- **[BDeSS09b, Proposition 4.11 (ii)]**, p. 56: the restriction of `𝔽_{𝓗^±}` to `𝓢(ℝ²)` is
`𝓕_{𝓗^±}`. -/
theorem proposition_4_11_ii (σ : ℝ) (φ : CliffordSchwartz 2) :
    planeCliffordFourierL2 σ (φ.toLp 2) = (planeCliffordFourierSchwartz σ φ).toLp 2 :=
  planeCliffordFourierL2_toLp σ φ

/-- **[BDeSS09b, Proposition 4.11 (iii)]**, p. 56: `𝔽_{𝓗^±}` is bounded, `‖𝔽_{𝓗^±}[f]‖₂ = ‖f‖₂`. -/
theorem proposition_4_11_iii {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u : ComplexCliffordL2 2) :
    ‖planeCliffordFourierL2 σ u‖ = ‖u‖ :=
  norm_planeCliffordFourierL2 hσ u

/-- **[BDeSS09b, Proposition 4.11 (iv)]**, p. 56: `(𝔽_{𝓗^±})² = I`. -/
theorem proposition_4_11_iv {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (planeCliffordFourierL2 σ).comp (planeCliffordFourierL2 σ) = ContinuousLinearMap.id ℂ _ :=
  planeCliffordFourierL2_comp_self hσ

/-- **[BDeSS09b, Proposition 4.11 (v)]**, p. 56: `(𝔽_{𝓗^±})^* = 𝔽_{𝓗^±} = (𝔽_{𝓗^±})^{−1}`. -/
theorem proposition_4_11_v {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ContinuousLinearMap.adjoint (planeCliffordFourierL2 σ) = planeCliffordFourierL2 σ ∧
      (planeCliffordFourierL2 σ).comp (planeCliffordFourierL2 σ) = ContinuousLinearMap.id ℂ _ :=
  ⟨adjoint_planeCliffordFourierL2 hσ, planeCliffordFourierL2_comp_self hσ⟩

/-- **[BDeSS09b, Proposition 4.11 (v)]**, p. 57, the proof:
`⟨𝔽_{𝓗^±}[f], g⟩ = ⟨𝔽_{𝓗^±}[𝔽_{𝓗^±}[f]], 𝔽_{𝓗^±}[g]⟩ = ⟨f, 𝔽_{𝓗^±}[g]⟩`. -/
theorem proposition_4_11_v_proof {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u v : ComplexCliffordL2 2) :
    inner ℂ (planeCliffordFourierL2 σ u) v =
        inner ℂ (planeCliffordFourierL2 σ (planeCliffordFourierL2 σ u)) (planeCliffordFourierL2 σ v) ∧
      inner ℂ (planeCliffordFourierL2 σ (planeCliffordFourierL2 σ u)) (planeCliffordFourierL2 σ v) =
        inner ℂ u (planeCliffordFourierL2 σ v) :=
  inner_planeCliffordFourierL2_left hσ u v

/-- **[BDeSS09b, Theorem 4.5]**, p. 57: `𝔽_{𝓗^±}` is a unitary operator on `L₂(ℝ²)`. -/
theorem theorem_4_5 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    planeCliffordFourierL2 σ ∈ unitary (ComplexCliffordL2 2 →L[ℂ] ComplexCliffordL2 2) :=
  planeCliffordFourierL2_mem_unitary hσ

/-! ## §4.5.3: connection with the classical Fourier transform and the transform of Ebling and
Scheuermann -/

/-- **[BDeSS09b, §4.5.3]**, p. 57: by Lemma 4.6,
`𝓕_{𝓗^+}[f](ξ) = P^+ (1/2π) ∫ e^{−i(ξ₁x₂ − ξ₂x₁)} f dV + P^− (1/2π) ∫ e^{−i(ξ₂x₁ − ξ₁x₂)} f dV`. -/
theorem section_4_5_3_idem {f : E2 → ℂ₂} (hf : Integrable f) (y : E2) :
    planeCliffordFourier 1 f y =
      cliffordCoordMul idemPlus ((2 * π)⁻¹ • ∫ x, Complex.exp (-(Complex.I * (y 0 * x 1 - y 1 * x 0))) • f x) +
        cliffordCoordMul idemMinus
          ((2 * π)⁻¹ • ∫ x, Complex.exp (-(Complex.I * (y 1 * x 0 - y 0 * x 1))) • f x) :=
  planeCliffordFourier_one_eq_idem_integral hf y

/-- **[BDeSS09b, §4.5.3]**, p. 57: `(1/2π) ∫ e^{−i(ξ₁x₂ − ξ₂x₁)} f dV = 𝓕[f](e₁₂ξ)` and
`(1/2π) ∫ e^{−i(ξ₂x₁ − ξ₁x₂)} f dV = 𝓕[f](−e₁₂ξ)`. -/
theorem section_4_5_3_rotated (f : E2 → ℂ₂) (y : E2) :
    unitaryFourierIntegral f (quarterTurn y) =
        (2 * π)⁻¹ • ∫ x, Complex.exp (-(Complex.I * (y 0 * x 1 - y 1 * x 0))) • f x ∧
      unitaryFourierIntegral f (-quarterTurn y) =
        (2 * π)⁻¹ • ∫ x, Complex.exp (-(Complex.I * (y 1 * x 0 - y 0 * x 1))) • f x :=
  unitaryFourierIntegral_quarterTurn f y

/-- **[BDeSS09b, (4.19)–(4.20)]**, p. 57: `𝓕_{𝓗^+}[f](ξ) = P^+ 𝓕[f](e₁₂ξ) + P^− 𝓕[f](−e₁₂ξ)`,
`𝓕_{𝓗^−}[f](ξ) = P^+ 𝓕[f](−e₁₂ξ) + P^− 𝓕[f](e₁₂ξ)`. -/
theorem equation_4_19_4_20 {f : E2 → ℂ₂} (hf : Integrable f) (y : E2) :
    planeCliffordFourier 1 f y =
        cliffordCoordMul idemPlus (unitaryFourierIntegral f (quarterTurn y)) +
          cliffordCoordMul idemMinus (unitaryFourierIntegral f (-quarterTurn y)) ∧
      planeCliffordFourier (-1) f y =
        cliffordCoordMul idemPlus (unitaryFourierIntegral f (-quarterTurn y)) +
          cliffordCoordMul idemMinus (unitaryFourierIntegral f (quarterTurn y)) :=
  planeCliffordFourier_eq_fourier_pm hf y

/-- **[BDeSS09b, Remark 4.7 (1)]**, p. 58: `ξ ↦ e₁₂ξ` is the anti-clockwise rotation by a right
angle. -/
theorem remark_4_7_i (y : E2) :
    bivector12 * CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp y) =
      CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp (quarterTurn y)) :=
  bivector12_mul_ι y

/-- **[BDeSS09b, Remark 4.7 (2)]**, p. 58: for a radial `f`, `𝓕_{𝓗^±}[f] = 𝓕[f]`. -/
theorem remark_4_7_ii {f : E2 → ℂ₂} (hf : Integrable f) (hr : IsRadial f) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (y : E2) :
    planeCliffordFourier σ f y = unitaryFourierIntegral f y :=
  planeCliffordFourier_of_isRadial hf hr hσ y

/-- **[BDeSS09b, §4.5.3]**, p. 58: the transform of Ebling and Scheuermann,
`𝓕^e[f](ξ) = ∫ exp(−e₁₂(x₁ξ₁ + x₂ξ₂)) f(x) dV(x)`. -/
theorem section_4_5_3_ebling_def (f : E2 → ℂ₂) (y : E2) :
    eblingScheuermannFourier f y = ∫ x, cliffordMulC (planeExp (-⟪x, y⟫)) (f x) :=
  rfl

/-- **[BDeSS09b, §4.5.3]**, p. 58: `𝓕_{𝓗^±}[f](ξ₁, ξ₂) = (1/2π) ∫ exp(±e₁₂(ξ₁x₂ − ξ₂x₁)) f(x) dV(x)`. -/
theorem section_4_5_3_coordinates (σ : ℝ) (f : E2 → ℂ₂) (y : E2) :
    planeCliffordFourier σ f y =
      (2 * π)⁻¹ • ∫ x, cliffordMulC (planeExp (σ * (y 0 * x 1 - y 1 * x 0))) (f x) :=
  planeCliffordFourier_apply_coord σ f y

/-- **[BDeSS09b, §4.5.3]**, p. 58: `𝓕^e[f](ξ) = 2π 𝓕_{𝓗^±}[f](∓ξ₂, ±ξ₁) = 2π 𝓕_{𝓗^±}[f](±e₁₂ξ)`. -/
theorem section_4_5_3_ebling {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f : E2 → ℂ₂) (y : E2) :
    eblingScheuermannFourier f y = (2 * π) • planeCliffordFourier σ f !₂[-(σ * y 1), σ * y 0] ∧
      eblingScheuermannFourier f y = (2 * π) • planeCliffordFourier σ f (σ • quarterTurn y) :=
  eblingScheuermannFourier_eq_coord hσ f y

/-! ## §4.5.4: example, the box function -/

/-- **[BDeSS09b, §4.5.4]**, p. 58: the classical Fourier transform of the box function
`f = A 1_{[a,b]×[c,d]}`, `𝓕[f](ξ) = −(A/2π)(1/ξ₁ξ₂)(e^{−ibξ₁} − e^{−iaξ₁})(e^{−idξ₂} − e^{−icξ₂})`. -/
theorem section_4_5_4_fourier {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (A : ℂ₂) {y : E2}
    (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    unitaryFourierIntegral (fun x => planeBox a b c d x • A) y =
      (-(((2 * π)⁻¹ * (y 0 * y 1)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * (b * y 0))) - Complex.exp (-(Complex.I * (a * y 0)))) *
        (Complex.exp (-(Complex.I * (d * y 1))) - Complex.exp (-(Complex.I * (c * y 1))))) • A :=
  unitaryFourierIntegral_planeBox_smul hab hcd A hy0 hy1

/-- **[BDeSS09b, (4.21)]**, p. 58: `𝓕_{𝓗^+}[f](ξ) = P^+ (A/2π)(1/ξ₁ξ₂)(e^{ibξ₂} − e^{iaξ₂})(e^{−idξ₁} −
e^{−icξ₁}) + P^− (A/2π)(1/ξ₁ξ₂)(e^{−ibξ₂} − e^{−iaξ₂})(e^{idξ₁} − e^{icξ₁})`. -/
theorem equation_4_21 {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (A : ℂ₂) {y : E2}
    (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    planeCliffordFourier 1 (fun x => planeBox a b c d x • A) y =
      ((((2 * π)⁻¹ * (y 0 * y 1)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (b * y 1)) - Complex.exp (Complex.I * (a * y 1))) *
          (Complex.exp (-(Complex.I * (d * y 0))) - Complex.exp (-(Complex.I * (c * y 0))))) •
        cliffordCoordMul idemPlus A +
      ((((2 * π)⁻¹ * (y 0 * y 1)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (-(Complex.I * (b * y 1))) - Complex.exp (-(Complex.I * (a * y 1)))) *
          (Complex.exp (Complex.I * (d * y 0)) - Complex.exp (Complex.I * (c * y 0)))) •
        cliffordCoordMul idemMinus A :=
  planeCliffordFourier_planeBox_plus hab hcd A hy0 hy1

/-- **[BDeSS09b, §4.5.4]**, p. 58: `P^+ exp(ibξ₂) = P^+ ∑ iᵏ/k! (bξ₂)ᵏ = P^+ exp(−e₁₂bξ₂)`. -/
theorem section_4_5_4_idem (β : ℝ) (v : ℂ₂) :
    cliffordCoordMul idemPlus (Complex.exp (Complex.I * β) • v) =
      cliffordCoordMul idemPlus (cliffordMulC (planeExp (-β)) v) :=
  idemPlus_cexp_I β v

/-- **[BDeSS09b, §4.5.4]**, p. 58: the simplification of (4.21),
`P^+ (e^{iβ} − e^{iα})(e^{−iδ} − e^{−iγ}) = P^+ (exp(−e₁₂β) − exp(−e₁₂α))(exp(e₁₂δ) − exp(e₁₂γ))` and
`P^− (e^{−iβ} − e^{−iα})(e^{iδ} − e^{iγ}) = P^− (exp(−e₁₂β) − exp(−e₁₂α))(exp(e₁₂δ) − exp(e₁₂γ))`. -/
theorem section_4_5_4_simplification (α β γ δ : ℝ) (A : ℂ₂) :
    ((Complex.exp (Complex.I * β) - Complex.exp (Complex.I * α)) *
        (Complex.exp (-(Complex.I * δ)) - Complex.exp (-(Complex.I * γ)))) •
        cliffordCoordMul idemPlus A =
      cliffordCoordMul idemPlus
        (cliffordMulC ((planeExp (-β) - planeExp (-α)) * (planeExp δ - planeExp γ)) A) ∧
    ((Complex.exp (-(Complex.I * β)) - Complex.exp (-(Complex.I * α))) *
        (Complex.exp (Complex.I * δ) - Complex.exp (Complex.I * γ))) •
        cliffordCoordMul idemMinus A =
      cliffordCoordMul idemMinus
        (cliffordMulC ((planeExp (-β) - planeExp (-α)) * (planeExp δ - planeExp γ)) A) :=
  ⟨idemPlus_cexp_prod α β γ δ A, idemMinus_cexp_prod α β γ δ A⟩

/-- **[BDeSS09b, §4.5.4]**, pp. 58–59: the Clifford–Fourier transform pair of the box function,
`𝓕_{𝓗^±}[f](ξ) = (A/2π)(1/ξ₁ξ₂)(exp(∓e₁₂bξ₂) − exp(∓e₁₂aξ₂))(exp(±e₁₂dξ₁) − exp(±e₁₂cξ₁))`. -/
theorem section_4_5_4_box {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (A : ℂ₂) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {y : E2} (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    planeCliffordFourier σ (fun x => planeBox a b c d x • A) y =
      (((2 * π)⁻¹ * (y 0 * y 1)⁻¹ : ℝ) : ℂ) •
        cliffordMulC ((planeExp (-(σ * b * y 1)) - planeExp (-(σ * a * y 1))) *
          (planeExp (σ * d * y 0) - planeExp (σ * c * y 0))) A :=
  planeCliffordFourier_planeBox hab hcd A hσ hy0 hy1

end PartD

section PartE

/-! ## §5.2.1: the classical Hermite transform -/

/-! ### A) The one-dimensional Hermite transform (pp. 61–63) -/

/-- **[BDeSS09b, §5.2.1]**, p. 61: the Gaussian window `Ṽ^σ(x) = (√π σ)^{−1/2} exp(−x²/(2σ²))`. -/
theorem section_5_2_1_window (σ x : ℝ) :
    hermiteWindow σ x = (√(√π * σ))⁻¹ * Real.exp (-(x ^ 2) / (2 * σ ^ 2)) :=
  rfl

/-- **[BDeSS09b, (5.1)]**, p. 61: `f(x) = (W̃^σ(x))⁻¹ ∑_{k=−∞}^{+∞} f(x) Ṽ^σ(x − kT)`. -/
theorem equation_5_1 (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ) (x : ℝ) :
    L x = (hermiteWeight σ T x)⁻¹ * ∑' k : ℤ, L x * hermiteWindow σ (x - k * T) :=
  eq_hermiteWeight_inv_mul_tsum hσ hT L x

/-- **[BDeSS09b, §5.2.1]**, p. 62: the weight function `W̃^σ(x) = ∑_{k=−∞}^{+∞} Ṽ^σ(x − kT)` (the series
converges) "is positive for all `x`". -/
theorem section_5_2_1_weight (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (x : ℝ) :
    hermiteWeight σ T x = ∑' k : ℤ, hermiteWindow σ (x - k * T) ∧
      Summable (fun k : ℤ => hermiteWindow σ (x - k * T)) ∧ 0 < hermiteWeight σ T x :=
  ⟨rfl, summable_hermiteWindow_sub hσ hT x, hermiteWeight_pos hσ hT x⟩

/-- **[BDeSS09b, §5.2.1]**, p. 62: the polynomials `G_n^σ(x) = (2ⁿ n!)^{−1/2} Hₙ(x/σ)` are orthonormal with
respect to `(Ṽ^σ(x))²`: `∫ (Ṽ^σ(x))² G_{n'}^σ(x) G_n^σ(x) dx = δ_{n',n}`. -/
theorem section_5_2_1_orthonormal (σ : ℝ) (hσ : 0 < σ) (n' n : ℕ) :
    (∀ x, hermiteTransformPoly σ n x = (√(2 ^ n * (n.factorial : ℝ)))⁻¹ * physHermite n (x / σ)) ∧
      ∫ x, hermiteWindow σ x ^ 2 * hermiteTransformPoly σ n' x * hermiteTransformPoly σ n x =
        if n' = n then 1 else 0 :=
  ⟨fun _ => rfl, integral_hermiteWindow_sq_mul_hermiteTransformPoly hσ n' n⟩

/-- **[BDeSS09b, §5.2.1]**, p. 62: "these uniquely determined polynomials": polynomials of degree `n` with
positive leading coefficient, orthonormal for `(Ṽ^σ)²`, are the `G_n^σ`. -/
theorem section_5_2_1_unique (σ : ℝ) (hσ : 0 < σ) (p : ℕ → Polynomial ℝ)
    (hp : ∀ n, (p n).natDegree = n) (hpl : ∀ n, 0 < (p n).leadingCoeff)
    (hpo : ∀ m n, ∫ x, hermiteWindow σ x ^ 2 * (p m).eval x * (p n).eval x = if m = n then 1 else 0)
    (n : ℕ) (x : ℝ) : (p n).eval x = hermiteTransformPoly σ n x :=
  eval_eq_hermiteTransformPoly_of_orthonormal hσ hp hpl hpo n x

/-- **[BDeSS09b, (5.2)]**, p. 62: `Ṽ^σ(x − kT) f(x) = ∑_{n=0}^∞ c_n^σ(kT) K_n^σ(x − kT)`, read in `L²(ℝ)` for
`Ṽ^σ(· − kT) f ∈ L²(ℝ)` ("under very general conditions"). -/
theorem equation_5_2 (σ T : ℝ) (hσ : 0 < σ) (L : ℝ → ℝ) (k : ℤ)
    (hL : MemLp (fun x => hermiteWindow σ (x - k * T) * L x) 2 volume) :
    HasSum (fun n => hermiteCoefficient σ L n (k * T) • hermiteTransformLp σ n (k * T)) (hL.toLp _) :=
  hasSum_hermiteCoefficient_smul_hermiteTransformLp hσ hL

/-- **[BDeSS09b, §5.2.1]**, p. 62: the functions `K_n^σ = Ṽ^σ G_n^σ`, translated by `a`, are orthonormal (an
orthonormal basis of `L²(ℝ)`). -/
theorem section_5_2_1_basis (σ : ℝ) (hσ : 0 < σ) (a : ℝ) :
    ⇑(hermiteTransformBasis hσ a) = fun n => hermiteTransformLp σ n a :=
  coe_hermiteTransformBasis hσ a

/-- **[BDeSS09b, (5.3)]**, p. 62: the Hermite coefficient `c_n^σ(kT) = ∫ f(x) G_n^σ(x − kT) (Ṽ^σ(x − kT))² dx`
is the coefficient of (5.2). -/
theorem equation_5_3 (σ T : ℝ) (L : ℝ → ℝ) (n : ℕ) (k : ℤ)
    (hL : MemLp (fun x => hermiteWindow σ (x - k * T) * L x) 2 volume) :
    hermiteCoefficient σ L n (k * T) = inner ℝ (hermiteTransformLp σ n (k * T)) (hL.toLp _) :=
  hermiteCoefficient_eq_inner σ n hL

/-- **[BDeSS09b, §5.2.1]**, p. 62, the generalization of Parseval's theorem:
`∫ (f(x))² (Ṽ^σ(x − kT))² dx = ∑_{n=0}^∞ (c_n^σ(kT))²`. -/
theorem section_5_2_1_parseval (σ T : ℝ) (hσ : 0 < σ) (L : ℝ → ℝ) (k : ℤ)
    (hL : MemLp (fun x => hermiteWindow σ (x - k * T) * L x) 2 volume) :
    HasSum (fun n => hermiteCoefficient σ L n (k * T) ^ 2) (∫ x, L x ^ 2 * hermiteWindow σ (x - k * T) ^ 2) :=
  hasSum_hermiteCoefficient_sq hσ hL

/-- **[BDeSS09b, §5.2.1]**, p. 62: (5.3) is the convolution of `f` with the Hermite filter `D_n^σ`,
followed by a downsampling by `T`. -/
theorem section_5_2_1_convolution (σ T : ℝ) (L : ℝ → ℝ) (n : ℕ) (k : ℤ) :
    hermiteCoefficient σ L n (k * T) =
      convolution L (hermiteFilter σ n) (ContinuousLinearMap.mul ℝ ℝ) volume (k * T) :=
  hermiteCoefficient_eq_convolution σ L n (k * T)

/-- **[BDeSS09b, §5.2.1]**, p. 62: the Hermite filters `D_n^σ(x) = G_n^σ(−x) (Ṽ^σ(−x))²
= (−1)ⁿ/√(2ⁿ n!) · 1/(σ√π) · Hₙ(x/σ) exp(−x²/σ²)`. -/
theorem section_5_2_1_filter (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    hermiteFilter σ n x = hermiteTransformPoly σ n (-x) * hermiteWindow σ (-x) ^ 2 ∧
      hermiteFilter σ n x = (-1) ^ n / √(2 ^ n * (n.factorial : ℝ)) * (1 / (σ * √π)) *
        physHermite n (x / σ) * Real.exp (-x ^ 2 / σ ^ 2) :=
  ⟨rfl, hermiteFilter_eq hσ n x⟩

/-- **[BDeSS09b, §5.2.1]**, p. 62: the Hermite filters are Gaussian derivatives,
`D_n^σ(x) = σⁿ/√(2ⁿ n!) dⁿ/dxⁿ [1/(σ√π) exp(−x²/σ²)]`. -/
theorem section_5_2_1_filter_derivative (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (x : ℝ) :
    hermiteFilter σ n x = σ ^ n / √(2 ^ n * (n.factorial : ℝ)) *
      iteratedDeriv n (fun y => 1 / (σ * √π) * Real.exp (-y ^ 2 / σ ^ 2)) x :=
  hermiteFilter_eq_iteratedDeriv hσ n x

/-- **[BDeSS09b, §5.2.1]**, p. 62: the Fourier transform of the Hermite filter is a Gaussian modulated by a
monomial of degree `n`, `F[D_n^σ](ξ) = σⁿ/√(2ⁿ n!) · 1/√(2π) · (iξ)ⁿ exp(−σ²ξ²/4)`. -/
theorem section_5_2_1_filter_fourier {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (ξ : ℝ) :
    unitaryFourierIntegral (fun x => (hermiteFilter σ n x : ℂ)) ξ =
      ((σ ^ n / √(2 ^ n * (n.factorial : ℝ)) : ℝ) : ℂ) * (Complex.I * ξ) ^ n *
        (((√(2 * π))⁻¹ * Real.exp (-(σ ^ 2 * ξ ^ 2) / 4) : ℝ) : ℂ) :=
  unitaryFourierIntegral_hermiteFilter hσ n ξ

/-- **[BDeSS09b, §5.2.1]**, p. 63: the pattern functions `Q_n^σ(x) = K_n^σ(x)/W̃^σ(x)`. -/
theorem section_5_2_1_pattern_function (σ T : ℝ) (n : ℕ) (x : ℝ) :
    hermitePattern σ T n x = hermiteTransformFunction σ n x / hermiteWeight σ T x ∧
      hermiteTransformFunction σ n x = hermiteWindow σ x * hermiteTransformPoly σ n x :=
  ⟨rfl, rfl⟩

/-- **[BDeSS09b, §5.2.1]**, p. 63, combining (5.1) and (5.2): the expansion of the complete signal into the
pattern functions, `f(x) = ∑_{n=0}^∞ ∑_{k=−∞}^{+∞} c_n^σ(kT) Q_n^σ(x − kT)`, in the survey's order, in `L²(ℝ)`
for `f ∈ L²(ℝ)` with `∑_k ‖Ṽ^σ(· − kT) f‖_{L²} < ∞`. -/
theorem section_5_2_1_pattern (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ)
    (hL : MemLp L 2 volume) (hs : Summable fun k : ℤ => √(∫ x, (hermiteWindow σ (x - k * T) * L x) ^ 2)) :
    HasSum (fun n => ∑' k : ℤ,
        hermiteCoefficient σ L n (k * T) • (memLp_hermitePattern_sub hσ hT n (k * T)).toLp _)
      (hL.toLp L) :=
  hasSum_tsum_hermiteCoefficient_smul_hermitePattern hσ hT hL hs

/-- **[BDeSS09b, §5.2.1]**, p. 63: the pattern-function expansion for every `f ∈ L²(ℝ)`, in the order in which
it comes from (5.1) and (5.2): within the window `k`,
`Ṽ^σ(x − kT) f(x)/W̃^σ(x) = ∑ₙ c_n^σ(kT) Q_n^σ(x − kT)` … -/
theorem section_5_2_1_pattern_window (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ)
    (hL : MemLp L 2 volume) (k : ℤ) :
    HasSum (fun n => hermiteCoefficient σ L n (k * T) • (memLp_hermitePattern_sub hσ hT n (k * T)).toLp _)
      ((memLp_div_hermiteWeight hσ hT (memLp_hermiteWindow_sub_mul σ hL (k * T))).toLp _) :=
  hasSum_hermiteCoefficient_smul_hermitePattern hσ hT hL k

/-- **[BDeSS09b, §5.2.1]**, p. 63: … and the windows reassemble `f`: `∑_k Ṽ^σ(x − kT) f(x)/W̃^σ(x) = f(x)` in
`L²(ℝ)`. -/
theorem section_5_2_1_pattern_windows (σ T : ℝ) (hσ : 0 < σ) (hT : 0 < T) (L : ℝ → ℝ)
    (hL : MemLp L 2 volume) :
    HasSum (fun k : ℤ => (memLp_div_hermiteWeight hσ hT (memLp_hermiteWindow_sub_mul σ hL (k * T))).toLp _)
      (hL.toLp L) :=
  hasSum_hermiteWindow_mul_div_hermiteWeight hσ hT hL

/-- **[BDeSS09b, Remark 5.1]**, p. 63: the reconstruction functions `K_n^σ` are Hermite functions,
`K_n^σ(x) = (√π σ)^{−1/2} (2ⁿ n!)^{−1/2} hₙ(x/σ)` (the analysis functions `D_n^σ` being the derivatives of
Gaussians, `section_5_2_1_filter_derivative`). -/
theorem remark_5_1_hermite_functions (σ : ℝ) (n : ℕ) (x : ℝ) :
    hermiteTransformFunction σ n x =
      (√(√π * σ))⁻¹ * (√(2 ^ n * (n.factorial : ℝ)))⁻¹ * hermiteFunction n (x / σ) :=
  ClassicalAnalysis.hermiteTransformFunction_eq σ n x

/-- **[BDeSS09b, Remark 5.1]**, p. 63: the Hermite functions "maximize the uncertainty principle", read as the
value `(2k + 1)/2` of their uncertainty product, the minimum `1/2` of (5.13) attained by `h₀` only. -/
theorem remark_5_1_uncertainty (k : ℕ) :
    √(spreadSq (fun x => (hermiteFunction k x : ℂ)) 1 0) *
        √(spreadSq (unitaryFourierIntegral fun x => (hermiteFunction k x : ℂ)) 1 0) = (2 * k + 1) / 2 ∧
      ((2 * k + 1) / 2 = (1 / 2 : ℝ) ↔ k = 0) :=
  sqrt_spreadSq_hermiteFunction k

/-- **[BDeSS09b, Remark 5.1]**, p. 63: as for the Gaussian, the Fourier transform of a Hermite function has the
functional form of the function itself, `F[hₖ] = (−i)ᵏ hₖ`. -/
theorem remark_5_1_fourier (k : ℕ) (ξ : ℝ) :
    unitaryFourierIntegral (fun x => (hermiteFunction k x : ℂ)) ξ = (-Complex.I) ^ k * (hermiteFunction k ξ : ℂ) :=
  unitaryFourierIntegral_hermiteFunction k ξ

/-! ### B) The multidimensional Hermite transform (pp. 63–65) -/

/-- **[BDeSS09b, §5.2.1]**, p. 63: the window `Ṽ^σ(x) = (1/√(√π σ))ᵐ exp(−(x₁² + ⋯ + xₘ²)/(2σ²))` is
separable, `Ṽ^σ(x) = Ṽ^σ(x₁) ⋯ Ṽ^σ(xₘ)`. -/
theorem section_5_2_1_window_multi {m : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    hermiteWindowMulti σ x = (1 / √(√π * σ)) ^ m * Real.exp (-(∑ j, x j ^ 2) / (2 * σ ^ 2)) ∧
      hermiteWindowMulti σ x = ∏ j, hermiteWindow σ (x j) :=
  ⟨rfl, hermiteWindowMulti_eq_prod σ x⟩

/-- **[BDeSS09b, §5.2.1]**, p. 63: `G_{i₁−i₂,…,iₘ}^σ(x) = (2^{i₁}(i₁ − i₂)! ⋯ iₘ!)^{−1/2}
H_{i₁−i₂}(x₁/σ) ⋯ H_{iₘ}(xₘ/σ) = G_{i₁−i₂}^σ(x₁) ⋯ G_{iₘ}^σ(xₘ)`, the nested indices as the multi-index
`α = (i₁ − i₂, …, iₘ)`, `|α| = i₁`. -/
theorem section_5_2_1_poly_multi {m : ℕ} (σ : ℝ) (α : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    hermiteTransformPolyMulti σ α x =
      1 / √(2 ^ (∑ j, α j) * ∏ j, ((α j).factorial : ℝ)) * ∏ j, physHermite (α j) (x j / σ) ∧
    hermiteTransformPolyMulti σ α x = ∏ j, hermiteTransformPoly σ (α j) (x j) :=
  ⟨rfl, hermiteTransformPolyMulti_eq_prod σ α x⟩

/-- **[BDeSS09b, §5.2.1]**, p. 64: the `G_α^σ` are orthonormal with respect to `(Ṽ^σ(x))²`,
`δ_{i₁,ℓ₁} ⋯ δ_{iₘ,ℓₘ} = ∫ (Ṽ^σ(x))² G_α^σ(x) G_β^σ(x) dV(x)`. -/
theorem section_5_2_1_orthonormal_multi {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (α β : Fin m → ℕ) :
    ∫ x, hermiteWindowMulti σ x ^ 2 * hermiteTransformPolyMulti σ α x * hermiteTransformPolyMulti σ β x =
      if α = β then 1 else 0 :=
  integral_hermiteWindowMulti_sq_mul_hermiteTransformPolyMulti hσ α β

/-- **[BDeSS09b, §5.2.1]**, p. 64: the decomposition `f(x) = ∑_α ∑_{p ∈ P} c_α^σ(p) Q_α^σ(x − p)` over the
square grid `P = Tℤᵐ`, in the survey's order, in `L²(ℝᵐ)` for `f ∈ L²(ℝᵐ)` with
`∑_{p ∈ P} ‖Ṽ^σ(· − p) f‖_{L²} < ∞`. -/
theorem section_5_2_1_decomposition_multi {m : ℕ} {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume)
    (hs : Summable fun k : Fin m → ℤ => √(∫ x, (hermiteWindowMulti σ (x - hermiteGridPoint T k) * L x) ^ 2)) :
    HasSum (fun α => ∑' k : Fin m → ℤ, hermiteCoefficientMulti σ L α (hermiteGridPoint T k) •
        (memLp_hermitePatternMulti_sub hσ hT α (hermiteGridPoint T k)).toLp _) (hL.toLp L) :=
  hasSum_tsum_hermiteCoefficientMulti_smul_hermitePatternMulti hσ hT hL hs

/-- **[BDeSS09b, §5.2.1]**, p. 64: the decomposition for every `f ∈ L²(ℝᵐ)`, the grid sum outside: in the window
`p`, `Ṽ^σ(x − p) f(x)/W̃^σ(x) = ∑_α c_α^σ(p) Q_α^σ(x − p)`, and these pieces sum to `f`. -/
theorem section_5_2_1_decomposition_multi_l2 {m : ℕ} {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) :
    (∀ k : Fin m → ℤ, HasSum (fun α => hermiteCoefficientMulti σ L α (hermiteGridPoint T k) •
        (memLp_hermitePatternMulti_sub hσ hT α (hermiteGridPoint T k)).toLp _)
      ((memLp_div_hermiteWeightMulti hσ hT
        (memLp_hermiteWindowMulti_sub_mul σ hL (hermiteGridPoint T k))).toLp _)) ∧
    HasSum (fun k : Fin m → ℤ => (memLp_div_hermiteWeightMulti hσ hT
        (memLp_hermiteWindowMulti_sub_mul σ hL (hermiteGridPoint T k))).toLp _) (hL.toLp L) :=
  ⟨hasSum_hermiteCoefficientMulti_smul_hermitePatternMulti hσ hT hL,
    hasSum_hermiteWindowMulti_mul_div_hermiteWeightMulti hσ hT hL⟩

/-- **[BDeSS09b, §5.2.1]**, p. 64: the pattern functions
`Q_α^σ(x) = Ṽ^σ(x) G_α^σ(x)/W̃^σ(x) = Q_{i₁−i₂}^σ(x₁) ⋯ Q_{iₘ}^σ(xₘ)`. -/
theorem section_5_2_1_pattern_multi {m : ℕ} {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (α : Fin m → ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    hermitePatternMulti σ T α x =
        hermiteWindowMulti σ x * hermiteTransformPolyMulti σ α x / hermiteWeightMulti σ T x ∧
      hermitePatternMulti σ T α x = ∏ j, hermitePattern σ T (α j) (x j) :=
  ⟨rfl, hermitePatternMulti_eq_prod hσ hT α x⟩

/-- **[BDeSS09b, §5.2.1]**, p. 64: the positive weight function `W̃^σ(x) = ∑_{p ∈ P} Ṽ^σ(x − p)`. -/
theorem section_5_2_1_weight_multi {m : ℕ} {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (x : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun k : Fin m → ℤ => hermiteWindowMulti σ (x - hermiteGridPoint T k)) (hermiteWeightMulti σ T x) ∧
      0 < hermiteWeightMulti σ T x :=
  ⟨hasSum_hermiteWeightMulti hσ hT x, hermiteWeightMulti_pos hσ hT x⟩

/-- **[BDeSS09b, §5.2.1]**, p. 64: the Hermite coefficients are obtained by convolving `f` with the filter
functions, `c_α^σ(t) = (f ∗ D_α^σ)(t)`. -/
theorem section_5_2_1_convolution_multi {m : ℕ} (σ : ℝ) (L : EuclideanSpace ℝ (Fin m) → ℝ) (α : Fin m → ℕ)
    (t : EuclideanSpace ℝ (Fin m)) :
    hermiteCoefficientMulti σ L α t = convolution L (hermiteFilterMulti σ α) (ContinuousLinearMap.mul ℝ ℝ) volume t :=
  hermiteCoefficientMulti_eq_convolution σ L α t

/-- **[BDeSS09b, §5.2.1]**, p. 64: the filter functions `D_α^σ(x) = (Ṽ^σ(−x))² G_α^σ(−x)
= (−1)^{i₁}/√(2^{i₁}(i₁ − i₂)! ⋯ iₘ!) (1/(√π σ))ᵐ H_{i₁−i₂}(x₁/σ) ⋯ H_{iₘ}(xₘ/σ) exp(−(x₁² + ⋯ + xₘ²)/σ²)
= D_{i₁−i₂}^σ(x₁) ⋯ D_{iₘ}^σ(xₘ)`. -/
theorem section_5_2_1_filter_multi {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterMulti σ α x =
        (-1) ^ (∑ j, α j) / √(2 ^ (∑ j, α j) * ∏ j, ((α j).factorial : ℝ)) *
          (1 / (√π * σ)) ^ m * (∏ j, physHermite (α j) (x j / σ)) * Real.exp (-(∑ j, x j ^ 2) / σ ^ 2) ∧
      hermiteFilterMulti σ α x = ∏ j, hermiteFilter σ (α j) (x j) :=
  ⟨hermiteFilterMulti_eq hσ α x, hermiteFilterMulti_eq_prod σ α x⟩

/-- **[BDeSS09b, §5.2.1]**, p. 64: the filter functions are derivatives of a Gaussian,
`D_α^σ(x) = σ^{i₁}/√(2^{i₁}(i₁ − i₂)! ⋯ iₘ!) (1/(√π σ))ᵐ ∂^α exp(−(x₁² + ⋯ + xₘ²)/σ²)`. -/
theorem section_5_2_1_filter_derivative_multi {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterMulti σ α x =
      σ ^ (∑ j, α j) / √(2 ^ (∑ j, α j) * ∏ j, ((α j).factorial : ℝ)) * (1 / (√π * σ)) ^ m *
        euclideanPartialMulti α (fun y => Real.exp (-(∑ j, y j ^ 2) / σ ^ 2)) x :=
  hermiteFilterMulti_eq_euclideanPartialMulti hσ α x

/-- **[BDeSS09b, §5.2.1]**, p. 64, the operator of the generating functions: `∑ⱼ uⱼ ∂/∂(xⱼ/σ)` is `σ` times the
derivative `∑ⱼ uⱼ ∂/∂xⱼ` along `u`, on functions differentiable at `x`. -/
theorem section_5_2_1_directional {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hf : DifferentiableAt ℝ f x) (u : EuclideanSpace ℝ (Fin m)) :
    lineDeriv ℝ f x u = ∑ j, u j * euclideanPartial j f x :=
  lineDeriv_eq_sum_mul_euclideanPartial hf u

/-- **[BDeSS09b, §5.2.1]**, p. 64, the first two lines of the display defining `F̃_{i₁}^σ`:
`F̃_{i₁}^σ(u; x) = (1/i₁!)(u₁ ∂/∂(x₁/σ) + ⋯ + uₘ ∂/∂(xₘ/σ))^{i₁} (Ṽ^σ(x))²
= (1/(√π σ))ᵐ ∑_{|k| = i₁} u^k/k! ∂^k/∂(x/σ)^k exp(−(x₁² + ⋯ + xₘ²)/σ²)`. -/
theorem section_5_2_1_generating_term {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (i : ℕ) (u x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterGeneratingTerm σ i u x = (1 / (√π * σ)) ^ m *
      ∑ k ∈ Finset.Nat.antidiagonalTuple m i, euclideanMonomial k u / (∏ j, ((k j).factorial : ℝ)) *
        (σ ^ i * euclideanPartialMulti k (fun y => Real.exp (-(∑ j, y j ^ 2) / σ ^ 2)) x) :=
  hermiteFilterGeneratingTerm_eq_euclideanPartialMulti hσ i u x

/-- **[BDeSS09b, §5.2.1]**, p. 64, the last line of that display:
`F̃_{i₁}^σ(u; x) = 2^{i₁/2} ∑_{|α| = i₁} (α!)^{−1/2} u^α D_α^σ(x)`. -/
theorem section_5_2_1_generating_term_filter {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (i : ℕ)
    (u x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterGeneratingTerm σ i u x = 2 ^ ((i : ℝ) / 2) *
      ∑ α ∈ Finset.Nat.antidiagonalTuple m i,
        euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) * hermiteFilterMulti σ α x :=
  hermiteFilterGeneratingTerm_eq hσ i u x

/-- **[BDeSS09b, §5.2.1]**, p. 65: `D_α^σ(x) = 2^{−i₁/2} (α!)^{−1/2} ∂^α/∂u^α [F̃_{i₁}^σ(u; x)]`, `|α| = i₁`,
at every `u`. -/
theorem section_5_2_1_filter_from_generating_term {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℕ)
    (x u : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterMulti σ α x = 1 / 2 ^ (((∑ j, α j : ℕ) : ℝ) / 2) * (1 / √(∏ j, ((α j).factorial : ℝ))) *
      euclideanPartialMulti α (fun v => hermiteFilterGeneratingTerm σ (∑ j, α j) v x) u :=
  hermiteFilterMulti_eq_euclideanPartialMulti_hermiteFilterGeneratingTerm hσ α x u

/-- **[BDeSS09b, §5.2.1]**, p. 65: the function
`F̃^σ(u; x) = ∑_{i₁} 2^{−i₁/2} (1/i₁!)(∑ⱼ uⱼ ∂/∂(xⱼ/σ))^{i₁} (Ṽ^σ(x))² = ∑_α (α!)^{−1/2} u^α D_α^σ(x)`; both
series sum to `F̃^σ(u; x) = (Ṽ^σ(x + σu/√2))²`. -/
theorem section_5_2_1_generating {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (u x : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun i : ℕ => 1 / 2 ^ ((i : ℝ) / 2) * hermiteFilterGeneratingTerm σ i u x)
        (hermiteFilterGenerating σ u x) ∧
      HasSum (fun α => euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) * hermiteFilterMulti σ α x)
        (hermiteFilterGenerating σ u x) :=
  ⟨hasSum_hermiteFilterGeneratingTerm hσ u x, hasSum_hermiteFilterGenerating hσ u x⟩

/-- **[BDeSS09b, §5.2.1]**, p. 65: `F̃^σ` generates the filter functions,
`D_α^σ(x) = (α!)^{−1/2} (∂^α/∂u^α [F̃^σ(u; x)])_{u=0}`. -/
theorem section_5_2_1_filter_from_generating {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterMulti σ α x =
      1 / √(∏ j, ((α j).factorial : ℝ)) * euclideanPartialMulti α (fun u => hermiteFilterGenerating σ u x) 0 :=
  hermiteFilterMulti_eq_euclideanPartialMulti_hermiteFilterGenerating hσ α x

/-- **[BDeSS09b, §5.2.1]**, p. 65: for `f ∈ L²(ℝᵐ)`, `c_α^σ(t) = (f ∗ D_α^σ)(t)
= (α!)^{−1/2} (∂^α/∂u^α [(f ∗ F̃^σ(u; ·))(t)])_{u=0}`, `c^σ(u; t) = (f ∗ F̃^σ(u; ·))(t)`. -/
theorem section_5_2_1_coefficient_from_generating {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) (α : Fin m → ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    hermiteCoefficientMulti σ L α t = 1 / √(∏ j, ((α j).factorial : ℝ)) *
      euclideanPartialMulti α (fun u => hermiteCoefficientGenerating σ L u t) 0 :=
  hermiteCoefficientMulti_eq_euclideanPartialMulti_hermiteCoefficientGenerating hσ hL α t

/-- **[BDeSS09b, §5.2.1]**, p. 65, the generating function of the Hermite coefficients, first line: for
`f ∈ L²(ℝᵐ)`, `c̃^σ(u; t) = ∑_α (1/α!) u^α (∂^α/∂u^α [c^σ(u; t)])_{u=0}` sums to `c^σ(u; t)`. -/
theorem section_5_2_1_coefficient_generating {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) (u t : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun α => euclideanMonomial α u / (∏ j, ((α j).factorial : ℝ)) *
        euclideanPartialMulti α (fun v => hermiteCoefficientGenerating σ L v t) 0)
      (hermiteCoefficientGenerating σ L u t) :=
  hasSum_euclideanPartialMulti_hermiteCoefficientGenerating hσ hL u t

/-- **[BDeSS09b, §5.2.1]**, p. 65, the generating function of the Hermite coefficients, second line: for
`f ∈ L²(ℝᵐ)`, `c̃^σ(u; t) = ∑_α (α!)^{−1/2} u^α c_α^σ(t)`, summing to `c^σ(u; t)`. -/
theorem section_5_2_1_coefficient_generating_coefficients {m : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) (u t : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun α => euclideanMonomial α u / √(∏ j, ((α j).factorial : ℝ)) * hermiteCoefficientMulti σ L α t)
      (hermiteCoefficientGenerating σ L u t) :=
  hasSum_hermiteCoefficientGenerating hσ hL u t

/-! ## §5.2.2: the classical filters in generalized Clifford–Hermite polynomials (pp. 65–66) -/

/-- **[BDeSS09b, §5.2.2]**, p. 65: `F_k(u; x) = (1/k!)⟨u, ∂ₓ⟩ᵏ [V(x)]`, `V(x) = exp(−|x|²/2)`. -/
theorem section_5_2_2_F {m : ℕ} (k : ℕ) (u x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x = (k.factorial : ℝ)⁻¹ * (fun g y => lineDeriv ℝ g y u)^[k] (gaussian (n := m)) x ∧
      gaussian x = Real.exp (-euclideanNormSq x / 2) :=
  ⟨rfl, rfl⟩

/-- **[BDeSS09b, §5.2.2]**, p. 65: the Fischer decomposition `(1/k!)⟨u, x⟩ᵏ = ∑_{s=0}^k uˢ Z_{k,s}(u, x) xˢ`,
`m ≥ 3`. -/
theorem section_5_2_2_fischer {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (u x : EuclideanPoint m) :
    algebraMap ℝ (EuclideanCliffordAlgebra m) ((u ⬝ᵥ x) ^ k / k.factorial) =
      ∑ s ∈ Finset.range (k + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        fischerZonalMonogenic m k s u x * CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s :=
  (sum_ι_pow_mul_fischerZonalMonogenic_mul_ι_pow hm k u x).symm

/-- **[BDeSS09b, §5.2.2]**, p. 66: the zonal monogenics `Z_{k,s}` are homogeneous of degree `k − s` in `u`
and in `x`. -/
theorem section_5_2_2_zonal_homogeneous {m : ℕ} (k s : ℕ) (c : ℝ) (u x : EuclideanPoint m) :
    fischerZonalMonogenic m k s (c • u) x = c ^ (k - s) • fischerZonalMonogenic m k s u x ∧
      fischerZonalMonogenic m k s u (c • x) = c ^ (k - s) • fischerZonalMonogenic m k s u x :=
  ⟨fischerZonalMonogenic_smul_left k s c u x, fischerZonalMonogenic_smul_right k s c u x⟩

/-- **[BDeSS09b, §5.2.2]**, p. 66: `Z_{k,s}(u, x)` is left monogenic in `u` and right monogenic in `x`. -/
theorem section_5_2_2_zonal_monogenic {m : ℕ} (k s : ℕ) (u x : EuclideanPoint m) :
    SmoothMonogenic (fun u => fischerZonalMonogenic m k s u x) ∧
      SmoothRightMonogenicAt (fun x => fischerZonalMonogenic m k s u x) x :=
  ⟨smoothMonogenic_fischerZonalMonogenic k s x, smoothRightMonogenicAt_fischerZonalMonogenic k s u x⟩

/-- **[BDeSS09b, §5.2.2]**, p. 66: `Z_{k,s}(u, x) = Z_{k−s}(u, x)/(B_{s,k−s} ⋯ B_{1,k−s})`. -/
theorem section_5_2_2_zonal_form {m : ℕ} (k s : ℕ) (u x : EuclideanPoint m) :
    fischerZonalMonogenic m k s u x =
      (∏ i ∈ Finset.Icc 1 s, fischerZonalCoefficient m i (k - s))⁻¹ • zonalMonogenic m (k - s) u x :=
  rfl

/-- **[BDeSS09b, §5.2.2]**, p. 66: `B_{2s,k} = −2s` and `B_{2s+1,k} = −(2s + 2k + m)`. -/
theorem section_5_2_2_B {m : ℕ} (s k : ℕ) :
    fischerZonalCoefficient m (2 * s) k = -(2 * s : ℝ) ∧
      fischerZonalCoefficient m (2 * s + 1) k = -(2 * s + 2 * k + m : ℝ) :=
  ⟨fischerZonalCoefficient_two_mul s k, fischerZonalCoefficient_two_mul_add_one s k⟩

/-- **[BDeSS09b, §5.2.2]**, p. 66: `Z_k(u, x) = Γ(m/2 − 1)/(2^{k+1} Γ(k + m/2)) (|u||x|)ᵏ
((k + m − 2) C_k^{m/2−1}(t) + (m − 2) (u ∧ x)/(|u||x|) C_{k−1}^{m/2}(t))`, `t = ⟨u, x⟩/(|u||x|)`, for `k ≥ 1`
and `u, x ≠ 0`. -/
theorem section_5_2_2_zonal_closed_form {m k : ℕ} (hk : 1 ≤ k) {u x : EuclideanPoint m} (hu : u ≠ 0)
    (hx : x ≠ 0) :
    zonalMonogenic m k u x =
      (Real.Gamma ((m : ℝ) / 2 - 1) / (2 ^ (k + 1) * Real.Gamma ((k : ℝ) + m / 2)) *
          (Real.sqrt (euclideanNormSq u) * Real.sqrt (euclideanNormSq x)) ^ k) •
        (algebraMap ℝ _ (((k : ℝ) + m - 2) * (gegenbauerPolynomial ((m : ℝ) / 2 - 1) k).eval
            ((u ⬝ᵥ x) / (Real.sqrt (euclideanNormSq u) * Real.sqrt (euclideanNormSq x)))) +
          (((m : ℝ) - 2) * (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval
              ((u ⬝ᵥ x) / (Real.sqrt (euclideanNormSq u) * Real.sqrt (euclideanNormSq x)))) •
            ((Real.sqrt (euclideanNormSq u) * Real.sqrt (euclideanNormSq x))⁻¹ • wedgeBivector u x)) :=
  zonalMonogenic_eq_gegenbauer hk hu hx

/-- **[BDeSS09b, §5.2.2]**, p. 66, "hence": `F_k(u; x) = ∑_{s=0}^k uˢ Z_{k,s}(u, ∂ₓ) ∂ₓˢ[V(x)]`, `m ≥ 3`. -/
theorem section_5_2_2_expansion {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (u x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ Finset.range (k + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        cliffordPolynomialDiffOp (fischerZonalPolynomial m k s u)
          (smoothDirac^[s] fun y => gaussian y • (1 : EuclideanCliffordAlgebra m)) x :=
  zonal_gaussianDirectionalTerm_eq_sum_cliffordPolynomialDiffOp hm k u x

/-- **[BDeSS09b, §5.2.2]**, p. 66, the same display, second form:
`F_k(u; x) = ∑_{s=0}^k uˢ [Z_{k,s}(u, ∂ₓ) V(x)] ∂ₓˢ`. -/
theorem section_5_2_2_expansion_right {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (u x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ Finset.range (k + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        smoothRightDirac^[s] (cliffordPolynomialDiffOp (fischerZonalPolynomial m k s u)
          fun y => gaussian y • (1 : EuclideanCliffordAlgebra m)) x :=
  zonal_gaussianDirectionalTerm_eq_sum_smoothRightDirac hm k u x

/-- **[BDeSS09b, §5.2.2]**, p. 66, "Proposition 2.4 leads to":
`F_k(u; x) = ∑_{s=0}^k (−1)^{k−s} uˢ [Z_{k,s}(u, x) V(x)] ∂ₓˢ`. -/
theorem section_5_2_2_proposition {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (u x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - s) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
          smoothRightDirac^[s] (fun y => fischerZonalMonogenic m k s u y *
            algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian y)) x) :=
  zonal_gaussianDirectionalTerm_eq_sum_smoothRightDirac_gaussian hm k u x

/-- **[BDeSS09b, §5.2.2]**, p. 66, the Rodrigues formula (2.10) for a homogeneous right monogenic polynomial
`Z` of degree `k − s`: `[Z(x) V(x)] ∂ₓˢ = Z(x) H̄_{s,k−s}(x) V(x)`. -/
theorem section_5_2_2_rodrigues {m k s : ℕ} {Z : CliffordPolynomial m}
    (hZ : Z ∈ homogeneousCliffordSubmodule m (k - s)) (hZm : PolynomialRightMonogenic Z) (x : EuclideanPoint m) :
    smoothRightDirac^[s] (fun y => gaussian y • cliffordPolynomialRealize m Z y) x =
      gaussian x • (cliffordPolynomialRealize m Z x * cliffordHermiteFactorBar s (k - s) x) :=
  iterate_smoothRightDirac_gaussian_smul_rightMonogenic hZ hZm s x

/-- **[BDeSS09b, §5.2.2]**, p. 66, the decomposition
`F_k(u; x) = (1/k!)⟨u, ∂ₓ⟩ᵏ[V(x)] = ∑_{s=0}^k (−1)^{k−s} uˢ Z_{k,s}(u, x) H̄_{s,k−s}(x) V(x)`. -/
theorem section_5_2_2_decomposition {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (u x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - s) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * fischerZonalMonogenic m k s u x *
          cliffordHermiteFactorBar s (k - s) x * algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian x)) :=
  zonal_gaussianDirectionalTerm_eq_sum_cliffordHermiteFactorBar hm k u x

/-- **[BDeSS09b, §5.2.2]**, p. 66, substituting `x/σ` for `x`, with `V^σ(x) = V(x/σ) = exp(−|x|²/(2σ²))`:
`F_k(u; x/σ) = σᵏ (1/k!)⟨u, ∂ₓ⟩ᵏ[V^σ(x)]`. -/
theorem section_5_2_2_sigma_first {m : ℕ} (k : ℕ) (u x : EuclideanPoint m) {σ : ℝ} (hσ : σ ≠ 0) :
    gaussianDirectionalTerm k u (σ⁻¹ • x) =
        σ ^ k * ((k.factorial : ℝ)⁻¹ * (fun g y => lineDeriv ℝ g y u)^[k] (fun y => gaussian (σ⁻¹ • y)) x) ∧
      gaussian (σ⁻¹ • x) = Real.exp (-euclideanNormSq x / (2 * σ ^ 2)) :=
  ⟨gaussianDirectionalTerm_inv_smul k u x hσ, gaussian_inv_smul σ x⟩

/-- **[BDeSS09b, §5.2.2]**, p. 66: `F_k(u; x/σ) = σ^{−k} ∑_{s=0}^k (−1)^{k−s} σˢ uˢ Z_{k,s}(u, x)
H̄_{s,k−s}(x/σ) V^σ(x)`. -/
theorem section_5_2_2_sigma {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (u : EuclideanPoint m) {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanPoint m) :
    gaussianDirectionalTerm k u (σ⁻¹ • x) • (1 : EuclideanCliffordAlgebra m) =
      (σ ^ k)⁻¹ • ∑ s ∈ Finset.range (k + 1), ((-1 : ℝ) ^ (k - s) * σ ^ s) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * fischerZonalMonogenic m k s u x *
          cliffordHermiteFactorBar s (k - s) (σ⁻¹ • x) *
            algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian (σ⁻¹ • x))) :=
  zonal_gaussianDirectionalTerm_inv_smul_eq_sum hm k u hσ x

/-- **[BDeSS09b, §5.2.2]**, p. 66: `(1/i₁!)⟨u, ∂ₓ⟩^{i₁}[V^σ(x)] = π^{m/2} σ^{m−i₁}/2^{(i₁−m)/2} F̃_{i₁}^{√2σ}(u; x)`. -/
theorem section_5_2_2_directional {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (i : ℕ) (u x : EuclideanSpace ℝ (Fin m)) :
    1 / i.factorial * (fun g y => lineDeriv ℝ g y u)^[i]
        (fun y : EuclideanSpace ℝ (Fin m) => Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2))) x =
      π ^ ((m : ℝ) / 2) * σ ^ ((m : ℝ) - i) / 2 ^ (((i : ℝ) - m) / 2) * hermiteFilterGeneratingTerm (√2 * σ) i u x :=
  iterate_lineDeriv_exp_eq_hermiteFilterGeneratingTerm hσ i u x

/-- **[BDeSS09b, §5.2.2]**, p. 66, the final display, first line:
`D_α^{√2σ}(x) = 2^{−i₁/2} (α!)^{−1/2} ∂_u^α [F̃_{i₁}^{√2σ}(u; x)]`, `|α| = i₁`, at every `u`. -/
theorem section_5_2_2_final_first {m : ℕ} {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℕ) (x v : EuclideanSpace ℝ (Fin m)) :
    hermiteFilterMulti (√2 * σ) α x = 1 / 2 ^ (((∑ j, α j : ℕ) : ℝ) / 2) * (1 / √(∏ j, ((α j).factorial : ℝ))) *
      euclideanPartialMulti α (fun u => hermiteFilterGeneratingTerm (√2 * σ) (∑ j, α j) u x) v :=
  hermiteFilterMulti_eq_euclideanPartialMulti_hermiteFilterGeneratingTerm (mul_pos (Real.sqrt_pos.2 two_pos) hσ) α x v

/-- **[BDeSS09b, §5.2.2]**, p. 66, the decomposition of the classical filter functions into the generalized
Clifford–Hermite polynomials: `D_α^{√2σ}(x) = 1/(2π)^{m/2} · 1/σ^{m+i₁} · (α!)^{−1/2}
∑_{s=0}^{i₁} (−1)^{i₁−s} σˢ ∂_u^α[uˢ Z_{i₁,s}(u, x)] H̄_{s,i₁−s}(x/σ) V^σ(x)`, `|α| = i₁`, `m ≥ 3`. -/
theorem section_5_2_2_final {m : ℕ} (hm : 3 ≤ m) {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℕ) {i : ℕ}
    (hi : ∑ j, α j = i) (x v : EuclideanPoint m) :
    hermiteFilterMulti (√2 * σ) α (WithLp.toLp 2 x) • (1 : EuclideanCliffordAlgebra m) =
      (1 / ((2 * π) ^ ((m : ℝ) / 2) * σ ^ (m + i))) •
        (1 / √(∏ j, ((α j).factorial : ℝ))) • ∑ s ∈ Finset.range (i + 1), ((-1 : ℝ) ^ (i - s) * σ ^ s) •
          (smoothPartialMulti α (fun u => CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
            fischerZonalMonogenic m i s u x) v *
              cliffordHermiteFactorBar s (i - s) (σ⁻¹ • x) *
                algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian (σ⁻¹ • x))) :=
  zonal_hermiteFilterMulti_smul_one_eq_sum hm hσ α hi x v

/-! ## §5.2.3: the generalized Clifford–Hermite transform (pp. 66–68) -/

/-- **[BDeSS09b, (5.4)]**, p. 67: with the window `V^σ(x) = exp(−|x|²/(2σ²))` and the weight
`W^σ(x) = ∑_{p ∈ P} V^σ(x − p)`, `f(x) = W^σ(x)⁻¹ ∑_{p ∈ P} f(x) V^σ(x − p)` wherever the weight is nonzero. -/
theorem equation_5_4 {m : ℕ} {σ : ℝ} {P : Set (EuclideanPoint m)} (L : EuclideanPoint m → ℝ)
    {x : EuclideanPoint m} (hW : cliffordHermiteWeight σ P x ≠ 0) :
    cliffordHermiteWindow σ x = Real.exp (-euclideanNormSq x / (2 * σ ^ 2)) ∧
      L x = 1 / cliffordHermiteWeight σ P x * ∑' p : P, L x * cliffordHermiteWindow σ (x - (p : EuclideanPoint m)) :=
  ⟨rfl, mul_tsum_cliffordHermiteWindow_div L hW⟩

/-- **[BDeSS09b, §5.2.3]**, p. 67: "the positive weight function", for a nonempty sampling grid `P` with
summable translates of the window. -/
theorem section_5_2_3_weight_pos {m : ℕ} {σ : ℝ} {P : Set (EuclideanPoint m)} (hP : P.Nonempty)
    {x : EuclideanPoint m} (hs : Summable fun p : P => cliffordHermiteWindow σ (x - (p : EuclideanPoint m))) :
    0 < cliffordHermiteWeight σ P x :=
  cliffordHermiteWeight_pos hP hs

/-- **[BDeSS09b, §5.2.3]**, p. 67, the orthogonality relation (from (2.13)): for inner spherical monogenics
`P_k`, `P_{k'}` of degrees `k`, `k'`, `∫ (H_{n,k}(√2x/σ) P_k(x))‾ H_{n',k'}(√2x/σ) P_{k'}(x) (V^σ(x))² dV(x)`
vanishes unless `n = n'` and `k = k'`, and is then `σ^{2k+m}/2^{(2k+m)/2}` times the library's `γ_{n,k}`
(`cliffordHermiteGamma`) times `∫_{S^{m−1}} P̄_k P_{k'}`. -/
theorem section_5_2_3_orthogonality {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) {k k' : ℕ}
    {P Q : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m k') (hQm : PolynomialMonogenic Q) (n n' : ℕ) :
    cliffordIntegral (fun x => cliffordHermiteWindow σ x ^ 2 •
        (cliffordConj (genCliffordHermitePoly σ P k n x) * genCliffordHermitePoly σ Q k' n' x)) =
      if n = n' ∧ k = k' then
        (σ ^ (2 * k + m) / 2 ^ ((k : ℝ) + m / 2) * cliffordHermiteGamma m n k) •
          sphereInner (sphereRestrict m P) (sphereRestrict m Q)
      else 0 :=
  cliffordIntegral_cliffordConj_genCliffordHermitePoly_mul hm hσ hP hPm hQ hQm n n'

/-- **[BDeSS09b, §5.2.3]**, p. 67, the orthogonality relation on the diagonal, with the survey's
`γ_{n,k}` under the tacit normalization `∫_{S^{m−1}} P̄_k P_k = A_m` (the area of `S^{m−1}`):
`∫ (H_{n,k}(√2x/σ) P_k(x))‾ H_{n,k}(√2x/σ) P_k(x) (V^σ(x))² dV(x) = σ^{2k+m}/2^{(2k+m)/2} γ_{n,k}`. -/
theorem section_5_2_3_orthogonality_normalized {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hA : sphereInner (sphereRestrict m P) (sphereRestrict m P) =
      (sphereMeasure m).real Set.univ • (1 : EuclideanCliffordAlgebra m)) (n : ℕ) :
    cliffordIntegral (fun x => cliffordHermiteWindow σ x ^ 2 •
        (cliffordConj (genCliffordHermitePoly σ P k n x) * genCliffordHermitePoly σ P k n x)) =
      (σ ^ (2 * k + m) / 2 ^ ((k : ℝ) + m / 2) * cliffordHermiteTransformConst m n k) •
        (1 : EuclideanCliffordAlgebra m) :=
  cliffordIntegral_cliffordConj_genCliffordHermitePoly_self hm hσ hP hPm hA n

/-- **[BDeSS09b, (5.5)]**, p. 67, read for a filtered localized signal that is a finite combination of the
`(K_{j,ℓ}^σ(x − p))†`, `K_{j,ℓ}^σ(x) = V^σ(x) H_{j,ℓ}(√2x/σ) P_ℓ(x)`, one inner spherical monogenic `P_ℓ` of
each degree `ℓ` normalized as above: its coefficients are the generalized Clifford–Hermite coefficients
`c_{j,ℓ}^σ(p)`. -/
theorem equation_5_5 {m : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) {P : ℕ → CliffordPolynomial m}
    (hP : ∀ l, P l ∈ homogeneousCliffordSubmodule m l) (hPm : ∀ l, PolynomialMonogenic (P l))
    {L : EuclideanPoint m → ℝ} {p : EuclideanPoint m} (I : Finset (ℕ × ℕ)) (a : ℕ × ℕ → EuclideanCliffordAlgebra m)
    (h : ∀ x, (cliffordHermiteWindow σ (x - p) * L x) • (1 : EuclideanCliffordAlgebra m) =
      ∑ i ∈ I, a i * cliffordConj (genCliffordHermiteFunction σ (P i.2) i.2 i.1 (x - p)))
    {i : ℕ × ℕ} (hi : i ∈ I)
    (hA : sphereInner (sphereRestrict m (P i.2)) (sphereRestrict m (P i.2)) =
      (sphereMeasure m).real Set.univ • (1 : EuclideanCliffordAlgebra m)) :
    a i = genCliffordHermiteCoeff σ (P i.2) i.2 L i.1 p :=
  eq_genCliffordHermiteCoeff_of_eq_sum hm hσ hP hPm I a h hi hA

/-- **[BDeSS09b, §5.2.3]**, p. 67: the generalized Clifford–Hermite functions
`K_{n,k}^σ(x) = V^σ(x) H_{n,k}(√2x/σ) P_k(x)` and the generalized Clifford–Hermite coefficients
`c_{n,k}^σ(p) = 2^{(2k+m)/2}/(σ^{2k+m}γ_{n,k}) ∫ f(x) H_{n,k}(√2(x − p)/σ) P_k(x − p) (V^σ(x − p))² dV(x)
= 2^{(2k+m)/2}/(σ^{2k+m}γ_{n,k}) ∫ f(x) K_{n,k}^σ(x − p) V^σ(x − p) dV(x)`. -/
theorem section_5_2_3_coefficients {m : ℕ} (σ : ℝ) (P : CliffordPolynomial m) (k : ℕ) (L : EuclideanPoint m → ℝ)
    (n : ℕ) (p x : EuclideanPoint m) :
    genCliffordHermiteFunction σ P k n x =
        cliffordHermiteWindow σ x • (cliffordHermiteRadial m k n ((√2 / σ) • x) * cliffordPolynomialRealize m P x) ∧
      genCliffordHermiteCoeff σ P k L n p =
        (2 ^ ((2 * k + m : ℝ) / 2) / (σ ^ (2 * k + m) * cliffordHermiteTransformConst m n k)) •
          cliffordIntegral (fun y => (L y * cliffordHermiteWindow σ (y - p) ^ 2) •
            (cliffordHermiteRadial m k n ((√2 / σ) • (y - p)) * cliffordPolynomialRealize m P (y - p))) ∧
      genCliffordHermiteCoeff σ P k L n p =
        (2 ^ ((2 * k + m : ℝ) / 2) / (σ ^ (2 * k + m) * cliffordHermiteTransformConst m n k)) •
          cliffordIntegral fun y =>
            (L y * cliffordHermiteWindow σ (y - p)) • genCliffordHermiteFunction σ P k n (y - p) :=
  ⟨rfl, rfl, genCliffordHermiteCoeff_eq_transformFunction σ P k L n p⟩

/-- **[BDeSS09b, §5.2.3]**, p. 67: the pattern functions
`Q_{j,ℓ}^σ(x) = (K_{j,ℓ}^σ(x))†/W^σ(x) = P_ℓ†(x) H̄_{j,ℓ}(√2x/σ) V^σ(x)/W^σ(x)`. -/
theorem section_5_2_3_pattern {m : ℕ} (σ : ℝ) (G : Set (EuclideanPoint m)) (Q : CliffordPolynomial m) (ℓ j : ℕ)
    (x : EuclideanPoint m) :
    genCliffordHermitePattern σ G Q ℓ j x =
        (cliffordHermiteWeight σ G x)⁻¹ • cliffordConj (genCliffordHermiteFunction σ Q ℓ j x) ∧
      genCliffordHermitePattern σ G Q ℓ j x = (cliffordHermiteWindow σ x / cliffordHermiteWeight σ G x) •
        (cliffordConj (cliffordPolynomialRealize m Q x) * cliffordConj (cliffordHermiteRadial m ℓ j ((√2 / σ) • x))) :=
  ⟨rfl, genCliffordHermitePattern_eq σ G Q ℓ j x⟩

/-- **[BDeSS09b, §5.2.3]**, p. 67, and **[BDeSS09b, (5.10)]**, p. 69, "combining (5.4) and (5.5)": where at
every grid point `p` the filtered localized signal `F_p(x) = (V^σ(x − p) f(x))_Fil` has the expansion (5.5),
the `F_p(x)` sum over the grid to `S` and the weight is periodic, the filtered signal
`f_Fil(x) = W^σ(x)⁻¹ S` is `∑_{p ∈ P} ∑_{j,ℓ} c_{j,ℓ}^σ(p) Q_{j,ℓ}^σ(x − p)`. -/
theorem equation_5_10 {m : ℕ} {σ : ℝ} {G : Set (EuclideanPoint m)} {Q : ℕ → CliffordPolynomial m}
    {L : EuclideanPoint m → ℝ} {x : EuclideanPoint m} {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {S : EuclideanCliffordAlgebra m}
    (h5 : ∀ p ∈ G, HasSum (fun i : ℕ × ℕ => euclideanCliffordCoordinateEquiv m
        (genCliffordHermiteCoeff σ (Q i.2) i.2 L i.1 p *
          cliffordConj (genCliffordHermiteFunction σ (Q i.2) i.2 i.1 (x - p))))
      (euclideanCliffordCoordinateEquiv m (F p)))
    (hF : HasSum (fun p : G => euclideanCliffordCoordinateEquiv m (F p)) (euclideanCliffordCoordinateEquiv m S))
    (hper : ∀ p ∈ G, cliffordHermiteWeight σ G (x - p) = cliffordHermiteWeight σ G x) :
    HasSum (fun p : G => ∑' i : ℕ × ℕ, euclideanCliffordCoordinateEquiv m
        (genCliffordHermiteCoeff σ (Q i.2) i.2 L i.1 p *
          genCliffordHermitePattern σ G (Q i.2) i.2 i.1 (x - (p : EuclideanPoint m))))
      (euclideanCliffordCoordinateEquiv m ((cliffordHermiteWeight σ G x)⁻¹ • S)) :=
  hasSum_genCliffordHermiteCoeff_mul_pattern h5 hF hper

/-- **[BDeSS09b, §5.2.3]**, pp. 67–68: the generalized Clifford–Hermite coefficients are the convolution of
`f` with the filter functions, `c_{n,k}^σ(p) = (f ∗ D_{n,k}^σ)(p)`. -/
theorem section_5_2_3_convolution {m : ℕ} (σ : ℝ) (P : CliffordPolynomial m) (k : ℕ) (L : EuclideanPoint m → ℝ)
    (n : ℕ) (p : EuclideanPoint m) :
    genCliffordHermiteCoeff σ P k L n p = cliffordIntegral fun x => L x • genCliffordHermiteFilter σ P k n (p - x) :=
  genCliffordHermiteCoeff_eq_integral_filter σ P k L n p

/-- **[BDeSS09b, (5.6)]**, p. 68: `D_{n,k}^σ(x) = 2^{(2k+m)/2}/(σ^{2k+m}γ_{n,k}) H_{n,k}(−√2x/σ) P_k(−x) (V^σ(−x))²
= (−1)^{n+k} 2^{(2k+m)/2}/(σ^{2k+m}γ_{n,k}) H_{n,k}(√2x/σ) P_k(x) exp(−|x|²/σ²)
= 2^{(2k+m−n)/2} σ^{n−m−2k}/γ_{n,k} (−1)ᵏ ∂ₓⁿ[exp(−|x|²/σ²) P_k(x)]`. -/
theorem equation_5_6 {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (x : EuclideanPoint m) :
    genCliffordHermiteFilter σ P k n x =
        (2 ^ ((2 * k + m : ℝ) / 2) / (σ ^ (2 * k + m) * cliffordHermiteTransformConst m n k)) •
          (cliffordHermiteWindow σ (-x) ^ 2 •
            (cliffordHermiteRadial m k n (-(√2 / σ) • x) * cliffordPolynomialRealize m P (-x))) ∧
      genCliffordHermiteFilter σ P k n x =
        ((-1) ^ (n + k) * (2 ^ ((2 * k + m : ℝ) / 2) / (σ ^ (2 * k + m) * cliffordHermiteTransformConst m n k)) *
            Real.exp (-euclideanNormSq x / σ ^ 2)) •
          (cliffordHermiteRadial m k n ((√2 / σ) • x) * cliffordPolynomialRealize m P x) ∧
      genCliffordHermiteFilter σ P k n x =
        (2 ^ (((2 * k + m : ℝ) - n) / 2) * σ ^ ((n : ℝ) - m - 2 * k) / cliffordHermiteTransformConst m n k *
            (-1) ^ k) •
          smoothDirac^[n] (fun y => Real.exp (-euclideanNormSq y / σ ^ 2) • cliffordPolynomialRealize m P y) x :=
  ⟨rfl, genCliffordHermiteFilter_eq hP σ n x, genCliffordHermiteFilter_eq_iterate_smoothDirac hP hPm hσ n x⟩

/-- **[BDeSS09b, §5.2.3]**, p. 68: the Fourier transform of the generalized Clifford–Hermite filters in
spherical coordinates `ξ = ρη`, `ρ = |ξ|`, `η ∈ S^{m−1}`:
`F[D_{n,k}^σ](ξ) = i^{k+n} σⁿ/(γ_{n,k} 2^{n/2}) ηⁿ P_k(η) ρ^{n+k} exp(−σ²ρ²/4)`; hence the filters are polar
separable, the product of a spatial frequency tuning function of `ρ` and an orientation tuning function of
`η`. -/
theorem section_5_2_3_fourier {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (ρ : ℝ)
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) :
    unitaryFourierIntegral (fun x : EuclideanSpace ℝ (Fin m) =>
        cliffordC m (genCliffordHermiteFilter σ P k n (WithLp.ofLp x))) (ρ • η) =
      (Complex.I ^ (k + n) * ((σ ^ n / (cliffordHermiteTransformConst m n k * 2 ^ ((n : ℝ) / 2)) *
          (ρ ^ (n + k) * Real.exp (-(σ ^ 2 * ρ ^ 2) / 4)) : ℝ) : ℂ)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp η) ^ n *
          cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  unitaryFourierIntegral_genCliffordHermiteFilter_polar hP hPm hm hσ n ρ hη

/-! ## §5.2.4: connection with the Clifford–Hermite continuous wavelet transform (pp. 68–70) -/

/-- **[BDeSS09b, §5.2.4]**, p. 68: in the one-dimensional CWT, an admissible `ψ ∈ L¹`,
`C_ψ = 2π ∫ |F[ψ](ξ)|²/|ξ| dξ < ∞`, has "zero momentum", `∫ ψ(x) dx = 0`. -/
theorem section_5_2_4_zero_momentum {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) : ∫ x, g x = 0 :=
  integral_eq_zero_of_waveletAdmissible hg hC

/-- **[BDeSS09b, §5.2.4]**, p. 68: "which can only be fulfilled if `ψ` is an oscillating function": an admissible
real `ψ ∈ L¹`, not a.e. zero, takes positive and negative values on sets of positive measure. -/
theorem section_5_2_4_oscillating {g : ℝ → ℝ} (hg : Integrable g) (hC : WaveletAdmissible fun x => (g x : ℂ))
    (hne : ¬ g =ᵐ[volume] 0) : 0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} :=
  exists_pos_neg_of_waveletAdmissible hg hC hne

/-- **[BDeSS09b, §5.2.4]**, p. 69: the mother wavelets of the generalized Clifford–Hermite CWT,
`ψ_{n,k}(x) = exp(−|x|²/2) H_{n,k}(x) P_k(x) = (−1)ⁿ ∂ₓⁿ[exp(−|x|²/2) P_k(x)]`. -/
theorem section_5_2_4_wavelet {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (x : EuclideanPoint m) :
    genCliffordHermiteWavelet P k n x =
        Real.exp (-euclideanNormSq x / 2) • (cliffordHermiteRadial m k n x * cliffordPolynomialRealize m P x) ∧
      genCliffordHermiteWavelet P k n x = ((-1 : ℝ) ^ n) • smoothDirac^[n]
        (fun y => Real.exp (-euclideanNormSq y / 2) • cliffordPolynomialRealize m P y) x :=
  ⟨rfl, genCliffordHermiteWavelet_eq_iterate_smoothDirac hP hPm n x⟩

/-- **[BDeSS09b, §5.2.4]**, p. 69: the continuous family of wavelets
`ψ_{n,k}^{a,b,s}(x) = a^{−m/2} s ψ_{n,k}(s̄(x − b)s/a) s̄`. -/
theorem section_5_2_4_family {m : ℕ} (ψ : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (s : spinGroup (euclideanQuadraticForm m)) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordSpinWaveletFamily ψ a b s x =
      (a ^ (-(m : ℝ) / 2)) • cliffordSpinConj s (ψ (a⁻¹ • (spinSandwich s).symm (x - b))) :=
  cliffordSpinWaveletFamily_apply ψ a b s x

/-- **[BDeSS09b, (5.7)]**, p. 69: the generalized Clifford–Hermite CWT
`F_{n,k}(a, b, s) = ∫ (ψ_{n,k}^{a,b,s}(x))† f(x) dV(x)
= a^{−m/2} ∫ s exp(−|x − b|²/(2a²)) (P_k(s̄(x − b)s/a))† H̄_{n,k}(s̄(x − b)s/a) s̄ f(x) dV(x)`. -/
theorem equation_5_7 {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinWaveletTransform (genCliffordHermiteWaveletSchwartz m P k n) f a b s =
        ∫ x, cliffordPairingC m (cliffordSpinWaveletFamily (genCliffordHermiteWaveletSchwartz m P k n) a b s x) (f x) ∧
      cliffordSpinWaveletTransform (genCliffordHermiteWaveletSchwartz m P k n) f a b s = (a ^ (-(m : ℝ) / 2)) •
        ∫ x, cliffordCoordMul (cliffordSpinConj s (cliffordC m (Real.exp (-‖x - b‖ ^ 2 / (2 * a ^ 2)) •
          (cliffordConj (cliffordPolynomialRealize m P (WithLp.ofLp (a⁻¹ • (spinSandwich s).symm (x - b)))) *
            cliffordConj (cliffordHermiteRadial m k n (WithLp.ofLp (a⁻¹ • (spinSandwich s).symm (x - b)))))))) (f x) :=
  ⟨cliffordSpinWaveletTransform_eq _ f a b s,
    cliffordSpinWaveletTransform_genCliffordHermiteWaveletSchwartz hP hPm n f a b s⟩

/-- **[BDeSS09b, (5.8)]**, p. 69, weakly: for Schwartz signals `f`, `g`, `m ≥ 2`, `n ≥ 1`, `P_k P̄_k` real
valued and `C_{n,k} ≠ 0`, the pairing with `g` of the reconstruction
`f(x) = C_{n,k}⁻¹ ∫_{Spin(m)} ∫_{ℝᵐ} ∫₀^∞ ψ_{n,k}^{a,b,s}(x) F_{n,k}(a, b, s) da/a^{m+1} dV(b) ds`. -/
theorem equation_5_8 {m k : ℕ} (hm : 2 ≤ m) {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P)
    (hreal : ∀ x, ∃ r : ℝ, cliffordPolynomialRealize m P x * cliffordConj (cliffordPolynomialRealize m P x) = r • 1)
    {n : ℕ} (hn : 1 ≤ n) (hC : cliffordSpinAdmissibility m (genCliffordHermiteWaveletSchwartz m P k n) ≠ 0)
    (f g : SchwartzMap (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m)) :
    (cliffordSpinAdmissibility m (genCliffordHermiteWaveletSchwartz m P k n))⁻¹ • ∫ s, (∫ b, ∫ a in Ioi (0 : ℝ),
        ((a ^ (m + 1))⁻¹ : ℝ) • cliffordCoordMul (∫ x, cliffordCoordMul (cliffordDagger m (g x))
          (cliffordSpinWaveletFamily (genCliffordHermiteWaveletSchwartz m P k n) a b s x))
          (cliffordSpinWaveletTransform (genCliffordHermiteWaveletSchwartz m P k n) f a b s)) ∂spinHaar m =
      ∫ x, cliffordPairingC m (g x) (f x) :=
  cliffordSpinWaveletTransform_reconstruction hm
    (cliffordSpinAdmissible_genCliffordHermiteWaveletSchwartz hP hPm hm hreal (Or.inl (by omega))) hC f g

/-- **[BDeSS09b, §5.2.4]**, p. 69: the admissibility constant
`C_{n,k} = (2π)ᵐ (n + k − 1)!/2 ∫_{S^{m−1}} |P_k(η)|² dS(η) < +∞`, `n ≥ 1`, with
`C_{n,k} = ∫ |ψ̂_{n,k}(u)|²/|u|ᵐ du`. -/
theorem section_5_2_4_admissibility {m k : ℕ} (hm : 0 < m) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) {n : ℕ} (hn : 1 ≤ n) :
    cliffordSpinAdmissibility m (genCliffordHermiteWaveletSchwartz m P k n) =
        (2 * π) ^ m * (n + k - 1).factorial / 2 *
          ∫ ω, ‖cliffordC m (cliffordPolynomialRealize m P (euclideanSpaceEquiv m ω))‖ ^ 2 ∂sphereMeasure m ∧
      Integrable fun u : EuclideanSpace ℝ (Fin m) =>
        ‖cliffordHat (genCliffordHermiteWaveletSchwartz m P k n) u‖ ^ 2 / ‖u‖ ^ m :=
  ⟨cliffordSpinAdmissibility_genCliffordHermiteWaveletSchwartz_eq hm hP hPm (by omega),
    integrable_norm_sq_cliffordHat_genCliffordHermiteWaveletSchwartz_div hm hP hPm (Or.inl (by omega))⟩

/-- **[BDeSS09b, §5.2.4]**, p. 69: the generalized Clifford–Hermite coefficients
`c_{n,k}^σ(p) = ∫ D_{n,k}^σ(p − x) f(x) dV(x)
= 2^{(2k+m)/2}/(σ^{2k+m}γ_{n,k}) ∫ exp(−|x − p|²/σ²) H_{n,k}(√2(x − p)/σ) P_k(x − p) f(x) dV(x)`. -/
theorem section_5_2_4_coefficients {m : ℕ} (σ : ℝ) (P : CliffordPolynomial m) (k : ℕ) (L : EuclideanPoint m → ℝ)
    (n : ℕ) (p : EuclideanPoint m) :
    genCliffordHermiteCoeff σ P k L n p = cliffordIntegral (fun x => L x • genCliffordHermiteFilter σ P k n (p - x)) ∧
      genCliffordHermiteCoeff σ P k L n p =
        (2 ^ ((2 * k + m : ℝ) / 2) / (σ ^ (2 * k + m) * cliffordHermiteTransformConst m n k)) •
          cliffordIntegral fun x => (Real.exp (-euclideanNormSq (x - p) / σ ^ 2) * L x) •
            (cliffordHermiteRadial m k n ((√2 / σ) • (x - p)) * cliffordPolynomialRealize m P (x - p)) :=
  ⟨genCliffordHermiteCoeff_eq_integral_filter σ P k L n p, genCliffordHermiteCoeff_eq_exp σ P k L n p⟩

/-- **[BDeSS09b, (5.9)]**, p. 69, `σ = √2μ`:
`c_{n,k}^{√2μ}(p) = 1/(μ^{k+m}γ_{n,k}) ∫ exp(−|x − p|²/(2μ²)) H_{n,k}((x − p)/μ) P_k((x − p)/μ) f(x) dV(x)`. -/
theorem equation_5_9 {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) {μ : ℝ}
    (hμ : 0 < μ) (L : EuclideanPoint m → ℝ) (n : ℕ) (p : EuclideanPoint m) :
    genCliffordHermiteCoeff (√2 * μ) P k L n p =
      (1 / (μ ^ (k + m) * cliffordHermiteTransformConst m n k)) •
        cliffordIntegral fun x => (Real.exp (-euclideanNormSq (x - p) / (2 * μ ^ 2)) * L x) •
          (cliffordHermiteRadial m k n (μ⁻¹ • (x - p)) * cliffordPolynomialRealize m P (μ⁻¹ • (x - p))) :=
  genCliffordHermiteCoeff_sqrt_two_mul_eq hP hμ L n p

/-! ## §5.3.1: the classical one-dimensional Gabor filters (pp. 70–71) -/

/-- **[BDeSS09b, §5.3.1]**, p. 70: the classical Fourier transform with the angular frequency in the kernel,
`F[f](u) = (1/√(2π)) ∫ f(x) exp(−i2πux) dx`. -/
theorem section_5_3_1_fourier (f : ℝ → ℂ) (u : ℝ) :
    gaborFourier f u = ((√(2 * π))⁻¹ : ℝ) • ∫ x : ℝ, f x * Complex.exp (-(2 * π * u * x : ℝ) * Complex.I) :=
  rfl

/-- **[BDeSS09b, (5.11)]**, p. 70: the Gaussian `g(x) = N exp(−x²/(2σ²))` of the complex Gabor filter
`h(x) = g(x) exp(i2πu*x)` is amplitude normalized, `‖g‖₁ = ∫ g = 1`, exactly when `N = 1/(√(2π)σ)`. -/
theorem equation_5_11 {σ : ℝ} (hσ : 0 < σ) (N u₀ x : ℝ) :
    complexGabor N σ u₀ x = ((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) *
      Complex.exp ((2 * π * u₀ * x : ℝ) * Complex.I) ∧
    (∫ y : ℝ, N * Real.exp (-y ^ 2 / (2 * σ ^ 2)) = 1 ↔ N = 1 / (√(2 * π) * σ)) :=
  ⟨rfl, integral_gaborGauss_eq_one_iff hσ N⟩

/-- **[BDeSS09b, §5.3.1]**, pp. 70–71: the other parameterization
`h(x) = g(x) exp(iξ*x) = g(x) exp(icx/σ)`, `ξ* = 2πu*` the angular frequency, `c = ξ*σ` the oscillation
parameter. -/
theorem section_5_3_1_parameters {σ : ℝ} (hσ : σ ≠ 0) (N u₀ x : ℝ) :
    complexGabor N σ u₀ x = complexGaborAngular N σ (2 * π * u₀) x ∧
      complexGaborAngular N σ (2 * π * u₀) x =
        ((N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) * Complex.exp (((2 * π * u₀ * σ) * x / σ : ℝ) * Complex.I) :=
  complexGabor_eq_angular hσ N u₀ x

/-- **[BDeSS09b, §5.3.1]**, p. 71: the transfer function of the (amplitude normalized) complex Gabor filter is
a shifted Gaussian, `H(u) = F[h](u) = (1/√(2π)) exp(−2π²σ²(u − u*)²)`. -/
theorem section_5_3_1_transfer {σ : ℝ} (hσ : 0 < σ) (u₀ u : ℝ) :
    gaborFourier (complexGabor (1 / (√(2 * π) * σ)) σ u₀) u =
      (((√(2 * π))⁻¹ * Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u - u₀) ^ 2)) : ℝ) : ℂ) :=
  gaborFourier_complexGabor_normalized hσ u₀ u

/-- **[BDeSS09b, §5.3.1]**, p. 71: in the angular frequency `ξ = 2πu`,
`H(ξ) = (1/√(2π)) exp(−σ²(ξ − ξ*)²/2)`. -/
theorem section_5_3_1_transfer_angular {σ : ℝ} (hσ : 0 < σ) (ξ₀ ξ : ℝ) :
    gaborFourier (complexGabor (1 / (√(2 * π) * σ)) σ (ξ₀ / (2 * π))) (ξ / (2 * π)) =
      (((√(2 * π))⁻¹ * Real.exp (-(σ ^ 2 * (ξ - ξ₀) ^ 2 / 2)) : ℝ) : ℂ) :=
  gaborFourier_complexGabor_angular_normalized hσ ξ₀ ξ

/-- **[BDeSS09b, §5.3.1]**, p. 71: Gabor filters are bandpass filters, the energy centered around `u*` in the
positive half of the frequency domain. -/
theorem section_5_3_1_bandpass {σ : ℝ} (hσ : 0 < σ) {N : ℝ} (hN : 0 < N) (u₀ : ℝ) :
    (∀ u, ‖gaborFourier (complexGabor N σ u₀) u‖ ≤ ‖gaborFourier (complexGabor N σ u₀) u₀‖) ∧
      (0 < u₀ → ∀ u, 0 < u → ‖gaborFourier (complexGabor N σ u₀) (-u)‖ < ‖gaborFourier (complexGabor N σ u₀) u‖) :=
  gaborFourier_complexGabor_bandpass hσ hN u₀

/-- **[BDeSS09b, §5.3.1]**, p. 71: the real Gabor filters are the real and imaginary parts of the complex one,
`h_c(x) = g(x) cos(2πu*x) = g(x) cos(cx/σ)`, `h_s(x) = g(x) sin(2πu*x) = g(x) sin(cx/σ)`. -/
theorem section_5_3_1_real {σ : ℝ} (hσ : σ ≠ 0) (N u₀ x : ℝ) :
    complexGabor N σ u₀ x = (cosGabor N σ u₀ x : ℂ) + (sinGabor N σ u₀ x : ℂ) * Complex.I ∧
      cosGabor N σ u₀ x = N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.cos ((2 * π * u₀ * σ) * x / σ) ∧
      sinGabor N σ u₀ x = N * Real.exp (-x ^ 2 / (2 * σ ^ 2)) * Real.sin ((2 * π * u₀ * σ) * x / σ) :=
  ⟨complexGabor_eq N σ u₀ x, cosGabor_sinGabor_eq hσ N u₀ x⟩

/-- **[BDeSS09b, §5.3.1]**, p. 71: the transfer function of the cosine Gabor filter,
`H_c(u) = N σ/2 [exp(−σ²2π²(u + u*)²) + exp(−σ²2π²(u − u*)²)]`. -/
theorem section_5_3_1_cos {σ : ℝ} (hσ : 0 < σ) (N u₀ u : ℝ) :
    gaborFourier (fun x => (cosGabor N σ u₀ x : ℂ)) u =
      ((N * σ / 2 * (Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u + u₀) ^ 2)) +
        Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u - u₀) ^ 2))) : ℝ) : ℂ) :=
  gaborFourier_cosGabor hσ N u₀ u

/-- **[BDeSS09b, §5.3.1]**, p. 71, as printed: the transfer function of the sine Gabor filter
`H_s(u) = N σ/2 [exp(−σ²2π²(u + u*)²) − exp(−σ²2π²(u − u*)²)]`. **False** (the factor `i` is missing;
`N = σ = u* = u = 1`), an erratum of [BDeSS06e, §5.1.2] repeated. -/
theorem section_5_3_1_sin_printed :
    ¬ ∀ N σ u₀ u : ℝ, 0 < σ →
      gaborFourier (fun x => (sinGabor N σ u₀ x : ℂ)) u =
        ((N * σ / 2 * (Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u + u₀) ^ 2)) -
          Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u - u₀) ^ 2))) : ℝ) : ℂ) :=
  gaborFourier_sinGabor_printed

/-- **[BDeSS09b, §5.3.1]**, p. 71, corrected:
`H_s(u) = i N σ/2 [exp(−σ²2π²(u + u*)²) − exp(−σ²2π²(u − u*)²)]`. -/
theorem section_5_3_1_sin {σ : ℝ} (hσ : 0 < σ) (N u₀ u : ℝ) :
    gaborFourier (fun x => (sinGabor N σ u₀ x : ℂ)) u =
      Complex.I * ((N * σ / 2 * (Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u + u₀) ^ 2)) -
        Real.exp (-(2 * π ^ 2 * σ ^ 2 * (u - u₀) ^ 2))) : ℝ) : ℂ) :=
  gaborFourier_sinGabor hσ N u₀ u

/-- **[BDeSS09b, §5.3.1]**, p. 71, as printed: in the angular frequency,
`H_s(ξ) = N σ/2 [exp(−σ²(ξ + ξ*)²/2) − exp(−σ²(ξ − ξ*)²/2)]`. **False** (the factor `i` is missing;
`N = σ = ξ* = ξ = 1`). -/
theorem section_5_3_1_sin_angular_printed :
    ¬ ∀ N σ ξ₀ ξ : ℝ, 0 < σ →
      gaborFourier (fun x => (sinGabor N σ (ξ₀ / (2 * π)) x : ℂ)) (ξ / (2 * π)) =
        ((N * σ / 2 * (Real.exp (-(σ ^ 2 * (ξ + ξ₀) ^ 2 / 2)) -
          Real.exp (-(σ ^ 2 * (ξ - ξ₀) ^ 2 / 2))) : ℝ) : ℂ) :=
  gaborFourier_sinGabor_angular_printed

/-- **[BDeSS09b, §5.3.1]**, p. 71, corrected, in the angular frequency `ξ = 2πu`:
`H_c(ξ) = N σ/2 [exp(−σ²(ξ + ξ*)²/2) + exp(−σ²(ξ − ξ*)²/2)]` and
`H_s(ξ) = i N σ/2 [exp(−σ²(ξ + ξ*)²/2) − exp(−σ²(ξ − ξ*)²/2)]`. -/
theorem section_5_3_1_angular {σ : ℝ} (hσ : 0 < σ) (N ξ₀ ξ : ℝ) :
    gaborFourier (fun x => (cosGabor N σ (ξ₀ / (2 * π)) x : ℂ)) (ξ / (2 * π)) =
        ((N * σ / 2 * (Real.exp (-(σ ^ 2 * (ξ + ξ₀) ^ 2 / 2)) + Real.exp (-(σ ^ 2 * (ξ - ξ₀) ^ 2 / 2))) : ℝ) : ℂ) ∧
      gaborFourier (fun x => (sinGabor N σ (ξ₀ / (2 * π)) x : ℂ)) (ξ / (2 * π)) =
        Complex.I * ((N * σ / 2 * (Real.exp (-(σ ^ 2 * (ξ + ξ₀) ^ 2 / 2)) -
          Real.exp (-(σ ^ 2 * (ξ - ξ₀) ^ 2 / 2))) : ℝ) : ℂ) :=
  (gaborFourier_angular hσ N ξ₀ ξ).2

/-! ## §5.3.2: quaternionic Gabor filters (p. 71) -/

/-- **[BDeSS09b, (5.12)]**, p. 71: the quaternionic Gabor filter `h^q(x) = g(x) exp(i2πu₁*x₁) exp(j2πu₂*x₂)`,
`g(x) = N exp(−(x₁² + (εx₂)²)/(2σ²))`, `ε` the aspect ratio. -/
theorem equation_5_12 (N σ ε : ℝ) (u₀ x : ℝ × ℝ) :
    quatGabor N σ ε u₀ x = ((N * Real.exp (-(x.1 ^ 2 + (ε * x.2) ^ 2) / (2 * σ ^ 2)) : ℝ) : Quaternion ℝ) *
      quatExpI (2 * π * u₀.1 * x.1) * quatExpJ (2 * π * u₀.2 * x.2) :=
  rfl

/-- **[BDeSS09b, §5.3.2]**, p. 71: in the quaternionic frequency domain these Gabor filters are shifted
Gaussians, `H^q(u) = F^q[h^q](u) = exp(−2π²σ²((u₁ − u₁*)² + (u₂ − u₂*)²/ε²))`, for the amplitude
normalized `N = ε/(2πσ²)`. -/
theorem section_5_3_2_quaternionic {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (u₀ u : ℝ × ℝ) :
    quatFourier (quatGabor (ε / (2 * π * σ ^ 2)) σ ε u₀) u =
      ((Real.exp (-(2 * π ^ 2 * σ ^ 2 * ((u.1 - u₀.1) ^ 2 + (u.2 - u₀.2) ^ 2 / ε ^ 2))) : ℝ) : Quaternion ℝ) :=
  quatFourier_quatGabor hσ hε u₀ u

/-! ## §5.3.3: the two-dimensional Clifford–Gabor filters (pp. 72–75) -/

/-- **[BDeSS09b, Definition 5.1]**, p. 72: the Clifford–Gabor filters `𝒢^±` have the impulse response
`h^±(x) = g(x) exp(±(x ∧ ξ*)) = g(x) cos(x₁ξ₂* − x₂ξ₁*) ± e₁₂ g(x) sin(x₁ξ₂* − x₂ξ₁*)`, with
`g(x) = 1/(2πσ²) exp(−|x|²/(2σ²))`. -/
theorem definition_5_1 {s : ℝ} (hs : s = 1 ∨ s = -1) (ξ₀ : EuclideanSpace ℝ (Fin 2)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    cliffordGaborFilter s ξ₀ σ x = (gaussDensityPlane σ x : ℂ) • cliffordC 2 (planeExp (s * wedge12 x ξ₀)) ∧
      cliffordGaborFilter s ξ₀ σ x =
        ((gaussDensityPlane σ x * Real.cos (x 0 * ξ₀ 1 - x 1 * ξ₀ 0) : ℝ) : ℂ) • cliffordC 2 1 +
          ((s * gaussDensityPlane σ x * Real.sin (x 0 * ξ₀ 1 - x 1 * ξ₀ 0) : ℝ) : ℂ) • cliffordC 2 bivector12 ∧
      gaussDensityPlane σ x = (2 * π * σ ^ 2)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) :=
  ⟨rfl, cliffordGaborFilter_eq_cos_sin hs ξ₀ σ x, rfl⟩

/-- **[BDeSS09b, Proposition 5.1]**, p. 72: both Clifford–Gabor filters have the transfer function
`H^±(ξ) = F_{H±}[h^±](ξ) = (1/2π) exp(−σ²/2 |ξ − ξ*|²)`. -/
theorem proposition_5_1 {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (ξ₀ ξ : EuclideanSpace ℝ (Fin 2)) :
    planeCliffordFourier s (cliffordGaborFilter s ξ₀ σ) ξ =
      (((2 * π)⁻¹ * Real.exp (-(σ ^ 2 / 2 * ‖ξ - ξ₀‖ ^ 2)) : ℝ) : ℂ) • cliffordC 2 1 :=
  planeCliffordFourier_cliffordGaborFilter hσ hs ξ₀ ξ

/-- **[BDeSS09b, proof of Proposition 5.1]**, p. 72, the modulation theorem (Proposition 4.9 (iv)):
`F_{H±}[exp(x ∧ (±ξ*)) g(x)](ξ) = F_{H±}[g](ξ − ξ*)`. -/
theorem proposition_5_1_proof_modulation {s : ℝ} (hss : s * s = 1) (ξ₀ : EuclideanSpace ℝ (Fin 2)) (σ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    planeCliffordFourier s (cliffordGaborFilter s ξ₀ σ) ξ =
      planeCliffordFourier s (fun x => ((gaussDensityPlane σ x : ℝ) : ℂ) • cliffordC 2 1) (ξ - ξ₀) := by
  rw [funext (cliffordGaborFilter_eq s ξ₀ σ), planeCliffordFourier_modulation hss, smul_smul, hss, one_smul]

/-- **[BDeSS09b, proof of Proposition 5.1]**, p. 72: `F_{H±}[g] = F[g]`, "since the Gaussian `g` is a radial
function". -/
theorem proposition_5_1_proof_radial {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    planeCliffordFourier s (fun x => ((gaussDensityPlane σ x : ℝ) : ℂ) • cliffordC 2 1) ξ =
      unitaryFourierIntegral (fun x => ((gaussDensityPlane σ x : ℝ) : ℂ) • cliffordC 2 1) ξ :=
  planeCliffordFourier_of_isRadial ((integrable_gaussDensityPlane hσ).smul_const _)
    (isRadial_gaussDensityPlane σ _) hs ξ

/-- **[BDeSS09b, proof of Proposition 5.1]**, p. 72: `F[g](ξ) = (1/2π) exp(−σ²|ξ|²/2)`. -/
theorem proposition_5_1_proof_gauss {σ : ℝ} (hσ : σ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) :
    unitaryFourierIntegral (fun x : EuclideanSpace ℝ (Fin 2) => ((gaussDensityPlane σ x : ℝ) : ℂ)) ξ =
      (((2 * π)⁻¹ * Real.exp (-(σ ^ 2 / 2 * ‖ξ‖ ^ 2)) : ℝ) : ℂ) :=
  unitaryFourierIntegral_gaussianDensity hσ ξ

/-- **[BDeSS09b, §5.3.3]**, p. 72: the transfer functions are shifted Gaussians, so the Clifford–Gabor filters
are bandpass filters (the modulus of `H^±` is largest at `ξ*`). -/
theorem section_5_3_3_bandpass {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (ξ₀ ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖planeCliffordFourier s (cliffordGaborFilter s ξ₀ σ) ξ‖ ≤ ‖planeCliffordFourier s (cliffordGaborFilter s ξ₀ σ) ξ₀‖ ∧
      ‖planeCliffordFourier s (cliffordGaborFilter s ξ₀ σ) ξ₀‖ = (2 * π)⁻¹ :=
  norm_planeCliffordFourier_cliffordGaborFilter_le hσ hs ξ₀ ξ

/-- **[BDeSS09b, Remark 5.2]**, p. 72: `F_{H±}[h^∓](ξ) = (1/2π) exp(−σ²/2 |ξ + ξ*|²)`. -/
theorem remark_5_2 {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (ξ₀ ξ : EuclideanSpace ℝ (Fin 2)) :
    planeCliffordFourier s (cliffordGaborFilter (-s) ξ₀ σ) ξ =
      (((2 * π)⁻¹ * Real.exp (-(σ ^ 2 / 2 * ‖ξ + ξ₀‖ ^ 2)) : ℝ) : ℂ) • cliffordC 2 1 :=
  planeCliffordFourier_cliffordGaborFilter_neg hσ hs ξ₀ ξ

/-- **[BDeSS09b, §5.3.3]**, p. 73: `h^±(x) = P⁺ h(∓e₁₂x) + P⁻ h(±e₁₂x)`, with
`h(x₁, x₂) = g(x) exp(i(ξ₁*x₁ + ξ₂*x₂))` the classical two-dimensional Gabor filter with a symmetric Gaussian
(`e₁₂x` the point `(−x₂, x₁)`). -/
theorem section_5_3_3_complex {σ : ℝ} (ξ₀ x : EuclideanSpace ℝ (Fin 2)) :
    planeGabor σ ξ₀ x = ((gaussDensityPlane σ x : ℝ) : ℂ) * Complex.exp ((⟪ξ₀, x⟫ : ℝ) * Complex.I) ∧
      cliffordGaborFilter 1 ξ₀ σ x =
        cliffordCoordMul idemPlus (planeGabor σ ξ₀ (-quarterTurn x) • cliffordC 2 1) +
          cliffordCoordMul idemMinus (planeGabor σ ξ₀ (quarterTurn x) • cliffordC 2 1) ∧
      cliffordGaborFilter (-1) ξ₀ σ x =
        cliffordCoordMul idemPlus (planeGabor σ ξ₀ (quarterTurn x) • cliffordC 2 1) +
          cliffordCoordMul idemMinus (planeGabor σ ξ₀ (-quarterTurn x) • cliffordC 2 1) :=
  ⟨rfl, cliffordGaborFilter_plus_eq_planeGabor σ ξ₀ x, cliffordGaborFilter_minus_eq_planeGabor σ ξ₀ x⟩

/-- **[BDeSS09b, §5.3.3]**, p. 73: in terms of the one-dimensional Gabor filters `h^{ξ*}(x) = g(x) exp(iξ*x)`,
`h⁺(x) = P⁺ h^{−ξ₂*}(x₁) h^{ξ₁*}(x₂) + P⁻ h^{ξ₂*}(x₁) h^{−ξ₁*}(x₂)`, "and a similar result for `G⁻`". -/
theorem section_5_3_3_one_dimensional {σ : ℝ} (hσ : 0 < σ) (ξ₀ x : EuclideanSpace ℝ (Fin 2)) :
    cliffordGaborFilter 1 ξ₀ σ x =
        cliffordCoordMul idemPlus ((complexGaborAngular (1 / (√(2 * π) * σ)) σ (-ξ₀ 1) (x 0) *
          complexGaborAngular (1 / (√(2 * π) * σ)) σ (ξ₀ 0) (x 1)) • cliffordC 2 1) +
        cliffordCoordMul idemMinus ((complexGaborAngular (1 / (√(2 * π) * σ)) σ (ξ₀ 1) (x 0) *
          complexGaborAngular (1 / (√(2 * π) * σ)) σ (-ξ₀ 0) (x 1)) • cliffordC 2 1) ∧
      cliffordGaborFilter (-1) ξ₀ σ x =
        cliffordCoordMul idemPlus ((complexGaborAngular (1 / (√(2 * π) * σ)) σ (ξ₀ 1) (x 0) *
          complexGaborAngular (1 / (√(2 * π) * σ)) σ (-ξ₀ 0) (x 1)) • cliffordC 2 1) +
        cliffordCoordMul idemMinus ((complexGaborAngular (1 / (√(2 * π) * σ)) σ (-ξ₀ 1) (x 0) *
          complexGaborAngular (1 / (√(2 * π) * σ)) σ (ξ₀ 0) (x 1)) • cliffordC 2 1) :=
  cliffordGaborFilter_eq_prod hσ ξ₀ x

/-- **[BDeSS09b, §5.3.3]**, p. 73: the Gabor filters of Ebling and Scheuermann with a symmetric Gaussian,
`h^e(x) = g(x) exp(e₁₂(ξ₁*x₁ + ξ₂*x₂)) = h^±(∓e₁₂x)`. -/
theorem section_5_3_3_ebling (σ : ℝ) (ξ₀ x : EuclideanSpace ℝ (Fin 2)) :
    ((gaussDensityPlane σ x : ℝ) : ℂ) • cliffordC 2 (planeExp ⟪ξ₀, x⟫) = cliffordGaborFilter 1 ξ₀ σ (-quarterTurn x) ∧
      ((gaussDensityPlane σ x : ℝ) : ℂ) • cliffordC 2 (planeExp ⟪ξ₀, x⟫) =
        cliffordGaborFilter (-1) ξ₀ σ (quarterTurn x) :=
  eblingScheuermannGabor_eq σ ξ₀ x

/-- **[BDeSS09b, (5.13)]**, p. 73: the uncertainty principle `Δx Δξ ≥ 1/2` for a one-dimensional
complex-valued signal (a nonzero Schwartz function). -/
theorem equation_5_13 (f : SchwartzMap ℝ ℂ) (hf : f ≠ 0) :
    1 / 2 ≤ √(spreadSq f 1 0) * √(spreadSq (unitaryFourier ℝ ℂ f) 1 0) :=
  half_le_sqrt_spreadSq_mul f hf (by simp)

/-- **[BDeSS09b, §5.3.3]**, p. 74: the complex Gabor filters minimize (5.13), `Δx Δξ = 1/2`, with the
bandwidth taken about the mean frequency `ξ*`; with the second moment about `0` the product exceeds `1/2`
for `ξ* ≠ 0`. -/
theorem section_5_3_3_gabor_minimize {σ : ℝ} (hσ : 0 < σ) {N : ℝ} (hN : N ≠ 0) (ξ₀ : ℝ) :
    √(spreadSq (complexGaborAngular N σ ξ₀) 1 0) *
        √(spreadSq (unitaryFourierIntegral (complexGaborAngular N σ ξ₀)) 1 ξ₀) = 1 / 2 ∧
      (ξ₀ ≠ 0 → 1 / 2 < √(spreadSq (complexGaborAngular N σ ξ₀) 1 0) *
        √(spreadSq (unitaryFourierIntegral (complexGaborAngular N σ ξ₀)) 1 0)) :=
  complexGaborAngular_joint_localization hσ hN ξ₀

/-- **[BDeSS09b, (5.14)]**, p. 74: Daugman's uncertainty relation `Δx₁ Δx₂ Δξ₁ Δξ₂ ≥ 1/4` for a
two-dimensional complex-valued signal. -/
theorem equation_5_14 (f : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ) (hf : f ≠ 0) :
    1 / 4 ≤ √(spreadSq f (EuclideanSpace.single 0 1) 0) * √(spreadSq f (EuclideanSpace.single 1 1) 0) *
      √(spreadSq (unitaryFourier _ ℂ f) (EuclideanSpace.single 0 1) 0) *
        √(spreadSq (unitaryFourier _ ℂ f) (EuclideanSpace.single 1 1) 0) :=
  quarter_le_sqrt_spreadSq_plane f hf

/-- **[BDeSS09b, §5.3.3]**, p. 74: two-dimensional complex Gabor filters achieve the minimum product of
uncertainties, `Δx₁ Δx₂ Δξ₁ Δξ₂ = 1/4` (the bandwidths about the mean frequencies). -/
theorem section_5_3_3_gabor_plane {σ : ℝ} (hσ : σ ≠ 0) (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    √(spreadSq (planeGabor σ ξ₀) (EuclideanSpace.single 0 1) 0) *
        √(spreadSq (planeGabor σ ξ₀) (EuclideanSpace.single 1 1) 0) *
        √(spreadSq (unitaryFourierIntegral (planeGabor σ ξ₀)) (EuclideanSpace.single 0 1) (ξ₀ 0)) *
        √(spreadSq (unitaryFourierIntegral (planeGabor σ ξ₀)) (EuclideanSpace.single 1 1) (ξ₀ 1)) = 1 / 4 :=
  planeGabor_joint_localization hσ ξ₀

/-- **[BDeSS09b, §5.3.3]**, p. 74: the energy distribution of a `ℂ₂`-valued signal,
`|f(x)|² = [f(x) f†(x)]₀ = |f₀(x)|² + |f₁(x)|² + |f₂(x)|² + |f₁₂(x)|²`. -/
theorem section_5_3_3_energy (v : CliffordCoordVec 2) :
    ((‖v‖ ^ 2 : ℝ) : ℂ) = cliffordCoordMul v (cliffordDagger 2 v) ∅ :=
  norm_sq_eq_mul_dagger v

/-- **[BDeSS09b, §5.3.3]**, p. 74: "the uncertainty relation for two-dimensional Clifford algebra-valued
signals is identical to Daugman's relation (5.14)", the bandwidths taken with `F_{H±}`. -/
theorem section_5_3_3_clifford {s : ℝ} (hs : s = 1 ∨ s = -1) (f : CliffordSchwartz 2) (hf : f ≠ 0) :
    1 / 4 ≤ √(spreadSq (⇑f) (EuclideanSpace.single 0 1) 0) * √(spreadSq (⇑f) (EuclideanSpace.single 1 1) 0) *
      √(spreadSq (planeCliffordFourier s f) (EuclideanSpace.single 0 1) 0) *
        √(spreadSq (planeCliffordFourier s f) (EuclideanSpace.single 1 1) 0) :=
  quarter_le_sqrt_spreadSq_planeCliffordFourier hs f hf

/-- **[BDeSS09b, §5.3.3]**, p. 74: `(exp(±(x ∧ ξ*)))† = exp(∓(x ∧ ξ*))`. -/
theorem section_5_3_3_dagger (t : ℝ) : cliffordDagger 2 (cliffordC 2 (planeExp t)) = cliffordC 2 (planeExp (-t)) :=
  cliffordDagger_cliffordC_planeExp t

/-- **[BDeSS09b, §5.3.3]**, p. 74: `|h^±(x)|² = [g(x) exp(±(x ∧ ξ*)) g(x) exp(∓(x ∧ ξ*))]₀ = [(g(x))²]₀
= exp(−|x|²/σ²)/(4π²σ⁴)`. -/
theorem section_5_3_3_gabor_energy {s : ℝ} (ξ₀ : EuclideanSpace ℝ (Fin 2)) (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    cliffordCoordMul (cliffordGaborFilter s ξ₀ σ x) (cliffordDagger 2 (cliffordGaborFilter s ξ₀ σ x)) =
        ((gaussDensityPlane σ x ^ 2 : ℝ) : ℂ) • cliffordC 2 1 ∧
      ‖cliffordGaborFilter s ξ₀ σ x‖ ^ 2 = gaussDensityPlane σ x ^ 2 ∧
      gaussDensityPlane σ x ^ 2 = (4 * π ^ 2 * σ ^ 4)⁻¹ * Real.exp (-‖x‖ ^ 2 / σ ^ 2) :=
  ⟨cliffordGaborFilter_mul_dagger ξ₀ σ x, norm_cliffordGaborFilter_sq ξ₀ σ x⟩

/-- **[BDeSS09b, §5.3.3]**, p. 74: for `𝒢^±`,
`(Δx₁)² = ∫ x₁² exp(−|x|²/σ²) dV(x)/∫ exp(−|x|²/σ²) dV(x) = σ²/2`, and likewise `(Δx₂)²`. -/
theorem section_5_3_3_spread_x {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (ξ₀ : EuclideanSpace ℝ (Fin 2))
    (j : Fin 2) : spreadSq (cliffordGaborFilter s ξ₀ σ) (EuclideanSpace.single j 1) 0 = σ ^ 2 / 2 :=
  (spreadSq_cliffordGaborFilter hσ hs ξ₀ j).1

/-- **[BDeSS09b, §5.3.3]**, p. 74: `|F_{H±}[h^±](ξ)|² = exp(−σ²|ξ − ξ*|²)/(4π²)`. -/
theorem section_5_3_3_fourier_sq {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (ξ₀ ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖planeCliffordFourier s (cliffordGaborFilter s ξ₀ σ) ξ‖ ^ 2 =
      ((2 * π)⁻¹) ^ 2 * Real.exp (-(σ ^ 2) * ‖ξ - ξ₀‖ ^ 2) :=
  norm_planeCliffordFourier_cliffordGaborFilter_sq hσ hs ξ₀ ξ

/-- **[BDeSS09b, §5.3.3]**, p. 75, as printed: `(Δξ₁)² = ∫ ξ₁² exp(−σ²|ξ − ξ*|²) dV(ξ)/∫ exp(−σ²|ξ − ξ*|²) dV(ξ)
= 1/(2σ²)` for the Clifford–Gabor filters. **False** (`σ = 1`, `ξ* = e₁`: the quotient is `3/2`), an erratum
of [BDeSS06e, §5.3.3] repeated. -/
theorem section_5_3_3_spread_printed :
    ¬ ∀ (σ : ℝ), 0 < σ → ∀ ξ₀ : EuclideanSpace ℝ (Fin 2),
      spreadSq (planeCliffordFourier 1 (cliffordGaborFilter 1 ξ₀ σ)) (EuclideanSpace.single 0 1) 0 = 1 / (2 * σ ^ 2) :=
  spreadSq_cliffordGaborFilter_printed

/-- **[BDeSS09b, §5.3.3]**, pp. 74–75, corrected: for `𝒢^±`, `(Δxⱼ)² = σ²/2`; the mean frequency is `ξⱼ*`,
`(Δξⱼ)² = 1/(2σ²)` about it, and the printed quotient (about `0`) is `1/(2σ²) + ξⱼ*²`. -/
theorem section_5_3_3_spreads {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (ξ₀ : EuclideanSpace ℝ (Fin 2))
    (j : Fin 2) :
    spreadSq (cliffordGaborFilter s ξ₀ σ) (EuclideanSpace.single j 1) 0 = σ ^ 2 / 2 ∧
      (∫ ξ, ξ j * ‖planeCliffordFourier s (cliffordGaborFilter s ξ₀ σ) ξ‖ ^ 2) /
          (∫ ξ, ‖planeCliffordFourier s (cliffordGaborFilter s ξ₀ σ) ξ‖ ^ 2) = ξ₀ j ∧
      spreadSq (planeCliffordFourier s (cliffordGaborFilter s ξ₀ σ)) (EuclideanSpace.single j 1) (ξ₀ j) =
        1 / (2 * σ ^ 2) ∧
      spreadSq (planeCliffordFourier s (cliffordGaborFilter s ξ₀ σ)) (EuclideanSpace.single j 1) 0 =
        1 / (2 * σ ^ 2) + ξ₀ j ^ 2 :=
  spreadSq_cliffordGaborFilter hσ hs ξ₀ j

/-- **[BDeSS09b, §5.3.3]**, p. 75, corrected: `Δx₁ = Δx₂ = σ/√2`, `Δξ₁ = Δξ₂ = 1/(√2σ)` (about the mean
frequencies), so `Δx₁ Δx₂ Δξ₁ Δξ₂ = 1/4`: the Clifford–Gabor filters are jointly optimally localized. -/
theorem section_5_3_3_joint {σ : ℝ} (hσ : σ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (ξ₀ : EuclideanSpace ℝ (Fin 2)) :
    √(spreadSq (cliffordGaborFilter s ξ₀ σ) (EuclideanSpace.single 0 1) 0) *
        √(spreadSq (cliffordGaborFilter s ξ₀ σ) (EuclideanSpace.single 1 1) 0) *
        √(spreadSq (planeCliffordFourier s (cliffordGaborFilter s ξ₀ σ)) (EuclideanSpace.single 0 1) (ξ₀ 0)) *
        √(spreadSq (planeCliffordFourier s (cliffordGaborFilter s ξ₀ σ)) (EuclideanSpace.single 1 1) (ξ₀ 1)) =
      1 / 4 :=
  cliffordGaborFilter_joint_localization hσ hs ξ₀

end PartE

section PartF

  open Finset Polynomial
  open scoped Nat


/-! ## Chapter 6: the cylindrical Fourier transform -/

/-! ### §6.1: definition -/

/-- **[BDeSS09b, Definition 6.1]**, p. 76: the kernel `exp(x ∧ ξ) = ∑_r (x ∧ ξ)^r/r!`. -/
theorem definition_6_1 {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun r : ℕ => cliffordC m ((r.factorial : ℝ)⁻¹ • euclideanWedge x ξ ^ r))
      (cliffordC m (cylKernelR x ξ)) :=
  hasSum_cylKernelR x ξ

/-- **[BDeSS09b, Definition 6.1]**, p. 76:
`𝓕_cyl[f](ξ) = (2π)^{−m/2} ∫_{ℝᵐ} exp(x ∧ ξ) f(x) dV(x)`. -/
theorem definition_6_1_transform {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m f ξ = fourierBesselConst m • ∫ x, cliffordMulC (cylKernelR x ξ) (f x) :=
  cylFourier_eq f ξ

/-- **[BDeSS09b, Remark 6.1]**, p. 76: in dimension two the Clifford–Fourier transform and the
cylindrical Fourier transform coincide, `𝓕_{𝓗^±}[f](ξ) = 𝓕_cyl[f](∓ξ)`. -/
theorem remark_6_1 (f : EuclideanSpace ℝ (Fin 2) → CliffordCoordVec 2)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    planeCliffordFourier 1 f ξ = cylFourier 2 f (-ξ) ∧
      planeCliffordFourier (-1) f ξ = cylFourier 2 f ξ :=
  planeCliffordFourier_eq_cylFourier f ξ

/-- **[BDeSS09b, Lemma 6.1]**, p. 76: `(x ∧ t)² = −|x ∧ t|² = ⟨x, t⟩² − |x|²|t|²`. -/
theorem lemma_6_1 {m : ℕ} (x t : EuclideanSpace ℝ (Fin m)) :
    euclideanWedge x t * euclideanWedge x t = algebraMap ℝ _ (-(wedgeNorm x t ^ 2)) ∧
      -(wedgeNorm x t ^ 2) = ⟪x, t⟫ ^ 2 - ‖x‖ ^ 2 * ‖t‖ ^ 2 :=
  euclideanWedge_mul_self_eq_neg_wedgeNorm_sq x t

/-- **[BDeSS09b, Lemma 6.1, proof]**, p. 76: by definition of the Clifford norm,
`|x ∧ t|² = [(x ∧ t)†(x ∧ t)]₀`. -/
theorem lemma_6_1_norm {m : ℕ} (x t : EuclideanSpace ℝ (Fin m)) :
    cliffordCoordMul (cliffordDagger m (cliffordC m (euclideanWedge x t)))
        (cliffordC m (euclideanWedge x t)) ∅ = ((wedgeNorm x t ^ 2 : ℝ) : ℂ) :=
  cliffordDagger_mul_self_euclideanWedge x t

/-- **[BDeSS09b, Lemma 6.1, proof]**, p. 76: `x ∧ t = x ∧ t⊥` for `t⊥ = t − c x`. -/
theorem lemma_6_1_perp {m : ℕ} (x t : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    euclideanWedge x (t - c • x) = euclideanWedge x t :=
  euclideanWedge_sub_smul_self x t c

/-- **[BDeSS09b, Lemma 6.1, proof]**, p. 76: `x ∧ t⊥ = x t⊥` for `t⊥` perpendicular to `x`. -/
theorem lemma_6_1_perp_mul {m : ℕ} {x t : EuclideanSpace ℝ (Fin m)} (h : ⟪x, t⟫ = 0) :
    euclideanWedge x t = euclideanVec x * euclideanVec t :=
  euclideanWedge_eq_mul_of_inner_eq_zero h

/-- **[BDeSS09b, Proposition 6.1]**, p. 77: `exp(x ∧ ξ) = cos(|x ∧ ξ|) + x ∧ ξ sinc(|x ∧ ξ|)`. -/
theorem proposition_6_1 {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    cylKernelR x ξ = Real.cos (wedgeNorm x ξ) • (1 : EuclideanCliffordAlgebra m) +
      Real.sinc (wedgeNorm x ξ) • euclideanWedge x ξ :=
  cylKernelR_eq_cos_sinc x ξ

/-- **[BDeSS09b, Proposition 6.1]**, p. 77: `exp(x ∧ ξ) = cos(|x ∧ ξ|) + I sin(|x ∧ ξ|)` with
`I = (x ∧ ξ)/|x ∧ ξ|` (where `x ∧ ξ ≠ 0`). -/
theorem proposition_6_1_unit {m : ℕ} {x ξ : EuclideanSpace ℝ (Fin m)} (h : wedgeNorm x ξ ≠ 0) :
    cylKernelR x ξ = Real.cos (wedgeNorm x ξ) • (1 : EuclideanCliffordAlgebra m) +
      Real.sin (wedgeNorm x ξ) • ((wedgeNorm x ξ)⁻¹ • euclideanWedge x ξ) :=
  cylKernelR_eq_cos_add_sin_smul h

/-- **[BDeSS09b, Proposition 6.1, proof]**, p. 77: `(x ∧ ξ)² = −|x ∧ ξ|²` and the even and odd
parts of the series are the series of `cos|x ∧ ξ|` and `sinc|x ∧ ξ|`. -/
theorem proposition_6_1_proof {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    euclideanWedge x ξ * euclideanWedge x ξ = algebraMap ℝ _ (-(wedgeNorm x ξ ^ 2)) ∧
      HasSum (fun ℓ : ℕ => (-1) ^ ℓ * wedgeNorm x ξ ^ (2 * ℓ) / (2 * ℓ).factorial)
        (Real.cos (wedgeNorm x ξ)) ∧
      HasSum (fun ℓ : ℕ => (-1) ^ ℓ * wedgeNorm x ξ ^ (2 * ℓ) / (2 * ℓ + 1).factorial)
        (Real.sinc (wedgeNorm x ξ)) :=
  cylKernelR_even_odd x ξ

/-- **[BDeSS09b, Remark 6.2 (1)]**, p. 77: the cylindrical Fourier kernel is parabivector-valued,
`exp(x ∧ ξ) = cos|x ∧ ξ| + sinc|x ∧ ξ| ∑_{i<j} (xᵢξⱼ − xⱼξᵢ) eᵢeⱼ`. -/
theorem remark_6_2_i {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    cylKernelR x ξ = Real.cos (wedgeNorm x ξ) • (1 : EuclideanCliffordAlgebra m) +
      Real.sinc (wedgeNorm x ξ) • ∑ i, ∑ j, (if i < j then (x i * ξ j - x j * ξ i) else 0) •
        euclideanCliffordMonomial m {i, j} :=
  cylKernelR_eq_cos_add_sum_monomial x ξ

/-- **[BDeSS09b, Remark 6.2 (2)]**, p. 77: `I = (x ∧ ξ)/|x ∧ ξ|` satisfies `I² = −1`. -/
theorem remark_6_2_ii {m : ℕ} {x ξ : EuclideanSpace ℝ (Fin m)} (h : wedgeNorm x ξ ≠ 0) :
    ((wedgeNorm x ξ)⁻¹ • euclideanWedge x ξ) * ((wedgeNorm x ξ)⁻¹ • euclideanWedge x ξ) = -1 :=
  wedgeUnit_mul_self h

/-- **[BDeSS09b, §6.1]**, p. 78: `|x ∧ ξ|² = |x|²|ξ|² − ⟨x, ξ⟩² = |x|²|ξ|² sin²(x, ξ)`, the phase
`|x ∧ ξ| = |x||ξ| sin(x, ξ)`. -/
theorem section_6_1_phase {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    wedgeNorm x ξ = ‖x‖ * ‖ξ‖ * Real.sin (InnerProductGeometry.angle x ξ) :=
  wedgeNorm_eq_norm_mul_sin_angle x ξ

/-- **[BDeSS09b, §6.1, Figure 6.1]**, p. 78: for fixed `ξ` the phase `|x ∧ ξ|` is constant on the
co-axial cylinders w.r.t. `ξ`: `|x ∧ ξ| = |ξ| dist(x, ℝξ)`. -/
theorem section_6_1_cylinder {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    wedgeNorm x ξ = ‖ξ‖ * ‖x - (⟪x, ξ⟫ / ‖ξ‖ ^ 2) • ξ‖ :=
  wedgeNorm_eq_norm_mul_norm_sub x ξ

/-- **[BDeSS09b, §6.1, Figure 6.2]**, p. 78: the classical phase `⟨x, ξ⟩ = |x||ξ| cos(x, ξ)`,
constant on the planes perpendicular to `ξ`. -/
theorem section_6_1_planes {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    Real.cos (InnerProductGeometry.angle x ξ) * (‖x‖ * ‖ξ‖) = ⟪x, ξ⟫ :=
  InnerProductGeometry.cos_angle_mul_norm_mul_norm x ξ

/-! ### §6.2: properties -/

/-- **[BDeSS09b, Theorem 6.1]**, p. 78: for `f ∈ L₁(ℝᵐ)`, `𝓕_cyl[f] ∈ L_∞ ∩ C₀(ℝᵐ)` and
`‖𝓕_cyl[f]‖_∞ ≤ 2(2/π)^{m/2} ‖f‖₁`. -/
theorem theorem_6_1 {m : ℕ} (hm : 2 ≤ m) {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf : Integrable f) :
    MemLp (cylFourier m f) ⊤ volume ∧ Continuous (cylFourier m f) ∧
      Tendsto (cylFourier m f) (cocompact _) (𝓝 0) ∧
      ∀ ξ, ‖cylFourier m f ξ‖ ≤ 2 * (2 / π) ^ ((m : ℝ) / 2) * ∫ x, ‖f x‖ :=
  cylFourier_integrable hm hf

/-- **[BDeSS09b, Theorem 6.1, proof]**, p. 78, through Proposition 6.1:
`|exp(x ∧ ξ)| ≤ |cos|x ∧ ξ|| + |sin|x ∧ ξ|| ≤ 2`. -/
theorem theorem_6_1_proof {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    ‖cliffordC m (cylKernelR x ξ)‖ ≤ |Real.cos (wedgeNorm x ξ)| + |Real.sin (wedgeNorm x ξ)| ∧
      |Real.cos (wedgeNorm x ξ)| + |Real.sin (wedgeNorm x ξ)| ≤ 2 :=
  norm_cliffordC_cylKernelR_le x ξ

/-- **[BDeSS09b, Proposition 6.2 (i)]**, p. 78, the linearity:
`𝓕_cyl[fλ + gμ] = 𝓕_cyl[f] λ + 𝓕_cyl[g] μ`, `λ, μ ∈ ℂ_m`. -/
theorem proposition_6_2_i {m : ℕ} {f g : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf : Integrable f)
    (hg : Integrable g) (lam mu : CliffordCoordVec m) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x => cliffordCoordMul (f x) lam + cliffordCoordMul (g x) mu) ξ =
      cliffordCoordMul (cylFourier m f ξ) lam + cliffordCoordMul (cylFourier m g ξ) mu :=
  cylFourier_add_mul_right hf hg lam mu ξ

/-- **[BDeSS09b, Proposition 6.2 (ii)]**, p. 78, the reflection:
`𝓕_cyl[f(−x)](ξ) = 𝓕_cyl[f(x)](−ξ)`. -/
theorem proposition_6_2_ii {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x => f (-x)) ξ = cylFourier m f (-ξ) :=
  cylFourier_comp_neg f ξ

/-- **[BDeSS09b, Proposition 6.2 (iii)]**, p. 79, the Hermitean conjugation:
`(𝓕_cyl[f](ξ))† = (2π)^{−m/2} ∫ f†(x) exp(ξ ∧ x) dV(x)`. -/
theorem proposition_6_2_iii {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf : Integrable f)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cliffordDagger m (cylFourier m f ξ) = fourierBesselConst m •
      ∫ x, cliffordCoordMul (cliffordDagger m (f x)) (cliffordC m (cylKernelR ξ x)) :=
  cliffordDagger_cylFourier hf ξ

/-- **[BDeSS09b, Proposition 6.2 (iii), proof]**, p. 79: `(x ∧ ξ)† = ξ ∧ x`, whence
`exp(x ∧ ξ)† = exp(ξ ∧ x)`. -/
theorem proposition_6_2_iii_proof {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    cliffordDagger m (cliffordC m (cylKernelR x ξ)) = cliffordC m (cylKernelR ξ x) :=
  cliffordDagger_cliffordC_cylKernelR x ξ

/-- **[BDeSS09b, Proposition 6.2 (iv)]**, p. 79, the change of scale:
`𝓕_cyl[f(ax)](ξ) = a^{−m} 𝓕_cyl[f(x)](ξ/a)`, `a > 0`. -/
theorem proposition_6_2_iv {m : ℕ} {a : ℝ} (ha : 0 < a) (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x => f (a • x)) ξ = (a ^ m)⁻¹ • cylFourier m f (a⁻¹ • ξ) :=
  cylFourier_comp_smul ha f ξ

/-- **[BDeSS09b, Proposition 6.2 (v)]**, p. 79, the differentiation rule:
`𝓕_cyl[∂ₓf](ξ) = −ξ 𝓕_cyl[f](−ξ) + (2 − m)(2π)^{−m/2} ξ ∫ sinc|x ∧ ξ| f(x) dV(x)`. -/
theorem proposition_6_2_v {m : ℕ} (f : CliffordSchwartz m) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m ((schwartzDiracWeyl m).dirac f) ξ =
      -cliffordMulC (euclideanVec ξ) (cylFourier m f (-ξ)) +
        (((2 : ℝ) - m) * fourierBesselConst m) •
          cliffordMulC (euclideanVec ξ) (∫ x, Real.sinc (wedgeNorm x ξ) • f x) :=
  cylFourier_dirac f ξ

/-- **[BDeSS09b, Proposition 6.2 (vi)]**, p. 79, the multiplication rule:
`𝓕_cyl[x f](ξ) = −∂_ξ 𝓕_cyl[f](−ξ) + (2 − m)(2π)^{−m/2} ∫ sinc|x ∧ ξ| x f(x) dV(x)`. -/
theorem proposition_6_2_vi {m : ℕ} (f : CliffordSchwartz m) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m ((schwartzDiracWeyl m).pos f) ξ =
      -(smoothDiracWeylC m).dirac (smoothReflectC (cylFourierC f)) ξ +
        (((2 : ℝ) - m) * fourierBesselConst m) •
          ∫ x, Real.sinc (wedgeNorm x ξ) • cliffordMulC (euclideanVec x) (f x) :=
  cylFourier_pos f ξ

/-- **[BDeSS09b, Proposition 6.2 (vii)]**, p. 79, the transfer formula:
`∫ (𝓕_cyl[f](ξ))† g(ξ) dV(ξ) = ∫ f†(ξ) 𝓕_cyl[g](ξ) dV(ξ)`. -/
theorem proposition_6_2_vii {m : ℕ} {f g : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf : Integrable f)
    (hg : Integrable g) :
    ∫ ξ, cliffordCoordMul (cliffordDagger m (cylFourier m f ξ)) (g ξ) =
      ∫ ξ, cliffordCoordMul (cliffordDagger m (f ξ)) (cylFourier m g ξ) :=
  integral_dagger_cylFourier_mul hf hg

/-- **[BDeSS09b, Proposition 6.2 (viii)]**, p. 79, the rotation rule:
`𝓕_cyl[f(s̄ x s)](ξ) = s 𝓕_cyl[s̄ f(x)](s̄ ξ s)`, `s ∈ Spin(m)`. -/
theorem proposition_6_2_viii {m : ℕ} (s : spinGroup (euclideanQuadraticForm m))
    (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x => f (spinSandwich (star s) x)) ξ =
      cliffordMulC (s : EuclideanCliffordAlgebra m)
        (cylFourier m (fun x => cliffordMulC (star (s : EuclideanCliffordAlgebra m)) (f x))
          (spinSandwich (star s) ξ)) ∧
    ∀ x : EuclideanSpace ℝ (Fin m), euclideanVec (spinSandwich (star s) x) =
      star (s : EuclideanCliffordAlgebra m) * euclideanVec x * s :=
  cylFourier_comp_spinSandwich_star s f ξ

/-- **[BDeSS09b, (6.2)]**, p. 80: `∂ₓ[x ∧ ξ] = (1 − m) ξ`. -/
theorem equation_6_2 {m : ℕ} (ξ x : EuclideanSpace ℝ (Fin m)) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => cliffordC m (euclideanWedge y ξ)) x (unitVec j)) =
      cliffordC m ((1 - (m : ℝ)) • euclideanVec ξ) :=
  sum_cliffordMulC_fderiv_euclideanWedge ξ x

/-- **[BDeSS09b, §6.2, proof of (v)]**, p. 80: `∂ₓ[|x ∧ ξ|²] = 2x|ξ|² − 2⟨x, ξ⟩ξ
= −2ξ(ξx + ⟨x, ξ⟩) = −2ξ(ξ ∧ x) = 2ξ(x ∧ ξ)`. -/
theorem section_6_2_wedge_norm_sq {m : ℕ} (ξ x : EuclideanSpace ℝ (Fin m)) :
    ∑ j, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => wedgeNormSq y ξ) x (unitVec j) •
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      (2 * ‖ξ‖ ^ 2) • euclideanVec x - (2 * ⟪x, ξ⟫) • euclideanVec ξ ∧
    (2 * ‖ξ‖ ^ 2) • euclideanVec x - (2 * ⟪x, ξ⟫) • euclideanVec ξ =
      (-2 : ℝ) • (euclideanVec ξ * (euclideanVec ξ * euclideanVec x + algebraMap ℝ _ ⟪x, ξ⟫)) ∧
    (-2 : ℝ) • (euclideanVec ξ * (euclideanVec ξ * euclideanVec x + algebraMap ℝ _ ⟪x, ξ⟫)) =
      (-2 : ℝ) • (euclideanVec ξ * euclideanWedge ξ x) ∧
    (-2 : ℝ) • (euclideanVec ξ * euclideanWedge ξ x) =
      (2 : ℝ) • (euclideanVec ξ * euclideanWedge x ξ) :=
  sum_fderiv_wedgeNormSq_smul ξ x

/-- **[BDeSS09b, (6.3)]**, p. 80: `∂ₓ[|x ∧ ξ|²] = 2|x ∧ ξ| ∂ₓ[|x ∧ ξ|]` and
`∂ₓ[|x ∧ ξ|] = ξ (x ∧ ξ)/|x ∧ ξ|`, where `x ∧ ξ ≠ 0`. -/
theorem equation_6_3 {m : ℕ} {ξ x : EuclideanSpace ℝ (Fin m)} (hw : 0 < wedgeNormSq x ξ) :
    ∑ j, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => wedgeNormSq y ξ) x (unitVec j) •
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      (2 * wedgeNorm x ξ) • ∑ j, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => wedgeNorm y ξ) x (unitVec j) •
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) ∧
    ∑ j, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => wedgeNorm y ξ) x (unitVec j) •
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      (wedgeNorm x ξ)⁻¹ • (euclideanVec ξ * euclideanWedge x ξ) :=
  sum_fderiv_wedgeNorm_smul hw

/-- **[BDeSS09b, (6.1)]**, p. 80, the first line: `exp(ξ ∧ x) = cos|x ∧ ξ| − (x ∧ ξ)/|x ∧ ξ| sin|x ∧ ξ|`,
where `|x ∧ ξ| ≠ 0`. -/
theorem equation_6_1_kernel {m : ℕ} {ξ y : EuclideanSpace ℝ (Fin m)} (hy : wedgeNorm y ξ ≠ 0) :
    cliffordC m (cylKernelR ξ y) = Real.cos (wedgeNorm y ξ) • cliffordC m 1 +
      (-(Real.sin (wedgeNorm y ξ) / wedgeNorm y ξ)) • cliffordC m (euclideanWedge y ξ) :=
  cliffordC_cylKernelR_swap_eq hy

/-- **[BDeSS09b, (6.1)]**, p. 80: `∂ₓ[exp(ξ ∧ x)] = −sin|x ∧ ξ| ∂ₓ[|x ∧ ξ|]
− cos|x ∧ ξ|/|x ∧ ξ| ∂ₓ[|x ∧ ξ|](x ∧ ξ) + sin|x ∧ ξ|/|x ∧ ξ|² ∂ₓ[|x ∧ ξ|](x ∧ ξ)
− sin|x ∧ ξ|/|x ∧ ξ| ∂ₓ[x ∧ ξ]`, where `|x ∧ ξ| ≠ 0`. -/
theorem equation_6_1 {m : ℕ} {ξ x : EuclideanSpace ℝ (Fin m)} (hw : 0 < wedgeNormSq x ξ) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => cliffordC m (cylKernelR ξ y)) x (unitVec j)) =
      cliffordC m (-(Real.sin (wedgeNorm x ξ)) •
          (∑ j, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => wedgeNorm y ξ) x (unitVec j) •
            euclideanVec (EuclideanSpace.single j (1 : ℝ))) -
        (Real.cos (wedgeNorm x ξ) / wedgeNorm x ξ) •
          ((∑ j, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => wedgeNorm y ξ) x (unitVec j) •
            euclideanVec (EuclideanSpace.single j (1 : ℝ))) * euclideanWedge x ξ) +
        (Real.sin (wedgeNorm x ξ) / wedgeNorm x ξ ^ 2) •
          ((∑ j, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => wedgeNorm y ξ) x (unitVec j) •
            euclideanVec (EuclideanSpace.single j (1 : ℝ))) * euclideanWedge x ξ)) -
      (Real.sin (wedgeNorm x ξ) / wedgeNorm x ξ) • ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => cliffordC m (euclideanWedge y ξ)) x (unitVec j)) :=
  sum_cliffordMulC_fderiv_cylKernelR_swap_chain hw

/-- **[BDeSS09b, §6.2, proof of (v)]**, p. 80:
`∂ₓ[exp(ξ ∧ x)] = ξ exp(ξ ∧ x) − (2 − m) ξ sin|x ∧ ξ|/|x ∧ ξ|`. -/
theorem section_6_2_dirac_kernel {m : ℕ} (ξ x : EuclideanSpace ℝ (Fin m)) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => cliffordC m (cylKernelR ξ y)) x (unitVec j)) =
      cliffordC m (euclideanVec ξ * cylKernelR ξ x -
        (((2 : ℝ) - m) * Real.sinc (wedgeNorm x ξ)) • euclideanVec ξ) :=
  sum_cliffordMulC_fderiv_cylKernelR_swap ξ x

/-- **[BDeSS09b, §6.2, proof of (v)]**, p. 81: `exp(x ∧ ξ) ξ = ξ exp(ξ ∧ x)`. -/
theorem section_6_2_kernel_vector {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    cylKernelR x ξ * euclideanVec ξ = euclideanVec ξ * cylKernelR ξ x :=
  cylKernelR_mul_euclideanVec x ξ

/-- **[BDeSS09b, §6.2, proof of (v)]**, p. 81, the Hermitean conjugate:
`[exp(x ∧ ξ)]∂ₓ = ξ exp(ξ ∧ x) + (m − 2) ξ sin|x ∧ ξ|/|x ∧ ξ|`. -/
theorem section_6_2_dirac_kernel_right {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    ∑ j, cylKernelDerivR x ξ (EuclideanSpace.single j (1 : ℝ)) 0 *
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      euclideanVec ξ * cylKernelR x (-ξ) +
        (((m : ℝ) - 2) * besselProfile (1 / 2) (wedgeNormSq x ξ)) • euclideanVec ξ :=
  sum_cylKernelDerivR_mul_euclideanVec x ξ

/-- **[BDeSS09b, §6.2, proof of (vi)]**, p. 81: `∂_ξ[exp(ξ ∧ x)] = −exp(x ∧ ξ) x
− (m − 2) x sin|ξ ∧ x|/|ξ ∧ x|`, stated for `η ↦ exp(x ∧ η)` (the function `ξ ↦ exp(ξ ∧ x)` at
`η = −ξ`). -/
theorem section_6_2_dirac_kernel_xi {m : ℕ} (x η : EuclideanSpace ℝ (Fin m)) :
    ∑ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
        cylKernelDerivR x η 0 (EuclideanSpace.single j (1 : ℝ)) =
      cylKernelR x (-η) * euclideanVec x +
        (((m : ℝ) - 2) * besselProfile (1 / 2) (wedgeNormSq x η)) • euclideanVec x :=
  sum_euclideanVec_mul_cylKernelDerivR x η

/-- **[BDeSS09b, Remark 6.3 (2)]**, p. 81: for `m ≥ 3`,
`(u ∧ ξ)(x ∧ ξ) ≠ ±(x ∧ ξ)(u ∧ ξ)` (for some `u`, `x`, `ξ`). -/
theorem remark_6_3 {m : ℕ} (hm : 3 ≤ m) :
    ∃ u x ξ : EuclideanSpace ℝ (Fin m), euclideanWedge u ξ * euclideanWedge x ξ ≠
        euclideanWedge x ξ * euclideanWedge u ξ ∧
      euclideanWedge u ξ * euclideanWedge x ξ ≠ -(euclideanWedge x ξ * euclideanWedge u ξ) :=
  exists_euclideanWedge_mul_ne hm

/-! ### §6.3: the spectrum of the `L²`-basis of generalized Clifford–Hermite functions -/

/-- **[BDeSS09b, §6.3]**, p. 81: the `φ_{s,k,j}` form a basis of `L²(ℝᵐ)`: `L²(ℝᵐ; ℂ_m)` is the
Hilbert sum of the spans of the `φ_{s,P}`, `P ∈ M⁺_ℓ(k)`. -/
theorem section_6_3_basis {m : ℕ} (hm : 0 < m) :
    IsHilbertSum ℂ (fun i => cliffordHermitePiece m i)
      fun i => (cliffordHermitePiece m i).subtypeₗᵢ :=
  cliffordHermitePiece_isHilbertSum hm

/-- **[BDeSS09b, §6.3]**, pp. 81–82: the basis elements belong to `𝓢(ℝᵐ) ⊂ L₁(ℝᵐ)`, so their
cylindrical Fourier image is bounded and continuous. -/
theorem section_6_3_bounded {m : ℕ} (hm : 2 ≤ m) (s : ℕ) (P : CliffordPolynomial m) :
    Integrable (cliffordHermiteFunction m s P) ∧
      MemLp (cylFourier m (cliffordHermiteFunction m s P)) ⊤ volume ∧
      Continuous (cylFourier m (cliffordHermiteFunction m s P)) ∧
      Tendsto (cylFourier m (cliffordHermiteFunction m s P)) (cocompact _) (𝓝 0) :=
  cylFourier_cliffordHermiteFunction hm s P

/-- **[BDeSS09b, (6.4)]**, p. 82: `exp(x ∧ ξ) = cos(rρ√(1 − t²)) − rρ t sinc(rρ√(1 − t²))
− rρ η ω sinc(rρ√(1 − t²))`, `x = rω`, `ξ = ρη`, `t = ⟨ω, η⟩`. -/
theorem equation_6_4 {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) {η : EuclideanSpace ℝ (Fin m)}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylKernelR x (ρ • η) =
      Real.cos (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) • (1 : EuclideanCliffordAlgebra m) -
        (‖x‖ * ρ * (⟪x, η⟫ / ‖x‖) * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) • 1 -
        (‖x‖ * ρ * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
          (euclideanVec η * euclideanVec (‖x‖⁻¹ • x)) :=
  cylKernelR_smul_unit_eq hx hη hρ

/-- **[BDeSS09b, §6.3]**, p. 82: the terms `A` and `C` of (6.4) are even functions of `t_η`, `B` is
odd. -/
theorem section_6_3_parity (r ρ t : ℝ) :
    Real.cos (r * ρ * √(1 - (-t) ^ 2)) = Real.cos (r * ρ * √(1 - t ^ 2)) ∧
      -(r * ρ * (-t) * Real.sinc (r * ρ * √(1 - (-t) ^ 2))) =
        -(-(r * ρ * t * Real.sinc (r * ρ * √(1 - t ^ 2)))) ∧
      -(r * ρ * Real.sinc (r * ρ * √(1 - (-t) ^ 2))) =
        -(r * ρ * Real.sinc (r * ρ * √(1 - t ^ 2))) :=
  cylKernel_pieces_parity r ρ t

/-! #### §6.3.1: the Gaussian `φ_{0,0,1}` -/

/-- **[BDeSS09b, §6.3.1]**, p. 82: the `B`- and `C`-terms vanish and, by the Funk–Hecke theorem,
`𝓕_cyl[e^{−|x|²/2}](ρη) = A_{m−1}/(2π)^{m/2} ∫₀^∞ e^{−r²/2} r^{m−1}
∫_{−1}^{1} cos(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} dt dr`. -/
theorem section_6_3_1_funkHecke {m : ℕ} (hm : 2 ≤ m) {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) (ρ • η) =
      (cylSphereArea m * fourierBesselConst m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
        r ^ (m - 1) * ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2)) • cliffordC m 1 :=
  cylFourier_gauss_funkHecke hm hη hρ

/-- **[BDeSS09b, (6.5)]**, p. 82: `cos(u) = ∑_ℓ (−1)^ℓ u^{2ℓ}/(2ℓ)!`. -/
theorem equation_6_5 (u : ℝ) :
    HasSum (fun n : ℕ => (-1) ^ n * u ^ (2 * n) / ((2 * n)! : ℝ)) (Real.cos u) :=
  Real.hasSum_cos u

/-- **[BDeSS09b, §6.3.1]**, p. 82: the radial and angular integrals of the series,
`∫₀^∞ e^{−r²/2} r^{2ℓ+m−1} dr = 2^{ℓ+m/2−1} Γ(ℓ + m/2)` and
`∫_{−1}^{1} (1 − t²)^{(2ℓ+m−3)/2} dt = √π Γ((2ℓ + m − 1)/2)/Γ((2ℓ + m)/2)`. -/
theorem section_6_3_1_integrals {m : ℕ} (hm : 2 ≤ m) (l : ℕ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + m - 1) =
        2 ^ ((l : ℝ) + (m : ℝ) / 2 - 1) * Gamma (l + (m : ℝ) / 2) ∧
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) =
        √π * Gamma ((2 * (l : ℝ) + m - 1) / 2) / Gamma ((2 * (l : ℝ) + m) / 2) :=
  gauss_series_integrals hm l

/-- **[BDeSS09b, §6.3.1]**, pp. 82–83, the series:
`𝓕_cyl[e^{−|x|²/2}](ρη) = A_{m−1}/(2π)^{m/2} ∑_ℓ (−1)^ℓ/(2ℓ)! ρ^{2ℓ} ∫₀^∞ e^{−r²/2} r^{2ℓ+m−1} dr
∫_{−1}^{1} (1 − t²)^{(2ℓ+m−3)/2} dt = A_{m−1}/(2π)^{m/2} ∑_ℓ (−1)^ℓ/(2ℓ)! ρ^{2ℓ} 2^{ℓ+m/2−1}
Γ(ℓ + m/2) √π Γ((2ℓ + m − 1)/2)/Γ((2ℓ + m)/2) = 1/Γ((m − 1)/2) ∑_ℓ (−1)^ℓ ρ^{2ℓ} 2^ℓ/(2ℓ)!
Γ((2ℓ + m − 1)/2) = ₁F₁((m − 1)/2; 1/2; −|ξ|²/2)`, the three series converging. -/
theorem section_6_3_1_series {m : ℕ} (hm : 2 ≤ m) {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasSum (fun l : ℕ => (-1) ^ l / ((2 * l)! : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + m - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2))
      ((cylSphereArea m * fourierBesselConst m)⁻¹ *
        kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-ρ ^ 2 / 2)) ∧
    HasSum (fun l : ℕ => (-1) ^ l / ((2 * l)! : ℝ) * ρ ^ (2 * l) *
        (2 ^ ((l : ℝ) + (m : ℝ) / 2 - 1) * Gamma (l + (m : ℝ) / 2)) *
        (√π * Gamma ((2 * (l : ℝ) + m - 1) / 2) / Gamma ((2 * (l : ℝ) + m) / 2)))
      ((cylSphereArea m * fourierBesselConst m)⁻¹ *
        kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-ρ ^ 2 / 2)) ∧
    HasSum (fun l : ℕ => (-1) ^ l * ρ ^ (2 * l) * 2 ^ l / ((2 * l)! : ℝ) *
        Gamma ((2 * (l : ℝ) + m - 1) / 2))
      (Gamma (((m : ℝ) - 1) / 2) * kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-ρ ^ 2 / 2)) ∧
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) (ρ • η) =
      (cylSphereArea m * fourierBesselConst m * ∑' l : ℕ, (-1) ^ l / ((2 * l)! : ℝ) *
        ρ ^ (2 * l) * (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + m - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2)) • cliffordC m 1 ∧
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) (ρ • η) =
      (cylSphereArea m * fourierBesselConst m * ∑' l : ℕ, (-1) ^ l / ((2 * l)! : ℝ) *
        ρ ^ (2 * l) * (2 ^ ((l : ℝ) + (m : ℝ) / 2 - 1) * Gamma (l + (m : ℝ) / 2)) *
        (√π * Gamma ((2 * (l : ℝ) + m - 1) / 2) / Gamma ((2 * (l : ℝ) + m) / 2))) •
        cliffordC m 1 ∧
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) (ρ • η) =
      ((Gamma (((m : ℝ) - 1) / 2))⁻¹ * ∑' l : ℕ, (-1) ^ l * ρ ^ (2 * l) * 2 ^ l /
        ((2 * l)! : ℝ) * Gamma ((2 * (l : ℝ) + m - 1) / 2)) • cliffordC m 1 :=
  cylFourier_gauss_series hm hη hρ

/-- **[BDeSS09b, §6.3.1]**, p. 83: Kummer's function
`₁F₁(a; c; z) = ∑_ℓ (a)_ℓ/(c)_ℓ z^ℓ/ℓ!`, `c ≠ 0, −1, −2, …` (here `c > 0`). -/
theorem section_6_3_1_kummer (a : ℝ) {c : ℝ} (hc : 0 < c) (z : ℝ) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a /
      ((ascPochhammer ℝ n).eval c * (n.factorial : ℝ)) * z ^ n) (kummerM a c z) :=
  hasSum_kummerM a hc z

/-- **[BDeSS09b, §6.3.1]**, p. 83: Pochhammer's symbol
`(α)_ℓ = α(α + 1)⋯(α + ℓ − 1) = Γ(α + ℓ)/Γ(α)`. -/
theorem section_6_3_1_pochhammer {α : ℝ} (hα : 0 < α) (l : ℕ) :
    (ascPochhammer ℝ l).eval α = ∏ i ∈ range l, (α + i) ∧
      (ascPochhammer ℝ l).eval α = Gamma (α + l) / Gamma α :=
  ascPochhammer_eval_eq_Gamma_div hα l

/-- **[BDeSS09b, Conclusion 6.1]**, p. 83: the cylindrical Fourier image of the Gaussian is the
radial function `𝓕_cyl[e^{−|x|²/2}](ξ) = ₁F₁((m − 1)/2; 1/2; −|ξ|²/2)
= ₁F₁(1 − m/2; 1/2; |ξ|²/2) e^{−|ξ|²/2}`. -/
theorem conclusion_6_1 {m : ℕ} (hm : 2 ≤ m) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) ξ =
        kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-‖ξ‖ ^ 2 / 2) • cliffordC m 1 ∧
      cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) ξ =
        (kummerM (1 - (m : ℝ) / 2) (1 / 2) (‖ξ‖ ^ 2 / 2) * Real.exp (-‖ξ‖ ^ 2 / 2)) •
          cliffordC m 1 :=
  cylFourier_gauss hm ξ

/-- **[BDeSS09b, §6.3.1]**, p. 83: for `m` even, `1 − m/2 ∈ −ℕ` and `₁F₁(1 − m/2; 1/2; ·)` is a
Hermite polynomial of even degree:
`H_{2n}(u) = (−1)ⁿ (2n)!/n! ₁F₁(−n; 1/2; u²)`. -/
theorem section_6_3_1_hermite (n : ℕ) (u : ℝ) :
    physHermite (2 * n) u =
      (-1) ^ n * (((2 * n)! : ℝ) / (n ! : ℝ)) * kummerM (-(n : ℝ)) (1 / 2) (u ^ 2) :=
  physHermite_two_mul_eq_kummerM n u

/-- **[BDeSS09b, §6.3.1]**, p. 83: `H_{2n+1}(u) = (−1)ⁿ (2n + 1)!/n! 2u ₁F₁(−n; 3/2; u²)`; by it
`₁F₁(1 − m/2; 3/2; ·)` yields Hermite polynomials of odd degree in even dimension (§6.3.2, p. 85). -/
theorem section_6_3_1_hermite_odd (n : ℕ) (u : ℝ) :
    physHermite (2 * n + 1) u =
      (-1) ^ n * (((2 * n + 1)! : ℝ) / (n ! : ℝ)) * (2 * u) *
        kummerM (-(n : ℝ)) (3 / 2) (u ^ 2) :=
  physHermite_two_mul_add_one_eq_kummerM n u

/-! #### §6.3.2: the Gaussian times the vector variable, `φ_{1,0,1}` -/

/-- **[BDeSS09b, §6.3.2]**, p. 84: the `A`-term vanishes and, by the Funk–Hecke theorem and
`P_{1,m}(t) = t`, `𝓕_cyl[e^{−|x|²/2} x](ρη) = ξ A_{m−1}/(2π)^{m/2} ∫₀^∞ r^{m+1} e^{−r²/2}
∫_{−1}^{1} sinc(rρ√(1 − t²)) (1 − t²)^{(m−1)/2} dt dr`, `ξ = ρη`. -/
theorem section_6_3_2_funkHecke {m : ℕ} (hm : 2 ≤ m) {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) (ρ • η) =
      (ρ * cylSphereArea m * fourierBesselConst m * ∫ r in Ioi (0 : ℝ), r ^ (m + 1) *
        Real.exp (-r ^ 2 / 2) * ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 1) / 2)) • cliffordC m (euclideanVec η) :=
  cylFourier_gauss_vec_funkHecke hm hη hρ

/-- **[BDeSS09b, §6.3.2]**, p. 84: `P_{1,m}(t) = t`. -/
theorem section_6_3_2_legendre (m : ℕ) (t : ℝ) : (legendreSpace m 1).eval t = t :=
  legendreSpace_one_eval m t

/-- **[BDeSS09b, (6.6)]**, p. 84: `sinc(u) = ∑_ℓ (−1)^ℓ u^{2ℓ}/(2ℓ + 1)!`. -/
theorem equation_6_6 (u : ℝ) :
    HasSum (fun ℓ : ℕ => (-1) ^ ℓ * u ^ (2 * ℓ) / (2 * ℓ + 1).factorial) (Real.sinc u) :=
  hasSum_sinc u

/-- **[BDeSS09b, §6.3.2]**, p. 84, the series: `𝓕_cyl[e^{−|x|²/2} x](ρη)
= ξ A_{m−1}/(2π)^{m/2} ∑_ℓ (−1)^ℓ/(2ℓ + 1)! ρ^{2ℓ} ∫₀^∞ r^{2ℓ+m+1} e^{−r²/2} dr
∫_{−1}^{1} (1 − t²)^{(2ℓ+m−1)/2} dt = ξ A_{m−1}/(2π)^{m/2} ∑_ℓ (−1)^ℓ/(2ℓ + 1)! ρ^{2ℓ}
2^{ℓ+m/2} Γ(ℓ + m/2 + 1) √π Γ((2ℓ + m + 1)/2)/Γ((2ℓ + m + 2)/2)
= 2/Γ((m − 1)/2) ξ ∑_ℓ (−1)^ℓ/(2ℓ + 1)! ρ^{2ℓ} 2^ℓ Γ((2ℓ + m + 1)/2)
= (m − 1) ₁F₁((m + 1)/2; 3/2; −|ξ|²/2) ξ`, `ξ = ρη`. -/
theorem section_6_3_2_series {m : ℕ} (hm : 2 ≤ m) {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasSum (fun l : ℕ => (-1) ^ l / ((2 * l + 1)! : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), r ^ (2 * l + m + 1) * Real.exp (-r ^ 2 / 2)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 1) / 2))
      ((cylSphereArea m * fourierBesselConst m)⁻¹ * (((m : ℝ) - 1) *
        kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-ρ ^ 2 / 2))) ∧
    HasSum (fun l : ℕ => (-1) ^ l / ((2 * l + 1)! : ℝ) * ρ ^ (2 * l) *
        (2 ^ ((l : ℝ) + (m : ℝ) / 2) * Gamma (l + (m : ℝ) / 2 + 1)) *
        (√π * Gamma ((2 * (l : ℝ) + m + 1) / 2) / Gamma ((2 * (l : ℝ) + m + 2) / 2)))
      ((cylSphereArea m * fourierBesselConst m)⁻¹ * (((m : ℝ) - 1) *
        kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-ρ ^ 2 / 2))) ∧
    HasSum (fun l : ℕ => (-1) ^ l / ((2 * l + 1)! : ℝ) * ρ ^ (2 * l) * 2 ^ l *
        Gamma ((2 * (l : ℝ) + m + 1) / 2))
      (Gamma (((m : ℝ) - 1) / 2) / 2 * (((m : ℝ) - 1) *
        kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-ρ ^ 2 / 2))) ∧
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) (ρ • η) =
      (ρ * (cylSphereArea m * fourierBesselConst m) * ∑' l : ℕ, (-1) ^ l / ((2 * l + 1)! : ℝ) *
        ρ ^ (2 * l) * (∫ r in Ioi (0 : ℝ), r ^ (2 * l + m + 1) * Real.exp (-r ^ 2 / 2)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 1) / 2)) •
        cliffordC m (euclideanVec η) ∧
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) (ρ • η) =
      (ρ * (cylSphereArea m * fourierBesselConst m) * ∑' l : ℕ, (-1) ^ l / ((2 * l + 1)! : ℝ) *
        ρ ^ (2 * l) * (2 ^ ((l : ℝ) + (m : ℝ) / 2) * Gamma (l + (m : ℝ) / 2 + 1)) *
        (√π * Gamma ((2 * (l : ℝ) + m + 1) / 2) / Gamma ((2 * (l : ℝ) + m + 2) / 2))) •
        cliffordC m (euclideanVec η) ∧
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) (ρ • η) =
      (ρ * (2 / Gamma (((m : ℝ) - 1) / 2)) * ∑' l : ℕ, (-1) ^ l / ((2 * l + 1)! : ℝ) *
        ρ ^ (2 * l) * 2 ^ l * Gamma ((2 * (l : ℝ) + m + 1) / 2)) •
        cliffordC m (euclideanVec η) :=
  cylFourier_gauss_vec_series hm hη hρ

/-- **[BDeSS09b, Conclusion 6.2]**, p. 84: `𝓕_cyl[e^{−|x|²/2} x](ξ)
= (m − 1) ₁F₁((m + 1)/2; 3/2; −|ξ|²/2) ξ = (m − 1) ₁F₁(1 − m/2; 3/2; |ξ|²/2) e^{−|ξ|²/2} ξ`. -/
theorem conclusion_6_2 {m : ℕ} (hm : 2 ≤ m) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) ξ =
        (((m : ℝ) - 1) * kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-‖ξ‖ ^ 2 / 2)) •
          cliffordC m (euclideanVec ξ) ∧
      cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) ξ =
        (((m : ℝ) - 1) * kummerM (1 - (m : ℝ) / 2) (3 / 2) (‖ξ‖ ^ 2 / 2) *
          Real.exp (-‖ξ‖ ^ 2 / 2)) • cliffordC m (euclideanVec ξ) :=
  cylFourier_gauss_vec hm ξ

/-- **[BDeSS09b, Remark 6.4]**, p. 85: `d/dz ₁F₁(a; c; z) = (a/c) ₁F₁(a + 1; c + 1; z)`. -/
theorem remark_6_4_derivative (a : ℝ) {c : ℝ} (hc : 0 < c) (z : ℝ) :
    HasDerivAt (kummerM a c) (a / c * kummerM (a + 1) (c + 1) z) z :=
  hasDerivAt_kummerM a hc z

/-- **[BDeSS09b, Remark 6.4]**, p. 85: the radial derivative behind
`∂_ξ[₁F₁((m − 1)/2; 1/2; −|ξ|²/2)] = −(m − 1) ₁F₁((m + 1)/2; 3/2; −|ξ|²/2) ξ`:
`d/dρ ₁F₁(a; c; −ρ²/2) = −ρ (a/c) ₁F₁(a + 1; c + 1; −ρ²/2)`. -/
theorem remark_6_4_radial (a : ℝ) {c : ℝ} (hc : 0 < c) (ρ : ℝ) :
    HasDerivAt (fun ρ : ℝ => kummerM a c (-ρ ^ 2 / 2))
      (-ρ * (a / c) * kummerM (a + 1) (c + 1) (-ρ ^ 2 / 2)) ρ :=
  hasDerivAt_kummerM_neg_sq_div_two a hc ρ

/-- **[BDeSS09b, Remark 6.4]**, p. 85: `(2 − m)/(2π)^{m/2} ∫ sinc|x ∧ ξ| x e^{−|x|²/2} dV(x) = 0`,
`sinc|x ∧ ξ| x e^{−|x|²/2}` being odd in `x`. -/
theorem remark_6_4 {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) :
    (((2 : ℝ) - m) * fourierBesselConst m) • ∫ x : EuclideanSpace ℝ (Fin m), Real.sinc (wedgeNorm x ξ) •
      (Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) = 0 := by
  rw [integral_sinc_smul_gauss_vec, smul_zero]

/-- **[BDeSS09b, Remark 6.4]**, p. 85, with `d/dz ₁F₁(a; c; z) = (a/c) ₁F₁(a + 1; c + 1; z)`:
`∂_ξ[₁F₁(a; c; −|ξ|²/2)] = −(a/c) ₁F₁(a + 1; c + 1; −|ξ|²/2) ξ`, `c > 0`. -/
theorem remark_6_4_dirac {m : ℕ} (a : ℝ) {c : ℝ} (hc : 0 < c) (ξ : EuclideanSpace ℝ (Fin m)) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun η : EuclideanSpace ℝ (Fin m) => kummerM a c (-‖η‖ ^ 2 / 2) • cliffordC m 1) ξ (unitVec j)) =
      (-(a / c) * kummerM (a + 1) (c + 1) (-‖ξ‖ ^ 2 / 2)) • cliffordC m (euclideanVec ξ) :=
  sum_cliffordMulC_fderiv_kummerM_neg_norm_sq a hc ξ

/-- **[BDeSS09b, Remark 6.4]**, p. 85:
`∂_ξ[₁F₁((m − 1)/2; 1/2; −|ξ|²/2)] = −(m − 1) ₁F₁((m + 1)/2; 3/2; −|ξ|²/2) ξ`. -/
theorem remark_6_4_dirac_gauss {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun η : EuclideanSpace ℝ (Fin m) => kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-‖η‖ ^ 2 / 2) •
          cliffordC m 1) ξ (unitVec j)) =
      (-((m : ℝ) - 1) * kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ) :=
  sum_cliffordMulC_fderiv_kummerM_gauss ξ

/-- **[BDeSS09b, Remark 6.4]**, p. 85, the check of the multiplication rule on the Gaussian:
`(2 − m)/(2π)^{m/2} ∫ sinc|x ∧ ξ| x e^{−|x|²/2} dV(x) = 𝓕_cyl[x e^{−|x|²/2}](ξ)
+ ∂_ξ 𝓕_cyl[e^{−|x|²/2}](−ξ) = (m − 1) ₁F₁((m + 1)/2; 3/2; −|ξ|²/2) ξ
+ ∂_ξ[₁F₁((m − 1)/2; 1/2; −|ξ|²/2)] = 0`. -/
theorem remark_6_4_display {m : ℕ} (hm : 2 ≤ m) (ξ : EuclideanSpace ℝ (Fin m)) :
    (((2 : ℝ) - m) * fourierBesselConst m) • ∫ x : EuclideanSpace ℝ (Fin m), Real.sinc (wedgeNorm x ξ) •
        (Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) =
      cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) ξ +
        ∑ j, cliffordMulC (euclideanCliffordGenerator j) (fderiv ℝ (fun η : EuclideanSpace ℝ (Fin m) =>
          cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) (-η)) ξ
            (unitVec j)) ∧
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m (euclideanVec x)) ξ +
        ∑ j, cliffordMulC (euclideanCliffordGenerator j) (fderiv ℝ (fun η : EuclideanSpace ℝ (Fin m) =>
          cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (-‖x‖ ^ 2 / 2) • cliffordC m 1) (-η)) ξ
            (unitVec j)) =
      (((m : ℝ) - 1) * kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-‖ξ‖ ^ 2 / 2)) •
          cliffordC m (euclideanVec ξ) +
        ∑ j, cliffordMulC (euclideanCliffordGenerator j)
          (fderiv ℝ (fun η : EuclideanSpace ℝ (Fin m) => kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-‖η‖ ^ 2 / 2) •
            cliffordC m 1) ξ (unitVec j)) ∧
    (((m : ℝ) - 1) * kummerM (((m : ℝ) + 1) / 2) (3 / 2) (-‖ξ‖ ^ 2 / 2)) •
          cliffordC m (euclideanVec ξ) +
        ∑ j, cliffordMulC (euclideanCliffordGenerator j)
          (fderiv ℝ (fun η : EuclideanSpace ℝ (Fin m) => kummerM (((m : ℝ) - 1) / 2) (1 / 2) (-‖η‖ ^ 2 / 2) •
            cliffordC m 1) ξ (unitVec j)) = 0 :=
  cylFourier_gauss_multiplication_check hm ξ

/-! #### §6.3.3: the Gaussian times `P_k`, `φ_{0,k,j}` -/

/-- **[BDeSS09b, §6.3.3]**, p. 86: `φ_{0,k,j}` is, up to constants, `P_k(x) e^{−|x|²/2}`:
`φ_{0,P}(x) = 2^{k/2} e^{−|x|²/2} P(x)`. -/
theorem section_6_3_3_basis {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m 0 P x = ((√2 ^ k : ℝ) : ℂ) • gaussMonogenic P x :=
  cliffordHermiteFunction_zero_eq_gaussMonogenic hP x

/-- **[BDeSS09b, §6.3.3 A)]**, p. 86, `k` even, the Funk–Hecke step:
`𝓕_cyl[e^{−|x|²/2} P_k](ρη) = A_{m−1}/(2π)^{m/2} ∫₀^∞ e^{−r²/2} r^{k+m−1}
∫_{−1}^{1} cos(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} P_{k,m}(t) dt dr P_k(η)`. -/
theorem section_6_3_3_even_funkHecke {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (gaussMonogenic P) (ρ • η) =
      (cylSphereArea m * fourierBesselConst m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
        r ^ (k + m - 1) * ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  cylFourier_gaussMonogenic_even_funkHecke hm hk hP hη hρ

/-- **[BDeSS09b, (6.7)]**, p. 86, `k` even: `𝓕_cyl[e^{−|x|²/2} P_k](ρη) = k!(m − 3)!/(k + m − 3)!
A_{m−1}/(2π)^{m/2} ∑_ℓ (−1)^ℓ/(2ℓ)! ρ^{2ℓ} ∫₀^∞ e^{−r²/2} r^{2ℓ+k+m−1} dr
∫_{−1}^{1} (1 − t²)^{(2ℓ+m−3)/2} C_k^{(m−2)/2}(t) dt P_k(η)`. -/
theorem equation_6_7 {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasSum (fun l : ℕ => (-1) ^ l / ((2 * l).factorial : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t)
      (∑' l : ℕ, (-1) ^ l / ((2 * l).factorial : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t) ∧
    cylFourier m (gaussMonogenic P) (ρ • η) =
      ((k.factorial * (m - 3).factorial : ℕ) / ((k + m - 3).factorial : ℝ) * cylSphereArea m *
        fourierBesselConst m * ∑' l : ℕ, (-1) ^ l / ((2 * l).factorial : ℝ) * ρ ^ (2 * l) *
          (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m - 1)) *
          ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
            (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  CliffordAnalysis.cylFourier_gaussMonogenic_even_gegenbauer hm hk hP hη hρ

/-- **[BDeSS09b, §6.3.3]**, p. 86, (2.7): `P_{k,m}(t) = k!(m − 3)!/(k + m − 3)! C_k^{(m−2)/2}(t)`. -/
theorem section_6_3_3_legendre {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (t : ℝ) :
    (legendreSpace m k).eval t = ((k.factorial * (m - 3).factorial : ℕ) : ℝ) /
      ((k + m - 3).factorial : ℝ) * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t :=
  legendreSpace_eval hm k t

/-- **[BDeSS09b, §6.3.3]**, p. 86, by the orthogonality of the `C_k^λ`: for `ℓ ≤ k/2 − 1`,
`∫_{−1}^{1} (1 − t²)^ℓ (1 − t²)^{(m−3)/2} C_k^{(m−2)/2}(t) dt = 0` (for every `λ > −1/2`). -/
theorem section_6_3_3_orthogonality {lam : ℝ} (hlam : -1 / 2 < lam) {l k : ℕ} (hlk : 2 * l < k) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * (1 - t ^ 2) ^ (lam - 1 / 2) *
      (gegenbauerPolynomial lam k).eval t = 0 :=
  integral_one_sub_sq_pow_mul_gegenbauerWeight_eq_zero hlam hlk

/-- **[BDeSS09b, §6.3.3]**, p. 86, [GR, p. 826, formula 4 with `α = β`]:
`∫_{−1}^{1} (1 − t²)^α C_k^λ(t) dt = 2^{2α+1} Γ(α + 1)² Γ(k + 2λ)/(k! Γ(2λ) Γ(2α + 2))
₃F₂(−k, k + 2λ, α + 1; λ + 1/2, 2α + 2; 1)`. -/
theorem section_6_3_3_gradshteyn {α lam : ℝ} (hα : -1 < α) (hlam : 0 < lam) (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ α * (gegenbauerPolynomial lam k).eval t =
      2 ^ (2 * α + 1) * Gamma (α + 1) ^ 2 * Gamma (k + 2 * lam) /
        ((k.factorial : ℝ) * Gamma (2 * lam) * Gamma (2 * α + 2)) *
        terminating3F2 k (k + 2 * lam) (α + 1) (lam + 1 / 2) (2 * α + 2) :=
  integral_one_sub_sq_rpow_mul_gegenbauer_eq_terminating3F2 hα hlam k

/-- **[BDeSS09b, §6.3.3]**, p. 86, Watson's theorem: `₃F₂(a, b, c; (a + b + 1)/2, 2c; 1)
= √π Γ(c + 1/2) Γ((a + b + 1)/2) Γ((1 − a − b + 2c)/2) /
(Γ((a + 1)/2) Γ((b + 1)/2) Γ((1 − a + 2c)/2) Γ((1 − b + 2c)/2))`. -/
theorem section_6_3_3_watson {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : -1 < 2 * c - a - b) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
        (ascPochhammer ℝ n).eval c /
          ((ascPochhammer ℝ n).eval ((a + b + 1) / 2) * (ascPochhammer ℝ n).eval (2 * c) *
            (n.factorial : ℝ)))
      (√π * Gamma (c + 1 / 2) * Gamma ((a + b + 1) / 2) * Gamma ((1 - a - b + 2 * c) / 2) /
        (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2) * Gamma ((1 - a + 2 * c) / 2) *
          Gamma ((1 - b + 2 * c) / 2))) :=
  hasSum_watson ha hb hc habc

/-- **[BDeSS09b, §6.3.3]**, p. 86, Watson's theorem in the terminating form `a = −k` used here. -/
theorem section_6_3_3_watson_terminating (k : ℕ) {b c : ℝ} (hc : 0 < c)
    (hb : 0 < (b - k + 1) / 2) (hbc : 0 < (1 + k - b + 2 * c) / 2) (hbk : (k : ℝ) < b) :
    terminating3F2 k b c ((b - k + 1) / 2) (2 * c) =
      √π * Gamma (c + 1 / 2) * Gamma ((b - k + 1) / 2) * Gamma ((1 + k - b + 2 * c) / 2) /
        (Gamma ((1 - k) / 2) * Gamma ((b + 1) / 2) * Gamma ((1 + k + 2 * c) / 2) *
          Gamma ((1 - b + 2 * c) / 2)) :=
  terminating3F2_watson k hc hb hbc hbk

/-- **[BDeSS09b, (6.8)]**, p. 86: `∫_{−1}^{1} (1 − t²)^α C_k^λ(t) dt = √π 2^{2α+1} Γ(α + 1)²
Γ(k + 2λ) Γ(α + 3/2) Γ(λ + 1/2) Γ((2α − 2λ + 3)/2) / (k! Γ(2λ) Γ(2α + 2) Γ((−k + 1)/2)
Γ((k + 2λ + 1)/2) Γ((2α + 3 + k)/2) Γ((2α − 2λ + 3 − k)/2))`. -/
theorem equation_6_8 {α lam : ℝ} (hα : -1 < α) (hlam : 0 < lam) (hαlam : 0 < α - lam + 3 / 2)
    (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ α * (gegenbauerPolynomial lam k).eval t =
      √π * 2 ^ (2 * α + 1) * Gamma (α + 1) ^ 2 * Gamma (k + 2 * lam) * Gamma (α + 3 / 2) *
          Gamma (lam + 1 / 2) * Gamma ((2 * α - 2 * lam + 3) / 2) /
        ((k.factorial : ℝ) * Gamma (2 * lam) * Gamma (2 * α + 2) * Gamma ((-(k : ℝ) + 1) / 2) *
          Gamma ((k + 2 * lam + 1) / 2) * Gamma ((2 * α + 3 + k) / 2) *
          Gamma ((2 * α - 2 * lam + 3 - k) / 2)) :=
  integral_one_sub_sq_rpow_mul_gegenbauer hα hlam hαlam k

/-- **[BDeSS09b, §6.3.3]**, p. 87, the duplication formula
`Γ(2z) = π^{−1/2} 2^{2z−1} Γ(z) Γ(z + 1/2)`. -/
theorem section_6_3_3_duplication (z : ℝ) :
    Gamma (2 * z) = π ^ (-(1 / 2 : ℝ)) * 2 ^ (2 * z - 1) * Gamma z * Gamma (z + 1 / 2) :=
  Gamma_two_mul_eq z

/-- **[BDeSS09b, §6.3.3 A)]**, p. 87, `k` even, the simplified series:
`𝓕_cyl[e^{−|x|²/2} P_k](ξ) = 2^{k/2} √π/(Γ((−k + 1)/2) Γ((k + m − 1)/2)) P_k(ξ)
∑_{ℓ ≥ k/2} (−1)^ℓ 2^ℓ ℓ! Γ((2ℓ + m − 1)/2)/((2ℓ)! Γ((2ℓ + 2 − k)/2)) |ξ|^{2ℓ−k}`
(`ℓ = k/2 + n`). -/
theorem section_6_3_3_even_series {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussMonogenic P) ξ =
      (2 ^ ((k : ℝ) / 2) * √π / (Gamma ((1 - (k : ℝ)) / 2) * Gamma (((k : ℝ) + m - 1) / 2)) *
        ∑' n : ℕ, (-1) ^ (k / 2 + n) * 2 ^ (k / 2 + n) * ((k / 2 + n).factorial : ℝ) *
          Gamma ((2 * ((k / 2 + n : ℕ) : ℝ) + m - 1) / 2) /
          (((2 * (k / 2 + n)).factorial : ℝ) * Gamma ((2 * ((k / 2 + n : ℕ) : ℝ) + 2 - k) / 2)) *
          ‖ξ‖ ^ (2 * n)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussMonogenic_even_series hm hk hP ξ

/-- **[BDeSS09b, §6.3.3 A)]**, p. 87, `k = 2j` even, "(6.7) becomes": with the integrals evaluated,
`𝓕_cyl[e^{−|x|²/2} P_k](ρη) = 2π^{(m−1)/2}/Γ((m−1)/2) k!(m−3)!/((k+m−3)! (2π)^{m/2})
∑_{ℓ ≥ k/2} (−1)^ℓ/(2ℓ)! ρ^{2ℓ} 2^{(k+m+2ℓ−2)/2} Γ((k+m+2ℓ)/2) √π 2^{2ℓ+m−2} Γ((2ℓ+m−1)/2)²
Γ(k+m−2) Γ((2ℓ+m)/2) Γ((m−1)/2) Γ(ℓ+1)/(k! Γ(m−2) Γ(2ℓ+m−1) Γ((−k+1)/2) Γ((k+m−1)/2)
Γ((2ℓ+m+k)/2) Γ((2ℓ+2−k)/2)) P_k(η)` (`ℓ = n + j`, the series summable). -/
theorem section_6_3_3_even_gamma_series {m : ℕ} (hm : 3 ≤ m) {k j : ℕ} (hk : k = 2 * j)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) {η : EuclideanSpace ℝ (Fin m)}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Summable (fun n : ℕ => (-1) ^ (n + j) / ((2 * (n + j)).factorial : ℝ) * ρ ^ (2 * (n + j)) *
        (2 ^ (((k : ℝ) + m + 2 * ((n + j : ℕ) : ℝ) - 2) / 2) *
          Gamma (((k : ℝ) + m + 2 * ((n + j : ℕ) : ℝ)) / 2)) *
        (√π * 2 ^ (2 * ((n + j : ℕ) : ℝ) + m - 2) *
            Gamma ((2 * ((n + j : ℕ) : ℝ) + m - 1) / 2) ^ 2 * Gamma ((k : ℝ) + m - 2) *
            Gamma ((2 * ((n + j : ℕ) : ℝ) + m) / 2) * Gamma (((m : ℝ) - 1) / 2) *
            Gamma (((n + j : ℕ) : ℝ) + 1) /
          ((k.factorial : ℝ) * Gamma ((m : ℝ) - 2) * Gamma (2 * ((n + j : ℕ) : ℝ) + m - 1) *
            Gamma ((-(k : ℝ) + 1) / 2) * Gamma (((k : ℝ) + m - 1) / 2) *
            Gamma ((2 * ((n + j : ℕ) : ℝ) + m + k) / 2) *
            Gamma ((2 * ((n + j : ℕ) : ℝ) + 2 - k) / 2)))) ∧
    cylFourier m (gaussMonogenic P) (ρ • η) =
      ((k.factorial * (m - 3).factorial : ℕ) / ((k + m - 3).factorial : ℝ) *
        fourierBesselConst m * cylSphereArea m *
        ∑' n : ℕ, (-1) ^ (n + j) / ((2 * (n + j)).factorial : ℝ) * ρ ^ (2 * (n + j)) *
          (2 ^ (((k : ℝ) + m + 2 * ((n + j : ℕ) : ℝ) - 2) / 2) *
            Gamma (((k : ℝ) + m + 2 * ((n + j : ℕ) : ℝ)) / 2)) *
          (√π * 2 ^ (2 * ((n + j : ℕ) : ℝ) + m - 2) *
              Gamma ((2 * ((n + j : ℕ) : ℝ) + m - 1) / 2) ^ 2 * Gamma ((k : ℝ) + m - 2) *
              Gamma ((2 * ((n + j : ℕ) : ℝ) + m) / 2) * Gamma (((m : ℝ) - 1) / 2) *
              Gamma (((n + j : ℕ) : ℝ) + 1) /
            ((k.factorial : ℝ) * Gamma ((m : ℝ) - 2) * Gamma (2 * ((n + j : ℕ) : ℝ) + m - 1) *
              Gamma ((-(k : ℝ) + 1) / 2) * Gamma (((k : ℝ) + m - 1) / 2) *
              Gamma ((2 * ((n + j : ℕ) : ℝ) + m + k) / 2) *
              Gamma ((2 * ((n + j : ℕ) : ℝ) + 2 - k) / 2)))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  cylFourier_gaussMonogenic_even_gamma_series hm hk hP hη hρ

/-- **[BDeSS09b, Conclusion 6.3 A)]**, p. 88, `k` even:
`𝓕_cyl[e^{−|x|²/2} P_k](ξ) = ₁F₁((k − 1 + m)/2; (k + 1)/2; −|ξ|²/2) P_k(ξ)`. -/
theorem conclusion_6_3_a {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussMonogenic P) ξ =
      kummerM (((k : ℝ) - 1 + m) / 2) (((k : ℝ) + 1) / 2) (-‖ξ‖ ^ 2 / 2) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussMonogenic_even_kummerM hm hk hP ξ

/-- **[BDeSS09b, Conclusion 6.3 A)]**, p. 88, `k` even:
`𝓕_cyl[e^{−|x|²/2} P_k](ξ) = ₁F₁(1 − m/2; (k + 1)/2; |ξ|²/2) e^{−|ξ|²/2} P_k(ξ)`. -/
theorem conclusion_6_3_a_exp {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussMonogenic P) ξ =
      (kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 1) / 2) (‖ξ‖ ^ 2 / 2) * Real.exp (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussMonogenic_even hm hk hP ξ

/-- **[BDeSS09b, §6.3.3 B)]**, p. 87, `k` odd, the Funk–Hecke step:
`𝓕_cyl[e^{−|x|²/2} P_k](ρη) = ρ A_{m−1}/(2π)^{m/2} P_k(η) ∫₀^∞ e^{−r²/2} r^{k+m}
∫_{−1}^{1} sinc(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} (P_{k+1,m}(t) − t P_{k,m}(t)) dt dr`. -/
theorem section_6_3_3_odd_funkHecke {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (gaussMonogenic P) (ρ • η) =
      (ρ * cylSphereArea m * fourierBesselConst m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
        r ^ (k + m) * ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          ((legendreSpace m (k + 1)).eval t - t * (legendreSpace m k).eval t)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  cylFourier_gaussMonogenic_odd_funkHecke hm hk hP hη hρ

/-- **[BDeSS09b, §6.3.3]**, p. 87, the Gegenbauer recurrence
`(k + 2λ) t C_k^λ(t) − (k + 1) C_{k+1}^λ(t) = 2λ (1 − t²) C_{k−1}^{λ+1}(t)`, at `k + 1`. -/
theorem section_6_3_3_recurrence (lam : ℝ) (k : ℕ) (t : ℝ) :
    ((k + 1 : ℕ) + 2 * lam) * t * (gegenbauerPolynomial lam (k + 1)).eval t -
        ((k + 1 : ℕ) + 1) * (gegenbauerPolynomial lam (k + 2)).eval t =
      2 * lam * (1 - t ^ 2) * (gegenbauerPolynomial (lam + 1) k).eval t :=
  gegenbauerPolynomial_eval_recurrence_one_sub_sq lam k t

/-- **[BDeSS09b, §6.3.3]**, p. 88: `P_{k+1,m}(t) − t P_{k,m}(t)
= −k!(m − 2)!/(k + m − 2)! (1 − t²) C_{k−1}^{m/2}(t)`. -/
theorem section_6_3_3_legendre_difference {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    (legendreSpace m (k + 1)).eval t - t * (legendreSpace m k).eval t =
      -(((k.factorial * (m - 2).factorial : ℕ) : ℝ) / ((k + m - 2).factorial : ℝ)) *
        (1 - t ^ 2) * (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t :=
  legendreSpace_succ_sub_mul hm hk t

/-- **[BDeSS09b, §6.3.3 B)]**, p. 88, `k` odd: `𝓕_cyl[e^{−|x|²/2} P_k](ξ) = −k!(m − 2)!/(k + m − 2)!
A_{m−1}/(2π)^{m/2} ρ P_k(η) ∫₀^∞ e^{−r²/2} r^{k+m} ∫_{−1}^{1} sinc(rρ√(1 − t²)) (1 − t²)^{(m−1)/2}
C_{k−1}^{m/2}(t) dt dr`. -/
theorem section_6_3_3_odd_gegenbauer {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (gaussMonogenic P) (ρ • η) =
      (-(((k.factorial * (m - 2).factorial : ℕ) : ℝ) / ((k + m - 2).factorial : ℝ)) *
        cylSphereArea m * fourierBesselConst m * ρ * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
        r ^ (k + m) * ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) * (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  cylFourier_gaussMonogenic_odd_gegenbauer hm hk hP hη hρ

/-- **[BDeSS09b, §6.3.3 B)]**, p. 88, `k = 2j + 1` odd, by (6.6) and the orthogonality:
`𝓕_cyl[e^{−|x|²/2} P_k](ρη) = −k!(m−2)!/(k+m−2)! A_{m−1}/(2π)^{m/2} P_k(ξ)/|ξ|^{k−1}
∑_ℓ (−1)^ℓ ρ^{2ℓ}/(2ℓ+1)! ∫₀^∞ e^{−r²/2} r^{2ℓ+k+m} dr ∫_{−1}^{1} (1 − t²)^{(2ℓ+m−1)/2} C_{k−1}^{m/2}(t) dt`
(`P_k(ξ)/|ξ|^{k−1} = ρ P_k(η)`). -/
theorem section_6_3_3_odd_series_integrals {m : ℕ} (hm : 3 ≤ m) {k j : ℕ}
    (hk : k = 2 * j + 1) {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasSum (fun l : ℕ => (-1) ^ l * ρ ^ (2 * l) / ((2 * l + 1).factorial : ℝ) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 1) / 2) *
          (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t)
      (∑' l : ℕ, (-1) ^ l * ρ ^ (2 * l) / ((2 * l + 1).factorial : ℝ) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 1) / 2) *
          (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t) ∧
    cylFourier m (gaussMonogenic P) (ρ • η) =
      (-(((k.factorial * (m - 2).factorial : ℕ) : ℝ) / ((k + m - 2).factorial : ℝ)) *
        cylSphereArea m * fourierBesselConst m * ρ *
        ∑' l : ℕ, (-1) ^ l * ρ ^ (2 * l) / ((2 * l + 1).factorial : ℝ) *
          (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m)) *
          ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 1) / 2) *
            (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  cylFourier_gaussMonogenic_odd_series_integrals hm hk hP hη hρ

/-- **[BDeSS09b, §6.3.3 B)]**, p. 88, `k = 2j + 1` odd, with (6.8): `𝓕_cyl[e^{−|x|²/2} P_k](ρη)
= −k!(m−2)!/((k+m−2)! (2π)^{m/2}) 2π^{(m−1)/2}/Γ((m−1)/2) P_k(ξ)/|ξ|^{k−1} ∑_{ℓ ≥ (k−1)/2}
(−1)^ℓ ρ^{2ℓ}/(2ℓ+1)! 2^{(2ℓ+k+m−1)/2} Γ((2ℓ+k+m+1)/2) √π 2^{2ℓ+m} Γ((2ℓ+m+1)/2)² Γ(k+m−1)
Γ((2ℓ+m+2)/2) Γ((m+1)/2) ℓ!/((k−1)! Γ(m) Γ(2ℓ+m+1) Γ((−k+2)/2) Γ((k+m)/2) Γ((2ℓ+m+1+k)/2)
Γ((2ℓ−k+3)/2))` (`ℓ = n + j`). -/
theorem section_6_3_3_odd_gamma_series {m : ℕ} (hm : 3 ≤ m) {k j : ℕ} (hk : k = 2 * j + 1)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) {η : EuclideanSpace ℝ (Fin m)}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Summable (fun n : ℕ => (-1) ^ (n + j) * ρ ^ (2 * (n + j)) /
        ((2 * (n + j) + 1).factorial : ℝ) *
        (2 ^ ((2 * ((n + j : ℕ) : ℝ) + k + m - 1) / 2) *
          Gamma ((2 * ((n + j : ℕ) : ℝ) + k + m + 1) / 2)) *
        (√π * 2 ^ (2 * ((n + j : ℕ) : ℝ) + m) * Gamma ((2 * ((n + j : ℕ) : ℝ) + m + 1) / 2) ^ 2 *
            Gamma ((k : ℝ) + m - 1) * Gamma ((2 * ((n + j : ℕ) : ℝ) + m + 2) / 2) *
            Gamma (((m : ℝ) + 1) / 2) * ((n + j).factorial : ℝ) /
          (((k - 1).factorial : ℝ) * Gamma (m : ℝ) * Gamma (2 * ((n + j : ℕ) : ℝ) + m + 1) *
            Gamma ((-(k : ℝ) + 2) / 2) * Gamma (((k : ℝ) + m) / 2) *
            Gamma ((2 * ((n + j : ℕ) : ℝ) + m + 1 + k) / 2) *
            Gamma ((2 * ((n + j : ℕ) : ℝ) - k + 3) / 2)))) ∧
    cylFourier m (gaussMonogenic P) (ρ • η) =
      (-(((k.factorial * (m - 2).factorial : ℕ) : ℝ) / ((k + m - 2).factorial : ℝ)) *
        fourierBesselConst m * cylSphereArea m * ρ *
        ∑' n : ℕ, (-1) ^ (n + j) * ρ ^ (2 * (n + j)) / ((2 * (n + j) + 1).factorial : ℝ) *
          (2 ^ ((2 * ((n + j : ℕ) : ℝ) + k + m - 1) / 2) *
            Gamma ((2 * ((n + j : ℕ) : ℝ) + k + m + 1) / 2)) *
          (√π * 2 ^ (2 * ((n + j : ℕ) : ℝ) + m) *
              Gamma ((2 * ((n + j : ℕ) : ℝ) + m + 1) / 2) ^ 2 *
              Gamma ((k : ℝ) + m - 1) * Gamma ((2 * ((n + j : ℕ) : ℝ) + m + 2) / 2) *
              Gamma (((m : ℝ) + 1) / 2) * ((n + j).factorial : ℝ) /
            (((k - 1).factorial : ℝ) * Gamma (m : ℝ) * Gamma (2 * ((n + j : ℕ) : ℝ) + m + 1) *
              Gamma ((-(k : ℝ) + 2) / 2) * Gamma (((k : ℝ) + m) / 2) *
              Gamma ((2 * ((n + j : ℕ) : ℝ) + m + 1 + k) / 2) *
              Gamma ((2 * ((n + j : ℕ) : ℝ) - k + 3) / 2)))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  cylFourier_gaussMonogenic_odd_gamma_series hm hk hP hη hρ

/-- **[BDeSS09b, §6.3.3 B)]**, p. 88, `k = 2j + 1` odd, simplified: `𝓕_cyl[e^{−|x|²/2} P_k](ξ)
= √(2π) 2^{k/2}/(Γ(−k/2) Γ((k+m)/2)) P_k(ξ) ∑_{ℓ ≥ (k−1)/2} (−1)^ℓ 2^ℓ ℓ! Γ((2ℓ+m+1)/2)/
((2ℓ+1)! Γ((2ℓ−k+3)/2)) |ξ|^{2ℓ−k+1}` (`ℓ = j + n`). -/
theorem section_6_3_3_odd_series {m : ℕ} (hm : 3 ≤ m) {k j : ℕ} (hk : k = 2 * j + 1)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussMonogenic P) ξ =
      (√(2 * π) * 2 ^ ((k : ℝ) / 2) / (Gamma (-(k : ℝ) / 2) * Gamma (((k : ℝ) + m) / 2)) *
        ∑' n : ℕ, (-1) ^ (j + n) * 2 ^ (j + n) * ((j + n) ! : ℝ) *
          Gamma ((2 * ((j + n : ℕ) : ℝ) + m + 1) / 2) /
          (((2 * (j + n) + 1) ! : ℝ) * Gamma ((2 * ((j + n : ℕ) : ℝ) - k + 3) / 2)) *
          ‖ξ‖ ^ (2 * n)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussMonogenic_odd_series hm hk hP ξ

/-- **[BDeSS09b, §6.3.3 B), Conclusion 6.3 B)]**, pp. 88–89, `k` odd:
`𝓕_cyl[e^{−|x|²/2} P_k](ξ) = −₁F₁((k + m)/2; (k + 2)/2; −|ξ|²/2) P_k(ξ)`. -/
theorem conclusion_6_3_b {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussMonogenic P) ξ =
      (-kummerM (((k : ℝ) + m) / 2) (((k : ℝ) + 2) / 2) (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussMonogenic_odd_kummerM hm hk hP ξ

/-- **[BDeSS09b, Conclusion 6.3 B)]**, p. 89, `k` odd:
`𝓕_cyl[e^{−|x|²/2} P_k](ξ) = −₁F₁(1 − m/2; (k + 2)/2; |ξ|²/2) e^{−|ξ|²/2} P_k(ξ)`. -/
theorem conclusion_6_3_b_exp {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussMonogenic P) ξ =
      (-(kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 2) / 2) (‖ξ‖ ^ 2 / 2) *
        Real.exp (-‖ξ‖ ^ 2 / 2))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussMonogenic_odd hm hk hP ξ

/-! #### §6.3.4: the Gaussian times `x P_k`, `φ_{1,k,j}` -/

/-- **[BDeSS09b, §6.3.4]**, p. 89: `φ_{1,k,j}` is, up to constants, `e^{−|x|²/2} x P_k(x)`. -/
theorem section_6_3_4_basis {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m 1 P x = ((√2 ^ (k + 1) : ℝ) : ℂ) • gaussVecMonogenic P x :=
  cliffordHermiteFunction_one_eq_gaussVecMonogenic hP x

/-- **[BDeSS09b, §6.3.4 A)]**, p. 89, `k` even: `𝓕_cyl[e^{−|x|²/2} x P_k](ξ)
= (k + m − 1)/(k + 1) ₁F₁((k + m + 1)/2; (k + 3)/2; −|ξ|²/2) ξ P_k(ξ)`. -/
theorem section_6_3_4_even {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussVecMonogenic P) ξ =
      (((k : ℝ) + m - 1) / ((k : ℝ) + 1) *
        kummerM (((k : ℝ) + m + 1) / 2) (((k : ℝ) + 3) / 2) (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussVecMonogenic_even_kummerM hm hk hP ξ

/-- **[BDeSS09b, §6.3.4 A)]**, p. 89, `k` even: `𝓕_cyl[e^{−|x|²/2} x P_k](ξ)
= (k + m − 1)/(k + 1) ₁F₁(1 − m/2; (k + 3)/2; |ξ|²/2) ξ P_k(ξ) e^{−|ξ|²/2}`. -/
theorem section_6_3_4_even_exp {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussVecMonogenic P) ξ =
      (((k : ℝ) + m - 1) / ((k : ℝ) + 1) *
        kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 3) / 2) (‖ξ‖ ^ 2 / 2) *
        Real.exp (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussVecMonogenic_even hm hk hP ξ

/-- **[BDeSS09b, §6.3.4 B)]**, p. 89, `k` odd: `𝓕_cyl[e^{−|x|²/2} x P_k](ξ)
= ₁F₁((k + m)/2; (k + 2)/2; −|ξ|²/2) ξ P_k(ξ)`. -/
theorem section_6_3_4_odd {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussVecMonogenic P) ξ =
      kummerM (((k : ℝ) + m) / 2) (((k : ℝ) + 2) / 2) (-‖ξ‖ ^ 2 / 2) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussVecMonogenic_odd_kummerM hm hk hP ξ

/-- **[BDeSS09b, §6.3.4 B)]**, p. 89, `k` odd: `𝓕_cyl[e^{−|x|²/2} x P_k](ξ)
= ₁F₁(1 − m/2; (k + 2)/2; |ξ|²/2) ξ P_k(ξ) e^{−|ξ|²/2}`. -/
theorem section_6_3_4_odd_exp {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussVecMonogenic P) ξ =
      (kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 2) / 2) (‖ξ‖ ^ 2 / 2) *
        Real.exp (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussVecMonogenic_odd hm hk hP ξ

/-! #### §6.3.5: `φ_{2p,k,j}` -/

/-- **[BDeSS09b, §6.3.5]**, p. 89: `φ_{2p,k,j}` is, up to constants,
`H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}`, with `H_{2p,k}(√2 x) = 2ᵖ p! L_p^{m/2+k−1}(|x|²)` (2.11):
`φ_{2p,P}(x) = 2^{k/2} 2ᵖ p! L_p^{m/2+k−1}(|x|²) P(x) e^{−|x|²/2}`. -/
theorem section_6_3_5_basis {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m (2 * p) P x = ((√2 ^ k : ℝ) : ℂ) •
      gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P x :=
  cliffordHermiteFunction_two_mul_eq hP p x

/-- **[BDeSS09b, (6.9)]**, p. 89, [MOS, p. 245]: `∫₀^∞ e^{−zu} u^λ L_n^{(α)}(u) du
= Γ(λ + 1) Γ(α + n + 1)/(n! Γ(α + 1)) z^{−λ−1} ₂F₁(−n, λ + 1; α + 1; z⁻¹)`. -/
theorem equation_6_9 {z lam α : ℝ} (hz : 0 < z) (hlam : -1 < lam) (hα : -1 < α) (n : ℕ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(z * u)) * u ^ lam * (generalizedLaguerre α n).eval u =
      Gamma (lam + 1) * Gamma (α + n + 1) / ((n ! : ℝ) * Gamma (α + 1)) * z ^ (-lam - 1) *
        terminating2F1 n (lam + 1) (α + 1) z⁻¹ :=
  integral_exp_neg_mul_rpow_mul_generalizedLaguerre hz hlam hα n

/-- **[BDeSS09b, §6.3.5 A)]**, p. 90, `k` even: `𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ)
= 2^{p+k/2} √π Γ(m/2 + k + p)/(Γ((−k + 1)/2) Γ((k + m − 1)/2) Γ(m/2 + k)) P_k(ξ)
∑_{ℓ ≥ k/2} (−1)^ℓ 2^ℓ ℓ! Γ((2ℓ + m − 1)/2)/((2ℓ)! Γ((2ℓ + 2 − k)/2))
₂F₁(−p, (k + 2ℓ + m)/2; m/2 + k; 2) |ξ|^{2ℓ−k}` (`ℓ = k/2 + n`). -/
theorem section_6_3_5_series {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (2 ^ ((p : ℝ) + (k : ℝ) / 2) * √π * Gamma ((m : ℝ) / 2 + k + p) /
          (Gamma ((1 - (k : ℝ)) / 2) * Gamma (((k : ℝ) + m - 1) / 2) * Gamma ((m : ℝ) / 2 + k)) *
        ∑' n : ℕ, (-1) ^ (k / 2 + n) * 2 ^ (k / 2 + n) * ((k / 2 + n)! : ℝ) *
          Gamma ((2 * ((k / 2 + n : ℕ) : ℝ) + m - 1) / 2) /
          (((2 * (k / 2 + n))! : ℝ) * Gamma ((2 * ((k / 2 + n : ℕ) : ℝ) + 2 - k) / 2)) *
          terminating2F1 p (((k : ℝ) + 2 * ((k / 2 + n : ℕ) : ℝ) + m) / 2) ((m : ℝ) / 2 + k) 2 *
          ‖ξ‖ ^ (2 * n)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussRadialMonogenic_hermiteLaguerre_even_series hm hk hP p ξ

/-- **[BDeSS09b, (6.10)]**, p. 90, `k = 2j` even, after the substitution `ℓ' = ℓ − k/2`:
`𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = 2^{p+k/2} √π Γ(m/2 + k + p) (−2)^{k/2}/(Γ((−k + 1)/2)
Γ((k + m − 1)/2) Γ(m/2 + k)) P_k(ξ) ∑_{ℓ'} (−2)^{ℓ'} (ℓ' + k/2)! Γ((2ℓ' + k + m − 1)/2)/((2ℓ' + k)! ℓ'!)
₂F₁(−p, (2ℓ' + 2k + m)/2; m/2 + k; 2) |ξ|^{2ℓ'}`. -/
theorem equation_6_10 {m : ℕ} (hm : 3 ≤ m) {k j : ℕ} (hk : k = 2 * j)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (2 ^ ((p : ℝ) + (k : ℝ) / 2) * √π * Gamma ((m : ℝ) / 2 + k + p) * (-2) ^ j /
          (Gamma ((1 - (k : ℝ)) / 2) * Gamma (((k : ℝ) + m - 1) / 2) * Gamma ((m : ℝ) / 2 + k)) *
        ∑' n : ℕ, (-2) ^ n * ((n + j)! : ℝ) * Gamma ((2 * (n : ℝ) + k + m - 1) / 2) /
          (((2 * n + k)! : ℝ) * (n ! : ℝ)) *
          terminating2F1 p ((2 * (n : ℝ) + 2 * k + m) / 2) ((m : ℝ) / 2 + k) 2 * ‖ξ‖ ^ (2 * n)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_hermiteLaguerre_even_series_shift hm hk hP p ξ

/-- **[BDeSS09b, §6.3.5 A)]**, p. 90, `k = 2j` even, inserting the polynomial form of the `₂F₁` in
(6.10) and exchanging the sum and series: `𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ)
= 2^{p+k/2} √π Γ(m/2 + k + p) (−2)^{k/2}/(Γ((−k + 1)/2) Γ((k + m − 1)/2)) P_k(ξ) ∑_{u ≤ p} C(p, u)
(−2)ᵘ/Γ(m/2 + k + u) ∑_ℓ (−2)^ℓ (ℓ + k/2)! Γ((2ℓ + k + m − 1)/2) Γ((2ℓ + 2k + 2u + m)/2)/
((2ℓ + k)! ℓ! Γ((2ℓ + 2k + m)/2)) |ξ|^{2ℓ}`. -/
theorem section_6_3_5_double_sum {m : ℕ} (hm : 3 ≤ m) {k j : ℕ} (hk : k = 2 * j)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (2 ^ ((p : ℝ) + (k : ℝ) / 2) * √π * Gamma ((m : ℝ) / 2 + k + p) * (-2) ^ j /
          (Gamma ((1 - (k : ℝ)) / 2) * Gamma (((k : ℝ) + m - 1) / 2)) *
        ∑ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u / Gamma ((m : ℝ) / 2 + k + u) *
          ∑' n : ℕ, (-2 : ℝ) ^ n * ((n + j)! : ℝ) * Gamma ((2 * n + k + m - 1) / 2) *
            Gamma ((2 * n + 2 * k + 2 * u + m) / 2) /
            (((2 * n + k)! : ℝ) * (n ! : ℝ) * Gamma ((2 * n + 2 * k + m) / 2)) *
            ‖ξ‖ ^ (2 * n)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_hermiteLaguerre_even_double_sum hm hk hP p ξ

/-- **[BDeSS09b, §6.3.5]**, p. 90: the hypergeometric series `₂F₁(a, b; c; z) = ∑_ℓ (a)_ℓ (b)_ℓ/(c)_ℓ
z^ℓ/ℓ!` reduces to a polynomial for `a = −n` a non-positive integer. -/
theorem section_6_3_5_hyp2F1 (n : ℕ) (b c z : ℝ) :
    HasSum (fun u : ℕ => (ascPochhammer ℝ u).eval (-(n : ℝ)) * (ascPochhammer ℝ u).eval b /
      ((ascPochhammer ℝ u).eval c * (u ! : ℝ)) * z ^ u) (terminating2F1 n b c z) :=
  hasSum_terminating2F1 n b c z

/-- **[BDeSS09b, §6.3.5]**, p. 90: `(−s)_ℓ = 0` for `ℓ > s` and `(−s)_ℓ = (−1)^ℓ s!/(s − ℓ)!` for
`ℓ ≤ s`. -/
theorem section_6_3_5_pochhammer (s l : ℕ) :
    (s < l → (ascPochhammer ℝ l).eval (-(s : ℝ)) = 0) ∧
      (l ≤ s → (ascPochhammer ℝ l).eval (-(s : ℝ)) = (-1) ^ l * ((s ! : ℝ) / ((s - l)! : ℝ))) :=
  ascPochhammer_eval_neg_nat s l

/-- **[BDeSS09b, §6.3.5]**, p. 90: `₂F₁(−s, b; c; z) = ∑_{ℓ ≤ s} (−1)^ℓ C(s, ℓ) (b)_ℓ/(c)_ℓ z^ℓ`. -/
theorem section_6_3_5_polynomial (s : ℕ) (b c z : ℝ) :
    terminating2F1 s b c z = ∑ l ∈ range (s + 1), (-1) ^ l * (s.choose l : ℝ) *
      ((ascPochhammer ℝ l).eval b / (ascPochhammer ℝ l).eval c) * z ^ l :=
  terminating2F1_eq_sum_neg_one_pow s b c z

/-- **[BDeSS09b, §6.3.5]**, p. 90: `₂F₁(−s, b; c; z)
= ∑_{ℓ ≤ s} (−1)^ℓ C(s, ℓ) Γ(b + ℓ) Γ(c)/(Γ(b) Γ(c + ℓ)) z^ℓ`, `b, c > 0` (in particular the form of
`₂F₁(−p, (2ℓ' + 2k + m)/2; m/2 + k; 2)` printed there). -/
theorem section_6_3_5_polynomial_Gamma (s : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (z : ℝ) :
    terminating2F1 s b c z = ∑ l ∈ range (s + 1), (-1) ^ l * (s.choose l : ℝ) *
      (Gamma (b + l) * Gamma c / (Gamma b * Gamma (c + l))) * z ^ l :=
  terminating2F1_eq_sum_Gamma s hb hc z

/-- **[BDeSS09b, §6.3.5]**, p. 90, the series over `ℓ` in closed form (`k = 2j` even):
`∑_ℓ (−2)^ℓ (ℓ + k/2)! Γ((2ℓ + k + m − 1)/2) Γ((2ℓ + 2k + 2u + m)/2)/((2ℓ + k)! ℓ!
Γ((2ℓ + 2k + m)/2)) |ξ|^{2ℓ} = 2^{−k} √π Γ((m − 1 + k)/2) Γ((2k + m + 2u)/2)/(Γ((k + 1)/2)
Γ((2k + m)/2)) ₂F₂((2k + m + 2u)/2, (m − 1 + k)/2; (2k + m)/2, (k + 1)/2; −|ξ|²/2)`. -/
theorem section_6_3_5_closed {m : ℕ} (hm : 2 ≤ m) {k j : ℕ} (hk : k = 2 * j) (u : ℕ) (y : ℝ) :
    HasSum (fun l : ℕ => (-2 : ℝ) ^ l * ((l + j)! : ℝ) * Gamma ((2 * l + k + m - 1) / 2) *
        Gamma ((2 * l + 2 * k + 2 * u + m) / 2) /
        (((2 * l + k)! : ℝ) * (l ! : ℝ) * Gamma ((2 * l + 2 * k + m) / 2)) * y ^ (2 * l))
      (((2 : ℝ) ^ k)⁻¹ * √π * Gamma ((m - 1 + k) / 2) * Gamma ((2 * k + m + 2 * u) / 2) /
        (Gamma ((k + 1) / 2) * Gamma ((2 * k + m) / 2)) *
        hyp2F2 ((2 * k + m + 2 * u) / 2) ((m - 1 + k) / 2) ((2 * k + m) / 2) ((k + 1) / 2)
          (-y ^ 2 / 2)) :=
  hasSum_cylSpectrum_even_closed hm hk u y

/-- **[BDeSS09b, §6.3.5]**, p. 91: `₂F₂(a, b; c, d; z) = ∑_ℓ (a)_ℓ (b)_ℓ/((c)_ℓ (d)_ℓ) z^ℓ/ℓ!`. -/
theorem section_6_3_5_hyp2F2 (a b : ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (z : ℝ) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b /
      ((ascPochhammer ℝ n).eval c * (ascPochhammer ℝ n).eval d * (n ! : ℝ)) * z ^ n)
      (hyp2F2 a b c d z) :=
  hasSum_hyp2F2 a b hc hd z

/-- **[BDeSS09b, §6.3.5]**, p. 91: `Γ(1/2 + z) Γ(1/2 − z) = π/cos(πz)`. -/
theorem section_6_3_5_reflection (z : ℝ) :
    Gamma (1 / 2 + z) * Gamma (1 / 2 - z) = π / Real.cos (π * z) :=
  Gamma_half_add_mul_Gamma_half_sub z

/-- **[BDeSS09b, (6.11)]**, p. 91, `k` even: `𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ)
= 2ᵖ ((m + 2k)/2)_p P_k(ξ) ∑_{u ≤ p} C(p, u) (−2)ᵘ
₂F₂((2k + m + 2u)/2, (m − 1 + k)/2; (2k + m)/2, (k + 1)/2; −|ξ|²/2)`. -/
theorem equation_6_11 {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (2 ^ p * (ascPochhammer ℝ p).eval (((m : ℝ) + 2 * k) / 2) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 ((2 * (k : ℝ) + m + 2 * u) / 2)
          (((m : ℝ) - 1 + k) / 2) ((2 * (k : ℝ) + m) / 2) (((k : ℝ) + 1) / 2) (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussRadialMonogenic_hermiteLaguerre_even hm hk hP p ξ

/-- **[BDeSS09b, Lemma 6.2, (6.12)]**, p. 91:
`₂F₂(a + n, b; a, c; z) = ∑_{u ≤ n} C(n, u) (b)_u z^u/((a)_u (c)_u) ₁F₁(b + u; c + u; z)`. -/
theorem lemma_6_2 (n : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b z : ℝ) :
    hyp2F2 (a + n) b a c z = ∑ u ∈ range (n + 1), (n.choose u : ℝ) *
      ((ascPochhammer ℝ u).eval b * z ^ u /
        ((ascPochhammer ℝ u).eval a * (ascPochhammer ℝ u).eval c) *
      kummerM (b + u) (c + u) z) :=
  hyp2F2_add_nat_left n ha hc b z

/-- **[BDeSS09b, Lemma 6.2, proof]**, p. 91, `n = 0`: `₂F₂(a, b; a, c; z) = ₁F₁(b; c; z)`. -/
theorem lemma_6_2_zero {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b z : ℝ) :
    hyp2F2 a b a c z = kummerM b c z :=
  hyp2F2_self_left ha hc b z

/-- **[BDeSS09b, Lemma 6.2, proof]**, p. 91, `n = 1`:
`₂F₂(a + 1, b; a, c; z) = ₁F₁(b; c; z) + b/(ac) z ₁F₁(b + 1; c + 1; z)`. -/
theorem lemma_6_2_one {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b z : ℝ) :
    hyp2F2 (a + 1) b a c z = kummerM b c z + b / (a * c) * z * kummerM (b + 1) (c + 1) z :=
  hyp2F2_add_one_left ha hc b z

/-- **[BDeSS09b, Lemma 6.2, proof]**, p. 91: `₂F₂(a + n + 1, b; a, c; z) = ₂F₂(a + n, b; a, c; z)
+ bz/(ac) ₂F₂(a + n + 1, b + 1; a + 1, c + 1; z)` (here with `A = a + n` arbitrary). -/
theorem lemma_6_2_step {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (A b z : ℝ) :
    hyp2F2 (A + 1) b a c z =
      hyp2F2 A b a c z + b * z / (a * c) * hyp2F2 (A + 1) (b + 1) (a + 1) (c + 1) z :=
  hyp2F2_succ_left_eq ha hc A b z

/-- **[BDeSS09b, Proposition 6.3]**, p. 92: `∑_{n ≤ p} C(p, n)(−2)ⁿ ₂F₂(a + n, b; a, c; z)
= (−1)ᵖ ∑_{u ≤ p} C(p, u) 2ᵘ (b)_u z^u/((a)_u (c)_u) ₁F₁(b + u; c + u; z)
= (−1)ᵖ ∑_{u ≤ p} C(p, u) 2ᵘ (b)_u z^u/((a)_u (c)_u) ₁F₁(c − b; c + u; −z) exp(z)`. -/
theorem proposition_6_3 (p : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b z : ℝ) :
    ∑ n ∈ range (p + 1), (p.choose n : ℝ) * (-2) ^ n * hyp2F2 (a + n) b a c z =
      (-1) ^ p * ∑ u ∈ range (p + 1), (p.choose u : ℝ) * 2 ^ u *
        ((ascPochhammer ℝ u).eval b * z ^ u /
          ((ascPochhammer ℝ u).eval a * (ascPochhammer ℝ u).eval c) *
        kummerM (b + u) (c + u) z) ∧
    ∑ n ∈ range (p + 1), (p.choose n : ℝ) * (-2) ^ n * hyp2F2 (a + n) b a c z =
      (-1) ^ p * ∑ u ∈ range (p + 1), (p.choose u : ℝ) * 2 ^ u *
        ((ascPochhammer ℝ u).eval b * z ^ u /
          ((ascPochhammer ℝ u).eval a * (ascPochhammer ℝ u).eval c) *
        (kummerM (c - b) (c + u) (-z) * Real.exp z)) :=
  sum_choose_mul_neg_two_pow_mul_hyp2F2 p ha hc b z

/-- **[BDeSS09b, Proposition 6.3, proof]**, p. 92, the exchange of the two summations:
`∑_{n ≤ p} C(p, n)(−2)ⁿ ∑_{u ≤ n} C(n, u) F_u = (−1)ᵖ ∑_{u ≤ p} C(p, u) 2ᵘ F_u`. -/
theorem proposition_6_3_exchange (p : ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ range (p + 1), (p.choose n : ℝ) * (-2) ^ n *
        ∑ u ∈ range (n + 1), (n.choose u : ℝ) * F u =
      (-1) ^ p * ∑ u ∈ range (p + 1), (p.choose u : ℝ) * 2 ^ u * F u :=
  sum_choose_mul_neg_two_pow_mul_sum_choose p F

/-- **[BDeSS09b, Proposition 6.3, proof]**, p. 92, the identity found with Maple:
`∑_{n=u}^{p} C(p, n) C(n, u) (−2)ⁿ = 2ᵘ (−1)ᵖ C(p, u)`. -/
theorem proposition_6_3_maple (p u : ℕ) :
    ∑ n ∈ Ico u (p + 1), (p.choose n : ℝ) * (n.choose u : ℝ) * (-2) ^ n =
      2 ^ u * (-1) ^ p * (p.choose u : ℝ) :=
  sum_Ico_choose_mul_choose_mul_neg_two_pow p u

/-- **[BDeSS09b, §6.3.5 A)]**, p. 92, `k` even, in terms of Kummer's function:
`𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = (−2)ᵖ ((2k + m)/2)_p P_k(ξ) e^{−|ξ|²/2}
∑_{u ≤ p} C(p, u) ((m − 1 + k)/2)_u/(((2k + m)/2)_u ((k + 1)/2)_u) (−|ξ|²)ᵘ
₁F₁(1 − m/2; (k + 1)/2 + u; |ξ|²/2)`. -/
theorem section_6_3_5_even_kummer {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      ((-2) ^ p * (ascPochhammer ℝ p).eval ((2 * (k : ℝ) + m) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2) *
        ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((m : ℝ) - 1 + k) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m) / 2) *
              (ascPochhammer ℝ u).eval (((k : ℝ) + 1) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 1) / 2 + u) (‖ξ‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_hermiteLaguerre_even_kummerM hm hk hP p ξ

/-- **[BDeSS09b, §6.3.5 A)]**, p. 92, `k` even: `𝓕_cyl[₁F₁(−p; m/2 + k; |x|²) P_k(x)
e^{−|x|²/2}](ξ) = (−1)ᵖ P_k(ξ) e^{−|ξ|²/2} ∑_{u ≤ p} C(p, u)
((m − 1 + k)/2)_u/(((2k + m)/2)_u ((k + 1)/2)_u) (−|ξ|²)ᵘ ₁F₁(1 − m/2; (k + 1)/2 + u; |ξ|²/2)`. -/
theorem section_6_3_5_even_kummer_neg {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) =>
        kummerM (-(p : ℝ)) ((m : ℝ) / 2 + k) (‖x‖ ^ 2) • gaussMonogenic P x) ξ =
      ((-1) ^ p * Real.exp (-‖ξ‖ ^ 2 / 2) * ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((m : ℝ) - 1 + k) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m) / 2) *
              (ascPochhammer ℝ u).eval (((k : ℝ) + 1) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 1) / 2 + u) (‖ξ‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_kummerM_even hm hk hP p ξ

/-- **[BDeSS09b, (6.13)]**, p. 93, [GR, p. 427, formula 4 with `u = 1`]:
`∫₀¹ x^{2ν−1} (1 − x²)^{μ−1} cos(ax) dx = ½ B(μ, ν) ₁F₂(ν; 1/2, ν + μ; −a²/4)`. -/
theorem equation_6_13 {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (a : ℝ) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * ν - 1) * (1 - x ^ 2) ^ (μ - 1) * Real.cos (a * x) =
      1 / 2 * (Gamma μ * Gamma ν / Gamma (μ + ν)) * hyp1F2 ν (1 / 2) (ν + μ) (-a ^ 2 / 4) :=
  integral_rpow_mul_one_sub_sq_rpow_mul_cos hν hμ a

/-- **[BDeSS09b, §6.3.5]**, p. 93, after the substitution `x = √(1 − t²)` and (6.13):
`∫_{−1}^{1} cos(a√(1 − t²)) (1 − t²)^β dt = √π Γ(β + 1)/Γ(β + 3/2) ₁F₂(β + 1; 1/2, β + 3/2; −a²/4)`
(printed for `β = (m − 3)/2`, `a = rρ`). -/
theorem section_6_3_5_cos_integral {β : ℝ} (hβ : -1 < β) (a : ℝ) :
    ∫ t in (-1 : ℝ)..1, Real.cos (a * √(1 - t ^ 2)) * (1 - t ^ 2) ^ β =
      √π * Gamma (β + 1) / Gamma (β + 3 / 2) * hyp1F2 (β + 1) (1 / 2) (β + 3 / 2) (-a ^ 2 / 4) :=
  integral_cos_mul_sqrt_one_sub_sq_mul_rpow hβ a

/-- **[BDeSS09b, §6.3.5]**, p. 93, `k = 0`, by the Funk–Hecke theorem:
`𝓕_cyl[H_{2p,0}(√2 x) e^{−|x|²/2}](ρη) = 2ᵖ p! A_{m−1}/(2π)^{m/2} ∫₀^∞ L_p^{m/2−1}(r²) e^{−r²/2}
r^{m−1} ∫_{−1}^{1} cos(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} dt dr`. -/
theorem section_6_3_5_zero_funkHecke {m : ℕ} (hm : 2 ≤ m) (p : ℕ) {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => ((hermiteLaguerre ((m : ℝ) / 2 - 1) p).eval (‖x‖ ^ 2) *
        Real.exp (-‖x‖ ^ 2 / 2)) • cliffordC m 1) (ρ • η) =
      (2 ^ p * (p ! : ℝ) * cylSphereArea m * fourierBesselConst m *
        ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (m - 1) *
          ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2)) • cliffordC m 1 :=
  cylFourier_hermiteLaguerre_zero_funkHecke hm p hη hρ

/-- **[BDeSS09b, §6.3.5]**, p. 93, the substitution `x = √(1 − t²)` and (6.13):
`∫_{−1}^{1} cos(a√(1 − t²)) (1 − t²)^{(m−3)/2} dt = 2 ∫₀¹ cos(ax) x^{m−2}/√(1 − x²) dx
= √π Γ((m − 1)/2)/Γ(m/2) ₁F₂((m − 1)/2; 1/2, m/2; −a²/4)` (printed with `a = rρ`). -/
theorem section_6_3_5_substitution {m : ℕ} (hm : 2 ≤ m) (a : ℝ) :
    ∫ t in (-1 : ℝ)..1, Real.cos (a * √(1 - t ^ 2)) * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) =
        2 * ∫ x in (0 : ℝ)..1, Real.cos (a * x) * x ^ (m - 2) / √(1 - x ^ 2) ∧
      2 * ∫ x in (0 : ℝ)..1, Real.cos (a * x) * x ^ (m - 2) / √(1 - x ^ 2) =
        √π * Gamma (((m : ℝ) - 1) / 2) / Gamma ((m : ℝ) / 2) *
          hyp1F2 (((m : ℝ) - 1) / 2) (1 / 2) ((m : ℝ) / 2) (-a ^ 2 / 4) :=
  intervalIntegral_cos_sqrt_one_sub_sq_substitution hm a

/-- **[BDeSS09b, §6.3.5]**, p. 93, `k = 0`: `𝓕_cyl[H_{2p,0}(√2 x) e^{−|x|²/2}](ξ)
= 2^{p−m/2+1} p!/Γ(m/2) ∫₀^∞ L_p^{m/2−1}(r²) e^{−r²/2} r^{m−1}
₁F₂((m − 1)/2; 1/2, m/2; −r²|ξ|²/4) dr`. -/
theorem section_6_3_5_zero {m : ℕ} (hm : 2 ≤ m) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) =>
        ((hermiteLaguerre ((m : ℝ) / 2 - 1) p).eval (‖x‖ ^ 2) *
          Real.exp (-‖x‖ ^ 2 / 2)) • cliffordC m 1) ξ =
      (2 ^ ((p : ℝ) - (m : ℝ) / 2 + 1) * (p ! : ℝ) / Gamma ((m : ℝ) / 2) *
        ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (m - 1) *
          hyp1F2 (((m : ℝ) - 1) / 2) (1 / 2) ((m : ℝ) / 2) (-(r ^ 2 * ‖ξ‖ ^ 2) / 4)) •
        cliffordC m 1 :=
  cylFourier_hermiteLaguerre_zero hm p ξ

/-- **[BDeSS09b, §6.3.5]**, p. 93, (6.11) at `k = 0`: `𝓕_cyl[H_{2p,0}(√2 x) e^{−|x|²/2}](ξ)
= 2ᵖ Γ(m/2 + p)/Γ(m/2) ∑_{u ≤ p} C(p, u) (−2)ᵘ ₂F₂((m + 2u)/2, (m − 1)/2; m/2, 1/2; −|ξ|²/2)`. -/
theorem section_6_3_5_zero_closed {m : ℕ} (hm : 3 ≤ m) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) =>
        ((hermiteLaguerre ((m : ℝ) / 2 - 1) p).eval (‖x‖ ^ 2) *
          Real.exp (-‖x‖ ^ 2 / 2)) • cliffordC m 1) ξ =
      (2 ^ p * Gamma ((m : ℝ) / 2 + p) / Gamma ((m : ℝ) / 2) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 (((m : ℝ) + 2 * u) / 2) (((m : ℝ) - 1) / 2)
          ((m : ℝ) / 2) (1 / 2) (-‖ξ‖ ^ 2 / 2)) • cliffordC m 1 :=
  cylFourier_hermiteLaguerre_zero_closed hm p ξ

/-- **[BDeSS09b, Proposition 6.4]**, p. 93: `∫₀^∞ L_p^{m/2−1}(r²) e^{−r²/2} r^{m−1}
₁F₂((m − 1)/2; 1/2, m/2; −r²|ξ|²/4) dr = 2^{m/2−1} Γ(m/2 + p)/p!
∑_{u ≤ p} C(p, u) (−2)ᵘ ₂F₂(m/2 + u, (m − 1)/2; m/2, 1/2; −|ξ|²/2)`. -/
theorem proposition_6_4 {m : ℕ} (hm : 3 ≤ m) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 - 1) p).eval (r ^ 2) *
        Real.exp (-r ^ 2 / 2) * r ^ (m - 1) *
        hyp1F2 (((m : ℝ) - 1) / 2) (1 / 2) ((m : ℝ) / 2) (-(r ^ 2 * ‖ξ‖ ^ 2) / 4) =
      2 ^ ((m : ℝ) / 2 - 1) * Gamma ((m : ℝ) / 2 + p) / (p ! : ℝ) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 ((m : ℝ) / 2 + u) (((m : ℝ) - 1) / 2)
          ((m : ℝ) / 2) (1 / 2) (-‖ξ‖ ^ 2 / 2) :=
  integral_generalizedLaguerre_mul_hyp1F2 hm p ξ

/-- **[BDeSS09b, §6.3.5 B)]**, p. 94, `k` odd: `𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ)
= −2ᵖ ((2k + m)/2)_p P_k(ξ) ∑_{u ≤ p} C(p, u) (−2)ᵘ
₂F₂((2k + m + 2u)/2, (k + m)/2; (2k + m)/2, (k + 2)/2; −|ξ|²/2)`
(`2ᵖ ((2k + m)/2)_p = 2ᵖ Γ(m/2 + k + p)/Γ((2k + m)/2)`). -/
theorem section_6_3_5_odd {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (-(2 ^ p * (ascPochhammer ℝ p).eval (((m : ℝ) + 2 * k) / 2) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 ((2 * (k : ℝ) + m + 2 * u) / 2)
          (((k : ℝ) + m) / 2) ((2 * (k : ℝ) + m) / 2) (((k : ℝ) + 2) / 2) (-‖ξ‖ ^ 2 / 2))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussRadialMonogenic_hermiteLaguerre_odd hm hk hP p ξ

/-- **[BDeSS09b, §6.3.5 B)]**, p. 93, `k = 2j + 1` odd, by (6.9):
`𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = √(2π) 2^{p+k/2} Γ(m/2+k+p)/(Γ(−k/2) Γ((k+m)/2)
Γ(m/2+k)) P_k(ξ) ∑_{ℓ ≥ (k−1)/2} (−1)^ℓ 2^ℓ ℓ! Γ((2ℓ+m+1)/2)/((2ℓ+1)! Γ((2ℓ+3−k)/2))
₂F₁(−p, (k+2ℓ+m+1)/2; m/2+k; 2) |ξ|^{2ℓ+1−k}` (`ℓ = j + n`). -/
theorem section_6_3_5_odd_series {m : ℕ} (hm : 3 ≤ m) {k j : ℕ} (hk : k = 2 * j + 1)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (√(2 * π) * 2 ^ ((p : ℝ) + (k : ℝ) / 2) * Gamma ((m : ℝ) / 2 + k + p) /
          (Gamma (-(k : ℝ) / 2) * Gamma (((k : ℝ) + m) / 2) * Gamma ((m : ℝ) / 2 + k)) *
        ∑' n : ℕ, (-1) ^ (j + n) * 2 ^ (j + n) * ((j + n) ! : ℝ) *
          Gamma ((2 * ((j + n : ℕ) : ℝ) + m + 1) / 2) /
          (((2 * (j + n) + 1) ! : ℝ) * Gamma ((2 * ((j + n : ℕ) : ℝ) - k + 3) / 2)) *
          terminating2F1 p (((k : ℝ) + 2 * ((j + n : ℕ) : ℝ) + m + 1) / 2) ((m : ℝ) / 2 + k) 2 *
          ‖ξ‖ ^ (2 * n)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_hermiteLaguerre_odd_series hm hk hP p ξ

/-- **[BDeSS09b, §6.3.5 B)]**, p. 94, `k = 2j + 1` odd, after `ℓ' = ℓ − (k − 1)/2`, the `₂F₁` written as a
sum and the sum and series exchanged: `𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ)
= √(2π) (−1)^{(k−1)/2} 2^{p+k−1/2} Γ(m/2+k+p)/(Γ(−k/2) Γ((k+m)/2)) P_k(ξ) ∑_{u ≤ p} C(p, u)
(−2)ᵘ/Γ(m/2+k+u) ∑_ℓ (−2)^ℓ (ℓ + k/2 − 1/2)! Γ((2ℓ+k+m)/2) Γ((2ℓ+2k+m+2u)/2)/((2ℓ+k)! ℓ!
Γ((2ℓ+2k+m)/2)) |ξ|^{2ℓ}`. -/
theorem section_6_3_5_odd_double_sum {m : ℕ} (hm : 3 ≤ m) {k j : ℕ} (hk : k = 2 * j + 1)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (√(2 * π) * (-1) ^ j * 2 ^ ((p : ℝ) + k - 1 / 2) * Gamma ((m : ℝ) / 2 + k + p) /
          (Gamma (-(k : ℝ) / 2) * Gamma (((k : ℝ) + m) / 2)) *
        ∑ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u / Gamma ((m : ℝ) / 2 + k + u) *
          ∑' n : ℕ, (-2 : ℝ) ^ n * ((n + j)! : ℝ) * Gamma ((2 * n + k + m) / 2) *
            Gamma ((2 * n + 2 * k + m + 2 * u) / 2) /
            (((2 * n + k)! : ℝ) * (n ! : ℝ) * Gamma ((2 * n + 2 * k + m) / 2)) *
            ‖ξ‖ ^ (2 * n)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_hermiteLaguerre_odd_double_sum hm hk hP p ξ

/-- **[BDeSS09b, §6.3.5 B)]**, p. 94, the series over `ℓ` in closed form (`k = 2j + 1` odd):
`∑_ℓ (−2)^ℓ (ℓ + k/2 − 1/2)! Γ((2ℓ + k + m)/2) Γ((2ℓ + 2k + m + 2u)/2)/((2ℓ + k)! ℓ!
Γ((2ℓ + 2k + m)/2)) |ξ|^{2ℓ} = 2^{−k} √π Γ((k + m)/2) Γ((2k + m + 2u)/2)/(Γ((k + 2)/2)
Γ((2k + m)/2)) ₂F₂((2k + m + 2u)/2, (k + m)/2; (2k + m)/2, (k + 2)/2; −|ξ|²/2)`. -/
theorem section_6_3_5_odd_closed {m : ℕ} (hm : 2 ≤ m) {k j : ℕ} (hk : k = 2 * j + 1) (u : ℕ)
    (y : ℝ) :
    HasSum (fun l : ℕ => (-2 : ℝ) ^ l * ((l + j)! : ℝ) * Gamma ((2 * l + k + m) / 2) *
        Gamma ((2 * l + 2 * k + m + 2 * u) / 2) /
        (((2 * l + k)! : ℝ) * (l ! : ℝ) * Gamma ((2 * l + 2 * k + m) / 2)) * y ^ (2 * l))
      (((2 : ℝ) ^ k)⁻¹ * √π * Gamma ((k + m) / 2) * Gamma ((2 * k + m + 2 * u) / 2) /
        (Gamma ((k + 2) / 2) * Gamma ((2 * k + m) / 2)) *
        hyp2F2 ((2 * k + m + 2 * u) / 2) ((k + m) / 2) ((2 * k + m) / 2) ((k + 2) / 2)
          (-y ^ 2 / 2)) :=
  hasSum_cylSpectrum_odd_closed hm hk u y

/-- **[BDeSS09b, §6.3.5 B)]**, p. 94, `k` odd, by Proposition 6.3:
`𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = −(−2)ᵖ ((2k + m)/2)_p P_k(ξ) e^{−|ξ|²/2}
∑_{u ≤ p} C(p, u) ((k + m)/2)_u/(((2k + m)/2)_u ((k + 2)/2)_u) (−|ξ|²)ᵘ
₁F₁(1 − m/2; (k + 2 + 2u)/2; |ξ|²/2)`. -/
theorem section_6_3_5_odd_kummer {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (-((-2) ^ p * (ascPochhammer ℝ p).eval ((2 * (k : ℝ) + m) / 2) *
        Real.exp (-‖ξ‖ ^ 2 / 2) * ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((k : ℝ) + m) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m) / 2) *
              (ascPochhammer ℝ u).eval (((k : ℝ) + 2) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 2 + 2 * u) / 2) (‖ξ‖ ^ 2 / 2))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_hermiteLaguerre_odd_kummerM hm hk hP p ξ

/-- **[BDeSS09b, §6.3.5 B)]**, p. 94, `k` odd: `𝓕_cyl[₁F₁(−p; m/2 + k; |x|²) P_k(x)
e^{−|x|²/2}](ξ) = (−1)^{p+1} P_k(ξ) e^{−|ξ|²/2} ∑_{u ≤ p} C(p, u)
((k + m)/2)_u/(((2k + m)/2)_u ((k + 2)/2)_u) (−|ξ|²)ᵘ ₁F₁(1 − m/2; (k + 2 + 2u)/2; |ξ|²/2)`. -/
theorem section_6_3_5_odd_kummer_neg {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) =>
        kummerM (-(p : ℝ)) ((m : ℝ) / 2 + k) (‖x‖ ^ 2) • gaussMonogenic P x) ξ =
      ((-1) ^ (p + 1) * Real.exp (-‖ξ‖ ^ 2 / 2) * ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((k : ℝ) + m) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m) / 2) *
              (ascPochhammer ℝ u).eval (((k : ℝ) + 2) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 2 + 2 * u) / 2) (‖ξ‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_kummerM_odd hm hk hP p ξ

/-! #### §6.3.6: `φ_{2p+1,k,j}` -/

/-- **[BDeSS09b, §6.3.6]**, p. 94: `φ_{2p+1,k,j}` is, up to constants,
`H_{2p+1,k}(√2 x) P_k(x) e^{−|x|²/2}`, `H_{2p+1,k}(√2 x) = 2ᵖ p! √2 x L_p^{m/2+k}(|x|²)`:
`φ_{2p+1,P}(x) = 2^{(k+1)/2} 2ᵖ p! L_p^{m/2+k}(|x|²) x P(x) e^{−|x|²/2}`. -/
theorem section_6_3_6_basis {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m (2 * p + 1) P x = ((√2 ^ (k + 1) : ℝ) : ℂ) •
      gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P x :=
  cliffordHermiteFunction_two_mul_add_one_eq hP p x

/-- **[BDeSS09b, (6.14)]**, p. 94, `k` even, both printed forms:
`𝓕_cyl[H_{2p+1,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = 2^{p+1/2} (k + m − 1)/(k + 1) (k + m/2 + 1)_p
ξ P_k(ξ) ∑_{u ≤ p} C(p, u)(−2)ᵘ ₂F₂((2k + m + 2 + 2u)/2, (m + k + 1)/2; (2k + m + 2)/2, (3 + k)/2;
−|ξ|²/2) = (−2)ᵖ √2 (k + m − 1)/(k + 1) (k + m/2 + 1)_p ξ e^{−|ξ|²/2} P_k(ξ) ∑_{u ≤ p} C(p, u)
((m + k + 1)/2)_u/(((2k + m + 2)/2)_u ((3 + k)/2)_u) (−|ξ|²)ᵘ ₁F₁(1 − m/2; (3 + k)/2 + u; |ξ|²/2)`. -/
theorem equation_6_14 {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x => ((√2 : ℝ) : ℂ) •
        gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P x) ξ =
      (2 ^ ((p : ℝ) + 1 / 2) * (((k : ℝ) + m - 1) / ((k : ℝ) + 1)) *
        (ascPochhammer ℝ p).eval ((k : ℝ) + (m : ℝ) / 2 + 1) * ∑ u ∈ range (p + 1),
          (p.choose u : ℝ) * (-2) ^ u * hyp2F2 ((2 * (k : ℝ) + m + 2 + 2 * u) / 2)
            (((m : ℝ) + k + 1) / 2) ((2 * (k : ℝ) + m + 2) / 2) ((3 + (k : ℝ)) / 2)
            (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) ∧
    cylFourier m (fun x => ((√2 : ℝ) : ℂ) •
        gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P x) ξ =
      ((-2) ^ p * √2 * (((k : ℝ) + m - 1) / ((k : ℝ) + 1)) *
        (ascPochhammer ℝ p).eval ((k : ℝ) + (m : ℝ) / 2 + 1) * Real.exp (-‖ξ‖ ^ 2 / 2) *
        ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((m : ℝ) + k + 1) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m + 2) / 2) *
              (ascPochhammer ℝ u).eval ((3 + (k : ℝ)) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) ((3 + (k : ℝ)) / 2 + u) (‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_hermiteLaguerre_vec_even_sqrt_two hm hk hP p ξ

/-- **[BDeSS09b, §6.3.6 A)]**, p. 95, `k` even, in terms of Kummer's function:
`𝓕_cyl[₁F₁(−p; m/2 + k + 1; |x|²) x e^{−|x|²/2} P_k(x)](ξ) = (−1)ᵖ (k + m − 1)/(k + 1) ξ
e^{−|ξ|²/2} P_k(ξ) ∑_{u ≤ p} C(p, u) ((m + k + 1)/2)_u/(((2k + m + 2)/2)_u ((3 + k)/2)_u) (−|ξ|²)ᵘ
₁F₁(1 − m/2; (3 + k)/2 + u; |ξ|²/2)`. -/
theorem section_6_3_6_even_kummer_neg {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) =>
        kummerM (-(p : ℝ)) ((m : ℝ) / 2 + k + 1) (‖x‖ ^ 2) • gaussVecMonogenic P x) ξ =
      ((-1) ^ p * (((k : ℝ) + m - 1) / ((k : ℝ) + 1)) * Real.exp (-‖ξ‖ ^ 2 / 2) *
        ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((m : ℝ) + k + 1) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m + 2) / 2) *
              (ascPochhammer ℝ u).eval ((3 + (k : ℝ)) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) ((3 + (k : ℝ)) / 2 + u) (‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_kummerM_vec_even hm hk hP p ξ

/-- **[BDeSS09b, §6.3.6 B)]**, p. 95, `k` odd, both printed forms:
`𝓕_cyl[H_{2p+1,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ) = 2^{p+1/2} (k + m/2 + 1)_p ξ P_k(ξ)
∑_{u ≤ p} C(p, u)(−2)ᵘ ₂F₂((2k + m + 2 + 2u)/2, (m + k)/2; (2k + m + 2)/2, (2 + k)/2; −|ξ|²/2)
= (−2)ᵖ √2 (k + m/2 + 1)_p ξ e^{−|ξ|²/2} P_k(ξ) ∑_{u ≤ p} C(p, u)
((m + k)/2)_u/(((2k + m + 2)/2)_u ((2 + k)/2)_u) (−|ξ|²)ᵘ ₁F₁(1 − m/2; (2 + k)/2 + u; |ξ|²/2)`. -/
theorem section_6_3_6_odd {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x => ((√2 : ℝ) : ℂ) •
        gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P x) ξ =
      (2 ^ ((p : ℝ) + 1 / 2) * (ascPochhammer ℝ p).eval ((k : ℝ) + (m : ℝ) / 2 + 1) *
        ∑ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u *
          hyp2F2 ((2 * (k : ℝ) + m + 2 + 2 * u) / 2) (((m : ℝ) + k) / 2)
            ((2 * (k : ℝ) + m + 2) / 2) ((2 + (k : ℝ)) / 2) (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) ∧
    cylFourier m (fun x => ((√2 : ℝ) : ℂ) •
        gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P x) ξ =
      ((-2) ^ p * √2 * (ascPochhammer ℝ p).eval ((k : ℝ) + (m : ℝ) / 2 + 1) *
        Real.exp (-‖ξ‖ ^ 2 / 2) * ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((m : ℝ) + k) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m + 2) / 2) *
              (ascPochhammer ℝ u).eval ((2 + (k : ℝ)) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) ((2 + (k : ℝ)) / 2 + u) (‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_hermiteLaguerre_vec_odd_sqrt_two hm hk hP p ξ

/-- **[BDeSS09b, §6.3.6 B)]**, p. 95, `k` odd, in terms of Kummer's function:
`𝓕_cyl[₁F₁(−p; m/2 + k + 1; |x|²) x e^{−|x|²/2} P_k(x)](ξ) = (−1)ᵖ ξ e^{−|ξ|²/2} P_k(ξ)
∑_{u ≤ p} C(p, u) ((m + k)/2)_u/(((2k + m + 2)/2)_u ((2 + k)/2)_u) (−|ξ|²)ᵘ
₁F₁(1 − m/2; (2 + k)/2 + u; |ξ|²/2)`. -/
theorem section_6_3_6_odd_kummer_neg {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) =>
        kummerM (-(p : ℝ)) ((m : ℝ) / 2 + k + 1) (‖x‖ ^ 2) • gaussVecMonogenic P x) ξ =
      ((-1) ^ p * Real.exp (-‖ξ‖ ^ 2 / 2) * ∑ u ∈ range (p + 1), (p.choose u : ℝ) *
          ((ascPochhammer ℝ u).eval (((m : ℝ) + k) / 2) /
            ((ascPochhammer ℝ u).eval ((2 * (k : ℝ) + m + 2) / 2) *
              (ascPochhammer ℝ u).eval ((2 + (k : ℝ)) / 2))) * (-‖ξ‖ ^ 2) ^ u *
          kummerM (1 - (m : ℝ) / 2) ((2 + (k : ℝ)) / 2 + u) (‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_kummerM_vec_odd hm hk hP p ξ

/-- **[BDeSS09b, §6.3.6]**, p. 95, [GR, p. 426, formula 3 with `u = 1`]:
`∫₀¹ x^{2ν−1} (1 − x²)^{μ−1} sin(ax) dx = a/2 B(μ, ν + 1/2) ₁F₂(ν + 1/2; 3/2, μ + ν + 1/2; −a²/4)`,
`μ > 0`, `ν > −1/2`. -/
theorem section_6_3_6_gradshteyn {ν μ : ℝ} (hν : -1 / 2 < ν) (hμ : 0 < μ) (a : ℝ) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * ν - 1) * (1 - x ^ 2) ^ (μ - 1) * Real.sin (a * x) =
      a / 2 * (Gamma μ * Gamma (ν + 1 / 2) / Gamma (μ + ν + 1 / 2)) *
        hyp1F2 (ν + 1 / 2) (3 / 2) (μ + ν + 1 / 2) (-a ^ 2 / 4) :=
  integral_rpow_mul_one_sub_sq_rpow_mul_sin hν hμ a

/-- **[BDeSS09b, §6.3.6]**, p. 95, the angular integral the formula gives:
`∫_{−1}^{1} sinc(a√(1 − t²)) (1 − t²)^β dt = √π Γ(β + 1)/Γ(β + 3/2) ₁F₂(β + 1; 3/2, β + 3/2; −a²/4)`. -/
theorem section_6_3_6_sinc_integral {β : ℝ} (hβ : -1 < β) (a : ℝ) :
    ∫ t in (-1 : ℝ)..1, Real.sinc (a * √(1 - t ^ 2)) * (1 - t ^ 2) ^ β =
      √π * Gamma (β + 1) / Gamma (β + 3 / 2) * hyp1F2 (β + 1) (3 / 2) (β + 3 / 2) (-a ^ 2 / 4) :=
  integral_sinc_mul_sqrt_one_sub_sq_mul_rpow hβ a

/-- **[BDeSS09b, §6.3.6]**, p. 95: `𝓕_cyl[H_{2p+1,0}(√2 x) e^{−|x|²/2}](ξ)
= 2^{p+1/2−m/2} p! (m − 1)/Γ((m + 2)/2) ξ ∫₀^∞ L_p^{m/2}(r²) e^{−r²/2} r^{m+1}
₁F₂((m + 1)/2; 3/2, (m + 2)/2; −r²|ξ|²/4) dr`. -/
theorem section_6_3_6_zero {m : ℕ} (hm : 2 ≤ m) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => (√2 * (hermiteLaguerre ((m : ℝ) / 2) p).eval (‖x‖ ^ 2) *
        Real.exp (-‖x‖ ^ 2 / 2)) • cliffordC m (euclideanVec x)) ξ =
      (2 ^ ((p : ℝ) + 1 / 2 - (m : ℝ) / 2) * (p ! : ℝ) * ((m : ℝ) - 1) /
          Gamma (((m : ℝ) + 2) / 2) *
        ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (m + 1) *
          hyp1F2 (((m : ℝ) + 1) / 2) (3 / 2) (((m : ℝ) + 2) / 2) (-(r ^ 2 * ‖ξ‖ ^ 2) / 4)) •
        cliffordC m (euclideanVec ξ) :=
  cylFourier_hermiteLaguerre_vec_zero_sqrt_two hm p ξ

/-- **[BDeSS09b, §6.3.6]**, p. 95, (6.14) at `k = 0`: `𝓕_cyl[H_{2p+1,0}(√2 x) e^{−|x|²/2}](ξ)
= 2^{p+1/2} (m − 1) Γ(m/2 + p + 1)/Γ(m/2 + 1) ξ ∑_{u ≤ p} C(p, u)(−2)ᵘ
₂F₂((m + 2 + 2u)/2, (m + 1)/2; (m + 2)/2, 3/2; −|ξ|²/2)`. -/
theorem section_6_3_6_zero_closed {m : ℕ} (hm : 3 ≤ m) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) => (√2 * (hermiteLaguerre ((m : ℝ) / 2) p).eval (‖x‖ ^ 2) *
        Real.exp (-‖x‖ ^ 2 / 2)) • cliffordC m (euclideanVec x)) ξ =
      (2 ^ ((p : ℝ) + 1 / 2) * ((m : ℝ) - 1) * Gamma (((m : ℝ) + 2) / 2 + p) /
          Gamma (((m : ℝ) + 2) / 2) *
        ∑ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u *
          hyp2F2 (((m : ℝ) + 2 + 2 * u) / 2) (((m : ℝ) + 1) / 2) (((m : ℝ) + 2) / 2) (3 / 2)
            (-‖ξ‖ ^ 2 / 2)) • cliffordC m (euclideanVec ξ) :=
  cylFourier_hermiteLaguerre_vec_zero_closed_sqrt_two hm p ξ

/-- **[BDeSS09b, Proposition 6.5]**, p. 95: `∫₀^∞ L_p^{m/2}(r²) e^{−r²/2} r^{m+1}
₁F₂((m + 1)/2; 3/2, (m + 2)/2; −r²|ξ|²/4) dr = 2^{m/2} Γ(m/2 + p + 1)/p!
∑_{u ≤ p} C(p, u)(−2)ᵘ ₂F₂((m + 2 + 2u)/2, (m + 1)/2; (m + 2)/2, 3/2; −|ξ|²/2)`. -/
theorem proposition_6_5 {m : ℕ} (hm : 3 ≤ m) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2) p).eval (r ^ 2) *
        Real.exp (-r ^ 2 / 2) * r ^ (m + 1) *
        hyp1F2 (((m : ℝ) + 1) / 2) (3 / 2) (((m : ℝ) + 2) / 2) (-(r ^ 2 * ‖ξ‖ ^ 2) / 4) =
      2 ^ ((m : ℝ) / 2) * Gamma (((m : ℝ) + 2) / 2 + p) / (p ! : ℝ) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 (((m : ℝ) + 2 + 2 * u) / 2) (((m : ℝ) + 1) / 2)
          (((m : ℝ) + 2) / 2) (3 / 2) (-‖ξ‖ ^ 2 / 2) :=
  integral_generalizedLaguerre_mul_hyp1F2_odd hm p ξ

end PartF

end CliffordAnalysis.BDeSS09b
