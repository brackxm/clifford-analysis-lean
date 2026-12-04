/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordMehlerFormula
public import CliffordAnalysis.Transform.TwoSidedHermiteWavelet

/-!
# [BDeKS07]: The Mehler formula for the generalized Clifford–Hermite polynomials

F. Brackx, N. De Schepper, K. I. Kou and F. Sommen, "The Mehler formula for the generalized
Clifford–Hermite polynomials," *Acta Mathematica Sinica, English Series* **23** (2007), no. 4, 697–704
(doi:10.1007/s10114-005-0754-7, Zbl 1125.30042; published online 2006). Read in full in the authors'
LaTeX source and in the publisher's 8-page galley proof (headed with placeholder volume data), whose
pages the docstrings give.  §1, p. 1: introduction.  §2, p. 2: Clifford analysis, (1).  §3, pp. 2–4:
the classical fractional Fourier transform, (2)–(5).  §4.1, pp. 4–5: the generalized Clifford–Hermite
polynomials, (6), Proposition 1.  §4.2, p. 5: Propositions 2 and 3.  §4.3, pp. 5–7: the fractional
Fourier transform `𝓕^a_C` and Proposition 4.  §5, pp. 7–8: (7)–(9) and Theorem 1.

The setting.  `ℝ_m` is `EuclideanCliffordAlgebra m` (`ℝ_{0,m}`), `ℂ_m` its coordinate space
`CliffordCoordVec m`; the functions on `ℝᵐ` are on `EuclideanSpace ℝ (Fin m)`.  Mehler's kernel at a
complex parameter `w`, `K_w(y, x) = (π(1 − w²))^{−d/2} exp((2⟨x, y⟩w − (|x|² + |y|²)w²)/(1 − w²) −
(|x|² + |y|²)/2)`, is `complexMehlerKernel`, and `S_w f(y) = ∫ K_w(y, x) f(x) dx` is
`complexMehlerTransform`; at `w = e^{−iα}`, `α = aπ/2`, `K_w` is the kernel `K_a` of the fractional
Fourier transform.  In §3, `Hₙ` is `physHermite n`, `e^{−x²/2}Hₙ` is `hermiteFunction n`, `φₙ` is
`hermiteGaussFunction n` (in `L²`: `hermiteGaussFunctionLp n`), `𝓕^a` is `fractionalFourier α`, `𝓗` is
`halfOscillator`, `aₙ` is `hermiteGaussCoeff`, `𝓕` the unitary Fourier transform
`unitaryFourierIntegral` (`unitaryFourier` on Schwartz functions, `unitaryFourierL2` on `L²`), and
`𝓕^{a₁,…,aₘ}` is `tensorFractionalFourier`.  In §4, `H_{ℓ,m,k}(x)P(x)` is `cliffordHermite ℓ P`
(`(x − ∂)^ℓ P`), `H_{ℓ,m,k}(x)` alone `cliffordHermiteRadial m k ℓ x`, `M_ℓ^+(k)` is
`homogeneousMonogenicSubmodule m k`, `γ_{ℓ,k}` is `cliffordHermiteTransformConst m ℓ k`, `C_{ℓ,m,k}` is
`positionPowerDiracConstant m k ℓ`, `a_{ℓ,m,k}` is `hermitePositionDiracConstant m k ℓ`,
`e^{−|x|²/2} Q(√2 x)` is `gaussPoly m Q`, `φ_{ℓ,P}(x) = e^{−|x|²/2}H_{ℓ,m,k}(√2 x)P(√2 x)` is
`cliffordHermiteFunction m ℓ P`, `𝓗_C` is `(schwartzDiracWeyl m).oscillator`, `𝓕^a_C` is
`cliffordFractionalFourier hm α`, and `𝒱_{ℓ,k}` the piece `cliffordHermitePiece m (ℓ, k)` of
`L²(ℝᵐ; ℂ_m)` with projection `P_{ℓ,k}`.

Where the formal statement departs from the paper:

* the orthonormal bases `P_k^{(j)}` of `M_ℓ^+(k)` are read as real orthonormal bases `Q_{k,i}` of
  `M_k` for `(P, Q) ↦ [∫_{S^{m−1}} P̄ Q dσ]₀/A_m` (`IsSphereOrthonormalBasis`; they exist,
  `exists_isSphereOrthonormalBasis`), and a sum over `j` with a Clifford product
  `P^{(j)}(y) P̄^{(j)}(x)` as `2^{−m} ∑ᵢ Q_{k,i}(y) Q̄_{k,i}(x)` (for a Clifford-orthonormal basis,
  `{P^{(j)} e_A}` is such a real basis and the two sums agree); the orthonormal basis
  `{2^{m/4}γ^{−1/2} H P^{(j)}(√2 x) e^{−|x|²/2}}` is then `hermiteONBHilbertBasis`, the Clifford-valued
  coefficients `a_{ℓ,k,j}` of (7) the complex coefficients `⟪e_{ℓ,k,i}, f⟫`;
* the orthogonality relation of §4.1 is stated for any `P ∈ M_{k₁}`, `Q ∈ M_{k₂}` with
  `(γ_{ℓ,k₁}/A_m) ∫_{S^{m−1}} P̄ Q dσ` in place of `γ_{ℓ,k₁}` (the printed form holds for `P = Q`
  normalized by `∫_{S^{m−1}} P̄ P dσ = A_m`); `dim M_ℓ^+(k)` is not used;
* Mehler's formula of §3 and Theorem 1 are stated in two forms, the paper leaving the mode of
  convergence open: pointwise, absolutely convergent, for a complex parameter `w` with `|w| < 1`
  (Theorem 1 as the iterated series `∑_ℓ ∑_k ∑ᵢ`), and for `w = e^{−iα}` with `e^{−2iα} ≠ 1` (where the
  right side is defined) as an identity of kernels against `f, g ∈ L¹ ∩ L²`; the square roots are the
  principal ones;
* `𝓕^a` and `𝓕^a_C` are the unitary multipliers `e^{−inα}`, `e^{−i(ℓ+k)α}` of `L²`; the integral
  representations (5), (9) and the series (8) are stated for `f ∈ L¹ ∩ L²`, almost everywhere; the
  operator exponentials are the power series on the eigenfunctions;
* "`λ_n^a`" in (2) is read as `e^{−inaπ/2}`, the power taken with the argument `−nπ/2`;
* Proposition 1 (ii) at `ℓ = 0` reads `H_{−1}` as `H_0`, `C_{0,m,k} = 0`; in the proof of
  Proposition 4 the derivatives of `g(x) = H(√2 x)P(√2 x)` are taken through the polynomials,
  `e∂(xg) = e(∂(xQ))(√2 x)`, `xe∂g = e(x∂Q)(√2 x)`, `e∂²g = 2e(∂²Q)(√2 x)`, `Q = HP`;
* `L₂(ℝᵐ, h)` of §2 is the mirror image of the paper's right module, as in [DB78]: the left module
  `CliffordL2 (volume.withDensity h) m` with `(f, g) = ∫ f ḡ h`.

Not stated: the introduction and the history of the fractional Fourier transform (pp. 1–3), "the
calculation … by means of the series (4) is usually not practical" (p. 3), and the definitions of the
Clifford algebra, the vector variable, monogenicity, the Dirac operator and the Fourier transform,
which make no claim.  No printed form of the paper is refuted: every formula was checked against the
library, including the constants of (3), (5), (8), (9) and Theorem 1.

This file is [BDeKS07]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology Set
open scoped RealInnerProductSpace ENNReal
open ClassicalAnalysis

namespace CliffordAnalysis.BDeKS07

/-! ## §2: Clifford analysis -/

/-- **[BDeKS07, §2]**, p. 2: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_2_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[BDeKS07, §2]**, p. 2: the conjugation is the anti-involution with `ēⱼ = −eⱼ`. -/
theorem section_2_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j :=
  cliffordConj_generator j

/-- **[BDeKS07, §2]**, p. 2: in `ℂ_m`, `ī = −i`. -/
theorem section_2_conjugation_complex {m : ℕ} (c : ℂ) (v : CliffordCoordVec m) :
    cliffordDagger m (c • v) = (starRingEnd ℂ c) • cliffordDagger m v :=
  cliffordDagger_smul c v

/-- **[BDeKS07, §2]**, p. 2: the Dirac operator splits the Laplacian, `Δ_m = −∂²`. -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDeKS07, §2]**, p. 2: `Δ_{m+1} = (∂_{x₀} + ∂)(∂_{x₀} + ∂̄)`, on CK polynomials. -/
theorem section_2_laplace_ck {m : ℕ} (f : CKPolynomial m) : ckDirac (ckConjugateDirac f) = ckLaplacian f :=
  ckDirac_ckConjugateDirac f

/-- **[BDeKS07, §2]**, p. 2: `L₂(ℝᵐ, h)` is a Hilbert Clifford-module with `(f, g) = ∫ h f ḡ`. -/
theorem section_2_hilbert_module {m : ℕ} (h : EuclideanPoint m → ℝ≥0∞) :
    IsCliffordInner (cliffordL2Inner (n := m) ((volume : Measure (EuclideanPoint m)).withDensity h)) ∧
      ∀ f g : CliffordL2 ((volume : Measure (EuclideanPoint m)).withDensity h) m,
        cliffordL2Inner _ g f = cliffordConj (cliffordL2Inner _ f g) :=
  ⟨isCliffordInner_cliffordL2Inner _, cliffordL2Inner_comm _⟩

/-- **[BDeKS07, (1)]**, p. 2: `𝓕(e^{−|x|²/2})(y) = e^{−|y|²/2}`. -/
theorem equation_1 {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    unitaryFourierIntegral (fun x : EuclideanSpace ℝ (Fin m) => ((Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ)) y =
      ((Real.exp (-(‖y‖ ^ 2) / 2) : ℝ) : ℂ) :=
  unitaryFourierIntegral_gaussian y

/-! ## §3: the classical fractional Fourier transform -/

/-- **[BDeKS07, §3]**, p. 3: `Hₙ(x) = (−1)ⁿ e^{x²} dⁿ/dxⁿ e^{−x²}`. -/
theorem section_3_rodrigues (n : ℕ) (x : ℝ) :
    physHermite n x = (-1) ^ n * Real.exp (x ^ 2) * iteratedDeriv n (fun y => Real.exp (-y ^ 2)) x :=
  ClassicalAnalysis.physHermite_eq_iteratedDeriv n x

/-- **[BDeKS07, §3]**, p. 3: `φₙ(x) = 2^{1/4}/√(2ⁿ n!) e^{−x²/2} Hₙ(x)`. -/
theorem section_3_phi (n : ℕ) (x : ℝ) :
    hermiteGaussFunction n x =
      (2 : ℝ) ^ (1 / 4 : ℝ) / √(2 ^ n * n.factorial) * Real.exp (-(x ^ 2) / 2) * physHermite n x :=
  hermiteGaussFunction_eq n x

/-- **[BDeKS07, §3]**, p. 3: `⟨φₙ, φₖ⟩ = δₙₖ` for `⟨f, g⟩ = (2π)^{−1/2} ∫ f g`. -/
theorem section_3_orthonormal (n k : ℕ) :
    (√(2 * Real.pi))⁻¹ * ∫ x, hermiteGaussFunction n x * hermiteGaussFunction k x = if n = k then 1 else 0 :=
  integral_hermiteGaussFunction_mul n k

/-- **[BDeKS07, §3]**, p. 3: the eigenvalue equation `𝓕 φₙ = e^{−inπ/2} φₙ`. -/
theorem section_3_fourier_eigen (n : ℕ) (ξ : ℝ) :
    unitaryFourierIntegral (fun x => (hermiteGaussFunction n x : ℂ)) ξ =
      Complex.exp (-(Complex.I * ((Real.pi / 2 * n : ℝ) : ℂ))) * (hermiteGaussFunction n ξ : ℂ) :=
  unitaryFourierIntegral_hermiteGaussFunction n ξ

/-- **[BDeKS07, §3]**, p. 3: `λₙ = λⁿ`, `λ = e^{−iπ/2}`. -/
theorem section_3_lambda (n : ℕ) :
    Complex.exp (-(Complex.I * ((Real.pi / 2 * n : ℝ) : ℂ))) = Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) ^ n := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- **[BDeKS07, (2)]**, p. 3: `𝓕^a φₙ = e^{−inaπ/2} φₙ = λ_aⁿ φₙ`, `λ_a = e^{−iα}`, `α = aπ/2`. -/
theorem equation_2 (α : ℝ) (n : ℕ) :
    fractionalFourier α (hermiteGaussFunctionLp n) = Complex.exp (-(Complex.I * n * α)) • hermiteGaussFunctionLp n ∧
      Complex.exp (-(Complex.I * n * α)) = Complex.exp (-(Complex.I * α)) ^ n :=
  ⟨fractionalFourier_hermiteGaussFunctionLp α n, by rw [← Complex.exp_nat_mul]; congr 1; ring⟩

/-- **[BDeKS07, §3]**, p. 3: `𝓕⁰ = I`. -/
theorem section_3_identity : fractionalFourier 0 = ContinuousLinearMap.id ℂ _ :=
  fractionalFourier_zero

/-- **[BDeKS07, §3]**, p. 3: `𝓕¹ = 𝓕`, on `L¹ ∩ L²`. -/
theorem section_3_fourier {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (fractionalFourier (Real.pi / 2) (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] unitaryFourierIntegral f :=
  fractionalFourier_pi_div_two_ae_eq hf1 hf2

/-- **[BDeKS07, §3]**, pp. 3–4: `𝓕²`, i.e. `α = π`, is the parity operator, `(𝓕^π f)(ξ) = f(−ξ)`. -/
theorem section_3_parity : fractionalFourier Real.pi = (parityL2 ℝ ℂ).toContinuousLinearMap :=
  fractionalFourier_pi

/-- **[BDeKS07, §3]**, p. 4: `(𝓕^{−π} f)(ξ) = f(−ξ)`. -/
theorem section_3_parity_neg : fractionalFourier (-Real.pi) = (parityL2 ℝ ℂ).toContinuousLinearMap :=
  fractionalFourier_neg_pi

/-- **[BDeKS07, §3]**, p. 4: for `|α| > π` the definition is taken modulo `2π`. -/
theorem section_3_periodic (α : ℝ) : fractionalFourier (α + 2 * Real.pi) = fractionalFourier α :=
  fractionalFourier_add_two_pi α

/-- **[BDeKS07, §3]**, p. 3: `𝓗 = −½(d²/dx² − x² + 1)` has `𝓗(e^{−x²/2}Hₙ) = n e^{−x²/2}Hₙ`. -/
theorem section_3_oscillator (n : ℕ) : halfOscillator (hermiteFunction n) = (n : ℝ) • hermiteFunction n :=
  halfOscillator_hermiteFunction n

/-- **[BDeKS07, §3]**, p. 3: `𝓕^a = exp(−iα𝓗)`:
`exp(−iα𝓗)(e^{−x²/2}Hₙ) = ∑ⱼ (−iα)ʲ/j! 𝓗ʲ(e^{−x²/2}Hₙ) = e^{−inα} e^{−x²/2}Hₙ`. -/
theorem section_3_exp (α : ℝ) (n : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ => ((-(Complex.I * α)) ^ j / j.factorial) * ((halfOscillator^[j] (hermiteFunction n) x : ℝ) : ℂ))
      (Complex.exp (-(Complex.I * n * α)) * (hermiteFunction n x : ℂ)) :=
  hasSum_exp_halfOscillator_hermiteFunction α n x

/-- **[BDeKS07, §3]**, p. 3: differentiating at `α = 0` gives `𝓗`. -/
theorem section_3_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (fun α : ℝ => Complex.exp (-(Complex.I * n * α)) * (hermiteFunction n x : ℂ))
      (-(Complex.I * ((halfOscillator (hermiteFunction n) x : ℝ) : ℂ))) 0 :=
  hasDerivAt_exp_hermiteFunction n x

/-- **[BDeKS07, §3]**, p. 3: `Hₙ″ − 2xHₙ′ + 2nHₙ = 0`. -/
theorem section_3_ode (n : ℕ) (x : ℝ) :
    deriv (deriv (physHermite n)) x - 2 * x * deriv (physHermite n) x + 2 * n * physHermite n x = 0 :=
  physHermite_ode n x

/-- **[BDeKS07, §3]**, p. 3: the `φₙ` are a basis of `L²(ℝ)`, `f = ∑ₙ aₙ φₙ`, `aₙ = (2π)^{−1/2} ∫ φₙ f`
(the first form of (3)). -/
theorem section_3_expansion (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n => hermiteGaussCoeff f n • hermiteGaussFunctionLp n) f :=
  hasSum_hermiteGaussCoeff f

/-- **[BDeKS07, (3)]**, p. 3: `aₙ = (2ⁿ n! π √2)^{−1/2} ∫ Hₙ(x) e^{−x²/2} f(x) dx`. -/
theorem equation_3 (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    hermiteGaussCoeff f n = (((√(2 ^ n * n.factorial * Real.pi * √2))⁻¹ : ℝ) : ℂ) *
      ∫ x, ((physHermite n x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ) * f x :=
  hermiteGaussCoeff_eq f n

/-- **[BDeKS07, (4)]**, p. 3: `𝓕^a f = ∑ₙ aₙ e^{−inα} φₙ`. -/
theorem equation_4 (α : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n => (hermiteGaussCoeff f n * Complex.exp (-(Complex.I * n * α))) • hermiteGaussFunctionLp n)
      (fractionalFourier α f) :=
  hasSum_fractionalFourier_hermiteGauss α f

/-- **[BDeKS07, §3]**, p. 3: **Mehler's formula**, pointwise for `|w| < 1`:
`∑ₙ wⁿ Hₙ(ξ)Hₙ(x)/(2ⁿ n! √π) = exp((2xξw − w²(ξ² + x²))/(1 − w²))/√(π(1 − w²))`. -/
theorem section_3_mehler {w : ℂ} (hw : ‖w‖ < 1) (ξ x : ℝ) :
    HasSum (fun n => w ^ n * (physHermite n ξ * physHermite n x : ℝ) / ((2 ^ n * n.factorial * √Real.pi : ℝ) : ℂ))
      (Complex.exp ((2 * x * ξ * w - w ^ 2 * (ξ ^ 2 + x ^ 2)) / (1 - w ^ 2)) /
        ((Real.pi : ℂ) * (1 - w ^ 2)) ^ (1 / 2 : ℂ)) :=
  hasSum_physHermite_mehler hw ξ x

/-- **[BDeKS07, §3]**, p. 3: Mehler's formula at `w = e^{−iα}`, as an identity of kernels: for
`f, g ∈ L¹ ∩ L²(ℝ)`, `∑ₙ e^{−inα} ⟪g, ĥₙ⟫ ⟪ĥₙ, f⟫ = ∫ ḡ(ξ) ∫ K_a(ξ, x) f(x) dx dξ`. -/
theorem section_3_mehler_kernel (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1) {f g : ℝ → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2) (hg2 : MemLp g 2) :
    HasSum (fun n : ℕ => Complex.exp (-(Complex.I * n * α)) *
        (inner ℂ (hg2.toLp g) (hermiteHilbertBasis n) * inner ℂ (hermiteHilbertBasis n) (hf2.toLp f)))
      (∫ ξ, (starRingEnd ℂ) (g ξ) * complexMehlerTransform ℝ (Complex.exp (-(Complex.I * α))) f ξ) :=
  hasSum_fractionalFourier_inner α hα hf1 hf2 hg2

/-- **[BDeKS07, (5)]**, p. 4: `(𝓕^a f)(ξ) = ∫ K_a(ξ, x) f(x) dx`, for `f ∈ L¹ ∩ L²`, `e^{−2iα} ≠ 1`. -/
theorem equation_5 (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1) {f : ℝ → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (fractionalFourier α (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] complexMehlerTransform ℝ (Complex.exp (-(Complex.I * α))) f :=
  fractionalFourier_ae_eq α hα hf1 hf2

/-- **[BDeKS07, (5)]**, p. 4: the kernel `K_a(ξ, x) = (√π √(1 − e^{−2iα}))^{−1}
exp((2xξe^{−iα} − e^{−2iα}(ξ² + x²))/(1 − e^{−2iα})) exp(−(ξ² + x²)/2)`. -/
theorem equation_5_kernel {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) (ξ x : ℝ) :
    complexMehlerKernel ℝ w ξ x = (((√Real.pi : ℝ) : ℂ) * (1 - w ^ 2) ^ (1 / 2 : ℂ))⁻¹ *
      Complex.exp ((2 * x * ξ * w - w ^ 2 * (ξ ^ 2 + x ^ 2)) / (1 - w ^ 2)) *
        Complex.exp (-(ξ ^ 2 + x ^ 2) / 2) :=
  complexMehlerKernel_real_eq hw ξ x

/-- **[BDeKS07, §3]**, p. 4: for `0 < |α| < π`, `(𝓕^a f)(ξ) = e^{−(i/2)(πα̂/2 − α)} e^{(i/2)ξ² cot α}
(2π|sin α|)^{−1/2} ∫ e^{−ixξ/sin α + (i/2)x² cot α} f(x) dx`, `α̂ = sgn(sin α)`. -/
theorem section_3_chirp {α : ℝ} (h0 : 0 < |α|) (h1 : |α| < Real.pi) {f : ℝ → ℂ} (hf1 : Integrable f)
    (hf2 : MemLp f 2) :
    (fractionalFourier α (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] fun ξ =>
      Complex.exp (-(Complex.I / 2 * (Real.pi / 2 * ((SignType.sign (Real.sin α) : SignType) : ℝ) - α))) *
        Complex.exp (Complex.I / 2 * ξ ^ 2 * Real.cot α) / ((√(2 * Real.pi * |Real.sin α|) : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp (-(Complex.I * (x * ξ / Real.sin α)) + Complex.I / 2 * x ^ 2 * Real.cot α) * f x :=
  fractionalFourier_ae_eq_chirp h0 h1 hf1 hf2

/-- **[BDeKS07, §3]**, p. 4: the `m`-dimensional fractional Fourier transform `𝓕^{a₁,…,aₘ}` by
tensor products, `K_{a₁,…,aₘ}(ξ; x) = K_{a₁}(ξ₁, x₁) ⋯ K_{aₘ}(ξₘ, xₘ)`. -/
theorem section_3_tensor {m : ℕ} (α : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    tensorFractionalFourier α f ξ =
      ∫ x, (∏ j, complexMehlerKernel ℝ (Complex.exp (-(Complex.I * α j))) (ξ j) (x j)) • f x :=
  rfl

/-! ## §4.1: the generalized Clifford–Hermite polynomials -/

section Section41

variable {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
  (hPm : PolynomialMonogenic P)

/-- **[BDeKS07, (6)]**, p. 4: `H_{ℓ+1,m,k}P = (x − ∂)(H_{ℓ,m,k}P)`. -/
theorem equation_6 (ℓ : ℕ) :
    cliffordHermite (ℓ + 1) P = polynomialPosition (cliffordHermite ℓ P) - polynomialDirac (cliffordHermite ℓ P) :=
  cliffordHermite_succ ℓ P

include hP hPm in
/-- **[BDeKS07, §4.1]**, p. 4: `H_{ℓ,m,k}` is a polynomial of degree `ℓ` in `x` with real coefficients
depending on `k`, `H_{2ℓ,m,k}` with only even powers of `x`, `H_{2ℓ+1,m,k}` with only odd ones. -/
theorem section_4_1_parity (p : ℕ) :
    cliffordHermite (2 * p) P = hermiteEvenSum m k p P ∧ cliffordHermite (2 * p + 1) P = hermiteOddSum m k p P :=
  cliffordHermite_eq_hermiteSum hP hPm p

include hP hPm in
/-- **[BDeKS07, §4.1]**, p. 4: the Rodrigues formula
`H_{ℓ,m,k}(x) P(x) = e^{|x|²/2} (−∂)^ℓ (e^{−|x|²/2} P(x))`. -/
theorem section_4_1_rodrigues (ℓ : ℕ) (x : EuclideanPoint m) :
    Real.exp (euclideanNormSq x / 2) •
        ((fun h => -smoothDirac h)^[ℓ] (fun y => gaussian y • cliffordPolynomialRealize m P y)) x =
      cliffordHermiteRadial m k ℓ x * cliffordPolynomialRealize m P x :=
  exp_smul_iterate_neg_smoothDirac_gaussian_smul_realize hP hPm ℓ x

/-- **[BDeKS07, §4.1]**, p. 4: the orthogonality relation
`∫ e^{−|x|²/2} (H_{ℓ,m,k₁}P)‾ H_{t,m,k₂}Q dx = δ_{ℓt} δ_{k₁k₂} (γ_{ℓ,k₁}/A_m) ∫_{S^{m−1}} P̄ Q dσ`. -/
theorem section_4_1_orthogonality (hm : 0 < m) {k₁ k₂ : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k₁) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m k₂) (hQm : PolynomialMonogenic Q) (ℓ t : ℕ) :
    hermiteInner (cliffordHermite ℓ P) (cliffordHermite t Q) =
      if ℓ = t ∧ k₁ = k₂ then
        (cliffordHermiteTransformConst m ℓ k₁ / (sphereMeasure m).real Set.univ) •
          sphereInner (sphereRestrict m P) (sphereRestrict m Q)
      else 0 :=
  hermiteInner_cliffordHermite_eq_transformConst hm hP hPm hQ hQm ℓ t

/-- **[BDeKS07, §4.1]**, p. 4: `γ_{2p,k} = 2^{2p+m/2+k} p! π^{m/2} Γ(m/2 + k + p)/Γ(m/2)`. -/
theorem section_4_1_gamma_even (m p k : ℕ) :
    cliffordHermiteTransformConst m (2 * p) k =
      2 ^ (2 * (p : ℝ) + m / 2 + k) * p.factorial * π ^ ((m : ℝ) / 2) *
        Real.Gamma ((m : ℝ) / 2 + k + p) / Real.Gamma ((m : ℝ) / 2) :=
  cliffordHermiteTransformConst_two_mul p k

/-- **[BDeKS07, §4.1]**, p. 4: `γ_{2p+1,k} = 2^{2p+m/2+k+1} p! π^{m/2} Γ(m/2 + k + p + 1)/Γ(m/2)`. -/
theorem section_4_1_gamma_odd (m p k : ℕ) :
    cliffordHermiteTransformConst m (2 * p + 1) k =
      2 ^ (2 * (p : ℝ) + m / 2 + k + 1) * p.factorial * π ^ ((m : ℝ) / 2) *
        Real.Gamma ((m : ℝ) / 2 + k + p + 1) / Real.Gamma ((m : ℝ) / 2) :=
  cliffordHermiteTransformConst_two_mul_add_one p k

/-- **[BDeKS07, §4.1]**, p. 5: the `H_{ℓ,m,k} P_k^{(j)}` are an orthogonal basis of
`L₂(ℝᵐ, e^{−|x|²/2})`: the Hilbert sum of the pieces `H_ℓ(M_k)`. -/
theorem section_4_1_basis (hm : 0 < m) :
    IsHilbertSum ℝ (fun i => cliffordHermiteL2 m i) fun i => (cliffordHermiteL2 m i).subtypeₗᵢ :=
  cliffordHermiteL2_isHilbertSum hm

include hP hPm in
/-- **[BDeKS07, Proposition 1 (i)]**, p. 5: `∂(x H_{ℓ,m,k}P) = a_{ℓ,m,k} H_{ℓ,m,k}P + x ∂(H_{ℓ,m,k}P)`. -/
theorem proposition_1_i (ℓ : ℕ) :
    polynomialDirac (polynomialPosition (cliffordHermite ℓ P)) =
      hermitePositionDiracConstant m k ℓ • cliffordHermite ℓ P +
        polynomialPosition (polynomialDirac (cliffordHermite ℓ P)) :=
  polynomialDirac_polynomialPosition_cliffordHermite hP hPm ℓ

include hP hPm in
/-- **[BDeKS07, Proposition 1 (ii)]**, p. 5: `∂(H_{ℓ,m,k}P) = −C_{ℓ,m,k} H_{ℓ−1,m,k}P`, `ℓ ≥ 1`. -/
theorem proposition_1_ii (s : ℕ) :
    polynomialDirac (cliffordHermite (s + 1) P) =
      -(positionPowerDiracConstant m k (s + 1) • cliffordHermite s P) :=
  polynomialDirac_cliffordHermite_succ hP hPm s

include hP hPm in
/-- **[BDeKS07, Proposition 1 (iii)]**, p. 5: `∂²(H_{ℓ,m,k}P) − x ∂(H_{ℓ,m,k}P) = C_{ℓ,m,k} H_{ℓ,m,k}P`. -/
theorem proposition_1_iii (ℓ : ℕ) :
    polynomialDirac (polynomialDirac (cliffordHermite ℓ P)) -
        polynomialPosition (polynomialDirac (cliffordHermite ℓ P)) =
      positionPowerDiracConstant m k ℓ • cliffordHermite ℓ P :=
  polynomialDirac_sub_polynomialPosition_cliffordHermite hP hPm ℓ

/-- **[BDeKS07, Proposition 1]**, p. 5: `a_{ℓ,m,k} = −(m + 2k)` for even `ℓ`, `m + 2k − 2` for odd `ℓ`. -/
theorem proposition_1_a (ℓ : ℕ) :
    hermitePositionDiracConstant m k ℓ = if Even ℓ then -((m : ℝ) + 2 * k) else (m : ℝ) + 2 * k - 2 :=
  rfl

/-- **[BDeKS07, Proposition 1]**, p. 5: `C_{ℓ,m,k} = ℓ` for even `ℓ`, `ℓ − 1 + m + 2k` for odd `ℓ`. -/
theorem proposition_1_C (ℓ : ℕ) :
    positionPowerDiracConstant m k ℓ = if Even ℓ then (ℓ : ℝ) else (ℓ : ℝ) + 2 * k + m - 1 :=
  rfl

include hP hPm in
/-- **[BDeKS07, §4.1]**, p. 5: `H_{ℓ+1,m,k}P − x H_{ℓ,m,k}P − C_{ℓ,m,k} H_{ℓ−1,m,k}P = 0`. -/
theorem section_4_1_recurrence (ℓ : ℕ) :
    cliffordHermite (ℓ + 1) P - polynomialPosition (cliffordHermite ℓ P) -
        positionPowerDiracConstant m k ℓ • cliffordHermite (ℓ - 1) P = 0 :=
  cliffordHermite_succ_sub hP hPm ℓ

end Section41

/-- **[BDeKS07, §4.1]**, p. 5: the classical recurrence `Hₙ₊₁ + 2nHₙ₋₁ − 2xHₙ = 0`. -/
theorem section_4_1_recurrence_classical (n : ℕ) (x : ℝ) :
    physHermite (n + 2) x + 2 * (n + 1) * physHermite n x - 2 * x * physHermite (n + 1) x = 0 :=
  physHermite_recurrence n x

/-! ## §4.2: orthonormal bases of eigenfunctions of the Fourier transform -/

section Section42

variable {m : ℕ} (hm : 0 < m) {J : ℕ → Type*} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {Q : ∀ k, J k → CliffordPolynomial m} (hQ : ∀ k, IsSphereOrthonormalBasis k (Q k))

include hm in
/-- **[BDeKS07, §4.1]**, p. 5: every `M_ℓ^+(k)` has an orthonormal basis. -/
theorem section_4_1_orthonormal_basis (k : ℕ) :
    ∃ (n : ℕ) (Q : Fin n → CliffordPolynomial m), IsSphereOrthonormalBasis k Q :=
  exists_isSphereOrthonormalBasis hm k

include hm hQ in
/-- **[BDeKS07, Proposition 2]**, p. 5: `{γ_{ℓ,k}^{−1/2} H_{ℓ,m,k}(x) P_k^{(j)}(x) e^{−|x|²/4}}` is an
orthonormal basis of `L²(ℝᵐ)`. -/
theorem proposition_2 (σ : Σ p : ℕ × ℕ, J p.2) :
    (unscaledHermiteHilbertBasis hm hQ σ : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume]
      fun x => (((√(cliffordHermiteTransformConst m σ.1.1 σ.1.2))⁻¹ * Real.exp (-(‖x‖ ^ 2) / 4) : ℝ) : ℂ) •
        cliffordC m (cliffordPolynomialRealize m (cliffordHermite σ.1.1 (Q σ.1.2 σ.2)) fun j => x j) :=
  coeFn_unscaledHermiteHilbertBasis hm hQ σ

include hm hQ in
/-- **[BDeKS07, §4.2]**, p. 5: after `x → √2 x`, `{2^{m/4} γ_{ℓ,k}^{−1/2} H_{ℓ,m,k}(√2 x) P_k^{(j)}(√2 x)
e^{−|x|²/2}}` is an orthonormal basis of `L²(ℝᵐ)`. -/
theorem section_4_2_basis :
    ⇑(hermiteONBHilbertBasis hm hQ) = fun σ => hermiteONBVec σ.1.1 σ.1.2 (Q σ.1.2 σ.2) :=
  coe_hermiteONBHilbertBasis hm hQ

/-- **[BDeKS07, §4.2]**, p. 5: the basis functions,
`φ_{ℓ,k,j}(x) = 2^{m/4} γ_{ℓ,k}^{−1/2} H_{ℓ,m,k}(√2 x) P_k^{(j)}(√2 x) e^{−|x|²/2}`. -/
theorem section_4_2_basis_function (ℓ k : ℕ) (P : CliffordPolynomial m) (z : EuclideanSpace ℝ (Fin m)) :
    hermiteONBFun ℓ k P z = cliffordC m ((√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m ℓ k) *
      Real.exp (-(‖z‖ ^ 2) / 2)) • cliffordPolynomialRealize m (cliffordHermite ℓ P) fun j => √2 * z j) :=
  hermiteONBFun_eq_cliffordC ℓ k P z

include hm in
/-- **[BDeKS07, Proposition 3]**, p. 5: `𝓕(e^{−|x|²/2} H_{ℓ,m,k}(√2 x) P_k(√2 x)) =
e^{−i(ℓ+k)π/2} e^{−|y|²/2} H_{ℓ,m,k}(√2 y) P_k(√2 y)`. -/
theorem proposition_3 {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ℓ : ℕ) :
    unitaryFourier _ _ (cliffordHermiteFunction m ℓ P) = (-Complex.I) ^ (ℓ + k) • cliffordHermiteFunction m ℓ P :=
  unitaryFourier_cliffordHermiteFunction_of_mem hm hP

end Section42

/-! ## §4.3: the fractional Fourier transform in Clifford analysis -/

section Section43

variable {m : ℕ} (hm : 0 < m)

include hm in
/-- **[BDeKS07, §4.3]**, p. 6: `𝓕(φ_{ℓ,k,j}) = e^{−i(ℓ+k)π/2} φ_{ℓ,k,j}`. -/
theorem section_4_3_fourier {ℓ k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    unitaryFourierL2 _ _ (hermiteONBVec ℓ k P) =
      Complex.exp (-(Complex.I * ((Real.pi / 2 * (ℓ + k : ℕ) : ℝ) : ℂ))) • hermiteONBVec ℓ k P :=
  unitaryFourierL2_hermiteONBVec hm hP

/-- **[BDeKS07, §4.3]**, p. 6: the definition `𝓕^a_C(φ_{ℓ,k,j}) = e^{−i(ℓ+k)aπ/2} φ_{ℓ,k,j} =
e^{−i(ℓ+k)α} φ_{ℓ,k,j}`. -/
theorem section_4_3_definition (α : ℝ) {ℓ k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    cliffordFractionalFourier hm α (cliffordHermiteFunctionL2 m ℓ P) =
      Complex.exp (-(Complex.I * ((α * oscillatorEigen (ℓ, k) : ℝ) : ℂ))) • cliffordHermiteFunctionL2 m ℓ P :=
  cliffordSpectralExp_cliffordHermiteFunctionL2 hm _ _ hP

/-- **[BDeKS07, Proposition 4]**, p. 6: `𝓗_C = ½(∂² − x² − m)`. -/
theorem proposition_4_oscillator :
    (schwartzDiracWeyl m).oscillator = (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac *
      (schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : _)) :=
  (schwartzDiracWeyl m).oscillator_eq

/-- **[BDeKS07, Proposition 4]**, p. 6: `𝓗_C = −½(Δ_m − |x|² + m)`. -/
theorem proposition_4_oscillator_laplace :
    (schwartzDiracWeyl m).oscillator = -((1 / 2 : ℂ) • ((schwartzDiracWeyl m).laplacian -
      (schwartzDiracWeyl m).normSq + (m : Module.End ℂ (CliffordSchwartz m)))) := by
  rw [DiracWeylSystem.oscillator, ← smul_neg]; congr 1; abel

/-- **[BDeKS07, Proposition 4]**, p. 6: `𝓕^a_C = exp(−iα𝓗_C)` on the basis: the power series
`∑ₙ (−iα)ⁿ/n! 𝓗_Cⁿ φ = e^{−i(ℓ+k)α} φ`. -/
theorem proposition_4_series {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (α : ℝ) (ℓ : ℕ) :
    HasSum (fun n : ℕ => ((-(Complex.I * α)) ^ n / n.factorial : ℂ) •
        ((schwartzDiracWeyl m).oscillator ^ n) (cliffordHermiteFunction m ℓ P))
      (Complex.exp (-(Complex.I * α) * ((ℓ + k : ℕ) : ℂ)) • cliffordHermiteFunction m ℓ P) :=
  hasSum_opExpSeries_of_eigen _ (oscillator_cliffordHermiteFunction hP hPm ℓ)

/-- **[BDeKS07, Proposition 4]**, p. 6: `𝓗_C φ = (ℓ + k) φ`. -/
theorem proposition_4_eigen {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (ℓ : ℕ) :
    (schwartzDiracWeyl m).oscillator (cliffordHermiteFunction m ℓ P) =
      ((ℓ + k : ℕ) : ℂ) • cliffordHermiteFunction m ℓ P :=
  oscillator_cliffordHermiteFunction hP hPm ℓ

/-- **[BDeKS07, Proposition 4]**, p. 6: `𝓕^a_C` is `exp(−iα𝓗_C)` on `L²`, the multiplier `w^{ℓ+k}`,
`w = e^{−iα}`. -/
theorem proposition_4 (α : ℝ) :
    cliffordFractionalFourier hm α =
      cliffordMehlerOp hm (Complex.exp (-(Complex.I * α))) (norm_cexp_neg_I_mul_le α) :=
  cliffordFractionalFourier_eq_cliffordMehlerOp hm α

/-- **[BDeKS07, proof of Proposition 4]**, p. 6, first display:
`(∂² − x² − m)(e^{−|x|²/2}g) = −e^{−|x|²/2}∂(xg) − x e^{−|x|²/2}∂g + e^{−|x|²/2}∂²g − m e^{−|x|²/2}g`. -/
theorem proposition_4_proof_1 (Q : CliffordPolynomial m) :
    ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : Module.End ℂ (CliffordSchwartz m)))
        (gaussPoly m Q) =
      -gaussPoly m (polynomialDirac (polynomialPosition Q)) -
        gaussPoly m (polynomialPosition (polynomialDirac Q)) +
          (2 : ℂ) • gaussPoly m (polynomialDirac (polynomialDirac Q)) - (m : ℂ) • gaussPoly m Q :=
  dirac_sq_sub_pos_sq_gaussPoly Q

/-- **[BDeKS07, proof of Proposition 4]**, p. 6, second display, by Proposition 1 (i):
`(∂² − x² − m)φ = e^{−|x|²/2}{∂²g − 2x∂g − (a_{ℓ,m,k} + m)g}`. -/
theorem proposition_4_proof_2 {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (ℓ : ℕ) :
    ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : Module.End ℂ (CliffordSchwartz m)))
        (cliffordHermiteFunction m ℓ P) =
      (2 : ℂ) • gaussPoly m (polynomialDirac (polynomialDirac (cliffordHermite ℓ P))) -
        (2 : ℂ) • gaussPoly m (polynomialPosition (polynomialDirac (cliffordHermite ℓ P))) -
          ((hermitePositionDiracConstant m k ℓ + m : ℝ) : ℂ) • cliffordHermiteFunction m ℓ P :=
  dirac_sq_sub_pos_sq_cliffordHermiteFunction hP hPm ℓ

/-- **[BDeKS07, proof of Proposition 4]**, p. 7, third display, by Proposition 1 (iii):
`½(∂² − x² − m)φ = ½(2C_{ℓ,m,k} − a_{ℓ,m,k} − m)φ = (ℓ + k)φ`. -/
theorem proposition_4_proof_3 {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (ℓ : ℕ) :
    (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : Module.End ℂ (CliffordSchwartz m)))
        (cliffordHermiteFunction m ℓ P) =
      (((1 / 2) * (2 * positionPowerDiracConstant m k ℓ - hermitePositionDiracConstant m k ℓ - m) : ℝ) : ℂ) •
        cliffordHermiteFunction m ℓ P ∧
    (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : Module.End ℂ (CliffordSchwartz m)))
        (cliffordHermiteFunction m ℓ P) = ((ℓ + k : ℕ) : ℂ) • cliffordHermiteFunction m ℓ P :=
  half_dirac_sq_sub_pos_sq_cliffordHermiteFunction hP hPm ℓ

/-- **[BDeKS07, proof of Proposition 4]**, p. 7: `2C_{ℓ,m,k} − a_{ℓ,m,k} − m = 2ℓ + 2k`. -/
theorem proposition_4_proof_4 (k ℓ : ℕ) :
    2 * positionPowerDiracConstant m k ℓ - hermitePositionDiracConstant m k ℓ - m = 2 * ℓ + 2 * k :=
  two_mul_positionPowerDiracConstant_sub k ℓ

include hm in
/-- **[BDeKS07, §4.3]**, p. 7: `𝓕^a_C` coincides with the tensorial `𝓕^{a,…,a}`. -/
theorem section_4_3_tensor (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1)
    {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (cliffordFractionalFourier hm α (hf2.toLp f) : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume]
      tensorFractionalFourier (fun _ => α) f :=
  cliffordFractionalFourier_ae_eq_tensor hm α hα hf1 hf2

end Section43

/-! ## §5: the Mehler formula -/

section Section5

variable {m : ℕ} (hm : 0 < m) {J : ℕ → Type*} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {Q : ∀ k, J k → CliffordPolynomial m} (hQ : ∀ k, IsSphereOrthonormalBasis k (Q k))

include hm hQ in
/-- **[BDeKS07, §5]**, p. 7: `f = ∑_{ℓ,k,j} φ_{ℓ,k,j} a_{ℓ,k,j}`. -/
theorem section_5_expansion (f : ComplexCliffordL2 m) :
    HasSum (fun σ => (hermiteONBHilbertBasis hm hQ).repr f σ • hermiteONBHilbertBasis hm hQ σ) f :=
  (hermiteONBHilbertBasis hm hQ).hasSum_repr f

include hm hQ in
/-- **[BDeKS07, (7)]**, p. 7: `a_{ℓ,k,j} = ⟨φ_{ℓ,k,j}, f⟩ = ∫ φ̄_{ℓ,k,j} f`. -/
theorem equation_7 (f : ComplexCliffordL2 m) (σ : Σ p : ℕ × ℕ, J p.2) :
    (hermiteONBHilbertBasis hm hQ).repr f σ = inner ℂ (hermiteONBHilbertBasis hm hQ σ) f :=
  (hermiteONBHilbertBasis hm hQ).repr_apply_apply f σ

include hm in
/-- **[BDeKS07, §5]**, p. 7: the series form `𝓕^a_C f = ∑_{ℓ,k} e^{−i(ℓ+k)α} P_{ℓ,k} f`. -/
theorem section_5_series (α : ℝ) (f : ComplexCliffordL2 m) :
    HasSum (fun p : ℕ × ℕ => Complex.exp (-(Complex.I * ((p.1 + p.2 : ℕ) : ℂ) * α)) •
      (cliffordHermitePiece m p).starProjection f) (cliffordFractionalFourier hm α f) :=
  hasSum_cliffordFractionalFourier hm α f

include hm hQ in
/-- **[BDeKS07, (8)]**, p. 7: `P_{ℓ,k} f = ∑_j φ_{ℓ,k,j} ∫ φ̄_{ℓ,k,j} f`. -/
theorem equation_8 (ℓ k : ℕ) (f : ComplexCliffordL2 m) :
    (cliffordHermitePiece m (ℓ, k)).starProjection f =
      ∑ i, inner ℂ (hermiteONBVec ℓ k (Q k i)) f • hermiteONBVec ℓ k (Q k i) :=
  starProjection_cliffordHermitePiece hm (hQ k) ℓ f

include hm in
/-- **[BDeKS07, (9)]**, pp. 7–8: `(𝓕^a_C f)(y) = ∫ K_a(y₁, x₁) ⋯ K_a(yₘ, xₘ) f(x) dx =
∫ K_{e^{−iα}}(y, x) f(x) dx`, for `f ∈ L¹ ∩ L²`, `e^{−2iα} ≠ 1`. -/
theorem equation_9 (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1)
    {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (cliffordFractionalFourier hm α (hf2.toLp f) : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume]
      complexMehlerTransform _ (Complex.exp (-(Complex.I * α))) f :=
  cliffordFractionalFourier_ae_eq hm α hα hf1 hf2

/-- **[BDeKS07, (9)]**, p. 8: `K_a(y₁, x₁) ⋯ K_a(yₘ, xₘ) = (√π √(1 − e^{−2iα}))^{−m}
exp(2⟨x, y⟩e^{−iα}/(1 − e^{−2iα})) exp(−(|x|² + |y|²)e^{−2iα}/(1 − e^{−2iα})) exp(−(|x|² + |y|²)/2)`. -/
theorem equation_9_kernel (w : ℂ) (x y : EuclideanSpace ℝ (Fin m)) :
    ∏ j, complexMehlerKernel ℝ w (y j) (x j) = complexMehlerKernel (EuclideanSpace ℝ (Fin m)) w y x :=
  prod_complexMehlerKernel m w x y

/-- **[BDeKS07, (9)]**, p. 8: the constant `(√π √(1 − w²))^{−m}`. -/
theorem equation_9_constant {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) :
    mehlerConst (EuclideanSpace ℝ (Fin m)) w =
      (((Real.sqrt Real.pi : ℝ) : ℂ) * (1 - w ^ 2) ^ (1 / 2 : ℂ))⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) :=
  mehlerConst_eq_inv_pow hw

include hm hQ in
/-- **[BDeKS07, Theorem 1]**, p. 8, **the Mehler formula for the generalized Clifford–Hermite
polynomials**, `|w| < 1`: `∑_ℓ ∑_k ∑_j (w^{ℓ+k}/γ_{ℓ,k}) H_{ℓ,m,k}(√2 y)P_k^{(j)}(√2 y)
(H_{ℓ,m,k}(√2 x)P_k^{(j)}(√2 x))‾ = ((2π)^{−1/2}(1 − w²)^{−1/2})ᵐ
exp((2⟨x, y⟩w − (|x|² + |y|²)w²)/(1 − w²))`, the inner series converging. -/
theorem theorem_1 {w : ℂ} (hw : ‖w‖ < 1) (x y : EuclideanSpace ℝ (Fin m)) :
    (∀ ℓ, Summable fun k => (w ^ (ℓ + k) / (cliffordHermiteTransformConst m ℓ k : ℂ)) •
        (((2 : ℂ) ^ m)⁻¹ • ∑ i, cliffordC m (hermitePsi ℓ (Q k i) y * cliffordConj (hermitePsi ℓ (Q k i) x)))) ∧
      HasSum (fun ℓ => ∑' k, (w ^ (ℓ + k) / (cliffordHermiteTransformConst m ℓ k : ℂ)) •
        (((2 : ℂ) ^ m)⁻¹ • ∑ i, cliffordC m (hermitePsi ℓ (Q k i) y * cliffordConj (hermitePsi ℓ (Q k i) x))))
      ((((((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (1 - w ^ 2) ^ (-(1 / 2 : ℂ))) ^ m *
        Complex.exp ((2 * (⟪x, y⟫ : ℂ) * w - ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ) * w ^ 2) / (1 - w ^ 2))) •
          cliffordC m 1) :=
  hasSum_hermitePsi_mehler_iterated hm hQ hw x y

include hm in
/-- **[BDeKS07, Theorem 1]**, p. 8, at `w = e^{−iα}`, as an identity of kernels: for
`f, g ∈ L¹ ∩ L²(ℝᵐ; ℂ_m)`, `∑_{ℓ,k} e^{−i(ℓ+k)α} ⟪P_{ℓ,k} g, P_{ℓ,k} f⟫ =
∫ ⟪g(y), ∫ K_{e^{−iα}}(y, x) f(x) dx⟫ dy`. -/
theorem theorem_1_kernel (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1)
    {f g : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf1 : Integrable f) (hf2 : MemLp f 2)
    (hg2 : MemLp g 2) :
    HasSum (fun p : ℕ × ℕ => Complex.exp (-(Complex.I * ((p.1 + p.2 : ℕ) : ℂ) * α)) *
        inner ℂ ((cliffordHermitePiece m p).starProjection (hg2.toLp g))
          ((cliffordHermitePiece m p).starProjection (hf2.toLp f)))
      (∫ y, inner ℂ (g y) (complexMehlerTransform _ (Complex.exp (-(Complex.I * α))) f y)) :=
  hasSum_cliffordFractionalFourier_inner hm α hα hf1 hf2 hg2

include hm hQ in
/-- **[BDeKS07, Theorem 1]**, p. 8: the terms of the kernel identity in the basis,
`⟪P_{ℓ,k} g, P_{ℓ,k} f⟫ = ∑_j ⟨g, φ_{ℓ,k,j}⟩ ⟨φ_{ℓ,k,j}, f⟩`. -/
theorem theorem_1_kernel_terms (ℓ k : ℕ) (f g : ComplexCliffordL2 m) :
    inner ℂ ((cliffordHermitePiece m (ℓ, k)).starProjection g) ((cliffordHermitePiece m (ℓ, k)).starProjection f) =
      ∑ i, inner ℂ g (hermiteONBVec ℓ k (Q k i)) * inner ℂ (hermiteONBVec ℓ k (Q k i)) f :=
  inner_starProjection_cliffordHermitePiece hm (hQ k) ℓ f g

end Section5

end CliffordAnalysis.BDeKS07
