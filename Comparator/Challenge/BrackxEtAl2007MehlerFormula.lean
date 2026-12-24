/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Transform.CliffordMehlerFormula
public import CliffordAnalysis.Transform.TwoSidedHermiteWavelet

/-!
# The comparator challenge: [BDeKS07]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2007MehlerFormula.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Real Filter Topology Set

open scoped RealInnerProductSpace ENNReal

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDeKS07

/-! ## §2: Clifford analysis -/

/-- **[BDeKS07, §2]**, p. 2: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_2_relations {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 := sorry

/-- **[BDeKS07, §2]**, p. 2: the conjugation is the anti-involution with `ēⱼ = −eⱼ`. -/
theorem section_2_conjugation {m : ℕ} (j : Fin m) :
    cliffordConj (euclideanCliffordGenerator j) = -euclideanCliffordGenerator j := sorry

/-- **[BDeKS07, §2]**, p. 2: in `ℂ_m`, `ī = −i`. -/
theorem section_2_conjugation_complex {m : ℕ} (c : ℂ) (v : CliffordCoordVec m) :
    cliffordDagger m (c • v) = (starRingEnd ℂ c) • cliffordDagger m v := sorry

/-- **[BDeKS07, §2]**, p. 2: the Dirac operator splits the Laplacian, `Δ_m = −∂²`. -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothDirac f) = -smoothLaplacian f := sorry

/-- **[BDeKS07, §2]**, p. 2: `Δ_{m+1} = (∂_{x₀} + ∂)(∂_{x₀} + ∂̄)`, on CK polynomials. -/
theorem section_2_laplace_ck {m : ℕ} (f : CKPolynomial m) : ckDirac (ckConjugateDirac f) = ckLaplacian f := sorry

/-- **[BDeKS07, §2]**, p. 2: `L₂(ℝᵐ, h)` is a Hilbert Clifford-module with `(f, g) = ∫ h f ḡ`. -/
theorem section_2_hilbert_module {m : ℕ} (h : EuclideanPoint m → ℝ≥0∞) :
    IsCliffordInner (cliffordL2Inner (n := m) ((volume : Measure (EuclideanPoint m)).withDensity h)) ∧
      ∀ f g : CliffordL2 ((volume : Measure (EuclideanPoint m)).withDensity h) m,
        cliffordL2Inner _ g f = cliffordConj (cliffordL2Inner _ f g) := sorry

/-- **[BDeKS07, (1)]**, p. 2: `𝓕(e^{−|x|²/2})(y) = e^{−|y|²/2}`. -/
theorem equation_1 {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    unitaryFourierIntegral (fun x : EuclideanSpace ℝ (Fin m) => ((Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ)) y =
      ((Real.exp (-(‖y‖ ^ 2) / 2) : ℝ) : ℂ) := sorry

/-! ## §3: the classical fractional Fourier transform -/

/-- **[BDeKS07, §3]**, p. 3: `Hₙ(x) = (−1)ⁿ e^{x²} dⁿ/dxⁿ e^{−x²}`. -/
theorem section_3_rodrigues (n : ℕ) (x : ℝ) :
    physHermite n x = (-1) ^ n * Real.exp (x ^ 2) * iteratedDeriv n (fun y => Real.exp (-y ^ 2)) x := sorry

/-- **[BDeKS07, §3]**, p. 3: `φₙ(x) = 2^{1/4}/√(2ⁿ n!) e^{−x²/2} Hₙ(x)`. -/
theorem section_3_phi (n : ℕ) (x : ℝ) :
    hermiteGaussFunction n x =
      (2 : ℝ) ^ (1 / 4 : ℝ) / √(2 ^ n * n.factorial) * Real.exp (-(x ^ 2) / 2) * physHermite n x := sorry

/-- **[BDeKS07, §3]**, p. 3: `⟨φₙ, φₖ⟩ = δₙₖ` for `⟨f, g⟩ = (2π)^{−1/2} ∫ f g`. -/
theorem section_3_orthonormal (n k : ℕ) :
    (√(2 * Real.pi))⁻¹ * ∫ x, hermiteGaussFunction n x * hermiteGaussFunction k x = if n = k then 1 else 0 := sorry

/-- **[BDeKS07, §3]**, p. 3: the eigenvalue equation `𝓕 φₙ = e^{−inπ/2} φₙ`. -/
theorem section_3_fourier_eigen (n : ℕ) (ξ : ℝ) :
    unitaryFourierIntegral (fun x => (hermiteGaussFunction n x : ℂ)) ξ =
      Complex.exp (-(Complex.I * ((Real.pi / 2 * n : ℝ) : ℂ))) * (hermiteGaussFunction n ξ : ℂ) := sorry

/-- **[BDeKS07, §3]**, p. 3: `λₙ = λⁿ`, `λ = e^{−iπ/2}`. -/
theorem section_3_lambda (n : ℕ) :
    Complex.exp (-(Complex.I * ((Real.pi / 2 * n : ℝ) : ℂ))) = Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) ^ n := sorry

/-- **[BDeKS07, (2)]**, p. 3: `𝓕^a φₙ = e^{−inaπ/2} φₙ = λ_aⁿ φₙ`, `λ_a = e^{−iα}`, `α = aπ/2`. -/
theorem equation_2 (α : ℝ) (n : ℕ) :
    fractionalFourier α (hermiteGaussFunctionLp n) = Complex.exp (-(Complex.I * n * α)) • hermiteGaussFunctionLp n ∧
      Complex.exp (-(Complex.I * n * α)) = Complex.exp (-(Complex.I * α)) ^ n := sorry

/-- **[BDeKS07, §3]**, p. 3: `𝓕⁰ = I`. -/
theorem section_3_identity : fractionalFourier 0 = ContinuousLinearMap.id ℂ _ := sorry

/-- **[BDeKS07, §3]**, p. 3: `𝓕¹ = 𝓕`, on `L¹ ∩ L²`. -/
theorem section_3_fourier {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (fractionalFourier (Real.pi / 2) (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] unitaryFourierIntegral f := sorry

/-- **[BDeKS07, §3]**, pp. 3–4: `𝓕²`, i.e. `α = π`, is the parity operator, `(𝓕^π f)(ξ) = f(−ξ)`. -/
theorem section_3_parity : fractionalFourier Real.pi = (parityL2 ℝ ℂ).toContinuousLinearMap := sorry

/-- **[BDeKS07, §3]**, p. 4: `(𝓕^{−π} f)(ξ) = f(−ξ)`. -/
theorem section_3_parity_neg : fractionalFourier (-Real.pi) = (parityL2 ℝ ℂ).toContinuousLinearMap := sorry

/-- **[BDeKS07, §3]**, p. 4: for `|α| > π` the definition is taken modulo `2π`. -/
theorem section_3_periodic (α : ℝ) : fractionalFourier (α + 2 * Real.pi) = fractionalFourier α := sorry

/-- **[BDeKS07, §3]**, p. 3: `𝓗 = −½(d²/dx² − x² + 1)` has `𝓗(e^{−x²/2}Hₙ) = n e^{−x²/2}Hₙ`. -/
theorem section_3_oscillator (n : ℕ) : halfOscillator (hermiteFunction n) = (n : ℝ) • hermiteFunction n := sorry

/-- **[BDeKS07, §3]**, p. 3: `𝓕^a = exp(−iα𝓗)`:
`exp(−iα𝓗)(e^{−x²/2}Hₙ) = ∑ⱼ (−iα)ʲ/j! 𝓗ʲ(e^{−x²/2}Hₙ) = e^{−inα} e^{−x²/2}Hₙ`. -/
theorem section_3_exp (α : ℝ) (n : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ => ((-(Complex.I * α)) ^ j / j.factorial) * ((halfOscillator^[j] (hermiteFunction n) x : ℝ) : ℂ))
      (Complex.exp (-(Complex.I * n * α)) * (hermiteFunction n x : ℂ)) := sorry

/-- **[BDeKS07, §3]**, p. 3: differentiating at `α = 0` gives `𝓗`. -/
theorem section_3_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (fun α : ℝ => Complex.exp (-(Complex.I * n * α)) * (hermiteFunction n x : ℂ))
      (-(Complex.I * ((halfOscillator (hermiteFunction n) x : ℝ) : ℂ))) 0 := sorry

/-- **[BDeKS07, §3]**, p. 3: `Hₙ″ − 2xHₙ′ + 2nHₙ = 0`. -/
theorem section_3_ode (n : ℕ) (x : ℝ) :
    deriv (deriv (physHermite n)) x - 2 * x * deriv (physHermite n) x + 2 * n * physHermite n x = 0 := sorry

/-- **[BDeKS07, §3]**, p. 3: the `φₙ` are a basis of `L²(ℝ)`, `f = ∑ₙ aₙ φₙ`, `aₙ = (2π)^{−1/2} ∫ φₙ f`
(the first form of (3)). -/
theorem section_3_expansion (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n => hermiteGaussCoeff f n • hermiteGaussFunctionLp n) f := sorry

/-- **[BDeKS07, (3)]**, p. 3: `aₙ = (2ⁿ n! π √2)^{−1/2} ∫ Hₙ(x) e^{−x²/2} f(x) dx`. -/
theorem equation_3 (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ) :
    hermiteGaussCoeff f n = (((√(2 ^ n * n.factorial * Real.pi * √2))⁻¹ : ℝ) : ℂ) *
      ∫ x, ((physHermite n x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ) * f x := sorry

/-- **[BDeKS07, (4)]**, p. 3: `𝓕^a f = ∑ₙ aₙ e^{−inα} φₙ`. -/
theorem equation_4 (α : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n => (hermiteGaussCoeff f n * Complex.exp (-(Complex.I * n * α))) • hermiteGaussFunctionLp n)
      (fractionalFourier α f) := sorry

/-- **[BDeKS07, §3]**, p. 3: **Mehler's formula**, pointwise for `|w| < 1`:
`∑ₙ wⁿ Hₙ(ξ)Hₙ(x)/(2ⁿ n! √π) = exp((2xξw − w²(ξ² + x²))/(1 − w²))/√(π(1 − w²))`. -/
theorem section_3_mehler {w : ℂ} (hw : ‖w‖ < 1) (ξ x : ℝ) :
    HasSum (fun n => w ^ n * (physHermite n ξ * physHermite n x : ℝ) / ((2 ^ n * n.factorial * √Real.pi : ℝ) : ℂ))
      (Complex.exp ((2 * x * ξ * w - w ^ 2 * (ξ ^ 2 + x ^ 2)) / (1 - w ^ 2)) /
        ((Real.pi : ℂ) * (1 - w ^ 2)) ^ (1 / 2 : ℂ)) := sorry

/-- **[BDeKS07, §3]**, p. 3: Mehler's formula at `w = e^{−iα}`, as an identity of kernels: for
`f, g ∈ L¹ ∩ L²(ℝ)`, `∑ₙ e^{−inα} ⟪g, ĥₙ⟫ ⟪ĥₙ, f⟫ = ∫ ḡ(ξ) ∫ K_a(ξ, x) f(x) dx dξ`. -/
theorem section_3_mehler_kernel (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1) {f g : ℝ → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2) (hg2 : MemLp g 2) :
    HasSum (fun n : ℕ => Complex.exp (-(Complex.I * n * α)) *
        (inner ℂ (hg2.toLp g) (hermiteHilbertBasis n) * inner ℂ (hermiteHilbertBasis n) (hf2.toLp f)))
      (∫ ξ, (starRingEnd ℂ) (g ξ) * complexMehlerTransform ℝ (Complex.exp (-(Complex.I * α))) f ξ) := sorry

/-- **[BDeKS07, (5)]**, p. 4: `(𝓕^a f)(ξ) = ∫ K_a(ξ, x) f(x) dx`, for `f ∈ L¹ ∩ L²`, `e^{−2iα} ≠ 1`. -/
theorem equation_5 (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1) {f : ℝ → ℂ}
    (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (fractionalFourier α (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] complexMehlerTransform ℝ (Complex.exp (-(Complex.I * α))) f := sorry

/-- **[BDeKS07, (5)]**, p. 4: the kernel `K_a(ξ, x) = (√π √(1 − e^{−2iα}))^{−1}
exp((2xξe^{−iα} − e^{−2iα}(ξ² + x²))/(1 − e^{−2iα})) exp(−(ξ² + x²)/2)`. -/
theorem equation_5_kernel {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) (ξ x : ℝ) :
    complexMehlerKernel ℝ w ξ x = (((√Real.pi : ℝ) : ℂ) * (1 - w ^ 2) ^ (1 / 2 : ℂ))⁻¹ *
      Complex.exp ((2 * x * ξ * w - w ^ 2 * (ξ ^ 2 + x ^ 2)) / (1 - w ^ 2)) *
        Complex.exp (-(ξ ^ 2 + x ^ 2) / 2) := sorry

/-- **[BDeKS07, §3]**, p. 4: for `0 < |α| < π`, `(𝓕^a f)(ξ) = e^{−(i/2)(πα̂/2 − α)} e^{(i/2)ξ² cot α}
(2π|sin α|)^{−1/2} ∫ e^{−ixξ/sin α + (i/2)x² cot α} f(x) dx`, `α̂ = sgn(sin α)`. -/
theorem section_3_chirp {α : ℝ} (h0 : 0 < |α|) (h1 : |α| < Real.pi) {f : ℝ → ℂ} (hf1 : Integrable f)
    (hf2 : MemLp f 2) :
    (fractionalFourier α (hf2.toLp f) : ℝ → ℂ) =ᵐ[volume] fun ξ =>
      Complex.exp (-(Complex.I / 2 * (Real.pi / 2 * ((SignType.sign (Real.sin α) : SignType) : ℝ) - α))) *
        Complex.exp (Complex.I / 2 * ξ ^ 2 * Real.cot α) / ((√(2 * Real.pi * |Real.sin α|) : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp (-(Complex.I * (x * ξ / Real.sin α)) + Complex.I / 2 * x ^ 2 * Real.cot α) * f x := sorry

/-- **[BDeKS07, §3]**, p. 4: the `m`-dimensional fractional Fourier transform `𝓕^{a₁,…,aₘ}` by
tensor products, `K_{a₁,…,aₘ}(ξ; x) = K_{a₁}(ξ₁, x₁) ⋯ K_{aₘ}(ξₘ, xₘ)`. -/
theorem section_3_tensor {m : ℕ} (α : Fin m → ℝ) (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    tensorFractionalFourier α f ξ =
      ∫ x, (∏ j, complexMehlerKernel ℝ (Complex.exp (-(Complex.I * α j))) (ξ j) (x j)) • f x := sorry

/-! ## §4.1: the generalized Clifford–Hermite polynomials -/

section Section41

variable {m k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
  (hPm : PolynomialMonogenic P)

/-- **[BDeKS07, (6)]**, p. 4: `H_{ℓ+1,m,k}P = (x − ∂)(H_{ℓ,m,k}P)`. -/
theorem equation_6 (ℓ : ℕ) :
    cliffordHermite (ℓ + 1) P = polynomialPosition (cliffordHermite ℓ P) - polynomialDirac (cliffordHermite ℓ P) := sorry

include hP hPm in
/-- **[BDeKS07, §4.1]**, p. 4: `H_{ℓ,m,k}` is a polynomial of degree `ℓ` in `x` with real coefficients
depending on `k`, `H_{2ℓ,m,k}` with only even powers of `x`, `H_{2ℓ+1,m,k}` with only odd ones. -/
theorem section_4_1_parity (p : ℕ) :
    cliffordHermite (2 * p) P = hermiteEvenSum m k p P ∧ cliffordHermite (2 * p + 1) P = hermiteOddSum m k p P := sorry

include hP hPm in
/-- **[BDeKS07, §4.1]**, p. 4: the Rodrigues formula
`H_{ℓ,m,k}(x) P(x) = e^{|x|²/2} (−∂)^ℓ (e^{−|x|²/2} P(x))`. -/
theorem section_4_1_rodrigues (ℓ : ℕ) (x : EuclideanPoint m) :
    Real.exp (euclideanNormSq x / 2) •
        ((fun h => -smoothDirac h)^[ℓ] (fun y => gaussian y • cliffordPolynomialRealize m P y)) x =
      cliffordHermiteRadial m k ℓ x * cliffordPolynomialRealize m P x := sorry

/-- **[BDeKS07, §4.1]**, p. 4: the orthogonality relation
`∫ e^{−|x|²/2} (H_{ℓ,m,k₁}P)‾ H_{t,m,k₂}Q dx = δ_{ℓt} δ_{k₁k₂} (γ_{ℓ,k₁}/A_m) ∫_{S^{m−1}} P̄ Q dσ`. -/
theorem section_4_1_orthogonality (hm : 0 < m) {k₁ k₂ : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k₁) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m k₂) (hQm : PolynomialMonogenic Q) (ℓ t : ℕ) :
    hermiteInner (cliffordHermite ℓ P) (cliffordHermite t Q) =
      if ℓ = t ∧ k₁ = k₂ then
        (cliffordHermiteTransformConst m ℓ k₁ / (sphereMeasure m).real Set.univ) •
          sphereInner (sphereRestrict m P) (sphereRestrict m Q)
      else 0 := sorry

/-- **[BDeKS07, §4.1]**, p. 4: `γ_{2p,k} = 2^{2p+m/2+k} p! π^{m/2} Γ(m/2 + k + p)/Γ(m/2)`. -/
theorem section_4_1_gamma_even (m p k : ℕ) :
    cliffordHermiteTransformConst m (2 * p) k =
      2 ^ (2 * (p : ℝ) + m / 2 + k) * p.factorial * π ^ ((m : ℝ) / 2) *
        Real.Gamma ((m : ℝ) / 2 + k + p) / Real.Gamma ((m : ℝ) / 2) := sorry

/-- **[BDeKS07, §4.1]**, p. 4: `γ_{2p+1,k} = 2^{2p+m/2+k+1} p! π^{m/2} Γ(m/2 + k + p + 1)/Γ(m/2)`. -/
theorem section_4_1_gamma_odd (m p k : ℕ) :
    cliffordHermiteTransformConst m (2 * p + 1) k =
      2 ^ (2 * (p : ℝ) + m / 2 + k + 1) * p.factorial * π ^ ((m : ℝ) / 2) *
        Real.Gamma ((m : ℝ) / 2 + k + p + 1) / Real.Gamma ((m : ℝ) / 2) := sorry

/-- **[BDeKS07, §4.1]**, p. 5: the `H_{ℓ,m,k} P_k^{(j)}` are an orthogonal basis of
`L₂(ℝᵐ, e^{−|x|²/2})`: the Hilbert sum of the pieces `H_ℓ(M_k)`. -/
theorem section_4_1_basis (hm : 0 < m) :
    IsHilbertSum ℝ (fun i => cliffordHermiteL2 m i) fun i => (cliffordHermiteL2 m i).subtypeₗᵢ := sorry

include hP hPm in
/-- **[BDeKS07, Proposition 1 (i)]**, p. 5: `∂(x H_{ℓ,m,k}P) = a_{ℓ,m,k} H_{ℓ,m,k}P + x ∂(H_{ℓ,m,k}P)`. -/
theorem proposition_1_i (ℓ : ℕ) :
    polynomialDirac (polynomialPosition (cliffordHermite ℓ P)) =
      hermitePositionDiracConstant m k ℓ • cliffordHermite ℓ P +
        polynomialPosition (polynomialDirac (cliffordHermite ℓ P)) := sorry

include hP hPm in
/-- **[BDeKS07, Proposition 1 (ii)]**, p. 5: `∂(H_{ℓ,m,k}P) = −C_{ℓ,m,k} H_{ℓ−1,m,k}P`, `ℓ ≥ 1`. -/
theorem proposition_1_ii (s : ℕ) :
    polynomialDirac (cliffordHermite (s + 1) P) =
      -(positionPowerDiracConstant m k (s + 1) • cliffordHermite s P) := sorry

include hP hPm in
/-- **[BDeKS07, Proposition 1 (iii)]**, p. 5: `∂²(H_{ℓ,m,k}P) − x ∂(H_{ℓ,m,k}P) = C_{ℓ,m,k} H_{ℓ,m,k}P`. -/
theorem proposition_1_iii (ℓ : ℕ) :
    polynomialDirac (polynomialDirac (cliffordHermite ℓ P)) -
        polynomialPosition (polynomialDirac (cliffordHermite ℓ P)) =
      positionPowerDiracConstant m k ℓ • cliffordHermite ℓ P := sorry

/-- **[BDeKS07, Proposition 1]**, p. 5: `a_{ℓ,m,k} = −(m + 2k)` for even `ℓ`, `m + 2k − 2` for odd `ℓ`. -/
theorem proposition_1_a (ℓ : ℕ) :
    hermitePositionDiracConstant m k ℓ = if Even ℓ then -((m : ℝ) + 2 * k) else (m : ℝ) + 2 * k - 2 := sorry

/-- **[BDeKS07, Proposition 1]**, p. 5: `C_{ℓ,m,k} = ℓ` for even `ℓ`, `ℓ − 1 + m + 2k` for odd `ℓ`. -/
theorem proposition_1_C (ℓ : ℕ) :
    positionPowerDiracConstant m k ℓ = if Even ℓ then (ℓ : ℝ) else (ℓ : ℝ) + 2 * k + m - 1 := sorry

include hP hPm in
/-- **[BDeKS07, §4.1]**, p. 5: `H_{ℓ+1,m,k}P − x H_{ℓ,m,k}P − C_{ℓ,m,k} H_{ℓ−1,m,k}P = 0`. -/
theorem section_4_1_recurrence (ℓ : ℕ) :
    cliffordHermite (ℓ + 1) P - polynomialPosition (cliffordHermite ℓ P) -
        positionPowerDiracConstant m k ℓ • cliffordHermite (ℓ - 1) P = 0 := sorry

end Section41

/-- **[BDeKS07, §4.1]**, p. 5: the classical recurrence `Hₙ₊₁ + 2nHₙ₋₁ − 2xHₙ = 0`. -/
theorem section_4_1_recurrence_classical (n : ℕ) (x : ℝ) :
    physHermite (n + 2) x + 2 * (n + 1) * physHermite n x - 2 * x * physHermite (n + 1) x = 0 := sorry

/-! ## §4.2: orthonormal bases of eigenfunctions of the Fourier transform -/

section Section42

variable {m : ℕ} (hm : 0 < m) {J : ℕ → Type*} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {Q : ∀ k, J k → CliffordPolynomial m} (hQ : ∀ k, IsSphereOrthonormalBasis k (Q k))

include hm in
/-- **[BDeKS07, §4.1]**, p. 5: every `M_ℓ^+(k)` has an orthonormal basis. -/
theorem section_4_1_orthonormal_basis (k : ℕ) :
    ∃ (n : ℕ) (Q : Fin n → CliffordPolynomial m), IsSphereOrthonormalBasis k Q := sorry

include hm hQ in
/-- **[BDeKS07, Proposition 2]**, p. 5: `{γ_{ℓ,k}^{−1/2} H_{ℓ,m,k}(x) P_k^{(j)}(x) e^{−|x|²/4}}` is an
orthonormal basis of `L²(ℝᵐ)`. -/
theorem proposition_2 (σ : Σ p : ℕ × ℕ, J p.2) :
    (unscaledHermiteHilbertBasis hm hQ σ : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume]
      fun x => (((√(cliffordHermiteTransformConst m σ.1.1 σ.1.2))⁻¹ * Real.exp (-(‖x‖ ^ 2) / 4) : ℝ) : ℂ) •
        cliffordC m (cliffordPolynomialRealize m (cliffordHermite σ.1.1 (Q σ.1.2 σ.2)) fun j => x j) := sorry

include hm hQ in
/-- **[BDeKS07, §4.2]**, p. 5: after `x → √2 x`, `{2^{m/4} γ_{ℓ,k}^{−1/2} H_{ℓ,m,k}(√2 x) P_k^{(j)}(√2 x)
e^{−|x|²/2}}` is an orthonormal basis of `L²(ℝᵐ)`. -/
theorem section_4_2_basis :
    ⇑(hermiteONBHilbertBasis hm hQ) = fun σ => hermiteONBVec σ.1.1 σ.1.2 (Q σ.1.2 σ.2) := sorry

/-- **[BDeKS07, §4.2]**, p. 5: the basis functions,
`φ_{ℓ,k,j}(x) = 2^{m/4} γ_{ℓ,k}^{−1/2} H_{ℓ,m,k}(√2 x) P_k^{(j)}(√2 x) e^{−|x|²/2}`. -/
theorem section_4_2_basis_function (ℓ k : ℕ) (P : CliffordPolynomial m) (z : EuclideanSpace ℝ (Fin m)) :
    hermiteONBFun ℓ k P z = cliffordC m ((√(2 ^ ((m : ℝ) / 2) / cliffordHermiteTransformConst m ℓ k) *
      Real.exp (-(‖z‖ ^ 2) / 2)) • cliffordPolynomialRealize m (cliffordHermite ℓ P) fun j => √2 * z j) := sorry

include hm in
/-- **[BDeKS07, Proposition 3]**, p. 5: `𝓕(e^{−|x|²/2} H_{ℓ,m,k}(√2 x) P_k(√2 x)) =
e^{−i(ℓ+k)π/2} e^{−|y|²/2} H_{ℓ,m,k}(√2 y) P_k(√2 y)`. -/
theorem proposition_3 {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (ℓ : ℕ) :
    unitaryFourier _ _ (cliffordHermiteFunction m ℓ P) = (-Complex.I) ^ (ℓ + k) • cliffordHermiteFunction m ℓ P := sorry

end Section42

/-! ## §4.3: the fractional Fourier transform in Clifford analysis -/

section Section43

variable {m : ℕ} (hm : 0 < m)

include hm in
/-- **[BDeKS07, §4.3]**, p. 6: `𝓕(φ_{ℓ,k,j}) = e^{−i(ℓ+k)π/2} φ_{ℓ,k,j}`. -/
theorem section_4_3_fourier {ℓ k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    unitaryFourierL2 _ _ (hermiteONBVec ℓ k P) =
      Complex.exp (-(Complex.I * ((Real.pi / 2 * (ℓ + k : ℕ) : ℝ) : ℂ))) • hermiteONBVec ℓ k P := sorry

/-- **[BDeKS07, §4.3]**, p. 6: the definition `𝓕^a_C(φ_{ℓ,k,j}) = e^{−i(ℓ+k)aπ/2} φ_{ℓ,k,j} =
e^{−i(ℓ+k)α} φ_{ℓ,k,j}`. -/
theorem section_4_3_definition (α : ℝ) {ℓ k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    cliffordFractionalFourier hm α (cliffordHermiteFunctionL2 m ℓ P) =
      Complex.exp (-(Complex.I * ((α * oscillatorEigen (ℓ, k) : ℝ) : ℂ))) • cliffordHermiteFunctionL2 m ℓ P := sorry

/-- **[BDeKS07, Proposition 4]**, p. 6: `𝓗_C = ½(∂² − x² − m)`. -/
theorem proposition_4_oscillator :
    (schwartzDiracWeyl m).oscillator = (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac *
      (schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : _)) := sorry

/-- **[BDeKS07, Proposition 4]**, p. 6: `𝓗_C = −½(Δ_m − |x|² + m)`. -/
theorem proposition_4_oscillator_laplace :
    (schwartzDiracWeyl m).oscillator = -((1 / 2 : ℂ) • ((schwartzDiracWeyl m).laplacian -
      (schwartzDiracWeyl m).normSq + (m : Module.End ℂ (CliffordSchwartz m)))) := sorry

/-- **[BDeKS07, Proposition 4]**, p. 6: `𝓕^a_C = exp(−iα𝓗_C)` on the basis: the power series
`∑ₙ (−iα)ⁿ/n! 𝓗_Cⁿ φ = e^{−i(ℓ+k)α} φ`. -/
theorem proposition_4_series {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (α : ℝ) (ℓ : ℕ) :
    HasSum (fun n : ℕ => ((-(Complex.I * α)) ^ n / n.factorial : ℂ) •
        ((schwartzDiracWeyl m).oscillator ^ n) (cliffordHermiteFunction m ℓ P))
      (Complex.exp (-(Complex.I * α) * ((ℓ + k : ℕ) : ℂ)) • cliffordHermiteFunction m ℓ P) := sorry

/-- **[BDeKS07, Proposition 4]**, p. 6: `𝓗_C φ = (ℓ + k) φ`. -/
theorem proposition_4_eigen {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (ℓ : ℕ) :
    (schwartzDiracWeyl m).oscillator (cliffordHermiteFunction m ℓ P) =
      ((ℓ + k : ℕ) : ℂ) • cliffordHermiteFunction m ℓ P := sorry

/-- **[BDeKS07, Proposition 4]**, p. 6: `𝓕^a_C` is `exp(−iα𝓗_C)` on `L²`, the multiplier `w^{ℓ+k}`,
`w = e^{−iα}`. -/
theorem proposition_4 (α : ℝ) :
    cliffordFractionalFourier hm α =
      cliffordMehlerOp hm (Complex.exp (-(Complex.I * α))) (norm_cexp_neg_I_mul_le α) := sorry

/-- **[BDeKS07, proof of Proposition 4]**, p. 6, first display:
`(∂² − x² − m)(e^{−|x|²/2}g) = −e^{−|x|²/2}∂(xg) − x e^{−|x|²/2}∂g + e^{−|x|²/2}∂²g − m e^{−|x|²/2}g`. -/
theorem proposition_4_proof_1 (Q : CliffordPolynomial m) :
    ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : Module.End ℂ (CliffordSchwartz m)))
        (gaussPoly m Q) =
      -gaussPoly m (polynomialDirac (polynomialPosition Q)) -
        gaussPoly m (polynomialPosition (polynomialDirac Q)) +
          (2 : ℂ) • gaussPoly m (polynomialDirac (polynomialDirac Q)) - (m : ℂ) • gaussPoly m Q := sorry

/-- **[BDeKS07, proof of Proposition 4]**, p. 6, second display, by Proposition 1 (i):
`(∂² − x² − m)φ = e^{−|x|²/2}{∂²g − 2x∂g − (a_{ℓ,m,k} + m)g}`. -/
theorem proposition_4_proof_2 {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (ℓ : ℕ) :
    ((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
        (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : Module.End ℂ (CliffordSchwartz m)))
        (cliffordHermiteFunction m ℓ P) =
      (2 : ℂ) • gaussPoly m (polynomialDirac (polynomialDirac (cliffordHermite ℓ P))) -
        (2 : ℂ) • gaussPoly m (polynomialPosition (polynomialDirac (cliffordHermite ℓ P))) -
          ((hermitePositionDiracConstant m k ℓ + m : ℝ) : ℂ) • cliffordHermiteFunction m ℓ P := sorry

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
        (cliffordHermiteFunction m ℓ P) = ((ℓ + k : ℕ) : ℂ) • cliffordHermiteFunction m ℓ P := sorry

/-- **[BDeKS07, proof of Proposition 4]**, p. 7: `2C_{ℓ,m,k} − a_{ℓ,m,k} − m = 2ℓ + 2k`. -/
theorem proposition_4_proof_4 (k ℓ : ℕ) :
    2 * positionPowerDiracConstant m k ℓ - hermitePositionDiracConstant m k ℓ - m = 2 * ℓ + 2 * k := sorry

include hm in
/-- **[BDeKS07, §4.3]**, p. 7: `𝓕^a_C` coincides with the tensorial `𝓕^{a,…,a}`. -/
theorem section_4_3_tensor (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1)
    {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (cliffordFractionalFourier hm α (hf2.toLp f) : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume]
      tensorFractionalFourier (fun _ => α) f := sorry

end Section43

/-! ## §5: the Mehler formula -/

section Section5

variable {m : ℕ} (hm : 0 < m) {J : ℕ → Type*} [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
  {Q : ∀ k, J k → CliffordPolynomial m} (hQ : ∀ k, IsSphereOrthonormalBasis k (Q k))

include hm hQ in
/-- **[BDeKS07, §5]**, p. 7: `f = ∑_{ℓ,k,j} φ_{ℓ,k,j} a_{ℓ,k,j}`. -/
theorem section_5_expansion (f : ComplexCliffordL2 m) :
    HasSum (fun σ => (hermiteONBHilbertBasis hm hQ).repr f σ • hermiteONBHilbertBasis hm hQ σ) f := sorry

include hm hQ in
/-- **[BDeKS07, (7)]**, p. 7: `a_{ℓ,k,j} = ⟨φ_{ℓ,k,j}, f⟩ = ∫ φ̄_{ℓ,k,j} f`. -/
theorem equation_7 (f : ComplexCliffordL2 m) (σ : Σ p : ℕ × ℕ, J p.2) :
    (hermiteONBHilbertBasis hm hQ).repr f σ = inner ℂ (hermiteONBHilbertBasis hm hQ σ) f := sorry

include hm in
/-- **[BDeKS07, §5]**, p. 7: the series form `𝓕^a_C f = ∑_{ℓ,k} e^{−i(ℓ+k)α} P_{ℓ,k} f`. -/
theorem section_5_series (α : ℝ) (f : ComplexCliffordL2 m) :
    HasSum (fun p : ℕ × ℕ => Complex.exp (-(Complex.I * ((p.1 + p.2 : ℕ) : ℂ) * α)) •
      (cliffordHermitePiece m p).starProjection f) (cliffordFractionalFourier hm α f) := sorry

include hm hQ in
/-- **[BDeKS07, (8)]**, p. 7: `P_{ℓ,k} f = ∑_j φ_{ℓ,k,j} ∫ φ̄_{ℓ,k,j} f`. -/
theorem equation_8 (ℓ k : ℕ) (f : ComplexCliffordL2 m) :
    (cliffordHermitePiece m (ℓ, k)).starProjection f =
      ∑ i, inner ℂ (hermiteONBVec ℓ k (Q k i)) f • hermiteONBVec ℓ k (Q k i) := sorry

include hm in
/-- **[BDeKS07, (9)]**, pp. 7–8: `(𝓕^a_C f)(y) = ∫ K_a(y₁, x₁) ⋯ K_a(yₘ, xₘ) f(x) dx =
∫ K_{e^{−iα}}(y, x) f(x) dx`, for `f ∈ L¹ ∩ L²`, `e^{−2iα} ≠ 1`. -/
theorem equation_9 (α : ℝ) (hα : Complex.exp (-(Complex.I * α)) ^ 2 ≠ 1)
    {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    (cliffordFractionalFourier hm α (hf2.toLp f) : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) =ᵐ[volume]
      complexMehlerTransform _ (Complex.exp (-(Complex.I * α))) f := sorry

/-- **[BDeKS07, (9)]**, p. 8: `K_a(y₁, x₁) ⋯ K_a(yₘ, xₘ) = (√π √(1 − e^{−2iα}))^{−m}
exp(2⟨x, y⟩e^{−iα}/(1 − e^{−2iα})) exp(−(|x|² + |y|²)e^{−2iα}/(1 − e^{−2iα})) exp(−(|x|² + |y|²)/2)`. -/
theorem equation_9_kernel (w : ℂ) (x y : EuclideanSpace ℝ (Fin m)) :
    ∏ j, complexMehlerKernel ℝ w (y j) (x j) = complexMehlerKernel (EuclideanSpace ℝ (Fin m)) w y x := sorry

/-- **[BDeKS07, (9)]**, p. 8: the constant `(√π √(1 − w²))^{−m}`. -/
theorem equation_9_constant {w : ℂ} (hw : 1 - w ^ 2 ≠ 0) :
    mehlerConst (EuclideanSpace ℝ (Fin m)) w =
      (((Real.sqrt Real.pi : ℝ) : ℂ) * (1 - w ^ 2) ^ (1 / 2 : ℂ))⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := sorry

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
          cliffordC m 1) := sorry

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
      (∫ y, inner ℂ (g y) (complexMehlerTransform _ (Complex.exp (-(Complex.I * α))) f y)) := sorry

include hm hQ in
/-- **[BDeKS07, Theorem 1]**, p. 8: the terms of the kernel identity in the basis,
`⟪P_{ℓ,k} g, P_{ℓ,k} f⟫ = ∑_j ⟨g, φ_{ℓ,k,j}⟩ ⟨φ_{ℓ,k,j}, f⟩`. -/
theorem theorem_1_kernel_terms (ℓ k : ℕ) (f g : ComplexCliffordL2 m) :
    inner ℂ ((cliffordHermitePiece m (ℓ, k)).starProjection g) ((cliffordHermitePiece m (ℓ, k)).starProjection f) =
      ∑ i, inner ℂ g (hermiteONBVec ℓ k (Q k i)) * inner ℂ (hermiteONBVec ℓ k (Q k i)) f := sorry

end Section5

end CliffordAnalysis.Comparator.BDeKS07
