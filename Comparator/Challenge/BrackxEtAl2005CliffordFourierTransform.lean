/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.CliffordFourierTransform
public import CliffordAnalysis.Spherical.SphereAngularSymmetry
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic

/-!
# The comparator challenge: [BDeSS05b]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2005CliffordFourierTransform.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Real Finset

open scoped RealInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDeSS05b

variable {m : ℕ}

/-! ### §2: Clifford analysis -/

/-- **[BDeSS05b, §2], p. 3**: the scalar part of a product of vectors, `xy + yx = −2⟨x, y⟩`. -/
theorem section_2_dot (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y +
        CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) := sorry

/-- **[BDeSS05b, §2], p. 3**: the bivector part, `x ∧ y = ∑_{i<j} eᵢeⱼ(xᵢyⱼ − xⱼyᵢ) = ½(xy − yx)`. -/
theorem section_2_wedge (x y : Fin m → ℝ) :
    ∑ i, ∑ j, (if i < j then (x i * y j - x j * y i) else 0) •
        euclideanCliffordMonomial m {i, j} =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
        CliffordAlgebra.ι (euclideanQuadraticForm m) y *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) := sorry

/-- **[BDeSS05b, §2], p. 4**: `x² = −|x|²`. -/
theorem section_2_sq (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) := sorry

/-- **[BDeSS05b, §2], p. 4**: as operators on `𝓢(ℝᵐ; ℂ_m)`, `x² = −r²`. -/
theorem section_2_sq_operator :
    (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos = -(schwartzDiracWeyl m).normSq := sorry

/-- **[BDeSS05b, §2], p. 4**: the Dirac operator splits the Laplace operator, `Δ = −∂²`. -/
theorem section_2_laplace :
    (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac = -(schwartzDiracWeyl m).laplacian := sorry

/-- **[BDeSS05b, §2], p. 4**: in spherical coordinates `∂ = ω(∂_r + Γ/r)`, at `x ≠ 0`. -/
theorem section_2_spherical (x : EuclideanPoint m) (hx : x ≠ 0)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac f x = CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
      ((euclideanCliffordCoordinateEquiv m).symm (fderiv ℝ (cliffordCoordinates f) x
          ((euclideanNorm x)⁻¹ • x)) + (euclideanNorm x)⁻¹ • smoothAngular f x) := sorry

/-- **[BDeSS05b, §2], p. 4**: `Γ = x̄ ∧ ∂ = −∑_{i<j} eᵢeⱼ(xᵢ∂ⱼ − xⱼ∂ᵢ)`, as `−½ ∑_{i,j}`. -/
theorem section_2_angular (f : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    smoothAngular f x = -((1 / 2 : ℝ) • ∑ i, ∑ j,
      (CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector j)) *
          smoothAngularPart i j f x) := sorry

/-- **[BDeSS05b, §2], p. 5**: `dim M⁺_ℓ(k) = (m + k − 2)!/((m − 2)! k!)`, as the real dimension
`2ᵐ C(m + k − 2, k)`. -/
theorem section_2_dim (hm : 0 < m) (k : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial m k) = 2 ^ m * (m + k - 2).choose k := sorry

/-- **[BDeSS05b, §2], p. 5**: the `φ_{s,k,j}` constitute an orthogonal basis of `L²(ℝᵐ)`:
`L²(ℝᵐ; ℂ_m)` is the Hilbert sum of the `𝒱_{s,k} = span_ℂ {φ_{s,P} : P ∈ M⁺_ℓ(k)}`. -/
theorem section_2_basis (hm : 0 < m) :
    IsHilbertSum ℂ (fun i => cliffordHermitePiece m i) fun i => (cliffordHermitePiece m i).subtypeₗᵢ := sorry

/-- **[BDeSS05b, §2], p. 5**: `φ_{s,P}(x) = exp(−|x|²/2) H_{s,m,k}(√2x) P(√2x)`. -/
theorem section_2_basis_function (s : ℕ) (P : CliffordPolynomial m) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m s P x = Real.exp (-(‖x‖ ^ 2) / 2) •
      cliffordC m (cliffordPolynomialRealize m (cliffordHermite s P) (fun j => √2 * x j)) := sorry

/-- **[BDeSS05b, §2], p. 5**: `H_{s,m,k}(x)` is a polynomial in `x` with real coefficients depending
on `k`: `H_{s,m,k}(x)P(x) = h(x) P(x)`, `h` the radial Hermite polynomial of `ℝ^{m+2k}`. -/
theorem section_2_hermite {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    cliffordHermite s P =
      Polynomial.aeval (polynomialPositionLinearMap (n := m)) (hermiteRadial (m + 2 * k) s) P := sorry

/-- **[BDeSS05b, §2], p. 5**: `H_{s,m,k}` has degree `s`; `H_{2p,m,k}` contains only even powers of
`x`, `H_{2p+1,m,k}` only odd ones: `H_{2p}P = ∑_{i ≤ p} c(p, i) x^{2i} P`,
`H_{2p+1}P = ∑_{i ≤ p} c'(p, i) x^{2i+1} P`, with `c(p, p) = c'(p, p) = 1` (`hermiteCoeff_self`). -/
theorem section_2_hermite_parity {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (p : ℕ) :
    cliffordHermite (2 * p) P = hermiteEvenSum m k p P ∧
      cliffordHermite (2 * p + 1) P = hermiteOddSum m k p P := sorry

/-- **[BDeSS05b, (1)], p. 5**: `∫ \overline{φ_{s,P}} φ_{t,Q} dV = (γ_{s,k}/2^{m/2}) δ_{st} δ_{kl}
∫_{S^{m−1}} P̄ Q dσ`. -/
theorem equation_1 (hm : 0 < m) {k l : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m l) (hQm : PolynomialMonogenic Q) (s t : ℕ) :
    cliffordIntegral (fun x => cliffordConj (gaussPolyReal m (cliffordHermite s P) x) *
        gaussPolyReal m (cliffordHermite t Q) x) =
      if s = t ∧ k = l then
        ((2 : ℝ) ^ (-(m : ℝ) / 2) * cliffordHermiteGamma m s k) •
          sphereInner (sphereRestrict m P) (sphereRestrict m Q)
      else 0 := sorry

/-- **[BDeSS05b, (2)], p. 5**: `f ∈ L²(ℝᵐ)` is expanded in the basis functions,
`f = ∑_{s,k} P_{s,k} f`, `P_{s,k}f ∈ 𝒱_{s,k}`. -/
theorem equation_2 (hm : 0 < m) (f : ComplexCliffordL2 m) :
    HasSum (fun i => (cliffordHermitePiece m i).starProjection f) f := sorry

/-- **[BDeSS05b, (3)], p. 5**: `a_{s,k,j} = (2^{m/2}/γ_{s,k}) ∫ \overline{φ_{s,k,j}} f dV`. -/
theorem equation_3 (hm : 0 < m) {ι : Type*} [DecidableEq ι] (I : Finset ι) {s k : ι → ℕ}
    {P : ι → CliffordPolynomial m} (hP : ∀ i, P i ∈ homogeneousCliffordSubmodule m (k i))
    (hPm : ∀ i, PolynomialMonogenic (P i))
    (hON : ∀ i j, s i = s j → k i = k j →
      sphereInner (sphereRestrict m (P i)) (sphereRestrict m (P j)) = if i = j then 1 else 0)
    (a : ι → EuclideanCliffordAlgebra m) {j : ι} (hj : j ∈ I) :
    a j = ((2 : ℝ) ^ ((m : ℝ) / 2) / cliffordHermiteGamma m (s j) (k j)) •
      cliffordIntegral (fun x => cliffordConj (gaussPolyReal m (cliffordHermite (s j) (P j)) x) *
        ∑ i ∈ I, gaussPolyReal m (cliffordHermite (s i) (P i)) x * a i) := sorry

/-! ### §3: the classical Fourier transform -/

/-- **[BDeSS05b, (4)], p. 6**: `𝓕[f](y) = (1/√(2π))ᵐ ∫ exp(−i⟨x, y⟩) f(x) dV(x)`. -/
theorem equation_4 (hm : 0 < m) (f : CliffordSchwartz m) (y : EuclideanSpace ℝ (Fin m)) :
    unitaryFourier _ _ f y = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) •
      ∫ x, Complex.exp (-(Complex.I * ⟪x, y⟫)) • f x := sorry

/-- **[BDeSS05b, (5)], p. 6**: `𝓕 = exp(−iπ/2 𝓗)` on `L²(ℝᵐ; ℂ_m)`. -/
theorem equation_5 (hm : 0 < m) : fourierL2 m = oscillatorExp hm := sorry

/-- **[BDeSS05b, (5)], p. 6**, the power series: `𝓕[f] = ∑ₙ (1/n!) (−iπ/2)ⁿ 𝓗ⁿ[f]` on `𝒟`. -/
theorem equation_5_series (hm : 0 < m) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    HasSum (fun n : ℕ => ((-(Complex.I * ((π / 2 : ℝ) : ℂ))) ^ n / n.factorial : ℂ) •
      ((schwartzDiracWeyl m).oscillator ^ n) f) (unitaryFourier _ _ f) := sorry

/-- **[BDeSS05b, §3], p. 6**: `𝓗` is Fourier invariant, `𝓕 𝓗 = 𝓗 𝓕`. -/
theorem section_3_oscillator_invariant :
    (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).oscillator =
      (schwartzDiracWeyl m).oscillator * (schwartzDiracWeylFourier m).F := sorry

/-- **[BDeSS05b, §3], p. 6**: `exp(−iπ/2 𝓗)` is Fourier invariant, on `𝒟`. -/
theorem section_3_exp_invariant (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    unitaryFourier _ _ (opExpSeries (schwartzDiracWeyl m).oscillator (π / 2) f) =
      opExpSeries (schwartzDiracWeyl m).oscillator (π / 2) (unitaryFourier _ _ f) := sorry

/-- **[BDeSS05b, §3], p. 6**: `𝓕[φ_{s,k,j}] = exp(−i(s + k)π/2) φ_{s,k,j}`. -/
theorem section_3_fourier_eigen (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    unitaryFourier _ _ (cliffordHermiteFunction m s P) =
      (-Complex.I) ^ (s + k) • cliffordHermiteFunction m s P := sorry

/-- **[BDeSS05b, §3], p. 6**: `𝓗[φ_{s,k,j}] = (s + k) φ_{s,k,j}`. -/
theorem section_3_oscillator_eigen {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    (schwartzDiracWeyl m).oscillator (cliffordHermiteFunction m s P) =
      ((s + k : ℕ) : ℂ) • cliffordHermiteFunction m s P := sorry

/-- **[BDeSS05b, §3], p. 6**: `exp(−iπ/2 𝓗)[φ_{s,k,j}] = ∑ₙ (1/n!)(−iπ/2)ⁿ (s + k)ⁿ φ_{s,k,j} =
exp(−iπ/2 (s + k)) φ_{s,k,j}`. -/
theorem section_3_exp_eigen {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    HasSum (fun n : ℕ => ((-(Complex.I * ((π / 2 : ℝ) : ℂ))) ^ n / n.factorial : ℂ) •
        ((schwartzDiracWeyl m).oscillator ^ n) (cliffordHermiteFunction m s P))
      (Complex.exp (-(Complex.I * ((π / 2 : ℝ) : ℂ)) * ((s + k : ℕ) : ℂ)) •
        cliffordHermiteFunction m s P) := sorry

/-- **[BDeSS05b, §3], p. 7**: the series expansion
`𝓕[f] = ∑_{s,k} exp(−i(s + k)π/2) P_{s,k} f`. -/
theorem section_3_series (hm : 0 < m) (f : ComplexCliffordL2 m) :
    HasSum (fun i => Complex.exp (-(Complex.I * ((π / 2 * oscillatorEigen i : ℝ) : ℂ))) •
      (cliffordHermitePiece m i).starProjection f) (fourierL2 m f) := sorry

/-! ### §4.1: the operators `O₁` and `O₂` -/

/-- **[BDeSS05b, §4], p. 7**: `𝓗 = ½(∂² − x² − m)`. -/
theorem section_4_oscillator :
    (schwartzDiracWeyl m).oscillator = (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac *
      (schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : _)) := sorry

/-- **[BDeSS05b, Proposition 1 (i)], p. 7**: `O₁ = ½(∂² − x²) + (Γ − m/2)`. -/
theorem proposition_1_i :
    (schwartzDiracWeyl m).opOne = (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac *
      (schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos) +
        ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) := sorry

/-- **[BDeSS05b, Proposition 1 (i)], p. 7**: `O₁ = 𝓗 + Γ`. -/
theorem proposition_1_i' :
    (schwartzDiracWeyl m).opOne = (schwartzDiracWeyl m).oscillator + (schwartzDiracWeyl m).gamma := sorry

/-- **[BDeSS05b, Proposition 1 (ii)], p. 7**: `O₂ = ½(∂² − x²) − (Γ − m/2)`. -/
theorem proposition_1_ii :
    (schwartzDiracWeyl m).opTwo = (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac *
      (schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos) -
        ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) := sorry

/-- **[BDeSS05b, Proposition 1 (ii)], p. 7**: `O₂ = 𝓗 − Γ + m`. -/
theorem proposition_1_ii' :
    (schwartzDiracWeyl m).opTwo =
      (schwartzDiracWeyl m).oscillator - (schwartzDiracWeyl m).gamma + (m : _) := sorry

/-- **[BDeSS05b, Proposition 1 (iii)], p. 8**: `O₁ + O₂ = ∂² − x² = 2(𝓗 + m/2)`. -/
theorem proposition_1_iii :
    (schwartzDiracWeyl m).opOne + (schwartzDiracWeyl m).opTwo =
        (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
          (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos ∧
      (schwartzDiracWeyl m).opOne + (schwartzDiracWeyl m).opTwo =
        (2 : ℂ) • ((schwartzDiracWeyl m).oscillator + ((m : ℂ) / 2) • 1) := sorry

/-- **[BDeSS05b, Proposition 1 (iv)], p. 8**: `O₁ − O₂ = 2(Γ − m/2)`. -/
theorem proposition_1_iv :
    (schwartzDiracWeyl m).opOne - (schwartzDiracWeyl m).opTwo =
      (2 : ℂ) • ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) := sorry

/-- **[BDeSS05b, Proposition 1 (v)], p. 8**: `O₁` is Fourier invariant. -/
theorem proposition_1_v_one :
    (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).opOne =
      (schwartzDiracWeyl m).opOne * (schwartzDiracWeylFourier m).F := sorry

/-- **[BDeSS05b, Proposition 1 (v)], p. 8**: `O₂` is Fourier invariant. -/
theorem proposition_1_v_two :
    (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).opTwo =
      (schwartzDiracWeyl m).opTwo * (schwartzDiracWeylFourier m).F := sorry

/-- **[BDeSS05b, Proposition 1 (vi)], p. 8**: `O₁` and `O₂` commute. -/
theorem proposition_1_vi :
    (schwartzDiracWeyl m).opOne * (schwartzDiracWeyl m).opTwo =
      (schwartzDiracWeyl m).opTwo * (schwartzDiracWeyl m).opOne := sorry

/-- **[BDeSS05b, Proposition 1 (vii)], p. 8**: `O₁[φ_{s,k,j}] = C_{s,m,k} φ_{s,k,j}`, `C_{s,m,k} = s`
for even `s`, `s − 1 + m + 2k` for odd `s` (`positionPowerDiracConstant`). -/
theorem proposition_1_vii {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    (schwartzDiracWeyl m).opOne (cliffordHermiteFunction m s P) =
      (positionPowerDiracConstant m k s : ℂ) • cliffordHermiteFunction m s P := sorry

/-- **[BDeSS05b, Proposition 1 (viii)], p. 8**: `O₂[φ_{s,k,j}] = C_{s+1,m,k} φ_{s,k,j}`. -/
theorem proposition_1_viii {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    (schwartzDiracWeyl m).opTwo (cliffordHermiteFunction m s P) =
      (positionPowerDiracConstant m k (s + 1) : ℂ) • cliffordHermiteFunction m s P := sorry

/-- **[BDeSS05b, Proposition 1, proof of (i)(ii)], p. 8**: `Γ = −½(x∂ − ∂x − m)`. -/
theorem proposition_1_proof_gamma :
    (schwartzDiracWeyl m).gamma = -((1 / 2 : ℂ) • ((schwartzDiracWeyl m).pos *
      (schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos - (m : _))) := sorry

/-- **[BDeSS05b, Proposition 1, proof of (vi)], p. 8**: `Γ` commutes with `Δ`. -/
theorem proposition_1_proof_laplacian :
    (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).laplacian =
      (schwartzDiracWeyl m).laplacian * (schwartzDiracWeyl m).gamma := sorry

/-- **[BDeSS05b, Proposition 1, proof of (vi)], p. 8**: `Γ` commutes with `r²`. -/
theorem proposition_1_proof_normSq :
    (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).normSq =
      (schwartzDiracWeyl m).normSq * (schwartzDiracWeyl m).gamma := sorry

/-- **[BDeSS05b, Proposition 1, proof of (v)], p. 8**: `Γ` is Fourier invariant. -/
theorem proposition_1_proof_gamma_invariant :
    (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).gamma =
      (schwartzDiracWeyl m).gamma * (schwartzDiracWeylFourier m).F := sorry

/-- **[BDeSS05b, Proposition 1, proof of (vii)(viii)], p. 8**, and the Remark, p. 9: the creation
operator, `(∂ − x)[φ_{s,k,j}] = −√2 φ_{s+1,k,j}`. -/
theorem proposition_1_proof_creation (s : ℕ) (P : CliffordPolynomial m) :
    ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m s P) =
      -((√2 : ℂ) • cliffordHermiteFunction m (s + 1) P) := sorry

/-- **[BDeSS05b, Proposition 1, proof of (vii)(viii)], p. 9**, and the Remark, p. 9: the
annihilation operator, `(∂ + x)[φ_{s,k,j}] = −√2 C_{s,m,k} φ_{s−1,k,j}`. -/
theorem proposition_1_proof_annihilation {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    ((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m s P) =
      -(((√2 * positionPowerDiracConstant m k s : ℝ) : ℂ) • cliffordHermiteFunction m (s - 1) P) := sorry

/-! ### §4.2: the definition of the Clifford–Fourier transform -/

/-- **[BDeSS05b, §4.2], p. 9**: `𝓕²[f](x) = f(−x)`, the parity operator. -/
theorem section_4_2_parity (u : ComplexCliffordL2 m) :
    fourierL2 m (fourierL2 m u) = parityL2 _ _ u := sorry

/-- **[BDeSS05b, §4.2], p. 9**: `𝓕² = 𝓕_{𝓗^+} 𝓕_{𝓗^−}`, so `𝓕 = √(𝓕_{𝓗^+} 𝓕_{𝓗^−})`. -/
theorem section_4_2_harmonic_average (hm : 0 < m) :
    (cliffordFourierPlus hm).comp (cliffordFourierMinus hm) = (fourierL2 m).comp (fourierL2 m) ∧
    (cliffordFourierMinus hm).comp (cliffordFourierPlus hm) = (fourierL2 m).comp (fourierL2 m) ∧
    ∀ f, (fourierL2 m).comp (fourierL2 m) f = parityL2 _ _ f := sorry

/-- **[BDeSS05b, §4.2], p. 9**: `𝓗^+ + 𝓗^− = 2𝓗 = ∂² − x² − m = O₁ + O₂ − m`. -/
theorem section_4_2_sum :
    (schwartzDiracWeyl m).hPlus + (schwartzDiracWeyl m).hMinus =
        (2 : ℂ) • (schwartzDiracWeyl m).oscillator ∧
      (schwartzDiracWeyl m).hPlus + (schwartzDiracWeyl m).hMinus =
        (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac -
          (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos - (m : _) ∧
      (schwartzDiracWeyl m).hPlus + (schwartzDiracWeyl m).hMinus =
        (schwartzDiracWeyl m).opOne + (schwartzDiracWeyl m).opTwo - (m : _) := sorry

/-- **[BDeSS05b, Proposition 2 (i)], p. 10**: `𝓗^+ = ½(∂² − x²) + Γ − m = 𝓗 + (Γ − m/2)`. -/
theorem proposition_2_i_plus :
    (schwartzDiracWeyl m).hPlus = (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac *
        (schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos) +
          (schwartzDiracWeyl m).gamma - (m : _) ∧
      (schwartzDiracWeyl m).hPlus =
        (schwartzDiracWeyl m).oscillator + ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) := sorry

/-- **[BDeSS05b, Proposition 2 (i)], p. 10**: `𝓗^− = ½(∂² − x²) − Γ = 𝓗 − (Γ − m/2)`. -/
theorem proposition_2_i_minus :
    (schwartzDiracWeyl m).hMinus = (1 / 2 : ℂ) • ((schwartzDiracWeyl m).dirac *
        (schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).pos) -
          (schwartzDiracWeyl m).gamma ∧
      (schwartzDiracWeyl m).hMinus =
        (schwartzDiracWeyl m).oscillator - ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) := sorry

/-- **[BDeSS05b, Proposition 2 (ii)], p. 10**: `𝓗^+` is Fourier invariant. -/
theorem proposition_2_ii_plus :
    (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).hPlus =
      (schwartzDiracWeyl m).hPlus * (schwartzDiracWeylFourier m).F := sorry

/-- **[BDeSS05b, Proposition 2 (ii)], p. 10**: `𝓗^−` is Fourier invariant. -/
theorem proposition_2_ii_minus :
    (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).hMinus =
      (schwartzDiracWeyl m).hMinus * (schwartzDiracWeylFourier m).F := sorry

/-- **[BDeSS05b, Proposition 2 (iii)], p. 10**: `𝓗^+[φ_{s,k,j}] = C^+_{s,m,k} φ_{s,k,j}`. -/
theorem proposition_2_iii_plus {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    (schwartzDiracWeyl m).hPlus (cliffordHermiteFunction m s P) =
      ((positionPowerDiracConstant m k s - m / 2 : ℝ) : ℂ) • cliffordHermiteFunction m s P := sorry

/-- **[BDeSS05b, Proposition 2 (iii)], p. 10**: `𝓗^−[φ_{s,k,j}] = C^−_{s,m,k} φ_{s,k,j}`. -/
theorem proposition_2_iii_minus {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    (schwartzDiracWeyl m).hMinus (cliffordHermiteFunction m s P) =
      ((positionPowerDiracConstant m k (s + 1) - m / 2 : ℝ) : ℂ) • cliffordHermiteFunction m s P := sorry

/-- **[BDeSS05b, Proposition 2 (iii)], p. 10**: `C^+_{s,m,k} = s − m/2` for even `s`,
`s − 1 + m/2 + 2k` for odd `s`. -/
theorem proposition_2_iii_plus_value (s k : ℕ) :
    hPlusEigen m (s, k) = if Even s then (s : ℝ) - m / 2 else (s : ℝ) - 1 + m / 2 + 2 * k := sorry

/-- **[BDeSS05b, Proposition 2 (iii)], p. 10**: `C^−_{s,m,k} = s + m/2 + 2k` for even `s`,
`s + 1 − m/2` for odd `s`. -/
theorem proposition_2_iii_minus_value (s k : ℕ) :
    hMinusEigen m (s, k) = if Even s then (s : ℝ) + m / 2 + 2 * k else (s : ℝ) + 1 - m / 2 := sorry

/-- **[BDeSS05b, Corollary 1], p. 10**: `𝓕_{𝓗^+}[φ_{s,k,j}] = exp(−iπ/2 C^+_{s,m,k}) φ_{s,k,j}`. -/
theorem corollary_1_plus (hm : 0 < m) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    cliffordFourierPlus hm (cliffordHermiteFunctionL2 m s P) =
      Complex.exp (-(Complex.I * ((π / 2 * hPlusEigen m (s, k) : ℝ) : ℂ))) •
        cliffordHermiteFunctionL2 m s P := sorry

/-- **[BDeSS05b, Corollary 1], p. 10**: `𝓕_{𝓗^−}[φ_{s,k,j}] = exp(−iπ/2 C^−_{s,m,k}) φ_{s,k,j}`. -/
theorem corollary_1_minus (hm : 0 < m) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    cliffordFourierMinus hm (cliffordHermiteFunctionL2 m s P) =
      Complex.exp (-(Complex.I * ((π / 2 * hMinusEigen m (s, k) : ℝ) : ℂ))) •
        cliffordHermiteFunctionL2 m s P := sorry

/-- **[BDeSS05b, Corollary 1], p. 10**, with the power series:
`exp(−iπ/2 𝓗^+)[φ_{s,k,j}] = exp(−iπ/2 C^+_{s,m,k}) φ_{s,k,j}`. -/
theorem corollary_1_plus_series {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    cliffordFourierPlusSeries m (cliffordHermiteFunction m s P) =
      cfExp (hPlusEigen m (s, k)) • cliffordHermiteFunction m s P := sorry

/-- **[BDeSS05b, Corollary 1], p. 10**, with the power series:
`exp(−iπ/2 𝓗^−)[φ_{s,k,j}] = exp(−iπ/2 C^−_{s,m,k}) φ_{s,k,j}`. -/
theorem corollary_1_minus_series {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    cliffordFourierMinusSeries m (cliffordHermiteFunction m s P) =
      cfExp (hMinusEigen m (s, k)) • cliffordHermiteFunction m s P := sorry

/-- **[BDeSS05b, §4.2], p. 10**: the power series and the `L²` definition of `𝓕_{𝓗^+}` agree on
`𝒟`. -/
theorem section_4_2_series_eq_plus (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    (cliffordFourierPlusSeries m f).toLp 2 = cliffordFourierPlus hm (f.toLp 2) := sorry

/-- **[BDeSS05b, §4.2], p. 10**: the power series and the `L²` definition of `𝓕_{𝓗^−}` agree on
`𝒟`. -/
theorem section_4_2_series_eq_minus (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    (cliffordFourierMinusSeries m f).toLp 2 = cliffordFourierMinus hm (f.toLp 2) := sorry

/-- **[BDeSS05b, §4.2], p. 10**: the series representation
`𝓕_{𝓗^+}[f] = ∑_{s,k} exp(−iπ/2 C^+_{s,m,k}) P_{s,k} f`. -/
theorem section_4_2_series_plus (hm : 0 < m) (f : ComplexCliffordL2 m) :
    HasSum (fun i => Complex.exp (-(Complex.I * ((π / 2 * hPlusEigen m i : ℝ) : ℂ))) •
      (cliffordHermitePiece m i).starProjection f) (cliffordFourierPlus hm f) := sorry

/-- **[BDeSS05b, §4.2], p. 10**: the series representation
`𝓕_{𝓗^−}[f] = ∑_{s,k} exp(−iπ/2 C^−_{s,m,k}) P_{s,k} f`. -/
theorem section_4_2_series_minus (hm : 0 < m) (f : ComplexCliffordL2 m) :
    HasSum (fun i => Complex.exp (-(Complex.I * ((π / 2 * hMinusEigen m i : ℝ) : ℂ))) •
      (cliffordHermitePiece m i).starProjection f) (cliffordFourierMinus hm f) := sorry

/-- **[BDeSS05b, (6)], p. 10**: `𝓕_{𝓗^+} = exp(−iπ/2 (Γ − m/2)) 𝓕`. -/
theorem equation_6_plus (hm : 0 < m) :
    cliffordFourierPlus hm = (gammaExp hm (π / 2)).comp (fourierL2 m) := sorry

/-- **[BDeSS05b, (6)], p. 10**: `𝓕_{𝓗^−} = exp(iπ/2 (Γ − m/2)) 𝓕`. -/
theorem equation_6_minus (hm : 0 < m) :
    cliffordFourierMinus hm = (gammaExp hm (-(π / 2))).comp (fourierL2 m) := sorry

/-- **[BDeSS05b, (6)], p. 10**, with the power series on `𝒟`:
`𝓕_{𝓗^±} = exp(∓iπ/2 (Γ − m/2)) 𝓕`. -/
theorem equation_6_series (hm : 0 < m) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m f = opExpSeries ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1)
        (π / 2) (unitaryFourier _ _ f) ∧
      cliffordFourierMinusSeries m f = opExpSeries ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1)
        (-(π / 2)) (unitaryFourier _ _ f) := sorry

/-- **[BDeSS05b, §4.2], p. 11**: `𝓗` and `Γ` commute, so
`exp(−iπ/2 (𝓗 ± Γ)) = exp(−iπ/2 𝓗) exp(∓iπ/2 Γ) = exp(∓iπ/2 Γ) exp(−iπ/2 𝓗)` (`σ = ±1`). -/
theorem section_4_2_commute (hm : 0 < m) (σ : ℝ) :
    cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
        (π / 2) =
      (oscillatorExp hm).comp
        (cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (σ * (π / 2))) ∧
    cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
        (π / 2) =
      (cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) (σ * (π / 2))).comp
        (oscillatorExp hm) := sorry

/-- **[BDeSS05b, §4.2], p. 11**: the integral representation
`𝓕_{𝓗^+}[f] = exp(−iπ/2 (Γ − m/2)) [(1/√(2π))ᵐ ∫ exp(−i⟨x, y⟩) f(x) dV(x)]`. -/
theorem section_4_2_integral_plus (hm : 0 < m) (f : CliffordSchwartz m) :
    cliffordFourierPlus hm (f.toLp 2) = gammaExp hm (π / 2) ((unitaryFourier _ _ f).toLp 2) ∧
      ∀ y, unitaryFourier _ _ f y = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) •
        ∫ x, Complex.exp (-(Complex.I * ⟪x, y⟫)) • f x := sorry

/-- **[BDeSS05b, §4.2], p. 11**: the integral representation
`𝓕_{𝓗^−}[f] = exp(iπ/2 (Γ − m/2)) 𝓕[f]`. -/
theorem section_4_2_integral_minus (hm : 0 < m) (f : CliffordSchwartz m) :
    cliffordFourierMinus hm (f.toLp 2) = gammaExp hm (-(π / 2)) ((unitaryFourier _ _ f).toLp 2) := sorry

/-- **[BDeSS05b, §4.2], p. 11**: an operator (anti-)invariant under `𝓕` and commuting with `Γ` is
(anti-)invariant under `𝓕_{𝓗^±}`. -/
theorem section_4_2_invariance (hm : 0 < m) {T : Module.End ℂ (CliffordSchwartz m)} {σ : ℂ}
    (hT : ∀ f ∈ cliffordHermiteSpan m, T f ∈ cliffordHermiteSpan m)
    (hΓ : (schwartzDiracWeyl m).gamma * T = T * (schwartzDiracWeyl m).gamma)
    (hF : (schwartzDiracWeylFourier m).F * T = σ • (T * (schwartzDiracWeylFourier m).F))
    {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (T f) = σ • T (cliffordFourierPlusSeries m f) ∧
      cliffordFourierMinusSeries m (T f) = σ • T (cliffordFourierMinusSeries m f) := sorry

/-- **[BDeSS05b, §4.2], p. 11**: `Γ − m/2` is invariant under the Fourier transform. -/
theorem section_4_2_gamma_fourier :
    (schwartzDiracWeylFourier m).F * ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) =
      ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) * (schwartzDiracWeylFourier m).F := sorry

/-- **[BDeSS05b, §4.2], p. 11**: `E + m/2` is anti-invariant under the Fourier transform. -/
theorem section_4_2_euler_fourier :
    (schwartzDiracWeylFourier m).F * ((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) =
      -(((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) * (schwartzDiracWeylFourier m).F) := sorry

/-- **[BDeSS05b, §4.2], p. 11**: `Γ` commutes with `E`. -/
theorem section_4_2_gamma_euler :
    (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).euler =
      (schwartzDiracWeyl m).euler * (schwartzDiracWeyl m).gamma := sorry

/-- **[BDeSS05b, §4.2], p. 11**: `Γ − m/2` is invariant under the Clifford–Fourier transform. -/
theorem section_4_2_gamma_invariant (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) f) =
        ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) (cliffordFourierPlusSeries m f) ∧
      cliffordFourierMinusSeries m (((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) f) =
        ((schwartzDiracWeyl m).gamma - ((m : ℂ) / 2) • 1) (cliffordFourierMinusSeries m f) := sorry

/-- **[BDeSS05b, §4.2], p. 11**: `E + m/2` is anti-invariant under the Clifford–Fourier
transform. -/
theorem section_4_2_euler_invariant (hm : 0 < m) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) f) =
        -(((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) (cliffordFourierPlusSeries m f)) ∧
      cliffordFourierMinusSeries m (((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) f) =
        -(((schwartzDiracWeyl m).euler + ((m : ℂ) / 2) • 1) (cliffordFourierMinusSeries m f)) := sorry

/-- **[BDeSS05b, §4.2], p. 11**: the inversion,
`(𝓕_{𝓗^+})^{−1} = exp(iπ/2 𝓗^+) = exp(iπ/2 (Γ − m/2)) 𝓕^{−1}`. -/
theorem section_4_2_inverse_plus (hm : 0 < m) :
    (cliffordFourierPlus hm).comp (cliffordSpectralExp hm (hPlusEigen m) (-(π / 2))) =
        ContinuousLinearMap.id ℂ _ ∧
      (cliffordSpectralExp hm (hPlusEigen m) (-(π / 2))).comp (cliffordFourierPlus hm) =
        ContinuousLinearMap.id ℂ _ ∧
      ∀ f, cliffordSpectralExp hm (hPlusEigen m) (-(π / 2)) f =
        gammaExp hm (-(π / 2)) ((unitaryFourierL2 _ _).symm f) := sorry

/-- **[BDeSS05b, §4.2], p. 11**: the inversion,
`(𝓕_{𝓗^−})^{−1} = exp(iπ/2 𝓗^−) = exp(−iπ/2 (Γ − m/2)) 𝓕^{−1}`. -/
theorem section_4_2_inverse_minus (hm : 0 < m) :
    (cliffordFourierMinus hm).comp (cliffordSpectralExp hm (hMinusEigen m) (-(π / 2))) =
        ContinuousLinearMap.id ℂ _ ∧
      (cliffordSpectralExp hm (hMinusEigen m) (-(π / 2))).comp (cliffordFourierMinus hm) =
        ContinuousLinearMap.id ℂ _ ∧
      ∀ f, cliffordSpectralExp hm (hMinusEigen m) (-(π / 2)) f =
        gammaExp hm (π / 2) ((unitaryFourierL2 _ _).symm f) := sorry

/-- **[BDeSS05b, §4.2], p. 11**: the diagram, `𝒯_T = exp(−iπ/2 T)`. -/
theorem section_4_2_diagram (hm : 0 < m) :
    (gammaExp hm (π / 2)).comp (fourierL2 m) = cliffordFourierPlus hm ∧
    (gammaExp hm (-(π / 2))).comp (fourierL2 m) = cliffordFourierMinus hm ∧
    (gammaExp hm (-(π / 2))).comp (cliffordFourierPlus hm) = fourierL2 m ∧
    (gammaExp hm (π / 2)).comp (cliffordFourierMinus hm) = fourierL2 m ∧
    (cliffordFourierMinus hm).comp (cliffordFourierPlus hm) = (fourierL2 m).comp (fourierL2 m) ∧
    (cliffordFourierPlus hm).comp (cliffordFourierMinus hm) = (fourierL2 m).comp (fourierL2 m) := sorry

/-! ### §5: operational calculus -/

/-- **[BDeSS05b, Proposition 3 (i)], p. 12**: the linearity,
`𝓕_{𝓗^±}[fλ + gμ] = 𝓕_{𝓗^±}[f]λ + 𝓕_{𝓗^±}[g]μ`, `λ, μ ∈ ℂ_m`. -/
theorem proposition_3_i (hm : 0 < m) (lam mu : CliffordCoordVec m) (f g : ComplexCliffordL2 m) :
    cliffordFourierPlus hm (rightMulL2 lam f + rightMulL2 mu g) =
        rightMulL2 lam (cliffordFourierPlus hm f) + rightMulL2 mu (cliffordFourierPlus hm g) ∧
      cliffordFourierMinus hm (rightMulL2 lam f + rightMulL2 mu g) =
        rightMulL2 lam (cliffordFourierMinus hm f) + rightMulL2 mu (cliffordFourierMinus hm g) := sorry

/-- **[BDeSS05b, Proposition 3 (ii)], p. 12**: the change of scale,
`𝓕_{𝓗^±}[f(a·)](y) = a^{−m} 𝓕_{𝓗^±}[f](y/a)`, `a > 0`. -/
theorem proposition_3_ii (hm : 0 < m) {a : ℝ} (ha : 0 < a) (u : ComplexCliffordL2 m) :
    cliffordFourierPlus hm (dilationL2 _ _ ha u) =
        (((a ^ m)⁻¹ : ℝ) : ℂ) • dilationL2 _ _ (inv_pos.2 ha) (cliffordFourierPlus hm u) ∧
      cliffordFourierMinus hm (dilationL2 _ _ ha u) =
        (((a ^ m)⁻¹ : ℝ) : ℂ) • dilationL2 _ _ (inv_pos.2 ha) (cliffordFourierMinus hm u) := sorry

/-- **[BDeSS05b, Proposition 3 (iii)], p. 12**: the multiplication rule,
`𝓕_{𝓗^±}[x f] = ∓∂ 𝓕_{𝓗^∓}[f]`. -/
theorem proposition_3_iii {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m ((schwartzDiracWeyl m).pos f) =
        -((schwartzDiracWeyl m).dirac (cliffordFourierMinusSeries m f)) ∧
      cliffordFourierMinusSeries m ((schwartzDiracWeyl m).pos f) =
        (schwartzDiracWeyl m).dirac (cliffordFourierPlusSeries m f) := sorry

/-- **[BDeSS05b, Proposition 3 (iii)], p. 12**: `𝓕_{𝓗^±}[x^{2n} f] = (−1)ⁿ ∂^{2n} 𝓕_{𝓗^±}[f]`. -/
theorem proposition_3_iii_even (n : ℕ) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (((schwartzDiracWeyl m).pos ^ (2 * n)) f) =
        (-1 : ℂ) ^ n • (((schwartzDiracWeyl m).dirac ^ (2 * n)) (cliffordFourierPlusSeries m f)) ∧
      cliffordFourierMinusSeries m (((schwartzDiracWeyl m).pos ^ (2 * n)) f) =
        (-1 : ℂ) ^ n • (((schwartzDiracWeyl m).dirac ^ (2 * n)) (cliffordFourierMinusSeries m f)) := sorry

/-- **[BDeSS05b, Proposition 3 (iii)], p. 12**:
`𝓕_{𝓗^±}[x^{2n+1} f] = (∓1)(−1)ⁿ ∂^{2n+1} 𝓕_{𝓗^∓}[f]`. -/
theorem proposition_3_iii_odd (n : ℕ) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (((schwartzDiracWeyl m).pos ^ (2 * n + 1)) f) =
        (-(-1 : ℂ) ^ n) •
          (((schwartzDiracWeyl m).dirac ^ (2 * n + 1)) (cliffordFourierMinusSeries m f)) ∧
      cliffordFourierMinusSeries m (((schwartzDiracWeyl m).pos ^ (2 * n + 1)) f) =
        (-1 : ℂ) ^ n •
          (((schwartzDiracWeyl m).dirac ^ (2 * n + 1)) (cliffordFourierPlusSeries m f)) := sorry

/-- **[BDeSS05b, Proposition 3 (iv)], p. 12**: the differentiation rule,
`𝓕_{𝓗^±}[∂ f] = ∓y 𝓕_{𝓗^∓}[f]`. -/
theorem proposition_3_iv {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m ((schwartzDiracWeyl m).dirac f) =
        -((schwartzDiracWeyl m).pos (cliffordFourierMinusSeries m f)) ∧
      cliffordFourierMinusSeries m ((schwartzDiracWeyl m).dirac f) =
        (schwartzDiracWeyl m).pos (cliffordFourierPlusSeries m f) := sorry

/-- **[BDeSS05b, Proposition 3 (iv)], p. 12**: `𝓕_{𝓗^±}[∂^{2n} f] = (−1)ⁿ y^{2n} 𝓕_{𝓗^±}[f]`. -/
theorem proposition_3_iv_even (n : ℕ) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (((schwartzDiracWeyl m).dirac ^ (2 * n)) f) =
        (-1 : ℂ) ^ n • (((schwartzDiracWeyl m).pos ^ (2 * n)) (cliffordFourierPlusSeries m f)) ∧
      cliffordFourierMinusSeries m (((schwartzDiracWeyl m).dirac ^ (2 * n)) f) =
        (-1 : ℂ) ^ n • (((schwartzDiracWeyl m).pos ^ (2 * n)) (cliffordFourierMinusSeries m f)) := sorry

/-- **[BDeSS05b, Proposition 3 (iv)], p. 12**:
`𝓕_{𝓗^±}[∂^{2n+1} f] = (∓1)(−1)ⁿ y^{2n+1} 𝓕_{𝓗^∓}[f]`. -/
theorem proposition_3_iv_odd (n : ℕ) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m (((schwartzDiracWeyl m).dirac ^ (2 * n + 1)) f) =
        (-(-1 : ℂ) ^ n) •
          (((schwartzDiracWeyl m).pos ^ (2 * n + 1)) (cliffordFourierMinusSeries m f)) ∧
      cliffordFourierMinusSeries m (((schwartzDiracWeyl m).dirac ^ (2 * n + 1)) f) =
        (-1 : ℂ) ^ n •
          (((schwartzDiracWeyl m).pos ^ (2 * n + 1)) (cliffordFourierPlusSeries m f)) := sorry

/-- **[BDeSS05b, Proposition 3 (v)], p. 12**: the mixed product rule,
`𝓕_{𝓗^±}[(x∂)ⁿ f] = (−1)ⁿ (∂y)ⁿ 𝓕_{𝓗^±}[f]`. -/
theorem proposition_3_v_pos_dirac (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m ((((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) ^ n) f) =
        (-1 : ℂ) ^ n • ((((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) ^ n)
          (cliffordFourierPlusSeries m f)) ∧
      cliffordFourierMinusSeries m
          ((((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) ^ n) f) =
        (-1 : ℂ) ^ n • ((((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) ^ n)
          (cliffordFourierMinusSeries m f)) := sorry

/-- **[BDeSS05b, Proposition 3 (v)], p. 12**: the mixed product rule,
`𝓕_{𝓗^±}[(∂x)ⁿ f] = (−1)ⁿ (y∂)ⁿ 𝓕_{𝓗^±}[f]`. -/
theorem proposition_3_v_dirac_pos (n : ℕ) {f : CliffordSchwartz m}
    (hf : f ∈ cliffordHermiteSpan m) :
    cliffordFourierPlusSeries m ((((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) ^ n) f) =
        (-1 : ℂ) ^ n • ((((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) ^ n)
          (cliffordFourierPlusSeries m f)) ∧
      cliffordFourierMinusSeries m
          ((((schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).pos) ^ n) f) =
        (-1 : ℂ) ^ n • ((((schwartzDiracWeyl m).pos * (schwartzDiracWeyl m).dirac) ^ n)
          (cliffordFourierMinusSeries m f)) := sorry

/-- **[BDeSS05b, Proposition 3, proof of (ii)], p. 13**: the change of scale of `𝓕`,
`𝓕[f(a·)](y) = a^{−m} 𝓕[f](y/a)`. -/
theorem proposition_3_proof_ii_fourier {a : ℝ} (ha : 0 < a) (u : ComplexCliffordL2 m) :
    unitaryFourierL2 _ _ (dilationL2 (EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m) ha u) =
      (((a ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)))⁻¹ : ℝ) : ℂ) •
        dilationL2 _ _ (inv_pos.2 ha) (unitaryFourierL2 _ _ u) := sorry

/-- **[BDeSS05b, Proposition 3, proof of (ii)], p. 13**:
`exp(∓iπ/2 (Γ − m/2)) = exp(±iπm/4) exp(∓iπ/2 Γ)`. -/
theorem proposition_3_proof_ii_exp (hm : 0 < m) (t : ℝ) :
    gammaExp hm t = Complex.exp (Complex.I * ((t * (m / 2) : ℝ) : ℂ)) •
      cliffordSpectralExp hm (fun i => cliffordHermiteGammaEigenvalue m i.2 i.1) t := sorry

/-- **[BDeSS05b, Proposition 3, proof of (ii)], p. 13**: `Γ` is homogeneous of degree zero,
`Γ_y = Γ_{y/a}`. -/
theorem proposition_3_proof_ii_gamma {a : ℝ} (ha : a ≠ 0) (f : CliffordSchwartz m) :
    (schwartzDiracWeyl m).gamma (schwartzDilation _ _ a ha f) =
      schwartzDilation _ _ a ha ((schwartzDiracWeyl m).gamma f) := sorry

/-- **[BDeSS05b, Proposition 3, proof of (iii)], p. 13**: `𝓕[x f] = i∂ 𝓕[f]`. -/
theorem proposition_3_proof_iii_fourier :
    (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).pos =
      Complex.I • ((schwartzDiracWeyl m).dirac * (schwartzDiracWeylFourier m).F) := sorry

/-- **[BDeSS05b, Proposition 3, proof of (iii)], p. 13**: `Γ∂ = ∂(m − 1 − Γ)`. -/
theorem proposition_3_proof_iii_commute :
    (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).dirac =
      (schwartzDiracWeyl m).dirac * ((m : _) - 1 - (schwartzDiracWeyl m).gamma) := sorry

/-- **[BDeSS05b, Proposition 3, proof of (iii)], p. 13**: `Γᵏ∂ = ∂(m − 1 − Γ)ᵏ`. -/
theorem proposition_3_proof_iii_pow (k : ℕ) :
    (schwartzDiracWeyl m).gamma ^ k * (schwartzDiracWeyl m).dirac =
      (schwartzDiracWeyl m).dirac * ((m : _) - 1 - (schwartzDiracWeyl m).gamma) ^ k := sorry

/-- **[BDeSS05b, Proposition 3, proofs of (iii) and (iv)], pp. 13–14**:
`exp(−iπ/2 Γ)∂ = ∂ exp(−iπ/2(m − 1 − Γ))`, and likewise for `x`, on `𝒟`. -/
theorem proposition_3_proof_exp (t : ℝ) {f : CliffordSchwartz m} (hf : f ∈ cliffordHermiteSpan m) :
    opExpSeries (schwartzDiracWeyl m).gamma t ((schwartzDiracWeyl m).dirac f) =
        (schwartzDiracWeyl m).dirac
          (opExpSeries ((m : Module.End ℂ (CliffordSchwartz m)) - 1 - (schwartzDiracWeyl m).gamma) t f) ∧
      opExpSeries (schwartzDiracWeyl m).gamma t ((schwartzDiracWeyl m).pos f) =
        (schwartzDiracWeyl m).pos
          (opExpSeries ((m : Module.End ℂ (CliffordSchwartz m)) - 1 - (schwartzDiracWeyl m).gamma) t f) := sorry

/-- **[BDeSS05b, Proposition 3, proof of (iv)], p. 14**: `𝓕[∂f] = iy 𝓕[f]`. -/
theorem proposition_3_proof_iv_fourier :
    (schwartzDiracWeylFourier m).F * (schwartzDiracWeyl m).dirac =
      Complex.I • ((schwartzDiracWeyl m).pos * (schwartzDiracWeylFourier m).F) := sorry

/-- **[BDeSS05b, Proposition 3, proof of (iv)], p. 14**: `Γy = y(m − 1 − Γ)`. -/
theorem proposition_3_proof_iv_commute :
    (schwartzDiracWeyl m).gamma * (schwartzDiracWeyl m).pos =
      (schwartzDiracWeyl m).pos * ((m : _) - 1 - (schwartzDiracWeyl m).gamma) := sorry

/-- **[BDeSS05b, §5], p. 15**: the Fourier transform of a radial function remains radial. -/
theorem section_5_radial {f : CliffordSchwartz m} (hf : IsRadial f) :
    IsRadial (unitaryFourier _ _ f) := sorry

/-- **[BDeSS05b, §5], p. 15**: `Γ` does not affect radial functions. -/
theorem section_5_gamma_radial {f : CliffordSchwartz m} (hf : IsRadial f) :
    (schwartzDiracWeyl m).gamma f = 0 := sorry

/-- **[BDeSS05b, Proposition 4], p. 15**: for a radial `f`, `𝓕_{𝓗^±}[f] = exp(±iπm/4) 𝓕[f]`. -/
theorem proposition_4 (hm : 0 < m) {f : CliffordSchwartz m} (hf : IsRadial f) :
    cliffordFourierPlus hm (f.toLp 2) =
        Complex.exp (Complex.I * (π / 4 * m)) • fourierL2 m (f.toLp 2) ∧
      cliffordFourierMinus hm (f.toLp 2) =
        Complex.exp (-(Complex.I * (π / 4 * m))) • fourierL2 m (f.toLp 2) := sorry

/-- **[BDeSS05b, Proposition 4], p. 15**: `𝓕_{𝓗^±}[δ] = exp(±iπm/4) (1/√(2π))ᵐ`, `σ = ±1`. -/
theorem proposition_4_delta (σ : ℝ) :
    cliffordFourierHDist m σ (TemperedDistribution.delta 0) =
      Complex.exp (Complex.I * (σ * (π / 4 * m) : ℝ)) • distScalar m
        ((((2 * π) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) •
          (volume : Measure (EuclideanSpace ℝ (Fin m))).toTemperedDistribution) := sorry

/-- **[BDeSS05b, Proposition 4], p. 15**: `𝓕_{𝓗^±}[1] = exp(±iπm/4) (√(2π))ᵐ δ`, `σ = ±1`. -/
theorem proposition_4_one (σ : ℝ) :
    cliffordFourierHDist m σ (volume : Measure (EuclideanSpace ℝ (Fin m))).toTemperedDistribution =
      Complex.exp (Complex.I * (σ * (π / 4 * m) : ℝ)) • distScalar m
        ((((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) • TemperedDistribution.delta 0) := sorry

end CliffordAnalysis.Comparator.BDeSS05b
