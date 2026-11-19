/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CylindricalFourierHermite
public import CliffordAnalysis.Transform.PlaneCliffordFourierSeminorm
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic

/-!
# [BDeSS08]: The cylindrical Fourier spectrum of an L₂-basis

F. Brackx, N. De Schepper and F. Sommen, "The cylindrical Fourier spectrum of an `L₂`-basis
consisting of generalized Clifford–Hermite functions," in T. E. Simos, G. Psihoyios and
Ch. Tsitouras (eds.), *Numerical Analysis and Applied Mathematics* (ICNAAM 2008, Psalidi, Kos,
16–20 September 2008), *AIP Conference Proceedings* **1048** (2008), 686–690,
doi:10.1063/1.2991020, Zbl 1163.65339.  Read in the authors' manuscript (PDF of 8 July 2008,
4 pages without page numbers), whose pages 1–4 the docstrings give; the printed pages 686–690 are
not compared.  *The Clifford analysis toolkit*, pp. 1–2: the algebra, the product `x y`,
monogenicity, the basis (1), the Laguerre form (2), Theorem 1 (the Funk–Hecke theorem in space)
and Corollary 1.  *The cylindrical Fourier transform*, p. 2: Definition 1, the cylinders, the
coincidence with the Clifford–Fourier transform in the plane.  *Spectrum of the L₂-basis*,
pp. 2–4: the boundedness of the spectrum, the kernel decomposition (3), the parity of its terms,
A) `k` even: the Funk–Hecke step, (4), the orthogonality, [MOS, p. 245], (the integral of [4]),
the duplication formula, the series after (4), (5), the Pochhammer symbol and `₂F₂`; Remark 1
([GR, p. 427, formula 4], the two expressions for `k = 0` and the integral formula they give);
B) `k` odd.  References p. 4.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The setting is that of [BDeSS10b]: `ℝᵐ` is `EuclideanSpace ℝ (Fin m)`,
`ℂ_m` the coordinate space `CliffordCoordVec m`, `x` is `euclideanVec x`, `x ∧ ξ` is
`euclideanWedge x ξ`, the kernel `exp(x ∧ ξ)` is `cylKernelR x ξ`, `𝓕_cyl` is `cylFourier m`,
`(2π)^{−m/2}` is `fourierBesselConst m`, `A_{m−1}` is `cylSphereArea m`, `P_{k,m}` is
`legendreSpace m k`, `C_k^λ` is `gegenbauerPolynomial λ k`, `L_p^α` is `generalizedLaguerre α p`.
A left solid inner spherical monogenic `P_k` is `P ∈ homogeneousMonogenicSubmodule m k`,
evaluated as `cliffordC m (cliffordPolynomialRealize m P x)`.  `H_{2p,k}(√2 x) = 2ᵖ p!
L_p^{m/2+k−1}(|x|²)` is `hermiteLaguerre (m/2 + k − 1) p` at `|x|²`, and
`H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}` is `gaussRadialMonogenic (hermiteLaguerre (m/2 + k − 1) p) P`;
the odd-degree `H_{2p+1,k}(√2 x) = 2ᵖ p! √2 x L_p^{m/2+k}(|x|²)` gives
`gaussRadialVecMonogenic (hermiteLaguerre (m/2 + k) p) P`.  The basis function `φ_{s,P}` is
`cliffordHermiteFunction m s P`.  `₂F₂`, `₁F₂` are `hyp2F2`, `hyp1F2`, the terminating
`₂F₁(−p, b; c; z)` is `terminating2F1 p b c z`, `(α)_ℓ` is `(ascPochhammer ℝ ℓ).eval α`.

Where the formal statement departs from the paper:

* the page numbers are the manuscript's;
* "`∂ₓ` is an elliptic, rotation-invariant operator": elliptic is the invertibility of its symbol,
  `x² = −|x|²` (`toolkit_sq`), rotation invariance the commutation with `Spin(m)`
  (`toolkit_spin`);
* the spectrum of §§A)–B), (4), the series after (4), (5) and Remark 1's comparison and integral
  formula are stated for `m ≥ 3`: "the calculation method is based on the Funk–Hecke theorem in
  space which needs dimension `m > 2`" (p. 2), and `(m − 3)!`, `C_k^{(m−2)/2}` are those of
  `m ≥ 3`; the Funk–Hecke steps and the first display of Remark 1 hold for `m ≥ 2`;
* the first display of A) prints the `t`-integral outside the `r`-integral, `r` remaining free;
  it is read with the `t`-integral inside, as in [BDeSS10b];
* the sum after (4) over `ℓ ≥ k/2` is written over `ℓ = k/2 + n`, `|ξ|^{2ℓ−k} = |ξ|^{2n}`;
  `(−2)^ℓ` is `(−1)^ℓ 2^ℓ`;
* the integral of [4] is stated as in [BDeSS10b] (`α > −1`, `λ > 0`, `α − λ + 3/2 > 0`), the
  orthogonality of the `C_k^λ` as `∫_{−1}^{1} (1 − t²)^{λ−1/2} C_k^λ C_l^λ = 0`, `k ≠ l`
  (`gegenbauerIntegral`);
* [MOS, p. 245] is stated for real `z > 0`, `λ > −1` and `α > −1` (where `Γ(α + 1)` is finite), the
  paper's `Re`; [GR, p. 427] for real `ν, μ > 0`;
* "`₂F₁(a, b; c; z)` reduces to a polynomial for `a` a non-positive integer" is stated for
  `a = −n`: the series is the finite sum `terminating2F1`;
* the claim that "in case of a Clifford–Hermite function of odd degree, the calculation runs
  along similar lines" (p. 3) is stated by the spectrum of the odd-degree basis elements, which
  the paper does not print: with `c = (2k + m + 2)/2`, `2ᵖ (c)_p ∑ᵤ C(p, u)(−2)ᵘ
  ₂F₂(c + u, (k + m)/2; c, (k + 2)/2; −|ξ|²/2) ξ P_k(ξ)` for `k` odd and `(k + m − 1)/(k + 1)` times
  the same with `(k + m + 1)/2`, `(k + 3)/2` for `k` even (`section_A_odd_degree_*`);
* (1): the basis is the Hilbert sum of the spans of the `φ_{s,P}` (as in [BDeSS10b]), and the
  normalized `φ_{s,k,j}` are orthonormal: `∫ \overline{φ_{s,P}} φ_{t,Q} = δ_{st} δ_{kl}
  ∫_{S^{m−1}} P̄ Q`, the `P^{(j)}` orthonormal on the sphere; the paper's "`γ_{s,k}` depending
  on the parity of `s`" is `cliffordHermiteGamma m s k`;
* Remark 1's function `H_{2p,0}(√2 x) e^{−|x|²/2}` is the scalar function times `1 ∈ ℂ_m`;
* Corollary 1's "3D-integral" is the integral over `ℝᵐ`.

Each declaration's docstring gives the page.  No printed formula of the paper was found wrong:
(5), B), the series after (4), [MOS], [GR] and the displays of Remark 1 were checked numerically
and are proved as printed.  This file is [BDeSS08]'s reference key.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Finset Polynomial
open scoped RealInnerProductSpace Nat

open ClassicalAnalysis

namespace CliffordAnalysis.BDeSS08

/-! ### The Clifford analysis toolkit -/

/-- **[BDeSS08, toolkit], p. 1**: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`, `j ≠ k`. -/
theorem toolkit_generators {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    euclideanCliffordGenerator i * euclideanCliffordGenerator j +
      euclideanCliffordGenerator j * euclideanCliffordGenerator i = 0 :=
  euclideanCliffordGenerator_anticommute hij

/-- **[BDeSS08, toolkit], p. 1**: `eⱼ² = −1`. -/
theorem toolkit_generator_sq {m : ℕ} (i : Fin m) :
    euclideanCliffordGenerator i * euclideanCliffordGenerator i = -1 :=
  euclideanCliffordGenerator_sq i

/-- **[BDeSS08, toolkit], p. 1**: `x y = x · y + x ∧ y`, `x · y = −⟨x, y⟩`. -/
theorem toolkit_product {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y =
      (-dotProduct x y) • (1 : EuclideanCliffordAlgebra m) +
        (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
          CliffordAlgebra.ι (euclideanQuadraticForm m) y *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  ι_mul_ι_eq_dot_add_wedge x y

/-- **[BDeSS08, toolkit], p. 1**: `x ∧ y = ∑_{i<j} eᵢeⱼ(xᵢyⱼ − xⱼyᵢ)`. -/
theorem toolkit_wedge {m : ℕ} (x y : Fin m → ℝ) :
    ∑ i, ∑ j, (if i < j then (x i * y j - x j * y i) else 0) •
        euclideanCliffordMonomial m {i, j} =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
        CliffordAlgebra.ι (euclideanQuadraticForm m) y *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  sum_sum_ite_smul_monomial_eq_wedgeBivector x y

/-- **[BDeSS08, toolkit], p. 1**: `x² = −|x|²`. -/
theorem toolkit_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDeSS08, toolkit], p. 1**: `∂ₓ` is rotation invariant: it commutes with the action of
`Spin(m)`. -/
theorem toolkit_spin {m : ℕ} (s : spinGroup (euclideanQuadraticForm m))
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothDirac (smoothSpinAction s f) = smoothSpinAction s (smoothDirac f) :=
  smoothDirac_smoothSpinAction s hf

/-- **[BDeSS08, toolkit], p. 1**: `Δ_m = −∂²`. -/
theorem toolkit_laplace {m : ℕ} :
    (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac = -(schwartzDiracWeyl m).laplacian :=
  (schwartzDiracWeyl m).dirac_mul_dirac

/-- **[BDeSS08, (1)], p. 1**: the `φ_{s,k,j}` constitute a basis of `L₂(ℝᵐ)`: `L²(ℝᵐ; ℂ_m)` is
the Hilbert sum of the spans of the `φ_{s,P}`, `P ∈ M⁺_ℓ(k)`. -/
theorem equation_1 {m : ℕ} (hm : 0 < m) :
    IsHilbertSum ℂ (fun i => cliffordHermitePiece m i)
      fun i => (cliffordHermitePiece m i).subtypeₗᵢ :=
  cliffordHermitePiece_isHilbertSum hm

/-- **[BDeSS08, (1)], p. 1**: the `φ_{s,k,j} = 2^{m/4}/γ_{s,k}^{1/2} H_{s,k}(√2 x) P(√2 x)
e^{−|x|²/2}` are orthonormal: `∫ \overline{φ_{s,P}} φ_{t,Q} = δ_{st} δ_{kl} ∫_{S^{m−1}} P̄ Q`. -/
theorem equation_1_orthonormal {m : ℕ} (hm : 0 < m) {k l : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m l) (hQm : PolynomialMonogenic Q) (s t : ℕ) :
    cliffordIntegral (fun x => cliffordConj ((2 ^ ((m : ℝ) / 4) / √(cliffordHermiteGamma m s k)) •
        gaussPolyReal m (cliffordHermite s P) x) *
      ((2 ^ ((m : ℝ) / 4) / √(cliffordHermiteGamma m t l)) •
        gaussPolyReal m (cliffordHermite t Q) x)) =
      if s = t ∧ k = l then sphereInner (sphereRestrict m P) (sphereRestrict m Q) else 0 :=
  cliffordIntegral_normalized_cliffordHermite hm hP hPm hQ hQm s t

/-- **[BDeSS08, toolkit], p. 1**: `H_{s,k}(x)` is a polynomial with real coefficients depending on
`k`, a multidimensional Hermite polynomial: `H_{s,k}(x) P(x) = h(x) P(x)`, `h` the radial Hermite
polynomial of `ℝ^{m+2k}`. -/
theorem toolkit_hermite {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    cliffordHermite s P =
      Polynomial.aeval (polynomialPositionLinearMap (n := m)) (hermiteRadial (m + 2 * k) s) P :=
  cliffordHermite_eq_aeval_hermiteRadial hP hPm s

/-- **[BDeSS08, (2)], p. 2**: `H_{2p,k}(x) = 2ᵖ p! L_p^{m/2+k−1}(|x|²/2)`. -/
theorem equation_2_even {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * p) P) x =
      (2 ^ p * p.factorial * (generalizedLaguerre ((k : ℝ) + (m : ℝ) / 2 - 1) p).eval
        (euclideanNormSq x / 2)) • cliffordPolynomialRealize m P x :=
  cliffordPolynomialRealize_cliffordHermite_two_mul hP p x

/-- **[BDeSS08, (2)], p. 2**: `H_{2p+1,k}(x) = 2ᵖ p! L_p^{m/2+k}(|x|²/2) x`. -/
theorem equation_2_odd {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * p + 1) P) x =
      (2 ^ p * p.factorial * (generalizedLaguerre ((k : ℝ) + (m : ℝ) / 2) p).eval
        (euclideanNormSq x / 2)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordPolynomialRealize m P x) :=
  cliffordPolynomialRealize_cliffordHermite_two_mul_add_one hP p x

/-- **[BDeSS08, Theorem 1], p. 2**, the Funk–Hecke theorem in space:
`∫ g(r) f(t_η) S_k(ω) dV = A_{m−1} (∫₀^∞ g(r) r^{m−1} dr)
(∫_{−1}^{1} f(t)(1 − t²)^{(m−3)/2} P_{k,m}(t) dt) S_k(η)`. -/
theorem theorem_1 {m : ℕ} (hm : 2 ≤ m) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun r => r ^ (m - 1) * g r) (Ioi 0)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) {k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule m k) {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) :
    ∫ x : EuclideanSpace ℝ (Fin m), g ‖x‖ * f (⟪x, η⟫ / ‖x‖) *
        (MvPolynomial.eval (WithLp.ofLp x) p / ‖x‖ ^ k) =
      2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2) *
        (∫ r in Ioi (0 : ℝ), g r * r ^ (m - 1)) *
        (∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          (legendreSpace m k).eval t) * MvPolynomial.eval (WithLp.ofLp η) p :=
  integral_funkHecke_space hm hg hf hp hη

/-- **[BDeSS08, Theorem 1], p. 2**: `A_{m−1} = 2π^{(m−1)/2}/Γ((m − 1)/2)` is the area of
`S^{m−2}`. -/
theorem theorem_1_area (m : ℕ) :
    (sphereMeasure (m - 1)).real univ = 2 * √π ^ (m - 1) / Gamma (((m - 1 : ℕ) : ℝ) / 2) :=
  sphereMeasure_real_univ_eq_two_mul

/-- **[BDeSS08, Corollary 1], p. 2**: the integral of Theorem 1 vanishes for `f` odd and `k`
even, or `f` even and `k` odd. -/
theorem corollary_1 {m : ℕ} (hm : 2 ≤ m) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun r => r ^ (m - 1) * g r) (Ioi 0)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) {k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule m k) {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1)
    (hpar : ((∀ t, f (-t) = -f t) ∧ Even k) ∨ ((∀ t, f (-t) = f t) ∧ Odd k)) :
    ∫ x : EuclideanSpace ℝ (Fin m), g ‖x‖ * f (⟪x, η⟫ / ‖x‖) *
        (MvPolynomial.eval (WithLp.ofLp x) p / ‖x‖ ^ k) = 0 :=
  integral_funkHecke_space_eq_zero hm hg hf hp hη hpar

/-- **[BDeSS08, p. 2]**: the Legendre polynomials are even or odd according to the parity of `k`:
`P_{k,m}(−t) = (−1)ᵏ P_{k,m}(t)`. -/
theorem toolkit_legendre_parity (m k : ℕ) (t : ℝ) :
    (legendreSpace m k).eval (-t) = (-1) ^ k * (legendreSpace m k).eval t :=
  legendreSpace_eval_neg m k t

/-! ### The cylindrical Fourier transform -/

/-- **[BDeSS08, Definition 1], p. 2**: `exp(x ∧ ξ) = ∑_r (x ∧ ξ)^r/r!`. -/
theorem definition_1 {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun r : ℕ => cliffordC m ((r.factorial : ℝ)⁻¹ • euclideanWedge x ξ ^ r))
      (cliffordC m (cylKernelR x ξ)) :=
  hasSum_cylKernelR x ξ

/-- **[BDeSS08, Definition 1], p. 2**: `𝓕_cyl[f](ξ) = (2π)^{−m/2} ∫ exp(x ∧ ξ) f(x) dV(x)`. -/
theorem definition_1_transform {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m f ξ = fourierBesselConst m • ∫ x, cliffordMulC (cylKernelR x ξ) (f x) :=
  cylFourier_eq f ξ

/-- **[BDeSS08, p. 2]**: for a fixed `ξ` the phase of `exp(x ∧ ξ)` is constant on the co-axial
cylinders around `ℝξ`: `|x ∧ ξ| = |ξ| dist(x, ℝξ)`. -/
theorem section_2_cylinder {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    wedgeNorm x ξ = ‖ξ‖ * ‖x - (⟪x, ξ⟫ / ‖ξ‖ ^ 2) • ξ‖ :=
  wedgeNorm_eq_norm_mul_norm_sub x ξ

/-- **[BDeSS08, p. 2]**: the level surfaces of the classical phase `⟨x, ξ⟩ = |x||ξ| cos(x, ξ)` are
the planes perpendicular to `ξ`. -/
theorem section_2_planes {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    Real.cos (InnerProductGeometry.angle x ξ) * (‖x‖ * ‖ξ‖) = ⟪x, ξ⟫ :=
  InnerProductGeometry.cos_angle_mul_norm_mul_norm x ξ

/-- **[BDeSS08, p. 2]**: in dimension two the cylindrical Fourier transform coincides with the
Clifford–Fourier transform of [2, 3] (`𝓕_{𝓗^−}`, kernel `exp(−(ξ ∧ x))`). -/
theorem section_2_two (f : EuclideanSpace ℝ (Fin 2) → CliffordCoordVec 2)
    (y : EuclideanSpace ℝ (Fin 2)) : cylFourier 2 f y = planeCliffordFourier (-1) f y :=
  cylFourier_two f y

/-! ### The spectrum of the L₂-basis -/

/-- **[BDeSS08, p. 2]**: `𝓕_cyl : L₁(ℝᵐ) → L_∞(ℝᵐ) ∩ C₀(ℝᵐ)`. -/
theorem section_3_bounded {m : ℕ} (hm : 2 ≤ m) {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m}
    (hf : Integrable f) :
    MemLp (cylFourier m f) ⊤ volume ∧ Continuous (cylFourier m f) ∧
      Tendsto (cylFourier m f) (cocompact _) (𝓝 0) ∧
      ∀ ξ, ‖cylFourier m f ξ‖ ≤ 2 * (2 / π) ^ ((m : ℝ) / 2) * ∫ x, ‖f x‖ :=
  cylFourier_integrable hm hf

/-- **[BDeSS08, p. 2]**: the basis elements belong to `𝓢(ℝᵐ) ⊂ L₁(ℝᵐ)`, so their cylindrical
Fourier image is bounded and continuous (and vanishes at infinity). -/
theorem section_3_basis {m : ℕ} (hm : 2 ≤ m) (s : ℕ) (P : CliffordPolynomial m) :
    Integrable (cliffordHermiteFunction m s P) ∧
      MemLp (cylFourier m (cliffordHermiteFunction m s P)) ⊤ volume ∧
      Continuous (cylFourier m (cliffordHermiteFunction m s P)) ∧
      Tendsto (cylFourier m (cliffordHermiteFunction m s P)) (cocompact _) (𝓝 0) :=
  cylFourier_cliffordHermiteFunction hm s P

/-- **[BDeSS08, (3)], p. 2**: `exp(x ∧ ξ) = cos(rρ√(1 − t²)) − rρ t sinc(rρ√(1 − t²))
− rρ η ω sinc(rρ√(1 − t²))`, `x = rω`, `ξ = ρη`, `t = ⟨ω, η⟩`. -/
theorem equation_3 {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0)
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylKernelR x (ρ • η) =
      Real.cos (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) • (1 : EuclideanCliffordAlgebra m) -
        (‖x‖ * ρ * (⟪x, η⟫ / ‖x‖) * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) • 1 -
        (‖x‖ * ρ * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
          (euclideanVec η * euclideanVec (‖x‖⁻¹ • x)) :=
  cylKernelR_smul_unit_eq hx hη hρ

/-- **[BDeSS08, p. 3]**: `sinc(x) = sin(x)/x`. -/
theorem section_3_sinc {x : ℝ} (hx : x ≠ 0) : Real.sinc x = Real.sin x / x :=
  Real.sinc_of_ne_zero hx

/-- **[BDeSS08, p. 3]**: the terms `A` and `C` of (3) are even functions of `t_η`, `B` is odd. -/
theorem section_3_parity (r ρ t : ℝ) :
    Real.cos (r * ρ * √(1 - (-t) ^ 2)) = Real.cos (r * ρ * √(1 - t ^ 2)) ∧
      -(r * ρ * (-t) * Real.sinc (r * ρ * √(1 - (-t) ^ 2))) =
        -(-(r * ρ * t * Real.sinc (r * ρ * √(1 - t ^ 2)))) ∧
      -(r * ρ * Real.sinc (r * ρ * √(1 - (-t) ^ 2))) =
        -(r * ρ * Real.sinc (r * ρ * √(1 - t ^ 2))) :=
  cylKernel_pieces_parity r ρ t

/-- **[BDeSS08, p. 3]**: `φ_{2p,k,j}` is, up to constants, `H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}`:
`φ_{2p,P}(x) = 2^{k/2} 2ᵖ p! L_p^{m/2+k−1}(|x|²) P(x) e^{−|x|²/2}`. -/
theorem section_3_basis_even {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m (2 * p) P x = ((√2 ^ k : ℝ) : ℂ) •
      gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P x :=
  cliffordHermiteFunction_two_mul_eq hP p x

/-- **[BDeSS08, p. 3]**: the Clifford–Hermite functions of odd degree:
`φ_{2p+1,P}(x) = 2^{(k+1)/2} 2ᵖ p! L_p^{m/2+k}(|x|²) x P(x) e^{−|x|²/2}`. -/
theorem section_3_basis_odd {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m (2 * p + 1) P x = ((√2 ^ (k + 1) : ℝ) : ℂ) •
      gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P x :=
  cliffordHermiteFunction_two_mul_add_one_eq hP p x

/-! ### A) `k` even -/

/-- **[BDeSS08, A)], p. 3**, the first display: the `B`- and `C`-terms vanish and
`𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ρη) = 2ᵖ p! A_{m−1}/(2π)^{m/2} P_k(η)
∫₀^∞ L_p^{m/2+k−1}(r²) e^{−r²/2} r^{k+m−1} ∫_{−1}^{1} cos(rρ√(1 − t²)) (1 − t²)^{(m−3)/2}
P_{k,m}(t) dt dr`. -/
theorem section_A_funkHecke {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) (ρ • η) =
      (2 ^ p * (p ! : ℝ) * cylSphereArea m * fourierBesselConst m *
        ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (k + m - 1) *
          ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  cylFourier_gaussRadialMonogenic_hermiteLaguerre_funkHecke hm hk hP p hη hρ

/-- **[BDeSS08, (4)], p. 3**: `𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ρη)
= 2ᵖ p! A_{m−1}/(2π)^{m/2} k!(m − 3)!/(k + m − 3)! P_k(η) ∑_ℓ (−1)^ℓ/(2ℓ)! ρ^{2ℓ}
(∫₀^∞ L_p^{m/2+k−1}(r²) e^{−r²/2} r^{2ℓ+k+m−1} dr) (∫_{−1}^{1} (1 − t²)^{(2ℓ+m−3)/2}
C_k^{(m−2)/2}(t) dt)`. -/
theorem equation_4 {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    HasSum (fun l : ℕ => (-1) ^ l / ((2 * l)! : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t)
      (∑' l : ℕ, (-1) ^ l / ((2 * l)! : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t) ∧
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) (ρ • η) =
      (2 ^ p * (p ! : ℝ) * cylSphereArea m * fourierBesselConst m *
        ((k ! * (m - 3)! : ℕ) / ((k + m - 3)! : ℝ)) * ∑' l : ℕ, (-1) ^ l / ((2 * l)! : ℝ) *
          ρ ^ (2 * l) *
          (∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) *
            Real.exp (-r ^ 2 / 2) * r ^ (2 * l + k + m - 1)) *
          ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
            (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  cylFourier_gaussRadialMonogenic_hermiteLaguerre_even_gegenbauer hm hk hP p hη hρ

/-- **[BDeSS08, p. 3]**: the Legendre polynomials in `ℝᵐ` in terms of the Gegenbauer polynomials:
`P_{k,m}(t) = k!(m − 3)!/(k + m − 3)! C_k^{(m−2)/2}(t)`. -/
theorem section_A_legendre {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (t : ℝ) :
    (legendreSpace m k).eval t = ((k.factorial * (m - 3).factorial : ℕ) : ℝ) /
      ((k + m - 3).factorial : ℝ) * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t :=
  legendreSpace_eval hm k t

/-- **[BDeSS08, p. 3]**: the `C_k^λ` are orthogonal on `]−1, 1[` with respect to
`(1 − t²)^{λ−1/2}`, `λ > −1/2`. -/
theorem section_A_gegenbauer_orthogonal {μ : ℝ} (hμ : -1 / 2 < μ) {k l : ℕ} (hkl : k ≠ l) :
    gegenbauerIntegral μ (gegenbauerPolynomial μ k * gegenbauerPolynomial μ l) = 0 :=
  gegenbauerIntegral_gegenbauerPolynomial_mul hμ hkl

/-- **[BDeSS08, p. 3]**: for `ℓ < k/2`,
`∫_{−1}^{1} (1 − t²)^ℓ (1 − t²)^{(m−3)/2} C_k^{(m−2)/2}(t) dt = 0` (here for every `λ > −1/2`). -/
theorem section_A_orthogonality {lam : ℝ} (hlam : -1 / 2 < lam) {l k : ℕ} (hlk : 2 * l < k) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * (1 - t ^ 2) ^ (lam - 1 / 2) *
      (gegenbauerPolynomial lam k).eval t = 0 :=
  integral_one_sub_sq_pow_mul_gegenbauerWeight_eq_zero hlam hlk

/-- **[BDeSS08, p. 3], [MOS, p. 245]**: `∫₀^∞ e^{−zu} u^λ L_n^α(u) du
= Γ(λ + 1) Γ(α + n + 1)/(n! Γ(α + 1)) z^{−λ−1} ₂F₁(−n, λ + 1; α + 1; z⁻¹)`. -/
theorem section_A_laguerre_laplace {z lam α : ℝ} (hz : 0 < z) (hlam : -1 < lam) (hα : -1 < α)
    (n : ℕ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(z * u)) * u ^ lam * (generalizedLaguerre α n).eval u =
      Gamma (lam + 1) * Gamma (α + n + 1) / ((n ! : ℝ) * Gamma (α + 1)) * z ^ (-lam - 1) *
        terminating2F1 n (lam + 1) (α + 1) z⁻¹ :=
  integral_exp_neg_mul_rpow_mul_generalizedLaguerre hz hlam hα n

/-- **[BDeSS08, p. 3]**, the integral formula of [4]: `∫_{−1}^{1} (1 − t²)^α C_k^λ(t) dt
= √π 2^{2α+1} Γ(α+1)² Γ(k+2λ) Γ(α+3/2) Γ(λ+1/2) Γ((2α−2λ+3)/2) / (k! Γ(2λ) Γ(2α+2)
Γ((−k+1)/2) Γ((k+2λ+1)/2) Γ((2α+3+k)/2) Γ((2α−2λ+3−k)/2))`. -/
theorem section_A_integral {α lam : ℝ} (hα : -1 < α) (hlam : 0 < lam)
    (hαlam : 0 < α - lam + 3 / 2) (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ α * (gegenbauerPolynomial lam k).eval t =
      √π * 2 ^ (2 * α + 1) * Gamma (α + 1) ^ 2 * Gamma (k + 2 * lam) * Gamma (α + 3 / 2) *
          Gamma (lam + 1 / 2) * Gamma ((2 * α - 2 * lam + 3) / 2) /
        ((k.factorial : ℝ) * Gamma (2 * lam) * Gamma (2 * α + 2) * Gamma ((-(k : ℝ) + 1) / 2) *
          Gamma ((k + 2 * lam + 1) / 2) * Gamma ((2 * α + 3 + k) / 2) *
          Gamma ((2 * α - 2 * lam + 3 - k) / 2)) :=
  integral_one_sub_sq_rpow_mul_gegenbauer hα hlam hαlam k

/-- **[BDeSS08, p. 3]**: `Γ(2z) = π^{−1/2} 2^{2z−1} Γ(z) Γ(z + 1/2)`. -/
theorem section_A_duplication (z : ℝ) :
    Gamma (2 * z) = π ^ (-(1 / 2 : ℝ)) * 2 ^ (2 * z - 1) * Gamma z * Gamma (z + 1 / 2) :=
  Gamma_two_mul_eq z

/-- **[BDeSS08, p. 3]**, the series after (4): `𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ)
= 2^{p+k/2}√π Γ(m/2 + k + p)/(Γ((−k + 1)/2) Γ((k + m − 1)/2) Γ(m/2 + k)) P_k(ξ)
∑_{ℓ ≥ k/2} (−2)^ℓ ℓ! Γ((2ℓ + m − 1)/2)/((2ℓ)! Γ((2ℓ + 2 − k)/2))
₂F₁(−p, (k + 2ℓ + m)/2; m/2 + k; 2) |ξ|^{2ℓ−k}`. -/
theorem section_A_series {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    (ξ : EuclideanSpace ℝ (Fin m)) :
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

/-- **[BDeSS08, p. 3]**: `₂F₁(a, b; c; z)` reduces to a polynomial for `a = −n`. -/
theorem section_A_terminating (n : ℕ) (b c z : ℝ) :
    HasSum (fun u : ℕ => (ascPochhammer ℝ u).eval (-(n : ℝ)) * (ascPochhammer ℝ u).eval b /
      ((ascPochhammer ℝ u).eval c * (u ! : ℝ)) * z ^ u) (terminating2F1 n b c z) :=
  hasSum_terminating2F1 n b c z

/-- **[BDeSS08, (5)], p. 4**, `k` even: `𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ)
= 2ᵖ ((m + 2k)/2)_p P_k(ξ) ∑_{u ≤ p} C(p, u) (−2)ᵘ
₂F₂((2k + m + 2u)/2, (m − 1 + k)/2; (2k + m)/2, (k + 1)/2; −|ξ|²/2)`. -/
theorem equation_5 {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (2 ^ p * (ascPochhammer ℝ p).eval (((m : ℝ) + 2 * k) / 2) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 ((2 * (k : ℝ) + m + 2 * u) / 2)
          (((m : ℝ) - 1 + k) / 2) ((2 * (k : ℝ) + m) / 2) (((k : ℝ) + 1) / 2) (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussRadialMonogenic_hermiteLaguerre_even hm hk hP p ξ

/-- **[BDeSS08, p. 4]**: the Pochhammer symbol `(α)_ℓ = α(α + 1)⋯(α + ℓ − 1) = Γ(α + ℓ)/Γ(α)`. -/
theorem section_A_pochhammer {α : ℝ} (hα : 0 < α) (l : ℕ) :
    (ascPochhammer ℝ l).eval α = ∏ i ∈ range l, (α + i) ∧
      (ascPochhammer ℝ l).eval α = Gamma (α + l) / Gamma α :=
  ascPochhammer_eval_eq_Gamma_div hα l

/-- **[BDeSS08, p. 4]**: `₂F₂(a, b; c, d; z) = ∑_ℓ (a)_ℓ(b)_ℓ/((c)_ℓ(d)_ℓ) z^ℓ/ℓ!`. -/
theorem section_A_hyp2F2 (a b : ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (z : ℝ) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b /
      ((ascPochhammer ℝ n).eval c * (ascPochhammer ℝ n).eval d * (n ! : ℝ)) * z ^ n)
      (hyp2F2 a b c d z) :=
  hasSum_hyp2F2 a b hc hd z

/-! ### Remark 1 -/

/-- **[BDeSS08, Remark 1], p. 4**, [GR, p. 427, formula 4 with `u = 1`]:
`∫₀¹ x^{2ν−1} (1 − x²)^{μ−1} cos(ax) dx = ½ Γ(μ) Γ(ν)/Γ(μ + ν) ₁F₂(ν; 1/2, ν + μ; −a²/4)`. -/
theorem remark_1_gradshteyn {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (a : ℝ) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * ν - 1) * (1 - x ^ 2) ^ (μ - 1) * Real.cos (a * x) =
      1 / 2 * (Gamma μ * Gamma ν / Gamma (μ + ν)) * hyp1F2 ν (1 / 2) (ν + μ) (-a ^ 2 / 4) :=
  integral_rpow_mul_one_sub_sq_rpow_mul_cos hν hμ a

/-- **[BDeSS08, Remark 1], p. 4**: `₁F₂(a; b, c; z) = ∑ₙ (a)ₙ/((b)ₙ(c)ₙ n!) zⁿ`. -/
theorem remark_1_hyp1F2 (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (z : ℝ) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a /
      ((ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c * (n ! : ℝ)) * z ^ n)
      (hyp1F2 a b c z) :=
  hasSum_hyp1F2 a hb hc z

/-- **[BDeSS08, Remark 1], p. 4**: by the Funk–Hecke theorem,
`𝓕_cyl[H_{2p,0}(√2 x) e^{−|x|²/2}](ξ) = 2^{p−m/2+1} p!/Γ(m/2) ∫₀^∞ L_p^{m/2−1}(r²) e^{−r²/2} r^{m−1}
₁F₂((m − 1)/2; 1/2, m/2; −r²|ξ|²/4) dr`. -/
theorem remark_1 {m : ℕ} (hm : 2 ≤ m) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) =>
        ((hermiteLaguerre ((m : ℝ) / 2 - 1) p).eval (‖x‖ ^ 2) *
          Real.exp (-‖x‖ ^ 2 / 2)) • cliffordC m 1) ξ =
      (2 ^ ((p : ℝ) - (m : ℝ) / 2 + 1) * (p ! : ℝ) / Gamma ((m : ℝ) / 2) *
        ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (m - 1) *
          hyp1F2 (((m : ℝ) - 1) / 2) (1 / 2) ((m : ℝ) / 2) (-(r ^ 2 * ‖ξ‖ ^ 2) / 4)) •
        cliffordC m 1 :=
  cylFourier_hermiteLaguerre_zero hm p ξ

/-- **[BDeSS08, Remark 1], p. 4**, (5) at `k = 0`: `𝓕_cyl[H_{2p,0}(√2 x) e^{−|x|²/2}](ξ)
= 2ᵖ Γ(m/2 + p)/Γ(m/2) ∑_{u ≤ p} C(p, u) (−2)ᵘ ₂F₂((m + 2u)/2, (m − 1)/2; m/2, 1/2; −|ξ|²/2)`. -/
theorem remark_1_closed {m : ℕ} (hm : 3 ≤ m) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (fun x : EuclideanSpace ℝ (Fin m) =>
        ((hermiteLaguerre ((m : ℝ) / 2 - 1) p).eval (‖x‖ ^ 2) *
          Real.exp (-‖x‖ ^ 2 / 2)) • cliffordC m 1) ξ =
      (2 ^ p * Gamma ((m : ℝ) / 2 + p) / Gamma ((m : ℝ) / 2) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 (((m : ℝ) + 2 * u) / 2) (((m : ℝ) - 1) / 2)
          ((m : ℝ) / 2) (1 / 2) (-‖ξ‖ ^ 2 / 2)) • cliffordC m 1 :=
  cylFourier_hermiteLaguerre_zero_closed hm p ξ

/-- **[BDeSS08, Remark 1], p. 4**, the integral formula: `∫₀^∞ L_p^{m/2−1}(r²) e^{−r²/2} r^{m−1}
₁F₂((m − 1)/2; 1/2, m/2; −r²|ξ|²/4) dr = 2^{m/2−1} Γ(m/2 + p)/p!
∑_{u ≤ p} C(p, u) (−2)ᵘ ₂F₂(m/2 + u, (m − 1)/2; m/2, 1/2; −|ξ|²/2)`. -/
theorem remark_1_integral {m : ℕ} (hm : 3 ≤ m) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 - 1) p).eval (r ^ 2) *
        Real.exp (-r ^ 2 / 2) * r ^ (m - 1) *
        hyp1F2 (((m : ℝ) - 1) / 2) (1 / 2) ((m : ℝ) / 2) (-(r ^ 2 * ‖ξ‖ ^ 2) / 4) =
      2 ^ ((m : ℝ) / 2 - 1) * Gamma ((m : ℝ) / 2 + p) / (p ! : ℝ) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 ((m : ℝ) / 2 + u) (((m : ℝ) - 1) / 2)
          ((m : ℝ) / 2) (1 / 2) (-‖ξ‖ ^ 2 / 2) :=
  integral_generalizedLaguerre_mul_hyp1F2 hm p ξ

/-! ### B) `k` odd -/

/-- **[BDeSS08, B)], p. 4**, `k` odd: `𝓕_cyl[H_{2p,k}(√2 x) P_k(x) e^{−|x|²/2}](ξ)
= −2ᵖ ((m + 2k)/2)_p P_k(ξ) ∑_{u ≤ p} C(p, u) (−2)ᵘ
₂F₂((2k + m + 2u)/2, (k + m)/2; (2k + m)/2, (k + 2)/2; −|ξ|²/2)`. -/
theorem section_B {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (-(2 ^ p * (ascPochhammer ℝ p).eval (((m : ℝ) + 2 * k) / 2) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 ((2 * (k : ℝ) + m + 2 * u) / 2)
          (((k : ℝ) + m) / 2) ((2 * (k : ℝ) + m) / 2) (((k : ℝ) + 2) / 2) (-‖ξ‖ ^ 2 / 2))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussRadialMonogenic_hermiteLaguerre_odd hm hk hP p ξ

/-! ### The basis elements of odd degree -/

/-- **[BDeSS08, p. 3]**: "in case of a Clifford–Hermite function of odd degree, the calculation
runs along similar lines"; `k` odd, with `c = (2k + m + 2)/2`:
`𝓕_cyl[2ᵖ p! L_p^{m/2+k}(|x|²) x P_k(x) e^{−|x|²/2}](ξ) = 2ᵖ (c)_p ξ P_k(ξ)
∑_{u ≤ p} C(p, u) (−2)ᵘ ₂F₂(c + u, (k + m)/2; c, (k + 2)/2; −|ξ|²/2)`. -/
theorem section_A_odd_degree_odd {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P) ξ =
      (2 ^ p * (ascPochhammer ℝ p).eval ((2 * (k : ℝ) + m + 2) / 2) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 ((2 * (k : ℝ) + m + 2 + 2 * u) / 2)
          (((k : ℝ) + m) / 2) ((2 * (k : ℝ) + m + 2) / 2) (((k : ℝ) + 2) / 2) (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussRadialVecMonogenic_hermiteLaguerre_odd hm hk hP p ξ

/-- **[BDeSS08, p. 3]**: the odd-degree case, `k` even, with `c = (2k + m + 2)/2`:
`𝓕_cyl[2ᵖ p! L_p^{m/2+k}(|x|²) x P_k(x) e^{−|x|²/2}](ξ) = (k + m − 1)/(k + 1) 2ᵖ (c)_p ξ P_k(ξ)
∑_{u ≤ p} C(p, u) (−2)ᵘ ₂F₂(c + u, (k + m + 1)/2; c, (k + 3)/2; −|ξ|²/2)`. -/
theorem section_A_odd_degree_even {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P) ξ =
      (((k : ℝ) + m - 1) / ((k : ℝ) + 1) *
        (2 ^ p * (ascPochhammer ℝ p).eval ((2 * (k : ℝ) + m + 2) / 2) * ∑ u ∈ range (p + 1),
          (p.choose u : ℝ) * (-2) ^ u * hyp2F2 ((2 * (k : ℝ) + m + 2 + 2 * u) / 2)
            (((k : ℝ) + m + 1) / 2) ((2 * (k : ℝ) + m + 2) / 2) (((k : ℝ) + 3) / 2)
            (-‖ξ‖ ^ 2 / 2))) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussRadialVecMonogenic_hermiteLaguerre_even hm hk hP p ξ

end CliffordAnalysis.BDeSS08
