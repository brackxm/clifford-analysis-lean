/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.PlaneCliffordFourierSeminorm
public import CliffordAnalysis.Spherical.SphereAngularSymmetry
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic

/-!
# [BDeSS06]: The two-dimensional Clifford–Fourier transform

F. Brackx, N. De Schepper and F. Sommen, "The two-dimensional Clifford–Fourier transform,"
*Journal of Mathematical Imaging and Vision* 26 (2006), no. 1–2, 5–18,
doi:10.1007/s10851-006-3605-y (Zbl 1122.42016); read in the published version (PDF, 14 pp.,
printed pages 5–18), whose PDF pages the docstrings give (printed page = PDF page + 4), with the
formulas checked on the authors' LaTeX source of a preprint version (sections 2–5 only, with the
normalization `exp(∓iπ/2 (Γ − m/2))𝓕` of [BDeSS05b]).  §1, pp. 1–3: introduction, a survey of
other hypercomplex Fourier transforms (no results).  §2, pp. 3–5: Clifford algebra and analysis.
§3, p. 5: the Clifford–Fourier transform.  §4, pp. 5–7: Lemma 4.1, 4.1 (pp. 6–7) the kernel of
`𝓕_{𝓗^+}`, (1), (2), Lemma 4.2, Remark 4.2, Lemma 4.3; 4.2 (p. 7) the kernel of `𝓕_{𝓗^−}` and the
second Remark 4.2 (Fourier cosine and sine transforms, the co-axial transform).  §5, pp. 8–11:
5.1 (p. 8) Theorem 5.1, Proposition 5.1, Remark 5.1; 5.2 (p. 9) Theorem 5.2 with (3), Corollary 5.1,
the second Remark 5.1, Propositions 5.2–5.3, Theorem 5.3; 5.3 (p. 10) Lemmas 5.1–5.2,
Proposition 5.4, Theorem 5.4; 5.4 (pp. 10–11) (4), (5), Remark 5.3 and the transform of Ebling and
Scheuermann; 5.5 (p. 11) the box function, (6).  §6, p. 12: vector field signals.  §7, p. 12:
Clifford–Gabor filters, Definition 7.1, Proposition 7.1, Remark 7.1.  References p. 13.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The setting: `ℝ²` is `EuclideanSpace ℝ (Fin 2)` (coordinates `y 0, y 1`
for the paper's `y₁, y₂`), `ℂ₂` the coordinate space `CliffordCoordVec 2` of `ℂ ⊗ ℝ_{0,2}`, with the
product `λμ = cliffordCoordMul λ μ`, the Hermitian conjugation `λ† = cliffordDagger 2 λ`, the left
multiplication `cliffordMulC` by `ℝ_{0,2}`, `e₁₂ = bivector12`, `P^± = idemPlus, idemMinus`.
`exp(t e₁₂) = cos t + e₁₂ sin t` is `planeExp t`, and `y ∧ x = wedge12 y x · e₁₂`.
`𝓕_{𝓗^±}` on functions is the integral transform `planeCliffordFourier σ`, `σ = ±1`, with the kernel
`exp(σ (y ∧ x))`; on `𝓢(ℝ²; ℂ₂)` it is `planeCliffordFourierSchwartz σ`, on `L²(ℝ²; ℂ₂)`
`planeCliffordFourierL2 σ = exp(−iπ/2 (𝓗 + σΓ))`, the spectral exponential of [BDeSS05b]'s
`Spherical/CliffordFourierTransform.lean`; `𝓕[f]` is `unitaryFourierIntegral f`, `L₁₂` is
`angularDerivPlane` and `Γ = −e₁₂L₁₂` on smooth functions of the plane is `planeGamma`.

Where the formal statement departs from the paper:

* **the normalization**: the paper defines `𝓕_{𝓗^±} = exp(−iπ/2 (𝓗 ± Γ)) = exp(∓iπ/2 Γ) 𝓕` (p. 5,
  p. 9) and attributes it to [BDeSS05b], whose transform is `exp(∓iπ/2 (Γ − m/2)) 𝓕`; the two differ
  by `e^{∓iπm/4} = ∓i` at `m = 2` (`section_3_normalization`); the library follows the paper here;
* the operator exponentials `exp(t L₁₂)`, `exp(−itΓ)` acting on functions are the series
  `∑ₖ (1/k!) tᵏ L₁₂ᵏ f`, `∑ₖ (1/k!)(−it)ᵏ Γᵏ f` (`HasSum`); on `L²` they are the spectral multipliers;
  (1) and the step to (2) are stated termwise;
* `exp(y ∧ x)` is `planeExp (wedge12 y x)`, with the exponential series `hasSum_planeExp`; the
  co-axial kernel of the second Remark 4.2 (3) is stated for `x ∧ y ≠ 0`;
* Lemma 4.2 is stated for `f` the restriction of an entire function on `ℂ²` (with `f` smooth), which
  covers the plane waves it is applied to; as printed, for real-analytic `f`, it fails
  (`lemma_4_2_printed`);
* `L₁(ℝ²; ℂ₂)` is `Integrable`, `L_∞ ∩ C₀` is `MemLp · ⊤`, continuity and the limit `0` at
  infinity; the box function is `planeBox a b c d · A` with `A ∈ ℂ₂` written on the right,
  `a ≤ b`, `c ≤ d`, at `y₁y₂ ≠ 0`; the convolution theorem takes the parabivector and the vector
  parts with complex-valued components;
* the seminorms of (3) are `seminormStar`, `seminormP`, with `|·|` the norm of `ℂ₂`; that they form
  equivalent systems is stated as: each generates mathlib's topology of `𝓢(ℝ²; ℂ₂)`
  (`WithSeminorms`), in which `S(ℝ²; ℂ₂)`-convergence is read; `L²`-convergence is in
  `ComplexCliffordL2 2`; the adjoint of Proposition 5.4 (v) is the Hilbert adjoint for the inner
  product `[(f, g)₂]₀`, the `ℂ₂`-valued `(φ, ψ)₂ = ∫ φ†ψ` entering Lemma 5.1 on `𝓢`;
* the isomorphism of `ℝ_{2,0}` and `ℝ_{0,2}` invoked for the Ebling–Scheuermann transform (p. 11) is
  read as the identification of the two pseudoscalars `e₁₂`, the kernel `exp(−e₁₂(x₁y₁ + x₂y₂))`
  being taken in `ℝ_{0,2}`;
* §3's display of `𝓕` as iterated one-dimensional transforms is stated at `m = 2`, the dimension
  of the paper, for integrable `f`; the negative claim of Remark 5.1 (2) is stated for `f = e₁ 1_{[0,1]²}`;
* the two remarks numbered 4.2 and the two numbered 5.1 are told apart by their subject;
* the Gauss function's `σ` is `τ`, the sign `±` being `s`.

Each declaration's docstring gives the page. This file is [BDeSS06]'s reference key:
`references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology
open scoped RealInnerProductSpace ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.BDeSS06

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ₂" => CliffordCoordVec 2

/-! ### §2: Clifford algebra and Clifford analysis -/

/-- **[BDeSS06, §2], p. 4**: the Hermitian conjugation, `(λμ)† = μ†λ†`. -/
theorem section_2_dagger_mul {m : ℕ} (x y : CliffordCoordVec m) :
    cliffordDagger m (cliffordCoordMul x y) =
      cliffordCoordMul (cliffordDagger m y) (cliffordDagger m x) :=
  cliffordDagger_mul x y

/-- **[BDeSS06, §2], p. 4**: `(μ_A e_A)† = μ_A^c e_A^†`. -/
theorem section_2_dagger_basis {m : ℕ} (c : ℂ) (A : Finset (Fin m)) :
    cliffordDagger m (c • cliffordC m (euclideanCliffordBasis m A)) =
      starRingEnd ℂ c • cliffordC m (cliffordConj (euclideanCliffordBasis m A)) :=
  cliffordDagger_smul_cliffordC c _

/-- **[BDeSS06, §2], p. 4**: `e_j^† = −e_j`. -/
theorem section_2_dagger_generator {m : ℕ} (j : Fin m) :
    cliffordDagger m (cliffordC m (euclideanCliffordGenerator j)) =
      -cliffordC m (euclideanCliffordGenerator j) :=
  cliffordDagger_cliffordC_generator j

/-- **[BDeSS06, §2], p. 4**: the Hermitian inner product `(λ, μ) = [λ†μ]₀`. -/
theorem section_2_inner {m : ℕ} (x y : CliffordCoordVec m) :
    inner ℂ x y = cliffordCoordMul (cliffordDagger m x) y ∅ :=
  inner_eq_cliffordDagger_mul x y

/-- **[BDeSS06, §2], p. 4**: `|λ|² = [λ†λ]₀ = ∑_A |λ_A|²`. -/
theorem section_2_norm {m : ℕ} (x : CliffordCoordVec m) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = cliffordCoordMul (cliffordDagger m x) x ∅ ∧ ‖x‖ ^ 2 = ∑ A, ‖x A‖ ^ 2 :=
  norm_sq_eq_cliffordDagger_mul_self_eq_sum x

/-- **[BDeSS06, §2], p. 4**: `|λμ| ≤ 2ᵐ|λ||μ|` and `|λ + μ| ≤ |λ| + |μ|`. -/
theorem section_2_norm_mul {m : ℕ} (x y : CliffordCoordVec m) :
    ‖cliffordCoordMul x y‖ ≤ 2 ^ m * ‖x‖ * ‖y‖ ∧ ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  norm_cliffordCoordMul_le_and_add_le x y

/-- **[BDeSS06, §2], p. 4**: the multi-vector structure, `λ = ∑_{k=0}^m [λ]_k`. -/
theorem section_2_multivector {m : ℕ} (a : EuclideanCliffordAlgebra m) :
    ∑ r ∈ Finset.range (m + 1), gradeProj m r a = a :=
  sum_gradeProj a

/-- **[BDeSS06, §2], p. 4**: the pseudoscalar squares to `±1`, `e_M² = (−1)^{m(m+1)/2}`. -/
theorem section_2_pseudoscalar_sq (m : ℕ) :
    euclideanPseudoscalar m * euclideanPseudoscalar m =
      ((-1 : ℝ) ^ (m * (m + 1) / 2)) • (1 : EuclideanCliffordAlgebra m) :=
  euclideanPseudoscalar_mul_self m

/-- **[BDeSS06, §2], p. 4**: the pseudoscalar commutes or anti-commutes with the `p`-vectors,
`e_M v = (−1)^{p(m−1)} v e_M`. -/
theorem section_2_pseudoscalar_commute {m p : ℕ} {v : EuclideanCliffordAlgebra m}
    (hv : ∀ S, (euclideanCliffordBasis m).repr v S ≠ 0 → S.card = p) :
    euclideanPseudoscalar m * v = ((-1 : ℝ) ^ (p * (m - 1))) • (v * euclideanPseudoscalar m) :=
  euclideanPseudoscalar_mul_eq_of_grade hv

/-- **[BDeSS06, §2], p. 4**: `xy = x · y + x ∧ y`, `x · y = −⟨x, y⟩`, `x ∧ y = ½(xy − yx)`. -/
theorem section_2_product {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y =
      (-dotProduct x y) • (1 : EuclideanCliffordAlgebra m) +
        (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
          CliffordAlgebra.ι (euclideanQuadraticForm m) y *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  ι_mul_ι_eq_dot_add_wedge x y

/-- **[BDeSS06, §2], p. 4**: `x ∧ y = ∑_{i<j} eᵢeⱼ(xᵢyⱼ − xⱼyᵢ)`. -/
theorem section_2_wedge {m : ℕ} (x y : Fin m → ℝ) :
    ∑ i, ∑ j, (if i < j then (x i * y j - x j * y i) else 0) •
        euclideanCliffordMonomial m {i, j} =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
        CliffordAlgebra.ι (euclideanQuadraticForm m) y *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  sum_sum_ite_smul_monomial_eq_wedgeBivector x y

/-- **[BDeSS06, §2], p. 4**: `x² = −|x|²`. -/
theorem section_2_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDeSS06, §2], p. 4**: `Δ_m = −∂²`. -/
theorem section_2_laplace {m : ℕ} :
    (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac = -(schwartzDiracWeyl m).laplacian :=
  (schwartzDiracWeyl m).dirac_mul_dirac

/-- **[BDeSS06, §2], p. 4**: in spherical coordinates `∂ = ω(∂_r + Γ/r)`, at `x ≠ 0`. -/
theorem section_2_spherical {m : ℕ} (x : EuclideanPoint m) (hx : x ≠ 0)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac f x = CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
      ((euclideanCliffordCoordinateEquiv m).symm (fderiv ℝ (cliffordCoordinates f) x
          ((euclideanNorm x)⁻¹ • x)) + (euclideanNorm x)⁻¹ • smoothAngular f x) :=
  smoothDirac_eq_ω_mul x hx hf

/-- **[BDeSS06, §2], p. 4**: `Γ = −x ∧ ∂ = −∑_{i<j} eᵢeⱼ(xᵢ∂ⱼ − xⱼ∂ᵢ)`, as `−½ ∑_{i,j}`. -/
theorem section_2_angular {m : ℕ} (f : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (x : EuclideanPoint m) :
    smoothAngular f x = -((1 / 2 : ℝ) • ∑ i, ∑ j,
      (CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector j)) *
          smoothAngularPart i j f x) :=
  smoothAngular_eq_sum_smoothAngularPart f x

/-! ### §3: the Clifford–Fourier transform -/

/-- **[BDeSS06, §3], p. 5**: `𝓕[f](y) = (1/√(2π))ᵐ ∫ exp(−i⟨x, y⟩) f(x) dV(x)`. -/
theorem section_3_fourier {m : ℕ} (f : CliffordSchwartz m) (y : EuclideanSpace ℝ (Fin m)) :
    unitaryFourier _ _ f y = ((2 * π) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) / 2) : ℝ) •
      ∫ x, Complex.exp (-(Complex.I * ⟪x, y⟫)) • f x :=
  unitaryFourier_apply f y

/-- **[BDeSS06, §3], p. 5**: in the plane `𝓕[f](y) = (1/√(2π)) ∫ e^{−ix₁y₁} dx₁
(1/√(2π)) ∫ e^{−ix₂y₂} f(x) dx₂`, the tensor product of one-dimensional transforms. -/
theorem section_3_fourier_iterated {f : E2 → ℂ₂} (hf : Integrable f) (y : E2) :
    unitaryFourierIntegral f y = (√(2 * π))⁻¹ • ∫ x₁ : ℝ, Complex.exp (-(Complex.I * (x₁ * y 0))) •
      ((√(2 * π))⁻¹ • ∫ x₂ : ℝ, Complex.exp (-(Complex.I * (x₂ * y 1))) • f !₂[x₁, x₂]) :=
  unitaryFourierIntegral_eq_iterated hf y

/-- **[BDeSS06, §3], p. 5**: `𝓕 = exp(−iπ/2 𝓗)` on `L²(ℝᵐ; ℂ_m)`. -/
theorem section_3_exp {m : ℕ} (hm : 0 < m) : fourierL2 m = oscillatorExp hm :=
  fourierL2_eq_oscillatorExp hm

/-- **[BDeSS06, §3], p. 5**: `√𝓕_{𝓗^+} √𝓕_{𝓗^−} = 𝓕`, `√𝓕_{𝓗^±} = exp(−iπ/4 (𝓗 ± Γ))`, whose
squares are `𝓕_{𝓗^±} = exp(−iπ/2 (𝓗 ± Γ))`. -/
theorem section_3_harmonic_average {m : ℕ} (hm : 0 < m) (σ : ℝ) :
    (cliffordSpectralExp hm (fun i => oscillatorEigen i + cliffordHermiteGammaEigenvalue m i.2 i.1)
        (π / 4)).comp
      (cliffordSpectralExp hm (fun i => oscillatorEigen i - cliffordHermiteGammaEigenvalue m i.2 i.1)
        (π / 4)) = fourierL2 m ∧
    (cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
        (π / 4)).comp
      (cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
        (π / 4)) =
      cliffordSpectralExp hm (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue m i.2 i.1)
        (π / 2) :=
  cliffordSpectralExp_sqrt hm σ

/-- **[BDeSS06, §3], p. 5**: `𝓕_{𝓗^±} = exp(∓iπ/2 Γ) 𝓕 = 𝓕 exp(∓iπ/2 Γ)`. -/
theorem section_3_operator (σ : ℝ) :
    planeCliffordFourierL2 σ = (cliffordSpectralExp two_pos
        (fun i => cliffordHermiteGammaEigenvalue 2 i.2 i.1) (σ * (π / 2))).comp (fourierL2 2) ∧
      planeCliffordFourierL2 σ = (fourierL2 2).comp (cliffordSpectralExp two_pos
        (fun i => cliffordHermiteGammaEigenvalue 2 i.2 i.1) (σ * (π / 2))) :=
  planeCliffordFourierL2_eq_gamma_comp σ

/-- **[BDeSS06, §3], p. 5**: the integral representation
`𝓕_{𝓗^±}[f](y) = (1/√(2π))² ∫ exp(∓iπ/2 Γ_y)[exp(−i⟨x, y⟩)] f(x) dV(x)`. -/
theorem section_3_integral {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (φ : CliffordSchwartz 2) :
    (∀ x y : E2, HasSum (fun k : ℕ => (((k.factorial : ℂ))⁻¹ *
        (-(Complex.I * ((σ * (π / 2) : ℝ) : ℂ))) ^ k) •
        (planeGamma^[k] (fun y => Complex.exp (-(Complex.I * ((1 : ℝ) * ⟪x, y⟫))) •
          cliffordC 2 1)) y) (cliffordC 2 (planeExp (σ * wedge12 y x)))) ∧
      ∃ ψ : CliffordSchwartz 2, (ψ : E2 → ℂ₂) = (fun y => (2 * π)⁻¹ • ∫ x,
          cliffordMulC (planeExp (σ * wedge12 y x)) (φ x)) ∧
        planeCliffordFourierL2 σ (φ.toLp 2) = ψ.toLp 2 :=
  planeCliffordFourierL2_integral_representation hσ φ

/-- **[BDeSS06, §3], p. 5**, the normalization: the paper's `exp(∓iπ/2 Γ) 𝓕` is `∓i` times
[BDeSS05b]'s `exp(∓iπ/2 (Γ − m/2)) 𝓕` at `m = 2`. -/
theorem section_3_normalization :
    planeCliffordFourierL2 1 = (-Complex.I) • cliffordFourierPlus two_pos ∧
      planeCliffordFourierL2 (-1) = Complex.I • cliffordFourierMinus two_pos :=
  planeCliffordFourierL2_eq_smul

/-! ### §4: the kernel of the two-dimensional Clifford–Fourier transform -/

/-- **[BDeSS06, Lemma 4.1 (i)], p. 5**: `P^+ + P^− = 1`, `(P^±)² = P^±`, `P^+P^− = P^−P^+ = 0`;
`P^±` are self-adjoint (p. 5). -/
theorem lemma_4_1_i :
    idemPlus + idemMinus = cliffordC 2 1 ∧
      cliffordCoordMul idemPlus idemPlus = idemPlus ∧
      cliffordCoordMul idemMinus idemMinus = idemMinus ∧
      cliffordCoordMul idemPlus idemMinus = 0 ∧ cliffordCoordMul idemMinus idemPlus = 0 ∧
      cliffordDagger 2 idemPlus = idemPlus ∧ cliffordDagger 2 idemMinus = idemMinus :=
  idem_relations

/-- **[BDeSS06, Lemma 4.1 (ii)], p. 5**: `P^+(ie₁₂) = P^+`, `P^+ i = P^+(−e₁₂) = (−e₁₂)P^+`,
`P^−(ie₁₂) = −P^−`, `P^− i = P^− e₁₂ = e₁₂ P^−`. -/
theorem lemma_4_1_ii :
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

/-- **[BDeSS06, Lemma 4.1 (iii)], p. 6**: `P^+(ie₁₂)ᵏ = P^+`, `P^+ e₁₂ᵏ = P^+(−i)ᵏ`,
`P^−(ie₁₂)ᵏ = (−1)ᵏP^−`, `P^− e₁₂ᵏ = P^− iᵏ`. -/
theorem lemma_4_1_iii (k : ℕ) :
    cliffordCoordMul idemPlus (Complex.I ^ k • cliffordC 2 (bivector12 ^ k)) = idemPlus ∧
      cliffordCoordMul idemPlus (cliffordC 2 (bivector12 ^ k)) = (-Complex.I) ^ k • idemPlus ∧
      cliffordCoordMul idemMinus (Complex.I ^ k • cliffordC 2 (bivector12 ^ k)) =
        (-1 : ℂ) ^ k • idemMinus ∧
      cliffordCoordMul idemMinus (cliffordC 2 (bivector12 ^ k)) = Complex.I ^ k • idemMinus :=
  idem_bivector12_pow k

/-- **[BDeSS06, §4.1], p. 6**: in the plane `Γ = −e₁₂ L₁₂`. -/
theorem section_4_1_gamma (φ : CliffordSchwartz 2) (y : E2) :
    (schwartzDiracWeyl 2).gamma φ y = -planeE (angularDerivPlane (φ : E2 → ℂ₂) y) :=
  schwartzDiracWeyl_two_gamma_apply φ y

/-- **[BDeSS06, (1)], p. 6**, termwise, and the step to (2):
`P^+ exp(iπ/2 e₁₂L₁₂) = P^+ exp(π/2 L₁₂)`, `P^− exp(iπ/2 e₁₂L₁₂) = P^− exp(−π/2 L₁₂)`. -/
theorem equation_1 {g : E2 → ℂ₂} (hg : ContDiff ℝ ∞ g) (k : ℕ) (y : E2) :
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

/-- **[BDeSS06, (2)], p. 6**: `exp(−itΓ)[g](y) = P^+ exp(t L₁₂)[g](y) + P^− exp(−t L₁₂)[g](y)`,
`= P^+ g(R_t y) + P^− g(R_{−t} y)` for an entire `g`. -/
theorem equation_2 {g : E2 → ℂ₂} (hg : ContDiff ℝ ∞ g) {G : ℂ × ℂ → ℂ₂}
    (hG : Differentiable ℂ G) (hgG : ∀ y : E2, g y = G ((y 0 : ℂ), (y 1 : ℂ))) (t : ℝ) (y : E2) :
    HasSum (fun k : ℕ => (((k.factorial : ℂ))⁻¹ * (-(Complex.I * t)) ^ k) • (planeGamma^[k] g) y)
      (cliffordCoordMul idemPlus (g (rotationPlane t y)) +
        cliffordCoordMul idemMinus (g (rotationPlane (-t) y))) :=
  hasSum_planeGamma_iterate hg hG hgG t y

/-- **[BDeSS06, Lemma 4.2], p. 6**: `R^± = exp(±π/2 L₁₂)`, `R^+[f](y₁, y₂) = f(−y₂, y₁)`,
`R^−[f](y₁, y₂) = f(y₂, −y₁)`, for `f` the restriction to `ℝ²` of an entire function on `ℂ²`. -/
theorem lemma_4_2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : E2 → F} (hf : ContDiff ℝ ∞ f) {G : ℂ × ℂ → F} (hG : Differentiable ℂ G)
    (hfG : ∀ y : E2, f y = G ((y 0 : ℂ), (y 1 : ℂ))) (y : E2) :
    HasSum (fun k : ℕ => ((π / 2) ^ k / k.factorial : ℝ) • (angularDerivPlane^[k] f) y)
        (f !₂[-y 1, y 0]) ∧
      HasSum (fun k : ℕ => ((-(π / 2)) ^ k / k.factorial : ℝ) • (angularDerivPlane^[k] f) y)
        (f !₂[y 1, -y 0]) :=
  hasSum_angularDerivPlane_iterate_pi_div_two hf hG hfG y

/-- **[BDeSS06, Lemma 4.2], p. 6**, the proof: in polar coordinates `L₁₂ = ∂_θ`,
`∂_θᵏ f(R_θ y) = (L₁₂ᵏ f)(R_θ y)`. -/
theorem lemma_4_2_polar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E2 → F}
    (hf : ContDiff ℝ ∞ f) (y : E2) (k : ℕ) :
    iteratedDeriv k (fun t => f (rotationPlane t y)) =
      fun θ => (angularDerivPlane^[k] f) (rotationPlane θ y) :=
  iteratedDeriv_comp_rotationPlane hf y k

/-- **Erratum to [BDeSS06, Lemma 4.2], p. 6**, as printed: `R^+[f](y₁, y₂) = f(−y₂, y₁)` for every
real-analytic `f` on `ℝ²` fails: for `f(y) = 1/(1 − 2(y₁ + iy₂)e^{−|y|²})` the series
`∑ₖ (π/2)ᵏ/k! L₁₂ᵏ f(2^{−1/2}, 0)` diverges, the Taylor series in `θ` having radius `< π/2`
(`lemma_4_2`). -/
theorem lemma_4_2_printed :
    ¬ ∀ f : E2 → ℂ, AnalyticOnNhd ℝ f Set.univ → ∀ y : E2,
      HasSum (fun k : ℕ => ((π / 2) ^ k / k.factorial : ℝ) • (angularDerivPlane^[k] f) y)
        (f !₂[-y 1, y 0]) :=
  not_forall_hasSum_angularDerivPlane_iterate_of_analytic

/-- **[BDeSS06, Remark 4.2], p. 6**: `R^+` is the anticlockwise rotation over a right angle,
`R_{π/2} y = (−y₂, y₁)`. -/
theorem remark_4_2_rotation (y : E2) : rotationPlane (π / 2) y = quarterTurn y :=
  rotationPlane_pi_div_two y

/-- **[BDeSS06, §4.1], p. 6**: `exp(−iπ/2 Γ_y)[e^{−i⟨x,y⟩}] = P^+ e^{−i(x₂y₁ − x₁y₂)} +
P^− e^{−i(x₁y₂ − x₂y₁)}`, `R_{±π/2} y = ±e₁₂ y`. -/
theorem section_4_1_kernel_rotated (y : E2) :
    rotationPlane (1 * (π / 2)) y = (1 : ℝ) • quarterTurn y ∧
      rotationPlane (-(1 * (π / 2))) y = -((1 : ℝ) • quarterTurn y) :=
  rotationPlane_sign_mul_pi_div_two (Or.inl rfl) y

/-- **[BDeSS06, Lemma 4.3], p. 7**: `P^+ e^{−i(x₂y₁ − x₁y₂)} = P^+ exp(y ∧ x)`,
`P^− e^{−i(x₁y₂ − x₂y₁)} = P^− exp(y ∧ x)`. -/
theorem lemma_4_3 (x y : E2) :
    cliffordCoordMul idemPlus (Complex.exp (-(Complex.I * (x 1 * y 0 - x 0 * y 1))) • cliffordC 2 1) =
        cliffordCoordMul idemPlus (cliffordC 2 (planeExp (wedge12 y x))) ∧
      cliffordCoordMul idemMinus (Complex.exp (-(Complex.I * (x 0 * y 1 - x 1 * y 0))) •
        cliffordC 2 1) = cliffordCoordMul idemMinus (cliffordC 2 (planeExp (wedge12 y x))) :=
  idem_cexp_eq_planeExp x y

/-- **[BDeSS06, §4.1], p. 7**: the kernel of `𝓕_{𝓗^+}`,
`exp(−iπ/2 Γ_y)[e^{−i⟨x,y⟩}] = P^+ exp(y ∧ x) + P^− exp(y ∧ x) = exp(y ∧ x)`. -/
theorem section_4_1_kernel (x y : E2) :
    HasSum (fun k : ℕ => (((k.factorial : ℂ))⁻¹ * (-(Complex.I * ((1 * (π / 2) : ℝ) : ℂ))) ^ k) •
        (planeGamma^[k] (fun y => Complex.exp (-(Complex.I * ((1 : ℝ) * ⟪x, y⟫))) •
          cliffordC 2 1)) y)
      (cliffordC 2 (planeExp (1 * 1 * wedge12 y x))) :=
  hasSum_planeGamma_planeWave (Or.inl rfl) x y

/-- **[BDeSS06, §4.1], p. 7**: `𝓕_{𝓗^+}[f](y) = (1/2π) ∫ exp(y ∧ x) f(x) dV(x)`. -/
theorem section_4_1_integral (φ : CliffordSchwartz 2) :
    ∃ ψ : CliffordSchwartz 2, (ψ : E2 → ℂ₂) = planeCliffordFourier 1 φ ∧
      planeCliffordFourierL2 1 (φ.toLp 2) = ψ.toLp 2 :=
  planeCliffordFourierL2_toLp_eq_integral (Or.inl rfl) φ

/-- **[BDeSS06, §4.2], p. 7**: the kernel of `𝓕_{𝓗^−}`,
`exp(iπ/2 Γ_y)[e^{−i⟨x,y⟩}] = exp(−(y ∧ x)) = exp(x ∧ y)`, and
`𝓕_{𝓗^−}[f](y) = (1/2π) ∫ exp(x ∧ y) f(x) dV(x)`. -/
theorem section_4_2_kernel (φ : CliffordSchwartz 2) :
    (∀ x y : E2, HasSum (fun k : ℕ => (((k.factorial : ℂ))⁻¹ *
        (-(Complex.I * ((-1 * (π / 2) : ℝ) : ℂ))) ^ k) •
        (planeGamma^[k] (fun y => Complex.exp (-(Complex.I * ((1 : ℝ) * ⟪x, y⟫))) •
          cliffordC 2 1)) y) (cliffordC 2 (planeExp (wedge12 x y)))) ∧
      ∃ ψ : CliffordSchwartz 2, (ψ : E2 → ℂ₂) = (fun y => (2 * π)⁻¹ • ∫ x,
          cliffordMulC (planeExp (wedge12 x y)) (φ x)) ∧
        planeCliffordFourierL2 (-1) (φ.toLp 2) = ψ.toLp 2 :=
  planeCliffordFourierL2_neg_one_integral φ

/-- **[BDeSS06, Remark 4.2 (1)], p. 7**: the kernels consist of a scalar and a bivector part,
`exp(t e₁₂) = cos t + e₁₂ sin t` as the exponential series. -/
theorem remark_4_2_kernel_parabivector (t : ℝ) :
    HasSum (fun k : ℕ => cliffordC 2 ((k.factorial : ℝ)⁻¹ • (t • bivector12) ^ k))
      (cliffordC 2 (Real.cos t • 1 + Real.sin t • bivector12)) :=
  hasSum_planeExp t

/-- **[BDeSS06, Remark 4.2 (2)], p. 7**: `exp(±(y ∧ x)) = cos(y₁x₂ − y₂x₁) ± e₁₂ sin(y₁x₂ − y₂x₁)`,
so `𝓕_{𝓗^±}[f] = 𝓕_cos[f] ± e₁₂ 𝓕_sin[f]`. -/
theorem remark_4_2_cos_sin {f : E2 → ℂ₂} (hf : Integrable f) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (y : E2) :
    planeCliffordFourier σ f y = planeFourierCos f y + σ • planeE (planeFourierSin f y) :=
  planeCliffordFourier_eq_cos_add_sin hf hσ y

/-- **[BDeSS06, Remark 4.2 (3)], p. 7**: the co-axial kernel, `x ∧ y = |x ∧ y| I` with `I² = −1`
and `exp(x ∧ y) = cos|x ∧ y| + I sin|x ∧ y|`, for `x ∧ y ≠ 0`. -/
theorem remark_4_2_coaxial {m : ℕ} (x y : Fin m → ℝ) (hr : 0 < wedgeBivectorNorm x y) :
    ((wedgeBivectorNorm x y)⁻¹ • wedgeBivector x y) * ((wedgeBivectorNorm x y)⁻¹ • wedgeBivector x y) =
        -1 ∧
      HasSum (fun k : ℕ => cliffordC m ((k.factorial : ℝ)⁻¹ • wedgeBivector x y ^ k))
        (cliffordC m (Real.cos (wedgeBivectorNorm x y) • 1 +
          Real.sin (wedgeBivectorNorm x y) • ((wedgeBivectorNorm x y)⁻¹ • wedgeBivector x y))) :=
  hasSum_exp_wedge x y hr

/-- **[BDeSS06, Remark 4.2 (3)], p. 7**: in the plane `y ∧ x = (y₁x₂ − y₂x₁) e₁₂`, so the co-axial
and the Clifford–Fourier kernels coincide. -/
theorem remark_4_2_coaxial_plane (y x : E2) :
    (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp y) *
        CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp x) -
      CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp x) *
        CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp y)) =
      wedge12 y x • bivector12 :=
  wedge_eq_wedge12_smul y x

/-! ### §5.1: the Clifford–Fourier transform in `L₁(ℝ²; ℂ₂)` -/

/-- **[BDeSS06, Theorem 5.1], p. 8**: for `f ∈ L₁(ℝ²; ℂ₂)`, `𝓕_{𝓗^±}[f] ∈ L_∞ ∩ C₀` and
`‖𝓕_{𝓗^±}[f]‖_∞ ≤ (4/π) ‖f‖₁`. -/
theorem theorem_5_1 {f : E2 → ℂ₂} (hf : Integrable f) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    MemLp (planeCliffordFourier σ f) ⊤ volume ∧ Continuous (planeCliffordFourier σ f) ∧
      Tendsto (planeCliffordFourier σ f) (cocompact E2) (𝓝 0) ∧
      ∀ y, ‖planeCliffordFourier σ f y‖ ≤ 4 / π * ∫ x, ‖f x‖ :=
  planeCliffordFourier_integrable hf hσ

/-- **[BDeSS06, Proposition 5.1 (i)], p. 8**, the shift theorem:
`𝓕_{𝓗^±}[τ_h f](y) = exp(±(y ∧ h)) 𝓕_{𝓗^±}[f](y)`. -/
theorem proposition_5_1_i (σ : ℝ) (f : E2 → ℂ₂) (h y : E2) :
    planeCliffordFourier σ (fun x => f (x - h)) y =
      cliffordMulC (planeExp (σ * wedge12 y h)) (planeCliffordFourier σ f y) :=
  planeCliffordFourier_comp_sub σ f h y

/-- **[BDeSS06, Proposition 5.1 (ii)], p. 8**, the frequency reversal:
`𝓕_{𝓗^±}[f](−y) = 𝓕_{𝓗^∓}[f](y)`. -/
theorem proposition_5_1_ii (σ : ℝ) (f : E2 → ℂ₂) (y : E2) :
    planeCliffordFourier σ f (-y) = planeCliffordFourier (-σ) f y :=
  planeCliffordFourier_neg σ f y

/-- **[BDeSS06, Proposition 5.1 (iii)], p. 8**, the Hermitian conjugation:
`(𝓕_{𝓗^±}[f])†(y) = (1/2π) ∫ f†(x) exp(±(x ∧ y)) dV(x)`. -/
theorem proposition_5_1_iii {f : E2 → ℂ₂} (hf : Integrable f) (σ : ℝ) (y : E2) :
    cliffordDagger 2 (planeCliffordFourier σ f y) =
      (2 * π)⁻¹ • ∫ x, cliffordMulRightC (planeExp (σ * wedge12 x y)) (cliffordDagger 2 (f x)) :=
  cliffordDagger_planeCliffordFourier hf σ y

/-- **[BDeSS06, Proposition 5.1 (iv)], p. 8**, the modulation theorem:
`𝓕_{𝓗^±}[exp(x ∧ h) f(x)](y) = τ_{±h} 𝓕_{𝓗^±}[f](y)`. -/
theorem proposition_5_1_iv {σ : ℝ} (hσ : σ * σ = 1) (f : E2 → ℂ₂) (h y : E2) :
    planeCliffordFourier σ (fun x => cliffordMulC (planeExp (wedge12 x h)) (f x)) y =
      planeCliffordFourier σ f (y - σ • h) :=
  planeCliffordFourier_modulation hσ f h y

/-- **[BDeSS06, Proposition 5.1 (v)], p. 8**, the transfer formula:
`∫ (𝓕_{𝓗^±}[f])†(y) g(y) dV(y) = ∫ f†(y) 𝓕_{𝓗^±}[g](y) dV(y)`. -/
theorem proposition_5_1_v {f g : E2 → ℂ₂} (hf : Integrable f) (hg : Integrable g) (σ : ℝ) :
    ∫ y, cliffordCoordMul (cliffordDagger 2 (planeCliffordFourier σ f y)) (g y) =
      ∫ y, cliffordCoordMul (cliffordDagger 2 (f y)) (planeCliffordFourier σ g y) :=
  integral_dagger_planeCliffordFourier_mul hf hg σ

/-- **[BDeSS06, Proposition 5.1 (vi)], p. 8**, the convolution theorem for a parabivector-valued
`f^p = f₀ + f₁₂e₁₂`: `𝓕_{𝓗^±}[f^p ∗ g](y) = 2π 𝓕_{𝓗^±}[f^p](y) 𝓕_{𝓗^±}[g](y)`. -/
theorem proposition_5_1_vi_parabivector {f₀ f₁₂ : E2 → ℂ} {g : E2 → ℂ₂}
    (hf : Integrable fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12)
    (hg : Integrable g) (σ : ℝ) (y : E2) :
    planeCliffordFourier σ
        (planeConvolution (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) g) y =
      (2 * π) • cliffordCoordMul
        (planeCliffordFourier σ (fun x => f₀ x • cliffordC 2 1 + f₁₂ x • cliffordC 2 bivector12) y)
        (planeCliffordFourier σ g y) :=
  planeCliffordFourier_convolution_parabivector hf hg σ y

/-- **[BDeSS06, Proposition 5.1 (vi)], p. 8**, the convolution theorem for a vector-valued
`f⃗ = f₁e₁ + f₂e₂`: `𝓕_{𝓗^±}[f⃗ ∗ g](y) = 2π 𝓕_{𝓗^±}[f⃗](y) 𝓕_{𝓗^∓}[g](y)`. -/
theorem proposition_5_1_vi_vector {f₁ f₂ : E2 → ℂ} {g : E2 → ℂ₂}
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

/-- **[BDeSS06, Proposition 5.1 (vi)], p. 8**: the Clifford convolution
`(f ∗ g)(x) = ∫ f(x − x') g(x') dV(x')`. -/
theorem proposition_5_1_vi_convolution (f g : E2 → ℂ₂) (x : E2) :
    planeConvolution f g x = ∫ x', cliffordCoordMul (f (x - x')) (g x') :=
  planeConvolution_eq f g x

/-- **[BDeSS06, Remark 5.1 (2)], p. 8**: `(𝓕_{𝓗^±}[f])†(y) = [f†]𝓕_{𝓗^∓}(y)`, the transform
acting from the right. -/
theorem remark_5_1_ii {f : E2 → ℂ₂} (hf : Integrable f) (σ : ℝ) (y : E2) :
    cliffordDagger 2 (planeCliffordFourier σ f y) =
      planeCliffordFourierRight (-σ) (fun x => cliffordDagger 2 (f x)) y :=
  cliffordDagger_planeCliffordFourier_eq_right hf σ y

/-- **[BDeSS06, Remark 5.1 (2)], p. 8**: since `ℂ₂` is not commutative, (iii) cannot be written as
`(𝓕_{𝓗^±}[f])† = 𝓕_{𝓗^∓}[f†]`. -/
theorem remark_5_1_ii_not {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ¬ ∀ f : E2 → ℂ₂, Integrable f → ∀ y : E2,
      cliffordDagger 2 (planeCliffordFourier σ f y) =
        planeCliffordFourier (-σ) (fun x => cliffordDagger 2 (f x)) y :=
  not_forall_cliffordDagger_planeCliffordFourier hσ

/-- **[BDeSS06, Remark 5.1 (3)], p. 9**: `exp(t e₁₂) f^p = f^p exp(t e₁₂)` for a parabivector. -/
theorem remark_5_1_iii_parabivector (t : ℝ) (a b : ℂ) :
    cliffordMulC (planeExp t) (a • cliffordC 2 1 + b • cliffordC 2 bivector12) =
      cliffordMulRightC (planeExp t) (a • cliffordC 2 1 + b • cliffordC 2 bivector12) :=
  cliffordMulC_planeExp_parabivector t a b

/-- **[BDeSS06, Remark 5.1 (3)], p. 9**: `exp(t e₁₂) f⃗ = f⃗ exp(−t e₁₂)` for a vector. -/
theorem remark_5_1_iii_vector (t : ℝ) (a b : ℂ) :
    cliffordMulC (planeExp t) (a • cliffordC 2 (euclideanCliffordGenerator 0) +
        b • cliffordC 2 (euclideanCliffordGenerator 1)) =
      cliffordMulRightC (planeExp (-t)) (a • cliffordC 2 (euclideanCliffordGenerator 0) +
        b • cliffordC 2 (euclideanCliffordGenerator 1)) :=
  cliffordMulC_planeExp_vector t a b

/-! ### §5.2: the Clifford–Fourier transform in `𝓢(ℝ²; ℂ₂)` -/

/-- **[BDeSS06, Theorem 5.2], p. 9**: `𝓕_{𝓗^±}[φ] ∈ 𝓢(ℝ²; ℂ₂)` for `φ ∈ 𝓢(ℝ²; ℂ₂)`. -/
theorem theorem_5_2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (φ : CliffordSchwartz 2) :
    ∃ ψ : CliffordSchwartz 2, (ψ : E2 → ℂ₂) = planeCliffordFourier σ φ :=
  exists_schwartz_planeCliffordFourier hσ φ

/-- **[BDeSS06, (3)], p. 9**: `p*_{ℓ,k}(𝓕_{𝓗^±}[φ]) ≤ C p_{ℓ+2,k}(φ)`, with
`p*_{ℓ,k}(φ) = sup_y sup_{|α| ≤ k} sup_{|β| ≤ ℓ} |y^α ∂^β φ(y)|` and
`p_{ℓ,k}(φ) = sup_x (1 + |x|²)^ℓ ∑_{|γ| ≤ k} |∂^γ φ(x)|`. -/
theorem equation_3 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (ℓ k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : CliffordSchwartz 2,
      seminormStar ℓ k (planeCliffordFourierSchwartz σ φ) ≤ C * seminormP (ℓ + 2) k φ :=
  seminormStar_planeCliffordFourierSchwartz_le hσ ℓ k

/-- **[BDeSS06, Theorem 5.2], p. 9**: `{p*_{ℓ,k}}` is a system of seminorms of `𝓢(ℝ²; ℂ₂)`. -/
theorem theorem_5_2_seminorms_star : WithSeminorms seminormStarSeminorm :=
  withSeminorms_seminormStar

/-- **[BDeSS06, Theorem 5.2], p. 9**: `{p_{ℓ,k}}` is an equivalent system of seminorms of
`𝓢(ℝ²; ℂ₂)`. -/
theorem theorem_5_2_seminorms_p : WithSeminorms seminormPSeminorm :=
  withSeminorms_seminormP

/-- **[BDeSS06, Corollary 5.1], p. 9**: `φⱼ → φ` in `𝓢` gives `𝓕_{𝓗^±}[φⱼ] → 𝓕_{𝓗^±}[φ]` in
`𝓢`. -/
theorem corollary_5_1 (σ : ℝ) {φ : ℕ → CliffordSchwartz 2} {φ₀ : CliffordSchwartz 2}
    (h : Tendsto φ atTop (𝓝 φ₀)) :
    Tendsto (fun j => planeCliffordFourierSchwartz σ (φ j)) atTop
      (𝓝 (planeCliffordFourierSchwartz σ φ₀)) :=
  tendsto_planeCliffordFourierSchwartz σ h

/-- **[BDeSS06, Remark 5.1], p. 9**: `𝓕_{𝓗^±}` is a continuous operator on `𝓢(ℝ²; ℂ₂)`. -/
theorem remark_5_1_continuous (σ : ℝ) : Continuous (planeCliffordFourierSchwartz σ) :=
  (planeCliffordFourierSchwartz σ).continuous

/-- **[BDeSS06, Proposition 5.2], p. 9**: `(𝓕_{𝓗^±})^{−1} = exp(iπ/2 (𝓗 ± Γ)) = 𝓕_{𝓗^±}`, with
the kernel `exp(±iπ/2 Γ_y)[e^{i⟨x,y⟩}] = exp(±(y ∧ x))`. -/
theorem proposition_5_2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    cliffordSpectralExp two_pos
        (fun i => oscillatorEigen i + σ * cliffordHermiteGammaEigenvalue 2 i.2 i.1) (-(π / 2)) =
      planeCliffordFourierL2 σ ∧
    (∀ x y : E2, HasSum (fun k : ℕ => (((k.factorial : ℂ))⁻¹ *
        (-(Complex.I * ((-σ * (π / 2) : ℝ) : ℂ))) ^ k) •
        (planeGamma^[k] (fun y => Complex.exp (-(Complex.I * ((-1 : ℝ) * ⟪x, y⟫))) •
          cliffordC 2 1)) y) (cliffordC 2 (planeExp (σ * wedge12 y x)))) :=
  planeCliffordFourierL2_inverse hσ

/-- **[BDeSS06, Proposition 5.3], p. 9**: `𝓕_{𝓗^±}[𝓕_{𝓗^±}[φ]] = φ`, i.e. `(𝓕_{𝓗^±})² = I`
on `𝓢(ℝ²; ℂ₂)`. -/
theorem proposition_5_3 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (φ : CliffordSchwartz 2) :
    planeCliffordFourierSchwartz σ (planeCliffordFourierSchwartz σ φ) = φ :=
  planeCliffordFourierSchwartz_involutive hσ φ

/-- **[BDeSS06, Theorem 5.3], p. 9**: `𝓕_{𝓗^±}` is a homeomorphism of the right `ℂ₂`-module
`𝓢(ℝ²; ℂ₂)`. -/
theorem theorem_5_3 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ e : CliffordSchwartz 2 ≃L[ℂ] CliffordSchwartz 2,
      (∀ φ, (e φ : E2 → ℂ₂) = planeCliffordFourier σ φ) ∧ e.symm = e ∧
      ∀ (lam : ℂ₂) (φ : CliffordSchwartz 2),
        e (schwartzRightMulOp lam φ) = schwartzRightMulOp lam (e φ) :=
  exists_planeCliffordFourierSchwartzEquiv hσ

/-! ### §5.3: the Clifford–Fourier transform in `L₂(ℝ²; ℂ₂)` -/

/-- **[BDeSS06, Lemma 5.1], p. 10**: `(φ, ψ)₂ = (𝓕_{𝓗^±}[φ], 𝓕_{𝓗^±}[ψ])₂`,
`(f, g)₂ = ∫ f† g dV`. -/
theorem lemma_5_1 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (φ ψ : CliffordSchwartz 2) :
    ∫ y, cliffordCoordMul (cliffordDagger 2 (φ y)) (ψ y) =
      ∫ y, cliffordCoordMul (cliffordDagger 2 (planeCliffordFourier σ φ y))
        (planeCliffordFourier σ ψ y) :=
  integral_dagger_mul_planeCliffordFourier hσ φ ψ

/-- **[BDeSS06, §5.3], p. 10**: `‖f‖₂² = [(f, f)₂]₀ = ∫ |f|² dV`. -/
theorem section_5_3_norm (φ : CliffordSchwartz 2) :
    ((‖φ.toLp 2 (volume : Measure E2)‖ ^ 2 : ℝ) : ℂ) =
        (∫ y, cliffordCoordMul (cliffordDagger 2 (φ y)) (φ y)) ∅ ∧
      ‖φ.toLp 2 (volume : Measure E2)‖ ^ 2 = ∫ y, ‖φ y‖ ^ 2 :=
  norm_toLp_sq_eq φ

/-- **[BDeSS06, Lemma 5.2], p. 10**: `‖φ‖₂ = ‖𝓕_{𝓗^±}[φ]‖₂`. -/
theorem lemma_5_2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (φ : CliffordSchwartz 2) :
    ∫ y, ‖φ y‖ ^ 2 = ∫ y, ‖planeCliffordFourier σ φ y‖ ^ 2 :=
  integral_norm_sq_planeCliffordFourier hσ φ

/-- **[BDeSS06, §5.3], p. 10**: `𝓕_{𝓗^±}` extends uniquely to `L₂(ℝ²; ℂ₂)`. -/
theorem section_5_3_extension_unique (σ : ℝ)
    {T : ComplexCliffordL2 2 →L[ℂ] ComplexCliffordL2 2}
    (hT : ∀ φ : CliffordSchwartz 2, T (φ.toLp 2) = (planeCliffordFourierSchwartz σ φ).toLp 2) :
    T = planeCliffordFourierL2 σ :=
  eq_planeCliffordFourierL2 σ hT

/-- **[BDeSS06, §5.3], p. 10**: `𝔽_{𝓗^±}[f]` is the `L₂`-limit of `𝓕_{𝓗^±}[φⱼ]` for every
sequence `φⱼ → f` in `L₂`. -/
theorem section_5_3_extension_limit (σ : ℝ) {φ : ℕ → CliffordSchwartz 2}
    {f : ComplexCliffordL2 2} (h : Tendsto (fun j => (φ j).toLp 2) atTop (𝓝 f)) :
    Tendsto (fun j => (planeCliffordFourierSchwartz σ (φ j)).toLp 2) atTop
      (𝓝 (planeCliffordFourierL2 σ f)) :=
  tendsto_planeCliffordFourierL2 σ h

/-- **[BDeSS06, Proposition 5.4 (i)], p. 10**: `𝔽_{𝓗^±}[fλ + gμ] = 𝔽_{𝓗^±}[f]λ + 𝔽_{𝓗^±}[g]μ`. -/
theorem proposition_5_4_i (σ : ℝ) (lam mu : ℂ₂) (f g : ComplexCliffordL2 2) :
    planeCliffordFourierL2 σ (rightMulL2 lam f + rightMulL2 mu g) =
      rightMulL2 lam (planeCliffordFourierL2 σ f) + rightMulL2 mu (planeCliffordFourierL2 σ g) :=
  planeCliffordFourierL2_rightMul σ lam mu f g

/-- **[BDeSS06, Proposition 5.4 (ii)], p. 10**: the restriction of `𝔽_{𝓗^±}` to `𝓢` is
`𝓕_{𝓗^±}`. -/
theorem proposition_5_4_ii (σ : ℝ) (φ : CliffordSchwartz 2) :
    planeCliffordFourierL2 σ (φ.toLp 2) = (planeCliffordFourierSchwartz σ φ).toLp 2 :=
  planeCliffordFourierL2_toLp σ φ

/-- **[BDeSS06, Proposition 5.4 (iii)], p. 10**: `𝔽_{𝓗^±}` is bounded, `‖𝔽_{𝓗^±}[f]‖₂ = ‖f‖₂`. -/
theorem proposition_5_4_iii {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u : ComplexCliffordL2 2) :
    ‖planeCliffordFourierL2 σ u‖ = ‖u‖ :=
  norm_planeCliffordFourierL2 hσ u

/-- **[BDeSS06, Proposition 5.4 (iv)], p. 10**: `(𝔽_{𝓗^±})² = I`. -/
theorem proposition_5_4_iv {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (planeCliffordFourierL2 σ).comp (planeCliffordFourierL2 σ) = ContinuousLinearMap.id ℂ _ :=
  planeCliffordFourierL2_comp_self hσ

/-- **[BDeSS06, Proposition 5.4 (v)], p. 10**: `(𝔽_{𝓗^±})^* = 𝔽_{𝓗^±}`. -/
theorem proposition_5_4_v {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ContinuousLinearMap.adjoint (planeCliffordFourierL2 σ) = planeCliffordFourierL2 σ :=
  adjoint_planeCliffordFourierL2 hσ

/-- **[BDeSS06, Theorem 5.4], p. 10**: `𝔽_{𝓗^±}` is a unitary operator on `L₂(ℝ²; ℂ₂)`. -/
theorem theorem_5_4 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    planeCliffordFourierL2 σ ∈ unitary (ComplexCliffordL2 2 →L[ℂ] ComplexCliffordL2 2) :=
  planeCliffordFourierL2_mem_unitary hσ

/-! ### §5.4: the classical Fourier transform and the transform of Ebling and Scheuermann -/

/-- **[BDeSS06, §5.4], p. 10**: `(1/2π) ∫ exp(−i(y₁x₂ − y₂x₁)) f(x) dV(x) = 𝓕[f](e₁₂y)` and
`(1/2π) ∫ exp(−i(y₂x₁ − y₁x₂)) f(x) dV(x) = 𝓕[f](−e₁₂y)`. -/
theorem section_5_4_rotated (f : E2 → ℂ₂) (y : E2) :
    unitaryFourierIntegral f (quarterTurn y) =
        (2 * π)⁻¹ • ∫ x, Complex.exp (-(Complex.I * (y 0 * x 1 - y 1 * x 0))) • f x ∧
      unitaryFourierIntegral f (-quarterTurn y) =
        (2 * π)⁻¹ • ∫ x, Complex.exp (-(Complex.I * (y 1 * x 0 - y 0 * x 1))) • f x :=
  unitaryFourierIntegral_quarterTurn f y

/-- **[BDeSS06, (4)–(5)], p. 10**: `𝓕_{𝓗^+}[f](y) = P^+ 𝓕[f](e₁₂y) + P^− 𝓕[f](−e₁₂y)` and
`𝓕_{𝓗^−}[f](y) = P^+ 𝓕[f](−e₁₂y) + P^− 𝓕[f](e₁₂y)`. -/
theorem equation_4_5 {f : E2 → ℂ₂} (hf : Integrable f) (y : E2) :
    planeCliffordFourier 1 f y =
        cliffordCoordMul idemPlus (unitaryFourierIntegral f (quarterTurn y)) +
          cliffordCoordMul idemMinus (unitaryFourierIntegral f (-quarterTurn y)) ∧
      planeCliffordFourier (-1) f y =
        cliffordCoordMul idemPlus (unitaryFourierIntegral f (-quarterTurn y)) +
          cliffordCoordMul idemMinus (unitaryFourierIntegral f (quarterTurn y)) :=
  planeCliffordFourier_eq_fourier_pm hf y

/-- **[BDeSS06, Remark 5.3 (1)], p. 11**: `y ↦ e₁₂y` is the anticlockwise rotation over a right
angle. -/
theorem remark_5_3_i (y : E2) :
    bivector12 * CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp y) =
      CliffordAlgebra.ι (euclideanQuadraticForm 2) (WithLp.ofLp (quarterTurn y)) :=
  bivector12_mul_ι y

/-- **[BDeSS06, Remark 5.3 (2)], p. 11**: for a radial `f`, `𝓕_{𝓗^±}[f] = 𝓕[f]`. -/
theorem remark_5_3_ii {f : E2 → ℂ₂} (hf : Integrable f) (hr : IsRadial f) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (y : E2) :
    planeCliffordFourier σ f y = unitaryFourierIntegral f y :=
  planeCliffordFourier_of_isRadial hf hr hσ y

/-- **[BDeSS06, §5.4], p. 11**: the transform of Ebling and Scheuermann,
`𝓕^e[f](y) = ∫ exp(−e₁₂(x₁y₁ + x₂y₂)) f(x) dV(x) = 2π 𝓕_{𝓗^±}[f](±e₁₂y)`. -/
theorem section_5_4_ebling {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f : E2 → ℂ₂) (y : E2) :
    eblingScheuermannFourier f y = (2 * π) • planeCliffordFourier σ f (σ • quarterTurn y) :=
  eblingScheuermannFourier_eq hσ f y

/-! ### §5.5: the box function -/

/-- **[BDeSS06, §5.5], p. 11**: the classical Fourier transform of the box function,
`𝓕[f](y) = −(1/2π)(1/y₁y₂)(e^{−iby₁} − e^{−iay₁})(e^{−idy₂} − e^{−icy₂})`. -/
theorem section_5_5_fourier {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {y : E2}
    (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    unitaryFourierIntegral (planeBox a b c d) y =
      -(((2 * π)⁻¹ * (y 0 * y 1)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * (b * y 0))) - Complex.exp (-(Complex.I * (a * y 0)))) *
        (Complex.exp (-(Complex.I * (d * y 1))) - Complex.exp (-(Complex.I * (c * y 1)))) :=
  unitaryFourierIntegral_planeBox hab hcd hy0 hy1

/-- **[BDeSS06, (6)], p. 11**: `𝓕_{𝓗^+}` of the box function, by (4). -/
theorem equation_6 {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (A : ℂ₂) {y : E2}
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

/-- **[BDeSS06, §5.5], p. 11**: `P^+ exp(iby₂) = P^+ exp(−e₁₂by₂)`. -/
theorem section_5_5_idem (β : ℝ) (v : ℂ₂) :
    cliffordCoordMul idemPlus (Complex.exp (Complex.I * β) • v) =
      cliffordCoordMul idemPlus (cliffordMulC (planeExp (-β)) v) :=
  idemPlus_cexp_I β v

/-- **[BDeSS06, §5.5], p. 11**: the Clifford–Fourier transform pair of the box function,
`𝓕_{𝓗^±}[f](y) = (A/2π)(1/y₁y₂)(exp(∓e₁₂by₂) − exp(∓e₁₂ay₂))(exp(±e₁₂dy₁) − exp(±e₁₂cy₁))`. -/
theorem section_5_5_box {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (A : ℂ₂) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {y : E2} (hy0 : y 0 ≠ 0) (hy1 : y 1 ≠ 0) :
    planeCliffordFourier σ (fun x => planeBox a b c d x • A) y =
      (((2 * π)⁻¹ * (y 0 * y 1)⁻¹ : ℝ) : ℂ) •
        cliffordMulC ((planeExp (-(σ * b * y 1)) - planeExp (-(σ * a * y 1))) *
          (planeExp (σ * d * y 0) - planeExp (σ * c * y 0))) A :=
  planeCliffordFourier_planeBox hab hcd A hσ hy0 hy1

/-! ### §6: the analysis of vector field signals -/

/-- **[BDeSS06, §6], p. 12**: the spectrum of a real vector field signal `f = f₀ + e₁f₁ + e₂f₂`,
`𝓕_{𝓗^±}[f] = F₀ + e₁F₁ + e₂F₂ + e₁₂F₁₂`, `F₀ = 𝓕_cos[f₀]`, `F₁ = 𝓕_cos[f₁] ∓ 𝓕_sin[f₂]`,
`F₂ = 𝓕_cos[f₂] ± 𝓕_sin[f₁]`, `F₁₂ = ±𝓕_sin[f₀]`. -/
theorem section_6 {f₀ f₁ f₂ : E2 → ℝ} (h₀ : Integrable f₀) (h₁ : Integrable f₁)
    (h₂ : Integrable f₂) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : E2) :
    planeCliffordFourier σ (fun x => (f₀ x : ℂ) • cliffordC 2 1 +
        (f₁ x : ℂ) • cliffordC 2 (euclideanCliffordGenerator 0) +
        (f₂ x : ℂ) • cliffordC 2 (euclideanCliffordGenerator 1)) y =
      (planeFourierCos (fun x => (f₀ x : ℂ)) y : ℂ) • cliffordC 2 1 +
        (planeFourierCos (fun x => (f₁ x : ℂ)) y - σ • planeFourierSin (fun x => (f₂ x : ℂ)) y) •
          cliffordC 2 (euclideanCliffordGenerator 0) +
        (planeFourierCos (fun x => (f₂ x : ℂ)) y + σ • planeFourierSin (fun x => (f₁ x : ℂ)) y) •
          cliffordC 2 (euclideanCliffordGenerator 1) +
        (σ • planeFourierSin (fun x => (f₀ x : ℂ)) y) • cliffordC 2 bivector12 :=
  planeCliffordFourier_vectorField h₀ h₁ h₂ hσ y

/-! ### §7: two-dimensional Clifford–Gabor filters -/

/-- **[BDeSS06, Proposition 7.1], p. 12**: the transfer function of the Clifford–Gabor filter,
`H^±(y; y₀, σ) = 𝓕_{𝓗^±}[h^±(x; y₀, σ)](y) = (1/2π) exp(−σ²/2 |y − y₀|²)`. -/
theorem proposition_7_1 {τ : ℝ} (hτ : τ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (y₀ y : E2) :
    planeCliffordFourier s (cliffordGaborFilter s y₀ τ) y =
      (((2 * π)⁻¹ * Real.exp (-(τ ^ 2 / 2 * ‖y - y₀‖ ^ 2)) : ℝ) : ℂ) • cliffordC 2 1 :=
  planeCliffordFourier_cliffordGaborFilter hτ hs y₀ y

/-- **[BDeSS06, Proposition 7.1], p. 12**, the proof: `𝓕[g(x; σ)](y) = (1/2π) exp(−σ²|y|²/2)`. -/
theorem proposition_7_1_gauss {τ : ℝ} (hτ : τ ≠ 0) (y : E2) :
    unitaryFourierIntegral (fun x : E2 => (((2 * π * τ ^ 2)⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * τ ^ 2)) :
        ℝ) : ℂ)) y = (((2 * π)⁻¹ * Real.exp (-(τ ^ 2 / 2 * ‖y‖ ^ 2)) : ℝ) : ℂ) :=
  unitaryFourierIntegral_gaussianDensity hτ y

/-- **[BDeSS06, Remark 7.1], p. 12**: `𝓕_{𝓗^±}[h^∓(x; y₀, σ)](y) = (1/2π) exp(−σ²/2 |y + y₀|²)`. -/
theorem remark_7_1 {τ : ℝ} (hτ : τ ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1) (y₀ y : E2) :
    planeCliffordFourier s (cliffordGaborFilter (-s) y₀ τ) y =
      (((2 * π)⁻¹ * Real.exp (-(τ ^ 2 / 2 * ‖y + y₀‖ ^ 2)) : ℝ) : ℂ) • cliffordC 2 1 :=
  planeCliffordFourier_cliffordGaborFilter_neg hτ hs y₀ y

end CliffordAnalysis.BDeSS06
