/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CylindricalFourierSphere
public import CliffordAnalysis.Transform.PlaneCliffordFourierSeminorm
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic
public import ClassicalAnalysis.SpecialFunctions.WatsonSummation

/-!
# [BDeSS10b]: The cylindrical Fourier transform

F. Brackx, N. De Schepper and F. Sommen, "The cylindrical Fourier transform," in
E. Bayro-Corrochano and G. Scheuermann (eds.), *Geometric Algebra Computing in Engineering and
Computer Science*, Springer, London, 2010, pp. 107–119, doi:10.1007/978-1-84996-108-0_6
(Zbl 1211.65177); read in the authors' preprint (PDF, 12 pp., numbered 1–12), whose page numbers the
docstrings give (the printed pages are 107–119).  §1, pp. 1–2: introduction (no results).  §2,
pp. 2–4: the Clifford analysis toolkit, the basis (1), Theorem 1 (the Funk–Hecke theorem in space)
and Corollary 1.  §3, pp. 4–5: the Clifford–Fourier transform of [BDeSS05b] and [BDeSS06].  §4:
4.1 (pp. 5–6) Definition 1, Proposition 1 and its proof, the cylinders (Figures 1–2); 4.2 (pp. 6–7)
Theorem 2 and its proof, Proposition 2; 4.3 (pp. 7–10) the spectrum of `φ_{0,k,j}` and `φ_{1,k,j}`:
(2), the Funk–Hecke displays, (3), the orthogonality, [GR, 7.311.3], Watson's theorem, (4), the
series of p. 9, the recurrence, `P_{k+1,m} − tP_{k,m}`, the display of p. 10 and the four closed
forms.  §5, pp. 10–12: distributions on the unit sphere, the geodesic triangle (Figures 3–6).
References p. 12.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The setting: `ℝᵐ` is `EuclideanSpace ℝ (Fin m)`, `ℂ_m` the coordinate
space `CliffordCoordVec m` of `ℂ ⊗ ℝ_{0,m}`, the vector `x` is `euclideanVec x`, the bivector
`x ∧ ξ` is `euclideanWedge x ξ`, `|x ∧ ξ|` is `wedgeNorm x ξ`.  The kernel `e^{x ∧ ξ}` is
`cylKernelR x ξ` (`Transform/CylindricalFourierKernel.lean`), the transform `𝓕_cyl` is
`cylFourier m` (`Transform/CylindricalFourier.lean`), `(2π)^{−m/2}` is `fourierBesselConst m`.
A left solid inner spherical monogenic `P_k` is `P ∈ homogeneousMonogenicSubmodule m k`, evaluated
as `cliffordC m (cliffordPolynomialRealize m P x)`; `e^{−|x|²/2}P_k(x)` and `e^{−|x|²/2} x P_k(x)`
are
`gaussMonogenic P`, `gaussVecMonogenic P`; `P_{k,m}` is `legendreSpace m k`, `A_{m−1}` is
`cylSphereArea m`, `C_k^λ` is `gegenbauerPolynomial λ k`, `₁F₁` is `kummerM`, the terminating `₃F₂`
is `terminating3F2`; `sinc` is mathlib's `Real.sinc`.

Where the formal statement departs from the paper:

* the page numbers are the preprint's;
* `L₁(ℝᵐ)` is `Integrable`, `L_∞ ∩ C₀(ℝᵐ)` is `MemLp · ⊤`, continuity and the limit `0` at infinity;
  Theorem 2 needs `m ≥ 2`, the paper's standing `m > 1` (for `m = 1` the kernel is `1`);
* Proposition 2 is stated for Schwartz functions `f` (the rules need `∂f` and `xf` integrable and
  `f` differentiable; the paper's `g` plays no role); `∂_ξ[𝓕_cyl[f](−ξ)]` is the Dirac operator of
  the smooth functions applied to the reflected transform;
* Definition 1 has the kernel `e^{x ∧ ξ}`; in dimension two this is the kernel `exp(−(ξ ∧ x))` of
  [BDeSS06]'s `𝓕_{𝓗^−}` (`definition_1_two`);
* Theorem 1 takes `S_k = p|_{S^{m−1}}`, `p` a homogeneous harmonic polynomial, written
  `p(x)/|x|ᵏ` at `x/|x|`; the integrability of `r^{m−1}g(r)` is not needed by the proof;
* in the first displays of §4.3 A) and B) (pp. 8–9) the factor `cos(rρ√(1 − t²))` (resp. `sinc`)
  is printed in a `t`-integral outside the `r`-integral, `r` remaining free; they are read with the
  `t`-integral inside the `r`-integral;
* (3), the series of p. 9, `P_{k,m} = k!(m − 3)!/(k + m − 3)! C_k^{(m−2)/2}` and the display of
  p. 10
  are stated for `m ≥ 3`, where `(m − 3)!` and `C_k^{(m−2)/2}` are those of the paper (for `m = 2`,
  `P_{k,2}` is Chebyshev's `T_k`); the four closed forms hold for every `m ≥ 2`; the sum of p. 9
  over
  `ℓ ≥ k/2` is written over `ℓ = k/2 + n`;
* [GR, 7.311.3] and (4) are stated for `α > −1`, `λ > 0`, and (4) for `α − λ + 3/2 > 0`, where the
  Gamma functions of its numerator are finite; at the poles of its denominator Lean reads `1/Γ` as
  `0`, which is the value of the integral (`k` odd, and `2ℓ < k` in §4.3);
* Watson's theorem, printed without hypotheses, is stated for real `a, b, c > 0` with the
  convergence condition `2c − a − b > −1` (`section_4_3_watson_general`), and in the terminating
  form `a = −k` the paper applies (`section_4_3_watson`);
* the Gegenbauer recurrence is stated at `k + 1`, the formula for `P_{k+1,m} − tP_{k,m}` for
  `k ≥ 1`;
* §2: the basis (1) is the Hilbert sum of the spans of the `φ_{s,P}`, `P ∈ M⁺_ℓ(k)`, and
  `dim M⁺_ℓ(k)` the real dimension `2ᵐ C(m + k − 2, k)`, as in [BDeSS05b];
* §5: `δ(r − 1)` is read as the limit of the shells `ε⁻¹ 1_{1<r<1+ε} r^{1−m}`; the Funk–Hecke
  argument on spherical monogenics is stated for one spherical monogenic; the remarks that the data
  should be determined by a codimension-one restriction and on inversion formulae are announced as
  expectations and future research, and the Figures 1–6 are plots, not statements.

Each declaration's docstring gives the page.  No printed formula of the paper was found wrong: the
closed forms of §4.3, (3), (4), Watson's theorem and the displays of pp. 9–10 were checked
numerically and are proved as printed.  This file is [BDeSS10b]'s reference key: `references.md`
points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis.BDeSS10b

/-! ### §2: the Clifford analysis toolkit -/

/-- **[BDeSS10b, §2], p. 2**: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem section_2_generators {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    euclideanCliffordGenerator i * euclideanCliffordGenerator j +
      euclideanCliffordGenerator j * euclideanCliffordGenerator i = 0 :=
  euclideanCliffordGenerator_anticommute hij

/-- **[BDeSS10b, §2], p. 2**: `eⱼ² = −1`. -/
theorem section_2_generator_sq {m : ℕ} (i : Fin m) :
    euclideanCliffordGenerator i * euclideanCliffordGenerator i = -1 :=
  euclideanCliffordGenerator_sq i

/-- **[BDeSS10b, §2], p. 2**: the conjugation `ēⱼ = −eⱼ`. -/
theorem section_2_conj {m : ℕ} (i : Fin m) :
    cliffordConj (euclideanCliffordGenerator i) = -euclideanCliffordGenerator i :=
  cliffordConj_generator i

/-- **[BDeSS10b, §2], p. 2**: the Hermitian inner product `(λ, μ) = [λ†μ]₀`. -/
theorem section_2_inner {m : ℕ} (x y : CliffordCoordVec m) :
    inner ℂ x y = cliffordCoordMul (cliffordDagger m x) y ∅ :=
  inner_eq_cliffordDagger_mul x y

/-- **[BDeSS10b, §2], p. 2**: `|λ|² = [λ†λ]₀ = ∑_A |λ_A|²`. -/
theorem section_2_norm {m : ℕ} (x : CliffordCoordVec m) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = cliffordCoordMul (cliffordDagger m x) x ∅ ∧ ‖x‖ ^ 2 = ∑ A, ‖x A‖ ^ 2 :=
  norm_sq_eq_cliffordDagger_mul_self_eq_sum x

/-- **[BDeSS10b, §2], p. 2**: `x y = x · y + x ∧ y`, `x · y = −⟨x, y⟩`. -/
theorem section_2_product {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y =
      (-dotProduct x y) • (1 : EuclideanCliffordAlgebra m) +
        (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
          CliffordAlgebra.ι (euclideanQuadraticForm m) y *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  ι_mul_ι_eq_dot_add_wedge x y

/-- **[BDeSS10b, §2], p. 2**: `x ∧ y = ∑_{i<j} eᵢeⱼ(xᵢyⱼ − xⱼyᵢ)`. -/
theorem section_2_wedge {m : ℕ} (x y : Fin m → ℝ) :
    ∑ i, ∑ j, (if i < j then (x i * y j - x j * y i) else 0) •
        euclideanCliffordMonomial m {i, j} =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
        CliffordAlgebra.ι (euclideanQuadraticForm m) y *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  sum_sum_ite_smul_monomial_eq_wedgeBivector x y

/-- **[BDeSS10b, §2], p. 3**: `x² = −|x|²`. -/
theorem section_2_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDeSS10b, §2], p. 3**: `Δ_m = −∂²`. -/
theorem section_2_laplace {m : ℕ} :
    (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac = -(schwartzDiracWeyl m).laplacian :=
  (schwartzDiracWeyl m).dirac_mul_dirac

/-- **[BDeSS10b, §2], p. 3**: `dim M⁺_ℓ(k) = (m + k − 2)!/((m − 2)! k!)`, as the real dimension
`2ᵐ C(m + k − 2, k)`. -/
theorem section_2_dim {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial m k) = 2 ^ m * (m + k - 2).choose k :=
  finrank_homogeneousMonogenic_closedForm hm k

/-- **[BDeSS10b, (1)], p. 3**: the `φ_{s,k,j}` form a basis of `L²(ℝᵐ)`: `L²(ℝᵐ; ℂ_m)` is the
Hilbert sum of the spans of the `φ_{s,P}`, `P ∈ M⁺_ℓ(k)`. -/
theorem equation_1 {m : ℕ} (hm : 0 < m) :
    IsHilbertSum ℂ (fun i => cliffordHermitePiece m i)
      fun i => (cliffordHermitePiece m i).subtypeₗᵢ :=
  cliffordHermitePiece_isHilbertSum hm

/-- **[BDeSS10b, §2], p. 3**: `H_{2s,k}` contains only even powers of `x`, `H_{2s+1,k}` only odd
ones. -/
theorem section_2_hermite_parity {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (p : ℕ) :
    cliffordHermite (2 * p) P = hermiteEvenSum m k p P ∧
      cliffordHermite (2 * p + 1) P = hermiteOddSum m k p P :=
  cliffordHermite_eq_hermiteSum hP hPm p

/-- **[BDeSS10b, §2], p. 3**: `H_{s,k}(x)` is a polynomial of degree `s` in `x` with real
coefficients depending on `k`. -/
theorem section_2_hermite {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    cliffordHermite s P =
      Polynomial.aeval (polynomialPositionLinearMap (n := m)) (hermiteRadial (m + 2 * k) s) P :=
  cliffordHermite_eq_aeval_hermiteRadial hP hPm s

/-- **[BDeSS10b, Theorem 1], p. 3**, the Funk–Hecke theorem in space:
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

/-- **[BDeSS10b, Corollary 1], p. 4**: the integral of Theorem 1 vanishes for `f` odd and `k`
even, or `f` even and `k` odd. -/
theorem corollary_1 {m : ℕ} (hm : 2 ≤ m) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun r => r ^ (m - 1) * g r) (Ioi 0)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) {k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule m k) {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1)
    (hpar : ((∀ t, f (-t) = -f t) ∧ Even k) ∨ ((∀ t, f (-t) = f t) ∧ Odd k)) :
    ∫ x : EuclideanSpace ℝ (Fin m), g ‖x‖ * f (⟪x, η⟫ / ‖x‖) *
        (MvPolynomial.eval (WithLp.ofLp x) p / ‖x‖ ^ k) = 0 :=
  integral_funkHecke_space_eq_zero hm hg hf hp hη hpar

/-- **[BDeSS10b, Theorem 1], p. 4**: `A_{m−1} = 2π^{(m−1)/2}/Γ((m − 1)/2)` is the area of
`S^{m−2}`. -/
theorem theorem_1_area (m : ℕ) :
    (sphereMeasure (m - 1)).real univ = 2 * √π ^ (m - 1) / Gamma (((m - 1 : ℕ) : ℝ) / 2) :=
  sphereMeasure_real_univ_eq_two_mul

/-! ### §3: the Clifford–Fourier transform -/

/-- **[BDeSS10b, §3], p. 4**: `𝓕[f](ξ) = (2π)^{−m/2} ∫ exp(−i⟨x, ξ⟩) f(x) dV(x)`. -/
theorem section_3_fourier {m : ℕ} (hm : 0 < m) (f : CliffordSchwartz m)
    (y : EuclideanSpace ℝ (Fin m)) :
    unitaryFourier _ _ f y = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) •
      ∫ x, Complex.exp (-(Complex.I * ⟪x, y⟫)) • f x :=
  (cliffordFourierPlus_toLp hm f).2 y

/-- **[BDeSS10b, §3], p. 4**: `𝓕 = exp(−iπ/2 𝓗)`. -/
theorem section_3_exp {m : ℕ} (hm : 0 < m) : fourierL2 m = oscillatorExp hm :=
  fourierL2_eq_oscillatorExp hm

/-- **[BDeSS10b, §3], p. 4**: `𝓕² = 𝓕_{𝓗^+} 𝓕_{𝓗^−}`. -/
theorem section_3_harmonic_average {m : ℕ} (hm : 0 < m) :
    (cliffordFourierPlus hm).comp (cliffordFourierMinus hm) = (fourierL2 m).comp (fourierL2 m) ∧
    (cliffordFourierMinus hm).comp (cliffordFourierPlus hm) = (fourierL2 m).comp (fourierL2 m) ∧
    ∀ f, (fourierL2 m).comp (fourierL2 m) f = parityL2 _ _ f :=
  cliffordFourierPlus_comp_cliffordFourierMinus hm

/-- **[BDeSS10b, §3], p. 5**: in dimension two `𝓕_{𝓗^±}[f](ξ) = (1/2π) ∫ exp(±(ξ ∧ x)) f(x) dV(x)`
(here `𝓕_{𝓗^+}`, for Schwartz `f`). -/
theorem section_3_two (φ : CliffordSchwartz 2) :
    ∃ ψ : CliffordSchwartz 2, (ψ : EuclideanSpace ℝ (Fin 2) → CliffordCoordVec 2) =
        planeCliffordFourier 1 φ ∧ planeCliffordFourierL2 1 (φ.toLp 2) = ψ.toLp 2 :=
  planeCliffordFourierL2_toLp_eq_integral (Or.inl rfl) φ

/-- **[BDeSS10b, §3], p. 5**: `𝓕_{𝓗^−}[f](ξ) = (1/2π) ∫ exp(−(ξ ∧ x)) f(x) dV(x)`. -/
theorem section_3_two_minus (φ : CliffordSchwartz 2) :
    (∀ x y : EuclideanSpace ℝ (Fin 2), HasSum (fun k : ℕ => (((k.factorial : ℂ))⁻¹ *
        (-(Complex.I * ((-1 * (π / 2) : ℝ) : ℂ))) ^ k) •
        (planeGamma^[k] (fun y => Complex.exp (-(Complex.I * ((1 : ℝ) * ⟪x, y⟫))) •
          cliffordC 2 1)) y) (cliffordC 2 (planeExp (wedge12 x y)))) ∧
      ∃ ψ : CliffordSchwartz 2, (ψ : EuclideanSpace ℝ (Fin 2) → CliffordCoordVec 2) =
          (fun y => (2 * π)⁻¹ • ∫ x, cliffordMulC (planeExp (wedge12 x y)) (φ x)) ∧
        planeCliffordFourierL2 (-1) (φ.toLp 2) = ψ.toLp 2 :=
  planeCliffordFourierL2_neg_one_integral φ

/-! ### §4.1: definition -/

/-- **[BDeSS10b, Definition 1], p. 5**: `e^{x ∧ ξ} = ∑_r (x ∧ ξ)^r/r!`. -/
theorem definition_1 {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun r : ℕ => cliffordC m ((r.factorial : ℝ)⁻¹ • euclideanWedge x ξ ^ r))
      (cliffordC m (cylKernelR x ξ)) :=
  hasSum_cylKernelR x ξ

/-- **[BDeSS10b, Definition 1], p. 5**: `𝓕_cyl[f](ξ) = (2π)^{−m/2} ∫ e^{x ∧ ξ} f(x) dV(x)`. -/
theorem definition_1_transform {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m f ξ = fourierBesselConst m • ∫ x, cliffordMulC (cylKernelR x ξ) (f x) :=
  cylFourier_eq f ξ

/-- **[BDeSS10b, §1 and §4.1], pp. 2, 5**: in dimension two the cylindrical Fourier transform is the
Clifford–Fourier transform (`𝓕_{𝓗^−}`, kernel `exp(−(ξ ∧ x))`). -/
theorem definition_1_two (f : EuclideanSpace ℝ (Fin 2) → CliffordCoordVec 2)
    (y : EuclideanSpace ℝ (Fin 2)) : cylFourier 2 f y = planeCliffordFourier (-1) f y :=
  cylFourier_two f y

/-- **[BDeSS10b, Proposition 1], p. 5**: `e^{x ∧ ξ} = cos|x ∧ ξ| + (x ∧ ξ) sinc|x ∧ ξ|`, a scalar
plus a bivector. -/
theorem proposition_1 {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    cylKernelR x ξ = Real.cos (wedgeNorm x ξ) • (1 : EuclideanCliffordAlgebra m) +
      Real.sinc (wedgeNorm x ξ) • euclideanWedge x ξ :=
  cylKernelR_eq_cos_sinc x ξ

/-- **[BDeSS10b, Proposition 1], p. 5**, the proof: `(x ∧ ξ)² = −|x ∧ ξ|²` and the even and odd
parts of the series. -/
theorem proposition_1_proof {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    euclideanWedge x ξ * euclideanWedge x ξ = algebraMap ℝ _ (-(wedgeNorm x ξ ^ 2)) ∧
      HasSum (fun ℓ : ℕ => (-1) ^ ℓ * wedgeNorm x ξ ^ (2 * ℓ) / (2 * ℓ).factorial)
        (Real.cos (wedgeNorm x ξ)) ∧
      HasSum (fun ℓ : ℕ => (-1) ^ ℓ * wedgeNorm x ξ ^ (2 * ℓ) / (2 * ℓ + 1).factorial)
        (Real.sinc (wedgeNorm x ξ)) :=
  cylKernelR_even_odd x ξ

/-- **[BDeSS10b, §4.1], p. 5**: `|x ∧ ξ|² = |x|²|ξ|² − ⟨x, ξ⟩² = |x|²|ξ|² sin²(x, ξ)`, the phase
`|x ∧ ξ| = |x||ξ| sin(x, ξ)`. -/
theorem section_4_1_phase {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    wedgeNorm x ξ = ‖x‖ * ‖ξ‖ * Real.sin (InnerProductGeometry.angle x ξ) :=
  wedgeNorm_eq_norm_mul_sin_angle x ξ

/-- **[BDeSS10b, §4.1, Figure 1], p. 6**: for fixed `ξ` the phase is constant on the co-axial
cylinders around `ℝξ`: `|x ∧ ξ| = |ξ| dist(x, ℝξ)`. -/
theorem section_4_1_cylinder {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    wedgeNorm x ξ = ‖ξ‖ * ‖x - (⟪x, ξ⟫ / ‖ξ‖ ^ 2) • ξ‖ :=
  wedgeNorm_eq_norm_mul_norm_sub x ξ

/-- **[BDeSS10b, §4.1, Figure 2], p. 6**: the classical phase `⟨x, ξ⟩ = |x||ξ| cos(x, ξ)`,
constant on the planes perpendicular to `ξ`. -/
theorem section_4_1_planes {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    Real.cos (InnerProductGeometry.angle x ξ) * (‖x‖ * ‖ξ‖) = ⟪x, ξ⟫ :=
  InnerProductGeometry.cos_angle_mul_norm_mul_norm x ξ

/-! ### §4.2: properties -/

/-- **[BDeSS10b, Theorem 2], p. 6**: for `f ∈ L₁(ℝᵐ)`, `𝓕_cyl[f] ∈ L_∞ ∩ C₀(ℝᵐ)` and
`‖𝓕_cyl[f]‖_∞ ≤ 2(2/π)^{m/2} ‖f‖₁`. -/
theorem theorem_2 {m : ℕ} (hm : 2 ≤ m) {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m}
    (hf : Integrable f) :
    MemLp (cylFourier m f) ⊤ volume ∧ Continuous (cylFourier m f) ∧
      Tendsto (cylFourier m f) (cocompact _) (𝓝 0) ∧
      ∀ ξ, ‖cylFourier m f ξ‖ ≤ 2 * (2 / π) ^ ((m : ℝ) / 2) * ∫ x, ‖f x‖ :=
  cylFourier_integrable hm hf

/-- **[BDeSS10b, Theorem 2], p. 6**, the proof: `|e^{x ∧ ξ}| ≤ |cos|x ∧ ξ|| + |sin|x ∧ ξ|| ≤ 2`. -/
theorem theorem_2_proof {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    ‖cliffordC m (cylKernelR x ξ)‖ ≤ |Real.cos (wedgeNorm x ξ)| + |Real.sin (wedgeNorm x ξ)| ∧
      |Real.cos (wedgeNorm x ξ)| + |Real.sin (wedgeNorm x ξ)| ≤ 2 :=
  norm_cliffordC_cylKernelR_le x ξ

/-- **[BDeSS10b, Proposition 2 (i)], p. 7**, the differentiation rule:
`𝓕_cyl[∂f](ξ) = −ξ 𝓕_cyl[f](−ξ) + (2 − m)/(2π)^{m/2} ξ ∫ sinc|x ∧ ξ| f(x) dV(x)`. -/
theorem proposition_2_i {m : ℕ} (f : CliffordSchwartz m) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m ((schwartzDiracWeyl m).dirac f) ξ =
      -cliffordMulC (euclideanVec ξ) (cylFourier m f (-ξ)) +
        (((2 : ℝ) - m) * fourierBesselConst m) •
          cliffordMulC (euclideanVec ξ) (∫ x, Real.sinc (wedgeNorm x ξ) • f x) :=
  cylFourier_dirac f ξ

/-- **[BDeSS10b, Proposition 2 (ii)], p. 7**, the multiplication rule:
`𝓕_cyl[x f](ξ) = −∂_ξ[𝓕_cyl[f](−ξ)] + (2 − m)/(2π)^{m/2} ∫ sinc|x ∧ ξ| x f(x) dV(x)`. -/
theorem proposition_2_ii {m : ℕ} (f : CliffordSchwartz m) (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m ((schwartzDiracWeyl m).pos f) ξ =
      -(smoothDiracWeylC m).dirac (smoothReflectC (cylFourierC f)) ξ +
        (((2 : ℝ) - m) * fourierBesselConst m) •
          ∫ x, Real.sinc (wedgeNorm x ξ) • cliffordMulC (euclideanVec x) (f x) :=
  cylFourier_pos f ξ

/-! ### §4.3: the spectrum of the Clifford–Hermite functions -/

/-- **[BDeSS10b, §4.3], p. 7**: `φ_{0,k,j}` is, up to constants, `P_k(x) e^{−|x|²/2}`. -/
theorem section_4_3_basis_zero {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m 0 P x = ((√2 ^ k : ℝ) : ℂ) • gaussMonogenic P x :=
  cliffordHermiteFunction_zero_eq_gaussMonogenic hP x

/-- **[BDeSS10b, §4.3], p. 10**: `φ_{1,k,j}` is, up to constants, `e^{−|x|²/2} x P_k(x)`. -/
theorem section_4_3_basis_one {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m 1 P x = ((√2 ^ (k + 1) : ℝ) : ℂ) • gaussVecMonogenic P x :=
  cliffordHermiteFunction_one_eq_gaussVecMonogenic hP x

/-- **[BDeSS10b, (2)], p. 7**: `e^{x ∧ ξ} = cos(rρ√(1 − t²)) − rρ t sinc(rρ√(1 − t²))
− rρ η ω sinc(rρ√(1 − t²))`. -/
theorem equation_2 {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0)
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylKernelR x (ρ • η) =
      Real.cos (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) • (1 : EuclideanCliffordAlgebra m) -
        (‖x‖ * ρ * (⟪x, η⟫ / ‖x‖) * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) • 1 -
        (‖x‖ * ρ * Real.sinc (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
          (euclideanVec η * euclideanVec (‖x‖⁻¹ • x)) :=
  cylKernelR_smul_unit_eq hx hη hρ

/-- **[BDeSS10b, §4.3 A)], p. 8**, `k` even, the Funk–Hecke step. -/
theorem section_4_3_even_funkHecke {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (gaussMonogenic P) (ρ • η) =
      (cylSphereArea m * fourierBesselConst m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
        r ^ (k + m - 1) * ∫ t in (-1 : ℝ)..1, Real.cos (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (legendreSpace m k).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  cylFourier_gaussMonogenic_even_funkHecke hm hk hP hη hρ

/-- **[BDeSS10b, (3)], p. 8**, `k` even. -/
theorem equation_3 {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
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

/-- **[BDeSS10b, §4.3], p. 8**: `P_{k,m}(t) = k!(m − 3)!/(k + m − 3)! C_k^{(m−2)/2}(t)`. -/
theorem section_4_3_legendre {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (t : ℝ) :
    (legendreSpace m k).eval t = ((k.factorial * (m - 3).factorial : ℕ) : ℝ) /
      ((k + m - 3).factorial : ℝ) * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t :=
  legendreSpace_eval hm k t

/-- **[BDeSS10b, §4.3], p. 8**: for `ℓ ≤ k/2 − 1`,
`∫_{−1}^{1} (1 − t²)^ℓ (1 − t²)^{(m−3)/2} C_k^{(m−2)/2}(t) dt = 0`. -/
theorem section_4_3_orthogonality {lam : ℝ} (hlam : -1 / 2 < lam) {l k : ℕ} (hlk : 2 * l < k) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * (1 - t ^ 2) ^ (lam - 1 / 2) *
      (gegenbauerPolynomial lam k).eval t = 0 :=
  integral_one_sub_sq_pow_mul_gegenbauerWeight_eq_zero hlam hlk

/-- **[BDeSS10b, §4.3], p. 8**, [GR, p. 826, formula 4 with `α = β`]. -/
theorem section_4_3_gradshteyn {α lam : ℝ} (hα : -1 < α) (hlam : 0 < lam) (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ α * (gegenbauerPolynomial lam k).eval t =
      2 ^ (2 * α + 1) * Gamma (α + 1) ^ 2 * Gamma (k + 2 * lam) /
        ((k.factorial : ℝ) * Gamma (2 * lam) * Gamma (2 * α + 2)) *
        terminating3F2 k (k + 2 * lam) (α + 1) (lam + 1 / 2) (2 * α + 2) :=
  integral_one_sub_sq_rpow_mul_gegenbauer_eq_terminating3F2 hα hlam k

/-- **[BDeSS10b, §4.3], p. 8**, Watson's theorem, terminating form `a = −k`. -/
theorem section_4_3_watson (k : ℕ) {b c : ℝ} (hc : 0 < c) (hb : 0 < (b - k + 1) / 2)
    (hbc : 0 < (1 + k - b + 2 * c) / 2) (hbk : (k : ℝ) < b) :
    terminating3F2 k b c ((b - k + 1) / 2) (2 * c) =
      √π * Gamma (c + 1 / 2) * Gamma ((b - k + 1) / 2) * Gamma ((1 + k - b + 2 * c) / 2) /
        (Gamma ((1 - k) / 2) * Gamma ((b + 1) / 2) * Gamma ((1 + k + 2 * c) / 2) *
          Gamma ((1 - b + 2 * c) / 2)) :=
  terminating3F2_watson k hc hb hbc hbk

/-- **[BDeSS10b, §4.3], p. 8**, Watson's theorem: `₃F₂(a, b, c; (a + b + 1)/2, 2c; 1)
= √π Γ(c + 1/2) Γ((a + b + 1)/2) Γ((1 − a − b + 2c)/2) /
(Γ((a + 1)/2) Γ((b + 1)/2) Γ((1 − a + 2c)/2) Γ((1 − b + 2c)/2))`. -/
theorem section_4_3_watson_general {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : -1 < 2 * c - a - b) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
        (ascPochhammer ℝ n).eval c /
          ((ascPochhammer ℝ n).eval ((a + b + 1) / 2) * (ascPochhammer ℝ n).eval (2 * c) *
            (n.factorial : ℝ)))
      (√π * Gamma (c + 1 / 2) * Gamma ((a + b + 1) / 2) * Gamma ((1 - a - b + 2 * c) / 2) /
        (Gamma ((a + 1) / 2) * Gamma ((b + 1) / 2) * Gamma ((1 - a + 2 * c) / 2) *
          Gamma ((1 - b + 2 * c) / 2))) :=
  hasSum_watson ha hb hc habc

/-- **[BDeSS10b, (4)], p. 9**. -/
theorem equation_4 {α lam : ℝ} (hα : -1 < α) (hlam : 0 < lam) (hαlam : 0 < α - lam + 3 / 2)
    (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ α * (gegenbauerPolynomial lam k).eval t =
      √π * 2 ^ (2 * α + 1) * Gamma (α + 1) ^ 2 * Gamma (k + 2 * lam) * Gamma (α + 3 / 2) *
          Gamma (lam + 1 / 2) * Gamma ((2 * α - 2 * lam + 3) / 2) /
        ((k.factorial : ℝ) * Gamma (2 * lam) * Gamma (2 * α + 2) * Gamma ((-(k : ℝ) + 1) / 2) *
          Gamma ((k + 2 * lam + 1) / 2) * Gamma ((2 * α + 3 + k) / 2) *
          Gamma ((2 * α - 2 * lam + 3 - k) / 2)) :=
  integral_one_sub_sq_rpow_mul_gegenbauer hα hlam hαlam k

/-- **[BDeSS10b, §4.3], p. 9**: `Γ(2z) = π^{−1/2} 2^{2z−1} Γ(z) Γ(z + 1/2)`. -/
theorem section_4_3_duplication (s : ℝ) :
    Gamma s * Gamma (s + 1 / 2) = Gamma (2 * s) * 2 ^ (1 - 2 * s) * √π :=
  Real.Gamma_mul_Gamma_add_half s

/-- **[BDeSS10b, §4.3], p. 9**, `k` even, the series after (4). -/
theorem section_4_3_even_series {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussMonogenic P) ξ =
      (2 ^ ((k : ℝ) / 2) * √π / (Gamma ((1 - (k : ℝ)) / 2) * Gamma (((k : ℝ) + m - 1) / 2)) *
        ∑' n : ℕ, (-1) ^ (k / 2 + n) * 2 ^ (k / 2 + n) * ((k / 2 + n).factorial : ℝ) *
          Gamma ((2 * ((k / 2 + n : ℕ) : ℝ) + m - 1) / 2) /
          (((2 * (k / 2 + n)).factorial : ℝ) * Gamma ((2 * ((k / 2 + n : ℕ) : ℝ) + 2 - k) / 2)) *
          ‖ξ‖ ^ (2 * n)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussMonogenic_even_series hm hk hP ξ

/-- **[BDeSS10b, §4.3], p. 9**: Kummer's function `₁F₁(a; c; z) = ∑ (a)_n/((c)_n n!) zⁿ`. -/
theorem section_4_3_kummer (a : ℝ) {b : ℝ} (hb : 0 < b) (z : ℝ) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a /
      ((ascPochhammer ℝ n).eval b * (n.factorial : ℝ)) * z ^ n) (kummerM a b z) :=
  hasSum_kummerM a hb z

/-- **[BDeSS10b, §4.3 A)], p. 9**, `k` even:
`𝓕_cyl[e^{−|x|²/2} P_k](ξ) = ₁F₁(1 − m/2; (k + 1)/2; |ξ|²/2) e^{−|ξ|²/2} P_k(ξ)`. -/
theorem section_4_3_even {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussMonogenic P) ξ =
      (kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 1) / 2) (‖ξ‖ ^ 2 / 2) * Real.exp (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussMonogenic_even hm hk hP ξ

/-- **[BDeSS10b, §4.3 B)], p. 9**, `k` odd, the Funk–Hecke step. -/
theorem section_4_3_odd_funkHecke {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (gaussMonogenic P) (ρ • η) =
      (ρ * cylSphereArea m * fourierBesselConst m * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
        r ^ (k + m) * ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) *
          ((legendreSpace m (k + 1)).eval t - t * (legendreSpace m k).eval t)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  cylFourier_gaussMonogenic_odd_funkHecke hm hk hP hη hρ

/-- **[BDeSS10b, §4.3], p. 9**, the Gegenbauer recurrence
`(k + 2λ) t C_k^λ(t) − (k + 1) C_{k+1}^λ(t) = 2λ (1 − t²) C_{k−1}^{λ+1}(t)`, at `k + 1`. -/
theorem section_4_3_recurrence (lam : ℝ) (k : ℕ) (t : ℝ) :
    ((k + 1 : ℕ) + 2 * lam) * t * (gegenbauerPolynomial lam (k + 1)).eval t -
        ((k + 1 : ℕ) + 1) * (gegenbauerPolynomial lam (k + 2)).eval t =
      2 * lam * (1 - t ^ 2) * (gegenbauerPolynomial (lam + 1) k).eval t :=
  gegenbauerPolynomial_eval_recurrence_one_sub_sq lam k t

/-- **[BDeSS10b, §4.3], p. 9**: `P_{k+1,m}(t) − t P_{k,m}(t) = −k!(m − 2)!/(k + m − 2)! (1 − t²)
C_{k−1}^{m/2}(t)`. -/
theorem section_4_3_legendre_difference {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    (legendreSpace m (k + 1)).eval t - t * (legendreSpace m k).eval t =
      -(((k.factorial * (m - 2).factorial : ℕ) : ℝ) / ((k + m - 2).factorial : ℝ)) *
        (1 - t ^ 2) * (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t :=
  legendreSpace_succ_sub_mul hm hk t

/-- **[BDeSS10b, §4.3], p. 10**, `k` odd. -/
theorem section_4_3_odd_gegenbauer {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    cylFourier m (gaussMonogenic P) (ρ • η) =
      (-(((k.factorial * (m - 2).factorial : ℕ) : ℝ) / ((k + m - 2).factorial : ℝ)) *
        cylSphereArea m * fourierBesselConst m * ρ * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
        r ^ (k + m) * ∫ t in (-1 : ℝ)..1, Real.sinc (r * ρ * √(1 - t ^ 2)) *
          (1 - t ^ 2) ^ (((m : ℝ) - 1) / 2) * (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  cylFourier_gaussMonogenic_odd_gegenbauer hm hk hP hη hρ

/-- **[BDeSS10b, §4.3 B)], p. 10**, `k` odd:
`𝓕_cyl[e^{−|x|²/2} P_k](ξ) = −₁F₁(1 − m/2; (k + 2)/2; |ξ|²/2) e^{−|ξ|²/2} P_k(ξ)`. -/
theorem section_4_3_odd {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussMonogenic P) ξ =
      (-(kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 2) / 2) (‖ξ‖ ^ 2 / 2) *
        Real.exp (-‖ξ‖ ^ 2 / 2))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussMonogenic_odd hm hk hP ξ

/-- **[BDeSS10b, §4.3 A)], p. 10**, `k` even: `𝓕_cyl[e^{−|x|²/2} x P_k](ξ)
= (k + m − 1)/(k + 1) ₁F₁(1 − m/2; (k + 3)/2; |ξ|²/2) e^{−|ξ|²/2} ξ P_k(ξ)`. -/
theorem section_4_3_vec_even {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussVecMonogenic P) ξ =
      (((k : ℝ) + m - 1) / ((k : ℝ) + 1) *
        kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 3) / 2) (‖ξ‖ ^ 2 / 2) *
        Real.exp (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussVecMonogenic_even hm hk hP ξ

/-- **[BDeSS10b, §4.3 B)], p. 10**, `k` odd: `𝓕_cyl[e^{−|x|²/2} x P_k](ξ)
= ₁F₁(1 − m/2; (k + 2)/2; |ξ|²/2) e^{−|ξ|²/2} ξ P_k(ξ)`. -/
theorem section_4_3_vec_odd {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussVecMonogenic P) ξ =
      (kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 2) / 2) (‖ξ‖ ^ 2 / 2) *
        Real.exp (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (euclideanVec ξ * cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussVecMonogenic_odd hm hk hP ξ

/-! ### §5: distributions on the unit sphere -/

/-- **[BDeSS10b, §5], p. 11**: `𝓕_cyl[δ(r − 1) f(ω)](ξ) = (2π)^{−m/2} ∫ exp(ω ∧ ξ) f(ω) dS(ω)`. -/
theorem section_5_sphere {m : ℕ} (hm : 1 ≤ m) {f : unitSphere m → CliffordCoordVec m}
    (hf : Continuous f) (ξ : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun ε : ℝ => cylFourier m (cylSphereShell ε f) ξ) (𝓝[>] 0)
      (𝓝 (cylFourierSphere f ξ)) :=
  tendsto_cylFourier_shell hm hf ξ

/-- **[BDeSS10b, §5], p. 11**: the Funk–Hecke argument on the spherical monogenics. -/
theorem section_5_monogenic {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1)
    (ρ : ℝ) :
    cylFourierSphere (m := m) (fun u => cliffordC m (cliffordPolynomialRealize m P
        (WithLp.ofLp u.1))) (ρ • η) =
      (fourierBesselConst m *
        (funkHeckeCoefficient m k (fun t => Real.cos (ρ * √(1 - t ^ 2))) -
          ρ * funkHeckeCoefficient m k (fun t => t * Real.sinc (ρ * √(1 - t ^ 2))) +
          ρ * funkHeckeCoefficient m (k + 1) (fun t => Real.sinc (ρ * √(1 - t ^ 2))))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  cylFourierSphere_monogenic hP hη ρ

/-- **[BDeSS10b, §5], p. 12**: the cylindrical Fourier image of the characteristic function of the
geodesic triangle `{ω ∈ S² : ω₁, ω₂, ω₃ ≥ 0}` at `ξ = a e₁ + b e₂ + e₃` in spherical coordinates. -/
theorem section_5_triangle (a b : ℝ) :
    cylFourierSphere (octantTriangle.indicator fun _ => cliffordC 3 1) !₂[a, b, 1] =
      (2 * π) ^ (-(3 / 2 : ℝ)) • ∫ φ in (0 : ℝ)..π / 2, ∫ θ in (0 : ℝ)..π / 2,
        Real.sin θ • cliffordC 3 (cylKernelR (sphericalPoint θ φ) !₂[a, b, 1]) :=
  cylFourierSphere_octant a b

end CliffordAnalysis.BDeSS10b
