/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierBesselOperational
public import CliffordAnalysis.Transform.FourierBesselLaguerreSpectrum
public import CliffordAnalysis.Transform.CylindricalFourierSphere
public import CliffordAnalysis.Transform.PlaneCliffordFourierSeminorm
public import CliffordAnalysis.Transform.EvenCliffordFourierSchwartz
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic
public import CliffordAnalysis.Spherical.Spin.PinInvariantPolynomial
public import ClassicalAnalysis.SpecialFunctions.WatsonSummation

/-!
# [BDeSS09]: The Fourier–Bessel transform

F. Brackx, N. De Schepper and F. Sommen, "The Fourier–Bessel transform," in *Proceedings of the 18th
International Conference on the Applications of Computer Science and Mathematics in Architecture and
Civil Engineering* (IKM 2009), Weimar, 2009 (digital proceedings; no DOI, no zbMATH record; cited as
reference [3] of [BDeSS10]); read in the authors' preprint of 2009-04-08 (PDF, 17 pp.), whose page
numbers the docstrings give. §1, pp. 1–2: introduction.  §2, pp. 3–5: the Clifford analysis toolkit,
(1), `Spin(m)`, the basis (2) of generalized Clifford–Hermite functions, Theorem 1 (the
Funk–Hecke theorem in space) and Corollary 1.  §3, pp. 5–7: the axial exponential function, (3), the
Bessel-exponential function `𝓔(⟨x, ξ⟩, x ∧ ξ)`, (4)–(7), Definition 1.  §4: 4.1 (pp. 7–9) Properties
1–5 and Remark 1; 4.2 (pp. 9–11) Propositions 1–2 and their proofs.  §5, pp. 12–16: the spectrum of
the basis, (9)–(13), the displays of §5.1.1–§5.1.2 and the four eigenvalues of §5.1–§5.2.  §6, p.
16: conclusion. References pp. 16–17.

The paper's results, each stated as the paper states it and proved by one declaration of the
library.  The setting: `ℝᵐ` is `EuclideanSpace ℝ (Fin m)`, `ℂ_m` the coordinate space
`CliffordCoordVec m` of `ℂ ⊗ ℝ_{0,m}`, the vector `x` is `euclideanVec x`, the bivector `x ∧ ξ` is
`euclideanWedge x ξ`, `|x ∧ ξ|²` is `wedgeNormSq x ξ`.  The kernel `J(x ∧ ξ)` is
`fourierBesselKernel m (x, ξ)` (`Transform/FourierBesselKernel.lean`), in the profile form `Φ_ν(|x ∧
ξ|²) + Φ_{ν+1}(|x ∧ ξ|²)/(m − 1) (x ∧ ξ)`, `ν = (m − 3)/2`, `Φ_μ(z²) = Γ(μ + 1)(z/2)^{−μ} J_μ(z)`,
which is the paper's Definition 1 off the line `ℝξ` (`definition_1`); `𝓕_bes` is `fourierBessel m`,
`(2π)^{−m/2}` is `fourierBesselConst m`; the kernel as a smooth function of `x` (of `ξ`) is
`besselWedgeKernelSmooth` (`besselWedgeKernelSmoothRight`), whose Dirac operator and Laplacian are
those of `smoothDiracWeylC m`; `𝓔(⟨x, ξ⟩, x ∧ ξ)` is `fourierBesselExponential m x ξ`. `J_ν` is
`besselJ ν`, `L_p^α` is `generalizedLaguerre α p`, `C_k^λ` is `gegenbauerPolynomial λ k`, `P_{k,m}`
is `legendreSpace m k`, `A_{m−1}` is `cylSphereArea m`.  A left solid inner spherical monogenic
`P_k` is `P ∈ homogeneousMonogenicSubmodule m k`, evaluated as `cliffordC m
(cliffordPolynomialRealize m P x)`; `H_{2p,k}(√2x) P_k(x) exp(−|x|²/2) = 2ᵖ p! L_p^{m/2+k−1}(|x|²)
exp(−|x|²/2) P_k(x)` is `gaussRadialMonogenic (hermiteLaguerre (m/2 + k − 1) p) P`, and the basis
elements `φ_{s,k,j}` are `cliffordHermiteFunction m s P` (with `P(√2x)`, the paper's "up to
constants").

Where the formal statement departs from the paper:

* the page numbers are the preprint's;
* the Bessel forms of `𝓔` and `J` (§3, Definition 1, Proposition 1's proof) are stated where `|x ∧
  ξ| > 0`; on the line `ℝξ` the paper's `|x ∧ ξ|^{(3−m)/2} J_{(m−3)/2}(|x ∧ ξ|)` is read as its
  limit, which is the profile form;
* (3) is stated for `z > 0`; the recurrence `zJ_ν′(z) = zJ_{ν−1}(z) − νJ_ν(z)` is stated divided by
  `z`, for `ν > 0`, the other for `ν > −1`;
* Property 3 and Remark 1 are stated for the kernel as a smooth function of `x` (of `ξ`); Remark
  1.1's "the cylindrical Fourier kernel however does not satisfy" the Helmholtz equation is stated
  for `m ≥ 3` and `ξ ≠ 0` (for `m = 2` the cylindrical kernel is `J(x ∧ ξ)` itself, Proposition 1);
  Property 5's "`x` parallel to `ξ`" is `x = tξ` or `ξ = tx`;
* Proposition 2 is stated for Schwartz functions `f`, `g` where the rule needs integrability or
  differentiability ((i), (iii), (v)–(vii)); (ii), (iv), (viii) hold for every `f`; in (viii) `s x
  s̄` is `spinSandwich s x`;
* in (10) and in the displays of §5.1.2 the `t`-integral is printed outside the `r`-integral with
  `r` free; they are read with the `t`-integral inside the `r`-integral; (10), "(10) becomes", the
  last display of p. 14 and the first display of §5.1.2 are stated for `m ≥ 3`, where `(m − 3)!`,
  `C_k^{(m−2)/2}` and `P_{k,m}` are those of the paper; (9) is stated for `ξ = ρη`, `ρ > 0`, `|η| =
  1`, `ω = x/|x|`, a homogeneous `P` and any `α` (the vanishing of its integrals for `P` monogenic);
* (11) and "(11) becomes" are stated for any `ν ≥ −1/2` in place of `(m − 3)/2` and `k = 2q`, (12)
  for `ν ≥ −1/2`, `a > 0` and `n = 2q`; `C_n^λ(0)` for `λ > 0`;
* the radial integral "by applying the integral formulae (12) and (13)" is stated once for both
  parities (`section_5_1_2_radial`); the Gegenbauer recurrence at `k + 1`, the formula for
  `P_{k+1,m} − tP_{k,m}` for `m ≥ 3`, `k ≥ 1`;
* §2: the basis (2) is the Hilbert sum of the spans of the `φ_{s,P}`, `P ∈ M⁺_ℓ(k)`, and `dim
  M⁺_ℓ(k)` the real dimension `2ᵐ C(m + k − 2, k)`, as in [BDeSS05b]; Theorem 1 takes `S_k =
  p|_{S^{m−1}}`, `p` a homogeneous harmonic polynomial, as in [BDeSS08];
* §6's announcement of the closed form of the Clifford–Fourier kernel in even dimension is
  [BDeSS10]'s (see its reference key), not a statement of this paper.

Each declaration's docstring gives the page.  No printed formula of the paper was found wrong: the
displays of §§3–5 are proved as printed.  This file is [BDeSS09]'s reference key: `references.md`
points here and records how the paper was read.

-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Finset Polynomial
open scoped RealInnerProductSpace Nat

open ClassicalAnalysis

namespace CliffordAnalysis.BDeSS09

variable {m : ℕ}

/-! ### §1: introduction -/

/-- **[BDeSS09, §1], p. 1**: `𝓕[f](ξ) = (2π)^{−m/2} ∫ exp(−i⟨ξ, x⟩) f(x) dV(x)`. -/
theorem section_1_fourier (hm : 0 < m) (f : CliffordSchwartz m) (ξ : EuclideanSpace ℝ (Fin m)) :
    unitaryFourier _ _ f ξ = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) •
      ∫ x, Complex.exp (-(Complex.I * ⟪x, ξ⟫)) • f x :=
  (cliffordFourierPlus_toLp hm f).2 ξ

/-- **[BDeSS09, §1], p. 2**: in dimension two, `𝓕_{𝓗^±}[f](ξ) = (1/2π) ∫ exp(±(ξ ∧ x)) f(x) dV(x)`.
-/
theorem section_1_two {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (f : CliffordSchwartz 2) :
    ∃ ψ : CliffordSchwartz 2, (ψ : EuclideanSpace ℝ (Fin 2) → _) = planeCliffordFourier σ f ∧
      evenCliffordFourierL2 two_pos σ (f.toLp 2) = ψ.toLp 2 :=
  evenCliffordFourierL2_two_toLp_eq_integral hσ f

/-- **[BDeSS09, §1], p. 2**: `exp(ξ ∧ x) = ∑_r (ξ ∧ x)^r/r!`. -/
theorem section_1_exp {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun r : ℕ => cliffordC m ((r.factorial : ℝ)⁻¹ • euclideanWedge x ξ ^ r))
      (cliffordC m (cylKernelR x ξ)) :=
  hasSum_cylKernelR x ξ

/-- **[BDeSS09, §1], p. 2**: `𝓕_cyl[f](ξ) = (2π)^{−m/2} ∫ exp(x ∧ ξ) f(x) dV(x)`. -/
theorem section_1_cylindrical {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m f ξ = fourierBesselConst m • ∫ x, cliffordMulC (cylKernelR x ξ) (f x) :=
  cylFourier_eq f ξ

/-- **[BDeSS09, §1], p. 2**: the phase of `exp(x ∧ ξ)` is constant on the co-axial cylinders around
`ℝξ`: `|x ∧ ξ| = |ξ| dist(x, ℝξ)`. -/
theorem section_1_cylinders {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    wedgeNorm x ξ = ‖ξ‖ * ‖x - (⟪x, ξ⟫ / ‖ξ‖ ^ 2) • ξ‖ :=
  wedgeNorm_eq_norm_mul_norm_sub x ξ

/-- **[BDeSS09, §1], p. 2**, and **§6, p. 16**: for the Clifford–Fourier transform `𝓕_{𝓗^±}` the
basis functions `φ_{s,k,j}` are eigenfunctions, `𝓕_{𝓗^±}[φ_{s,k,j}] = exp(−iπ/2 (s + k ± γ_{s,k}))
φ_{s,k,j}`; with `section_5_eigen` they are simultaneous eigenfunctions of `𝓕_{𝓗^±}` and `𝓕_bes`. -/
theorem section_1_clifford_fourier (hm : 0 < m) (σ : ℝ) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    evenCliffordFourierL2 hm σ ((cliffordHermiteFunction m s P).toLp 2) =
      evenCliffordFourierEigen m σ s k • (cliffordHermiteFunction m s P).toLp 2 :=
  evenCliffordFourierL2_cliffordHermiteFunction hm σ hP

/-- **[BDeSS09, §1], p. 2**: the cylindrical Fourier spectrum of the basis is a hypergeometric
series, `k` even: `𝓕_cyl[exp(−|x|²/2) P_k](ξ) = ₁F₁(1 − m/2; (k + 1)/2; |ξ|²/2) exp(−|ξ|²/2)
P_k(ξ)`. -/
theorem section_1_cylindrical_even {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussMonogenic P) ξ =
      (kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 1) / 2) (‖ξ‖ ^ 2 / 2) * Real.exp (-‖ξ‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussMonogenic_even hm hk hP ξ

/-- **[BDeSS09, §1], p. 2**: `k` odd: `𝓕_cyl[exp(−|x|²/2) P_k](ξ) = −₁F₁(1 − m/2; (k + 2)/2; |ξ|²/2)
exp(−|ξ|²/2) P_k(ξ)`. -/
theorem section_1_cylindrical_odd {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cylFourier m (gaussMonogenic P) ξ =
      (-(kummerM (1 - (m : ℝ) / 2) (((k : ℝ) + 2) / 2) (‖ξ‖ ^ 2 / 2) *
        Real.exp (-‖ξ‖ ^ 2 / 2))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  cylFourier_gaussMonogenic_odd hm hk hP ξ

/-! ### §2: the Clifford analysis toolkit -/

/-- **[BDeSS09, §2], p. 3**: `eⱼeₖ + eₖeⱼ = −2δⱼₖ`, `j ≠ k`. -/
theorem section_2_generators {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    euclideanCliffordGenerator i * euclideanCliffordGenerator j +
      euclideanCliffordGenerator j * euclideanCliffordGenerator i = 0 :=
  euclideanCliffordGenerator_anticommute hij

/-- **[BDeSS09, §2], p. 3**: `eⱼ² = −1`. -/
theorem section_2_generator_sq {m : ℕ} (i : Fin m) :
    euclideanCliffordGenerator i * euclideanCliffordGenerator i = -1 :=
  euclideanCliffordGenerator_sq i

/-- **[BDeSS09, §2], p. 3**: the conjugation `ēⱼ = −eⱼ`. -/
theorem section_2_conj {m : ℕ} (i : Fin m) :
    cliffordConj (euclideanCliffordGenerator i) = -euclideanCliffordGenerator i :=
  cliffordConj_generator i

/-- **[BDeSS09, §2], p. 3**: the Hermitean inner product `(λ, μ) = [λ†μ]₀`. -/
theorem section_2_inner {m : ℕ} (x y : CliffordCoordVec m) :
    inner ℂ x y = cliffordCoordMul (cliffordDagger m x) y ∅ :=
  inner_eq_cliffordDagger_mul x y

/-- **[BDeSS09, §2], p. 3**: `|λ|² = [λ†λ]₀ = ∑_A |λ_A|²`. -/
theorem section_2_norm {m : ℕ} (x : CliffordCoordVec m) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = cliffordCoordMul (cliffordDagger m x) x ∅ ∧ ‖x‖ ^ 2 = ∑ A, ‖x A‖ ^ 2 :=
  norm_sq_eq_cliffordDagger_mul_self_eq_sum x

/-- **[BDeSS09, §2], p. 3**: `x y = x · y + x ∧ y`, `x · y = −⟨x, y⟩`. -/
theorem section_2_product {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y =
      (-dotProduct x y) • (1 : EuclideanCliffordAlgebra m) +
        (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
          CliffordAlgebra.ι (euclideanQuadraticForm m) y *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  ι_mul_ι_eq_dot_add_wedge x y

/-- **[BDeSS09, §2], p. 3**: `x ∧ y = ∑_{i<j} eᵢeⱼ(xᵢyⱼ − xⱼyᵢ)`. -/
theorem section_2_wedge {m : ℕ} (x y : Fin m → ℝ) :
    ∑ i, ∑ j, (if i < j then (x i * y j - x j * y i) else 0) •
        euclideanCliffordMonomial m {i, j} =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
        CliffordAlgebra.ι (euclideanQuadraticForm m) y *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  sum_sum_ite_smul_monomial_eq_wedgeBivector x y

/-- **[BDeSS09, §2], p. 4**: `x² = −|x|²`. -/
theorem section_2_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDeSS09, (1)], p. 4**: `(x ∧ t)² = −|x ∧ t|² = ⟨x, t⟩² − |x|²|t|²`. -/
theorem equation_1 (x t : EuclideanSpace ℝ (Fin m)) :
    euclideanWedge x t * euclideanWedge x t = algebraMap ℝ _ (-wedgeNormSq x t) ∧
      -wedgeNormSq x t = ⟪x, t⟫ ^ 2 - ‖x‖ ^ 2 * ‖t‖ ^ 2 :=
  euclideanWedge_mul_self_eq x t

/-- **[BDeSS09, §2], p. 4**: `Spin(m)` consists of the products of an even number of unit vectors.
-/
theorem section_2_spin {m : ℕ} (hm : 0 < m) (s : spinGroup (euclideanQuadraticForm m)) :
    ∃ w : List (Fin m → ℝ), Even w.length ∧ (∀ u ∈ w, ∑ k, u k ^ 2 = 1) ∧
      (s : EuclideanCliffordAlgebra m) =
        (w.map (CliffordAlgebra.ι (euclideanQuadraticForm m))).prod :=
  exists_eq_prod_of_mem_spinGroup hm s

/-- **[BDeSS09, §2], p. 4**: `Spin(m)` covers `SO(m)`: every `T ∈ SO(m)` is `x ↦ s x s̄`. -/
theorem section_2_covering {m : ℕ} (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (hA : (A : Matrix (Fin m) (Fin m) ℝ).det = 1) :
    ∃ s : spinGroup (euclideanQuadraticForm m), spinOrthogonal s = A :=
  exists_spinOrthogonal_eq A hA

/-- **[BDeSS09, §2], p. 4**: `T(x) = s x s̄ = (−s) x (−s̄)`, the double covering. -/
theorem section_2_double {m : ℕ} (s x : EuclideanCliffordAlgebra m) :
    -s * x * star (-s) = s * x * star s :=
  neg_mul_mul_star_neg s x

/-- **[BDeSS09, §2], p. 4**: `s s̄ = s̄ s = 1` for `s ∈ Spin(m)`. -/
theorem section_2_spin_inv {m : ℕ} (s : spinGroup (euclideanQuadraticForm m)) :
    star (s : EuclideanCliffordAlgebra m) * s = 1 ∧
      (s : EuclideanCliffordAlgebra m) * star (s : EuclideanCliffordAlgebra m) = 1 :=
  ⟨spinGroup.star_mul_self_of_mem s.2, spinGroup.mul_star_self_of_mem s.2⟩

/-- **[BDeSS09, §2], p. 4**: `Δ = −∂²`. -/
theorem section_2_laplace {m : ℕ} :
    (schwartzDiracWeyl m).dirac * (schwartzDiracWeyl m).dirac = -(schwartzDiracWeyl m).laplacian :=
  (schwartzDiracWeyl m).dirac_mul_dirac

/-- **[BDeSS09, §2], p. 4**: `dim M⁺_ℓ(k) = (m + k − 2)!/((m − 2)! k!)`, as the real dimension `2ᵐ
C(m + k − 2, k)`. -/
theorem section_2_dim {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial m k) = 2 ^ m * (m + k - 2).choose k :=
  finrank_homogeneousMonogenic_closedForm hm k

/-- **[BDeSS09, (2)], p. 4**: the `φ_{s,k,j}` constitute a basis of `L₂(ℝᵐ)`: `L²(ℝᵐ; ℂ_m)` is the
Hilbert sum of the spans of the `φ_{s,P}`. -/
theorem equation_2 {m : ℕ} (hm : 0 < m) :
    IsHilbertSum ℂ (fun i => cliffordHermitePiece m i)
      fun i => (cliffordHermitePiece m i).subtypeₗᵢ :=
  cliffordHermitePiece_isHilbertSum hm

/-- **[BDeSS09, (2)], p. 4**: the `φ_{s,k,j} = 2^{m/4}/γ_{s,k}^{1/2} H_{s,k}(√2x) P(√2x)
exp(−|x|²/2)` are orthonormal. -/
theorem equation_2_orthonormal {m : ℕ} (hm : 0 < m) {k l : ℕ} {P Q : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P)
    (hQ : Q ∈ homogeneousCliffordSubmodule m l) (hQm : PolynomialMonogenic Q) (s t : ℕ) :
    cliffordIntegral (fun x => cliffordConj ((2 ^ ((m : ℝ) / 4) / √(cliffordHermiteGamma m s k)) •
        gaussPolyReal m (cliffordHermite s P) x) *
      ((2 ^ ((m : ℝ) / 4) / √(cliffordHermiteGamma m t l)) •
        gaussPolyReal m (cliffordHermite t Q) x)) =
      if s = t ∧ k = l then sphereInner (sphereRestrict m P) (sphereRestrict m Q) else 0 :=
  cliffordIntegral_normalized_cliffordHermite hm hP hPm hQ hQm s t

/-- **[BDeSS09, §2], p. 4**: `H_{2s,k}` contains only even powers of `x`, `H_{2s+1,k}` only odd
ones. -/
theorem section_2_hermite_parity {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (p : ℕ) :
    cliffordHermite (2 * p) P = hermiteEvenSum m k p P ∧
      cliffordHermite (2 * p + 1) P = hermiteOddSum m k p P :=
  cliffordHermite_eq_hermiteSum hP hPm p

/-- **[BDeSS09, §2], p. 4**: `H_{s,k}(x)` is a polynomial of degree `s` in `x` with real
coefficients depending on `k`. -/
theorem section_2_hermite {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    cliffordHermite s P =
      Polynomial.aeval (polynomialPositionLinearMap (n := m)) (hermiteRadial (m + 2 * k) s) P :=
  cliffordHermite_eq_aeval_hermiteRadial hP hPm s

/-- **[BDeSS09, §2], p. 5**: `H_{2p,k}(x) = 2ᵖ p! L_p^{m/2+k−1}(|x|²/2)`. -/
theorem section_2_laguerre_even {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * p) P) x =
      (2 ^ p * p.factorial * (generalizedLaguerre ((k : ℝ) + (m : ℝ) / 2 - 1) p).eval
        (euclideanNormSq x / 2)) • cliffordPolynomialRealize m P x :=
  cliffordPolynomialRealize_cliffordHermite_two_mul hP p x

/-- **[BDeSS09, §2], p. 5**: `H_{2p+1,k}(x) = 2ᵖ p! L_p^{m/2+k}(|x|²/2) x`. -/
theorem section_2_laguerre_odd {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * p + 1) P) x =
      (2 ^ p * p.factorial * (generalizedLaguerre ((k : ℝ) + (m : ℝ) / 2) p).eval
        (euclideanNormSq x / 2)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordPolynomialRealize m P x) :=
  cliffordPolynomialRealize_cliffordHermite_two_mul_add_one hP p x

/-- **[BDeSS09, Theorem 1], p. 5**, the Funk–Hecke theorem in space. -/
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

/-- **[BDeSS09, Theorem 1], p. 5**: `A_{m−1} = 2π^{(m−1)/2}/Γ((m − 1)/2)` is the area of `S^{m−2}`.
-/
theorem theorem_1_area (m : ℕ) :
    (sphereMeasure (m - 1)).real univ = 2 * √π ^ (m - 1) / Gamma (((m - 1 : ℕ) : ℝ) / 2) :=
  sphereMeasure_real_univ_eq_two_mul

/-- **[BDeSS09, §2], p. 5**: the Legendre polynomials are even or odd according to the parity of
`k`. -/
theorem section_2_legendre_parity (m k : ℕ) (t : ℝ) :
    (legendreSpace m k).eval (-t) = (-1) ^ k * (legendreSpace m k).eval t :=
  legendreSpace_eval_neg m k t

/-- **[BDeSS09, Corollary 1], p. 5**: the integral of Theorem 1 vanishes for `f` odd and `k` even,
or `f` even and `k` odd. -/
theorem corollary_1 {m : ℕ} (hm : 2 ≤ m) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun r => r ^ (m - 1) * g r) (Ioi 0)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) {k : ℕ} {p : MvPolynomial (Fin m) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule m k) {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1)
    (hpar : ((∀ t, f (-t) = -f t) ∧ Even k) ∨ ((∀ t, f (-t) = f t) ∧ Odd k)) :
    ∫ x : EuclideanSpace ℝ (Fin m), g ‖x‖ * f (⟪x, η⟫ / ‖x‖) *
        (MvPolynomial.eval (WithLp.ofLp x) p / ‖x‖ ^ k) = 0 :=
  integral_funkHecke_space_eq_zero hm hg hf hp hη hpar

/-! ### §3: the Fourier–Bessel transform -/

/-- **[BDeSS09, §3], p. 5**: the axial exponential function `𝓔(x₀, x) = exp(x₀) 𝓔(x)`,
`𝓔(x) = 2^{m/2−1} Γ(m/2) |x|^{1−m/2} (J_{m/2−1}(|x|) + x/|x| J_{m/2}(|x|))`, `x ≠ 0`. -/
theorem section_3_axial {n : ℕ} (hn : 1 ≤ n) (x₀ : ℝ) {x : EuclideanPoint n} (hx : x ≠ 0) :
    axialExponential n 0 (cliffordPolynomialRealize n 1) (x₀, x) =
      Real.exp x₀ • ((2 ^ ((n : ℝ) / 2 - 1) * Real.Gamma ((n : ℝ) / 2) *
        euclideanNorm x ^ (1 - (n : ℝ) / 2)) •
          (besselJ ((n : ℝ) / 2 - 1) (euclideanNorm x) • (1 : EuclideanCliffordAlgebra n) +
            (besselJ ((n : ℝ) / 2) (euclideanNorm x) / euclideanNorm x) •
              CliffordAlgebra.ι (euclideanQuadraticForm n) x)) :=
  axialExponential_zero_eq_besselJ hn x₀ hx

/-- **[BDeSS09, §3], p. 6**: `𝓔(x₀, x)` is left monogenic in `ℝ^{m+1}`, `(∂_{x₀} + ∂ₓ)𝓔 = 0`. -/
theorem section_3_axial_monogenic {n : ℕ} (hn : 1 ≤ n) :
    CKSmooth (axialExponential n 0 (cliffordPolynomialRealize n 1)) ∧
      smoothCKDirac (axialExponential n 0 (cliffordPolynomialRealize n 1)) = 0 :=
  smoothCKDirac_axialExponential hn ((mem_homogeneousMonogenicSubmodule _).1
    one_mem_homogeneousMonogenicSubmodule).1 ((mem_homogeneousMonogenicSubmodule _).1
      one_mem_homogeneousMonogenicSubmodule).2

/-- **[BDeSS09, (3)], p. 5**: `J_ν(z) = (z/2)^ν ∑_ℓ (iz/2)^{2ℓ}/(ℓ! Γ(ν + ℓ + 1))`, `z > 0`. -/
theorem equation_3 {ν z : ℝ} (hz : 0 < z) :
    (besselJ ν z : ℂ) = (((z / 2) ^ ν : ℝ) : ℂ) *
      ∑' l : ℕ, (Complex.I * z / 2) ^ (2 * l) / 
        ((l.factorial : ℂ) * (Real.Gamma (ν + l + 1) : ℂ)) :=
  besselJ_eq_rpow_mul_tsum_I hz

/-- **[BDeSS09, §3], p. 6**: the Bessel-exponential function
`𝓔(⟨x, ξ⟩, x ∧ ξ) = exp(⟨x, ξ⟩) 2^{(m−3)/2} Γ((m−1)/2) |x ∧ ξ|^{(3−m)/2} (J_{(m−3)/2}(|x ∧ ξ|)
+ (x ∧ ξ)/|x ∧ ξ| J_{(m−1)/2}(|x ∧ ξ|))`, where `|x ∧ ξ| > 0`. -/
theorem section_3_exponential {m : ℕ} (hm : 2 ≤ m) {x ξ : EuclideanSpace ℝ (Fin m)}
    (hw : 0 < wedgeNormSq x ξ) :
    fourierBesselExponential m x ξ = Real.exp ⟪x, ξ⟫ •
      cliffordC m ((2 ^ (((m : ℝ) - 3) / 2) * Real.Gamma (((m : ℝ) - 1) / 2) *
        √(wedgeNormSq x ξ) ^ ((3 - (m : ℝ)) / 2)) •
          (besselJ (((m : ℝ) - 3) / 2) √(wedgeNormSq x ξ) • 1 +
            (besselJ (((m : ℝ) - 1) / 2) √(wedgeNormSq x ξ) / √(wedgeNormSq x ξ)) •
                euclideanWedge x ξ)) :=
  fourierBesselExponential_besselJ hm hw

/-- **[BDeSS09, (4)], p. 6**: `∂ₓ[𝓔(⟨x, ξ⟩, x ∧ ξ)] = [𝓔(⟨x, ξ⟩, x ∧ ξ)]∂_ξ = 0`. -/
theorem equation_4 {m : ℕ} (hm : 2 ≤ m) (x ξ : EuclideanSpace ℝ (Fin m)) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun y => fourierBesselExponential m y ξ) x (unitVec j)) = 0 ∧
      ∑ j, cliffordCoordMul (fderiv ℝ (fun η => fourierBesselExponential m x η) ξ (unitVec j))
        (cliffordC m (euclideanCliffordGenerator j)) = 0 :=
  ⟨sum_cliffordMulC_fderiv_fourierBesselExponential_left hm ξ x,
    sum_cliffordCoordMul_fderiv_fourierBesselExponential_right hm x ξ⟩

/-- **[BDeSS09, (5)], p. 6**: `∂ₓ[x ∧ ξ] = (1 − m)ξ`. -/
theorem equation_5 {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => cliffordC m (euclideanWedge y ξ))
          x (unitVec j)) =
      cliffordC m ((1 - (m : ℝ)) • euclideanVec ξ) :=
  sum_cliffordMulC_fderiv_euclideanWedge ξ x

/-- **[BDeSS09, (5)], p. 6**: `∂ₓ[xξ] = ∑ⱼ eⱼ eⱼ ξ = −mξ`. -/
theorem equation_5_vec {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) :
    ∑ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
        (euclideanVec (EuclideanSpace.single j (1 : ℝ)) * euclideanVec ξ) =
      (-(m : ℝ)) • euclideanVec ξ :=
  sum_euclideanVec_single_mul_single_mul ξ

/-- **[BDeSS09, (5)], p. 6**: `∂ₓ⟨x, ξ⟩ = ∑ⱼ ξⱼ eⱼ = ξ`. -/
theorem equation_5_inner {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m)) :
    ∑ j, ⟪EuclideanSpace.single j (1 : ℝ), ξ⟫ • euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      euclideanVec ξ :=
  sum_inner_single_smul_euclideanVec ξ

/-- **[BDeSS09, §3], p. 6**: `∂ₓ[|x ∧ ξ|²] = ∂ₓ[|x|²|ξ|² − ⟨x, ξ⟩²] = 2x|ξ|² − 2⟨x, ξ⟩ξ
= −2ξ(ξx + ⟨x, ξ⟩) = −2ξ(ξ ∧ x) = 2ξ(x ∧ ξ)`. -/
theorem section_3_wedgeNormSq {m : ℕ} (ξ x : EuclideanSpace ℝ (Fin m)) :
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

/-- **[BDeSS09, (6)], p. 6**: `∂ₓ[|x ∧ ξ|²] = 2|x ∧ ξ| ∂ₓ[|x ∧ ξ|]` and
`∂ₓ[|x ∧ ξ|] = ξ(x ∧ ξ)/|x ∧ ξ|`, where `|x ∧ ξ| > 0`. -/
theorem equation_6 {m : ℕ} {ξ x : EuclideanSpace ℝ (Fin m)} (hw : 0 < wedgeNormSq x ξ) :
    ∑ j, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => wedgeNormSq y ξ) x (unitVec j) •
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      (2 * wedgeNorm x ξ) • ∑ j, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => wedgeNorm y ξ)
        x (unitVec j) •
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) ∧
    ∑ j, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => wedgeNorm y ξ) x (unitVec j) •
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      (wedgeNorm x ξ)⁻¹ • (euclideanVec ξ * euclideanWedge x ξ) :=
  sum_fderiv_wedgeNorm_smul hw

/-- **[BDeSS09, §3], p. 6**, the computation of `∂ₓ` of the Bessel-exponential function in Bessel
functions, where `|x ∧ ξ| > 0`. -/
theorem section_3_computation {m : ℕ} (hm : 2 ≤ m) {ξ x : EuclideanSpace ℝ (Fin m)}
    (hw : 0 < wedgeNormSq x ξ) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (besselExponentialForm m ξ) x (unitVec j)) =
      Real.exp ⟪x, ξ⟫ • cliffordC m (euclideanVec ξ * (
        (√(wedgeNormSq x ξ) ^ ((3 - (m : ℝ)) / 2) * besselJ (((m : ℝ) - 3) / 2) √(wedgeNormSq x ξ))
          • 1 +
        (√(wedgeNormSq x ξ) ^ ((1 - (m : ℝ)) / 2) * besselJ (((m : ℝ) - 1) / 2) √(wedgeNormSq x ξ))
          •
          euclideanWedge x ξ +
        ((3 - (m : ℝ)) / 2 * √(wedgeNormSq x ξ) ^ ((-1 - (m : ℝ)) / 2) *
          besselJ (((m : ℝ) - 3) / 2) √(wedgeNormSq x ξ)) • euclideanWedge x ξ +
        (√(wedgeNormSq x ξ) ^ ((1 - (m : ℝ)) / 2) *
          deriv (besselJ (((m : ℝ) - 3) / 2)) √(wedgeNormSq x ξ)) • euclideanWedge x ξ -
        (√(wedgeNormSq x ξ) ^ ((3 - (m : ℝ)) / 2) *
          deriv (besselJ (((m : ℝ) - 1) / 2)) √(wedgeNormSq x ξ)) • 1 +
        ((1 - (m : ℝ)) / 2 * √(wedgeNormSq x ξ) ^ ((1 - (m : ℝ)) / 2) *
          besselJ (((m : ℝ) - 1) / 2) √(wedgeNormSq x ξ)) • 1)) :=
  (sum_cliffordMulC_fderiv_besselExponentialForm hm hw).1

/-- **[BDeSS09, §3], p. 7**: "indeed yields": `∂ₓ[exp(⟨x, ξ⟩)(|x ∧ ξ|^{(3−m)/2} J_{(m−3)/2}(|x ∧ ξ|)
+ (x ∧ ξ)|x ∧ ξ|^{(1−m)/2} J_{(m−1)/2}(|x ∧ ξ|))] = 0`, where `|x ∧ ξ| > 0`. -/
theorem section_3_computation_zero {m : ℕ} (hm : 2 ≤ m) {ξ x : EuclideanSpace ℝ (Fin m)}
    (hw : 0 < wedgeNormSq x ξ) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (besselExponentialForm m ξ) x (unitVec j)) = 0 :=
  (sum_cliffordMulC_fderiv_besselExponentialForm hm hw).2

/-- **[BDeSS09, §3], p. 6**, the recurrence relation `J_ν′(z) = −J_{ν+1}(z) + (ν/z)J_ν(z)`, `ν >
−1`, `z > 0`. -/
theorem section_3_recurrence {ν z : ℝ} (hν : -1 < ν) (hz : 0 < z) :
    HasDerivAt (besselJ ν) (-besselJ (ν + 1) z + ν / z * besselJ ν z) z :=
  hasDerivAt_besselJ_succ hν hz

/-- **[BDeSS09, §3], p. 6**, the recurrence relation `zJ_ν′(z) = zJ_{ν−1}(z) − νJ_ν(z)`, in the form
`J_ν′(z) = J_{ν−1}(z) − (ν/z)J_ν(z)`, `ν > 0`, `z > 0`. -/
theorem section_3_recurrence' {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) :
    HasDerivAt (besselJ ν) (besselJ (ν - 1) z - ν / z * besselJ ν z) z :=
  hasDerivAt_besselJ hν hz

/-- **[BDeSS09, §3], p. 7**: `[𝓔(⟨x, ξ⟩, x ∧ ξ)]∂ₓ = 2 𝓔(⟨x, ξ⟩, x ∧ ξ) ξ`. -/
theorem section_3_right_dirac {m : ℕ} (hm : 2 ≤ m) (ξ x : EuclideanSpace ℝ (Fin m)) :
    ∑ j, cliffordCoordMul (fderiv ℝ (fun y => fourierBesselExponential m y ξ) x (unitVec j))
        (cliffordC m (euclideanCliffordGenerator j)) =
      (2 : ℝ) • cliffordCoordMul (fourierBesselExponential m x ξ) (cliffordC m (euclideanVec ξ)) :=
  sum_cliffordCoordMul_fderiv_fourierBesselExponential_left hm ξ x

/-- **[BDeSS09, (7)], p. 7**: `∂_ξ[𝓔(⟨x, ξ⟩, x ∧ ξ)] = 2x 𝓔(⟨x, ξ⟩, x ∧ ξ)`. -/
theorem equation_7 {m : ℕ} (hm : 2 ≤ m) (x ξ : EuclideanSpace ℝ (Fin m)) :
    ∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun η => fourierBesselExponential m x η) ξ (unitVec j)) =
      (2 : ℝ) • cliffordMulC (euclideanVec x) (fourierBesselExponential m x ξ) :=
  sum_cliffordMulC_fderiv_fourierBesselExponential_right hm x ξ

/-- **[BDeSS09, Definition 1], p. 7**: the Fourier–Bessel kernel is the Bessel-exponential function
with the factor `exp(⟨x, ξ⟩)` left out. -/
theorem definition_1_exponential {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBesselExponential m x ξ = Real.exp ⟪x, ξ⟫ • fourierBesselKernel m (x, ξ) :=
  rfl

/-- **[BDeSS09, Definition 1], p. 7**: the Fourier–Bessel kernel `J(x ∧ ξ) = 2^{(m−3)/2} Γ((m−1)/2)
|x ∧ ξ|^{(3−m)/2} (J_{(m−3)/2}(|x ∧ ξ|) + (x ∧ ξ)/|x ∧ ξ| J_{(m−1)/2}(|x ∧ ξ|))`, where `|x ∧ ξ| >
0`. -/
theorem definition_1 (hm : 2 ≤ m) {x ξ : EuclideanSpace ℝ (Fin m)} (hw : 0 < wedgeNormSq x ξ) :
    fourierBesselKernel m (x, ξ) =
      cliffordC m ((2 ^ (((m : ℝ) - 3) / 2) * Gamma (((m : ℝ) - 1) / 2) *
        √(wedgeNormSq x ξ) ^ ((3 - (m : ℝ)) / 2)) •
          (besselJ (((m : ℝ) - 3) / 2) √(wedgeNormSq x ξ) • 1 +
            (besselJ (((m : ℝ) - 1) / 2) √(wedgeNormSq x ξ) / √(wedgeNormSq x ξ)) •
                euclideanWedge x ξ)) :=
  fourierBesselKernel_besselJ hm hw

/-- **[BDeSS09, Definition 1], p. 7**: `𝓕_bes[f](ξ) = (2π)^{−m/2} ∫ J(x ∧ ξ) f(x) dV(x)`. -/
theorem definition_1_transform (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBessel m f ξ = ((2 * π) ^ (-((m : ℝ) / 2)) : ℝ) •
      ∫ x, cliffordCoordMul (fourierBesselKernel m (x, ξ)) (f x) :=
  rfl

/-! ### §4.1: the Fourier–Bessel kernel -/

/-- **[BDeSS09, Property 1, (8)], p. 7**: `J(x ∧ ξ) = Γ((m−1)/2) ∑_ℓ (−1)^ℓ/(ℓ! Γ((m−1)/2 + ℓ))
(|x ∧ ξ|/2)^{2ℓ} (1 + (x ∧ ξ)/(m − 1 + 2ℓ))`. -/
theorem property_1 {m : ℕ} (hm : 2 ≤ m) (x ξ : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun l : ℕ => cliffordC m ((Real.Gamma (((m : ℝ) - 1) / 2) * (-1) ^ l /
        ((l.factorial : ℝ) * Real.Gamma (((m : ℝ) - 1) / 2 + l)) * (√(wedgeNormSq x ξ) / 2) ^ (2 *
          l)) •
          (1 + ((m : ℝ) - 1 + 2 * l)⁻¹ • euclideanWedge x ξ)))
      (fourierBesselKernel m (x, ξ)) :=
  hasSum_fourierBesselKernel hm x ξ

/-- **[BDeSS09, Property 2], p. 7**: `J(x ∧ ξ) = K₁ + (x ∧ ξ) K₂` with `K₁`, `K₂` scalar functions
of `|x ∧ ξ|²`, a parabivector. -/
theorem property_2 {m : ℕ} :
    ∃ K₁ K₂ : ℝ → ℝ, ∀ x ξ : EuclideanSpace ℝ (Fin m), fourierBesselKernel m (x, ξ) =
      cliffordC m (K₁ (wedgeNormSq x ξ) • 1 + K₂ (wedgeNormSq x ξ) • euclideanWedge x ξ) :=
  fourierBesselKernel_parabivector

/-- **[BDeSS09, Property 2], p. 7**: the cylindrical kernel `exp(x ∧ ξ) = cos(|x ∧ ξ|)
+ (x ∧ ξ) sinc(|x ∧ ξ|)`. -/
theorem property_2_cylindrical {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    cylKernelR x ξ = Real.cos (wedgeNorm x ξ) • (1 : EuclideanCliffordAlgebra m) +
      Real.sinc (wedgeNorm x ξ) • euclideanWedge x ξ :=
  cylKernelR_eq_cos_sinc x ξ

/-- **[BDeSS09, Property 3], p. 8**: `(Δₓ + |ξ|²)[J(x ∧ ξ)] = 0`. -/
theorem property_3_x {m : ℕ} (hm : 2 ≤ m) (ξ x : EuclideanSpace ℝ (Fin m)) :
    (smoothDiracWeylC m).laplacian (besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ) x +
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ x = 0 :=
  laplacian_fourierBesselKernelSmooth hm ξ x

/-- **[BDeSS09, Property 3], p. 8**: `(Δ_ξ + |x|²)[J(x ∧ ξ)] = 0`. -/
theorem property_3_ξ {m : ℕ} (hm : 2 ≤ m) (x ξ : EuclideanSpace ℝ (Fin m)) :
    (smoothDiracWeylC m).laplacian (besselWedgeKernelSmoothRight (fourierBesselIndex_ge hm) x) ξ +
      ((‖x‖ ^ 2 : ℝ) : ℂ) • besselWedgeKernelSmoothRight (fourierBesselIndex_ge hm) x ξ = 0 :=
  laplacian_fourierBesselKernelSmoothRight hm x ξ

/-- **[BDeSS09, Property 3], the proof, p. 8**: `(ξ + ∂ₓ)[J(x ∧ ξ)] = 0`. -/
theorem property_3_proof {m : ℕ} (hm : 2 ≤ m) (ξ x : EuclideanSpace ℝ (Fin m)) :
    (smoothDiracWeylC m).dirac (besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ) x =
      -cliffordC m (euclideanVec ξ * fourierBesselKernelR x ξ) :=
  smoothDiracWeylC_dirac_fourierBesselKernelSmooth hm ξ x

/-- **[BDeSS09, Property 3], the proof, p. 8**: `⟨ξ, ∂ₓ⟩[x ∧ ξ] = 0` and `⟨ξ, ∂ₓ⟩[|x ∧ ξ|²] = 0`. -/
theorem property_3_since {m : ℕ} (ξ x : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => cliffordC m (euclideanWedge y ξ)) x ξ = 0 ∧
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin m) => wedgeNormSq y ξ) x ξ = 0 :=
  ⟨fderiv_cliffordC_euclideanWedge_left_self ξ x, fderiv_wedgeNormSq_left_self ξ x⟩

/-- **[BDeSS09, Remark 1.1], p. 8**: `(Δₓ + |ξ|²)[exp(−i⟨x, ξ⟩)] = 0`. -/
theorem remark_1_1 {m : ℕ} (ξ x : EuclideanSpace ℝ (Fin m)) :
    (smoothDiracWeylC m).laplacian (planeWaveSmooth ξ) x +
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • planeWaveSmooth ξ x = 0 :=
  laplacian_planeWaveSmooth ξ x

/-- **[BDeSS09, Remark 1.1], p. 8**: the cylindrical kernel `exp(x ∧ ξ) = K_{−1/2}(x ∧ ξ)`
(`besselWedgeKernelSmooth_neg_half_apply`) does not satisfy the Helmholtz equation, `m ≥ 3`,
`ξ ≠ 0`. -/
theorem remark_1_1_cylindrical {m : ℕ} (hm : 3 ≤ m) {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) :
    (smoothDiracWeylC m).laplacian (besselWedgeKernelSmooth (ν := -1 / 2) le_rfl ξ) 0 +
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • besselWedgeKernelSmooth (ν := -1 / 2) le_rfl ξ 0 ≠ 0 :=
  laplacian_cylKernelSmooth_zero_ne hm hξ

/-- **[BDeSS09, Remark 1.1], p. 8**: the smooth function of `remark_1_1_cylindrical` is
`x ↦ exp(x ∧ ξ)`. -/
theorem remark_1_1_cylindrical_kernel {m : ℕ} (ξ x : EuclideanSpace ℝ (Fin m)) :
    besselWedgeKernelSmooth (m := m) (ν := -1 / 2) le_rfl ξ x = cliffordC m (cylKernelR x ξ) :=
  besselWedgeKernelSmooth_neg_half_apply ξ x

/-- **[BDeSS09, Remark 1.2], p. 8**: `(−(ξ ∧ ∂ₓ) + |ξ|²)[J(x ∧ ξ)] = 0`. -/
theorem remark_1_2 {m : ℕ} (hm : 2 ≤ m) (ξ x : EuclideanSpace ℝ (Fin m)) :
    -∑ j, cliffordMulC (euclideanWedge ξ (EuclideanSpace.single j (1 : ℝ)))
        (fderiv ℝ (besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ) x (unitVec j)) +
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ x = 0 :=
  refined_fourierBesselKernelSmooth hm ξ x

/-- **[BDeSS09, Remark 1.2], p. 8**: `x = x_∥ + x_⊥ = ⟨x, ξ⟩/|ξ|² ξ − (x ∧ ξ)/|ξ|² ξ`. -/
theorem remark_1_2_decomposition {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0)
    (x : EuclideanSpace ℝ (Fin m)) :
    euclideanVec x = (⟪x, ξ⟫ / ‖ξ‖ ^ 2) • euclideanVec ξ -
      (‖ξ‖ ^ 2)⁻¹ • (euclideanWedge x ξ * euclideanVec ξ) :=
  euclideanVec_eq_parallel_sub_perp hξ x

/-- **[BDeSS09, Remark 1.2], p. 8**: `∂ₓ = ⟨∂ₓ, ξ⟩/|ξ|² ξ − (∂ₓ ∧ ξ)/|ξ|² ξ`. -/
theorem remark_1_2_dirac {m : ℕ} {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0)
    (g : cliffordSmoothFun m) (x : EuclideanSpace ℝ (Fin m)) :
    (smoothDiracWeylC m).dirac g x =
      ((‖ξ‖ ^ 2)⁻¹ : ℝ) • cliffordMulC (euclideanVec ξ) (fderiv ℝ g x ξ) -
        ((‖ξ‖ ^ 2)⁻¹ : ℝ) • ∑ j, cliffordMulC
          (euclideanWedge (EuclideanSpace.single j (1 : ℝ)) ξ * euclideanVec ξ)
            (fderiv ℝ g x (unitVec j)) :=
  smoothDiracWeylC_dirac_eq_parallel_sub_perp hξ g x

/-- **[BDeSS09, Remark 1.2], p. 8**: `∂ₓ_∥[J(x ∧ ξ)] = 0`: the derivative along `ξ` vanishes. -/
theorem remark_1_2_parallel {m : ℕ} (hm : 2 ≤ m) (ξ x : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ) x ξ = 0 :=
  fderiv_besselWedgeKernelSmooth_self (fourierBesselIndex_ge hm) ξ x

/-- **[BDeSS09, Remark 1.2], p. 8**: `(ξ − ξ/|ξ|² (ξ ∧ ∂ₓ))[J(x ∧ ξ)] = 0`. -/
theorem remark_1_2_perp {m : ℕ} (hm : 2 ≤ m) {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0)
    (x : EuclideanSpace ℝ (Fin m)) :
    cliffordMulC (euclideanVec ξ) (besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ x) -
      ((‖ξ‖ ^ 2)⁻¹ : ℝ) • cliffordMulC (euclideanVec ξ) (∑ j, cliffordMulC
        (euclideanWedge ξ (EuclideanSpace.single j (1 : ℝ)))
          (fderiv ℝ (besselWedgeKernelSmooth (fourierBesselIndex_ge hm) ξ) x (unitVec j))) = 0 :=
  refined_fourierBesselKernelSmooth' hm hξ x

/-- **[BDeSS09, Property 4], p. 9**: `(J(x ∧ ξ))† = J(ξ ∧ x) = J(x ∧ (−ξ))`. -/
theorem property_4 {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    cliffordDagger m (fourierBesselKernel m (x, ξ)) = fourierBesselKernel m (ξ, x) ∧
      fourierBesselKernel m (ξ, x) = fourierBesselKernel m (x, -ξ) :=
  cliffordDagger_fourierBesselKernel x ξ

/-- **[BDeSS09, Property 4], the proof, p. 9**: `(x ∧ ξ)† = ξ ∧ x`. -/
theorem property_4_proof {m : ℕ} (x ξ : EuclideanSpace ℝ (Fin m)) :
    cliffordDagger m (cliffordC m (euclideanWedge x ξ)) = cliffordC m (euclideanWedge ξ x) :=
  cliffordDagger_cliffordC_euclideanWedge x ξ

/-- **[BDeSS09, Property 5], p. 9**: for `x` parallel to `ξ`, `J(x ∧ ξ) = 1`. -/
theorem property_5 {m : ℕ} (hm : 2 ≤ m) {x ξ : EuclideanSpace ℝ (Fin m)}
    (h : (∃ t : ℝ, x = t • ξ) ∨ ∃ t : ℝ, ξ = t • x) :
    fourierBesselKernel m (x, ξ) = cliffordC m 1 :=
  fourierBesselKernel_of_parallel hm h

/-! ### §4.2: the Fourier–Bessel transform -/

/-- **[BDeSS09, Proposition 1], p. 9**: for `m = 2`,
`𝓕_bes[f](ξ) = 𝓕_cyl[f](ξ) = 𝓕_{𝓗^−}[f](ξ) = 𝓕_{𝓗^+}[f](−ξ)`. -/
theorem proposition_1 (f : EuclideanSpace ℝ (Fin 2) → CliffordCoordVec 2)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    fourierBessel 2 f ξ = cylFourier 2 f ξ ∧ cylFourier 2 f ξ = planeCliffordFourier (-1) f ξ ∧
      planeCliffordFourier (-1) f ξ = planeCliffordFourier 1 f (-ξ) :=
  fourierBessel_two_eq f ξ

/-- **[BDeSS09, Proposition 1], the proof, p. 9**: `J_{1/2}(z) = (πz/2)^{−1/2} sin z`. -/
theorem proposition_1_half {z : ℝ} (hz : 0 < z) :
    besselJ (1 / 2) z = (π * z / 2) ^ (-1 / 2 : ℝ) * Real.sin z :=
  besselJ_half hz

/-- **[BDeSS09, Proposition 1], the proof, p. 9**: `J_{−1/2}(z) = (πz/2)^{−1/2} cos z`. -/
theorem proposition_1_neg_half {z : ℝ} (hz : 0 < z) :
    besselJ (-1 / 2) z = (π * z / 2) ^ (-1 / 2 : ℝ) * Real.cos z :=
  besselJ_neg_half hz

/-- **[BDeSS09, Proposition 1], the proof, p. 9**: for `m = 2`,
`J(x ∧ ξ) = √(π/2)|x ∧ ξ|^{1/2} (J_{−1/2}(|x ∧ ξ|) + (x ∧ ξ)/|x ∧ ξ| J_{1/2}(|x ∧ ξ|))`. -/
theorem proposition_1_kernel {x ξ : EuclideanSpace ℝ (Fin 2)} (hw : 0 < wedgeNormSq x ξ) :
    fourierBesselKernel 2 (x, ξ) = cliffordC 2 ((√(π / 2) * √(wedgeNormSq x ξ) ^ (1 / 2 : ℝ)) •
      (besselJ (-1 / 2) √(wedgeNormSq x ξ) • 1 +
        (besselJ (1 / 2) √(wedgeNormSq x ξ) / √(wedgeNormSq x ξ)) • euclideanWedge x ξ)) :=
  fourierBesselKernel_two_besselJ hw

/-- **[BDeSS09, Proposition 1], the proof, p. 9**: for `m = 2`, `J(x ∧ ξ) = cos|x ∧ ξ|
+ (x ∧ ξ)/|x ∧ ξ| sin|x ∧ ξ| = exp(x ∧ ξ)`. -/
theorem proposition_1_kernel_exp {x ξ : EuclideanSpace ℝ (Fin 2)} (hw : 0 < wedgeNormSq x ξ) :
    fourierBesselKernel 2 (x, ξ) = cliffordC 2 (Real.cos √(wedgeNormSq x ξ) • 1 +
      (Real.sin √(wedgeNormSq x ξ) / √(wedgeNormSq x ξ)) • euclideanWedge x ξ) ∧
    cliffordC 2 (Real.cos √(wedgeNormSq x ξ) • 1 +
      (Real.sin √(wedgeNormSq x ξ) / √(wedgeNormSq x ξ)) • euclideanWedge x ξ) =
        cliffordC 2 (cylKernelR x ξ) :=
  fourierBesselKernel_two_cos_sin hw

/-- **[BDeSS09, Proposition 2 (i)], p. 9**, the linearity: `𝓕_bes[fλ + gμ] = 𝓕_bes[f]λ + 𝓕_bes[g]μ`,
`λ, μ ∈ ℂ_m`. -/
theorem proposition_2_i {m : ℕ} (hm : 2 ≤ m) (f g : CliffordSchwartz m) 
    (lam mu : CliffordCoordVec m) (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBessel m (fun x => cliffordCoordMul (f x) lam + cliffordCoordMul (g x) mu) ξ =
      cliffordCoordMul (fourierBessel m f ξ) lam + cliffordCoordMul (fourierBessel m g ξ) mu :=
  fourierBessel_add_mul_right hm f g lam mu ξ

/-- **[BDeSS09, Proposition 2 (ii)], p. 9**, the reflection: `𝓕_bes[f(−x)](ξ) = 𝓕_bes[f](−ξ)`. -/
theorem proposition_2_ii {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBessel m (fun x => f (-x)) ξ = fourierBessel m f (-ξ) :=
  fourierBessel_comp_neg f ξ

/-- **[BDeSS09, Proposition 2 (iii)], p. 10**, the Hermitean conjugation:
`(𝓕_bes[f](ξ))† = (2π)^{−m/2} ∫ f†(x) J(ξ ∧ x) dV(x)`. -/
theorem proposition_2_iii {m : ℕ} (hm : 2 ≤ m) (f : CliffordSchwartz m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    cliffordDagger m (fourierBessel m f ξ) = fourierBesselConst m •
      ∫ x, cliffordCoordMul (cliffordDagger m (f x)) (fourierBesselKernel m (ξ, x)) :=
  cliffordDagger_fourierBessel hm f ξ

/-- **[BDeSS09, Proposition 2 (iv)], p. 10**, the change of scale:
`𝓕_bes[f(ax)](ξ) = a^{−m} 𝓕_bes[f](ξ/a)`, `a > 0`. -/
theorem proposition_2_iv {m : ℕ} {a : ℝ} (ha : 0 < a) 
    (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBessel m (fun x => f (a • x)) ξ = (a ^ m)⁻¹ • fourierBessel m f (a⁻¹ • ξ) :=
  fourierBessel_comp_smul ha f ξ

/-- **[BDeSS09, Proposition 2 (v)], p. 10**, the differentiation rule:
`𝓕_bes[∂ₓ f](ξ) = −ξ 𝓕_bes[f](−ξ)`. -/
theorem proposition_2_v {m : ℕ} (hm : 2 ≤ m) (f : CliffordSchwartz m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBessel m ((schwartzDiracWeyl m).dirac f) ξ =
      -cliffordMulC (euclideanVec ξ) (fourierBessel m f (-ξ)) :=
  fourierBessel_dirac hm f ξ

/-- **[BDeSS09, Proposition 2 (vi)], p. 10**, the multiplication rule:
`𝓕_bes[x f](ξ) = −∂_ξ[𝓕_bes[f](−ξ)]`. -/
theorem proposition_2_vi {m : ℕ} (hm : 2 ≤ m) (f : CliffordSchwartz m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBessel m ((schwartzDiracWeyl m).pos f) ξ =
      -(smoothDiracWeylC m).dirac (smoothReflectC (fourierBesselC hm f)) ξ :=
  fourierBessel_pos hm f ξ

/-- **[BDeSS09, Proposition 2 (vii)], p. 10**, the transfer formula:
`∫ (𝓕_bes[f](ξ))† g(ξ) dV(ξ) = ∫ f†(ξ) 𝓕_bes[g](ξ) dV(ξ)`. -/
theorem proposition_2_vii {m : ℕ} (hm : 2 ≤ m) (f g : CliffordSchwartz m) :
    ∫ ξ, cliffordCoordMul (cliffordDagger m (fourierBessel m f ξ)) (g ξ) =
      ∫ ξ, cliffordCoordMul (cliffordDagger m (f ξ)) (fourierBessel m g ξ) :=
  integral_dagger_fourierBessel_mul hm f g

/-- **[BDeSS09, Proposition 2 (viii)], p. 10**, the rotation rule: for `s ∈ Spin(m)`,
`𝓕_bes[f(s x s̄)](ξ) = s̄ 𝓕_bes[s f(x)](s ξ s̄) = s̄ 𝓕_bes[s f(x) s̄](s ξ s̄) s`. -/
theorem proposition_2_viii {m : ℕ} (s : spinGroup (euclideanQuadraticForm m))
    (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBessel m (fun x => f (spinSandwich s x)) ξ =
      cliffordMulC (star (s : EuclideanCliffordAlgebra m))
        (fourierBessel m (fun x => cliffordMulC (s : EuclideanCliffordAlgebra m) (f x))
          (spinSandwich s ξ)) ∧
    cliffordMulC (star (s : EuclideanCliffordAlgebra m))
        (fourierBessel m (fun x => cliffordMulC (s : EuclideanCliffordAlgebra m) (f x))
          (spinSandwich s ξ)) =
      cliffordMulRightC (s : EuclideanCliffordAlgebra m) (cliffordMulC (star (s :
        EuclideanCliffordAlgebra m))
        (fourierBessel m (fun x => cliffordMulRightC (star (s : EuclideanCliffordAlgebra m))
          (cliffordMulC (s : EuclideanCliffordAlgebra m) (f x))) (spinSandwich s ξ))) :=
  fourierBessel_comp_spinSandwich s f ξ

/-- **[BDeSS09, Proposition 2 (viii)]**: `spinSandwich s x` is the vector `s x s̄`. -/
theorem proposition_2_viii_sandwich {m : ℕ} (s : spinGroup (euclideanQuadraticForm m))
    (x : EuclideanSpace ℝ (Fin m)) :
    euclideanVec (spinSandwich s x) =
      (s : EuclideanCliffordAlgebra m) * euclideanVec x * star (s : EuclideanCliffordAlgebra m) :=
  euclideanVec_spinSandwich s x

/-- **[BDeSS09, Proposition 2 (v)], the proof, p. 10**, by the Clifford–Stokes theorem:
`𝓕_bes[∂ₓ f](ξ) = −(2π)^{−m/2} ∫ [J(x ∧ ξ)]∂ₓ f(x) dV(x)`. -/
theorem proposition_2_v_stokes {m : ℕ} (hm : 2 ≤ m) (f : CliffordSchwartz m)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBessel m ((schwartzDiracWeyl m).dirac f) ξ = -(fourierBesselConst m •
      ∫ x, cliffordCoordMul (cliffordC m (∑ j, fourierBesselKernelDerivR x ξ
        (EuclideanSpace.single j (1 : ℝ)) 0 * euclideanCliffordGenerator j)) (f x)) :=
  fourierBessel_dirac_eq_neg_integral hm f ξ

/-- **[BDeSS09, Proposition 2 (v)], the proof, p. 10**: `[J(x ∧ ξ)]∂ₓ = J(x ∧ ξ) ξ = ξ J(ξ ∧ x)
= ξ J(x ∧ (−ξ))`. -/
theorem proposition_2_v_kernel {m : ℕ} (hm : 2 ≤ m) (ξ x : EuclideanSpace ℝ (Fin m)) :
    ∑ j, cliffordCoordMul (fderiv ℝ (fun y => fourierBesselKernel m (y, ξ)) x (unitVec j))
        (cliffordC m (euclideanCliffordGenerator j)) =
      cliffordC m (fourierBesselKernelR x ξ * euclideanVec ξ) ∧
    cliffordC m (fourierBesselKernelR x ξ * euclideanVec ξ) =
      cliffordC m (euclideanVec ξ * fourierBesselKernelR ξ x) ∧
    cliffordC m (euclideanVec ξ * fourierBesselKernelR ξ x) =
      cliffordC m (euclideanVec ξ * fourierBesselKernelR x (-ξ)) :=
  sum_cliffordCoordMul_fderiv_fourierBesselKernel_left hm ξ x

/-- **[BDeSS09, Proposition 2 (vi)], the proof, p. 11**: `J(x ∧ ξ) x = −∂_ξ[J(x ∧ (−ξ))]`. -/
theorem proposition_2_vi_kernel {m : ℕ} (hm : 2 ≤ m) (x ξ : EuclideanSpace ℝ (Fin m)) :
    cliffordC m (fourierBesselKernelR x ξ * euclideanVec x) =
      -∑ j, cliffordMulC (euclideanCliffordGenerator j)
        (fderiv ℝ (fun η => fourierBesselKernel m (x, -η)) ξ (unitVec j)) :=
  sum_cliffordMulC_fderiv_fourierBesselKernel_neg hm x ξ

/-- **[BDeSS09, Proposition 2 (viii)], the proof, p. 11**: with `x = s̄ u s`,
`x ∧ ξ = s̄ (u ∧ s ξ s̄) s`. -/
theorem proposition_2_viii_wedge {m : ℕ} (s : spinGroup (euclideanQuadraticForm m))
    (u ξ : EuclideanSpace ℝ (Fin m)) :
    euclideanWedge ((spinSandwich s).symm u) ξ =
      star (s : EuclideanCliffordAlgebra m) * euclideanWedge u (spinSandwich s ξ) * s :=
  euclideanWedge_spinSandwich_symm s u ξ

/-- **[BDeSS09, Proposition 2 (viii)], the proof, p. 11**: `(s̄ (x ∧ t) s)^ℓ = s̄ (x ∧ t)^ℓ s`. -/
theorem proposition_2_viii_pow {m : ℕ} (s : spinGroup (euclideanQuadraticForm m))
    (a : EuclideanCliffordAlgebra m) (l : ℕ) :
    (star (s : EuclideanCliffordAlgebra m) * a * s) ^ l =
      star (s : EuclideanCliffordAlgebra m) * a ^ l * s :=
  star_mul_pow_mul s a l

/-- **[BDeSS09, Proposition 2 (viii)], the proof, p. 11**: `J(s̄ u s ∧ ξ) = s̄ J(u ∧ s ξ s̄) s`. -/
theorem proposition_2_viii_kernel {m : ℕ} (s : spinGroup (euclideanQuadraticForm m))
    (u ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBesselKernelR ((spinSandwich s).symm u) ξ =
      star (s : EuclideanCliffordAlgebra m) * fourierBesselKernelR u (spinSandwich s ξ) * s :=
  fourierBesselKernelR_spinSandwich_symm s u ξ

/-! ### §5: the Fourier–Bessel spectrum of the generalized Clifford–Hermite functions -/

/-- **[BDeSS09, §5.1], p. 12**: the basis element `φ_{2p,k,j}` is, up to constants, `H_{2p,k}(√2x)
P_k(x) exp(−|x|²/2)`; its Hermite polynomial is `2ᵖ p! L_p^{m/2+k−1}(|x|²)`. -/
theorem section_5_1_basis {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m (2 * p) P x = ((√2 ^ k : ℝ) : ℂ) •
      gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P x :=
  cliffordHermiteFunction_two_mul_eq hP p x

/-- **[BDeSS09, §5.2], p. 15**: the basis element `φ_{2p+1,k,j}` is, up to constants,
`H_{2p+1,k}(√2x) P_k(x) exp(−|x|²/2)`. -/
theorem section_5_2_basis {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m (2 * p + 1) P x = ((√2 ^ (k + 1) : ℝ) : ℂ) •
      gaussRadialVecMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k) p) P x :=
  cliffordHermiteFunction_two_mul_add_one_eq hP p x

/-- **[BDeSS09, §5.1.1], p. 12**: `𝓕_bes[2ᵖ p! L_p^{m/2+k−1}(r²) exp(−r²/2) P_k(x)](ξ)` is a
multiple of `2ᵖ p! L_p^{m/2+k−1}(|ξ|²) exp(−|ξ|²/2) P_k(ξ)`: the generalized Clifford–Hermite
functions are eigenfunctions of the Fourier–Bessel transform. -/
theorem section_5_eigen {m : ℕ} (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      ((fourierBesselEigenBase m k * (-1) ^ p : ℝ) : ℂ) •
        gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P ξ :=
  fourierBessel_gaussRadialMonogenic_hermiteLaguerre hm hP p ξ

/-- **[BDeSS09, §5.1.1], p. 12**, the spherical co-ordinates `ξ = ρη`:
`2ᵖ p! L_p^{α}(ρ²) exp(−ρ²/2) P_k(ρη) = 2ᵖ p! L_p^{α}(ρ²) exp(−ρ²/2) ρᵏ P_k(η)`, `|η| = 1`. -/
theorem section_5_1_polar {m k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (α : ℝ) (p : ℕ) {η : EuclideanSpace ℝ (Fin m)}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    gaussRadialMonogenic (hermiteLaguerre α p) P (ρ • η) =
      (2 ^ p * (p ! : ℝ) * (generalizedLaguerre α p).eval (ρ ^ 2) * Real.exp (-ρ ^ 2 / 2) * ρ ^ k) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  gaussRadialMonogenic_hermiteLaguerre_smul hP α p hη hρ

/-- **[BDeSS09, (9)], p. 12**, the first line: the generalized Clifford–Hermite polynomial in the
Laguerre polynomial, `𝓕_bes[H_{2p,k}(√2x) P_k(x) exp(−|x|²/2)] = 2ᵖ p! 𝓕_bes[L_p^{α}(r²) exp(−r²/2)
P_k(x)]`. -/
theorem equation_9_laguerre (P : CliffordPolynomial m) (α : ℝ) (p : ℕ)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre α p) P) ξ =
      ((2 ^ p * (p ! : ℝ) : ℝ) : ℂ) •
        fourierBessel m (gaussRadialMonogenic (generalizedLaguerre α p) P) ξ :=
  fourierBessel_gaussRadialMonogenic_hermiteLaguerre_eq_smul P α p ξ

/-- **[BDeSS09, (9)], p. 12**, the second line: `𝓕_bes[H_{2p,k}(√2x) P_k(x) exp(−|x|²/2)](ξ)
= 2ᵖ p! 2^{(m−3)/2} Γ((m−1)/2)/(2π)^{m/2} ∫ (|x ∧ ξ|^{(3−m)/2} (J_{(m−3)/2}(|x ∧ ξ|)
+ (x ∧ ξ)/|x ∧ ξ| J_{(m−1)/2}(|x ∧ ξ|))) L_p^{α}(r²) exp(−r²/2) P_k(x) dV(x)`, `ξ ≠ 0`. -/
theorem equation_9_kernel (hm : 2 ≤ m) (P : CliffordPolynomial m) (α : ℝ) (p : ℕ)
    {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre α p) P) ξ =
      (2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Real.Gamma (((m : ℝ) - 1) / 2) *
        fourierBesselConst m) •
      ∫ x : EuclideanSpace ℝ (Fin m), cliffordMulC (√(wedgeNormSq x ξ) ^ ((3 - (m : ℝ)) / 2) •
          (besselJ (((m : ℝ) - 3) / 2) √(wedgeNormSq x ξ) • 1 +
            (besselJ (((m : ℝ) - 1) / 2) √(wedgeNormSq x ξ) / √(wedgeNormSq x ξ)) •
              euclideanWedge x ξ))
        (((generalizedLaguerre α p).eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) •
          cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x))) :=
  fourierBessel_gaussRadialMonogenic_hermiteLaguerre_besselJ hm P α p hξ

/-- **[BDeSS09, (9)], p. 12**, the last line: with `x = rω`, `ξ = ρη`, `t_η = ⟨ω, η⟩`,
`s = rρ√(1 − t_η²)`, the transform is `2ᵖ p! 2^{(m−3)/2} Γ((m−1)/2)/(2π)^{m/2}` times
`∫ L_p^{α}(r²) exp(−r²/2) rᵏ s^{(3−m)/2} J_{(m−3)/2}(s) P_k(ω) dV(x)
− ρ ∫ L_p^{α}(r²) exp(−r²/2) r^{k+1} s^{(1−m)/2} t_η J_{(m−1)/2}(s) P_k(ω) dV(x)
− ξ ∫ L_p^{α}(r²) exp(−r²/2) r^{k+1} s^{(1−m)/2} J_{(m−1)/2}(s) ω P_k(ω) dV(x)`. -/
theorem equation_9 (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (α : ℝ) (p : ℕ) {η : EuclideanSpace ℝ (Fin m)}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre α p) P) (ρ • η) =
      (2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Real.Gamma (((m : ℝ) - 1) / 2) *
        fourierBesselConst m) •
      ((∫ x : EuclideanSpace ℝ (Fin m), ((generalizedLaguerre α p).eval (‖x‖ ^ 2) *
          Real.exp (-‖x‖ ^ 2 / 2) * ‖x‖ ^ k *
          (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ ((3 - (m : ℝ)) / 2) *
          besselJ (((m : ℝ) - 3) / 2) (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
            cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x)))) -
        ρ • (∫ x : EuclideanSpace ℝ (Fin m), ((generalizedLaguerre α p).eval (‖x‖ ^ 2) *
          Real.exp (-‖x‖ ^ 2 / 2) * ‖x‖ ^ (k + 1) *
          (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ ((1 - (m : ℝ)) / 2) *
          (⟪x, η⟫ / ‖x‖) * besselJ (((m : ℝ) - 1) / 2) (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
            cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x)))) -
        cliffordMulC (euclideanVec (ρ • η)) (∫ x : EuclideanSpace ℝ (Fin m),
          ((generalizedLaguerre α p).eval (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2) * ‖x‖ ^ (k + 1) *
          (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ ((1 - (m : ℝ)) / 2) *
          besselJ (((m : ℝ) - 1) / 2) (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
            cliffordC m (euclideanVec (‖x‖⁻¹ • x) *
              cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x))))) :=
  fourierBessel_gaussRadialMonogenic_hermiteLaguerre_three hm hP α p hη hρ

/-- **[BDeSS09, §5.1.1], p. 13**: "as `k` is even, Corollary 1 implies that both the second and
third integral vanish", the second integral of (9). -/
theorem section_5_1_1_second (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (α : ℝ) (p : ℕ)
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : EuclideanSpace ℝ (Fin m), ((generalizedLaguerre α p).eval (‖x‖ ^ 2) *
          Real.exp (-‖x‖ ^ 2 / 2) *
          ‖x‖ ^ (k + 1) * (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ ((1 - (m : ℝ)) / 2) *
          (⟪x, η⟫ / ‖x‖) * besselJ (((m : ℝ) - 1) / 2) (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
            cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x))) = 0 :=
  integral_laguerre_mul_besselJ_inner_smul_eq_zero hm hk hP α p hη hρ

/-- **[BDeSS09, §5.1.1], p. 13**: the third integral of (9) vanishes for `k` even. -/
theorem section_5_1_1_third (hm : 2 ≤ m) {k : ℕ} (hk : Even k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (α : ℝ) (p : ℕ)
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : EuclideanSpace ℝ (Fin m), ((generalizedLaguerre α p).eval (‖x‖ ^ 2) *
          Real.exp (-‖x‖ ^ 2 / 2) * ‖x‖ ^ (k + 1) *
          (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ ((1 - (m : ℝ)) / 2) *
          besselJ (((m : ℝ) - 1) / 2) (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
            cliffordC m (euclideanVec (‖x‖⁻¹ • x) *
              cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x))) = 0 :=
  integral_laguerre_mul_besselJ_smul_position_eq_zero hm hk hP α p hη hρ

/-- **[BDeSS09, §5.1.2], p. 15**: "in case where `k` is odd, the first integral in (9) vanishes". -/
theorem section_5_1_2_first (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (α : ℝ) (p : ℕ)
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x : EuclideanSpace ℝ (Fin m), ((generalizedLaguerre α p).eval (‖x‖ ^ 2) *
          Real.exp (-‖x‖ ^ 2 / 2) * ‖x‖ ^ k *
          (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2)) ^ ((3 - (m : ℝ)) / 2) *
          besselJ (((m : ℝ) - 3) / 2) (‖x‖ * ρ * √(1 - (⟪x, η⟫ / ‖x‖) ^ 2))) •
            cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp (‖x‖⁻¹ • x))) = 0 :=
  integral_laguerre_mul_besselJ_smul_eq_zero hm hk hP α p hη hρ

/-- **[BDeSS09, §5.1.1], p. 13**: `P_{k,m}(t) = k!(m − 3)!/(k + m − 3)! C_k^{(m−2)/2}(t)`. -/
theorem section_5_1_legendre {m : ℕ} (hm : 3 ≤ m) (k : ℕ) (t : ℝ) :
    (legendreSpace m k).eval t = ((k.factorial * (m - 3).factorial : ℕ) : ℝ) /
      ((k + m - 3).factorial : ℝ) * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t :=
  legendreSpace_eval hm k t

/-- **[BDeSS09, (10)], p. 13**, `k` even: by the Funk–Hecke theorem in space, `𝓕_bes[H_{2p,k}(√2x)
P_k(x) exp(−|x|²/2)](ρη) = 2ᵖp! 2^{(m−3)/2} Γ((m−1)/2) (2π)^{−m/2} k!(m − 3)!/(k + m − 3)! A_{m−1}
P_k(η) ∫₀^∞ L_p^{m/2+k−1}(r²) exp(−r²/2) r^{k+m−1} ∫_{−1}^1 (rρ√(1 − t²))^{(3−m)/2}
J_{(m−3)/2}(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} C_k^{(m−2)/2}(t) dt dr`, `m ≥ 3`. -/
theorem equation_10 {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) {η : EuclideanSpace ℝ (Fin m)}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) (ρ • η) =
      (2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Real.Gamma (((m : ℝ) - 1) / 2) *
        fourierBesselConst m * (((k ! * (m - 3) ! : ℕ) : ℝ) / ((k + m - 3) ! : ℝ)) *
          cylSphereArea m *
        ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (k + m - 1) * ∫ t in (-1 : ℝ)..1,
            (r * ρ * √(1 - t ^ 2)) ^ ((3 - (m : ℝ)) / 2) *
              besselJ (((m : ℝ) - 3) / 2) (r * ρ * √(1 - t ^ 2)) * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2)
                *
                (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  fourierBessel_gaussRadialMonogenic_hermiteLaguerre_even_funkHecke hm hk hP p hη hρ

/-- **[BDeSS09, (10)]**, the constant: `2^{(m−3)/2} Γ((m−1)/2) (2π)^{−m/2} A_{m−1} (2π)^{1/2} = 1`.
-/
theorem equation_10_constant {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (((m : ℝ) - 3) / 2) * Real.Gamma (((m : ℝ) - 1) / 2) * fourierBesselConst m *
      cylSphereArea m *
      (2 * π) ^ (1 / 2 : ℝ) = 1 :=
  two_rpow_mul_gamma_mul_fourierBesselConst_mul_cylSphereArea hm

/-- **[BDeSS09, (11)], p. 13**, the substitution `t = cos x`:
`∫_{−1}^1 (b√(1 − t²))^{−ν} J_ν(b√(1 − t²)) (1 − t²)^ν C_k^{ν+1/2}(t) dt
= b^{−ν} ∫₀^π J_ν(b sin x) C_k^{ν+1/2}(cos x) sin(x)^{ν+1} dx`, with `ν = (m − 3)/2` kept as a
parameter and `k = 2q` even. -/
theorem equation_11 {ν : ℝ} (hν : -1 / 2 ≤ ν) {b : ℝ} (hb : 0 < b) (q : ℕ) :
    ∫ t in (-1 : ℝ)..1, (b * √(1 - t ^ 2)) ^ (-ν) * besselJ ν (b * √(1 - t ^ 2)) *
        (1 - t ^ 2) ^ ν * (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval t =
      b ^ (-ν) * ∫ x in (0 : ℝ)..π, besselJ ν (b * Real.sin x) *
        (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval (Real.cos x) * Real.sin x ^ (ν + 1) :=
  integral_rpow_mul_besselJ_mul_gegenbauer_eq_sin hν hb q

/-- **[BDeSS09, (12)], p. 13** ([GR80, 7.333.1] at `θ = π/2`):
`∫₀^π sin(x)^{ν+1} C_n^{ν+1/2}(cos x) J_ν(a sin x) dx = (−1)^{n/2} (2π/a)^{1/2} C_n^{ν+1/2}(0)
J_{ν+1/2+n}(a)`, `n = 2q` even, `ν ≥ −1/2`, `a > 0`. -/
theorem equation_12 {ν : ℝ} (hν : -1 / 2 ≤ ν) {a : ℝ} (ha : 0 < a) (q : ℕ) :
    ∫ x in (0 : ℝ)..π, Real.sin x ^ (ν + 1) *
        (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval (Real.cos x) * besselJ ν (a * Real.sin x) =
      (-1) ^ q * (2 * π / a) ^ (1 / 2 : ℝ) * (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval 0 *
        besselJ (ν + 1 / 2 + 2 * q) a :=
  integral_sin_rpow_mul_gegenbauer_cos_mul_besselJ hν ha q

/-- **[BDeSS09, §5.1.1], p. 13**, "equation (11) becomes", the first line:
`∫_{−1}^1 (b√(1 − t²))^{−ν} J_ν(b√(1 − t²)) (1 − t²)^ν C_k^{ν+1/2}(t) dt
= b^{−ν} (−1)^{k/2} (2π/b)^{1/2} C_k^{ν+1/2}(0) J_{ν+1/2+k}(b)`, `k = 2q`. -/
theorem section_5_1_eleven {ν : ℝ} (hν : -1 / 2 ≤ ν) {b : ℝ} (hb : 0 < b) (q : ℕ) :
    ∫ t in (-1 : ℝ)..1, (b * √(1 - t ^ 2)) ^ (-ν) * besselJ ν (b * √(1 - t ^ 2)) *
        (1 - t ^ 2) ^ ν * (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval t =
      b ^ (-ν) * ((-1) ^ q * (2 * π / b) ^ (1 / 2 : ℝ) *
        (gegenbauerPolynomial (ν + 1 / 2) (2 * q)).eval 0 * besselJ (ν + 1 / 2 + 2 * q) b) :=
  integral_rpow_mul_besselJ_mul_gegenbauer hν hb q

/-- **[BDeSS09, §5.1.1], p. 13**, "equation (11) becomes", the second line:
`(rρ)^{(3−m)/2} (−1)^{k/2} (2π/rρ)^{1/2} C_k^{(m−2)/2}(0) J_{(m−2)/2+k}(rρ)
= √(2π) Γ((m − 2 + k)/2)/(Γ((m − 2)/2) Γ(k/2 + 1)) (rρ)^{1−m/2} J_{(m−2)/2+k}(rρ)`, `k` even. -/
theorem section_5_1_eleven' {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k) {b : ℝ} (hb : 0 < b) :
    b ^ ((3 - (m : ℝ)) / 2) * ((-1) ^ (k / 2) * (2 * π / b) ^ (1 / 2 : ℝ) *
      (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval 0 * besselJ (((m : ℝ) - 2) / 2 + k) b) =
      √(2 * π) * Real.Gamma (((m : ℝ) - 2 + k) / 2) /
        (Real.Gamma (((m : ℝ) - 2) / 2) * Real.Gamma ((k : ℝ) / 2 + 1)) *
        b ^ (1 - (m : ℝ) / 2) * besselJ (((m : ℝ) - 2) / 2 + k) b :=
  rpow_mul_gegenbauer_zero_mul_besselJ hm hk hb

/-- **[BDeSS09, §5.1.1], p. 14**: `C_n^λ(0) = (−1)^{n/2} Γ(λ + n/2)/(Γ(λ) Γ(n/2 + 1))` for `n = 2q`
even, `λ > 0`. -/
theorem section_5_1_gegenbauer_zero {lam : ℝ} (hlam : 0 < lam) (q : ℕ) :
    (gegenbauerPolynomial lam (2 * q)).eval 0 =
      (-1) ^ q * Real.Gamma (lam + q) / (Real.Gamma lam * Real.Gamma ((q : ℝ) + 1)) :=
  gegenbauerPolynomial_eval_zero_even_gamma hlam q

/-- **[BDeSS09, §5.1.1], p. 14**, "the Fourier–Bessel spectrum (10) becomes":
`2ᵖp! k!(m − 3)!/(k + m − 3)! Γ((m − 2 + k)/2)/(Γ((m − 2)/2) Γ(k/2 + 1)) ρ^{1−m/2−k} P_k(ξ)
∫₀^∞ r^{k+m/2} L_p^{m/2+k−1}(r²) exp(−r²/2) J_{(m−2)/2+k}(rρ) dr`, `ξ ≠ 0`. -/
theorem section_5_1_radial {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) {ξ : EuclideanSpace ℝ (Fin m)}
    (hξ : ξ ≠ 0) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (2 ^ p * (p ! : ℝ) * (((k ! * (m - 3) ! : ℕ) : ℝ) / ((k + m - 3) ! : ℝ)) *
        (Real.Gamma (((m : ℝ) - 2 + k) / 2) /
          (Real.Gamma (((m : ℝ) - 2) / 2) * Real.Gamma ((k : ℝ) / 2 + 1))) *
        ‖ξ‖ ^ (1 - (m : ℝ) / 2 - k) * ∫ r in Ioi (0 : ℝ), r ^ ((k : ℝ) + (m : ℝ) / 2) *
          (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) * Real.exp (-r ^ 2 / 2) *
            besselJ (((m : ℝ) - 2) / 2 + k) (r * ‖ξ‖)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) :=
  fourierBessel_gaussRadialMonogenic_hermiteLaguerre_even_radial hm hk hP p hξ

/-- **[BDeSS09, §5.1.1], p. 14** ([MOS66, p. 244]):
`∫₀^∞ exp(−y/2) y^{α/2} L_n^{(α)}(y) J_α(√(xy)) dy = 2(−1)ⁿ x^{α/2} exp(−x/2) L_n^{(α)}(x)`,
`α > −1`, `x > 0`. -/
theorem section_5_1_laguerre {α : ℝ} (hα : -1 < α) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-y / 2) * y ^ (α / 2) * (generalizedLaguerre α n).eval y *
        besselJ α (√(x * y)) =
      2 * (-1) ^ n * x ^ (α / 2) * Real.exp (-x / 2) * (generalizedLaguerre α n).eval x :=
  integral_exp_neg_half_mul_rpow_mul_laguerre_mul_besselJ hα hx n

/-- **[BDeSS09, (13)], p. 14**: `∫₀^∞ exp(−r²/2) r^{α+1} L_n^{(α)}(r²) J_α(r√x) dr
= (−1)ⁿ x^{α/2} exp(−x/2) L_n^{(α)}(x)`, `α > −1`, `x > 0`. -/
theorem equation_13 {α : ℝ} (hα : -1 < α) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (α + 1) * (generalizedLaguerre α n).eval (r ^ 2)
      *
        besselJ α (r * √x) =
      (-1) ^ n * x ^ (α / 2) * Real.exp (-x / 2) * (generalizedLaguerre α n).eval x :=
  integral_exp_neg_sq_half_mul_rpow_mul_laguerre_mul_besselJ hα hx n

/-- **[BDeSS09, §5.1.1], p. 14**, "we finally arrive at", the first two lines:
`𝓕_bes[2ᵖp! L_p^{m/2+k−1}(r²) exp(−r²/2) P_k(x)](ξ) = 2ᵖp! k!(m − 3)!/(k + m − 3)!
Γ((m − 2 + k)/2)/(Γ((m − 2)/2) Γ(k/2 + 1)) P_k(ξ) (−1)ᵖ exp(−|ξ|²/2) L_p^{(m−2+2k)/2}(|ξ|²)
= (−1)ᵖ k!(m − 3)!/(k + m − 3)! Γ((m − 2 + k)/2)/(Γ((m − 2)/2) Γ(k/2 + 1))
2ᵖp! L_p^{m/2+k−1}(|ξ|²) P_k(ξ) exp(−|ξ|²/2)`, `k` even, `m ≥ 3`. -/
theorem section_5_1_closed {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Even k) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (2 ^ p * (p ! : ℝ) * (((k ! * (m - 3) ! : ℕ) : ℝ) / ((k + m - 3) ! : ℝ)) *
        (Real.Gamma (((m : ℝ) - 2 + k) / 2) /
          (Real.Gamma (((m : ℝ) - 2) / 2) * Real.Gamma ((k : ℝ) / 2 + 1))) *
        ((-1) ^ p * Real.exp (-‖ξ‖ ^ 2 / 2) *
          (generalizedLaguerre (((m : ℝ) - 2 + 2 * k) / 2) p).eval (‖ξ‖ ^ 2))) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp ξ)) ∧
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) ξ =
      (((-1) ^ p * (((k ! * (m - 3) ! : ℕ) : ℝ) / ((k + m - 3) ! : ℝ)) *
        (Real.Gamma (((m : ℝ) - 2 + k) / 2) /
          (Real.Gamma (((m : ℝ) - 2) / 2) * Real.Gamma ((k : ℝ) / 2 + 1))) : ℝ) : ℂ) •
        gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P ξ :=
  fourierBessel_gaussRadialMonogenic_hermiteLaguerre_even_closed hm hk hP p ξ

/-- **[BDeSS09, §5.1.1], p. 14**, the eigenvalue of `k = 2n` even in the form of the second line:
`k!(m − 3)!/(k + m − 3)! Γ((m − 2 + k)/2)/(Γ((m − 2)/2) Γ(k/2 + 1))`, `m ≥ 3`. -/
theorem section_5_1_eigenvalue {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    fourierBesselEigenBase m (2 * n) =
      (((2 * n) ! * (m - 3) ! : ℕ) : ℝ) / ((2 * n + m - 3) ! : ℝ) *
        (Real.Gamma (((m : ℝ) - 2) / 2 + n) /
          (Real.Gamma (((m : ℝ) - 2) / 2) * Real.Gamma ((n : ℝ) + 1))) :=
  fourierBesselEigenBase_two_mul_eq hm n

/-- **[BDeSS09, §5.1.1], p. 14**, the duplication formula `Γ(2z) = π^{−1/2} 2^{2z−1} Γ(z) Γ(1/2 +
z)`, in the form `Γ(s) Γ(s + 1/2) = Γ(2s) 2^{1−2s} √π`. -/
theorem section_5_1_duplication (s : ℝ) :
    Gamma s * Gamma (s + 1 / 2) = Gamma (2 * s) * 2 ^ (1 - 2 * s) * √π :=
  Real.Gamma_mul_Gamma_add_half s

/-- **[BDeSS09, §5.1.1], p. 14**: `Γ(1/2 + z) Γ(1/2 − z) = π/cos(πz)`. -/
theorem section_5_1_reflection (z : ℝ) :
    Real.Gamma (1 / 2 + z) * Real.Gamma (1 / 2 - z) = π / Real.cos (π * z) :=
  Gamma_half_add_mul_Gamma_half_sub z

/-- **[BDeSS09, §5.1.1], p. 14**, the last line: `𝓕_bes[H_{2p,k}(√2x) P_k(x) exp(−|x|²/2)] =
(−1)^{k/2} √π Γ((m−1)/2)/(Γ((−k+1)/2) Γ((k+m−1)/2)) (−1)ᵖ H_{2p,k}(√2ξ) P_k(ξ) exp(−|ξ|²/2)`, `k`
even. -/
theorem section_5_1_1 (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (hk : Even k) (p : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m (2 * p) P) =
      (((-1) ^ (k / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma ((-(k : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + m - 1) / 2)) * (-1) ^ p : ℝ) :
          ℂ) • toSmoothC (cliffordHermiteFunction m (2 * p) P) :=
  fourierBesselC_two_mul_of_even hm hP hk p

/-- **[BDeSS09, §5.1.2], p. 15**, `k` odd: by the Funk–Hecke theorem in space,
`𝓕_bes[H_{2p,k}(√2x) P_k(x) exp(−|x|²/2)](ρη) = 2ᵖp! 2^{(m−3)/2} Γ((m−1)/2) (2π)^{−m/2} A_{m−1} ρ
P_k(η) ∫₀^∞ L_p^{m/2+k−1}(r²) r^{k+m} exp(−r²/2) ∫_{−1}^1 (rρ√(1 − t²))^{(1−m)/2}
J_{(m−1)/2}(rρ√(1 − t²)) (1 − t²)^{(m−3)/2} (P_{k+1,m}(t) − tP_{k,m}(t)) dt dr`, `m ≥ 3`. -/
theorem section_5_1_2_funkHecke {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : Odd k) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) {η : EuclideanSpace ℝ (Fin m)}
    (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) (ρ • η) =
      (2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Real.Gamma (((m : ℝ) - 1) / 2) *
        fourierBesselConst m * cylSphereArea m * ρ *
        ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (k + m) * ∫ t in (-1 : ℝ)..1,
            (r * ρ * √(1 - t ^ 2)) ^ ((1 - (m : ℝ)) / 2) *
              besselJ (((m : ℝ) - 1) / 2) (r * ρ * √(1 - t ^ 2)) * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2)
                *
                ((legendreSpace m (k + 1)).eval t - t * (legendreSpace m k).eval t)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  fourierBessel_gaussRadialMonogenic_hermiteLaguerre_odd_funkHecke hm hk hP p hη hρ

/-- **[BDeSS09, §5.1.2], p. 15**, the Gegenbauer recurrence relation `(k + 2λ) tC_k^λ(t) − (k + 1)
C_{k+1}^λ(t) = 2λ(1 − t²) C_{k−1}^{λ+1}(t)`, at `k + 1`. -/
theorem section_5_1_2_recurrence (lam : ℝ) (k : ℕ) (t : ℝ) :
    ((k + 1 : ℕ) + 2 * lam) * t * (gegenbauerPolynomial lam (k + 1)).eval t -
        ((k + 1 : ℕ) + 1) * (gegenbauerPolynomial lam (k + 2)).eval t =
      2 * lam * (1 - t ^ 2) * (gegenbauerPolynomial (lam + 1) k).eval t :=
  gegenbauerPolynomial_eval_recurrence_one_sub_sq lam k t

/-- **[BDeSS09, §5.1.2], p. 15**: `P_{k+1,m}(t) − tP_{k,m}(t) = −k!(m − 2)!/(k + m − 2)! (1 − t²)
C_{k−1}^{m/2}(t)`. -/
theorem section_5_1_2_legendre {m : ℕ} (hm : 3 ≤ m) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    (legendreSpace m (k + 1)).eval t - t * (legendreSpace m k).eval t =
      -(((k.factorial * (m - 2).factorial : ℕ) : ℝ) / ((k + m - 2).factorial : ℝ)) *
        (1 - t ^ 2) * (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t :=
  legendreSpace_succ_sub_mul hm hk t

/-- **[BDeSS09, §5.1.2], p. 15**, "which in its turn yields": `𝓕_bes[H_{2p,k}(√2x) P_k(x)
exp(−|x|²/2)](ρη) = −2ᵖp! 2^{(m−3)/2} Γ((m−1)/2) (2π)^{−m/2} k!(m − 2)!/(k + m − 2)! A_{m−1} ρ
P_k(η) ∫₀^∞ L_p^{m/2+k−1}(r²) r^{k+m} exp(−r²/2) ∫_{−1}^1 (rρ√(1 − t²))^{(1−m)/2} J_{(m−1)/2}(rρ√(1
− t²)) (1 − t²)^{(m−1)/2} C_{k−1}^{m/2}(t) dt dr`, `k` odd, here for `m ≥ 2`. -/
theorem section_5_1_2_gegenbauer {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : Odd k)
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    {η : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    fourierBessel m (gaussRadialMonogenic (hermiteLaguerre ((m : ℝ) / 2 + k - 1) p) P) (ρ • η) =
      (-(2 ^ p * (p ! : ℝ) * 2 ^ (((m : ℝ) - 3) / 2) * Real.Gamma (((m : ℝ) - 1) / 2) *
        fourierBesselConst m * (((k ! * (m - 2) ! : ℕ) : ℝ) / ((k + m - 2) ! : ℝ)) *
          cylSphereArea m *
        ρ * ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2 + k - 1) p).eval (r ^ 2) *
          Real.exp (-r ^ 2 / 2) * r ^ (k + m) * ∫ t in (-1 : ℝ)..1,
            (r * ρ * √(1 - t ^ 2)) ^ ((1 - (m : ℝ)) / 2) *
              besselJ (((m : ℝ) - 1) / 2) (r * ρ * √(1 - t ^ 2)) * (1 - t ^ 2) ^ (((m : ℝ) - 1) / 2)
                *
                (gegenbauerPolynomial ((m : ℝ) / 2) (k - 1)).eval t)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp η)) :=
  fourierBessel_gaussRadialMonogenic_hermiteLaguerre_odd_gegenbauer hm hk hP p hη hρ

/-- **[BDeSS09, §5.1.2], p. 15**, "by applying the integral formulae (12) and (13)": the radial
integral `∫₀^∞ L_p^{ν+1/2+2n}(r²) exp(−r²/2) r^N ∫_{−1}^1 (rρ√(1 − t²))^{−ν} J_ν(rρ√(1 − t²))
(1 − t²)^ν C_{2n}^{ν+1/2}(t) dt dr = (−1)ⁿ (2π)^{1/2} C_{2n}^{ν+1/2}(0) (−1)ᵖ ρ^{2n} exp(−ρ²/2)
L_p^{ν+1/2+2n}(ρ²)`, `N = 2ν + 2 + 2n`; `ν = (m − 3)/2` for `k` even, `ν = (m − 1)/2` for `k`
odd. -/
theorem section_5_1_2_radial {ν : ℝ} (hν : -1 / 2 ≤ ν) (n p N : ℕ)
    (hN : (N : ℝ) = 2 * ν + 2 + 2 * n) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ r in Ioi (0 : ℝ), (generalizedLaguerre (ν + 1 / 2 + 2 * n) p).eval (r ^ 2) *
        Real.exp (-r ^ 2 / 2) * r ^ N * ∫ t in (-1 : ℝ)..1, (r * ρ * √(1 - t ^ 2)) ^ (-ν) *
          besselJ ν (r * ρ * √(1 - t ^ 2)) * (1 - t ^ 2) ^ ν *
            (gegenbauerPolynomial (ν + 1 / 2) (2 * n)).eval t =
      (-1) ^ n * (2 * π) ^ (1 / 2 : ℝ) * (gegenbauerPolynomial (ν + 1 / 2) (2 * n)).eval 0 *
        ((-1) ^ p * ρ ^ (2 * n) * Real.exp (-ρ ^ 2 / 2) *
          (generalizedLaguerre (ν + 1 / 2 + 2 * n) p).eval (ρ ^ 2)) :=
  integral_laguerre_mul_besselGegenbauer hν n p N hN hρ

/-- **[BDeSS09, §5.1.2], p. 15**, the eigenvalue of `k = 2n + 1` odd before the Gamma
simplification: `−k!(m − 2)!/(k + m − 2)! Γ(m/2 + n)/(Γ(m/2) Γ(n + 1))`. -/
theorem section_5_1_2_eigenvalue {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    fourierBesselEigenBase m (2 * n + 1) =
      -((((2 * n + 1) ! * (m - 2) ! : ℕ) : ℝ) / ((2 * n + 1 + m - 2) ! : ℝ) *
        (Real.Gamma ((m : ℝ) / 2 + n) / (Real.Gamma ((m : ℝ) / 2) * Real.Gamma ((n : ℝ) + 1)))) :=
  fourierBesselEigenBase_two_mul_add_one_eq hm n

/-- **[BDeSS09, §5.1.2], p. 15**: `𝓕_bes[H_{2p,k}(√2x) P_k(x) exp(−|x|²/2)] = (−1)^{(k−1)/2} √π
Γ((m−1)/2)/(Γ(−k/2) Γ((k+m)/2)) (−1)ᵖ H_{2p,k}(√2ξ) exp(−|ξ|²/2) P_k(ξ)`, `k` odd. -/
theorem section_5_1_2 (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (hk : Even k) (p : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m (2 * p + 1) P) =
      (((-1) ^ (k / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma ((-(k : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + m - 1) / 2)) * (-1) ^ p : ℝ) :
          ℂ) • toSmoothC (cliffordHermiteFunction m (2 * p + 1) P) :=
  fourierBesselC_two_mul_add_one_of_even hm hP hk p

/-- **[BDeSS09, §5.2.1], p. 16**: `𝓕_bes[H_{2p+1,k}(√2x) P_k(x) exp(−|x|²/2)] = (−1)^{k/2} √π
Γ((m−1)/2)/(Γ((1−k)/2) Γ((k+m−1)/2)) (−1)ᵖ H_{2p+1,k}(√2ξ) exp(−|ξ|²/2) P_k(ξ)`, `k` even. -/
theorem section_5_2_1 (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (hk : Odd k) (p : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m (2 * p) P) =
      (((-1) ^ ((k - 1) / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma (-(k : ℝ) / 2) * Real.Gamma (((k : ℝ) + m) / 2)) * (-1) ^ p : ℝ) : ℂ) •
          toSmoothC (cliffordHermiteFunction m (2 * p) P) :=
  fourierBesselC_two_mul_of_odd hm hP hk p

/-- **[BDeSS09, §5.2.2], p. 16**: `𝓕_bes[H_{2p+1,k}(√2x) P_k(x) exp(−|x|²/2)] = (−1)^{(k+1)/2} √π
Γ((m−1)/2)/(Γ(−k/2) Γ((k+m)/2)) (−1)ᵖ H_{2p+1,k}(√2ξ) exp(−|ξ|²/2) P_k(ξ)`, `k` odd. -/
theorem section_5_2_2 (hm : 2 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (hk : Odd k) (p : ℕ) :
    fourierBesselC hm (cliffordHermiteFunction m (2 * p + 1) P) =
      (((-1) ^ ((k + 1) / 2) * √π * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.Gamma (-(k : ℝ) / 2) * Real.Gamma (((k : ℝ) + m) / 2)) * (-1) ^ p : ℝ) : ℂ) •
          toSmoothC (cliffordHermiteFunction m (2 * p + 1) P) :=
  fourierBesselC_two_mul_add_one_of_odd hm hP hk p

end CliffordAnalysis.BDeSS09
