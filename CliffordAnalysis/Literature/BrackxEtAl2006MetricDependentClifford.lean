/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.TensorTransformation
public import ClassicalAnalysis.Algebra.GrassmannClifford
public import ClassicalAnalysis.Fourier.WaveletAdmissibility
public import CliffordAnalysis.Polynomial.MetricComplexClifford
public import CliffordAnalysis.Polynomial.MetricFischer
public import CliffordAnalysis.Polynomial.MetricFischerBasis
public import CliffordAnalysis.Transform.CliffordWaveletNormalization
public import CliffordAnalysis.FunctionTheory.MetricSphericalOrthogonality
public import CliffordAnalysis.FunctionTheory.MetricDomainStokes
public import CliffordAnalysis.FunctionTheory.MetricChainStokes
public import CliffordAnalysis.Transform.MetricCliffordHermiteWavelet

/-!
# [BDeSS06f]: Metric dependent Clifford analysis with applications to wavelet analysis

F. Brackx, N. De Schepper and F. Sommen, "Metric dependent Clifford analysis with applications to
wavelet analysis," in D. Alpay (ed.), *Wavelets, Multiscale Systems and Hypercomplex Analysis*,
Operator Theory: Advances and Applications **167**, Birkhäuser, Basel, 2006, pp. 17–67
(doi:10.1007/3-7643-7588-4_2, Zbl 1152.30051).  Read in full in the authors' LaTeX source (dated
2005-09-26) and its 59-page preprint PDF, whose pages and numbering (Definition 2.1, …, (1.1)–(4.5))
the docstrings give; the published chapter was not at hand.  §1, pp. 1–5: introduction,
(1.1)–(1.2).  §2.1, pp. 5–8: tensors.  §2.2, pp. 8–15: from Grassmann to Clifford, (2.1)–(2.2),
Propositions 2.9–2.17.  §2.3, pp. 15–17: embeddings of `ℝᵐ`, the eigenbasis and the orthonormal
frame.  §2.4, pp. 17–22: the Fischer inner product, (2.3)–(2.4), Proposition 2.19–Theorem 2.25.
§2.5, pp. 22–32: the Euler and angular Dirac operators, (2.5)–(2.8), Proposition 2.27–Proposition
2.43.  §2.6, pp. 32–34: solid `g`-spherical harmonics, Proposition 2.45, Theorem 2.46, the
`g`-Laplace–Beltrami operator.  §2.7, pp. 34–38: the `g`-Fourier transform, Propositions 2.47–2.48,
Theorem 2.49, (2.9), Remark 2.50.  §3.1, pp. 38–46: Clifford differential forms, Theorem
3.1–Corollary 3.8, (3.1)–(3.3).  §3.2, pp. 46–50: Theorem 3.9, (3.4), Corollary 3.10, Definition
3.11, Theorem 3.12, (3.5).  §4, pp. 50–58: the radial `g`-Clifford–Hermite polynomials,
(4.1)–(4.2), Theorem 4.2, the wavelets, Lemma 4.3, the CWT, (4.3)–(4.5).

The setting.  The metric tensor `G = (g_{jk})` is any real symmetric positive definite matrix
(`G.PosDef`), `G⁻¹ = (gʲᵏ)`.  The Clifford algebra over `(ℝᵐ, G)` is modelled in `Cl_{0,m}`
(`EuclideanCliffordAlgebra m`) as in [BDKD07b]: `e_k = ι(L std_k)` with `LᵀL = G` (`metricBasis`),
`eᵏ = gᵏʲeⱼ` (`metricDualBasis`), `x = xʲeⱼ` (`metricVector`), `‖x‖² = gⱼₖxʲxᵏ` (`metricSq`); its
complexification `ℂ_m` is `ℂ ⊗ Cl_{0,m}` in §2.2 and `CliffordCoordVec m` in the Fourier
analysis.  The eigen-decomposition `AᵀGA = diag(λ)`, `P = diag(√λⱼ)`, `Eⱼ`, `ηⱼ`, `x' = PAᵀx` is
`CliffordAnalysis/Euclidean/MetricEigenframe.lean`.  §2.2's Grassmann pairs are
`GrassmannDualPair`, modelled in the Clifford algebra of `QuadraticForm.dualProd`.  On polynomials
(`CliffordPolynomial m`) the metric operators are `metricPolyDirac`, `metricPolyPosition`,
`metricPolyLaplacian`, `metricPolyAngular`, the Fischer form `metricFischerInner`, the spaces
`metricMonogenicSubmodule` (`M⁺_ℓ(k)`), `metricHarmonicSubmodule` (`H(k)`), transported from the
Euclidean ones along `metricSubst` (`f ↦ f ∘ L`); on functions `metricDirac`, `metricLaplacian`,
`metricAngular`, `metricNorm` (`r`), `metricUnitVector` (`ω`), `metricRadialDeriv` (`∂_r`),
`IsMetricInnerSphericalMonogenic`, `IsMetricOuterSphericalMonogenic`; forms are `CliffordForm m`
with `formExtDeriv`, `lerayForm`, `sigmaForm`, integrals over metric spheres
`metricSphereFormIntegral`, over the boundary of a bounded smooth domain `domainFormIntegral` and
over a smooth singular chain `cliffordChainIntegral` (through `cliffordFormAlt`, the form read as a
mathlib alternating form);
the basis `E_A X^α` of `𝒫` is `metricEigenPolynomialBasis`; `𝓕_g` is `metricCliffordFourier`, `H_ℓ` `metricCliffordHermite`, `ψ_t`
`metricCliffordHermiteWavelet` (in `ℂ_m`, `metricCliffordHermiteWaveletC`), `T_t`
`metricCliffordHermiteTransform`, `C_t` `metricCliffordHermiteAdmissibility`.

Where the formal statement departs from the paper:

* §2.1's transformation laws are stated pointwise for the Jacobian `J = (∂x̃ʲ/∂xᵏ)`, an invertible
  matrix; §2.2 holds for any `ℂ`-algebra with Grassmann pairs satisfying (2.1)–(2.2), and needs of
  `G` only symmetry and invertibility;
* `[λ]₀` is the grade-0 part (in `Cl_{0,m}` the ordinary scalar part), not the `e_∅`-coefficient in
  the non-orthogonal basis `e_A`: Proposition 2.19's `[E_A†E_B]₀ = λ_{i₁}⋯λ_{i_h}δ_{AB}` holds only
  in this reading;
* the polynomials of §§2.4–2.6, the functions of §§2.5–3 and §4.1 take values in the real
  `Cl_{0,m}` (the paper's `ℂ_m`-valued ones are their complex combinations), `†` being `cliffordConj`;
  the Fischer form is `[(R ∘ (G⁻¹·))†(∂)[S]|₀]₀`, the substitution `xᵏ ↦ gᵏʲXⱼ` followed by
  `Xⱼ ↦ ∂ⱼ`; the decompositions of Theorems 2.24–2.25, 2.46 and Proposition 2.45 take `m ≥ 1` (at
  `m = 0`, `x = 0` and uniqueness fails), Theorem 2.38 `s ≥ 1`; Proposition 2.30 reads `ℓ ∈ ℤ`,
  `𝒫_d = 0` for `d < 0`;
* the function-level identities hold where the function is differentiable (`C²` for Corollary 2.33,
  Proposition 2.43 (iii) and the Laplace–Beltrami display, `C³` for the two commutators); (2.7),
  (2.8) and the `(r, ω)` forms treat `ωᵏ` as independent co-ordinates, `f(x) = F(r, ω)`; outer
  spherical monogenics are smooth on `ℝᵐ ∖ {0}`;
* forms are coefficient families `Finset (Fin m) → ℝᵐ → Cl_{0,m}`, the `e`'s commuting with the
  `dx`'s, indices from `0` (`(−1)^{j+1}` becomes `(−1)ʲ`); the compact orientable `m`-dimensional
  manifolds with boundary of Theorem 3.9 and Corollary 3.10 are the closures of bounded domains
  `{ρ < 0}` with a smooth defining function (`SmoothDomain`), the integral of an `(m − 1)`-form
  `∑ⱼ Vⱼ ∂ₓⱼ⌋dx^M` over the oriented boundary being the flux `∫_{∂Ω} ∑ⱼ Vⱼνⱼ dσ`; Stokes's theorem
  (Theorem 3.1) is stated for `(m − 1)`-forms on such domains and, for every `k ≥ 1`, on oriented
  `k`-surfaces read as smooth singular `k`-chains (`C²` simplices `Δᵏ → ℝᵐ`, `∫_σ F = ∫_{Δᵏ} σ*F`,
  `∂σ = ∑ᵢ(−1)ⁱ σ ∘ Fᵢ`), not as embedded manifolds with boundary; Theorems 3.1, 3.9 and Corollary
  3.10 are also stated on metric balls and annuli, the
  boundary integral being that of the form pulled back along `y ↦ c + L⁻¹y` to the outward
  Euclidean sphere (the Leray form is the pushed-forward measure,
  `metricSphereFormIntegral_lerayForm`); "`n ∧ σ = 0` on the hypersurface" (Proposition 3.6,
  Corollaries 3.7–3.8) is stated as an equality up to an explicit multiple `⟨n, dx⟩ ∧ τ` of the form
  `⟨n, dx⟩` (resp. `r dr`), which vanishes on the hypersurface;
* the Fourier transform and the CWT act on Schwartz functions, Parseval also on `L²` (norm and inner
  product); Proposition 2.48 holds for every `L` with `LᵀL = G`; in (4.5) `A_m`, "the area of the
  unit sphere `S^{m−1}`", is read as `∫_{S^{m−1}} L(ω, dω) = A_m^{eucl}/√(λ₁⋯λₘ)`, the `g`-sphere
  measured by the Leray form of §3 (`dx = r^{m−1}dr L(ω, dω)`); with the Euclidean area the middle
  member of (4.5) is `C_t/√(λ₁⋯λₘ)` (`metricCliffordHermiteAdmissibility_euclidean_area`);
  Theorem 4.2, Lemma 4.3 and §4.3 take `m ≥ 1`;
* the introduction's "`h = f + xg`" is read on domains star-like with centre `0`, "a real harmonic
  function is the real part of a monogenic one" in `ℝ^{m+1}` on domains normal in `x₀`.

Not stated: the introduction's motivation and history, the paravector embedding `x⁰ + x`, "the
`𝔣ⱼ` form a covariant tensor" (covered by the transformation law of (2.2)), the definition of the
`k`-vectors (the paper makes no claim about them beyond `k ≤ 2`), the definitions of Clifford vector fields, the Dirac contraction, `v⌋`, the
Lie derivative and Definition 3.11's notation (no claim), the "fermionic derivatives" remark, the
intermediate substitution lines of the proofs of Propositions 2.47–2.48, Theorem 2.49 and of the
Parseval chain of §4.3 (their conclusions are stated), the limit and `≈` steps of the proof of
Theorem 4.2.

The section *Errata* states the printed forms that the library refutes (`decisions.md` D25): the
converse of Proposition 2.39 (p. 28; at `m = 1`, `Q̃ ≡ 1` is a solid outer spherical monogenic of
order `0` but `x/‖x‖` is no inner one; proved for `m ≥ 2`), and Theorem 3.12 (i) "for all `k` and
`t`" (p. 48; at `m = 1`, `t = k = 0`, `P = Q = 1`, the integral is `2`; proved for `t + k + m ≠ 1`).

This file is [BDeSS06f]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Matrix TensorProduct InnerProductSpace Filter Topology
open Real
open scoped RealInnerProductSpace ENNReal SchwartzMap
open ClassicalAnalysis

namespace CliffordAnalysis.BDeSS06f

/-! ## §1: introduction (pp. 1–5) -/

/-- **[BDeSS06f, §1]**, p. 2: the Dirac operator factorizes the Laplace operator, `∂² = −Δ`. -/
theorem section_1_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDeSS06f, §1]**, p. 2: each harmonic function splits as `h = f + x g` with `f`, `g`
monogenic (on a domain star-like with centre `0`, `m ≥ 1`), and conversely. -/
theorem section_1_harmonic_split {m : ℕ} (hm : 0 < m) {Ω : Set (EuclideanPoint m)}
    (hΩo : IsOpen Ω) (hΩ : StarConvex ℝ 0 Ω) {h : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hh : CliffordSmoothOn h Ω) :
    (∀ y ∈ Ω, smoothLaplacian h y = 0) ↔
      ∃ f g : EuclideanPoint m → EuclideanCliffordAlgebra m,
        (CliffordSmoothOn f Ω ∧ ∀ y ∈ Ω, smoothDirac f y = 0) ∧
        (CliffordSmoothOn g Ω ∧ ∀ y ∈ Ω, smoothDirac g y = 0) ∧
        ∀ y ∈ Ω, h y = f y + posPow 1 g y :=
  smoothLaplacian_eqOn_zero_iff_exists_add_posPow_one hm hΩo hΩ hh

/-- **[BDeSS06f, §1]**, p. 2: a real harmonic function `u` is the real part of a monogenic one,
`u + V` with `V` vector valued (on an open set containing with each `(t, x)` the segment from
`(0, x)`, in `ℝ^{m+1}`, `m + 1 ≥ 2`). -/
theorem section_1_real_part {n : ℕ} (hn : 2 ≤ n + 1) {Ω : Set (ℝ × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) p.1, (s, p.2) ∈ Ω)
    {u : ℝ × EuclideanPoint (n + 1) → ℝ}
    (hu : HarmonicOnNhd (ckCoordinates (fun p => u p • (1 : EuclideanCliffordAlgebra (n + 1))) ∘
      ckSpaceEquiv (n + 1)) (ckSpaceEquiv (n + 1) ⁻¹' Ω)) :
    ∃ V : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ p ∈ Ω, ∀ s : Finset (Fin (n + 1)), s.card ≠ 1 →
        euclideanCliffordCoordinateEquiv (n + 1) (V p) s = 0) ∧
      SmoothCKMonogenicOnNhd (fun p => u p • (1 : EuclideanCliffordAlgebra (n + 1)) + V p) Ω ∧
      ∀ p ∈ Ω, smoothCKTimeDerivative V p +
          smoothCKSpatialDirac (fun q => u q • (1 : EuclideanCliffordAlgebra (n + 1))) p = 0 ∧
        smoothCKSpatialDirac V p +
          smoothCKTimeDerivative (fun q => u q • (1 : EuclideanCliffordAlgebra (n + 1))) p = 0 :=
  exists_conjugateHarmonic_smooth_vector hn hΩ hseg hu

/-- **[BDeSS06f, §1]**, p. 2: the CWT `F(a, b) = ⟨ψ_{a,b}, f⟩ = a^{−1/2}∫ ψ̄((x − b)/a) f(x) dx`,
`ψ_{a,b}(x) = a^{−1/2}ψ((x − b)/a)`. -/
theorem section_1_transform (ψ f : EuclideanSpace ℝ (Fin 1) → CliffordCoordVec 1) (a : ℝ)
    (b : EuclideanSpace ℝ (Fin 1)) :
    cliffordWaveletTransform ψ f a b =
      ∫ x, cliffordPairingC 1 ((a ^ (-((1 : ℕ) : ℝ) / 2)) • ψ (a⁻¹ • (x - b))) (f x) :=
  rfl

/-- **[BDeSS06f, §1]**, p. 3: an admissible `ψ ∈ L¹` has `∫ ψ = 0`. -/
theorem section_1_mean_zero {g : ℝ → ℂ} (hg : Integrable g) (hC : WaveletAdmissible g) :
    ∫ x, g x = 0 :=
  integral_eq_zero_of_waveletAdmissible hg hC

/-- **[BDeSS06f, §1]**, p. 3: an admissible real `ψ ∈ L¹`, not a.e. zero, is oscillating. -/
theorem section_1_oscillating {g : ℝ → ℝ} (hg : Integrable g)
    (hC : WaveletAdmissible fun x => (g x : ℂ)) (hne : ¬ g =ᵐ[volume] 0) :
    0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} :=
  exists_pos_neg_of_waveletAdmissible hg hC hne

/-- **[BDeSS06f, §1]**, p. 3: with vanishing moments up to degree `N` the CWT filters out
polynomial behaviour of the signal up to degree `N`. -/
theorem section_1_moments {g : SchwartzMap (EuclideanSpace ℝ (Fin 1)) (CliffordCoordVec 1)}
    {N : ℕ} (hg : ∀ q ∈ polyBelow 1 (N + 1), ∫ x, q x • g x = 0)
    {q : EuclideanSpace ℝ (Fin 1) → ℝ} (hq : q ∈ polyBelow 1 (N + 1)) (c : CliffordCoordVec 1)
    {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin 1)) :
    cliffordWaveletTransform g (fun x => q x • c) a b = 0 :=
  cliffordWaveletTransform_polyBelow_eq_zero hg hq c ha b

/-- **[BDeSS06f, §1]**, p. 4: in the isotropic case `eⱼ² = −1` and `eⱼeₖ = −eₖeⱼ`, `j ≠ k`. -/
theorem section_1_isotropic {m : ℕ} (j k : Fin m) :
    euclideanCliffordGenerator j * euclideanCliffordGenerator k +
        euclideanCliffordGenerator k * euclideanCliffordGenerator j = if j = k then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator j k

/-- **[BDeSS06f, (1.1)]**, p. 4: `⟨x, x⟩ = ∑ⱼ xⱼ²` for `G = 1`. -/
theorem equation_1_1 {m : ℕ} (x : Fin m → ℝ) :
    metricInner (1 : Matrix (Fin m) (Fin m) ℝ) x x = x ⬝ᵥ x :=
  metricInner_one x x

/-- **[BDeSS06f, (1.2)]**, p. 4: `⟨x, x⟩ = gⱼₖxʲxᵏ`. -/
theorem equation_1_2 {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    metricInner G x x = ∑ j, ∑ k, G j k * x j * x k :=
  metricInner_eq_sum x x

/-- **[BDeSS06f, §1]**, p. 5: `eⱼeₖ + eₖeⱼ = −2gⱼₖ` and `eʲeᵏ + eᵏeʲ = −2gʲᵏ`. -/
theorem section_1_relations {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (j k : Fin m) :
    (metricBasis G j * metricBasis G k + metricBasis G k * metricBasis G j =
        algebraMap ℝ _ (-2 * G j k)) ∧
      metricDualBasis G j * metricDualBasis G k + metricDualBasis G k * metricDualBasis G j =
        algebraMap ℝ _ (-2 * G⁻¹ j k) :=
  ⟨metricBasis_mul_add hG j k, metricDualBasis_mul_add hG j k⟩

/-! ## §2.1: tensors (pp. 5–8) -/

/-- **[BDeSS06f, Definition 2.1]**, p. 5: a contravariant vector transforms by
`Ãʲ = ∑ₖ (∂x̃ʲ/∂xᵏ)Aᵏ`, `J = (∂x̃ʲ/∂xᵏ)`. -/
theorem definition_2_1 {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (A : Fin N → ℝ) (j : Fin N) :
    contravariantTransform J A j = ∑ k, J j k * A k :=
  rfl

/-- **[BDeSS06f, Definition 2.2]**, p. 6: a covariant vector transforms by
`Ãⱼ = ∑ₖ (∂xᵏ/∂x̃ʲ)Aₖ`, `J⁻¹ = (∂xᵏ/∂x̃ʲ)`. -/
theorem definition_2_2 {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (A : Fin N → ℝ) (j : Fin N) :
    covariantTransform J A j = ∑ k, J⁻¹ k j * A k :=
  rfl

/-- **[BDeSS06f, §2.1, Example]**, p. 6: the differentials are contravariant,
`dx̃ʲ = ∑ₖ (∂x̃ʲ/∂xᵏ)dxᵏ` (the chain rule). -/
theorem example_2_1_differentials {N : ℕ} (φ : (Fin N → ℝ) → Fin N → ℝ) (x v : Fin N → ℝ) :
    fderiv ℝ φ x v = contravariantTransform (jacobian φ x) v :=
  fderiv_eq_contravariantTransform φ x v

/-- **[BDeSS06f, §2.1, Example]**, p. 6: for `(x̃) = (x)A`, `x̃ʲ = xᵏaₖʲ`, the co-ordinates are
contravariant, `x̃ʲ = (∂x̃ʲ/∂xᵏ)xᵏ`, with `∂x̃ʲ/∂xᵏ = aₖʲ`. -/
theorem example_2_1_coordinates {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    jacobian (fun y => y ᵥ* A) x = Aᵀ ∧
      x ᵥ* A = contravariantTransform (jacobian (fun y => y ᵥ* A) x) x :=
  ⟨jacobian_vecMul A x, vecMul_eq_contravariantTransform A x⟩

/-- **[BDeSS06f, Definition 2.3, Remark 2.4]**, pp. 6–7: the outer products `Cʲᵏ = AʲBᵏ`,
`Cⱼᵏ = AⱼBᵏ`, `Cⱼₖ = AⱼBₖ` are tensors of rank 2, transforming by
`C̃ʲᵏ = ∑ᵢ∑ₗ (∂x̃ʲ/∂xⁱ)(∂x̃ᵏ/∂xˡ)Cⁱˡ`, `C̃ⱼᵏ = ∑ᵢ∑ₗ (∂xⁱ/∂x̃ʲ)(∂x̃ᵏ/∂xˡ)Cᵢˡ`,
`C̃ⱼₖ = ∑ᵢ∑ₗ (∂xⁱ/∂x̃ʲ)(∂xˡ/∂x̃ᵏ)Cᵢₗ`. -/
theorem remark_2_4 {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (A B : Fin N → ℝ) :
    vecMulVec (contravariantTransform J A) (contravariantTransform J B) =
        contravariantTransform₂ J (vecMulVec A B) ∧
      vecMulVec (covariantTransform J A) (contravariantTransform J B) =
        mixedTransform₂ J (vecMulVec A B) ∧
      vecMulVec (covariantTransform J A) (covariantTransform J B) =
        covariantTransform₂ J (vecMulVec A B) :=
  ⟨vecMulVec_contravariant J A B, vecMulVec_mixed J A B, vecMulVec_covariant J A B⟩

/-- **[BDeSS06f, §2.1, Example]**, p. 7: the Kronecker delta `δⱼᵏ` is a mixed tensor of rank 2. -/
theorem example_2_1_kronecker {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ} (hJ : IsUnit J.det) :
    mixedTransform₂ J 1 = 1 :=
  mixedTransform₂_one hJ

/-- **[BDeSS06f, §2.1, Example]**, p. 7: the transformation matrix `aₖʲ = ∂x̃ʲ/∂xᵏ` is a mixed
tensor of rank 2. -/
theorem example_2_1_transformation_matrix {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ}
    (hJ : IsUnit J.det) : mixedTransform₂ J Jᵀ = Jᵀ :=
  mixedTransform₂_transpose hJ

/-- **[BDeSS06f, Definition 2.5, Example]**, p. 7: the contraction `∑ⱼ Cⱼʲ` of a mixed tensor of
rank 2 is a scalar. -/
theorem example_2_5_rank_2 {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ} (hJ : IsUnit J.det)
    (C : Matrix (Fin N) (Fin N) ℝ) : ∑ j, mixedTransform₂ J C j j = ∑ j, C j j :=
  trace_mixedTransform₂ hJ C

/-- **[BDeSS06f, Definition 2.5, Example]**, p. 7: the contraction `Dᵏ = ∑ⱼ Cⱼʲᵏ` of a mixed
tensor of rank 3 is a contravariant vector. -/
theorem example_2_5_rank_3 {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ} (hJ : IsUnit J.det)
    (C : Fin N → Fin N → Fin N → ℝ) :
    (fun k => ∑ j, mixedTransform₃ J C j j k) =
      contravariantTransform J (fun k => ∑ j, C j j k) :=
  contraction_mixedTransform₃ hJ C

/-- **[BDeSS06f, Definition 2.6, Example]**, p. 8: the inner tensorial product `∑ⱼ AⱼBʲ` of a
covariant and a contravariant vector is a scalar. -/
theorem example_2_6 {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ} (hJ : IsUnit J.det)
    (A B : Fin N → ℝ) : covariantTransform J A ⬝ᵥ contravariantTransform J B = A ⬝ᵥ B :=
  covariantTransform_dotProduct hJ A B

/-! ## §2.2: from Grassmann to Clifford (pp. 8–15) -/

/-- **[BDeSS06f, (2.1)–(2.2)]**, p. 8: Grassmann generators `𝔣ⱼ` and dual generators `𝔣⁺ʲ` with
`𝔣ⱼ𝔣⁺ᵏ + 𝔣⁺ᵏ𝔣ⱼ = δⱼᵏ` exist: `𝔣ⱼ = ι(0, εⱼ)`, `𝔣⁺ᵏ = ι(εᵏ, 0)` in the Clifford algebra of
`(φ, v) ↦ φ(v)` on `(ℂᵐ)* × ℂᵐ`. -/
theorem equation_2_2 (m : ℕ) (j k : Fin m) :
    (grassmannModel m).f j * (grassmannModel m).fp k + (grassmannModel m).fp k * (grassmannModel m).f j =
      if j = k then 1 else 0 :=
  (grassmannModel m).duality j k

/-- **[BDeSS06f, §2.2]**, p. 8: `(𝔣ⱼ)` is a covariant and `(𝔣⁺ʲ)` a contravariant tensor of rank 1,
and both sides of (2.2) are mixed tensors of rank 2: the transformed families satisfy (2.1) and
(2.2) again. -/
theorem section_2_2_duality_tensor {A : Type*} [Ring A] [Algebra ℂ A] {m : ℕ}
    (P : GrassmannDualPair A m) {J : Matrix (Fin m) (Fin m) ℝ} (hJ : IsUnit J.det) (j k : Fin m) :
    (P.transform J hJ).f j * (P.transform J hJ).fp k + (P.transform J hJ).fp k * (P.transform J hJ).f j =
      if j = k then 1 else 0 :=
  (P.transform J hJ).duality j k

/-- **[BDeSS06f, Definition 2.7]**, p. 8: the reciprocal tensor `gʲᵏ = Gʲᵏ/det(gⱼₖ)`, `Gʲᵏ` the
cofactors, satisfies `gʲˡgₗₖ = δʲₖ`. -/
theorem definition_2_7 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    G⁻¹ = (G.det)⁻¹ • G.adjugate ∧ G⁻¹ * G = 1 :=
  inv_eq_adjugate_and_inv_mul (hG.isUnit.map Matrix.detMonoidHom)

/-- **[BDeSS06f, Definition 2.8, Proposition 2.9]**, p. 9: `𝔣ⱼ⁺ = gⱼₖ𝔣⁺ᵏ` satisfy
`𝔣ⱼ⁺𝔣ₖ⁺ + 𝔣ₖ⁺𝔣ⱼ⁺ = 0` and `𝔣ⱼ𝔣ₖ⁺ + 𝔣ₖ⁺𝔣ⱼ = gⱼₖ`. -/
theorem proposition_2_9 {A : Type*} [Ring A] [Algebra ℂ A] {m : ℕ} (P : GrassmannDualPair A m)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (j k : Fin m) :
    P.fCovPlus G j * P.fCovPlus G k + P.fCovPlus G k * P.fCovPlus G j = 0 ∧
      P.f j * P.fCovPlus G k + P.fCovPlus G k * P.f j = algebraMap ℂ A (G j k) :=
  ⟨P.fCovPlus_anticomm G j k, P.f_mul_fCovPlus_add G hG.isHermitian.isSymm j k⟩

/-- **[BDeSS06f, Remark 2.10]**, p. 9: `𝔣⁺ᵏ = gᵏʲ𝔣ⱼ⁺`. -/
theorem remark_2_10 {A : Type*} [Ring A] [Algebra ℂ A] {m : ℕ} (P : GrassmannDualPair A m)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (k : Fin m) :
    P.fp k = ∑ j, (G⁻¹ k j : ℂ) • P.fCovPlus G j :=
  P.fp_eq_sum_fCovPlus G (hG.isUnit.map Matrix.detMonoidHom) k

/-- **[BDeSS06f, Definition 2.11, Proposition 2.12]**, p. 9: `𝔣ʲ = gʲᵏ𝔣ₖ` satisfy
`𝔣ʲ𝔣ᵏ + 𝔣ᵏ𝔣ʲ = 0` and `𝔣ʲ𝔣⁺ᵏ + 𝔣⁺ᵏ𝔣ʲ = gʲᵏ`. -/
theorem proposition_2_12 {A : Type*} [Ring A] [Algebra ℂ A] {m : ℕ} (P : GrassmannDualPair A m)
    (G : Matrix (Fin m) (Fin m) ℝ) (j k : Fin m) :
    P.fContra G j * P.fContra G k + P.fContra G k * P.fContra G j = 0 ∧
      P.fContra G j * P.fp k + P.fp k * P.fContra G j = algebraMap ℂ A (G⁻¹ j k) :=
  ⟨P.fContra_anticomm G j k, P.fContra_mul_fp_add G j k⟩

/-- **[BDeSS06f, Remark 2.13]**, p. 10: `𝔣ₖ = gₖⱼ𝔣ʲ`. -/
theorem remark_2_13 {A : Type*} [Ring A] [Algebra ℂ A] {m : ℕ} (P : GrassmannDualPair A m)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (k : Fin m) :
    P.f k = ∑ j, (G k j : ℂ) • P.fContra G j :=
  P.f_eq_sum_fContra G (hG.isUnit.map Matrix.detMonoidHom) k

/-- **[BDeSS06f, Proposition 2.14]**, p. 10: for `eⱼ = 𝔣ⱼ − 𝔣ⱼ⁺`, `e_{m+j} = i(𝔣ⱼ + 𝔣ⱼ⁺)`:
(i) `eⱼeₖ + eₖeⱼ = −2gⱼₖ`, (ii) `e_{m+j}e_{m+k} + e_{m+k}e_{m+j} = −2gⱼₖ`,
(iii) `eⱼe_{m+k} + e_{m+k}eⱼ = 0`. -/
theorem proposition_2_14 {A : Type*} [Ring A] [Algebra ℂ A] {m : ℕ} (P : GrassmannDualPair A m)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (j k : Fin m) :
    P.eCov G j * P.eCov G k + P.eCov G k * P.eCov G j = algebraMap ℂ A (-2 * G j k) ∧
      P.eCovI G j * P.eCovI G k + P.eCovI G k * P.eCovI G j = algebraMap ℂ A (-2 * G j k) ∧
      P.eCov G j * P.eCovI G k + P.eCovI G k * P.eCov G j = 0 :=
  ⟨P.eCov_anticomm G hG.isHermitian.isSymm j k, P.eCovI_anticomm G hG.isHermitian.isSymm j k,
    P.eCov_eCovI_anticomm G hG.isHermitian.isSymm j k⟩

/-- **[BDeSS06f, Proposition 2.15]**, p. 11: (i) `eʲ = gʲᵏeₖ`, `eₖ = gₖⱼeʲ`;
(ii) `e^{m+j} = gʲᵏe_{m+k}`, `e_{m+k} = gₖⱼe^{m+j}`. -/
theorem proposition_2_15 {A : Type*} [Ring A] [Algebra ℂ A] {m : ℕ} (P : GrassmannDualPair A m)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (j k : Fin m) :
    (P.eContra G j = ∑ l, (G⁻¹ j l : ℂ) • P.eCov G l ∧
        P.eCov G k = ∑ l, (G k l : ℂ) • P.eContra G l) ∧
      (P.eContraI G j = ∑ l, (G⁻¹ j l : ℂ) • P.eCovI G l ∧
        P.eCovI G k = ∑ l, (G k l : ℂ) • P.eContraI G l) :=
  have hU : IsUnit G.det := hG.isUnit.map Matrix.detMonoidHom
  ⟨⟨P.eContra_eq_sum G hU j, P.eCov_eq_sum G hU k⟩, P.eContraI_eq_sum G hU j, P.eCovI_eq_sum G hU k⟩

/-- **[BDeSS06f, Proposition 2.16]**, p. 11: (i) `eʲeᵏ + eᵏeʲ = −2gʲᵏ`,
(ii) `e^{m+j}e^{m+k} + e^{m+k}e^{m+j} = −2gʲᵏ`, (iii) `eʲe^{m+k} + e^{m+k}eʲ = 0`. -/
theorem proposition_2_16 {A : Type*} [Ring A] [Algebra ℂ A] {m : ℕ} (P : GrassmannDualPair A m)
    {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (j k : Fin m) :
    P.eContra G j * P.eContra G k + P.eContra G k * P.eContra G j = algebraMap ℂ A (-2 * G⁻¹ j k) ∧
      P.eContraI G j * P.eContraI G k + P.eContraI G k * P.eContraI G j =
        algebraMap ℂ A (-2 * G⁻¹ j k) ∧
      P.eContra G j * P.eContraI G k + P.eContraI G k * P.eContra G j = 0 :=
  have hU : IsUnit G.det := hG.isUnit.map Matrix.detMonoidHom
  ⟨P.eContra_anticomm hG.isHermitian.isSymm hU j k, P.eContraI_anticomm hG.isHermitian.isSymm hU j k,
    P.eContra_eContraI_anticomm hG.isHermitian.isSymm hU j k⟩

/-- **[BDeSS06f, Proposition 2.17 (i)–(iii)]**, p. 12: `eⱼeᵏ + eᵏeⱼ = −2δⱼᵏ`,
`e_{m+j}e^{m+k} + e^{m+k}e_{m+j} = −2δⱼᵏ`, `eⱼe^{m+k} + e^{m+k}eⱼ = 0`. -/
theorem proposition_2_17_i_iii {A : Type*} [Ring A] [Algebra ℂ A] {m : ℕ}
    (P : GrassmannDualPair A m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (j k : Fin m) :
    P.eCov G j * P.eContra G k + P.eContra G k * P.eCov G j =
        algebraMap ℂ A (-2 * if j = k then 1 else 0) ∧
      P.eCovI G j * P.eContraI G k + P.eContraI G k * P.eCovI G j =
        algebraMap ℂ A (-2 * if j = k then 1 else 0) ∧
      P.eCov G j * P.eContraI G k + P.eContraI G k * P.eCov G j = 0 :=
  have hU : IsUnit G.det := hG.isUnit.map Matrix.detMonoidHom
  ⟨P.eCov_mul_eContra_add hG.isHermitian.isSymm hU j k,
    P.eCovI_mul_eContraI_add hG.isHermitian.isSymm hU j k, P.eCov_mul_eContraI_add hG.isHermitian.isSymm hU j k⟩

/-- **[BDeSS06f, Proposition 2.17 (iv)–(vi)]**, p. 12: `∑ⱼ eⱼeʲ = ∑ⱼ eʲeⱼ = −m`,
`½∑ⱼ{eⱼ, eʲ} = −m`, `∑ⱼ[eⱼ, eʲ] = 0`. -/
theorem proposition_2_17_iv_vi {A : Type*} [Ring A] [Algebra ℂ A] {m : ℕ}
    (P : GrassmannDualPair A m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    (∑ j, P.eCov G j * P.eContra G j = algebraMap ℂ A (-m) ∧
        ∑ j, P.eContra G j * P.eCov G j = algebraMap ℂ A (-m)) ∧
      (1 / 2 : ℂ) • ∑ j, (P.eCov G j * P.eContra G j + P.eContra G j * P.eCov G j) =
        algebraMap ℂ A (-m) ∧
      ∑ j, (P.eCov G j * P.eContra G j - P.eContra G j * P.eCov G j) = 0 :=
  P.sum_eCov_mul_eContra hG.isHermitian.isSymm (hG.isUnit.map Matrix.detMonoidHom)

/-- **[BDeSS06f, Proposition 2.17 (vii)–(ix)]**, p. 12: `∑ⱼ e_{m+j}e^{m+j} = ∑ⱼ e^{m+j}e_{m+j} = −m`,
`½∑ⱼ{e_{m+j}, e^{m+j}} = −m`, `∑ⱼ[e_{m+j}, e^{m+j}] = 0`. -/
theorem proposition_2_17_vii_ix {A : Type*} [Ring A] [Algebra ℂ A] {m : ℕ}
    (P : GrassmannDualPair A m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    (∑ j, P.eCovI G j * P.eContraI G j = algebraMap ℂ A (-m) ∧
        ∑ j, P.eContraI G j * P.eCovI G j = algebraMap ℂ A (-m)) ∧
      (1 / 2 : ℂ) • ∑ j, (P.eCovI G j * P.eContraI G j + P.eContraI G j * P.eCovI G j) =
        algebraMap ℂ A (-m) ∧
      ∑ j, (P.eCovI G j * P.eContraI G j - P.eContraI G j * P.eCovI G j) = 0 :=
  P.sum_eCovI_mul_eContraI hG.isHermitian.isSymm (hG.isUnit.map Matrix.detMonoidHom)

/-- **[BDeSS06f, §2.2]**, p. 13: both bases satisfy the multiplication rules of `ℂ_m`,
`eⱼeₖ + eₖeⱼ = −2gⱼₖ`, `eʲeᵏ + eᵏeʲ = −2gʲᵏ`, realized in `ℂ_m = ℂ ⊗ Cl_{0,m}` with
`eⱼ = ι(L std_j)`, `LᵀL = G`, where also `∑ⱼ eⱼeʲ = ∑ⱼ eʲeⱼ = −m`. -/
theorem section_2_2_rules {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    (∑ j, metricBasis G j * metricDualBasis G j = algebraMap ℝ _ (-m) ∧
        ∑ j, metricDualBasis G j * metricBasis G j = algebraMap ℝ _ (-m)) ∧
      (1 / 2 : ℝ) • ∑ j, (metricBasis G j * metricDualBasis G j +
        metricDualBasis G j * metricBasis G j) = algebraMap ℝ _ (-m) ∧
      ∑ j, (metricBasis G j * metricDualBasis G j - metricDualBasis G j * metricBasis G j) = 0 :=
  sum_metricBasis_mul_metricDualBasis hG

/-- **[BDeSS06f, §2.2]**, pp. 13–14: the covariant monomials `e_A` and the contravariant monomials
`e^A` are bases of `ℂ_m`: `λ = ∑_A λ_A e_A = ∑_A λ'_A e^A`, `λ_A ∈ ℂ`, `e_∅ = e^∅ = 1`. -/
theorem section_2_2_basis {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    x = ∑ s, (metricComplexBasis hG).repr x s • (1 ⊗ₜ metricMonomial G s) ∧
      x = ∑ s, (metricComplexDualBasis hG).repr x s • (1 ⊗ₜ metricDualMonomial G s) :=
  eq_sum_metricComplexBasis hG x

/-- **[BDeSS06f, §2.2]**, p. 14: the span of `(eⱼ)` and the span of `(eʲ)` are both the subspace
of Clifford vectors. -/
theorem section_2_2_vectors {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    Submodule.span ℝ (Set.range (metricBasis G)) =
        LinearMap.range (CliffordAlgebra.ι (euclideanQuadraticForm m)) ∧
      Submodule.span ℝ (Set.range (metricDualBasis G)) =
        LinearMap.range (CliffordAlgebra.ι (euclideanQuadraticForm m)) :=
  ⟨span_metricBasis hG, span_metricDualBasis hG⟩

/-- **[BDeSS06f, Remark 2.18]**, p. 14: a real Clifford vector `α = αʲeⱼ` is a tensor of rank `0`:
`∑ⱼ α̃ʲẽⱼ = ∑ⱼ αʲeⱼ` for `α` contravariant and `(eⱼ)` covariant. -/
theorem remark_2_18 {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) {J : Matrix (Fin m) (Fin m) ℝ}
    (hJ : IsUnit J.det) (α : Fin m → ℝ) :
    ∑ j, contravariantTransform J α j • ∑ k, J⁻¹ k j • metricBasis G k =
      ∑ j, α j • metricBasis G j :=
  sum_contravariant_smul_covariant hJ α (metricBasis G)

/-- **[BDeSS06f, §2.2]**, p. 14: the Hermitian conjugation is the anti-involution with `eⱼ† = −eⱼ`
and `λ† = (∑_A λ_A e_A)† = ∑_A λ_Aᶜ e_A†`. -/
theorem section_2_2_hermitian {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (j : Fin m)
    (c : Finset (Fin m) → ℂ) (x y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    complexCliffordConj m (1 ⊗ₜ metricBasis G j) = 1 ⊗ₜ (-metricBasis G j) ∧
      complexCliffordConj m (∑ s, c s • (1 ⊗ₜ metricMonomial G s)) =
        ∑ s, starRingEnd ℂ (c s) • (1 ⊗ₜ cliffordConj (metricMonomial G s)) ∧
      complexCliffordConj m (x * y) = complexCliffordConj m y * complexCliffordConj m x ∧
      complexCliffordConj m (complexCliffordConj m x) = x :=
  ⟨by simpa using complexCliffordConj_tmul_metricBasis (G := G) 1 j,
    complexCliffordConj_sum_smul c, complexCliffordConj_mul x y,
    complexCliffordConj_complexCliffordConj x⟩

/-- **[BDeSS06f, §2.2]**, p. 14: `α† = −α` for a real Clifford vector `α = αʲeⱼ`. -/
theorem section_2_2_vector_conj {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (α : Fin m → ℝ) :
    complexCliffordConj m (1 ⊗ₜ metricVector G α) = -(1 ⊗ₜ metricVector G α) :=
  complexCliffordConj_metricVector α

/-- **[BDeSS06f, §2.2]**, p. 14: the Hermitian inner product `(λ, μ) = [λ†μ]₀` and the Clifford
norm `|λ|₀² = (λ, λ) = [λ†λ]₀`, nonnegative and zero only at `λ = 0`. -/
theorem section_2_2_norm {m : ℕ} (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    metricHermitianInner x x =
        ((Finset.univ.sum fun S => Complex.normSq (complexCliffordCoord m S x) : ℝ) : ℂ) ∧
      0 ≤ (Finset.univ.sum fun S => Complex.normSq (complexCliffordCoord m S x)) ∧
      (metricHermitianInner x x = 0 ↔ x = 0) :=
  ⟨metricHermitianInner_self x, metricHermitianInner_self_eq_zero_iff x⟩

/-- **[BDeSS06f, §2.2]**, pp. 14–15: the product of two Clifford vectors splits up,
`αβ = −gⱼₖαʲβᵏ + ½αʲβᵏ(eⱼeₖ − eₖeⱼ) = α • β + α ∧ β`, with `α • β = −gⱼₖαʲβᵏ = ½{α, β}` and
`α ∧ β = ½αʲβᵏ[eⱼ, eₖ] = ½[α, β]`. -/
theorem section_2_2_product {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (α β : Fin m → ℝ) :
    metricVector G α * metricVector G β = algebraMap ℝ _ (-∑ j, ∑ k, G j k * α j * β k) +
        (1 / 2 : ℝ) • ∑ j, ∑ k, (α j * β k) • (metricBasis G j * metricBasis G k -
          metricBasis G k * metricBasis G j) ∧
      metricVector G α * metricVector G β =
        metricDot (metricVector G α) (metricVector G β) +
          metricWedge (metricVector G α) (metricVector G β) ∧
      metricDot (metricVector G α) (metricVector G β) =
        algebraMap ℝ _ (-∑ j, ∑ k, G j k * α j * β k) ∧
      metricWedge (metricVector G α) (metricVector G β) =
        (1 / 2 : ℝ) • ∑ j, ∑ k, (α j * β k) • (metricBasis G j * metricBasis G k -
          metricBasis G k * metricBasis G j) :=
  ⟨metricVector_mul_metricVector hG α β, mul_eq_metricDot_add_metricWedge _ _,
    metricDot_metricVector hG α β, metricWedge_metricVector α β⟩

/-- **[BDeSS06f, §2.2]**, p. 15: `eⱼ • eₖ = −gⱼₖ`, `eⱼ ∧ eⱼ = 0`, `eʲ • eᵏ = −gʲᵏ`,
`eʲ ∧ eʲ = 0`. -/
theorem section_2_2_basis_products {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (j k : Fin m) :
    metricDot (metricBasis G j) (metricBasis G k) = algebraMap ℝ _ (-G j k) ∧
      metricWedge (metricBasis G j) (metricBasis G j) = 0 ∧
      metricDot (metricDualBasis G j) (metricDualBasis G k) = algebraMap ℝ _ (-G⁻¹ j k) ∧
      metricWedge (metricDualBasis G j) (metricDualBasis G j) = 0 :=
  ⟨metricDot_metricBasis hG j k, metricWedge_self _, metricDot_metricDualBasis hG j k,
    metricWedge_self _⟩

/-- **[BDeSS06f, §2.2]**, p. 15: the recursive outer product of `k` basis vectors; for `k = 0, 1, 2`
it is `1`, `e_{i}`, `e_{i} ∧ e_{j}`, and the `0`-vectors and `1`-vectors are the scalars and the
Clifford vectors. -/
theorem section_2_2_k_vectors {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (i j : Fin m) :
    metricWedgeList (metricBasis G) [] = 1 ∧ metricWedgeList (metricBasis G) [i] = metricBasis G i ∧
      metricWedgeList (metricBasis G) [i, j] = metricWedge (metricBasis G i) (metricBasis G j) ∧
      metricKVectors G 0 = Submodule.span ℝ {(1 : EuclideanCliffordAlgebra m)} ∧
      metricKVectors G 1 = LinearMap.range (CliffordAlgebra.ι (euclideanQuadraticForm m)) :=
  ⟨metricWedgeList_nil _, metricWedgeList_singleton _ i, metricWedgeList_pair _ i j,
    metricKVectors_zero, metricKVectors_one hG⟩

/-! ## §2.3: embeddings of `ℝᵐ` (pp. 15–17) -/

/-- **[BDeSS06f, §2.3]**, p. 15: `⟨eⱼ, eₖ⟩ = −eⱼ • eₖ = gⱼₖ`, `⟨x, y⟩ = gⱼₖxʲyᵏ`, a scalar
product. -/
theorem section_2_3_scalar_product {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (j k : Fin m) (x y : Fin m → ℝ) :
    metricInner G (Pi.single j 1) (Pi.single k 1) = G j k ∧
      metricDot (metricBasis G j) (metricBasis G k) = algebraMap ℝ _ (-G j k) ∧
      metricInner G x y = ∑ j, ∑ k, G j k * x j * y k ∧ metricInner G x y = metricInner G y x ∧
      (x ≠ 0 → 0 < metricInner G x x) :=
  ⟨metricInner_single_single G j k, metricDot_metricBasis hG j k, metricInner_eq_sum x y,
    metricInner_symm hG x y, fun hx => metricInner_self_pos hG hx⟩

/-- **[BDeSS06f, §2.3]**, p. 15: `‖x‖² = ⟨x, x⟩ = gⱼₖxʲxᵏ = −x • x = −x² = |x|₀²`. -/
theorem section_2_3_norm {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (x : Fin m → ℝ) :
    (metricSq G x = metricInner G x x ∧
        metricDot (metricVector G x) (metricVector G x) = algebraMap ℝ _ (-metricSq G x) ∧
        metricVector G x * metricVector G x = algebraMap ℝ _ (-metricSq G x)) ∧
      metricHermitianInner (1 ⊗ₜ metricVector G x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)
        (1 ⊗ₜ metricVector G x) = metricSq G x :=
  ⟨metricSq_eq_neg_sq hG x, metricHermitianInner_metricVector hG x⟩

/-- **[BDeSS06f, §2.3]**, pp. 15–16: spherical co-ordinates `x = rω`, `r = ‖x‖`, `ω` in the unit
sphere `S^{m−1} = {ω : −ω² = gⱼₖωʲωᵏ = 1}`. -/
theorem section_2_3_spherical {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (hm : 0 < m)
    (x : Fin m → ℝ) (ω : Fin m → ℝ) :
    (∃ ω ∈ metricUnitSphere G, x = √(metricSq G x) • ω) ∧
      (ω ∈ metricUnitSphere G ↔ metricVector G ω * metricVector G ω = -1) :=
  ⟨exists_eq_smul_metricUnitSphere hG hm x, mem_metricUnitSphere_iff hG ω⟩

/-- **[BDeSS06f, §2.3]**, p. 16: an orthogonal `A` with `AᵀGA = diag(λ₁, …, λₘ)`, `λⱼ > 0`. -/
theorem section_2_3_eigen {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    (metricEigenMatrix hG)ᵀ * metricEigenMatrix hG = 1 ∧
      (metricEigenMatrix hG)ᵀ * G * metricEigenMatrix hG = diagonal (metricEigenvalue hG) ∧
      ∀ j, 0 < metricEigenvalue hG j :=
  ⟨metricEigenMatrix_transpose_mul_self hG, transpose_mul_mul_metricEigenMatrix hG,
    metricEigenvalue_pos hG⟩

/-- **[BDeSS06f, §2.3]**, p. 16: `(Eⱼ) = (eⱼ)A`; `x = (eⱼ)(xʲ) = (Eⱼ)(Xʲ)` with `(x) = A(X)`,
`(X) = Aᵀ(x)`, and `⟨x, y⟩ = (x)ᵀG(y) = ∑ⱼ λⱼXʲYʲ`. -/
theorem section_2_3_eigen_coordinates {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (x y : Fin m → ℝ) :
    (metricVector G x = ∑ j, ((metricEigenMatrix hG)ᵀ *ᵥ x) j • metricEigenBasis hG j ∧
        x = metricEigenMatrix hG *ᵥ ((metricEigenMatrix hG)ᵀ *ᵥ x)) ∧
      metricInner G x y = ∑ j, metricEigenvalue hG j * ((metricEigenMatrix hG)ᵀ *ᵥ x) j *
        ((metricEigenMatrix hG)ᵀ *ᵥ y) j :=
  ⟨metricVector_eq_sum_eigen hG x, metricInner_eq_sum_eigen hG x y⟩

/-- **[BDeSS06f, §2.3]**, p. 16: `⟨Eⱼ, Eₖ⟩ = 0` (`j ≠ k`), `⟨Eⱼ, Eⱼ⟩ = λⱼ`, and
`EⱼEₖ + EₖEⱼ = −2λⱼδⱼₖ`. -/
theorem section_2_3_eigen_relations {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (j k : Fin m) :
    metricInner G (metricEigenMatrix hG *ᵥ Pi.single j 1) (metricEigenMatrix hG *ᵥ Pi.single k 1) =
        (if j = k then metricEigenvalue hG j else 0) ∧
      metricEigenBasis hG j * metricEigenBasis hG k + metricEigenBasis hG k * metricEigenBasis hG j =
        algebraMap ℝ _ (-2 * if j = k then metricEigenvalue hG j else 0) :=
  ⟨metricInner_eigen hG j k, metricEigenBasis_mul_add hG j k⟩

/-- **[BDeSS06f, §2.3]**, p. 16: `ηⱼ = Eⱼ/√λⱼ` is an orthonormal frame, `⟨ηⱼ, ηₖ⟩ = δⱼₖ`. -/
theorem section_2_3_orthonormal {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (j k : Fin m) :
    metricOrthoFrame hG j = metricVector G (metricOrthoVector hG j) ∧
      metricInner G (metricOrthoVector hG j) (metricOrthoVector hG k) = if j = k then 1 else 0 :=
  ⟨metricOrthoFrame_eq_metricVector hG j, metricInner_orthoVector hG j k⟩

/-- **[BDeSS06f, §2.3]**, p. 17: `x = ∑ⱼ x'ʲηⱼ = ∑ⱼ ⟨ηⱼ, x⟩ηⱼ`. -/
theorem section_2_3_frame_expansion {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (x : Fin m → ℝ) :
    metricVector G x = ∑ j, metricPrimeCoord hG x j • metricOrthoFrame hG j ∧
      ∀ j, metricPrimeCoord hG x j = metricInner G (metricOrthoVector hG j) x :=
  ⟨metricVector_eq_sum_orthoFrame hG x, metricPrimeCoord_eq_metricInner hG x⟩

/-- **[BDeSS06f, §2.3]**, p. 17: `(x') = P(X)`, `(X) = P⁻¹(x')`, `(x) = AP⁻¹(x')`,
`(x') = PAᵀ(x)`, `P = diag(√λ₁, …, √λₘ)`. -/
theorem section_2_3_coordinates {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (x : Fin m → ℝ) :
    (∀ j, metricPrimeCoord hG x j =
        √(metricEigenvalue hG j) * ((metricEigenMatrix hG)ᵀ *ᵥ x) j) ∧
      ((metricEigenMatrix hG)ᵀ *ᵥ x =
          diagonal (fun j => (√(metricEigenvalue hG j))⁻¹) *ᵥ metricPrimeCoord hG x ∧
        x = metricEigenMatrix hG *ᵥ (diagonal (fun j => (√(metricEigenvalue hG j))⁻¹) *ᵥ
          metricPrimeCoord hG x)) ∧
      metricPrimeCoord hG x = (metricEigenScale hG * (metricEigenMatrix hG)ᵀ) *ᵥ x :=
  ⟨metricPrimeCoord_apply hG x, eigenCoord_eq_inv_prime hG x, rfl⟩

/-- **[BDeSS06f, §2.3]**, p. 17: in the `x'`-co-ordinates `⟨x, y⟩ = ∑ⱼ x'ʲy'ʲ`. -/
theorem section_2_3_prime_inner {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (x y : Fin m → ℝ) :
    metricInner G x y = metricPrimeCoord hG x ⬝ᵥ metricPrimeCoord hG y :=
  metricInner_eq_dotProduct_prime hG x y

/-! ## §2.4: Fischer duality and Fischer decomposition ([BDeSS06f, §2.4], pp. 17–22) -/

/-- **[BDeSS06f, §2.4]**, p. 17: the Fischer inner product
`(R, S) = [R†(g^{1j}∂ⱼ, …, g^{mj}∂ⱼ)[S]|ₓ₌₀]₀`: the substitution `xᵏ ↦ gᵏʲXⱼ`, then the Euclidean
Fischer form `R†(∂)[S]` at `0`, then the scalar part. -/
theorem section_2_4_fischer_inner {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (R S : CliffordPolynomial m) :
    metricFischerInner G R S = cliffordScalarCoord m
      (cliffordFischerInner (cliffordLinearSubst (fun j k => G⁻¹ j k) R) S) :=
  rfl

/-- **[BDeSS06f, (2.3)]**, p. 18: Fischer duality in the eigen-co-ordinates `X = Aᵀx`:
`Xʲ = Aₖⱼxᵏ ↦ Aₖⱼ gᵏⁱ ∂ₓᵢ = (AᵀG⁻¹A)ⱼₗ ∂_{Xˡ} = λⱼ⁻¹ ∂_{Xʲ}`. -/
theorem equation_2_3 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (j : Fin m)
    (F : CliffordPolynomial m) :
    ∑ k, metricEigenMatrix hG k j • ∑ i, G⁻¹ k i • polynomialPartialDerivative i
        (cliffordLinearSubst (fun a b => metricEigenMatrix hG b a) F) =
      (metricEigenvalue hG j)⁻¹ • cliffordLinearSubst (fun a b => metricEigenMatrix hG b a)
        (polynomialPartialDerivative j F) :=
  metricFischerDual_eigenCoordinate hG j F

/-- **[BDeSS06f, (2.3)]**, p. 18: `AᵀG⁻¹A = diag(1/λ₁, …, 1/λₘ)`. -/
theorem equation_2_3_matrix {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    (metricEigenMatrix hG)ᵀ * G⁻¹ * metricEigenMatrix hG =
      diagonal fun j => (metricEigenvalue hG j)⁻¹ :=
  transpose_mul_inv_mul_metricEigenMatrix hG

/-- **[BDeSS06f, Proposition 2.19]**, p. 18: the basis `E_A X^α` of `𝒫` is orthogonal for the
Fischer inner product,
`(E_A X^α, E_B X^β) = α! λ_{i₁} ⋯ λ_{i_h} (1/λ₁)^{α₁} ⋯ (1/λₘ)^{αₘ} δ_{A,B} δ_{α,β}`. -/
theorem proposition_2_19 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (A B : Finset (Fin m)) (α β : Fin m →₀ ℕ) :
    metricFischerInner G
        (CliffordPolynomial.tmul (metricEigenMonomial hG A) (metricEigenCoordinateMonomial hG α))
        (CliffordPolynomial.tmul (metricEigenMonomial hG B) (metricEigenCoordinateMonomial hG β)) =
      fischerWeight α * (∏ i ∈ A, metricEigenvalue hG i) *
        (∏ j, (metricEigenvalue hG j)⁻¹ ^ α j) * (if A = B then 1 else 0) *
          (if α = β then 1 else 0) :=
  metricFischerInner_eigenBasis hG A B α β

/-- **[BDeSS06f, Proposition 2.19]**, p. 18, as printed: `{E_A X^α : A ⊂ M, α ∈ ℕᵐ}` is a basis
of `𝒫`, orthogonal for the Fischer inner product, `(E_A X^α, E_B X^β) =
α! λ_{i₁} ⋯ λ_{i_h} (1/λ₁)^{α₁} ⋯ (1/λₘ)^{αₘ} δ_{(A,α),(B,β)}`. -/
theorem proposition_2_19_basis {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    (∀ A α, metricEigenPolynomialBasis hG (A, α) =
      CliffordPolynomial.tmul (metricEigenMonomial hG A) (metricEigenCoordinateMonomial hG α)) ∧
    ∀ p q, metricFischerInner G (metricEigenPolynomialBasis hG p) (metricEigenPolynomialBasis hG q) =
      fischerWeight p.2 * (∏ i ∈ p.1, metricEigenvalue hG i) *
        (∏ j, (metricEigenvalue hG j)⁻¹ ^ p.2 j) * (if p = q then 1 else 0) :=
  ⟨metricEigenPolynomialBasis_apply hG, metricEigenPolynomialBasis_orthogonal hG⟩

/-- **[BDeSS06f, Proposition 2.19]**, p. 18, in the proof: `EⱼEₖ + EₖEⱼ = −2λⱼδⱼₖ`. -/
theorem proposition_2_19_relation {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (j k : Fin m) :
    metricEigenBasis hG j * metricEigenBasis hG k + metricEigenBasis hG k * metricEigenBasis hG j =
      algebraMap ℝ _ (if j = k then -2 * metricEigenvalue hG j else 0) :=
  metricEigenBasis_anticomm hG j k

/-- **[BDeSS06f, Proposition 2.19]**, p. 18, in the proof: `E_A† = (−1)^{|A|} E_{i_h} ⋯ E_{i₁}`. -/
theorem proposition_2_19_conj {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (A : Finset (Fin m)) :
    cliffordConj (metricEigenMonomial hG A) =
      ((-1 : ℝ) ^ A.card) • ((A.sort (· ≤ ·)).reverse.map (metricEigenBasis hG)).prod :=
  cliffordConj_metricEigenMonomial hG A

/-- **[BDeSS06f, Proposition 2.19]**, p. 18, in the proof:
`[E_A† E_B]₀ = λ_{i₁} λ_{i₂} ⋯ λ_{i_h} δ_{A,B}`. -/
theorem proposition_2_19_scalar {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (A B : Finset (Fin m)) :
    cliffordScalarCoord m (cliffordConj (metricEigenMonomial hG A) * metricEigenMonomial hG B) =
      if A = B then ∏ i ∈ A, metricEigenvalue hG i else 0 :=
  cliffordScalarCoord_cliffordConj_metricEigenMonomial_mul hG A B

/-- **[BDeSS06f, Proposition 2.20]**, p. 19: the Fischer inner product is positive definite. -/
theorem proposition_2_20 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {R : CliffordPolynomial m} (hR : R ≠ 0) : 0 < metricFischerInner G R R :=
  metricFischerInner_self_pos hG hR

/-- **[BDeSS06f, §2.4]**, p. 19: the spaces `𝒫_k` are orthogonal for the Fischer inner product
(here for the Clifford-valued pairing, whose scalar part it is). -/
theorem section_2_4_orthogonal {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {k l : ℕ}
    (hkl : k ≠ l) {R S : CliffordPolynomial m} (hR : R ∈ homogeneousCliffordSubmodule m k)
    (hS : S ∈ homogeneousCliffordSubmodule m l) : metricFischerPairing G R S = 0 :=
  metricFischerPairing_eq_zero_of_ne hG hkl hR hS

/-- **[BDeSS06f, §2.4]**, p. 19: the Dirac operator is the Fischer dual of `−x`:
`x = xʲeⱼ ↦ −gʲᵏ∂ₖeⱼ = −eᵏ∂ₖ = −∂`. -/
theorem section_2_4_dirac_dual {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    ∑ j, ∑ k, G⁻¹ j k • (-metricBasis G j) • polynomialPartialDerivative k f =
      -metricPolyDirac G f :=
  metricFischerDual_position hG f

/-- **[BDeSS06f, §2.4]**, p. 19: the `g`-Laplacian is the Fischer dual of `−x² = gⱼₖxʲxᵏ`:
`gⱼₖ gʲⁱ gᵏˡ = gⁱˡ`. -/
theorem section_2_4_laplacian_dual {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (i l : Fin m) : ∑ j, ∑ k, G j k * G⁻¹ j i * G⁻¹ k l = G⁻¹ i l :=
  sum_metric_mul_inv_mul_inv hG i l

/-- **[BDeSS06f, §2.4]**, p. 19: `x² = −‖x‖² = −gⱼₖxʲxᵏ`. -/
theorem section_2_4_position_sq {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    metricPolyPosition G (metricPolyPosition G f) = -metricPolyRadiusSq G f :=
  metricPolyPosition_metricPolyPosition hG f

/-- **[BDeSS06f, §2.4]**, p. 19: the Dirac operator factorizes the `g`-Laplacian,
`∂² = −Δ_g`, `Δ_g = gʲᵏ∂²ⱼₖ`. -/
theorem section_2_4_dirac_sq {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    metricPolyDirac G (metricPolyDirac G f) = -metricPolyLaplacian G f :=
  metricPolyDirac_metricPolyDirac hG f

/-- **[BDeSS06f, Theorem 2.24]**, p. 21, for `k = 0`: `𝒫₀ = M⁺_ℓ(0)`. -/
theorem theorem_2_24_zero {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {R : CliffordPolynomial m} (hR : R ∈ homogeneousCliffordSubmodule m 0) :
    R ∈ metricMonogenicSubmodule G 0 :=
  mem_metricMonogenicSubmodule_zero hG hR

/-- **[BDeSS06f, Theorem 2.24 (i)]**, p. 21, the Fischer decomposition: every `R_k ∈ 𝒫_k`,
`k ≥ 1`, is uniquely `P_k + xR_{k−1}`, `P_k ∈ M⁺_ℓ(k)`, `R_{k−1} ∈ 𝒫_{k−1}`. -/
theorem theorem_2_24_i {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {k : ℕ} {R : CliffordPolynomial m} (hR : R ∈ homogeneousCliffordSubmodule m (k + 1)) :
    ∃! p : CliffordPolynomial m × CliffordPolynomial m,
      p.1 ∈ metricMonogenicSubmodule G (k + 1) ∧ p.2 ∈ homogeneousCliffordSubmodule m k ∧
        R = p.1 + metricPolyPosition G p.2 :=
  metricFischer_exists_unique hm hG hR

/-- **[BDeSS06f, (2.4)]**, p. 21: `(xR_{k−1}, S_k) = −(R_{k−1}, ∂[S_k])`, for any `R`, `S`. -/
theorem equation_2_4 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (R S : CliffordPolynomial m) :
    metricFischerPairing G (metricPolyPosition G R) S =
      -metricFischerPairing G R (metricPolyDirac G S) :=
  metricFischerPairing_metricPolyPosition hG R S

/-- **[BDeSS06f, Theorem 2.24 (ii)]**, p. 21: `𝒫_k = M⁺_ℓ(k) + x𝒫_{k−1}`. -/
theorem theorem_2_24_ii_sup {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (k : ℕ) :
    metricMonogenicSubmodule G (k + 1) ⊔
        ((homogeneousCliffordSubmodule m k).restrictScalars ℝ).map (metricPolyPosition G) =
      (homogeneousCliffordSubmodule m (k + 1)).restrictScalars ℝ :=
  metricFischer_sup hm hG k

/-- **[BDeSS06f, Theorem 2.24 (ii)]**, p. 21: the sum `M⁺_ℓ(k) ⊕ x𝒫_{k−1}` is direct. -/
theorem theorem_2_24_ii_disjoint {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (k : ℕ) :
    Disjoint (metricMonogenicSubmodule G (k + 1))
      (((homogeneousCliffordSubmodule m k).restrictScalars ℝ).map (metricPolyPosition G)) :=
  metricFischer_disjoint hG (k + 1) _

/-- **[BDeSS06f, Theorem 2.24 (ii)]**, p. 21: the sum is orthogonal, `(xR, P_k) = 0`. -/
theorem theorem_2_24_ii_orthogonal {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ metricMonogenicSubmodule G k)
    (R : CliffordPolynomial m) : metricFischerPairing G (metricPolyPosition G R) P = 0 :=
  metricFischerPairing_metricPolyPosition_monogenic hG hP R

/-- **[BDeSS06f, Theorem 2.25]**, p. 22, the monogenic decomposition, existence:
`R_k = ∑_{s=0}^{k} xˢ P_{k−s}`, `P_{k−s} ∈ M⁺_ℓ(k − s)`. -/
theorem theorem_2_25_exists {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) {k : ℕ} {R : CliffordPolynomial m}
    (hR : R ∈ homogeneousCliffordSubmodule m k) :
    ∃ P : ℕ → CliffordPolynomial m,
      (∀ s ∈ Finset.range (k + 1), P s ∈ metricMonogenicSubmodule G (k - s)) ∧
        R = ∑ s ∈ Finset.range (k + 1), (metricPolyPosition G ^ s) (P s) :=
  metricMonogenicDecomposition_exists hm hG hR

/-- **[BDeSS06f, Theorem 2.25]**, p. 22, uniqueness. -/
theorem theorem_2_25_unique {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) {k : ℕ} {P P' : ℕ → CliffordPolynomial m}
    (hP : ∀ s ∈ Finset.range (k + 1), P s ∈ metricMonogenicSubmodule G (k - s))
    (hP' : ∀ s ∈ Finset.range (k + 1), P' s ∈ metricMonogenicSubmodule G (k - s))
    (h : ∑ s ∈ Finset.range (k + 1), (metricPolyPosition G ^ s) (P s) =
      ∑ s ∈ Finset.range (k + 1), (metricPolyPosition G ^ s) (P' s)) :
    ∀ s ∈ Finset.range (k + 1), P s = P' s :=
  metricMonogenicDecomposition_unique hm hG hP hP' h

/-- **[BDeSS06f, Theorem 2.25]**, p. 22, orthogonality: `(xˢP, xᵗQ) = 0` for `s ≠ t`. -/
theorem theorem_2_25_orthogonal {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {k l : ℕ} {P Q : CliffordPolynomial m} (hP : P ∈ metricMonogenicSubmodule G k)
    (hQ : Q ∈ metricMonogenicSubmodule G l) {s t : ℕ} (hst : s ≠ t) :
    metricFischerPairing G ((metricPolyPosition G ^ s) P) ((metricPolyPosition G ^ t) Q) = 0 :=
  metricFischerPairing_positionPower_eq_zero hG hP hQ hst

/-! ## §2.5: The Euler and angular Dirac operators ([BDeSS06f, §2.5], pp. 22–27) -/

/-- **[BDeSS06f, Proposition 2.27, (2.5)]**, p. 22: `x∂ = −E − Γ`, with
`Γ = −½xʲ∂ₖ(eⱼeᵏ − eᵏeⱼ)` (Definition 2.26). -/
theorem proposition_2_27 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    metricPolyPosition G (metricPolyDirac G f) = -polynomialEuler f - metricPolyAngular G f :=
  metricPolyPosition_metricPolyDirac hG f

/-- **[BDeSS06f, Proposition 2.27]**, p. 22: `−E = x • ∂ = ½∑ⱼₖ{eⱼ, eᵏ}xʲ∂ₖ`. -/
theorem proposition_2_27_inner {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    (1 / 2 : ℝ) • ∑ j, ∑ k, (metricBasis G j * metricDualBasis G k +
      metricDualBasis G k * metricBasis G j) •
        polynomialCoordinateMultiplication j (polynomialPartialDerivative k f) =
      -polynomialEuler f :=
  metricPolyInnerPositionDirac hG f

/-- **[BDeSS06f, Proposition 2.27]**, p. 22: `−E = [x∂]₀`: `[eⱼeᵏ]₀ = −δⱼᵏ`. -/
theorem proposition_2_27_scalar {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (j k : Fin m) :
    cliffordScalarCoord m (metricBasis G j * metricDualBasis G k) = -(if j = k then 1 else 0) :=
  cliffordScalarCoord_metricBasis_mul_dualBasis hG j k

/-- **[BDeSS06f, Proposition 2.27]**, p. 22: `−Γ = x ∧ ∂` has no scalar part:
`[eⱼeᵏ − eᵏeⱼ]₀ = 0`. -/
theorem proposition_2_27_bivector {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (j k : Fin m) :
    cliffordScalarCoord m (metricBasis G j * metricDualBasis G k -
      metricDualBasis G k * metricBasis G j) = 0 :=
  cliffordScalarCoord_metricBasis_commutator G j k

/-- **[BDeSS06f, Proposition 2.28 (i)]**, p. 23: `E[R_k] = kR_k`. -/
theorem proposition_2_28_i {m k : ℕ} {R : CliffordPolynomial m}
    (hR : R ∈ homogeneousCliffordSubmodule m k) : polynomialEuler R = (k : ℝ) • R :=
  polynomialEuler_eq_smul_of_mem_homogeneous hR

/-- **[BDeSS06f, Proposition 2.28 (ii)]**, p. 23: `Γ[P_k] = −kP_k` for `P_k ∈ M⁺_ℓ(k)`. -/
theorem proposition_2_28_ii {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ metricMonogenicSubmodule G k) :
    metricPolyAngular G P = -(k : ℝ) • P :=
  metricPolyAngular_of_mem_metricMonogenic hG hP

/-- **[BDeSS06f, Proposition 2.30]**, p. 23 (Remark 2.29): a Clifford polynomial operator `A` is
homogeneous of degree `ℓ`, `A[𝒫_k] ⊂ 𝒫_{k+ℓ}`, if and only if `[E, A] = ℓA`. -/
theorem proposition_2_30 {m : ℕ} (A : Module.End ℝ (CliffordPolynomial m)) (ℓ : ℤ) :
    IsHomogeneousOperator A ℓ ↔
      polynomialEulerEnd m * A - A * polynomialEulerEnd m = (ℓ : ℝ) • A :=
  isHomogeneousOperator_iff A ℓ

/-- **[BDeSS06f, Proposition 2.30]**, p. 23, the converse in the proof: `[E, B] = λB` gives
`E(B[R_k]) = (k + λ)B[R_k]`, so `B[R_k]` is `0` or in `𝒫_{k+λ}`. -/
theorem proposition_2_30_converse {m : ℕ} (B : Module.End ℝ (CliffordPolynomial m)) (c : ℝ)
    (h : polynomialEulerEnd m * B - B * polynomialEulerEnd m = c • B) {k : ℕ}
    {f : CliffordPolynomial m} (hf : f ∈ homogeneousCliffordSubmodule m k) :
    B f = 0 ∨ ∃ l : ℕ, (l : ℝ) = k + c ∧ B f ∈ homogeneousCliffordSubmodule m l :=
  homogeneous_of_euler_commutator B c h hf

/-- **[BDeSS06f, Lemma 2.31]**, p. 23: `∂[x] = −m`. -/
theorem lemma_2_31 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    metricPolyDirac G (metricPolyPosition G (CliffordPolynomial.ofClifford 1)) =
      -(m : ℝ) • CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m) :=
  metricPolyDirac_metricPolyPosition_one hG

/-- **[BDeSS06f, Proposition 2.32, (2.6)]**, p. 24: `x∂ + ∂x = −2E − m`. -/
theorem proposition_2_32_anticomm {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    metricPolyPosition G (metricPolyDirac G f) + metricPolyDirac G (metricPolyPosition G f) =
      -((2 : ℝ) • polynomialEuler f) - (m : ℝ) • f :=
  metricPolyPosition_dirac_add_dirac_position hG f

/-- **[BDeSS06f, Proposition 2.32, (2.6)]**, p. 24: `∂x = −E − m + Γ`. -/
theorem proposition_2_32 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    metricPolyDirac G (metricPolyPosition G f) =
      -polynomialEuler f - (m : ℝ) • f + metricPolyAngular G f :=
  metricPolyDirac_metricPolyPosition hG f

/-- **[BDeSS06f, Corollary 2.34]**, p. 25: `Γ[xP_k] = (k + m − 1)xP_k` for `P_k ∈ M⁺_ℓ(k)`. -/
theorem corollary_2_34 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ metricMonogenicSubmodule G k) :
    metricPolyAngular G (metricPolyPosition G P) = ((k : ℝ) + m - 1) • metricPolyPosition G P :=
  metricPolyAngular_metricPolyPosition hG hP

/-- **[BDeSS06f, Theorem 2.37 (i)]**, p. 27: `E[xˢP_k] = (s + k)xˢP_k`. -/
theorem theorem_2_37_i {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) (s : ℕ) :
    polynomialEuler ((metricPolyPosition G ^ s) P) =
      ((s : ℝ) + k) • (metricPolyPosition G ^ s) P :=
  polynomialEuler_metricPolyPosition_pow hG hP s

/-- **[BDeSS06f, Theorem 2.37 (ii)]**, p. 27: `Γ[x^{2s}P_k] = −kx^{2s}P_k`. -/
theorem theorem_2_37_ii {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ metricMonogenicSubmodule G k) (s : ℕ) :
    metricPolyAngular G ((metricPolyPosition G ^ (2 * s)) P) =
      -(k : ℝ) • (metricPolyPosition G ^ (2 * s)) P :=
  metricPolyAngular_positionPower_even hG hP s

/-- **[BDeSS06f, Theorem 2.37 (iii)]**, p. 27: `Γ[x^{2s+1}P_k] = (k + m − 1)x^{2s+1}P_k`. -/
theorem theorem_2_37_iii {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ metricMonogenicSubmodule G k) (s : ℕ) :
    metricPolyAngular G ((metricPolyPosition G ^ (2 * s + 1)) P) =
      ((k : ℝ) + m - 1) • (metricPolyPosition G ^ (2 * s + 1)) P :=
  metricPolyAngular_positionPower_odd hG hP s

/-- **[BDeSS06f, Theorem 2.38]**, p. 27: `∂[xˢP_k] = B_{s,k}x^{s−1}P_k`, `s ≥ 1`, with
`B_{s,k} = −s` for `s` even and `−(s − 1 + 2k + m)` for `s` odd. -/
theorem theorem_2_38 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ metricMonogenicSubmodule G k) (s : ℕ) :
    metricPolyDirac G ((metricPolyPosition G ^ (s + 1)) P) =
      metricDiracPowerConstant m k (s + 1) • (metricPolyPosition G ^ s) P ∧
    metricDiracPowerConstant m k (s + 1) = if Even (s + 1) then -((s + 1 : ℕ) : ℝ)
      else -(((s + 1 : ℕ) : ℝ) - 1 + 2 * k + m) :=
  ⟨metricPolyDirac_positionPower_succ hG hP s, rfl⟩

/-- **[BDeSS06f, Theorem 2.38]**, p. 27, the proof: `∂[x^{2s}P_k] = −2s x^{2s−1}P_k`. -/
theorem theorem_2_38_even {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ metricMonogenicSubmodule G k) (s : ℕ) :
    metricPolyDirac G ((metricPolyPosition G ^ (2 * s + 2)) P) =
      -(2 * ((s : ℝ) + 1)) • (metricPolyPosition G ^ (2 * s + 1)) P :=
  metricPolyDirac_positionPower_even hG hP s

/-- **[BDeSS06f, Theorem 2.38]**, p. 27, the proof: `∂[x^{2s+1}P_k] = −(2s + 2k + m)x^{2s}P_k`. -/
theorem theorem_2_38_odd {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ metricMonogenicSubmodule G k) (s : ℕ) :
    metricPolyDirac G ((metricPolyPosition G ^ (2 * s + 1)) P) =
      -(2 * (s : ℝ) + 2 * k + m) • (metricPolyPosition G ^ (2 * s)) P :=
  metricPolyDirac_positionPower_odd hG hP s

/-! ## §2.6: Solid `g`-spherical harmonics ([BDeSS06f, §2.6], pp. 32–34) -/

/-- **[BDeSS06f, §2.6]**, p. 33: `M⁺_ℓ(k) ⊂ H(k)` (Definition 2.44). -/
theorem section_2_6_left_monogenic {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (k : ℕ) : metricMonogenicSubmodule G k ≤ metricHarmonicSubmodule G k :=
  metricMonogenic_le_metricHarmonic hG k

/-- **[BDeSS06f, §2.6]**, p. 33: `M⁺_r(k) ⊂ H(k)`. -/
theorem section_2_6_right_monogenic {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (k : ℕ) : metricRightMonogenicSubmodule G k ≤ metricHarmonicSubmodule G k :=
  metricRightMonogenic_le_metricHarmonic hG k

/-- **[BDeSS06f, §2.6]**, p. 33: for `P_{k−1} ∈ M⁺_ℓ(k − 1)`,
`Δ_g[xP_{k−1}] = (−∂²)[xP_{k−1}] = ∂[(2k − 2 + m)P_{k−1}] = 0`, so `xP_{k−1} ∈ H(k)`. -/
theorem section_2_6_position {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ metricMonogenicSubmodule G k) :
    (metricPolyLaplacian G (metricPolyPosition G P) =
        metricPolyDirac G ((2 * (k : ℝ) + m) • P) ∧
      metricPolyLaplacian G (metricPolyPosition G P) = 0) ∧
    metricPolyPosition G P ∈ metricHarmonicSubmodule G (k + 1) :=
  ⟨metricPolyLaplacian_metricPolyPosition hG hP, metricPolyPosition_mem_metricHarmonic hG hP⟩

/-- **[BDeSS06f, Proposition 2.45]**, p. 33: `H(k) = M⁺_ℓ(k) ⊕ xM⁺_ℓ(k − 1)`, `k ≥ 1`. -/
theorem proposition_2_45 {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (k : ℕ) :
    metricHarmonicSubmodule G (k + 1) =
        metricMonogenicSubmodule G (k + 1) ⊔
          (metricMonogenicSubmodule G k).map (metricPolyPosition G) ∧
      Disjoint (metricMonogenicSubmodule G (k + 1))
        ((metricMonogenicSubmodule G k).map (metricPolyPosition G)) :=
  ⟨metricHarmonic_sup hm hG k, metricHarmonic_disjoint hG k⟩

/-- **[BDeSS06f, Proposition 2.45]**, p. 33, the proof: for `S_k ∈ H(k)`,
`P_{k−1} = ∂[S_k] ∈ M⁺_ℓ(k − 1)` and `R_k = S_k + xP_{k−1}/(m + 2k − 2)` is left monogenic. -/
theorem proposition_2_45_projection {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) {k : ℕ} {S : CliffordPolynomial m}
    (hS : S ∈ metricHarmonicSubmodule G (k + 1)) :
    metricPolyDirac G S ∈ metricMonogenicSubmodule G k ∧
      S + ((m : ℝ) + 2 * ((k : ℝ) + 1) - 2)⁻¹ • metricPolyPosition G (metricPolyDirac G S) ∈
        metricMonogenicSubmodule G (k + 1) :=
  ⟨metricPolyDirac_mem_metricMonogenic hG hS, metricHarmonic_add_mem_metricMonogenic hm hG hS⟩

/-- **[BDeSS06f, Theorem 2.46]**, p. 33, the proof: `−Δ_g` is the Fischer dual of `x²`,
`(x²R_{k−2}, S_k) = −(R_{k−2}, Δ_g[S_k])`. -/
theorem theorem_2_46_duality {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (R S : CliffordPolynomial m) :
    metricFischerPairing G (metricPolyPosition G (metricPolyPosition G R)) S =
      -metricFischerPairing G R (metricPolyLaplacian G S) :=
  metricFischerPairing_metricPolyPosition_sq hG R S

/-- **[BDeSS06f, Theorem 2.46]**, p. 33, the proof: `R_k = S_k + ‖x‖²R_{k−2}` uniquely,
`S_k ∈ H(k)`, `R_{k−2} ∈ 𝒫_{k−2}`, `k ≥ 2`. -/
theorem theorem_2_46_step {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {k : ℕ} {R : CliffordPolynomial m} (hR : R ∈ homogeneousCliffordSubmodule m (k + 2)) :
    ∃! p : CliffordPolynomial m × CliffordPolynomial m,
      p.1 ∈ metricHarmonicSubmodule G (k + 2) ∧ p.2 ∈ homogeneousCliffordSubmodule m k ∧
        R = p.1 + metricPolyRadiusSq G p.2 :=
  metricHarmonicFischer_exists_unique hm hG hR

/-- **[BDeSS06f, Theorem 2.46]**, p. 33, the g-harmonic Fischer decomposition, existence:
`R_k = ∑_{2s ≤ k} ‖x‖^{2s} S_{k−2s}`, `S_{k−2s} ∈ H(k − 2s)`. -/
theorem theorem_2_46_exists {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) {k : ℕ} {R : CliffordPolynomial m}
    (hR : R ∈ homogeneousCliffordSubmodule m k) :
    ∃ S : ℕ → CliffordPolynomial m,
      (∀ s ∈ Finset.range (k / 2 + 1), S s ∈ metricHarmonicSubmodule G (k - 2 * s)) ∧
        R = ∑ s ∈ Finset.range (k / 2 + 1), (metricPolyRadiusSq G ^ s) (S s) :=
  metricHarmonicDecomposition_exists hm hG hR

/-- **[BDeSS06f, Theorem 2.46]**, p. 33, uniqueness. -/
theorem theorem_2_46_unique {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) {k : ℕ} {S S' : ℕ → CliffordPolynomial m}
    (hS : ∀ s ∈ Finset.range (k / 2 + 1), S s ∈ metricHarmonicSubmodule G (k - 2 * s))
    (hS' : ∀ s ∈ Finset.range (k / 2 + 1), S' s ∈ metricHarmonicSubmodule G (k - 2 * s))
    (h : ∑ s ∈ Finset.range (k / 2 + 1), (metricPolyRadiusSq G ^ s) (S s) =
      ∑ s ∈ Finset.range (k / 2 + 1), (metricPolyRadiusSq G ^ s) (S' s)) :
    ∀ s ∈ Finset.range (k / 2 + 1), S s = S' s :=
  metricHarmonicDecomposition_unique hm hG hS hS' h

/-! ## §2.4 (function level): the orthonormal frame, monogenicity -/

/-- **[BDeSS06f, Lemma 2.21]**, p. 20: with respect to the orthonormal frame `ηⱼ`, in the
co-ordinates `x' = PAᵀx`, `∂ = ∑ⱼ ∂_{x'ʲ} ηⱼ`. -/
theorem lemma_2_21 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    metricDirac G f x = ∑ j, metricOrthoFrame hG j *
      smoothPartial j (fun x' => f ((metricEigenFactor hG)⁻¹ *ᵥ x')) (metricPrimeCoord hG x) :=
  metricDirac_eq_sum_metricOrthoFrame hG hf

/-- **[BDeSS06f, Definition 2.22]**, p. 20: `∂† = −∂`, the right Dirac operator of `F†` being
`−(∂F)†`. -/
theorem definition_2_22_dagger {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    metricRightDirac G (fun y => cliffordConj (f y)) x = -cliffordConj (metricDirac G f x) :=
  metricRightDirac_cliffordConj hf

/-- **[BDeSS06f, Definition 2.22]**, p. 20: if `F` is left monogenic in an open region, its
Hermitian conjugate `F†` is right monogenic there. -/
theorem definition_2_22_right {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}
    (hΩ : IsOpen Ω) (hf : MetricMonogenicOn G f Ω) :
    MetricRightMonogenicOn G (fun y => cliffordConj (f y)) Ω :=
  hf.metricRightMonogenicOn_cliffordConj hΩ

/-! ## §2.5 (function level): the Euler and angular Dirac operators -/

/-- **[BDeSS06f, (2.5)]**, p. 22, on functions: `x∂ = −E − Γ`. -/
theorem equation_2_5_function {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    metricVector G x * metricDirac G f x = -smoothEuler f x - metricAngular G f x :=
  metricVector_mul_metricDirac hG f x

/-- **[BDeSS06f, (2.6)]**, p. 24, on functions: `x∂ + ∂x = −2E − m` and `∂x = −E − m + Γ`. -/
theorem equation_2_6_function {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    metricVector G x * metricDirac G f x + metricDirac G (fun y => metricVector G y * f y) x =
        -((2 : ℝ) • smoothEuler f x) - (m : ℝ) • f x ∧
      metricDirac G (fun y => metricVector G y * f y) x =
        -smoothEuler f x - (m : ℝ) • f x + metricAngular G f x :=
  ⟨metricDirac_metricVector_mul_add hG hf, metricDirac_metricVector_mul hG hf⟩

/-- **[BDeSS06f, Corollary 2.33]**, p. 25: `Δ_g = (E + m − Γ)(1/‖x‖²)(E + Γ)` in `ℝᵐ ∖ {0}`, for
`f` of class `C²` on an open set. -/
theorem corollary_2_33 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hf : CliffordContDiffOn 2 f U) {x : EuclideanPoint m} (hx : x ∈ U)
    (hx0 : x ≠ 0) :
    metricLaplacian G f x =
      smoothEuler (fun y => (metricSq G y)⁻¹ • (smoothEuler f y + metricAngular G f y)) x +
        (m : ℝ) • ((metricSq G x)⁻¹ • (smoothEuler f x + metricAngular G f x)) -
        metricAngular G (fun y => (metricSq G y)⁻¹ • (smoothEuler f y + metricAngular G f y))
          x :=
  metricLaplacian_eq_factorization hG hU hf hx hx0

/-- **[BDeSS06f, Lemma 2.35 (i)]**, p. 25: `∂_{xʲ}[r] = gⱼₖxᵏ/r`. -/
theorem lemma_2_35_i {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {x : EuclideanPoint m} (hx : x ≠ 0) (j : Fin m) :
    fderiv ℝ (metricNorm G) x (Pi.single j 1) = (∑ k, G j k * x k) / metricNorm G x :=
  fderiv_metricNorm_single hG hx j

/-- **[BDeSS06f, Lemma 2.35 (ii)]**, p. 25: `∂[r] = x/r`. -/
theorem lemma_2_35_ii {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {x : EuclideanPoint m} (hx : x ≠ 0) :
    metricDirac G (fun y => algebraMap ℝ _ (metricNorm G y)) x =
      (metricNorm G x)⁻¹ • metricVector G x :=
  metricDirac_metricNorm hG hx

/-- **[BDeSS06f, Lemma 2.36]**, p. 26: `E[r] = r`, `x∂[r] = −r`, `Γ[r] = 0`. -/
theorem lemma_2_36 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothEuler (fun y => algebraMap ℝ _ (metricNorm G y)) x = algebraMap ℝ _ (metricNorm G x) ∧
      metricVector G x * metricDirac G (fun y => algebraMap ℝ _ (metricNorm G y)) x =
        -algebraMap ℝ _ (metricNorm G x) ∧
      metricAngular G (fun y => algebraMap ℝ (EuclideanCliffordAlgebra m) (metricNorm G y)) x =
        0 :=
  ⟨smoothEuler_metricNorm hG hx, metricVector_mul_metricDirac_metricNorm hG hx,
    metricAngular_metricNorm hG hx⟩

/-- **[BDeSS06f, Proposition 2.39]**, p. 28: for a solid inner spherical monogenic `P_k`,
`Q_k(x) = x/‖x‖^m P_k(x/‖x‖²) = x/‖x‖^{2k+m} P_k(x)` is a solid outer spherical monogenic. -/
theorem proposition_2_39 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {k : ℕ}
    {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsMetricInnerSphericalMonogenic G k P) :
    IsMetricOuterSphericalMonogenic G k
        (fun x => (metricNorm G x ^ (2 * k + m))⁻¹ • (metricVector G x * P x)) ∧
      ∀ x, x ≠ 0 → (metricNorm G x ^ m)⁻¹ • (metricVector G x *
        P ((metricNorm G x ^ 2)⁻¹ • x)) =
        (metricNorm G x ^ (2 * k + m))⁻¹ • (metricVector G x * P x) :=
  hP.isMetricOuterSphericalMonogenic hG

/-- **[BDeSS06f, Proposition 2.39]**, p. 28, the converse, for `m ≥ 2` (corrected, see
*Errata*): for a solid outer spherical monogenic `Q̃_k`,
`P̃_k(x) = x/‖x‖^m Q̃_k(x/‖x‖²) = x‖x‖^{2k+m−2}Q̃_k(x)` is a solid inner spherical monogenic. -/
theorem proposition_2_39_converse {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (hm : 2 ≤ m) {k : ℕ} {Q : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hQ : IsMetricOuterSphericalMonogenic G k Q) :
    ∃ P, IsMetricInnerSphericalMonogenic G k P ∧ ∀ x, x ≠ 0 →
      P x = metricNorm G x ^ (2 * (k : ℝ) + m - 2) • (metricVector G x * Q x) ∧
      (metricNorm G x ^ m)⁻¹ • (metricVector G x * Q ((metricNorm G x ^ 2)⁻¹ • x)) =
        metricNorm G x ^ (2 * (k : ℝ) + m - 2) • (metricVector G x * Q x) :=
  hQ.exists_isMetricInnerSphericalMonogenic hG hm

/-- **[BDeSS06f, Proposition 2.40]**, p. 28: `E = r∂_r` in `ℝᵐ ∖ {0}`. -/
theorem proposition_2_40 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothEuler f x = metricNorm G x • metricRadialDeriv G f x :=
  smoothEuler_eq_metricNorm_smul_metricRadialDeriv hG hx hf

/-- **[BDeSS06f, (2.7)]**, p. 29: `∂_{xʲ} = (∂r/∂xʲ)∂_r + ∑ₖ (∂ωᵏ/∂xʲ)∂_{ωᵏ}`, for
`f(x) = F(r, ω)`. -/
theorem equation_2_7 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hx : x ≠ 0) (hF : DifferentiableAt ℝ (ckCoordinates F) (metricSphericalCoords G x))
    (j : Fin m) :
    smoothPartial j (fun y => F (metricSphericalCoords G y)) x =
      fderiv ℝ (metricNorm G) x (Pi.single j 1) •
          sphericalRadialPartial F (metricSphericalCoords G x) +
        ∑ k, fderiv ℝ (metricUnitPoint G) x (Pi.single j 1) k •
          sphericalOmegaPartial F k (metricSphericalCoords G x) :=
  smoothPartial_comp_metricSphericalCoords hG hx hF j

/-- **[BDeSS06f, proof of Proposition 2.40]**, p. 29: `∂ωᵏ/∂xʲ = (δⱼᵏ − ωᵏ∑ₜgⱼₜωᵗ)/r`, i.e.
`(1 − ωʲ∑ₜgⱼₜωᵗ)/r` for `k = j` and `−ωᵏ(∑ₜgⱼₜωᵗ)/r` for `k ≠ j`. -/
theorem proposition_2_40_omega {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {x : EuclideanPoint m} (hx : x ≠ 0) (j k : Fin m) :
    fderiv ℝ (metricUnitPoint G) x (Pi.single j 1) k =
      ((if j = k then 1 else 0) - metricUnitPoint G x k *
        ∑ t, G j t * metricUnitPoint G x t) / metricNorm G x :=
  fderiv_metricUnitPoint_single hG hx j k

/-- **[BDeSS06f, (2.8)]**, p. 29:
`∂_{xʲ} = (1/r)(∑ₜgⱼₜxᵗ)∂_r + (1/r)∂_{ωʲ} − (1/r)∑ₖωᵏ(∑ₜgⱼₜωᵗ)∂_{ωᵏ}`. -/
theorem equation_2_8 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hx : x ≠ 0) (hF : DifferentiableAt ℝ (ckCoordinates F) (metricSphericalCoords G x))
    (j : Fin m) :
    smoothPartial j (fun y => F (metricSphericalCoords G y)) x =
      ((metricNorm G x)⁻¹ * ∑ t, G j t * x t) •
          sphericalRadialPartial F (metricSphericalCoords G x) +
        (metricNorm G x)⁻¹ • sphericalOmegaPartial F j (metricSphericalCoords G x) -
        (metricNorm G x)⁻¹ • ∑ k, (metricUnitPoint G x k * ∑ t, G j t * metricUnitPoint G x t) •
          sphericalOmegaPartial F k (metricSphericalCoords G x) :=
  smoothPartial_comp_metricSphericalCoords_eq hG hx hF j

/-- **[BDeSS06f, Proposition 2.40]**, p. 29, in the spherical co-ordinates: `E = r∂_r`. -/
theorem proposition_2_40_spherical {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hx : x ≠ 0) (hF : DifferentiableAt ℝ (ckCoordinates F) (metricSphericalCoords G x)) :
    smoothEuler (fun y => F (metricSphericalCoords G y)) x =
      metricNorm G x • sphericalRadialPartial F (metricSphericalCoords G x) :=
  smoothEuler_comp_metricSphericalCoords hG hx hF

/-- **[BDeSS06f, Proposition 2.41]**, p. 30: `∂ = ω(∂_r + Γ/r)`, and `ω∂ = −(∂_r + Γ/r)`. -/
theorem proposition_2_41 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    metricDirac G f x = metricUnitVector G x *
        (metricRadialDeriv G f x + (metricNorm G x)⁻¹ • metricAngular G f x) ∧
      metricUnitVector G x * metricDirac G f x =
        -(metricRadialDeriv G f x + (metricNorm G x)⁻¹ • metricAngular G f x) :=
  ⟨metricDirac_eq_metricUnitVector_mul hG hx hf, metricUnitVector_mul_metricDirac hG hx hf⟩

/-- **[BDeSS06f, Lemma 2.42]**, p. 30: `Γ[ω] = (m − 1)ω`. -/
theorem lemma_2_42 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {x : EuclideanPoint m} (hx : x ≠ 0) :
    metricAngular G (metricUnitVector G) x = ((m : ℝ) - 1) • metricUnitVector G x :=
  metricAngular_metricUnitVector hG hx

/-- **[BDeSS06f, Proposition 2.43 (i)]**, p. 31: `Γω = ω(m − 1 − Γ)`. -/
theorem proposition_2_43_i {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    metricAngular G (fun y => metricUnitVector G y * f y) x =
      metricUnitVector G x * (((m : ℝ) - 1) • f x - metricAngular G f x) :=
  metricAngular_metricUnitVector_mul hG hx hf

/-- **[BDeSS06f, proof of Proposition 2.43]**, p. 31:
`∂ = ω∂_r − (ω/r)ω∑ⱼeʲ∂_{ωʲ} − (ω/r)∑ₖωᵏ∂_{ωᵏ}`, for `f(x) = F(r, ω)`. -/
theorem proposition_2_43_dirac {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hx : x ≠ 0) (hF : DifferentiableAt ℝ (ckCoordinates F) (metricSphericalCoords G x)) :
    metricDirac G (fun y => F (metricSphericalCoords G y)) x =
      metricUnitVector G x * sphericalRadialPartial F (metricSphericalCoords G x) -
        (metricNorm G x)⁻¹ • (metricUnitVector G x * (metricUnitVector G x *
          ∑ j, metricDualBasis G j * sphericalOmegaPartial F j (metricSphericalCoords G x))) -
        (metricNorm G x)⁻¹ • (metricUnitVector G x *
          ∑ k, metricUnitPoint G x k • sphericalOmegaPartial F k (metricSphericalCoords G x)) :=
  metricDirac_comp_metricSphericalCoords hG hx hF

/-- **[BDeSS06f, proof of Proposition 2.43]**, p. 31: `Γ = −ω∑ⱼeʲ∂_{ωʲ} − ∑ₖωᵏ∂_{ωᵏ}`. -/
theorem proposition_2_43_gamma {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hx : x ≠ 0) (hF : DifferentiableAt ℝ (ckCoordinates F) (metricSphericalCoords G x)) :
    metricAngular G (fun y => F (metricSphericalCoords G y)) x =
      -(metricUnitVector G x *
          ∑ j, metricDualBasis G j * sphericalOmegaPartial F j (metricSphericalCoords G x)) -
        ∑ k, metricUnitPoint G x k • sphericalOmegaPartial F k (metricSphericalCoords G x) :=
  metricAngular_comp_metricSphericalCoords hG hx hF

/-- **[BDeSS06f, proof of Proposition 2.43]**, p. 31: `eᵏω + ωeᵏ = −2ωᵏ`. -/
theorem proposition_2_43_anticommutator {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (x : EuclideanPoint m) (k : Fin m) :
    metricDualBasis G k * metricUnitVector G x + metricUnitVector G x * metricDualBasis G k =
      algebraMap ℝ _ (-2 * metricUnitPoint G x k) :=
  metricDualBasis_mul_metricVector_add hG _ k

/-- **[BDeSS06f, Proposition 2.43 (ii)]**, p. 31: `Γx = x(m − 1 − Γ)`. -/
theorem proposition_2_43_ii {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    metricAngular G (fun y => metricVector G y * f y) x =
      metricVector G x * (((m : ℝ) - 1) • f x - metricAngular G f x) :=
  metricAngular_metricVector_mul hG hf

/-- **[BDeSS06f, Proposition 2.43 (iii)]**, p. 31: `Γ∂ = ∂(m − 1 − Γ)`, for `f` of class `C²` on
an open set. -/
theorem proposition_2_43_iii {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hf : CliffordContDiffOn 2 f U) {x : EuclideanPoint m} (hx : x ∈ U) :
    metricAngular G (metricDirac G f) x =
      metricDirac G (fun y => ((m : ℝ) - 1) • f y - metricAngular G f y) x :=
  metricAngular_metricDirac hG hU hf hx

/-! ## §2.6 (function level): the `g`-Laplace–Beltrami operator -/

/-- **[BDeSS06f, §2.6]**, p. 34: `Δ_g = ∂_r² + ((m − 1)/r)∂_r + Δ*_g/r²` with
`Δ*_g = ((m − 2) − Γ)Γ`, for `f` of class `C²` on an open set, `x ≠ 0`. -/
theorem section_2_6_laplace_beltrami {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hf : CliffordContDiffOn 2 f U) {x : EuclideanPoint m} (hx : x ∈ U)
    (hx0 : x ≠ 0) :
    metricLaplacian G f x = metricRadialDeriv2 G f x +
      (((m : ℝ) - 1) / metricNorm G x) • metricRadialDeriv G f x +
      (metricNorm G x ^ 2)⁻¹ • metricLaplaceBeltrami G f x :=
  metricLaplacian_eq_radial hG hU hf hx hx0

/-- **[BDeSS06f, §2.6]**, p. 34: `[Γ, Δ*_g] = 0`, for `f` of class `C³` on an open set. -/
theorem section_2_6_commute_laplace_beltrami {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {U : Set (EuclideanPoint m)} (hU : IsOpen U) (hf : CliffordContDiffOn 3 f U)
    {x : EuclideanPoint m} (hx : x ∈ U) :
    metricAngular G (metricLaplaceBeltrami G f) x =
      metricLaplaceBeltrami G (metricAngular G f) x :=
  metricAngular_metricLaplaceBeltrami hG hU hf hx

/-- **[BDeSS06f, §2.6]**, p. 34: `[Γ, Δ_g] = 0`, for `f` of class `C³` on an open set. -/
theorem section_2_6_commute_laplace {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hf : CliffordContDiffOn 3 f U) {x : EuclideanPoint m} (hx : x ∈ U) :
    metricAngular G (metricLaplacian G f) x = metricLaplacian G (metricAngular G f) x :=
  metricAngular_metricLaplacian hG hU hf hx

/-! ## §2.7: The g-Fourier transform (pp. 34–38) -/

/-- **[BDeSS06f, §2.7]**, p. 34: `L₂(ℝᵐ, h(x) dxᴹ)`, with the Clifford-valued inner product
`⟨f, g⟩ = ∫ h f†g`, is a Hilbert–Clifford module. -/
theorem section_2_7_hilbert_module {m : ℕ} (h : EuclideanPoint m → ℝ≥0∞) :
    IsCliffordInner
        (cliffordL2Inner (n := m) ((volume : Measure (EuclideanPoint m)).withDensity h)) ∧
      ∀ f g : CliffordL2 ((volume : Measure (EuclideanPoint m)).withDensity h) m,
        cliffordL2Inner _ g f = cliffordConj (cliffordL2Inner _ f g) :=
  ⟨isCliffordInner_cliffordL2Inner _, cliffordL2Inner_comm _⟩

/-- **[BDeSS06f, §2.7]**, p. 35: `‖f‖₂² = [⟨f, f⟩]₀ = ∫ |f(x)|₀² dxᴹ`. -/
theorem section_2_7_norm {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m}
    (hf : Integrable fun x => cliffordPairingC m (f x) (f x)) :
    (∫ x, cliffordPairingC m (f x) (f x)) ∅ = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) :=
  integral_cliffordPairingC_self_empty hf

/-- **[BDeSS06f, §2.7]**, p. 35: the `g`-Fourier transform
`𝓕_g[f](y) = (2π)^{−m/2} ∫ exp(−i g_{jk}xʲyᵏ) f(x) dxᴹ`. -/
theorem section_2_7_fourier {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (y : EuclideanSpace ℝ (Fin m)) :
    metricCliffordFourier G f y = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) • ∫ x : EuclideanSpace ℝ (Fin m),
      Complex.exp (-(Complex.I * ∑ j, ∑ k, G j k * x j * y k)) • f x :=
  metricCliffordFourier_eq_sum f y

/-- **[BDeSS06f, §2.7]**, p. 35: by a classical argument `𝓕_g` extends to `L₂(ℝᵐ, dxᴹ)`: a
continuous
linear map on `L²` agreeing with `𝓕_g` on Schwartz functions. -/
theorem section_2_7_extension {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : 𝓢(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) :
    metricCliffordFourierL2 G hG (f.toLp 2) = (metricCliffordFourierSchwartz hG f).toLp 2 ∧
      ∀ y, metricCliffordFourierSchwartz hG f y = metricCliffordFourier G f y :=
  ⟨metricCliffordFourierL2_toLp hG f, metricCliffordFourierSchwartz_apply hG f⟩

/-- **[BDeSS06f, Proposition 2.47 (i)]**, p. 35: the multiplication rule
`𝓕_g[x f(x)](y) = i ∂_y 𝓕_g[f(x)](y)`, `x = xʲeⱼ`, `∂_y = eᵏ∂_{yᵏ}`. -/
theorem proposition_2_47_i {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : 𝓢(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) (y : EuclideanSpace ℝ (Fin m)) :
    metricCliffordFourier G (fun x => cliffordCoordMul (metricVecC G x) (f x)) y =
      Complex.I • metricDiracC G (metricCliffordFourier G f) y :=
  metricCliffordFourier_metricVecC_mul hG f y

/-- **[BDeSS06f, Proposition 2.47 (ii)]**, p. 35: the differentiation rule
`𝓕_g[∂ₓ f(x)](y) = i y 𝓕_g[f(x)](y)`. -/
theorem proposition_2_47_ii {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : 𝓢(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) (y : EuclideanSpace ℝ (Fin m)) :
    metricCliffordFourier G (metricDiracC G f) y =
      Complex.I • cliffordCoordMul (metricVecC G y) (metricCliffordFourier G f y) :=
  metricCliffordFourier_metricDiracC hG f y

/-- **[BDeSS06f, §2.7]**, p. 36: the classical Fourier transform
`𝓕[f](y) = (2π)^{−m/2} ∫ exp(−i∑ⱼxʲyʲ) f(x) dxᴹ` is `𝓕_g` for `g = 1`. -/
theorem section_2_7_classical {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m)
    (y : EuclideanSpace ℝ (Fin m)) :
    metricCliffordFourier 1 f y = ((2 * π) ^ (-(m : ℝ) / 2) : ℝ) •
      ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (-(Complex.I * ∑ j, x j * y j)) • f x :=
  metricCliffordFourier_one f y

/-- **[BDeSS06f, Proposition 2.48]**, p. 37:
`𝓕_g[f(xʲ)](yʲ) = (λ₁ ⋯ λₘ)^{−1/2} 𝓕[f(AP⁻¹(x'ʲ))](PAᵀ(yʲ))`. -/
theorem proposition_2_48 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (y : EuclideanSpace ℝ (Fin m)) :
    metricCliffordFourier G f y = (√(∏ j, metricEigenvalue hG j))⁻¹ • metricCliffordFourier 1
      (fun x' => f (WithLp.toLp 2 ((metricEigenFactor hG)⁻¹ *ᵥ WithLp.ofLp x')))
      (WithLp.toLp 2 (metricEigenFactor hG *ᵥ WithLp.ofLp y)) :=
  metricCliffordFourier_eq_eigen hG f y

/-- **[BDeSS06f, Theorem 2.49, (2.9)]**, p. 37: the Parseval formula
`⟨f, h⟩ = λ₁ ⋯ λₘ ⟨𝓕_g[f], 𝓕_g[h]⟩`, for Schwartz functions. -/
theorem theorem_2_49 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f h : 𝓢(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) :
    ∫ x, cliffordPairingC m (f x) (h x) = (∏ j, metricEigenvalue hG j) • ∫ y, cliffordPairingC m
      (metricCliffordFourier G f y) (metricCliffordFourier G h y) :=
  integral_cliffordPairingC_metricCliffordFourier_eigen hG f h

/-- **[BDeSS06f, Theorem 2.49, (2.9)]**, p. 37: the Parseval formula on `L₂(ℝᵐ, dxᴹ)`:
`‖f‖² = λ₁ ⋯ λₘ ‖𝓕_g[f]‖²` and `⟨f, h⟩ = λ₁ ⋯ λₘ ⟨𝓕_g[f], 𝓕_g[h]⟩`. -/
theorem theorem_2_49_L2 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f h : Lp (CliffordCoordVec m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ‖f‖ ^ 2 = G.det * ‖metricCliffordFourierL2 G hG f‖ ^ 2 ∧
      inner ℂ f h = (G.det : ℂ) * inner ℂ (metricCliffordFourierL2 G hG f)
        (metricCliffordFourierL2 G hG h) :=
  metricCliffordFourierL2_parseval hG f h

/-- **[BDeSS06f, Remark 2.50]**, p. 38: `𝓕_g[f(xʲ)](yʲ) = 𝓕[f(xʲ)](G(yʲ))`. -/
theorem remark_2_50 {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (y : EuclideanSpace ℝ (Fin m)) :
    metricCliffordFourier G f y = metricCliffordFourier 1 f (WithLp.toLp 2 (G *ᵥ WithLp.ofLp y)) :=
  metricCliffordFourier_eq_one f y

/-- **[BDeSS06f, Remark 2.50]**, p. 38, the shorter proof: `∫ (𝓕[f](Gy))† 𝓕[h](Gy) dy =
(λ₁ ⋯ λₘ)^{−1} ∫ (𝓕[f](u))† 𝓕[h](u) du = (λ₁ ⋯ λₘ)^{−1} ⟨f, h⟩`, `|det G| = λ₁ ⋯ λₘ`. -/
theorem remark_2_50_proof {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f h : 𝓢(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) :
    ∫ y : EuclideanSpace ℝ (Fin m), cliffordPairingC m
        (metricCliffordFourier 1 f (WithLp.toLp 2 (G *ᵥ WithLp.ofLp y)))
        (metricCliffordFourier 1 h (WithLp.toLp 2 (G *ᵥ WithLp.ofLp y))) =
      (G.det)⁻¹ • ∫ u : EuclideanSpace ℝ (Fin m), cliffordPairingC m (metricCliffordFourier 1 f u)
        (metricCliffordFourier 1 h u) ∧
    (G.det)⁻¹ • ∫ u : EuclideanSpace ℝ (Fin m), cliffordPairingC m (metricCliffordFourier 1 f u)
        (metricCliffordFourier 1 h u) = (G.det)⁻¹ • ∫ x, cliffordPairingC m (f x) (h x) :=
  integral_cliffordPairingC_metricCliffordFourier_one_comp hG f h

/-! ## §3.1: The basic language of Clifford differential forms ([BDeSS06f, §3.1], pp. 38–46) -/

/-- **[BDeSS06f, §3.1]**, p. 39: a Clifford form is `F = ∑_A F_A dx^A`. -/
theorem section_3_1_form {m : ℕ} (F : CliffordForm m) :
    ∑ A, formMul (formFun (F A)) (formBasis A) = F :=
  sum_formMul_formBasis F

/-- **[BDeSS06f, §3.1]**, p. 39: equivalently `F = ∑_B G_B e_B`, `G_B = ∑_A f_{A,B} dx^A` with
real coefficients `f_{A,B}`. -/
theorem section_3_1_form_clifford {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (F : CliffordForm m) (A : Finset (Fin m)) (x : EuclideanPoint m) :
    F A x = ∑ B, (metricCliffordBasis hG).repr (F A x) B • metricMonomial G B :=
  (sum_metricGradePart hG (F A x)).1.symm

/-- **[BDeSS06f, §3.1, (A1)]**, p. 39: `d(xʲF) = dxʲF + xʲ dF` for a `C¹` form. -/
theorem section_3_1_A1 {m : ℕ} {F : CliffordForm m} (hF : FormContDiff 1 F) (j : Fin m) :
    formExtDeriv (fun A y => y j • F A y) =
      formMul (formDx j) F + fun A y => y j • formExtDeriv F A y :=
  formExtDeriv_coordMul hF j

/-- **[BDeSS06f, §3.1, (A2)]**, p. 39: `d(dxʲF) = −dxʲ dF`. -/
theorem section_3_1_A2 {m : ℕ} (j : Fin m) (F : CliffordForm m) :
    formExtDeriv (formMul (formDx j) F) = -formMul (formDx j) (formExtDeriv F) := by
  rw [formMul_formDx, formMul_formDx]; exact formExtDeriv_formWedge j F

/-- **[BDeSS06f, §3.1, (A3)]**, p. 39: `d(eⱼF) = eⱼ dF` for a `C¹` form, `eⱼ` (indeed any Clifford
number) constant. -/
theorem section_3_1_A3 {m : ℕ} {F : CliffordForm m} (hF : FormContDiff 1 F)
    (a : EuclideanCliffordAlgebra m) :
    formExtDeriv (formMulLeft (fun _ => a) F) = formMulLeft (fun _ => a) (formExtDeriv F) :=
  formExtDeriv_cliffordMul hF a

/-- **[BDeSS06f, §3.1]**, p. 39: `d² = 0`, on `C²` forms. -/
theorem section_3_1_d_sq {m : ℕ} {F : CliffordForm m} (hF : FormContDiff 2 F) :
    formExtDeriv (formExtDeriv F) = 0 :=
  formExtDeriv_formExtDeriv hF

/-- **[BDeSS06f, §3.1]**, p. 39: `d = ∂ₓⱼ dxʲ`, `dF = ∑_A ∑ⱼ ∂ₓⱼ[F_A] dxʲ dx^A`. -/
theorem section_3_1_d {m : ℕ} (F : CliffordForm m) :
    formExtDeriv F = ∑ j, formMul (formDx j) (formPartial j F) ∧
      formExtDeriv F = ∑ A, ∑ j,
        formMul (formFun (smoothPartial j (F A))) (formMul (formDx j) (formBasis A)) :=
  ⟨formExtDeriv_eq_sum_formMul F, formExtDeriv_eq_sum_sum F⟩

/-- **[BDeSS06f, Theorem 3.1]** (Stokes's theorem), p. 39, for an `(m − 1)`-form of class `C¹` and
the metric ball `‖x − c‖ ≤ R`: `∫_{∂Σ} F = ∫_Σ dF`. -/
theorem theorem_3_1 {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (c : EuclideanPoint m) {R : ℝ} (hR : 0 < R) {F : CliffordForm m}
    {U : Set (EuclideanPoint m)} (hU : IsOpen U) (hsub : metricClosedBall G c R ⊆ U)
    (hF : ∀ j, ContDiffOn ℝ 1 (cliffordCoordinates (F (Finset.univ.erase j))) U) :
    metricSphereFormIntegral G c R F = ∫ x in metricBall G c R,
      euclideanCliffordCoordinateEquiv m (formExtDeriv F Finset.univ x) :=
  metricSphereFormIntegral_eq_integral hm hG c hR hU hsub hF

/-- **[BDeSS06f, Theorem 3.1]** (Stokes's theorem), p. 39, for an `(m − 1)`-form of class `C¹` and
the metric annulus `R₁ ≤ ‖x − c‖ ≤ R₂`. -/
theorem theorem_3_1_annulus {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (c : EuclideanPoint m) {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂) {F : CliffordForm m}
    {U : Set (EuclideanPoint m)} (hU : IsOpen U)
    (hsub : ∀ x, √(metricSq G (x - c)) ∈ Set.Icc R₁ R₂ → x ∈ U)
    (hF : ∀ j, ContDiffOn ℝ 1 (cliffordCoordinates (F (Finset.univ.erase j))) U) :
    metricSphereFormIntegral G c R₂ F - metricSphereFormIntegral G c R₁ F =
      ∫ x in metricAnnulus G c R₁ R₂,
        euclideanCliffordCoordinateEquiv m (formExtDeriv F Finset.univ x) :=
  metricSphereFormIntegral_sub_eq_integral hm hG c h1 h12 hU hsub hF

/-- **[BDeSS06f, Theorem 3.1]** (Stokes's theorem), p. 39, on a bounded domain `Ω = {ρ < 0}` with
smooth boundary, oriented by the outward normal: `∫_{∂Ω} F = ∫_Ω dF` for an `(m − 1)`-form `F`
of class `C¹` near `closure Ω`. -/
theorem theorem_3_1_domain {m : ℕ} (D : SmoothDomain m) {F : CliffordForm m}
    {U : Set (EuclideanPoint m)} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hF : ∀ j, ContDiffOn ℝ 1 (cliffordCoordinates (F (Finset.univ.erase j))) U) :
    domainFormIntegral D F = ∫ x in domainInner D,
      euclideanCliffordCoordinateEquiv m (formExtDeriv F Finset.univ x) :=
  domainFormIntegral_eq_integral D hU hsub hF

/-- **[BDeSS06f, Theorem 3.1]** (Stokes's theorem), p. 39, on an oriented `k`-surface given as a
smooth singular `k`-chain `c` of `ℝᵐ`, every `k ≥ 1`: `∫_{∂c} F = ∫_c dF` for a `(k − 1)`-form `F`
whose coefficients are `C¹` on an open set containing the simplices of `c`. -/
theorem theorem_3_1_chain {m p : ℕ} {F : CliffordForm m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U)
    (hF : ∀ A : Finset (Fin m), A.card = p → ContDiffOn ℝ 1 (cliffordCoordinates (F A)) U)
    (c : SingularChain (EuclideanPoint m) (p + 1))
    (hc : ∀ σ ∈ c.support, Set.MapsTo σ.1 (simplexSet (p + 1)) U) :
    cliffordChainIntegral (chainBoundary c) F = cliffordChainIntegral c (formExtDeriv F) :=
  cliffordChainIntegral_formExtDeriv hU hF c hc

/-- **[BDeSS06f, Theorem 3.1]**, p. 39, on the standard simplex `Δᵖ⁺¹` with its affine faces `Fᵢ`:
`∫_{Δᵖ⁺¹} dω = ∑ᵢ (−1)ⁱ ∫_{Δᵖ} Fᵢ*ω` for a `C¹` `p`-form with values in a Banach space. -/
theorem theorem_3_1_simplex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {p : ℕ} {ω : (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ) [⋀^Fin p]→L[ℝ] V}
    {U : Set (Fin (p + 1) → ℝ)} (hU : IsOpen U) (hΔ : simplexSet (p + 1) ⊆ U)
    (hω : ContDiffOn ℝ 1 ω U) :
    simplexIntegral (extDeriv ω) = ∑ i : Fin (p + 2), ((-1 : ℝ) ^ (i : ℕ)) •
      simplexIntegral (fun y => (ω (simplexFace p i y)).compContinuousLinearMap
        (simplexFaceLinear p i)) :=
  simplexIntegral_extDeriv hU hΔ hω

/-- **[BDeSS06f, §3.1]**, p. 39: `d = ∂ₓⱼ dxʲ` is the exterior derivative of the alternating forms,
`dF` read as a `(k + 1)`-form equals `d` of `F` read as a `k`-form, where `F` is differentiable. -/
theorem section_3_1_d_alternating {m k : ℕ} {F : CliffordForm m} {x : EuclideanPoint m}
    (hF : ∀ A : Finset (Fin m), A.card = k →
      DifferentiableAt ℝ (cliffordCoordinates (F A)) x) :
    cliffordFormAlt (k + 1) (formExtDeriv F) x = extDeriv (cliffordFormAlt k F) x :=
  cliffordFormAlt_formExtDeriv hF

/-- **[BDeSS06f, §3.1, (C1)]**, p. 40: `∂ₓⱼ⌋(xᵏF) = xᵏ ∂ₓⱼ⌋F`. -/
theorem section_3_1_C1 {m : ℕ} (j k : Fin m) (F : CliffordForm m) :
    formContract j (fun A y => y k • F A y) = fun A y => y k • formContract j F A y :=
  formContract_coordMul j k F

/-- **[BDeSS06f, §3.1, (C2)]**, p. 40: `∂ₓⱼ⌋(dxᵏF) = δⱼᵏF − dxᵏ ∂ₓⱼ⌋F`. -/
theorem section_3_1_C2 {m : ℕ} (j k : Fin m) (F : CliffordForm m) :
    formContract j (formMul (formDx k) F) =
      (if j = k then F else 0) - formMul (formDx k) (formContract j F) := by
  rw [formMul_formDx, formMul_formDx]; exact formContract_formWedge j k F

/-- **[BDeSS06f, §3.1, (3.1)]**, p. 40: the directional derivative along `v = vʲ ∂ₓⱼ`,
`v[F] = vʲ ∂ₓⱼ[F] = ∑_A v[F_A] dx^A`. -/
theorem section_3_1_directional {m : ℕ}
    (v : Fin m → EuclideanPoint m → EuclideanCliffordAlgebra m) (F : CliffordForm m) :
    formDirectional v F = ∑ A, formMul (formFun fun x => ∑ j, v j x * smoothPartial j (F A) x)
      (formBasis A) :=
  formDirectional_eq_sum v F

/-- **[BDeSS06f, §3.1]**, p. 40: the Lie derivative `𝓛_v = v⌋d + dv⌋` satisfies `𝓛_v d = d𝓛_v`
(for `v`, `F` of class `C³`). -/
theorem section_3_1_lie {m : ℕ} {v : Fin m → EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hv : ∀ j, CliffordContDiff 3 (v j)) {F : CliffordForm m} (hF : FormContDiff 3 F) :
    formLie v (formExtDeriv F) = formExtDeriv (formLie v F) :=
  formLie_formExtDeriv hv hF

/-- **[BDeSS06f, §3.1]**, p. 40: the Leray form `L(x, dx) = E⌋dx^M = ∑ⱼ (−1)^{j+1}xʲ dx^{M∖{j}}`
(indices from `0` here, `(−1)ʲ`). -/
theorem section_3_1_leray {m : ℕ} (A : Finset (Fin m)) (x : EuclideanPoint m) :
    lerayForm m A x =
      ∑ j, if A = Finset.univ.erase j then ((-1) ^ (j : ℕ) * x j) • 1 else 0 :=
  lerayForm_apply A x

/-- **[BDeSS06f, Proposition 3.2 (i)]**, p. 41: `dL(x, dx) = m dx^M`. -/
theorem proposition_3_2_i {m : ℕ} : formExtDeriv (lerayForm m) = (m : ℝ) • formVolume m :=
  formExtDeriv_lerayForm

/-- **[BDeSS06f, Proposition 3.2 (ii)]**, p. 41: `dx^M = (1/r) dr L(x, dx)`, `x ≠ 0`. -/
theorem proposition_3_2_ii {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {x : EuclideanPoint m} (hx : x ≠ 0) (A : Finset (Fin m)) :
    formVolume m A x = (√(metricSq G x))⁻¹ • formMul (formExtDeriv (formFun fun y =>
      algebraMap ℝ (EuclideanCliffordAlgebra m) √(metricSq G y))) (lerayForm m) A x :=
  formVolume_eq_inv_mul_dr_lerayForm hG hx A

/-- **[BDeSS06f, Proposition 3.2 (ii)]**, proof, p. 41: `2r dr = d(r²) = 2gⱼₖxᵏdxʲ` and
`r dr L(x, dx) = r² dx^M`. -/
theorem proposition_3_2_ii_proof {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    formExtDeriv (formFun fun y => algebraMap ℝ (EuclideanCliffordAlgebra m) (metricSq G y)) =
        (2 : ℝ) • radiusOneForm G ∧
      formMul (radiusOneForm G) (lerayForm m) = formSmulFun (metricSq G) (formVolume m) :=
  ⟨formExtDeriv_formFun_metricSq hG, formMul_radiusOneForm_lerayForm G⟩

/-- **[BDeSS06f, §3.1]**, p. 42: the Leray form is homogeneous of degree `m`,
`L(λx, d(λx)) = λᵐ L(x, dx)`. -/
theorem section_3_1_leray_homogeneous {m : ℕ} (l : ℝ) :
    formDilate l (lerayForm m) = l ^ m • lerayForm m :=
  formDilate_lerayForm l

/-- **[BDeSS06f, §3.1]**, p. 42: `dx^M = r^{m−1} dr L(ω, dω)`, `L(ω, dω) = L(x, dx)/rᵐ`. -/
theorem section_3_1_leray_unit {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {x : EuclideanPoint m} (hx : x ≠ 0) (A : Finset (Fin m)) :
    formVolume m A x = (√(metricSq G x)) ^ (m - 1) • formMul (formExtDeriv (formFun fun y =>
      algebraMap ℝ (EuclideanCliffordAlgebra m) √(metricSq G y))) (lerayFormUnit G) A x :=
  formVolume_eq_pow_mul_dr_lerayFormUnit hG hx A

/-- **[BDeSS06f, §3.1]**, p. 42: `dx^M = r^{m−1} dr L(ω, dω)` under the integral sign,
`∫_{ℝᵐ} f dx^M = ∫₀^∞ r^{m−1} ∫_{S^{m−1}} f(rω) L(ω, dω) dr`. -/
theorem section_3_1_polar {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : MeasureTheory.Integrable fun x => euclideanCliffordCoordinateEquiv m (f x)) :
    ∫ x, euclideanCliffordCoordinateEquiv m (f x) = ∫ r in Set.Ioi (0 : ℝ), r ^ (m - 1) •
      metricSphereFormIntegral G 0 1 (formMulLeft (fun x => f (r • x)) (lerayForm m)) :=
  integral_eq_integral_metricSphere hm hG hf

/-- **[BDeSS06f, §3.1]**, p. 42: the integral of `φ L(ω, dω)` over `S^{m−1}` is that of `φ(B⁻¹u)`
against `|det B|⁻¹ dσ(u)`, `BᵀB = G`; the area is `A_m/√det G`. -/
theorem section_3_1_leray_measure {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (φ : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    metricSphereFormIntegral G 0 1 (formMulLeft φ (lerayForm m)) =
        |(metricFactor G).det|⁻¹ • ∫ u, euclideanCliffordCoordinateEquiv m
          (φ ((metricFactor G)⁻¹ *ᵥ euclideanSpaceEquiv m u)) ∂sphereMeasure m ∧
      metricSphereFormIntegral G 0 1 (formMulLeft (fun _ => 1) (lerayForm m)) =
        ((sphereMeasure m).real Set.univ / √G.det) • euclideanCliffordCoordinateEquiv m 1 :=
  ⟨metricSphereFormIntegral_lerayForm hG φ, metricSphereFormIntegral_lerayForm_one hG⟩

/-- **[BDeSS06f, §3.1]**, p. 42: the sigma form `σ(x, dx) = ∂⌋dx^M = ∑ⱼ (−1)^{j+1} eʲ dx^{M∖{j}}`
(indices from `0` here, `(−1)ʲ`). -/
theorem section_3_1_sigma {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (A : Finset (Fin m))
    (x : EuclideanPoint m) :
    sigmaForm G A x = ∑ j, if A = Finset.univ.erase j then
      ((-1) ^ (j : ℕ) : ℝ) • metricDualBasis G j else 0 :=
  sigmaForm_apply G A x

/-- **[BDeSS06f, Lemma 3.3]**, pp. 42–43: `dσ(x, dx) = 0`. -/
theorem lemma_3_3 {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) : formExtDeriv (sigmaForm G) = 0 :=
  formExtDeriv_sigmaForm G

/-- **[BDeSS06f, Theorem 3.4]**, p. 43: `x σ(x, dx) + σ(x, dx) x = −2L(x, dx)` in `ℝᵐ`. -/
theorem theorem_3_4 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    formMulLeft (metricVector G) (sigmaForm G) + formMulRight (sigmaForm G) (metricVector G) =
      (-2 : ℝ) • lerayForm m :=
  sigmaForm_anticomm hG

/-- **[BDeSS06f, Remark 3.5]**, p. 43: `{x, σ(x, dx)} = −2L(x, dx)`, `x • σ(x, dx) = −L(x, dx)`. -/
theorem remark_3_5 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    formDot (metricVector G) (sigmaForm G) = -lerayForm m :=
  formDot_sigmaForm hG

/-- **[BDeSS06f, §3.1, (3.2)]**, pp. 43–44: for `Σ : φ = 0`, the Clifford normal vector
`N = ∑ₖ eₖ ∂ₓⱼφ gʲᵏ` satisfies `⟨N, dx⟩ = dφ`, `‖N‖² = ∂ₓₜφ ∂ₓₛφ gˢᵗ`, and `n = N/‖N‖` is a unit
vector. -/
theorem equation_3_2 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (φ : EuclideanPoint m → ℝ) (x : EuclideanPoint m) :
    (∀ A, metricOneForm G (fun _ => metricHypersurfaceNormal G φ x) A x =
      formExtDeriv (formFun fun y => algebraMap ℝ (EuclideanCliffordAlgebra m) (φ y)) A x) ∧
    metricSq G (metricHypersurfaceNormal G φ x) =
      ∑ t, ∑ s, smoothScalarPartial t φ x * smoothScalarPartial s φ x * G⁻¹ s t ∧
    (metricHypersurfaceNormal G φ x ≠ 0 → metricSq G (metricUnitNormal G φ x) = 1) :=
  ⟨metricOneForm_metricHypersurfaceNormal hG φ x, metricSq_metricHypersurfaceNormal hG φ x,
    metricSq_metricUnitNormal hG⟩

/-- **[BDeSS06f, Proposition 3.6]**, p. 44: for the hypersurface `φ = 0` with unit normal `n`,
`n ∧ σ(x, dx) = (‖N‖⁻¹ dφ) τ`, which vanishes on the hypersurface. -/
theorem proposition_3_6 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (φ : EuclideanPoint m → ℝ) (x : EuclideanPoint m) (A : Finset (Fin m)) :
    formOuter (fun _ => metricVector G (metricUnitNormal G φ x)) (sigmaForm G) A x =
      formMul (formSmulFun (fun _ => (√(metricSq G (metricHypersurfaceNormal G φ x)))⁻¹)
        (formExtDeriv (formFun fun y => algebraMap ℝ (EuclideanCliffordAlgebra m) (φ y))))
        (tauForm G) A x :=
  formOuter_sigmaForm_metricUnitNormal hG φ x A

/-- **[BDeSS06f, Proposition 3.6]**, p. 44, for any vector field `n`: `n ∧ σ = ⟨n, dx⟩ τ`. -/
theorem proposition_3_6_field {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (n : EuclideanPoint m → Fin m → ℝ) :
    formOuter (fun y => metricVector G (n y)) (sigmaForm G) =
      formMul (metricOneForm G n) (tauForm G) :=
  formOuter_sigmaForm hG n

/-- **[BDeSS06f, (3.3)]**, pp. 44–45:
`n ∧ σ(x, dx) = ∑ₖ nᵏ ∑ₜⱼ (−1)^{j+1} gₖₜ eᵗ ∧ eʲ dx^{M∖{j}}` (indices from `0` here). -/
theorem equation_3_3 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (n : Fin m → ℝ)
    (A : Finset (Fin m)) (x : EuclideanPoint m) :
    formOuter (fun _ => metricVector G n) (sigmaForm G) A x =
      ∑ j, if A = Finset.univ.erase j then ((-1) ^ (j : ℕ) : ℝ) • ∑ k, ∑ t, (n k * G k t) •
        cliffordWedge (metricDualBasis G t) (metricDualBasis G j) else 0 :=
  formOuter_sigmaForm_expand hG n A x

/-- **[BDeSS06f, Corollary 3.7]**, p. 45: on the unit sphere the unit normal is `x`, and
`x ∧ σ(x, dx) = r dr τ`, which vanishes on the sphere. -/
theorem corollary_3_7 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    (∀ x, metricSq G x = 1 → metricUnitNormal G (fun y => metricSq G y - 1) x = x) ∧
      formOuter (metricVector G) (sigmaForm G) = formMul (radiusOneForm G) (tauForm G) :=
  ⟨fun _ hx => metricUnitNormal_sphere hG hx, formOuter_metricVector_sigmaForm hG⟩

/-- **[BDeSS06f, Corollary 3.8]**, p. 46: `x σ = −L + r dr τ`, `σ x = −L − r dr τ`, so
`x σ = σ x = −L` on the unit sphere. -/
theorem corollary_3_8 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    formMulLeft (metricVector G) (sigmaForm G) =
        -lerayForm m + formMul (radiusOneForm G) (tauForm G) ∧
      formMulRight (sigmaForm G) (metricVector G) =
        -lerayForm m - formMul (radiusOneForm G) (tauForm G) :=
  metricVector_mul_sigmaForm hG

/-- **[BDeSS06f, Corollary 3.8]**, p. 46: on the unit sphere `σ = xL = Lx` up to `r dr τ`. -/
theorem corollary_3_8_sphere {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {x : EuclideanPoint m} (hx : metricSq G x = 1) (A : Finset (Fin m)) :
    sigmaForm G A x = metricVector G x * lerayForm m A x -
        metricVector G x * formMul (radiusOneForm G) (tauForm G) A x ∧
      sigmaForm G A x = lerayForm m A x * metricVector G x +
        formMul (radiusOneForm G) (tauForm G) A x * metricVector G x :=
  sigmaForm_eq_on_sphere hG hx A

/-! ## §3.2: Orthogonal spherical monogenics ([BDeSS06f, §3.2], pp. 46–50) -/

/-- **[BDeSS06f, Theorem 3.9]** (Cauchy–Pompeiu), p. 46, on a metric ball:
`∫_{∂Ω} f σ(x, dx) g = ∫_Ω ((f∂)g + f(∂g)) dx^M`. -/
theorem theorem_3_9 {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (c : EuclideanPoint m) {R : ℝ} (hR : 0 < R)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hsub : metricClosedBall G c R ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hg : CliffordContDiffOn 1 g U) :
    metricSphereFormIntegral G c R (formMulRight (formMulLeft f (sigmaForm G)) g) =
      ∫ x in metricBall G c R, euclideanCliffordCoordinateEquiv m
        (metricRightDirac G f x * g x + f x * metricDirac G g x) :=
  metricSphereFormIntegral_sigmaForm_mul hm hG c hR hU hsub hf hg

/-- **[BDeSS06f, Theorem 3.9]**, p. 46, `f ≡ 1`: `∫_{∂Ω} σ(x, dx) g = ∫_Ω ∂[g] dx^M`. -/
theorem theorem_3_9_one {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (c : EuclideanPoint m) {R : ℝ} (hR : 0 < R) {g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {U : Set (EuclideanPoint m)} (hU : IsOpen U) (hsub : metricClosedBall G c R ⊆ U)
    (hg : CliffordContDiffOn 1 g U) :
    metricSphereFormIntegral G c R (formMulRight (formMulLeft (fun _ => 1) (sigmaForm G)) g) =
      ∫ x in metricBall G c R, euclideanCliffordCoordinateEquiv m (metricDirac G g x) :=
  metricSphereFormIntegral_sigmaForm_mul_one hm hG c hR hU hsub hg

/-- **[BDeSS06f, Theorem 3.9]** (Cauchy–Pompeiu), p. 46, on a metric annulus. -/
theorem theorem_3_9_annulus {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (c : EuclideanPoint m) {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hsub : ∀ x, √(metricSq G (x - c)) ∈ Set.Icc R₁ R₂ → x ∈ U)
    (hf : CliffordContDiffOn 1 f U) (hg : CliffordContDiffOn 1 g U) :
    metricSphereFormIntegral G c R₂ (formMulRight (formMulLeft f (sigmaForm G)) g) -
        metricSphereFormIntegral G c R₁ (formMulRight (formMulLeft f (sigmaForm G)) g) =
      ∫ x in metricAnnulus G c R₁ R₂, euclideanCliffordCoordinateEquiv m
        (metricRightDirac G f x * g x + f x * metricDirac G g x) :=
  metricSphereFormIntegral_sigmaForm_mul_sub hm hG c h1 h12 hU hsub hf hg

/-- **[BDeSS06f, Theorem 3.9]** (Cauchy–Pompeiu), p. 46, on a bounded domain `Ω` with smooth
boundary: `∫_{∂Ω} f σ(x, dx) g = ∫_Ω ((f∂)g + f(∂g)) dx^M` for `f`, `g` of class `C¹` near
`closure Ω`. -/
theorem theorem_3_9_domain {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (D : SmoothDomain m)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hg : CliffordContDiffOn 1 g U) :
    domainFormIntegral D (formMulRight (formMulLeft f (sigmaForm G)) g) =
      ∫ x in domainInner D, euclideanCliffordCoordinateEquiv m
        (metricRightDirac G f x * g x + f x * metricDirac G g x) :=
  domainFormIntegral_sigmaForm_mul G D hU hsub hf hg

/-- **[BDeSS06f, Theorem 3.9]**, p. 46, `f ≡ 1`, on a bounded domain with smooth boundary:
`∫_{∂Ω} σ(x, dx) g = ∫_Ω ∂[g] dx^M`. -/
theorem theorem_3_9_domain_one {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (D : SmoothDomain m)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) (hg : CliffordContDiffOn 1 g U) :
    domainFormIntegral D (formMulRight (formMulLeft (fun _ => 1) (sigmaForm G)) g) =
      ∫ x in domainInner D, euclideanCliffordCoordinateEquiv m (metricDirac G g x) :=
  domainFormIntegral_sigmaForm_mul_one G D hU hsub hg

/-- **[BDeSS06f, (3.4)]**, p. 46: `d(fσg) = (df σ) g + (−1)^{m−1} f σ dg`, both
`((f∂)g + f(∂g)) dx^M`. -/
theorem equation_3_4 {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) (C : Finset (Fin m)) :
    formExtDeriv (formMulRight (formMulLeft f (sigmaForm G)) g) C x =
      formMulRight (formMul (formExtDeriv (formFun f)) (sigmaForm G)) g C x +
        ((-1) ^ (m - 1) : ℝ) •
          formMulLeft f (formMul (sigmaForm G) (formExtDeriv (formFun g))) C x :=
  formExtDeriv_sigmaForm_mul_eq G hf hg C

/-- **[BDeSS06f, §3.2.1]**, p. 47: `dxʲ σ(x, dx) = eʲ dx^M` and
`σ(x, dx) dxʲ = (−1)^{m+1} eʲ dx^M`. -/
theorem section_3_2_1_dx_sigma {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    formMul (formDx j) (sigmaForm G) =
        formMulLeft (fun _ => metricDualBasis G j) (formVolume m) ∧
      formMul (sigmaForm G) (formDx j) =
        ((-1) ^ (m + 1) : ℝ) • formMulLeft (fun _ => metricDualBasis G j) (formVolume m) :=
  ⟨formDx_mul_sigmaForm G j, sigmaForm_mul_formDx G j⟩

/-- **[BDeSS06f, §3.2.1]**, p. 47: `d(f σ(x, dx) g) = ((f∂)g + f(∂g)) dx^M`. -/
theorem section_3_2_1_d_sigma {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) (C : Finset (Fin m)) :
    formExtDeriv (formMulRight (formMulLeft f (sigmaForm G)) g) C x =
      formVolume m C x * (metricRightDirac G f x * g x + f x * metricDirac G g x) :=
  formExtDeriv_sigmaForm_mul_apply G hf hg C

/-- **[BDeSS06f, Corollary 3.10]** (Cauchy's theorem), p. 47, on a metric ball: for `f` right and
`g` left monogenic, `∫_{∂Ω} f σ(x, dx) g = 0`. -/
theorem corollary_3_10 {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (c : EuclideanPoint m) {R : ℝ} (hR : 0 < R)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hsub : metricClosedBall G c R ⊆ U) (hf : MetricRightMonogenicOn G f U)
    (hg : MetricMonogenicOn G g U) :
    metricSphereFormIntegral G c R (formMulRight (formMulLeft f (sigmaForm G)) g) = 0 :=
  metricSphereFormIntegral_sigmaForm_mul_eq_zero hm hG c hR hU hsub hf.1 hg.1 hf.2 hg.2

/-- **[BDeSS06f, Corollary 3.10]** (Cauchy's theorem), p. 47, on a metric annulus: the integrals
over both boundary spheres agree. -/
theorem corollary_3_10_annulus {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (c : EuclideanPoint m) {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hsub : ∀ x, √(metricSq G (x - c)) ∈ Set.Icc R₁ R₂ → x ∈ U)
    (hf : MetricRightMonogenicOn G f U) (hg : MetricMonogenicOn G g U) :
    metricSphereFormIntegral G c R₂ (formMulRight (formMulLeft f (sigmaForm G)) g) =
      metricSphereFormIntegral G c R₁ (formMulRight (formMulLeft f (sigmaForm G)) g) :=
  metricSphereFormIntegral_sigmaForm_mul_eq_of_annulus hm hG c h1 h12 hU hsub hf.1 hg.1 hf.2 hg.2

/-- **[BDeSS06f, Corollary 3.10]** (Cauchy's theorem), p. 47, on a bounded domain with smooth
boundary: for `f` right and `g` left monogenic near `closure Ω`, `∫_{∂Ω} f σ(x, dx) g = 0`. -/
theorem corollary_3_10_domain {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ) (D : SmoothDomain m)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) (hf : MetricRightMonogenicOn G f U)
    (hg : MetricMonogenicOn G g U) :
    domainFormIntegral D (formMulRight (formMulLeft f (sigmaForm G)) g) = 0 :=
  domainFormIntegral_sigmaForm_mul_eq_zero G D hU hsub hf.1 hg.1 hf.2 hg.2

/-- **[BDeSS06f, §3.2.2]**, p. 47: `P_k ∈ 𝓜⁺(k) ⇔ xP_k ∈ 𝓜⁻(k)` on `S^{m−1}`, the converse for
`m ≥ 2` (for `m = 1` it fails, Proposition 2.39). -/
theorem section_3_2_2_relation {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {k : ℕ}
    {p : EuclideanPoint m → EuclideanCliffordAlgebra m} :
    (IsMetricInnerSphericalMonogenicOn G k p →
      IsMetricOuterSphericalMonogenicOn G k fun x => metricVector G x * p x) ∧
    (2 ≤ m → IsMetricOuterSphericalMonogenicOn G k (fun x => metricVector G x * p x) →
      IsMetricInnerSphericalMonogenicOn G k p) :=
  ⟨fun hp => hp.isMetricOuterSphericalMonogenicOn_mul hG,
    fun hm hp => hp.isMetricInnerSphericalMonogenicOn hG hm⟩

/-- **[BDeSS06f, (3.5)]**, p. 48: `∫_{S^{m−1}} Q† P L(x, dx) = ∫_{S^{m−1}} (xQ)† σ(x, dx) P`. -/
theorem equation_3_5 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (Q P : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    metricSphereFormIntegral G 0 1
        (formMulLeft (fun x => cliffordConj (Q x) * P x) (lerayForm m)) =
      metricSphereFormIntegral G 0 1 (formMulRight (formMulLeft
        (fun x => cliffordConj (metricVector G x * Q x)) (sigmaForm G)) P) :=
  metricSphereFormIntegral_conj_mul_lerayForm hG Q P

/-- **[BDeSS06f, Theorem 3.12 (i)]**, p. 48: inner and outer spherical monogenics are orthogonal,
`∫_{S^{m−1}} Q_t† P_k L(x, dx) = 0`, except for `m = 1`, `t = k = 0` (see *Errata*). -/
theorem theorem_3_12_i {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {t k : ℕ}
    (h : t + k + m ≠ 1) {q p : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hq : IsMetricOuterSphericalMonogenicOn G t q) (hp : IsMetricInnerSphericalMonogenicOn G k p) :
    metricSphereFormIntegral G 0 1
      (formMulLeft (fun x => cliffordConj (q x) * p x) (lerayForm m)) = 0 :=
  integral_outer_inner_eq_zero hG h hq hp

/-- **[BDeSS06f, Theorem 3.12 (ii)]**, p. 48: inner spherical monogenics of different orders are
orthogonal, `∫_{S^{m−1}} P_t† P_k L(x, dx) = 0`, `t ≠ k`. -/
theorem theorem_3_12_ii {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {t k : ℕ}
    (htk : t ≠ k) {p q : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hp : IsMetricInnerSphericalMonogenicOn G t p) (hq : IsMetricInnerSphericalMonogenicOn G k q) :
    metricSphereFormIntegral G 0 1
      (formMulLeft (fun x => cliffordConj (p x) * q x) (lerayForm m)) = 0 :=
  integral_inner_inner_eq_zero hG htk hp hq

/-- **[BDeSS06f, Theorem 3.12 (iii)]**, p. 48: outer spherical monogenics of different orders are
orthogonal, `∫_{S^{m−1}} Q_t† Q_k L(x, dx) = 0`, `t ≠ k`. -/
theorem theorem_3_12_iii {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {t k : ℕ}
    (htk : t ≠ k) {q q' : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hq : IsMetricOuterSphericalMonogenicOn G t q)
    (hq' : IsMetricOuterSphericalMonogenicOn G k q') :
    metricSphereFormIntegral G 0 1
      (formMulLeft (fun x => cliffordConj (q x) * q' x) (lerayForm m)) = 0 :=
  integral_outer_outer_eq_zero hG htk hq hq'

/-- **[BDeSS06f, Theorem 3.12]**, proof of (ii), p. 49: `∫_{‖x‖=ρ} f σ g` over the metric sphere
of radius `ρ` scales as `ρ^{m−1+a+b}` for `f`, `g` homogeneous of degrees `a`, `b`
(`ρ^{k−t}` for `f = Q_t†`, `g = P_k`). -/
theorem theorem_3_12_radius {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {a b ρ : ℝ}
    (hf : ∀ y, y ≠ 0 → f (ρ • y) = ρ ^ a • f y) (hg : ∀ y, y ≠ 0 → g (ρ • y) = ρ ^ b • g y) :
    metricSphereFormIntegral G 0 ρ (formMulRight (formMulLeft f (sigmaForm G)) g) =
      (ρ ^ (m - 1) * ρ ^ a * ρ ^ b) •
        metricSphereFormIntegral G 0 1 (formMulRight (formMulLeft f (sigmaForm G)) g) :=
  metricSphereFormIntegral_sigmaForm_mul_radius hG hf hg

/-! ## §4.1: The radial g-Clifford–Hermite polynomials (pp. 50–53) -/

/-- **[BDeSS06f, §4.1]**, p. 50: the Hermite polynomials on the real line by the Rodrigues formula
`H_ℓ(t) = (−1)^ℓ exp(t²/2) dˡ/dtˡ exp(−t²/2)`. -/
theorem section_4_1_hermite (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite n) =
      (-1 : ℝ) ^ n * deriv^[n] (fun y => Real.exp (-(y ^ 2 / 2))) x * Real.exp (x ^ 2 / 2) :=
  Polynomial.hermite_eq_deriv_gaussian' n x

/-- **[BDeSS06f, §4.1]**, p. 50: `∫ exp(−t²/2) H_ℓ(t) H_k(t) dt = ℓ! √(2π) δ_{ℓ,k}`. -/
theorem section_4_1_hermite_orthogonality (n n' : ℕ) :
    ∫ x, Polynomial.aeval x (Polynomial.hermite n) * Polynomial.aeval x (Polynomial.hermite n') *
      Real.exp (-(x ^ 2) / 2) = if n = n' then √(2 * π) * n'.factorial else 0 :=
  integral_aeval_hermite_mul_aeval_hermite_mul_exp n n'

/-- **[BDeSS06f, §4.1]**, p. 50: the recurrence `H_{ℓ+1}(t) = t H_ℓ(t) − d/dt H_ℓ(t)`. -/
theorem section_4_1_hermite_recurrence (n : ℕ) :
    Polynomial.hermite (n + 1) =
      Polynomial.X * Polynomial.hermite n - Polynomial.derivative (Polynomial.hermite n) :=
  Polynomial.hermite_succ n

/-- **[BDeSS06f, §4.1]**, p. 50: `H_ℓ(−t) = (−1)^ℓ H_ℓ(t)`. -/
theorem section_4_1_hermite_parity (n : ℕ) (t : ℝ) :
    Polynomial.aeval (-t) (Polynomial.hermite n) =
      (-1) ^ n * Polynomial.aeval t (Polynomial.hermite n) :=
  aeval_neg_hermite n t

/-- **[BDeSS06f, (4.1)]**, p. 50: the radial `g`-Clifford–Hermite polynomials
`H_ℓ(x) = (−1)^ℓ exp(‖x‖²/2) ∂ₓˡ[exp(−‖x‖²/2)]`; they are the radial Clifford–Hermite polynomials
of `ℝᵐ` at `Bx`, `BᵀB = G`. -/
theorem equation_4_1 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (ℓ : ℕ)
    (x : EuclideanPoint m) :
    metricCliffordHermite G ℓ x = ((-1) ^ ℓ * Real.exp (metricSq G x / 2)) •
        (metricDirac G)^[ℓ] (fun y => Real.exp (-metricSq G y / 2) • 1) x ∧
      metricCliffordHermite G ℓ x = cliffordHermiteRadial m 0 ℓ (metricFactor G *ᵥ x) :=
  ⟨rfl, metricCliffordHermite_eq hG ℓ x⟩

/-- **[BDeSS06f, Proposition 4.1, (4.2)]**, p. 50: `H_{ℓ+1}(x) = (x − ∂ₓ)[H_ℓ(x)]`. -/
theorem proposition_4_1 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (ℓ : ℕ)
    (x : EuclideanPoint m) :
    metricCliffordHermite G (ℓ + 1) x =
      metricVector G x * metricCliffordHermite G ℓ x -
        metricDirac G (metricCliffordHermite G ℓ) x :=
  metricCliffordHermite_succ hG ℓ x

/-- **[BDeSS06f, §4.1]**, p. 51: `H₀ = 1`, `H₁ = x`, `H₂ = x² + m = −‖x‖² + m`,
`H₃ = x³ + (m + 2)x = x(−‖x‖² + m + 2)`,
`H₄ = x⁴ + 2(m + 2)x² + m(m + 2) = ‖x‖⁴ − 2(m + 2)‖x‖² + m(m + 2)`. -/
theorem section_4_1_first {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (x : EuclideanPoint m) :
    metricCliffordHermite G 0 x = 1 ∧
      metricCliffordHermite G 1 x = metricVector G x ∧
      metricCliffordHermite G 2 x = metricVector G x ^ 2 + (m : ℝ) • 1 ∧
      metricCliffordHermite G 2 x = (-metricSq G x + m) • 1 ∧
      metricCliffordHermite G 3 x = metricVector G x ^ 3 + ((m : ℝ) + 2) • metricVector G x ∧
      metricCliffordHermite G 3 x = metricVector G x * ((-metricSq G x + m + 2) • 1) ∧
      metricCliffordHermite G 4 x = metricVector G x ^ 4 +
        (2 * ((m : ℝ) + 2)) • metricVector G x ^ 2 + ((m : ℝ) * (m + 2)) • 1 ∧
      metricCliffordHermite G 4 x =
        (metricSq G x ^ 2 - 2 * ((m : ℝ) + 2) * metricSq G x + m * (m + 2)) • 1 :=
  metricCliffordHermite_le_four hG x

/-- **[BDeSS06f, §4.1]**, p. 51: `H_ℓ(x)` is a polynomial of degree `ℓ` in `x = xʲeⱼ`. -/
theorem section_4_1_degree {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (ℓ : ℕ)
    (x : EuclideanPoint m) :
    metricCliffordHermite G ℓ x = Polynomial.aeval (metricVector G x) (hermiteRadial m ℓ) ∧
      (hermiteRadial m ℓ).Monic ∧ (hermiteRadial m ℓ).natDegree = ℓ :=
  metricCliffordHermite_eq_aeval hG ℓ x

/-- **[BDeSS06f, §4.1]**, p. 51: `H_{2ℓ}` contains only even powers of `x` and is scalar valued,
`H_{2ℓ+1}` only odd powers and is vector valued: `H_ℓ(x) = h(‖x‖²) x^{ℓ mod 2}`, `x² = −‖x‖²`. -/
theorem section_4_1_parity {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (ℓ : ℕ)
    (x : EuclideanPoint m) :
    metricCliffordHermite G ℓ x =
      hermiteRadialProfile m ℓ (metricSq G x) • metricVector G x ^ (ℓ % 2) :=
  metricCliffordHermite_eq_profile_smul hG ℓ x

/-- **[BDeSS06f, Theorem 4.2]**, p. 51: for `ℓ ≠ t`,
`∫ H_ℓ†(x) H_t(x) exp(−‖x‖²/2) dxᴹ = 0`. -/
theorem theorem_4_2 {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {ℓ t : ℕ}
    (h : ℓ ≠ t) :
    cliffordIntegral (fun x : EuclideanPoint m => Real.exp (-metricSq G x / 2) •
      (cliffordConj (metricCliffordHermite G ℓ x) * metricCliffordHermite G t x)) = 0 :=
  cliffordIntegral_metricGaussian_smul_conj_mul_metricCliffordHermite hm hG h

/-- **[BDeSS06f, Theorem 4.2]**, p. 51, the reduction: `∫ xˡ H_t(x) exp(−‖x‖²/2) dxᴹ = 0` for
`ℓ < t`. -/
theorem theorem_4_2_powers {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {ℓ t : ℕ}
    (h : ℓ < t) :
    cliffordIntegral (fun x : EuclideanPoint m => Real.exp (-metricSq G x / 2) •
      (metricVector G x ^ ℓ * metricCliffordHermite G t x)) = 0 :=
  cliffordIntegral_metricGaussian_smul_pow_mul_metricCliffordHermite hG h

/-- **[BDeSS06f, Theorem 4.2]**, p. 52: `∂ₓ[x^ℓ] = −ℓ x^{ℓ−1}` for `ℓ` even,
`−(ℓ − 1 + m) x^{ℓ−1}` for `ℓ` odd (`ℓ = t + 1`). -/
theorem theorem_4_2_dirac {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (t : ℕ)
    (x : EuclideanPoint m) :
    metricDirac G (fun y => metricVector G y ^ (t + 1)) x =
      -((if Even (t + 1) then ((t + 1 : ℕ) : ℝ) else ((t + 1 : ℕ) : ℝ) - 1 + m) •
        metricVector G x ^ t) := by
  rw [metricDirac_metricVector_pow hG, positionPowerDiracConstant_zero_succ]

/-- **[BDeSS06f, Theorem 4.2]**, p. 52, by Hermitian conjugation: `[x^ℓ]∂ₓ = ∑ₖ ∂_{xᵏ}[x^ℓ] eᵏ`
is `−ℓ x^{ℓ−1}` for `ℓ` even, `−(ℓ − 1 + m) x^{ℓ−1}` for `ℓ` odd. -/
theorem theorem_4_2_dirac_right {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (t : ℕ)
    (x : EuclideanPoint m) :
    ∑ k, smoothPartial k (fun y => metricVector G y ^ (t + 1)) x * metricDualBasis G k =
      -((if Even (t + 1) then ((t + 1 : ℕ) : ℝ) else ((t + 1 : ℕ) : ℝ) - 1 + m) •
        metricVector G x ^ t) := by
  rw [sum_smoothPartial_metricVector_pow_mul hG, positionPowerDiracConstant_zero_succ]

/-! ## §4.2: The g-Clifford–Hermite wavelets (pp. 53–54) -/

/-- **[BDeSS06f, §4.2]**, p. 53: zero momentum, `∫ H_t(x) exp(−‖x‖²/2) dxᴹ = 0` for `t > 0`. -/
theorem section_4_2_zero_momentum {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {t : ℕ}
    (ht : 0 < t) : cliffordIntegral (metricCliffordHermiteWavelet G t) = 0 :=
  cliffordIntegral_metricCliffordHermiteWavelet hG ht

/-- **[BDeSS06f, §4.2]**, p. 53: `ψ_t(x) = H_t(x) exp(−‖x‖²/2) = (−1)ᵗ ∂ₓᵗ[exp(−‖x‖²/2)]`. -/
theorem section_4_2_wavelet {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (t : ℕ) (x : EuclideanPoint m) :
    metricCliffordHermiteWavelet G t x =
        Real.exp (-metricSq G x / 2) • metricCliffordHermite G t x ∧
      metricCliffordHermiteWavelet G t x =
        ((-1 : ℝ) ^ t) • (metricDirac G)^[t] (fun y => Real.exp (-metricSq G y / 2) • 1) x :=
  ⟨rfl, metricCliffordHermiteWavelet_eq_iterate t x⟩

/-- **[BDeSS06f, §4.2]**, p. 53: the wavelets are `L¹ ∩ L²` functions (in `ℂ_m`). -/
theorem section_4_2_integrable {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (t : ℕ) :
    (∀ x, metricCliffordHermiteWaveletC hG t x =
      cliffordC m (metricCliffordHermiteWavelet G t (WithLp.ofLp x))) ∧
    Integrable (metricCliffordHermiteWaveletC hG t) ∧
      MemLp (metricCliffordHermiteWaveletC hG t) 2 :=
  ⟨metricCliffordHermiteWaveletC_apply hG t, integrable_memLp_metricCliffordHermiteWaveletC hG t⟩

/-- **[BDeSS06f, §4.2]**, p. 53: the vanishing moments `∫ x^ℓ ψ_t(x) dxᴹ = 0`, `ℓ = 0, …, t − 1`. -/
theorem section_4_2_moments {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {ℓ t : ℕ}
    (h : ℓ < t) :
    cliffordIntegral (fun x => metricVector G x ^ ℓ * metricCliffordHermiteWavelet G t x) = 0 :=
  cliffordIntegral_pow_mul_metricCliffordHermiteWavelet hG h

/-- **[BDeSS06f, Lemma 4.3]**, p. 53:
`𝓕_g[ψ_t(x)](y) = (λ₁ ⋯ λₘ)^{−1/2} (−i)ᵗ yᵗ exp(−‖y‖²/2)`, `λ₁ ⋯ λₘ = det G`. -/
theorem lemma_4_3 {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (t : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) :
    metricCliffordFourier G (metricCliffordHermiteWaveletC hG t) y =
      ((((√G.det)⁻¹ : ℝ) : ℂ) * (-Complex.I) ^ t *
        (Real.exp (-metricSq G (WithLp.ofLp y) / 2) : ℂ)) •
        cliffordC m (metricVector G (WithLp.ofLp y) ^ t) :=
  metricCliffordFourier_metricCliffordHermiteWaveletC hm hG t y

/-- **[BDeSS06f, Lemma 4.3]**, p. 53, the first display:
`𝓕_g[ψ_t(x)](y) = (−i)ᵗ yᵗ 𝓕_g[exp(−‖x‖²/2)](y)`. -/
theorem lemma_4_3_first {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (t : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) :
    metricCliffordFourier G (metricCliffordHermiteWaveletC hG t) y =
      (-Complex.I) ^ t • cliffordCoordMul (cliffordC m (metricVector G (WithLp.ofLp y) ^ t))
        (metricCliffordFourier G (fun x => (Real.exp (-metricSq G (WithLp.ofLp x) / 2) : ℂ) •
          cliffordC m 1) y) :=
  metricCliffordFourier_metricCliffordHermiteWaveletC_eq_mul hm hG t y

/-- **[BDeSS06f, Lemma 4.3]**, p. 54, the Gaussian:
`𝓕_g[exp(−‖x‖²/2)](y) = (λ₁ ⋯ λₘ)^{−1/2} exp(−‖y‖²/2)`. -/
theorem lemma_4_3_gaussian {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (y : EuclideanSpace ℝ (Fin m)) :
    metricCliffordFourier G (fun x => (Real.exp (-metricSq G (WithLp.ofLp x) / 2) : ℂ) •
        cliffordC m 1) y =
      ((((√G.det)⁻¹ : ℝ) : ℂ) * (Real.exp (-metricSq G (WithLp.ofLp y) / 2) : ℂ)) • cliffordC m 1 :=
  metricCliffordFourier_metricGaussianC hm hG y

/-! ## §4.3: The g-Clifford–Hermite continuous wavelet transform (pp. 54–58) -/

/-- **[BDeSS06f, §4.3]**, p. 54: `T_t[f](a, b) = F_t(a, b) = ⟨ψ_t^{a,b}, f⟩
= a^{−m/2} ∫ exp(−‖x − b‖²/(2a²)) (H_t((x − b)/a))† f(x) dxᴹ`,
`ψ_t^{a,b}(x) = a^{−m/2} ψ_t((x − b)/a)`. -/
theorem section_4_3_transform {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (t : ℕ)
    (f : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) (a : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    metricCliffordHermiteTransform hG t f a b =
        ∫ x, cliffordPairingC m (cliffordWaveletFamily (metricCliffordHermiteWaveletC hG t) a b x)
          (f x) ∧
      metricCliffordHermiteTransform hG t f a b = (a ^ (-(m : ℝ) / 2)) • ∫ x,
        Real.exp (-metricSq G (WithLp.ofLp x - WithLp.ofLp b) / (2 * a ^ 2)) •
          cliffordCoordMul (cliffordC m (cliffordConj (metricCliffordHermite G t
            (a⁻¹ • (WithLp.ofLp x - WithLp.ofLp b))))) (f x) :=
  ⟨rfl, metricCliffordHermiteTransform_eq hG t f a b⟩

/-- **[BDeSS06f, (4.3)]**, p. 55: `F_t(a, b) = λ₁ ⋯ λₘ ⟨𝓕_g[ψ_t^{a,b}], 𝓕_g[f]⟩`. -/
theorem equation_4_3 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (t : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin m)) :
    metricCliffordHermiteTransform hG t f a b = G.det • ∫ y, cliffordPairingC m
      (metricCliffordFourier G (cliffordWaveletFamily (metricCliffordHermiteWaveletC hG t) a b) y)
      (metricCliffordFourier G f y) :=
  metricCliffordHermiteTransform_eq_fourier hG t f ha b

/-- **[BDeSS06f, §4.3]**, p. 55: `𝓕_g[ψ_t^{a,b}](y) = a^{m/2} exp(−i⟨b, y⟩) 𝓕_g[ψ_t](ay)`. -/
theorem section_4_3_family_fourier {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    (ψ : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) {a : ℝ} (ha : 0 < a)
    (b y : EuclideanSpace ℝ (Fin m)) :
    metricCliffordFourier G (cliffordWaveletFamily ψ a b) y =
      (a ^ ((m : ℝ) / 2)) • (Complex.exp (-(Complex.I *
        metricInner G (WithLp.ofLp b) (WithLp.ofLp y))) • metricCliffordFourier G ψ (a • y)) :=
  metricCliffordFourier_cliffordWaveletFamily ψ ha b y

/-- **[BDeSS06f, (4.4)]**, p. 55:
`F_t(a, b) = λ₁ ⋯ λₘ a^{m/2} ∫ exp(i⟨b, y⟩) (𝓕_g[ψ_t](ay))† 𝓕_g[f](y) dyᴹ
= λ₁ ⋯ λₘ a^{m/2} (2π)^{m/2} 𝓕_g[(𝓕_g[ψ_t](ay))† 𝓕_g[f](y)](−b)`. -/
theorem equation_4_4 {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (t : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) {a : ℝ} (ha : 0 < a)
    (b : EuclideanSpace ℝ (Fin m)) :
    metricCliffordHermiteTransform hG t f a b = (G.det * a ^ ((m : ℝ) / 2) : ℝ) • ∫ y,
        Complex.exp (Complex.I * metricInner G (WithLp.ofLp b) (WithLp.ofLp y)) •
          cliffordPairingC m (metricCliffordFourier G (metricCliffordHermiteWaveletC hG t) (a • y))
            (metricCliffordFourier G f y) ∧
      metricCliffordHermiteTransform hG t f a b =
        (G.det * a ^ ((m : ℝ) / 2) * (2 * π) ^ ((m : ℝ) / 2) : ℝ) • metricCliffordFourier G
          (fun y => cliffordPairingC m (metricCliffordFourier G (metricCliffordHermiteWaveletC hG t)
            (a • y)) (metricCliffordFourier G f y)) (-b) :=
  metricCliffordHermiteTransform_eq_fourier_dilate hG t f ha b

/-- **[BDeSS06f, §4.3]**, p. 57: `𝓕_g[ψ_t](y)(𝓕_g[ψ_t](y))† = (λ₁ ⋯ λₘ)^{−1} ‖y‖^{2t} exp(−‖y‖²)`,
radially symmetric. -/
theorem section_4_3_radial {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (t : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    cliffordCoordMul (metricCliffordFourier G (metricCliffordHermiteWaveletC hG t) y)
        (cliffordDagger m (metricCliffordFourier G (metricCliffordHermiteWaveletC hG t) y)) =
      ((G.det)⁻¹ * metricSq G (WithLp.ofLp y) ^ t * Real.exp (-metricSq G (WithLp.ofLp y))) •
        cliffordC m 1 :=
  metricCliffordFourier_mul_dagger hm hG t y

/-- **[BDeSS06f, §4.3]**, pp. 56–57: the integral between brackets,
`∫₀^∞ 𝓕_g[ψ_t](ay)(𝓕_g[ψ_t](ay))† da/a = (t − 1)!/(2 λ₁ ⋯ λₘ)` for `y ≠ 0`, `t ≥ 1`. -/
theorem section_4_3_bracket {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {t : ℕ} (ht : 1 ≤ t) {y : EuclideanSpace ℝ (Fin m)} (hy : y ≠ 0) :
    ∫ a in Set.Ioi (0 : ℝ), a⁻¹ • cliffordCoordMul
        (metricCliffordFourier G (metricCliffordHermiteWaveletC hG t) (a • y))
        (cliffordDagger m (metricCliffordFourier G (metricCliffordHermiteWaveletC hG t) (a • y))) =
      ((t - 1).factorial / (2 * G.det) : ℝ) • cliffordC m 1 :=
  integral_metricCliffordFourier_mul_dagger hm hG ht hy

/-- **[BDeSS06f, (4.5)]**, p. 57: `C_t = (2π)ᵐ/A_m ∫ 𝓕_g[ψ_t](𝓕_g[ψ_t])†/‖y‖ᵐ dyᴹ`, `A_m` the area
`∫_{S^{m−1}} L(ω, dω) = A_m^{eucl}/√(λ₁ ⋯ λₘ)` of the unit sphere `‖ω‖ = 1`. -/
theorem equation_4_5_integral {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {t : ℕ} (ht : 1 ≤ t) :
    (2 * π) ^ m / ((sphereMeasure m).real Set.univ / √G.det) * ∫ y : EuclideanSpace ℝ (Fin m),
        (G.det)⁻¹ * metricSq G (WithLp.ofLp y) ^ t * Real.exp (-metricSq G (WithLp.ofLp y)) /
          √(metricSq G (WithLp.ofLp y)) ^ m = metricCliffordHermiteAdmissibility G t :=
  metricCliffordHermiteAdmissibility_eq_integral hm hG ht

/-- **[BDeSS06f, (4.5)]**, p. 57: `C_t = (2π)ᵐ/(λ₁ ⋯ λₘ) (t − 1)!/2`. -/
theorem equation_4_5 {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {t : ℕ}
    (ht : 1 ≤ t) :
    metricCliffordHermiteAdmissibility G t =
      (2 * π) ^ m / (∏ j, metricEigenvalue hG j) * ((t - 1).factorial / 2) :=
  (metricCliffordHermiteAdmissibility_eq hm hG ht).2

/-- **[BDeSS06f, §4.3]**, p. 57: the Parseval formula
`[F_t, Q_t] = λ₁ ⋯ λₘ ⟨𝓕_g[f], 𝓕_g[q]⟩ = ⟨f, q⟩`,
`[F, Q] = C_t^{−1} ∫∫ (F(a, b))† Q(a, b) da/a^{m+1} dbᴹ`. -/
theorem section_4_3_parseval {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {t : ℕ} (ht : 1 ≤ t) (f q : 𝓢(EuclideanSpace ℝ (Fin m), CliffordCoordVec m)) :
    cliffordWaveletBracket (metricCliffordHermiteAdmissibility G t)
        (metricCliffordHermiteTransform hG t f) (metricCliffordHermiteTransform hG t q) =
      G.det • ∫ y, cliffordPairingC m (metricCliffordFourier G f y) (metricCliffordFourier G q y) ∧
    G.det • ∫ y, cliffordPairingC m (metricCliffordFourier G f y) (metricCliffordFourier G q y) =
      ∫ x, cliffordPairingC m (f x) (q x) :=
  cliffordWaveletBracket_metricCliffordHermiteTransform hm hG ht f q

/-- **[BDeSS06f, §4.3]**, p. 57: the admissibility condition, `C_t < ∞`: `ψ_t` is admissible with
the positive constant `C_t`. -/
theorem section_4_3_admissible {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {t : ℕ} (ht : 1 ≤ t) :
    CliffordWaveletAdmissible (metricCliffordHermiteWaveletC hG t)
        (metricCliffordHermiteAdmissibility G t) ∧ 0 < metricCliffordHermiteAdmissibility G t :=
  ⟨cliffordWaveletAdmissible_metricCliffordHermiteWaveletC hm hG ht,
    metricCliffordHermiteAdmissibility_pos hm hG ht⟩

/-- **[BDeSS06f, §4.3]**, p. 57: the g-CHCWT is an isometry from `L₂(ℝᵐ, dxᴹ)` into
`L₂(ℝ₊ × ℝᵐ, C_t^{−1} a^{−(m+1)} da dbᴹ)`, given almost everywhere by the transform. -/
theorem section_4_3_isometry {m : ℕ} (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {t : ℕ} (ht : 1 ≤ t)
    (f : Lp (CliffordCoordVec m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ‖metricCliffordHermiteTransformL2 hm hG ht f‖ = ‖f‖ ∧
      metricCliffordHermiteTransformL2 hm hG ht f =ᵐ[cliffordWaveletMeasure m
        (metricCliffordHermiteAdmissibility G t)]
          fun p => metricCliffordHermiteTransform hG t f p.1 p.2 :=
  ⟨(metricCliffordHermiteTransformL2 hm hG ht).norm_map f,
    metricCliffordHermiteTransformL2_ae_eq hm hG ht f⟩

/-! ## Errata -/

/-- **[BDeSS06f, Proposition 2.39]**, p. 28, the converse as printed, refuted for `m = 1`:
`Q̃ ≡ 1` is a solid outer spherical monogenic of order `0` in `ℝ ∖ {0}`, but `x‖x‖^{2k+m−2}Q̃`
`= x/‖x‖` takes opposite values at `±1` and is the restriction of no inner spherical
monogenic. -/
theorem proposition_2_39_converse_printed :
    ¬ ∀ G : Matrix (Fin 1) (Fin 1) ℝ, G.PosDef → ∀ (k : ℕ)
      (Q : EuclideanPoint 1 → EuclideanCliffordAlgebra 1), IsMetricOuterSphericalMonogenic G k Q →
      ∃ P, IsMetricInnerSphericalMonogenic G k P ∧ ∀ x, x ≠ 0 →
        P x = metricNorm G x ^ (2 * (k : ℝ) + 1 - 2) • (metricVector G x * Q x) :=
  not_exists_isMetricInnerSphericalMonogenic_one

/-- **[BDeSS06f, Theorem 3.12 (i)]**, p. 48, as printed ("for all `k` and `t`"), is false for
`m = 1`: `Q ≡ 1`, `P ≡ 1` (`t = k = 0`) give `∫_{S⁰} Q†P L = 2 ≠ 0`. -/
theorem theorem_3_12_i_printed :
    ¬ ∀ (G : Matrix (Fin 1) (Fin 1) ℝ), G.PosDef → ∀ (t k : ℕ)
      (q p : EuclideanPoint 1 → EuclideanCliffordAlgebra 1),
      IsMetricOuterSphericalMonogenicOn G t q → IsMetricInnerSphericalMonogenicOn G k p →
      metricSphereFormIntegral G 0 1
        (formMulLeft (fun x => cliffordConj (q x) * p x) (lerayForm 1)) = 0 :=
  integral_outer_inner_printed_false

end CliffordAnalysis.BDeSS06f
