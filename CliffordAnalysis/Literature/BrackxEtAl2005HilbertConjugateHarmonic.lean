/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HalfSpaceConjugateHarmonic
public import CliffordAnalysis.Hardy.SphereFourierComplements
public import CliffordAnalysis.Spherical.MultivectorSphericalMonogenic
public import CliffordAnalysis.Spherical.SurfaceFischer
public import ClassicalAnalysis.Fourier.FourierMultiplierL2

/-!
# [BDKDE05]: On the interplay between the Hilbert transform and conjugate harmonic functions

F. Brackx, B. De Knock, H. De Schepper and D. Eelbode, "Some insights on the interplay between the
Hilbert transform and conjugate harmonic functions," in T. E. Simos et al. (eds.), *ICNAAM 2005,
International Conference on Numerical Analysis and Applied Mathematics 2005*, Wiley-VCH, Weinheim,
2005, 915–917 (Zbl 1087.44503; no DOI is recorded; the data from zbMATH, Crossref listing none), an
extended abstract.  Read in the authors' LaTeX source and its PDF (3 pp., numbered 1–3), whose pages
are cited.  §1, p. 1: the complex plane, Bell's Hilbert transform on a planar domain.  §2, pp. 1–3:
2.1 (p. 2) the half space, 2.2 (pp. 2–3) the unit ball, 2.3 (p. 3) a general domain and the
`K`-transform.

The journal paper, F. Brackx, B. De Knock, H. De Schepper and D. Eelbode, "On the interplay between
the Hilbert transform and conjugate harmonic functions," *Mathematical Methods in the Applied
Sciences* 29(12), 2006, 1435–1450, doi:10.1002/mma.735 (Zbl 1114.46029), cited as **[BDKDE05b]**,
is the full version of the abstract: its §§1, 3 and Examples 4.6–4.7 are the abstract's §§1–2
expanded, and it adds §2, Propositions 4.1–4.3, Definition 4.4, Example 4.5, §§5–6.  Read in the
authors' preprint (LaTeX source and its PDF, 14 pp., numbered 1–14, dated November 2005), whose
pages are cited; the printed pagination is not at hand.  §1, pp. 1–2: introduction, the complex
plane.  §2, pp. 2–4: Clifford analysis.  §3, pp. 4–6: the half space.  §4, pp. 6–9: Hilbert-like
operators, Propositions 4.1–4.3, Definition 4.4, Examples 4.5–4.7.  §5, pp. 9–13: angular conjugate
harmonics and the `D`-transforms, Definition 5.1, Proposition 5.2, Examples 5.3, 5.6, Definitions
5.4, 5.7, Propositions 5.5, 5.8.  §6, pp. 13–14: conclusion.  Its results not in [BDKDE05] are
stated here with the suffix `_b`.

The papers' results the library proves, each stated as the papers state them and proved by one
declaration of the library.  The setting: the paper's `ℝ^{m+1}` with `S^m` and `ℝ_{0,m+1}` is the
library's `ℝⁿ`, `n = m + 1`, with `S^{n−1}` (`unitSphere n`) and `ℝ_{0,n}` (`EuclideanCliffordAlgebra
n`); `L₂(S^{n−1})` is `CliffordSphereL2 n` (the real inner product, the scalar part of the
Clifford-valued one), `H²(S^{n−1}) = M²` (`hardyL2`), the Szegő projection `P` (`hardyProjection`),
the Hilbert transform `H` (`sphereHilbert`), the Cauchy integral `C[f](x) = (1/a_n) ∫ (1 + xζ)/|x − ζ|ⁿ
f(ζ) dS(ζ)` (`cauchyTransform`), the Poisson transform `P[f]` (`ballPoissonL2`), the `H`-conjugate
Poisson transform `Q[f]` (`ballConjPoissonL2`), the projections `P_k`, `Q_k` onto `M_k⁺`, `M_k⁻ = ζ M_k⁺`
(`(sphericalDiracPiece n (.inl k)).starProjection`, `(sphericalDiracPiece n (.inr k)).starProjection`),
the `D`-transforms `D^int = H⁺` of [BDeS09] (`sphereInteriorHilbert`) and `D^ext`
(`sphereExteriorDTransform`); for the half space the CK model of [BDeS05] and [BDS02] (`Cl_{0,m}`-
valued functions of `(x₀, x)`, `∂₀ + ∂`), the Cauchy kernel `cauchyKernelE`, the Hilbert transform
`hilbertTransform` (principal value) and the Riesz transforms on `L²(ℝᵐ; ℂ)` (`rieszTransformL2`).

Where the formal statement departs from the papers:

* §§4–6 for a general bounded domain `Ω` with smooth boundary are stated for the unit ball, the
  domain whose Hardy space, Cauchy and Poisson integrals the library has (the papers treat it in
  Example 4.7, §2.2 of [BDKDE05] and §6): Propositions 4.1–4.2, Definition 4.4's construction and
  Example 4.5 on `B`, `n ≥ 3` (the range of the library's Cauchy formula); Proposition 4.3 and the
  operator theory of Example 4.6 (`ℙ^⊥ = −NℙN`, `K = ℙ + NℙN` and its properties) for a closed
  subspace `M` of any real Hilbert space and a linear isometry `N` with `N² = −1` and `N M = Mᗮ`
  (the papers' `H²(∂Ω)^⊥ = N H²(∂Ω)`, [Gilm]), with the ball as instance (`ζ`, `K = H`);
* "a (skew) projection operator on `H²`" is an idempotent with range `H²`; "bounded linear" is the
  type `→L[ℝ]`, or for `D^int`, `D^ext` linearity with `‖D f‖ ≤ C ‖f‖`; non-tangential `L₂`
  boundary values are radial `L₂` limits (`r → 1⁻` of `ω ↦ C[f](rω)`), as in [BDeS09];
* the Poisson transform `P[f]` "the unique harmonic function with NTBV `f`" is the Poisson integral,
  and `P[H f]`, `P[K f]` are Poisson integrals of `H f` (`ballPoissonL2_sphereHilbert`); for real
  `f`, "`P[f]` real-valued, `P[K f]` a para-bivector" is read through the coordinates `e_A`, `A ≠ ∅`,
  respectively `|A| ∉ {0, 2}`, vanishing, with `f` real almost everywhere;
* §3 (and [BDKDE05, §2.1]) in the CK model, `e₀` read as the identity: `P[f] + ē₀P[H f]` is the
  CK-monogenic `U + V`, conjugacy is the system (7) of [BDS02], `U = P(x₀, ·) ∗ f`, `V = Q(x₀, ·) ∗ f`
  for a Clifford-valued test function `f`, `P = E(x₀, ·) − E(−x₀, ·)` and `Q = E(x₀, ·) + E(−x₀, ·)`;
  `Q[f] = P[H[f]]` is read as `V` being harmonic (a solution of the system) with boundary value
  `H[f]`, pointwise; the splitting `ℝ_{0,m+1} = ℝ_{0,m} ⊕ ē₀ℝ_{0,m}` is not kept by the model; the
  printed "monogenic with respect to the Cauchy–Riemann operator `∂_{x₀} + ∂`" of `P[f] + ē₀P[H[f]]`
  holds for `e₀∂_{x₀} + ∂` in `ℝ_{0,m+1}` and for `∂₀ + ∂` in the model, and stays a reading;
* the `L₂` statements of §§1, 3 on the Hilbert operator `H = ē₀𝓗`, `𝓗 = −∑ⱼ eⱼRⱼ`, are stated for
  its components, the Riesz transforms `Rⱼ` on `L²(ℝᵐ; ℂ)` (bounded, `Rⱼ* = −Rⱼ`, commuting,
  `∑ⱼ Rⱼ² = −1`, the principal value convolutions on Schwartz functions), with `H² = 1` on the symbol
  `(iω)² = 1` (`section_3_hilbert_symbol_b`); the Clifford-valued `L²` assembly is not built; on the
  line (§1) `H = i𝓗` is stated on `L²(ℝ; ℂ)` itself, `𝓗 = (1/π) Pv(1/x) ∗`;
* §1's complex-plane claims for `f ∈ L₂(ℝ)` are the case `m = 1` of §3 (`section_3_conjugate` at
  `n = 1`, with `i = ē₁`) and the kernel identity `−1/(2πi(x − t + iy)) = ½P + (i/2)Q`;
* §2: `Δ = ∂_r² + ((m − 1)/r)∂_r + Δ*/r²` is stated as `r²Δ = (E + Γ)(m − 2 + E − Γ)`, `Δ* = Γ(m − 2 − Γ)`
  ([BDeS04, Lemma 1]); `Γ = −∑_{i<j} eᵢeⱼ(xᵢ∂ⱼ − xⱼ∂ᵢ)` as `−½ ∑_{i,j}`; the decomposition
  `S_k = P_k + Q_{k−1}` as `H(k + 1) = M⁺(k + 1) ⊕ M⁻(k)` on the sphere ([DSS92, Theorem 1.3.2 (iv)]);
* Definition 5.1 and Proposition 5.2 with [BDeS04]'s reading of a radially normal domain (open, not
  containing `0`, containing with each `x = rω` the radial segment from `cω`), so the ball is the
  punctured ball; Proposition 5.2 is [BDeS04, Theorem 3] in `ℝⁿ`, `c^m` and `r^{1−m}` being `c^{n−1}`,
  `r^{2−n}`;
* Example 5.3's series manipulations ("these formal calculations") are stated term by term:
  `h = S_k(x)/(m + k − 1)` for a homogeneous `u` of degree `k` (`c = 0`, `C = 0`), the eigenvalues of
  `Γ` on `M_{k+1}` and `x M_k`, `P_{k+1}`, `Q_k` through `Γ`, and the boundary value
  `−Γ S/(m + k) = ((k + 1)/(m + k)) P_{k+1} − Q_k`; that the Poisson integrals of `f` and `D^int f`
  add up to a monogenic function is [BDeS09, Proposition 7.2 (ii)], `n ≥ 3`; `Q̃` is stated without
  `1/a_{m+1}` ([BVA93]'s `Q_m`), for `0 < |x| < 1`;
* Definitions 5.4, 5.7: sums over `ℕ ⊕ ℕ`, `P_k` at `inl k` and `Q_j = Q_{k−1}` at `inr j`, the
  multiplier `(m + k − 1)/k` being `(n + j − 1)/(j + 1)`; in Definition 5.4 the term `k = 0` is `0`;
  Definition 5.7 has no term `−P₀`, unlike [BDeS09]'s `H⁻`, so `D^ext = H⁻ + P₀`; `m ≥ 1`;
* Example 5.6: the Kelvin inversion `K(u)(x) = |x|^{1−m}u(x/|x|²)` is `kelvinTransform`, an involution
  mapping harmonic functions to harmonic functions; `P^ext[f] = ∑ K(S_k)` term by term,
  `K(S_k)(x) = r^{1−k−m}S_k(ω)` for `S_k` homogeneous of degree `k`;
* the conjugate Cauchy kernel of [BDKDE05, §2.2] and the kernels of Example 4.7 are stated without
  `1/a_{m+1}`; [BDKDE05, §2.3]'s `C[f] = ½P[f] + ½P[K[f]]` (for a general domain, where it needs
  `C^int = ℙ`; the journal's Example 4.6 restates it as `C[½f + ½K f] = ½P[f] + ½P[K f]`) and its
  `ℙ` "on `H²(∂Ω; ℝ_{0,m})`" (for `ℝ_{0,m+1}`) are read on the ball, where both forms hold.

Not stated: Bell's construction of the Hilbert transform on a planar domain (§1) and its
boundedness; the definitions (Hardy space, Poisson transform, Hilbert-like operators, `B`-conjugate
harmonicity, harmonic complement, angular conjugate harmonic, the `D`-transforms) beyond the
library's; the general-domain Hilbert transform of [Gilm] and its Plemelj formula, `H* = NHN` on a
general boundary (on the sphere `section_4_comparison_b`), and that `K ≠ H` in general; the
uniqueness of the harmonic extensions, which needs the Poisson representation of a function
harmonic in the ball (the library has the Poisson integral's harmonicity and boundary values, not
the converse); the outer spherical monogenics `Q_k(x)`, monogenic and
homogeneous (restated from [BDKD06b, §2] and [BDS03, §2]; their restriction is corrected below), the
right monogenicity of `C(η, x)` in `x` ([BDKDE05, §2.2]); the identification of `D^int` for `m = 1`
with the circular Hilbert transform of [Gar] (the complex plane, as [BDeS09, §8]); the commentary of
§§1, 4–6 (the scheme diagrams, "a wealth of conjugate harmonics", the absence of a standard notion).

The section *Errata* states, for the papers' errors that the library refutes, the printed form and
its failure, each proved by one declaration (`decisions.md` D25).

This file is [BDKDE05]'s reference key: `references.md` points here and records how the papers were
read.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Module
open scoped InnerProductSpace ComplexInnerProductSpace SchwartzMap FourierTransform

open ClassicalAnalysis

namespace CliffordAnalysis.BDKDE05

/-! ### §1: the complex plane ([BDKDE05, §1], p. 1; [BDKDE05b, §1], pp. 1–2) -/

/-- **[BDKDE05, §1], p. 1, and [BDKDE05b, §1], p. 2**: the Cauchy kernel of the upper half plane,
`−1/(2πi((x − t) + iy)) = ½ P(x − t, y) + (i/2) Q(x − t, y)`, `P = (1/π) y/((x − t)² + y²)` the
Poisson kernel and `Q = (1/π)(x − t)/((x − t)² + y²)` that of `P[𝓗f]`: `C[f] = ½P[f] + (i/2)P[𝓗f]`. -/
theorem section_1_cauchy {a y : ℝ} (hy : 0 < y) :
    -1 / (2 * Real.pi * Complex.I * (a + y * Complex.I)) =
      (1 / 2 : ℂ) * ((y / (Real.pi * (a ^ 2 + y ^ 2)) : ℝ) : ℂ) +
        (Complex.I / 2) * ((a / (Real.pi * (a ^ 2 + y ^ 2)) : ℝ) : ℂ) :=
  neg_inv_two_pi_I_mul_eq hy

/-- **[BDKDE05b, §1], p. 2**: the Hilbert operator `H = i𝓗` of the line, `𝓗 = (1/π) Pv(1/x) ∗`, is a
bounded linear operator on `L₂(ℝ)` with `H² = 1`, self-adjoint and unitary (`dim V = 1`, `|v| = 1`). -/
theorem section_1_hilbert_operator_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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

/-! ### §2: Clifford analysis ([BDKDE05b, §2], pp. 2–4) -/

/-- **[BDKDE05b, §2], p. 2**: `eᵢeⱼ + eⱼeᵢ = −2δᵢⱼ`; for vectors `xy + yx = −2⟨x, y⟩`. -/
theorem section_2_dot_b {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y +
        CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) :=
  ι_mul_ι_add_ι_mul_ι x y

/-- **[BDKDE05b, §2], p. 3**: `x ∧ y = ∑_{i<j} eᵢⱼ(xᵢyⱼ − xⱼyᵢ) = ½(xy − yx)`. -/
theorem section_2_wedge_b {m : ℕ} (x y : Fin m → ℝ) :
    ∑ i, ∑ j, (if i < j then (x i * y j - x j * y i) else 0) •
        euclideanCliffordMonomial m {i, j} =
      (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y -
        CliffordAlgebra.ι (euclideanQuadraticForm m) y *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) :=
  sum_sum_ite_smul_monomial_eq_wedgeBivector x y

/-- **[BDKDE05b, §2], p. 3**: `x² = −|x|²`. -/
theorem section_2_sq_b {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) :=
  ι_mul_ι_self_eq_neg_sq_euclideanNorm x

/-- **[BDKDE05b, §2], p. 3**: for a vector `x`, `x̄ = −x`. -/
theorem section_2_conj_b {m : ℕ} (x : Fin m → ℝ) :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      -CliffordAlgebra.ι (euclideanQuadraticForm m) x :=
  cliffordConj_ι x

/-- **[BDKDE05b, §2], p. 3**: `E(x) = (1/a_m) x̄/|x|ᵐ` is the fundamental solution of `∂`. -/
theorem section_2_fundamental_solution_b {m : ℕ} (hm : 0 < m) :
    distributionalDirac m (cliffordOfFun (fundamentalSolution m)) = cliffordDelta m :=
  distributionalDirac_cliffordOfFun_fundamentalSolution hm

/-- **[BDKDE05b, §2], p. 3**: `(∂f)‾ = −f̄∂`, so `f` is left monogenic iff `f̄` is right monogenic. -/
theorem section_2_conj_dirac_b {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothRightDirac (fun y => cliffordConj (f y)) x = -cliffordConj (smoothDirac f x) :=
  smoothRightDirac_cliffordConj hf

/-- **[BDKDE05b, §2], p. 3**: `−∂² = Δ`. -/
theorem section_2_laplace_b {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f :=
  smoothDirac_sq hf

/-- **[BDKDE05b, §2], p. 3**: a monogenic function in `Ω` is harmonic. -/
theorem section_2_harmonic_b {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) :
    monogenicFunctions Ω ⊆ harmonicFunctions Ω :=
  monogenicFunctions_subset_harmonicFunctions hΩ

/-- **[BDKDE05b, (2.1)], p. 3**: `∂ = ω∂_r + (1/r)∂_ω = ω(∂_r − (1/r)ω∂_ω)`, here
`∂ = ω(∂_r + Γ/r)` with `Γ = −ω∂_ω`, at `x ≠ 0`. -/
theorem equation_2_1_b {m : ℕ} (x : EuclideanPoint m) (hx : x ≠ 0)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac f x = CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
      ((euclideanCliffordCoordinateEquiv m).symm (fderiv ℝ (cliffordCoordinates f) x
          ((euclideanNorm x)⁻¹ • x)) + (euclideanNorm x)⁻¹ • smoothAngular f x) :=
  smoothDirac_eq_ω_mul x hx hf

/-- **[BDKDE05b, §2], p. 3**: `∂ = (ω/r)(E + Γ)`, `E = r∂_r` and `Γ = −ω∂_ω`, at `x ≠ 0`. -/
theorem section_2_euler_angular_b {m : ℕ} (f : EuclideanPoint m → EuclideanCliffordAlgebra m)
    {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothDirac f x = (euclideanNorm x)⁻¹ •
      (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
        (smoothEuler f x + smoothAngular f x)) :=
  smoothDirac_eq_div_mul_euler_add_angular f hx

/-- **[BDKDE05b, §2], p. 3**: `Γ = −ω ∧ ∂_ω = −∑_{i<j} eᵢeⱼ(xᵢ∂ⱼ − xⱼ∂ᵢ)`, as `−½ ∑_{i,j}`. -/
theorem section_2_angular_b {m : ℕ} (f : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (x : EuclideanPoint m) :
    smoothAngular f x = -((1 / 2 : ℝ) • ∑ i, ∑ j,
      (CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector j)) *
          smoothAngularPart i j f x) :=
  smoothAngular_eq_sum_smoothAngularPart f x

/-- **[BDKDE05b, §2], p. 3**: the Laplace operator in spherical form,
`r²Δ = (E + Γ)(m − 2 + E − Γ) = E² + (m − 2)E + Δ*`, `Δ* = Γ(m − 2 − Γ)`. -/
theorem section_2_polar_laplace_b {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (x : EuclideanPoint m) :
    euclideanNormSq x • smoothLaplacian f x =
      smoothEuler (fun y => ((m : ℝ) - 2) • f y + smoothEuler f y - smoothAngular f y) x +
        smoothAngular (fun y => ((m : ℝ) - 2) • f y + smoothEuler f y - smoothAngular f y) x :=
  euclideanNormSq_smul_smoothLaplacian hf x

/-- **[BDKDE05b, (2.2)], p. 4**: `S_k(ω) = P_k(ω) + Q_{k−1}(ω)`, the spherical harmonics of degree
`k + 1` being the direct sum of the inner spherical monogenics of degree `k + 1` and the outer ones
of degree `k`. -/
theorem equation_2_2_b {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (homogeneousHarmonicSubmodule (m + 1) (k + 1)).map (sphereRestrict (m + 1)) =
        sphericalMonogenicSubmodule (m + 1) (k + 1) ⊔
          (outerSphericalMonogenicSubmodule (m + 1) k).map (sphereRestrictFunction (m + 1)) ∧
      Disjoint (sphericalMonogenicSubmodule (m + 1) (k + 1))
        ((outerSphericalMonogenicSubmodule (m + 1) k).map (sphereRestrictFunction (m + 1))) :=
  map_homogeneousHarmonicSubmodule_sphereRestrict (by omega) k

/-- **[BDKDE05b, §2], p. 4**, corrected: the restriction to the sphere of
`Q_k(x) = x̄ P_k(x)/|x|^{m+2k}` is `−ω P_k(ω)` (the printed `ω P_k(ω)` is `section_2_outer_b_printed`). -/
theorem section_2_outer_b {n : ℕ} (P : EuclideanPoint n → EuclideanCliffordAlgebra n) (k : ℕ)
    {ω : EuclideanPoint n} (hω : euclideanNorm ω = 1) :
    (euclideanNorm ω ^ (n + 2 * k))⁻¹ •
        (cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm n) ω) * P ω) =
      -(CliffordAlgebra.ι (euclideanQuadraticForm n) ω * P ω) :=
  outerSphericalMonogenic_restrict P k hω

/-! ### §3: the half space ([BDKDE05, §2.1], p. 2; [BDKDE05b, §3], pp. 4–6) -/

/-- **[BDKDE05, §2.1], p. 2, and [BDKDE05b, §3], p. 5**: the Poisson kernel
`P(x₀, u) = E(x₀, u) − E(−x₀, u) = (1/a_{m+1}) 2x₀/|x₀ + u|^{m+1}`. -/
theorem section_3_poisson_kernel {n : ℕ} (x₀ : ℝ) (u : EuclideanPoint n) :
    cauchyKernelE n (x₀, u) - cauchyKernelE n (-x₀, u) =
      (((sphereMeasure (n + 1)).real univ)⁻¹ * (2 * x₀ * (x₀ ^ 2 + euclideanNormSq u) ^
        (-((n : ℝ) + 1) / 2))) • (1 : EuclideanCliffordAlgebra n) :=
  cauchyKernelE_sub_neg x₀ u

/-- **[BDKDE05b, §3], p. 5**: the conjugate Poisson kernel
`Q(x₀, u) = E(x₀, u) + E(−x₀, u) = −(1/a_{m+1}) 2u/|x₀ + u|^{m+1}`. -/
theorem section_3_conj_poisson_kernel_b {n : ℕ} (x₀ : ℝ) (u : EuclideanPoint n) :
    cauchyKernelE n (x₀, u) + cauchyKernelE n (-x₀, u) =
      (-(((sphereMeasure (n + 1)).real univ)⁻¹ * (2 * (x₀ ^ 2 + euclideanNormSq u) ^
        (-((n : ℝ) + 1) / 2)))) • CliffordAlgebra.ι (euclideanQuadraticForm n) u :=
  cauchyKernelE_add_neg x₀ u

/-- **[BDKDE05, §2.1], p. 2, and [BDKDE05b, §3], pp. 5–6**, in the CK model, `n ≥ 1`: for a
Clifford-valued test function `f`, `U = P[f] = P(x₀, ·) ∗ f` and `V = Q[f] = Q(x₀, ·) ∗ f` are
conjugate harmonic in `x₀ > 0` (`∂₀V + ∂U = 0`, `∂V + ∂₀U = 0`), `U + V = 2C[f]` with the Cauchy integral
`C[f] = E(x₀, ·) ∗ f` monogenic, and as `x₀ → 0+`, `U → f` and `V → H[f]`: the Hilbert transform is the
boundary value of the conjugate harmonic of the Poisson transform. -/
theorem section_3_conjugate {n : ℕ} (hn : 1 ≤ n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f))
    {U V C : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hU : U = fun p => (euclideanCliffordCoordinateEquiv n).symm
      (∫ y, euclideanCliffordCoordinateEquiv n ((cauchyKernelE n (p.1, p.2 - y) -
        cauchyKernelE n (-p.1, p.2 - y)) * f y)))
    (hV : V = fun p => (euclideanCliffordCoordinateEquiv n).symm
      (∫ y, euclideanCliffordCoordinateEquiv n ((cauchyKernelE n (p.1, p.2 - y) +
        cauchyKernelE n (-p.1, p.2 - y)) * f y)))
    (hC : C = fun p => (euclideanCliffordCoordinateEquiv n).symm
      (∫ y, euclideanCliffordCoordinateEquiv n (cauchyKernelE n (p.1, p.2 - y) * f y))) :
    (∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0 ∧
        smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0) ∧
      (∀ p, 0 < p.1 → U p + V p = (2 : ℝ) • C p) ∧
      SmoothCKMonogenicOnNhd C {p | 0 < p.1} ∧
      ∀ x : EuclideanPoint n,
        Tendsto (fun x₀ : ℝ => euclideanCliffordCoordinateEquiv n (U (x₀, x))) (𝓝[>] 0)
          (𝓝 (euclideanCliffordCoordinateEquiv n (f x))) ∧
        Tendsto (fun x₀ : ℝ => euclideanCliffordCoordinateEquiv n (V (x₀, x))) (𝓝[>] 0)
          (𝓝 (euclideanCliffordCoordinateEquiv n (hilbertTransform n f x))) :=
  halfSpace_conjugateSystem hn hf hfc hU hV hC

/-- **[BDKDE05, §2.1], p. 2, and [BDKDE05b, §3], p. 4**: the Hilbert transform
`H[f](x) = (2/a_{m+1}) Pv ∫ (x̄ − ȳ)/|x − y|^{m+1} f(y) dy` of a test function is the principal value. -/
theorem section_3_hilbert {n : ℕ} (hn : 1 ≤ n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (hfc : HasCompactSupport (cliffordCoordinates f)) (x : EuclideanPoint n) :
    Tendsto (fun ε : ℝ => ∫ u in {u : EuclideanPoint n | ε < euclideanNorm u},
        euclideanCliffordCoordinateEquiv n (hilbertKernel n u * f (x - u))) (𝓝[>] 0)
      (𝓝 (euclideanCliffordCoordinateEquiv n (hilbertTransform n f x))) :=
  tendsto_hilbertTransform hn hf hfc x

/-- **[BDKDE05b, §3], p. 5**: the Hilbert operator `H = ē₀𝓗`, `𝓗 = −∑ⱼ eⱼRⱼ`, is bounded on `L₂`,
through its components: the Riesz transforms `Rⱼ` on `L²(ℝᵐ; ℂ)` are bounded, skew-adjoint and
commuting, with `∑ⱼ Rⱼ² = −1`. -/
theorem section_3_hilbert_L2_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    (∀ (v : V) (f : Lp ℂ 2 (volume : Measure V)), ‖rieszTransformL2 V v f‖ ≤ ‖v‖ * ‖f‖) ∧
      (∀ (v : V) (f g : Lp ℂ 2 (volume : Measure V)),
        ⟪rieszTransformL2 V v f, g⟫ = -⟪f, rieszTransformL2 V v g⟫) ∧
      (∀ (v w : V) (f : Lp ℂ 2 (volume : Measure V)),
        rieszTransformL2 V v (rieszTransformL2 V w f) =
          rieszTransformL2 V w (rieszTransformL2 V v f)) ∧
      ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (f : Lp ℂ 2 (volume : Measure V)),
        ∑ i, rieszTransformL2 V (b i) (rieszTransformL2 V (b i) f) = -f :=
  rieszTransformL2_properties

/-- **[BDKDE05b, §3], p. 4**: on Schwartz functions the `L²` Riesz transforms are the principal value
convolutions with `Γ((m + 1)/2)/π^{(m+1)/2} xⱼ/|x|^{m+1} = (2/a_{m+1}) xⱼ/|x|^{m+1}`, the components of
`𝓗`. -/
theorem section_3_riesz_b {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (v : V)
    (f : 𝓢(V, ℂ)) :
    (rieszTransformL2 V v (f.toLp 2) : V → ℂ) =ᵐ[volume] fun y =>
      temperedConvolve (((Real.Gamma ((finrank ℝ V + 1) / 2) /
        Real.pi ^ (((finrank ℝ V : ℝ) + 1) / 2) : ℝ) : ℂ) • uStar V v (-(finrank ℝ V : ℂ))) f y :=
  rieszTransformL2_toLp v f

/-- **[BDKDE05b, §3], p. 5**: `H² = 1` on the symbol, `(iω)² = 1` in `ℂ ⊗ ℝ_{0,m}`. -/
theorem section_3_hilbert_symbol_b {n : ℕ} {x : EuclideanPoint n} (hx : x ≠ 0) :
    iVec (unitDirection x) * iVec (unitDirection x) = 1 :=
  iVec_unitDirection_mul_self hx

/-! ### §4: Hilbert-like operators ([BDKDE05b, §4], pp. 6–9; [BDKDE05, §§2.2–2.3], pp. 2–3) -/

/-- **[BDKDE05b, Proposition 4.1], p. 6**, on the ball, `n ≥ 3`: `h ∈ H²` iff
`C^int[h] = lim_{x→ξ, x∈B} C[h](x) = h`, the limit an `L₂` boundary value. -/
theorem proposition_4_1_b {n : ℕ} (hn : 3 ≤ n) (h : CliffordSphereL2 n) :
    h ∈ hardyL2 n ↔ ∀ F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n),
      (∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = euclideanCliffordCoordinateEquiv n
        (cauchyTransform n h (euclideanSpaceEquiv n (r • (ω : EuclideanSpace ℝ (Fin n)))))) →
      Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 h) :=
  mem_hardyL2_iff_tendsto_cauchyTransform hn h

/-- **[BDKDE05b, Proposition 4.2], p. 6**, on the ball, `n ≥ 3`: `h ∈ H²` iff its Cauchy integral
and its Poisson transform coincide in `B`. -/
theorem proposition_4_2_b {n : ℕ} (hn : 3 ≤ n) (h : CliffordSphereL2 n) :
    h ∈ hardyL2 n ↔ ∀ x : EuclideanPoint n, euclideanNorm x < 1 →
      cauchyTransform n h x = ballPoissonL2 n h x :=
  mem_hardyL2_iff_cauchyTransform_eq_ballPoissonL2 hn h

/-- **[BDKDE05b, Proposition 4.3], p. 6**: if `B` is bounded linear and `(1 + B)/2` is a (skew)
projection onto `M`, then `B² = 1` and `B h = h ↔ h ∈ M`. -/
theorem proposition_4_3_b {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : E →L[ℝ] E}
    {M : Submodule ℝ E} (hidem : IsIdempotentElem ((1 / 2 : ℝ) • (1 + B)))
    (hrange : LinearMap.range (((1 / 2 : ℝ) • (1 + B) : E →L[ℝ] E) : E →ₗ[ℝ] E) = M) :
    B * B = 1 ∧ ∀ h : E, B h = h ↔ h ∈ M :=
  hilbertLike_sq_and_fixed hidem hrange

/-- **[BDKDE05b, §4 and Definition 4.4], p. 7**: for a Hilbert-like `B`, `h = ½f + ½B f` satisfies
`B h = h`, i.e. `h ∈ M`. -/
theorem definition_4_4_b {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : E →L[ℝ] E}
    {M : Submodule ℝ E} (hidem : IsIdempotentElem ((1 / 2 : ℝ) • (1 + B)))
    (hrange : LinearMap.range (((1 / 2 : ℝ) • (1 + B) : E →L[ℝ] E) : E →ₗ[ℝ] E) = M) (f : E) :
    (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • B f ∈ M ∧
      B ((1 / 2 : ℝ) • f + (1 / 2 : ℝ) • B f) = (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • B f :=
  hilbertLike_half_add_mem hidem hrange f

/-- **[BDKDE05b, §4 and Definition 4.4], p. 7**, on the ball, `n ≥ 3`: for a Hilbert-like `B`,
`C[½f + ½B f] = ½P[f] + ½P[B f]`, so `P[f]` and `P[B f]` are `B`-conjugate harmonic. -/
theorem definition_4_4_ball_b {n : ℕ} (hn : 3 ≤ n)
    {B : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n}
    (hidem : IsIdempotentElem ((1 / 2 : ℝ) • (1 + B)))
    (hrange : LinearMap.range (((1 / 2 : ℝ) • (1 + B) : CliffordSphereL2 n →L[ℝ] _) :
      CliffordSphereL2 n →ₗ[ℝ] _) = hardyL2 n)
    (f : CliffordSphereL2 n) {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • B f ∈ hardyL2 n ∧
      cauchyTransform n ((1 / 2 : ℝ) • f + (1 / 2 : ℝ) • B f) x =
        (1 / 2 : ℝ) • ballPoissonL2 n f x + (1 / 2 : ℝ) • ballPoissonL2 n (B f) x :=
  cauchyTransform_hilbertLike hn hidem hrange f hx

/-- **[BDKDE05b, Example 4.5], p. 7**, on the sphere: the Hilbert transform `H` arises from the
boundary value `C^int[u] = ½u + ½H[u]` of the Cauchy integral (Plemelj–Sokhotzki), `n ≥ 3`, for a
`C_∞` function `u`, with `H[u](ξ) = (2/a_n) Pv ∫ (ξ − η)/|ξ − η|ⁿ η u(η) dS(η)`. -/
theorem example_4_5_plemelj_b {n : ℕ} (hn : 3 ≤ n)
    {U : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hU : CliffordSmooth U) (u : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hu : ∀ ζ, u ζ = euclideanCliffordCoordinateEquiv n (U (euclideanSpaceEquiv n ζ))) :
    ∃ Hu : unitSphere n → EuclideanCliffordAlgebra n,
      (∀ ξ : unitSphere n, Tendsto (fun ε : ℝ => euclideanCliffordCoordinateEquiv n
          ((2 : ℝ) • sphereIntegral fun ζ : unitSphere n =>
          {ζ : unitSphere n | ε < ‖(ζ : EuclideanSpace ℝ (Fin n)) - ξ‖}.indicator (fun ζ =>
            (((sphereMeasure n).real Set.univ * ‖(ξ : EuclideanSpace ℝ (Fin n)) - ζ‖ ^ n)⁻¹ •
              (1 + CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ξ) *
                CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ζ))) *
              U (euclideanSpaceEquiv n ζ)) ζ))
        (𝓝[>] 0) (𝓝 (euclideanCliffordCoordinateEquiv n (Hu ξ)))) ∧
      (∀ ξ : unitSphere n, Tendsto (fun x => euclideanCliffordCoordinateEquiv n
          (cauchyTransform n (sphereContinuousL2 n u) x))
        (𝓝[{x | euclideanNorm x < 1}] (euclideanSpaceEquiv n ξ))
        (𝓝 (euclideanCliffordCoordinateEquiv n
          ((1 / 2 : ℝ) • U (euclideanSpaceEquiv n ξ) + (1 / 2 : ℝ) • Hu ξ)))) ∧
      (∀ ξ : unitSphere n, Tendsto (fun x => euclideanCliffordCoordinateEquiv n
          (cauchyTransform n (sphereContinuousL2 n u) x))
        (𝓝[{x | 1 < euclideanNorm x}] (euclideanSpaceEquiv n ξ))
        (𝓝 (euclideanCliffordCoordinateEquiv n
          (-((1 / 2 : ℝ) • U (euclideanSpaceEquiv n ξ)) + (1 / 2 : ℝ) • Hu ξ)))) ∧
      ∀ᵐ ξ ∂sphereMeasure n,
        sphereL2Clifford (sphereHilbert n (sphereContinuousL2 n u)) ξ = Hu ξ :=
  plemelj_sokhotzki hn hU u hu

/-- **[BDKDE05b, Example 4.5], p. 7**, on the sphere: `H` is Hilbert-like, `(1 + H)/2 = C^int` being
a projection onto `H²`. -/
theorem example_4_5_b {n : ℕ} :
    IsIdempotentElem ((1 / 2 : ℝ) • (1 + sphereHilbert n)) ∧
      LinearMap.range (((1 / 2 : ℝ) • (1 + sphereHilbert n) : CliffordSphereL2 n →L[ℝ] _) :
        CliffordSphereL2 n →ₗ[ℝ] _) = hardyL2 n :=
  sphereHilbert_isHilbertLike

/-- **[BDKDE05, §2.2], p. 2, [BDKDE05b, Examples 4.5, 4.7], pp. 7, 9**, `n ≥ 3`: in the ball
`C[f] = ½P[f] + ½P[H f] = ½P[f] + ½Q[f]` for every `f ∈ L₂`, and `C[½f + ½H f] = C[f]`. -/
theorem example_4_5 {n : ℕ} (hn : 3 ≤ n) (f : CliffordSphereL2 n) {x : EuclideanPoint n}
    (hx : euclideanNorm x < 1) :
    cauchyTransform n f x =
        (1 / 2 : ℝ) • ballPoissonL2 n f x + (1 / 2 : ℝ) • ballPoissonL2 n (sphereHilbert n f) x ∧
      cauchyTransform n f x =
        (1 / 2 : ℝ) • ballPoissonL2 n f x + (1 / 2 : ℝ) • ballConjPoissonL2 n f x ∧
      cauchyTransform n ((1 / 2 : ℝ) • f + (1 / 2 : ℝ) • sphereHilbert n f) x =
        cauchyTransform n f x :=
  cauchyTransform_eq_half_ballPoissonL2 hn f hx

/-- **[BDKDE05, §2.3], p. 3, and [BDKDE05b, Example 4.6], p. 8**: `ℙ^⊥[f] = −N ℙ[N f]` for the
orthogonal projections onto `M` and `Mᗮ`, `N` an isometry with `N² = −1` mapping `M` onto `Mᗮ`. -/
theorem example_4_6_szego {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Submodule ℝ E} [M.HasOrthogonalProjection] {N : E ≃ₗᵢ[ℝ] E} (hN : ∀ f, N (N f) = -f)
    (hmap : M.map (N.toLinearEquiv : E →ₗ[ℝ] E) = Mᗮ) (f : E) :
    Mᗮ.starProjection f = -N (M.starProjection (N f)) :=
  starProjection_orthogonal_eq_neg_conj hN hmap f

/-- **[BDKDE05, §2.3], p. 3, and [BDKDE05b, (4.4)], p. 8**: `f = ℙ[f] − N ℙ[N f]`. -/
theorem equation_4_4 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Submodule ℝ E} [M.HasOrthogonalProjection] {N : E ≃ₗᵢ[ℝ] E} (hN : ∀ f, N (N f) = -f)
    (hmap : M.map (N.toLinearEquiv : E →ₗ[ℝ] E) = Mᗮ) (f : E) :
    f = M.starProjection f - N (M.starProjection (N f)) :=
  eq_starProjection_sub_conj hN hmap f

/-- **[BDKDE05, §2.3], p. 3, and [BDKDE05b, Example 4.6], p. 8**: the `K`-transform
`K[f] = ℙ[f] + N ℙ[N f]` is a bounded linear operator with `K² = 1`, `K* = K` (unitary), `K h = h ↔
h ∈ H²`, `K g = −g ↔ g ∈ H²^⊥`, `ℙ = ½ + ½K`, `ℙ^⊥ = ½ − ½K`: `K` is Hilbert-like. -/
theorem example_4_6 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {M : Submodule ℝ E} [M.HasOrthogonalProjection] {N : E ≃ₗᵢ[ℝ] E} (hN : ∀ f, N (N f) = -f)
    (hmap : M.map (N.toLinearEquiv : E →ₗ[ℝ] E) = Mᗮ) :
    (∀ f, reflectionOperator M N (reflectionOperator M N f) = f) ∧
      IsSelfAdjoint (reflectionOperator M N) ∧
      (∀ f, ‖reflectionOperator M N f‖ = ‖f‖) ∧
      (∀ h, reflectionOperator M N h = h ↔ h ∈ M) ∧
      (∀ g, reflectionOperator M N g = -g ↔ g ∈ Mᗮ) ∧
      (∀ f, M.starProjection f = (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • reflectionOperator M N f) ∧
      (∀ f, Mᗮ.starProjection f = (1 / 2 : ℝ) • f - (1 / 2 : ℝ) • reflectionOperator M N f) :=
  reflectionOperator_properties hN hmap

/-- **[BDKDE05b, Example 4.6], p. 8**, on the sphere: the hypotheses hold for `N(ζ) = ζ`: `ζ² = −1`
and `ζ H² = H²^⊥`. -/
theorem example_4_6_sphere_b {n : ℕ} :
    (∀ f, spherePositionL2 n (spherePositionL2 n f) = -f) ∧
      (hardyL2 n).map ((spherePositionL2 n).toLinearEquiv :
        CliffordSphereL2 n →ₗ[ℝ] CliffordSphereL2 n) = (hardyL2 n)ᗮ :=
  spherePositionL2_hypotheses

/-- **[BDKDE05, §2.3], p. 3, and [BDKDE05b, p. 8]**: on the unit sphere the `K`-transform coincides
with the Hilbert transform. -/
theorem section_4_K_eq_H {n : ℕ} :
    reflectionOperator (hardyL2 n) (spherePositionL2 n) = sphereHilbert n :=
  reflectionOperator_hardyL2_eq_sphereHilbert

/-- **[BDKDE05b, Example 4.6], p. 8**: `K[1] = 1` (on the sphere, `K = H`). -/
theorem example_4_6_one_b {n : ℕ} {one : CliffordSphereL2 n}
    (hone : one = sphereRestrictL2 n (CliffordPolynomial.ofClifford 1)) :
    one ∈ hardyL2 n ∧ sphereHilbert n one = one ∧ sphereCauchyPlus n one = one ∧
      sphereCauchyMinus n one = 0 ∧
      spherePositionL2 n one ∈ hardyOuterL2 n ∧
      sphereCauchyPlus n (-spherePositionL2 n one) = 0 ∧
      sphereCauchyMinus n (-spherePositionL2 n one) = spherePositionL2 n one ∧
      sphereHilbert n (-spherePositionL2 n one) = spherePositionL2 n one :=
  sphereHilbert_one_normal hone

/-- **[BDKDE05, §2.3], p. 3, and [BDKDE05b, Example 4.6], p. 8**: if `f` is real-valued then `P[f]`
is real-valued and `P[K f] = Q[f]` is a para-bivector (in the ball). -/
theorem example_4_6_grades {n : ℕ} {f : CliffordSphereL2 n}
    (hf : ∀ᵐ ζ ∂sphereMeasure n, sphereL2Clifford f ζ ∈ euclideanGrade n 0)
    {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    (∀ A : Finset (Fin n), A.card ≠ 0 →
      euclideanCliffordCoordinateEquiv n (ballPoissonL2 n f x) A = 0) ∧
      ∀ A : Finset (Fin n), A.card ≠ 0 → A.card ≠ 2 →
        euclideanCliffordCoordinateEquiv n (ballConjPoissonL2 n f x) A = 0 :=
  ballPoissonL2_conjPoisson_grades hf hx

/-- **[BDKDE05b, p. 8]**: on the unit sphere `H* = N H N = H`, `N(ζ) = ζ`. -/
theorem section_4_comparison_b {n : ℕ} (f : CliffordSphereL2 n) :
    spherePositionL2 n (sphereHilbert n (spherePositionL2 n f)) = sphereHilbert n f ∧
      IsSelfAdjoint (sphereHilbert n) :=
  spherePositionL2_sphereHilbert_spherePositionL2 f

/-- **[BDKDE05b, p. 8]**: on the unit sphere `(1 + H)/2 = C^int = ℙ` is the orthogonal projection. -/
theorem section_4_szego_b {n : ℕ} :
    sphereCauchyPlus n = (hardyL2 n).starProjection ∧
      sphereCauchyMinus n = -(hardyL2 n)ᗮ.starProjection :=
  sphereCauchy_eq_szegoProjections

/-- **[BDKDE05, §2.2], p. 2, and [BDKDE05b, Example 4.7], p. 9**: `Q[f] = P[H f] (= P[K f])`, the
`H`-conjugate Poisson transform `Q[f](x) = (1/a_n) ∫ (1 + |x|² + 2xξ)/|x − ξ|ⁿ f(ξ) dS(ξ)`, `n ≥ 3`. -/
theorem example_4_7 {n : ℕ} (hn : 3 ≤ n) (f : CliffordSphereL2 n) {x : EuclideanPoint n}
    (hx : euclideanNorm x < 1) :
    ballPoissonL2 n (sphereHilbert n f) x = ballConjPoissonL2 n f x :=
  ballPoissonL2_sphereHilbert hn f hx

/-- **[BDKDE05, §2.2], p. 2, and [BDKDE05b, Example 4.7], p. 9**: the kernels,
`½P(x, ξ) + ½Q(x, ξ) = (1 + xξ)/|x − ξ|ⁿ`. -/
theorem example_4_7_kernel {n : ℕ} (x ξ : EuclideanPoint n) :
    (1 / 2 : ℝ) • algebraMap ℝ (EuclideanCliffordAlgebra n)
        ((1 - euclideanNormSq x) / euclideanNorm (x - ξ) ^ n) +
      (1 / 2 : ℝ) • ((euclideanNorm (x - ξ) ^ n)⁻¹ •
        (1 - CliffordAlgebra.ι (euclideanQuadraticForm n) x * CliffordAlgebra.ι (euclideanQuadraticForm n) x +
          (2 : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
            CliffordAlgebra.ι (euclideanQuadraticForm n) ξ))) =
      (euclideanNorm (x - ξ) ^ n)⁻¹ • (1 + CliffordAlgebra.ι (euclideanQuadraticForm n) x *
        CliffordAlgebra.ι (euclideanQuadraticForm n) ξ) :=
  half_poisson_add_half_conjPoisson_kernel x ξ

/-- **[BDKDE05b, Example 4.7], p. 9**: `C[f](x) = (1/a_n) ∫ (x − ξ)/|x − ξ|ⁿ ξ f(ξ) dS(ξ)`, in
correspondence with (4.1). -/
theorem example_4_7_cauchy_b {n : ℕ} (f : CliffordSphereL2 n) (x : EuclideanPoint n) :
    cauchyTransform n f x = sphereIntegral fun ξ : unitSphere n =>
      (((sphereMeasure n).real Set.univ * euclideanNorm (x - euclideanSpaceEquiv n ξ) ^ n)⁻¹ •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (x - euclideanSpaceEquiv n ξ) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ξ))) *
        sphereL2Clifford f ξ :=
  cauchyTransform_eq_sphereIntegral_sub_mul f x

/-- **[BDKDE05, §2.2], p. 2**: `Q(x, η) = 1/|x − η|^{m−1} + 2 x ∧ η/|x − η|^{m+1}` (without
`1/a_{m+1}`), `|η| = 1`. -/
theorem section_2_2_wedge {n : ℕ} {ξ : EuclideanPoint n} (hξ : euclideanNormSq ξ = 1)
    (x : EuclideanPoint n) (hx : x ≠ ξ) :
    (euclideanNorm (x - ξ) ^ n)⁻¹ •
        (1 - CliffordAlgebra.ι (euclideanQuadraticForm n) x * CliffordAlgebra.ι (euclideanQuadraticForm n) x +
          (2 : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
            CliffordAlgebra.ι (euclideanQuadraticForm n) ξ)) =
      (euclideanNorm (x - ξ) ^ (n - 2 : ℤ))⁻¹ • (1 : EuclideanCliffordAlgebra n) +
        (2 / euclideanNorm (x - ξ) ^ n) • cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm n) x)
          (CliffordAlgebra.ι (euclideanQuadraticForm n) ξ) :=
  conjPoisson_kernel_eq_add_wedge hξ x hx

/-- **[BDKDE05, §2.2], p. 2**: `C(η, x)‾ = ½P(x, η) + ½Q(x, η)`, `C(η, x) = (1 + ηx)/|1 + ηx|^{m+1}`
the Cauchy kernel (without `1/a_{m+1}`; `|1 + ηx| = |η − x|` on the sphere). -/
theorem section_2_2_cauchy_kernel {n : ℕ} (x η : EuclideanPoint n) :
    cliffordConj ((euclideanNorm (η - x) ^ n)⁻¹ • (1 + CliffordAlgebra.ι (euclideanQuadraticForm n) η *
      CliffordAlgebra.ι (euclideanQuadraticForm n) x)) =
      (1 / 2 : ℝ) • algebraMap ℝ (EuclideanCliffordAlgebra n)
          ((1 - euclideanNormSq x) / euclideanNorm (x - η) ^ n) +
        (1 / 2 : ℝ) • ((euclideanNorm (x - η) ^ n)⁻¹ •
          (1 - CliffordAlgebra.ι (euclideanQuadraticForm n) x * CliffordAlgebra.ι (euclideanQuadraticForm n) x +
            (2 : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
              CliffordAlgebra.ι (euclideanQuadraticForm n) η))) :=
  cliffordConj_cauchyKernel_eq_half_poisson x η

/-! ### §5: conjugate harmonics inducing Hilbert transforms ([BDKDE05b, §5], pp. 9–13) -/

/-- **[BDKDE05b, Definition 5.1], p. 9**: the unit ball (punctured) and its complement are radially
normal. -/
theorem definition_5_1_b {n : ℕ} :
    (∀ c : ℝ, 0 < c → c < 1 → ∀ x ∈ {x : EuclideanPoint n | x ≠ 0 ∧ euclideanNorm x < 1},
      x ≠ 0 ∧ ∀ t ∈ Set.uIcc c (euclideanNorm x),
        (t / euclideanNorm x) • x ∈ {x : EuclideanPoint n | x ≠ 0 ∧ euclideanNorm x < 1}) ∧
    ∀ c : ℝ, 1 < c → ∀ x ∈ {x : EuclideanPoint n | 1 < euclideanNorm x},
      x ≠ 0 ∧ ∀ t ∈ Set.uIcc c (euclideanNorm x),
        (t / euclideanNorm x) • x ∈ {x : EuclideanPoint n | 1 < euclideanNorm x} :=
  radiallyNormal_ball_exterior

/-- **[BDKDE05b, Proposition 5.2 (1)–(3)], pp. 9–10**: for `u` real harmonic in a radially normal
`Ω` and `C(ω)` with `Δ*C = −c^m(∂_r u)_{r=c}`, `h = r^{1−m}(∫_c^r ρ^{m−2}u(ρω) dρ + C(ω))` is
harmonic, `w = −Γ[h]` is a `W`-valued (bivector) harmonic function, and `u + w` is monogenic. -/
theorem proposition_5_2_b {n : ℕ} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) {c : ℝ} (hc : 0 < c)
    (hrad : ∀ x ∈ Ω, x ≠ 0 ∧
      ∀ t ∈ Set.uIcc c (euclideanNorm x), (t / euclideanNorm x) • x ∈ Ω)
    {u : EuclideanPoint n → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hΔu : ∀ x ∈ Ω, smoothLaplacian (fun y => algebraMap ℝ (EuclideanCliffordAlgebra n) (u y)) x = 0)
    {C : EuclideanPoint n → ℝ} (hC : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) C {x | x ≠ 0})
    (hC0 : ∀ x, ∀ t : ℝ, 0 < t → C (t • x) = C x)
    (h5 : ∀ x ∈ Ω, smoothLaplaceBeltrami (fun y => algebraMap ℝ (EuclideanCliffordAlgebra n) (C y)) x =
      algebraMap ℝ (EuclideanCliffordAlgebra n)
        (-(c ^ (n - 1) * radialDeriv u ((c / euclideanNorm x) • x)))) :
    (∀ x ∈ Ω, smoothLaplacian (fun y => algebraMap ℝ (EuclideanCliffordAlgebra n)
      (sphericalConjugatePotential u C c y)) x = 0) ∧
    (∀ x ∈ Ω,
      smoothLaplacian (fun y => -smoothAngular (fun z => algebraMap ℝ (EuclideanCliffordAlgebra n)
        (sphericalConjugatePotential u C c z)) y) x = 0 ∧
      -smoothAngular (fun z => algebraMap ℝ (EuclideanCliffordAlgebra n)
        (sphericalConjugatePotential u C c z)) x ∈ euclideanGrade n 2) ∧
    ∀ x ∈ Ω, smoothDirac (fun y => algebraMap ℝ (EuclideanCliffordAlgebra n) (u y) +
      -smoothAngular (fun z => algebraMap ℝ (EuclideanCliffordAlgebra n)
        (sphericalConjugatePotential u C c z)) y) x = 0 :=
  sphericalConjugatePotential_conjugateHarmonic hΩ hc hrad hu hΔu hC hC0 h5

/-- **[BDKDE05b, Proposition 5.2 (3)], p. 10**: `f = u + w = (E − Γ + m − 1)[h]`. -/
theorem proposition_5_2_iii_b {n : ℕ} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) {c : ℝ}
    (hc : 0 < c)
    (hrad : ∀ x ∈ Ω, x ≠ 0 ∧ ∀ t ∈ Set.uIcc c (euclideanNorm x), (t / euclideanNorm x) • x ∈ Ω)
    {u : EuclideanPoint n → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hΔu : ∀ x ∈ Ω, smoothLaplacian (fun y => algebraMap ℝ (EuclideanCliffordAlgebra n) (u y)) x = 0)
    {C : EuclideanPoint n → ℝ} (hC : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) C {x | x ≠ 0})
    (hC0 : ∀ x, ∀ t : ℝ, 0 < t → C (t • x) = C x) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    algebraMap ℝ (EuclideanCliffordAlgebra n) (u x) +
        -smoothAngular (fun y => algebraMap ℝ _ (sphericalConjugatePotential u C c y)) x =
      smoothEuler (fun y => algebraMap ℝ _ (sphericalConjugatePotential u C c y)) x -
        smoothAngular (fun y => algebraMap ℝ _ (sphericalConjugatePotential u C c y)) x +
        ((n : ℝ) - 2) • algebraMap ℝ _ (sphericalConjugatePotential u C c x) :=
  add_neg_smoothAngular_sphericalConjugatePotential hΩ hc hrad hu hΔu hC hC0 hx

/-- **[BDKDE05b, Example 5.3], p. 11**: the conjugate Poisson kernel
`Q̃(rω, η) = (2/|rω − η|^{m+1} − ((m − 1)/r^m) F(r, ⟨ω, η⟩)) rω ∧ η` (without `1/a_{m+1}`), the
harmonic complement of the Poisson kernel constructed in [BDeS04] (`ballConjPoisson`, [BVA93]'s
`Q_m`), with `F = conjPoissonPrimitive n`; the printed `∂_rF` is refuted
(`example_5_3_b_printed`). -/
theorem example_5_3_kernel_b {n : ℕ} (hn : 2 ≤ n) {x y : EuclideanPoint n} (hx : x ≠ 0)
    (hx1 : euclideanNormSq x < 1) (hy : euclideanNormSq y = 1) :
    ballConjPoisson x y =
      (2 / euclideanNorm (y - x) ^ n - ((n : ℝ) - 2) / euclideanNorm x ^ (n - 1) *
        conjPoissonPrimitive n (euclideanNorm x) ((∑ i, x i * y i) / euclideanNorm x)) •
      cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm n) x)
        (CliffordAlgebra.ι (euclideanQuadraticForm n) y) :=
  ballConjPoisson_eq hn hx hx1 hy

/-- **[BDKDE05b, Example 5.3], p. 11**, corrected: `F(0, t) = 0`. -/
theorem example_5_3_F_zero_b (n : ℕ) (t : ℝ) : conjPoissonPrimitive n 0 t = 0 :=
  conjPoissonPrimitive_zero n t

/-- **[BDKDE05b, Example 5.3], p. 11**, corrected: `∂_r F = r^{m−1}/(1 − 2rt + r²)^{(m+1)/2}`
(`m + 1 = n`). -/
theorem example_5_3_F_deriv_b {t : ℝ} (ht : |t| < 1) (n : ℕ) (r : ℝ) :
    HasDerivAt (fun r => conjPoissonPrimitive n r t)
      (r ^ (n - 2) / conjPoissonA r t ^ ((n : ℝ) / 2)) r :=
  hasDerivAt_conjPoissonPrimitive_right ht n r

/-- **[BDKDE05b, Example 5.3], p. 11, and §6, p. 14**: with `P`, the kernel `Q̃` adds up to a
monogenic kernel in the ball. -/
theorem example_5_3_monogenic_b {n : ℕ} (hn : 2 ≤ n) {y : EuclideanPoint n}
    (hy : euclideanNormSq y = 1) :
    SmoothMonogenicOnNhd
      (fun x => algebraMap ℝ (EuclideanCliffordAlgebra n)
        ((1 - euclideanNormSq x) / euclideanNorm (x - y) ^ n) + ballConjPoisson x y)
      {x | euclideanNormSq x < 1} :=
  smoothMonogenicOnNhd_poisson_add_ballConjPoisson hn hy

/-- **[BDKDE05b, Example 5.3], p. 11**: `h = r^{1−m} ∫₀ʳ ρ^{m+k−2} S_k(ω) dρ = S_k(x)/(m + k − 1)`, term
by term: for `u` homogeneous of degree `k`, `n + k ≥ 3`. -/
theorem example_5_3_potential_b {n : ℕ} {u : EuclideanPoint n → ℝ} {k : ℕ} (hk : 3 ≤ n + k)
    (hhom : ∀ x, ∀ t : ℝ, 0 < t → u (t • x) = t ^ k * u x) {x : EuclideanPoint n} (hx : x ≠ 0) :
    sphericalConjugatePotential u (fun _ => 0) 0 x = u x / ((n : ℝ) + k - 2) :=
  sphericalConjugatePotential_homogeneous hk hhom hx

/-- **[BDKDE05b, Example 5.3], p. 12**: `ΓP_k = −kP_k`, `ΓQ_{k−1} = (m + k − 1)Q_{k−1}`,
`P_k = ((k + m − 1) − Γ)/(2k + m − 1) S_k`, `Q_{k−1} = (k + Γ)/(2k + m − 1) S_k`, and
`−Γ S_k/(m + k − 1) = (k/(m + k − 1)) P_k − Q_{k−1}`, here at degree `k + 1`, `n = m + 1 ≥ 1`. -/
theorem example_5_3_decomposition_b {n : ℕ} (hn : 0 < n) {k : ℕ} {A B : CliffordPolynomial n}
    (hA : A ∈ homogeneousMonogenicSubmodule n (k + 1))
    (hB : B ∈ homogeneousMonogenicSubmodule n k) :
    polynomialAngular A = -((k : ℝ) + 1) • A ∧
      polynomialAngular (polynomialPosition B) = ((k : ℝ) + n - 1) • polynomialPosition B ∧
      harmonicMonogenicProjection n (k + 1) (A + polynomialPosition B) = A ∧
      ((2 * ((k + 1 : ℕ) : ℝ) + n - 2))⁻¹ • (((k : ℝ) + 1) • (A + polynomialPosition B) +
        polynomialAngular (A + polynomialPosition B)) = polynomialPosition B ∧
      (((n : ℝ) + k - 1) ≠ 0 → -(((n : ℝ) + k - 1)⁻¹ • polynomialAngular (A + polynomialPosition B)) =
        (((k : ℝ) + 1) / ((n : ℝ) + k - 1)) • A - polynomialPosition B) :=
  polynomialAngular_harmonic_decomposition hn hA hB

/-- **[BDKDE05b, Example 5.3], p. 12**: `P_k[f](ω) = −(1/a_{m+1}) ω ∫_{S^m} {C_k^{(m+1)/2}(t) ω −
C_{k−1}^{(m+1)/2}(t) η} f(η) dη`, `t = ⟨ω, η⟩`, at `k + 1`, `n = m + 1 ≥ 2`. -/
theorem example_5_3_projection_P_b {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (f : CliffordSphereL2 n) :
    (sphericalDiracPiece n (.inl (k + 1))).starProjection f =ᵐ[sphereMeasure n] fun ω =>
      cliffordEuclideanCoord n
        (-(((sphereMeasure n).real Set.univ)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω)) *
          sphereIntegral fun η =>
            ((gegenbauerPolynomial ((n : ℝ) / 2) (k + 1)).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
                CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) -
              (gegenbauerPolynomial ((n : ℝ) / 2) k).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
                CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)) * sphereL2Clifford f η) :=
  sphericalMonogenicProjection_succ_ae_eq_neg_mul_half hn k f

/-- **[BDKDE05b, Example 5.3], p. 12**: `P_0[f](ω) = −(1/a_{m+1}) ω ∫ C_0^{(m+1)/2}(t) ω f(η) dη`
(`C_{−1} = 0`), `n = m + 1 ≥ 1`. -/
theorem example_5_3_projection_P_zero_b {n : ℕ} (hn : 1 ≤ n) (f : CliffordSphereL2 n) :
    (sphericalDiracPiece n (.inl 0)).starProjection f =ᵐ[sphereMeasure n] fun ω =>
      cliffordEuclideanCoord n
        (-(((sphereMeasure n).real Set.univ)⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω)) *
          sphereIntegral fun η =>
            ((gegenbauerPolynomial ((n : ℝ) / 2) 0).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
                CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω)) * sphereL2Clifford f η) :=
  sphericalMonogenicProjection_zero_ae_eq_neg_mul_half hn f

/-- **[BDKDE05b, Example 5.3], p. 12**: `Q_k[f](ω) = −(1/a_{m+1}) ∫_{S^m} {C_k^{(m+1)/2}(t) ω −
C_{k−1}^{(m+1)/2}(t) η} η f(η) dη`, at `k + 1`, `n = m + 1 ≥ 2`. -/
theorem example_5_3_projection_Q_b {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (f : CliffordSphereL2 n) :
    (sphericalDiracPiece n (.inr (k + 1))).starProjection f =ᵐ[sphereMeasure n] fun ω =>
      cliffordEuclideanCoord n (-((sphereMeasure n).real Set.univ)⁻¹ • sphereIntegral fun η =>
        (((gegenbauerPolynomial ((n : ℝ) / 2) (k + 1)).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) -
          (gegenbauerPolynomial ((n : ℝ) / 2) k).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)) * CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)) *
          sphereL2Clifford f η) :=
  sphericalMonogenicPositionProjection_succ_ae_eq_half hn k f

/-- **[BDKDE05b, Example 5.3], p. 12**: `Q_0[f](ω) = −(1/a_{m+1}) ∫ C_0^{(m+1)/2}(t) ω η f(η) dη`,
`n = m + 1 ≥ 1`. -/
theorem example_5_3_projection_Q_zero_b {n : ℕ} (hn : 1 ≤ n) (f : CliffordSphereL2 n) :
    (sphericalDiracPiece n (.inr 0)).starProjection f =ᵐ[sphereMeasure n] fun ω =>
      cliffordEuclideanCoord n (-((sphereMeasure n).real Set.univ)⁻¹ • sphereIntegral fun η =>
        (((gegenbauerPolynomial ((n : ℝ) / 2) 0).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω)) * CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)) *
          sphereL2Clifford f η) :=
  sphericalMonogenicPositionProjection_zero_ae_eq_half hn f

/-- **[BDKDE05b, Definition 5.4], p. 12**: the interior `D`-transform
`D^int[f] = ∑_k (k/(m + k − 1)) P_k[f] − Q_k[f]`, `n = m + 1 ≥ 2`. -/
theorem definition_5_4_b {n : ℕ} (hn : 2 ≤ n) (f : CliffordSphereL2 n) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim
      (fun k : ℕ => ((k : ℝ) / ((n : ℝ) + k - 2)) •
        (sphericalDiracPiece n (.inl k)).starProjection f)
      (fun k : ℕ => -(sphericalDiracPiece n (.inr k)).starProjection f) i)
      (sphereInteriorHilbert n f) :=
  hasSum_sphereInteriorHilbert hn f

/-- **[BDKDE05b, Proposition 5.5], p. 12**: `D^int` is a self-adjoint bounded linear operator on
`L₂(S^m)`, `n ≥ 2`. -/
theorem proposition_5_5_b {n : ℕ} (hn : 2 ≤ n) :
    (∀ f g : CliffordSphereL2 n, sphereInteriorHilbert n (f + g) =
      sphereInteriorHilbert n f + sphereInteriorHilbert n g) ∧
    (∀ (c : ℝ) (f : CliffordSphereL2 n), sphereInteriorHilbert n (c • f) =
      c • sphereInteriorHilbert n f) ∧
    (∀ f : CliffordSphereL2 n, ‖sphereInteriorHilbert n f‖ ≤ ‖f‖) ∧
    (∀ f g : CliffordSphereL2 n,
      inner ℝ (sphereInteriorHilbert n f) g = inner ℝ f (sphereInteriorHilbert n g)) :=
  sphereInteriorHilbert_bounded_selfAdjoint hn

/-- **[BDKDE05b, Example 5.3], pp. 11–12**: the scheme's conclusion, the Poisson integrals of `f` and
of `D^int[f]` add up to a left-monogenic function in the ball, `n ≥ 3`. -/
theorem example_5_3_scheme_b {n : ℕ} (hn : 3 ≤ n) (f : CliffordSphereL2 n) :
    CliffordContDiffOn 2 (fun x => (euclideanCliffordCoordinateEquiv n).symm
        (ballPoissonIntegral (sphereL2Clifford f) x +
          ballPoissonIntegral (sphereL2Clifford (sphereInteriorHilbert n f)) x))
        {x | euclideanNorm x < 1} ∧
      Set.EqOn (smoothDirac fun x => (euclideanCliffordCoordinateEquiv n).symm
        (ballPoissonIntegral (sphereL2Clifford f) x +
          ballPoissonIntegral (sphereL2Clifford (sphereInteriorHilbert n f)) x)) 0
        {x | euclideanNorm x < 1} :=
  ballPoisson_add_sphereInteriorHilbert_monogenic hn f

/-- **[BDKDE05b, §5], p. 10**: the Kelvin inversion is an involution, `K = K⁻¹`. -/
theorem section_5_kelvin_b {n : ℕ} {u : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    kelvinTransform (kelvinTransform u) x = u x :=
  kelvinTransform_kelvinTransform hx

/-- **[BDKDE05b, §5], p. 10**: the Kelvin inversion maps harmonic functions on `Ω` to harmonic
functions on the inverted set, so `P^ext[f] = K(P^int[f])` is harmonic outside the ball. -/
theorem section_5_kelvin_harmonic_b {n : ℕ} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n} (hu : CliffordContDiffOn 2 u Ω)
    (hΔ : Set.EqOn (smoothLaplacian u) 0 Ω) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 (kelvinTransform u))
      ((euclideanSpaceEquiv n) ⁻¹' ({0}ᶜ ∩ inversionMap ⁻¹' Ω)) :=
  kelvinTransform_harmonicOnNhd hΩ hu hΔ

/-- **[BDKDE05b, Example 5.6], p. 12**: `K(S_k[f])(x) = r^{1−k−m} S_k[f](ω)`: for `u` homogeneous of
degree `k`, `K(u)(x) = |x|^{2−n−2k} u(x)`. -/
theorem example_5_6_b {n : ℕ} {u : EuclideanPoint n → EuclideanCliffordAlgebra n} {k : ℝ}
    {x : EuclideanPoint n} (hx : x ≠ 0) (hu : ∀ t : ℝ, 0 < t → u (t • x) = t ^ k • u x) :
    kelvinTransform u x = euclideanNormSq x ^ ((2 - (n : ℝ) - 2 * k) / 2) • u x :=
  kelvinTransform_of_homogeneous hx hu

/-- **[BDKDE05b, Definition 5.7], p. 13**: the exterior `D`-transform
`D^ext[f] = ∑_{k≥1} −P_k[f] + ((m + k − 1)/k) Q_{k−1}[f]`, `n = m + 1 ≥ 2`. -/
theorem definition_5_7_b {n : ℕ} (hn : 2 ≤ n) (f : CliffordSphereL2 n) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim
      (fun k : ℕ => (if k = 0 then (0 : ℝ) else -1) •
        (sphericalDiracPiece n (.inl k)).starProjection f)
      (fun j : ℕ => (((n : ℝ) + j - 1) / ((j : ℝ) + 1)) •
        (sphericalDiracPiece n (.inr j)).starProjection f) i)
      (sphereExteriorDTransform n f) :=
  hasSum_sphereExteriorDTransform hn f

/-- **[BDKDE05b, Proposition 5.8], p. 13**: `D^ext` is a self-adjoint bounded linear operator on
`L₂(S^m)`, `n ≥ 2`. -/
theorem proposition_5_8_b {n : ℕ} (hn : 2 ≤ n) :
    (∀ f g : CliffordSphereL2 n, sphereExteriorDTransform n (f + g) =
      sphereExteriorDTransform n f + sphereExteriorDTransform n g) ∧
    (∀ (c : ℝ) (f : CliffordSphereL2 n), sphereExteriorDTransform n (c • f) =
      c • sphereExteriorDTransform n f) ∧
    (∀ f : CliffordSphereL2 n, ‖sphereExteriorDTransform n f‖ ≤ n * ‖f‖) ∧
    (∀ f g : CliffordSphereL2 n,
      inner ℝ (sphereExteriorDTransform n f) g = inner ℝ f (sphereExteriorDTransform n g)) :=
  sphereExteriorDTransform_bounded_selfAdjoint hn

/-- **[BDKDE05b, §5], p. 13**: the `D`-transforms of a constant are zero, `n ≥ 2`. -/
theorem section_5_constants_b {n : ℕ} (hn : 2 ≤ n) (a : EuclideanCliffordAlgebra n) :
    sphereInteriorHilbert n (sphereRestrictL2 n (CliffordPolynomial.ofClifford a)) = 0 ∧
      sphereExteriorDTransform n (sphereRestrictL2 n (CliffordPolynomial.ofClifford a)) = 0 :=
  sphereDTransforms_const hn a

/-- **[BDKDE05b, §§5–6], pp. 13–14**: the `D`-transforms do not square to the identity, and
`D^int ≠ H` (on `1`), `n ≥ 2`. -/
theorem section_5_not_involutive_b {n : ℕ} (hn : 2 ≤ n) :
    sphereInteriorHilbert n (sphereInteriorHilbert n
        (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1))) ≠
        sphereRestrictL2 n (CliffordPolynomial.ofClifford 1) ∧
      sphereExteriorDTransform n (sphereExteriorDTransform n
        (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1))) ≠
        sphereRestrictL2 n (CliffordPolynomial.ofClifford 1) ∧
      sphereInteriorHilbert n (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1)) ≠
        sphereHilbert n (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1)) :=
  sphereDTransforms_not_involutive hn

/-- **[BDKDE05b, §5], p. 13**: `D^int + D^ext = (m − 1) ∑_{k≥1} [−P_k/(m + k − 1) + Q_{k−1}/k]`,
`n = m + 1 ≥ 2`. -/
theorem section_5_sum_b {n : ℕ} (hn : 2 ≤ n) (f : CliffordSphereL2 n) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim
      (fun k : ℕ => (((n : ℝ) - 2) * (if k = 0 then (0 : ℝ) else -(1 / ((n : ℝ) + k - 2)))) •
        (sphericalDiracPiece n (.inl k)).starProjection f)
      (fun j : ℕ => (((n : ℝ) - 2) / ((j : ℝ) + 1)) •
        (sphericalDiracPiece n (.inr j)).starProjection f) i)
      (sphereInteriorHilbert n f + sphereExteriorDTransform n f) :=
  hasSum_sphereInteriorHilbert_add_sphereExteriorDTransform hn f

/-- **[BDKDE05b, §5], p. 13**, corrected: for `m = 1` (`n = 2`) the exterior `D`-transform is minus
the interior one, `D^ext = −D^int` (the printed "coincide" is `section_5_coincide_b_printed`). -/
theorem section_5_coincide_b (f : CliffordSphereL2 2) :
    sphereExteriorDTransform 2 f = -sphereInteriorHilbert 2 f :=
  sphereExteriorDTransform_two f

/-- **[BDKDE05b, §5], p. 13**: the interior and exterior `D`-transforms differ in every dimension,
`n ≥ 2`: on the unit normal `ω`, `D^int ω = −ω` and `D^ext ω = (n − 1)ω`. -/
theorem section_5_differ_b {n : ℕ} (hn : 2 ≤ n) :
    sphereInteriorHilbert n (spherePositionL2 n (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1)))
      ≠ sphereExteriorDTransform n
        (spherePositionL2 n (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1))) :=
  sphereInteriorHilbert_ne_sphereExteriorDTransform hn

/-! ### §6: conclusion ([BDKDE05b, §6], pp. 13–14) -/

/-- **[BDKDE05b, §6], p. 14**: `H[f] = ∑_k P_k[f] − Q_{k−1}[f]`, `P_k[f]` and `Q_{k−1}[f]` being
eigenfunctions of `H` with eigenvalues `+1` and `−1`. -/
theorem section_6_hilbert_b {n : ℕ} (f : CliffordSphereL2 n) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim (fun k => (sphericalDiracPiece n (.inl k)).starProjection f)
      (fun k => -(sphericalDiracPiece n (.inr k)).starProjection f) i) (sphereHilbert n f) :=
  hasSum_sphereHilbert f

/-- **[BDKDE05b, §6], p. 14**: `H² = 1` and `H` is onto. -/
theorem section_6_hilbert_sq_b {n : ℕ} :
    Function.Surjective (sphereHilbert n) ∧ ∀ f, sphereHilbert n (sphereHilbert n f) = f :=
  sphereHilbert_surjective_involutive

/-- **[BDKDE05b, §6], p. 14**: the `H`-conjugate Poisson kernel `Q` is para-bivector valued while
`Q̃` is a pure bivector. -/
theorem section_6_bivector_b {n : ℕ} (x y : EuclideanPoint n) :
    ballConjPoisson x y ∈ euclideanGrade n 2 :=
  ballConjPoisson_mem_euclideanGrade x y

/-- **[BDKDE05b, §6], p. 14**: `Q̃ ≠ Q`, and `P` and `Q̃` add up to a monogenic kernel which is not
the Cauchy kernel: `½P + ½Q̃ ≠ (1 + xξ)/|x − ξ|ⁿ = ½P + ½Q`. -/
theorem section_6_not_cauchy_b {n : ℕ} {ξ : EuclideanPoint n} (hξ : euclideanNormSq ξ = 1)
    {x : EuclideanPoint n} (hx : euclideanNormSq x < 1) :
    ballConjPoisson x ξ ≠
        (euclideanNorm (x - ξ) ^ n)⁻¹ • (1 - CliffordAlgebra.ι (euclideanQuadraticForm n) x *
          CliffordAlgebra.ι (euclideanQuadraticForm n) x + (2 : ℝ) •
            (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
              CliffordAlgebra.ι (euclideanQuadraticForm n) ξ)) ∧
      (1 / 2 : ℝ) • algebraMap ℝ (EuclideanCliffordAlgebra n)
          ((1 - euclideanNormSq x) / euclideanNorm (x - ξ) ^ n) +
        (1 / 2 : ℝ) • ballConjPoisson x ξ ≠ (euclideanNorm (x - ξ) ^ n)⁻¹ •
          (1 + CliffordAlgebra.ι (euclideanQuadraticForm n) x *
            CliffordAlgebra.ι (euclideanQuadraticForm n) ξ) :=
  ballConjPoisson_ne_kernel hξ hx

/-! ### Errata: the printed forms that fail -/

/-- **[BDKDE05b, §2], p. 4**, as printed: the restriction `Q_k(ω) = ω P_k(ω)` of
`Q_k(x) = x̄ P_k(x)/|x|^{m+2k}` fails (`k = 0`, `P₀ = 1`, `ω = e₁`); it is `−ω P_k(ω)`
(`section_2_outer_b`). -/
theorem section_2_outer_b_printed :
    ¬ ∀ n k : ℕ, ∀ P ∈ homogeneousMonogenicSubmodule n k, ∀ ω : EuclideanPoint n,
      euclideanNorm ω = 1 →
      (euclideanNorm ω ^ (n + 2 * k))⁻¹ •
          (cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm n) ω) *
            cliffordPolynomialRealize n P ω) =
        CliffordAlgebra.ι (euclideanQuadraticForm n) ω * cliffordPolynomialRealize n P ω :=
  not_outerSphericalMonogenic_restrict_printed

/-- **[BDKDE05b, Example 5.3], p. 11, and §6, p. 14**, as printed: with
`∂_r F = r^{(m+1)/2}/(1 − 2rt + r²)^{(m+1)/2}`, `F(0, t) = 0`, the kernel
`(2/|x − η|^{m+1} − ((m − 1)/r^m) F(r, ⟨ω, η⟩)) x ∧ η` is not the harmonic complement `Q̃` of the
Poisson kernel (`m = 2`, `x = ½e₁`, `η = e₂`); the correct `∂_r F = r^{m−1}/(…)^{(m+1)/2}` is
`example_5_3_F_deriv_b`. -/
theorem example_5_3_b_printed :
    ¬ ∀ n : ℕ, 2 ≤ n → ∀ x y : EuclideanPoint n, x ≠ 0 → euclideanNormSq x < 1 →
      euclideanNormSq y = 1 →
      ballConjPoisson x y =
        (2 / euclideanNorm (y - x) ^ n - ((n : ℝ) - 2) / euclideanNorm x ^ (n - 1) *
          conjPoissonPrimitivePrinted n (euclideanNorm x)
            ((∑ i, x i * y i) / euclideanNorm x)) •
        cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm n) x)
          (CliffordAlgebra.ι (euclideanQuadraticForm n) y) :=
  not_ballConjPoisson_printed

/-- **[BDKDE05b, §5], p. 13**, as printed: "only in the case `m = 1` the interior and exterior
`D`-transforms coincide" fails for `m = 1` itself: there `D^ext = −D^int` (`section_5_coincide_b`),
and on `ω`, `D^int ω = −ω ≠ ω = D^ext ω`. -/
theorem section_5_coincide_b_printed :
    ¬ ∀ f : CliffordSphereL2 2, sphereInteriorHilbert 2 f = sphereExteriorDTransform 2 f :=
  not_sphereInteriorHilbert_eq_sphereExteriorDTransform_two_printed

end CliffordAnalysis.BDKDE05
