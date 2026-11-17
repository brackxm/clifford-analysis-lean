# Clifford Analysis in Lean

A Lean/mathlib formalization of foundational **Euclidean Clifford analysis**, developed from an abstract Dirac-operator factorization through Fischer decomposition, polynomial Cauchy–Kovalevskaya extension, constructive polynomial monogenic bases with plane-wave spanning, and a smooth Euclidean layer — realization, the local theory, the Cauchy kernel, reflections, the `Spin` action, the inversion and the Kelvin transform — to analysis on the sphere and the unit ball, the axial theory and Clifford-valued distributions, with the special polynomials of the theory: the Clifford–Hermite polynomials with Rodrigues' formula, the Clifford–Gegenbauer polynomials on the unit ball with their orthogonality, norms and completeness, and the Cauchy–Kovalevskaya extensions of `xˢPₖ` through Gegenbauer polynomials. Built on the Fischer decomposition are Almansi's theorem for `ker Dᵐ` and `ker Δᵐ`, Fischer's theorem for an arbitrary homogeneous `p`, the Fueter–Sce theorem for the powers `(x₀+x)ᵏ` with Sommen's generalization to `(x₀+x)ᵏPₖ`, and paravector-valued conjugate harmonics. The polynomial operator algebra is proved alongside these rather than underneath them — see [Homogeneous polynomial calculus](#homogeneous-polynomial-calculus).

The library formalizes, area by area in the order of the [Main results](#main-results), which follow the library's layers:

- **Clifford algebra and polynomial operators.** The abstract identity `D² = −Δ` for commuting
  coordinate operators and a negative orthonormal Clifford frame; the canonical Euclidean frame on
  `Fin n → ℝ`; the basis of `Cl_{0,n}` by the ordered monomials `e_S`, with the
  multiplication table `e_{S}e_T = ±e_{S△T}` and `[āa]₀ = ∑_{S}a_S²`; Clifford-valued
  polynomials, their homogeneous, harmonic and monogenic pieces, and the operator algebra
  `X² = −|x|²`, `DX+XD = −2E−n`, `[E,X] = X`, `[E,D] = −D` (the first holds by definition; its
  content is `polynomialRadiusSquared_tmul`). See [Dirac factorization](#dirac-factorization) and
  [Homogeneous polynomial calculus](#homogeneous-polynomial-calculus).
- **Fischer decompositions.** The monogenic, harmonic and scalar Fischer decompositions, with
  uniqueness, as internal direct sums, `P_d = ⨁ₛXˢM_{d−s}` and
  `P_d = ⨁ⱼ|x|^{2j}H_{d−2j}`; monogenic projections; the dimensions of the harmonic and
  monogenic spaces; **Almansi's theorem** for `ker Dᵐ` and `ker Δᵐ` [MR02]; the Fischer
  inner product and the Clifford-valued Fischer form, with positive definite scalar part, for which
  all three decompositions are orthogonal; and **Fischer's theorem** for an arbitrary homogeneous
  `p` [Fis18]. See [Fischer decomposition](#fischer-decomposition) through
  [The Clifford-valued Fischer form](#the-clifford-valued-fischer-form).
- **The angular operator, the monogenicity criterion, reflections and `Spin`.**
  `Γ = −XD−E` with its eigenvalues on the Fischer pieces, and the converse; `f` is monogenic
  iff `f` and `Xf` are harmonic, on polynomials and smooth functions; reflections and mathlib's
  `spinGroup` act on polynomials and on smooth functions, commuting with `D` and `X`. See
  [The angular operator and the monogenicity criterion](#the-angular-operator-and-the-monogenicity-criterion)
  and [Reflections and the Spin action](#reflections-and-the-spin-action).
- **Cauchy–Kovalevskaya extension and Fueter polynomials.** The finite polynomial CK extension with
  boundary recovery, uniqueness and its dimension formula; explicit Fueter bases and the transported
  CK/Fueter algebra; the right `Cl_{0,n}`-module structure, the right Dirac operator and
  two-sided monogenics; the Fueter expansion; the classical symmetrized Fueter polynomial `V_α`,
  equal to `CK(xᵅ)` for every exponent, with three independent proofs of its
  monogenicity; and plane-wave spanning [Som88]. See
  [Polynomial Cauchy–Kovalevskaya extension](#polynomial-cauchykovalevskaya-extension) through
  [Plane-wave spanning](#plane-wave-spanning), and
  [The right Clifford-module structure](#the-right-clifford-module-structure).
- **Harmonic functions in `n+1` variables.** `DD̄ = D̄D = Δ_{n+1}` for the conjugate CK
  operator; every harmonic polynomial on `ℝ^{n+1}`, `n ≥ 1`, is the scalar part of a
  CK-monogenic one [BDS82, 8.6], and the analogue on `ℝⁿ` for `n ≠ 1`; conjugate
  harmonics [BDS02], paravector-valued ones, and the Riesz system [Del07]. See
  [The conjugate CK operator and harmonic scalar parts](#the-conjugate-ck-operator-and-harmonic-scalar-parts)
  and [Conjugate harmonics and the Riesz system](#conjugate-harmonics-and-the-riesz-system).
- **Gegenbauer polynomials and the Fueter–Sce theorem.** The one-variable `Cₖ^μ` with
  orthogonality, norms, completeness and Rodrigues' formula; the CK extensions of `xˢPₖ` in the
  Gegenbauer closed form of [DSS92, III.2.2] and the Fischer decomposition of the CK-monogenics; the
  **Fueter–Sce theorem** on polynomials [DDG23] and **Sommen's generalization** [Som00]. See
  [The one-variable Gegenbauer polynomials](#the-one-variable-gegenbauer-polynomials),
  [CK extensions of the Fischer pieces](#ck-extensions-of-the-fischer-pieces) and
  [The Fueter–Sce theorem](#the-fuetersce-theorem).
- **Smooth functions.** A smooth Clifford-valued function model with no norm imposed on the
  Clifford algebra, proved canonical (independent of the basis, and agreeing with `ContDiff` for any
  compatible norm); injective polynomial realization compatible with derivatives and with `D`;
  `D² = −Δ` against mathlib's `InnerProductSpace.laplacian`; the local theory on open sets;
  the Cauchy kernel, left and right monogenic off the origin, the inversion, and reflections in
  hyperplanes and spheres. See [Smooth Euclidean realization](#smooth-euclidean-realization) through
  [The Cauchy kernel, the inversion and reflections in spheres](#the-cauchy-kernel-the-inversion-and-reflections-in-spheres).
- **Spherical monogenics and harmonics, inner and outer.** Restriction to `S^{n−1}`, injective on
  each homogeneous piece, with the dimensions `2ⁿC(n+d−2,d)` and
  `C(n+k−1,k)−C(n+k−3,k−2)`; outer spherical monogenics, with
  `I*:M⁺(k) ≅ M⁻(k)` for `n ≥ 2`; Euler's identity and the smooth operator relations; the
  Kelvin transform and the outer spherical harmonics. See
  [Spherical monogenics](#spherical-monogenics),
  [Spherical harmonics](#spherical-harmonics),
  [Outer spherical monogenics and the smooth operator relations](#outer-spherical-monogenics-and-the-smooth-operator-relations)
  and [The Kelvin transform and outer spherical harmonics](#the-kelvin-transform-and-outer-spherical-harmonics).
- **Analysis on the sphere.** The surface measure and polar integration; the `L²(σ)`
  pairings and their bridge to the Gaussian inner product; completeness, orthogonality, Parseval and
  the Hilbert sums, real and Clifford-valued; the rotation invariance of `σ` and the unitary
  `O(n)` and `Spin` actions, `𝓗ₖ` irreducible under `O(n)`; zonal
  harmonics and the addition theorem; the Funk–Hecke formula; the moments of the sphere, the
  mean-value property and Pizzetti's formula; the Dirichlet problem for harmonic polynomials and the
  maximum principle; the Laplace–Beltrami and spherical Dirac operators. See
  [Polar integration and the surface measure](#polar-integration-and-the-surface-measure) through
  [The Laplace–Beltrami operator](#the-laplacebeltrami-operator).
- **Harmonic analysis through the Poisson integral.** The Dirichlet problem on the ball for
  continuous data, existence and uniqueness; the weak and strong maximum principles and Harnack's
  inequality and principle; the maximum modulus theorem for monogenic functions; the mean-value
  theorem for harmonic and monogenic functions and its converse; removable singularities of
  harmonic and monogenic functions and the converse of Kelvin's characterization; Weierstrass' and
  Liouville's theorems for harmonic and monogenic functions; harmonic and `C²` monogenic
  functions are `C^∞` and real analytic, with the identity theorem and unique continuation
  from a hyperplane; the Schwarz reflection principle; and the same theorems for smooth solutions
  of `(∂₀+D)F = 0` on `ℝ×ℝⁿ`, whose coordinates are harmonic on
  `ℝ^{n+1}`, with the CK extension unique among them and the `e₀` identification
  carrying `∂₀+D` to the Dirac operator of `ℝ^{n+1}`. Cauchy's theorem, Morera's
  theorem and the Cauchy–Pompeiu and Cauchy integral formulas on boxes and balls, with the divergence
  theorem on balls and annuli, the Laurent series in an annulus and about an isolated singular point,
  and residues. See
  [Harmonic analysis through the Poisson integral](#harmonic-analysis-through-the-poisson-integral).
- **Clifford–Hermite and Clifford–Gegenbauer polynomials.** Closed forms, the dimension shift,
  Rodrigues' formula, orthogonality and closed-form norms; for the Clifford–Gegenbauer polynomials
  on the unit ball, completeness: `L²(B(1);(1−|x|²)ᵅ)` is the Hilbert sum of the spaces
  `Cᵅₛ(Mₖ)`. See [The Clifford–Hermite polynomials](#the-cliffordhermite-polynomials) and
  [The Clifford–Gegenbauer polynomials](#the-cliffordgegenbauer-polynomials).
- **The axial theory.** The smooth axial calculus on `ℝ^{n+1}`; the Fueter–Sce theorem and
  Sommen's generalization for smooth axial data, on all of `ℝ^{n+1}` and on the axially
  symmetric open sets, which are exactly the open `O(n)`-invariant ones, and for intrinsic holomorphic
  functions, the axis included; and the polynomial
  theorems recovered through the realization of CK polynomials. See
  [Axial functions and the smooth Fueter–Sce theorem](#axial-functions-and-the-smooth-fuetersce-theorem).
- **Distributions.** Clifford-valued distributions on `ℝⁿ` built on mathlib's
  `Distribution`, the distributional Dirac operator, left and right, extending the smooth ones, and
  the Cauchy kernel as a fundamental solution, `DE = ED = δ`. See
  [Clifford-valued distributions](#clifford-valued-distributions).

Formalizing the sources found errors in them; they are listed under
[Errors found in the sources](#errors-found-in-the-sources).

The implementation is deliberately layered: the Clifford-algebra calculation is proved once abstractly and then reused in the Euclidean, polynomial, CK spatial and smooth realizations.

## Build

The project uses Lean `v4.35.0` and pins mathlib to a compatible revision in `lakefile.lean` and `lake-manifest.json`.

```bash
lake build
```

The repository maintains a zero-`sorry`, warning-free build on `main`, and this is enforced rather than merely intended. The library is built with `warningAsError`, so any Lean warning fails the build, and continuous integration additionally rejects any occurrence of `sorry` or `admit` in the sources, and checks that every theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`; mathlib's environment linter runs on every module when the workflow is started by hand.

The headline theorems are also stated on their own, with `sorry`, in `Comparator/Challenge.lean`, which imports only the modules that define what the statements mention. `lake comparator` (configured by `comparator.json`) checks, in continuous integration, that `Comparator/Solution.lean` proves exactly those statements, with no axiom beyond the three above, and that the kernel accepts the proofs; so the statements can be trusted by reading that one file and the definitions it uses. The same check covers each file of `CliffordAnalysis/Literature/`, which states one source's numbered results as the source states them: `Literature/Brackx1976KMonogenic.lean` gives [Bra76a]'s Theorems 2.1, 2.2, 4.1, 5.1, Corollary 2.2 and §3 (ii)–(iii) for `f : ℝ⁴ → ℍ`, restated in `Comparator/Challenge/Brackx1976KMonogenic.lean`. To run it locally on Linux:

```bash
lake comparator
```

`formalization.yaml` describes the project in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4 format.

Note that because the mathlib revision is pinned exactly, a deliberate mathlib bump that introduces new deprecations will fail the build until those are addressed.

## Citing

Cite the library by its Zenodo concept DOI, [10.5281/zenodo.22814355](https://doi.org/10.5281/zenodo.22814355), which always resolves to the latest version; the Zenodo record lists every version with its own version DOI, for a citation that must name one tree. `CITATION.cff` carries the concept DOI and this archive's version number, in machine-readable form.

## License

Released under the Apache 2.0 license. See `LICENSE`.

## Mathematical conventions

The Euclidean model uses the negative quadratic form

```math
Q(x)=-\sum_i x_i^2,
```

so the standard Clifford generators satisfy

```math
e_i^2=-1,
\qquad
e_i e_j+e_j e_i=0\quad(i\neq j).
```

The Dirac operator is taken with left Clifford multiplication,

```math
D=\sum_i e_i\partial_i,
```

and the polynomial position operator is

```math
X=\sum_i e_i x_i.
```

The Euler operator is

```math
E=\sum_i x_i\partial_i.
```

For operators, the commutator convention is

```math
[A,B]=AB-BA.
```

With these conventions, the polynomial API exposes

```math
D^2=-\Delta,
\qquad
X^2=-|x|^2,
\qquad
DX+XD=-2E-n,
```

and

```math
[E,X]=X,
\qquad
[E,D]=-D.
```

Equivalently, on a polynomial `f`,

```math
D(Xf)+X(Df)=-2E(f)-nf.
```

For a homogeneous polynomial of degree `k`, this becomes

```math
D(Xf)+X(Df)=-(2k+n)f.
```

These sign, commutator-order, and left/right-action conventions are kept explicit because several classical Clifford-analysis identities depend on them.

## Polynomial model

A Clifford-valued polynomial in `n` commuting real variables is represented as

```text
CliffordAlgebra (euclideanQuadraticForm n) ⊗[ℝ] MvPolynomial (Fin n) ℝ
```

The polynomial variables therefore remain ordinary commuting scalar variables, while Clifford coefficients live in the first tensor factor. Coordinate differentiation is induced from `MvPolynomial.pderiv` on the second factor.

For each degree `k`, the scalar homogeneous submodule from mathlib is tensored with the Euclidean Clifford algebra and mapped into the full Clifford-polynomial space. This gives the graded pieces used for Dirac degree-lowering, harmonicity, monogenicity, Fischer decomposition, monogenic projection, and fixed-degree CK bases.

## Main results

The results are grouped in five areas, each after the ones it builds on; each area opens with the
list of its modules. Every declaration's docstring carries its statement's source and, where it
differs from the source, the route taken.

### Polynomials and the Fischer decompositions

<details>
<summary>Modules</summary>

- `CliffordAnalysis/Algebra/Frame.lean` — Clifford frames
- `ClassicalAnalysis/Algebra/InternalDirectSum.lean` — Internal direct sums inside a submodule
- `ClassicalAnalysis/Algebra/WeylSystem.lean` — coordinate multiplications and derivatives under the Weyl relations in any algebra, with the Euler operator, the Laplacian and `|x|²`, the base that the form calculus and the Dirac–Weyl systems extend
- `ClassicalAnalysis/Auxiliary.lean` — General lemmas, free of Clifford analysis
- `ClassicalAnalysis/FibreHilbertSum.lean` — fibres of L₂(μ × ν; E), the fibrewise lift of finite-dimensional subspaces, and Hilbert sums of L₂(ν; E) lifted to L₂(μ × ν; E)
- `ClassicalAnalysis/FibreCommutation.lean` — fibrewise projections commute with measurable multipliers in the base and with fibrewise operators commuting with the fibre projection
- `ClassicalAnalysis/PrimitiveGrowth.lean` — integrating s^{−a} lowers the exponent by 1/2; primitives of bounded functions continuous at the endpoint
- `CliffordAnalysis/Euclidean/Basis.lean` — Chevalley's theorem dim C(V, Q) = 2^{dim V} over any field with 2 invertible [DSS92, I.3.1]; the canonical real basis of the Euclidean Clifford algebra
- `CliffordAnalysis/Euclidean/Centre.lean` — the centre of Cl_{0,n}: ℝ for even n, ℝ ⊕ ℝe_N for odd n; centre of Cl⁺_{0,n}: ℝ ⊕ ℝe_N for even n, ℝ for odd n; Cl⁺_{0,n+1} ≅ Cl_{0,n}, both parts of dimension 2^n
- `CliffordAnalysis/Euclidean/Dirac.lean` — The Euclidean Dirac operator
- `CliffordAnalysis/Euclidean/DiracSquare.lean` — Euclidean API for D² = −Δ
- `CliffordAnalysis/Euclidean/Frame.lean` — The standard Euclidean Clifford frame
- `CliffordAnalysis/Euclidean/SpinorForms/SpinorForms.lean` — spinor-valued forms at a point: dx ∧ w and the contraction ∂_x ⌟ w, and Lemma 1.7, ∂_x⌟(dx ∧ w) − dx ∧ (∂_x⌟w) = −(m − 2k)w [DSS92, IV.1, Lemma 1.7]
- `CliffordAnalysis/Euclidean/SpinorForms/SpinorFormsLefschetz.lean` — the iterated commutator, Lemma 1.8, and Lemmas 1.1, 1.3: (dx)^{m−2j} ∧ w = 0 forces w = 0 for 2j ≤ m [DSS92, IV.1, Lemmas 1.1, 1.3, 1.8]
- `CliffordAnalysis/Euclidean/SpinorForms/SpinorFormsPrimitive.lean` — primitive forms: ∂_x⌟w = 0 ⟺ (dx)^{m−2j+1} ∧ w = 0, and every j-form is uniquely p + dx ∧ t with p primitive [DSS92, IV.1, Theorems 1.4, 1.6]
- `CliffordAnalysis/Euclidean/SpinorForms/SpinorFormsDecomposition.lean` — Theorem 1.4 for k ≤ m/2: every k-form is uniquely ∑ (dx)^{k−j}p_j with p_j primitive, and the description of ℰ^{k,j} in Theorem 1.6 [DSS92, IV.1, Theorems 1.4, 1.6]
- `CliffordAnalysis/Euclidean/SpinorForms/SpinorFormsDuality.lean` — a Hodge-type duality ⋆ exchanging dx ∧ and ∂_x ⌟, so (dx)^{m−2k} maps k-forms onto (m − k)-forms, Theorem 1.4 for (m − k)-forms, and ℰ^{m−k,k} = ker (∂_x⌟)^{m−2k+1} [DSS92, IV.1, Theorems 1.4, 1.6]
- `CliffordAnalysis/Euclidean/SpinorForms/SpinorFormsDifferential.lean` — d and ∂_x on spinor-valued forms (Definition 2.2): d² = 0, Lemma 2.3 ∂_x = d∂_x⌟ + ∂_x⌟d, Lemma 2.4, 2dw = −∂_x(dx ∧ w) − dx ∧ ∂_x w [DSS92, IV.2]
- `CliffordAnalysis/Euclidean/SpinorForms/SpinorFormsPieces.lean` — the pieces ℰ^{k,j} and projections π^{k,j}, d^{(j)}, ∂_x^{(j)} (Definition 2.1), Theorem 2.5 and Theorem 2.7 [DSS92, IV.1–IV.2]
- `CliffordAnalysis/Euclidean/SpinorForms/SpinorFormsMonogenic.lean` — ℰ^k = ℰ^{k′} ⊕ ℰ^{k″}, d′, d″, monogenic forms M^k (Definition 3.4); d M^k ⊆ M^{k+1}; M^0 the monogenic functions; M^{m−1} [DSS92, IV.3, IV.4]
- `CliffordAnalysis/Euclidean/SpinorForms/SpinorFormsSurjective.lean` — for ∂_x onto the coefficients: Lemma 4.3 (d^{(j)} : ℰ^{k,j} → ℰ^{k+1,j} onto), Theorem 4.2 (d″ onto), Lemma 4.1 and Theorem 4.4, the monogenic complex with the homology of the de Rham complex [DSS92, IV.4]
- `CliffordAnalysis/Euclidean/SpinorForms/SpinorFormsMiddle.lean` — the middle degree of M̃: Theorems 4.2 and 4.4 for both splittings [DSS92, IV.4]
- `CliffordAnalysis/Euclidean/SpinorForms/SpinorFormsDimension.lean` — Lemma 3.2: dim ℰ^k = C(m, k) dim S, dim ℰ^{k,j} = dim ℰ^{j,j} = (C(m, j) − C(m, j − 1)) dim S, dim ℰ^{k′} = C(m − 1, k) dim S for 2k < m [DSS92, IV.3]
- `CliffordAnalysis/Euclidean/SpinorForms/SpinorFormsDimensionSplit.lean` — dim ℰ^{k′} = C(m − 1, k) dim S and dim ℰ^{k″} = C(m − 1, k − 1) dim S in every degree, both splittings [DSS92, IV.3]
- `CliffordAnalysis/Euclidean/SpinorForms/SpinorFormsComponents.lean` — Lemma 2.6: d^{(i)}(∂_x ⌟ w), ∂_x ⌟ d^{(i)} w and the components ∂_x^{(i)} w on w = (dx)^{k−j} ∧ w′ [DSS92, IV.2]
- `CliffordAnalysis/Euclidean/SpinorForms/SpinorFormsCauchy.lean` — the Cauchy theorem for monogenic forms: ℰ^{k,i} ∧ ℰ^{m−k,j} = 0 for i ≠ j (Lemma 5.2), ℰ^{k′} ∧ ℰ^{(m−k)′} = 0 (Lemma 5.3), d(w ∧ v) = 0 for w ∈ M^k_r, v ∈ M^{m−k−1}_l (Theorem 5.1), through a balanced pairing with the Leibniz rule [DSS92, IV.5]
- `CliffordAnalysis/Euclidean/Grade.lean` — p-vectors: Cl_{0,n} = ⨁ C^p, C⁺ = ⨁_{p even} C^p, dim C^p = (n choose p), C¹ = vectors; C^p C^q ⊆ ⨁_k C^{p+q−2k}; vw = wv iff collinear
- `CliffordAnalysis/Euclidean/Ideals.lean` — Cl_{0,n} simple for n ≢ 3 mod 4, Cl⁺_{0,n} for n ≢ 0 mod 4; the ideals of Cl_{0,n} (n ≡ 3 mod 4) and Cl⁺_{0,n} (n ≡ 0 mod 4); Cl_{0,n} ≅ Cl⁺_{0,n} × Cl⁺_{0,n} (n ≡ 3 mod 4)
- `CliffordAnalysis/Euclidean/NonUniversal.lean` — universal and non-universal Clifford algebras: dim A = 2ⁿ or 2ⁿ⁻¹; ℍ as a non-universal one for ℝ^{0,3} [DSS92, I.1.3–I.1.4]
- `CliffordAnalysis/Euclidean/MonomialProduct.lean` — e_S e_T = ±e_{S △ T}
- `CliffordAnalysis/Euclidean/Quaternion.lean` — Cl_{0,2} ≅ ℍ, e₁ ↦ i, e₂ ↦ j; Cl⁺_{0,2} ≅ ℂ, Cl⁺_{0,3} ≅ ℍ, Cl_{0,3} ≅ ℍ × ℍ ≅ Cl⁺_{0,4}
- `CliffordAnalysis/Euclidean/QuaternionCorner.lean` — ℍ as the corner w Cl_{0,3}, w = (1 − e_N)/2: the algebra map ρ : Cl_{0,3} → ℍ, eᵢ ↦ i, j, k, and σ(q) = w(q₀ + q₁e₁ + q₂e₂ + q₃e₃) with x σ(q) = σ(ρ(x) q), σ(q) x = σ(q ρ(x)), ρ ∘ σ = id
- `CliffordAnalysis/Euclidean/QuaternionMatrix.lean` — Cl_{0,4} ≅ ℍ(2), conjugation the conjugate transpose
- `CliffordAnalysis/Euclidean/QuaternionTensor.lean` — ℍ ⊗ ℍ ≅ ℝ(4), ℂ ⊗ ℍ ≅ ℂ(2), ℂ ⊗ ℂ ≅ ℂ ⊕ ℂ, ℝ(n) ⊗ K ≅ K(n) [DSS92, I.2.3]
- `CliffordAnalysis/Euclidean/DimensionalReduction.lean` — Cl_{0,4+n} ≅ Cl_{0,4} ⊗ Cl_{0,n}; Cl_{0,8+n} ≅ Cl_{0,8} ⊗ Cl_{0,n}
- `CliffordAnalysis/Euclidean/RealMatrix.lean` — Cl_{0,6} ≅ ℝ(8), Cl_{0,8} ≅ ℝ(16), Cl_{0,8+n} ≅ Cl_{0,n} ⊗ ℝ(16)
- `CliffordAnalysis/Euclidean/MatrixTable.lean` — Cl_{0,5} ≅ ℂ(4), Cl_{0,7} ≅ ℝ(8) × ℝ(8), and the even subalgebras
- `CliffordAnalysis/Euclidean/ComplexClifford.lean` — ℂ ⊗ Cl_{0,2m} ≅ ℂ(2^m), ℂ ⊗ Cl_{0,2m+1} ≅ ℂ(2^m) × ℂ(2^m)
- `CliffordAnalysis/Euclidean/ComplexSignature.lean` — ℂ ⊗ ℝ_{p,q} ≅ ℂ ⊗ Cl_{0,p+q}, so ℂ_{p,q} ≅ ℂ_{p',q'} for p + q = p' + q' and ℂ_{p,q} ≅ ℂ(2^m) or ℂ(2^m)² in every signature; the chirality operator θ = i^ν e_N, θ² = 1; Z(ℂ_{p,q}) = ℂ or ℂ ⊕ ℂ e_N, the idempotents (1 ± θ)/2, the bar-map an antilinear anti-involution [DSS92, I.3.2–I.3.4]
- `CliffordAnalysis/Euclidean/WeylSpinor.lean` — Dirac spinors irreducible; Weyl spinors S^±, dim 2^{m−1}, irreducible under the even part
- `CliffordAnalysis/Euclidean/OddSpinor.lean` — the spinor representations of Pin(2m+1) and Spin(2m+1), unitary
- `ClassicalAnalysis/Algebra/MatrixSkolemNoether.lean` — Skolem–Noether for complex matrix algebras
- `CliffordAnalysis/Euclidean/OddSpinorEquivalence.lean` — S⁺ ≅ S_{2m} ≅ S⁻ as Spin(2m+1)-modules; automorphisms of ℂ(N) inner
- `CliffordAnalysis/Euclidean/ComplexStructure.lean` — J ↦ W_J = {v − iJv}, complex structures onto maximal isotropic subspaces
- `CliffordAnalysis/Euclidean/FockSpace.lean` — ℂ ⊗ Cl_{0,2m} ≅ End(Λ ℂ^m); Weyl spinors as even and odd forms; the vacuum is pure
- `CliffordAnalysis/Euclidean/FockHermitian.lean` — a†ⱼ and aⱼ adjoint, Pin(2m) unitary on the Fock space; the vacuum projector; Fock ≅ Dirac spinors
- `CliffordAnalysis/Euclidean/PureSpinor.lean` — Pin(2m) maps pure spinors to pure spinors; the orbit of the vacuum is pure, determined by annihilators
- `CliffordAnalysis/Euclidean/Periodicity.lean` — Cl_{0,8k+r} ≅ Cl_{0,r}(16ᵏ): every Cl_{0,n} a matrix algebra over Cl_{0,n mod 8}
- `CliffordAnalysis/Algebra/CliffordTensorReduction.lean` — the dimensional reduction theorem over any field: C(Q₁ ⊕ cQ₂) ≅ C(Q₁) ⊗ C(Q₂) for an even e ∈ C(Q₁) anticommuting with the vectors, e² = c ≠ 0 [DSS92, I.2.1.1]
- `CliffordAnalysis/Algebra/CliffordOrthogonalProduct.lean` — products of pairwise orthogonal vectors: e² = (−1)^{k(k−1)/2} ∏ Q(vᵢ), anticommuting with the span for even k [DSS92, I.1.8, (1.10)]
- `CliffordAnalysis/Algebra/CliffordLipschitz.lean` — the Lipschitz group as products of non-null vectors, N(s) a scalar, the twisted action by isometries, vectors acting by reflections [DSS92, I.1.10]
- `CliffordAnalysis/Algebra/CliffordPinSigned.lean` — Pin with N(s) = ±1 over ℝ, containing mathlib's pinGroup [DSS92, I.1.10.2]
- `ClassicalAnalysis/Algebra/QuadraticReflection.lean` — reflections s_v, Witt's step, every isometry a product of at most 2n reflections [DSS92, I.1.10.1]
- `CliffordAnalysis/Algebra/CliffordCartanDieudonne.lean` — the twisted action onto the isometries; det s_v = −1 [DSS92, I.1.10.1]
- `CliffordAnalysis/Algebra/CliffordSpinSigned.lean` — Spin, even iff det ρ = 1, Pin onto O and Spin onto SO [DSS92, I.1.10.2]
- `CliffordAnalysis/Algebra/CartanDieudonneSharp.lean` — Cartan–Dieudonné with the sharp bound n for nondegenerate real forms [DSS92, I.1.10.1]
- `CliffordAnalysis/Algebra/CliffordSpinSwap.lean` — Spin as even products of non-null vectors; Spin(Q₁) ≃* Spin(Q₂) for an isometry, Spin(Q) ≃* Spin(−Q) [DSS92, I.1.10.2]
- `CliffordAnalysis/Euclidean/SignatureClifford.lean` — ℝ_{p,q} for every signature: e_N² = (−1)^{n(n−1)/2+q}, Corollaries 2.1.2–2.1.3, ℝ_{8,0} ≅ ℝ_{0,8} ≅ ℝ(16), the periodicity ℝ_{p,q+8} ≅ ℝ_{p+8,q} ≅ ℝ_{p,q}(16) [DSS92, I.2.1–I.2.4]
- `CliffordAnalysis/Euclidean/SignatureMatrix.lean` — dim ℝ_{p,q} = 2^{p+q}; ℝ_{1,0} ≅ ℝ ⊕ ℝ, ℝ_{2,0} ≅ ℝ_{1,1} ≅ ℝ(2), ℝ_{3,1} ≅ ℝ(4), ℝ_{p+1,q+1} ≅ ℝ_{p,q}(2) [DSS92, I.2.2, I.1.6.2]
- `CliffordAnalysis/Euclidean/SignatureTable.lean` — the table along q − p: ℝ_{p,p+k} ≅ ℝ_{0,k}(2^p), ℝ_{p+k,p} ≅ ℝ_{k,0}(2^p); ℝ_{3,0} ≅ ℂ(2) [DSS92, I.2.4]
- `CliffordAnalysis/Euclidean/SignatureEven.lean` — ℝ_{p,q} ≅ ℝ⁺_{p,q+1} and ℝ_{q,p} ≅ ℝ⁺_{p+1,q} [DSS92, I.1.7.2]
- `CliffordAnalysis/Euclidean/SignatureCentre.lean` — the monomials e_S a basis of ℝ_{p,q}; the centre ℝ for p + q even, ℝ ⊕ ℝe_N for p + q odd [DSS92, I.1.3, I.1.8.1]
- `CliffordAnalysis/Euclidean/SignatureSimple.lean` — ℝ_{p,q} simple for p + q even, ℝ⁺_{p,q} for p + q odd [DSS92, I.1.9.1 (1), I.1.9.2 (1)]
- `CliffordAnalysis/Euclidean/SignatureSimpleOdd.lean` — for p + q odd, ℝ_{p,q} simple iff p − q ≡ 3 (mod 4) [DSS92, I.1.9.2 (2)]
- `CliffordAnalysis/Euclidean/SignatureSplit.lean` — for p − q ≡ 1 (mod 4), ℝ_{p,q} ≅ ℝ⁺_{p,q} × ℝ⁺_{p,q} through (1 ± e_N)/2; the top monomial is e_N [DSS92, I.1.9.2 (2)]
- `CliffordAnalysis/Euclidean/SignatureLipschitz.lean` — the kernel of the twisted action on ℝ_{p,q} is ℝ*: âv = va for all vectors v forces a ∈ ℝ [DSS92, I.1.10.1]
- `CliffordAnalysis/Euclidean/SignatureSpin.lean` — Pin(p,q) onto O(p,q) with kernel {±1}, Spin(p,q) onto SO(p,q) [DSS92, I.1.10.1–I.1.10.2]
- `CliffordAnalysis/Euclidean/SignatureCartanDieudonne.lean` — Cartan–Dieudonné for ℝ^{p,q} with bound p + q; every s ∈ Pin(p,q) is ±u₁⋯u_k, Q(uᵢ) = ±1 [DSS92, I.1.10]
- `CliffordAnalysis/Euclidean/SignatureSpinSwap.lean` — Spin(p,q) ≅ Spin(q,p) [DSS92, I.1.10.2]
- `CliffordAnalysis/Algebra/RealQuaternionicStructure.lean` — real structures split V = Re V ⊕ i Re V, dim_ℝ Re V = dim_ℂ V, V ≅ ℂ ⊗_ℝ Re V; a quaternionic structure makes V an ℍ-space of even complex dimension; Schur's lemma [DSS92, I.4.1–I.4.2]
- `CliffordAnalysis/Euclidean/MajoranaSpinor.lean` — Majorana spinors exactly for 2m ≡ 0, 6 (mod 8), quaternionic structures for 2m ≡ 2, 4
- `CliffordAnalysis/Euclidean/BivectorLie.lean` — the bivectors C² as the Lie algebra so(n), B ↦ [B, ·]
- `CliffordAnalysis/Euclidean/InnerOuter.lean` — u · a = ½(ua − âu) ∈ C^{r−1}, u ∧ a = ½(ua + âu) ∈ C^{r+1}
- `CliffordAnalysis/Euclidean/OuterProduct.lean` — the outer product x ∧ y, associative and graded commutative; v₁ ∧ ⋯ ∧ v_k = 0 iff dependent [BDS82, 1.5]
- `CliffordAnalysis/Euclidean/SignatureTransfer.lean` — the multiplication table of `ℝ_{p,q}` by a generator, and the linear isomorphism `ψ : Cl_{0,n} → ℝ_{n,0}`, `e_A ↦ (−1)^{C(|A|,2)}e_A`, with the twisted rules `ψ(eⱼa) = eⱼψ(â)`, `ψ(aeⱼ) = ψ(â)eⱼ` through which the library's theorems are read in the geometric algebra [BDKD06c, §2]
- `CliffordAnalysis/Euclidean/SpaceGeometricAlgebra.lean` — the geometric algebra `ℝ_{3,0}` with `x̲ = x + ze₃`, `ℝ_{2,0} ⊂ ℝ_{3,0}`, and the injective algebra map `κ : Cl_{0,2} → ℝ⁺_{3,0}`, `𝐠ⱼ ↦ e₃eⱼ`, with `κ(x₀ − x) = x̲e₃` and `e₃κ(a) = κ(â)e₃` [BDKD06c, §§2.2, 4]
- `CliffordAnalysis/Euclidean/VectorAlgebraThree.lean` — vector algebra in Cl_{0,3}: x ∧ y = −(x × y)e₁₂₃, triple products, projections
- `CliffordAnalysis/Euclidean/FrameDirac.lean` — The algebraic Dirac operator
- `CliffordAnalysis/Euclidean/FrameDiracSquare.lean` — abstract D² = −Δ
- `CliffordAnalysis/Euclidean/FrameMonogenic.lean` — abstract: monogenic implies harmonic
- `CliffordAnalysis/Polynomial/Almansi.lean` — ker D^m = ⨁_{j<m} x^j ker D; P_k = H(k) ⊕ xH(k − 1) ⊕ ⋯ ⊕ xᵏH(0) [MR02, (8)]
- `CliffordAnalysis/Polynomial/Angular.lean` — angular operator Γ = −XD − E
- `CliffordAnalysis/Polynomial/AngularSpectrum.lean` — Γ eigenvalues; joint eigenvectors are Fischer pieces
- `CliffordAnalysis/Polynomial/Polyaxial.lean` — polyaxially monogenic polynomials: block operators, (2.1), (2.8), eigenvalues of Γ_j and C(L_j) on x^σP [DSS92, II.2]
- `CliffordAnalysis/Polynomial/PolyaxialLaurent.lean` — the polyaxial Laurent equations: ∂ₓ ∑ G_σ(r²) x^σ P = ∑ B_τ(r²) x^τ P with the coefficients of (2.9), the biaxial systems [DSS92, II.2.3.4, II.2.4]
- `CliffordAnalysis/Polynomial/PolyaxialFischer.lean` — the block Fischer decomposition: Clifford polynomials = ⊕ r^{2i} x^σ M⁺_(k), orthogonal for the Fischer form [DSS92, II.2.2, Theorem 2.2.1]
- `CliffordAnalysis/Polynomial/GeneralizedCK.lean` — the generalized CK extension for polynomials, axis of any dimension: for ∂_{x_S} g = 0, E_S g = k g, ∑_l c_l x_S^l ∂_{x_T}^l g is monogenic, and every monogenic ∑_l x_S^l F_l with F_l S-monogenic of S-degree k is the extension of F₀ [DSS92, II.5.1]
- `CliffordAnalysis/Polynomial/Basic.lean` — Clifford-valued Euclidean polynomials
- `CliffordAnalysis/Polynomial/CliffordFunctionals.lean` — Cl_{0,n}-linear functionals ↔ real ones, T ↦ τ(e_A T(·)); Hahn–Banach
- `CliffordAnalysis/Polynomial/CliffordRightFunctionals.lean` — a right Cl_{0,n}-linear functional T vanishes iff τ(T(·)) does [DB78, Proposition 1.1]
- `CliffordAnalysis/Polynomial/CliffordModuleDuals.lean` — proper systems of seminorms on Cl_{0,n}-modules, bounded operators, X*, the weak and strong dual seminorms [BDS82, 2.3–2.7]
- `CliffordAnalysis/Polynomial/QuadraticSpaceRealDual.lean` — the quadratic spaces V_{n,s} with vw + wv = 2(v|w), the real dual X′ of bounded real functionals, and T ∈ X* iff τ_{e_A}T ∈ X′ [BDS82, 1.2, 2.6, 2.9]
- `CliffordAnalysis/Polynomial/CliffordHilbertModule.lean` — Hilbert Cl_{0,n}-modules: the Riesz representation theorem, orthogonal projections, Bessel's inequality
- `CliffordAnalysis/Polynomial/CliffordL2Module.lean` — L²(μ; Cl_{0,n}) is a Hilbert Cl_{0,n}-module under (f, g) = ∫ f ḡ dμ, with the Riesz representation theorem and Cauchy–Schwarz there [BDS82, 7.14]
- `CliffordAnalysis/Polynomial/CliffordReproducingKernel.lean` — a Hilbert Cl_{0,n}-module of functions has a reproducing kernel iff every evaluation is bounded, and the kernel is unique [DB78, Theorem 1.3, Proposition 1.6]
- `CliffordAnalysis/Polynomial/CliffordProjectionOperator.lean` — orthogonals of subsets, total sets, projection operators and Bessel's inequality in Hilbert Cl_{0,n}-modules [BDS82, 7.7–7.13]
- `CliffordAnalysis/Polynomial/CliffordHStar.lean` — Cl_{0,n} as an H*-algebra: (ab, c)₀ = (b, āc)₀, the trace, θ(ā) = θ(a)ᵀ
- `CliffordAnalysis/Polynomial/CliffordMeasures.lean` — C⁰(K; A) norms, Clifford-valued measures with left and right integrals, the compact exhaustion K_s [BDS82, 3.1–3.4]
- `CliffordAnalysis/Polynomial/CliffordRieszRepresentation.lean` — the Riesz representation: bounded real functionals on C(X, ℝ) by signed measures, bounded left A-linear functionals on C⁰(K; A) by A-valued measures [BDS82, 3.3–3.4]
- `CliffordAnalysis/Polynomial/DegreeOneBasis.lean` — Explicit degree-one bases of Clifford-valued polynomials
- `CliffordAnalysis/Polynomial/Derivative.lean` — Coordinate derivatives of Clifford-valued polynomials
- `CliffordAnalysis/Polynomial/Dirac.lean` — polynomial Dirac operator, D² = −Δ
- `CliffordAnalysis/Polynomial/DiracIterate.lean` — Iterated polynomial Dirac differentiation
- `CliffordAnalysis/Polynomial/Fischer.lean` — The Fischer decomposition equivalence
- `CliffordAnalysis/Polynomial/FischerClassical.lean` — classical Fischer reconstruction and existence
- `CliffordAnalysis/Polynomial/FischerClassicalUnique.lean` — uniqueness of Fischer monogenic coefficients
- `CliffordAnalysis/Polynomial/FischerDirectSum.lean` — P_d = ⨁_s X^s M_{d−s} as submodules
- `CliffordAnalysis/Polynomial/FischerFull.lean` — The full homogeneous Clifford Fischer decomposition
- `CliffordAnalysis/Polynomial/FischerHarmonic.lean` — The iterated harmonic Fischer decomposition
- `CliffordAnalysis/Polynomial/FischerHarmonicUnique.lean` — Uniqueness of the iterated harmonic Fischer decomposition
- `CliffordAnalysis/Polynomial/FischerInner.lean` — Clifford-valued Fischer form; ⟨xf,g⟩ = −⟨f,Dg⟩
- `CliffordAnalysis/Polynomial/FischerMonogenic.lean` — H_{k+1} = M_{k+1} ⊕ X M_k
- `CliffordAnalysis/Polynomial/FischerPositionPower.lean` — Position-power form of the homogeneous Fischer decomposition
- `CliffordAnalysis/Polynomial/FischerRadialDirectSum.lean` — Clifford harmonic grading as `DirectSum.IsInternal`
- `CliffordAnalysis/Polynomial/FischerRadialOrthogonal.lean` — radial-harmonic Clifford pieces pairwise orthogonal
- `CliffordAnalysis/Polynomial/FischerScalarPart.lean` — [⟨f,f⟩]₀ = ∑_S ⟨f_S,f_S⟩, positive definite
- `CliffordAnalysis/Polynomial/MonogenicProjectionExpansion.lean` — the Fischer components `f = ∑ xˢ M_{k−s}` of a homogeneous polynomial and the monogenic projection as a polynomial in `x` and `∂` [BDeSES08, p. 1]: `π_M(f) = ∑ⱼ c_{j,k} xʲ∂ʲf` with `c_{2s,k} = (−1)ˢ/(2ˢ s! N(N − 2)⋯(N − 2s + 2))`, `c_{2s+1,k} = (−1)ˢ/(2ˢ s! N(N − 2)⋯(N − 2s))`, `N = m + 2k − 2`; the other Fischer components through `∂ʲ`; Theorems 1 and 1A: the projections onto the pieces `xʲM_{k−j}` as Lagrange polynomials of degree `2k` in the Casimir operator and of degree `k` in `Γ`, whose eigenvalues there are `−(k − j)` for `j` even and `k − j + m − 1` for `j` odd
- `CliffordAnalysis/Polynomial/ComplexCliffordInner.lean` — the inner product of ℂ_n: (x, y) = [x̄ y]₀ = ∑_S conj(x_S) y_S, |x|² = ∑_S |x_S|² [DSS92, I.3.3.2]
- `CliffordAnalysis/Polynomial/HarmonicDimension.lean` — dim H_k = 2ⁿ × scalar count; nonzero spaces
- `CliffordAnalysis/Polynomial/HarmonicDirectness.lean` — Directness of the harmonic/radial splitting
- `CliffordAnalysis/Polynomial/HarmonicProjection.lean` — The homogeneous harmonic projection
- `CliffordAnalysis/Polynomial/HarmonicScalarPart.lean` — harmonic as scalar part of a monogenic
- `CliffordAnalysis/Polynomial/HarmonicSplitting.lean` — Harmonic/radial splitting of a homogeneous piece
- `CliffordAnalysis/Polynomial/Homogeneous.lean` — Homogeneous Clifford-valued polynomials
- `CliffordAnalysis/Polynomial/HomogeneousBasis.lean` — Explicit fixed-degree bases of homogeneous Clifford-valued polynomials
- `CliffordAnalysis/Polynomial/HomogeneousComponent.lean` — homogeneous components of polynomials
- `CliffordAnalysis/Polynomial/HomogeneousDimension.lean` — Dimension of homogeneous Clifford-valued polynomials
- `CliffordAnalysis/Polynomial/HomogeneousDirac.lean` — Dirac operator on homogeneous Clifford polynomials
- `CliffordAnalysis/Polynomial/Laplacian.lean` — The polynomial Laplacian and the radial commutation identity
- `CliffordAnalysis/Polynomial/LinearSubstitution.lean` — linear change of variables, reflections
- `CliffordAnalysis/Polynomial/DiracSymbol.lean` — the symbol of D: (det θ(ξ))² = |ξ|^{2·2ⁿ}, ellipticity
- `CliffordAnalysis/Polynomial/Monogenic.lean` — polynomial monogenics are harmonic
- `CliffordAnalysis/Polynomial/MonogenicCriterion.lean` — Df = 0 iff Δf = 0 and Δ(Xf) = 0
- `CliffordAnalysis/Polynomial/MonogenicDimension.lean` — Dimension of the homogeneous monogenic polynomials
- `CliffordAnalysis/Polynomial/BasisConstruction.lean` — dim M(m₁ + m₂, s) = ∑_{k+ℓ≤s} dim M(m₁, k) dim M(m₂, ℓ); M⁺(2; ℓ) = z₁^ℓ Cl_{0,2} [DSS92, II.4]
- `CliffordAnalysis/Polynomial/SeparatelyMonogenic.lean` — separately monogenic pieces M⁺_{(k,ℓ)} ⊆ M⁺(m; k+ℓ), the factors S_{s,k,ℓ} of Lemma 4.4 for codegree ≤ 3, and z₁^ℓ = (r e^{−e₁e₂θ})^ℓ (e₁e₂)^ℓ [DSS92, II.4]
- `CliffordAnalysis/Polynomial/SeparatelyMonogenicJacobi.lean` — Lemma 4.4 for every codegree: Jacobi polynomials, the factors S_{s,k,ℓ} f ∈ M⁺(m; s) for all s ≥ k + ℓ, the odd ones with the parameter pairs interchanged [DSS92, II.4]
- `CliffordAnalysis/Polynomial/MonomialBasis.lean` — Explicit monomial bases of Clifford-valued polynomials
- `CliffordAnalysis/Polynomial/OperatorRelations.lean` — X² = −|x|², [E,X] = X, [E,D] = −D
- `CliffordAnalysis/Polynomial/PolymonogenicFischer.lean` — P_d = ⨁_j x^{lj} (ker D^l)_{d−lj}; the polyharmonic case
- `CliffordAnalysis/Polynomial/PseudoMonogenicFischer.lean` — pseudo-monogenic decompositions: f = ∑ xʲp_j with D̃p_j = 0 and f = ∑ x^{lt}v_t with D̃ˡv_t = 0, uniquely; the inversions g = r̃²g', Δ̃g = f and g = xg', D̃g = f, of degrees m + 2 and m + 1 for f of degree m [BCRS89, §4–§5]
- `CliffordAnalysis/Polynomial/Position.lean` — The polynomial position-vector operator
- `CliffordAnalysis/Polynomial/PositionDirac.lean` — DX + XD = −2E − n
- `CliffordAnalysis/Polynomial/PositionPowerDirac.lean` — D(x^{s+1}N) with explicit constants
- `CliffordAnalysis/Polynomial/Projection.lean` — degree-wise monogenic projection
- `CliffordAnalysis/Polynomial/ProjectionFischer.lean` — Fischer compatibility of the homogeneous monogenic projection
- `CliffordAnalysis/Polynomial/ProjectionFormula.lean` — Operator formulas for the homogeneous monogenic projection
- `CliffordAnalysis/Polynomial/ProjectionStructure.lean` — Image and kernel structure of the homogeneous monogenic projection
- `CliffordAnalysis/Polynomial/RadiusPower.lean` — Iterated radial multiplication and iterated Laplacians
- `CliffordAnalysis/Polynomial/RadiusSquared.lean` — |x|² := −X², equals ∑ x_i² multiplication
- `CliffordAnalysis/Polynomial/RightDirac.lean` — right Dirac operator, left/right duality by reversion
- `CliffordAnalysis/Polynomial/RightFischerDirectSum.lean` — right Fischer decomposition P_d = ⨁ M^r x^s
- `CliffordAnalysis/Polynomial/RightModule.lean` — right Clifford-module structure on polynomial spaces
- `CliffordAnalysis/Polynomial/SpinAction.lean` — Spin action commuting with D and X
- `CliffordAnalysis/Polynomial/TwoSided.lean` — two-sided monogenic polynomials
- `CliffordAnalysis/Scalar/Almansi.lean` — Almansi for Δ^m on real polynomials
- `CliffordAnalysis/Scalar/Fischer.lean` — scalar harmonic Fischer decomposition
- `CliffordAnalysis/Scalar/FischerDirectSum.lean` — scalar radial-harmonic direct sum
- `CliffordAnalysis/Scalar/FischerInner.lean` — scalar Fischer inner product, adjointness
- `CliffordAnalysis/Scalar/FischerOperator.lean` — p(∂) and ⟨p,q⟩ = (p(∂)q)(0)
- `CliffordAnalysis/Scalar/FischerOrthogonal.lean` — distinct radial-harmonic pieces orthogonal
- `CliffordAnalysis/Scalar/FischerTheorem.lean` — Fischer's Spaltungssatz, one and several forms; p(∂) onto ℝ[x] for p ≠ 0; the normalized representation
- `CliffordAnalysis/Scalar/IsobaricFischer.lean` — Fischer's Spaltungssatz for an isobaric form, positive real weights; f(∂) isobaric iff f is; for isobaric f₁, …, f_k, R bijective on each weight of the ideal, (46), (47), the Spaltung of functions and of systems, and the two consequences of Satz 16 [Fis18, §5 III, §6 I–II]
- `CliffordAnalysis/Scalar/PseudoHarmonicFischer.lean` — the pseudo-Euclidean harmonic decomposition f_k = ∑ (r̃²)^i h̃_{k−2i}, and D̃² = Δ̃ in R_{p,q} [BCRS89, §4]
- `CliffordAnalysis/Scalar/FischerPolar.lean` — Fischer's Satz 23: transposed polar processes are adjoint
- `CliffordAnalysis/Scalar/FischerKernel.lean` — Fischer's kernels of linear operations: (AF)(p) = ⟨A(p; ·), F⟩, Sätze 26–31, the unit kernel [Fis18, §10]
- `CliffordAnalysis/Scalar/FischerTwoRowRank.lean` — Fischer's rank of a two-row function A(ξ; x) as the least ρ in ∑ Qₖ(ξ)Pₖ(x), equal to the dimension of either Schar, and two-row functions over given Scharen [Fis18, §9]
- `CliffordAnalysis/Scalar/FischerKernelGram.lean` — Fischer's α, β, γ and the necessity of Satz 30, kernels of products, the isobaric form (73), and the unit kernel −(1/Δ)·|m, F(ξ); F(x), 0| [Fis18, §10 III–V]
- `CliffordAnalysis/Scalar/FischerTwoRowDet.lean` — Fischer's rank through determinants: dim span{Q} = max rank Q_β(ξ^(α)); rank A = least ρ with |A(ξ^(α); x^(β))|_{ρ+1} = 0 [Fis18, §9]
- `CliffordAnalysis/Scalar/FischerRelations.lean` — Fischer's relations: A(F) = (N), B(G) = (M), (N) by the relations of the fᵢ, and the unique decompositions (77)–(79) [Fis18, §11 I]
- `CliffordAnalysis/Scalar/FischerIsobaricRelations.lean` — Fischer's constants p(R), p(S) for (78)–(79), the isobaric relations generated by Hilbert's basis theorem, and (80) ⇔ (81) [Fis18, §11]
- `CliffordAnalysis/Scalar/FischerIsobaricPolar.lean` — isobaric polar processes, Satz 25; equal rank of the x- and ξ-Schar; the reciprocal pair A, B with BG = G*(f(x)) [Fis18, §8–§11]
- `CliffordAnalysis/Scalar/FischerPolarUnique.lean` — Fischer's polar processes: unique normal form (Satz 21), Satz 22, (Π₂Π₁)' = Π₁'Π₂', the unit kernel [Fis18, §7 I]
- `CliffordAnalysis/Scalar/FischerPolarProduct.lean` — polar processes through kernels, (59)–(60), Satz 23 Fischer's way, and footnote *: a product of nonzero polar processes is nonzero [Fis18, §7]
- `CliffordAnalysis/Scalar/FischerPolarSystems.lean` — Fischer's systems of reciprocal pairs: Satz 18 and Satz 24, the processes (61)–(64) and the isobaric case of §8 III [Fis18, §3, §7 III, §8 III]
- `CliffordAnalysis/Scalar/FischerBijection.lean` — Fischer's (50): G ↦ f(∂)(f_min G) is a bijection for every f ≠ 0
- `CliffordAnalysis/Scalar/FischerProjection.lean` — Fischer's (48)–(49): the ideal component is a polynomial in R = ∑ fᵢ fᵢ(∂), for forms and for isobaric forms; the constants of §6 I and the solution of (45); the formulas for (46), (47) and the splitting of systems, and M ≡ 0 iff M = p(R) M [Fis18, §6 I–II]
- `CliffordAnalysis/Scalar/HarmonicBasis.lean` — explicit basis of scalar harmonics
- `CliffordAnalysis/Scalar/HarmonicDimension.lean` — dimension of scalar harmonic polynomials, by binomials and by factorials, N(m + 1; k + 1) = (m + 2k + 1)(m + k − 1)!/((m − 1)!(k + 1)!) [Del07, (2.1)], and the Clifford-valued one as 2ⁿ (n + 2k − 2)/(n + k − 2) C(n + k − 2, k) [BDS10, §7]
- `CliffordAnalysis/CK/RightEquivalence.lean` — CK equivalences as right Clifford-module isomorphisms
- `CliffordAnalysis/CK/RightModule.lean` — CK extension right Clifford-linear
- `CliffordAnalysis/Smooth/LinearSubstitution.lean` — smooth reflections and Spin action
- `CliffordAnalysis/Smooth/NormalConjugatedDirac.lean` — the normal-conjugated Dirac operator `∂* = N∂N` for a smooth unit vector field `N`: `∂F = 0` iff `∂*(NF) = 0`, `(∂*)²F = NΔ(NF)`, and the computations for the radial field `x/|x|` [BDeS08, §9]
- `CliffordAnalysis/Smooth/PermutationSubstitution.lean` — permuting the coordinates and relabelling the generators keeps monogenicity: D(α ∘ f ∘ A) = α ∘ (Df) ∘ A [DSS92, II.1.12.2, Proposition 1 (ii)]
- `CliffordAnalysis/Smooth/Position.lean` — smooth monogenicity criterion
- `CliffordAnalysis/Smooth/RightDirac.lean` — right Dirac operator on smooth functions
- `CliffordAnalysis/Smooth/TwoSided.lean` — two-sided monogenicity on smooth functions
- `CliffordAnalysis/Spherical/Harmonics.lean` — spherical harmonics and their dimension
- `CliffordAnalysis/Spherical/LaplaceBeltrami.lean` — Laplace–Beltrami via [E,X], [E,D]
- `CliffordAnalysis/Spherical/Restriction.lean` — restriction to S^{n−1}; spherical monogenics
- `CliffordAnalysis/Spherical/Spin/Rotation.lean` — Spin action carried to the sphere
- `CliffordAnalysis/Examples/Angular.lean` — angular eigenvalues coincide at n = 1
- `CliffordAnalysis/Examples/CliffordFischer.lean` — Worked example: the first Fischer splitting of a degree-one polynomial
- `CliffordAnalysis/Examples/Dimension.lean` — Worked examples: dimension counts at small `n` and `d`
- `CliffordAnalysis/Examples/DiracSquare.lean` — Worked example: a concrete monogenic polynomial is harmonic
- `CliffordAnalysis/Examples/HilbertModule.lean` — Cl_{0,n} is a Hilbert module over itself
- `CliffordAnalysis/Examples/MonomialProduct.lean` — Witnesses for the monomial multiplication table
- `CliffordAnalysis/Examples/NonVanishing.lean` — The Dirac operators are not the zero map
- `CliffordAnalysis/Examples/RightDirac.lean` — left and right Dirac operators differ
- `CliffordAnalysis/Examples/ScalarFischer.lean` — Worked example: the harmonic Fischer decomposition of `x₀²` in two variables
- `CliffordAnalysis/Examples/TwoSided.lean` — two-sided strictly smaller than one-sided

</details>

#### Dirac factorization

`CliffordAnalysis.dirac_sq` proves the abstract identity

```math
D^2=-\Delta
```

from:

1. commutativity of the coordinate operators;
2. `eᵢ² = -1`;
3. `eᵢeⱼ + eⱼeᵢ = 0` for `i ≠ j`.

The same theorem is exposed through the canonical Euclidean API as `CliffordAnalysis.euclideanDirac_sq` and instantiated for Clifford-valued multivariate polynomials as `CliffordAnalysis.polynomialDirac_sq`.

The consequences

```math
Df=0\Longrightarrow \Delta f=0
```

are provided abstractly by `CliffordAnalysis.Monogenic.harmonic` and in the polynomial model by `CliffordAnalysis.PolynomialMonogenic.polynomialHarmonic`.

#### Homogeneous polynomial calculus

On homogeneous Clifford-valued polynomials,

```math
D:\mathcal P_k\to\mathcal P_{k-1},
\qquad
\Delta:\mathcal P_k\to\mathcal P_{k-2},
\qquad
X:\mathcal P_k\to\mathcal P_{k+1},
```

and the Euler operator satisfies Euler's homogeneous identity `Ef = kf` in degree `k`.

The central Dirac–position theorem is `CliffordAnalysis.polynomialDirac_polynomialPosition_anticomm`:

```math
D(Xf)+X(Df)=-2E(f)-nf.
```

Its homogeneous specialization is `CliffordAnalysis.polynomialDirac_polynomialPosition_anticomm_homogeneous`. For homogeneous monogenic `f`, the library obtains

```math
D(Xf)=-(2k+n)f.
```

The operator-algebra API also exposes:

- `CliffordAnalysis.polynomialPosition_sq_eq_neg_radiusSquared` for `X²f = −|x|²f`;
- `CliffordAnalysis.polynomialEuler_polynomialPosition_commutator` for `E(Xf)−X(Ef) = Xf`;
- `CliffordAnalysis.polynomialEuler_dirac_commutator` for `E(Df)−D(Ef) = −Df`.

Radial multiplication is *defined* intrinsically as `|x|² := −X²`, so `X² = −|x|²` holds by definition. `CliffordAnalysis.polynomialRadiusSquared_tmul` identifies this operator with multiplication by the scalar polynomial `∑ᵢ xᵢ²`,

```math
|x|^2(a\otimes p)=a\otimes\Bigl(\bigl(\textstyle\sum_i x_i^2\bigr)p\Bigr).
```

The commutator theorems use `[A,B]f = A(Bf)−B(Af)` and state exactly `[E,X] = X` and `[E,D] = −D` under the repository's left-action and negative-Euclidean conventions; `X² = −|x|²` and `DX+XD = −2E−n` flip sign under the opposite quadratic form.

**These relations are results, not foundations.** `Polynomial/OperatorRelations.lean` has three consumers — `Polynomial/MonogenicCriterion.lean` (`[E,D] = −D`, for `Δ(Xf) = XΔf+2Df`), `Polynomial/HarmonicScalarPart.lean` (`[E,D] = −D`, for `E(Du) = (k−1)Du`) and `Spherical/LaplaceBeltrami.lean` (`[E,X] = X` and `[E,D] = −D`, for the Laplace–Beltrami operator) — and nothing else is built on them.

#### Fischer decomposition

For positive dimension, the library proves the harmonic splitting and the full finite homogeneous Fischer decomposition. In textbook single-index form, a homogeneous degree-`d` Clifford polynomial is

```math
f=\sum_{s=0}^{d}X^s M_{d-s},
\qquad
M_{d-s}\in\mathcal M_{d-s}.
```

The canonical reconstruction is `CliffordAnalysis.homogeneousCliffordFischer_reconstruction_classical`, existence is `CliffordAnalysis.homogeneousCliffordFischer_classical_exists`, and uniqueness of the monogenic coefficients is `CliffordAnalysis.homogeneousCliffordFischer_classical_unique`.

For the one-step harmonic splitting, `CliffordAnalysis.homogeneousHarmonic_fischer_directSum` gives the subspace form `𝓗_{k+1} = 𝓜_{k+1}⊕X𝓜ₖ` as a supremum together with disjointness. The *fully graded* direct sum `𝒫_d = ⨁ₛ Xˢ𝓜_{d−s}` is `CliffordAnalysis.cliffordFischer_internal_directSum`, stated as independence together with the supremum; see below.

The implementation also contains the intermediate harmonic Fischer splitting, radial formulation, finite harmonic projector, and linear-equivalence machinery.

#### Scalar Fischer decomposition

`CliffordAnalysis/Scalar/Fischer.lean` defines the scalar Laplacian from `MvPolynomial.pderiv`
and proves, for `0 < n` and homogeneous real `p` of degree `d`,

```math
p=\sum_{j\le d/2}\Bigl(\textstyle\sum_i x_i^2\Bigr)^{j}H_{d-2j},
\qquad
\Delta H_{d-2j}=0,
```

with `CliffordAnalysis.exists_scalarHarmonicFischer_decomposition` for existence and
`CliffordAnalysis.scalarHarmonicFischer_components_unique` for uniqueness of the components.
It is specialized from the Clifford-valued decomposition through the retraction
`polynomialScalarPart`, the grade-zero coordinate in the canonical Clifford basis. The
reconstruction identity itself is a purely formal telescoping statement that holds for every `p`;
the analytic content is the harmonicity and homogeneity of the components.

`CliffordAnalysis/Scalar/HarmonicDimension.lean` counts the harmonic components; see
[Spherical harmonics](#spherical-harmonics). `CliffordAnalysis/Scalar/HarmonicBasis.lean` gives an
explicit basis, `CliffordAnalysis.scalarHarmonicBasis`: for `n > 0`, the harmonic projections
`H₀(xᵅ)` of the degree-`k` monomials in which `x₀` occurs at most once. The
Clifford-valued count is `CliffordAnalysis.finrank_homogeneousHarmonic_closedForm_of_two_le` in
`CliffordAnalysis/Polynomial/HarmonicDimension.lean`,

```math
\dim_{\mathbb R}\mathcal H_k=2^n\left[\binom{n+k-1}{k}-\binom{n+k-3}{k-2}\right],
\qquad 0\lt n,\ k\ge 2,
```

i.e. `2ⁿ` copies of the scalar count
(`CliffordAnalysis.finrank_homogeneousHarmonic_eq_two_pow_mul_scalar`, in
`CliffordAnalysis/Scalar/HarmonicDimension.lean`). For `n ≥ 2` the Clifford-valued monogenic
and harmonic spaces are nonzero (`CliffordAnalysis.homogeneousMonogenicSubmodule_ne_bot`,
`CliffordAnalysis.homogeneousHarmonicSubmodule_ne_bot`).

#### Monogenic projection

The Fischer machinery defines a degree-wise real-linear monogenic projection

```text
homogeneousMonogenicProjectionLinearMap
```

from homogeneous Clifford polynomials onto homogeneous monogenic polynomials. It fixes monogenic inputs, is idempotent after reinclusion, and is surjective onto the monogenic piece. Additional modules relate the projection to the Fischer coefficients.

The decomposition is also available as a statement about *submodules*.
`CliffordAnalysis/Polynomial/FischerDirectSum.lean` defines the pieces
`Xˢ·𝓜_{d−s}` (`CliffordAnalysis.positionMonogenicPiece`) and proves them
independent with supremum the degree-`d` homogeneous piece
(`CliffordAnalysis.cliffordFischer_internal_directSum`), i.e.

```math
P_d=\bigoplus_{s\le d}X^s\,\mathcal M_{d-s}.
```

Independence does not follow from the coefficient isomorphism, which maps onto a product of
abstract coefficient spaces, not onto images inside the polynomial space. The scalar counterpart is
in `CliffordAnalysis/Scalar/FischerDirectSum.lean`. Both are *orthogonal* direct sums: the
Clifford-valued Fischer form `CliffordAnalysis.cliffordFischerBilin` separates the pieces
`positionMonogenicPiece` by
`CliffordAnalysis.cliffordFischerInner_positionMonogenicPiece_eq_zero_of_ne`, and the scalar
form separates the `radialHarmonicPiece` of distinct indices by
`CliffordAnalysis.fischerInner_radialHarmonicPiece_eq_zero_of_ne`. See
[The Fischer inner product](#the-fischer-inner-product).

**Almansi's theorem** (`CliffordAnalysis/Polynomial/Almansi.lean`). With
`D(x^{t+1}M) = −κ_{t+1}xᵗM`, `κ_{t+1} > 0` for `n > 0`, on homogeneous polynomials
`ker Dᵐ∩P_d = ⨁_{s<m}xˢ𝓜_{d−s}`
(`CliffordAnalysis.ker_polynomialDiracLinearMap_pow_inf_homogeneous`), and summing over degrees,

```math
\ker D^m=\bigoplus_{j\lt m}x^j\,\ker D,
```

that is, `Dᵐf = 0` exactly when `f = g₀+xg₁+…+x^{m−1}g_{m−1}` with every `gⱼ` monogenic, and
the `gⱼ` are unique (`CliffordAnalysis.polynomialDiracIterate_eq_zero_iff_exists_almansi`,
`CliffordAnalysis.almansi_unique`, `CliffordAnalysis.almansi_isInternal`) — [MR02, Theorem 2.1
and eq. (5), p. 1544], there for smooth functions on a star-like domain, here for polynomials.
The smooth theorem holds as stated: on an open `Ω ⊆ ℝⁿ`, `n ≥ 1`, star-like with centre `0`, a smooth
`f` has `Dᵏf = 0` exactly when `f = ∑_{j<k}xʲgⱼ` with monogenic `gⱼ`, uniquely
(`CliffordAnalysis.smoothDirac_iterate_eqOn_zero_iff`, `CliffordAnalysis.eqOn_zero_of_sum_posPow`,
`CliffordAnalysis/Harmonic/StarLikeAlmansi.lean`). The source's integral operator `Iₛf(x) = ∫₀¹f(tx)t^{s−1}dt` appears
as `Jₚf(x) = ∫₀¹2uᵖf(u²x) du`, `s = (p+1)/2`, with `DJₚ = J_{p+2}D` and `Jₚ(s+E) = (s+E)Jₚ = I`
(`CliffordAnalysis.smoothDirac_rayIntegral`, `CliffordAnalysis.rayIntegral_smul_add_smoothEuler`,
`CliffordAnalysis.smul_rayIntegral_add_smoothEuler`); one power of `x` is peeled at a time, every `xʲg` being
`D(x^{j+1}h)` with `h` monogenic (`CliffordAnalysis.exists_monogenic_smoothDirac_posPow`).
`CliffordAnalysis/Scalar/Almansi.lean` proves the classical half for the Laplacian:
`Δᵐp = 0` exactly when `p = ∑_{j<m}|x|^{2j}hⱼ` with every
`hⱼ` harmonic, uniquely (`CliffordAnalysis.scalarLaplacian_iterate_eq_zero_iff_exists_almansi`,
`CliffordAnalysis.scalarAlmansi_unique`) — Almansi's theorem as [MR02, p. 1542] states it
and eq. (7), p. 1545, derives it. Both are theorems about polynomials.
For the **weighted Dirac operator** `W = |x|^{−α}xD`, `α ≠ 0`, the theorem holds for smooth functions on every open set missing
the origin, star-like or not: `Wᵏf = 0` exactly when `f = g₀+|x|ᵅg₁+…+|x|^{(k−1)α}g_{k−1}` with monogenic `gⱼ`,
uniquely [MR02, §4, Theorem 4.1, p. 1550] (`CliffordAnalysis.weightedDirac_iterate_eqOn_zero_iff`,
`CliffordAnalysis.eqOn_zero_of_sum_rpow_smul_eqOn_zero`, `CliffordAnalysis/Harmonic/WeightedAlmansi.lean`), from
`Wᵏ(|x|^{kα}g) = (−α)ᵏk! g` for monogenic `g`; the source's Lemma 4.1 needs correcting
([Errors found in the sources](#errors-found-in-the-sources)).

Grouping the Fischer pieces `xˢM_{d−s}` `l` by `l` gives the **polymonogenic Fischer
decomposition** [BCRS89, §3, eq. (4), p. 300], for `n,l > 0`
(`CliffordAnalysis.polymonogenicFischer_isInternal`, `CliffordAnalysis/Polynomial/PolymonogenicFischer.lean`):

```math
P_d=\bigoplus_{j\le d/l}x^{lj}\,\bigl(\ker D^l\cap P_{d-lj}\bigr).
```

Each piece is the span of the Fischer pieces of its block, by homogeneous Almansi, and the blocks
are independent because grouping an independent family along fibres keeps it independent in a
modular lattice (`ClassicalAnalysis.iSupIndep.iSup_fiber`). Since `D^{2m} = (−1)ᵐΔᵐ`
(`CliffordAnalysis.polynomialDiracIterate_two_mul`), `2m`-monogenic means `m`-harmonic, and the
scalar Fischer pieces `|x|^{2j}H_{d−2j}` grouped `m` by `m` give the polyharmonic decomposition
`P_d = ⨁_{i≤d/2m}|x|^{2mi} (ker Δᵐ∩P_{d−2mi})` of real polynomials
(`CliffordAnalysis.polyharmonicFischer_isInternal`), biharmonic for `m = 2`.

#### The Fischer inner product

`CliffordAnalysis/Scalar/FischerInner.lean` defines the Fischer form by its coefficient expansion,

```math
\langle p,q\rangle=\bigl(p(\partial)q\bigr)(0)=\sum_\alpha\alpha!\,
(\mathrm{coeff}_\alpha p)(\mathrm{coeff}_\alpha q),
```

and `CliffordAnalysis/Scalar/FischerOperator.lean` *proves* it equal to `(p(∂)q)(0)`
(`CliffordAnalysis.fischerOperator`, `CliffordAnalysis.coeff_derivationPow`,
`CliffordAnalysis.coeff_zero_fischerOperator`). The form is
symmetric and positive definite
(`CliffordAnalysis.fischerInner_self_eq_zero_iff`), bundled as
`CliffordAnalysis.fischerInnerBilin`, with adjointness

```math
\langle x_ip,q\rangle=\langle p,\partial_iq\rangle,
\qquad
\langle |x|^2p,q\rangle=\langle p,\Delta q\rangle
```

(`CliffordAnalysis.fischerInner_mul_X`,
`CliffordAnalysis.fischerInner_scalarRadiusSquared_mul`). A harmonic polynomial is orthogonal
to every multiple of `|x|²`, and so to every radial-harmonic piece of positive index
(`CliffordAnalysis.fischerInner_eq_zero_of_scalarHarmonic`,
`CliffordAnalysis.fischerInner_radialHarmonicPiece_eq_zero`): the scalar Fischer decomposition
is orthogonal, not merely direct.

**Fischer's theorem.** Adjointness holds for every polynomial multiplier,
`⟨pr,h⟩ = ⟨r,p(∂)h⟩`
(`CliffordAnalysis.fischerInner_mul_left_eq_fischerOperator`, with
`CliffordAnalysis.fischerOperator_mul`), and gives Fischer's *Spaltungssatz*
[Fis18, Einleitung II, p. 4] for one form
(`CliffordAnalysis/Scalar/FischerTheorem.lean`): for `p ≠ 0` homogeneous, every real polynomial
is uniquely `f = pq+h` with `p(∂)h = 0`,

```math
\mathbb R[x]=p\,\mathbb R[x]\oplus\ker p(\partial),
```

orthogonally, and degree by degree `P_{j+k} = p Pⱼ⊕(ker p(∂)∩P_{j+k})` for
`k = deg p` (`CliffordAnalysis.isCompl_range_mulLeft_ker_fischerOperator`,
`CliffordAnalysis.fischerMultiplePiece_sup_fischerKernelPiece`). For every real `p ≠ 0`, homogeneous or not,
`p(∂)` is onto `ℝ[x]` [Fis18, §6 III, eq. (50), p. 42] (`CliffordAnalysis.fischerOperator_surjective`).
With positive real weights on the variables, the same holds for `p` *isobaric* (weighted homogeneous)
[Fis18, §§5–6, (44)–(45), pp. 34–37]: each isobaric piece is finite-dimensional, `G ↦ p(∂)(pG)` is a
bijection of it, and `ℝ[x] = p ℝ[x]⊕ker p(∂)`
(`CliffordAnalysis.isobaricFischerGram_bijective`,
`CliffordAnalysis.isCompl_range_mulLeft_ker_fischerOperator_of_isWeightedHomogeneous`,
`CliffordAnalysis/Scalar/IsobaricFischer.lean`), `p(∂)` sends isobaric functions to isobaric ones exactly when
`p` is isobaric, as multiplication by `p` does [Fis18, §5 III, p. 35]
(`CliffordAnalysis.forall_isWeightedHomogeneous_fischerOperator_iff`), and `M ↦ p(∂)M` is a bijection of the
multiples of `p` of weight `s` onto the functions of weight `s−l` [Fis18, §6 I, p. 37]
(`CliffordAnalysis.existsUnique_isWeightedHomogeneous_mem_span_fischerOperator_eq`). For isobaric `f₁,…,fₖ`,
`R = ∑ᵢfᵢfᵢ(∂)` is a bijection of each weight of the ideal, which gives (46), (47), the bijection of the
systems `Nᵢ = fᵢ(∂)F`, the unique splittings `F = M+Φ` and `Gᵢ = Nᵢ+Ψᵢ`, `∑ᵢfᵢΨᵢ = 0`, and the two
consequences of Satz 16 [Fis18, §6 II, pp. 39–41] (`CliffordAnalysis.existsUnique_fischerNormalOperator_eq_of_isWeightedHomogeneous`,
`CliffordAnalysis.existsUnique_isobaric_fischer_decomposition_forms`, `CliffordAnalysis.existsUnique_isobaric_system_decomposition`,
`CliffordAnalysis.exists_fischerOperator_eq_of_forall_sum_fischerOperator_eq_zero`); there are constants with
`M = (a₁R+…+aᵣRʳ)M` on each weight of the ideal (48), and with them (49), the formulas for (46), (47) and the
splitting of systems, the criterion `M ≡ 0 ⇔ M = p(R)M`, and for one isobaric `f` the constants for `R = f f(∂)`,
`S = f(∂)f` with the solution of (45) [Fis18, §6 I–II, pp. 37–41]
(`CliffordAnalysis.exists_polynomial_fischerNormalOperator_eq_self_of_isWeightedHomogeneous`,
`CliffordAnalysis.fischerOperator_eq_sum_aeval_divX`, `CliffordAnalysis.exists_polynomial_isobaricFischerGram_eq`,
`CliffordAnalysis/Scalar/FischerProjection.lean`).
For the pseudo-Euclidean form `r̃² = ∑βᵢxᵢ²`, `βᵢ ≠ 0`, every homogeneous polynomial is `∑ᵢ(r̃²)ⁱh̃_{k−2i}` with `Δ̃h̃ = 0`, uniquely, and
`D̃ = ∑eᵢ⁻¹∂ᵢ` squares to `Δ̃` in `ℝ_{p,q}` [BCRS89, §4, pp. 300–301] (`CliffordAnalysis.exists_pseudoHarmonic_decomposition`,
`CliffordAnalysis.pseudoDirac_mul_self`, `CliffordAnalysis/Scalar/PseudoHarmonicFischer.lean`).
For every real `f ≠ 0`, isobaric or not, `G′ ↦ f(∂)(f_{min}G′)` is a bijection of `ℝ[x]`, `f_{min}` its
component of least weight [Fis18, §6 III, eq. (50), p. 42] (`CliffordAnalysis.fischerBijectionMap_bijective`,
`CliffordAnalysis/Scalar/FischerBijection.lean`).
For forms `f₁,…,fₖ`, every `M` in the ideal they generate is `∑ᵢfᵢ fᵢ(∂)F` with unique coefficients
`fᵢ(∂)F`, since `⟨RF,F⟩ = ∑ᵢ⟨fᵢ(∂)F,fᵢ(∂)F⟩` for `R = ∑ᵢfᵢfᵢ(∂)`, a bijection of each
degree of the ideal [Fis18, Einleitung I, Satz, p. 3; (25), (42), (46)] (`CliffordAnalysis.exists_fischerNormalOperator_eq`,
`CliffordAnalysis.fischerOperator_eq_of_fischerNormalOperator_eq`,
`CliffordAnalysis.existsUnique_fischerNormalOperator_eq_of_isHomogeneous`), and on each degree the ideal component of
`F = M+Φ` is `M = (a₁R+…+aᵣRʳ)F` [Fis18, (48)–(49), p. 40] (`CliffordAnalysis.exists_polynomial_fischerNormalOperator_eq`,
`CliffordAnalysis/Scalar/FischerProjection.lean`); the Euler operator is self-adjoint and
`xᵢ∂ⱼ−xⱼ∂ᵢ` skew-adjoint for the Fischer form [Fis18, Satz 23, p. 47]
(`CliffordAnalysis.fischerInner_euler_left`, `CliffordAnalysis.fischerInner_angular_left`), cases of the general
statement that transposed polar processes `f(x;∂)`, `fᵀ(x;∂)` are adjoint
(`CliffordAnalysis.fischerInner_polarOperator`, `CliffordAnalysis/Scalar/FischerPolar.lean`). The normal form `f(x;∂) = ∑c_{αβ}xᵅ∂ᵝ` is unique, since `f ≠ 0` is nonzero on some
`xᵝ`, finitely many nonzero processes are nonzero on one common power product, and transposition reverses products [Fis18, §7 I, Satz 21–22,
pp. 43–45] (`CliffordAnalysis.polarOperator_injective`, `CliffordAnalysis.exists_monomial_forall_polarOperator_ne_zero`,
`CliffordAnalysis.polarOperator_transpose_mul`, `CliffordAnalysis/Scalar/FischerPolarUnique.lean`). Since
`|x|²(∂) = Δ`, the case `p = |x|²` is the scalar splitting
`P_{j+2} = |x|²Pⱼ⊕𝓗_{j+2}` (`CliffordAnalysis.scalarRadiusSquared_fischer_splitting`);
the library's own proof of the scalar decomposition is left independent. [Fis18] states the
theorem for several forms `f₁,…,fₖ`, and so does the library: for homogeneous `fᵢ`,
every real polynomial is uniquely `M+Φ` with `M` in the ideal `(f₁,…,fₖ)` and
`fᵢ(∂)Φ = 0` for all `i` (`CliffordAnalysis.isCompl_span_iInf_ker_fischerOperator`,
`CliffordAnalysis.fischer_decomposition_forms_unique`). The source's complex
coefficients and `f̄ᵢ(∂)` lie outside the library's real coefficient model.

`CliffordAnalysis/Scalar/FischerOrthogonal.lean` completes this to an orthogonal direct sum in
full: `⟨|x|^{2i}p,q⟩ = ⟨p,Δⁱq⟩`
(`CliffordAnalysis.fischerInner_scalarRadiusSquared_pow_mul`), the radial Laplacian
identity `Δ(|x|^{2(m+1)}H) = 2(m+1)(2k+n+2m) |x|^{2m}H` on harmonics of degree `k`
(`CliffordAnalysis.scalarLaplacian_scalarRadiusSquared_pow_succ_mul`), and orthogonality of
radial-harmonic pieces of distinct index
(`CliffordAnalysis.fischerInner_radialHarmonicPiece_eq_zero_of_ne`).

Here "orthogonal" is the elementwise statement, not mathlib's `OrthogonalFamily`: the polynomial
ring, which is not complete, carries no `InnerProductSpace` instance.

#### The Clifford-valued Fischer form

`CliffordAnalysis/Polynomial/FischerInner.lean` builds the `Cl_{0,n}`-valued form of
the Clifford-analysis literature. With `ā = reverse (involute a)` the
Clifford conjugation (`CliffordAnalysis.cliffordConj`, which
sends every generator to its negative and reverses products), the form is defined on pure tensors by

```math
\langle a\otimes p,\;b\otimes q\rangle=\langle p,q\rangle\,\bar a\,b
```

and extended bilinearly (`CliffordAnalysis.cliffordFischerBilin`,
`CliffordAnalysis.cliffordFischerInner`); on `f = ∑_{α}xᵅa_α`,
`g = ∑_{α}xᵅb_α` this is the classical `∑_{α}α! ā_{α}b_α`. It is sesquilinear for the right module structure, `⟨fa,g⟩ = ā⟨f,g⟩` and `⟨f,ga⟩ = ⟨f,g⟩a`
(`CliffordAnalysis.cliffordFischerInner_polynomialRightMul_left`,
`CliffordAnalysis.cliffordFischerInner_polynomialRightMul_right`), conjugate-symmetric
(`CliffordAnalysis.cliffordFischerInner_conj`), and restricts to the scalar form on scalar
polynomials (`CliffordAnalysis.cliffordFischerInner_ofMvPolynomial`). Position and Dirac are adjoint,

```math
\langle x f,g\rangle=-\langle f,Dg\rangle
```

(`CliffordAnalysis.cliffordFischerInner_polynomialPosition`; the sign is forced by `eᵢ² = −1` and
`ēᵢ = −eᵢ`). Hence a monogenic polynomial is orthogonal to every `x`-multiple, and
`M_d` is orthogonal to every `xˢM_{d−s}` with
`s ≥ 1` (`CliffordAnalysis.cliffordFischerInner_polynomialPosition_eq_zero_of_monogenic`,
`CliffordAnalysis.cliffordFischerInner_positionMonogenicPiece_eq_zero`). Also
`⟨|x|²f,g⟩ = ⟨f,Δg⟩`
(`CliffordAnalysis.cliffordFischerInner_polynomialRadiusSquared`), so a harmonic Clifford
polynomial is orthogonal to every positive radial power
(`CliffordAnalysis.cliffordFischerInner_polynomialRadiusPower_eq_zero_of_harmonic`). With
`D(x^{m+1}N) = c xᵐN` for `N` homogeneous monogenic
(`CliffordAnalysis.exists_polynomialDirac_polynomialPositionPower_succ`; the constants are the
classical `D(x^{2j+1}N) = −(2k+n+2j)x^{2j}N` and `D(x^{2j+2}N) = −(2j+2)x^{2j+1}N`,
`CliffordAnalysis.polynomialDirac_polynomialPositionPower_odd` and `_even` in
`CliffordAnalysis/Polynomial/PositionPowerDirac.lean`),
position-monogenic pieces of distinct index are orthogonal
(`CliffordAnalysis.cliffordFischerInner_positionMonogenicPiece_eq_zero_of_ne`): the monogenic
Fischer decomposition `P_d = ⨁ₛ xˢM_{d−s}` is an orthogonal direct sum, as the scalar
one is. `CliffordAnalysis/Polynomial/FischerRadialOrthogonal.lean` names the pieces
`|x|^{2j}H_{d−2j}` of the Clifford-valued harmonic grading as submodules
(`CliffordAnalysis.radialHarmonicCliffordPiece`) and proves them pairwise orthogonal
(`CliffordAnalysis.cliffordFischerInner_radialHarmonicCliffordPiece_eq_zero_of_ne`), and
`CliffordAnalysis/Polynomial/FischerRadialDirectSum.lean` states their independence and spanning
as an `iSupIndep`/`iSup` pair and as `DirectSum.IsInternal`
(`CliffordAnalysis.cliffordHarmonicFischer_isInternal`), so this grading too is an orthogonal
direct sum in mathlib's spelling.

The scalar part is positive definite. The monomials multiply by the classical
table `e_{S}e_T = ±e_{S△T}` with an explicit sign
(`CliffordAnalysis.euclideanCliffordMonomial_mul`), the conjugation acts on them by
`ē_S = (−1)^{|S|(|S|+1)/2}e_S` (`CliffordAnalysis.cliffordConj_euclideanCliffordMonomial`),
so `[ē_S e_T]₀ = δ_{ST}` and `[ā a]₀ = ∑_S a_S²`
(`CliffordAnalysis.cliffordScalarCoord_cliffordConj_mul_self`). A generator passes a monomial with the sign
`eᵢe_S = (−1)^{|S∖{i}|}e_{S}eᵢ`, so **the centre of `ℝ_{0,n}` is `ℝ` for
even `n` and `ℝ⊕ℝe_N` for odd `n`**, `e_N = e₁⋯eₙ` [DSS92, I.1.8.1, p. 66]
(`CliffordAnalysis.center_eq_bot_of_even`, `CliffordAnalysis.mem_center_iff_of_odd`); with
`e_N² = (−1)^{n(n+1)/2}`, for `n ≡ 3 (mod 4)` the elements `(1±e_N)/2` are central orthogonal
idempotents summing to `1` [DSS92, I.1.9, pp. 67–68]
(`CliffordAnalysis.centralIdempotents_of_mod_four_eq_three`, `CliffordAnalysis/Euclidean/Centre.lean`). For even
`n` the pseudoscalar is even and commutes with the whole even subalgebra; as the bivectors `eᵢeⱼ` have
commutant `ℝ⊕ℝe_N`, **the centre of `ℝ⁺_{0,n}` is `ℝ⊕ℝe_N` for
even `n` and `ℝ` for odd `n`** [DSS92, I.1.8.2, p. 67]
(`CliffordAnalysis.forall_commute_even_iff`, `CliffordAnalysis.forall_commute_even_iff_of_odd`); for `n ≡ 0 (mod 4)`, `e_N² = 1` and
`(1±e_N)/2` are central orthogonal idempotents of `ℝ⁺_{0,n}`, while for `n ≡ 2 (mod 4)`,
`e_N² = −1` [DSS92, I.1.9.1, p. 68] (`CliffordAnalysis.euclideanPseudoscalar_evenIdempotents`,
`CliffordAnalysis.euclideanPseudoscalar_mul_self_of_mod_four_eq_two`; the source's I.1.8.2 swaps the two cases, see
[Errors found in the sources](#errors-found-in-the-sources)). **`ℝ_{0,n}` is simple for even `n`, and
`ℝ⁺_{0,n}` for odd `n`** [DSS92, I.1.9.1 (1), I.1.9.2 (1), p. 68]: a nonzero element of a two-sided
ideal, multiplied by a monomial to have nonzero scalar part, averages over conjugation by the generators onto that
scalar (`CliffordAnalysis.isSimpleRing_of_even`, `CliffordAnalysis.isSimpleRing_even_of_odd`,
`CliffordAnalysis/Euclidean/Ideals.lean`); so are the Clifford algebras of `ℝ^{0,n}` that are not universal: a surjection `ℝ_{0,n} → A` is injective unless `n ≡ 3 (mod 4)`
and `e_N ↦ ±1`, when `dim A = 2^{n−1}`, as for `ℍ` and `n = 3` [DSS92, I.1.3–I.1.4, pp. 53–56] (`CliffordAnalysis.finrank_eq_or`,
`CliffordAnalysis.not_injective_quaternionCornerHom`, `CliffordAnalysis/Euclidean/NonUniversal.lean`); and so are
`ℝ_{0,n}` for `n ≡ 1 (mod 4)`, where `e_N² = −1` makes `a+be_N` invertible, and `ℝ⁺_{0,n}` for
`n ≡ 2 (mod 4)` [DSS92, I.1.9.2 (2), I.1.9.1 (2)] (`CliffordAnalysis.isSimpleRing_of_mod_four_eq_one`,
`CliffordAnalysis.isSimpleRing_even_of_mod_four_eq_two`); for `n ≡ 3 (mod 4)`
the two-sided ideals of `ℝ_{0,n}` are `0`, `ℝ_{0,n}` and `((1±e_N)/2)ℝ_{0,n}`
[DSS92, I.1.9.2 (2), p. 68] (`CliffordAnalysis.twoSidedIdeal_cases_of_mod_four_eq_three`), each a copy of
`ℝ⁺_{0,n}`, so `ℝ_{0,n} ≅ ℝ⁺_{0,n}×ℝ⁺_{0,n}` (`CliffordAnalysis.euclideanSplitEquiv`), and for `n ≡ 0 (mod 4)`
those of `ℝ⁺_{0,n}` are `0`, `ℝ⁺_{0,n}` and `((1±e_N)/2)ℝ⁺_{0,n}` [DSS92, I.1.9.1 (2)]
(`CliffordAnalysis.twoSidedIdeal_even_cases_of_mod_four_eq_zero`), the isomorphism below carrying the pseudoscalar of
`ℝ_{0,n−1}` to `±e_N` (`CliffordAnalysis.euclideanEvenEquiv_euclideanPseudoscalar`). Against a `p`-vector,
`e_{N}v = (−1)^{p(n−1)}ve_N` (`CliffordAnalysis.euclideanPseudoscalar_mul_eq_of_grade`). The even
subalgebra of `ℝ_{0,n+1}` is `≅ ℝ_{0,n}` [DSS92, I.1.7.2, Theorem, p. 63], through mathlib's
`CliffordAlgebra.equivEven` and the isometry `(v,r) ↦ (r,v)` (`CliffordAnalysis.euclideanEvenEquiv`), so its even and odd
parts both have dimension `2ⁿ` [BDS82, 1.7, p. 5] (`CliffordAnalysis.finrank_even_euclideanQuadraticForm`,
`CliffordAnalysis.finrank_evenOdd_one_euclideanQuadraticForm`). The **`p`-vectors** `Cᵖ`, spanned by the `e_A` with `#A = p`, have
dimension `C(n,p)`, and `ℝ_{0,n} = ⨁_{p≤n}Cᵖ` with even part `⨁_{p even}Cᵖ`
[BDS82, 1.4–1.7, pp. 3–5] (`CliffordAnalysis.finrank_euclideanGrade`, `CliffordAnalysis.isInternal_euclideanGrade`,
`CliffordAnalysis.mem_evenOdd_iff`); `C⁰ = ℝ`, `C¹` is the space of vectors and `Cⁿ = ℝe_N`
(`CliffordAnalysis.euclideanGrade_zero`, `CliffordAnalysis.range_ι_eq_euclideanGrade_one`,
`CliffordAnalysis.euclideanGrade_self`); a vector times a `p`-vector lies in `C^{p−1}⊕C^{p+1}`, and a
`p`-vector times a `q`-vector in `⨁_{k≤min(p,q)}C^{p+q−2k}` [BDS82, 1.6, p. 5]
(`CliffordAnalysis.ι_mul_mem_euclideanGrade_sup`, `CliffordAnalysis.mul_mem_iSup_euclideanGrade`,
`CliffordAnalysis/Euclidean/Grade.lean`); two vectors commute exactly when they are collinear, so the outer product
`v∧w = ½(vw−wv)` vanishes only then [BDS82, 1.4, p. 4] (`CliffordAnalysis.commute_ι_iff`). The two
parts of `ua`, `a ∈ Cʳ`, are `u·a = ½(ua−âu) ∈ C^{r−1}` and `u∧a = ½(ua+âu) ∈ C^{r+1}`,
both nilpotent in `u` [DSS92, I.1.7.1, p. 62] (`CliffordAnalysis.vectorInner_mem_euclideanGrade`,
`CliffordAnalysis.vectorOuter_mem_euclideanGrade`, `CliffordAnalysis/Euclidean/InnerOuter.lean`). The outer product of a `p`-vector and a `q`-vector is the
`(p+q)`-vector part of their product, associative and graded commutative, and `v₁∧⋯∧vₖ = 0` iff the `vᵢ` are linearly dependent [BDS82, 1.5, p. 4]
(`CliffordAnalysis.cliffordOuter_comm_of_mem`, `CliffordAnalysis.vectorWedge_eq_zero_iff`, `CliffordAnalysis/Euclidean/OuterProduct.lean`). And
`ℝ_{0,2}` is the algebra of real quaternions, `e₁ ↦ i`, `e₂ ↦ j` [BDS82, 1.7, p. 6]
(`CliffordAnalysis.cliffordQuaternionEquiv`, `CliffordAnalysis/Euclidean/Quaternion.lean`), its even subalgebra is
`ℂ` (`CliffordAnalysis.evenComplexEquiv`), `ℝ⁺_{0,3} ≅ ℍ` and
`ℝ_{0,3} ≅ ℝ⁺_{0,4} ≅ ℍ×ℍ` [DSS92, 0.5.2, pp. 38–39]
(`CliffordAnalysis.evenQuaternionEquiv`, `CliffordAnalysis.cliffordQuaternionProdEquiv`,
`CliffordAnalysis.evenQuaternionProdEquiv`), and `ℝ_{0,4} ≅ ℍ(2)`, the `2×2` quaternionic matrices, its
conjugation becoming the conjugate transpose [DSS92, 0.5.2, p. 40] (`CliffordAnalysis.cliffordQuaternionMatrixEquiv`,
`CliffordAnalysis.cliffordQuaternionMatrixEquiv_star`, `CliffordAnalysis/Euclidean/QuaternionMatrix.lean`).
The dimensional reduction theorem gives `ℝ_{0,4+n} ≅ ℝ_{0,4}⊗ℝ_{0,n}`, and so
`ℝ_{0,8+n} ≅ ℝ_{0,8}⊗ℝ_{0,n}` [DSS92, I.2.1.1, I.2.4.1, pp. 76, 80]
(`CliffordAnalysis.dimensionalReductionEquiv`, `CliffordAnalysis.cliffordPeriodicityEquiv`,
`CliffordAnalysis/Euclidean/DimensionalReduction.lean`); with `ℝ_{0,6} ≅ ℝ(8)` and
`ℝ_{0,8} ≅ ℝ(16)`, by anticommuting Kronecker products of real `2×2` matrices, this is
`ℝ_{0,8+n} ≅ ℝ_{0,n}⊗ℝ(16)` [DSS92, I.2.4, pp. 80–81] (`CliffordAnalysis.cliffordSixEquiv`,
`CliffordAnalysis.cliffordEightMatrixEquiv`, `CliffordAnalysis.cliffordPeriodicityMatrixEquiv`,
`CliffordAnalysis/Euclidean/RealMatrix.lean`). The column completes with `ℝ_{0,5} ≅ ℂ(4)` and
`ℝ_{0,7} ≅ ℝ(8)×ℝ(8)` [DSS92, I.2.4, p. 81] (`CliffordAnalysis.cliffordFiveEquiv`,
`CliffordAnalysis.cliffordSevenEquiv`, `CliffordAnalysis/Euclidean/MatrixTable.lean`), and every
`ℝ_{0,8k+r}` is the algebra of `16ᵏ×16ᵏ` matrices over `ℝ_{0,r}` [DSS92, I.2.4, p. 80]
(`CliffordAnalysis.cliffordPeriodicityPowEquiv`, `CliffordAnalysis.cliffordMatrixEquiv`,
`CliffordAnalysis/Euclidean/Periodicity.lean`). The complex Clifford algebras `ℂₙ = ℂ⊗ℝ_{0,n}` are
`ℂ_{2m} ≅ ℂ(2ᵐ)` and `ℂ_{2m+1} ≅ ℂ(2ᵐ)×ℂ(2ᵐ)`, the complexification of a central simple
real algebra being simple, and `ℂ⁺_{n+1} ≅ ℂₙ` [DSS92, I.3.3–3.5, pp. 86–89] (`CliffordAnalysis.complexCliffordEquiv`,
`CliffordAnalysis.complexCliffordOddEquiv`, `CliffordAnalysis.isSimpleRing_complex_tensor`, `CliffordAnalysis.complexEvenEquiv`,
`CliffordAnalysis/Euclidean/ComplexClifford.lean`); the Dirac spinors `ℂ^{2ᵐ}` are irreducible, and the eigenspaces
`S^±` of the chirality `θ = iᵐγ_N`, the Weyl spinors, have dimension `2^{m−1}` and are irreducible and inequivalent under the even part
[DSS92, I.4.3, pp. 96–98] (`CliffordAnalysis.eq_top_of_mulVec_mem`, `CliffordAnalysis.finrank_weylSpinor`,
`CliffordAnalysis.mulVec_mem_weylSpinor_of_mem_even`, `CliffordAnalysis.weylSpinor_irreducible`,
`CliffordAnalysis/Euclidean/WeylSpinor.lean`), so `ℂ^{2ᵐ}` is an irreducible `Pin(2m)`-module and `S^±` are irreducible
`Spin(2m)`-modules [DSS92, I.4.4.1, p. 98] (`CliffordAnalysis.eq_top_of_pinGroup_mulVec_mem`,
`CliffordAnalysis.weylSpinor_eq_of_spinGroup_mulVec_mem`), on which `Pin(2m)` acts unitarily, the conjugation
becoming the conjugate transpose [DSS92, I.4.6.2, p. 107] (`CliffordAnalysis.cliffordComplexGenHom_star`,
`CliffordAnalysis.cliffordComplexGenHom_mem_unitaryGroup`), the invariant Hermitian structure being unique up to a real
factor (`CliffordAnalysis.exists_real_of_pinGroup_invariant`); in odd dimension the two factors of `ℂ_{2m+1}` are inequivalent irreducible
`Pin(2m+1)`-modules and `ℂ^{2ᵐ}` an irreducible `Spin(2m+1)`-module [DSS92, I.4.4.2, p. 99]
(`CliffordAnalysis.eq_top_of_pinGroup_oddSpinor`, `CliffordAnalysis.eq_zero_of_intertwine_oddSpinor`,
`CliffordAnalysis.eq_top_of_spinGroup_odd`, `CliffordAnalysis/Euclidean/OddSpinor.lean`), on both of which `Pin(2m+1)` acts
unitarily (`CliffordAnalysis.cliffordComplexOddHom_mem_unitaryGroup`); restricted to `Spin(2m+1)` both are equivalent to
`ℂ^{2ᵐ}` (`CliffordAnalysis.exists_spinGroup_intertwine_oddSpinor`, `CliffordAnalysis/Euclidean/OddSpinorEquivalence.lean`), by the
Skolem–Noether theorem for matrix algebras, proved directly (`ClassicalAnalysis.exists_bijective_mul_eq`,
`ClassicalAnalysis/Algebra/MatrixSkolemNoether.lean`), which also shows the Fock representation equivalent to `γ`
(`CliffordAnalysis.exists_bijective_fockMatrix_intertwine`). For `2m ≡ 0,6 (mod 8)`, where `ℝ_{0,2m}` is a real
matrix algebra, `S_{2m}` carries a real structure commuting with `ℝ_{0,2m}`, the Majorana spinors, and for `2m ≡ 2,4`, where
it is quaternionic, a quaternionic one, the two excluding each other [DSS92, I.4.5.1, pp. 100–102]
(`CliffordAnalysis.exists_isSpinorRealStructure_iff`, `CliffordAnalysis.exists_isSpinorQuaternionicStructure_iff`,
`CliffordAnalysis/Euclidean/MajoranaSpinor.lean`); for `2m ≡ 0,4 (mod 8)` they preserve the Weyl spinors, giving Majorana–Weyl spinors for
`2m ≡ 0` [DSS92, I.4.5.2] (`CliffordAnalysis.exists_isSpinorRealStructure_weyl`), and for `m` odd they exchange `S^±`, which then
carry no such structure (`CliffordAnalysis.not_exists_weylSpinor_structure`). The Fock space `Λℂᵐ` realizes
the spinors, `eⱼ ↦ a†ⱼ−aⱼ`, `e_{m+j} ↦ i(a†ⱼ+aⱼ)` with `aⱼa†ₖ+a†ₖaⱼ = δ_{jk}`, and
`ℂ_{2m} ≅ End(Λℂᵐ)` [DSS92, I.4.7, pp. 110–120] (`CliffordAnalysis.fockEquiv`,
`CliffordAnalysis.fockAnnihilate_create_add`, `CliffordAnalysis/Euclidean/FockSpace.lean`); there the chirality is `±` the parity, so the
Weyl spinors are the even and the odd forms [DSS92, I.4.3.2 (3), p. 97] (`CliffordAnalysis.fockChirality_eq_or`), and the vacuum is a
pure spinor, annihilated by a maximal, `m`-dimensional isotropic subspace [DSS92, I.4.9.2, p. 128] (`CliffordAnalysis.vacuum_isPure`).
For the Hermitian product in which the basis `w_A` of `Λℂᵐ` is orthonormal, `aⱼ` is the adjoint of `a†ⱼ`
and `Pin(2m)` acts unitarily [DSS92, I.4.8, pp. 120–125] (`CliffordAnalysis.fockInner_create_left`,
`CliffordAnalysis.fockInner_cliffordFockHom`, `CliffordAnalysis/Euclidean/FockHermitian.lean`); the vacuum projector `P₀ = ∏ⱼaⱼa†ⱼ`
satisfies `P₀TP₀ = ⟨T⟩P₀` with `⟨T⟩ = ⟨1,T1⟩` [DSS92, I.4.8.1, p. 121]
(`CliffordAnalysis.fockVacuumProjector_mul_mul`). The annihilator of `γ(s)a`,
`s ∈ Pin(2m)`, is the image of that of `a` under `v ↦ γ(s)vγ(s̄)`, so `Pin(2m)` maps pure spinors
to pure spinors and the orbit of the vacuum is pure [DSS92, I.4.9.2, p. 128] (`CliffordAnalysis.isPureSpinor_cliffordFockHom_one`,
`CliffordAnalysis/Euclidean/PureSpinor.lean`), each of its spinors determined up to scale by its annihilator
(`CliffordAnalysis.mem_span_cliffordFockHom_one`), the `Spin(2m)`-orbit lying in `S⁺`
(`CliffordAnalysis.fockParity_cliffordFockHom_one`). A complex structure `J`, orthogonal with `J² = −1`, gives the maximal
isotropic subspace `W_J = {v−iJv}`, of dimension `m`, which determines `J`, and every maximal isotropic subspace
is one such (`CliffordAnalysis.exists_complexStructure_of_isotropic`), the real group `O(2m)` acting transitively on them
[DSS92, I.4.9.2] (`CliffordAnalysis.exists_orthogonal_map_ker_vacuumConstraint`), every orthogonal complex structure being conjugate to
`J₀`, of determinant `1` (`CliffordAnalysis.det_eq_one_of_complexStructure`), the vacuum's annihilator being
`W_{J₀}` [DSS92, I.4.7.1, pp. 110–113] (`CliffordAnalysis.finrank_complexStructureSpace`,
`CliffordAnalysis.complexStructureSpace_standard`, `CliffordAnalysis/Euclidean/ComplexStructure.lean`). With `Pin(2m) → O(2m)` onto,
every maximal isotropic subspace is the annihilator of a pure spinor `γ(s)1`, determined up to scale [DSS92, I.4.9.2, p. 128]
(`CliffordAnalysis.exists_pureSpinor_of_isotropic`, `CliffordAnalysis/Spherical/Spin/PureSpinorOrbit.lean`); every pure spinor is a nonzero multiple
of some `γ(s)1` (`CliffordAnalysis.isPureSpinor_iff`), hence an even or an odd form (`CliffordAnalysis.IsPureSpinor.fockParity_eq_or`), the even ones being the multiples of the
`Spin(2m)`-orbit (`CliffordAnalysis.isPureSpinor_and_fockParity_iff`), with annihilators in the `SO(2m)`-orbit of the vacuum's,
those of the odd ones in the other coset (`CliffordAnalysis.exists_det_of_isPureSpinor`), the two classes disjoint
(`CliffordAnalysis.map_ker_vacuumConstraint_ne`). In
`ℝ_{0,3}` the vector algebra of `ℝ³` appears [DSS92, 0.4.3, pp. 19–25]: `x∧y = −(x×y)e₁₂₃`,
`x·(y∧z) = x×(y×z)`, `x∧(y∧z) = ⟨x,y×z⟩e₁₂₃`, and in every `ℝ_{0,n}` the inner and
outer products with a plane bivector `X` split a vector into its components along and normal to the plane
(`CliffordAnalysis.ι_wedge_ι_three`, `CliffordAnalysis.wedgeBivector_projections`,
`CliffordAnalysis/Euclidean/VectorAlgebraThree.lean`). With
`(a,b)₀ = 2ⁿ[ab̄]₀`, `ℝ_{0,n}` is a real **`H*`-algebra**, `(ab,c)₀ = (b,āc)₀ = (a,cb̄)₀`,
with `|ab|₀ ≤ |a|₀|b|₀`; the trace `τ = 2ⁿ[·]₀` is non-singular and represents every real
functional, and the left regular representation is faithful with `θ(ā) = θ(a)ᵀ`
[BDS82, 1.11–1.15, pp. 8–12] (`CliffordAnalysis.cliffordInnerZero_mul_left`,
`CliffordAnalysis.existsUnique_cliffordTrace`, `CliffordAnalysis.leftMulMatrix_cliffordConj`,
`CliffordAnalysis/Polynomial/CliffordHStar.lean`). On paravectors `λ = λ₀+λ⃗`,
`λλ̄ = ∑λᵢ²`, the norm is multiplicative up to `2^{n/2}` and `λ⁻¹ = λ̄/∑λᵢ²`
[BDS82, 1.11, p. 9] (`CliffordAnalysis.cliffordInnerZero_cliffordParavector_mul`,
`CliffordAnalysis.cliffordParavector_mul_inv`); the matrix of a `p`-vector is symmetric for `p ≡ 0,3` and
skew-symmetric for `p ≡ 1,2 (mod 4)` [BDS82, 1.15, p. 12] (`CliffordAnalysis.leftMulMatrix_transpose_of_grade`); the main involution and the reversion act on
`p`-vectors by `(−1)ᵖ` and `(−1)^{p(p−1)/2}` [BDS82, 1.8–1.9, pp. 6–7] (`CliffordAnalysis.involute_eq_smul_of_grade`,
`CliffordAnalysis.reverse_eq_smul_of_grade`). On any left `ℝ_{0,n}`-module, a left-linear
functional `T` is `2^{−n}∑_{A}τ(e_{A}T(·)) ē_A`, and for each `A` the map `T ↦ τ(e_{A}T(·))` is a
bijection onto the real functionals [BDS82, 2.8, pp. 16–19] (`CliffordAnalysis.eq_sum_traceFunctional`,
`CliffordAnalysis.cliffordFunctionalEquiv`, `CliffordAnalysis/Polynomial/CliffordFunctionals.lean`). With it, the
**Hahn–Banach theorem for `ℝ_{0,n}`-modules** [BDS82, 2.10, pp. 20–21]: a left-linear functional on a
submodule, bounded by a seminorm with `p(e_{A}f) ≤ Kp(f)`, extends to a bounded left-linear functional on the module
(`CliffordAnalysis.exists_cliffordLinear_extension`); and such a functional is bounded exactly when one of its
traces `τ(e_{A}T(·))` is [BDS82, 2.9] (`CliffordAnalysis.bounded_of_abs_traceFunctional_le`). In a locally
convex `ℝ_{0,n}`-module a submodule is dense exactly when every such functional with a continuous trace that
vanishes on it vanishes [BDS82, 2.11] (`CliffordAnalysis.dense_iff_forall_cliffordLinear_eq_zero`). On a Hilbert
`ℝ_{0,n}`-module such a functional is `f ↦ (f,g)` for a unique `g`, the Riesz representation theorem [BDS82, 7.6, p. 36]
(`CliffordAnalysis.exists_eq_cliffordInner`, `CliffordAnalysis/Polynomial/CliffordHilbertModule.lean`), and a submodule is dense exactly
when only `0` is orthogonal to it [BDS82, 7.10] (`CliffordAnalysis.dense_iff_forall_cliffordInner_eq_zero`).
For arbitrary subsets the orthogonal is closed and a set is total iff only `0` is orthogonal to it; projection operators — `ℝ_{0,n}`-linear,
idempotent and self-adjoint — are contractions, orthogonal ones add, and `∑ⱼ‖Pⱼf‖² ≤ ‖f‖²` [BDS82, 7.7–7.13, pp. 36–38]
(`CliffordAnalysis.isCliffordTotal_iff`, `CliffordAnalysis.tsum_norm_sq_le`, `CliffordAnalysis/Polynomial/CliffordProjectionOperator.lean`).
The hypotheses are met by `ℝ_{0,n}` itself with `(a,b) = ab̄` (`Examples/HilbertModule.lean`), and by
`L²(μ;ℝ_{0,n})` for any measure space with `(f,g) = ∫fḡ dμ` [BDS82, 7.14, pp. 38–39]
(`CliffordAnalysis.isCliffordInner_cliffordL2Inner`, `CliffordAnalysis/Polynomial/CliffordL2Module.lean`).
A closed submodule `E` and its orthogonal complement span the module, `H = E⊕E^⊥` [BDS82, 7.12]
(`CliffordAnalysis.isCompl_cliffordOrthogonal`), and the sum of two orthogonal closed submodules is closed
[BDS82, 7.11] (`CliffordAnalysis.isClosed_sup_of_cliffordInner_eq_zero`).
For a conjugate-symmetric product the orthogonal projection onto a closed submodule is `ℝ_{0,n}`-linear
[BDS82, 7.13] (`CliffordAnalysis.starProjection_smul`) and self-adjoint for the
`ℝ_{0,n}`-valued product (`CliffordAnalysis.cliffordInner_starProjection`), and every such projection is one
(`CliffordAnalysis.exists_eq_starProjection_range`); if moreover
`‖af‖² ≤ |a|₀²‖f‖²`, Bessel's inequality holds [BDS82, 7.4]
(`CliffordAnalysis.sum_cliffordInnerZero_le`), and with it `|(f,g)|₀ ≤ ‖f‖ ‖g‖` [BDS82, 7.5]
(`CliffordAnalysis.cliffordInnerZero_cliffordInner_le`). On Clifford-valued polynomials
`[⟨f,f⟩]₀ = ∑_{S}⟨f_S,f_{S}⟩` over the Clifford coordinates `f_S`
(`CliffordAnalysis.cliffordScalarCoord_cliffordFischerInner_self`): nonnegative, and zero only at
`f = 0`. Every orthogonality above is therefore an orthogonality for a genuine real inner product.

#### The angular operator and the monogenicity criterion

Splitting `x∂ₓ = −r∂ᵣ−Γ` as in [DSS92, II.1.12.1, (1.39)(iv)] and reading
`r∂ᵣ` as the Euler operator `E` defines the angular operator on polynomials
(`Polynomial/Angular.lean`),

```math
\Gamma=-XD-E\qquad(\texttt{CliffordAnalysis.polynomialAngular}),
```

with `2Γ = n−(XD−DX)` (`CliffordAnalysis.polynomialAngular_two_smul`). On the monogenic Fischer
pieces it acts by a scalar: for `M` homogeneous monogenic of degree `k`,

```math
\Gamma(X^sM)=\begin{cases}-k\,X^sM,& s\text{ even},\\ (k+n-1)\,X^sM,& s\text{ odd}\end{cases}
\qquad(\texttt{CliffordAnalysis.polynomialAngular\_polynomialPositionPower}),
```

[DSS92, II.1.12.1, Proposition 3 (i)], stated over `ℝ` so that `k+n−1` is not truncated.
Within one degree these eigenvalues are pairwise distinct for every `n ≥ 1`
(`CliffordAnalysis.angularEigenvalue_injOn`), and the converse holds — [DSS92, II.1.12.1,
Proposition 4]: for `0 < n`, a nonzero polynomial with `EP = λP` and `ΓP = μP` has
`λ = l ∈ ℕ` and is a single piece `XˢM` with `s ≤ l` and `M` monogenic of degree
`l−s`, and `s` is determined by `P` (`CliffordAnalysis.exists_eq_polynomialPositionPower_of_eigen`,
`CliffordAnalysis.eq_of_polynomialPositionPower_eq`; `Polynomial/AngularSpectrum.lean`,
`Polynomial/HomogeneousComponent.lean`). The source states no dimension hypothesis;
`0 < n` is the one needed, and the witnesses in `Examples/Angular.lean` show the two eigenvalues
coinciding at `n = 1`, `k = 0`, between different degrees.

The monogenicity criterion of [DSS92, II.0.2.5, eq. (0.24)]:

```math
\Delta(Xf)=X\Delta f+2Df,\qquad\text{so}\qquad Df=0\iff \Delta f=0\ \text{and}\ \Delta(Xf)=0
```

(`CliffordAnalysis.polynomialLaplacian_polynomialPosition`,
`CliffordAnalysis.polynomialMonogenic_iff_harmonic_and_position`, `Polynomial/MonogenicCriterion.lean`).
It is proved for smooth functions too — the source's setting — globally and on an open set
(`CliffordAnalysis.smoothMonogenic_iff_harmonic_and_position`,
`CliffordAnalysis.smoothMonogenicOnNhd_iff_harmonic_and_position`, `Smooth/Position.lean`).

#### Reflections and the Spin action

A linear change of variables `p ↦ p∘A` is formalized on scalar and Clifford-valued
polynomials, with the chain rule `∂ᵢ(p∘A) = ∑ⱼA_{ji} (∂ⱼp)∘A`
(`CliffordAnalysis.pderiv_scalarLinearSubst`, `Polynomial/LinearSubstitution.lean`), which mathlib
has only for renamings of variables.
The symbol of `D`, left multiplication `θ(ξ)` by `ξ` on `Cl_{0,n}`, squares to `−|ξ|²`, so
`(det θ(ξ))² = |ξ|^{2·2ⁿ}` and `D` is elliptic [BDS82, 8.5, pp. 47–48]
(`CliffordAnalysis.det_mulLeft_ι_sq`, `CliffordAnalysis.det_mulLeft_ι_ne_zero`, `Polynomial/DiracSymbol.lean`); with its sign,
`det θ(ξ) = |ξ|^{2ⁿ}` for `n ≥ 1`, `θ(u)` being an orthogonal complex structure for `|u| = 1` (`CliffordAnalysis.det_mulLeft_ι`),
and so `det θ(D) = Δ^{2^{n−1}}` in the commutative algebra of constant-coefficient operators
(`CliffordAnalysis.coe_det_diracSymbolMatrix_derivation`).
For a unit vector `w`, `w eⱼ w = eⱼ−2wⱼw` (`CliffordAnalysis.cliffordSandwich_standardBasisVector`),
so `x ↦ wxw` *is* the reflection in `w^⊥` in this library's convention, and

```math
R_wf(x)=w\,f(wxw)\quad\text{has}\quad D(R_wf)=-R_w(Df)
```

(`CliffordAnalysis.polynomialDirac_polynomialReflection`): reflections preserve monogenicity
[DSS92, II.1.9.1] (`CliffordAnalysis.polynomialMonogenic_polynomialReflection`), and so does every
product of them.

The `Spin` action is stated in mathlib's sense, for `s` in mathlib's `spinGroup`,
with no Cartan–Dieudonné factorization: `L(s)f(x) = s f(s̄xs)` commutes with `D` and with
`X` and preserves monogenicity [DSS92, II.1.12.2, Proposition 1]
(`CliffordAnalysis.polynomialDirac_spinSubst`,
`CliffordAnalysis.polynomialPosition_spinActionLinear`,
`CliffordAnalysis.polynomialMonogenic_spinActionLinear`, `Polynomial/SpinAction.lean`). The action is a monoid homomorphism
`spinActionHom : spinGroup Q →* Module.End ℝ (CliffordPolynomial n)`, deliberately not a
`MulAction` instance, since `spinGroup` also acts on the same space by left multiplication.

Everything here holds on smooth functions as well — reflections, the action of every
`s ∈` `spinGroup`, and the commutation with `D` and `X`, at a point, near a set and globally
(`CliffordAnalysis.SmoothMonogenic.smoothReflection`,
`CliffordAnalysis.SmoothMonogenic.smoothSpinAction`,
`CliffordAnalysis.smoothPosition_smoothSpinAction`, `CliffordAnalysis.smoothSpinActionHom`,
`Smooth/LinearSubstitution.lean`) — and realization carries the
polynomial action to the smooth one. On the sphere, the action and its
unitarity are in [Rotations and the Spin action on the sphere](#rotations-and-the-spin-action-on-the-sphere). The map
`s ↦ (x ↦ sxs̄)` of `Spin(n)` to the orthogonal group has **kernel `{±1}`** [DSS92, I.1.10.2, p. 73]: a
kernel element is central and even, hence a scalar of square `1`
(`CliffordAnalysis.spinOrthogonal_eq_one_iff_eq_one_or_eq_neg_one`, `CliffordAnalysis/Spherical/Spin/SpinKernel.lean`),
and it is **onto `SO(n)`** [DSS92, I.1.10.2, p. 73]: by the Cartan–Dieudonné theorem a rotation is a product
of an even number of reflections `ρᵥ(y) = gyg`, `g = v/|v|`, and the pairs `gg′` lie in `Spin(n)`
(`CliffordAnalysis.exists_spinOrthogonal_eq`, `CliffordAnalysis/Spherical/Spin/SpinSurjective.lean`); conversely
`x ↦ sxs̄` always has determinant `1`, an element acting as a reflection being impossible by parity
(`CliffordAnalysis.det_spinOrthogonal`, `CliffordAnalysis.range_spinOrthogonal`) — so
`Spin(n)/{±1} ≅ SO(n)`.
Likewise **`Pin(n)/{±1} ≅ O(n)`** [DSS92, I.1.10.2, p. 73] through the twisted action
`x ↦ ŝxs̄`, `n ≥ 1`: every element of `Pin(n)` is even or odd, the even ones act as rotations
and the odd ones as antirotations, and every orthogonal map is a product of reflections `y ↦ gyg = ĝyḡ`
(`CliffordAnalysis.exists_pinOrthogonal_eq`, `CliffordAnalysis.det_pinOrthogonal_of_odd`,
`CliffordAnalysis.pinOrthogonal_eq_one_iff`, `CliffordAnalysis/Spherical/Spin/PinSurjective.lean`); so mathlib's `Pin(n)`
and `Spin(n)` are the source's, the products of unit vectors, an even number of them for `Spin(n)`
[DSS92, I.1.10.3, pp. 73–74] (`CliffordAnalysis.exists_eq_prod_of_mem_pinGroup`, `CliffordAnalysis.exists_eq_prod_of_mem_spinGroup`).
As groups, `Pin(n)/{±1} ≅ O(n)` and `Spin(n)/{±1} ≅ SO(n)`
(`CliffordAnalysis.pinQuotientEquiv`, `CliffordAnalysis.spinQuotientEquiv`, `CliffordAnalysis/Spherical/Spin/PinQuotient.lean`).
The source's Clifford group, the invertible `s` with `ŝ x s⁻¹` a vector for every vector `x`, is mathlib's
`lipschitzGroup`, the group generated by the invertible vectors, `n ≥ 1`; its elements are `w r`, `w ∈ Pin(n)`,
`r ≠ 0` real, with `s̄ s` real [DSS92, I.1.10.1–2, pp. 70–72] (`CliffordAnalysis.mem_lipschitzGroup_iff`,
`CliffordAnalysis.exists_eq_mul_algebraMap_of_mem_lipschitzGroup`, `CliffordAnalysis/Spherical/Spin/CliffordGroup.lean`).
As groups, `Γ(n)/ℝ₊ ≅ Pin(n)` by `s ↦ s/√(N(s))`, `N(s) = s̄ s > 0`, and
`Γ(n)/ℝ* ≅ O(n)`, and for the even Clifford group `Γ⁺(n)/ℝ₊ ≅ Spin(n)`,
`Γ⁺(n)/ℝ* ≅ SO(n)` (`CliffordAnalysis.lipschitzQuotientPinEquiv`, `CliffordAnalysis.lipschitzQuotientEquiv`,
`CliffordAnalysis.evenLipschitzQuotientSpinEquiv`, `CliffordAnalysis.evenLipschitzQuotientEquiv`,
`CliffordAnalysis/Spherical/Spin/CliffordGroupQuotient.lean`).
Infinitesimally, the bivectors `C²` are closed under the commutator and act on the vectors by `x ↦ [B,x]`, which
identifies them with `𝔰𝔬(n)`, `[x∧y,z] = 2⟨x,z⟩y−2⟨y,z⟩x` [DSS92, I.1.10.4, pp. 74–75]
(`CliffordAnalysis.bivectorAdEquiv`, `CliffordAnalysis.commutator_mem_euclideanGrade_two`,
`CliffordAnalysis.bivectorAdRaw_commutator`, `CliffordAnalysis/Euclidean/BivectorLie.lean`).
For `n = 3`, **`Spin(3)` is the unit sphere of `Cℓ⁺_{0,3}` and consists of the products `wv` of two unit
vectors** [DSS92, 0.4.3.4, Proposition 1 and Theorems 1–2, pp. 29–30], and `Cℓ⁺_{0,3} ≅ ℍ`, which
intertwines the conjugations, carries it onto the unit quaternions: **`Spin(3) ≅ Sp(1)`**
(`CliffordAnalysis.mem_spinGroup_three_iff`, `CliffordAnalysis.spinThreeEquiv`, `CliffordAnalysis/Spherical/Spin/SpinThree.lean`).
The odd part of `Pin(3)` is the unit sphere of `Cℓ⁻_{0,3}` and consists of the products `uvw` of three unit
vectors [DSS92, 0.4.3.4, Proposition 2 and Theorem 3, p. 30], so every rotation of `ℝ³` is `x ↦ ŝxs̄` with
`s = wv` and every antirotation one with `s = uvw` [DSS92, 0.4.3.5, p. 31] (`CliffordAnalysis.mem_pinGroup_odd_three_iff`,
`CliffordAnalysis.exists_pinOrthogonal_eq_three`, `CliffordAnalysis/Spherical/Spin/PinThree.lean`).
For `n = 4`, **`Spin(4)` is the unit sphere of `Cℓ⁺_{0,4}` and
`Spin(4) ≅ Sp(1)×Sp(1) ≅ Spin(3)×Spin(3)`** [DSS92, 0.5.3, p. 41]: in `Cℓ_{0,4}` an odd `y` with `ȳ = −y` is a vector, and inside
`Cℓ_{0,4} ≅ ℍ(2)` the even part is block-diagonal (`CliffordAnalysis.mem_spinGroup_four_iff`,
`CliffordAnalysis.spinFourEquiv`, `CliffordAnalysis.spinFourEquivSpinThreeProd`, `CliffordAnalysis/Spherical/Spin/SpinFour.lean`).
And **`Spin(5)` is the unit sphere of `Cℓ⁺_{0,5}`, `Spin(5) ≅ Sp(2)`**, the quaternionic unitary
`2×2` matrices, through `Cℓ⁺_{0,5} ≅ Cℓ_{0,4} ≅ ℍ(2)` (`CliffordAnalysis.mem_spinGroup_five_iff`,
`CliffordAnalysis.spinFiveEquiv`, `CliffordAnalysis/Spherical/Spin/SpinFive.lean`).
In quaternions, **the rotations of `ℝ⁴ ≅ ℍ` are exactly the maps `x ↦ qxr` with
`|q| = |r| = 1`** [DSS92, 0.5.4, Theorems 5.4.3–5.4.4, pp. 41–42], the pair being unique up to a common sign: the
reflection in `v^⊥` is `x ↦ −vx̄v/|v|²`, so Cartan–Dieudonné gives the forward direction, and
`x ↦ qx`, `x ↦ xr` have determinants `|q|⁴`, `|r|⁴`
(`CliffordAnalysis.det_eq_one_iff_exists_quaternionRotation`, `CliffordAnalysis.mul_mul_eq_self_iff`,
`CliffordAnalysis/Spherical/Spin/QuaternionRotation.lean`); a rotation fixing `1` is `x ↦ qxq̄`
[DSS92, 0.4.2.2, p. 18] (`CliffordAnalysis.exists_mul_mul_star_eq_of_det`), so every rotation of
`ℝ³`, the pure quaternions, is `v ↦ qvq̄` through its extension `x ↦ Re x+T(Im x)`
(`CliffordAnalysis.exists_pureQuaternion_eq_mul_mul_star`), and for `q = cos φ+u sin φ`, `u` a pure unit
quaternion, it is the rotation about `u` through `2φ` in Euler's form
`qxq̄ = x cos 2φ+⟨x,u⟩(1−cos 2φ)u+(u×x) sin 2φ` (`CliffordAnalysis.mul_mul_star_eq_euler`).
Every unit quaternion is a commutator `aba⁻¹b⁻¹` [DSS92, 0.5.4, Lemma 5.4.2, p. 42]
(`CliffordAnalysis.exists_eq_commutator_of_norm_eq_one`).
The Kustaanheimo–Stiefel map `T(q) = qkq̄` sends `ℍ ≅ ℝ⁴` onto `ℝ³` with `|T(q)| = |q|²`, its fibres the circles
`q(cos t+k sin t)`; on the unit sphere it is the Hopf fibration `S³ → S²` [DSS92, 0.4.4, pp. 33–35]
(`CliffordAnalysis.ksMap_eq_ksMap_iff`, `CliffordAnalysis.exists_ksMap_eq`, `CliffordAnalysis/Spherical/KustaanheimoStiefel.lean`).
In matrix form, `a+bi+cj+dk ↦ [[a+bi, c+di], [−c+di, a−bi]]` identifies the unit quaternions with `SU(2)`, so
`Spin(3) ≅ SU(2)` and `Spin(4) ≅ SU(2)×SU(2)` [DSS92, 0.4.4, p. 34; 0.5.3, p. 41]
(`CliffordAnalysis.unitaryQuaternionEquiv`, `CliffordAnalysis.spinThreeSUEquiv`, `CliffordAnalysis.spinFourSUEquiv`,
`CliffordAnalysis/Spherical/Spin/QuaternionSU2.lean`).
**The `O(n)`-invariant real polynomials are the polynomials in `|x|²`** [BDS10, §3], `n ≥ 1`: an invariant
polynomial is constant on spheres and even on lines through the origin
(`CliffordAnalysis.orthogonalInvariantPolynomial_iff`, `CliffordAnalysis/Spherical/InvariantPolynomial.lean`);
so are the `U(n)`-invariant ones on `ℝ^{2n}`, `U(n) = {G ∈ O(2n):GJ = JG}` being transitive on spheres
(`CliffordAnalysis.unitaryInvariant_iff`, `CliffordAnalysis/Spherical/UnitaryInvariantPolynomial.lean`).
**The `Spin(n)`-invariant Clifford polynomials**, under `H(s)f(x) = s f(s̄xs) s̄`, are
`∑ₚ xᵖ(aₚ+bₚe_N)`, `n ≥ 2` — the Clifford half of [BDS10, §4], for `Spin` and with the
pseudoscalar, which is invariant: on the axis the value commutes with the bivectors orthogonal to
`e₁`, and `Spin(n)` moves `e₁` to every unit vector
(`CliffordAnalysis.spinInvariantFun_iff`, `CliffordAnalysis/Spherical/Spin/SpinInvariantPolynomial.lean`).

#### The right Clifford-module structure

`D` and `X` act by **left** Clifford multiplication, so right multiplication by a constant
commutes with both, and the monogenic spaces are right `Cl_{0,n}`-modules — the
classical reason Clifford coefficients sit on the right of every Fueter and spherical-monogenic
expansion. `CliffordAnalysis/Polynomial/RightModule.lean` and
`CliffordAnalysis/CK/RightModule.lean` supply:

- `CliffordAnalysis.polynomialRightMul` and `CliffordAnalysis.ckRightMul`, right multiplication
  on the Clifford tensor factor, identified with algebra multiplication by a constant on the
  right (`polynomialRightMul_eq_mul_ofClifford`);
- commutation with `∂ᵢ`, `D`, `Δ`, `∂₀+D` and preservation of
  homogeneous degree, hence right submodule structures — spelled, as mathlib does, as modules
  over `Cl_{0,n}^{op}` — on the homogeneous, harmonic, monogenic,
  CK-monogenic and homogeneous CK-monogenic spaces, each carrier-equal to the real submodule
  already in the library;
- `CliffordAnalysis.ckExtension_ckRightMul`: the CK extension is right Clifford-linear,
  `CK(fa) = CK(f)a`;
- `CliffordAnalysis.ckFueterMonomial_eq_ckRightMul`: `F_{a,α} = F_{1,α} a`, the
  coefficient on the right.

`CliffordAnalysis/Polynomial/RightDirac.lean` adds the right operator
`Dᵣ f = ∑ᵢ(∂ᵢ f)eᵢ` and the classical **left/right duality**: grade reversion on the
Clifford factor intertwines the two operators
(`CliffordAnalysis.polynomialReverse_polynomialDirac`), `Dᵣ² = −Δ`, right monogenics are
the reversions of the left ones, they are harmonic, they form a *left* module, and
`CliffordAnalysis.finrank_homogeneousRightMonogenic_closedForm` gives the dimension
`2ⁿC(n+d−2,d)`. The right operator and the left/right duality by
grade reversion hold, locally, on smooth functions too (`Smooth/RightDirac.lean`).

The two operators really are different: `CliffordAnalysis.Examples.polynomialDirac_ne_polynomialRightDirac`
sends `e₀e₁x₀` to `−e₁` on the left and `+e₁` on the right. They agree on every
scalar-coefficient polynomial, which is why the distinction needs a bivector witness.

The Fischer decomposition transports along the same duality
(`CliffordAnalysis/Polynomial/RightFischerDirectSum.lean`): reversion intertwines the left position
operator with the **right** one `f ↦ ∑ᵢxᵢfeᵢ`
(`CliffordAnalysis.polynomialReverse_polynomialPosition`), and `P_d = ⨁ₛMʳ_{d−s}xˢ`
(`CliffordAnalysis.rightCliffordFischer_internal_directSum`,
`CliffordAnalysis.rightCliffordFischer_isInternal`).

**Two-sided** monogenicity — both operators vanishing — is defined in
`CliffordAnalysis/Polynomial/TwoSided.lean` (`CliffordAnalysis.PolynomialTwoSidedMonogenic`,
`CliffordAnalysis.homogeneousTwoSidedMonogenicSubmodule`): reversion preserves it, exchanging the
two one-sided conditions (`CliffordAnalysis.polynomialTwoSidedMonogenic_polynomialReverse_iff`),
two-sided monogenics are harmonic, and a scalar-coefficient left monogenic is two-sided
(`CliffordAnalysis.PolynomialMonogenic.twoSided_ofMvPolynomial`). The inclusion is proper:
`CliffordAnalysis/Examples/TwoSided.lean` shows `x₀+x₁e₁e₀` is left but not right monogenic,
so in two variables and degree one the two-sided space is strictly smaller than the left one
(`CliffordAnalysis.Examples.homogeneousTwoSidedMonogenic_lt_left`), and than the right one
(`CliffordAnalysis.Examples.homogeneousTwoSidedMonogenic_lt_right`). Two-sided monogenicity is
defined, locally, on smooth functions as well, with reversion invariance and harmonicity
(`Smooth/TwoSided.lean`), and the Cauchy kernel is two-sided monogenic off the origin.

`CliffordAnalysis/CK/RightEquivalence.lean`: both the global and the degreewise CK equivalence are
isomorphisms of right Clifford modules. `ckExtension` is *not* left Clifford-linear.

#### Spherical monogenics

Classically the degree-`d` monogenics are presented as *spherical monogenics*: the restrictions
to the unit sphere `S^{n−1}` of the degree-`d` homogeneous monogenic polynomials.
`CliffordAnalysis/Spherical/Restriction.lean` makes that presentation available here.

The sphere is taken in mathlib's inner-product model `EuclideanSpace ℝ (Fin n)`, since the
coordinate model `EuclideanPoint n = Fin n → ℝ` used by the smooth layer carries the supremum
norm and its unit sphere is a cube. The two models are identified by `euclideanSpaceEquiv`.
Restriction is realization read on the sphere, `CliffordAnalysis.sphereRestrict`. It loses
nothing on a fixed homogeneous piece:

- `CliffordAnalysis.mvPolynomial_eq_zero_of_eval_eq_zero_on_unitSphere` — a homogeneous real
  polynomial vanishing on `S^{n−1}` is the zero polynomial (`0 < n`);
- `CliffordAnalysis.eq_zero_of_sphereRestrict_eq_zero` and
  `CliffordAnalysis.sphereRestrict_injOn_homogeneous` — the Clifford-valued statement, hence
  injectivity of restriction on each homogeneous piece.

Homogeneity is necessary: `CliffordAnalysis.not_injective_sphereRestrict`
exhibits `|x|²` and `1` restricting to the same function on the sphere.

The degree-`d` spherical monogenics `CliffordAnalysis.sphericalMonogenicSubmodule` are defined
as the image of the homogeneous monogenic polynomials under restriction;
`CliffordAnalysis.sphericalMonogenicEquiv` is the resulting real-linear isomorphism, and

```math
\dim_{\mathbb R}\mathcal M_d(S^{n-1})=2^n\binom{n+d-2}{d}
```

is `CliffordAnalysis.finrank_sphericalMonogenic_closedForm`. "Spherical monogenic" here
means exactly "restriction of a homogeneous monogenic polynomial", and the dimension is
transported from the polynomial side rather than computed on the sphere.

The analysis on the sphere follows below: the surface measure, polar integration, the
`L²(σ)` pairings, completeness, the orthogonality of different degrees, the Hilbert sums,
the group actions and the zonal harmonics. The `Spin` action — on polynomials (`Polynomial/SpinAction.lean`) and on smooth functions
on `ℝⁿ` (`Smooth/LinearSubstitution.lean`) — is carried to the sphere by `Spherical/Spin/Rotation.lean`.

#### Spherical harmonics

`CliffordAnalysis/Scalar/HarmonicDimension.lean` counts the degree-`k` homogeneous harmonic
polynomials (via the linear equivalence `scalarFischerAssemblyEquiv`):

```math
\dim_{\mathbb R}\mathcal H_k=\binom{n+k-1}{k}-\binom{n+k-3}{k-2},
\qquad 0\lt n,\ k\ge 2 .
```

The restriction `k ≥ 2` is not cosmetic: at `k = 0` the right-hand side is `0` where the answer is
`1`, and at `k = 1` it is `n−1` where the answer is `n`, so those two degrees are separate
theorems.

`CliffordAnalysis/Spherical/Harmonics.lean` restricts to `S^{n−1}`, injectively as in the
monogenic case, and defines the degree-`k`
`CliffordAnalysis.sphericalHarmonicSubmodule`. Its dimension is the formula above
(`CliffordAnalysis.finrank_sphericalHarmonic_closedForm`), and the classical special values are
checked against it: `2k+1` on `S²` for `k = 2,3`, and `2` on `S¹` in every degree `≥ 2`.

This is the polynomial content of spherical harmonics; the surface measure, the
`L²(σ)` pairings, completeness and the orthogonality of distinct degrees are below.

### The Cauchy–Kovalevskaya extension and Fueter polynomials

<details>
<summary>Modules</summary>

- `ClassicalAnalysis/Algebra/NoncommutativePowerSum.lean` — noncommutative multinomial expansion over words
- `ClassicalAnalysis/Algebra/PermutationPolarization.lean` — in any ring, ∑_σ a_{σ1}⋯a_{σn} = ∑_{ε ⊆ [n]} (−1)^{n−|ε|} (∑_{i∈ε} aᵢ)ⁿ
- `ClassicalAnalysis/Algebra/PderivSurjective.lean` — partial derivatives are onto the polynomials in characteristic zero
- `CliffordAnalysis/Polynomial/DiracTermination.lean` — high polynomial Dirac iterates vanish
- `CliffordAnalysis/Polynomial/FischerInner.lean` — Clifford-valued Fischer inner product
- `CliffordAnalysis/Polynomial/HarmonicScalarPart.lean` — harmonic polynomials as monogenic scalar parts
- `CliffordAnalysis/Scalar/LaplacianSurjective.lean` — scalar Laplacian onto real polynomials
- `CliffordAnalysis/Scalar/PlaneHarmonic.lean` — Re zᵏ, Im zᵏ: a basis of the harmonics of degree k in the plane
- `CliffordAnalysis/Scalar/HeckeFourier.lean` — the Hecke identity 𝓕[H e^{−π|x|²}] = (−i)ᵖ H e^{−π|ξ|²} for H harmonic and homogeneous of degree p on ℝ^d, by induction on p through ∂ⱼ𝓕 = −2πi 𝓕[xⱼ ·] and 𝓕[∂ⱼ ·] = 2πiξⱼ 𝓕; and the Fourier transform of |x|^{−a} H, p < a < d + p: ∫ |x|^{−a} H 𝓕φ = (−i)ᵖ π^{a−d/2−p} Γ((d + 2p − a)/2)/Γ(a/2) ∫ |ξ|^{a−d−2p} H φ for Schwartz φ, by Gaussian subordination [BDKD06, §4]
- `CliffordAnalysis/CK/Algebra.lean` — The CK/Fueter algebra of polynomial monogenics
- `CliffordAnalysis/CK/Basis.lean` — Explicit polynomial CK-monogenic bases
- `CliffordAnalysis/CK/Boundary.lean` — Boundary evaluation for polynomial Cauchy–Kovalevskaya extension
- `CliffordAnalysis/CK/CoefficientDirac.lean` — CK Dirac operator on distinguished-variable coefficients
- `CliffordAnalysis/CK/ConjugateDirac.lean` — conjugate CK operator factors the Laplacian
- `CliffordAnalysis/CK/ConjugateDiracExtension.lean` — the CK extension as f* = ∑_k (−1)ᵏ D̄[x₀^{2k+1}/(2k+1)! Δᵏ f], D̄ = ∂₀ − D, for polynomials [BDS82, 33.2]
- `CliffordAnalysis/CK/ConjugateHarmonic.lean` — paravector-valued conjugate harmonics
- `CliffordAnalysis/CK/UniqueInverses.lean` — the unique inverses of D in x P and of Δ in |x|² P
- `CliffordAnalysis/CK/ConjugatePotential.lean` — Clifford-valued harmonic conjugates [BDS02]
- `CliffordAnalysis/CK/Dirac.lean` — Polynomial Cauchy–Kovalevskaya Dirac operator
- `CliffordAnalysis/CK/Equivalence.lean` — Polynomial Cauchy–Kovalevskaya equivalence
- `CliffordAnalysis/CK/Extension.lean` — Finite polynomial Cauchy–Kovalevskaya extension
- `CliffordAnalysis/CK/FiniteSeries.lean` — Finite polynomial CK telescoping
- `CliffordAnalysis/CK/Fueter.lean` — Degree-one Fueter variables
- `CliffordAnalysis/CK/FueterBasis.lean` — Explicit degree-one Fueter basis
- `CliffordAnalysis/CK/FueterClassical.lean` — Fueter expansion and basis via V_α
- `CliffordAnalysis/CK/FueterRearrangement.lean` — the Fueter polynomial over the distinct rearrangements: (1/k!) ∑_s z_{s(1)} ⋯ z_{s(k)} = CK(x^α)/α! [Del07, p. 1055]
- `CliffordAnalysis/CK/FueterExpansion.lean` — unique right Fueter expansion
- `CliffordAnalysis/CK/FueterMonomial.lean` — Higher CK/Fueter monomials
- `CliffordAnalysis/CK/FueterRightBasis.lean` — Fueter monomials as right-module basis
- `CliffordAnalysis/CK/FueterSce.lean` — polynomial Fueter–Sce theorem, identified constant
- `CliffordAnalysis/CK/Gegenbauer.lean` — CK of Fischer pieces, Gegenbauer closed form
- `CliffordAnalysis/CK/GegenbauerClassical.lean` — explicit-sum Gegenbauer equals recurrence one
- `CliffordAnalysis/CK/GeneratingFunction.lean` — directional Fueter power multinomial expansion
- `CliffordAnalysis/CK/HarmonicScalarPart.lean` — harmonic polynomials as CK-monogenic scalar parts
- `CliffordAnalysis/CK/Homogeneous.lean` — Homogeneous CK polynomials
- `CliffordAnalysis/CK/HomogeneousBasis.lean` — Explicit fixed-degree CK-monogenic bases
- `CliffordAnalysis/CK/HomogeneousDimension.lean` — Dimension of homogeneous CK-monogenic polynomials
- `CliffordAnalysis/CK/HomogeneousEquivalence.lean` — Fixed-degree Cauchy–Kovalevskaya equivalence
- `CliffordAnalysis/CK/HomogeneousExtension.lean` — Homogeneity of the polynomial CK extension
- `CliffordAnalysis/CK/LinearEquivalence.lean` — Linear Cauchy–Kovalevskaya equivalence
- `CliffordAnalysis/CK/ParavectorExtension.lean` — the CK extension of real data is paravector-valued
- `CliffordAnalysis/CK/PlaneWave.lean` — directional Fueter powers span CK-monogenics
- `CliffordAnalysis/CK/Polynomial.lean` — Polynomial Cauchy–Kovalevskaya coordinate splitting
- `CliffordAnalysis/CK/PositionPowerExtension.lean` — CK Fischer decomposition of homogeneous CK-monogenics
- `CliffordAnalysis/CK/Product.lean` — CK/Fueter product
- `CliffordAnalysis/CK/ProductExpansion.lean` — the CK product in the book's V_α = CK(x^α/α!): V_α ⊙ V_β = ∏ C(αᵢ+βᵢ, αᵢ) V_{α+β} [BDS82, 14.13–14.14]
- `CliffordAnalysis/CK/ProductLeibniz.lean` — Leibniz's rule for the CK product
- `CliffordAnalysis/CK/Primitive.lean` — monogenic primitives of monogenic polynomials in every variable
- `CliffordAnalysis/CK/RepeatedProduct.lean` — Repeated CK products of Fueter variables
- `CliffordAnalysis/CK/RieszBasis.lean` — bases of the Riesz system: V_α and ∂₀V_β; the dimension count
- `CliffordAnalysis/CK/SolidHarmonicLift.lean` — Delanghe's basis algorithm: ∂₀ onto the solid harmonics, kernel the spatial ones; Δ(|x|²·) bijective on each degree, the correction x²u′ and the lift H̃ = ∫₀^{x₀}U − x²u′ of [Del07, (2.3)], through ∫₀^{x₀} as the interval integral; D̄ₓ(Ũ ∪ W) a basis of the paravector monogenics
- `CliffordAnalysis/CK/RieszPotential.lean` — the harmonic potentials of V_α and ∂₀V_β as coordinates of Fueter polynomials
- `CliffordAnalysis/CK/HomogeneousHarmonicPotential.lean` — [BD03, §4] as corrected: q ↦ Δ(x²q) a bijection on homogeneous polynomials (the Fischer correction), the potential H̃ = ∫U − x²(∂₀U)′ and every homogeneous conjugate harmonic −∂ₓ(H̃ − h), the scalar case and its decomposition, and the failure of the printed §4 and of the Corrigendum's (4.9)
- `CliffordAnalysis/CK/RieszPotentialClosedForm.lean` — the potential H̃_α = ∑ x₀^{2l+1}/(2l+1)! (−Δₓ)ˡ x^α and the coordinates of V_α in closed form [Del07, (3.4)–(3.6)]; Lemma 3.1 in degree 0
- `CliffordAnalysis/Axial/RieszPotentialIntegral.lean` — H̃_α = ∫₀^{x₀} [V_α]₀; the bases of Theorems 3.4–3.5 as printed; Remark 3 and the plane case [Del07, (3.3), 3.2–3.5, Remark 3]
- `CliffordAnalysis/CK/QuaternionicFueterBasis.lean` — a basis of the paravector monogenics in ℝ³ from Fueter polynomials
- `CliffordAnalysis/CK/RieszSystem.lean` — Riesz system, solid harmonics isomorphism
- `CliffordAnalysis/CK/ScalarMul.lean` — Scalar multiplication for polynomial CK extension
- `CliffordAnalysis/CK/Series.lean` — Finite polynomial Cauchy–Kovalevskaya series
- `CliffordAnalysis/CK/Sommen.lean` — Sommen's generalization of Fueter–Sce
- `CliffordAnalysis/CK/Symmetrized.lean` — symmetrized Fueter polynomial, special cases
- `CliffordAnalysis/CK/SymmetrizedGeneral.lean` — symmetrized Fueter polynomials monogenic, all α
- `CliffordAnalysis/CK/TimeCoefficient.lean` — Time coefficients of polynomial Cauchy–Kovalevskaya polynomials
- `CliffordAnalysis/CK/Uniqueness.lean` — Uniqueness of polynomial Cauchy–Kovalevskaya extension
- `ClassicalAnalysis/Gegenbauer/Basic.lean` — Gegenbauer recurrence, coefficients, differential equation
- `ClassicalAnalysis/Gegenbauer/Completeness.lean` — L² density, Hilbert basis, Legendre
- `ClassicalAnalysis/Gegenbauer/GeneratingFunction.lean` — generating function on the unit disc
- `ClassicalAnalysis/Gegenbauer/Orthogonality.lean` — weighted orthogonality and norms on [-1,1]
- `ClassicalAnalysis/Gegenbauer/Rodrigues.lean` — Rodrigues formula, Chebyshev case, BDS82 normalization
- `ClassicalAnalysis/Gegenbauer/UniformBound.lean` — `C_n^μ(cos θ) = ∑ aₖa_{n−k}e^{i(2k−n)θ}` with `aₖ = (μ)ₖ/k!` and the uniform bound `|C_n^μ(t)| ≤ C_n^μ(1)` on `[−1, 1]` for `μ > 0` [DLMF 18.5.11, 18.14.4]
- `ClassicalAnalysis/Gegenbauer/Homogenization.lean` — weighted homogenization of polynomials in `⟨u, x⟩` and `|u|²|x|²`, homogenized Gegenbauer sums `(|u||x|)ᵏC_k^λ(t)`, and `tᵏ/k!` expanded in the `C_j^μ`, for the zonal monogenics of [BDeSS03, §5]
- `ClassicalAnalysis/Gegenbauer/WeightedIntegral.lean` — the weighted integrals `∫_{−1}^{1} (1 − t²)^α C_k^λ(t) dt` [BDeSS10b, §4.3, pp. 8–9]: [GR, 7.311.3] through the terminating `₃F₂(−k, k + 2λ, α + 1; λ + 1/2, 2α + 2; 1)`, Watson's theorem in its terminating form, the closed form (4), the orthogonality used on p. 8, and the recurrence `(k + 2λ)tC_k^λ − (k + 1)C_{k+1}^λ = 2λ(1 − t²)C_{k−1}^{λ+1}`
- `CliffordAnalysis/Spherical/Restriction.lean` — spherical monogenics (cited for contrast)
- `CliffordAnalysis/Axial/CKFischerOrthogonality.lean` — Gaussian and sphere orthogonality of CK pieces
- `CliffordAnalysis/CKSmooth/Classical.lean` — Liouville, maximum modulus, mean value, removability
- `CliffordAnalysis/CKSmooth/Harmonic.lean` — smooth CK uniqueness, unique continuation
- `CliffordAnalysis/CKSmooth/ComplexPlane.lean` — for n = 1, Cl_{0,1} ≅ ℂ and the CK equation is the Cauchy–Riemann equation
- `CliffordAnalysis/CKSmooth/MonogenicSystemExamples.lean` — D(f₀ + ∑ eᵢfᵢ) in components; Cauchy–Riemann for n = m = 1; vector fields monogenic iff div = curl = 0 [BDS82, 8.3]
- `CliffordAnalysis/CKSmooth/Morera.lean` — Stokes' formula, Cauchy's and Morera's theorems on boxes in the (x₀, x) model
- `CliffordAnalysis/CKSmooth/MonogenicC1.lean` — C¹ solutions of (∂₀ + D)F = 0 on an open set are monogenic, by Stokes' formula and Morera
- `CliffordAnalysis/CKSmooth/Painleve.lean` — Painlevé's theorem across x₀ = 0 with boundary limits; the vertical limits do not suffice
- `CliffordAnalysis/CKSmooth/PlaneWave.lean` — monogenic plane waves from holomorphic functions of ⟨x, t⟩ + i x₀
- `CliffordAnalysis/CKSmooth/PlaneWaveCK.lean` — the CK extension of a plane wave f(⟨x, ω⟩), unique, and its series ∑ (−x₀ω)ᵏ/k! f⁽ᵏ⁾
- `CliffordAnalysis/CKSmooth/FourierKernelCK.lean` — the CK extensions of cos(r⟨x, ω⟩) and sin(r⟨x, ω⟩), explicitly: the Fourier kernel e^{i⟨x, t⟩} of DSS92, Example (3.2)
- `CliffordAnalysis/CKSmooth/PlaneWaveFunkHecke.lean` — plane-wave integrals against P_k are axial: λ_k(f₁) P_k(ξ) − λ_{k+1}(f₂) ξ P_k(ξ)
- `CliffordAnalysis/CKSmooth/PolyPlaneWave.lean` — the CK extension of xʲ P_k as a plane-wave integral, ∫ ωᵏ(x₀ + ⟨x, ω⟩ω)^{k+j} P_k(ω) dσ = CK(μ xʲ P_k) [Som88, Proposition 4]
- `CliffordAnalysis/CKSmooth/ExponentialPlaneWave.lean` — the exponential plane wave against P_k is c_k times the axially exponential function
- `CliffordAnalysis/CKSmooth/HermiteGenerating.lean` — the CK extension of e^{−|x|²/2} P_k is the Hermite generating function; Laguerre forms
- `CliffordAnalysis/CKSmooth/AxialUniqueness.lean` — the calculus in (t, r), r² = |x|², behind axial uniqueness
- `CliffordAnalysis/CKSmooth/FueterSceSlice.lean` — Δᵐ on slice functions α + ωβ in the radius, (n − 1)‼ ((1/r)∂_r)ᵐ α + ω (n − 1)‼ (∂_r(1/r))ᵐ β [DDG23, Lemma 4.1]
- `CliffordAnalysis/CKSmooth/AxialUniquenessDegree.lean` — an axial monogenic function (a + x b)Q of degree k is determined by a(x₀, 0) [DSS92, II.5.1.3]; Q = 1 [DDG23, Theorem 2.10]
- `CliffordAnalysis/CKSmooth/AxialUniquenessClifford.lean` — the same with Clifford-valued coefficient functions, ∑_S (a_S + x b_S) e_S
- `CliffordAnalysis/CKSmooth/AbelLemma.lean` — Abel's lemma: the CK extension of F(x)P_k(x), F a power series in x, as ∑ cₛ CK(xˢP_k), unique
- `CliffordAnalysis/CKSmooth/GeneralizedTaylorFunction.lean` — the generalized CK extension of A₀(x₀)P_k(x), ∑ cₛ (s!/P_k(s)) CK(xˢP_k), with Taylor coefficient A₀
- `CliffordAnalysis/CKSmooth/CKDerivative.lean` — directional derivatives of monogenic functions are monogenic; the CK extension commutes with ∂ⱼ
- `CliffordAnalysis/CKSmooth/AnalyticCKExtension.lean` — the CK extension of a convergent multiple power series, ∑_α V_α(x₀, x − c) a_α, unique; entire for entire data; of real-analytic data on an open set
- `CliffordAnalysis/CKSmooth/SphereCKExtension.lean` — the existence half of 28.4: a function analytic in the stereographic charts of S is the trace of a function monogenic on an annulus about S, through the hyperplane Cauchy–Kowalewski extension and Kelvin reflection [BDS82, 28.4–28.5]
- `CliffordAnalysis/CKSmooth/NormalNeighbourhood.lean` — the pyramid C_{m+1}(c, ρ) and x₀-normal neighbourhoods; the CK extension on one, unique there [BDS82, 14.1, 14.3–14.4]
- `CliffordAnalysis/CKSmooth/PyramidCKExtension.lean` — the CK extension on the pyramid C_{m+1}(c, 2^{−m/2}ρ) and on the maximal x₀-normal neighbourhood [BDS82, 14.2, 14.4]
- `CliffordAnalysis/CKSmooth/GeneralizedCKAxial.lean` — the generalized CK extension is axial with smooth Clifford-valued coefficients, and the only axial monogenic extension; double power series are analytic
- `CliffordAnalysis/CKSmooth/GeneralizedCKAxisSeries.lean` — the generalized CK extension as ∑ⱼ xʲ f₀⁽ʲ⁾(x₀)/P(j), the source's (2.8) expanded, for every real-analytic f₀; termwise derivatives of power series
- `CliffordAnalysis/CKSmooth/GeneralizedCKBessel.lean` — the Bessel closed form (2.8) of the generalized CK extension: J_ν by its series, GCK[f₀] through the Bessel operators in |x|∂₀, literally for exponentials [DDG23, Theorem 2.10]
- `CliffordAnalysis/CKSmooth/GeneralizedTaylorFunctionBessel.lean` — the Bessel forms of the generalized Taylor functions ∑ (A₀⁽ˡ⁾/P(l)) xˡ Pₖ and of the axially exponential functions Eₖ Q through J_{ν−1}, J_ν [DSS92, II.5.1, III.2.4]
- `CliffordAnalysis/CKSmooth/GeneralizedCKPlaneWave.lean` — the plane wave decomposition of the generalized CK extension, σ GCK[f₀] = ∫ f(x₀ + ⟨x, ω⟩ω) dσ, and for f₀ analytic at t₀ its exponential form σ GCK[f₀] = ∫ ∑ⱼ (⟨x, ω⟩ω)ʲ f₀⁽ʲ⁾(x₀)/j! dσ near (t₀, 0) [DDG23, Theorem 5.2]
- `CliffordAnalysis/CKSmooth/GeneralizedCKExtension.lean` — the generalized CK extension of a power series on the axis, ∑ₖ Q_k(x₀ − t₀, x) cₖ
- `CliffordAnalysis/CKSmooth/GeneralizedPowerPolynomial.lean` — the generalized powers at even integers are the polynomial CK extensions, CK(|x|^{2l} P_k) = (−1)ˡ CK(x^{2l} P_k) [DSS92, III.2.3, Remarks 2.3.2 (5)]
- `CliffordAnalysis/CKSmooth/GeneralizedPowerHomogeneous.lean` — the generalized powers are homogeneous: CK(|x|^γ P_k)(tx) = t^{γ+k} CK(|x|^γ P_k)(x), CK(x|x|^γ P_k)(tx) = t^{γ+k+1} CK(x|x|^γ P_k)(x), t > 0 [DSS92, III.2.3, Remarks 2.3.2 (2)]
- `CliffordAnalysis/CKSmooth/GeneralizedPower.lean` — the generalized powers: the CK extensions of |x|^α P_k, x|x|^α P_k and ω^α P_k, unique
- `CliffordAnalysis/CKSmooth/GeneralizedPowerSeries.lean` — CK((Ix)^α P_k) = exp(−x₀∂ₓ)(Ix)^α P_k = ∑ x₀ʲ/j! G_k(α)⋯G_k(α−j+1)(Ix)^{α−j} P_k on |x₀| < |x| [DSS92, (2.12)]
- `CliffordAnalysis/CKSmooth/PlaneWaveSeries.lean` — exp(x, t) = ∑ ζᵏ/k! and the geometric series ∑ ζᵏ as monogenic plane waves; plane waves are right monogenic too; plane-wave powers
- `CliffordAnalysis/CKSmooth/Quaternionic.lean` — for n = 2, Cl_{0,2} ≅ ℍ carries ∂₀ + D to the Fueter operator ∂₀ + i∂₁ + j∂₂
- `CliffordAnalysis/CKSmooth/SphericalCauchyRiemann.lean` — the spherical Cauchy–Riemann operator Γ* in the CK model: (0.18), (0.19), Γ* + Γ̃* = n [DSS92, II.0.1.4]
- `CliffordAnalysis/CKSmooth/ConjExpParts.lean` — the upper and lower parts E̊₂ = B̊e^{−|t|x₀}, E̊₁ = Åe^{|t|x₀} of the conjugate exponential, right entire [BDS82, 15.5]
- `CliffordAnalysis/CKSmooth/ElementaryMonogenic.lean` — the exponential function and its parts for n = 1 and n = 2 in closed form; |p|₀² for the plane wave [BDS82, 15.6.1–15.6.2, 15.7.2]
- `CliffordAnalysis/CKSmooth/GaussianCKExtension.lean` — the CK extensions exp(c zⱼ²) = ∑ (cᵏ/k!) zⱼ^{2k} of e^{c xⱼ²} and their CK product ∑ (cᵏ/k!) (z₁² + ⋯ + zₙ²)^{k⊙}, entire and unique [BDS82, 15.1]
- `CliffordAnalysis/CKSmooth/RadonKernel.lean` — the generalized Radon kernel P(x, t) = 1/(1 − p(x, t)) = (1 − ⟨x, t⟩ − x₀t)/((1 − ⟨x, t⟩)² + x₀²|t|²), monogenic off {x₀ = 0, ⟨x, t⟩ = 1}, = ∑ p(x, t)ᵏ near 0 [BDS82, 33.7]
- `CliffordAnalysis/CKSmooth/PlaneWavePolyMultiple.lean` — ∑ cₖ p(x, t)ᵏ as a multiple power series in x₀, …, xₙ converges absolutely in |x₀||t| + ∑ |xⱼ||tⱼ| < ρ [BDS82, 15.7.4 (ii)]
- `CliffordAnalysis/CKSmooth/PlaneWavePolyOptimal.lean` — both regions of 15.7.4 are optimal: for (1 − ζ/ρ)⁻¹ divergence outside each [BDS82, 15.7.5]; the domains |x₀||R| + ∑ |xⱼ|Rⱼ < 1 are optimal for absolute convergence, by the Radon kernel [BDS82, 33.6]
- `CliffordAnalysis/CKSmooth/PlaneWaveRegions.lean` — the regions of 15.7.4 as a cylinder (a disc times the axis) and a pyramid (a cross-polytope), exact regions of convergence, and p(x, t)ᵏ = p(x, t)^{k⊙} [BDS82, 15.7]
- `CliffordAnalysis/CKSmooth/RadonDomainsOptimal.lean` — Π(R), Π̃(R) and Π*(R) are optimal for absolute convergence [BDS82, 33.15]
- `CliffordAnalysis/CKSmooth/RadonOptimalCKExtension.lean` — the optimal CK extension on Π̃(R): monogenic, unique, absolutely convergent Taylor series, Π̃(R) optimal [BDS82, 33.16]
- `CliffordAnalysis/CKSmooth/PlaneWavePolySeries.lean` — series ∑ cₖ p(x, t)ᵏ converge normally, uniformly on compacts of ⟨x, t⟩² + x₀²|t|² < ρ² [BDS82, 15.7.4 (i)]
- `CliffordAnalysis/CKSmooth/Exponential.lean` — the exponential E(t, x), the CK extension of ∏ⱼ exp(tⱼ xⱼ eⱼ)
- `CliffordAnalysis/CKSmooth/Identification.lean` — CK model identified with Cl_{0,n+1}
- `CliffordAnalysis/CKSmooth/Taylor.lean` — Taylor terms as Fueter polynomial sums; the Taylor series of a solution of (∂₀ + D)F = 0 converges on every ball in the domain, normally on smaller balls, so uniformly on compact subsets, and on ℝ^{n+1} for an entire solution [BDS84, Theorem 1]
- `CliffordAnalysis/CKSmooth/TaylorSpatial.lean` — Taylor terms in the spatial derivatives, T_k = ∑_l V_l ∂_l F(a); identity theorem from one point [BDS82, 11.2.5, 11.3.4, 11.3.9]
- `CliffordAnalysis/IndependentProofs/GegenbauerValueAtOne.lean` — C_k^μ(1) from generating function
- `CliffordAnalysis/IndependentProofs/Polarization/DiracExpansion.lean` — monogenicity of V_α by pair contexts
- `CliffordAnalysis/IndependentProofs/Polarization/FueterContextMultiplicity.lean` — Duplicate-freeness of position-labelled pair contexts
- `CliffordAnalysis/IndependentProofs/Polarization/FueterContextRelabel.lean` — Relabelling Fueter pair contexts
- `CliffordAnalysis/IndependentProofs/Polarization/FueterContextSwapMembership.lean` — Swap closure of the permutation-context list
- `CliffordAnalysis/IndependentProofs/Polarization/FueterPairContexts.lean` — Pair contexts for general Fueter words
- `CliffordAnalysis/IndependentProofs/Polarization/FueterPairPrelude.lean` — The Fueter pair obstruction
- `CliffordAnalysis/IndependentProofs/Polarization/FueterPermutationReindex.lean` — reindex symmetrized sum to Equiv.Perm
- `CliffordAnalysis/IndependentProofs/Polarization/FueterPowerSum.lean` — power-sum expansion for Fueter variables
- `CliffordAnalysis/IndependentProofs/Polarization/InclusionExclusion.lean` — alternating superset cancellation to surjective words
- `CliffordAnalysis/IndependentProofs/Polarization/Monogenicity.lean` — monogenicity of V_α by polarization
- `CliffordAnalysis/Examples/AmbientProduct.lean` — Worked example: the ambient product does not preserve CK-monogenicity
- `CliffordAnalysis/Examples/ConjugateDirac.lean` — `Δ_{n+1}` is not the zero map, and `D̄ ≠ D`
- `CliffordAnalysis/Examples/Fueter.lean` — Worked examples: Fueter variables and the CK/Fueter product
- `CliffordAnalysis/Examples/FueterSce.lean` — non-vacuity example for Fueter–Sce
- `CliffordAnalysis/Examples/Sommen.lean` — explicit Sommen example, n = 3

</details>

#### Polynomial Cauchy–Kovalevskaya extension

The `CliffordAnalysis/CK/` layer introduces a distinguished variable and develops a finite polynomial version of the Cauchy–Kovalevskaya extension.

The construction includes:

- coordinate splitting and the CK Dirac operator;
- powers of the distinguished variable;
- the finite CK series and its telescoping identity;
- boundary evaluation;
- termination of sufficiently high polynomial Dirac iterates (in the polynomial layer,
  `Polynomial/DiracTermination.lean`);
- the canonical finite extension `ckExtension`;
- proof that `ckExtension` satisfies the CK Dirac equation;
- distinguished-variable coefficient extraction;
- the coefficient recurrence forced by the CK equation;
- uniqueness from prescribed boundary data.

The final uniqueness theorem is `CliffordAnalysis.ckExtension_unique`: every polynomial solution of the CK equation with boundary value `f` is equal to `ckExtension f`.

Uniqueness also holds among smooth solutions: a smooth function with `(∂₀+D)F = 0` on a connected open set, equal to the realized polynomial `f` on an open piece of `{x₀ = 0}`, is the realized `ckExtension f` there [DSS92, II.0.2.4, Remark (2), p. 152] (`CliffordAnalysis.eqOn_ckRealize_ckExtension`, `CliffordAnalysis/CKSmooth/Harmonic.lean`, `n ≥ 1`). Read on `ℝ^{n+1}`, the coordinates of such a function are harmonic (`CliffordAnalysis.harmonicOnNhd_ckCoordinates_comp`), two solutions agreeing with their `x₀`-derivatives on a hyperplane piece agree (`CliffordAnalysis.eqOn_of_smoothCKMonogenicOnNhd`), and two solutions agreeing near a point agree (`CliffordAnalysis.eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq`). Weierstrass' theorem holds in this model, [DSS92, II.0.2.2, Theorem 2 (i), p. 149] in the source's own `ℝ^{m+1}` setting: a locally uniform limit of smooth solutions is a smooth solution, with all derivatives converging (`CliffordAnalysis.smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn`, `CliffordAnalysis.tendstoLocallyUniformlyOn_iteratedDirDeriv_smoothCKMonogenicOnNhd`), and so for series [DSS92, II.0.2.2, Corollary 1, p. 149] (`CliffordAnalysis.smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn_sum`); solutions are real analytic (`CliffordAnalysis.analyticOnNhd_ckCoordinates`), and an entire solution of polynomial growth is the CK extension of a polynomial (`CliffordAnalysis.exists_eq_ckRealize_ckExtension_of_growth`), one with a limit at infinity is constant [BDS82, 12.3.12, p. 99] (`CliffordAnalysis.eq_const_of_smoothCKMonogenicOnNhd_univ_of_tendsto`), and a solution with all derivatives zero at a point of a connected domain vanishes there (`CliffordAnalysis.eqOn_zero_of_iteratedFDeriv_eq_zero_of_smoothCKMonogenicOnNhd`); an entire solution of growth `o(|y|^{k+1})` is its Taylor polynomial of degree `k` (`CliffordAnalysis.eq_sum_iteratedFDeriv_of_smoothCKMonogenicOnNhd_univ_of_isLittleO`), and a bounded solution off a point is constant (`CliffordAnalysis.eq_const_of_smoothCKMonogenicOnNhd_compl_singleton`), with the interior estimates for all derivatives and the Taylor expansion on balls (`CliffordAnalysis.abs_iteratedDirDeriv_ckCoordinates_le`, `CliffordAnalysis.hasSum_iteratedDirDeriv_ckCoordinates`). So do Liouville's theorems, bounded and of polynomial growth, the maximum modulus theorem, the mean-value property on spheres and the removable singularity theorem [BDS82, 12.3.9, p. 98], and the maximum modulus theorem on bounded sets [BDS82, 9.10, p. 57] (`CliffordAnalysis.sum_sq_le_of_forall_frontier_sum_sq_le_of_smoothCKMonogenicOnNhd`, `CliffordAnalysis.ckCoordinates_eq_inv_smul_integral`, `CliffordAnalysis.exists_update_smoothCKMonogenicOnNhd_of_bounded`, `CliffordAnalysis.eq_const_of_smoothCKMonogenicOnNhd_univ`, `CliffordAnalysis.eq_sum_iteratedFDeriv_of_smoothCKMonogenicOnNhd_univ`, `CliffordAnalysis.eqOn_of_isMaxOn_sum_sq_of_smoothCKMonogenicOnNhd`, `CliffordAnalysis/CKSmooth/Classical.lean`). The Taylor terms `q ↦ DᵏF(p₀)(q,…,q)` of a solution are CK-monogenic, the CK extensions of their values on `x₀ = 0`, hence sums `∑_{|α|=k}V_{α}a_α` of the classical Fueter polynomials, and `F(p₀+q) = ∑ₖDᵏF(p₀)(q,…,q)/k!` on every ball about `p₀` in the domain [BDS82, 11.3.4, p. 73] (`CliffordAnalysis.smoothCKMonogenicOnNhd_ckTaylorTerm`, `CliffordAnalysis.exists_ckTaylorTerm_eq_sum_ckFueterPolynomial`, `CliffordAnalysis.hasSum_ckTaylorTerm_of_ball_subset`, `CliffordAnalysis/CKSmooth/Taylor.lean`). The coefficients are the spatial derivatives, `DᵏF(a)(q,…,q) = ∑_{l∈{1..n}ᵏ}Vₗ(q) ∂ₗF(a)`, and a solution on a connected open set vanishing with all its spatial derivatives at one point vanishes [BDS82, 11.2.5, 11.3.9, pp. 69–77] (`CliffordAnalysis.ckTaylorTerm_eq_sum_ckSpatialIteratedDeriv`, `CliffordAnalysis.eqOn_zero_iff_exists_ckSpatialIteratedDeriv`, `CliffordAnalysis/CKSmooth/TaylorSpatial.lean`). For `n = 1` the model is complex analysis
[DSS92, II.1.13, pp. 224–226]: `Cl_{0,1} ≅ ℂ` by `e₁ ↦ i`, and a function with
differentiable coordinates satisfies `(∂₀+e₁∂₁)F = 0` exactly where `F`, read in
`ℂ`, is complex differentiable in `x₀+ix₁` (`CliffordAnalysis.cliffordComplexHom_bijective`,
`CliffordAnalysis.smoothCKDirac_eq_zero_iff_differentiableAt`,
`CliffordAnalysis.smoothCKDirac_eq_zero_of_differentiableAt`, `CliffordAnalysis/CKSmooth/ComplexPlane.lean`).
In this model the flux through a box is `∫_{∂I}dσ F` with `dσ = n₀+∑ⱼeⱼnⱼ`
[DSS92, II.0.2.1, p. 144]; under the `e₀` identification it is `e₀` times the flux of [BDS82, 9.4]
(`CliffordAnalysis.boxFlux_ckIdentificationCoordinates`), so Cauchy's theorem [DSS92, II.0.2.1, Corollary 2, p. 145]
and Morera's theorem [DSS92, II.0.2.3, Theorem 1, p. 150] hold, `n ≥ 1` (`CliffordAnalysis.ckBoxFlux_eq_zero`,
`CliffordAnalysis.smoothCKMonogenicOnNhd_iff_ckBoxFlux_eq_zero`, `CliffordAnalysis/CKSmooth/Morera.lean`), and so does
Stokes' formula `∫_{∂I}g dσ f = ∫_{I}((g∂)f+g(∂f))`, `∂ = ∂₀+D`
[DSS92, II.0.2.1, Theorem, p. 144], with Cauchy's theorem for `g` right and `f` left monogenic [DSS92, II.0.2.1,
Corollary 1, p. 145] (`CliffordAnalysis.ckBoxFluxMul_eq_integral`, `CliffordAnalysis.ckBoxFluxMul_eq_zero`).
Painlevé's theorem holds in this model across `x₀ = 0`, `n ≥ 1`, for `F` continuous, or with `F(q) → F(p)` as
`q → p` off the hyperplane [DSS92, II.0.2.3, Theorem 2, p. 150]
(`CliffordAnalysis.smoothCKMonogenicOnNhd_of_continuousOn_diff_hyperplane`,
`CliffordAnalysis.smoothCKMonogenicOnNhd_of_tendsto_diff_hyperplane`, `CliffordAnalysis/CKSmooth/Painleve.lean`), [BDS82, 10.6]
through the `e₀` identification; the vertical limits `lim_{x₀→0±}F(x₀,x)` of the source do not suffice:
`e^{−1/w⁴}` has continuous vertical limits on `x₀ = 0` and is unbounded along `x₀ = x₁`
(`CliffordAnalysis.exists_tendsto_vertical_not_smoothCKMonogenic`).
In every dimension a holomorphic `f = f₁+if₂` gives the monogenic plane wave `f₁−tf₂` at
`⟨x,t⟩+ix₀`, `|t| = 1` [DSS92, III.4.1, (4.2), p. 337]
(`CliffordAnalysis.smoothCKDirac_monogenicPlaneWave`, `CliffordAnalysis/CKSmooth/PlaneWave.lean`),
and for `f` entire the plane-wave integrals `∫ψ_ω(f(⟨x,ω⟩+ix₀))h(ω) dσ(ω)`,
`h` continuous, are monogenic [DSS92, III.4.1, (4.5), p. 338]
(`CliffordAnalysis.smoothCKDirac_planeWaveIntegral`), and for `f` holomorphic on an open `D` wherever the plane-wave points stay in `D`
(`CliffordAnalysis.smoothCKMonogenicOnNhd_planeWaveIntegral`, `CliffordAnalysis/GeneralizedPower/PlaneWaveGlobal.lean`), so the generalized power plane-wave integrals
`∫ψ_ω((⟨x,ω⟩+ix₀)ᵅ)Pₖ(ω) dσ(ω)` are monogenic on both half spaces, for real `α` the
source's `C_α^±(Pₖ)` [DSS92, III.4.3, (4.8), p. 341] (`CliffordAnalysis.smoothCKMonogenicOnNhd_planeWaveIntegral_cpow`), and on `x₀ = 0`, for `α > 0`, they are
`rᵅ(λₖ(Re tᵅ)Pₖ(ξ)−λ_{k+1}(Im tᵅ)ξPₖ(ξ))` at `x = rξ` [DSS92, III.4.3, (4.9), p. 341]
(`CliffordAnalysis.sphereIntegral_planeWave_cpow_mul_sphereRestrict`, `CliffordAnalysis/GeneralizedPower/PlaneWave.lean`), so on `{0 < x₀ < |x|}`, `n ≥ 2`,
they are the generalized powers `λₖ(Re tᵅ) CK(|x|^{α−k}Pₖ)−λ_{k+1}(Im tᵅ) CK(x|x|^{α−k−1}Pₖ)`
[DSS92, III.4.3, (4.11), p. 341], since `zᵅ` is continuous on the closed upper half plane and Painlevé's theorem joins the difference to `0`
across `x₀ = 0`, and against `ωPₖ(ω)` they are `λ_{k+1}(Re tᵅ) CK(x|x|^{α−k−1}Pₖ)+λₖ(Im tᵅ) CK(|x|^{α−k}Pₖ)`
(`CliffordAnalysis.eqOn_planeWaveIntegral_cpow_generalizedPower`, `CliffordAnalysis.eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower`,
`CliffordAnalysis/GeneralizedPower/PlaneWaveCK.lean`); on `{−|x| < x₀ < 0}`, where the principal power continues by its lower boundary values
`conj(tᵅ)`, the sign of the imaginary constant flips, `λₖ(Re tᵅ) CK(|x|^{α−k}Pₖ)+λ_{k+1}(Im tᵅ) CK(x|x|^{α−k−1}Pₖ)`,
the lower signs of (4.11), and against `ωPₖ` `λ_{k+1}(Re tᵅ) CK(x|x|^{α−k−1}Pₖ)−λₖ(Im tᵅ) CK(|x|^{α−k}Pₖ)`
(`CliffordAnalysis.eqOn_planeWaveIntegral_cpow_generalizedPower_neg`, `CliffordAnalysis.eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_neg`,
`CliffordAnalysis/GeneralizedPower/PlaneWaveLower.lean`); with the continuations of the generalized powers off the axis, both forms hold on the whole half spaces
`{±x₀ > 0, x ≠ 0}` (`CliffordAnalysis.eqOn_planeWaveIntegral_cpow_halfSpace_pos`, `CliffordAnalysis/GeneralizedPower/PlaneWaveHalfSpace.lean`). Comparing coefficients in Sommen's recurrences below, the two being independent for
`Pₖ ≠ 0`, gives the recurrences of the constants [DSS92, III.4.3, Corollary 4.3.4, p. 344; Som88, Corollary 1, p. 108], `(α+1)λ_{k+1}(Re tᵅ) = (α+1−k)λₖ(Re t^{α+1})`,
`(α+1)λₖ(Im tᵅ) = (n+k+α)λ_{k+1}(Im t^{α+1})`, `(α+1)λₖ(Re tᵅ) = (n+k+α)λ_{k+1}(Re t^{α+1})` and
`(α+1)λ_{k+1}(Im tᵅ) = (α+1−k)λₖ(Im t^{α+1})` for `α > 0`, `n ≥ 2` (`CliffordAnalysis.funkHecke_cpow_recurrence_re_succ`,
`CliffordAnalysis.funkHecke_cpow_recurrence_re`, `CliffordAnalysis/GeneralizedPower/PlaneWaveRecurrence.lean`), and with the Beta integrals
`λ₀(Re tᵝ) = σ(1+cos πβ) Γ((β+1)/2)Γ((n−1)/2)/(2Γ((β+n)/2))` and
`λ₁(Im tᵝ) = −σ sin πβ Γ(β/2+1)Γ((n−1)/2)/(2Γ((β+n+1)/2))`, `σ = σ(S^{n−2})`, `n ≥ 2`, the
closed forms of all of them [DSS92, III.4.3, p. 344, (4.17); Som88, p. 109] (`CliffordAnalysis.funkHeckeCoefficient_re_cpow_closedForm`,
`CliffordAnalysis.funkHeckeCoefficient_im_cpow_closedForm`, `CliffordAnalysis/GeneralizedPower/PlaneWaveConstants.lean`), by Legendre's duplication formula
Sommen's Gamma quotients `λₖ(Re tᵅ) = σ((1+cos π(α−k))/2^{k+1})(Γ(α+1)Γ((α−k+1)/2)Γ((n−1)/2)/(Γ(α−k+1)Γ((α+k+n)/2)))`
and its `Sₖ` companion for `α > k−1`, and, by the reflection formula, Sommen's ratio `σ(η+1)λ_{k+1}(Im tᵅ) = σ(η)λₖ(Re tᵅ)`, `η = α+k+n−1`,
for `k−1 < α < k` [DSS92, (4.15)] (`CliffordAnalysis.funkHeckeCoefficient_re_cpow_eq_Gamma`, `CliffordAnalysis.funkHeckeCoefficient_im_cpow_eq_Gamma`, `CliffordAnalysis.betaHalf_mul_funkHeckeCoefficient_im_cpow`,
`CliffordAnalysis/GeneralizedPower/PlaneWaveGamma.lean`). So the two combinations are proportional, and for `n ≥ 2`, `k−1 < α < k`, the plane-wave
integrals are the Cauchy type integrals, `C_α(Pₖ) = ±λₖ(Re tᵅ)/σ(η+1)·∫₀^{∞}t^{η}Eₖ(x₀±t,x) dt`, `η = α+k+n−1`, on the
whole half spaces `±x₀ > 0` [Som88, Theorem 1, p. 107; DSS92, III.4.3, Theorem 4.3.1] (`CliffordAnalysis.planeWaveIntegral_cpow_eq_generalizedPowerIntegral`,
`CliffordAnalysis.planeWaveIntegral_cpow_eq_generalizedPowerIntegralNeg`, `CliffordAnalysis/GeneralizedPower/PlaneWaveCauchyType.lean`). All of this holds for every
real `α > −1`, the source's range: the Funk–Hecke formula extends to profiles integrable against the image measure, which gives (4.9) for
`α > −1` (`CliffordAnalysis.integral_comp_inner_mul_sphericalHarmonic_of_integrable`, `CliffordAnalysis/FunctionTheory/FunkHeckeIntegrable.lean`), and for
`−1 < α ≤ 0` the continuity up to `x₀ = 0` comes from dominated convergence of the Funk–Hecke constants (`CliffordAnalysis.eqOn_planeWaveIntegral_cpow_generalizedPower_of_neg_one_lt`,
`CliffordAnalysis/GeneralizedPower/PlaneWaveNegative.lean`, `CliffordAnalysis/GeneralizedPower/PlaneWaveNegativeLower.lean`), so the integrals take their values on `x₀ = 0` as
boundary values, from below those of `|s|ᵅe^{−iπα}` (`CliffordAnalysis.tendsto_planeWaveIntegral_cpow_nhdsGT`,
`CliffordAnalysis.tendsto_planeWaveIntegral_cpow_nhdsLT`, `CliffordAnalysis/GeneralizedPower/PlaneWaveBoundaryValue.lean`); the recurrences, closed forms and Gamma quotients follow
(`CliffordAnalysis/GeneralizedPower/PlaneWaveConstantsNegative.lean`), the Cauchy type form in every window `k−1 < α < k`, `α > −1` (`CliffordAnalysis/GeneralizedPower/PlaneWaveCauchyTypeNegative.lean`),
and for `−1 < α < 0` and every `k` Theorem 4.3.1 as stated, Sommen's ratio there coming from an identity of Gamma values with positive arguments
(`CliffordAnalysis.planeWaveIntegral_cpow_eq_generalizedPowerIntegral_of_neg`, `CliffordAnalysis/GeneralizedPower/SommenRatioNegative.lean`). At natural exponents the imaginary
constants vanish and the integrals are entire, so on all of `ℝ^{n+1}` `∫ψ_ω((⟨x,ω⟩+ix₀)^{k+2s})Pₖ dσ = (−1)ˢλₖ(t^{k+2s}) CK(x^{2s}Pₖ)`,
`∫ψ_ω((⟨x,ω⟩+ix₀)^{k+2s+1}) ωPₖ dσ = (−1)ˢλ_{k+1}(t^{k+2s+1}) CK(x^{2s+1}Pₖ)`, and the integral of the `j`-th power against
`Pₖ` vanishes for `0 < j < k` and for `k+j` odd, the Funk–Hecke constants having the parity of `k` [DSS92, III.4.3, Lemma 4.3.5, Theorem 4.3.6, pp. 345–346] (`CliffordAnalysis.planeWaveIntegral_pow_add_two_mul`,
`CliffordAnalysis.planeWaveIntegral_pow_sphereMulWeight_add_two_mul`, `CliffordAnalysis.planeWaveIntegral_pow_eq_zero_of_lt`, `CliffordAnalysis.planeWaveIntegral_pow_eq_zero_of_odd`,
`CliffordAnalysis/GeneralizedPower/PlaneWaveInteger.lean`). At the negative integers the constants are the values of entire functions,
`λⱼ(Re tᵅ) = σ cos(π(α−j)/2)Kⱼ(α)`, `λⱼ(Im tᵅ) = σ sin(π(α−j)/2)Kⱼ(α)` with
`Kⱼ(α) = π2^{−j}(α−j+1)⋯α Γ((n−1)/2)/(Γ((j+1−α)/2)Γ((α+j+n)/2))`, vanishing as Lemma 4.3.7 says
(`CliffordAnalysis.planeWaveConst_neg_natCast_of_odd`, `CliffordAnalysis/GeneralizedPower/PlaneWaveConstantsEntire.lean`); (4.11) holds for every real `α`, the
integrals and the generalized powers being continuous in `α`, and at `α = −ℓ`, `−ℓ−1`, `ℓ = k+n+2s`, it gives Theorem 4.3.8 on the half spaces,
with generalized powers monogenic off the origin [DSS92, III.4.3, Theorem 4.3.8, pp. 346–347] (`CliffordAnalysis.planeWaveIntegral_zpow_neg_eq`,
`CliffordAnalysis.planeWaveIntegral_zpow_neg_succ_sphereMulWeight_eq`, `CliffordAnalysis/GeneralizedPower/PlaneWaveNegativeInteger.lean`). At `k = s = 0` this is
the plane wave decomposition of the Cauchy kernel, `E(x)/A_{n+1} = ±(−1)^{n/2}((n−1)!/(2(2π)ⁿ))∫ψ_ω((⟨x,ω⟩+ix₀)^{−n}) dσ(ω)`
on `±x₀ > 0` for `n` even, and with the weight `ω` and the sign `(−1)^{(n+1)/2}` for `n` odd [DSS92, III.4.3, Theorem 4.3.9, p. 347]
(`CliffordAnalysis.inv_smul_ckCauchyKernel_eq_planeWaveIntegral`, `CliffordAnalysis/GeneralizedPower/CauchyKernelPlaneWaveNegative.lean`); under the integral
`∂₀∫ψ_ω(f)h dσ = ∫ψ_ω(if′)h dσ` and `D∫ψ_ω(f)h dσ = ∫ψ_ω(−if′)h dσ`, Sommen's `Dp^{α+1} = (α+1) t pᵅ`
[Som88, Theorem 2, p. 108] (`CliffordAnalysis.smoothCKTimeDerivative_planeWaveIntegral`, `CliffordAnalysis.smoothCKSpatialDirac_planeWaveIntegral`), and his
recurrences `DC^±_{α+1} = (α+1)S^±_α`, `DS^±_{α+1} = −(α+1)C^±_α` for real `α` (`CliffordAnalysis.smoothCKSpatialDirac_planeWaveIntegral_cpow`,
`CliffordAnalysis.smoothCKSpatialDirac_planeWaveIntegral_cpow_sphereMulWeight`). For `f` holomorphic on an open `D` the plane wave is monogenic
where `⟨x,ω⟩+ix₀ ∈ D`, and if `f` is real on the real axis it is **the CK extension of the plane wave**
`f(⟨x,ω⟩)`, the only monogenic function with these values on `x₀ = 0` on a connected open set, with the
source's series `∑ₖ(−x₀ω)ᵏ/k! f^{(k)}(⟨x,ω⟩)` [DSS92, II.0.2.4, Example (3), pp. 153–154]
(`CliffordAnalysis.eqOn_monogenicPlaneWave`, `CliffordAnalysis.hasSum_monogenicPlaneWave`,
`CliffordAnalysis/CKSmooth/PlaneWaveCK.lean`). With `f = cos` this gives the cosine plane wave
`cosh(x₀) cos ⟨x,t⟩+sinh(x₀) sin ⟨x,t⟩ t`, the CK extension of `cos ⟨x,t⟩`
[DSS92, III.4.2, (4.6), p. 339] (`CliffordAnalysis.smoothCKDirac_cosPlaneWave`); with `f = cos(r ·)` and `f = sin(r ·)`, the CK
extensions of `cos(r⟨x,ω⟩)` and `sin(r⟨x,ω⟩)` are `cos(r⟨x,ω⟩) cosh(rx₀)+sin(r⟨x,ω⟩) sinh(rx₀) ω`
and `sin(r⟨x,ω⟩) cosh(rx₀)−cos(r⟨x,ω⟩) sinh(rx₀) ω`, the real and imaginary parts of the source's extension
`e^{i⟨x,t⟩}(cosh(x₀|t|)−i t/|t| sinh(x₀|t|))` of the Fourier kernel, `t = rω` [DSS92, II.0.2.4, Example (3.2), p. 154]
(`CliffordAnalysis.eqOn_planeWaveCos`, `CliffordAnalysis.eqOn_planeWaveSin`, `CliffordAnalysis/CKSmooth/FourierKernelCK.lean`). With `f = exp` and any direction
`t ≠ 0` it gives the monogenic exponential, the CK extension of `e^{⟨x,t⟩}`, with
`exp(p+q) = exp(p) exp(q)`, `exp(0) = 1`, no zeros and period `2π/|t|` in `x₀`; for `t = (1,…,1)` it is the `exp(x)` of
[BDS82, 15.2, pp. 116–117] (`CliffordAnalysis.expPlaneWave`, `CliffordAnalysis.smoothCKDirac_expPlaneWave`,
`CliffordAnalysis.expPlaneWave_add`, `CliffordAnalysis.isUnit_expPlaneWave`, `CliffordAnalysis.expPlaneWave_add_period`).
In the variable `ζ = ⟨x,t⟩−x₀t` it is the power series
`exp(x,t) = ∑ₖζᵏ/k! = e^{⟨x,t⟩}(cos(x₀|t|)−sin(x₀|t|) t/|t|)` [BDS82, 15.7.6, p. 131], and
the geometric series `∑ₖζᵏ` converges for `⟨x,t⟩²+x₀²|t|² < 1` to
`(1−ζ)⁻¹ = ((1−⟨x,t⟩)−x₀t)/((1−⟨x,t⟩)²+x₀²|t|²)`, monogenic off
`{x₀ = 0, ⟨x,t⟩ = 1}` [BDS82, 15.7.7, pp. 131–132] (`CliffordAnalysis.hasSum_expPlaneWave`,
`CliffordAnalysis.expPlaneWave_eq`, `CliffordAnalysis.hasSum_geomPlaneWave`, `CliffordAnalysis.geomPlaneWave_eq`,
`CliffordAnalysis.smoothCKDirac_geomPlaneWave`, `CliffordAnalysis/CKSmooth/PlaneWaveSeries.lean`). Plane waves are
**right monogenic** as well [Som88, §1, p. 104], their values being fixed by reversion, so both series are
(`CliffordAnalysis.smoothCKRightDirac_monogenicPlaneWave`, `CliffordAnalysis.smoothCKRightDirac_expPlaneWave`,
`CliffordAnalysis.smoothCKRightDirac_geomPlaneWave`), and so are the plane-wave powers
`pᵅ_θ = ψᵤ(e^{iαθ}(e^{−iθ}w)ᵅ)` off their cut, which are `ζᵏ` for `α = k ∈ ℕ`
[Som88, §1, p. 105] (`CliffordAnalysis.smoothCKDirac_planeWavePow`, `CliffordAnalysis.planeWavePow_natCast`). Against a
spherical monogenic the plane-wave integral is axial: at `x = rξ`,
`∫ψ_ω(f(r⟨ξ,ω⟩+ix₀))Pₖ(ω) dσ = λₖ(f₁)Pₖ(ξ)−λ_{k+1}(f₂) ξPₖ(ξ)` with the
Funk–Hecke constants of `f₁+if₂ = f(r·+ix₀)` [DSS92, III.4.1, p. 338]
(`CliffordAnalysis.sphereIntegral_planeWave_mul_sphereRestrict`, `CliffordAnalysis/CKSmooth/PlaneWaveFunkHecke.lean`).
For the exponential this axial function is the **axially exponential function** [DSS92, III.4.2, pp. 339–340]: for
`Pₖ ∈ 𝓜ₖ`, `n ≥ 1`,
`∫ψ_{ω}((−i)ᵏe^{−i(⟨x,ω⟩+ix₀)})Pₖ(ω) dσ(ω) = cₖ e^{x₀}(α(|x|²)−2x α′(|x|²))Pₖ(x)`
with `cₖ = (−1)ᵏλₖ(tᵏ)/k!` (`CliffordAnalysis.planeWaveIntegral_exp_eq_smul_axialExponential`,
`CliffordAnalysis/CKSmooth/ExponentialPlaneWave.lean`). No Bessel function is computed: both sides are `e^{x₀}` times
a power series in `x`, the moments `∫⟨x,ω⟩ᵇω^{b+k}Pₖ(ω) dσ` vanish for `b < k` and are
`μ_{k+j}xʲPₖ` by Funk–Hecke (`CliffordAnalysis.expPlaneWaveMoment_eq`), and the monogenicity of the polynomial plane
waves `ωᵏ(x₀+⟨x,ω⟩ω)ᵇ` gives the recursion of the coefficients of `α`
(`CliffordAnalysis.expPlaneWaveCoeff_succ_smul`, `CliffordAnalysis.expPlaneWaveCoeff_div_factorial`). The weight
`(−i)ᵏ ↦ ωᵏ` keeps odd `k` from integrating to `0`. The source's `ℰ_±` have the wrong sign in
the exponent ([Errors found in the sources](#errors-found-in-the-sources)).
If `D²f = a²f`, `a ≠ 0`, then `cosh(ax₀)f−sinh(ax₀)/a Df` is monogenic
(`CliffordAnalysis.smoothCKDirac_cosh_sub_sinh`); the ordered product `K(x) = ∏ⱼ exp(tⱼxⱼeⱼ)`,
`exp(tⱼxⱼeⱼ) = cos(tⱼxⱼ)+sin(tⱼxⱼ)eⱼ = ∑ₖ(tⱼxⱼ)ᵏeⱼᵏ/k!` [BDS82, 15.3, p. 118]
(`CliffordAnalysis.hasSum_cliffordExpFactor`), has `ΔK = −|t|²K`, so for `t ≠ 0` the exponential function
`E(t,x) = cosh(|t|x₀)K(x)−sinh(|t|x₀)/|t| DK(x)` of [BDS82, 15.4, pp. 119–123] is monogenic and restricts to `K`
on `x₀ = 0` (`CliffordAnalysis.cliffordExp`, `CliffordAnalysis.smoothCKDirac_cliffordExp`,
`CliffordAnalysis.cliffordExp_zero_fst`, `CliffordAnalysis/CKSmooth/Exponential.lean`); its lower and upper parts
`E₁ = −½(K−DK/|t|)e^{|t|x₀}` and `E₂ = ½(K+DK/|t|)e^{−|t|x₀}` are entire, with `E = E₂−E₁`
(`CliffordAnalysis.cliffordExp_eq_sub`, `CliffordAnalysis.smoothCKDirac_cliffordExpLower`, `CliffordAnalysis.smoothCKDirac_cliffordExpUpper`).
Through the entire functions `C(z) = ∑zᵏ/(2k)!`, `S(z) = ∑zᵏ/(2k+1)!` of `z = |t|²x₀²`, `E(t,x) = C(z)K−x₀S(z)DK` is smooth in
`(x,t)` jointly and monogenic in `x` for every `t`, so **the generalized Fourier transform** `Fφ(x) = ∫_{ℝⁿ}E(t,x)φ(t) dt` of a
continuous `φ` with compact support is monogenic on all of `ℝ^{n+1}` and the only monogenic function with its values on
`x₀ = 0` [BDS82, 30.8, p. 248] (`CliffordAnalysis.contDiff_cliffordExp`, `CliffordAnalysis.smoothCKMonogenicOnNhd_cliffordFourier`,
`CliffordAnalysis.eq_cliffordFourier`, `CliffordAnalysis/Transform/Fourier.lean`). As `‖E(t,x)‖ ≤ Ce^{|t||x₀|}`, for `φ` supported in
`|t| ≤ R` it grows like `‖Fφ(x)‖ ≤ Ce^{R|x₀|}` [BDS82, 30.9, pp. 248–249] (`CliffordAnalysis.norm_cliffordExp_le`,
`CliffordAnalysis.exists_norm_cliffordFourier_le`). In one variable, for `e² = −1`, the hypercomplex transform
`Fₑφ(x) = ∫exp(txe)φ(t) dt`, `exp(se) = cos s+e sin s`, is inverted by `φ(t) = (2π)⁻¹∫exp(−txe)Fₑφ(x) dx` [BDS82, 30.3, p. 246],
from mathlib's Fourier inversion through the cosine and sine transforms (`CliffordAnalysis.lineFourier_inversion`,
`CliffordAnalysis.cos_sin_inversion_vector`, `CliffordAnalysis/Transform/FourierInversion.lean`). The transform
`Fφ(x) = ∫exp(t₁x₁e₁)⋯exp(tₙxₙeₙ)φ(t) dt` on `ℝⁿ` obeys the **calculation rules** of [BDS82, 30.7, pp. 247–248],
with the reflections `Sⱼ` in `xⱼ`: `F(∂_{tᵢ}φ) = −xᵢeᵢS₁⋯S_{i−1}Fφ`, `F(eᵢφ) = eᵢS₁⋯S_{i−1}S_{i+1}⋯SₙFφ`,
`F(eᵢ∂_{tᵢ}φ) = xᵢS_{i+1}⋯SₙFφ`, `F(tᵢφ) = −eᵢ∂_{xᵢ}S₁⋯S_{i−1}Fφ`, `F(tᵢeᵢφ) = ∂_{xᵢ}S_{i+1}⋯SₙFφ`,
and the shift rule one coordinate at a time, for integrable `φ` (`CliffordAnalysis.boundaryFourier_lineDeriv`,
`CliffordAnalysis.boundaryFourier_ι_mul`, `CliffordAnalysis.boundaryFourier_coord_smul`, `CliffordAnalysis.boundaryFourier_comp_add_smul`,
`CliffordAnalysis/Transform/FourierCalculus.lean`). Hence `Fφ` decreases rapidly for `φ` smooth with compact
support: `|xᵝ∂ᵅFφ(x)|` is bounded for all multi-indices `α`, `β`, each `∂ᵅFφ` being
`c F(ψ)∘Sₛ` for a test function `ψ` [BDS82, 30.8–30.9] (`CliffordAnalysis.exists_prod_abs_mul_norm_boundaryFourier_le`,
`CliffordAnalysis.exists_prod_abs_mul_norm_iterLineDeriv_boundaryFourier_le`, `CliffordAnalysis/Transform/FourierDecay.lean`). Off `x₀ = 0`,
`|xᵝ∂ᵅFφ(x)| ≤ Ce^{(R+ε)|x₀|}` on `ℝ^{n+1}` for `φ` smooth with support in `|t| ≤ R` [BDS82, 30.9–30.10, pp. 248–249],
through the slice formula `Fφ(x₀,x) = F(C(|t|²x₀²)φ)(x)+x₀∑ᵢF(S(|t|²x₀²)tᵢφ)(S₁⋯S_{i−1}x)` and Cauchy estimates
(`CliffordAnalysis.exists_prod_abs_mul_norm_cliffordFourier_le`, `CliffordAnalysis.exists_prod_abs_mul_abs_iteratedDirDeriv_cliffordFourier_le`, `CliffordAnalysis/Transform/FourierGrowth.lean`); conversely these bounds force `φ = 0` outside `|t| ≤ R`, and a monogenic `f` with them and
`f = Fφ` on `x₀ = 0` is `Fφ` [BDS82, 30.11, pp. 249–250] (`CliffordAnalysis.cliffordFourier_le_iff`, `CliffordAnalysis.cliffordFourier_paleyWiener`,
`CliffordAnalysis/Transform/FourierPaleyWiener.lean`); and every monogenic `f` of that growth class, with the derivatives, is such a transform:
`u = F⁻¹f(0,·)` is a test function supported in `|t| ≤ R` and `f = Fu`, the inversion holding in both orders on `L¹` and on rapidly
decreasing functions, of which `F` is a topological automorphism [BDS82, 30.4, 30.11] (`CliffordAnalysis.exists_eq_cliffordFourier`, `CliffordAnalysis.boundaryFourierInv_boundaryFourier_of_integrable`,
`CliffordAnalysis/Transform/FourierSchwartz.lean`, `CliffordAnalysis.bijOn_boundaryFourier_isRapidlyDecreasing`, `CliffordAnalysis/Transform/FourierSchwartzAutomorphism.lean`, `CliffordAnalysis.exists_rapidlyDecreasingSeminorm_boundaryFourier_le`,
`CliffordAnalysis/Transform/FourierSchwartzContinuity.lean`; and so is each one-variable transform `Fⱼ` [BDS82, 30.3], `CliffordAnalysis.bijOn_slotFourier_isRapidlyDecreasing`,
`CliffordAnalysis.exists_rapidlyDecreasingSeminorm_slotFourier_le`, `CliffordAnalysis/Transform/FourierSlotSchwartz.lean`; the same for the right transform `φF`, [BDS82, 30.5], `CliffordAnalysis/Transform/FourierRight.lean`,
`CliffordAnalysis/Transform/FourierPaleyWienerExistence.lean`). The
transform is the composite `F = F₁∘…∘Fₙ` of the one-variable transforms in the slots, as the source defines it, each
inverted in its own slot [BDS82, 30.2–30.3, p. 246] (`CliffordAnalysis.boundaryFourier_eq_tailFourier`,
`CliffordAnalysis.slotInverse_slotFourier`, `CliffordAnalysis/Transform/FourierIterated.lean`), and composing the slotwise inversions
inverts `F`: `φ(t) = (2π)^{−n}∫exp(−tₙxₙeₙ)⋯exp(−t₁x₁e₁) Fφ(x) dx` for `φ` smooth with compact
support [BDS82, 30.4, p. 247] (`CliffordAnalysis.boundaryFourier_inversion`, `CliffordAnalysis/Transform/FourierInverse.lean`), and conversely
`F(F⁻¹ψ) = ψ`, so every test function is a transform: the reversal `eⱼ ↦ e_{n+1−j}` of the variables turns one order into the other
(`CliffordAnalysis.boundaryFourier_boundaryFourierInv`, `CliffordAnalysis/Transform/FourierRightInverse.lean`). For `φ` vanishing near `t = 0` the
upper and lower parts give the **generalized Laplace transform** `L_{±}φ(x) = ∫E_{2,1}(t,x)φ(t) dt`, both entire, with
`Fφ = L₊φ−L₋φ`, and for `φ` supported in `|t| ≥ R`, `‖L₊φ(x)‖ ≤ Ce^{−Rx₀}` on `x₀ ≥ 0` and `‖L₋φ(x)‖ ≤ Ce^{Rx₀}`
on `x₀ ≤ 0` [BDS82, 31.2–31.4, pp. 253–254], in the left monogenic form (`CliffordAnalysis.smoothCKMonogenicOnNhd_cliffordLaplaceUpper`,
`CliffordAnalysis.cliffordFourier_eq_sub`, `CliffordAnalysis.exists_norm_cliffordLaplaceUpper_le`, `CliffordAnalysis/Transform/Laplace.lean`); with the weights
and derivatives, `|xᵝ∂ᵅL_{±}φ(x)| ≤ Ce^{(ε−R)|x₀|}` for `φ` vanishing in `|t| ≤ R`, and the boundary values converge in every
seminorm to rapidly decreasing functions with jump `Fφ` [BDS82, 31.3–31.4, pp. 254–255] (`CliffordAnalysis.cliffordLaplace_boundaryValues`,
`CliffordAnalysis/Transform/LaplaceEstimates.lean`); conversely a function monogenic off `x₀ = 0` with such bounds is `L_{±}u` on the half
spaces for a smooth `u` vanishing on `|t| ≤ R` [BDS82, 31.5, pp. 255–256] (`CliffordAnalysis.exists_eq_cliffordLaplace_of_monogenic`,
`CliffordAnalysis/Transform/LaplaceConverse.lean`), and `u` is rapidly decreasing, the inverse transform of the jump `f(·+0)−f(·−0)`
of the boundary values (`CliffordAnalysis.exists_boundaryValues_eq_cliffordLaplace_of_monogenic`, `CliffordAnalysis/Transform/LaplaceConverseSchwartz.lean`).
For `u` continuous and integrable, vanishing near `0`, the jump `L₊u(x₀,·)−L₋u(−x₀,·)` tends to `Fu` pointwise and against integrable
`ψ` [BDS82, 31.9–31.11, pp. 257–259], `L_{±}u` determines `u`, so the `u` of 31.5 is unique [BDS82, 31.12, pp. 259–260], and for `u₁,u₂`
of compact support `L_{±}u₁±½Fu₂` is monogenic off `x₀ = 0` with jump `F(u₁+u₂)`, determined up to an entire function [BDS82, 31.13,
pp. 260–261] (`CliffordAnalysis.tendsto_cliffordLaplace_jump`, `CliffordAnalysis.existsUnique_isRapidlyDecreasing_eq_cliffordLaplace_of_monogenic`,
`CliffordAnalysis.exists_entire_eq_cliffordLaplaceSplit_sub`, `CliffordAnalysis/Transform/LaplaceBoundaryValues.lean`); with the radii of a cut-off it is
bounded by `Ce^{R|x₀|}`, and conversely a function monogenic off `x₀ = 0` with that jump is it plus a left entire function, which inherits a bound
`C(1+|x|²)ᵏe^{R|x₀|}` [BDS82, 31.13, pp. 260–262] (`CliffordAnalysis.exists_norm_cliffordLaplaceSplit_le_exp`,
`CliffordAnalysis.exists_entire_eq_sub_cliffordLaplaceSplit_of_norm_le`, `CliffordAnalysis/Transform/LaplaceSplitConverse.lean`).
The orientation operator `Ωφ(t) = |t|⁻¹∑ⱼtⱼφ(S₁⋯S_{j−1}t)` squares to the identity off the origin, so
`P_± = ½(1∓Ω)` are complementary projections, and they split the Laplace transform by orientation: `L₊P₊ = L₊`,
`L₋P₊ = 0`, `L₊P₋ = 0`, `L₋P₋ = L₋`, so `L₊φ = F(P₊φ)` and `L₋φ = −F(P₋φ)`; in one variable `P₋` restricts to
`t > 0` [BDS82, 31.16, pp. 263–264] (`CliffordAnalysis.orientationOp_orientationOp`, `CliffordAnalysis.cliffordLaplaceUpper_eq_cliffordFourier`,
`CliffordAnalysis.cliffordLaplaceLower_eq_neg_cliffordFourier`, `CliffordAnalysis/Transform/LaplaceOrientation.lean`). Read on `ℝⁿ`, the Laplace
transforms are Fourier transforms of damped oriented parts, `L₊φ(x₀,·) = F(e^{−|t|x₀}P₊φ)`, `L₋φ(x₀,·) = −F(e^{|t|x₀}P₋φ)`,
so `Fφ(x₀,·) = F(e^{−|t|x₀}P₊φ+e^{|t|x₀}P₋φ)` (`CliffordAnalysis.cliffordLaplaceUpper_eq_boundaryFourier`,
`CliffordAnalysis.cliffordFourier_eq_boundaryFourier`).
The **Cauchy transform** `T̂(x) = ∫_{ℝⁿ}E(x−u)φ(u) du` of a continuous `φ` with compact support is monogenic off the
support, vanishes at infinity, and its jump across `x₀ = 0` is `φ`: `T̂(x₀,x)−T̂(−x₀,x) → cₙφ(x)` as `x₀ → 0+`,
`cₙ = ∫2(1+|z|²)^{−(n+1)/2}dz`, the half-space Poisson kernel being `E(x₀,y)−E(−x₀,y)` [BDS82, 27.6–27.7, pp. 211–212]
(`CliffordAnalysis.smoothCKMonogenicOnNhd_cliffordCauchyTransform`, `CliffordAnalysis.tendsto_cliffordCauchyTransform_sub_neg`,
`CliffordAnalysis.tendsto_cliffordCauchyTransform_cocompact`, `CliffordAnalysis/Hardy/CauchyTransform.lean`); near the support it grows at most like
`d(x)^{−n}`, `d` the distance to the support, the source's estimate with `k = n` (`CliffordAnalysis.exists_norm_cliffordCauchyTransform_le_infDist`). The constant is the area of
the unit sphere of `ℝ^{n+1}`, `cₙ = ω_{n+1} = 2π^{(n+1)/2}/Γ((n+1)/2)`, by a Gamma integral and the Gaussian, so the
source's normalized transform `ω_{n+1}⁻¹T̂` jumps by exactly `φ`, pointwise and weakly [BDS82, 27.7, p. 212]
(`CliffordAnalysis.integral_two_mul_one_add_euclideanNormSq_rpow`, `CliffordAnalysis.tendsto_inv_smul_cliffordCauchyTransform_sub_neg`,
`CliffordAnalysis/Hardy/CauchyTransformJump.lean`). Conversely, a function monogenic off a compact set of `x₀ = 0` and vanishing at infinity is determined by its
jump, the one-sided limits taken within the half spaces [BDS82, 27.4, 27.8, pp. 211–214] (`CliffordAnalysis.eqOn_of_jump_eq`,
`CliffordAnalysis.eqOn_inv_smul_cliffordCauchyTransform`, `CliffordAnalysis/Hardy/CauchyTransformCharacterization.lean`).
For `n = 2`, `ℝ_{0,2} ≅ ℍ` carries `∂₀+e₁∂₁+e₂∂₂` to the quaternionic Fueter operator
`∂₀+i∂₁+j∂₂` [Del07, Remark 4] (`CliffordAnalysis.cliffordQuaternionEquiv_smoothCKDirac`,
`CliffordAnalysis/CKSmooth/Quaternionic.lean`).
The conjugate exponential `E̊(t,x) = conj(E(t,(−x₀,x))) = cosh(|t|x₀)K̄+sinh(|t|x₀)/|t| conj(DK)` is right
monogenic, `(∂₀+Dᵣ)E̊ = 0`, and restricts to `∏_{j=n}¹ exp(−tⱼxⱼeⱼ)` on `x₀ = 0` [BDS82, 15.5, pp. 124–125]
(`CliffordAnalysis.cliffordExpConj`, `CliffordAnalysis.smoothCKRightDirac_cliffordExpConj`,
`CliffordAnalysis.cliffordExpConj_eq_cliffordConj_cliffordExp`, `CliffordAnalysis.cliffordExpConj_zero_fst`). It splits into its upper and
lower parts, `E̊ = E̊₂−E̊₁`, `E̊₂ = B̊e^{−|t|x₀}`, `E̊₁ = Åe^{|t|x₀}` with `B̊ = −Ā` and
`Å = −B̄`, both right entire for `t ≠ 0` [BDS82, 15.5, p. 124] (`CliffordAnalysis.cliffordExpConj_eq_sub`,
`CliffordAnalysis.smoothCKRightDirac_cliffordExpConjUpper`, `CliffordAnalysis.cliffordExpConjUpper_eq`, `CliffordAnalysis/CKSmooth/ConjExpParts.lean`).
With `p(x,t) = ⟨x,t⟩−x₀t`, the plane wave of `ζ = ⟨x,t⟩+ix₀|t|`, the powers `p(x,t)ᵏ` are
monogenic, and for `f = ∑ₖcₖζᵏ` holomorphic in `|ζ| < ρ` the series `∑ₖcₖp(x,t)ᵏ` converges to a
monogenic function in `⟨x,t⟩²+x₀²|t|² < ρ²` [BDS82, 15.7.3–15.7.4, pp. 128–130]
(`CliffordAnalysis.smoothCKDirac_planeWavePoly_pow`, `CliffordAnalysis.hasSum_planeWavePoly_pow`,
`CliffordAnalysis.smoothCKDirac_planeWavePowerSeries`), normally: uniformly on every compact subset of that region
(`CliffordAnalysis.exists_summable_norm_planeWavePoly_pow_le`, `CliffordAnalysis.tendstoUniformlyOn_planeWavePoly_pow`, `CliffordAnalysis/CKSmooth/PlaneWavePolySeries.lean`).
Expanded multinomially, as a multiple power series in the real variables `x₀,…,xₙ`, the series converges absolutely in the
smaller region `|x₀||t|+|x₁||t₁|+…+|xₙ||tₙ| < ρ` [BDS82, 15.7.4 (ii), pp. 129–130]
(`CliffordAnalysis.hasSum_planeWaveMonomial_smul_planeWaveMultiCoeff`, `CliffordAnalysis.hasSum_multinomial_of_summable`,
`CliffordAnalysis/CKSmooth/PlaneWavePolyMultiple.lean`).
Both regions are optimal, as the source remarks [BDS82, 15.7.5, p. 130]: for `f(ζ) = (1−ζ/ρ)⁻¹` the series diverges outside the first
and the multiple power series is not absolutely convergent outside the second (`CliffordAnalysis.not_summable_planeWavePoly_pow`,
`CliffordAnalysis.not_summable_planeWaveMonomial_smul_planeWaveMultiCoeff`, `CliffordAnalysis/CKSmooth/PlaneWavePolyOptimal.lean`); so the domains
`|x₀||R|+∑ⱼ|xⱼ|Rⱼ < 1`, `Rⱼ > 0`, are optimal with respect to absolute convergence in the sense of [BDS82, 33.6, p. 287]: outside, the
Radon kernel below has a multiple power series that converges absolutely in the domain and not there (`CliffordAnalysis.radonKernel_optimal`).
So are, for weights `Rⱼ ≥ 0`, the domains `Π̃(R) = {|x₀|+|xⱼ| < Rⱼ ∀j}` and `Π*(R) = {|x₀|+|x| < 1/R}`, the latter the
intersection of the `Π(R⃗)` with `Rⱼ ≥ 0`, `|R⃗| = R` [BDS82, 33.15, p. 293] (`CliffordAnalysis.isAbsConvOptimal_radonDomainStar`,
`CliffordAnalysis/CKSmooth/RadonDomainsOptimal.lean`); with `Rⱼ > 0` the intersection is larger ([Errors found in the sources](#errors-found-in-the-sources)).
For `f(ζ) = 1/(1−ζ)` this is the kernel of the generalized Radon transform, `P(x,t) = (1−⟨x,t⟩−x₀t)/((1−⟨x,t⟩)²+x₀²|t|²)`,
the inverse of `1−p(x,t)`, monogenic off `{x₀ = 0, ⟨x,t⟩ = 1}` and `∑ₖp(x,t)ᵏ` near the origin, for real `t` [BDS82, 33.7, p. 287]
(`CliffordAnalysis.radonKernel`, `CliffordAnalysis.smoothCKMonogenicOnNhd_radonKernel`, `CliffordAnalysis.hasSum_planeWavePoly_pow_radonKernel`,
`CliffordAnalysis/CKSmooth/RadonKernel.lean`). The generalized Radon transform `𝒫φ(x) = ∫P(x,t)φ(t) dt` of a density supported in
`|tⱼ| ≤ Rⱼ` is monogenic off `x₀ = 0` and in `∑ⱼ|xⱼ|Rⱼ < 1`, and in `|x₀||R|+∑ⱼ|xⱼ|Rⱼ < 1` it is the series
`∑ₖ∫p(x,t)ᵏφ(t) dt` of inner spherical monogenics [BDS82, 33.10–33.11, pp. 290–291] (`CliffordAnalysis.smoothCKMonogenicOnNhd_radonTransform_of_subset`,
`CliffordAnalysis.hasSum_radonTransform`, `CliffordAnalysis/Transform/Radon.lean`).
The polynomial plane waves give the CK extensions of `xʲPₖ` themselves [Som88, Proposition 4, p. 110]:
`∫ωᵏ(x₀+⟨x,ω⟩ω)^{k+j}Pₖ(ω) dσ(ω) = CK(μ_{k+j}xʲPₖ)`, `μ_{k+j}` the Funk–Hecke constant
(`CliffordAnalysis.planeWaveIntegral_polyPlaneWave_eq_ckExtension`, `CliffordAnalysis/CKSmooth/PolyPlaneWave.lean`).

Uniqueness is then packaged structurally. `ckExtensionEquiv` gives the set-level equivalence between boundary polynomials and CK-monogenic polynomials, while `ckExtensionLinearEquiv` and `ckBoundaryLinearEquiv` give the corresponding real-linear equivalences. The extension map is injective and its range is exactly the kernel of the CK Dirac operator.

For homogeneous degree `d`, CK extension preserves total degree and restricts to a linear equivalence between homogeneous boundary data and homogeneous CK-monogenic polynomials. A concrete basis is the canonical Clifford basis combined with the degree-`d` monomial basis, transported by CK extension. Its real dimension is

```math
2^n\binom{n+d-1}{d}.
```

The classical count for the space of homogeneous *monogenic* polynomials is proved separately,
`CliffordAnalysis.finrank_homogeneousMonogenic_closedForm`:

```math
\dim_{\mathbb R}\mathcal M_d=2^n\binom{n+d-2}{d},
```

from the Fischer decomposition, assembled as a linear equivalence `fischerAssemblyEquiv`. The
two formulas are different counts of different spaces and must be cited by name.

The formula displayed above, by contrast, is the dimension of the *boundary-data* space,
transported across the CK linear isomorphism; `finrank_homogeneousCKMonogenic_closedForm` counts the degree-`d` boundary data,
not solutions of the Dirac equation counted directly. It is **not** the classical dimension
formula for spherical monogenics, and two conventions must be read carefully before comparing:
the ambient dimension here is `n+1`, not `n`, and the values lie in `Cl_{0,n}` rather
than `Cl_{0,n+1}`. The spherical monogenics themselves are a separate space, formalized
in `CliffordAnalysis/Spherical/Restriction.lean` and described below.

#### Constructive Fueter bases

The constructive polynomial basis layer makes the CK basis explicit in classical Fueter terms.

For each spatial coordinate, and more generally,

```math
\mathrm{CK}(x_i)=x_i-x_0e_i,\qquad \mathrm{CK}(a x_i)=a x_i-x_0e_i a.
```

The higher Fueter monomial with Clifford coefficient `a` and exponent vector `α` is

```math
F_{a,\alpha}:=\mathrm{CK}(a x^\alpha).
```

These polynomials are monogenic, recover `a xᵅ` on the boundary, and have total homogeneous degree `|α|`. Their boundary Dirac recursion is

```math
D(a x^\alpha)
 =\sum_i e_i a\,\partial_i(x^\alpha)
 =\sum_i e_i a\,\alpha_i x^{\alpha-\varepsilon_i}.
```

The fixed-degree CK-monogenic basis is exactly

```math
\{F_{e_S,\alpha}: |\alpha|=d\},
```

where `e_S` ranges over the canonical real Clifford basis — which is the basis of ordered
Clifford monomials `e_S = e_{i₁}⋯e_{iₖ}`, `i₁ < ⋯ < iₖ`
(`CliffordAnalysis.euclideanCliffordBasis_eq_monomial`), although it is defined by transport from
the exterior algebra along a merely linear equivalence.

Polynomial CK-monogenic functions also carry the transported CK/Fueter product

```math
F\star G
 :=\mathrm{CK}\bigl(F|_{x_0=0}\,G|_{x_0=0}\bigr).
```

It is associative, real-bilinear, and satisfies

```math
F_{a,\alpha}\star F_{b,\beta}
 =F_{ab,\alpha+\beta}.
```

`CK(1)` is a two-sided identity on monogenics and is the constant `1`
(`CliffordAnalysis.ckProductOne_eq_one`), so the unit is the ambient unit even though the product
is not the ambient product. The real subspace
`ckMonogenicSubmodule n` of polynomial CK-monogenic solutions carries a unital
associative `ℝ`-algebra structure whose multiplication is `⋆`, and
boundary restriction is an algebra equivalence

```math
\mathtt{ckMonogenicSubmodule}\ n\;\simeq_{\mathbb R\text{-alg}}\;\mathtt{CliffordPolynomial}\ n .
```

It is not commutative, but `F⋆G = G⋆F` when `F|_{x₀=0}` and `G|_{x₀=0}` commute
[BDS82, 14.12 (ii), p. 113], so the Fueter variables commute, `zᵢ⋆zⱼ = zⱼ⋆zᵢ` [BDS82, 14.13.2]
(`CliffordAnalysis.ckProduct_comm_of_commute`, `CliffordAnalysis.ckProduct_ckFueterVariable_comm`).
In the book's normalization `V_α = CK(xᵅ/α!)` the monomial rule reads
`V_α⋆Vᵦ = [∏ᵢC(αᵢ+βᵢ,αᵢ)]V_{α+β}`, `z₁^{⋆α₁}⋆⋯⋆zₘ^{⋆αₘ} = α! V_α`, and
`CK(∑_α(xᵅ/α!)λ_α) = ∑_{α}V_{α}λ_α` [BDS82, 14.13.2–14.14, pp. 113–115]
(`CliffordAnalysis.ckProduct_ckBookFueterPolynomial`, `CliffordAnalysis.ckExtension_sum_eq_sum_ckBookFueterPolynomial`, `CliffordAnalysis/CK/ProductExpansion.lean`).

Note that `⋆` is *not* the ambient pointwise product of CK polynomials. The ambient
product does not preserve monogenicity, witnessed concretely:
`CliffordAnalysis.Examples.ckDirac_ambient_mul_ne_zero` exhibits two degree-one Fueter
variables in dimension two whose pointwise product is not CK-monogenic. Because
`CKPolynomial n` is itself a ring, the algebra instances install `⋆` as `*` on
`ckMonogenicSubmodule n`, so the coercion to `CKPolynomial n` is deliberately **not**
multiplicative — also witnessed, by `CliffordAnalysis.Examples.coe_mul_ne_mul_coe`. Both counterexamples
need `n ≥ 2`: at `n = 1` the CK equation is the Cauchy–Riemann system and products of monogenics
are again monogenic.

Every unit-coefficient higher Fueter monomial is a finite repeated CK product of the degree-one generators `F_{1,εᵢ}`; the arbitrary coefficient version takes one additional CK product with `F_{a,0}`.

The spatial derivatives commute with the CK operator and with `x₀ = 0`, so `∂ⱼ CK(f) = CK(∂ⱼf)`, and
they satisfy Leibniz's rule for `⋆`: `∂ⱼ(F⋆G) = ∂ⱼF⋆G+F⋆∂ⱼG` and
`∂ⱼᵏ(F⋆G) = ∑ᵢC(k,i) ∂ⱼⁱF⋆∂ⱼ^{k−i}G` [BDS82, 14.15, p. 115]
(`CliffordAnalysis.ckSpatialPartialDerivative_ckExtension`, `CliffordAnalysis.ckSpatialPartialDerivative_ckProduct`,
`CliffordAnalysis.ckSpatialPartialDerivative_iterate_ckProduct`, `CliffordAnalysis/CK/ProductLeibniz.lean`).
Monogenic polynomials have monogenic primitives in every variable, `0 < n`: `∂ⱼ CK(φ) = G` for
`∂ⱼφ = G|_{x₀=0}`, `∂ⱼ` being onto the polynomials, and `∂₀ CK(φ) = G` for
`Dφ = −G|_{x₀=0}`; so every monogenic `G` is `∂ᵅF` with `F` monogenic [BDS82, 20.3–20.5, pp. 166–167]
(`ClassicalAnalysis.pderiv_surjective`, `CliffordAnalysis.exists_ckDirac_eq_zero_ckPartialDerivative_eq`,
`CliffordAnalysis.exists_ckDirac_eq_zero_list_ckPartialDerivative_eq`, `CliffordAnalysis/CK/Primitive.lean`). Beyond polynomials:
a function `G` monogenic for `∂₀+D` on an open `Ω` containing with each `(t,x)` the segment from `(0,x)`,
`n+1 ≥ 2`, has the monogenic primitive `F(t,x) = ∫₀ᵗG(s,x) ds+ψ(x)`, `Dψ = −G(0,·)`, with `∂₀F = G`
[BDS82, 20.3, p. 166] (`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq`,
`CliffordAnalysis/FunctionTheory/CKPrimitive.lean`); iterated from a base point `x₀ = c`, `f = ∂₀ˡF = (−Dₓ)ˡF`, and for
`h(x₀,x) = f(x₀,x)−f(−x₀,x)`, `D̄h = 2∂₀f` is monogenic and `h` harmonic where both points lie in `Ω` [BDS82, 26.2, 26.6, 26.8,
pp. 204–209] (`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eqOn_iterate`, `CliffordAnalysis.smoothCKConjugateDirac_sub_comp_neg`,
`CliffordAnalysis/Hardy/BoundaryValuePrimitives.lean`). The spatial primitives reduce to it: with `σ` exchanging `x₀` and `xⱼ`
and `α` the involutive automorphism `eⱼ ↦ −eⱼ`, `eₖ ↦ −eⱼeₖ` (`k ≠ j`),
`(∂₀+D)(α∘H∘σ) = eⱼ α((∂₀+D)H∘σ)`, so on an open set containing with each point the
segment in `xⱼ` from the hyperplane `xⱼ = 0` some monogenic `F` has `∂ⱼF = G` [BDS82, 20.4, p. 167], and on one
containing these segments in every variable `G = ∂ᵅF`, the derivatives in any order [BDS82, 20.5]
(`CliffordAnalysis.smoothCKDirac_ckSwapHom_comp_ckSwap`, `CliffordAnalysis.exists_smoothCKMonogenicOnNhd_smoothPartial_eq`,
`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_foldr_smoothCKPartial_eq`, `CliffordAnalysis/FunctionTheory/CKSpatialPrimitive.lean`).
Consequently a harmonic
polynomial on `ℝ^{n+1}` is `F₁+F₂` with `DF₁ = 0` and `D̄F₂ = 0` [BDS82, 28.2, p. 215]
(`CliffordAnalysis.exists_harmonic_eq_add`), and so is every harmonic function on such a domain: since
`(∂₀+D)(∂₀−D) = Δ_{n+1}`, `D̄F` is monogenic, and half its primitive is `F₁`
(`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKConjugateDirac`,
`CliffordAnalysis.exists_eq_add_smoothCKMonogenicOnNhd_smoothCKConjugateDirac_eq_zero`).
The source's hypothesis, `Ω` normal with respect to the origin — every line parallel to an axis meets it in a connected set
with one point on the hyperplane — implies these segment conditions, so the primitives exist there as printed [BDS82, 20.2–20.5, pp. 166–167]
(`CliffordAnalysis.IsCKNormalOrigin.exists_smoothCKMonogenicOnNhd_ckMultiIndexDeriv_eq`, `CliffordAnalysis/FunctionTheory/CKNormalPrimitive.lean`).

#### The Fueter expansion

`CliffordAnalysis/CK/FueterExpansion.lean` proves the expansion itself. A degree-`d`
CK-monogenic polynomial is **uniquely**

```math
F=\sum_{|\alpha|=d}F_{1,\alpha}\,a_\alpha,
\qquad F_{1,\alpha}=\mathrm{CK}(x^\alpha),
```

with the Clifford coefficients on the right
(`CliffordAnalysis.exists_unique_ckFueter_rightExpansion`), together with the boundary statement
it is transported from.

`CliffordAnalysis/CK/FueterRightBasis.lean` packages this as a `Module.Basis` over
`Cl_{0,n}^{op}`: the monomials are a basis of the boundary space and the Fueter
monomials are a basis of the CK-monogenic space
(`CliffordAnalysis.homogeneousCKMonogenicRightBasis`), both indexed by exponent vectors alone
rather than by pairs (Clifford basis element, exponent). Both spaces are therefore free right
Clifford modules.

Here `F_{1,α}` is `CK(xᵅ)` by definition; since
`CliffordAnalysis/CK/SymmetrizedGeneral.lean` proves it equal to the symmetrized ambient product
`V_α` for every `α`, `CliffordAnalysis/CK/FueterClassical.lean` restates both results
in the classical terms: `F = ∑_{|α|=d}V_{α}a_α` uniquely
(`CliffordAnalysis.exists_unique_ckFueter_rightExpansion_classical`), and the `V_α` are the
vectors of the right-module basis (`CliffordAnalysis.homogeneousCKMonogenicRightBasis_apply_classical`).
Neither is an orthogonality statement: the Clifford-valued Fischer form of
`CliffordAnalysis/Polynomial/FischerInner.lean` lives on the polynomial side, and nothing
transports it to the CK side.

#### The classical symmetrized Fueter polynomial

The construction of [Constructive Fueter bases](#constructive-fueter-bases) uses the *transported* product `⋆`, which is pointwise
multiplication of the boundary data ([BDS82, 14.11]'s Cauchy-Kowalewski product). The classical Fueter polynomial of [BDS82] is a
different object: the **symmetrized ambient product** of the degree-one variables,

```math
V_\alpha=\frac{1}{|\alpha|!}\sum_{\sigma} z_{i_{\sigma(1)}}\cdots z_{i_{\sigma(|\alpha|)}},
```

where the ordinary product of CK polynomials is used. `CliffordAnalysis/CK/Symmetrized.lean`
defines it. The ambient product does *not* preserve monogenicity; the obstruction is
`ckDirac_mul_ckFueterVariable`, `D(Fzᵢ) = (DF)zᵢ+[eᵢ,F]`, with `[eᵢ,zⱼ]`
antisymmetric in `i,j`.

Proved in `CliffordAnalysis/CK/Symmetrized.lean`: boundary evaluation is multiplicative and
`V_α` always restricts to `xᵅ`, so `V_α = CK(xᵅ)`
**as soon as `V_α` is monogenic**; monogenicity for a single
repeated coordinate in every degree and in degrees two and three; and, for every
real direction `t` and degree `d`, the directional identity
`(⟨t,x⟩−x₀eₜ)ᵈ = CK(⟨t,x⟩ᵈ)`.

**The general case** is `CliffordAnalysis/CK/SymmetrizedGeneral.lean`: `DV_α = 0` and hence
`V_α = CK(xᵅ)` for **every** `α`
(`CliffordAnalysis.ckDirac_ckFueterSymmetrized`,
`CliffordAnalysis.ckFueterPolynomial_eq_ckFueterMonomial`). The multinomial expansion of the
directional identity, `(⟨t,x⟩−x₀eₜ)ᵈ = ∑_{|k|=d}d!/k! tᵏVₖ`, is in
`CliffordAnalysis/CK/GeneratingFunction.lean`
(`CliffordAnalysis.ckDirectionalFueterVariable_pow_expansion`). Writing `S(l)` for the
unnormalised symmetrized sum of a word `l`: the permutations of a word as a multiset are
enumerated by the first letter (`CliffordAnalysis.multiset_permutations'_cons`), so
`S(l) = ∑_{b∈l}z_b S(l∖b)`; the symmetrized sums are divided powers for the
coordinate derivatives, `∂ᵢS(l) = |l|∑_{b∈l, b=i}S(l∖b)`
(`CliffordAnalysis.ckPartialDerivative_ckFueterSymmetrizedSum`); `DS(l) = 0`
(`CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum`); and the classical derivative law is
`∂ᵢV_α = αᵢ V_{α−εᵢ}`
(`CliffordAnalysis.ckPartialDerivative_ckFueterPolynomial`). `CliffordAnalysis/CK/FueterClassical.lean`
restates the Fueter expansion and the right-module basis for the `V_α`.

**Two further routes to `DS(l) = 0`** occupy the ten modules under
`CliffordAnalysis/IndependentProofs/Polarization/`, and they split them exactly, measured by which
modules each proof term uses, theorem bodies included, not by imports.

*Polarization, four modules.* `ClassicalAnalysis/Algebra/NoncommutativePowerSum.lean`, beneath
them, expands a power of a finite sum in an arbitrary semiring over *words* — functions
`Fin d → α` evaluated in order — which is the correct indexing when the product
does not commute (`ClassicalAnalysis.pow_fintype_sum_eq_orderedFunctionSum`). mathlib has no such
expansion, and it is the one theorem of this route that is Clifford-free and new.
`CliffordAnalysis/IndependentProofs/Polarization/FueterPowerSum.lean` specializes it to the Fueter
variables.
`CliffordAnalysis/IndependentProofs/Polarization/InclusionExclusion.lean` collapses the expansion onto the
surjective words
(`CliffordAnalysis.alternating_superset_sum_eq_ite_univ`, which is mathlib's
`Finset.sum_powerset_neg_one_pow_card` reindexed by complement and stated over any ring), and
`CliffordAnalysis/IndependentProofs/Polarization/FueterPermutationReindex.lean` reindexes the symmetrized sum
from `List.permutations` to `Equiv.Perm (Fin d)`. Together they give the positional polarization
identity: `S(l)` is an alternating real-linear combination of powers
`(∑_{p∈s}z_{lₚ})^{|l|}` over selected position sets `s`, each a power of a
*directional* Fueter variable
(`CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum_of_polarization` in
`CliffordAnalysis/IndependentProofs/Polarization/Monogenicity.lean`).

*Pair contexts, six modules.* The Dirac operator of an ordered Fueter word is the sum of its
pair obstructions `W(u) [e_b,zₐ] W(v) W(w)` over the ways of marking an earlier letter `a`
and a later letter `b` (`CliffordAnalysis.ckDirac_ckFueterWordProduct`). Summed over
permutations, this identifies `DS(l)` with a context sum
(`CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum_eq_ckFueterPairContextsSum`), which a
sign-reversing involution on contexts cancels for every word, repeated letters included
(`CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum_of_context` in
`CliffordAnalysis/IndependentProofs/Polarization/DiracExpansion.lean`).

The identification `V_α = CK(xᵅ)` and its corollaries are the same propositions
over the same definitions as above and are not restated. The three proofs are independent
structurally — none of `CK/SymmetrizedGeneral.lean`, `IndependentProofs/Polarization/Monogenicity.lean` and
`IndependentProofs/Polarization/DiracExpansion.lean` is among another's transitive imports — and the
proof terms, walked with theorem bodies included, confirm it.

#### Plane-wave spanning

Sommen [Som88] decomposes monogenic functions into *plane waves*: the powers
`(⟨x,t⟩−x₀t)ᵏ` are left and right monogenic [Som88, §1, p. 105], and each axial
monogenic of degree `l` — a family spanning the inner spherical monogenics — is the superposition
`∫_{S^{m−1}}(⟨x,t⟩−x₀t)ˡPₖ(t) dSₜ` [Som88, §2, Proposition 4, p. 110], the
Clifford coefficient to the right of the plane wave. These powers are this library's directional
Fueter powers `zₜᵈ = (⟨t,x⟩−x₀eₜ)ᵈ = CK(⟨t,x⟩ᵈ)`.
`CliffordAnalysis/CK/PlaneWave.lean` proves the finite, algebraic form of the decomposition:

```math
\{f\ \text{CK-monogenic, homogeneous of degree}\ d\}=\Bigl\{\sum_{t\in T}z_t^d\,a_t\Bigr\},\qquad a_t\in\mathrm{Cl}_{0,n},
```

over all finite sets of directions `T ⊂ ℝⁿ`, and one finite `T` already suffices
(`CliffordAnalysis.homogeneousCKMonogenicRightSubmodule_eq_span_ckDirectionalFueterVariable_pow`,
`CliffordAnalysis.exists_finset_homogeneousCKMonogenicRightSubmodule_eq_span`). The input proved
here beyond the pinned mathlib is that the powers `⟨t,x⟩ᵈ` span the real homogeneous
polynomials of degree `d` (`CliffordAnalysis.span_sum_smul_X_pow_eq_homogeneousSubmodule`,
with a finite version). With the Fischer weight `k!`, `⟨p,⟨t,x⟩ᵈ⟩ = d! p(t)` for `p` homogeneous of degree
`d`, so a `p` Fischer-orthogonal to every `⟨t,x⟩ᵈ` is zero
(`CliffordAnalysis.fischerInner_sum_smul_X_pow`,
`CliffordAnalysis.eq_zero_of_forall_fischerInner_sum_smul_X_pow_eq_zero`). The Clifford-valued
boundary version and the real-coefficient CK version for scalar boundary data are stated too.

The superposition itself holds as a sphere integral [DSS92, II.1.4, p. 172]: for `n ≥ 1` every
real homogeneous `R` of degree `d` is `R(x) = ∫_{S^{n−1}}⟨x,ω⟩ᵈQ(ω) dσ(ω)`
for a unique homogeneous `Q` of degree `d`, and then
`CK(R)(x₀,x) = ∫_{S^{n−1}}(⟨x,ω⟩−x₀e_ω)ᵈQ(ω) dσ(ω)`
(`CliffordAnalysis.exists_eq_integral_planeWave`, `CliffordAnalysis/Spherical/PlaneWaveIntegral.lean`;
`CliffordAnalysis.exists_ckRealize_ckExtension_eq_integral`, `CliffordAnalysis/Axial/CKPlaneWaveIntegral.lean`).

#### The conjugate CK operator and harmonic scalar parts

With the conjugate operator `D̄ = ∂₀−D` (`CliffordAnalysis.ckConjugateDirac`)
and the Laplacian in all `n+1` variables, `DD̄ = D̄D = Δ_{n+1}` [BDS82, 8.4]
(`CliffordAnalysis.ckDirac_ckConjugateDirac`, `CliffordAnalysis.ckConjugateDirac_ckDirac`, `CK/ConjugateDirac.lean`), so every
CK-monogenic polynomial is harmonic in `n+1` variables
(`CliffordAnalysis.ckLaplacian_eq_zero_of_ckDirac_eq_zero`). This does not identify `ckDirac` with
the Dirac operator of `Cl_{0,n+1}`; the coefficients stay in `Cl_{0,n}`.

Conversely, **every harmonic polynomial on `ℝ^{n+1}`, `n ≥ 1`, is the scalar part of a
CK-monogenic polynomial** (`CliffordAnalysis.exists_ckDirac_eq_zero_ckScalarPart_eq`, `CK/HarmonicScalarPart.lean`), through the
formula of [BDS82, 8.6]:

```math
f=u+\int_0^1t^{n-1}\,\bar Du(tx)\,x\,dt-\Bigl[\int_0^1t^{n-1}\,\bar Du(tx)\,x\,dt\Bigr]_0 ,
```

with `x = x₀+∑ᵢeᵢxᵢ` and `[·]₀` the scalar part. On a homogeneous `u` of degree `k` the
integral is `V/(k+n−1)` with `V = D̄u·x` (`CliffordAnalysis.ckHarmonicLift`). The hypothesis
`n ≥ 1` is the source's `m ≥ 1` and is necessary: for `n = 0` the CK operator is `∂₀`, and
`x₀` is harmonic but the scalar part of no monogenic polynomial
(`CliffordAnalysis.not_exists_ckDirac_eq_zero_ckScalarPart_eq_X`). It is the one statement of the
CK layer that fails at `n = 0`, and fails non-vacuously; everything above in this section holds
there.

The same holds for the library's main operator `D = ∑ᵢeᵢ∂ᵢ` on `ℝⁿ`, which no
source states: **for `n ≠ 1`, every harmonic polynomial on `ℝⁿ` is the scalar part of a
monogenic one** (`CliffordAnalysis.exists_polynomialDirac_eq_zero_polynomialScalarPart_eq`, `Polynomial/HarmonicScalarPart.lean`), with
lift `u+(V−[V]₀)/(k+n−2)`, `V = x·Du`
(`CliffordAnalysis.harmonicLift`). On `ℝ¹`, `x₁` is harmonic and the scalar part of no
monogenic polynomial (`CliffordAnalysis.not_exists_polynomialDirac_eq_zero_polynomialScalarPart_eq_X`):
in both settings the statement fails exactly in total dimension one.

The [BDS82, 8.6] lift takes values in all grades. `CliffordAnalysis/CK/ConjugateHarmonic.lean`
supplies a **paravector-valued** one, the conjugate harmonics of the Riesz system: for
`n ≥ 1` and `U` harmonic on `ℝ^{n+1}` there are `uᵢ` with
`𝒟(U−∑ᵢeᵢuᵢ) = 0` (`CliffordAnalysis.exists_paravector_conjugate`), namely
`U−∑ᵢeᵢuᵢ = 𝒟̄h` for a harmonic `h` with `∂₀h = U`. `D` is onto the
Clifford polynomials for `n > 0` (`CliffordAnalysis.polynomialDirac_surjective`), with exactly one inverse in
`x𝒫`, and `Δ` with exactly one in `|x|²𝒫` [BCRS89, §5, p. 302]: every polynomial is
`m+xq` with `m` monogenic and `h+|x|²q` with `h` harmonic, and `D(xq) = 0` forces `xq = 0` through the Fischer
form, `⟨xq,xq⟩ = −⟨q,D(xq)⟩` (`CliffordAnalysis.existsUnique_polynomialDirac_eq`,
`CliffordAnalysis.existsUnique_polynomialLaplacian_eq`, `CliffordAnalysis/CK/UniqueInverses.lean`).
For `n = 0` it fails with the same witness `x₀` (`CliffordAnalysis.not_exists_paravector_conjugate_X`).

#### Conjugate harmonics and the Riesz system

A second construction of the conjugate harmonics, independent of the paravector one above and
for Clifford-valued data. **Every `Cl_{0,n}`-valued harmonic polynomial on `ℝ^{n+1}`, `n ≥ 1`, has a harmonic
conjugate** (`CliffordAnalysis.exists_ckConjugateHarmonic`, `CK/ConjugatePotential.lean`), by the construction of [BDS02,
Theorem 1] with `x₀* = 0`:

```math
H(x_0,x)=\int_0^{x_0}U(t,x)\,dt-h(x),\qquad \Delta_xh=\partial_0U(0,x),\qquad V=-\underline DH .
```

`H` is harmonic, `∂₀H = U`, and `V` is harmonic and solves the system [BDS02, (7)]
`∂₀V+DU = 0`, `DV+∂₀U = 0`, so that `U+V = D̄H` is monogenic
(`CliffordAnalysis.ckConjugateHarmonic`, `CliffordAnalysis.ckDirac_add_ckConjugateHarmonic`). The
potential is a linear map on scalar polynomials applied coefficientwise, and
`Δ_{n+1}H = ∫₀^{x₀}Δ_{n+1}U` for every `U`
(`CliffordAnalysis.laplacian_conjugatePotential`). The Laplacian is onto on real polynomials in
`n ≥ 1` variables (`CliffordAnalysis.scalarLaplacian_surjective`, `Scalar/LaplacianSurjective.lean`);
for `n = 0` it is not, and `x₀` has no conjugate
(`CliffordAnalysis.not_exists_ckConjugateHarmonic_timeCoordinate`). The sources write the conjugate
pair as `U+e₀V` in `ℝ_{0,m+1}`; the library's CK model has no `e₀` (it enters only
through the identification of `CKSmooth/Identification.lean`), so it states the system
[BDS02, (7)] itself, of which the monogenicity of `U+V` is a consequence. For a real
`U` the conjugate is vector-valued [BDS02, Corollary 1]
(`CliffordAnalysis.exists_harmonic_pderiv_none_eq_conjugatePotential`).
For smooth functions the conjugate exists on every open set containing with each `(x₀,x)` the segment from `(0,x)`, the
normal domains of [BDS02, Definition 2] with `x₀* = 0`: for `U` harmonic there, `V = F₁−F₂` with `U = F₁+F₂` split into a
monogenic and a conjugate-monogenic part solves [BDS02, (7)], is harmonic, and `U+V` is monogenic [BDS02, Theorem 1, p. 1559]
(`CliffordAnalysis.exists_conjugateHarmonic_smooth`, `CliffordAnalysis/FunctionTheory/ConjugateHarmonic.lean`); two conjugates differ by
a `W` with `∂₀W = 0` and `DW = 0` (`CliffordAnalysis.smoothCKTimeDerivative_sub_eq_zero_of_conjugate`). For `U = u` real the conjugate can be chosen a vector at every point [BDS02, Corollary 1, p. 1560]:
`V = P−u` for the monogenic primitive `P` of `(∂₀−D)u` built with `ψ = u(0,·)+Dφ`,
`Δφ = ∂₀u(0,·)` real, whose scalar part is `u` and which has no part of higher grade
(`CliffordAnalysis.exists_conjugateHarmonic_smooth_vector`, `CliffordAnalysis.smoothCKMonogenicOnNhd_integral_add`).
The source's own potential is built too, on its normal domains with any `x₀*`, every slice `{t:(t,x) ∈ Ω}`
connected and containing `x₀*`: for `U` harmonic, `m ≥ 1`, and `Δₓh = ∂₀U(x₀*,·)`,
`H = ∫_{x₀*}^{x₀}U dt−h` is harmonic, `V = −∂ₓH` is harmonic and solves [BDS02, (7)], and
`U+V = (∂₀−∂ₓ)H` is monogenic [BDS02, Theorem 1 (i)–(iii)]
(`CliffordAnalysis.harmonicOnNhd_ckTimePotential`, `CliffordAnalysis.ckTimePotential_conjugate`), with `V` a vector for
`U = u` real [BDS02, Corollary 1] (`CliffordAnalysis.ckTimePotential_real`); smooth solutions of (7) are harmonic with
`U+V` monogenic, and `V+W(x)` is again conjugate for `W` monogenic in `x` [BDS02, §2]
(`CliffordAnalysis.harmonicOnNhd_of_conjugateSystem`, `CliffordAnalysis.harmonicOnNhd_add_snd_of_conjugate`).

For paravector-valued polynomials nothing is lost: **`f₀+∑ⱼeⱼfⱼ` is monogenic exactly when
`(f₀,−f₁,…,−fₙ)` solves the Riesz system** `div F = 0`,
`∂ᵥF_w = ∂_{w}Fᵥ` [Del07, (1.4)] (`CliffordAnalysis.ckDirac_ckParavectorField_eq_zero_iff`, `CK/RieszSystem.lean`).
The CK extension of a real polynomial is such a paravector field [BDS82, 14.9, p. 112]: the even
terms of the CK series carry `D^{2k}p = (−1)ᵏΔᵏp`, real, and the odd ones
`D^{2k+1}p = ∑ᵢeᵢ∂ᵢ(±Δᵏp)`, a vector
(`CliffordAnalysis.exists_ckExtension_ofMvPolynomial_eq_ckParavectorField`,
`CK/ParavectorExtension.lean`); in particular the Fueter polynomials `V_α` are
paravector-valued [BDS82, 11.2.7 (ii), p. 70]
(`CliffordAnalysis.exists_ckFueterMonomial_one_eq_ckParavectorField`).
For `n ≥ 1` the **Fueter polynomials `V_α`, `|α| = k`, and the `∂₀Vᵦ`,
`|β| = k+1`, are a basis** of the paravector-valued homogeneous monogenics of degree `k`
[Del07, Theorem 3.4] (`CliffordAnalysis.rieszBasis`), whose dimension is
`N(n+1,k+1) = K(n,k)+K(n,k+1)`, `K(n,k) = C(n+k−1,k)` [Del07, (2.1), (3.7)]
(`CliffordAnalysis.finrank_paravectorMonogenicSubmodule`); their harmonic potentials are a basis
of the solid harmonics of degree `k+1` [Del07, Theorem 3.5] (`CliffordAnalysis.rieszHarmonicBasis`,
`CK/RieszBasis.lean`).
These potentials are coordinates of Fueter polynomials: that of `∂₀Vᵦ` is `[Vᵦ]₀` [Del07, p. 1057],
and that of `V_α` is `−(αₗ+1)⁻¹[V_{α+eₗ}]ₗ` for every `l` [Del07, Remark 3, p. 1058], so for each
`l` the `[V_{α+eₗ}]ₗ` and `[Vᵦ]₀` are a basis of the solid harmonics
(`CliffordAnalysis.rieszPotentialFamily_inl`, `CliffordAnalysis.rieszPotentialFamily_inr`,
`CliffordAnalysis.rieszCoordinateBasis`, `CK/RieszPotential.lean`). In closed form,
`H̃_α = ∑ₗ x₀^{2l+1}/(2l+1)! (−Δₓ)ˡxᵅ`, with `[V_α]₀ = ∑ₗ x₀^{2l}/(2l)! (−Δₓ)ˡxᵅ` and
`eⱼ`-coordinates `−∑ₗ x₀^{2l+1}/(2l+1)! ∂ⱼ(−Δₓ)ˡxᵅ` [Del07, (3.4)–(3.6), p. 1055], (3.5) being printed with
`x^{2l+1}` for `x₀^{2l+1}` (`CliffordAnalysis.rieszPotentialFamily_inl_eq_closedForm`, `CK/RieszPotentialClosedForm.lean`).
They are the integrals `H̃_α(x₀,x) = ∫₀^{x₀}[V_α]₀(t,x) dt` [Del07, (3.3), p. 1054], the printed basis `Bₖ∪D̄ B_{k+1}` of Theorem 3.4
is one, and in the plane `(Re z^{k+1},Re(z^{k+1}ē₀e₁))` is a basis of the solid harmonics of degree `k+1` [Del07, Remark 3, p. 1058]
(`CliffordAnalysis.eval_rieszPotentialClosedForm_eq_integral`, `CliffordAnalysis.rieszPrintedBasis`, `CliffordAnalysis.planeRieszBasis`,
`CliffordAnalysis/Axial/RieszPotentialIntegral.lean`).
On `ℝ³` the Fueter polynomials `Fˡ = C(k,l) V_{(k−l,l)}`, `l ≤ k`, and `Fˡe₁+F^{l−1}e₂`, `l ≤ k+1`, are a basis
of the paravector-valued monogenics of degree `k` [Del07, Remark 6, p. 1059], the pairs being paravector-valued because
`[Fˡ]_{e₁} = [F^{l+1}]_{e₂}` by Remark 3 (`CliffordAnalysis.quaternionicFueterBasis`, `CK/QuaternionicFueterBasis.lean`;
the generators there are `e₀`, `e₁`).
Delanghe's algorithm for such bases [Del07, §2, pp. 1051–1053]: for `n ≥ 1`, `∂₀` maps the solid harmonics of
degree `k+1` onto those of degree `k` with kernel the harmonics in the spatial variables, so lifts `Ũₚ`,
`∂₀Ũₚ = Uₚ`, of a basis of the solid harmonics of degree `k` together with a basis of the spatial ones
of degree `k+1` are a basis, and `N(n+1;k+1) = N(n+1;k)+N(n;k+1)`; the lift is the homogeneous part of the
potential `∫₀^{x₀}U−h` above (`CliffordAnalysis.solidHarmonicLiftBasis`,
`CliffordAnalysis.finrank_solidHarmonicSubmodule_succ`, `CK/SolidHarmonicLift.lean`).
In the plane the start is `{Re zᵏ,Im zᵏ}`, `z = x₁+ix₂`, a basis of the harmonics of degree
`k ≥ 1` [Del07, Remark 1, p. 1053] (`CliffordAnalysis.planeHarmonicBasis`, `Scalar/PlaneHarmonic.lean`).
And `D̄` is a
**linear isomorphism from the solid harmonics of degree `k+1` in `n+1` variables onto the
paravector-valued homogeneous monogenics of degree `k`** [Del07, p. 1050 and Lemma 2.1]
(`CliffordAnalysis.solidHarmonicEquivParavectorMonogenic`), with inverse through the potential
`H = (k+1)⁻¹∑ᵥxᵥFᵥ` of [Del07, (2.2)].

#### The one-variable Gegenbauer polynomials

`CliffordAnalysis/Gegenbauer/` is the one-variable theory, built on mathlib alone. The Gegenbauer
polynomials are defined by the three-term recurrence `kCₖ^μ = 2(k+μ−1) t C_{k−1}^μ−(k+2μ−2) C_{k−2}^μ`, `C₀^μ = 1`,
`C₁^μ = 2μt`, for every real `μ` (`ClassicalAnalysis.gegenbauerPolynomial`,
`ClassicalAnalysis/Gegenbauer/Basic.lean`), with their coefficients and the explicit sum
[DLMF, (18.5.10)], degree `k` and leading coefficient `2ᵏ(μ)ₖ/k!` when `(μ)ₖ ≠ 0`, the parity
`Cₖ^μ(−t) = (−1)ᵏCₖ^μ(t)`, the derivative `(d/dt)C_{k+1}^μ = 2μ Cₖ^{μ+1}` and the
differential equation `(1−t²)y′′−(2μ+1)ty′+k(k+2μ)y = 0`
(`ClassicalAnalysis.gegenbauerPolynomial_differentialEquation`).

**Orthogonality and norms on `[−1,1]`.** For `μ > −½` the weight `(1−t²)^{μ−1/2}` is
integrable on `(−1,1)`, and for `k ≠ l`
`∫₋₁¹(1−t²)^{μ−1/2}Cₖ^μ(t) Cₗ^μ(t) dt = 0`
(`ClassicalAnalysis.integral_gegenbauerPolynomial_mul_gegenbauerPolynomial`,
`ClassicalAnalysis/Gegenbauer/Orthogonality.lean`) [DLMF, (18.2.1), Table 18.3.1]; for
`μ > −½`, `μ ≠ 0` the norms are
`∫₋₁¹(1−t²)^{μ−1/2}(Cₖ^μ(t))²dt = (2^{1−2μ}π Γ(k+2μ))/((k+μ) Γ(μ)² k!)`
(`ClassicalAnalysis.integral_gegenbauerPolynomial_sq`) [DLMF, (18.2.5), Table 18.3.1]. Also proved:
the Sturm–Liouville identity (`ClassicalAnalysis.gegenbauerIntegral_sturmLiouville`), the norm
recurrence `(k+1)(k+1+μ)h_{k+1} = (k+μ)(k+2μ)hₖ` for every
`μ > −½` (`ClassicalAnalysis.integral_gegenbauerPolynomial_sq_succ`), and
`h₀ = √π Γ(μ+½)/Γ(μ+1)`
(`ClassicalAnalysis.integral_gegenbauerWeight`). At `μ = 0` the `Cₖ⁰`, `k ≥ 1`, vanish in this
normalization, so the table excludes it.

**Completeness and Legendre.** For `μ > −½`, `μ ≠ 0`, the `Cₖ^μ` span a dense
subspace of `L²([−1,1],(1−t²)^{μ−1/2}dt)`
(`ClassicalAnalysis.span_gegenbauerLp_closure_eq_top`,
`ClassicalAnalysis/Gegenbauer/Completeness.lean`) [DLMF, §18.2(viii)], and the
`Cₖ^μ/√(hₖ)` form a Hilbert basis (`ClassicalAnalysis.gegenbauerHilbertBasis`); they span
the polynomials (`ClassicalAnalysis.span_gegenbauerPolynomial_eq_top`). A
polynomial of degree at most `k` solving the Gegenbauer equation with the leading coefficient
of `Cₖ^μ` is `Cₖ^μ` (`ClassicalAnalysis.eq_gegenbauerPolynomial_of_differentialEquation`),
and `Cₖ^{1/2}(t) = P̃ₖ((1−t)/2)` for mathlib's
`Polynomial.shiftedLegendre` `P̃ₖ` (`ClassicalAnalysis.gegenbauerPolynomial_half_eq_shiftedLegendre`)
— the Legendre polynomials `Pₖ = Cₖ^{1/2}` [DLMF, (18.7.9)]. Mathlib's `P̃ₖ` is
`(−1)ᵏ` times DLMF's `Pₖ*(x) = Pₖ(2x−1)` [DLMF, (18.7.10)], so
`Cₖ^{1/2}(t) = (−1)ᵏP̃ₖ((1+t)/2)` (`ClassicalAnalysis.gegenbauerPolynomial_half_eval_one_add`).

**Rodrigues' formula.** For every real `b`, on `(−1,1)`,
`(dʲ/dtʲ)(1−t²)ᵇ = (1−t²)^{b−j}Rⱼᵇ(t)` with the polynomials
`R₀ᵇ = 1`, `R_{j+1}ᵇ = (1−t²)(Rⱼᵇ)′−2(b−j) t Rⱼᵇ`
(`ClassicalAnalysis.iteratedDeriv_one_sub_sq_rpow`, `ClassicalAnalysis.rodriguesPolynomial`,
`ClassicalAnalysis/Gegenbauer/Rodrigues.lean`), and
`(2μ)ₖRₖ^{k+μ−1/2} = (−2)ᵏ(μ+½)ₖ k! Cₖ^μ` for every real `μ`
(`ClassicalAnalysis.rodriguesPolynomial_gegenbauer`). Hence, on `(−1,1)` and for every real `μ`,

```math
(-2)^k\bigl(\mu+\tfrac12\bigr)_k\,k!\,(1-t^2)^{\mu-1/2}\,C_k^\mu(t)=(2\mu)_k\,\frac{d^k}{dt^k}(1-t^2)^{k+\mu-1/2}
```

(`ClassicalAnalysis.gegenbauerPolynomial_rodrigues_mul`), and wherever `(μ+½)ₖ ≠ 0` — in
particular for `μ > −½` —
`Cₖ^μ(t) = ((−1)ᵏ(2μ)ₖ/(2ᵏk! (μ+½)ₖ))(1−t²)^{1/2−μ}(dᵏ/dtᵏ)(1−t²)^{k+μ−1/2}`,
the constant `1/κₖ` of [DLMF, (18.5.5), Table 18.5.1]
(`ClassicalAnalysis.gegenbauerPolynomial_eq_rodrigues`,
`ClassicalAnalysis.gegenbauerPolynomial_eq_rodrigues_of_lt`), via the Gegenbauer operator of
[DLMF, (18.9.20)]. For
`μ = m+½` it is an identity in `ℝ[t]`,
`(2m+1)ₖ(dᵏ/dtᵏ)(1−t²)^{m+k} = (−2)ᵏ(m+1)ₖ k! (1−t²)ᵐCₖ^{m+1/2}`
(`ClassicalAnalysis.gegenbauerPolynomial_rodrigues_nat`), and for `m = 0` it is Legendre's
`Pₖ = Cₖ^{1/2} = (1/(2ᵏk!))(dᵏ/dtᵏ)(t²−1)ᵏ`
(`ClassicalAnalysis.gegenbauerPolynomial_half_eq_rodrigues`), also written through mathlib's
`P̃ₖ` (`ClassicalAnalysis.shiftedLegendre_comp_eq_rodrigues`). At `μ = 0` the identity
reads `0 = 0` for `k ≥ 1`; the Chebyshev polynomials take over,
`Rₖ^{k−1/2} = (−2)ᵏ(½)ₖTₖ`, and `Cₙ¹ = Uₙ`
(`ClassicalAnalysis.rodriguesPolynomial_chebyshev_T`,
`ClassicalAnalysis.gegenbauerPolynomial_one_eq_chebyshev_U`). The iterated derivative is
`(dʲ/dtʲ)C_{k+j}^μ = 2ʲ(μ)ⱼCₖ^{μ+j}` for every real `μ`
(`ClassicalAnalysis.iterate_derivative_gegenbauerPolynomial`).

With `L_{k,n} = Cₖ^{(n−2)/2}/Cₖ^{(n−2)/2}(1)` for `n = m+1 ≥ 3` and `L_{k,2} = Tₖ`, the
normalization of [BDS82, 11.1.2, p. 66] (see the zonal harmonics below), both formulas printed
there hold: Rodrigues' formula
`L_{k,m+1}(t) = (−½)ᵏ(Γ(m/2)/Γ(k+m/2))(1−t²)^{(2−m)/2}(dᵏ/dtᵏ)(1−t²)^{k+(m−2)/2}`
on `(−1,1)` (`ClassicalAnalysis.gegenbauerPolynomial_div_eval_one_eq_rodrigues` for `m ≥ 2`,
`ClassicalAnalysis.chebyshev_T_eq_rodrigues` for `m = 1`), and the derivative formula
`L_{k−j,2j+m+1}(t) = (N(m+1,k)/N(2j+m+1,k−j))(Γ((m+1)/2)/Γ(j+(m+1)/2))2^{−j}L_{k,m+1}^{(j)}(t)`
for `j ≤ k` (`ClassicalAnalysis.gegenbauerPolynomial_div_eval_one_eq_iterate_derivative` for
`m ≥ 2`; `ClassicalAnalysis.gegenbauerPolynomial_div_eval_one_eq_iterate_derivative_chebyshev_T`
for `m = 1`, `j ≥ 1`), with `N` the closed form printed on the same page
(`ClassicalAnalysis.harmonicDimensionFormula`), for which
`(n−2)N(n,k) = (2k+n−2) Cₖ^{(n−2)/2}(1)`
(`ClassicalAnalysis.sub_two_mul_harmonicDimensionFormula`). **The source's Rodrigues formula has
two typos**: the factor `Γ(m/2)` is printed `Γ(n/2)`, with `n` undefined, and the
exponent `k+(m−2)/2` is typeset as `(k+(m−2))/2`, which fails already at `m = 2`, `k = 1`
(`ClassicalAnalysis.gegenbauerPolynomial_div_eval_one_ne_printedRodrigues`; see
[Errors found in the sources](#errors-found-in-the-sources)).

**The generating function** [DLMF, (18.12.4)]. For every real `μ`, every `t ∈ [−1,1]` and
every `|z| < 1`,

```math
\sum_{k=0}^\infty C_k^\mu(t)\,z^k=(1-2tz+z^2)^{-\mu}
```

(`ClassicalAnalysis.hasSum_gegenbauerPolynomial_eval_mul_pow_of_abs_le_one`,
`ClassicalAnalysis/Gegenbauer/GeneratingFunction.lean`), and for every real `t` and real or complex
`z` with `|z|(2|t|+|z|) < 1` (`ClassicalAnalysis.hasSum_gegenbauerPolynomial_eval_mul_pow`,
`ClassicalAnalysis.hasSum_gegenbauerPolynomial_eval_mul_pow_complex`). For `t ∈ [−1,1]` and
`|w| < 1`, `1−2tw+w²` avoids `(−∞,0]`
(`ClassicalAnalysis.one_sub_two_mul_add_sq_mem_slitPlane`). At `t = 1` it is `(1−z)^{−2μ}`, which gives
`Cₖ^μ(1) = (2μ)ₖ/k!` again
(`CliffordAnalysis.gegenbauerPolynomial_eval_one_of_generatingFunction`,
`CliffordAnalysis/IndependentProofs/GegenbauerValueAtOne.lean`).

#### CK extensions of the Fischer pieces

For `M` homogeneous monogenic of degree `k` on `ℝⁿ`, write `D(XᵗM) = −κₜX^{t−1}M`,
so `κₜ = t` for even `t` and `t+2k+n−1` for odd `t`. The Dirac iterates of `XˢM` vanish from
order `s+1` on, and the CK extension is the finite series

```math
\mathrm{CK}(X^sM)=\sum_{j=0}^{s}\frac{\kappa_s\kappa_{s-1}\cdots\kappa_{s-j+1}}{j!}\,x_0^j\,X^{s-j}M
\qquad(\texttt{CliffordAnalysis.ckExtension\_polynomialPositionPower}),
```

[DSS92, III.2.2, Theorem 2.2.1] in series form. The source states it in closed form through the
Gegenbauer polynomials `Cₛ^μ`, defined here by their explicit sum (`CliffordAnalysis.gegenbauer`;
mathlib has none), and that form is proved too: with `μ = (n−1)/2+k`,
`Gₛ^μ(x₀,R) = rˢCₛ^μ(x₀/r)` for `R = r² = x₀²+|x|²` (`CliffordAnalysis.eval_ckGegenbauer`)
and the source's constants `Aₖˢ` (Remark 2.2.2 (1)),

```math
\mathrm{CK}(X^sM)=A_k^s\Bigl(G_s^\mu+\frac{2\mu}{s+2\mu}\,G_{s-1}^{\mu+1}\,X\Bigr)M
```

(`CliffordAnalysis.ckExtension_polynomialPositionPower_eq_ckGegenbauerExtension`,
`CliffordAnalysis/CK/Gegenbauer.lean`), for `n+2k ≥ 2`: at `n = 1`, `k = 0` the Gegenbauer normalization degenerates, and the series form covers
that case.

The explicit sum is the recurrence-defined polynomial of
[The one-variable Gegenbauer polynomials](#the-one-variable-gegenbauer-polynomials)
(`CliffordAnalysis.gegenbauer_eq_gegenbauerPolynomial`,
`CliffordAnalysis/CK/GegenbauerClassical.lean`), so the closed form is literally the source's.
**The source's equation for `A` has a sign error.** In the proof of Theorem 2.2.1 [DSS92, III.2.2,
p. 313] the equation for `A(cos θ)` is printed as
`(1−t²)A′′−(2k+m)tA′−s(2k+s+m−1)A = 0`, and the solution given is `A = λCₛ^μ` with
`μ = (m−1)/2+k`. With the minus sign `C₁^μ` is not a solution unless `μ = 0` or `μ = −½`
(`ClassicalAnalysis.gegenbauerPolynomial_one_not_printedEquation`); with `+s(s+2μ)A` it is the
Gegenbauer equation, which every `Cₛ^μ` satisfies. The theorem's conclusion is unaffected; it
is the closed form proved above (see
[Errors found in the sources](#errors-found-in-the-sources)).

Carrying the Fischer decomposition across CK gives the decomposition of the homogeneous
CK-monogenics [DSS92, III.2.2, Theorem 2.2.3 (i)]: for `0 < n`, the degree-`d` CK-monogenic
polynomials are the internal direct sum of the pieces `CK(XˢM_{d−s})`
(`CliffordAnalysis.ckPositionMonogenicPiece_iSupIndep`,
`CliffordAnalysis.iSup_ckPositionMonogenicPiece`, `CliffordAnalysis/CK/PositionPowerExtension.lean`). CK polynomials are realized as functions on
`ℝ×ℝⁿ` (`CliffordAnalysis.ckRealize`), faithfully and compatibly with the
CK operators (`CliffordAnalysis.ckRealize_injective`, `CliffordAnalysis.smoothCKDirac_ckRealize`).
Realized, pieces with different `k` are orthogonal in the Gaussian pairing on
`ℝ×ℝⁿ`: for `M`, `N` homogeneous monogenic of degrees `k ≠ l` and all
`s`, `t`,
`∫∫e^{−x₀²/2}e^{−|x|²/2} conj(CK(XˢM)) CK(XᵗN) = 0`
(`CliffordAnalysis.ckGaussianInner_ckExtension_polynomialPositionPower_eq_zero_of_ne`,
`CliffordAnalysis/Axial/CKFischerOrthogonality.lean`) — and in `L²(Sⁿ)`,
`∫_{Sⁿ}conj(CK(XˢM)) CK(XᵗN) dσ = 0`
(`CliffordAnalysis.ckSphereInner_ckExtension_polynomialPositionPower_eq_zero_of_ne`): [DSS92, III.2.2,
Theorem 2.2.3 (ii)]. The Gaussian pairing is a positive multiple of the sphere pairing
(`CliffordAnalysis.ckGaussianInner_eq_smul_ckSphereInner`).

**Abel's lemma** [DSS92, III.2.2, Theorem 2.2.4, p. 316]: for `Pₖ` homogeneous monogenic and a real power series
`F(x) = ∑ₛcₛxˢ` in the vector variable with `∑ₛ|cₛ|rˢ < ∞` for every `r < R`, the series
`∑ₛcₛ CK(xˢPₖ)` converges and is monogenic on `|x₀|+|x| < R`, is `F(x)Pₖ(x)` on `x₀ = 0`, and is the
only monogenic function there with these values, `n ≥ 1` (`CliffordAnalysis.smoothCKMonogenicOnNhd_abelSeries`,
`CliffordAnalysis.abelSeries_zero_fst`, `CliffordAnalysis.eqOn_abelSeries`, `CliffordAnalysis/CKSmooth/AbelLemma.lean`).
The coefficients `∏_{i<j}κ(s−i)/j!` of `x₀ʲx^{s−j}Pₖ` in `CK(xˢPₖ)` are at most
`(s+c)ᶜC(s,j)`, `c = 2k+n−1`, so `|CK(xˢPₖ)(x₀,x)| ≤ K(s+c)ᶜ(|x₀|+|x|)ˢ|Pₖ(x)|`
(`CliffordAnalysis.norm_abelTerm_le`), and the polynomial factor does not change the radius. The source takes `R = 1` and
the unit ball, through a bound on the Gegenbauer polynomials.

**The generalized CK extension of `A₀(x₀)Pₖ(x)`** [DSS92, II.5.1, Theorem 5.1.1, pp. 265–267], for a one-dimensional
axis in the `(x₀,x)` model: since `CK(xˢPₖ)` has the term `x₀ˢPₖ(x)` with coefficient `Pₖ(s)/s! ≥ 1`,
`Pₖ(s) = κ(1)⋯κ(s)`, the series `f = ∑ₛcₛ (s!/Pₖ(s)) CK(xˢPₖ)(x₀−t₀,x)` is, for
`A₀(x₀) = ∑ₛcₛ(x₀−t₀)ˢ` with `∑ₛ|cₛ|rˢ < ∞` for `r < R`, monogenic on `|x₀−t₀|+|x| < R` by Abel's lemma,
and `A₀` is its Taylor coefficient: `ρ^{−k}f(x₀,ρξ) → A₀(x₀)Pₖ(ξ)` as `ρ → 0+`
(`CliffordAnalysis.smoothCKMonogenicOnNhd_generalizedTaylorFunctionSeries`,
`CliffordAnalysis.tendsto_generalizedTaylorFunctionSeries`,
`CliffordAnalysis/CKSmooth/GeneralizedTaylorFunction.lean`). The source splits
`ℝᵐ = ℝᵖ×ℝ^q` with the Dirac operator `∂ₓ+∂_y`; here
`q = 1` and the operator is `∂₀+D`. For an axis of any dimension and
`A₀(y) = ∑_{α}yᵅa_α` a power series in the axis variables, the series
`∑_{α}GCK(P yᵅa_α)` of polynomial extensions is monogenic near `0`
(`CliffordAnalysis.generalizedCKPowerSeries_monogenic`,
`CliffordAnalysis/Harmonic/GeneralizedCKPowerSeries.lean`), with Taylor coefficient `A₀`:
`ρ^{−k}f(ρx_S,y) → P(x)A₀(y)` as `ρ → 0+`
(`CliffordAnalysis.tendsto_generalizedCKPowerSeries_blockScale`).

#### The Fueter–Sce theorem

For odd `n = 2m+1`, **`Δ_{n+1}ᵐ(x₀+x)ᵏ` is CK-monogenic**
(`CliffordAnalysis.ckDirac_ckLaplacian_iterate_ckPosition_pow`, `CliffordAnalysis/CK/FueterSce.lean`):
Sce's form of Fueter's theorem [DDG23, (1.2), p. 2; Theorems 3.2–3.3, pp. 8–9] for the holomorphic
powers `zᵏ`, on polynomials. It is therefore the CK extension of its own boundary value
(`CliffordAnalysis.ckLaplacian_iterate_ckPosition_pow_eq_ckExtension`).
`CliffordAnalysis/Examples/FueterSce.lean` shows the statement is not vacuous:
for `n = 3`, `∂₀Δ(x₀+x)³ = −12`.

The polynomial is also identified. For `m ≥ 1` and `k = s+2m`,

```math
\Delta_{n+1}^m(x_0+x)^{s+2m}=c(m,s)\,\mathrm{CK}(x^s),\qquad
c(m,s)=(-2)^m\,m!\prod_{i\lt m}\bigl(2\lfloor s/2\rfloor+2+2i\bigr)
```

(`CliffordAnalysis.ckLaplacian_iterate_ckPosition_pow_eq_smul_ckExtension`), and so, through
`CliffordAnalysis/CK/Gegenbauer.lean`, in the Gegenbauer form of [DSS92, III.2.2] with `μ = m`
(`CliffordAnalysis.ckLaplacian_iterate_ckPosition_pow_eq_smul_ckGegenbauerExtension`); for `n = 3`,
`Δ(x₀+x)³ = −4 CK(x)`. [DDG23, Theorem 4.2] expresses the same polynomial
through the *generalized* CK extension from the real line. For `x₀ᵏ` that extension is the
**Appell polynomial**
`Qₖ = ∑_{a+b=k}(k!/(a! P(b)))x₀ᵃxᵇ`, `P(b) = κ(1)⋯κ(b)`
[DDG23, (4.8), p. 14] (`CliffordAnalysis.ckAppellPolynomial`, `CliffordAnalysis/Axial/AppellPolynomial.lean`): for `n ≥ 1` it is
`(k!/P(k)) CK(xᵏ)`, so monogenic, with `½(∂₀−D)Q_{k+1} = (k+1)Qₖ`, equal to `x₀ᵏ` on the
axis, and **the only axial monogenic polynomial equal to `x₀ᵏ` on the axis**
(`CliffordAnalysis.ckConjugateDirac_ckAppellPolynomial`, `CliffordAnalysis.ckAxialSum_eq_ckAppellPolynomial`); and
`Δᵐ(x₀+x)^{k+2m} = c(m,k)(P(k)/k!)Qₖ` [DDG23, Corollary 4.9, p. 14]
(`CliffordAnalysis.ckLaplacian_iterate_ckPosition_pow_eq_smul_ckAppellPolynomial`). It is also **the mean of the plane waves**
`∫_{S^{n−1}}(x₀+⟨x,ω⟩ω)ᵏ dσ(ω) = σ(S^{n−1}) Qₖ(x₀,x)` [DDG23, Corollary 5.4, p. 16]
(`CliffordAnalysis.integral_planeWave_pow_eq_ckAppellPolynomial`, `CliffordAnalysis/Axial/AppellPlaneWave.lean`), from the sphere
moments and their recursion. The analytic theorem, for smooth axial data, is in
[Axial functions and the smooth Fueter–Sce theorem](#axial-functions-and-the-smooth-fuetersce-theorem).

**Sommen's generalization.** For odd `n = 2m+1` and `Pₖ` a homogeneous monogenic polynomial of
degree `k` in the `n` spatial variables (an inner spherical monogenic),
**`Δ_{n+1}^{k+m}[(x₀+x)ʲPₖ]` is CK-monogenic**
(`CliffordAnalysis.ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift`,
`CliffordAnalysis/CK/Sommen.lean`) — [Som00, Theorem 1, p. 900], on polynomials, for the powers
`zʲ`; at `k = 0`, `P₀ = 1` it is the theorem above, following [Som00, §3, p. 901]. The Dirac constants on `xᵇPₖ` for degree
`k` are the degree-`0` constants of dimension `n+2k`
(`CliffordAnalysis.positionPowerDiracConstant_eq_add_two_mul`). For `m+k ≥ 1` the
polynomial is `c(m+k,s) CK(xˢPₖ)` with the same constant, `j = s+2(m+k)`
(`CliffordAnalysis.ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_smul_ckExtension`), in
Gegenbauer form with `μ = (n−1)/2+k`, and so nonzero whenever `Pₖ` is
(`CliffordAnalysis.ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_ne_zero`); the source states
monogenicity only. `CliffordAnalysis/Examples/Sommen.lean` gives `Δ²[(x₀+x)⁴P₁] = 64 CK(P₁)`
for `n = 3` and a nonzero `P₁` from the dimension count. Odd `n` is a hypothesis.

### Smooth functions and the local theory

<details>
<summary>Modules</summary>

- `CliffordAnalysis/Smooth/Basic.lean` — coordinate-wise smoothness, `CliffordSmooth`, `CliffordContDiff`
- `CliffordAnalysis/Smooth/BasisIndependence.lean` — `CliffordSmooth` does not depend on the chosen basis or norm
- `CliffordAnalysis/Smooth/CauchyKernel.lean` — Cauchy kernel monogenic and harmonic
- `CliffordAnalysis/Smooth/Derivative.lean` — coordinate derivative `smoothPartial`
- `CliffordAnalysis/Smooth/Dirac.lean` — smooth Dirac operator; polynomial monogenic transfer
- `CliffordAnalysis/Smooth/Euler.lean` — smooth Euler operator relations and identity; [E, D] = −D for C² functions
- `CliffordAnalysis/Smooth/FDeriv.lean` — `smoothPartial` as Fréchet derivative; Clairaut
- `CliffordAnalysis/Smooth/Inversion.lean` — inversion `I*` preserves monogenicity, `I^{*2} = −1`
- `CliffordAnalysis/Smooth/Laplacian.lean` — mathlib Laplacian, `D² = −Δ`, harmonicity
- `CliffordAnalysis/Smooth/Local.lean` — local smoothness and monogenicity on open sets
- `CliffordAnalysis/Smooth/SpinorForms/SpinorFormsSmooth.lean` — smooth Cl_{0,m}-valued forms on ℝ^m: d² = 0, ∂_x ⌟ df = Df [DSS92, IV.2]
- `CliffordAnalysis/Smooth/SpinorForms/SpinorFormsLocal.lean` — forms on an open Ω: d² = 0, M^0(Ω) the monogenic functions, d M^k(Ω) ⊆ M^{k+1}(Ω) [DSS92, IV.2–IV.4]
- `CliffordAnalysis/Smooth/SpinorForms/SpinorFormsDegreeZero.lean` — degree 0 of the monogenic complex on ℝ^m: the closed monogenic 0-forms are the constants [DSS92, IV.4]
- `CliffordAnalysis/Smooth/PolynomialRealization.lean` — polynomial realization commutes with derivatives
- `CliffordAnalysis/Smooth/CliffordGegenbauerHermiteLimit.lean` — Theorem 1 of III.1.2.4 as stated: (−1/√(2α))^s C^α_{s,n,k}(x/√(2α)) M(x) → H_s(M) locally uniformly on ℝⁿ as α → ∞, for M homogeneous monogenic [DSS92, III.1.2.4, Theorem 1]
- `CliffordAnalysis/Smooth/RightDirac.lean` — smooth right Dirac operator
- `CliffordAnalysis/Smooth/ScalarHarmonic.lean` — scalar harmonic polynomials realize harmonic
- `ClassicalAnalysis/ScaleInvariantHarmonic.lean` — dilation-invariant harmonic functions are constant
- `CliffordAnalysis/Smooth/SeparatelyMonogenic.lean` — separately monogenic functions on ℝ² × ⋯ × ℝ² iff each I^σ g is holomorphic in z^σ; g = ∑ Φ^σ h_σ [DSS92, II.3.5]
- `CliffordAnalysis/Smooth/SeparatelyMonogenicPlanar.lean` — separately monogenic functions on ℝ²ⁿ in polar coordinates: z₁^{γ₁}⋯z_n^{γ_n} C separately monogenic, ω_j e^{i_jθk} = e^{−(k+1)i_jθ}e_{2j−1} [DSS92, II.3.3, II.3.4.2]
- `CliffordAnalysis/Smooth/SphereReflection.lean` — hyperplane, sphere and `(p,w)` reflections
- `CliffordAnalysis/Smooth/TwoSided.lean` — two-sided monogenicity, local harmonicity
- `CliffordAnalysis/Spherical/HomogeneousMonogenic.lean` — homogeneous monogenic off origin is polynomial
- `CliffordAnalysis/Spherical/OuterMonogenic.lean` — outer spherical monogenics, `M⁺(k) ≅ M⁻(k)`
- `CliffordAnalysis/Spherical/SphericalTransform.lean` — the spherical transform, left to right monogenic
- `CliffordAnalysis/Spherical/DiracSpherical.lean` — the spherical form D = ω(∂_r + Γ/r)
- `CliffordAnalysis/Spherical/CauchyKernelSingularity.lean` — E(x − a), |a| = 1, monogenic in the ball, not square integrable

</details>

#### Smooth Euclidean realization

The `CliffordAnalysis/Smooth/` layer provides the first exact bridge from the algebraic polynomial theory to ordinary Euclidean functions.

No arbitrary norm is chosen on `EuclideanCliffordAlgebra n`. Instead, the finite real basis

```text
euclideanCliffordBasis n :
  Module.Basis (Finset (Fin n)) ℝ (EuclideanCliffordAlgebra n)
```

is used to transport Clifford values to the finite Pi-space `Finset (Fin n) → ℝ`. A Clifford-valued map

```text
f : (Fin n → ℝ) → EuclideanCliffordAlgebra n
```

is declared smooth exactly when this canonical coordinate representation is `C^∞`.

Scalar polynomial realization is

```text
scalarPolynomialRealize :
  MvPolynomial (Fin n) ℝ →ₗ[ℝ] ((Fin n → ℝ) → ℝ)
```

and the central scalar derivative theorem proves

```math
\partial_i(p^\sharp)=(\partial_i p)^\sharp.
```

Clifford-valued polynomial realization is defined by tensor-product linearity with

```math
(a\otimes p)^\sharp(x)=p(x)\,a.
```

Realization commutes with every coordinate derivative (`CliffordAnalysis.smoothPartial_cliffordPolynomialRealize`). The smooth Euclidean Dirac operator uses the same left action convention as the polynomial theory, and the main bridge theorem

```text
CliffordAnalysis.smoothDirac_cliffordPolynomialRealize
```

proves

```math
D_{\mathrm{smooth}}(P^\sharp)
=
(D_{\mathrm{poly}}P)^\sharp.
```

Every realized Clifford polynomial is smooth, and `CliffordAnalysis.polynomialMonogenic_realize_smoothMonogenic` gives the forward implication below. Realization is injective (`CliffordAnalysis.cliffordPolynomialRealize_injective`), so the transfer is an equivalence, `CliffordAnalysis.polynomialMonogenic_iff_realize_smoothMonogenic`:

```math
D_{\mathrm{poly}}P=0
\iff
P^\sharp\text{ is smooth and }D_{\mathrm{smooth}}P^\sharp=0,
```

and polynomial monogenics embed into smooth monogenic functions.

#### Smooth Dirac square and mathlib's Laplacian

The coordinate derivative `smoothPartial` differentiates along an affine coordinate line, one Clifford basis coordinate at a time. `CliffordAnalysis/Smooth/FDeriv.lean` identifies it with the Fréchet derivative of the coordinate representation,

```math
(\partial_i f)^\flat(x)=\mathrm{fderiv}_{\mathbb R}\,f^\flat(x)\,e_i,
```

where `f^♭` is the finite real coordinate map of `f`. Coordinate derivatives preserve smoothness (`CliffordSmooth.smoothPartial`), commute with real-linear operations on the Clifford coefficient — in particular with left Clifford multiplication (`smoothPartial_clifford_smul`) —, and commute with each other (`smoothPartial_comm`).

The Laplacian is *not* redefined. `CliffordAnalysis.smoothLaplacian` is mathlib's `InnerProductSpace.laplacian` of the coordinate representation, read on `EuclideanSpace ℝ (Fin n)` through the canonical continuous linear equivalence `euclideanSpaceEquiv`. The coordinate formula

```math
\Delta=\sum_i\partial_i\partial_i
```

is a theorem, `CliffordAnalysis.smoothLaplacian_eq_sum`.

The main theorem of the smooth layer is `CliffordAnalysis.smoothDirac_sq`:

```math
D_{\mathrm{smooth}}(D_{\mathrm{smooth}}f)=-\Delta f
\qquad\text{for every smooth }f,
```

with `Δ` mathlib's Laplacian. It is the abstract `CliffordAnalysis.dirac_sq` *instantiated* on the Clifford submodule `smoothCliffordSubmodule` of smooth functions, where the coordinate derivatives restrict to Clifford-linear endomorphisms `smoothPartialLinear`. The Clifford double sum is proved exactly once in the library, in `CliffordFrame.contract_symmetric`.

The identity also holds at its classical regularity, `C²`: `CliffordAnalysis.smoothDirac_sq_of_cliffordContDiff` states `D_{smooth}(D_{smooth}f) = −Δf` for every `f` with `CliffordContDiff 2 f`. The derivative layer is proved at the regularity each fact needs — linearity of `∂ᵢ` for `C¹` functions, Clairaut's theorem `smoothPartial_comm_of_cliffordContDiff` for `C²` ones — and every `C^∞` statement is its special case.

Three consequences close the loop with the rest of the library:

- `CliffordAnalysis.SmoothMonogenic.harmonicAt`: a smooth monogenic function is harmonic in mathlib's sense, `InnerProductSpace.HarmonicAt`, at every point; `CliffordAnalysis.polynomialMonogenic_harmonicAt` states this for realized polynomial monogenics.
- `CliffordAnalysis.smoothLaplacian_cliffordPolynomialRealize`: realization intertwines the polynomial Laplacian of this library with mathlib's Laplacian.
- `CliffordAnalysis.laplacian_scalarRealizeL2` and `CliffordAnalysis.scalarHarmonic_iff_laplacian_scalarRealizeL2_eq_zero` (`Smooth/ScalarHarmonic.lean`): the same for the scalar Laplacian of real polynomials, so scalar harmonic polynomials realize as harmonic functions.

#### Local theory on an open set

The smooth layer above is global: `CliffordSmooth` means `C^∞` on all of `ℝⁿ`.
`CliffordAnalysis/Smooth/Local.lean` localizes it, with `CliffordSmoothAt`, `CliffordSmoothOn`
and `SmoothMonogenicOnNhd` on a set `Ω`, and `@[simp]` lemmas identifying the global notions with
the case `Ω = univ`. Openness of `Ω` is an explicit hypothesis on the theorems, not part of the
definitions.

`CliffordAnalysis.SmoothMonogenicOnNhd.harmonicOnNhd`: a function monogenic on `Ω` is harmonic on
`Ω`, against mathlib's `InnerProductSpace.HarmonicOnNhd`.

Both local theorems also hold at `C²`: `CliffordAnalysis.CliffordContDiffOn.smoothDirac_smoothDirac_eqOn`
gives `D² f = −Δf` on an open `Ω` for `f` that is `C²` on `Ω`, and
`CliffordAnalysis.CliffordContDiffOn.harmonicOnNhd` gives: if `f` is `C²` on an open `Ω`
and `Df = 0` there, then `f` is harmonic on `Ω`. The monogenicity predicates themselves stay `C^∞`, and lose nothing: a `C¹`
function with `Df = 0` is `C^∞` (`CliffordAnalysis.smoothMonogenicOnNhd_of_cliffordContDiffOn_one`, below).

#### The Cauchy kernel, the inversion and reflections in spheres

The Cauchy kernel `E(x) = x/|x|ⁿ` (`CliffordAnalysis.cauchyKernel`) — the source's `x̄/(Aₙ|x|ⁿ)` times `−Aₙ`, since `x̄ = −x` —
is left and right monogenic, hence harmonic, on `ℝⁿ∖{0}` [DSS92, II.0.2.2]
(`Smooth/CauchyKernel.lean`: `CliffordAnalysis.smoothMonogenicOnNhd_cauchyKernel`,
`CliffordAnalysis.smoothTwoSidedMonogenicOnNhd_cauchyKernel`, `CliffordAnalysis.harmonicOnNhd_cauchyKernel`),
and for `n ≥ 2` it vanishes at infinity (`CliffordAnalysis.tendsto_cauchyKernel_cocompact`). The
distributional identity `DE = ED = δ`, for the kernel normalized by `−σ(S^{n−1})⁻¹`, is
in the distribution layer (see *Clifford-valued distributions* below).

The inversion `I*f(x) = E(x) f(x/|x|²)` [DSS92, II.1.9.2] preserves monogenicity:

```math
D(I^*f)(x)=-|x|^{-n-2}\,x\,(Df)\bigl(x/|x|^2\bigr)
\qquad(\texttt{CliffordAnalysis.smoothDirac\_smoothInversion\_apply}),
```

so `I*f` is monogenic at `x ≠ 0` whenever `f` is monogenic at `x/|x|²`, and near the inverted
set (`CliffordAnalysis.SmoothMonogenicOnNhd.smoothInversion`); moreover `I^{*2} = −1`
(`CliffordAnalysis.smoothInversion_smoothInversion`, `Smooth/Inversion.lean`), and for `n ≥ 2`, `I*f → 0` at infinity when
`f` is continuous at `0` (`CliffordAnalysis.tendsto_smoothInversion_cocompact`).

The reflections of a function in an arbitrary hyperplane and in an arbitrary sphere,
`w f(y+w(x−y)w)` and `R^{n−1}E(x−u) f(u+R²(x−u)/|x−u|²)`, preserve
monogenicity [DSS92, II.1.9]
(`CliffordAnalysis.SmoothMonogenicOnNhd.smoothHyperplaneReflection`,
`CliffordAnalysis.SmoothMonogenicOnNhd.smoothSphereReflection`); and the hyperplane reflection is the limit, as `R → ∞`, of the
reflections in the spheres of radius `R` centred at `−Rw`, all through the origin
(`CliffordAnalysis.tendsto_smoothSphereReflection_atTop`, `Smooth/SphereReflection.lean`),
pointwise and coordinatewise. The source's single formula for oriented spheres and hyperplanes,
parametrized by `(p,w)` with `p = 1/R`,
`R_{(p,w)}f(x) = E(px+w) f((wxw−p|x|²w)/|px+w|²)`
(`CliffordAnalysis.smoothSphericalReflection`), is the hyperplane reflection at `p = 0` and the
sphere reflection for `p > 0`, changes sign under `(p,w) ↦ (−p,−w)`, preserves
monogenicity for every `p`, and is continuous through `p = 0`
(`CliffordAnalysis.SmoothMonogenicOnNhd.smoothSphericalReflection`,
`CliffordAnalysis.tendsto_smoothSphericalReflection_zero`). The printed formula has
`+|x|²pw`; the sign here is the one that reduces to the sphere reflection (see
[Errors found in the sources](#errors-found-in-the-sources)).

#### Outer spherical monogenics and the smooth operator relations

An **outer spherical monogenic of order `k`** [DSS92, II.1.1, Definition (2)] is monogenic on
`ℝⁿ∖{0}` and positively homogeneous of degree `−(k+n−1)`
(`CliffordAnalysis.IsOuterSphericalMonogenic`). The inversion sends inner spherical monogenics of
order `k` to outer ones (`CliffordAnalysis.isOuterSphericalMonogenic_smoothInversion`, `Spherical/OuterMonogenic.lean`), with the
Cauchy kernel the case `k = 0`, and for `n ≥ 1` it is a real-linear injection of the inner ones into
the subspace of outer ones (`CliffordAnalysis.smoothInversionLinear_injective`) — the forward half
of the isomorphism `M⁺(k) ≅ M⁻(k)` of [DSS92, II.1.2, Remark (5)].

**The converse holds for `n ≥ 2`**: every outer spherical monogenic of order `k` is `I*` of an
inner one (`CliffordAnalysis.exists_eq_smoothInversion_of_isOuterSphericalMonogenic`), so

```math
I^*:\ M^+(k)\ \xrightarrow{\ \cong\ }\ M^-(k),\qquad \dim M^-(k)=2^n\binom{n+k-2}{k}
```

(`CliffordAnalysis.smoothInversionLinearEquiv`, `CliffordAnalysis.finrank_outerSphericalMonogenic`).
They are spanned by the derivatives of the Cauchy kernel [BDS82, 12.1.6, p. 87], `n ≥ 2`: an outer spherical
monogenic of order `k` is `∑ᵢ∂_{i₁}⋯∂_{iₖ}E(x) cᵢ` off the origin, the `cᵢ` integrals of
it against polynomials over the sphere — Cauchy's formula outside `|y| = R`, the expansion
`E(x−y) = ∑ⱼqⱼ(y,x)` integrated termwise, and homogeneity in `R`
(`CliffordAnalysis.exists_eq_sum_cauchyKernelPartial_of_isOuterSphericalMonogenic`, `FunctionTheory/OuterBasis.lean`); and
each `∂_{i₁}⋯∂_{iₖ}E c` is an outer spherical monogenic of order `k` [BDS82, 12.1.5, p. 87],
coordinate derivatives of monogenic functions being monogenic, so `M⁻(k) = span {∂_{i₁}⋯∂_{iₖ}E c}`
(`CliffordAnalysis.isOuterSphericalMonogenic_cauchyKernelPartial`,
`CliffordAnalysis.outerSphericalMonogenicSubmodule_eq_span_cauchyKernelPartial`), the `∂_{i₁}⋯∂_{iₖ}E`
being right monogenic as well (`CliffordAnalysis.smoothRightMonogenicOnNhd_cauchyKernelPartial_one`).
Right monogenicity trades `∂₀` for the spatial derivatives, `∂₀F = ∑ⱼ∂ⱼF eⱼe₀`, so the
`∂_{i₁}⋯∂_{iₖ}E e_S` with `1 ≤ i₁ ≤ … ≤ iₖ ≤ n` already span; there are
`2^{n+1}C(n+k−1,k) = dim M⁻(k)` of them, so they are **a basis of `M⁻(k)`** [BDS82, 12.1.6, p. 87]
(`CliffordAnalysis.outerCauchyKernelBasis`, `CliffordAnalysis.linearIndependent_outerCauchyKernelFamily`). Under the
flux pairing they are mutually orthogonal, `∫_{|y|=R}∂_{I}E dσ ∂_{J}E = 0`, the flux being
independent of `R` and homogeneous in it [BDS82, 11.4.5, p. 81]
(`CliffordAnalysis.ballFluxMul_cauchyKernelPartial_eq_zero`), as are two-sided entire monogenics [BDS82, 11.2.4, p. 69]
(`CliffordAnalysis.ballFluxMul_eq_zero_of_entire`).
Against the inner ones the derivatives of `E` read off Taylor coefficients: for `V` entire monogenic and homogeneous
of degree `k`, `V(x) = ∑_{I}(∏ⱼ(−x_{iⱼ}))/k! (−σ⁻¹)∫_{|y|=R}∂_{I}E dσ V` on every
sphere, and the flux of `∂_{I}E` against `V` vanishes for `|I| ≠ k` [DSS92, II.1.5.7 (i), p. 176]
(`CliffordAnalysis.cliffordCoordinates_eq_sum_ballFluxMul_cauchyKernelPartial_of_pos`,
`CliffordAnalysis.ballFluxMul_cauchyKernelPartial_eq_zero_of_ne`, `CliffordAnalysis/FunctionTheory/InnerFlux.lean`).
Two results used here stand on their own: a function monogenic and homogeneous of degree `k` on
`ℝⁿ∖{0}` is an inner spherical monogenic there
(`CliffordAnalysis.SmoothMonogenicOnNhd.exists_homogeneousMonogenic_eqOn`, `Spherical/HomogeneousMonogenic.lean`),
and a harmonic function on `ℝⁿ∖{0}` invariant under dilations is constant for `n ≥ 2`
(`ClassicalAnalysis.exists_const_of_harmonicOnNhd_of_scaleInvariant`, `ClassicalAnalysis/ScaleInvariantHarmonic.lean`).
For `n = 1` the converse is false: the indicator of the positive
half-line is outer of order `0` and is not an inversion
(`CliffordAnalysis.not_surjective_smoothInversionLinear_one`).

Conjugation turns left monogenic functions into right monogenic ones, the main involution
anticommuting with `D` and reversion exchanging `D` and `Dᵣ`; so the **spherical transform**
`sf(u) = conj(I*f(u)) = conj(u/|u|ⁿ f(u/|u|²))` of a function monogenic in `B(0,R)` is right
monogenic in `|u| > 1/R`, and conversely [BDS82, 13.3, 13.6, pp. 103–105]. The source's transform, its `D̄ᵤ` acting on the whole
product `f̄(1/ū)|u|^{1−m}`, is `conj(I*(f+2Ef/(m−1)))`, so it agrees with this one up to the factor `1+2a/(m−1)` on
homogeneous `f` of degree `a`; as printed it is the flux `∫_{|y|=R}f̄(y) dσ_y s(y,u)` against a kernel with the expansions (13.2),
(13.4) [BDS82, 13.2–13.3, pp. 102–104] (`CliffordAnalysis.sphericalTransformDirac_eq`, `CliffordAnalysis.ballFluxMul_sphericalKernel`,
`CliffordAnalysis/Harmonic/SphericalTransformIntegral.lean`); it is right monogenic and vanishes at infinity, its kernel is monogenic in both
variables, outside a ball `∫_{|y|=R}ḡ dσ_y s(y,u) = −sg(u)` [BDS82, 13.6, p. 105], and with it the weights of 13.10 cancel,
`∑ₖ((m−1)/(m+2k−1))s(Pₖf) = conj(I*f)` (`CliffordAnalysis.ballFluxMul_sphericalKernel_outer`,
`CliffordAnalysis.hasSum_weighted_sphericalTransformDirac_cliffordTaylorTerm`, `CliffordAnalysis/AnalyticFunctional/SphericalTransformDirac.lean`). This one sends `1` to the conjugate Cauchy kernel
and an inner spherical monogenic of order `k` to a right outer one [BDS82, 13.4], and outside a ball the Cauchy kernel to
the constant `−1` and an outer spherical monogenic to the conjugate of an inner one [BDS82, 13.7, p. 106]
(`CliffordAnalysis.sphericalTransform_cauchyKernel`,
`CliffordAnalysis.exists_sphericalTransform_eq_of_isOuterSphericalMonogenic`; `CliffordAnalysis.sphericalTransform`,
`CliffordAnalysis.exists_homogeneousHarmonic_eq_of_isOuterSphericalMonogenic`: on the unit sphere an outer spherical
monogenic of order `k` is a spherical harmonic of order `k+1` [BDS82, 12.1.8, p. 90]; for `g` monogenic outside a
ball and vanishing at infinity, with Laurent series `g = ∑ₖI*Bₖ`, the spherical transform is the series
`sg(u) = −∑ₖconj(Bₖ(u))` of right inner spherical monogenics [BDS82, 13.8, p. 106]
(`CliffordAnalysis.exists_hasSum_sphericalTransform`, `CliffordAnalysis/AnalyticFunctional/SphericalTransformSeries.lean`); for `f`
monogenic in `B(0,R)`, `n ≥ 2`, `sf = ∑ₖs(Pₖf)` on `|u| > 1/R`, its Laurent series in right outer spherical monogenics
[BDS82, 13.5, pp. 104–105] (`CliffordAnalysis.hasSum_sphericalTransform_cliffordTaylorTerm`); and
for `f` monogenic in `B(0,R)`, `n ≥ 3`, the series `∑ₖ((n−2)/(n+2k−2)) s(Pₖf)` converges on `|u| > 1/R` to a
right monogenic function vanishing at infinity [BDS82, 13.10, p. 107]
(`CliffordAnalysis.exists_hasSum_weighted_sphericalTransform`), and outside a ball the weighted series of the
`s(I*Bₖ)` converges on `0 < |u| < 1/ρ` to a function right monogenic on `B(0,1/ρ)` [BDS82, 13.11, p. 107]
(`CliffordAnalysis.exists_hasSum_weighted_sphericalTransform_outer`); for `f = f₁+f₂` split into a part monogenic in
`B(0,R₂)` and one monogenic outside `B(0,R₁)` vanishing at infinity, the sum of the two, with these weights a variant of
the adjoint, is right monogenic in `1/R₂ < |u| < 1/R₁` [BDS82, 13.12, pp. 107–108] (`CliffordAnalysis.exists_hasSum_adjoint`). The two
Laurent series of a function monogenic in an annulus give such a splitting — the inner one monogenic in all of
`B(0,R₂)`, the outer one outside `B(0,R₁)` and vanishing at infinity — so this holds for every such function
(`CliffordAnalysis.exists_laurent_split`, `CliffordAnalysis.exists_hasSum_adjoint_annulus`,
`CliffordAnalysis/FunctionTheory/LaurentSplitting.lean`). With the printed transform the source's weights
`(m−1)/(m+2k−1)` and `(1−m)/(m+2k+1)` cancel its factors: `sf` is right monogenic in the inverted annulus [BDS82, 13.9, p. 107], and the
source's adjoint `f̃ = ∑ₖ((m−1)/(m+2k−1))s(Pₖf₁)+∑ₖ((1−m)/(m+2k+1))s(Qₖf₂)` is `conj(I*f)` there, with terms
`P̄ₖ(u)ū/|u|^{m+2k+1}+Q̄ₖ(u)ū |u|^{m+2k−1}`, the series converging normally [BDS82, 13.10–13.12, pp. 107–108]
(`CliffordAnalysis.exists_hasSum_adjoint_sphericalTransformDirac_annulus`, `CliffordAnalysis.sphericalTransformDirac_adjoint_term_eq`,
`CliffordAnalysis/AnalyticFunctional/SphericalTransformAdjoint.lean`, `CliffordAnalysis.exists_hasSum_adjoint_sphericalTransformDirac_annulus_normal`,
`CliffordAnalysis/AnalyticFunctional/SphericalTransformNormal.lean`); and the adjoint of `f̃`, by the mirror image of 13.12 under reversion, is `f` again,
`f̃̃ = f` [BDS82, 13.13, p. 108] (`CliffordAnalysis.sphericalTransform_adjoint_adjoint`,
`CliffordAnalysis/AnalyticFunctional/SphericalTransformDoubleAdjoint.lean`); the traces on the unit sphere of functions monogenic in an annulus about it are exactly the series
`∑ₖ(Aₖ|_S+(xBₖ)|_S)`, `Aₖ,Bₖ ∈ Mₖ`, whose terms are `O(rᵏ)` on `S` for some `r < 1` [BDS82, 28.7, p. 218]
(`CliffordAnalysis.exists_hasSum_sphereRestrict_of_annulus`, `CliffordAnalysis.exists_monogenic_hasSum_sphereRestrict`,
`CliffordAnalysis/AnalyticFunctional/SphereTrace.lean`), and two functions monogenic in annuli about the sphere with the same trace agree, by Painlevé's
theorem across the sphere [BDS82, 28.4–28.5, p. 216] (`CliffordAnalysis.eqOn_of_sphere_annulus`, `CliffordAnalysis/Harmonic/SphereUniqueness.lean`); so a function homogeneous of degree `α` with such a trace has as CK extension, on a cone
`|x₀| < c|x|`, the series `∑ₖ[CK(|x|^{α−k}Aₖ)+CK(x|x|^{α−k−1}Bₖ)]` of generalized powers [DSS92, III.2.3, Theorem 2.3.3, p. 325]
(`CliffordAnalysis.exists_generalizedPowerExpansion_of_homogeneous`, `CliffordAnalysis/GeneralizedPower/Expansion.lean`);
`CliffordAnalysis.SmoothMonogenicOnNhd.sphericalTransform`, `CliffordAnalysis.sphericalTransform_of_mem_homogeneousMonogenic`,
`CliffordAnalysis/Spherical/SphericalTransform.lean`).

On smooth functions the operator relations of the polynomial layer hold too
(`Smooth/Euler.lean`): `D(xf)+xDf = −2Ef−nf` and `[E,X] = X` wherever `f` is differentiable
(`CliffordAnalysis.smoothDirac_smoothPosition_add`, `CliffordAnalysis.smoothEuler_smoothPosition`),
`[E,D] = −D` for smooth `f` (`CliffordAnalysis.smoothEuler_smoothDirac`), and **Euler's identity**
`Ef = λf` for `f` positively homogeneous of any real degree `λ` along a ray
(`CliffordAnalysis.smoothEuler_eq_smul_of_homogeneous`). Each has an open-set form, for `f`
smooth only on an open `Ω` and homogeneous only within it
(`CliffordAnalysis.CliffordSmoothOn.smoothEuler_smoothDirac_eqOn`,
`CliffordAnalysis.CliffordSmoothOn.smoothEuler_eqOn_smul`); Euler's identity needs
`f(tx) = t^{λ}f(x)` only for `t` near `1`. With `Γ = −XD−E`, a function monogenic
and homogeneous of degree `λ` has `Γf = −λf`, and so

```math
\Gamma P=-kP\ \text{ on inner},\qquad \Gamma F=(k+n-1)F\ \text{ on outer spherical monogenics of order }k
```

(`CliffordAnalysis.smoothAngular_realize_of_mem_homogeneousMonogenic`,
`CliffordAnalysis.smoothAngular_of_isOuterSphericalMonogenic`), off the origin in the outer case;
also `D(xF) = (2k+n−2)F` for outer `F`. The inner eigenvalue is [DSS92, II.1.12.1, Proposition 3 (i)];
the outer one is not stated in the source. In spherical coordinates the Dirac operator is `D = ω(∂ᵣ+Γ/r)` off the
origin [BDS82, 8.7, p. 49] (`CliffordAnalysis.smoothDirac_eq_ω_mul`, `CliffordAnalysis/Spherical/DiracSpherical.lean`).

### Analysis on the sphere and the ball

<details>
<summary>Modules</summary>

- `ClassicalAnalysis/DiagonalOperator.lean` — diagonal operators on Hilbert sums self-adjoint
- `ClassicalAnalysis/DiagonalSpectralFamily.lean` — the spectral family U_λ x = ∑_{μₖ ≤ λ} Pₖ x of a diagonal operator along an internal Hilbert sum: U_λ U_ν = U_{min}, symmetric, U_λ → 0, 1 strongly at ∓∞, continuous from the right
- `ClassicalAnalysis/DiagonalFunctionalCalculus.lean` — the bounded functional calculus φ(T) x = ∑ₖ φ(μₖ) Pₖ x of a diagonal operator and its spectral measures μₓ = ∑ₖ ‖Pₖ x‖² δ_{μₖ}: ⟪φ(T)x, x⟫ = ∫ φ dμₓ, ⟪Tx, x⟫ = ∫ λ dμₓ, U_λ = 1_{(−∞, λ]}(T)
- `ClassicalAnalysis/DiagonalHeatSemigroup.lean` — the heat semigroup e^{−tT} of a diagonal operator with eigenvalues μ_k ≥ c ≥ 0: strongly continuous, its generator exactly −T, and smoothing, ‖T e^{−tT}‖ ≤ (e t)⁻¹
- `ClassicalAnalysis/DiagonalCompact.lean` — the functional calculus φ(T) of a diagonal operator with finite-dimensional eigenspaces is a compact operator when φ(μₖ) → 0, the norm limit of its finite-rank truncations
- `ClassicalAnalysis/HarmonicConstructions.lean` — rescaling; Laplacian commutes with derivatives
- `ClassicalAnalysis/MaximumPrinciple.lean` — weak maximum principle on bounded open sets
- `ClassicalAnalysis/NewtonianPotential.lean` — Newtonian potential; punctured-ball comparison principle
- `ClassicalAnalysis/Subconstant.lean` — subconstant functions: upper semicontinuous g is subconstant iff sup_K g = sup_∂K g, decreasing limits are subconstant [BPdom, Propositions 3.3–3.4]; plurisubconstant functions; F-convex hulls, K ⊆ K̂(F), idempotent, antitone in F [BPdom, Proposition 2.6 (iii)–(v)]
- `ClassicalAnalysis/Subharmonic/CircleMean.lean` — means over circles parametrized by (0, 2π]: integrability, linearity, a continuous function bounded by b with mean ≥ b is b; vendored from Geoffrey Irving's ray
- `ClassicalAnalysis/Subharmonic/FubiniBall.lean` — integrals over a closed disc in polar coordinates, the disc's area π r²; vendored from ray
- `ClassicalAnalysis/Subharmonic/MaxLog.lean` — maxLog b x = max b (log x), monotone, continuous, Lipschitz; norms of a separable complex normed space as countable suprema of norming functionals; vendored from ray
- `ClassicalAnalysis/Subharmonic/Basic.lean` — harmonic and subharmonic functions of one complex variable, continuous and below their circle means; sums, nonnegative multiples, the maximum principle on compact sets, harmonic extension from a circle, the submean property on every disc and for disc averages; vendored from ray; with the maximum principle on an open set with compact closure, and invariance under z ↦ a + rz
- `ClassicalAnalysis/Subharmonic/Hartogs.lean` — maxima and increasing limits of subharmonic functions; maxLog b ‖f‖ subharmonic for f analytic with values in a separable complex normed space; Hartogs' lemma: subharmonic functions bounded above with limsup ≤ c pointwise are eventually ≤ d > c uniformly on compact subsets of the interior; vendored from ray
- `ClassicalAnalysis/Subharmonic/Joukowski.lean` — the Joukowski radius ρ(z) = s + √(s² − 1), s = (|z − 1| + |z + 1|)/2, with ρ((ζ + ζ⁻¹)/2) = |ζ| for |ζ| ≥ 1; the compact ellipses ρ ≤ R and the Green function log ρ / log R of ℂ ∖ [−1, 1], 0 on [−1, 1] and at most 1 on the ellipse
- `ClassicalAnalysis/Subharmonic/ArcsineMeasure.lean` — the arcsine measure dt/(π√(1 − t²)) on [−1, 1] is the image of dθ/2π under cos, a probability measure, and its logarithmic potential ∫ log|z − t| dμ(t) is log ρ(z) − log 2, by Jensen's formula
- `ClassicalAnalysis/Subharmonic/ArcsinePotential.lean` — ∫_S |log|z − t|| dμ(t) ≤ ε for μ(S) < δ, uniformly for |z| ≤ ρ, by Young's inequality ab ≤ a^{3/2} + b³ against the density; the potentials of the restrictions of μ are continuous on ℂ
- `ClassicalAnalysis/Subharmonic/Lelong.lean` — the potential of μ restricted to a closed E is harmonic off E; Lelong's lemma: subharmonic φ_k ≤ B on the ellipse ρ ≤ R with limsup φ_k ≤ A on [−1, 1] are eventually at most A + (B − A) log ρ / log R + η there, by the maximum principle on {ρ < r} ∖ E_m; its iteration over a product of ellipses
- `ClassicalAnalysis/TranslationContinuity.lean` — translation is continuous in L¹ for an additive Haar measure on a finite-dimensional space: ∫ |f(x + h) − f(x)| dx → 0 as h → 0 [BP82, Lemma 4.6], by dominated convergence for continuous g with compact support and their density in L¹
- `ClassicalAnalysis/SingularKernelConvolution.lean` — for K smooth off 0 on a space of dimension ≥ 2 with DⁱK ∈ L¹_loc, i ≤ j, and ρ bounded with compact support, Φ(x) = ∫ B(K(x − y), ρ(y)) dy is of class C^j with DΦ(x) = ∫ B(DK(x − y)·, ρ(y)) dy [BP82, Property 2 (iii)]: K(z + h) − K(z) − DK(z)h = ∫₀¹ (DK(z + th) − DK(z))h dt off a null line, and translation continuous in L¹
- `ClassicalAnalysis/MollifierConvergence.lean` — mollifications converge in L¹: ∫ |φᵢ ⋆ g − g| → 0 for g integrable and normed bumps φᵢ of radius tending to 0, by Fubini and the continuity of translation in L¹ [BP82, Theorem 3.8]
- `ClassicalAnalysis/WeakLpDensity.lean` — a finite measure ν with ∫ ψ dν ≤ M ‖ψ‖_{L^q(μ)} for bounded continuous ψ ≥ 0 has ν ≪ μ and ∫ (dν/dμ)ᵖ dμ ≤ Mᵖ, 1/p + 1/q = 1
- `ClassicalAnalysis/WeakLpLimit.lean` — weak limits in Lᵖ, 1 < p < ∞, against bounded continuous functions: a family bounded in Lᵖ on a compact metric space has, along an ultrafilter finer than a given filter, a limit h ∈ Lᵖ with ∫ ψ gᵢ → ∫ ψ h, through compactness of finite measures of bounded mass
- `ClassicalAnalysis/WeakL1Limit.lean` — weak limits in L¹ under domination: a family with |gᵢ| ≤ Kᵢ, ∫ ψ Kᵢ → ∫ ψ k₀ for bounded continuous ψ, has along an ultrafilter a limit h ∈ L¹ with ∫ ψ gᵢ → ∫ ψ h, the limit measures being dominated by |k₀| μ on closed sets
- `ClassicalAnalysis/SteinWeiss.lean` — the Stein–Weiss inequality n ∑ ⟨u, aᵢ⟩² ≤ (n − 1)|u|² ∑ |aᵢ|² for isometries Lᵢ with ⟨Lᵢw, Lⱼw⟩ = 0, i ≠ j, and ∑ Lᵢaᵢ = 0; Δ(|F|² + ε)^{q/2} ≥ 0 for F harmonic with (2 − q) ∑ ⟨F, ∂ᵢF⟩² ≤ |F|² ∑ |∂ᵢF|²
- `ClassicalAnalysis/LaguerreOrthogonality.lean` — L_n^α(x) = ∑ (−1)ᵏ C(n + α, n − k) xᵏ/k! with the real binomial coefficient; L_{n+1}^{α+1} − L_n^{α+1} = L_{n+1}^α, x L_n^{α+1} = (n + α + 1)L_n^α − (n + 1)L_{n+1}^α and the three-term recurrence; ∫₀^∞ e^{−x}x^α L_n^α L_k^α dx = Γ(α + 1)C(n + α, n)δ_{nk}, α > −1, by forward differences [BDeSS05, §§4–5]
- `ClassicalAnalysis/GeneralizedHermite.lean` — the generalized Hermite polynomials K_n^{(γ)} by their recurrence; K_{2n} = (−1)ⁿn!L_n^{(γ/2−1/2)}(x²), K_{2n+1} = (−1)ⁿn!xL_n^{(γ/2+1/2)}(x²); orthogonal on ℝ for |x|^γe^{−x²}, γ > −1 [BDeSS05, §4]
- `ClassicalAnalysis/OrthogonalPolynomials.lean` — monic orthogonal polynomials for a positive definite form on ℝ[X]: existence by Gram–Schmidt, expansion degree by degree, and the three-term recurrence φ_{n+1} = (X − αₙ)φₙ − βₙφ_{n−1} when X is symmetric
- `ClassicalAnalysis/HalfRangeRecurrence.lean` — the half-range generalized Hermite polynomials for x^γe^{−x²} on (0, ∞) exist and satisfy Ball's relations β_{n+1} + βₙ + αₙ² = (2n + 1 + γ)/2 and αₙα_{n−1}βₙ = ((n + γ/2)/2 − βₙ)² − γ²/16 [BDeSS05, §6], through the Freud equation 2β_{n+1}(α_{n+1} + αₙ) = α₀ + ⋯ + αₙ
- `ClassicalAnalysis/HalfRangeHermite.lean` — half-range generalized Hermite polynomials, orthogonal on [0, ∞) for x^γe^{−x²}: φ_1 = x − α₀, α₀ = Γ(γ/2 + 1)/Γ((γ + 1)/2), φ_2, and the recurrence coefficients β₁ = (γ + 1)/2 − α₀², α₁ [BDeSS05, §6]
- `ClassicalAnalysis/BallAverage.lean` — for g ≥ 0 integrable for a finite measure, averages over the closed balls B̄(x, r) tending to 0 as r → 0⁺ give the same for the open balls, each the increasing union of closed balls of smaller radii
- `ClassicalAnalysis/MeasureTestFunction.lean` — two finite measures carried by a compact set and giving the same integral to every smooth function with compact support are equal: smooth functions approximate continuous ones uniformly, and regular measures are determined by C_c
- `ClassicalAnalysis/BallPotentialSeries.lean` — (1 − r²)/2 = (6/π²) ∑ ((−1)^{k+1}/k²) sin(kπr)/(kπr) on ]0, 1], uniformly, the potential of the uniformly charged ball [BDH, 3.2]; ∑ (−1)^{k+1} sin(kπr)/k³ = π³r(1 − r²)/12
- `ClassicalAnalysis/ConjugatePoissonKernel.lean` — the Poisson kernel of the disc and its conjugate: P + Q = (1/2π)(y + x)/(y − x), P + Q + 1/2π = 2E(y − x)y, P = E(y − x)y − E(y − x*)y, and their Chebyshev series P = (1/2π)(1 + ∑ 2T_k(t)rᵏ), Q = (1/2π)∑ 2U_{k−1}(t)rᵏ ξ ∧ y [BVA93, §2]; the primitives I_m = ∫₀ʳ ρ^{m−2}/A^{m/2} dρ, A = 1 − 2rt + r²: I₂, I₃ in closed form, ∂_t I_m under the integral, and the recurrence I_{m+2} = (1/m)(m − 1 + t d/dt)I_m − (1/m)r^{m−1}/A^{m/2}; m ∫₀ʳ (1 − ρ²)ρ^{m−2}/A^{m/2+1} dρ = 2r^{m−1}/A^{m/2} − (m − 2)I_m [BVA93, §6]
- `ClassicalAnalysis/ParametricSmooth.lean` — smoothness under a compact-parameter integral
- `ClassicalAnalysis/ParametricSmoothWeighted.lean` — smoothness under the integral against an integrable weight: for K smooth on an open W ⊇ U × S, S compact, w integrable and vanishing off S and B bilinear, x ↦ ∫ B(K(x, y), w(y)) dμ(y) is smooth on U and differentiated under the integral
- `ClassicalAnalysis/RadialODE.lean` — the radial Helmholtz equation y'' + (N/r) y' + μ² y = 0: the Volterra form y = y₀ − μ² V y with V u(r) = ∫ₐʳ s^{−N} ∫ₐˢ τ^N u, solved by Picard iteration with |Vᵏu| ≤ C (r − a)^{2k}/(2k)!, uniqueness, the solution regular at the origin, and for N ≥ 1 the singular solution on (0, R) with r^N g' → −1, r^N g → 0, by reduction of order near 0 and the integral equation beyond
- `ClassicalAnalysis/RadialModes.lean` — a radial system in integral form, R^{K+1} a = ∫₀^R ((K + k + 1) ρ^K a + μ ρ^{K+1} b), R^{K+2} b = ∫₀^R (2 ρ^{K+1} b − μ ρ^{K+2} a): a' = (k/R) a + μ b, b' = −(K/R) b − μ a, a(0) = b(0) = 0, limits at 1 when bounded, a² + b² nondecreasing on [0, 1) for (2 + |μ|)² ≤ k ≤ K by an interior-maximum argument, e^{4KR}(a² + b²) nondecreasing on [1/2, 1)
- `ClassicalAnalysis/RadialSystemRegular.lean` — the radial Stokes identities as a first-order system; its solutions continuous on [0, 1) are proportional to any solution with u² + v² ≠ 0 (a Wronskian)
- `ClassicalAnalysis/NormalizedBessel.lean` — the normalized Bessel function Λ_ν(u) = ∑ⱼ (−1/4)ʲ uʲ/(j! Γ(j + ν + 1)), entire, with J_ν(z) = (z/2)^ν Λ_ν(z²): Λ′_ν = −Λ_{ν+1}/4, Bessel's equation, Γ(ν + 1)Λ_ν → 1 uniformly as ν → ∞, and no common zero of Λ_ν and Λ_{ν+1}
- `ClassicalAnalysis/LieBall/Basic.lean` — the Lie norm L(z)² = |z|² + √(|z|⁴ − |z²|²) on ℂᵐ, a norm with L(e^{iφ}(a + ib)) = |a| + |b| for a ⊥ b; the Lie ball, open, convex and balanced, inside the complex unit ball; the Lie sphere {e^{iθ}ω} = {L = 1, |z| = 1}, the points x + iy with x, y dependent [BDSVA, §2]
- `ClassicalAnalysis/LieBall/Maximum.lean` — the Lie sphere is the Shilov boundary of the Lie ball; |R(z)| ≤ sup_B |R| · L(z)ᵏ for R homogeneous of degree k; Siciak's theorem: a series of homogeneous polynomials normally convergent in the real ball converges normally in the Lie ball, the largest such domain [BDSVA, §2]
- `ClassicalAnalysis/LieBall/Taylor.lean` — homogeneous expansions f(z) = ∑ pₙ(z) along complex lines, pₙ(z) = Dⁿf(0)(z, …, z)/n!
- `ClassicalAnalysis/OrthogonalSeries.lean` — Parseval for orthogonal series of functions; the trigonometric system; power series of radius at least 1 and Parseval on circles; a family Cauchy in L² converges
- `ClassicalAnalysis/HolomorphicSeries.lean` — a Cauchy estimate and Weierstrass's theorem in several complex variables; α(z²) holomorphic in the Lie ball for a power series α of radius at least 1 [BDSVA, Lemma 4.1]
- `ClassicalAnalysis/MonomialPseudofunction.lean` — the pseudofunctions Fp x₊^{−n} in closed form and Fp x₊^μ for every real μ: linear and local, the ε-limit form, x Fp x₊^μ = Fp x₊^{μ+1}, the derivative rule with δ^{(n)} at the poles, and Lemma 1.1 of [BDS04] through Hadamard's division
- `ClassicalAnalysis/FinitePartHolomorphic.lean` — x₊^μ/Γ(μ + 1) is entire in complex μ, with value (−1)ⁿφ^{(n)}(0) at μ = −n − 1, and Fp x₊^μ holomorphic off the negative integers with its residues [BDS04, §1]
- `ClassicalAnalysis/PrincipalValueInverse.lean` — Pv 1/x: the ε-limit and lim ∫_{−R}^{R} (φ − φ(0))/x agree
- `ClassicalAnalysis/AdjointSplitting.lean` — V = ker T ⊕ T*(W) under anisotropic forms with T* adjoint to T, by a rank argument, and layered decompositions
- `ClassicalAnalysis/FischerForm.lean` — the Fischer forms on complex polynomials, weighted by α!, bilinear and Hermitian, positive definite, with X_i adjoint to ∂_i
- `ClassicalAnalysis/HarmonicPolynomial.lean` — the complex Laplacian and |x|²: P_{k+2} = H_{k+2} ⊕ |x|²P_k, the dimensions of P_d and of H_k = (k + 1)² on ℂ⁴, and the harmonic decomposition
- `ClassicalAnalysis/Spinor/TwoComponent.lean` — two-spinors on ℂ²: ε, raising and lowering with (1)–(6) of [BDeSKS18] corrected, the SL(2)-invariance of ε and S_A ⊗ S_B = S_{(AB)} ⊕ ℂ
- `ClassicalAnalysis/Spinor/TwoComponentPolynomial.lean` — the spinor coordinates x_{AA′} and ∇_{AA′} of ℝ⁴: the Weyl relation, adjointness for the Fischer forms, x x̂ = |x|², ∇∇̂ = Δ and (7) with its factor ½
- `ClassicalAnalysis/Spinor/MasslessSpinOne.lean` — the massless field operators of spin 1 in dimension 4, D^±, E^±, F, G, and their duals, adjoint for the field forms (Lemma 3.3 of [BDeSKS18]), with their composition rules
- `ClassicalAnalysis/Spinor/MasslessSpinOneForms.lean` — the Hodge star on 2-forms of ℝ⁴, Λ²₊ ⊕ Λ²₋, spinors as self-dual and anti-self-dual forms (Lemma 3.1), and the spin-1 operators as d and −d*
- `ClassicalAnalysis/Spinor/MasslessSpinOneFischer.lean` — the Fischer decompositions of polynomial spinor fields for the massless spin-1 operators [BDeSKS18, §§4–6]: the kernels, Lemmas 4.1–5.3 with dimensions, Theorems 6.1–6.2 and Theorem 6.3 corrected
- `ClassicalAnalysis/Spinor/MasslessSpinOneKernels.lean` — [BDeSKS18, §§4–5]: the layers `|x|^{2j}H_n ⊗ S`, their orthogonality for the Fischer form, the kernels of `D^±`, `E^±`, `F` and their adjoint splittings
- `ClassicalAnalysis/NormalizedRadial/Fourier.lean` — the normalized radial distributions T*_λ, U*_λ of [BDeS04b] as tempered distributions, entire in complex λ, with (−Δ)ˡδ and ∂^{2l+1}δ at the exceptional points, the products with ⟨x, u⟩ and the derivatives (Lemmas 3.3–3.5), F[T*_λ] = T*_{−m−λ} and F[U*_λ] = −iU*_{−m−λ} for every complex λ, the convolution kernels of ∂, H, −Δ and H∂ with their symbols, the Fourier symbols of E, L_{uv}, ∂_r and (−Δ)^{−1/2}, Riesz's kernels with Riesz's transform, and Horváth's
- `ClassicalAnalysis/UnitaryFourier.lean` — the unitary Fourier transform `𝓕[f](y) = (2π)^{−m/2}∫ e^{−i⟨x, y⟩}f(x) dx` [BDeSS05b, (4)]: on Schwartz functions with values in a complex normed space, with `𝓕∂ⱼ = iyⱼ𝓕`, `𝓕xⱼ = i∂ⱼ𝓕`, the dilation rule and `𝓕²f = f(−·)`; extended unitarily to `L²`, with `𝓕` of a dilation and `𝓕² = ` the parity; on tempered distributions, with `𝓕δ = (2π)^{−m/2}` and `𝓕1 = (2π)^{m/2}δ`
- `ClassicalAnalysis/PlaneRotation.lean` — [BDeSS06, §4]: the rotations `R_θ` of `ℝ²`, the angular derivative `L₁₂ = y₁∂_{y₂} − y₂∂_{y₁}` with `d^k/dθ^k f(R_θ y) = (L₁₂^k f)(R_θ y)`, the operator exponential `∑ₖ tᵏ/k! L₁₂ᵏ f = f ∘ R_t` for restrictions of entire functions on `ℂ²`, and a real-analytic `f` for which the series diverges; the Fourier integral `(2π)^{−d/2}∫ e^{−i⟨x, y⟩}f(x) dx` of an integrable function, continuous and vanishing at infinity, radial invariance, the plane transform as iterated one-dimensional transforms; rotations on `L²(ℝ²)`; the Fourier transforms of the box function and the Gaussian
- `ClassicalAnalysis/PlaneMonomialBounds.lean` — monomial bounds on `ℝ²` behind the seminorms of `𝓢(ℝ²)` [BDeSS06, Theorem 5.2]: the multi-indices `|α| ≤ k`, `|x^α| ≤ (1 + |x|²)^{|α|/2}`, `|x|ᵏ ≤ 2ᵏ(|x₁|ᵏ + |x₂|ᵏ)`, multilinear maps bounded by their values on the basis
- `ClassicalAnalysis/PlaneSchwartzSeminorms.lean` — on `𝓢(ℝ²; H)` for any complex normed `H`: partial derivatives and coordinate multiplications with the Weyl relations, the monomial operators, the Leibniz span, and the two seminorm systems `p*`, `p`, each generating the Schwartz topology [BDeSS06, Theorem 5.2]
- `ClassicalAnalysis/DiracWeylAlgebra.lean` — the operator algebra of [BDeSS05b, §4.1] in any ring with `m` anticommuting units, coordinate multiplications and derivatives under the Weyl relations: `∂`, `x`, `E`, `Δ`, `r²`, `Γ = −∑_{i<j} eᵢeⱼ(xᵢ∂ⱼ − xⱼ∂ᵢ)`, `𝓗`, `O₁`, `O₂`, `𝓗^±`, with Proposition 1 (i)–(vi), Proposition 2 (i), `Γ = −½(x∂ − ∂x − m)`, `Γ∂ = ∂(m − 1 − Γ)`, and the Fourier invariance or anti-invariance of each operator under an automorphism with `∂ ↦ −ix`, `x ↦ −i∂`
- `ClassicalAnalysis/LadderOperators.lean` — ladders (`[O₁, A] = λA`, `[O₂, A] = κA`) and anti-ladders (`O₁B = BO₂ + λB`, `O₂B = BO₁ + κB`) of two commuting elements of an algebra, the CH-monogenic and CH-anti-monogenic operators of [BDeSS06b, §4]: their composition rules (Proposition 3), the same relations for `½(O₁ ± O₂)` (Remarks 3–4), inverses; on a direct sum of joint eigenspaces with distinct eigenvalues, the mapping property of ladders and anti-ladders, the projections and blocks, and every endomorphism as a locally finite sum of ladders
- `ClassicalAnalysis/DiracWeylLadder.lean` — in a Dirac–Weyl system [BDeSS06b, §5]: `Γ(m − 2 − Γ) = r²Δ − E(E + m − 2)`, `τⱼ`, `δⱼ` with `τⱼ ∈ χ⁺_{0,0}`, `δⱼ ∈ χ⁻_{−2,2}`, `τⱼ + δⱼ = eⱼ(m − 2 − 2Γ)` (Lemma 1), `eⱼ ∈ χ⁻_{−m,m}` for `m = 2`, `[½(∂² − x²), x] = −∂`, `[½(∂² − x²), ∂] = −x` (Lemma 2), the relations of `O₁`, `O₂` with `x` and `∂`, `x ± ∂` as anti-ladders (Lemma 3), `xⱼ = −½(xeⱼ + eⱼx)`, `∂ⱼ = −½(∂eⱼ + eⱼ∂)`
- `ClassicalAnalysis/ReflectedLadderOperators.lean` — reflected ladders `[O₁, B] = λB`, `O₂B = B(c − O₂) + κB` of two commuting elements of an algebra, the PCH-anti-monogenic operators of [BDeSS06c, §4]: composition rules with ladders and each other (Proposition 4.1), linear structure, and the mapping property on a direct sum of joint eigenspaces
- `ClassicalAnalysis/DiracWeylEulerLadder.lean` — in a Dirac–Weyl system [BDeSS06c, §§3–5]: `[∂² + E, Γ] = 0`, the relations of `∂² + E` with `eⱼ`, `x`, `∂`, `x − ∂`, and the memberships `∂² + E`, `Γ` ladders, `∂`, `x − ∂` reflected ladders (Remark 4.1, Lemma 5.2), `τⱼ` a ladder and `δⱼ` a reflected ladder (Lemma 5.1), `m − 2 − 2Γ` commuting with `∂² + E`
- `ClassicalAnalysis/DiracWeylCasimir.lean` — in a Dirac–Weyl system [BDeSES08, pp. 2–4]: the `𝔬𝔰𝔭(1|2)` relations of `F⁺ = x`, `F⁻ = ∂`, `H = E + m/2`, `X = r²/2`, `Y = −Δ/2`, `2(XY + YX) = 4XY − 2H`, the Casimir `C = H² + 2(XY + YX) + ½(F⁺F⁻ − F⁻F⁺) = −Γ(m − 1 − Γ) + m(m − 2)/4`, and the inversion step `∂Bᵢ = Bᵢ′∂`
- `ClassicalAnalysis/HermiteTransformBasic.lean` — the objects of Martens' one-dimensional Hermite transform as [BDeSS03, §2] recalls them: the Gaussian window `V^σ`, the Hermite polynomials orthonormal for `V²`, the filter functions `D_n^σ`, the weight `W̃`, the pattern functions
- `ClassicalAnalysis/HermiteTransform.lean` — [BDeSS03, §2]: Rodrigues' formula, orthonormality and uniqueness by Gram–Schmidt, the weight `W̃` (summable, positive, bounded, periodic), (1), the Hilbert basis of `L²` and (2), (3), Parseval, the filter functions in closed and derivative form, the coefficients as convolutions, and the pattern expansion in `L²`
- `ClassicalAnalysis/HermiteTransformMulti.lean` — [BDeSS03, §3]: the tensor product Hermite transform on `ℝᵐ` with multi-indices, orthonormality and the tensor Hilbert basis, the filter functions with `∂^α`
- `ClassicalAnalysis/HermiteTransformMultiPattern.lean` — [BDeSS03, §3]: the weight and pattern functions of the square grid `Tℤᵐ`, and the reconstruction of a signal from its coefficients in `L²`
- `ClassicalAnalysis/HermiteTransformPowerSeries.lean` — everywhere convergent power series in one and `m` variables, `∂^α(∑ c_β u^β)(0) = α! c_α`, for the generating functions of [BDeSS03, §3]
- `ClassicalAnalysis/HermiteTransformGenerating.lean` — [BDeSS03, §3]: the generating functions `F̃_i`, `F̃` of the filter functions and of the coefficients, with both of the paper's series summing to the closed form
- `ClassicalAnalysis/HermiteTransformGaussianDerivative.lean` — [BDeSS03, §5, p. 13]: `(1/i!)⟨u, ∂⟩ⁱV^σ` as the generating term `F̃_i^{√2σ}`
- `ClassicalAnalysis/HermiteTransformBenchmark.lean` — [BDeSS03, §9]: `erf`, the Hermite coefficients of order one of the infinite rod, thin plate, semi-infinite and finite rod in `ℝ³`, their limits and decay, and the extrema of the finite rod's coefficient (the witness of p. 22)
- `ClassicalAnalysis/WaveletAdmissibility.lean` — [BDeSSqh, §5.1]: the one-dimensional continuous wavelet transform, admissibility, the admissibility constant, and an admissible wavelet has mean zero and takes both signs on sets of positive measure
- `ClassicalAnalysis/HaarScaling.lean` — `∫ h(u) du = cᵈ ∫ h(cξ) dξ` for an additive Haar measure, to pass between the Fourier conventions of [BDeSSqh, §5.3] and mathlib's
- `ClassicalAnalysis/QuaternionIntegral.lean` — Bochner integrals of quaternion-valued functions: constant factors, the real embedding, the conjugation, the real part, and `q̄q = |q|²`
- `ClassicalAnalysis/ComplexQuaternion.lean` — the complex quaternions `ℍ_ℂ = ℍ ⊗ ℂ` in their coordinates `ℂ⁴`, the real quaternions inside them, the conjugation `ī = −i`, the product and pairing, and integrals of `ℍ_ℂ`-valued functions, for [BDeSSqh, §5.3]
- `ClassicalAnalysis/NormalizedBesselBounds.lean` — bounds for the normalized Bessel functions `Λ_ν`: `|Γ(ν + 1)Λ_ν(u)| ≤ 1` for `u ≥ 0`, `ν ≥ −1/2`, the derivative bounds, `Λ_{±1/2}`, the recurrences of `J_ν`, and temperate growth of compositions with bounded derivatives
- `ClassicalAnalysis/BesselProfile.lean` — the entire profile `Φ_μ = Γ(μ + 1)Λ_μ`, its derivative and recurrence, a Taylor tail bound and its half-integer values, for the kernel of [BDeSS10]
- `ClassicalAnalysis/BesselFunction.lean` — the Bessel functions `J_ν` as power series, `J_ν = (u/2)^ν Λ_ν/Γ(ν + 1)`, their derivative and recurrences, and the closed forms at `ν = ±1/2, 3/2, 5/2`; moved from the Clifford layers, with deprecated aliases
- `ClassicalAnalysis/TemperateKernelIntegral.lean` — integrals `∫ K(x, ξ)f(x) dx` of Schwartz functions against kernels of temperate growth: integrability, differentiation under the integral, smoothness, integration by parts
- `ClassicalAnalysis/MultiIndexIterate.lean` — the multi-index powers `D^α = D₀^{α₀} ∘ ⋯ ∘ D_{m−1}^{α_{m−1}}` of a family of operators, the one construction behind the partial derivatives `∂^α` of the library
- `ClassicalAnalysis/TwoVariableDerivatives.lean` — derivatives of functions of two real variables through their partial derivatives, for the kernels `F(|x ∧ ξ|², ⟨x, ξ⟩)` of [BDeSS10]
- `ClassicalAnalysis/EvenDimensionGammaProducts.lean` — [BDeSS10, §5, Remark 1]: the product `Q(k) = (k + 1)(k + 3)⋯(k + m − 3)`, the constant `c_m`, the Gamma and double-factorial identities of §5, and the non-polynomiality of `(k + m − 3)‼/(k − 1)‼` for odd `m`
- `ClassicalAnalysis/ComplexPochhammer.lean` — the rising factorial `(z)_p` over mathlib's rising-factorial polynomial, `(z)_p = Γ(z + p)/Γ(z)`, its values at negative integers, nonvanishing, differentiability, the products in steps of two, and the analyticity of `Γ`
- `ClassicalAnalysis/PochhammerVandermonde.lean` — `(a)_{j+n} = (a)_j(a + j)_n`, the Chu–Vandermonde identity `∑ C(n, i)(−1)ⁱ(a)ᵢ(c + i)_{n−i} = (c − a)_n`, `Γ(y + n) = (y)_nΓ(y)` and `Γ(x)/Γ(x − n) = (x − n)_n`
- `ClassicalAnalysis/KummerFunction.lean` — Kummer's function `₁F₁(a; b; z) = ∑ (a)_n/((b)_n n!) zⁿ`, entire, and Kummer's transformation `e^{−z}₁F₁(a; b; z) = ₁F₁(b − a; b; −z)` [BDeSS10b, §4.3]
- `ClassicalAnalysis/HypergeometricIntegrals.lean` — the series `₂F₂`, `₁F₂` and the terminating `₂F₁(−n, b; c; z)`, the Laguerre polynomials against rising factorials and the Laplace transform `∫₀^∞ e^{−zu}u^λL_n^α(u) du` [MOS, p. 245], the radial factor of a polynomial weight `q(r²)` in the radial–angular series and its `₂F₂` sum for `q = 2ᵖp!L_p^{c−1}`, the `cos` integral against the Gegenbauer weight through `₁F₂`, and `(α)_ℓ = Γ(α + ℓ)/Γ(α)` [BDeSS08, pp. 2–4]
- `ClassicalAnalysis/WatsonSummation.lean` — Gauss's theorem `₂F₁(α, β; γ; 1) = Γ(γ)Γ(γ − α − β)/(Γ(γ − α)Γ(γ − β))`, Gauss's second theorem at `1/2`, and Watson's theorem `₃F₂(a, b, c; (a + b + 1)/2, 2c; 1)` in closed form for `a, b, c > 0`, `2c − a − b > −1`, by Euler's integrals [BDeSS10b, §4.3, p. 8]
- `ClassicalAnalysis/CylindricalRiemannLebesgue.lean` — Riemann–Lebesgue lemmas for phases that are the distance to a point, to an axis or to a line, `∫ e^{iρ dist(x, ℝη)} h(x) dx → 0`, and the continuity of linear isometries acting on `L¹` [BDeSS10b, Theorem 2]
- `ClassicalAnalysis/CylindricalSpectrumSeries.lean` — term-by-term integration of `∫₀^∞ e^{−r²/2}rᴺ∫_{−1}^{1} g(rρ√(1 − t²))F(t) dt dr` for the `cos` and `sinc` profiles, and the coefficient identities collapsing to `₁F₁` [BDeSS10b, §4.3, pp. 8–10]
- `ClassicalAnalysis/SphericalCoordinatesThree.lean` — spherical coordinates `(r, θ, φ)` on `ℝ³`: injectivity, null complement of the image, the Jacobian `r² sin θ` and the change of variables
- `ClassicalAnalysis/DiracWeylIntertwining.lean` — maps intertwining two Dirac–Weyl systems, and the Dirac–Weyl relations of reflections and radial multipliers
- `ClassicalAnalysis/HilbertSumMultiplier.lean` — the bounded multiplier `∑ᵢ cᵢPᵢ` of a Hilbert sum for bounded `c`: its values, norm bound, `1`, products, commutation, adjoint, and the extensionality of bounded operators on a Hilbert sum
- `ClassicalAnalysis/Forms/Calculus.lean` — the calculus of differential forms [BDS05, §§3–4] in any ring with coordinate multiplications `xᵢ`, derivatives `∂ᵢ`, `dxⁱ ∧` and contractions `∂_{xᵢ} ⌋` under the Weyl and canonical anticommutation relations: `d`, `d*`, `D = d + d*`, `D̃`, `Δ`, the Euler operator `E`, `E⌋`, `E⌉`, the Lie derivatives `𝓛_E = dE⌋ + E⌋d`, `𝓛*_E`; `d² = d*² = 0`, `dd* + d*d = −Δ`, Lemma 4.1, `𝓛_E = E + d⌋` (Lemma 4.2), `𝓛*_E = E + d*⌉` (Corollary 4.7), the commutation rules, transport along ring isomorphisms
- `ClassicalAnalysis/Forms/Coordinate.lean` — forms as families of coefficients indexed by subsets: the signs `(−1)^{#{a ∈ A : a < j}}`, `dxʲ ∧`, `∂_{xⱼ} ⌋`, the Hodge star, their relations, and the coefficient formulas of `d`, `d*`, `E`, `Δ`; polynomial forms and the Euler operator on homogeneous polynomials
- `ClassicalAnalysis/Forms/CoordinateSmooth.lean` — smooth forms on an open `Ω` as a form calculus (Schwarz's theorem), restriction to open subsets, the Helmholtz identities, and the witnesses for [BDS05, pp. 9, 22]
- `ClassicalAnalysis/Forms/PolynomialEuler.lean` — [BDS05, §6]: polynomial forms split into the components `Φ_k^r`, `𝓛_E = k + r` and `𝓛*_E = k + m + 1 − r` on them, the inverses `𝓛_E⁻¹`, `𝓛*_E⁻¹` and their commutations, the Poincaré and dual Poincaré lemmas for polynomial forms by the Euler operator; the witnesses for the table of p. 21 and Remark 6.1 (iii)
- `ClassicalAnalysis/Forms/ContractiblePoincare.lean` — the Poincaré lemma on an open smoothly contractible set: a closed `(s + 1)`-form is exact, by the homotopy operator `Kω = ∫₀¹ ι_{∂t}(H*ω) dt` and mathlib's rule `d(H*ω) = H*(dω)`; star-shaped sets are smoothly contractible
- `ClassicalAnalysis/Forms/HomogeneousExpansion.lean` — the homogeneous expansion of a form with power-series coefficients converges locally uniformly on the ball of convergence; `(1 + t²)⁻¹` has no power series at `0` on `(−2, 2)`, and the closed form `(1 + x₀²)⁻¹ dx⁰ ∧ dx¹` is analytic on `B(0, 2)` without converging homogeneous expansion there [BDS05, p. 28]
- `ClassicalAnalysis/FinitePartRemovable.lean` — the continuation of the half-line finite part is continuous at a removable pole, with its value at real points; and at a genuine pole, the constant Laurent coefficient [BDKDE11]
- `ClassicalAnalysis/HilbertDiracPowerFourier.lean` — [BDeS05, §§4–5]: the Fourier symbols of `∂_v(−Δ)ᵏ` and `(−Δ)ᵏ`, the kernels of `𝓗(−Δ)ᵏ` and `𝓗∂(−Δ)ᵏ` with their symbols (Table 1, rows 3, 4, 7, 8), the Fourier forms of `E^{(p)}(0±)`, and the printed `2√πr` refuted
- `ClassicalAnalysis/TemperedProduct.lean` — genuine products and convolutions of tempered distributions read on the Fourier side: function distributions, `IsTemperedProduct`, `IsTemperedConvolution`, uniqueness, symmetry and the derivation rules [BDKDE04, §5]
- `ClassicalAnalysis/BumpSchwartz.lean` — smooth bump functions as real Schwartz test functions, the one construction behind the test functions of the distribution modules
- `ClassicalAnalysis/NormalizedRadial/Convolution.lean` — the convolutions `T* ∗ T*`, `U* ∗ T*`, `U* ∗ U*` and the products `T*·T*`, `U*·U*` on their regions of genuineness and as defined distributions, with their constants, commutation and derivative rules, and `ΔT*`, `ΔU*` [BDKDE04, Theorem 4.1, Lemmas 4.2–4.3, Corollary 4.10, Proposition 5.1]
- `ClassicalAnalysis/NormalizedRadial/KernelConstants.lean` — the constants of the generalized Cauchy and Hilbert kernels and the values of the normalizing factor `N(s)` on `ℝᵐ`
- `ClassicalAnalysis/AlgebraValuedConvolution.lean` — tempered distributions valued in a real algebra with a finite basis, read through linear functionals: convolution by a Fourier symbol, coefficient bounds, Sobolev estimates and Hardy boundary values, for the Clifford algebras `ℝ_{0,m}` and `ℝ_{p,q}` [BDKD05b, BDKD06c]
- `ClassicalAnalysis/NormalizedRadial/Connections.lean` — the Riesz potentials `I^λ`, `J^λ` of both kinds and their compositions, the Hilbert and Hilbert–Dirac kernels, `iω`, `r`, `r²` as members of the `T*`, `U*` families and their actions [BDKDE04, §4; BDKDE04b, §§3–6], with five printed forms refuted; [BDKDE06]: `𝓗 = J⁰`, `R_α` and Horváth's `N⃗` as functions, the Hilbert and Hilbert–Dirac transforms of `T*`, `U*` continued, `𝓗∂ = ∂𝓗`
- `ClassicalAnalysis/DiracPowerFundamental.lean` — the complex powers `∂^μ` through their symbols and their fundamental solutions for every admissible `μ`: in odd dimension and off the exceptional set in even dimension, scalar and vector parts, and the convolution condition of §6.3 [BDKDE04, §6; BDeS05, §4.3]; [BDKDE06, §7.3]: `T* ∗ T*`, `U* ∗ U*` and the mixed terms of `∂^μE_μ`
- `ClassicalAnalysis/LogFundamental.lean` — even dimension: `∂ ln r = (2/a_m)U*₋₁`, `E_m` and the logarithmic fundamental solutions `(p ln r + q)T*`, `(p ln r + q)U*` of `∂^{m+k}` with the recurrences (6.19)–(6.20), the printed `E_m` and `p₀` refuted [BDKDE04, §6.2, Proposition 6.1]
- `ClassicalAnalysis/SolidHarmonic.lean` — solid harmonics on a real inner product space: directional derivatives, homogeneity and Euler's identity, the Laplacian in a basis
- `ClassicalAnalysis/SolidHarmonicFourier.lean` — solid harmonics `Q` of degree `p` on a finite-dimensional inner product space, multiplication by `Q` on Schwartz functions, the Fourier transform of `Q·T*_s` by induction on `p`, the normalized distributions `T*_{s,Q}` entire in `s` with `𝓕[T*_{s,Q}] = (−i)ᵖT*_{−s−d−2p,Q}` and their values at the exceptional points, `Q(∂)` through its symbol, and `𝓕[1] = δ` [BDKD06, §§2–4]
- `ClassicalAnalysis/ConvolutionKernelSymbols.lean` — [BDeS04c]: the symbols of the Riesz transforms `−i⟨ξ, v⟩/|ξ|` and of the Hilbert transform of the line `(1/π)Pv(1/x)`; the symbol estimate of the Hilbert–Dirac operators for `s = 0`; multiplication of `∂ᵥ(−Δ)ˡδ` by a solid harmonic, Lemma 4.2 and Lemma 4.1 (ii)–(iii) in coordinates
- `ClassicalAnalysis/HilbertLikeOperator.lean` — [BDKDE05b, §4]: Hilbert-like operators: if `(1 + B)/2` is a projection with range `M` then `B² = 1` and `B` fixes exactly `M` (Proposition 4.3); for an isometry `N` with `N² = −1` carrying `M` onto `Mᗮ`, `P^⊥ = −NPN`; the reflection `K = P + NPN = 2P − 1`, an involutive, self-adjoint, unitary operator with `P = ½ + ½K` (Example 4.6)
- `ClassicalAnalysis/FourierMultiplierL2.lean` — Fourier multipliers `𝓕⁻(σ · 𝓕f)` on `L²(V; ℂ)` through Plancherel: bounded by `sup |σ|`, multiplicative in `σ`, adjoint with `σ̄`; the Riesz transforms on `L²` — bounded, skew-adjoint, commuting, `∑ R_{bᵢ}² = −1`, the principal value convolutions on Schwartz functions; on the line the Hilbert operator `H = i𝓗`, the multiplier `sgn ξ`, with `H² = 1`, `H* = H`, `H` unitary [BDKDE05b, §§1, 3]
- `ClassicalAnalysis/SolidHarmonicProduct.lean` — [BDKD05bb, §3]: `T*_{s,Q}` as the locally integrable function `π^{(s+d)/2+p}/Γ((s+d)/2+p)|x|^sQ(x)` for `Re s > −d − p`, its product with a solid harmonic `R` as a function on `Re s > −d − p − r` by analytic continuation, `𝓕[T*_{s,Q}]` as a function, `T*_{s,Q}` linear in `Q`; the witnesses that `x₀/|x₀ + x|^{m+1+2p}` has no distributional limit for `p ≥ 1` and that `1/x` is not integrable
- `ClassicalAnalysis/HomogeneousLocalIntegrability.lean` — a function homogeneous of degree `−d` on a `d`-dimensional space, continuous and nonzero at a point, is not locally integrable [BDKD05bb, Proposition 5.1 (i)]
- `ClassicalAnalysis/SobolevFourierFunction.lean` — mathlib's `W₂ˢ` (`MemSobolev s 2`) on the Fourier side: `T ∈ W₂ˢ` iff `𝓕T` is a function `g` with `(1 + |ξ|²)^{s/2}g ∈ L²`; symbols of order `p` map `W₂ˢ` to `W₂^{s−p}` with a norm bound [BDKD05bb, §5.2]
- `ClassicalAnalysis/NormalizedRadial/PlaneConvolution.lean` — [BDKD06c, §3]: `T*_λ`, `U*_λ` on `ℝ²`: `c(λ, μ)`, the scalar part `∑ⱼ U*_{λ,j} ∗ U*_{μ,j} = 2π/(λ + μ + 2) c(λ − 1, μ − 1)T*_{λ+μ+2}` of `U*_λ ∗ U*_μ` in `ℝ_{2,0}`, the Riesz transforms as principal values, `T*_{−4} = −¼Δδ`
- `ClassicalAnalysis/HalfSpace/FourierExtension.lean` — the extension `U(x, z) = 𝓕⁻(e^{−2π|ξ|z}G)(x)` of `G ∈ L²` to the upper half space: `U(·, z) ∈ L²`, Plancherel in each slice, the `L²` boundary limit `𝓕⁻G`, `U` of class `C¹` with its derivative
- `ClassicalAnalysis/HalfSpace/SlicePairing.lean` — for a solution of `∂_z u = ∑ⱼ Aⱼ∂ⱼu` with bounded `L²` slices, the pairings `t ↦ ∫⟪g, u(·, t)⟫` against Schwartz functions are differentiable, with derivative the pairing against `−∑ⱼ Aⱼ*∂ⱼg`
- `ClassicalAnalysis/HalfSpace/PaleyWiener.lean` — the `L²` Paley–Wiener theorem of the upper half space: a `C¹` solution of `∂_z u = ∑ⱼ Aⱼ∂ⱼu` with `A(ξ)² = −|ξ|²` and bounded `L²` slices is `𝓕⁻(e^{−2π|ξ|z}G)` for a square-integrable `G` in the decaying eigenspace of `2πiA(ξ)`, with `∫|G|²` the least bound of `∫|u(·, z)|²`; conversely every such extension solves the system
- `ClassicalAnalysis/HalfSpace/PoissonKernel.lean` — the Poisson kernel `P_z` of the upper half space: `𝓕⁻(e^{−2π|ξ|z}) = P_z` by subordination and Gaussian mixtures, `∫P_z = 1`, `P_z ∈ L¹ ∩ L²`, and the Poisson representation `𝓕⁻(e^{−2π|ξ|z}G) = P_z ∗ 𝓕⁻G` for `G ∈ L²`
- `ClassicalAnalysis/HalfSpace/PoissonNontangential.lean` — for `f ∈ L²(ℝⁿ)`, the Poisson integral `P_z ∗ f` tends to `f(x₀)` inside every cone `|x − x₀| < αz`, for almost every `x₀`, at the Lebesgue points of `f` through a dyadic bound on the kernel
- `ClassicalAnalysis/HyperplaneRadon.lean` — [BDKD07, Lemmas 5.1–5.2]: the Radon transform `R[f](n, s) = ∫_{n^⊥} f(sn + y) dy` on hyperplanes, for functions with values in a normed space: Fubini through the isometry `ℝ × n^⊥ ≃ V`, `R[f](−n, −s) = R[f](n, s)`, translation, the central slice theorem `F_{s→q}[R[f](n, s)](q) = F[f](qn)`, and on Schwartz functions the continuous linear map `𝓢(V) → 𝓢(ℝ)` with the derivative rule `R[∂_v f] = ⟨v, n⟩∂ₛR[f]` and the convolution rule `R[f₁ ∗ f₂](n, ·) = R[f₁](n, ·) ∗ R[f₂](n, ·)`
- `ClassicalAnalysis/HyperplaneRadonKernels.lean` — [BDKD07, §§5–6]: for a tempered `K` whose Fourier transform is a function smooth off the origin and `f` Schwartz with `F[f]` compactly supported off the origin, `K ∗ f` is Schwartz and `F_{s→q}[R[K ∗ f](n, s)] = σ(qn)F[f](qn)`; the line Hilbert transform `i(1/π)Pv(1/u) ∗` has symbol `sgn`, and `∂ₛᵖ` of it `sgn(q)(2πiq)ᵖ`; `R[g] = Q(n)∂ₛᵖR[f]` when `F[g] = (2πi)ᵖQF[f]`; the Radon transform of the Riesz kernel `x/|x|^{m+1}`, `π^{(m−1)/2}/Γ((m + 1)/2) n/u`; `C₁^ν` by Rodrigues' formula and its integral; `F[exp(2πi⟨a, x⟩)] = δ_a`
- `ClassicalAnalysis/YoungConvolution.lean` — Young's convolution inequality in lintegral form: for f, g ≥ 0 on a commutative group with an invariant measure, 1 ≤ p, q ≤ r and 1/p + 1/q = 1 + 1/r, ∫ (∫ f(y) g(x − y) dy)^r dx ≤ ‖f‖_p^r ‖g‖_q^r, by Hölder for three factors and Tonelli
- `ClassicalAnalysis/SmoothRemovableSingularity.lean` — a removable singularity for smoothness: C^∞ off 0, continuous at 0, iterated derivatives tending to 0 ⇒ C^k, C^∞
- `ClassicalAnalysis/ScalingDerivativeBound.lean` — g(sz) = s^d H(s, z) gives ‖Dʲg(x)‖ ≤ M‖x‖^{d−j} near 0
- `ClassicalAnalysis/TaylorRemainderSmooth.lean` — Taylor in one variable with parameters: ψ(r, ω) = ∑_{k<d} rᵏ/k! ∂_rᵏψ(0, ω) + r^d R(r, ω), R smooth
- `ClassicalAnalysis/PolarTestFunction.lean` — test functions from their polar form (after Helgason): ψ(r, ω) smooth, even, with homogeneous ∂_rⁿψ(0, ·), is φ(rω) for a smooth compactly supported φ
- `ClassicalAnalysis/HalfLinePowerResidues.lean` — the continuation of ∫₀^∞ x^λ φ: F_N(s) = mellin R_N s + ∑_{k≤N} c_k/(s + k) is holomorphic on Re s > −N off the poles, and (s + k)F_N(s) → φ^{(k)}(0)/k!, the residues of x₊^λ [DSS92, III.5.2]
- `ClassicalAnalysis/ContinuousPartials.lean` — partial derivatives continuous at a point give the Fréchet derivative there, so continuous partials on an open set give C¹
- `ClassicalAnalysis/PoissonKernel.lean` — Poisson kernel harmonic off its pole
- `ClassicalAnalysis/TaylorPolynomial.lean` — function equal to its Taylor polynomial
- `ClassicalAnalysis/Complexification.lean` — a real continuous m-linear form p on ℝ^N complexified as w ↦ ∑_{i : Fin m → Fin N} p(e_{i₁}, …, e_{i_m}) ∏ₖ (wₖ)_{iₖ} on ℂ^N: equal to p at real arguments, of norm at most N^m ‖p‖ in the sup norm; termwise on a formal multilinear series, of radius at least the real radius over N
- `ClassicalAnalysis/Subharmonic/Polydisc.lean` — Hartogs' lemma with a continuous majorant: continuous φ_k below their closed-ball means on an open U of a finite-dimensional space with a Haar measure, bounded above, with limsup φ_k ≤ H pointwise, H continuous, satisfy φ_k ≤ H + η eventually, uniformly on compact subsets of U; in ℂ^d, functions below their disc means in each variable separately are below their polydisc means (Fubini), so the lemma holds for them and for separately subharmonic functions
- `ClassicalAnalysis/AnalyticDerivativeEstimate.lean` — a smooth f : E → F, E finite-dimensional, F complete, is real-analytic on an open Ω iff ‖Dⁿf(x)‖ ≤ n! C Aⁿ on each compact K ⊆ Ω; the vector-valued Taylor remainder in one variable
- `ClassicalAnalysis/Gaussian/SegalBargmann.lean` — the Segal–Bargmann transform of a real L² function is entire and intrinsic and extends the heat semigroup e^{Δ/2}; u(t, x) = ∫ ρ(t, x − y) φ(y) dy solves ∂ₜu = ½∂ₓ²u with u(0⁺, ·) = φ where φ is continuous, and e^{tΔ/2} e^{sΔ/2} = e^{(s+t)Δ/2} [DDG23, (6.1)–(6.2)]; ∂ e^{Δ/2} f = e^{Δ/2} ∂f, also for weak derivatives on W^{k,2} [DDG23, Definition 6.1, Lemma 6.6]
- `ClassicalAnalysis/RieszFourier.lean` — the Fourier transform of |x|^{−a} on a finite-dimensional real inner product space of dimension d, 0 < a < d: Riesz's formula ∫ |x|^{−a} 𝓕φ = π^{a − d/2} Γ((d − a)/2)/Γ(a/2) ∫ |ξ|^{a−d} φ for Schwartz φ, by Gaussian subordination r^{−a} = π^{a/2}/Γ(a/2) ∫₀^∞ t^{a/2−1} e^{−πtr²} dt, ∫ e^{−πt|x|²} 𝓕φ = t^{−d/2} ∫ e^{−π|ξ|²/t} φ and ∫₀^∞ t^{c−1} e^{−β/t} dt = β^c Γ(−c); with a linear weight, 1 < a < d + 1, ∫ ⟨x, m⟩ |x|^{−a} 𝓕φ = −i π^{a − d/2 − 1} Γ((d + 2 − a)/2)/Γ(a/2) ∫ ⟨ξ, m⟩ |ξ|^{a−d−2} φ, through ⟨x, m⟩ 𝓕φ = (2πi)⁻¹ 𝓕[∂_m φ] and an integration by parts against the Gaussian; so the Fueter–Sce–Qian map on x^{−1} in every dimension, even n included [DDG23, Theorem 4.4, ℓ = −1]: F⁻¹[(2π|ξ|)^{n−1} F[x^{−1}]] = λₙ x̄/|x|^{n+1} = P^{(−1)}, λₙ = 2^{n−1} Γ((n+1)/2)², coordinatewise as tempered distributions; integration by parts against a weight singular at 0, ∫ f ∂_v φ = −∫ (∂_v f) φ for |f| ≤ C|x|^{−α}, |∂_v f| ≤ C|x|^{−α−1}, α + 1 < d; and the Fueter–Sce–Qian map on x^{−k}, 1 ≤ k ≤ n, every n [DDG23, Theorem 4.4]: ∂₀^{k−1}(⟨x, m⟩/|x|²) has Fourier transform (2πiξ₀)^{k−1} K and F⁻¹[(2π|ξ|)^{n−1} (2πiξ₀)^{k−1} K] = λₙ ∂₀^{k−1}(⟨x, m⟩/|x|^{n+1}) as distributions, so τₙ[x^{−k}] = P^{(−k)} coordinatewise, and off the origin as the function P^{(−k)} itself, against test functions vanishing near 0
- `ClassicalAnalysis/FinitePart.lean` — the finite part Fp x₊^μ on the real line [BDKS05, §1]: for −n − 1 < μ < −n, ⟨Fp x₊^μ, φ⟩ = ∫₀^∞ x^μ (φ(x) − ∑_{j<n} φ^{(j)}(0) xʲ/j!) dx converges and is the ε-limit of ∫_ε^∞ x^μ φ + ∑_{j<n} φ^{(j)}(0)/j! ε^{μ+j+1}/(μ + j + 1) [BDKS05, (1.1)]; the multiplication rule ⟨Fp x₊^μ, xφ⟩ = ⟨Fp x₊^{μ+1}, φ⟩ and the derivative rule −⟨Fp x₊^μ, φ′⟩ = μ⟨Fp x₊^{μ−1}, φ⟩ for real μ ∉ {0, −1, −2, …} [BDKS05, Proposition 1.1]
- `ClassicalAnalysis/Plancherel.lean` — Plancherel's theorem for integrable square-integrable functions with values in a complex inner product space: the L² Fourier transform is the Fourier integral a.e., ∫|𝓕f|² = ∫|f|²
- `ClassicalAnalysis/Gaussian/SegalBargmannIsometry.lean` — Bargmann's isometry: |U[f](x + iy)|² e^{−y²} is integrable on ℝ² with integral √π ∫ f² for real f ∈ L²(ℝ) [DDG23, §6.1]
- `ClassicalAnalysis/Gaussian/SegalBargmannLp.lean` — U on L²: f ↦ U[f](x + iy) e^{−y²/2} is a linear map L²(ℝ) → L²(ℝ², ℂ) with ‖U f‖² = √π ‖f‖², injective with closed range [DDG23, §6.1]; the Fourier form U[f](z) = ∫ e^{2πiξz − 2π²ξ²} 𝓕f(ξ) dξ, and e^{tΔ/2} the Fourier multiplier e^{−2π²tξ²}, a contraction of L² with e^{tΔ/2} φ → φ in L² as t → 0⁺ [DDG23, p. 18; (6.1)]; for complex f ∈ L²(ℝ, ℂ), ∫∫ |U[f](x + iy)|² e^{−y²} = √π ∫ |f|², π^{−1/4} U a unitary isomorphism onto the Bargmann space HL²(ℂ, e^{−y²}) [DDG23, §6.1], in which the z^k e^{−z²/4} are a complete orthogonal system
- `ClassicalAnalysis/Gaussian/HermiteFunctions.lean` — the Hermite functions h_k = H_k(y) e^{−y²/2}: U[h_k] = 2^{−1/2} z^k e^{−z²/4}, e^{Δ/2} h_k = 2^{−1/2} x^k e^{−x²/4}, U[−f″ + y² f] = (2z ∂_z + z² + 1) U[f], U[f(· − a)](z) = U[f](z − a), U[e^{iby} f](z) = e^{ibz − b²/2} U[f](z + ib), ∫ h_j h_k = √π 2^k k! δ_{jk}, the normalized h_k a Hilbert basis of L²(ℝ, ℂ) and their images (2π 2^k k!)^{−1/2} z^k e^{−z²/4} one of the Bargmann space, with reproducing kernel ∑_k conj(e_k(z)) e_k(w)/(2π 2^k k!), −h_k″ + y² h_k = (2k + 1) h_k, 𝓕[h_k](ξ) = √(2π) (−i)^k h_k(2πξ), the L² Fourier eigenfunctions h_k(√(2π) ·), complete, so 𝓕⁴ = 1 on L²(ℝ, ℂ) and 𝓕 = ∑_k (−i)^k ⟨ψ_k, ·⟩ ψ_k, U[F](z) = ∑_k ⟨h_k, F⟩/(√π 2^k k!) · 2^{−1/2} z^k e^{−z²/4}, and ∑_k |a_k|² 2π 2^k k! = √π ‖F‖² for the Taylor coefficients of e^{z²/4} U[F], every such weighted-ℓ² power series arising
- `ClassicalAnalysis/Gaussian/MehlerKernelBounds.lean` — e^{−tH} preserves positivity, ‖M_t(x, ·)‖₂² = M_{2t}(x, x), and the sharp bound |(e^{−tH} F)(x)| ≤ √(M_{2t}(0, 0)) ‖F‖₂ a.e., no smaller constant holding for F = M_t(0, ·); e^t M_t(x, y) → π^{−1/2} e^{−(x² + y²)/2} as t → ∞, the kernel of the projection onto the ground state, so e^t ∫ M_t(x, y) F(y) dy → ⟨h₀, F⟩ h₀(x)/√π at every x
- `ClassicalAnalysis/Gaussian/MehlerFormula.lean` — Mehler's formula ∑ e^{−(2k+1)t} h_k(x) h_k(y)/(√π 2^k k!) = M_t(x, y) for all x, y, and the Chapman–Kolmogorov equation ∫ M_s(x, z) M_t(z, y) dz = M_{s+t}(x, y), and for the Hermite polynomials ∑ r^k He_k(u) He_k(v)/k! = (1 − r²)^{−1/2} exp((2ruv − r²(u² + v²))/(2(1 − r²))), 0 < r < 1
- `ClassicalAnalysis/Gaussian/OscillatorUltracontractive.lean` — the oscillator semigroup is ultracontractive: |(e^{−tH} F)(x)| ≤ K_t ‖F‖₂ a.e., K_t = ∑ e^{−(2k+1)t} √(k + 2)
- `ClassicalAnalysis/Gaussian/MehlerKernel.lean` — Mehler's kernel M_t(x, y) of the harmonic oscillator: ∫ M_t(x, y) h_k(y) dy = e^{−(2k+1)t} h_k(x), ∫ M_t(x, x) dx = 1/(2 sinh t), and (e^{−tH} F)(x) = ∫ M_t(x, y) F(y) dy a.e. for every F ∈ L²(ℝ)
- `ClassicalAnalysis/Gaussian/OrnsteinUhlenbeck.lean` — Mehler's formula on the Hermite polynomials, ∫ He_k(a x + b y) dγ(y) = a^k He_k(x) for a² + b² = 1; the Ornstein–Uhlenbeck operator on L²(γ) = ⨁̂ ℝ He_k, self-adjoint with eigenvalue k on He_k, its semigroup P_t, a contraction semigroup leaving γ invariant, Mehler's integral operator on the He_k, and ‖P_t f − P₀ f‖ ≤ e^{−t} ‖f − P₀ f‖; Gebelein's inequality |⟪F, P_t G⟫ − ⟪F, P_0 G⟫| ≤ e^{−t} ‖F − P_0 F‖ ‖G − P_0 G‖, the maximal correlation of Gaussians
- `ClassicalAnalysis/Gaussian/OrnsteinUhlenbeckKernel.lean` — Mehler's formula for the Ornstein–Uhlenbeck semigroup on all of L²(γ): Mehler's kernel K_r(x, v) = (1 − r²)^{−1/2} exp((2rxv − r²(x² + v²))/(2(1 − r²))) is the L²(γ) sum of ∑ r^j He_j(x) He_j/j!, and (P_t F)(x) = ∫ K_{e^{−t}}(x, v) F(v) dγ(v) = ∫ F(e^{−t} x + √(1 − e^{−2t}) y) dγ(y) a.e. for every F ∈ L²(γ), t > 0; P_t positivity preserving, and |(P_t F)(x)| ≤ (1 − r⁴)^{−1/4} exp(r² x²/(2(1 + r²))) ‖F‖ a.e., r = e^{−t}; and P_t a contraction of every L^p(γ), ‖P_t F‖_p ≤ ‖F‖_p for 1 ≤ p ≤ ∞; P_t compact and trace class, its trace (1 − e^{−t})⁻¹ = ∫ K_{e^{−t}}(x, x) dγ(x); the Chapman–Kolmogorov equation ∫ K_r(x, z) K_s(z, y) dγ(z) = K_{rs}(x, y), P_t F continuous for every F ∈ L²(γ), everywhere positive for F ≥ 0, F ≠ 0, and tending to ∫ F dγ at every x as t → ∞; Nelson's time sharp: ‖P_t eˣ‖_q ≤ ‖eˣ‖_p forces q − 1 ≤ e^{2t}(p − 1); P_t eˣ not essentially bounded; (P_t f)′ = e^{−t} P_t f′ for f with bounded derivative, |(P_t f)′|² ≤ e^{−2t} P_t(f′²), and the local and reverse local Poincaré inequalities P_t(f²) − (P_t f)² ≤ (1 − e^{−2t}) P_t(f′²), (1 − e^{−2t}) |(P_t f)′|² ≤ e^{−2t} (P_t(f²) − (P_t f)²); the growth bound He_n(x)² ≤ e √(n + 1) n! e^{x²/2}, and h_k(y)² ≤ e √(k + 1) 2^k k! for the Hermite functions; ∫ He_n e^{ax} dγ = a^n e^{a²/2}
- `ClassicalAnalysis/Gaussian/OrnsteinUhlenbeckGenerator.lean` — the Ornstein–Uhlenbeck semigroup as a C₀-semigroup on L²(γ): P₀ = 1, P_t f → f as t → 0⁺, its generator exactly −L, and P_t f in the domain of L with ‖L P_t f‖ ≤ (e t)⁻¹ ‖f‖
- `ClassicalAnalysis/Gaussian/OrnsteinUhlenbeckDifferential.lean` — the Ornstein–Uhlenbeck operator is −d²/dx² + x d/dx: L f = −f″ + x f′ for f, f′, f″, x f′ ∈ L²(γ), ⟪L f, f⟫ = ∫ f′² dγ, and the covariance identity Cov_γ(f, g) = ∫_0^∞ e^{−t} ∫ f′ P_t g′ dγ dt
- `ClassicalAnalysis/Gaussian/GaussianConcentration.lean` — Gaussian concentration for Lipschitz functions: for |f′| ≤ 1, ∫ e^{λ(f − ∫ f dγ)} dγ ≤ e^{λ²/2} and γ{f − ∫ f dγ ≥ r} ≤ e^{−r²/2} (e^{−r²/(2L²)} for |f′| ≤ L), through Cov_γ(f, e^{λ f}) ≤ λ ∫ e^{λ f} dγ, |P_t f(x) − ∫ f dγ| ≤ e^{−t}(1 + |x|), and concentration for every 1-Lipschitz f, through mollification
- `ClassicalAnalysis/Gaussian/GaussianTails.lean` — the tails of the Gaussian: the Mills ratio bounds r φ(r)/(1 + r²) ≤ γ(r, ∞) ≤ φ(r)/r; E max_i X_i ≤ √(2 log n) for n independent standard Gaussians; Anderson's inequality γ[a − r, a + r] ≤ γ[−r, r]; the Mills ratio γ(x, ∞)/φ(x) decreasing; γ(r, ∞) ≤ ½ e^{−r²/2}; Birnbaum's and Sampford's bounds (√(x² + 4) − x)/2 · φ(x) ≤ γ(x, ∞) ≤ 4 φ(x)/(3x + √(x² + 8)), x > −1; the Mills ratio R convex with x R(x) → 1 and R(x) = ∫_0^∞ e^{−xt − t²/2} dt, and the tail γ(x, ∞) log-concave, its hazard rate φ/γ(·, ∞) = E[X | X > t] (as ∫_t^∞ x φ = φ(t)) increasing with h(x) − x decreasing, and the truncated variance Var(X | X > t) = 1 − h(t)(h(t) − t) ∈ [0, 1], and the loss function ∫_t^∞ (x − t) φ = φ(t) − t γ(t, ∞); the asymptotic expansion γ(x, ∞) ~ φ(x) ∑ (−1)^k (2k − 1)‼/x^{2k+1}, its partial sums alternating about γ(x, ∞) with error at most the first omitted term
- `ClassicalAnalysis/Gaussian/GaussianLogSobolev.lean` — the Gaussian logarithmic Sobolev inequality ∫ f log f dγ − (∫ f dγ) log (∫ f dγ) ≤ ½ ∫ f′²/f dγ for f with f′, f″ bounded and f ≥ c > 0, by the semigroup argument of Bakry and Émery, with equality for exponentials, and for every N(m, v) with constant v/2 (Poincaré: v), and the entropy along the Ornstein–Uhlenbeck semigroup decays like e^{−2t}; in Gross's form Ent_γ(g²) ≤ 2 ∫ g′² dγ
- `ClassicalAnalysis/Gaussian/GaussianHypercontractivity.lean` — Nelson's hypercontractivity theorem ‖P_t f‖_q ≤ ‖f‖_p for 1 ≤ q ≤ 1 + (p − 1) e^{2t}, p ≥ 1, f with f′, f″ bounded and f ≥ c > 0, by Gross's argument from the logarithmic Sobolev inequality, ‖P_t F‖_q ≤ ‖F‖₂ for every F ∈ L²(γ), 1 ≤ q ≤ 1 + e^{2t}, ‖He_n‖_q ≤ (q − 1)^{n/2} √(n!), and ‖p‖_q ≤ (q − 1)^{n/2} ‖p‖₂ for polynomials of degree ≤ n
- `ClassicalAnalysis/Gaussian/GaussianStein.lean` — Stein's characterization of the Gaussian: a probability measure μ on ℝ with a first moment is γ iff ∫ f′ dμ = ∫ x f(x) dμ(x) for every bounded f with bounded derivative, by φ_μ′ = −t φ_μ for its characteristic function, and without the first moment through Stein's equation f′ − x f = h − ∫ h dγ, whose solution for bounded continuous h is bounded with x f bounded, so a small Stein discrepancy bounds |∫ h dμ − ∫ h dγ| (for N(0, v), by 4 |1 − v|), and μ = N(m, v) iff v ∫ f′ dμ = ∫ (x − m) f(x) dμ(x) for v > 0
- `ClassicalAnalysis/Probability/GaussianInformation.lean` — the Cramér–Rao inequality Var(p) ∫ p′²/p ≥ 1 for a positive differentiable density p, with equality only for the Gaussian densities, Gibbs' inequality ∫ p log(p/q) ≥ 0, −∫ p log p ≤ ½ log(2π e Var(p)) with equality only for the Gaussian, and Pinsker's inequality (∫ |p − q|)² ≤ 2 ∫ p log(p/q); the relative entropy of two Gaussians ½ (v₁/v₂ + (m₁ − m₂)²/v₂ − 1 + log(v₂/v₁)), and ∫ |q₁ − q₂| ≤ |m₁ − m₂|/√v; the Gaussian has entropy ½ log(2π e v) and Fisher information 1/v; ∫ |P_t f − 1| dγ ≤ e^{−t} √(2 ∫ f log f dγ), the convergence of the Ornstein–Uhlenbeck semigroup in total variation; the Cameron–Martin formula: the translate of γ by h has density e^{hx − h²/2} with respect to γ, so γ is quasi-invariant under translations and γ(A − h) ≥ e^{−h²/2} γ(A) for symmetric A; −∫ p log p ≤ 1 + log(2 ∫ |x| p), with equality only for the Laplace density (the Laplace law maximizes the entropy at given mean absolute value)
- `ClassicalAnalysis/Gaussian/GaussianMoments.lean` — the moments ∫ x^{2k} dγ = (2k − 1)‼ and ∫ (x − m)^{2k} dN(m, v) = vᵏ (2k − 1)‼, the absolute moments ∫ |x|ᵖ dγ = 2^{p/2} Γ((p + 1)/2)/√π, p > −1, so ∫ |x| dγ = √(2/π); E|X − Y| = 2/√π, E max(X, Y) = 1/√π and Var max(X, Y) = 1 − 1/π for independent standard Gaussians, and E max(X, Y, Z) = 3/(2√π) for three; and x^n = ∑ C(n, 2k) (2k − 1)‼ He_{n−2k}(x), He_n(x) = ∫ (x + iy)^n dγ(y); a probability measure with the moments of γ is γ, as is one with all moments and ∫ He_n dμ = 0 for n ≥ 1, one with all moments invariant under the Ornstein–Uhlenbeck semigroup, and one with all moments, ∫ x² dμ = 1 and invariant under aX + bY, a, b > 0, a² + b² = 1, and without moments one invariant under every aX + bY, a² + b² = 1, is N(0, v) (Herschel–Maxwell), and γ ⊗ γ is invariant under the rotations of ℝ²; and the square of a standard Gaussian has the law χ²₁ = Γ(½, ½), the sum of the squares of two independent ones the exponential law of rate ½, γ ⊗ γ{x² + y² ≤ t} = 1 − e^{−t/2}, with E √(X² + Y²) = √(π/2); the gamma laws form a convolution semigroup, Γ(a, r) ∗ Γ(b, r) = Γ(a + b, r), through the Beta integral, so the n-fold convolution of the law of X² is χ²_n = Γ(n/2, ½), of mean n and variance 2n, from the moments ∫ x^p dΓ(a, r) = Γ(a + p)/(Γ(a) r^p), and the Chernoff bounds Γ(a, r)[t, ∞) ≤ (rt/a)^a e^{a − rt}, t ≥ a/r, and the same for Γ(a, r)(−∞, t], 0 < t ≤ a/r, so χ²_n[n(1 + ε), ∞) ≤ ((1 + ε) e^{−ε})^{n/2} and χ²_n(−∞, n(1 − ε)] ≤ ((1 − ε) e^{ε})^{n/2}, from ∫ e^{sx} dΓ(a, r) = (1 − s/r)^{−a}
- `ClassicalAnalysis/Probability/ClassicalLaws.lean` — a probability measure on [0, ∞) with μ(s + t, ∞) = μ(s, ∞) μ(t, ∞) is δ₀ or exponential, given X > s, X − s ~ Exp(r) and E[X | X > s] = s + 1/r, −log U / r ~ Exp(r) for U uniform on (0, 1), t e^X ~ Pareto(t, r) for X ~ Exp(r), with distribution function 1 − (t/x)^r, x ≥ t, and mean rt/(r − 1) for r > 1, variance rt²/((r − 1)² (r − 2)) for r > 2, and for independent X ~ Exp(r), Y ~ Exp(s), min(X, Y) ~ Exp(r + s) with mean 1/(r + s), E max(X, Y) = 1/r + 1/s − 1/(r + s), and P(X < Y) = r/(r + s), independent of min(X, Y): P(min(X, Y) > t, X < Y) = r/(r + s) · e^{−(r+s)t}, and for s = r, P(X + Y ≤ t) = 1 − e^{−rt}(1 + rt); c X ~ Γ(a, r/c) for X ~ Γ(a, r), with E[1/X] = r/(a − 1) for a > 1; the n-fold convolution of Exp(r) is Γ(n, r) (Erlang), and ∑ₙ p(1 − p)ⁿ Exp(r)^{∗(n+1)} = Exp(pr) (Rényi), X/(X + Y) ~ Beta(a, b) for independent X ~ Γ(a, r), Y ~ Γ(b, r), so X/Y ~ T/(1 − T) with T ~ Beta(a, b), Beta(a, b) having the moments B(a + p, b)/B(a, b) and the mixed moments ∫ x^p (1 − x)^q = B(a + p, b + q)/B(a, b), mean a/(a + b) and variance ab/((a + b)² (a + b + 1)), and U^{1/a} ~ Beta(a, 1) for U uniform on (0, 1), 1 − X ~ Beta(b, a) for X ~ Beta(a, b), Beta(1, 1) being the uniform law, of mean 1/2 and variance 1/12, and P(U + V ≤ t) = t²/2 for 0 ≤ t ≤ 1, 1 − (2 − t)²/2 for 1 ≤ t ≤ 2, for independent uniforms, whose maximum is Beta(2, 1) and minimum Beta(1, 2), P(max(X, Y) ≤ t) = F(t)² in general, Exp(r) having the moments n!/r^n, mean 1/r and variance 1/r², and Γ(n + 1, r)(−∞, t] = 1 − ∑_{k ≤ n} e^{−rt} (rt)^k/k!, the Poisson tail Po(rt){k > n}; ⌊X⌋ is geometric of parameter 1 − e^{−r} for X ~ Exp(r), and X − Y is Laplace, of density (r/2) e^{−r|x|}, mean 0 and variance 2/r², in characteristic functions a Gaussian N(0, V) with V ~ Exp(r²/2), and X/(X + Y) is uniform on (0, 1), P(X − Y ≤ t) = 1 − e^{−rt}/2 for t ≥ 0, for independent X, Y ~ Exp(r), with characteristic function r²/(r² + t²), that of Exp(r) being r/(r − it) and that of Γ(n + 1, r) its (n + 1)-st power; the ratio X/Y of two independent standard Gaussians is Cauchy, P(X/Y ≤ t) = ½ + arctan t/π, so 1/C is standard Cauchy with C, and the Cauchy law has no mean and is the law of tan Θ for Θ uniform on (−π/2, π/2); the Cauchy law C(x₀, γ) has characteristic function e^{itx₀ − γ|t|}, so C(x₀, γ) ∗ C(x₁, δ) = C(x₀ + x₁, γ + δ) and the mean of n independent C(x₀, γ) variables is C(x₀, γ), with c + X ~ C(c + x₀, γ); P(√(X² + Y²) ≤ t) = 1 − e^{−t²/2} (Rayleigh)
- `ClassicalAnalysis/Probability/DiscreteLaws.lean` — a probability measure on ℕ with μ{k ≥ m + n} = μ{k ≥ m} μ{k ≥ n} is geometric, Geom(p){k ≥ n} = (1 − p)ⁿ, given N ≥ m, N − m ~ Geom(p) and E[N | N ≥ m] = m + (1 − p)/p, min(X, Y) ~ Geom(1 − (1 − p)²) for independent X, Y ~ Geom(p), with the factorial moments k! ((1 − p)/p)^k, mean (1 − p)/p, variance (1 − p)/p², P(N even) = 1/(2 − p), P(X = Y) = p/(2 − p) for independent X, Y ~ Geom(p), and characteristic function p/(1 − (1 − p) e^{it}), its (k + 1)-fold convolution having the atoms C(n + k, k) p^{k+1} (1 − p)^n, the law of a Poisson count with a Γ(k + 1, r) rate for p = r/(1 + r), a Poisson count with an Exp(r) rate being Geom(r/(1 + r)) and with a Γ(a, r) rate negative binomial, Γ(a + n)/(Γ(a) n!) (r/(1 + r))^a (1/(1 + r))^n; Po(λ){k > n} ≤ e^{−λ} (eλ/(n + 1))^{n+1} for λ ≤ n + 1 and Po(λ){k ≤ n} bounded by the same for λ ≥ n + 1, and Po(r) has the factorial moments E[N(N − 1)⋯(N − k + 1)] = r^k, so mean and variance r, moment generating function e^{r(e^s − 1)}, Po(r){k + 1} = r/(k + 1) · Po(r){k} and P(N even) = (1 + e^{−2r})/2, E[1/(N + 1)] = (1 − e^{−r})/r, (1 − (1 − p)ⁿ⁺¹)/((n + 1)p) for N ~ Bin(n, p) and −p log p/(1 − p) for N ~ Geom(p), the hypergeometric law C(K, k) C(N − K, n − k)/C(N, n) has mean nK/N and variance nK(N − K)(N − n)/(N²(N − 1)), and Bin(n, p) has the factorial moments n(n − 1)⋯(n − k + 1) p^k, so variance np(1 − p), P(N even) = (1 + (1 − 2p)^n)/2, P(X = Y) = C(2n, n)/4ⁿ for independent X, Y ~ Bin(n, ½), moment generating function (1 − p + p e^t)^n and Bin(n, p){k ≥ np + s} ≤ e^{−2s²/n} (Hoeffding), the same for {k ≤ np − s} and 2e^{−2s²/n} for {|k − np| ≥ s}, Bin(n, p){k ≥ (1 + δ)np} ≤ (e^δ/(1 + δ)^{1+δ})^{np} and Bin(n, p){k ≤ (1 − δ)np} ≤ (e^{−δ}/(1 − δ)^{1−δ})^{np} (Chernoff), and ∑ₙ Po(r){n} Bin(n, p) = Po(pr) (thinning), and Po(r₁){k} Po(r₂){n − k} = Po(r₁ + r₂){n} Bin(n, r₁/(r₁ + r₂)){k}, with Bin(m, p) ∗ Bin(n, p) = Bin(m + n, p) through the characteristic function (1 − p + p e^{it})^n; the beta-binomial law C(n, k) B(a + k, b + n − k)/B(a, b), which is 1/(n + 1) for a uniform parameter; the coupon collector's time ∑_{i < n} (1 + Gᵢ), Gᵢ ~ Geom((n − i)/n) independent, has mean n (1 + 1/2 + ⋯ + 1/n); a uniformly random permutation of n ≥ 1 points has one fixed point on average, with variance 1 for n ≥ 2, a random map of {1, …, n} into itself has none with probability (1 − 1/n)ⁿ → 1/e, n balls in n boxes leave n(1 − 1/n)ⁿ boxes empty on average, m draws of n coupons miss one with probability ≤ n e^{−m/n}, and ∑_{k ≤ n} (−1)ᵏ C(n, k)(n − k)ᵐ maps Fin m → Fin n are onto (inclusion–exclusion), a sum equal to n! for m = n, m people with birthdays uniform on n days share C(m, 2)/n pairs of birthdays on average, the number of fixed points of a random map is Bin(n, 1/n), as is the load Bin(m, 1/n) of a box when m balls fall into n boxes, C(n, k) Dₙ₋ₖ permutations of n points have exactly k fixed points (Dₘ derangements of m points), a proportion tending to e^{−1}/k!, a random permutation of n points is a single k-cycle with probability 1/(k (n − k)!), so cyclic with probability 1/n, and has on average 1/k cycles of length k and Hₙ = 1 + 1/2 + ⋯ + 1/n cycles in all, the cycle through a given point having a length uniform on {1, …, n}, and two given points sharing a cycle with probability 1/2, so that σᵏ has on average d(k) fixed points for 1 ≤ k ≤ n (d the divisor count), and a cycle longer than n/2 with probability ∑_{n/2 < k ≤ n} 1/k, so the hundred prisoners following their cycles succeed with probability more than 3/10, and with probability tending to 1 − log 2 as their number grows, n(n − 1)/4 inversions, (n − 1)/2 descents and 1 + 1/2 + ⋯ + 1/n records, with variance ∑_{k ≤ n} 1/k − ∑_{k ≤ n} 1/k², two positions being records independently; the gambler's ruin equations force the probability k/N of reaching N before 0 from k in the fair game, (1 − (q/p)^k)/(1 − (q/p)^N) in the biased one, and the mean duration k(N − k) of the fair game, k/(q − p) − N/(q − p) · (1 − (q/p)^k)/(1 − (q/p)^N) of the biased one; rejecting the first r ≥ 1 of n candidates in random order and then accepting the first better than all before hires the best with probability (r/n) ∑_{r ≤ m < n} 1/m (the secretary problem), tending to −x log x for r/n → x > 0 and to 1/e for the cutoff ⌊n/e⌋ + 1; in Pólya's urn, starting from one red and one blue ball, k red and n − k blue draws in any order have probability k! (n − k)!/(n + 1)! = ∫ x^k (1 − x)^{n−k} dBeta(1, 1)(x), so the number of red draws is uniform on {0, …, n}; the quicksort equations C₀ = 0, Cₙ = n − 1 + (2/n) ∑_{k < n} Cₖ force Cₙ = 2(n + 1)Hₙ − 4n ~ 2n log n; in the problem of points, the next-round equations force the chance P(Bin(a + b − 1, p) ≥ a) of winning a game interrupted when a wins are needed against b, so 11/16 for 2 against 3 in a fair game, and Pascal's form ∑_{k ≤ b} C(a + k, k) p^{a+1} q^k agrees with it; the largest M of k + 1 ≤ N serial numbers drawn at random from {1, …, N} has mean (k + 1)(N + 1)/(k + 2), so (k + 2)/(k + 1) · M − 1 is an unbiased estimate of N (the German tank problem); the stationary law of the Ehrenfest urn, N balls moving one at a time between two urns, is Bin(N, 1/2), and no other law is; in Banach's matchbox problem the other box holds k of the N matches with probability C(2N − k, N)/2^{2N − k}, a law of mean (2N + 1) C(2N, N)/4ᴺ − 1 ~ 2√(N/π); E|X − Np| = 2ν C(N, ν) p^ν (1 − p)^{N+1−ν} for X ~ Bin(N, p) and ν − 1 ≤ Np ≤ ν (de Moivre), so the simple random walk has E|S_{2n}| = 2n C(2n, n)/4ⁿ ~ √(2/π) · √(2n); a random permutation of n + 2 points has n/3 peaks σ(i) < σ(i + 1) > σ(i + 2) on average; with a votes for one candidate and b < a for the other, counted in a random order, the first is strictly ahead throughout with probability (a − b)/(a + b) (Bertrand's ballot theorem), so the simple random walk avoids 0 up to time 2n with probability C(2n, n)/4ⁿ, that of being at 0 at time 2n, which tends to 0 (the walk is recurrent), and it reaches every level a ≥ 1, P(max_{k ≤ n} S_k ≥ a) → 1; it first returns to 0 at time 2m with probability u_{2m}/(2m − 1), with infinite mean, and its last visit to 0 before time 2k + 2m is at 2k with probability u_{2k} u_{2m}, u_{2j} = C(2j, j)/4ʲ (the discrete arcsine law); with a votes for one candidate and b ≤ a for the other the first is never behind with probability (a − b + 1)/(a + 1), so the orders of n votes each never putting the first behind number the Catalan number Cₙ; P(max_{k ≤ n} S_k ≥ a) = P(S_n ≥ a) + P(S_n > a) for a level a ≥ 1 (the reflection principle), so P(max_{k ≤ n} S_k = r) = P(S_n = r) + P(S_n = r + 1), and the walk first reaches a at time n with probability (a/n) P(S_n = a) (the hitting time theorem); the secretary limit goes through ∑_{a_n < k ≤ b_n} 1/k → −log c for a_n/b_n → c > 0
- `ClassicalAnalysis/Probability/PlanarLaws.lean` — (√(−2 log U) cos 2πV, √(−2 log U) sin 2πV) is a pair of independent standard Gaussians for independent uniforms U, V (Box–Muller), and conversely the polar radius and angle of γ ⊗ γ are independent, Rayleigh and uniform on (−π, π), so Y/X is standard Cauchy and independent of X² + Y² ~ Exp(1/2), so the Cauchy law has E|X|^p = 1/cos(πp/2) for −1 < p < 1, as is X²/(X² + Y²) ~ Beta(1/2, 1/2) (arcsine), and (X + Y)/2 ~ N(0, 1/2) is independent of (X − Y)²/2 ~ χ²₁; √U (cos 2πV, sin 2πV) is uniform on the unit disk; for independent X ~ Γ(a, r), Y ~ Γ(b, r), X + Y ~ Γ(a + b, r) and X/(X + Y) ~ Beta(a, b) are independent, and for exponentials X + Y ~ Γ(2, r) is independent of the uniform X/(X + Y), and min(X, Y) ~ Exp(2r) is independent of max(X, Y) − min(X, Y) ~ Exp(r), so |X − Y| ~ Exp(r); (min(U, V), max(U, V)) has density 2 on {0 < x < y < 1} for independent uniforms; P(X > 0, Y > 0) = 1/4 + arcsin ρ/(2π) for a centred Gaussian pair of correlation ρ (Sheppard), so P(XY > 0) = 1/2 + arcsin ρ/π, and E max(X, Y) = √((1 − ρ)/π)
- `ClassicalAnalysis/Probability/ExtremeLaws.lean` — P(max_{i ≤ n} X_i ≤ t) = F(t)^n for n independent variables, so t^n for uniforms, and P(max_{i ≤ n} X_i − log n ≤ t) → e^{−e^{−t}} for independent Exp(1) variables (Gumbel), P(max_{i ≤ n} X_i ≤ n^{1/r} t) → e^{−t^{−r}} for Pareto(1, r) variables (Fréchet), E max_{i ≤ n} X_i = 1 + 1/2 + ⋯ + 1/n for Exp(1) variables, so E max_{i ≤ n} X_i − log n → γ, max_{i ≤ n} U_i ~ Beta(n, 1) with mean n/(n + 1) and min_{i ≤ n} U_i ~ Beta(1, n) with mean 1/(n + 1) for uniforms, so the range max − min has mean (n − 1)/(n + 1), the number of n independent uniforms below t is Bin(n, t), so their k-th smallest is Beta(k, n + 1 − k), the binomial tail being an incomplete Beta integral, and two uniform cuts of [0, 1] give the sides of a triangle with probability 1/4, a needle of length l on a floor ruled at spacing d ≥ l crosses a line with probability 2l/(πd) (Buffon), two independent uniforms fall in the quarter disc U² + V² ≤ 1 with probability π/4 and three in the octant U² + V² + W² ≤ 1 of the unit ball with probability π/6, so by the strong law the proportion of independent uniform points of the square in the quarter disc tends to π/4 almost surely (Monte Carlo integration converging almost surely), and the lattice points (a, b) ∈ ℕ² with a² + b² ≤ R² number ~ πR²/4 (Gauss's circle problem, leading term), min_{i ≤ n} X_i ~ Exp(nr) for Exp(r) variables and P(n min_{i ≤ n} U_i > t) → e^{−t}, P(n(1 − max_{i ≤ n} U_i) ≥ t) → e^{−t} for uniforms, and P(max_{i < n} X_i ≤ a_n + x/a_n) → e^{−e^{−x}} for independent standard Gaussians, n φ(a_n)/a_n = 1 (Gumbel); P(U_1 + ⋯ + U_n ≤ t) = t^n/n! for 0 ≤ t ≤ 1, so ∑_n P(U_1 + ⋯ + U_n ≤ 1) = e, the mean number of uniforms needed to exceed 1; the sum of n + 1 independent Exp(r) variables is Γ(n + 1, r), and the partial sums S_k satisfy P(S_{m+1} ≤ t < S_{m+2}) = e^{−rt} (rt)^{m+1}/(m + 1)! (a Poisson count of arrivals)
- `ClassicalAnalysis/Probability/DerivedLaws.lean` — The lognormal law is not determined by its moments: the image under exp of the Gaussian with density 1 + sin(2πy) has the moments e^{k²/2} of the lognormal law without being it, whereas a law on a bounded interval is determined by its moments; ∫ xˢ d(exp_* N(μ, v)) = e^{sμ + vs²/2}, so the lognormal law has mean e^{μ + v/2} and variance e^{2μ + v} (eᵛ − 1), and the product of independent lognormal variables is lognormal; E e^{−s/X²} = e^{−√(2s)} for X ~ N(0, 1), s ≥ 0 (the Lévy law of 1/X²), so 1/X² + 1/Y² and 4/X² have the same Laplace transform, and ∫ e^{−t²/(2y²)} dγ(y) = e^{−|t|}: the Cauchy law is a Gaussian scale mixture with Lévy-distributed variance, and the Lévy law has no mean, 1/X² not being integrable; Student's T = X/√(V/ν), X ~ N(0, 1), V ~ χ²_ν independent, has E|T|ᵖ = ν^{p/2} Γ((p + 1)/2) Γ((ν − p)/2)/(√π Γ(ν/2)) for −1 < p < ν, so E T² = ν/(ν − 2); the Fisher–Snedecor F = (U/m)/(V/n), U ~ χ²_m, V ~ χ²_n independent, has E Fᵖ = (n/m)ᵖ Γ(m/2 + p) Γ(n/2 − p)/(Γ(m/2) Γ(n/2)), so E F = n/(n − 2); with a uniform prior, after k successes in n trials the posterior mean of the success probability is (k + 1)/(n + 2) (Laplace's rule of succession); E max(X, 0) = 1/√(2π) for a standard Gaussian X; E √χ²ₙ₊₁ = √2 Γ((n + 2)/2)/Γ((n + 1)/2), so the length of a standard Gaussian vector in ℝ³ has mean 2√(2/π) (Maxwell); P(W < X) = (s/(r + s))ᵃ for independent W ~ Γ(a, s) and X ~ Exp(r); E|X − Y| = 1/r for independent X, Y ~ Exp(r); P(X < Y < Z) = r/(r + s + t) · s/(s + t) for independent X ~ Exp(r), Y ~ Exp(s), Z ~ Exp(t); E log X = −γ − log r for X ~ Exp(r), γ the Euler–Mascheroni constant; staking the fraction f of one's capital on a bet won with probability p grows it at the mean rate p log(1 + f) + q log(1 − f) ≤ log 2 + p log p + q log q, with equality at f = p − q (the Kelly criterion)
- `ClassicalAnalysis/Probability/LimitLaws.lean` — the exponential law as a limit of geometric laws, P(Nₙ ≥ nt) → e^{−ct} for Nₙ ~ Geom(pₙ), n pₙ → c > 0, and the law of rare events Bin(n, pₙ){k} → Po(c){k} for n pₙ → c, also in law, so a random map of n points has k fixed points with probability → e^{−1}/k!, and the sum of r independent Geom(pᵣ) variables → Po(λ) in law for r(1 − pᵣ) → λ; (N − rₙ)/√rₙ → N(0, 1) in law for N ~ Po(rₙ), rₙ → ∞, and (N − np)/√(np(1 − p)) → N(0, 1) in law for N ~ Bin(n, p), 0 < p < 1 (de Moivre–Laplace), with P((N − np)/√(np(1 − p)) ≤ t) → Φ(t) for every t and likewise for the Poisson and gamma limits, and P(Sₙ ≤ 0) → 1/2 for the simple random walk and the medians ∑_{k ≤ n} e^{−n} nᵏ/k! → 1/2, Γ(n, 1)(−∞, n] → 1/2 and Bin(n, p){k ≤ np} → 1/2, and (X − m)/√m → N(0, 1) in law for X ~ Γ(m, 1), m → ∞; Nₙ/n → Exp(c) in law for Nₙ ~ Geom(pₙ), n pₙ → c > 0, and the sum of m + 1 independent copies → Γ(m + 1, c); (√n)⁻¹ ∑_{i < n} xᵢ → N(0, 1) in law under ν^{⊗n} for ν of mean 0 and variance 1, and (∑ xᵢ − nm)/(σ√n) → N(0, 1) for mean m and variance σ² > 0 (Lindeberg–Lévy), so a law with ∫ x² = 1 and (X + Y)/√2 ~ X for independent copies is N(0, 1) (Pólya, under a second moment only), so (∑ Uᵢ − n/2)/√(n/12) → N(0, 1) for independent uniforms Sₙ/√n → N(0, 1) for the simple random walk and (∑ Xᵢ² − n)/√(2n) → N(0, 1) for independent standard Gaussians (chi-square); (1/n) ∑_{i < n} xᵢ → δ_m in law under ν^{⊗n} for ν integrable with mean m (weak law of large numbers), and N/n → δ_p in law for N ~ Bin(n, p) (Bernoulli), so ∑_{k ≤ n} C(n, k) pᵏ (1 − p)ⁿ⁻ᵏ f(k/n) → f(p) for bounded continuous f (Bernstein, pointwise); N/n → δ_x in law for N ~ Po(nx), so ∑_k e^{−nx} (nx)ᵏ/k! f(k/n) → f(x) (Szász–Mirakyan, pointwise); Γ(n, n/x) → δ_x in law, so ∫ f dΓ(n, n/x) → f(x); N(x, vₙ) → δ_x for vₙ → 0, so ∫ f dN(x, 1/n) → f(x) (Weierstrass); C(x, σₙ) → δ_x for σₙ → 0, so the Poisson integral ∫ f dC(x, y) of the upper half-plane tends to f(x) as y = 1/n → 0
- `ClassicalAnalysis/Probability/AsymptoticLaws.lean` — Student's T = X/√(V/ν) → N(0, 1) in law as ν → ∞; ∫ (x − m)² dμₖ → 0 gives μₖ → δ_m weakly, so Γ(a, a) → δ₁ as a → ∞ and Beta(sa, sb) → δ_{a/(a+b)} as s → ∞; ∑_{i < n} εᵢ/2^{i+1} → U(−1, 1) in law for independent signs εᵢ = ±1, as ∏ cos(t/2^{i+1}) → sin t/t, so Viète's 2/π = ∏_{k ≥ 0} cos(π/2^{k+2}); almost every x ∈ [0, 1) has, in every base b, each digit d < b with frequency 1/b, so binary digits 1 with frequency 1/2, and is normal in every base, each block of k digits occurring with frequency b^{−k} (Borel's normal number theorem, from the strong law of large numbers, x ↦ fract(bx) preserving the length and the first digit being independent of the rest); for irrational α, (1/n) ∑_{j < n} f(jα) → ∫ f for every continuous f on the circle ℝ/ℤ (Weyl's equidistribution theorem, by Weyl's sums and the density of the trigonometric polynomials), so a proportion tending to b − a of the fractional parts fract(jα), j < n, lies in [a, b) (by the portmanteau theorem), so every such interval of positive length contains fract(nα) for infinitely many n (Kronecker's theorem); the leading decimal digit of 2ⁿ is d ∈ {1, …, 9} for a proportion of the n tending to log₁₀(1 + 1/d) (Benford's law for the powers of 2, log₁₀ 2 being irrational), and likewise for the powers of any a ≥ 2 prime to 2 or to 5; for the offspring generating function G(s) = ∑ p_k s^k of a Galton–Watson process, the probabilities Gⁿ(0) of extinction by the n-th generation increase to the smallest fixed point q of G in [0, 1], with q = 1 for mean m ≤ 1 and p_1 < 1, and q < 1 for m > 1; the hypergeometric probabilities C(K, k) C(N − K, n − k)/C(N, n) tend to the binomial C(n, k) p^k (1 − p)^{n−k} as N → ∞ with K/N → p; the probability ∏_{k < ⌊c√n⌋} (1 − k/n) of ⌊c√n⌋ distinct birthdays among n days tends to e^{−c²/2}, and ∏_{k < m} (1 − k/n) is the proportion of the nᵐ assignments with distinct birthdays, below 1/2 for 23 people and 365 days but not for 22; two integers drawn uniformly from {1, …, n} are coprime with probability tending to 6/π² (Cesàro), the coprime pairs numbering ∑_{d ≤ n} μ(d) ⌊n/d⌋², and their gcd is d with probability tending to 6/(π² d²); the coprime pairs number 2 ∑_{k ≤ n} φ(k) − 1, so ∑_{k ≤ n} φ(k) ~ 3n²/π², and φ(k)/k = ∑_{d ∣ k} μ(d)/d has mean tending to 6/π² over k ≤ n; the gcd of two random integers in [1, n] has mean ~ (6/π²) log n (Cesàro), the sum ∑_{a, b ≤ n} gcd(a, b) being ∑_{d ≤ n} φ(d) ⌊n/d⌋² and ∑_{d ≤ n} φ(d)/d² ~ (6/π²) log n; an integer k has 2^{ω(k)} squarefree divisors, with mean ~ (6/π²) log n over k ≤ n; ∑_{k ≤ n} τ(k)/k ~ log² n/2, through ∑_{d ≤ n} log d/d = log² n/2 + O(1); ∑_{k ≤ n} σ(k)/k² ~ (π²/6) log n; ∑_k τ(k)/k² = π⁴/36, the L-series of τ = ζ ⍟ ζ being ζ², and ∑_k φ(k)/kˢ = ζ(s − 1)/ζ(s), ∑_k σ(k)/kˢ = ζ(s) ζ(s − 1) for integers s ≥ 3, and ∑_k μ²(k)/kˢ = ζ(s)/ζ(2s), so ∑_k μ²(k)/k² = 15/π², and ∑_k 2^{ω(k)}/kˢ = ζ(s)²/ζ(2s), so ∑_k 2^{ω(k)}/k² = 5/2; ∑_{d² ∣ n} μ(d) = [n squarefree], so a random integer in [1, n] is squarefree with probability tending to 6/π²; k ≥ 2 random integers in [1, n] are coprime with probability tending to 1/ζ(k) = (∑_d 1/dᵏ)⁻¹; a random integer is r-th-power-free with probability tending to 1/ζ(r), r ≥ 2, as ∑_{dʳ ∣ m} μ(d) = [m r-th-power-free], and k random integers have an r-th-power-free gcd with probability tending to 1/ζ(rk), and a random integer is dʳ times an r-th-power-free integer with probability tending to 1/(ζ(r) dʳ), every integer having exactly one such decomposition; a random integer in [1, n] is prime with probability tending to 0, π(n)/n → 0; ∑_{p ≤ n} log p/p = log n + O(1) over the primes p ≤ n, and by summation by parts ∑_{p ≤ n} 1/p = log log n + O(1), so c/log n ≤ ∏_{p ≤ n} (1 − 1/p) ≤ C/log n; a random k ≤ n has log log n + O(1) distinct prime factors ω(k) on average, ∑_{k ≤ n} ω(k) = ∑_{p ≤ n} ⌊n/p⌋, with variance at most 3 ∑_{p ≤ n} 1/p, so almost all k ≤ n have (1 ± ε) log log n of them, and counted with multiplicity the mean is again log log n + O(1), ∑_{k ≤ n} Ω(k) = Ω(n!), with Ω(k) = (1 ± ε) log log n for almost all k ≤ n as well; the integers coprime to m have density φ(m)/m, so those free of the primes up to y have density ∏_{p ≤ y} (1 − 1/p); ∑_{k ≤ n} τ(k) = ∑_{d ≤ n} ⌊n/d⌋, so a random integer in [1, n] has ~ log n divisors on average (Dirichlet), precisely ∑_{k ≤ n} τ(k) = n log n + (2γ − 1) n + O(√n) by the hyperbola method, and ∑_{k ≤ n} σ(k) ~ π² n²/12 with σ(k)/k of mean π²/6, so ∑_{k ≤ n} (n mod k) ~ (1 − π²/12) n²; the coupon collector's time T concentrates, P(|T − n Hₙ| ≥ ε n Hₙ) → 0 with Var T = n² ∑_{j ≤ n} 1/j² − n Hₙ ≤ 2n², and E T = n log n + γ n + o(n), and after ⌊n log n + cn⌋ draws the number of coupons never drawn tends in law to the Poisson law of mean e^{−c}, so all n are found with probability tending to e^{−e^{−c}} (the coupon collector's Gumbel limit law); the simple random walk returns to 0 at time 2n with probability C(2n, n)/4ⁿ ~ 1/√(πn), and by time 2n on average (2n + 1) C(2n, n)/4ⁿ ~ 2√(n/π) times, the return probabilities u_{2k} = C(2k, k)/4ᵏ satisfying ∑_{k ≤ n} u_{2k} u_{2n−2k} = 1 since ∑_{k ≤ n} C(2k, k) C(2n − 2k, n − k) = 4ⁿ (Chu–Vandermonde at −1/2 + −1/2), and its 2n steps form a Dyck path with probability Cₙ/4ⁿ ~ 1/(√π n^{3/2}), and Po(n){n} = e^{−n} nⁿ/n! ~ 1/√(2πn); P(|(1/n) ∑ xᵢ − m| ≥ ε) ≤ σ²/(n ε²) under ν^{⊗n} for ν with a second moment (Chebyshev); P(X ≥ m + t) ≤ σ²/(σ² + t²) (Cantelli) and (1 − θ)² (E Z)² ≤ E[Z²] P(Z > θ E Z) for Z ≥ 0 (Paley–Zygmund); a random permutation of n has no increasing subsequence of length ⌈c√n⌉, c > e, with probability → 1, being increasing on k given positions with probability 1/k!, while any n > rs distinct values contain an increasing subsequence of length r + 1 or a decreasing one of length s + 1, so a random permutation has an increasing subsequence of length k with probability ≥ 1/2 when (k − 1)² < n; the longest run of heads in n fair tosses is at most c log₂ n, c > 1, and at least c log₂ n, c < 1, with probability → 1
- `ClassicalAnalysis/Probability/ElementaryNumberTheory.lean` — the Liouville function λ = (−1)^Ω has ∑_{d ∣ n} λ(d) = [n square], so ∑_k λ(k)/kˢ = ζ(2s)/ζ(s) and ∑_k λ(k)/k² = π²/15; τ(n²) = ∑_{d ∣ n} 2^{ω(d)}, so ∑_k τ(k²)/kˢ = ζ(s)³/ζ(2s) and ∑_k τ(k²)/k² = 5π²/12; τ(n)² = ∑_{d ∣ n} τ(d²), so ∑_k τ(k)²/kˢ = ζ(s)⁴/ζ(2s) (Ramanujan) and ∑_k τ(k)²/k² = 5π⁴/72; ∑_{k ≤ n} λ(k)⌊n/k⌋ = ⌊√n⌋ and ∑_{k ≤ n} μ(k)⌊n/k⌋ = 1, so |∑_{k ≤ n} μ(k)/k| ≤ 1; ∑_{k ≤ n} φ(k)⌊n/k⌋ = n(n + 1)/2 and ∑_{k ≤ n} Λ(k)⌊n/k⌋ = log n!; Pillai's P(n) = ∑_{k ≤ n} gcd(k, n) = ∑_{d ∣ n} φ(d) n/d, so ∑_n P(n)/nˢ = ζ(s − 1)²/ζ(s), s ≥ 3, and ∑_{m ≤ n} P(m) ~ (3/π²) n² log n, ∑_{m ≤ n} P(m)/m ~ (6/π²) n log n; ∑_{d ∣ n} τ(d)³ = (∑_{d ∣ n} τ(d))² (Liouville); ∑_{u ∈ (ℤ/n)ˣ} gcd(u − 1, n) = φ(n) τ(n) (Menon); n ∣ φ(aⁿ − 1) for a ≥ 2; Sylvester's sequence sₙ₊₁ = sₙ² − sₙ + 1 = 1 + s₀ ⋯ sₙ is pairwise coprime with ∑ 1/sₙ = 1; ∑ Fₙ xⁿ = x/(1 − x − x²) for |x| φ < 1, so ∑ Fₙ/2ⁿ = 2, and ∑_{n ≥ 1} 1/(Fₙ Fₙ₊₂) = 1; φ(n) ∣ n iff n = 1 or n = 2ᵃ 3ᵇ with a ≥ 1; for coprime a, b > 1 exactly (a − 1)(b − 1)/2 naturals are not ax + by, x, y ≥ 0 (Sylvester); det (gcd(i, j))_{i, j ≤ n} = φ(1) ⋯ φ(n) (Smith's determinant); the residues k < n prime to n ≥ 2 add up to n φ(n)/2; Ramanujan's sums c_n(m) = ∑_{j < n, (j, n) = 1} e^{2πi jm/n} = ∑_{d ∣ (m, n)} μ(n/d) d, so the primitive n-th roots of unity add up to μ(n), and c_n(m) is multiplicative in n with c_n(n) = φ(n); the primitive roots modulo a prime p add up to μ(p − 1) mod p (Gauss) and, for p > 3, multiply to 1; the (p − 1)/2 quadratic residues in [1, p − 1] add up to p(p − 1)/4 for p ≡ 1 (mod 4); τ(n) ≤ 2√n, σ(n) ≤ n(1 + log n) and φ(n) ≥ √(n/2); n/φ(n) = ∑_{d ∣ n} μ²(d)/φ(d), so (1/n) ∑_{k ≤ n} k/φ(k) → ∑_d μ²(d)/(d φ(d)); ∑_{k ≤ n} lcm(k, n) = (n/2)(1 + ∑_{d ∣ n} d φ(d)); ∑_{d ∣ n} μ(d) f(d) = ∏_{p ∣ n} (1 − f(p)) for multiplicative f, so ∑_{d ∣ n} μ(d) τ(d) = (−1)^{ω(n)}, ∑_{d ∣ n} μ(d) λ(d) = 2^{ω(n)} and ∑_{d ∣ n} μ(d) φ(d) = ∏_{p ∣ n} (2 − p); Jordan's totient J_k(n), the number of x ∈ [1, n]ᵏ with gcd(n, x₁, …, x_k) = 1, is ∑_{d ∣ n} μ(d)(n/d)ᵏ, with ∑_{d ∣ n} J_k(d) = nᵏ and ∑_n J_k(n)/nˢ = ζ(s − k)/ζ(s), s ≥ k + 2; C(2p − 1, p − 1) ≡ 1 (mod p²) for odd primes p (Babbage) and ≡ 1 (mod p³) for primes p ≥ 5 (Wolstenholme); row n of Pascal's triangle has 2^s odd entries, s the number of binary digits 1 of n, and ∏ᵢ (nᵢ + 1) entries prime to a prime p, nᵢ the base-p digits of n (Fine); ν₂(C(2n, n)) = s₂(n), and the Catalan number Cₙ is odd iff n + 1 is a power of 2; an even n is perfect iff n = 2^{k−1}(2ᵏ − 1) with 2ᵏ − 1 prime (Euclid–Euler); τ(n) is odd iff n is a square, σ(n) iff n is a square or twice a square; an odd perfect number has Euler's form pᵃ m², p ≡ a ≡ 1 (mod 4), p ∤ m; |∑_{k ≤ n} Λ(k)/k − log n| ≤ log 4 + 4 (Mertens), from log n! and Chebyshev's ψ(n) ≤ (log 4 + 4) n; ∑_k σₐ(k)/kˢ = ζ(s) ζ(s − a) for integers s ≥ a + 2, so ∑_k σ₂(k)/k⁴ = π⁶/540
- `ClassicalAnalysis/Probability/ClassicalSeries.lean` — Carleman's inequality ∑_{n < N} (a₀ ⋯ aₙ)^{1/(n+1)} ≤ e ∑_{k < N} a_k for a_k ≥ 0, and Hardy's ∑_{n < N} (Aₙ/(n + 1))² ≤ 4 ∑_{n < N} aₙ², Aₙ = a₀ + ⋯ + aₙ; Schur's xᵗ(x − y)(x − z) + yᵗ(y − x)(y − z) + zᵗ(z − x)(z − y) ≥ 0 for x, y, z ≥ 0; a triangular matrix with columns → 0, row sums → 1 and bounded absolute row sums preserves limits (Silverman–Toeplitz); aₙ/bₙ → L when bₙ increases strictly to ∞ and Δa/Δb → L (Stolz–Cesàro), so (1/bₙ) ∑_{k < n} x_k → 0 when ∑ x_k/b_k converges (Kronecker's lemma); if n aₙ → 0 and ∑ aₙ xⁿ → s as x → 1⁻ then ∑ aₙ = s (Tauber's theorem), while a Cesàro summable series is Abel summable to the same sum (Frobenius); the Cauchy product of an absolutely convergent ∑ aₙ and a convergent ∑ bₙ = B converges to (∑ aₙ) B (Mertens); a positive series converges if n(aₙ/aₙ₊₁ − 1) ≥ r > 1 eventually (Raabe's test), and if cₙ aₙ/aₙ₊₁ − cₙ₊₁ ≥ δ > 0 eventually for some positive cₙ (Kummer's test); ∑ 1/(n (log n)^p) converges iff p > 1 (the Bertrand series); ∑ bₙ aₙ converges if ∑ aₙ does and bₙ is monotone and bounded (Abel's test), and |∑_{k ≤ n} a_k b_k| ≤ M b₀ for b₀ ≥ b₁ ≥ ⋯ ≥ 0 and partial sums of a bounded by M (Abel's inequality); ∑ 1/(2n + 1)ᵏ = (1 − 2^{−k}) ζ(k) and ∑ (−1)^{n+1}/nᵏ = (1 − 2^{1−k}) ζ(k), so π²/8 and π²/12 at k = 2 and π⁴/96 and 7π⁴/720 at k = 4; e is irrational (Fourier)
- `ClassicalAnalysis/Gaussian/GroundStateTransform.lean` — the ground state transformation (U F)(y) = π^{−1/4} F(√2 y) e^{−y²/2}, a unitary map of L²(γ) onto L²(ℝ), bundled as a linear isometry equivalence, taking He_k/√k! to h_k/‖h_k‖, with e^{−tH} U = e^{−t} U P_{2t} and H U = U (2L + 1)
- `ClassicalAnalysis/Gaussian/HermiteChristoffelDarboux.lean` — the Christoffel–Darboux formula (x − y) ∑_{k ≤ n} He_k(x) He_k(y)/k! = (He_{n+1}(x) He_n(y) − He_n(x) He_{n+1}(y))/n! and Turán's inequality He_{n+1}² − He_n He_{n+2} = n! ∑_{k ≤ n} He_k²/k! ≥ n!, and He_n has n distinct real zeros, interlacing with those of He_{n+1}, symmetric about 0, inside (−2√n, 2√n), with ∑ z² = n(n − 1) and Stieltjes' relation ∑_{w ≠ z} 1/(z − w) = z/2; Laguerre's inequality He_n′² − He_n He_n″ > 0; the discriminant ∏_{i<j} (z_i − z_j)² = ∏_{k ≤ n} k^k; the largest zero increases with n
- `ClassicalAnalysis/Gaussian/HermiteIdentities.lean` — identities for the Hermite polynomials: the explicit formula He_n(x) = ∑ (−1)^j C(n, 2j) (2j − 1)‼ x^{n−2j}; the Appell formula He_n(x + y) = ∑ C(n, k) He_{n−k}(x) y^k and ∫ He_n(x + y) dγ(y) = x^n; the triple product integral ∫ He_l He_m He_n dγ = l! m! n!/((s − l)! (s − m)! (s − n)!) for l + m + n = 2s, and the linearization He_m He_n = ∑ C(m, k) C(n, k) k! He_{m+n−2k}; min {∫ p² dγ : deg p < n, p(x) = 1} = (∑_{k<n} He_k(x)²/k!)⁻¹; He_n the unique monic minimizer of ∫ p² dγ in degree n, with minimum n!; ∫ p′² dγ ≤ n ∫ p² dγ in degree ≤ n; the rotation formula He_n(ax + by) = ∑ C(n, k) a^k b^{n−k} He_k(x) He_{n−k}(y), a² + b² = 1, and E[He_m(X) He_n(Y)] = δ_{mn} n! ρ^n for Gaussians of correlation ρ
- `ClassicalAnalysis/Gaussian/GaussHermiteQuadrature.lean` — Gauss–Hermite quadrature: ∫ f dγ = ∑_z w_z f(z) over the n zeros of He_n for every polynomial f of degree < 2n, with positive weights w_z = ∫ ℓ_z² dγ = (n − 1)!/(n He_{n−1}(z)²) summing to 1
- `ClassicalAnalysis/Gaussian/GaussianPoincare.lean` — the Hermite polynomials He_k/√k! a Hilbert basis of L²(γ), Parseval ∫ F² dγ = ∑ (∫ He_k F dγ)²/k!, integration by parts ∫ He_k f′ dγ = ∫ He_{k+1} f dγ, and the Gaussian Poincaré inequality Var_γ(f) ≤ ∫ f′² dγ, an equality exactly for the affine f; Stroock's formula ∫ He_n f dγ = ∫ f⁽ⁿ⁾ dγ and the Houdré–Kagan inequalities (−1)^m (Var_γ(f) − ∑_{k=1}^m (−1)^{k+1}/k! ∫ (f⁽ᵏ⁾)² dγ) ≥ 0, e.g. Var_γ(f) ≥ ∫ f′² dγ − ½ ∫ f″² dγ; Chebyshev's association inequality ∫ f dμ ∫ g dμ ≤ ∫ f g dμ for monotone f, g; Cacoullos's lower bound Var_γ(f) ≥ (∫ f′ dγ)²; the Efron–Stein inequality Var_{μ⊗ν}(f) ≤ ∫ Var_μ(f(·, y)) dν + ∫ Var_ν(f(x, ·)) dμ for bounded f, so Var_{γ⊗γ}(f) ≤ ∫ (∂₁f)² + (∂₂f)² d(γ ⊗ γ)
- `ClassicalAnalysis/Gaussian/HermiteGaussian.lean` — Hermite's differential equation He_n″ − x He_n′ + n He_n = 0 and the orthogonality ∫ He_j He_k e^{−x²/2} dx = √(2π) k! δ_{jk}, so ∫ He_j He_k dγ = k! δ_{jk} for the standard Gaussian measure, and their completeness in L²(γ)
- `ClassicalAnalysis/Gaussian/HermiteGeneratingFunction.lean` — the generating function of the Hermite polynomials, ∑ He_m(x) s^m/m! = e^{xs − s²/2} for complex x, s, and of the Hermite functions, ∑ h_k(y) w^k/k! = e^{2yw − w² − y²/2}
- `ClassicalAnalysis/Gaussian/OscillatorBargmann.lean` — Mehler's formula in the Bargmann picture: U[e^{−tH} F](z) = e^{−t} e^{−(1 − e^{−4t}) z²/4} U[F](e^{−2t} z) for real F ∈ L²(ℝ), through the Hermite expansion of U[F]
- `ClassicalAnalysis/Gaussian/OscillatorSchwartz.lean` — e^{−tH} and (H − λ)⁻¹, λ < 1, map 𝓢(ℝ) into 𝓢(ℝ), multiplying the Hermite coefficients by e^{−(2k+1)t} and 1/(2k + 1 − λ); the Schwartz classes are the F ∈ L² with ∑ (k + 1)^m ⟨φ_k, F⟩² < ∞ for every m, the smooth vectors of H
- `ClassicalAnalysis/Gaussian/HermiteSchwartzCharacterization.lean` — the Hermite characterization of the Schwartz space: f ↦ (∫ φ_k f)_k is a bijection of 𝓢(ℝ) onto the rapidly decreasing sequences, inverse c ↦ ∑ c_k φ_k, through the ladder relations and |x|^j |D^i φ_k(x)| ≤ (4(k + i + j + 2))^{i+j+1}
- `ClassicalAnalysis/Gaussian/HermiteSchwartzPointwise.lean` — the pointwise Hermite expansion: a continuous g ∈ L²(ℝ) with ∑ |∫ h_k g|/‖h_k‖ √(k + 2) < ∞ equals its Hermite series everywhere, so f(x) = ∑ (∫ h_k f)/(√π 2^k k!) · h_k(x) for every x and f ∈ 𝓢(ℝ), absolutely, through the Sobolev inequality g(x)² ≤ ∫ g² + ∫ g′² and h_k(x)² ≤ (k + 2) √π 2^k k!; the virial theorem ∫ y² h_k² = ∫ h_k′² = (2k + 1)/2 · √π 2^k k!, so 4 ∫ h_k′² ∫ y² h_k² = (2k + 1)² (∫ h_k²)²; and Sonine's theorem: h_k² + h_k′²/(2k + 1 − y²) increases with |y| < √(2k + 1), so the successive maxima of |h_k| there increase away from 0, while h_k′² + (2k + 1 − y²) h_k² decreases on [0, ∞)
- `ClassicalAnalysis/Gaussian/HermiteSchwartz.lean` — Hermite expansions of Schwartz functions: H f = −f″ + y² f on 𝓢(ℝ), ∫ h_k (−d²/dy² + y²)^m f = (2k + 1)^m ∫ h_k f, so the Hermite coefficients decay rapidly, |∫ h_k f|/‖h_k‖ ≤ ‖(−d²/dy² + y²)^m f‖/(2k + 1)^m, and are summable against every polynomial weight
- `ClassicalAnalysis/Gaussian/OscillatorSpectrum.lean` — the real spectrum of the harmonic oscillator is {2k + 1}: for real λ off it, H − λ maps its domain bijectively onto L²(ℝ), with inverse of norm ≤ 1/dist(λ, {2k + 1}); the generator of e^{−tH} is exactly −H
- `ClassicalAnalysis/Gaussian/OscillatorCompact.lean` — the harmonic oscillator has compact resolvent: (H − λ)⁻¹, λ < 1, and e^{−tH}, t > 0, compact, the resolvent Hilbert–Schmidt, e^{−tH} trace class with ∑_k ⟨e^{−tH} ê_k, ê_k⟩ = 1/(2 sinh t), and the spectral gap ‖e^{−tH} x − e^{−t} P₀ x‖ ≤ e^{−3t} ‖x‖
- `ClassicalAnalysis/Gaussian/HarmonicOscillator.lean` — the harmonic oscillator H = −d²/dy² + y² on L²(ℝ) = ⨁̂ ℝ h_k: self-adjoint, H h_k = (2k + 1) h_k, these its only eigenvalues, each simple, the strongly continuous semigroup e^{−tH} with ‖e^{−tH}‖ ≤ e^{−t} and generator −H, smoothing with ‖H e^{−tH}‖ ≤ (e t)⁻¹, the resolvent (H − λ)⁻¹, a two-sided inverse, for λ < 1, the finite Hermite expansions a core, H ≥ 1, and H f = −f″ + y² f for f ∈ W^{2,2} with y² f ∈ L²; −d²/dy² + y² essentially self-adjoint on C_c^∞(ℝ); Heisenberg's uncertainty principle (∫ φ²)² ≤ 4 ∫ φ′² ∫ y² φ²
- `ClassicalAnalysis/Gaussian/GaussianSchwartz.lean` — the Gaussian `e^{−|x|²/2}` as a Schwartz function on a real inner product space, with its decay bounds and directional derivative
- `ClassicalAnalysis/Gaussian/GaussianHarmonicMoments.lean` — harmonic homogeneous functions, and the Gaussian moments of polynomials against them
- `CliffordAnalysis/Polynomial/CliffordGegenbauer.lean` — Clifford–Gegenbauer polynomials, closed form
- `CliffordAnalysis/Polynomial/CliffordHermite.lean` — Clifford–Hermite polynomials, closed form
- `CliffordAnalysis/Polynomial/GegenbauerHermiteLimit.lean` — Hermite as limit of Gegenbauer
- `CliffordAnalysis/Polynomial/GegenbauerHermiteExpansion.lean` — p(x)M as finite sums of C^α_j(M) and H_j(M), unique coefficients; ∂D_{α−1} − D_α∂ = 2α(n − 2Γ) [DSS92, III.1.1.4–III.1.2.3]
- `CliffordAnalysis/Smooth/GaussianDensity.lean` — polynomials dense in Gaussian L²
- `CliffordAnalysis/Smooth/HermiteOrthogonality.lean` — Gaussian pairing, Hermite orthogonality
- `CliffordAnalysis/Smooth/ComplexCliffordCoordinates.lean` — the complex Clifford algebra `ℂ_m = ℂ ⊗ ℝ_{0,m}` in coordinates (`CliffordCoordVec`), with the embedding of `ℝ_{0,m}`, its basis, the inner product, and the ℂ-linear left and right Clifford multiplications with their algebra
- `CliffordAnalysis/Smooth/ComplexCliffordProduct.lean` — the product of `ℂ_m` in coordinates, associative and continuous bilinear, extending that of `ℝ_{0,m}`; the Hermitian conjugation `λ†` with `(λμ)† = μ†λ†`, `(λ, μ) = [λ†μ]₀`, the isometries of multiplication by `b` with `b̄b = 1`, and `|λμ| ≤ 2ᵐ|λ||μ|`
- `CliffordAnalysis/Smooth/PlaneDirac.lean` — the Dirac operator and Laplacian of the geometric algebra `ℝ_{2,0}` on smooth functions, and the transfer `Cl_{0,2} → ℝ_{2,0}` on the basis and with the conjugation
- `CliffordAnalysis/Smooth/QuaternionCornerCoordinates.lean` — the corner `σ : ℍ → Cl_{0,3}` and `ρ : Cl_{0,3} → ℍ` of `Euclidean/QuaternionCorner.lean` in the coordinates of `Cl_{0,3}`, as continuous linear maps
- `CliffordAnalysis/Smooth/ZonalMonogenic.lean` — [BDeSS03, §5, p. 10], after Sommen–Jancewicz: the zonal monogenics `Z_k`, `Z_{k,s}` as Clifford polynomials, the Fischer decomposition `(1/k!)⟨u, x⟩ᵏ = ∑ₛ uˢZ_{k,s}(u, x)xˢ` for `m ≥ 3`, their homogeneity, left monogenicity in `u` and right monogenicity in `x`, and the printed closed form for `u, x ≠ 0`
- `CliffordAnalysis/Smooth/GaussianDifferentialOperators.lean` — [BDeSS03, §5]: constant-coefficient operators `p(∂)` for scalar and Clifford polynomials applied to the Gaussian, and Hobson's formula `S(∂)e^{−|x|²/2} = (−1)ᵏS(x)e^{−|x|²/2}` for harmonic `S` of degree `k`
- `CliffordAnalysis/Smooth/MultivectorDirac.lean` — [BDS05, §§2, 4]: grade projections, inner and outer products with vectors on both sides, the inner and outer Dirac operators `∂⁻`, `∂⁺` from either side, system (I), the even–odd splitting, the main involution and `∂̃`; smooth multivector functions on `Ω` as a form calculus, the linear isomorphism of forms and multivector functions intertwining `d`, `d*`, `D`, `E⌋`, `E⌉` with `∂⁺`, `∂⁻`, `∂`, `−x•`, `−x∧`, the Hodge star `F ↦ F e_M`, the de Witt basis; the witnesses for the multivector claims of p. 22
- `CliffordAnalysis/Smooth/Rodrigues.lean` — Clifford–Hermite Rodrigues formula
- `CliffordAnalysis/Smooth/SolidHarmonicPolynomial.lean` — a solid harmonic is a harmonic homogeneous polynomial, so Hecke's identity applies to it; the subordination formula for `(x₀² + |x|²)^{−β}Q` and the two limits as `x₀ → 0+` behind the boundary values of the generalized Cauchy kernels [BDKD05bb, Proposition 5.3]
- `CliffordAnalysis/Euclidean/PlaneGeometricAlgebra.lean` — [BDKD06c, §2]: the geometric algebra `ℝ_{2,0}` of the plane: `xu = x·u + x∧u`, `x² = |x|²`, the conjugation, the spinors `exp(αe₁₂)`, `ω = e₁exp(αe₁₂)`; the transfer `ψ` from `Cl_{0,2}`; the Dirac operator from both sides, `∂² = Δ`, `(∂f)‾ = −f̄∂` and `∂` in polar form
- `CliffordAnalysis/Euclidean/MetricClifford.lean` — the Clifford algebra of a metric tensor `G̃` modelled in `Cl_{0,n}` through `e_k = ι(L std_k)`, isomorphic to the universal algebra of `−xᵀG̃x`: the covariant and contravariant bases and their three relations, the basis `e_A` and the grade parts [BDKD07b, §2]
- `CliffordAnalysis/Discrete/ForwardBackward.lean` — forward and backward basis vectors `eⱼ^±` with a metric scalar `g` [BDeSSV09, §2]: the square of a vector, `eⱼ = eⱼ⁺ + eⱼ⁻` generating `ℝ_{0,m}`, the curvature vectors `Bⱼ = eⱼ⁺ − eⱼ⁻`, the isotropy `(eⱼ^±)² = 0` forced, the model quadratic form, non-degenerate iff `g ≠ −1/4, 1/(4(m − 1))`, and the Witt basis model for `g = 0`
- `CliffordAnalysis/Discrete/Dirac.lean` — the discrete Dirac operators `∂ = ∑ⱼ eⱼ⁺Δⱼ⁺ + eⱼ⁻Δⱼ⁻` and `∂̌ = ∑ⱼ eⱼ⁺Δⱼ⁻ + eⱼ⁻Δⱼ⁺` [BDeSSV09, §§2–3]: the factorization (2.1) `∂² = (4(m − 1)g − 1)Δ* − 2g∑_{j<k}Δ̃ⱼₖ`, the oriented boundary `ψ_B∂̌`, its support, the interior and exterior of `B ⊂ ℤᵐ`, discrete monogenicity and the polynomial of Example 3.2
- `CliffordAnalysis/Discrete/Cauchy.lean` — on the grid `ℤᵐ` [BDeSSV09, §4]: Leibniz's rule for `∂̌`, Stokes' theorem `∫ f(∂g) = −∫ (f∂̌)g`, Cauchy's theorem `∫ (ψ_B∂̌)f = 0`, the grid tension term (4.3), the Cauchy–Pompeiu formula and Cauchy's integral formula, with an explicit fundamental solution for `m = 1`
- `CliffordAnalysis/Discrete/FundamentalSolution.lean` — the fundamental solution of `∂̌` [BDeSSV09, §4]: the symbol `G(ξ)` of (4.5), `𝓕[f∂̌] = 𝓕[f]G`, `G(ξ)² = 4D_g(ξ)`, `Ê = G/G²` the unique solution of `ÊG = 1` where `G² ≠ 0` (4.6), `E = (2π)^{−m}∫ Ê(ξ)e^{i⟨ξ,x⟩}dξ` with `E∂̌ = δ` for `m ≥ 2` and `4(m − 1)g < 1`, and no finitely supported fundamental solution
- `CliffordAnalysis/Discrete/MetricTensor.lean` — the metric scalars of [BDeSSV09b, §2]: `λ + μ = ½`, `g + M = 0`, the overview's forms of `∂²` with `λ` and with the mixed Laplacians, the mixed Laplacian of a discrete monogenic function zero, the metric tensors `M` of `(eⱼ^±)` and `M̃` of `(eⱼ, Bⱼ)` as Clifford dot products, `det M = (−1)ᵐ(1 + 4g)ᵐ⁻¹(1 − 4(m − 1)g)/4ᵐ`, `det M̃`, and `rank M̃ = m + 1` at `g = −1/4`, `2m − 1` at `g = 1/(4(m − 1))`
- `CliffordAnalysis/Discrete/Polynomial.lean` — discrete monogenic polynomials [BDeSSV09b, §6]: `∂` on `A`-valued polynomials, Corollaries 2–4 and Proposition 1 (`∂ − ∂ₓ` lowers the degree by two, so a discrete monogenic polynomial has a monogenic top part), Proposition 2 (every `Pₖ` monogenic completes uniquely to a discrete monogenic `Pₖ + Rₖ₋₂`), Definition 4, Theorem 4 and Corollary 5 (the discrete Fischer decomposition, unique), and a monogenic quadratic that is not discrete monogenic
- `CliffordAnalysis/Discrete/CurvatureModel.lean` — the model of [BDeSSV09b, §7] in `ℂ ⊗ Cl_{0,2m}`: the Witt vectors through the Fock space, `𝔣ⱼ = ½(eⱼ ± iJ[eⱼ])` with the complex structure, `εₗ = i e_{m+l}`, the curvature vectors `Bⱼ = ∑ₗ bⱼ⁽ˡ⁾εₗ` and `eⱼ^± = ½(eⱼ ± Bⱼ)` a forward and backward basis for every umbrella, hence for every `−1/4 ≤ g ≤ 1/(4(m − 1))`, and the symbol `G(ξ)` in the model, `G² = 0` iff `G = 0`
- `CliffordAnalysis/Spherical/Casimir.lean` — Casimir operators of Spin(n)
- `CliffordAnalysis/Spherical/Spin/SpinGenerator.lean` — the generators of the Spin(n) actions as derivatives along exp(t eᵢ eⱼ/2); the Casimir operators commute with the actions
- `CliffordAnalysis/Spherical/Completeness.lean` — density of spherical harmonics and monogenics
- `CliffordAnalysis/Spherical/Dirichlet.lean` — polynomial Dirichlet problem, maximum principle
- `CliffordAnalysis/Spherical/FunkHecke.lean` — Funk–Hecke formula for polynomials
- `CliffordAnalysis/Spherical/FunkHeckeContinuous.lean` — Funk–Hecke for continuous functions
- `CliffordAnalysis/Spherical/PlaneWaveIntegral.lean` — homogeneous polynomials as sphere integrals of plane waves
- `CliffordAnalysis/Spherical/MonogenicFunkHecke.lean` — the Funk–Hecke formula for spherical monogenics
- `CliffordAnalysis/Spherical/FunkHeckeL2.lean` — the Funk–Hecke operator on L²(σ; Cl_{0,n}): it acts by λ_k(F) on M_k and λ_{k+1}(F) on ωM_k, T_F h = ∑ λ_kP(k)h + λ_{k+1}Q(k)h, and T_F = φ(Γ) [DSS92, III.4.1, (4.3)–(4.4)]
- `CliffordAnalysis/Spherical/FunkHeckeSpace.lean` — the Funk–Hecke theorem in space [BDeSS10b, Theorem 1, Corollary 1]: `∫ g(r)f(⟨ω, η⟩)S_k(ω) dV = A_{m−1}(∫₀^∞ g(r)r^{m−1} dr)(∫_{−1}^{1} f(t)(1 − t²)^{(m−3)/2}P_{k,m}(t) dt)S_k(η)` with the Legendre polynomials `P_{k,m}` of `ℝᵐ`, and its form for Clifford polynomials and profiles `F(r, t)`
- `CliffordAnalysis/Spherical/TubeDivergence.lean` — the divergence theorem on tubes [c, d] × B_ρ, slice by slice: the flux independent of the radius and the caps, the caps negligible [DSS92, II.5.4]
- `CliffordAnalysis/Spherical/SupBound.lean` — pointwise bounds for spherical harmonics and monogenics by their L² norms
- `CliffordAnalysis/Spherical/HermiteCompleteness.lean` — Clifford–Hermite Hilbert sum
- `CliffordAnalysis/Spherical/HermiteNorm.lean` — Clifford–Hermite closed-form norms
- `CliffordAnalysis/Spherical/CliffordHermiteFunctions.lean` — [BDeSS05b, §§2–4]: the Dirac–Weyl system of `ℂ_m`-valued Schwartz functions with its Fourier automorphism; the Clifford–Hermite functions `φ_{s,P}(x) = e^{−|x|²/2}H_{s,m,k}(√2x)P(√2x)`, the creation and annihilation formulas `(∂ ∓ x)φ`, the eigenrelations of `O₁`, `O₂`, `𝓗`, `Γ`, `𝓗^±` and `𝓕φ_{s,P} = (−i)^{s+k}φ_{s,P}`
- `CliffordAnalysis/Spherical/CliffordHermiteL2.lean` — [BDeSS05b, §2, (1)–(3)]: the orthogonality relations (1) with `γ_{s,k}`, the coefficients (3) of a finite sum, and the Hilbert sum `L²(ℝᵐ; ℂ_m) = ⨁̂_{s,k} span{φ_{s,P} : P ∈ M⁺(k)}`, for `m ≥ 1`; the symmetry of `∂`, `x`, `Γ` on Schwartz functions
- `CliffordAnalysis/Spherical/MonogenicOperatorDecomposition.lean` — [BDeSS06b, §1, (1)–(2)]: every real endomorphism of the Clifford polynomials as a locally finite sum of homogeneous operators, the spaces `M_{s,k} = xˢM⁺_ℓ(k)` as the joint eigenspaces of `E` and `Γ`, and the monogenic decomposition `A = ∑ A_{λ,κ}` with `[E, A_{λ,κ}] = λA_{λ,κ}`, `[Γ, A_{λ,κ}] = κA_{λ,κ}`
- `CliffordAnalysis/Spherical/PolynomialCliffordHermiteMonogenic.lean` — [BDeSS06c, §§1–4]: `∂ⱼ`, `xⱼ`, `eⱼ` on the real Clifford polynomials as a Dirac–Weyl system, the Fischer-orthogonality of the `M_{s,k}`, the spaces `H_{s,k} = H_{s,m,k}M⁺_ℓ(k)` with `𝒫 = ⨁ H_{s,k}` as joint eigenspaces of `∂² + E` and `Γ` (Propositions 3.1–3.2), the classes `φ^±_{λ,κ}` (Definition 4.1), Remark 4.1, Propositions 4.1–4.2 and the PCHM-decomposition (Theorem 4.1)
- `CliffordAnalysis/Spherical/PolynomialCliffordHermiteMonogenicDecomposition.lean` — [BDeSS06c, §5]: the PCHM-decompositions of `eⱼ` (for `m = 2` and, through `τⱼ`, `δⱼ` and the inverse of `m − 2 − 2Γ`, `eⱼ = E⁰ⱼ + E¹ⱼ` for `m > 2`), of `∂_{xⱼ}` in three parts, of `x` and `xⱼ` through `x − ∂`, with their actions on the `H_{s,k}`
- `CliffordAnalysis/Spherical/HermiteFilterCliffordExpansion.lean` — [BDeSS03, §5, pp. 10–14]: (4), the generalized Clifford–Hermite polynomials `H_{n,k}` and the right version, and the decomposition of the classical filter functions into generalized Clifford–Hermite polynomials for any right monogenic zonal family, with the corrected constant `1`
- `CliffordAnalysis/Spherical/HermiteFilterGaussianFourier.lean` — [BDeSS03, §5]: the Proposition's proof by the Fourier transform, the Legendre–Gegenbauer relation, and the witnesses for the printed constants of the Proposition and its last display
- `CliffordAnalysis/Spherical/HermiteFilterZonalExpansion.lean` — [BDeSS03, §5]: the expansions of `Spherical/HermiteFilterCliffordExpansion.lean` with the explicit `Z_{k,s}`, and the final formula for `D^{√2σ}` with the corrected constant `1/((2π)^{m/2}σ^{m+i₁})`
- `CliffordAnalysis/Spherical/CliffordHermiteTransform.lean` — [BDeSS03, §6]: the Clifford–Hermite transform from the radial Clifford–Hermite polynomials, (5), the orthogonality with `γ_n`, the coefficients, the filter functions in closed and derivative form, the coefficients as convolutions
- `CliffordAnalysis/Spherical/CliffordHermiteTransformExpansion.lean` — [BDeSS03, (6), (10)]: the witnesses refuting the expansion of the localized signal and the pattern expansion, the coefficient formula for finite expansions, and (10) wherever (6) holds at the grid points
- `CliffordAnalysis/Spherical/CliffordHermiteTransformRadial.lean` — [BDeSS03, §6]: the radial Clifford–Hermite functions complete in the radial part of `L²(ℝᵐ)`, and (6) in `L²` for signals radial about the window centre
- `CliffordAnalysis/Spherical/CliffordHermiteTransformFourier.lean` — [BDeSS03, §§6–8]: the Fourier transforms (non-unitary convention, `ℂ_m` coordinates) of the Clifford–Hermite filter functions and wavelets
- `CliffordAnalysis/Spherical/GeneralizedCliffordHermiteTransform.lean` — [BDeSS03, §7]: the generalized Clifford–Hermite transform with `H_{n,k}P_k`, `γ_{n,k}`, orthogonality, coefficients and filter functions
- `CliffordAnalysis/Spherical/GeneralizedCliffordHermiteExpansion.lean` — [BDeSS03, §7]: the decomposition of the localized signal with one `P_l` per degree fails for every `m ≥ 3` (a reflection and plane rotations); the coefficient formula for finite expansions
- `CliffordAnalysis/Spherical/CliffordHermiteWavelet.lean` — [BDeSS03, §8]: the Clifford–Hermite wavelets, (7), the admissibility constant `C_n = (2π)ᵐ(n − 1)!/2`, (9), and the connection `L_n^{√2μ}(p) = conj(L_n(μ, p))/(μ^{m/2}γ_n)` with the Clifford–Hermite transform
- `CliffordAnalysis/Spherical/CliffordHermiteReconstruction.lean` — [BDeSS03, (8)]: the reconstruction of a signal from its Clifford–Hermite wavelet transform, in weak form, by Plancherel and Fubini
- `CliffordAnalysis/Spherical/QuaternionHermite.lean` — [BDeSSqh, §§3–5]: the map `Cl_{0,3} → ℍ` of `Euclidean/QuaternionCorner.lean` intertwining the conjugation, integrals and the Dirac operators; the quaternionic Dirac operator on `ℝ³`, the `ℍ`-Hermite polynomials by transport and Rodrigues' formula, complex quaternions in `ℂ⁴` coordinates with the paper's conjugation and Fourier transform, and the `ℍ`-Hermite filters, wavelets and transforms
- `CliffordAnalysis/Spherical/QuaternionHermiteTransform.lean` — [BDeSSqh, §§3–4, 6]: the quaternion algebra of `ℝ³`, `∂² = −Δ`, the Riesz system, the explicit `H₀, …, H₄`, degree, parity and recurrence, the orthogonality (4) and (5), the `ℍ`-Hermite transform, (6) and (10) refuted with the coefficient formula for finite expansions, the filter functions and their Fourier transforms, §4.3, and (9) corrected with the connection to the wavelet transform
- `CliffordAnalysis/Spherical/QuaternionHermiteWavelet.lean` — [BDeSSqh, §§5.2–5.3]: the `ℍ`-Hermite wavelets, their moments, integrability and Fourier transforms, (7), and the convolution form of the transform
- `CliffordAnalysis/Spherical/QuaternionHermiteParseval.lean` — [BDeSSqh, §5.3]: the admissibility relation, `C_n = (2π)³(n − 1)!/2`, `O(3)`-invariance, the Parseval formula `[F_n, G_n] = ⟨F, G⟩` for `ℍ`-valued Schwartz signals, the isometry, its non-surjectivity and the reconstruction (8) in weak form
- `CliffordAnalysis/Spherical/HilbertSum.lean` — Parseval; monogenic Hilbert sum in L²
- `CliffordAnalysis/Spherical/SurfaceFischer.lean` — surface spherical harmonics as inner plus outer surface spherical monogenics
- `CliffordAnalysis/Spherical/HilbertSumActions.lean` — unitary group actions, Clifford pairing, projection formulas
- `CliffordAnalysis/Spherical/Irreducibility.lean` — H_k irreducible under O(n)
- `CliffordAnalysis/Spherical/MonogenicIrreducibility.lean` — H_k irreducible under SO(n); M_k generated by the monogenic part of any nonzero harmonic; no plain irreducibility for n ≡ 3 mod 4
- `CliffordAnalysis/Spherical/HarmonicPolynomialIrreducibility.lean` — the real harmonic polynomials H_k irreducible under p ↦ p(Ax), A ∈ O(n), in every dimension [BDS10, (4)]
- `CliffordAnalysis/Spherical/HarmonicPolynomialInequivalence.lean` — for k ≠ l an O(n)-equivariant linear map H_k → H_l of real harmonic polynomials is zero: equivariant maps commute with L_{ij} = xᵢ∂ⱼ − xⱼ∂ᵢ, hence with Δ_S [BDS10, (4)]
- `CliffordAnalysis/Spherical/MonogenicInvariantSubmodule.lean` — invariant right submodules of M_k: no irreducibility for n ≡ 0 mod 4; Schur for H_k; M₀ classified for odd n
- `CliffordAnalysis/Spherical/MonogenicCommutant.lean` — the commutant of Spin(n) on M_k, n ≥ 3: every equivariant map H_k → M_k is h ↦ Ψh(a + be_N), every map of M_k commuting with L(s) and right multiplication is left multiplication by a + be_N, through the zonal harmonic and the plane coefficients [BDS10, §4]
- `CliffordAnalysis/Spherical/MonogenicInvariantClassification.lean` — the invariant right submodules of M_k, n ≥ 3: 0, M_k and, for e_N² = 1, the pieces p± M_k; M_k irreducible for n ≡ 1, 2 mod 4, through the commutant and the projection orthogonal for the sphere pairing [BDS10, §4]
- `CliffordAnalysis/Spherical/MonogenicEquivariant.lean` — Spin-equivariant maps H_k → M_k: the equivariant projection P_k, h ↦ Ψh(a + be_N), and the scalar and e_N coordinates of every equivariant map [DSS92, II.1.3; BDS10, §4]
- `CliffordAnalysis/Spherical/Kelvin.lean` — Kelvin transform, Kelvin's formula, outer spherical harmonics
- `CliffordAnalysis/Spherical/OrthosymplecticCasimir.lean` — the `𝔬𝔰𝔭(1|2)` Casimir on Clifford polynomials [BDeSES08, pp. 2–3]: `C = −Γ(m − 1 − Γ) + m(m − 2)/4`, constant `ℓ(ℓ + m − 1) + m(m − 2)/4` on `xʲM_ℓ`, these values pairwise different
- `CliffordAnalysis/Spherical/InversionProjection.lean` — the inversion `I(f) = x|x|^{−m}f(x/|x|²)` and the monogenic projection [BDeSES08, pp. 3–4]: `I` maps `xʲM_k` to `x^{−j}M̃_k` and squares to `−1`, the dual Fischer diagram, (3), `I[∂ᵢI f] = (m + 2k − 2)xᵢf + x(x∂ᵢf + eᵢf)`, the Lemma `(m + 2k − 2)π_M(xᵢf) = I[∂ᵢI f]` and Theorem 2 `c_kπ_M(f) = |x|^{m+2k−2} x f(∂)(x/|x|ᵐ)` with `c_k = (−1)^{k+1}(m + 2k − 2)⋯(m + 2)m`
- `CliffordAnalysis/Spherical/PositionMonogenicIrreducibility.lean` — the pieces `xʲM_k` of the Fischer decomposition irreducible under Spin(n) as right `Cl_{0,n}`-submodules, `n ≥ 3` [BDeSES08, p. 2]
- `CliffordAnalysis/Spherical/LaplaceBeltrami.lean` — Laplace–Beltrami operator on polynomials
- `CliffordAnalysis/Spherical/LaplaceBeltramiL2.lean` — self-adjoint Laplace–Beltrami on L²(σ)
- `CliffordAnalysis/Spherical/LaplaceBeltramiSphere.lean` — Laplace–Beltrami operator on the sphere
- `CliffordAnalysis/Spherical/MeanValue.lean` — mean value at any centre, over balls
- `CliffordAnalysis/Spherical/Moments.lean` — sphere moments, mean value, Pizzetti
- `CliffordAnalysis/Spherical/MonogenicKernel.lean` — reproducing kernel of spherical monogenics
- `CliffordAnalysis/Spherical/OmegaMultiplication.lean` — unitary operator Ω of multiplication by ω
- `CliffordAnalysis/Spherical/HilbertRiesz.lean` — the Hardy spaces of the sphere and the Hilbert–Riesz transform
- `CliffordAnalysis/Spherical/HilbertRieszCasimir.lean` — the Hilbert–Riesz transform and the square roots of the Casimir operators
- `CliffordAnalysis/Spherical/Antipodal.lean` — the antipodal map and the inversion I on L²(σ; Cl_{0,n})
- `CliffordAnalysis/Spherical/ProjectionKernel.lean` — the integral representation of the projections P(k)
- `CliffordAnalysis/Spherical/ProjectionKernelPlane.lean` — the Gegenbauer form of the projections `P(k)`, `Q(k)` in every dimension `n ≥ 2`: the plane, where `C_k^1 = U_k`, `K_{k+1}(ω, η) = (U_{k+1}(t) + U_k(t) ωη)/(2π)` and `Z_k = (dim H_k/σ) T_k(t)`; `P(0) f = σ⁻¹ ∫ f` and `Q(0)` for every `n ≥ 1` [BDeSE06, §4]
- `CliffordAnalysis/Spherical/CauchyKernel.lean` — the Cauchy kernel of the ball as a series of monogenic kernels; the Cauchy integral formula for monogenic polynomials
- `CliffordAnalysis/Spherical/MonogenicBasisKernel.lean` — the reproducing kernel of M_k from an orthonormal basis, in every dimension: Hermitian, continuous, bounded, reproducing the projection onto M_k; the Gegenbauer kernel for m ≥ 3
- `ClassicalAnalysis/LieBall/CauchyHuaKernel.lean` — the Cauchy–Hua kernel K₊(z, e^{iθ}ω) = ∑ₙ e^{−inθ}Qₙ(z, ω) on the Lie ball, Qₙ the homogeneous extension of rⁿC_n^{m/2}(t), |Qₙ(z, ω)| ≤ C_n^{m/2}(1) L(z)ⁿ, and its closed form 1/(−(ω − e^{−iθ}z)²)^{m/2} at real z [BDSVA, §3]
- `CliffordAnalysis/Spherical/CauchyHua.lean` — C_n^{m/2} as a sum of zonal harmonics; the reproducing property of K₊ for functions holomorphic in the Lie ball with L₂ boundary values on the Lie sphere, m ≥ 2; the conjugated formula printed in [BDSVA, §4, Step 4] fails
- `CliffordAnalysis/Spherical/LieSphereMonogenic.lean` — complexified Clifford polynomials on ℂᵐ; expansions of Frobenius type and Definition 4.1; Theorem 4.1: the complexified series ∑ [α_k(z²)P_k(z) + zβ_k(z²)P̃_k(z)] is holomorphic in the Lie ball with L₂ boundary values on the Lie sphere, its norms at most 2π ∑ (c₁²‖P_k‖² + c₂²‖P̃_k‖²) [BDSVA, §4]
- `CliffordAnalysis/Spherical/FinitePartRadialPseudofunction.lean` — [BDS04, §§3–6]: the spherical means Σ⁰, Σ¹ and their Taylor forms, the angular derivative ∂_ω = r∂ − ωE, ∂T_λ = λU_{λ−1} and ∂U_λ = −(λ + m − 1)T_{λ−1} for every real λ with pseudofunctions at the exceptional points, ∂ ln r = U_{−1}, the fundamental solutions of the powers of ∂ and Δ, and U_{−m} = −Pv ω̄/r^m with its improper-integral and convolution forms
- `CliffordAnalysis/Spherical/SphericalMonogenicCalculus.lean` — the calculus of a vector-valued spherical monogenic P_p [BDS04, §7]: ∂ and the right ∂ on xP, Px and xPx, Δ(xPx) = 2(m − 2)P, xP + Px = −2(p + 1)S, the operator ∂_ω = ωΓ on the sphere and Δ*P = −p(p + m − 2)P
- `CliffordAnalysis/Spherical/WeightedSphereMean.lean` — weighted spherical means ∫ w(ω)φ(rω) dS: smoothness, support, parity, the flux identity, and the weighted finite part with its Dirac rule
- `CliffordAnalysis/Spherical/SphericalMonogenicDistributions.lean` — [BDS04, §§7–11]: Lemmas 7.1–7.2, the means Σ_p with P_p and their Taylor forms, the distributions T_{λ,p}, U_{λ,p}, V_{λ,p}, and the left and right Dirac operator on them for every real λ, with the pole terms at the exceptional points
- `CliffordAnalysis/Spherical/SphericalMonogenicPrincipalValue.lean` — T_{λ,p}, U_{λ,p}, V_{λ,p} at λ = −m − p as principal values, U + V = −2(p + 1) Pv S_{p+1}/r^m, and the continuation in complex λ [BDS04, Remark 8.6, §9]
- `CliffordAnalysis/Spherical/SphericalMonogenicDistributionW.lean` — [BDS03, §§4–5]: the mean Σ_p^{(2)} of ωP_p(ω)ω with its Taylor form, the vector-valued distributions W_{λ,p}, and ∂U_{λ,p}, V_{λ,p}∂ and the Dirac operator into W for every real λ, with the principal value of W at λ = −m − p
- `CliffordAnalysis/Spherical/SphericalHarmonicPrincipalValue.lean` — [BDS03, §§2, 6]: S = R − xP/(m + 2p) with R monogenic, the outer monogenics as inversions, the harmonic distributions T^{(h)}_{λ,p}, U^{(h)}_{λ,p} and their principal values, the convolution kernels in L²(S^{m−1}) with mean zero, and convolution with the principal values
- `CliffordAnalysis/Spherical/NormalizedRadialFinitePart.lean` — [BDeS04b, §3]: T*_λ, U*_λ are π/Γ times the finite parts T_λ, U_λ of [BDS04] for every real λ but the exceptional ones, the monomial pseudofunctions at the removable points; Example 1 in its principal-value form
- `CliffordAnalysis/Spherical/DiracDeltaPowerMul.lean` — [BDeS04b, Lemma 3.1, Remark 3.2]: the products of powers of x with ∂ᵏδ, as identities of test functions at the origin
- `CliffordAnalysis/Spherical/NormalizedRadialDistributions.lean` — [BDeS05, §§3–6]: `T*_λ`, `U*_λ` on real test functions, equal to `tStar`, `uStar` for every real λ, their derivatives and Laplacians, the Hilbert kernel and the Hilbert–Dirac kernels `𝓗∂^p`, `∂^pδ` and `(−Δ)ᵏδ` through them, `(−Δ)^{1/2}`, Horváth's `N_0` and `Λ`
- `CliffordAnalysis/Spherical/MultivectorSphericalMonogenic.lean` — [BDKD05, §§3–9]: `s`-vector valued spherical monogenics `P_p = Σ Pₖbₖ`, the inner and outer Dirac operators (from `Smooth/MultivectorDirac.lean`), Proposition 3.10 and Corollary 3.11, the Laplace–Beltrami operator on `ωP_pω`, the generalized spherical means and the Dirac operator on `W^{(s)}_{λ,p}` at every `λ`, with five printed forms refuted; the [BDS04] and [BDS03] distributions are its case `s = 1`
- `CliffordAnalysis/Spherical/SphericalMonogenicFourier.lean` — [BDKD06, §§3–5]: the normalized `T*_{λ,p}`, `U*_{λ,p}`, `V*_{λ,p}` in coordinates, their Fourier spectra `𝓕[T*_{λ,p}] = i^{−p}T*_{−λ−m−2p,p}` and those of `U*`, `V*` for every `λ`, their agreement with the finite parts of [BDS04] and the residues of the pole theorem, with the printed Proposition 1 refuted
- `CliffordAnalysis/Spherical/HarmonicKernelFourier.lean` — [BDeS04cb, §§1, 5]: Horváth's formula `𝓕[Pv S_k(ω)/r^m] = i^{−k}π^{m/2}Γ(k/2)/Γ((m + k)/2) S_k` for every solid harmonic of degree `k ≥ 1`, through `T*_{−m−k}` at its removable point, and the symbols of `Pv P_p/r^m`, `Pv ωP_p/r^m`, `Pv P_pω/r^m`, `Pv ωP_pω/r^m` and `Pv ωS_{p+1}/r^m` (Proposition 5.2) through their harmonic decompositions
- `CliffordAnalysis/Spherical/HarmonicSphericalMeans.lean` — [BDeS04cb, §4]: the means `Ξ⁰`, `Ξ¹` of spherical harmonics and their Taylor coefficients (Propositions 4.3–4.6), the distributions `Y_{λ,p+1}`, `Z_{λ,p+1}` with Theorem 4.7, Lemma 4.1 (ii)–(iii) in Clifford form, `U*_{−m} = Pv ω/r^m`
- `CliffordAnalysis/Spherical/SphericalMonogenicWFourier.lean` — [BDKD06b, §§3–4]: the normalized `W*_{λ,p}` as an entire family of tempered distributions through `T*` of the harmonic parts, equal to `π^{(λ+m)/2+p}W_{λ,p}/Γ((λ+m)/2+p)` off the poles and to the paper's value at them; the residues of `W_{λ,p}` (cases A and B), multiplication by `x`, `∂W*_{λ,p}` (Propositions 3.6–3.7), `U*_{λ,p}∂` (Lemma 4.1) and `𝓕[W*_{λ,p}] = i^{−p−2}λ^{−1}((m − 2)T*_{−λ−m−2p,p} − (λ + m + 2p)W*_{−λ−m−2p,p})` (Theorem 4.3); Clifford-valued tempered distributions read through every functional
- `CliffordAnalysis/Spherical/SphericalMonogenicStarRelations.lean` — [BDKDE11]: the four families `T*_{λ,p}`, `U*_{λ,p}`, `V*_{λ,p}`, `W*_{λ,p}` side by side — `x` and `∂` from the left and from the right on each, for Clifford-valued `P_p` where `W` does not enter; their relation to `T*_λP_p`, `U*_λP_p`; the limits of `xT`, `Tx`, `Wx`; and the value of `U*_{−m−2p+1,p}∂`, the case [BDKD06b, Remark 4.2] left open
- `CliffordAnalysis/Spherical/SphericalMonogenicConvolution.lean` — [BDKD05bb, §§3, 5]: the convolution of Clifford-valued tempered distributions, genuine through the Fourier transform; `P_p(∂)` from both sides; the Fourier transforms of `T*`, `U*`, `V*`, `W*` as functions; Lemmas 3.2–3.3 and Proposition 3.4, the convolutions of the families; the generalized Hilbert kernels `T_{−m−p,p}`, `H_p` with their symbols, `H ∗ H_p` and the generalized Cauchy kernels of Proposition 5.1
- `CliffordAnalysis/Spherical/GeneralizedHilbertKernels.lean` — [BDKD05bb, §5]: iterated Dirac derivatives of `T*` and `U*`, `H_p` as `∂ᵖT_{−m−p,p}` or `∂ᵖU_{−m−p,p}` with the corrected constants of Remark 5.6, the adjoint of `T_{−m−p,p}` on its symbol, and the witnesses for Remark 5.6, `C_p ∉ L¹_loc` and `(T/2π) ∗ (T/2π) = δ` at `m = 2`, `p = 1`
- `CliffordAnalysis/Spherical/GeneralizedHilbertSobolev.lean` — [BDKD05bb, Proposition 5.4, Corollary 5.5]: Clifford-valued `W₂ˢ` coordinatewise, the boundary Hardy space `H²(ℝ^m)` by (5.32), `H_p ∗ f = H[P_p(∂)f]` lies in it for `f ∈ W₂ⁿ`, and `H_p` maps `W₂ⁿ` boundedly to `W₂^{n−p}`
- `CliffordAnalysis/Spherical/PlaneSphericalMonogenic.lean` — [BDKD06c, §§3, 5]: `ℝ_{2,0}`-valued distributions read through every functional; `x` and `∂` from both sides; the families `T*`, `U*`, `V*`, `W*` of `ℝ_{2,0}` and the finite parts `T`, `U`, `V`, `W`, with (5.1), the symbols of §5.1, the cancellation and (5.3); the families at `P₀ = 1` with `E = x/(2π|x|²)`; Dirac powers of the families and Remark 5.8 in `ℝ_{2,0}`; the exceptional values with their signs in `ℝ_{2,0}`
- `CliffordAnalysis/Spherical/RadonSphericalHarmonic.lean` — Deans' formula [BDKD07, (5.4)]: for a spherical harmonic `S_p` on `S^{m−1}`, `m ≥ 3`, and `g` continuous with `r^{m−1}g(r)` integrable, `R[g(r)S_p(ω)](n, s) = a_{m−1}S_p(n)/C_p^ν(1) ∫_{|s|}^∞ r^{2ν}g(r)C_p^ν(s/r)(1 − s²/r²)^{ν−1/2} dr` for almost every `s`, `ν = (m − 2)/2`, by Funk–Hecke in polar coordinates
- `CliffordAnalysis/Spherical/SpinorFormsCauchySmooth.lean` — Theorem 5.1 for smooth Cl_{0,m}-valued forms on ℝ^m and on an open Ω: ω right and τ left monogenic of complementary degrees, d(ω ∧ τ) = 0; for k = 0 the Cauchy theorem for monogenic functions [DSS92, IV.5]
- `CliffordAnalysis/Spherical/CommutationRelations.lean` — commutation relations of Γ and the Casimir operators with x, D, E and the inversion
- `CliffordAnalysis/Spherical/Orthogonality.lean` — orthogonality of spherical harmonics and monogenics
- `CliffordAnalysis/Spherical/Polyaxial/PolyaxialOrthogonality.lean` — orthogonality of the polyaxial pieces x^σP on the Gaussian and on S^{a−1} × S^{b−1}, M^σ_(k) ∩ M^τ_(k) = {0} [DSS92, II.2.2, Theorem 2.2.1]
- `CliffordAnalysis/Spherical/Polyaxial/PolyaxialLaurentConverse.lean` — the polyaxial Laurent equations are necessary: ∑ G_σ(r²) x^σ P monogenic iff every B_τ = 0 [DSS92, II.2.3.4, II.2.4.1]
- `CliffordAnalysis/Spherical/Polyaxial/PolyaxialCompleteness.lean` — the L₂ decomposition on S^{a−1} × S^{b−1}: polynomials dense, L₂(S) the Hilbert sum of the M_(k), f = ∑ Π_(k) f [DSS92, Theorem 2.2.1]
- `CliffordAnalysis/Spherical/Polyaxial/PolyaxialProjection.lean` — the projections Π_(k) on polynomials: commuting with the block operators, f monogenic iff every Π_(k) f is, and the L₂(S) projection at fixed radii [DSS92, II.2.3]
- `CliffordAnalysis/Spherical/Polyaxial/PolyaxialProjectionProduct.lean` — Π_(k) = Π(k_1)⋯Π(k_N) on polynomials, the one-block projections commuting [DSS92, II.2.2, Remarks 2.2.2 (2)]
- `CliffordAnalysis/Spherical/Polyaxial/BiSphereSupBound.lean` — a pointwise bound for Π_(k) on S^{a−1} × S^{b−1}: |(Π_(k) f)(ω)| ≤ ∑_σ √(dim H_{k₁+σ₁}(a)/σ_a) √(dim H_{k₂+σ₂}(b)/σ_b) ‖f|_S‖, through the polynomials harmonic in each sphere variable [DSS92, II.2.3]
- `CliffordAnalysis/Spherical/Polyaxial/PolyaxialHilbertSum.lean` — the L₂ decomposition on a product of N spheres: L₂(S) = ⨁̂ M_(k), f = ∑ Π_(k) f, for every number of blocks [DSS92, Theorem 2.2.1]
- `CliffordAnalysis/Spherical/Polyaxial/PolyaxialSignProjection.lean` — the sign projections Π^σ_(k) of the block Fischer decomposition: ∑_σ Π^σ_(k) = Π_(k), Γ_{ω_j}-eigenvalues (2.7), the orthogonal projection onto M^σ_(k) at any radii [DSS92, II.2.2–2.3.4]
- `CliffordAnalysis/Spherical/Polyaxial/PolyaxialSignLaurent.lean` — the sign spaces, Π^σ_(k) commuting with Δ, the Laurent equations for polynomials, and the one-block operators ∂_{x_S}, E_S, x_S, Γ_S on smooth functions [DSS92, II.2.1, II.2.3.4]
- `CliffordAnalysis/Spherical/Polyaxial/PolySphereSupBound.lean` — on S^{m₁−1} × ⋯ × S^{m_N−1} at any radii, |(Π_(k) f)(ρω)| ≤ K_(k) ‖f(ρ·)|_S‖_{L₂}, a product of the one-sphere reproducing-kernel bounds [DSS92, II.2.3]
- `CliffordAnalysis/Spherical/Polyaxial/PolySpherePolar.lean` — polyaxial polar coordinates (r, ω) ↦ (r_1ω_1, …, r_Nω_N) preserve measure, with ∏ r_j^{m_j−1} dr_j ⊗ Σ, and their inverse [DSS92, II.2.3.1]
- `CliffordAnalysis/Spherical/Polyaxial/PolySphereRadialProjection.lean` — on S^{m₁−1} × ⋯ × S^{m_N−1} at any radii, Π_(k) of a polynomial restricts to the orthogonal projection onto M_(k) [DSS92, II.2.2–2.3]
- `CliffordAnalysis/Spherical/Polyaxial/SeparatelyMonogenicBasis.lean` — DSS92 Theorem 4.5: M⁺(a+b; s) = ⨁_{k+ℓ≤s} S_{s,k,ℓ}(M⁺_{(k,ℓ)}), orthogonal for different (k, ℓ), and Lemma 4.3 [DSS92, II.4]
- `CliffordAnalysis/Spherical/Polyaxial/BiaxialDecomposition.lean` — DSS92 Theorem 3.3.3: a polynomial homogeneous of degree (k, ℓ) is ∑ x₁^i x₂^j P_{k−i,ℓ−j}, P_{k−i,ℓ−j} ∈ M⁺_{(k−i,ℓ−j)}, canonically [DSS92, II.3.3]
- `CliffordAnalysis/Spherical/Polyaxial/SeparatelyMonogenicLaurent.lean` — DSS92 (3.4): ∑_σ G_σ(r²) x^σ P is separately monogenic iff each block's Laurent equation c_j(G_σ) = 0 holds for every σ; each solution solves (2.9) [DSS92, II.3.4.1]
- `CliffordAnalysis/Spherical/JacobiFactorOrthogonality.lean` — DSS92 Theorem 4.5 for the same (k, ℓ): S_{s,k,ℓ} preserves orthogonality, and the M^{(i,j)}_{k,ℓ} built from products of orthogonal factors are orthogonal on S^{a+b−1} [DSS92, II.4]
- `CliffordAnalysis/Spherical/Polyaxial/SeparatelyMonogenicDimension.lean` — DSS92 Lemmas 4.1–4.2: dim M⁺_(k,ℓ) = dim M⁺(a; k) · dim M⁺(b; ℓ) and dim M⁺(a+b; s) = ∑_{k+ℓ≤s} dim M⁺_(k,ℓ), from Theorem 3.3.3 as an isomorphism ∏ M⁺_(k−i,ℓ−j) ≅ B(k, ℓ) [DSS92, II.4]
- `CliffordAnalysis/Spherical/GeneralizedTaylor.lean` — the generalized Taylor series for polynomials: every f ∈ M⁺(n; s) is uniquely ∑_{k ≤ s} GCK(g_k) with ∂_{x_S} g_k = 0, E_S g_k = k g_k [DSS92, II.5.2]
- `CliffordAnalysis/Spherical/Polyaxial/ToroidalLaurent.lean` — the toroidal Laurent equations (2.14): the reindexing γ_j = (−1)^{σ_j}k_j − σ_j, (2.14) = (2.9) for blocks of size 2, monogenic iff (2.14) [DSS92, II.2.4.3]
- `CliffordAnalysis/Spherical/OuterHarmonic.lean` — homogeneous harmonics off origin are outer harmonics
- `CliffordAnalysis/Spherical/Poisson.lean` — Poisson kernel, Poisson integral, boundary values
- `CliffordAnalysis/Spherical/Polar.lean` — polar integration, surface measure, homogeneous integrals
- `CliffordAnalysis/Spherical/SphereLebesguePoint.lean` — Lebesgue points on the sphere: for F integrable on S^{m−1}, almost every ξ has averages of |F(η) − F(ξ)| over the caps |η − ξ| < δ tending to 0 [BVA89, Theorem 2.7], by Besicovitch's differentiation theorem for σ pushed to ℝᵐ, along closed caps, and the open caps as unions of closed ones
- `CliffordAnalysis/Spherical/RadialIntegrability.lean` — radial integrability on balls; local integrability of |x|^s
- `CliffordAnalysis/Spherical/RadialPowerResidues.lean` — ⟨ρ^α, φ⟩ = mellin M (α + m) with M the spherical mean, its continuation, residues M^{(j)}(0)/j! at α = −m − j, and the odd poles removable [DSS92, III.5.2, (5.6)–(5.7)]
- `CliffordAnalysis/Spherical/SphereIntegralRadialTaylor.lean` — the Taylor coefficients of the spherical mean: M^{(d)}(0) = ∫_S D^dφ(0)(ω, …, ω) dσ, so Res(ρ^α, −m − d)φ = (1/d!) ∫_S D^dφ(0)(ω^d) dσ at every pole [DSS92, III.5.2, (5.7)–(5.8)]
- `CliffordAnalysis/Spherical/SphereIntegralRadialCoordTaylor.lean` — the coordinate means ∫ωⱼφ(rω)dσ odd in r, with odd Taylor coefficients a_m ∂ⱼΔˡφ(0)/C(l + 1) at r = 0 [BDKS05, Proposition 3.3 (ii)]
- `CliffordAnalysis/Spherical/FinitePartRadial.lean` — the distributions T_s = Fp r^s and U_s = ω Fp r^s on ℝ^m through the spherical means [BDKS05, §§3–4; Bra24b, Definition 2]: ⟨T_s, φ⟩ = ⟨Fp r₊^{s+m−1}, ∫_S φ(rω) dσ⟩ and the coordinates of U_s with the weight ω; for s > −m they are the functions |y|^s and (yᵢ/|y|)|y|^s, U_0 = ω the higher-dimensional signum; the finite part Fp x₊^μ is, in every strip, the Mellin-form continuation of ∫₀^∞ x^μ φ [DSS92, III.5.2], so T_s is the continuation of ⟨ρ^s, φ⟩
- `CliffordAnalysis/Spherical/FinitePartRadialDirac.lean` — the Dirac operator on T_s and U_s [BDKS05, Proposition 4.2 at p = 0], in coordinates on test functions: ∂ⱼT_s = s U_{s−1,j}, the scalar part −∑ⱼ ∂ⱼU_{s,j} = −(s + m − 1) T_{s−1} and the bivector part ∂ⱼU_{s,k} = ∂ₖU_{s,j}, for s + m − 1 ∉ {0, −1, −2, …}; the fundamental solutions ∂U_{1−m} = −a_m δ and ⟨T_{2−m}, Δφ⟩ = (2 − m) a_m φ(0); through r∫∂ⱼφ(rω)dσ = r(d/dr)∫ωⱼφ(rω)dσ + (m − 1)∫ωⱼφ(rω)dσ, from the flux derivative; r∑ⱼ∫ωⱼ∂ⱼφ(rω)dσ = r(d/dr)∫φ(rω)dσ [BDKS05, Proposition 3.4 (iii)]; ⟨T_s, Δφ⟩ = s(s + m − 2)⟨T_{s−2}, φ⟩ and the fundamental solutions of ∂^{2l}, ∂^{2l+1} [BDKS05, Example 4.4]
- `CliffordAnalysis/Spherical/FinitePartRadialPrincipalValue.lean` — U_{−m} = Pv ω/r^m: ⟨U_{−m}, φ⟩ⱼ = lim_{ε→0⁺} ∫_{|x|>ε} ωⱼ φ(x)/|x|^m dV(x), the Taylor term vanishing at μ = −1 [BDKS05, Example 4.5]
- `CliffordAnalysis/Spherical/FinitePartResidue.lean` — the residues of Fp x₊^μ, (μ + n)⟨Fp x₊^μ, φ⟩ → φ^{(n−1)}(0)/(n − 1)! from both strips, the residue of Γ(μ + 1) and the normalization ⟨Fp x₊^μ, φ⟩/Γ(μ + 1) → (−1)^{n−1}φ^{(n−1)}(0) [BDKS05, §1]
- `CliffordAnalysis/Spherical/RadialDelta.lean` — the radial actions on δ [BSV17, §3]: with ∂_r², r⁻¹∂_r and ω∂_r defined by the division problems r²S = E(E − 1)T, r²S = ET and xS = −ET [Bra18, Definition 1, Proposition 4], E = ∑ₖ xₖ∂ₖ, the distributions ½(m + 1)Δδ, −½Δδ and ∂δ solve them on δ and add up as Δ = ∂_r² + (m − 1)r⁻¹∂_r requires [BSV17, Propositions 1–2], and (−1)ᵏΔᵏδ/(2ᵏk!) solves the iterated problem for (r⁻¹∂_r)ᵏδ [BSV17, Corollary 2]; through EΔʲδ = −(m + 2j)Δʲδ and r²Δʲ⁺¹δ = 2(j + 1)(m + 2j)Δʲδ
- `CliffordAnalysis/Spherical/RadialPowerResidueLaplacian.lean` — ∫_S ω_aω_b dσ = δ_ab σ/m, so Res(ρ^α, −m − 2) = (σ/(2m)) Δφ(0), (5.8) for j = 1 [DSS92, III.5.2, (5.8)]
- `CliffordAnalysis/Spherical/SphereMomentsFactorial.lean` — the even sphere moments in factorial form, ∫_S ∏ ω_i^{2β_i} = σ Γ(m/2) ∏(2β_i)!/β_i! / (4^{|β|} Γ(m/2 + |β|)), and the recursion (|α| + m) ∫ ω^{α+2e_k} = (α_k + 1) ∫ ω^α [DSS92, III.5.2, (5.8)]
- `CliffordAnalysis/Spherical/GaussianMultilinearMoments.lean` — sphere integrals of symmetric multilinear forms by integration by parts against the Gaussian: S_{n+2}(B) = (n + 1)/(n + m) S_n(tr B), hence ∫_S A(ω, …, ω) dσ = σ (2j)! Γ(m/2)/(4^j j! Γ(m/2 + j)) tr^j A for A of order 2j [DSS92, III.5.2, (5.8)]
- `ClassicalAnalysis/IteratedFDerivSymmetric.lean` — the iterated derivatives of a C^∞ function are symmetric under every permutation of their arguments, by induction from Schwarz's theorem
- `ClassicalAnalysis/SimplePoleCircleAverage.lean` — at a simple pole the constant Laurent term is the circle average: g(z) − r/(z − c) → circleAverage g c ε
- `ClassicalAnalysis/SimplePoleIteratedCircleAverage.lean` — at a simple pole the constant Laurent term is also the iterated circle average, for radii ε ≠ η with ε + η < R
- `CliffordAnalysis/Spherical/RadialPowerResidueLaplacianIterate.lean` — (5.8) for all j: Res(ρ^α, −m − 2j)φ = σ Γ(m/2)/(4^j j! Γ(m/2 + j)) Δ^jφ(0) [DSS92, III.5.2, (5.8)]
- `CliffordAnalysis/Spherical/HessianTraceCoordMul.lean` — Δ^{j+1}(y_kφ) = y_kΔ^{j+1}φ + 2(j + 1)∂_kΔ^jφ, the identity behind (5.12) [DSS92, III.5.2, (5.12)]
- `CliffordAnalysis/Harmonic/Riesz/RieszSymbolResidues.lean` — (5.10): the residues of the Riesz symbol (−iy)^α, Δ^jδ for the scalar part at −m − 2j and (−iy)Δ^jδ for the vector part at −m − 2j + 1, m even, and no residue of the other part [DSS92, III.5.2, (5.10)]
- `CliffordAnalysis/Harmonic/Riesz/RieszSymbolResiduesDirac.lean` — for m even the residues of the vector part of (−iy)^α at the odd poles are Dirac derivatives of δ, A_mΓ(m/2)∂_kΔ^jφ(0)/(2·4^jj!Γ(m/2 + j + 1)) [DSS92, III.5.2, (5.12)]
- `CliffordAnalysis/Harmonic/Riesz/RieszSymbolPoleValues.lean` — (5.13): at every pole of ρ^α, F(α)ρ^α and G(α)ρ^{α−1} the constant Laurent coefficient is the circle average [DSS92, III.5.2, (5.13)]
- `CliffordAnalysis/Harmonic/Riesz/RieszSymbolCompositionPoles.lean` — the composition law (5.5) for m even through the singularities: the iterated circle averages of the parts of (−iy)^γ at the poles equal their values (5.13) [DSS92, III.5.2, (5.5), pp. 353–355]
- `CliffordAnalysis/Harmonic/Riesz/RieszKernelComplex.lean` — the two forms of the Riesz kernel R^{(α)} agree for every complex α ≠ 1 − m at x ≠ 0, with ∂|x|^s = s|x|^{s−1}x/|x| for complex s [DSS92, III.5.3]
- `CliffordAnalysis/Spherical/Spin/Rotation.lean` — O(n) and Spin actions; rotation-invariant measure
- `CliffordAnalysis/Spherical/Spin/SpinKernel.lean` — the kernel of Spin(n) → SO(n) is {±1}
- `CliffordAnalysis/Spherical/Spin/SpinSurjective.lean` — the image of Spin(n) → SO(n) is exactly SO(n), through Cartan–Dieudonné
- `CliffordAnalysis/Spherical/Spin/PinSurjective.lean` — Pin(n) → O(n) is onto with kernel {±1}; odd elements act as antirotations
- `CliffordAnalysis/Spherical/Spin/PureSpinorOrbit.lean` — maximal isotropic subspaces ↔ pure spinors up to scale; pure spinors are Weyl
- `CliffordAnalysis/Spherical/Spin/PinQuotient.lean` — Pin(n)/{±1} ≅ O(n) and Spin(n)/{±1} ≅ SO(n) as groups
- `CliffordAnalysis/Spherical/Spin/CliffordGroup.lean` — the Clifford group is the Lipschitz group; Γ(n) = Pin(n) · ℝ*
- `CliffordAnalysis/Spherical/Spin/CliffordGroupQuotient.lean` — Γ(n)/ℝ₊ ≅ Pin(n), Γ(n)/ℝ* ≅ O(n), Γ⁺(n)/ℝ₊ ≅ Spin(n), Γ⁺(n)/ℝ* ≅ SO(n)
- `CliffordAnalysis/Spherical/KustaanheimoStiefel.lean` — T(q) = q k q̄: |T(q)| = |q|², onto ℝ³, circle fibres; the Hopf fibration
- `CliffordAnalysis/Spherical/Spin/QuaternionSU2.lean` — Sp(1) ≅ SU(2), Spin(3) ≅ SU(2), Spin(4) ≅ SU(2) × SU(2)
- `CliffordAnalysis/Spherical/Spin/QuaternionRotation.lean` — SO(4) = {x ↦ q x r : |q| = |r| = 1}; rotations fixing 1, and the rotations of ℝ³, are x ↦ q x q̄
- `CliffordAnalysis/Spherical/Spin/SpinThree.lean` — Spin(3) ≅ Sp(1); Spin(3) = {w v : w, v ∈ S²}
- `CliffordAnalysis/Spherical/Spin/PinThree.lean` — odd Pin(3) = {u v w}; rotations χ(w v), antirotations χ(u v w)
- `CliffordAnalysis/Spherical/Spin/SpinFour.lean` — Spin(4) = unit sphere of Cl⁺_{0,4} ≅ Sp(1) × Sp(1) ≅ Spin(3) × Spin(3)
- `CliffordAnalysis/Spherical/Spin/SpinFive.lean` — Spin(5) = unit sphere of Cl⁺_{0,5} ≅ Sp(2)
- `CliffordAnalysis/Spherical/InvariantPolynomial.lean` — the O(n)-invariant real polynomials are ℝ[|x|²]
- `CliffordAnalysis/Spherical/UnitaryInvariantPolynomial.lean` — the U(n)-invariant real polynomials on ℝ^{2n} are ℝ[|x|²]: O_J(2n) = {G ∈ O(2n) : GJ = JG} is transitive on spheres [BDS10, §3]
- `CliffordAnalysis/Spherical/Spin/SpinInvariantPolynomial.lean` — the Spin(n)-invariant Clifford polynomials are ∑ xᵖ(a_p + b_p e_N)
- `CliffordAnalysis/Spherical/BallDivergence.lean` — the divergence theorem on balls and annuli
- `CliffordAnalysis/Spherical/SphereIntegral.lean` — sphere pairings; Gaussian-to-sphere bridge
- `CliffordAnalysis/Spherical/SphericalDirac.lean` — spherical Dirac operator on the sphere
- `CliffordAnalysis/Spherical/SphericalDiracL2.lean` — self-adjoint spherical Dirac on L²(σ)
- `CliffordAnalysis/Spherical/SphereAngularSymmetry.lean` — Γ through angular derivatives, Γf = −½ ∑ eᵢeⱼ L_{ij} f; ∫_S L_{ij}H dσ = 0 for smooth H, so Γ is symmetric on smooth functions and the L² class of a smooth trace lies in the domain of the self-adjoint Γ with Γ[g] = [Γg] [DSS92, II.1.12; BDS82, 28.9 (ii′)]
- `CliffordAnalysis/Spherical/SphericalDiracSpectrum.lean` — the eigenspaces of Γ are M_k and ω M_k; p(Γ) self-adjoint with σ_p(p(Γ)) = p(σ_p(Γ)) [DSS92, II.1.3, 1.3.6–1.3.7]
- `CliffordAnalysis/Spherical/SphericalDiracSpectralFamily.lean` — the spectral family (U_λ) of the spherical Dirac operator Γ on L²(σ; Cl_{0,n}) [DSS92, II.1.3]; ⟪Γf, f⟫ = ∫ λ d‖U_λ f‖², the weak form of Γ = ∫ λ dU_λ
- `CliffordAnalysis/Spherical/SphericalDiracFunctionalCalculus.lean` — φ(Γ) for every real φ: self-adjoint, σ_p(φ(Γ)) = φ(σ_p(Γ)), ⟪φ(Γ) f, f⟫ = ∫ φ dμ_f, spectral family 1_{φ ≤ ν}(Γ) [DSS92, II.1.3]
- `CliffordAnalysis/Spherical/Zonal.lean` — zonal harmonics, addition theorem, Gegenbauer
- `CliffordAnalysis/Spherical/ZonalCircle.lean` — invariant harmonics on the circle, Chebyshev
- `CliffordAnalysis/Ball/CliffordGegenbauerCompleteness.lean` — Clifford–Gegenbauer Hilbert sum
- `CliffordAnalysis/Ball/CliffordGegenbauerOperator.lean` — the Clifford–Gegenbauer operators on the weighted ball: ∂ closable, D_α∂ and ∂D_{α−1} essentially self-adjoint with eigenvalues K_α(s), multiplicities [DSS92, III.1.1.5]
- `CliffordAnalysis/Ball/CliffordHermiteOperator.lean` — the Clifford–Hermite operators on the Gaussian L²: ∂ closable, D₊∂ and ∂D₊ essentially self-adjoint with eigenvalues C(s), C(s+1) [DSS92, III.1.2]
- `CliffordAnalysis/Ball/CliffordHermiteOscillator.lean` — the Clifford–Hermite oscillator ∂D₊ + D₊∂ on the Gaussian L²: essentially self-adjoint on polynomials with eigenvalue 2(s + k) + n on H_s(M_k), these exactly the 2d + n, ≥ n, with compact resolvent; on polynomials ∂D₊ + D₊∂ = −2Δ + 2E + n with the ladder relations [N, D₊] = 2D₊, [N, ∂] = −2∂
- `CliffordAnalysis/Ball/CliffordHermiteSemigroup.lean` — dim H_s(M_k) = 2ⁿ C(n + k − 2, k), the pieces with s + k = d of total dimension 2ⁿ C(n + d − 1, d), that of the degree-d Clifford polynomials; the semigroup e^{−tN} of the Clifford–Hermite oscillator, ‖e^{−tN}‖ ≤ e^{−nt}, compact for t > 0, with trace ∑_{s,k} dim H_s(M_k) e^{−t(2(s + k) + n)} = (sinh t)^{−n} and the spectral gap ‖e^{−tN} f − e^{−nt} P₀ f‖ ≤ e^{−(n+2)t} ‖f‖
- `CliffordAnalysis/Ball/CliffordHermiteGenerator.lean` — the Clifford–Hermite semigroup as a C₀-semigroup: e^{−tN} f → f as t → 0⁺, its generator exactly −N, N = ∂D₊ + D₊∂, and e^{−tN} f in the domain of N with ‖N e^{−tN} f‖ ≤ (e t)⁻¹ ‖f‖
- `CliffordAnalysis/Ball/CliffordHermitePoincare.lean` — a Gaussian Poincaré inequality for the Dirac operator: min(2, n) ‖P − ΠP‖² ≤ ‖∂P‖² in L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n}) for every Clifford polynomial P, Π the projection onto the kernel ⨁̂ H₀(M_k) of D₊∂
- `CliffordAnalysis/Ball/CliffordHermiteUncertainty.lean` — a Heisenberg inequality for the Dirac operator on the Gaussian L²: n ‖P‖² + 2 ‖P − P₀P‖² ≤ ‖∂P‖² + ‖(∂ − x)P‖² for every Clifford polynomial P, P₀ the projection onto the constants, with equality n ‖P‖² = ‖∂P‖² + ‖(∂ − x)P‖² exactly for the constants
- `CliffordAnalysis/Ball/CliffordGaussianPoincare.lean` — the Gaussian Poincaré inequality on ℝⁿ for Clifford polynomials: ‖P − P₀P‖² ≤ ∑ᵢ ‖∂ᵢP‖² in L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n}), through ⟨∂ᵢP, Q⟩ = ⟨P, xᵢQ − ∂ᵢQ⟩
- `CliffordAnalysis/Ball/HarmonicOrthonormal.lean` — orthonormal solid harmonics and their gradients on the ball
- `CliffordAnalysis/Ball/HarmonicOrthonormalBasis.lean` — the bases of Remark 7: solid harmonics, vector- and paravector-valued monogenics; D : H_{k+1} ≅ M⁺_k [Del07, Remark 7]; a vector field is monogenic iff divergence- and curl-free [Del07, (1.3)]
- `CliffordAnalysis/Ball/StandardMonogenicBasis.lean` — the standard harmonics Q_{N−m,m} Re/Im (x₁ + i x₂)^m on S², pairwise orthogonal by the rotations about the x₀-axis, 2N + 1 of them; D̄ₓY/√(n+1) a basis of the paravector-valued monogenics of degree n in ℝ³, orthonormal on the ball [Del07, Remark 5]
- `CliffordAnalysis/Ball/CliffordGegenbauerOrthogonality.lean` — Gegenbauer ball pairing, orthogonality, norms
- `CliffordAnalysis/Ball/CliffordGegenbauerRodrigues.lean` — Clifford–Gegenbauer Rodrigues formula
- `CliffordAnalysis/Harmonic/Analyticity.lean` — harmonic and monogenic functions analytic
- `CliffordAnalysis/Harmonic/Complexification.lean` — a harmonic function bounded by M near B̄(b, R) ⊆ ℝ^N, N ≥ 2, is the restriction of a holomorphic function on the polydisc of radius R/(4eN²) about b, bounded by 2M there
- `CliffordAnalysis/CKSmooth/Classical.lean` — square-mean result in the (∂₀+D) model
- `CliffordAnalysis/Harmonic/DerivativeConvergence.lean` — derivatives converge locally uniformly
- `CliffordAnalysis/Harmonic/DirichletBall.lean` — Dirichlet problem on the ball
- `CliffordAnalysis/Harmonic/SubharmonicPoisson.lean` — a C² function with Δu ≥ 0 in B(0, R), continuous on the closed ball, lies below the Poisson integral of its values on the sphere of radius R
- `CliffordAnalysis/Harmonic/HarmonicConvergence.lean` — locally uniform limits harmonic; Weierstrass
- `CliffordAnalysis/Harmonic/HarmonicRegularity.lean` — harmonic functions are C^∞
- `CliffordAnalysis/Harmonic/Harnack.lean` — Harnack inequality, strong maximum principle
- `CliffordAnalysis/Harmonic/HarnackPrinciple.lean` — Harnack's principle
- `CliffordAnalysis/Harmonic/InteriorEstimates.lean` — derivative bounds, polynomial-growth Liouville
- `CliffordAnalysis/Harmonic/Liouville.lean` — gradient estimate, Liouville theorems
- `CliffordAnalysis/Harmonic/LocalL1Convergence.lean` — square-mean convergence forces uniform convergence
- `CliffordAnalysis/Harmonic/MaximumModulus.lean` — maximum modulus for monogenic functions
- `CliffordAnalysis/Harmonic/MeanValueConverse.lean` — mean-value property implies harmonic
- `CliffordAnalysis/Harmonic/MonogenicFrechet.lean` — monogenic functions form a separable Fréchet space
- `CliffordAnalysis/Harmonic/MonogenicModule.lean` — M(Ω) a right Cl_{0,n}-module with continuous action, closed in the harmonic functions; compact ⇔ closed and bounded [BDS82, 16.1–16.3]
- `CliffordAnalysis/Harmonic/MonogenicSchwartz.lean` — the Schwartz property of Harm(Ω; Cl_{0,n}) and M(Ω), and the right monogenic functions as a unitary left module, closed and complete [BDS82, 16.1–16.2]
- `CliffordAnalysis/Harmonic/MonogenicMeanValue.lean` — ball mean value, harmonic and monogenic
- `CliffordAnalysis/Harmonic/CauchyMeanValue.lean` — the mean-value theorem by the source's proof: Cauchy's formula at the centre and Stokes with y − c [BDS82, 9.5, 9.7, 9.8]
- `CliffordAnalysis/Harmonic/MonogenicMontel.lean` — Montel's theorem
- `CliffordAnalysis/Harmonic/MonogenicSingularity.lean` — bounded monogenic singularities are removable
- `CliffordAnalysis/Harmonic/MonogenicSpace.lean` — monogenic functions: closed, complete subspace
- `CliffordAnalysis/Harmonic/WeightedAlmansi.lean` — Almansi's theorem for the weighted Dirac operator |x|^{−α} x D
- `CliffordAnalysis/Harmonic/AngularAdjoint.lean` — the adjoint operator Γ̃: Γ + Γ̃ = n − 1, D = (∂_r + Γ̃/r)ω; Q_k = H_{k+1}/|x|^{n+2k} = D g [BDS82, 8.7, 12.1.7]
- `CliffordAnalysis/Harmonic/Riesz/RieszSymbol.lean` — the symbol (−iy)^α = Fρ^α + Gρ^{α−1}(−iy) of the Riesz potentials, its product law, the Riesz kernel [DSS92, III.5]
- `CliffordAnalysis/Harmonic/Riesz/RieszSymbolPoles.lean` — for m odd the poles of (−iy)^α = F(α)ρ^α + G(α)ρ^{α−1}(−iy) are removable: F, G are entire and vanish at the poles of ρ^α, ρ^{α−1} [DSS92, III.5.2, (5.9)]
- `CliffordAnalysis/Harmonic/StarLikeAlmansi.lean` — Almansi's theorem for D^k on star-like domains, smooth functions; I_s R_s = R_s I_s = I and I_{s+1}D = D I_s at x for f ∈ C¹(Ω), Ω ⊇ [0, x], and D R_s = R_{s+1} D for f ∈ C²(Ω) [MR02, Lemmas 3.1–3.2, (14)]
- `CliffordAnalysis/Harmonic/PolyharmonicAlmansi.lean` — Almansi's theorem for smooth polyharmonic functions on star-like domains: Δᵐ f = 0 iff f = ∑_{i<m} (−|x|²)ⁱ uᵢ with uᵢ harmonic, uniquely [MR02, (7)]; Δ f = 0 iff f = g + x h with g, h monogenic [MR02, (6)]
- `CliffordAnalysis/Spherical/HermiteTransformBenchmarkClifford.lean` — [BDeSS03, §9]: the benchmark coefficients with the Clifford vector variable, `D_1^σ(x) = 4/(σ³γ_1)(−x/σ)e^{−|x|²/σ²}`
- `CliffordAnalysis/Harmonic/QuaternionHermiteBenchmark.lean` — [BDeSSqh, §7]: the four benchmark signals in `ℍ`, their coefficients as images of the classical and Clifford ones, and the finite rod's extrema (the witness of p. 17)
- `CliffordAnalysis/Harmonic/PolymonogenicRegularity.lean` — regularity of (l)-monogenic functions on open sets of ℝⁿ: a C¹ solution of Dh = g with g smooth is smooth (n ≥ 1; for n ≥ 2 by a cutoff and the solvability of D, on ℝ¹ since h′ = −e₁g), so a Cˡ function with Dˡf = 0 is smooth, and its components are polyharmonic, Δ^{[(l+1)/2]} f_A = 0, for every n [BCRS89, §2]; Δᵏ commutes with D and with linear maps of the coefficients; a smooth f with Dᵐf = 0 is real-analytic, n ≥ 2, by Almansi's decomposition about each point [MR02, Theorem 2.1]
- `CliffordAnalysis/Harmonic/PolyharmonicConvergence.lean` — a smooth radial kernel with vanishing moments reproduces polyharmonic functions; so a locally uniform limit of polyharmonic functions is smooth with converging derivatives, and Weierstrass's theorem for Dᵏ [Bra76b, Theorem 1.7]
- `CliffordAnalysis/Harmonic/PolymonogenicSingularity.lean` — the removable singularity theorem for Dᵏ [Bra76b, Theorem 6.1]: smooth with Dᵏf = 0 off 0 and Dʲf bounded near 0, j < k, extends across 0; D u = G is solvable near a point
- `CliffordAnalysis/Harmonic/AlmansiFormulas.lean` — the formulas for the Almansi components on star-like domains: g_j = Q_j D^j (I − x^{j+1} Q_{j+1} D^{j+1}) ⋯ (I − x^{k−1} Q_{k−1} D^{k−1}) f, with Q_k = c_k⁻¹ I_{n/2} ⋯ I_{n/2+[(k−1)/2]} inverting D^k x^k on monogenic functions [MR02, (4) and Lemma 3.3], so Q_k maps the monogenic functions onto themselves [MR02, (15)]
- `CliffordAnalysis/Harmonic/GeneralizedCKPowerSeries.lean` — the generalized CK extension of P(x)A₀(y) for a power series A₀ on an axis of any dimension: ∑_α GCK(P y^α a_α) is monogenic on C‖z‖ < R [DSS92, II.5.1, Theorem 5.1.1]
- `CliffordAnalysis/Harmonic/GeneralizedCKTaylorCoefficient.lean` — the Taylor coefficient of the generalized CK extension of a power series: ρ^{−k} f(ρ x_S, y) → P(x)A₀(y) as ρ → 0+ [DSS92, II.5.1, Theorem 5.1.1]
- `CliffordAnalysis/Harmonic/HarmonicMonogenicSplit.lean` — a harmonic function as g + x h with g, h monogenic, uniquely, g = (I + ½ x I_{n/2} D) f, h = −½ I_{n/2} D f; the outer part p = |x|^{−n−2(k−1)} x h, monogenic off 0 and homogeneous of degree −n − k + 2 for h ∈ H(k − 1) [MR02, (9)–(11), p. 1546]
- `CliffordAnalysis/Harmonic/MonogenicTaylor.lean` — Taylor terms are spherical monogenics
- `CliffordAnalysis/Harmonic/CauchyBox.lean` — the Cauchy–Pompeiu and Cauchy integral formulas on a box
- `CliffordAnalysis/Harmonic/CauchyBall.lean` — Cauchy's theorem, the Cauchy–Pompeiu and Cauchy integral formulas on a ball, an annulus, outside a ball and on a ball with holes, the derivatives on a ball, the residue theorem, Morera's theorem with spheres, and the Cauchy integral of continuous data off a sphere
- `CliffordAnalysis/Harmonic/MonogenicLimitC1.lean` — Weierstrass for C¹ monogenic functions: fluxes pass to uniform limits, so a locally uniform limit of C¹ functions with D F = 0 is monogenic, by Morera [BDS82, 9.12–9.13]
- `CliffordAnalysis/Harmonic/SphericalTransformIntegral.lean` — the spherical transform as printed, (I*(f + 2Ef/(m−1)))‾, its kernel s(y, u), integral form and expansions [BDS82, 13.2–13.4]
- `CliffordAnalysis/Harmonic/SphericalKernelPotential.lean` — the harmonic potential h(y, u) = ||u|y − u/|u||^{2−n} behind the spherical kernel, s(y, u) through D_r and D_y of h, and the normal convergence of (13.2), (13.4) [BDS82, 13.2]
- `CliffordAnalysis/Harmonic/BallGegenbauerAdjoint.lean` — D_α adjoint to ∂ on C¹ functions, ⟨D_α f, g⟩_α = ⟨f, ∂g⟩_{α+1}, by Stokes' theorem on the ball [DSS92, III.1.1.3]
- `CliffordAnalysis/Harmonic/CauchyTransform.lean` — `f = E ⋆ D f`, Cauchy transforms of densities, approximation by Cauchy kernels, and the Teodorescu transform on the whole space and over a domain
- `CliffordAnalysis/AnalyticFunctional/AnalyticFunctionals.lean` — analytic functionals T_u f = ∫ u D(φf) through indicatrices of Fantappiè [BDS82, 22.4–22.11]
- `CliffordAnalysis/AnalyticFunctional/AnalyticFunctionalsBidual.lean` — the bidual at the pairing level: f ↦ (u ↦ T_u f) right linear, injective, bounded and continuous in u [BDS82, 23.1–23.2]
- `CliffordAnalysis/AnalyticFunctional/AnalyticFunctionalsCauchy.lean` — analytic functionals: |T_u f| ≤ C sup |f| on supp φ ∖ ω_φ, T_{∂ᵢu} f = −T_u(∂ᵢ f), and the Cauchy-type integral T_u f = −∫ u dσ f [BDS82, 22.5, 22.6, 22.8]
- `CliffordAnalysis/AnalyticFunctional/AnalyticFunctionalsDerivatives.lean` — analytic functionals: ⟨T_{∂^β u}, f⟩ = (−1)^{|β|} ⟨T_u, ∂^β f⟩ for every multi-index, and the indicatrix (−1)^{|β|} ∂_x^β E(a − x) of f ↦ ∂^β f(a) [BDS82, 22.6–22.7]
- `CliffordAnalysis/Harmonic/RungeAnnihilator.lean` — g ⋆ E = 0 near K ⇔ g annihilates the functions monogenic off K vanishing at infinity [BDS82, 18.19]
- `CliffordAnalysis/Harmonic/RegularAtInfinity.lean` — maximum modulus outside a ball; M̃(Ω) closed; M̃(ℝ^{n+1}) = {0} [BDS82, 17.8–17.9]
- `CliffordAnalysis/Harmonic/AsymptoticExtension.lean` — regularity at infinity through asymptotic extensions, g = E ⋆ Dg, equivalent to f → 0; E and E ⋆ Ψ regular at infinity; f(x) = −∫ E(t − x) dσ_t f(t) outside a ball [BDS82, 17.2–17.17]
- `CliffordAnalysis/Harmonic/SphereUniqueness.lean` — monogenic and zero on a sphere ⇒ zero; equal traces on S ⇒ equal [BDS82, 28.4–28.5]
- `CliffordAnalysis/Harmonic/SphereGluing.lean` — local monogenic extensions across the unit sphere glue to a function monogenic on an annulus [BDS82, 28.4]
- `CliffordAnalysis/Harmonic/Polyaxial/SeparatelyMonogenicCauchy.lean` — DSS92 Theorem 3.2.2: Cauchy's integral formula on a product of two balls for separately monogenic functions [DSS92, II.3.2]
- `CliffordAnalysis/Harmonic/Polyaxial/PolySeparatelyMonogenicCauchy.lean` — Cauchy's formula for a separately monogenic function on a product of N balls, as an iterated flux [DSS92, II.3.2, Theorem 3.2.2]
- `CliffordAnalysis/Harmonic/Polyaxial/BlockFueterExpansion.lean` — homogeneous polynomials as diagonals of multilinear maps, polarization, and the Fueter expansion P(x) = (1/k!) ∑_l V_l(x) ∂_l P(0) of a homogeneous monogenic polynomial in one block [DSS92, II.3.3, Theorem 3.3.1 (ii)]
- `CliffordAnalysis/Harmonic/Polyaxial/BlockFueterBasis.lean` — the symmetrized Fueter polynomials V_l are monogenic and linearly independent, and the coefficients of P = (1/k!) ∑ V_l c_l are the derivatives at 0 [DSS92, II.3.3, Theorem 3.3.1]
- `CliffordAnalysis/Harmonic/Polyaxial/BlockFueterMultisetBasis.lean` — the Fueter polynomials V_α indexed by multisets form a basis of the homogeneous monogenic polynomials of degree k, of dimension C(a+k−1, k) dim W [DSS92, II.3.3, Theorem 3.3.1 (ii)]
- `CliffordAnalysis/Harmonic/Polyaxial/BlockFueterPolynomialIdentification.lean` — realization is a linear isomorphism of the homogeneous monogenic Clifford polynomials of degree k onto the left monogenic homogeneous functions on ℝ^{a+1}, and the basis V_α e_A transported to the polynomials [DSS92, II.3.3.1]
- `CliffordAnalysis/Harmonic/Polyaxial/PolyBlockSplit.lean` — Cl_{0,m} ≅ ⨁_T Cl_{0,m_j} e_T as left Cl_{0,m_j}-modules, and the block slices of a polynomial, in M_k(ℝ^{m_j}) for a polynomial monogenic of degree k in block j [DSS92, II.2.2]
- `CliffordAnalysis/Harmonic/Polyaxial/PolySphereMonogenicKernel.lean` — the product kernel K_(k) = ι_1(K_{k_1})⋯ι_N(K_{k_N}) reproduces M⁺_(k) on ∏ S^{m_j−1} and gives the projection onto M⁰_(k) [DSS92, II.2.2, (2.2)]
- `CliffordAnalysis/Harmonic/Polyaxial/PolySphereSignKernel.lean` — the kernel form (2.2)–(2.3) of the polyaxial projections: ω^σ ∫ K_(k)(ω, η) η̄^σ f(η) dΣ = Π^σ_(k) f(ω) [DSS92, II.2.2]
- `CliffordAnalysis/Harmonic/Polyaxial/PolySphereKernelL2.lean` — the kernel form (2.2)–(2.3) of the polyaxial projections on all of L₂(S; Cl_{0,m}), through separable kernels, and (2.4)–(2.5) at fixed radii for polynomials [DSS92, II.2.2–2.3.2]
- `CliffordAnalysis/Harmonic/Polyaxial/PolySphereFibreL2.lean` — the polyaxial decomposition of L₂(μ × Σ; V) fibre by fibre, with (2.4)–(2.5) a.e. [DSS92, II.2.3.1–2.3.2]
- `CliffordAnalysis/Harmonic/Polyaxial/PolyaxialDomainL2.lean` — the Lemma of II.2.3.1: L₂(Ω; V) = ⨁̂ Π_(k) on a domain given by its block radii, with (2.4)–(2.5) for a.e. radius [DSS92, II.2.3.1–2.3.2]
- `CliffordAnalysis/Harmonic/Polyaxial/PolyaxialDomainCommutation.lean` — the polyaxial projections on L₂(Ω_D; V) commute with ω_j and with radial multipliers, (ii) and (iv) of the lemma of II.2.3.2 [DSS92, II.2.3.2]
- `CliffordAnalysis/Harmonic/Polyaxial/PolySphereRadialDerivative.lean` — the polyaxial projections and their kernel form commute with ∂_{r_j} [DSS92, II.2.3.2, (i)]
- `CliffordAnalysis/Harmonic/Polyaxial/PolyaxialDomainKernel.lean` — the kernel form (2.4)–(2.5) jointly a.e. on Ω_D, and Γ_{ω_j} commuting with Π_(k) on polynomials [DSS92, II.2.3.1–2.3.2]
- `CliffordAnalysis/Harmonic/Polyaxial/PolyaxialDomainRadialDerivative.lean` — ∂_{r_j} commutes with Π_(k) on Ω_D for C¹ data, through the integral representative [DSS92, II.2.3.2, (i)]
- `CliffordAnalysis/Harmonic/Polyaxial/PolySphereAngularSymmetry.lean` — ∫_S DG(ρω)(L_ab(ρω)) dΣ = 0 on a product of spheres for the angular fields L_ab of one block and G C¹ near it [DSS92, II.2.3.2 (iii)]
- `CliffordAnalysis/Harmonic/Polyaxial/PolySphereAngularSelfAdjoint.lean` — Γ_S = −½ ∑ e_a e_b L_ab, and Γ_{ω_j} symmetric on a product of spheres for C¹ functions [DSS92, II.2.3.2 (iii)]
- `CliffordAnalysis/Harmonic/Polyaxial/PolySphereAngularProjection.lean` — Lemma (iii) for C¹ functions: P^σ_(k)(Γ_j g) = λ_j(σ) P^σ_(k) g on each product of spheres, λ_j(σ) = (−1)^{σ_j+1} k_j + σ_j(m_j − 1) [DSS92, II.2.3.2 (iii)]
- `CliffordAnalysis/Harmonic/Polyaxial/PolySphereDiracLaurent.lean` — ∂_{x_j} = ρ_j⁻¹ ω_j (Γ_j + E_j) on products of spheres, so Π_(k)(∂_{x_j} f) in terms of the P^σ f and Π_(k)(E_j f), and the Laurent system in L² for monogenic f [DSS92, II.2.3.3–2.3.4]
- `CliffordAnalysis/Harmonic/Polyaxial/PolySphereRadialLaurent.lean` — ∂_{ρ_j} f|_ρ = ρ_j⁻¹ (E_j f)|_ρ in L²(S; V), and (2.8) as an identity of L² classes on any domain of radii [DSS92, II.2.3.3, (2.8)]
- `CliffordAnalysis/Harmonic/Polyaxial/PolySphereRadialSmooth.lean` — ρ ↦ f|_ρ is C¹ in all radii, in L²(S; V), for C¹ f [DSS92, II.2.3.3]
- `CliffordAnalysis/Harmonic/Polyaxial/SeparatelyMonogenicProducts.lean` — DSS92 Theorem 4.5 with the products: P(x₁)Q(x₂) ∈ M⁺_(k,ℓ), and S_{s,k,ℓ}(P(x₁)Q(x₂)) ⊥ S_{s,k,ℓ}(P′(x₁)Q′(x₂)) on S^{a+b−1} [DSS92, II.4]
- `CliffordAnalysis/Harmonic/Polyaxial/SeparatelyMonogenicProductBasis.lean` — DSS92 Theorem 4.5, the basis: M⁺(a; k) ⊗ M⁺(b; ℓ) ≅ M⁺_(k,ℓ), P ⊗ Q ↦ P(x₁)Q(x₂), so the products of bases form a basis [DSS92, II.4]
- `CliffordAnalysis/Harmonic/JacobiProductBasis.lean` — DSS92 Theorem 4.5 in full: ⨁_{k+ℓ≤s} M⁺(a; k) ⊗ M⁺(b; ℓ) ≅ M⁺(a+b; s), P ⊗ Q ↦ S_{s,k,ℓ}(P(x₁)Q(x₂)); the M^{(i,j)}_{k,ℓ} from any real bases form a basis [DSS92, II.4]
- `CliffordAnalysis/Harmonic/JacobiProductRightBasis.lean` — DSS92 Theorem 4.5 over the Clifford algebra: for bases over Cl_{0,a}, Cl_{0,b}, the second of pure parity, the M^{(i,j)}_{k,ℓ} are a basis of M⁺(a+b; s) over Cl_{0,a+b}, mutually orthogonal for orthogonal factors with (P, P) real [DSS92, II.4]
- `CliffordAnalysis/Harmonic/OrthogonalRightBasis.lean` — for n ≥ 1 every M⁺(n; s) has a basis over Cl_{0,n} of mutually orthogonal elements of pure parity, by Theorem 4.5 on ℝ^{1+n} = ℝ¹ × ℝⁿ [DSS92, II.4]
- `CliffordAnalysis/AnalyticFunctional/AnalyticFunctionalsSphere.lean` — analytic functionals on the sphere: ⟨T_f, φ⟩ = ∫_{|x|=1+η} φ dσ f − ∫_{|x|=1−η} φ dσ f, independent of η and of φ off S^n, ⟨T_f, E(x − ·)⟩ = f(x), f ↦ T_f injective [BDS82, 28.6]
- `CliffordAnalysis/AnalyticFunctional/SphereAnalyticFunctionals.lean` — analytic functionals on germs about S^n: T̂(x) = ⟨T, E(x − ·)⟩ monogenic off S^n and → 0 at infinity [BDS82, 28.5–28.6]
- `CliffordAnalysis/AnalyticFunctional/AnalyticFunctionalsSurjective.lean` — every analytic functional on the indicatrices is T_f for the unique monogenic f(a) = 𝕋(E(a − ·)), and the estimates behind 23.3 [BDS82, 23.2–23.3]
- `CliffordAnalysis/AnalyticFunctional/AnalyticFunctionalsMeasure.lean` — the measure representation of an analytic functional and its indicatrix F = −μ⋆E, right monogenic off K, with ⟨T, f⟩ = ∫ F D(φf) [BDS82, 22.2–22.3]
- `CliffordAnalysis/Harmonic/Morera.lean` — Cauchy's theorem on boxes, Morera's and Painlevé's theorems, C¹ monogenic functions are smooth
- `CliffordAnalysis/Harmonic/RadialMeanValue.lean` — the mean value of a harmonic function against a radial weight, ∫Φ(|y − x|)u(y)dy = (∫Φ(|y − x|)dy)u(x) [BDS82, 25.2]
- `CliffordAnalysis/Harmonic/WeakSlowGrowth.lean` — harmonic u = ∂_{v₁}⋯∂_{v_k}g weakly, g of slow growth: |u(x)| ≤ C(1 + |x|²)^m(1 + d(x, ∁U)⁻¹)^k; Corollary 25.4 on ℝᴺ; the growth part of 25.8 [BDS82, 25.3–25.4, 25.8]
- `CliffordAnalysis/Harmonic/MonogenicSlowGrowth.lean` — M ∩ S′ = P: an entire monogenic function which is weakly a derivative of a function of slow growth is a monogenic polynomial [BDS82, 26.11]
- `CliffordAnalysis/Harmonic/WeaklyMonogenic.lean` — continuous weak solutions of D f = 0 are monogenic [BDS82, 17.4.2]
- `CliffordAnalysis/Harmonic/WeylLemma.lean` — Weyl's lemma for D: a locally integrable weak solution of D f = 0 is a.e. a monogenic function [BDS82, 17.4.2]
- `CliffordAnalysis/Harmonic/CanonicalExtension.lean` — Stokes on a box for ψf; the canonical extension, D f = δ(x_k) ⊗ e_k(f₊ − f₋) weakly [BDS82, 26.4–26.5]
- `CliffordAnalysis/Harmonic/BoundaryValueJump.lean` — D F = δ(x_k) ⊗ e_kφ weakly: F is a.e. monogenic off the hyperplane and f₊ − f₋ = φ; uniqueness of the canonical extension [BDS82, 27.3, 26.4]
- `CliffordAnalysis/Harmonic/Painleve.lean` — Painlevé's theorem off hyperplanes, spheres, Lipschitz graphs and C¹ hypersurfaces
- `CliffordAnalysis/Harmonic/OuterExpansion.lean` — the Laurent expansion outside a ball, harmonic and monogenic
- `CliffordAnalysis/Hardy/Boundary.lean` — the Hardy spaces as the L² boundary values of monogenic functions inside and outside the ball
- `CliffordAnalysis/Hardy/PoissonCauchyKernel.lean` — P(x, y) = E(y − x)y − |x|^{2−m}E(y − x*)y [BVA89, Lemma 3.1]; the Poisson and Cauchy integrals of a density in L⁺ agree in the ball, H_p^{(2)} = H_p^{(4)} [BVA89, Theorem 3.5]
- `CliffordAnalysis/Hardy/PoissonBoundedMeans.lean` — monogenic functions in the ball with bounded Lᵖ means, 1 < p < ∞, are the Poisson integrals of L_p⁺ densities and conversely [BVA89, Theorem 3.4]: the slices f(r ·) are in L⁺ with Poisson integral ω f(r ·), by Cauchy's formula and theorem on the sphere of radius r, and have a weak Lᵖ limit along r → 1⁻, and any weak L¹ limit of the slices represents f; Hölder and Tonelli bound the means of a Poisson integral, p ≥ 1 [BVA89, Lemma 3.3]
- `CliffordAnalysis/Hardy/PoissonBoundedMeansL1.lean` — monogenic functions in the ball with bounded L¹ means are the Poisson integrals of L_1⁺ densities and conversely [BVA89, Theorem 3.4, p = 1]: left multiplication by eᵢ is a (·, ·)₀-isometry with (eᵢa, eⱼa)₀ = 0, so |f|₀^{n/(n+1)} is subharmonic by Stein–Weiss and below its Poisson integrals; a weak limit of its slices gives |f|₀ ≤ ω⁻¹ P[k], k ∈ L¹, and the slices, dominated by ω⁻¹ P[k](r ·), have a weak limit in L¹
- `CliffordAnalysis/Hardy/PoissonConeLimit.lean` — cone limits of the Poisson integral, m ≥ 2 [BVA89, Theorems 2.12, 3.6]: σ(|η − ξ| < t) ≤ c t^{m−1}; P(x, η) ≤ 2(2 + C)^m ρ/(ρ + |η − ξ|)^m in the cone |ξ − x| < C(1 − |x|), ρ = 1 − |x|; at a Lebesgue point ξ of F the Poisson integral tends to F(ξ) in every cone, by dyadic caps; the Cauchy integral of an integrable density is monogenic in the ball, so for F ∈ L⁺ the Poisson integral is monogenic with cone limits a.e.
- `CliffordAnalysis/Hardy/ConjugatePoissonBall.lean` — the conjugate Poisson kernel of the unit ball, Q(x, y) = m ∫₀¹ (1 − |x|²s²)/|sx − y|^{m+2} s^{m−2} ds x ∧ y, bivector-valued, and P + Q monogenic in the ball for |y| = 1, m ≥ 2, Q being the radial conjugate of P(·, y) [BVA93, §4]; in closed form Q = [2/|y − x|ᵐ − ((m − 2)/|x|^{m−1}) F_m(|x|, ⟨ξ, y⟩)] x ∧ y [BVA93, §6]
- `CliffordAnalysis/Hardy/DiracEigenHardy.lean` — the Hardy module H²_λ(B_m(1)) of eigenfunctions of the Dirac operator with radial L₂ boundary values, its norm and boundary products [BVAbv, Definition 2.1]
- `CliffordAnalysis/Hardy/DiracEigenCauchy.lean` — Cauchy's formula for eigenfunctions of the Dirac operator, ∂ₓf = λf on ℝᵐ, m ≥ 2: for g the singular solution of the radial Helmholtz equation, K(y) = (g'(r)/r) y − λ g(r) satisfies K∂ₓ = −λK off 0, and σ f(t) = ∫_{|y−c|=R} K(y − t) dσ_y f(y), the flux through the sphere being that through small spheres around t; hence point evaluation is bounded on H²_λ(B_m(1)), uniformly on compact subsets [BVAbv, Theorem 2.1, Corollary 2.1]
- `CliffordAnalysis/Hardy/DiracEigenHardyModes.lean` — the traces f(r ·) of ∂ₓf = λf in the unit ball, mode by mode: Stokes' formula for the coefficients A_q(ρ) = ∫ [q̄(ω) f(ρω)]₀ against homogeneous polynomials, the two identities of each spherical monogenic P and xP, the energy of the k-th summand of L²(S^{m−1}) = ⨁̂_k (M_k ⊕ ωM_k) a finite sum of A_P² + A_{xP}², growing for k ≥ (2 + |λ|)²; bounded traces converge in L²(S^{m−1}) by dominated convergence over the modes, ‖f_r‖² ≤ e^{4(n + k₀)} ‖G‖² near 1, and H²_λ is the space of C¹ eigenfunctions with bounded sphere norms [BVAbv, §2]
- `CliffordAnalysis/Hardy/DiracEigenHardyModule.lean` — H²_λ(B_m(1)) a right ℝ_m-module with the inner product (f, g) = lim_{r→1} ∫ f̄(rω) g(rω) dS(ω) [BVAbv, Theorem 2.2]; for m ≥ 2 complete, through the Bergman modules of the balls |x| < R < 1, and a Hilbert module with reproducing kernel by the Riesz theorem [BVAbv, Theorem 2.3 (i)]
- `CliffordAnalysis/Hardy/HilbertDiracBoundary.lean` — [BDeS05, §4]: the Cauchy kernel of `ℝ^{m+1}` and the Hilbert kernel, the principal value as the singular part, the Plemelj–Sokhotzki formula, the boundary limits of the Poisson and conjugate Poisson kernels, the `(p)`-Cauchy kernels `E∂^p` with their distributional equation and limits (Proposition 4.1, Corollaries 4.1–4.2, the printed sign of Corollary 4.1 refuted), the Hilbert transform with `H[∂f] = ∂H[f]`, and `(iω)² = 1`
- `CliffordAnalysis/Hardy/HalfSpaceConjugateHarmonic.lean` — [BDKDE05b, §3]: the Poisson and conjugate Poisson kernels of the upper half space as `E(x₀, ·) ∓ E(−x₀, ·)` in the CK model; for a test function `f`, `U = P ∗ f` and `V = Q ∗ f` solve the conjugate system `∂₀V + ∂U = 0`, `∂V + ∂₀U = 0`, `U + V` is twice the Cauchy integral, and `U → f`, `V → H[f]` as `x₀ → 0+`: the Hilbert transform is the boundary value of the conjugate harmonic of the Poisson transform
- `CliffordAnalysis/Hardy/DiracEigenBessel.lean` — the modes [α_k(|x|²) − xβ_k(|x|²)]P_k(x), α_k, β_k normalized Bessel functions, are eigenfunctions ∂ₓf = λf; every C¹ eigenfunction in the unit ball is their normally convergent sum, uniquely, and conversely; the paper's form (λr)^{1−m/2}[J_ν(λr) − ωJ_{ν+1}(λr)]P_k(ω) [BDSVA, §4]
- `CliffordAnalysis/Hardy/HelmholtzBessel.lean` — Δg + λ²g = 0 in the unit ball: the expansion in α_k(|x|²)S_k(x), S_k spherical harmonics; h²_λ, its traces converging in L₂(S^{m−1}); the kernel P_{λ²}(rω′, ω) = ∑ J_ν(λr)/J_ν(λ) Z_k, its reproducing property for J_ν(λ) ≠ 0 and the Poisson kernel at λ = 0 [BDSVA, §5 (ii)]
- `CliffordAnalysis/Hardy/HelmholtzHardyModule.lean` — h²_λ(B_m(1)) a Hilbert module when no J_{k+m/2−1}(λ) vanishes: definite, bounded point evaluation, complete; P_{λ²} tends to the Poisson kernel as λ → 0 [BDSVA, §5 (ii)]
- `CliffordAnalysis/Hardy/DiracEigenSzego.lean` — the reproducing kernel K_λ of H²_λ(B_m(1)) as a Bessel series, m ≥ 2, with K_λ → the Szegő kernel (1 + rωω′)/(A|rω′ − ω|^m) as λ → 0; some f ∈ H²_λ has ∑ ‖P_k‖² = ∞ [BDSVA, §5 (i); BVAbv, Theorem 2.3 (ii)]
- `CliffordAnalysis/Hardy/BesselFrobenius.lean` — ∂ₓ − λ and Δₓ + λ² are of Frobenius type, with entire coefficient families bounded on the unit disc uniformly in k [BDSVA, §§4–5]
- `CliffordAnalysis/Hardy/Cauchy.lean` — the Cauchy integral formula for monogenic functions with L² boundary values
- `CliffordAnalysis/Hardy/Evaluation.lean` — point evaluation is bounded by the L² norm of the boundary value
- `CliffordAnalysis/AnalyticFunctional/RadialMeans.lean` — bounded sphere integrals ∫_{∂B_r} |g|₀² dS, closed under f + gλ; the pairing bounded by them [BDS82, 24.13, 24.16]
- `CliffordAnalysis/AnalyticFunctional/RadialMeansPairing.lean` — the sphere integrals of a monogenic function increase; the Hardy pairing (f, g)_R: limit, Hermitian, right linear, definite [BDS82, 24.13–24.17]
- `CliffordAnalysis/AnalyticFunctional/RadialMeansCompleteness.lean` — ML₂(∂B) complete for ‖·‖_R = 2^{n/2}‖boundary value‖; τ(fλ, fλ)_R ≤ |λ|₀²‖f‖²_R [BDS82, 24.16–24.17]
- `CliffordAnalysis/AnalyticFunctional/RadialMeansHarmonic.lean` — the real Hardy space H^h(∂B): r ↦ ∫_{∂B_r} u² dS monotone, the pairing lim ∫ uv dS symmetric, bilinear, positive definite, the coordinates of ML₂(∂B) in it [BDS82, 24.16–24.17]
- `CliffordAnalysis/AnalyticFunctional/RadialMeansHarmonicCompleteness.lean` — the completeness of the real Hardy space H^h(∂B): Cauchy sequences for (·,·)_R converge, through a Poisson pointwise bound [BDS82, 24.16]
- `CliffordAnalysis/Bergman/Projection.lean` — the Bergman projection is the integral operator with the Bergman kernel
- `CliffordAnalysis/Bergman/Module.lean` — the Bergman space as a right Clifford module, with g(t) = (K_t, g)
- `CliffordAnalysis/Hardy/InnerOuterOrthogonality.lean` — inner and outer monogenic functions are orthogonal on the sphere
- `CliffordAnalysis/Hardy/SphereHilbertTransform.lean` — the Hilbert transform H = Π₊ − Π₋ of the sphere, the Cauchy transforms C^± = ±½ + ½H as the Szegő projections, H₂^± the eigenspaces of H; the Szegő, Garabedian, Poisson and conjugate Poisson kernels, P = S − Lx, S + Lx = Q̄; the interior and exterior Hilbert transforms H^± [BDeS09, §§3–7]
- `CliffordAnalysis/Hardy/SphereHilbertExtension.lean` — the harmonic extensions f^± = ±⟨P, f⟩, H[f]^± = ⟨Q̄, f⟩ through the Cauchy integral; C(·, x) ∈ H₂⁻ and (1/a_m)∫ (x − ζ)/|x − ζ|ᵐ dS = x/|x|ᵐ outside the ball; the Poisson integrals of f and H^±f add up to monogenic functions [BDeS09, §§4–5, Propositions 7.2 (ii), 7.4 (ii)]
- `CliffordAnalysis/Hardy/SphereSmoothBoundary.lean` — the components of a smooth function along the spherical monogenics decay rapidly, so its Cauchy integral extends continuously to the closed ball with boundary class P u; C[f](x) = |x|^{−n} x C[ζf](x/|x|²) outside the ball
- `CliffordAnalysis/Hardy/SpherePlemelj.lean` — the Plemelj–Sokhotzki formulae on the sphere: the principal value H[u](ξ) = (2/a_n) Pv ∫ (1 + ξζ)/|ξ − ζ|ⁿ u(ζ) dS(ζ) exists, C[u] → ±½u + ½H[u] from inside and outside, and H[u] is the Hilbert transform of u, n ≥ 3 [BDeS09, (3.2)–(3.4)]
- `CliffordAnalysis/Hardy/SphereConjugateHarmonic.lean` — [BDKDE05b, §§4–6] on the unit ball: the Poisson transform `P[f]` and the `H`-conjugate Poisson transform `Q[f]` of `f ∈ L²(S^{n−1})` through the Cauchy integral, with `P[Hf] = Q[f]`; `h ∈ H²` iff `C[h]` has boundary value `h`, iff `C[h] = P[h]` (Propositions 4.1–4.2); `C[f] = ½P[f] + ½Q[f]` (Examples 4.5, 4.7); the `K`-transform equals `H`, `NHN = H = H*`, and for real `f` the grades of `P[f]` and `Q[f]`; the exterior `D`-transform (Definition 5.7), bounded and self-adjoint, `D^int + D^ext`, `D^ext = −D^int` for `n = 2`; the outer spherical monogenics' restriction `−ωP_k(ω)`, Example 5.3 term by term, and `Q̃ ≠ Q`
- `CliffordAnalysis/Hardy/SphereDTransformScheme.lean` — [BDeSE06, §§3–5]: for `f ∈ L²(S^{n−1})` the Poisson transform `P[f]` harmonic off the sphere, `P^int[f]` and `P^ext[f] = K(P^int[f])` the harmonic functions inside and outside the ball with `L²` boundary value `f`, unique (outside: vanishing at infinity, `n ≥ 3`; not for `n = 2`), the potential `h = ∑ₖ S_k[f](x)/(n + k − 2)` of [BDeS04] and the harmonic complement `−Γ[h]`, the Poisson transform of `D^int[f]`, its boundary value; `D^int` and `D^ext` bounded and self-adjoint through the double sums, and the planar case, where `D^ext = −D^int` is the circular Hilbert transform up to `e₁e₂`
- `CliffordAnalysis/Hardy/HypersurfaceCauchy.lean` — [BDeS08, §3] on a bounded domain with smooth boundary: the Clifford–Stokes theorem, the Cauchy–Pompeiu formula, the Cauchy integral `C[u]` monogenic off `∂Ω` and vanishing at infinity, the interior and exterior Cauchy formulas, and `C[1] = 1` inside, `0` outside
- `CliffordAnalysis/Hardy/HypersurfacePlemelj.lean` — [BDeS08, §§3–4]: the Hilbert transform `H` as a principal value on `∂Ω`, the principal value of the Cauchy kernel `½`, the Plemelj–Sokhotzki formulas `C[u] → ±½u + ½H[u]` for Lipschitz `u` with unrestricted approach, `H[1] = 1`, and the double-layer potential: harmonic off `∂Ω`, its direct value and jumps, and the scalar and bivector parts of `H`
- `CliffordAnalysis/Hardy/HypersurfaceHilbertL2.lean` — `L²(∂Ω)` with values in `Cl_{0,m}`, the density of the Cauchy kernels, `H` bounded on `L²` through `‖Hu‖² = ‖u‖² − 2⟨u, AHu⟩`, with `H² = 1`, `H* = νHν`, and the principal value on Lipschitz functions
- `CliffordAnalysis/Hardy/HypersurfaceRegularity.lean` — the Cauchy integral of a smooth density smooth up to the boundary from each side, and `H`, `C^±` preserving `C^∞(∂Ω)`
- `CliffordAnalysis/Hardy/HypersurfaceBoundaryValues.lean` — [BDeS08, §5]: the Cauchy integral of an `L²` density, its normal `L²` boundary values `C^±[f] = ±½f + ½H[f]`, Theorem 5.1, the Hardy spaces `H₂^±(∂Ω)` as the boundary values of monogenic functions inside and outside, and the Hardy projections
- `CliffordAnalysis/Hardy/HypersurfaceSzego.lean` — [BDeS08, §§6–9]: the Szegő kernel `S(ζ, x)` reproducing `H₂⁺(∂Ω)`, Hermitean symmetric, `S(x, x)` positive in the order of `Cl_{0,m}` (a positive real for `m ≤ 3`), its relation to the Cauchy kernel and the Kerzman–Stein operator, and the Garabedian kernel `L`
- `CliffordAnalysis/Hardy/HypersurfaceNormalExtension.lean` — [BDeS08, §9]: the extension `N = ∂ρ/|∂ρ|` of the unit normal, `F = C[P f] − N C[P(νf)]` with boundary value `f` inside and `0` outside, `F₁` monogenic and `F₂` a null solution of `∂* = N∂N`
- `CliffordAnalysis/Hardy/HypersurfaceHarmonicHardy.lean` — [BDeS08, Remark 9.4]: the harmonic Hardy space `ℋ₂(Ω⁺)` with the norm of its boundary traces, and `H₂(Ω⁺)` closed in it
- `CliffordAnalysis/Hardy/MetricDirac.lean` — [BDKD07b, §2]: the anisotropic Dirac and Laplace operators `∂_g`, `Δ_g = −∂_g²`, the fundamental solutions `E_g`, `F_g` and the Cauchy–Riemann kernel `C_g` as distributions (`∂_g E_g = δ/√det G̃`, `Δ_g F_g = δ/√det G̃` for `n ≥ 3`, `D_g C_g = ē₀e⁰δ/√det G̃`), and `g`-monogenic functions `g`-harmonic
- `CliffordAnalysis/Hardy/MetricPlemelj.lean` — [BDKD07b, §§3–4]: `C_g = ½(ē₀e⁰P_g + ē⁰Q_g)`, the metrodynamical Cauchy, Poisson and conjugate Poisson transforms, `g`-monogenic and `g`-harmonic off `x⁰ = 0`, their limits at `x⁰ → 0±` with the term `wδ`, `w = ∑ₖ(G⁻¹u)ₖeₖ`, the Plemelj–Sokhotski formulae `𝒞_g[f] → (±½f + ½𝓗_g[f])/√det G̃`, and the Felsberg case
- `CliffordAnalysis/Hardy/MetricHilbertTransform.lean` — [BDKD07b, §4]: the anisotropic Hilbert transform translation invariant and dilation invariant, `H_g` homogeneous of degree `−m`, the anisotropic Fourier transform `ℱ_g[f](x) = ℱ[f](Gx)`, and the Hilbert kernel of a metric determined by `G` and the Schur complement
- `CliffordAnalysis/Hardy/MetricRieszPrincipalValue.lean` — the metric Riesz transforms on test functions as principal values over `G`-ellipsoids, carried over from the Euclidean ones by `G = BᵀB` [BDKD07b, §4]
- `CliffordAnalysis/Hardy/MetricHilbertL2.lean` — [BDKD07b, §4]: `L²(ℝᵐ)` with values in `ℝ_{0,m+1}`, `𝓗_g` on it, (P3)–(P5): bounded, `𝓗_g² = g⁰⁰(det G̃/det G) = 1`, self-adjoint, the symbol (4), the unitary `𝓗̃_g`, and `𝓗_g` equal to the principal value on test functions
- `CliffordAnalysis/Hardy/GeneralizedCauchyBoundary.lean` — [BDKD05bb, Proposition 5.3; BDKD05b, Proposition 3.2]: the generalized Cauchy kernel `C_p = (1/a_{m+1,p})(x₀ − x)P_p(x)/|x₀ + x|^{m+1+2p}` in the CK model and its boundary values `C_p(0±, ·) = ±½P_p(∂)δ + ½H_p`, through every functional on every Schwartz function
- `CliffordAnalysis/Hardy/SpaceCauchyKernel.lean` — [BDKD06c, §§4, 5.2]: in `ℝ_{3,0}`, the Cauchy kernel `c = κ(E)` of `D_x = e₃∂̲` with `D_xc = δ`, the Hilbert kernel `h = κ(𝓗) = (1/2π)U*_{−2,0}e₃` with `F[h] = −iξe₃`, `c(x, 0±) = ±½δ + ½h`, the Plemelj–Sokhotzki formulae and P(1)–P(2); `c_p`, `h_p` with `c_p(x, 0±) = ±½P_p(∂)δ + ½h_p` and `F[h_p]`; the transfer `Ψ : Cl_{0,3} → ℝ_{3,0}` and `D_xc_p = P_p(∂)δ`
- `CliffordAnalysis/Hardy/SpaceHardyHalfSpace.lean` — [BDKD06c, §2.3]: `H²(ℝ³₊; ℝ₃) ≅ H²(ℝ²; ℝ₃)`: every `F ∈ H²(ℝ³₊; ℝ₃)` has an `L²` boundary value `f` with `𝓗f = f` and `∫|f|² = sup_z ∫|F(·, z)|²`, reached non-tangentially almost everywhere; every such `f` is the boundary value of exactly one `F`; the closure in `L₂` of the non-tangential boundary values is `{f ∈ L₂ | 𝓗f = f}`, with `𝓗` as Fourier multiplier or as the convolution `h ∗`
- `CliffordAnalysis/Hardy/HilbertTransformDilation.lean` — [BDKD05b, P(1)–P(2)]: the Hilbert transform is translation invariant, its kernel homogeneous of degree `−m`, the transform dilation invariant for `a > 0`, and `H[f(−·)](x) = −H[f](−x)`, with a test function where this is nonzero
- `CliffordAnalysis/FunctionTheory/LaurentAnnulus.lean` — the Laurent series in an annulus, about an isolated singular point and outside a ball; poles, residues and the sum of the residues
- `CliffordAnalysis/FunctionTheory/PuncturedLaurentGrowth.lean` — |f(x)| ≤ C_ε exp((1+ε)(|x|/R₁ + R₂/|x|)) on ℝ^{n+1} ∖ {0} gives ‖A_k|_S‖ ≤ K(1+η)^k/(k! R₁^k), ‖(xB_k)|_S‖ ≤ K((1+η)R₂)^k/k! [BDS82, 32.11.3]; Stirling
- `CliffordAnalysis/FunctionTheory/LaurentAnnulusBounds.lean` — Laurent coefficients in an annulus: (32.1), and (32.2) iff monogenic near the closed annulus [BDS82, 32.2, 32.7]
- `CliffordAnalysis/FunctionTheory/LaurentSingularPoints.lean` — monogenic, singular and isolated singular points; poles of order p and essential singularities; radius-independent Laurent coefficients [BDS82, 12.3.1–12.3.2, 12.1.4]
- `CliffordAnalysis/FunctionTheory/LeftMeromorphic.lean` — left meromorphic and left entire functions, removable singularities by boundedness, and entire plus singular parts [BDS82, 12.3.3–12.3.5, 12.3.8–12.3.9]
- `CliffordAnalysis/FunctionTheory/PuncturedLaurent.lean` — f monogenic on ℝ^{n+1} ∖ {0} is g₁(x) + x g₂(x/|x|²)/|x|^{n+1}, g₁ = ∑ A_k, g₂ = ∑ B_k entire monogenic [BDS82, 32.10.3]
- `CliffordAnalysis/FunctionTheory/LaurentSplitting.lean` — the Laurent parts in an annulus as functions; a weighted variant of the adjoint of every f monogenic there
- `CliffordAnalysis/AnalyticFunctional/SphereTrace.lean` — traces on the sphere of functions monogenic in an annulus: geometrically decaying series
- `CliffordAnalysis/GeneralizedTaylor/MultiPowerSeriesOfAnalytic.lean` — analytic functions on ℝⁿ (mathlib `AnalyticAt`) have convergent multiple power series: g(x) = ∑_α (x − y)^α A_α, A_α = ∑_{α(l)=α} p_{|α|}(e_{l₁}, …), on a cube about y [BDS82, 14.4]
- `CliffordAnalysis/GeneralizedTaylor/CKBoundaryAnalytic.lean` — the restriction of a monogenic function of (x₀, x) to x₀ = 0 is a multiple power series near every point [BDS84, Proposition 1]
- `CliffordAnalysis/AnalyticFunctional/SphereAnalyticTrace.lean` — monogenic functions near S are analytic in the stereographic charts, and analytic in the charts iff equal on S to a function monogenic on an annulus about S, n ≥ 1 [BDS82, 28.5]
- `CliffordAnalysis/AnalyticFunctional/SphereAnalyticRestriction.lean` — the Cauchy–Kowalewski extension for functions analytic at the points of S: such f agrees on S with a function monogenic on an annulus 1 − ε < |x| < 1 + ε; the chart reading and analyticity at the points of S agree [BDS82, 28.4–28.5]
- `CliffordAnalysis/AnalyticFunctional/SphereAnalyticExpansion.lean` — BDS82 28.7: f analytic on S iff f|_S = ∑ₖ (Aₖ|_S + (x Bₖ)|_S), Aₖ, Bₖ ∈ M_k, with terms O(rᵏ), r < 1, n + 1 ≥ 3 [BDS82, 28.7]
- `CliffordAnalysis/AnalyticFunctional/SphereManifoldAnalytic.lean` — analyticity on the manifold S^n (mathlib ContMDiff ω): g ↦ g(x/|x|) is analytic off 0, so 28.4, the equivalence with the chart reading and an annulus (28.5) and 28.7 hold with the source's hypothesis [BDS82, 28.4–28.5, 28.7]
- `CliffordAnalysis/AnalyticFunctional/SphereAnalyticModule.lean` — the modules of 28.5: a(S^n) as a right Cl_{0,n+1}-module, the trace maps from the functions monogenic on annuli, right-linear and injective on germs, with a(S^n) the increasing union of their ranges [BDS82, 28.5]
- `CliffordAnalysis/AnalyticFunctional/SphereGermLimit.lean` — M(S^n) as the direct limit of the germs on the annuli 1 − 1/(k + 2) < |x| < 1 + 1/(k + 2), and M(S^n) ≅ a(S^n) as right Cl_{0,n+1}-modules [BDS82, 28.5]
- `CliffordAnalysis/AnalyticFunctional/SphereAnalyticInner.lean` — the inner product on a(S^n): ∫_{|y|=R} f̃ dσ_y g = ∫_{S^n} f̄ g dS for f, g monogenic on an annulus and f̃ = (I*f)‾, positivity with equality iff f = 0, and (f, g)_S = ∑ₖ ((Aₖ, A′ₖ)_S + ((xBₖ), (xB′ₖ))_S) for the expansions of 28.7 [BDS82, 28.10–28.11]
- `CliffordAnalysis/AnalyticFunctional/SphereAnalyticFunctionalsRepresentation.lean` — 28.6: an analytic functional on germs about S^n is T_{T̂}, so f ↦ T_f is onto [BDS82, 28.6]
- `CliffordAnalysis/AnalyticFunctional/SphereAnalyticFunctionalsLaurent.lean` — (28.2): T̂(x) = ∑ σ⁻¹⟨T, q_k(x, ·)⟩ for |x| < 1 and = ∑ −σ⁻¹⟨T, q_k(·, x)⟩, through K_{k,m+1,x}, for |x| > 1 [BDS82, 28.6]
- `CliffordAnalysis/AnalyticFunctional/SphereSmoothExpansion.lean` — one direction of 28.9 (ii′): f|_S = ∑ₖ (Aₖ + x Bₖ)|_S with rapidly decreasing terms is C^∞ on the manifold S^n, through derivative bounds polynomial in the degree for harmonic polynomials composed with a smooth retraction onto S [BDS82, 28.9 (ii′)]
- `CliffordAnalysis/AnalyticFunctional/SphereSmoothConverse.lean` — BDS82 28.9 (ii′): a function on S^n is C^∞ on the sphere manifold iff its expansion ∑ₖ (Aₖ + x Bₖ)|_S in surface spherical monogenics has rapidly decreasing terms, the decay from the eigenvalues of Γ and the sup bound on H_k [BDS82, 28.9 (ii′)]
- `CliffordAnalysis/AnalyticFunctional/SphereSmoothHarmonic.lean` — BDS82 28.9 (ii), Clifford-valued: a function on S^n is C^∞ on the sphere manifold iff it is a pointwise series ∑ₖ Hₖ|_S of surface spherical harmonics with rapidly decreasing sup norms [BDS82, 28.9 (ii)]
- `CliffordAnalysis/AnalyticFunctional/SphereFunctionalExpansion.lean` — 28.9 (iv′) at the level of functions: f monogenic on ℝ^{n+1} ∖ S^n vanishing at infinity has inner and outer expansions ∑ Aₖ, ∑ x Bₖ/|x|^{n+1+2k} with sup_S bounds C_ε e^{εk} for every ε > 0, and conversely such coefficients define such a function, n + 1 ≥ 3 [BDS82, 28.9 (iv′)]
- `CliffordAnalysis/GeneralizedPower/Expansion.lean` — the CK extension of a homogeneous function with analytic trace as a series of generalized powers on a cone [DSS92, Theorem 2.3.3]
- `CliffordAnalysis/AnalyticFunctional/SphericalTransformSeries.lean` — the Taylor series of the spherical transform of a function monogenic outside a ball
- `CliffordAnalysis/AnalyticFunctional/SphericalTransformDirac.lean` — the printed spherical transform: right monogenic, its kernel monogenic in both variables, the integral form outside a ball, 13.5, 13.8, 13.10 [BDS82, §13]
- `CliffordAnalysis/AnalyticFunctional/SphericalKernelGegenbauer.lean` — the expansions (13.1) and (13.3) of the spherical kernel through K_{k,m+1,y}, and K_{k+1,m+1,y} through Gegenbauer polynomials [BDS82, 13.2]
- `CliffordAnalysis/AnalyticFunctional/SphericalKernelConvergence.lean` — the expansions (13.2) and (13.4) of the spherical kernel converge normally on compact sets of pairs (y, u), |u| |y| > 1 (resp. < 1) [BDS82, 13.2]
- `CliffordAnalysis/GeneralizedTaylor/EigenTaylor.lean` — an analytic eigenfunction D f = λ f has Taylor polynomials with ∂ₓ f_{j+1} = λ f_j, hence unique spherical monogenics P_k, and f(h) = ∑ₖ E_k(−λh) P_k(h) near 0 [DSS92, III.2.4]
- `CliffordAnalysis/Polyaxial/Expansion.lean` — the polyaxial expansion f = ∑_(k) Π_(k) f of a monogenic function on a ball in ℝ^a × ℝ^b, uniformly on compact subsets, each Π_(k) f = ∑_d Π_(k) f_d monogenic [DSS92, II.2.3.3]
- `CliffordAnalysis/Polyaxial/Block/BlockExpansion.lean` — the polyaxial expansion f = ∑_(k) Π_(k) f of a monogenic function on a ball in ℝ^{m₁} × ⋯ × ℝ^{m_N}, each Π_(k) f monogenic, uniformly on compact subsets [DSS92, II.2.3.3]
- `CliffordAnalysis/Polyaxial/Block/BlockLaurent.lean` — the Laurent form (2.6)–(2.7) of the polyaxial components on a ball, N blocks: Π_(k) f = ∑_σ x^σ A^σ_(k), each piece ω^σ P_σ(ω) at fixed radii with Γ_{ω_j}-eigenvalue −k_j or k_j + m_j − 1 [DSS92, II.2.3.4]
- `CliffordAnalysis/Polyaxial/Block/BlockLaurentEquations.lean` — (2.7) for the one-block angular operator and the Laurent equations ∑_j ∂_{x_j}(x^{τ±e_j} A^{τ±e_j}_(k)) = 0 of the polyaxial components on a ball, N blocks [DSS92, II.2.3.4]
- `CliffordAnalysis/Polyaxial/Block/BlockSeparatelyMonogenic.lean` — the polyaxial components of a separately monogenic function on a ball are separately monogenic, and f = ∑_(k) Π_(k) f, N blocks [DSS92, II.3.4.1]
- `CliffordAnalysis/Polyaxial/Block/BlockSeparatelyMonogenicPieces.lean` — the system (3.4): every piece x^σ A^σ_(k) of a separately monogenic function on a ball is separately monogenic [DSS92, II.3.4.1]
- `CliffordAnalysis/Polyaxial/Block/BlockSeparatelyMonogenicRadial.lean` — the radial form of (3.4): (∂_{r_j} + (1/r_j)((−1)^{σ_j}k_j + (1 − σ_j)(m_j − 1)))A_{σ'} = 0 for a separately monogenic function, off the block axes [DSS92, II.3.4.1]
- `CliffordAnalysis/Polyaxial/Block/BlockSeparatelyMonogenicProfile.lean` — the radial (3.4) integrated, r_j^{λ_j} A_{σ'} independent of r_j, and every solution of (3.4) solving (2.9) [DSS92, II.3.4.1]
- `CliffordAnalysis/Polyaxial/Block/BlockSeparatelyMonogenicPolynomial.lean` — for a separately monogenic function on a ball every Π_(k) f is a single polynomial P_(k) ∈ M⁺_(k), and f = ∑_(k) P_(k) [DSS92, II.3.4]
- `CliffordAnalysis/Polyaxial/Block/BlockSeparatelyMonogenicTaylor.lean` — the polynomial components of a separately monogenic function are Π_(k) f_{|k|} of its Taylor polynomials, and the expansion is unique [DSS92, II.3.4.1]
- `CliffordAnalysis/Polyaxial/Block/BlockSeparatelyMonogenicPlanar.lean` — for blocks of size 2, Π_(k) f = (∏_j z_j^{k_j}) C with z_j = x_{a_j} + i_j x_{b_j} (3.9) [DSS92, II.3.4.2]
- `CliffordAnalysis/Polyaxial/Block/BlockLaurentProfile.lean` — the radial profiles A_{σ,i}(ρ) of the polyaxial pieces along a basis of M⁺_(k), unique and smooth [DSS92, II.2.3.4, (2.6)]
- `CliffordAnalysis/Polyaxial/Block/BlockLaurentRadial.lean` — the radial Laurent equations (2.9) of the polyaxial pieces off the block axes, in the source's form [DSS92, II.2.3.4]
- `CliffordAnalysis/Polyaxial/Block/BlockLaurentRadialConverse.lean` — a radial sum ∑_σ ∑_i G_{σ,i}(r²) x^σ P_i is monogenic off the block axes if and only if its coefficients satisfy the Laurent system [DSS92, II.2.3.4]
- `CliffordAnalysis/Polyaxial/MonogenicComponent.lean` — the polyaxial component Π_(k) f of a C¹ monogenic f on a domain of products of spheres with radii in an open W: an explicit C¹ representative ∑_σ x^σ ∑_i G_{σ,i}(r²) P_i, monogenic there [DSS92, II.2.3.3]
- `CliffordAnalysis/Polyaxial/DomainMonogenic.lean` — on L₂(Ω_D; V) the projection Π_(k) f is a.e. that monogenic component, and f = ∑_(k) Π_(k) f in L² on every product of spheres [DSS92, II.2.3.3]
- `CliffordAnalysis/Polyaxial/UniformConvergence.lean` — an L² bound at a point for C¹ monogenic functions by the mean-value theorem, so f = ∑_(k) Π_(k) f uniformly on compact subsets of the interior of Ω_V, V ⊆ W compact, and locally uniformly on Ω_W; both conclusions of II.2.3.3 for f monogenic near the products of spheres [DSS92, II.2.3.3, Theorem]
- `CliffordAnalysis/Polyaxial/InvariantDomain.lean` — an open Ω invariant under SO(m_j) in each block (O(1) for blocks of size one), minus the block axes, is Ω_W for its open set W of radii, so for f monogenic on Ω every Π_(k) f is monogenic there and f = ∑_(k) Π_(k) f locally uniformly [DSS92, II.2.3, II.2.3.3]
- `CliffordAnalysis/Polyaxial/DomainLaurent.lean` — the Laurent equations (2.9), the biaxial and axial systems (2.10)–(2.13) and the toroidal (2.14) for the radial profiles of f monogenic on Ω_W and on invariant domains, not only on balls [DSS92, II.2.3.4, II.2.4.1–2.4.3]
- `CliffordAnalysis/Polyaxial/DomainLaurentSeries.lean` — on Ω_W and on invariant domains minus the block axes, the monogenic functions are exactly the locally uniformly convergent polyaxial Laurent series with C¹ coefficients satisfying (2.9) [DSS92, II.2.3.3–2.3.4; II.0.2.2]
- `CliffordAnalysis/Polyaxial/Toroidal/ToroidalDomainLaurentSeries.lean` — for blocks of size 2, on Ω_W and on SO(2)×⋯×SO(2)-invariant domains minus the axes, the monogenic functions are exactly the convergent toroidal Laurent series of (2.14) families [DSS92, II.2.4.3, (2.14)]
- `CliffordAnalysis/Polyaxial/BiaxialLaurentRadial.lean` — the biaxial and axial radial Laurent systems (2.10)–(2.13) [DSS92, II.2.4.1–2.4.2]
- `CliffordAnalysis/Polyaxial/Toroidal/ToroidalLaurentRadial.lean` — the toroidal radial system (2.14) for the profiles of a monogenic function, their parity under r_j ↦ −r_j, and (2.12) ⇔ (2.13) [DSS92, II.2.4.2–2.4.3]
- `CliffordAnalysis/Polyaxial/Toroidal/ToroidalLaurentSmooth.lean` — a radial sum with differentiable coefficients is monogenic off the axes iff (2.9) holds, and for blocks of size 2 iff the toroidal system (2.14) holds [DSS92, II.2.4.3]
- `CliffordAnalysis/Polyaxial/Toroidal/ToroidalLaurentFamily.lean` — the toroidal profiles of all orders as one family A_γ ∈ M⁺_(k(γ)), γ ∈ ℤᴺ, satisfying (2.14) [DSS92, II.2.4.3]
- `CliffordAnalysis/Polyaxial/Block/BlockRadialSumOrders.lean` — a finite sum over orders of radial sums is monogenic off the block axes iff each order's Laurent system holds [DSS92, II.2.3.4]
- `CliffordAnalysis/Polyaxial/Toroidal/ToroidalLaurentVector.lean` — the toroidal system (2.14) as a vector equation in M⁺_(k), and toroidal sums over several orders monogenic iff (2.14) holds [DSS92, II.2.4.3]
- `CliffordAnalysis/Polyaxial/Toroidal/ToroidalLaurentBall.lean` — toroidal sums satisfying (2.14) are monogenic across the block axes on a ball, and so are their locally uniformly convergent series over the orders [DSS92, II.2.4.3]
- `CliffordAnalysis/Polyaxial/Block/BlockRadialSeries.lean` — the radial coefficients of a monogenic function as series of polynomials: Π^σ_(k) f_d = ∑_i G_{d,i}(r²) x^σ P_i with real polynomials G_{d,i}, the profiles A_{σ,i}(ρ) = ∑_d ρ^{σ+k} G_{d,i}(ρ²) (axes included) and G_{σ,i}(s) = ∑_d G_{d,i}(s) in the open orthant [DSS92, II.2.3.4]
- `CliffordAnalysis/Polyaxial/Toroidal/ToroidalLaurentCharacterization.lean` — the toroidal family H_γ ∈ M⁺_(k) of a monogenic function: f = ∑_(k) ∑_σ x^σ H_γ(r²) off the block axes, and for blocks of size 2 the blocks r^{|γ|}H_γ(r²) satisfy (2.14) at positive radii [DSS92, II.2.3.4, II.2.4.3]
- `CliffordAnalysis/Polyaxial/Toroidal/ToroidalLaurentOrthant.lean` — the converse with coefficients regular only within the closed orthant s ≥ 0: radial sums whose Laurent systems hold at positive radii, with C¹ coefficients on {s ≥ 0} ∩ U, are monogenic across the block axes; for blocks of size 2, toroidal sums satisfying (2.14) and their convergent series over the orders [DSS92, II.2.3.4, II.2.4.3]
- `CliffordAnalysis/Polyaxial/Block/BlockSignDerivativeBound.lean` — the pieces Π^σ_(k) f_d of the Taylor polynomials of a monogenic function are harmonic, with derivative bounds C (d + 2)^m q^d, q < 1, of every order on smaller balls [DSS92, II.2.3.4]
- `CliffordAnalysis/Polyaxial/Block/BlockSignDivision.lean` — division by the vanishing order: |(d/du)^c(u^c ψ)| ≤ B on [0, t] gives |ψ(t)| ≤ B; Π^σ_(k) f_d(ρω) = ρ^{σ+k} V_d(ρ, ω), and the bound with one block divided [DSS92, II.2.3.4]
- `CliffordAnalysis/Polyaxial/Block/BlockSignDivisionAll.lean` — the division in several variables at once, so |V_d(ρ, ω)| ≤ C (d + 2)^m q^d up to the block axes [DSS92, II.2.3.4]
- `CliffordAnalysis/Polyaxial/Block/BlockRadialCoefficientBound.lean` — |G_{d,i}(s)| ≤ C (d + 2)^m q^d on the closed orthant, so the radial coefficients G_{σ,i} = ∑_d G_{d,i} of a monogenic function extend continuously across the block axes [DSS92, II.2.3.4]
- `CliffordAnalysis/Polyaxial/Block/BlockRadialDerivativeBound.lean` — |∂_jG_{d,i}(s)| ≤ C (d + 2)^m q^d on the closed orthant, by the weighted division applied to ρ_j∂_{ρ_j}h − c_j h [DSS92, II.2.3.4]
- `CliffordAnalysis/Polyaxial/Block/BlockRadialCoefficientRegular.lean` — the series of the derivatives converges to a continuous D_jG̃ up to the axes, and along the squared radii of coordinate lines G̃ has derivative 2a D_jG̃(s), axes included [DSS92, II.2.3.4]
- `CliffordAnalysis/Polyaxial/Block/BlockRadialCharacterization.lean` — radially regular coefficients satisfying the Laurent system at positive radii give radial sums monogenic across the axes, and the radial coefficients of a monogenic function are radially regular, so each order's radial sum is monogenic on the ball [DSS92, II.2.3.4]
- `CliffordAnalysis/Polyaxial/Toroidal/ToroidalLaurentBallCharacterization.lean` — the toroidal characterization for blocks of size 2: a radially regular family has radial sum monogenic on the ball iff (2.14) holds at positive radii, and every monogenic f gives such a family per order, with f = ∑ of the radial sums off the axes [DSS92, II.2.4.3, (2.14)]
- `CliffordAnalysis/Polyaxial/Block/BlockRadialSumAxes.lean` — Π_(k) f equals the radial sum of the G̃ on the whole ball, so f = ∑_k ∑_σ x^σ ∑_i G̃_{σ,i}(r²) P_i at every point of B(0, R), axes included [DSS92, II.2.3.3–2.3.4]
- `CliffordAnalysis/Polyaxial/Toroidal/ToroidalLaurentBallSeries.lean` — for blocks of size 2, a monogenic function on the ball is exactly a locally uniformly convergent toroidal Laurent series of regular (2.14) families with C² radial sums, both directions [DSS92, II.2.4.3, (2.14); II.0.2.2]
- `CliffordAnalysis/Polyaxial/Block/BlockRadialSumC1.lean` — radial sums with radially regular coefficients are C¹ on {r² ∈ U}, block axes included [DSS92, II.2.3.4]
- `CliffordAnalysis/Polyaxial/Toroidal/ToroidalLaurentBallSeriesC1.lean` — the toroidal series characterization for blocks of size 2 without the C² hypothesis: locally uniformly convergent series of radially regular (2.14) families are monogenic on the ball [DSS92, II.2.4.3, (2.14)]
- `CliffordAnalysis/Polyaxial/LaurentBallSeries.lean` — for any block sizes m_j ≥ 1, the monogenic functions on B(0, R) are exactly the locally uniformly convergent polyaxial Laurent series of radially regular families satisfying (2.9), each order's radial sum monogenic on the ball iff (2.9) [DSS92, II.2.3.4, (2.9); II.0.2.2]
- `CliffordAnalysis/Polyaxial/Decomposition.lean` — the polyaxial expansion of a monogenic function on a ball in ℝ^a × ℝ^b is unique among decompositions whose Taylor polynomials Π_(k) keeps, Π_(j)(Π_(k) f) = δ_(j)(k) Π_(k) f, and (Π_(k) f)_j = Π_(k)(f_j) = δ_{j,k₁} Π_(k) f for the generalized Taylor functions [DSS92, II.2.3.3, II.5.2]
- `CliffordAnalysis/GeneralizedTaylor/Series.lean` — the generalized Taylor series f = ∑_k f_k of a monogenic function on a ball in ℝ^a × ℝ^b, f_k = Π(k) f monogenic, uniformly on compact subsets; Π(k₁) = ∑_{k₂} Π_(k₁,k₂) [DSS92, II.5.2]
- `CliffordAnalysis/GeneralizedTaylor/Coefficient.lean` — the generalized Taylor coefficients T_k(f)(x, y) = lim_{t→0+} t^{−k} f_k(t x, y) of a monogenic function on a ball in ℝ^a × ℝ^b, for each y an inner spherical monogenic of degree k in x [DSS92, II.5.1–5.2]
- `CliffordAnalysis/GeneralizedTaylor/Uniqueness.lean` — a monogenic function on a ball in ℝ^a × ℝ^b is determined by its generalized Taylor coefficients: if T_k(f) = T_k(g) near the axis for all k, then f = g [DSS92, II.5.2]
- `CliffordAnalysis/GeneralizedTaylor/Decomposition.lean` — the generalized Taylor series of a monogenic function on a ball in ℝ^a × ℝ^b is unique: f = ∑ h_k with h_k in T_k forces h_k = f_k, the classes T_k are linearly independent, f ↦ f_k is a projection, (f_k)_j = δ_{jk} f_k, and T_k(f_j) = δ_{jk} T_k(f) [DSS92, II.5.2]
- `CliffordAnalysis/GeneralizedTaylor/Basis.lean` — the generalized Taylor coefficient of a monogenic function on a ball in ℝ^a × ℝ^b along a basis: T_k(f)(x, y) = ∑_α T_{k,α}(f)(y) P_{k,α}(x) uniquely, the P_{k,α} a basis, independent of y, of the span of the x-slices of M⁺ [DSS92, II.5.2, Theorem 5.2.4]
- `CliffordAnalysis/GeneralizedTaylor/BasisSlice.lean` — the space W_k of the generalized Taylor basis consists of the inner spherical monogenics of degree k in x free of y, M⁺(p, k; C) [DSS92, II.5.2, Theorem 5.2.4]
- `CliffordAnalysis/GeneralizedTaylor/BasisAnalytic.lean` — the coefficients T_{k,α}(f)(y) of the generalized Taylor basis are real analytic, and smooth, on the axis ball [DSS92, II.5.2, Theorem 5.2.4]
- `CliffordAnalysis/GeneralizedTaylor/Existence.lean` — every polynomial monogenic of degree k in x is the leading part of a unique monogenic polynomial kept by Π(k), its generalized CK extension; degree by degree a linear bijection [DSS92, II.5.1, Theorem 5.1.3 (ii)]
- `CliffordAnalysis/GeneralizedTaylor/PolynomialFunction.lean` — for a monogenic polynomial G, G_j = Π(j)G and T_k(G) is the part of x-degree k of Π(k)G; every such coefficient is attained [DSS92, II.5.1–5.2]
- `CliffordAnalysis/GeneralizedTaylor/PolynomialBasis.lean` — a monogenic polynomial kept by Π(k) splits along a basis of W_k into monogenic polynomials with leading parts B_α(y) Q_α [DSS92, II.5.2, Theorem 5.2.4]
- `CliffordAnalysis/GeneralizedTaylor/PolynomialExpansion.lean` — the closing expansion G_k = ∑_α G_α of Theorem 5.2.4 for a monogenic polynomial, T_k(G_α) = T_{k,α}(G) P_{k,α} [DSS92, II.5.2, Theorem 5.2.4]
- `CliffordAnalysis/GeneralizedTaylor/BasisSplit.lean` — the polynomials of T_k split along a basis of W_k word by word, with bounds [DSS92, II.5.2, Theorem 5.2.4]
- `CliffordAnalysis/GeneralizedTaylor/BasisExpansion.lean` — the closing expansion f_k = ∑_α f_{k,α} of Theorem 5.2.4 for a monogenic function, on a smaller ball, T_k(f_{k,α}) = T_{k,α}(f) P_{k,α} [DSS92, II.5.2, Theorem 5.2.4]
- `CliffordAnalysis/GeneralizedTaylor/PowerSeries.lean` — the generalized CK extension of a power-series coefficient P(x)A(y) is monogenic near 0, lies in T_k, and has T_k = P A, uniquely [DSS92, II.5.1, Theorem 5.1.3 (ii)]
- `CliffordAnalysis/GeneralizedTaylor/AnalyticCoefficient.lean` — the same for A analytic at 0, through multi-index coefficients of a power series [DSS92, II.5.1, Theorem 5.1.3 (ii)]
- `CliffordAnalysis/GeneralizedTaylor/BasisExtension.lean` — f_k = ∑_α GCK(Q_α T_{k,α}(f)) near 0, the closing expansion of Theorem 5.2.4 in the source's form [DSS92, II.5.2, Theorem 5.2.4]
- `CliffordAnalysis/GeneralizedTaylor/FinsetSum.lean` — finite sums of functions of T_k: monogenicity, Taylor polynomials and generalized Taylor coefficients are additive [DSS92, II.5.1]
- `CliffordAnalysis/GeneralizedTaylor/ClassAnalytic.lean` — T_k near 0 is isomorphic to the analytic W_k-valued coefficients: existence, uniqueness, and every function of T_k as ∑_α GCK(Q_α T_{k,α}(f)) [DSS92, II.5.1, Theorem 5.1.3 (ii)]
- `CliffordAnalysis/GeneralizedTaylor/AxisPolynomial.lean` — translations of polynomials along the axis commute with Π(k) and keep monogenicity [DSS92, II.5.1–5.2]
- `CliffordAnalysis/GeneralizedTaylor/AxisBall.lean` — the generalized Taylor series about any centre, and the invariance of T_k under translations along the axis [DSS92, II.5.2]
- `CliffordAnalysis/GeneralizedTaylor/AxisGlue.lean` — the generalized Taylor functions and coefficients glued over the balls of Ω centred on the axis, f = ∑_k f_k there, uniquely [DSS92, II.5.1–5.2]
- `CliffordAnalysis/GeneralizedTaylor/AxialDomain.lean` — unions of balls centred on the axis are axially convex domains equal to their axis region, tubes |x| < ρ among them; on them f = ∑_k f_k pointwise and locally uniformly with f_k monogenic [DSS92, II.5.1–5.2]
- `CliffordAnalysis/GeneralizedTaylor/SliceOrthogonality.lean` — Π(k) commutes with freezing y, so (Π(k)P)(·, y) depends only on P(·, y), and Π(j)P, Π(k)Q, j ≠ k, are orthogonal on every sphere {(ρω, y)} [DSS92, II.5.2, Definition 5.2.1]
- `CliffordAnalysis/GeneralizedTaylor/SphereProjection.lean` — on every sphere {(ρω, y)} in an axis ball, the glued f_k is a uniform limit of restrictions of T_k with f − f_k ⊥ T_k, and these two properties determine it, so it is D(k)f of Definition 5.2.1 [DSS92, II.5.2]
- `CliffordAnalysis/GeneralizedTaylor/SphereL2.lean` — D(k) as the orthogonal projection on L₂(S^{a−1}; Cl_{0,a+b}), one for every sphere {(ρω, y)}, ρ ≠ 0; f_k(ρ·, y) = D(k) f(ρ·, y) on every sphere of Ω, agreeing with the glued f_k on the axis region, continuous in (ρ, y), and f(ρ·, y) = ∑_k f_k(ρ·, y) in L², uniquely [DSS92, II.5.2, Definition 5.2.1]
- `CliffordAnalysis/GeneralizedTaylor/SphereFiniteRank.lean` — D(k) has finite rank, with a unique continuous representative valued in the restrictions of T_k, so f_k(x, y) = (D(k) f(|x|·, y))(x/|x|) is a function off the axis, equal to the glued f_k on the axis region and C^∞ where f is [DSS92, II.5.2, Definition 5.2.1]
- `CliffordAnalysis/GeneralizedTaylor/SphereDerivative.lean` — the finite-rank formula f_k(ρω, y) = ∑ᵢ cᵢ(ρ, y) φᵢ(ω) pointwise, and ∂_{y_j} f_k = (∂_{y_j} f)_k off the axis, by differentiating under the integral [DSS92, II.5.2]
- `CliffordAnalysis/GeneralizedTaylor/SphereYDirac.lean` — left multiplication by a y-vector commutes with Π(k) and D(k), so D_y f_k = (D_y f)_k off the axis [DSS92, II.5.2]
- `CliffordAnalysis/GeneralizedTaylor/SphereXDirac.lean` — on every sphere {(ρω, y)} of Ω, ρ > 0, ω ↦ (∂_x f_k)(ρω, y) is the restriction of a polynomial of T_k [DSS92, II.5.2]
- `CliffordAnalysis/GeneralizedTaylor/SphereAngular.lean` — the coordinate pairing on the spheres {(ρω, y)}: angular fields integrate to zero against it, and its radial derivative [DSS92, II.5.2]
- `CliffordAnalysis/GeneralizedTaylor/SphereXCommute.lean` — ∂_x(f − f_k) ⊥ T_k on every sphere of Ω, so ∂_x f_k = (∂_x f)_k and f_k is monogenic off the axis for f monogenic [DSS92, II.5.2; II.1.12.2, Corollary 2]
- `CliffordAnalysis/GeneralizedTaylor/InvariantDomain.lean` — Theorem 5.2.2 (i) on the source's Ω: one f_k on all of Ω, the glued one on the axis region and D(k) f elsewhere, monogenic on Ω; f = ∑_k f_k locally uniformly on the axis region and in L² on every sphere [DSS92, II.5.2, Definition 5.2.1, Theorem 5.2.2 (i)]
- `CliffordAnalysis/GeneralizedTaylor/LaurentSeriesAxisComplement.lean` — the existence half of Theorem 5.3.4 off a closed piece of the axis: for f monogenic on ℝ^{a+b} ∖ ({0} × L), every f_k is monogenic there, of order k on the spheres, f = ∑_k f_k in L² on every sphere, and f_k → 0 at infinity when f does and L is compact [DSS92, II.5.3.2, Theorem 5.3.4; II.5.2]
- `CliffordAnalysis/GeneralizedTaylor/SphereDegreeSpace.lean` — the space of degree k on S^{a−1} is {P(ω) + ωQ(ω) : P, Q ∈ M⁺(a, k)}, so every function of order k is of this form on every sphere [DSS92, II.5.2, Definition 5.2.1; II.5.3.2, Definition 5.3.3]
- `CliffordAnalysis/GeneralizedTaylor/LaurentSeriesCK.lean` — the change of model from ℝ^{n+1} with the axis last to the (x₀, x) CK model, by the e₀ identification and a coordinate permutation [DSS92, II.5.3.2; II.0.1.2, (0.10)]
- `CliffordAnalysis/GeneralizedTaylor/LaurentSeriesCKTerms.lean` — the generalized Laurent series in the (x₀, x) model: the terms as pairs of CK-monogenic functions off L × {0}, summing to F on the axis region and vanishing at infinity with F [DSS92, II.5.3.2, Theorem 5.3.4]
- `CliffordAnalysis/GeneralizedTaylor/LaurentSeriesCKSphere.lean` — the series in the (x₀, x) model in L²(S^{n−1}; Cl_{0,n}) on every sphere {x₀} × S_ρ [DSS92, II.5.3.2, Theorem 5.3.4]
- `CliffordAnalysis/GeneralizedTaylor/LaurentOrderComponents.lean` — the (x₀, x) components of x-vector multiples: (x, 0)V has components (x ĉ, −x b̂) when V has components (b, c) [DSS92, II.0.1.2, (0.10)]
- `CliffordAnalysis/GeneralizedTaylor/LaurentOrderPolynomial.lean` — the component polynomials of a Clifford polynomial with the axis variable frozen: x-block monogenic of degree k gives both components in M⁺(n, k) [DSS92, II, Theorem 1.3.1; II.0.1.2]
- `CliffordAnalysis/GeneralizedTaylor/LaurentOrderTerms.lean` — the terms of the generalized Laurent series have order k in the (x₀, x) model: the components of P(ω) + ωQ(ω) are B_P + ωĈ_Q, C_P − ωB̂_Q in M⁺(n, k) ⊕ ωM⁺(n, k) [DSS92, II.5.3.2, Theorem 5.3.4]
- `CliffordAnalysis/GeneralizedTaylor/LaurentOrderUnique.lean` — Theorem 5.3.4 in the (x₀, x) model: F = ∑ F¹_k with F¹_k CK-monogenic off L × {0} and of order k, the second components vanish, and the decomposition is unique among order-k families converging in L² on the spheres [DSS92, II.5.3.2, Theorem 5.3.4]
- `CliffordAnalysis/GeneralizedTaylor/LaurentOrderUniform.lean` — Theorem 5.3.4 with the source's convergence: the series converges locally uniformly off L × {0}, and is the unique continuous order-k family with that property, on the axis too [DSS92, II.5.3.2, Theorem 5.3.4]
- `CliffordAnalysis/GeneralizedTaylor/LaurentPairing.lean` — the pairing of Theorem 5.3.2 for functions: B(f)[g] = −∫ g(Dφ)f, independent of the cut-off and equal to the sphere flux ∫ g dσ f; the Cauchy transform inverts it, and it separates f off K and g on K [DSS92, II.5.3.2, Theorem 5.3.2]
- `CliffordAnalysis/GeneralizedTaylor/LaurentPairingGerm.lean` — the pairing separates the germs on K: if B(f)[g] = 0 for every f ∈ M_{l,0}(ℝ^{n+1} ∖ K), then g = 0 on a neighbourhood of K [DSS92, II.5.3.2, Theorem 5.3.2; BDS82, 18.20]
- `CliffordAnalysis/GeneralizedTaylor/SphereDecay.lean` — Γ_x(Γ_x − (a − 1)) is k(k + a − 1) on T_k and symmetric on the spheres of ℝ^a, so D(k) f(ρ·, y) decays faster than every power of k in L² for f smooth [DSS92, II.5.2]
- `CliffordAnalysis/GeneralizedTaylor/SphereSupBound.lean` — on S^{a−1} the degree-k space splits as M⁺(k) ⊕ xM⁺(k), orthogonally, so its sup norm is O((k + 2)^a) times the L² norm [DSS92, II.5.2]
- `CliffordAnalysis/GeneralizedTaylor/DomainSeries.lean` — f = ∑_k f_k at every point of Ω, uniformly on every sphere {(ρω, y)}, for f monogenic on Ω [DSS92, II.5.2, Theorem 5.2.2 (i)]
- `CliffordAnalysis/GeneralizedTaylor/DomainUniform.lean` — f = ∑_k f_k locally uniformly on all of Ω: the Casimir of the x block on functions of (x, y) gives decay constants continuous in (ρ, y), bounded on compacts, and the Weierstrass test [DSS92, II.5.2, Theorem 5.2.2 (i)]
- `CliffordAnalysis/GeneralizedTaylor/DomainCoefficient.lean` — Theorem 5.2.2 (ii) on the source's Ω: T_k(f)(x, y) = lim t^{−k} f_k(tx, y), homogeneous of degree k and an inner spherical monogenic in x; uniqueness of the series and of the coefficients, and the projection property (f_k)_j = δ_jk f_k, T_k(f_j) = δ_jk T_k(f), on connected Ω meeting the axis [DSS92, II.5.2, Theorem 5.2.2 (ii), Definition 5.2.3]
- `CliffordAnalysis/GeneralizedTaylor/DomainBasis.lean` — 5.2.4 on the source's Ω: T_k(f)(·, y) ∈ W_k, its coefficients T_(k,α)(f)(y) in a basis are unique and real analytic on {y : (0, y) ∈ Ω} [DSS92, II.5.2, 5.2.4]
- `CliffordAnalysis/GeneralizedTaylor/DomainExpansion.lean` — near every axis point of Ω, f_k = ∑_α GCK(Q_α, T_(k,α)(f)) as generalized CK extensions [DSS92, II.5.2, 5.2.4]
- `CliffordAnalysis/GeneralizedTaylor/Linear.lean` — the maps f ↦ f_k, f ↦ Π_(k) f and f ↦ T_k(f) on monogenic functions on a ball in ℝ^a × ℝ^b are linear: real multiples everywhere, sums on the ball [DSS92, II.5.2, II.2.3.3]
- `CliffordAnalysis/Polyaxial/Independence.lean` — the polyaxial classes on a ball in ℝ^a × ℝ^b are linearly independent: a finite sum ∑ h_(j) = 0 with h_(j) kept by Π_(j) has every h_(j) = 0 [DSS92, II.2.3.3]
- `CliffordAnalysis/AnalyticFunctional/SphericalKernelFueter.lean` — the W V forms (13.2) and (13.4) of the spherical kernel, through a map from the CK model into the vector model relating ∑ V_α W_α to K_{k,m+1,y} [BDS82, 13.2, 11.4.3]
- `CliffordAnalysis/AnalyticFunctional/SphericalTransformAdjoint.lean` — 13.9, 13.11 and the adjoint of 13.12 for the printed transform: f̃ = (I* f)‾ [BDS82, 13.9–13.12]
- `CliffordAnalysis/AnalyticFunctional/SphericalTransformDoubleAdjoint.lean` — the adjoint of the adjoint: f̃̃ = f [BDS82, 13.13]
- `CliffordAnalysis/AnalyticFunctional/SphericalTransformNormal.lean` — the series of 13.10–13.12 for the printed transform converge normally [BDS82, 13.10–13.12]
- `CliffordAnalysis/AnalyticFunctional/SphericalTransformUnweightedNormal.lean` — the unweighted series ∑ s(T_k f)/k! of the proof of 13.10 converges normally on |u| > 1/R, n ≥ 3 [BDS82, 13.10]
- `CliffordAnalysis/AnalyticFunctional/SphericalTransformOuterNormal.lean` — the unweighted outer series ∑ s(I*B_k) of the proof of 13.11 converges normally on 0 < |u| < 1/ρ, n ≥ 3 [BDS82, 13.11]
- `CliffordAnalysis/AnalyticFunctional/TraceBound.lean` — the traces of a monogenic function in the ball converge in L² iff they are bounded
- `CliffordAnalysis/AnalyticFunctional/TracePairing.lean` — pairings of traces converge to the pairing of the boundary values; the ball pairing in polar coordinates [BDS82, 29.6.1, 29.6.3, 29.7.1]
- `CliffordAnalysis/Hardy/SphereFluxPairing.lean` — the inner product of L²(S^n) as a flux, (f, g) = ∫ f̃ dσ g with f̃(ω) = f̄(ω) ω̄, from dσ = ω dS [BDS82, 29.4]
- `CliffordAnalysis/Bergman/Kernel.lean` — the Bergman kernel of the unit ball reproduces monogenic functions
- `CliffordAnalysis/Bergman/Space.lean` — the Bergman space of the unit ball is closed in L²
- `CliffordAnalysis/Bergman/Taylor.lean` — the Taylor series converges in the Bergman norm
- `CliffordAnalysis/Bergman/Density.lean` — the monogenic polynomials are dense in the Bergman space
- `CliffordAnalysis/Bergman/HilbertSum.lean` — the Bergman space is the Hilbert sum of the spherical monogenics
- `CliffordAnalysis/Bergman/Reproducing.lean` — the Bergman kernel reproduces the whole Bergman space
- `CliffordAnalysis/Bergman/Evaluation.lean` — point evaluation on the Bergman space is bounded by the norm
- `CliffordAnalysis/Bergman/Domain.lean` — the Bergman space of any open set: closed in L², point evaluation bounded, a reproducing kernel
- `CliffordAnalysis/Harmonic/PoissonHarmonic.lean` — Poisson integral harmonic, boundary values
- `CliffordAnalysis/Harmonic/PoissonRepresentation.lean` — harmonic functions as Poisson integrals
- `CliffordAnalysis/Harmonic/Reflection.lean` — Schwarz reflection principle
- `CliffordAnalysis/Harmonic/RemovableSingularity.lean` — removable singularities, Kelvin-transform criterion
- `CliffordAnalysis/Harmonic/SphericalExpansion.lean` — Taylor series converges on whole ball
- `CliffordAnalysis/Harmonic/PolyharmonicTaylor.lean` — the Taylor series of a smooth polyharmonic f : ℝⁿ → Cl_{0,n}, Δᵐf = 0 on B(0, R), converges on the whole ball, through Almansi's theorem and the expansions of harmonic functions in spherical harmonics
- `CliffordAnalysis/Harmonic/PolyharmonicLiouville.lean` — Liouville's theorem for polyharmonic functions of polynomial growth, by finite differences: a smooth f : ℝᴺ → Cl_{0,N}, N ≥ 2, with Δᵐf = 0 and coordinates bounded by C(1 + |y|)ᵖ has vanishing (p + 1)-th differences in every direction; the reproducing kernel dilated to radius R bounds one difference by O(1/R) times the growth
- `CliffordAnalysis/Harmonic/MittagLeffler.lean` — Mittag-Leffler's theorem: prescribed singular parts at points tending to infinity
- `CliffordAnalysis/Harmonic/Meromorphic.lean` — functions with prescribed singular parts are the Mittag-Leffler function plus an entire one [BDS82, 12.3.3, 12.3.7]
- `CliffordAnalysis/Harmonic/DiracSolvability.lean` — `D f = g` and `f D = g` solvable on the whole space for every `g` of class `C¹`; Poisson's equation; the Cousin problem for a cover of the whole space
- `CliffordAnalysis/Harmonic/DiracSolvabilityGrowth.lean` — `D f = g` with slow growth: `|g| ≤ c(1 + |x|)^l` gives `|f| ≤ C(1 + |x|)^{2l+4}`; Cauchy estimates for Taylor terms
- `CliffordAnalysis/Harmonic/DistributionalDiracSolvability.lean` — D ∂^α = ∂^α D for distributions; D S = T for T = ∂^α g, g smooth (19.3 on ℝ^{n+1}) and of slow growth with S tempered (19.5) [BDS82, 19.3, 19.5]
- `CliffordAnalysis/Harmonic/SpinorForms/SpinorFormsSurjectiveSmooth.lean` — on ℝ^m: d″ onto, and the monogenic complex with the homology of the de Rham complex, through 19.6 [DSS92, IV.4]
- `CliffordAnalysis/Harmonic/SpinorForms/SpinorFormsPoincare.lean` — the Poincaré lemma for smooth spinor-valued forms on ℝ^m; the monogenic complex exact in positive degrees [DSS92, IV.4]
- `CliffordAnalysis/Harmonic/SpinorForms/SpinorFormsResidue.lean` — residues of monogenic forms at points: the integral of an (m − 1)-form over a sphere, Stokes on balls and the residue theorem for closed (m − 1)-forms (Theorem 6.1.2), the grand residue well defined and ∫_{∂B} μ ∧ ν = ∑ Rs_{a_j} μ[ν] (Theorem 6.2.3) [DSS92, IV.6]
- `CliffordAnalysis/Harmonic/SpinorForms/SpinorFormsCauchyMiddle.lean` — in the middle degree the Cauchy theorem for monogenic forms needs M̃: for m = 2, μ ∈ M⁰_r and ν ∈ M¹_l with d(μ ∧ ν) ≠ 0 [DSS92, IV.6.2]
- `CliffordAnalysis/Harmonic/ExteriorDecomposition.lean` — a function monogenic outside a compact set is an entire one plus one vanishing at infinity
- `CliffordAnalysis/Harmonic/TaylorLaurentSplit.lean` — the Taylor and Laurent parts: for K compact in an open Ω, a function monogenic on Ω ∖ K is uniquely T f + L f, T f monogenic off K vanishing at infinity, L f monogenic on Ω [DSS92, II.5.3.1, Theorem 5.3.1]
- `CliffordAnalysis/Harmonic/LaurentKernel.lean` — the kernels qₖ(u, y) and H(u, y)
- `CliffordAnalysis/Harmonic/SphericalMonogenicSeries.lean` — a convergent series of spherical monogenics is its Taylor series
- `CliffordAnalysis/FunctionTheory/LaurentExponentialKernelEquations.lean` — the equations (15.5) ∂_{uᵢ}H + ∂_{yᵢ}G = 0, G(u, y) = ∫₀¹ H(su, y) ds monogenic in u and y [BDS82, 15.8.4–15.8.5]
- `CliffordAnalysis/FunctionTheory/LaurentExponentialKernelUniqueness.lean` — conversely, (15.5) and H(0, y) = E(y) determine H(u, y), for f analytic [BDS82, 15.8.4]
- `CliffordAnalysis/Transform/FourierBorelTransform.lean` — the Fourier–Borel transform σ±(T) through H(u, y): monogenic, entire, independent of the sphere [BDS82, 32.13–32.15]
- `CliffordAnalysis/Transform/FourierBorelGrowth.lean` — the growth of the Fourier–Borel transform σ(T) = σ₊ − σ₋, of exponential type, and its Laurent coefficients [BDS82, 32.16–32.18]
- `CliffordAnalysis/Transform/FourierBorelCoefficients.lean` — the Fourier–Borel transform term by term: P_k σ(T) = (σ/k!)A_k, Q_k σ(T) = −(σ/k!)Q_k T; 32.18 (ii) "only if" [BDS82, 32.18]
- `CliffordAnalysis/Transform/FourierBorelConverse.lean` — every function of exponential type (R₁, R₂), R₁ ≤ R₂, is a Fourier–Borel transform σ(T): the "if" half of 32.18 (i) and 32.19 (i) for functions [BDS82, 32.18–32.19]
- `CliffordAnalysis/Transform/FourierBorelAnnulus.lean` — the Fourier–Borel transform on an annulus, R₁ > R₂, and the strict versions 32.18 (ii), 32.19 (ii) [BDS82, 32.18–32.19]
- `CliffordAnalysis/FunctionTheory/PointResidue.lean` — the residue at a point through Taylor and Laurent coefficients: ∫_{|y|=r} g dσ f = ∑_k ∫_{|y|=1} G_k dσ I*B_k, inner and outer spherical monogenics of different orders orthogonal [DSS92, IV.6.3, Theorem 6.3.1]
- `CliffordAnalysis/FunctionTheory/LaurentExponentialKernelEstimate.lean` — the estimate |H(u, y)| ≤ C (1 + |u|/|y|)^{n−1} e^{|u|/|y|}/|y|^{n−1} [BDS82, 15.8.6]
- `CliffordAnalysis/FunctionTheory/LaurentKernelEstimate.lean` — the estimate for qₖ(u, y); H(u, ·) monogenic, vanishing at infinity
- `CliffordAnalysis/Polyaxial/SeparatelyMonogenicTaylor.lean` — DSS92 Theorem 3.3.2: the Taylor series f = ∑ P_{(k,l)} f of a separately monogenic function on a product of two balls, blocks of dimension ≥ 2, P_{(k,l)} f separately monogenic and homogeneous of degree (k, l), unique, uniformly convergent on closed sub-products [DSS92, II.3.3]
- `CliffordAnalysis/Polyaxial/SeparatelyMonogenicTaylorCoefficients.lean` — a separately monogenic bihomogeneous F is (k! l!)⁻¹ ∑ V_s(x₁) V_t(x₂) ∂^t∂^s F(0) in the products of the Fueter bases [DSS92, II.3.3, Theorem 3.3.1]
- `CliffordAnalysis/Polyaxial/SeparatelyMonogenicTaylorDerivatives.lean` — the Taylor series of a separately monogenic f on two balls with its coefficients: f(x) = ∑_(k,l) (k! l!)⁻¹ ∑ V_s(x₁) V_t(x₂) (∂^t∂^s f)(0) [DSS92, II.3.3, Theorem 3.3.2]
- `CliffordAnalysis/Polyaxial/SeparatelyMonogenicTaylorUniqueness.lean` — the coefficients of the Taylor series of a separately monogenic function on two balls are unique [DSS92, II.3.3, Theorem 3.3.2]
- `CliffordAnalysis/Polyaxial/SeparatelyMonogenicLaurent.lean` — the Laurent series f = ∑_{ε₁,ε₂} ∑_{(k,l)} T_{ε₁ε₂}(k, l) of a function separately monogenic for two actions on a product of two shells, blocks of dimension ≥ 2: the Cauchy formula on an annulus for W-valued functions, the outer kernel λₖ(x, y) = σ⁻¹ qₖ(y, x) and its monogenic flux, the terms separately monogenic and homogeneous of degree k or −(m + k) in each block, normally convergent on compact sets, independent of the radii and of the block order, unique [BP86, §3]
- `CliffordAnalysis/FunctionTheory/MonogenicFueterTaylor.lean` — the Taylor series f = ∑_k (1/k!) ∑_l V_l ∂_l f(0) of a monogenic function on a ball, with unique coefficients [DSS92, II.3.3, Theorem 3.3.2, one block]
- `CliffordAnalysis/Polyaxial/Block/BlockFueterExpansion.lean` — a separately monogenic polynomial in N blocks is (∏ k_j!)⁻¹ ∑ ∏_j V_{s_j}(x_j) a_s uniquely [DSS92, II.3.3, Theorem 3.3.1]
- `CliffordAnalysis/Polyaxial/NBlockSeparatelyMonogenicTaylor.lean` — the Taylor series f = ∑_(k) P_(k) f of a separately monogenic function on a product of N balls, uniformly on closed sub-products [DSS92, II.3.3, Theorem 3.3.2]
- `CliffordAnalysis/Polyaxial/NBlockSeparatelyMonogenicTaylorCoefficients.lean` — the N-block terms are separately monogenic and bihomogeneous, independent of the block order, unique, in the products of the Fueter bases [DSS92, II.3.3, Theorems 3.3.1–3.3.2]
- `CliffordAnalysis/Polyaxial/NBlockSeparatelyMonogenicTaylorDerivatives.lean` — the N-block Taylor series with its coefficients: f = ∑_(k) (∏ k_j!)⁻¹ ∑_s ∏_j V_{s_j}(x_j) a_s(f), uniquely [DSS92, II.3.3, Theorem 3.3.2]
- `CliffordAnalysis/Polyaxial/NBlockSeparatelyMonogenicCauchyProduct.lean` — Cauchy's formula on a product of N balls as one integral over the product of spheres [DSS92, II.3.2, Theorem 3.2.2]
- `CliffordAnalysis/Polyaxial/Block/BlockLeftAction.lean` — the block actions by left multiplication in Cl_{0,m}, so the Fueter products ι_0(V_{s_0}) ⋯ ι_{N−1}(V_{s_{N−1}}) are separately monogenic [DSS92, II.3.3, Theorem 3.3.1 (i)]
- `CliffordAnalysis/Polyaxial/Block/BlockCliffordBasis.lean` — in Cl_{0,m}, the V_(s) e_A span the inner separately spherical monogenics with unique symmetric coefficients, and f = ∑_k ∑_s ∑_A ((∏ k_j!)⁻¹ a_{s,A}(f)) V_(s) e_A [DSS92, II.3.3, Theorems 3.3.1–3.3.2]
- `CliffordAnalysis/Polyaxial/Block/BlockFueterMultisetBasis.lean` — the N-block basis V_(α) e_A indexed by tuples of multisets, of dimension 2^m ∏_j C(a_j+k_j−1, k_j) = ∏_j dim M⁺(a_j+1; k_j) [DSS92, II.3.3, Theorem 3.3.1 (ii)]
- `CliffordAnalysis/Polyaxial/Block/BlockFueterMultisetTaylor.lean` — the coefficients 1/α!: the number of words of a multiset α is k!/α!, so F(x) = ∑_(α) V_(α)(x) (1/α!) ∂^(α)F(0) uniquely, for one block and N blocks [DSS92, II.3.3.1 (ii)]
- `CliffordAnalysis/Polyaxial/Block/BlockFueterTwoBlocks.lean` — for two blocks the inner separately spherical monogenics of degree (k, l) have the dimension of M⁺_(k,l) [DSS92, II.4, Lemma 4.1]
- `CliffordAnalysis/Polyaxial/Block/BlockFueterTwoBlockIdentification.lean` — M⁺_(k,l) realized as the inner separately spherical monogenics of degree (k, l), a linear isomorphism, with the basis V_(α) e_A [DSS92, II.3.3.1; II.4]
- `CliffordAnalysis/Polyaxial/Block/BlockFueterPolynomialIdentification.lean` — the N-block space M⁺_(k) of separately monogenic Clifford polynomials, spanned by monomials of block degrees (k), isomorphic to the inner separately spherical monogenics of degree (k), with basis ∏ⱼ V_{α_j} e_A and dim M⁺_(k) = ∏ⱼ dim M⁺(a_j + 1; k_j); for two blocks it is M⁺_(k,l) [DSS92, II.3.3.1; II.4, Lemma 4.1]
- `CliffordAnalysis/Polyaxial/Block/BlockMonogenicDimension.lean` — Lemma 4.2 for N blocks as a count: dim M⁺(m; s) = ∑_{t≤s} ((N − 1) multichoose (s − t)) ∑_{|k|=t} dim M⁺_(k), by Vandermonde for N multiset numbers, and M⁺_(k) ⊆ M⁺(m; |k|) [DSS92, II.4, Lemmas 4.1–4.2]
- `CliffordAnalysis/Polyaxial/Block/BlockMonogenicSplitting.lean` — the splitting of M⁺(m; s) along the M⁺_(k) for N blocks: W_{s,(k)} = M⁺(m; s) ∩ D_(k), the Π_(k) preserve M⁺(m; s), M⁺(m; s) = ⊕_(k) W_{s,(k)}, W_{s,(k)} = 0 unless |k| ≤ s, W_{|k|,(k)} = M⁺_(k) [DSS92, II.4, (4.1)–(4.2)]
- `CliffordAnalysis/Polyaxial/Block/BlockMonogenicSplittingDimension.lean` — dim W_{s,(k)} = ((N − 1) multichoose (s − |k|)) dim M⁺_(k) for |k| ≤ s, by rank–nullity for ∂ₓ on the degree parts of D_(k) and the global count; for N = 2 the N-block count is the two-block count [DSS92, II.4, (4.1)–(4.2), Lemma 4.2]
- `CliffordAnalysis/Polyaxial/Block/BlockSplittingJacobi.lean` — for two blocks the Jacobi factors give the splitting: S_{s,k,l} M⁺_(k,l) = W_{s,(k,l)} for k + l ≤ s [DSS92, II.4, (4.1)–(4.2), Lemmas 4.3–4.4, Theorem 4.5]
- `CliffordAnalysis/Polyaxial/Block/BlockRadialFactors.lean` — the radial factors for N blocks: ∂ₓ(R_v P) = R_{Dv} P for an explicit scalar matrix D, and for bases of ker D and of M⁺_(k) the products R_v P form a basis of W_{|k|+c,(k)} [DSS92, II.4, (4.1)–(4.2), Lemma 4.3]
- `CliffordAnalysis/Polyaxial/Block/BlockRadialFactorsJacobi.lean` — M⁺_(k) ≠ 0 when every block of dimension one has degree 0, so dim R_c = (N − 1) multichoose c; monogenic radial combinations have radial factors as coefficients; the two-block pieces as polyaxial Fischer pieces [DSS92, II.4, (4.1), Lemmas 4.3–4.4]
- `CliffordAnalysis/Polyaxial/Block/BlockJacobiRadialFactor.lean` — for two blocks the Jacobi factor is a radial combination, S_{k+l+c,k,l} = R_v with the explicit Jacobi coefficient vector v of Lemma 4.4, a nonzero radial factor [DSS92, II.4, Lemma 4.4, (4.1)]
- `CliffordAnalysis/Polyaxial/Block/BlockJacobiIteration.lean` — the iteration step for N blocks: for ℝ^m = ℝ^{m₀} × ℝ^{m − m₀}, x_j, x and the two-block Jacobi factor preserve D_(k), and the Jacobi factor of a radial combination R_v P supported on x₀ = 0 lies in W_{s,(k)} [DSS92, II.4, (4.1)–(4.2), Lemmas 4.3–4.4]
- `CliffordAnalysis/Polyaxial/Block/BlockRadialCompat.lean` — radial operators L(R_u P) = R_{L_v u} P, closed under composition and sums; x_j, x_S, x_T, r², and the Jacobi factor are radial, so S(R_v P) = R_w P with w a radial factor [DSS92, II.4, (4.1)–(4.2), Lemma 4.4]
- `CliffordAnalysis/Polyaxial/Block/BlockRadialSlice.lean` — a radial factor is determined by its slice x₀ = 0, and the radial factors supported there are those of the tail, so the slice is a linear isomorphism of ker D onto the coefficient vectors of codegree c, an explicit basis [DSS92, II.4, (4.1)–(4.2), Lemma 4.3]
- `CliffordAnalysis/Polyaxial/Block/BlockIteratedRadialBasis.lean` — the iterated Jacobi factors give a basis of the radial factors of N blocks: (u_t)_{t≤c} ↦ ∑_t w(u_t) is an isomorphism from the radial factors of the tail of codegrees t ≤ c [DSS92, II.4, (4.1)–(4.2), Lemmas 4.3–4.4, Theorem 4.5]
- `CliffordAnalysis/FunctionTheory/OuterBasis.lean` — outer spherical monogenics spanned by derivatives of the Cauchy kernel
- `CliffordAnalysis/FunctionTheory/RungeAnnihilatorComponents.lean` — the necessity of Lemma 18.19 on ω: a density annihilating the functions monogenic off K and vanishing at infinity has g ⋆ E = 0 on every component of ω ⊇ K meeting K [BDS82, 18.19–18.20]
- `CliffordAnalysis/FunctionTheory/InnerFlux.lean` — Taylor coefficients of inner spherical monogenics as fluxes against ∂ᵢE
- `CliffordAnalysis/FunctionTheory/TaylorCoefficientFlux.lean` — D^k f(x₀) as the flux of D^kK, every order; the orthogonality relations (12.2)–(12.3) [BDS82, 12.1.2]
- `CliffordAnalysis/FunctionTheory/OuterTermFlux.lean` — the outer terms Q_k f as fluxes against the k-th term of E(x − y), their Cauchy estimate (12.6) and the orthogonality relation [BDS82, 12.1.4]
- `CliffordAnalysis/FunctionTheory/CauchyKernelPartialHarmonic.lean` — ∂ᵢE = −(n − 2)⁻¹ D(Hᵢ/|x|^{n+2k−2}) = H_{k+1}/|x|^{n+2k} with Hᵢ, H_{k+1} harmonic; −σ⁻¹ ∫ qₜ dσ V = δₜₗ V [BDS82, 11.4.4, 11.5.3]
- `CliffordAnalysis/FunctionTheory/Runge.lean` — Runge's theorem: monogenic polynomials near a compact set with connected complement; with poles in the bounded components; on open sets
- `CliffordAnalysis/AnalyticFunctional/AnalyticFunctionalsZero.lean` — the indicatrices of the zero functional: ∫ u D(φf) = 0 on M(Ω) iff u vanishes off a compact K' ⊆ Ω [BDS82, 22.10]
- `CliffordAnalysis/FunctionTheory/HartogsRosenthal.lean` — the Hartogs–Rosenthal theorem: on a null compact set every continuous function is a limit of monogenic polynomials
- `CliffordAnalysis/FunctionTheory/CKPrimitive.lean` — monogenic primitives in `x₀` on domains normal in `x₀`; harmonic = monogenic + conjugate-monogenic
- `CliffordAnalysis/Hardy/BoundaryValuePrimitives.lean` — iterated primitives f = ∂₀ˡF = (−D_x)ˡF; D̄[f(x₀, x) − f(−x₀, x)] = 2∂₀f [BDS82, 26.2, 26.6, 26.8]
- `CliffordAnalysis/Hardy/BoundaryValueContinuity.lean` — 26.2 (iii) ⇒ (i): x₀ᵏ|f| ≤ C makes a monogenic primitive of order 2k + 1 continuous up to x₀ = 0 [BDS82, 26.2]
- `CliffordAnalysis/Hardy/ReflectedDifferenceGrowth.lean` — 26.6 in growth form: x₀ᵏ|f(x₀, x) − f(−x₀, x)| ≤ C gives x₀^{k+1}|f(±x₀, x)| ≤ C′ [BDS82, 26.6]
- `CliffordAnalysis/Hardy/BoundaryValueTempered.lean` — 26.8 for Ω̃ = ℝ^{n+1}: x₀ᵏ|f| ≤ C(1 + |x|)^p gives a primitive continuous up to x₀ = 0 with polynomial growth [BDS82, 26.8]
- `CliffordAnalysis/GeneralizedPower/FueterSceGeneralizedCK.lean` — the Fueter–Sce map is γ_m GCK[f⁽ⁿ⁻¹⁾], n = 2m + 1, for intrinsic holomorphic f, and (2m)!! GCK[lim_{r→0} ((1/r)∂_r)ᵐ Re f(x₀ + ir)], ((1/r)∂_r)ʲ Re f(x₀ + ir) = 2ʲ ∂_sʲ a(x₀, r²) [DDG23, Theorem 4.2]
- `CliffordAnalysis/GeneralizedPower/GeneralizedCKAppell.lean` — the Appell property of the generalized CK extension, ∂₀ GCK[f₀] = ½(∂₀ − D) GCK[f₀] = GCK[f₀′]
- `CliffordAnalysis/GeneralizedPower/FueterSceGlobal.lean` — the Fueter–Sce identities on powers and I[∂₀ʲ E] = ∏(−n − i) Q_j on all of ℝⁿ⁺¹ or ℝⁿ⁺¹ ∖ {0}, by the identity theorem; ∂₀ preserves monogenicity [DDG23, Theorem 4.4, (4.4)]
- `CliffordAnalysis/GeneralizedPower/GeneralizedCKMonomialPlaneWave.lean` — the plane wave decomposition of ∂₀ʲ (x̄/|x|ⁿ⁺¹), ∏_{i<j}(−n − i) ∫ (x₀ + ⟨x, ω⟩ω)^{−n−j} dσ(ω) = sgn(x₀)ⁿ⁺¹ σ ∂₀ʲ E [DDG23, Remark 5.5]
- `CliffordAnalysis/GeneralizedPower/FueterScePositivePower.lean` — the Fueter–Sce map on nonnegative powers, Δᵐ[(x₀ + x)^ℓ] = γ_m ∏_{i<2m}(ℓ − i) Q_{ℓ−2m}, zero for ℓ ≤ n − 2, and GCK[x₀ᵏ] = Q_k [DDG23, Theorem 4.4]
- `CliffordAnalysis/GeneralizedPower/FueterSceQianGeneralizedCK.lean` — the Fueter–Sce–Qian map for every n from its values on powers, τₙ[xˡ] = λₙ/(n−1)! GCK[∂₀^{n−1} x₀ˡ] on Laurent polynomials, and the monogenic monomials as GCK extensions [DDG23, Theorem 4.7]
- `CliffordAnalysis/GeneralizedPower/FueterSceQianLaurent.lean` — Theorem 4.7 on Laurent series: τₙ[f] = ∑ a_ℓ τₙ[xˡ] = λₙ/(n−1)! GCK[∂^{n−1} f] near every axis point of an annulus of absolute convergence [DDG23, Theorem 4.7]; τₙ[x^{n−1+k}] = λₙ/(n−1)! (n−1+k)!/k! Q_k off the origin, every n [DDG23, Corollary 4.9]
- `CliffordAnalysis/GeneralizedPower/FueterSceQianHolomorphic.lean` — Theorem 4.7 for every intrinsic holomorphic function, through the source's translation step: τₙ[f] = λₙ/(n−1)! GCK[∂^{n−1} f] near every axis point of the domain [DDG23, Theorem 4.7]
- `CliffordAnalysis/GeneralizedPower/SliceMonogenic.lean` — slice monogenic functions on axially symmetric slice domains: the representation formula f(u + vω) = α(u, v) + ωβ(u, v), the slice extension of intrinsic holomorphic functions, SM(Ω_D) ≅ H(D) ⊗ Cl_{0,n} and S = S_C ∘ C [DDG23, Theorems 2.4, 2.6]
- `CliffordAnalysis/GeneralizedPower/SliceFueterSce.lean` — the Fueter–Sce map on slice monogenic functions, n = 2m + 1: Δᵐ maps SM(Ω_D) into the axial monogenic functions on Ω_D, Δᵐ f = ∑_A (a_A + x b_A) e_A [DDG23, p. 8, Theorems 2.6, 3.3]
- `CliffordAnalysis/GeneralizedPower/SliceRadon.lean` — the dual Radon transform Ř[f](x₀ + x) = ∫ f(x₀ + ⟨x, ω⟩ω) dσ(ω) maps slice monogenic functions to monogenic ones, and GCK = Ř ∘ S near the axis; slice monogenic functions are smooth [DDG23, Definition 5.1, Theorem 5.2, (5.1)]
- `CliffordAnalysis/GeneralizedPower/SliceFueterSceGeneralizedCK.lean` — the commutative diagram (4.2) for slice monogenic functions, n = 2m + 1: Δᵐ f = γ_m GCK[f₀⁽²ᵐ⁾] near the axis, f₀ = f|_ℝ Clifford-valued; GCK[f₀ u] = GCK[f₀] u for units u [DDG23, Theorem 4.2, (4.2)]
- `CliffordAnalysis/GeneralizedPower/SegalBargmannFueterSce.lean` — the coherent state transforms: U_s f ∈ L²(dvₙ) and U_s an isometry for dvₙ, a unitary isomorphism of L² onto H_s, the slice functions of intrinsic entire functions in L²(dvₙ), and the isometry, Ř an isomorphism of H_s onto H_a = Ř(H_s), whose elements are monogenic, with U_a = Ř ∘ U_s unitary for the inner product induced by Ř, Ř ∘ U_s = σ GCK ∘ e^{Δ/2} and τₙ ∘ S ∘ e^{Δ/2} = γ_m GCK ∘ ∂^{2m} ∘ e^{Δ/2} for Clifford-valued f = ∑_A F_A e_A [DDG23, Theorems 6.3, 6.5, 6.7]; the Fueter–Sce–Qian coherent state transform, n = 2m + 1: τₙ ∘ S ∘ e^{Δ/2} f is monogenic on ℝⁿ⁺¹ and equals γ_m GCK[∂^{2m} e^{Δ/2} f] = γ_m GCK[e^{Δ/2} f⁽²ᵐ⁾] near the axis, and in every dimension τₙ ∘ S ∘ e^{Δ/2} = γₙ Ř ∘ U_s ∘ ∂^{n−1} on W^{n−1,2} [DDG23, Theorem 6.7]
- `CliffordAnalysis/GeneralizedPower/SliceBargmannBasis.lean` — a Hilbert basis of H_s: the images under U_s of the normalized Hermite functions, the weighted slice extensions S_C[z^k e^{−z²/4}] up to positive constants [DDG23, Theorem 6.3]; Ř U_s h_k = σ GCK[2^{−1/2} x₀^k e^{−x₀²/4}] [DDG23, Theorem 6.5]; U_s[−f″ + y² f] = (2q ∂₀ + q² + 1) U_s[f], q = x₀ + x
- `CliffordAnalysis/GeneralizedPower/Derivative.lean` — ∂₀ of the generalized powers, ∂₀CK(|x|^α P_k) = −α CK(x|x|^{α−2} P_k), ∂₀CK(x|x|^β P_k) = (n + 2k + β) CK(|x|^β P_k) [DSS92, III.2.3, Remarks 2.3.2 (6)]
- `CliffordAnalysis/GeneralizedPower/Kelvin.lean` — the inversion J f(x) = x̄/|x|ⁿ⁺¹ f(−x̄/|x|²) of the generalized powers, J[CK(|x|^α P_k)] = −CK(x|x|^{−n−1−α−2k} P_k) [DSS92, III.2.3, Remarks 2.3.2 (3)]
- `CliffordAnalysis/GeneralizedPower/GeneralizedCKKelvin.lean` — the Kelvin inversion keeps the axial form; I GCK[f₀] = GCK[sgn(x₀)ⁿ⁺¹ x₀⁻ⁿ f₀(1/x₀)] and I[∂₀ʲ (x̄/|x|ⁿ⁺¹)] = ∏_{i<j}(−n − i) GCK[x₀ʲ] [DDG23, Lemma 4.5, Proposition 4.6 (4.4)]
- `CliffordAnalysis/GeneralizedPower/Integral.lean` — ∫₀^∞ tᵅ E_k(x₀ + t, x) dt monogenic off the half line, = σ(α+1) CK(|x|^{α+1−n−2k} P_k) − σ(α) CK(x|x|^{α−n−2k} P_k) on {|x₀| < |x|} [DSS92, III.3.2]; ∂₀Λ_α = −αΛ_{α−1}; Beta integrals, Weierstrass
- `CliffordAnalysis/GeneralizedTaylor/LaurentCoefficient.lean` — the generalized Laurent coefficient of Eₖ on an axis: ρ^{k+n−1} ∫ φ Eₖ(·, ρξ) → −c_{n,k} φ(0) ξ Pₖ(ξ) [DSS92, II.5.4]
- `CliffordAnalysis/GeneralizedTaylor/LaurentCoefficientLimit.lean` — the generalized Laurent coefficient for general f: Theorem 5.4.2 at the level of pairings, by Banach–Steinhaus [DSS92, II.5.4]
- `CliffordAnalysis/GeneralizedTaylor/CauchyTransform.lean` — the Cauchy transform of order k, C_k(F)(x₀, x) = ∫_a^b F(s) E_k(x₀ − s, x) ds: monogenic off [a, b] × {0}, vanishing at infinity, with generalized Laurent coefficient c_{n,k} F ⊗ P_k, and F ↦ C_k(F) injective [DSS92, II.5.4, Theorem 5.4.4]
- `CliffordAnalysis/GeneralizedTaylor/CauchyTransformParts.lean` — the two parts C¹, C² of C_k(F) on spheres and their weak limits, the hypotheses of Theorem 5.4.2 with f¹ = 0, f² = c_{n,k} F ⊗ P_k [DSS92, II.5.4, Theorems 5.4.2, 5.4.4]
- `CliffordAnalysis/GeneralizedTaylor/LaurentOrder.lean` — generalized Laurent functions of order k: restrictions to the spheres about the axis in M⁺(n,k) ⊕ ξM⁺(n,k); the sum over the orders is direct, C_k(F) has order k, and finite sums of Cauchy transforms have a unique decomposition into orders [DSS92, II.5.3.2, Definition 5.3.3, Theorem 5.3.4]
- `CliffordAnalysis/GeneralizedTaylor/LaurentCoefficientSum.lean` — Theorem 5.4.5 for finite sums of Cauchy transforms: f = ∑_α C_k^{P_α}(F_α) has order k and generalized Laurent coefficient c_{n,k} ∑_α F_α ⊗ P_α [DSS92, II.5.4, Theorem 5.4.5]
- `CliffordAnalysis/GeneralizedTaylor/TubeCauchy.lean` — Cauchy's theorem on tubes about the axis for g right and f left monogenic: the flux ∫_{∂V} g dσ f independent of the radius and the caps, the caps negligible [DSS92, II.5.4, II.0.2.2]
- `CliffordAnalysis/GeneralizedTaylor/CKOrderTest.lean` — ψ = T_k⁻¹(φ) for polynomial φ: GCK_k[φP_k] = ∑ φ⁽ʲ⁾/Π_j xʲP_k monogenic, its reverse right monogenic, and (5.5)–(5.6) uniformly [DSS92, II.5.4]
- `CliffordAnalysis/GeneralizedTaylor/LaurentCoefficientTube.lean` — Theorem 5.4.2 through the tubes: under the weak limits of ρ^{n+k}f^i_ρ, the tube flux ∫_{∂V} ψ dσ f is T²(φ), φ a polynomial [DSS92, II.5.4]
- `CliffordAnalysis/GeneralizedTaylor/LaurentCoefficientContinuous.lean` — Theorem 5.4.2 for continuous test functions: T² the unique continuous extension of the tube flux from the polynomials [DSS92, II.5.4]
- `CliffordAnalysis/GeneralizedTaylor/CKOrderEntire.lean` — |GCK_k[x₀ᵐP_k]| ≤ |P_k(x)|(|x₀| + ‖𝕄‖|x|)ᵐ; GCK_k[φP_k] for entire φ converges locally uniformly and is monogenic, ψ = T_k⁻¹(φ) right monogenic [DSS92, II.5.1, II.5.4]
- `CliffordAnalysis/GeneralizedTaylor/CKOrderAnalytic.lean` — GCK_k[φP_k] for φ a power series about t₀ of radius r: monogenic on |x₀ − t₀| + ‖𝕄‖|x| < r [DSS92, II.5.1, II.5.4]
- `CliffordAnalysis/GeneralizedTaylor/LaurentCoefficientEntire.lean` — the tube flux continuous in the test function; the Taylor polynomials of φ [DSS92, II.5.4]
- `CliffordAnalysis/GeneralizedTaylor/LaurentCoefficientAnalytic.lean` — Theorem 5.4.2 for analytic φ with one centre, the closed tube inside the region, and for entire φ [DSS92, II.5.4]
- `CliffordAnalysis/GeneralizedTaylor/CKOrderSeries.lean` — the centre-free extension ∑_j φ⁽ʲ⁾(x₀)/Π_j xʲP_k, equal to each centre's series on its region, right monogenic on their union [DSS92, II.5.4]
- `CliffordAnalysis/GeneralizedTaylor/LaurentCoefficientSeries.lean` — Theorem 5.4.2 for φ analytic about finitely many centres whose regions cover the tube [DSS92, II.5.4]
- `CliffordAnalysis/GeneralizedPower/IntegralContinuation.lean` — the continuation of Λ_α in α by the recursion (3.5), (3.7) for every α ∉ −ℕ, and the residues giving the generalized powers [DSS92, III.3.2]
- `CliffordAnalysis/GeneralizedPower/IntegralPoles.lean` — holomorphy in complex α and first-order poles of σ(α) = Γ((α+1)/2)Γ(a − (α+1)/2)/(2Γ(a)) and of the coefficients of Λ_α [DSS92, III.3.2]
- `CliffordAnalysis/GeneralizedPower/RieszKernelPoleValues.lean` — the Riesz kernel R^{(α)} = S(α) − V(α)x through its singularities in α: at every pole the coefficient minus its polar part tends to its circle average, the source's z⁰-coefficient value [DSS92, III.5.3]
- `CliffordAnalysis/GeneralizedPower/IntegralInversion.lean` — ∫₀^∞ tᵅ E_k(x₀ − t, x) dt = −σ(α+1) CK(|x|^{α+1−n−2k} P_k) − σ(α) CK(x|x|^{α−n−2k} P_k) on {|x₀| < |x|}, and the inversion J exchanges the two half-line integrals, Λ⁻_{n−2+2k−α} = JΛ_α [DSS92, III.3.2, p. 336]; parity of the generalized powers, σ symmetric
- `CliffordAnalysis/GeneralizedPower/Continuation.lean` — the generalized powers as Cauchy type integrals, CK(|x|^{β+1−n−2k} P_k) = (Λ⁺_β − Λ⁻_β)/(2σ(β+1)), CK(x|x|^{β−n−2k} P_k) = −(Λ⁺_β + Λ⁻_β)/(2σ(β)), and their monogenic continuation to {x ≠ 0} [DSS92, III.3.2]
- `CliffordAnalysis/GeneralizedPower/ContinuationHomogeneous.lean` — the continuations of the generalized powers to {x ≠ 0} are homogeneous: G(tx) = t^{γ+k} G(x), resp. t^{β+k+1} G(x), t > 0, n ≥ 2, by the dilation and uniqueness [DSS92, III.2.3, Remarks 2.3.2 (2)]
- `CliffordAnalysis/GeneralizedPower/ContinuationDerivative.lean` — the derivatives of the continuations to {x ≠ 0}: ∂₀ G_I^α = −α G_O^{α−2}, ∂₀ G_O^β = (n + 2k + β) G_I^β, n ≥ 2 [DSS92, III.2.3, Remarks 2.3.2 (6)]
- `CliffordAnalysis/GeneralizedPower/ContinuationKelvin.lean` — the inversion of the continuations to {x ≠ 0}: J G_I^α = −G_O^{−n−1−α−2k}, J G_O^β = G_I^{−n−1−β−2k}, n ≥ 2 [DSS92, III.2.3, (2.11)]
- `CliffordAnalysis/GeneralizedPower/OuterSpherical.lean` — the powers of degree −n − s off the origin: CK(x|x|^{−n−1−2l−2k} P_k) = −J[(−1)ˡ CK(x^{2l} P_k)], CK(|x|^{−n−1−2l−2k} P_k) = J[(−1)ˡ CK(x^{2l+1} P_k)], monogenic on ℝ^{n+1} ∖ {0}, n ≥ 2 [DSS92, III.2.3, Remarks 2.3.2 (5)]
- `CliffordAnalysis/FunctionTheory/OuterMonogenicCK.lean` — the outer spherical monogenics of the CK model: for n ≥ 2 a solution of (∂₀ + D)F = 0 on ℝ^{n+1} ∖ {0}, homogeneous of degree −n − s, is ∑_j I[CK(x^j M_{s−j})], the pieces being generalized powers of degree −n − s on |x₀| < |x|, and one homogeneous of degree s ∈ ℕ is ∑_j CK(x^j M_{s−j}); through a removable singularity, Painlevé and Liouville [DSS92, III.2.3, Remarks 2.3.2 (5)]
- `CliffordAnalysis/GeneralizedPower/CauchyTypeIntegral.lean` — the Cauchy type integrals ∫₀ᴿ f(t) E_k(x₀ ± t, x) dt are monogenic off the segment of the axis, with ±∂₀ and D of them through f′ and the boundary terms, (3.2), and the generalized logarithm [DSS92, III.3.1]; integrals of shifts of a monogenic function are monogenic
- `CliffordAnalysis/GeneralizedPower/CauchyTypeIntegralAxial.lean` — (3.1) and (3.3): the Cauchy type integral ∫₀ᴿ f(t)E_k(x₀ + εt, x) dt is (A_kf + ωB_kf)ρᵏP_k(ω) off the axis, with the relations (3.3) between A_k, B_k and f' [DSS92, III.3.1, (3.1)–(3.3)]
- `CliffordAnalysis/GeneralizedTaylor/CauchyKernel.lean` — the generalized Cauchy kernels E_k(x) = x̄ P_k(x)/|x|^{n+1+2k} = (−1)ᵏ I[P_k], monogenic off the origin, homogeneous of degree −(n + k) [DSS92, III.3.1]
- `CliffordAnalysis/FunctionTheory/CKInversion.lean` — the Kelvin inversion I f(x) = x̄/|x|ⁿ⁺¹ f(x̄/|x|²) preserves monogenicity of ∂₀ + D, proved directly [DDG23, (3.2), Lemma 4.5 i)]
- `CliffordAnalysis/GeneralizedPower/FueterSceNegativePower.lean` — the Fueter–Sce map on negative powers, Δᵐ[(x₀ + x)^{−(j+1)}] = (−4)ᵐ (m!)² (−1)ʲ/j! ∂₀ʲ (x̄/|x|ⁿ⁺¹), n = 2m + 1 [DDG23, Theorem 4.4]
- `CliffordAnalysis/GeneralizedPower/FueterSceQianFourier.lean` — the Fueter–Sce–Qian map on negative powers through the Fourier multiplier (2π|ξ|)^{n−1}, every n, even n included [DDG23, Theorem 4.4, ℓ = −k]: x^{−1} = x̄/|x|² and ∂₀ x^{−j} = −j x^{−j−1}, the slice power (x₀ + x)^{−(j+1)} equal to (x̄/|x|²)^{j+1} off 0, ℝ^{n+1} as the inner product space WithLp 2 (ℝ × ℝⁿ), the coordinates of x^{−(j+1)} as (−1)^j/j! ∂₀^j(⟨x, m_S⟩/|x|²); so the Fourier transform of [(x₀ + x)^{−k}]_S and F⁻¹[(2π|ξ|)^{n−1} F[[(x₀ + x)^{−k}]_S]] = λₙ ((−1)^{k−1}/(k−1)!) ∂₀^{k−1}(⟨x, m_S⟩/|x|^{n+1}) off the origin, the S-th coordinate of P^{(−k)}, 1 ≤ k ≤ n; for every k as distributions, x^{−k} and P^{(−k)} being the distributional derivatives ((−1)^{k−1}/(k−1)!) ∂₀^{k−1} of x^{−1} and P^{(−1)}
- `CliffordAnalysis/Transform/Radon.lean` — the generalized Radon transform 𝒫φ = ∫ P(x, t) φ(t) dt of a density: monogenic off x₀ = 0 and in ∑ |xⱼ|Rⱼ < 1, = ∑ₖ ∫ p(x, t)ᵏ φ(t) dt in |x₀||R| + ∑ |xⱼ|Rⱼ < 1 [BDS82, 33.10–33.11]
- `CliffordAnalysis/Transform/RadonDomains.lean` — the generalized Radon transform of a density supported in ∑ Rⱼ|tⱼ| ≤ 1, resp. |t| ≤ R, is monogenic on Π̃(R), resp. Π*(R), with an absolutely convergent series [BDS82, 33.12]
- `CliffordAnalysis/Transform/HyperplaneRadonHilbert.lean` — [BDKD07, §§5–6]: the Radon transform of Clifford-valued functions in coordinates, (5.1); for `f` with Schwartz coordinates whose Fourier transforms have compact support off the origin, `R[𝓗f](n, s) = i n 𝓗_{u→s}[R[f](n, u)](s)` (Proposition 5.3), the Radon transforms of `T`, `U`, `V`, `W_{−m−p,p} ∗ f` by the parity of `p` (Proposition 5.4) and `R[𝓗_p f] = i n P_p(n)∂ₛᵖ𝓗_{u→s}[R[f]]` (Proposition 5.5); `R[H](n, u) = n̄(1/π)(1/u)` and its principal value, (5.6)–(5.8); Example 6.1, `𝓗[exp(2πi⟨a, x⟩)] = i(a/|a|)exp(2πi⟨a, x⟩)` against test functions
- `CliffordAnalysis/Hardy/CauchyTransformJump.lean` — the jump constant c_n = ∫ 2 (1 + |z|²)^{−(n+1)/2} dz = ω_{n+1}, the area of Sⁿ, so ω_{n+1}⁻¹ T̂ jumps by φ [BDS82, 27.7]; Gamma integral and Gaussian
- `CliffordAnalysis/Hardy/CauchyTransformCharacterization.lean` — a function monogenic off a compact set of x₀ = 0, vanishing at infinity, is determined by its jump [BDS82, 27.4, 27.8–27.9]
- `CliffordAnalysis/Hardy/CauchyTransformBoundaryValues.lean` — boundary values of the Cauchy transform of a Hölder density: one-sided limits ±(ω/2)u − S, f = ω⁻¹T̂(BV f), BV f = BV g iff f − g extends, growth [BDS82, 27.4, 27.8–27.9]
- `CliffordAnalysis/Hardy/CauchyTransform.lean` — the Cauchy transform ∫ E(x − u) φ(u) du of a density on x₀ = 0: monogenic off the support, vanishing at infinity, with jump c_n φ across x₀ = 0 [BDS82, 27.6–27.7]
- `CliffordAnalysis/Transform/LaplaceOrientation.lean` — the orientation operators P± = ½(1 ∓ Ω), Ωφ(t) = |t|⁻¹ ∑ tⱼ φ(S₁⋯Sⱼ₋₁t), Ω² = 1; L₊P₊ = L₊, L₋P₊ = 0, L₊φ = F(P₊φ), L₋φ = −F(P₋φ) [BDS82, 31.16]
- `CliffordAnalysis/Transform/Laplace.lean` — the generalized Laplace transform L±φ(x) = ∫ E₂,₁(t, x) φ(t) dt, entire, Fφ = L₊φ − L₋φ, decaying like e^{−R|x₀|} [BDS82, 31.2–31.4]; integrals of monogenic kernels
- `CliffordAnalysis/Transform/LaplaceEstimates.lean` — |x^β ∂^α L±φ| ≤ C e^{(ε−R)|x₀|}, the boundary values in S with jump Fφ, and 31.5 on the Fourier side [BDS82, 31.3–31.5]
- `CliffordAnalysis/Transform/LaplaceConverse.lean` — Lemma 31.5: f monogenic off x₀ = 0 with e^{(ε−R)|x₀|} bounds is L±u, u vanishing on B̄(0, R) [BDS82, 31.5]
- `CliffordAnalysis/Transform/LaplaceConverseSchwartz.lean` — the u of Lemma 31.5 is rapidly decreasing and u = F⁻¹[f(·+0) − f(·−0)] [BDS82, 31.5]
- `CliffordAnalysis/Transform/LaplaceBoundaryValues.lean` — L±u of functions: the bound, the jump Fu, uniqueness, the split transform L±u₁ ± ½Fu₂ [BDS82, 31.9–31.13]
- `CliffordAnalysis/Transform/LaplaceSplitConverse.lean` — the split transform satisfies (31.2); h with its jump is it plus an entire function [BDS82, 31.13]
- `CliffordAnalysis/Transform/LaplaceModules.lean` — the cut-off α_ε, the ε-independence of L±, the modules M_(r),R,k,s ⊇ Ψ_(r),k,R and ker BV = Ψ [BDS82, 31.7–31.8, 31.14–31.15]
- `CliffordAnalysis/Transform/LaplaceDistribution.lean` — the Laplace transform LT(x) = T(α E_{1,2}(·, x)) of tempered T on x₀ ≠ 0, with weighted estimates of the first x-derivatives of α E₂: weighted estimates of the cut-off kernel (31.7), the bound of Theorem 31.9 and the independence of the cut-off (31.8) [BDS82, 31.6–31.9]
- `CliffordAnalysis/Transform/LaplaceDistributionMonogenic.lean` — BDS82 31.8: the Laplace transform of a tempered distribution is left monogenic on x₀ > 0 and on x₀ < 0, by differentiation and continuity under a tempered functional [BDS82, 31.8]
- `CliffordAnalysis/Transform/LaplaceDistributionSplit.lean` — BDS82 31.13: for tempered T split by a cut-off, LT = LT₁ ± ½FT₂ is left monogenic off x₀ = 0 with the estimate (31.2) [BDS82, 31.13]
- `CliffordAnalysis/Transform/LaplaceDistributionOrientation.lean` — BDS82 31.16: the orientation projections P±T, L(P₊T) = LT and L(P₋T) = 0 on x₀ > 0 and the reverse on x₀ < 0, LT = L₊T + L₋T [BDS82, 31.16]
- `CliffordAnalysis/Transform/TemperedFunctionalIntegral.lean` — BDS82 31.11, the Fubini step: a tempered functional extends by Hahn–Banach to weighted jets, so T(∫φG(x, ·)dx) = ∫φT(G(x, ·))dx and ∫φ LT = ⟨T, α∫φE₂⟩ [BDS82, 31.11]
- `CliffordAnalysis/Transform/LaplaceDistributionBoundary.lean` — BDS82 31.11 tested against φ: ∫φ[LT(y, ·) − LT(−y, ·)] → ⟨T, φF⟩ = ⟨FT, φ⟩ as y → 0+, i.e. BV LT = FT [BDS82, 31.11]
- `CliffordAnalysis/Transform/LaplaceDistributionOneSided.lean` — BDS82 31.10: the one-sided limits ∫φ LT(±y, ·) → ±⟨T, αP±φF⟩ with the orientation projections [BDS82, 31.10]
- `CliffordAnalysis/Transform/LaplaceDistributionUniqueness.lean` — the uniqueness of BDS82 31.12: T tempered of finite order, vanishing in B̊(0, R), left A-linear, with LT = 0 is zero on S; test functions dense in S [BDS82, 31.12]
- `CliffordAnalysis/Transform/FourierDistributionIntegral.lean` — BDS82 30.16 for T of finite order with compact support: ∫φ(x) FT(x₀, x) dx = ⟨T_t, ∫φ(x) E(t, (x₀, x)) dx⟩, and ∫φ T̃ = ⟨T, φF⟩ [BDS82, 30.16]
- `CliffordAnalysis/Transform/LaplaceDistributionSplitBoundary.lean` — BDS82 31.13 tested against φ: the jump of the split transform LT₁ ± ½FT₂ tends to ⟨T, φF⟩, BV LT = FT without support condition [BDS82, 31.13]
- `CliffordAnalysis/Transform/TemperedFunctional.lean` — tempered Clifford functionals ‖Tw‖ ≤ Cp_k(w) on S: ∂^αg with g continuous of slow growth is one (the converse of 5.4); ⟨DT, w⟩ = −⟨T, wD⟩ tempered with T [BDS82, 5.2–5.4, 17.4.1]
- `CliffordAnalysis/Transform/TemperedDiracSolvability.lean` — integration by parts on ℝ^{n+1} by Stokes on cubes; BDS82 19.5 on tempered functionals: D(∂^α f) = ∂^α g with ∂^α f tempered, for g C¹ of slow growth [BDS82, 19.5]
- `CliffordAnalysis/Spherical/CliffordFourierTransform.lean` — [BDeSS05b, §§3–5]: the operator exponentials on `L²` as multipliers of the Clifford–Hermite Hilbert sum and on its span `𝒟` as power series; `𝓕 = exp(−iπ/2 𝓗)` (5), the Clifford–Fourier transforms `𝓕_{𝓗^±} = exp(−iπ/2 𝓗^±)` (Definition 1), Proposition 2, Corollary 1, `𝓕_{𝓗^±} = exp(∓iπ/2(Γ − m/2))𝓕` (6), `𝓕_{𝓗⁺}𝓕_{𝓗⁻} = 𝓕²`, the inverses and the diagram; Proposition 3 (right multiplication, dilation, the powers of `x` and `∂`, `∂ ∓ x`) and Proposition 4 for radial functions and on `δ` and `1`
- `CliffordAnalysis/Transform/PlaneCliffordFourier.lean` — [BDeSS06, §§3–7]: the idempotents `P^± = ½(1 ± ie₁₂)` (Lemma 4.1), `Γ = −e₁₂L₁₂` in the plane, `exp(−itΓ) = P⁺R_t + P⁻R_{−t}` on `L²(ℝ²; ℂ₂)`, the two-dimensional Clifford–Fourier transforms `𝓕_{𝓗^±} = exp(∓iπ/2 Γ)𝓕` and the kernel `exp(±(y ∧ x))` of the `L²` operators of [BDeSS05b] (Lemma 4.3); the integral transform on `L¹` with (4)–(5), continuity, Riemann–Lebesgue, the convolution theorems, on `𝓢(ℝ²; ℂ₂)` and on `L²` with unitarity and the adjoint (Propositions 5.1–5.4, Theorems 5.1–5.4), the box function (6), vector fields (§6) and the Clifford–Gabor filters (Proposition 7.1); `(𝓕_{𝓗^±}f)† ≠ 𝓕_{𝓗^∓}[f†]` in general
- `CliffordAnalysis/Transform/PlaneCliffordFourierSeminorm.lean` — [BDeSS06, Theorem 5.2, (3)]: the seminorms `p*_{ℓ,k}` and `p_{ℓ,k}` of `𝓢(ℝ²; ℂ₂)`, each system generating its topology, the intertwining `y_j𝓕 = ±e₁₂𝓕∂`, `∂𝓕 = ±e₁₂𝓕x`, and the bound (3) `p*_{ℓ,k}(𝓕_{𝓗^±}φ) ≤ C p_{ℓ+2,k}(φ)`
- `CliffordAnalysis/Transform/CliffordHermiteMonogenicOperators.lean` — [BDeSS06b, §§3–4]: the span `𝓜 = ⨁ 𝓜_{s,k}` of the Clifford–Hermite functions as joint eigenspaces of `O₁`, `O₂` with distinct eigenvalues, the Clifford polynomials as the direct sum of the `H_{s,m,k}M⁺_ℓ(k)`, the invariance of `𝓜` under every Clifford differential operator with polynomial coefficients, the classes `χ^±_{λ,κ}` of CH-monogenic and CH-anti-monogenic operators with Propositions 3–5, the cases A.1–A.4, and the CHM-decomposition of every endomorphism of `𝓜`
- `CliffordAnalysis/Transform/CliffordHermiteMonogenicDecomposition.lean` — [BDeSS06b, §5]: the CHM-decompositions of `eⱼ` (`eⱼ ∈ χ⁻_{−2,2}` for `m = 2`, `eⱼ = E⁰ⱼ + E¹ⱼ` for `m > 2` through the inverse of `m − 2 − 2Γ`), of `x` and `∂` (neither class; `X⁰ + X¹`, `D⁰ + D¹`), of `xⱼ` and `∂ⱼ` in six parts each, and their actions on the `𝓜_{s,k}`
- `CliffordAnalysis/Transform/SmoothCliffordDiracWeyl.lean` — the Dirac–Weyl system of smooth `ℂ_m`-valued functions, reflections, radial multipliers, and homogeneity from the Euler operator
- `CliffordAnalysis/Transform/FourierBesselKernel.lean` — [BDeSS10, §4]: `x ∧ ξ`, `|x ∧ ξ|²`, the Fourier–Bessel kernel `J(x ∧ ξ)` with temperate growth, its derivative, and its two Dirac identities
- `CliffordAnalysis/Transform/FourierBesselTransform.lean` — [BDeSS10, §4]: the Fourier–Bessel transform `𝓕_bes`, Propositions 1–2, and `𝓕_bes Γ = Γ 𝓕_bes`
- `CliffordAnalysis/Transform/FourierBesselSpectrum.lean` — [BDeSS10, §4]: `𝓕_bes` on the Clifford–Hermite functions, its four spectra in Gamma form
- `CliffordAnalysis/Transform/EvenCliffordFourierOperators.lean` — [BDeSS10, §§3, 5]: the Clifford–Fourier transforms `𝓕_{𝓗±} = exp(−iπ/2(𝓗 ± Γ))` on `L²` and on the span `𝒟`, agreeing with [BDeSS06] at `m = 2`; the operators `Q(−Γ)`, `Q(−Γ + I)` on the kernel, and the integral transform with the kernel of Theorem 1
- `CliffordAnalysis/Transform/EvenCliffordFourierKernel.lean` — [BDeSS10, §§5–6]: the eigenvalues, `𝓕_{𝓗±} = c_m Q(−Γ)𝓕_bes` on even and odd parts with (8)–(9), Remark 1, and Theorem 1 on `𝒟`
- `CliffordAnalysis/Transform/EvenCliffordFourierClosedForms.lean` — [BDeSS10, §6]: the calculus of `Γ_ξ` on `F + G(x ∧ ξ)`, (11)–(12), the scalar and bivector parts of the kernel, and the closed forms for `m = 2, 4, 6`
- `CliffordAnalysis/Transform/EvenCliffordFourierSchwartz.lean` — [BDeSS10, Theorem 1]: the kernel's symmetry, self-adjointness of `𝓕_{𝓗±}` for even `m`, and the kernel representation of `𝓕_{𝓗±}` on every Schwartz function, a.e. and in `L²`
- `CliffordAnalysis/Transform/CylindricalFourierKernel.lean` — [BDeSS10b, §4.1]: the kernel `e^{x ∧ ξ} = cos|x ∧ ξ| + (x ∧ ξ) sinc|x ∧ ξ|` (Definition 1, Proposition 1), `|x ∧ ξ| = |ξ| dist(x, ℝξ)`, the kernel a unit acting isometrically, its derivative and the two Dirac identities with the extra `(m − 2) sinc` term
- `CliffordAnalysis/Transform/CylindricalFourier.lean` — [BDeSS10b, §4.2]: the cylindrical Fourier transform `𝓕_cyl`, Theorem 2 (`L₁ → L_∞ ∩ C₀` with `‖𝓕_cyl f‖_∞ ≤ 2(2/π)^{m/2}‖f‖₁`, the Riemann–Lebesgue lemma through reflections), Proposition 2 for Schwartz functions, and `𝓕_cyl = 𝓕_{𝓗^−}` in the plane
- `CliffordAnalysis/Transform/CylindricalFourierSpectrum.lean` — [BDeSS10b, §4.3]: `𝓕_cyl` on `e^{−|x|²/2}P_k` and `e^{−|x|²/2}xP_k` through `₁F₁(1 − m/2; ·; |ξ|²/2)`, the four closed forms for every `m ≥ 2`, with (2), (3) and the series of pp. 9–10
- `CliffordAnalysis/Transform/CylindricalFourierHermite.lean` — [BDeSS08]: `𝓕_cyl` of the generalized Clifford–Hermite functions `H_{s,k}(√2 x)P_k(x)e^{−|x|²/2}` of the `L₂` basis, the Funk–Hecke step and (4) for a polynomial radial weight, the series after (4), the closed forms (5) and B) through `₂F₂` for both parities of `s` and `k`, and Remark 1 with [GR, p. 427] and the `₁F₂` integral formula
- `CliffordAnalysis/Transform/CylindricalFourierSphere.lean` — [BDeSS10b, §5]: `𝓕_cyl` of `δ(r − 1)f(ω)` as the limit of shells, on spherical monogenics `c_k(ρ)P(η)`, and the geodesic-triangle integral in spherical coordinates
- `CliffordAnalysis/Transform/FourierInverse.lean` — Fourier inversion φ(t) = (2π)⁻ⁿ ∫ exp(−tₙxₙeₙ) ⋯ exp(−t₁x₁e₁) Fφ(x) dx for φ ∈ C_c^∞ [BDS82, 30.4]; the slot inversions telescoped
- `CliffordAnalysis/Transform/FourierRightInverse.lean` — F(F⁻¹ψ) = ψ for test functions, by the reversal eⱼ ↦ e_{n+1−j} [BDS82, 30.4]
- `CliffordAnalysis/Transform/FourierIterated.lean` — F = F₁ ∘ ⋯ ∘ Fₙ, the one-variable transforms in the slots, each inverted in its slot [BDS82, 30.2–30.3]; Fubini slot by slot
- `CliffordAnalysis/Transform/FourierDecay.lean` — rapid decay of Fφ on ℝⁿ: |x^β ∂^α Fφ(x)| bounded for φ smooth with compact support [BDS82, 30.8–30.9]
- `CliffordAnalysis/Transform/FourierGrowth.lean` — the growth off x₀ = 0: |x^β ∂^α Fφ(x)| ≤ C e^{(R+ε)|x₀|} on ℝ^{n+1} [BDS82, 30.9–30.10]
- `CliffordAnalysis/Transform/ExponentialExpansion.lean` — the exponential function E = ∑ H_S L_S with L_S = cosh(|t|x₀) e_S + sinh(|t|x₀)/|t| ℓ_S(t), its parts, and the estimates on the t-derivatives of L_S [BDS82, 15.4]
- `CliffordAnalysis/Transform/FourierCompactDistribution.lean` — the generalized Fourier transform FT(x) = ⟨T_t, E(t, x)⟩ of compactly supported T: t-derivative bounds for E, the Paley–Wiener estimate ‖FT(x)‖ ≤ C(1 + ‖x‖)^{k'} e^{R|x₀|} (Theorem 30.18), continuity, and FT_u = Fu [BDS82, 30.16–30.18]
- `CliffordAnalysis/Transform/FourierDistributionMonogenic.lean` — differentiation under a functional of finite order: p ↦ T(G(p, ·)) is smooth for G smooth; so FT is left entire, and a monogenic function equal to FT on x₀ = 0 is FT (30.17) [BDS82, 30.16–30.17]
- `CliffordAnalysis/Transform/ElementaryFunctionsComplements.lean` — right Gaussian CK extensions by reversion, E = Be^{−|t|x₀} − Ae^{|t|x₀} with A, B bounded, and ∂_{x₀}E₂ = −|t|E₂, ∂_{x₀}E₁ = |t|E₁ [BDS82, 15.1, 15.4]
- `CliffordAnalysis/Transform/FourierPaleyWiener.lean` — the growth of Fφ determines supp φ; f with the growth and f = Fφ on x₀ = 0 is Fφ [BDS82, 30.11]
- `CliffordAnalysis/Transform/FourierSchwartz.lean` — Fourier inversion in both orders on L¹ and on rapidly decreasing functions [BDS82, 30.4]
- `CliffordAnalysis/Transform/FourierSchwartzAutomorphism.lean` — F and F⁻¹ map the rapidly decreasing functions onto themselves [BDS82, 30.4]
- `CliffordAnalysis/Transform/FourierSchwartzContinuity.lean` — F and F⁻¹ continuous for the seminorms p_k: a topological automorphism [BDS82, 30.4]
- `CliffordAnalysis/Transform/FourierSlotSchwartz.lean` — each one-variable Fⱼ a topological automorphism of S with inverse Fⱼ⁻¹ [BDS82, 30.3]
- `CliffordAnalysis/Transform/FourierTestFunctionContinuity.lean` — F and F⁻¹ are continuous from the test functions D_K into the rapidly decreasing functions, through the seminorms [BDS82, 30.2–30.4]
- `CliffordAnalysis/Transform/SmoothFunctionSeminorms.lean` — E(Ω; A), its seminorms p_{s,k} on the exhaustion, D ⊂ S ⊂ E and the restriction bounds E* → S* → D* [BDS82, 6.1–6.3]
- `CliffordAnalysis/Transform/FourierRightLinear.lean` — F, F⁻¹ and the one-variable Fⱼ, Fⱼ⁻¹ are right A-linear on integrable functions: F(w c) = (F w) c [BDS82, 30.3]
- `CliffordAnalysis/Transform/FourierLeftLinear.lean` — the right transforms are left A-linear on integrable functions: (c w)F = c (wF) [BDS82, 30.5]
- `CliffordAnalysis/Transform/FourierTestFunctionLinear.lean` — on test functions F(w c) = (F w) c, F⁻¹(w c) = (F⁻¹ w) c, (c w)φF = c (wφF), (c w)φF⁻¹ = c (wφF⁻¹), and the same for the one-variable Fⱼ, Fⱼ⁻¹, φFⱼ, φFⱼ⁻¹, with no further hypothesis [BDS82, 30.3–30.5]
- `CliffordAnalysis/Transform/FourierRight.lean` — the right transform φF = R(F(Rφ)): inversion, bijection and continuity; ∫ g Fφ = ∫ gF φ [BDS82, 30.5–30.6]
- `CliffordAnalysis/Transform/FourierPaleyWienerExistence.lean` — every monogenic f of the growth class is Fu for a test function u supported in |t| ≤ R [BDS82, 30.11]
- `CliffordAnalysis/Transform/FourierCalculus.lean` — the calculation rules F(∂ᵢφ) = −xᵢeᵢS₁⋯Sᵢ₋₁Fφ, F(eᵢφ), F(tᵢφ), shifts, for Fφ = ∫ ∏ exp(tⱼxⱼeⱼ) φ dt [BDS82, 30.7]
- `CliffordAnalysis/Transform/FourierInversion.lean` — Fourier inversion for the hypercomplex transform in one variable, φ(t) = (2π)⁻¹ ∫ exp(−t x e) F_e φ(x) dx [BDS82, 30.3]; inversion through cosine and sine transforms
- `CliffordAnalysis/Transform/Fourier.lean` — the generalized Fourier transform Fφ(x) = ∫ E(t, x) φ(t) dt is entire, the unique monogenic extension of its restriction, and grows like e^{R|x₀|} [BDS82, 30.8–30.9]; E(t, x) smooth in (x, t) jointly
- `CliffordAnalysis/GeneralizedPower/PlaneWave.lean` — the generalized power plane-wave integrals on x₀ = 0 through Funk–Hecke, r^α (λ_k(Re t^α) P_k − λ_{k+1}(Im t^α) ξ P_k) [DSS92, III.4.3, (4.9)]
- `CliffordAnalysis/FunctionTheory/FunkHeckeIntegrable.lean` — the Funk–Hecke formula for profiles integrable against the image measure, by L¹ approximation; |⟨·, η⟩|^α integrable for α > −1; so (4.9) for every α > −1, the source's range, and for every profile f(rt) = r^α G(t), |G(t)| ≤ |t|^α [DSS92, III.4.3, (4.8)–(4.9)]
- `CliffordAnalysis/GeneralizedPower/PlaneWaveCK.lean` — on {0 < x₀ < |x|} the plane-wave integrals ∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) P_k dσ, α > 0, are λ_k(Re t^α) CK(|x|^{α−k} P_k) − λ_{k+1}(Im t^α) CK(x|x|^{α−k−1} P_k), and against ω P_k λ_{k+1}(Re t^α) CK(x|x|^{α−k−1} P_k) + λ_k(Im t^α) CK(|x|^{α−k} P_k) [DSS92, III.4.3, (4.11)]; continuity up to x₀ = 0, Painlevé, identity theorem
- `CliffordAnalysis/GeneralizedPower/PlaneWaveNegative.lean` — (4.11) for −1 < α ≤ 0, against P_k and ω P_k: the continuity up to x₀ = 0 from the Funk–Hecke reduction with dominated convergence of the constants λ_j(g((r t + i s)^α)) in (s, r), then Painlevé and the identity theorem [DSS92, III.4.3, (4.11)]
- `CliffordAnalysis/GeneralizedPower/PlaneWaveNegativeLower.lean` — (4.11) below the hyperplane for −1 < α ≤ 0, against P_k and ω P_k, through lowerPow α (a + i s) = conj((a + i max(−s, 0))^α) and the mirrored continuity argument; with the other modules (4.11) holds with both signs for every real α > −1 [DSS92, III.4.3, (4.11)]; on ℝ^m, at x = ρξ and every α > −1, 𝒮⁺_α(P_k) = ρ^α(λ_{k+1}(Re t^α) ξ + λ_k(Im t^α))P_k(ξ), 𝒞⁻_α(P_k) = ρ^α(λ_k(Re t^α) + λ_{k+1}(Im t^α) ξ)P_k(ξ), 𝒮⁻_α(P_k) = ρ^α(λ_{k+1}(Re t^α) ξ − λ_k(Im t^α))P_k(ξ) [Som88, Proposition 2]
- `CliffordAnalysis/GeneralizedPower/PlaneWaveBoundaryValue.lean` — the plane-wave integrals of z^α tend to their boundary values as x₀ → 0±, α > −1, off the axis
- `CliffordAnalysis/GeneralizedPower/PlaneWaveLower.lean` — on {−|x| < x₀ < 0} the plane-wave integrals ∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) P_k dσ, α > 0, are λ_k(Re t^α) CK(|x|^{α−k} P_k) + λ_{k+1}(Im t^α) CK(x|x|^{α−k−1} P_k), and the ω P_k companion [DSS92, III.4.3, (4.11), lower signs]; lower boundary values of z^α, Painlevé
- `CliffordAnalysis/GeneralizedPower/PlaneWaveHalfSpace.lean` — (4.11) on the half spaces {±x₀ > 0, x ≠ 0}, for P_k and ω P_k, with the continuations of the generalized powers off the axis [DSS92, III.4.3, (4.11)]
- `CliffordAnalysis/GeneralizedPower/PlaneWaveRecurrence.lean` — the recurrences of the plane-wave constants, (α+1)λ_{k+1}(Re t^α) = (α+1−k)λ_k(Re t^{α+1}) and three companions [DSS92, III.4.3, Corollary 4.3.4], from Sommen's recurrences and (4.11); CK(|x|^γ P_k), CK(x|x|^{γ−1} P_k) independent
- `CliffordAnalysis/GeneralizedPower/PlaneWaveConstants.lean` — the plane-wave constants in closed form: λ_0(Re t^β) = σ(1 + cos πβ)Γ((β+1)/2)Γ((n−1)/2)/(2Γ((β+n)/2)), λ_1(Im t^β), and every λ_k(Re t^α), λ_{k+1}(Im t^α) through the recurrences [DSS92, III.4.3, p. 344, (4.17)]; ∫₀¹ u^β(1−u²)^γ du as a Beta integral
- `CliffordAnalysis/GeneralizedPower/PlaneWaveGamma.lean` — the plane-wave constants as Sommen's Gamma quotients, λ_k(Re t^α) = σ(1 + cos π(α−k))/2^{k+1} Γ(α+1)Γ((α−k+1)/2)Γ((n−1)/2)/(Γ(α−k+1)Γ((α+k+n)/2)) and the S_k companion, α > k − 1 [Som88, p. 109; DSS92, (4.17)]; Legendre duplication
- `CliffordAnalysis/GeneralizedPower/PlaneWaveCauchyType.lean` — the plane-wave integrals as Cauchy type integrals: C_α(P_k) = ±λ_k(Re t^α)/σ(η+1) ∫₀^∞ t^η E_k(x₀ ± t, x) dt on ±x₀ > 0, η = α + k + n − 1, k − 1 < α < k [Som88, Theorem 1; DSS92, Theorem 4.3.1]; Sommen's ratio and the identity theorem
- `CliffordAnalysis/GeneralizedPower/PlaneWaveConstantsNegative.lean` — the plane-wave constants for every α > −1: the recurrences of Corollary 4.3.4, the one-variable forms of λ_k for integrable profiles, the closed forms (4.17), the Gamma quotients and Sommen's ratio [DSS92, III.4.3, Corollary 4.3.4, (4.17); Som88, p. 109]
- `CliffordAnalysis/GeneralizedPower/PlaneWaveCauchyTypeNegative.lean` — the plane-wave integrals as Cauchy type integrals in every window k − 1 < α < k with α > −1, so also k = 0, −1 < α < 0 [Som88, Theorem 1; DSS92, III.4.3, Theorem 4.3.1]
- `CliffordAnalysis/GeneralizedPower/PlaneWaveCauchyTypeImaginary.lean` — (4.14): for k − 1 < α < k the integral C_α(P_k) is ±λ_{k+1}(Im t^α)/σ(η) Λ^±_η on ±x₀ > 0 [DSS92, III.4.3, (4.14)]
- `CliffordAnalysis/GeneralizedPower/SommenRatioNegative.lean` — Theorem 4.3.1 of DSS92 in its own range: for −1 < α < 0 and every k, Sommen's ratio σ(η+1) λ_{k+1}(Im t^α) = σ(η) λ_k(Re t^α), by an identity of positive-argument Gamma values proved by induction k → k + 2 from the reflection formula, and C_α(P_k) = ±λ_k(Re t^α)/σ(η+1) Λ^±_η on ±x₀ > 0 [DSS92, III.4.3, Theorem 4.3.1, (4.15)]
- `CliffordAnalysis/GeneralizedPower/PlaneWaveConstantsEntire.lean` — the plane-wave constants as entire functions of α, σ C(α) = λ_k(Re t^α), σ S(α) = λ_{k+1}(Im t^α) for α > −1 [Som88, p. 109]; Lemma 4.3.7 of DSS92 at the negative integers
- `CliffordAnalysis/GeneralizedPower/PlaneWaveConstantsNegativeZeros.lean` — the zeros of the plane-wave constants C_k(−ℓ), S_k(−ℓ) are exactly those of Lemma 4.3.7 [DSS92, III.4.3]
- `CliffordAnalysis/GeneralizedPower/PlaneWaveNegativeInteger.lean` — (4.11) for every real α; Theorem 4.3.8 of DSS92, the plane-wave integrals at negative integers
- `CliffordAnalysis/GeneralizedPower/CauchyKernelPlaneWaveNegative.lean` — the Cauchy kernel as a plane-wave integral on the half spaces, Theorem 4.3.9 of DSS92 with its constants
- `CliffordAnalysis/GeneralizedPower/PlaneWaveReflection.lean` — the reflection ω ↦ −ω of plane-wave integrals; the Cauchy kernel as a plane-wave integral for m = 1 [DSS92, III.4.2–III.4.3]
- `CliffordAnalysis/GeneralizedPower/PlaneWaveInteger.lean` — at natural exponents the plane-wave integrals are polynomial on all of ℝ^{n+1}: C_{k+2s}(P_k) = (−1)^s λ_k(t^{k+2s}) CK(x^{2s} P_k), S_{k+2s+1}(P_k) = (−1)^s λ_{k+1}(t^{k+2s+1}) CK(x^{2s+1} P_k), C_j(P_k) = 0 for 0 < j < k and k + j odd [DSS92, III.4.3, Lemma 4.3.5, Theorem 4.3.6]; λ_k parity; C_l(P_k) = 0 unless l = k + 2s and S_l(P_k) = 0 unless l = k + 2s + 1, every l ∈ ℕ [Som88, Proposition 4]
- `CliffordAnalysis/GeneralizedPower/PlaneWaveGlobal.lean` — the plane wave decompositions of the Cauchy kernel and of its derivatives ∂₀ʲ on both half spaces x₀ ≠ 0 [DDG23, Remark 5.5; Som88, Corollary 1], and of the Fueter–Sce map on whole connected domains, balls over real discs [DDG23, Theorem 5.3]; GCK of Re f|_ℝ continues to the whole ball over the disc of f [DDG23, Theorem 5.2]; plane-wave integrals of f holomorphic on a domain are monogenic [DSS92, III.4.1, (4.5)], those of (⟨x, ω⟩ + i x₀)^α on both half spaces [DSS92, III.4.3, (4.8)], with ∂₀ and D under the integral [Som88, Theorem 2]; parametric integrals of monogenic functions are monogenic
- `CliffordAnalysis/GeneralizedPower/PlaneWaveVekua.lean` — plane-wave integrals against P_k in polar form; for f entire the coefficients λ_k(Re f), −λ_{k+1}(Im f) solve the Vekua system [DSS92, III.4.1]
- `CliffordAnalysis/GeneralizedPower/GeneralizedCKCauchyPlaneWave.lean` — the plane wave decomposition of the Cauchy kernel, x̄/|x|ⁿ⁺¹ = sgn(x₀)ⁿ⁺¹/σ ∫ (x₀ + ⟨x, ω⟩ω)⁻ⁿ dσ(ω) [DDG23, Remark 5.5]
- `CliffordAnalysis/GeneralizedPower/GeneralizedCKCauchyKernel.lean` — the Cauchy kernel x̄/|x|ⁿ⁺¹ and its x₀-derivatives, the monogenic monomials P⁽⁻ᵏ⁾, as generalized CK extensions [DDG23, Proposition 4.6]
- `CliffordAnalysis/FunctionTheory/CKSpatialPrimitive.lean` — monogenic primitives in every variable on domains normal with respect to the origin; `G = ∂^α F`
- `CliffordAnalysis/FunctionTheory/CKNormalPrimitive.lean` — x_d-normal sets and sets normal with respect to the origin; the primitives of 20.3–20.5 on them [BDS82, 20.2–20.5]
- `CliffordAnalysis/FunctionTheory/MultipleLaurentUnique.lean` — the multiple Laurent series is unique: inner coefficients and outer degree parts [BDS82, 12.2.3]
- `CliffordAnalysis/FunctionTheory/MultipleTaylor.lean` — the multiple Taylor series on the ball of radius `(√2 − 1) R`; the multiple Laurent series
- `CliffordAnalysis/FunctionTheory/FueterSeriesCoefficients.lean` — a convergent Fueter series ∑ V_α a_α has ∂^α f(0, c) = α! a_α: it is the multiple Taylor series, coefficients unique [BDS82, 11.3.7]
- `CliffordAnalysis/FunctionTheory/CauchyKernelFueterExpansion.lean` — the Cauchy kernel in Fueter polynomials, E(y − x) = ∑ₖ (1/k!) ∑ V_l(x) W_l(y) = ∑ₖ (1/k!) ∑ W_l(y) V_l(x) for |x| < |y| [BDS82, (11.10)–(11.11)]
- `CliffordAnalysis/FunctionTheory/FueterCombinationSums.lean` — the Fueter expansions over combinations: ∑_l h(α(l)) = ∑_α (k; α) h(α), the Taylor series F(a + q) = ∑ V_α(q) ∂^α F(a) and E(y − x) = ∑ V_α(x) W_α(y) [BDS82, §11]
- `CliffordAnalysis/FunctionTheory/CauchyKernelTerms.lean` — the terms of the expansion of the Cauchy kernel: K_{k,m+1,y} of (11.8) with the bound (11.12), and W_l, ∑ V_l W_l left and right monogenic, homogeneous, vanishing at infinity [BDS82, 11.4.2–11.4.3]
- `CliffordAnalysis/FunctionTheory/ConjugateHarmonic.lean` — smooth conjugate harmonic functions on normal domains [BDS02]; the potential H = ∫_{x₀*}^{x₀} U − h of Theorem 1, harmonic, with V = −∂ₓH conjugate and U + V = (∂₀ − ∂ₓ)H monogenic, and Corollary 1; smooth solutions of (7) are harmonic [BDS02, §2]
- `CliffordAnalysis/FunctionTheory/HarmonicPotentialField.lean` — [BD03, §§1–3]: ∂ₓg = f solvable on open sets for every m ≥ 1; conjugate harmonics as −∂ₓ of a potential on normal domains, the structure of a monogenic function as ∂ₓ(ē₀H) plus a monogenic function of x, Stein–Weiss fields, the splitting R_{0,m+1} = R_{0,m} ⊕ ē₀R_{0,m} with Theorem 2.1 and the Riesz system (1.4), and the nested decomposition (3.2) on balls
- `CliffordAnalysis/FunctionTheory/SphericalConjugateHarmonic.lean` — the spherical factorization r²Δ = (E + Γ)(m − 2 + E − Γ) = (m − 2 + E − Γ)(E + Γ), E and Γ commuting [BDeS04, Lemma 1, §3]; (1/(m + k − 2))(m + k − 2 − Γ)[u] and u + Γ[u]/k monogenic for u harmonic and homogeneous of degree k and −(m + k − 2) [BDeS04, Example 3]; Δ* = Γ(m − 2 − Γ) and the potential h of the spherical construction [BDeS04, Theorem 3]
- `CliffordAnalysis/FunctionTheory/SphericalConjugatePotential.lean` — on a radially normal domain with c > 0, for u real, C² and harmonic and C(ω) of class C^∞, homogeneous of degree 0, with Δ*C = −c^{m−1}(∂ᵣu)(cω), h = r^{2−m}(∫_c^r ρ^{m−3}u(ρω) dρ + C(ω)) is harmonic, w = −Γ[h] is a harmonic bivector field and u + w = (E − Γ + m − 2)[h] is monogenic [BDeS04, Theorem 3], and E[u] = −Δ*[h], Γ[u] = −(E + m − 2)[w], E[u] = −(Γ − m + 2)[w] [BDeS04, Corollary 4]: u = (E + m − 2)h, and r^{m−2}(E u + Δ*h) is constant on the radial segments and vanishes on |x| = c
- `CliffordAnalysis/FunctionTheory/MultivectorPoincare.lean` — [BDS05, §§5–6]: the Helmholtz decompositions (Propositions 5.1–5.2), the Poincaré and dual Poincaré lemmas for forms and multivector functions on an open smoothly contractible `Ω`, Lemmas 5.3–5.6, Corollary 5.7, Theorems 5.8–5.9, Remark 5.10; the homotopy formula of the ray integral, and the Poincaré lemma for forms with power-series coefficients on a ball by the inverse Euler operator
- `CliffordAnalysis/FunctionTheory/CliffordHeaviside.lean` — the vector ix of ℂ_m = ℂ ⊗ ℝ_{0,m}, (ix)² = |x|², and the Clifford–Heaviside functions P^± = ½(1 ± iω): P⁺ + P⁻ = 1, P⁺P⁻ = P⁻P⁺ = 0, (P^±)² = P^±, iωP^± = ±P^± [BDeSS05, §2]; p(ix) = p(r)P⁺ + p(−r)P⁻ for polynomials, and for power series W(ix) = ∑ bⱼ(ix)ʲ = W(r)P⁺ + W(−r)P⁻ with W(ix)P^± = P^±W(ix) = W(±r)P^± [BDeSS05, Proposition (ii)–(iv)]
- `CliffordAnalysis/FunctionTheory/CliffordHeavisideIntegral.lean` — the ℂ_m-valued integral over ℝᵐ; ∫(G(r)P⁺ + G(−r)P⁻) = (A_m/2)∫_ℝ |r|^{m−1}G and ∫G(r)P⁺ = (A_m/2)∫₀^∞ r^{m−1}G, so p(ix), q(ix) are orthogonal on ℝᵐ for W(ix) exactly when p(r), q(r) are on ℝ for W(r)|r|^{m−1} (Type 1), and for W(ix)P^± on a half-line (Type 2) [BDeSS05, §§3.1–3.2]
- `CliffordAnalysis/FunctionTheory/CliffordOrthogonalPolynomials.lean` — Clifford algebra-valued orthogonal polynomials in ℝᵐ [BDeSS05, §§4–6]: the generalized Clifford–Hermite polynomials K_n(ix), their recurrence, Laguerre form, explicit expressions, K_0–K_5, K_{2n}(ix) = (−1)ⁿ2^{−n}H_{2n,m}(√2x) and K_{2n+1}(ix) = (−1)ⁿi2^{−(n+1/2)}H_{2n+1,m}(√2x), orthogonal on ℝᵐ for e^{−|x|²}; (ix)^α = r^α(P⁺ + e^{iπα}P⁻) and the Clifford–Laguerre polynomials L_n^{(α)}(ix), orthogonal for e^{−ix}(ix)^αP⁺, α > −m; the half-range Clifford–Hermite polynomials φ_n(ix), orthogonal for e^{−(ix)²}P⁺
- `CliffordAnalysis/FunctionTheory/RadialConjugate.lean` — the radial conjugate of a harmonic function: for u real, smooth and harmonic on an open Ω star-shaped with respect to 0, m ≥ 2, u + x ∧ ∫₀¹ s^{m−2} ∇u(sx) ds is monogenic; h(x) = ∫₀¹ s^{m−2} g(sx) ds is differentiated under the integral, D(x ∧ h) = −(m − 1)h − E h, the integrand of −g = −∫₀¹ d/ds[s^{m−1} g(sx)] ds
- `CliffordAnalysis/FunctionTheory/DiracSolvabilityOpen.lean` — `D f = g`, `f D = g` and `Δ u = h` solvable on every open set; Mittag-Leffler's theorem for open covers
- `CliffordAnalysis/FunctionTheory/SpinorFormsOpen.lean` — monogenic forms on an open Ω: ∂_x onto C^∞(Ω), Lemma 4.3 and Theorems 4.2, 4.4 on Ω; the Poincaré lemma on a star-shaped Ω, so the monogenic complex is exact there; closed monogenic 0-forms on a connected Ω are constant [DSS92, IV.4]
- `CliffordAnalysis/FunctionTheory/MittagLefflerCover.lean` — 21.5 on the whole space; Mittag-Leffler's theorem as a corollary of the cocycle form [BDS82, 21.1, 21.5]
- `CliffordAnalysis/FunctionTheory/PolymonogenicFundamentalSolution.lean` — the fundamental solutions of Dᵏ [Bra76a, §3]: for D = ∂₀ + ∑ eᵢ∂ᵢ on ℝ^{n+1}, g_k(x) = (x₀^{k−1}/(k−1)!) x̄/(σ(Sⁿ)|x|^{n+1}) is locally integrable, D g_{k+1} = g_{k+1} D = g_k and Dᵏ g_k = g_k Dᵏ = δ as Cl_{0,n}-valued distributions; k = 1 transported from DE = ED = δ on ℝ^{n+1} through θ: eᵢ ↦ e₀eᵢ, k > 1 by the Leibniz rule for x₀ᵏ/k! and x₀ᵏδ = 0
- `CliffordAnalysis/FunctionTheory/PolymonogenicCauchy.lean` — Stokes, Green and Cauchy for Dᵏ on balls [Bra76a, §§2, 4]: for D = ∂₀ + ∑ eᵢ∂ᵢ and Cl_{0,n}-valued f on ℝ^{n+1}, ∫_{|y−c|=R} g dσ f = ∫ ((gD)f + g(Df)) [Bra76a, Theorem 2.1]; Green's identity ∑_{j≤k} (−1)ʲ ∫ gD^{k−j} dσ Dʲf = ∫ ((gD^{k+1})f + (−1)ᵏ g(D^{k+1}f)) [Bra76a, Theorem 2.2, Corollary 2.2]; the Cauchy–Pompeiu formula f(x) = ∑_{j≤k} (−1)ʲ ∫ g_{j+1}(y − x) dσ_y Dʲf(y) + (−1)^{k+1} ∫ g_{k+1}(y − x) D^{k+1}f(y) dy, hence Cauchy's formula for (k)-monogenic functions [Bra76a, Theorem 4.1]; transported from ℝ^{n+1} through θ, and the Leibniz rule for (y₀ − x₀)ᵏ/k! in place of excising x
- `CliffordAnalysis/FunctionTheory/PolymonogenicMeanValue.lean` — the mean value theorem for (k)-monogenic functions [Bra76a, Theorem 5.1]: for D^{k+1}f = 0 near the closed ball, f(a) = |B(a, t)|⁻¹ ∑_{j≤k} (−1)ʲ ∫_{B(a,t)} ((u₀ − a₀)ʲ/j!) Dʲf(u) du; on the sphere g_{j+1}(u − a) = (σtⁿ⁺¹)⁻¹ G_j(u) with G_j = ((u₀ − a₀)ʲ/j!)(u − a)‾ smooth, (u − a)‾D = n + 1, and Stokes' theorem telescopes
- `CliffordAnalysis/FunctionTheory/PolymonogenicCKRegularity.lean` — regularity, polyharmonicity and analyticity of (k)-monogenic functions for D = ∂₀ + ∑ eᵢ∂ᵢ on ℝ^{n+1}, n ≥ 1: a Cᵏ function with Dᵏf = 0 on an open set is smooth [Bra76a, Corollary 4.1], Δᵏ(Φf) = 0 for the Laplacian of ℝ^{n+1} [Bra76a, Theorem 1.1], and f is real-analytic [Bra76a, Theorem 9.1 (i)]; D g₁ = g₁ D = 0 and D g_{k+2} = g_{k+2} D = g_{k+1} pointwise off the origin [Bra76a, §3 (ii)]; D^{m+1}((x₀ᵐ/m!)h) = 0 for h smooth monogenic [Bra76a, Lemma 7.1]; all through Φ = −e₀θ into the Dirac operator of ℝ^{n+1}
- `CliffordAnalysis/FunctionTheory/PolymonogenicRepresentation.lean` — g_{k+1} smooth off 0 with Dʲg_{k+j+1} = g_{k+j+1}Dʲ = g_{k+1} and D^{k+1}g_{k+1} = g_{k+1}D^{k+1} = 0 there; g(x) = ∫ g_{k+1}(x − t) D^{k+1}g(t) dt for g ∈ C^{k+1} with compact support, so f(x) = ∫ g_{k+1}(x − t) D^{k+1}(ψf)(t) dt for f ∈ C_{k+1}(Ω) and a cutoff ψ ∈ D(Ω) with ψ(x) = 1 [DB79, Theorem 4.1]; regularity at infinity with respect to g_{k+1} on the extensions ψf, the representation off a compact set [DB79, Theorem 4.2], and only 0 is regular at infinity in all of ℝ^{n+1} [DB79, §3]
- `CliffordAnalysis/FunctionTheory/CKCauchyTransformMeasure.lean` — an A-valued measure μ = ∑_B μ_B e_B with compact support vanishes iff its left Cauchy transform E_k ∗ μ vanishes a.e., and iff its right one does [DB79, Theorem 4.3]: ∫ (ψD^{k+1})(E_k ∗ ρ) = (−1)^{k+1} ∫ ψ dρ by Fubini's theorem and ψ = (ψD^{k+1}) ∗ g_{k+1}, so the parts agree on smooth test functions; the right transform by reversion
- `CliffordAnalysis/FunctionTheory/CKRegularAtInfinityLimit.lean` — a locally uniform limit of left (k+1)-monogenic functions regular at infinity is regular at infinity, n ≥ 1 [DB79, Theorem 3.1]: Dᵐ is a fixed linear map of the m-th derivative, D commutes with ∂ᵢ, all derivatives of the approximants converge, and D^{k+1}(ψFⱼ) → D^{k+1}(ψf) uniformly on supp ψ ∩ supp(1 − ψ)
- `CliffordAnalysis/FunctionTheory/PolymonogenicQuaternion.lean` — (k)-monogenic functions of a quaternion variable [Bra76a] in its own setting, f : ℝ⁴ → ℍ and D = ∂₀ + i∂₁ + j∂₂ + k∂₃: Stokes, Green and Corollary 2.2, Cauchy's formula and the mean value theorem on balls, and g_k = (1/ω₄)(x̄/|x|⁴)x₀^{k−1}/(k−1)!, ω₄ = 2π², analytic off the origin, with D g_{k+1} = g_{k+1} D = g_k and Dᵏ g_k = g_k Dᵏ = δ as quaternion distributions and D g_k = g_k D = g_{k−1}, Dᵏ g_k = 0 off the origin; a left-(k)-monogenic function is smooth, polyharmonic, Δᵏf = 0, and real-analytic; x₀ᵐP/m! is left-(m + 1)-monogenic for P left monogenic; read off the Cl_{0,3}-valued theorems through the corner ℍ ⊂ Cl_{0,3}
- `CliffordAnalysis/FunctionTheory/PolymonogenicQuaternionConvergence.lean` — Weierstrass's theorem for (k)-monogenic functions of a quaternion variable [Bra76b, Theorem 1.7; BraHM, Theorem 4.1]: the limit is (k)-monogenic and every Dⁱfⱼ → Dⁱf locally uniformly
- `CliffordAnalysis/FunctionTheory/QuaternionIteratedDerivConvergence.lean` — for left-(k)-monogenic Fⱼ → f locally uniformly on an open set, the derivatives of every order converge locally uniformly [BraHM, Theorem 4.1]: ∂ᵢ commutes with D, and ‖D^{n+1}A − D^{n+1}B‖ ≤ ∑ᵢ ‖Dⁿ∂ᵢA − Dⁿ∂ᵢB‖
- `CliffordAnalysis/FunctionTheory/PolymonogenicQuaternionSingularity.lean` — the removable singularity theorem for (k)-monogenic functions of a quaternion variable [Bra76b, Theorem 6.1], through D D̄ = Δ, D u = G solved near a point by Poisson's equation, and the theorem for monogenic functions of ℝ⁴
- `CliffordAnalysis/FunctionTheory/PolymonogenicQuaternionCauchyIntegral.lean` — the Cauchy-type integrals ∑_{j<k} (−1)ʲ ∫_{∂B} g_{j+1}(u − x) dσ_u G_j(u) are left-(k)-monogenic inside and outside the sphere [Bra76b, Theorems 2.1 (i), 2.2 (i)]; smoothness of and D under integrals of kernels over a compact parameter space
- `CliffordAnalysis/FunctionTheory/PolymonogenicAnnulusCauchy.lean` — Cauchy's formula for Dᵏ on an annulus, for the CK operator and in ℍ, through the Cauchy–Pompeiu formula on the annulus; a left-(k)-monogenic function on an annulus is F₂ − F₁, F₂ (k)-monogenic in the outer ball and F₁ outside the inner one [Bra76b, proof of Theorem 3.1]
- `CliffordAnalysis/FunctionTheory/QuaternionTaylorBall.lean` — the Taylor series and the second Taylor expansion of a left-(k)-monogenic f : ℝ⁴ → ℍ converge on every Euclidean ball in its domain [Bra76a, Theorem 9.1 (ii)]; so the Cauchy-type integral of [Bra76b, Theorem 2.1] is its second Taylor series in B(0, R) ⊇ B(0, (√2 − 1)R) [Bra76b, Theorem 2.1 (ii)]
- `CliffordAnalysis/FunctionTheory/QuaternionTaylorNormal.lean` — the Taylor series of a left monogenic f : ℝ⁴ → ℍ converges normally on every smaller closed ball, through the expansions of harmonic functions in spherical harmonics
- `CliffordAnalysis/FunctionTheory/QuaternionRightFueter.lean` — Fueter's formula for right monogenic homogeneous Q, n! Q = ∑_s ∂_s Q z_{s₁}⋯z_{sₙ}; the Taylor terms of a right monogenic function are right monogenic
- `CliffordAnalysis/FunctionTheory/QuaternionKernelExpansion.lean` — the Cauchy kernel g₁(u − x) = ∑ₙ (1/n!) ∑_s Q_s(x) z_s(u) for |u| < |x|, normally convergent, Q_s(x) = (−1)^{n+1} ∂_s g₁(x) the outer functions [Bra76b, proof of Theorem 2.2]
- `CliffordAnalysis/FunctionTheory/QuaternionOuterSeries.lean` — outside the sphere the Cauchy-type integral is ∑ₙ ∑_{m<k} ∑_s (x₀ᵐ/m!) Q_s(x) b^{(m)}_s, b^{(m)}_s = (1/(n−m)!) ∫ z_s(u) dσ_u ∑_{j≥m} ((−u₀)^{j−m}/(j−m)!) G_j(u) [Bra76b, Theorem 2.2 (ii)]
- `CliffordAnalysis/FunctionTheory/QuaternionLaurent.lean` — Laurent's expansion for Dᵏ: a left-(k)-monogenic f on an annulus is its inner series ∑ (x₀ᵐ/m!) P_s(x) a^{(m)}_s plus its outer series ∑ (x₀ᵐ/m!) Q_s(x) b^{(m)}_s, in the Laurent domain of conditions (S) and indeed in r₁ < |x| < R₁ [Bra76b, Theorem 3.1]
- `CliffordAnalysis/FunctionTheory/QuaternionLaurentDirac.lean` — the Laurent expansion may be D-differentiated term by term: D of the n-th group is the (n − 1)-th group of the Laurent expansion of Df, through D F[k, G] = F[k − 1, G ∘ succ] for the Cauchy-type integrals and the monogenicity of the outer functions [Bra76b, Theorem 3.2]
- `CliffordAnalysis/FunctionTheory/QuaternionAnnulusStokes.lean` — Stokes' and Cauchy's theorems on an annulus for f, g : ℝ⁴ → ℍ: ∫_{|y−c|=R₂} f dσ g − ∫_{|y−c|=R₁} f dσ g = ∫ (fD·g + f·Dg) [Bra76a, Theorem 2.1, on an annulus]; Cauchy's theorem on a ball with finitely many holes
- `CliffordAnalysis/FunctionTheory/QuaternionPoles.lean` — non-left-(k)-monogenic, isolated and essential points, left-(k)-poles, (k)-meromorphic functions and the residue [Bra76b, Definitions 4.1–4.4, 5.1, 7.1]; the data ∑_{j≥m} ((c − u₀)^{j−m}/(j−m)!) Dʲf are left monogenic, so the residue does not depend on the sphere [Bra76b, Theorem 7.1], Res(0) = lim |x|² x f(x) at a pole of the first order [Bra76b, Theorem 7.2], and the residue theorem on a ball [Bra76b, Theorem 7.3]
- `CliffordAnalysis/FunctionTheory/QuaternionLaurentUnique.lean` — the Laurent expansion is unique: an inner series in Fueter's polynomials and an outer series in the outer functions summing to f on an annulus are the Cauchy-type integrals of Theorem 3.1, through the collapse of the data of an outer term and the decay of the outer functions [Bra76b, Theorem 3.3]
- `CliffordAnalysis/FunctionTheory/QuaternionPrincipalPart.lean` — principal parts ∑_{d<p} ∑_{j<k} ∑_s ((x₀ − a₀)ʲ/j!) Q_s(x − a) b are left-(k)-monogenic off a, and f = G + h near a, h left-(k)-monogenic, makes a a left-(k)-pole of order p: the terms of the second series are fluxes of the Taylor terms of the kernel, right monogenic and homogeneous, whose flux against Q_s b vanishes for d ≠ |s| by scaling [Bra76b, §5]
- `CliffordAnalysis/FunctionTheory/QuaternionMittagLeffler.lean` — Mittag-Leffler's theorem for Dᵏ: for points a_i without accumulation point and principal parts G_i of orders p_i, some f is left-(k)-meromorphic in ℝ⁴ with a pole of order p_i and principal part G_i at each a_i, f = ∑ (G_i − V_i) with V_i Taylor polynomials within 2⁻ⁱ of G_i [Bra76b, Theorem 5.2]
- `CliffordAnalysis/FunctionTheory/QuaternionInfinity.lean` — the core of the behaviour at infinity [Bra78, Theorems 2.1–2.2]: if f = I − ∑_{m<k} (x₀ᵐ/m!) O_m outside a ball, I left-(k)-entire and O_m = ∑_d T_{m,d} with T_{m,d} homogeneous of degree −3 − d, and x₀ʲDʲf → δ_{j0} c at infinity, then I = c and x₀ᵐT_{m,d} = 0 for d + 3 ≤ m; along rays, through Liouville's theorem for the polyharmonic (x₀ᵐ/m!) I_m
- `CliffordAnalysis/FunctionTheory/QuaternionInfinityLaurent.lean` — ∞ as a left-(k)-monogenic point; Laurent's expansion at ∞, f = f(∞) − ∑ₙ ∑_{m<min(k,n+3)} ∑_s (x₀ᵐ/m!)(1/n!) Q_s(x) ∫ z_s dσ F_m [Bra78, Theorem 2.1], through the decomposition outside a ball into a left-(k)-entire part and outer layers; Liouville [Theorem 2.2]; the converse for normally convergent series [Theorem 2.3]
- `CliffordAnalysis/FunctionTheory/QuaternionInfinityPoles.lean` — Definition 2.1 on dilated annuli; ∞ as an isolated non-left-(k)-monogenic point, its poles of the first and second kinds and the essential case; Res(∞) = −Res(0) on a large sphere and ∑ Res(a_s) + Res(∞) = 0 [Bra78, Definitions 2.1, 3.1–3.4, 4.1, Theorem 4.1]
- `CliffordAnalysis/FunctionTheory/QuaternionInfinityExamples.lean` — x̄x₀ᵐ/|x|⁴ at 0 and ∞: left-(k)-monogenic off 0, at ∞ for m < 3, a pole of the second kind at ∞ for m = 3, a pole of order 1 at 0 with Res(0) = δ_{m0} = −Res(∞); a nonzero homogeneous left-(k)-entire polynomial of degree n ≥ 1 has at ∞ a pole of the first kind of order n [Bra78, §5]
- `CliffordAnalysis/FunctionTheory/QuaternionExponential.lean` — the exponential function of a quaternion variable [Bra79]: exp(x) = ∑ₙ (1/n!) ∑_{(l)} z_{l₁} ⋯ z_{lₙ} is the quaternion exponential of W(x) = z₁ + z₂ + z₃; the series converges absolutely and locally uniformly, exp(x + y) = exp(x)exp(y) = exp(y)exp(x), the closed form e^{x₁+x₂+x₃}(cos(x₀√3) − (sin(x₀√3)/√3)(e₁ + e₂ + e₃)), two-sided-(1)-entire, no limit at ∞ with Res(∞) = 0, and d/dx exp = exp d/dx = exp
- `CliffordAnalysis/FunctionTheory/QuaternionBoxFlux.lean` — the flux ∫_{∂I} h dσ f through a box I ⊆ ℝ⁴ for f : ℝ⁴ → ℍ, Stokes' theorem ∫_{∂I} h dσ f = ∫_I ((hD)f + h(Df)) [BraMor, Proposition 1.1], and Morera's theorem: a continuous f with all box fluxes 0 is left-(1)-monogenic, transported from Cl_{0,4}
- `CliffordAnalysis/FunctionTheory/QuaternionMorera.lean` — the areolar D-derivative, ∫_{∂I} dσ f = ∫_I g for all boxes, equal to Df for f ∈ C₁ [BraMor, Definition 2.1, Proposition 2.1]; f is left-(1)-monogenic iff its areolar derivative vanishes, left-(k)-monogenic iff f ∈ C_{k−1} and ∫_{∂I} dσ D^{k−1}f = 0, iff ∫_{∂I} dσ ∑_{j<k} ((−1)ʲ/j!) x₀ʲDʲf = 0, iff f is continuous with a left-(k−1)-monogenic areolar derivative (Morera's theorem for Dᵏ) [BraMor, Propositions 3.1–3.2, Theorems 3.1–3.2]
- `CliffordAnalysis/FunctionTheory/QuaternionExtendedMonogenic.lean` — the Cauchy–Pompeiu formula for Dᵏ on a ball, inside and outside, and the single-layer potential left-(1)-monogenic off the sphere [BraMor, Propositions 2.2–2.3]; ∑_{j<k} (−1)ʲ ∫_{∂J} g_{j+1}(u − x) dσ_u Dʲf(u) = 0 for left-(k)-monogenic f and boxes J ∌ x [BraMor, Proposition 4.1]; extended left-(k)-monogeneity [BraMor, Definition 4.2], and the extended derivative Dᵐ[f] extended left-(k − m)-monogenic with extended derivatives D^{m+n}[f], by differentiating the flux in its singular point [BraMor, Theorem 4.1]
- `CliffordAnalysis/FunctionTheory/QuaternionVolumePotential.lean` — the volume potential P(x) = −∫_{B(c,R)} g₁(u − x) ξ(u) du of a density measurable and bounded on compacts is smooth and left monogenic off the closed ball [BraMor, Proposition 2.4]: differentiation under the integral against the weight 1_B ξ, and D_x[−g₁(u − x)] = 0 for u ≠ x
- `CliffordAnalysis/FunctionTheory/QuaternionVolumePotentialHolder.lean` — for ξ α-Hölder on B̄(c, R), 0 < α ≤ 1, the volume potential P(x) = −∫_{B(c,R)} g₁(u − x) ξ(u) du is of class C¹ in B(c, R) with DP = ξ [BraMor, Proposition 2.4]: through the corner ℍ ↪ Cl_{0,3}, σ ∘ P is the Newtonian potential of D with density σ(1_{B̄} ξ), Hölder on the closed ball, the sphere being a null set [BP82, Property 4]
- `CliffordAnalysis/FunctionTheory/QuaternionAreolarMollification.lean` — for f continuous with a continuous areolar D-derivative g: ∫_{∂I} h dσ f = ∫_I h g for h ∈ C₁ right monogenic [BraMor, Lemma 2.1], the Cauchy–Pompeiu formula f(x) = ∫_{∂I} g₁(u − x) dσ_u f(u) − ∫_I g₁(u − x) g(u) du inside a box [BraMor, Proposition 2.5], and ∫ φ g = −∫ (φD) f for test functions φ [BraMor, Proposition 2.6]: f and g extended by Tietze and mollified, D(φ_k ⋆ F) = φ_k ⋆ G by the fluxes of the translated boxes, and dominated convergence; the Cauchy–Pompeiu formula on a box for f ∈ C¹, from the formula on a ball through a cutoff
- `CliffordAnalysis/FunctionTheory/QuaternionPolyharmonicFlux.lean` — f ∈ C_{2k}(Ω) with Δᵏf = 0 iff f ∈ C_{2k−1}(Ω) and ∫_{∂I} dσ D̄Δ^{k−1}f = 0 for every box I ⊆ Ω [BraMor, Corollary of §3]: DD̄ = Δ on C², Morera's theorem, and the regularity of v ∈ C¹ with Dv or D̄v smooth, a classical solution of Du = f in Cl_{0,n} being a weak one, smooth by Weyl's lemma [BP82, Theorem 3.8], and D(v ∘ R) = −(D̄v) ∘ R for the reflection R : x₀ ↦ −x₀
- `CliffordAnalysis/FunctionTheory/QuaternionKernelMorera.lean` — f ∈ C_{k−1}(Ω; ℍ) with ∑_{j<k} (−1)ʲ ∫_{∂J} g_{j+1}(u − x) dσ_u Dʲf(u) = 0 for every x ∈ Ω and box J ⊆ Ω ∖ {x} is left (k)-monogenic [BraMor, Proposition 4.2, Definition 4.1]: Morera's theorem with the Cauchy kernel, the flux through a box around x being additive and so equal to that through a small cube, hence h(x), and Fubini on the faces making the plain fluxes vanish
- `CliffordAnalysis/FunctionTheory/QuaternionPainleve.lean` — Painlevé's theorem across x₀ = 0 in ℍ, a continuous f left monogenic off the hyperplane being left monogenic, transported from Cl_{0,4} [BDS82, 10.6]; Morera's theorem for Dᵏ with f ∈ C_{k−1} [BraMor, Theorem 3.1]: the layer ∑_{j<k} ((−x₀)ʲ/j!) Dʲf is monogenic, so D^{k−1}f is C¹ and monogenic off x₀ = 0, hence everywhere
- `CliffordAnalysis/FunctionTheory/QuaternionMonogenicSpace.lean` — F_k(Ω, ℍ) complete: a sequence of left-(k)-monogenic functions, uniformly Cauchy on the compact subsets, converges to a left-(k)-monogenic f with Dʲfᵢ → Dʲf [BraHM, Theorem 4.1]; g_k(−z) = (−1)ᵏg_k(z) and g = g_k ∗ Dᵏg for g ∈ C_k with compact support, so f(x) = ∫ g_k(x − t) Dᵏ(φf)(t) dt for a cutoff φ with φ(x) = 1 [BraHM, Corollary 4.2]
- `CliffordAnalysis/FunctionTheory/QuaternionBergmanSpace.lean` — A_k(Ω, ℍ), the left-(k)-monogenic f with |Dʲf|² integrable over Ω, j < k, with ⟨f, g⟩_k = ∫_Ω ∑_{j<k} conj(Dʲf) Dʲg and ‖f‖_k: additive, hermitian, right-ℍ-linear, Cauchy–Schwarz, definite, subadditive [BraHM, Lemmas 5.1–5.2]; |f(t)| ≤ (√(2k)/π) max_{j<k} (r^{j−2}/√(j!)) ‖f‖_k for B̄(t, r) ⊆ Ω, by the mean value theorem [BraHM, Theorem 5.1], so sup_K |f| ≤ C_K ‖f‖_k [BraHM, Corollary 5.1]; A_k(Ω, ℍ) is complete, by Weierstrass and Fatou [BraHM, Theorem 5.2]
- `CliffordAnalysis/FunctionTheory/QuaternionBergmanKernel.lean` — the reproducing kernel of A_k(Ω, ℍ) [BraHM, §5]: K(·, t) ∈ A_k(Ω, ℍ), conj K(x, t) = K(t, x) and f(t) = ⟨K(·, t), f⟩_k, through the real Hilbert space (A_k(Ω, ℍ), Re ⟨·, ·⟩_k), the Riesz representation of f ↦ Re f(t) and right ℍ-linearity; A_i(Ω, ℍ) ⊆ A_k(Ω, ℍ), i < k, a closed subspace with the same norm [BraHM, Lemma 6.4]
- `CliffordAnalysis/FunctionTheory/QuaternionBergmanInductiveLimit.lean` — the inductive limit A(Ω, ℍ) = ⋃_k A_k(Ω, ℍ) [Bra74]: ‖∑ᵢ fᵢ‖ ≤ ∑ᵢ ‖fᵢ‖_{kᵢ} [Bra74, Lemma 3.1]; the kernels K_k(x, t) with K_k(t, t) = ‖K_k(·, t)‖_k², |f(t)| ≤ K_k(t, t)^{1/2}‖f‖_k, K_k(t, t) increasing and ‖K_m(·, t) − K_n(·, t)‖_m² = K_m(t, t) − K_n(t, t) [Bra74, Lemma 4.5]; on Ω₀, where K_k(t, t) converges, |f(t)| ≤ C_t‖f‖, values of Cauchy sequences converge and K_∞ = lim K_k exists [Bra74, Lemmas 4.1–4.2, Definition 4.3]
- `CliffordAnalysis/FunctionTheory/QuaternionBergmanSeparable.lean` — A_k(Ω, ℍ) is separable: f ↦ (Dʲf)_{j<k} is an isometry into L²(Ω; ℍ)ᵏ; one sequence of A(Ω, ℍ) = ⋃_k A_k(Ω, ℍ) dense for the norm of any A_N containing the function [Bra74, Corollary 3.1]
- `CliffordAnalysis/FunctionTheory/QuaternionFantappie.lean` — a right-ℍ-functional T on F_k(Ω, ℍ) bounded by C sup_K |f| is T(f) = ∫ t(s) Dᵏ(φf)(s) ds⁴ with t locally integrable, the indicator of Fantappié [BraHM, Theorem 4.2]: the Hahn–Banach theorem for right-ℍ-linear functionals on C(K, ℍ), T̃(u) = L(u) − L(ui)i − L(uj)j − L(uk)k, and the C(K, ℍ)-valued integral of the kernels g_k(· − s)
- `CliffordAnalysis/FunctionTheory/QuaternionBergmanBasis.lean` — for Ω bounded and connected, A_k(Ω, ℍ) has a denumerable complete orthonormal system (ψᵢ), ⟨ψᵢ, ψⱼ⟩_k = δᵢⱼ and f = ∑ᵢ ψᵢ ⟨ψᵢ, f⟩_k [BraHM, §6]: a maximal ℍ-orthonormal family by Zorn's lemma, whose real form s eᵤ, eᵤ = 1, i, j, k, is a Hilbert basis for Re ⟨·, ·⟩_k; countable by separability, infinite since the monogenic polynomials z₁(x − c)ᵐ are linearly independent
- `CliffordAnalysis/FunctionTheory/PolymonogenicCKConvergence.lean` — M_k(Ω; Cl_{0,n}) is complete for compact convergence: a uniformly Cauchy sequence of left-(k)-monogenic functions converges to a left-(k)-monogenic f with Dʲfᵢ → Dʲf locally uniformly [DB78, Theorem 3.1]
- `CliffordAnalysis/FunctionTheory/CKSubconstant.lean` — for g left monogenic for the CK operator on an open ω ⊆ ℝ^{n+1}, n ≥ 1, |g|₀^p, p ≥ 1, is subconstant: the coordinates are harmonic, |g|₀² = 2ⁿ ∑_A g_A², and the maximum principle on the interior of a compact K [BPdom, Remark 3.2]
- `CliffordAnalysis/FunctionTheory/PolymonogenicBergmanModule.lean` — the Hilbert modules ML²_k(Ω; Cl_{0,n}) [DB78, §3]: (f, g)_k = ∫_Ω ∑_{j<k} conj(Dʲf) Dʲg; |f(t)|₀ ≤ C‖f‖_k for B̄(t, r) ⊆ Ω, uniformly on compacts [DB78, Theorem 3.2, Corollary 1]; complete, with a reproducing kernel f(t) = (K_k(·, t), f)_k, separable [DB78, Theorems 3.3–3.4]; ML²_i ⊆ ML²_k closed with the same norm [DB78, Proposition 3.1]
- `CliffordAnalysis/FunctionTheory/CKBallSphereMonotone.lean` — the Szegő-type module ML²(∂B_R; Cl_{0,n}), n ≥ 1: for f left monogenic in B_R, ∫_{∂B_r} |f|₀² dS increases in r [DB78, Lemma 4.1], the coordinates being harmonic; ∫_{B_{R'}} |f|₀² ≤ R'‖f‖_{2,R}², so |f(t)|₀ ≤ C(t)‖f‖_{2,R}, uniformly on compacts [DB78, Theorem 4.1, Corollary 1 of Theorem 4.2]; ML²(∂B_R) is a right module, (f, g)_{2,R} = lim_{r→R⁻} (f, g)_{2,r} exists by polarization, τ(f, f)_{2,r} → ‖f‖_{2,R}², and ‖f‖_{2,R} = 0 iff f = 0 [DB78, Theorem 4.2]
- `CliffordAnalysis/FunctionTheory/CKSzegoModule.lean` — ML²(∂B_R; Cl_{0,n}), n ≥ 1, is complete and a right Hilbert Cl_{0,n}-module with reproducing kernel [DB78, Theorem 4.3]: a Cauchy sequence converges locally uniformly to a monogenic limit, Fatou on each sphere bounds the distance; the functions vanishing off B_R form a real Hilbert space for τ(f, g)_{2,R}, and the Riesz theorem represents the bounded evaluation
- `CliffordAnalysis/FunctionTheory/CKBergmanMinimal.lean` — the functions gᵢ of minimal norm in ML²_{k+1}(Ω; Cl_{0,n}) with (Dᵏgᵢ)^{(αⱼ)}(t) = e₀δᵢⱼ, j ≤ i [DB78, §3.3.2]: orthogonal to the f whose spatial derivatives (Dᵏf)^{(αⱼ)}(t), j ≤ i, vanish, mutually orthogonal, with (gᵢ, gᵢ) invertible; for Ω connected ML²_{k+1} = ML²_k ⊕ c(sp_A(gᵢ)) and ML²_k = ∑_{j ≤ k} ⊕ c(sp_A(g_i^{(j)})), through unique continuation of a monogenic function from its spatial derivatives at a point
- `CliffordAnalysis/FunctionTheory/CKFueterPolynomial.lean` — Fueter's formula for Dᵏ in ℝ^{m+1}, Cl_{0,m}-valued: a smooth Q homogeneous of degree d with DᵏQ = 0, k ≤ d + 1, is ∑_{j<k} ∑_s (x₀ʲ/j!)(1/(d−j)!) z_s ∂_s DʲQ, z_l = x_l e₀ − x₀ e_l, through Euler's identity and the decomposition Q = ∑ (x₀ʲ/j!) R_j with R_j monogenic; D^{d+1}Q = 0
- `CliffordAnalysis/FunctionTheory/CKFueterMonogenic.lean` — the Fueter polynomials V_{l₁…l_q} of [DB78, §2.3], (1/q!) times the sum over the distinguishable permutations: left and right monogenic, through W = ∑ t_l z_l with DWᵠ = 0 = WᵠD and polarization; (x₀ʲ/j!)V left and right (j+1)-monogenic [DB78, Proposition 2.4]; Q = ∑_j ∑_l (x₀ʲ/j!) V_l ∂^{p−j}DʲQ/∂x_l over combinations [DB78, Proposition 2.3 and Corollary 1]
- `CliffordAnalysis/FunctionTheory/CKTaylorFueter.lean` — the Taylor series of a left k-monogenic f in Fueter's polynomials near each point, ∑_p ∑_{j ≤ inf(p,k−1)} 1/(j!(p−j)!) ∑_l (x₀ − a₀)ʲ z_l(x − a) ∂_l Dʲf(a) [DB78, Theorem 2.2 (ii)]
- `CliffordAnalysis/FunctionTheory/CKBergmanNonempty.lean` — the sets G_i^{(k+1)}(Ω) of [DB78, §3.3.2], Ω bounded: nonempty, without 0, closed and convex, with an element of minimal norm unique on Ω, through the CK extension ∑ⱼ ((t₀ − x₀)ʲ/j!) Dʲ P of a spatial monomial P = (x − t)^β/β!, killed by D^{|β|+1}, and the locally uniform convergence of spatial derivatives of monogenic functions
- `CliffordAnalysis/FunctionTheory/DiracEigenBergman.lean` — square-integrable eigenfunctions of the Dirac operator, ∂ₓf = λf: |f(t)| ≤ C‖f‖ for B̄(t, r) ⊆ Ω, uniformly on compacts [BSVA, Theorems 1.1–1.2], WL₂(Ω) and WL₂(ℝⁿ, e^{−r²/2}) Hilbert modules with reproducing kernel [BSVA, Theorems 1.3, 2.1], and the bound with the weight e^{−r²/2} for polymonogenic functions [BSVA, Theorem 3.1], through the CK-monogenic lift e^{−λx₀}f(x) and the polyharmonic kernel
- `CliffordAnalysis/FunctionTheory/PolymonogenicNewtonianPotential.lean` — the Newtonian potential of D^{k+1} [BP82]: |g_{k+1}(z)| ≤ C|z|^{k−n}, g_{k+1} ∈ L^∞_loc for k ≥ n and |g_{k+1}|^q ∈ L¹_loc for q(n − k) < n + 1 [BP82, 2.2]; Green's identity with g_{k+1}(· − x) off the ball [BP82, Theorem 4.1]; ψ = (ψD^{k+1}) ∗ g_{k+1} by reversion; the potential Φ = g_{k+1} ∗ ρ is a weak solution of D^{k+1}u = ρ [BP82, Property 3, 5.1] and vanishes at infinity for k < n [BP82, Property 1]; |a^μ − b^μ| ≤ |a − b|^μ [BP82, Lemma 4.15]
- `CliffordAnalysis/FunctionTheory/PolymonogenicNewtonianPotentialSmooth.lean` — the Newtonian potential of an integrable density with compact support is smooth and D^{k+1}Φ = 0 off the support [BP82, Property 1]: the potential Φ_G for a kernel G smooth off 0 has DΦ_G = Φ_{DG} there, and D^{k+1}g_{k+1} = 0 off 0
- `CliffordAnalysis/FunctionTheory/PolymonogenicNewtonianPotentialBound.lean` — L_p bounds and continuity of the Newtonian potential of a density vanishing off a compact S [BP82, Properties 2 (ii), 8]: |Φ(x)| ≤ M‖ρ‖_p everywhere for n + 1 < p(k + 1), pk < n or k = n, by Hölder against the translates of |g_{k+1}|^q; Φ continuous with |Φ| ≤ M‖ρ‖_p on S for k ≥ n, p ≥ 1, or k < n, n + 1 < p(k + 1), by dominated convergence and by uniform limits of cut-off kernels; |Dⁱg_{k+1}(z)| ≤ B|z|^{k−n−i} [BP82, 2.1 (ii), 2.2]; ∫_S |u − x|^{−α}|u − y|^{−β} du ≤ M|x − y|^{n+1−α−β}, M + C|log |x − y||, or M as α + β >, =, < n + 1 [BP82, Lemma 4.10]; for ρ bounded by B and vanishing off S, |Φ| ≤ MB on S and |Φ(x) − Φ(y)| ≤ M₁B|x − y| log(2R/|x − y|) [BP82, Properties 6–7], from |g_{k+1}(a) − g_{k+1}(b)| ≤ K|a − b| ∑ |a|^{−α}|b|^{−β}, α + β = n + 1; |Φ|^r ∈ L¹_loc for r ≥ p, r(n + 1 − (k + 1)p) < p(n + 1) [BP82, Property 2 (i)], by Young's inequality against g_{k+1} cut off to a ball; |Φ(x) − Φ(y)| ≤ C|x − y|^{1−(n+1)/p} for ρ ∈ L_p, p > n + 1, on S and for g₁ everywhere [BP82, Property 5], by Hölder against two radial profiles bounding the kernel difference; Φ ∈ C^k for ρ essentially bounded with compact support, n ≥ 1 [BP82, Property 2 (iii)], the convolution of g_{k+1}, with Dⁱg_{k+1} ∈ L¹_loc for i ≤ k, differentiated k times (`ClassicalAnalysis/SingularKernelConvolution.lean`)
- `CliffordAnalysis/FunctionTheory/PolymonogenicNewtonianPotentialStrong.lean` — for f ∈ C^r(Ω), r ≥ 1, on a bounded open Ω and integrable there, n ≥ 1, Φ = g_{k+1} ∗ f̃ is of class C^{r+k} in Ω with D^{k+1}Φ = f [BP82, 5.2]: g_{k+1} ∗ ρ ∈ C^{k+r} for ρ ∈ C^r with compact support, k derivatives falling on the kernel and r on ρ; f̃ split by a bump near each point; a weak solution of class C^{k+1} is a strong one, by Green's identity on balls and the fundamental lemma of the calculus of variations
- `CliffordAnalysis/FunctionTheory/PolymonogenicNewtonianPotentialHolder.lean` — for ρ α-Hölder on a compact S, 0 < α ≤ 1, and vanishing off S, n ≥ 1, Φ is of class C^{k+1} in S̊ with D^{k+1}Φ = ρ [BP82, Property 4]: a kernel K smooth off 0 with |K(z)| ≤ C|z|^{−n}, |DK(z)| ≤ C|z|^{−n−1} against a Hölder density with compact support gives a C¹ function, the derivatives of the potentials of K cut off near 0 being uniformly Cauchy since ∫ D(K_δ − K_δ′) = 0; DᵏΦ is such a convolution, and near each point of S̊ the density is a bump times ρ, Hölder everywhere, plus a density vanishing near the point
- `CliffordAnalysis/FunctionTheory/PolymonogenicWeakRegularity.lean` — the regularity of weak solutions of D^{k+1}u = f, n ≥ 1 [BP82, Theorem 3.8]: |u|^q ∈ L¹_loc for q(n − k) < n + 1, and u a.e. of class C^k, C^{r+k}, C^∞ for f locally bounded, C^r, C^∞; Weyl's lemma for D^{k+1}, the mollifications being weak, hence strong, solutions reproduced by a polyharmonic radial kernel, so converging uniformly; near each point u is the potential of f cut off plus a smooth function, and the local representatives glue
- `CliffordAnalysis/FunctionTheory/CKBiregular.lean` — biregular functions [BP84]: f(x, y) left monogenic in x and right monogenic in y; Cauchy's formula for right monogenic functions and the mean value theorem, by reversion; Liouville's theorem for D; for biregular f, Cauchy's formula on a product of balls (iterated) [BP84, Theorem 2.6], the mean value theorem [BP84, Corollary 2.7], Liouville [BP84, Proposition 2.11] and Weierstrass [BP84, Theorem 2.12]; F = E ∗ φ is C^p with DF = φ for φ ∈ C^p with compact support [BP84, Lemma 3.1]
- `CliffordAnalysis/FunctionTheory/CKBiregularMaximum.lean` — the maximum modulus theorem for biregular functions, n ≥ 1: if |f|₀ attains its maximum over an open connected Ω, f is constant [BP84, Theorem 2.8], by the maximum principle and the identity theorem slice by slice, without joint continuity; for Ω bounded and f continuous on Ω̄, sup_Ω̄ |f|₀ = sup_∂Ω |f|₀ [BP84, Corollary 2.9], and on ∂Ω_x × ∂Ω_y for Ω = Ω_x × Ω_y [BP84, Corollary 2.10], the maximum principle in each variable passed to the boundary slices by uniform continuity
- `CliffordAnalysis/FunctionTheory/CKBiregularInhomogeneous.lean` — the system D_x f = φ, f D_y = ψ for φ, ψ of class Cᵖ, p ≥ 1, with compact support and φ D_y = D_x ψ has exactly one solution of class Cᵖ with compact support, n ≥ 1 [BP84, Lemma 3.2]: f = E ∗_x φ, a convolution in x with the parameter y, f D_y = E ∗_x (D_x ψ) = ψ by the Cauchy–Pompeiu formula on a large ball, and f(x, ·) right monogenic and vanishing off a compact set for x off supp ψ
- `CliffordAnalysis/FunctionTheory/CKBiregularAnalytic.lean` — a biregular function bounded on the compact subsets of Ω is real-analytic, n ≥ 1 [BP84, Theorem 2.2]: continuous by Cauchy's formula in x and dominated convergence, of class C^∞ as an integral of a smooth kernel over the product of two spheres, and harmonic in all 2n + 2 variables, its slices being harmonic
- `CliffordAnalysis/FunctionTheory/CKBiregularBounded.lean` — locally bounded biregular functions, n ≥ 1: harmonic in all 2n + 2 variables [BP84, Corollary 2.5]; all derivatives of a locally uniformly convergent sequence converge [BP84, Theorem 2.12], through the harmonic functions of ℝ^{2n+2}, whose iterated derivatives converge with them; |f|₀^p plurisubconstant, p ≥ 1 [BPdom, Remark 3.6]; F-convex hulls relatively closed [BPdom, Proposition 2.6 (i)]
- `CliffordAnalysis/FunctionTheory/CKBiregularSeries.lean` — the Taylor series of locally bounded biregular functions, n ≥ 1: in a bi-ball f = ∑_{r,s} P_{r,s} f, the terms biregular and homogeneous of degree (r, s), normally convergent and unique [BP86, Theorem 4.1], grouped by total degree f = ∑_t T_t f, unique [BP86, §4, Remark (ii)], and in a ball of ℝ^{2n+2} both normally convergent [BP86, Proposition 4.2]; biregularity is separate monogenicity of (f, 0) for the actions e_j ↦ T L_{p(e_j)}, T R_{p(e_j)} of Cl_{0,n+1} on Cl_{0,n}², T(a, b) = (−b̂, â), and the series comes from the two-block Taylor theorem
- `CliffordAnalysis/FunctionTheory/CKBiregularExtension.lean` — the Hartogs extension, n ≥ 1: for Ω open and K ⊆ Ω compact with Ω ∖ K connected, a biregular function in Ω ∖ K bounded on its compact subsets extends uniquely to a biregular function in Ω [BP84, Theorem 3.3], by Ehrenpreis's cutoff (1 − φ) f corrected by the solution of D_x g = D_x((1 − φ) f), g D_y = ((1 − φ) f) D_y with compact support [BP84, Lemma 3.2], and the identity theorem on the component of the far points in the complement of K; uniqueness by the identity theorem on the slices; D_x and ·D_y commute on C² functions; every such function in the shell 1/2 < |(x, y)| < 1 extends to the unit ball [BP84, 3.2]
- `CliffordAnalysis/FunctionTheory/CKBiregularLaurent.lean` — the Laurent series of locally bounded biregular functions, n ≥ 1: in a bi-annulus f = ∑ P_{r,s} f + ∑ Q_{r,s} f + ∑ R_{r,s} f + ∑ S_{r,s} f, the terms biregular and homogeneous of degrees (r, s), (−(n+r), −(n+s)), (r, −(n+s)), (−(n+r), s), normally convergent on compact sets and unique [BP86, Theorem 3.1]
- `CliffordAnalysis/FunctionTheory/CKBiregularHartogs.lean` — the Hartogs theorem: a biregular function is real-analytic, for every n [BP84, Theorem 2.4]; for n ≥ 1 it is bounded near each point, after Boman: Baire's theorem in x gives a box on which f is bounded and smooth [BP84, Theorem 2.2], the Taylor coefficients in x are harmonic in y, their complexifications give subharmonic φ_k = k⁻¹ max(−kL, log ‖(c̃_α)_{|α|=k}‖), and Lelong's lemma on a product of ellipses with Hartogs' lemma on a polydisc bounds them uniformly near the point; for n = 0, f is locally constant
- `CliffordAnalysis/FunctionTheory/CKBiregularRepresentation.lean` — the Cauchy–Pompeiu formula for ·D, by reversion; the representation of a C² function f(x, y) on a product of balls by its boundary and volume terms in y and in x, iterated [BP86, Proposition 2.1]
- `CliffordAnalysis/FunctionTheory/CKBochnerMartinelli.lean` — the Bochner–Martinelli kernels K₁ = ȳ/(ω|(x, y)|^{2n+2}), K₂ = x̄/(ω|(x, y)|^{2n+2}): D_y K₁ and K₂ D_x are real and D_y K₁ + K₂ D_x = 0 off the origin [BPbm, Proposition 2.1]; D(φx̄) = (∇φ)x̄ + (n + 1)φ for real φ
- `CliffordAnalysis/FunctionTheory/CKBochnerMartinelliFormula.lean` — the Bochner–Martinelli formula on balls of ℝ^{2n+2} for jointly C¹ f [BPbm, Lemma 2.2, Theorem 2.3]: Stokes' theorem ∫_{∂M} (f ν̃_v g + h ν̃_u k) = ∫_M ((f D_v) g + f (D_v g) + (h D_u) k + h (D_u k)), by the divergence theorem on balls; ∫_{∂M} (f ν̃_v K₁ + K₂ ν̃_u f) − ∫_M ((f D_v) K₁ + K₂ (D_u f)) is f(z) in M̊ and 0 off M, the flux over a small sphere being the mean of f there; dk = δ for test functions [BPbm, Proposition 3.3]; f = T_{∂M} f − T_M ∂̄f inside the ball [BPst, §4, Theorem]
- `CliffordAnalysis/FunctionTheory/CKBiregularSecondCauchy.lean` — the second Cauchy formula and the mean value theorem for biregular functions, of class C^∞ by the Hartogs theorem [BP84, Theorem 2.4] [BPbm, Theorem 3.1, Proposition 3.2], [BPst, §4, Corollary]: the volume term of the Bochner–Martinelli formula vanishes, and f, harmonic on ℝ^{2n+2}, is its mean over balls
- `CliffordAnalysis/FunctionTheory/CKLogarithmExample.lean` — f = ∑ᵢ (ln|wᵢ| + eᵢ arg wᵢ), wᵢ = x₀ + xᵢ₊₁ i, is monogenic off the cuts {xᵢ₊₁ = 0, x₀ ≤ 0}: the multi-valued example of [BPst, §5]
- `CliffordAnalysis/FunctionTheory/QuaternionFueterPolynomial.lean` — Fueter's formula n! Q = ∑ z_{s₁}⋯z_{sₙ} ∂_{sₙ}⋯∂_{s₁}Q for homogeneous monogenic Q : ℝ⁴ → ℍ, z_l = x_l − x₀e_l, and its (k) form [Bra76a, Theorem 6.1] through Q = ∑_{m<k} (x₀ᵐ/m!) R_m with R_m monogenic; local (k)-monogeneity of a homogeneous polynomial is global [Bra76a, Theorem 7.1]
- `CliffordAnalysis/FunctionTheory/QuaternionTaylor.lean` — the second Taylor expansion of a (k)-monogenic f : ℝ⁴ → ℍ near each point, ∑ₙ ∑_{m} ∑_s ((x₀ − a₀)ᵐ/m!)(1/(n−m)!) z_s(x − a) ∂_s Dᵐf(a) [Bra76a, Theorem 9.1 (ii)]: the Taylor terms are (k)-monogenic, D T_{n+1}[g] = (n + 1) Tₙ[Dg], and Fueter's formula expands each
- `CliffordAnalysis/FunctionTheory/QuaternionFueterMonogenic.lean` — Fueter's polynomials (1/n!) ∑_σ z_{l_{σ1}}⋯z_{l_{σn}} are left monogenic, through DWⁿ = 0 for W = ∑ t_l z_l and polarization; a locally uniform limit of series of basic polynomials (x₀ − a₀)ᵐ P_s(x − a) c is (k)-monogenic [Bra76a, Theorem 9.2]
- `CliffordAnalysis/FunctionTheory/QuaternionFueterBasis.lean` — the basic polynomials (x₀ᵐ/m!) P_{l₁…l_{n−m}}, m < k, (l) a combination with repetition of {1, 2, 3}, are a right-ℍ basis of the homogeneous left-(k)-monogenic polynomials of degree n, k ≤ n + 1 [Bra76a, Lemmas 7.2–7.3, Theorem 7.2]
- `CliffordAnalysis/FunctionTheory/QuaternionTaylorUnique.lean` — the second Taylor expansion is unique: two expansions near a in the basic polynomials ((x₀ − a₀)ᵐ/m!) P_r(x − a) have the same coefficients, through the uniqueness of one-variable power series [Bra76a, Remark after Theorem 9.2]
- `CliffordAnalysis/FunctionTheory/QuaternionAnalytic.lean` — f : ℝ⁴ → ℍ is analytic iff its components are real-analytic iff f is C^∞ with |∂ⁿf/∂x_{l₁}⋯∂x_{lₙ}| ≤ n! C₁(K) C₂(K)ⁿ on compacts [Bra76a, Definition 8.1]; the first Taylor expansion f(x) = ∑ₙ (1/n!) ∑_l (x − a)_{l₁}⋯(x − a)_{lₙ} ∂ⁿf(a), absolutely and locally uniformly convergent [Bra76a, §8]
- `CliffordAnalysis/FunctionTheory/FueterQuaternion.lean` — Fueter's theorem in ℍ: for f = α + iβ holomorphic on an open D with f(z̄) = f(z)‾, F(q) = α(q₀, |q|) + (q/|q|)β(q₀, |q|) has D_q Δ_q F = 0 wherever q₀ + i|q| ∈ D [DDG23, (1.1)]; read off Sce's theorem in Cl_{0,3} through the corner ρ : Cl_{0,3} → ℍ and the split ℝ⁴ = ℝ × ℝ³, D_q(ρ ∘ H) = ρ ∘ (∂₀ + D)H and Δ_q(ρ ∘ G) = ρ ∘ ΔG
- `CliffordAnalysis/Literature/Brackx1976KMonogenic.lean` — [Bra76a]'s numbered results as the paper states them: Theorems 1.1, 2.1, 2.2, 4.1, 5.1, 6.1, 7.1, 7.2, 9.1 (i)–(ii), 9.2, Corollaries 2.2 and 4.1, the monogenicity of Fueter's polynomials, Lemmas 7.1–7.3, §3 (i)–(iii), Definition 8.1 and the first Taylor expansion of §8, and the uniqueness of the second Taylor expansion, each proved by one declaration of the library
- `CliffordAnalysis/Literature/Brackx1976NonKMonogenicPoints.lean` — [Bra76b]'s Theorems 1.7 (Weierstrass), 2.1 (i)–(ii) and 2.2 (i)–(ii) (Cauchy-type integrals and their inner and outer series), 3.1–3.3 (Laurent's expansion, term-by-term D, uniqueness), 5.1–5.2 (entire functions, Mittag-Leffler), 6.1 and 7.1–7.3 (residues), with Definitions 4.1–4.4, 5.1 and 7.1, (removable singularities) as the paper states them, f : ℝ⁴ → ℍ, each proved by one declaration of the library
- `CliffordAnalysis/Literature/Brackx1978BehaviourAtInfinity.lean` — [Bra78]'s Definitions 2.1, 3.1–3.4 and 4.1, Theorems 1.1–1.2 (recalled), 2.1–2.3 (Laurent's expansion at ∞, Liouville, the converse) and 4.1 (the residue theorem with ∞), and Examples (i)–(iv) of §5, as the paper states them, f : ℝ⁴ → ℍ, each proved by one declaration of the library
- `CliffordAnalysis/Literature/Brackx1978SeminormedDifferentiability.lean` — [Bra78s]'s results as the paper states them: the setting (§1), Definition 2.1, Lemmas 2.1–2.4, the mean value theorem and Theorem 2.1 with its corollaries (§2), Lemmas 3.1–3.3 and Theorem 3.1 (§3), Propositions 4.1–4.2 and Theorems 4.1–4.2 (§4); with two printed forms refuted
- `CliffordAnalysis/Literature/Brackx1979QuaternionExponential.lean` — [Bra79]'s Theorems 1–2 (recalled), 3 (convergence) and 4 (d/dx exp = exp), Definitions 3–4 and Properties 1–4 of the exponential function, as the paper states them, f : ℝ⁴ → ℍ, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxIntegralForms.lean` — [BraMor]'s Propositions 1.1–1.2 (Stokes, Green), Definition 2.1 and Proposition 2.1 (the areolar derivative), Propositions 2.2–2.3 (Cauchy–Pompeiu inside and outside, the single-layer potential), Propositions 3.1–3.2 and Theorems 3.1–3.2 (Morera's theorem for Dᵏ), Proposition 4.1, Definition 4.2, §4 Remark 1) and Theorem 4.1 (extended (k)-monogeneity), as the paper states them, f : ℝ⁴ → ℍ, each proved by one declaration of the library
- `CliffordAnalysis/Literature/DelangheBrackx1979RegularAtInfinity.lean` — [DB79]'s Proposition 1.1 (A-linear and real-linear functionals), the properties (i)–(iii) of E_k, Definition 3.1 and (3.1)–(3.2) (E_k a fundamental solution of Dᵏ, on both sides), Propositions 3.1–3.2 (Stokes, Green) on balls, Definition 3.2 (i) and the Remark of §3 (regularity at infinity), and Theorems 4.1–4.2 (the representation formulas), as the paper states them, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxQuaternionHilbertModule.lean` — [BraHM]'s §3 (i)–(iii) with the fundamental solution, Theorem 4.1 (Weierstrass), Corollary 4.2 (the representation), Theorem 4.2 (the indicator of Fantappié), Lemma 5.1, Definition 5.1, Lemma 5.2 (i)–(vi), Theorems 5.1–5.2, Corollary 5.1, the reproducing kernel and Lemma 6.4 on A_k(Ω, ℍ), as the paper states them, f : ℝ⁴ → ℍ, each proved by one declaration of the library
- `CliffordAnalysis/Literature/Brackx1974QuaternionHilbertSpaces.lean` — [Bra74]'s Lemmas 2.1–2.2 (A_k closed in A_{k+1} with the same norm), the inner product of §3, Lemmas 3.1, 4.1, 4.2 and 4.5 and Definition 4.3 (K_∞ = lim K_k), as the paper states them, f : ℝ⁴ → ℍ, each proved by one declaration of the library
- `CliffordAnalysis/Literature/DelangheBrackx1978HilbertModules.lean` — [DB78]'s Propositions 1.1–1.6, Theorems 1.1–1.3 (Riesz, projection, Aronszajn–Bergman) and §1.2.2 for Hilbert Cl_{0,n}-modules, Propositions 2.1–2.2, Theorem 2.1 and their Corollaries on balls, the properties of g_k, Propositions 2.3–2.4 with the Corollary to Proposition 2.3, Theorem 2.2, Theorems 3.1–3.4 with the Corollary to Theorem 3.2 and Proposition 3.1, the Remark to Definition 3.1, Lemmas 3.1–3.4 with the Corollary and Theorems 3.5–3.7 with the Corollary, Lemma 4.1 and Theorems 4.1–4.3 with the Corollary to Theorem 4.2, as the paper states them, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxPincket1982NewtonianPotential.lean` — [BP82]'s 2.1 (i)–(iv), 2.2 (A)–(B), Theorem 4.1 inside and outside a ball, the Newtonian potential of 4.2, Properties 1 and 3, Lemma 4.15 and 5.1, as the paper states them, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxPincket1985HartogsTheorems.lean` — [BP84]'s Definition 1.1, Lemma 2.1, Theorems 2.2, 2.4 and 2.6 (iterated), Corollaries 2.5 and 2.7, Proposition 2.11, Theorem 2.12 with its derivatives, Lemmas 3.1–3.2, the example of 3.2 and Theorem 3.3, as the paper states them, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxPincket1986BiregularSeries.lean` — [BP86]'s §1 (DE = ED = δ), Definition 1.1, Proposition 2.1 on balls (iterated), Corollaries 2.2–2.3, Theorem 3.1, Theorem 4.1, Remark (ii) of §4 and Proposition 4.2, as the paper states them, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxEtAl1984CauchyKowalewski.lean` — [BDS84]'s §§2–3, Theorems 1–3 and 6, Propositions 1–2, the Corollary of Definition 4, the CK product (i)–(iv), the exponential function, §7 on the sphere and §8's optimal regions, as the survey states them, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxPincket1984BochnerMartinelli.lean` — [BPbm]'s Proposition 2.1, Lemma 2.2, Theorems 2.3 and 3.1, Propositions 3.2 and 3.3, as the paper states it, each part proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxPincket1985BiregularDomains.lean` — [BPdom]'s Proposition 2.6 (i), (iii)–(v), Propositions 3.3–3.4 and Remarks 3.2 and 3.6, as the paper states them, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxPincket1986BiregularSpecialTopics.lean` — [BPst]'s Theorem and Corollary of §4 and monogenic function of §5, as the paper states it, each statement proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxEtAl1987GeneralizedInverses.lean` — [BDH]'s series of §3.2 and its uniform convergence, as the paper states them, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxVanAcker1989HardySpaces.lean` — [BVA89]'s Lemma 3.1, Theorems 2.7, 2.12, 3.4, 3.5 and 3.6, as the paper states them, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxVanAcker1993ConjugatePoisson.lean` — [BVA93]'s results of §§2–4, 6, 8, as the paper states them, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxEtAl1994BergmanKernels.lean` — [BSVA]'s Theorems 1.1–1.3, 2.1 and 3.1, as the paper states them, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxVanAcker1993BoundaryValues.lean` — [BVAbv]'s §1 factorization ∂ₓ² = −Δₓ, Theorems 2.1–2.2, Corollary 2.1 and Theorem 2.3 (i)–(ii) with the limit λ → 0, as the paper states them, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxEtAl1993ReproducingKernelsSphere.lean` — [BDSVA]'s results as the paper states them: the Lie ball and Lie sphere, the Shilov boundary and Siciak's theorem (§2), the Cauchy–Hua kernel and its reproducing property (§3), Definition 4.1, Lemma 4.1, Theorem 4.1 and Step 4 (§4), the Frobenius type of ∂ₓ − λ and Δₓ + λ², the kernels K_λ and P_{λ²} with their limits λ → 0, and h²_λ a Hilbert module (§5), each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxEtAl2003ConvolutionOperators.lean` — [BDS03]'s results as the paper states them: the facts recalled in §§1–3 with Lemma 3.1 and Proposition 3.2, Propositions 4.1–4.2 on Σ_p^{(2)}, Propositions 5.1–5.3 and Example 1 on W_{λ,p}, and the convolution operators, harmonic distributions and principal values of §6, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxDelanghe2003HarmonicPotentialFields.lean` — [BD03]'s results as the paper and its Corrigendum state them: Lemma 2.1, Theorems 2.1–2.3 with (1.4) and the Remarks, Theorem 3.1 with (3.1)–(3.2), the corrected §4 with Theorems 4.1–4.3 and its Remarks, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxEtAl2018MasslessSpinOne.lean` — [BDeSKS18]'s results as the paper states them: the spinor relations (1)–(7) as corrected, Lemmas 3.1 and 3.3 and the operators as d and d*, Lemmas 4.1–4.3 and 5.1–5.3 and the Fischer decompositions of Theorems 6.1–6.3, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxDeSchepper2004FourierDistributions.lean` — [BDeS04b]'s results as the paper states them: Lemma 3.1, Remark 3.2, the normalizations T*, U* with their values at the exceptional points and their holomorphy, Lemmas 3.3–3.5, Proposition 4.1 for every complex λ, Example 1, the symbols of §5 and Propositions 5.1–5.2, Riesz's and Horváth's kernels of §6, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxDeSchepper2005HilbertDirac.lean` — [BDeS05]'s results as the paper states them: the facts of §2, Lemma 3.1 and the holomorphy of `T*`, `U*`, the Hilbert and Cauchy kernels with their boundary limits and the Plemelj formula, Propositions 4.1–4.3 and Corollaries 4.1–4.2, the Hilbert–Dirac operators, the complex powers of §4.3 through [BDKDE04], the symbols of §5 and Table 1, and Riesz's, Horváth's kernels and `Λ` of §6, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxEtAl2005MultivectorSphericalMonogenics.lean` — [BDKD05]'s results as the paper states them: the facts of §2, Propositions 3.1, 3.8, 3.10, Lemmas 3.2, 3.4, 3.6, Corollary 3.11 and Remarks 3.3, 3.9, 3.12, the finite parts and Lemma 4.1, Propositions 5.1–5.7 on the generalized spherical means, and Propositions 6.1–9.3 on the Dirac operator acting on `T`, `U`, `V`, `W`, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxEtAl2004ComplexDiracPowers.lean` — [BDKDE04]'s results as the paper states them, and those of its second version [BDKDE04b]: the properties of `T*`, `U*` of §3, the Riesz potentials, Theorem 4.1, Lemmas 4.2–4.3, Theorem 4.8, Corollary 4.10, Proposition 5.1 and Remark 5.3, the convolution kernels and the fundamental solutions of `∂^μ` of §6 with Proposition 6.1; [BDKDE04b]'s Proposition 4.1, Remark 4.4, the operators of §6 and §7.4; each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxEtAl2006FourierSpectra.lean` — [BDKD06]'s results as the paper states them: the facts of §2, the finite parts and Remark 1, (3.2)–(3.3), Propositions 1–2, the cases A and B, Theorem 1 and Remark 2, the normalization of §3.3, (4.1), Theorem 2 and (4.2), and the `U*`, `V*` spectra of Proposition 3, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxDeSchepper2004ConvolutionKernels.lean` — [BDeS04c]'s results as the paper states them, and those of its journal version [BDeS04cb]: the Hilbert and Riesz transforms (§1), the facts of §2, `T*_λ`, `U*_λ`, the Riesz potentials, the Hilbert and Hilbert–Dirac kernels with their symbols (§3), `T*_{λ,p}`, `U*_{λ,p}`, the kernels `Pv P_p/r^m`, `Pv ωP_p/r^m`, `Pv P_pω/r^m`, `Pv ωP_pω/r^m` with their cancellation and decompositions (§4); [BDeS04cb]'s Horváth formula, the kernels of `∂`, `−Δ`, `H`, `H∂`, Lemmas 4.1–4.2, Propositions 4.3–4.6, Theorem 4.7, Theorem 5.1, the Fourier symbols of `T`, `U`, `V`, `W`, `Y` and Proposition 5.2; with seven printed forms refuted
- `CliffordAnalysis/Literature/BrackxEtAl2006SpecificFamily.lean` — [BDKD06b]'s results as the paper states them: the facts of §§1–2, the finite parts and Remark 3.1, `W_{λ,p}`, (3.1)–(3.2), Propositions 3.3–3.5, the cases A and B, the normalization `W*_{λ,p}` with `T*`, `U*`, `V*`, Propositions 3.6–3.7 (§3), Lemma 4.1 and its proof, Remark 4.2, Theorem 4.3 and its proof (§4); with two printed forms refuted
- `CliffordAnalysis/Literature/BrackxEtAl2011FamilyRelations.lean` — [BDKDE11]'s summary as the report states it: for each of `T*_{λ,p}`, `U*_{λ,p}`, `V*_{λ,p}`, `W*_{λ,p}` the normalization and exceptional values, the case `p = 0`, the relation to `T*_λP_p`, the Dirac operator and `x` from both sides, the limits at the removable points and the Fourier spectrum; every printed formula holds
- `CliffordAnalysis/Literature/BrackxEtAl2006CalculusScheme.lean` — [BDKDE06]'s results as the paper states them (its preprint "Dancing Clifford distributions", the third version of [BDKDE04]): the facts of §2, the Riesz potentials and their properties (§3), Riesz's kernels, Propositions 4.1–4.2, Definition 4.3, Remark 4.4 and Corollary 4.5 (§4), Proposition 5.1 and Remark 5.3 (§5), the convolution and multiplication operators on `T*`, `U*` and their members of the families (§6), the fundamental solutions of `∂^μ` with Proposition 7.1 (§7), Horváth's `N⃗` (§8); with seven printed forms refuted, all kept from [BDKDE04]
- `CliffordAnalysis/Literature/BrackxEtAl2005HilbertConjugateHarmonic.lean` — [BDKDE05]'s results as the extended abstract states them, and those of its journal version [BDKDE05b]: the line and Bell's planar Hilbert transform (§1), the facts of Clifford analysis (§2), the half space with the Poisson and conjugate Poisson kernels and the Hilbert operator on `L²` (§3), Propositions 4.1–4.3, Definition 4.4 and Examples 4.5–4.7 on Hilbert-like operators, the `K`-transform and the unit ball (§4), the angular conjugate harmonics, the interior and exterior `D`-transforms, Definitions 5.1, 5.4, 5.7, Propositions 5.2, 5.5, 5.8, Examples 5.3, 5.6 (§5) and §6; with three printed forms refuted
- `CliffordAnalysis/Literature/BrackxEtAl2005GeneralizedHilbertTransforms.lean` — [BDKD05b]'s results as the ICNAAM abstract states them, and those of its journal version [BDKD05bb]: the Hilbert transform and its properties P(1)–P(6) (§§1, 4), the facts of Clifford analysis (§2), the normalized families with Lemmas 3.1–3.3 and Proposition 3.4 (§3), the generalized Hilbert kernels of the first kind, their symbols and convolutions (§5.1), the generalized Cauchy kernels with Propositions 5.1, 5.3, 5.4, Corollary 5.5 and Remark 5.6 (§5.2); with eight printed forms refuted
- `CliffordAnalysis/Literature/BrackxEtAl2006Generalized2DHilbertTransforms.lean` — [BDKD06c]'s results as the report states them: the geometric algebras `ℝ₂`, `ℝ₃` and the Hardy isomorphism (§2), the families `T`, `U`, `V`, `W` with their normalizations and Propositions 3.2–3.5 (§3), the 2D Hilbert transform with P(1)–P(6) and the Plemelj–Sokhotzki formulae (§4), the generalized Hilbert kernels of the first kind with (5.1)–(5.3) and Examples 5.1–5.2 (§5.1), the generalized Cauchy kernels with Propositions 5.3, 5.5, 5.6, Lemma 5.4, Example 5.7 and Remark 5.8 (§5.2); with fourteen printed forms refuted
- `CliffordAnalysis/Literature/BrackxEtAl2007HilbertRadon.lean` — [BDKD07]'s results as the paper states them: the Clifford setting (§2), the four families with their normalizations (§3), the Hilbert transform with P(1)–P(6) (§4.1), the generalized Hilbert transforms (4.2)–(4.5) (§4.2), the Radon transform with (5.1), Lemmas 5.1–5.2, Propositions 5.3–5.5 and (5.4)–(5.13) (§5), Example 6.1 (§6); with three printed forms refuted
- `CliffordAnalysis/Literature/BrackxEtAl2004SphericalMeans.lean` — [BDS04]'s results as the paper states them: the finite parts and pseudofunctions with Lemma 1.1 (§1), the spherical means and Propositions 3.1–3.3, Proposition 4.1, Propositions 5.1–5.2, the specific distributions of §6, Lemmas 7.1–7.2 and the §7 calculus, Propositions 8.1–8.8, the distributions T_{λ,p}, U_{λ,p}, V_{λ,p} with Example 9.1, and Propositions 10.1–11.5 with their examples, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxDeSchepper2009HilbertTransformSphere.lean` — [BDeS09]'s Plemelj–Sokhotzki formulae (3.2)–(3.4), Theorem 4.1, Lemmas 4.2–4.3, Proposition 4.4, the consequences of §4, the kernels and harmonic extensions of §5, (6.5), Definitions 7.1 and 7.3 and Propositions 7.2 and 7.4, as the paper states them, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxEtAl2006NewHilbertTransformSphere.lean` — [BDeSE06]'s results as the paper states them: the half plane (§1), the Clifford setting, the spherical form of `Δ`, the outer spherical monogenics and the decomposition (2) (§2), Definition 1, Theorem 1 and the steps (A)–(C) (§3), the expansions, the potential and harmonic complement, the Gegenbauer forms of `P_k`, `Q_k`, Definition 2 and Theorem 2 with its proof (§4), Definition 3, Theorem 3 and remarks (i)–(ii) (§5); with six printed forms refuted
- `CliffordAnalysis/Literature/BrackxDeSchepper2008HilbertTransformHypersurface.lean` — [BDeS08]'s results as the paper states them: the Clifford setting (§2), the Cauchy integral, Plemelj–Sokhotzki and `H` (§3), the double-layer potential (§4), the Hardy spaces and Theorem 5.1 (§5), the Szegő kernel with Propositions 6.1–6.5 and Corollary 6.6 (§6), the Kerzman–Stein operator (§7), the second orthogonal decomposition (§8), the extension of the normal with Lemma 9.1, Proposition 9.3 and Remark 9.4 (§9); with six printed forms refuted
- `CliffordAnalysis/Literature/BrackxEtAl2008MonogenicProjections.lean` — [BDeSES08]'s results as the paper states them: the Fischer decomposition, the monogenic projection and its constants, the other projections and the harmonic projection (Introduction), the Fischer diagram, the `𝔬𝔰𝔭(1|2)` relations, the Casimir operator, (1), Theorems 1 and 1A (pp. 2–3), the inversion, the dual diagram, Theorem 2, the Lemma and (3)–(4) (pp. 3–4); with six printed forms refuted
- `CliffordAnalysis/Literature/BrackxEtAl2008CylindricalFourierSpectrum.lean` — [BDeSS08]'s results as the paper states them: the toolkit, the basis (1) and its Laguerre form (2), Theorem 1 and Corollary 1, Definition 1 and the cylinders, the boundedness of the spectrum, (3) and the parity of its terms, A) with (4), [MOS], the integral of [4], the series after (4) and (5), Remark 1 with [GR], B), and the odd-degree basis elements
- `CliffordAnalysis/Literature/BrackxEtAl2007MetricHilbertTransform.lean` — [BDKD07b]'s results as the paper states them: the metric dependent Clifford toolbox (§2), the anisotropic Plemelj–Sokhotski formulae (§3), the anisotropic Hilbert transform, (3), the anisotropic Fourier transform and (P1)–(P6) with (4) (§4), the mother metric (§5); with six printed forms refuted
- `CliffordAnalysis/Literature/BrackxEtAl2009DiscreteFunctionTheory.lean` — [BDeSSV09]'s results as the paper states them: the forward and backward Clifford bases, (2.1) and the umbrella (§2), the oriented boundary, discrete monogenicity and Example 3.2 (§3), Lemmas 4.1–4.3, Theorem 4.4, Corollary 4.5, Theorems 4.6–4.7, Lemma 4.8, (4.1)–(4.7) and Proposition 4.9 (§4); with five printed forms refuted
- `CliffordAnalysis/Literature/BrackxEtAl2009DiscreteOverview.lean` — [BDeSSV09b]'s results as the paper states them: the setting (§1), Definitions 1–2, (2)–(3), the metric scalars, `∂²` and the metric tensor (§2), the complex structure and the Witt basis (§3), the oriented boundary and Definition 3 (§4), Lemmas 1–4, Theorems 1–3, Corollary 1, (4)–(9) (§5), Lemma 5, Corollaries 2–5, Propositions 1–2, Theorem 4, Definition 4 (§6), (10)–(11), the umbrella, `M̃` and Remark 1 (§7); with three printed forms refuted
- `CliffordAnalysis/Literature/BrackxDeSchepper2004ConjugateHarmonicSpherical.lean` — [BDeS04]'s Lemma 1, the commutations of §3 and Example 3, as the paper states them, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxEtAl2005CliffordOrthogonalPolynomials.lean` — [BDeSS05]'s results as the paper states them: the relations of the Clifford–Heaviside functions (§2), the Proposition (ii)–(iv), Types 1 and 2 (§3), the generalized Clifford–Hermite (§4), Clifford–Laguerre (§5) and half-range Clifford–Hermite polynomials (§6), each proved by one declaration of the library, and the printed β₁ of §6 with its failure
- `CliffordAnalysis/Literature/BrackxEtAl2005CliffordFourierTransform.lean` — [BDeSS05b]'s results as the paper states them: the Clifford setting and the Clifford–Hermite basis with (1)–(3) (§2), the Fourier transform with (4)–(5) (§3), Proposition 1 and its proof (§4.1), Definition 1, Proposition 2, Corollary 1, (6), the integral representation, the inverses and the diagram (§4.2), Propositions 3 and 4 (§5), each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxEtAl2005DifferentialForms.lean` — [BDS05]'s results as the paper states them: multivector functions (§2), differential forms (§3), the identification with its two tables, Lemmas 4.1–4.2 and Corollaries 4.3–4.9 (§4), Propositions 5.1–5.2, Lemmas 5.3–5.6, Corollary 5.7, Theorems 5.8–5.9 and Remark 5.10 (§5), the Euler operator route to the Poincaré lemma and Remark 6.1 (§6), and §7; with nine printed forms refuted
- `CliffordAnalysis/Literature/BrackxEtAl2006TwoDimensionalCliffordFourier.lean` — [BDeSS06]'s results as the paper states them: the Clifford setting of the plane (§2), the transform (§3), Lemmas 4.1–4.3 with (1), (2) and the kernel (§4), Theorems 5.1–5.4, Propositions 5.1–5.4, Corollary 5.1, Lemmas 5.1–5.2, (3)–(6), the Ebling–Scheuermann transform and the box function (§5), vector fields (§6), Proposition 7.1 (§7); with one printed form refuted
- `CliffordAnalysis/Literature/BrackxEtAl2006CliffordHermiteMonogenicOperators.lean` — [BDeSS06b]'s results as the paper states them: the homogeneous and monogenic decompositions (1)–(2) (§1), Clifford differential operators (§2), the space `𝓜`, (3)–(5), Propositions 1–2 (§3), the Definition, Remarks 1–4, Propositions 3–5 with (6)–(7) and the Theorem (§4), the CHM-decompositions of `eⱼ`, `x`, `∂`, `xⱼ`, `∂ⱼ` with Lemmas 1–3 (§5)
- `CliffordAnalysis/Literature/BrackxEtAl2006CliffordHermitePolynomialFramework.lean` — [BDeSS06c]'s results as the paper states them: the Fischer decomposition (§1), the Clifford setting (§2), the spaces `H_{s,k}` and Propositions 3.1–3.2 (§3), Definition 4.1, Remark 4.1, Propositions 4.1–4.2 and Theorem 4.1 (§4), the decompositions of `eⱼ`, `∂_{xⱼ}`, `x`, `xⱼ` with Lemmas 5.1–5.2 (§5)
- `CliffordAnalysis/Literature/BrackxEtAl2003HermiteTransform.lean` — [BDeSS03]'s results as the paper states them: the one-dimensional (§2) and higher dimensional (§3) Hermite transform, the Clifford setting (§4), zonal monogenics, the Proposition and the Clifford expansion of the filter functions (§5), the Clifford–Hermite transform with (5), (6), (10) (§6), the generalized Clifford–Hermite transform (§7), the Clifford–Hermite wavelet transform with (7)–(9) (§8), the benchmark signals (§9); with ten printed forms refuted
- `CliffordAnalysis/Literature/BrackxEtAlQuaternionHermiteTransform.lean` — [BDeSSqh]'s results as the paper states them: the one-dimensional Hermite transform (§2), quaternionic analysis in `ℝ³` (§3), the `ℍ`-Hermite polynomials and transform (§4), the one-dimensional and `ℍ`-Hermite wavelet transforms with (7), (8) (§5), the connection (9) (§6), the benchmark signals (§7); with four printed forms refuted
- `CliffordAnalysis/Literature/BrackxEtAl2010CliffordFourierKernel.lean` — [BDeSS10]'s results as the paper states them: the Clifford setting and the Clifford–Hermite basis with (1)–(4) (§2), the Clifford–Fourier transform with (5)–(6) (§3), the Fourier–Bessel transform with Propositions 1–2 and its spectra (§4), the eigenvalues, (7)–(9) and Remark 1 (§5), Theorem 1 and the closed forms with (10)–(12) (§6)
- `CliffordAnalysis/Literature/BrackxEtAl2010CylindricalFourier.lean` — [BDeSS10b]'s results as the paper states them: the Clifford toolkit, the basis (1), Theorem 1 and Corollary 1 (§2), the Clifford–Fourier transform (§3), Definition 1, Proposition 1, Theorem 2, Proposition 2 and the spectrum with (2)–(4), [GR, 7.311.3], Watson's theorem and the four closed forms (§4), distributions on the sphere and the geodesic triangle (§5)
- `CliffordAnalysis/Literature/BrackxEtAl2017RadialDerivativeDelta.lean` — [BSV17]'s numbered results of §3 as the paper states them, its formal rules read relationally (the values the unique solutions of the relations the paper uses, and satisfying them): Eδ = −mδ, Γδ = 0 in components and the cartesian derivatives ⟨∂ˢⱼδ, φ⟩ = (−1)ˢ∂ˢⱼφ(0) (§2), r²δ = 0, r²∂ⱼδ = 0 and r²Δδ = 2mδ of the proof of Proposition 1, Propositions 1–2 with Remarks 1–2, the scalar formula of Corollary 1, Corollary 2, the identities (i)–(iv) before Proposition 3 (in components) and Proposition 3 (i), each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxEtAl1982CliffordAnalysis.lean` — [BDS82]'s results the paper's headline theorems cite, as the book states them: the product rule (1.1) of the monomials e_A e_B = (−1)^{n(A∩B)}(−1)^{p(A,B)} e_{A△B} (1.3) and their conjugation ē_A = (−1)^{n(A)(n(A)+1)/2} e_A (1.10), the Cauchy kernel E(x) = x̄/(ω_{m+1}|x|^{m+1}) left and right monogenic in ℝ^{m+1} ∖ {0} and vanishing at infinity (8.8 (i)), the mean value theorem (9.7) and the decomposition S_k = P_kS_k + Q_{k−1}S_k of the surface spherical harmonics (28.8), each proved by one declaration of the library, and the printed Rodrigues formula of 11.1.2 with its failure
- `CliffordAnalysis/Literature/DelangheEtAl1992SpinorValuedFunctions.lean` — [DSS92]'s results the paper's headline theorems cite, as the book states them: the properties (1), (3) and (4) of the fundamental solution E(x) = x̄/(A_{m+1}|x|^{m+1}) and the mean value theorem of II.0.2.2, the orthogonality of spherical monogenics and L²(S^m) = ⨁̂ (M⁺(k) ⊕ M⁻(k)) of II.1.3 (Theorems 1.3.1, 1.3.2 (iii)–(iv), 1.3.4), the Taylor expansion of II.1.6.3 and the CK Fischer decomposition of III.2.2 (Theorem 2.2.3), each proved by one declaration of the library, and five printed forms of its errata with their failures
- `CliffordAnalysis/Literature/Brackx2019RadialAngularDerivatives.lean` — [Bra19]'s results as the paper states them: (2), φ(0) = ⟨δ, φ⟩ = Σ⁰[φ](0), the vanishing odd radial derivatives of the spherical mean Σ⁰[φ] at the origin (§1), Lemma 1 in the direction from V to D(ℝ^m) (after Helgason), the one-to-one correspondence D(ℝ^m) ↔ Ω(ℝ^m; ℝ^m) of §3, (6), (7), the associated distribution ˢU^∧, T^{∨∧} = T, ˢS^{∧∨} = ˢS, Proposition 1 and Example 1 with (8), ⟨δ^∨, ωφ⟩ = −φ(0)
- `CliffordAnalysis/Literature/DeMartinoEtAl2023FueterSceQian.lean` — [DDG23]'s results as the paper states them: Fueter's theorem (1.1) in ℍ, Sce's theorem (1.2), the representation formula and the slice extension theorem (Theorems 2.4, 2.6, (2.6)), the generalized CK extension with its Bessel form (Theorem 2.10, (2.8)), the Fueter–Sce–Qian theorem (Theorem 3.2, odd m and every dimension) and τ_m : SM(Ω) → AM(Ω) for odd m, Lemma 4.1, τ_m ∘ S = γ_m GCK ∘ ∂^{m−1} (Theorems 4.2 and 4.7, the first equality of 4.2 in ((1/r)∂_r)^{(m−1)/2}) with Remark 4.8, Theorem 4.4 for odd m, the Kelvin inversion (Lemma 4.5), the monogenic monomials as generalized CK extensions (Proposition 4.6), the Appell polynomials (4.8) with its bars exchanged and Corollary 4.9 (odd m and every dimension), the plane wave decompositions (Theorems 5.2–5.3, the first equality of 5.2 in exp(⟨ω, x⟩ω∂_{x₀}), (5.3), Corollary 5.4, Remark 5.5), and the heat equation, the Segal–Bargmann transform and the coherent state transforms of §6 (Theorems 6.3, 6.5, 6.7, Lemma 6.6)
- `CliffordAnalysis/Literature/BrackxEtAl2006DistributionsOverview.lean` — [BDKS05]'s results as the overview states them: (1.1), Proposition 1.1, the residues at μ = −n and the normalization by Γ(μ + 1) for the finite part Fp x₊^μ, and at p = 0 the spherical means of Propositions 3.3 and 3.4 (i)–(iii), ∂T_λ = λU_{λ−1} and ∂U_λ = −(λ + m − 1)T_{λ−1} of Proposition 4.2, the reduction of §4 and Remark 5.5 for λ > −m, U_{0,0} = ω (Example 4.3), the fundamental solutions of ∂, Δ and their powers ∂^{2l}, ∂^{2l+1} (Example 4.4), U_{−m} = Pv ω/r^m (Example 4.5), and Theorem 5.1 with the limit (5.1): the holomorphy of T_λ, its residues a_mΔ^lδ/((2l)! C(l)) at λ = −m − 2l and the removable points of CASE A.
- `CliffordAnalysis/Literature/Brackx2024SignumTransforms.lean` — [Bra24b]'s results as the manuscript states them: (1), (2), the Fourier rules (3) F[∂_{x_j}f] = 2πi y_j F[f] and (4) F[x_j f] = −(1/2πi)∂_{y_j}F[f] and the Fourier symbols (i) F[E_x f] = −(E_y + m)F[f], (ii) F[L_{jk} f] = L_{jk}F[f] and (iii) F[Δ_x f] = −4π²|y|²F[f] for Schwartz functions, T^{∨∧} = T, ˢS^{∧∨} = ˢS and Proposition 1 for signumdistributions, the fundamental solutions (i)–(ii) of p. 6, F[T_λ] and the signumFourier transform G[ˢU_λ] of Example 9 on the strip −m < λ < 0, Definition 3 G[ωT] = ξF[T], and Proposition 8 ⟨G[ωT], ξφ⟩ = ⟨ωT, G⁻¹[ξφ]⟩ with G invertible
- `CliffordAnalysis/Literature/Sommen1988PlaneWaves.lean` — [Som88]'s results as the paper states them: the left and right monogenic plane waves and plane-wave powers of §1, Lemma 1 (m ≥ 2), Proposition 2 for 𝒞^±_α and 𝒮^±_α, Theorem 1 on both half spaces, Theorem 2, the recurrences, closed forms and Gamma forms of the constants C_k(α), S_k(α), their entireness, S_k(l) = 0 and C_k(l) = 0 at natural l, the formulas and the vanishing of Proposition 4, Lemma 2, Theorem 3, and the plane wave decompositions of the Cauchy kernel x̄/|x|^{m+1} in even and odd dimension (Corollary 1, p. 111)
- `CliffordAnalysis/Literature/Fischer1918Differentiationsprozesse.lean` — [Fis18]'s results as the paper states them, for real polynomials: in the Einleitung the operator R = ∑ fᵢ f̄ᵢ(∂), the normalized representation M = R F of p. 3 with its uniqueness and the normalization F ≡ 0, (1), the Spaltungssatz F = M + Φ of p. 4 with its uniqueness, and the explicit splitting M = (a₁R + ⋯ + a_rRʳ)F of p. 5; in §4 the special polar processes (33)–(36), the Hauptfaltung, Sätze 19 and 20 through (38), (40), s₂, r₂ and (25*), (25) with their Verschärfungen; in §5 the weights of isobaric functions, the finiteness and vanishing of the isobaric Scharen, and §5 III, f(∂) isobaric if and only if f is, as is its transpose f(x); in §6 I the decomposition (44) with its uniqueness, the bijection (45), f(∂) onto, the bijection M ↦ f̄(∂)M of the multiples of f, the constants for R = BA, S = AB and the solution of (45); in §6 II (46)–(49), R bijective on each weight of the ideal and the bijection of ((N)), the formulas for (46) and (47), the Spaltung F = M + Φ with the formula M = (a₁R + ⋯ + a_rRʳ)F of p. 41, the criterion M ≡ 0 ⇔ (48), the Spaltung of systems Gᵢ = Nᵢ + Ψᵢ with its formula, and the two consequences of Satz 16; §6 III and (50); and Satz 23, (58)
- `CliffordAnalysis/Literature/BrackxEtAl1989HarmonicMonogenicDecomposition.lean` — [BCRS89]'s results as the paper states them: the harmonic decompositions (1) and (2) with the Fischer inner product, the Proposition 𝒫_k = 𝓜_k ⊕ x𝒫_{k−1} and the monogenic decomposition (3), the polyharmonicity of the components of an (l)-monogenic function, the polymonogenic decomposition (4), the pseudo-metric decompositions and (a)–(d) of §4, and the inversions of Δ, D, Δ̃ and D̃ of §5 with their degrees, each proved by one declaration of the library
- `CliffordAnalysis/Literature/BrackxEtAl2010FischerDecompositions.lean` — [BDS10]'s numbered Euclidean results as the paper states them: the harmonic Fischer decomposition (4) with (1) and the irreducibility and inequivalence of the H_k under O(m), the U(n)-invariant polynomials of §3, the monogenic one (6) with (2), H_k = M_k ⊕ X M_{k−1} (7) with (3) and its projection, and the Euclidean dimension counts of §7, with both closed forms of h_k, for real- and Cl_{0,m}-valued polynomials
- `CliffordAnalysis/Literature/Delanghe2007RieszSystem.lean` — [Del07]'s numbered results as the paper states them: the Riesz system (1.3) and (1.4), the dimensions (2.1) with the closed form of N(m + 1; k + 1), the potential (2.2), Lemma 2.1 for ∂ₓ and D̄ₓ, the lift (2.3) with its correction x²u′ and its formula, the basis algorithm for the harmonics and the monogenics, (3.3)–(3.7), Lemma 3.1 in every degree, F_α = V_α/α!, Lemma 3.3, Corollary 3.2, Theorems 3.4 and 3.5 as printed, and Remarks 1, 3–6 and 7 (corrected)
- `CliffordAnalysis/Literature/BrackxEtAl2002ConjugateHarmonic.lean` — [BDS02]'s numbered results as the paper states them: §2 (solutions of (7) are harmonic, V + W(x) is conjugate), Definition 2's examples (corrected), Theorem 1 (the potential and the conjugate for polynomials, the conjugate for smooth U on normal domains, and (i)–(iii) with the paper's potential H = ∫_{x₀*}^{x₀} U − h), the uniqueness of p. 1558 and Corollary 1, conjugacy through the system (7)
- `CliffordAnalysis/Literature/MalonekRen2002Almansi.lean` — [MR02]'s numbered results as the paper states them: Almansi's theorem, (6), (8), (9)–(10), the outer monogenic of p. 1546, Theorem 2.1 with the formulas (4), Lemmas 3.1–3.3 (3.2 at C²), (14), Q_k H₁ = H₁ of (15), D(xg) = −2R_{n/2}g of (19) and the formulas (20), Theorem 4.1 and Lemma 4.1 (corrected) for Cl_{0,n}-valued functions on star-like domains
- `CliffordAnalysis/Literature/Sommen2000FueterTheorem.lean` — [Som00]'s Theorem 1 as the paper states it: for odd m, f holomorphic and Pₖ spherical monogenic of degree k, Δ^{k+(m−1)/2}[f(x₀ + x)Pₖ] left monogenic
- `CliffordAnalysis/Harmonic/UniqueContinuation.lean` — identity theorem, hyperplane unique continuation
- `CliffordAnalysis/Examples/CliffordGegenbauer.lean` — The Clifford–Gegenbauer ball pairing on the line
- `CliffordAnalysis/Examples/CliffordHermite.lean` — witness to source's Hermite sign error
- `CliffordAnalysis/Examples/HermiteNorm.lean` — Hermite norms checked by hand

</details>

#### The Kelvin transform and outer spherical harmonics

`CliffordAnalysis/Spherical/Kelvin.lean` works on `ℝⁿ∖{0}` with
`ρ = |x|² = ∑ᵢxᵢ²`, so `|x|ᵃ = ρ^{a/2}`. For `h` merely `C²` near `x ≠ 0`,

```math
\Delta(\rho^bh)=\rho^b\,\Delta h+\rho^{b-1}\bigl(2b(2b+n-2)\,h+4b\,Eh\bigr)
\qquad(\texttt{CliffordAnalysis.smoothLaplacian\_rpow\_smul\_apply}),
```

and for `h` positively homogeneous of real degree `k` near `x` the **radial-power lemma**

```math
\Delta(|x|^ah)=|x|^a\,\Delta h+a(a+n-2+2k)\,|x|^{a-2}h
\qquad(\texttt{CliffordAnalysis.smoothLaplacian\_rpow\_smul\_of\_homogeneous}).
```

For every homogeneous harmonic polynomial `hₖ` of degree `k` the **outer spherical harmonic**
`|x|^{2−n−2k}hₖ` (`CliffordAnalysis.outerSphericalHarmonic`) is harmonic on
`ℝⁿ∖{0}` (`CliffordAnalysis.smoothLaplacian_outerSphericalHarmonic`) and
homogeneous of degree `2−n−k` (`CliffordAnalysis.outerSphericalHarmonic_smul`); for `n ≥ 1` and
`hₖ ≠ 0`, `|x|ᵃhₖ` is harmonic off the origin exactly when `a = 0` or `a = 2−n−2k`
(`CliffordAnalysis.smoothLaplacian_rpow_smul_eqOn_zero_iff`). The outer spherical harmonics of degree
`k` form the space `{|x|^{2−n−2k}h:h ∈ 𝓗ₖ}`
(`CliffordAnalysis.outerSphericalHarmonicSubmodule`), of dimension `dim 𝓗ₖ` for
`n ≥ 1` (`CliffordAnalysis.finrank_outerSphericalHarmonic`); for `n = 0` the map
`h ↦ |x|^{2−n−2k}h` is zero.

The **Kelvin transform** `K[u](x) = |x|^{2−n}u(x/|x|²)` (`CliffordAnalysis.kelvinTransform`) is an
involution off the origin (`CliffordAnalysis.kelvinTransform_kelvinTransform`), sends a function
homogeneous of degree `k` to `|x|^{2−n−2k}` times itself
(`CliffordAnalysis.kelvinTransform_of_homogeneous`), and satisfies **Kelvin's formula**

```math
\Delta(K u)(x)=|x|^{-4}\,K(\Delta u)(x)\qquad(x\ne0)
\qquad(\texttt{CliffordAnalysis.smoothLaplacian\_kelvinTransform\_apply})
```

for `u` merely `C²` near `x/|x|²` — in the source's form, for `m ≥ 2` in `ℝ^{m+1}`,
`Δₓu(x) = |x′|^{m+3}Δ_{x′}[|x′|^{1−m}u(x′/|x′|²)]` [DSS92, II.0.2.5, p. 155];
here for every `n`. With `σ(x) = x/|x|²`,
`Δ(u∘σ) = ρ⁻²(Δu)∘σ+((4−2n)/ρ)(Eu)∘σ`
(`CliffordAnalysis.smoothLaplacian_comp_inversionMap_apply`), from the first-order chain rule of
`Smooth/Inversion.lean`. If `u` is `C²` and harmonic on an
open `Ω`, then `K[u]` is harmonic on `{x ≠ 0:x/|x|² ∈ Ω}`
(`CliffordAnalysis.kelvinTransform_smoothLaplacian_eqOn_zero`), and its coordinates are harmonic
there in mathlib's sense (`CliffordAnalysis.kelvinTransform_harmonicOnNhd`). For a harmonic
polynomial `h = ∑ₖhₖ`, `K[h] = ∑ₖ|x|^{2−n−2k}hₖ` off the origin is harmonic there
(`CliffordAnalysis.kelvinTransform_realize_eq_sum`,
`CliffordAnalysis.smoothLaplacian_kelvinTransform_realize`), and the outer spherical harmonics of
degree `k` are exactly the Kelvin transforms of `𝓗ₖ` off the origin
(`CliffordAnalysis.mem_outerSphericalHarmonic_iff`). The monogenic inversion is `K` followed by
left multiplication by `x/|x|²`: `I*f(x) = (x/|x|²)K[f](x)`
(`CliffordAnalysis.smoothInversion_eq_ι_mul_kelvinTransform`). For `n = 2`, `|x|^{2−n} = 1` and
`K[u] = u∘σ` (`CliffordAnalysis.kelvinTransform_two`); nothing above excludes `n = 1`.

**The outer spherical harmonics are all of them.** For `n ≥ 2`, a function smooth and harmonic
on `ℝⁿ∖{0}` and positively homogeneous there of degree `2−n−k` is
`|x|^{2−n−2k}hₖ` there, with `hₖ` a `Cl_{0,n}`-valued homogeneous harmonic
polynomial of degree `k`, and conversely
(`CliffordAnalysis.smoothHarmonicHomogeneous_iff_eqOn_cliffordOuterSphericalHarmonic`,
`CliffordAnalysis/Spherical/OuterHarmonic.lean`) — the harmonic analogue of
`M⁻(k) = I*M⁺(k)`. A function smooth and harmonic on `ℝⁿ∖{0}` and
homogeneous of natural degree `k` is a homogeneous harmonic polynomial there
(`CliffordAnalysis.exists_homogeneousHarmonic_eqOn`).

**Removable singularities.** For `n ≥ 3` and `u` harmonic on an open set containing `0`,
`K[u]` is harmonic on the inverted set and vanishes at infinity
(`CliffordAnalysis.kelvinTransform_harmonic_and_tendsto_cocompact`), the forward half of [DSS92,
II.0.2.5, p. 155]. Conversely, if `K[u]` is `C²` and harmonic outside `B̄(0,1/R)` and
tends to `0` at infinity, then `u`, its value at `0` corrected, is harmonic in `B(0,R)`
(`CliffordAnalysis.exists_update_harmonicOnNhd_of_kelvinTransform`,
`CliffordAnalysis/Harmonic/RemovableSingularity.lean`); in the plane the same holds when
`K[u](y)/log|y| → 0` at infinity
(`CliffordAnalysis.exists_update_harmonicOnNhd_of_kelvinTransform_two`). The removable
singularity theorem holds for `n ≥ 3` and any function harmonic on `B(0,R)∖{0}` with
`|x|^{n−2}u(x) → 0` (`CliffordAnalysis.exists_harmonicOnNhd_update_of_punctured`), and in the plane
for `u(x)/log|x| → 0` (`CliffordAnalysis.exists_harmonicOnNhd_update_of_punctured_two`). The
Newtonian potential `|x|^{2−n}` is harmonic off the origin, and for `n ≥ 3` a harmonic function
on a punctured ball that is `o(|x|^{2−n})` at the centre and at most `0` in the limit at the
outer sphere is at most `0`
(`ClassicalAnalysis.harmonicOnNhd_norm_sq_rpow`, `ClassicalAnalysis.le_zero_of_harmonicOnNhd_punctured`,
`ClassicalAnalysis/NewtonianPotential.lean`). A bounded singularity is removable in every
dimension `n ≥ 2` and at any point (`CliffordAnalysis.exists_harmonicOnNhd_update_of_bounded`,
`CliffordAnalysis.exists_harmonicOnNhd_update_of_bounded_at`), and so for monogenic
functions: a `C²` function with `Df = 0` on `Ω∖{0}`, bounded near `0`, becomes
monogenic on `Ω` once its value at `0` is corrected [BDS82, 12.3.9, p. 98]
(`CliffordAnalysis.exists_update_smoothDirac_eqOn_zero_of_bounded`,
`CliffordAnalysis/Harmonic/MonogenicSingularity.lean`; at any point,
`CliffordAnalysis.exists_update_smoothDirac_eqOn_zero_of_bounded_at`). A bounded harmonic or
monogenic function on `ℝⁿ∖{0}` is constant
(`CliffordAnalysis.eq_of_harmonicOnNhd_compl_zero_of_bounded`,
`CliffordAnalysis.eq_const_of_smoothDirac_eq_zero_of_bounded_compl`). The harmonic form of the
Laurent expansion outside a ball [DSS92, II.1.6.4, Theorem 2]: for `n ≥ 3`, a function harmonic on
`|y| > ρ` and tending to `0` at infinity is `∑ₖ|y|^{−(n−2+2k)}hₖ(y)` there, `hₖ` the
homogeneous Taylor terms at `0` of its Kelvin transform, normally convergent on `|y| ≥ ρ′`
for every `ρ′ > ρ`
(`CliffordAnalysis.exists_hasSum_outer_of_harmonic`, `CliffordAnalysis/Harmonic/OuterExpansion.lean`);
the Taylor series of a harmonic function converges on every ball in its domain
(`CliffordAnalysis.hasSum_iteratedFDeriv_of_harmonicOnNhd_ball`). **The Laurent expansion outside a
ball** [DSS92, II.1.6.4, Theorem 2, p. 189]: for `n ≥ 3`, a `C²` function with `Dg = 0` on
`|y| > ρ` and `g → 0` at infinity is `∑ⱼy |y|^{−n−2j}Bⱼ(y)` there, `Bⱼ` homogeneous
monogenic of degree `j` — a series of outer spherical monogenics, normally convergent on
`|y| ≥ ρ′` for every `ρ′ > ρ`
(`CliffordAnalysis.exists_hasSum_outerMonogenic`, `CliffordAnalysis/Harmonic/OuterExpansion.lean`); for `g → c` at
infinity, `g = c+∑ⱼy|y|^{−n−2j}Bⱼ(y)` [BDS82, 12.1.3, p. 86] (`CliffordAnalysis.exists_hasSum_outerMonogenic_add_const`).
In the plane, for `g(y)/log|y| → 0` at infinity, the harmonic expansion is
`∑ₖ|y|^{−2k}hₖ(y)` and the monogenic one `c+∑ⱼy |y|^{−2−2j}Bⱼ(y)`, `c` a constant,
both normally convergent (`CliffordAnalysis.exists_hasSum_outer_of_harmonic_two`,
`CliffordAnalysis.exists_hasSum_outerMonogenic_two`). So a monogenic function vanishing at infinity
is `O(|y|^{1−n})` for `n ≥ 3`, the rate of the Cauchy kernel, and in the plane
`g−c = O(|y|⁻¹)` (`CliffordAnalysis.exists_norm_le_of_outerMonogenic`,
`CliffordAnalysis.exists_norm_sub_le_of_outerMonogenic_two`); a harmonic function vanishing at
infinity outside a ball is `O(|y|^{2−n})`, the rate of the Newtonian potential
(`CliffordAnalysis.exists_abs_le_of_outer_harmonic`).

#### Polar integration and the surface measure

`CliffordAnalysis/Spherical/Polar.lean` is the integration that the analysis on the sphere needs,
and nothing more. The coordinate model `EuclideanPoint n` carries the sup norm, so mathlib's polar
decomposition is applied in `EuclideanSpace ℝ (Fin n)` and transported by `euclideanSpaceEquiv`,
which is measure preserving (`CliffordAnalysis.measurePreserving_euclideanSpaceEquiv`) and carries
mathlib's norm to `|x| = √(∑ᵢxᵢ²)` (`CliffordAnalysis.norm_euclideanSpaceEquiv_symm`).
The surface measure `CliffordAnalysis.sphereMeasure` on the round sphere of `Spherical/Restriction.lean`
is mathlib's `Measure.toSphere`, the cone measure `σ(A) = n·vol {rω:0 < r < 1, ω ∈ A}`,
with total mass

```math
\sigma(S^{n-1})=\frac{n\,\pi^{n/2}}{\Gamma(n/2+1)}=\frac{2\pi^{n/2}}{\Gamma(n/2)}
```

(`CliffordAnalysis.sphereMeasure_real_univ_eq_two_mul`). For `n ≥ 1` and integrable `f`,

```math
\int_{\mathbb R^n}f(x)\,dx=\int_0^\infty r^{n-1}\int_{S^{n-1}}f(r\omega)\,d\sigma(\omega)\,dr
```

(`CliffordAnalysis.integral_eq_integral_Ioi_integral_unitSphere`, and the other order), with the
radial case `∫g(|x|) dx = σ(S^{n−1})∫₀^{∞}r^{n−1}g(r) dr`
(`CliffordAnalysis.integral_radial`). For `f` homogeneous of degree `k` along rays and any real
weight `g`, with no integrability hypothesis,

```math
\int_{\mathbb R^n}g(|x|)\,f(x)\,dx=\Bigl(\int_0^\infty r^{n-1+k}g(r)\,dr\Bigr)\int_{S^{n-1}}f\,d\sigma
```

(`CliffordAnalysis.integral_radial_smul_homogeneous`); for the Gaussian the radial factor is
`2^{(n+k)/2−1}Γ((n+k)/2)` (`CliffordAnalysis.integral_gaussian_smul_homogeneous`).

`CliffordAnalysis/Spherical/SphereIntegral.lean` builds on it the pairings of `L²(S^{n−1})`.
`Cl_{0,n}` carries no norm in the library, so Clifford-valued functions are integrated
over `σ` coordinatewise, as on `ℝⁿ` (`CliffordAnalysis.sphereIntegral`), with
linearity, conjugation and constant Clifford factors on either side; continuous functions on the
compact sphere are integrable, restricted polynomials in particular
(`CliffordAnalysis.integrable_sphereCoordinates_sphereRestrict`). The Clifford-valued pairing
`⟨f,g⟩_σ = ∫f̄g dσ` (`CliffordAnalysis.sphereInner`) is
conjugate-symmetric and real-bilinear; the real pairing `∫[f̄g]₀ dσ`
(`CliffordAnalysis.sphereScalarInner`) is symmetric, bilinear, nonnegative on the diagonal and
zero on the diagonal only at `f = 0` for continuous `f`
(`CliffordAnalysis.sphereScalarInner_self_eq_zero_iff`). For `n ≥ 1` and Clifford polynomials
`P`, `Q` homogeneous of degrees `k`, `l`, the Gaussian inner product is a sphere pairing,

```math
\int_{\mathbb R^n}\bar P\,Q\,e^{-|x|^2/2}\,dx=2^{(n+k+l)/2-1}\,\Gamma\Bigl(\frac{n+k+l}{2}\Bigr)\int_{S^{n-1}}\bar P\,Q\,d\sigma
```

(`CliffordAnalysis.hermiteInner_eq_smul_sphereInner`), so Gaussian and sphere orthogonality
coincide (`CliffordAnalysis.hermiteInner_eq_zero_iff_sphereInner_eq_zero`). This module is imported
by `Spherical/HermiteNorm.lean`, `Spherical/Completeness.lean` and `Spherical/Orthogonality.lean`,
and through the last by `Ball/CliffordGegenbauerOrthogonality.lean`.

`CliffordAnalysis/Spherical/RadialIntegrability.lean`, on `Spherical/Polar.lean`: `g(|x|)` is integrable on `{|x| < R}`
exactly when `r^{n−1}g(r)` is integrable on `(0,R)` (`CliffordAnalysis.integrableOn_radial_ball_iff`,
mathlib's `integrableOn_fun_norm_addHaar`), hence `|x|ˢ` is locally integrable on `ℝⁿ`
for `s > −n`, `n ≥ 1` (`CliffordAnalysis.locallyIntegrable_euclideanNorm_rpow`); its consumer is
the fundamental solution (`Distribution/FundamentalSolution.lean`).

#### Completeness on the sphere

`CliffordAnalysis/Spherical/Completeness.lean` proves that the spherical harmonics and the
spherical monogenics, taken over all degrees, are complete — as density of their algebraic span.
Restricted real polynomials are dense in `C(S^{n−1},ℝ)`, by mathlib's Stone–Weierstrass
theorem (`CliffordAnalysis.sphereRestrictAlgHom_range_topologicalClosure`). Every polynomial of
degree `≤ d` agrees on `S^{n−1}` with a finite sum of spherical harmonics of degrees `≤ d`
(`CliffordAnalysis.exists_harmonic_scalarSphereRestrict_eq`,
`CliffordAnalysis.scalarSphereRestrict_mem_iSup_sphericalHarmonicSubmodule`). Hence the span of the
spherical harmonics is dense in `C(S^{n−1},ℝ)`
(`CliffordAnalysis.iSup_sphericalHarmonicContinuous_topologicalClosure`) and in `L²(σ)`
(`CliffordAnalysis.iSup_sphericalHarmonicLp_topologicalClosure`).

The Clifford-valued statements are read in the monomial coordinates, `Cl_{0,n}` having
no norm in the library. Every Clifford polynomial agrees on the sphere with a harmonic one
(`CliffordAnalysis.exists_harmonic_sphereRestrict_eq`), so its restriction is a finite sum of
spherical monogenics `Mₖ(ω)` and position images `ωMₖ(ω)`
(`CliffordAnalysis.sphereRestrict_mem_sphericalMonogenicSpan`); that span is
dense in the continuous Clifford-valued functions
(`CliffordAnalysis.iSup_sphericalMonogenicContinuous_topologicalClosure`) and in
`L²(σ;Cl_{0,n})` (`CliffordAnalysis.iSup_sphericalMonogenicLp_topologicalClosure`).
None of the theorems has a hypothesis on `n`: for `n = 0` the sphere is empty. This is the
completeness behind [DSS92, II, Theorem 1.3.4, p. 165]. The source's second summand consists of
outer spherical monogenics, the library's of position images `xM_{k−1}`; the two are identified
in `Spherical/HilbertSum.lean` (below) for `n ≥ 2`.

#### Orthogonality on the sphere

`CliffordAnalysis/Spherical/Orthogonality.lean` reads Gaussian orthogonality through the bridge
of `Spherical/SphereIntegral.lean`. For Clifford polynomials `M`, `N` homogeneous monogenic of
degrees `k ≠ l`,

```math
\int_{S^{n-1}}\bar M\,N\,d\sigma=0
```

(`CliffordAnalysis.sphereInner_homogeneousMonogenic_eq_zero_of_ne`, the real form
`CliffordAnalysis.sphereScalarInner_homogeneousMonogenic_eq_zero_of_ne`, and on the spherical
monogenics themselves `CliffordAnalysis.sphereInner_sphericalMonogenic_eq_zero_of_ne`), [DSS92,
II.1.3, Theorem 1.3.2 (iii), p. 162]; and for all `k`, `l`, `∫_{S^{n−1}}M̄ ωN dσ = 0`
(`CliffordAnalysis.sphereInner_homogeneousMonogenic_polynomialPosition_eq_zero`). On the sphere
`ωN` is the inversion `I*N`, an outer spherical monogenic, so this is [DSS92, II.1.3,
Theorem 1.3.1, p. 161] in that form, and at `l = k−1` it says the two pieces of
`𝓗ₖ = 𝓜ₖ⊕x 𝓜_{k−1}` are orthogonal [DSS92, II.1.3, Theorem 1.3.2 (iv),
p. 162]. More generally `xᵃ𝓜ₖ ⊥ xᵇ𝓜ₗ` on the sphere for `k ≠ l` and all
`a`, `b` (`CliffordAnalysis.sphereInner_polynomialPositionPower_eq_zero_of_ne`). Clifford-valued
harmonic polynomials of degrees `k ≠ l` are orthogonal on the sphere
(`CliffordAnalysis.sphereInner_homogeneousHarmonic_eq_zero_of_ne`), and so are the classical real
spherical harmonics, `∫_{S^{n−1}}p q dσ = 0`
(`CliffordAnalysis.integral_scalarSphereRestrict_mul_eq_zero_of_ne`,
`CliffordAnalysis.integral_sphericalHarmonic_mul_eq_zero_of_ne`). None of these needs `0 < n`: for
`n = 0` the sphere is empty.

On `ℝⁿ`, for the Gaussian pairing,
`⟨xP,Q⟩ = ⟨DP,Q⟩−⟨P,DQ⟩`
(`CliffordAnalysis.hermiteInner_polynomialPosition_left`), `xᵃ𝓜ₖ ⊥ xᵇ𝓜ₗ`
for `k ≠ l` (`CliffordAnalysis.hermiteInner_polynomialPositionPower_eq_zero_of_ne`), and harmonic
polynomials of different degrees are orthogonal for `n ≥ 1`
(`CliffordAnalysis.hermiteInner_homogeneousHarmonic_eq_zero_of_ne`).

With the completeness above, the spherical harmonics of the different degrees, as subspaces of
`L²(σ)`, form a Hilbert sum, `L²(S^{n−1}) = ⨁̂ₖ𝓗ₖ`
(`CliffordAnalysis.sphericalHarmonicLp_isHilbertSum`, mathlib's `IsHilbertSum`).

#### Parseval and the monogenic Hilbert sum

`CliffordAnalysis/Spherical/HilbertSum.lean` draws the consequences of the Hilbert sum above and
of [DSS92, II.1.3, pp. 161–166]. With `S(k)` the orthogonal projection of `L²(σ)` onto the
spherical harmonics of degree `k` (`CliffordAnalysis.sphericalHarmonicProjection`),

```math
f=\sum_{k\ge0}S(k)f\quad\text{in }L^2(\sigma),\qquad\|f\|^2=\sum_{k\ge0}\|S(k)f\|^2
```

(`CliffordAnalysis.hasSum_sphericalHarmonicProjection`,
`CliffordAnalysis.hasSum_norm_sq_sphericalHarmonicProjection`), and the expansion is unique
(`CliffordAnalysis.sphericalHarmonicProjection_eq_of_hasSum`).

`Spherical/Completeness.lean` reads `L²(σ;Cl_{0,n})` in the monomial coordinates
with the sup norm, which serves density but not the pairing; since `[āb]₀ = ∑_{S}a_{S}b_S`, the
pairing `∫_{S^{n−1}}[f̄g]₀ dσ` is the inner product of `L²` with values in the
Euclidean coordinates, `CliffordAnalysis.CliffordSphereL2` (`CliffordAnalysis.inner_sphereContinuousL2`
on continuous functions), where the density carries over. There `Mₖ ⊥ Mₗ` and
`ωMₖ ⊥ ωMₗ` for `k ≠ l`, `Mₖ ⊥ ωMₗ` for all `k`, `l`, and the
Hilbert sums are

```math
L^2(S^{n-1};\mathrm{Cl}_{0,n})=\widehat\bigoplus_{k\ge0}\bigl(M_k\oplus\omega M_k\bigr)
=\widehat\bigoplus_{k\ge0}\bigl(M_k\oplus\omega M_{k-1}\bigr),\qquad \omega M_{-1}=0
```

(`CliffordAnalysis.sphericalMonogenicPairL2_isHilbertSum`,
`CliffordAnalysis.sphericalMonogenicFischerL2_isHilbertSum`), the second summand of the second
being the Clifford-valued spherical harmonics, `𝓗_{k+1} = M_{k+1}⊕ωMₖ`
(`CliffordAnalysis.cliffordSphericalHarmonicL2_succ`, [DSS92, II, Theorem 1.3.2 (iv)]). With
`P(k)`, `Q(k)` the projections onto `Mₖ` and `ωMₖ`, [DSS92, II, Theorem 1.3.4, p. 165]:
`f = ∑ₖ(P(k)f+Q(k)f)`, uniquely, `‖f‖² = ∑ₖ(‖P(k)f‖²+‖Q(k)f‖²)`, and the
polarized identity for the real inner product
(`CliffordAnalysis.hasSum_sphericalMonogenicProjection_add`,
`CliffordAnalysis.sphericalMonogenicProjection_eq_of_hasSum`,
`CliffordAnalysis.hasSum_norm_sq_sphericalMonogenicProjection_add`,
`CliffordAnalysis.hasSum_inner_sphericalMonogenicProjection_add`).

On the sphere the inversion is
multiplication by `ω`, `I*f(ω) = ωf(ω)`
(`CliffordAnalysis.smoothInversion_euclideanSpaceEquiv`), so for `n ≥ 2` the restrictions of the
outer spherical monogenics of order `k`, of degree `−(k+n−1)`, are exactly `ωMₖ`
(`CliffordAnalysis.map_outerSphericalMonogenicSubmodule_sphereRestrictFunction`, and in
`L²` `CliffordAnalysis.mem_sphericalMonogenicPositionL2_iff`); for `n = 1` only
`ωMₖ ⊆ M⁻(k)|_S` holds. So each surface spherical harmonic of degree `k+1` is, uniquely, a surface
inner spherical monogenic of order `k+1` plus a surface outer one of order `k`, `n ≥ 2` [BDS82, 28.8, p. 219]
(`CliffordAnalysis.map_homogeneousHarmonicSubmodule_sphereRestrict`, `CliffordAnalysis/Spherical/SurfaceFischer.lean`). Density also holds in `Lᵖ(σ)`, `1 ≤ p < ∞`
(`CliffordAnalysis.iSup_sphericalHarmonic_toLp_topologicalClosure`,
`CliffordAnalysis.iSup_sphericalMonogenic_toLp_topologicalClosure`).

`CliffordAnalysis/Spherical/HilbertSumActions.lean` adds the group actions, the Clifford-valued
pairing and the projection formulas. Multiplication on either side by a unitary Clifford number
is an isometry of the Euclidean coordinates (`CliffordAnalysis.cliffordScalarCoord_mul_comm`:
the scalar part is a trace). `Spin` acts on
`L²(σ;Cl_{0,n})` by unitary operators `L(s)f(ω) = s f(s̄ωs)`, a left
action extending the polynomial one (`CliffordAnalysis.sphereSpinL2`,
`CliffordAnalysis.inner_sphereSpinL2`, `CliffordAnalysis.sphereSpinL2_mul`), mapping `Mₖ` and
`ωMₖ` onto themselves and commuting with `P(k)` and `Q(k)`
(`CliffordAnalysis.sphericalMonogenicProjection_sphereSpinL2`); and `O(n)` acts unitarily by
`f ↦ f∘A⁻¹`, coordinatewise, mapping the Clifford-valued `𝓗ₖ` onto
themselves (`CliffordAnalysis.sphereOrthogonalL2`,
`CliffordAnalysis.map_sphereOrthogonalL2_cliffordSphericalHarmonicL2`). The Clifford-valued pairing
`(f,g)` on `L²` has `e_T`-coordinate `⟨fe_T,g⟩`, extends `∫f̄g dσ`
from continuous functions and has scalar part `⟨f,g⟩`
(`CliffordAnalysis.cliffordSphereInnerL2`, `CliffordAnalysis.cliffordSphereInnerL2_sphereContinuousL2`);
the source's polarized identity holds as printed,

```math
(f,g)=\sum_{k\ge0}\bigl((P(k)f,P(k)g)+(Q(k)f,Q(k)g)\bigr),
```

convergent in the coordinates of `Cl_{0,n}`
(`CliffordAnalysis.hasSum_cliffordSphereInnerL2_sphericalMonogenicProjection`). On restricted
polynomials the `L²` projections are the polynomial ones: with `S(k)` the projection onto the
Clifford-valued `𝓗ₖ`, `S(k)(p|_S)` is the restriction of the degree-`k` harmonic
Fischer part of `p` after folding `|x|² = 1`
(`CliffordAnalysis.cliffordSphericalHarmonicProjection_sphereRestrictL2`), `S(k+1) = P(k+1)+Q(k)`,
and `P(k+1)`, `Q(k)` of a restricted harmonic `h` of degree `k+1` are the restrictions of its
Fischer pieces in `M_{k+1}` and `xMₖ`. [DSS92, II.1.3, Corollary 1.3.3]:
`(2k+m−1)PₖSₖ = (k+m−1−Γ)Sₖ` and `(2k+m−1)Q_{k−1}Sₖ = (k+Γ)Sₖ`, `m = n−1`
(`CliffordAnalysis.smul_sphericalMonogenicProjection_sphereRestrictL2_of_mem`), hence on the dense
subspace of restricted polynomials

```math
P(k)=\frac{k+m-1-\Gamma}{2k+m-1}\,S(k),\qquad Q(k)=\frac{k+1+\Gamma}{2k+m+1}\,S(k+1)
```

(`CliffordAnalysis.sphericalMonogenicProjection_sphereRestrictL2`,
`CliffordAnalysis.sphericalMonogenicPositionProjection_sphereRestrictL2`), the first for
`2k+m−1 ≠ 0`: at `k = 0`, `m = 1` the printed fraction is `0/0`
([Errors found in the sources](#errors-found-in-the-sources)). Here `Γ` is the operator on
polynomials.

`CliffordAnalysis/Spherical/OmegaMultiplication.lean` builds the operator `Ωf = ωf` of
[DSS92, II.1.3, p. 166], a unitary operator of `L²(σ;Cl_{0,n})`
(`CliffordAnalysis.spherePositionL2`, `CliffordAnalysis.spherePositionL2_ae_eq`) with
`Ω² = −1`, `Ω⁻¹ = −Ω` and `⟨Ωf,g⟩ = −⟨f,Ωg⟩`,
extending the position operator, `Ω(p|_S) = (xp)|_S`
(`CliffordAnalysis.spherePositionL2_sphereRestrictL2`). It maps `Mₖ` onto `ωMₖ` and back
(`CliffordAnalysis.map_spherePositionL2_sphericalMonogenicL2`,
`CliffordAnalysis.map_spherePositionL2_sphericalMonogenicPositionL2`), hence

```math
Q(k)=\Omega P(k)\Omega^{-1}=-\Omega P(k)\Omega,\qquad P(k)=-\Omega Q(k)\Omega
```

(`CliffordAnalysis.sphericalMonogenicPositionProjection_eq_neg`,
`CliffordAnalysis.sphericalMonogenicProjection_eq_neg`), the source's relation with its sign, and
`Ω` commutes with `Π(k) = P(k)+Q(k)`
(`CliffordAnalysis.sphericalMonogenicPairProjection_spherePositionL2`). No hypothesis on `n`.

The closed spans `𝓜²` of the `Mₖ` — the Hardy space of the sphere — and
`𝓜_{0,2}` of the `ωMₖ` are orthogonal complements [DSS92, II.1.8.2–1.8.3,
pp. 197–199], so their projections satisfy `Π₊+Π₋ = 1`, `Π₊Π₋ = Π₋Π₊ = 0`, and the
**Hilbert–Riesz transform** `H = Π₋−Π₊` has `H² = 1`, is self-adjoint and unitary, is `−1`
on `Mₖ` and `1` on `ωMₖ`; `Ω` exchanges the two spaces, so `HΩ = −ΩH`
[DSS92, II.1.8.4, p. 200] (`CliffordAnalysis.orthogonal_hardyL2`,
`CliffordAnalysis.hilbertRiesz_hilbertRiesz`, `CliffordAnalysis.norm_hilbertRiesz`,
`CliffordAnalysis.hilbertRiesz_spherePositionL2`, `CliffordAnalysis/Spherical/HilbertRiesz.lean`).
It is the sign that makes `Γ−c` a square root [DSS92, II.1.11.4, Theorem, p. 213]:
`√(((n−2)/2)²−Δ_S) = H (Γ−(n−2)/2)` for `n ≥ 2` and
`√(((n−1)/2)²−(Δ_S+Γ)) = H (Γ−(n−1)/2)`, as unbounded operators with the square
roots diagonal along `⨁̂Mₖ⊕⨁̂ωMₖ`
(`CliffordAnalysis.mem_graph_sphereSqrtL2_casimirH_iff`,
`CliffordAnalysis.mem_graph_sphereSqrtL2_casimirL_iff`, `CliffordAnalysis/Spherical/HilbertRieszCasimir.lean`).
The source's own inversion is `If(ω) = ω̄f(ω̄) = −ΩAf`, with `A` the antipodal
map: `A² = I² = 1`, `A = (−1)ᵏ` on `Mₖ` and `(−1)^{k+1}` on `ωMₖ`, `AΩ = −ΩA`, and
`Q(k) = IP(k)I`, `P(k) = IQ(k)I` [DSS92, II.1.8.4, p. 200]
(`CliffordAnalysis.sphereInversionL2_sphereInversionL2`,
`CliffordAnalysis.sphericalMonogenicPositionProjection_eq_sphereInversionL2`,
`CliffordAnalysis/Spherical/Antipodal.lean`). Since `Γ` has the eigenvalues `−k` on `Mₖ` and
`k+n−1` on `ωMₖ`, `ΓI = I((n−1)−Γ)` and `[C_B(L),I] = 0` on `L²`; on Clifford polynomials
`DΓ = ((n−1)−Γ)D`, whence `[D,C_B(L)] = [x,C_B(L)] = 0`, and `[E,Γ] = [E,C_B(H)] = [E,C_B(L)] = 0`
[DSS92, II.1.12.2, pp. 222–224] (`CliffordAnalysis.sphereInversionL2_mem_graph_sphereAngularL2`,
`CliffordAnalysis.sphereInversionL2_mem_graph_sphereCasimirLL2`,
`CliffordAnalysis.polynomialDirac_polynomialCasimirL`,
`CliffordAnalysis/Spherical/CommutationRelations.lean`).
The `L²` boundary values of monogenic functions in the unit ball lie in `𝓜²`
[DSS92, II.1.8.2, Theorem 2, p. 197, one direction]: each trace `g(r ·)`, `r < 1`, does, being
a uniform limit on the sphere of restricted sums of inner spherical monogenics
(`CliffordAnalysis.mem_hardyL2_of_tendsto`, `CliffordAnalysis/Hardy/Boundary.lean`), and for
`n ≥ 3` those of monogenic functions outside a smaller ball, vanishing at infinity, lie in
`𝓜_{0,2}` [DSS92, II.1.8.2, Theorem 3, p. 198, one direction], through the Laurent
expansion (`CliffordAnalysis.mem_hardyOuterL2_of_tendsto`). Conversely every `f ∈ 𝓜²` is
such a boundary value: with `P(k)f = Qₖ|_S`, `Qₖ ∈ 𝓜ₖ`, the series `g = ∑ₖQₖ`
converges locally uniformly in the ball, by the pointwise bound above and
`dim Hₖ ≤ (k+1)ⁿ`, and its traces converge to `f`; so `𝓜²` is exactly the space of
`L²` boundary values of monogenic functions in the ball [DSS92, II.1.8.2, Theorem 2]
(`CliffordAnalysis.mem_hardyL2_iff`). The traces `g(r ·)` of a monogenic `g` in the ball converge in
`L²` as `r → 1⁻` iff `sup_{0<r<1}‖g(r ·)‖_{L²} < ∞` [BDS82, 29.6.2, p. 229]: the norms
`‖g(r ·)‖² = ∑ₖr^{2k}‖P(k)g‖²` increase with `r`
(`CliffordAnalysis.exists_tendsto_sphereContinuousL2_iff_bounded`,
`CliffordAnalysis/AnalyticFunctional/TraceBound.lean`), and then, for `n ≥ 3`, `g` is the Cauchy transform of the limit
[BDS82, 29.6.3 (2), (29.7), p. 230] (`CliffordAnalysis.exists_tendsto_cauchyKernel_of_bounded`). The pairings of the traces converge to the pairing of the
boundary values, `∫_{S}ḡ₁(rω)g₂(rω) dσ → (f₁,f₂)`, and the ball pairing is their integral in `r^{n−1} dr` [BDS82, 29.6.1, 29.6.3 (1),
29.7.1, pp. 228–232] (`CliffordAnalysis.exists_tendsto_sphereInner_of_bounded`, `CliffordAnalysis.setIntegral_euclideanBall_eq_integral_sphereInner`,
`CliffordAnalysis/AnalyticFunctional/TracePairing.lean`). Point evaluation is
bounded by the boundary norm, `|g(t)| ≤ C(t)‖f‖_{L²(S^{n−1})}`, from the Cauchy formula and Cauchy–Schwarz
[BDS82, 24.14, p. 189] (`CliffordAnalysis.exists_norm_cliffordCoordinatesL2_le_of_tendsto`,
`CliffordAnalysis/Hardy/Evaluation.lean`), uniformly on each compact subset of the ball [BDS82, 24.15, p. 190]
(`CliffordAnalysis.exists_norm_cliffordCoordinatesL2_le_of_tendsto_of_isCompact`). The Taylor terms obey the Cauchy estimate
the reproducing formula of the Hardy space, `g(rω) = (S_{rω},f)` with the Szegő kernel `S_{rω} ∈ M²` and the
Clifford-valued inner product [BDS82, 24.17, p. 192] (`CliffordAnalysis.exists_mem_hardyL2_cliffordCoordinatesL2_eq_cliffordSphereInnerL2`),
and `|Pₖg(x)| ≤ (|x|/r)ᵏA bₖ sup_{|y|=r}|g|` with `bₖ = (k+n−2)Cₖ(1)+Cₖ′(1)`, `Cₖ = Cₖ^{(n−2)/2}`, polynomial in `k`
[BDS82, 11.5.2, (11.17), p. 82] (`CliffordAnalysis.exists_norm_cliffordTaylorTerm_le`). The same holds outside the
ball for `g` vanishing at infinity, `r → 1⁺`, `n ≥ 3`, the norms now decreasing in `r`
(`CliffordAnalysis.exists_tendsto_sphereContinuousL2_iff_bounded_outer`,
`CliffordAnalysis.exists_tendsto_cauchyKernel_of_bounded_outer`); this counterpart is not stated in the source. In polar coordinates the norm on the ball follows:
`∫_{B(0,1)}[ḡg]₀ dx = ∑ₖ‖P(k)g|_{S}‖²/(2k+n)` for `g` monogenic on `B(0,R)`, `R > 1`
[BDS82, (29.8), p. 233] (`CliffordAnalysis.hasSum_setIntegral_euclideanBall_cliffordScalarCoord`), polarized to
`∫_{B(0,1)}[f̄g]₀ dx = ∑ₖ⟨P(k)f|_S,P(k)g|_{S}⟩/(2k+n)`
(`CliffordAnalysis.hasSum_setIntegral_euclideanBall_cliffordScalarCoord_mul`), and for `g` monogenic
only in the open ball, `[ḡg]₀` is integrable on it iff `∑ₖ‖(Qₖ/k!)|_{S}‖²/(2k+n) < ∞`, `Qₖ` the
Taylor terms at `0`, the integral then being that sum [BDS82, (29.9), p. 233]
(`CliffordAnalysis.integrableOn_euclideanBall_iff_summable`). In particular a monogenic `g` in the ball with `L²`
boundary value `f` has `∫_{B(0,1)}[ḡg]₀ dx = ∑ₖ‖P(k)f‖²/(2k+n) ≤ ‖f‖²/n`
(`CliffordAnalysis.integrableOn_euclideanBall_of_tendsto`). The ball reproduces such functions: for `g` monogenic on
`B(0,R)`, `R > 1`, `n ≥ 3`, `|ω₀| = 1` and `0 ≤ s < 1`,
The source defines the Hardy space through the sphere integrals `∫_{∂Bᵣ}|g|₀² dS`; the continuous functions for which they stay
bounded are closed under `f+gλ`, and the sphere pairing of two of them is bounded by half their sum [BDS82, 24.13, 24.16, pp. 189–191]
(`CliffordAnalysis.HasBoundedSphereIntegrals.add_mul_right`, `CliffordAnalysis.abs_sphereIntegralPair_le`, `CliffordAnalysis/AnalyticFunctional/RadialMeans.lean`).

```math
g(s\omega_0)=\sum_k(2k+n)\,s^k\int_{B(0,1)}\overline{M_k(x)}\,g(x)\,dx,
```

`Mₖ ∈ 𝓜ₖ` restricting to `Kₖ(·,ω₀)`, so that `conj(Mₖ(x)) = |x|ᵏKₖ(ω₀,x/|x|)`:
the Bergman kernel of the ball with its series integrated termwise, `2k+n` being the operator `m+1−2Γ` of the
source on the `k`-th term [BDS82, 29.7.3, p. 234] (`CliffordAnalysis.hasSum_bergman_euclideanBall`,
`CliffordAnalysis/Bergman/Kernel.lean`). The series converges uniformly on the closed ball, so the kernel
`𝔅(x) = ∑ₖ(2k+n)sᵏconj(Mₖ(x))` reproduces `g` under a single integral,
`g(sω₀) = ∫_{B(0,1)}𝔅(x)g(x) dx` (`CliffordAnalysis.bergmanKernel`,
`CliffordAnalysis.cliffordCoordinatesL2_eq_setIntegral_bergmanKernel`). In closed form, with
`S(x) = (1+s ω₀x)/(σ|sx−ω₀|ⁿ) = ∑ₖsᵏconj(Mₖ(x))` the conjugate Cauchy kernel,
`𝔅 = (n+2𝔼)S`, `𝔼` the Euler operator, on the closed ball:
`𝔅(x) = nS(x)+2(d/dt)S(tx)|_{t=1}` (`CliffordAnalysis.bergmanKernel_eq_conjCauchyKernelBall`); on the
`k`-th term `n+2𝔼` is the source's `m+1−2Γ`. Inverting `n+2𝔼` along rays gives the
Szegő kernel back from the Bergman kernel, `S(x) = ½∫₀¹τ^{n/2−1}𝔅(τx) dτ` on the closed ball
[BDS82, 29.7.4, p. 237] (`CliffordAnalysis.conjCauchyKernelBall_eq_integral_bergmanKernel`). The Bergman space
`ML²(B(0,1))` of the source [BDS82, 29.7.1, p. 231], the classes in `L²(B(0,1);Cl_{0,n})` of monogenic functions in the
ball, is closed, hence a Hilbert space, `n ≥ 2`: an `L²` limit of monogenic functions converges locally uniformly
to a monogenic function [DSS92, II.0.2.2, Theorem 4] (`CliffordAnalysis.bergmanSpace`,
`CliffordAnalysis.isClosed_bergmanSpace`, `CliffordAnalysis/Bergman/Space.lean`); a pointwise limit in the ball of
monogenic functions whose `L²` norms are bounded along a subsequence is again in it [BDS82, 24.9, p. 188]
(`CliffordAnalysis.toLp_ballCoordinates_mem_bergmanSpace_of_tendsto`); without the bound it need not be: `E(x−a)`, `|a| = 1`, is
monogenic in the ball but not square integrable there, `n ≥ 2` (`CliffordAnalysis.monogenic_and_not_integrableOn_sq_cauchyKernel_sub`,
`CliffordAnalysis/Spherical/CauchyKernelSingularity.lean`). Its elements are the `L²` limits of
their Taylor series: `∫_{B(0,1)}|g−S_N|² → 0` for the partial sums `S_N = ∑_{k<N}Qₖ/k!` [BDS82, 29.7.2, p. 232]
(`CliffordAnalysis.tendsto_setIntegral_euclideanBall_sub_taylor`, `CliffordAnalysis/Bergman/Taylor.lean`); so in the Hilbert
space the classes of the spherical monogenics `𝓜ₖ` span a dense subspace
(`CliffordAnalysis.topologicalClosure_bergmanPolynomials`, `CliffordAnalysis/Bergman/Density.lean`). The classes of `𝓜ⱼ`
and `𝓜ₖ`, `j ≠ k`, are orthogonal in it [BDS82, (29.8)], so `ML²(B(0,1)) = ⨁̂ₖ𝓜ₖ`, with Parseval
(`CliffordAnalysis.bergmanPiece_isHilbertSum`, `CliffordAnalysis.hasSum_norm_sq_starProjection_bergmanPiece`,
`CliffordAnalysis/Bergman/HilbertSum.lean`). And the Bergman kernel reproduces every element of it, not only
functions monogenic beyond the closed ball: `g(sω₀) = ∫_{B(0,1)}𝔅(x)g(x) dx` for `g` monogenic and square
integrable in the ball, `n ≥ 3`, through its Taylor partial sums
(`CliffordAnalysis.cliffordCoordinatesL2_eq_setIntegral_bergmanKernel_of_mem_bergmanSpace`,
`CliffordAnalysis/Bergman/Reproducing.lean`). Point evaluation is bounded by the norm,
`|g(t)| ≤ vol B(t,r)^{−1/2}‖g‖` for `B̄(t,r) ⊆ B(0,1)`, and uniformly on compact subsets
[BDS82, 24.6–24.7, pp. 186–187] (`CliffordAnalysis.norm_ballCoordinates_le`,
`CliffordAnalysis.exists_norm_ballCoordinates_le_of_isCompact`, `CliffordAnalysis/Bergman/Evaluation.lean`). The orthogonal
projection `P` of `L²(B(0,1);Cl_{0,n})` onto the Bergman space is the integral operator with the Bergman kernel,
`(PF)(t) = ∫_{B(0,1)}𝔅ₜ(x)F(x) dx`, `n ≥ 3`: `𝔅ₜ = conj(Kₜ)` with `Kₜ` monogenic and bounded, so each
coordinate of `∫𝔅ₜh` is the inner product of `h` with `Kₜe_T`, which vanishes for `h ⊥ ML²`
(`CliffordAnalysis.cliffordCoordinatesL2_eq_setIntegral_bergmanKernel_of_orthogonal`,
`CliffordAnalysis/Bergman/Projection.lean`). Right multiplication by `a ∈ Cl_{0,n}` preserves the Bergman space, the
`Cl_{0,n}`-valued inner product `(F,G) = ∫F†G`, read coordinatewise through real inner products, has the real one as
scalar part, and the reproducing formula takes the source's form `g(t) = (Kₜ,g)` [BDS82, 24.2, 24.10, pp. 185–188]
(`CliffordAnalysis.ballRightMul_mem_bergmanSpace`, `CliffordAnalysis.cliffordScalarCoord_cliffordInnerBall`,
`CliffordAnalysis.exists_cliffordCoordinatesL2_eq_cliffordInnerBall`, `CliffordAnalysis/Bergman/Module.lean`); the Bergman
space is separable [BDS82, 24.11, p. 188] (`CliffordAnalysis.secondCountableTopology_bergmanSpace`), and its reproducing
kernel is unique [BDS82, 24.4, p. 186] (`CliffordAnalysis.eq_of_cliffordCoordinatesL2_eq_cliffordInnerBall`). The Clifford-valued inner
product is `(F,G) = ∫F̄G`, right `Cl_{0,n}`-linear, `(F,Ga) = (F,G)a`, and Hermitian, `(G,F) = conj((F,G))`
(`CliffordAnalysis.cliffordInnerBall_ballRightMul_right`, `CliffordAnalysis.cliffordInnerBall_comm`), with each coordinate at most
`‖F‖ ‖G‖` [BDS82, 24.3] (`CliffordAnalysis.norm_cliffordInnerBall_le`). Likewise, for `n ≥ 3`, `𝓜_{0,2}` is exactly the space
of `L²` boundary values of monogenic functions on `|y| > 1` vanishing at infinity, through the
series `∑ₖI*Bₖ` of outer spherical monogenics [DSS92, II.1.8.2, Theorem 3]
(`CliffordAnalysis.mem_hardyOuterL2_iff`).

**The Bergman space of any open `Ω`**: `ML²(Ω)` is closed in `L²(Ω;Cl_{0,n})`, hence a Hilbert space, and
point evaluation is bounded uniformly on compact subsets [BDS82, 24.5–24.9, pp. 186–188] (`CliffordAnalysis.isClosed_bergmanSpaceOn`,
`CliffordAnalysis.norm_ballCoordinates_le_of_mem_bergmanSpaceOn`, `CliffordAnalysis/Bergman/Domain.lean`); convergence in it is
therefore uniform on compact subsets (`CliffordAnalysis.tendstoUniformlyOn_ballCoordinates_of_bergmanSpaceOn`), and it has a
unique reproducing kernel [BDS82, 24.3–24.4, 24.8, pp. 185–188] (`CliffordAnalysis.exists_inner_eq_ballCoordinates_of_bergmanSpaceOn`,
`CliffordAnalysis.eq_of_inner_eq_ballCoordinates_of_bergmanSpaceOn`), of norm at most `vol B(t,r)^{−1/2}` for
`B̄(t,r) ⊆ Ω` (`CliffordAnalysis.exists_inner_eq_ballCoordinates_of_bergmanSpaceOn_norm_le`). It is separable
[BDS82, 24.11, p. 188] (`CliffordAnalysis.separableSpace_bergmanSpaceOn`) and contains the bounded pointwise limits of its
elements that are monogenic [BDS82, 24.9, p. 188] (`CliffordAnalysis.exists_mem_bergmanSpaceOn_of_tendsto`), and for `Ω`
bounded every bounded monogenic function (`CliffordAnalysis.exists_mem_bergmanSpaceOn_of_norm_le`); the orthogonal
projection `P` onto it evaluates through the kernel, `(PF)(t)ₛ = ⟨K,F⟩` for all `F ∈ L²(Ω)`
[BDS82, 24.10, p. 188] (`CliffordAnalysis.exists_inner_eq_ballCoordinates_starProjection_bergmanSpaceOn`). On the whole space
it is trivial: a square-integrable entire monogenic function vanishes
(`CliffordAnalysis.eq_zero_of_memLp_of_smoothDirac_eq_zero`).

#### Rotations and the Spin action on the sphere

`CliffordAnalysis/Spherical/Spin/Rotation.lean` lets the orthogonal group act. An element `A` of
mathlib's `Matrix.orthogonalGroup (Fin n) ℝ` is a linear isometry of `ℝⁿ`
(`CliffordAnalysis.orthogonalIsometry`), which in the library's coordinates is the substitution
map of `Smooth/LinearSubstitution.lean`, and a homeomorphism `ω ↦ Aω` of
`S^{n−1}` (`CliffordAnalysis.orthogonalSphereHomeomorph`); the reflection matrices and the
conjugation matrices of `Spin` are orthogonal. The surface measure is **rotation
invariant** (`CliffordAnalysis.measurePreserving_orthogonalSphereHomeomorph`), so

```math
\int_{S^{n-1}}f(A\omega)\,d\sigma(\omega)=\int_{S^{n-1}}f\,d\sigma
```

for every `f` (`CliffordAnalysis.integral_comp_orthogonalSphereHomeomorph`), and the pairings
`∫f̄g dσ` and `∫[f̄g]₀ dσ` are invariant under simultaneous rotation
(`CliffordAnalysis.sphereInner_comp_orthogonalSphereHomeomorph`). The Laplacian commutes with
orthogonal changes of variables, `Δ(p∘A) = (Δp)∘A`, for real and,
coefficientwise, Clifford-valued polynomials (`CliffordAnalysis.scalarLaplacian_scalarLinearSubst`,
`CliffordAnalysis.polynomialLaplacian_cliffordLinearSubst`); so `p ↦ p∘A⁻¹` is an
action of `O(n)` (`CliffordAnalysis.scalarOrthogonalActionHom`,
`CliffordAnalysis.orthogonalActionHom`) mapping each `𝓗ₖ` onto itself, restriction to
the sphere intertwines it with `F ↦ F∘A⁻¹`, and on `L²(σ)` the action
`f ↦ f∘A⁻¹` is a surjective linear isometry (`CliffordAnalysis.sphereOrthogonalLp`,
`CliffordAnalysis.inner_sphereOrthogonalLp`) mapping each `𝓗ₖ` onto itself
(`CliffordAnalysis.map_sphereOrthogonalLp_sphericalHarmonicLp`).

The `Spin` action `L(s)F(ω) = s F(s̄ωs)` on functions on the sphere is
intertwined with the polynomial one by restriction
(`CliffordAnalysis.sphereRestrict_spinActionLinear`); it preserves `𝓜ₖ` and
`x𝓜ₖ` and the spherical monogenics of each degree
(`CliffordAnalysis.sphereSpinAction_mem_sphericalMonogenicSubmodule`), and it is **unitary** for the
sphere pairings, `⟨L(s)f,L(s)g⟩_σ = ⟨f,g⟩_σ` for all `f`, `g`
(`CliffordAnalysis.sphereInner_sphereSpinAction`), the computation of [DSS92, II.1.11.1,
pp. 208–209]. On the coordinate model of `L²(σ;Cl_{0,n})` it is a continuous
linear map preserving the spherical monogenics of each degree
(`CliffordAnalysis.sphereSpinLp_mem_sphericalMonogenicLp`); that model carries the sup norm on
coordinates, not the pairing, so its unitarity there is the function-level statement; on the
Euclidean model `CliffordSphereL2` it is a unitary operator (`CliffordAnalysis.sphereSpinL2`, in
`Spherical/HilbertSumActions.lean`, with the `O(n)` action on the Clifford-valued space).

#### Zonal harmonics and the addition theorem

`CliffordAnalysis/Spherical/Zonal.lean` builds the reproducing kernel of the spherical harmonics
of degree `k`. Evaluation at `ω` of the continuous representative is a linear functional on
`𝓗ₖ ⊆ L²(σ)` (`CliffordAnalysis.sphericalHarmonicEval`), represented by the
zonal harmonic `Z_ω ∈ 𝓗ₖ` (`CliffordAnalysis.zonalHarmonic`), and
`Zₖ(ω,η) = Z_ω(η)` (`CliffordAnalysis.zonalKernel`). For every orthonormal basis
`(Yⱼ)` of `𝓗ₖ`, as classes or as functions,
`Zₖ(ω,η) = ∑ⱼYⱼ(ω)Yⱼ(η)` (`CliffordAnalysis.zonalKernel_eq_sum`,
`CliffordAnalysis.zonalKernel_eq_sum_of_orthonormal`); `∫Zₖ(ω,η)f(η) dσ(η)`
is `S(k)f` at `ω` (`CliffordAnalysis.integral_zonalKernel_mul`); `Zₖ` is symmetric,
`Zₖ(Aω,Aη) = Zₖ(ω,η)` for `A ∈ O(n)`
(`CliffordAnalysis.zonalKernel_orthogonalSphereHomeomorph`), and
`Zₖ(ω,ω) = dim 𝓗ₖ/σ(S^{n−1})`
(`CliffordAnalysis.zonalKernel_self_eq_finrank_div`). `O(n)` is transitive on pairs of points
with the same inner product (`CliffordAnalysis.exists_orthogonal_apply_eq_apply_eq`), so
`Zₖ(ω,η)` depends only on `⟨ω,η⟩`
(`CliffordAnalysis.zonalKernel_eq_of_inner_eq`). For `n ≥ 2`, the restriction of
`Zₖ(·,e₀)` to a great circle through `e₀`, averaged over the sign of the second
coordinate, is a polynomial `F(t)` of degree at most `k` with
`(1−t²)F′′−(n−1)tF′+k(k+n−2)F` as its Laplacian along the circle
(`CliffordAnalysis.exists_zonalProfile`). For `n ≥ 3`, `μ = (n−2)/2`, the **addition theorem**

```math
Z_k(\omega,\eta)=\frac{2k+n-2}{(n-2)\,\sigma(S^{n-1})}\,C_k^{\mu}(\langle\omega,\eta\rangle)
=\frac{\dim\mathcal H_k}{\sigma(S^{n-1})}\,\frac{C_k^{\mu}(\langle\omega,\eta\rangle)}{C_k^{\mu}(1)}
```

holds (`CliffordAnalysis.zonalKernel_eq_gegenbauerPolynomial`,
`CliffordAnalysis.zonalKernel_eq_div_gegenbauerPolynomial`), for orthonormal bases of functions
(`CliffordAnalysis.sum_mul_eq_gegenbauerPolynomial_of_orthonormal`) and as the integral formula
for `S(k)` of [DSS92, II.1.3, p. 164]
(`CliffordAnalysis.sphericalHarmonicProjection_eval_eq_integral`), with `Cₖ^μ(1) = (2μ)ₖ/k!`
[DLMF, Table 18.6.1]. With it, [BDS82, 11.1.2, p. 66]: `ω ↦ Cₖ^μ(⟨ω,ξ⟩)`
is a spherical harmonic, every spherical harmonic invariant under the rotations fixing `ξ` is
`Y(ξ) Cₖ^μ(⟨ω,ξ⟩)/Cₖ^μ(1)`, and `|Cₖ^μ(t)| ≤ Cₖ^μ(1)` on
`[−1,1]` (`CliffordAnalysis.eq_gegenbauerPolynomial_of_invariant`,
`CliffordAnalysis.abs_gegenbauerPolynomial_le`), so the source's Legendre polynomial
`L_{k,m+1}` is `Cₖ^μ/Cₖ^μ(1)`. For `n = 2` and `k ≥ 1`,
`Zₖ(ω,η) = Tₖ(⟨ω,η⟩)/π = cos(kθ)/π`
(`CliffordAnalysis.zonalKernel_two_eq_chebyshev`), and `CliffordAnalysis/Spherical/ZonalCircle.lean`
proves [BDS82, 11.1.2] on the circle: for every `k`, `ω ↦ Tₖ(⟨ω,ξ⟩)`
is a spherical harmonic of degree `k` on `S¹`, and every spherical harmonic invariant under
the orthogonal maps fixing `ξ` is `Y(ξ) Tₖ(⟨ω,ξ⟩)`
(`CliffordAnalysis.chebyshev_T_inner_mem_sphericalHarmonicSubmodule`,
`CliffordAnalysis.eq_chebyshev_T_of_invariant`), so `L_{k,2} = Tₖ`; for `n = 1`,
`Zₖ(ω,η) = ((dim 𝓗ₖ)/2)⟨ω,η⟩ᵏ`
(`CliffordAnalysis.zonalKernel_one`).

**Irreducibility.** For `n ≥ 2`, `𝓗ₖ` is an irreducible representation of
`O(n)`: a nonzero subspace invariant under every rotation is all of `𝓗ₖ`
(`CliffordAnalysis.eq_top_of_orthogonal_invariant`, and `CliffordAnalysis.eq_top_of_orthogonal_invariant_two`
on the circle, `CliffordAnalysis/Spherical/Irreducibility.lean`); for `n ≥ 3` already under `SO(n)`, and a right `Cl_{0,n}`-submodule of `Mₖ`
invariant under `Spin(n)` that contains `((k+n−2)−Γ)h` for one nonzero `h ∈ 𝓗ₖ` is all of `Mₖ`; for `n ≡ 3 (mod 4)` the central
idempotents `(1±e_N)/2` split `Mₖ` into two invariant right submodules, and for `n ≡ 0 (mod 4)` the same idempotents, commuting
with `Spin(n)`, split it from the left (`CliffordAnalysis.exists_spin_invariant_rightSubmodule_ne_of_mod_four_eq_zero`,
`CliffordAnalysis/Spherical/MonogenicInvariantSubmodule.lean`), so the irreducibility of [BDS10, §4] is one of spinor-valued `Mₖ(S)`
(`CliffordAnalysis.eq_homogeneousMonogenicRightSubmodule_of_spin_invariant`, `CliffordAnalysis.exists_spin_invariant_rightSubmodule_ne_of_mod_four_eq_three`,
`CliffordAnalysis/Spherical/MonogenicIrreducibility.lean`). For `n ≥ 3` **the `Spin(n)`-equivariant maps from
`𝓗ₖ` to `Mₖ` are exactly `h ↦ ((k+n−2)−Γ)h (a+be_N)`**, `a,b` real, and **a real-linear map of `Mₖ`
commuting with `Spin(n)` and with right multiplication is left multiplication by `a+be_N`** [BDS10, §4]: the difference of an
equivariant map and the one matching its scalar and `e_N` coordinates kills the zonal harmonic, because its value there, fixed by the
stabilizer of the pole and of parity `(−1)ᵏ` under the half-turn, has Clifford coefficients on the plane through the pole that vanish one
after the other, and so it kills all of `𝓗ₖ` by irreducibility
(`CliffordAnalysis.exists_eq_scalarMonogenicPartMul_of_spin_equivariant`, `CliffordAnalysis.exists_eq_smul_of_commute_spinActionLinear`,
`CliffordAnalysis/Spherical/MonogenicCommutant.lean`). So **the invariant right submodules of `Mₖ` are `0`, `Mₖ` and, when
`e_N² = 1` (`n ≡ 0,3 (mod 4)`), the pieces `½(1±e_N)Mₖ`**, and **`Mₖ` is irreducible for `n ≡ 1,2 (mod 4)`**, `n ≥ 3`: the
projection onto an invariant right submodule along its complement orthogonal for `∫_S[f̄g]₀ dσ` commutes with the action and
with right multiplication, so it is left multiplication by an idempotent `a+be_N`
(`CliffordAnalysis.exists_idempotent_of_spin_invariant`, `CliffordAnalysis.eq_bot_or_eq_top_of_spin_invariant`,
`CliffordAnalysis.eq_bot_or_eq_top_or_eq_piece_of_spin_invariant`, `CliffordAnalysis/Spherical/MonogenicInvariantClassification.lean`).

**The reproducing kernel of the spherical monogenics.** The projection
`P(k) = ((k+n−2)−Γ)/(2k+n−2)` of `𝓗ₖ` onto `𝓜ₖ`
[DSS92, II.1.3, pp. 164–165] applied to `Zₖ(·,η)` gives the Clifford-valued kernel
`Kₖ(ω,η) = ((k+n−2)−Γ_ω)Zₖ(ω,η)/(2k+n−2)`
(`CliffordAnalysis.sphericalMonogenicKernel`, `CliffordAnalysis/Spherical/MonogenicKernel.lean`),
with `∫Kₖ(ω,η)M(η) dσ(η) = M(ω)` for `M ∈ 𝓜ₖ` and
`2k+n−2 ≠ 0` (`CliffordAnalysis.sphereIntegral_sphericalMonogenicKernel_mul`), and
`Kₖ(·,η) ∈ 𝓜ₖ` (`CliffordAnalysis.exists_sphericalMonogenicKernel_eq`). For
`n ≥ 3`, `μ = (n−2)/2` and `t = ⟨ω,η⟩`,

```math
K_{k+1}(\omega,\eta)=\frac1{\sigma(S^{n-1})}\Bigl(\frac{k+n-1}{n-2}\,C_{k+1}^\mu(t)+C_k^{\mu+1}(t)\,(\omega\eta+t)\Bigr),\qquad K_0=\frac1{\sigma(S^{n-1})}
```

with `ωη+t = ω∧η` (`CliffordAnalysis.sphericalMonogenicKernel_succ_eq`,
`CliffordAnalysis.sphericalMonogenicKernel_zero_eq`). On the diagonal,
`Kₖ(ω,ω) = dim_{ℝ}𝓜ₖ/(2ⁿσ(S^{n−1}))`
(`CliffordAnalysis.sphericalMonogenicKernel_self`).

#### The Poisson kernel

For `n ≥ 2`, `ω,η ∈ S^{n−1}` and `|r| < 1`,

```math
\sum_{k=0}^\infty r^kZ_k(\omega,\eta)=\frac{1-r^2}{\sigma(S^{n-1})\,|r\omega-\eta|^n}
```

(`CliffordAnalysis.hasSum_pow_mul_zonalKernel`, `CliffordAnalysis/Spherical/Poisson.lean`; on the
circle `CliffordAnalysis.hasSum_pow_mul_zonalKernel_two`, with `Z₀ = 1/(2π)`,
`CliffordAnalysis.zonalKernel_zero`), and for every real harmonic polynomial `h` the **Poisson
integral** `∫_{S^{n−1}}(1−r²)/(σ(S^{n−1})|rω−η|ⁿ) h(ω) dσ(ω) = h(rη)`
(`CliffordAnalysis.integral_poissonKernel_mul_eval`); at `h = 1` the kernel has integral `1`
(`CliffordAnalysis.integral_poissonKernel`). For `n ≥ 3` the series uses
`(k+μ)Cₖ^μ = μ (Cₖ^{μ+1}−C_{k−2}^{μ+1})` [DLMF, (18.9.7)]
(`ClassicalAnalysis.gegenbauerPolynomial_add_two_mul_add_eq`) and the generating function
`∑ₖCₖ^{μ+1}(t)rᵏ = (1−2tr+r²)^{−n/2} = |rω−η|^{−n}`
(`ClassicalAnalysis.hasSum_add_mul_gegenbauerPolynomial_eval_mul_pow`); `Zₖ` picks the
homogeneous component `hₖ` out of a harmonic polynomial `h`
(`CliffordAnalysis.integral_zonalKernel_mul_of_scalarHarmonic`).

**Boundary values.** For `f` continuous on `S^{n−1}` and `n ≥ 2`, the Poisson integral
`∫Pᵣ(ω,η)f(ω) dσ(ω)` tends to `f(η)` uniformly in `η` as
`r → 1⁻` (`CliffordAnalysis.tendstoUniformly_integral_poissonKernel_mul`).

#### Harmonic analysis through the Poisson integral

**The Dirichlet problem on the ball.** For `f` continuous on `S^{n−1}`, the Poisson integral
`u(x) = ∫((1−|x|²)/(σ(S^{n−1}) |x−ω|ⁿ))f(ω) dσ(ω)` is harmonic in
the open unit ball in mathlib's sense (`CliffordAnalysis.harmonicOnNhd_poissonIntegral`,
`CliffordAnalysis/Harmonic/PoissonHarmonic.lean`), and `u(rη) → f(η)` uniformly as
`r → 1⁻` for `n ≥ 2` (`CliffordAnalysis.tendstoUniformly_poissonIntegral`): `u` solves the
Dirichlet problem for continuous data. The kernel is harmonic in `x` off its pole,
`Δₓ[(1−|x|²)|x−ω|^{−n}] = 0` for `|ω| = 1`
(`ClassicalAnalysis.laplacian_poissonKernelFun_eq_zero`, `ClassicalAnalysis/PoissonKernel.lean`),
and derivatives pass under the integral over the compact sphere
(`ClassicalAnalysis.hasFDerivAt_integral_of_continuousOn`). The boundary values are taken from every
direction: `u(x) → f(η)` as `x → η` inside the ball
(`CliffordAnalysis.tendsto_poissonIntegral_nhdsWithin`, `CliffordAnalysis/Harmonic/DirichletBall.lean`);
so the Poisson extension of `f` is continuous on the closed ball, harmonic inside and equal to
`f` on the sphere (`CliffordAnalysis.poissonExtension_dirichlet`), and it is the only such function
(`CliffordAnalysis.eqOn_poissonExtension`).

**Uniqueness, and the mean-value theorem for harmonic and monogenic functions.** The weak maximum
principle holds on every bounded open set of a nontrivial finite-dimensional inner product space: a
`C²` function with `Δu ≥ 0`, continuous on the closure and at most `M` on the
frontier, is at most `M` throughout (`ClassicalAnalysis.le_of_forall_frontier_le`,
`ClassicalAnalysis/MaximumPrinciple.lean`); hence two harmonic functions, or two `C²`
monogenic ones, continuous on the closure and equal on the frontier are equal
(`ClassicalAnalysis.eqOn_closure_of_eqOn_frontier`,
`CliffordAnalysis.eqOn_closure_of_eqOn_frontier_of_smoothDirac`). For `n ≥ 2` a function harmonic
in the open unit ball and continuous on the closed ball is the Poisson integral of its boundary
values (`CliffordAnalysis.eq_poissonIntegral_of_harmonicOnNhd`,
`CliffordAnalysis/Harmonic/PoissonRepresentation.lean`). With rescaling
(`ClassicalAnalysis.harmonicAt_comp_add_smul`, `ClassicalAnalysis/HarmonicConstructions.lean`),
for `u` harmonic in `B(c,r)` and continuous on its closure, with values in any real Banach
space,

```math
u(c)=\frac1{\sigma(S^{n-1})}\int_{S^{n-1}}u(c+r\omega)\,d\sigma(\omega)
```

(`CliffordAnalysis.eq_inv_smul_integral_of_harmonicOnNhd`). For `Cl_{0,n}`-valued `f`
harmonic on an open set containing the closed Euclidean ball `B̄(c,r)`,
`∫_{B(c,r)}f = vol B(c,r) f(c)`
(`CliffordAnalysis.cliffordIntegral_indicator_euclideanBall_of_harmonicOnNhd`,
`CliffordAnalysis/Harmonic/MonogenicMeanValue.lean`; on mathlib's `ℝⁿ`, for Banach-valued
`u`, `CliffordAnalysis.setIntegral_ball_eq_of_harmonicOnNhd`), and so the mean-value theorem of
[BDS82, 9.7, p. 54] for `C²` functions with `Df = 0`,
`f(c) = (rⁿVₙ)⁻¹∫_{B(c,r)}f` with `Vₙ = σ(S^{n−1})/n`
(`CliffordAnalysis.eq_smul_cliffordIntegral_of_smoothDirac_eqOn_zero`). No divergence theorem is
used. The source's own proof, Cauchy's formula at the centre and Stokes with the weight `y−c`, gives it for `C¹` functions
[BDS82, 9.5, 9.7, 9.8, pp. 53–55] (`CliffordAnalysis.cliffordCoordinates_eq_smul_setIntegral_euclideanBall`,
`CliffordAnalysis/Harmonic/CauchyMeanValue.lean`).

**Locally uniform limits.** For `n ≥ 2` a locally uniform limit of harmonic functions on an open
set is harmonic (`CliffordAnalysis.harmonicOnNhd_of_tendstoLocallyUniformlyOn`,
`CliffordAnalysis/Harmonic/HarmonicConvergence.lean`), coordinatewise for vector values, and so is a
locally uniform limit of monogenic functions
(`CliffordAnalysis.harmonicOnNhd_of_tendstoLocallyUniformlyOn_smoothDirac`). Each `uₖ` is the
Poisson integral of its boundary values on every closed ball inside the set
(`CliffordAnalysis.eq_poissonIntegral_ball_of_harmonicOnNhd`), the Poisson integral is continuous in
uniformly convergent data (`CliffordAnalysis.tendsto_poissonIntegral_of_tendstoUniformly`), and the
directional derivatives of the limit are the limits of those of the approximants
(`CliffordAnalysis.tendsto_fderiv_of_tendstoLocallyUniformlyOn`). **Weierstrass' theorem for
monogenic functions** [DSS92, II.0.2.2, Theorem 2]: a locally uniform limit of `C²` functions
with `Dfₖ = 0` on an open set is `C²` with `Df = 0`
(`CliffordAnalysis.smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn`). Every iterated directional
derivative converges locally uniformly, of harmonic functions and of each coordinate of monogenic
ones (`CliffordAnalysis.tendstoLocallyUniformlyOn_iteratedDirDeriv`,
`CliffordAnalysis.tendstoLocallyUniformlyOn_iteratedDirDeriv_smoothDirac`,
`CliffordAnalysis/Harmonic/DerivativeConvergence.lean`). Locally uniform convergence passes through
the inversion: `Fₖ → f` on `Ω` gives `I*Fₖ → I*f` on `{y ≠ 0: y/|y|² ∈ Ω}`
[DSS92, II.0.2.5, Corollary, p. 156] (`CliffordAnalysis.tendstoLocallyUniformlyOn_smoothInversion`),
and through the Kelvin transform (`CliffordAnalysis.tendstoLocallyUniformlyOn_kelvinTransform`).
For series, a locally uniformly convergent `∑fₖ` of `C²` functions with `Dfₖ = 0` has a
monogenic sum whose derivatives are the sums of the series of derivatives, locally uniformly
convergent [DSS92, II.0.2.2, Corollary 1, p. 149]
(`CliffordAnalysis.smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum`,
`CliffordAnalysis.tendstoLocallyUniformlyOn_sum_iteratedDirDeriv_smoothDirac`). Convergence in the
square mean on compact sets already forces locally uniform convergence to a harmonic, or monogenic,
limit, equal almost everywhere to the function approached [DSS92, II.0.2.2, Theorem 4, p. 150]
(`CliffordAnalysis.exists_harmonicOnNhd_tendstoLocallyUniformlyOn_of_sq`,
`CliffordAnalysis.exists_smoothDirac_tendstoLocallyUniformlyOn_of_sq`,
`CliffordAnalysis/Harmonic/LocalL1Convergence.lean`), also in the source's own model
`(∂₀+D)F = 0` read on `ℝ^{n+1}`
(`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_tendstoLocallyUniformlyOn_of_sq`, with the ball mean
`CliffordAnalysis.setIntegral_ball_ckCoordinates`, `CliffordAnalysis/CKSmooth/Classical.lean`), with
the mean-value bound
`|u(x)| ≤ vol B(x,r)⁻¹∫_{B(x,r)}|u|` (`CliffordAnalysis.abs_le_inv_mul_setIntegral_abs`).

**The space of monogenic functions.** On an open `Ω ⊆ ℝⁿ`, `n ≥ 2`, the
monogenic functions form a real subspace `𝓜(Ω)` of the Clifford-valued functions
on `Ω` (`CliffordAnalysis.monogenicSubmodule`,
`CliffordAnalysis/Harmonic/MonogenicSpace.lean`), which for the topology of uniform convergence on
compact subsets of `Ω` — Hausdorff (`CliffordAnalysis.t2Space_cliffordFunctionsOn`) — is
closed (`CliffordAnalysis.isClosed_monogenicFunctions`), Weierstrass' theorem for nets, hence
complete (`CliffordAnalysis.completeSpace_monogenicFunctions`), and on which every iterated
directional derivative of every coordinate is continuous
(`CliffordAnalysis.continuous_monogenicDerivative`). The topology is metrizable
(`CliffordAnalysis.metrizableSpace_cliffordFunctionsOn`), and **Montel's theorem** holds: a set of
monogenic functions bounded on each compact subset of `Ω` has compact closure in
`𝓜(Ω)`, and a sequence bounded on compacts has a subsequence converging uniformly on
compacts to a monogenic function (`CliffordAnalysis.isCompact_closure_of_bounded`,
`CliffordAnalysis.exists_tendsto_subseq_of_bounded`, `CliffordAnalysis/Harmonic/MonogenicMontel.lean`); so a set of monogenic
functions is compact if and only if it is closed and bounded on compacts [BDS82, 16.3, p. 143], and `𝓜(Ω)` is a unitary right
`Cl_{0,n}`-module with continuous action, closed in the harmonic functions [BDS82, 16.1–16.2, pp. 142–143]
(`CliffordAnalysis.isCompact_iff_isClosed_and_bounded`, `CliffordAnalysis.continuous_cliffordMulRight_monogenic`, `CliffordAnalysis/Harmonic/MonogenicModule.lean`).
**`𝓜(Ω)` is a Fréchet space**: a complete, metrizable, locally convex topological
vector space (`CliffordAnalysis.isFrechet_monogenicSubmodule`,
`CliffordAnalysis/Harmonic/MonogenicFrechet.lean`), and separable and second countable for every open `Ω`
[BDS82, 18.16, p. 157] (`CliffordAnalysis.isSeparable_monogenicFunctions`,
`CliffordAnalysis.secondCountableTopology_monogenicSubmodule`): it lies in the continuous functions on `Ω`, a
second-countable space for uniform convergence on compacts.

**Liouville's theorem.** A function harmonic on `B(x,R)` and bounded by `M` on its closure has
`|Du(x)v| ≤ nM|v|/R` (`CliffordAnalysis.abs_fderiv_apply_le_of_harmonicOnNhd`,
`CliffordAnalysis/Harmonic/Liouville.lean`), and `|Du(x)v| ≤ nu(x)|v|/R` if `u ≥ 0`
(`CliffordAnalysis.abs_fderiv_apply_le_of_harmonicOnNhd_of_nonneg`). A bounded harmonic function on
`ℝⁿ`, `n ≥ 2`, is constant (`CliffordAnalysis.eq_const_of_harmonicOnNhd_univ`), as is one
with `u(y) = o(|y|)` at infinity (`CliffordAnalysis.eq_const_of_harmonicOnNhd_univ_of_isLittleO`,
`CliffordAnalysis.eq_const_of_smoothDirac_eq_zero_of_isLittleO` for monogenic functions), and so is a
bounded `C²` function with `Df = 0` [DSS92, II.1.6.3, Theorem 2 (ii), p. 187], [BDS82, 12.3.11, p. 99]
(`CliffordAnalysis.eq_const_of_smoothDirac_eq_zero`), as is one with a limit at infinity
[BDS82, 12.3.12, p. 99] (`CliffordAnalysis.eq_const_of_smoothDirac_eq_zero_of_tendsto`). All
derivatives are bounded,
`|∂_{v₁}⋯∂_{vₘ}u(x)| ≤ (nm/R)ᵐ|v₁|⋯|vₘ|sup_{B̄(x,R)}|u|`
(`CliffordAnalysis.abs_iteratedDirDeriv_le`, `CliffordAnalysis/Harmonic/InteriorEstimates.lean`), so a
harmonic function on `ℝⁿ` with `|u(y)| ≤ C(1+|y|)ᵏ` has all derivatives of order
`k+1` equal to `0` (`CliffordAnalysis.iteratedDirDeriv_eq_zero_of_growth`) and is its Taylor
polynomial of degree `k`, `u(x) = ∑_{j≤k}Dʲu(0)(x,…,x)/j!`
(`CliffordAnalysis.eq_sum_iteratedFDeriv_of_growth`) — Liouville's theorem for polynomial growth
[DSS92, II.1.6.3, Theorem 2 (i)], and so is each coordinate of a `C²` function with `Df = 0` and
`|f(y)| ≤ C(1+|y|)ᵏ` (`CliffordAnalysis.eq_sum_iteratedFDeriv_of_smoothDirac_eq_zero`); growth
`o(|y|^{k+1})` suffices (`CliffordAnalysis.eq_sum_iteratedFDeriv_of_isLittleO`,
`CliffordAnalysis.eq_sum_iteratedFDeriv_of_smoothDirac_eq_zero_of_isLittleO`,
`ClassicalAnalysis/TaylorPolynomial.lean`). Stated as the source does, `u`, and each
coordinate of `f`, is a polynomial of total degree at most `k`
(`CliffordAnalysis.exists_mvPolynomial_of_growth`,
`CliffordAnalysis.exists_mvPolynomial_of_smoothDirac_eq_zero`), and `f` is the realization of a
monogenic Clifford polynomial (`CliffordAnalysis.exists_polynomialMonogenic_realize_eq_of_growth`).

**Analyticity and unique continuation.** For `u` harmonic on an open set containing
`B̄(x₀,R)` and bounded there, `u(x₀+h) = ∑ₘ∂ₕᵐu(x₀)/m!` when `2ne|h| < R`
(`CliffordAnalysis.hasSum_iteratedDirDeriv_of_harmonicOnNhd`, `CliffordAnalysis/Harmonic/Analyticity.lean`),
and so is each coordinate of a `C²` function with `Df = 0`
(`CliffordAnalysis.hasSum_iteratedDirDeriv_of_smoothDirac`), and its Taylor series is a series of
spherical monogenics [DSS92, II.1.6.3, Theorem 1, p. 187]: each term `h ↦ Dᵏf(x₀)(h,…,h)`
is the realization of a homogeneous monogenic polynomial of degree `k`
(`CliffordAnalysis.exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm`,
`CliffordAnalysis.eventually_hasSum_cliffordTaylorTerm`, `CliffordAnalysis/Harmonic/MonogenicTaylor.lean`).
The series converges on every ball in the domain [DSS92, II.1.6.3, Theorem 1]: if `f` is
monogenic on `B(x₀,R)`, then `f(x) = ∑ₖDᵏf(x₀)(x−x₀,…,x−x₀)/k!` throughout
`B(x₀,R)`, normally convergent on smaller closed balls, so locally uniformly, and monogenic
polynomials are dense in the monogenic functions on a ball
(`CliffordAnalysis.hasSum_cliffordTaylorTerm_of_ball_subset`,
`CliffordAnalysis.exists_summable_norm_cliffordTaylorTerm_le`,
`CliffordAnalysis.tendstoLocallyUniformlyOn_cliffordTaylorTerm`,
`CliffordAnalysis/Harmonic/SphericalExpansion.lean`); for an entire monogenic function the Taylor series converges locally
uniformly on all of `ℝⁿ`, so the monogenic polynomials are dense in the entire monogenic functions [BDS82, 16.4–16.5, p. 143]
(`CliffordAnalysis.tendstoLocallyUniformly_cliffordTaylorTerm_of_entire`,
`CliffordAnalysis.exists_polynomialMonogenic_norm_sub_lt_of_entire`). Conversely, a series of inner spherical monogenics converging
locally uniformly on `B(0,R)` is monogenic there and is its own Taylor series [BDS82, 11.3.6, p. 74]
(`CliffordAnalysis.monogenic_and_taylor_of_tendstoLocallyUniformlyOn`, `CliffordAnalysis/Harmonic/SphericalMonogenicSeries.lean`).

Read as a multiple power series `∑_{α}xᵅa_α` in the real variables, its terms not grouped by degree, the
Taylor series of `f` monogenic on `B(0,R)`, `n+1 ≥ 2`, converges absolutely only on the smaller ball `|x| < (√2−1)R`
[BDS82, 11.5.3 (iii), pp. 83–84]: the Cauchy kernel `|y−x|^{−N}` is a binomial series in `(|x|²−2⟨x,y⟩)/|y|²`
whose terms, expanded into monomials, have absolute values summing to a series in `2s+s²`, `s = |x|/|y|`, which is
`< 1` exactly for `s < √2−1`; integrated against the Cauchy formula and collected by multi-index, its degree-`k` part
is the `k`-th Taylor term. In an annulus `R₁ ≤ |y| ≤ R₂` the same expansion, with the roles of `x` and `y`
exchanged on the inner sphere, gives the multiple Laurent series for `(√2+1)R₁ < |x| < (√2−1)R₂`
[BDS82, 12.2.3, pp. 92–93] (`CliffordAnalysis.hasSum_kerCoef_mul_monomialPow`,
`CliffordAnalysis.exists_hasSum_monomialPow_smul`, `CliffordAnalysis.eq_tsum_monomialPow_smul_add_tsum_kerCoef_smul`,
`CliffordAnalysis/FunctionTheory/MultipleTaylor.lean`). It is unique, as the source asserts: two such series, absolutely convergent and equal in an open shell, have the same coefficients
`a_α` and the same outer series degree by degree, since along rays they regroup into a Laurent series in one variable
(`CliffordAnalysis.eq_of_multipleLaurent_eq`, `CliffordAnalysis.eq_cauchyMultiCoeff_of_multipleLaurent`, `CliffordAnalysis/FunctionTheory/MultipleLaurentUnique.lean`).
The Taylor terms of the Cauchy kernel,
`qₖ(u,y) = (−1)ᵏ/k! ⟨u,∇_{y}⟩ᵏE(y)`, are left and right inner spherical monogenics of order `k` in `u` and outer ones of order `k` in `y`
(`CliffordAnalysis.isOuterSphericalMonogenic_laurentKernelFun`), with
`∑ₖqₖ(u,y) = E(y−u)` for `|u| < |y|`; with the coefficients `cₖ` of a function holomorphic in `|ζ| < R`,
`∑ₖcₖqₖ(u,y)` converges for `|u| < R|y|` to a left and right monogenic function of `u`, and
`H(u,y) = ∑ₖqₖ(u,y)/k!` is monogenic in `u ∈ ℝⁿ` with `H(0,y) = E(y)` [BDS82, 15.8, pp. 132–134]
(`CliffordAnalysis.laurentKernel`, `CliffordAnalysis.hasSum_laurentKernel`, `CliffordAnalysis.laurentSeries_monogenic`,
`CliffordAnalysis.laurentSeries_inv_factorial_monogenic`, `CliffordAnalysis/Harmonic/LaurentKernel.lean`). On the sphere
`qₖ(ω,η) = σKₖ(ω,η)η`, whence the estimate `|qₖ(u,y)| ≤ C bₖ|u|ᵏ/|y|^{k+n−1}` of [BDS82, 15.8.1] with
`bₖ` polynomial in `k`, and `H(u,·)` is left and right monogenic on `ℝⁿ∖{0}` with `H(u,y) → 0` as `y → ∞`, `n ≥ 3`
(`CliffordAnalysis.exists_norm_laurentKernel_le_uniform`, `CliffordAnalysis.laurentExpKernelFun_monogenic`,
`CliffordAnalysis.tendsto_laurentExpKernel_cocompact`, `CliffordAnalysis/FunctionTheory/LaurentKernelEstimate.lean`). As `bₖ ≤ (2n−3)(k+1)^{n−1}`,
`|H(u,y)| ≤ C(1+|u|/|y|)^{n−1}e^{|u|/|y|}/|y|^{n−1}`, and `|∑ₖ(1+k)ˢqₖ(u,y)/k!| ≤ Cₛ(1+|u|/|y|)^{s+n−1}e^{|u|/|y|}/|y|^{n−1}`, the series
being `(1−Γᵤ)ˢH` term by term [BDS82, 15.8.6, p. 136] (`CliffordAnalysis.exists_norm_laurentExpKernel_le`,
`CliffordAnalysis.exists_norm_tsum_laurentKernel_le`, `CliffordAnalysis/FunctionTheory/LaurentExponentialKernelEstimate.lean`). With
`G(u,y) = ∫₀¹H(su,y) ds = ∑ₖqₖ(u,y)/(k+1)!`, `H` satisfies the equations (15.5), `∂_{uᵢ}H(u,y)+∂_{yᵢ}G(u,y) = 0` for
`y ≠ 0`, `n ≥ 3`, and `G` is left and right monogenic in `u` and in `y` off the origin [BDS82, 15.8.4–15.8.5,
pp. 134–135] (`CliffordAnalysis.fderiv_laurentExpKernel_add_fderiv_laurentIntKernel`, `CliffordAnalysis.laurentIntKernel_eq_integral`,
`CliffordAnalysis.laurentIntKernelFun_smoothMonogenic`, `CliffordAnalysis/FunctionTheory/LaurentExponentialKernelEquations.lean`): term by term
`Dᵤq_{k+1} = −D_{y}qₖ`, the iterated derivatives of `E` being symmetric. Conversely, an analytic `f` satisfying (15.5) with `f(0,y) = E(y)`
is `H`, monogenicity not being needed: along rays its Taylor coefficients obey the recursion of the `qₖ` [BDS82, 15.8.4, pp. 134–135]
(`CliffordAnalysis.eq_laurentExpKernel_of_analyticOnNhd`, `CliffordAnalysis/FunctionTheory/LaurentExponentialKernelUniqueness.lean`). A function harmonic in a ball and continuous
on its closure is there the sum `∑ₖpₖ(x−c)` of homogeneous harmonic polynomials of degree
`k` (`CliffordAnalysis.exists_hasSum_homogeneousHarmonic_ball`), and two power series in one
variable with the same sums near `0` agree (`CliffordAnalysis.eq_of_eventually_hasSum_pow_mul`).
In mathlib's sense, `∑ₘDᵐu(x₀)/m!` is a power series of `u` on the ball of radius
`R/(2ne)` (`CliffordAnalysis.hasFPowerSeriesOnBall_of_harmonicOnNhd`), so harmonic functions are
analytic (`CliffordAnalysis.analyticOnNhd_of_harmonicOnNhd`), and so are `C²` monogenic functions
in coordinates (`CliffordAnalysis.analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac`). The identity
theorem: two harmonic, or two `C²` monogenic, functions on a connected open set that agree near
one point agree everywhere (`CliffordAnalysis.eqOn_of_harmonicOnNhd_of_eventuallyEq`,
`CliffordAnalysis.eqOn_of_smoothDirac_of_eventuallyEq`); a harmonic function on a connected open
set whose derivatives of every order vanish at one point vanishes, as does a monogenic one
(`CliffordAnalysis.eqOn_zero_of_iteratedFDeriv_eq_zero`,
`CliffordAnalysis.eqOn_zero_of_iteratedFDeriv_eq_zero_of_smoothDirac`), and so does one vanishing
with its normal derivative on a piece of a hyperplane (`CliffordAnalysis.eqOn_zero_of_hyperplane`,
`CliffordAnalysis/Harmonic/UniqueContinuation.lean`). Hence a `C²` function with `Df = 0` on a
connected open set vanishing on a piece of `{xⱼ = 0}` vanishes [BDS82, 10.7, p. 65]
(`CliffordAnalysis.eqOn_zero_of_hyperplane_of_smoothDirac`; for `{xⱼ = c}`,
`CliffordAnalysis.eqOn_zero_of_hyperplane_of_smoothDirac_at`).

**Complexification and Hartogs' lemma.** For `N ≥ 2`, a function `u` harmonic on an open set
containing `B̄(b,R) ⊆ ℝ^N` and bounded there by `M` is the restriction to the
real points of a holomorphic function `v` on the polydisc of radius `R/(4eN²)` about `b`, with
`|v| ≤ 2M` there (`CliffordAnalysis.exists_analyticOnNhd_complexify`,
`CliffordAnalysis/Harmonic/Complexification.lean`): `v` sums the Taylor series of `u` with each
term complexified as a coordinate monomial sum (`ClassicalAnalysis.complexifySeries`,
`ClassicalAnalysis/Complexification.lean`). Hartogs' lemma with a continuous majorant: continuous
functions `φₖ` below their closed-ball means on an open `U`, bounded above, with
`limsup φₖ ≤ H` pointwise and `H` continuous, satisfy `φₖ ≤ H+η` eventually,
uniformly on each compact subset of `U` (`ClassicalAnalysis.hartogs_of_submean`); in
`ℂᵈ` it holds for functions below their disc means in each variable separately
(`ClassicalAnalysis.SeparatelySubmeanOn.hartogs`, `ClassicalAnalysis/Subharmonic/Polydisc.lean`), so for
separately subharmonic functions (`ClassicalAnalysis.SeparatelySubharmonicOn.hartogs`).

**Harnack's inequality and the strong maximum principle.** A nonnegative harmonic `u` on
`B(c,R)`, continuous on its closure, satisfies
`((1−ρ)/((1+ρ)^{n−1}))u(c) ≤ u(x) ≤ ((1+ρ)/((1−ρ)^{n−1}))u(c)` with
`ρ = |x−c|/R` (`CliffordAnalysis.harnack_of_harmonicOnNhd`, `CliffordAnalysis/Harmonic/Harnack.lean`).
On a connected open set a harmonic function attaining its maximum is constant
(`CliffordAnalysis.eqOn_of_isMaxOn_of_harmonicOnNhd`), and a harmonic function on `ℝⁿ`
bounded below is constant (`CliffordAnalysis.eq_const_of_harmonicOnNhd_univ_of_bddBelow`).
Harnack's principle: an increasing sequence of harmonic functions on a connected open set, bounded
above at one point, converges locally uniformly to a harmonic function
(`CliffordAnalysis.harnack_principle`, `CliffordAnalysis/Harmonic/HarnackPrinciple.lean`). A
harmonic `u` with values in `ℝ^N` whose `|u|²` attains its maximum on a connected
open set is constant; for the coordinates of a `C²` function with `Df = 0` this is the maximum
modulus theorem [BDS82, 9.9, p. 56]: if `|f|₀` attains its maximum on a connected open set,
`f` is constant
(`CliffordAnalysis.eqOn_of_isMaxOn_sum_sq_of_smoothDirac`, `CliffordAnalysis/Harmonic/MaximumModulus.lean`),
and on a bounded open set, with `f` continuous on the closure, `|f|₀ ≤ M` on the frontier gives
`|f|₀ ≤ M` on the closure [BDS82, 9.10, p. 57]
(`CliffordAnalysis.sum_sq_le_of_forall_frontier_sum_sq_le_of_smoothDirac`).

**Harmonic functions are smooth.** The Poisson integral is `C^∞` in the ball
(`CliffordAnalysis.contDiffOn_poissonIntegral`, `CliffordAnalysis/Harmonic/HarmonicRegularity.lean`),
smoothness passing under the integral over a compact parameter space
(`ClassicalAnalysis.contDiffOn_integral_of_contDiffOn`, `ClassicalAnalysis/ParametricSmooth.lean`).
Harmonic functions are `C^∞`, `n ≥ 2` (`CliffordAnalysis.contDiffAt_of_harmonicAt`), and a
`C²` function with `Df = 0` on an open set is monogenic in the library's `C^∞` sense
(`CliffordAnalysis.smoothMonogenicOnNhd_of_cliffordContDiffOn`). **Cauchy's theorem on boxes and
Morera's theorem.** For a box `I = [a,b]`, `∫_{∂I}dσ f = ∫_I Df` for `f` of class
`C¹` near `I`, `dσ = n dS` with `n` the outer normal
(`CliffordAnalysis.boxFlux_eq_integral_smoothDirac`, `CliffordAnalysis/Harmonic/Morera.lean`), from
mathlib's divergence theorem, so `∫_{∂I}dσ f = 0` for `f` monogenic [BDS82, 9.4, pp. 52–53]
(`CliffordAnalysis.boxFlux_eq_zero`). Conversely, Morera's theorem [BDS82, 10.4, p. 63], `n ≥ 2`: a
function continuous on an open set with vanishing flux through every box in it is monogenic there
(`CliffordAnalysis.smoothMonogenicOnNhd_of_boxFlux_eq_zero`,
`CliffordAnalysis.smoothMonogenicOnNhd_iff_boxFlux_eq_zero`), by mollification and Weierstrass'
theorem, and so for right monogenic functions with `∫_{∂I}f dσ = 0`, by reversion
(`CliffordAnalysis.smoothRightMonogenicOnNhd_of_boxFluxMul_eq_zero`), and so is Painlevé's theorem
(`CliffordAnalysis.smoothRightMonogenicOnNhd_of_smoothRightMonogenicOnNhd_diff_hyperplane`). The derivatives
come from the differentiated kernel, `∂ᵥf(x) = σ(S^{n−1})⁻¹∫_{∂I}(∂ᵥK)(y−x) dσ_y f(y)`,
`K(z) = z/|z|ⁿ`, for `f` monogenic near the box `I` and `x` inside
(`CliffordAnalysis.fderiv_cliffordCoordinates_eq_boxFluxMul`). Hence a `C¹` function with `Df = 0` on an open set is monogenic in the `C^∞` sense
[BDS82, 8.4, p. 47] (`CliffordAnalysis.smoothMonogenicOnNhd_of_cliffordContDiffOn_one`), and a `C²`
function is harmonic iff the flux of `Df` through every box vanishes [BDS82, 10.5, p. 64]
(`CliffordAnalysis.harmonicOnNhd_iff_boxFlux_smoothDirac_eq_zero`). Painlevé's
theorem [BDS82, 10.6, p. 64], `n ≥ 2`: a function continuous on an open set and monogenic off a
hyperplane `xₖ = c` is monogenic
(`CliffordAnalysis.smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_hyperplane`), the flux being
additive (`CliffordAnalysis.boxFlux_split`) and small through thin slices; so, as instances of the Painlevé theorem
for surfaces [BDS82, 28.3, p. 215], off any hyperplane `⟨x,ν⟩ = d`, by a reflection carrying it to
`x₀ = d`, and off any sphere `|x−c| = r`, by the inversion about the antipode of a point of the sphere, which carries
the sphere to a hyperplane
(`CliffordAnalysis.smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_affineHyperplane`,
`CliffordAnalysis.smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_sphere`, `CliffordAnalysis/Harmonic/Painleve.lean`);
and off the graph `xₖ = φ(x̂)` of a Lipschitz `φ`, by the box argument run over thin columns, each
meeting the graph in a slab of height `O(δ)` whose flux is at most the oscillation of `f` times its faces
(`CliffordAnalysis.smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_lipschitzGraph`), hence off any regular level set
`{F = 0}`, `F` of class `C¹` with `F′ ≠ 0` there, locally the graph of a Lipschitz function by monotonicity in
a variable with `∂ₖF ≠ 0` and McShane's extension
(`CliffordAnalysis.smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_zeroSet`), and off finitely many such, one at a
time (`CliffordAnalysis.smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_biUnion_zeroSet`); all of these hold for right monogenic
functions, by reversion (`CliffordAnalysis.smoothRightMonogenicOnNhd_of_smoothRightMonogenicOnNhd_diff_zeroSet` and its
siblings). Two-sided, for `f`, `g`
of class `C¹`, `∫_{∂I}g dσ f = ∫_{I}((gD)f+g(Df))` [BDS82, 9.2, p. 52]
(`CliffordAnalysis.boxFluxMul_eq_integral`), which vanishes for `g` right and `f` left monogenic
[BDS82, 9.3, p. 52] (`CliffordAnalysis.boxFluxMul_eq_zero`). **The Cauchy–Pompeiu formula on a box** [BDS82, 9.5, p. 53]:
`f(x) = ∫_{∂I}E(y−x) dσ_y f(y)−∫_{I}E(y−x) Df(y) dy` for `f` of class `C¹` near
the box `I` and `x` inside it (`CliffordAnalysis.cliffordCoordinates_eq_boxFluxMul_fundamentalSolution_sub`),
and `0` for `x` outside (`CliffordAnalysis.boxFluxMul_fundamentalSolution_sub_of_notMem`); between two boxes
`J ⊆ I`, `f(x) = ∫_{∂I}E(y−x) dσ_y f(y)−∫_{∂J}E(y−x) dσ_y f(y)` for `f`
monogenic near `I` minus the interior of `J` (`CliffordAnalysis.cliffordCoordinates_eq_boxFluxMul_sub_boxFluxMul`),
and `∫_{∂I}g dσ f = ∫_{∂J}g dσ f` for `g` right and `f` left monogenic there [BDS82, 9.3, p. 52]
(`CliffordAnalysis.boxFluxMul_eq_boxFluxMul_of_between`), and around finitely many disjoint boxes `Jⱼ ⊆ I`,
`∫_{∂I}g dσ f = ∑ⱼ∫_{∂Jⱼ}g dσ f`, the residue theorem in flux form [BDS82, 12.4.3, p. 102]
(`CliffordAnalysis.boxFluxMul_eq_sum_boxFluxMul`);
outside a box `J`, `f(x) = A−∫_{∂J}E(y−x) dσ_y f(y)` for `f` monogenic off `J^∘` with limit `A`
at infinity [BDS82, 9.8, p. 55] (`CliffordAnalysis.cliffordCoordinates_eq_sub_boxFluxMul_of_tendsto`),
and so **the Cauchy integral formula on a box** [BDS82, 9.6, p. 54]: `f(x) = ∫_{∂I}E(y−x) dσ_y f(y)`, `E(z) = −z/(σ(S^{n−1})|z|ⁿ)`,
for `f` monogenic of class `C¹` near the box `I` and `x` inside it
(`CliffordAnalysis.boxFluxMul_fundamentalSolution_sub`, `CliffordAnalysis/Harmonic/CauchyBox.lean`),
and for `f` only continuous with vanishing flux through every box [BDS82, 10.3, pp. 62–63]
(`CliffordAnalysis.boxFluxMul_fundamentalSolution_sub_of_boxFlux_eq_zero`), for which also
`∫_{∂I}h dσ f = 0` for every right monogenic `h` [BDS82, 10.2, p. 60]
(`CliffordAnalysis.boxFluxMul_eq_zero_of_boxFlux_eq_zero`), `n ≥ 2`: Stokes'
theorem with the regularized kernel `z/(|z|²+ε²)^{n/2}`, whose right Dirac derivative
is an approximate identity, and `ε → 0`. On `C³` functions
`Δ∂ᵥ = ∂ᵥΔ` (`ClassicalAnalysis.laplacian_fderiv_apply`,
`ClassicalAnalysis/HarmonicConstructions.lean`), so the directional derivatives of a harmonic
function are harmonic (`CliffordAnalysis.harmonicOnNhd_fderiv_apply`). **The divergence theorem on
balls.** For `F:ℝⁿ → L(ℝⁿ,V)` of class `C¹` near the closed ball of centre `c` and radius
`R`, `∫_{|x−c|<R}∑ᵢ∂ᵢF eᵢ dx = R^{n−1}∫_{S^{n−1}}F(c+Rω) ω dσ(ω)`
(`CliffordAnalysis.integral_ball_ballDiv_center`, `CliffordAnalysis/Spherical/BallDivergence.lean`): both sides,
as functions of the radius, vanish at `0` and have the derivative `r^{n−1}∫div F(rω) dσ`,
the flux because `|x|² div F` is `(n−1)F(x)x+DF(x)(x)(x)` plus angular derivatives
`xⱼ∂ᵢ−xᵢ∂ⱼ`, whose integrals over spheres vanish by the rotation invariance of `σ`
(`CliffordAnalysis.hasDerivAt_sphereFlux`, `CliffordAnalysis.integral_fderiv_angularField_eq_zero`).
For the field `v ↦ g v f` it gives Stokes' theorem on a ball of `ℝ^{n+1}` [BDS82, 9.2, p. 52],
`∫_{|y−c|=R}g dσ f = ∫_{|y−c|<R}((gD)f+g(Df))`, `∫_{|y−c|=R}g dσ f = Rⁿ∫_{Sⁿ}g(c+Rω) ω f(c+Rω) dσ(ω)`
(`CliffordAnalysis.ballFluxMul_eq_integral`), so Cauchy's theorem on a ball [BDS82, 9.3, p. 52]
(`CliffordAnalysis.ballFluxMul_eq_zero`), and, by the regularized kernel as on boxes, the Cauchy–Pompeiu formula
`f(x) = ∫_{|y−c|=R}E(y−x) dσ_y f(y)−∫_{|y−c|<R}E(y−x) Df(y) dy` [BDS82, 9.5, p. 53]
(`CliffordAnalysis.cliffordCoordinates_eq_ballFluxMul_fundamentalSolution_sub`) and the Cauchy integral formula on a ball
for `f` monogenic of class `C¹` near the closed ball [BDS82, 9.6, p. 54]
(`CliffordAnalysis.ballFluxMul_fundamentalSolution_sub`, `CliffordAnalysis/Harmonic/CauchyBall.lean`), and for `f`
monogenic in the open ball and only continuous on its closure [DSS92, II.0.2.2, Theorem 1, p. 147]
(`CliffordAnalysis.ballFluxMul_fundamentalSolution_sub_of_continuousOn`).
On an annulus `R₁ < |x−c| < R₂`, `0 < R₁`, the divergence theorem gives the difference of the two sphere fluxes
(`CliffordAnalysis.integral_annulus_ballDiv_center`), so Cauchy's theorem, the flux of `g dσ f` being the same through
both spheres (`CliffordAnalysis.ballFluxMul_eq_ballFluxMul_of_annulus`), and the Cauchy integral formula
`f(x) = ∫_{|y−c|=R₂}E(y−x) dσ_y f(y)−∫_{|y−c|=R₁}E(y−x) dσ_y f(y)`
(`CliffordAnalysis.ballFluxMul_sub_ballFluxMul_fundamentalSolution_sub`), the regularized-kernel argument being
stated once for any domain with Stokes' theorem (`CliffordAnalysis.cauchyPompeiu_of_stokes`), and outside a
ball, `f(x) = A−∫_{|y−c|=R}E(y−x) dσ_y f(y)` for `f` monogenic on `|y−c| ≥ R` with limit `A` at
infinity [BDS82, 9.8, p. 55] (`CliffordAnalysis.cliffordCoordinates_eq_sub_ballFluxMul_of_tendsto`).
Hence **the Laurent series in an annulus** [BDS82, 12.2.2, p. 90], `n+1 ≥ 3`: for `f` monogenic of class `C¹`
on `R₁ < |x| < R₂`, `f(x) = ∑ₖAₖ(x)+∑ₖ x Bₖ(x)/|x|^{n+1+2k}` there, with `Aₖ`, `Bₖ` homogeneous
monogenic of degree `k`, both series converging normally on every sphere `|x| = ρ` inside
(`CliffordAnalysis.exists_hasSum_laurent_open_annulus`, `CliffordAnalysis/FunctionTheory/LaurentAnnulus.lean`), and the
coefficients are unique (`CliffordAnalysis.laurent_coeff_unique`): each sphere flux is the Cauchy transform of
`f(R ·)` at `x/R` (`CliffordAnalysis.ballFluxMul_eq_sphereIntegral`), expanded inside and outside the unit
ball, and a vanishing series paired with `Aⱼ|_S` and `(x Bⱼ)|_S` leaves only their norms, the spaces
`𝓜ₖ|_S` and `(x𝓜ₖ)|_S` being mutually orthogonal. The same holds on the punctured ball
`0 < |x| < R`, about an isolated singular point [BDS82, 12.3.2, p. 94], and on `ℝ^{n+1}∖{0}`
(`CliffordAnalysis.exists_hasSum_laurent_punctured_ball`, `CliffordAnalysis.exists_hasSum_laurent_punctured`;
about any point `a`, `CliffordAnalysis.exists_hasSum_laurent_punctured_ball_center`), and outside a ball, where `f → 0` at
infinity leaves only the outer series (`CliffordAnalysis.exists_hasSum_laurent_exterior`, for `f` of class `C¹`),
the expansions on closed sub-annuli sharing a sphere agreeing by uniqueness (`CliffordAnalysis.exists_hasSum_laurent_iUnion`).
On `ℝ^{n+1}∖{0}` both parts are entire in disguise: `f(x) = g₁(x)+x g₂(x/|x|²)/|x|^{n+1}` with `g₁ = ∑Aₖ` and
`g₂ = ∑Bₖ` entire monogenic, both series converging on every ball, and `h = g₁+x g₂` is harmonic on `ℝ^{n+1}` with `h = f` on the
unit sphere; conversely a harmonic `h = g₀+x g₁` gives `g₀+I*g₁`, monogenic off the origin with the same values on the unit
sphere, each function being determined by its trace, so that matching traces is a bijection [BDS82, 32.10.3, pp. 271–272]
(`CliffordAnalysis.exists_entire_add_kelvin_of_punctured`, `CliffordAnalysis.exists_harmonic_eq_on_sphere_of_punctured`,
`CliffordAnalysis.exists_punctured_eq_on_sphere_of_harmonic`, `CliffordAnalysis.eq_zero_of_eq_zero_on_sphere_of_punctured`,
`CliffordAnalysis.eq_zero_of_eq_zero_on_sphere_of_harmonic`, `CliffordAnalysis/FunctionTheory/PuncturedLaurent.lean`). Exponential type reads off the
coefficients: if `|f(x)| ≤ C_{ε}exp((1+ε)(|x|/R₁+R₂/|x|))` for every `ε > 0`, then for every `η > 0`
`‖Aₖ|_{S}‖ ≤ K(1+η)ᵏ/(k!R₁ᵏ)` and `‖(xBₖ)|_{S}‖ ≤ K((1+η)R₂)ᵏ/k!`, by the Cauchy estimates on the spheres of radius
`kR₁/(1+ε)` and `(1+ε)R₂/k` and Stirling's formula, and conversely, with the strict version for `(1−δ)`
[BDS82, 32.11.3, pp. 273–274; 32.12.2–32.12.3, p. 274]
(`CliffordAnalysis.exists_laurent_coeff_le_of_exp_type`, `CliffordAnalysis.exp_type_of_laurent_coeff_le`, `CliffordAnalysis/FunctionTheory/PuncturedLaurentGrowth.lean`).
In an annulus `R₁ < |x| < R₂` the coefficients satisfy `‖Aₖ|_{S}‖ ≤ K(1+δ)ᵏ/R₂ᵏ`, `‖(xBₖ)|_{S}‖ ≤ K((1+δ)R₁)ᵏ` for every `δ > 0`, and with
`1−η` in place of `1+δ` exactly when the function is monogenic near the closed annulus [BDS82, 32.2, 32.7, pp. 265–269]
(`CliffordAnalysis.exists_laurent_coeff_le_of_extension`, `CliffordAnalysis.exists_extension_of_laurent_coeff_le`, `CliffordAnalysis/FunctionTheory/LaurentAnnulusBounds.lean`).
The coefficients are bounded by the data on any sphere, `‖Aₖ|_{S}‖ ≤ R^{−k}K sup_{|y|=R}|f|` and
`‖(xBₖ)|_{S}‖ ≤ R^{n+k}K sup_{|y|=R}|f|`, so a growth bound `|f(x)| ≤ C(1+|x|ˡ+|x|^{−(n+s)})` on
`ℝ^{n+1}∖{0}` makes the Laurent series finite,
`f = ∑_{k≤l}Aₖ+∑_{k≤s}xBₖ|x|^{−n−1−2k}` [BDS82, 12.3.10, p. 98]
(`CliffordAnalysis.exists_laurent_finite_of_growth`); locally, `|f(x)| ≤ C|x|^{−e}` on `0 < |x| < R` leaves only
`Bₖ` with `n+k ≤ e` — a pole of order `s+1` in the source's indexing for `e = n+s` [BDS82, 12.3.2, p. 94], no singular part for
`f` bounded [BDS82, 12.3.9, p. 98] (`CliffordAnalysis.laurent_outer_eq_zero_of_norm_le`,
`CliffordAnalysis.laurent_coeff_norm_le`). **The residue** [BDS82, 12.4.1, p. 100]: the flux
`∫_{|y|=r}dσ_y f(y)` through any sphere of the Laurent annulus is `−σ(Sⁿ)B₀`, the coefficient
of `E(x)` in the first singular term `xB₀/|x|^{n+1} = E(x)(−σB₀)`, the other terms integrating to zero
(`CliffordAnalysis.ballFluxMul_one_eq_residue`); at a simple pole, `|f(x)| ≤ C|x|^{−n}`, it is a limit,
`|x|^{n−1}x f(x) → −B₀` as `x → 0` [BDS82, 12.4.2, p. 101] (`CliffordAnalysis.tendsto_residue_of_norm_le`); at a pole
of order `p+1`, `|f(x)| ≤ C|x|^{−(n+p)}`, it is a limit of radial derivatives,
`(d/dt)ᵖ [t^{p+n−1}x f(x)] → −p! B₀` along every ray `x = tω`, `t → 0⁺`
(`CliffordAnalysis.tendsto_iteratedDeriv_residue`). **The removable singularity at infinity**: a monogenic function
bounded outside a ball has a limit at infinity (`CliffordAnalysis.exists_tendsto_cocompact_of_norm_le`), its inversion
having at most a simple pole at `0` [BDS82, 12.3.9, p. 98; DSS92, II.1.9.2, p. 201]; so with finitely many poles and
bounded outside a ball, `f` is a constant plus its singular parts (`CliffordAnalysis.eq_add_singular_parts_of_norm_le`).
A pole need not explode [BDS82, 12.3.13, p. 100]: the inversion of `e₁x₀+e₀x₁` is monogenic off `0`, zero on
the `x₂`-axis and `t^{−(n+1)}e₀e₁` at `te₀` (`CliffordAnalysis.exists_pole_eq_zero_on_axis`). At a pole,
`|f(x)| ≤ C|x|^{−(n+s)}`, `f` minus its singular part `∑_{k≤s}I*Bₖ` is monogenic across it [BDS82, 12.3.5, p. 95]
(`CliffordAnalysis.exists_regular_part_of_norm_le`, about any point
`CliffordAnalysis.exists_regular_part_of_norm_le_center`), by the removable singularity theorem; so a function
monogenic off finitely many poles is an entire monogenic function plus its singular parts
(`CliffordAnalysis.exists_entire_add_singular_parts`), and with a limit `c` at infinity it is `c` plus its
singular parts, partial fractions [BDS82, 12.3.12, p. 99] (`CliffordAnalysis.eq_add_singular_parts_of_tendsto`).
**Mittag-Leffler's theorem** [BDS82, 12.3.6, pp. 95–97], `n ≥ 2`: for distinct points `aᵢ` with `|aᵢ| → ∞` and
functions `Gᵢ` monogenic off `aᵢ`, some `f` monogenic off the `aᵢ` has `f−Gᵢ` monogenic near each `aᵢ`
(`CliffordAnalysis.exists_mittagLeffler`, `CliffordAnalysis/Harmonic/MittagLeffler.lean`): `f = ∑ᵢ(Gᵢ−Zᵢ)` with `Zᵢ` a
Taylor polynomial of `Gᵢ` within `2^{−i}` on `|x| ≤ |aᵢ|/2`, a series of monogenic functions converging uniformly on
balls (`CliffordAnalysis.monogenicOn_tsum`).
Two functions with the same singular parts differ by an entire monogenic function, so those with singular parts `Gᵢ` are
exactly the Mittag-Leffler function plus an entire one [BDS82, 12.3.7, p. 97] (`CliffordAnalysis.exists_hasSingularParts_iff`,
`CliffordAnalysis/Harmonic/Meromorphic.lean`).
**The residue theorem on a ball** [BDS82, 12.4.3, p. 101]: for `g` right and `f` left monogenic near a closed ball minus
finitely many points `a_j`, `∫_{|y−c|=R}g dσ f = ∑ⱼ∫_{|y−aⱼ|=rⱼ}g dσ f` for disjoint closed
balls around the `a_j` (`CliffordAnalysis.ballFluxMul_eq_sum_ballFluxMul`); with `g = 1` each term is the residue of
`f` at `a_j`, so `∫_{|y−c|=R}dσ f = −σ(Sⁿ)∑ⱼB_{j,0}`, the sum of the residues
(`CliffordAnalysis.ballFluxMul_one_eq_sum_residues`); for `g` right monogenic with Taylor terms `Gⱼ` and `f` with Laurent series `∑Aₖ+∑I*Bₖ`
about the point, the residue is `∑ₖ∫_{|y|=1}Gₖ dσ I*Bₖ`, inner and outer spherical monogenics of different
orders being orthogonal [DSS92, IV.6.3, Theorem 6.3.1] (`CliffordAnalysis.hasSum_ballFluxMul_residue_laurent`); with
`I*Bₖ = ∑ᵢ∂ᵢE c_{k,i}` it is `∑ₖ∑ᵢ(−1)^{k+1}σ(Sⁿ) ∂ᵢGₖ(0) c_{k,i}`, the Taylor coefficients of `g` paired
with the Laurent coefficients of `f` (`CliffordAnalysis.hasSum_ballFluxMul_residue_coeff`); in the source's orientation, `f` right monogenic
with the singularity and `g` left monogenic, `∫_{|y|=r}f dσ g = ∑ₖ∫_{|y|=1}Qₖ dσ gₖ` with the Taylor terms of `g` and the
singular Laurent terms of `f` (`CliffordAnalysis.hasSum_ballFluxMul_residue_right`). **Morera's theorem with spheres** [BDS82, 10.4, p. 63], `n ≥ 2`:
a continuous function with vanishing flux through every sphere bounding a closed ball in an open set is monogenic
there (`CliffordAnalysis.smoothMonogenicOnNhd_of_ballFluxMul_eq_zero`,
`CliffordAnalysis.smoothMonogenicOnNhd_iff_ballFluxMul_eq_zero`), as for boxes, by mollification, and so for right
monogenic functions with `∫_{|y−c|=ρ}f dσ = 0`, by reversion
(`CliffordAnalysis.smoothRightMonogenicOnNhd_of_ballFluxMul_eq_zero`); under its hypotheses, right monogenic weights
have vanishing flux [BDS82, 10.2, p. 60] and the Cauchy integral formula holds [BDS82, 10.3, pp. 62–63]
(`CliffordAnalysis.ballFluxMul_eq_zero_of_ballFluxMul_eq_zero`,
`CliffordAnalysis.ballFluxMul_fundamentalSolution_sub_of_ballFluxMul_eq_zero`); and a `C²` function is
harmonic iff the flux of `Df` through every such sphere vanishes [BDS82, 10.5, p. 64]
(`CliffordAnalysis.harmonicOnNhd_iff_ballFluxMul_smoothDirac_eq_zero`). **The derivatives on a ball**: for `f` monogenic
in the open ball and continuous on its closure, `∂ᵥf(x) = σ(S^{n−1})⁻¹∫_{|y−c|=R}(∂ᵥK)(y−x) dσ_y f(y)`,
the kernel differentiated under the integral [BDS82, 12.1.2 (ii), p. 85]
(`CliffordAnalysis.fderiv_cliffordCoordinates_eq_ballFluxMul`, `CliffordAnalysis.hasFDerivAt_ballFluxMul_cauchyKernel_sub`).
Outside the closed ball the Cauchy–Pompeiu expression vanishes, `∫_{|y−c|=R}E(y−x) dσ_y f(y)−∫_{|y−c|<R}E(y−x) Df(y) dy = 0`
[BDS82, 9.5, p. 53] (`CliffordAnalysis.ballFluxMul_fundamentalSolution_sub_of_notMem`).
For right monogenic `f`, `f(x) = ∫_{|y−c|=R}f(y) dσ_y E(y−x)`, by reversion
(`CliffordAnalysis.ballFluxMul_fundamentalSolution_sub_right`).
For `f` of class `C¹` with compact support, `f(x) = ∫E(x−y) Df(y) dy`, i.e. `E⋆Df = f` pointwise
[BDS82, 17.4–17.5, pp. 144–145] (`CliffordAnalysis.cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac`);
for `f` of class `C¹` on an open `Ω`, `f(x) = ∫E(x−t) D(ψf)(t) dt` wherever `ψ = 1`, `ψ` smooth
with compact support in `Ω`, the representation formula on a compact set [BDS82, 17.12, p. 148]
(`CliffordAnalysis.cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_smul`);
for `f` monogenic outside a ball and vanishing at infinity, `f(x) = ∫E(x−t) D(ψf)(t) dt` beyond a cutoff `ψ`,
the representation formula outside a compact set [BDS82, 17.14, p. 149]
(`CliffordAnalysis.cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_cutoff`). On the right,
`f = (fD)⋆E` (`CliffordAnalysis.cliffordCoordinates_eq_integral_smoothRightDirac_mul_fundamentalSolution`), and so
a continuous function of compact support is determined by its Cauchy transform: `E⋆g = 0` almost everywhere
forces `g = 0` [BDS82, 17.11, p. 147] (`CliffordAnalysis.eq_zero_of_integral_fundamentalSolution_mul_eq_zero`), and so does `g⋆E = 0`
(`CliffordAnalysis.eq_zero_of_integral_mul_fundamentalSolution_eq_zero`), and for an integrable `g` of compact support
`E⋆g = 0` forces `g = 0` almost everywhere (`CliffordAnalysis.ae_eq_zero_of_integral_fundamentalSolution_mul_eq_zero`); and a
continuous density `g` on a compact `K` annihilates every function monogenic near `K` iff `g⋆E = 0` off `K`, the
lemma behind Runge's theorem [BDS82, 18.3, p. 151]
(`CliffordAnalysis.integral_mul_eq_zero_iff_integral_mul_fundamentalSolution_eq_zero`); outside `K`, a density with `g⋆E = 0` on a
neighbourhood `ω` of `K` annihilates the functions monogenic off `K` and vanishing at infinity, and conversely such a `g` has
`g⋆E = 0` on `K` [BDS82, 18.19, p. 158] (`CliffordAnalysis.integral_mul_eq_zero_of_tendsto`,
`CliffordAnalysis.integral_mul_fundamentalSolution_eq_zero_of_mem`, `CliffordAnalysis/Harmonic/RungeAnnihilator.lean`), and on every component of `ω` meeting `K`, through the Laurent terms of `E` about the points of `K` [BDS82, 18.20, p. 159] (`CliffordAnalysis.integral_mul_fundamentalSolution_eq_zero_of_mem_connectedComponentIn`, `CliffordAnalysis/FunctionTheory/RungeAnnihilatorComponents.lean`). Such functions
satisfy the maximum modulus theorem outside a ball, their locally uniform limits vanish at infinity, and on the whole space only
`0` is one [BDS82, 17.8–17.9, pp. 146–147] (`CliffordAnalysis.tendsto_cocompact_of_tendstoLocallyUniformlyOn`,
`CliffordAnalysis/Harmonic/RegularAtInfinity.lean`, `CliffordAnalysis.eq_zero_of_smoothDirac_eq_zero_of_tendsto`, `CliffordAnalysis/Harmonic/Liouville.lean`). A function monogenic near a
compact `K` is a Cauchy integral `∫E(x−y) Ψ(y) dy` over a shell around `K`
(`CliffordAnalysis.exists_cliffordCoordinates_eq_integral_fundamentalSolution_of_compact`), so its Riemann sums
approximate it uniformly on `K` by finite sums `∑ₖE(x−aₖ) cₖ` with `aₖ ∉ K`, the first step of
Runge's theorem [BDS82, 18.1, p. 150] (`CliffordAnalysis.exists_sum_fundamentalSolution_mul_approx`; the Riemann sums of any
Cauchy integral of a continuous density vanishing near `K`: `CliffordAnalysis.exists_sum_fundamentalSolution_mul_approx_of_integral`). Hence **Runge's
theorem** [BDS82, 18.4–18.5, pp. 152–153] (`CliffordAnalysis/FunctionTheory/Runge.lean`): when `ℝ^{n+1}∖K` is
connected, a function monogenic of class `C¹` near `K` is a uniform limit on `K` of monogenic polynomials
(`CliffordAnalysis.exists_polynomialMonogenic_norm_sub_lt_of_isPreconnected_compl`). A continuous functional `L` on
`C(K)` killing the monogenic polynomials makes `a ↦ L(E(·−a) c)` harmonic off `K`, by the mean-value
property, and zero far out, where `E(·−a) c` is the uniform limit on `K` of its Taylor partial sums
[BDS82, 16.5, p. 143] (`CliffordAnalysis.exists_polynomialMonogenic_norm_sub_lt_of_ball`); so it is zero off `K`, and
`L` kills the sums `∑ₖE(x−aₖ) cₖ` and with them `f`. When the complement is not connected, for
`S` with a point in each bounded component of `ℝ^{n+1}∖K`, `f` is a uniform
limit on `K` of functions monogenic off finitely many points of `S` [BDS82, 18.7, p. 154]
(`CliffordAnalysis.exists_norm_sub_lt_of_mem_connectedComponentIn`), indeed of a monogenic polynomial plus finitely
many derivatives `∂_{i₁}⋯∂_{iₖ}E(x−t) c`, `t ∈ S` [BDS82, 18.8, p. 154]
(`CliffordAnalysis.exists_mem_span_rungePartialGenerators_norm_sub_lt`; first with the directional derivatives
`⟨u,∇⟩ᵏE`, `CliffordAnalysis.exists_mem_span_rungeGenerators_norm_sub_lt`): near `s ∈ S`, `E(x−a)` is the uniform limit on
`K` of the partial sums of `∑ₖqₖ(a−s,x−s)`, `qₖ(u,y) = (−1)ᵏ/k! ⟨u,∇⟩ᵏE(y)`, by the estimate
`|qₖ(u,y)| ≤ Cδ^{1−n}(2ne|u|/δ)ᵏ` for `|y| ≥ δ`, from the interior estimates for harmonic functions
(`CliffordAnalysis.exists_norm_laurentKernel_le_pow_of_le_norm`), and the harmonic function of the pole vanishes on each
component (`CliffordAnalysis.mem_of_isPreconnected_of_eventually_mem`). The polynomial form holds whenever no component of
`ℝ^{n+1}∖K` is bounded (`CliffordAnalysis.exists_polynomialMonogenic_norm_sub_lt_of_not_isBounded`).
On an open `Ω`: if no component of `Ω∖K` is relatively compact in `Ω`, functions
monogenic on `Ω` approximate on `K` [BDS82, 18.9, p. 155] (`CliffordAnalysis.exists_norm_sub_lt_of_isOpen`); a
compact `K ⊂ Ω` lies in a compact `K′ ⊂ Ω` whose bounded holes meet `ℝ^{n+1}∖Ω`
[BDS82, 18.10, p. 156] (`CliffordAnalysis.exists_isCompact_superset_forall_isBounded`), so a function monogenic on
`Ω` is approximated on each compact subset by functions monogenic off finitely many points of any set meeting
each bounded component of `ℝ^{n+1}∖Ω` [BDS82, 18.12, p. 156]
(`CliffordAnalysis.exists_norm_sub_lt_of_isOpen_of_mem_connectedComponentIn`), and by monogenic polynomials, for
`n+1 ≥ 2`, when that complement has no bounded component, in particular when it is connected and unbounded
[BDS82, 18.13–18.14, p. 157] (`CliffordAnalysis.exists_polynomialMonogenic_norm_sub_lt_of_isOpen`,
`CliffordAnalysis.exists_polynomialMonogenic_norm_sub_lt_of_isOpen_of_isPreconnected`), and when `Ω` is simply connected,
an increasing union of compact sets `Hⱼ ⊂ int H_{j+1}` with connected complements [BDS82, 18.15, p. 157]
(`CliffordAnalysis.exists_polynomialMonogenic_norm_sub_lt_of_exhaustion`). Outside a compact `K`: a function
monogenic off `K` and vanishing at infinity is approximated on each compact subset of `ℝ^{n+1}∖K` by
functions monogenic off finitely many points of any set meeting each component of `K` [BDS82, 18.20, p. 159]
(`CliffordAnalysis.exists_norm_sub_lt_of_tendsto`). **The Hartogs–Rosenthal theorem**
[BDS82, 18.17, p. 157] (`CliffordAnalysis/FunctionTheory/HartogsRosenthal.lean`): if `K` has Lebesgue measure zero and
`ℝ^{n+1}∖K` no bounded component, every continuous `φ` on `K` is a uniform limit of monogenic
polynomials (`CliffordAnalysis.exists_polynomialMonogenic_norm_sub_lt_of_volume_eq_zero`): a smooth `h` of compact support
near `φ` (`CliffordAnalysis.exists_contDiff_norm_sub_lt`, by Stone–Weierstrass) is `E⋆Dh`; the part of `Dh`
away from `K` gives Cauchy-kernel sums, and the part on a thin neighbourhood of the null set `K` a uniformly small
integral (`CliffordAnalysis.exists_forall_norm_integral_fundamentalSolution_mul_lt`). For any null compact `K`,
functions monogenic off finitely many points of a set meeting each bounded component of
`ℝ^{n+1}∖K` approximate every continuous function on `K`
(`CliffordAnalysis.exists_norm_sub_lt_of_volume_eq_zero`).

**The Teodorescu
transform** (`CliffordAnalysis/Harmonic/CauchyTransform.lean`) solves the inhomogeneous equation: for `g` of class `C¹` with compact support, `Tg = E⋆g` is of class
`C¹` and `D(Tg) = g` [BDS82, 19.6, p. 165] (`CliffordAnalysis.smoothDirac_teodorescu`), and on the right `(g⋆E)D = g`
(`CliffordAnalysis.smoothRightDirac_teodorescu`); applied to a cutoff of `g`,
it solves `Df = g` near any compact subset of an open set on which `g` is of class `C¹`
(`CliffordAnalysis.exists_smoothDirac_eq_of_compact`). The Teodorescu transform vanishes at infinity
(`CliffordAnalysis.tendsto_teodorescu_cocompact`), so by Liouville's theorem it is the only `C¹` solution of
`Df = g` vanishing at infinity (`CliffordAnalysis.eq_teodorescu_of_tendsto`).
A function `u` right monogenic off a compact `K` defines the functional `Tᵤf = ∫u D(φf)` on the functions monogenic in
`Ω ⊃ K`, independent of the cutoff `φ` equal to `1` near `K`, by Green's identity; the point evaluation is `Tᵤ` for
`u = E(a−·)`, and a `u` vanishing outside a larger compact set gives `0` [BDS82, 22.4, 22.7, 22.9–22.11, pp. 171–176]
(`CliffordAnalysis.fantappiePairing_eq_of_mem_fantappieCutoffs`, `CliffordAnalysis.cliffordCoordinates_eq_fantappiePairing_fundamentalSolution`,
`CliffordAnalysis/AnalyticFunctional/AnalyticFunctionals.lean`).

On the whole space, `Df = g` is solvable for every `g` of class `C¹`,
with no condition at infinity (`CliffordAnalysis.exists_smoothDirac_eq`, `CliffordAnalysis/Harmonic/DiracSolvability.lean`):
`f = ∑ₖ(Tₖ−Zₖ)` for the Teodorescu transforms `Tₖ` of the pieces of `g` on annuli and monogenic polynomials `Zₖ`
within `2^{−k}` of them on `|x| ≤ k/2`, as in Mittag-Leffler's theorem; by reversion, `fD = g` as well
(`CliffordAnalysis.exists_smoothRightDirac_eq`). On an arbitrary open `Ω`, `Df = g` is solvable for `g` of
class `C¹` on `Ω`, with `f` as regular as `g` [BDS82, 19.2, p. 161] (`CliffordAnalysis.exists_smoothDirac_eqOn_regular`,
`CliffordAnalysis.exists_smoothDirac_eqOn_of_cliffordSmoothOn`, `CliffordAnalysis/FunctionTheory/DiracSolvabilityOpen.lean`), and so are
`fD = g` (`CliffordAnalysis.exists_smoothRightDirac_eqOn_regular`) and Poisson's equation `Δu = h` for `h` of class
`C²` (`CliffordAnalysis.exists_smoothLaplacian_eqOn_regular`, `CliffordAnalysis.exists_smoothLaplacian_eqOn_of_cliffordSmoothOn`): the same
scheme along the exhaustion `Lₖ = {|y| ≤ k, d(y,Ωᶜ) ≥ 1/(k+1)}`, the corrections `Zₖ` now monogenic on `Ω`
by Runge's theorem with poles in `Ωᶜ`, each bounded hole of `Lₖ` meeting `Ωᶜ`
(`CliffordAnalysis.exists_mem_compl_of_isBounded_connectedComponentIn`). For `g` of class `Cᵐ`, `m ≥ 1`, `f` is of class `Cᵐ`
(`CliffordAnalysis.exists_smoothDirac_eq_of_cliffordContDiffOn`), the Teodorescu transform preserving `Cᵐ`
(`CliffordAnalysis.cliffordContDiffOn_teodorescu`); applied twice, with `D² = −Δ`, it solves **Poisson's equation**
`Δu = h` on the whole space for `h` of class `C²` (`CliffordAnalysis.exists_smoothLaplacian_eq`). One solution
serves every regularity (`CliffordAnalysis.exists_smoothDirac_eq_regular`), so `D` maps the smooth functions on
`ℝ^{n+1}` onto themselves (`CliffordAnalysis.exists_smoothDirac_eq_of_cliffordSmoothOn`), and so does `Δ`
(`CliffordAnalysis.exists_smoothLaplacian_eq_of_cliffordSmoothOn`), and so does the right Dirac operator
(`CliffordAnalysis.exists_smoothRightDirac_eq_regular`, `CliffordAnalysis.exists_smoothRightDirac_eq_of_cliffordSmoothOn`); a solution of Poisson's equation vanishing at infinity
is unique, by Liouville's theorem (`CliffordAnalysis.eq_of_smoothLaplacian_eq_of_tendsto`).
With slow growth the solution keeps slow growth [BDS82, 19.4, p. 162]: for `|g(x)| ≤ c(1+|x|)ˡ` some `f` with
`Df = g` has `|f(x)| ≤ C(1+|x|)^{2l+4}`, the Teodorescu transforms of the pieces of `g` being corrected by their Taylor
polynomials of degree `l+2`, through the Cauchy estimates for the Taylor terms of a monogenic function
(`CliffordAnalysis.exists_smoothDirac_eq_of_norm_le`, `CliffordAnalysis.norm_cliffordTaylorTerm_le`,
`CliffordAnalysis.exists_norm_teodorescu_le`, `CliffordAnalysis/Harmonic/DiracSolvabilityGrowth.lean`).

**The Teodorescu transform over a domain**: the Cauchy
integral `∫E(x−y) Ψ(y) dy` of an integrable density is monogenic where `Ψ` vanishes
(`CliffordAnalysis.smoothMonogenicOnNhd_integral_fundamentalSolution_mul`, by Morera's theorem) — for `Ψ` of compact support,
off its support and vanishing at infinity [BDS82, 17.10, p. 147]
(`CliffordAnalysis.smoothMonogenicOnNhd_integral_fundamentalSolution_mul_of_hasCompactSupport`) — so for `g` of class
`C¹` and integrable on an open `Ω`, `f(x) = ∫_{Ω}E(x−y) g(y) dy` is of class `C¹` on `Ω` with
`Df = g` there [BDS82, 19.6, p. 165] (`CliffordAnalysis.smoothDirac_integral_fundamentalSolution_mul_indicator`), and of
class `Cᵐ` on `Ω` whenever `g` is (`CliffordAnalysis.smoothDirac_integral_fundamentalSolution_mul_indicator_regular`); off
`Ω̄` it is monogenic, and for `Ω` bounded it vanishes at infinity
(`CliffordAnalysis.smoothMonogenicOnNhd_integral_fundamentalSolution_mul_indicator`,
`CliffordAnalysis.tendsto_integral_fundamentalSolution_mul_cocompact`). On the right, `∫_{Ω}g(y) E(x−y) dy` has
`fD = g` on `Ω` (`CliffordAnalysis.smoothRightDirac_integral_mul_fundamentalSolution_indicator`).

**The additive
Cousin problem** for `Ω₁∪Ω₂ = ℝ^{n+1}`: a function monogenic on `Ω₁∩Ω₂` is `f₁+f₂` with
`fᵢ` monogenic on `Ωᵢ` [BDS82, 21.3, p. 168] (`CliffordAnalysis.exists_add_eq_of_union_eq_univ`), by a smooth cutoff
and the smooth solvability of `Du = h`; for any two open sets, with `Du = h` solved on
`Ω₁∪Ω₂` (`CliffordAnalysis.exists_add_eq_of_isOpen`), whence Poincaré's theorem: a function monogenic on
`Ω∖(F₁∪F₂)`, `Fᵢ` closed, is a sum of functions monogenic on `Ω∖Fᵢ` [BDS82, 21.4, p. 168]
(`CliffordAnalysis.exists_add_eq_of_isClosed`). **Mittag-Leffler's theorem** for an open cover [BDS82, 21.2, p. 167]:
for `g_{ik}` monogenic on `Uᵢ∩Uₖ` with `g_{ik}+g_{kl}+g_{li} = 0`, some `Gᵢ` monogenic on `Uᵢ` have
`g_{ik} = Gₖ−Gᵢ` (`CliffordAnalysis.exists_sub_eq_of_cocycle`), through mathlib's smooth partitions of unity on the
open set `⋃Uᵢ`; hence singular parts may be prescribed at any set without accumulation point in an open
`Ω` [BDS82, 21.5, p. 168] (`CliffordAnalysis.exists_smoothMonogenicOnNhd_eq_add_of_discrete`). On the whole space this gives
Mittag-Leffler's theorem a second time, as the source's 21.1 remarks (`CliffordAnalysis.exists_hasSingularParts_of_cocycle`, `CliffordAnalysis/FunctionTheory/MittagLefflerCover.lean`). Integration by parts: `∫((gD)f+g(Df)) = 0` for `f` of class `C¹` with
compact support [BDS82, 9.2, p. 52] (`CliffordAnalysis.integral_smoothRightDirac_mul_add_mul_smoothDirac_eq_zero`), so `∫h Df = 0` for `h` right monogenic on
`ℝ^{n+1}` (`CliffordAnalysis.integral_mul_smoothDirac_eq_zero_of_smoothRightDirac_eq_zero`); and a
`C¹` function of compact support with `Df = 0` vanishes, being `E⋆Df`
(`CliffordAnalysis.eq_zero_of_hasCompactSupport_of_smoothDirac_eq_zero`).

The representation formula outside any compact `K`: for `f` monogenic
off `K` with `f → 0` at infinity, `f(x) = ∫E(x−t) D(ψf)(t) dt` off a compact `H` with `ψ = 1` off `H` and
`ψ = 0` near `K` [BDS82, 17.14, p. 149]
(`CliffordAnalysis.cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_of_isCompact`), and a `C¹` function on
`ℝ^{n+1}` monogenic outside a compact set and vanishing at infinity is `E⋆Df` [BDS82, 17.17, p. 149]
(`CliffordAnalysis.cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_of_tendsto`).

**Outside a compact set** `K` (`CliffordAnalysis/Harmonic/ExteriorDecomposition.lean`), a
monogenic function is `u+v` with `u` entire monogenic and `v` monogenic off `K` vanishing at infinity — the principal
part of a Laurent series — with `u = ψf−T(D(ψf))` for a cutoff `ψ` (`CliffordAnalysis.exists_smoothMonogenic_add_of_isCompact`), and the decomposition is unique, by Liouville's theorem
(`CliffordAnalysis.eq_of_add_eq_of_isCompact`); so a function monogenic outside a compact set and bounded at infinity has
a limit there, its entire part being constant (`CliffordAnalysis.exists_tendsto_cocompact_of_isCompact`), and one with `|f(x)| ≤ C(1+|x|)ᵏ` there is a monogenic polynomial of
degree at most `k` plus a function vanishing at infinity (`CliffordAnalysis.exists_polynomialMonogenic_add_of_isCompact`); the
same decomposition holds for right monogenic functions (`CliffordAnalysis.exists_smoothRightMonogenic_add_of_isCompact`).
For `K` compact in an open `Ω`, a function monogenic on `Ω∖K` is likewise uniquely the sum of one
monogenic off `K` vanishing at infinity and one monogenic on `Ω`, `M(Ω∖K) = M₀(ℝ^{n+1}∖K)⊕M(Ω)`
[DSS92, Theorem 5.3.1] (`CliffordAnalysis.exists_add_of_isCompact_subset`, `CliffordAnalysis.eq_of_add_eq_of_isCompact_subset`).

**Poisson's equation on
a bounded domain**: for `h` of class `C²` and bounded on a bounded open `Ω`, `u = T_{Ω}T_Ω(−h)` is of
class `C²` on `Ω` with `Δu = h` there, and of class `Cᵐ` on `Ω` whenever `h` is
(`CliffordAnalysis.exists_smoothLaplacian_eqOn_of_isBounded`), smooth for smooth data
(`CliffordAnalysis.exists_smoothLaplacian_eqOn_of_isBounded_of_cliffordSmoothOn`); two solutions continuous on `Ω̄` and equal on the
frontier are equal, by the weak maximum principle (`CliffordAnalysis.eqOn_closure_of_smoothLaplacian_eqOn`).

**The Cauchy integral of continuous data on a sphere is monogenic off the sphere**, `n ≥ 2`:
`x ↦ ∫_{|y−c|=R}E(y−x) dσ_y f(y)` for `f` continuous on `|y−c| = R`
(`CliffordAnalysis.smoothMonogenicOnNhd_ballFluxMul_fundamentalSolution`), by Morera's theorem with spheres, its fluxes
vanishing by Fubini and Cauchy's theorem, and it vanishes at infinity as `O(|x|^{−n})`
(`CliffordAnalysis.tendsto_ballFluxMul_fundamentalSolution_cocompact`); for the unit sphere and `L²` data, `n+1 ≥ 3` [DSS92, II.1.6.2, p. 185].
**The Cauchy integral formula on a ball with holes** [BDS82, 9.6, p. 54]: for `f` monogenic near a closed ball minus
finitely many points `a_j`, surrounded by disjoint closed balls inside it, and `x` in the ball outside them,
`f(x) = ∫_{|y−c|=R}E(y−x) dσ_y f(y)−∑ⱼ∫_{|y−aⱼ|=rⱼ}E(y−x) dσ_y f(y)`
(`CliffordAnalysis.ballFluxMul_sub_sum_ballFluxMul_fundamentalSolution_sub`), by the residue theorem with `x` as one
more point.

**The mean-value property characterizes harmonic functions.** For `n ≥ 2`, a continuous function
on an open set with `u(y) = σ(S^{n−1})⁻¹∫u(y+rω) dσ(ω)` on every sphere
whose closed ball lies in the set is harmonic there
(`CliffordAnalysis.harmonicOnNhd_of_hasSphereMeanValueOn`,
`CliffordAnalysis/Harmonic/MeanValueConverse.lean`), and so is one with it on the small spheres about
each point (`CliffordAnalysis.harmonicOnNhd_of_hasLocalSphereMeanValueOn`); such functions obey the
maximum principle on balls (`CliffordAnalysis.le_of_hasLocalSphereMeanValueOn`). **The Schwarz
reflection principle**: for `ρ` the reflection in a hyperplane `v^⊥` and `Ω` open
with `ρΩ ⊆ Ω`, a function harmonic on `Ω∩{⟨v,x⟩ > 0}`,
continuous up to `v^⊥` and vanishing there, extends by `u(x) = −u(ρx)` to a harmonic
function on `Ω` (`CliffordAnalysis.harmonicOnNhd_reflectionExtension`,
`CliffordAnalysis/Harmonic/Reflection.lean`). `σ` is invariant under every linear isometry
(`CliffordAnalysis.integral_comp_linearIsometrySphereHomeomorph`), and the Laplacian commutes with
linear isometries (`ClassicalAnalysis.laplacian_comp_linearIsometryEquiv`).

#### The Funk–Hecke formula

`CliffordAnalysis/Spherical/FunkHecke.lean` proves the Funk–Hecke formula. For
`F:ℝ → ℝ` put

```math
\lambda_k(F)=\frac1{\dim\mathcal H_k}\int_{S^{n-1}}\!\int_{S^{n-1}}F(\langle\omega,\eta\rangle)\,Z_k(\omega,\eta)\,d\sigma(\omega)\,d\sigma(\eta)
```

(`CliffordAnalysis.funkHeckeCoefficient`); the inner integral does not depend on `η`, so
`λₖ(F) = ∫F(⟨ω,η⟩)Zₖ(ω,η) dσ(ω)/Zₖ(η,η)`
for every `η` (`CliffordAnalysis.funkHeckeCoefficient_eq`). For every `n`, every continuous
`F`, every `Y ∈ 𝓗ₖ` and every `η ∈ S^{n−1}`,

```math
\int_{S^{n-1}}F(\langle\omega,\eta\rangle)\,Y(\omega)\,d\sigma(\omega)=\lambda_k(F)\,Y(\eta)
```

(`CliffordAnalysis.integral_comp_inner_mul_sphericalHarmonic`), and `λₖ` is linear on
continuous functions (`CliffordAnalysis.funkHeckeCoefficient_add`,
`CliffordAnalysis.funkHeckeCoefficient_const_mul`). Every element of `𝓗ₖ` invariant
under the rotations fixing `η` is `Y(η) Zₖ(·,η)/Zₖ(η,η)`, for every `n`
(`CliffordAnalysis.eq_div_zonalKernel_mul_of_invariant`). For a real polynomial `F`,
`F(⟨ω,η⟩) = ∑_{k≤deg F}λₖ(F) Zₖ(ω,η)`
(`CliffordAnalysis.eval_inner_eq_sum_funkHeckeCoefficient_mul_zonalKernel`; with `Cₖ^μ` for
`n ≥ 3`, `CliffordAnalysis.eval_inner_eq_sum_funkHeckeCoefficient_mul_gegenbauerPolynomial`).
For `n ≥ 3`, `μ = (n−2)/2`,
`λₖ(F) = ∫F(⟨ω,η⟩) Cₖ^μ(⟨ω,η⟩) dσ(ω)/Cₖ^μ(1)`
(`CliffordAnalysis.funkHeckeCoefficient_eq_integral_gegenbauerPolynomial`), and for `n = 2`
`λₖ(F) = ∫F(⟨ω,η⟩) Tₖ(⟨ω,η⟩) dσ(ω)`
(`CliffordAnalysis.funkHeckeCoefficient_two_eq_integral_chebyshev`). The pushforward of
`σ` under `ω ↦ ⟨ω,η⟩` is, on polynomials `G`,

```math
\int_{S^{n-1}}G(\langle\omega,\eta\rangle)\,d\sigma(\omega)=\sigma(S^{n-2})\int_{-1}^1G(t)\,(1-t^2)^{(n-3)/2}\,dt
```

for `n ≥ 2` (`CliffordAnalysis.integral_eval_inner_eq_gegenbauerIntegral`, `n ≥ 3`;
`CliffordAnalysis.integral_eval_inner_two_eq_gegenbauerIntegral`, `n = 2`, `σ(S⁰) = 2`).
Hence, for a real polynomial `F`, the classical one-variable form

```math
\lambda_k(F)=\sigma(S^{n-2})\int_{-1}^1F(t)\,\frac{C_k^\mu(t)}{C_k^\mu(1)}\,(1-t^2)^{(n-3)/2}\,dt\quad(n\ge3),\qquad
\lambda_k(F)=2\int_{-1}^1\frac{F(t)\,T_k(t)}{\sqrt{1-t^2}}\,dt\quad(n=2)
```

(`CliffordAnalysis.funkHeckeCoefficient_eq_intervalIntegral`,
`CliffordAnalysis.funkHeckeCoefficient_two_eq_intervalIntegral`). The formula is classical.

`CliffordAnalysis/Spherical/FunkHeckeContinuous.lean` removes the polynomial hypothesis. For
`n ≥ 2` and every `G` continuous on `[−1,1]` the pushforward formula holds
(`CliffordAnalysis.integral_comp_inner_eq_intervalIntegral`; on the circle
`CliffordAnalysis.integral_comp_inner_two_eq_intervalIntegral`). As an identity of measures on
`ℝ`,

```math
\sigma\circ\bigl(\omega\mapsto\langle\omega,\eta\rangle\bigr)^{-1}=\sigma(S^{n-2})\,(1-t^2)^{(n-3)/2}\,\mathbf 1_{[-1,1]}(t)\,dt\qquad(n\ge2)
```

(`CliffordAnalysis.map_inner_eq_withDensity`; `CliffordAnalysis.map_inner_two_eq_withDensity`
with `2(1−t²)^{−1/2}` for `n = 2`). Hence the pushforward formula holds for every `G` that is
a.e. strongly measurable on `[−1,1]`, the two sides being integrable together
(`CliffordAnalysis.integral_comp_inner_eq_intervalIntegral_of_aestronglyMeasurable`). The
Funk–Hecke formula needs `F` continuous on `[−1,1]` only, since `λₖ(F)` depends only
on `F|_{[−1,1]}` (`CliffordAnalysis.integral_comp_inner_mul_sphericalHarmonic_of_continuousOn`,
`CliffordAnalysis.funkHeckeCoefficient_congr_Icc`), and for every such `F` the constants have the
one-variable form above (`CliffordAnalysis.funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn`,
`n ≥ 3`; `CliffordAnalysis.funkHeckeCoefficient_two_eq_intervalIntegral_of_continuousOn`,
`n = 2`). Coordinatewise the formula holds for Clifford-valued spherical harmonics, so for a
spherical monogenic `M ∈ 𝓜ₖ` [DSS92, III.4, (4.4), p. 338]

```math
\int_{S^{n-1}}F(\langle\omega,\eta\rangle)\,M(\omega)\,d\sigma(\omega)=\lambda_k(F)\,M(\eta),\qquad
\int_{S^{n-1}}F(\langle\omega,\eta\rangle)\,\omega M(\omega)\,d\sigma(\omega)=\lambda_{k+1}(F)\,\eta M(\eta)
```

(`CliffordAnalysis.sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic`,
`CliffordAnalysis.sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic`,
`CliffordAnalysis/Spherical/MonogenicFunkHecke.lean`). The zonal harmonic also bounds point values by
`L²` norms: `|Y(ω)| ≤ √(dim Hₖ/σ(S^{n−1})) ‖Y‖_{L²(σ)}` for a spherical
harmonic of degree `k`, with equality at `Y = Z_ω`, and coordinatewise for Clifford-valued
ones, the spherical monogenics among them (`CliffordAnalysis.abs_scalarSphereRestrict_le`,
`CliffordAnalysis.abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le`,
`CliffordAnalysis/Spherical/SupBound.lean`). The reproducing kernel `Kₖ` of `Mₖ` annihilates the
other pieces of the Hilbert sum, `Mⱼ` for `j ≠ k` and every `ωMⱼ` [DSS92, II.1.7,
pp. 193–194]: in general `∫Kₖ(ω,η)F(η) dσ(η) = ((k+n−2)−Γ)G(ω)/(2k+n−2)`
with `G` the zonal projection of `F`. So `Kₖ` is the kernel of `P(k)`: for every `f ∈ L²(σ;Cl_{0,n})`
and `2k+n−2 ≠ 0`, `P(k)f(ω) = ∫Kₖ(ω,η)f(η) dσ(η)` for almost every `ω`
[DSS92, II.1.7, Theorem 1.7.1, p. 192], and `Q(k)f(ω) = −ω∫Kₖ(ω,η) ηf(η) dσ(η)`
(`CliffordAnalysis.sphereIntegral_sphericalMonogenicKernel_mul_eq`,
`CliffordAnalysis.sphericalMonogenicProjection_ae_eq`,
`CliffordAnalysis.sphericalMonogenicPositionProjection_ae_eq`,
`CliffordAnalysis/Spherical/ProjectionKernel.lean`). With `ν = n/2`, `K_{k+1}(ω,η) = (C_{k+1}^ν(t)+Cₖ^ν(t) ωη)/σ(S^{n−1})`
[DSS92, II.1.7, Theorem 1.7.2, p. 195], from `(k+2μ)Cₖ^μ = 2μ(Cₖ^{μ+1}−tC_{k−1}^{μ+1})` [DLMF, (18.9.8)]
(`CliffordAnalysis.sphericalMonogenicKernel_succ_eq_gegenbauer_half`,
`CliffordAnalysis.sphericalMonogenicProjection_succ_ae_eq_gegenbauer_half`), and
`Q(k+1)f(ω) = −σ⁻¹∫(Cₖ^ν(t)+C_{k+1}^ν(t) ωη)f(η) dσ(η)`
(`CliffordAnalysis.sphericalMonogenicPositionProjection_succ_ae_eq_gegenbauer_half`). The kernels sum to the Cauchy kernel of the unit ball [DSS92, II.1.6.1, (1.7), p. 180]:
for `n ≥ 3` and `|r| < 1`, `∑ₖ rᵏKₖ(ω,η) = (1+rωη)/(σ(S^{n−1})|rω−η|ⁿ)`, and
integrating termwise gives the Cauchy integral formula on the unit ball for every monogenic polynomial,
`P(rω) = ∫(1+rωη)P(η)/(σ(S^{n−1})|rω−η|ⁿ) dσ(η)` [DSS92, II.0.2.2,
Theorem 1, p. 147] (`CliffordAnalysis.hasSum_pow_smul_sphericalMonogenicKernel`,
`CliffordAnalysis.sphereIntegral_cauchyKernel_mul_eq_of_polynomialMonogenic`,
`CliffordAnalysis/Spherical/CauchyKernel.lean`). For every `f ∈ L²(σ;Cl_{0,n})` the Cauchy
transform `∫(1+xη)f(η)/(σ(S^{n−1})|x−η|ⁿ) dσ(η)` is, inside the ball, the series
`∑ₖ Mₖ(x)` of homogeneous monogenic polynomials with `Mₖ|_S = P(k)f`, and outside it the series
of outer spherical monogenics `x|x|^{−n−2k}Nₖ(x)` with `(ωNₖ)|_S = −Q(k)f` [DSS92, II.1.6.2,
(1.20)–(1.23), p. 186] (`CliffordAnalysis.exists_hasSum_sphereIntegral_cauchyKernel_mul`,
`CliffordAnalysis.exists_hasSum_sphereIntegral_cauchyKernel_mul_outer`). A monogenic function `g` in the unit ball
whose traces `ω ↦ g(rω)` converge in `L²` to `f` as `r → 1⁻` is the Cauchy transform of
`f`, `g(x) = ∫(1+xη)f(η)/(σ(S^{n−1})|x−η|ⁿ) dσ(η)` for `|x| < 1`, `n ≥ 3` [DSS92,
II.0.2.2, Theorem 1, p. 147; II.1.8.2, Theorem 2, p. 197]: the components `P(k)f` are the Taylor terms of
`g` at `0` (`CliffordAnalysis.cliffordCoordinatesL2_eq_sphereIntegral_cauchyKernel`,
`CliffordAnalysis/Hardy/Cauchy.lean`). Outside the ball, a monogenic function vanishing at infinity with
`L²` boundary value `f` is minus the Cauchy transform of `f` for `|x| > 1`, the components `Q(k)f` being its
Laurent terms [DSS92, II.1.8.2, Theorem 3, p. 198]
(`CliffordAnalysis.cliffordCoordinatesL2_eq_neg_sphereIntegral_cauchyKernel_outer`). Inner and outer monogenic functions are orthogonal on the sphere, Clifford-valued:
`∫_{S^{n−1}}ḡf dσ = 0` for `f` monogenic on `B(0,R)`, `R > 1`, and `g` monogenic outside
`B̄(0,ρ)`, `ρ < 1`, vanishing at infinity, `n ≥ 3` [DSS92, II.1.6.5, Theorem 2, p. 192]
(`CliffordAnalysis.sphereInner_eq_zero_of_monogenic_inner_outer`,
`CliffordAnalysis/Hardy/InnerOuterOrthogonality.lean`). So the Cauchy transform of any `f ∈ L²` tends in `L²` to
`Π₊f` from inside the ball and to `−Π₋f` from outside, and `f` is the difference of these boundary
values [DSS92, II.1.8.1, Theorem 1, p. 197] (`CliffordAnalysis.exists_tendsto_cauchyTransform`). As a
function of `x` the transform is monogenic in the ball and outside it, where it vanishes at infinity
[DSS92, II.1.6.2, (1.19), p. 185] (`CliffordAnalysis.cauchyTransform_monogenic_ball`,
`CliffordAnalysis.cauchyTransform_monogenic_outer`). The Hilbert–Riesz transform is minus the sum of the two boundary values,
`Hf = −(Bv⁺f̂+Bv⁻f̂)` [DSS92, II.1.8.3, p. 199]
(`CliffordAnalysis.exists_tendsto_cauchyTransform_add`). The transform of `f ∈ 𝓜_{0,2}` vanishes in the ball and that
of `f ∈ 𝓜²` outside it [DSS92, II.1.8.2, p. 198]
(`CliffordAnalysis.cauchyTransform_eq_zero_of_mem_hardyOuterL2`,
`CliffordAnalysis.cauchyTransform_eq_zero_of_mem_hardyL2`). The Taylor terms of a monogenic function in the ball are kernel
integrals over any interior sphere, `Tₖ(tω)/k! = (t/r)ᵏ∫Kₖ(ω,η)g(rη) dσ(η)`
[DSS92, II.1.6.3, Theorem 1, pp. 186–187]
(`CliffordAnalysis.cliffordPolynomialRealize_eq_pow_smul_sphereIntegral`). Outside a ball, the Laurent terms are
`−(r/t)^{n−1+k} ω∫Kₖ(ω,η) η g(rη) dσ(η)` at `tω`
[DSS92, II.1.6.4, Theorems 1–2, pp. 189–190]
(`CliffordAnalysis.outerMonogenicTerm_eq_pow_smul_sphereIntegral`). The Taylor and Laurent series with these terms converge to `g`
(`CliffordAnalysis.hasSum_pow_smul_sphereIntegral_sphericalMonogenicKernel`,
`CliffordAnalysis.hasSum_neg_pow_smul_sphereIntegral_sphericalMonogenicKernel`). The kernels are Hermitian, `conj(Kₖ(ω,η)) = Kₖ(η,ω)`, and
the conjugate Cauchy kernel `conj((1+xη)/(σ(S^{n−1})|x−η|ⁿ))` lies in `𝓜²` for
`|x| < 1`, so that the Cauchy kernel is the Szegő kernel of the ball [BDS82, 29.6.4, p. 230]
(`CliffordAnalysis.cliffordConj_sphericalMonogenicKernel`,
`CliffordAnalysis.sphereContinuousL2_szegoKernel_mem_hardyL2`).

The Hilbert transform of [BDeS09] is `H = Π₊−Π₋`, the negative of the Hilbert–Riesz transform, and its
Cauchy transforms `C^± = ±½+½H` are the Szegő projections `Π₊` and `−Π₋`: `H` is
self-adjoint and unitary with `H² = 1`, `𝓜²` and `𝓜_{0,2}` are its eigenspaces for `±1`,
and the Cauchy integral of `f ∈ L²` has the radial boundary values `C^{±}f`, `n ≥ 3` [BDeS09, Theorem 4.1,
Lemmas 4.2–4.3, Proposition 4.4] (`CliffordAnalysis.sphereHilbert`, `CliffordAnalysis.sphereHilbert_eigenspaces`,
`CliffordAnalysis.mem_hardyL2_iff_sphereCauchy`, `CliffordAnalysis.cauchyTransform_boundaryValues`,
`CliffordAnalysis/Hardy/SphereHilbertTransform.lean`). With the Szegő kernel `S(ζ,x) = (1+ζx)/|ζ−x|ⁿ`
and the Garabedian kernel `L = ζS = (ζ−x)/|ζ−x|ⁿ`, the Poisson kernel is `P = S−Lx`, and
`S+Lx = Q̄` with `Q(x,ζ) = (1−x²+2xζ)/|ζ−x|ⁿ`, so `½P+½Q̄ = S` [BDeS09, §§4–5]
(`CliffordAnalysis.algebraMap_poisson_eq_szego_sub`, `CliffordAnalysis.szego_add_garabedian_mul`,
`CliffordAnalysis.half_poisson_add_half_conj`). The interior and exterior Hilbert transforms `H^±`, the
multipliers `k/(n+k−2)` on `Mₖ` and `−1` on `ωMₖ`, resp. `−1` and `(n+k−1)/(k+1)`, are bounded
and self-adjoint, and `f+H⁺f ∈ 𝓜²`, `f+H⁻f ∈ 𝓜_{0,2}`, `n ≥ 2` [BDeS09, §7]
(`CliffordAnalysis.sphereInteriorHilbert_bounded_selfAdjoint`, `CliffordAnalysis.add_sphereInteriorHilbert_mem`).
Through these kernels the harmonic extensions of `f` and `Hf` are Poisson integrals,
`C[Π₊f]−xC[Π₊ζf] = ⟨P,f⟩` and `C[Π₊f]+xC[Π₊ζf] = ⟨Q̄,f⟩` in the ball, and
likewise outside it, `n ≥ 3`; for `|x| > 1` the Cauchy kernel `C(·,x)` lies in `𝓜_{0,2}` and
`(1/aₙ)∫(x−ζ)/|x−ζ|ⁿ dS = x/|x|ⁿ`; and the Poisson integrals of `f` and `H⁺f`, resp. the Kelvin
inversions of those of `f` and `H⁻f`, add up to monogenic functions in the ball, resp. outside it [BDeS09, §§4–5, 7]
(`CliffordAnalysis.harmonicExtension_interior`, `CliffordAnalysis.sphereContinuousL2_cauchyKernel_mem_hardyOuterL2`,
`CliffordAnalysis.sphereIntegral_sub_div_norm_pow`, `CliffordAnalysis.ballPoisson_add_sphereInteriorHilbert_monogenic`,
`CliffordAnalysis/Hardy/SphereHilbertExtension.lean`). For `u` the trace of a smooth function, `n ≥ 3`, the
principal value `H[u](ξ) = (2/aₙ) Pv ∫(1+ξζ)/|ξ−ζ|ⁿ u(ζ) dS(ζ)` exists at every point,
`C[u]` tends to `±½u+½H[u]` from inside and outside the ball, and `H[u]` represents `Hu`
[BDeS09, (3.2)–(3.4)] (`CliffordAnalysis.plemelj_sokhotzki`, `CliffordAnalysis/Hardy/SpherePlemelj.lean`): the
regular part `∫C(η,ξ)(u(η)−u(ξ))` converges absolutely, the principal value of the constant is `1`, and
`C[u]` extends continuously to the closed ball (`CliffordAnalysis.exists_continuousOn_cauchyTransform`).

#### Moments and the mean-value property

`CliffordAnalysis/Spherical/Moments.lean` integrates polynomials over the sphere. The **moments
of the sphere**: for a multi-index `α`,

```math
\int_{S^{n-1}}\omega^\alpha\,d\sigma(\omega)=\frac{2\prod_i\Gamma\bigl(\frac{\alpha_i+1}2\bigr)}{\Gamma\bigl(\frac{|\alpha|+n}2\bigr)}
\quad\text{if every }\alpha_i\text{ is even},\qquad 0\text{ otherwise}
```

(`CliffordAnalysis.integral_unitSphere_prod_pow`, and for the monomials of `MvPolynomial`
`CliffordAnalysis.integral_scalarSphereRestrict_monomial`), for every `n` — at `n = 0` the
sphere is empty and mathlib's `Γ(0) = 0`. The one-variable Gaussian moments
`∫_{ℝ}tᵃe^{−t²/2} dt` vanish for odd `a` and are `2^{(a+1)/2}Γ((a+1)/2)`
for even `a` (`CliffordAnalysis.integral_prod_pow_mul_gaussian`). The library's Gaussian is
`e^{−|x|²/2}`, not the classical `e^{−|x|²}`; the result is the same.

The **mean-value property**: for a real harmonic polynomial `h` and every `r`,

```math
\int_{S^{n-1}}h(r\omega)\,d\sigma(\omega)=\sigma(S^{n-1})\,h(0)
```

(`CliffordAnalysis.integral_eval_smul_of_scalarHarmonic`, at `r = 1`
`CliffordAnalysis.integral_scalarSphereRestrict_of_scalarHarmonic`), with no hypothesis on
`n`; homogeneous harmonics of positive degree have mean zero
(`CliffordAnalysis.integral_scalarSphereRestrict_eq_zero_of_mem_scalarHarmonicSubmodule`). The
coordinates of a harmonic Clifford polynomial are harmonic
(`CliffordAnalysis.cliffordPolynomialCoordinate_polynomialLaplacian`), so the same holds for
`Cl_{0,n}`-valued harmonic polynomials and for monogenic ones
(`CliffordAnalysis.sphereIntegral_realize_smul_of_polynomialHarmonic`,
`CliffordAnalysis.sphereIntegral_sphereRestrict_of_polynomialMonogenic`).

**Pizzetti's formula**: for every real polynomial `p`,

```math
\int_{S^{n-1}}p\,d\sigma=\sigma(S^{n-1})\sum_{j\ge0}\frac{\Delta^jp(0)}{2^jj!\,n(n+2)\cdots(n+2j-2)}
```

(`CliffordAnalysis.integral_scalarSphereRestrict_eq_sum`; the denominators are
`CliffordAnalysis.radialLaplacianIterateConstant_zero_zero`; for `p` homogeneous,
`CliffordAnalysis.integral_scalarSphereRestrict_of_isHomogeneous`).

#### The mean-value property at any centre and over balls

`CliffordAnalysis/Spherical/MeanValue.lean` moves the centre. The translate `h(x+c)` of a real
polynomial is the substitution `Xᵢ ↦ Xᵢ+cᵢ` (`CliffordAnalysis.scalarTranslate`), with
which the Laplacian commutes (`CliffordAnalysis.scalarLaplacian_scalarTranslate`); so for a
harmonic `h`, every centre `c` and every radius `r`,

```math
\int_{S^{n-1}}h(c+r\omega)\,d\sigma(\omega)=\sigma(S^{n-1})\,h(c)
```

(`CliffordAnalysis.integral_eval_add_smul_of_scalarHarmonic`), and likewise for
`Cl_{0,n}`-valued harmonic and monogenic polynomials
(`CliffordAnalysis.sphereIntegral_realize_add_smul_of_polynomialHarmonic`,
`CliffordAnalysis.sphereIntegral_realize_add_smul_of_polynomialMonogenic`), with no hypothesis on
`n`. For the Euclidean ball `B(c,r) = {x:|x−c| < r}` (`CliffordAnalysis.euclideanBall`),
`∫_{B(c,r)}f = ∫₀ʳρ^{n−1}∫_{S^{n−1}}f(c+ρω) dσ(ω) dρ` for
continuous `f` and `n ≥ 1` (`CliffordAnalysis.setIntegral_euclideanBall`), hence
`vol B(c,r) = σ(S^{n−1}) rⁿ/n` (`CliffordAnalysis.volume_real_euclideanBall`) and

```math
\int_{B(c,r)}h(x)\,dx=\mathrm{vol}\,B(c,r)\;h(c)
```

(`CliffordAnalysis.setIntegral_euclideanBall_eval_of_scalarHarmonic`), for Clifford-valued
harmonic and monogenic `P` with the coordinatewise integral
(`CliffordAnalysis.cliffordIntegral_indicator_euclideanBall_of_polynomialHarmonic`,
`CliffordAnalysis.cliffordIntegral_indicator_euclideanBall_of_polynomialMonogenic`), for every
`n` and `r`. In the form of [BDS82, 9.7, p. 54], for a monogenic polynomial `P` and `r > 0`,
`P(c) = (rⁿVₙ)⁻¹∫_{B(c,r)}P` with `Vₙ = σ(S^{n−1})/n` the volume of the unit ball
(`CliffordAnalysis.cliffordPolynomialRealize_eq_smul_cliffordIntegral_of_polynomialMonogenic`).

#### The Dirichlet problem for harmonic polynomials

`CliffordAnalysis/Spherical/Dirichlet.lean` solves the Dirichlet problem on the unit ball for
polynomial boundary data. Let `n ≥ 1`. For every real polynomial `p` there is exactly one
harmonic polynomial `h` with `h|_{S^{n−1}} = p|_{S^{n−1}}`, and `deg h ≤ deg p`
(`CliffordAnalysis.existsUnique_scalarHarmonic_scalarSphereRestrict_eq`,
`CliffordAnalysis.exists_scalarHarmonic_scalarSphereRestrict_eq`); likewise for
`Cl_{0,n}`-valued polynomials, the components of the solution vanishing above the
degree of the data (`CliffordAnalysis.existsUnique_polynomialHarmonic_sphereRestrict_eq`,
`CliffordAnalysis.exists_polynomialHarmonic_sphereRestrict_eq`). Equivalently, restriction to
the sphere is a linear isomorphism from the harmonic polynomials onto the restrictions of all
polynomials (`CliffordAnalysis.scalarHarmonicDirichletEquiv`,
`CliffordAnalysis.harmonicDirichletEquiv`), with inverse the solution operator
(`CliffordAnalysis.scalarDirichletSolution`, `CliffordAnalysis.dirichletSolution`). The homogeneous
components of a harmonic polynomial are harmonic
(`CliffordAnalysis.cliffordHomogeneousComponent_mem_homogeneousHarmonicSubmodule`), and explicitly

```math
H=\sum_k\;\sum_{d-2j=k}H_{d-2j}(P_d),
```

the degree-`k` component of `H` being the sum of the degree-`k` pieces of the harmonic
Fischer decompositions `P_d = ∑ⱼ|x|^{2j}H_{d−2j}` of the components of the data
(`CliffordAnalysis.cliffordHomogeneousComponent_eq_sphereHarmonicComponent`,
`CliffordAnalysis.dirichletSolution_eq_sum`). For `n = 0` the sphere is empty and uniqueness
fails (`CliffordAnalysis.not_injOn_scalarSphereRestrict_zero`); existence holds for every
`n`.

**Maximum principle**: for `n ≥ 1` a real harmonic polynomial attains its maximum and its
minimum over the closed unit ball at points of `S^{n−1}`
(`CliffordAnalysis.exists_mem_unitSphere_isMaxOn_of_scalarHarmonic`,
`CliffordAnalysis.exists_mem_unitSphere_isMinOn_of_scalarHarmonic`).

#### The Laplace–Beltrami operator

In polar coordinates `Δ = ∂ᵣ²+((n−1)/r)∂ᵣ+(1/r²)Δ_S`
[DSS92, II.0.1.4, (0.15)]; on polynomials `r∂ᵣ` is the Euler operator `E` and
`r²∂ᵣ² = E(E−1)`, so `CliffordAnalysis/Spherical/LaplaceBeltrami.lean` defines, on
Clifford-valued and on real polynomials,

```math
\Delta_S=|x|^2\Delta-E(E+n-2),\qquad\text{i.e.}\qquad |x|^2\Delta=E(E+n-2)+\Delta_S
```

(`CliffordAnalysis.polynomialLaplaceBeltrami`, `CliffordAnalysis.scalarLaplaceBeltrami`,
`CliffordAnalysis.polynomialRadiusSquared_polynomialLaplacian`), the two agreeing along
`p ↦ 1⊗p` (`CliffordAnalysis.ofMvPolynomial_scalarLaplaceBeltrami`). On every
Clifford-valued polynomial it factors through the angular operator `Γ = −XD−E`:

```math
\Delta_S=((n-2)-\Gamma)\,\Gamma\qquad(\texttt{CliffordAnalysis.polynomialLaplaceBeltrami\_eq\_angular}),
```

[DSS92, II.0.1.4, (0.16)], `Δ_ξ = ((m−1)−Γ_ξ)Γ_ξ` with `m+1 = n`, as an
operator identity, `X²D² = E(E+n−2)+(n−2)Γ−Γ²` for any linear maps satisfying
`DX+XD = −2E−n`, `[E,X] = X` and `[E,D] = −D`
(`CliffordAnalysis.laplaceBeltrami_identity_of_relations`). `Δ_S` commutes with `|x|²`
and preserves each homogeneous degree (`CliffordAnalysis.polynomialLaplaceBeltrami_polynomialRadiusSquared`,
`CliffordAnalysis.polynomialLaplaceBeltrami_mem_homogeneous`). For `h` homogeneous harmonic of
degree `k`, `Δ_{S}h = −k(k+n−2) h`, and the same on `|x|^{2j}h`
(`CliffordAnalysis.polynomialLaplaceBeltrami_of_mem_homogeneousHarmonicSubmodule`,
`CliffordAnalysis.scalarLaplaceBeltrami_scalarRadiusSquared_pow_mul_of_harmonic`), so `Δ_S`
is diagonal in the scalar Fischer decomposition, multiplying `|x|^{2j}H_{d−2j}` by
`−(d−2j)(d−2j+n−2)` (`CliffordAnalysis.scalarLaplaceBeltrami_scalarFischerAssembly`). On the
monogenic Fischer pieces it is `−k(k+n−2)` on `X^{2j}Mₖ` and `−(k+1)(k+n−1)` on
`X^{2j+1}Mₖ` (`CliffordAnalysis.polynomialLaplaceBeltrami_polynomialPositionPower_even`,
`…_odd`); it does not separate the two `Γ`-eigenvalues of the harmonic piece
`Mₖ⊕XM_{k−1}`. `Δ_S` commutes with the action of `O(n)`
(`CliffordAnalysis.scalarLaplaceBeltrami_scalarOrthogonalAction`). Restricted to the sphere, the
spherical harmonics are eigenfunctions [BDS82, 11.1.3]:

```math
(\Delta_Sh)|_{S^{n-1}}=-k(k+n-2)\,h|_{S^{n-1}},\qquad h\in\mathcal H_k
```

(`CliffordAnalysis.scalarSphereRestrict_scalarLaplaceBeltrami_of_harmonic`). No statement carries a
hypothesis on `n`.

`CliffordAnalysis/Spherical/LaplaceBeltramiSphere.lean` makes `Δ_S` an operator on the
sphere. The restriction of `Δ_{S}p` to `S^{n−1}` depends only on that of `p`, for real
and Clifford-valued polynomials and every `n`:

```math
p|_{S^{n-1}}=q|_{S^{n-1}}\ \Longrightarrow\ (\Delta_Sp)|_{S^{n-1}}=(\Delta_Sq)|_{S^{n-1}}
```

(`CliffordAnalysis.sphereRestrict_polynomialLaplaceBeltrami_eq_of_sphereRestrict_eq`,
`CliffordAnalysis.scalarSphereRestrict_scalarLaplaceBeltrami_eq_of_scalarSphereRestrict_eq`). So
`Δ_S` descends to a linear operator on the restrictions of polynomials
(`CliffordAnalysis.sphereLaplaceBeltrami`, `CliffordAnalysis.scalarSphereLaplaceBeltrami`), with
`Δ_{S}Y = −k(k+n−2) Y` for `Y` the restriction of a harmonic polynomial of degree `k`
(`CliffordAnalysis.sphereLaplaceBeltrami_rangeRestrict_of_mem_homogeneousHarmonicSubmodule`). For
`n ≥ 1`, `p|_{S^{n−1}} = ∑ₖYₖ` and `Δ_S(p|_{S^{n−1}}) = ∑ₖ−k(k+n−2) Yₖ`, with
`Yₖ` the restriction of the degree-`k` component of the Dirichlet solution
(`CliffordAnalysis.sphereLaplaceBeltrami_rangeRestrict_eq_sum`), so the eigenspaces span
(`CliffordAnalysis.iSup_eigenspace_sphereLaplaceBeltrami`), and for `n ≥ 2` the eigenspace of
`−k(k+n−2)` is exactly the restricted `𝓗ₖ`
(`CliffordAnalysis.eigenspace_sphereLaplaceBeltrami`); for `n = 1` the eigenvalue `0` carries
both `𝓗₀` and `𝓗₁`. On Clifford-valued polynomials `Δ_S` commutes
with `O(n)` (`CliffordAnalysis.polynomialLaplaceBeltrami_orthogonalAction`), and on restricted
polynomials `Δ_S(F∘A⁻¹) = (Δ_{S}F)∘A⁻¹`
(`CliffordAnalysis.sphereLaplaceBeltrami_comp_orthogonal`). It is symmetric and nonpositive for
the sphere pairing, `⟨Δ_{S}f,g⟩_σ = ⟨f,Δ_{S}g⟩_σ` and
`∫[conj(Δ_{S}f) f]₀ dσ ≤ 0`
(`CliffordAnalysis.sphereInner_sphereLaplaceBeltrami`,
`CliffordAnalysis.sphereScalarInner_sphereLaplaceBeltrami_self_nonpos`). The spherical Dirac
operator `Γ` [DSS92, II.0.1.4, p. 139] is likewise an operator on the sphere
(`CliffordAnalysis.sphereRestrict_polynomialAngular_eq_of_sphereRestrict_eq`,
`CliffordAnalysis.sphereAngular`, `CliffordAnalysis/Spherical/SphericalDirac.lean`), where
`Δ_S = ((n−2)−Γ)Γ` [DSS92, II.0.1.4, (0.16), p. 140]
(`CliffordAnalysis.sphereLaplaceBeltrami_eq_sphereAngular`) and `Γ` is `−k` on the
restrictions of `𝓜ₖ` and `k+n−1` on those of `x𝓜ₖ`
[DSS92, II.1.12.1, Proposition 3 (i), p. 218]
(`CliffordAnalysis.sphereAngular_rangeRestrict_polynomialPositionPower`); for `n ≥ 1` these
eigenfunctions span (`CliffordAnalysis.iSup_eigenspace_sphereAngular`), and `Γ` is symmetric
for the sphere pairing (`CliffordAnalysis.sphereInner_sphereAngular`). For `n ≥ 2` the eigenspaces
are exactly the restrictions of `𝓜ₖ` and of `x𝓜ₖ` [DSS92, II.1.12.1,
Proposition 4, p. 220] (`CliffordAnalysis.eigenspace_sphereAngular_neg`,
`CliffordAnalysis.eigenspace_sphereAngular_add`). `Γ` commutes with the `Spin`
action `L(s)f = s f(s̄xs)`, on polynomials and on the sphere [DSS92, II.1.12.2, p. 221]
(`CliffordAnalysis.polynomialAngular_spinActionLinear`,
`CliffordAnalysis.sphereAngular_sphereSpinAction`), and `Γx+xΓ = (n−1)x`, so
`Γ(ωF) = ω((n−1)−Γ)F` on the sphere
(`CliffordAnalysis.polynomialAngular_polynomialPosition`,
`CliffordAnalysis.sphereAngular_rangeRestrict_polynomialPosition`).

Both operators extend to self-adjoint operators on `L²(σ)` and `L²(σ;Cl_{0,n})`,
diagonal along the Hilbert sums: `Δ_{S}f = ∑ₖ−k(k+n−2) S(k)f` and
`Γf = ∑ₖ(−k P(k)f+(k+n−1) Q(k)f)` on the `f` for which the series converge
(`CliffordAnalysis.sphereLaplaceBeltramiL2`, `CliffordAnalysis.isSelfAdjoint_sphereLaplaceBeltramiL2`,
`CliffordAnalysis/Spherical/LaplaceBeltramiL2.lean`; `CliffordAnalysis.sphereAngularL2`,
`CliffordAnalysis.isSelfAdjoint_sphereAngularL2`, `CliffordAnalysis/Spherical/SphericalDiracL2.lean`).
For `n ≥ 1` they extend `Δ_S` and `Γ` on restricted polynomials
(`CliffordAnalysis.sphereLaplaceBeltramiL2_sphereRestrictLp`,
`CliffordAnalysis.sphereRestrictL2_mem_graph_sphereAngularL2`), and they are the closures of those
restrictions (`CliffordAnalysis.closure_sphereLaplaceBeltramiL2_domRestrict`,
`CliffordAnalysis.closure_sphereAngularL2_domRestrict`). Both are instances of a Clifford-free
statement: the diagonal operator of an internal Hilbert sum with real eigenvalues is self-adjoint,
and is the closure of every restriction whose domain contains the summands
(`ClassicalAnalysis.isSelfAdjoint_diagonalOperator`, `ClassicalAnalysis.closure_eq_diagonalOperator`,
`ClassicalAnalysis/DiagonalOperator.lean`).
For `n ≥ 2` the eigenvectors of `Γ` are exactly the elements of `Mₖ`, eigenvalue `−k`, and of `ωMₖ`, eigenvalue `k+n−1`, and for a real
polynomial `p`, `p(Γ) = ∑ⱼaⱼΓʲ` is self-adjoint with point spectrum `p(σₚ(Γ))` [DSS92, II.1.3, Theorems 1.3.6–1.3.7, p. 171]
(`CliffordAnalysis.linearPMapPointSpectrum_sphereAngularL2`, `CliffordAnalysis.isSelfAdjoint_sphereAngularPolyL2`,
`CliffordAnalysis/Spherical/SphericalDiracSpectrum.lean`).

The Casimir operators of the actions `H(s)f(x) = f(s̄xs)` and `L(s)f(x) = s f(s̄xs)` of
`Spin(n)` [DSS92, II.1.11], built from the generators `−L_{ij}` and
`−L_{ij}+½eᵢeⱼ` with `L_{ij} = xᵢ∂ⱼ−xⱼ∂ᵢ`, are

```math
C_B(H)=\sum_{i\lt j}L_{ij}^2=\Delta_S,\qquad
C_B(L)=\sum_{i\lt j}\big(-L_{ij}+\tfrac12e_ie_j\big)^2=\Delta_S+\Gamma-\tfrac{n(n-1)}8
```

[DSS92, II.1.11.3, Theorem 1] (`CliffordAnalysis.sum_scalarAngularMomentum_sq`,
`CliffordAnalysis.polynomialCasimirH_eq`, `CliffordAnalysis.polynomialCasimirL_eq`,
`CliffordAnalysis/Spherical/Casimir.lean`), with `Γ = −∑_{i<j}eᵢeⱼL_{ij}`
(`CliffordAnalysis.polynomialAngular_eq_sum`). `C_B(L)` has the eigenvalue
`−k(k+n−1)−n(n−1)/8` on `𝓜ₖ` and on `x𝓜ₖ` alike
(`CliffordAnalysis.polynomialCasimirL_polynomialPositionPower`), and both operators are
self-adjoint on `L²(σ;Cl_{0,n})` with `𝓜ₖ⊕ω𝓜ₖ` an
eigenspace of `C_B(L)` and the spherical harmonics of degree `k` one of `C_B(H)`
[DSS92, II.1.11.3, Theorem 2] (`CliffordAnalysis.isSelfAdjoint_sphereCasimirLL2`,
`CliffordAnalysis.mem_graph_sphereCasimirLL2_of_mem_sphericalMonogenicPairL2`,
`CliffordAnalysis.mem_graph_sphereCasimirHL2_of_mem_cliffordSphericalHarmonicL2`). The identities
hold as unbounded operators on `L²(σ;Cl_{0,n})`, domains included:
`Δ_S = ((n−2)−Γ)Γ` and `C_B(L) = Δ_S+Γ−n(n−1)/8`
(`CliffordAnalysis.mem_graph_sphereCasimirHL2_iff`, `CliffordAnalysis.mem_graph_sphereCasimirLL2_iff`).
The generators are the derivatives of the actions: along
`s(t) = cos(t/2)+sin(t/2) eᵢeⱼ ∈ Spin(n)`, whose conjugation
`x ↦ s̄(t)xs(t)` is the rotation by `t` in the `(eᵢ,eⱼ)`-plane,
`(d/dt)P(s̄(t)xs(t))|_{t=0} = −(L_{ij}P)(x)` and
`(d/dt)s(t)P(s̄(t)xs(t))|_{t=0} = ((−L_{ij}+½eᵢeⱼ)P)(x)`
[DSS92, II.1.11.2, p. 210] (`CliffordAnalysis.hasDerivAt_spinSubst_spinRotor`,
`CliffordAnalysis.hasDerivAt_spinAction_spinRotor`, `CliffordAnalysis/Spherical/Spin/SpinGenerator.lean`).
The Casimir operators commute with the actions [DSS92, II.1.11.1, p. 209], on polynomials and,
with `Γ`, on `L²(σ;Cl_{0,n})` (`CliffordAnalysis.polynomialCasimirL_spinActionLinear`,
`CliffordAnalysis.polynomialCasimirH_cliffordLinearSubst_spinMatrix`,
`CliffordAnalysis.sphereSpinL2_mem_graph_sphereCasimirLL2`).

#### The Clifford–Hermite polynomials

For `Pₖ` homogeneous monogenic of degree `k`, [DSS92, III.1.2.3, (1.28)] defines the
Clifford–Hermite polynomials by `Hₛ(Pₖ) = (−D₊)ˢPₖ` with `D₊ = D−x`. Here
`Hₛ(f) = (X−D)ˢf` (`CliffordAnalysis.cliffordHermite`), so the recurrence `H_{s+1} = (X−D)Hₛ` is the
definition, and

```math
H_{2p}(P_k)=\sum_{i=0}^{p}\binom pi\prod_{l=i}^{p-1}(2l+2k+n)\;X^{2i}P_k,
\qquad H_{2p+1,k}=X\,H_{2p,k+1}
```

(`CliffordAnalysis.cliffordHermite_eq_hermiteSum`, `Polynomial/CliffordHermite.lean`): a real polynomial in `X` of degree and parity
`s` with leading coefficient `1`, times `Pₖ`. Its Dirac derivative is
`DH_{s+1}(Pₖ) = −C(s+1) Hₛ(Pₖ)` with `C(t) = t` for even and `t+2k+n−1` for odd `t` [DSS92,
III.1.2.3, Remarks (2)–(3)] (`CliffordAnalysis.polynomialDirac_cliffordHermite_succ`), hence the
differential equation `(D−X)DHₛ = C(s)Hₛ` (Theorem 4). The coefficients are the Pochhammer
symbols `2^{p−i}C(p,i)(n/2+k+i)_{p−i}` (`CliffordAnalysis.hermiteCoeff_eq_ascPochhammer`), those
of `2ᵖ(n/2+k)ₚ ₁F₁(−p;n/2+k;−x²/2)`.

They depend on `n` and `k` only through `n+2k`, which is the source's Corollary to Theorem 1
[DSS92, III.1.2.3, p. 305]: `Hₛ(Pₖ) = h(X)Pₖ` in `ℝⁿ`, where `h` is the real polynomial
with `Hₛ(1) = h(X)·1` in `ℝ^{n+2k}` (`CliffordAnalysis.hermiteRadial`,
`CliffordAnalysis.cliffordHermite_eq_aeval_hermiteRadial`,
`CliffordAnalysis.cliffordHermite_ofClifford_one`).

**The source has a sign error there.** [DSS92, III.1.2.4, Theorem 2] writes `(−2)ᵖ` in place of
`2ᵖ`, which contradicts its own definition and its statement that the leading coefficient is `1`
(p. 305): at `p = 1`, `k = 0` it gives `−x²−n`, while `(x−∂)² 1 = x²+n`
(`CliffordAnalysis.Examples.cliffordHermite_two_polynomialOne`, `Examples/CliffordHermite.lean`). The closed form here is derived
from the definition, not transcribed (see [Errors found in the sources](#errors-found-in-the-sources)).

The source's exponential form holds on smooth functions: with the Gaussian
`γ = e^{−|x|²/2}` (the source's `e^{x²/2}`, since `x² = −|x|²`), `D(γf) = γ(Df−xf)`
wherever `f` is differentiable (`CliffordAnalysis.smoothDirac_gaussian_smul`), and Rodrigues'
formula

```math
H_s(P)=e^{|x|^2/2}\,(-D)^s\bigl(e^{-|x|^2/2}P\bigr)
```

holds for every Clifford polynomial `P`, not only for the `Pₖ` the source states it for
(`CliffordAnalysis.cliffordPolynomialRealize_cliffordHermite_eq_rodrigues`, `Smooth/Rodrigues.lean`,
[DSS92, III.1.2.3, Theorem 1]).

**The generating function** [DSS92, III.2.5, pp. 327–332]. For `Pₖ ∈ 𝓜ₖ` and `n ≥ 1` the generalized
Gaussian `e^{−|x|²/2}Pₖ` has a unique monogenic extension to `ℝ^{n+1}`, and

```math
\mathrm{CK}\bigl(e^{-|x|^2/2}P_k\bigr)(x_0,x)=e^{-|x|^2/2}\sum_{s=0}^\infty\frac{x_0^s}{s!}\,H_s(P_k)(x)
```

for every `(x₀,x)` (`CliffordAnalysis.existsUnique_ckExtension_gaussian`, `CliffordAnalysis.hasSum_hermiteGenerating`,
`CliffordAnalysis/CKSmooth/HermiteGenerating.lean`). The extension is built as
`∑ᵢ CK(x^{2i}Pₖ)/(2ⁱi!)`, convergent by a majorant and monogenic by Weierstrass' theorem; its
`x₀`-Taylor coefficients `cₛ` satisfy `Dcₛ = −c_{s+1}` by monogenicity, which gives `cₛ = e^{−|x|²/2}Hₛ(Pₖ)`
without differentiating a series in `x` (`CliffordAnalysis.hermiteGeneratingSlice_eq`).
In Laguerre form,
`H_{2p}(Pₖ) = 2ᵖp! Lₚ^{(a−1)}(|x|²/2)Pₖ` and `H_{2p+1}(Pₖ) = 2ᵖp! x Lₚ^{(a)}(|x|²/2)Pₖ`, `a = k+n/2`, so
`CK(e^{−|x|²/2}Pₖ) = e^{−|x|²/2}∑_{ℓ}((2x₀²)^{ℓ}ℓ!/(2ℓ)!)(L_ℓ^{(a−1)}+(x₀x/(2ℓ+1))L_ℓ^{(a)})Pₖ`
(`CliffordAnalysis.cliffordPolynomialRealize_cliffordHermite_two_mul`,
`CliffordAnalysis.cliffordPolynomialRealize_cliffordHermite_two_mul_add_one`,
`CliffordAnalysis.hasSum_hermiteGenerating_laguerre`). The source prints `(−2)^ℓ` and `(−2x₀²)^ℓ`, as in
its III.1.2.4 ([Errors found in the sources](#errors-found-in-the-sources)).

With the Gaussian inner product `⟨f,g⟩ = ∫f̄ g e^{−|x|²/2} dx` of
[DSS92, III.1.2.1], Clifford-valued (`CliffordAnalysis.gaussianInner`), `D₊ = D−x` is adjoint to
`D` on polynomials, `⟨D₊P,Q⟩ = ⟨P,DQ⟩` [DSS92, III.1.2.2,
Proposition 1] (`CliffordAnalysis.hermiteInner_dirac_sub_position`). Hence the **orthogonality** of
[DSS92, III.1.2.3, Theorem 3]: for inner spherical monogenics `Mₖ`, `Mₗ`,

```math
\langle H_s(M_k),H_t(M_l)\rangle=0\qquad\text{unless } s=t \text{ and } k=l
```

(`CliffordAnalysis.hermiteInner_cliffordHermite_eq_zero`), with no sphere integral. The norms satisfy
`⟨H_{s+1}M,H_{s+1}M⟩ = C(s+1)⟨HₛM,HₛM⟩`
(`CliffordAnalysis.hermiteInner_cliffordHermite_self`), and `⟨1,1⟩ = (2π)^{n/2}`
shows the pairing is a genuine integral (`CliffordAnalysis.hermiteInner_one_one`; all in
`Smooth/HermiteOrthogonality.lean`). The polynomials are dense in `L²(ℝⁿ;e^{−|x|²/2}dx)`
(`CliffordAnalysis.topologicalClosure_range_gaussianPolynomialLp`,
`CliffordAnalysis/Smooth/GaussianDensity.lean`). So the Clifford–Hermite polynomials are complete
[DSS92, III.1.2.3, Theorem 5]: `L²(ℝⁿ;e^{−|x|²/2}dx;Cl_{0,n}) = ⨁̂_{s,k}Hₛ(𝓜ₖ)`
for `n ≥ 1` (`CliffordAnalysis.cliffordHermiteL2_isHilbertSum`,
`CliffordAnalysis/Spherical/HermiteCompleteness.lean`), the `Hₛ(M)` spanning the Clifford
polynomials (`CliffordAnalysis.span_cliffordHermiteSet`).
Along this Hilbert sum `D₊D`, `D₊ = D−x`, is a nonnegative self-adjoint operator with pure point
spectrum `{C(s)}`, extending `D₊D` on polynomials [DSS92, III.1.2.3, Remark to Theorem 6]
(`CliffordAnalysis.isSelfAdjoint_hermiteOperatorL2`,
`CliffordAnalysis.cliffordGaussianL2Realize_mem_graph_hermiteOperatorL2`).

The **closed-form norms** [DSS92, III.1.2.3, Theorem 6] (`Spherical/HermiteNorm.lean`), with
`⟨M,M⟩ = 2^{a−1}Γ(a)∫_{S^{n−1}}M̄M dσ` for `a = k+n/2`
(`CliffordAnalysis.hermiteInner_self_eq_smul_sphereInner`,
`CliffordAnalysis.hermiteInner_eq_smul_sphereInner`) and
`∏_{u≤s}C(u) = 2ˢ⌊s/2⌋! Γ(⌈s/2⌉+a)/Γ(a)`
(`CliffordAnalysis.gamma_mul_prod_positionPowerDiracConstant`): for `n ≥ 1` and `M ∈ M⁺(k)`

```math
\langle H_s(M),H_s(M)\rangle=2^{s+a-1}\,\lfloor s/2\rfloor!\;\Gamma\bigl(\lceil s/2\rceil+a\bigr)\int_{S^{n-1}}\bar M\,M\,d\sigma
```

(`CliffordAnalysis.hermiteInner_cliffordHermite_self_eq_smul_sphereInner`; the parities separately
as `CliffordAnalysis.hermiteInner_cliffordHermite_two_mul_self` and
`CliffordAnalysis.hermiteInner_cliffordHermite_two_mul_add_one_self`). The scalar parts are the
same constant times `∫_{S^{n−1}}[M̄M]₀ dσ`, positive for `M ≠ 0`
(`CliffordAnalysis.cliffordScalarCoord_hermiteInner_cliffordHermite_self_pos`). For `M = 1`,
`⟨Hₛ(1),Hₛ(1)⟩ = 2ˢ⌊s/2⌋! Γ(⌈s/2⌉+n/2)/Γ(n/2)·(2π)^{n/2}`
(`CliffordAnalysis.hermiteInner_cliffordHermite_one_self`), which is `√(2π)` and
`2√(2π)` for `n = 1`, `s = 1,2`, and `8π` for `n = 2`, `s = 2`, the values of the integrals
done by hand (`Examples/HermiteNorm.lean`). The source's evaluation of `γ_{0,m,k}` tacitly
takes `∫_{S^{m−1}}P̄ₖPₖ dσ` to be the area of the sphere; with that
normalization its constants are these ([Errors found in the sources](#errors-found-in-the-sources)).

#### The Clifford–Gegenbauer polynomials

[DSS92, III.1.1.3–1.1.4] defines, for real `α`,
`D_{α}f = (1+x²)^{−α}D((1+x²)^{α+1}f) = (−2(α+1)x+(1+x²)D)f` and
`Cᵅₛ(Pₖ) = D_{α}D_{α+1}⋯D_{α+s−1}Pₖ`. The library takes the second form
of `D_α` as the definition on Clifford polynomials, with `x² = −|x|²` the square of the
position operator (`CliffordAnalysis.cliffordGegenbauerStep`, `CliffordAnalysis.cliffordGegenbauer`,
`Cᵅ_{s+1} = D_{α}C^{α+1}ₛ`). For `M` homogeneous monogenic of degree `k` and
`N = n+2k` the closed form is

```math
C^\alpha_{2p}(M)=\sum_{i\le p}e_{\alpha,N}(p,i)\,x^{2i}M,\qquad
C^\alpha_{2p+1}(M)=\sum_{i\le p}o_{\alpha,N}(p,i)\,x^{2i+1}M,
```

`e_{α,N}(p,i) = 2^{2p}(α+p+1)ₚC(p,i)(N/2+i)_{p−i}(α+p+N/2)ᵢ` and
`o_{α,N}(p,i) = −2^{2p+1}(α+p+1)_{p+1}C(p,i)(N/2+1+i)_{p−i}(α+p+1+N/2)ᵢ`
(`CliffordAnalysis.cliffordGegenbauer_eq_gegenbauerSum`,
`CliffordAnalysis.gegenbauerEvenCoeff_eq_ascPochhammer`,
`CliffordAnalysis.gegenbauerOddCoeff_eq_ascPochhammer`, `Polynomial/CliffordGegenbauer.lean`): by [DLMF, (18.5.7)],
`Cᵅ_{2p} = 2^{2p}p!(α+p+1)ₚP^{(N/2−1,α)}ₚ(1+2x²)` and
`Cᵅ_{2p+1} = −2^{2p+1}p!(α+p+1)_{p+1} x P^{(N/2,α)}ₚ(1+2x²)`. The coefficients
depend on `n` and `k` only through `N`: `Cᵅₛ(M) = g(x)M` with `g` the polynomial of
`Cᵅₛ(1)` in `ℝ^{n+2k}`, the source's dimension shift (1.10), (1.14)
(`CliffordAnalysis.cliffordGegenbauer_eq_aeval_gegenbauerRadial`,
`CliffordAnalysis.cliffordGegenbauer_ofClifford_one`). The Dirac derivative is
`DCᵅ_{s+1}(M) = K_α(s+1)C^{α+1}ₛ(M)`, `K_α(t) = t(2α+t+N)` for even `t` and
`(2α+t+1)(t+N−1)` for odd `t` [DSS92, III.1.1.4, (1.18), (1.22)]
(`CliffordAnalysis.polynomialDirac_cliffordGegenbauer_succ`), which gives the differential equation
`D_{α}DCᵅₛ = K_α(s)Cᵅₛ` (Theorem 4). The source's `(−1)ᵖ` in Theorem 5 is
wrong, and so is a sign in its recurrence on p. 288
([Errors found in the sources](#errors-found-in-the-sources)). As `α → ∞` the
Clifford–Hermite polynomials are their limits [DSS92, III.1.2.4, Theorem 1]:
`(−1/√(2α))ˢ g_α(t/√(2α)) → h(t)` for the radial polynomials of
`Cᵅₛ(M) = g_α(x)M` and `Hₛ(M) = h(x)M`
(`CliffordAnalysis.tendsto_gegenbauerRadial_eval`, `Polynomial/GegenbauerHermiteLimit.lean`); the
printed statement omits the rescaling of the argument.

With `⟨f,g⟩_α = ∫_{B(1)}f̄g (1−|x|²)ᵅ dx`, `α > −1`, Clifford-valued
(`CliffordAnalysis.ballInner`, `CliffordAnalysis.gegenbauerInner`), the pairing of polynomials
homogeneous of degrees `k`, `l` is
`½B((n+k+l)/2,α+1)∫_{S^{n−1}}P̄Q dσ`
(`CliffordAnalysis.gegenbauerInner_eq_smul_sphereInner`). The adjointness
`⟨D_{α}P,Q⟩_α = ⟨P,DQ⟩_{α+1}` [DSS92, III.1.1.3, Proposition 1]
holds for all Clifford polynomials, with no divergence theorem
(`CliffordAnalysis.gegenbauerInner_cliffordGegenbauerStep`), and, by the source's argument, Stokes' theorem on the balls
`|x| < r` and `r → 1⁻`, for all `f`, `g` of class `C¹` near the closed unit ball of `ℝ^{n+1}`, with
`D_{α}f = −2(α+1)xf+(1−|x|²)∂f` (`CliffordAnalysis.ballInner_smoothGegenbauerStep`,
`CliffordAnalysis/Harmonic/BallGegenbauerAdjoint.lean`). Hence
`⟨Cᵅₛ(P),Q⟩_α = ⟨P,DˢQ⟩_{α+s}` and the **orthogonality**
[DSS92, III.1.1.4, Theorem 3]: for `Mₖ`, `Mₗ` homogeneous monogenic and `n ≥ 1`,

```math
\int_{B(1)}\overline{C^\alpha_s(M_k)}\,C^\alpha_t(M_l)\,(1-|x|^2)^\alpha\,dx=0\qquad\text{unless } s=t \text{ and } k=l
```

(`CliffordAnalysis.gegenbauerInner_cliffordGegenbauer_eq_zero`, `Ball/CliffordGegenbauerOrthogonality.lean`). The **norms** [DSS92, III.1.1.5,
Theorem 2] are
`⟨CᵅₛM,CᵅₛM⟩_α = ∏_{u<s}K_{α+u}(s−u)·(Γ(N/2)Γ(α+s+1)/(2Γ(N/2+α+s+1)))∫_{S^{n−1}}M̄M dσ`
(`CliffordAnalysis.gegenbauerInner_cliffordGegenbauer_self_eq_smul_sphereInner`), in closed form

```math
\langle C^\alpha_{2p}M,C^\alpha_{2p}M\rangle_\alpha=\frac{2^{4p}\,p!\,\Gamma(\alpha+2p+1)^2\,\Gamma(\tfrac N2+p)}{2\,\Gamma(\alpha+p+1)\,\Gamma(\alpha+p+\tfrac N2)\,(\alpha+2p+\tfrac N2)}\int_{S^{n-1}}\bar MM\,d\sigma
```

and its odd analogue (`CliffordAnalysis.gegenbauerInner_cliffordGegenbauer_two_mul_self_eq_gamma`,
`CliffordAnalysis.gegenbauerInner_cliffordGegenbauer_two_mul_add_one_self_eq_gamma`), with positive
scalar parts for `M ≠ 0`. As for the Clifford–Hermite norms, the source's (1.26) sets the sphere
integral to the area of the sphere, here against its own normalization to `1` on p. 290. Two
checks: `⟨1,1⟩₀` is mathlib's volume of the unit ball
(`CliffordAnalysis.integral_ballWeight_zero_eq_volume`), and on `ℝ¹` the polar value of
`⟨1,1⟩_α` is the one-variable `∫₋₁¹(1−t²)ᵅ dt` of the Gegenbauer
norms (`CliffordAnalysis.Examples.gegenbauerInner_one_one_check`).

**Completeness** [DSS92, III.1.1.5, Theorem 1, p. 299]. On the closed unit ball as a compact type,
with the measure `(1−|x|²)ᵅ dx`, finite for `n ≥ 1`, `α > −1`
(`CliffordAnalysis.ballMeasure`, `CliffordAnalysis.isFiniteMeasure_ballMeasure`), the Hilbert space
`L²_α = L²(B(1);(1−|x|²)ᵅ;Cl_{0,n})` takes Clifford-valued functions in the
Euclidean norm of their monomial coordinates, as on the sphere (`CliffordAnalysis.CliffordBallL2`); its
inner product on polynomials is `[⟨P,Q⟩_α]₀`
(`CliffordAnalysis.inner_ballRestrictL2`). Polynomials are dense in it
(`CliffordAnalysis.denseRange_ballRestrictL2`), and the `Cᵅₛ(Mₖ)` span all Clifford
polynomials for `α > −1` (`CliffordAnalysis.iSup_cliffordGegenbauerSubmodule_eq_top`). With the
orthogonality, for `n ≥ 1` and `α > −1`,

```math
L^2\bigl(B(1);(1-|x|^2)^\alpha;\mathit{Cl}_{0,n}\bigr)=\widehat{\bigoplus_{s,k}}\;C^\alpha_s(M_k),\qquad C^\alpha_s(M_k)=\{C^\alpha_s(M):M\in M_k\}
```

(`CliffordAnalysis.cliffordGegenbauerL2_isHilbertSum`, `Ball/CliffordGegenbauerCompleteness.lean`), with the expansion of every `f` into its
projections and Parseval's identity (`CliffordAnalysis.hasSum_starProjection_cliffordGegenbauerL2`,
`CliffordAnalysis.hasSum_norm_sq_starProjection_cliffordGegenbauerL2`).

At weight `0` the ball pairing of homogeneous polynomials of degree `d` is `(n+2d)⁻¹` times the sphere pairing, and for real
harmonics of degree `d ≥ 1`, `∫_{B}∇p·∇q = d∫_{S}p q`, through the Gaussian pairing and Euler's identity. So for
real spherical harmonics `sᵢ` orthonormal in `L²(S^{n−1})`, **the `√(n+2d) sᵢ` are orthonormal in `L²(B)` and the vector-valued
monogenics `Dsᵢ/√d` orthonormal for its real part** [Del07, Remark 7, pp. 1059–1060]
(`CliffordAnalysis.cliffordScalarCoord_gegenbauerInner_zero_sqrt_smul`,
`CliffordAnalysis.cliffordScalarCoord_gegenbauerInner_zero_inv_sqrt_smul_polynomialDirac`, `Ball/HarmonicOrthonormal.lean`); the source's
normalizing factors are not the right ones ([Errors found in the sources](#errors-found-in-the-sources)). They are **bases**: of the solid
harmonics of degree `k+1`, of the vector-valued monogenics of degree `k` through the isomorphism `D:𝓗_{k+1} ≅ 𝓜⁺ₖ`,
and, multiplied on the right by `ē₀`, of the paravector-valued monogenics `f₀+ē₀∑ⱼeⱼfⱼ`, each of dimension
`N(n;k+1)` [Del07, Remark 7, pp. 1059–1060] (`CliffordAnalysis.ballHarmonicBasis`, `CliffordAnalysis.scalarHarmonicEquivVectorMonogenic`,
`CliffordAnalysis.ballParavectorMonogenicBasis`, `Ball/HarmonicOrthonormalBasis.lean`). In `ℝ³`, with `x₀` the polar axis,
the standard spherical harmonics `Q_{N−m,m} Re(x₁+ix₂)ᵐ`, `Q_{N−m,m} Im(x₁+ix₂)ᵐ`, `Q_{L,m}` the associated
Legendre factor in `x₀` and `x₁²+x₂²`, are harmonic and pairwise orthogonal on `S²`, by the rotations about the axis, and there are
`2N+1` of them; so, normalized, **`D̄ₓY/√(n+1)` is an orthonormal basis of the paravector-valued monogenics of degree `n`**
[Del07, Remark 5, p. 1059], the source's `½Dₓ` read as `½D̄ₓ`, which maps harmonics to monogenics
(`CliffordAnalysis.sphereScalarInner_standardOrthonormalHarmonic`, `CliffordAnalysis.finrank_sphericalHarmonic_sphere_two_eq`,
`CliffordAnalysis.standardParavectorMonogenicBasis`, `Ball/StandardMonogenicBasis.lean`).

**Rodrigues' formula** [DSS92, III.1.1.4, Theorem 1 (1.9), p. 287]. On the open unit ball, for
every real `α` and every Clifford polynomial `P`,

```math
C^\alpha_s(P)(x)=(1-|x|^2)^{-\alpha}\,\partial^s\bigl((1-|x|^2)^{\alpha+s}P\bigr)(x)
```

(`CliffordAnalysis.cliffordPolynomialRealize_cliffordGegenbauer_eq_rodrigues`,
`CliffordAnalysis/Ball/CliffordGegenbauerRodrigues.lean`). The source's smooth `Dᵦ` (1.5) is
the algebraic one (1.6) used as the definition: on the ball,
`∂((1−|x|²)^{β+1}f) = (1−|x|²)ᵝ(−2(β+1)xf+(1−|x|²)∂f)`
(`CliffordAnalysis.smoothDirac_rodriguesBallWeight_smul`), and `1−|x|² = 1+x²`. It needs neither
`α > −1` nor `P` monogenic.

### Axial functions and distributions

<details>
<summary>Modules</summary>

- `CliffordAnalysis/Distribution/Basic.lean` — Clifford-valued distributions, `cliffordOfFun`
- `CliffordAnalysis/Distribution/Families.lean` — Clifford-valued distributions as families of real distributions [BDS82, 2.13]
- `CliffordAnalysis/Distribution/Dirac.lean` — distributional Dirac extends the smooth one
- `CliffordAnalysis/Distribution/FundamentalSolution.lean` — Cauchy kernel is the fundamental solution
- `CliffordAnalysis/Distribution/Signum.lean` — signumdistributions [Bra19, §§1, 3; Bra24b, §1]: φ(rω) is even in (r, ω) and ∂_rⁿφ(rω)|_{r=0} = Dⁿφ(0)(ω, …, ω) is a homogeneous polynomial of degree n in ω [Bra19, Lemma 1]; φ ↦ ωφ, ω = x/|x|, is one-to-one, so D(ℝ^m) ≃ Ω(ℝ^m; ℝ^m); the signumdistribution T^∨ = ωT, ⟨T^∨, ωφ⟩ = −⟨T, φ⟩, is unique, U^∧ by ⟨U^∧, φ⟩ = −⟨U, ωφ⟩, and T^{∨∧} = T, U^{∧∨} = U [Bra19, Proposition 1]; ⟨δ^∨, ωφ⟩ = −φ(0)
- `CliffordAnalysis/Distribution/SignumTestConverse.lean` — the converse of [Bra19, Lemma 1]: even φ(r, ω) with homogeneous polynomial ∂_rⁿφ(0, ω) on the sphere |ω| = 1 come from test functions on ℝ^m
- `ClassicalAnalysis/SignumFourier.lean` — the signumFourier transform [Bra24b, §§2–3, 6]: tempered signumdistributions as functionals on Ω_𝓢 = ω𝓢(V, ℂ), 𝓢 ≃ Ω_𝓢; F[T] = T ∘ F⁻¹ and G = ∨ ∘ F ∘ ∧, so G[ωT] = ξ F[T] [Bra24b, Definition 3] and G is one-to-one and onto; on the strip −d < λ < 0, F[T_λ] = π^{−λ−d/2} Γ((λ + d)/2)/Γ(−λ/2) T_{−λ−d} [Bra24b, §2] and G[ωT_λ] = π^{−λ−d/2} Γ((λ + d)/2)/Γ(−λ/2) ωT_{−λ−d}, T_λ = |x|^λ [Bra24b, Example 9], from Riesz's formula; ⟨G[ωT], ωφ⟩ = ⟨ωT, ωF⁻¹φ⟩ [Bra24b, Proposition 8]; the Fourier symbols F[E_x f] = −(E_y + d)F[f], F[L_{jk} f] = L_{jk}F[f], F[Δf] = −4π²|y|²F[f] on 𝓢(V, ℂ) [Bra24b, §2 (i)–(iii)]
- `ClassicalAnalysis/SeminormedDifferentiability.lean` — [Bra78s, §§1–3]: functions on a normed real space with values in a space with a separating system of seminorms; the operator seminorms `q_p` on `L(V, E)`, differentiability (Definition 2.1) with uniqueness of the derivative, a Hahn–Banach functional for a seminorm and the mean value theorem, uniform and nonuniform differentiability with Theorem 2.1 (a point of uniform differentiability is a point of continuity of `x ↦ D_{f,x}` for every `q_p`), the sets `G_{p,α}` open and dense when `V` is a Baire space, and the points of nonuniform differentiability a meagre set (Theorem 3.1); for a normed `E` with its norm, the derivative is mathlib's
- `ClassicalAnalysis/SeminormedConvergence.lean` — [Bra78s, §4]: continuity through convergence on neighbourhoods (Proposition 4.1), the remainder quotient `g_{x₀}` and differentiability as its continuity (Theorem 4.1), quasi-uniform convergence (Proposition 4.2), Theorem 4.2 with differentiability relative to `K`, and the witness against its printed form
- `ClassicalAnalysis/SeminormedDifferentiabilityIncomplete.lean` — the finitely supported sequences in `ℓ²`, separable and not complete, and `f(x) = ∑ xₖ² sin(1/xₖ)` on them, differentiable everywhere with no point of uniform differentiability: the witness against [Bra78s, Lemma 3.3] without completeness
- `ClassicalAnalysis/HilbertInvolutionAlgebra.lean` — the operator algebra of an involution `H` (`H² = 1`) on a real Hilbert space with a skew unitary `ν` (`ν² = −1`, `ν* = −ν`) and `H* = νHν` [BDeS08, §§5–8]: the projections `C^± = ½(1 ± H)`, the Kerzman–Stein operator `A = C⁺ − (C⁺)*`, the Szegő projections `P`, `P^⊥` and their formulas through `A`, `(1 + A)` invertible, and the second decomposition with `Q = νP^⊥ν⁻¹`
- `ClassicalAnalysis/SchurTest.lean` — the Schur test: an integral operator whose kernel has bounded row and column integrals is bounded on `L²` with norm at most the geometric mean of the bounds
- `ClassicalAnalysis/SmoothDomain/DefiningFunction.lean` — bounded domains with a smooth global defining function `ρ` (`Ω = {ρ < 0}` bounded, `∇ρ ≠ 0` on `∂Ω`), the outward unit normal, a collar, curvature bounds and normal offsets
- `ClassicalAnalysis/SmoothDomain/SurfaceMeasure.lean` — the surface measure of a smooth domain as the Riesz–Markov measure of the slab limits `lim (2ε)⁻¹ ∫_{|ρ| < ε} φ|∇ρ|`, the divergence theorem inside and outside, and `vol(∂Ω) = 0`
- `ClassicalAnalysis/SmoothDomain/SurfaceBounds.lean` — Ahlfors-regular upper and lower bounds for the surface measure of balls, spheres null for almost every radius, the integrals of `|ζ − x|^{−α}`, `α < m − 1`, and the Schur test for weakly singular kernels on `∂Ω`
- `ClassicalAnalysis/SmoothDomain/ParallelDomain.lean` — images of smooth domains under diffeomorphisms, and the parallel domains `Φ_s(Ω)`, `Φ_s = id − sN`, with the change of variables for the surface measure
- `ClassicalAnalysis/SmoothDomain/ParallelVolume.lean` — volume integrals over a collar band as integrals of traces on the parallel surfaces
- `ClassicalAnalysis/MetricTensor.lean` — a positive definite metric tensor `G̃` on `ℝ^{m+1}`: `|x|²_g = xᵀG̃x`, a factor `LᵀL = G̃`, the spatial block `G`, the mixed row `u` and the Schur complement `g₀₀ − uᵀG⁻¹u`, `det G̃ = det G · (g₀₀ − uᵀG⁻¹u)`, the metric built from `(g₀₀, u, G)` and its positivity [BDKD07b, §§2, 5]
- `ClassicalAnalysis/MetricPoisson.lean` — the metric Poisson kernels on the half space: their masses, the limit `P_g → δ/√det G̃` and the principal value over `G`-ellipsoids of the conjugate kernel [BDKD07b, §3]
- `ClassicalAnalysis/MetricRieszL2.lean` — the metric Riesz transforms on `L²(ℝᵐ)` as Fourier multipliers: bounded, skew-adjoint, commuting, `∑ g_{kl} R_k R_l = −(det G)⁻¹` [BDKD07b, §4]
- `ClassicalAnalysis/GridDifference.lean` — functions on the grid `ℤᵐ`: the forward and backward differences `Δⱼ^±`, Leibniz's rule `Δⱼ^±[fg] = Δⱼ^±[f]g + fΔⱼ^±[g] ± Δⱼ^±[f]Δⱼ^±[g]`, the star and cross Laplacians, summation by parts `∑ fΔⱼ^±[g] = −∑ Δⱼ^∓[f]g`, bounded sets of `ℤᵐ` finite, and the boundary points of a set [BDeSSV09, §§2–4]
- `ClassicalAnalysis/GridFourier.lean` — the discrete-time Fourier transform on `ℤᵐ`: translations, differences `𝓕[Δⱼ^±f] = ∓(1 − e^{±iξⱼ})𝓕[f]`, `𝓕[δ] = 1`, periodic, continuous and bounded; `∫_{[−π,π]ᵐ} e^{i⟨ξ,x⟩}dξ = (2π)ᵐδₓ₀` and the Fourier coefficients on the torus; the denominator `D_g(ξ)` of (4.7) with its lower bound and its zeros [BDeSSV09, §4]
- `ClassicalAnalysis/GridGraph.lean` — the graph Laplacian `Δ_G f(x) = ∑_{y ∼ x}(f(y) − f(x))` of a locally finite graph and the grid graph of `ℤᵐ`, each point with `2m` neighbours `x ± eⱼ`, whose graph Laplacian is the star Laplacian `Δ*` [BDeSSV09b, Definition 1, (2)]
- `ClassicalAnalysis/PolynomialDifference.lean` — polynomials on the grid: the shifts and differences `Δⱼ^±` of `MvPolynomial`s, compatible with evaluation on `ℤᵐ`, a polynomial determined by its values on `ℤᵐ`, and Lemma 5 of [BDeSSV09b]: `Δⱼ^± − ∂ⱼ` lowers the degree of a homogeneous polynomial by two
- `ClassicalAnalysis/DiracPositionInverse.lean` — an abstract grading of operators `D`, `X` with `XD + DX = −(2k + m)` on degree `k`: `DX − λ` is bijective on each degree for every admissible `λ`, by induction on the degree
- `ClassicalAnalysis/AlgebraValuedPolynomial.lean` — polynomials with values in an algebra `A` over a field of characteristic zero (`A ⊗ K[x]`): homogeneous components, degree bounds, evaluation on `ℤᵐ` (injective), `∂ₓ = ∑ⱼ eⱼ∂ⱼ` and `x = ∑ⱼ eⱼxⱼ` for any vectors with `eⱼeₖ + eₖeⱼ = −2δⱼₖ`, `x∂ₓ + ∂ₓx = −(2k + m)` on degree `k` and `∂ₓx` bijective on each degree
- `ClassicalAnalysis/MetricMatrix.lean` — `det(cI + dJ) = cᵐ + m d cᵐ⁻¹` for the all-ones matrix `J`, block determinants and ranks of `[[A, −A], [A, A]]`-type matrices, the rank of `cI + dJ`, and the complex structure `J` on `ℝ²ᵐ`: `J² = −1`, `JJᵀ = 1`, `det J = 1`, `J ∈ SO(2m)` [BDeSSV09b, §§2–3, 7]
- `ClassicalAnalysis/UmbrellaVectors.lean` — `m` unit vectors with pairwise inner product `−4g`, the curvature vectors `Bⱼ` [BDeSSV09, §2], exist iff `−1/4 ≤ g ≤ 1/(4(m − 1))`, explicitly, and not for `m = 3`, `g = 1/4`, inside the printed range `]−1/4, 1/4]`; their angle `cos α = −4g`, all equal at `g = −1/4`, summing to `0` at `g = 1/(4(m − 1))`, the dimension `1`, resp. `m − 1`, of their span, and the angle `2π/3` for `m = 3` [BDeSSV09b, §7]
- `CliffordAnalysis/Distribution/RadialDeltaRelations.lean` — the relations of [BSV17, §3] on δ as identities of real distributions: r²T, xⱼT, ∂ₖT, ΔT and E = ∑ₖ xₖ∂ₖ by transposition, ⟨∂ˢⱼδ, φ⟩ = (−1)ˢ∂ˢⱼφ(0) [BSV17, §2], r²δ = 0 and r²∂ⱼδ = 0, xⱼΔᵏ⁺¹δ = −2(k + 1)Δᵏ∂ⱼδ, r²Δᵏ⁺¹∂ⱼδ = 2(k + 1)(m + 2k + 2)Δᵏ∂ⱼδ and its iterate, the identities (ii)–(iv) before [BSV17, Proposition 3] in components, EΔʲδ = −(m + 2j)Δʲδ, r²Δʲ⁺¹δ = 2(j + 1)(m + 2j)Δʲδ and its iterate, xⱼ∂ₖδ = −δⱼₖδ; distributions A, B with B + A = −(m + 2j)B and ΔT = A + (m − 1)B on T = Δʲδ are A = (m + 2j + 1)/(2(j + 1)) Δʲ⁺¹δ, B = −Δʲ⁺¹δ/(2(j + 1)), which satisfy them and r²A = E(ET) − ET, r²B = ET: (∂_r²)δ = ½(m + 1)Δδ and (r⁻¹∂_r)δ = −½Δδ are the unique values the relations allow [BSV17, Proposition 1], and iterated, (r⁻¹∂_r)ᵏδ = (−1)ᵏΔᵏδ/(2ᵏk!), ∂_r^{2k}δ = (m + 1)(m + 3)⋯(m + 2k − 1)Δᵏδ/(2ᵏk!) and r^{2l}∂_r^{2k}δ [BSV17, Corollaries 1–2, Proposition 3 (i)]; ∂δ solves xS = −Eδ [BSV17, Proposition 2]
- `CliffordAnalysis/Distribution/RightDirac.lean` — distributional right Dirac operator
- `CliffordAnalysis/Axial/Basic.lean` — axial functions `a+x b` and CK operators
- `CliffordAnalysis/Axial/Domain.lean` — axial domains are the `O(n)`-invariant sets
- `CliffordAnalysis/Axial/FueterSceSlice.lean` — Fueter–Sce for holomorphic `α+iβ` off the axis
- `CliffordAnalysis/Axial/FueterSceHolomorphic.lean` — Fueter–Sce for intrinsic holomorphic `f`, axis included
- `CliffordAnalysis/Axial/FueterSce.lean` — smooth Fueter–Sce theorem via radial Laplacians
- `CliffordAnalysis/Axial/FueterSceLocal.lean` — Fueter–Sce and Sommen on axial domains
- `CliffordAnalysis/Axial/PolarAxialMonogenic.lean` — axial monogenic functions in polar form off the axis: (A + ωB)P_k(ω) is monogenic iff (A, B) solve the system (II)', and any monogenic function of this form has smooth A, B [DSS92, III.2.1; III.3.1]
- `CliffordAnalysis/Axial/PolarAxialSeries.lean` — power series in x₀: (II)' holds iff the recurrence (III)–(IV) of the coefficients, and smooth sums give monogenic functions [DSS92, III.2.1, (II)'–(IV)]
- `CliffordAnalysis/Axial/Realization.lean` — CK polynomial realization on axial monomials
- `CliffordAnalysis/Axial/RealizationIntertwining.lean` — realization intertwines CK operators; injective
- `CliffordAnalysis/Axial/CKPlaneWaveIntegral.lean` — the CK extension as an integral of monogenic plane waves
- `CliffordAnalysis/Axial/AppellPolynomial.lean` — the Appell polynomials Q_k, generalized CK extensions of x₀ᵏ
- `CliffordAnalysis/Axial/AppellPrinted.lean` — the printed Appell polynomials of [DDG23, (4.8)], ∑_j T_j^k x̄^{k−j} x^j, are not monogenic at k = 1; with the bars exchanged they give Q_1
- `CliffordAnalysis/Axial/AppellPochhammer.lean` — the Appell polynomials of [DDG23, (4.8)] in Pochhammer form: ∑_j T_j^k(n) = 1 (Chu–Vandermonde), ∑_j T_j^k x^{k−j} x̄^j = Q_k for every k, and the printed ∑_j T_j^k x̄^{k−j} x^j = Q_k(x₀, −x) is not monogenic for any k ≥ 1, n ≥ 1
- `CliffordAnalysis/Axial/AppellPlaneWave.lean` — Q_k as the mean of the plane waves (x₀ + ⟨x, ω⟩ω)ᵏ
- `CliffordAnalysis/Axial/Sommen.lean` — Sommen's generalization for smooth axial data
- `CliffordAnalysis/Axial/AxialExponential.lean` — the axially exponential functions, monogenic eigenfunctions of D
- `CliffordAnalysis/Axial/VectorPowerEigen.lean` — powers x^α of a vector from the axioms (P.1)–(P.2); E_k(−λx)P_k(x) an eigenfunction of ∂ₓ with eigenvalue λ [DSS92, III.2.3–III.2.4]
- `CliffordAnalysis/Axial/EigenExpansion.lean` — eigenfunctions of ∂ₓ degree by degree: E_k(−λx)P = ∑ a_{k,s}λˢxˢP, and every homogeneous eigen-sequence is ∑_{k≤j} a_{k,j−k}λ^{j−k}x^{j−k}P_k with unique P_k [DSS92, III.2.4]
- `CliffordAnalysis/Axial/SpecialOrthogonal.lean` — `SO(n)`-invariance suffices for `n ≠ 1`
- `CliffordAnalysis/IndependentProofs/FueterSceFromSmooth.lean` — polynomial Fueter–Sce from the smooth theorem

</details>

#### Axial functions and the smooth Fueter–Sce theorem

The polynomial Fueter–Sce and Sommen theorems are in
[The Fueter–Sce theorem](#the-fuetersce-theorem); this section proves them for smooth axial data.

**Axial functions.** The source's theorem is about
`α(x₀,r)+ω β(x₀,r)`, `r = |x|`, `ω = x/r`, which is undefined on the axis.
`CliffordAnalysis/Axial/Basic.lean` writes the same functions as
`F = a(x₀,|x|²)+x b(x₀,|x|²)` (`CliffordAnalysis.smoothAxial`), with real coefficients
`a,b` of `(x₀,s)`, on `ℝ×ℝⁿ` with the operators `∂₀`, `D` of each
slice, `∂₀±D` and `Δ_{n+1} = ∂₀²+Δ` (`CliffordAnalysis.smoothCKDirac`,
`CliffordAnalysis.smoothCKLaplacian`). `F` is `Cᵏ` on all of `ℝ^{n+1}`, the axis included,
when `a` and `b` are (`CliffordAnalysis.contDiff_ckCoordinates_smoothAxial`), and off the axis it is
the source's form with `α = a(x₀,r²)` even and `β = r b(x₀,r²)` odd in `r`
(`CliffordAnalysis.smoothAxial_apply_eq_omega`). With `s = |x|²` and `C¹`, respectively `C²`,
coefficients,

```math
(\partial_0+D)F=(\partial_0a-n\,b-2s\,\partial_sb)+x\,(\partial_0b+2\,\partial_sa),
```

```math
\Delta_{n+1}F=(\partial_0^2a+2n\,\partial_sa+4s\,\partial_s^2a)+x\,(\partial_0^2b+(2n+4)\,\partial_sb+4s\,\partial_s^2b)
```

(`CliffordAnalysis.smoothCKDirac_smoothAxial`, `CliffordAnalysis.smoothCKLaplacian_smoothAxial`, and
`CliffordAnalysis.smoothCKConjugateDirac_smoothAxial` for `∂₀−D`). If
`∂₀a = b+2s ∂ₛb` and `∂₀b = −2 ∂ₛa`, then `α+iβ` satisfies the
Cauchy–Riemann equations (`CliffordAnalysis.axial_cauchyRiemann`) and
`(∂₀+D)F = −(n−1) b` (`CliffordAnalysis.smoothCKDirac_smoothAxial_of_cauchyRiemann`).
`CliffordAnalysis/Axial/Realization.lean` realizes CK
polynomials as functions of `(x₀,x)` and checks both formulas against the index shifts on the
axial monomials, where `x₀ᵃx^{2k}` and `x₀ᵃx^{2k+1}` are the axial functions with coefficients
`x₀ᵃ(−s)ᵏ` (`CliffordAnalysis.smoothCKDirac_ckRealize_ckAxialMonomial`,
`CliffordAnalysis.smoothCKLaplacian_ckRealize_ckAxialMonomial`).

**The analytic theorem.** For odd `n = 2m+1` and `C^∞` coefficients with
`∂₀a = b+2s ∂ₛb` and `∂₀b = −2 ∂ₛa`,

```math
(\partial_0+D)\,\Delta_{n+1}^m F=0,\qquad \Delta_{n+1}^m F=4^m\,m!\,\bigl(\partial_s^ma+x\,\partial_s^mb\bigr)
```

on all of `ℝ^{n+1}`, the axis included
(`CliffordAnalysis.smoothCKDirac_smoothCKLaplacian_iterate_smoothAxial`,
`CliffordAnalysis.smoothCKLaplacian_iterate_smoothAxial_odd`, `CliffordAnalysis/Axial/FueterSce.lean`)
— [DDG23, (1.2), p. 2, and Theorem 3.2, p. 8] on `ℝ^{n+1}` for `f` given through `a` and
`b`; with `ℓ = (1/r) ∂ᵣ = 2 ∂ₛ` the closed form is
`2ᵐm! (ℓᵐα+ω r ℓᵐ(β/r))`. On
axial functions `Δ_{n+1}` acts through the radial Laplacians
`L_ν = ∂₀²+2ν ∂ₛ+4s ∂ₛ²`, as `Lₙ` on `a` and `L_{n+2}` on `b`
(`CliffordAnalysis.smoothCKLaplacian_smoothAxial_eq_axialRadialLaplacian`). Under the axial
Cauchy–Riemann system of weight `c`, `∂₀a = c b+2s ∂ₛb`, `∂₀b = −2 ∂ₛa`
(`CliffordAnalysis.AxialCauchyRiemann`),
`L_{ν}a = 2(ν−c) ∂ₛa` and `L_{ν}b = 2(ν−c−2) ∂ₛb`
(`CliffordAnalysis.axialRadialLaplacian_fst_of_axialCauchyRiemann`,
`CliffordAnalysis.axialRadialLaplacian_snd_of_axialCauchyRiemann`); `∂ₛ` raises the weight by
two (`CliffordAnalysis.AxialCauchyRiemann.radialShift`); and
`(∂₀+D)F = (c−n) b`, so weight `n` is monogenicity
(`CliffordAnalysis.smoothCKDirac_smoothAxial_of_axialCauchyRiemann`). Holomorphic is weight `1`.
Also `Lₙᵐ b = 0`, i.e.
`Δ_{n+1}ᵐ b(x₀,|x|²) = 0` for `m ≥ 1`
(`CliffordAnalysis.smoothCKLaplacian_iterate_smoothAxial_scalar`).

**Sommen's generalization for smooth axial functions.** For `Q` smooth monogenic with Euler
eigenvalue `λ`, `∂₀` and `D` act on `(a+x b) Q` as on axial functions in
dimension `n+2λ`:
`D((a+x b)Q) = ((−(n+2λ)b−2s ∂ₛb)+x 2∂ₛa)Q`
(`CliffordAnalysis.smoothCKSpatialDirac_smoothAxialMul`); so
`Δ_{n+1}((a+x b)Q) = (L_{n+2λ}a+x L_{n+2λ+2}b) Q`
(`CliffordAnalysis.smoothCKLaplacian_smoothAxialMul`) and weight `n+2λ` is monogenicity of
`(a+x b)Q` (`CliffordAnalysis.smoothCKDirac_smoothAxialMul_of_axialCauchyRiemann`). For odd
`n = 2m+1`, `Pₖ` homogeneous monogenic of degree `k` and holomorphic coefficients as above,

```math
(\partial_0+D)\,\Delta_{n+1}^{k+m}\bigl[(a+x\,b)P_k\bigr]=0,\qquad \Delta_{n+1}^{k+m}\bigl[(a+x\,b)P_k\bigr]=4^{k+m}(k+m)!\,\bigl(\partial_s^{k+m}a+x\,\partial_s^{k+m}b\bigr)P_k
```

on all of `ℝ^{n+1}`
(`CliffordAnalysis.smoothCKDirac_smoothCKLaplacian_iterate_smoothAxialMul_polynomial`,
`CliffordAnalysis.smoothCKLaplacian_iterate_smoothAxialMul_odd`,
`CliffordAnalysis/Axial/Sommen.lean`) — [Som00, Theorem 1, p. 900] for `f` given through
`a` and `b`, by the route of its §3, p. 901. At `k = 0` it is the theorem above.

**Axially exponential functions** [DSS92, III.2.4, pp. 326–327]. For `Pₖ` a homogeneous monogenic polynomial of
degree `k` and `ν = n+2k ≥ 1`, `e^{x₀}(α(|x|²)−2x α′(|x|²))Pₖ(x)` is monogenic on
`ℝ^{n+1}`, with `α(s) = ∑ᵢ(−s)ⁱ/(4ⁱi! (ν/2)ᵢ)` the entire solution of Bessel's equation
`α+2να′+4sα′′ = 0` with `α(0) = 1`, and is an eigenfunction of `D` with eigenvalue `−1`
(`CliffordAnalysis.smoothCKDirac_axialExponential`, `CliffordAnalysis.smoothCKSpatialDirac_axialExponential`,
`CliffordAnalysis.axialExpCoeff_ode`, `CliffordAnalysis/Axial/AxialExponential.lean`), and scaled, `Eₖ(−λx)Pₖ(x)` is an eigenfunction with eigenvalue `λ` for every real `λ ≠ 0`, beside the powers
`xᵅ = ρᵅ(cos(πα/2)+ω sin(πα/2))`, the continuous solutions of `p_{α}pᵦ = p_{α+β}`, `p₁ = x` [DSS92, III.2.3–III.2.4,
pp. 317–327] (`CliffordAnalysis.smoothDirac_axialEigenfunction`, `CliffordAnalysis.exists_eq_vectorPowerBranch_of_continuous`, `CliffordAnalysis/Axial/VectorPowerEigen.lean`); power series with coefficients
summable against every `Rⁱ` are smooth and differentiated termwise
(`CliffordAnalysis.contDiff_entirePowerSeries`, `CliffordAnalysis.hasDerivAt_entirePowerSeries`).

**On axially symmetric open sets.** For an open set `U` of the `(x₀,s)`-plane and
`Ω = {(x₀,x):(x₀,|x|²) ∈ U}` (`CliffordAnalysis.axialDomain`), both theorems hold on
`Ω` for `a`, `b` smooth on `U` with the Cauchy–Riemann equations on `U` only
(`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial`,
`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial`,
with the closed forms on `Ω`, `CliffordAnalysis/Axial/FueterSceLocal.lean`) — [DDG23,
Theorem 3.2, p. 8] on its axially symmetric domains, which are of this form. Monogenic on
`Ω` is `CliffordAnalysis.SmoothCKMonogenicOnNhd`, `Smooth/Local.lean`'s pointwise notion
for `∂₀+D`: smooth at, and annihilated at, every point of `Ω`.

**On rotation-invariant open sets.** For `n ≥ 1` a set `Ω ⊆ ℝ×ℝⁿ`
is invariant under `(x₀,x) ↦ (x₀,Ax)` for all `A ∈ O(n)` if and only if membership of
`(x₀,x)` depends only on `x₀` and `|x|`
(`CliffordAnalysis.orthogonalInvariant_iff_axiallySymmetric`,
`CliffordAnalysis/Axial/Domain.lean`), and then
`Ω = {(x₀,x):(x₀,|x|²) ∈ U}` for the profile `U = {(u,s):(u,√s e₁) ∈ Ω}`,
open when `Ω` is (`CliffordAnalysis.axialDomain_axialProfile`,
`CliffordAnalysis.isOpen_axialProfile`). So the open sets above are exactly the open
`O(n)`-invariant ones (`CliffordAnalysis.exists_isOpen_axialDomain_eq_iff`, every `n`; at
`n = 0` every set is of this form), and both theorems hold on every open `O(n)`-invariant
`Ω` for `a`, `b` given on its profile
(`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial_of_invariant`,
`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial_of_invariant`).
For `n ≠ 1` the rotations suffice
(`CliffordAnalysis.specialOrthogonalInvariant_iff_axiallySymmetric`,
`CliffordAnalysis.exists_isOpen_axialDomain_eq_iff_specialOrthogonal`,
`CliffordAnalysis/Axial/SpecialOrthogonal.lean`). For `n = 1`, `SO(1) = {1}` and the open
half-space `{(x₀,x):x > 0}` is `SO(1)`-invariant but not axially symmetric
(`CliffordAnalysis.exists_specialOrthogonalInvariant_not_axiallySymmetric`). From a holomorphic
`α+iβ`: off the axis the slice function `α(x₀,|x|)+(x/|x|)β(x₀,|x|)` is axial with
`a(t,s) = α(t,√s)`, `b(t,s) = β(t,√s)/√s`, and the Cauchy–Riemann equations for `α`,
`β` become the axial ones, so for `n = 2m+1`, `Δᵐ` of it is monogenic on every open
`O(n)`-invariant set missing the axis [DDG23, Theorems 3.2–3.3, pp. 8–9]
(`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_slice`,
`CliffordAnalysis.axialCauchyRiemann_sliceA_sliceB`, `CliffordAnalysis/Axial/FueterSceSlice.lean`). For `f`
holomorphic on an open `D ⊆ ℂ` with `f(z̄) = conj(f(z))` the axis is included: with
`w² = −s`, `a(t,s) = Re ½(f(t+w)+f(t−w))` and `b(t,s) = Re((f(t+w)−f(t−w))/(2w))`
are integrals over a circle `|z| = R` of kernels `z/(z²+s)`, `1/(z²+s)` smooth in `(t,s)`, hence smooth
across `s = 0`, and satisfy the axial Cauchy–Riemann equations there by continuity; so for `n = 2m+1`,
`Δᵐ` of the slice function of `f` (`Re f(x₀)` on the axis) is monogenic on
`{x₀+x:x₀±i|x| ∈ D}` [DDG23, Theorems 3.2–3.3, pp. 8–9]
(`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic`,
`CliffordAnalysis.contDiffOn_holA_holB`, `CliffordAnalysis.holA_holB_cauchyRiemann`,
`CliffordAnalysis/Axial/FueterSceHolomorphic.lean`). The same data give **Sommen's generalization**, `Δ^{k+m}[F Pₖ]` monogenic there for `Pₖ` homogeneous monogenic of degree `k` [Som00, Theorem 1, p. 900] (`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphicMul_polynomial`). It is **a multiple of the generalized CK extension of `f^{(2m)}`**:
`Δᵐ[f(x₀+x)] = γₘ GCK[f^{(2m)}]` near the axis, `γₘ = (−4)ᵐ(m!)²/(2m)! = (−1)ᵐ(2m)!!/(2m−1)!!`
`= (−1)^{(1−n)/2}2^{n−1}Γ((n+1)/2)²/(n−1)!`
[DDG23, Theorem 4.2, pp. 9–10; Remark 4.8, p. 13] (`CliffordAnalysis.eqOn_smoothCKLaplacian_iterate_holomorphic_generalizedCKAnalytic`,
`CliffordAnalysis.fueterSceConst_eq`, `CliffordAnalysis.fueterSceConst_eq_Gamma`, `CliffordAnalysis/GeneralizedPower/FueterSceGeneralizedCK.lean`): the axial Cauchy–Riemann system gives
`∂ₜ²∂ₛʲa = −(4j+2)∂ₛ^{j+1}a−4s ∂ₛ^{j+2}a`, so on the axis
`∂ₛʲa = (−1)ʲ Re f^{(2j)}/∏_{i<j}(4i+2)`, and `Δᵐ(a+xb) = 4ᵐm!(∂ₛᵐa+x ∂ₛᵐb)` is axial
monogenic, the generalized CK extension of its values on the axis. In the radius `r = |x|`, with `α = a(x₀,r²)` and
`β = r b(x₀,r²)`, that is the source's Lemma 4.1, `Δᵐ[α+ωβ] = (n−1)!! ((1/r)∂ᵣ)ᵐα+ω (n−1)!! (∂ᵣ(1/r))ᵐβ`
(`CliffordAnalysis.smoothCKLaplacian_iterate_slice`, `CliffordAnalysis/CKSmooth/FueterSceSlice.lean`). With the plane wave decomposition this is
[DDG23, Theorem 5.3, p. 16] for odd `n`, `σ Δᵐ[f(x₀+x)] = γₘ∫f^{(2m)}(x₀+⟨x,ω⟩ω) dσ(ω)`
(`CliffordAnalysis.integral_planeWave_eq_smoothCKLaplacian_iterate_holomorphic`).

**The monogenic monomials of negative order as generalized CK extensions** [DDG23, Definition 4.3, p. 10, and
Proposition 4.6 (4.3), pp. 11–12]: the Cauchy kernel `x̄/|x|^{n+1} = a+x b`, `a = x₀ρ^{−(n+1)/2}`,
`b = −ρ^{−(n+1)/2}`, `ρ = x₀²+|x|²`, solves the axial Cauchy–Riemann system, so it is monogenic off the origin
(`CliffordAnalysis.smoothCKMonogenicOnNhd_ckCauchyKernel`); near every axis point `t₀ ≠ 0` it is the generalized CK
extension of `sgn(x₀)|x₀|^{−n}`, and by the Appell property so are its derivatives,
`∂₀ʲ(x̄/|x|^{n+1}) = GCK[(sgn(x₀)|x₀|^{−n})^{(j)}]`, `n ≥ 1`
(`CliffordAnalysis.eqOn_iterate_smoothCKTimeDerivative_ckCauchyKernel`, `CliffordAnalysis/GeneralizedPower/GeneralizedCKCauchyKernel.lean`).
With the plane wave decomposition of the generalized CK extension, for `f` holomorphic on a disc about a real `t₀`
with real derivatives there, `∫ψ_ω(f(x₀−i⟨x,ω⟩)) dσ(ω) = σ GCK[f|_ℝ]`,
`ψ_ω(i) = −ω` (`CliffordAnalysis.integral_planeWave_holomorphic_eq_generalizedCKAnalytic`), this gives the plane wave
decomposition of the Cauchy kernel [DDG23, Remark 5.5, p. 16]:
`x̄/|x|^{n+1} = sgn(x₀)^{n+1}σ⁻¹∫(x₀+⟨x,ω⟩ω)^{−n} dσ(ω)` near every axis point
`t₀ ≠ 0` (`CliffordAnalysis.integral_planeWave_ckCauchyKernel`, `CliffordAnalysis/GeneralizedPower/GeneralizedCKCauchyPlaneWave.lean`), by the identity theorem on the
whole half spaces `x₀ ≠ 0`, Sommen's decomposition [Som88, Corollary 1] (`CliffordAnalysis.integral_planeWave_ckCauchyKernel_of_ne_zero`,
`CliffordAnalysis.integral_planeWave_iterate_ckCauchyKernel_of_ne_zero` for the derivatives, `CliffordAnalysis/GeneralizedPower/PlaneWaveGlobal.lean`), with Sommen's constant
`(m−1)!/(2(2π)ᵐ) = 1/(σ(S^{m−1}) ω_{m+1})` (`CliffordAnalysis.factorial_div_two_pi_pow_eq_inv_sphereMeasure`), and for its
derivatives, the monogenic monomials of negative order,
`∏_{i<j}(−n−i)∫(x₀+⟨x,ω⟩ω)^{−n−j} dσ(ω) = sgn(x₀)^{n+1}σ ∂₀ʲ(x̄/|x|^{n+1})`
(`CliffordAnalysis.integral_planeWave_iterate_ckCauchyKernel`, `CliffordAnalysis/GeneralizedPower/GeneralizedCKMonomialPlaneWave.lean`); and Theorem 5.3 in the
source's form, `γₘ∫f^{(2m)}(x₀+⟨x,ω⟩ω) dσ(ω) = σ Δᵐ[f(x₀+x)]` near the axis, `n = 2m+1`
(`CliffordAnalysis.smul_integral_planeWave_iteratedDeriv_eq_smoothCKLaplacian_iterate`), by the identity theorem on every connected domain meeting
the axis whose plane-wave points stay in `D`, the whole ball `(x₀−c)²+|x|² < R²` for the disc `|z−c| < R`
(`CliffordAnalysis.smul_integral_planeWave_iteratedDeriv_eqOn_smoothCKLaplacian_iterate`,
`CliffordAnalysis.smul_integral_planeWave_iteratedDeriv_eq_smoothCKLaplacian_iterate_of_ball`, `CliffordAnalysis/GeneralizedPower/PlaneWaveGlobal.lean`).
Likewise `σ⁻¹∫ψ_ω(f(x₀−i⟨x,ω⟩)) dσ(ω)` is monogenic on the whole ball `(x₀−c)²+|x|² < R²` for `f` holomorphic on
`|z−c| < R`, `c` real, so it continues `GCK[Re f|_ℝ]` from `|x₀−c|+|x| < R` [DDG23, Theorem 5.2]
(`CliffordAnalysis.smoothCKMonogenicOnNhd_integral_planeWave_of_ball`).
Together with the Fueter–Sce map as a generalized CK extension this gives [DDG23, Theorem 4.4, p. 11] on negative powers
for odd `n = 2m+1`: near every axis point `t₀ ≠ 0`,
`Δᵐ[(x₀+x)^{−(j+1)}] = (−4)ᵐ(m!)² (−1)ʲ/j! ∂₀ʲ(x̄/|x|^{n+1})`, where `(x₀+x)^{−(j+1)}` is the slice
function of `z^{−(j+1)}`, inverse to `(x₀+x)^{j+1}` off the origin (`CliffordAnalysis.eqOn_smoothCKLaplacian_iterate_zpow_neg`,
`CliffordAnalysis.smoothAxial_holA_holB_zpow_neg_mul_pow`, `CliffordAnalysis/GeneralizedPower/FueterSceNegativePower.lean`).

**The Kelvin inversion of `∂₀+D`** [DDG23, (3.2), p. 8, and Lemma 4.5 i), p. 11]: for
`I f(x) = x̄/|x|^{n+1} f(x̄/|x|²)`, off the origin
`(∂₀+D)(I f)(x) = −|x|^{−n−3} x ((∂₀+D)f)(x̄/|x|²)`, so `I` carries monogenic functions to monogenic
functions, `I1` is the Cauchy kernel, and `I` and `x ↦ x̄/|x|²` are involutions (`CliffordAnalysis.smoothCKDirac_ckInversion_apply`,
`CliffordAnalysis.SmoothCKMonogenicOnNhd.ckInversion`, `CliffordAnalysis.ckInversion_ckInversion`, `CliffordAnalysis/FunctionTheory/CKInversion.lean`); it
sends functions homogeneous of degree `s` to functions homogeneous of degree `−n−s` (`CliffordAnalysis.ckInversion_smul`). For `Pₖ` homogeneous
monogenic in `x`, `I[Pₖ] = (−1)ᵏEₖ` with the generalized Cauchy kernel `Eₖ(x) = x̄Pₖ(x)/|x|^{n+1+2k}` [DSS92, III.3.1], monogenic
off the origin and homogeneous of degree `−(n+k)` (`CliffordAnalysis.ckInversion_cliffordPolynomialRealize_snd`,
`CliffordAnalysis.smoothCKMonogenicOnNhd_generalizedCauchyKernel`, `CliffordAnalysis.generalizedCauchyKernel_smul`, `CliffordAnalysis/GeneralizedTaylor/CauchyKernel.lean`); integrated along the axis
against a continuous density `f` on `[0,R]`, `∫₀^{R}f(t)Eₖ(x₀±t,x) dt` is monogenic off the segment `{(∓t,0) | 0 ≤ t ≤ R}`, the Cauchy type
integral of [DSS92, III.3.1] (`CliffordAnalysis.smoothCKMonogenicOnNhd_cauchyTypeIntegral`, from `CliffordAnalysis.smoothCKMonogenicOnNhd_integral_shift`,
`CliffordAnalysis/GeneralizedPower/CauchyTypeIntegral.lean`); for `f` with a continuous derivative,
`±∂₀∫₀^{R}f(t)Eₖ(x₀±t,x) dt = f(R)Eₖ(x₀±R,x)−f(0)Eₖ(x)−∫₀^{R}f′(t)Eₖ(x₀±t,x) dt` and `D = −∂₀` on it, the source's (3.2) with
the boundary terms, and `f = 1` gives its generalized logarithm (`CliffordAnalysis.smul_smoothCKTimeDerivative_cauchyTypeIntegral`,
`CliffordAnalysis.smul_smoothCKSpatialDirac_cauchyTypeIntegral`, `CliffordAnalysis.smul_smoothCKTimeDerivative_cauchyTypeIntegral_one`). Against `tᵅ` on the whole
half line, `−1 < α < n+2k−1`, the integral `∫₀^{∞}tᵅEₖ(x₀+t,x) dt` is monogenic off `{(x₀,0) | x₀ ≤ 0}`, by Weierstrass' theorem
on its truncations, and for `n ≥ 2` equals `σ(α+1) CK(|x|^{α+1−n−2k}Pₖ)−σ(α) CK(x|x|^{α−n−2k}Pₖ)` on
`{|x₀| < |x|}`, `σ(β) = Γ((β+1)/2)Γ(a−(β+1)/2)/(2Γ(a))`, `a = (n+1)/2+k`: the integral representation of the
generalized powers [DSS92, III.3.2, (3.4)–(3.7), pp. 334–335] (`CliffordAnalysis.smoothCKMonogenicOnNhd_generalizedPowerIntegral`,
`CliffordAnalysis.eqOn_generalizedPowerIntegral`, `CliffordAnalysis/GeneralizedPower/Integral.lean`), and for `0 < α < n+2k−1` it satisfies the recursion
`∂₀Λ_α = −αΛ_{α−1}` on `{|x₀| < |x|}` [DSS92, III.3.2, p. 334], by the derivatives of the generalized powers and
`σ(α+1)(n+2k−1−α) = α σ(α−1)` (`CliffordAnalysis.eqOn_smoothCKTimeDerivative_generalizedPowerIntegral`). Along the other half line,
`Λ⁻_α(x) = ∫₀^{∞}tᵅEₖ(x₀−t,x) dt = (−1)^{k+1}Λ_α(−x)` equals
`−σ(α+1) CK(|x|^{α+1−n−2k}Pₖ)−σ(α) CK(x|x|^{α−n−2k}Pₖ)` on `{|x₀| < |x|}`, by the parity of the
generalized powers, and the inversion exchanges the two integrals, `Λ⁻_{n−2+2k−α} = JΛ_α`, by (2.11) and
`σ(n−1+2k−β) = σ(β)` [DSS92, III.3.2, pp. 335–336] (`CliffordAnalysis.eqOn_generalizedPowerIntegralNeg`,
`CliffordAnalysis.eqOn_generalizedPowerIntegralNeg_ckReflectedInversion`, `CliffordAnalysis/GeneralizedPower/IntegralInversion.lean`). The recursion (3.5) continues `Λ_α` to
every real `α < n+2k−1`, monogenic off the half line, with (3.7) off the integers `≤ −1`, and its residues are the generalized powers,
`(α+2l+1)Λ_α → −ρₗ CK(x|x|^{−n−2k−2l−1}Pₖ)`, `(α+2l+2)Λ_α → ρₗ CK(|x|^{−n−2k−2l−1}Pₖ)`, `ρₗ = (−1)ˡΓ(a+l)/(l! Γ(a))`
[DSS92, III.3.2, pp. 334–335], the source's `σₗ` corrected (`CliffordAnalysis.tendsto_mul_generalizedPowerIntegralCont_odd`, `CliffordAnalysis/GeneralizedPower/IntegralContinuation.lean`). The difference and the sum of the two
integrals isolate the generalized powers, `CK(|x|^{β+1−n−2k}Pₖ) = (Λᵦ−Λ⁻ᵦ)/(2σ(β+1))` and
`CK(x|x|^{β−n−2k}Pₖ) = −(Λᵦ+Λ⁻ᵦ)/(2σ(β))`, so `CK(|x|ᵞPₖ)`, `−n−2k < γ < 0`, and `CK(x|x|ᵞPₖ)`,
`−n−2k−1 < γ < −1`, continue monogenically from the cone to `{x ≠ 0}`, and by `∂₀² CK(|x|ᵅPₖ) = −α(n+2k+α−2) CK(|x|^{α−2}Pₖ)`
so do the inner powers for every `γ < 0` and the outer ones for every `γ < −1` off two lattices; the inversion `J` carries these to
every real exponent off `{−n−2k−2i}∪{2i+1}` (inner) and `{−n−2k−2−2i}∪{2i−1}` (outer) (`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower_of_ne`,
`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower_of_ne`, unique by `CliffordAnalysis.eqOn_compl_axis_of_eqOn_generalizedPowerDomain`, `CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower_of_neg`,
`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower_of_lt`, `CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower`,
`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower`, `CliffordAnalysis/GeneralizedPower/Continuation.lean`). The proof is direct, as for
`D` alone: the product rule, `(∂₀+D)E = 0`, the Jacobian of the inversion and the Clifford identities
`x̄−2x₀ = −x`, `eⱼx̄−2xⱼ = x eⱼ`. The inversion keeps the axial form and axial monogenicity [DDG23, Lemma 4.5 i)], in every degree `k` up to the factor
`(−1)ᵏ|x|^{−2k}` (`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothAxial_kelvin`, `CliffordAnalysis.ckInversion_smoothAxialMul`), so near every axis point `t₀ ≠ 0`
it carries generalized CK extensions to generalized CK extensions [DDG23, Lemma 4.5 ii), p. 11],
`I GCK[f₀] = GCK[sgn(x₀)^{n+1}x₀^{−n}f₀(1/x₀)]` (`CliffordAnalysis.eqOn_ckInversion_generalizedCKAnalytic`), and the
monogenic monomials of positive order are those of [DDG23, Proposition 4.6 (4.4), p. 12]:
`I[∂₀ʲ(x̄/|x|^{n+1})] = ∏_{i<j}(−n−i) GCK[x₀ʲ]`
(`CliffordAnalysis.eqOn_ckInversion_iterate_ckCauchyKernel`, `CliffordAnalysis/GeneralizedPower/GeneralizedCKKelvin.lean`).
On nonnegative powers, for odd `n = 2m+1`, the slice function of `z^ℓ` is `(x₀+x)^ℓ`, `GCK[x₀ᵏ]` is the
CK–Appell polynomial `Qₖ`, and near every axis point `Δᵐ[(x₀+x)^ℓ] = γₘ∏_{i<2m}(ℓ−i) Q_{ℓ−2m}`, which
vanishes for `ℓ ≤ n−2` [DDG23, Theorem 4.4, p. 11] (`CliffordAnalysis.eqOn_smoothCKLaplacian_iterate_pow`,
`CliffordAnalysis.eqOn_smoothCKLaplacian_iterate_pow_zero`, `CliffordAnalysis.generalizedCKAnalytic_pow_smul_one`,
`CliffordAnalysis/GeneralizedPower/FueterScePositivePower.lean`); with the negative powers this is the theorem for odd `n` and every `ℓ ∈ ℤ`.
By the identity theorem these identities hold on all of `ℝ^{n+1}`, for `ℓ ≥ 0`, and on the connected `ℝ^{n+1}∖{0}`,
for `ℓ < 0` and for `I[∂₀ʲ(x̄/|x|^{n+1})] = ∏_{i<j}(−n−i) Qⱼ`, a polynomial, and so by `I² = id` the Kelvin inversions of the `Qⱼ` are the `∂₀ʲ(x̄/|x|^{n+1})` up to constants (`CliffordAnalysis.smoothCKLaplacian_iterate_pow_eq`, `CliffordAnalysis.eqOn_ckInversion_ckAppellPolynomial`,
`CliffordAnalysis.eqOn_smoothCKLaplacian_iterate_zpow_neg_global`, `CliffordAnalysis.eqOn_ckInversion_iterate_ckCauchyKernel_global`,
`CliffordAnalysis/GeneralizedPower/FueterSceGlobal.lean`), `∂₀` preserving monogenicity on open sets. So for odd `n` the source's
definition (3.3) of the Fueter–Sce–Qian map on high powers through the Kelvin inversion agrees with `Δᵐ` [DDG23, p. 8]:
`Δᵐ[(x₀+x)^ℓ] = I[Δᵐ[(x₀+x)^{−ℓ+n−2}]]` off the origin for `ℓ ≥ n−1`, both sides being
`(−4)ᵐ(m!)²C(ℓ,2m)Q_{ℓ−2m}` (`CliffordAnalysis.eqOn_smoothCKLaplacian_iterate_pow_ckInversion`); in the source's form, Corollary 4.9,
`Δᵐ[(x₀+x)^{2m+k}] = γₘ((2m+k)!/k!)Qₖ` (`CliffordAnalysis.smoothCKLaplacian_iterate_pow_add_eq`), which the polynomial model's
constant `c(m,k)P(k)/k!` so equals (`CliffordAnalysis.fueterSceConstant_mul_appellDenominator`).

**Axial monogenic functions are determined by their values on the axis** [DDG23, Theorem 2.10, p. 7, used in the
proof of Theorem 4.2, p. 10]: for every `n ≥ 1`, if `F = a(x₀,|x|²)+x b(x₀,|x|²)`, `a`, `b` smooth on an open `U`,
is monogenic on the connected set `{(x₀,x):(x₀,|x|²) ∈ U}` meeting the axis and `F(x₀,0) = 0` there, then `F = 0`
(`CliffordAnalysis.eqOn_zero_of_smoothAxial_axis`, `CliffordAnalysis/CKSmooth/AxialUniquenessDegree.lean`). Monogenicity gives
the axial Cauchy–Riemann equations on `s ≥ 0` (`CliffordAnalysis.axialCauchyRiemann_of_smoothCKMonogenicOnNhd`); in
`r = √s` they force every `∂ᵣᵏ` of `a(t,r²)` and `b(t,r²)` to vanish on the axis, and the analyticity
of monogenic functions along `r ↦ (t,re₁)` and the identity theorem do the rest. The same holds with the source's
Clifford-valued coefficients, `F = ∑_S(a_S(x₀,|x|²)+x b_S(x₀,|x|²))e_S` (`CliffordAnalysis.eqOn_zero_of_sum_smoothAxial_axis`,
`CliffordAnalysis/CKSmooth/AxialUniquenessClifford.lean`): `(∂₀+D)F = α+xβ` vanishes at `x` and at `−x`, so
`α = 0 = β` and every pair satisfies the axial Cauchy–Riemann system on its own. And it holds in every degree
[DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268]: for `Q` homogeneous monogenic of degree `k`, not zero, an axial monogenic
function `F = (a(x₀,|x|²)+x b(x₀,|x|²))Q(x)` with `a(x₀,0) = 0` vanishes (`CliffordAnalysis.eqOn_zero_of_smoothAxialMul_axis`,
`CliffordAnalysis.eqOn_smoothAxialMul_of_axis`, `CliffordAnalysis/CKSmooth/AxialUniquenessDegree.lean`): the system has weight
`n+2k`, `(α−xβ)(α+xβ) = α²+|x|²β²` separates it from `Q(x) ≠ 0`, and along `±re` with
`Q(e) ≠ 0` the analytic `F(t,±re) = rᵏ(a±r b e)Q(±e)` is flat at `r = 0`. The leading coefficient is the generalized Taylor
coefficient, `ρ^{−k}F(t,ρξ) → a(t,0)Q(ξ)`, which so determines `F` (`CliffordAnalysis.tendsto_smoothAxialMul_div_pow`,
`CliffordAnalysis.eqOn_smoothAxialMul_of_tendsto`); the axially exponential function of [DSS92, III.2.4] is the only one with
leading coefficient `e^{x₀}` (`CliffordAnalysis.eqOn_axialExponential_of_axis`).

**The generalized CK extension** [DDG23, Theorem 2.10, p. 7], existence: for `n ≥ 1` and Clifford coefficients
`cₖ` with `∑ₖ|cₖ|rᵏ < ∞` for every `r < R`, the series `∑ₖQₖ(x₀−t₀,x) cₖ` of Appell polynomials
converges and is monogenic on `|x₀−t₀|+|x| < R`, on all of `ℝ^{n+1}` for an entire series, and is
`∑ₖ(x₀−t₀)ᵏcₖ` on the axis; so every function with a power series on `|x₀−t₀| < R` has a monogenic
extension to the axially symmetric neighbourhood `|x₀−t₀|+|x| < R` of that interval
(`CliffordAnalysis.smoothCKMonogenicOnNhd_generalizedCKSeries`,
`CliffordAnalysis.generalizedCKSeries_axis`,
`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eq_of_hasFPowerSeriesOnBall`,
`CliffordAnalysis/CKSmooth/GeneralizedCKExtension.lean`). The bound
`|Qₖ(x₀,x)c| ≤ K(|x₀|+|x|)ᵏ|c|` comes from `P(b) ≥ b!` in the coefficients of `Qₖ`, and
Weierstrass' theorem does the rest; translation in `x₀` and right multiplication by a constant preserve monogenicity
(`CliffordAnalysis.SmoothCKMonogenicAt.comp_sub`, `CliffordAnalysis.SmoothCKMonogenicAt.mul_const`).
It is **the mean of the slice extension over the plane waves** [DDG23, Theorem 5.2, pp. 15–16]: with
`f(q) = ∑ₖ(q−t₀)ᵏcₖ`, `∫_{S^{n−1}}f(x₀+⟨x,ω⟩ω) dσ(ω) = σ(S^{n−1}) GCK[f₀](x₀,x)`
on `|x₀−t₀|+|x| < R` (`CliffordAnalysis.integral_sliceSeries_planeWave`, `CliffordAnalysis/CKSmooth/GeneralizedCKPlaneWave.lean`),
Corollary 5.4 summed under the bound `|(u+λω)ᵏc| ≤ K(|u|+|λ|)ᵏ|c|`.
Regrouped by the power of `x` it is **the source's series** `GCK[f₀](x₀,x) = ∑ⱼxʲf₀^{(j)}(x₀)/P(j)`
[DDG23, Theorem 2.10, (2.8), Remark 2.9, p. 7], the Bessel formula (2.8) expanded
(`CliffordAnalysis.generalizedCKSeries_eq_tsum_iteratedDeriv`, `CliffordAnalysis/CKSmooth/GeneralizedCKAxisSeries.lean`), the inner series
being the derivatives of `f₀` differentiated termwise (`CliffordAnalysis.iteratedDeriv_powSeries`). Hence **every
real-analytic `f₀` has a generalized CK extension**: for `f₀` analytic near every point of a set `Ω₁ ⊆ ℝ`,
`∑ⱼxʲf₀^{(j)}(x₀)/P(j)` is monogenic on an open neighbourhood of `Ω₁×{0}` and is `f₀` on the axis
(`CliffordAnalysis.smoothCKMonogenicOnNhd_generalizedCKAnalytic`, `CliffordAnalysis.generalizedCKAnalytic_axis`): near `(t,0)` it is the
extension of the power series of `f₀` at `t`, so the local extensions are one formula. Split by the parity of `j`
it is **axial**, `GCK[f₀] = ∑_S(A_S(x₀,|x|²)+x B_S(x₀,|x|²))e_S` with `A_S`, `B_S` double power series in
`x₀−t₀` and `s = |x|²`, analytic and so smooth near `(t₀,0)`, `s < 0` included (`CliffordAnalysis.generalizedCKSeries_eq_sum_smoothAxial`,
`CliffordAnalysis.analyticAt_doubleSeries`), and with the Clifford-valued uniqueness above **it is the only axial monogenic
function with the values `f₀` on the axis**, near the axis (`CliffordAnalysis.eqOn_generalizedCKSeries_of_axial`,
`CliffordAnalysis/CKSmooth/GeneralizedCKAxial.lean`) [DDG23, Theorem 2.10, p. 7]. Conversely **every axial monogenic function is the
generalized CK extension of its restriction to the axis**, which is real-analytic since the coordinates are harmonic
(`CliffordAnalysis.eqOn_generalizedCKAnalytic_of_axial`): near the axis, `GCK` is the source's isomorphism onto the axial
monogenic functions, with the restriction as inverse. It has **the Appell property**
`∂₀ GCK[f₀] = ½(∂₀−D) GCK[f₀] = GCK[f₀′]` near the axis, [DDG23, (4.8) ii), p. 14] for every
real-analytic `f₀` (`CliffordAnalysis.smoothCKTimeDerivative_generalizedCKAnalytic`, `CliffordAnalysis.smoothCKConjugateDirac_generalizedCKAnalytic`,
`CliffordAnalysis/GeneralizedPower/GeneralizedCKAppell.lean`): `∂₀ GCK[f₀]` is again axial with smooth coefficients and monogenic,
with the values `f₀′` on the axis, so it is `GCK[f₀′]` by the surjectivity above.

**The CK extension of a convergent multiple power series** [BDS82, 14.2, pp. 108–109; 14.4, p. 110; 14.6, p. 111]: for
`n ≥ 1` and `∑_α|a_α|r^{|α|} < ∞` for every `r < R`, the series `∑_{α}V_α(x₀,x−c) a_α` of
Fueter polynomials `V_α = CK(xᵅ)` converges and is monogenic on the ball `‖(x₀,x−c)‖ < R/K` (sup norm,
`K` depending on `n` only), is `∑_α(x−c)ᵅa_α` on `x₀ = 0` and is the only monogenic function on that
ball with these values; for an entire series it is monogenic on `ℝ^{n+1}`
(`CliffordAnalysis.smoothCKMonogenicOnNhd_ckAnalyticSeries`, `CliffordAnalysis.ckAnalyticSeries_zero_fst`,
`CliffordAnalysis.eqOn_ckAnalyticSeries`, `CliffordAnalysis.smoothCKMonogenicOnNhd_univ_ckAnalyticSeries`,
`CliffordAnalysis/CKSmooth/AnalyticCKExtension.lean`). As in the source, `V_α` is the symmetrized product of the
`zᵢ = xᵢ−x₀eᵢ`, and `|zᵢv| ≤ K‖(x₀,x)‖|v|` in coordinates bounds it by `(K‖(x₀,x)‖)^{|α|}`
(`CliffordAnalysis.norm_ckRealize_ckFueterMonomial_mul_le`). A function given near every point of an open `Ω ⊆ ℝⁿ`
by such a series has a monogenic extension to an open neighbourhood of `{0}×Ω` [BDS82, 14.4]: the local
extensions agree on the overlaps of their balls, which are convex and meet `x₀ = 0`
(`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt`). The directional derivatives of a monogenic
function of `(x₀,x)` are monogenic, by the symmetry of second derivatives (`CliffordAnalysis.SmoothCKMonogenicOnNhd.ckDirDeriv`), so
**the CK extension commutes with the spatial derivatives**, `∂ⱼf* = (∂ⱼf)*` [BDS82, 14.10, p. 112]
(`CliffordAnalysis.ckDirDeriv_zero_fst`, `CliffordAnalysis.exists_ckExtension_dirDeriv`, `CliffordAnalysis/CKSmooth/CKDerivative.lean`).

**Generalized powers** [DSS92, III.2.3, pp. 317–325]: for every real `α` and `Pₖ` homogeneous monogenic of degree
`k` in `ℝⁿ`, the CK extensions of `|x|ᵅPₖ(x)` and of `x|x|ᵅPₖ(x)` to `|x₀| < |x|` are
`(a(x₀,|x|²)+x b(x₀,|x|²))Pₖ` with `a = s^{α/2}g(x₀²/s)`, `b = x₀s^{α/2−1}h(x₀²/s)` (and the outer
analogues), `g`, `h` power series with the recursion of the hypergeometric series, solving the axial Cauchy–Riemann
system of weight `n+2k`; so the generalized power function, the CK extension of
`ωᵅPₖ = |x|ᵅ(cos(πα/2)+ω sin(πα/2))Pₖ`, is monogenic there and, by
unique continuation from `x₀ = 0`, the only such extension [DSS92, III.2.3, Theorem 2.3.1]
(`CliffordAnalysis.smoothCKMonogenicOnNhd_generalizedPower`, `CliffordAnalysis.generalizedPower_zero_fst`,
`CliffordAnalysis.eqOn_generalizedPower`, `CliffordAnalysis.eqOn_generalizedPower_axialDomain`, `CliffordAnalysis.eqOn_innerGeneralizedPower`, `CliffordAnalysis.eqOn_outerGeneralizedPower`,
`CliffordAnalysis/CKSmooth/GeneralizedPower.lean`). As series in `x₀`, with `(Ix)ᵅ = (xᵅ,(−x)ᵅ)`, `∂ₓ[(Ix)ᵅPₖ] = −Gₖ(α)(Ix)^{α−1}Pₖ`,
`Gₖ(α) = αI+(k+(n−1)/2)(I+J)`, and `CK((Ix)ᵅPₖ) = ∑ⱼx₀ʲ/j! Gₖ(α)⋯Gₖ(α−j+1)(Ix)^{α−j}Pₖ = exp(−x₀∂ₓ)(Ix)ᵅPₖ`
on `|x₀| < |x|` [DSS92, III.2.3, (2.12), pp. 324–325] (`CliffordAnalysis.hasSum_ixGeneralizedPower`, `CliffordAnalysis/CKSmooth/GeneralizedPowerSeries.lean`). The inversion `Jf(x) = x̄|x|^{−n−1}f(−x̄/|x|²)`, the Kelvin inversion after
`x ↦ −x`, exchanges them [DSS92, III.2.3, Remarks 2.3.2 (3), (2.11)]: for `n ≥ 2`, on `|x₀| < |x|`,
`J[CK(|x|ᵅPₖ)] = −CK(x|x|^{−n−1−α−2k}Pₖ)` and `J[CK(x|x|ᵝPₖ)] = CK(|x|^{−n−1−β−2k}Pₖ)`
(`CliffordAnalysis.eqOn_ckReflectedInversion_innerGeneralizedPower`, `CliffordAnalysis.eqOn_ckReflectedInversion_outerGeneralizedPower`,
`CliffordAnalysis/GeneralizedPower/Kelvin.lean`), and the point reflection alone gives the CK extension of `(−ω)ᵅPₖ` as
`(−1)ᵏXₖᵅ(−x)Pₖ(−x)` [Remarks 2.3.2 (4)] (`CliffordAnalysis.eqOn_generalizedPower_comp_neg`). And `∂₀` acts on them through
`∂₀ CK(f) = −CK(Df)` [Remarks 2.3.2 (6)]: `∂₀ CK(|x|ᵅPₖ) = −α CK(x|x|^{α−2}Pₖ)` and
`∂₀ CK(x|x|ᵝPₖ) = (n+2k+β) CK(|x|ᵝPₖ)` (`CliffordAnalysis.eqOn_smoothCKTimeDerivative_innerGeneralizedPower`,
`CliffordAnalysis.eqOn_smoothCKTimeDerivative_outerGeneralizedPower`, `CliffordAnalysis/GeneralizedPower/Derivative.lean`). At even integers they are the
polynomial CK extensions, `CK(|x|^{2l}Pₖ) = (−1)ˡ CK(x^{2l}Pₖ)`, `CK(x|x|^{2l}Pₖ) = (−1)ˡ CK(x^{2l+1}Pₖ)`
(`CliffordAnalysis.eqOn_innerGeneralizedPower_two_mul`, `CliffordAnalysis.eqOn_outerGeneralizedPower_two_mul`, `CliffordAnalysis/CKSmooth/GeneralizedPowerPolynomial.lean`).

**The polynomial theorems from the smooth ones.** The realization of a CK polynomial `f` on
`ℝ×ℝⁿ` is `C^∞` (`CliffordAnalysis.ckRealize_ckSmooth`), and the smooth
operators of the realization are the realizations of the polynomial ones:

```math
\partial_0 f^\sharp=(\partial_0f)^\sharp,\quad D f^\sharp=(Df)^\sharp,\quad (\partial_0\pm D)f^\sharp=\bigl((\partial_0\pm D)f\bigr)^\sharp,\quad \Delta_{n+1}f^\sharp=(\Delta_{n+1}f)^\sharp
```

for every `f` (`CliffordAnalysis.smoothCKTimeDerivative_ckRealize`,
`CliffordAnalysis.smoothCKSpatialDirac_ckRealize`, `CliffordAnalysis.smoothCKDirac_ckRealize`,
`CliffordAnalysis.smoothCKConjugateDirac_ckRealize`, `CliffordAnalysis.smoothCKLaplacian_ckRealize`,
`CliffordAnalysis/Axial/RealizationIntertwining.lean`). The realization is injective
(`CliffordAnalysis.ckRealize_injective`), so `f^♯` is smooth
monogenic if and only if `f` is CK-monogenic
(`CliffordAnalysis.ckSmooth_and_smoothCKDirac_ckRealize_eq_zero_iff`). `(x₀+x)ᵏ` realizes to the axial function
with polynomial coefficients `a_{k+1} = x₀aₖ−s bₖ`, `b_{k+1} = aₖ+x₀bₖ`, `(a₀,b₀) = (1,0)`
(`CliffordAnalysis.ckRealize_ckPosition_pow`), which satisfy the Cauchy–Riemann equations above
(`CliffordAnalysis.paravectorPowAxial_cauchyRiemann`). The polynomial Fueter–Sce and Sommen theorems
therefore follow from the smooth ones a second time, without Sce's recursion on
coefficient arrays (`CliffordAnalysis.ckDirac_ckLaplacian_iterate_ckPosition_pow_of_smooth`,
`CliffordAnalysis.ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_of_smooth`,
`CliffordAnalysis/IndependentProofs/FueterSceFromSmooth.lean`), and the
smooth closed forms are the realizations of the two polynomials
(`CliffordAnalysis.ckRealize_ckLaplacian_iterate_ckPosition_pow`,
`CliffordAnalysis.ckRealize_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift`).

#### Clifford-valued distributions

The `CliffordAnalysis/Distribution/` layer extends the smooth theory to distributions. It is
built directly on mathlib's `Mathlib/Analysis/Distribution/`, so the test-function space and its
LF topology are mathlib's rather than this project's.

Clifford-valued distributions are distributions valued in the *coordinate* space
`Finset (Fin n) → ℝ`, the same finite real model the smooth layer uses:

```text
CliffordDistribution n := 𝓓'(⊤, EuclideanCliffordCoordinates n)
```

so **no norm is installed on the Clifford algebra**. As a topological vector space this is the family of real
distributions `(T_B)_B`, one for each `e_B`, and a left `ℝ_{0,n}`-linear functional on `ℝ_{0,n}⊗Y` is
`∑_{A,B}T_B(φ_A) e_{A}e_B` for a unique family of real functionals [BDS82, 2.12–2.13, p. 21]
(`CliffordAnalysis.cliffordDistributionEquiv`, `CliffordAnalysis.existsUnique_cliffordLeftExtension_family`,
`CliffordAnalysis/Distribution/Families.lean`). A smooth Clifford-valued function induces a distribution through
`CliffordAnalysis.cliffordOfFun`, and this assignment is injective.

The distributional Dirac operator is assembled from mathlib's combinators,

```math
D_{\mathrm{distr}}=\sum_i \mathrm{map}(e_i\,\cdot)\circ\partial_{\varepsilon_i},
```

and extends the classical one, `CliffordAnalysis.distributionalDirac_cliffordOfFun`:

```math
D_{\mathrm{distr}}(T_f)=T_{D_{\mathrm{smooth}}f}
\qquad\text{for every smooth } f.
```

Consequently `CliffordAnalysis.smoothMonogenic_iff_distributionalMonogenic`: a smooth function is
monogenic exactly when the distribution it induces is.

The right Dirac operator `∑ᵢ∂_{εᵢ}(·) eᵢ` is assembled the same way,
with right multiplication, and extends `smoothRightDirac`
(`CliffordAnalysis.distributionalRightDirac_cliffordOfFun`, `Distribution/RightDirac.lean`).

**The fundamental solution.** `CliffordAnalysis.fundamentalSolution n` is the Cauchy kernel of
[DSS92, II.0.2.2, p. 146] with its constant, `E(x) = x̄/(Aₙ|x|ⁿ) = −x/(σ(S^{n−1})|x|ⁿ)`,
`σ(S^{n−1}) = 2π^{n/2}/Γ(n/2)`. Its coordinates are locally integrable, for every `n`
(`CliffordAnalysis.locallyIntegrable_cliffordCoordinates_cauchyKernel`, property (3)), so
`cliffordOfFun` is the honest distribution `φ ↦ ∫φE` and not the zero
fallback, and for `n ≥ 1`

```math
D_{\mathrm{distr}}(T_E)=\delta,\qquad D^{r}_{\mathrm{distr}}(T_E)=\delta,
\qquad\text{i.e. }\ \langle DE,\varphi\rangle=\varphi(0)\cdot1\ \text{for every test function }\varphi
```

(`CliffordAnalysis.distributionalDirac_cliffordOfFun_fundamentalSolution`,
`CliffordAnalysis.distributionalRightDirac_cliffordOfFun_fundamentalSolution`, property (4)),
with `δ` = `CliffordAnalysis.cliffordDelta n`, mathlib's `Distribution.delta 0` times `1`.
Unnormalized, `D(x/|x|ⁿ) = −σ(S^{n−1}) δ` for every `n`, both sides `0` at
`n = 0` (`CliffordAnalysis.distributionalDirac_cliffordOfFun_cauchyKernel`).

The layer works on the whole of `ℝⁿ`; the agreement theorem is stated for smooth
functions, and the Cauchy kernel enters through its local integrability.

## Source layout

Two Lean libraries: `ClassicalAnalysis`, the Clifford-free analysis the project builds on (mathlib only),
and `CliffordAnalysis`, which imports it, each in its own namespace.

```text
ClassicalAnalysis/
├── Auxiliary.lean             Clifford-free lemmas: Stone–Weierstrass in coordinates, Hilbert sums
├── SeminormedDifferentiability.lean differentiability into a space with seminorms; uniform points, Theorem 3.1 [Bra78s, §§1–3]
├── SeminormedConvergence.lean differentiability of limits, quasi-uniform convergence [Bra78s, §4]
├── SeminormedDifferentiabilityIncomplete.lean ∑ xₖ² sin(1/xₖ) on finite sequences: no uniform point [Bra78s, p. 12]
├── HilbertInvolutionAlgebra.lean H² = 1, ν² = −1, H* = νHν: C^±, Kerzman–Stein A, Szegő P, Q [BDeS08, §§5–8]
├── SchurTest.lean             bounded row and column integrals give a bounded operator on L²
├── SmoothDomain/              bounded domains with a smooth defining function [BDeS08]
│   ├── DefiningFunction.lean      Ω = {ρ < 0}, ∇ρ ≠ 0 on ∂Ω: normal, collar, curvature bounds
│   ├── SurfaceMeasure.lean        dS as the Riesz–Markov limit of slabs; the divergence theorem
│   ├── SurfaceBounds.lean         Ahlfors bounds, ∫|ζ − x|^{−α} dS, weakly singular Schur test
│   ├── ParallelDomain.lean        diffeomorphic images, parallel domains (id − sN)(Ω)
│   └── ParallelVolume.lean        collar integrals through traces on parallel surfaces
├── MetricTensor.lean          |x|²_g = xᵀG̃x, LᵀL = G̃, Schur complement, det G̃ = det G · (g₀₀ − uᵀG⁻¹u) [BDKD07b]
├── MetricPoisson.lean         metric Poisson kernels: masses, P_g → δ/√det G̃, Pv over G-ellipsoids [BDKD07b, §3]
├── MetricRieszL2.lean         metric Riesz transforms on L²: skew, commuting, ∑ g_{kl}R_kR_l = −(det G)⁻¹ [BDKD07b, §4]
├── GridDifference.lean        Δⱼ^± on ℤᵐ, Leibniz, star and cross Laplacians, summation by parts [BDeSSV09]
├── GridFourier.lean           the discrete-time Fourier transform, the torus [−π, π]ᵐ, the denominator D_g [BDeSSV09, §4]
├── GridGraph.lean             the graph Laplacian, the grid graph of ℤᵐ [BDeSSV09b, Definition 1]
├── PolynomialDifference.lean  Δⱼ^± on polynomials, Δⱼ^± − ∂ⱼ lowers the degree by two [BDeSSV09b, Lemma 5]
├── DiracPositionInverse.lean  DX − λ bijective on each degree, abstractly
├── AlgebraValuedPolynomial.lean A ⊗ K[x], ∂ₓ, x, x∂ₓ + ∂ₓx = −(2k + m) [BDeSSV09b, §6]
├── MetricMatrix.lean          det(cI + dJ), block ranks, the complex structure J ∈ SO(2m)
├── UmbrellaVectors.lean       m unit vectors at pairwise inner product −4g [BDeSSV09b, §7]
├── FibreHilbertSum.lean       a Hilbert sum of L₂(ν; E) lifts fibrewise to L₂(μ × ν; E)
├── FibreCommutation.lean      fibrewise projections commute with base multipliers and fibrewise operators
├── PoissonKernel.lean         the Poisson kernel harmonic off its pole; derivatives under ∫ over a compact set
├── MaximumPrinciple.lean      Δv ≤ 0 at a maximum; the weak maximum principle on bounded open sets
├── HarmonicConstructions.lean Δ[u(c + r·)] = r² Δu(c + r·); Δ∂ᵥ = ∂ᵥΔ; Δ commutes with isometries; harmonicity
├── NewtonianPotential.lean    |x|^{2−d}, log(1/|x|) harmonic off 0; the comparison on punctured balls
├── Subconstant.lean           subconstant functions and F-convex hulls [BPdom, §§2.1, 3.1]
├── TranslationContinuity.lean translation is continuous in L¹ [BP82, Lemma 4.6]
├── SingularKernelConvolution.lean ∫ B(K(x − y), ρ(y)) dy of class C^j, K smooth off 0 [BP82, Property 2 (iii)]
├── MollifierConvergence.lean  ∫ |φᵢ ⋆ g − g| → 0 [BP82, Theorem 3.8]
├── WeakLpDensity.lean         ∫ ψ dν ≤ M ‖ψ‖_q ⇒ dν/dμ ∈ Lᵖ
├── WeakLpLimit.lean           weak Lᵖ limits against continuous functions, 1 < p < ∞ [BVA89, 3.4]
├── WeakL1Limit.lean           weak L¹ limits of dominated families [BVA89, 3.4]
├── SteinWeiss.lean            n ∑ ⟨u, aᵢ⟩² ≤ (n − 1)|u|² ∑ |aᵢ|²; (|F|² + ε)^{q/2} subharmonic
├── LaguerreOrthogonality.lean L_n^α: contiguous relations, recurrence, orthogonality and norm [BDeSS05, §§4–5]
├── GeneralizedHermite.lean    K_n^{(γ)}: Laguerre form, orthogonality for |x|^γe^{−x²} [BDeSS05, §4]
├── OrthogonalPolynomials.lean monic orthogonal polynomials: Gram–Schmidt, three-term recurrence
├── HalfRangeRecurrence.lean   the half-range family exists; Ball's relations (rec1), (rec2) [BDeSS05, §6]
├── HalfRangeHermite.lean      φ_1^γ, φ_2^γ and β₁, α₁ of the half-range Hermite polynomials [BDeSS05, §6]
├── BallAverage.lean          averages over closed balls → 0 gives the same for open balls
├── MeasureTestFunction.lean  finite measures on a compact set are determined by smooth test functions
├── BallPotentialSeries.lean   the charged ball's potential as a sine series [BDH, 3.2]
├── ConjugatePoissonKernel.lean the disc's conjugate Poisson kernel; the primitives I_m [BVA93, §§2, 6]
├── ParametricSmooth.lean      smoothness under the integral over a compact parameter space
├── ParametricSmoothWeighted.lean smoothness under the integral against an integrable weight
├── RadialODE.lean             the radial Helmholtz equation: regular and singular solutions
├── RadialModes.lean           a radial system in integral form: the energy a² + b² of a high mode grows
├── RadialSystemRegular.lean   regular solutions of the radial system are proportional
├── NormalizedBessel.lean      Λ_ν(u), J_ν(z) = (z/2)^ν Λ_ν(z²): derivative, Bessel's equation, asymptotics
├── OrthogonalSeries.lean      Parseval for orthogonal series and on circles
├── HolomorphicSeries.lean     Weierstrass in several variables; α(z²) on the Lie ball [BDSVA, Lemma 4.1]
├── MonomialPseudofunction.lean Fp x₊^μ for every real μ; pseudofunctions; Lemma 1.1 [BDS04, §1]
├── FinitePartHolomorphic.lean x₊^μ/Γ(μ + 1) entire; Fp x₊^μ meromorphic [BDS04, §1]
├── PrincipalValueInverse.lean Pv 1/x
├── AdjointSplitting.lean      V = ker T ⊕ T*(W); layered decompositions
├── FischerForm.lean    the Fischer forms on complex polynomials
├── HarmonicPolynomial.lean P_{k+2} = H_{k+2} ⊕ |x|²P_k over ℂ; dim H_k = (k + 1)² on ℂ⁴
├── UnitaryFourier.lean       𝓕 = (2π)^{−m/2}∫e^{−i⟨x,y⟩} on 𝓢, L² and 𝓢′; dilations, 𝓕² = parity [BDeSS05b, (4)]
├── PlaneRotation.lean        R_θ, L₁₂, exp(tL₁₂) = rotation for entire f; the divergent witness [BDeSS06, §4]
├── DiracWeylAlgebra.lean     ∂, x, E, Γ, 𝓗, O₁, O₂, 𝓗^± from the Weyl relations; Proposition 1 [BDeSS05b, §4.1]
├── LadderOperators.lean      ladders and anti-ladders of O₁, O₂; every endomorphism a sum of ladders [BDeSS06b, §4]
├── DiracWeylLadder.lean      τⱼ, δⱼ, Lemmas 1–3, Γ(m − 2 − Γ) = r²Δ − E(E + m − 2) [BDeSS06b, §5]
├── ReflectedLadderOperators.lean reflected ladders O₂B = B(c − O₂) + κB; Proposition 4.1 [BDeSS06c, §4]
├── DiracWeylEulerLadder.lean [∂² + E, Γ] = 0; ∂, x − ∂, τⱼ, δⱼ as ladders of ∂² + E, Γ [BDeSS06c, §§3–5]
├── DiracWeylCasimir.lean     𝔬𝔰𝔭(1|2) relations, the Casimir −Γ(m − 1 − Γ) + m(m − 2)/4, the inversion step [BDeSES08]
├── HermiteTransformBasic.lean  V^σ, Hermite polynomials, D_n^σ, W̃: Martens' Hermite transform [BDeSS03, §2]
├── HermiteTransform.lean     Hilbert basis, (1)–(3), Parseval, pattern expansion in L² [BDeSS03, §2]
├── HermiteTransformMulti.lean the tensor Hermite transform on ℝᵐ, multi-indices, ∂^α [BDeSS03, §3]
├── HermiteTransformMultiPattern.lean the grid Tℤᵐ, weight, pattern functions, reconstruction [BDeSS03, §3]
├── HermiteTransformPowerSeries.lean ∂^α(∑ c_β u^β)(0) = α! c_α
├── HermiteTransformGenerating.lean the generating functions F̃_i, F̃ [BDeSS03, §3]
├── HermiteTransformGaussianDerivative.lean (1/i!)⟨u, ∂⟩ⁱV^σ = F̃_i^{√2σ} [BDeSS03, §5]
├── HermiteTransformBenchmark.lean erf, rods and plates, the finite-rod extrema [BDeSS03, §9]
├── WaveletAdmissibility.lean 1-D CWT, admissibility, mean zero, oscillation [BDeSSqh, §5.1]
├── HaarScaling.lean          ∫ h = cᵈ ∫ h(c ·) for an additive Haar measure
├── QuaternionIntegral.lean   integrals of ℍ-valued functions: constants, conjugation, real part
├── NormalizedBesselBounds.lean |Γ(ν + 1)Λ_ν| ≤ 1, derivative bounds, recurrences of J_ν
├── BesselProfile.lean        Φ_μ = Γ(μ + 1)Λ_μ, recurrence, Taylor tail [BDeSS10]
├── TemperateKernelIntegral.lean ∫ K(x, ξ)f(x) dx for kernels of temperate growth
├── EvenDimensionGammaProducts.lean Q(k), c_m, the Gamma identities of [BDeSS10, §5]
├── DiracWeylIntertwining.lean intertwining maps of Dirac–Weyl systems, reflections, multipliers
├── HilbertSumMultiplier.lean bounded multipliers ∑ cᵢPᵢ of a Hilbert sum
├── FinitePartRemovable.lean  the half-line finite part at a removable pole
├── HilbertDiracPowerFourier.lean Table 1 rows 3, 4, 7, 8; E^{(p)}(0±) on the Fourier side [BDeS05, §§4–5]
├── TemperedProduct.lean       genuine products and convolutions in 𝓢' [BDKDE04, §5]
├── DiracPowerFundamental.lean ∂^μ and its fundamental solutions [BDKDE04, §6]
├── LogFundamental.lean        (p ln r + q)T*, (p ln r + q)U* for even m [BDKDE04, §6.2]
├── SolidHarmonicFourier.lean  T*_{s,Q} entire in s, 𝓕[T*_{s,Q}] = (−i)ᵖT*_{−s−d−2p,Q} [BDKD06, §§3–4]
├── ConvolutionKernelSymbols.lean Riesz and line Hilbert symbols; Lemma 4.2 [BDeS04c, §§1, 3; BDeS04cb, §4]
├── HilbertLikeOperator.lean   B² = 1 from a projection (1 + B)/2; P^⊥ = −NPN; K = 2P − 1 [BDKDE05b, §4]
├── FourierMultiplierL2.lean   Fourier multipliers on L²; the Riesz transforms; H = i𝓗 on the line [BDKDE05b, §§1, 3]
├── SolidHarmonicProduct.lean  T*_{s,Q} and R·T*_{s,Q} as functions, by continuation in s [BDKD05bb, §3]
├── HomogeneousLocalIntegrability.lean degree −d homogeneous and nonzero ⇒ not locally integrable
├── SobolevFourierFunction.lean W₂ˢ on the Fourier side; symbols of order p on W₂ˢ [BDKD05bb, §5.2]
├── HyperplaneRadon.lean       R[f](n, s) on hyperplanes: Fubini, central slice, translation, ∂, ∗ [BDKD07, Lemmas 5.1–5.2]
├── HyperplaneRadonKernels.lean R[K ∗ f] by symbols, the line Hilbert transform, R of the Riesz kernel [BDKD07, §§5–6]
├── YoungConvolution.lean      Young's convolution inequality, ∫ (f ∗ g)^r ≤ ‖f‖_p^r ‖g‖_q^r
├── SmoothRemovableSingularity.lean C^∞ off 0 with Dʲf → 0 at 0 ⇒ C^∞
├── ScalingDerivativeBound.lean ‖Dʲg(x)‖ ≤ M‖x‖^{d−j} from g(sz) = s^d H(s, z)
├── TaylorRemainderSmooth.lean ψ(r, ω) = Taylor polynomial in r + r^d R(r, ω), R smooth
├── PolarTestFunction.lean ψ(r, ω) even with homogeneous jets is φ(rω), φ ∈ D (Helgason)
├── IteratedFDerivSymmetric.lean iterated derivatives of C^∞ functions are symmetric
├── SimplePoleCircleAverage.lean the constant Laurent term at a simple pole is a circle average
├── SimplePoleIteratedCircleAverage.lean the iterated circle average at a simple pole
├── PrimitiveGrowth.lean       primitives of Cs^{−a} lower the exponent by 1/2
├── HalfLinePowerResidues.lean continuation and residues of x₊^λ [DSS92, III.5.2]
├── ContinuousPartials.lean    continuous partials ⇒ C¹
├── TaylorPolynomial.lean      Taylor polynomials of one variable: exactness, the remainder bound
├── AnalyticDerivativeEstimate.lean real-analytic ⇔ Cauchy estimates ‖Dⁿf‖ ≤ n! C Aⁿ on compacts
├── Plancherel.lean            𝓕 on L¹ ∩ L², vector-valued: the L² transform is the Fourier integral, ∫|𝓕f|² = ∫|f|²
├── RieszFourier.lean          𝓕[|x|^{−a}] = π^{a−d/2} Γ((d−a)/2)/Γ(a/2) |ξ|^{a−d}, 0 < a < d (classical)
├── FinitePart.lean            Fp x₊^μ: the ε-limit form, x Fp x₊^μ = Fp x₊^{μ+1}, (Fp x₊^μ)′ = μ Fp x₊^{μ−1} [BDKS05, §1]
├── DiagonalOperator.lean      diagonal operators of internal Hilbert sums: self-adjoint, closure of cores
├── DiagonalSpectralFamily.lean U_λ = ∑_{μₖ ≤ λ} Pₖ, a spectral family
├── DiagonalFunctionalCalculus.lean φ(T) = ∑ φ(μₖ) Pₖ; ⟪Tx, x⟫ = ∫ λ dμₓ, T = ∫ λ dU_λ
├── DiagonalHeatSemigroup.lean e^{−tT} for diagonal T ≥ c ≥ 0: generator −T, ‖T e^{−tT}‖ ≤ (e t)⁻¹
├── DiagonalCompact.lean       φ(T) compact when φ(μₖ) → 0
├── SignumFourier.lean         G = ∨ ∘ F ∘ ∧, G[ωT] = ξF[T], bijective; G[ωT_λ] on −d < λ < 0; Fourier symbols [Bra24b, §§2–3]
├── ScaleInvariantHarmonic.lean  scale-invariant harmonic on E ∖ {0} is constant (dim ≥ 2)
├── Complexification.lean      real multilinear forms on ℝ^N complexified as coordinate monomial sums on ℂ^N
├── ComplexQuaternion.lean complex quaternions ℍ_ℂ in ℂ⁴ coordinates, the conjugation ī = −i, integrals [BDeSSqh]
├── PlaneMonomialBounds.lean monomial bounds on ℝ² behind the seminorms of 𝓢(ℝ²) [BDeSS06]
├── MultiIndexIterate.lean multi-index powers D^α of a family of operators
├── TwoVariableDerivatives.lean derivatives of F : ℝ × ℝ → ℝ through its partial derivatives
├── AlgebraValuedConvolution.lean tempered distributions valued in a real algebra with a finite basis: convolutions, symbols, Sobolev bounds
├── BesselFunction.lean      the Bessel functions J_ν, their normalized forms and closed forms at half-integers
├── BumpSchwartz.lean        smooth bump functions as Schwartz test functions
├── ComplexPochhammer.lean   the rising factorial (z)_p over ascPochhammer, its Gamma form, products in steps of two
├── PochhammerVandermonde.lean (a)_{j+n}, Chu–Vandermonde, Γ(y + n) = (y)_nΓ(y)
├── KummerFunction.lean      ₁F₁ and Kummer's transformation [BDeSS10b, §4.3]
├── HypergeometricIntegrals.lean ₂F₂, ₁F₂, [MOS] Laplace transform of Laguerre, the radial factor [BDeSS08]
├── WatsonSummation.lean     Gauss's two theorems, Watson's ₃F₂ at 1 [BDeSS10b, §4.3]
├── CylindricalRiemannLebesgue.lean Riemann–Lebesgue for distance-to-a-line phases [BDeSS10b, Theorem 2]
├── CylindricalSpectrumSeries.lean the cos/sinc series of §4.3 term by term, ₁F₁ coefficients [BDeSS10b]
├── SphericalCoordinatesThree.lean spherical coordinates on ℝ³, Jacobian r² sin θ
├── PlaneSchwartzSeminorms.lean the seminorms p*, p of 𝓢(ℝ²; H), each generating its topology
├── SolidHarmonic.lean       solid harmonics: homogeneity, directional derivatives, the basis Laplacian
├── HalfSpace/                 the upper half-space: Fourier extension, Paley–Wiener, Poisson kernel, non-tangential limits
│   ├── FourierExtension.lean 𝓕⁻(e^{−2π|ξ|z}G): L² slices, boundary limit, C¹
│   ├── SlicePairing.lean d/dt ∫⟪g, u(·, t)⟫ for solutions of ∂_z u = ∑ Aⱼ∂ⱼu
│   ├── PaleyWiener.lean  the L² Paley–Wiener theorem of the upper half space
│   ├── PoissonKernel.lean P_z = 𝓕⁻(e^{−2π|ξ|z}), ∫P_z = 1, the Poisson representation
│   └── PoissonNontangential.lean P_z ∗ f → f non-tangentially a.e. for f ∈ L²
├── Forms/                     differential forms: the form calculus, coordinates, Euler operators, Poincaré lemmas
│   ├── Calculus.lean         d, d*, D, Δ, E⌋, E⌉, 𝓛_E, 𝓛*_E from the Weyl and CAR relations; Lemmas 4.1–4.2 [BDS05, §§3–4]
│   ├── Coordinate.lean      forms as coefficient families: ∧, ⌋, Hodge star, d, d*, E in coordinates
│   ├── CoordinateSmooth.lean smooth forms on Ω as a form calculus; the witnesses of [BDS05, pp. 9, 22]
│   ├── PolynomialEuler.lean 𝓛_E = k + r on Φ_k^r, 𝓛_E⁻¹, Poincaré for polynomial forms [BDS05, §6]
│   ├── ContractiblePoincare.lean closed forms on smoothly contractible Ω are exact, by the homotopy operator
│   └── HomogeneousExpansion.lean homogeneous expansions of analytic forms; the witness of [BDS05, p. 28]
├── LieBall/                   the Lie ball: holomorphic functions, maximum principle, Taylor series
│   ├── CauchyHuaKernel.lean the Cauchy–Hua kernel on the Lie ball and its series
│   ├── Basic.lean               the Lie norm, Lie ball and Lie sphere [BDSVA, §2]
│   ├── Maximum.lean        the Shilov boundary; Siciak's theorem (i)–(ii) [BDSVA, §2]
│   └── Taylor.lean         homogeneous expansions along complex lines
├── Spinor/                    two-component spinors and massless fields of spin 1
│   ├── TwoComponent.lean            ε, raising and lowering, (1)–(6) [BDeSKS18, §2.1]
│   ├── TwoComponentPolynomial.lean  x_{AA′}, ∇_{AA′} and (7) [BDeSKS18, §2.2]
│   ├── MasslessSpinOne.lean      D^±, E^±, F, G and their duals [BDeSKS18, §3]
│   ├── MasslessSpinOneForms.lean the Hodge star, Λ²±, Lemma 3.1 [BDeSKS18, §§2.2, 3.2]
│   ├── MasslessSpinOneFischer.lean Fischer decompositions, Theorems 6.1–6.3 [BDeSKS18, §§4–6]
│   └── MasslessSpinOneKernels.lean  kernels, layers and adjoint splittings of the spin-1 Fischer decomposition [BDeSKS18, §§4–5]
├── NormalizedRadial/          normalized radial functions: Fourier transform, convolution, connections
│   ├── KernelConstants.lean the constants of the generalized Cauchy and Hilbert kernels, N(s) on ℝᵐ
│   ├── Fourier.lean T*_λ, U*_λ in 𝓢', Proposition 4.1, the symbols [BDeS04b, §§3–6]
│   ├── Convolution.lean T* ∗ T*, U* ∗ T*, U* ∗ U*, T*·T*, U*·U* [BDKDE04, §§4–5]
│   ├── Connections.lean I^λ, J^λ; 𝓗, iω, r, r² in the T*, U* families [BDKDE04b, §§3–6]
│   └── PlaneConvolution.lean T*_λ, U*_λ on ℝ²: U* ∗ U* in ℝ_{2,0}, Riesz, T*_{−4} = −¼Δδ [BDKD06c, §3]
├── Probability/               probability laws, classical series and elementary number theory (classical)
│   ├── ClassicalLaws.lean     Exp memoryless; Exp(r)^{∗n} = Γ(n, r); X/Y Cauchy; X/(X + Y) ~ Beta(a, b)
│   ├── DiscreteLaws.lean      Geom memoryless; Geom^{∗(k+1)} negative binomial; Poisson thinning
│   ├── PlanarLaws.lean        Box–Muller; X + Y independent of X/(X + Y) for gamma laws
│   ├── ExtremeLaws.lean       Gumbel (exponential and Gaussian), Fréchet, Weibull limits; E max of n Exp(1) = 1 + ⋯ + 1/n
│   ├── DerivedLaws.lean       lognormal not moment-determined; E e^{−s/X²} = e^{−√(2s)}; t and F moments
│   ├── LimitLaws.lean         Geom → Exp; Bin → Po; Po and Bin → N(0, 1) (de Moivre–Laplace)
│   ├── AsymptoticLaws.lean    t → N(0, 1); ∑ εᵢ/2^{i+1} → U(−1, 1), Viète; birthday; C(2n, n)/4ⁿ ~ 1/√(πn)
│   ├── ElementaryNumberTheory.lean λ ⍟ 1 = [□]; Menon; Smith det; Wolstenholme; Euclid–Euler
│   ├── ClassicalSeries.lean   Carleman; Hardy; Stolz–Cesàro; Tauber; Frobenius; e ∉ ℚ
│   └── GaussianInformation.lean   Var(p) I(p) ≥ 1; −∫ p log p ≤ ½ log(2πe Var p); Pinsker
├── Algebra/                   Clifford-free algebra: internal direct sums, Skolem–Noether, ordered power sums, polarization, reflections
│   ├── WeylSystem.lean          coordinate multiplications and derivatives under the Weyl relations
│   ├── InternalDirectSum.lean
│   ├── MatrixSkolemNoether.lean   injective algebra maps ℂ(n) → ℂ(n′) are conjugations
│   ├── NoncommutativePowerSum.lean   (∑ f a)^d over ordered words, in any semiring
│   ├── PderivSurjective.lean      ∂ᵢ is onto the polynomials over a field of characteristic zero
│   ├── PermutationPolarization.lean ∑_σ a_{σ1}⋯a_{σn} = ∑_ε (−1)^{n−|ε|} (∑_{i∈ε} aᵢ)ⁿ, in any ring
│   └── QuadraticReflection.lean   reflections; isometries as ≤ 2n reflections [DSS92, I.1.10.1]
├── Gegenbauer/                the Gegenbauer polynomials on the line
│   ├── UniformBound.lean          |C_n^μ(t)| ≤ C_n^μ(1) on [−1, 1], μ > 0 [DLMF 18.14.4]
│   ├── Basic.lean                 C_k^μ on the line: recurrence, explicit sum, derivative, ODE
│   ├── Orthogonality.lean         C_k^μ orthogonal on [−1, 1]; closed-form norms
│   ├── Completeness.lean          C_k^μ/√h_k a Hilbert basis of L²; C_k^{1/2} = Legendre
│   ├── Rodrigues.lean             Rodrigues' formula; Legendre, Chebyshev; [BDS82, 11.1.2]
│   ├── Homogenization.lean        homogenized Gegenbauer sums, tᵏ/k! in C_j^μ [BDeSS03, §5]
│   ├── WeightedIntegral.lean      ∫(1 − t²)^α C_k^λ, [GR, 7.311.3], (4), terminating Watson [BDeSS10b, §4.3]
│   └── GeneratingFunction.lean    ∑ C_k^μ(t) z^k = (1 − 2tz + z²)^{−μ}, t ∈ [−1, 1], |z| < 1
├── Subharmonic/               subharmonic functions of one complex variable, vendored from G. Irving's ray; the arcsine potential and Lelong's lemma; Hartogs' lemma in ℂ^d
│   ├── CircleMean.lean            circle means over (0, 2π]: linearity, integrability, squeeze
│   ├── FubiniBall.lean            disc integrals in polar coordinates; the area π r²
│   ├── MaxLog.lean                maxLog b x = max b (log x); norms as suprema of functionals
│   ├── Basic.lean                 harmonic and subharmonic functions; maximum principles; submean on discs
│   ├── Hartogs.lean               maxLog b ‖f‖ subharmonic for analytic f; Hartogs' lemma
│   ├── Joukowski.lean             the Joukowski radius ρ, the ellipses ρ ≤ R, the Green function log ρ / log R
│   ├── ArcsineMeasure.lean        dt/(π√(1 − t²)) the image of dθ/2π under cos; its potential log ρ − log 2
│   ├── ArcsinePotential.lean      log|z − t| uniformly integrable against it; restricted potentials continuous
│   ├── Lelong.lean                Lelong's lemma on [−1, 1] and on products of ellipses
│   └── Polydisc.lean              Hartogs' lemma with a continuous majorant in ℂ^d, by ball and polydisc means
└── Gaussian/                  the Gaussian measure, Hermite functions, the oscillator and Ornstein–Uhlenbeck semigroups, Segal–Bargmann
    ├── SegalBargmann.lean     U[f] entire and intrinsic for f ∈ L²(ℝ); ∂ e^{Δ/2} = e^{Δ/2} ∂ [DDG23, Lemma 6.6]
    ├── SegalBargmannIsometry.lean ∫∫ |U[f](x + iy)|² e^{−y²} = √π ‖f‖² [DDG23, §6.1]
    ├── SegalBargmannLp.lean U : L²(ℝ) → L²(ℝ²), ‖U f‖² = √π ‖f‖², onto HL²(ℂ, e^{−y²}) [DDG23, §6.1]
    ├── HermiteFunctions.lean the Hermite functions, U[h_k] = 2^{−1/2} z^k e^{−z²/4}, a Hilbert basis of L²(ℝ, ℂ)
    ├── HarmonicOscillator.lean −d²/dy² + y² self-adjoint on L²(ℝ), eigenvalues 2k + 1 on the Hermite functions
    ├── GaussianSchwartz.lean  e^{−|x|²/2} as a Schwartz function
    ├── GaussianHarmonicMoments.lean Gaussian moments against harmonic homogeneous functions
    ├── OscillatorCompact.lean compact resolvent, tr e^{−tH} = 1/(2 sinh t), the spectral gap
    ├── OscillatorSpectrum.lean the real spectrum of H is {2k + 1}
    ├── HermiteSchwartz.lean   the Hermite coefficients of a Schwartz function decay rapidly
    ├── HermiteSchwartzPointwise.lean the Hermite series of a Schwartz function converges to it everywhere
    ├── HermiteSchwartzCharacterization.lean 𝓢(ℝ) ≃ rapidly decreasing Hermite coefficients
    ├── OscillatorSchwartz.lean e^{−tH} and (H − λ)⁻¹ preserve 𝓢(ℝ)
    ├── OscillatorBargmann.lean U[e^{−tH} F](z) = e^{−t} e^{−(1 − e^{−4t})z²/4} U[F](e^{−2t} z)
    ├── HermiteGeneratingFunction.lean ∑ Heₘ(x) sᵐ/m! = e^{xs − s²/2}
    ├── HermiteGaussian.lean   Heₙ″ − x Heₙ′ + n Heₙ = 0; ∫ Heⱼ Heₖ dγ = k! δⱼₖ
    ├── GaussianPoincare.lean  Heₖ/√k! a Hilbert basis of L²(γ); Var_γ(f) ≤ ∫ f′² dγ
    ├── OrnsteinUhlenbeck.lean the Ornstein–Uhlenbeck semigroup; Mehler: ∫ Heₖ(e^{−t}x + √(1−e^{−2t})y) dγ = e^{−kt} Heₖ(x)
    ├── OrnsteinUhlenbeckKernel.lean (Pₜ F)(x) = ∫ F(e^{−t}x + √(1−e^{−2t})y) dγ(y) for every F ∈ L²(γ); positivity; ‖Pₜ F‖_p ≤ ‖F‖_p; tr Pₜ = (1 − e^{−t})⁻¹
    ├── OrnsteinUhlenbeckGenerator.lean Pₜ strongly continuous with generator −L; ‖L Pₜ‖ ≤ (e t)⁻¹
    ├── OrnsteinUhlenbeckDifferential.lean L f = −f″ + x f′; Cov_γ(f, g) = ∫_0^∞ e^{−t} ∫ f′ Pₜ g′ dγ dt
    ├── GaussianConcentration.lean γ{f − ∫ f dγ ≥ r} ≤ e^{−r²/2} for |f′| ≤ 1
    ├── GaussianTails.lean     r φ(r)/(1 + r²) ≤ γ(r, ∞) ≤ φ(r)/r; E max Xᵢ ≤ √(2 log n); Anderson; Birnbaum, Sampford
    ├── GaussianLogSobolev.lean Ent_γ(f) ≤ ½ ∫ f′²/f dγ
    ├── GaussianHypercontractivity.lean ‖Pₜ f‖_q ≤ ‖f‖_p, q ≤ 1 + (p − 1) e^{2t}; ‖Pₜ F‖_q ≤ ‖F‖₂ on L²(γ)
    ├── GaussianStein.lean     μ = γ iff ∫ f′ dμ = ∫ x f dμ for all bounded f, f′
    ├── GaussianMoments.lean   ∫ x^{2k} dγ = (2k − 1)‼; ∫ |x| dγ = √(2/π); μ with the moments of γ is γ; Pólya
    ├── GroundStateTransform.lean  U: L²(γ) ≅ L²(ℝ), e^{−tH} U = e^{−t} U P₂ₜ, H U = U (2L + 1)
    ├── HermiteChristoffelDarboux.lean Christoffel–Darboux; Turán: Heₙ₊₁² − Heₙ Heₙ₊₂ ≥ n!; n distinct real zeros, |z| < 2√n
    ├── HermiteIdentities.lean Appell; ∫ Heₗ Heₘ Heₙ dγ; Heₘ Heₙ = ∑ C(m, k) C(n, k) k! Heₘ₊ₙ₋₂ₖ; rotation
    ├── GaussHermiteQuadrature.lean ∫ f dγ = ∑ w_z f(z) for deg f < 2n, w_z > 0
    ├── MehlerKernel.lean      ∫ Mₜ(x, y) hₖ(y) dy = e^{−(2k+1)t} hₖ(x); ∫ Mₜ(x, x) dx = 1/(2 sinh t)
    ├── OscillatorUltracontractive.lean ‖e^{−tH} F‖_∞ ≤ Kₜ ‖F‖₂
    ├── MehlerFormula.lean     ∑ e^{−(2k+1)t} hₖ(x) hₖ(y)/(√π 2ᵏ k!) = Mₜ(x, y); Chapman–Kolmogorov; the Heₖ form
    └── MehlerKernelBounds.lean e^{−tH} positivity preserving; ‖e^{−tH} F‖_∞ ≤ √(M₂ₜ(0, 0)) ‖F‖₂

CliffordAnalysis/
├── Algebra/
│   ├── CliffordOrthogonalProduct.lean (ι v₁ ⋯ ι v_k)² for pairwise orthogonal vᵢ [DSS92, I.1.8]
│   ├── CliffordLipschitz.lean     the Lipschitz group and the twisted action [DSS92, I.1.10]
│   ├── CliffordPinSigned.lean     Pin with N = ±1 [DSS92, I.1.10.2]
│   ├── CliffordCartanDieudonne.lean the twisted action onto the isometries [DSS92, I.1.10.1]
│   ├── CliffordSpinSigned.lean    Spin; Pin ↠ O, Spin ↠ SO [DSS92, I.1.10.2]
│   ├── CartanDieudonneSharp.lean  Cartan–Dieudonné with bound n over ℝ [DSS92, I.1.10.1]
│   ├── CliffordSpinSwap.lean      Spin(Q) ≃* Spin(−Q), invariance under isometries [DSS92, I.1.10.2]
│   ├── CliffordTensorReduction.lean C(Q₁ ⊕ cQ₂) ≅ C(Q₁) ⊗ C(Q₂), the reduction theorem over any field [DSS92, I.2.1.1]
│   ├── Frame.lean
│   └── RealQuaternionicStructure.lean real and quaternionic structures; Schur's lemma [DSS92, I.4.1–I.4.2]
├── Euclidean/
│   ├── PlaneGeometricAlgebra.lean ℝ_{2,0}: spinors, the transfer ψ, ∂² = Δ, ∂ in polar form [BDKD06c, §2]
│   ├── MetricClifford.lean    the Clifford algebra of G̃ in Cl_{0,n}: e_k, eᵏ, e_A, grades [BDKD07b, §2]
│   ├── FrameDirac.lean
│   ├── FrameDiracSquare.lean
│   ├── FrameMonogenic.lean        abstract: D f = 0 implies Δ f = 0
│   ├── Frame.lean
│   ├── Basis.lean
│   ├── Dirac.lean
│   ├── DiracSquare.lean
│   ├── MonomialProduct.lean   e_S e_T = ±e_{S △ T}
│   ├── Centre.lean            centre ℝ (n even), ℝ ⊕ ℝe_N (n odd); Z(Cl⁺) = ℝ ⊕ ℝe_N or ℝ; (1 ± e_N)/2; Cl⁺_{0,n+1} ≅ Cl_{0,n} [DSS92, I.1.7–1.9]
│   ├── Ideals.lean            simplicity; two-sided ideals for n ≡ 3, Cl⁺ for n ≡ 0 (mod 4); Cl_{0,n} ≅ Cl⁺ × Cl⁺ [DSS92, I.1.9]
│   ├── NonUniversal.lean      Cl_{0,n} ↠ A injective unless n ≡ 3 (mod 4), f(e_N) = ±1; dim A = 2ⁿ⁻¹; ℍ [DSS92, I.1.3–I.1.4]
│   ├── Grade.lean             p-vectors: ⨁ C^p, C⁺ = ⨁_{p even} C^p, dim C^p = (n choose p); v C^p ⊆ C^{p−1} ⊕ C^{p+1}; vw = wv iff collinear [BDS82, 1.4–1.6]
│   ├── Quaternion.lean        Cl_{0,2} ≅ ℍ, Cl⁺_{0,2} ≅ ℂ, Cl_{0,3} ≅ ℍ × ℍ [BDS82, 1.7]
│   ├── QuaternionCorner.lean  ℍ = w Cl_{0,3}, w = (1 − e_N)/2: ρ, eᵢ ↦ i, j, k, and its inverse σ on the corner
│   ├── QuaternionMatrix.lean  Cl_{0,4} ≅ ℍ(2), conjugation ↦ conjugate transpose [DSS92, 0.5.2]
│   ├── QuaternionTensor.lean  ℍ ⊗ ℍ ≅ ℝ(4) by q ⊗ r ↦ (x ↦ qxr̄); ℂ ⊗ ℍ ≅ ℂ(2); ℂ ⊗ ℂ ≅ ²ℂ [DSS92, I.2.3]
│   ├── DimensionalReduction.lean  Cl_{0,4+n} ≅ Cl_{0,4} ⊗ Cl_{0,n}, periodicity mod 8 [DSS92, I.2.1.1, I.2.4.1]
│   ├── RealMatrix.lean        Cl_{0,6} ≅ ℝ(8), Cl_{0,8} ≅ ℝ(16) by Kronecker generators [DSS92, I.2.4]
│   ├── MatrixTable.lean       Cl_{0,5} ≅ ℂ(4), Cl_{0,7} ≅ ℝ(8) × ℝ(8): the column p = 0 [DSS92, I.2.4]
│   ├── ComplexClifford.lean   ℂ_{2m} ≅ ℂ(2^m), ℂ_{2m+1} ≅ ℂ(2^m)² [DSS92, I.3.5]
│   ├── ComplexSignature.lean  ℂ_{p,q} ≅ ℂ ⊗ Cl_{0,p+q}, the chirality operator θ² = 1 [DSS92, I.3.2]
│   ├── WeylSpinor.lean        Dirac and Weyl spinors, θ = i^m γ_N [DSS92, I.4.3]
│   ├── OddSpinor.lean         Pin(2m+1)- and Spin(2m+1)-spinors [DSS92, I.4.4.2]
│   ├── OddSpinorEquivalence.lean  S⁺ ≅ S_{2m} ≅ S⁻ for Spin(2m+1) [DSS92, I.4.4.2]
│   ├── FockSpace.lean         ℂ_{2m} ≅ End(Λ ℂ^m), the Fock space [DSS92, I.4.7]
│   ├── ComplexStructure.lean  J ↦ W_J maximal isotropic, W_{J₀} the vacuum's [DSS92, I.4.7.1]
│   ├── FockHermitian.lean     a†ⱼ, aⱼ adjoint; Pin(2m) unitary on Λ ℂ^m [DSS92, I.4.8]
│   ├── PureSpinor.lean        Pin(2m) keeps pure spinors pure [DSS92, I.4.9.2]
│   ├── Periodicity.lean       Cl_{0,8k+r} ≅ Cl_{0,r}(16ᵏ) [DSS92, I.2.4]
│   ├── SignatureClifford.lean ℝ_{p,q}: e_N², Corollaries 2.1.2–2.1.3, periodicity mod 8 [DSS92, I.2.1–I.2.4]
│   ├── SignatureMatrix.lean   ℝ_{1,0}, ℝ_{2,0}, ℝ_{1,1}, ℝ_{3,1}; ℝ_{p+1,q+1} ≅ ℝ_{p,q}(2) [DSS92, I.2.2]
│   ├── SignatureTable.lean    ℝ_{p,p+k} ≅ ℝ_{0,k}(2^p), ℝ_{p+k,p} ≅ ℝ_{k,0}(2^p) [DSS92, I.2.4]
│   ├── SignatureEven.lean     ℝ_{p,q} ≅ ℝ⁺_{p,q+1}, ℝ_{q,p} ≅ ℝ⁺_{p+1,q} [DSS92, I.1.7.2]
│   ├── SignatureCentre.lean   monomial basis and centre of ℝ_{p,q} [DSS92, I.1.3, I.1.8.1]
│   ├── SignatureSimple.lean   ℝ_{p,q} simple for n even, ℝ⁺_{p,q} for n odd [DSS92, I.1.9]
│   ├── SignatureSimpleOdd.lean    n odd: ℝ_{p,q} simple iff p − q ≡ 3 (mod 4) [DSS92, I.1.9.2 (2)]
│   ├── SignatureSplit.lean    p − q ≡ 1 (mod 4): ℝ_{p,q} ≅ ℝ⁺ × ℝ⁺ by (1 ± e_N)/2 [DSS92, I.1.9.2 (2)]
│   ├── SignatureLipschitz.lean    the kernel of the twisted action on ℝ_{p,q} is ℝ* [DSS92, I.1.10.1]
│   ├── SignatureSpin.lean     Pin(p,q) ↠ O(p,q), Spin(p,q) ↠ SO(p,q), kernel {±1} [DSS92, I.1.10]
│   ├── SignatureCartanDieudonne.lean Cartan–Dieudonné for ℝ^{p,q}, bound p + q [DSS92, I.1.10]
│   ├── SignatureSpinSwap.lean Spin(p,q) ≅ Spin(q,p) [DSS92, I.1.10.2]
│   ├── MajoranaSpinor.lean    real / quaternionic structures on S_{2m} by 2m mod 8 [DSS92, I.4.5.1]
│   ├── BivectorLie.lean       C² ≅ so(n) under the commutator [DSS92, I.1.10.4]
│   ├── InnerOuter.lean        u · a ∈ C^{r−1}, u ∧ a ∈ C^{r+1} for a ∈ C^r [DSS92, I.1.7.1]
│   ├── OuterProduct.lean      x ∧ y = (xy)_{p+q}; (−1)^{pq}; v₁ ∧ ⋯ ∧ v_k = 0 iff dependent [BDS82, 1.5]
│   ├── SignatureTransfer.lean ψ : Cl_{0,n} → ℝ_{n,0}, ψ(eⱼa) = eⱼψ(â) [BDKD06c, §2]
│   ├── SpaceGeometricAlgebra.lean ℝ_{3,0}, κ : Cl_{0,2} → ℝ⁺_{3,0}, 𝐠ⱼ ↦ e₃eⱼ [BDKD06c, §§2.2, 4]
│   ├── VectorAlgebraThree.lean    x ∧ y = −(x × y)e₁₂₃, x·(y∧z) = x × (y × z), plane projections [DSS92, 0.4.3]
│   └── SpinorForms/               spinor-valued differential forms, algebraically
│       ├── SpinorForms.lean       dx ∧ w, ∂_x ⌟ w, Lemma 1.7 [DSS92, IV.1]
│       ├── SpinorFormsLefschetz.lean  Lemmas 1.1, 1.3, 1.8 [DSS92, IV.1]
│       ├── SpinorFormsPrimitive.lean  primitive forms, the splitting [DSS92, IV.1, Thms 1.4, 1.6]
│       ├── SpinorFormsDecomposition.lean Theorem 1.4 for k ≤ m/2 [DSS92, IV.1]
│       ├── SpinorFormsDuality.lean    ⋆, Theorem 1.4 for (m − k)-forms, Theorem 1.6 [DSS92, IV.1]
│       ├── SpinorFormsDifferential.lean d, ∂_x on forms, d² = 0, Lemmas 2.3–2.4 [DSS92, IV.2]
│       ├── SpinorFormsPieces.lean ℰ^{k,j}, d^{(j)}, ∂_x^{(j)}, Theorems 2.5, 2.7 [DSS92, IV.2]
│       ├── SpinorFormsMonogenic.lean  ℰ^{k′} ⊕ ℰ^{k″}, monogenic forms, d M^k ⊆ M^{k+1} [DSS92, IV.3]
│       ├── SpinorFormsSurjective.lean Lemmas 4.1, 4.3, Theorems 4.2, 4.4 [DSS92, IV.4]
│       ├── SpinorFormsMiddle.lean Theorems 4.2, 4.4 in the middle degree of M̃ [DSS92, IV.4]
│       ├── SpinorFormsDimension.lean  Lemma 3.2, the dimensions of ℰ^{k,j} and ℰ^{k′} [DSS92, IV.3]
│       ├── SpinorFormsDimensionSplit.lean dim ℰ^{k′}, dim ℰ^{k″} in every degree [DSS92, IV.3]
│       ├── SpinorFormsComponents.lean Lemma 2.6, the components of d and ∂_x on ℰ^{k,j} [DSS92, IV.2]
│       └── SpinorFormsCauchy.lean Lemmas 5.2–5.3, Theorem 5.1: d(w ∧ v) = 0 for monogenic forms [DSS92, IV.5]
├── Discrete/                      discrete Clifford analysis on the grid ℤᵐ [BDeSSV09]
│   ├── ForwardBackward.lean       eⱼ^±, curvature vectors Bⱼ, the model form, Witt basis [§2]
│   ├── Dirac.lean                 ∂, ∂̌, (2.1), the oriented boundary ψ_B∂̌, discrete monogenicity [§§2–3]
│   ├── Cauchy.lean                Stokes, Cauchy's theorem, Cauchy–Pompeiu, Cauchy's integral formula [§4]
│   ├── FundamentalSolution.lean   G(ξ), G² = 4D_g, Ê = G/G², E∂̌ = δ for m ≥ 2 [§4]
│   ├── MetricTensor.lean          λ + μ = ½, ∂², the metric tensors M, M̃, det and rank [BDeSSV09b, §§2, 7]
│   ├── Polynomial.lean            discrete monogenic polynomials, the discrete Fischer decomposition [BDeSSV09b, §6]
│   └── CurvatureModel.lean        eⱼ^± = ½(eⱼ ± Bⱼ) in ℂ ⊗ Cl_{0,2m} for every umbrella [BDeSSV09b, §7]
├── Polynomial/
│   ├── Basic.lean
│   ├── Derivative.lean
│   ├── Dirac.lean
│   ├── DiracIterate.lean
│   ├── DiracTermination.lean
│   ├── Monogenic.lean
│   ├── Homogeneous.lean
│   ├── HomogeneousDirac.lean
│   ├── Position.lean
│   ├── PositionDirac.lean
│   ├── PositionPowerDirac.lean
│   ├── CliffordHermite.lean       H_s = (x − D)^s, closed form, D H_{s+1} = −C(s+1) H_s, H_{s,n,k} = H_{s,n+2k,0}
│   ├── CliffordGegenbauer.lean    C^α_{s+1} = D_α C^{α+1}_s, closed form, dimension shift, D C^α_{s+1}
│   ├── GegenbauerHermiteLimit.lean  (−1/√(2α))^s C^α_s(x/√(2α)) → H_s(x) as α → ∞
│   ├── GegenbauerHermiteExpansion.lean p(x)M = ∑ aⱼ C^α_j(M) = ∑ bⱼ H_j(M); ∂D_{α−1} − D_α∂ = 2α(n − 2Γ) [DSS92, III.1]
│   ├── Angular.lean
│   ├── AngularSpectrum.lean
│   ├── Polyaxial.lean             blocks x_S, ∂_S, Γ_S; (2.1); x_j x^e = ±x^{e+e_j}; Γ_j(x^σP) = (±k_j + σ_j(m_j−1))x^σP [DSS92, II.2]
│   ├── PolyaxialLaurent.lean      ∂ₓ ∑ G_σ(r²) x^σ P = ∑ B_τ(r²) x^τ P; B_τ = 0 ⇒ monogenic [DSS92, II.2.3.4, II.2.4]
│   ├── PolyaxialFischer.lean      polynomials = ⊕ r^{2i} x^σ M⁺_(k) [DSS92, Theorem 2.2.1]
│   ├── GeneralizedCK.lean         ∑ c_l x_S^l ∂_{x_T}^l g monogenic, unique [DSS92, Theorems 5.1.1, 5.1.3]
│   ├── MonogenicCriterion.lean
│   ├── LinearSubstitution.lean
│   ├── DiracSymbol.lean
│   ├── SpinAction.lean
│   ├── HomogeneousComponent.lean
│   ├── RadiusSquared.lean
│   ├── Laplacian.lean
│   ├── RadiusPower.lean
│   ├── HarmonicProjection.lean
│   ├── HarmonicSplitting.lean
│   ├── HarmonicDirectness.lean
│   ├── FischerHarmonic.lean
│   ├── FischerHarmonicUnique.lean
│   ├── FischerMonogenic.lean
│   ├── FischerFull.lean
│   ├── FischerPositionPower.lean
│   ├── FischerClassical.lean
│   ├── FischerClassicalUnique.lean
│   ├── Fischer.lean
│   ├── OperatorRelations.lean
│   ├── Projection.lean
│   ├── ProjectionFormula.lean
│   ├── ProjectionStructure.lean
│   ├── ProjectionFischer.lean
│   ├── FischerDirectSum.lean
│   ├── Almansi.lean
│   ├── PolymonogenicFischer.lean  P_d = ⨁_j x^{lj} (ker D^l)_{d−lj} [BCRS89, §3, (4)]
│   ├── PseudoMonogenicFischer.lean f = ∑ xʲp_j, D̃p_j = 0; ∑ x^{lt}v_t, D̃ˡv_t = 0; inverting Δ̃, D̃ [BCRS89, §4–§5]
│   ├── CliffordHStar.lean         Cl_{0,n} an H*-algebra; τ = 2ⁿ[·]₀ represents real functionals; θ(ā) = θ(a)ᵀ [BDS82, 1.11–1.15]
│   ├── CliffordMeasures.lean      sup_K |f|₀ ≍ ∑ sup_K |f_A|; ∫ f dμ, ∫ dμ f for μ = ∑ μ_B e_B; K_s [BDS82, 3.1–3.4]
│   ├── CliffordRieszRepresentation.lean ⟨T, f⟩ = ∫ f dμ, μ A-valued; signed real case [BDS82, 3.3–3.4]
│   ├── CliffordFunctionals.lean   A-linear T ↔ real functionals τ(e_A T(·)); Hahn–Banach for Cl_{0,n}-modules [BDS82, 2.8, 2.10]
│   ├── CliffordRightFunctionals.lean right Cl_{0,n}-linear T = 0 iff τ(T(·)) = 0 [DB78, Proposition 1.1]
│   ├── CliffordModuleDuals.lean   [P₁]–[P₃] ⇒ locally convex T₂; 𝓛(X, Y), X*; p_B(T) = sup |⟨T, f⟩|₀; X*_s < X*_b [BDS82, 2.3–2.7]
│   ├── QuadraticSpaceRealDual.lean V_{n,s}, vw + wv = 2(v|w); X′; T ∈ X* ⇔ τ_{e_A}T ∈ X′ [BDS82, 1.2, 2.6]
│   ├── CliffordHilbertModule.lean Hilbert Cl_{0,n}-modules: Riesz, projections, Bessel [BDS82, 7.4–7.13]
│   ├── CliffordL2Module.lean      L²(μ; Cl_{0,n}) a Hilbert Cl_{0,n}-module, (f, g) = ∫ f ḡ dμ [BDS82, 7.14]
│   ├── CliffordReproducingKernel.lean reproducing kernel iff bounded evaluations [DB78, Theorem 1.3]
│   ├── CliffordProjectionOperator.lean E^⊥, total sets, projection operators, ∑ ‖P_j f‖² ≤ ‖f‖² [BDS82, 7.7–7.13]
│   ├── HarmonicDimension.lean
│   ├── RightModule.lean
│   ├── RightDirac.lean
│   ├── RightFischerDirectSum.lean
│   ├── TwoSided.lean
│   ├── FischerInner.lean
│   ├── FischerRadialOrthogonal.lean
│   ├── FischerRadialDirectSum.lean
│   ├── FischerScalarPart.lean     [⟨f,f⟩]₀ = ∑_S ⟨f_S,f_S⟩, positive definite
│   ├── MonogenicProjectionExpansion.lean π_M = ∑ c_{j,k} xʲ∂ʲ, Theorems 1 and 1A [BDeSES08]
│   ├── ComplexCliffordInner.lean  (x, y) = [x̄ y]₀ = ∑_S conj(x_S) y_S on ℂ_n [DSS92, I.3.3.2]
│   ├── HarmonicScalarPart.lean    harmonic ⇒ scalar part of a monogenic, for n ≠ 1 (no source)
│   ├── MonomialBasis.lean
│   ├── HomogeneousBasis.lean
│   ├── HomogeneousDimension.lean
│   ├── MonogenicDimension.lean
│   ├── BasisConstruction.lean     dim M(m₁ + m₂, s) = ∑ dim M(m₁, k) dim M(m₂, ℓ); M⁺(2; ℓ) = z₁^ℓ Cl_{0,2} [DSS92, II.4]
│   ├── SeparatelyMonogenic.lean   M⁺_{(k,ℓ)} ⊆ M⁺(m; k+ℓ); S_{s,k,ℓ} f monogenic, s − k − ℓ ≤ 3 [DSS92, II.4]
│   ├── SeparatelyMonogenicJacobi.lean S_{s,k,ℓ} f ∈ M⁺(m; s) for every s ≥ k + ℓ, Jacobi P_n [DSS92, II.4]
│   └── DegreeOneBasis.lean
├── CK/
│   ├── Polynomial.lean
│   ├── Dirac.lean
│   ├── ConjugateDirac.lean
│   ├── ConjugateDiracExtension.lean f* = ∑_k (−1)ᵏ D̄[x₀^{2k+1}/(2k+1)! Δᵏ f] for polynomials [BDS82, 33.2]
│   ├── HarmonicScalarPart.lean    every harmonic polynomial is the scalar part of a CK-monogenic one
│   ├── ConjugatePotential.lean    conjugate harmonics and the generalized Cauchy–Riemann system
│   ├── RieszSystem.lean           monogenic paravectors = Riesz system; D̄ : H(k+1) ≅ paravector M⁺(k)
│   ├── ParavectorExtension.lean   the CK extension of real data is paravector-valued [BDS82, 14.9]
│   ├── RieszBasis.lean            {V_α : |α| = k} ∪ {∂₀V_β : |β| = k + 1} a basis; dim = K(n, k) + K(n, k + 1) [Del07]
│   ├── SolidHarmonicLift.lean     ∂₀: H_{k+1}(ℝ^{n+1}) ↠ H_k(ℝ^{n+1}), kernel H_{k+1}(ℝⁿ); lifts ∪ spatial basis [Del07, §2]
│   ├── RieszPotential.lean        potentials −(α_l + 1)⁻¹[V_{α+e_l}]_l and [V_β]₀; a coordinate basis of H_{k+1} [Del07]
│   ├── HomogeneousHarmonicPotential.lean the Fischer correction; homogeneous conjugate harmonics [BD03, §4]
│   ├── RieszPotentialClosedForm.lean H̃_α = ∑ x₀^{2l+1}/(2l+1)! (−Δₓ)ˡ x^α, u_α, v_α [Del07, (3.4)–(3.6)]
│   ├── QuaternionicFueterBasis.lean   {F^l} ∪ {F^l e₀ + F^{l−1} e₁} a basis of M⁺(ℝ³; paravectors; k) [Del07, Remark 6]
│   ├── ScalarMul.lean
│   ├── Series.lean
│   ├── FiniteSeries.lean
│   ├── Boundary.lean
│   ├── Extension.lean
│   ├── TimeCoefficient.lean
│   ├── CoefficientDirac.lean
│   ├── Uniqueness.lean
│   ├── Equivalence.lean
│   ├── LinearEquivalence.lean
│   ├── Basis.lean
│   ├── Homogeneous.lean
│   ├── HomogeneousExtension.lean
│   ├── HomogeneousEquivalence.lean
│   ├── HomogeneousBasis.lean
│   ├── HomogeneousDimension.lean
│   ├── Fueter.lean
│   ├── FueterBasis.lean
│   ├── FueterMonomial.lean
│   ├── Product.lean
│   ├── ProductExpansion.lean
│   ├── ProductLeibniz.lean
│   ├── Primitive.lean
│   ├── Algebra.lean
│   ├── RepeatedProduct.lean
│   ├── Symmetrized.lean
│   ├── SymmetrizedGeneral.lean
│   ├── RightModule.lean
│   ├── RightEquivalence.lean
│   ├── FueterExpansion.lean
│   ├── FueterRightBasis.lean
│   ├── FueterClassical.lean
│   ├── FueterRearrangement.lean (1/k!) ∑ over distinct rearrangements = CK(x^α)/α! [Del07, p. 1055]
│   ├── GeneratingFunction.lean
│   ├── PlaneWave.lean             the directional Fueter powers span the CK-monogenics [Som88]
│   ├── PositionPowerExtension.lean   CK(x^s P_k) in series form; ⨁_s CK(x^s M_{d−s})
│   ├── Gegenbauer.lean            CK(x^s P_k) through Gegenbauer polynomials
│   ├── GegenbauerClassical.lean   its explicit sum is the C_s^μ of ClassicalAnalysis/Gegenbauer/Basic.lean
│   ├── FueterSce.lean             Δ^m (x₀ + x)^k is monogenic for n = 2m + 1
│   ├── Sommen.lean                Δ^{k+m} [(x₀ + x)^j P_k] is monogenic for n = 2m + 1
│   ├── ConjugateHarmonic.lean     paravector-valued conjugate harmonics; D is onto
│   └── UniqueInverses.lean        the unique inverses of D in x P and of Δ in |x|² P [BCRS89, §5]
├── IndependentProofs/             second proofs of theorems proved above; nothing imports them
│   ├── FueterSceFromSmooth.lean   polynomial Fueter–Sce and Sommen, from the smooth theorems
│   ├── GegenbauerValueAtOne.lean  C_k^μ(1) = (2μ)_k/k!, from the generating function
│   └── Polarization/              the second and third proofs of DS(l)=0
│       ├── FueterPowerSum.lean
│       ├── InclusionExclusion.lean
│       ├── Monogenicity.lean
│       ├── FueterPairPrelude.lean
│       ├── FueterPairContexts.lean
│       ├── FueterContextSwapMembership.lean
│       ├── FueterContextMultiplicity.lean
│       ├── FueterContextRelabel.lean
│       ├── FueterPermutationReindex.lean
│       └── DiracExpansion.lean
├── Examples/
│   ├── Dimension.lean
│   ├── Fueter.lean
│   ├── ScalarFischer.lean
│   ├── DiracSquare.lean
│   ├── AmbientProduct.lean
│   ├── CliffordFischer.lean
│   ├── MonomialProduct.lean
│   ├── Angular.lean
│   ├── ConjugateDirac.lean
│   ├── NonVanishing.lean
│   ├── RightDirac.lean
│   ├── TwoSided.lean
│   ├── FueterSce.lean
│   ├── Sommen.lean
│   ├── CliffordHermite.lean
│   ├── HermiteNorm.lean
│   ├── CliffordGegenbauer.lean
│   └── HilbertModule.lean
├── Literature/                   each source's numbered results as it states them; nothing imports them
│   ├── Brackx1976KMonogenic.lean  [Bra76a] Theorems 2.1, 2.2, 4.1, 5.1, 6.1, 7.1, Corollary 2.2, §3 (ii)–(iii)
│   ├── Brackx1976NonKMonogenicPoints.lean [Bra76b] Theorems 1.7–3.3, 5.1–5.2, 6.1, 7.1–7.3, Definitions 4.1–7.1
│   ├── Brackx1978BehaviourAtInfinity.lean [Bra78] Theorems 1.1–2.3, 4.1, Definitions 2.1–4.1, Examples (i)–(iv)
│   ├── Brackx1978SeminormedDifferentiability.lean [Bra78s] §§1–4
│   ├── Brackx1979QuaternionExponential.lean [Bra79] Theorems 1–4, Definitions 3–4, Properties 1–4
│   ├── BrackxIntegralForms.lean   [BraMor] Propositions 1.1–3.2, 4.1, Theorems 3.1–3.2, 4.1, Definitions 2.1, 4.2
│   ├── DelangheBrackx1979RegularAtInfinity.lean [DB79] Propositions 1.1, 3.1–3.2, Definitions 3.1–3.2, (3.1)–(3.2), Theorems 4.1–4.2
│   ├── BrackxQuaternionHilbertModule.lean [BraHM] §3, Theorem 4.1, Corollary 4.2, Lemmas 5.1–5.2, Theorems 5.1–5.2
│   ├── Brackx1974QuaternionHilbertSpaces.lean [Bra74] Lemmas 2.1–2.2, 3.1, 4.1, 4.2, 4.5, Definition 4.3
│   ├── DelangheBrackx1978HilbertModules.lean [DB78] Propositions 1.1–1.6, 2.1–2.2, 3.1, Theorems 1.1–1.3, 2.1, 2.2 (i), 3.1–3.4
│   ├── BrackxPincket1982NewtonianPotential.lean [BP82] 2.1–2.2, Theorem 4.1, Properties 1, 3, Lemma 4.15, 5.1
│   ├── BrackxPincket1985HartogsTheorems.lean [BP84] Definition 1.1, Lemmas 2.1, 3.1–3.2, Theorems 2.2, 2.4, 2.6, 2.12, 3.3, Corollaries 2.5, 2.7, Proposition 2.11, 3.2
│   ├── BrackxPincket1986BiregularSeries.lean [BP86] §1, Definition 1.1, Proposition 2.1, Corollaries 2.2–2.3, Theorems 3.1, 4.1, §4 Remark (ii), Proposition 4.2
│   ├── BrackxEtAl1984CauchyKowalewski.lean [BDS84] §§2–3, Theorems 1–3, 6, Propositions 1–2, the CK product, §§7–8
│   ├── BrackxPincket1984BochnerMartinelli.lean [BPbm] Propositions 2.1, 3.2–3.3, Theorems 2.3, 3.1
│   ├── BrackxPincket1985BiregularDomains.lean [BPdom] Propositions 2.6 (i), (iii)–(v), 3.3–3.4, Remarks 3.2, 3.6
│   ├── BrackxPincket1986BiregularSpecialTopics.lean [BPst] §§4–5
│   ├── BrackxEtAl1987GeneralizedInverses.lean [BDH] 3.2
│   ├── BrackxVanAcker1989HardySpaces.lean [BVA89] Lemma 3.1, Theorem 3.5
│   ├── BrackxVanAcker1993ConjugatePoisson.lean [BVA93] §§2–4, 6, 8
│   ├── BrackxEtAl1994BergmanKernels.lean [BSVA] Theorems 1.1–1.3, 2.1, 3.1
│   ├── BrackxVanAcker1993BoundaryValues.lean [BVAbv] §1, 2.1–2.2, 2.3 (i)–(ii)
│   ├── BrackxEtAl1993ReproducingKernelsSphere.lean [BDSVA] §§2–5
│   ├── BrackxEtAl2003ConvolutionOperators.lean [BDS03] §§1–6
│   ├── BrackxDelanghe2003HarmonicPotentialFields.lean [BD03] §§1–4 and the Corrigendum
│   ├── BrackxEtAl2018MasslessSpinOne.lean [BDeSKS18] §§2–6
│   ├── BrackxDeSchepper2004FourierDistributions.lean [BDeS04b] §§3–6
│   ├── BrackxDeSchepper2005HilbertDirac.lean [BDeS05] §§2–6
│   ├── BrackxEtAl2005MultivectorSphericalMonogenics.lean [BDKD05] §§2–9
│   ├── BrackxEtAl2004ComplexDiracPowers.lean [BDKDE04] §§3–6, [BDKDE04b] §§3–7
│   ├── BrackxEtAl2006FourierSpectra.lean [BDKD06] §§2–5
│   ├── BrackxDeSchepper2004ConvolutionKernels.lean [BDeS04c] §§1–4, [BDeS04cb] §§1–5
│   ├── BrackxEtAl2006SpecificFamily.lean [BDKD06b] §§1–4
│   ├── BrackxEtAl2011FamilyRelations.lean [BDKDE11] §§1–4
│   ├── BrackxEtAl2006CalculusScheme.lean [BDKDE06] §§2–8
│   ├── BrackxEtAl2005HilbertConjugateHarmonic.lean [BDKDE05] §§1–2, [BDKDE05b] §§1–6
│   ├── BrackxEtAl2005GeneralizedHilbertTransforms.lean [BDKD05b] §§1–3, [BDKD05bb] §§1–5
│   ├── BrackxEtAl2006Generalized2DHilbertTransforms.lean [BDKD06c] §§1–5
│   ├── BrackxEtAl2007HilbertRadon.lean [BDKD07] §§1–6
│   ├── BrackxEtAl2004SphericalMeans.lean [BDS04] §§1–11
│   ├── BrackxDeSchepper2004ConjugateHarmonicSpherical.lean [BDeS04] Lemma 1, §3, Example 3
│   ├── BrackxEtAl2005CliffordOrthogonalPolynomials.lean [BDeSS05] §§2–6
│   ├── BrackxEtAl2005CliffordFourierTransform.lean [BDeSS05b] §§2–5
│   ├── BrackxEtAl2005DifferentialForms.lean [BDS05] §§1–7
│   ├── BrackxEtAl2006TwoDimensionalCliffordFourier.lean [BDeSS06] §§2–7
│   ├── BrackxEtAl2006CliffordHermiteMonogenicOperators.lean [BDeSS06b] §§1–5
│   ├── BrackxEtAl2006CliffordHermitePolynomialFramework.lean [BDeSS06c] §§1–5
│   ├── BrackxEtAl2003HermiteTransform.lean [BDeSS03] §§2–9
│   ├── BrackxEtAlQuaternionHermiteTransform.lean [BDeSSqh] §§2–7
│   ├── BrackxEtAl2010CliffordFourierKernel.lean [BDeSS10] §§2–6
│   ├── BrackxEtAl2010CylindricalFourier.lean [BDeSS10b] §§2–5

│   ├── BrackxDeSchepper2009HilbertTransformSphere.lean [BDeS09] (3.2)–(3.4), Theorem 4.1, Lemmas 4.2–4.3, Proposition 4.4, §§4–7
│   ├── BrackxEtAl2006NewHilbertTransformSphere.lean [BDeSE06] §§1–5
│   ├── BrackxDeSchepper2008HilbertTransformHypersurface.lean [BDeS08] §§2–9
│   ├── BrackxEtAl2008MonogenicProjections.lean [BDeSES08] pp. 1–4
│   ├── BrackxEtAl2008CylindricalFourierSpectrum.lean [BDeSS08] pp. 1–4
│   ├── BrackxEtAl2007MetricHilbertTransform.lean [BDKD07b] §§2–5
│   ├── BrackxEtAl2009DiscreteFunctionTheory.lean [BDeSSV09] §§1–4
│   ├── BrackxEtAl2009DiscreteOverview.lean [BDeSSV09b] §§1–7
│   ├── BrackxEtAl2017RadialDerivativeDelta.lean [BSV17] §3: Propositions 1–2, 3 (i), Corollaries 1–2, read relationally
│   ├── BrackxEtAl1982CliffordAnalysis.lean [BDS82], a selection, in its own terms
│   ├── DelangheEtAl1992SpinorValuedFunctions.lean [DSS92], a selection, in its own terms
│   ├── Brackx2019RadialAngularDerivatives.lean [Bra19] §3 as the paper states it
│   ├── DeMartinoEtAl2023FueterSceQian.lean [DDG23] (1.1), Theorems 2.4–6.7, Fueter–Sce–Qian and GCK
│   ├── BrackxEtAl2006DistributionsOverview.lean [BDKS05] Fp x₊^μ, Propositions 1.1, 3.3, 3.4, 4.2, Theorem 5.1
│   ├── Brackx2024SignumTransforms.lean [Bra24b] signumdistributions, Fourier symbols, Definition 3, Example 9, Proposition 8
│   ├── Sommen1988PlaneWaves.lean      [Som88] plane-wave powers, Propositions 2 and 4, Theorems 1–3, Lemma 2, Corollary 1
│   ├── Fischer1918Differentiationsprozesse.lean [Fis18]'s Einleitung: normalized representation, (1), Spaltungssatz
│   ├── BrackxEtAl1989HarmonicMonogenicDecomposition.lean [BCRS89]'s harmonic and monogenic decompositions
│   ├── BrackxEtAl2010FischerDecompositions.lean [BDS10]'s Euclidean Fischer decompositions and counts
│   ├── Delanghe2007RieszSystem.lean   [Del07]'s Riesz-system bases and potentials
│   ├── BrackxEtAl2002ConjugateHarmonic.lean [BDS02] §2, Theorem 1 (i)–(iii), Corollary 1: conjugate harmonics through (7)
│   ├── MalonekRen2002Almansi.lean [MR02] Almansi, (6)–(10), Theorem 2.1 and (4), Lemmas 3.1–3.3, (14)–(15), Theorem 4.1
│   └── Sommen2000FueterTheorem.lean [Som00] Theorem 1: Δ^{k+(m−1)/2}[f(x₀ + x)Pₖ] monogenic, f holomorphic
├── Scalar/
│   ├── Fischer.lean
│   ├── FischerDirectSum.lean
│   ├── FischerInner.lean
│   ├── FischerOrthogonal.lean
│   ├── FischerOperator.lean
│   ├── FischerTheorem.lean
│   ├── IsobaricFischer.lean       ℝ[x] = f ℝ[x] ⊕ ker f(∂) for isobaric f, positive weights; (46), (47), Satz 16 isobaric [Fis18, §§5–6]
│   ├── PseudoHarmonicFischer.lean f_k = ∑ (r̃²)^i h̃_{k−2i}, Δ̃h̃ = 0, unique; x² = r̃², D̃² = Δ̃ [BCRS89, §4]
│   ├── FischerPolar.lean          ⟨f(x; ∂)F, G⟩ = ⟨F, fᵀ(x; ∂)G⟩ for polar processes [Fis18, Satz 23]
│   ├── FischerKernel.lean         (AF)(p) = ⟨A(p; ·), F⟩; Sätze 26–31; unique kernel over a Schar; unit kernel [Fis18, §10]
│   ├── FischerTwoRowRank.lean     rank A = least ρ in ∑ QₖPₖ = dim of either Schar; over given Scharen [Fis18, §9]
│   ├── FischerKernelGram.lean     α ⇔ β ⇔ γ; (K∘A) the kernel of KA; unit kernel = −(1/Δ)·bordered Gram det [Fis18, §10]
│   ├── FischerTwoRowDet.lean      rank A = least ρ with (ρ+1)-rowed |A(ξ^(α); x^(β))| = 0 [Fis18, §9]
│   ├── FischerRelations.lean      A(F) = (N), B(G) = (M); F = M + Φ, AΦ = 0, uniquely [Fis18, §11 I]
│   ├── FischerIsobaricRelations.lean N = AF ⇔ N of weight s, Θᵢ(∂)N = 0; p(R), p(S) [Fis18, §11]
│   ├── FischerIsobaricPolar.lean  f(x; ∂) isobaric iff f(y; z); Satz 25; rank x-Schar = rank ξ-Schar; BG = G*(f(x)) [Fis18, §8–§11]
│   ├── FischerPolarUnique.lean    f(x; ∂) = 0 ⇒ f = 0 (Satz 21); Satz 22; (Π₂Π₁)' = Π₁'Π₂'; F(ξ) = ⟨F, ω(ξ; ·)⟩ [Fis18, §7 I]
│   ├── FischerPolarProduct.lean   (59)–(60); f(x; ∂) g(x; ∂) ≠ 0 for f, g ≠ 0 [Fis18, §7]
│   ├── FischerPolarSystems.lean   reciprocal pairs; Satz 18, 24; (61)–(64); §8 III [Fis18, §3, §7 III, §8 III]
│   ├── FischerBijection.lean      G ↦ f(∂)(f_min G) bijective on ℝ[x], every f ≠ 0 [Fis18, (50)]
│   ├── FischerProjection.lean     M = (a₁R + ⋯ + a_rRʳ)(M + Φ), R = ∑ fᵢ fᵢ(∂), forms and isobaric forms [Fis18, (48)–(49)]
│   ├── HarmonicDimension.lean
│   ├── HarmonicBasis.lean
│   ├── Almansi.lean
│   ├── LaplacianSurjective.lean   Δ is onto on real polynomials, n ≥ 1
│   ├── PlaneHarmonic.lean         {Re zᵏ, Im zᵏ} a basis of H(ℝ²; k), k ≥ 1 [Del07, Remark 1]
│   └── HeckeFourier.lean          𝓕[H e^{−π|x|²}] = (−i)ᵖ H e^{−π|ξ|²}; 𝓕[|x|^{−a} H] on p < a < d + p [BDKD06, §4]
├── Distribution/
│   ├── Basic.lean
│   ├── Families.lean              CliffordDistribution n ≅ ∏_B 𝓓′(ℝⁿ, ℝ); [BDS82, 2.13] on Cl_{0,n} ⊗ Y
│   ├── Dirac.lean
│   ├── RightDirac.lean
│   ├── FundamentalSolution.lean   E = −x/(σ(S^{n−1})|x|ⁿ) is locally integrable; DE = ED = δ, n ≥ 1
│   ├── Signum.lean                signumdistributions: D ≃ Ω = ωD, T^∨ = ωT, uniqueness [Bra19, §3]
│   ├── SignumTestConverse.lean V → D(ℝ^m): even φ(r, ω) with homogeneous jets is φ(rω) [Bra19, Lemma 1]
│   └── RadialDeltaRelations.lean  (∂_r²)δ, (r⁻¹∂_r)δ and their iterates as the unique solutions of [BSV17, §3]'s relations
├── Smooth/
│   ├── PlaneDirac.lean      the Dirac operator and Laplacian of ℝ_{2,0}, the transfer on the basis
│   ├── NormalConjugatedDirac.lean ∂* = N∂N: ∂F = 0 ⇔ ∂*(NF) = 0, (∂*)²F = NΔ(NF) [BDeS08, §9]
│   ├── QuaternionCornerCoordinates.lean ℍ ⊂ Cl_{0,3} in coordinates: σ and ρ as continuous linear maps
│   ├── Basic.lean
│   ├── Derivative.lean
│   ├── PolynomialRealization.lean
│   ├── CliffordGegenbauerHermiteLimit.lean Gegenbauer → Hermite locally uniformly [DSS92, III.1.2.4]
│   ├── Dirac.lean
│   ├── FDeriv.lean
│   ├── Laplacian.lean
│   ├── BasisIndependence.lean
│   ├── Local.lean
│   ├── RightDirac.lean
│   ├── TwoSided.lean
│   ├── Position.lean
│   ├── CauchyKernel.lean
│   ├── LinearSubstitution.lean
│   ├── PermutationSubstitution.lean coordinate permutations keep monogenicity [DSS92, II.1.12.2]
│   ├── Inversion.lean
│   ├── SphereReflection.lean
│   ├── Rodrigues.lean         D(e^{−|x|²/2} f) = e^{−|x|²/2}(D − x) f; Rodrigues' formula
│   ├── HermiteOrthogonality.lean  Gaussian inner product, ⟨D₊f, g⟩ = ⟨f, Dg⟩, orthogonality of H_s(M_k)
│   ├── ComplexCliffordCoordinates.lean ℂ_m = ℂ ⊗ ℝ_{0,m} in coordinates, left and right multiplications
│   ├── ComplexCliffordProduct.lean the product and the conjugation λ† of ℂ_m, (λ, μ) = [λ†μ]₀
│   ├── ZonalMonogenic.lean    Z_k, Z_{k,s}; (1/k!)⟨u, x⟩ᵏ = ∑ uˢZ_{k,s}xˢ, m ≥ 3 [BDeSS03, §5]
│   ├── GaussianDifferentialOperators.lean p(∂) on the Gaussian; Hobson S(∂)V = (−1)ᵏSV [BDeSS03, §5]
│   ├── MultivectorDirac.lean  ∂⁺, ∂⁻, system (I), forms ≅ multivector functions, F ↦ F e_M [BDS05, §§2, 4]
│   ├── GaussianDensity.lean   polynomials are dense in L²(ℝⁿ; e^{−|x|²/2} dx)
│   ├── Euler.lean             E, DX + XD = −2E − n, [E,D] = −D, Euler's identity, Γ
│   ├── SeparatelyMonogenic.lean   g separately monogenic iff I^σ g holomorphic in z^σ; I^σ = Φ^σ Φ̄^σ [DSS92, II.3.5]
│   ├── SeparatelyMonogenicPlanar.lean ∏ z_j^{γ_j} C separately monogenic; polar identities [DSS92, II.3.4.2]
│   ├── ScalarHarmonic.lean    scalarLaplacian = mathlib's Laplacian; harmonic polynomials are harmonic
│   ├── SolidHarmonicPolynomial.lean solid harmonics are harmonic polynomials; subordination limits [BDKD05bb, §5.2]
│   └── SpinorForms/               smooth spinor-valued forms
│       ├── SpinorFormsSmooth.lean smooth forms on ℝ^m, d² = 0 [DSS92, IV.2]
│       ├── SpinorFormsLocal.lean  forms on Ω; the complex of monogenic forms [DSS92, IV.2–IV.4]
│       └── SpinorFormsDegreeZero.lean degree 0: closed monogenic 0-forms are constants [DSS92, IV.4]
├── Spherical/
│   ├── CliffordFourierTransform.lean 𝓕_{𝓗^±} = exp(−iπ/2 𝓗^±), (5), (6), Propositions 2–4 [BDeSS05b, §§3–5]
│   ├── HermiteTransformBenchmarkClifford.lean the benchmark coefficients with Clifford vectors [BDeSS03, §9]
│   ├── Restriction.lean
│   ├── Harmonics.lean
│   ├── HomogeneousMonogenic.lean  homogeneous monogenic of degree k on ℝⁿ ∖ {0} is in M⁺(k)
│   ├── OuterMonogenic.lean    M⁻(k) = I* M⁺(k) for n ≥ 2; dim M⁻(k)
│   ├── SphericalTransform.lean    s f = (I* f)‾: left monogenic in B(0, R) ⇒ right monogenic in |u| > 1/R [BDS82, 13]
│   ├── DiracSpherical.lean    D = ω(∂_r + Γ/r) off the origin [BDS82, 8.7]
│   ├── CauchyKernelSingularity.lean  E(x − a), |a| = 1: monogenic in B(0, 1), not in L² there [BDS82, 24.9]
│   ├── Polar.lean             surface measure of S^{n−1}, its area; polar integration on ℝⁿ
│   ├── SphereLebesguePoint.lean almost every point of S^{m−1} is a Lebesgue point [BVA89, Theorem 2.7]
│   ├── SphereIntegral.lean    Clifford-valued ∫ dσ, the L²(σ) pairings, Gaussian-to-sphere bridge
│   ├── RadialIntegrability.lean   radial integrability on balls; |x|^s locally integrable, s > −n
│   ├── RadialPowerResidues.lean   ρ^α: continuation, residues, odd poles removable [DSS92, III.5.2]
│   ├── SphereIntegralRadialTaylor.lean M^{(d)}(0) = ∫ D^dφ(0)(ω^d); residues at every pole [DSS92, III.5.2]
│   ├── SphereIntegralRadialCoordTaylor.lean ∫ωⱼφ(rω)dσ odd, coefficients ∂ⱼΔˡφ(0)/C(l+1) [BDKS05, Prop. 3.3 (ii)]
│   ├── FinitePartRadial.lean  T_s = Fp r^s, U_s = ω Fp r^s via spherical means; |y|^s, ω|y|^s for s > −m; Fp = continuation [BDKS05, §4]
│   ├── FinitePartRadialDirac.lean ∂T_s = s U_{s−1}, ∂U_s = −(s+m−1) T_{s−1}; ∂U_{1−m} = −a_m δ, ΔT_{2−m} = (2−m)a_m δ [BDKS05, Prop. 4.1]
│   ├── FinitePartRadialPrincipalValue.lean U_{−m} = Pv ω/r^m [BDKS05, Example 4.5]
│   ├── FinitePartResidue.lean residues of Fp x₊^μ at μ = −n; Fp x₊^μ/Γ(μ+1) → δ^{(n−1)} [BDKS05, §1]
│   ├── RadialDelta.lean       (∂_r²)δ = ½(m+1)Δδ, (r⁻¹∂_r)δ = −½Δδ, (ω∂_r)δ = ∂δ as division problems [BSV17, §3]
│   ├── RadialPowerResidueLaplacian.lean Res(ρ^α, −m − 2) = (σ/(2m)) Δφ(0) [DSS92, (5.8)]
│   ├── SphereMomentsFactorial.lean even sphere moments in factorial form, a recursion [DSS92, (5.8)]
│   ├── GaussianMultilinearMoments.lean ∫_S A(ω^{2j}) = σ(2j)!Γ(m/2)/(4^j j!Γ(m/2+j)) tr^j A [DSS92, (5.8)]
│   ├── RadialPowerResidueLaplacianIterate.lean (5.8) for all j, Res = c_j Δ^jφ(0) [DSS92, III.5.2]
│   ├── HessianTraceCoordMul.lean  Δ^{j+1}(y_kφ) = y_kΔ^{j+1}φ + 2(j+1)∂_kΔ^jφ [DSS92, (5.12)]
│   ├── Completeness.lean      spherical harmonics and monogenics dense in C(S^{n−1}) and L²(σ)
│   ├── Orthogonality.lean     L²(S^{n−1})-orthogonality of spherical monogenics and harmonics
│   ├── JacobiFactorOrthogonality.lean M^{(i,j)}_{k,ℓ} ⊥ M^{(i',j')}_{k,ℓ} on S^{a+b−1} [DSS92, Theorem 4.5]
│   ├── GeneralizedTaylor.lean f = ∑ GCK(g_k) uniquely, generalized Taylor series [DSS92, Theorem 5.2.2]
│   ├── LaplaceBeltrami.lean   Δ_S = |x|²Δ − E(E + n − 2) = ((n − 2) − Γ)Γ; −k(k + n − 2) on H_k
│   ├── LaplaceBeltramiSphere.lean Δ_S on restricted polynomials: eigenspaces H_k|_S, symmetric
│   ├── SphericalDirac.lean    Γ on restricted polynomials: Δ_S = ((n − 2) − Γ)Γ, eigenvalues on M_k|_S
│   ├── LaplaceBeltramiL2.lean Δ_S on L²(σ): self-adjoint, the closure of Δ_S on restricted polynomials
│   ├── SphericalDiracL2.lean  Γ on L²(σ; Cl_{0,n}): self-adjoint, the closure of Γ on restricted polynomials
│   ├── SphereAngularSymmetry.lean   Γ symmetric on smooth functions; Γ[g] = [Γg] in L² [DSS92, II.1.12]
│   ├── SphericalDiracSpectrum.lean σ_p(Γ) = {−k, k + n − 1}; p(Γ) self-adjoint, σ_p(p(Γ)) = p(σ_p(Γ)) [DSS92, II.1.3]
│   ├── SphericalDiracSpectralFamily.lean the spectral family (U_λ) of Γ [DSS92, II.1.3]
│   ├── SphericalDiracFunctionalCalculus.lean φ(Γ) self-adjoint, ⟪φ(Γ) f, f⟫ = ∫ φ dμ_f [DSS92, II.1.3]
│   ├── Casimir.lean           C_B(H) = ∑ L_ij² = Δ_S, C_B(L) = Δ_S + Γ − n(n − 1)/8; self-adjoint on L²
│   ├── HermiteCompleteness.lean   L²(ℝⁿ; e^{−|x|²/2}; Cl_{0,n}) = ⨁̂ H_s(M_k): the Clifford–Hermite polynomials are complete
│   ├── KustaanheimoStiefel.lean   T(q) = q k q̄ and the Hopf fibration S³ → S² [DSS92, 0.4.4]
│   ├── InvariantPolynomial.lean   the O(n)-invariant real polynomials are ℝ[|x|²] [BDS10, §3]
│   ├── UnitaryInvariantPolynomial.lean the U(n)-invariant real polynomials are ℝ[|x|²] [BDS10, §3]
│   ├── BallDivergence.lean    the divergence theorem on balls and annuli, by differentiating in the radius
│   ├── HilbertSum.lean        Parseval; L²(S^{n−1}; Cl_{0,n}) = ⨁̂ (M_k ⊕ ω M_{k−1}); I* on S^{n−1}
│   ├── SurfaceFischer.lean    H_{k+1}|_S = M⁺(k+1)|_S ⊕ M⁻(k)|_S [BDS82, 28.8]
│   ├── Zonal.lean             zonal harmonics Z_k(ω, η); the addition theorem with C_k^{(n−2)/2}
│   ├── MonogenicKernel.lean   the reproducing kernel K_k = ((k + n − 2) − Γ)Z_k/(2k + n − 2) of M_k
│   ├── Poisson.lean           ∑ r^k Z_k = (1 − r²)/(σ |rω − η|ⁿ); the Poisson integral of harmonic h
│   ├── Irreducibility.lean    H_k is an irreducible representation of O(n), n ≥ 2
│   ├── MonogenicIrreducibility.lean H_k irreducible under SO(n); M_k generated by ((k+n−2) − Γ)h [BDS10, §4]
│   ├── HarmonicPolynomialIrreducibility.lean H_k ⊆ ℝ[x] irreducible under O(n), every n [BDS10, (4)]
│   ├── HarmonicPolynomialInequivalence.lean H_k ≇ H_l under O(n), k ≠ l, through L_{ij} and Δ_S [BDS10, (4)]
│   ├── MonogenicInvariantSubmodule.lean p₊M_k invariant for n ≡ 0 mod 4; Schur for H_k under SO(n); M₀ for odd n
│   ├── MonogenicEquivariant.lean  P_k : H_k → M_k equivariant; equivariant maps = Ψ_{a+be_N} in [·]_∅, [·]_N [BDS10, §4]
│   ├── MonogenicCommutant.lean    equivariant maps H_k → M_k = Ψ_{a+be_N}; commutant of M_k = a + be_N [BDS10, §4]
│   ├── MonogenicInvariantClassification.lean invariant right submodules of M_k: 0, M_k, p± M_k [BDS10, §4]
│   ├── Moments.lean           ∫ ω^α dσ; mean-value property on S^{n−1}; Pizzetti's formula
│   ├── MeanValue.lean         mean-value property at any centre and over Euclidean balls
│   ├── ZonalCircle.lean       n = 2: the zonal harmonic T_k(⟨ω, ξ⟩) and its uniqueness
│   ├── Dirichlet.lean         the Dirichlet problem for harmonic polynomials; maximum principle
│   ├── FunkHecke.lean         the Funk–Hecke formula; the pushforward of σ under ω ↦ ⟨ω, η⟩
│   ├── FunkHeckeContinuous.lean   that pushforward as a measure; one-variable λ_k(F) for continuous F
│   ├── PlaneWaveIntegral.lean R(x) = ∫ ⟨x, ω⟩^d Q(ω) dσ(ω) for homogeneous R
│   ├── MonogenicFunkHecke.lean    Funk–Hecke for M_k and ω M_k: λ_k(F) M(η), λ_{k+1}(F) η M(η)
│   ├── FunkHeckeL2.lean        the Funk–Hecke operator on L², T_F = φ(Γ) [DSS92, III.4.1]
│   ├── FunkHeckeSpace.lean     the Funk–Hecke theorem in space, P_{k,m} [BDeSS10b, Theorem 1]
│   ├── TubeDivergence.lean    the divergence theorem on tubes [c, d] × B_ρ [DSS92, II.5.4]
│   ├── SupBound.lean          |Y(ω)| ≤ √(dim H_k / σ) ‖Y‖ for spherical harmonics and monogenics
│   ├── HilbertSumActions.lean Spin, O(n) unitary on L²(σ; Cl_{0,n}); Clifford Parseval; P(k) via Γ
│   ├── OmegaMultiplication.lean   Ω f = ω f unitary on L²(σ; Cl_{0,n}), Ω² = −1; Q(k) = −Ω P(k) Ω
│   ├── HilbertRiesz.lean      L² = M² ⊕ M_{0,2}; H = Π₋ − Π₊, H² = 1, unitary, H Ω = −Ω H
│   ├── HilbertRieszCasimir.lean   √(((n − 2)/2)² − Δ_S) = H (Γ − (n − 2)/2), and for Δ_S + Γ
│   ├── Antipodal.lean         A f(ω) = f(−ω), I = −Ω A: A² = I² = 1, Q(k) = I P(k) I
│   ├── ProjectionKernel.lean  P(k) f = ∫ K_k(·, η) f(η) dσ(η), Q(k) f = −ω ∫ K_k(·, η) η f(η) dσ(η) on L²
│   ├── ProjectionKernelPlane.lean K_{k+1} through U_k in the plane, P(k), Q(k) for n ≥ 2, P(0) the mean [BDeSE06, §4]
│   ├── CauchyKernel.lean      ∑ rᵏ K_k(ω, η) = (1 + rωη)/(σ|rω − η|ⁿ); P(rω) = ∫ (1 + rωη) P(η)/(σ|rω − η|ⁿ) dσ
│   ├── MonogenicBasisKernel.lean the kernel of M_k from an orthonormal basis, every dimension
│   ├── CauchyHua.lean         the reproducing property of K₊; Step 4 as printed fails [BDSVA, §§3–4]
│   ├── LieSphereMonogenic.lean Definition 4.1 and Theorem 4.1 [BDSVA, §4]
│   ├── FinitePartRadialPseudofunction.lean Σ⁰, Σ¹; ∂T_λ, ∂U_λ for every real λ; §6 [BDS04, §§3–6]
│   ├── SphericalMonogenicCalculus.lean ∂, Δ and ∂_ω on xP, Px, xPx [BDS04, §7]
│   ├── WeightedSphereMean.lean weighted spherical means and finite parts
│   ├── SphericalMonogenicDistributions.lean T_{λ,p}, U_{λ,p}, V_{λ,p} and ∂ on them [BDS04, §§7–11]
│   ├── SphericalMonogenicPrincipalValue.lean principal values at λ = −m − p; complex λ [BDS04, §9]
│   ├── SphericalMonogenicDistributionW.lean Σ_p^{(2)}, W_{λ,p} and ∂ into W [BDS03, §§4–5]
│   ├── SphericalHarmonicPrincipalValue.lean T^{(h)}, U^{(h)}, kernels and convolution [BDS03, §6]
│   ├── NormalizedRadialFinitePart.lean T*, U* against the finite parts of [BDS04] [BDeS04b, §3]
│   ├── DiracDeltaPowerMul.lean   xᵏ∂ˡδ [BDeS04b, Lemma 3.1, Remark 3.2]
│   ├── NormalizedRadialDistributions.lean T*, U* on real test functions; the Hilbert–Dirac kernels [BDeS05, §§3–6]
│   ├── MultivectorSphericalMonogenic.lean s-vector spherical monogenics, ∂ on T, U, V, W [BDKD05, §§3–9]
│   ├── SphericalMonogenicFourier.lean T*, U*, V* and their Fourier spectra [BDKD06, §§3–5]
│   ├── HarmonicKernelFourier.lean Horváth's 𝓕[Pv S_k(ω)/r^m]; the symbols of the Clifford kernels [BDeS04cb, §§1, 5]
│   ├── HarmonicSphericalMeans.lean Ξ⁰, Ξ¹, Propositions 4.3–4.6, Y and Z [BDeS04cb, §4]
│   ├── SphericalMonogenicWFourier.lean W*_{λ,p}, its residues, ∂ and x on it, 𝓕[W*_{λ,p}] [BDKD06b, §§3–4]
│   ├── SphericalMonogenicStarRelations.lean x and ∂ from both sides on T*, U*, V*, W*; U*_{−m−2p+1,p}∂ [BDKDE11]
│   ├── SphericalMonogenicConvolution.lean Clifford convolutions of T*, U*; the generalized Hilbert kernels [BDKD05bb, §§3, 5]
│   ├── GeneralizedHilbertKernels.lean H_p = c∂ᵖT or c∂ᵖU, Remark 5.6 corrected [BDKD05bb, §5]
│   ├── GeneralizedHilbertSobolev.lean H_p on W₂ⁿ and into H² (Prop. 5.4, Cor. 5.5) [BDKD05bb, §5.2]
│   ├── PlaneSphericalMonogenic.lean T*, U*, V*, W* in ℝ_{2,0}; (5.1), (5.3), Remark 5.8 [BDKD06c, §§3, 5]
│   ├── RadonSphericalHarmonic.lean Deans' formula R[g(r)S_p(ω)] [BDKD07, (5.4)]
│   ├── SpinorFormsCauchySmooth.lean Theorem 5.1 for smooth forms on ℝ^m and on Ω: d(ω ∧ τ) = 0 [DSS92, IV.5]
│   ├── CommutationRelations.lean  DΓ = ((n − 1) − Γ)D; [D, C_B(L)] = [x, C_B(L)] = [E, Γ] = 0; ΓI = I((n − 1) − Γ)
│   ├── HermiteNorm.lean       ⟨H_s M, H_s M⟩ = 2^{s+a−1} ⌊s/2⌋! Γ(⌈s/2⌉+a) ∫ M̄M dσ, a = k + n/2
│   ├── CliffordHermiteFunctions.lean φ_{s,P}, (∂ ∓ x)φ, eigenrelations of 𝓗, Γ, 𝓗^±, 𝓕φ = (−i)^{s+k}φ [BDeSS05b, §§2–4]
│   ├── CliffordHermiteL2.lean (1)–(3), L²(ℝᵐ; ℂ_m) = ⨁̂ span{φ_{s,P}} [BDeSS05b, §2]
│   ├── MonogenicOperatorDecomposition.lean A = ∑ A_ℓ, A = ∑ A_{λ,κ} on Clifford polynomials [BDeSS06b, §1]
│   ├── PolynomialCliffordHermiteMonogenic.lean 𝒫 = ⨁ H_{s,k}, φ^±_{λ,κ}, Propositions 3.1–4.2, Theorem 4.1 [BDeSS06c, §§1–4]
│   ├── PolynomialCliffordHermiteMonogenicDecomposition.lean the PCHM-decompositions of eⱼ, ∂_{xⱼ}, x, xⱼ [BDeSS06c, §5]
│   ├── HermiteFilterCliffordExpansion.lean (4), H_{n,k}, filter functions in Clifford–Hermite polynomials [BDeSS03, §5]
│   ├── HermiteFilterGaussianFourier.lean the Proposition by Fourier; the printed constants refuted [BDeSS03, §5]
│   ├── HermiteFilterZonalExpansion.lean the same with Z_{k,s}; the final D^{√2σ} formula [BDeSS03, §5]
│   ├── CliffordHermiteTransform.lean the Clifford–Hermite transform, (5), γ_n, filters [BDeSS03, §6]
│   ├── CliffordHermiteTransformExpansion.lean (6), (10) refuted; finite expansions [BDeSS03, §6]
│   ├── CliffordHermiteTransformRadial.lean radial L² completeness; (6) for radial signals [BDeSS03, §6]
│   ├── CliffordHermiteTransformFourier.lean Fourier transforms of the filters and wavelets [BDeSS03, §§6–8]
│   ├── GeneralizedCliffordHermiteTransform.lean H_{n,k}P_k, γ_{n,k}, coefficients [BDeSS03, §7]
│   ├── GeneralizedCliffordHermiteExpansion.lean one P_l per degree fails, m ≥ 3 [BDeSS03, §7]
│   ├── CliffordHermiteWavelet.lean (7), C_n = (2π)ᵐ(n − 1)!/2, (9), the connection [BDeSS03, §8]
│   ├── CliffordHermiteReconstruction.lean (8) by Plancherel and Fubini [BDeSS03, §8]
│   ├── QuaternionHermite.lean Cl_{0,3} → ℍ intertwining ∂; ℍ-Hermite polynomials, filters, wavelets [BDeSSqh, §§3–5]
│   ├── QuaternionHermiteTransform.lean the ℍ-Hermite transform, (4)–(6), (9), (10) [BDeSSqh, §§3–4, 6]
│   ├── QuaternionHermiteWavelet.lean ℍ-Hermite wavelets, (7), the convolution form [BDeSSqh, §5]
│   ├── QuaternionHermiteParseval.lean C_n, Parseval, isometry, (8) [BDeSSqh, §5.3]
│   ├── Kelvin.lean            Δ(|x|^a h); Kelvin transform, Δ(K u) = |x|⁻⁴ K(Δu); outer harmonics
│   ├── OrthosymplecticCasimir.lean the Casimir of 𝔬𝔰𝔭(1|2) on xʲM_ℓ [BDeSES08, pp. 2–3]
│   ├── InversionProjection.lean   I, the dual diagram, the Lemma, Theorem 2 [BDeSES08, pp. 3–4]
│   ├── PositionMonogenicIrreducibility.lean xʲM_k Spin-irreducible as right submodules [BDeSES08, p. 2]
│   ├── OuterHarmonic.lean     harmonic, homogeneous of degree 2 − n − k off 0 ⇔ |x|^{2−n−2k} h_k
│   ├── Polyaxial/                 polyaxial and biaxial decompositions, separately monogenic bases, toroidal Laurent series
│   │   ├── PolyaxialOrthogonality.lean M_(k) ⊥ M_(l) on S^{a−1} × S^{b−1}; M^σ ∩ M^τ = {0} [DSS92, II.2.2]
│   │   ├── PolyaxialLaurentConverse.lean ∑ G_σ(r²) x^σ P monogenic ⇔ all B_τ = 0 [DSS92, II.2.3.4]
│   │   ├── PolyaxialCompleteness.lean L₂(S^{a−1} × S^{b−1}) = ⨁̂ M_(k), f = ∑ Π_(k) f [DSS92, Theorem 2.2.1]
│   │   ├── PolyaxialProjection.lean   Π_(k) commutes with E_j, Γ_{ω_j}, x_j, ∂_{x_j}; ∂ₓf = 0 ⇔ ∂ₓΠ_(k)f = 0 [DSS92, II.2.3]
│   │   ├── PolyaxialProjectionProduct.lean Π_(k) = Π(k_1)⋯Π(k_N) on polynomials [DSS92, Remarks 2.2.2 (2)]
│   │   ├── BiSphereSupBound.lean  |(Π_(k) f)(ω)| ≤ C_(k) ‖f|_S‖ on S^{a−1} × S^{b−1} [DSS92, II.2.3]
│   │   ├── PolyaxialHilbertSum.lean   L₂(S^{m₁−1} × ⋯ × S^{m_N−1}) = ⨁̂ M_(k) [DSS92, Theorem 2.2.1]
│   │   ├── PolyaxialSignProjection.lean Π^σ_(k), ∑_σ Π^σ_(k) = Π_(k), Γ_{ω_j} eigenvalues (2.7) [DSS92, II.2.3.4]
│   │   ├── PolyaxialSignLaurent.lean  sign spaces, Laurent equations for polynomials, Γ_S on smooth functions [DSS92, II.2.3.4]
│   │   ├── PolySphereSupBound.lean |Π_(k) f| ≤ K_(k) ‖f‖_{L₂(S)} on a product of N spheres [DSS92, II.2.3]
│   │   ├── PolySpherePolar.lean   polyaxial polar coordinates preserve measure [DSS92, II.2.3.1]
│   │   ├── PolySphereRadialProjection.lean Π_(k) = orthogonal projection onto M_(k) at any radii, N blocks [DSS92, II.2.3]
│   │   ├── SeparatelyMonogenicBasis.lean M⁺(a+b; s) = ⨁ S_{s,k,ℓ}(M⁺_{(k,ℓ)}), orthogonal [DSS92, Theorem 4.5]
│   │   ├── BiaxialDecomposition.lean R = ∑ x₁^i x₂^j P_{k−i,ℓ−j}, P ∈ M⁺_{(k−i,ℓ−j)}, canonical [DSS92, Theorem 3.3.3]
│   │   ├── SeparatelyMonogenicLaurent.lean ∂_{x_j} = 0 for every block iff c_j(G_σ) = 0 for all j, σ [DSS92, (3.4)]
│   │   ├── SeparatelyMonogenicDimension.lean dim M⁺_(k,ℓ) = dim M⁺(a; k) dim M⁺(b; ℓ) [DSS92, Lemma 4.1]
│   │   └── ToroidalLaurent.lean   (2.14) = (2.9) for blocks of size 2; monogenic ⇔ (2.14) [DSS92, II.2.4.3]
│   └── Spin/                      Clifford, Pin and Spin groups, their kernels, generators and invariants
│       ├── SpinGenerator.lean     dH(½ eᵢ eⱼ) = −L_ij, dL(½ eᵢ eⱼ) = −L_ij + ½ eᵢ eⱼ along exp(t eᵢ eⱼ/2)
│       ├── Rotation.lean          σ invariant under linear isometries; O(n) on H_k and L²(σ); Spin on M_k, unitary
│       ├── SpinKernel.lean        ker(Spin(n) → SO(n)) = {±1} [DSS92, I.1.10.2]
│       ├── SpinSurjective.lean    image of Spin(n) is SO(n): even products of reflections [DSS92, I.1.10.2]
│       ├── PinSurjective.lean     Pin(n)/{±1} ≅ O(n) by x ↦ ŝ x s̄; odd elements antirotations [DSS92, I.1.10.2]
│       ├── PinQuotient.lean       Pin(n) ⧸ {±1} ≃* O(n), Spin(n) ⧸ {±1} ≃* SO(n) [DSS92, I.1.10.2]
│       ├── PureSpinorOrbit.lean   maximal isotropic subspaces ↔ pure spinors up to scale [DSS92, I.4.9.2]
│       ├── CliffordGroup.lean     Γ(n) = lipschitzGroup = Pin(n) · ℝ* [DSS92, I.1.10.1–2]
│       ├── CliffordGroupQuotient.lean Γ(n) ⧸ ℝ₊ ≃* Pin(n), Γ(n) ⧸ ℝ* ≃* O(n), even forms [DSS92, I.1.10.1–2]
│       ├── QuaternionSU2.lean     Sp(1) ≃* SU(2), Spin(3) ≃* SU(2), Spin(4) ≃* SU(2)² [DSS92, 0.4.4, 0.5.3]
│       ├── QuaternionRotation.lean    SO(4) = {x ↦ q x r}, unit q, r; SO(3) = {x ↦ q x q̄} [DSS92, 0.5.4, 0.4.2.2]
│       ├── SpinThree.lean         Spin(3) ≅ Sp(1) and Spin(3) = {w v : w, v ∈ S²} [DSS92, 0.4.3.4]
│       ├── PinThree.lean          odd Pin(3) = unit sphere of Cl⁻_{0,3} = {u v w} [DSS92, 0.4.3.4–0.4.3.5]
│       ├── SpinFour.lean          Spin(4) ≅ Sp(1) × Sp(1) ≅ Spin(3) × Spin(3) [DSS92, 0.5.3]
│       ├── SpinFive.lean          Spin(5) = unit sphere of Cl⁺_{0,5} ≅ Sp(2) = U(2, ℍ)
│       └── SpinInvariantPolynomial.lean   H(s)f = f iff f = ∑ xᵖ(a_p + b_p e_N), n ≥ 2 [BDS10, §4]
├── Harmonic/
│   ├── PoissonHarmonic.lean   the Poisson integral of continuous data: harmonic in the ball, boundary values
│   ├── PoissonRepresentation.lean harmonic on the ball = Poisson integral of its boundary values; mean value
│   ├── MonogenicMeanValue.lean    the mean-value theorem for harmonic and monogenic functions [BDS82, 9.7]
│   ├── CauchyMeanValue.lean   ∫ E(y − c) dσ f → f(c), → A; f(c) = (n+1)/(R^{n+1}σ) ∫_B f for C¹ f [BDS82, 9.5, 9.7, 9.8]
│   ├── RemovableSingularity.lean  removable singularities (n ≥ 2); the converse of Kelvin's characterization
│   ├── HarmonicConvergence.lean   Weierstrass' theorem: locally uniform limits of harmonic and monogenic functions
│   ├── Liouville.lean         the gradient estimate; bounded or o(|x|) harmonic and monogenic functions are constant
│   ├── Harnack.lean           Harnack's inequality; the strong maximum principle; Liouville from below
│   ├── HarmonicRegularity.lean    the Poisson integral and harmonic functions are C^∞; C² monogenic ⇒ smooth
│   ├── MeanValueConverse.lean a continuous function with the mean-value property is harmonic
│   ├── DirichletBall.lean     the Dirichlet problem with continuous boundary values: existence, uniqueness
│   ├── SubharmonicPoisson.lean    Δu ≥ 0 ⇒ u ≤ the Poisson integral of its boundary values
│   ├── DerivativeConvergence.lean all derivatives of locally uniform limits of harmonic functions converge
│   ├── InteriorEstimates.lean |∂ᵐu(x)| ≤ (nm/R)^m sup|u|; growth of order k makes u a polynomial of degree k
│   ├── HarnackPrinciple.lean  increasing harmonic sequences bounded at a point converge locally uniformly
│   ├── Analyticity.lean       Taylor series of harmonic and monogenic functions; analyticity; identity theorem
│   ├── Complexification.lean  a bounded harmonic function extends holomorphically to a polydisc of radius R/(4eN²)
│   ├── MaximumModulus.lean    the maximum modulus theorem for monogenic functions [BDS82, 9.9, 9.10]
│   ├── Reflection.lean        the Schwarz reflection principle for harmonic functions
│   ├── MonogenicSingularity.lean  bounded singularities of monogenic functions are removable [BDS82, 12.3.9]
│   ├── UniqueContinuation.lean    zero Cauchy data on a hyperplane piece; monogenic vanishing there [BDS82, 10.7]
│   ├── LocalL1Convergence.lean    convergence in the (square) mean on compacts is locally uniform [DSS92, II.0.2.2]
│   ├── MonogenicSpace.lean    M(Ω): a closed, complete, Hausdorff subspace; differentiation continuous on it
│   ├── WeightedAlmansi.lean   ker (|x|^{−α} x D)ᵏ = ⊕_{j<k} |x|^{jα} M(Ω), 0 ∉ Ω [MR02, §4]
│   ├── AngularAdjoint.lean    Γ + Γ̃ = n − 1; Γ̃Q_k = −kQ_k; Q_k = H_{k+1}/|x|^{n+2k} = D g [BDS82, 8.7, 12.1.7]
│   ├── StarLikeAlmansi.lean   ker Dᵏ = ⊕_{j<k} xʲ M(Ω), Ω star-like [MR02, Theorem 2.1]
│   ├── PolyharmonicAlmansi.lean   ker Δᵐ = ⊕_{i<m} |x|^{2i} H(Ω), Ω star-like [MR02, (7)]
│   ├── QuaternionHermiteBenchmark.lean the benchmark signals in ℍ [BDeSSqh, §7]
│   ├── PolymonogenicRegularity.lean Cˡ and Dˡf = 0 ⇒ smooth, Δ^{[(l+1)/2]} f = 0 [BCRS89, §2], analytic
│   ├── PolyharmonicConvergence.lean polyharmonic limits smooth with their derivatives; Weierstrass for Dᵏ [Bra76b, 1.7]
│   ├── PolymonogenicSingularity.lean removable singularities of Dᵏ [Bra76b, 6.1]
│   ├── AlmansiFormulas.lean   g_j = Q_j D^j ∏ (I − x^i Q_i D^i) f, D^k x^k Q_k = I [MR02, (4)]
│   ├── GeneralizedCKPowerSeries.lean ∑_α GCK(P y^α a_α) monogenic on C‖z‖ < R, axis of any dimension [DSS92, 5.1.1]
│   ├── GeneralizedCKTaylorCoefficient.lean ρ^{−k} f(ρ x_S, y) → P(x)A₀(y): A₀ is the Taylor coefficient [DSS92, 5.1.1]
│   ├── HarmonicMonogenicSplit.lean f = g + x h, g, h monogenic, unique; f = g + p on S, p outer [MR02, (9)–(11)]
│   ├── MonogenicMontel.lean   Montel's theorem for monogenic functions; M(Ω) metrizable
│   ├── MonogenicFrechet.lean  M(Ω) is a Fréchet space: locally convex, continuous scalars; separable
│   ├── MonogenicModule.lean   M(Ω) a right Cl_{0,n}-module, closed in Harm(Ω); compact ⇔ closed and bounded [BDS82, 16.1–16.3]
│   ├── MonogenicSchwartz.lean bounded on K' ⇒ totally bounded on K; M_(l)(Ω) a left module, complete [BDS82, 16.1–16.2]
│   ├── MonogenicTaylor.lean   the Taylor series of a monogenic function is a series of spherical monogenics
│   ├── SphericalExpansion.lean    expansions in spherical harmonics and monogenics on the whole ball
│   ├── PolyharmonicTaylor.lean    Taylor series of polyharmonic functions converge on the whole ball
│   ├── PolyharmonicLiouville.lean Liouville for polyharmonic functions of polynomial growth, by differences
│   ├── MittagLeffler.lean     Mittag-Leffler: f monogenic off aᵢ → ∞ with prescribed singular parts [BDS82, 12.3.6]
│   ├── Meromorphic.lean       same singular parts ⇒ difference entire; f = f₀ + h [BDS82, 12.3.3, 12.3.7]
│   ├── DiracSolvability.lean  D f = g and f D = g on ℝ^{n+1} [BDS82, 19.6]; Δ u = h; Cousin [21.3]
│   ├── DiracSolvabilityGrowth.lean D f = g with f of slow growth for g of slow growth [BDS82, 19.4]
│   ├── DistributionalDiracSolvability.lean D S = ∂^α g for distributions [BDS82, 19.3, 19.5]
│   ├── ExteriorDecomposition.lean outside a compact set: entire part plus a part vanishing at infinity
│   ├── TaylorLaurentSplit.lean    M(Ω ∖ K) = M₀(ℝⁿ⁺¹ ∖ K) ⊕ M(Ω), K ⊆ Ω compact [DSS92, Theorem 5.3.1]
│   ├── LaurentKernel.lean     qₖ(u, y) = (−1)ᵏ/k! ⟨u, ∇_y⟩ᵏ E(y) and H(u, y) = ∑ qₖ/k! [BDS82, 15.8]
│   ├── SphericalMonogenicSeries.lean  ∑ Pₖ locally uniformly convergent ⇒ monogenic, its Taylor series [BDS82, 11.3.6]
│   ├── CauchyBox.lean         the Cauchy–Pompeiu and Cauchy integral formulas on a box [BDS82, 9.5, 9.6, 10.3]
│   ├── CauchyBall.lean        Cauchy's theorem and formulas on balls, annuli, with holes; residues; Morera with spheres [BDS82, 9.3–10.5, 12.4.3]
│   ├── MonogenicLimitC1.lean  Weierstrass for C¹ monogenic functions, by Morera [BDS82, 9.12–9.13]
│   ├── SphericalTransformIntegral.lean s f = ∫ f̄ dσ s(y, u); the printed s f = (I*(f + 2Ef/(m−1)))‾ [BDS82, 13.2–13.4]
│   ├── SphericalKernelPotential.lean h(y, u) = ||u|y − u/|u||^{2−n} harmonic; s from h; normal convergence [BDS82, 13.2]
│   ├── BallGegenbauerAdjoint.lean ⟨D_α f, g⟩_α = ⟨f, ∂g⟩_{α+1} for C¹ f, g, by Stokes on the ball [DSS92, III.1.1.3]
│   ├── CauchyTransform.lean   f = E ⋆ D f; Cauchy transforms of densities; the Teodorescu transform [BDS82, 17–19]
│   ├── RungeAnnihilator.lean  g ⋆ E = 0 on ω ⊇ K ⇒ ∫ g f = 0 for f monogenic off K, → 0; conversely on K [BDS82, 18.19]
│   ├── RegularAtInfinity.lean |f|₀ ≤ M on |x| = ρ ⇒ on |x| ≥ ρ; limits → 0 at ∞; M̃(ℝ^{n+1}) = {0} [BDS82, 17.8–17.9]
│   ├── AsymptoticExtension.lean   g = E ⋆ Dg for asymptotic extensions ⇔ f → 0 at infinity [BDS82, 17.2–17.17]
│   ├── SphereUniqueness.lean  f = 0 on a sphere ⇒ f = 0 on U; equal traces on S agree on the annulus [BDS82, 28.4–28.5]
│   ├── SphereGluing.lean      local extensions across S glue to an annulus [BDS82, 28.4]
│   ├── JacobiProductBasis.lean    M^{(i,j)}_{k,ℓ} = S_{s,k,ℓ}P_k^{(i)}(x₁)P_ℓ^{(j)}(x₂) basis of M⁺(a+b; s) [DSS92, Theorem 4.5]
│   ├── JacobiProductRightBasis.lean M^{(i,j)}_{k,ℓ} basis of M⁺(a+b; s) over Cl_{0,a+b}, orthogonal [DSS92, Theorem 4.5]
│   ├── OrthogonalRightBasis.lean  M⁺(n; s) has an orthogonal basis over Cl_{0,n}, by recursion [DSS92, Theorem 4.5]
│   ├── Morera.lean            Cauchy on boxes; Morera's and Painlevé's theorems [BDS82, 10.4, 10.6]; C¹ monogenic ⇒ smooth
│   ├── RadialMeanValue.lean   ∫Φ(|y − x|)u = (∫Φ)u(x) for harmonic u [BDS82, 25.2]
│   ├── WeakSlowGrowth.lean    harmonic distributions of slow growth: the weak growth bound [BDS82, 25.3–25.4, 25.8]
│   ├── MonogenicSlowGrowth.lean   M ∩ S′ = P [BDS82, 26.11]
│   ├── WeaklyMonogenic.lean   continuous weak solutions of D f = 0 are monogenic [BDS82, 17.4.2]
│   ├── WeylLemma.lean         Weyl's lemma for D, locally integrable [BDS82, 17.4.2]
│   ├── CanonicalExtension.lean    D f = δ(x_k) ⊗ e_k(f₊ − f₋) weakly [BDS82, 26.4–26.5]
│   ├── BoundaryValueJump.lean D F = δ(x_k) ⊗ e_kφ gives f₊ − f₋ = φ [BDS82, 27.3]
│   ├── Painleve.lean          Painlevé off hyperplanes, spheres, C¹ hypersurfaces [BDS82, 28.3]
│   ├── OuterExpansion.lean    the Laurent expansion outside a ball: outer spherical harmonics and monogenics
│   ├── Polyaxial/                 functions of several spheres and polyaxial domains, separately monogenic Cauchy formulas
│   │   ├── SeparatelyMonogenicCauchy.lean f(x) = ∫∫ E₁ dσ₁ E₂ dσ₂ f on two balls [DSS92, Theorem 3.2.2]
│   │   ├── PolySeparatelyMonogenicCauchy.lean Cauchy's formula on a product of N balls [DSS92, II.3.2]
│   │   ├── BlockFueterExpansion.lean P(x) = (1/k!) ∑_l V_l(x) ∂_l P(0), polarization [DSS92, II.3.3.1]
│   │   ├── BlockFueterBasis.lean  V_l monogenic and independent, unique coefficients [DSS92, II.3.3.1]
│   │   ├── BlockFueterMultisetBasis.lean the basis V_α by multisets, dim C(a+k−1, k) dim W [DSS92, II.3.3.1]
│   │   ├── BlockFueterPolynomialIdentification.lean M⁺(a+1; k) ≅ functions, basis V_α e_A [DSS92, II.3.3.1]
│   │   ├── PolyBlockSplit.lean    Cl_{0,m} ≅ ⨁_T Cl_{0,m_j} e_T, block slices [DSS92, II.2.2]
│   │   ├── PolySphereMonogenicKernel.lean ∫_S K_(k)(ω, η) P(η) dΣ = P(ω) on M⁺_(k) [DSS92, II.2.2]
│   │   ├── PolySphereSignKernel.lean  (2.2)–(2.3): Π^σ_(k) f = ω^σ ∫ K_(k) η̄^σ f [DSS92, II.2.2]
│   │   ├── PolySphereKernelL2.lean    (2.2)–(2.3) on L₂(S; V) by separable kernels [DSS92, II.2.2]
│   │   ├── PolySphereFibreL2.lean the decomposition of L₂(μ × Σ; V) fibre by fibre [DSS92, II.2.3]
│   │   ├── PolyaxialDomainL2.lean L₂(Ω; V) = ⨁̂ Π_(k), the Lemma of 2.3.1 [DSS92, II.2.3.1]
│   │   ├── PolyaxialDomainCommutation.lean Π_(k) commutes with ω_j and radial multipliers [DSS92, II.2.3.2]
│   │   ├── PolySphereRadialDerivative.lean ∂_{r_j} commutes with Π_(k) [DSS92, II.2.3.2]
│   │   ├── PolyaxialDomainKernel.lean (2.4)–(2.5) jointly a.e.; Γ_{ω_j} on polynomials [DSS92, II.2.3]
│   │   ├── PolyaxialDomainRadialDerivative.lean ∂_{r_j}Π_(k) on Ω_D for C¹ data [DSS92, II.2.3.2]
│   │   ├── PolySphereAngularSymmetry.lean ∫_S DG(L_ab) dΣ = 0 [DSS92, II.2.3.2 (iii)]
│   │   ├── PolySphereAngularSelfAdjoint.lean Γ_{ω_j} symmetric for C¹ functions [DSS92, II.2.3.2 (iii)]
│   │   ├── PolySphereAngularProjection.lean Lemma (iii) for C¹ functions [DSS92, II.2.3.2]
│   │   ├── PolySphereDiracLaurent.lean ∂_{x_j} = ρ_j⁻¹ ω_j (Γ_j + E_j); the Laurent system in L² [DSS92, II.2.3.3]
│   │   ├── PolySphereRadialLaurent.lean (2.8) in L² on any domain of radii [DSS92, II.2.3.3]
│   │   ├── PolySphereRadialSmooth.lean ρ ↦ f|_ρ C¹ in L² [DSS92, II.2.3.3]
│   │   ├── SeparatelyMonogenicProducts.lean P(x₁)Q(x₂) ∈ M⁺_(k,ℓ); Theorem 4.5 with products [DSS92, Theorem 4.5]
│   │   └── SeparatelyMonogenicProductBasis.lean M⁺(a;k) ⊗ M⁺(b;ℓ) ≅ M⁺_(k,ℓ); products of bases are bases [DSS92, Theorem 4.5]
│   ├── Riesz/                     the Riesz kernels and the poles and residues of the Riesz symbol
│   │   ├── RieszSymbol.lean       (−iy)^α(−iy)^β = (−iy)^{α+β}; = 1^αρ^αΩ₊ + (−1)^αρ^αΩ₋; the Riesz kernel [DSS92, III.5]
│   │   ├── RieszSymbolPoles.lean  poles of (−iy)^α removable, m odd [DSS92, III.5.2]
│   │   ├── RieszSymbolResidues.lean   (5.10): the residues of (−iy)^α [DSS92, III.5.2]
│   │   ├── RieszSymbolResiduesDirac.lean residues as Dirac derivatives of δ, m even [DSS92, (5.12)]
│   │   ├── RieszSymbolPoleValues.lean (5.13): the constant Laurent terms at the poles [DSS92, (5.13)]
│   │   ├── RieszSymbolCompositionPoles.lean (5.5) through the singularities, m even [DSS92, III.5.2]
│   │   └── RieszKernelComplex.lean    R^{(α)} for complex α [DSS92, III.5.3]
│   └── SpinorForms/               spinor-valued forms: Cauchy, residue and Poincaré theorems
│       ├── SpinorFormsSurjectiveSmooth.lean Theorems 4.2, 4.4 on ℝ^m [DSS92, IV.4]
│       ├── SpinorFormsPoincare.lean   the Poincaré lemma; the monogenic complex exact on ℝ^m [DSS92, IV.4]
│       ├── SpinorFormsResidue.lean    residues at points: Theorems 6.1.2 and 6.2.3 in a ball [DSS92, IV.6]
│       └── SpinorFormsCauchyMiddle.lean M⁰_r ∧ M¹_l not closed for m = 2 [DSS92, IV.6.2]
├── Ball/
│   ├── CliffordGegenbauerOrthogonality.lean  ball pairing (1 − |x|²)^α; D_α adjoint to D; orthogonality, norms
│   ├── CliffordGegenbauerCompleteness.lean  L²(B(1); (1 − |x|²)^α; Cl_{0,n}) = ⨁̂ C^α_s(M_k)
│   ├── CliffordGegenbauerOperator.lean closure of D_α∂ self-adjoint, eigenvalues K_α(s); ∂ closable [DSS92, III.1.1.5]
│   ├── CliffordHermiteOperator.lean closure of D₊∂ self-adjoint, eigenvalues C(s); ∂ closable [DSS92, III.1.2]
│   ├── CliffordHermiteOscillator.lean ∂D₊ + D₊∂: eigenvalues 2(s + k) + n, compact resolvent
│   ├── CliffordHermiteSemigroup.lean tr e^{−t(∂D₊ + D₊∂)} = (sinh t)^{−n}
│   ├── CliffordHermiteGenerator.lean e^{−tN} strongly continuous with generator −N; ‖N e^{−tN}‖ ≤ (e t)⁻¹
│   ├── CliffordHermitePoincare.lean min(2, n) ‖P − ΠP‖² ≤ ‖∂P‖² on the Gaussian L²
│   ├── CliffordHermiteUncertainty.lean n ‖P‖² ≤ ‖∂P‖² + ‖(∂ − x)P‖² on the Gaussian L²
│   ├── CliffordGaussianPoincare.lean ‖P − P₀P‖² ≤ ∑ᵢ ‖∂ᵢP‖² on the Gaussian L²
│   ├── HarmonicOrthonormal.lean   √(n+2d) sᵢ and D sᵢ/√d orthonormal on the ball [Del07, Remark 7]
│   ├── HarmonicOrthonormalBasis.lean bases √(n+2d)sⱼ, D sⱼ/√(k+1), (D sⱼ/√(k+1))ē₀ [Del07, Remark 7]
│   ├── StandardMonogenicBasis.lean D̄ₓ U_{n+1}^m, D̄ₓ V_{n+1}^m a basis of M⁺(ℝ³; n) [Del07, Remark 5]
│   └── CliffordGegenbauerRodrigues.lean     C^α_s(P) = (1 − |x|²)^{−α} ∂ˢ((1 − |x|²)^{α+s} P) on the ball
├── Axial/
│   ├── Basic.lean                 a(x₀, |x|²) + x b(x₀, |x|²): smooth on ℝ^{n+1}; ∂₀ ± D, Δ_{n+1} on it
│   ├── FueterSce.lean             Fueter–Sce for smooth axial functions: Δ^m F monogenic, n = 2m + 1
│   ├── Sommen.lean                Sommen for smooth axial functions: Δ^{k+m} [F P_k] monogenic
│   ├── AxialExponential.lean      e^{x₀}(α(|x|²) − 2x α'(|x|²)) P_k monogenic, D-eigenfunction [DSS92, III.2.4]
│   ├── VectorPowerEigen.lean      x^α = ρ^α(cos πα/2 + ω sin πα/2) from (P.1)–(P.2); ∂ₓ E_k(−λx)P_k = λ E_k(−λx)P_k [DSS92, III.2]
│   ├── EigenExpansion.lean        ∂ₓf_{j+1} = λf_j ⇔ f_j = ∑ a_{k,j−k}λ^{j−k}x^{j−k}P_k; = ∑ E_k(−λx)P_k [DSS92, III.2.4]
│   ├── FueterSceLocal.lean        both on axially symmetric open sets {(x₀, |x|²) ∈ U}
│   ├── PolarAxialMonogenic.lean   (A + ωB)P_k monogenic ⇔ (II)' [DSS92, III.2.1]
│   ├── PolarAxialSeries.lean      power series in x₀ and the recurrence (III)–(IV) [DSS92, III.2.1]
│   ├── Domain.lean                these are the open O(n)-invariant sets; both theorems there
│   ├── FueterSceSlice.lean        Fueter–Sce for holomorphic α + iβ off the axis [DDG23, 3.2]
│   ├── FueterSceHolomorphic.lean  Fueter–Sce for intrinsic holomorphic f, axis included [DDG23, 3.2]; Sommen for holomorphic f [Som00, 1]
│   ├── SpecialOrthogonal.lean     SO(n)-invariant = axially symmetric for n ≠ 1; not for n = 1
│   ├── Realization.lean           smooth ∂₀ + D and Δ_{n+1} agree with the index shifts on x₀ᵃ xᵇ
│   ├── RealizationIntertwining.lean   the realization is injective and intertwines the CK operators
│   ├── RieszPotentialIntegral.lean H̃_α = ∫₀^{x₀} u_α; B_k ∪ D̄B_{k+1}; H*_β = 2u_β; plane basis [Del07, §3]
│   ├── CKPlaneWaveIntegral.lean   CK(R) = ∫ (⟨x, ω⟩ − x₀ e_ω)^d Q(ω) dσ(ω)
│   ├── AppellPolynomial.lean      Q_k: axial, monogenic, x₀ᵏ on the axis and unique so [DDG23, (4.8), Corollary 4.9]
│   ├── AppellPrinted.lean         [DDG23, (4.8)] as printed is not monogenic at k = 1; x^{k−j} x̄^j gives Q_1
│   ├── AppellPochhammer.lean      ∑_j T_j^k x^{k−j} x̄^j = Q_k, ∑_j T_j^k = 1; as printed not monogenic for k ≥ 1 [DDG23, (4.8)]
│   ├── AppellPlaneWave.lean       ∫ (x₀ + ⟨x, ω⟩ω)ᵏ dσ(ω) = σ(S^{n−1}) Q_k [DDG23, Corollary 5.4]
│   └── CKFischerOrthogonality.lean    CK(x^s M_k) ⊥ CK(x^t N_l), k ≠ l, in L²(Sⁿ) and the Gaussian pairing
├── CKSmooth/
│   ├── Harmonic.lean              (∂₀ + D)F = 0 ⇒ harmonic on ℝ^{n+1}; the CK extension is unique among smooth solutions
│   ├── Classical.lean             Liouville, maximum modulus and L² convergence for (∂₀ + D)F = 0, in ℝ^{m+1}
│   ├── Identification.lean        the e₀ identification Cl_{0,n} → Cl_{0,n+1}: ∂₀ + D becomes the Dirac operator of ℝ^{n+1}; Cl_{0,n+1}-valued monogenics as pairs
│   ├── Taylor.lean                the Taylor terms of a solution of (∂₀ + D)F = 0 in the Fueter polynomials; locally uniform convergence [BDS84, Theorem 1]
│   ├── TaylorSpatial.lean         T_k(q) = ∑_l V_l(q) ∂_l F(a); F ≡ 0 iff ∂_l F(a) = 0 for all l [BDS82, 11.2.5, 11.3.4, 11.3.9]
│   ├── ComplexPlane.lean          n = 1: Cl_{0,1} ≅ ℂ, (∂₀ + e₁∂₁)F = 0 ⇔ F holomorphic in x₀ + i x₁
│   ├── Morera.lean                Stokes, Cauchy, Morera on boxes, dσ = n₀ + ∑ eⱼnⱼ [DSS92, II.0.2.1, II.0.2.3]
│   ├── MonogenicC1.lean           C¹ solutions of (∂₀ + D)F = 0 are monogenic
│   ├── Painleve.lean              Painlevé across x₀ = 0 with limits [DSS92, II.0.2.3]; vertical limits fail
│   ├── PlaneWave.lean             f₁ − t f₂ at ⟨x, t⟩ + i x₀ is monogenic for f = f₁ + i f₂ holomorphic, |t| = 1
│   ├── PlaneWaveCK.lean           ψ_ω(f(⟨x, ω⟩ + i x₀)) = CK(f(⟨x, ω⟩)) = ∑ (−x₀ω)ᵏ/k! f⁽ᵏ⁾ [DSS92, II.0.2.4, Example (3)]
│   ├── FourierKernelCK.lean       CK(cos(r⟨x, ω⟩)) = cos ch(r x₀) + sin sh(r x₀) ω, and sin [DSS92, II.0.2.4, Example (3.2)]
│   ├── PlaneWaveSeries.lean       exp(x, t) = ∑ ζᵏ/k!, ∑ ζᵏ = (1 − ζ)⁻¹, ζ = ⟨x, t⟩ − x₀ t; right monogenic [BDS82, 15.7.6–15.7.7]
│   ├── PlaneWaveFunkHecke.lean    ∫ ψ_ω(f) P_k(ω) dσ = (A + ξB) P_k(ξ), Funk–Hecke constants [DSS92, III.4.1]
│   ├── PolyPlaneWave.lean         ∫ ωᵏ(x₀ + ⟨x, ω⟩ω)^{k+j} P_k(ω) dσ = CK(μ_{k+j} xʲ P_k) [Som88, Proposition 4]
│   ├── ExponentialPlaneWave.lean  ∫ ψ_ω((−i)ᵏ e^{−iz}) P_k dσ = c_k e^{x₀}(α − 2xα')P_k [DSS92, III.4.2]; E_± misprint
│   ├── HermiteGenerating.lean     CK(e^{−|x|²/2}P_k) = e^{−|x|²/2} ∑ x₀ˢ/s! H_s(P_k), Laguerre form [DSS92, III.2.5]
│   ├── AxialUniqueness.lean       Leibniz and Clairaut in (t, r), flat analytic functions vanish
│   ├── FueterSceSlice.lean        Δᵐ[α + ωβ] = (n − 1)‼ ((1/r)∂_r)ᵐ α + ω (n − 1)‼ (∂_r(1/r))ᵐ β, n = 2m + 1 [DDG23, Lemma 4.1]
│   ├── AxialUniquenessDegree.lean (a + x b)Q monogenic, Q homogeneous of degree k, a(x₀, 0) = 0 ⇒ 0 [DSS92, II.5.1.3]; Q = 1 [DDG23, Theorem 2.10]
│   ├── AxialUniquenessClifford.lean ∑_S (a_S + x b_S) e_S monogenic, 0 on the axis ⇒ 0 [DDG23, Theorem 2.10]
│   ├── AbelLemma.lean             CK(F(x)P_k) = ∑ cₛ CK(xˢP_k) on |x₀| + |x| < R, unique [DSS92, III.2.2, Theorem 2.2.4]
│   ├── GeneralizedTaylorFunction.lean ∑ cₛ (s!/P_k(s)) CK(xˢP_k): GCK of A₀(x₀)P_k, Taylor coefficient A₀ [DSS92, II.5.1]
│   ├── CKDerivative.lean          ∂ᵥ of monogenic is monogenic; ∂ⱼ f* = (∂ⱼ f)* for real-analytic f [BDS82, 14.10]
│   ├── AnalyticCKExtension.lean   CK(∑ (x − c)^α a_α) = ∑ V_α(x₀, x − c) a_α on a ball, unique; entire data ⇒ entire [BDS82, 14.2–14.6]
│   ├── SphereCKExtension.lean     analytic on S ⇒ trace of a monogenic function near S [BDS82, 28.4]
│   ├── NormalNeighbourhood.lean   C_{m+1}(c, ρ) ∩ {x₀ = 0} = C_m(c, ρ); x₀-normal neighbourhoods, the extension unique there [BDS82, 14.1, 14.3–14.4]
│   ├── PyramidCKExtension.lean    |z_l|₀ = 2^{m/2}(x₀² + x_l²)^{1/2}; monogenic on C_{m+1}(c, 2^{−m/2}ρ); maximal x₀-normal [BDS82, 14.2, 14.4]
│   ├── GeneralizedCKAxial.lean    GCK[f₀] = ∑_S (A_S + x B_S) e_S, A_S, B_S smooth; the only axial extension [DDG23, Theorem 2.10]
│   ├── GeneralizedCKAxisSeries.lean GCK[f₀] = ∑ⱼ xʲ f₀⁽ʲ⁾(x₀)/P(j) for power series [DDG23, Theorem 2.10, (2.8), Remark 2.9]
│   ├── GeneralizedCKBessel.lean   GCK[f₀] = Γ(m/2)(z/2)^{−m/2}[(z/2)J_{m/2−1}(z) + …] in z = |x|∂₀ [DDG23, (2.8)]
│   ├── GeneralizedTaylorFunctionBessel.lean f = ∑ (A₀⁽ˡ⁾/P(l)) xˡ Pₖ in Bessel operators; Eₖ Q through J_{ν−1}, J_ν [DSS92, II.5.1, III.2.4]
│   ├── GeneralizedCKPlaneWave.lean σ GCK[f₀](x₀, x) = ∫ f(x₀ + ⟨x, ω⟩ω) dσ(ω) for power series [DDG23, Theorem 5.2]
│   ├── GeneralizedCKExtension.lean GCK[∑ (x₀ − t₀)ᵏ cₖ] = ∑ Q_k(x₀ − t₀, x) cₖ on |x₀ − t₀| + |x| < R [DDG23, Theorem 2.10]
│   ├── GeneralizedPowerPolynomial.lean CK(|x|^{2l} P_k) = (−1)ˡ CK(x^{2l} P_k), CK(x|x|^{2l} P_k) = (−1)ˡ CK(x^{2l+1} P_k) [DSS92, III.2.3]
│   ├── GeneralizedPowerHomogeneous.lean CK(|x|^γ P_k)(tx) = t^{γ+k} CK(|x|^γ P_k)(x), the outer power of degree γ + k + 1 [DSS92, III.2.3 (2)]
│   ├── GeneralizedPower.lean      CK(ω^α P_k) on |x₀| < |x| through hypergeometric power series, unique [DSS92, III.2.3]
│   ├── GeneralizedPowerSeries.lean CK((Ix)^α P_k) = ∑ x₀ʲ/j! G_k(α)⋯G_k(α−j+1)(Ix)^{α−j} P_k [DSS92, (2.12)]
│   ├── ConjExpParts.lean          E̊ = E̊₂ − E̊₁, E̊₂ = −(E₁(t, x̃))‾, E̊₁ = −(E₂(t, x̃))‾, right entire [BDS82, 15.5]
│   ├── ElementaryMonogenic.lean   E = e^{t₁x₀}(cos + sin e₁) for n = 1; E₁, E₂ for n = 2; (p, p)₀ [BDS82, 15.6–15.7]
│   ├── GaussianCKExtension.lean   exp(c zⱼ²) = ∑ (cᵏ/k!) zⱼ^{2k}; ∏^⊙ exp(c zⱼ²) = ∑ (cᵏ/k!)(∑ zⱼ²)^{k⊙} [BDS82, 15.1]
│   ├── SphericalCauchyRiemann.lean Γ* = x̄(∂₀ + D) − E = ∑ eᵢ(x₀∂ᵢ − xᵢ∂₀) + …; Δ_ω = (n−1)Γ* − Γ*² [DSS92, II.0.1.4]
│   ├── MonogenicSystemExamples.lean D(∑ eᵢfᵢ) = 0 iff div f = 0, curl f = 0; the n = m = 1 Cauchy–Riemann system [BDS82, 8.3]
│   ├── RadonKernel.lean           P(x, t) = 1/(1 − p(x, t)), monogenic off {x₀ = 0, ⟨x, t⟩ = 1}, = ∑ p(x, t)ᵏ [BDS82, 33.7]
│   ├── PlaneWavePolyMultiple.lean ∑ cₖ p(x, t)ᵏ as a multiple power series, absolutely in |x₀||t| + ∑ |xⱼ||tⱼ| < ρ [BDS82, 15.7.4]
│   ├── PlaneWavePolyOptimal.lean  the regions of 15.7.4 are optimal, witnessed by (1 − ζ/ρ)⁻¹ [BDS82, 15.7.5, 33.6]
│   ├── PlaneWaveRegions.lean      (A) disc × axis ⊃ (B) cross-polytope; p(x, t)ᵏ = p(x, t)^{k⊙} [BDS82, 15.7]
│   ├── RadonDomainsOptimal.lean   Π(R), Π̃(R), Π*(R) optimal; Π*(R) = ⋂ Π(R⃗) over Rⱼ ≥ 0 [BDS82, 33.15]
│   ├── RadonOptimalCKExtension.lean f* = ∑ V_α a_α monogenic and unique on Π̃(R), optimal [BDS82, 33.16]
│   ├── PlaneWavePolySeries.lean   ∑ cₖ p(x, t)ᵏ converges uniformly on compacts of ⟨x, t⟩² + x₀²|t|² < ρ² [BDS82, 15.7.4]
│   ├── Exponential.lean           E(t, x) = cosh(|t|x₀) K − sinh(|t|x₀)/|t| DK, K = ∏ⱼ exp(tⱼ xⱼ eⱼ) [BDS82, 15.4]
│   └── Quaternionic.lean          n = 2: ∂₀ + D ↦ ∂₀ + i∂₁ + j∂₂ through Cl_{0,2} ≅ ℍ [Del07, Remark 4]
├── Hardy/
│   ├── Boundary.lean              M², M_{0,2} = L² boundary values of monogenic functions inside, outside the ball
│   ├── Cauchy.lean                a monogenic function in the ball is the Cauchy transform of its L² boundary values
│   ├── SphereFluxPairing.lean     (f, g) = ∫_{S^n} f̃ dσ g, f̃ = f̄ ω̄, from dσ = ω dS [BDS82, 29.4]
│   ├── PoissonCauchyKernel.lean   P = E(y − x)y − |x|^{2−m}E(y − x*)y; H_p^{(2)} = H_p^{(4)}; [BVA89]
│   ├── PoissonConeLimit.lean      cone limits at Lebesgue points; H_p^{(2)} ⊆ H_p^{(3)}; [BVA89, 2.12, 3.6]
│   ├── PoissonBoundedMeans.lean   bounded Lᵖ means ⇔ Poisson integral of L_p⁺, 1 < p < ∞; [BVA89, 3.4]
│   ├── PoissonBoundedMeansL1.lean bounded L¹ means ⇔ Poisson integral of L_1⁺, by Stein–Weiss; [BVA89, 3.4]
│   ├── ConjugatePoissonBall.lean  the conjugate Poisson kernel Q_m of the ball, P + Q monogenic, closed form; [BVA93, §§4, 6]
│   ├── DiracEigenHardy.lean       the Hardy module H²_λ of eigenfunctions of ∂ₓ in the ball; [BVAbv, §2]
│   ├── DiracEigenCauchy.lean      Cauchy's formula for ∂ₓf = λf; bounded point evaluation on H²_λ; [BVAbv, 2.1]
│   ├── DiracEigenHardyModes.lean  the traces of ∂ₓf = λf converge in L², mode by mode; [BVAbv, §2]
│   ├── DiracEigenHardyModule.lean H²_λ a Hilbert module with reproducing kernel; [BVAbv, 2.2, 2.3 (i)]
│   ├── HilbertDiracBoundary.lean Plemelj, E^{(p)}(0±), H[∂f] = ∂H[f] [BDeS05, §4]
│   ├── HalfSpaceConjugateHarmonic.lean P ∗ f, Q ∗ f conjugate in the half space, V → H[f] [BDKDE05b, §3]
│   ├── DiracEigenBessel.lean      eigenfunctions of ∂ₓ as Bessel mode series [BDSVA, §4]
│   ├── HelmholtzBessel.lean       Δ + λ²: Bessel expansion, h²_λ, the kernel P_{λ²} [BDSVA, §5 (ii)]
│   ├── HelmholtzHardyModule.lean  h²_λ a Hilbert module; P_{λ²} → Poisson as λ → 0
│   ├── DiracEigenSzego.lean       the kernel K_λ of H²_λ and its limit λ → 0 [BDSVA, §5 (i); BVAbv, 2.3 (ii)]
│   ├── BesselFrobenius.lean       ∂ₓ − λ and Δ + λ² of Frobenius type [BDSVA, §§4–5]
│   ├── Evaluation.lean            |g(t)| ≤ C(t) ‖f‖ for the L² boundary value f
│   ├── BoundaryValuePrimitives.lean f = ∂₀ˡF = (−D_x)ˡF; D̄[f(x₀, x) − f(−x₀, x)] = 2∂₀f, harmonic [BDS82, 26.2, 26.6, 26.8]
│   ├── BoundaryValueContinuity.lean the primitive continuous up to x₀ = 0 [BDS82, 26.2]
│   ├── ReflectedDifferenceGrowth.lean the reflected difference controls both sides [BDS82, 26.6]
│   ├── BoundaryValueTempered.lean tempered boundary values, Ω̃ = ℝ^{n+1} [BDS82, 26.8]
│   ├── CauchyTransformJump.lean   c_n = ∫ 2 (1 + |z|²)^{−(n+1)/2} dz = ω_{n+1}: ω_{n+1}⁻¹ T̂ jumps by φ [BDS82, 27.7]
│   ├── CauchyTransformCharacterization.lean equal jumps ⇒ equal, off {0} × K, → 0 at ∞ [BDS82, 27.4, 27.8–27.9]
│   ├── CauchyTransformBoundaryValues.lean T̂u → ±(ω/2)u − S at x₀ = 0±; f = ω⁻¹T̂(BV f) [BDS82, 27.8–27.9]
│   ├── CauchyTransform.lean       T̂ = ∫ E(x − u) φ(u) du monogenic off supp φ, → 0 at ∞, jump c_n φ across x₀ = 0 [BDS82, 27.7]
│   ├── InnerOuterOrthogonality.lean ∫ ḡ f dσ = 0 for f inner, g outer monogenic
│   ├── SphereHilbertTransform.lean H = Π₊ − Π₋, C^± the Szegő projections, the kernels, H^±; [BDeS09]
│   ├── SphereHilbertExtension.lean f^± = ±⟨P, f⟩, H[f]^± = ⟨Q̄, f⟩; P[f] + P[H^±f] monogenic; [BDeS09, §§4–5, 7]
│   ├── SphereSmoothBoundary.lean  C[u] of a smooth u continuous on the closed ball, boundary class P u
│   ├── SpherePlemelj.lean         the principal value H[u] and the Plemelj–Sokhotzki formulae; [BDeS09, (3.2)–(3.4)]
│   ├── SphereConjugateHarmonic.lean P[f], Q[f] = P[Hf], C = ½P + ½Q, K = H, the D-transforms [BDKDE05b, §§4–6]
│   ├── SphereDTransformScheme.lean P^int, P^ext unique, h, −Γ[h] = P[D^int f], D^int, D^ext bounded self-adjoint [BDeSE06]
│   ├── HypersurfaceCauchy.lean    Clifford–Stokes, Cauchy formulas on a smooth domain, C[1] [BDeS08, §3]
│   ├── HypersurfacePlemelj.lean   H as a principal value, Plemelj–Sokhotzki, double layer [BDeS08, §§3–4]
│   ├── HypersurfaceHilbertL2.lean H bounded on L²(∂Ω), H² = 1, H* = νHν [BDeS08, §§3, 7]
│   ├── HypersurfaceRegularity.lean C[u] smooth up to ∂Ω; H, C^± preserve C^∞(∂Ω) [BDeS08, §5]
│   ├── HypersurfaceBoundaryValues.lean L² boundary values, Theorem 5.1, H₂^±(∂Ω) [BDeS08, §5]
│   ├── HypersurfaceSzego.lean     Szegő and Garabedian kernels, Propositions 6.1–6.5 [BDeS08, §§6–9]
│   ├── HypersurfaceNormalExtension.lean N = ∂ρ/|∂ρ|, F = C[Pf] − N C[P(νf)] [BDeS08, §9]
│   ├── HypersurfaceHarmonicHardy.lean ℋ₂(Ω⁺) and H₂(Ω⁺) closed in it [BDeS08, Remark 9.4]
│   ├── MetricDirac.lean           ∂_g, Δ_g, E_g, F_g, C_g as distributions; g-monogenic ⇒ g-harmonic [BDKD07b, §2]
│   ├── MetricPlemelj.lean         𝒞_g, 𝒫_g, 𝒬_g, their limits on x⁰ = 0, Plemelj–Sokhotski (3) [BDKD07b, §§3–4]
│   ├── MetricHilbertTransform.lean (P1), (P2), homogeneity, ℱ_g[f](x) = ℱ[f](Gx) [BDKD07b, §4]
│   ├── MetricRieszPrincipalValue.lean metric Riesz transforms as principal values on test functions [BDKD07b, §4]
│   ├── MetricHilbertL2.lean       𝓗_g on L²: bounded, 𝓗_g² = 1, self-adjoint, the symbol (4), the unitary 𝓗̃_g [BDKD07b, §4]
│   ├── HilbertTransformDilation.lean P(1), P(2) for a > 0, H[f(−·)](x) = −H[f](−x) [BDKD05b, §2]
│   ├── GeneralizedCauchyBoundary.lean C_p(0±, ·) = ±½P_p(∂)δ + ½H_p [BDKD05bb, Prop. 5.3]
│   ├── SpaceCauchyKernel.lean c, h, c_p, h_p of ℝ_{3,0}; Plemelj–Sokhotzki; D_xc_p = P_p(∂)δ [BDKD06c, §§4, 5.2]
│   └── SpaceHardyHalfSpace.lean H²(ℝ³₊; ℝ₃) ≅ H²(ℝ²; ℝ₃), non-tangential limits [BDKD06c, §2.3]
├── FunctionTheory/
│   ├── LaurentExponentialKernelEquations.lean ∂_{uᵢ}H + ∂_{yᵢ}G = 0, G(u, y) = ∫₀¹ H(su, y) ds [BDS82, 15.8.4–15.8.5]
│   ├── LaurentExponentialKernelUniqueness.lean (15.5) and H(0, y) = E(y) determine H [BDS82, 15.8.4]
│   ├── PointResidue.lean          ∫ g dσ f = ∑_k ⟨G_k, I*B_k⟩: the residue by Taylor and Laurent coefficients [DSS92, IV.6.3.1]
│   ├── LaurentExponentialKernelEstimate.lean |H(u, y)| ≤ C (1 + |u|/|y|)^{n−1} e^{|u|/|y|}/|y|^{n−1} [BDS82, 15.8.6]
│   ├── LaurentKernelEstimate.lean |qₖ(u, y)| ≤ C bₖ |u|ᵏ/|y|^{k+n−1}; H(u, ·) monogenic, → 0 at ∞ [BDS82, 15.8]
│   ├── MonogenicFueterTaylor.lean f = ∑_k (1/k!) ∑_l V_l ∂_l f(0) on a ball [DSS92, II.3.3.2]
│   ├── Runge.lean                 Runge: polynomials near K; poles in the holes; open sets; outside K [18.4–18.20]
│   ├── OuterBasis.lean            M⁻(k) spanned by ∂_{i₁}⋯∂_{iₖ} E [BDS82, 12.1.6]
│   ├── RungeAnnihilatorComponents.lean g ⋆ E = 0 on the components of ω meeting K [BDS82, 18.19–18.20]
│   ├── InnerFlux.lean             V(x) = ∑ (∏ −x_{iⱼ})/k! (−σ⁻¹) ∫ ∂ᵢE dσ V [DSS92, II.1.5.7 (i)]
│   ├── TaylorCoefficientFlux.lean D^k f(x₀)(w) = (−1)^{k+1}σ⁻¹ ∫ D^kK(y − x₀)(w) dσ f; (12.2)–(12.3) [BDS82, 12.1.2]
│   ├── OuterTermFlux.lean         Q_k f = ∫ (k-th term of E(x − y)) dσ f; ‖Q_k f‖ ≤ C(…)(R/|x|)^{k+n} sup ‖f‖ [BDS82, 12.1.4]
│   ├── CauchyKernelPartialHarmonic.lean ∂ᵢE = H_{k+1}/|x|^{n+2k}; |x|²DH_{k+1} = (n+2k)xH_{k+1}; δₜₗ [BDS82, 11.4.4, 11.5.3]
│   ├── HartogsRosenthal.lean      K null, Kᶜ without bounded components: polynomials dense in C(K) [BDS82, 18.17]
│   ├── CKPrimitive.lean           ∂₀ F = G with F monogenic on domains normal in x₀; harmonic = F₁ + F₂ [BDS82, 20.3, 28.2]
│   ├── OuterMonogenicCK.lean      F homogeneous of degree −n − s off 0 is ∑_j I[CK(x^j M_{s−j})], generalized powers, n ≥ 2 [DSS92, III.2.3 (5)]
│   ├── CKInversion.lean           (∂₀ + D)(I f)(x) = −|x|^{−n−3} x ((∂₀ + D) f)(x̄/|x|²), I f = x̄/|x|ⁿ⁺¹ f(x̄/|x|²) [DDG23, (3.2)]
│   ├── FunkHeckeIntegrable.lean   Funk–Hecke for integrable profiles; (4.9) for α > −1 [DSS92, III.4.3, (4.9)]
│   ├── CKSpatialPrimitive.lean    ∂ⱼ F = G and ∂^α F = G with F monogenic on normal domains [BDS82, 20.4–20.5]
│   ├── CKNormalPrimitive.lean     x_d-normal Ω: ∂₀f = g, ∂ⱼf = g, ∂^α f = g with f monogenic [BDS82, 20.2–20.5]
│   ├── MultipleTaylor.lean        ∑_α x^α a_α → f(x) absolutely for |x| < (√2 − 1) R; multiple Laurent series [BDS82, 11.5.3, 12.2.3]
│   ├── FueterSeriesCoefficients.lean ∂^α(∑ V_α a_α)(0, c) = α! a_α; the Fueter series is the Taylor series [BDS82, 11.3.7]
│   ├── CauchyKernelFueterExpansion.lean E(y − x) = ∑ (1/k!) ∑ V_l(x) W_l(y) = ∑ (1/k!) ∑ W_l(y) V_l(x) [BDS82, (11.10)–(11.11)]
│   ├── FueterCombinationSums.lean F(a + q) = ∑_α V_α(q) ∂^α F(a); E(y − x) = ∑_α V_α(x) W_α(y) [BDS82, §11]
│   ├── CauchyKernelTerms.lean     K_{k,m+1,y} of (11.8), |K_k(x)| ≤ C(1 + k²)|x|ᵏ; W_l monogenic, homogeneous [BDS82, 11.4.2–11.4.3]
│   ├── MultipleLaurentUnique.lean the multiple Laurent series is unique, coefficients and outer degree parts [BDS82, 12.2.3]
│   ├── ConjugateHarmonic.lean     smooth conjugate harmonics V = F₁ − F₂, and V = −∂ₓH, on normal domains [BDS02, Theorem 1]
│   ├── HarmonicPotentialField.lean conjugate harmonics, the structure theorem, (1.4), (3.2) [BD03, §§1–3]
│   ├── SphericalConjugateHarmonic.lean r²Δ = (E + Γ)(m − 2 + E − Γ); spherical monogenics from harmonics [BDeS04]
│   ├── SphericalConjugatePotential.lean spherical conjugate harmonics on radially normal domains; [BDeS04, Theorem 3, Corollary 4]
│   ├── MultivectorPoincare.lean Helmholtz, Poincaré and dual Poincaré lemmas, Theorems 5.8–5.9 [BDS05, §§5–6]
│   ├── CliffordHeaviside.lean      ix, P^± = ½(1 ± iω), W(ix) = W(r)P⁺ + W(−r)P⁻ [BDeSS05, §§2–3]
│   ├── CliffordHeavisideIntegral.lean ℂ_m-valued integrals on ℝᵐ reduced to the line: Types 1 and 2 [BDeSS05, §3]
│   ├── CliffordOrthogonalPolynomials.lean K_n(ix), L_n^{(α)}(ix), φ_n(ix) orthogonal on ℝᵐ [BDeSS05, §§4–6]
│   ├── RadialConjugate.lean       u + x ∧ ∫₀¹ s^{m−2} ∇u(sx) ds monogenic for u harmonic, Ω star-shaped
│   ├── DiracSolvabilityOpen.lean  D f = g, f D = g, Δ u = h on any open Ω [BDS82, 19.2]; Mittag-Leffler [21.2–21.5]
│   ├── SpinorFormsOpen.lean       Theorems 4.2, 4.4 on Ω; Poincaré on star-shaped Ω [DSS92, IV.4]
│   ├── MittagLefflerCover.lean    f = Gₐ + hₐ near a ∈ S, S without limit point; 12.3.6 from 21.5 [BDS82, 21.1, 21.5]
│   ├── LaurentAnnulus.lean        f = ∑ A_k + ∑ x B_k/|x|^{n+1+2k} in an annulus, about a point; poles, residues [BDS82, 12.2–12.4]
│   ├── PuncturedLaurentGrowth.lean exponential type ⇒ Laurent coefficients O((1+η)^k/(k! R₁^k)), O(((1+η)R₂)^k/k!) [BDS82, 32.11.3]
│   ├── LaurentAnnulusBounds.lean  ‖Aₖ|_S‖ ≤ K(1+δ)ᵏ/R₂ᵏ, ‖(xBₖ)|_S‖ ≤ K((1+δ)R₁)ᵏ; with 1 − η iff beyond [BDS82, 32.2, 32.7]
│   ├── LaurentSingularPoints.lean pole of order p iff B_k = 0 for k ≥ p; essential iff no order; order p + 1 iff O(|x−a|^{−n−p}) [BDS82, 12.3.1–12.3.2]
│   ├── LeftMeromorphic.lean       removable ⇔ bounded; left meromorphic, left entire; f = g + ∑ singular parts [BDS82, 12.3]
│   ├── PuncturedLaurent.lean      f on ℝ^{n+1} ∖ {0} = g₁(x) + x g₂(x/|x|²)/|x|^{n+1}, g₁, g₂ entire [BDS82, 32.10.3]
│   ├── LaurentSplitting.lean      f = f₁ + f₂, f₁ monogenic in B(0, R₂), f₂ outside B(0, R₁), → 0; a weighted adjoint [BDS82, 13.12]
│   ├── PolymonogenicFundamentalSolution.lean Dᵏ g_k = g_k Dᵏ = δ, g_k = x₀^{k−1}/(k−1)! · x̄/(σ|x|^{n+1}) [Bra76a, §3]
│   ├── PolymonogenicCauchy.lean   Stokes, Green, Cauchy–Pompeiu and Cauchy's formula for Dᵏ on balls [Bra76a, §§2, 4]
│   ├── PolymonogenicMeanValue.lean f(a) = |B|⁻¹ ∑_{j≤k} (−1)ʲ ∫_B ((u₀ − a₀)ʲ/j!) Dʲf for D^{k+1}f = 0 [Bra76a, Theorem 5.1]
│   ├── PolymonogenicCKRegularity.lean Dᵏf = 0 ⇒ smooth, polyharmonic, analytic [Bra76a, 1.1, 4.1, 9.1 (i)]
│   ├── PolymonogenicRepresentation.lean g = g_{k+1} ∗ D^{k+1}g; regularity at infinity; [DB79, §§3–4]
│   ├── CKCauchyTransformMeasure.lean a measure is determined by its Cauchy transform; [DB79, Theorem 4.3]
│   ├── CKRegularAtInfinityLimit.lean limits of functions regular at infinity; [DB79, Theorem 3.1]
│   ├── PolymonogenicCKConvergence.lean M_k(Ω; Cl_{0,n}) complete for compact convergence; [DB78, Theorem 3.1]
│   ├── CKSubconstant.lean         |g|₀^p subconstant for g monogenic [BPdom, Remark 3.2]
│   ├── PolymonogenicBergmanModule.lean ML²_k(Ω; Cl_{0,n}): complete, reproducing kernel, separable; [DB78, §3]
│   ├── CKBallSphereMonotone.lean  ML²(∂B_R; Cl_{0,n}): sphere integrals increase, point bounds, inner product; [DB78, §4]
│   ├── CKSzegoModule.lean         ML²(∂B_R; Cl_{0,n}) complete, reproducing kernel; [DB78, Theorem 4.3]
│   ├── CKBergmanMinimal.lean      minimal-norm functions, ML²_{k+1} = ML²_k ⊕ c(sp_A(gᵢ)); [DB78, §3.3.2]
│   ├── CKBergmanNonempty.lean     G_i(Ω) nonempty, closed, convex, minimal element; [DB78, Lemma 3.1]
│   ├── CKFueterPolynomial.lean    Fueter's formula for Dᵏ, Q = ∑ (x₀ʲ/j!) z_s ∂_s DʲQ/(d−j)!; [DB78, §2.3]
│   ├── CKFueterMonogenic.lean     V_{l₁…l_q} left and right monogenic; [DB78, Propositions 2.3–2.4]
│   ├── CKTaylorFueter.lean        the Taylor series in Fueter's polynomials; [DB78, Theorem 2.2 (ii)]
│   ├── DiracEigenBergman.lean     WL₂(Ω) of eigenfunctions ∂ₓf = λf: point bounds, reproducing kernel; [BSVA, §§1–2]
│   ├── PolymonogenicNewtonianPotential.lean the Newtonian potential of D^{k+1}, a weak solution; [BP82]
│   ├── PolymonogenicNewtonianPotentialSmooth.lean smooth and D^{k+1}-monogenic off supp ρ; [BP82, Property 1]
│   ├── PolymonogenicNewtonianPotentialBound.lean |Φ| ≤ M‖ρ‖_p, Φ ∈ L^r_loc, Hölder, log-Lipschitz, Φ ∈ C^k; [BP82, 2.2, 4.10, Properties 2, 5–8]
│   ├── PolymonogenicNewtonianPotentialStrong.lean Φ ∈ C^{r+k}, D^{k+1}Φ = f for f ∈ C^r(Ω); [BP82, 5.2]
│   ├── PolymonogenicNewtonianPotentialHolder.lean Φ ∈ C^{k+1}(S̊), D^{k+1}Φ = ρ for ρ Hölder on S; [BP82, Property 4]
│   ├── PolymonogenicWeakRegularity.lean Weyl's lemma for D^{k+1}, regularity of weak solutions; [BP82, Theorem 3.8]
│   ├── CKBiregular.lean           biregular functions: Cauchy, mean value, Liouville, Weierstrass; DF = φ; [BP84]
│   ├── CKBiregularMaximum.lean    the maximum modulus theorem for biregular functions; [BP84, Theorem 2.8, Corollaries 2.9–2.10]
│   ├── CKBiregularRepresentation.lean the representation of C² functions on bi-balls; [BP86, Proposition 2.1]
│   ├── CKBiregularInhomogeneous.lean D_x f = φ, f D_y = ψ with compact support; [BP84, Lemma 3.2]
│   ├── CKBiregularAnalytic.lean   locally bounded biregular functions are real-analytic; [BP84, Theorem 2.2]
│   ├── CKBiregularBounded.lean    locally bounded biregular functions: harmonic, derivatives of limits; [BP84, 2.5, 2.12], [BPdom, 2.6, 3.6]
│   ├── CKBiregularSeries.lean     the Taylor series of locally bounded biregular functions; [BP86, 4.1, §4 (ii), 4.2]
│   ├── CKBiregularExtension.lean  the Hartogs extension of biregular functions; [BP84, 3.2, Theorem 3.3]
│   ├── CKBiregularLaurent.lean    the Laurent series of locally bounded biregular functions; [BP86, 3.1]
│   ├── CKBiregularHartogs.lean    biregular functions are real-analytic; [BP84, Theorem 2.4]
│   ├── CKBochnerMartinelli.lean   the Bochner–Martinelli kernels, D_y K₁ + K₂ D_x = 0; [BPbm]
│   ├── CKBochnerMartinelliFormula.lean the Bochner–Martinelli formula on balls, dk = δ; [BPbm, 2.2, 2.3, 3.3], [BPst, §4]
│   ├── CKBiregularSecondCauchy.lean the second Cauchy formula, mean value; [BPbm, 3.1, 3.2], [BPst, §4]
│   ├── CKLogarithmExample.lean    ∑ᵢ (ln|wᵢ| + eᵢ arg wᵢ) monogenic off the cuts; [BPst, §5]
│   ├── PolymonogenicQuaternion.lean f : ℝ⁴ → ℍ, D = ∂₀ + i∂₁ + j∂₂ + k∂₃: §§1–5, 7, 9 of [Bra76a] in its own setting
│   ├── PolymonogenicQuaternionConvergence.lean Weierstrass for Dᵏ in ℍ [Bra76b, 1.7]
│   ├── QuaternionIteratedDerivConvergence.lean all derivatives converge [BraHM, Theorem 4.1]
│   ├── PolymonogenicQuaternionSingularity.lean D D̄ = Δ; removable singularities of Dᵏ in ℍ [Bra76b, 6.1]
│   ├── PolymonogenicQuaternionCauchyIntegral.lean Cauchy-type integrals are (k)-monogenic off the sphere [Bra76b, 2.1–2.2 (i)]
│   ├── PolymonogenicAnnulusCauchy.lean Cauchy's formula for Dᵏ on an annulus; f = F₂ − F₁ [Bra76b, 3.1]
│   ├── QuaternionTaylorBall.lean    second Taylor expansion on every ball; [Bra76b, 2.1 (ii)]
│   ├── QuaternionTaylorNormal.lean  normal convergence of the Taylor series of monogenic functions
│   ├── QuaternionRightFueter.lean   Fueter's formula for right monogenic polynomials
│   ├── QuaternionKernelExpansion.lean the Cauchy kernel in Fueter's polynomials and outer functions
│   ├── QuaternionOuterSeries.lean   the Cauchy-type integral outside the ball; [Bra76b, 2.2 (ii)]
│   ├── QuaternionLaurent.lean       Laurent's expansion for Dᵏ; [Bra76b, 3.1]
│   ├── QuaternionLaurentDirac.lean  the Laurent expansion D-differentiated term by term; [Bra76b, 3.2]
│   ├── QuaternionAnnulusStokes.lean Stokes' and Cauchy's theorems on an annulus, in ℍ
│   ├── QuaternionPoles.lean         poles, residues; [Bra76b, §§4, 5, 7]
│   ├── QuaternionLaurentUnique.lean uniqueness of the Laurent expansion; [Bra76b, 3.3]
│   ├── QuaternionPrincipalPart.lean principal parts make poles of their order; [Bra76b, §5]
│   ├── QuaternionMittagLeffler.lean Mittag-Leffler's theorem for Dᵏ; [Bra76b, 5.2]
│   ├── QuaternionInfinity.lean      the core of the behaviour at ∞; [Bra78, 2.1–2.2]
│   ├── QuaternionInfinityLaurent.lean Laurent's expansion at ∞, Liouville, the converse; [Bra78, §2]
│   ├── QuaternionInfinityPoles.lean ∞ as a pole; Res(∞) and the residue theorem; [Bra78, §§3–4]
│   ├── QuaternionInfinityExamples.lean x̄x₀ᵐ/|x|⁴ and homogeneous polynomials at ∞; [Bra78, §5]
│   ├── QuaternionExponential.lean the exponential function of a quaternion variable; [Bra79]
│   ├── QuaternionBoxFlux.lean     the flux through a box, Stokes, Morera in ℍ; [BraMor, 1.1]
│   ├── QuaternionMorera.lean      the areolar derivative, Morera's theorem for Dᵏ; [BraMor, §§2–3]
│   ├── QuaternionExtendedMonogenic.lean Cauchy–Pompeiu on a ball, extended (k)-monogeneity; [BraMor, §§2, 4]
│   ├── QuaternionVolumePotential.lean −∫_B g₁(u − x) ξ(u) du monogenic off B̄; [BraMor, Proposition 2.4]
│   ├── QuaternionVolumePotentialHolder.lean DP = ξ in B for ξ Hölder; [BraMor, Proposition 2.4]
│   ├── QuaternionAreolarMollification.lean areolar Stokes, Cauchy–Pompeiu, distributional D; [BraMor, 2.1, 2.5–2.6]
│   ├── QuaternionPainleve.lean    Painlevé across x₀ = 0, Morera for Dᵏ with f ∈ C_{k−1}; [BraMor, Theorem 3.1]
│   ├── QuaternionPolyharmonicFlux.lean Δᵏf = 0 iff the fluxes of D̄Δ^{k−1}f vanish; [BraMor, Corollary of §3]
│   ├── QuaternionKernelMorera.lean Morera with the Cauchy kernel, Delanghe's converse; [BraMor, Proposition 4.2, Definition 4.1]
│   ├── QuaternionMonogenicSpace.lean F_k(Ω, ℍ) complete; f = g_k ∗ Dᵏ(φf); [BraHM, §4]
│   ├── QuaternionBergmanSpace.lean A_k(Ω, ℍ): inner product, point bound, completeness; [BraHM, §5]
│   ├── QuaternionBergmanKernel.lean the reproducing kernel of A_k(Ω, ℍ); [BraHM, §5]
│   ├── QuaternionBergmanInductiveLimit.lean the inductive limit of the A_k(Ω, ℍ); [Bra74]
│   ├── QuaternionBergmanSeparable.lean A_k(Ω, ℍ) separable; A(Ω, ℍ) separable [Bra74, Corollary 3.1]
│   ├── QuaternionBergmanBasis.lean a complete orthonormal system of A_k(Ω, ℍ); [BraHM, §6]
│   ├── QuaternionFantappie.lean   T(f) = ∫ t_T Dᵏ(fφ), the indicator of Fantappié; [BraHM, Theorem 4.2]
│   ├── QuaternionFueterPolynomial.lean Fueter's formula and [Bra76a, 6.1, 7.1] for homogeneous (k)-monogenic Q : ℝ⁴ → ℍ
│   ├── QuaternionTaylor.lean      the second Taylor expansion of (k)-monogenic f : ℝ⁴ → ℍ [Bra76a, 9.1 (ii)]
│   ├── QuaternionFueterMonogenic.lean Fueter's polynomials monogenic; [Bra76a, 9.2]
│   ├── QuaternionFueterBasis.lean   basic polynomials a basis; [Bra76a, 7.2–7.3]
│   ├── QuaternionTaylorUnique.lean  second Taylor expansion unique; [Bra76a, 9.2]
│   ├── QuaternionAnalytic.lean      analytic functions, the first Taylor expansion; [Bra76a, §8]
│   └── FueterQuaternion.lean      Fueter's theorem D_q Δ_q F = 0 in ℍ, f intrinsic holomorphic [DDG23, (1.1)]
├── Transform/
│   ├── FourierBorelTransform.lean σ₊(T) = ∫ H(u, y) dσ T monogenic off 0, → 0; σ₋(T) entire [BDS82, 32.13–32.15]
│   ├── FourierBorelGrowth.lean    ‖σ(T)(y)‖ ≤ C exp((1+ε)(|y|/R₁ + R₂/|y|)); Laurent coefficient bounds [BDS82, 32.16–32.18]
│   ├── FourierBorelCoefficients.lean σ(T) = ∑ (σ/k!)Aₖ − ∑ (σ/k!) yBₖ(y)/|y|^{n+1+2k}; 32.18 (ii) [BDS82, 32.18]
│   ├── FourierBorelConverse.lean  exponential type (R₁, R₂) ⇔ f = σ(T), R₁ ≤ R₂ [BDS82, 32.18 (i), 32.19 (i)]
│   ├── FourierBorelAnnulus.lean   R₁ > R₂: exponential type ⇔ f = σ(T), T on the annulus; strict versions [BDS82, 32.18–32.19]
│   ├── Radon.lean                 𝒫φ = ∫ P(x, t) φ(t) dt monogenic, = ∑ₖ ∫ p(x, t)ᵏ φ(t) dt in Π(R) [BDS82, 33.10–33.11]
│   ├── RadonDomains.lean          𝒫φ monogenic on Π̃(R), Π*(R) with absolutely convergent series [BDS82, 33.12]
│   ├── HyperplaneRadonHilbert.lean R[𝓗f] = i n 𝓗[R f], Propositions 5.3–5.5, Example 6.1 [BDKD07, §§5–6]
│   ├── LaplaceOrientation.lean    P± = ½(1 ∓ Ω) projections, L₊φ = F(P₊φ), L₋φ = −F(P₋φ) [BDS82, 31.16]
│   ├── Laplace.lean               L±φ = ∫ E₂,₁(t, x) φ(t) dt entire, Fφ = L₊φ − L₋φ, e^{−R|x₀|} decay [BDS82, 31]
│   ├── LaplaceEstimates.lean         |x^β ∂^α L±φ| ≤ C e^{(ε−R)|x₀|}; L₊φ(0,·) − L₋φ(0,·) = Fφ in S [BDS82, 31.3–31.5]
│   ├── LaplaceConverse.lean         f = L±u on the half spaces, u vanishing on B̄(0, R) [BDS82, 31.5]
│   ├── LaplaceConverseSchwartz.lean         u ∈ S, u = F⁻¹[f(·+0) − f(·−0)] [BDS82, 31.5]
│   ├── LaplaceBoundaryValues.lean         L₊u − L₋u → Fu; L±u = L±v ⇒ u = v; L±u₁ ± ½Fu₂ [BDS82, 31.9–31.13]
│   ├── LaplaceSplitConverse.lean         ‖L±u₁ ± ½Fu₂‖ ≤ C e^{R|x₀|}; h = split + entire [BDS82, 31.13]
│   ├── LaplaceModules.lean         α_ε; ∫ α E₂ u = L₊u; M_(r),R,k,s ⊇ Ψ_(r),k,R; ker BV = Ψ [BDS82, 31.7–31.8, 31.14–31.15]
│   ├── LaplaceDistribution.lean         LT of tempered T on x₀ ≠ 0, Theorem 31.9 [BDS82, 31.6–31.9]
│   ├── LaplaceDistributionMonogenic.lean LT of tempered T left monogenic on x₀ ≠ 0 [BDS82, 31.8]
│   ├── LaplaceDistributionSplit.lean LT of a split tempered T, (31.2) [BDS82, 31.13]
│   ├── LaplaceDistributionOrientation.lean P±T and L±T [BDS82, 31.16]
│   ├── TemperedFunctionalIntegral.lean T commutes with ∫φ, by Hahn–Banach [BDS82, 31.11]
│   ├── LaplaceDistributionBoundary.lean BV LT = FT tested against φ [BDS82, 31.11]
│   ├── LaplaceDistributionOneSided.lean the one-sided limits [BDS82, 31.10]
│   ├── LaplaceDistributionUniqueness.lean LT = 0 forces T = 0 on S [BDS82, 31.12]
│   ├── FourierDistributionIntegral.lean ∫φ FT = ⟨T, ∫φE⟩ [BDS82, 30.16]
│   ├── LaplaceDistributionSplitBoundary.lean BV LT = FT for the split transform [BDS82, 31.13]
│   ├── TemperedFunctional.lean         tempered functionals on S, ∂^αg tempered, D on them [BDS82, 5.2–5.4]
│   ├── TemperedDiracSolvability.lean D S = ∂^α g on tempered functionals [BDS82, 19.5]
│   ├── PlaneCliffordFourier.lean kernel exp(±(y ∧ x)) of 𝓕_{𝓗^±} in the plane, L¹, 𝓢, L² theory [BDeSS06, §§3–7]
│   ├── PlaneCliffordFourierSeminorm.lean the seminorms p*, p of 𝓢(ℝ²; ℂ₂) and (3) [BDeSS06, Theorem 5.2]
│   ├── CliffordHermiteMonogenicOperators.lean 𝓜 = ⨁ 𝓜_{s,k}, χ^±_{λ,κ}, Propositions 3–5, the CHM-decomposition [BDeSS06b, §§3–4]
│   ├── CliffordHermiteMonogenicDecomposition.lean the CHM-decompositions of eⱼ, x, ∂, xⱼ, ∂ⱼ [BDeSS06b, §5]
│   ├── SmoothCliffordDiracWeyl.lean the Dirac–Weyl system of smooth ℂ_m-valued functions
│   ├── FourierBesselKernel.lean J(x ∧ ξ), temperate growth, its Dirac identities [BDeSS10, §4]
│   ├── FourierBesselTransform.lean 𝓕_bes, Propositions 1–2, 𝓕_bes Γ = Γ 𝓕_bes [BDeSS10, §4]
│   ├── FourierBesselSpectrum.lean 𝓕_bes on the Clifford–Hermite functions [BDeSS10, §4]
│   ├── EvenCliffordFourierOperators.lean 𝓕_{𝓗±} = exp(−iπ/2(𝓗 ± Γ)), Q(−Γ) on the kernel [BDeSS10, §§3, 5]
│   ├── EvenCliffordFourierKernel.lean (8)–(9), Remark 1, Theorem 1 on 𝒟 [BDeSS10, §§5–6]
│   ├── EvenCliffordFourierClosedForms.lean (11)–(12), the kernels for m = 2, 4, 6 [BDeSS10, §6]
│   ├── EvenCliffordFourierSchwartz.lean Theorem 1 on 𝓢, a.e. and in L² [BDeSS10]
│   ├── CylindricalFourierKernel.lean e^{x ∧ ξ} = cos + (x ∧ ξ) sinc, Proposition 1 [BDeSS10b, §4.1]
│   ├── CylindricalFourier.lean 𝓕_cyl, Theorem 2, Proposition 2 [BDeSS10b, §4.2]
│   ├── CylindricalFourierSpectrum.lean 𝓕_cyl on the Clifford–Hermite functions via ₁F₁ [BDeSS10b, §4.3]
│   ├── CylindricalFourierHermite.lean 𝓕_cyl of the generalized Clifford–Hermite basis via ₂F₂ [BDeSS08]
│   ├── CylindricalFourierSphere.lean δ(r − 1)f(ω), spherical monogenics, the geodesic triangle [BDeSS10b, §5]
│   ├── FourierInverse.lean         φ(t) = (2π)⁻ⁿ ∫ exp(−tₙxₙeₙ) ⋯ exp(−t₁x₁e₁) Fφ(x) dx [BDS82, 30.4]
│   ├── FourierRightInverse.lean         F(F⁻¹ψ) = ψ for test functions [BDS82, 30.4]
│   ├── FourierIterated.lean         F = F₁ ∘ ⋯ ∘ Fₙ, Fⱼ⁻¹Fⱼ = id slotwise [BDS82, 30.2–30.3]
│   ├── FourierDecay.lean          |x^β ∂^α Fφ(x)| bounded for φ ∈ C_c^∞: Fφ|ℝⁿ ∈ S [BDS82, 30.8–30.9]
│   ├── FourierGrowth.lean         |x^β ∂^α Fφ(x)| ≤ C e^{(R+ε)|x₀|} on ℝ^{n+1} [BDS82, 30.9–30.10]
│   ├── ExponentialExpansion.lean  E = ∑ H_S L_S; ‖D_t^N L_S‖ ≤ C(t) e^{|t||x₀|}(1 + x₀²)^{N+1} [BDS82, 15.4]
│   ├── FourierCompactDistribution.lean         FT of compactly supported T, ‖FT‖ ≤ C(1+‖x‖)^k e^{R|x₀|} [BDS82, 30.18]
│   ├── FourierDistributionMonogenic.lean FT left entire, the unique extension of T̃ [BDS82, 30.17]
│   ├── ElementaryFunctionsComplements.lean right Gaussian extensions; A, B bounded; ∂_{x₀}E₂ = −|t|E₂ [BDS82, 15.1, 15.4]
│   ├── FourierPaleyWiener.lean         growth bounds of Fφ ⇔ supp φ ⊆ B̄(0, R) [BDS82, 30.11]
│   ├── FourierSchwartz.lean         F⁻¹F = FF⁻¹ = id on L¹ and on rapidly decreasing functions [BDS82, 30.4]
│   ├── FourierSchwartzAutomorphism.lean         F: S → S bijective, inverse F⁻¹ [BDS82, 30.4]
│   ├── FourierSchwartzContinuity.lean         p_k(Fw) ≤ C p_{k′}(w): F a topological automorphism [BDS82, 30.4]
│   ├── FourierSlotSchwartz.lean         Fⱼ⁻¹Fⱼ = FⱼFⱼ⁻¹ = id on S, p_k(Fⱼw) ≤ C p_{k′}(w) [BDS82, 30.3]
│   ├── FourierTestFunctionContinuity.lean         F, F⁻¹ : D_K → S continuous through the seminorms [BDS82, 30.2–30.4]
│   ├── SmoothFunctionSeminorms.lean p_{s,k} = sup_{|α|≤k} sup_{K_s} ‖∂^αφ‖; D ⊂ S ⊂ E, E* → S* → D* [BDS82, 6.1–6.3]
│   ├── FourierRightLinear.lean         F(w c) = (F w) c for w integrable [BDS82, 30.3]
│   ├── FourierLeftLinear.lean         (c w)F = c (wF) for w integrable [BDS82, 30.5]
│   ├── FourierTestFunctionLinear.lean         F(w c) = (F w) c, (c w)φF = c (wφF), also for Fⱼ, on test functions [BDS82, 30.3–30.5]
│   ├── FourierRight.lean          φF = ∫ φ(t) exp(t₁x₁e₁)⋯ dt, inversion and continuity [BDS82, 30.5–30.6]
│   ├── FourierPaleyWienerExistence.lean         f of the growth class is Fu, supp u ⊆ B̄(0, R) [BDS82, 30.11]
│   ├── FourierCalculus.lean         F(∂ᵢφ) = −xᵢeᵢS₁⋯Sᵢ₋₁Fφ, F(eᵢφ), F(tᵢφ), shifts [BDS82, 30.7]
│   ├── FourierInversion.lean         φ(t) = (2π)⁻¹ ∫ exp(−t x e) F_e φ(x) dx, e² = −1 [BDS82, 30.3]
│   └── Fourier.lean               Fφ(x) = ∫ E(t, x) φ(t) dt is entire, unique from x₀ = 0 [BDS82, 30.8]
├── AnalyticFunctional/
│   ├── TraceBound.lean        bounded L² traces of a monogenic function inside, outside the ball converge; the norm on the ball
│   ├── TracePairing.lean      ∫_S ḡ₁(rω) g₂(rω) dσ → (f₁, f₂); ∫_B f̄ g = ∫₀¹ r^{n−1} ∫_S f̄ g dσ dr [BDS82, 29.6–29.7]
│   ├── RadialMeans.lean       ∫_{∂B_r} |g|₀² dS bounded: closed under f + gλ; |pairing| ≤ ½(sum) [BDS82, 24.13, 24.16]
│   ├── RadialMeansPairing.lean    ∫_{∂B_r} |g|₀² dS ↑; (f, g)_R = lim, Hermitian, definite [BDS82, 24.13–24.17]
│   ├── RadialMeansCompleteness.lean ‖g‖_R = 2^{n/2}‖F‖; Cauchy in ‖·‖_R ⇒ convergent in ML₂ [BDS82, 24.16–24.17]
│   ├── RadialMeansHarmonic.lean   H^h(∂B): ∫_{∂B_r} u² dS monotone; (u, v)_R positive definite [BDS82, 24.16–24.17]
│   ├── RadialMeansHarmonicCompleteness.lean H^h(∂B) complete: Cauchy for (·,·)_R ⇒ convergent [BDS82, 24.16]
│   ├── AnalyticFunctionalsZero.lean ∫ u D(φf) = 0 on M(Ω) ⇔ u = 0 off a compact K' ⊆ Ω [BDS82, 22.10]
│   ├── SphericalTransformSeries.lean s g = −∑ B̄ₖ for g = ∑ I* Bₖ outside a ball; the weighted series [BDS82, 13.8–13.11]
│   ├── SphericalTransformDirac.lean the printed s f: right monogenic, s(y, u) monogenic, ∫ ḡ dσ s(y, u) = −s g outside a ball [BDS82, 13.2–13.10]
│   ├── SphericalKernelGegenbauer.lean s(y, u) = ∑ … K_{k,m+1,y}(u/|u|²)u (13.1), (13.3) [BDS82, 13.2]
│   ├── SphericalKernelConvergence.lean (13.2), (13.4) normally convergent in (y, u) [BDS82, 13.2]
│   ├── SphericalKernelFueter.lean s(y, u) = ∑ … Φ(∑ W_α(y)V_α(x)) u (13.2), (13.4) [BDS82, 13.2]
│   ├── SphericalTransformAdjoint.lean s f right monogenic in the inverted annulus; f̃ = (I* f)‾ [BDS82, 13.9–13.12]
│   ├── SphericalTransformDoubleAdjoint.lean f̃ right monogenic, f̃̃ = f through the reversion mirror of 13.12 [BDS82, 13.13]
│   ├── SphericalTransformNormal.lean summable bounds, locally uniform convergence of the series [BDS82, 13.10–13.12]
│   ├── SphericalTransformUnweightedNormal.lean ∑ s(T_k f)/k! normally convergent, n ≥ 3 [BDS82, 13.10]
│   ├── SphericalTransformOuterNormal.lean ∑ s(I*B_k) normally convergent, n ≥ 3 [BDS82, 13.11]
│   ├── SphereTrace.lean       f|_S = ∑ (A_k + x B_k)|_S with O(rᵏ) terms, and conversely [BDS82, 28.7]
│   ├── SphereAnalyticTrace.lean   analytic in the charts of S ⇔ trace of a monogenic function on an annulus [BDS82, 28.5]
│   ├── SphereAnalyticRestriction.lean analytic at the points of S ⇒ trace of a monogenic function on an annulus [BDS82, 28.4–28.5]
│   ├── SphereAnalyticExpansion.lean analytic on S ⇔ ∑ (A_k + x B_k)|_S with O(rᵏ) terms [BDS82, 28.7]
│   ├── SphereManifoldAnalytic.lean ContMDiff ω on S^n ⇔ the other readings; 28.4, 28.7 with the source's hypothesis [BDS82, 28.4–28.7]
│   ├── SphereAnalyticModule.lean  a(S^n) as a right module, trace injective on germs [BDS82, 28.5]
│   ├── SphereGermLimit.lean   M(S^n) = lim ind of germs ≅ a(S^n) [BDS82, 28.5]
│   ├── SphereAnalyticInner.lean   the inner product on a(S^n) as a flux, positive, Parseval for 28.7 [BDS82, 28.10–28.11]
│   ├── SphereAnalyticFunctionalsRepresentation.lean T = T_{T̂} [BDS82, 28.6]
│   ├── SphereAnalyticFunctionalsLaurent.lean the Laurent decomposition (28.2) of T̂ [BDS82, 28.6]
│   ├── SphereSmoothExpansion.lean rapidly decreasing (A_k, B_k) ⇒ C^∞ on S^n [BDS82, 28.9 (ii′)]
│   ├── SphereSmoothConverse.lean  C^∞ on S^n ⇔ rapidly decreasing expansion [BDS82, 28.9 (ii′)]
│   ├── SphereSmoothHarmonic.lean  C^∞ on S^n ⇔ rapidly decreasing harmonic expansion [BDS82, 28.9 (ii)]
│   ├── SphereFunctionalExpansion.lean monogenic off S ⇔ subexponential expansions [BDS82, 28.9 (iv′)]
│   ├── AnalyticFunctionals.lean   T_u f = ∫ u D(φf), independent of φ; f(a) through E(a − t) [BDS82, 22.4–22.11]
│   ├── AnalyticFunctionalsBidual.lean |T_u f| ≤ C sup |u|; T_u f₁ = T_u f₂ ∀u ⇒ f₁ = f₂ [BDS82, 23.1–23.2]
│   ├── AnalyticFunctionalsCauchy.lean |T_u f| ≤ C sup |f|; T_{∂ᵢu} f = −T_u(∂ᵢ f); T_u f = −∫ u dσ f [BDS82, 22.5–22.8]
│   ├── AnalyticFunctionalsDerivatives.lean ⟨T_{∂^β u}, f⟩ = (−1)^{|β|}⟨T_u, ∂^β f⟩; indicatrix of ∂^β f(a) [BDS82, 22.6–22.7]
│   ├── AnalyticFunctionalsSphere.lean ⟨T_f, φ⟩ on S^n; ⟨T_f, E(x − ·)⟩ = f(x); injective [BDS82, 28.6]
│   ├── SphereAnalyticFunctionals.lean T̂ monogenic off S^n, → 0 at infinity [BDS82, 28.6]
│   ├── AnalyticFunctionalsSurjective.lean 𝕋 = T_f, f(a) = 𝕋(E(a − ·)) monogenic, unique [BDS82, 23.2–23.3]
│   └── AnalyticFunctionalsMeasure.lean T f = ∫ dμ f; F = −μ⋆E indicatrix; (22.1) [BDS82, 22.2–22.3]
├── GeneralizedPower/
│   ├── FueterSceGeneralizedCK.lean Δᵐ[f(x₀ + x)] = γ_m GCK[f⁽²ᵐ⁾], n = 2m + 1, f intrinsic holomorphic [DDG23, Theorem 4.2]
│   ├── GeneralizedCKAppell.lean   ∂₀ GCK[f₀] = ½(∂₀ − D) GCK[f₀] = GCK[f₀′] near the axis [DDG23, (4.8) ii)]
│   ├── FueterSceGlobal.lean       Δᵐ(x₀ + x)ˡ = γ_m ∏(ℓ − i) Q_{ℓ−2m} on ℝⁿ⁺¹, Δᵐ(x₀ + x)^{−(j+1)} ∝ ∂₀ʲ E and I[∂₀ʲ E] = ∏(−n − i) Q_j off 0 [DDG23, Theorem 4.4]
│   ├── GeneralizedCKMonomialPlaneWave.lean ∏_{i<j}(−n − i) ∫ (x₀ + ⟨x, ω⟩ω)^{−n−j} dσ(ω) = sgn(x₀)ⁿ⁺¹ σ ∂₀ʲ E near the axis off 0 [DDG23, Remark 5.5]
│   ├── FueterScePositivePower.lean Δᵐ[(x₀ + x)^ℓ] = γ_m ∏_{i<2m}(ℓ − i) Q_{ℓ−2m}, n = 2m + 1; GCK[x₀ᵏ] = Q_k [DDG23, Theorem 4.4]
│   ├── FueterSceQianGeneralizedCK.lean τₙ[xˡ] = λₙ/(n−1)! GCK[∂₀^{n−1} x₀ˡ], every n, from Theorem 4.4 [DDG23, Theorem 4.7]
│   ├── FueterSceQianLaurent.lean  τₙ[f] = λₙ/(n−1)! GCK[∂^{n−1} f] on Laurent series [DDG23, Theorem 4.7]
│   ├── FueterSceQianHolomorphic.lean τₙ[f] = λₙ/(n−1)! GCK[∂^{n−1} f] for intrinsic holomorphic f [DDG23, Theorem 4.7]
│   ├── SliceMonogenic.lean        f(u + vω) = α + ωβ; SM(Ω_D) ≅ H(D) ⊗ Cl_{0,n}; S = S_C ∘ C [DDG23, Theorems 2.4, 2.6]
│   ├── SliceFueterSce.lean        Δᵐ : SM(Ω_D) → AM(Ω_D), n = 2m + 1 [DDG23, p. 8, Theorems 2.6, 3.3]
│   ├── SliceRadon.lean            Ř : SM(Ω_D) → M, GCK = Ř ∘ S [DDG23, Definition 5.1, (5.1)]
│   ├── SliceFueterSceGeneralizedCK.lean Δᵐ ∘ S = γ_m GCK ∘ ∂^{2m} on A(Ω₁) ⊗ Cl_{0,n} [DDG23, (4.2)]
│   ├── SegalBargmannFueterSce.lean τₙ ∘ S ∘ e^{Δ/2} = γ_m GCK ∘ ∂^{2m} ∘ e^{Δ/2}, n odd [DDG23, Theorem 6.7]
│   ├── SliceBargmannBasis.lean    a Hilbert basis of H_s, the weighted S_C[z^k e^{−z²/4}] [DDG23, Theorem 6.3]
│   ├── Derivative.lean            ∂₀CK(|x|^α P_k) = −α CK(x|x|^{α−2} P_k), ∂₀CK(x|x|^β P_k) = (n + 2k + β) CK(|x|^β P_k) [DSS92, III.2.3]
│   ├── Kelvin.lean                J[CK(|x|^α P_k)] = −CK(x|x|^{−n−1−α−2k} P_k), J[CK(x|x|^β P_k)] = CK(|x|^{−n−1−β−2k} P_k) [DSS92, III.2.3 (2.11)]
│   ├── GeneralizedCKKelvin.lean   I GCK[f₀] = GCK[sgn(x₀)ⁿ⁺¹ x₀⁻ⁿ f₀(1/x₀)], I[∂₀ʲ E] = ∏_{i<j}(−n − i) GCK[x₀ʲ] [DDG23, Lemma 4.5, (4.4)]
│   ├── Integral.lean              ∫₀^∞ tᵅ E_k(x₀ + t, x) dt = σ(α+1) CK(|x|^γ P_k) − σ(α) CK(x|x|^{γ−1} P_k) [DSS92, III.3.2]
│   ├── IntegralInversion.lean         ∫₀^∞ tᵅ E_k(x₀ − t, x) dt on {|x₀| < |x|}; Λ⁻_{n−2+2k−α} = JΛ_α [DSS92, III.3.2]
│   ├── IntegralContinuation.lean         Λ_α continued in α by (3.5); residues give the generalized powers [DSS92, III.3.2]
│   ├── IntegralPoles.lean         σ(α) meromorphic, first-order poles at −2l−1, 2a−1+2l [DSS92, III.3.2]
│   ├── RieszKernelPoleValues.lean R^{(α)} through its singularities in α [DSS92, III.5.3]
│   ├── Continuation.lean          CK(|x|^γ P_k), CK(x|x|^γ P_k) = combinations of Λ^±, monogenic on {x ≠ 0} [DSS92, III.3.2]
│   ├── ContinuationHomogeneous.lean         the continuations to {x ≠ 0} are homogeneous, G(tx) = t^{γ+k} G(x), n ≥ 2 [DSS92, III.2.3 (2)]
│   ├── ContinuationDerivative.lean         ∂₀ G_I^α = −α G_O^{α−2}, ∂₀ G_O^β = (n + 2k + β) G_I^β on {x ≠ 0}, n ≥ 2 [DSS92, III.2.3 (6)]
│   ├── ContinuationKelvin.lean         J G_I^α = −G_O^{−n−1−α−2k}, J G_O^β = G_I^{−n−1−β−2k} on {x ≠ 0}, n ≥ 2 [DSS92, III.2.3, (2.11)]
│   ├── OuterSpherical.lean           CK(x|x|^{−n−1−2l−2k} P_k) = −J[(−1)ˡ CK(x^{2l} P_k)], monogenic off the origin, n ≥ 2 [DSS92, III.2.3 (5)]
│   ├── CauchyTypeIntegral.lean    ∫₀ᴿ f(t) E_k(x₀ ± t, x) dt monogenic off {(∓t, 0)}; ∂₀ and D of it, (3.2) [DSS92, III.3.1]
│   ├── CauchyTypeIntegralAxial.lean (3.1), (3.3): the Cauchy type integral in polar form [DSS92, III.3.1]
│   ├── FueterSceNegativePower.lean Δᵐ[(x₀ + x)^{−(j+1)}] = (−4)ᵐ (m!)² (−1)ʲ/j! ∂₀ʲ (x̄/|x|ⁿ⁺¹), n = 2m + 1 [DDG23, Theorem 4.4]
│   ├── FueterSceQianFourier.lean F⁻¹[(2π|ξ|)^{n−1} F[x^{−k}]] = P^{(−k)}, 1 ≤ k ≤ n, every n [DDG23, Theorem 4.4]
│   ├── PlaneWave.lean             ∫ ψ_ω(⟨x, ω⟩^α) P_k dσ = r^α (λ_k(Re t^α) − λ_{k+1}(Im t^α) ξ) P_k on x₀ = 0 [DSS92, (4.9)]
│   ├── PlaneWaveCK.lean           ∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) P_k dσ = λ_k CK(|x|^{α−k} P_k) − λ_{k+1} CK(x|x|^{α−k−1} P_k) on {0 < x₀ < |x|} [DSS92, (4.11)]
│   ├── PlaneWaveNegative.lean     (4.11) for −1 < α ≤ 0, through continuity up to x₀ = 0 by dominated convergence [DSS92, (4.11)]
│   ├── PlaneWaveNegativeLower.lean    (4.11) below x₀ = 0 for −1 < α ≤ 0 [DSS92, (4.11), lower signs]
│   ├── PlaneWaveBoundaryValue.lean C_α(P_k)(x₀, x) → boundary values as x₀ → 0±, α > −1 [DSS92, III.4.3]
│   ├── PlaneWaveLower.lean         ∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) P_k dσ = λ_k CK(|x|^{α−k} P_k) + λ_{k+1} CK(x|x|^{α−k−1} P_k) on {−|x| < x₀ < 0} [DSS92, (4.11)]
│   ├── PlaneWaveHalfSpace.lean         (4.11) on {±x₀ > 0, x ≠ 0} through the continued generalized powers [DSS92, (4.11)]
│   ├── PlaneWaveRecurrence.lean         (α+1)λ_{k+1}(Re t^α) = (α+1−k)λ_k(Re t^{α+1}), … [DSS92, Corollary 4.3.4]
│   ├── PlaneWaveConstants.lean         λ_k(Re t^α), λ_{k+1}(Im t^α) in closed form through Γ [DSS92, (4.17)]
│   ├── PlaneWaveGamma.lean         λ_k(Re t^α), λ_{k+1}(Im t^α) as Gamma quotients [Som88, p. 109]
│   ├── PlaneWaveCauchyType.lean   C_α(P_k) = ±λ_k(Re t^α)/σ(η+1) ∫₀^∞ t^η E_k(x₀ ± t, x) dt on ±x₀ > 0 [Som88, Theorem 1]
│   ├── PlaneWaveConstantsNegative.lean    recurrences, (4.17), Gamma forms and Sommen's ratio for α > −1 [DSS92, Cor. 4.3.4, (4.17)]
│   ├── PlaneWaveCauchyTypeNegative.lean C_α(P_k) = ±λ_k/σ(η+1) Λ^±_η in every window k − 1 < α < k, α > −1 [Som88, Theorem 1]
│   ├── PlaneWaveCauchyTypeImaginary.lean (4.14) through Im t^α [DSS92, III.4.3]
│   ├── SommenRatioNegative.lean   Theorem 4.3.1 for −1 < α < 0, every k; Sommen's ratio by positive-argument Gamma identities [DSS92, Th. 4.3.1]
│   ├── PlaneWaveConstantsEntire.lean         C_j(α), S_j(α) entire; Lemma 4.3.7 [DSS92, (4.17), Lemma 4.3.7]
│   ├── PlaneWaveConstantsNegativeZeros.lean    C_k(−ℓ), S_k(−ℓ) = 0 exactly as in Lemma 4.3.7 [DSS92, III.4.3]
│   ├── PlaneWaveNegativeInteger.lean    (4.11) for every real α; Theorem 4.3.8 at −ℓ, −ℓ−1 [DSS92]
│   ├── CauchyKernelPlaneWaveNegative.lean E/A_{n+1} = ±(−1)^{n/2}(n−1)!/(2(2π)ⁿ) ∫ (⟨x, ω⟩ − x₀ω)^{−n} dσ [DSS92, Thm 4.3.9]
│   ├── PlaneWaveReflection.lean   ∫ ψ_ω(f(z)) h at p = c ∫ ψ_ω(f*) h at −p; E = −σ(S⁰)⁻¹ ∫_{S⁰} ψ_ω(z^{−1}) ω [DSS92, III.4]
│   ├── PlaneWaveInteger.lean         C_{k+2s}(P_k) = (−1)^s λ_k(t^{k+2s}) CK(x^{2s} P_k) on ℝ^{n+1} [DSS92, Theorem 4.3.6]
│   ├── PlaneWaveGlobal.lean       x̄/|x|ⁿ⁺¹ = sgn(x₀)ⁿ⁺¹/σ ∫ (x₀ + ⟨x, ω⟩ω)⁻ⁿ dσ(ω) for x₀ ≠ 0; Theorem 5.3 on balls [DDG23; Som88]
│   ├── PlaneWaveVekua.lean        plane waves and the Vekua system [DSS92, III.4.1]
│   ├── GeneralizedCKCauchyPlaneWave.lean x̄/|x|ⁿ⁺¹ = sgn(x₀)ⁿ⁺¹/σ ∫ (x₀ + ⟨x, ω⟩ω)⁻ⁿ dσ(ω) near the axis off 0 [DDG23, Remark 5.5]
│   ├── GeneralizedCKCauchyKernel.lean ∂₀ʲ (x̄/|x|ⁿ⁺¹) = GCK[(sgn x₀ |x₀|⁻ⁿ)⁽ʲ⁾] near the axis off 0 [DDG23, Proposition 4.6 (4.3)]
│   └── Expansion.lean             CK(f) = ∑ CK(|x|^{α−k}A_k) + CK(x|x|^{α−k−1}B_k) on a cone, f homogeneous [DSS92, Thm 2.3.3]
├── GeneralizedTaylor/
│   ├── LaurentCoefficient.lean    ρ^{k+n−1} ∫ φ(t) Eₖ(t, ρξ) dt → −c_{n,k} φ(0) ξ Pₖ(ξ) [DSS92, II.5.4]
│   ├── LaurentCoefficientLimit.lean    ρ^{p−1}(⟨ϕ¹, f²⟩ + ⟨ϕ², f¹⟩) → f²₀(φ) [DSS92, II.5.4]
│   ├── CauchyTransform.lean       the Cauchy transform of order k [DSS92, Thm 5.4.4]
│   ├── CauchyTransformParts.lean    its two parts and Theorem 5.4.2 [DSS92, Thm 5.4.4]
│   ├── LaurentOrder.lean          generalized Laurent functions of order k, ⊕ direct [DSS92, Def 5.3.3, Thm 5.3.4]
│   ├── LaurentCoefficientSum.lean    Theorem 5.4.5 for finite sums of Cauchy transforms [DSS92]
│   ├── TubeCauchy.lean            Cauchy's theorem on tubes about the axis [DSS92, II.5.4]
│   ├── CKOrderTest.lean           ψ = T_k⁻¹(φ) for polynomial φ, (5.5)–(5.6) [DSS92, II.5.4]
│   ├── LaurentCoefficientTube.lean    Theorem 5.4.2 through the tubes [DSS92, II.5.4]
│   ├── LaurentCoefficientContinuous.lean    Theorem 5.4.2 for continuous φ [DSS92, II.5.4]
│   ├── CKOrderEntire.lean         GCK_k of entire φ, monogenic [DSS92, II.5.1]
│   ├── CKOrderAnalytic.lean       GCK_k of a power series about t₀ [DSS92, II.5.1]
│   ├── LaurentCoefficientEntire.lean    the flux continuous in φ [DSS92, II.5.4]
│   ├── LaurentCoefficientAnalytic.lean    Theorem 5.4.2 for analytic and entire φ [DSS92, II.5.4]
│   ├── CKOrderSeries.lean         the centre-free GCK_k series, glued over centres [DSS92, II.5.4]
│   ├── LaurentCoefficientSeries.lean    Theorem 5.4.2 for analytic φ, several centres [DSS92, II.5.4]
│   ├── CauchyKernel.lean          E_k(x) = x̄ P_k(x)/|x|^{n+1+2k} = (−1)ᵏ I[P_k], monogenic off 0 [DSS92, III.3.1]
│   ├── EigenTaylor.lean           analytic D f = λ f: f = ∑ₖ E_k(−λx) P_k(x) near 0 [DSS92, III.2.4]
│   ├── Series.lean                  f = ∑_k Π(k) f locally uniformly on a ball in ℝ^a × ℝ^b [DSS92, II.5.2.2]
│   ├── Coefficient.lean                  t^{−k} f_k(t x, y) → T_k(f)(x, y) on a ball in ℝ^a × ℝ^b [DSS92, II.5.2.2 (ii)]
│   ├── Uniqueness.lean                  T_k(f) = T_k(g) near the axis ⇒ f = g on the ball [DSS92, II.5.2.2 (ii)]
│   ├── Decomposition.lean                  f = ∑ h_k, h_k ∈ T_k ⇒ h_k = f_k on the ball; the T_k independent, (f_k)_j = δ_{jk} f_k [DSS92, II.5.2.2 (i)]
│   ├── Basis.lean                  T_k(f)(x, y) = ∑_α T_{k,α}(f)(y) P_{k,α}(x) uniquely along a basis [DSS92, II.5.2.4]
│   ├── BasisSlice.lean                  W_k = slices of the y-free inner spherical monogenics M⁺(p, k; C) [DSS92, II.5.2.4]
│   ├── BasisAnalytic.lean                  y ↦ T_{k,α}(f)(y) real analytic on the axis ball [DSS92, II.5.2.4]
│   ├── Existence.lean                  ∃! G monogenic, Π(k)G = G, G_(x-degree k) = g: G = GCK(g) [DSS92, II.5.1.3 (ii)]
│   ├── PolynomialFunction.lean                  G_j = Π(j)G, T_k(G) = part of x-degree k of Π(k)G [DSS92, II.5.2]
│   ├── PolynomialBasis.lean                  Π(k)G = G splits as ∑_α G_α along a basis of W_k [DSS92, II.5.2.4]
│   ├── PolynomialExpansion.lean                  G_k = ∑_α G_α, T_k(G_α) = T_{k,α}(G) P_{k,α} [DSS92, II.5.2.4]
│   ├── BasisSplit.lean                  the polynomials of T_k split word by word along a basis, with bounds [DSS92, II.5.2.4]
│   ├── BasisExpansion.lean                  f_k = ∑_α f_{k,α} on B(0, R'), T_k(f_{k,α}) = T_{k,α}(f) P_{k,α} [DSS92, II.5.2.4]
│   ├── PowerSeries.lean                  GCK(P y^α c_α) summed: in T_k with T_k = P A [DSS92, II.5.1.3 (ii)]
│   ├── AnalyticCoefficient.lean                  GCK(P A) for A analytic at 0 [DSS92, II.5.1.3 (ii)]
│   ├── BasisExtension.lean                  f_k = ∑_α GCK(Q_α T_{k,α}(f)) near 0 [DSS92, II.5.2.4]
│   ├── FinsetSum.lean                  finite sums of functions of T_k [DSS92, II.5.1]
│   ├── ClassAnalytic.lean                  T_k ≅ analytic W_k-valued coefficients near 0 [DSS92, II.5.1.3 (ii)]
│   ├── AxisPolynomial.lean                  τ_c commutes with Π(k) along the axis [DSS92, II.5.2]
│   ├── AxisBall.lean                  f = ∑_k f_k^{(c)} about any centre; T_k axis-invariant [DSS92, II.5.2]
│   ├── AxisGlue.lean                  f_k, T_k glued over the axis balls of Ω [DSS92, II.5.2]
│   ├── AxialDomain.lean                  unions of axis balls and tubes: f = ∑ f_k on all of Ω [DSS92, II.5.2]
│   ├── SliceOrthogonality.lean                  Π(k) at fixed y; degrees orthogonal on x-spheres [DSS92, Def 5.2.1]
│   ├── SphereProjection.lean                  f_k = D(k)f on x-spheres in the axis region [DSS92, Def 5.2.1]
│   ├── SphereL2.lean                  D(k) on L₂(S^{a−1}), f = ∑ f_k in L² on every sphere of Ω [DSS92, Def 5.2.1]
│   ├── SphereFiniteRank.lean                  D(k) finite rank; f_k a C^∞ function off the axis [DSS92, Def 5.2.1]
│   ├── SphereDerivative.lean                  ∂_{y_j} f_k = (∂_{y_j} f)_k off the axis [DSS92, II.5.2]
│   ├── SphereYDirac.lean                  D_y f_k = (D_y f)_k off the axis [DSS92, II.5.2]
│   ├── SphereXDirac.lean                  ∂_x f_k of degree k on every sphere [DSS92, II.5.2]
│   ├── SphereAngular.lean                  the pairing on x-spheres, angular fields [DSS92, II.5.2]
│   ├── SphereXCommute.lean                  ∂_x f_k = (∂_x f)_k; f_k monogenic off the axis [DSS92, II.5.2]
│   ├── InvariantDomain.lean                  f_k monogenic on all of Ω [DSS92, Thm 5.2.2 (i)]
│   ├── LaurentSeriesAxisComplement.lean    generalized Laurent series off a piece of the axis [DSS92, Thm 5.3.4]
│   ├── SphereDegreeSpace.lean                  degree k on S^{a−1} = M⁺(k) ⊕ ωM⁺(k) [DSS92, Def 5.3.3]
│   ├── LaurentSeriesCK.lean       the change of model to (x₀, x) [DSS92, II.0.1.2]
│   ├── LaurentSeriesCKTerms.lean    the series terms in the (x₀, x) model [DSS92, Thm 5.3.4]
│   ├── LaurentSeriesCKSphere.lean    the series on spheres, (x₀, x) model [DSS92, Thm 5.3.4]
│   ├── LaurentOrderComponents.lean    components of x-vector multiples in the (x₀, x) model [DSS92, (0.10)]
│   ├── LaurentOrderPolynomial.lean    component polynomials of block-monogenic ones are in M⁺(n, k) [DSS92, Thm 1.3.1]
│   ├── LaurentOrderTerms.lean     the series terms have order k, (x₀, x) model [DSS92, Thm 5.3.4]
│   ├── LaurentOrderUnique.lean    Theorem 5.3.4 in the (x₀, x) model: existence and uniqueness [DSS92]
│   ├── LaurentOrderUniform.lean    Theorem 5.3.4 with locally uniform convergence [DSS92]
│   ├── LaurentPairing.lean        the pairing of Theorem 5.3.2 for functions [DSS92, Thm 5.3.2]
│   ├── LaurentPairingGerm.lean    the pairing separates germs on K [DSS92, Thm 5.3.2]
│   ├── SphereDecay.lean                  D(k) f decays faster than every power of k [DSS92, II.5.2]
│   ├── SphereSupBound.lean                  sup ≤ O((k + 2)^a) L² on the degree-k space [DSS92, II.5.2]
│   ├── DomainSeries.lean                  f = ∑ f_k at every point of Ω [DSS92, Thm 5.2.2 (i)]
│   ├── DomainUniform.lean                  f = ∑ f_k locally uniformly on Ω [DSS92, Thm 5.2.2 (i)]
│   ├── DomainCoefficient.lean                  T_k(f) and uniqueness on Ω [DSS92, Thm 5.2.2 (ii)]
│   ├── DomainBasis.lean                  the coefficients in a basis, analytic, on Ω [DSS92, 5.2.4]
│   ├── DomainExpansion.lean                  f_k = ∑ GCK(Q_α T_(k,α)(f)) near the axis of Ω [DSS92, 5.2.4]
│   ├── Linear.lean                  (c f + g)_k = c f_k + g_k, likewise Π_(k) and T_k, on the ball [DSS92, II.5.2]
│   ├── MultiPowerSeriesOfAnalytic.lean AnalyticAt ⇒ convergent multiple power series [BDS82, 14.4]
│   └── CKBoundaryAnalytic.lean    monogenic F(0, ·) is a multiple power series [BDS84, Proposition 1]
├── Polyaxial/
│   ├── SeparatelyMonogenicTaylor.lean f = ∑ P_{(k,l)} f on two balls, P_{(k,l)} f separately monogenic, unique [DSS92, Theorem 3.3.2]
│   ├── SeparatelyMonogenicTaylorCoefficients.lean F = (k! l!)⁻¹ ∑ V_s V_t ∂^t∂^s F(0) [DSS92, II.3.3.1]
│   ├── SeparatelyMonogenicTaylorDerivatives.lean f = ∑_(k,l) (k! l!)⁻¹ ∑ V_s V_t (∂^t∂^s f)(0) on two balls [DSS92, II.3.3.2]
│   ├── SeparatelyMonogenicTaylorUniqueness.lean the coefficients of 3.3.2 unique [DSS92, II.3.3.2]
│   ├── SeparatelyMonogenicLaurent.lean f = ∑ T_{ε₁ε₂}(k, l) on two shells, unique [BP86, §3]
│   ├── NBlockSeparatelyMonogenicTaylor.lean f = ∑_(k) P_(k) f on a product of N balls [DSS92, II.3.3.2]
│   ├── NBlockSeparatelyMonogenicTaylorCoefficients.lean P_(k) f in the Fueter products, unique [DSS92, II.3.3]
│   ├── NBlockSeparatelyMonogenicTaylorDerivatives.lean f = ∑ (∏ k_j!)⁻¹ ∑ V_s a_s(f), N blocks [DSS92, II.3.3.2]
│   ├── NBlockSeparatelyMonogenicCauchyProduct.lean Cauchy's formula as one integral over ∏ S^{a_j} [DSS92, II.3.2]
│   ├── Expansion.lean         f = ∑_(k) Π_(k) f locally uniformly on a ball in ℝ^a × ℝ^b [DSS92, II.2.3.3]
│   ├── MonogenicComponent.lean      Π_(k) f monogenic beyond balls, C¹ representative [DSS92, II.2.3.3]
│   ├── DomainMonogenic.lean      Π_(k) f on L₂(Ω_D) = the monogenic component a.e. [DSS92, II.2.3.3]
│   ├── UniformConvergence.lean      f = ∑ Π_(k) f locally uniformly on Ω_W [DSS92, II.2.3.3]
│   ├── InvariantDomain.lean      invariant Ω minus the axes = Ω_W; II.2.3.3 on it [DSS92, II.2.3.3]
│   ├── DomainLaurent.lean      (2.9)–(2.14) on invariant domains [DSS92, II.2.3.4, II.2.4]
│   ├── DomainLaurentSeries.lean      monogenic on Ω_W ⇔ polyaxial Laurent series [DSS92, II.2.3.4]
│   ├── BiaxialLaurentRadial.lean  (2.10)–(2.13), biaxial and axial [DSS92, II.2.4.1–2.4.2]
│   ├── LaurentBallSeries.lean      monogenic on the ball ⇔ polyaxial Laurent series, any m_j [DSS92, II.2.3.4]
│   ├── Decomposition.lean      f = ∑ h_(k), h_(k) kept by Π_(k) ⇒ h_(k) = Π_(k) f on the ball; Π_(j)Π_(k) = δ Π_(k), (Π_(k) f)_j = Π_(k)(f_j) = δ Π_(k) f [DSS92, II.2.3.3]
│   ├── Independence.lean      ∑ h_(j) = 0, h_(j) kept by Π_(j) ⇒ every h_(j) = 0 on the ball [DSS92, II.2.3.3]
│   ├── Block/                     the block (multi-axial) Fueter, Laurent and Taylor expansions
│   │   ├── BlockFueterExpansion.lean N-block polynomials in the products of the Fueter bases [DSS92, II.3.3.1]
│   │   ├── BlockLeftAction.lean   Fueter products in Cl_{0,m} separately monogenic [DSS92, II.3.3.1 (i)]
│   │   ├── BlockCliffordBasis.lean the basis V_(s) e_A and the Taylor series in Cl_{0,m} [DSS92, II.3.3]
│   │   ├── BlockFueterMultisetBasis.lean the N-block basis by tuples of multisets [DSS92, II.3.3.1]
│   │   ├── BlockFueterMultisetTaylor.lean F = ∑ V_(α) (1/α!) ∂^(α)F(0) [DSS92, II.3.3.1 (ii)]
│   │   ├── BlockFueterTwoBlocks.lean dimension of the two-block span = dim M⁺_(k,l) [DSS92, II.4]
│   │   ├── BlockFueterTwoBlockIdentification.lean M⁺_(k,l) ≅ functions, basis V_(α) e_A [DSS92, II.4]
│   │   ├── BlockFueterPolynomialIdentification.lean N-block M⁺_(k) ≅ functions, dim = ∏ⱼ dim M⁺(a_j+1; k_j) [DSS92, II.4.1]
│   │   ├── BlockMonogenicDimension.lean dim M⁺(m; s) = ∑ ((N−1) multichoose (s−t)) ∑ dim M⁺_(k) [DSS92, II.4.2]
│   │   ├── BlockMonogenicSplitting.lean M⁺(m; s) = ⊕_(k) W_{s,(k)} for N blocks [DSS92, II.4, (4.1)–(4.2)]
│   │   ├── BlockMonogenicSplittingDimension.lean dim W_{s,(k)} = ((N−1) multichoose (s−|k|)) dim M⁺_(k) [DSS92, II.4]
│   │   ├── BlockSplittingJacobi.lean  two blocks: S_{s,k,l} M⁺_(k,l) = W_{s,(k,l)} [DSS92, II.4.3–4.5]
│   │   ├── BlockRadialFactors.lean    radial factors ker D × M⁺_(k): a basis of W_{|k|+c,(k)} [DSS92, II.4.3]
│   │   ├── BlockRadialFactorsJacobi.lean dim R_c = (N − 1) multichoose c [DSS92, II.4]
│   │   ├── BlockJacobiRadialFactor.lean S_{s,k,l} = R_v, v a nonzero radial factor [DSS92, II.4.4]
│   │   ├── BlockJacobiIteration.lean the iteration step for N blocks [DSS92, II.4]
│   │   ├── BlockRadialCompat.lean    radial operators; S(R_v P) = R_w P, w a radial factor [DSS92, II.4]
│   │   ├── BlockRadialSlice.lean    ker D ≅ coefficient vectors by the slice x₀ = 0 [DSS92, II.4]
│   │   ├── BlockIteratedRadialBasis.lean the iterated Jacobi basis of ker D, N blocks [DSS92, II.4]
│   │   ├── BlockExpansion.lean    f = ∑_(k) Π_(k) f locally uniformly on a ball, N blocks [DSS92, II.2.3.3]
│   │   ├── BlockLaurent.lean      Π_(k) f = ∑_σ x^σ A^σ_(k), (2.6)–(2.7) on a ball, N blocks [DSS92, II.2.3.4]
│   │   ├── BlockLaurentEquations.lean (2.7) and ∑_j ∂_{x_j}(x^{τ±e_j}A^{τ±e_j}_(k)) = 0 on a ball [DSS92, II.2.3.4]
│   │   ├── BlockSeparatelyMonogenic.lean Π_(k) f separately monogenic for f separately monogenic, N blocks [DSS92, II.3.4.1]
│   │   ├── BlockSeparatelyMonogenicPieces.lean (3.4): ∂_{x_j}(x^σ A^σ_(k)) = 0 [DSS92, II.3.4.1]
│   │   ├── BlockSeparatelyMonogenicRadial.lean (3.4) radially, off the axes [DSS92, II.3.4.1]
│   │   ├── BlockSeparatelyMonogenicProfile.lean (3.4) integrated; (3.4) ⇒ (2.9) [DSS92, II.3.4.1]
│   │   ├── BlockSeparatelyMonogenicPolynomial.lean Π_(k) f = P_(k) ∈ M⁺_(k), f = ∑_(k) P_(k) [DSS92, II.3.4]
│   │   ├── BlockSeparatelyMonogenicTaylor.lean Π_(k) f = Π_(k) f_{|k|}, unique [DSS92, II.3.4.1]
│   │   ├── BlockSeparatelyMonogenicPlanar.lean (3.9): Π_(k) f = (∏ z_j^{k_j}) C [DSS92, II.3.4.2]
│   │   ├── BlockLaurentProfile.lean radial profiles A_{σ,i}(ρ), unique and smooth [DSS92, II.2.3.4]
│   │   ├── BlockLaurentRadial.lean the radial Laurent equations (2.9) off the axes [DSS92, II.2.3.4]
│   │   ├── BlockLaurentRadialConverse.lean radial sum monogenic ⇔ Laurent system [DSS92, II.2.3.4]
│   │   ├── BlockRadialSumOrders.lean  radial sums over several orders: monogenic ⇔ Laurent systems [DSS92, II.2.3.4]
│   │   ├── BlockRadialSeries.lean G_{σ,i} = ∑_d G_{d,i}, polynomial radial coefficients of the Taylor polynomials [DSS92, II.2.3.4]
│   │   ├── BlockSignDerivativeBound.lean Π^σ_(k) f_d harmonic, derivatives ≤ C (d + 2)^m q^d [DSS92, II.2.3.4]
│   │   ├── BlockSignDivision.lean division by u^c; one block divided [DSS92, II.2.3.4]
│   │   ├── BlockSignDivisionAll.lean division in all blocks: |V_d| ≤ C (d + 2)^m q^d up to the axes [DSS92, II.2.3.4]
│   │   ├── BlockRadialCoefficientBound.lean G_{σ,i} continuous up to the block axes [DSS92, II.2.3.4]
│   │   ├── BlockRadialDerivativeBound.lean |∂_jG_{d,i}| ≤ C (d + 2)^m q^d up to the axes [DSS92, II.2.3.4]
│   │   ├── BlockRadialCoefficientRegular.lean G̃ radially differentiable up to the axes [DSS92, II.2.3.4]
│   │   ├── BlockRadialCharacterization.lean radially regular + Laurent ⇔ monogenic across the axes [DSS92, II.2.3.4]
│   │   ├── BlockRadialSumAxes.lean f = ∑ of the radial sums on the whole ball [DSS92, II.2.3.4]
│   │   └── BlockRadialSumC1.lean  radially regular radial sums are C¹ [DSS92, II.2.3.4]
│   └── Toroidal/                  toroidal coordinates and expansions
│       ├── ToroidalDomainLaurentSeries.lean monogenic on Ω_W ⇔ toroidal Laurent series [DSS92, II.2.4.3]
│       ├── ToroidalLaurentRadial.lean (2.14) for the profiles, parity, (2.12) ⇔ (2.13) [DSS92, II.2.4.3]
│       ├── ToroidalLaurentSmooth.lean monogenic ⇔ (2.14) for smooth radial sums [DSS92, II.2.4.3]
│       ├── ToroidalLaurentFamily.lean the toroidal family over γ ∈ ℤᴺ, (2.14) [DSS92, II.2.4.3]
│       ├── ToroidalLaurentVector.lean (2.14) as a vector equation in M⁺_(k) [DSS92, II.2.4.3]
│       ├── ToroidalLaurentBall.lean   (2.14) ⇒ monogenic on the ball, across the axes [DSS92, II.2.4.3]
│       ├── ToroidalLaurentCharacterization.lean f = ∑ x^σ H_γ(r²) off the axes, (2.14) for the family [DSS92, II.2.4.3]
│       ├── ToroidalLaurentOrthant.lean (2.14) ⇒ monogenic, coefficients C¹ within s ≥ 0 [DSS92, II.2.4.3]
│       ├── ToroidalLaurentBallCharacterization.lean monogenic on the ball ⇔ (2.14), blocks of size 2 [DSS92, II.2.4.3]
│       ├── ToroidalLaurentBallSeries.lean monogenic on the ball ⇔ toroidal Laurent series [DSS92, II.2.4.3]
│       └── ToroidalLaurentBallSeriesC1.lean the series characterization without C² [DSS92, II.2.4.3]
└── Bergman/
    ├── Space.lean                 the Bergman space ML²(B(0,1)) is closed in L², a Hilbert space
    ├── Kernel.lean                the Bergman kernel of the unit ball reproduces monogenic functions
    ├── Taylor.lean                the Taylor series converges in the Bergman norm
    ├── Density.lean               the monogenic polynomials are dense in the Bergman space
    ├── HilbertSum.lean            ML²(B(0,1)) = ⨁̂ M_k, orthogonal, with Parseval
    ├── Reproducing.lean           the Bergman kernel reproduces the whole Bergman space
    ├── Evaluation.lean            |g(t)| ≤ vol B(t, r)^{−1/2} ‖g‖, uniformly on compact sets
    ├── Domain.lean                ML²(Ω) for any open Ω: closed in L², a Hilbert space with reproducing kernel [BDS82, 24.5–24.9]
    ├── Projection.lean            the orthogonal projection onto ML²(B(0,1)) is F ↦ ∫ 𝔅_t F
    └── Module.lean                right Cl-module, Cl-valued inner product, g(t) = (K_t, g)
```

`CliffordAnalysis.lean` imports the public library surface.

## Documentation

**This file is self-contained.** Everything needed to read, build and judge the library is
either in it or in the Lean sources beside it.

The library has been reviewed statement by statement against the classical literature, in a
theorem/reference audit that separates theorems with mathematical content from identities that
hold by definition and from statements whose hypotheses differ from the classical ones. Its
conclusions are stated below.

Three things matter for a citing reader: the review's coverage, the status of the literature
labels, and what machine-checking can and cannot certify. The caveats a citation must not omit
follow them.

**Every module has been reviewed.** Among the ten polarization modules under
`CliffordAnalysis/IndependentProofs/Polarization/`, five prove a combinatorial cancellation which, on its own,
is not identified with the Dirac image and so is *not* a proof of monogenicity; the identification
is `CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum_eq_ckFueterPairContextsSum`, and
`ckDirac_ckFueterSymmetrizedSum_of_context` derives monogenicity from the
context-swap cancellation alone — independently of
`ckDirac_ckFueterSymmetrizedSum_of_polarization` and of
`ckDirac_ckFueterSymmetrizedSum`. The independence is structural: neither module holding those
two proofs is among the imports of `IndependentProofs/Polarization/DiracExpansion.lean`, so it cannot appeal to
them. There are three independent routes. Note that the bridge lemma
`ckFueterPairContexts_concat_perm` is a permutation of context lists, and an equality of them only
for words of length at most two. Every module is reviewed row by row against the classical statements, headline results
included.

**The literature labels are pinned.** The thirteen sources listed under "Mathematical
references" have been read where the library's statements live. The statements each source covers are listed, with theorem, equation and page numbers and the level of every pin,
in the reference key in [`references.md`](references.md). Every other label means "this
is the standard statement, attributed by convention". The Lean definitions and proofs are
independent formalizations.

**What machine-checking does and does not establish.** A green `lake build` proves every
theorem follows from the definitions *in this repository*. It does not prove that a definition
means what its classical name suggests — that is what the statement-by-statement review
checks, and it is not something Lean can close. Two consequences:

- **`CKPolynomial n` takes values in `Cl_{0,n}`**, so "CK-monogenic" means
  `(∂₀+∑_{i=1}ⁿeᵢ∂ᵢ)f = 0` for `Cl_{0,n}`-valued `f` on
  `ℝ^{n+1}` — the sources' Cauchy–Riemann operator with `e₀` read as the identity. It
  becomes monogenicity for the Dirac operator of `ℝ^{n+1}` with values in
  `Cl_{0,n+1}` only through the `e₀` identification
  `eⱼ ↦ e_{j+1}e₀` (`CliffordAnalysis.mem_ckMonogenicSubmodule_iff_smoothMonogenicOnNhd_ckIdentification`,
  `CliffordAnalysis/CKSmooth/Identification.lean`); every `Cl_{0,n+1}`-valued monogenic
  function is `ψ(F₁)+ψ(F₂)e₀` with `(∂₀+D)F₁ = (∂₀+D)F₂ = 0`
  (`CliffordAnalysis.exists_eq_ckIdentification_add`,
  `CliffordAnalysis.smoothMonogenicOnNhd_ckIdentification_add_iff`); so
  `ψ(CK g₁)+ψ(CK g₂)e₀` is the CK extension of
  `ψ(g₁)+ψ(g₂)e₀` for the Dirac operator of `ℝ^{n+1}` [DSS92, II.0.2.4, Theorem, p. 151]
  (`CliffordAnalysis.smoothMonogenicOnNhd_ckIdentification_ckExtension`), and for `n ≥ 1` the only
  one [DSS92, II.0.2.4, Remark (2), p. 152] (`CliffordAnalysis.eqOn_ckIdentification_ckExtension`).
  On `CKPolynomial n` itself the identification is the injective map
  `a⊗q ↦ ψ(a)⊗q(y)` into the Clifford polynomials on `ℝ^{n+1}`, with
  `D_{n+1}Φ(F) = e₀Φ((∂₀+D)F)`
  (`CliffordAnalysis.polynomialDirac_ckIdentificationPolynomial`,
  `CliffordAnalysis.ckDirac_eq_zero_iff_polynomialDirac_ckIdentificationPolynomial`). The
  Fueter–Sce theorem and Sommen's generalization carry over to the Dirac operator of
  `ℝ^{n+1}` (`CliffordAnalysis.smoothMonogenicOnNhd_ckIdentification_fueterSce`,
  `CliffordAnalysis.smoothMonogenicOnNhd_ckIdentification_sommen`).
- **The CK dimension formula is boundary-data dimension transported across CK**, not the
  classical spherical-monogenic formula. The number is right for this library's conventions and
  would be misread under the conventions a reader may silently supply; with values in
  `Cl_{0,n+1}` it doubles (`CliffordAnalysis.finrank_homogeneousMonogenicSubmodule_succ`),
  and `(F,G) ↦ Φ(F)+Φ(G)e₀` is a linear isomorphism from pairs of degree-`d`
  CK-monogenic polynomials onto the degree-`d` monogenic `Cl_{0,n+1}`-valued ones
  (`CliffordAnalysis.homogeneousMonogenicCKIdentificationEquiv`).

The operator algebra is proved alongside the rest rather than underneath it; its three consumers
are listed under [Homogeneous polynomial calculus](#homogeneous-polynomial-calculus).

`CliffordAnalysis/Examples/` contains low-dimensional worked examples that exercise the public
API and double as a regression corpus.

## Design principles

The formalization follows a few architectural rules.

**Separate algebra from realization.** The abstract factorization theorem depends only on Clifford-frame relations and commuting coordinate operators. Concrete derivatives are supplied later.

**Prefer finite algebraic models first.** Polynomial Clifford analysis provides finite sums, exact degree control, and a clean setting for decomposition theorems before introducing smooth-function analysis.

**Avoid arbitrary analytic structure.** Smooth Clifford-valued functions are defined through the canonical finite real Clifford basis, rather than by installing a mathematically unmotivated norm on the Clifford algebra merely to satisfy `ContDiff` typeclass requirements. The justification that this is canonical — all norms on a finite-dimensional real space are equivalent, so the notion is basis-independent — is itself formalized, in `CliffordAnalysis/Smooth/BasisIndependence.lean`: `cliffordSmooth_iff_contDiff_basis` for an arbitrary finite basis and `cliffordSmooth_iff_contDiff` for an arbitrary compatible norm. The design claim is therefore a theorem, not a remark.

**Prove fixed-degree statements first.** Fischer decomposition and the constructive CK basis are formalized on finite homogeneous pieces rather than beginning with an infinite graded direct sum.

**Avoid premature abstraction.** The current coefficient type is the Euclidean Clifford algebra itself. A more general Clifford-module or spinor-valued theory should only be introduced when a later theorem requires it.

**Keep convention-sensitive identities visible.** Quadratic-form sign, left/right action, dimension assumptions, degree conventions, and commutator order are documented at the theorem/module level.

## Scope

The coefficient model is **Clifford-algebra-valued polynomials and functions**, acted on by the
`Spin` action `L(s)` and by `O(n)` through orthogonal changes of variables. Within
it the library covers five areas, each stated in full under [Main results](#main-results):

- **Polynomials.** The explicit `D,X,E,Δ,|x|²` operator algebra; the harmonic, monogenic and
  scalar Fischer decompositions, orthogonal for the Fischer inner product and for the positive
  definite scalar part of the Clifford-valued form, with Almansi's theorem, Fischer's theorem for a
  homogeneous `p` and the surjectivity of `D`; the angular operator, reflections and the
  `Spin` action; the right module structure; the dimensions of the spherical monogenics
  and harmonics.
- **The Cauchy–Kovalevskaya extension and Fueter polynomials.** The finite CK extension with its
  uniqueness, the boundary/monogenic equivalences and the dimension formula; explicit Fueter bases,
  the transported CK/Fueter algebra and the classical symmetrized Fueter polynomials; plane-wave
  spanning; conjugate harmonics and the Riesz system; the one-variable Gegenbauer theory, the CK
  extensions of the Fischer pieces, and the Fueter–Sce theorem with Sommen's generalization on
  polynomials.
- **Smooth functions and the local theory** on `ℝⁿ` and on open sets, with the analytic
  bridge to mathlib — coordinate derivatives as Fréchet derivatives, `D² = −Δ` against
  `InnerProductSpace.laplacian` — the Cauchy kernel, the inversion, reflections in hyperplanes and
  spheres, and the outer spherical monogenics.
- **The sphere and the ball.** Polar integration; orthogonality, completeness, Parseval and the
  `L²(σ)` Hilbert sums, real and Clifford-valued; the group actions; zonal harmonics, the
  addition theorem and the Funk–Hecke formula; the Laplace–Beltrami and spherical Dirac operators,
  self-adjoint on `L²(σ)`, and the Casimir operators; the Kelvin transform; through the
  Poisson integral, the Dirichlet problem, the maximum principles, Harnack's inequality, the
  mean-value theorem and its converse, removable singularities, Weierstrass', Liouville's and
  Montel's theorems, the Fréchet space of monogenic functions, regularity and real analyticity, the
  Taylor series as a series of spherical monogenics converging on every ball, and the Laurent
  expansion outside a ball in outer spherical monogenics; the Clifford–Hermite polynomials, complete in the Gaussian `L²`, and the
  Clifford–Gegenbauer polynomials, complete in the weighted `L²` of the unit ball.
- **Axial functions and distributions.** The Fueter–Sce theorem and Sommen's generalization for
  smooth axial data on `ℝ^{n+1}` and on axially symmetric open sets, and the polynomial
  theorems recovered from them; Clifford-valued distributions on top of mathlib's own distribution
  theory, the distributional Dirac operator, left and right, extending the smooth ones, and the
  Cauchy kernel as a fundamental solution, `DE = ED = δ`.

## Mathematical references

The formalization follows standard Euclidean Clifford-analysis conventions. Twenty sources are
cited by label in the module docstrings:

- **[BDS82]** F. Brackx, R. Delanghe, and F. Sommen, *Clifford Analysis*, Pitman Research Notes in Mathematics 76, Pitman, 1982. https://hdl.handle.net/1854/LU-697713
- **[DSS92]** R. Delanghe, F. Sommen, and V. Souček, *Clifford Algebra and Spinor-Valued Functions: A Function Theory for the Dirac Operator*, Mathematics and Its Applications 53, Kluwer Academic, 1992. https://doi.org/10.1007/978-94-011-2922-0
- **[BCRS89]** F. Brackx, D. Constales, A. Ronveaux, and H. Serras, “On the harmonic and monogenic decomposition of polynomials,” *Journal of Symbolic Computation* 8(3), 297–304, 1989. https://doi.org/10.1016/S0747-7171(89)80071-9
- **[BDS10]** F. Brackx, H. De Schepper, and V. Souček, “Fischer decompositions in Euclidean and Hermitean Clifford analysis,” *Archivum Mathematicum* 46(5), 301–321, 2010. https://hdl.handle.net/1854/LU-1099690
- **[BDS02]** F. Brackx, R. Delanghe, and F. Sommen, “On conjugate harmonic functions in Euclidean space,” *Mathematical Methods in the Applied Sciences* 25, 1553–1562, 2002. https://doi.org/10.1002/mma.388
- **[DDG23]** A. De Martino, K. Diki, and A. Guzmán Adán, “On the connection between the Fueter–Sce–Qian theorem and the generalized CK-extension,” *Results in Mathematics* 78, 55, 2023. https://doi.org/10.1007/s00025-022-01825-y; read in the arXiv version, arXiv:2203.03490v1.
- **[Del07]** R. Delanghe, “On homogeneous polynomial solutions of the Riesz system and their harmonic potentials,” *Complex Variables and Elliptic Equations* 52(10–11), 1047–1061, 2007. https://doi.org/10.1080/17476930701466630
- **[Fis18]** E. Fischer, “Über die Differentiationsprozesse der Algebra,” *Journal für die reine und angewandte Mathematik* 148, 1–78, 1918. https://doi.org/10.1515/crll.1918.148.1
- **[MR02]** H. R. Malonek and G. Ren, “Almansi-type theorems in Clifford analysis,” *Mathematical Methods in the Applied Sciences* 25(16), 1541–1552, 2002. https://doi.org/10.1002/mma.387
- **[Sch66]** L. Schwartz, *Théorie des distributions*, nouvelle édition entièrement corrigée, refondue et augmentée, Publications de l'Institut de Mathématique de l'Université de Strasbourg IX–X, Hermann, Paris, 1966, xii+420 pp. (LCCN 67098885, OCLC 542995.) Read in the 1978 reprint (*nouveau tirage*, ISBN 2-7056-5551-4).
- **[Som00]** F. Sommen, “On a generalization of Fueter's theorem,” *Zeitschrift für Analysis und ihre Anwendungen* 19(4), 899–902, 2000.
- **[Som88]** F. Sommen, “Plane wave decompositions of monogenic functions,” *Annales Polonici Mathematici* 49(1), 101–114, 1988.
- **[BDKS05]** F. Brackx, B. De Knock, H. De Schepper, and F. Sommen, “Distributions in Clifford analysis: an overview,” in *Clifford Analysis and Applications* (Tampere 2004), Tampere University of Technology, Institute of Mathematics, Research Report 82, 2006, 59–73; read in the authors' LaTeX source and the printed version.
- **[BDKD06]** F. Brackx, B. De Knock, and H. De Schepper, “On the Fourier spectra of distributions in Clifford analysis,” *Chinese Annals of Mathematics, Series B* 27, 495–506, 2006.
- **[BSV17]** F. Brackx, F. Sommen, and J. Vindas, “On the radial derivative of the delta distribution,” *Complex Analysis and Operator Theory* 11(5), 1035–1057, 2017.
- **[Bra18]** F. Brackx, “Distributions: a spherical coordinates approach,” arXiv:1801.07393; read in the 2020-03-05 version.
- **[Bra19]** F. Brackx, “Radial and angular derivatives of distributions,” in S. Bernstein (ed.), *Topics in Clifford Analysis*, Trends in Mathematics, Birkhäuser, 2019, 141–171.
- **[Bra24b]** F. Brackx, *Integral transforms of signumdistributions*, manuscript, 2024-02-29.
- **[Bra76a]** F. Brackx, “On (k)-monogenic functions of a quaternion variable,” in R. P. Gilbert and R. J. Weinacht (eds.), *Function Theoretic Methods in Differential Equations*, Research Notes in Mathematics, Pitman, 1976.
- **[DLMF]** *NIST Digital Library of Mathematical Functions*, F. W. J. Olver et al., eds., Chapter 18 *Orthogonal Polynomials*, https://dlmf.nist.gov/18; read online on 2026-09-24.

Carmichael's 1984 review of [BDS82] — **[Car84]** R. D. Carmichael, *Bulletin of the American
Mathematical Society (N.S.)* 11(1), 227–240, July 1984,
https://doi.org/10.1090/S0273-0979-1984-15281-9 — was read in full and checked against the book: it reports the book's definitions accurately,
and no pin below rests on it.

The Lean definitions and proofs are independent formalizations rather than transcriptions.
Each source has been read where the library's statements live. What each was checked against, and
the level of every pin, are recorded in [`references.md`](references.md), so that a reader can tell
a verified pin from a conventional attribution.

### Errors found in the sources

Statements are re-derived in the library's conventions, not transcribed. Where a source turned out to be wrong as printed, or to
assume something it does not state, the library proves the correct form and, where one exists, a
declaration that rules out the printed one. None of these changes a source's conclusion. Where the last
column names `K.X_printed`, the source's own file states the printed form and its failure, and
`lake comparator` checks it.

| Source, place | As printed | Correct | Settled by |
|---|---|---|---|
| [DSS92, II.1.9.2, p. 202]: the single `(p, w)` formula for reflections in oriented spheres and hyperplanes | `+\|x\|² p w` in the argument of `f` | `−p\|x\|² w`, the sign of the source's own `T x`, which reduces to the sphere reflection for `p > 0` | `DSS92.ii_1_9_2_printed`, `smoothSphericalReflection`, `smoothSphericalReflection_eq_smoothSphereReflection`, `tendsto_smoothSphericalReflection_zero` |
| [DSS92, III.1.2.3, proof of Theorem 6, p. 307]: the norm `γ_{0,m,k} = ⟨P_k, P_k⟩` | evaluated as `∫₀^∞ r^{m−1+2k} e^{−r²/2} A_m dr`, `A_m = 2π^{m/2}/Γ(m/2)` | `2^{m/2+k−1} Γ(m/2+k) ∫_{S^{m−1}} P̄_k P_k dσ`; the printed value tacitly takes the sphere integral to be `A_m` (for `P_k = 2` it is 4 times too small). With that normalization Theorem 6's constants agree | `hermiteInner_self_eq_smul_sphereInner`, `hermiteInner_cliffordHermite_self_eq_smul_sphereInner` |
| same proof, p. 307: the norm recursion | stated for Hermite index `n > 1` | holds from index `1`, which the source's own iteration uses | `hermiteInner_cliffordHermite_succ_self` |
| [DSS92, III.1.2.4, Theorem 2, p. 309]: the closed form of the Clifford–Hermite polynomials | `(−2)^p` | `2^p`: at `p = 1`, `k = 0` the printed form gives `−x² − n`, while `(x − ∂)² 1 = x² + n` | `DSS92.iii_1_2_4_theorem_2_printed`, `Examples.cliffordHermite_two_polynomialOne`, `cliffordHermite_eq_aeval_hermiteRadial` |
| [DSS92, III.1.1.4, p. 288]: the recurrence for the leading coefficients of `C^α_{n,m,0}`, odd `n` | `−(2(α + 1) + (n − m − 1))` | `−(2(α + 1) + (n + m − 1))`, what `D_α` gives; the closed form (1.13) drawn from it is right | `DSS92.iii_1_1_4_recurrence_printed`, `gegenbauerEvenCoeff_succ_self`, `gegenbauerEvenCoeff_one_one_ne_printedRecurrence` |
| [DSS92, III.1.1.4, Theorem 5, p. 294, and its proof, pp. 295–296]: the Clifford–Gegenbauer polynomials as Jacobi polynomials | `C^α_{2p,m,0} = 2^{2p}(α+p+1)_p (−1)^p p! P_p^{(m/2−1,α)}(1 + 2x²)`, and `(−1)^{p+1}` in (ii) | no `(−1)^p`, and `−1` in (ii): the proof drops the sign of `x^{2p} = (−1)^p r^{2p}`; at `p = 1` the printed form is `−C^α_2`, against the source's own `C^α_2` on p. 290 | `DSS92.iii_1_1_4_theorem_5_printed`, `gegenbauerEvenCoeff_one_zero_ne_printed`, `cliffordGegenbauer_two`, `gegenbauerEvenCoeff_eq_ascPochhammer` |
| [DSS92, III.1.2.4, Theorem 1, p. 309]: the Clifford–Hermite polynomials as limits of the Clifford–Gegenbauer polynomials | `lim (−1/√(2α))^n C^α_{n,m}(P_k)(x) = H_{n,m}(P_k)(x)` | the argument `x/√(2α)`, as in the source's derivation (1.29); unrescaled, the expression diverges already at `n = 1` | `DSS92.iii_1_2_4_theorem_1_printed`, `tendsto_gegenbauerRadial_eval`, `tendsto_gegenbauerRadial_one_eval_one_atTop` |
| [DSS92, III.1.1.5, (1.26), p. 301]: the norm `γ^α_{0,m,k} = ⟨P_k, P_k⟩_α` | `(1/2) A_m B(m/2 + k, α + 1)`, after normalizing `∫ P̄_k P_k dΣ = 1` on p. 290 | `(1/2) B(m/2 + k, α + 1) ∫_{S^{m−1}} P̄_k P_k dσ`: the printed value takes the sphere integral to be the area `A_m`, contradicting p. 290; with `A_m` Theorem 2's constants agree | `gegenbauerInner_eq_smul_sphereInner`, `gegenbauerInner_cliffordGegenbauer_two_mul_self_eq_gamma` |
| [DSS92, III.2.2, proof of Theorem 2.2.1, p. 313]: the equation for `A(cos θ)` | `(1−t²)A'' − (2k+m)tA' − s(2k+s+m−1)A = 0` | `+ s(s + 2μ)A`, `μ = (m−1)/2 + k`, the Gegenbauer equation; with the printed sign `C_1^μ` is not a solution unless `μ ∈ {0, −1/2}` | `DSS92.iii_2_2_theorem_2_2_1_printed`, `gegenbauerPolynomial_one_not_printedEquation`, `gegenbauerPolynomial_differentialEquation` |
| [DSS92, III.2.2, proof of Theorem 2.2.3 (ii), p. 316]: polar coordinates on `S^m` | `ω = cos θ + sin θ ω̲`, `θ ∈ [−π, π]`, weight `sin^{m−1} θ` | `θ ∈ [0, π]`; the printed range covers `S^m` twice and, for odd `m − 1`, integrates every function to `0` | read on the page image |
| [DSS92, II.1.11.1, p. 209]: the unitarity of `L(s)` | second line of the display integrates over `𝒞` | over `ℛ`, the domain of the other lines; a misprint | `sphereInner_sphereSpinAction` |
| [DSS92, II.1.3, Corollary 1.3.3, p. 164, and p. 165]: the projections `P_k S_k`, `P(k)` | `(k+m−1−Γ)/(2k+m−1)` for every `k ∈ ℕ`, and `m = 1` is admitted in Chapter II | at `k = 0`, `m = 1` the fraction is `0/0` (`Γ S_0 = 0`); there `P_0 S_0 = S_0`, and the multiplied-out `(2k+m−1) P_k S_k = (k+m−1−Γ) S_k` holds for all `k`, `m` | `smul_sphericalMonogenicProjection_sphereRestrictL2_of_mem`, `cliffordSphericalHarmonicProjection_zero_apply` |
| [DSS92, II.0.2.3, Theorem 2, p. 150]: Painlevé's theorem across `x₀ = 0` | `lim_{x₀ → 0±} f(x₀, x)` exist, agree and give a continuous function on `Ω` | limits `f(q) → b(p)` as `q → p` off the hyperplane; with the vertical limits as printed the theorem fails for `m = 1`: `e^{−1/w⁴}`, `w = x₀ + i x₁`, has vertical limits `e^{−1/x₁⁴}` (`0` at `0`) and is unbounded along `x₀ = x₁` | `DSS92.ii_0_2_3_theorem_2_printed`, `smoothCKMonogenicOnNhd_of_tendsto_diff_hyperplane`, `exists_tendsto_vertical_not_smoothCKMonogenic` |
| [DSS92, I.1.8.2 (1), p. 67]: the centre `Z⁺` of `R⁺_{p,q}`, `n = p + q` even | `Z⁺ ≅ 2ℝ ⇔ p − q ≡ 2 (mod 4)`, `Z⁺ ≅ ℂ ⇔ p − q ≡ 0 (mod 4)` | swapped: `e_N² = 1` exactly when `p − q ≡ 0 (mod 4)`, as the source's own (1.10) and I.1.9.1 (2), p. 68, give; for `Cl_{0,n}`, `e_N² = 1` at `n ≡ 0` and `−1` at `n ≡ 2 (mod 4)` | `DSS92.i_1_8_2_printed`, `euclideanPseudoscalar_mul_self_of_mod_four_eq_zero`, `euclideanPseudoscalar_mul_self_of_mod_four_eq_two` |
| [DSS92, III.5.2, p. 349]: the idempotents `Ω±` | `Ω± = ½(1 ∓ ω)` | `½(1 ∓ iω)`, as in III.2.3 and the next display; with the printed form `−iωΩ± = ±Ω±` fails | `DSS92.iii_5_2_printed`, `negIVec_mul_rieszIdempotentPos`, `negIVec_mul_rieszIdempotentNeg` |
| [DSS92, III.5.2, p. 353]: the branches in the proof of (5.5) | `1^α = ℓ^{2ℓπiα}`, `1^β = e^{2nπiβ}`, `ℓ`, `n` and `ℓ'`, `n'` independent | `e^{2ℓπiα}`, and one branch for all exponents: with `ℓ ≠ n`, `1^α1^β ≠ 1^{α+β}` | `rieszSymbol_mul` |
| [DSS92, II.2.4.2, p. 240]: the Laurent equations of an axially monogenic function | `−(∂_{r_j} − k/r₁)A^{01}_{kl} + (∂_{r₂} − l/r₂)A^{10}_{kl} = 0` in the first system | `∂_{r₁}`, as in the parallel equation of 2.4.1 and in (2.9) | `polyaxialLaurentPoly_biaxial` |
| [DSS92, II.2.3.4, p. 239]: necessity of the Laurent equations (2.9) | from `∑_σ ω^σ B_σ = 0` with `ω^σ B_σ ∈ M^σ_(k)`, "as … `M^σ_(k) ∩ M^τ_(k) = {0}`" for `σ ≠ τ`, every `B_σ = 0` | a gap: pairwise trivial intersections do not make a sum of `2ⁿ ≥ 4` subspaces direct; the directness of `M_(k) = ∑⊕ M^σ_(k)` (p. 231), from the orthogonality of Remarks 2.2.2 (1), is what is needed; proved here by the block reflections | `polyaxialLaurentPoly_eq_zero_of_polynomialMonogenic`, `polynomialScalarMul_blockRadial_eq_zero_of_sum_eq_zero` |
| [DSS92, II.4, Lemma 4.4 (ii), p. 260; proof, pp. 261–262]: the factors `S_{s,k,ℓ}` for `s = k + ℓ + 2n + 1` | `x₂ P_n^{(ℓ+m₂/2−1, k+m₁/2)}` and `x₁ P_n^{(ℓ+m₂/2, k+m₁/2−1)}` | the parameter pairs interchanged, `x₂ P_n^{(ℓ+m₂/2, k+m₁/2−1)}` and `x₁ P_n^{(ℓ+m₂/2−1, k+m₁/2)}`: for `n = 1` the printed factor leaves `−2(2k + m₁ + 2)(2ℓ + m₂ + 1) r₁² f` under `∂ₓ`, and the printed pairs fail the source's own (II″) at `t = 1` | `DSS92.ii_4_lemma_4_4_ii_printed`, `codegreeThree_mem`, `polynomialDirac_codegreeThree_printed`, `jacobiFactorOdd_mem` |
| [DSS92, II.5.1, proof of Theorem 5.1.1, p. 267]: the expansion behind the Bessel form | `∑ₗ α^{2l}/(2^{2l} l! Γ(l+k+p/2)) = Γ(p/2)(α/2)^{−k−p/2+1} J_{k+p/2−1}(α)` | `∑ₗ (−1)ˡ α^{2l}/(2^{2l} l! Γ(l+k+p/2)) = (α/2)^{−k−p/2+1} J_{k+p/2−1}(α)`: as printed the left side is `I_ν`, and the factor `Γ(p/2)` is spurious; the theorem's formula on p. 266, with `Γ(k+p/2)` in front, is the corrected one | `DSS92.ii_5_1_theorem_5_1_1_printed`, `generalizedTaylorFunctionSeries_eq_bessel` |
| [DSS92, III.5.3, p. 356]: the Riesz kernel, last display | `2^απ^{−m/2}\|x\|^{α−m}[…]` | `\|x\|^{−α−m}`, as in the display before and in `∂\|x\|^{1−α−m} = −(m + α − 1)\|x\|^{−α−m} x/\|x\|` | `DSS92.iii_5_3_printed`, `rieszKernel_eq_smoothDirac` |
| [DSS92, III.4.2, p. 339]: the halves `E_±` of the exponential plane wave (4.6) | `E_± = ½(1 ∓ i t/\|t\|) e^{i⟨x, t⟩ ∓ x₀\|t\|}` | `e^{i⟨x, t⟩ ± x₀\|t\|}`: as printed `E_+ + E_−` is `e^{i⟨x, t⟩}(ch + i(t/\|t\|) sh)`, not (4.6), and `(∂₀ + D) E_±` ≠ 0; corrected, `E_+` carries the `e^{x₀}` of `E_k` on p. 340 | `DSS92.iii_4_2_printed`, checked by hand against (4.6) and `∂₀ + D`; the corrected `E_+` in real form is `planeWaveIntegral_exp_eq_smul_axialExponential` |
| [DSS92, III.2.5, pp. 331–332]: the Laguerre forms of `H_{2ℓ,m,k}`, `H_{2ℓ+1,m,k}` and of the CK extension of `e^{x²/2} P_k` | `(−2)^ℓ ℓ! L_ℓ`, and `(−2x₀²)^ℓ` in the series | `2^ℓ ℓ! L_ℓ` and `(2x₀²)^ℓ`: at `ℓ = 1`, `k = 0` the printed form gives `\|x\|² − m` for `H_2 = x² + m = m − \|x\|²`; the same sign as at III.1.2.4 | `DSS92.iii_2_5_printed`, `cliffordHermite_two_ne_printedLaguerre`, `cliffordPolynomialRealize_cliffordHermite_two_mul`, `hasSum_hermiteGenerating_laguerre` |
| [DSS92, III.4.3, Theorem 4.3.3, (4.16), p. 343]: the second recurrence of the plane-wave integrals | `C^±_α(P_k) = (α + 1)⁻¹ ∂ₓ S^±_{α+1}(P_k)` | `−(α + 1)⁻¹ ∂ₓ S^±_{α+1}(P_k)`: `S_α` carries the weight `ω`, and the source's own `∂ₓ p^{α+1} = (α + 1) p^α t` with `t² = −1` gives the sign | `DSS92.iii_4_3_theorem_4_3_3_printed`, `smoothCKSpatialDirac_planeWaveIntegral_cpow_sphereMulWeight` |
| [DSS92, III.4.3, Theorem 4.3.8 (i), p. 347]: the plane-wave integral `S^±_{−ℓ−1}(P_k)`, `m` even | `A_{m−1} S_{k−1}(−ℓ−1) p_{−ℓ−1,k,m} P_k(ξ)` on both half spaces | `±A_{m−1} S_{k−1}(−ℓ−1) p_{−ℓ−1,k,m} P_k(ξ)`, the sign of (4.11); the constant is nonzero for `m` even (checked by hand from its factors, not formalized) | `DSS92.iii_4_3_theorem_4_3_8_i_printed`, `planeWaveIntegral_zpow_neg_succ_sphereMulWeight_eq` |
| [DSS92, III.3.2, p. 335]: the residues `σₗ` of `σ_{m,k}` and of `Λ^±_{α,k}` | `σₗ = Res(σ, −2l−1) = Res(σ, 2(k+l)+m) = (1/(2A_{m+1})) (−1)ˡ/l! Γ((2(k+l)+m+1)/2)/Γ((2k+m+1)/2)`; `Res(Λ^±, m+2k+2l−1) = σₗ p_{2l+k}`, `Res(Λ^±, m+2k+2l) = ∓σₗ q_{2l+k+1}` | the two residues of `σ` are opposite, `σ(2k+m−1−α) = σ(α)`; the residue at `−2l−1` is twice the printed value (`l = 0`: `∫₀¹ tᵅ dt = 1/(α+1)`); with `σₗ` that residue, the upper residues of `Λ⁺` are `−σₗ p_{2l+k}` and `+σₗ q_{2l+k+1}` | `DSS92.iii_3_2_printed`, `tendsto_mul_betaHalf_neg`, `tendsto_mul_betaHalf_upper`, `tendsto_mul_generalizedPowerClosed_upper_odd` |
| [DSS92, IV.1, Theorem 1.6, p. 365]: the characterization of `ℰ^{m−k,k}`, `k ≤ m/2` | `{ω ∈ ℰ^k \| (∂_x⌟)^{m−2k−1} ω = 0}` | `{ω ∈ ℰ^{m−k} \| (∂_x⌟)^{m−2k+1} ω = 0}`: for `ω = (dx)^{m−2k} ∧ p`, `p` primitive, `(∂_x⌟)^{m−2k−1} ω` is a nonzero multiple of `dx ∧ p` (Lemma 1.8), and the forms are `(m − k)`-forms | `DSS92.iv_1_theorem_1_6_printed`, `exists_dxWedge_iterate_primitive_iff_diracContract_iterate` |
| [DSS92, IV.2, Lemma 2.6, p. 371]: the component `∂_x^{(j−1)} w` | `(−1)^{k−j}(j − 1 + k − m)(dx)^{k−j−1} ∧ d^{(j−1)}w′` | `(−1)^{k−j} 2(j − 1 + k − m)(dx)^{k−j−1} ∧ d^{(j−1)}w′`: the sum of the lemma's own first two relations, and the coefficient of the source's Theorem 2.7, p. 372, which follows from it by multiplying with `dx` | `DSS92.iv_2_lemma_2_6_printed`, `formDiracComp_dxWedge_iterate`, `dxWedge_formDirac_eq_sum` |
| [DSS92, IV.5, p. 380]: the Cauchy theorem recalled at the head of §5 | `f` left and `g` right monogenic make `f dσ g` closed | `g dσ f`, or `f` right and `g` left: [DSS92, II.0.2.1, Corollary 1, p. 145] has `∂_x f = 0`, `g∂_x = 0` and `∫ g dσ f = 0`, and the next sentence of §5 takes `dσ g` left monogenic with `g` | `DSS92.iv_5_printed`, `formDeriv_smoothFormWedge_zeroForm_dxWedge_eq_zero` |
| [DSS92, IV.6.2, Theorem 6.2.3, p. 385]: the forms paired | `μ ∈ M^k_r` and `ν ∈ M^{m−k−1}_l` | for `m` even `ν ∈ M̃^{m−k−1}_l`, as in Theorem 5.1 (ii) and Definition 6.2.2: for `m = 2`, `k = 0`, `μ = x₁ + x₂e₁e₂` is right monogenic and `ν = dx₁ + e₂e₁ dx₂` lies in `M¹_l`, but `d(μ ∧ ν) = 2e₂e₁ dx₁ ∧ dx₂ ≠ 0`, so `μ ∧ ν` is not closed | `DSS92.iv_6_2_theorem_6_2_3_printed`, `formSphereIntegral_formWedgeFun_eq_sum`, `formDeriv_smoothFormWedge_middleWitness_ne_zero` |
| [DSS92, IV.6.2, Definition 6.2.2, p. 384]: the grand residue | `μ ∈ M^k_l` left monogenic, `ν ∈ M̃^{m−k−1}_r` | `μ` right and `ν` left, as in Theorem 6.2.3 and Theorem 5.1, which make `μ ∧ ν` closed | `DSS92.iv_6_2_definition_6_2_2_printed`, `formSphereIntegral_formWedgeFun_eq_of_lt` |
| [BDS82, 11.4.4, p. 80]: the derivatives of the Cauchy kernel | `W = D̄[H/\|x\|^{m+2−1}]` in the summary line | `\|x\|^{m+2k−1}`, as in the derivation above it and the definition of `g` | `BDS82.section_11_4_4_printed`, `smoothPartialIter_cauchyKernel_eq_dirac` |
| [BDS82, 1.5, p. 4]: the outer product of a 1-vector and a `p`-vector | `u∧v⁽ᵖ⁾ = ½(u∧v⁽ᵖ⁾ + (−1)ᵖv⁽ᵖ⁾u)` | `½(uv⁽ᵖ⁾ + (−1)ᵖv⁽ᵖ⁾u)`, the Clifford product, as in the 2-vector formula above it | `BDS82.item_1_5_printed`, `cliffordOuter_ι_of_mem` |
| [BDS82, 8.7, (8.2), p. 50]: the Laplace–Beltrami operator | `Δ*_{m+1} = (Γ̃ − 1) = ((m − 1) − Γ)Γ` | `(Γ̃ − 1)Γ`, as in the parallel line `(Γ̃* − 1)Γ*` and the right-hand side | `BDS82.equation_8_2_printed`, `ckLaplaceBeltrami_eq` |
| [BDS82, 11.1.2, p. 66]: Rodrigues' formula for the Legendre polynomials `L_{k,m+1}` | the factor `Γ(n/2)`, with `n` undefined, and the exponent typeset `(k + (m − 2))/2` | `Γ(m/2)` and `k + (m − 2)/2`; read as typeset, the formula fails at `m = 2`, `k = 1` | `BDS82.section_11_1_2_printed`, `gegenbauerPolynomial_div_eval_one_eq_rodrigues`, `chebyshev_T_eq_rodrigues`, `gegenbauerPolynomial_div_eval_one_ne_printedRodrigues` |
| [BDS82, 18.19, proof, p. 158]: necessity in Lemma 18.19 | from `μ ⋆ E(aᵢ) = 0` at one point `aᵢ ∈ ωᵢ ∩ K`, "`ωᵢ` being connected and `μ ⋆ E` analytic", `μ ⋆ E = 0` in `ωᵢ` | vanishing at one point does not give this (take `K` a point); it follows because every `∂^α E(aᵢ − ·)` is regular at infinity too, as the proof of 18.20 uses, so all derivatives of `μ ⋆ E` vanish at `aᵢ` | `integral_mul_fundamentalSolution_eq_zero_of_mem` (the vanishing on `K`) |
| [BDS82, 22.7, p. 173]: the indicatrix of `T₁ f = ∂^β f(a)` | `F₁(x) = (−1)^{\|β\|} ∂_x^β E(a − x) = ∂_x^β E(x − a)` | the second equality holds for odd `\|β\|` only: `E` is odd, so `(−1)^{\|β\|} ∂_x^β E(a − x) = (−1)^{\|β\|+1} ∂_x^β E(x − a)`; for `β = 0` the indicatrix is `E(a − x)`, as the line before has it | `BDS82.item_22_7_printed`, `cliffordCoordinates_eq_fantappiePairing_fundamentalSolution` |
| [BDS82, 22.8, p. 174]: the compact neighbourhood `K` of `K_j` in (22.3) | `K ⊂ supp φ ⊂ ω_φ` | `K ⊂ ω_φ ⊂ supp φ`: `φ = 1` on the open `ω_φ` (22.3, p. 170), so `supp φ ⊂ ω_φ` would make `supp φ` open and closed | `BDS82.item_22_8_printed`, `fantappiePairing_eq_neg_ballFluxMul` |
| [BDS82, 28.6, p. 217]: the functional `T_f` of a function `f` | `f ∈ M_(l)(ℝ^{m+1} ∖ S^m; A)_{→0}` and `⟨T_f, φ⟩ = ∫_{∂B(0,1+η)} φ dσ f − ∫_{∂B(0,1−ε)} φ dσ f` | `M_(r)`, the left monogenic functions of the first sentence of 28.6, as the pairing with right monogenic `φ` and `T̂_f = f` require; `∂B(0, 1 − η)`, as in the representation just above, `1 − ε` being the edge of `φ`'s annulus | `BDS82.item_28_6_printed`, `sphereAnalyticPairing`, `sphereAnalyticPairing_fundamentalSolution_sub` |
| [BDS82, 24.16, p. 191]: the sphere integrals of `f + gλ` | `∫ \|f + gλ\|₀² dS = 2ⁿ ∑_A ∫ (f_A + ∑_{BΔC=A} g_B λ_C)² dS` | signs: `e_B e_C = ±e_{BΔC}`, so the inner sum is `∑_{BΔC=A} ±g_B λ_C`; for `g = λ = e₁ + e₂`, `gλ = −2` while the printed sum gives `2` in the `e₁₂` coordinate | `BDS82.item_24_16_printed`, `MemML2Sphere.mul_right` |
| [BDS82, 15.4, p. 123]: the restriction of `E(t, x)` to `x₀ = 0` | `∑ H_{s₁}(t₁x₁)⋯H_{s_m}(t_mx_m) e₁^{s₁}⋯e_m^{e_m}` | `e_m^{s_m}`, as in `K` and in `A_{s₁…s_m}` above it | `cliffordExp_zero_fst_eq_sum` |
| [BDS82, 30.10, p. 249]: the growth of the derivatives of `Fφ` | a constant `C_{β,α,ε}` chosen before "for all `φ ∈ D_(r)(ℝᵐ; A)`", with `R` unbound | `C` depends on `φ` (and `R` is the radius of its support): `φ ↦ Fφ` is linear, so replacing `φ` by `λφ` scales the left side by `\|λ\|` | `BDS82.item_30_10_printed`, `exists_prod_abs_mul_abs_iteratedDirDeriv_cliffordFourier_le` |
| [BDS82, 33.15, proof, p. 293]: `Π*(R)` as an intersection | `Π*(R) = ⋂_{\|R⃗\|=R} Π(R⃗)`, with `Rⱼ > 0` as in 33.2 | for `m ≥ 2` the point `(0, R⁻¹e₁)` lies in every such `Π(R⃗)`, since `R₁ < \|R⃗\|`, but not in `Π*(R)`; the intersection is not open; correct with `Rⱼ ≥ 0`, `Rⱼ = R\|uⱼ\|/\|u\|` | `BDS82.section_33_15_printed`, `exists_mem_radonDomain_not_mem_radonDomainStar`, `radonDomainStar_eq_iInter` |
| [BCRS89, §4, p. 301]: the pseudo-Dirac operator | `D̃ = ∑_{i=1}^{p} eᵢ⁻¹∂_{xᵢ}` | `∑_{i=1}^{p+q}`, as the second expression on the line and `D̃² = Δ̃` require | `BCRS89.section4_pseudoDirac_printed`, `pseudoDirac_mul_self` |
| [BCRS89, §3, eq. (4), p. 300; §4, (c)–(d), p. 301]: the `(l)`-monogenic decomposition | `f_k = v_k + x^l v_{k−1} + ⋯` | `v_{k−l}`, the second summand having degree `k − l`, as Example 4.2 (`k = 3`, `l = 2`, `x²` times a polynomial of degree `1`) shows | `exists_pseudoPolymonogenic_decomposition`, `polymonogenicFischer_isInternal` |
| [BCRS89, §5 (c), p. 302]: the inversion `IGD` of the pseudo-Dirac operator | `ğ₁ = x g'₁` satisfying `Δ̃ğ₁ = f` | `D̃ğ₁ = f`: `ğ₁` has degree `m + 1`, `f` degree `m`, and `IGD` is the pseudo analogue of `ID`, which inverts `D` | `BCRS89.section5_c_printed`, `existsUnique_pseudoDirac_eq` |
| [MR02, p. 1546]: the outer spherical monogenic `p = \|x\|^{−n−2(k−1)} x h` | "an extension of `ζh(ζ)` … to the unit ball"; `p(λx) = λ^{−n−k+2}p(x)` "for any `λ ∈ ℝ`" | `p` is singular at `0` unless `h = 0`, monogenic on `ℝⁿ ∖ {0}`; the homogeneity holds for `λ > 0`, for `λ < 0` it is `\|λ\|^{−n−2k+2}λᵏ p(x)`, of the other sign for odd `n` | `MR02.page_1546_printed`, `SmoothMonogenicOnNhd.outerExtension`, `outerExtension_smul` |
| [MR02, eq. (7), p. 1545]: Almansi's theorem for `Δ`, restated | exponent `\|x\|^{2(k−1)}` | `\|x\|^{2(m−1)}` | `MR02.equation_7_printed`, `scalarLaplacian_iterate_eq_zero_iff_exists_almansi` |
| [MR02, §4, Lemma 4.1 and its proof, pp. 1550–1551]: the right inverse of `W^k`, `W = \|x\|^{−α} x D` | `C_k = (−α)^k k!`; `D(\|x\|^{kα} f) = −kα\|x\|^{kα−2} x f`; `W(\|x\|^{kα} f) = −kα\|x\|^{(k−1)α} x f`; `Ω` any domain | `C_k = ((−α)^k k!)⁻¹`, since `W^k(\|x\|^{kα} f) = (−α)^k k! f`; `+kα\|x\|^{kα−2} x f`; no factor `x`; `Ω` must miss the origin. Theorem 4.1 holds as stated once these are corrected | `MR02.lemma_4_1_printed`, `weightedDirac_iterate_rpow_smul_self`, `smoothDirac_rpow_smul_apply`, `weightedDirac_rpow_smul_apply`, `weightedDirac_iterate_eqOn_zero_iff` |
| [BDS82, 15.6.2, p. 126]: `E₁`, `E₂` for `m = 2` | `−E(t, x)`, `(1 − (t + t₂)/\|t\|)`, `e sin(t₁x₁)` | `−E₁(t, x)`, `(1 − (t₁ + t₂)/\|t\|)`, `e₁ sin(t₁x₁)`: three dropped subscripts | `neg_cliffordExpLower_two`, `cliffordExpUpper_two` |
| [Del07, (3.5), p. 1055]: the harmonic potential `H̃_α` of the Fueter polynomial `V_α` | `∑ₗ x^{2l+1}/(2l+1)! (−Δ_x)ˡ x^α` | `x₀^{2l+1}`: `x` is the paravector there and `H̃_α` is real; a misprint, (3.4) and (3.6) having `x₀` | `Del07.equation_3_5_printed`, `rieszPotentialFamily_inl_eq_closedForm` |
| [Del07, Remark 7 (i)–(ii), p. 1060]: orthonormal bases on the unit ball of `ℝ^{m+1}` from an `L²(S^m)`-orthonormal basis `S^{(j)}_{k+1}` | factors `√(2k+m+1)` for `H^{(j)}_{k+1}` and `√((2k+m+1)/(k+1))` for `∂ₓH^{(j)}_{k+1}` | `√(2k+m+3)` and `1/√(k+1)`: the printed factors give squared norms `(2k+m+1)/(2k+m+3)` and `2k+m+1`; their ratio is wrong for any normalization of the sphere measure | `Del07.remark_7_i_printed`, `Del07.remark_7_ii_printed`, `cliffordScalarCoord_gegenbauerInner_zero_sqrt_smul`, `cliffordScalarCoord_gegenbauerInner_zero_inv_sqrt_smul_polynomialDirac`, `cliffordScalarCoord_gegenbauerInner_zero_printed_harmonic`, `cliffordScalarCoord_gegenbauerInner_zero_printed_dirac` |
| [DDG23, (4.8), p. 14]: the Appell polynomials `Q_k^m = ∑_j T_j^k(m) x̄^{k−j} x^j` | `x̄^{k−j} x^j` | `x^{k−j} x̄^j`: at `k = 1` the printed form is `x₀ − x/m`, with `(∂₀ + D)(x₀ − x/m) = 2`, so property (4.8) i) fails as printed; for every `k ≥ 1` the printed form is `Q_k(x₀, −x)`, not monogenic; exchanged, it is `Q_k` | `DDG23.equation_4_8_printed`, `ckDirac_ddg23PrintedAppellOne_ne_zero`, `ddg23CorrectedAppellOne_eq`, `ckDirac_ddg23PrintedAppellPolynomial_ne_zero`, `ddg23AppellPolynomial_eq` |
| [Som88, Definition 1 (iii), p. 106; Theorem 1, p. 107]: the Cauchy integral `Λ^−_{η,k}` on `R^{m+1}_−` | `Λ^±_{η,k}(x) = (1/ω_{m+1}) ∫₀^∞ (x̄ ± t)/\|x ± t\|^{m+1+2k} tⁿ dt` for both signs, with Theorem 1's `Λ^±_{η,k} Pₖ = σ_{m,k}(η + 1)/(ω_{m−1}C_k(α)) ∫ p^α_{±π/2} Pₖ dS` | with `Λ^−` as printed, the plane-wave side of Theorem 1 carries a minus sign: at `k = 0`, `x₀ → 0⁻` the scalar part of `Λ^−` is negative while `𝒞^−_α(1) → ω_{m−1}C_0(α)ρ^α > 0` (Proposition 2); the printed Theorem 1 holds with the factor `−1/ω_{m+1}` in `Λ^−`, as [DSS92, III.4.3] defines it | `Som88.theorem_1_lower_printed`, `Som88.theorem_1_lower` |
| [Som88, Theorem 3 (i), p. 111]: the plane-wave integrals at `−l − 1`, `l = k + m + 2s`, `m` even | `𝒮^±_{−l−1}(Pₖ) = ω_{m−1} S_{k−1}(−l − 1) p_{−l−1,k,m} Pₖ(ξ)` | `±ω_{m−1} S_{k−1}(−l − 1) p_{−l−1,k,m} Pₖ(ξ)`, the sign of Proposition 2's `±S_{k−1}`; the boundary values of §3, `p_{−l−1,k,m}(x⃗ + 0) + p_{−l−1,k,m}(x⃗ − 0)`, use it. The same sign is missing in [DSS92, III.4.3, Theorem 4.3.8] | `Som88.theorem_3_i_S_printed`, `Som88.theorem_3_i_S` |
| [BDKS05, Remark 5.5, p. 72; Propositions 3.4 (iv)–(vi), p. 65, and 4.2, p. 66]: the case `p = 0` | `P_0 = 1` in formulas proved for a vector-valued `P_p`, among them `U_{λ,0} ∂ = (m − 2)T_{λ−1} + (λ − 1)W_{λ−1,0}` and `∂W_{λ,0} = −(m − 2)U_{λ−1} − (λ + m)V_{λ−1}` | with `P_0 = 1`, `W_{λ,0} = −T_λ` and `U_{λ,0} = V_{λ,0} = U_λ`, so `U_λ ∂ = ∂U_λ = −(λ + m − 1)T_{λ−1}` (the printed value is `(m − 1 − λ)T_{λ−1}`) and `∂W_{λ,0} = −λU_{λ−1}` (printed `−(λ + 2m − 2)U_{λ−1}`), for `m ≥ 2`; likewise Proposition 3.4 (iii)–(iv) at `p = 0` would give `(m − 1)Σ⁰_0[φ] = 0`. The identities of §2 they rest on, `∂(P_p x) = (m − 2)P_p`, hold for vector-valued `P_p` only | `BDKS05.remark_5_5_printed`, `BDKS05.proposition_4_2_i`, `BDKS05.proposition_4_2_ii`, `BDKS05.remark_5_5` |
| [Bra24b, Example 1, pp. 6–7]: the Fourier symbol of `∂` on `T_λ` | `F[∂T_λ] = 2(−i) π^{−λ+1−m/2} Γ((λ + m)/2)/Γ(−λ/2) U_{−λ+1−m}`, and `2πi y F[T_λ] = −2i π^{−λ+1−m/2} Γ((λ + m)/2)/Γ(−λ/2) U_{−λ+1−m}` | `+2i` in both lines: `λ/Γ((2 − λ)/2) = −2/Γ(−λ/2)` and `y T_μ = U_{μ+1}`; the two printed lines agree with each other, so the example still illustrates that `2πi y` is the symbol of `∂` || `Bra24b.example_1_printed` |
| [MR02, Lemma 3.2, (13), p. 1547]: `DR_s f = R_{s+1} Df` | `f ∈ C¹(Ω)` | `f ∈ C²(Ω)`: `R_s f = s f + ∑ⱼ xⱼ∂ⱼf` involves the first derivatives of `f`, so `DR_s f` needs the second | `smoothDirac_smul_add_smoothEuler` |
| [BDS02, after Definition 2, p. 1558]: the examples of regions normal w.r.t. the `e₀`-direction | "open convex regions in `R^{m+1}`" | not every open convex region: Definition 2 asks for one `x₀*` for all `x` in the projection `Ω̃`, and the convex strip `\|x₀ − x₁\| < 1` in `ℝ²` (or the parallelogram it cuts with `\|x₁\| < 5`) has none; a convex region is normal when it contains `(x₀*, x)` for every `x ∈ Ω̃`. The regions `]a, b[ × Ω̃` are normal | `BDS02.after_definition_2_printed`, `isPreconnected_slice_Ioo_prod_and_convex` |
| [BCRS89, §2, p. 299]: the polyharmonicity of the components of an `(l)`-monogenic function | "`2[(l + 1)/2]`-harmonic, i.e. `Δ^{2[(l+1)/2]} f_A = 0`" | `Δ^{[(l+1)/2]} f_A = 0`, what the printed reason gives: `D^{2[(l+1)/2]} f = 0` and `D² = −Δ`. The printed exponent is twice that, so the printed claim is true but weaker than its reason | — |
| [BDeSS05, §6, p. 17 of the preprint]: the recurrence coefficient `β₁` of the half-range generalized Hermite polynomials | `β₁ = (γ + 1)/2 − Γ(γ/2 + 1)/Γ((γ + 1)/2)` | `β₁ = (γ + 1)/2 − α₀²`, `α₀ = Γ(γ/2 + 1)/Γ((γ + 1)/2)`, what the paper's (rec1) at `n = 1` gives and what its `α₁` and `φ_2` use; at `γ = 0` the printed value fails (rec1) | `BDeSS05.section_6_beta_1_printed`, `halfRange_two_eq_recurrence` |
| [BDSVA, §4, proof of Theorem 4.1, p. 6]: the bound of the `L₂` norms of the complexified series on the Lie spheres | `2π ∑_k (c₁^*‖P_k‖² + c₂^*‖P̃_k‖²)`, `c^* = sup \|α_k\|`, `sup \|β_k\|` | `2π ∑_k (c₁²‖P_k‖² + c₂²‖P̃_k‖²)`: for `α₀ ≡ 2`, `P₀ = 1` the norm is `8π‖1‖²`, the printed bound `4π‖1‖²` | `BDSVA.theorem_4_1_bound_printed`, `FrobeniusData.Hypotheses.integral_norm_sq_le` |
| [BDSVA, §4, Step 4, p. 6]: the reproducing formula of the Cauchy–Hua kernel | `f(z) = (1/(πA_{m−1})) ∫₀^π dθ ∫ \overline{K₊(z, e^{iθ}ω)} f(e^{iθ}ω) dS(ω)` | `K₊(z, e^{iθ}ω)`, not its conjugate: `\overline{K₊}` carries only the frequencies `e^{inθ}`, `n ≥ 0`, so the printed right-hand side vanishes on `f(w) = w₁` throughout the Lie ball | `BDSVA.step_4_printed`, `cauchyHuaKernel_reproducing_half` |
| [BDSVA, §5 (i), p. 7]: condition (M2) for `H₂^λ(B̊_m(1))` | `\|J_μ(λ)\| > 1` for `Im λ` large, hence `∑_k ‖P_k‖² ≤ ∑_k (\|J_{k+m/2−1}(λ)\|² + \|J_{k+m/2}(λ)\|²)‖P_k‖² < ∞` | `J_μ(λ) → 0` as `μ → ∞`; some `f ∈ H₂^λ` has `∑_k ‖P_k‖² = ∞`; the kernel `K_λ` is reproducing all the same | `BDSVA.section_5_i_printed`, `IsDiracEigenHardy.eq_sphereIntegral_diracEigenSzegoKernel` |
| [BDS04, §4, p. 12 of the preprint]: the action of `r^λ` through the spherical mean `Σ⁰` | `⟨r^λ, φ⟩ = ∫₀^∞ r^μ Σ⁰[φ] dr = ⟨r₊^μ, Σ⁰[φ]⟩`, `μ = λ + m − 1` | `a_m⟨r₊^μ, Σ⁰[φ]⟩`: `Σ⁰` is the mean over the sphere, so the area `a_m` of `S^{m−1}` stays in front, as in the paper's own definition of `T_λ`; at `m = 2`, `λ = 0` the printed form fails on a bump function | `BDS04.section_4_printed`, `exists_integral_ne_integral_sphericalMean` |
| [BDS04, §6.1, p. 16 of the preprint]: the Laplacian of `ω` | `Δω = (m − 1)∂(1/r) = −(m − 1)U₂` | `−(m − 1)U_{−2}`, what `∂(1/r) = −U_{−2}` gives; the printed closing form `(m − 1)ω̄/r²` is right | `BDS04.section_6_1_printed`, `exists_radialFinitePartCoord_zero_hessianTrace_ne_printed` |
| [BDS04, §7, p. 18 of the preprint]: the Laplacian of `xP_p(x)x` | `Δ(xP_p(x)x) = −2(m − 2)P_p(x)` | `+2(m − 2)P_p(x)`: for a constant vector `a`, `xax = \|x\|²a − 2⟨x, a⟩x` and `Δ(xax) = 2ma − 4a` | `BDS04.section_7_laplace_printed`, `exists_neg_smoothDirac_smoothDirac_ne_printed` |
| [BDS04, Lemma 7.2, p. 20 of the preprint]: `∂_ω` of `ωP_p(ω)ω` | `−(p + 1)ωP_p(ω) + (m − 2)P_p(ω)` | `−(p + 1)ωP_p(ω)ω + (m − 2)P_p(ω)`, what the paper's own proof and list conclude; at `m = 2`, `P = (x₁, x₀)`, `ω = e₀` the sides are `−2e₁` and `−2e₀e₁` | `BDS04.lemma_7_2_printed`, `exists_position_mul_smoothAngular_ne_printed` |
| [BDS04, Remark 10.4, p. 30 of the preprint]: the odd case through the fundamental solution `E_m = x̄/(a_m\|x\|^m)` | `∂(P_{2k+1}(ω)/r^{m−2}) = −(m + 2k − 1)a_mE_mP_{2k+1}(ω)` | `+(m + 2k − 1)a_mE_mP_{2k+1}(ω)`, since `U_{−m−2k,2k+1} = −a_mE_mP_{2k+1}`; refuted at `m = 2`, `k = 0` on a bump about `(3, 3)` | `BDS04.remark_10_4_printed`, `exists_dirac_sphericalMonogenicT_ne_printed` |
| [BDS03, Proposition 3.2 (iii), p. 9 of the preprint, and §1, p. 2]: the Dirac operator on `U_{λ,p}` | `∂U_{λ,p} = V_{λ,p}∂ = −(λ + m − 1 + 2p_e)T_{λ−1,p}`, and `−(λ + m − 1 + 4k)T_{λ−1,2k+1}` in §1 | `−(λ + m − 1 + 2p)T_{λ−1,p}`, as in [BDS04, Proposition 11.1]: the two differ for odd `p`; at `m = 2`, `p = 1`, `λ = 1` the sides are `−4T_{0,1}` and `−2T_{0,1}`, and `T_{0,1} ≠ 0` | `BDS03.proposition_3_2_iii_printed`, `exists_leftDirac_sphericalMonogenicU_ne_printed` |
| [BDS03, §6, p. 18 of the preprint]: `U^{(h)}_{λ,2k+1}` through the spherical means | `−(a_m/(2(2k + 1)))⟨Fp r₊^{λ+m+2k}, Σ²_{2k}[φ] + Σ⁰_{2k}[φ]⟩` | `Σ²_{2k}[φ] − Σ⁰_{2k}[φ]`, from the definition `U^{(h)}_{λ,p} = −(1/2p)(W_{λ+1,p−1} − T_{λ+1,p−1})` and as in the even case; at `m = 1`, `k = 0`, `λ = −1` the forms differ by `T_{0,0} = ∫φ` | `BDS03.section_6_U_harmonic_odd_printed`, `exists_sphericalHarmonicU_ne_printed` |
| [BD03, §4.1, (4.1)–(4.2), p. 270]: `h̃_{k−1} = ∂_{x₀}U_k(0, x)` and the solution of `Δₓh̃ = h̃_{k−1}` | `h̃_{k−1}` is a homogeneous harmonic polynomial, and `h̃_{k+1} = x²h̃_{k−1}/(2(2 − m − 2k))` solves (4.1) | `h̃_{k−1}` need not be harmonic (`Δₓ` of it is `−∂₀³U_k(0, x)`): for `U = x₀³ − 3x₀x₁²`, `m = 1`, `h̃₂ = −3x₁²` has `Δh̃₂ = −6`, and the printed `h̃₄` has `Δh̃₄ = −(18/5)x₁² ≠ h̃₂`; the Corrigendum (2006) replaces (4.2) by `x²u′` through the Fischer decomposition, keeping the claim of harmonicity | `BD03.section_4_1_harmonic_printed`, `BD03.equation_4_2_printed`, `exists_scalarLaplacian_timeRestriction_ne_zero`, `exists_scalarLaplacian_printed_correction_ne` |
| [BD03, Remark 4.4, p. 272]: the potential in the scalar case | `H̃ = ∫u + ∂₀u(0, x₁)/(2(1 − 2k))` harmonic | not harmonic: for `u = x₀x₁`, `ΔH̃ = x₁`; the Corrigendum's `∫u − x²u′` is | `BD03.remark_4_4_printed`, `exists_printed_potential_not_harmonic` |
| [BD03, Corrigendum, (4.9), p. 3]: the decomposition of the conjugate harmonic `ṽ_k` | `ṽ^{(1)} = ∫₀^{x₀}∂ₓu`, `w^{(1)} = 2u′`, `w^{(2)} = −∂ₓu′` | the negatives: `ṽ = −∂ₓH̃` with `H̃ = ∫u − x²u′` gives `−∫∂ₓu`, `w^{(1)} = −2u′`, `w^{(2)} = ∂ₓu′`; as printed the right side is `−ṽ`, false for `u = x₀x₁` | `BD03.remark_4_5_printed`, `exists_neg_ckSpatialDirac_ne_printed` |
| [BDeSKS18, (1), p. 3 of the preprint]: lowering a spinor index | `s_B = −s^A ε_{AB}` | `s_B = s^A ε_{AB}`: with `s^A = ε^{AB}s_B` and `ε` of (2), as the paper's own example `s^A = (s₁, −s₀)` shows; the printed form gives `s₀ = −s₀` | `BDeSKS18.equation_1_printed`, `exists_spinLower_ne_printed` |
| [BDeSKS18, (3), p. 3 of the preprint]: the contraction of `ε` | `ε_{AB}ε^{BC} = δ_A^C` | `−δ_A^C`: at `A = C = 0`, `ε₀₁ε¹⁰ = −1` | `BDeSKS18.equation_3_printed`, `not_sum_spinEps_mul_spinEps_printed` |
| [BDeSKS18, (7), p. 4 of the preprint]: `x_{AA′}x^{BA′}` and `∇_{AA′}∇^{BA′}` | `ε_A{}^B\|x\|²` and `ε_A{}^BΔ` | `½δ_A^B\|x\|²` and `½δ_A^BΔ`, with the paper's normalization `1/√2`: at `A = B = 0` the contraction is the determinant `\|x\|²/2` | `BDeSKS18.equation_7_printed`, `BDeSKS18.equation_7_nabla_printed`, `sum_spinX_mul_spinXUp_ne_printed`, `exists_sum_spinNabla_spinNablaUp_ne_printed` |
| [BDeSKS18, proof of Lemma 5.3, p. 10 of the preprint]: the decomposition of `Ker Δ` on `S_{AA′}` | `≃ (k + 2, k) ⊕ (k, k + 2) ⊕ (k, k) ⊕ (k + 1, k + 1)` | that of Lemma 4.3; the printed one fails by dimension at `k = 1` (`16` against `29`) | `BDeSKS18.lemma_5_3_proof_printed`, `finrank_fieldHarm_ne_printed` |
| [BDeSKS18, Theorem 6.3, p. 14 of the preprint]: the Fischer decomposition on `S_{AA′}` | the summands `(E^∓)^*∘(D^±)^*(K)`, without `K_k` and the factors `\|x\|^{k−1}x_{AA′}` | `⊕\|x\|^{2j}K_{k−2j} ⊕ ⊕\|x\|^{2j}(E⁺)^*Ker D⁺ ⊕ ⊕\|x\|^{2j}(E⁻)^*Ker D⁻ ⊕ ⊕\|x\|^{2j}F^*(H_{k−2j−1})`; as printed every summand vanishes at `k = 0` | `BDeSKS18.theorem_6_3_printed`, `fischerVectorPrinted_iSup_ne` |
| [BDeS04b, §4, p. 6 of the preprint]: the Fourier transform of `∂^{2l}δ` | `(2πi)^{2l}y^{2l} = (2π)ˡ\|y\|^{2l}` | `(2π)^{2l}\|y\|^{2l}`: `(2πi)^{2l}y^{2l} = (4π²\|y\|²)ˡ`; the printed form fails at `l = 1` | `BDeS04b.section_4_fourier_dirac_power_printed`, `not_forall_iterate_laplacian_fourier_printed` |
| [BDeS04b, §5, p. 8 of the preprint]: the symbol of `−Δ` | `F[−Δ[f]] = 4πρ²F[f]` | `4π²ρ²F[f]`, as the paper's own `F{−Δ} = 4π²ρ²` on the same page | `BDeS04b.section_5_laplace_printed`, `not_forall_fourier_neg_laplacian_printed` |
| [BDeS05, Corollary 4.1, p. 6]: `∂δ` as a limit | `∂δ = lim (m + 1)/a_{m+1} · 2εx/\|ε + x\|^{m+3}` | `−∂δ`: the Poisson kernel `2ε/(a_{m+1}\|ε + x\|^{m+1})` times `∂` from the right is `−(m + 1)/a_{m+1} · 2εx/\|ε + x\|^{m+3}` | `BDeS05.corollary_4_1_printed`, `exists_not_tendsto_poisson_dirac_printed` |
| [BDeS05, §5, p. 10]: the symbol of `−Δ` | `𝓕[(−Δ)δ ∗ f] = 4πr²𝓕[f]` | `4π²r²𝓕[f]`, forced by the paper's own `𝓕[∂δ ∗ f] = 2πix𝓕[f]` | `BDeS05.section_5_laplace_printed`, `not_forall_fourier_neg_laplacian_printed` |
| [BDeS05, §5, p. 10]: the symbol of `H∂` | `𝓕[𝓗∂ ∗ f] = 2√πr𝓕[f]` | `2πr𝓕[f]`, the product of `iω` and `2πix` | `BDeS05.section_5_hilbert_dirac_printed`, `not_forall_temperedConvolve_hilbertDirac_printed` |
| [BDKD05, Proposition 3.8, p. 7 of the preprint]: `∂_ω(P_p(ω)ω)` | `(−1)^{s+1}(m − 2)P_p(ω) − (p + 1)ωP_p(ω)ω` | `(−1)^{s+1}(m − 2s)P_p(ω) − (p + 1)ωP_p(ω)ω`, as in Proposition 3.1 (ii); the printed form fails for `m = 3`, `s = 2`, `p = 1` | `BDKD05.proposition_3_8_printed`, `not_forall_sphericalDiracOmega_mul_position_printed` |
| [BDKD05, Proposition 8.2, p. 17 of the preprint]: `U^{(s)}_{−m−p_e+1,p}∂` | the coefficient `(−1)^s(m − 2s)` of `T^{(s)}_{−m−p_e,p}` | `(−1)^{s+1}(m − 2s)`, as in Proposition 8.1; the printed form fails for `m = 3`, `s = 1`, `p = 1` | `BDKD05.proposition_8_2_printed`, `not_forall_rightDirac_cliffordSphericalU_printed` |
| [BDKD05, Proposition 8.3 (i), p. 18 of the preprint]: `U^{(s)}_{−m−p_e−2l+1,p}∂` | the coefficient `(−1)^s(m − 2s)` of `T` | `(−1)^{s+1}(m − 2s)`; fails at `l = 1` | `BDKD05.proposition_8_3_i_printed`, `not_forall_rightDirac_cliffordSphericalU_at_even_printed` |
| [BDKD05, Proposition 8.3 (ii), p. 18 of the preprint]: `U^{(s)}_{−m−p_e−2l,p}∂` | the coefficient `(−1)^s(m − 2s)` of `T` | `(−1)^{s+1}(m − 2s)`; fails at `l = 0` | `BDKD05.proposition_8_3_ii_printed`, `not_forall_rightDirac_cliffordSphericalU_at_odd_printed` |
| [BDKD05, Proposition 9.3 (ii), p. 19 of the preprint]: the `δ`-term of `∂W^{(s)}_{−m−p_e−2l,p}` | `+a_m(−1)^{p_e/2+l+1}/((p_e + 2l + 1)! C(p_e/2 + l + 1)) P_p(∂^{p_e+2l+1}δ)` | the opposite sign; the printed form fails at `l = 1` for `P = x₀² − x₁²` | `BDKD05.proposition_9_3_ii_printed`, `not_forall_leftDirac_cliffordSphericalW_at_odd_printed` |
| [BDKDE04, second version, Remark 4.4 (ii), p. 8]: the composition of `J^λ` and `I^μ` | `J^λ[I^μ[f]] = I^μ[J^λ[f]] = I^{λ+μ}[f]` | `J^{λ+μ}[f]`: `J` is odd, `I` even; the printed form fails at `λ = μ = 1/4` on a radial bump | `BDKDE04.remark_4_4_ii_b_printed`, `rieszKernelJ_rieszKernel_printed` |
| [BDKDE04, second version, §6 (ii), p. 11]: `iω T*` | `iω T*_{−λ−m} = −i(λ/2π) U*_{−λ−m}`, the coefficient of `ix` | `iπ^{−1/2}Γ((1 − λ)/2)/Γ(−λ/2) U*_{−λ−m}`; fails at `λ = −1` | `BDKDE04.section_6_mult_ii_t_b_printed`, `iomega_tStar_printed` |
| [BDKDE04, second version, §6 (ii), p. 11]: `iω U*` | `iω U*_{−λ−m} = −iT*_{−λ−m}` | `−i√πΓ(−λ/2)/Γ((1 − λ)/2) T*_{−λ−m}`; fails at `λ = −1` | `BDKDE04.section_6_mult_ii_u_b_printed`, `iomega_uStar_printed` |
| [BDKDE04, second version, §6 (iv), p. 11]: `r T*` | `r T*_{−λ−m} = −(λ/2π) T*_{−λ−m+1}`, the coefficient of `r²` | `π^{−1/2}Γ((1 − λ)/2)/Γ(−λ/2) T*_{−λ−m+1}`; fails at `λ = −1` | `BDKDE04.section_6_mult_iv_t_b_printed`, `r_tStar_printed` |
| [BDKDE04, second version, §6 (iv), p. 11]: `r U*` | `r U*_{−λ−m} = ((1 − λ)/2π) U*_{−λ−m+1}` | `π^{−1/2}Γ(1 − λ/2)/Γ((1 − λ)/2) U*_{−λ−m+1}`; fails at `λ = −1` | `BDKDE04.section_6_mult_iv_u_b_printed`, `r_uStar_printed` |
| [BDKDE04, second version, §6 (iii), p. 11]: `Δδ` in the `T*` family | `Δδ = 4Γ(m/2 + 1)/π^{m/2−1} T*_{−m−2}` | `−4Γ(m/2 + 1)/π^{m/2−1} T*_{−m−2}`, by the paper's own `(−Δ)δ` on p. 6 | `BDKDE04.section_6_laplace_delta_b_printed`, `laplacian_delta_printed` |
| [BDKDE04, §6.2, p. 13]: the fundamental solution of `∂^m`, `m` even | `E_m = −ln r/(2^{m−1}Γ(m/2))` | `−ln r/(2^{m−1}π^{m/2}Γ(m/2))`; the printed form gives `π^{m/2}δ` (at `m = 2`, `−½ ln r` for `−(1/2π) ln r`) | `BDKDE04.section_6_2_E_m_printed`, `fundamental_even_dim_m_printed` |
| [BDKDE04, Proposition 6.1, p. 13]: the constant `p₀` | `p₀ = −1/(2^{m−1}Γ(m/2))` | `p₀ = −1/(2^{m−1}π^m)`, from `E_m` with `T*₀ = π^{m/2}/Γ(m/2)`; at `m = 2` the printed form gives `π²δ` | `BDKDE04.proposition_6_1_printed`, `fundamental_even_dim_log_printed` |
| [BDKD06, Proposition 1, (3.4), p. 7 of the preprint]: the even derivatives of `Σ⁰_p` at `0` | `{∂^{2l}φ}₀ = (−1)^l C(l){∂_r^{2l}Σ⁰_p[φ]}₀`, the identity for `p = 0` | [BDS04, Proposition 8.1]: the coefficients `Δ^{p/2+l}(P_kφ)(0)/((2K)! C(K))`; the printed form fails at `m = 2`, `p = 1`, `l = 0`, where `Σ⁰_1[φ](0) = 0` and `φ(0) = 1` | `BDKD06.proposition_1_printed`, `not_forall_proposition_1_printed` |
| [BDeS04c, §1, p. 486]: the Hilbert transform of the line | `H[f] = Pv(1/x) ∗ f` with `F[H[f]] = −i sgn y F[f]` | `H[f] = (1/π)Pv(1/x) ∗ f`: `Pv(1/x)` has the symbol `−iπ sgn y`; the printed form fails for `f = 𝓕⁻(bump)` | `BDeS04c.section_1_hilbert_printed`, `not_forall_temperedConvolve_hilbert_line_printed` |
| [BDeS04c, §3, p. 488]: the kernel of `𝓗∂^{2k}` | `𝓗∂^{2k} = −(2(2π)ᵏ/a_{m+1})(m + 1)(m + 3)⋯(m + 2k − 1) U*_{−m−2k−1}` | `U*_{−m−2k}`; at `k = 0` the printed form is `U*_{−m−1}` for the Hilbert kernel `U*_{−m}` | `BDeS04c.section_3_hilbert_dirac_even_printed`, `not_forall_hilbertDirac_even_printed` |
| [BDeS04c, §3, p. 488]: the symbol of `𝓗∂^{2k+1}` | `2π^{2k+1}T_{2k+1}` | `(2π)^{2k+1}ρ^{2k+1}`; the printed form fails at `k = 1` (`2π³` for `8π³`) | `BDeS04c.section_3_symbol_odd_printed`, `not_forall_hilbertDirac_odd_symbol_printed` |
| [BDeS04c, §3, p. 488]: the symbol of `𝓗∂^{2k}` | `i2π^{2k}U_{2k}` | `iω(2πρ)^{2k}`; at `k = 0` the printed form is `2iU₀` for the paper's own `iU₀` | `BDeS04c.section_3_symbol_even_printed`, `not_forall_hilbertKernel_even_symbol_printed` |
| [BDeS04c, §3, p. 488]: the estimate of the Hilbert–Dirac symbols | `\|∂^s_yα(y)\| ≤ A_s(1 + \|y\|)ᵖ` for all `s ∈ ℕ` | holds for `s = 0`; for `α = 2π\|y\|` the second derivative is `2π/t` at `tu`, unbounded as `t → 0` | `BDeS04c.section_3_estimate_printed`, `not_exists_hilbertDirac_symbol_deriv_bound_printed` |
| [BDeS04c, journal version, §3, p. 2177]: the kernel of the Dirac operator | `∂[f] = −2Γ(m/2 + 1)/π^{m/2−1} U*_{−m−1} ∗ f` | `−2Γ(m/2 + 1)/π^{m/2} U*_{−m−1} ∗ f`: the printed exponent is that of `−Δ`; the printed form is off by `π` | `BDeS04c.section_3_dirac_b_printed`, `not_forall_temperedConvolve_dirac_printed` |
| [BDeS04c, journal version, Lemma 4.2 (ii), p. 2178]: `S_{p+1}(x)∂^{2l+1}δ`, `l > p` | `2^{p+1}(l!/(l − 1 − p)!)[S_{p+1}(∂) − P_p(∂)∂/(2(l − p))]∂^{2l−2p}δ`, for `l ≥ p` | `∂^{2l−2p−1}δ`, for `l > p`: the printed term has order one too many; it fails at `m = 1`, `p = 0`, `S = x₁`, `l = 1` | `BDeS04c.lemma_4_2_ii_b_printed`, `not_forall_solidMul_lineDerivOp_negLapPowDelta_printed` |
| [BDKD06b, §1, p. 1 of the preprint], recalled from [BDS03]: the Dirac operator on `U_{λ,p}` | `∂U_{λ,p} = V_{λ,p}∂ = −(λ + m + 2p_e − 1)T_{λ−1,p}` | `−(λ + m + 2p − 1)T_{λ−1,p}`, [BDS03]'s misprint repeated; fails at `m = 2`, `p = 1`, `λ = 1` | `BDKD06b.section_1_printed`, `exists_leftDirac_sphericalMonogenicU_ne_printed` |
| [BDKD06b, proof of Lemma 4.1, p. 7 of the preprint]: `U_{λ,p}∂` | `⟨U_{λ,p}∂, φ⟩ = −(m − 2)⟨T_{λ−1,p}, φ⟩ + (λ − 1)⟨W_{λ−1,p}, φ⟩` | `+(m − 2)`, as in the statement of the lemma (`Σⱼ eⱼaeⱼ = (m − 2)a` for a vector `a`); fails at `m = 3`, `p = 0`, `P₀ = e₀`, `λ = 1` | `BDKD06b.lemma_4_1_proof_printed`, `not_forall_rightDirac_sphericalMonogenicU_printed` |
| [BDKDE06, §6 (ii), p. 12 of the preprint]: `iω T*` | `iω T*_{−λ−m} = −i(λ/2π) U*_{−λ−m}`, the coefficient of `ix` | `iπ^{−1/2}Γ((1 − λ)/2)/Γ(−λ/2) U*_{−λ−m}`; kept from [BDKDE04]; fails at `λ = −1` | `BDKDE06.section_6_mult_ii_t_printed`, `iomega_tStar_printed` |
| [BDKDE06, §6 (ii), p. 12 of the preprint]: `iω U*` | `iω U*_{−λ−m} = −iT*_{−λ−m}` | `−i√πΓ(−λ/2)/Γ((1 − λ)/2) T*_{−λ−m}`; kept from [BDKDE04]; fails at `λ = −1` | `BDKDE06.section_6_mult_ii_u_printed`, `iomega_uStar_printed` |
| [BDKDE06, §6 (iv), p. 12 of the preprint]: `r T*` | `r T*_{−λ−m} = −(λ/2π) T*_{−λ−m+1}`, the coefficient of `r²` | `π^{−1/2}Γ((1 − λ)/2)/Γ(−λ/2) T*_{−λ−m+1}`; kept from [BDKDE04]; fails at `λ = −1` | `BDKDE06.section_6_mult_iv_t_printed`, `r_tStar_printed` |
| [BDKDE06, §6 (iv), p. 12 of the preprint]: `r U*` | `r U*_{−λ−m} = ((1 − λ)/2π) U*_{−λ−m+1}` | `π^{−1/2}Γ(1 − λ/2)/Γ((1 − λ)/2) U*_{−λ−m+1}`; kept from [BDKDE04]; fails at `λ = −1` | `BDKDE06.section_6_mult_iv_u_printed`, `r_uStar_printed` |
| [BDKDE06, §6 (iii), p. 12 of the preprint]: `Δδ` in the `T*` family | `Δδ = 4Γ(m/2 + 1)/π^{m/2−1} T*_{−m−2}` | `−4Γ(m/2 + 1)/π^{m/2−1} T*_{−m−2}`, by the paper's own `(−Δ)δ` in §4; kept from [BDKDE04] | `BDKDE06.section_6_ops_iii_laplace_delta_printed`, `laplacian_delta_printed` |
| [BDKDE06, §7.2, p. 14 of the preprint]: the fundamental solution of `∂^m`, `m` even | `E_m = −ln r/(2^{m−1}Γ(m/2))` | `−ln r/(2^{m−1}π^{m/2}Γ(m/2))`; the printed form gives `π^{m/2}δ`; kept from [BDKDE04] | `BDKDE06.section_7_2_E_m_printed`, `fundamental_even_dim_m_printed` |
| [BDKDE06, Proposition 7.1, p. 14 of the preprint]: the constant `p₀` | `p₀ = −1/(2^{m−1}Γ(m/2))` | `p₀ = −1/(2^{m−1}π^m)`; at `m = 2` the printed form gives `π²δ`; kept from [BDKDE04] | `BDKDE06.proposition_7_1_printed`, `fundamental_even_dim_log_printed` |
| [BDKDE05, journal version, §2, p. 4 of the preprint]: the outer spherical monogenics | `Q_k(ω) = ωP_k(ω)`, the restriction of `Q_k(x) = x̄P_k(x)/|x|^{m+2k}` | `−ωP_k(ω)`, since `x̄ = −x`; at `k = 0`, `P₀ = 1`, `ω = e₁` the printed form gives `−e₁ = e₁` | `BDKDE05.section_2_outer_b_printed`, `not_outerSphericalMonogenic_restrict_printed` |
| [BDKDE05, journal version, Example 5.3, p. 11, and §6, p. 14 of the preprint]: the kernel `Q̃` | `∂_rF = r^{(m+1)/2}/(1 − 2r⟨ω, η⟩ + r²)^{(m+1)/2}` | `∂_rF = r^{m−1}/(1 − 2r⟨ω, η⟩ + r²)^{(m+1)/2}`; with the printed power of `r` the kernel is not `Q̃`, as at `m = 2`, `x = ½e₁`, `η = e₂` | `BDKDE05.example_5_3_b_printed`, `not_ballConjPoisson_printed` |
| [BDKDE05, journal version, §5, p. 13 of the preprint]: `D^int` and `D^ext` for `m = 1` | "only for `m = 1` do the interior and exterior `D`-transforms coincide" | for `m = 1`, `D^ext = −D^int`, by the paper's own formula for `D^int + D^ext`; on `ω`, `D^int ω = −ω` and `D^ext ω = ω` | `BDKDE05.section_5_coincide_b_printed`, `not_sphereInteriorHilbert_eq_sphereExteriorDTransform_two_printed` |
| [BDKD05b, journal version, §2, p. 4]: the outer spherical monogenics | `Q_p(ω) = ωP_p(ω)`, the restriction of `x̄P_p(x)/|x|^{m+2p}` | `−ωP_p(ω)`, since `x̄ = −x`; as in [BDKDE05b] | `BDKD05b.section_2_outer_b_printed`, `not_outerSphericalMonogenic_restrict_printed` |
| [BDKD05b, journal version, P(3), p. 11]: the symbol of the Hilbert kernel | `𝓕[H] = (2i/a_{m+1})ω` | `iω`, as the abstract prints it: `H = (2/a_{m+1})Pv ω̄/r^m` is already normalized; at `m = 1` the printed form is off by `π` | `BDKD05b.property_3_b_printed`, `not_forall_fourier_hilbertFamily_printed` |
| [BDKD05b, journal version, Lemma 5.2, (5.17), p. 15]: the limit of `x₀/|x₀ + x|^{m+1+2p}` | `(1/(2^{p+1}p!))a_{m+1,p}∂^{2p}δ` as `x₀ → 0+` | no limit for `p ≥ 1`: against a bump `φ ≥ 0` equal to 1 near 0 the pairing grows like `x₀^{−2p}`; the proof cancels `x` in `xA = xB`; `p = 0` is (5.18) | `BDKD05b.lemma_5_2_b_printed`, `not_forall_exists_tendsto_poissonPower_printed` |
| [BDKD05b, journal version, proof of Proposition 5.4, p. 17]: the integrability of `H_p` | "`H_p ∈ L₁`" | false for every `p`: at `m = 1`, `p = 0`, `H = −(1/π)e₁/x` | `BDKD05b.proposition_5_4_b_printed`, `not_integrable_inv` |
| [BDKD05b, P(2), p. 912]: the dilation invariance of `H` | `H[f(a·)](x) = H[f](ax)` for every `a ∈ ℝ` | only for `a > 0`, as the journal version has it; the kernel is odd, `H[f(−·)](x) = −H[f](−x)`, nonzero at `x = 0` for a bump about `2` | `BDKD05b.property_2_printed`, `exists_hilbertTransform_ne_zero`, `hilbertTransform_comp_neg` |
| [BDKD05b, Proposition 3.1 (i), p. 913, and journal version, Proposition 5.1 (i), p. 13]: the generalized Cauchy kernel | `C_p ∈ L¹_loc` for every `p` | only for `p = 0`: at `m = 2`, `p = 1`, `P = x₂e₁ + x₁e₂` a coordinate of `C_p` is homogeneous of degree `−3` and nonzero | `BDKD05b.proposition_5_1_i_printed`, `not_forall_locallyIntegrable_generalizedCauchyKernel_printed` |
| [BDKD05b, p. 913, and journal version, §5.1, p. 13]: the square of `T_{−m−p,p}` | "does not satisfy an analogue of P(4)" | at `m = 2`, `p = 1`, `P = (x₁, x₀)`, `(T/2π) ∗ (T/2π) = δ` | `BDKD05b.section_5_1_property_4_printed`, `not_forall_not_isCliffordConvolution_tStar_printed` |
| [BDKD05b, p. 914, and journal version, Remark 5.6, (5.37), p. 18]: `H_p` as a Dirac derivative | `−Γ((m + p)/2)/(2^{(p+1)/2}(p − 2)!!Γ((m + 2p + 1)/2)) ∂ᵖT_{−m−p,p}`, `p` odd, and `Γ((m + p + 1)/2)/(2^{p/2}(p − 1)!!Γ((m + 2p + 1)/2)) ∂ᵖU_{−m−p,p}`, `p` even | `−Γ((m + p)/2)/(π^{m/2}Γ(p/2))` and `−Γ((m + p + 1)/2)/(π^{m/2}Γ((p + 1)/2))`; at `m = 2`, `p = 1` printed `−1/3`, true `−1/(2π)` | `BDKD05b.remark_5_6_printed`, `not_forall_hilbertPFamily_eq_iterate_printed` |
| [BDKD06c, §§1, 2.1, pp. 1, 3]: the anticommutation of `e₁`, `e₂` | `e₁e₂ + e₁e₂ = 0` | `e₁e₂ + e₂e₁ = 0`; `e₁e₂ + e₁e₂ = 2e₁₂ ≠ 0` | `BDKD06c.section_2_1_printed`, `planeGen_mul_add_self_ne_zero` |
| [BDKD06c, §3, p. 8]: the exceptional values of `T*` | `T*_{−2p−2l−2,p} = (−1)ᵖl!π^{1−l}/(2^{2p+2l}((p + l)!)²) P_p∂^{2p+2l}δ` | the sign of `Cl_{0,m}` carried into `ℝ₂`, where `∂² = Δ`: at `p = 0`, `l = 1`, `T*_{−4} = −¼Δδ` | `BDKD06c.section_3_normalization_T_printed`, `not_tStar_plane_neg_four_printed` |
| [BDKD06c, §3, p. 8]: the exceptional values of `U*` | `(−1)^{p+1}` in `U*_{−2p−2l−3,p}` | `(−1)^{l+1}`: at `p = 0`, `P = e₁`, `l = 1` | `BDKD06c.section_3_normalization_U_printed`, `not_planeUStar_testSchwartz_exceptional_printed` |
| [BDKD06c, §3, p. 8]: the exceptional values of `V*` | `(−1)^{p+1}` in `V*_{−2p−2l−3,p}` | `(−1)^{l+1}`: at `p = 0`, `P = e₁`, `l = 1` | `BDKD06c.section_3_normalization_V_printed`, `not_planeVStar_testSchwartz_exceptional_printed` |
| [BDKD06c, §3, p. 8]: the exceptional values of `W*` | `(−1)^{p+1}` in `W*_{−2p−2l−2,p}` | `(−1)ˡ`, differing for `p + l` even: at `p = 0`, `P = e₁`, `l = 2`, where `Δ³(ℓ(xe₁x)φ)(0) = 576` | `BDKD06c.section_3_normalization_W_printed`, `not_planeWStar_testSchwartz_exceptional_printed` |
| [BDKD06c, Proposition 3.4 (ii), p. 9]: the range of `p` | "for all `(λ, p) ∈ ℂ∖{0} × ℕ₀`" | only `p ≥ 1`: with `P₀ = 1`, `W*_{λ,0} = T*_{λ,0}` and `F[T*_λ] = (λ + 2)/λ T*_{−λ−2}` fails at `λ = −2`; likewise the `W`-formulas of Propositions 3.2–3.3 at `p = 0` | `BDKD06c.proposition_3_4_ii_printed`, `not_fourier_tStar_plane_printed` |
| [BDKD06c, Proposition 3.5 (iii), p. 9]: `U*_{λ,0} ∗ U*_{μ,0}` | `−2π/(λ + μ + 2) c(λ − 1, μ − 1)T*_{λ+μ+2,0}` | `+2π`, the sign of `ℝ_{2,0}` (`eⱼ² = 1`), already for the scalar part at `λ = −3`, `μ = −1` | `BDKD06c.proposition_3_5_iii_printed`, `not_isTemperedConvolutionSum_uStar_uStar_plane_printed` |
| [BDKD06c, (5.2), p. 12]: `Pv S_{p+1}(ω)/r²` | `−(U_{−p−2,p} + V_{−p−2,p})/(2(p + 1))` | `+`, since `x² = |x|²` in `ℝ₂`: false at `S₂ = x₁x₂`, `x = (1, 1)` | `BDKD06c.equation_5_2_S_printed`, `not_planeScalar_numerator_printed` |
| [BDKD06c, (5.2), p. 12]: `Pv ωS_{p+1}(ω)/r²` | `−(W_{−p−2,p} − T_{−p−2,p})/(2(p + 1))` | `+`, as for the first line: false at `S₂ = x₁x₂`, `x = (1, 1)` | `BDKD06c.equation_5_2_omegaS_printed`, `not_planeVector_numerator_printed` |
| [BDKD06c, Example 5.1, p. 13]: `P̃₂` and `h₂` in polar form | `−(1/π)r²exp(αe₁₂)` | `−(1/π)r²exp(2αe₁₂)`: `(x + ye₁₂)² = r²exp(2αe₁₂)`, false at `α = π/2` | `BDKD06c.example_5_1_printed`, `not_planeSpinor_sq_polar_printed` |
| [BDKD06c, §5.1, p. 13]: the square of `T_{−p−2,p}` | "does not satisfy an analogue of P(4)" | at `p = 1`, `(iT_{−3,1}/(2π))^{∗2} = δ` in `ℝ₂`; kept from [BDKD05b] | `BDKD06c.section_5_1_property_4_printed`, `not_forall_not_isPlaneConvolution_planeTStar_printed` |
| [BDKD06c, Proposition 5.3 (i), p. 14]: the generalized Cauchy kernel | `c_p ∈ L₁^loc(ℝ³; ℝ₃)` for all `p ∈ ℕ` | false at `p = 1`: `c₁` is homogeneous of degree `−3` on `ℝ³` and nonzero; kept from [BDKD05b] | `BDKD06c.proposition_5_3_i_printed`, `not_forall_locallyIntegrable_spaceGeneralizedCauchyKernel_printed` |
| [BDKD06c, Lemma 5.4, p. 15]: the limit of `z/|x + ze₃|^{2p+3}` | `(1/(2^{p+1}p!))a_{3,p}∂^{2p}δ` as `z → 0+` | no limit at `p = 1`; kept from [BDKD05b, Lemma 5.2] | `BDKD06c.lemma_5_4_printed`, `exists_not_tendsto_poissonPower` |
| [BDKD06c, Remark 5.8, p. 16]: `h_p` as a Dirac derivative | `c = −Γ((p + 2)/2)/(2^{(p+1)/2}(p − 2)!!Γ((2p + 3)/2))`, `p` odd, `c = Γ((p + 3)/2)/(2^{p/2}(p − 1)!!Γ((2p + 3)/2))`, `p` even | the constants of [BDKD05b, Remark 5.6] corrected, with the sign `(−1)^{⌊p/2⌋}` of `∂² = Δ`; at `p = 1` printed `−1/3`, true `1/(2π)` | `BDKD06c.remark_5_8_printed`, `not_forall_spaceHilbertPFamily_eq_iterate_printed` |
| [BDKD07, §2, p. 4]: the outer spherical monogenics | `Q_p(ω) = ωP_p(ω)`, the restriction of `x̄P_p(x)/|x|^{m+2p}` | `−ωP_p(ω)`, since `x̄ = −x`; as in [BDKDE05b] and [BDKD05bb] | `BDKD07.section_2_outer_printed`, `not_outerSphericalMonogenic_restrict_printed` |
| [BDKD07, (5.11), p. 14]: the symbol of the line kernel `H = (1/π)Pv(1/s)` | `F_{s→q}[H](q) = sgn q` | `−i sgn q`, as the proof of Proposition 5.3 states; the lost `i` cancels in the next display, so (5.9) holds: for `f = F⁻¹β`, `β` a bump about `1`, the printed form gives `∫sgn·β = −i∫sgn·β` with `∫sgn·β > 0` | `BDKD07.equation_5_11_printed`, `not_isFunctionDist_fourier_hilbert_line_sign_printed` |
| [BDKD07, (6.2), p. 15]: the symbol of `𝓗 = i(H ∗)` for `m = 1` | `F[𝓗f](t) = i sgn(t)F[f](t)` | `sgn(t)F[f](t)`, as §4.1 states; false for the same `f` at `0` | `BDKD07.equation_6_2_printed`, `not_forall_lineHilbert_eq_fourierInv_printed` |
| [BDS05, §3, p. 9]: the first definition of `d*` | `d*(ω_A dx^A) = ∑_{j=1}^r (−1)^j ∂_{x_j}ω_A dx^{A∖{i_j}}` | `∂_{x_{i_j}}ω_A`, as on p. 12; on `ℝ²`, `ω = x₀dx⁰` gives `−1` for `0` | `BDS05.section_3_dStar_printed`, `not_forall_dStar_single_printed` |
| [BDS05, §4, table, p. 21]: `E⌋ + E⌉` | `∑ⱼ xⱼ(dxʲ ∨)` | `−∑ⱼ xⱼ(Dxʲ ∨)`, as in Lemma 4.1 (iii) | `BDS05.table_2_euler_sum_printed`, `eulerContract_add_eulerInflate_ne_printed` |
| [BDS05, §4, table, p. 21]: `∂_{xⱼ}⌉` | `−dxʲ •` | `−dxʲ ∧`, as on p. 15 | `BDS05.table_2_inflation_printed`, `inflation_ne_printed` |
| [BDS05, §5, p. 22]: after Proposition 5.1, `dω^r = 0` | iff `a^{r+1}` is harmonic | only if: `dω = dd*a`; on `ℝ²`, `a = x₀dx⁰ ∧ dx¹`, `b = 0`, `ω = −dx¹` | `BDS05.proposition_5_1_remark_d_printed`, `not_forall_d_eq_zero_iff_harmonic_printed` |
| [BDS05, §5, p. 22]: after Proposition 5.1, `d*ω^r = 0` | iff `b^{r−1}` is harmonic | only if: `d*ω = d*db`; on `ℝ²`, `b = x₀`, `a = 0`, `ω = dx⁰` | `BDS05.proposition_5_1_remark_dStar_printed`, `not_forall_dStar_eq_zero_iff_harmonic_printed` |
| [BDS05, §5, p. 22]: after Proposition 5.2, `∂⁺F_r = 0` | iff `A_{r+1}` is monogenic | only if; the image of the form witness | `BDS05.proposition_5_2_remark_dPlus_printed`, `not_forall_dPlus_eq_zero_iff_monogenic_printed` |
| [BDS05, §5, p. 22]: after Proposition 5.2, `∂⁻F_r = 0` | iff `B_{r−1}` is monogenic | only if; the image of the form witness | `BDS05.proposition_5_2_remark_dMinus_printed`, `not_forall_dMinus_eq_zero_iff_monogenic_printed` |
| [BDS05, §6, p. 28]: a closed real-analytic form on `B(0, R)` | its homogeneous expansion converges on `B(0, R)` | on the ball of convergence of its power series at `0`; `(1 + x₀²)⁻¹ dx⁰ ∧ dx¹` on `B(0, 2)` | `BDS05.section_6_analytic_printed`, `not_forall_homogeneous_expansion_printed` |
| [BDS05, Remark 6.1 (iii), p. 29]: the inversion formula | `φ = (𝓛*_E⁻¹E⌉d* + 𝓛*_E⁻¹d*E⌉)φ` for every polynomial form | for forms without constant top-degree part; fails at `dx⁰ ∧ ⋯ ∧ dx^m` for every linear `𝓛*_E⁻¹` | `BDS05.remark_6_1_iii_printed`, `not_forall_eq_lieEulerStarInv_add_printed` |
| [BDeSS06, Lemma 4.2, p. 6]: the rotation lemma | `exp(±π/2 L₁₂)[f](y₁, y₂) = f(∓y₂, ±y₁)` for every real-analytic `f` on `ℝ²` | for restrictions of entire functions on `ℂ²`; the series diverges for `f(y) = 1/(1 − 2(y₁ + iy₂)e^{−|y|²})` at `y = (2^{−1/2}, 0)` | `BDeSS06.lemma_4_2_printed`, `not_forall_hasSum_angularDerivPlane_iterate_of_analytic` |
| [BDeSS03, §5, Proposition, p. 11]: `S_k(∂)e^{−|x|²/2}` | `= (−1)ᵏ/(2π^{(m−1)/2}) A_{m−1}Γ((m−1)/2) S_k(x)e^{−|x|²/2}` | `(−1)ᵏS_k(x)e^{−|x|²/2}` (Hobson); at `m = 3`, `S_0 = 1` the printed constant is `2` | `BDeSS03.proposition_printed`, `not_forall_scalarPolynomialDiffOp_gaussian_printed` |
| [BDeSS03, §5, proof of the Proposition, p. 12]: `(S_kV)^` | `= (−i)ᵏ2^{m/2−1}√π A_{m−1}Γ((m−1)/2) S_kV` | `(−i)ᵏ(2π)^{m/2} S_kV` (Hecke); the Funk–Hecke constant takes `A_{m−2}` | `BDeSS03.section_5_fourier_last_printed`, `not_forall_integral_cexp_mul_polyEval_gaussian_printed` |
| [BDeSS03, §5, p. 12]: combining (4) | the constant `A_{m−1}Γ((m−1)/2)/(2π^{(m−1)/2})` | `1` | `BDeSS03.section_5_combined_printed`, `not_forall_gaussianDirectionalTerm_smoothRightDirac_printed` |
| [BDeSS03, §5, p. 13]: the decomposition into `H̄_{s,k}` | the same constant | `1` | `BDeSS03.section_5_decomposition_printed`, `not_forall_gaussianDirectionalTerm_cliffordHermiteFactorBar_printed` |
| [BDeSS03, §5, p. 13]: the `σ`-scaled decomposition | the same constant | `1` | `BDeSS03.section_5_decomposition_sigma_printed`, `not_forall_gaussianDirectionalTerm_inv_smul_printed` |
| [BDeSS03, §5, p. 14]: `D^{√2σ}_{i₁−i₂,…,i_m}` | `A_{m−1}Γ((m−1)/2)/(π^{m−1/2}2^{m/2+1}σ^{m+i₁})` | `1/((2π)^{m/2}σ^{m+i₁})` | `BDeSS03.section_5_final_printed`, `not_forall_hermiteFilterMulti_printed` |
| [BDeSS03, (6), p. 15]: the localized signal | `V^σ(x − p)L = ∑ⱼ L_j^σ(p)K̄_j^σ(x − p)` "under very general conditions" | for finite expansions, and in `L²` for signals radial about `p`; `L = x₁x₂e^{−|x|²/2}`, `p = 0`: every coefficient vanishes | `BDeSS03.equation_6_printed`, `not_forall_cliffordHermiteLocalizedExpansion_printed` |
| [BDeSS03, (10), pp. 15, 20]: the pattern expansion | `L = ∑_p ∑ⱼ L_j^σ(p) P_j(x − p)` | wherever (6) holds at every grid point; `sin(2πx₁/T)sin(2πx₂/T)` on `Tℤᵐ` | `BDeSS03.equation_10_printed`, `not_forall_cliffordHermitePatternExpansion_printed` |
| [BDeSS03, §7, p. 17]: the localized signal | `LV^σ(x − p) = ∑ⱼ∑ₗ L_{j,l}^σ(p)K̄_{j,l}^σ(x − p)`, one `P_l` per degree | for finite expansions; for every `m ≥ 3`, `P_l = (x₂ + x₁e₁e₂)ˡ`, `L = x₃(2x₃² − 3x₁² − 3x₂²)`, `p = 0`: every coefficient vanishes | `BDeSS03.section_7_genDecomposition_printed`, `not_forall_genCliffordHermiteLocalizedExpansion_printed` |
| [BDeSS03, §9, finite rod, p. 22]: the extrema of `T_1^σ(p₁e₁)` | a maximum at `p₁ = 1`, a minimum at `p₁ = −1` | the maximum at `−(1 + s*)`, the minimum at `1 + s*`, `s*` the root of `se^{−s²/σ²} = (2 + s)e^{−(2+s)²/σ²}`; `T(1) < 0 < T(−1)` | `BDeSS03.section_9_finite_rod_extrema_printed`, `not_isMaxOn_isMinOn_finiteRodCoefficient_axis_printed` |
| [BDeSSqh, §4.2, (6), p. 7]: the localized signal | `V^σ(x − p)L = ∑ⱼ L_j^σ(p)K̄_j^σ(x − p)` "under very general conditions" | for finite expansions; `L = xy e^{−|x|²/2}`, `p = 0`: every coefficient vanishes, as in [BDeSS03, (6)] | `BDeSSqh.equation_6_printed`, `not_forall_quaternionHermiteLocalizedExpansion_printed` |
| [BDeSSqh, §4.2, (10), pp. 8, 14]: the pattern expansion | `L = ∑_p ∑ⱼ L_j^σ(p) P_j(x − p)` | wherever (6) holds at every grid point; `sin(2πx/T)sin(2πy/T)` on `Tℤ³` | `BDeSSqh.equation_10_printed`, `not_forall_quaternionHermitePatternExpansion_printed` |
| [BDeSSqh, (9), p. 14]: `L_n^{√2μ}(p)` | `… exp(−|x − p|/(2μ²)) …` | `exp(−|x − p|²/(2μ²))`; at `L = 1`, `n = 0`, `p = 0` the printed right side scales like `μ³` | `BDeSSqh.equation_9_printed`, `not_forall_quaternionHermiteCoeff_sqrt_two_mul_printed` |
| [BDeSSqh, §7, finite rod, p. 17]: the extrema of the coefficient | a maximum at `p₁ = 1`, a minimum at `p₁ = −1` | the maximum at `−(1 + s*)`, the minimum at `1 + s*`, as in [BDeSS03, §9] | `BDeSSqh.section_7_finite_rod_extrema_printed`, `not_isMaxOn_isMinOn_quaternionFiniteRodCoefficient_axis_printed` |
| [Bra78s, Lemma 3.3, p. 12]: `G_{p,α}(f)` | open and dense in `Ω` for `f` differentiable on an open subset of a separable normed space | when `V` is a Baire space (complete); the proof's nested balls need completeness: on the finitely supported sequences in `ℓ²`, `f(x) = ∑ xₖ² sin(1/xₖ)` is differentiable with `G_{‖·‖,1/2} = ∅` | `Bra78s.lemma_3_3_printed`, `not_forall_isOpen_and_subset_closure_uniformDifferentiabilitySet_printed` |
| [Bra78s, Theorem 4.2, p. 21]: (ii) ⇒ (i) | quasi-uniform convergence of the `g_{n,x₀}` on `K` gives `f` differentiable in `K` | differentiable relative to `K`; the `g` see `f` only on `K`: `K = {0}`, `fₙ = 0`, `f = \|·\|` | `Bra78s.theorem_4_2_printed`, `not_forall_hasSeminormDerivAt_iff_convergesQuasiUniformlyOn_printed` |
| [BDeSE06, §2, p. 4]: outer spherical monogenics | `Q_k(ω) = ωP_k(ω)` for `Q_k(x) = x̄/\|x\|^{m+2k} P_k(x)` | `Q_k(ω) = −ωP_k(ω)`, since `x̄ = −x`: `k = 0`, `P₀ = 1`, `ω = e₁` | `BDeSE06.section_2_outer_printed`, `not_outerSphericalMonogenic_restrict_printed` |
| [BDeSE06, §3 (A), p. 5]: `P[f]` | harmonic in `ℝᵐ∖S^{m−1}` and vanishing at infinity | vanishing at infinity for `m ≥ 3`; for `m = 2`, `P[1] = −1` outside the disc | `BDeSE06.section_3_A_vanishing_printed`, `not_forall_tendsto_cocompact_spherePoissonTransform_two_printed` |
| [BDeSE06, §3 (A), p. 5]: `P^ext[f]` | the unique harmonic function outside the ball vanishing at infinity with boundary value `f` | for `m ≥ 3`; for `m = 2`, `P^ext[1] = 1` | `BDeSE06.section_3_A_exterior_vanishing_printed`, `not_forall_tendsto_cocompact_kelvinTransform_spherePoissonTransform_two_printed` |
| [BDeSE06, proof of Theorem 2, p. 8] | `(k/(m + k − 2))² < 1` for all `k ∈ ℕ` | `< 1` for `m ≥ 3`, `≤ 1` for `m ≥ 2`: `m = 2`, `k = 1` gives `1` | `BDeSE06.theorem_2_coefficient_printed`, `not_forall_sq_div_lt_one_printed` |
| [BDeSE06, proof of Theorem 2, p. 8] | `\|D^int[f]\| ≤ \|f\|²` | `\|D^int[f]\| ≤ \|f\|`; the printed bound fails for `f = tω`, `t = 1/(2\|ω\|)`, where `D^int f = −f` | `BDeSE06.theorem_2_bound_printed`, `not_forall_norm_sphereInteriorHilbert_le_sq_printed` |
| [BDeSE06, §5, remark (ii), p. 9] | for `m = 2` the interior and exterior `D`-transforms coincide | for `m = 2`, `D^ext = −D^int` (witness `ω`); for `m ≥ 3` they differ | `BDeSE06.remark_ii_printed`, `not_sphereInteriorHilbert_eq_sphereExteriorDTransform_two_printed` |
| [BDeS08, §5, p. 9]: `C[ζ/\|ζ\|^m]` | `x/\|x\|^m` in `Ω⁻` | `−x/\|x\|^m` in `Ω⁻`, by the exterior Cauchy formula, `0 ∈ Ω⁺` | `BDeS08.section_5_example_position_outer_printed`, `not_forall_hypersurfaceCauchy_positionKernel_eq` |
| [BDeS08, §5, p. 9]: `ζ/\|ζ\|^m` | in `H₂⁻(∂Ω)` with `H[ζ/\|ζ\|^m] = −ζ/\|ζ\|^m` | when `0 ∈ Ω⁺` (assumed tacitly); for `0 ∈ Ω⁻` it is in `H₂⁺(∂Ω)` and `H` fixes it | `BDeS08.section_5_example_position_hilbert_printed`, `hypersurfaceHilbert_positionKernel_ne_neg` |
| [BDeS08, Proposition 6.1, p. 10] | `S(ζ, x) = P[(1/a_m) ν(ζ)(ζ − x)/\|ζ − x\|^m]` | `S(ζ, x) = P[C(ζ, x)] = −P[(1/a_m) ν(ζ)(ζ − x)/\|ζ − x\|^m]`, since `ν̄ = −ν`, `x̄ − ζ̄ = ζ − x` | `BDeS08.proposition_6_1_printed`, `P_szegoPrintedFun_ne` |
| [BDeS08, proof of Proposition 6.3, p. 11] | `S̄S = \|S\|²` for `S` scalar plus bivector | for `m ≤ 3`; for `m ≥ 4`, `a = e₁e₂ + e₃e₄` gives `āa = 2 − 2e₁e₂e₃e₄` | `BDeS08.proposition_6_3_printed`, `not_forall_parabivector_cliffordConj_mul_self_eq_algebraMap` |
| [BDeS08, Lemma 9.2, p. 18] | `(∂*)² = −Δ` for `∂* = N∂N` | `(∂*)²F = NΔ(NF)`: `N = x/\|x\|`, `F = 1` gives `(m − 1)/\|x\|²` | `BDeS08.lemma_9_2_printed`, `not_forall_diracStar_diracStar_eq_neg_smoothLaplacian` |
| [BDeS08, Proposition 9.3 (iii), p. 19] | `F = F₁ − F₂` harmonic in `∂Ω̃ ∖ ∂Ω` | not in general: the unit ball, `f = −ν`, `F = −x/\|x\|` outside `0` | `BDeS08.proposition_9_3_iii_printed`, `not_forall_szegoExtension_harmonic` |
| [BDKD07b, §2, p. 448]: `E_g` | the fundamental solution of `∂_g`, `∂_g E_g = δ` | `∂_g E_g = δ/√det G̃`, since `\|x\|` is the `G̃`-norm: `G̃ = 4·1` | `BDKD07b.section_2_fundamental_solution_printed`, `exists_metricDistributionalDirac_metricFundamentalSolution_ne` |
| [BDKD07b, §2, p. 448]: `F_g` | the fundamental solution of `Δ_g`, `Δ_g F_g = δ` | `Δ_g F_g = δ/√det G̃` (`n ≥ 3`): `G̃ = 4·1` | `BDKD07b.section_2_laplace_fundamental_printed`, `exists_integral_metricNewtonKernel_mul_metricLaplacian_ne` |
| [BDKD07b, §2, p. 448] | `D_g C_g = ē₀e⁰δ` | `D_g C_g = ē₀e⁰δ/√det G̃`: `G̃ = 4·1` | `BDKD07b.section_2_cauchy_riemann_kernel_printed`, `exists_metricDistributionalCauchyRiemann_metricCauchyKernel_ne` |
| [BDKD07b, §3, p. 449] | `lim_{x⁰→0+} Q_g(x⁰, ·) = H_g/√det G̃` | `(H_g + wδ)/√det G̃`, `w = ∑ₖ(G⁻¹u)ₖeₖ`, `u = (g₀₁, …, g₀ₘ)`; the printed form holds for `u = 0`: `g₀₁ = 1`, `m ≥ 1` | `BDKD07b.section_3_conj_poisson_limit_printed`, `not_tendsto_integral_metricConjPoissonKernel_printed` |
| [BDKD07b, §3, p. 449] | `lim_{x⁰→0±} 𝒬_g[f] = H_g ∗ f/√det G̃` | `(H_g ∗ f ± wf)/√det G̃`: same witness | `BDKD07b.section_3_conj_poisson_transform_limit_printed`, `not_tendsto_metricConjPoissonTransform_printed` |
| [BDKD07b, §§3–4, pp. 449–450, (3)]: Plemelj–Sokhotski | `lim_{x⁰→0±} 𝒞_g[f] = (±½ē₀e⁰f + ½𝓗_g[f])/√det G̃` | `(±½f + ½𝓗_g[f])/√det G̃`, since `ē₀e⁰ + ē⁰w = 1`; equal for `u = 0`, where `ē₀e⁰ = 1`: same witness, both signs | `BDKD07b.equation_3_printed`, `not_tendsto_metricCauchyIntegral_printed` |
| [BDeSSV09, §2, p. 5]: the umbrella | the curvature vectors `Bⱼ`, pairwise at the angle `cos α = −4g`, are possible for `g ∈ ]−1/4, 1/4]`, `g ≠ 1/(4(m − 1))` | only for `−1/4 ≤ g ≤ 1/(4(m − 1))`: `m = 3`, `g = 1/4`, three unit vectors with pairwise inner product `−1` | `BDeSSV09.section_2_umbrella_printed`, `not_umbrella_printed` |
| [BDeSSV09, Lemma 4.2, p. 9] | `∫ fΔⱼ^±[g] = −∫ Δⱼ^±[f]g` | `−∫ Δⱼ^∓[f]g`, as the proof derives: `m = 1`, `f = g = δ` | `BDeSSV09.lemma_4_2_printed`, `not_finsum_mul_gridFwd_printed` |
| [BDeSSV09, Theorem 4.6, p. 11]: Cauchy–Pompeiu | the term `∫ (ψ_B∂̌)E(x − y)g(x)` | `∫ E(x − y)(ψ_B∂̌)g(x)`, as the derivation before it has: `m = 1`, `B = {0}`, `y = 0`, `E = −[x ≥ 1]e⁺ − [x ≥ 0]e⁻`, `g = δ₁` | `BDeSSV09.theorem_4_6_printed`, `not_cauchyPompeiu_printed` |
| [BDeSSV09, Theorem 4.7, p. 12]: Cauchy's integral formula | the term `∫ (ψ_B∂̌)E(x − y)f(x)` | `∫ E(x − y)(ψ_B∂̌)f(x)`: the same `E`, `f(1) = e⁺`, `f(−1) = −e⁻`, monogenic on `{0}` | `BDeSSV09.theorem_4_7_printed`, `not_cauchyIntegral_printed` |
| [BDeSSV09, (4.6), p. 13] | `Ê = G/G²` solves `ÊG = 1` wherever `G(ξ) ≠ 0` | only where `G(ξ)² ≠ 0`: the model with `m = 2`, `g = 1/2`, `ξ = (π/2, π/2)` has `G ≠ 0`, `G² = 0` | `BDeSSV09.equation_4_6_printed`, `not_forall_exists_mul_eq_one_printed` |
| [BDeSSV09b, Lemma 2, p. 64] | `∫ fΔⱼ^±[g] = −∫ Δⱼ^±[f]g` | `−∫ Δⱼ^∓[f]g`, as in [BDeSSV09, Lemma 4.2]: `m = 1`, `f = g = δ` | `BDeSSV09b.lemma_2_printed`, `not_finsum_mul_gridFwd_printed` |
| [BDeSSV09b, (9), p. 66] | `Ê = G/G²` solves `ÊG = 1` wherever `G(ξ) ≠ 0` | only where `G(ξ)² ≠ 0`, as in [BDeSSV09, (4.6)]: `m = 2`, `g = 1/2`, `ξ = (π/2, π/2)` | `BDeSSV09b.equation_9_printed`, `not_forall_exists_mul_eq_one_printed` |
| [BDeSSV09b, §7, p. 68]: the umbrella | the curvature vectors, pairwise at the angle `cos α = −4g`, need `g ∈ ]−1/4, 1/4]` | they exist iff `−1/4 ≤ g ≤ 1/(4(m − 1))`: `m = 3`, `g = 1/4` | `BDeSSV09b.section_7_umbrella_printed`, `not_umbrella_printed` |
| [BDeSES08, p. 2] | `2(XY + YX) = XY − 2H` | `4XY − 2H`, since `[X, Y] = H`: the printed form forces `r²Δ = E(E + m − 2) + Δ_LB` to fail, `r²Δ(x²) = 2m x² ≠ 0` | `BDeSES08.casimir_step_printed`, `not_two_smul_ospX_mul_ospY_add_printed` |
| [BDeSES08, Theorem 1, p. 2] | the eigenvalue of `C` on `x^{k−j}M_j` is `j(j + m − 1)` | `j(j + m − 1) + m(m − 2)/4`, by (1): `m ≥ 3`, `k = j = 0`, `f = 1` | `BDeSES08.theorem_1_eigenvalue_printed`, `not_forall_polynomialOspCasimir_printed` |
| [BDeSES08, Theorem 1A, p. 3] | the eigenvalues of `Γ` on `P_k` are `d_ℓ = −ℓ` (`ℓ` even), `m + ℓ` (`ℓ` odd) | `−(k − ℓ)` (`ℓ` even), `k − ℓ + m − 1` (`ℓ` odd) on `x^ℓM_{k−ℓ}`: `m + 1` is no eigenvalue of `Γ` on `P₁` | `BDeSES08.theorem_1A_printed`, `not_forall_exists_polynomialAngular_eq_printed` |
| [BDeSES08, (4), p. 4] | `I[∂ᵢI f] = −(m + 2k − 2)xᵢf + x(x∂ᵢf + eᵢf)` | `+(m + 2k − 2)xᵢf`, since `I² = −1`: `f = 1`, `x = eᵢ` | `BDeSES08.equation_4_printed`, `not_smoothInversion_smoothPartial_printed` |
| [BDeSES08, Lemma, p. 4] | `−(m + 2k − 2)π_M(xᵢf) = I[∂ᵢI f]` | `+(m + 2k − 2)π_M(xᵢf)`: `f = 1`, `x = e₁` | `BDeSES08.lemma_printed`, `not_neg_smul_monogenicProjection_printed` |
| [BDeSES08, Theorem 2, p. 4] | `c_k = (−1)ᵏ(m + 2k − 2)⋯(m + 2)m` | `(−1)^{k+1}(m + 2k − 2)⋯(m + 2)m`: `k = 1`, `f = x₁`, `c₁ = m` | `BDeSES08.theorem_2_printed`, `not_inversionFormula_printed` |

Declaration names are in the `CliffordAnalysis` namespace. Each entry is also discussed where the
result is stated.

## AI-assisted development

AI tools were used extensively during implementation and proof engineering, including code generation, proof search, refactoring, and documentation assistance; the models used were Anthropic's Claude Opus 5, Claude Opus 5.5 and Claude Fable 5.1, through Claude Code. Responsibility for the mathematical content remains with the author: theorem statements, conventions, assumptions, coefficient models and publication-level claims are the author's, and Lean provides machine-checked verification of the formal proofs. What that verification does **not** cover is whether a formal definition means what its classical name suggests, which is the subject of the theorem/reference audit. The thirteen references above have been read, and the statements each covers are pinned in the reference key; for [Sch66], the reference [BDS82] gives for the classical theory of distributions, these are the two classical facts the distribution layer proves.
