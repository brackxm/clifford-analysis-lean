# Main results

- [Polynomials and the Fischer decompositions](polynomials-and-fischer.md)
- [The Cauchy–Kovalevskaya extension and Fueter polynomials](ck-and-fueter.md)
- [Smooth functions and the local theory](smooth-and-local.md)
- Analysis on the sphere and the ball:
  - [Spherical harmonic and monogenic analysis](spherical-analysis.md)
  - [Potential theory on the sphere and ball](potential-theory.md)
  - [Sphere integrals and differential operators](sphere-integrals-and-operators.md)
  - [Hardy and Bergman spaces](spherical-analysis.md#hardy-and-bergman-spaces)
  - [The Szegő diagonal on smooth domains](sphere-integrals-and-operators.md#the-szegő-diagonal-on-smooth-domains)
  - [Clifford–Hermite and Clifford–Gegenbauer polynomials](orthogonal-polynomials.md)
- [Axial functions and distributions](axial-and-distributions.md)
- [Hermitean Clifford analysis](hermitean.md)
- [Quaternionic Hermitean Clifford analysis and `osp(4|2)`](quaternionic.md)
- [Several complex variables](several-complex-variables.md)
- [Discrete Clifford analysis](discrete.md)
- [The sources in their own terms](sources.md)
- [Module inventory by directory](module-inventory.md)

Each area has a module list; the [module inventory by directory](module-inventory.md) lists every
other module under its directory. For source attributions and changes in conventions or
hypotheses, see the declaration docstrings and the [reference key](../references.md#reference-key).
The core model uses real Clifford-algebra-valued polynomials and functions, with actions of
`Spin` and `O(n)`. The results also include complex Clifford and spinor coefficient models.

## Overview

- **Clifford algebra and polynomial operators.** The abstract identity `D² = −Δ` for commuting
  coordinate operators and a negative orthonormal Clifford frame; the canonical Euclidean frame on
  `Fin n → ℝ`; the basis of `Cl_{0,n}` by the ordered monomials `e_S`, with the
  multiplication table `e_{S}e_T = ±e_{S△T}` and `[āa]₀ = ∑_{S}a_S²`; Clifford-valued
  polynomials, their homogeneous, harmonic and monogenic pieces, and the operator algebra
  `X² = −|x|²`, `DX+XD = −2E−n`, `[E,X] = X`, `[E,D] = −D` (the first holds by definition; its
  content is `polynomialRadiusSq_tmul`). See [Dirac factorization](polynomials-and-fischer.md#dirac-factorization) and
  [Homogeneous polynomial calculus](polynomials-and-fischer.md#homogeneous-polynomial-calculus).
- **Fischer decompositions.** The monogenic, harmonic and scalar Fischer decompositions, with
  uniqueness, as internal direct sums, `P_d = ⨁ₛXˢM_{d−s}` and
  `P_d = ⨁ⱼ|x|^{2j}H_{d−2j}`; monogenic projections; the dimensions of the harmonic and
  monogenic spaces; **Almansi's theorem** for `ker Dᵐ` and `ker Δᵐ` [MR02]; the Fischer
  inner product and the Clifford-valued Fischer form, with positive definite scalar part, for which
  all three decompositions are orthogonal; and **Fischer's theorem** for an arbitrary homogeneous
  `p` [Fis18]. See [Fischer decomposition](polynomials-and-fischer.md#fischer-decomposition) through
  [The Clifford-valued Fischer form](polynomials-and-fischer.md#the-clifford-valued-fischer-form).
  See also the [Fischer decomposition with spinor coefficients](../../CliffordAnalysis/Polynomial/SpinorFischer.lean).
- **The angular operator, the monogenicity criterion, reflections and `Spin`.**
  `Γ = −XD−E` with its eigenvalues on the Fischer pieces, and the converse; `f` is monogenic
  iff `f` and `Xf` are harmonic, on polynomials and smooth functions; reflections and mathlib's
  `spinGroup` act on polynomials and on smooth functions, commuting with `D` and `X`. See
  [The angular operator and the monogenicity criterion](polynomials-and-fischer.md#the-angular-operator-and-the-monogenicity-criterion)
  and [Reflections and the Spin action](polynomials-and-fischer.md#reflections-and-the-spin-action).
- **Cauchy–Kovalevskaya extension and Fueter polynomials.** The finite polynomial CK extension with
  boundary recovery, uniqueness and its dimension formula; explicit Fueter bases and the transported
  CK/Fueter algebra; the right `Cl_{0,n}`-module structure, the right Dirac operator and
  two-sided monogenics; the Fueter expansion; plane-wave spanning [Som88]; and three independent
  proofs of monogenicity for the symmetrized Fueter polynomial. Averaging over all permutations
  of the factor positions gives `CK(xᵅ)`. The divided-power convention gives `CK(xᵅ/α!)`. See
  [Fueter conventions](../conventions.md#cauchykovalevskaya-and-fueter-conventions),
  [Polynomial Cauchy–Kovalevskaya extension](ck-and-fueter.md#polynomial-cauchykovalevskaya-extension) through
  [Plane-wave spanning](ck-and-fueter.md#plane-wave-spanning), and
  [The right Clifford-module structure](polynomials-and-fischer.md#the-right-clifford-module-structure).
- **Harmonic functions in `n+1` variables.** `DD̄ = D̄D = Δ_{n+1}` for the conjugate CK
  operator; every harmonic polynomial on `ℝ^{n+1}`, `n ≥ 1`, is the scalar part of a
  CK-monogenic one [BDS82, 8.6], and the analogue on `ℝⁿ` for `n ≠ 1`; conjugate
  harmonics [BDS02], paravector-valued ones, and the Riesz system [Del07]. The polynomial Dirac
  operator is surjective in positive dimension. See
  [The conjugate CK operator and harmonic scalar parts](ck-and-fueter.md#the-conjugate-ck-operator-and-harmonic-scalar-parts)
  and [Conjugate harmonics and the Riesz system](ck-and-fueter.md#conjugate-harmonics-and-the-riesz-system).
- **Gegenbauer polynomials and the Fueter–Sce theorem.** The one-variable `Cₖ^μ` satisfy
  Rodrigues' formula and form a complete orthogonal system for `μ > −½`, `μ ≠ 0`. The CK
  extensions of `xˢPₖ` admit the Gegenbauer closed form of [DSS92, III.2.2], and the CK-monogenic
  polynomials have a Fischer decomposition. The polynomial **Fueter–Sce theorem** [DDG23] and
  **Sommen's generalization** [Som00] use odd spatial dimension `n`. See
  [The one-variable Gegenbauer polynomials](ck-and-fueter.md#the-one-variable-gegenbauer-polynomials),
  [CK extensions of the Fischer pieces](ck-and-fueter.md#ck-extensions-of-the-fischer-pieces) and
  [The Fueter–Sce theorem](ck-and-fueter.md#the-fuetersce-theorem).
- **Smooth functions.** A smooth Clifford-valued function model with no norm imposed on the
  Clifford algebra, proved canonical (independent of the basis, and agreeing with `ContDiff` for any
  compatible norm); injective polynomial realization compatible with derivatives and with `D`;
  `D² = −Δ` against mathlib's `InnerProductSpace.laplacian`; the local theory on open sets;
  the Cauchy kernel, left and right monogenic off the origin, the inversion, and reflections in
  hyperplanes and spheres. See [Smooth Euclidean realization](smooth-and-local.md#smooth-euclidean-realization) through
  [The Cauchy kernel, the inversion and reflections in spheres](smooth-and-local.md#the-cauchy-kernel-the-inversion-and-reflections-in-spheres).
- **Spherical monogenics and harmonics, inner and outer.** Restriction to `S^{n−1}`, injective on
  each homogeneous piece for `n ≥ 1`, with monogenic dimension `2ⁿC(n+d−2,d)` and harmonic
  dimension `C(n+k−1,k)−C(n+k−3,k−2)` for `k ≥ 2`. The harmonic dimensions in degrees `0` and
  `1` are `1` and `n`. The theory also covers outer spherical monogenics, with
  `I*:M⁺(k) ≅ M⁻(k)` for `n ≥ 2`; Euler's identity and the smooth operator relations; the
  Kelvin transform and the outer spherical harmonics. See
  [Spherical monogenics](polynomials-and-fischer.md#spherical-monogenics),
  [Spherical harmonics](polynomials-and-fischer.md#spherical-harmonics),
  [Outer spherical monogenics and the smooth operator relations](smooth-and-local.md#outer-spherical-monogenics-and-the-smooth-operator-relations)
  and [The Kelvin transform and outer spherical harmonics](spherical-analysis.md#the-kelvin-transform-and-outer-spherical-harmonics).
- **Analysis on the sphere.** The surface measure and polar integration; the `L²(σ)`
  pairings and their bridge to the Gaussian inner product; completeness, orthogonality, Parseval and
  the Hilbert sums, real and Clifford-valued; the rotation invariance of `σ` and the unitary
  `O(n)` and `Spin` actions, `𝓗ₖ` irreducible under `O(n)`; zonal
  harmonics and the addition theorem; the Funk–Hecke formula; the moments of the sphere, the
  mean-value property and Pizzetti's formula; the Dirichlet problem for harmonic polynomials and the
  maximum principle; the self-adjoint realizations of the Laplace–Beltrami and spherical Dirac
  operators and the Casimir operators. See
  [Polar integration and the surface measure](spherical-analysis.md#polar-integration-and-the-surface-measure) through
  [The Laplace–Beltrami operator](sphere-integrals-and-operators.md#the-laplacebeltrami-operator).
- **Harmonic analysis through the Poisson integral.** Existence and uniqueness for continuous
  Dirichlet data on the ball for `n ≥ 2`; the weak and strong maximum principles and Harnack's
  inequality and principle; the maximum modulus theorem for monogenic functions; the mean-value
  theorem for harmonic and monogenic functions and its converse; removable singularities of
  harmonic and monogenic functions and the converse of Kelvin's characterization; Weierstrass' and
  Liouville's theorems for harmonic and monogenic functions; Montel's theorem and the Fréchet space
  of monogenic functions. In dimension `n ≥ 2`, harmonic functions and `C²` solutions of `Df = 0`
  are real analytic. On connected open sets, the hyperplane uniqueness theorem uses the trace
  and normal derivative for harmonic functions, and the trace on a coordinate hyperplane for
  `C²` monogenic functions. The theory also includes Schwarz reflection, harmonic coordinates
  for smooth CK solutions, and CK uniqueness from boundary data. Cauchy's theorem, Morera's
  theorem and the Cauchy–Pompeiu and Cauchy integral formulas on boxes and balls, with the divergence
  theorem on balls and annuli, Taylor expansions in spherical monogenics, and Laurent expansions
  on annuli, including at isolated singularities and outside a ball, along with residue formulas. See
  [Harmonic analysis through the Poisson integral](potential-theory.md#harmonic-analysis-through-the-poisson-integral)
  and [Analyticity and unique continuation](potential-theory.md#analyticity-and-unique-continuation).
- **Hardy and Bergman spaces.** The library identifies `L²` boundary traces on the sphere,
  constructs reproducing kernels, and proves that the Clifford Szegő diagonal can be non-scalar
  on smooth strictly convex domains in every ambient dimension `m ≥ 4`. See
  [Hardy and Bergman spaces](spherical-analysis.md#hardy-and-bergman-spaces) and
  [The Szegő diagonal on smooth domains](sphere-integrals-and-operators.md#the-szegő-diagonal-on-smooth-domains).
- **Clifford–Hermite and Clifford–Gegenbauer polynomials.** Closed forms, the dimension shift,
  Rodrigues' formula, orthogonality and closed-form norms. The Clifford–Hermite polynomials are
  complete in Gaussian `L²`. For the Clifford–Gegenbauer polynomials on the unit ball,
  `L²(B(1);(1−|x|²)ᵅ)` is the Hilbert sum of the spaces
  `Cᵅₛ(Mₖ)`. See [The Clifford–Hermite polynomials](orthogonal-polynomials.md#the-cliffordhermite-polynomials) and
  [The Clifford–Gegenbauer polynomials](orthogonal-polynomials.md#the-cliffordgegenbauer-polynomials).
- **Dirichlet type problems on the ball.** For the matrix Dirac operator on the circulant matrix
  distributions on the unit ball of `ℝ^{2n}`, with Sobolev data: `𝒟Ξ = F`, `Ξ = G` on the sphere is
  solvable exactly when `cG − tr C G = tr T F`, `c = (−1)^{n(n+1)/2}(2i)ⁿ`, with the unique solution
  `c⁻¹(C G + T F)`; the Bergman projection is `C(tr T C)⁻¹ tr T`; and `𝒟²Ξ = F`, `Ξ = G` has a
  unique solution, given in closed form [ABBDeSMS14, Theorems 5–7]. There the Hilbert transform of
  the calculus is the matrix Hermitean Hilbert transform of [BDKDeS08], and the traces of the
  Cauchy integral are its interior and exterior boundary values [ABBDeSMS14, Theorem 4]. See
  [`Hermitian/BallSobolevCalculus.lean`](../../CliffordAnalysis/Hermitian/BallSobolevCalculus.lean) and
  [`Hermitian/BallMatrixHilbert.lean`](../../CliffordAnalysis/Hermitian/BallMatrixHilbert.lean).
- **The axial theory.** The smooth axial calculus on `ℝ^{n+1}` and the Fueter–Sce theorem and
  Sommen's generalization in odd spatial dimension `n`. The smooth theorems cover axially
  symmetric open sets, including the axis where it lies in the domain, and recover the polynomial
  theorems through the realization of CK polynomials. See
  [Axial functions and the smooth Fueter–Sce theorem](axial-and-distributions.md#axial-functions-and-the-smooth-fuetersce-theorem).
- **Distributions.** Clifford-valued distributions on `ℝⁿ` built on mathlib's
  `Distribution`, the distributional Dirac operator, left and right, extending the smooth ones, and
  the normalized Cauchy kernel as a fundamental solution, `DE = ED = δ` for `n ≥ 1`. See
  [Clifford-valued distributions](axial-and-distributions.md#clifford-valued-distributions).
- **Fourier and wavelet transforms.** The [Clifford–Fourier pair](../../CliffordAnalysis/Transform/CliffordFourierPairCalculus.lean)
  has formalized spectral and operational formulas. The continuous wavelet transform results include
  the [Clifford–Gegenbauer](../../CliffordAnalysis/Transform/CliffordGegenbauerCWT.lean),
  [Clifford–Jacobi](../../CliffordAnalysis/Transform/CliffordJacobiCWT.lean), and
  [Clifford–Laguerre](../../CliffordAnalysis/Transform/CliffordLaguerreCWT.lean) families.

- **Domains and Hardy spaces of the half-space.** On piecewise-smooth and Lipschitz domains the
  divergence theorem, Cauchy's integral formula, Green's formulae and the Hermitean formulae, with
  the area formula on a face and the boundary measure of a Lipschitz graph; on the half-space the
  Hardy spaces `Hᵖ`, `1 < p < ∞`, with the Poisson representation and the semigroup property,
  `‖P[f]‖_{Hᵖ} = ‖f‖_p` and non-tangential limits. See
  [`Harmonic/CauchyPiecewiseSmooth.lean`](../../CliffordAnalysis/Harmonic/CauchyPiecewiseSmooth.lean),
  [`Harmonic/CauchyLipschitz.lean`](../../CliffordAnalysis/Harmonic/CauchyLipschitz.lean),
  [`Forms/LipschitzGreen.lean`](../../ClassicalAnalysis/Forms/LipschitzGreen.lean) and
  [`Hardy/HardyHpHalfSpace.lean`](../../CliffordAnalysis/Hardy/HardyHpHalfSpace.lean).
- **Hermitean Clifford analysis.** On `ℝ^{2n}`: the complex structure and the Witt basis, the
  Hermitean Dirac operators and `h`-monogenic functions, the Hermitean Fischer decompositions and
  the Howe dual pair, Cauchy, Martinelli–Bochner and Koppelman integral formulae, Hilbert
  transforms, the Cauchy–Kovalevskaya extension, generalized Taylor series, and Hermitean
  Clifford–Hermite polynomials and wavelets; the Clifford-free calculus is in
  [`ClassicalAnalysis/DiracWeyl/`](../../ClassicalAnalysis/DiracWeyl/). See
  [Hermitean Clifford analysis](hermitean.md).
- **Quaternionic Hermitean Clifford analysis and `osp(4|2)`.** On `ℝ^{4n}`: the quaternionic
  structure and the splitting of the equations, the Cauchy integral formulae, the matrix Cauchy and
  Hilbert transforms and boundary value problems; `osp(4|2)`-monogenicity and the Fischer
  decompositions in symplectic harmonic analysis and for the symplectic group. See
  [Quaternionic Hermitean Clifford analysis](quaternionic.md).
- **Around Fueter's theorem.** The Fueter–Sce mapping and the Clifford–Appell polynomials,
  biaxial and two-sided axial monogenic functions, zonal harmonics through the Fueter principle,
  the harmonic generalized CK extension, inframonogenic functions, Vekua-type systems, and the
  generalized Moisil–Théodoresco and Hodge–de Rham systems with their Fischer decompositions. See
  [`Polyaxial/BiaxialFueter.lean`](../../CliffordAnalysis/Polyaxial/BiaxialFueter.lean),
  [`GeneralizedPower/ZonalFueter.lean`](../../CliffordAnalysis/GeneralizedPower/ZonalFueter.lean),
  [`FunctionTheory/CK/CKInframonogenic.lean`](../../CliffordAnalysis/FunctionTheory/CK/CKInframonogenic.lean) and
  [`Spherical/MoisilTheodorescoHodgeDeRham.lean`](../../CliffordAnalysis/Spherical/MoisilTheodorescoHodgeDeRham.lean).
- **Several complex variables.** The `∂̄`-problem for smooth `(0, q)`-forms on polydiscs and on
  `ℂⁿ`, with Hartogs' extension theorem and the Dolbeault–Grothendieck lemma. See
  [Several complex variables](several-complex-variables.md).
- **Discrete Clifford analysis.** The discrete Dirac operators on `ℤᵐ` with Stokes' and Cauchy's
  formulae and the discrete Fischer decomposition. See
  [Discrete Clifford analysis](discrete.md).
- **The sources in their own terms.** For 174 sources, [`Literature/`](../../CliffordAnalysis/Literature/)
  states the numbered results as each source states them, judged by `lake comparator`; the results
  not yet proved are stated with `sorry` in [`Open/`](../../Open/). See
  [The sources in their own terms](sources.md); the
  [module inventory by directory](module-inventory.md) lists every module that no topic page
  describes.

The [errata](../errata.md) record the errors found while formalizing the sources.
