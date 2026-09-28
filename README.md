# Clifford Analysis in Lean

A Lean/mathlib formalization of foundational **Euclidean Clifford analysis**, developed from an abstract Dirac-operator factorization through Fischer decomposition, polynomial Cauchy–Kovalevskaya extension, constructive polynomial monogenic bases with plane-wave spanning, and a smooth Euclidean layer — realization, the local theory, the Cauchy kernel, reflections, the $`\mathrm{Spin}`$ action, the inversion and the Kelvin transform — to analysis on the sphere and the unit ball, the axial theory and Clifford-valued distributions, with the special polynomials of the theory: the Clifford–Hermite polynomials with Rodrigues' formula, the Clifford–Gegenbauer polynomials on the unit ball with their orthogonality, norms and completeness, and the Cauchy–Kovalevskaya extensions of $`x^sP_k`$ through Gegenbauer polynomials. Built on the Fischer decomposition are Almansi's theorem for $`\ker D^m`$ and $`\ker\Delta^m`$, Fischer's theorem for an arbitrary homogeneous $`p`$, the Fueter–Sce theorem for the powers $`(x_0+x)^k`$ with Sommen's generalization to $`(x_0+x)^kP_k`$, and paravector-valued conjugate harmonics. The polynomial operator algebra is proved alongside these rather than underneath them — see [Homogeneous polynomial calculus](#homogeneous-polynomial-calculus).

The library formalizes, area by area in the order of the [Main results](#main-results), which follow the library's layers:

- **Clifford algebra and polynomial operators.** The abstract identity $`D^2=-\Delta`$ for commuting
  coordinate operators and a negative orthonormal Clifford frame; the canonical Euclidean frame on
  `Fin n → ℝ`; the basis of $`\mathrm{Cl}_{0,n}`$ by the ordered monomials $`e_S`$, with the
  multiplication table $`e_Se_T=\pm e_{S\triangle T}`$ and $`[\bar aa]_0=\sum_Sa_S^2`$; Clifford-valued
  polynomials, their homogeneous, harmonic and monogenic pieces, and the operator algebra
  $`X^2=-|x|^2`$, $`DX+XD=-2E-n`$, $`[E,X]=X`$, $`[E,D]=-D`$ (the first holds by definition; its
  content is `polynomialRadiusSquared_tmul`). See [Dirac factorization](#dirac-factorization) and
  [Homogeneous polynomial calculus](#homogeneous-polynomial-calculus).
- **Fischer decompositions.** The monogenic, harmonic and scalar Fischer decompositions, with
  uniqueness, as internal direct sums, $`P_d=\bigoplus_sX^sM_{d-s}`$ and
  $`P_d=\bigoplus_j|x|^{2j}H_{d-2j}`$; monogenic projections; the dimensions of the harmonic and
  monogenic spaces; **Almansi's theorem** for $`\ker D^m`$ and $`\ker\Delta^m`$ [MR02]; the Fischer
  inner product and the Clifford-valued Fischer form, with positive definite scalar part, for which
  all three decompositions are orthogonal; and **Fischer's theorem** for an arbitrary homogeneous
  $`p`$ [Fis18]. See [Fischer decomposition](#fischer-decomposition) through
  [The Clifford-valued Fischer form](#the-clifford-valued-fischer-form).
- **The angular operator, the monogenicity criterion, reflections and $`\mathrm{Spin}`$.**
  $`\Gamma=-XD-E`$ with its eigenvalues on the Fischer pieces, and the converse; $`f`$ is monogenic
  iff $`f`$ and $`Xf`$ are harmonic, on polynomials and smooth functions; reflections and mathlib's
  `spinGroup` act on polynomials and on smooth functions, commuting with $`D`$ and $`X`$. See
  [The angular operator and the monogenicity criterion](#the-angular-operator-and-the-monogenicity-criterion)
  and [Reflections and the Spin action](#reflections-and-the-spin-action).
- **Cauchy–Kovalevskaya extension and Fueter polynomials.** The finite polynomial CK extension with
  boundary recovery, uniqueness and its dimension formula; explicit Fueter bases and the transported
  CK/Fueter algebra; the right $`\mathrm{Cl}_{0,n}`$-module structure, the right Dirac operator and
  two-sided monogenics; the Fueter expansion; the classical symmetrized Fueter polynomial `V_α`,
  equal to $`\mathrm{CK}(x^\alpha)`$ for every exponent, with three independent proofs of its
  monogenicity; and plane-wave spanning [Som88]. See
  [Polynomial Cauchy–Kovalevskaya extension](#polynomial-cauchykovalevskaya-extension) through
  [Plane-wave spanning](#plane-wave-spanning).
- **Harmonic functions in $`n+1`$ variables.** $`D\bar D=\bar DD=\Delta_{n+1}`$ for the conjugate CK
  operator; every harmonic polynomial on $`\mathbb R^{n+1}`$, $`n\ge1`$, is the scalar part of a
  CK-monogenic one [BDS82, 8.6], and the analogue on $`\mathbb R^n`$ for $`n\ne1`$; conjugate
  harmonics [BDS02], paravector-valued ones, and the Riesz system [Del07]. See
  [The conjugate CK operator and harmonic scalar parts](#the-conjugate-ck-operator-and-harmonic-scalar-parts)
  and [Conjugate harmonics and the Riesz system](#conjugate-harmonics-and-the-riesz-system).
- **Gegenbauer polynomials and the Fueter–Sce theorem.** The one-variable $`C_k^\mu`$ with
  orthogonality, norms, completeness and Rodrigues' formula; the CK extensions of $`x^sP_k`$ in the
  Gegenbauer closed form of [DSS92, III.2.2] and the Fischer decomposition of the CK-monogenics; the
  **Fueter–Sce theorem** on polynomials [DDG23] and **Sommen's generalization** [Som00]. See
  [The one-variable Gegenbauer polynomials](#the-one-variable-gegenbauer-polynomials),
  [CK extensions of the Fischer pieces](#ck-extensions-of-the-fischer-pieces) and
  [The Fueter–Sce theorem](#the-fuetersce-theorem).
- **Smooth functions.** A smooth Clifford-valued function model with no norm imposed on the
  Clifford algebra, proved canonical (independent of the basis, and agreeing with `ContDiff` for any
  compatible norm); injective polynomial realization compatible with derivatives and with $`D`$;
  $`D^2=-\Delta`$ against mathlib's `InnerProductSpace.laplacian`; the local theory on open sets;
  the Cauchy kernel, left and right monogenic off the origin, the inversion, and reflections in
  hyperplanes and spheres. See [Smooth Euclidean realization](#smooth-euclidean-realization) through
  [The Cauchy kernel, the inversion and reflections in spheres](#the-cauchy-kernel-the-inversion-and-reflections-in-spheres).
- **Spherical monogenics and harmonics, inner and outer.** Restriction to $`S^{n-1}`$, injective on
  each homogeneous piece, with the dimensions $`2^n\binom{n+d-2}{d}`$ and
  $`\binom{n+k-1}{k}-\binom{n+k-3}{k-2}`$; outer spherical monogenics, with
  $`I^*:M^+(k)\cong M^-(k)`$ for $`n\ge2`$; Euler's identity and the smooth operator relations; the
  Kelvin transform and the outer spherical harmonics. See
  [Spherical monogenics](#spherical-monogenics) through
  [The Kelvin transform and outer spherical harmonics](#the-kelvin-transform-and-outer-spherical-harmonics).
- **Analysis on the sphere.** The surface measure and polar integration; the $`L^2(\sigma)`$
  pairings and their bridge to the Gaussian inner product; completeness, orthogonality, Parseval and
  the Hilbert sums, real and Clifford-valued; the rotation invariance of $`\sigma`$ and the unitary
  $`O(n)`$ and $`\mathrm{Spin}`$ actions; zonal harmonics and the addition theorem; the Funk–Hecke
  formula; the moments of the sphere, the mean-value property and Pizzetti's formula; the Dirichlet
  problem for harmonic polynomials and the maximum principle; the Laplace–Beltrami operator. See
  [Polar integration and the surface measure](#polar-integration-and-the-surface-measure) through
  [The Laplace–Beltrami operator](#the-laplacebeltrami-operator).
- **Clifford–Hermite and Clifford–Gegenbauer polynomials.** Closed forms, the dimension shift,
  Rodrigues' formula, orthogonality and closed-form norms; for the Clifford–Gegenbauer polynomials
  on the unit ball, completeness: $`L^2(B(1);(1-|x|^2)^\alpha)`$ is the Hilbert sum of the spaces
  $`C^\alpha_s(M_k)`$. See [The Clifford–Hermite polynomials](#the-cliffordhermite-polynomials) and
  [The Clifford–Gegenbauer polynomials](#the-cliffordgegenbauer-polynomials).
- **The axial theory.** The smooth axial calculus on $`\mathbb R^{n+1}`$; the Fueter–Sce theorem and
  Sommen's generalization for smooth axial data, on all of $`\mathbb R^{n+1}`$ and on the axially
  symmetric open sets, which are exactly the open $`O(n)`$-invariant ones; and the polynomial
  theorems recovered through the realization of CK polynomials. See
  [Axial functions and the smooth Fueter–Sce theorem](#axial-functions-and-the-smooth-fuetersce-theorem).
- **Distributions.** Clifford-valued distributions on $`\mathbb R^n`$ built on mathlib's
  `Distribution`, the distributional Dirac operator, left and right, extending the smooth ones, and
  the Cauchy kernel as a fundamental solution, $`DE=ED=\delta`$. See
  [Clifford-valued distributions](#clifford-valued-distributions).

Formalizing the sources found errors in them; they are listed under
[Errors found in the sources](#errors-found-in-the-sources).

The implementation is deliberately layered: the Clifford-algebra calculation is proved once abstractly and then reused in the Euclidean, polynomial, CK spatial and smooth realizations.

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

Equivalently, on a polynomial $`f`$,

```math
D(Xf)+X(Df)=-2E(f)-nf.
```

For a homogeneous polynomial of degree $`k`$, this becomes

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

The sections follow the library's layers, each after the ones it builds on: the Clifford algebra
and polynomials, with the Fischer decompositions; the Cauchy–Kovalevskaya extension and the Fueter
polynomials; the one-variable Gegenbauer theory with the CK extensions and the Fueter–Sce theorem it
serves; smooth functions; spherical monogenics and harmonics, then analysis on the sphere; the
Clifford–Hermite and Clifford–Gegenbauer polynomials; the axial theory; distributions.

### Dirac factorization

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

### Homogeneous polynomial calculus

The homogeneous layer proves that coordinate differentiation lowers degree by one, hence

```math
D:\mathcal P_k\to\mathcal P_{k-1},
\qquad
\Delta:\mathcal P_k\to\mathcal P_{k-2}.
```

The position-vector operator raises degree:

```math
X:\mathcal P_k\to\mathcal P_{k+1}.
```

The Euler operator satisfies Euler's homogeneous identity

```math
Ef=kf
```

on degree-`k` Clifford-valued polynomials.

The central Dirac–position theorem is `CliffordAnalysis.polynomialDirac_polynomialPosition_anticomm`:

```math
D(Xf)+X(Df)=-2E(f)-nf.
```

Its homogeneous specialization is `CliffordAnalysis.polynomialDirac_polynomialPosition_anticomm_homogeneous`. For homogeneous monogenic `f`, the library obtains

```math
D(Xf)=-(2k+n)f.
```

The completed operator-algebra API also exposes:

- `CliffordAnalysis.polynomialPosition_sq_eq_neg_radiusSquared` for $`X^2f=-|x|^2f`$;
- `CliffordAnalysis.polynomialEuler_polynomialPosition_commutator` for $`E(Xf)-X(Ef)=Xf`$;
- `CliffordAnalysis.polynomialEuler_dirac_commutator` for $`E(Df)-D(Ef)=-Df`$.

Radial multiplication is *defined* intrinsically as $`|x|^2:=-X^2`$, so the identity $`X^2=-|x|^2`$ holds by definition. What makes the name earned is `CliffordAnalysis.polynomialRadiusSquared_tmul`, which identifies this operator with multiplication by the scalar polynomial $`\sum_i x_i^2`$,

```math
|x|^2(a\otimes p)=a\otimes\Bigl(\bigl(\textstyle\sum_i x_i^2\bigr)p\Bigr),
```

and it is there that the Clifford anticommutation relations do the work.

The commutator theorems use $`[A,B]f=A(Bf)-B(Af)`$ and therefore state exactly $`[E,X]=X`$ and $`[E,D]=-D`$ under the repository's left-action and negative-Euclidean conventions; $`X^2=-|x|^2`$ and $`DX+XD=-2E-n`$ flip sign under the opposite quadratic form.

**These relations are results, not foundations.** The operator algebra is proved alongside the rest of the library rather than underneath it: `Polynomial/OperatorRelations.lean` has three consumers — `Polynomial/MonogenicCriterion.lean`, which uses $`[E,D]=-D`$ for $`\Delta(Xf)=X\Delta f+2Df`$, `Polynomial/HarmonicScalarPart.lean`, which uses it for $`E(Du)=(k-1)Du`$, and `Spherical/LaplaceBeltrami.lean`, which uses $`[E,X]=X`$ and $`[E,D]=-D`$ for the Laplace–Beltrami operator — and nothing else is built on them.

### Fischer decomposition

For positive dimension, the library develops the harmonic splitting and then the full finite homogeneous Fischer decomposition.

In textbook single-index form, a homogeneous degree-`d` Clifford polynomial is reconstructed as

```math
f=\sum_{s=0}^{d}X^s M_{d-s},
\qquad
M_{d-s}\in\mathcal M_{d-s}.
```

The canonical reconstruction is exposed by `CliffordAnalysis.homogeneousCliffordFischer_reconstruction_classical`, with existence packaged by `CliffordAnalysis.homogeneousCliffordFischer_classical_exists`.

Uniqueness of the monogenic coefficients in this classical expansion is proved by `CliffordAnalysis.homogeneousCliffordFischer_classical_unique`.

The public API is existence together with uniqueness of the coefficients, and — for the one-step harmonic splitting — the subspace form: `CliffordAnalysis.homogeneousHarmonic_fischer_directSum` gives $`\mathcal H_{k+1}=\mathcal M_{k+1}\oplus X\mathcal M_k`$ as a supremum together with disjointness. The *fully graded* direct sum $`\mathcal P_d=\bigoplus_s X^s\mathcal M_{d-s}`$ is `CliffordAnalysis.cliffordFischer_internal_directSum`, stated as independence together with the supremum; see below.

The implementation also contains the intermediate harmonic Fischer splitting, radial formulation, finite harmonic projector, and linear-equivalence machinery used to reach the classical statement.

### Scalar Fischer decomposition

The Clifford-valued harmonic Fischer decomposition specializes to ordinary real polynomials.
`CliffordAnalysis/Scalar/Fischer.lean` defines the scalar Laplacian from `MvPolynomial.pderiv`
and proves, for `0 < n` and homogeneous `p` of degree `d`,

```math
p=\sum_{j\le d/2}\Bigl(\textstyle\sum_i x_i^2\Bigr)^{j}H_{d-2j},
\qquad
\Delta H_{d-2j}=0,
```

with `CliffordAnalysis.exists_scalarHarmonicFischer_decomposition` for existence and
`CliffordAnalysis.scalarHarmonicFischer_components_unique` for uniqueness of the components.
The specialization goes through a retraction `polynomialScalarPart`, the grade-zero coordinate
in the canonical Clifford basis, which intertwines the Laplacian, radial multiplication and
homogeneity. The reconstruction identity itself is a purely formal telescoping statement that
holds for every `p`; the analytic content is the harmonicity and homogeneity of the components,
and the docstrings say which is which.

`CliffordAnalysis/Scalar/HarmonicDimension.lean` counts the harmonic components; see
[Spherical harmonics](#spherical-harmonics). `CliffordAnalysis/Scalar/HarmonicBasis.lean` gives an
explicit basis, `CliffordAnalysis.scalarHarmonicBasis`: for $`n>0`$, the harmonic projections
$`H_0(x^\alpha)`$ of the degree-$`k`$ monomials in which $`x_0`$ occurs at most once. They are
independent because a nonzero multiple of $`|x|^2`$ has degree at least two in $`x_0`$, and
they number $`\dim\mathcal H_k`$ because removing $`x_0^2`$ matches the other exponents with
those of degree $`k-2`$. The Clifford-valued count is
`CliffordAnalysis.finrank_homogeneousHarmonic_closedForm_of_two_le` in
`CliffordAnalysis/Polynomial/HarmonicDimension.lean`,

```math
\dim_{\mathbb R}\mathcal H_k=2^n\left[\binom{n+k-1}{k}-\binom{n+k-3}{k-2}\right],
\qquad 0<n,\ k\ge 2,
```

i.e. $`2^n`$ copies of the scalar count — that comparison is
`CliffordAnalysis.finrank_homogeneousHarmonic_eq_two_pow_mul_scalar`, in
`CliffordAnalysis/Scalar/HarmonicDimension.lean`. Non-triviality of the
Clifford-valued spaces follows for $`n\ge2`$: the monogenic dimension $`2^n\binom{n+d-2}{d}`$ is
positive, and monogenic polynomials are harmonic
(`CliffordAnalysis.homogeneousMonogenicSubmodule_ne_bot`,
`CliffordAnalysis.homogeneousHarmonicSubmodule_ne_bot`). Previously only the *scalar* harmonic
submodules were known to be nonzero.

### Monogenic projection

The Fischer machinery is used to define a degree-wise real-linear monogenic projection

```text
homogeneousMonogenicProjectionLinearMap
```

from homogeneous Clifford polynomials onto homogeneous monogenic polynomials. The API proves that the projection fixes monogenic inputs, is idempotent after reinclusion, and is surjective onto the monogenic piece.

Additional modules relate the projection to the Fischer coefficients and expose explicit structural and formula-level results.

The decomposition is also available as a statement about *submodules* rather than about
coefficients. `CliffordAnalysis/Polynomial/FischerDirectSum.lean` defines the pieces
$`X^s\cdot\mathcal M_{d-s}`$ (`CliffordAnalysis.positionMonogenicPiece`) and proves them
independent with supremum the degree-$`d`$ homogeneous piece
(`CliffordAnalysis.cliffordFischer_internal_directSum`), i.e.

```math
P_d=\bigoplus_{s\le d}X^s\,\mathcal M_{d-s}.
```

Independence is the content and does not follow from the coefficient isomorphism: that is an
isomorphism onto a product of abstract coefficient spaces, while independence is about the
images inside the polynomial space. The scalar counterpart is in
`CliffordAnalysis/Scalar/FischerDirectSum.lean`. Both are *orthogonal* direct sums: the
Clifford-valued Fischer form `CliffordAnalysis.cliffordFischerBilin` separates the pieces
`positionMonogenicPiece` by
`CliffordAnalysis.cliffordFischerInner_positionMonogenicPiece_eq_zero_of_ne`, and the scalar
form separates the `radialHarmonicPiece` of distinct indices by
`CliffordAnalysis.fischerInner_radialHarmonicPiece_eq_zero_of_ne`. See
[The Fischer inner product](#the-fischer-inner-product).

**Almansi's theorem.** Read through $`D(x^{t+1}M)=-\kappa_{t+1}x^tM`$, whose constants are
positive for $`n>0`$, the Fischer decomposition gives the kernels of the powers of $`D`$
(`CliffordAnalysis/Polynomial/Almansi.lean`): $`D^m`$ sends $`x^{t+m}M`$ to a nonzero multiple of
$`x^tM`$ and kills $`x^sM`$ for $`s<m`$, so on homogeneous polynomials
$`\ker D^m\cap P_d=\bigoplus_{s<m}x^s\mathcal M_{d-s}`$
(`CliffordAnalysis.ker_polynomialDiracLinearMap_pow_inf_homogeneous`), and summing over degrees,

```math
\ker D^m=\bigoplus_{j<m}x^j\,\ker D,
```

that is, $`D^mf=0`$ exactly when $`f=g_0+xg_1+\dots+x^{m-1}g_{m-1}`$ with every $`g_j`$ monogenic, and
the $`g_j`$ are unique (`CliffordAnalysis.polynomialDiracIterate_eq_zero_iff_exists_almansi`,
`CliffordAnalysis.almansi_unique`, `CliffordAnalysis.almansi_isInternal`) — [MR02, Theorem 2.1
and eq. (5), p. 1544], there for smooth functions on a star-like domain, here for polynomials.
`CliffordAnalysis/Scalar/Almansi.lean` proves the classical half for the Laplacian from the scalar
Fischer decomposition: $`\Delta^mp=0`$ exactly when $`p=\sum_{j<m}|x|^{2j}h_j`$ with every
$`h_j`$ harmonic, uniquely (`CliffordAnalysis.scalarLaplacian_iterate_eq_zero_iff_exists_almansi`,
`CliffordAnalysis.scalarAlmansi_unique`) — Almansi's theorem as [MR02, p. 1542] states it
and eq. (7), p. 1545, derives it. Both are theorems about polynomials.

### The Fischer inner product

Until `CliffordAnalysis/Scalar/FischerInner.lean` every "Fischer" in this library named the
*decomposition*, never the *form* it is named after, so the splitting was known to be direct but
not orthogonal. The form is defined by its coefficient expansion,

```math
\langle p,q\rangle=\bigl(p(\partial)q\bigr)(0)=\sum_\alpha\alpha!\,
(\mathrm{coeff}_\alpha p)(\mathrm{coeff}_\alpha q),
```

which is then *proved* to be $`(p(\partial)q)(0)`$: `CliffordAnalysis/Scalar/FischerOperator.lean`
substitutes the coordinate derivations for the variables of $`p`$ inside the commutative subalgebra
of endomorphisms they generate (`CliffordAnalysis.fischerOperator`) and computes the coefficients
of a repeated derivative (`CliffordAnalysis.coeff_derivationPow`), so that
`CliffordAnalysis.coeff_zero_fischerOperator` gives the classical description. The form is
symmetric and positive definite
(`CliffordAnalysis.fischerInner_self_eq_zero_iff`), bundled as
`CliffordAnalysis.fischerInnerBilin`, and its point is adjointness:

```math
\langle x_ip,q\rangle=\langle p,\partial_iq\rangle,
\qquad
\langle |x|^2p,q\rangle=\langle p,\Delta q\rangle
```

(`CliffordAnalysis.fischerInner_mul_X`,
`CliffordAnalysis.fischerInner_scalarRadiusSquared_mul`), the weights being exactly what makes
$`(\alpha+e_i)!=(\alpha_i+1)\alpha!`$ come out right. Hence a harmonic polynomial is orthogonal
to every multiple of $`|x|^2`$, and so to every radial-harmonic piece of positive index
(`CliffordAnalysis.fischerInner_eq_zero_of_scalarHarmonic`,
`CliffordAnalysis.fischerInner_radialHarmonicPiece_eq_zero`): the scalar Fischer decomposition
is orthogonal, not merely direct.

**Fischer's theorem.** The same adjointness holds for every polynomial multiplier,
$`\langle pr,h\rangle=\langle r,p(\partial)h\rangle`$
(`CliffordAnalysis.fischerInner_mul_left_eq_fischerOperator`, by induction on $`p`$ once
$`p\mapsto p(\partial)`$ is shown multiplicative, `CliffordAnalysis.fischerOperator_mul`), and it
gives Fischer's *Spaltungssatz* [Fis18, Einleitung II, p. 4] for one form
(`CliffordAnalysis/Scalar/FischerTheorem.lean`): for $`p\ne0`$ homogeneous, every real polynomial
is uniquely $`f=pq+h`$ with $`p(\partial)h=0`$,

```math
\mathbb R[x]=p\,\mathbb R[x]\oplus\ker p(\partial),
```

orthogonally, and degree by degree $`P_{j+k}=p\,P_j\oplus(\ker p(\partial)\cap P_{j+k})`$ for
$`k=\deg p`$ (`CliffordAnalysis.isCompl_range_mulLeft_ker_fischerOperator`,
`CliffordAnalysis.fischerMultiplePiece_sup_fischerKernelPiece`). Existence needs no orthogonal
complement: $`q\mapsto p(\partial)(pq)`$ is injective on the finite-dimensional $`P_j`$, since
$`p(\partial)(pq)=0`$ forces $`\langle pq,pq\rangle=0`$, hence surjective. Since
$`|x|^2(\partial)=\Delta`$, the case $`p=|x|^2`$ is the scalar splitting
$`P_{j+2}=|x|^2P_j\oplus\mathcal H_{j+2}`$ (`CliffordAnalysis.scalarRadiusSquared_fischer_splitting`);
the library's own proof of the scalar decomposition is left independent. [Fis18] states the
theorem for several forms $`f_1,\dots,f_k`$, and so does the library: for homogeneous $`f_i`$,
every real polynomial is uniquely $`M+\Phi`$ with $`M`$ in the ideal $`(f_1,\dots,f_k)`$ and
$`f_i(\partial)\Phi=0`$ for all $`i`$ (`CliffordAnalysis.isCompl_span_iInf_ker_fischerOperator`,
`CliffordAnalysis.fischer_decomposition_forms_unique`). There the injectivity argument fails, and
existence is the Fischer-orthogonal complement of the degree-$`d`$ part of the ideal in $`P_d`$,
identified by adjointness with $`\bigcap_i\ker f_i(\partial)\cap P_d`$. The source's complex
coefficients and $`\bar f_i(\partial)`$ lie outside the library's real coefficient model.

`CliffordAnalysis/Scalar/FischerOrthogonal.lean` completes this to an orthogonal direct sum in
full: iterating the adjointness, $`\langle |x|^{2i}p,q\rangle=\langle p,\Delta^iq\rangle`$
(`CliffordAnalysis.fischerInner_scalarRadiusSquared_pow_mul`), against the radial Laplacian
identity $`\Delta(|x|^{2(m+1)}H)=2(m+1)(2k+n+2m)\,|x|^{2m}H`$ on harmonics of degree $`k`$
(`CliffordAnalysis.scalarLaplacian_scalarRadiusSquared_pow_succ_mul`, transported from the
Clifford-valued identity) shows that two radial-harmonic pieces of distinct index are orthogonal
(`CliffordAnalysis.fischerInner_radialHarmonicPiece_eq_zero_of_ne`).

Here "orthogonal" is the elementwise statement, not mathlib's `OrthogonalFamily`: the polynomial
ring, which is not complete, carries no `InnerProductSpace` instance.

### The Clifford-valued Fischer form

`CliffordAnalysis/Polynomial/FischerInner.lean` builds the form of the Clifford-analysis
literature, which is $`\mathrm{Cl}_{0,n}`$-valued. With $`\bar a=\mathrm{reverse} (\mathrm{involute}\,a)`$ the Clifford conjugation (`CliffordAnalysis.cliffordConj`, which
sends every generator to its negative and reverses products), the form is defined on pure tensors
by

```math
\langle a\otimes p,\;b\otimes q\rangle=\langle p,q\rangle\,\bar a\,b
```

and extended bilinearly (`CliffordAnalysis.cliffordFischerBilin`,
`CliffordAnalysis.cliffordFischerInner`); on $`f=\sum_\alpha x^\alpha a_\alpha`$,
$`g=\sum_\alpha x^\alpha b_\alpha`$ this is the classical $`\sum_\alpha\alpha!\,\bar a_\alpha b_\alpha`$. It is sesquilinear for the right module structure, $`\langle fa,g\rangle=\bar a\langle f,g\rangle`$ and $`\langle f,ga\rangle=\langle f,g\rangle a`$
(`CliffordAnalysis.cliffordFischerInner_polynomialRightMul_left`,
`CliffordAnalysis.cliffordFischerInner_polynomialRightMul_right`), conjugate-symmetric
(`CliffordAnalysis.cliffordFischerInner_conj`), and restricts to the scalar form on scalar
polynomials (`CliffordAnalysis.cliffordFischerInner_ofMvPolynomial`). Again the point is
adjointness: $`x_i`$ is adjoint to $`\partial_i`$ and each generator is skew-adjoint, so

```math
\langle x f,g\rangle=-\langle f,Dg\rangle
```

(`CliffordAnalysis.cliffordFischerInner_polynomialPosition`; the sign is forced by $`e_i^2=-1`$ and
$`\bar e_i=-e_i`$). Hence a monogenic polynomial is orthogonal to every $`x`$-multiple, and the
monogenic summand $`M_d`$ is orthogonal to every position-monogenic piece $`x^sM_{d-s}`$ with
$`s\ge1`$ (`CliffordAnalysis.cliffordFischerInner_polynomialPosition_eq_zero_of_monogenic`,
`CliffordAnalysis.cliffordFischerInner_positionMonogenicPiece_eq_zero`): the monogenic Fischer
decomposition is orthogonal for the Clifford-valued form. Since $`|x|^2=-x^2`$ and $`D^2=-\Delta`$,
applying the adjointness twice also gives $`\langle |x|^2f,g\rangle=\langle f,\Delta g\rangle`$
(`CliffordAnalysis.cliffordFischerInner_polynomialRadiusSquared`), so a harmonic Clifford
polynomial is orthogonal to every positive radial power
(`CliffordAnalysis.cliffordFischerInner_polynomialRadiusPower_eq_zero_of_harmonic`). Iterating
the position/Dirac adjointness against $`D(x^{m+1}N)=c\,x^mN`$ for $`N`$ homogeneous monogenic
(`CliffordAnalysis.exists_polynomialDirac_polynomialPositionPower_succ`; the constants are the
classical $`D(x^{2j+1}N)=-(2k+n+2j)x^{2j}N`$ and $`D(x^{2j+2}N)=-(2j+2)x^{2j+1}N`$,
`CliffordAnalysis.polynomialDirac_polynomialPositionPower_odd` and `_even` in
`CliffordAnalysis/Polynomial/PositionPowerDirac.lean`) shows that two
position-monogenic pieces of distinct index are orthogonal
(`CliffordAnalysis.cliffordFischerInner_positionMonogenicPiece_eq_zero_of_ne`): the monogenic
Fischer decomposition $`P_d=\bigoplus_s x^sM_{d-s}`$ is an orthogonal direct sum, as the scalar
one is. `CliffordAnalysis/Polynomial/FischerRadialOrthogonal.lean` names the pieces
$`|x|^{2j}H_{d-2j}`$ of the Clifford-valued harmonic grading as submodules
(`CliffordAnalysis.radialHarmonicCliffordPiece`) and, by the same induction run on the Clifford
radial Laplacian identity, proves them pairwise orthogonal too
(`CliffordAnalysis.cliffordFischerInner_radialHarmonicCliffordPiece_eq_zero_of_ne`), and
`CliffordAnalysis/Polynomial/FischerRadialDirectSum.lean` reads their independence and spanning
off the assembly map as an `iSupIndep`/`iSup` pair and as `DirectSum.IsInternal`
(`CliffordAnalysis.cliffordHarmonicFischer_isInternal`), so this grading too is an orthogonal
direct sum in mathlib's spelling.

The scalar part is extracted and positive definite. The monomials multiply by the classical
table $`e_Se_T=\pm e_{S\triangle T}`$ with an explicit sign
(`CliffordAnalysis.euclideanCliffordMonomial_mul`), the conjugation acts on them by
$`\bar e_S=(-1)^{|S|(|S|+1)/2}e_S`$ (`CliffordAnalysis.cliffordConj_euclideanCliffordMonomial`),
so $`[\bar e_S e_T]_0=\delta_{ST}`$ and $`[\bar a a]_0=\sum_S a_S^2`$
(`CliffordAnalysis.cliffordScalarCoord_cliffordConj_mul_self`). On Clifford-valued polynomials
$`[\langle f,f\rangle]_0=\sum_S\langle f_S,f_S\rangle`$ over the Clifford coordinates $`f_S`$
(`CliffordAnalysis.cliffordScalarCoord_cliffordFischerInner_self`): nonnegative, and zero only at
$`f=0`$. Every orthogonality above is therefore an orthogonality for a genuine real inner product.
The direct sums themselves rest on the uniqueness theorems.

### The angular operator and the monogenicity criterion

Splitting $`x\partial_x=-r\partial_r-\Gamma`$ as in [DSS92, II.1.12.1, (1.39)(iv)] and reading
$`r\partial_r`$ as the Euler operator $`E`$ defines the angular operator on polynomials
(`Polynomial/Angular.lean`),

```math
\Gamma=-XD-E\qquad(\texttt{CliffordAnalysis.polynomialAngular}),
```

and the anticommutator $`DX+XD=-2E-n`$ puts it in the algebra generated by $`X`$ and $`D`$:
$`2\Gamma=n-(XD-DX)`$ (`CliffordAnalysis.polynomialAngular_two_smul`). On the monogenic Fischer
pieces it acts by a scalar: for $`M`$ homogeneous monogenic of degree $`k`$,

```math
\Gamma(X^sM)=\begin{cases}-k\,X^sM,& s\text{ even},\\ (k+n-1)\,X^sM,& s\text{ odd}\end{cases}
\qquad(\texttt{CliffordAnalysis.polynomialAngular\_polynomialPositionPower}),
```

[DSS92, II.1.12.1, Proposition 3 (i)], stated over $`\mathbb R`$ so that $`k+n-1`$ is not truncated.
Within one degree these eigenvalues are pairwise distinct for every $`n\ge1`$
(`CliffordAnalysis.angularEigenvalue_injOn`), and the converse holds — [DSS92, II.1.12.1,
Proposition 4]: for $`0<n`$, a nonzero polynomial with $`EP=\lambda P`$ and $`\Gamma P=\mu P`$ has
$`\lambda=l\in\mathbb N`$ and is a single piece $`X^sM`$ with $`s\le l`$ and $`M`$ monogenic of degree
$`l-s`$, and $`s`$ is determined by $`P`$ (`CliffordAnalysis.exists_eq_polynomialPositionPower_of_eigen`,
`CliffordAnalysis.eq_of_polynomialPositionPower_eq`; `Polynomial/AngularSpectrum.lean`,
`Polynomial/HomogeneousComponent.lean`). The source states no dimension hypothesis;
`0 < n` is the one needed, and the witnesses in `Examples/Angular.lean` show the two eigenvalues
coinciding at $`n=1`$, $`k=0`$, between different degrees.

The Laplacian of a position multiple gives the monogenicity criterion of [DSS92, II.0.2.5,
eq. (0.24)]:

```math
\Delta(Xf)=X\Delta f+2Df,\qquad\text{so}\qquad Df=0\iff \Delta f=0\ \text{and}\ \Delta(Xf)=0
```

(`CliffordAnalysis.polynomialLaplacian_polynomialPosition`,
`CliffordAnalysis.polynomialMonogenic_iff_harmonic_and_position`, `Polynomial/MonogenicCriterion.lean`).
It is the source's statement for smooth functions too, and is proved there as well, globally and
on an open set, through the product rule $`\partial_i(uf)=(\partial_iu)f+u\partial_if`$, proved
through the coordinate multiplication as a bilinear map
(`CliffordAnalysis.smoothMonogenic_iff_harmonic_and_position`,
`CliffordAnalysis.smoothMonogenicOnNhd_iff_harmonic_and_position`, `Smooth/Position.lean`).

### Reflections and the Spin action

A linear change of variables $`p\mapsto p\circ A`$ is formalized on scalar and Clifford-valued
polynomials, with the chain rule $`\partial_i(p\circ A)=\sum_jA_{ji}\,(\partial_jp)\circ A`$
(`CliffordAnalysis.pderiv_scalarLinearSubst`, `Polynomial/LinearSubstitution.lean`), which mathlib
has only for renamings of variables.
For a unit vector $`w`$, $`w\,e_j\,w=e_j-2w_jw`$ (`CliffordAnalysis.cliffordSandwich_standardBasisVector`),
so $`x\mapsto wxw`$ *is* the reflection in $`w^\perp`$ in this library's convention, and

```math
R_wf(x)=w\,f(wxw)\quad\text{has}\quad D(R_wf)=-R_w(Df)
```

(`CliffordAnalysis.polynomialDirac_polynomialReflection`): reflections preserve monogenicity
[DSS92, II.1.9.1] (`CliffordAnalysis.polynomialMonogenic_polynomialReflection`), and so does every
product of them.

The $`\mathrm{Spin}`$ action is stated in mathlib's sense. For $`s`$ in mathlib's `spinGroup`, the
conjugation $`v\mapsto s\,v\,\bar s`$ has a matrix — it exists by mathlib's own theorem that
conjugation by `spinGroup` keeps vectors vectors, so no Cartan–Dieudonné factorization is needed
— and $`L(s)f(x)=s\,f(\bar sxs)`$ commutes with $`D`$ and with $`X`$ and preserves monogenicity
[DSS92, II.1.12.2, Proposition 1] (`CliffordAnalysis.polynomialDirac_spinSubst`,
`CliffordAnalysis.polynomialPosition_spinActionLinear`,
`CliffordAnalysis.polynomialMonogenic_spinActionLinear`, `Polynomial/SpinAction.lean`); the
conjugation matrix is orthogonal, which is why $`L(s)`$ commutes with both. The action is a monoid homomorphism
`spinActionHom : spinGroup Q →* Module.End ℝ (CliffordPolynomial n)`, deliberately not a
`MulAction` instance, since `spinGroup` also acts on the same space by left multiplication.

Everything here holds on smooth functions as well — reflections, the action of every
$`s\in`$ `spinGroup`, and the commutation with $`D`$ and $`X`$, at a point, near a set and globally
(`CliffordAnalysis.SmoothMonogenic.smoothReflection`,
`CliffordAnalysis.SmoothMonogenic.smoothSpinAction`,
`CliffordAnalysis.smoothPosition_smoothSpinAction`, `CliffordAnalysis.smoothSpinActionHom`,
`Smooth/LinearSubstitution.lean`) — through the chain rule
$`\partial_i(f\circ A)(x)=\sum_jA_{ji}(\partial_jf)(Ax)`$ and the single identity
$`D(a\,(f\circ A))=b\,(Df)\circ A`$ when $`\sum_iA_{ji}e_ia=be_j`$ — and realization carries the
polynomial action to the smooth one. On the sphere, the action and its
unitarity are in [Rotations and the Spin action on the sphere](#rotations-and-the-spin-action-on-the-sphere).

### Polynomial Cauchy–Kovalevskaya extension

The `CliffordAnalysis/CK/` layer introduces a distinguished variable and develops a finite polynomial version of the Cauchy–Kovalevskaya extension.

The construction includes:

- coordinate splitting and the CK Dirac operator;
- powers of the distinguished variable;
- the finite CK series and its telescoping identity;
- boundary evaluation;
- termination of sufficiently high polynomial Dirac iterates (proved in the polynomial layer,
  `Polynomial/DiracTermination.lean`, since the statement mentions nothing CK-specific);
- the canonical finite extension `ckExtension`;
- proof that `ckExtension` satisfies the CK Dirac equation;
- distinguished-variable coefficient extraction;
- the coefficient recurrence forced by the CK equation;
- uniqueness from prescribed boundary data.

The final uniqueness theorem is `CliffordAnalysis.ckExtension_unique`: every polynomial solution of the CK equation with boundary value `f` is equal to `ckExtension f`.

Uniqueness is then packaged structurally. `ckExtensionEquiv` gives the set-level equivalence between boundary polynomials and CK-monogenic polynomials, while `ckExtensionLinearEquiv` and `ckBoundaryLinearEquiv` give the corresponding real-linear equivalences. The extension map is injective and its range is exactly the kernel of the CK Dirac operator.

For homogeneous degree `d`, CK extension preserves total degree and restricts to a linear equivalence between homogeneous boundary data and homogeneous CK-monogenic polynomials. A concrete basis is obtained by combining the canonical Clifford basis with the degree-`d` monomial basis and transporting it by CK extension. Its real dimension is

```math
2^n\binom{n+d-1}{d}.
```

The classical count for the space of homogeneous *monogenic* polynomials is proved separately,
`CliffordAnalysis.finrank_homogeneousMonogenic_closedForm`:

```math
\dim_{\mathbb R}\mathcal M_d=2^n\binom{n+d-2}{d},
```

obtained from the Fischer decomposition — assembled as a linear equivalence
`fischerAssemblyEquiv` — by telescoping against the ambient dimension. The two formulas are
different counts of different spaces and must be cited by name.

The formula displayed above, by contrast, is the dimension of the *boundary-data* space,
transported across the CK linear isomorphism; `finrank_homogeneousCKMonogenic_closedForm` counts the degree-`d` boundary data,
not solutions of the Dirac equation counted directly. It is **not** the classical dimension
formula for spherical monogenics, and two conventions must be read carefully before comparing:
the ambient dimension here is $`n+1`$, not $`n`$, and the values lie in $`\mathrm{Cl}_{0,n}`$ rather
than $`\mathrm{Cl}_{0,n+1}`$. The spherical monogenics themselves are a separate space, formalized
in `CliffordAnalysis/Spherical/Restriction.lean` and described below.

### Constructive Fueter bases

The constructive polynomial basis layer makes the CK basis explicit in classical Fueter terms.

For each spatial coordinate,

```math
\mathrm{CK}(x_i)=x_i-x_0e_i.
```

More generally,

```math
\mathrm{CK}(a x_i)=a x_i-x_0e_i a.
```

The higher Fueter monomial with Clifford coefficient `a` and exponent vector `α` is

```math
F_{a,\alpha}:=\mathrm{CK}(a x^\alpha).
```

These polynomials are monogenic, recover $`a x^\alpha`$ on the boundary, and have total homogeneous degree $`|\alpha|`$. Their boundary Dirac recursion is

```math
D(a x^\alpha)
 =\sum_i e_i a\,\partial_i(x^\alpha)
 =\sum_i e_i a\,\alpha_i x^{\alpha-\varepsilon_i}.
```

The fixed-degree CK-monogenic basis is exactly

```math
\{F_{e_S,\alpha}: |\alpha|=d\},
```

where $`e_S`$ ranges over the canonical real Clifford basis — which is the basis of ordered
Clifford monomials $`e_S=e_{i_1}\cdots e_{i_k}`$, $`i_1<\cdots<i_k`$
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

Since $`\mathrm{CK}(1)`$ is a two-sided identity on monogenics — and is the constant $`1`$
(`CliffordAnalysis.ckProductOne_eq_one`), so the unit is the ambient unit even though the product
is not the ambient product — the real subspace
`ckMonogenicSubmodule n` of polynomial CK-monogenic solutions carries a unital
associative $`\mathbb R`$-algebra structure whose multiplication is $`\star`$, and
boundary restriction is an algebra equivalence

```math
\mathtt{ckMonogenicSubmodule}\ n\;\simeq_{\mathbb R\text{-alg}}\;\mathtt{CliffordPolynomial}\ n .
```

Note that $`\star`$ is *not* the ambient pointwise product of CK polynomials. The ambient
product does not preserve monogenicity, and this is witnessed concretely rather than merely
asserted: `CliffordAnalysis.Examples.ckDirac_ambient_mul_ne_zero` exhibits two degree-one Fueter
variables in dimension two whose pointwise product is not CK-monogenic. Because
`CKPolynomial n` is itself a ring, the algebra instances install $`\star`$ as `*` on
`ckMonogenicSubmodule n`, so the coercion to `CKPolynomial n` is deliberately **not**
multiplicative — also witnessed, by `CliffordAnalysis.Examples.coe_mul_ne_mul_coe`. Both counterexamples
need $`n\ge 2`$: at $`n=1`$ the CK equation is the Cauchy–Riemann system and products of monogenics
are again monogenic.

Consequently every unit-coefficient higher Fueter monomial is obtained by a finite repeated CK product of the degree-one generators `F_{1,εᵢ}`. The arbitrary coefficient version is obtained by one additional CK product with `F_{a,0}`.

### The right Clifford-module structure

`D` and `X` act by **left** Clifford multiplication, so right multiplication by a constant
commutes with both. The classical consequence — the one that puts Clifford coefficients on the
right of every Fueter and spherical-monogenic expansion — is that the monogenic spaces are right
$`\mathrm{Cl}_{0,n}`$-modules. `CliffordAnalysis/Polynomial/RightModule.lean` and
`CliffordAnalysis/CK/RightModule.lean` supply it:

- `CliffordAnalysis.polynomialRightMul` and `CliffordAnalysis.ckRightMul`, right multiplication
  on the Clifford tensor factor, identified with algebra multiplication by a constant on the
  right (`polynomialRightMul_eq_mul_ofClifford`);
- commutation with $`\partial_i`$, $`D`$, $`\Delta`$, $`\partial_0+\underline D`$ and preservation of
  homogeneous degree, hence right submodule structures — spelled, as mathlib does, as modules
  over $`\mathrm{Cl}_{0,n}^{\mathrm{op}}`$ — on the homogeneous, harmonic, monogenic,
  CK-monogenic and homogeneous CK-monogenic spaces, each carrier-equal to the real submodule
  already in the library;
- `CliffordAnalysis.ckExtension_ckRightMul`: the CK extension is right Clifford-linear,
  $`\mathrm{CK}(fa)=\mathrm{CK}(f)a`$, proved from CK uniqueness rather than from the defining
  series;
- hence `CliffordAnalysis.ckFueterMonomial_eq_ckRightMul`: $`F_{a,\alpha}=F_{1,\alpha}\,a`$, the
  coefficient on the right.

`CliffordAnalysis/Polynomial/RightDirac.lean` adds the right operator itself,
$`D_r f=\sum_i(\partial_i f)e_i`$, and the classical **left/right duality**. Grade reversion —
the main anti-automorphism, applied to the Clifford factor — intertwines the two operators
(`CliffordAnalysis.polynomialReverse_polynomialDirac`), and everything else follows by
conjugating an involution: $`D_r^2=-\Delta`$, right monogenics are the reversions of the left
ones, they are harmonic, they form a *left* module, and
`CliffordAnalysis.finrank_homogeneousRightMonogenic_closedForm` inherits the dimension
$`2^n\binom{n+d-2}{d}`$ without a new count. The right operator and the left/right duality by
grade reversion hold, locally, on smooth functions too (`Smooth/RightDirac.lean`).

The two operators really are different: `CliffordAnalysis.Examples.polynomialDirac_ne_polynomialRightDirac`
sends $`e_0e_1x_0`$ to $`-e_1`$ on the left and $`+e_1`$ on the right. They agree on every
scalar-coefficient polynomial, which is why the distinction needs a bivector witness.

The Fischer decomposition transports along the same duality
(`CliffordAnalysis/Polynomial/RightFischerDirectSum.lean`): reversion intertwines the left position
operator with the **right** one $`f\mapsto\sum_ix_ife_i`$
(`CliffordAnalysis.polynomialReverse_polynomialPosition`), so it carries each piece $`x^sM_{d-s}`$
onto $`M^r_{d-s}x^s`$, and independence and spanning follow by transport along the induced order
isomorphism of submodule lattices: $`P_d=\bigoplus_sM^r_{d-s}x^s`$
(`CliffordAnalysis.rightCliffordFischer_internal_directSum`,
`CliffordAnalysis.rightCliffordFischer_isInternal`). Nothing is re-proved.

**Two-sided** monogenicity — both operators vanishing — is defined in
`CliffordAnalysis/Polynomial/TwoSided.lean` (`CliffordAnalysis.PolynomialTwoSidedMonogenic`,
`CliffordAnalysis.homogeneousTwoSidedMonogenicSubmodule`): reversion preserves it, exchanging the
two one-sided conditions (`CliffordAnalysis.polynomialTwoSidedMonogenic_polynomialReverse_iff`),
two-sided monogenics are harmonic, and on scalar-coefficient polynomials the two Dirac operators
agree, so a scalar-coefficient left monogenic is two-sided
(`CliffordAnalysis.PolynomialMonogenic.twoSided_ofMvPolynomial`). The inclusion is proper:
`CliffordAnalysis/Examples/TwoSided.lean` shows $`x_0+x_1e_1e_0`$ is left but not right monogenic,
so in two variables and degree one the two-sided space is strictly smaller than the left one
(`CliffordAnalysis.Examples.homogeneousTwoSidedMonogenic_lt_left`), and than the right one
(`CliffordAnalysis.Examples.homogeneousTwoSidedMonogenic_lt_right`). Two-sided monogenicity is
defined, locally, on smooth functions as well, with reversion invariance and harmonicity
(`Smooth/TwoSided.lean`), and the Cauchy kernel is two-sided monogenic off the origin.

The CK correspondence is upgraded to match (`CliffordAnalysis/CK/RightEquivalence.lean`): both
the global and the degreewise equivalence are isomorphisms of right Clifford modules. The left
action would not serve — `ckExtension` applies iterated spatial Dirac operators to the boundary
datum, so it is *not* left Clifford-linear.

### The Fueter expansion

`CliffordAnalysis/CK/FueterExpansion.lean` proves the expansion itself. A degree-$`d`$
CK-monogenic polynomial is **uniquely**

```math
F=\sum_{|\alpha|=d}F_{1,\alpha}\,a_\alpha,
\qquad F_{1,\alpha}=\mathrm{CK}(x^\alpha),
```

with the Clifford coefficients on the right
(`CliffordAnalysis.exists_unique_ckFueter_rightExpansion`), together with the boundary statement
it is transported from. Existence is the real monomial basis regrouped by exponent; uniqueness
is then a dimension count, both sides having real dimension $`\#\{\alpha\}\cdot 2^n`$.

`CliffordAnalysis/CK/FueterRightBasis.lean` packages this as a `Module.Basis` over
$`\mathrm{Cl}_{0,n}^{\mathrm{op}}`$: the monomials are a basis of the boundary space and the Fueter
monomials are a basis of the CK-monogenic space
(`CliffordAnalysis.homogeneousCKMonogenicRightBasis`), both indexed by exponent vectors alone
rather than by pairs (Clifford basis element, exponent). Both spaces are therefore free right
Clifford modules.

Here $`F_{1,\alpha}`$ is $`\mathrm{CK}(x^\alpha)`$ by definition; since
`CliffordAnalysis/CK/SymmetrizedGeneral.lean` proves it equal to the symmetrized ambient product
$`V_\alpha`$ for every $`\alpha`$, `CliffordAnalysis/CK/FueterClassical.lean` restates both results
in the classical terms: $`F=\sum_{|\alpha|=d}V_\alpha a_\alpha`$ uniquely
(`CliffordAnalysis.exists_unique_ckFueter_rightExpansion_classical`), and the $`V_\alpha`$ are the
vectors of the right-module basis (`CliffordAnalysis.homogeneousCKMonogenicRightBasis_apply_classical`).
Neither is an orthogonality statement: the Clifford-valued Fischer form of
`CliffordAnalysis/Polynomial/FischerInner.lean` lives on the polynomial side, and nothing
transports it to the CK side.

### The classical symmetrized Fueter polynomial

The construction of [Constructive Fueter bases](#constructive-fueter-bases) uses the *transported* product $`\star`$, which is pointwise
multiplication of the boundary data ([BDS82, 14.11]'s Cauchy-Kowalewski product). The classical Fueter polynomial of [BDS82] is a
different object: the **symmetrized ambient product** of the degree-one variables,

```math
V_\alpha=\frac{1}{|\alpha|!}\sum_{\sigma} z_{i_{\sigma(1)}}\cdots z_{i_{\sigma(|\alpha|)}},
```

where the ordinary product of CK polynomials is used. `CliffordAnalysis/CK/Symmetrized.lean`
defines it and identifies it with `CK(x^α)`. The subtlety is genuine: the ambient product does
*not* preserve monogenicity, and symmetrization is exactly what restores it — the obstruction is
isolated as `ckDirac_mul_ckFueterVariable`, $`D(Fz_i)=(DF)z_i+[e_i,F]`$, with $`[e_i,z_j]`$
antisymmetric in $`i,j`$.

Proved in `CliffordAnalysis/CK/Symmetrized.lean`: boundary evaluation is multiplicative and
$`V_\alpha`$ always restricts to $`x^\alpha`$, so by CK uniqueness $`V_\alpha=\mathrm{CK}(x^\alpha)`$
**as soon as $`V_\alpha`$ is monogenic**; monogenicity is computed there explicitly for a single
repeated coordinate in every degree and in degrees two and three; and, separately, for every
real direction $`t`$ and degree $`d`$, the directional identity
$`(\langle t,x\rangle-x_0e_t)^d=\mathrm{CK}(\langle t,x\rangle^d)`$.

**The general case** is `CliffordAnalysis/CK/SymmetrizedGeneral.lean`: $`DV_\alpha=0`$ and hence
$`V_\alpha=\mathrm{CK}(x^\alpha)`$ for **every** $`\alpha`$
(`CliffordAnalysis.ckDirac_ckFueterSymmetrized`,
`CliffordAnalysis.ckFueterPolynomial_eq_ckFueterMonomial`). The proof does not go through the
directional identity; rather, its multinomial expansion
$`(\langle t,x\rangle-x_0e_t)^d=\sum_{|k|=d}\tfrac{d!}{k!}\,t^kV_k`$ is *derived* from the
identification afterwards, in `CliffordAnalysis/CK/GeneratingFunction.lean`
(`CliffordAnalysis.ckDirectionalFueterVariable_pow_expansion`), by the commutative multinomial
theorem on the boundary, since both sides are CK extensions. Instead, writing $`S(l)`$ for the unnormalised symmetrized sum of
a word $`l`$: choosing the first letter enumerates the permutations of a word as a multiset
(`CliffordAnalysis.multiset_permutations'_cons`), so $`S(l)=\sum_{b\in l}z_b\,S(l\setminus b)`$;
by induction on the length this makes the symmetrized sums divided powers for the coordinate
derivatives, $`\partial_iS(l)=|l|\sum_{b\in l,\,b=i}S(l\setminus b)`$
(`CliffordAnalysis.ckPartialDerivative_ckFueterSymmetrizedSum`); and with the left Leibniz rule
$`D(z_aG)=z_aDG+\sum_i[e_i,z_a]\partial_iG`$ the Dirac image of $`S(l)`$ becomes $`(|l|-1)`$ times a
sum over ordered pairs of distinct positions which, under the exchange of the two positions, is
its own negative by the antisymmetry of $`[e_i,z_j]`$
(`CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum`). Normalising the divided-power identity
gives the classical derivative law $`\partial_iV_\alpha=\alpha_i\,V_{\alpha-\varepsilon_i}`$
(`CliffordAnalysis.ckPartialDerivative_ckFueterPolynomial`). `CliffordAnalysis/CK/FueterClassical.lean`
then restates the Fueter expansion and the right-module basis for the $`V_\alpha`$.

**Two further routes to $`DS(l)=0`$** occupy the ten modules under
`CliffordAnalysis/CK/Polarization/`, and they split them exactly. That is measured by which
modules each proof term uses, theorem bodies included, not by imports, which overlap for
incidental reasons.

*Polarization, four modules.* `CliffordAnalysis/CK/Polarization/NoncommutativePowerSum.lean`
expands a power of a finite sum in an arbitrary semiring over *words* — functions
$`\mathrm{Fin}\,d\to\alpha`$ evaluated in order — which is the correct indexing when the product
does not commute (`CliffordAnalysis.pow_fintype_sum_eq_orderedFunctionSum`). mathlib has no such
expansion, and it is the one theorem of these ten modules that is Clifford-free and new.
`CliffordAnalysis/CK/Polarization/InclusionExclusion.lean` collapses the expansion onto the
surjective words by the alternating superset cancellation
(`CliffordAnalysis.alternating_superset_sum_eq_ite_univ`, which is mathlib's
`Finset.sum_powerset_neg_one_pow_card` reindexed by complement and stated over any ring), and
`CliffordAnalysis/CK/Polarization/FueterPermutationReindex.lean` reindexes the symmetrized sum
from `List.permutations` to `Equiv.Perm (Fin d)`. Together they give the positional polarization
identity: $`S(l)`$ is an alternating real-linear combination of powers
$`\bigl(\sum_{p\in s}z_{l_p}\bigr)^{|l|}`$ over selected position sets $`s`$, and each such power
is a power of a *directional* Fueter variable and monogenic for that reason alone
(`CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum_of_polarization` in
`CliffordAnalysis/CK/Polarization/Monogenicity.lean`).

*Pair contexts, six modules.* The Dirac operator of an ordered Fueter word is the sum of its
pair obstructions $`W(u)\,[e_b,z_a]\,W(v)\,W(w)`$ over the ways of marking an earlier letter $`a`$
and a later letter $`b`$ (`CliffordAnalysis.ckDirac_ckFueterWordProduct`). Summed over
permutations, this identifies $`DS(l)`$ with a context sum
(`CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum_eq_ckFueterPairContextsSum`), which a
sign-reversing involution on contexts cancels for every word, repeated letters included
(`CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum_of_context` in
`CliffordAnalysis/CK/Polarization/DiracExpansion.lean`).

The value of both routes is the independence and the combinatorics, not the conclusion: the
identification $`V_\alpha=\mathrm{CK}(x^\alpha)`$ and its corollaries are the same propositions
over the same definitions as above and are not restated. The three proofs are independent
structurally — none of `CK/SymmetrizedGeneral.lean`, `CK/Polarization/Monogenicity.lean` and
`CK/Polarization/DiracExpansion.lean` is among another's transitive imports, so none can appeal
to another's result — and the proof terms, walked with theorem bodies included, confirm it.

### Plane-wave spanning

Sommen [Som88] decomposes monogenic functions into *plane waves*: the powers
$`(\langle x,t\rangle-x_0t)^k`$ are left and right monogenic [Som88, §1, p. 105], and each axial
monogenic of degree $`l`$ — a family spanning the inner spherical monogenics — is the superposition
$`\int_{S^{m-1}}(\langle x,t\rangle-x_0t)^lP_k(t)\,dS_t`$ [Som88, §2, Proposition 4, p. 110], the
Clifford coefficient to the right of the plane wave. These powers are this library's directional
Fueter powers $`z_t^d=(\langle t,x\rangle-x_0e_t)^d=\mathrm{CK}(\langle t,x\rangle^d)`$.
`CliffordAnalysis/CK/PlaneWave.lean` proves the finite, algebraic form of the decomposition:

```math
\{f\ \text{CK-monogenic, homogeneous of degree}\ d\}=\Bigl\{\sum_{t\in T}z_t^d\,a_t\Bigr\},\qquad a_t\in\mathrm{Cl}_{0,n},
```

over all finite sets of directions $`T\subset\mathbb R^n`$, and one finite $`T`$ already suffices
(`CliffordAnalysis.homogeneousCKMonogenicRightSubmodule_eq_span_ckDirectionalFueterVariable_pow`,
`CliffordAnalysis.exists_finset_homogeneousCKMonogenicRightSubmodule_eq_span`). The input proved
here beyond the pinned mathlib is that the powers $`\langle t,x\rangle^d`$ span the real homogeneous
polynomials of degree $`d`$ (`CliffordAnalysis.span_sum_smul_X_pow_eq_homogeneousSubmodule`,
with a finite version). It is proved by duality: a linear functional vanishing on every
$`\langle t,x\rangle^d`$ turns $`\sum_{|k|=d}\frac{d!}{k!}f(x^k)\,t^k`$ into a polynomial in $`t`$
vanishing on $`\mathbb R^n`$, hence zero. Paired with the Fischer weight $`k!`$ the same
computation gives $`\langle p,\langle t,x\rangle^d\rangle=d!\,p(t)`$ for $`p`$ homogeneous of degree
$`d`$, so a $`p`$ Fischer-orthogonal to every $`\langle t,x\rangle^d`$ is zero
(`CliffordAnalysis.fischerInner_sum_smul_X_pow`,
`CliffordAnalysis.eq_zero_of_forall_fischerInner_sum_smul_X_pow_eq_zero`). The Clifford-valued
boundary version and the real-coefficient CK version for scalar boundary data are stated too.

### The conjugate CK operator and harmonic scalar parts

With the conjugate operator $`\bar D=\partial_0-\underline D`$ (`CliffordAnalysis.ckConjugateDirac`)
and the Laplacian in all $`n+1`$ variables, $`D\bar D=\bar DD=\Delta_{n+1}`$ [BDS82, 8.4]
(`CliffordAnalysis.ckDirac_ckConjugateDirac`, `CliffordAnalysis.ckConjugateDirac_ckDirac`, `CK/ConjugateDirac.lean`), so every
CK-monogenic polynomial is harmonic in $`n+1`$ variables
(`CliffordAnalysis.ckLaplacian_eq_zero_of_ckDirac_eq_zero`). This does not identify `ckDirac` with
the Dirac operator of $`\mathrm{Cl}_{0,n+1}`$; the coefficients stay in $`\mathrm{Cl}_{0,n}`$.

Conversely, **every harmonic polynomial on $`\mathbb R^{n+1}`$, $`n\ge1`$, is the scalar part of a
CK-monogenic polynomial** (`CliffordAnalysis.exists_ckDirac_eq_zero_ckScalarPart_eq`, `CK/HarmonicScalarPart.lean`), through the
formula of [BDS82, 8.6]:

```math
f=u+\int_0^1t^{n-1}\,\bar Du(tx)\,x\,dt-\Bigl[\int_0^1t^{n-1}\,\bar Du(tx)\,x\,dt\Bigr]_0 ,
```

with $`x=x_0+\sum_ie_ix_i`$ and $`[\cdot]_0`$ the scalar part. On a homogeneous $`u`$ of degree $`k`$ the
integral is $`V/(k+n-1)`$ with $`V=\bar Du\cdot x`$ (`CliffordAnalysis.ckHarmonicLift`), and an
arbitrary harmonic polynomial is lifted one homogeneous component at a time. The hypothesis
$`n\ge1`$ is the source's $`m\ge1`$ and is necessary: for $`n=0`$ the CK operator is $`\partial_0`$, and
$`x_0`$ is harmonic but the scalar part of no monogenic polynomial
(`CliffordAnalysis.not_exists_ckDirac_eq_zero_ckScalarPart_eq_X`). It is the one statement of the
CK layer that fails at $`n=0`$, and fails non-vacuously; everything above in this section holds
there.

The same holds for the library's main operator $`D=\sum_ie_i\partial_i`$ on $`\mathbb R^n`$, which no
source states: **for $`n\ne1`$, every harmonic polynomial on $`\mathbb R^n`$ is the scalar part of a
monogenic one** (`CliffordAnalysis.exists_polynomialDirac_eq_zero_polynomialScalarPart_eq`, `Polynomial/HarmonicScalarPart.lean`). With
$`V=x\cdot Du`$ one has $`DV=-(2k+n-2)\,Du`$ and $`[V]_0=-ku`$, so $`u+(V-[V]_0)/(k+n-2)`$ is the lift
(`CliffordAnalysis.harmonicLift`). On $`\mathbb R^1`$, $`x_1`$ is harmonic and the scalar part of no
monogenic polynomial (`CliffordAnalysis.not_exists_polynomialDirac_eq_zero_polynomialScalarPart_eq_X`):
in both settings the statement fails exactly in total dimension one.

The [BDS82, 8.6] lift takes values in all grades. `CliffordAnalysis/CK/ConjugateHarmonic.lean`
supplies a **paravector-valued** one, the conjugate harmonics of the Riesz system: for
$`n\ge1`$ and $`U`$ harmonic on $`\mathbb R^{n+1}`$ there are $`u_i`$ with
$`\mathcal D\bigl(U-\sum_ie_iu_i\bigr)=0`$ (`CliffordAnalysis.exists_paravector_conjugate`), namely
$`U-\sum_ie_iu_i=\bar{\mathcal D}h`$ for a harmonic $`h`$ with $`\partial_0h=U`$. That $`x_0`$-primitive
exists because $`D`$ is onto the Clifford polynomials for $`n>0`$
(`CliffordAnalysis.polynomialDirac_surjective`: on $`f=\sum_sx^sM_s`$ take
$`-\sum_s\kappa_{s+1}^{-1}x^{s+1}M_s`$), so a monogenic polynomial has a monogenic $`x_0`$-primitive
$`\mathrm{CK}(\varphi)`$, and the scalar part of the primitive of a monogenic lift of $`U`$ is $`h`$.
For $`n=0`$ it fails with the same witness $`x_0`$ (`CliffordAnalysis.not_exists_paravector_conjugate_X`).

### Conjugate harmonics and the Riesz system

A second construction of the conjugate harmonics, independent of the paravector one above and
for Clifford-valued data. **Every $`\mathrm{Cl}_{0,n}`$-valued harmonic polynomial on $`\mathbb R^{n+1}`$, $`n\ge1`$, has a harmonic
conjugate** (`CliffordAnalysis.exists_ckConjugateHarmonic`, `CK/ConjugatePotential.lean`), by the construction of [BDS02,
Theorem 1] with $`x_0^*=0`$:

```math
H(x_0,x)=\int_0^{x_0}U(t,x)\,dt-h(x),\qquad \Delta_xh=\partial_0U(0,x),\qquad V=-\underline DH .
```

$`H`$ is harmonic, $`\partial_0H=U`$, and $`V`$ is harmonic and solves the system [BDS02, (7)]
$`\partial_0V+\underline DU=0`$, $`\underline DV+\partial_0U=0`$, so that $`U+V=\bar DH`$ is monogenic
(`CliffordAnalysis.ckConjugateHarmonic`, `CliffordAnalysis.ckDirac_add_ckConjugateHarmonic`). The
potential is a linear map on scalar polynomials applied coefficientwise, and the harmonicity of
$`H`$ is the identity $`\Delta_{n+1}H=\int_0^{x_0}\Delta_{n+1}U`$, valid for every $`U`$
(`CliffordAnalysis.laplacian_conjugatePotential`). The function $`h`$ comes from the Laplacian
being onto on real polynomials in $`n\ge1`$ variables (`CliffordAnalysis.scalarLaplacian_surjective`, `Scalar/LaplacianSurjective.lean`,
by the scalar Fischer decomposition); for $`n=0`$ it is not, and $`x_0`$ has no conjugate
(`CliffordAnalysis.not_exists_ckConjugateHarmonic_timeCoordinate`). The sources write the conjugate
pair as $`U+e_0V`$ in $`\mathbb R_{0,m+1}`$; the library has no $`e_0`$, so it states the system
[BDS02, (7)] itself, of which the monogenicity of $`U+V`$ is a consequence. For a real
$`U`$ the conjugate is vector-valued [BDS02, Corollary 1]
(`CliffordAnalysis.exists_harmonic_pderiv_none_eq_conjugatePotential`).

For paravector-valued polynomials nothing is lost: **$`f_0+\sum_je_jf_j`$ is monogenic exactly when
$`(f_0,-f_1,\dots,-f_n)`$ solves the Riesz system** $`\mathrm{div}\,F=0`$,
$`\partial_vF_w=\partial_wF_v`$ [Del07, (1.4)] (`CliffordAnalysis.ckDirac_ckParavectorField_eq_zero_iff`, `CK/RieszSystem.lean`),
read off the coordinates of $`D(f_0+\sum_je_jf_j)`$ at $`1`$, $`e_k`$ and $`e_ae_b`$. And $`\bar D`$ is a
**linear isomorphism from the solid harmonics of degree $`k+1`$ in $`n+1`$ variables onto the
paravector-valued homogeneous monogenics of degree $`k`$** [Del07, p. 1050 and Lemma 2.1]
(`CliffordAnalysis.solidHarmonicEquivParavectorMonogenic`): onto through the potential
$`H=(k+1)^{-1}\sum_vx_vF_v`$ of [Del07, (2.2)], whose gradient is $`F`$ by the curl condition and
Euler's identity, and one to one because a homogeneous polynomial of positive degree with zero
gradient vanishes.

### The one-variable Gegenbauer polynomials

`CliffordAnalysis/Gegenbauer/` is the one-variable theory, built on mathlib alone. The Gegenbauer
polynomials are defined by the three-term recurrence $`kC_k^\mu=2(k+\mu-1)\,t\,C_{k-1}^\mu-(k+2\mu-2)\,C_{k-2}^\mu`$, $`C_0^\mu=1`$,
$`C_1^\mu=2\mu t`$, for every real $`\mu`$ (`CliffordAnalysis.gegenbauerPolynomial`,
`CliffordAnalysis/Gegenbauer/Basic.lean`), with their coefficients and the explicit sum
[DLMF, (18.5.10)], degree $`k`$ and leading coefficient $`2^k(\mu)_k/k!`$ when $`(\mu)_k\ne0`$, the parity
$`C_k^\mu(-t)=(-1)^kC_k^\mu(t)`$, the derivative $`\frac{d}{dt}C_{k+1}^\mu=2\mu\,C_k^{\mu+1}`$ and the
differential equation $`(1-t^2)y''-(2\mu+1)ty'+k(k+2\mu)y=0`$
(`CliffordAnalysis.gegenbauerPolynomial_differentialEquation`), all proved on coefficients.

**Orthogonality and norms on $`[-1,1]`$.** For $`\mu>-\frac12`$ the weight $`(1-t^2)^{\mu-1/2}`$ is
integrable on $`(-1,1)`$, and for $`k\ne l`$
$`\int_{-1}^1(1-t^2)^{\mu-1/2}C_k^\mu(t)\,C_l^\mu(t)\,dt=0`$
(`CliffordAnalysis.integral_gegenbauerPolynomial_mul_gegenbauerPolynomial`,
`CliffordAnalysis/Gegenbauer/Orthogonality.lean`) [DLMF, (18.2.1), Table 18.3.1]; for
$`\mu>-\frac12`$, $`\mu\ne0`$ the norms are
$`\int_{-1}^1(1-t^2)^{\mu-1/2}\bigl(C_k^\mu(t)\bigr)^2dt=\frac{2^{1-2\mu}\pi\,\Gamma(k+2\mu)}{(k+\mu)\,\Gamma(\mu)^2\,k!}`$
(`CliffordAnalysis.integral_gegenbauerPolynomial_sq`) [DLMF, (18.2.5), Table 18.3.1]. The proof is
Sturm–Liouville: $`(1-t^2)^{\mu+1/2}p(t)`$ vanishes at $`\pm1`$ and has derivative
$`(1-t^2)^{\mu-1/2}\bigl((1-t^2)p'-(2\mu+1)tp\bigr)`$, so one application of the fundamental
theorem of calculus, with no boundary limit, kills the weighted integral of the latter
(`CliffordAnalysis.gegenbauerIntegral_sturmLiouville`); the Wronskian of $`C_k^\mu`$, $`C_l^\mu`$ and
the differential equation give orthogonality, since $`l(l+2\mu)-k(k+2\mu)=(l-k)(l+k+2\mu)\ne0`$.
The recurrence and orthogonality give $`(k+1)(k+1+\mu)h_{k+1}=(k+\mu)(k+2\mu)h_k`$ for every
$`\mu>-\frac12`$ (`CliffordAnalysis.integral_gegenbauerPolynomial_sq_succ`), and mathlib's Beta
integral with $`t=2s-1`$ gives $`h_0=\sqrt\pi\,\Gamma(\mu+\frac12)/\Gamma(\mu+1)`$
(`CliffordAnalysis.integral_gegenbauerWeight`), matched to the table by Legendre's duplication
formula. At $`\mu=0`$ the $`C_k^0`$, $`k\ge1`$, vanish in this normalization, so the table excludes
it.

**Completeness and Legendre.** For $`\mu>-\frac12`$, $`\mu\ne0`$, the $`C_k^\mu`$ span a dense
subspace of $`L^2\bigl([-1,1],(1-t^2)^{\mu-1/2}dt\bigr)`$
(`CliffordAnalysis.span_gegenbauerLp_closure_eq_top`,
`CliffordAnalysis/Gegenbauer/Completeness.lean`) [DLMF, §18.2(viii)], and the
$`C_k^\mu/\sqrt{h_k}`$ form a Hilbert basis (`CliffordAnalysis.gegenbauerHilbertBasis`): they span
the polynomials, since $`C_k^\mu`$ has degree exactly $`k`$ when $`(\mu)_k\ne0`$
(`CliffordAnalysis.span_gegenbauerPolynomial_eq_top`), polynomials are dense in
$`C([-1,1])`$ (Weierstrass, mathlib's `polynomialFunctions_closure_eq_top`), and continuous
functions are dense in $`L^2`$ of the finite weighted measure (mathlib's
`ContinuousMap.toLp_denseRange`); $`h_k>0`$ follows from $`h_0>0`$ and the norm recurrence. A
polynomial of degree at most $`k`$ solving the Gegenbauer equation with the leading coefficient
of $`C_k^\mu`$ is $`C_k^\mu`$ (`CliffordAnalysis.eq_gegenbauerPolynomial_of_differentialEquation`),
and with it $`C_k^{1/2}(t)=\tilde P_k\bigl(\frac{1-t}2\bigr)`$ for mathlib's
`Polynomial.shiftedLegendre` $`\tilde P_k`$ (`CliffordAnalysis.gegenbauerPolynomial_half_eq_shiftedLegendre`)
— the Legendre polynomials $`P_k=C_k^{1/2}`$ [DLMF, (18.7.9)]. Mathlib's $`\tilde P_k`$ is
$`(-1)^k`$ times DLMF's $`P_k^*(x)=P_k(2x-1)`$ [DLMF, (18.7.10)], so
$`C_k^{1/2}(t)=(-1)^k\tilde P_k\bigl(\frac{1+t}2\bigr)`$ (`CliffordAnalysis.gegenbauerPolynomial_half_eval_one_add`).

**Rodrigues' formula.** For every real $`b`$, on $`(-1,1)`$,
$`\frac{d^j}{dt^j}(1-t^2)^b=(1-t^2)^{b-j}R_j^b(t)`$ with the polynomials
$`R_0^b=1`$, $`R_{j+1}^b=(1-t^2)(R_j^b)'-2(b-j)\,t\,R_j^b`$
(`CliffordAnalysis.iteratedDeriv_one_sub_sq_rpow`, `CliffordAnalysis.rodriguesPolynomial`,
`CliffordAnalysis/Gegenbauer/Rodrigues.lean`), and
$`(2\mu)_kR_k^{k+\mu-1/2}=(-2)^k(\mu+\frac12)_k\,k!\,C_k^\mu`$ for every real $`\mu`$
(`CliffordAnalysis.rodriguesPolynomial_gegenbauer`). Hence, on $`(-1,1)`$ and for every real $`\mu`$,

```math
(-2)^k\bigl(\mu+\tfrac12\bigr)_k\,k!\,(1-t^2)^{\mu-1/2}\,C_k^\mu(t)=(2\mu)_k\,\frac{d^k}{dt^k}(1-t^2)^{k+\mu-1/2}
```

(`CliffordAnalysis.gegenbauerPolynomial_rodrigues_mul`), and wherever $`(\mu+\frac12)_k\ne0`$ — in
particular for $`\mu>-\frac12`$ —
$`C_k^\mu(t)=\frac{(-1)^k(2\mu)_k}{2^kk!\,(\mu+\frac12)_k}(1-t^2)^{1/2-\mu}\frac{d^k}{dt^k}(1-t^2)^{k+\mu-1/2}`$,
the constant $`1/\kappa_k`$ of [DLMF, (18.5.5), Table 18.5.1]
(`CliffordAnalysis.gegenbauerPolynomial_eq_rodrigues`,
`CliffordAnalysis.gegenbauerPolynomial_eq_rodrigues_of_lt`). The step
$`R_n\mapsto R_{n+1}`$ is the operator $`(1-t^2)y'-(2\nu+1)ty`$, which on
$`2\nu C_n^{\nu+1}=\frac{d}{dt}C_{n+1}^\nu`$ is the Gegenbauer operator of $`C_{n+1}^\nu`$
[DLMF, (18.9.20)]; the induction divides by $`2\nu+n+1`$, so it gives the identity for $`\mu>0`$,
and since both sides have coefficients polynomial in $`\mu`$ it holds for every $`\mu`$. For
$`\mu=m+\frac12`$ it is an identity in $`\mathbb R[t]`$,
$`(2m+1)_k\frac{d^k}{dt^k}(1-t^2)^{m+k}=(-2)^k(m+1)_k\,k!\,(1-t^2)^mC_k^{m+1/2}`$
(`CliffordAnalysis.gegenbauerPolynomial_rodrigues_nat`), and for $`m=0`$ it is Legendre's
$`P_k=C_k^{1/2}=\frac1{2^kk!}\frac{d^k}{dt^k}(t^2-1)^k`$
(`CliffordAnalysis.gegenbauerPolynomial_half_eq_rodrigues`), also written through mathlib's
$`\tilde P_k`$ (`CliffordAnalysis.shiftedLegendre_comp_eq_rodrigues`). At $`\mu=0`$ the identity
reads $`0=0`$ for $`k\ge1`$; the Chebyshev polynomials take over,
$`R_k^{k-1/2}=(-2)^k(\frac12)_kT_k`$, through $`C_n^1=U_n`$
(`CliffordAnalysis.rodriguesPolynomial_chebyshev_T`,
`CliffordAnalysis.gegenbauerPolynomial_one_eq_chebyshev_U`). The iterated derivative is
$`\frac{d^j}{dt^j}C_{k+j}^\mu=2^j(\mu)_jC_k^{\mu+j}`$ for every real $`\mu`$
(`CliffordAnalysis.iterate_derivative_gegenbauerPolynomial`).

With $`L_{k,n}=C_k^{(n-2)/2}/C_k^{(n-2)/2}(1)`$ for $`n=m+1\ge3`$ and $`L_{k,2}=T_k`$, the
normalization of [BDS82, 11.1.2, p. 66] (see the zonal harmonics below), both formulas printed
there hold: Rodrigues' formula
$`L_{k,m+1}(t)=\bigl(-\frac12\bigr)^k\frac{\Gamma(m/2)}{\Gamma(k+m/2)}(1-t^2)^{(2-m)/2}\frac{d^k}{dt^k}(1-t^2)^{k+(m-2)/2}`$
on $`(-1,1)`$ (`CliffordAnalysis.gegenbauerPolynomial_div_eval_one_eq_rodrigues` for $`m\ge2`$,
`CliffordAnalysis.chebyshev_T_eq_rodrigues` for $`m=1`$), and the derivative formula
$`L_{k-j,2j+m+1}(t)=\frac{N(m+1,k)}{N(2j+m+1,k-j)}\frac{\Gamma(\frac{m+1}2)}{\Gamma(j+\frac{m+1}2)}2^{-j}L_{k,m+1}^{(j)}(t)`$
for $`j\le k`$ (`CliffordAnalysis.gegenbauerPolynomial_div_eval_one_eq_iterate_derivative` for
$`m\ge2`$; `CliffordAnalysis.gegenbauerPolynomial_div_eval_one_eq_iterate_derivative_chebyshev_T`
for $`m=1`$, $`j\ge1`$), with $`N`$ the closed form printed on the same page
(`CliffordAnalysis.harmonicDimensionFormula`), for which
$`(n-2)N(n,k)=(2k+n-2)\,C_k^{(n-2)/2}(1)`$
(`CliffordAnalysis.sub_two_mul_harmonicDimensionFormula`). **The source's Rodrigues formula has
two typos**: the factor $`\Gamma(m/2)`$ is printed $`\Gamma(n/2)`$, with $`n`$ undefined, and the
exponent $`k+\frac{m-2}2`$ is typeset as $`\frac{k+(m-2)}2`$, which fails already at $`m=2`$, $`k=1`$
(`CliffordAnalysis.gegenbauerPolynomial_div_eval_one_ne_printedRodrigues`; see
[Errors found in the sources](#errors-found-in-the-sources)).

### CK extensions of the Fischer pieces

For $`M`$ homogeneous monogenic of degree $`k`$ on $`\mathbb R^n`$, write $`D(X^tM)=-\kappa_tX^{t-1}M`$,
so $`\kappa_t=t`$ for even $`t`$ and $`t+2k+n-1`$ for odd $`t`$. The Dirac iterates of $`X^sM`$ vanish from
order $`s+1`$ on, and the CK extension is the finite series

```math
\mathrm{CK}(X^sM)=\sum_{j=0}^{s}\frac{\kappa_s\kappa_{s-1}\cdots\kappa_{s-j+1}}{j!}\,x_0^j\,X^{s-j}M
\qquad(\texttt{CliffordAnalysis.ckExtension\_polynomialPositionPower}),
```

[DSS92, III.2.2, Theorem 2.2.1] in series form. The source states it in closed form through the
Gegenbauer polynomials $`C_s^\mu`$, defined here by their explicit sum (`CliffordAnalysis.gegenbauer`;
mathlib has none), and that form is proved too: with $`\mu=(n-1)/2+k`$,
$`G_s^\mu(x_0,R)=r^sC_s^\mu(x_0/r)`$ for $`R=r^2=x_0^2+|x|^2`$ (`CliffordAnalysis.eval_ckGegenbauer`)
and the source's constants $`A_k^s`$ (Remark 2.2.2 (1)),

```math
\mathrm{CK}(X^sM)=A_k^s\Bigl(G_s^\mu+\frac{2\mu}{s+2\mu}\,G_{s-1}^{\mu+1}\,X\Bigr)M
```

(`CliffordAnalysis.ckExtension_polynomialPositionPower_eq_ckGegenbauerExtension`,
`CliffordAnalysis/CK/Gegenbauer.lean`), for $`n+2k\ge2`$: at $`n=1`$, $`k=0`$ the Gegenbauer normalization degenerates, and the series form covers
that case. The proof follows neither the source's polar coordinates nor any hypergeometric
identity: a two-term coefficient identity gives $`\partial_0G_{s+1}^\mu=(s+2\mu)G_s^\mu`$, so the
closed form and the CK extension satisfy the same recursion in $`s`$ and have the same boundary
value, and a CK polynomial is determined by its $`x_0`$-derivative and its boundary value.

The explicit sum is the recurrence-defined polynomial of
[The one-variable Gegenbauer polynomials](#the-one-variable-gegenbauer-polynomials)
(`CliffordAnalysis.gegenbauer_eq_gegenbauerPolynomial`,
`CliffordAnalysis/CK/GegenbauerClassical.lean`), so the closed form is literally the source's.
**The source's equation for $`A`$ has a sign error.** In the proof of Theorem 2.2.1 [DSS92, III.2.2,
p. 313] the equation for $`A(\cos\theta)`$ is printed as
$`(1-t^2)A''-(2k+m)tA'-s(2k+s+m-1)A=0`$, and the solution given is $`A=\lambda C_s^\mu`$ with
$`\mu=\frac{m-1}2+k`$. With the minus sign $`C_1^\mu`$ is not a solution unless $`\mu=0`$ or $`\mu=-\frac12`$
(`CliffordAnalysis.gegenbauerPolynomial_one_not_printedEquation`); with $`+s(s+2\mu)A`$ it is the
Gegenbauer equation, which every $`C_s^\mu`$ satisfies. The theorem's conclusion is unaffected; it
is the closed form proved above, by a route that does not use the equation (see
[Errors found in the sources](#errors-found-in-the-sources)).

Carrying the Fischer decomposition across CK gives the decomposition of the homogeneous
CK-monogenics [DSS92, III.2.2, Theorem 2.2.3 (i)]: for $`0<n`$, the degree-$`d`$ CK-monogenic
polynomials are the internal direct sum of the pieces $`\mathrm{CK}(X^sM_{d-s})`$
(`CliffordAnalysis.ckPositionMonogenicPiece_iSupIndep`,
`CliffordAnalysis.iSup_ckPositionMonogenicPiece`, `CliffordAnalysis/CK/PositionPowerExtension.lean`). CK polynomials are realized as functions on
$`\mathbb R\times\mathbb R^n`$ (`CliffordAnalysis.ckRealize`), faithfully and compatibly with the
CK operators (`CliffordAnalysis.ckRealize_injective`, `CliffordAnalysis.smoothCKDirac_ckRealize`).

### The Fueter–Sce theorem

For odd $`n=2m+1`$, **$`\Delta_{n+1}^{m}(x_0+x)^k`$ is CK-monogenic**
(`CliffordAnalysis.ckDirac_ckLaplacian_iterate_ckPosition_pow`, `CliffordAnalysis/CK/FueterSce.lean`):
Sce's form of Fueter's theorem [DDG23, (1.2), p. 2; Theorems 3.2–3.3, p. 8] for the holomorphic
powers $`z^k`$, on polynomials. It is therefore the CK extension of its own boundary value
(`CliffordAnalysis.ckLaplacian_iterate_ckPosition_pow_eq_ckExtension`). The proof is Sce's radial
recursion made algebraic. On the axial monomials $`x_0^ax^b`$ the operators act by index shifts,
$`\partial_0(x_0^ax^b)=a\,x_0^{a-1}x^b`$ and $`D(x_0^ax^{b+1})=-\kappa_{b+1}x_0^ax^b`$, so everything is a
statement about coefficient arrays. Since $`\kappa_{b+1}=b+1+2m`$ for even $`b`$ and $`b+1`$ for odd
$`b`$, the holomorphic part cancels and $`(\partial_0+D)(x_0+x)^k=-2m\,\beta/x`$, with $`\beta`$ the odd
part of $`(x_0+x)^k`$. On even arrays, $`\Delta_{n+1}`$ is the radial operator $`L_m`$, and
$`\ell=(1/x)\,\partial_x`$ intertwines $`\ell L_\nu=L_{\nu+1}\ell`$. With
$`L_\nu(\beta/x)=(2-2\nu)\,\ell(\beta/x)`$ this gives
$`L_m^m(\beta/x)=\prod_{t<m}(2-2m+2t)\,\ell^m(\beta/x)=0`$, and $`D`$ commutes with
$`\Delta_{n+1}`$. `CliffordAnalysis/Examples/FueterSce.lean` shows the statement is not vacuous:
for $`n=3`$, $`\partial_0\Delta(x_0+x)^3=-12`$.

The polynomial is also identified. For $`m\ge1`$ and $`k=s+2m`$,

```math
\Delta_{n+1}^m(x_0+x)^{s+2m}=c(m,s)\,\mathrm{CK}(x^s),\qquad
c(m,s)=(-2)^m\,m!\prod_{i<m}\bigl(2\lfloor s/2\rfloor+2+2i\bigr)
```

(`CliffordAnalysis.ckLaplacian_iterate_ckPosition_pow_eq_smul_ckExtension`), and so, through
`CliffordAnalysis/CK/Gegenbauer.lean`, in the Gegenbauer form of [DSS92, III.2.2] with $`\mu=m`$
(`CliffordAnalysis.ckLaplacian_iterate_ckPosition_pow_eq_smul_ckGegenbauerExtension`). The proof
writes $`\Delta^m=\bar{\mathcal D}\,\Delta^{m-1}\mathcal D`$, reads off the boundary value
$`c\,x^s`$ from the recursion's array, and uses CK uniqueness; for $`n=3`$ it gives
$`\Delta(x_0+x)^3=-4\,\mathrm{CK}(x)`$. [DDG23, Theorem 4.2] expresses the same polynomial
through the *generalized* CK extension from the real line, a different extension from this
library's. The analytic theorem, for smooth axial data, is in
[Axial functions and the smooth Fueter–Sce theorem](#axial-functions-and-the-smooth-fuetersce-theorem).

**Sommen's generalization.** For odd $`n=2m+1`$ and $`P_k`$ a homogeneous monogenic polynomial of
degree $`k`$ in the $`n`$ spatial variables (an inner spherical monogenic),
**$`\Delta_{n+1}^{k+m}\bigl[(x_0+x)^jP_k\bigr]`$ is CK-monogenic**
(`CliffordAnalysis.ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift`,
`CliffordAnalysis/CK/Sommen.lean`) — [Som00, Theorem 1, p. 900], on polynomials, for the powers
$`z^j`$; at $`k=0`$, $`P_0=1`$ it is the theorem above. The proof is the one of [Som00, §3, p. 901]:
on $`x_0^ax^bP_k`$ the constants are those of $`D(x^{b+1}P_k)=-\kappa_{b+1}x^bP_k`$ for degree
$`k`$, which are the degree-$`0`$ constants of dimension $`n+2k`$
(`CliffordAnalysis.positionPowerDiracConstant_eq_add_two_mul`), so the arrays above run unchanged
in dimension $`n+2k=2(m+k)+1`$ and the recursion stops after $`k+m`$ steps. For $`m+k\ge1`$ the
polynomial is $`c(m+k,s)\,\mathrm{CK}(x^sP_k)`$ with the same constant, $`j=s+2(m+k)`$
(`CliffordAnalysis.ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_smul_ckExtension`), in
Gegenbauer form with $`\mu=\frac{n-1}2+k`$, and so nonzero whenever $`P_k`$ is
(`CliffordAnalysis.ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_ne_zero`); the source states
monogenicity only. `CliffordAnalysis/Examples/Sommen.lean` gives $`\Delta^2[(x_0+x)^4P_1]=64\,\mathrm{CK}(P_1)`$
for $`n=3`$ and a nonzero $`P_1`$ from the dimension count. Odd $`n`$ is a hypothesis.

### Smooth Euclidean realization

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

The theorem `CliffordAnalysis.smoothPartial_cliffordPolynomialRealize` shows that realization commutes with every coordinate derivative. The smooth Euclidean Dirac operator uses the same left action convention as the polynomial theory, and the main bridge theorem

```text
CliffordAnalysis.smoothDirac_cliffordPolynomialRealize
```

proves

```math
D_{\mathrm{smooth}}(P^\sharp)
=
(D_{\mathrm{poly}}P)^\sharp.
```

Every realized Clifford polynomial is smooth, and `CliffordAnalysis.polynomialMonogenic_realize_smoothMonogenic` immediately gives

```math
D_{\mathrm{poly}}P=0
\Longrightarrow
P^\sharp\text{ is smooth and }D_{\mathrm{smooth}}P^\sharp=0.
```

Realization is moreover injective (`CliffordAnalysis.cliffordPolynomialRealize_injective`), obtained by expanding a Clifford polynomial in its canonical coordinate polynomials and applying `MvPolynomial.funext`. The transfer is therefore an equivalence, `CliffordAnalysis.polynomialMonogenic_iff_realize_smoothMonogenic`:

```math
D_{\mathrm{poly}}P=0
\iff
P^\sharp\text{ is smooth and }D_{\mathrm{smooth}}P^\sharp=0,
```

so polynomial monogenics embed into smooth monogenic functions and analytic identities transfer back to the polynomial theory.

### Smooth Dirac square and mathlib's Laplacian

The coordinate derivative `smoothPartial` is elementary by design: it differentiates along an affine coordinate line, one Clifford basis coordinate at a time. `CliffordAnalysis/Smooth/FDeriv.lean` identifies it with the standard Fréchet derivative of the coordinate representation,

```math
(\partial_i f)^\flat(x)=\mathrm{fderiv}_{\mathbb R}\,f^\flat(x)\,e_i,
```

where $`f^\flat`$ is the finite real coordinate map of `f`. Everything the analytic layer needs follows: coordinate derivatives preserve smoothness (`CliffordSmooth.smoothPartial`), commute with real-linear operations on the Clifford coefficient — in particular with left Clifford multiplication (`smoothPartial_clifford_smul`) — and commute with each other by the symmetry of the second Fréchet derivative (`smoothPartial_comm`).

The Laplacian is then *not* redefined. `CliffordAnalysis.smoothLaplacian` is mathlib's `InnerProductSpace.laplacian` of the coordinate representation, read on `EuclideanSpace ℝ (Fin n)` through the canonical continuous linear equivalence `euclideanSpaceEquiv`. The classical coordinate formula

```math
\Delta=\sum_i\partial_i\partial_i
```

is recovered as a theorem, `CliffordAnalysis.smoothLaplacian_eq_sum`, from mathlib's coordinate-free definition.

The main theorem of the smooth layer is `CliffordAnalysis.smoothDirac_sq`:

```math
D_{\mathrm{smooth}}(D_{\mathrm{smooth}}f)=-\Delta f
\qquad\text{for every smooth }f,
```

with $`\Delta`$ mathlib's Laplacian. Its proof is the abstract `CliffordAnalysis.dirac_sq` *instantiated*, not repeated. The smooth functions form a Clifford submodule `smoothCliffordSubmodule` of all Clifford-valued functions, and on it the coordinate derivatives restrict to Clifford-linear endomorphisms `smoothPartialLinear` whose commutation is unconditional — the smoothness side condition is discharged by membership. The Clifford double sum is therefore proved exactly once in the library, in `CliffordFrame.contract_symmetric`; the abstract, Euclidean, polynomial and smooth layers reach it through `dirac_sq`.

The identity is also proved at its classical regularity, $`C^2`$: `CliffordAnalysis.smoothDirac_sq_of_cliffordContDiff` states $`D_{\mathrm{smooth}}(D_{\mathrm{smooth}}f)=-\Delta f`$ for every `f` with `CliffordContDiff 2 f`, the coordinate representation being $`C^2`$. The derivative layer is proved at the regularity each fact needs — linearity of $`\partial_i`$ for $`C^1`$ functions, Clairaut's theorem `smoothPartial_comm_of_cliffordContDiff` for $`C^2`$ ones — and every $`C^\infty`$ statement is its special case. The $`C^2`$ square cannot instantiate `dirac_sq`, since $`\partial_i`$ maps $`C^2`$ to $`C^1`$ and is no endomorphism; it expands the double sum and applies `CliffordFrame.contract_symmetric` directly.

Three consequences close the loop with the rest of the library:

- `CliffordAnalysis.SmoothMonogenic.harmonicAt`: a smooth monogenic function is harmonic in mathlib's sense, `InnerProductSpace.HarmonicAt`, at every point; `CliffordAnalysis.polynomialMonogenic_harmonicAt` states this for realized polynomial monogenics.
- `CliffordAnalysis.smoothLaplacian_cliffordPolynomialRealize`: realization intertwines the polynomial Laplacian of this library with mathlib's Laplacian, so the two are the same operator rather than parallel constructions.
- `CliffordAnalysis.laplacian_scalarRealizeL2` and `CliffordAnalysis.scalarHarmonic_iff_laplacian_scalarRealizeL2_eq_zero` (`Smooth/ScalarHarmonic.lean`): the same for the scalar Laplacian of real polynomials, so scalar harmonic polynomials realize as harmonic functions.

### Local theory on an open set

The smooth layer above is global: `CliffordSmooth` means $`C^\infty`$ on all of $`\mathbb R^n`$.
`CliffordAnalysis/Smooth/Local.lean` localizes it, with `CliffordSmoothAt`, `CliffordSmoothOn`
and `SmoothMonogenicOnNhd` on a set `Ω`, and `@[simp]` lemmas identifying the global notions with
the case `Ω = univ` — so there is one notion of smoothness, localized, rather than two. Openness
of `Ω` is carried as an explicit hypothesis on the theorems rather than built into the
definitions.

This gives the classical statement,
`CliffordAnalysis.SmoothMonogenicOnNhd.harmonicOnNhd`: a function monogenic on `Ω` is harmonic on
`Ω`, against mathlib's `InnerProductSpace.HarmonicOnNhd`.

The proof does not re-derive the analysis. The three smooth operators are shown to be
*germ-local*, a bump-function extension lemma produces a globally smooth function agreeing with
`f` near any point of `Ω`, and the global identities then transfer pointwise. In particular the
Clifford double sum is still *proved* exactly once in the whole library, in
`CliffordFrame.contract_symmetric`; `dirac_sq` is then instantiated four times — Euclidean,
polynomial, CK spatial and smooth — and the local layer adds no fifth instantiation.

Both local theorems also hold at $`C^2`$: `CliffordAnalysis.CliffordContDiffOn.smoothDirac_smoothDirac_eqOn`
gives $`D^2 f = -\Delta f`$ on an open $`\Omega`$ for `f` that is $`C^2`$ on $`\Omega`$, and
`CliffordAnalysis.CliffordContDiffOn.harmonicOnNhd` gives: if `f` is $`C^2`$ on an open $`\Omega`$
and $`Df = 0`$ there, then `f` is harmonic on $`\Omega`$. The extension lemma works at every
regularity. The monogenicity predicates themselves stay $`C^\infty`$; that a monogenic $`C^1`$
function is $`C^\infty`$ needs the Cauchy integral formula.

### The Cauchy kernel, the inversion and reflections in spheres

The Cauchy kernel $`E(x)=x/|x|^n`$ (`CliffordAnalysis.cauchyKernel`) — the source's $`\bar x/(A_n|x|^n)`$ times $`-A_n`$, since $`\bar x=-x`$ —
is left and right monogenic, hence harmonic, on $`\mathbb R^n\setminus\{0\}`$ [DSS92, II.0.2.2]
(`Smooth/CauchyKernel.lean`: `CliffordAnalysis.smoothMonogenicOnNhd_cauchyKernel`,
`CliffordAnalysis.smoothTwoSidedMonogenicOnNhd_cauchyKernel`, `CliffordAnalysis.harmonicOnNhd_cauchyKernel`),
and for $`n\ge2`$ it vanishes at infinity (`CliffordAnalysis.tendsto_cauchyKernel_cocompact`). The
distributional identity $`DE=ED=\delta`$, for the kernel normalized by $`-\sigma(S^{n-1})^{-1}`$, is
proved in the distribution layer, without integration by parts on
$`\mathbb R^n\setminus B(0,\varepsilon)`$ (see *Clifford-valued distributions* below).

The inversion $`I^*f(x)=E(x)\,f(x/|x|^2)`$ [DSS92, II.1.9.2] preserves monogenicity: from the chain
rule for an arbitrary differentiable change of variables,

```math
D(I^*f)(x)=-|x|^{-n-2}\,x\,(Df)\bigl(x/|x|^2\bigr)
\qquad(\texttt{CliffordAnalysis.smoothDirac\_smoothInversion\_apply}),
```

so $`I^*f`$ is monogenic at $`x\ne0`$ whenever $`f`$ is monogenic at $`x/|x|^2`$, and near the inverted
set (`CliffordAnalysis.SmoothMonogenicOnNhd.smoothInversion`); moreover $`I^{*2}=-1`$
(`CliffordAnalysis.smoothInversion_smoothInversion`, `Smooth/Inversion.lean`), and for $`n\ge2`$, $`I^*f\to0`$ at infinity when
$`f`$ is continuous at $`0`$ (`CliffordAnalysis.tendsto_smoothInversion_cocompact`). The source reaches this through the Kelvin transform of $`\Delta`$; the
proof here computes $`D(E\,g)`$ directly.

The reflections of a function in an arbitrary hyperplane and in an arbitrary sphere,
$`w\,f\bigl(y+w(x-y)w\bigr)`$ and $`R^{n-1}E(x-u)\,f\bigl(u+R^2(x-u)/|x-u|^2\bigr)`$, preserve
monogenicity [DSS92, II.1.9]
(`CliffordAnalysis.SmoothMonogenicOnNhd.smoothHyperplaneReflection`,
`CliffordAnalysis.SmoothMonogenicOnNhd.smoothSphereReflection`), each the origin case conjugated by an
affine change of variables; and the hyperplane reflection is the limit, as $`R\to\infty`$, of the
reflections in the spheres of radius $`R`$ centred at $`-Rw`$, all through the origin
(`CliffordAnalysis.tendsto_smoothSphereReflection_atTop`, `Smooth/SphereReflection.lean`),
pointwise and coordinatewise. The source's single formula for oriented spheres and hyperplanes,
parametrized by $`(p,w)`$ with $`p=1/R`$,
$`R_{(p,w)}f(x)=E(px+w)\,f\bigl((wxw-p|x|^2w)/|px+w|^2\bigr)`$
(`CliffordAnalysis.smoothSphericalReflection`), is the hyperplane reflection at $`p=0`$ and the
sphere reflection for $`p>0`$, changes sign under $`(p,w)\mapsto(-p,-w)`$, preserves
monogenicity for every $`p`$, and is continuous through $`p=0`$
(`CliffordAnalysis.SmoothMonogenicOnNhd.smoothSphericalReflection`,
`CliffordAnalysis.tendsto_smoothSphericalReflection_zero`). The printed formula has
$`+|x|^2pw`$; the sign here is the one that reduces to the sphere reflection (see
[Errors found in the sources](#errors-found-in-the-sources)).

### Spherical monogenics

Classically the degree-`d` monogenics are presented as *spherical monogenics*: the restrictions
to the unit sphere $`S^{n-1}`$ of the degree-$`d`$ homogeneous monogenic polynomials.
`CliffordAnalysis/Spherical/Restriction.lean` makes that presentation available here.

The sphere is taken in mathlib's inner-product model `EuclideanSpace ℝ (Fin n)`, since the
coordinate model `EuclideanPoint n = Fin n → ℝ` used by the smooth layer carries the supremum
norm and its unit sphere is a cube. The two models are identified by `euclideanSpaceEquiv`, the
same isometric identification the smooth layer uses for mathlib's Laplacian. Restriction is
then realization read on the sphere, `CliffordAnalysis.sphereRestrict`.

The content is that restriction loses nothing on a fixed homogeneous piece:

- `CliffordAnalysis.mvPolynomial_eq_zero_of_eval_eq_zero_on_unitSphere` — a homogeneous real
  polynomial vanishing on $`S^{n-1}`$ is the zero polynomial ($`0<n`$);
- `CliffordAnalysis.eq_zero_of_sphereRestrict_eq_zero` and
  `CliffordAnalysis.sphereRestrict_injOn_homogeneous` — the Clifford-valued statement, hence
  injectivity of restriction on each homogeneous piece.

Homogeneity is necessary rather than technical: `CliffordAnalysis.not_injective_sphereRestrict`
exhibits $`|x|^2`$ and $`1`$ restricting to the same function on the sphere.

The degree-`d` spherical monogenics `CliffordAnalysis.sphericalMonogenicSubmodule` are defined
as the image of the homogeneous monogenic polynomials under restriction;
`CliffordAnalysis.sphericalMonogenicEquiv` is the resulting real-linear isomorphism, and

```math
\dim_{\mathbb R}\mathcal M_d(S^{n-1})=2^n\binom{n+d-2}{d}
```

is `CliffordAnalysis.finrank_sphericalMonogenic_closedForm`.

The analysis on the sphere follows below: the surface measure, polar integration, the
$`L^2(\sigma)`$ pairings, completeness, the orthogonality of different degrees, the Hilbert sums,
the group actions and the zonal harmonics. The `Spin` action — on polynomials (`Polynomial/SpinAction.lean`) and on smooth functions
on $`\mathbb R^n`$ (`Smooth/LinearSubstitution.lean`) — is carried to the sphere by `Spherical/Rotation.lean`. "Spherical monogenic" here
means exactly "restriction of a homogeneous monogenic polynomial", and the dimension is
transported from the polynomial side rather than computed on the sphere.

### Spherical harmonics

The scalar theory receives the same treatment. `CliffordAnalysis/Scalar/HarmonicDimension.lean`
counts the degree-$`k`$ homogeneous harmonic polynomials, by reading the scalar harmonic Fischer
decomposition as a linear equivalence (`scalarFischerAssemblyEquiv`) and telescoping it two
degrees at a time:

```math
\dim_{\mathbb R}\mathcal H_k=\binom{n+k-1}{k}-\binom{n+k-3}{k-2},
\qquad 0<n,\ k\ge 2 .
```

The restriction $`k\ge 2`$ is not cosmetic: at $`k=0`$ the right-hand side is $`0`$ where the answer is
$`1`$, and at $`k=1`$ it is $`n-1`$ where the answer is $`n`$, so those two degrees are separate
theorems, derived from the same sum formula.

`CliffordAnalysis/Spherical/Harmonics.lean` then restricts to $`S^{n-1}`$, with the same injectivity
argument as for the monogenic case, and defines the degree-$`k`$
`CliffordAnalysis.sphericalHarmonicSubmodule`. Its dimension is the formula above
(`CliffordAnalysis.finrank_sphericalHarmonic_closedForm`), and the classical special values are
checked against it: $`2k+1`$ on $`S^2`$ for $`k=2,3`$, and $`2`$ on $`S^1`$ in every degree $`\ge 2`$.

This is the polynomial content of spherical harmonics; the surface measure, the
$`L^2(\sigma)`$ pairings, completeness and the orthogonality of distinct degrees are below.

### Outer spherical monogenics and the smooth operator relations

An **outer spherical monogenic of order $`k`$** [DSS92, II.1.1, Definition (2)] is monogenic on
$`\mathbb R^n\setminus\{0\}`$ and positively homogeneous of degree $`-(k+n-1)`$
(`CliffordAnalysis.IsOuterSphericalMonogenic`). The inversion sends inner spherical monogenics of
order $`k`$ to outer ones (`CliffordAnalysis.isOuterSphericalMonogenic_smoothInversion`, `Spherical/OuterMonogenic.lean`), with the
Cauchy kernel the case $`k=0`$, and for $`n\ge1`$ it is a real-linear injection of the inner ones into
the subspace of outer ones (`CliffordAnalysis.smoothInversionLinear_injective`) — the forward half
of the isomorphism $`M^+(k)\cong M^-(k)`$ of [DSS92, II.1.2, Remark (5)].

**The converse holds for $`n\ge2`$**: every outer spherical monogenic of order $`k`$ is $`I^*`$ of an
inner one (`CliffordAnalysis.exists_eq_smoothInversion_of_isOuterSphericalMonogenic`), so

```math
I^*:\ M^+(k)\ \xrightarrow{\ \cong\ }\ M^-(k),\qquad \dim M^-(k)=2^n\binom{n+k-2}{k}
```

(`CliffordAnalysis.smoothInversionLinearEquiv`, `CliffordAnalysis.finrank_outerSphericalMonogenic`).
The source proves the converse in polar coordinates, through its Theorem 0.2.12, by extending the
inversion of an outer function monogenically across the origin. The route here avoids the sphere.
$`g=I^*F`$ is monogenic and homogeneous of degree $`k`$ on $`\mathbb R^n\setminus\{0\}`$, and such a
function is an inner spherical monogenic there
(`CliffordAnalysis.SmoothMonogenicOnNhd.exists_homogeneousMonogenic_eqOn`, `Spherical/HomogeneousMonogenic.lean`): by induction on $`k`$,
its partial derivatives are polynomials, and Euler's identity $`kg=\sum_i x_i\partial_ig`$ makes $`g`$
one. The base case is the only analysis — a harmonic function on $`\mathbb R^n\setminus\{0\}`$
invariant under dilations is constant for $`n\ge2`$
(`CliffordAnalysis.exists_const_of_harmonicOnNhd_of_scaleInvariant`, `Smooth/ScaleInvariantHarmonic.lean`), proved by integrating
$`\varphi\,u\,\Delta u`$ over $`\mathbb R^n`$ for a radial cut-off $`\varphi`$ supported in an
annulus: the cross term is the Euler derivative of $`u`$, which vanishes, and what is left is
$`\int\varphi|\nabla u|^2=0`$. For $`n=1`$ the converse is false: the indicator of the positive
half-line is outer of order $`0`$ and is not an inversion
(`CliffordAnalysis.not_surjective_smoothInversionLinear_one`).

On smooth functions the operator relations of the polynomial layer hold too
(`Smooth/Euler.lean`): $`D(xf)+xDf=-2Ef-nf`$ and $`[E,X]=X`$ wherever $`f`$ is differentiable
(`CliffordAnalysis.smoothDirac_smoothPosition_add`, `CliffordAnalysis.smoothEuler_smoothPosition`),
$`[E,D]=-D`$ for smooth $`f`$ (`CliffordAnalysis.smoothEuler_smoothDirac`), and **Euler's identity**
$`Ef=\lambda f`$ for $`f`$ positively homogeneous of any real degree $`\lambda`$ along a ray
(`CliffordAnalysis.smoothEuler_eq_smul_of_homogeneous`). Each has an open-set form, for $`f`$
smooth only on an open $`\Omega`$ and homogeneous only within it
(`CliffordAnalysis.CliffordSmoothOn.smoothEuler_smoothDirac_eqOn`,
`CliffordAnalysis.CliffordSmoothOn.smoothEuler_eqOn_smul`), since Euler's identity needs
$`f(tx)=t^\lambda f(x)`$ only for $`t`$ near $`1`$. With $`\Gamma=-XD-E`$, a function monogenic
and homogeneous of degree $`\lambda`$ therefore has $`\Gamma f=-\lambda f`$, and so

```math
\Gamma P=-kP\ \text{ on inner},\qquad \Gamma F=(k+n-1)F\ \text{ on outer spherical monogenics of order }k
```

(`CliffordAnalysis.smoothAngular_realize_of_mem_homogeneousMonogenic`,
`CliffordAnalysis.smoothAngular_of_isOuterSphericalMonogenic`), off the origin in the outer case;
also $`D(xF)=(2k+n-2)F`$ for outer $`F`$. The inner eigenvalue is [DSS92, II.1.12.1, Proposition 3 (i)];
the outer one is not stated in the source and is derived here, without using the converse.

### The Kelvin transform and outer spherical harmonics

`CliffordAnalysis/Spherical/Kelvin.lean` works on $`\mathbb R^n\setminus\{0\}`$ with
$`\rho=|x|^2=\sum_ix_i^2`$, so $`|x|^a=\rho^{a/2}`$. For $`h`$ merely $`C^2`$ near $`x\ne0`$,

```math
\Delta(\rho^bh)=\rho^b\,\Delta h+\rho^{b-1}\bigl(2b(2b+n-2)\,h+4b\,Eh\bigr)
\qquad(\texttt{CliffordAnalysis.smoothLaplacian\_rpow\_smul\_apply}),
```

and for $`h`$ positively homogeneous of real degree $`k`$ near $`x`$ Euler's identity turns this
into the **radial-power lemma**

```math
\Delta(|x|^ah)=|x|^a\,\Delta h+a(a+n-2+2k)\,|x|^{a-2}h
\qquad(\texttt{CliffordAnalysis.smoothLaplacian\_rpow\_smul\_of\_homogeneous}).
```

So for every homogeneous harmonic polynomial $`h_k`$ of degree $`k`$ the **outer spherical harmonic**
$`|x|^{2-n-2k}h_k`$ (`CliffordAnalysis.outerSphericalHarmonic`) is harmonic on
$`\mathbb R^n\setminus\{0\}`$ (`CliffordAnalysis.smoothLaplacian_outerSphericalHarmonic`) and
homogeneous of degree $`2-n-k`$ (`CliffordAnalysis.outerSphericalHarmonic_smul`); for $`n\ge1`$ and
$`h_k\ne0`$, $`|x|^ah_k`$ is harmonic off the origin exactly when $`a=0`$ or $`a=2-n-2k`$
(`CliffordAnalysis.smoothLaplacian_rpow_smul_eqOn_zero_iff`). The outer spherical harmonics of degree
$`k`$ form the space $`\{|x|^{2-n-2k}h:h\in\mathcal H_k\}`$
(`CliffordAnalysis.outerSphericalHarmonicSubmodule`), and for $`n\ge1`$ the map
$`h\mapsto|x|^{2-n-2k}h`$ is injective, so its dimension is $`\dim\mathcal H_k`$
(`CliffordAnalysis.finrank_outerSphericalHarmonic`); for $`n=0`$ it is the zero map.

The **Kelvin transform** $`K[u](x)=|x|^{2-n}u(x/|x|^2)`$ (`CliffordAnalysis.kelvinTransform`) is an
involution off the origin (`CliffordAnalysis.kelvinTransform_kelvinTransform`), sends a function
homogeneous of degree $`k`$ to $`|x|^{2-n-2k}`$ times itself
(`CliffordAnalysis.kelvinTransform_of_homogeneous`), and satisfies **Kelvin's formula**

```math
\Delta(K u)(x)=|x|^{-4}\,K(\Delta u)(x)\qquad(x\ne0)
\qquad(\texttt{CliffordAnalysis.smoothLaplacian\_kelvinTransform\_apply})
```

for $`u`$ merely $`C^2`$ near $`x/|x|^2`$ — in the source's form, for $`m\ge2`$ in $`\mathbb R^{m+1}`$,
$`\Delta_xu(x)=|x'|^{m+3}\Delta_{x'}\bigl[|x'|^{1-m}u(x'/|x'|^2)\bigr]`$ [DSS92, II.0.2.5, p. 155];
here for every $`n`$. Hence $`K`$ preserves harmonicity: if $`u`$ is $`C^2`$ and harmonic on an open
$`\Omega`$, then $`K[u]`$ is harmonic on $`\{x\ne0:x/|x|^2\in\Omega\}`$
(`CliffordAnalysis.kelvinTransform_smoothLaplacian_eqOn_zero`), and its coordinates are harmonic
there in mathlib's sense (`CliffordAnalysis.kelvinTransform_harmonicOnNhd`). For a harmonic
polynomial $`h=\sum_kh_k`$, $`K[h]=\sum_k|x|^{2-n-2k}h_k`$ off the origin is harmonic there
(`CliffordAnalysis.kelvinTransform_realize_eq_sum`,
`CliffordAnalysis.smoothLaplacian_kelvinTransform_realize`), and the outer spherical harmonics of
degree $`k`$ are exactly the Kelvin transforms of $`\mathcal H_k`$ off the origin
(`CliffordAnalysis.mem_outerSphericalHarmonic_iff`). The monogenic inversion is $`K`$ followed by
left multiplication by $`x/|x|^2`$: $`I^*f(x)=\frac{x}{|x|^2}K[f](x)`$
(`CliffordAnalysis.smoothInversion_eq_ι_mul_kelvinTransform`).

For $`n=2`$, $`|x|^{2-n}=1`$ and $`K[u]=u\circ\sigma`$ (`CliffordAnalysis.kelvinTransform_two`), the
conformal invariance of the planar Laplacian; nothing above excludes $`n=1`$. The proof of
Kelvin's formula uses no
second-order chain rule: $`\partial_i\partial_i`$ is a second derivative along a coordinate line, on
which $`\rho=C+t^2`$, and for $`u\circ\sigma`$, $`\sigma(x)=x/|x|^2`$, the first-order chain rule of
`Smooth/Inversion.lean` along each line meets three identities for the Jacobian
$`J_{ij}=\delta_{ij}/\rho-2x_ix_j/\rho^2`$: $`\sum_iJ_{ij}J_{il}=\delta_{jl}/\rho^2`$,
$`\sum_i\partial_iJ_{ij}=(4-2n)x_j/\rho^2`$ and $`\sum_ix_iJ_{ij}=-x_j/\rho`$. They give
$`\Delta(u\circ\sigma)=\rho^{-2}(\Delta u)\circ\sigma+\frac{4-2n}{\rho}(Eu)\circ\sigma`$
(`CliffordAnalysis.smoothLaplacian_comp_inversionMap_apply`) and $`E(u\circ\sigma)=-(Eu)\circ\sigma`$,
and the factor $`\rho^{(2-n)/2}`$ cancels the Euler term.

### Polar integration and the surface measure

`CliffordAnalysis/Spherical/Polar.lean` is the integration that the analysis on the sphere needs,
and nothing more. The coordinate model `EuclideanPoint n` carries the sup norm, so mathlib's polar
decomposition is applied in `EuclideanSpace ℝ (Fin n)` and transported by `euclideanSpaceEquiv`,
which is measure preserving (`CliffordAnalysis.measurePreserving_euclideanSpaceEquiv`) and carries
mathlib's norm to $`|x|=\sqrt{\sum_ix_i^2}`$ (`CliffordAnalysis.norm_euclideanSpaceEquiv_symm`).
The surface measure `CliffordAnalysis.sphereMeasure` on the round sphere of `Spherical/Restriction.lean`
is mathlib's `Measure.toSphere`, the cone measure $`\sigma(A)=n\cdot\mathrm{vol}\{r\omega:0<r<1,\ \omega\in A\}`$,
with total mass

```math
\sigma(S^{n-1})=\frac{n\,\pi^{n/2}}{\Gamma(n/2+1)}=\frac{2\pi^{n/2}}{\Gamma(n/2)}
```

(`CliffordAnalysis.sphereMeasure_real_univ_eq_two_mul`). For $`n\ge1`$ and integrable $`f`$,

```math
\int_{\mathbb R^n}f(x)\,dx=\int_0^\infty r^{n-1}\int_{S^{n-1}}f(r\omega)\,d\sigma(\omega)\,dr
```

(`CliffordAnalysis.integral_eq_integral_Ioi_integral_unitSphere`, and the other order), with the
radial case $`\int g(|x|)\,dx=\sigma(S^{n-1})\int_0^\infty r^{n-1}g(r)\,dr`$
(`CliffordAnalysis.integral_radial`). For $`f`$ homogeneous of degree $`k`$ along rays and any real
weight $`g`$, with no integrability hypothesis,

```math
\int_{\mathbb R^n}g(|x|)\,f(x)\,dx=\Bigl(\int_0^\infty r^{n-1+k}g(r)\,dr\Bigr)\int_{S^{n-1}}f\,d\sigma
```

(`CliffordAnalysis.integral_radial_smul_homogeneous`); for the Gaussian the radial factor is
$`2^{(n+k)/2-1}\Gamma((n+k)/2)`$ (`CliffordAnalysis.integral_gaussian_smul_homogeneous`), and the case
$`f=1`$ recovers $`\int e^{-|x|^2/2}\,dx=(2\pi)^{n/2}`$ as a check on the normalization.

`CliffordAnalysis/Spherical/SphereIntegral.lean` builds on it the pairings of $`L^2(S^{n-1})`$.
$`\mathrm{Cl}_{0,n}`$ carries no norm in the library, so Clifford-valued functions are integrated
over $`\sigma`$ coordinatewise, as on $`\mathbb R^n`$ (`CliffordAnalysis.sphereIntegral`), with
linearity, conjugation and constant Clifford factors on either side; continuous functions on the
compact sphere are integrable, restricted polynomials in particular
(`CliffordAnalysis.integrable_sphereCoordinates_sphereRestrict`). The Clifford-valued pairing
$`\langle f,g\rangle_\sigma=\int\bar fg\,d\sigma`$ (`CliffordAnalysis.sphereInner`) is
conjugate-symmetric and real-bilinear; the real pairing $`\int[\bar fg]_0\,d\sigma`$
(`CliffordAnalysis.sphereScalarInner`) is symmetric, bilinear, nonnegative on the diagonal and,
since $`\sigma`$ has full support, zero on the diagonal only at $`f=0`$ for continuous $`f`$
(`CliffordAnalysis.sphereScalarInner_self_eq_zero_iff`). For $`n\ge1`$ and Clifford polynomials
$`P`$, $`Q`$ homogeneous of degrees $`k`$, $`l`$, the Gaussian inner product is a sphere pairing,

```math
\int_{\mathbb R^n}\bar P\,Q\,e^{-|x|^2/2}\,dx=2^{(n+k+l)/2-1}\,\Gamma\Bigl(\frac{n+k+l}{2}\Bigr)\int_{S^{n-1}}\bar P\,Q\,d\sigma
```

(`CliffordAnalysis.hermiteInner_eq_smul_sphereInner`), with a positive factor, so Gaussian and
sphere orthogonality coincide (`CliffordAnalysis.hermiteInner_eq_zero_iff_sphereInner_eq_zero`).
This module is imported by the closed-form Clifford–Hermite norms (`Spherical/HermiteNorm.lean`),
by `Spherical/Completeness.lean` for the coordinates and the continuity of restricted
polynomials only, and by `Spherical/Orthogonality.lean`, which uses the bridge for every theorem;
the ball pairing of the Clifford–Gegenbauer polynomials (`Ball/CliffordGegenbauerOrthogonality.lean`)
reaches it through `Spherical/Orthogonality.lean`.

`CliffordAnalysis/Spherical/RadialIntegrability.lean` transports the ball-restricted criterion
too: $`g(|x|)`$ is integrable on $`\{|x|<R\}`$ exactly when $`r^{n-1}g(r)`$ is integrable on
$`(0,R)`$ (`CliffordAnalysis.integrableOn_radial_ball_iff`, mathlib's
`integrableOn_fun_norm_addHaar`), hence $`|x|^s`$ is locally integrable on $`\mathbb R^n`$ for
$`s>-n`$, $`n\ge1`$ (`CliffordAnalysis.locallyIntegrable_euclideanNorm_rpow`). Its consumer, and
with `Spherical/SphereIntegral.lean` the second consumer of `Spherical/Polar.lean`, is the
fundamental solution (`Distribution/FundamentalSolution.lean`).

### Completeness on the sphere

`CliffordAnalysis/Spherical/Completeness.lean` proves that the spherical harmonics and the
spherical monogenics, taken over all degrees, are complete — as density of their algebraic span. Restriction of real polynomials to $`S^{n-1}`$ is an algebra map
into $`C(S^{n-1},\mathbb R)`$ whose range contains the coordinate functions, which separate points,
so by mathlib's Stone–Weierstrass theorem restricted polynomials are dense
(`CliffordAnalysis.sphereRestrictAlgHom_range_topologicalClosure`). Each homogeneous component of a
polynomial is $`\sum_j|x|^{2j}H_{d-2j}`$ with $`H_{d-2j}`$ harmonic, and $`|x|^2=1`$ on the sphere,
so every polynomial of degree $`\le d`$ agrees on $`S^{n-1}`$ with a finite sum of spherical
harmonics of degrees $`\le d`$ (`CliffordAnalysis.exists_harmonic_scalarSphereRestrict_eq`,
`CliffordAnalysis.scalarSphereRestrict_mem_iSup_sphericalHarmonicSubmodule`). Hence the span of the
spherical harmonics is dense in $`C(S^{n-1},\mathbb R)`$
(`CliffordAnalysis.iSup_sphericalHarmonicContinuous_topologicalClosure`) and, continuous functions
being dense in $`L^2`$ of the finite, weakly regular measure $`\sigma`$, in $`L^2(\sigma)`$
(`CliffordAnalysis.iSup_sphericalHarmonicLp_topologicalClosure`).

The Clifford-valued statements are read in the monomial coordinates, $`\mathrm{Cl}_{0,n}`$ having
no norm in the library. Every Clifford polynomial agrees on the sphere with a harmonic one
(`CliffordAnalysis.exists_harmonic_sphereRestrict_eq`), and $`H_{k+1}=M_{k+1}\oplus xM_k`$, so its
restriction is a finite sum of spherical monogenics $`M_k(\omega)`$ and position images
$`\omega M_k(\omega)`$ (`CliffordAnalysis.sphereRestrict_mem_sphericalMonogenicSpan`); that span is
dense in the continuous Clifford-valued functions
(`CliffordAnalysis.iSup_sphericalMonogenicContinuous_topologicalClosure`) and in
$`L^2(\sigma;\mathrm{Cl}_{0,n})`$ (`CliffordAnalysis.iSup_sphericalMonogenicLp_topologicalClosure`).
None of the theorems has a hypothesis on $`n`$: for $`n=0`$ the sphere is empty. This is the
completeness behind [DSS92, II, Theorem 1.3.4, p. 165]; with the orthogonality of the next
section, the real one becomes a Hilbert sum. The
source's second summand consists of outer spherical monogenics, the library's of position images
$`xM_{k-1}`$; the two are identified in `Spherical/HilbertSum.lean` (below) for $`n\ge2`$.

### Orthogonality on the sphere

`CliffordAnalysis/Spherical/Orthogonality.lean` reads Gaussian orthogonality through the bridge
of `Spherical/SphereIntegral.lean`, and so integrates nothing itself. For Clifford polynomials $`M`$, $`N`$ homogeneous monogenic of
degrees $`k\ne l`$,

```math
\int_{S^{n-1}}\bar M\,N\,d\sigma=0
```

(`CliffordAnalysis.sphereInner_homogeneousMonogenic_eq_zero_of_ne`, the real form
`CliffordAnalysis.sphereScalarInner_homogeneousMonogenic_eq_zero_of_ne`, and on the spherical
monogenics themselves `CliffordAnalysis.sphereInner_sphericalMonogenic_eq_zero_of_ne`), [DSS92,
II.1.3, Theorem 1.3.2 (iii), p. 162]; and for all $`k`$, $`l`$, $`\int_{S^{n-1}}\bar M\,\omega N\,d\sigma=0`$
(`CliffordAnalysis.sphereInner_homogeneousMonogenic_polynomialPosition_eq_zero`). On the sphere
$`\omega N`$ is the inversion $`I^*N`$, an outer spherical monogenic, so this is [DSS92, II.1.3,
Theorem 1.3.1, p. 161] in that form, and at $`l=k-1`$ it says the two pieces of
$`\mathcal H_k=\mathcal M_k\oplus x\,\mathcal M_{k-1}`$ are orthogonal [DSS92, II.1.3, Theorem 1.3.2 (iv),
p. 162]. More generally $`x^a\mathcal M_k\perp x^b\mathcal M_l`$ on the sphere for $`k\ne l`$ and all
$`a`$, $`b`$ (`CliffordAnalysis.sphereInner_polynomialPositionPower_eq_zero_of_ne`). Clifford-valued
harmonic polynomials of degrees $`k\ne l`$ are orthogonal on the sphere
(`CliffordAnalysis.sphereInner_homogeneousHarmonic_eq_zero_of_ne`), and so are the classical real
spherical harmonics, $`\int_{S^{n-1}}p\,q\,d\sigma=0`$
(`CliffordAnalysis.integral_scalarSphereRestrict_mul_eq_zero_of_ne`,
`CliffordAnalysis.integral_sphericalHarmonic_mul_eq_zero_of_ne`). None of these needs $`0<n`$: for
$`n=0`$ the sphere is empty.

The proofs are on $`\mathbb R^n`$. The adjointness of $`D-x`$ and $`D`$ solved for the position term is
$`\langle xP,Q\rangle=\langle DP,Q\rangle-\langle P,DQ\rangle`$ for the Gaussian pairing
(`CliffordAnalysis.hermiteInner_polynomialPosition_left`); with the Gaussian orthogonality of
monogenics of different degrees and $`D(x^aM)=-\kappa(a)\,x^{a-1}M`$ it gives
$`x^a\mathcal M_k\perp x^b\mathcal M_l`$ by induction on $`a+b`$
(`CliffordAnalysis.hermiteInner_polynomialPositionPower_eq_zero_of_ne`), and with the harmonic
Fischer splitting $`P=A+xB`$ the harmonic case
(`CliffordAnalysis.hermiteInner_homogeneousHarmonic_eq_zero_of_ne`, for $`n\ge1`$). The source's
proofs use Cauchy's theorem and the spherical Dirac operator; no divergence theorem is needed here.

With the completeness above, the real statement is an orthogonal decomposition: the spherical
harmonics of the different degrees, as subspaces of $`L^2(\sigma)`$, form a Hilbert sum,
$`L^2(S^{n-1})=\widehat\bigoplus_k\mathcal H_k`$ (`CliffordAnalysis.sphericalHarmonicLp_isHilbertSum`,
mathlib's `IsHilbertSum`), so every $`f\in L^2(\sigma)`$ is the $`L^2`$-convergent sum of its
components; Parseval and the Clifford-valued Hilbert sum are the next section.

### Parseval and the monogenic Hilbert sum

`CliffordAnalysis/Spherical/HilbertSum.lean` draws the consequences of the Hilbert sum above and
of [DSS92, II.1.3, pp. 161–166]. With $`S(k)`$ the orthogonal projection of $`L^2(\sigma)`$ onto the
spherical harmonics of degree $`k`$ (`CliffordAnalysis.sphericalHarmonicProjection`),

```math
f=\sum_{k\ge0}S(k)f\quad\text{in }L^2(\sigma),\qquad\|f\|^2=\sum_{k\ge0}\|S(k)f\|^2
```

(`CliffordAnalysis.hasSum_sphericalHarmonicProjection`,
`CliffordAnalysis.hasSum_norm_sq_sphericalHarmonicProjection`), and the expansion is unique
(`CliffordAnalysis.sphericalHarmonicProjection_eq_of_hasSum`); five lemmas on internal Hilbert
sums say that the summands of an $`\ell^2`$ expansion are the orthogonal projections.

The Clifford-valued space needs the right norm. `Spherical/Completeness.lean` reads
$`L^2(\sigma;\mathrm{Cl}_{0,n})`$ in the monomial coordinates with the sup norm, which serves
density but not the pairing; since $`[\bar ab]_0=\sum_Sa_Sb_S`$, the pairing
$`\int_{S^{n-1}}[\bar fg]_0\,d\sigma`$ is the inner product of $`L^2`$ with values in the Euclidean
coordinates, `CliffordAnalysis.CliffordSphereL2` (`CliffordAnalysis.inner_sphereContinuousL2`
on continuous functions). The two norms are equivalent on the finite-dimensional codomain, so the
density carries over. There the orthogonality of `Spherical/Orthogonality.lean` —
$`M_k\perp M_l`$ and $`\omega M_k\perp\omega M_l`$ for $`k\ne l`$, $`M_k\perp\omega M_l`$ for all
$`k`$, $`l`$ — gives the Hilbert sums

```math
L^2(S^{n-1};\mathrm{Cl}_{0,n})=\widehat\bigoplus_{k\ge0}\bigl(M_k\oplus\omega M_k\bigr)
=\widehat\bigoplus_{k\ge0}\bigl(M_k\oplus\omega M_{k-1}\bigr),\qquad \omega M_{-1}=0
```

(`CliffordAnalysis.sphericalMonogenicPairL2_isHilbertSum`,
`CliffordAnalysis.sphericalMonogenicFischerL2_isHilbertSum`), the second summand of the second
being the Clifford-valued spherical harmonics, $`\mathcal H_{k+1}=M_{k+1}\oplus\omega M_k`$
(`CliffordAnalysis.cliffordSphericalHarmonicL2_succ`, [DSS92, II, Theorem 1.3.2 (iv)]). With
$`P(k)`$, $`Q(k)`$ the projections onto $`M_k`$ and $`\omega M_k`$, [DSS92, II, Theorem 1.3.4, p. 165]:
$`f=\sum_k(P(k)f+Q(k)f)`$, uniquely, $`\|f\|^2=\sum_k(\|P(k)f\|^2+\|Q(k)f\|^2)`$, and the
polarized identity for the real inner product
(`CliffordAnalysis.hasSum_sphericalMonogenicProjection_add`,
`CliffordAnalysis.sphericalMonogenicProjection_eq_of_hasSum`,
`CliffordAnalysis.hasSum_norm_sq_sphericalMonogenicProjection_add`,
`CliffordAnalysis.hasSum_inner_sphericalMonogenicProjection_add`).

The source's second summand consists of outer spherical monogenics. On the sphere the inversion is
multiplication by $`\omega`$, $`I^*f(\omega)=\omega f(\omega)`$
(`CliffordAnalysis.smoothInversion_euclideanSpaceEquiv`), so for $`n\ge2`$ the restrictions of the
outer spherical monogenics of order $`k`$, of degree $`-(k+n-1)`$, are exactly $`\omega M_k`$
(`CliffordAnalysis.map_outerSphericalMonogenicSubmodule_sphereRestrictFunction`, and in
$`L^2`$ `CliffordAnalysis.mem_sphericalMonogenicPositionL2_iff`); for $`n=1`$ only
$`\omega M_k\subseteq M^-(k)|_S`$ holds. Density also holds in $`L^p(\sigma)`$, $`1\le p<\infty`$
(`CliffordAnalysis.iSup_sphericalHarmonic_toLp_topologicalClosure`,
`CliffordAnalysis.iSup_sphericalMonogenic_toLp_topologicalClosure`).

`CliffordAnalysis/Spherical/HilbertSumActions.lean` adds the group actions, the Clifford-valued
pairing and the projection formulas. Multiplication on either side by a unitary Clifford number
is an isometry of the Euclidean coordinates, on the right because the scalar part is a trace
(`CliffordAnalysis.cliffordScalarCoord_mul_comm`). So $`\mathrm{Spin}`$ acts on
$`L^2(\sigma;\mathrm{Cl}_{0,n})`$ by unitary operators $`L(s)f(\omega)=s\,f(\bar s\omega s)`$, a left
action extending the polynomial one (`CliffordAnalysis.sphereSpinL2`,
`CliffordAnalysis.inner_sphereSpinL2`, `CliffordAnalysis.sphereSpinL2_mul`), mapping $`M_k`$ and
$`\omega M_k`$ onto themselves and therefore commuting with $`P(k)`$ and $`Q(k)`$
(`CliffordAnalysis.sphericalMonogenicProjection_sphereSpinL2`); and $`O(n)`$ acts unitarily by
$`f\mapsto f\circ A^{-1}`$, coordinatewise, mapping the Clifford-valued $`\mathcal H_k`$ onto
themselves (`CliffordAnalysis.sphereOrthogonalL2`,
`CliffordAnalysis.map_sphereOrthogonalL2_cliffordSphericalHarmonicL2`). The Clifford-valued pairing
$`(f,g)`$ on $`L^2`$ has $`e_T`$-coordinate $`\langle fe_T,g\rangle`$, extends $`\int\bar fg\,d\sigma`$
from continuous functions and has scalar part $`\langle f,g\rangle`$
(`CliffordAnalysis.cliffordSphereInnerL2`, `CliffordAnalysis.cliffordSphereInnerL2_sphereContinuousL2`);
the projections being right $`\mathrm{Cl}_{0,n}`$-linear, the source's polarized identity holds as
printed,

```math
(f,g)=\sum_{k\ge0}\bigl((P(k)f,P(k)g)+(Q(k)f,Q(k)g)\bigr),
```

convergent in the coordinates of $`\mathrm{Cl}_{0,n}`$
(`CliffordAnalysis.hasSum_cliffordSphereInnerL2_sphericalMonogenicProjection`). On restricted
polynomials the $`L^2`$ projections are the polynomial ones: with $`S(k)`$ the projection onto the
Clifford-valued $`\mathcal H_k`$, $`S(k)(p|_S)`$ is the restriction of the degree-$`k`$ harmonic
Fischer part of $`p`$ after folding $`|x|^2=1`$
(`CliffordAnalysis.cliffordSphericalHarmonicProjection_sphereRestrictL2`), $`S(k+1)=P(k+1)+Q(k)`$,
and $`P(k+1)`$, $`Q(k)`$ of a restricted harmonic $`h`$ of degree $`k+1`$ are the restrictions of its
Fischer pieces in $`M_{k+1}`$ and $`xM_k`$. With the eigenvalues of the angular operator $`\Gamma`$
on those pieces this is [DSS92, II.1.3, Corollary 1.3.3]: $`(2k+m-1)P_kS_k=(k+m-1-\Gamma)S_k`$ and
$`(2k+m-1)Q_{k-1}S_k=(k+\Gamma)S_k`$, $`m=n-1`$
(`CliffordAnalysis.smul_sphericalMonogenicProjection_sphereRestrictL2_of_mem`), hence on the dense
subspace of restricted polynomials

```math
P(k)=\frac{k+m-1-\Gamma}{2k+m-1}\,S(k),\qquad Q(k)=\frac{k+1+\Gamma}{2k+m+1}\,S(k+1)
```

(`CliffordAnalysis.sphericalMonogenicProjection_sphereRestrictL2`,
`CliffordAnalysis.sphericalMonogenicPositionProjection_sphereRestrictL2`), the first for
$`2k+m-1\ne0`$: at $`k=0`$, $`m=1`$ the printed fraction is $`0/0`$
([Errors found in the sources](#errors-found-in-the-sources)). Here $`\Gamma`$ is the operator on
polynomials.

`CliffordAnalysis/Spherical/OmegaMultiplication.lean` builds the operator $`\Omega f=\omega f`$ of
[DSS92, II.1.3, p. 166]. On the sphere $`\bar\omega\omega=1`$, so left multiplication by $`\omega`$ is
an isometry of the coordinates, and $`\Omega f(\omega)=\omega f(\omega)`$ is a unitary operator of
$`L^2(\sigma;\mathrm{Cl}_{0,n})`$ (`CliffordAnalysis.spherePositionL2`,
`CliffordAnalysis.spherePositionL2_ae_eq`) with $`\Omega^2=-1`$, $`\Omega^{-1}=-\Omega`$ and
$`\langle\Omega f,g\rangle=-\langle f,\Omega g\rangle`$, extending the position operator,
$`\Omega(p|_S)=(xp)|_S`$ (`CliffordAnalysis.spherePositionL2_sphereRestrictL2`). It maps $`M_k`$
onto $`\omega M_k`$ and back (`CliffordAnalysis.map_spherePositionL2_sphericalMonogenicL2`,
`CliffordAnalysis.map_spherePositionL2_sphericalMonogenicPositionL2`), hence

```math
Q(k)=\Omega P(k)\Omega^{-1}=-\Omega P(k)\Omega,\qquad P(k)=-\Omega Q(k)\Omega
```

(`CliffordAnalysis.sphericalMonogenicPositionProjection_eq_neg`,
`CliffordAnalysis.sphericalMonogenicProjection_eq_neg`), the source's relation with its sign, and
$`\Omega`$ commutes with $`\Pi(k)=P(k)+Q(k)`$
(`CliffordAnalysis.sphericalMonogenicPairProjection_spherePositionL2`). No hypothesis on $`n`$.

### Rotations and the Spin action on the sphere

`CliffordAnalysis/Spherical/Rotation.lean` lets the orthogonal group act. An element $`A`$ of
mathlib's `Matrix.orthogonalGroup (Fin n) ℝ` is a linear isometry of $`\mathbb R^n`$
(`CliffordAnalysis.orthogonalIsometry`), which in the library's coordinates is the substitution
map of `Smooth/LinearSubstitution.lean`, and a homeomorphism $`\omega\mapsto A\omega`$ of
$`S^{n-1}`$ (`CliffordAnalysis.orthogonalSphereHomeomorph`); the reflection matrices and the
conjugation matrices of $`\mathrm{Spin}`$ are orthogonal. The surface measure is **rotation
invariant** (`CliffordAnalysis.measurePreserving_orthogonalSphereHomeomorph`), proved from
$`\sigma(E)=n\cdot\mathrm{vol}((0,1)\cdot E)`$ and the invariance of Lebesgue measure under linear
isometries, so

```math
\int_{S^{n-1}}f(A\omega)\,d\sigma(\omega)=\int_{S^{n-1}}f\,d\sigma
```

for every $`f`$ (`CliffordAnalysis.integral_comp_orthogonalSphereHomeomorph`), and the pairings
$`\int\bar fg\,d\sigma`$ and $`\int[\bar fg]_0\,d\sigma`$ are invariant under simultaneous rotation
(`CliffordAnalysis.sphereInner_comp_orthogonalSphereHomeomorph`). The Laplacian commutes with
orthogonal changes of variables, $`\Delta(p\circ A)=(\Delta p)\circ A`$, for real and,
coefficientwise, Clifford-valued polynomials (`CliffordAnalysis.scalarLaplacian_scalarLinearSubst`,
`CliffordAnalysis.polynomialLaplacian_cliffordLinearSubst`); so $`p\mapsto p\circ A^{-1}`$ is an
action of $`O(n)`$ (`CliffordAnalysis.scalarOrthogonalActionHom`,
`CliffordAnalysis.orthogonalActionHom`) mapping each $`\mathcal H_k`$ onto itself, restriction to
the sphere intertwines it with $`F\mapsto F\circ A^{-1}`$, and on $`L^2(\sigma)`$ the action
$`f\mapsto f\circ A^{-1}`$ is a surjective linear isometry (`CliffordAnalysis.sphereOrthogonalLp`,
`CliffordAnalysis.inner_sphereOrthogonalLp`) mapping each $`\mathcal H_k`$ onto itself
(`CliffordAnalysis.map_sphereOrthogonalLp_sphericalHarmonicLp`).

The $`\mathrm{Spin}`$ action $`L(s)F(\omega)=s\,F(\bar s\omega s)`$ on functions on the sphere is
intertwined with the polynomial one by restriction
(`CliffordAnalysis.sphereRestrict_spinActionLinear`); it preserves $`\mathcal M_k`$ and
$`x\mathcal M_k`$ and the spherical monogenics of each degree
(`CliffordAnalysis.sphereSpinAction_mem_sphericalMonogenicSubmodule`), and it is **unitary** for the
sphere pairings, $`\langle L(s)f,L(s)g\rangle_\sigma=\langle f,g\rangle_\sigma`$ for all $`f`$, $`g`$
(`CliffordAnalysis.sphereInner_sphereSpinAction`), the computation of [DSS92, II.1.11.1,
pp. 208–209], whose last step is the rotation invariance of the measure. On the coordinate model of
$`L^2(\sigma;\mathrm{Cl}_{0,n})`$ it is a continuous linear map preserving the spherical monogenics of
each degree (`CliffordAnalysis.sphereSpinLp_mem_sphericalMonogenicLp`); since that model carries
the sup norm on coordinates, not the pairing, its unitarity there is the function-level statement;
on the Euclidean model `CliffordSphereL2` it is a unitary operator
(`CliffordAnalysis.sphereSpinL2`, in `Spherical/HilbertSumActions.lean`, with the $`O(n)`$ action
on the Clifford-valued space).

### Zonal harmonics and the addition theorem

`CliffordAnalysis/Spherical/Zonal.lean` builds the reproducing kernel of the spherical harmonics
of degree $`k`$. Each class of $`\mathcal H_k\subseteq L^2(\sigma)`$ has a unique continuous
representative, so evaluation at $`\omega`$ is a linear functional on $`\mathcal H_k`$
(`CliffordAnalysis.sphericalHarmonicEval`), represented by the zonal harmonic
$`Z_\omega\in\mathcal H_k`$ (`CliffordAnalysis.zonalHarmonic`), and
$`Z_k(\omega,\eta)=Z_\omega(\eta)`$ (`CliffordAnalysis.zonalKernel`). For every orthonormal basis
$`(Y_j)`$ of $`\mathcal H_k`$, as classes or as functions,
$`Z_k(\omega,\eta)=\sum_jY_j(\omega)Y_j(\eta)`$ (`CliffordAnalysis.zonalKernel_eq_sum`,
`CliffordAnalysis.zonalKernel_eq_sum_of_orthonormal`); $`\int Z_k(\omega,\eta)f(\eta)\,d\sigma(\eta)`$
is $`S(k)f`$ at $`\omega`$ (`CliffordAnalysis.integral_zonalKernel_mul`); $`Z_k`$ is symmetric,
$`Z_k(A\omega,A\eta)=Z_k(\omega,\eta)`$ for $`A\in O(n)`$
(`CliffordAnalysis.zonalKernel_orthogonalSphereHomeomorph`), and its diagonal, constant with
integral $`\dim\mathcal H_k`$, is $`Z_k(\omega,\omega)=\dim\mathcal H_k/\sigma(S^{n-1})`$
(`CliffordAnalysis.zonalKernel_self_eq_finrank_div`). $`O(n)`$ is transitive on pairs of points
with the same inner product, by two reflections
(`CliffordAnalysis.exists_orthogonal_apply_eq_apply_eq`), so $`Z_k(\omega,\eta)`$ depends only on
$`\langle\omega,\eta\rangle`$ (`CliffordAnalysis.zonalKernel_eq_of_inner_eq`). For $`n\ge3`$,
$`\mu=\frac{n-2}2`$, the **addition theorem**

```math
Z_k(\omega,\eta)=\frac{2k+n-2}{(n-2)\,\sigma(S^{n-1})}\,C_k^{\mu}(\langle\omega,\eta\rangle)
=\frac{\dim\mathcal H_k}{\sigma(S^{n-1})}\,\frac{C_k^{\mu}(\langle\omega,\eta\rangle)}{C_k^{\mu}(1)}
```

holds (`CliffordAnalysis.zonalKernel_eq_gegenbauerPolynomial`,
`CliffordAnalysis.zonalKernel_eq_div_gegenbauerPolynomial`), for orthonormal bases of functions
(`CliffordAnalysis.sum_mul_eq_gegenbauerPolynomial_of_orthonormal`) and as the integral formula
for $`S(k)`$ of [DSS92, II.1.3, p. 164]
(`CliffordAnalysis.sphericalHarmonicProjection_eval_eq_integral`). The proof: for $`n\ge2`$ the
harmonic behind $`Z_k(\cdot,e_0)`$, restricted to the great circle through $`e_0`$, $`e_1`$ and
averaged over the sign of the second coordinate, is a polynomial $`F(t)`$ of degree at most $`k`$;
the matching polynomial $`\sum c\,x_0^a(|x|^2-x_0^2)^b`$ agrees with it on the sphere, hence is
it, and its Laplacian along the circle is $`(1-t^2)F''-(n-1)tF'+k(k+n-2)F`$
(`CliffordAnalysis.exists_zonalProfile`); for $`n\ge3`$ the polynomial solutions of that equation
of degree at most $`k`$ are the multiples of $`C_k^\mu`$, and $`C_k^\mu(1)=(2\mu)_k/k!`$ [DLMF,
Table 18.6.1] with $`(n-2)\dim\mathcal H_k=(2k+n-2)\,C_k^\mu(1)`$ fixes the constant. With it,
[BDS82, 11.1.2, p. 66]: $`\omega\mapsto C_k^\mu(\langle\omega,\xi\rangle)`$ is a spherical
harmonic, every spherical harmonic invariant under the rotations fixing $`\xi`$ is
$`Y(\xi)\,C_k^\mu(\langle\omega,\xi\rangle)/C_k^\mu(1)`$, and $`|C_k^\mu(t)|\le C_k^\mu(1)`$ on
$`[-1,1]`$ (`CliffordAnalysis.eq_gegenbauerPolynomial_of_invariant`,
`CliffordAnalysis.abs_gegenbauerPolynomial_le`), so the source's Legendre polynomial
$`L_{k,m+1}`$ is $`C_k^\mu/C_k^\mu(1)`$. For $`n=2`$ and $`k\ge1`$,
$`Z_k(\omega,\eta)=T_k(\langle\omega,\eta\rangle)/\pi=\cos(k\theta)/\pi`$
(`CliffordAnalysis.zonalKernel_two_eq_chebyshev`), and `CliffordAnalysis/Spherical/ZonalCircle.lean`
proves [BDS82, 11.1.2] on the circle: for every $`k`$, $`\omega\mapsto T_k(\langle\omega,\xi\rangle)`$
is a spherical harmonic of degree $`k`$ on $`S^1`$, and every spherical harmonic invariant under
the orthogonal maps fixing $`\xi`$ is $`Y(\xi)\,T_k(\langle\omega,\xi\rangle)`$
(`CliffordAnalysis.chebyshev_T_inner_mem_sphericalHarmonicSubmodule`,
`CliffordAnalysis.eq_chebyshev_T_of_invariant`), so $`L_{k,2}=T_k`$; for $`n=1`$,
$`Z_k(\omega,\eta)=\frac{\dim\mathcal H_k}2\langle\omega,\eta\rangle^k`$
(`CliffordAnalysis.zonalKernel_one`).

### The Funk–Hecke formula

`CliffordAnalysis/Spherical/FunkHecke.lean` proves the Funk–Hecke formula. For
$`F:\mathbb R\to\mathbb R`$ put

```math
\lambda_k(F)=\frac1{\dim\mathcal H_k}\int_{S^{n-1}}\!\int_{S^{n-1}}F(\langle\omega,\eta\rangle)\,Z_k(\omega,\eta)\,d\sigma(\omega)\,d\sigma(\eta)
```

(`CliffordAnalysis.funkHeckeCoefficient`); the inner integral does not depend on $`\eta`$, so
$`\lambda_k(F)=\int F(\langle\omega,\eta\rangle)Z_k(\omega,\eta)\,d\sigma(\omega)/Z_k(\eta,\eta)`$
for every $`\eta`$ (`CliffordAnalysis.funkHeckeCoefficient_eq`). For every $`n`$, every continuous
$`F`$, every $`Y\in\mathcal H_k`$ and every $`\eta\in S^{n-1}`$,

```math
\int_{S^{n-1}}F(\langle\omega,\eta\rangle)\,Y(\omega)\,d\sigma(\omega)=\lambda_k(F)\,Y(\eta)
```

(`CliffordAnalysis.integral_comp_inner_mul_sphericalHarmonic`), and $`\lambda_k`$ is linear on
continuous functions (`CliffordAnalysis.funkHeckeCoefficient_add`,
`CliffordAnalysis.funkHeckeCoefficient_const_mul`). The projection
$`\omega\mapsto\int Z_k(\omega,\zeta)F(\langle\zeta,\eta\rangle)\,d\sigma(\zeta)`$ of
$`F(\langle\cdot,\eta\rangle)`$ onto $`\mathcal H_k`$ is invariant under the rotations fixing
$`\eta`$, and every such element of $`\mathcal H_k`$ is
$`Y(\eta)\,Z_k(\cdot,\eta)/Z_k(\eta,\eta)`$, for every $`n`$
(`CliffordAnalysis.eq_div_zonalKernel_mul_of_invariant`: for $`n\ge2`$ both are solutions of degree
at most $`k`$ of the zonal equation, for $`n=1`$ the harmonic is
$`\langle\omega,\eta\rangle^k`$ times its value at $`\eta`$). For a real polynomial $`F`$,
$`F(\langle\omega,\eta\rangle)=\sum_{k\le\deg F}\lambda_k(F)\,Z_k(\omega,\eta)`$
(`CliffordAnalysis.eval_inner_eq_sum_funkHeckeCoefficient_mul_zonalKernel`; with $`C_k^\mu`$ for
$`n\ge3`$, `CliffordAnalysis.eval_inner_eq_sum_funkHeckeCoefficient_mul_gegenbauerPolynomial`).
For $`n\ge3`$, $`\mu=\frac{n-2}2`$,
$`\lambda_k(F)=\int F(\langle\omega,\eta\rangle)\,C_k^\mu(\langle\omega,\eta\rangle)\,d\sigma(\omega)/C_k^\mu(1)`$
(`CliffordAnalysis.funkHeckeCoefficient_eq_integral_gegenbauerPolynomial`), and for $`n=2`$
$`\lambda_k(F)=\int F(\langle\omega,\eta\rangle)\,T_k(\langle\omega,\eta\rangle)\,d\sigma(\omega)`$
(`CliffordAnalysis.funkHeckeCoefficient_two_eq_integral_chebyshev`). The pushforward of
$`\sigma`$ under $`\omega\mapsto\langle\omega,\eta\rangle`$ is, on polynomials $`G`$,

```math
\int_{S^{n-1}}G(\langle\omega,\eta\rangle)\,d\sigma(\omega)=\sigma(S^{n-2})\int_{-1}^1G(t)\,(1-t^2)^{(n-3)/2}\,dt
```

for $`n\ge2`$ (`CliffordAnalysis.integral_eval_inner_eq_gegenbauerIntegral`, $`n\ge3`$;
`CliffordAnalysis.integral_eval_inner_two_eq_gegenbauerIntegral`, $`n=2`$, $`\sigma(S^0)=2`$):
both sides are linear in $`G`$ and agree on the basis $`C_k^\mu`$ ($`T_k`$ for $`n=2`$), where
they are $`\sigma(S^{n-1})`$ for $`k=0`$ and vanish for $`k\ge1`$, by the mean zero of the spherical
harmonic $`C_k^\mu(\langle\cdot,\eta\rangle)`$ and by the orthogonality of $`C_k^\mu`$ to
$`C_0^\mu=1`$. Hence, for a real polynomial $`F`$, the classical one-variable form

```math
\lambda_k(F)=\sigma(S^{n-2})\int_{-1}^1F(t)\,\frac{C_k^\mu(t)}{C_k^\mu(1)}\,(1-t^2)^{(n-3)/2}\,dt\quad(n\ge3),\qquad
\lambda_k(F)=2\int_{-1}^1\frac{F(t)\,T_k(t)}{\sqrt{1-t^2}}\,dt\quad(n=2)
```

(`CliffordAnalysis.funkHeckeCoefficient_eq_intervalIntegral`,
`CliffordAnalysis.funkHeckeCoefficient_two_eq_intervalIntegral`). The formula is classical.

`CliffordAnalysis/Spherical/FunkHeckeContinuous.lean` removes the polynomial hypothesis. For
$`n\ge2`$ and every $`G`$ continuous on $`[-1,1]`$ the pushforward formula holds
(`CliffordAnalysis.integral_comp_inner_eq_intervalIntegral`; on the circle
`CliffordAnalysis.integral_comp_inner_two_eq_intervalIntegral`), since
$`|\langle\omega,\eta\rangle|\le1`$, the weight is integrable and a polynomial within
$`\varepsilon`$ of $`G`$ on $`[-1,1]`$ (Weierstrass) moves each side by at most a fixed multiple of
$`\varepsilon`$. As an identity of measures on $`\mathbb R`$,

```math
\sigma\circ\bigl(\omega\mapsto\langle\omega,\eta\rangle\bigr)^{-1}=\sigma(S^{n-2})\,(1-t^2)^{(n-3)/2}\,\mathbf 1_{[-1,1]}(t)\,dt\qquad(n\ge2)
```

(`CliffordAnalysis.map_inner_eq_withDensity`; `CliffordAnalysis.map_inner_two_eq_withDensity`
with $`2(1-t^2)^{-1/2}`$ for $`n=2`$): both are finite measures with the same integrals of bounded
continuous functions. Hence the pushforward formula holds for every $`G`$ that is a.e. strongly
measurable on $`[-1,1]`$, the two sides being integrable together
(`CliffordAnalysis.integral_comp_inner_eq_intervalIntegral_of_aestronglyMeasurable`). The
Funk–Hecke formula needs $`F`$ continuous on $`[-1,1]`$ only, since $`\lambda_k(F)`$ depends only
on $`F|_{[-1,1]}`$ (`CliffordAnalysis.integral_comp_inner_mul_sphericalHarmonic_of_continuousOn`,
`CliffordAnalysis.funkHeckeCoefficient_congr_Icc`), and for every such $`F`$ the constants have the
one-variable form above (`CliffordAnalysis.funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn`,
$`n\ge3`$; `CliffordAnalysis.funkHeckeCoefficient_two_eq_intervalIntegral_of_continuousOn`,
$`n=2`$).

### Moments and the mean-value property

`CliffordAnalysis/Spherical/Moments.lean` integrates polynomials over the sphere. The **moments
of the sphere**: for a multi-index $`\alpha`$,

```math
\int_{S^{n-1}}\omega^\alpha\,d\sigma(\omega)=\frac{2\prod_i\Gamma\bigl(\frac{\alpha_i+1}2\bigr)}{\Gamma\bigl(\frac{|\alpha|+n}2\bigr)}
\quad\text{if every }\alpha_i\text{ is even},\qquad 0\text{ otherwise}
```

(`CliffordAnalysis.integral_unitSphere_prod_pow`, and for the monomials of `MvPolynomial`
`CliffordAnalysis.integral_scalarSphereRestrict_monomial`), for every $`n`$ — at $`n=0`$ the
sphere is empty and mathlib's $`\Gamma(0)=0`$. The Gaussian integral of $`x^\alpha`$ is computed
twice: by Fubini, as the product of the one-variable moments $`\int_{\mathbb R}t^ae^{-t^2/2}\,dt`$,
which vanish for odd $`a`$ and are $`2^{(a+1)/2}\Gamma(\frac{a+1}2)`$ for even $`a`$
(`CliffordAnalysis.integral_prod_pow_mul_gaussian`), and by polar coordinates, as
$`2^{(n+|\alpha|)/2-1}\Gamma(\frac{n+|\alpha|}2)`$ times the sphere integral. The classical
derivation uses $`e^{-|x|^2}`$; the library's $`e^{-|x|^2/2}`$ gives the same result, the powers of
$`2`$ cancelling.

The **mean-value property**: for a real harmonic polynomial $`h`$ and every $`r`$,

```math
\int_{S^{n-1}}h(r\omega)\,d\sigma(\omega)=\sigma(S^{n-1})\,h(0)
```

(`CliffordAnalysis.integral_eval_smul_of_scalarHarmonic`, at $`r=1`$
`CliffordAnalysis.integral_scalarSphereRestrict_of_scalarHarmonic`), with no hypothesis on
$`n`$: the homogeneous components of $`h`$ are harmonic, and those of positive degree are
$`L^2(\sigma)`$-orthogonal to the constant $`1`$, so have mean zero
(`CliffordAnalysis.integral_scalarSphereRestrict_eq_zero_of_mem_scalarHarmonicSubmodule`). The
coordinates of a harmonic Clifford polynomial are harmonic
(`CliffordAnalysis.cliffordPolynomialCoordinate_polynomialLaplacian`), so the same holds for
$`\mathrm{Cl}_{0,n}`$-valued harmonic polynomials and, monogenic polynomials being harmonic, for
monogenic ones (`CliffordAnalysis.sphereIntegral_realize_smul_of_polynomialHarmonic`,
`CliffordAnalysis.sphereIntegral_sphereRestrict_of_polynomialMonogenic`).

**Pizzetti's formula**: for every real polynomial $`p`$,

```math
\int_{S^{n-1}}p\,d\sigma=\sigma(S^{n-1})\sum_{j\ge0}\frac{\Delta^jp(0)}{2^jj!\,n(n+2)\cdots(n+2j-2)}
```

(`CliffordAnalysis.integral_scalarSphereRestrict_eq_sum`; the denominators are
`CliffordAnalysis.radialLaplacianIterateConstant_zero_zero`). For $`p`$ homogeneous of degree
$`d`$ (`CliffordAnalysis.integral_scalarSphereRestrict_of_isHomogeneous`) the Fischer decomposition
$`p=\sum_j|x|^{2j}H_j`$ restricts on the sphere to $`\sum_jH_j`$, whose mean is
$`\sigma(S^{n-1})H_{d/2}(0)`$ by the mean-value property, and $`\Delta^{d/2}p`$ is the constant of
Almansi's iteration times $`H_{d/2}`$.

### The mean-value property at any centre and over balls

`CliffordAnalysis/Spherical/MeanValue.lean` moves the centre. The translate $`h(x+c)`$ of a real
polynomial is the substitution $`X_i\mapsto X_i+c_i`$ (`CliffordAnalysis.scalarTranslate`), with
which partial derivatives, hence the Laplacian, commute
(`CliffordAnalysis.scalarLaplacian_scalarTranslate`); so for a harmonic $`h`$, every centre
$`c`$ and every radius $`r`$,

```math
\int_{S^{n-1}}h(c+r\omega)\,d\sigma(\omega)=\sigma(S^{n-1})\,h(c)
```

(`CliffordAnalysis.integral_eval_add_smul_of_scalarHarmonic`), and likewise for
$`\mathrm{Cl}_{0,n}`$-valued harmonic and monogenic polynomials
(`CliffordAnalysis.sphereIntegral_realize_add_smul_of_polynomialHarmonic`,
`CliffordAnalysis.sphereIntegral_realize_add_smul_of_polynomialMonogenic`), with no hypothesis on
$`n`$. For the Euclidean ball $`B(c,r)=\{x:|x-c|<r\}`$ (`CliffordAnalysis.euclideanBall`),
translation invariance of Lebesgue measure and polar integration cut off at radius $`r`$ give
$`\int_{B(c,r)}f=\int_0^r\rho^{n-1}\int_{S^{n-1}}f(c+\rho\omega)\,d\sigma(\omega)\,d\rho`$ for
continuous $`f`$ and $`n\ge1`$ (`CliffordAnalysis.setIntegral_euclideanBall`), hence
$`\mathrm{vol}\,B(c,r)=\sigma(S^{n-1})\,r^n/n`$ (`CliffordAnalysis.volume_real_euclideanBall`) and,
every sphere contributing $`\sigma(S^{n-1})h(c)`$,

```math
\int_{B(c,r)}h(x)\,dx=\mathrm{vol}\,B(c,r)\;h(c)
```

(`CliffordAnalysis.setIntegral_euclideanBall_eval_of_scalarHarmonic`), for Clifford-valued
harmonic and monogenic $`P`$ with the coordinatewise integral
(`CliffordAnalysis.cliffordIntegral_indicator_euclideanBall_of_polynomialHarmonic`,
`CliffordAnalysis.cliffordIntegral_indicator_euclideanBall_of_polynomialMonogenic`), for every
$`n`$ and $`r`$. In the form of [BDS82, 9.7, p. 54], for a monogenic polynomial $`P`$ and $`r>0`$,
$`P(c)=(r^nV_n)^{-1}\int_{B(c,r)}P`$ with $`V_n=\sigma(S^{n-1})/n`$ the volume of the unit ball
(`CliffordAnalysis.cliffordPolynomialRealize_eq_smul_cliffordIntegral_of_polynomialMonogenic`).

### The Dirichlet problem for harmonic polynomials

`CliffordAnalysis/Spherical/Dirichlet.lean` solves the Dirichlet problem on the unit ball for
polynomial boundary data. Let $`n\ge1`$. For every real polynomial $`p`$ there is exactly one
harmonic polynomial $`h`$ with $`h|_{S^{n-1}}=p|_{S^{n-1}}`$, and $`\deg h\le\deg p`$
(`CliffordAnalysis.existsUnique_scalarHarmonic_scalarSphereRestrict_eq`,
`CliffordAnalysis.exists_scalarHarmonic_scalarSphereRestrict_eq`); likewise for
$`\mathrm{Cl}_{0,n}`$-valued polynomials, the components of the solution vanishing above the
degree of the data (`CliffordAnalysis.existsUnique_polynomialHarmonic_sphereRestrict_eq`,
`CliffordAnalysis.exists_polynomialHarmonic_sphereRestrict_eq`). Equivalently, restriction to
the sphere is a linear isomorphism from the harmonic polynomials onto the restrictions of all
polynomials (`CliffordAnalysis.scalarHarmonicDirichletEquiv`,
`CliffordAnalysis.harmonicDirichletEquiv`), with inverse the solution operator
(`CliffordAnalysis.scalarDirichletSolution`, `CliffordAnalysis.dirichletSolution`).

Existence is the Fischer decomposition folded by $`|x|^2=1`$: each homogeneous component
$`P_d=\sum_j|x|^{2j}H_{d-2j}`$ restricts to $`\sum_jH_{d-2j}`$. Uniqueness uses the
orthogonality of the spherical harmonics of different degrees: the homogeneous components
$`H_k`$ of a harmonic $`H`$ are harmonic
(`CliffordAnalysis.cliffordHomogeneousComponent_mem_homogeneousHarmonicSubmodule`), so
$`H|_S=\sum_kH_k|_S`$ is an orthogonal expansion in $`L^2(\sigma)`$ and $`H_k|_S`$ is the
projection $`S(k)(H|_S)`$; restriction being injective on each homogeneous piece, the solution
is determined by its boundary values, and explicitly

```math
H=\sum_k\;\sum_{d-2j=k}H_{d-2j}(P_d),
```

the degree-$`k`$ component of $`H`$ being the sum of the degree-$`k`$ pieces of the harmonic
Fischer decompositions of the components of the data
(`CliffordAnalysis.cliffordHomogeneousComponent_eq_sphereHarmonicComponent`,
`CliffordAnalysis.dirichletSolution_eq_sum`). For $`n=0`$ the sphere is empty and uniqueness
fails (`CliffordAnalysis.not_injOn_scalarSphereRestrict_zero`); existence holds for every
$`n`$.

**Maximum principle**: for $`n\ge1`$ a real harmonic polynomial attains its maximum and its
minimum over the closed unit ball at points of $`S^{n-1}`$
(`CliffordAnalysis.exists_mem_unitSphere_isMaxOn_of_scalarHarmonic`,
`CliffordAnalysis.exists_mem_unitSphere_isMinOn_of_scalarHarmonic`). At a maximum $`x_0`$ the
mean value over the sphere of radius $`1-|x_0|`$ about $`x_0`$ is $`h(x_0)`$, so $`h\equiv h(x_0)`$
on that sphere, which touches $`S^{n-1}`$.

### The Laplace–Beltrami operator

In polar coordinates $`\Delta=\partial_r^2+\frac{n-1}r\partial_r+\frac1{r^2}\Delta_S`$
[DSS92, II.0.1.4, (0.15)]; on polynomials $`r\partial_r`$ is the Euler operator $`E`$ and
$`r^2\partial_r^2=E(E-1)`$, so `CliffordAnalysis/Spherical/LaplaceBeltrami.lean` defines, on
Clifford-valued and on real polynomials,

```math
\Delta_S=|x|^2\Delta-E(E+n-2),\qquad\text{i.e.}\qquad |x|^2\Delta=E(E+n-2)+\Delta_S
```

(`CliffordAnalysis.polynomialLaplaceBeltrami`, `CliffordAnalysis.scalarLaplaceBeltrami`,
`CliffordAnalysis.polynomialRadiusSquared_polynomialLaplacian`), the two agreeing along
$`p\mapsto1\otimes p`$ (`CliffordAnalysis.ofMvPolynomial_scalarLaplaceBeltrami`). On every
Clifford-valued polynomial it factors through the angular operator $`\Gamma=-XD-E`$:

```math
\Delta_S=((n-2)-\Gamma)\,\Gamma\qquad(\texttt{CliffordAnalysis.polynomialLaplaceBeltrami\_eq\_angular}),
```

[DSS92, II.0.1.4, (0.16)], $`\Delta_\xi=((m-1)-\Gamma_\xi)\Gamma_\xi`$ with $`m+1=n`$. The proof is
an operator identity, $`X^2D^2=E(E+n-2)+(n-2)\Gamma-\Gamma^2`$ for any linear maps satisfying
$`DX+XD=-2E-n`$, $`[E,X]=X`$ and $`[E,D]=-D`$
(`CliffordAnalysis.laplaceBeltrami_identity_of_relations`), not a check on eigenvectors. The same
relations make $`\Gamma`$ commute with $`|x|^2`$ and with $`E`$, so $`\Delta_S`$ does too and preserves
each homogeneous degree (`CliffordAnalysis.polynomialLaplaceBeltrami_polynomialRadiusSquared`,
`CliffordAnalysis.polynomialLaplaceBeltrami_mem_homogeneous`). For $`h`$ homogeneous harmonic of
degree $`k`$, $`\Delta_Sh=-k(k+n-2)\,h`$, and the same on $`|x|^{2j}h`$
(`CliffordAnalysis.polynomialLaplaceBeltrami_of_mem_homogeneousHarmonicSubmodule`,
`CliffordAnalysis.scalarLaplaceBeltrami_scalarRadiusSquared_pow_mul_of_harmonic`), so $`\Delta_S`$
is diagonal in the scalar Fischer decomposition, multiplying $`|x|^{2j}H_{d-2j}`$ by
$`-(d-2j)(d-2j+n-2)`$ (`CliffordAnalysis.scalarLaplaceBeltrami_scalarFischerAssembly`). On the
monogenic Fischer pieces the $`\Gamma`$-eigenvalues $`-k`$ and $`k+n-1`$ give
$`-k(k+n-2)`$ on $`X^{2j}M_k`$ and $`-(k+1)(k+n-1)`$ on $`X^{2j+1}M_k`$
(`CliffordAnalysis.polynomialLaplaceBeltrami_polynomialPositionPower_even`, `…_odd`): the map
$`\gamma\mapsto(n-2)-\gamma`$ exchanges the two $`\Gamma`$-eigenvalues of the harmonic piece
$`M_k\oplus XM_{k-1}`$, which $`\Delta_S`$ does not separate. The Euler operator commutes with every
linear change of variables and $`|x|^2`$ is $`O(n)`$-invariant, so $`\Delta_S`$ commutes with the
action of $`O(n)`$ (`CliffordAnalysis.scalarLaplaceBeltrami_scalarOrthogonalAction`). Restricted
to the sphere, the spherical harmonics are eigenfunctions [BDS82, 11.1.3]:

```math
(\Delta_Sh)|_{S^{n-1}}=-k(k+n-2)\,h|_{S^{n-1}},\qquad h\in\mathcal H_k
```

(`CliffordAnalysis.scalarSphereRestrict_scalarLaplaceBeltrami_of_harmonic`). No statement carries a
hypothesis on $`n`$.

`CliffordAnalysis/Spherical/LaplaceBeltramiSphere.lean` makes $`\Delta_S`$ an operator on the
sphere. The restriction of $`\Delta_Sp`$ to $`S^{n-1}`$ depends only on that of $`p`$, for real
and Clifford-valued polynomials and every $`n`$:

```math
p|_{S^{n-1}}=q|_{S^{n-1}}\ \Longrightarrow\ (\Delta_Sp)|_{S^{n-1}}=(\Delta_Sq)|_{S^{n-1}}
```

(`CliffordAnalysis.sphereRestrict_polynomialLaplaceBeltrami_eq_of_sphereRestrict_eq`,
`CliffordAnalysis.scalarSphereRestrict_scalarLaplaceBeltrami_eq_of_scalarSphereRestrict_eq`). The
proof writes each component of $`p`$ in its harmonic Fischer decomposition
$`p_d=\sum_j|x|^{2j}H_{d,j}`$; since $`\Delta_S`$ commutes with $`|x|^{2j}`$ and $`|x|^2=1`$ on the
sphere, $`(\Delta_Sp)|_{S^{n-1}}=(\Delta_SG)|_{S^{n-1}}`$ for the harmonic
$`G=\sum_{d,j}H_{d,j}`$, and $`G`$, which agrees with $`p`$ on the sphere, is fixed by
$`p|_{S^{n-1}}`$ through the uniqueness of the Dirichlet problem. So $`\Delta_S`$ descends to a
linear operator on the restrictions of polynomials (`CliffordAnalysis.sphereLaplaceBeltrami`,
`CliffordAnalysis.scalarSphereLaplaceBeltrami`), with $`\Delta_SY=-k(k+n-2)\,Y`$ for $`Y`$ the
restriction of a harmonic polynomial of degree $`k`$
(`CliffordAnalysis.sphereLaplaceBeltrami_rangeRestrict_of_mem_homogeneousHarmonicSubmodule`). For
$`n\ge1`$, $`p|_{S^{n-1}}=\sum_kY_k`$ and $`\Delta_S(p|_{S^{n-1}})=\sum_k-k(k+n-2)\,Y_k`$, with
$`Y_k`$ the restriction of the degree-$`k`$ component of the Dirichlet solution
(`CliffordAnalysis.sphereLaplaceBeltrami_rangeRestrict_eq_sum`), so the eigenspaces span
(`CliffordAnalysis.iSup_eigenspace_sphereLaplaceBeltrami`), and for $`n\ge2`$ the eigenspace of
$`-k(k+n-2)`$ is exactly the restricted $`\mathcal H_k`$
(`CliffordAnalysis.eigenspace_sphereLaplaceBeltrami`); for $`n=1`$ the eigenvalue $`0`$ carries
both $`\mathcal H_0`$ and $`\mathcal H_1`$. On Clifford-valued polynomials $`\Delta_S`$ commutes
with $`O(n)`$, coefficientwise from the real case
(`CliffordAnalysis.polynomialLaplaceBeltrami_orthogonalAction`), and on restricted polynomials
$`\Delta_S(F\circ A^{-1})=(\Delta_SF)\circ A^{-1}`$
(`CliffordAnalysis.sphereLaplaceBeltrami_comp_orthogonal`). It is symmetric and nonpositive for
the sphere pairing, $`\langle\Delta_Sf,g\rangle_\sigma=\langle f,\Delta_Sg\rangle_\sigma`$ and
$`\int[\overline{\Delta_Sf}\,f]_0\,d\sigma\le0`$
(`CliffordAnalysis.sphereInner_sphereLaplaceBeltrami`,
`CliffordAnalysis.sphereScalarInner_sphereLaplaceBeltrami_self_nonpos`), by the orthogonality of
harmonics of different degrees.

### The Clifford–Hermite polynomials

For $`P_k`$ homogeneous monogenic of degree $`k`$, [DSS92, III.1.2.3, (1.28)] defines the
Clifford–Hermite polynomials by $`H_s(P_k)=(-D_+)^sP_k`$ with $`D_+=D-x`$. Here
$`H_s(f)=(X-D)^sf`$ (`CliffordAnalysis.cliffordHermite`), so the recurrence $`H_{s+1}=(X-D)H_s`$ is the
definition, and

```math
H_{2p}(P_k)=\sum_{i=0}^{p}\binom pi\prod_{l=i}^{p-1}(2l+2k+n)\;X^{2i}P_k,
\qquad H_{2p+1,k}=X\,H_{2p,k+1}
```

(`CliffordAnalysis.cliffordHermite_eq_hermiteSum`, `Polynomial/CliffordHermite.lean`): a real polynomial in $`X`$ of degree and parity
$`s`$ with leading coefficient $`1`$, times $`P_k`$. Its Dirac derivative is
$`DH_{s+1}(P_k)=-C(s+1)\,H_s(P_k)`$ with $`C(t)=t`$ for even and $`t+2k+n-1`$ for odd $`t`$ [DSS92,
III.1.2.3, Remarks (2)–(3)] (`CliffordAnalysis.polynomialDirac_cliffordHermite_succ`), hence the
differential equation $`(D-X)DH_s=C(s)H_s`$ (Theorem 4). The coefficients are the Pochhammer
symbols $`2^{p-i}\binom pi(n/2+k+i)_{p-i}`$ (`CliffordAnalysis.hermiteCoeff_eq_ascPochhammer`), those
of $`2^p(n/2+k)_p\,{}_1F_1(-p;n/2+k;-x^2/2)`$.

They depend on $`n`$ and $`k`$ only through $`n+2k`$, which is the source's Corollary to Theorem 1
[DSS92, III.1.2.3, p. 305]: $`H_s(P_k)=h(X)P_k`$ in $`\mathbb R^n`$, where $`h`$ is the real polynomial
with $`H_s(1)=h(X)\cdot1`$ in $`\mathbb R^{n+2k}`$ (`CliffordAnalysis.hermiteRadial`,
`CliffordAnalysis.cliffordHermite_eq_aeval_hermiteRadial`,
`CliffordAnalysis.cliffordHermite_ofClifford_one`). The source derives it from Rodrigues'
formula; here it comes from the closed form.

**The source has a sign error there.** [DSS92, III.1.2.4, Theorem 2] writes $`(-2)^p`$ in place of
$`2^p`$, which contradicts its own definition and its statement that the leading coefficient is $`1`$
(p. 305): at $`p=1`$, $`k=0`$ it gives $`-x^2-n`$, while $`(x-\partial)^2\,1=x^2+n`$
(`CliffordAnalysis.Examples.cliffordHermite_two_polynomialOne`, `Examples/CliffordHermite.lean`). The closed form here is derived
from the definition, not transcribed (see [Errors found in the sources](#errors-found-in-the-sources)).

The source's exponential form holds on smooth functions: with the Gaussian
$`\gamma=e^{-|x|^2/2}`$ (the source's $`e^{x^2/2}`$, since $`x^2=-|x|^2`$), $`D(\gamma f)=\gamma(Df-xf)`$
wherever $`f`$ is differentiable (`CliffordAnalysis.smoothDirac_gaussian_smul`), and Rodrigues'
formula

```math
H_s(P)=e^{|x|^2/2}\,(-D)^s\bigl(e^{-|x|^2/2}P\bigr)
```

holds for every Clifford polynomial $`P`$, not only for the $`P_k`$ the source states it for
(`CliffordAnalysis.cliffordPolynomialRealize_cliffordHermite_eq_rodrigues`, `Smooth/Rodrigues.lean`,
[DSS92, III.1.2.3, Theorem 1]).

With the Gaussian inner product $`\langle f,g\rangle=\int\bar f g\,e^{-|x|^2/2}\,dx`$ of
[DSS92, III.1.2.1], Clifford-valued (`CliffordAnalysis.gaussianInner`), $`D_+=D-x`$ is adjoint to
$`D`$ on polynomials, $`\langle D_+P,Q\rangle=\langle P,DQ\rangle`$ [DSS92, III.1.2.2,
Proposition 1] (`CliffordAnalysis.hermiteInner_dirac_sub_position`), by one Gaussian integration
by parts per coordinate. Hence the **orthogonality** of [DSS92, III.1.2.3, Theorem 3]: for inner
spherical monogenics $`M_k`$, $`M_l`$,

```math
\langle H_s(M_k),H_t(M_l)\rangle=0\qquad\text{unless } s=t \text{ and } k=l
```

(`CliffordAnalysis.hermiteInner_cliffordHermite_eq_zero`), with no sphere integral: for
$`k\ne l`$, $`\langle xM_k,xM_l\rangle`$ is $`(2l+n)\langle M_k,M_l\rangle`$ by adjointness
and $`(2k+n)\langle M_k,M_l\rangle`$ by conjugate symmetry. The norms satisfy
$`\langle H_{s+1}M,H_{s+1}M\rangle=C(s+1)\langle H_sM,H_sM\rangle`$
(`CliffordAnalysis.hermiteInner_cliffordHermite_self`), and $`\langle1,1\rangle=(2\pi)^{n/2}`$
shows the pairing is a genuine integral (`CliffordAnalysis.hermiteInner_one_one`; all in
`Smooth/HermiteOrthogonality.lean`).

The **closed-form norms** [DSS92, III.1.2.3, Theorem 6] (`Spherical/HermiteNorm.lean`) follow by iterating the recursion and
reading $`\langle M,M\rangle`$ on the sphere,
$`\langle M,M\rangle=2^{a-1}\Gamma(a)\int_{S^{n-1}}\bar MM\,d\sigma`$ with $`a=k+n/2`$
(`CliffordAnalysis.hermiteInner_self_eq_smul_sphereInner`, through
`CliffordAnalysis.hermiteInner_eq_smul_sphereInner`). The constants $`C(u)`$ alternate between
$`2j`$ and $`2j+2k+n`$, so $`\prod_{u\le s}C(u)=2^s\lfloor s/2\rfloor!\,\Gamma(\lceil s/2\rceil+a)/\Gamma(a)`$
(`CliffordAnalysis.gamma_mul_prod_positionPowerDiracConstant`), the $`\Gamma(a)`$ cancels, and for
$`n\ge1`$ and $`M\in M^+(k)`$

```math
\langle H_s(M),H_s(M)\rangle=2^{s+a-1}\,\lfloor s/2\rfloor!\;\Gamma\bigl(\lceil s/2\rceil+a\bigr)\int_{S^{n-1}}\bar M\,M\,d\sigma
```

(`CliffordAnalysis.hermiteInner_cliffordHermite_self_eq_smul_sphereInner`; the parities separately
as `CliffordAnalysis.hermiteInner_cliffordHermite_two_mul_self` and
`CliffordAnalysis.hermiteInner_cliffordHermite_two_mul_add_one_self`). The scalar parts are the
same constant times $`\int_{S^{n-1}}[\bar MM]_0\,d\sigma`$, positive for $`M\ne0`$
(`CliffordAnalysis.cliffordScalarCoord_hermiteInner_cliffordHermite_self_pos`). For $`M=1`$,
$`\langle H_s(1),H_s(1)\rangle=2^s\lfloor s/2\rfloor!\,\Gamma(\lceil s/2\rceil+n/2)/\Gamma(n/2)\cdot(2\pi)^{n/2}`$
(`CliffordAnalysis.hermiteInner_cliffordHermite_one_self`), which is $`\sqrt{2\pi}`$ and
$`2\sqrt{2\pi}`$ for $`n=1`$, $`s=1,2`$, and $`8\pi`$ for $`n=2`$, $`s=2`$, the values of the integrals
done by hand (`Examples/HermiteNorm.lean`). The source's evaluation of $`\gamma_{0,m,k}`$ tacitly
takes $`\int_{S^{m-1}}\bar P_kP_k\,d\sigma`$ to be the area of the sphere; with that
normalization its constants are these ([Errors found in the sources](#errors-found-in-the-sources)).

### The Clifford–Gegenbauer polynomials

[DSS92, III.1.1.3–1.1.4] defines, for real $`\alpha`$,
$`D_\alpha f=(1+x^2)^{-\alpha}D\bigl((1+x^2)^{\alpha+1}f\bigr)=\bigl(-2(\alpha+1)x+(1+x^2)D\bigr)f`$ and
$`C^\alpha_s(P_k)=D_\alpha D_{\alpha+1}\cdots D_{\alpha+s-1}P_k`$. The library takes the second form
of $`D_\alpha`$ as the definition on Clifford polynomials, with $`x^2=-|x|^2`$ the square of the
position operator (`CliffordAnalysis.cliffordGegenbauerStep`, `CliffordAnalysis.cliffordGegenbauer`,
$`C^\alpha_{s+1}=D_\alpha C^{\alpha+1}_s`$). For $`M`$ homogeneous monogenic of degree $`k`$ and
$`N=n+2k`$ the closed form is

```math
C^\alpha_{2p}(M)=\sum_{i\le p}e_{\alpha,N}(p,i)\,x^{2i}M,\qquad
C^\alpha_{2p+1}(M)=\sum_{i\le p}o_{\alpha,N}(p,i)\,x^{2i+1}M,
```

$`e_{\alpha,N}(p,i)=2^{2p}(\alpha+p+1)_p\binom pi(\tfrac N2+i)_{p-i}(\alpha+p+\tfrac N2)_i`$ and
$`o_{\alpha,N}(p,i)=-2^{2p+1}(\alpha+p+1)_{p+1}\binom pi(\tfrac N2+1+i)_{p-i}(\alpha+p+1+\tfrac N2)_i`$
(`CliffordAnalysis.cliffordGegenbauer_eq_gegenbauerSum`,
`CliffordAnalysis.gegenbauerEvenCoeff_eq_ascPochhammer`,
`CliffordAnalysis.gegenbauerOddCoeff_eq_ascPochhammer`, `Polynomial/CliffordGegenbauer.lean`): by [DLMF, (18.5.7)],
$`C^\alpha_{2p}=2^{2p}p!(\alpha+p+1)_pP^{(N/2-1,\alpha)}_p(1+2x^2)`$ and
$`C^\alpha_{2p+1}=-2^{2p+1}p!(\alpha+p+1)_{p+1}\,x\,P^{(N/2,\alpha)}_p(1+2x^2)`$. The coefficients
depend on $`n`$ and $`k`$ only through $`N`$: $`C^\alpha_s(M)=g(x)M`$ with $`g`$ the polynomial of
$`C^\alpha_s(1)`$ in $`\mathbb R^{n+2k}`$, the source's dimension shift (1.10), (1.14)
(`CliffordAnalysis.cliffordGegenbauer_eq_aeval_gegenbauerRadial`,
`CliffordAnalysis.cliffordGegenbauer_ofClifford_one`). The Dirac derivative is
$`DC^\alpha_{s+1}(M)=K_\alpha(s+1)C^{\alpha+1}_s(M)`$, $`K_\alpha(t)=t(2\alpha+t+N)`$ for even $`t`$ and
$`(2\alpha+t+1)(t+N-1)`$ for odd $`t`$ [DSS92, III.1.1.4, (1.18), (1.22)]
(`CliffordAnalysis.polynomialDirac_cliffordGegenbauer_succ`), which gives the differential equation
$`D_\alpha DC^\alpha_s=K_\alpha(s)C^\alpha_s`$ (Theorem 4). The source's $`(-1)^p`$ in Theorem 5 is
wrong, and so is a sign in its recurrence on p. 288
([Errors found in the sources](#errors-found-in-the-sources)).

With $`\langle f,g\rangle_\alpha=\int_{B(1)}\bar fg\,(1-|x|^2)^\alpha\,dx`$, $`\alpha>-1`$, Clifford-valued
(`CliffordAnalysis.ballInner`, `CliffordAnalysis.gegenbauerInner`), the pairing of polynomials
homogeneous of degrees $`k`$, $`l`$ is
$`\tfrac12B\bigl(\tfrac{n+k+l}2,\alpha+1\bigr)\int_{S^{n-1}}\bar PQ\,d\sigma`$
(`CliffordAnalysis.gegenbauerInner_eq_smul_sphereInner`), and hence a $`\Gamma`$-multiple of their
Gaussian pairing. Through that, the source's Stokes argument for the adjointness
$`\langle D_\alpha P,Q\rangle_\alpha=\langle P,DQ\rangle_{\alpha+1}`$ [DSS92, III.1.1.3, Proposition 1]
becomes the Gaussian adjointness of the Clifford–Hermite section and two $`\Gamma`$-recurrences, for
all Clifford polynomials and with no divergence theorem
(`CliffordAnalysis.gegenbauerInner_cliffordGegenbauerStep`). Hence
$`\langle C^\alpha_s(P),Q\rangle_\alpha=\langle P,D^sQ\rangle_{\alpha+s}`$ and the **orthogonality**
[DSS92, III.1.1.4, Theorem 3]: for $`M_k`$, $`M_l`$ homogeneous monogenic and $`n\ge1`$,

```math
\int_{B(1)}\overline{C^\alpha_s(M_k)}\,C^\alpha_t(M_l)\,(1-|x|^2)^\alpha\,dx=0\qquad\text{unless } s=t \text{ and } k=l
```

(`CliffordAnalysis.gegenbauerInner_cliffordGegenbauer_eq_zero`, `Ball/CliffordGegenbauerOrthogonality.lean`). The **norms** [DSS92, III.1.1.5,
Theorem 2] are
$`\langle C^\alpha_sM,C^\alpha_sM\rangle_\alpha=\prod_{u<s}K_{\alpha+u}(s-u)\cdot\frac{\Gamma(N/2)\Gamma(\alpha+s+1)}{2\Gamma(N/2+\alpha+s+1)}\int_{S^{n-1}}\bar MM\,d\sigma`$
(`CliffordAnalysis.gegenbauerInner_cliffordGegenbauer_self_eq_smul_sphereInner`), in closed form

```math
\langle C^\alpha_{2p}M,C^\alpha_{2p}M\rangle_\alpha=\frac{2^{4p}\,p!\,\Gamma(\alpha+2p+1)^2\,\Gamma(\tfrac N2+p)}{2\,\Gamma(\alpha+p+1)\,\Gamma(\alpha+p+\tfrac N2)\,(\alpha+2p+\tfrac N2)}\int_{S^{n-1}}\bar MM\,d\sigma
```

and its odd analogue (`CliffordAnalysis.gegenbauerInner_cliffordGegenbauer_two_mul_self_eq_gamma`,
`CliffordAnalysis.gegenbauerInner_cliffordGegenbauer_two_mul_add_one_self_eq_gamma`), with positive
scalar parts for $`M\ne0`$. As for the Clifford–Hermite norms, the source's (1.26) sets the sphere
integral to the area of the sphere, here against its own normalization to $`1`$ on p. 290. Two
checks: $`\langle1,1\rangle_0`$ is mathlib's volume of the unit ball
(`CliffordAnalysis.integral_ballWeight_zero_eq_volume`), and on $`\mathbb R^1`$ the polar value of
$`\langle1,1\rangle_\alpha`$ is the one-variable $`\int_{-1}^1(1-t^2)^\alpha\,dt`$ of the Gegenbauer
norms (`CliffordAnalysis.Examples.gegenbauerInner_one_one_check`).

**Completeness** [DSS92, III.1.1.5, Theorem 1, p. 299]. On the closed unit ball as a compact type,
with the measure $`(1-|x|^2)^\alpha\,dx`$, finite for $`n\ge1`$, $`\alpha>-1`$
(`CliffordAnalysis.ballMeasure`, `CliffordAnalysis.isFiniteMeasure_ballMeasure`), the Hilbert space
$`L^2_\alpha=L^2(B(1);(1-|x|^2)^\alpha;\mathit{Cl}_{0,n})`$ takes Clifford-valued functions in the
Euclidean norm of their monomial coordinates, as on the sphere (`CliffordAnalysis.CliffordBallL2`); its
inner product on polynomials is $`[\langle P,Q\rangle_\alpha]_0`$
(`CliffordAnalysis.inner_ballRestrictL2`). Polynomials are dense in it, by Stone–Weierstrass on the
ball and the density of continuous functions (`CliffordAnalysis.denseRange_ballRestrictL2`). The
$`C^\alpha_s(M_k)`$ span all Clifford polynomials: the Fischer decomposition writes each as a sum of
$`x^sM_k`$, and the closed form is triangular in $`s`$ with leading coefficients
$`2^{2p}(\alpha+p+1)_p(\alpha+p+\tfrac N2)_p`$ and $`-2^{2p+1}(\alpha+p+1)_{p+1}(\alpha+p+1+\tfrac N2)_p`$,
nonzero for $`\alpha>-1`$ (`CliffordAnalysis.iSup_cliffordGegenbauerSubmodule_eq_top`). With the
orthogonality, for $`n\ge1`$ and $`\alpha>-1`$,

```math
L^2\bigl(B(1);(1-|x|^2)^\alpha;\mathit{Cl}_{0,n}\bigr)=\widehat{\bigoplus_{s,k}}\;C^\alpha_s(M_k),\qquad C^\alpha_s(M_k)=\{C^\alpha_s(M):M\in M_k\}
```

(`CliffordAnalysis.cliffordGegenbauerL2_isHilbertSum`, `Ball/CliffordGegenbauerCompleteness.lean`), with the expansion of every $`f`$ into its
projections and Parseval's identity (`CliffordAnalysis.hasSum_starProjection_cliffordGegenbauerL2`,
`CliffordAnalysis.hasSum_norm_sq_starProjection_cliffordGegenbauerL2`). The source reduces each
radial space to the completeness of Jacobi polynomials on $`[-1,1]`$; here the density of all
polynomials and the triangular closed form replace it.

### Axial functions and the smooth Fueter–Sce theorem

The polynomial Fueter–Sce and Sommen theorems are in
[The Fueter–Sce theorem](#the-fuetersce-theorem); this section proves them for smooth axial data.

**Axial functions.** The source's theorem is about
$`\alpha(x_0,r)+\omega\,\beta(x_0,r)`$, $`r=|x|`$, $`\omega=x/r`$, which is undefined on the axis.
`CliffordAnalysis/Axial/Basic.lean` writes the same functions as
$`F=a(x_0,|x|^2)+x\,b(x_0,|x|^2)`$ (`CliffordAnalysis.smoothAxial`), with real coefficients
$`a,b`$ of $`(x_0,s)`$, on $`\mathbb R\times\mathbb R^n`$ with the operators $`\partial_0`$, $`D`$ of each
slice, $`\partial_0\pm D`$ and $`\Delta_{n+1}=\partial_0^2+\Delta`$ (`CliffordAnalysis.smoothCKDirac`,
`CliffordAnalysis.smoothCKLaplacian`). $`F`$ is $`C^k`$ on all of $`\mathbb R^{n+1}`$, the axis included,
when $`a`$ and $`b`$ are (`CliffordAnalysis.contDiff_ckCoordinates_smoothAxial`), and off the axis it is
the source's form with $`\alpha=a(x_0,r^2)`$ even and $`\beta=r\,b(x_0,r^2)`$ odd in $`r`$
(`CliffordAnalysis.smoothAxial_apply_eq_omega`). With $`s=|x|^2`$ and $`C^1`$, respectively $`C^2`$,
coefficients,

```math
(\partial_0+D)F=(\partial_0a-n\,b-2s\,\partial_sb)+x\,(\partial_0b+2\,\partial_sa),
```

```math
\Delta_{n+1}F=(\partial_0^2a+2n\,\partial_sa+4s\,\partial_s^2a)+x\,(\partial_0^2b+(2n+4)\,\partial_sb+4s\,\partial_s^2b)
```

(`CliffordAnalysis.smoothCKDirac_smoothAxial`, `CliffordAnalysis.smoothCKLaplacian_smoothAxial`, and
`CliffordAnalysis.smoothCKConjugateDirac_smoothAxial` for $`\partial_0-D`$). If
$`\partial_0a=b+2s\,\partial_sb`$ and $`\partial_0b=-2\,\partial_sa`$, then $`\alpha+i\beta`$ satisfies the
Cauchy–Riemann equations (`CliffordAnalysis.axial_cauchyRiemann`) and
$`(\partial_0+D)F=-(n-1)\,b`$ (`CliffordAnalysis.smoothCKDirac_smoothAxial_of_cauchyRiemann`), the
analytic form of the first step of the polynomial proof. `CliffordAnalysis/Axial/Realization.lean` realizes CK
polynomials as functions of $`(x_0,x)`$ and checks both formulas against the index shifts on the
axial monomials, where $`x_0^ax^{2k}`$ and $`x_0^ax^{2k+1}`$ are the axial functions with coefficients
$`x_0^a(-s)^k`$ (`CliffordAnalysis.smoothCKDirac_ckRealize_ckAxialMonomial`,
`CliffordAnalysis.smoothCKLaplacian_ckRealize_ckAxialMonomial`).

**The analytic theorem.** For odd $`n=2m+1`$ and $`C^\infty`$ coefficients with
$`\partial_0a=b+2s\,\partial_sb`$ and $`\partial_0b=-2\,\partial_sa`$,

```math
(\partial_0+D)\,\Delta_{n+1}^m F=0,\qquad \Delta_{n+1}^m F=4^m\,m!\,\bigl(\partial_s^ma+x\,\partial_s^mb\bigr)
```

on all of $`\mathbb R^{n+1}`$, the axis included
(`CliffordAnalysis.smoothCKDirac_smoothCKLaplacian_iterate_smoothAxial`,
`CliffordAnalysis.smoothCKLaplacian_iterate_smoothAxial_odd`, `CliffordAnalysis/Axial/FueterSce.lean`)
— [DDG23, (1.2), p. 2, and Theorem 3.2, p. 8] on $`\mathbb R^{n+1}`$ for $`f`$ given through $`a`$ and
$`b`$; with $`\ell=(1/r)\,\partial_r=2\,\partial_s`$ the closed form is
$`2^mm!\,(\ell^m\alpha+\omega\,r\,\ell^m(\beta/r))`$. Sce's recursion runs on the coefficient pair. On
axial functions $`\Delta_{n+1}`$ acts through the radial Laplacians
$`L_\nu=\partial_0^2+2\nu\,\partial_s+4s\,\partial_s^2`$, as $`L_n`$ on $`a`$ and $`L_{n+2}`$ on $`b`$
(`CliffordAnalysis.smoothCKLaplacian_smoothAxial_eq_axialRadialLaplacian`). Under the axial
Cauchy–Riemann system of weight $`c`$, $`\partial_0a=c\,b+2s\,\partial_sb`$, $`\partial_0b=-2\,\partial_sa`$
(`CliffordAnalysis.AxialCauchyRiemann`), both are first order,
$`L_\nu a=2(\nu-c)\,\partial_sa`$ and $`L_\nu b=2(\nu-c-2)\,\partial_sb`$
(`CliffordAnalysis.axialRadialLaplacian_fst_of_axialCauchyRiemann`,
`CliffordAnalysis.axialRadialLaplacian_snd_of_axialCauchyRiemann`); $`\partial_s`$ raises the weight by
two (`CliffordAnalysis.AxialCauchyRiemann.radialShift`, Clairaut on $`\mathbb R^2`$); and
$`(\partial_0+D)F=(c-n)\,b`$, so weight $`n`$ is monogenicity
(`CliffordAnalysis.smoothCKDirac_smoothAxial_of_axialCauchyRiemann`). Holomorphic is weight $`1`$,
and $`m`$ steps reach weight $`n`$. The polynomial route's step $`L_n^m b=0`$, i.e.
$`\Delta_{n+1}^m\,b(x_0,|x|^2)=0`$ for $`m\ge1`$, holds as well
(`CliffordAnalysis.smoothCKLaplacian_iterate_smoothAxial_scalar`).

**Sommen's generalization for smooth axial functions.** For $`Q`$ smooth monogenic with Euler
eigenvalue $`\lambda`$, $`\partial_0`$ and $`D`$ act on $`(a+x\,b)\,Q`$ as on axial functions in
dimension $`n+2\lambda`$:
$`D\bigl((a+x\,b)Q\bigr)=\bigl((-(n+2\lambda)b-2s\,\partial_sb)+x\,2\partial_sa\bigr)Q`$, since
$`e_jx=-2x_j-x\,e_j`$, $`DQ=0`$ and $`\sum_jx_j\partial_jQ=\lambda Q`$
(`CliffordAnalysis.smoothCKSpatialDirac_smoothAxialMul`); so
$`\Delta_{n+1}\bigl((a+x\,b)Q\bigr)=(L_{n+2\lambda}a+x\,L_{n+2\lambda+2}b)\,Q`$
(`CliffordAnalysis.smoothCKLaplacian_smoothAxialMul`) and weight $`n+2\lambda`$ is monogenicity of
$`(a+x\,b)Q`$ (`CliffordAnalysis.smoothCKDirac_smoothAxialMul_of_axialCauchyRiemann`). For odd
$`n=2m+1`$, $`P_k`$ homogeneous monogenic of degree $`k`$ and holomorphic coefficients as above,
Sce's recursion at index $`n+2k`$ for $`k+m`$ steps gives

```math
(\partial_0+D)\,\Delta_{n+1}^{k+m}\bigl[(a+x\,b)P_k\bigr]=0,\qquad \Delta_{n+1}^{k+m}\bigl[(a+x\,b)P_k\bigr]=4^{k+m}(k+m)!\,\bigl(\partial_s^{k+m}a+x\,\partial_s^{k+m}b\bigr)P_k
```

on all of $`\mathbb R^{n+1}`$
(`CliffordAnalysis.smoothCKDirac_smoothCKLaplacian_iterate_smoothAxialMul_polynomial`,
`CliffordAnalysis.smoothCKLaplacian_iterate_smoothAxialMul_odd`,
`CliffordAnalysis/Axial/Sommen.lean`) — [Som00, Theorem 1, p. 900] for $`f`$ given through
$`a`$ and $`b`$, by the route of its §3, p. 901. At $`k=0`$ it is the theorem above.

**On axially symmetric open sets.** For an open set $`U`$ of the $`(x_0,s)`$-plane and
$`\Omega=\{(x_0,x):(x_0,|x|^2)\in U\}`$ (`CliffordAnalysis.axialDomain`), both theorems hold on
$`\Omega`$ for $`a`$, $`b`$ smooth on $`U`$ with the Cauchy–Riemann equations on $`U`$ only
(`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial`,
`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial`,
with the closed forms on $`\Omega`$, `CliffordAnalysis/Axial/FueterSceLocal.lean`) — [DDG23,
Theorem 3.2, p. 8] on its axially symmetric domains, which are of this form. Monogenic on
$`\Omega`$ is `CliffordAnalysis.SmoothCKMonogenicOnNhd`, `Smooth/Local.lean`'s pointwise notion
for $`\partial_0+D`$: smooth at, and annihilated at, every point of $`\Omega`$. The CK operators and
the coefficient derivatives only see germs, a smooth cut-off extends the coefficients near each
point of $`U`$, and the recursion is rerun on $`U`$ with Clairaut at each point.

**On rotation-invariant open sets.** For $`n\ge1`$ a set $`\Omega\subseteq\mathbb R\times\mathbb R^n`$
is invariant under $`(x_0,x)\mapsto(x_0,Ax)`$ for all $`A\in O(n)`$ if and only if membership of
$`(x_0,x)`$ depends only on $`x_0`$ and $`|x|`$ — $`O(n)`$ is transitive on each sphere, by the
reflection in $`(x-y)^\perp`$ (`CliffordAnalysis.orthogonalInvariant_iff_axiallySymmetric`,
`CliffordAnalysis/Axial/Domain.lean`) — and then
$`\Omega=\{(x_0,x):(x_0,|x|^2)\in U\}`$ for the profile $`U=\{(u,s):(u,\sqrt s\,e_1)\in\Omega\}`$,
open when $`\Omega`$ is (`CliffordAnalysis.axialDomain_axialProfile`,
`CliffordAnalysis.isOpen_axialProfile`). So the open sets above are exactly the open
$`O(n)`$-invariant ones (`CliffordAnalysis.exists_isOpen_axialDomain_eq_iff`, every $`n`$; at
$`n=0`$ every set is of this form), and both theorems hold on every open $`O(n)`$-invariant
$`\Omega`$ for $`a`$, $`b`$ given on its profile
(`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial_of_invariant`,
`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial_of_invariant`).
For $`n\ne1`$ the rotations suffice: $`SO(n)`$ is transitive on each sphere, the reflection above
being followed, when needed, by a second reflection in a hyperplane through the target, which
exists for $`n\ge2`$ (`CliffordAnalysis.specialOrthogonalInvariant_iff_axiallySymmetric`,
`CliffordAnalysis.exists_isOpen_axialDomain_eq_iff_specialOrthogonal`,
`CliffordAnalysis/Axial/SpecialOrthogonal.lean`). For $`n=1`$, $`SO(1)=\{1\}`$ and the open
half-space $`\{(x_0,x):x>0\}`$ is $`SO(1)`$-invariant but not axially symmetric
(`CliffordAnalysis.exists_specialOrthogonalInvariant_not_axiallySymmetric`).

**The polynomial theorems from the smooth ones.** The realization of a CK polynomial $`f`$ on
$`\mathbb R\times\mathbb R^n`$ is $`C^\infty`$ (`CliffordAnalysis.ckRealize_ckSmooth`), and the smooth
operators of the realization are the realizations of the polynomial ones:

```math
\partial_0 f^\sharp=(\partial_0f)^\sharp,\quad D f^\sharp=(Df)^\sharp,\quad (\partial_0\pm D)f^\sharp=\bigl((\partial_0\pm D)f\bigr)^\sharp,\quad \Delta_{n+1}f^\sharp=(\Delta_{n+1}f)^\sharp
```

for every $`f`$ (`CliffordAnalysis.smoothCKTimeDerivative_ckRealize`,
`CliffordAnalysis.smoothCKSpatialDirac_ckRealize`, `CliffordAnalysis.smoothCKDirac_ckRealize`,
`CliffordAnalysis.smoothCKConjugateDirac_ckRealize`, `CliffordAnalysis.smoothCKLaplacian_ckRealize`,
`CliffordAnalysis/Axial/RealizationIntertwining.lean`): the $`e_S`$-coordinate of $`f^\sharp`$ is the
evaluation of a real polynomial in $`n+1`$ variables, differentiated along coordinate lines by
`MvPolynomial.pderiv`. The realization is injective, a polynomial vanishing on
$`\mathbb R^{n+1}`$ being zero (`CliffordAnalysis.ckRealize_injective`), so $`f^\sharp`$ is smooth
monogenic if and only if $`f`$ is CK-monogenic
(`CliffordAnalysis.ckSmooth_and_smoothCKDirac_ckRealize_eq_zero_iff`). Since
$`(x_0+x)^{k+1}=(x_0+x)(x_0+x)^k`$ and $`x^2=-|x|^2`$, $`(x_0+x)^k`$ realizes to the axial function
with polynomial coefficients $`a_{k+1}=x_0a_k-s\,b_k`$, $`b_{k+1}=a_k+x_0b_k`$, $`(a_0,b_0)=(1,0)`$
(`CliffordAnalysis.ckRealize_ckPosition_pow`), which satisfy the Cauchy–Riemann equations above
(`CliffordAnalysis.paravectorPowAxial_cauchyRiemann`). Realizing and applying the smooth theorems
proves the polynomial Fueter–Sce and Sommen theorems a second time, without Sce's recursion on
coefficient arrays (`CliffordAnalysis.ckDirac_ckLaplacian_iterate_ckPosition_pow_of_smooth`,
`CliffordAnalysis.ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_of_smooth`), and the
smooth closed forms are the realizations of the two polynomials
(`CliffordAnalysis.ckRealize_ckLaplacian_iterate_ckPosition_pow`,
`CliffordAnalysis.ckRealize_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift`).

### Clifford-valued distributions

The `CliffordAnalysis/Distribution/` layer extends the smooth theory to distributions. It is
built directly on mathlib's `Mathlib/Analysis/Distribution/`, so the test-function space and its
LF topology are mathlib's rather than this project's.

Clifford-valued distributions are distributions valued in the *coordinate* space
`Finset (Fin n) → ℝ`, the same finite real model the smooth layer uses:

```text
CliffordDistribution n := 𝓓'(⊤, EuclideanCliffordCoordinates n)
```

This keeps the project's design rule intact — **no norm is installed on the Clifford algebra** —
because mathlib's distributions are already vector-valued over a real locally convex space and
require no norm on the codomain. A smooth Clifford-valued function induces a distribution through
`CliffordAnalysis.cliffordOfFun`, and this assignment is injective.

The distributional Dirac operator is assembled from mathlib's combinators,

```math
D_{\mathrm{distr}}=\sum_i \mathrm{map}(e_i\,\cdot)\circ\partial_{\varepsilon_i},
```

and the theorem that justifies calling it a Dirac operator is
`CliffordAnalysis.distributionalDirac_cliffordOfFun`:

```math
D_{\mathrm{distr}}(T_f)=T_{D_{\mathrm{smooth}}f}
\qquad\text{for every smooth } f,
```

so the distributional operator extends the classical one rather than merely resembling it.
Consequently `CliffordAnalysis.smoothMonogenic_iff_distributionalMonogenic`: a smooth function is
monogenic exactly when the distribution it induces is.

The right Dirac operator $`\sum_i\partial_{\varepsilon_i}(\cdot)\,e_i`$ is assembled the same way,
with right multiplication, and extends `smoothRightDirac`
(`CliffordAnalysis.distributionalRightDirac_cliffordOfFun`, `Distribution/RightDirac.lean`).

**The fundamental solution.** `CliffordAnalysis.fundamentalSolution n` is the Cauchy kernel of
[DSS92, II.0.2.2, p. 146] with its constant, $`E(x)=\bar x/(A_n|x|^n)=-x/(\sigma(S^{n-1})|x|^n)`$,
$`\sigma(S^{n-1})=2\pi^{n/2}/\Gamma(n/2)`$. Its coordinates are locally integrable, for every $`n`$
(`CliffordAnalysis.locallyIntegrable_cliffordCoordinates_cauchyKernel`, property (3)), so
`cliffordOfFun` is the honest distribution $`\varphi\mapsto\int\varphi E`$ and not the zero
fallback, and for $`n\ge1`$

```math
D_{\mathrm{distr}}(T_E)=\delta,\qquad D^{r}_{\mathrm{distr}}(T_E)=\delta,
\qquad\text{i.e. }\ \langle DE,\varphi\rangle=\varphi(0)\cdot1\ \text{for every test function }\varphi
```

(`CliffordAnalysis.distributionalDirac_cliffordOfFun_fundamentalSolution`,
`CliffordAnalysis.distributionalRightDirac_cliffordOfFun_fundamentalSolution`, property (4)),
with $`\delta`$ = `CliffordAnalysis.cliffordDelta n`, mathlib's `Distribution.delta 0` times $`1`$.
Unnormalized, $`D(x/|x|^n)=-\sigma(S^{n-1})\,\delta`$ for every $`n`$, both sides $`0`$ at
$`n=0`$ (`CliffordAnalysis.distributionalDirac_cliffordOfFun_cauchyKernel`). The proof cuts out no
ball and uses no divergence theorem: $`E_\varepsilon=x/(|x|^2+\varepsilon^2)^{n/2}`$ is smooth,
$`DE_\varepsilon=-n\varepsilon^2(|x|^2+\varepsilon^2)^{-n/2-1}`$ is an approximate identity of mass
$`-\sigma(S^{n-1})`$ (a one-variable integral in polar coordinates), and $`E_\varepsilon\to E`$ in
$`\mathcal D'`$ by dominated convergence.

The layer works on the whole of $`\mathbb R^n`$; the agreement theorem is stated for smooth
functions, and the Cauchy kernel enters through its local integrability.

## Source layout

```text
CliffordAnalysis/
├── Algebra/
│   ├── Frame.lean
│   └── InternalDirectSum.lean
├── Analysis/
│   └── Auxiliary.lean             Clifford-free lemmas: Stone–Weierstrass in coordinates, Hilbert sums
├── Gegenbauer/
│   ├── Basic.lean                 C_k^μ on the line: recurrence, explicit sum, derivative, ODE
│   ├── Orthogonality.lean         C_k^μ orthogonal on [−1, 1]; closed-form norms
│   ├── Completeness.lean          C_k^μ/√h_k a Hilbert basis of L²; C_k^{1/2} = Legendre
│   └── Rodrigues.lean             Rodrigues' formula; Legendre, Chebyshev; [BDS82, 11.1.2]
├── Euclidean/
│   ├── Frame.lean
│   ├── Basis.lean
│   ├── Dirac.lean
│   ├── DiracSquare.lean
│   └── MonomialProduct.lean       e_S e_T = ±e_{S △ T}
├── Operators/
│   ├── Dirac.lean
│   ├── DiracSquare.lean
│   └── Monogenic.lean             abstract: D f = 0 implies Δ f = 0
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
│   ├── Angular.lean
│   ├── AngularSpectrum.lean
│   ├── MonogenicCriterion.lean
│   ├── LinearSubstitution.lean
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
│   ├── HarmonicDimension.lean
│   ├── RightModule.lean
│   ├── RightDirac.lean
│   ├── RightFischerDirectSum.lean
│   ├── TwoSided.lean
│   ├── FischerInner.lean
│   ├── FischerRadialOrthogonal.lean
│   ├── FischerRadialDirectSum.lean
│   ├── FischerScalarPart.lean     [⟨f,f⟩]₀ = ∑_S ⟨f_S,f_S⟩, positive definite
│   ├── HarmonicScalarPart.lean    harmonic ⇒ scalar part of a monogenic, for n ≠ 1 (no source)
│   ├── MonomialBasis.lean
│   ├── HomogeneousBasis.lean
│   ├── HomogeneousDimension.lean
│   ├── MonogenicDimension.lean
│   └── DegreeOneBasis.lean
├── CK/
│   ├── Polynomial.lean
│   ├── Dirac.lean
│   ├── ConjugateDirac.lean
│   ├── HarmonicScalarPart.lean    every harmonic polynomial is the scalar part of a CK-monogenic one
│   ├── ConjugatePotential.lean    conjugate harmonics and the generalized Cauchy–Riemann system
│   ├── RieszSystem.lean           monogenic paravectors = Riesz system; D̄ : H(k+1) ≅ paravector M⁺(k)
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
│   ├── Algebra.lean
│   ├── RepeatedProduct.lean
│   ├── Symmetrized.lean
│   ├── SymmetrizedGeneral.lean
│   ├── RightModule.lean
│   ├── RightEquivalence.lean
│   ├── FueterExpansion.lean
│   ├── FueterRightBasis.lean
│   ├── FueterClassical.lean
│   ├── GeneratingFunction.lean
│   ├── PlaneWave.lean             the directional Fueter powers span the CK-monogenics [Som88]
│   ├── PositionPowerExtension.lean   CK(x^s P_k) in series form; ⨁_s CK(x^s M_{d−s})
│   ├── Gegenbauer.lean            CK(x^s P_k) through Gegenbauer polynomials
│   ├── GegenbauerClassical.lean   its explicit sum is the C_s^μ of Gegenbauer/Basic.lean
│   ├── FueterSce.lean             Δ^m (x₀ + x)^k is monogenic for n = 2m + 1
│   ├── Sommen.lean                Δ^{k+m} [(x₀ + x)^j P_k] is monogenic for n = 2m + 1
│   ├── ConjugateHarmonic.lean     paravector-valued conjugate harmonics; D is onto
│   └── Polarization/                    the second and third proofs of DS(l)=0; nothing depends on it
│       ├── NoncommutativePowerSum.lean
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
│   └── CliffordGegenbauer.lean
├── Scalar/
│   ├── Fischer.lean
│   ├── FischerDirectSum.lean
│   ├── FischerInner.lean
│   ├── FischerOrthogonal.lean
│   ├── FischerOperator.lean
│   ├── FischerTheorem.lean
│   ├── HarmonicDimension.lean
│   ├── HarmonicBasis.lean
│   ├── Almansi.lean
│   └── LaplacianSurjective.lean   Δ is onto on real polynomials, n ≥ 1
├── Distribution/
│   ├── Basic.lean
│   ├── Dirac.lean
│   ├── RightDirac.lean
│   └── FundamentalSolution.lean   E = −x/(σ(S^{n−1})|x|ⁿ) is locally integrable; DE = ED = δ, n ≥ 1
├── Smooth/
│   ├── Basic.lean
│   ├── Derivative.lean
│   ├── PolynomialRealization.lean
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
│   ├── Inversion.lean
│   ├── SphereReflection.lean
│   ├── Rodrigues.lean             D(e^{−|x|²/2} f) = e^{−|x|²/2}(D − x) f; Rodrigues' formula
│   ├── HermiteOrthogonality.lean  Gaussian inner product, ⟨D₊f, g⟩ = ⟨f, Dg⟩, orthogonality of H_s(M_k)
│   ├── Euler.lean                 E, DX + XD = −2E − n, [E,D] = −D, Euler's identity, Γ
│   ├── ScaleInvariantHarmonic.lean  scale-invariant harmonic on E ∖ {0} is constant (dim ≥ 2)
│   └── ScalarHarmonic.lean        scalarLaplacian = mathlib's Laplacian; harmonic polynomials are harmonic
├── Spherical/
│   ├── Restriction.lean
│   ├── Harmonics.lean
│   ├── HomogeneousMonogenic.lean  homogeneous monogenic of degree k on ℝⁿ ∖ {0} is in M⁺(k)
│   ├── OuterMonogenic.lean        M⁻(k) = I* M⁺(k) for n ≥ 2; dim M⁻(k)
│   ├── Polar.lean                 surface measure of S^{n−1}, its area; polar integration on ℝⁿ
│   ├── SphereIntegral.lean        Clifford-valued ∫ dσ, the L²(σ) pairings, Gaussian-to-sphere bridge
│   ├── RadialIntegrability.lean   radial integrability on balls; |x|^s locally integrable, s > −n
│   ├── Completeness.lean          spherical harmonics and monogenics dense in C(S^{n−1}) and L²(σ)
│   ├── Orthogonality.lean         L²(S^{n−1})-orthogonality of spherical monogenics and harmonics
│   ├── LaplaceBeltrami.lean       Δ_S = |x|²Δ − E(E + n − 2) = ((n − 2) − Γ)Γ; −k(k + n − 2) on H_k
│   ├── LaplaceBeltramiSphere.lean Δ_S on restricted polynomials: eigenspaces H_k|_S, symmetric
│   ├── Rotation.lean              σ rotation invariant; O(n) on H_k and L²(σ); Spin on M_k, unitary
│   ├── HilbertSum.lean            Parseval; L²(S^{n−1}; Cl_{0,n}) = ⨁̂ (M_k ⊕ ω M_{k−1}); I* on S^{n−1}
│   ├── Zonal.lean                 zonal harmonics Z_k(ω, η); the addition theorem with C_k^{(n−2)/2}
│   ├── Moments.lean               ∫ ω^α dσ; mean-value property on S^{n−1}; Pizzetti's formula
│   ├── MeanValue.lean             mean-value property at any centre and over Euclidean balls
│   ├── ZonalCircle.lean           n = 2: the zonal harmonic T_k(⟨ω, ξ⟩) and its uniqueness
│   ├── Dirichlet.lean             the Dirichlet problem for harmonic polynomials; maximum principle
│   ├── FunkHecke.lean             the Funk–Hecke formula; the pushforward of σ under ω ↦ ⟨ω, η⟩
│   ├── FunkHeckeContinuous.lean   that pushforward as a measure; one-variable λ_k(F) for continuous F
│   ├── HilbertSumActions.lean     Spin, O(n) unitary on L²(σ; Cl_{0,n}); Clifford Parseval; P(k) via Γ
│   ├── OmegaMultiplication.lean   Ω f = ω f unitary on L²(σ; Cl_{0,n}), Ω² = −1; Q(k) = −Ω P(k) Ω
│   ├── HermiteNorm.lean           ⟨H_s M, H_s M⟩ = 2^{s+a−1} ⌊s/2⌋! Γ(⌈s/2⌉+a) ∫ M̄M dσ, a = k + n/2
│   └── Kelvin.lean                Δ(|x|^a h); Kelvin transform, Δ(K u) = |x|⁻⁴ K(Δu); outer harmonics
├── Ball/
│   ├── CliffordGegenbauerOrthogonality.lean  ball pairing (1 − |x|²)^α; D_α adjoint to D; orthogonality, norms
│   └── CliffordGegenbauerCompleteness.lean  L²(B(1); (1 − |x|²)^α; Cl_{0,n}) = ⨁̂ C^α_s(M_k)
└── Axial/
    ├── Basic.lean                 a(x₀, |x|²) + x b(x₀, |x|²): smooth on ℝ^{n+1}; ∂₀ ± D, Δ_{n+1} on it
    ├── FueterSce.lean             Fueter–Sce for smooth axial functions: Δ^m F monogenic, n = 2m + 1
    ├── Sommen.lean                Sommen for smooth axial functions: Δ^{k+m} [F P_k] monogenic
    ├── FueterSceLocal.lean        both on axially symmetric open sets {(x₀, |x|²) ∈ U}
    ├── Domain.lean                these are the open O(n)-invariant sets; both theorems there
    ├── SpecialOrthogonal.lean     SO(n)-invariant = axially symmetric for n ≠ 1; not for n = 1
    ├── Realization.lean           smooth ∂₀ + D and Δ_{n+1} agree with the index shifts on x₀ᵃ xᵇ
    └── RealizationIntertwining.lean   the realization intertwines the CK operators; Fueter–Sce again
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
`CliffordAnalysis/CK/Polarization/`, five prove a combinatorial cancellation which, on its own,
is not identified with the Dirac image and so is *not* a proof of monogenicity; the identification
is `CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum_eq_ckFueterPairContextsSum`, and
`ckDirac_ckFueterSymmetrizedSum_of_context` derives monogenicity from the
context-swap cancellation alone — independently of
`ckDirac_ckFueterSymmetrizedSum_of_polarization` and of
`ckDirac_ckFueterSymmetrizedSum`. The independence is structural: neither module holding those
two proofs is among the imports of `CK/Polarization/DiracExpansion.lean`, so it cannot appeal to
them. There are three independent routes. Note that the bridge lemma
`ckFueterPairContexts_concat_perm` is a permutation of context lists, and an equality of them only
for words of length at most two. Every module is reviewed row by row against the classical statements, headline results
included.

**The literature labels are pinned.** The thirteen sources listed under "Mathematical
references" have been read where the library's statements live. The statements each source covers are listed, with theorem, equation and page numbers and the level of every pin,
in the reference key under "Mathematical references". Every other label means "this
is the standard statement, attributed by convention". The Lean definitions and proofs are
independent formalizations.

**What machine-checking does and does not establish.** A green `lake build` proves every
theorem follows from the definitions *in this repository*. It does not prove that a definition
means what its classical name suggests — that is what the statement-by-statement review
checks, and it is not something Lean can close. Two consequences:

- **`CKPolynomial n` takes values in $`\mathrm{Cl}_{0,n}`$**, so "CK-monogenic" means
  $`(\partial_0+\sum_{i=1}^ne_i\partial_i)f=0`$ for $`\mathrm{Cl}_{0,n}`$-valued $`f`$ on
  $`\mathbb R^{n+1}`$ — the sources' Cauchy–Riemann operator with $`e_0`$ read as the identity — and
  *not* monogenicity for the Dirac operator of $`\mathbb R^{n+1}`$ with values in
  $`\mathrm{Cl}_{0,n+1}`$.
- **The CK dimension formula is boundary-data dimension transported across CK**, not the
  classical spherical-monogenic formula. The number is right for this library's conventions and
  would be misread under the conventions a reader may silently supply.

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

The coefficient model is **Clifford-algebra-valued polynomials/functions**, acted on by the
$`\mathrm{Spin}`$ action $`L(s)`$ and by $`O(n)`$ through orthogonal changes of variables. Within it
the library covers four levels, each stated in full under [Main results](#main-results):

- **Polynomials.** The explicit `D,X,E,Δ,|x|²` operator algebra (proved alongside the rest, with
  three consumers); the Fischer decompositions, orthogonal for the Fischer inner product and for a
  genuine real inner product, the scalar part of the Clifford-valued form
  (`CliffordAnalysis/Polynomial/FischerScalarPart.lean`), and their consequences — Almansi's theorem,
  Fischer's theorem for a homogeneous $`p`$, the surjectivity of $`D`$; the finite CK extension with
  its uniqueness, the boundary/monogenic equivalences, the explicit CK/Fueter bases, their dimension
  formula and the transported CK/Fueter algebra; and on the CK side Fueter–Sce for $`(x_0+x)^k`$ in
  odd dimension, with Sommen's generalization, and conjugate harmonics.
- **Smooth functions** on $`\mathbb R^n`$, globally and on open sets, with the analytic bridge to
  mathlib — coordinate derivatives as Fréchet derivatives, $`D^2=-\Delta`$ against
  `InnerProductSpace.laplacian` — the Cauchy kernel, the inversion and the Kelvin transform; and the
  axial functions on $`\mathbb R^{n+1}`$, for which Fueter–Sce and Sommen's generalization hold on all
  of $`\mathbb R^{n+1}`$ and on axially symmetric open sets, and through whose realization the smooth
  theorems give the polynomial ones.
- **The sphere and the ball.** Spherical monogenics and harmonics, inner and outer, with their
  dimensions; the surface measure and polar integration; completeness, orthogonality and the
  $`L^2(\sigma)`$ Hilbert sums; the group actions; zonal harmonics and the Funk–Hecke formula; the
  mean-value property for harmonic and monogenic polynomials, the maximum principle, and the
  Dirichlet problem on the unit ball, uniquely solvable in harmonic polynomials for polynomial
  boundary data; the Laplace–Beltrami operator; and the Clifford–Hermite and Clifford–Gegenbauer
  polynomials, the latter complete in the weighted $`L^2`$ of the unit ball.
- **Distributions.** Clifford-valued distributions on $`\mathbb R^n`$ on top of mathlib's own
  distribution theory, the distributional Dirac operator, left and right, their agreement with the
  smooth ones, and the Cauchy kernel as a fundamental solution, $`DE=ED=\delta`$.

## Mathematical references

The formalization follows standard Euclidean Clifford-analysis conventions. Thirteen sources are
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
- **[DLMF]** *NIST Digital Library of Mathematical Functions*, F. W. J. Olver et al., eds., Chapter 18 *Orthogonal Polynomials*, https://dlmf.nist.gov/18; read online on 2026-09-24.

Carmichael's 1984 review of [BDS82] — **[Car84]** R. D. Carmichael, *Bulletin of the American
Mathematical Society (N.S.)* 11(1), 227–240, July 1984,
https://doi.org/10.1090/S0273-0979-1984-15281-9 — was read in full and checked against the book: it reports the book's definitions accurately,
and no pin below rests on it.

The Lean definitions and proofs are independent formalizations rather than transcriptions.
Each source has been read where the library's statements live, and what each was checked against is
recorded below, so that a reader can tell a verified pin from a conventional attribution.

### Errors found in the sources

Statements are re-derived in the library's conventions, not transcribed. Where a source turned out to be wrong as printed, or to
assume something it does not state, the library proves the correct form and, where one exists, a
declaration that rules out the printed one. None of these changes a source's conclusion.

| Source, place | As printed | Correct | Settled by |
|---|---|---|---|
| [DSS92, II.1.9.2, p. 202]: the single `(p, w)` formula for reflections in oriented spheres and hyperplanes | `+\|x\|² p w` in the argument of `f` | `−p\|x\|² w`, the sign of the source's own `T x`, which reduces to the sphere reflection for `p > 0` | `smoothSphericalReflection`, `smoothSphericalReflection_eq_smoothSphereReflection`, `tendsto_smoothSphericalReflection_zero` |
| [DSS92, III.1.2.3, proof of Theorem 6, p. 307]: the norm `γ_{0,m,k} = ⟨P_k, P_k⟩` | evaluated as `∫₀^∞ r^{m−1+2k} e^{−r²/2} A_m dr`, `A_m = 2π^{m/2}/Γ(m/2)` | `2^{m/2+k−1} Γ(m/2+k) ∫_{S^{m−1}} P̄_k P_k dσ`; the printed value tacitly takes the sphere integral to be `A_m` (for `P_k = 2` it is 4 times too small). With that normalization Theorem 6's constants agree | `hermiteInner_self_eq_smul_sphereInner`, `hermiteInner_cliffordHermite_self_eq_smul_sphereInner` |
| same proof, p. 307: the norm recursion | stated for Hermite index `n > 1` | holds from index `1`, which the source's own iteration uses | `hermiteInner_cliffordHermite_succ_self` |
| [DSS92, III.1.2.4, Theorem 2, p. 309]: the closed form of the Clifford–Hermite polynomials | `(−2)^p` | `2^p`: at `p = 1`, `k = 0` the printed form gives `−x² − n`, while `(x − ∂)² 1 = x² + n` | `Examples.cliffordHermite_two_polynomialOne`, `cliffordHermite_eq_aeval_hermiteRadial` |
| [DSS92, III.1.1.4, p. 288]: the recurrence for the leading coefficients of `C^α_{n,m,0}`, odd `n` | `−(2(α + 1) + (n − m − 1))` | `−(2(α + 1) + (n + m − 1))`, what `D_α` gives; the closed form (1.13) drawn from it is right | `gegenbauerEvenCoeff_succ_self`, `gegenbauerEvenCoeff_one_one_ne_printedRecurrence` |
| [DSS92, III.1.1.4, Theorem 5, p. 294, and its proof, pp. 295–296]: the Clifford–Gegenbauer polynomials as Jacobi polynomials | `C^α_{2p,m,0} = 2^{2p}(α+p+1)_p (−1)^p p! P_p^{(m/2−1,α)}(1 + 2x²)`, and `(−1)^{p+1}` in (ii) | no `(−1)^p`, and `−1` in (ii): the proof drops the sign of `x^{2p} = (−1)^p r^{2p}`; at `p = 1` the printed form is `−C^α_2`, against the source's own `C^α_2` on p. 290 | `gegenbauerEvenCoeff_one_zero_ne_printed`, `cliffordGegenbauer_two`, `gegenbauerEvenCoeff_eq_ascPochhammer` |
| [DSS92, III.1.1.5, (1.26), p. 301]: the norm `γ^α_{0,m,k} = ⟨P_k, P_k⟩_α` | `(1/2) A_m B(m/2 + k, α + 1)`, after normalizing `∫ P̄_k P_k dΣ = 1` on p. 290 | `(1/2) B(m/2 + k, α + 1) ∫_{S^{m−1}} P̄_k P_k dσ`: the printed value takes the sphere integral to be the area `A_m`, contradicting p. 290; with `A_m` Theorem 2's constants agree | `gegenbauerInner_eq_smul_sphereInner`, `gegenbauerInner_cliffordGegenbauer_two_mul_self_eq_gamma` |
| [DSS92, III.2.2, proof of Theorem 2.2.1, p. 313]: the equation for `A(cos θ)` | `(1−t²)A'' − (2k+m)tA' − s(2k+s+m−1)A = 0` | `+ s(s + 2μ)A`, `μ = (m−1)/2 + k`, the Gegenbauer equation; with the printed sign `C_1^μ` is not a solution unless `μ ∈ {0, −1/2}` | `gegenbauerPolynomial_one_not_printedEquation`, `gegenbauerPolynomial_differentialEquation` |
| [DSS92, III.2.2, proof of Theorem 2.2.3 (ii), p. 316]: polar coordinates on `S^m` | `ω = cos θ + sin θ ω̲`, `θ ∈ [−π, π]`, weight `sin^{m−1} θ` | `θ ∈ [0, π]`; the printed range covers `S^m` twice and, for odd `m − 1`, integrates every function to `0` | read on the page image |
| [DSS92, II.1.11.1, p. 209]: the unitarity of `L(s)` | second line of the display integrates over `𝒞` | over `ℛ`, the domain of the other lines; a misprint | `sphereInner_sphereSpinAction` |
| [DSS92, II.1.3, Corollary 1.3.3, p. 164, and p. 165]: the projections `P_k S_k`, `P(k)` | `(k+m−1−Γ)/(2k+m−1)` for every `k ∈ ℕ`, and `m = 1` is admitted in Chapter II | at `k = 0`, `m = 1` the fraction is `0/0` (`Γ S_0 = 0`); there `P_0 S_0 = S_0`, and the multiplied-out `(2k+m−1) P_k S_k = (k+m−1−Γ) S_k` holds for all `k`, `m` | `smul_sphericalMonogenicProjection_sphereRestrictL2_of_mem`, `cliffordSphericalHarmonicProjection_zero_apply` |
| [BDS82, 11.1.2, p. 66]: Rodrigues' formula for the Legendre polynomials `L_{k,m+1}` | the factor `Γ(n/2)`, with `n` undefined, and the exponent typeset `(k + (m − 2))/2` | `Γ(m/2)` and `k + (m − 2)/2`; read as typeset, the formula fails at `m = 2`, `k = 1` | `gegenbauerPolynomial_div_eval_one_eq_rodrigues`, `chebyshev_T_eq_rodrigues`, `gegenbauerPolynomial_div_eval_one_ne_printedRodrigues` |
| [MR02, eq. (7), p. 1545]: Almansi's theorem for `Δ`, restated | exponent `\|x\|^{2(k−1)}` | `\|x\|^{2(m−1)}` | `scalarLaplacian_iterate_eq_zero_iff_exists_almansi` |

Declaration names are in the `CliffordAnalysis` namespace. Each entry is also discussed where the
result is stated.

### What was verified in each source (2026-09-22; [Sch66] 2026-09-23; [MR02], [Fis18], [DDG23], [BDS02], [Del07], [Som00], [DLMF], [Som88] 2026-09-24)

- **[BDS10] — read in full** (the author's version at the Ghent handle above; the journal
  version is at https://dml.cz/handle/10338.dmlcz/141391). Section, equation and page-range
  pins into it below are verified against that text.
- **[BCRS89] — read in full** (eight pages; bibliographic data also confirmed through
  Crossref and OpenAlex). Section, equation and page pins into it below are verified against
  the text. It works in the real Clifford algebra `R_n` with Clifford-valued polynomials, the
  same setting as this library, and cites [BDS82] "for a detailed study of the monogenic
  functions" (p. 299).
- **[DSS92] — the relevant chapters read.** The book numbers its chapters 0–V; Chapter II
  *Monogenic functions* (pp. 129–280), Chapter III §1.2 *Hermite polynomials* (pp. 303–309) and
  §2 *The Cauchy-Kovalevska method* (pp. 310–317) were read where this library's statements live, and every pin below names
  the book's own subsection, theorem, remark or equation number and page. Its setting: an
  orthonormal set `(e₀, …, e_m)` of type `(0, m+1)` in the complex Clifford algebra, the
  *Dirac operator* `∂ₓ = ∑_{j=0}^m e_j ∂_{x_j}` (0.8) and the *Cauchy–Riemann operator*
  `Dₓ = ∂_{x₀} + ∑_{i=1}^m e_i ∂_{x_i}` (0.10), both on p. 135. The second is this library's
  `ckDirac`; the first, restricted to `R^m`, is `polynomialDirac`. Results are stated for
  `V`-valued functions with `V` a spinor space or the Clifford algebra `C` (p. 133); the
  Clifford-valued case is the one compared here. For the Gegenbauer polynomials (2026-09-24), the
  opening of III.1.1 (p. 282), which takes the one-variable `C_k^μ` as known without a formula,
  III.1.1.1–1.1.5 (pp. 282–301) for the Clifford–Gegenbauer polynomials, their completeness (Theorem 1, pp. 298–300) included, read on the page images
  since the formulas are not in the text layer, and the proof of Theorem 2.2.1 (p. 313), whose equation for `A` misprints the sign of its last
  term (see [Errors found in the sources](#errors-found-in-the-sources)). For
  completeness on the sphere (2026-09-24), II.1.3 (pp. 160–166): the expansion of `L²(S^m; V)`
  into spherical monogenics, Theorem 1.3.4 (p. 165), rests on the expansion of `L²(S^m)` into
  spherical harmonics, which the book takes from the literature (p. 164), with the projection
  `S_k f(ξ) = N(m+1; k)/A_{m+1} ∫ P_{k,m+1}(ω·ξ) f(ω) dΣ(ω)` there, the zonal kernel (2026-09-24).
  For the projection formulas (2026-09-24), Corollary 1.3.3 and the operators `P(k)`, `Q(k)`, `S(k)` and the
  polarized identity (pp. 163–166) were re-read on the page images; the formula divides by zero
  at `k = 0`, `m = 1` (see [Errors found in the sources](#errors-found-in-the-sources)). The
  operator `Ωf = ωf` and `Q(k) = −ΩP(k)Ω` (p. 166) were read on the page image (2026-09-24). For
  the Laplace–Beltrami operator (2026-09-24), II.0.1.4 (pp. 139–140), with (0.15) and (0.16), and
  II.1.11.4 (p. 213) were read on the page images.
- **[BDS82] — read where this library's statements live.** The book numbers its items
  `section.item` straight through its five chapters (1.1 to 33.x), and a pin below names the
  item and the printed page. Read: §1 *Clifford numbers* (pp. 1–12), §§4–6 on
  `A`-distributions (pp. 25–35), §8 on the operator `D` (pp. 44–50), §11.2 *Inner spherical
  monogenics* (pp. 67–70), 11.1.1–11.1.3 on spherical harmonics, the Legendre polynomials
  and the Laplace–Beltrami eigenvalue (pp. 65–67), 14.11–14.13.2 on the CK product (pp. 112–113), 17.3–17.4 on
  distributional solutions of `D` (pp. 144–145) and
  §19 *The equation `Df = g`* (pp. 160–164), and the Notes to Chapter 4 on spherical harmonics
  (p. 239). Its setting: the real universal Clifford
  algebra `A = C(V_{n,0})` (1.10, p. 7) with basis `{e_A = e_{h₁}⋯e_{h_r}}`, `e_∅ = e₀` the
  identity, and the product rule (1.1) (1.3, p. 2); the conjugation
  `ē_A = (−1)^{n(A)(n(A)+1)/2} e_A` (1.10, p. 7); the scalar part `[λ]₀`, the inner product
  `(λ,μ)₀ = 2ⁿ[λ μ̄]₀` and the norm `|λ|₀` (1.11, p. 8); functions on `Ω ⊂ R^{m+1}` with
  `m ≤ n` and `x = ∑_{i=0}^m e_i x_i` (8.1, pp. 44–45); the operator `D = ∑_{i=0}^m e_i ∂_{x_i}`
  (8.3, p. 45), left and right monogenicity for `C¹` functions (8.3, Definition and eq. (8.1),
  p. 46), `DD̄ = D̄D = Δ_{m+1} e₀` (8.4, p. 47) and the harmonic-to-monogenic formula
  `f = u e₀ + ∫₀¹ t^{m−1} D̄u(tx) x dt − [·]₀` (8.6, Proposition, p. 48; the bar on `D̄` is
  lost in the text layer and was read off the scan). With `e₀` the identity this is this
  library's CK setting. [BDS10, §1] and [BCRS89, p. 299] cite [BDS82] as the general
  reference for monogenic function theory.
- **[BDS02] — read in full** (2026-09-24; ten pages). It works in the real `R_{0,m+1}` with
  generators `e₀, …, e_m`, the Dirac operator `∂ₓ = ∑_{i=0}^m eᵢ∂_{xᵢ}` on `Ω ⊂ R^{m+1}`,
  `m ≥ 1` (p. 1554), and conjugacy of `R_{0,m}`-valued harmonic `U`, `V` as monogenicity of
  `U + e₀V`, equivalently the system (7) (p. 1558). Theorem 1 (p. 1559) constructs the conjugate
  on a domain normal in the `e₀`-direction; this library's rows take `Ω = R^{n+1}`, `x₀* = 0`,
  and read `e₀` as the identity.
- **[DDG23] — §§1–4.1 read** (2026-09-24, in the arXiv v1 preprint; page numbers are the
  preprint's). Its setting: `R_m`-valued functions on `R^{m+1}`, `D_x = ∂_{x₀} + ∑ e_j∂_{x_j}`,
  `x = x₀ + x` — this library's CK setting with `m = n`. Sce's theorem is stated as (1.2), p. 2:
  for odd `m` and `f = α + iβ` holomorphic, `Δ^{(m−1)/2}(α + (x/|x|)β)` is monogenic; Theorems
  3.2–3.3, p. 8, state it for the Fueter–Sce–Qian map `τ_m`, which is `Δ^{(m−1)/2}` for odd `m`.
  The library's statements are the case `f = zᵏ` on polynomials, and Theorem 3.2 on `R^{m+1}` and
  on the axially symmetric open sets `{(x₀, x) : (x₀, |x|²) ∈ U}` for `f` given through smooth
  `a`, `b` with `α = a(x₀, r²)`, `β = r b(x₀, r²)` (`Axial/FueterSce.lean`,
  `Axial/FueterSceLocal.lean`), hence on every open set invariant under the rotations of `x`
  (`Axial/Domain.lean`).
- **[Del07] — read where this library's statements live** (2026-09-24): §1 and §2 and the start of
  §3 (pp. 1047–1055). The Riesz system (1.2), its
  equivalence with monogenicity (1.3)–(1.4) (p. 1049), the isomorphism `D̄ₓ` from the solid
  harmonics of degree `k + 1` onto the paravector-valued monogenics of degree `k` (p. 1050,
  with a citation; Lemma 2.1, p. 1052), and the potential (2.2) (p. 1051). Its `e₀` is read as in
  [BDS02], and its paravector `F₀ + e₀∑ⱼ ēⱼFⱼ` becomes this library's `F₀ − ∑ⱼ eⱼFⱼ`, whence the
  sign in `(f₀, −f₁, …, −fₙ)`.
- **[DLMF] — §§18.3, 18.5, 18.6, 18.8, 18.9 read for the ultraspherical row** (2026-09-24, online).
  The recurrence is (18.9.1) with Table 18.9.1 (`A_n = 2(n+λ)/(n+1)`, `B_n = 0`,
  `C_n = (n+2λ−1)/(n+1)`); the explicit sum is (18.5.10); the leading coefficient `2^n(λ)_n/n!` is
  Table 18.3.1; the parity and the value `C_n^{(λ)}(1) = (2λ)_n/n!` are Table 18.6.1; the derivative `2λ C_{n−1}^{(λ+1)}` is (18.9.19); the
  differential equation is Table 18.8.1. DLMF's `λ` is this library's `μ`. For the orthogonality
  (2026-09-24), §18.2 and Table 18.3.1: orthogonality is (18.2.1), `h_n` is defined by (18.2.5),
  and the ultraspherical row gives the weight `(1 − x²)^{λ−1/2}` on `(−1, 1)`,
  `h_n = 2^{1−2λ} π Γ(n+2λ)/((n+λ) Γ(λ)² n!)` and the constraint `λ > −1/2, λ ≠ 0`; all agree with
  the library's statements. For completeness and Legendre (2026-09-24), §18.2(viii): a system of
  orthogonal polynomials on a bounded interval is complete in `L²_w((a, b))`; and §18.7: (18.7.9)
  `P_n = C_n^{(1/2)}` and (18.7.10) `P*_n(x) = P_n(2x − 1)`, which is `(−1)^n` times mathlib's
  `shiftedLegendre n`; all agree with the library's statements. For Rodrigues' formula
  (2026-09-27), §18.5: (18.5.5) `p_n = (κ_n w)⁻¹ dⁿ/dxⁿ(w Fⁿ)` with, in Table 18.5.1,
  `w = (1 − x²)^{λ−1/2}`, `F = 1 − x²`, `κ_n = (−2)^n (λ + 1/2)_n n!/(2λ)_n` for `C_n^{(λ)}`,
  `κ_n = (−2)^n n!` for `P_n` and `(−2)^n (1/2)_n` with `w = (1 − x²)^{−1/2}` for `T_n`; and the
  lowering relation (18.9.20), and (18.7.4) `U_n = C_n^{(1)}`; all agree with the library's statements.
- **[Fis18] — the Einleitung read** (2026-09-24; pp. 1–5, from a scan without a text layer). Its
  setting: forms (homogeneous polynomials) in `x₁, …, x_n` with complex coefficients, the bar
  conjugating coefficients. Einleitung II, p. 4, states the *Spaltungssatz*: given forms
  `f₁, …, f_k`, every form `F` splits uniquely as `F = M + Φ` with `M ≡ 0 mod f₁, …, f_k` and
  `f̄ᵢ(∂)Φ = 0` for every `i`, attributed there to Fischer's Math. Ann. 77 paper, §2 and §6 Satz 2.
  The library's statement is the case of one real form.
- **[MR02] — §§1–3 read** (2026-09-24; pp. 1541–1548, the statement of Theorem 2.1, its
  corollaries and the lemmas of its proof). Its setting: `Cl_{0,n}`-valued functions on a
  star-like domain `Ω ⊂ Rⁿ`, `D = ∑_{j=1}^n e_j ∂_{x_j}`, `x = ∑ x_j e_j`, `Δ = −D²` (§2,
  p. 1543) — this library's polynomial setting, with smooth functions on `Ω` in place of
  polynomials. Theorem 2.1 (p. 1544) is existence and uniqueness of `f = f₁ + x f₂ + ⋯ +
  x^{k−1} f_k` with monogenic `f_j` for `D^k f = 0`, with its converse; (5) restates it as
  `ker D^k = ⊕_{j<k} x^j ker D`; the classical theorem is stated on p. 1542 and rederived as
  (7), p. 1545, whose exponent `|x|^{2(k−1)}` should read `|x|^{2(m−1)}` ([Errors found in the sources](#errors-found-in-the-sources)); (19)–(20), p. 1548,
  are `D(xg) = −2R_{n/2}g` and `D(x^{2m}g) = −2m x^{2m−1}g` for monogenic `g`.
- **[Sch66] — read where this library's statements live** (2026-09-23). It is the
  distribution-theory reference of this repository because it is the one [BDS82] gives for
  the classical theory its Section 4 builds on: "For the classical situation the reader is
  referred to [16]" ([BDS82, 4.7, p. 31], again at 5.3, p. 32), and "As references for the
  Sections 2–7 we have taken the books [GDS], [Sch] and [Hal]" (notes to Chapter 1, p. 41),
  where [16] and [Sch] are both this edition ([BDS82], pp. 43 and 303); [DSS92] cites the
  same edition as its [69]. The book numbers chapters I–IX, sections `§` within them, and
  equations `(chapter, section; number)`; a pin below names chapter, section, theorem or
  equation, and printed page. Read: Chapter I, §§1–2 (pp. 14–26: measures, a function
  summable on every compact set as a measure, the distributions, Théorème III) and §5, 1°
  (p. 30, vector-valued distributions), and Chapter II, §1 (pp. 34–36, the derivative). Its
  setting: complex-valued distributions on `Rⁿ` or an open subset, continuous linear forms
  on the space `(𝒟)` of smooth compactly supported test functions (I §2, pp. 24–25); for a
  complete locally convex `E`, the `E`-valued distributions are the continuous linear maps
  `(𝒟) → E`, a continuous `E`-valued function acting by `(I, 5; 1)` (p. 30), of which this
  library's coordinate space `Finset (Fin n) → ℝ` is a finite-dimensional case.
- **[Som00] — read in full** (2026-09-24; four pages). Its setting: `R_m`-valued functions of the
  paravector `x₀ + x`, `x = ∑ eⱼxⱼ` on `R^m`, and the Cauchy–Riemann operator `∂_{x₀} + ∂ₓ` — this
  library's CK setting with `m = n`. Theorem 1, p. 900: for odd `m`, `f` holomorphic and `Pₖ`
  spherical monogenic of degree `k`, `Δ^{k+(m−1)/2}[f(x₀ + x)Pₖ(x)]` is left monogenic. §2 sketches
  a proof through the Vekua system; §3, p. 901, gives the constructive one this library follows:
  on `g(x₀, r)Pₖ` the Laplacian acts as the axial Laplacian of dimension `2k + m + 1`, and the
  factor `(2k + m − 1)(2k + m − 3)⋯` vanishes after `k + (m − 1)/2` steps. The library's statements are the case `f = zʲ` on
  polynomials, and Theorem 1 for `f` given through smooth `a`, `b`, on `R^{m+1}` and on axially
  symmetric open sets (`Axial/Sommen.lean`, `Axial/FueterSceLocal.lean`); the degree-`k`
  Vekua system of p. 900 is the weight-`m + 2k` Cauchy–Riemann system there.
- **[Som88] — read in full** (2026-09-24; fourteen pages, from a scan without a text layer; pdf
  page = printed page − 100). Its setting: the complex `C_m` with `eᵢeⱼ + eⱼeᵢ = −2δᵢⱼ`,
  `x = x₀ + x⃗` on `R^{m+1}`, left monogenic meaning `(∂_{x₀} + D)f = 0` (p. 102) — this library's
  CK setting with `m = n`, over `R` instead of `C`. The introduction (p. 101) states that left
  monogenic functions admit decompositions into plane-wave monogenics, citing Sommen's 1982 paper;
  §1 (p. 105) has the plane-wave powers `pᵏ(t⃗, x) = (⟨x⃗, t⃗⟩ − x₀t⃗)ᵏ`, left and right monogenic,
  which are this library's `ckDirectionalFueterVariable t ^ k`; Proposition 4 (p. 110) writes the
  axial monogenics `p_{k+2s,k,m}(x)Pₖ(ξ)` and `q_{k+2s+1,k,m}(x)Pₖ(ξ)`, which span the inner
  spherical monogenics, as `∫_{S^{m−1}} (⟨x⃗, t⃗⟩ − x₀t⃗)^l Pₖ(t⃗) dS_t` (with `t⃗Pₖ(t⃗)` for odd
  `l − k`) up to explicit constants. The library proves the finite form: the `z_tᵈ` span the
  degree-`d` CK-monogenics over the right Clifford action (`CK/PlaneWave.lean`). No source error was found; two places where the scan reads `R^{m−1}` for the
  `R^{m+1}` the context requires (pp. 102 and 105) are readings of the scan, not errors.

### Reference key

Each row says where a statement of this library is pinned, and at what level. "Verified"
means the cited page was read and states the row; a row marked "—" is deliberately
unattributed.

| Statement in this library | Pinned to | Level |
|---|---|---|
| Generator relations `eᵢ² = −1`, `eᵢeⱼ + eⱼeᵢ = 0` (`Algebra/Frame.lean`, `Euclidean/Frame.lean`) | [BDS10, §2]; [BCRS89, §2, p. 299] (`eᵢeⱼ + eⱼeᵢ = −2δᵢⱼe₀`); [DSS92, II.0.1.2, p. 134] (orthonormal set of type `(0, m+1)`); [BDS82, 1.10, p. 7] (`e_ie_j + e_je_i = 0`, `e_i² = −1` in `A = C(V_{n,0})`; `(e_i\|e_i) = −1` in 1.2, p. 2) | verified |
| The monomial basis `e_A = e_{i₁}⋯e_{i_r}`, `A = {i₁ < ⋯ < i_r} ⊆ {1..n}`, of `Cl_{0,n}` (`euclideanCliffordMonomial`, `euclideanCliffordBasis_eq_monomial`) | [BCRS89, §2, pp. 298–299]; [BDS82, 1.3, p. 2] (`{e_A = e_{h₁}⋯e_{h_r} : 1 ≤ h₁ < ⋯ < h_r ≤ n}`, `e_∅ = e₀`) | verified |
| **The multiplication table** `e_A e_B = (−1)^{n(A∩B)} (−1)^{p(A,B)} e_{A △ B}`, `p(A,B) = ∑_{j∈B} #{i ∈ A : i > j}`, and the conjugation `ē_A = (−1)^{n(A)(n(A)+1)/2} e_A` (`euclideanCliffordMonomial_mul`, `euclideanCliffordMonomial_sq_sign`, `cliffordConj_euclideanCliffordMonomial`; formalized with exactly this sign) | [BDS82, 1.3, eq. (1.1), p. 2] (`e_A e_B = (−1)^{n((A∩B)∖S)} (−1)^{p(A,B)} e_{A△B}` with `S = {1..s}`, so `S = ∅` in `A = C(V_{n,0})`); conjugation [BDS82, 1.10, p. 7] | verified statement of the target |
| The scalar-part inner product `(a, b)₀ = 2ⁿ [a b̄]₀` and norm `\|a\|₀` on `Cl_{0,n}` (`cliffordScalarCoord_cliffordConj_mul_self`; stated without the `2ⁿ`) | [BDS82, 1.11, p. 8] (`(λ,μ)₀ = 2ⁿ[λ μ̄]₀ = 2ⁿ ∑_A λ_A μ_A`, `\|λ\|₀ = (λ,λ)₀^{1/2}`); [DSS92, II.1.10, p. 206] (`⟨R¹,R²⟩_k = ∑ α! [ā¹_α a²_α]₀` on polynomials) | verified statement of the target |
| The Dirac operator `∂ = ∑ eₐ ∂ₐ` and left monogenicity `∂f = 0` | [BDS10, §2]; [BCRS89, §2, p. 299] (`f ∈ C¹(Ω)`, `Df = 0`, `Ω` open); [DSS92, II.0.1.2–0.1.3, eqs. (0.8), (0.10) and Remark (3), pp. 135–138]; [BDS82, 8.3, Definition and eq. (8.1), pp. 45–46] for the definitions only (`f ∈ C¹(Ω;A)`, `Df = 0` left, `fD = 0` right), stated there for a different operator, `∑_{i=0}^m eᵢ∂ᵢ` on `R^{m+1}` with `e₀ = 1` | verified |
| `ckDirac = ∂₀ + ∑ᵢ eᵢ∂ᵢ` on `R^{n+1}` with values in `Cl_{0,n}`, the coefficient of `∂₀` being `1` | [DSS92, II.0.1.2, eq. (0.10), p. 135] (the *Cauchy–Riemann operator* `Dₓ = ∂_{x₀} + ∑ eᵢ∂_{xᵢ}`, with `eᵢ = e₀eᵢ` regarded as generating `R_{0,m}`, Remark (4.1) p. 138 and III.2, p. 310); [BDS82, 8.1 and 8.3, pp. 44–45] (`D = ∑_{i=0}^m e_i ∂_{x_i}` on `Ω ⊂ R^{m+1}`, `m ≤ n`, with `e₀` the identity of `A = C(V_{n,0})`, 1.3) | verified — the sources use exactly this convention; it is the Cauchy–Riemann operator, not the `Cl_{0,n+1}` Dirac operator, and [DSS92] keeps the two distinct too |
| `D² = −Δ` (stated there as `Δ = −∂²`) | [BDS10, §2]; [BCRS89, §2, p. 299] ("`D` splits the Laplacian `D² = −Δ`"); [DSS92, II.0.1.4, p. 139] (`∂ₓ² = −Δₓ`, `DₓD̄ₓ = Δₓ`) | verified |
| `X² = −\|x\|²` (stated there as `−(z − z†)² = ‖X‖²` with `X = z − z†`) | [BDS10, §2] | verified |
| Harmonic Fischer decomposition `P_k = ⨁_p r^{2p} H_{k−2p}`, unique | [BDS10, eqs. (1), (4)]; [BCRS89, §1, eq. (1) and p. 297: `P_k = H_k ⊕ \|x\|² P_{k−2}`, orthogonal for the Fischer inner product] | verified |
| The scalar Fischer inner product `⟨f,g⟩_k = ∑_{\|α\|=k} α! f_α g_α` and `⟨f,g⟩_k = f(∂)g` (`fischerInner`, `coeff_zero_fischerOperator`) | [BCRS89, §1, p. 297] | verified — attributed there to Stein–Weiss (1971), not to [BDS82] |
| `⟨\|x\|² f, g⟩_k = ⟨f, Δg⟩_{k−2}` and `H_k ⊥ \|x\|² P_{k−2}` | [BCRS89, §1, p. 297] | verified |
| The radial Laplacian identity `Δ(r^{2l} h_{k−2l}) = 2l(2k − 2l + n − 2) r^{2l−2} h_{k−2l}`, `h` harmonic, and the harmonic projector as iterated Laplacians (`polynomialLaplacian_radiusPower_succ_of_homogeneous`, `homogeneousHarmonicProjection`) | [BCRS89, §1, p. 298] | verified — same constant as `polynomialLaplacian_radiusPower_succ_of_homogeneous` after `k = d + 2l`, whose first term vanishes for `h` harmonic |
| The Clifford-valued Fischer form `(f,g)_k = [f̄(∂)g]₀`, with the conjugation `ēᵢ = −eᵢ`, `(ab)‾ = b̄ā`, and its **scalar part** taken (`cliffordFischerBilin`, `cliffordConj`: the scalar part is what makes the Clifford-valued form a real one) | [BCRS89, §2, p. 299, eq. (∗)] | verified — [BCRS89] takes the scalar part; this library keeps the `Cl_{0,n}`-valued form and takes the scalar part in a separate theorem (`cliffordScalarCoord_cliffordFischerInner_self`) |
| `⟨x f, g⟩_k = −⟨f, D g⟩_{k−1}` (`cliffordFischerInner_polynomialPosition`) | [BCRS89, §2, p. 299] | verified, same sign |
| Monogenic Fischer decomposition: `P_k = M_k ⊕ x P_{k−1}` and the unique `f_k = m_k + x m_{k−1} + ⋯ + x^k m_0` (`homogeneousCliffordFischer_reconstruction_classical`, `_unique`) | [BDS10, eqs. (2), (6)]; [BCRS89, §2, Proposition and eq. (3), p. 299] | verified — spinor-valued in [BDS10], `Cl_{0,n}`-valued in [BCRS89] and here |
| `H_k = M_k ⊕ X M_{k−1}` with the explicit projection `H_k ↦ (1 + X∂/(m+2k−2))H_k` | [BDS10, eqs. (3), (7) and the display after (7)]; [BCRS89, §2, p. 299: `h_j = m_j + x m_{j−1}`] | verified |
| `D(x m) = −(2k + n) m` for `m` monogenic of degree `k` (`polynomialDirac_polynomialPosition_of_homogeneous_monogenic`) | [BCRS89, §2, p. 299: `D(x m_{j−1}) = (2 − n − 2j) m_{j−1}`] | verified, same constant with `k = j − 1` |
| `dim P_k = C(m+k−1, k)`, `dim H_k = dim P_k − dim P_{k−2}`, `dim M_k = dim P_k − dim P_{k−1}` | [BDS10, §7] | verified — the closed forms `finrank_homogeneousMonogenic_closedForm` and `finrank_homogeneousHarmonic_closedForm_of_two_le` are these with the value space `Cl_{0,n}` (dimension `2ⁿ`) in place of the spinor space |
| "Spherical monogenics": `M⁺(k;V)` = homogeneous monogenic polynomials of degree `k` (*inner* spherical monogenics), their restrictions to `S^m` the spherical monogenics (`sphericalMonogenicSubmodule`) | [BDS82, 11.2.1–11.2.2, p. 67] (a left inner spherical monogenic of order `k` is a homogeneous polynomial of degree `k` with `DP_k = 0` on `R^{m+1}`, its restriction to `S^m` a surface inner spherical monogenic; they form the right `A`-module `P^k_{(r)}`); [DSS92, II.1.1, Definitions (1)–(3), p. 157]; [BDS10, §4] | verified — the library's definitions are the books' |
| The CK isomorphism `P(m;k;V) ≅ M⁺(k;V)`, `P ↦ P* = ∑_j (1/j!)(−x₀)^j(ē₀∂)^j P`, inverse the restriction to `x₀ = 0`, and `dim M⁺(k;V) = dim V · K(m;k)`, `K(m;k) = C(m+k−1,k)` (`homogeneousCKExtensionLinearEquiv`, `finrank_homogeneousCKMonogenic_closedForm`; this counts the CK space, and only reads like the spherical-monogenic count on `ℝⁿ`) | [DSS92, II.1.2, Remarks (3)–(5), pp. 158–159]; [BDS82, 11.2.7 (i), p. 70] (`dim P^k_{(r)} = 2ⁿ M(m,k)`, `M(m,k)` the number of coefficients of a homogeneous polynomial of degree `k` in `m` variables, by the basis 11.2.6) | verified — the dimension is obtained in [DSS92] by exactly the transport `F1` describes, and in [BDS82] by counting the basis |
| Completeness on the sphere: the span of the spherical harmonics is dense in `C(S^{n−1})` and `L²(σ)` (`iSup_sphericalHarmonicContinuous_topologicalClosure`, `iSup_sphericalHarmonicLp_topologicalClosure`), and the span of the spherical monogenics `M_k` and their position images `ω M_k` in the Clifford-valued spaces (`iSup_sphericalMonogenicContinuous_topologicalClosure`, `iSup_sphericalMonogenicLp_topologicalClosure`) | [BDS82, Notes to Chapter 4, p. 239] (the surface spherical harmonics form a complete orthonormal system of `L²(S^m)`, recalled with a citation); [DSS92, II.1.3, p. 164] (the expansion of `L²(S^m)` into spherical harmonics, taken from the literature) and Theorem 1.3.4, p. 165 (`f = ∑ₖ (P(k)f + Q(k)f)` with Parseval) | verified — completeness is recalled, not proved, in both books; the library proves it as density of the span, which with the orthogonality below makes the real `L²(σ)` the Hilbert sum `⨁̂ H_k` (`sphericalHarmonicLp_isHilbertSum`), and with the position images `ω M_{k−1}` where [DSS92] has outer spherical monogenics `M⁻(k−1)` (identified for `n ≥ 2`, row after next) |
| `dim H(k;V) = dim V · (K(m;k) + K(m;k−1))` and `H(k;V) = M⁺(k;V) ⊕ M⁻(k−1;V)` with the projection `P_k = (k+m−1−Γ)/(2k+m−1)` | [DSS92, II.1.3, Theorem 1.3.2 (iv) and Corollary 1.3.3, pp. 161–164] | verified — on the sphere, with the outer part `M⁻` in place of `X·M`; the projection formula, and `Q_{k−1} = (k+Γ)/(2k+m−1)`, as `(2k+m−1) P_k S_k = (k+m−1−Γ) S_k` on restricted harmonic polynomials (`smul_sphericalMonogenicProjection_sphereRestrictL2_of_mem`, `smul_sphericalMonogenicPositionProjection_sphereRestrictL2_of_mem`); undefined as printed at `k = 0`, `m = 1` ([Errors found in the sources](#errors-found-in-the-sources)) |
| `L²(S^{n−1})`-orthogonality: spherical monogenics of different degrees, `M_k ⊥ ω M_l` for all `k`, `l`, `x^a M_k ⊥ x^b M_l` for `k ≠ l`, the pieces of `H_k = M_k ⊕ x M_{k−1}` (`sphereInner_homogeneousMonogenic_eq_zero_of_ne`, `sphereInner_homogeneousMonogenic_polynomialPosition_eq_zero`, `sphereInner_polynomialPositionPower_eq_zero_of_ne`) | [DSS92, II.1.3, Theorem 1.3.1, p. 161; Theorem 1.3.2 (iii)–(iv), p. 162] | verified — `(P_k, P_l) = (Q_k, Q_l) = 0` (`k ≠ l`), `(P_k, Q_l) = 0`; stated with the outer `Q_l` in its form `ω P_l` on the sphere (`I* P_l` restricted), on `S^{n−1}` with `n = m + 1`, and proved through the Gaussian pairing instead of Cauchy's theorem |
| `L²(S^{n−1})`-orthogonality of Clifford-valued and of real spherical harmonics of different degrees, and with completeness the Hilbert sum `L²(S^{n−1}) = ⨁̂ H_k` (`sphereInner_homogeneousHarmonic_eq_zero_of_ne`, `integral_sphericalHarmonic_mul_eq_zero_of_ne`, `sphericalHarmonicLp_isHilbertSum`) | classical; used without proof in [DSS92, II.1.3, proof of Theorem 1.3.2 (iii), p. 163] | classical |
| Parseval on `S^{n−1}`: `f = ∑ₖ S(k) f`, `‖f‖² = ∑ₖ ‖S(k) f‖²`, `S(k)` the projection onto `H_k`; in `L²(σ; Cl_{0,n})` with the pairing `∫ [f̄ g]₀ dσ` as inner product, `L² = ⨁̂ₖ (M_k ⊕ ω M_k) = ⨁̂ₖ (M_k ⊕ ω M_{k−1})`, `f = ∑ₖ (P(k)f + Q(k)f)` uniquely, `‖f‖² = ∑ₖ (‖P(k)f‖² + ‖Q(k)f‖²)`, and the polarized identity (`hasSum_norm_sq_sphericalHarmonicProjection`, `sphericalMonogenicPairL2_isHilbertSum`, `sphericalMonogenicFischerL2_isHilbertSum`, `hasSum_sphericalMonogenicProjection_add`, `hasSum_norm_sq_sphericalMonogenicProjection_add`, `hasSum_inner_sphericalMonogenicProjection_add`); on the sphere `I* f(ω) = ω f(ω)`, so `M⁻(k)` restricted is `ω M_k` for `n ≥ 2` (`smoothInversion_euclideanSpaceEquiv`, `map_outerSphericalMonogenicSubmodule_sphereRestrictFunction`) | [DSS92, II.1.3, p. 164 (`S(k)`), Theorem 1.3.4, pp. 165–166; (1.2), p. 161 (`Q_l = I P_l`)] | verified — the source's `V`-valued `L²(S^m; V)` is `L²(S^{n−1}; Cl_{0,n})`, `n = m + 1`; its polarized identity is Clifford-valued, and so is the library's (`hasSum_cliffordSphereInnerL2_sphericalMonogenicProjection`, convergent in coordinates), with the real one its scalar part |
| `Ω f = ω f` on `L²(S^m; V)` and `Q(k) = −Ω P(k) Ω`: `Ω` unitary with `Ω² = −1`, mapping `M_k` onto `ω M_k` and back, `Q(k) = Ω P(k) Ω⁻¹ = −Ω P(k) Ω` (`spherePositionL2`, `spherePositionL2_spherePositionL2`, `map_spherePositionL2_sphericalMonogenicL2`, `sphericalMonogenicPositionProjection_eq_neg`) | [DSS92, II.1.3, p. 166] | verified — on `L²(S^{n−1}; Cl_{0,n})`, `n = m + 1`, with the source's sign; its `Q(k)f(ω) = −ω P(k)(ωf)(ω)` is the representative of `Ω` (`spherePositionL2_ae_eq`) |
| Zonal harmonics: the reproducing kernel `Z_k(ω, η) = ∑ⱼ Yⱼ(ω) Yⱼ(η)` of `H_k`, basis-independent, `∫ Z_k(ω, η) f(η) dσ(η) = (S(k) f)(ω)`, `Z_k(ω, ω) = dim H_k / σ(S^{n−1})`, `O(n)`-invariant and a function of `⟨ω, η⟩`; for `n ≥ 3` `Z_k(ω, η) = (dim H_k / σ(S^{n−1})) C_k^{(n−2)/2}(⟨ω, η⟩)/C_k^{(n−2)/2}(1) = (2k + n − 2)/((n − 2) σ(S^{n−1})) C_k^{(n−2)/2}(⟨ω, η⟩)`, the zonal harmonic with pole `ξ` unique up to a factor among the harmonics invariant under the rotations fixing `ξ`, and `\|C_k^{(n−2)/2}(t)\| ≤ C_k^{(n−2)/2}(1)` (`zonalKernel_eq_sum_of_orthonormal`, `integral_zonalKernel_mul`, `zonalKernel_self_eq_finrank_div`, `zonalKernel_eq_of_inner_eq`, `zonalKernel_eq_div_gegenbauerPolynomial`, `zonalKernel_eq_gegenbauerPolynomial`, `sphericalHarmonicProjection_eval_eq_integral`, `eq_gegenbauerPolynomial_of_invariant`, `abs_gegenbauerPolynomial_le`); `C_k^μ(1) = (2μ)_k/k!` (`gegenbauerPolynomial_eval_one`) | [DSS92, II.1.3, p. 164] (`S_k f(ξ) = N(m+1; k)/A_{m+1} ∫ P_{k,m+1}(ω·ξ) f(ω) dΣ(ω)`); [BDS82, 11.1.2, p. 66] (`L_{k,m+1}(⟨ω, ω*⟩)` the unique invariant surface harmonic with value `1` at `ω*`; `\|L_{k,m+1}\| ≤ 1`); [DLMF, Table 18.6.1] | verified — the sources' Legendre polynomial `P_{k,m+1}` = `L_{k,m+1}` is `C_k^{(m−1)/2}/C_k^{(m−1)/2}(1)`, identified here through [BDS82]'s characterization; `n = m + 1 ≥ 3` (the circle, `n = 2`, is the Chebyshev case `T_k/π`) |
| Moments of the sphere `∫ ω^α dσ = 2 ∏ Γ((αᵢ+1)/2)/Γ((\|α\|+n)/2)`, the mean-value property `∫ h(rω) dσ = σ(S^{n−1}) h(0)` for harmonic and monogenic polynomials, and Pizzetti's formula (`integral_unitSphere_prod_pow`, `integral_eval_smul_of_scalarHarmonic`, `sphereIntegral_sphereRestrict_of_polynomialMonogenic`, `integral_scalarSphereRestrict_eq_sum`) | classical | classical |
| The mean-value property at every centre, `∫ h(c + rω) dσ(ω) = σ(S^{n−1}) h(c)`, and over Euclidean balls, `∫_{B(c,r)} P = vol B(c, r) · P(c)`, `vol B(c, r) = σ(S^{n−1}) r^n/n`, for real and Clifford-valued harmonic and monogenic polynomials (`integral_eval_add_smul_of_scalarHarmonic`, `setIntegral_euclideanBall_eval_of_scalarHarmonic`, `cliffordIntegral_indicator_euclideanBall_of_polynomialMonogenic`, `cliffordPolynomialRealize_eq_smul_cliffordIntegral_of_polynomialMonogenic`) | [BDS82, 9.7, p. 54] (`f(a) = (R^{m+1} V_{m+1})⁻¹ ∫_{B(a,R)} f(u) du` for `f` left monogenic in `Ω`, `B̄(a, R) ⊆ Ω`) | verified — for monogenic polynomials, `Ω = ℝⁿ`, `n = m + 1`; the harmonic cases are classical |
| The zonal harmonic of the circle: `ω ↦ T_k(⟨ω, ξ⟩)` is a spherical harmonic on `S¹`, and every spherical harmonic invariant under the orthogonal maps fixing `ξ` is `Y(ξ) T_k(⟨ω, ξ⟩)` (`chebyshev_T_inner_mem_sphericalHarmonicSubmodule`, `eq_chebyshev_T_of_invariant`) | [BDS82, 11.1.2, p. 66] at `m = 1` | verified — the source's `L_{k,2}` is `T_k`, identified through the characterization |
| The Dirichlet problem for harmonic polynomials on the unit ball: for `n ≥ 1` restriction to `S^{n−1}` is a linear isomorphism from the harmonic polynomials onto the restrictions of all polynomials, the solution has degree at most that of the data and its degree-`k` component is the degree-`k` harmonic Fischer part of the data; the maximum principle for real harmonic polynomials on the closed ball (`existsUnique_scalarHarmonic_scalarSphereRestrict_eq`, `harmonicDirichletEquiv`, `cliffordHomogeneousComponent_eq_sphereHarmonicComponent`, `exists_mem_unitSphere_isMaxOn_of_scalarHarmonic`) | classical | classical |
| The Funk–Hecke formula: `∫ F(⟨ω, η⟩) Y(ω) dσ(ω) = λ_k(F) Y(η)` for continuous `F`, `Y ∈ H_k`, every `n`, with `λ_k(F) = ∫ F(⟨ω, η⟩) Z_k(ω, η) dσ(ω) / Z_k(η, η)` independent of `η`; `F(⟨ω, η⟩) = ∑_k λ_k(F) Z_k(ω, η)` for polynomial `F`; `λ_k(F) = ∫ F(⟨ω, η⟩) C_k^μ(⟨ω, η⟩) dσ(ω)/C_k^μ(1)` (`n ≥ 3`) and `∫ F(⟨ω, η⟩) T_k(⟨ω, η⟩) dσ(ω)` (`n = 2`); the pushforward `∫ G(⟨ω, η⟩) dσ = σ(S^{n−2}) ∫_{−1}^{1} G(t)(1 − t²)^{(n−3)/2} dt` and `λ_k(F) = σ(S^{n−2}) ∫_{−1}^{1} F(t) C_k^μ(t)/C_k^μ(1) (1 − t²)^{(n−3)/2} dt` for polynomial `F`, `G`, `n ≥ 2` (`funkHeckeCoefficient_eq`, `integral_comp_inner_mul_sphericalHarmonic`, `eval_inner_eq_sum_funkHeckeCoefficient_mul_zonalKernel`, `funkHeckeCoefficient_eq_integral_gegenbauerPolynomial`, `funkHeckeCoefficient_two_eq_integral_chebyshev`, `integral_eval_inner_eq_gegenbauerIntegral`, `funkHeckeCoefficient_eq_intervalIntegral`, `funkHeckeCoefficient_two_eq_intervalIntegral`) | classical | classical |
| The pushforward of `σ` under `ω ↦ ⟨ω, η⟩` is `σ(S^{n−2}) (1 − t²)^{(n−3)/2} dt` on `[−1, 1]`, `n ≥ 2`, as an identity of measures, with `∫ G(⟨ω, η⟩) dσ(ω) = σ(S^{n−2}) ∫_{−1}^{1} G(t) (1 − t²)^{(n−3)/2} dt` for `G` continuous, or a.e. strongly measurable, on `[−1, 1]`; the Funk–Hecke formula for `F` continuous on `[−1, 1]` and `λ_k(F) = σ(S^{n−2}) ∫_{−1}^{1} F(t) C_k^μ(t)/C_k^μ(1) (1 − t²)^{(n−3)/2} dt` (`n ≥ 3`), `2 ∫_{−1}^{1} F(t) T_k(t) (1 − t²)^{−1/2} dt` (`n = 2`) for such `F` (`map_inner_eq_withDensity`, `integral_comp_inner_eq_intervalIntegral`, `integral_comp_inner_eq_intervalIntegral_of_aestronglyMeasurable`, `integral_comp_inner_mul_sphericalHarmonic_of_continuousOn`, `funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn`, `funkHeckeCoefficient_two_eq_intervalIntegral_of_continuousOn`) | classical | classical |
| `L(s) f(x) = s f(s̄ x s)` is unitary on `L²(S^m)`: `(L(s) f, L(s) g) = (f, g)` (`sphereInner_sphereSpinAction`, `sphereScalarInner_sphereSpinAction`), with the invariance of the measure under `x ↦ s̄ x s` it uses (`measurePreserving_orthogonalSphereHomeomorph`) | [DSS92, II.1.11.1, pp. 208–209] | verified — on `S^{n−1}`, `n = m + 1`; the source's computation is the proof, the measure invariance being its unstated step; one domain of integration misprinted ([Errors found in the sources](#errors-found-in-the-sources)) |
| Rotation invariance of `σ`, `Δ(p ∘ A) = (Δ p) ∘ A` for orthogonal `A`, and `O(n)` acting on each `H_k` and unitarily on `L²(σ)` (`integral_comp_orthogonalSphereHomeomorph`, `polynomialLaplacian_cliffordLinearSubst`, `map_sphereOrthogonalLp_sphericalHarmonicLp`) | classical | classical |
| The CK extension `f* = ∑_k (1/k!)(−x₀)^k(ē₀∂)^k f`, its uniqueness, and for the Cauchy–Riemann operator `f* = ∑_k ((−1)^k/k!) x₀^k ∂^k f` (`ckExtension`, `ckExtension_unique`) | [DSS92, II.0.2.4, Theorem and Remark (1), pp. 151–152] | verified — analytic `f` there, polynomial `f` here, where the series is finite |
| `zₗ = CK(xₗ) = xₗ − x₀ē₀eₗ` and `(⟨x,t⟩ − x₀ē₀t)^k = CK(⟨x,t⟩^k)` (`ckFueterVariable`, `ckDirectionalFueterVariable_pow_eq_ckExtension`) | [BDS82, 11.2.2, p. 68] (`z_l = x_l e₀ − x₀ e_l`, left and right monogenic); [DSS92, II.0.2.4, Examples (1)–(2), pp. 152–153; II.1.5, Remark 1.5.4 (1), p. 174] | verified |
| The Fueter polynomials: `V_α := CK(x^α/α!)`, the symmetrized product `V*_α = (1/k!) ∑_{π∈S_α} z_{π(α)}`, and the claim `V*_α = V_α` for every `α` | [BDS82, 11.2.2–11.2.3, p. 68] (`V_{l₁…l_k} = (1/k!) ∑ z_{l₁}⋯z_{l_k}` over the distinguishable permutations of `(l₁,…,l_k)`, both left and right monogenic; its restriction to `x₀ = 0` is `x^α/α!`, p. 70); [DSS92, II.1.5, Definition 1.5.1, p. 173, and Remark 1.5.4 (2), p. 174] | verified, with two caveats: both books' `V_α` carries `1/α!` (this library's `ckFueterPolynomial` is `CK(x^α)`, i.e. `α!` times the book's), and the book gives the identification "by straightforward calculations" with no proof, which `ckFueterPolynomial_eq_ckFueterMonomial` supplies |
| `{V_α : \|α\| = k}` is a basis of the right module `M⁺(k;C)`; the Fueter expansion `P* = ∑ V_α a_α`, `a_α = ∂^α P`; `∂^β V_α\|_{x=0} = δ_{αβ}` (`homogeneousCKMonogenicRightBasis`, `exists_unique_ckFueter_rightExpansion`) | [BDS82, 11.2.5–11.2.6, pp. 69–70] (`P_k = ∑ V_{l₁…l_k} ∂_{x_{l₁}}⋯∂_{x_{l_k}} P_k(0)` over all `(l₁,…,l_k) ∈ {1..m}^k`; the `V_{l₁…l_k}` are a basis of the right `A`-module `P^k_{(r)}`); [DSS92, II.1.5, Theorem 1.5.3 and Remarks 1.5.4 (3)–(4), pp. 174–175] | verified, up to the `α!` normalization |
| The generating function `(⟨x,t⟩ − x₀ē₀t)^k = k! ∑_{\|α\|=k} V_α t^α` (`ckDirectionalFueterVariable_pow_expansion`) | [DSS92, II.1.5, Remark 1.5.4 (5), p. 175] | verified — with the book's `V_α`, `k!/α!` times this library's, the two statements agree exactly |
| The plane-wave powers `(⟨t,x⟩ − x₀e_t)ᵈ` are CK-monogenic and span the homogeneous CK-monogenic polynomials of degree `d` over the right Clifford action, finitely many `t` sufficing (`ckDirac_ckDirectionalFueterVariable_pow`, `homogeneousCKMonogenicRightSubmodule_eq_span_ckDirectionalFueterVariable_pow`, `exists_finset_homogeneousCKMonogenicRightSubmodule_eq_span`) | [Som88, §1, p. 105] (monogenicity of `(⟨x⃗, t⃗⟩ − x₀t⃗)ᵏ`); [Som88, §2, Proposition 4, p. 110] and introduction, p. 101 (plane-wave decompositions) | verified — the source's decomposition is an integral over `S^{m−1}` with right coefficients `Pₖ(t⃗)`; the finite spanning form is proved here |
| `⟨t,x⟩ᵈ`, `t ∈ ℝⁿ`, span the real homogeneous polynomials of degree `d`; `⟨p, ⟨t,x⟩ᵈ⟩ = d! p(t)` for the Fischer product (`span_sum_smul_X_pow_eq_homogeneousSubmodule`, `fischerInner_sum_smul_X_pow`) | — (classical; not stated in the read sources) | — |
| The CK product `F ⋆ G = CK(F\|_{x₀=0} · G\|_{x₀=0})`, its associativity, the unit `1` on CK-monogenics, the real algebra it makes of the CK-monogenics, and `z_{l₁} ⋆ ⋯ ⋆ z_{l_k} = CK(x^α)` (`ckProduct`, `ckProduct_assoc`, `ckProductOne_ckProduct_of_monogenic`, `ckMonogenicAlgebra`, `ckFueterRepeatedProduct_eq_monomial`) | [BDS82, 14.11–14.13.2, pp. 112–113] (14.11: for left entire `f`, `g` the left C-K extension of `f\|_{R^m} · g\|_{R^m}` is the *Cauchy-Kowalewski product* `f ⊙_L g`; 14.12: associative, `1 ⊙_L f = f ⊙_L 1 = f`, a real algebra, and commutative when the restrictions commute; 14.13.2: `z_i ⊙ z_j = ½(z_iz_j + z_jz_i)`, `z_1^{⊙n₁} ⊙ ⋯ ⊙ z_m^{⊙n_m} = n₁!⋯n_m! V_{l₁…l_k}`) | verified — left entire functions there, polynomials here; with the book's `V_α = CK(x^α/α!)` the repeated product is `α! V_α = CK(x^α)`, this library's `ckFueterMonomial 1 α`. The monomial rule `F_{a,α} ⋆ F_{b,β} = F_{ab,α+β}` with Clifford coefficients (`ckProduct_ckFueterMonomial`), the algebra isomorphism with the boundary data (`ckBoundaryAlgEquiv`) and the failure of the ambient product are not in [BDS82] |
| `DX + XD = −2E − n` | [DSS92, II.1.12.1, (1.39)(iv) and the Corollary to Proposition 1, pp. 215–217]: `x∂ₓ = −r∂_r − Γ` and `x∂ₓ − ∂ₓx = (m+1) − 2Γ`, whence `x∂ₓ + ∂ₓx = −2r∂_r − (m+1)` | verified as a two-line consequence; not displayed there in this form |
| `D(xP_k) = −(2k+m+1)P_k` for `P_k ∈ M⁺(k;V)` | [DSS92, II.1.12.1, Corollary 1 (i), p. 219]; [BCRS89, p. 299] | verified — `n = m + 1` |
| `[E, X] = X`, `[E, D] = −D` | — | elementary consequences of homogeneity; [DSS92, p. 220] uses Euler's formula `E(x^s P_k) = (k+s) x^s P_k` but displays no commutator; kept unattributed |
| The constants `D(x^{2j+1}M) = −(2k+n+2j)x^{2j}M`, `D(x^{2j+2}M) = −(2j+2)x^{2j+1}M` for `M` monogenic of degree `k` (`polynomialDirac_polynomialPositionPower_odd_even`) | [DSS92, II.1.12.1, Proposition 3 (ii), pp. 218–219] (`∂ₓ(x^s P_k) = −s x^{s−1}P_k` for `s` even, `−(s+2k+m) x^{s−1}P_k` for `s` odd) | verified — same constants with `n = m + 1` |
| The Fischer form on Clifford-valued polynomials `⟨R¹,R²⟩_k = [R̄¹(∂)R²]₀`, `⟨xR_{k−1}, R_k⟩ = −⟨R_{k−1}, ∂R_k⟩`, `P(k) = M⁺(k) ⊕ xP(k−1)` orthogonal, and `P(k;V) = ⨁_s x^s M⁺(k−s;V)` uniquely (`cliffordFischerInner_polynomialPosition`, `homogeneousCliffordFischer_reconstruction_classical`) | [DSS92, II.1.10, Theorem 1.10.1, Lemma 1.10.2, Corollary 1.10.3, Theorem 1.10.4, Corollary 1.10.5, pp. 204–207] | verified — on `R^{m+1}` with `∂ₓ` there, on `R^n` with `D̲` here; the scalar part `[·]₀` is taken there (`W14`) |
| The Fischer dual `p(∂)` as an operator (`fischerOperator`) | [BCRS89, §1, p. 297: "`f(∂_x)` is the differential operator obtained by substituting `∂_{x_i}` for `x_i` in `f`"] | verified |
| Right monogenicity `fD = 0` and the left/right duality | [DSS92, II.0.1.3, Remark (3), p. 138]; [BDS82, 8.3, Definition, p. 46] (`fD = 0`, the right action of `D` spelled out on p. 46) | verified |
| Clifford-valued distributions and `Df = g` for distributions | [BDS82, 4.3–4.4, p. 26; 5.5, p. 33; 6.2, p. 34] (the left `A`-distributions `V*_{(l)}(Ω;A)`, `S*_{(l)}`, `E*_{(l)}` as duals of the left `A`-modules of test functions, with `⟨∂^α T, φ⟩ = (−1)^{\|α\|}⟨T, ∂^α φ⟩`); [BDS82, 17.3 (ii) and 17.4.1–17.4.2, pp. 144–145] (`T ∈ V*_{(l)}(Ω;A)` is a solution of `D` iff `DT = 0`; for smooth `f`, `⟨Df, φ⟩ = −⟨f, φD⟩`, so the distributional and the classical `D` agree; distributional solutions are smooth); [BDS82, 19.2–19.4, pp. 161–162] (`Df = g` solvable in each of the three spaces) | verified — on `Ω ⊂ R^{m+1}` there, on `R^n` here; the distributional Dirac operator of this library is pinned at the definition level (17.3 (ii) with 4.4) and its agreement with the smooth operator to 17.4.1 |
| Clifford-valued distributions: the test functions `D(Ω;A) = ∏_A D(Ω;ℝ)` with the classical inductive-limit topology, and their dual `D*_{(l)}(Ω;A)`, the *left `A`-distributions* (`CliffordDistribution n`, on `Ω = ℝⁿ`) | [BDS82, 4.1–4.3, pp. 25–26] | verified — the book's test functions are `A`-valued and its distributions left `A`-linear functionals on them; this library's are real-linear maps on real-valued test functions with values in the coordinate space `Finset (Fin n) → ℝ`, which is the restriction of the former to real test functions, and the two multiplications agree on it |
| The derivative by duality `⟨∂^α T, φ⟩ = (−1)^{\|α\|}⟨T, ∂^α φ⟩`, and for a *hypercomplex differential operator with constant coefficients* `P(D) = ∑ λ_α ∂^α`, `λ_α ∈ A`, the action `P(D)T = ∑ ∂^α(λ_α T)` on left `A`-distributions (`Distribution.lineDerivCLM`; `distributionalDirac n = ∑ᵢ mapCLM(eᵢ·) ∘ lineDerivCLM(εᵢ)`) | [BDS82, 4.4, pp. 26–27] | verified — the distributional Dirac operator is that definition for `P(D) = D = ∑ eᵢ∂ᵢ`, with `λ_α T` realized by `mapCLM`; the book displays the general `P(D)` and does not name `D` on distributions there |
| The embedding `⟨f, φ⟩ = ∫_Ω φ(x) f(x) dx` of `L¹_loc(Ω;A)` into the left `A`-distributions (`cliffordOfFun`, `cliffordOfFun_apply`) | [BDS82, 4.5, p. 28] | verified — for locally integrable `f` there, for smooth `f` here |
| The embedding is injective on smooth functions (`cliffordOfFun_injective`) | [Sch66, I §1, p. 18] (a function summable on every compact set and its measure `μ(φ) = ∫ f φ dx`, (I, 1; 8), correspond one-to-one, up to null sets) and [Sch66, I §2, Théorème III, p. 25] (a distribution defined by a measure determines the measure; with (I, 2; 12), p. 26, a locally summable function is a distribution) — the reference [BDS82, 4.7, p. 31] gives for the classical theory | verified — complex-valued there, `Finset (Fin n) → ℝ`-valued here, which is componentwise; the book identifies almost-everywhere equal functions and calls a class continuous if it has a continuous member (p. 19), and the upgrade to pointwise equality of continuous functions (`Continuous.ae_eq_iff_eq`) is this library's |
| The dual derivative extends the classical one (`lineDerivCLM_cliffordOfFun`) | [Sch66, II §1, eqs. (II, 1; 1)–(II, 1; 6), pp. 34–35] (for `f` continuous with continuous partial derivatives, integration by parts against a compactly supported `φ` gives `∂f/∂x_k (φ) = −f(∂φ/∂x_k)`, (II, 1; 4); the derivative of a distribution is defined by that formula, (II, 1; 6)) | verified — `C¹` there, smooth here, and in a coordinate direction; the sign is the book's |
| Monogenic ⇒ harmonic (`Monogenic.harmonic`, `homogeneousMonogenic_harmonic`, `SmoothMonogenic.harmonicAt`) | [BDS82, 8.4, p. 47] (`DD̄ = D̄D = Δ_{m+1}e₀`, hence harmonic, `C^∞` and real-analytic); [DSS92, II.0.2.2, p. 148]; [BCRS89, §2, p. 299] (components harmonic since `D² = −Δ`) | verified — the books argue through `D̄` on `R^{m+1}`, [BCRS89] through `D² = −Δ` on `Rⁿ`, which is this library's route; the books' `DD̄ = D̄D` is proved too, for the CK operator (`ckDirac_ckConjugateDirac`) |
| Monogenicity of a `C¹` function, and its smoothness (`SmoothMonogenic` requires smoothness) | [BDS82, 8.3, Definition, p. 46] (`f ∈ C¹(Ω;A)` with `Df = 0`) and 8.4, p. 47 (such `f` is `C^∞`) | verified — the library's smooth definition agrees with the book's `C¹` one because of 8.4 |
| `x² = −\|x\|²` for a vector `x` (`polynomialPosition_sq_eq_neg_radiusSquared`) | [DSS92, I.1.10.3, p. 73] (`x² = B(x,x) = −∑ xⱼ²` in `R_{0,n}`); [BCRS89, §2, p. 299] (`x² = −r²`) | verified — the operator form, multiplication by the scalar `−\|x\|²`, is this library's |
| The homogeneous spaces `P_k`, `M_k`, `H_k` (`homogeneousCliffordSubmodule`, `homogeneousMonogenicSubmodule`, `homogeneousHarmonicSubmodule`) | [BCRS89, §1, p. 297] (real `𝒫_k`, `ℋ_k`) and §2, p. 299 (`R_n`-valued `𝒫_k`, `𝓜_k`); [DSS92, II.1.2, Remark (4.2), p. 158] (`H(k;V) = H(m+1;k) ⊗ V`) | verified — [BCRS89]'s `ℋ_k` is scalar-valued; the Clifford-valued harmonic space is [DSS92]'s |
| `M_k ⊆ H_k` (`homogeneousMonogenic_harmonic`) | [BDS82, 11.2.1, p. 67] (an inner spherical monogenic is an `A`-valued spherical harmonic of the same order) | verified — on `R^{m+1}` |
| `X M_k ⊆ H_{k+1}` (`polynomialPosition_of_homogeneous_monogenic_harmonic`) | [BCRS89, §2, pp. 299–300] (`h_j = m_j + x m_{j−1}` harmonic, from `D(x m_{j−1}) = (2 − n − 2j) m_{j−1}`) | verified — same setting |
| The CK extension from [BDS82]'s side: existence, uniqueness, the explicit series and right linearity (`ckExtension`, `ckExtension_unique`, `ckDirac_ckExtension`) | [BDS82, 14.2, pp. 108–110] (existence), 14.4, p. 110 (uniqueness), 14.5, p. 111 (definition), 14.7, p. 111 (`(f + gλ)* = f* + g*λ`), 14.8, p. 111, proof p. 112 (`f* = ∑_k (−1)^k D̄[x₀^{2k+1}/(2k+1)! Δ^k f]`, `Df* = 0` by telescoping) | verified — analytic `f` there, polynomial here; expanding 14.8 gives `∑_j (−x₀)^j/j! D̲^j f` by `D̲² = −Δ`, this library's series; the coefficient recurrence is not displayed there |
| Left monogenics form a right module, and CK is right Clifford-linear (`polynomialRightMul_polynomialDirac`, `ckExtension_ckRightMul`) | [BDS82, 8.4, p. 47] and 11.2.2, pp. 67–68 (`P^k_{(r)}` a right `A`-module); 14.7, p. 111; [DSS92, II.1.2, Remarks (2)–(3), p. 158] | verified — `D(fa) = (Df)a` is used there, not displayed |
| `zᵢ = CK(xᵢ) = xᵢ − x₀eᵢ`, `CK(xᵢxⱼ) = ½(zᵢzⱼ + zⱼzᵢ)`, `CK(xᵢ²) = zᵢ²` (`ckFueterVariable_eq_ckExtension_coordinate`, `ckExtension_coordinate_eq_spatial_sub_time_generator`, `ckFueterPolynomial_pair_eq_ckFueterMonomial`) | [BDS82, 14.13.2, p. 113] (`zᵢ = xᵢe₀ − x₀eᵢ`, and the two products); [DSS92, II.0.2.4, Example (2), p. 153] (`CK(xᵢ^k) = zᵢ^k`) | verified — with `e₀` the identity |
| Two-sided monogenicity of `zᵢ` and of the symmetrized `V` (`Polynomial/TwoSided.lean`, `Examples/TwoSided.lean`) | [BDS82, 11.2.2–11.2.3, p. 68]; [DSS92, II.1.5, Remark 1.5.2 (2), pp. 173–174] | verified for the examples — neither book names a two-sided space |
| The angular operator `Γ = −XD − E`, `2Γ = n − (XD − DX)`, its eigenvalues `−k` and `k + n − 1` on `X^{2j}M_k` and `X^{2j+1}M_k`, and the converse: a joint eigenvector of `E` and `Γ` is a single piece `X^s M` (`polynomialAngular`, `polynomialAngular_two_smul`, `polynomialAngular_polynomialPositionPower`, `exists_eq_polynomialPositionPower_of_eigen`) | [DSS92, II.1.12.1, eq. (1.39)(iv), p. 215; Corollary, p. 217; Proposition 3 (i), p. 218; Proposition 4, p. 220] | verified — on `R^n` with `D̲` here, `R^{m+1}` with `∂ₓ` there |
| The Laplace–Beltrami operator on polynomials, `\|x\|² Δ = E(E + n − 2) + Δ_S`, and `Δ_S = ((n − 2) − Γ) Γ` on all Clifford-valued polynomials; `Δ_S h = −k(k + n − 2) h` for `h` homogeneous harmonic of degree `k`, on `\|x\|^{2j} h`, and after restriction to `S^{n−1}` (`polynomialRadiusSquared_polynomialLaplacian`, `polynomialLaplaceBeltrami_eq_angular`, `polynomialLaplaceBeltrami_of_mem_homogeneousHarmonicSubmodule`, `scalarLaplaceBeltrami_scalarFischerAssembly`, `scalarSphereRestrict_scalarLaplaceBeltrami_of_harmonic`) | [DSS92, II.0.1.4, (0.15)–(0.16), pp. 139–140; II.1.11.4, p. 213]; [BDS82, 11.1.3 and 11.2.1, p. 67] | verified — on `R^n` here, `R^{m+1}` and `S^m` there, `n = m + 1`; `r∂_r` read as `E`, so (0.15) times `r²` is the definition; two misprints in the sources, neither affecting a stated result, recorded in the audit |
| `Δ_S` on the sphere: `(Δ_S p)\|_S` depends only on `p\|_S`, so `Δ_S` acts on the restrictions of polynomials, with `Δ_S Y = −k(k + n − 2) Y` on the restricted harmonics of degree `k` (`sphereRestrict_polynomialLaplaceBeltrami_eq_of_sphereRestrict_eq`, `sphereLaplaceBeltrami`, `sphereLaplaceBeltrami_rangeRestrict_of_mem_homogeneousHarmonicSubmodule`, `scalarSphereLaplaceBeltrami_rangeRestrict_of_mem_scalarHarmonicSubmodule`) | [BDS82, 11.1.3 and 11.2.1, p. 67] (`Δ*_{m+1} S_k(ω) = (−k)(k + m − 1) S_k(ω)` for the surface spherical harmonics and the surface inner spherical monogenics) | verified — on `S^{n−1}`, `n = m + 1`; the source's `Δ*_{m+1}` acts on functions on the sphere, here on restrictions of polynomials, on which it is shown to be well defined |
| `D D̄ = D̄ D = Δ_{n+1}` for the CK operator, so CK-monogenic polynomials are harmonic in `n + 1` variables (`ckDirac_ckConjugateDirac`, `ckConjugateDirac_ckDirac`) | [BDS82, 8.4, p. 47]; [DSS92, II.0.1.4, p. 139] | verified |
| Every harmonic polynomial on `R^{n+1}`, `n ≥ 1`, is the scalar part of a CK-monogenic polynomial, by the source's radial-integral formula (`exists_ckDirac_eq_zero_ckScalarPart_eq`, `ckHarmonicLift`) | [BDS82, 8.6, Proposition, p. 48] | verified — on polynomials, where the integral is `1/(k + m − 1)` on degree `k`; the source's `m ≥ 1` is shown necessary; the analogue for `D = ∑ eᵢ∂ᵢ` on `R^n`, `n ≠ 1` (`exists_polynomialDirac_eq_zero_polynomialScalarPart_eq`), is not in the source |
| The CK extension of `x^s P_k`, and the homogeneous CK-monogenics as `⨁_s CK(x^s M_{d−s})` (`ckExtension_polynomialPositionPower`, `iSup_ckPositionMonogenicPiece`, `ckPositionMonogenicPiece_iSupIndep`) | [DSS92, III.2.2, Theorem 2.2.1, p. 312; Theorem 2.2.3 (i), p. 315] | verified — 2.2.1 in series form and, for `n + 2k ≥ 2`, in the source's Gegenbauer form (`ckExtension_polynomialPositionPower_eq_ckGegenbauerExtension`, with the constants `A_k^s` of Remark 2.2.2 (1), p. 314) |
| The one-variable Gegenbauer polynomials `C_k^μ` by their recurrence; the explicit sum, leading coefficient, parity, derivative and differential equation (`gegenbauerPolynomial_recurrence`, `gegenbauerPolynomial_eq_sum`, `leadingCoeff_gegenbauerPolynomial`, `gegenbauerPolynomial_eval_neg`, `derivative_gegenbauerPolynomial`, `gegenbauerPolynomial_differentialEquation`), and the identification with the explicit sum of `CK/Gegenbauer.lean` (`gegenbauer_eq_gegenbauerPolynomial`) | [DLMF, (18.9.1) and Table 18.9.1; (18.5.10); Tables 18.3.1, 18.6.1, 18.8.1; (18.9.19)]; [DSS92, III.1.1, p. 282] takes them as known; [DSS92, III.2.2, proof of Theorem 2.2.1, p. 313] for the equation, whose last sign is misprinted (`gegenbauerPolynomial_one_not_printedEquation`) | verified |
| The orthogonality of the `C_k^μ` on `[−1, 1]` for `(1 − t²)^{μ−1/2}`, `μ > −1/2`, and their norms `2^{1−2μ} π Γ(k+2μ)/((k+μ) Γ(μ)² k!)`, `μ ≠ 0` (`integral_gegenbauerPolynomial_mul_gegenbauerPolynomial`, `integral_gegenbauerPolynomial_sq`), with `h_0 = √π Γ(μ+1/2)/Γ(μ+1)` (`integral_gegenbauerWeight`) | [DLMF, (18.2.1), (18.2.5), Table 18.3.1] | verified |
| Clifford–Gegenbauer polynomials `C^α_s(P_k) = D_α ⋯ D_{α+s−1} P_k`, `D_α = −2(α + 1)x + (1 + x²)∂`: closed form, dimension shift, Dirac derivative and differential equation (`cliffordGegenbauer`, `cliffordGegenbauer_eq_gegenbauerSum`, `cliffordGegenbauer_eq_aeval_gegenbauerRadial`, `polynomialDirac_cliffordGegenbauer_succ`, `cliffordGegenbauerStep_polynomialDirac_cliffordGegenbauer`); the ball pairing, adjointness, orthogonality and norms (`gegenbauerInner_eq_smul_sphereInner`, `gegenbauerInner_cliffordGegenbauerStep`, `gegenbauerInner_cliffordGegenbauer_eq_zero`, `gegenbauerInner_cliffordGegenbauer_two_mul_self_eq_gamma`) | [DSS92, III.1.1.2, Proposition 1, p. 285; III.1.1.3, (1.5)–(1.6) and Proposition 1, pp. 285–286; III.1.1.4, (1.7)–(1.22), Theorems 1–5, pp. 286–296; III.1.1.5, Theorem 2, pp. 300–301]; [DLMF, (18.5.7)] for the Jacobi form | verified, read on the page images — except Theorem 5, whose `(−1)^p` is wrong, the recurrence on p. 288 (`n − m − 1`), and (1.26), which sets the sphere integral to the area; the adjointness is proved for polynomials, not by Stokes' theorem |
| The completeness of the Clifford–Gegenbauer polynomials: `L²(B(1); (1 − \|x\|²)^α; Cl_{0,n})`, `α > −1`, with inner product `[⟨P, Q⟩_α]₀` on polynomials, is the Hilbert sum of the `C^α_s(M_k)` (`inner_ballRestrictL2`, `denseRange_ballRestrictL2`, `iSup_cliffordGegenbauerSubmodule_eq_top`, `cliffordGegenbauerL2_isHilbertSum`) | [DSS92, III.1.1.5, Theorem 1, p. 299, with the radial spaces of p. 298] | verified, read on the page images; the proof differs — polynomial density and the triangular closed form in place of the Jacobi polynomials |
| The completeness of the `C_k^μ` in `L²((−1, 1), (1 − t²)^{μ−1/2} dt)`, `μ > −1/2`, `μ ≠ 0`, and the Hilbert basis `C_k^μ/√h_k` (`span_gegenbauerLp_closure_eq_top`, `gegenbauerHilbertBasis`); the Legendre polynomials `P_k = C_k^{1/2}`, through mathlib's `shiftedLegendre` (`gegenbauerPolynomial_half_eq_shiftedLegendre`, `gegenbauerPolynomial_half_eval_one_add`) | [DLMF, §18.2(viii); (18.7.9), (18.7.10)] | verified — mathlib's `shiftedLegendre k` is `(−1)^k` times DLMF's `P*_k` |
| Rodrigues' formula `(−2)^k (μ + 1/2)_k k! (1 − t²)^{μ−1/2} C_k^μ = (2μ)_k dᵏ/dtᵏ (1 − t²)^{k+μ−1/2}` on `(−1, 1)`, every real `μ`, divided out where `(μ + 1/2)_k ≠ 0`; `μ = m + 1/2` in `ℝ[X]`, Legendre `P_k = (2^k k!)⁻¹ dᵏ/dtᵏ (t² − 1)^k`, Chebyshev `dᵏ/dtᵏ (1 − t²)^{k−1/2} = (−2)^k (1/2)_k (1 − t²)^{−1/2} T_k`; `dʲ/dtʲ C_{k+j}^μ = 2^j (μ)_j C_k^{μ+j}` (`gegenbauerPolynomial_rodrigues_mul`, `gegenbauerPolynomial_eq_rodrigues`, `gegenbauerPolynomial_rodrigues_nat`, `gegenbauerPolynomial_half_eq_rodrigues`, `rodriguesPolynomial_chebyshev_T`, `iterate_derivative_gegenbauerPolynomial`) | [DLMF, (18.5.5), Table 18.5.1, (18.9.19), (18.9.20), (18.7.4)] | verified |
| The Rodrigues and derivative formulas of the Legendre polynomials `L_{k,m+1}`: `L_{k,m+1} = (−1/2)^k Γ(m/2)/Γ(k + m/2) (1 − t²)^{(2−m)/2} dᵏ/dtᵏ (1 − t²)^{k+(m−2)/2}` and `L_{k−j,2j+m+1} = N(m+1, k)/N(2j+m+1, k−j) · Γ((m+1)/2)/Γ(j + (m+1)/2) · 2^{−j} L_{k,m+1}^{(j)}` (`gegenbauerPolynomial_div_eval_one_eq_rodrigues`, `chebyshev_T_eq_rodrigues`, `gegenbauerPolynomial_div_eval_one_eq_iterate_derivative`, `gegenbauerPolynomial_div_eval_one_eq_iterate_derivative_chebyshev_T`) | [BDS82, 11.1.2, p. 66] | verified — the source's `Γ(n/2)` is `Γ(m/2)` and its exponent `(k + (m − 2))/2` is `k + (m − 2)/2` (`gegenbauerPolynomial_div_eval_one_ne_printedRodrigues`); `L_{k,m+1} = C_k^{(m−1)/2}/C_k^{(m−1)/2}(1)` for `m ≥ 2`, `T_k` for `m = 1` |
| Clifford–Hermite polynomials `H_s(P_k) = (x − D)^s P_k`: closed form, leading coefficient `1`, `D H_{s+1} = −C(s+1) H_s`, the differential equation, `H_{2p+1,k} = x H_{2p,k+1}`, the dimension shift `H_{s,n,k} = H_{s,n+2k,0}` (`cliffordHermite_eq_hermiteSum`, `polynomialDirac_cliffordHermite_succ`, `polynomialDirac_sub_polynomialPosition_cliffordHermite`, `hermiteOddSum_eq_polynomialPosition`, `hermiteCoeff_eq_ascPochhammer`, `cliffordHermite_eq_aeval_hermiteRadial`) | [DSS92, III.1.2.3, (1.28), Theorems 2 (ii) and 4, the Corollary to Theorem 1, Remarks (2)–(3), pp. 304–306; III.1.2.4, Theorem 2 and Corollary (i), p. 309] | verified, read on the scan — except III.1.2.4, Theorem 2, whose `(−2)^p` contradicts the book's own definition and `b(n, m, k) = 1` (p. 305); the library proves the `2^p` form and a witness (`Examples.cliffordHermite_two_polynomialOne`) pins the sign |
| The Gaussian inner product `⟨f, g⟩ = ∫ f̄ g e^{x²/2}`, `D₊ = D − x` adjoint to `D`, orthogonality of the `H_s(P_k)` and the norm recursion (`gaussianInner`, `hermiteInner_dirac_sub_position`, `hermiteInner_cliffordHermite_eq_zero`, `hermiteInner_cliffordHermite_self`) | [DSS92, III.1.2.1–III.1.2.3, pp. 304–307: the inner product, Proposition 1, Theorem 3, the proof of Theorem 6] | verified, read on the scan (the overbar of the inner product checked on the page image); proved for real Clifford-valued polynomials, where the source takes `V = C` or spinor-valued functions |
| The closed-form norms `γ_{s,n,k} = ⟨H_s(P_k), H_s(P_k)⟩`: `2^{2p+n/2+k} p! π^{n/2} Γ(n/2+k+p)/Γ(n/2)` for `s = 2p`, `2^{2p+n/2+k+1} p! π^{n/2} Γ(n/2+k+p+1)/Γ(n/2)` for `s = 2p + 1` (`hermiteInner_cliffordHermite_self_eq_smul_sphereInner`, `hermiteInner_cliffordHermite_two_mul_self`, `hermiteInner_cliffordHermite_two_mul_add_one_self`, `hermiteInner_cliffordHermite_one_self`) | [DSS92, III.1.2.3, Theorem 6 and its proof, pp. 306–307] | verified, read on the page images (the formulas are not in the text layer); the library keeps the sphere integral `∫ P̄_k P_k dσ` where the source's evaluation of `γ_{0,m,k}` tacitly sets it to the area `2π^{m/2}/Γ(m/2)`, and with that normalization the constants agree; the source states its recursion for Hermite index `n > 1` (its `n` is the library's `s`), and it holds from index `1` |
| `D₊ = e^{−x²/2} ∂ e^{x²/2} = ∂ − x` and Rodrigues' formula `H_s(P) = e^{−x²/2}(−∂)^s(e^{x²/2} P)`, with `x² = −\|x\|²` (`smoothDirac_gaussian_smul`, `cliffordPolynomialRealize_cliffordHermite_eq_rodrigues`) | [DSS92, III.1.2.2, p. 304; III.1.2.3, Theorem 1, p. 305] | verified, read on the scan — stated there for inner spherical monogenics, proved here for every Clifford polynomial |
| `Γ` on inner and outer spherical monogenics: eigenvalues `−k` and `k + n − 1` (`smoothAngular_realize_of_mem_homogeneousMonogenic`, `smoothAngular_of_isOuterSphericalMonogenic`), via `DX + XD = −2E − n` and Euler's identity on smooth functions | [DSS92, II.1.12.1, (1.39)(iv), Propositions 1 and 3, pp. 215–219] | verified for the inner case (Proposition 3 (i), `s = 0`); the outer case is not stated in the source and is derived here, with `k + m` of Proposition 3 (i) for odd `s` as the analogous value |
| The Cauchy kernel `x/\|x\|ⁿ` is left and right monogenic, hence harmonic, off the origin, and for `n ≥ 2` vanishes at infinity (`smoothTwoSidedMonogenicOnNhd_cauchyKernel`, `tendsto_cauchyKernel_cocompact`) | [DSS92, II.0.2.2, (1), p. 146]; [BDS82, 8.8 (i), pp. 50–51] (its `D` on `R^{m+1}`, with `x̄`) | verified — the source's kernel is `x̄/(A_n\|x\|ⁿ)`, so this one is `−A_n` times it; `DE = δ`, property (4), is the next row |
| The normalized kernel `E = −x/(A_n\|x\|ⁿ)`, `A_n = σ(S^{n−1})`, is locally integrable, and `DE = ED = δ` distributionally for `n ≥ 1`; `D(x/\|x\|ⁿ) = −A_n δ` for every `n` (`locallyIntegrable_cliffordCoordinates_cauchyKernel`, `distributionalDirac_cliffordOfFun_fundamentalSolution`, `distributionalRightDirac_cliffordOfFun_fundamentalSolution`, `distributionalDirac_cliffordOfFun_cauchyKernel`) | [DSS92, II.0.2.2, (3)–(4), p. 146]; [BDS82, 8.8 (ii), pp. 50–51] (`E ∈ L¹_loc`, `DE = ED = δ` for its `D` on `R^{m+1}`, as left and as right `A`-distribution) | verified — with [DSS92]'s kernel and operator, `m + 1 = n`; the book's `A`-valued test functions and `A`-distributions are read on real test functions as in the distribution rows above, and `δ` is `φ ↦ φ(0) · 1`; the proof regularizes the kernel instead of the book's integration by parts on `\|x\| > ε` |
| `Δ(xf) = 2Df + xΔf`, hence `Df = 0 ⟺ Δf = 0 ∧ Δ(xf) = 0`, on polynomials and on smooth functions, globally and on an open set (`polynomialMonogenic_iff_harmonic_and_position`, `smoothMonogenicOnNhd_iff_harmonic_and_position`) | [DSS92, II.0.2.5, eq. (0.24), p. 155] | verified — stated there for `C²(Ω;V)`, here for `C^∞` |
| Reflections `R_w f(x) = w f(w x w)` in a hyperplane through the origin or through any point, and the `Spin` action `L(s) f(x) = s f(s̄ x s)` for every `s` in mathlib's `spinGroup`, preserve monogenicity (`polynomialMonogenic_spinActionLinear`, `SmoothMonogenic.smoothSpinAction`, `SmoothMonogenicOnNhd.smoothHyperplaneReflection`) | [DSS92, II.1.9.1, p. 201] | verified — the sign of `w x w` is this library's, derived from the polar form (`cliffordSandwich_standardBasisVector`) |
| `[D, L(s)] = [X, L(s)] = 0` for every `s ∈ spinGroup` (`polynomialDirac_spinSubst`, `polynomialPosition_spinActionLinear`, `smoothDirac_smoothSpinAction`, `smoothPosition_smoothSpinAction`) | [DSS92, II.1.12.2, Proposition 1, p. 221] | verified — stated there for `Spin(m + 1)`; the orthogonality of the conjugation matrix it needs is proved here |
| The inversion `I*f(x) = x/\|x\|ⁿ · f(x/\|x\|²)` preserves monogenicity, `I*² = −1`, and for `n ≥ 2` `I*f → 0` at infinity (`SmoothMonogenicOnNhd.smoothInversion`, `smoothInversion_smoothInversion`, `tendsto_smoothInversion_cocompact`) | [DSS92, II.1.9.2, eq. (1.31), pp. 201–202]; [DSS92, II.0.2.5, Theorem, p. 155] (for the conjugated inversion (0.23), to which p. 202 refers) | verified — proved directly, not through the source's Kelvin-transform argument |
| Kelvin's formula `Δ(K u) = \|x\|⁻⁴ K(Δu)` for the Kelvin transform `K[u](x) = \|x\|^{2−n} u(x/\|x\|²)`, `K` an involution preserving harmonicity on open sets off the origin (`smoothLaplacian_kelvinTransform_apply`, `kelvinTransform_kelvinTransform`, `kelvinTransform_smoothLaplacian_eqOn_zero`) | [DSS92, II.0.2.5, p. 155] (`Δₓu(x) = \|x'\|^{m+3} Δ_{x'}[\|x'\|^{1−m} u(x'/\|x'\|²)]`, `m ≥ 2`) | verified — on the page image; `n = m + 1`, here for every `n`, with `u` only `C²` near the inverted point; the harmonicity statement is local, for any open set off the origin, where the source's is for a ball and adds a limit at infinity |
| The radial-power lemma `Δ(\|x\|^a h) = \|x\|^a Δh + a(a + n − 2 + 2k) \|x\|^{a−2} h` for `h` homogeneous of degree `k`; the outer spherical harmonics `\|x\|^{2−n−2k} h_k`, harmonic off the origin, `\|x\|^a h_k` harmonic there exactly for `a ∈ {0, 2 − n − 2k}`, and `dim = dim H_k` for `n ≥ 1` (`smoothLaplacian_rpow_smul_of_homogeneous`, `smoothLaplacian_outerSphericalHarmonic`, `smoothLaplacian_rpow_smul_eqOn_zero_iff`, `finrank_outerSphericalHarmonic`) | classical | classical |
| Outer spherical monogenics — monogenic off the origin, homogeneous of degree `−(k + n − 1)` — and `I*` as a linear isomorphism `M⁺(k) ≃ M⁻(k)` with `dim M⁻(k) = dim M⁺(k)` (`IsOuterSphericalMonogenic`, `smoothInversionLinear_injective`, `smoothInversionLinearEquiv`, `finrank_outerSphericalMonogenic`) | [DSS92, II.1.1, Definition (2), p. 157]; [DSS92, II.1.2, Remark (5), p. 159] | verified — both halves of Remark (5), the converse for `n ≥ 2` only, by a different route (no polar coordinates, no Theorem 0.2.12); for `n = 1` it is false (`not_surjective_smoothInversionLinear_one`) |
| Reflection in the sphere of centre `u` and radius `R`, and the hyperplane reflection as its limit `R → ∞` (`SmoothMonogenicOnNhd.smoothSphereReflection`, `tendsto_smoothSphereReflection_atTop`) | [DSS92, II.1.9.2, pp. 201–202] | verified |
| The single `(p, w)` formula for oriented spheres and hyperplanes (`smoothSphericalReflection`, `SmoothMonogenicOnNhd.smoothSphericalReflection`, `tendsto_smoothSphericalReflection_zero`) | [DSS92, II.1.9.2, p. 202] | verified, with one sign corrected: the printed argument has `+ \|x\|² p w`, the source's own `T x` on the same page `− p \|x\|² w`, and only the latter reduces to the sphere reflection |
| Almansi for `D`: `D^m f = 0` iff `f = ∑_{j<m} x^j g_j` with `g_j` monogenic, uniquely; `ker D^m = ⨁_{j<m} x^j ker D` (`polynomialDiracIterate_eq_zero_iff_exists_almansi`, `almansi_unique`, `almansi_isInternal`) | [MR02, Theorem 2.1 and eq. (5), p. 1544] | verified — for polynomials, the source's `Ω` being any star-like domain |
| Almansi for `Δ`: `Δ^m p = 0` iff `p = ∑_{j<m} \|x\|^{2j} h_j` with `h_j` harmonic, uniquely (`scalarLaplacian_iterate_eq_zero_iff_exists_almansi`, `scalarAlmansi_unique`) | [MR02, §1, p. 1542] (Almansi's theorem, cited there from Aronszajn et al.) and eq. (7), p. 1545 | verified — for real polynomials; (7) prints `\|x\|^{2(k−1)}` for `\|x\|^{2(m−1)}` |
| Fischer's theorem for one homogeneous `p ≠ 0`: `f = pq + h` with `p(∂)h = 0`, uniquely, and `ℝ[x] = p ℝ[x] ⊕ ker p(∂)` (`exists_fischer_decomposition_all`, `fischer_decomposition_unique`, `isCompl_range_mulLeft_ker_fischerOperator`) | [Fis18, Einleitung II, p. 4] | verified — the case `k = 1` of the source's `f₁, …, f_k`, with real coefficients |
| Fischer's theorem for several homogeneous forms: `ℝ[x] = (f₁, …, f_k) ⊕ ⋂ᵢ ker fᵢ(∂)` (`isCompl_span_iInf_ker_fischerOperator`) | [Fis18, Einleitung II, p. 4] | verified — the case of real coefficients, where the source has complex coefficients and `f̄ᵢ(∂)` |
| Fueter–Sce for `zᵏ`: `(∂₀ + D) Δ_{n+1}^m (x₀ + x)ᵏ = 0` for `n = 2m + 1` (`ckDirac_ckLaplacian_iterate_ckPosition_pow`) | [DDG23, (1.2), p. 2; Theorems 3.2–3.3, p. 8] | verified — for the powers `zᵏ` on polynomials; the source's `m` is `n` here |
| Fueter–Sce closed form: `Δ^m(x₀ + x)^{s+2m} = c(m, s) · CK(x^s)`, `m ≥ 1` (`ckLaplacian_iterate_ckPosition_pow_eq_smul_ckExtension`) | — (not stated in this form in the read sources; [DDG23, Theorem 4.2, p. 9] gives the same polynomial through the generalized CK extension) | — |
| Sommen's generalization: `(∂₀ + D) Δ_{n+1}^{k+m} [(x₀ + x)ʲ Pₖ] = 0` for `n = 2m + 1` and `Pₖ` homogeneous monogenic of degree `k` (`ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift`) | [Som00, Theorem 1, p. 900; proof §3, p. 901] | verified — for the powers `zʲ` on polynomials; the source's `m` is `n` here |
| Fueter–Sce and Sommen for smooth axial data: `(∂₀ + D) Δ_{n+1}^{k+m} [(a(x₀, \|x\|²) + x b(x₀, \|x\|²)) Pₖ] = 0` for `n = 2m + 1`, `a`, `b` smooth with `a(x₀, r²) + i r b(x₀, r²)` holomorphic, on `ℝ^{n+1}` and on `{(x₀, x) : (x₀, \|x\|²) ∈ U}` (`smoothCKDirac_smoothCKLaplacian_iterate_smoothAxial`, `smoothCKDirac_smoothCKLaplacian_iterate_smoothAxialMul_polynomial`, `smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial`, `smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial`) | [DDG23, Theorem 3.2, p. 8]; [Som00, Theorem 1, p. 900; the Vekua system of degree `k`, p. 900; proof §3, p. 901] | verified — for `f` given through `a`, `b`; the Cauchy–Riemann equations on an open `U` of the `(x₀, \|x\|²)`-plane |
| The open sets `{(x₀, x) : (x₀, \|x\|²) ∈ U}`, `U` open, are exactly the open sets invariant under `O(n)` acting on `x`, and both theorems hold on every such set (`exists_isOpen_axialDomain_eq_iff`, `smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial_of_invariant`, `smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial_of_invariant`) | [DDG23, Theorem 3.2, p. 8] (`Ω₂ × S^{m−1} = {(x₀, x) : (x₀, \|x\|) ∈ Ω₂}`) | verified — the rotation-invariant description is not in the source |
| Sommen closed form: `Δ^{k+m}[(x₀ + x)^{s+2(m+k)} Pₖ] = c(m + k, s) · CK(xˢ Pₖ)`, `m + k ≥ 1`, nonzero for `Pₖ ≠ 0` (`ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_smul_ckExtension`, `ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_ne_zero`) | — (not in [Som00], which states monogenicity only) | — |
| The Laplacian is onto on real polynomials in `n ≥ 1` variables (`scalarLaplacian_surjective`) | [BDS02, proof of Theorem 1, p. 1559] (for `C^∞(Ω̃)`, citing Trèves) | verified that the source uses it; the polynomial case is proved here from the Fischer decomposition |
| Conjugate harmonics: `H = ∫₀^{x₀} U dt − h` with `Δₓh = ∂₀U(0, x)` is harmonic, `V = −D̲H` is harmonic and solves `∂₀V + D̲U = 0`, `D̲V + ∂₀U = 0`, and `U + V = D̄H` is monogenic, for `Cl_{0,n}`-valued `U`, `n ≥ 1` (`exists_ckConjugatePotential`, `exists_ckConjugateHarmonic`, `ckDirac_add_ckConjugateHarmonic`); the real case (`exists_harmonic_pderiv_none_eq_conjugatePotential`) | [BDS02, Theorem 1, p. 1559] and the system (7), p. 1558; [BDS02, Corollary 1, p. 1560] | verified — `Ω = R^{n+1}`, `x₀* = 0`; the source's `U + e₀V` is stated as the system (7), `e₀` not being available |
| A paravector `f₀ + ∑ⱼ eⱼfⱼ` is monogenic iff `(f₀, −f₁, …, −fₙ)` solves the Riesz system `div = 0`, `curl = 0` (`ckDirac_ckParavectorField_eq_zero_iff`) | [Del07, (1.2)–(1.4), pp. 1048–1049]; [BDS02, (1), p. 1554, and p. 1557] | verified — with `e₀` read as the identity, as in [BDS82, 8.1] |
| `D̄` is a linear isomorphism from the solid harmonics of degree `k + 1` onto the paravector-valued homogeneous monogenics of degree `k`, with the potential `(k + 1)⁻¹∑_v x_vF_v` (`solidHarmonicEquivParavectorMonogenic`, `exists_ckConjugateDirac_eq_ckParavectorField`, `ckGradient_rieszPotential`) | [Del07, p. 1050, Lemma 2.1, p. 1052, and (2.2), p. 1051] | verified — proved through (2.2), not through the source's induction on the dimension |

Conventions to carry when comparing statements. [BDS10] works in the *complex* Clifford
algebra with spinor-valued polynomials, this library in the real `Cl_{0,n}` with
Clifford-algebra-valued ones, and writes `m` for the dimension where this library writes `n`.
[BCRS89] matches this library's polynomial layer exactly: the real algebra `R_n`,
Clifford-valued polynomials, `x = ∑ eᵢxᵢ` and `x² = −r²`. [DSS92] works on `R^{m+1}` in the
complex algebra generated by `(e₀, …, e_m)`; its Dirac operator `∂ₓ` includes `e₀∂_{x₀}`, its
Cauchy–Riemann operator (0.10) is this library's `ckDirac`, its `∂_{\underline x}` on `R^m`
is this library's `polynomialDirac`, and its Fueter polynomial is `CK(x^α/α!)`, `1/α!` times
this library's. [BDS82] works in the real `A = C(V_{n,0})` (1.10) on `Ω ⊂ R^{m+1}` with
`m ≤ n` and `e₀` the identity (1.3, 8.1), this library's CK setting; its `z_l = x_l e₀ − x₀ e_l`
(11.2.2) is this library's `ckFueterVariable`, and its `V_{l₁…l_k}` is `CK(x^α/α!)`, the same
`1/α!` normalization as [DSS92].

## AI-assisted development

AI tools were used extensively during implementation and proof engineering, including code generation, proof search, refactoring, and documentation assistance; the models used were Anthropic's Claude Opus 5, Claude Opus 5.5 and Claude Fable 5.1, through Claude Code. Responsibility for the mathematical content remains with the author: theorem statements, conventions, assumptions, coefficient models and publication-level claims are the author's, and Lean provides machine-checked verification of the formal proofs. What that verification does **not** cover is whether a formal definition means what its classical name suggests, which is the subject of the theorem/reference audit. The thirteen references above have been read, and the statements each covers are pinned in the reference key; for [Sch66], the reference [BDS82] gives for the classical theory of distributions, these are the two classical facts the distribution layer proves.

## Build

The project uses Lean `v4.34.0` and pins mathlib to a compatible revision in `lakefile.lean` and `lake-manifest.json`.

```bash
lake build
```

The repository maintains a zero-`sorry`, warning-free build on `main`, and this is enforced rather than merely intended. The library is built with `warningAsError`, so any Lean warning fails the build, and continuous integration additionally rejects any occurrence of `sorry` or `admit` in the sources.

Note that because the mathlib revision is pinned exactly, a deliberate mathlib bump that introduces new deprecations will fail the build until those are addressed.

## Citing

Cite the library by its Zenodo concept DOI, [10.5281/zenodo.22814355](https://doi.org/10.5281/zenodo.22814355), which always resolves to the latest version; the Zenodo record lists every version with its own version DOI, for a citation that must name one tree. `CITATION.cff` carries the concept DOI and this archive's version number, in machine-readable form.

## License

Released under the Apache 2.0 license. See `LICENSE`.