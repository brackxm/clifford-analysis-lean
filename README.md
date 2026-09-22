# Clifford Analysis in Lean

A Lean/mathlib formalization of foundational **Euclidean Clifford analysis**, developed from an abstract Dirac-operator factorization through Fischer decomposition, polynomial Cauchy–Kovalevskaya extension, constructive polynomial monogenic bases, and the first smooth Euclidean realization bridge. The polynomial operator algebra is proved alongside these rather than underneath them — see the note on its bullet below.

This release formalizes:

- the abstract algebraic identity $D^2=-\Delta$ for commuting coordinate operators and a negative orthonormal Clifford frame;
- the canonical Euclidean Clifford frame on `Fin n → ℝ`;
- Clifford-valued multivariate polynomials and their coordinate derivatives;
- homogeneous polynomial, harmonic, and monogenic pieces;
- the Euler and position-vector operators and the polynomial operator algebra $X^2=-|x|^2$, $DX+XD=-2E-n$, $[E,X]=X$, and $[E,D]=-D$, stated in this repository's conventions — the first two flip sign under the opposite quadratic form, and $X^2=-|x|^2$ holds by definition of $|x|^2$ (the earned content is `polynomialRadiusSquared_tmul`). **These are terminal results, not foundations**: `Polynomial/OperatorRelations.lean` is imported only by the root aggregator `CliffordAnalysis.lean`, which lists every module and builds on none, and no declaration of it is used anywhere else in the library. Nothing below is built on them;
- homogeneous harmonic and full homogeneous Fischer decomposition — existence, uniqueness of the coefficients, and the one-step splitting as a direct sum of subspaces;
- harmonic and monogenic projection operators;
- a finite polynomial Cauchy–Kovalevskaya extension with boundary recovery, monogenicity, coefficient recurrence, and uniqueness;
- the boundary-data/CK-monogenic equivalence and its real-linear refinement;
- explicit Clifford–monomial bases and fixed-degree CK-monogenic bases;
- the closed real dimension formula for fixed-degree CK-monogenic polynomials;
- restriction of homogeneous polynomials to the unit sphere $S^{n-1}$, its injectivity on each
  homogeneous piece, and the resulting **spherical monogenics** with the classical dimension
  $2^n\binom{n+d-2}{d}$;
- the dimension of the homogeneous harmonic polynomials, $\binom{n+k-1}{k}-\binom{n+k-3}{k-2}$,
  and the **spherical harmonics** it counts, with the classical values $2k+1$ on $S^2$ and $2$ on
  $S^1$;
- both Fischer decompositions as **internal direct sums of submodules**, $P_d=\bigoplus_s X^sM_{d-s}$
  and $P_d=\bigoplus_j|x|^{2j}H_{d-2j}$;
- the dimension of the Clifford-valued homogeneous harmonic polynomials, and non-triviality of
  the Clifford-valued harmonic and monogenic submodules for $n\ge 2$;
- the classical **right** $\mathrm{Cl}_{0,n}$-module structure on the monogenic, harmonic and
  CK-monogenic spaces, with the CK extension proved right Clifford-linear;
- the **right Dirac operator** and the left/right duality by grade reversion, with $D_r^2=-\Delta$,
  the dimensions of the right monogenic spaces, and the right Fischer decomposition
  $P_d=\bigoplus_sM^r_{d-s}x^s$ transported along the duality;
- the **Fischer inner product** on real polynomials and the **Clifford-valued Fischer form** built
  from Clifford conjugation, with $x_i$ adjoint to $\partial_i$, $|x|^2$ adjoint to $\Delta$ and
  $x$ adjoint to $-D$, so that the scalar, harmonic and monogenic Fischer decompositions are all
  **orthogonal** direct sums;
- degree-one Fueter variables and higher CK/Fueter monomials, together with the Dirac recursion for their *boundary data*;
- an associative transported CK/Fueter product, and the real algebra structure it induces on polynomial CK-monogenic solutions;
- explicit finite repeated-product constructions of arbitrary Fueter monomials from degree-one generators, using the transported CK product;
- the **classical symmetrized Fueter polynomial** `V_α`, with `V_α = CK(x^α)` proved for every exponent (`CliffordAnalysis/CK/SymmetrizedGeneral.lean`), so that the Fueter expansion and the right-module Fueter basis hold for the `V_α` verbatim; separately, for every real direction and degree, the directional identity $(\langle t,x\rangle-x_0e_t)^d=\mathrm{CK}(\langle t,x\rangle^d)$ and its expansion $\sum_{|k|=d}\tfrac{d!}{k!}\,t^kV_k$ into the Fueter polynomials (`CliffordAnalysis/CK/GeneratingFunction.lean`);
- **two-sided monogenics**, with reversion invariance, harmonicity, and a witness that they form a proper subspace of the left and of the right monogenics;
- the scalar specialization of the harmonic Fischer decomposition, $p=\sum_j|x|^{2j}H_j$, with uniqueness, and the identification of its formal Laplacian with mathlib's, so that scalar harmonic polynomials realize as harmonic functions;
- a smooth Clifford-valued function model defined through the canonical finite real Clifford basis, with no arbitrary norm imposed on the Clifford algebra — and a proof that this model is *canonical*: smoothness is independent of the chosen basis and agrees with `ContDiff` for any compatible norm;
- scalar and Clifford polynomial realization as Euclidean functions;
- compatibility of polynomial realization with coordinate derivatives and with the left Euclidean Dirac operator;
- transfer of polynomial monogenicity to smooth monogenicity;
- identification of the coordinate derivatives with directional Fréchet derivatives, hence their smoothness and commutation;
- the smooth Dirac-square identity $D^2=-\Delta$ against mathlib's `InnerProductSpace.laplacian`, and harmonicity of smooth monogenic functions in mathlib's sense;
- a local smooth theory on an open set, including the classical statement that a function monogenic on $\Omega$ is harmonic on $\Omega$;
- Clifford-valued distributions on $\mathbb R^n$ built on mathlib's `Distribution`, the distributional Dirac operator, and its agreement with the smooth Dirac operator on smooth functions.

The implementation is deliberately layered: the Clifford-algebra calculation is proved once abstractly and then reused in the Euclidean, polynomial, and smooth realizations.

## Mathematical conventions

The Euclidean model uses the negative quadratic form

$$
Q(x)=-\sum_i x_i^2,
$$

so the standard Clifford generators satisfy

$$
e_i^2=-1,
\qquad
e_i e_j+e_j e_i=0\quad(i\neq j).
$$

The Dirac operator is taken with left Clifford multiplication,

$$
D=\sum_i e_i\partial_i,
$$

and the polynomial position operator is

$$
X=\sum_i e_i x_i.
$$

The Euler operator is

$$
E=\sum_i x_i\partial_i.
$$

For operators, the commutator convention is

$$
[A,B]=AB-BA.
$$

With these conventions, the polynomial API exposes

$$
D^2=-\Delta,
\qquad
X^2=-|x|^2,
\qquad
DX+XD=-2E-n,
$$

and

$$
[E,X]=X,
\qquad
[E,D]=-D.
$$

Equivalently, on a polynomial $f$,

$$
D(Xf)+X(Df)=-2E(f)-nf.
$$

For a homogeneous polynomial of degree $k$, this becomes

$$
D(Xf)+X(Df)=-(2k+n)f.
$$

These sign, commutator-order, and left/right-action conventions are kept explicit because several classical Clifford-analysis identities depend on them.

## Polynomial model

A Clifford-valued polynomial in `n` commuting real variables is represented as

```text
CliffordAlgebra (euclideanQuadraticForm n) ⊗[ℝ] MvPolynomial (Fin n) ℝ
```

The polynomial variables therefore remain ordinary commuting scalar variables, while Clifford coefficients live in the first tensor factor. Coordinate differentiation is induced from `MvPolynomial.pderiv` on the second factor.

For each degree `k`, the scalar homogeneous submodule from mathlib is tensored with the Euclidean Clifford algebra and mapped into the full Clifford-polynomial space. This gives the graded pieces used for Dirac degree-lowering, harmonicity, monogenicity, Fischer decomposition, monogenic projection, and fixed-degree CK bases.

## Main results

### Dirac factorization

`CliffordAnalysis.dirac_sq` proves the abstract identity

$$
D^2=-\Delta
$$

from:

1. commutativity of the coordinate operators;
2. `eᵢ² = -1`;
3. `eᵢeⱼ + eⱼeᵢ = 0` for `i ≠ j`.

The same theorem is exposed through the canonical Euclidean API as `CliffordAnalysis.euclideanDirac_sq` and instantiated for Clifford-valued multivariate polynomials as `CliffordAnalysis.polynomialDirac_sq`.

The consequences

$$
Df=0\Longrightarrow \Delta f=0
$$

are provided abstractly by `CliffordAnalysis.Monogenic.harmonic` and in the polynomial model by `CliffordAnalysis.PolynomialMonogenic.polynomialHarmonic`.

### Homogeneous polynomial calculus

The homogeneous layer proves that coordinate differentiation lowers degree by one, hence

$$
D:\mathcal P_k\to\mathcal P_{k-1},
\qquad
\Delta:\mathcal P_k\to\mathcal P_{k-2}.
$$

The position-vector operator raises degree:

$$
X:\mathcal P_k\to\mathcal P_{k+1}.
$$

The Euler operator satisfies Euler's homogeneous identity

$$
Ef=kf
$$

on degree-`k` Clifford-valued polynomials.

The central Dirac–position theorem is `CliffordAnalysis.polynomialDirac_polynomialPosition_anticomm`:

$$
D(Xf)+X(Df)=-2E(f)-nf.
$$

Its homogeneous specialization is `CliffordAnalysis.polynomialDirac_polynomialPosition_anticomm_homogeneous`. For homogeneous monogenic `f`, the library obtains

$$
D(Xf)=-(2k+n)f.
$$

The completed operator-algebra API also exposes:

- `CliffordAnalysis.polynomialPosition_sq_eq_neg_radiusSquared` for $X^2f=-|x|^2f$;
- `CliffordAnalysis.polynomialEuler_polynomialPosition_commutator` for $E(Xf)-X(Ef)=Xf$;
- `CliffordAnalysis.polynomialEuler_dirac_commutator` for $E(Df)-D(Ef)=-Df$.

Radial multiplication is *defined* intrinsically as $|x|^2:=-X^2$, so the identity $X^2=-|x|^2$ holds by definition. What makes the name earned is `CliffordAnalysis.polynomialRadiusSquared_tmul`, which identifies this operator with multiplication by the scalar polynomial $\sum_i x_i^2$,

$$
|x|^2(a\otimes p)=a\otimes\Bigl(\bigl(\textstyle\sum_i x_i^2\bigr)p\Bigr),
$$

and it is there that the Clifford anticommutation relations do the work.

The commutator theorems use $[A,B]f=A(Bf)-B(Af)$ and therefore state exactly $[E,X]=X$ and $[E,D]=-D$ under the repository's left-action and negative-Euclidean conventions.

### Fischer decomposition

For positive dimension, the library develops the harmonic splitting and then the full finite homogeneous Fischer decomposition.

In textbook single-index form, a homogeneous degree-`d` Clifford polynomial is reconstructed as

$$
f=\sum_{s=0}^{d}X^s M_{d-s},
\qquad
M_{d-s}\in\mathcal M_{d-s}.
$$

The canonical reconstruction is exposed by `CliffordAnalysis.homogeneousCliffordFischer_reconstruction_classical`, with existence packaged by `CliffordAnalysis.homogeneousCliffordFischer_classical_exists`.

Uniqueness of the monogenic coefficients in this classical expansion is proved by `CliffordAnalysis.homogeneousCliffordFischer_classical_unique`.

The public API is existence together with uniqueness of the coefficients, and — for the one-step harmonic splitting — the subspace form: `CliffordAnalysis.homogeneousHarmonic_fischer_directSum` gives $\mathcal H_{k+1}=\mathcal M_{k+1}\oplus X\mathcal M_k$ as a supremum together with disjointness. The *fully graded* direct sum $\mathcal P_d=\bigoplus_s X^s\mathcal M_{d-s}$ is `CliffordAnalysis.cliffordFischer_internal_directSum`, stated as independence together with the supremum; see below.

The implementation also contains the intermediate harmonic Fischer splitting, radial formulation, finite harmonic projector, and linear-equivalence machinery used to reach the classical statement.

### Monogenic projection

The Fischer machinery is used to define a degree-wise real-linear monogenic projection

```text
homogeneousMonogenicProjectionLinearMap
```

from homogeneous Clifford polynomials onto homogeneous monogenic polynomials. The API proves that the projection fixes monogenic inputs, is idempotent after reinclusion, and is surjective onto the monogenic piece.

Additional modules relate the projection to the Fischer coefficients and expose explicit structural and formula-level results.

The decomposition is also available as a statement about *submodules* rather than about
coefficients. `CliffordAnalysis/Polynomial/FischerDirectSum.lean` defines the pieces
$X^s\cdot\mathcal M_{d-s}$ (`CliffordAnalysis.positionMonogenicPiece`) and proves them
independent with supremum the degree-$d$ homogeneous piece
(`CliffordAnalysis.cliffordFischer_internal_directSum`), i.e.

$$
P_d=\bigoplus_{s\le d}X^s\,\mathcal M_{d-s}.
$$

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

### Scalar Fischer decomposition

The Clifford-valued harmonic Fischer decomposition specializes to ordinary real polynomials.
`CliffordAnalysis/Scalar/Fischer.lean` defines the scalar Laplacian from `MvPolynomial.pderiv`
and proves, for `0 < n` and homogeneous `p` of degree `d`,

$$
p=\sum_{j\le d/2}\Bigl(\textstyle\sum_i x_i^2\Bigr)^{j}H_{d-2j},
\qquad
\Delta H_{d-2j}=0,
$$

with `CliffordAnalysis.exists_scalarHarmonicFischer_decomposition` for existence and
`CliffordAnalysis.scalarHarmonicFischer_components_unique` for uniqueness of the components.
The specialization goes through a retraction `polynomialScalarPart`, the grade-zero coordinate
in the canonical Clifford basis, which intertwines the Laplacian, radial multiplication and
homogeneity. The reconstruction identity itself is a purely formal telescoping statement that
holds for every `p`; the analytic content is the harmonicity and homogeneity of the components,
and the docstrings say which is which.

`CliffordAnalysis/Scalar/HarmonicDimension.lean` counts the harmonic components; see
[Spherical harmonics](#spherical-harmonics). The Clifford-valued count is
`CliffordAnalysis.finrank_homogeneousHarmonic_closedForm_of_two_le` in
`CliffordAnalysis/Polynomial/HarmonicDimension.lean`,

$$
\dim_{\mathbb R}\mathcal H_k=2^n\left[\binom{n+k-1}{k}-\binom{n+k-3}{k-2}\right],
\qquad 0<n,\ k\ge 2,
$$

i.e. $2^n$ copies of the scalar count — that comparison is
`CliffordAnalysis.finrank_homogeneousHarmonic_eq_two_pow_mul_scalar`, in
`CliffordAnalysis/Scalar/HarmonicDimension.lean`. Non-triviality of the
Clifford-valued spaces follows for $n\ge2$: the monogenic dimension $2^n\binom{n+d-2}{d}$ is
positive, and monogenic polynomials are harmonic
(`CliffordAnalysis.homogeneousMonogenicSubmodule_ne_bot`,
`CliffordAnalysis.homogeneousHarmonicSubmodule_ne_bot`). Previously only the *scalar* harmonic
submodules were known to be nonzero.

### The Fischer inner product

Until `CliffordAnalysis/Scalar/FischerInner.lean` every "Fischer" in this library named the
*decomposition*, never the *form* it is named after, so the splitting was known to be direct but
not orthogonal. The form is defined by its coefficient expansion,

$$
\langle p,q\rangle=\bigl(p(\partial)q\bigr)(0)=\sum_\alpha\alpha!\,
(\operatorname{coeff}_\alpha p)(\operatorname{coeff}_\alpha q),
$$

which is then *proved* to be $(p(\partial)q)(0)$: `CliffordAnalysis/Scalar/FischerOperator.lean`
substitutes the coordinate derivations for the variables of $p$ inside the commutative subalgebra
of endomorphisms they generate (`CliffordAnalysis.fischerOperator`) and computes the coefficients
of a repeated derivative (`CliffordAnalysis.coeff_derivationPow`), so that
`CliffordAnalysis.coeff_zero_fischerOperator` gives the classical description. The form is
symmetric and positive definite
(`CliffordAnalysis.fischerInner_self_eq_zero_iff`), bundled as
`CliffordAnalysis.fischerInnerBilin`, and its point is adjointness:

$$
\langle x_ip,q\rangle=\langle p,\partial_iq\rangle,
\qquad
\langle |x|^2p,q\rangle=\langle p,\Delta q\rangle
$$

(`CliffordAnalysis.fischerInner_mul_X`,
`CliffordAnalysis.fischerInner_scalarRadiusSquared_mul`), the weights being exactly what makes
$(\alpha+e_i)!=(\alpha_i+1)\alpha!$ come out right. Hence a harmonic polynomial is orthogonal
to every multiple of $|x|^2$, and so to every radial-harmonic piece of positive index
(`CliffordAnalysis.fischerInner_eq_zero_of_scalarHarmonic`,
`CliffordAnalysis.fischerInner_radialHarmonicPiece_eq_zero`): the scalar Fischer decomposition
is orthogonal, not merely direct.

`CliffordAnalysis/Scalar/FischerOrthogonal.lean` completes this to an orthogonal direct sum in
full: iterating the adjointness, $\langle |x|^{2i}p,q\rangle=\langle p,\Delta^iq\rangle$
(`CliffordAnalysis.fischerInner_scalarRadiusSquared_pow_mul`), against the radial Laplacian
identity $\Delta(|x|^{2(m+1)}H)=2(m+1)(2k+n+2m)\,|x|^{2m}H$ on harmonics of degree $k$
(`CliffordAnalysis.scalarLaplacian_scalarRadiusSquared_pow_succ_mul`, transported from the
Clifford-valued identity) shows that two radial-harmonic pieces of distinct index are orthogonal
(`CliffordAnalysis.fischerInner_radialHarmonicPiece_eq_zero_of_ne`).

The scope is narrow and worth stating. No `InnerProductSpace` instance is installed anywhere —
the polynomial ring is not complete and nothing here needs one — so "orthogonal" is the
elementwise statement, not mathlib's `OrthogonalFamily`.

### The Clifford-valued Fischer form

`CliffordAnalysis/Polynomial/FischerInner.lean` builds the form of the Clifford-analysis
literature, which is $\mathrm{Cl}_{0,n}$-valued. With $\bar a=\operatorname{reverse}
(\operatorname{involute}\,a)$ the Clifford conjugation (`CliffordAnalysis.cliffordConj`, which
sends every generator to its negative and reverses products), the form is defined on pure tensors
by

$$
\langle a\otimes p,\;b\otimes q\rangle=\langle p,q\rangle\,\bar a\,b
$$

and extended bilinearly (`CliffordAnalysis.cliffordFischerBilin`,
`CliffordAnalysis.cliffordFischerInner`); on $f=\sum_\alpha x^\alpha a_\alpha$,
$g=\sum_\alpha x^\alpha b_\alpha$ this is the classical $\sum_\alpha\alpha!\,\bar a_\alpha
b_\alpha$. It is sesquilinear for the right module structure, $\langle fa,g\rangle=\bar a\langle
f,g\rangle$ and $\langle f,ga\rangle=\langle f,g\rangle a$
(`CliffordAnalysis.cliffordFischerInner_polynomialRightMul_left`,
`CliffordAnalysis.cliffordFischerInner_polynomialRightMul_right`), conjugate-symmetric
(`CliffordAnalysis.cliffordFischerInner_conj`), and restricts to the scalar form on scalar
polynomials (`CliffordAnalysis.cliffordFischerInner_ofMvPolynomial`). Again the point is
adjointness: $x_i$ is adjoint to $\partial_i$ and each generator is skew-adjoint, so

$$
\langle x f,g\rangle=-\langle f,Dg\rangle
$$

(`CliffordAnalysis.cliffordFischerInner_polynomialPosition`; the sign is forced by $e_i^2=-1$ and
$\bar e_i=-e_i$). Hence a monogenic polynomial is orthogonal to every $x$-multiple, and the
monogenic summand $M_d$ is orthogonal to every position-monogenic piece $x^sM_{d-s}$ with
$s\ge1$ (`CliffordAnalysis.cliffordFischerInner_polynomialPosition_eq_zero_of_monogenic`,
`CliffordAnalysis.cliffordFischerInner_positionMonogenicPiece_eq_zero`): the monogenic Fischer
decomposition is orthogonal for the Clifford-valued form. Since $|x|^2=-x^2$ and $D^2=-\Delta$,
applying the adjointness twice also gives $\langle |x|^2f,g\rangle=\langle f,\Delta g\rangle$
(`CliffordAnalysis.cliffordFischerInner_polynomialRadiusSquared`), so a harmonic Clifford
polynomial is orthogonal to every positive radial power
(`CliffordAnalysis.cliffordFischerInner_polynomialRadiusPower_eq_zero_of_harmonic`). Iterating
the position/Dirac adjointness against $D(x^{m+1}N)=c\,x^mN$ for $N$ homogeneous monogenic
(`CliffordAnalysis.exists_polynomialDirac_polynomialPositionPower_succ`; the constants are the
classical $D(x^{2j+1}N)=-(2k+n+2j)x^{2j}N$ and $D(x^{2j+2}N)=-(2j+2)x^{2j+1}N$,
`CliffordAnalysis.polynomialDirac_polynomialPositionPower_odd` and `_even` in
`CliffordAnalysis/Polynomial/PositionPowerDirac.lean`) shows that two
position-monogenic pieces of distinct index are orthogonal
(`CliffordAnalysis.cliffordFischerInner_positionMonogenicPiece_eq_zero_of_ne`): the monogenic
Fischer decomposition $P_d=\bigoplus_s x^sM_{d-s}$ is an orthogonal direct sum, as the scalar
one is. `CliffordAnalysis/Polynomial/FischerRadialOrthogonal.lean` names the pieces
$|x|^{2j}H_{d-2j}$ of the Clifford-valued harmonic grading as submodules
(`CliffordAnalysis.radialHarmonicCliffordPiece`) and, by the same induction run on the Clifford
radial Laplacian identity, proves them pairwise orthogonal too
(`CliffordAnalysis.cliffordFischerInner_radialHarmonicCliffordPiece_eq_zero_of_ne`), and
`CliffordAnalysis/Polynomial/FischerRadialDirectSum.lean` reads their independence and spanning
off the assembly map as an `iSupIndep`/`iSup` pair and as `DirectSum.IsInternal`
(`CliffordAnalysis.cliffordHarmonicFischer_isInternal`), so this grading too is an orthogonal
direct sum in mathlib's spelling.

What is not done: the scalar part $[\langle f,f\rangle]_0$ is not extracted and not shown positive
definite — classically $[\bar a a]_0=\sum_A a_A^2$, which needs the multiplication table of the
canonical basis, transported from the exterior algebra and without a product formula here — so
no real inner product is derived from the form.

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

$$
2^n\binom{n+d-1}{d}.
$$

The classical count for the space of homogeneous *monogenic* polynomials is proved separately,
`CliffordAnalysis.finrank_homogeneousMonogenic_closedForm`:

$$
\dim_{\mathbb R}\mathcal M_d=2^n\binom{n+d-2}{d},
$$

obtained from the Fischer decomposition — assembled as a linear equivalence
`fischerAssemblyEquiv` — by telescoping against the ambient dimension. The two formulas are
different counts of different spaces and must be cited by name.

The formula displayed above, by contrast, is the dimension of the *boundary-data* space,
transported across the CK linear isomorphism; `finrank_homogeneousCKMonogenic_closedForm` counts the degree-`d` boundary data,
not solutions of the Dirac equation counted directly. It is **not** the classical dimension
formula for spherical monogenics, and two conventions must be read carefully before comparing:
the ambient dimension here is $n+1$, not $n$, and the values lie in $\mathrm{Cl}_{0,n}$ rather
than $\mathrm{Cl}_{0,n+1}$. The spherical monogenics themselves are a separate space, formalized
in `CliffordAnalysis/Spherical/Restriction.lean` and described below.

### Spherical monogenics

Classically the degree-`d` monogenics are presented as *spherical monogenics*: the restrictions
to the unit sphere $S^{n-1}$ of the degree-$d$ homogeneous monogenic polynomials.
`CliffordAnalysis/Spherical/Restriction.lean` makes that presentation available here.

The sphere is taken in mathlib's inner-product model `EuclideanSpace ℝ (Fin n)`, since the
coordinate model `EuclideanPoint n = Fin n → ℝ` used by the smooth layer carries the supremum
norm and its unit sphere is a cube. The two models are identified by `euclideanSpaceEquiv`, the
same isometric identification the smooth layer uses for mathlib's Laplacian. Restriction is
then realization read on the sphere, `CliffordAnalysis.sphereRestrict`.

The content is that restriction loses nothing on a fixed homogeneous piece:

- `CliffordAnalysis.mvPolynomial_eq_zero_of_eval_eq_zero_on_unitSphere` — a homogeneous real
  polynomial vanishing on $S^{n-1}$ is the zero polynomial ($0<n$);
- `CliffordAnalysis.eq_zero_of_sphereRestrict_eq_zero` and
  `CliffordAnalysis.sphereRestrict_injOn_homogeneous` — the Clifford-valued statement, hence
  injectivity of restriction on each homogeneous piece.

Homogeneity is necessary rather than technical: `CliffordAnalysis.not_injective_sphereRestrict`
exhibits $|x|^2$ and $1$ restricting to the same function on the sphere.

The degree-`d` spherical monogenics `CliffordAnalysis.sphericalMonogenicSubmodule` are defined
as the image of the homogeneous monogenic polynomials under restriction;
`CliffordAnalysis.sphericalMonogenicEquiv` is the resulting real-linear isomorphism, and

$$
\dim_{\mathbb R}\mathcal M_d(S^{n-1})=2^n\binom{n+d-2}{d}
$$

is `CliffordAnalysis.finrank_sphericalMonogenic_closedForm`.

Nothing analytic about the sphere is formalized: there is no surface measure, no $L^2(S^{n-1})$,
no orthogonality and no `Spin(n)` action anywhere in the library. "Spherical monogenic" here
means exactly "restriction of a homogeneous monogenic polynomial", and the dimension is
transported from the polynomial side rather than computed on the sphere.

### Spherical harmonics

The scalar theory receives the same treatment. `CliffordAnalysis/Scalar/HarmonicDimension.lean`
counts the degree-$k$ homogeneous harmonic polynomials, by reading the scalar harmonic Fischer
decomposition as a linear equivalence (`scalarFischerAssemblyEquiv`) and telescoping it two
degrees at a time:

$$
\dim_{\mathbb R}\mathcal H_k=\binom{n+k-1}{k}-\binom{n+k-3}{k-2},
\qquad 0<n,\ k\ge 2 .
$$

The restriction $k\ge 2$ is not cosmetic: at $k=0$ the right-hand side is $0$ where the answer is
$1$, and at $k=1$ it is $n-1$ where the answer is $n$, so those two degrees are separate
theorems, derived from the same sum formula.

`CliffordAnalysis/Spherical/Harmonics.lean` then restricts to $S^{n-1}$, with the same injectivity
argument as for the monogenic case, and defines the degree-$k$
`CliffordAnalysis.sphericalHarmonicSubmodule`. Its dimension is the formula above
(`CliffordAnalysis.finrank_sphericalHarmonic_closedForm`), and the classical special values are
checked against it: $2k+1$ on $S^2$ for $k=2,3$, and $2$ on $S^1$ in every degree $\ge 2$.

This is the polynomial content of spherical harmonics only. No surface measure, no
$L^2(S^{n-1})$, no orthogonality of distinct degrees, no completeness and no Laplace–Beltrami
operator exist in the library, so nothing here says that spherical harmonics are eigenfunctions
of the spherical Laplacian.

### The right Clifford-module structure

`D` and `X` act by **left** Clifford multiplication, so right multiplication by a constant
commutes with both. The classical consequence — the one that puts Clifford coefficients on the
right of every Fueter and spherical-monogenic expansion — is that the monogenic spaces are right
$\mathrm{Cl}_{0,n}$-modules. `CliffordAnalysis/Polynomial/RightModule.lean` and
`CliffordAnalysis/CK/RightModule.lean` supply it:

- `CliffordAnalysis.polynomialRightMul` and `CliffordAnalysis.ckRightMul`, right multiplication
  on the Clifford tensor factor, identified with algebra multiplication by a constant on the
  right (`polynomialRightMul_eq_mul_ofClifford`);
- commutation with $\partial_i$, $D$, $\Delta$, $\partial_0+\underline D$ and preservation of
  homogeneous degree, hence right submodule structures — spelled, as mathlib does, as modules
  over $\mathrm{Cl}_{0,n}^{\mathrm{op}}$ — on the homogeneous, harmonic, monogenic,
  CK-monogenic and homogeneous CK-monogenic spaces, each carrier-equal to the real submodule
  already in the library;
- `CliffordAnalysis.ckExtension_ckRightMul`: the CK extension is right Clifford-linear,
  $\mathrm{CK}(fa)=\mathrm{CK}(f)a$, proved from CK uniqueness rather than from the defining
  series;
- hence `CliffordAnalysis.ckFueterMonomial_eq_ckRightMul`: $F_{a,\alpha}=F_{1,\alpha}\,a$, the
  coefficient on the right.

`CliffordAnalysis/Polynomial/RightDirac.lean` adds the right operator itself,
$D_r f=\sum_i(\partial_i f)e_i$, and the classical **left/right duality**. Grade reversion —
the main anti-automorphism, applied to the Clifford factor — intertwines the two operators
(`CliffordAnalysis.polynomialReverse_polynomialDirac`), and everything else follows by
conjugating an involution: $D_r^2=-\Delta$, right monogenics are the reversions of the left
ones, they are harmonic, they form a *left* module, and
`CliffordAnalysis.finrank_homogeneousRightMonogenic_closedForm` inherits the dimension
$2^n\binom{n+d-2}{d}$ without a new count.

The two operators really are different: `CliffordAnalysis.Examples.polynomialDirac_ne_polynomialRightDirac`
sends $e_0e_1x_0$ to $-e_1$ on the left and $+e_1$ on the right. They agree on every
scalar-coefficient polynomial, which is why the distinction needs a bivector witness.

The Fischer decomposition transports along the same duality
(`CliffordAnalysis/Polynomial/RightFischerDirectSum.lean`): reversion intertwines the left position
operator with the **right** one $f\mapsto\sum_ix_ife_i$
(`CliffordAnalysis.polynomialReverse_polynomialPosition`), so it carries each piece $x^sM_{d-s}$
onto $M^r_{d-s}x^s$, and independence and spanning follow by transport along the induced order
isomorphism of submodule lattices: $P_d=\bigoplus_sM^r_{d-s}x^s$
(`CliffordAnalysis.rightCliffordFischer_internal_directSum`,
`CliffordAnalysis.rightCliffordFischer_isInternal`). Nothing is re-proved, and nothing is claimed
about orthogonality of the right pieces.

**Two-sided** monogenicity — both operators vanishing — is defined in
`CliffordAnalysis/Polynomial/TwoSided.lean` (`CliffordAnalysis.PolynomialTwoSidedMonogenic`,
`CliffordAnalysis.homogeneousTwoSidedMonogenicSubmodule`): reversion preserves it, exchanging the
two one-sided conditions (`CliffordAnalysis.polynomialTwoSidedMonogenic_polynomialReverse_iff`),
two-sided monogenics are harmonic, and on scalar-coefficient polynomials the two Dirac operators
agree, so a scalar-coefficient left monogenic is two-sided
(`CliffordAnalysis.PolynomialMonogenic.twoSided_ofMvPolynomial`). The inclusion is proper:
`CliffordAnalysis/Examples/TwoSided.lean` shows $x_0+x_1e_1e_0$ is left but not right monogenic,
so in two variables and degree one the two-sided space is strictly smaller than the left one
(`CliffordAnalysis.Examples.homogeneousTwoSidedMonogenic_lt_left`). No Fischer decomposition,
dimension or basis is proved for the two-sided spaces.

The CK correspondence is upgraded to match (`CliffordAnalysis/CK/RightEquivalence.lean`): both
the global and the degreewise equivalence are isomorphisms of right Clifford modules. The left
action would not serve — `ckExtension` applies iterated spatial Dirac operators to the boundary
datum, so it is *not* left Clifford-linear.

### The Fueter expansion

`CliffordAnalysis/CK/FueterExpansion.lean` proves the expansion itself. A degree-$d$
CK-monogenic polynomial is **uniquely**

$$
F=\sum_{|\alpha|=d}F_{1,\alpha}\,a_\alpha,
\qquad F_{1,\alpha}=\mathrm{CK}(x^\alpha),
$$

with the Clifford coefficients on the right
(`CliffordAnalysis.exists_unique_ckFueter_rightExpansion`), together with the boundary statement
it is transported from. Existence is the real monomial basis regrouped by exponent; uniqueness
is then a dimension count, both sides having real dimension $\#\{\alpha\}\cdot 2^n$.

`CliffordAnalysis/CK/FueterRightBasis.lean` packages this as a `Module.Basis` over
$\mathrm{Cl}_{0,n}^{\mathrm{op}}$: the monomials are a basis of the boundary space and the Fueter
monomials are a basis of the CK-monogenic space
(`CliffordAnalysis.homogeneousCKMonogenicRightBasis`), both indexed by exponent vectors alone
rather than by pairs (Clifford basis element, exponent). Both spaces are therefore free right
Clifford modules.

Here $F_{1,\alpha}$ is $\mathrm{CK}(x^\alpha)$ by definition; since
`CliffordAnalysis/CK/SymmetrizedGeneral.lean` proves it equal to the symmetrized ambient product
$V_\alpha$ for every $\alpha$, `CliffordAnalysis/CK/FueterClassical.lean` restates both results
in the classical terms: $F=\sum_{|\alpha|=d}V_\alpha a_\alpha$ uniquely
(`CliffordAnalysis.exists_unique_ckFueter_rightExpansion_classical`), and the $V_\alpha$ are the
vectors of the right-module basis (`CliffordAnalysis.homogeneousCKMonogenicRightBasis_apply_classical`).
Neither is an orthogonality statement: the Clifford-valued Fischer form of
`CliffordAnalysis/Polynomial/FischerInner.lean` lives on the polynomial side, and nothing
transports it to the CK side.

### Constructive Fueter bases

The constructive polynomial basis layer makes the CK basis explicit in classical Fueter terms.

For each spatial coordinate,

$$
\mathrm{CK}(x_i)=x_i-x_0e_i.
$$

More generally,

$$
\mathrm{CK}(a x_i)=a x_i-x_0e_i a.
$$

The higher Fueter monomial with Clifford coefficient `a` and exponent vector `α` is

$$
F_{a,\alpha}:=\mathrm{CK}(a x^\alpha).
$$

These polynomials are monogenic, recover $a x^\alpha$ on the boundary, and have total homogeneous degree $|\alpha|$. Their boundary Dirac recursion is

$$
D(a x^\alpha)
 =\sum_i e_i a\,\partial_i(x^\alpha)
 =\sum_i e_i a\,\alpha_i x^{\alpha-\varepsilon_i}.
$$

The fixed-degree CK-monogenic basis is exactly

$$
\{F_{e_S,\alpha}: |\alpha|=d\},
$$

where $e_S$ ranges over the canonical real Clifford basis.

Polynomial CK-monogenic functions also carry the transported CK/Fueter product

$$
F\star G
 :=\mathrm{CK}\bigl(F|_{x_0=0}\,G|_{x_0=0}\bigr).
$$

It is associative, real-bilinear, and satisfies

$$
F_{a,\alpha}\star F_{b,\beta}
 =F_{ab,\alpha+\beta}.
$$

Since $\mathrm{CK}(1)$ is a two-sided identity on monogenics, the real subspace
`ckMonogenicSubmodule n` of polynomial CK-monogenic solutions carries a unital
associative $\mathbb R$-algebra structure whose multiplication is $\star$, and
boundary restriction is an algebra equivalence

$$
\mathtt{ckMonogenicSubmodule}\ n\;\simeq_{\mathbb R\text{-alg}}\;\mathtt{CliffordPolynomial}\ n .
$$

Note that $\star$ is *not* the ambient pointwise product of CK polynomials. The ambient
product does not preserve monogenicity, and this is witnessed concretely rather than merely
asserted: `CliffordAnalysis.Examples.ckDirac_ambient_mul_ne_zero` exhibits two degree-one Fueter
variables in dimension two whose pointwise product is not CK-monogenic. Because
`CKPolynomial n` is itself a ring, the algebra instances install $\star$ as `*` on
`ckMonogenicSubmodule n`, so the coercion to `CKPolynomial n` is deliberately **not**
multiplicative — also witnessed, by `CliffordAnalysis.Examples.coe_mul_ne_mul_coe`. Both counterexamples
need $n\ge 2$: at $n=1$ the CK equation is the Cauchy–Riemann system and products of monogenics
are again monogenic.

Consequently every unit-coefficient higher Fueter monomial is obtained by a finite repeated CK product of the degree-one generators `F_{1,εᵢ}`. The arbitrary coefficient version is obtained by one additional CK product with `F_{a,0}`.

### The classical symmetrized Fueter polynomial

The construction just described uses the *transported* product $\star$, which is commutative
monomial multiplication on the boundary. The classical Fueter polynomial of [BDS82] is a
different object: the **symmetrized ambient product** of the degree-one variables,

$$
V_\alpha=\frac{1}{|\alpha|!}\sum_{\sigma} z_{i_{\sigma(1)}}\cdots z_{i_{\sigma(|\alpha|)}},
$$

where the ordinary product of CK polynomials is used. `CliffordAnalysis/CK/Symmetrized.lean`
defines it and identifies it with `CK(x^α)`. The subtlety is genuine: the ambient product does
*not* preserve monogenicity, and symmetrization is exactly what restores it — the obstruction is
isolated as `ckDirac_mul_ckFueterVariable`, $D(Fz_i)=(DF)z_i+[e_i,F]$, with $[e_i,z_j]$
antisymmetric in $i,j$.

Proved in `CliffordAnalysis/CK/Symmetrized.lean`: boundary evaluation is multiplicative and
$V_\alpha$ always restricts to $x^\alpha$, so by CK uniqueness $V_\alpha=\mathrm{CK}(x^\alpha)$
**as soon as $V_\alpha$ is monogenic**; monogenicity is computed there explicitly for a single
repeated coordinate in every degree and in degrees two and three; and, separately, for every
real direction $t$ and degree $d$, the directional identity
$(\langle t,x\rangle-x_0e_t)^d=\mathrm{CK}(\langle t,x\rangle^d)$.

**The general case** is `CliffordAnalysis/CK/SymmetrizedGeneral.lean`: $DV_\alpha=0$ and hence
$V_\alpha=\mathrm{CK}(x^\alpha)$ for **every** $\alpha$
(`CliffordAnalysis.ckDirac_ckFueterSymmetrized`,
`CliffordAnalysis.ckFueterPolynomial_eq_ckFueterMonomial`). The proof does not go through the
directional identity; rather, its multinomial expansion
$(\langle t,x\rangle-x_0e_t)^d=\sum_{|k|=d}\tfrac{d!}{k!}\,t^kV_k$ is *derived* from the
identification afterwards, in `CliffordAnalysis/CK/GeneratingFunction.lean`
(`CliffordAnalysis.ckDirectionalFueterVariable_pow_expansion`), by the commutative multinomial
theorem on the boundary, since both sides are CK extensions. Instead, writing $S(l)$ for the unnormalised symmetrized sum of
a word $l$: choosing the first letter enumerates the permutations of a word as a multiset
(`CliffordAnalysis.multiset_permutations'_cons`), so $S(l)=\sum_{b\in l}z_b\,S(l\setminus b)$;
by induction on the length this makes the symmetrized sums divided powers for the coordinate
derivatives, $\partial_iS(l)=|l|\sum_{b\in l,\,b=i}S(l\setminus b)$
(`CliffordAnalysis.ckPartialDerivative_ckFueterSymmetrizedSum`); and with the left Leibniz rule
$D(z_aG)=z_aDG+\sum_i[e_i,z_a]\partial_iG$ the Dirac image of $S(l)$ becomes $(|l|-1)$ times a
sum over ordered pairs of distinct positions which, under the exchange of the two positions, is
its own negative by the antisymmetry of $[e_i,z_j]$
(`CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum`). Normalising the divided-power identity
gives the classical derivative law $\partial_iV_\alpha=\alpha_i\,V_{\alpha-\varepsilon_i}$
(`CliffordAnalysis.ckPartialDerivative_ckFueterPolynomial`). `CliffordAnalysis/CK/FueterClassical.lean`
then restates the Fueter expansion and the right-module basis for the $V_\alpha$.

**A second route to $DS(l)=0$**, by polarization rather than by antisymmetry, occupies nine
modules under `CliffordAnalysis/CK/`. Two *theorems* in them — not two modules; both files also
carry Fueter-specific specializations — are stated without reference to Clifford analysis and
are the reusable part.
`CliffordAnalysis/CK/Polarization/NoncommutativePowerSum.lean` expands a power of a finite sum in an
arbitrary semiring over *words* — functions $\mathrm{Fin}\,d\to\alpha$ evaluated in order —
which is the correct indexing when the product does not commute
(`CliffordAnalysis.pow_fintype_sum_eq_orderedFunctionSum`); mathlib has no such expansion.
`CliffordAnalysis/CK/Polarization/InclusionExclusion.lean` proves the alternating superset
cancellation that collapses the expansion onto the surjective words
(`CliffordAnalysis.alternating_superset_sum_eq_ite_univ`, which audit part 8 records as a
corollary of mathlib's `Finset.sum_powerset_neg_one_pow_card`). Applied to the Fueter variables,
with the multiset-context combinatorics of the remaining seven modules, these give the
positional polarization identity: $S(l)$ is an alternating real-linear combination of powers
$\bigl(\sum_{p\in s}z_{l_p}\bigr)^{|l|}$ over selected position sets $s$, and each such power
is a power of a *directional* Fueter variable and monogenic for that reason alone
(`CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum_of_polarization` in
`CliffordAnalysis/CK/Polarization/Monogenicity.lean`). The value of the layer is the
combinatorics, not the conclusion: the identification $V_\alpha=\mathrm{CK}(x^\alpha)$ and its
corollaries are the same propositions over the same definitions as above and are not restated.
The independence of the two proofs is structural — `CK/SymmetrizedGeneral.lean` is absent from
the transitive imports of `CK/Polarization/Monogenicity.lean`, so the polarization route cannot
appeal to the result it reproves; the two meet only in `CK/Symmetrized.lean`.

Thus the polynomial theory contains all three constructive components targeted before analytic realization: Fischer decomposition, finite CK extension with uniqueness, and explicit CK/Fueter monogenic bases with a finite product construction.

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

$$
\partial_i(p^\sharp)=(\partial_i p)^\sharp.
$$

Clifford-valued polynomial realization is defined by tensor-product linearity with

$$
(a\otimes p)^\sharp(x)=p(x)\,a.
$$

The theorem `CliffordAnalysis.smoothPartial_cliffordPolynomialRealize` shows that realization commutes with every coordinate derivative. The smooth Euclidean Dirac operator uses the same left action convention as the polynomial theory, and the main bridge theorem

```text
CliffordAnalysis.smoothDirac_cliffordPolynomialRealize
```

proves

$$
D_{\mathrm{smooth}}(P^\sharp)
=
(D_{\mathrm{poly}}P)^\sharp.
$$

Every realized Clifford polynomial is smooth, and `CliffordAnalysis.polynomialMonogenic_realize_smoothMonogenic` immediately gives

$$
D_{\mathrm{poly}}P=0
\Longrightarrow
P^\sharp\text{ is smooth and }D_{\mathrm{smooth}}P^\sharp=0.
$$

Realization is moreover injective (`CliffordAnalysis.cliffordPolynomialRealize_injective`), obtained by expanding a Clifford polynomial in its canonical coordinate polynomials and applying `MvPolynomial.funext`. The transfer is therefore an equivalence, `CliffordAnalysis.polynomialMonogenic_iff_realize_smoothMonogenic`:

$$
D_{\mathrm{poly}}P=0
\iff
P^\sharp\text{ is smooth and }D_{\mathrm{smooth}}P^\sharp=0,
$$

so polynomial monogenics embed into smooth monogenic functions and analytic identities transfer back to the polynomial theory.

### Smooth Dirac square and mathlib's Laplacian

The coordinate derivative `smoothPartial` is elementary by design: it differentiates along an affine coordinate line, one Clifford basis coordinate at a time. `CliffordAnalysis/Smooth/FDeriv.lean` identifies it with the standard Fréchet derivative of the coordinate representation,

$$
(\partial_i f)^\flat(x)=\mathrm{fderiv}_{\mathbb R}\,f^\flat(x)\,e_i,
$$

where $f^\flat$ is the finite real coordinate map of `f`. Everything the analytic layer needs follows: coordinate derivatives preserve smoothness (`CliffordSmooth.smoothPartial`), commute with real-linear operations on the Clifford coefficient — in particular with left Clifford multiplication (`smoothPartial_clifford_smul`) — and commute with each other by the symmetry of the second Fréchet derivative (`smoothPartial_comm`).

The Laplacian is then *not* redefined. `CliffordAnalysis.smoothLaplacian` is mathlib's `InnerProductSpace.laplacian` of the coordinate representation, read on `EuclideanSpace ℝ (Fin n)` through the canonical continuous linear equivalence `euclideanSpaceEquiv`. The classical coordinate formula

$$
\Delta=\sum_i\partial_i\partial_i
$$

is recovered as a theorem, `CliffordAnalysis.smoothLaplacian_eq_sum`, from mathlib's coordinate-free definition.

The main theorem of the smooth layer is `CliffordAnalysis.smoothDirac_sq`:

$$
D_{\mathrm{smooth}}(D_{\mathrm{smooth}}f)=-\Delta f
\qquad\text{for every smooth }f,
$$

with $\Delta$ mathlib's Laplacian. Its proof is the abstract `CliffordAnalysis.dirac_sq` *instantiated*, not repeated. The smooth functions form a Clifford submodule `smoothCliffordSubmodule` of all Clifford-valued functions, and on it the coordinate derivatives restrict to Clifford-linear endomorphisms `smoothPartialLinear` whose commutation is unconditional — the smoothness side condition is discharged by membership. The Clifford double sum is therefore proved exactly once in the library: `CliffordFrame.contract_symmetric` is private to `Operators/DiracSquare.lean`, and the abstract, Euclidean, polynomial and smooth layers all reach it through `dirac_sq`.

Two consequences close the loop with the rest of the library:

- `CliffordAnalysis.SmoothMonogenic.harmonicAt`: a smooth monogenic function is harmonic in mathlib's sense, `InnerProductSpace.HarmonicAt`, at every point; `CliffordAnalysis.polynomialMonogenic_harmonicAt` states this for realized polynomial monogenics.
- `CliffordAnalysis.smoothLaplacian_cliffordPolynomialRealize`: realization intertwines the polynomial Laplacian of this library with mathlib's Laplacian, so the two are the same operator rather than parallel constructions.

### Local theory on an open set

The smooth layer above is global: `CliffordSmooth` means $C^\infty$ on all of $\mathbb R^n$.
`CliffordAnalysis/Smooth/Local.lean` localizes it, with `CliffordSmoothAt`, `CliffordSmoothOn`
and `SmoothMonogenicOnNhd` on a set `Ω`, and `@[simp]` lemmas identifying the global notions with
the case `Ω = univ` — so there is one notion of smoothness, localized, rather than two. Openness
of `Ω` is carried as an explicit hypothesis on the theorems rather than built into the
definitions; see the caveat below.

This makes the classical statement available for the first time,
`CliffordAnalysis.SmoothMonogenicOnNhd.harmonicOnNhd`: a function monogenic on `Ω` is harmonic on
`Ω`, against mathlib's `InnerProductSpace.HarmonicOnNhd`.

The proof does not re-derive the analysis. The three smooth operators are shown to be
*germ-local*, a bump-function extension lemma produces a globally smooth function agreeing with
`f` near any point of `Ω`, and the global identities then transfer pointwise. In particular the
Clifford double sum is still *proved* exactly once in the whole library, in the private
`CliffordFrame.contract_symmetric`; `dirac_sq` is then instantiated three times — Euclidean,
polynomial and smooth — and the local layer adds no fourth instantiation.

What is *not* localized: smoothness is still $C^\infty$ where $C^2$ would suffice for the Dirac
square. That is a separate, invasive change to the derivative layer.

### Clifford-valued distributions

The `CliffordAnalysis/Distribution/` layer is the first step beyond the smooth theory. It is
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

$$
D_{\mathrm{distr}}=\sum_i \mathrm{map}(e_i\,\cdot)\circ\partial_{\varepsilon_i},
$$

and the theorem that justifies calling it a Dirac operator is
`CliffordAnalysis.distributionalDirac_cliffordOfFun`:

$$
D_{\mathrm{distr}}(T_f)=T_{D_{\mathrm{smooth}}f}
\qquad\text{for every smooth } f,
$$

so the distributional operator extends the classical one rather than merely resembling it.
Consequently `CliffordAnalysis.smoothMonogenic_iff_distributionalMonogenic`: a smooth function is
monogenic exactly when the distribution it induces is.

The layer is deliberately narrow. It fixes the whole space rather than an open subset, and the
agreement theorem is stated for smooth functions rather than for locally integrable ones; there
is no distributional Laplacian, no $D^2=-\Delta$ distributionally, and no fundamental solution.
Those are the next steps, not present claims.

## Source layout

```text
CliffordAnalysis/
├── Algebra/
│   ├── Frame.lean
│   └── InternalDirectSum.lean
├── Euclidean/
│   ├── Frame.lean
│   ├── Basis.lean
│   ├── Dirac.lean
│   └── DiracSquare.lean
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
│   ├── HarmonicDimension.lean
│   ├── RightModule.lean
│   ├── RightDirac.lean
│   ├── RightFischerDirectSum.lean
│   ├── TwoSided.lean
│   ├── FischerInner.lean
│   ├── FischerRadialOrthogonal.lean
│   ├── FischerRadialDirectSum.lean
│   ├── MonomialBasis.lean
│   ├── HomogeneousBasis.lean
│   ├── HomogeneousDimension.lean
│   ├── MonogenicDimension.lean
│   └── DegreeOneBasis.lean
├── CK/
│   ├── Polynomial.lean
│   ├── Dirac.lean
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
│   └── Polarization/                    the second proof of DS(l)=0; nothing depends on it
│       ├── NoncommutativePowerSum.lean
│       ├── InclusionExclusion.lean
│       ├── Monogenicity.lean
│       ├── FueterPairPrelude.lean
│       ├── FueterPairContexts.lean
│       ├── FueterContextSwapMembership.lean
│       ├── FueterContextMultiplicity.lean
│       ├── FueterContextRelabel.lean
│       └── FueterPermutationMultiplicity.lean
├── Examples/
│   ├── Dimension.lean
│   ├── Fueter.lean
│   ├── ScalarFischer.lean
│   ├── DiracSquare.lean
│   ├── AmbientProduct.lean
│   ├── CliffordFischer.lean
│   ├── NonVanishing.lean
│   ├── RightDirac.lean
│   └── TwoSided.lean
├── Scalar/
│   ├── Fischer.lean
│   ├── FischerDirectSum.lean
│   ├── FischerInner.lean
│   ├── FischerOrthogonal.lean
│   ├── FischerOperator.lean
│   ├── HarmonicDimension.lean
│   └── Harmonic.lean
├── Distribution/
│   ├── Basic.lean
│   └── Dirac.lean
├── Smooth/
│   ├── Basic.lean
│   ├── Derivative.lean
│   ├── PolynomialRealization.lean
│   ├── Dirac.lean
│   ├── FDeriv.lean
│   ├── Laplacian.lean
│   ├── BasisIndependence.lean
│   └── Local.lean
├── Spherical/
│   ├── Restriction.lean
│   └── Harmonics.lean
```

`CliffordAnalysis.lean` imports the public library surface.

## Documentation

**This file is self-contained, and it has to be.** Everything needed to read, build and judge
the library is either in it or in the Lean sources beside it. This archive is the distribution:
there is no companion website, and the source repository is not public.

A `docs/` tree exists alongside the sources and is **deliberately not part of this archive**.
It holds the theorem/reference audit — an entry point and seven documents covering eight
numbered parts, reviewing the library statement by statement — together with a conventions note
defending $Q(x)=-\sum_i x_i^2$, a survey of structured monogenic bases, an inventory of
mathlib's distribution theory at the pinned revision, the long-term plan, a paper outline, and
the release checklist carrying the measured build, axiom and size evidence. None of it is
machine-checked, and it is written so that every claim is either traceable to a Lean
declaration that builds or explicitly marked as not formalized.

**Because that tree is not distributed, everything a citing reader needs from it is repeated
below.** What follows is not a summary offered for convenience; it is the load-bearing content,
restated so that no claim in this archive depends on a document the reader cannot open.

Three things carry over. The first two are the caveats a citation must not omit; the third is
what the audit can and cannot certify.

**Every module is covered by an audit part, but one layer proves less than its name
suggests.** The last eleven modules outside the audit — the nine polarization modules under
`CliffordAnalysis/CK/`, plus `Examples/ScalarFischer.lean` and `CK/ScalarMul.lean`, the last two
predating the audit's baseline rather than postdating it — were audited in part 8 on
2026-09-22. What that part records matters for anyone citing the polarization layer: **five of
its nine modules prove a combinatorial cancellation that is never identified with the Dirac
image**, so that sub-layer is *not* a second proof of monogenicity and must not be cited as one.
The second proof that does go through is
`CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum_of_polarization`. One module,
`Polynomial/MonogenicDimension.lean`, is named once in passing but has no rows of its own.
Everything else carries row-by-row review against the classical statements.

**The literature labels are attributions, not citations.** `[BDS82]` and `[DSS92]` are not
present in this repository and **were not consulted**. Where a docstring or an audit row
carries one of those labels it means "this is the standard statement, attributed by
convention", and the reference must be pinned down before publication. The Lean definitions and
proofs are independent formalizations.

**What machine-checking does and does not establish.** A green `lake build` proves every
theorem follows from the definitions *in this repository*. It does not prove that a definition
means what its classical name suggests — that gap is the entire subject of the audit, and it is
not something Lean can close. Three consequences are recorded here because the audit that found
them is not in this archive:

- **The canonical Clifford basis is not identified with the Clifford monomials.**
  `euclideanCliffordBasis` is transported through a *linear* equivalence, so every "explicit"
  basis written $e_S \otimes x^\alpha$ is explicit only up to that unidentified transport. The
  caveat is recorded at the definition in `CliffordAnalysis/Euclidean/Basis.lean`. Nothing
  proved about those objects is wrong; what may not be assumed is the monomial formula.
- **`CKPolynomial n` takes values in $\mathrm{Cl}_{0,n}$**, so "CK-monogenic" is *not*
  monogenicity for the $\mathbb R^{n+1}$ Dirac operator without an $e_0$ identification that is
  nowhere formalized.
- **The CK dimension formula is boundary-data dimension transported across CK**, not the
  classical spherical-monogenic formula. The number is right for this library's conventions and
  would be misread under the conventions a reader may silently supply.

The operator algebra $X^2=-|x|^2$, $DX+XD=-2E-n$, $[E,X]=X$, $[E,D]=-D$ is proved but terminal:
nothing else in the library is built on it, as the bullet in the feature list above notes.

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

## Scope and next directions

The repository has completed the polynomial algebraic phase: the explicit `D,X,E,Δ,|x|²` operator algebra (proved, and standing on its own — see the bullet above), Fischer decomposition, finite polynomial CK extension and uniqueness, boundary/monogenic equivalences, explicit homogeneous CK/Fueter bases, their dimension formula, the transported CK/Fueter algebra structure on polynomial monogenics, and finite repeated-product construction from degree-one Fueter generators.

It also contains the smooth Euclidean layer: basis-coordinate smoothness, coordinate derivatives, scalar and Clifford polynomial realization, derivative compatibility, Dirac compatibility, and transfer of polynomial monogenicity to smooth monogenicity, together with the analytic bridge — coordinate derivatives as Fréchet derivatives, the smooth identity $D^2=-\Delta$ against mathlib's `InnerProductSpace.laplacian`, and harmonicity of smooth monogenic functions in mathlib's sense.

The current formalized coefficient model is **Clifford-algebra-valued polynomials/functions**; no irreducibility, Spin/Pin representation theory, or spinor-valued Fischer theorem is claimed.

The polynomial spaces are also available in their classical spherical presentation: restriction to $S^{n-1}$ is injective on each homogeneous piece, so the degree-$d$ spherical monogenics carry the dimension $2^n\binom{n+d-2}{d}$, and the degree-$k$ spherical harmonics carry $\binom{n+k-1}{k}-\binom{n+k-3}{k-2}$. What is absent there is everything analytic about the sphere — surface measure, $L^2(S^{n-1})$, orthogonality, completeness, and any group action.

The Fischer decompositions are *orthogonal*: the scalar Fischer inner product and the Clifford-valued Fischer form (built from Clifford conjugation) make the radial-harmonic and position-monogenic gradings orthogonal families, for real and for Clifford-valued polynomials alike. What is absent there is any *real* inner product on Clifford-valued polynomials — the scalar part of the Clifford form is not extracted and its positive definiteness is not proved — so no `InnerProductSpace` structure, no orthonormal bases, and none of mathlib's inner-product API enters. The classical Fueter polynomials $V_\alpha$ are identified with $\mathrm{CK}(x^\alpha)$ for every $\alpha$, so the Fueter expansion, the right-module Fueter basis and the multinomial expansion of the directional generating function are the classical statements.

The smooth theory has a local form: `CliffordAnalysis/Smooth/Local.lean` carries `CliffordSmoothOn` and `SmoothMonogenicOnNhd`, and proves that a function monogenic on an open $\Omega$ is harmonic there. Natural next analytic steps are therefore monogenic function spaces and their topology, and mean-value/Cauchy-type integral theorems. Integral Clifford analysis remains a longer-term direction and is not part of the present library surface.

Distribution theory is present as a first slice — Clifford-valued distributions on $\mathbb R^n$, the distributional Dirac operator, and its agreement with the smooth one — formalized on top of mathlib's own distribution theory. What is *not* formalized there is stated above and is the larger part: open subsets, locally integrable representatives, the distributional Laplacian, fundamental solutions, and all of distribution theory.

## Mathematical references

The formalization follows standard Euclidean Clifford-analysis conventions and uses the following sources as mathematical references:

- **[BDS82]** F. Brackx, R. Delanghe, and F. Sommen, *Clifford Analysis*, Pitman Research Notes in Mathematics 76, Pitman, 1982. https://hdl.handle.net/1854/LU-697713
- **[DSS92]** R. Delanghe, F. Sommen, and V. Souček, *Clifford Algebra and Spinor-Valued Functions: A Function Theory for the Dirac Operator*, Mathematics and Its Applications 53, Kluwer Academic, 1992. https://doi.org/10.1007/978-94-011-2922-0
- **[BCRS89]** F. Brackx, D. Constales, A. Ronveaux, and H. Serras, “On the harmonic and monogenic decomposition of polynomials,” *Journal of Symbolic Computation* 8(3), 297–304, 1989. https://doi.org/10.1016/S0747-7171(89)80071-9
- **[BDS10]** F. Brackx, H. De Schepper, and V. Souček, “Fischer decompositions in Euclidean and Hermitean Clifford analysis,” *Archivum Mathematicum* 46(5), 301–321, 2010. https://hdl.handle.net/1854/LU-1099690

Module docstrings cite these labels where a source is directly relevant. The Lean definitions
and proofs are independent formalizations rather than transcriptions.

**None of these four were consulted while formalizing**, and none is present in this
repository. A label marks a statement as the standard one, attributed by convention — it is
not a claim that a particular page, chapter or theorem number was checked, and no such number
is ever invented here. Pinning the references down is work that remains before publication.

## AI-assisted development

AI tools were used extensively during implementation and proof engineering, including code generation, proof search, refactoring, and documentation assistance. Responsibility for the mathematical content remains with the author: theorem statements, conventions, assumptions, coefficient models and publication-level claims are the author's, and Lean provides machine-checked verification of the formal proofs. What that verification does **not** cover is whether a formal definition means what its classical name suggests, which is the subject of the theorem/reference audit. Note in particular that the four references below were *not* consulted during formalization — the labels attribute statements by convention, so no claim here has been checked against a source text.

## Build

The project uses Lean `v4.34.0` and pins mathlib to a compatible revision in `lakefile.lean` and `lake-manifest.json`.

```bash
lake build
```

The repository maintains a zero-`sorry`, warning-free build on `main`, and this is enforced rather than merely intended. The library is built with `warningAsError`, so any Lean warning fails the build, and continuous integration additionally rejects any occurrence of `sorry` or `admit` in the sources.

Note that because the mathlib revision is pinned exactly, a deliberate mathlib bump that introduces new deprecations will fail the build until those are addressed.

## License

Released under the Apache 2.0 license. See `LICENSE`.