# Clifford Analysis in Lean

A Lean/mathlib formalization of foundational **Euclidean Clifford analysis**, developed from an abstract Dirac-operator factorization through Fischer decomposition, polynomial Cauchy–Kovalevskaya extension, constructive polynomial monogenic bases, and a smooth Euclidean layer — realization, the local theory, the Cauchy kernel, reflections, the $\mathrm{Spin}$ action and the inversion — and special polynomials: the Clifford–Hermite polynomials with Rodrigues' formula, and the Cauchy–Kovalevskaya extensions of $x^sP_k$ through Gegenbauer polynomials. The polynomial operator algebra is proved alongside these rather than underneath them — see the note on its bullet below.

The library formalizes:

- the abstract algebraic identity $D^2=-\Delta$ for commuting coordinate operators and a negative orthonormal Clifford frame;
- the canonical Euclidean Clifford frame on `Fin n → ℝ`;
- the canonical real basis of $\mathrm{Cl}_{0,n}$ identified with the ordered monomials $e_S=e_{i_1}\cdots e_{i_k}$, and their **multiplication table** $e_Se_T=\pm e_{S\triangle T}$ with the classical sign, the conjugation $\bar e_S=(-1)^{|S|(|S|+1)/2}e_S$, and $[\bar a a]_0=\sum_S a_S^2$;
- Clifford-valued multivariate polynomials and their coordinate derivatives;
- homogeneous polynomial, harmonic, and monogenic pieces;
- the Euler and position-vector operators and the polynomial operator algebra $X^2=-|x|^2$, $DX+XD=-2E-n$, $[E,X]=X$, and $[E,D]=-D$, stated in this repository's conventions — the first two flip sign under the opposite quadratic form, and $X^2=-|x|^2$ holds by definition of $|x|^2$ (the earned content is `polynomialRadiusSquared_tmul`). **These are results, not foundations**: `Polynomial/OperatorRelations.lean` has one consumer, `Polynomial/MonogenicCriterion.lean`, which uses $[E,D]=-D$ for $\Delta(Xf)=X\Delta f+2Df$; nothing else below is built on them;
- **reflections preserve monogenicity**: for a unit vector $w$, $x\mapsto w f(wxw)$ is monogenic when $f$ is [DSS92, II.1.9.1], with the linear change of variables and its chain rule $\partial_i(p\circ A)=\sum_j A_{ji}(\partial_j p)\circ A$ and products of reflections — the $\mathrm{Spin}$ action $L(s)f(x)=sf(\bar sxs)$ for $s=vw$, which commutes with $D$ and with $X$ [DSS92, II.1.12.2, Prop. 1] (`Polynomial/LinearSubstitution.lean`), identified with mathlib's `spinGroup` in `Polynomial/SpinAction.lean` — the action is defined for every $s\in\mathrm{Spin}$ from its conjugation matrix, needing no Cartan–Dieudonné, commuting with both $D$ and $X$ since the conjugation matrix is orthogonal, and packaged as a monoid homomorphism $\mathrm{Spin}\to\mathrm{End}_{\mathbb R}$ (not a `MulAction` instance: left multiplication is a different action); and all of it on **smooth** functions, at a point, on a neighbourhood and globally, through the chain rule $\partial_i(f\circ A)(x)=\sum_j A_{ji}(\partial_j f)(Ax)$ and the single identity $D(a\,(f\circ A))=b\,(Df)\circ A$ when $\sum_i A_{ji}e_ia=be_j$ (`Smooth/LinearSubstitution.lean`);
- $\Delta(Xf)=X\Delta f+2Df$, hence $f$ is monogenic iff $f$ and $Xf$ are both harmonic [DSS92, II.0.2.5] — on polynomials (`Polynomial/MonogenicCriterion.lean`) and on smooth functions (`Smooth/Position.lean`, with the product rule $\partial_i(uf)=(\partial_iu)f+u\partial_if$ proved through the coordinate multiplication as a bilinear map; globally and on an open set);
- the angular operator $\Gamma=-XD-E$ of [DSS92, II.1.12.1], with $2\Gamma=n-(XD-DX)$ and its eigenvalues $-k$ and $k+n-1$ on the monogenic Fischer pieces $X^{2j}M_k$ and $X^{2j+1}M_k$ (`Polynomial/Angular.lean`), and the converse: a joint eigenvector of $E$ and $\Gamma$ is a single piece $X^sM$, with $s$ determined (`Polynomial/AngularSpectrum.lean`, `Polynomial/HomogeneousComponent.lean`);
- the **Clifford–Hermite polynomials** $H_s(P_k)=(x-D)^sP_k$ of [DSS92, III.1.2]: the closed form $H_{2p}(P_k)=\sum_i\binom pi\prod_{i\le l<p}(2l+2k+n)\,x^{2i}P_k$ (and $H_{2p+1,k}=x\,H_{2p,k+1}$), the dimension shift $H_s(P_k)=h(x)P_k$ with $h$ the polynomial of $H_s(1)$ on $\mathbb R^{n+2k}$, leading coefficient $1$, $DH_{s+1}=-C(s+1)H_s$ and the differential equation, and the coefficients as Pochhammer symbols — which shows that the source's $(-2)^p$ in its ${}_1F_1$ form [DSS92, III.1.2.4, Theorem 2] should be $2^p$, pinned by the witness $H_2(1)=x^2+n$ (`Polynomial/CliffordHermite.lean`, `Examples/CliffordHermite.lean`); and, on smooth functions, $D(e^{-|x|^2/2}f)=e^{-|x|^2/2}(D-x)f$ and **Rodrigues' formula** $H_s(P)=e^{|x|^2/2}(-D)^s(e^{-|x|^2/2}P)$ for every Clifford polynomial $P$ (`Smooth/Rodrigues.lean`; no $L^2$ theory);
- homogeneous harmonic and full homogeneous Fischer decomposition — existence, uniqueness of the coefficients, and the one-step splitting as a direct sum of subspaces;
- harmonic and monogenic projection operators;
- the Cauchy kernel $x/|x|^n$ is **left and right monogenic**, hence harmonic, on $\mathbb R^n\setminus\{0\}$ [DSS92, II.0.2.2] (`Smooth/CauchyKernel.lean`; no $DE=\delta$);
- **the inversion preserves monogenicity**: $I^*f(x)=\frac{x}{|x|^n}f\bigl(\frac{x}{|x|^2}\bigr)$ is monogenic at $x\ne0$ whenever $f$ is monogenic at $x/|x|^2$, and $I^{*2}=-1$ [DSS92, II.1.9.2] — through the chain rule $\partial_i(f\circ\varphi)(x)=\sum_j(\partial_i\varphi_j)(x)\,(\partial_jf)(\varphi x)$ for any differentiable $\varphi$ and the identity $D(I^*f)(x)=-|x|^{-n-2}\,x\,(Df)(x/|x|^2)$, proved directly from $DE=0$ rather than through the Kelvin transform the source's proof goes through, which mathlib lacks; for $n\ge2$, $I^*f\to0$ at infinity when $f$ is continuous at $0$ (`Smooth/Inversion.lean`); $I^*$ turns homogeneity of degree $k$ into $1-n-k$, so it sends inner spherical monogenics of order $k$ to **outer** ones — monogenic on $\mathbb R^n\setminus\{0\}$ and homogeneous of degree $-(k+n-1)$ [DSS92, II.1.1] — injectively, the forward half of the isomorphism of [DSS92, II.1.2, Remark (5)], with $E$ the case $k=0$, and as linear algebra a real-linear injection of $M^+(k)$ into the subspace $M^-(k)$ for $n\ge1$; for $n\ge2$ **every outer spherical monogenic is an inversion**, so $I^*:M^+(k)\cong M^-(k)$ is a linear isomorphism and $\dim M^-(k)=2^n\binom{n+k-2}{k}$, while for $n=1$ this fails (`Spherical/OuterMonogenic.lean`) — through a removable-singularity theorem for homogeneous monogenics of natural degree on $\mathbb R^n\setminus\{0\}$ (`Spherical/HomogeneousMonogenic.lean`) whose one analytic input is that a scale-invariant harmonic function on $\mathbb R^n\setminus\{0\}$ is constant for $n\ge2$, proved by one integration by parts on $\mathbb R^n$ against a radial cut-off, not on the sphere (`Smooth/ScaleInvariantHarmonic.lean`); and reflections in an arbitrary hyperplane $x\mapsto y+w(x-y)w$ and an arbitrary sphere $x\mapsto u+R^2\frac{x-u}{|x-u|^2}$ preserve monogenicity [DSS92, II.1.9], each the origin case conjugated by an affine change of variable, and the hyperplane reflection is the $R\to\infty$ limit of the reflections in the spheres of radius $R$ centred at $-Rw$ (`Smooth/SphereReflection.lean`);
- the smooth operator relations (`Smooth/Euler.lean`): $DX+XD=-2E-n$, $[E,X]=X$, $[E,D]=-D$ on smooth functions, also on an open set for $f$ smooth only there, and **Euler's identity** $Ef=\lambda f$ for positively homogeneous $f$ of any real degree; hence, with $\Gamma=-XD-E$, inner spherical monogenics of order $k$ are $\Gamma$-eigenfunctions with eigenvalue $-k$ and **outer** ones with eigenvalue $k+n-1$, off the origin (`Spherical/OuterMonogenic.lean`);
- a finite polynomial Cauchy–Kovalevskaya extension with boundary recovery, monogenicity, coefficient recurrence, and uniqueness;
- the conjugate CK operator $\bar D=\partial_0-\underline D$ and $D\bar D=\bar DD=\Delta_{n+1}$ [BDS82, 8.4], so CK-monogenic polynomials are harmonic in $n+1$ variables (`CK/ConjugateDirac.lean`);
- conversely, **every harmonic polynomial on $\mathbb R^{n+1}$, $n\ge1$, is the scalar part of a CK-monogenic polynomial** [BDS82, 8.6], through the source's formula $f=u+\int_0^1t^{n-1}\bar Du(tx)\,x\,dt-[\,\cdot\,]_0$, which on a homogeneous $u$ of degree $k$ is $u+(V-[V]_0)/(k+n-1)$ with $V=\bar Du\cdot x$; for $n=0$ it fails, $x_0$ being harmonic and the scalar part of no monogenic polynomial (`CK/HarmonicScalarPart.lean`); and the same for the library's $D=\sum e_i\partial_i$ on $\mathbb R^n$, which no source states, for $n\ne1$, through $u+(V-[V]_0)/(k+n-2)$ with $V=x\cdot Du$, and not for $n=1$ (`Polynomial/HarmonicScalarPart.lean`);
- the boundary-data/CK-monogenic equivalence and its real-linear refinement;
- the CK extension of the Fischer building blocks, $\mathrm{CK}(x^sP_k)=\sum_{j\le s}\frac{\kappa_s\kappa_{s-1}\cdots\kappa_{s-j+1}}{j!}\,x_0^j\,x^{s-j}P_k$ with $D(x^tP_k)=-\kappa_tx^{t-1}P_k$ [DSS92, III.2.2, Theorem 2.2.1, in series form] and in the source's closed form $A_k^s\bigl(G_s^\mu+\frac{2\mu}{s+2\mu}G_{s-1}^{\mu+1}x\bigr)P_k$ through the Gegenbauer polynomials $C_s^\mu$, $G_s^\mu=r^sC_s^\mu(x_0/r)$, for $\mu=\frac{n-1}2+k>0$ (`CK/Gegenbauer.lean`), and the resulting **Fischer decomposition of the CK-monogenics** of degree $d$ as the direct sum of the $\mathrm{CK}(x^sM_{d-s})$ [DSS92, III.2.2, Theorem 2.2.3 (i)] (`CK/PositionPowerExtension.lean`);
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
- the **right Dirac operator** and the left/right duality by grade reversion — on polynomials and, locally, on smooth functions (`Smooth/RightDirac.lean`) — with $D_r^2=-\Delta$ on polynomials,
  the dimensions of the right monogenic spaces, and the right Fischer decomposition
  $P_d=\bigoplus_sM^r_{d-s}x^s$ transported along the duality;
- the **Fischer inner product** on real polynomials and the **Clifford-valued Fischer form** built
  from Clifford conjugation, with $x_i$ adjoint to $\partial_i$, $|x|^2$ adjoint to $\Delta$ and
  $x$ adjoint to $-D$, so that the scalar, harmonic and monogenic Fischer decompositions are all
  **orthogonal** direct sums;
- the **scalar part** of the Clifford-valued Fischer form, $[\langle f,f\rangle]_0=\sum_S\langle f_S,f_S\rangle$ over the Clifford coordinates $f_S$, which is positive definite, so that "orthogonal" holds for a genuine real inner product;
- degree-one Fueter variables and higher CK/Fueter monomials, together with the Dirac recursion for their *boundary data*;
- an associative transported CK/Fueter product, and the real algebra structure it induces on polynomial CK-monogenic solutions;
- explicit finite repeated-product constructions of arbitrary Fueter monomials from degree-one generators, using the transported CK product;
- the **classical symmetrized Fueter polynomial** `V_α`, with `V_α = CK(x^α)` proved for every exponent (`CliffordAnalysis/CK/SymmetrizedGeneral.lean`), so that the Fueter expansion and the right-module Fueter basis hold for the `V_α` verbatim; separately, for every real direction and degree, the directional identity $(\langle t,x\rangle-x_0e_t)^d=\mathrm{CK}(\langle t,x\rangle^d)$ and its expansion $\sum_{|k|=d}\tfrac{d!}{k!}\,t^kV_k$ into the Fueter polynomials (`CliffordAnalysis/CK/GeneratingFunction.lean`);
- **three independent proofs** that the symmetrized Fueter sums are monogenic — the direct one, one by positional polarization, and one through pair contexts — independent by checked import closure (`CliffordAnalysis/CK/Polarization/`);
- **two-sided monogenics** — on polynomials and, locally, on smooth functions (`Smooth/TwoSided.lean`) — with reversion invariance, harmonicity, and a witness that they form a proper subspace of the left and of the right monogenics; the Cauchy kernel is two-sided monogenic off the origin;
- the scalar specialization of the harmonic Fischer decomposition, $p=\sum_j|x|^{2j}H_j$, with uniqueness, and the identification of its formal Laplacian with mathlib's, so that scalar harmonic polynomials realize as harmonic functions;
- a smooth Clifford-valued function model defined through the canonical finite real Clifford basis, with no arbitrary norm imposed on the Clifford algebra — and a proof that this model is *canonical*: smoothness is independent of the chosen basis and agrees with `ContDiff` for any compatible norm;
- scalar and Clifford polynomial realization as Euclidean functions;
- compatibility of polynomial realization with coordinate derivatives and with the left Euclidean Dirac operator;
- transfer of polynomial monogenicity to smooth monogenicity;
- identification of the coordinate derivatives with directional Fréchet derivatives, hence their smoothness and commutation;
- the smooth Dirac-square identity $D^2=-\Delta$ against mathlib's `InnerProductSpace.laplacian`, and harmonicity of smooth monogenic functions in mathlib's sense;
- a local smooth theory on an open set, including the classical statement that a function monogenic on $\Omega$ is harmonic on $\Omega$;
- Clifford-valued distributions on $\mathbb R^n$ built on mathlib's `Distribution`, the distributional Dirac operator, and its agreement with the smooth Dirac operator on smooth functions.

The implementation is deliberately layered: the Clifford-algebra calculation is proved once abstractly and then reused in the Euclidean, polynomial, CK spatial and smooth realizations.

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

### The angular operator and the monogenicity criterion

Splitting $x\partial_x=-r\partial_r-\Gamma$ as in [DSS92, II.1.12.1, (1.39)(iv)] and reading
$r\partial_r$ as the Euler operator $E$ defines the angular operator on polynomials,

$$
\Gamma=-XD-E\qquad(\texttt{CliffordAnalysis.polynomialAngular}),
$$

and the anticommutator $DX+XD=-2E-n$ puts it in the algebra generated by $X$ and $D$:
$2\Gamma=n-(XD-DX)$ (`CliffordAnalysis.polynomialAngular_two_smul`). On the monogenic Fischer
pieces it acts by a scalar: for $M$ homogeneous monogenic of degree $k$,

$$
\Gamma(X^sM)=\begin{cases}-k\,X^sM,& s\text{ even},\\ (k+n-1)\,X^sM,& s\text{ odd}\end{cases}
\qquad(\texttt{CliffordAnalysis.polynomialAngular\_polynomialPositionPower}),
$$

[DSS92, II.1.12.1, Proposition 3 (i)], stated over $\mathbb R$ so that $k+n-1$ is not truncated.
Within one degree these eigenvalues are pairwise distinct for every $n\ge1$
(`CliffordAnalysis.angularEigenvalue_injOn`), and the converse holds — [DSS92, II.1.12.1,
Proposition 4]: for $0<n$, a nonzero polynomial with $EP=\lambda P$ and $\Gamma P=\mu P$ has
$\lambda=l\in\mathbb N$ and is a single piece $X^sM$ with $s\le l$ and $M$ monogenic of degree
$l-s$, and $s$ is determined by $P$ (`CliffordAnalysis.exists_eq_polynomialPositionPower_of_eigen`,
`CliffordAnalysis.eq_of_polynomialPositionPower_eq`). The source states no dimension hypothesis;
`0 < n` is the one needed, and the witnesses in `Examples/Angular.lean` show the two eigenvalues
coinciding at $n=1$, $k=0$, between different degrees.

The Laplacian of a position multiple gives the monogenicity criterion of [DSS92, II.0.2.5,
eq. (0.24)]:

$$
\Delta(Xf)=X\Delta f+2Df,\qquad\text{so}\qquad Df=0\iff \Delta f=0\ \text{and}\ \Delta(Xf)=0
$$

(`CliffordAnalysis.polynomialLaplacian_polynomialPosition`,
`CliffordAnalysis.polynomialMonogenic_iff_harmonic_and_position`). It is the source's statement
for smooth functions too, and is proved there as well, globally and on an open set, through a
product rule for $x\,f$ (`CliffordAnalysis.smoothMonogenic_iff_harmonic_and_position`,
`CliffordAnalysis.smoothMonogenicOnNhd_iff_harmonic_and_position`).

### Reflections and the Spin action

A linear change of variables $p\mapsto p\circ A$ is formalized on scalar and Clifford-valued
polynomials, with the chain rule $\partial_i(p\circ A)=\sum_jA_{ji}\,(\partial_jp)\circ A$
(`CliffordAnalysis.pderiv_scalarLinearSubst`), which mathlib has only for renamings of variables.
For a unit vector $w$, $w\,e_j\,w=e_j-2w_jw$ (`CliffordAnalysis.cliffordSandwich_standardBasisVector`),
so $x\mapsto wxw$ *is* the reflection in $w^\perp$ in this library's convention, and

$$
R_wf(x)=w\,f(wxw)\quad\text{has}\quad D(R_wf)=-R_w(Df)
$$

(`CliffordAnalysis.polynomialDirac_polynomialReflection`): reflections preserve monogenicity
[DSS92, II.1.9.1] (`CliffordAnalysis.polynomialMonogenic_polynomialReflection`), and so does every
product of them.

The $\mathrm{Spin}$ action is stated in mathlib's sense. For $s$ in mathlib's `spinGroup`, the
conjugation $v\mapsto s\,v\,\bar s$ has a matrix — it exists by mathlib's own theorem that
conjugation by `spinGroup` keeps vectors vectors, so no Cartan–Dieudonné factorization is needed
— and $L(s)f(x)=s\,f(\bar sxs)$ commutes with $D$ and with $X$ and preserves monogenicity
[DSS92, II.1.12.2, Proposition 1] (`CliffordAnalysis.polynomialDirac_spinSubst`,
`CliffordAnalysis.polynomialPosition_spinActionLinear`,
`CliffordAnalysis.polynomialMonogenic_spinActionLinear`). The action is a monoid homomorphism
`spinActionHom : spinGroup Q →* Module.End ℝ (CliffordPolynomial n)`, deliberately not a
`MulAction` instance, since `spinGroup` also acts on the same space by left multiplication.

Everything here holds on smooth functions as well — reflections, the action of every
$s\in$ `spinGroup`, and the commutation with $D$ and $X$, at a point, near a set and globally
(`CliffordAnalysis.SmoothMonogenic.smoothReflection`,
`CliffordAnalysis.SmoothMonogenic.smoothSpinAction`,
`CliffordAnalysis.smoothPosition_smoothSpinAction`, `CliffordAnalysis.smoothSpinActionHom`) — and
realization carries the polynomial action to the smooth one. Nothing is transported to the sphere.

### The Clifford–Hermite polynomials

For $P_k$ homogeneous monogenic of degree $k$, [DSS92, III.1.2.3, (1.28)] defines the
Clifford–Hermite polynomials by $H_s(P_k)=(-D_+)^sP_k$ with $D_+=D-x$. Here
$H_s(f)=(X-D)^sf$ (`CliffordAnalysis.cliffordHermite`), so the recurrence $H_{s+1}=(X-D)H_s$ is the
definition, and

$$
H_{2p}(P_k)=\sum_{i=0}^{p}\binom pi\prod_{l=i}^{p-1}(2l+2k+n)\;X^{2i}P_k,
\qquad H_{2p+1,k}=X\,H_{2p,k+1}
$$

(`CliffordAnalysis.cliffordHermite_eq_hermiteSum`): a real polynomial in $X$ of degree and parity
$s$ with leading coefficient $1$, times $P_k$. Its Dirac derivative is
$DH_{s+1}(P_k)=-C(s+1)\,H_s(P_k)$ with $C(t)=t$ for even and $t+2k+n-1$ for odd $t$ [DSS92,
III.1.2.3, Remarks (2)–(3)] (`CliffordAnalysis.polynomialDirac_cliffordHermite_succ`), hence the
differential equation $(D-X)DH_s=C(s)H_s$ (Theorem 4). The coefficients are the Pochhammer
symbols $2^{p-i}\binom pi(n/2+k+i)_{p-i}$ (`CliffordAnalysis.hermiteCoeff_eq_ascPochhammer`), those
of $2^p(n/2+k)_p\,{}_1F_1(-p;n/2+k;-x^2/2)$.

They depend on $n$ and $k$ only through $n+2k$, which is the source's Corollary to Theorem 1
[DSS92, III.1.2.3, p. 305]: $H_s(P_k)=h(X)P_k$ in $\mathbb R^n$, where $h$ is the real polynomial
with $H_s(1)=h(X)\cdot1$ in $\mathbb R^{n+2k}$ (`CliffordAnalysis.hermiteRadial`,
`CliffordAnalysis.cliffordHermite_eq_aeval_hermiteRadial`,
`CliffordAnalysis.cliffordHermite_ofClifford_one`). The source derives it from Rodrigues'
formula; here it comes from the closed form.

**The source has a sign error there.** [DSS92, III.1.2.4, Theorem 2] writes $(-2)^p$ in place of
$2^p$, which contradicts its own definition and its statement that the leading coefficient is $1$
(p. 305): at $p=1$, $k=0$ it gives $-x^2-n$, while $(x-\partial)^2\,1=x^2+n$
(`CliffordAnalysis.Examples.cliffordHermite_two_polynomialOne`). The closed form here is derived
from the definition, not transcribed.

The source's exponential form holds on smooth functions: with the Gaussian
$\gamma=e^{-|x|^2/2}$ (the source's $e^{x^2/2}$, since $x^2=-|x|^2$), $D(\gamma f)=\gamma(Df-xf)$
wherever $f$ is differentiable (`CliffordAnalysis.smoothDirac_gaussian_smul`), and Rodrigues'
formula

$$
H_s(P)=e^{|x|^2/2}\,(-D)^s\bigl(e^{-|x|^2/2}P\bigr)
$$

holds for every Clifford polynomial $P$, not only for the $P_k$ the source states it for
(`CliffordAnalysis.cliffordPolynomialRealize_cliffordHermite_eq_rodrigues`, [DSS92, III.1.2.3,
Theorem 1]). Orthogonality, completeness and the norms in $L^2(\mathbb R^n;e^{x^2/2})$ are not
formalized.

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

The scalar part is extracted and positive definite. The monomials multiply by the classical
table $e_Se_T=\pm e_{S\triangle T}$ with an explicit sign
(`CliffordAnalysis.euclideanCliffordMonomial_mul`), the conjugation acts on them by
$\bar e_S=(-1)^{|S|(|S|+1)/2}e_S$ (`CliffordAnalysis.cliffordConj_euclideanCliffordMonomial`),
so $[\bar e_S e_T]_0=\delta_{ST}$ and $[\bar a a]_0=\sum_S a_S^2$
(`CliffordAnalysis.cliffordScalarCoord_cliffordConj_mul_self`). On Clifford-valued polynomials
$[\langle f,f\rangle]_0=\sum_S\langle f_S,f_S\rangle$ over the Clifford coordinates $f_S$
(`CliffordAnalysis.cliffordScalarCoord_cliffordFischerInner_self`): nonnegative, and zero only at
$f=0$. Every orthogonality above is therefore an orthogonality for a genuine real inner product.
What is *not* done is to re-derive the direct sums from it; they still rest on the uniqueness
theorems.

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

### The conjugate CK operator and harmonic scalar parts

With the conjugate operator $\bar D=\partial_0-\underline D$ (`CliffordAnalysis.ckConjugateDirac`)
and the Laplacian in all $n+1$ variables, $D\bar D=\bar DD=\Delta_{n+1}$ [BDS82, 8.4]
(`CliffordAnalysis.ckDirac_ckConjugateDirac`, `CliffordAnalysis.ckConjugateDirac_ckDirac`), so every
CK-monogenic polynomial is harmonic in $n+1$ variables
(`CliffordAnalysis.ckLaplacian_eq_zero_of_ckDirac_eq_zero`). This does not identify `ckDirac` with
the Dirac operator of $\mathrm{Cl}_{0,n+1}$; the coefficients stay in $\mathrm{Cl}_{0,n}$.

Conversely, **every harmonic polynomial on $\mathbb R^{n+1}$, $n\ge1$, is the scalar part of a
CK-monogenic polynomial** (`CliffordAnalysis.exists_ckDirac_eq_zero_ckScalarPart_eq`), through the
formula of [BDS82, 8.6]:

$$
f=u+\int_0^1t^{n-1}\,\bar Du(tx)\,x\,dt-\Bigl[\int_0^1t^{n-1}\,\bar Du(tx)\,x\,dt\Bigr]_0 ,
$$

with $x=x_0+\sum_ie_ix_i$ and $[\cdot]_0$ the scalar part. On a homogeneous $u$ of degree $k$ the
integral is $V/(k+n-1)$ with $V=\bar Du\cdot x$ (`CliffordAnalysis.ckHarmonicLift`), and an
arbitrary harmonic polynomial is lifted one homogeneous component at a time. The hypothesis
$n\ge1$ is the source's $m\ge1$ and is necessary: for $n=0$ the CK operator is $\partial_0$, and
$x_0$ is harmonic but the scalar part of no monogenic polynomial
(`CliffordAnalysis.not_exists_ckDirac_eq_zero_ckScalarPart_eq_X`). It is the one statement of the
CK layer that fails at $n=0$, and fails non-vacuously; everything above in this section holds
there.

The same holds for the library's main operator $D=\sum_ie_i\partial_i$ on $\mathbb R^n$, which no
source states: **for $n\ne1$, every harmonic polynomial on $\mathbb R^n$ is the scalar part of a
monogenic one** (`CliffordAnalysis.exists_polynomialDirac_eq_zero_polynomialScalarPart_eq`). With
$V=x\cdot Du$ one has $DV=-(2k+n-2)\,Du$ and $[V]_0=-ku$, so $u+(V-[V]_0)/(k+n-2)$ is the lift
(`CliffordAnalysis.harmonicLift`). On $\mathbb R^1$, $x_1$ is harmonic and the scalar part of no
monogenic polynomial (`CliffordAnalysis.not_exists_polynomialDirac_eq_zero_polynomialScalarPart_eq_X`):
in both settings the statement fails exactly in total dimension one.

### CK extensions of the Fischer pieces

For $M$ homogeneous monogenic of degree $k$ on $\mathbb R^n$, write $D(X^tM)=-\kappa_tX^{t-1}M$,
so $\kappa_t=t$ for even $t$ and $t+2k+n-1$ for odd $t$. The Dirac iterates of $X^sM$ vanish from
order $s+1$ on, and the CK extension is the finite series

$$
\mathrm{CK}(X^sM)=\sum_{j=0}^{s}\frac{\kappa_s\kappa_{s-1}\cdots\kappa_{s-j+1}}{j!}\,x_0^j\,X^{s-j}M
\qquad(\texttt{CliffordAnalysis.ckExtension\_polynomialPositionPower}),
$$

[DSS92, III.2.2, Theorem 2.2.1] in series form. The source states it in closed form through the
Gegenbauer polynomials $C_s^\mu$, defined here by their explicit sum (`CliffordAnalysis.gegenbauer`;
mathlib has none), and that form is proved too: with $\mu=(n-1)/2+k$,
$G_s^\mu(x_0,R)=r^sC_s^\mu(x_0/r)$ for $R=r^2=x_0^2+|x|^2$ (`CliffordAnalysis.eval_ckGegenbauer`)
and the source's constants $A_k^s$ (Remark 2.2.2 (1)),

$$
\mathrm{CK}(X^sM)=A_k^s\Bigl(G_s^\mu+\frac{2\mu}{s+2\mu}\,G_{s-1}^{\mu+1}\,X\Bigr)M
$$

(`CliffordAnalysis.ckExtension_polynomialPositionPower_eq_ckGegenbauerExtension`), for
$n+2k\ge2$: at $n=1$, $k=0$ the Gegenbauer normalization degenerates, and the series form covers
that case. The proof follows neither the source's polar coordinates nor any hypergeometric
identity: a two-term coefficient identity gives $\partial_0G_{s+1}^\mu=(s+2\mu)G_s^\mu$, so the
closed form and the CK extension satisfy the same recursion in $s$ and have the same boundary
value, and a CK polynomial is determined by its $x_0$-derivative and its boundary value.

Carrying the Fischer decomposition across CK gives the decomposition of the homogeneous
CK-monogenics [DSS92, III.2.2, Theorem 2.2.3 (i)]: for $0<n$, the degree-$d$ CK-monogenic
polynomials are the internal direct sum of the pieces $\mathrm{CK}(X^sM_{d-s})$
(`CliffordAnalysis.ckPositionMonogenicPiece_iSupIndep`,
`CliffordAnalysis.iSup_ckPositionMonogenicPiece`). Part (ii) of the source's theorem, orthogonality
in $L^2(S^m)$, needs integration on the sphere and is not formalized.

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
no orthogonality, and the `Spin` action — on polynomials (`Polynomial/SpinAction.lean`) and on smooth functions
on $\mathbb R^n$ (`Smooth/LinearSubstitution.lean`) — is not transported to the sphere. "Spherical monogenic" here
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

where $e_S$ ranges over the canonical real Clifford basis — which is the basis of ordered
Clifford monomials $e_S=e_{i_1}\cdots e_{i_k}$, $i_1<\cdots<i_k$
(`CliffordAnalysis.euclideanCliffordBasis_eq_monomial`), although it is defined by transport from
the exterior algebra along a merely linear equivalence.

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

Since $\mathrm{CK}(1)$ is a two-sided identity on monogenics — and is the constant $1$
(`CliffordAnalysis.ckProductOne_eq_one`), so the unit is the ambient unit even though the product
is not the ambient product — the real subspace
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

The construction just described uses the *transported* product $\star$, which is pointwise
multiplication of the boundary data ([BDS82, 14.11]'s Cauchy-Kowalewski product). The classical Fueter polynomial of [BDS82] is a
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

**Two further routes to $DS(l)=0$** occupy the ten modules under
`CliffordAnalysis/CK/Polarization/`, and they split them exactly. That is measured by which
modules each proof term uses, theorem bodies included, not by imports, which overlap for
incidental reasons.

*Polarization, four modules.* `CliffordAnalysis/CK/Polarization/NoncommutativePowerSum.lean`
expands a power of a finite sum in an arbitrary semiring over *words* — functions
$\mathrm{Fin}\,d\to\alpha$ evaluated in order — which is the correct indexing when the product
does not commute (`CliffordAnalysis.pow_fintype_sum_eq_orderedFunctionSum`). mathlib has no such
expansion, and it is the one theorem of these ten modules that is Clifford-free and new.
`CliffordAnalysis/CK/Polarization/InclusionExclusion.lean` collapses the expansion onto the
surjective words by the alternating superset cancellation
(`CliffordAnalysis.alternating_superset_sum_eq_ite_univ`, which is mathlib's
`Finset.sum_powerset_neg_one_pow_card` reindexed by complement and stated over any ring), and
`CliffordAnalysis/CK/Polarization/FueterPermutationReindex.lean` reindexes the symmetrized sum
from `List.permutations` to `Equiv.Perm (Fin d)`. Together they give the positional polarization
identity: $S(l)$ is an alternating real-linear combination of powers
$\bigl(\sum_{p\in s}z_{l_p}\bigr)^{|l|}$ over selected position sets $s$, and each such power
is a power of a *directional* Fueter variable and monogenic for that reason alone
(`CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum_of_polarization` in
`CliffordAnalysis/CK/Polarization/Monogenicity.lean`).

*Pair contexts, six modules.* The Dirac operator of an ordered Fueter word is the sum of its
pair obstructions $W(u)\,[e_b,z_a]\,W(v)\,W(w)$ over the ways of marking an earlier letter $a$
and a later letter $b$ (`CliffordAnalysis.ckDirac_ckFueterWordProduct`). Summed over
permutations, this identifies $DS(l)$ with a context sum
(`CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum_eq_ckFueterPairContextsSum`), which a
sign-reversing involution on contexts cancels for every word, repeated letters included
(`CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum_of_context` in
`CliffordAnalysis/CK/Polarization/DiracExpansion.lean`).

The value of both routes is the independence and the combinatorics, not the conclusion: the
identification $V_\alpha=\mathrm{CK}(x^\alpha)$ and its corollaries are the same propositions
over the same definitions as above and are not restated. The three proofs are independent
structurally — none of `CK/SymmetrizedGeneral.lean`, `CK/Polarization/Monogenicity.lean` and
`CK/Polarization/DiracExpansion.lean` is among another's transitive imports, so none can appeal
to another's result — and the proof terms, walked with theorem bodies included, confirm it.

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
`CliffordFrame.contract_symmetric`; `dirac_sq` is then instantiated four times — Euclidean,
polynomial, CK spatial and smooth — and the local layer adds no fifth instantiation.

What is *not* localized: smoothness is still $C^\infty$ where $C^2$ would suffice for the Dirac
square. That is a separate, invasive change to the derivative layer.

### The Cauchy kernel, the inversion and reflections in spheres

The Cauchy kernel $E(x)=x/|x|^n$ (`CliffordAnalysis.cauchyKernel`) — the source's $\bar x/(A_n|x|^n)$ times $-A_n$, since $\bar x=-x$ —
is left and right monogenic, hence harmonic, on $\mathbb R^n\setminus\{0\}$ [DSS92, II.0.2.2]
(`CliffordAnalysis.smoothMonogenicOnNhd_cauchyKernel`,
`CliffordAnalysis.smoothTwoSidedMonogenicOnNhd_cauchyKernel`, `CliffordAnalysis.harmonicOnNhd_cauchyKernel`),
and for $n\ge2$ it vanishes at infinity (`CliffordAnalysis.tendsto_cauchyKernel_cocompact`). The
distributional identity $DE=\delta$ is **not** formalized; it needs integration by parts on
$\mathbb R^n\setminus B(0,\varepsilon)$.

The inversion $I^*f(x)=E(x)\,f(x/|x|^2)$ [DSS92, II.1.9.2] preserves monogenicity: from the chain
rule for an arbitrary differentiable change of variables,

$$
D(I^*f)(x)=-|x|^{-n-2}\,x\,(Df)\bigl(x/|x|^2\bigr)
\qquad(\texttt{CliffordAnalysis.smoothDirac\_smoothInversion\_apply}),
$$

so $I^*f$ is monogenic at $x\ne0$ whenever $f$ is monogenic at $x/|x|^2$, and near the inverted
set (`CliffordAnalysis.SmoothMonogenicOnNhd.smoothInversion`); moreover $I^{*2}=-1$
(`CliffordAnalysis.smoothInversion_smoothInversion`), and for $n\ge2$, $I^*f\to0$ at infinity when
$f$ is continuous at $0$ (`CliffordAnalysis.tendsto_smoothInversion_cocompact`). The source reaches this through the Kelvin transform of $\Delta$; the
proof here computes $D(E\,g)$ directly, because mathlib has no Kelvin transform.

The reflections of a function in an arbitrary hyperplane and in an arbitrary sphere,
$w\,f\bigl(y+w(x-y)w\bigr)$ and $R^{n-1}E(x-u)\,f\bigl(u+R^2(x-u)/|x-u|^2\bigr)$, preserve
monogenicity [DSS92, II.1.9]
(`CliffordAnalysis.SmoothMonogenicOnNhd.smoothHyperplaneReflection`,
`CliffordAnalysis.SmoothMonogenicOnNhd.smoothSphereReflection`), each the origin case conjugated by an
affine change of variables; and the hyperplane reflection is the limit, as $R\to\infty$, of the
reflections in the spheres of radius $R$ centred at $-Rw$, all through the origin\n(`CliffordAnalysis.tendsto_smoothSphereReflection_atTop`),
pointwise and coordinatewise.

### Outer spherical monogenics and the smooth operator relations

An **outer spherical monogenic of order $k$** [DSS92, II.1.1, Definition (2)] is monogenic on
$\mathbb R^n\setminus\{0\}$ and positively homogeneous of degree $-(k+n-1)$
(`CliffordAnalysis.IsOuterSphericalMonogenic`). The inversion sends inner spherical monogenics of
order $k$ to outer ones (`CliffordAnalysis.isOuterSphericalMonogenic_smoothInversion`), with the
Cauchy kernel the case $k=0$, and for $n\ge1$ it is a real-linear injection of the inner ones into
the subspace of outer ones (`CliffordAnalysis.smoothInversionLinear_injective`) — the forward half
of the isomorphism $M^+(k)\cong M^-(k)$ of [DSS92, II.1.2, Remark (5)].

**The converse holds for $n\ge2$**: every outer spherical monogenic of order $k$ is $I^*$ of an
inner one (`CliffordAnalysis.exists_eq_smoothInversion_of_isOuterSphericalMonogenic`), so

$$
I^*:\ M^+(k)\ \xrightarrow{\ \cong\ }\ M^-(k),\qquad \dim M^-(k)=2^n\binom{n+k-2}{k}
$$

(`CliffordAnalysis.smoothInversionLinearEquiv`, `CliffordAnalysis.finrank_outerSphericalMonogenic`).
The source proves the converse in polar coordinates, through its Theorem 0.2.12, by extending the
inversion of an outer function monogenically across the origin. The route here avoids the sphere.
$g=I^*F$ is monogenic and homogeneous of degree $k$ on $\mathbb R^n\setminus\{0\}$, and such a
function is an inner spherical monogenic there
(`CliffordAnalysis.SmoothMonogenicOnNhd.exists_homogeneousMonogenic_eqOn`): by induction on $k$,
its partial derivatives are polynomials, and Euler's identity $kg=\sum_i x_i\partial_ig$ makes $g$
one. The base case is the only analysis — a harmonic function on $\mathbb R^n\setminus\{0\}$
invariant under dilations is constant for $n\ge2$
(`CliffordAnalysis.exists_const_of_harmonicOnNhd_of_scaleInvariant`), proved by integrating
$\varphi\,u\,\Delta u$ over $\mathbb R^n$ for a radial cut-off $\varphi$ supported in an
annulus: the cross term is the Euler derivative of $u$, which vanishes, and what is left is
$\int\varphi|\nabla u|^2=0$. For $n=1$ the converse is false: the indicator of the positive
half-line is outer of order $0$ and is not an inversion
(`CliffordAnalysis.not_surjective_smoothInversionLinear_one`).

On smooth functions the operator relations of the polynomial layer hold too
(`Smooth/Euler.lean`): $D(xf)+xDf=-2Ef-nf$ and $[E,X]=X$ wherever $f$ is differentiable
(`CliffordAnalysis.smoothDirac_smoothPosition_add`, `CliffordAnalysis.smoothEuler_smoothPosition`),
$[E,D]=-D$ for smooth $f$ (`CliffordAnalysis.smoothEuler_smoothDirac`), and **Euler's identity**
$Ef=\lambda f$ for $f$ positively homogeneous of any real degree $\lambda$ along a ray
(`CliffordAnalysis.smoothEuler_eq_smul_of_homogeneous`). Each has an open-set form, for $f$
smooth only on an open $\Omega$ and homogeneous only within it
(`CliffordAnalysis.CliffordSmoothOn.smoothEuler_smoothDirac_eqOn`,
`CliffordAnalysis.CliffordSmoothOn.smoothEuler_eqOn_smul`), since Euler's identity needs
$f(tx)=t^\lambda f(x)$ only for $t$ near $1$. With $\Gamma=-XD-E$, a function monogenic
and homogeneous of degree $\lambda$ therefore has $\Gamma f=-\lambda f$, and so

$$
\Gamma P=-kP\ \text{ on inner},\qquad \Gamma F=(k+n-1)F\ \text{ on outer spherical monogenics of order }k
$$

(`CliffordAnalysis.smoothAngular_realize_of_mem_homogeneousMonogenic`,
`CliffordAnalysis.smoothAngular_of_isOuterSphericalMonogenic`), off the origin in the outer case;
also $D(xF)=(2k+n-2)F$ for outer $F$. The inner eigenvalue is [DSS92, II.1.12.1, Proposition 3 (i)];
the outer one is not stated in the source and is derived here, without using the converse.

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
│   ├── PositionPowerExtension.lean   CK(x^s P_k) in series form; ⨁_s CK(x^s M_{d−s})
│   ├── Gegenbauer.lean            CK(x^s P_k) through Gegenbauer polynomials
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
│   └── CliffordHermite.lean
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
│   ├── Local.lean
│   ├── RightDirac.lean
│   ├── TwoSided.lean
│   ├── Position.lean
│   ├── CauchyKernel.lean
│   ├── LinearSubstitution.lean
│   ├── Inversion.lean
│   ├── SphereReflection.lean
│   ├── Rodrigues.lean             D(e^{−|x|²/2} f) = e^{−|x|²/2}(D − x) f; Rodrigues' formula
│   ├── Euler.lean                 E, DX + XD = −2E − n, [E,D] = −D, Euler's identity, Γ
│   └── ScaleInvariantHarmonic.lean  scale-invariant harmonic on E ∖ {0} is constant (dim ≥ 2)
└── Spherical/
    ├── Restriction.lean
    ├── Harmonics.lean
    ├── HomogeneousMonogenic.lean  homogeneous monogenic of degree k on ℝⁿ ∖ {0} is in M⁺(k)
    └── OuterMonogenic.lean        M⁻(k) = I* M⁺(k) for n ≥ 2; dim M⁻(k)
```

`CliffordAnalysis.lean` imports the public library surface.

## Documentation

**This file is self-contained, and it has to be.** Everything needed to read, build and judge
the library is either in it or in the Lean sources beside it. This archive is the distribution:
there is no companion website, and the source repository is not public.

A `docs/` tree exists alongside the sources and is **deliberately not part of this archive**.
It holds the theorem/reference audit — an entry point and six documents covering eight
numbered parts, reviewing the library statement by statement — together with a conventions note
defending $Q(x)=-\sum_i x_i^2$, a survey of structured monogenic bases, an inventory of
mathlib's distribution theory at the pinned revision, the long-term plan, the paper checklist, and
the release checklist carrying the measured build, axiom and size evidence. None of it is
machine-checked, and it is written so that every claim is either traceable to a Lean
declaration that builds or explicitly marked as not formalized.

**Because that tree is not distributed, everything a citing reader needs from it is repeated
below.** What follows is not a summary offered for convenience; it is the load-bearing content,
restated so that no claim in this archive depends on a document the reader cannot open.

Three things carry over: the audit's coverage, the status of the literature labels, and what
the audit can and cannot certify. The caveats a citation must not omit follow them.

**Every module is covered by an audit part.** The last eleven modules outside the audit — the
nine polarization modules then under `CliffordAnalysis/CK/Polarization/` (a tenth,
`DiracExpansion.lean`, followed), plus `Examples/ScalarFischer.lean` and `CK/ScalarMul.lean`, the last two
predating the audit's baseline rather than postdating it — were audited in part 8 on
2026-09-22. That part's central finding was that **five of its nine modules proved a
combinatorial cancellation never identified with the Dirac image**, making that sub-layer *not*
a second proof of monogenicity. **That gap was closed the same day.**
`CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum_eq_ckFueterPairContextsSum` states the missing
identity and `ckDirac_ckFueterSymmetrizedSum_of_context` derives monogenicity from the
context-swap cancellation alone — independently of
`ckDirac_ckFueterSymmetrizedSum_of_polarization` and of the original
`ckDirac_ckFueterSymmetrizedSum`. The independence is structural: neither module holding those
two proofs is among the new module's imports, so it cannot appeal to them. There are now three
independent routes, and the new module is itself audited (part 8 §12). Note that the bridge lemma
`ckFueterPairContexts_concat_perm` is a permutation of context lists, and an equality of them only
for words of length at most two. Every module carries row-by-row review against the classical
statements; the modules added after release `0.0.1` received rows as they landed, and a
declaration-by-declaration comparison against `0.0.1` found every headline result added since
with a row of its own.

**The literature labels were attributions by convention; they are now pinned.** `[BDS10]`,
`[BCRS89]`, the relevant chapters of `[DSS92]`, the relevant sections of `[BDS82]` and, for
the distribution layer, of `[Sch66]` have been read. The statements each source covers are listed, with theorem, equation and page numbers and the level of every pin,
in the reference key under "Mathematical references". Every other label means "this
is the standard statement, attributed by convention". The Lean definitions and proofs are
independent formalizations.

**What machine-checking does and does not establish.** A green `lake build` proves every
theorem follows from the definitions *in this repository*. It does not prove that a definition
means what its classical name suggests — that gap is the entire subject of the audit, and it is
not something Lean can close. Two consequences are recorded here because the audit that found
them is not in this archive:

- **`CKPolynomial n` takes values in $\mathrm{Cl}_{0,n}$**, so "CK-monogenic" is *not*
  monogenicity for the $\mathbb R^{n+1}$ Dirac operator without an $e_0$ identification that is
  nowhere formalized.
- **The CK dimension formula is boundary-data dimension transported across CK**, not the
  classical spherical-monogenic formula. The number is right for this library's conventions and
  would be misread under the conventions a reader may silently supply.

The operator algebra $X^2=-|x|^2$, $DX+XD=-2E-n$, $[E,X]=X$, $[E,D]=-D$ is proved alongside
the rest rather than underneath it: its one consumer is the criterion $\Delta(Xf)=X\Delta f+2Df$, as the bullet in the feature list above notes.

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

The repository has completed the polynomial algebraic phase: the explicit `D,X,E,Δ,|x|²` operator algebra (proved alongside the rest, with one consumer — see the bullet above), Fischer decomposition, finite polynomial CK extension and uniqueness, boundary/monogenic equivalences, explicit homogeneous CK/Fueter bases, their dimension formula, the transported CK/Fueter algebra structure on polynomial monogenics, and finite repeated-product construction from degree-one Fueter generators.

It also contains the smooth Euclidean layer: basis-coordinate smoothness, coordinate derivatives, scalar and Clifford polynomial realization, derivative compatibility, Dirac compatibility, and transfer of polynomial monogenicity to smooth monogenicity, together with the analytic bridge — coordinate derivatives as Fréchet derivatives, the smooth identity $D^2=-\Delta$ against mathlib's `InnerProductSpace.laplacian`, and harmonicity of smooth monogenic functions in mathlib's sense.

The current formalized coefficient model is **Clifford-algebra-valued polynomials/functions**; no irreducibility, no representation theory beyond the $\mathrm{Spin}$ action $L(s)$ itself, and no spinor-valued Fischer theorem is claimed.

The polynomial spaces are also available in their classical spherical presentation: restriction to $S^{n-1}$ is injective on each homogeneous piece, so the degree-$d$ spherical monogenics carry the dimension $2^n\binom{n+d-2}{d}$, and the degree-$k$ spherical harmonics carry $\binom{n+k-1}{k}-\binom{n+k-3}{k-2}$. What is absent there is everything analytic about the sphere — surface measure, $L^2(S^{n-1})$, orthogonality, completeness, and any group action on the spherical spaces.

The Fischer decompositions are *orthogonal*: the scalar Fischer inner product and the Clifford-valued Fischer form (built from Clifford conjugation) make the radial-harmonic and position-monogenic gradings orthogonal families, for real and for Clifford-valued polynomials alike. They are orthogonal for a genuine real inner product too: the scalar part of the Clifford form is $[\langle f,f\rangle]_0=\sum_S\langle f_S,f_S\rangle$, positive definite (`CliffordAnalysis/Polynomial/FischerScalarPart.lean`).

The smooth theory has a local form: `CliffordAnalysis/Smooth/Local.lean` carries `CliffordSmoothOn` and `SmoothMonogenicOnNhd`, and proves that a function monogenic on an open $\Omega$ is harmonic there. Natural next analytic steps are therefore monogenic function spaces and their topology, and mean-value/Cauchy-type integral theorems; the nearest of those, the monogenicity of the Cauchy kernel away from the origin, is now proved on this local layer (`Smooth/CauchyKernel.lean`). Integral Clifford analysis remains a longer-term direction and is not part of the present library surface.

Distribution theory is present as a first slice — Clifford-valued distributions on $\mathbb R^n$, the distributional Dirac operator, and its agreement with the smooth one — formalized on top of mathlib's own distribution theory. What is *not* formalized there is stated above and is the larger part: open subsets, locally integrable representatives, the distributional Laplacian, fundamental solutions, and the rest of distribution theory.

## Mathematical references

The formalization follows standard Euclidean Clifford-analysis conventions. Five sources are
cited by label in module docstrings, in the audit and in the paper:

- **[BDS82]** F. Brackx, R. Delanghe, and F. Sommen, *Clifford Analysis*, Pitman Research Notes in Mathematics 76, Pitman, 1982. https://hdl.handle.net/1854/LU-697713
- **[DSS92]** R. Delanghe, F. Sommen, and V. Souček, *Clifford Algebra and Spinor-Valued Functions: A Function Theory for the Dirac Operator*, Mathematics and Its Applications 53, Kluwer Academic, 1992. https://doi.org/10.1007/978-94-011-2922-0
- **[BCRS89]** F. Brackx, D. Constales, A. Ronveaux, and H. Serras, “On the harmonic and monogenic decomposition of polynomials,” *Journal of Symbolic Computation* 8(3), 297–304, 1989. https://doi.org/10.1016/S0747-7171(89)80071-9
- **[BDS10]** F. Brackx, H. De Schepper, and V. Souček, “Fischer decompositions in Euclidean and Hermitean Clifford analysis,” *Archivum Mathematicum* 46(5), 301–321, 2010. https://hdl.handle.net/1854/LU-1099690
- **[Sch66]** L. Schwartz, *Théorie des distributions*, nouvelle édition entièrement corrigée, refondue et augmentée, Publications de l'Institut de Mathématique de l'Université de Strasbourg IX–X, Hermann, Paris, 1966, xii+420 pp. (LCCN 67098885, OCLC 542995.) Read in the 1978 reprint (*nouveau tirage*, ISBN 2-7056-5551-4).

Carmichael's 1984 review of [BDS82] — **[Car84]** R. D. Carmichael, *Bulletin of the American
Mathematical Society (N.S.)* 11(1), 227–240, July 1984,
https://doi.org/10.1090/S0273-0979-1984-15281-9 — was read in full and used to pin the book's
definitions while the book itself was unavailable. The book was obtained later the same day
(2026-09-22) and every pin that went through the review now goes into the book; the review
had reported it accurately, and no pin below rests on it.

The Lean definitions and proofs are independent formalizations rather than transcriptions.
Each source has been read where the library's statements live, and what each was checked against is
recorded below, so that a reader can tell a verified pin from a conventional attribution.

### What was verified in each source (2026-09-22; [Sch66] 2026-09-23)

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
  Clifford-valued case is the one compared here.
- **[BDS82] — read where this library's statements live.** The book numbers its items
  `section.item` straight through its five chapters (1.1 to 33.x), and a pin below names the
  item and the printed page. Read: §1 *Clifford numbers* (pp. 1–12), §§4–6 on
  `A`-distributions (pp. 25–35), §8 on the operator `D` (pp. 44–50), §11.2 *Inner spherical
  monogenics* (pp. 67–70), 14.11–14.13.2 on the CK product (pp. 112–113), 17.3–17.4 on
  distributional solutions of `D` (pp. 144–145) and
  §19 *The equation `Df = g`* (pp. 160–164). Its setting: the real universal Clifford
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

### Reference key

Each row says where a statement of this library is pinned, and at what level. "Verified"
means the cited page was read and states the row; a row marked "—" is deliberately
unattributed.

| Statement in this library | Pinned to | Level |
|---|---|---|
| Generator relations `eᵢ² = −1`, `eᵢeⱼ + eⱼeᵢ = 0` (`Algebra/Frame.lean`, `Euclidean/Frame.lean`) | [BDS10, §2]; [BCRS89, §2, p. 299] (`eᵢeⱼ + eⱼeᵢ = −2δᵢⱼe₀`); [DSS92, II.0.1.2, p. 134] (orthonormal set of type `(0, m+1)`); [BDS82, 1.10, p. 7] (`e_ie_j + e_je_i = 0`, `e_i² = −1` in `A = C(V_{n,0})`; `(e_i\|e_i) = −1` in 1.2, p. 2) | verified |
| The monomial basis `e_A = e_{i₁}⋯e_{i_r}`, `A = {i₁ < ⋯ < i_r} ⊆ {1..n}`, of `Cl_{0,n}` (`euclideanCliffordMonomial`, `euclideanCliffordBasis_eq_monomial`, audit `R13`) | [BCRS89, §2, pp. 298–299]; [BDS82, 1.3, p. 2] (`{e_A = e_{h₁}⋯e_{h_r} : 1 ≤ h₁ < ⋯ < h_r ≤ n}`, `e_∅ = e₀`) | verified |
| **The multiplication table** `e_A e_B = (−1)^{n(A∩B)} (−1)^{p(A,B)} e_{A △ B}`, `p(A,B) = ∑_{j∈B} #{i ∈ A : i > j}`, and the conjugation `ē_A = (−1)^{n(A)(n(A)+1)/2} e_A` (`euclideanCliffordMonomial_mul`, `euclideanCliffordMonomial_sq_sign`, `cliffordConj_euclideanCliffordMonomial`; formalized 2026-09-22 with exactly this sign) | [BDS82, 1.3, eq. (1.1), p. 2] (`e_A e_B = (−1)^{n((A∩B)∖S)} (−1)^{p(A,B)} e_{A△B}` with `S = {1..s}`, so `S = ∅` in `A = C(V_{n,0})`); conjugation [BDS82, 1.10, p. 7] | verified statement of the target |
| The scalar-part inner product `(a, b)₀ = 2ⁿ [a b̄]₀` and norm `\|a\|₀` on `Cl_{0,n}` (`cliffordScalarCoord_cliffordConj_mul_self`; audit `W14`, resolved 2026-09-22, without the `2ⁿ`) | [BDS82, 1.11, p. 8] (`(λ,μ)₀ = 2ⁿ[λ μ̄]₀ = 2ⁿ ∑_A λ_A μ_A`, `\|λ\|₀ = (λ,λ)₀^{1/2}`); [DSS92, II.1.10, p. 206] (`⟨R¹,R²⟩_k = ∑ α! [ā¹_α a²_α]₀` on polynomials) | verified statement of the target |
| The Dirac operator `∂ = ∑ eₐ ∂ₐ` and left monogenicity `∂f = 0` | [BDS10, §2]; [BCRS89, §2, p. 299] (`f ∈ C¹(Ω)`, `Df = 0`, `Ω` open); [DSS92, II.0.1.2–0.1.3, eqs. (0.8), (0.10) and Remark (3), pp. 135–138]; [BDS82, 8.3, Definition and eq. (8.1), pp. 45–46] for the definitions only (`f ∈ C¹(Ω;A)`, `Df = 0` left, `fD = 0` right), stated there for a different operator, `∑_{i=0}^m eᵢ∂ᵢ` on `R^{m+1}` with `e₀ = 1` | verified |
| `ckDirac = ∂₀ + ∑ᵢ eᵢ∂ᵢ` on `R^{n+1}` with values in `Cl_{0,n}`, the coefficient of `∂₀` being `1` (audit `R9`, `F10`) | [DSS92, II.0.1.2, eq. (0.10), p. 135] (the *Cauchy–Riemann operator* `Dₓ = ∂_{x₀} + ∑ eᵢ∂_{xᵢ}`, with `eᵢ = e₀eᵢ` regarded as generating `R_{0,m}`, Remark (4.1) p. 138 and III.2, p. 310); [BDS82, 8.1 and 8.3, pp. 44–45] (`D = ∑_{i=0}^m e_i ∂_{x_i}` on `Ω ⊂ R^{m+1}`, `m ≤ n`, with `e₀` the identity of `A = C(V_{n,0})`, 1.3) | verified — the sources use exactly this convention; the audit's caveat is that no formal identification with the `Cl_{0,n+1}` Dirac operator exists, and [DSS92] keeps the two operators distinct too |
| `D² = −Δ` (stated there as `Δ = −∂²`) | [BDS10, §2]; [BCRS89, §2, p. 299] ("`D` splits the Laplacian `D² = −Δ`"); [DSS92, II.0.1.4, p. 139] (`∂ₓ² = −Δₓ`, `DₓD̄ₓ = Δₓ`) | verified |
| `X² = −\|x\|²` (stated there as `−(z − z†)² = ‖X‖²` with `X = z − z†`) | [BDS10, §2] | verified |
| Harmonic Fischer decomposition `P_k = ⨁_p r^{2p} H_{k−2p}`, unique | [BDS10, eqs. (1), (4)]; [BCRS89, §1, eq. (1) and p. 297: `P_k = H_k ⊕ \|x\|² P_{k−2}`, orthogonal for the Fischer inner product] | verified |
| The scalar Fischer inner product `⟨f,g⟩_k = ∑_{\|α\|=k} α! f_α g_α` and `⟨f,g⟩_k = f(∂)g` (`fischerInner`, `coeff_zero_fischerOperator`) | [BCRS89, §1, p. 297] | verified — attributed there to Stein–Weiss (1971), not to [BDS82] |
| `⟨\|x\|² f, g⟩_k = ⟨f, Δg⟩_{k−2}` and `H_k ⊥ \|x\|² P_{k−2}` | [BCRS89, §1, p. 297] | verified |
| The radial Laplacian identity `Δ(r^{2l} h_{k−2l}) = 2l(2k − 2l + n − 2) r^{2l−2} h_{k−2l}`, `h` harmonic, and the harmonic projector as iterated Laplacians (`polynomialLaplacian_radiusPower_succ_of_homogeneous`, `homogeneousHarmonicProjection`) | [BCRS89, §1, p. 298] | verified — same constant as `polynomialLaplacian_radiusPower_succ_of_homogeneous` after `k = d + 2l`, whose first term vanishes for `h` harmonic |
| The Clifford-valued Fischer form `(f,g)_k = [f̄(∂)g]₀`, with the conjugation `ēᵢ = −eᵢ`, `(ab)‾ = b̄ā`, and its **scalar part** taken (`cliffordFischerBilin`, `cliffordConj`; audit `W14`: the scalar part is what makes the Clifford-valued form a real one) | [BCRS89, §2, p. 299, eq. (∗)] | verified — [BCRS89] takes the scalar part; this library keeps the `Cl_{0,n}`-valued form and takes the scalar part in a separate theorem (`cliffordScalarCoord_cliffordFischerInner_self`) |
| `⟨x f, g⟩_k = −⟨f, D g⟩_{k−1}` (`cliffordFischerInner_polynomialPosition`) | [BCRS89, §2, p. 299] | verified, same sign |
| Monogenic Fischer decomposition: `P_k = M_k ⊕ x P_{k−1}` and the unique `f_k = m_k + x m_{k−1} + ⋯ + x^k m_0` (`homogeneousCliffordFischer_reconstruction_classical`, `_unique`) | [BDS10, eqs. (2), (6)]; [BCRS89, §2, Proposition and eq. (3), p. 299] | verified — spinor-valued in [BDS10], `Cl_{0,n}`-valued in [BCRS89] and here |
| `H_k = M_k ⊕ X M_{k−1}` with the explicit projection `H_k ↦ (1 + X∂/(m+2k−2))H_k` | [BDS10, eqs. (3), (7) and the display after (7)]; [BCRS89, §2, p. 299: `h_j = m_j + x m_{j−1}`] | verified |
| `D(x m) = −(2k + n) m` for `m` monogenic of degree `k` (`polynomialDirac_polynomialPosition_of_homogeneous_monogenic`) | [BCRS89, §2, p. 299: `D(x m_{j−1}) = (2 − n − 2j) m_{j−1}`] | verified, same constant with `k = j − 1` |
| `dim P_k = C(m+k−1, k)`, `dim H_k = dim P_k − dim P_{k−2}`, `dim M_k = dim P_k − dim P_{k−1}` | [BDS10, §7] | verified — the closed forms `finrank_homogeneousMonogenic_closedForm` and `finrank_homogeneousHarmonic_closedForm_of_two_le` are these with the value space `Cl_{0,n}` (dimension `2ⁿ`) in place of the spinor space |
| "Spherical monogenics": `M⁺(k;V)` = homogeneous monogenic polynomials of degree `k` (*inner* spherical monogenics), their restrictions to `S^m` the spherical monogenics (`sphericalMonogenicSubmodule`) | [BDS82, 11.2.1–11.2.2, p. 67] (a left inner spherical monogenic of order `k` is a homogeneous polynomial of degree `k` with `DP_k = 0` on `R^{m+1}`, its restriction to `S^m` a surface inner spherical monogenic; they form the right `A`-module `P^k_{(r)}`); [DSS92, II.1.1, Definitions (1)–(3), p. 157]; [BDS10, §4] | verified — the library's definitions are the books' |
| The CK isomorphism `P(m;k;V) ≅ M⁺(k;V)`, `P ↦ P* = ∑_j (1/j!)(−x₀)^j(ē₀∂)^j P`, inverse the restriction to `x₀ = 0`, and `dim M⁺(k;V) = dim V · K(m;k)`, `K(m;k) = C(m+k−1,k)` (`homogeneousCKExtensionLinearEquiv`, `finrank_homogeneousCKMonogenic_closedForm`; audit `F1`: this counts the CK space, and only reads like the spherical-monogenic count on `ℝⁿ`) | [DSS92, II.1.2, Remarks (3)–(5), pp. 158–159]; [BDS82, 11.2.7 (i), p. 70] (`dim P^k_{(r)} = 2ⁿ M(m,k)`, `M(m,k)` the number of coefficients of a homogeneous polynomial of degree `k` in `m` variables, by the basis 11.2.6) | verified — the dimension is obtained in [DSS92] by exactly the transport `F1` describes, and in [BDS82] by counting the basis |
| `dim H(k;V) = dim V · (K(m;k) + K(m;k−1))` and `H(k;V) = M⁺(k;V) ⊕ M⁻(k−1;V)` with the projection `P_k = (k+m−1−Γ)/(2k+m−1)` | [DSS92, II.1.3, Theorem 1.3.2 (iv) and Corollary 1.3.3, pp. 161–164] | verified — on the sphere, with the outer part `M⁻` in place of `X·M` |
| The CK extension `f* = ∑_k (1/k!)(−x₀)^k(ē₀∂)^k f`, its uniqueness, and for the Cauchy–Riemann operator `f* = ∑_k ((−1)^k/k!) x₀^k ∂^k f` (`ckExtension`, `ckExtension_unique`) | [DSS92, II.0.2.4, Theorem and Remark (1), pp. 151–152] | verified — analytic `f` there, polynomial `f` here, where the series is finite |
| `zₗ = CK(xₗ) = xₗ − x₀ē₀eₗ` and `(⟨x,t⟩ − x₀ē₀t)^k = CK(⟨x,t⟩^k)` (`ckFueterVariable`, `ckDirectionalFueterVariable_pow_eq_ckExtension`) | [BDS82, 11.2.2, p. 68] (`z_l = x_l e₀ − x₀ e_l`, left and right monogenic); [DSS92, II.0.2.4, Examples (1)–(2), pp. 152–153; II.1.5, Remark 1.5.4 (1), p. 174] | verified |
| The Fueter polynomials: `V_α := CK(x^α/α!)`, the symmetrized product `V*_α = (1/k!) ∑_{π∈S_α} z_{π(α)}`, and the claim `V*_α = V_α` for every `α` | [BDS82, 11.2.2–11.2.3, p. 68] (`V_{l₁…l_k} = (1/k!) ∑ z_{l₁}⋯z_{l_k}` over the distinguishable permutations of `(l₁,…,l_k)`, both left and right monogenic; its restriction to `x₀ = 0` is `x^α/α!`, p. 70); [DSS92, II.1.5, Definition 1.5.1, p. 173, and Remark 1.5.4 (2), p. 174] | verified, with two caveats: both books' `V_α` carries `1/α!` (this library's `ckFueterPolynomial` is `CK(x^α)`, i.e. `α!` times the book's, audit `W19`), and the book gives the identification "by straightforward calculations" with no proof, which `ckFueterPolynomial_eq_ckFueterMonomial` supplies (audit `R2`) |
| `{V_α : \|α\| = k}` is a basis of the right module `M⁺(k;C)`; the Fueter expansion `P* = ∑ V_α a_α`, `a_α = ∂^α P`; `∂^β V_α\|_{x=0} = δ_{αβ}` (`homogeneousCKMonogenicRightBasis`, `exists_unique_ckFueter_rightExpansion`) | [BDS82, 11.2.5–11.2.6, pp. 69–70] (`P_k = ∑ V_{l₁…l_k} ∂_{x_{l₁}}⋯∂_{x_{l_k}} P_k(0)` over all `(l₁,…,l_k) ∈ {1..m}^k`; the `V_{l₁…l_k}` are a basis of the right `A`-module `P^k_{(r)}`); [DSS92, II.1.5, Theorem 1.5.3 and Remarks 1.5.4 (3)–(4), pp. 174–175] | verified, up to the `α!` normalization |
| The generating function `(⟨x,t⟩ − x₀ē₀t)^k = k! ∑_{\|α\|=k} V_α t^α` (`ckDirectionalFueterVariable_pow_expansion`) | [DSS92, II.1.5, Remark 1.5.4 (5), p. 175] | verified — with the book's `V_α`, `k!/α!` times this library's, the two statements agree exactly |
| The CK product `F ⋆ G = CK(F\|_{x₀=0} · G\|_{x₀=0})`, its associativity, the unit `1` on CK-monogenics, the real algebra it makes of the CK-monogenics, and `z_{l₁} ⋆ ⋯ ⋆ z_{l_k} = CK(x^α)` (`ckProduct`, `ckProduct_assoc`, `ckProductOne_ckProduct_of_monogenic`, `ckMonogenicAlgebra`, `ckFueterRepeatedProduct_eq_monomial`) | [BDS82, 14.11–14.13.2, pp. 112–113] (14.11: for left entire `f`, `g` the left C-K extension of `f\|_{R^m} · g\|_{R^m}` is the *Cauchy-Kowalewski product* `f ⊙_L g`; 14.12: associative, `1 ⊙_L f = f ⊙_L 1 = f`, a real algebra, and commutative when the restrictions commute; 14.13.2: `z_i ⊙ z_j = ½(z_iz_j + z_jz_i)`, `z_1^{⊙n₁} ⊙ ⋯ ⊙ z_m^{⊙n_m} = n₁!⋯n_m! V_{l₁…l_k}`) | verified — left entire functions there, polynomials here; with the book's `V_α = CK(x^α/α!)` the repeated product is `α! V_α = CK(x^α)`, this library's `ckFueterMonomial 1 α`. The monomial rule `F_{a,α} ⋆ F_{b,β} = F_{ab,α+β}` with Clifford coefficients (`ckProduct_ckFueterMonomial`), the algebra isomorphism with the boundary data (`ckBoundaryAlgEquiv`) and the failure of the ambient product are not in [BDS82] |
| `DX + XD = −2E − n` | [DSS92, II.1.12.1, (1.39)(iv) and the Corollary to Proposition 1, pp. 215–217]: `x∂ₓ = −r∂_r − Γ` and `x∂ₓ − ∂ₓx = (m+1) − 2Γ`, whence `x∂ₓ + ∂ₓx = −2r∂_r − (m+1)` | verified as a two-line consequence; not displayed there in this form |
| `D(xP_k) = −(2k+m+1)P_k` for `P_k ∈ M⁺(k;V)` | [DSS92, II.1.12.1, Corollary 1 (i), p. 219]; [BCRS89, p. 299] | verified — `n = m + 1` |
| `[E, X] = X`, `[E, D] = −D` | — | elementary consequences of homogeneity; [DSS92, p. 220] uses Euler's formula `E(x^s P_k) = (k+s) x^s P_k` but displays no commutator; kept unattributed |
| The constants `D(x^{2j+1}M) = −(2k+n+2j)x^{2j}M`, `D(x^{2j+2}M) = −(2j+2)x^{2j+1}M` for `M` monogenic of degree `k` (`polynomialDirac_polynomialPositionPower_odd_even`) | [DSS92, II.1.12.1, Proposition 3 (ii), pp. 218–219] (`∂ₓ(x^s P_k) = −s x^{s−1}P_k` for `s` even, `−(s+2k+m) x^{s−1}P_k` for `s` odd) | verified — same constants with `n = m + 1` |
| The Fischer form on Clifford-valued polynomials `⟨R¹,R²⟩_k = [R̄¹(∂)R²]₀`, `⟨xR_{k−1}, R_k⟩ = −⟨R_{k−1}, ∂R_k⟩`, `P(k) = M⁺(k) ⊕ xP(k−1)` orthogonal, and `P(k;V) = ⨁_s x^s M⁺(k−s;V)` uniquely (`cliffordFischerInner_polynomialPosition`, `homogeneousCliffordFischer_reconstruction_classical`) | [DSS92, II.1.10, Theorem 1.10.1, Lemma 1.10.2, Corollary 1.10.3, Theorem 1.10.4, Corollary 1.10.5, pp. 204–207] | verified — on `R^{m+1}` with `∂ₓ` there, on `R^n` with `D̲` here; the scalar part `[·]₀` is taken there (`W14`) |
| The Fischer dual `p(∂)` as an operator (`fischerOperator`) | [BCRS89, §1, p. 297: "`f(∂_x)` is the differential operator obtained by substituting `∂_{x_i}` for `x_i` in `f`"] | verified |
| Right monogenicity `fD = 0` and the left/right duality | [DSS92, II.0.1.3, Remark (3), p. 138]; [BDS82, 8.3, Definition, p. 46] (`fD = 0`, the right action of `D` spelled out on p. 46) | verified |
| Clifford-valued distributions and `Df = g` for distributions | [BDS82, 4.3–4.4, p. 26; 5.5, p. 33; 6.2, p. 34] (the left `A`-distributions `V*_{(l)}(Ω;A)`, `S*_{(l)}`, `E*_{(l)}` as duals of the left `A`-modules of test functions, with `⟨∂^α T, φ⟩ = (−1)^{\|α\|}⟨T, ∂^α φ⟩`); [BDS82, 17.3 (ii) and 17.4.1–17.4.2, pp. 144–145] (`T ∈ V*_{(l)}(Ω;A)` is a solution of `D` iff `DT = 0`; for smooth `f`, `⟨Df, φ⟩ = −⟨f, φD⟩`, so the distributional and the classical `D` agree; distributional solutions are smooth); [BDS82, 19.2–19.4, pp. 161–162] (`Df = g` solvable in each of the three spaces) | verified — on `Ω ⊂ R^{m+1}` there, on `R^n` here; the distributional Dirac operator of this library is now pinned at the definition level (17.3 (ii) with 4.4) and its agreement with the smooth operator to 17.4.1 |
| Clifford-valued distributions: the test functions `D(Ω;A) = ∏_A D(Ω;ℝ)` with the classical inductive-limit topology, and their dual `D*_{(l)}(Ω;A)`, the *left `A`-distributions* (`CliffordDistribution n`, on `Ω = ℝⁿ`) | [BDS82, 4.1–4.3, pp. 25–26] | verified — the book's test functions are `A`-valued and its distributions left `A`-linear functionals on them; this library's are real-linear maps on real-valued test functions with values in the coordinate space `Finset (Fin n) → ℝ`, which is the restriction of the former to real test functions, and the two multiplications agree on it |
| The derivative by duality `⟨∂^α T, φ⟩ = (−1)^{\|α\|}⟨T, ∂^α φ⟩`, and for a *hypercomplex differential operator with constant coefficients* `P(D) = ∑ λ_α ∂^α`, `λ_α ∈ A`, the action `P(D)T = ∑ ∂^α(λ_α T)` on left `A`-distributions (`Distribution.lineDerivCLM`; `distributionalDirac n = ∑ᵢ mapCLM(eᵢ·) ∘ lineDerivCLM(εᵢ)`) | [BDS82, 4.4, pp. 26–27] | verified — the distributional Dirac operator is that definition for `P(D) = D = ∑ eᵢ∂ᵢ`, with `λ_α T` realized by `mapCLM`; the book displays the general `P(D)` and does not name `D` on distributions there |
| The embedding `⟨f, φ⟩ = ∫_Ω φ(x) f(x) dx` of `L¹_loc(Ω;A)` into the left `A`-distributions (`cliffordOfFun`, `cliffordOfFun_apply`) | [BDS82, 4.5, p. 28] | verified — for locally integrable `f` there, for smooth `f` here |
| The embedding is injective on smooth functions (`cliffordOfFun_injective`) | [Sch66, I §1, p. 18] (a function summable on every compact set and its measure `μ(φ) = ∫ f φ dx`, (I, 1; 8), correspond one-to-one, up to null sets) and [Sch66, I §2, Théorème III, p. 25] (a distribution defined by a measure determines the measure; with (I, 2; 12), p. 26, a locally summable function is a distribution) — the reference [BDS82, 4.7, p. 31] gives for the classical theory | verified — complex-valued there, `Finset (Fin n) → ℝ`-valued here, which is componentwise; the book identifies almost-everywhere equal functions and calls a class continuous if it has a continuous member (p. 19), and the upgrade to pointwise equality of continuous functions (`Continuous.ae_eq_iff_eq`) is this library's |
| The dual derivative extends the classical one (`lineDerivCLM_cliffordOfFun`) | [Sch66, II §1, eqs. (II, 1; 1)–(II, 1; 6), pp. 34–35] (for `f` continuous with continuous partial derivatives, integration by parts against a compactly supported `φ` gives `∂f/∂x_k (φ) = −f(∂φ/∂x_k)`, (II, 1; 4); the derivative of a distribution is defined by that formula, (II, 1; 6)) | verified — `C¹` there, smooth here, and in a coordinate direction; the sign is the book's |
| Monogenic ⇒ harmonic (`Monogenic.harmonic`, `homogeneousMonogenic_harmonic`, `SmoothMonogenic.harmonicAt`) | [BDS82, 8.4, p. 47] (`DD̄ = D̄D = Δ_{m+1}e₀`, hence harmonic, `C^∞` and real-analytic); [DSS92, II.0.2.2, p. 148]; [BCRS89, §2, p. 299] (components harmonic since `D² = −Δ`) | verified — the books argue through `D̄` on `R^{m+1}`, [BCRS89] through `D² = −Δ` on `Rⁿ`, which is this library's route; the books' `DD̄ = D̄D` is proved too, for the CK operator (`ckDirac_ckConjugateDirac`); analyticity is not formalized |
| Monogenicity of a `C¹` function, and its smoothness (`SmoothMonogenic` requires smoothness) | [BDS82, 8.3, Definition, p. 46] (`f ∈ C¹(Ω;A)` with `Df = 0`) and 8.4, p. 47 (such `f` is `C^∞`) | verified — the library's smooth definition agrees with the book's `C¹` one because of 8.4 |
| `x² = −\|x\|²` for a vector `x` (`polynomialPosition_sq_eq_neg_radiusSquared`) | [DSS92, I.1.10.3, p. 73] (`x² = B(x,x) = −∑ xⱼ²` in `R_{0,n}`); [BCRS89, §2, p. 299] (`x² = −r²`) | verified — the operator form, multiplication by the scalar `−\|x\|²`, is this library's |
| The homogeneous spaces `P_k`, `M_k`, `H_k` (`homogeneousCliffordSubmodule`, `homogeneousMonogenicSubmodule`, `homogeneousHarmonicSubmodule`) | [BCRS89, §1, p. 297] (real `𝒫_k`, `ℋ_k`) and §2, p. 299 (`R_n`-valued `𝒫_k`, `𝓜_k`); [DSS92, II.1.2, Remark (4.2), p. 158] (`H(k;V) = H(m+1;k) ⊗ V`) | verified — [BCRS89]'s `ℋ_k` is scalar-valued; the Clifford-valued harmonic space is [DSS92]'s |
| `M_k ⊆ H_k` (`homogeneousMonogenic_harmonic`) | [BDS82, 11.2.1, p. 67] (an inner spherical monogenic is an `A`-valued spherical harmonic of the same order) | verified — on `R^{m+1}` |
| `X M_k ⊆ H_{k+1}` (`polynomialPosition_of_homogeneous_monogenic_harmonic`) | [BCRS89, §2, pp. 299–300] (`h_j = m_j + x m_{j−1}` harmonic, from `D(x m_{j−1}) = (2 − n − 2j) m_{j−1}`) | verified — same setting |
| The CK extension from [BDS82]'s side: existence, uniqueness, the explicit series and right linearity (`ckExtension`, `ckExtension_unique`, `ckDirac_ckExtension`; audit part 1 §7) | [BDS82, 14.2, pp. 108–110] (existence), 14.4, p. 110 (uniqueness), 14.5, p. 111 (definition), 14.7, p. 111 (`(f + gλ)* = f* + g*λ`), 14.8, p. 111, proof p. 112 (`f* = ∑_k (−1)^k D̄[x₀^{2k+1}/(2k+1)! Δ^k f]`, `Df* = 0` by telescoping) | verified — analytic `f` there, polynomial here; expanding 14.8 gives `∑_j (−x₀)^j/j! D̲^j f` by `D̲² = −Δ`, this library's series; the coefficient recurrence is not displayed there |
| Left monogenics form a right module, and CK is right Clifford-linear (`polynomialRightMul_polynomialDirac`, `ckExtension_ckRightMul`; audit part 6 §A 2.4) | [BDS82, 8.4, p. 47] and 11.2.2, pp. 67–68 (`P^k_{(r)}` a right `A`-module); 14.7, p. 111; [DSS92, II.1.2, Remarks (2)–(3), p. 158] | verified — `D(fa) = (Df)a` is used there, not displayed |
| `zᵢ = CK(xᵢ) = xᵢ − x₀eᵢ`, `CK(xᵢxⱼ) = ½(zᵢzⱼ + zⱼzᵢ)`, `CK(xᵢ²) = zᵢ²` (`ckFueterVariable_eq_ckExtension_coordinate`, `ckExtension_coordinate_eq_spatial_sub_time_generator`, `ckFueterPolynomial_pair_eq_ckFueterMonomial`) | [BDS82, 14.13.2, p. 113] (`zᵢ = xᵢe₀ − x₀eᵢ`, and the two products); [DSS92, II.0.2.4, Example (2), p. 153] (`CK(xᵢ^k) = zᵢ^k`) | verified — with `e₀` the identity |
| Two-sided monogenicity of `zᵢ` and of the symmetrized `V` (`Polynomial/TwoSided.lean`, `Examples/TwoSided.lean`) | [BDS82, 11.2.2–11.2.3, p. 68]; [DSS92, II.1.5, Remark 1.5.2 (2), pp. 173–174] | verified for the examples — neither book names a two-sided space |
| The angular operator `Γ = −XD − E`, `2Γ = n − (XD − DX)`, its eigenvalues `−k` and `k + n − 1` on `X^{2j}M_k` and `X^{2j+1}M_k`, and the converse: a joint eigenvector of `E` and `Γ` is a single piece `X^s M` (`polynomialAngular`, `polynomialAngular_two_smul`, `polynomialAngular_polynomialPositionPower`, `exists_eq_polynomialPositionPower_of_eigen`) | [DSS92, II.1.12.1, eq. (1.39)(iv), p. 215; Corollary, p. 217; Proposition 3 (i), p. 218; Proposition 4, p. 220] | verified — on `R^n` with `D̲` here, `R^{m+1}` with `∂ₓ` there |
| `D D̄ = D̄ D = Δ_{n+1}` for the CK operator, so CK-monogenic polynomials are harmonic in `n + 1` variables (`ckDirac_ckConjugateDirac`, `ckConjugateDirac_ckDirac`) | [BDS82, 8.4, p. 47]; [DSS92, II.0.1.4, p. 139] | verified |
| Every harmonic polynomial on `R^{n+1}`, `n ≥ 1`, is the scalar part of a CK-monogenic polynomial, by the source's radial-integral formula (`exists_ckDirac_eq_zero_ckScalarPart_eq`, `ckHarmonicLift`) | [BDS82, 8.6, Proposition, p. 48] | verified — on polynomials, where the integral is `1/(k + m − 1)` on degree `k`; the source's star-shaped domains are not formalized, and its `m ≥ 1` is shown necessary; the analogue for `D = ∑ eᵢ∂ᵢ` on `R^n`, `n ≠ 1` (`exists_polynomialDirac_eq_zero_polynomialScalarPart_eq`), is not in the source |
| The CK extension of `x^s P_k`, and the homogeneous CK-monogenics as `⨁_s CK(x^s M_{d−s})` (`ckExtension_polynomialPositionPower`, `iSup_ckPositionMonogenicPiece`, `ckPositionMonogenicPiece_iSupIndep`) | [DSS92, III.2.2, Theorem 2.2.1, p. 312; Theorem 2.2.3 (i), p. 315] | verified — 2.2.1 in series form and, for `n + 2k ≥ 2`, in the source's Gegenbauer form (`ckExtension_polynomialPositionPower_eq_ckGegenbauerExtension`, with the constants `A_k^s` of Remark 2.2.2 (1), p. 314); 2.2.3 (ii), `L²(S^m)`-orthogonality, is not formalized |
| Clifford–Hermite polynomials `H_s(P_k) = (x − D)^s P_k`: closed form, leading coefficient `1`, `D H_{s+1} = −C(s+1) H_s`, the differential equation, `H_{2p+1,k} = x H_{2p,k+1}`, the dimension shift `H_{s,n,k} = H_{s,n+2k,0}` (`cliffordHermite_eq_hermiteSum`, `polynomialDirac_cliffordHermite_succ`, `polynomialDirac_sub_polynomialPosition_cliffordHermite`, `hermiteOddSum_eq_polynomialPosition`, `hermiteCoeff_eq_ascPochhammer`, `cliffordHermite_eq_aeval_hermiteRadial`) | [DSS92, III.1.2.3, (1.28), Theorems 2 (ii) and 4, the Corollary to Theorem 1, Remarks (2)–(3), pp. 304–306; III.1.2.4, Theorem 2 and Corollary (i), p. 309] | verified, read on the scan — except III.1.2.4, Theorem 2, whose `(−2)^p` contradicts the book's own definition and `b(n, m, k) = 1` (p. 305); the library proves the `2^p` form and a witness (`Examples.cliffordHermite_two_polynomialOne`) pins the sign |
| `D₊ = e^{−x²/2} ∂ e^{x²/2} = ∂ − x` and Rodrigues' formula `H_s(P) = e^{−x²/2}(−∂)^s(e^{x²/2} P)`, with `x² = −\|x\|²` (`smoothDirac_gaussian_smul`, `cliffordPolynomialRealize_cliffordHermite_eq_rodrigues`) | [DSS92, III.1.2.2, p. 304; III.1.2.3, Theorem 1, p. 305] | verified, read on the scan — stated there for inner spherical monogenics, proved here for every Clifford polynomial |
| `Γ` on inner and outer spherical monogenics: eigenvalues `−k` and `k + n − 1` (`smoothAngular_realize_of_mem_homogeneousMonogenic`, `smoothAngular_of_isOuterSphericalMonogenic`), via `DX + XD = −2E − n` and Euler's identity on smooth functions | [DSS92, II.1.12.1, (1.39)(iv), Propositions 1 and 3, pp. 215–219] | verified for the inner case (Proposition 3 (i), `s = 0`); the outer case is not stated in the source and is derived here, with `k + m` of Proposition 3 (i) for odd `s` as the analogous value |
| The Cauchy kernel `x/\|x\|ⁿ` is left and right monogenic, hence harmonic, off the origin, and for `n ≥ 2` vanishes at infinity (`smoothTwoSidedMonogenicOnNhd_cauchyKernel`, `tendsto_cauchyKernel_cocompact`) | [DSS92, II.0.2.2, (1), p. 146]; [BDS82, 8.8 (i), pp. 50–51] (its `D` on `R^{m+1}`, with `x̄`) | verified — the source's kernel is `x̄/(A_n\|x\|ⁿ)`, so this one is `−A_n` times it; `DE = δ`, property (4), is not formalized |
| `Δ(xf) = 2Df + xΔf`, hence `Df = 0 ⟺ Δf = 0 ∧ Δ(xf) = 0`, on polynomials and on smooth functions, globally and on an open set (`polynomialMonogenic_iff_harmonic_and_position`, `smoothMonogenicOnNhd_iff_harmonic_and_position`) | [DSS92, II.0.2.5, eq. (0.24), p. 155] | verified — stated there for `C²(Ω;V)`, here for `C^∞` |
| Reflections `R_w f(x) = w f(w x w)` in a hyperplane through the origin or through any point, and the `Spin` action `L(s) f(x) = s f(s̄ x s)` for every `s` in mathlib's `spinGroup`, preserve monogenicity (`polynomialMonogenic_spinActionLinear`, `SmoothMonogenic.smoothSpinAction`, `SmoothMonogenicOnNhd.smoothHyperplaneReflection`) | [DSS92, II.1.9.1, p. 201] | verified — the sign of `w x w` is this library's, derived from the polar form (`cliffordSandwich_standardBasisVector`) |
| `[D, L(s)] = [X, L(s)] = 0` for every `s ∈ spinGroup` (`polynomialDirac_spinSubst`, `polynomialPosition_spinActionLinear`, `smoothDirac_smoothSpinAction`, `smoothPosition_smoothSpinAction`) | [DSS92, II.1.12.2, Proposition 1, p. 221] | verified — stated there for `Spin(m + 1)`; the orthogonality of the conjugation matrix it needs is proved here |
| The inversion `I*f(x) = x/\|x\|ⁿ · f(x/\|x\|²)` preserves monogenicity, `I*² = −1`, and for `n ≥ 2` `I*f → 0` at infinity (`SmoothMonogenicOnNhd.smoothInversion`, `smoothInversion_smoothInversion`, `tendsto_smoothInversion_cocompact`) | [DSS92, II.1.9.2, eq. (1.31), pp. 201–202]; [DSS92, II.0.2.5, Theorem, p. 155] (for the conjugated inversion (0.23), to which p. 202 refers) | verified — proved directly, not through the source's Kelvin-transform argument |
| Outer spherical monogenics — monogenic off the origin, homogeneous of degree `−(k + n − 1)` — and `I*` as a linear isomorphism `M⁺(k) ≃ M⁻(k)` with `dim M⁻(k) = dim M⁺(k)` (`IsOuterSphericalMonogenic`, `smoothInversionLinear_injective`, `smoothInversionLinearEquiv`, `finrank_outerSphericalMonogenic`) | [DSS92, II.1.1, Definition (2), p. 157]; [DSS92, II.1.2, Remark (5), p. 159] | verified — both halves of Remark (5), the converse for `n ≥ 2` only, by a different route (no polar coordinates, no Theorem 0.2.12); for `n = 1` it is false (`not_surjective_smoothInversionLinear_one`) |
| Reflection in the sphere of centre `u` and radius `R`, and the hyperplane reflection as its limit `R → ∞` (`SmoothMonogenicOnNhd.smoothSphereReflection`, `tendsto_smoothSphereReflection_atTop`) | [DSS92, II.1.9.2, pp. 201–202] | verified |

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

AI tools were used extensively during implementation and proof engineering, including code generation, proof search, refactoring, and documentation assistance. Responsibility for the mathematical content remains with the author: theorem statements, conventions, assumptions, coefficient models and publication-level claims are the author's, and Lean provides machine-checked verification of the formal proofs. What that verification does **not** cover is whether a formal definition means what its classical name suggests, which is the subject of the theorem/reference audit. The five references above have been read, and the statements each covers are pinned in the reference key; for [Sch66], the reference [BDS82] gives for the classical theory of distributions, these are the two classical facts the distribution layer proves.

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