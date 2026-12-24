# Smooth functions and the local theory

<details>
<summary>Modules</summary>

- `CliffordAnalysis/Smooth/Basic.lean` — coordinate-wise smoothness, `CliffordSmooth`, `CliffordContDiff`
- `ClassicalAnalysis/Sphere/EuclideanPoint.lean` — the coordinate model `EuclideanPoint n = Fin n → ℝ`: `|x|²`, `|x|`, the Gaussian `e^{−|x|²/2}`, the identification with `EuclideanSpace ℝ (Fin n)`
- `CliffordAnalysis/Smooth/BasisIndependence.lean` — `CliffordSmooth` does not depend on the chosen basis or norm
- `CliffordAnalysis/Smooth/CauchyKernel.lean` — Cauchy kernel monogenic and harmonic
- `ClassicalAnalysis/PotentialTheory/CauchyKernelCoefficient.lean` — the coefficients `xⱼ|x|⁻ⁿ` of the Cauchy kernel and their derivatives along the coordinate lines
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
- `CliffordAnalysis/Smooth/ParametricIntegral.lean` — Clifford-valued parametric integrals over a compact parameter space (`cliffordParamIntegral`) of kernels smooth on an open set (`IsSmoothKernelOn`): smooth, with the coordinate derivatives, the iterated Laplacian and the Dirac operator passing under the integral; if every `Δᵏ F a` is monogenic, so is `Δᵏ` of the integral
- `ClassicalAnalysis/Calculus/PolynomialRealization.lean` — the coordinate derivative `smoothScalarPartial` of a real function on ℝⁿ, multi-index words, and real polynomials as smooth functions, `∂ᵢ(p♯) = (∂p/∂xᵢ)♯`
- `CliffordAnalysis/Smooth/CliffordGegenbauerHermiteLimit.lean` — Theorem 1 of III.1.2.4 as stated: (−1/√(2α))^s C^α_{s,n,k}(x/√(2α)) M(x) → H_s(M) locally uniformly on ℝⁿ as α → ∞, for M homogeneous monogenic [DSS92, III.1.2.4, Theorem 1]
- `CliffordAnalysis/Smooth/RightDirac.lean` — smooth right Dirac operator
- `CliffordAnalysis/Smooth/ScalarHarmonic.lean` — scalar harmonic polynomials realize harmonic
- `ClassicalAnalysis/PotentialTheory/ScaleInvariantHarmonic.lean` — dilation-invariant harmonic functions are constant
- `ClassicalAnalysis/PotentialTheory/FischerConstantCoeff.lean` — [BDeSS09b, §2.2]: the Fischer inner product as the constant term `⟨p, q⟩ = (p(∂)q)(0)`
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

## Smooth Euclidean realization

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

## Smooth Dirac square and mathlib's Laplacian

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

## Local theory on an open set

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
and `Df = 0` there, then `f` is harmonic on `Ω`. The monogenicity predicates use `C^∞`
regularity, which follows for any `C¹` function with `Df = 0`
(`CliffordAnalysis.smoothMonogenicOnNhd_of_cliffordContDiffOn_one`). See
[Morera's theorem](potential-theory.md#cauchys-theorem-on-boxes-and-moreras-theorem).

## The Cauchy kernel, the inversion and reflections in spheres

The Cauchy kernel `E(x) = x/|x|ⁿ` (`CliffordAnalysis.cauchyKernel`) — the source's `x̄/(Aₙ|x|ⁿ)` times `−Aₙ`, since `x̄ = −x` —
is left and right monogenic, hence harmonic, on `ℝⁿ∖{0}` [DSS92, II.0.2.2]
(`Smooth/CauchyKernel.lean`: `CliffordAnalysis.smoothMonogenicOnNhd_cauchyKernel`,
`CliffordAnalysis.smoothTwoSidedMonogenicOnNhd_cauchyKernel`, `CliffordAnalysis.harmonicOnNhd_cauchyKernel`),
and for `n ≥ 2` it vanishes at infinity (`CliffordAnalysis.tendsto_cauchyKernel_cocompact`). For
`n ≥ 1`, the normalized kernel `E_norm = −σ(S^{n−1})⁻¹ E` satisfies `D E_norm = E_norm D = δ`
in the sense of [Clifford-valued distributions](axial-and-distributions.md#clifford-valued-distributions).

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
[Errors found in the sources](../errata.md#errors-found-in-the-sources)).

## Outer spherical monogenics and the smooth operator relations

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
In ambient dimension `m + 1`, with `m ≥ 1`, right monogenicity gives `∂₀F = ∑ⱼ∂ⱼF eⱼe₀`.
Thus the derivatives `∂_{i₁}⋯∂_{iₖ}E e_S` with `1 ≤ i₁ ≤ … ≤ iₖ ≤ m` and
`S ⊆ {0, …, m}` already span. There are `2^{m+1}C(m+k−1,k) = dim M⁻(k)` of them,
so they form a real basis [BDS82, 12.1.6, p. 87]
(`CliffordAnalysis.outerCauchyKernelBasis`, `CliffordAnalysis.linearIndependent_outerCauchyKernelFamily`).
The flux `∫_{|y|=R}∂_{I}E dσ ∂_{J}E` vanishes for any pair of derivatives, including equal
ones. The flux is independent of `R` and homogeneous in it [BDS82, 11.4.5, p. 81]
(`CliffordAnalysis.ballFluxMul_cauchyKernelPartial_eq_zero`), as are two-sided entire monogenics [BDS82, 11.2.4, p. 69]
(`CliffordAnalysis.ballFluxMul_eq_zero_of_entire`).
Against the inner ones the derivatives of `E` read off Taylor coefficients: for `V` entire monogenic and homogeneous
of degree `k`, `V(x) = ∑_{I}(∏ⱼ(−x_{iⱼ}))/k! (−σ⁻¹)∫_{|y|=R}∂_{I}E dσ V` on every
sphere, and the flux of `∂_{I}E` against `V` vanishes for `|I| ≠ k` [DSS92, II.1.5.7 (i), p. 176]
(`CliffordAnalysis.cliffordCoordinates_eq_sum_ballFluxMul_cauchyKernelPartial_of_pos`,
`CliffordAnalysis.ballFluxMul_cauchyKernelPartial_eq_zero_of_ne`, `CliffordAnalysis/FunctionTheory/InnerFlux.lean`).
For `n ≥ 2`, a function monogenic and positively homogeneous of natural degree `k` on
`ℝⁿ∖{0}` agrees there with an inner spherical monogenic
(`CliffordAnalysis.SmoothMonogenicOnNhd.exists_homogeneousMonogenic_eqOn`, `Spherical/HomogeneousMonogenic.lean`),
and a harmonic function on `ℝⁿ∖{0}` invariant under dilations is constant
(`ClassicalAnalysis.exists_const_of_harmonicOnNhd_of_scaleInvariant`, `ClassicalAnalysis/PotentialTheory/ScaleInvariantHarmonic.lean`).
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
(`CliffordAnalysis.exists_generalizedPowerExpansion_of_homogeneous`, `CliffordAnalysis/GeneralizedPower/GeneralizedPowerExpansion.lean`);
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
