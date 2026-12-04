# Spherical harmonic and monogenic analysis

## The Kelvin transform and outer spherical harmonics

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
`M⁻(k) = I*M⁺(k)`. In the same dimensions, a function smooth and harmonic on `ℝⁿ∖{0}` and
positively homogeneous of natural degree `k` agrees there with a homogeneous harmonic polynomial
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
`ClassicalAnalysis/PotentialTheory/NewtonianPotential.lean`). A bounded singularity is removable in every
dimension `n ≥ 2` and at any point (`CliffordAnalysis.exists_harmonicOnNhd_update_of_bounded`,
`CliffordAnalysis.exists_harmonicOnNhd_update_of_bounded_at`), and so for monogenic
functions: a `C²` function with `Df = 0` on `Ω∖{0}`, bounded near `0`, becomes
monogenic on `Ω` once its value at `0` is corrected [BDS82, 12.3.9, p. 98]
(`CliffordAnalysis.exists_update_smoothDirac_eqOn_zero_of_bounded`,
`CliffordAnalysis/Harmonic/MonogenicSingularity.lean`; at any point,
`CliffordAnalysis.exists_update_smoothDirac_eqOn_zero_of_bounded_at`). For `n ≥ 2`, a bounded
harmonic or monogenic function on `ℝⁿ∖{0}` is constant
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

## Polar integration and the surface measure

`ClassicalAnalysis/Sphere/Polar.lean` is the integration that the analysis on the sphere needs,
and nothing more. The coordinate model `EuclideanPoint n` carries the sup norm, so mathlib's polar
decomposition is applied in `EuclideanSpace ℝ (Fin n)` and transported by `euclideanSpaceEquiv`,
which is measure preserving (`ClassicalAnalysis.measurePreserving_euclideanSpaceEquiv`) and carries
mathlib's norm to `|x| = √(∑ᵢxᵢ²)` (`ClassicalAnalysis.norm_euclideanSpaceEquiv_symm`).
The surface measure `ClassicalAnalysis.sphereMeasure` on the round sphere of `Spherical/Restriction.lean`
is mathlib's `Measure.toSphere`. In positive dimension it is the cone measure
`σ(A) = n·vol {rω:0 < r < 1, ω ∈ A}`, with total mass

```math
\sigma(S^{n-1})=\frac{n\,\pi^{n/2}}{\Gamma(n/2+1)}=\frac{2\pi^{n/2}}{\Gamma(n/2)}
```

(`ClassicalAnalysis.sphereMeasure_real_univ_eq_two_mul`). In dimension zero the sphere is empty.
For `n ≥ 1` and integrable `f`,

```math
\int_{\mathbb R^n}f(x)\,dx=\int_0^\infty r^{n-1}\int_{S^{n-1}}f(r\omega)\,d\sigma(\omega)\,dr
```

(`ClassicalAnalysis.integral_eq_integral_Ioi_integral_unitSphere`, and the other order), with the
radial case `∫g(|x|) dx = σ(S^{n−1})∫₀^{∞}r^{n−1}g(r) dr`
(`ClassicalAnalysis.integral_radial`). For `n ≥ 1`, `f` homogeneous of degree `k` along rays, and
a real weight `g`,

```math
\int_{\mathbb R^n}g(|x|)\,f(x)\,dx=\Bigl(\int_0^\infty r^{n-1+k}g(r)\,dr\Bigr)\int_{S^{n-1}}f\,d\sigma
```

(`ClassicalAnalysis.integral_radial_smul_homogeneous`). The Lean statement uses total Bochner
integrals, which give zero for nonintegrable integrands. For the Gaussian the radial factor is
`2^{(n+k)/2−1}Γ((n+k)/2)` (`ClassicalAnalysis.integral_gaussian_smul_homogeneous`).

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

`ClassicalAnalysis/Sphere/RadialIntegrability.lean`, on `ClassicalAnalysis/Sphere/Polar.lean`: `g(|x|)` is integrable on `{|x| < R}`
exactly when `r^{n−1}g(r)` is integrable on `(0,R)` (`ClassicalAnalysis.integrableOn_radial_ball_iff`,
mathlib's `integrableOn_fun_norm_addHaar`), hence `|x|ˢ` is locally integrable on `ℝⁿ`
for `s > −n`, `n ≥ 1` (`ClassicalAnalysis.locallyIntegrable_euclideanNorm_rpow`); its consumer is
the fundamental solution (`Distribution/FundamentalSolution.lean`).

## Completeness on the sphere

The span of the scalar spherical harmonics over all degrees is dense. For Clifford-valued
functions, the dense span uses both the spherical monogenics `Mₖ(ω)` and their position images
`ωMₖ(ω)`. The results are in [Completeness.lean](../../CliffordAnalysis/Spherical/Completeness.lean).

Restricted real polynomials are dense in `C(S^{n−1},ℝ)`, by mathlib's Stone–Weierstrass
theorem (`ClassicalAnalysis.sphereRestrictAlgHom_range_topologicalClosure`). Every polynomial of
degree `≤ d` agrees on `S^{n−1}` with a finite sum of spherical harmonics of degrees `≤ d`
(`ClassicalAnalysis.exists_harmonic_scalarSphereRestrict_eq`,
`ClassicalAnalysis.scalarSphereRestrict_mem_iSup_sphericalHarmonicSubmodule`). Hence the span of the
spherical harmonics is dense in `C(S^{n−1},ℝ)`
(`ClassicalAnalysis.iSup_sphericalHarmonicContinuous_topologicalClosure`) and in `L²(σ)`
(`ClassicalAnalysis.iSup_sphericalHarmonicLp_topologicalClosure`).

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
outer spherical monogenics. The [monogenic Hilbert sum](#parseval-and-the-monogenic-hilbert-sum)
identifies their restrictions with the position images `xM_{k−1}` for `n ≥ 2`.

## Orthogonality on the sphere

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

## Parseval and the monogenic Hilbert sum

`CliffordAnalysis/Spherical/HilbertSum.lean` draws the consequences of the Hilbert sum above and
of [DSS92, II.1.3, pp. 161–166]. With `S(k)` the orthogonal projection of `L²(σ)` onto the
spherical harmonics of degree `k` (`ClassicalAnalysis.sphericalHarmonicProjection`),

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
([Errors found in the sources](../errata.md#errors-found-in-the-sources)). Here `Γ` is the operator on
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

## Hardy and Bergman spaces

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

### Bergman spaces on open sets

For `n ≥ 2` and open `Ω ⊆ ℝⁿ`, the Bergman space `ML²(Ω)` is closed in `L²(Ω;Cl_{0,n})`, hence a Hilbert space, and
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

## Rotations and the Spin action on the sphere

`CliffordAnalysis/Spherical/Spin/Rotation.lean` lets the orthogonal group act. An element `A` of
mathlib's `Matrix.orthogonalGroup (Fin n) ℝ` is a linear isometry of `ℝⁿ`
(`ClassicalAnalysis.orthogonalIsometry`), which in the library's coordinates is the substitution
map of `Smooth/LinearSubstitution.lean`, and a homeomorphism `ω ↦ Aω` of
`S^{n−1}` (`ClassicalAnalysis.orthogonalSphereHomeomorph`); the reflection matrices and the
conjugation matrices of `Spin` are orthogonal. The surface measure is **rotation
invariant** (`ClassicalAnalysis.measurePreserving_orthogonalSphereHomeomorph`), so

```math
\int_{S^{n-1}}f(A\omega)\,d\sigma(\omega)=\int_{S^{n-1}}f\,d\sigma
```

for every `f` (`ClassicalAnalysis.integral_comp_orthogonalSphereHomeomorph`), and the pairings
`∫f̄g dσ` and `∫[f̄g]₀ dσ` are invariant under simultaneous rotation
(`CliffordAnalysis.sphereInner_comp_orthogonalSphereHomeomorph`). The Laplacian commutes with
orthogonal changes of variables, `Δ(p∘A) = (Δp)∘A`, for real and,
coefficientwise, Clifford-valued polynomials (`ClassicalAnalysis.scalarLaplacian_scalarLinearSubst`,
`CliffordAnalysis.polynomialLaplacian_cliffordLinearSubst`); so `p ↦ p∘A⁻¹` is an
action of `O(n)` (`ClassicalAnalysis.scalarOrthogonalActionHom`,
`CliffordAnalysis.orthogonalActionHom`) mapping each `𝓗ₖ` onto itself, restriction to
the sphere intertwines it with `F ↦ F∘A⁻¹`, and on `L²(σ)` the action
`f ↦ f∘A⁻¹` is a surjective linear isometry (`ClassicalAnalysis.sphereOrthogonalLp`,
`ClassicalAnalysis.inner_sphereOrthogonalLp`) mapping each `𝓗ₖ` onto itself
(`ClassicalAnalysis.map_sphereOrthogonalLp_sphericalHarmonicLp`).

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

## Zonal harmonics and the addition theorem

`ClassicalAnalysis/SphericalHarmonics/Zonal.lean` builds the reproducing kernel of the spherical harmonics
of degree `k`. Evaluation at `ω` of the continuous representative is a linear functional on
`𝓗ₖ ⊆ L²(σ)` (`ClassicalAnalysis.sphericalHarmonicEval`), represented by the
zonal harmonic `Z_ω ∈ 𝓗ₖ` (`ClassicalAnalysis.zonalHarmonic`), and
`Zₖ(ω,η) = Z_ω(η)` (`ClassicalAnalysis.zonalKernel`). For every orthonormal basis
`(Yⱼ)` of `𝓗ₖ`, as classes or as functions,
`Zₖ(ω,η) = ∑ⱼYⱼ(ω)Yⱼ(η)` (`ClassicalAnalysis.zonalKernel_eq_sum`,
`ClassicalAnalysis.zonalKernel_eq_sum_of_orthonormal`); `∫Zₖ(ω,η)f(η) dσ(η)`
is `S(k)f` at `ω` (`ClassicalAnalysis.integral_zonalKernel_mul`); `Zₖ` is symmetric,
`Zₖ(Aω,Aη) = Zₖ(ω,η)` for `A ∈ O(n)`
(`ClassicalAnalysis.zonalKernel_orthogonalSphereHomeomorph`), and
`Zₖ(ω,ω) = dim 𝓗ₖ/σ(S^{n−1})`
(`ClassicalAnalysis.zonalKernel_self_eq_finrank_div`). `O(n)` is transitive on pairs of points
with the same inner product (`ClassicalAnalysis.exists_orthogonal_apply_eq_apply_eq`), so
`Zₖ(ω,η)` depends only on `⟨ω,η⟩`
(`ClassicalAnalysis.zonalKernel_eq_of_inner_eq`). For `n ≥ 2`, the restriction of
`Zₖ(·,e₀)` to a great circle through `e₀`, averaged over the sign of the second
coordinate, is a polynomial `F(t)` of degree at most `k` with
`(1−t²)F′′−(n−1)tF′+k(k+n−2)F` as its Laplacian along the circle
(`ClassicalAnalysis.exists_zonalProfile`). For `n ≥ 3`, `μ = (n−2)/2`, the **addition theorem**

```math
Z_k(\omega,\eta)=\frac{2k+n-2}{(n-2)\,\sigma(S^{n-1})}\,C_k^{\mu}(\langle\omega,\eta\rangle)
=\frac{\dim\mathcal H_k}{\sigma(S^{n-1})}\,\frac{C_k^{\mu}(\langle\omega,\eta\rangle)}{C_k^{\mu}(1)}
```

holds (`ClassicalAnalysis.zonalKernel_eq_gegenbauerPolynomial`,
`ClassicalAnalysis.zonalKernel_eq_div_gegenbauerPolynomial`), for orthonormal bases of functions
(`ClassicalAnalysis.sum_mul_eq_gegenbauerPolynomial_of_orthonormal`) and as the integral formula
for `S(k)` of [DSS92, II.1.3, p. 164]
(`ClassicalAnalysis.sphericalHarmonicProjection_eval_eq_integral`), with `Cₖ^μ(1) = (2μ)ₖ/k!`
[DLMF, Table 18.6.1]. With it, [BDS82, 11.1.2, p. 66]: `ω ↦ Cₖ^μ(⟨ω,ξ⟩)`
is a spherical harmonic, every spherical harmonic invariant under all orthogonal maps fixing `ξ` is
`Y(ξ) Cₖ^μ(⟨ω,ξ⟩)/Cₖ^μ(1)`, and `|Cₖ^μ(t)| ≤ Cₖ^μ(1)` on
`[−1,1]` (`ClassicalAnalysis.eq_gegenbauerPolynomial_of_invariant`,
`ClassicalAnalysis.abs_gegenbauerPolynomial_le`), so the source's Legendre polynomial
`L_{k,m+1}` is `Cₖ^μ/Cₖ^μ(1)`. For `n = 2` and `k ≥ 1`,
`Zₖ(ω,η) = Tₖ(⟨ω,η⟩)/π = cos(kθ)/π`
(`ClassicalAnalysis.zonalKernel_two_eq_chebyshev`), and `ClassicalAnalysis/SphericalHarmonics/ZonalCircle.lean`
proves [BDS82, 11.1.2] on the circle: for every `k`, `ω ↦ Tₖ(⟨ω,ξ⟩)`
is a spherical harmonic of degree `k` on `S¹`, and every spherical harmonic invariant under
the orthogonal maps fixing `ξ` is `Y(ξ) Tₖ(⟨ω,ξ⟩)`
(`ClassicalAnalysis.chebyshev_T_inner_mem_sphericalHarmonicSubmodule`,
`ClassicalAnalysis.eq_chebyshev_T_of_invariant`), so `L_{k,2} = Tₖ`; for `n = 1`,
`Zₖ(ω,η) = ((dim 𝓗ₖ)/2)⟨ω,η⟩ᵏ`
(`ClassicalAnalysis.zonalKernel_one`).

**Irreducibility.** For `n ≥ 2`, `𝓗ₖ` is an irreducible representation of
`O(n)`: a nonzero subspace invariant under every element of `O(n)` is all of `𝓗ₖ`
(`ClassicalAnalysis.eq_top_of_orthogonal_invariant`, and `ClassicalAnalysis.eq_top_of_orthogonal_invariant_two`
on the circle, `ClassicalAnalysis/SphericalHarmonics/Irreducibility.lean`); for `n ≥ 3` already under `SO(n)`, and a right `Cl_{0,n}`-submodule of `Mₖ`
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

**The reproducing kernel of the spherical monogenics.** For `2k+n−2 ≠ 0`, the projection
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
`CliffordAnalysis.sphericalMonogenicKernel_zero_eq`). For `n ≥ 3`, the diagonal is
`Kₖ(ω,ω) = dim_{ℝ}𝓜ₖ/(2ⁿσ(S^{n−1}))`
(`CliffordAnalysis.sphericalMonogenicKernel_self`). The degree-zero projection on the circle
uses the constant kernel `1/σ(S¹)`. See [Spherical projection and Cauchy kernels](sphere-integrals-and-operators.md#spherical-projection-and-cauchy-kernels).
