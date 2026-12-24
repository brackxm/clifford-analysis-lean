# Sphere integrals and differential operators

## The Funk–Hecke formula

`CliffordAnalysis/Spherical/FunkHecke.lean` proves the Funk–Hecke formula. For
`F:ℝ → ℝ` put

```math
\lambda_k(F)=\frac1{\dim\mathcal H_k}\int_{S^{n-1}}\!\int_{S^{n-1}}F(\langle\omega,\eta\rangle)\,Z_k(\omega,\eta)\,d\sigma(\omega)\,d\sigma(\eta)
```

(`CliffordAnalysis.funkHeckeCoefficient`). The definition gives `λₖ(F) = 0` when `𝓗ₖ` is
zero-dimensional, by Lean's convention for division by zero. The inner integral is independent of `η`, so
`λₖ(F) = ∫F(⟨ω,η⟩)Zₖ(ω,η) dσ(ω)/Zₖ(η,η)`
for every `η` (`CliffordAnalysis.funkHeckeCoefficient_eq`). For every `n`, every continuous
`F`, every `Y ∈ 𝓗ₖ` and every `η ∈ S^{n−1}`,

```math
\int_{S^{n-1}}F(\langle\omega,\eta\rangle)\,Y(\omega)\,d\sigma(\omega)=\lambda_k(F)\,Y(\eta)
```

(`CliffordAnalysis.integral_comp_inner_mul_sphericalHarmonic`), and `λₖ` is linear on
continuous functions (`CliffordAnalysis.funkHeckeCoefficient_add`,
`CliffordAnalysis.funkHeckeCoefficient_const_mul`). Every element `Y` of `𝓗ₖ` invariant
under all orthogonal maps fixing `η` is `Y(η) Zₖ(·,η)/Zₖ(η,η)`, for every `n`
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
`n = 2`). For `n ≥ 3` it holds, with the Gegenbauer form of the constant, for every `F` with
`∫_{−1}^{1} |F(t)|(1 − t²)^{(n−3)/2} dt < ∞` [PS15, Theorem 3, p. 8]
(`CliffordAnalysis.integral_comp_inner_mul_sphericalHarmonic_of_integrableOn`, `CliffordAnalysis/Spherical/FunkHeckeIntegrable.lean`). Coordinatewise the formula holds for Clifford-valued spherical harmonics, so for a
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
`CliffordAnalysis/Spherical/SupBound.lean`).

## Spherical projection and Cauchy kernels

Integration against `Kₖ` annihilates the other pieces of the Hilbert sum, `Mⱼ` for `j ≠ k` and
every `ωMⱼ` [DSS92, II.1.7, pp. 193–194]. For `F` with integrable
coordinates, let `G` be a polynomial whose restriction is `∫Zₖ(·,η)F(η) dσ(η)`. The integral
against `Kₖ` is the restriction of `((k+n−2)−Γ)G/(2k+n−2)`. For `n ≥ 1`,
`2k+n−2 ≠ 0`, and `f ∈ L²(σ;Cl_{0,n})`, this gives
`P(k)f(ω) = ∫Kₖ(ω,η)f(η) dσ(η)` for almost every `ω`
[DSS92, II.1.7, Theorem 1.7.1, p. 192], and `Q(k)f(ω) = −ω∫Kₖ(ω,η) ηf(η) dσ(η)`
(`CliffordAnalysis.sphereIntegral_sphericalMonogenicKernel_mul_eq`,
`CliffordAnalysis.sphericalMonogenicProjection_ae_eq`,
`CliffordAnalysis.sphericalMonogenicPositionProjection_ae_eq`,
`CliffordAnalysis/Spherical/ProjectionKernel.lean`). For `n ≥ 2`, with `ν = n/2` and
`t = ⟨ω,η⟩`, `K_{k+1}(ω,η) = (C_{k+1}^ν(t)+Cₖ^ν(t) ωη)/σ(S^{n−1})`
[DSS92, II.1.7, Theorem 1.7.2, p. 195], from `(k+2μ)Cₖ^μ = 2μ(Cₖ^{μ+1}−tC_{k−1}^{μ+1})` [DLMF, (18.9.8)]
(`CliffordAnalysis.sphericalMonogenicKernel_succ_eq_gegenbauer_half'`,
`CliffordAnalysis.sphericalMonogenicProjection_succ_ae_eq_gegenbauer_half`), and
`Q(k+1)f(ω) = −σ⁻¹∫(Cₖ^ν(t)+C_{k+1}^ν(t) ωη)f(η) dσ(η)`
(`CliffordAnalysis.sphericalMonogenicPositionProjection_succ_ae_eq_gegenbauer_half`).

In degree zero, for every `n ≥ 1`, the projections are `P(0)f = σ(S^{n−1})⁻¹∫ f dσ` and
`Q(0)f(ω) = −ω σ(S^{n−1})⁻¹∫ ηf(η) dσ(η)` almost everywhere
(`CliffordAnalysis.sphericalMonogenicProjection_zero_ae_eq`,
`CliffordAnalysis.sphericalMonogenicPositionProjection_zero_ae_eq`). These separate formulas
cover the circle, where `2k+n−2 = 0` at `k = 0`.

The kernels sum to the Cauchy kernel of the unit ball [DSS92, II.1.6.1, (1.7), p. 180]:
for `n ≥ 3` and `|r| < 1`, `∑ₖ rᵏKₖ(ω,η) = (1+rωη)/(σ(S^{n−1})|rω−η|ⁿ)`, and
integrating termwise gives the Cauchy integral formula on the unit ball for every monogenic polynomial,
`P(rω) = ∫(1+rωη)P(η)/(σ(S^{n−1})|rω−η|ⁿ) dσ(η)` [DSS92, II.0.2.2,
Theorem 1, p. 147] (`CliffordAnalysis.hasSum_pow_smul_sphericalMonogenicKernel`,
`CliffordAnalysis.sphereIntegral_cauchyKernel_mul_eq_of_polynomialMonogenic`,
`CliffordAnalysis/Spherical/CauchyKernel.lean`). For `n ≥ 3` and `f ∈ L²(σ;Cl_{0,n})`, the Cauchy
transform `∫(1+xη)f(η)/(σ(S^{n−1})|x−η|ⁿ) dσ(η)` is, inside the ball, the series
`∑ₖ Mₖ(x)` of homogeneous monogenic polynomials with `Mₖ|_S = P(k)f`, and outside it the series
of outer spherical monogenics `x|x|^{−n−2k}Nₖ(x)` with `(ωNₖ)|_S = −Q(k)f` [DSS92, II.1.6.2,
(1.20)–(1.23), p. 186] (`CliffordAnalysis.exists_hasSum_sphereIntegral_cauchyKernel_mul`,
`CliffordAnalysis.exists_hasSum_sphereIntegral_cauchyKernel_mul_outer`). A monogenic function `g` in the unit ball
whose traces `ω ↦ g(rω)` converge in `L²` to `f` as `r → 1⁻` is the Cauchy transform of
`f`, `g(x) = ∫(1+xη)f(η)/(σ(S^{n−1})|x−η|ⁿ) dσ(η)` for `|x| < 1`, `n ≥ 3` [DSS92,
II.0.2.2, Theorem 1, p. 147; II.1.8.2, Theorem 2, p. 197]: the components `P(k)f` are the Taylor terms of
`g` at `0` (`CliffordAnalysis.cliffordCoordinatesL2_eq_sphereIntegral_cauchyKernel`,
`CliffordAnalysis/Hardy/Cauchy.lean`). For `n ≥ 3`, a monogenic function vanishing at infinity with
`L²` boundary value `f` is minus the Cauchy transform of `f` for `|x| > 1`, the components `Q(k)f` being its
Laurent terms [DSS92, II.1.8.2, Theorem 3, p. 198]
(`CliffordAnalysis.cliffordCoordinatesL2_eq_neg_sphereIntegral_cauchyKernel_outer`). Inner and outer monogenic functions are orthogonal on the sphere, Clifford-valued:
`∫_{S^{n−1}}ḡf dσ = 0` for `f` monogenic on `B(0,R)`, `R > 1`, and `g` monogenic outside
`B̄(0,ρ)`, `ρ < 1`, vanishing at infinity, `n ≥ 3` [DSS92, II.1.6.5, Theorem 2, p. 192]
(`CliffordAnalysis.sphereInner_eq_zero_of_monogenic_inner_outer`,
`CliffordAnalysis/Hardy/InnerOuterOrthogonality.lean`). For `n ≥ 3`, the Cauchy transform of any `f ∈ L²` tends in `L²` to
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

### The Szegő diagonal on smooth domains

For smooth bounded domains, the diagonal Szegő kernel is positive in the Clifford order
in every ambient dimension and is a positive real scalar for `m ≤ 3` [BDeS08, Proposition 6.3].
For every `m ≥ 4`, a smooth bounded domain containing the origin has a non-scalar diagonal
there (`CliffordAnalysis.exists_hypersurfaceSzegoKernel_self_not_scalar`), so the positive-real
interpretation of that proposition fails
(`CliffordAnalysis.BDeS08.proposition_6_3_positive_real_printed`). It fails already on domains
with strictly convex closure, arbitrarily close to the ball, whose diagonal at the origin is
`a + b e₁e₂e₃e₄` with `a > b > 0` and `a − b ≥ 1/|∂Ω|`
(`CliffordAnalysis.exists_strictConvex_hypersurfaceSzegoKernel_self_eq_add_bladeFour`,
`CliffordAnalysis.not_forall_strictConvex_hypersurfaceSzegoKernel_self_positive_real`); in the
full-algebra paravector convention the diagonal is positive real for `m ≤ 3` and non-scalar on the
same domains for every `m ≥ 4`. The proofs are integrated from Michael Brackx, *Non-scalar
diagonals of Clifford Szegő kernels*, [companion archive](https://doi.org/10.5281/zenodo.24724324),
and use this library's actual kernel, without assuming the variation identity.

### The Hilbert transform on the sphere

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

## Moments and the mean-value property

`CliffordAnalysis/Spherical/Moments.lean` integrates polynomials over the sphere. The **moments
of the sphere**: for a multi-index `α`,

```math
\int_{S^{n-1}}\omega^\alpha\,d\sigma(\omega)=\frac{2\prod_i\Gamma\bigl(\frac{\alpha_i+1}2\bigr)}{\Gamma\bigl(\frac{|\alpha|+n}2\bigr)}
\quad\text{if every }\alpha_i\text{ is even},\qquad 0\text{ otherwise}
```

(`ClassicalAnalysis.integral_unitSphere_prod_pow`, and for the monomials of `MvPolynomial`
`CliffordAnalysis.integral_scalarSphereRestrict_monomial`), for every `n` — at `n = 0` the
sphere is empty and mathlib's `Γ(0) = 0`. The one-variable Gaussian moments
`∫_{ℝ}tᵃe^{−t²/2} dt` vanish for odd `a` and are `2^{(a+1)/2}Γ((a+1)/2)`
for even `a` (`ClassicalAnalysis.integral_prod_pow_mul_gaussian`). The library's Gaussian is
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

## The mean-value property at any centre and over balls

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
`n`. For the Euclidean ball `B(c,r) = {x:|x−c| < r}` (`ClassicalAnalysis.euclideanBall`),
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

## The Dirichlet problem for harmonic polynomials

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

## The Laplace–Beltrami operator

In polar coordinates `Δ = ∂ᵣ²+((n−1)/r)∂ᵣ+(1/r²)Δ_S`
[DSS92, II.0.1.4, (0.15)]; on polynomials `r∂ᵣ` is the Euler operator `E` and
`r²∂ᵣ² = E(E−1)`, so `CliffordAnalysis/Spherical/LaplaceBeltrami.lean` defines, on
Clifford-valued and on real polynomials,

```math
\Delta_S=|x|^2\Delta-E(E+n-2),\qquad\text{i.e.}\qquad |x|^2\Delta=E(E+n-2)+\Delta_S
```

(`CliffordAnalysis.polynomialLaplaceBeltrami`, `CliffordAnalysis.scalarLaplaceBeltrami`,
`CliffordAnalysis.polynomialRadiusSq_polynomialLaplacian`), the two agreeing along
`p ↦ 1⊗p` (`CliffordAnalysis.ofMvPolynomial_scalarLaplaceBeltrami`). On every
Clifford-valued polynomial it factors through the angular operator `Γ = −XD−E`:

```math
\Delta_S=((n-2)-\Gamma)\,\Gamma\qquad(\texttt{CliffordAnalysis.polynomialLaplaceBeltrami\_eq\_angular}),
```

[DSS92, II.0.1.4, (0.16)], `Δ_ξ = ((m−1)−Γ_ξ)Γ_ξ` with `m+1 = n`, as an
operator identity, `X²D² = E(E+n−2)+(n−2)Γ−Γ²` for any linear maps satisfying
`DX+XD = −2E−n`, `[E,X] = X` and `[E,D] = −D`
(`CliffordAnalysis.laplaceBeltrami_identity_of_relations`). `Δ_S` commutes with `|x|²`
and preserves each homogeneous degree (`CliffordAnalysis.polynomialLaplaceBeltrami_polynomialRadiusSq`,
`CliffordAnalysis.polynomialLaplaceBeltrami_mem_homogeneous`). For `h` homogeneous harmonic of
degree `k`, `Δ_{S}h = −k(k+n−2) h`, and the same on `|x|^{2j}h`
(`CliffordAnalysis.polynomialLaplaceBeltrami_of_mem_homogeneousHarmonicSubmodule`,
`CliffordAnalysis.scalarLaplaceBeltrami_scalarRadiusSq_pow_mul_of_harmonic`), so `Δ_S`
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
`ClassicalAnalysis/Operator/DiagonalOperator.lean`).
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
