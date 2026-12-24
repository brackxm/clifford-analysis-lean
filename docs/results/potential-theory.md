# Potential theory on the sphere and ball

## The Poisson kernel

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

## Harmonic analysis through the Poisson integral

### The Dirichlet problem on the ball

For `n ≥ 2` and real-valued `f` continuous on `S^{n−1}`, the Poisson integral
`u(x) = ∫((1−|x|²)/(σ(S^{n−1}) |x−ω|ⁿ))f(ω) dσ(ω)` is harmonic in
the open unit ball in mathlib's sense (`CliffordAnalysis.harmonicOnNhd_poissonIntegral`,
`CliffordAnalysis/Harmonic/PoissonHarmonic.lean`), and `u(rη) → f(η)` uniformly as
`r → 1⁻` (`CliffordAnalysis.tendstoUniformly_poissonIntegral`): `u` solves the
Dirichlet problem for continuous data. The kernel is harmonic in `x` off its pole,
`Δₓ[(1−|x|²)|x−ω|^{−n}] = 0` for `|ω| = 1`
(`ClassicalAnalysis.laplacian_poissonKernelFun_eq_zero`, `ClassicalAnalysis/PotentialTheory/PoissonKernel.lean`),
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
`ClassicalAnalysis/PotentialTheory/MaximumPrinciple.lean`); hence two harmonic functions, or two `C²`
monogenic ones, continuous on the closure and equal on the frontier are equal
(`ClassicalAnalysis.eqOn_closure_of_eqOn_frontier`,
`CliffordAnalysis.eqOn_closure_of_eqOn_frontier_of_smoothDirac`). On an open set, bounded or not,
continuity on the closure may be replaced by limits: a harmonic function tending to `0` at every
frontier point from inside and at infinity vanishes (`ClassicalAnalysis.eq_zero_of_tendsto_frontier`);
[BDKDeS08, §4] uses it for `C[g] − C|[g]` in `Γ^±`. For `n ≥ 2` a function harmonic
in the open unit ball and continuous on the closed ball is the Poisson integral of its boundary
values (`CliffordAnalysis.eq_poissonIntegral_of_harmonicOnNhd`,
`CliffordAnalysis/Harmonic/PoissonRepresentation.lean`). With rescaling
(`ClassicalAnalysis.harmonicAt_comp_add_smul`, `ClassicalAnalysis/PotentialTheory/HarmonicConstructions.lean`),
the result gives the mean-value formula for `n ≥ 2`, `r > 0`, and `u` harmonic in `B(c,r)`
and continuous on its closure, with values in any real Banach space:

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
functions is compact if and only if it is closed and bounded on compacts [BDS82, 16.3, p. 143], and `𝓜(Ω)` is a unital right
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
`ClassicalAnalysis/Calculus/TaylorPolynomial.lean`). Stated as the source does, `u`, and each
coordinate of `f`, is a polynomial of total degree at most `k`
(`CliffordAnalysis.exists_mvPolynomial_of_growth`,
`CliffordAnalysis.exists_mvPolynomial_of_smoothDirac_eq_zero`), and `f` is the realization of a
monogenic Clifford polynomial (`CliffordAnalysis.exists_polynomialMonogenic_realize_eq_of_growth`).

### Analyticity and unique continuation

For `u` harmonic on an open set containing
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

For `f` monogenic on `B(0,R)` in ambient dimension `n+1 ≥ 2`, absolute convergence of the
ungrouped Taylor series `∑_α xᵅa_α` is guaranteed on `|x| < (√2−1)R` [BDS82, 11.5.3 (iii),
pp. 83–84]. The Cauchy kernel expansion in `(|x|²−2⟨x,y⟩)/|y|²` is majorized by a binomial
series with argument `2s+s²`, where `s = |x|/|y|`. The argument is less than `1` when
`s < √2−1`. Integrating against the Cauchy formula and collecting by total degree recovers
the homogeneous Taylor terms. In an annulus `R₁ ≤ |y| ≤ R₂` the same expansion, with the roles of `x` and `y`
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
`CliffordAnalysis.eqOn_zero_of_iteratedFDeriv_eq_zero_of_smoothDirac`). For `n ≥ 2`, on a
connected open set a real harmonic function vanishes if its value and normal derivative
vanish on a relatively open piece of a hyperplane (`CliffordAnalysis.eqOn_zero_of_hyperplane`,
`CliffordAnalysis/Harmonic/UniqueContinuation.lean`). In those dimensions a `C²` solution of
`Df = 0` vanishes on the connected open set if its trace vanishes on a relatively open piece
of a coordinate hyperplane [BDS82, 10.7, p. 65]
(`CliffordAnalysis.eqOn_zero_of_hyperplane_of_smoothDirac`; for `{xⱼ = c}`,
`CliffordAnalysis.eqOn_zero_of_hyperplane_of_smoothDirac_at`).

**Complexification and Hartogs' lemma.** For `N ≥ 2`, a function `u` harmonic on an open set
containing `B̄(b,R) ⊆ ℝ^N` and bounded there by `M` is the restriction to the
real points of a holomorphic function `v` on the polydisc of radius `R/(4eN²)` about `b`, with
`|v| ≤ 2M` there (`CliffordAnalysis.exists_analyticOnNhd_complexify`,
`CliffordAnalysis/Harmonic/Complexification.lean`): `v` sums the Taylor series of `u` with each
term complexified as a coordinate monomial sum (`ClassicalAnalysis.complexifySeries`,
`ClassicalAnalysis/Calculus/Complexification.lean`). Hartogs' lemma with a continuous majorant: continuous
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
(`ClassicalAnalysis.contDiffOn_integral_of_contDiffOn`, `ClassicalAnalysis/Calculus/ParametricSmooth.lean`).
Harmonic functions are `C^∞`, `n ≥ 2` (`CliffordAnalysis.contDiffAt_of_harmonicAt`), and a
`C²` function with `Df = 0` on an open set is monogenic in the library's `C^∞` sense
(`CliffordAnalysis.smoothMonogenicOnNhd_of_cliffordContDiffOn`).

### Cauchy's theorem on boxes and Morera's theorem

For a box `I = [a,b]`, `∫_{∂I}dσ f = ∫_I Df` for `f` of class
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
`ClassicalAnalysis/PotentialTheory/HarmonicConstructions.lean`), so the directional derivatives of a harmonic
function are harmonic (`CliffordAnalysis.harmonicOnNhd_fderiv_apply`). **The divergence theorem on
balls.** For `F:ℝⁿ → L(ℝⁿ,V)` of class `C¹` near the closed ball of centre `c` and radius
`R`, `∫_{|x−c|<R}∑ᵢ∂ᵢF eᵢ dx = R^{n−1}∫_{S^{n−1}}F(c+Rω) ω dσ(ω)`
(`ClassicalAnalysis.integral_ball_ballDiv_center`, `ClassicalAnalysis/Sphere/BallDivergence.lean`): both sides,
as functions of the radius, vanish at `0` and have the derivative `r^{n−1}∫div F(rω) dσ`,
the flux because `|x|² div F` is `(n−1)F(x)x+DF(x)(x)(x)` plus angular derivatives
`xⱼ∂ᵢ−xᵢ∂ⱼ`, whose integrals over spheres vanish by the rotation invariance of `σ`
(`ClassicalAnalysis.hasDerivAt_sphereFlux`, `ClassicalAnalysis.integral_fderiv_angularField_eq_zero`).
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
(`ClassicalAnalysis.integral_annulus_ballDiv_center`), so Cauchy's theorem, the flux of `g dσ f` being the same through
both spheres (`CliffordAnalysis.ballFluxMul_eq_ballFluxMul_of_annulus`), and the Cauchy integral formula
`f(x) = ∫_{|y−c|=R₂}E(y−x) dσ_y f(y)−∫_{|y−c|=R₁}E(y−x) dσ_y f(y)`
(`CliffordAnalysis.ballFluxMul_sub_ballFluxMul_fundamentalSolution_sub`), the regularized-kernel argument being
stated once for any domain with Stokes' theorem (`CliffordAnalysis.cauchyPompeiu_of_stokes`), and outside a
ball, `f(x) = A−∫_{|y−c|=R}E(y−x) dσ_y f(y)` for `f` monogenic on `|y−c| ≥ R` with limit `A` at
infinity [BDS82, 9.8, p. 55] (`CliffordAnalysis.cliffordCoordinates_eq_sub_ballFluxMul_of_tendsto`).
**On piecewise-smooth domains.** For a `C¹` family `V` near the image of the unit cube under a `C²` map
`φ`, injective on the cube with `det Dφ > 0`, `∫_{φ(I)} div V = ∫_{∂φ} ι_V dx`, the boundary being the
cubical chain of the faces of `φ` and `ι_V dx` the flux form
(`ClassicalAnalysis.setIntegral_image_familyDiv`, `ClassicalAnalysis/Forms/CubeDivergence.lean`), from Stokes'
theorem on the cube and for cubical chains (`ClassicalAnalysis.cubeIntegral_extDeriv`,
`ClassicalAnalysis.cubeChainIntegral_extDeriv`, `ClassicalAnalysis/Forms/CubeStokes.lean`), and on a finite union
of such images meeting in null sets, interior faces cancelling in the boundary chain
(`ClassicalAnalysis.setIntegral_iUnion_familyDiv`). The flux through a face is `∫_{Iⁿ}∑ⱼNⱼVⱼ(τ u) du`, `N` the
generalized cross product of the columns of `Dτ` (`ClassicalAnalysis.singularCubeIntegral_fluxForm`). On such a
domain `K` the Clifford–Stokes theorem `∫_{∂c}g dσ f = ∫_K((gD)f+g(Df))` and Cauchy's theorem hold
(`CliffordAnalysis.cubeChainFluxMul_eq_integral`, `CliffordAnalysis.cubeChainFluxMul_eq_zero`), and, the regularized
kernel argument applying unchanged, the Cauchy–Pompeiu formula and the Cauchy integral formula
`f(x) = ∫_{∂c}E(y−x) dσ_y f(y)` for `x` inside `K` off the boundary faces
(`CliffordAnalysis.cliffordCoordinates_eq_cubeChainFluxMul_fundamentalSolution_sub`,
`CliffordAnalysis.cubeChainFluxMul_fundamentalSolution_sub`, `CliffordAnalysis/Harmonic/CauchyCubeChain.lean`), at
every point of the open cube for a single cube image
(`CliffordAnalysis.cubeChainFluxMul_fundamentalSolution_sub_image`).
The integral over a face does not depend on its parametrization up to orientation,
`∫_{τ∘ψ} ω = ±∫_τ ω` for a `C²` self-map `ψ` of the cube, the sign that of `det Dψ`
(`ClassicalAnalysis.singularCubeIntegral_reparam`, `ClassicalAnalysis/Forms/CubeReparam.lean`), so faces glued
through different parametrizations cancel (`ClassicalAnalysis.cubeChainIntegral_eq_zero_of_mem_cubeReparamNull`),
and on a cube image with `det Dφ < 0`, `∫_{φ(I)} div V = −∫_{∂φ} ι_V dx`
(`ClassicalAnalysis.setIntegral_image_familyDiv_of_det_neg`). The normal `N` of a face is orthogonal to it and
`|N|² = det(DτᵀDτ)`, the area element (`ClassicalAnalysis.sum_faceNormal_mul_fderiv_eq_zero`,
`ClassicalAnalysis.sum_faceNormal_sq`, `ClassicalAnalysis/Forms/FaceArea.lean`). The class is the structure
`ClassicalAnalysis.PiecewiseSmoothDomain`, its boundary an outer chain equal to `∂(∑ₖφₖ)` up to reparametrized
faces, with the divergence theorem `∫_Ω div V = ∫_{∂Ω} ι_V dx`
(`ClassicalAnalysis.PiecewiseSmoothDomain.setIntegral_familyDiv`), domains from cubes of either orientation
(`ClassicalAnalysis.PiecewiseSmoothDomain.ofSigned`), the box as one affine cube, and Green's identities
`∫_Ω(⟨∇u, ∇v⟩ + uΔv) = ∫_{∂Ω} ι_{u∇v} dx`, `∫_Ω(uΔv − vΔu) = ∫_{∂Ω} ι_{u∇v − v∇u} dx`
(`ClassicalAnalysis.PiecewiseSmoothDomain.setIntegral_green_first`,
`ClassicalAnalysis.PiecewiseSmoothDomain.setIntegral_green_second`,
`ClassicalAnalysis/Forms/PiecewiseSmoothDomain.lean`). On it the Cauchy integral formula holds through the outer
boundary, at every interior point off the outer faces
(`ClassicalAnalysis.PiecewiseSmoothDomain.fluxMul_fundamentalSolution_sub`), the exterior formula
`∫_{∂Ω} E(y−x) dσ_y f(y) = ∫_Ω E(y−x) Df(y) dy` for `x ∉ Ω̄`
(`ClassicalAnalysis.PiecewiseSmoothDomain.fluxMul_fundamentalSolution_sub_of_notMem`), and on a box the flux is the
box flux (`ClassicalAnalysis.PiecewiseSmoothDomain.fluxMul_box_eq_boxFluxMul`,
`CliffordAnalysis/Harmonic/CauchyPiecewiseSmooth.lean`). Green's representation formula holds on it,
`σ(Sⁿ) u(x) = ∫_{∂Ω} ι_{u∇Γ(·−x) − Γ(·−x)∇u} dx + ∫_Ω Γ(y−x) Δu(y) dy` for `u` of class `C²` near `Ω̄` and `x`
inside off the outer faces, `Γ(z) = |z|^{1−n}/(1 − n)` the Newtonian kernel of `ℝ^{n+1}` (`log |z|` in the plane),
so a harmonic `u` is `σ(Sⁿ)⁻¹` times the boundary integral
(`ClassicalAnalysis.PiecewiseSmoothDomain.greenRepresentation`,
`ClassicalAnalysis.PiecewiseSmoothDomain.greenRepresentation_of_harmonic`), from the divergence theorem for the
regularized kernels `Γ_ε(z) = h(|z|² + ε²)`, whose gradient is the regularized Cauchy kernel
(`CliffordAnalysis.greenRepresentation_of_stokes`, `CliffordAnalysis/Harmonic/GreenPiecewiseSmooth.lean`). Where
the class meets the domains with a smooth defining function, `Ω̄` a.e. equal to `{ρ < 0}`, the chain integral over
the outer boundary is the surface-measure flux, `∫_{∂Ω} ι_V dx = ∫ ⟨V, ν⟩ dσ`
(`ClassicalAnalysis.PiecewiseSmoothDomain.cubeChainIntegral_fluxForm_eq_surfaceMeasure`,
`ClassicalAnalysis/Forms/PiecewiseSmoothSurface.lean`), and so are the Clifford fluxes and the Cauchy integrals
(`ClassicalAnalysis.PiecewiseSmoothDomain.fluxMul_eq_boundaryFlux`,
`ClassicalAnalysis.PiecewiseSmoothDomain.fluxMul_fundamentalSolution_sub_eq`,
`CliffordAnalysis/Hardy/PiecewiseSmoothHypersurface.lean`); face by face, on a face lying in `∂Ω` the area element
is the density of `σ`, `∫_{τ(Iⁿ)} f dσ = ∫_{Iⁿ} |N^τ(u)| f(τ u) du`
(`ClassicalAnalysis.SmoothDomain.setIntegral_surfaceMeasure_face`, `ClassicalAnalysis/Forms/FaceAreaFormula.lean`),
through graph charts of `∂Ω` in which `dσ = |∇ρ|/|∂ₖρ| dx'`
(`ClassicalAnalysis.SmoothDomain.GraphChart.surfaceMeasure_image_graph`,
`ClassicalAnalysis/SmoothDomain/GraphChart.lean`). The closed unit ball is in the class, an inner cube and `2(n + 1)`
pieces between its faces and the sphere, its boundary flux the sphere flux
(`ClassicalAnalysis.PiecewiseSmoothDomain.ball_flux_eq_sphereFlux`,
`ClassicalAnalysis/Forms/PiecewiseSmoothBall.lean`); the interior faces of its boundary chain cancel, `∂(∑ₖ oₖ φₖ)`
being the outer chain on the sphere exactly (`ClassicalAnalysis.cubeChainBoundary_ballPiece`), so the Cauchy–Pompeiu
and Cauchy integral formulas hold at every point of the open ball
(`ClassicalAnalysis.PiecewiseSmoothDomain.ball_cliffordCoordinates_eq_fluxMul_fundamentalSolution_sub`,
`ClassicalAnalysis.PiecewiseSmoothDomain.ball_fluxMul_fundamentalSolution_sub`,
`CliffordAnalysis/Harmonic/CauchyPiecewiseSmoothBall.lean`).
Beyond the class, **the divergence theorem holds on Lipschitz
domains**: above the graph of a Lipschitz `φ`, `∫_{x_k > φ(x')} div V = ∫_{ℝⁿ} ⟨V, (∇φ, −1)⟩(x', φ(x')) dx'` for `V` of
class `C¹` with compact support, `∇φ` existing a.e. by Rademacher's theorem
(`ClassicalAnalysis.setIntegral_epigraphSet_familyDiv`, `ClassicalAnalysis/Forms/LipschitzGraph.lean`), and on a
domain given by such charts under rigid motions with a partition of unity, `∫_Ω div V` is the sum of the chart
fluxes for `V` of class `C¹` near `Ω̄`, the sum independent of the charts
(`ClassicalAnalysis.LipschitzDomain.setIntegral_familyDiv`, `ClassicalAnalysis.LipschitzDomain.flux_eq_flux`,
`ClassicalAnalysis/Forms/LipschitzDomain.lean`); there the Cauchy–Pompeiu and Cauchy integral formulas hold at every
point of `Ω`, with the exterior formulas (`ClassicalAnalysis.LipschitzDomain.fluxMul_fundamentalSolution_sub`,
`CliffordAnalysis/Harmonic/CauchyLipschitz.lean`). **The boundary measure `σ` of a Lipschitz domain**, the images of
`√(1 + |∇φᵢ|²) dx'` under the graph maps on a Borel partition of `∂Ω`, does not depend on the charts, and the flux is
`∫_{∂Ω} ⟨V, ν⟩ dσ` with the outward unit normal `ν` (`ClassicalAnalysis.LipschitzDomain.boundaryMeasure_eq`,
`ClassicalAnalysis.LipschitzDomain.integral_normal_boundaryMeasure`,
`ClassicalAnalysis/Forms/LipschitzBoundaryMeasure.lean`); Green's identities and Green's representation formula hold
there at every point of `Ω` (`ClassicalAnalysis.LipschitzDomain.greenRepresentation`,
`CliffordAnalysis/Harmonic/GreenLipschitz.lean`). The smooth domains of `SmoothDomain` are Lipschitz domains with
`σ` their surface measure (`ClassicalAnalysis.SmoothDomain.boundaryMeasure_toLipschitzDomain`,
`ClassicalAnalysis/Forms/LipschitzSmoothDomain.lean`), and so are the open boxes, with the piecewise-smooth flux
(`ClassicalAnalysis.LipschitzDomain.flux_box`, `ClassicalAnalysis/Forms/LipschitzBox.lean`), every bounded convex
open set, the convex polytopes and the star-shaped domains `{c + rω : 0 ≤ r < R(ω)}` with `R` Lipschitz and positive
on the unit sphere (`ClassicalAnalysis.LipschitzDomain.ofConvex`, `ClassicalAnalysis.LipschitzDomain.polytope`,
`ClassicalAnalysis.LipschitzDomain.ofRadial`, `ClassicalAnalysis/Forms/LipschitzStar.lean`), the flux equal to the
piecewise-smooth flux wherever both classes describe the same domain, the parallelepiped among them
(`ClassicalAnalysis.LipschitzDomain.flux_eq_cubeChainIntegral`, `ClassicalAnalysis.LipschitzDomain.flux_parallelepiped`).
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
Mittag-Leffler's theorem a second time, as the source's 21.1 remarks (`CliffordAnalysis.exists_hasSingularParts`, `CliffordAnalysis/FunctionTheory/MittagLefflerCover.lean`). Integration by parts: `∫((gD)f+g(Df)) = 0` for `f` of class `C¹` with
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
(`ClassicalAnalysis.integral_comp_linearIsometrySphereHomeomorph`), and the Laplacian commutes with
linear isometries (`ClassicalAnalysis.laplacian_comp_linearIsometryEquiv`).
