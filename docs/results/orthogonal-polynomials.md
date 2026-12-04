# Clifford–Hermite and Clifford–Gegenbauer polynomials

## The Clifford–Hermite polynomials

For `Pₖ` homogeneous monogenic of degree `k`, [DSS92, III.1.2.3, (1.28)] defines the
Clifford–Hermite polynomials by `Hₛ(Pₖ) = (−D₊)ˢPₖ` with `D₊ = D−x`. Here
`Hₛ(f) = (X−D)ˢf` (`CliffordAnalysis.cliffordHermite`), so the recurrence `H_{s+1} = (X−D)Hₛ` is the
definition. Its even and odd closed forms on the same polynomial `Pₖ` are

```math
\begin{aligned}
H_{2p}(P_k)&=\sum_{i=0}^{p}\binom pi\prod_{l=i}^{p-1}(2l+2k+n)\;X^{2i}P_k,\\
H_{2p+1}(P_k)&=\sum_{i=0}^{p}\binom pi\prod_{l=i}^{p-1}(2l+2k+n+2)\;X^{2i+1}P_k.
\end{aligned}
```

The odd formula shifts `k` to `k+1` in the even coefficients and multiplies the radial factor
by `X` (`CliffordAnalysis.cliffordHermite_eq_hermiteSum`, `Polynomial/CliffordHermite.lean`). Thus
`Hₛ(Pₖ)` is a real polynomial in `X` of degree and parity `s`, with leading coefficient `1`,
times `Pₖ`. Its Dirac derivative is
`DH_{s+1}(Pₖ) = −C(s+1) Hₛ(Pₖ)` with `C(t) = t` for even and `t+2k+n−1` for odd `t` [DSS92,
III.1.2.3, Remarks (2)–(3)] (`CliffordAnalysis.polynomialDirac_cliffordHermite_succ`), hence the
differential equation `(D−X)DHₛ = C(s)Hₛ` (Theorem 4). The coefficients are the Pochhammer
symbols `2^{p−i}C(p,i)(n/2+k+i)_{p−i}` (`ClassicalAnalysis.hermiteCoeff_eq_ascPochhammer`), those
of `2ᵖ(n/2+k)ₚ ₁F₁(−p;n/2+k;−x²/2)`.

They depend on `n` and `k` only through `n+2k`, which is the source's Corollary to Theorem 1
[DSS92, III.1.2.3, p. 305]: `Hₛ(Pₖ) = h(X)Pₖ` in `ℝⁿ`, where `h` is the real polynomial
with `Hₛ(1) = h(X)·1` in `ℝ^{n+2k}` (`ClassicalAnalysis.hermiteRadial`,
`CliffordAnalysis.cliffordHermite_eq_aeval_hermiteRadial`,
`CliffordAnalysis.cliffordHermite_ofClifford_one`).

**The source has a sign error there.** [DSS92, III.1.2.4, Theorem 2] writes `(−2)ᵖ` in place of
`2ᵖ`, which contradicts its own definition and its statement that the leading coefficient is `1`
(p. 305): at `p = 1`, `k = 0` it gives `−x²−n`, while `(x−∂)² 1 = x²+n`
(`CliffordAnalysis.Examples.cliffordHermite_two_polynomialOne`, `Examples/CliffordHermite.lean`). The closed form here is derived
from the definition, not transcribed (see [Errors found in the sources](../errata.md#errors-found-in-the-sources)).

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
Gaussian `e^{−|x|²/2}Pₖ` has a unique smooth CK-monogenic extension to `ℝ^{n+1}` with values in
`Cl_{0,n}`. It satisfies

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
its III.1.2.4 ([Errors found in the sources](../errata.md#errors-found-in-the-sources)).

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
(`ClassicalAnalysis.topologicalClosure_range_gaussianPolynomialLp`,
`ClassicalAnalysis/Gaussian/GaussianDensity.lean`). So the Clifford–Hermite polynomials are complete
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
normalization its constants are these ([Errors found in the sources](../errata.md#errors-found-in-the-sources)).

## The Clifford–Gegenbauer polynomials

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
`ClassicalAnalysis.gegenbauerEvenCoeff_eq_ascPochhammer`,
`ClassicalAnalysis.gegenbauerOddCoeff_eq_ascPochhammer`, `Polynomial/CliffordGegenbauer.lean`): by [DLMF, (18.5.7)],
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
([Errors found in the sources](../errata.md#errors-found-in-the-sources)). As `α → ∞` the
Clifford–Hermite polynomials are their limits [DSS92, III.1.2.4, Theorem 1]:
`(−1/√(2α))ˢ g_α(t/√(2α)) → h(t)` for the radial polynomials of
`Cᵅₛ(M) = g_α(x)M` and `Hₛ(M) = h(x)M`
(`ClassicalAnalysis.tendsto_gegenbauerRadial_eval`, `ClassicalAnalysis/SpecialFunctions/GegenbauerHermiteLimit.lean`); the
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
normalizing factors are not the right ones ([Errors found in the sources](../errata.md#errors-found-in-the-sources)). They are **bases**: of the solid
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
