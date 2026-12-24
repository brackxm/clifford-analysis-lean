# The Cauchy–Kovalevskaya extension and Fueter polynomials

- [Polynomial CK extension](#polynomial-cauchykovalevskaya-extension)
- [Fueter bases](#constructive-fueter-bases), [expansion](#the-fueter-expansion), and [symmetrized polynomials](#the-classical-symmetrized-fueter-polynomial)
- [Plane-wave spanning](#plane-wave-spanning)
- [Conjugate CK operator](#the-conjugate-ck-operator-and-harmonic-scalar-parts) and [Riesz system](#conjugate-harmonics-and-the-riesz-system)
- [Gegenbauer polynomials](#the-one-variable-gegenbauer-polynomials) and [CK extensions of Fischer pieces](#ck-extensions-of-the-fischer-pieces)
- [Fueter–Sce theorem](#the-fuetersce-theorem)

<details>
<summary>Modules</summary>

- `ClassicalAnalysis/Algebra/NoncommutativePowerSum.lean` — noncommutative multinomial expansion over words
- `ClassicalAnalysis/Algebra/PermutationPolarization.lean` — in any ring, ∑_σ a_{σ1}⋯a_{σn} = ∑_{ε ⊆ [n]} (−1)^{n−|ε|} (∑_{i∈ε} aᵢ)ⁿ
- `ClassicalAnalysis/Algebra/PderivSurjective.lean` — partial derivatives are onto the polynomials in characteristic zero
- `CliffordAnalysis/Polynomial/DiracTermination.lean` — high polynomial Dirac iterates vanish
- `CliffordAnalysis/Polynomial/FischerInner.lean` — Clifford-valued Fischer inner product; ⟨f, g⟩ the constant term of f̄(∂)g [BCRS89, (∗)]
- `CliffordAnalysis/Polynomial/HarmonicScalarPart.lean` — harmonic polynomials as monogenic scalar parts
- `ClassicalAnalysis/PolynomialFischer/LaplacianSurjective.lean` — scalar Laplacian onto real polynomials
- `ClassicalAnalysis/PolynomialFischer/PlaneHarmonic.lean` — Re zᵏ, Im zᵏ: a basis of the harmonics of degree k in the plane
- `ClassicalAnalysis/PolynomialFischer/HeckeFourier.lean` — the Hecke identity 𝓕[H e^{−π|x|²}] = (−i)ᵖ H e^{−π|ξ|²} for H harmonic and homogeneous of degree p on ℝ^d, by induction on p through ∂ⱼ𝓕 = −2πi 𝓕[xⱼ ·] and 𝓕[∂ⱼ ·] = 2πiξⱼ 𝓕; and the Fourier transform of |x|^{−a} H, p < a < d + p: ∫ |x|^{−a} H 𝓕φ = (−i)ᵖ π^{a−d/2−p} Γ((d + 2p − a)/2)/Γ(a/2) ∫ |ξ|^{a−d−2p} H φ for Schwartz φ, by Gaussian subordination [BDKD06, §4]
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
- `ClassicalAnalysis/PolynomialFischer/PlaneWaveSpan.lean` — the powers `⟨t, x⟩ᵏ` span the homogeneous real polynomials; `⟨p, ⟨t, ·⟩ᵏ⟩ = k! p(t)` and Fischer duality
- `CliffordAnalysis/CK/Polynomial.lean` — Polynomial Cauchy–Kovalevskaya coordinate splitting
- `CliffordAnalysis/CK/PositionPowerExtension.lean` — CK Fischer decomposition of homogeneous CK-monogenics
- `CliffordAnalysis/CK/HomogeneousComponent.lean` — homogeneous components of CK polynomials; `∂ₓ₀ + ∂ₓ` lowers the index, so the components of a monogenic polynomial are monogenic and a monogenic polynomial of degree `κ` is `P₀ + ⋯ + P_κ` [Pen13, p. 3]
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
- `ClassicalAnalysis/Gegenbauer/Basic.lean` — Gegenbauer recurrence, coefficients, differential equation; lowering the parameter, `2(μ − 1)((1 − t²)C_k^μ′ + (1 − 2μ)tC_k^μ) = −(k + 1)(k + 2μ − 1)C_{k+1}^{μ−1}`, and its form at the imaginary point
- `ClassicalAnalysis/Gegenbauer/Completeness.lean` — L² density, Hilbert basis, Legendre
- `ClassicalAnalysis/Gegenbauer/GeneratingFunction.lean` — generating function on the unit disc
- `ClassicalAnalysis/Gegenbauer/Orthogonality.lean` — weighted orthogonality and norms on [-1,1]; the Beta integrals ∫₀¹ s^a(1−s)^b ds and ∫₀¹ u^β(1−u²)^γ du
- `ClassicalAnalysis/Gegenbauer/Rodrigues.lean` — Rodrigues formula, Chebyshev case, BDS82 normalization
- `ClassicalAnalysis/Gegenbauer/UniformBound.lean` — `C_n^μ(cos θ) = ∑ aₖa_{n−k}e^{i(2k−n)θ}` with `aₖ = (μ)ₖ/k!` and the uniform bound `|C_n^μ(t)| ≤ C_n^μ(1)` on `[−1, 1]` for `μ > 0` [DLMF 18.5.11, 18.14.4]
- `ClassicalAnalysis/Gegenbauer/Homogenization.lean` — weighted homogenization of polynomials in `⟨u, x⟩` and `|u|²|x|²`, homogenized Gegenbauer sums `(|u||x|)ᵏC_k^λ(t)`, and `tᵏ/k!` expanded in the `C_j^μ`, for the zonal monogenics of [BDeSS03, §5]
- `ClassicalAnalysis/Gegenbauer/WeightedIntegral.lean` — the weighted integrals `∫_{−1}^{1} (1 − t²)^α C_k^λ(t) dt` [BDeSS10b, §4.3, pp. 8–9]: [GR, 7.311.3] through the terminating `₃F₂(−k, k + 2λ, α + 1; λ + 1/2, 2α + 2; 1)`, Watson's theorem in its terminating form, the closed form (4), the orthogonality used on p. 8, and the recurrence `(k + 2λ)tC_k^λ − (k + 1)C_{k+1}^λ = 2λ(1 − t²)C_{k−1}^{λ+1}`
- `CliffordAnalysis/Spherical/Restriction.lean` — spherical monogenics (cited for contrast)
- `CliffordAnalysis/Axial/CKFischerOrthogonality.lean` — Gaussian and sphere orthogonality of CK pieces
- `CliffordAnalysis/CKSmooth/Classical.lean` — Liouville, maximum modulus, mean value, removability
- `CliffordAnalysis/CKSmooth/Harmonic.lean` — smooth CK uniqueness, unique continuation
- `CliffordAnalysis/CKSmooth/ComplexPlane.lean` — for n = 1, Cl_{0,1} ≅ ℂ and the CK equation is the Cauchy–Riemann equation
- `CliffordAnalysis/CKSmooth/MonogenicSystemExamples.lean` — D(f₀ + ∑ eᵢfᵢ) in components; Cauchy–Riemann for n = m = 1; vector fields monogenic iff div = curl = 0 [BDS82, 8.3]; f₀ + ∑ eᵢfᵢ monogenic iff the Stein–Weiss field F* = (f₀, −f₁, …, −fₙ) has div F* = 0 and curl F* = 0 [BDS02, Remark 5]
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
- `CliffordAnalysis/CKSmooth/SurfaceCKExtension.lean` — **the Cauchy–Kowalewski extension from an analytic surface** [BDS84, Theorem 4]: a function analytic on an analytic surface `Σ ⊆ ℝ × ℝⁿ` has a monogenic extension on a normal neighbourhood of `Σ`, unique there, the neighbourhood maximal among those carrying one; `(∂₀ + D)F(x)` from the derivative of the coordinates; in the chart `Ψ(x) = (L(x − p), φ(x))`, `(∂₀ + D) f = ∑ₖ cₖ ∂_{yₖ} u + a ∂_t u` with `a` the paravector of `∇φ`, `ā a = |∇φ|²`, so monogenic iff `∂_t u = ∑ₖ Aₖ ∂_{yₖ} u`, `Aₖ = −|∇φ|⁻² ā cₖ`; local existence and uniqueness by Cauchy–Kowalevski, the local extensions glued along the normal segments, uniqueness by analytic continuation along them, the maximal neighbourhood by Zorn's lemma
- `CliffordAnalysis/CKSmooth/FantappieRadon.lean` — **the generalized Radon transform of analytic functionals** [BDS84, §8]: `𝒫(T)(u) = ⟨T_ζ, P(u, ζ)⟩` for an `Aᶜ`-valued analytic functional on a compact set of `ℂⁿ`, `Aᶜ` in complex coordinates; the series of the terms `⟨T, (⟨u, ζ⟩ − u₀ ζ)ᵏ⟩`, each a homogeneous polynomial `∑_{|β| = k} u^β b_β` whose real and imaginary parts are monogenic (the coefficients in `t` of `(⟨u, t⟩ − u₀ t)ᵏ` are, `MvPolynomial.funext_set`); where the kernel has majorants, `𝒫(T)` is monogenic with an absolutely convergent multiple Taylor series; on `x₀ = 0` the terms are `∑ (|κ|!/κ!) x^κ T(ζ^κ)`; the kernel monogenic in `u` and holomorphic in `ζ` off the zeros of its denominator
- `CliffordAnalysis/CKSmooth/FantappieRadonDomains.lean` — **[BDS84, Theorems 5 and 6]** on `Λ(R)`, `Λ̃(R)`, `B*(0, R)`: `𝒫(T)` monogenic with an absolutely convergent multiple Taylor series on `Π(R)`, `Π̃(R)`, `Π*(R)`, and conversely every such function is `𝒫(T)` (moments from the trace, bounded on compact sets); the unique monogenic extension of a function holomorphic in `Λ̃(R)`, `B*(0, R)` to the optimal `Π(R)`, `Π*(R⁻¹)`; the printed `Π*(R⁻¹)` of Theorem 5 refuted for `R = 2`
- `CliffordAnalysis/CKSmooth/NormalNeighbourhood.lean` — the pyramid C_{m+1}(c, ρ) and x₀-normal neighbourhoods; the CK extension on one, unique there [BDS82, 14.1, 14.3–14.4]
- `ClassicalAnalysis/PDE/MultiPowerSeries.lean` — real power series in finitely many variables as functions: convergence on sup-norm balls, the algebra, termwise differentiation, iterated partial derivatives, the identity theorem
- `ClassicalAnalysis/PDE/MultiPowerSeriesAnalytic.lean` — a convergent power series in finitely many variables is analytic, and an analytic function (Banach-valued) is a convergent multiple power series near each point
- `ClassicalAnalysis/PDE/BanachPowerSeries.lean` — power series of several variables evaluated in a commutative Banach algebra: absolute convergence, the Lipschitz estimate, compatibility with continuous algebra homomorphisms
- `ClassicalAnalysis/PDE/WeightedPowerSeries.lean` — the Banach algebra of power series in space and time with weight `s^a ρ^b / C(a + b, b)`, submultiplicative by Vandermonde; comparison with convergent series and evaluation
- `ClassicalAnalysis/PDE/TimeIntegral.lean` — integration in time `∫_t`, the operators `∂_t^i ∂_x^α ∫_t^k` with norm at most `ρ^{k−i}/s^{|α|}` on the weighted algebra (by a multinomial inequality), the series of the Cauchy data
- `ClassicalAnalysis/PDE/MixedPartial.lean` — mixed partial derivatives `∂_t^i ∂_x^α` on `ℝⁿ × ℝ` and `∂_x^α` on `ℝⁿ`, the jet indices `i < k`, `i + |α| ≤ k` (`ckJetIndex`) and the printed `i ≤ k` (`ckJetIndexPrinted`), coordinates in which they are formal derivatives of power series
- `ClassicalAnalysis/PDE/CKContraction.lean` — the map `Ψ` of the Cauchy–Kowalevski problem in the weighted algebra and its `1/2`-contraction for small `s` and `ρ ≤ δ s`; Banach's fixed point theorem on a closed set
- `ClassicalAnalysis/PDE/CauchyKowalevski.lean` — **the Cauchy–Kowalevski theorem**: the system `∂_t^k h = F(x, t, (∂_t^i ∂_x^α h)_{i<k, i+|α|≤k})`, `h : ℝⁿ × ℝ → ℝᴺ`, with data `∂_t^j h(x, 0) = f_j(x)` analytic at `0` and `F` analytic at the base jet has a solution analytic on an open preconnected neighbourhood of the origin, unique there among the analytic solutions, its germ unique among all solutions analytic at `0` (`cauchyKowalevski`, `cauchyKowalevski_germ_unique`, `cauchyKowalevski_scalar`); the index set `i + |α| ≤ k` with `i = k` allowed makes it false (`not_cauchyKowalevski_printed`) [Bra10, Proposition 1]
- `ClassicalAnalysis/PDE/CauchyKowalevskiSystems.lean` — Cauchy–Kowalevski for first-order quasilinear systems `∂_t u = ∑ⱼ Aⱼ(x, t, u) ∂_{xⱼ} u + B(x, t, u)` and the scalar equation `∂_t u = Du(F(x, t, u), 0) + f(x, t, u)` at a base point `x₀` (`cauchy_kovalevskaya`)
- `ClassicalAnalysis/PDE/CauchyKowalevskiLinear.lean` — Cauchy–Kowalevski for the linear system `∂_t u = ∑ⱼ Aⱼ(x, t) ∂_{xⱼ} u`, `u : ℝⁿ × ℝ → V` with `V` a finite coordinate space and the `Aⱼ` operator-valued and analytic: an analytic solution near the origin, and two analytic solutions with the same data agree near it
- `ClassicalAnalysis/Calculus/PlaneCauchyKowalevski.lean` — [Bra10, Proposition 2] the holomorphic CK series `exp(iy d/dx)[f₀] = ∑_k ((iy)^k/k!) f₀^{(k)}(x)`: a function real-analytic on a set of `ℝ` extends holomorphically to an open set of `ℂ`; the series is holomorphic on an open `Ω ⊇ (−a, a)` and equals `f₀` there, and on the rhombus `|Re z| + |Im z| < a` when `f₀` extends to the disc; holomorphy in `|z| < a` fails for `1/(1 + x²)`, `a = 2`
- `ClassicalAnalysis/Calculus/InverseCoordinateDerivative.lean` — [PS10, Lemma 1] the operators `D(n) = ((1/tⱼ)∂ₜⱼ)ⁿ`, `D̄(n)` and their identities (i)–(iv), from `∂M = M∂ − M²` in the endomorphisms of `C^∞(Ω)`; the expansion `(A + cE)ⁿ = ∑ⱼ C(n, j) c(c − 2)⋯ Eʲ Aⁿ⁻ʲ` for `AE = EA − 2E²`; [PS11, Lemma 1 (ii)] `∂ D(n − 1){f/t} = D̄(n){f}`; Cauchy–Riemann pairs in `d` variables: harmonic, kept by commuting operators, and `Dₜⱼ(K){u}`, `D̄ₜⱼ(K){v}` solve the Vekua-type system
- `ClassicalAnalysis/Calculus/PlanarVekua.lean` — [PS10, Lemma 2, Theorem 2] in the plane: `(Δ_z + cD)ⁿ` expanded, Proposition 1, the collapse to `(2K)!! C(p + K, K) Dᴷ Δ_zᵖ u` when `Δ_zᵖ(u + iv)` is holomorphic, and the Vekua-type system; the Cauchy–Riemann equations of `Re f`, `Im f`
- `ClassicalAnalysis/Calculus/PlanarPolyanalytic.lean` — [PS10, Theorem 5, proof]: for `f` holomorphic and `g = ∑ⱼ cⱼ t₁ʲ (it₂)ˢ⁻ʲ`, `∂_z̄ Δ_zˢ (gf) = 0`, through `[2∂_z̄, t₁] = 1`, `[2∂_z̄, it₂] = −1` on pairs
- `ClassicalAnalysis/Calculus/InverseCoordinateExpansion.lean` — [PS09, pp. 6, 10] `D(n){f} = ∑_ν a_ν^{(n)} ∂ₜᵛf/t^{2n−ν}` and `D̄(n){f} = ∑_ν a_{ν+1}^{(n+1)} ∂ₜᵛf/t^{2n−ν}` with the coefficients `a_ν^{(n)}` of [PS09, p. 10], and the Leibniz rules (iii)–(iv) `D(n){fg} = ∑ C(n, ν) D(n − ν){f} D(ν){g}`, `D̄(n){fg} = ∑ C(n, ν) D(n − ν){f} D̄(ν){g}`
- `ClassicalAnalysis/Calculus/InverseCoordinateExamples.lean` — [PS09, (4)–(10)] `D_r(n)`, `D^r(n)` of `r`, `x₀`, `x₀/(x₀² + r²)`, `r/(x₀² + r²)`, `exp((x₀² − r²)/2)`, `cos(x₀r)`, `sin(x₀r)`, the Leibniz rules with (7), and `∂ᵣᵛ Re f(x₀ + ir) = Re(iᵛ f⁽ᵛ⁾)` for holomorphic `f`
- `ClassicalAnalysis/Calculus/EntirePowerSeriesDeriv.lean` — an entire series `∑ cₙ zⁿ` is entire and differentiated termwise, `∑ |cₙ| nʲ ρⁿ < ∞` for every `ρ`
- `ClassicalAnalysis/SpecialFunctions/OddDoubleFactorialSeries.lean` — [PS09, p. 9] for odd `m = 2M + 1`, `∑ₙ m(m + 2)⋯(m + 2n − 2) x^{2n}/(2n)! = exp(x²/2)(1 + ∑_{n ≤ M} (m − 1)(m − 3)⋯(m − 2n + 1) x^{2n}/(2n)!)`, by the equation `F'' = XF' + mF` in `ℝ⟦X⟧`
- `ClassicalAnalysis/Calculus/InverseCoordinateClosedForm.lean` — [DBPS14, p. 5] the closed forms `a_{j,n} = (−1)^{n+j}(2n − j − 1)!/(2^{n−j}(n − j)!(j − 1)!)`, `b_{j,n} = a_{j+1,n+1}`, the Bessel polynomial coefficients; `D_r(n)`, `D^r(n)` on a line `x₀ = a` as the one-variable `(s⁻¹d/ds)ⁿ`, `(d/ds s⁻¹)ⁿ`, and these on `sᵖ` (`p ∈ ℤ`), `exp(−s²)`, `(1 − s²)^β`
- `ClassicalAnalysis/Calculus/InverseCoordinateGaussianSquare.lean` — [DBPS14, pp. 7–8] `D_r(n)exp(x₀² − r²) = (−2)ⁿexp(x₀² − r²)`, `D_r(n)[cos(2x₀r)]`, `D^r(n)[sin(2x₀r)]` in closed form, the Leibniz displays
- `ClassicalAnalysis/SpecialFunctions/OnePlusSquarePower.lean` — [DBPS14, pp. 9–10] `∂_zⁿ(1 + z²)^β = (1 + z²)^{β−n}Q_n^{(β)}(z)` and conjugation, Remark 2 as `(2β − 2n + 1)_nQ_n^{(β)}(z) = (−2)ⁿn!(β − n + 1)_n iⁿC_n^{(β−n+1/2)}(iz)` (refuted as printed at `β = 3/2`, `n = 2`), `∂_yⁿu`, `∂_yⁿv`, the binomial identity of Theorem 2's proof, the parts of `zⁿ`
- `ClassicalAnalysis/SpecialFunctions/ExpHalfSquareDivBound.lean` — the Cauchy estimate `|(exp(w²/2)/w)⁽ᵛ⁾(z)| ≤ ν! (2/R) e^{R/2+R²/8} e^{Re z²/2} (2(1 + |z|)/R)ᵛ` for `|z| ≥ R > 0`
- `ClassicalAnalysis/Calculus/BiplanarVekua.lean` — [PS11] functions of `(x₀, r, y₀, ρ)`: the Cauchy–Riemann systems of §3 (`BiCauchyRiemannOn`) and the Vekua systems of `D_r(K)D_ρ(L){u₁}`, …, `D^r(K)D^ρ(L){v₂}`; holomorphic functions of two variables give such data; slices `t ↦ (t₀, t₁, a, b)`, `t ↦ (a, b, t₀, t₁)` carrying `∂`, `D(n)`, `D̄(n)` and `Δ_z`
- `ClassicalAnalysis/Calculus/PlanarHarmonic.lean` — a `C²` function of the plane with vanishing Laplacian on an open set is `C^∞` there (`contDiffOn_of_planarLaplacian_eq_zero`), through mathlib's harmonic functions on `ℂ`; a `C¹` solution of the anti-Cauchy–Riemann system is `C^∞` (`contDiffOn_of_antiCauchyRiemann`)
- `ClassicalAnalysis/Calculus/QuadrantVekua.lean` — [PSS17, Lemma 2, Theorem 3, Remark 2] in the quadrant: `(Δ₂ + aEᵣ + bE_ρ)ⁿ` expanded, `Eᵣ` one of `r⁻¹∂ᵣ`, `∂ᵣr⁻¹`, the same in `ρ`; the step `Δ₂Eᵣ^{j₁}E_ρ^{j₂}Δ₂ᵐ` and Pascal's rule of the paper's proof of Lemma 2; the collapse to `(2K₁)!!(2K₂)!! C(μ + K₁ + K₂; K₁, K₂, μ) Eᵣ^{K₁}E_ρ^{K₂}Δ₂^μ` when `Δ₂^{μ+1} = 0`, and both Vekua-type systems for `Δ₂^μ(u + iv)` antiholomorphic
- `ClassicalAnalysis/Calculus/QuadrantLaurent.lean` — Laurent polynomials in `t₁`, `t₂` on the quadrant as lists of monomials, with `∂ⱼ`, `tⱼ⁻¹∂ⱼ`, `∂ⱼtⱼ⁻¹` and `Δ₂` acting by list operations, and `Re`, `Im` of `(p + iq)(t₁ − it₂)ⁿ` among them
- `ClassicalAnalysis/Calculus/TwoSidedVekua.lean` — [PS12] the Vekua-type systems (3), (4), (5) of two-sided axial monogenic functions, (5) giving (3) and (4); a simultaneous solution of (3)–(4) has `B − C` constant, and `B = C` where `(2k + m) + (−1)ˡ(2l − m) ≠ 0` (the printed `B = C` refuted for `k = l = 0`); the exponential solutions (6) and the Bessel equation of `a₂`; the power series method: the coefficient system, its recurrences, the `x₀`-Taylor coefficients of a smooth solution, and the closed form with integers `c_{n,j}`
- `ClassicalAnalysis/Calculus/RepeatedIntegration.lean` — [CPSS14, §2] the operators `x⁻¹d/dx`, `d/dx x⁻¹` and the Bessel-coefficient expansions of their iterates (Remark 2), the Bessel polynomial, the repeated primitives `φₙ(x) = ∫_a^x tφ_{n−1}`, `ψₙ(x) = x∫_a^x ψ_{n−1}` with (4) and their closed forms `φₙ = (1/(2n − 2)!!)∫_a^x t(x² − t²)^{n−1}f` (Lemma 1), and the general solutions of `(x⁻¹d/dx)ⁿg = f`, `(d/dx x⁻¹)ⁿg = f` (Theorem 2)
- `ClassicalAnalysis/Calculus/VariableLimitIntegral.lean` — `t ↦ ∫_c^{t₁} K(t, s) ds` on the plane is `C¹` for `K` continuous with continuous partials, with `∂₀` under the integral and the Leibniz rule for `∂₁`
- `ClassicalAnalysis/Calculus/InverseVekua.lean` — [CPSS14, Theorem 3] in the plane: for `A`, `B` solving the Vekua system `t(∂₀A − ∂₁B) = 2NB`, `∂₀B + ∂₁A = 0`, the integrals (13)–(14), the Cauchy–Riemann defects of `u = K_N I₁ + ∑αⱼr^{2j}`, `v = K_N I₂ + ∑βⱼr^{2j+1}` and their equivalence with (10)–(12), the solution of (10)–(12) on an interval, `(r⁻¹∂ᵣ)ᴺu = A/(2N)!!` and `(∂ᵣr⁻¹)ᴺv = B/(2N)!!` on the slices, and `u + iv` holomorphic from the Cauchy–Riemann equations
- `ClassicalAnalysis/PotentialTheory/PlaneHarmonicCauchyKowalevski.lean` — [Bra10, Proposition 2] the harmonic CK series `∑_j ((−1)^j/(2j)!) y^{2j} f₀^{(2j)}(x) + ∑_j ((−1)^j/(2j+1)!) y^{2j+1} f₁^{(2j)}(x)`: harmonic on an open `Ω ⊇ (−a, a)`, with `G = f₀`, `∂G/∂y = f₁` there; harmonicity in `|z| < a` fails for `f₀ = 1/(1 + x²)`, `f₁ = 0`, `a = 2`
- `CliffordAnalysis/FunctionTheory/DiracHyperplaneCK.lean` — [Bra10, Theorem 1] the monogenic CK extension for `∂ = ∑ e_α ∂_{X_α}` from the hyperplane `X_m = 0`: an `ℝ_{0,m}`-valued `f̃` real-analytic on an open `Ω̃ ⊆ ℝ^{m−1}` has a monogenic extension to an open neighbourhood normal for `X_m` (`IsLastNormalNhd`), unique there, and near the origin `f = exp(X_m e_m ∂̃)[f̃] = ∑_k (X_m^k/k!) (e_m ∂̃)^k f̃`; [BDeSLS11, (4)]: `(e_m ∂̃)² = −Δ̃` on smooth functions of the hyperplane, so `(e_m ∂̃)^{2s} = (−Δ̃)^s` and `(e_m ∂̃)^{2s+1} = (e_m ∂̃)(−Δ̃)^s`
- `CliffordAnalysis/CKSmooth/PyramidCKExtension.lean` — the CK extension on the pyramid C_{m+1}(c, 2^{−m/2}ρ) and on the maximal x₀-normal neighbourhood [BDS82, 14.2, 14.4]
- `CliffordAnalysis/CKSmooth/GeneralizedCKAxial.lean` — the generalized CK extension is axial with smooth Clifford-valued coefficients, and the only axial monogenic extension; double power series are analytic
- `CliffordAnalysis/CKSmooth/GeneralizedCKAxisSeries.lean` — the generalized CK extension as ∑ⱼ xʲ f₀⁽ʲ⁾(x₀)/P(j), the source's (2.8) expanded, for every real-analytic f₀; termwise derivatives of power series
- `CliffordAnalysis/CKSmooth/GeneralizedCKBessel.lean` — the Bessel closed form (2.8) of the generalized CK extension: J_ν by its series, GCK[f₀] through the Bessel operators in |x|∂₀, literally for exponentials [DDG23, Theorem 2.10]
- `CliffordAnalysis/CKSmooth/GeneralizedTaylorFunctionBessel.lean` — the Bessel forms of the generalized Taylor functions ∑ (A₀⁽ˡ⁾/P(l)) xˡ Pₖ and of the axially exponential functions Eₖ Q through J_{ν−1}, J_ν [DSS92, II.5.1, III.2.4]
- `CliffordAnalysis/CKSmooth/GeneralizedCKPlaneWave.lean` — the plane wave decomposition of the generalized CK extension, σ GCK[f₀] = ∫ f(x₀ + ⟨x, ω⟩ω) dσ, and for f₀ analytic at t₀ its exponential form σ GCK[f₀] = ∫ ∑ⱼ (⟨x, ω⟩ω)ʲ f₀⁽ʲ⁾(x₀)/j! dσ near (t₀, 0) [DDG23, Theorem 5.2]
- `CliffordAnalysis/CKSmooth/GeneralizedCKGaussian.lean` — the generalized CK extensions of `e^{x₀}` and `e^{−x₀²/2}`: (3.15) `GCK[e^{x₀}] = Γ(n/2)2^{n/2−1}(J̃_{n/2−1}(|x|) + J̃_{n/2}(|x|)x)e^{x₀}` for `|x| > 0`, and (3.16) `GCK[e^{−x₀²/2}]` through the Hermite polynomials on all of `ℝ^{n+1}`, the series converging everywhere [DG26, §3, (3.15), (3.16), p. 12]
- `CliffordAnalysis/CKSmooth/GeneralizedCKExtension.lean` — the generalized CK extension of a power series on the axis, ∑ₖ Q_k(x₀ − t₀, x) cₖ
- `CliffordAnalysis/CKSmooth/PolyanalyticMonogenic.lean` — polyanalytic monogenic functions of order `M` (`∂ᴹ f = 0`): `f = ∑_{k<M} x₀ᵏ fₖ` with unique monogenic `fₖ`, given by (7.1); the Leibniz rule for `∂(u(x₀) g)` [DDG23b, Definition 7.3, Proposition 7.4, (7.1)]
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
- `CliffordAnalysis/CKSmooth/Leibniz.lean` — [PS11, (1)–(4)]: the Leibniz rules `∂(φg) = (∂φ)g + φ∂g`, `(φg)∂ = g(φ∂) + φ(g∂)` for a real `φ`, for `D` on `ℝᵐ` and for `∂₀ + D` on `ℝ^{m+1}`, and `∂(fg) = (∂f)g − f∂g − 2∑ fⱼ∂ⱼg`, `(gf)∂ = g(f∂) − (g∂)f − 2∑ fⱼ∂ⱼg` for a vector field `f`; `∂₀ + D` additive, `∂₀ + D_r` local
- `CliffordAnalysis/CKSmooth/Identification.lean` — CK model identified with Cl_{0,n+1}
- `CliffordAnalysis/CKSmooth/Taylor.lean` — Taylor terms as Fueter polynomial sums; the Taylor series of a solution of (∂₀ + D)F = 0 converges on every ball in the domain, normally on smaller balls, so uniformly on compact subsets, and on ℝ^{n+1} for an entire solution [BDS84, Theorem 1]
- `CliffordAnalysis/CKSmooth/TaylorSpatial.lean` — Taylor terms in the spatial derivatives, T_k = ∑_l V_l ∂_l F(a); identity theorem from one point [BDS82, 11.2.5, 11.3.4, 11.3.9]
- `CliffordAnalysis/IndependentProofs/CliffordHermitePolynomialBasis.lean` — the Clifford–Hermite polynomial basis from the joint eigenspaces of O₁, O₂ [BDeSS06b, §3]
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

## Polynomial Cauchy–Kovalevskaya extension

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

Uniqueness also holds among smooth solutions: a smooth function with `(∂₀+D)F = 0` on a connected open set, equal to the realized polynomial `f` on an open piece of `{x₀ = 0}`, is the realized `ckExtension f` there [DSS92, II.0.2.4, Remark (2), p. 152] (`CliffordAnalysis.eqOn_ckRealize_ckExtension`, `CliffordAnalysis/CKSmooth/Harmonic.lean`, `n ≥ 1`). Read on `ℝ^{n+1}`, the coordinates of such a function are harmonic (`CliffordAnalysis.harmonicOnNhd_ckCoordinates_comp`), two solutions agreeing with their `x₀`-derivatives on a hyperplane piece agree (`CliffordAnalysis.eqOn_of_smoothCKMonogenicOnNhd`), and two solutions agreeing near a point agree (`CliffordAnalysis.eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq`). Weierstrass' theorem holds in this model, [DSS92, II.0.2.2, Theorem 2 (i), p. 149] in the source's own `ℝ^{m+1}` setting: a locally uniform limit of smooth solutions is a smooth solution, with all derivatives converging (`CliffordAnalysis.smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn`, `CliffordAnalysis.tendstoLocallyUniformlyOn_iteratedDirDeriv_smoothCKMonogenicOnNhd`), and so for series [DSS92, II.0.2.2, Corollary 1, p. 149] (`CliffordAnalysis.smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn_sum`); solutions are real analytic (`CliffordAnalysis.analyticOnNhd_ckCoordinates`), and an entire solution of polynomial growth is the CK extension of a polynomial (`CliffordAnalysis.exists_eq_ckRealize_ckExtension_of_growth`), one with a limit at infinity is constant [BDS82, 12.3.12, p. 99] (`CliffordAnalysis.eq_const_of_smoothCKMonogenicOnNhd_univ_of_tendsto`), and a solution with all derivatives zero at a point of a connected domain vanishes there (`CliffordAnalysis.eqOn_zero_of_iteratedFDeriv_eq_zero_of_smoothCKMonogenicOnNhd`); an entire solution of growth `o(|y|^{k+1})` is its Taylor polynomial of degree `k` (`CliffordAnalysis.eq_sum_iteratedFDeriv_of_smoothCKMonogenicOnNhd_univ_of_isLittleO`), and a bounded solution off a point is constant (`CliffordAnalysis.eq_const_of_smoothCKMonogenicOnNhd_compl_singleton`), with the interior estimates for all derivatives and the Taylor expansion on balls (`CliffordAnalysis.abs_iteratedDirDeriv_ckCoordinates_le`, `CliffordAnalysis.hasSum_iteratedDirDeriv_ckCoordinates`). So do Liouville's theorems, bounded and of polynomial growth, the maximum modulus theorem, the mean-value property on spheres and the removable singularity theorem [BDS82, 12.3.9, p. 98], and the maximum modulus theorem on bounded sets [BDS82, 9.10, p. 57] (`CliffordAnalysis.sum_sq_le_of_forall_frontier_sum_sq_le_of_smoothCKMonogenicOnNhd`, `CliffordAnalysis.ckCoordinates_eq_inv_smul_integral`, `CliffordAnalysis.exists_update_smoothCKMonogenicOnNhd_of_bounded`, `CliffordAnalysis.eq_const_of_smoothCKMonogenicOnNhd_univ`, `CliffordAnalysis.eq_sum_iteratedFDeriv_of_smoothCKMonogenicOnNhd_univ`, `CliffordAnalysis.eqOn_of_isMaxOn_sum_sq_of_smoothCKMonogenicOnNhd`, `CliffordAnalysis/CKSmooth/Classical.lean`). The Taylor terms `q ↦ DᵏF(p₀)(q,…,q)` of a solution are CK-monogenic, the CK extensions of their values on `x₀ = 0`, hence sums `∑_{|α|=k}V_{α}a_α` of the classical Fueter polynomials, and `F(p₀+q) = ∑ₖDᵏF(p₀)(q,…,q)/k!` on every ball about `p₀` in the domain [BDS82, 11.3.4, p. 73] (`CliffordAnalysis.smoothCKMonogenicOnNhd_ckTaylorTerm`, `CliffordAnalysis.exists_ckTaylorTerm_eq_sum_ckFueterPolynomial`, `CliffordAnalysis.hasSum_ckTaylorTerm_of_ball_subset`, `CliffordAnalysis/CKSmooth/Taylor.lean`). The coefficients are the spatial derivatives, `DᵏF(a)(q,…,q) = ∑_{l∈{1..n}ᵏ}Vₗ(q) ∂ₗF(a)`, and a solution on a connected open set vanishing with all its spatial derivatives at one point vanishes [BDS82, 11.2.5, 11.3.9, pp. 69–77] (`CliffordAnalysis.ckTaylorTerm_eq_sum_ckSpatialPartialWord`, `CliffordAnalysis.eqOn_zero_iff_exists_ckSpatialPartialWord`, `CliffordAnalysis/CKSmooth/TaylorSpatial.lean`). For `n = 1` the model is complex analysis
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
(`CliffordAnalysis.eqOn_planeWaveIntegral_cpow_generalizedPower_of_pos`, `CliffordAnalysis.eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_of_pos`,
`CliffordAnalysis/GeneralizedPower/PlaneWaveCK.lean`); on `{−|x| < x₀ < 0}`, where the principal power continues by its lower boundary values
`conj(tᵅ)`, the sign of the imaginary constant flips, `λₖ(Re tᵅ) CK(|x|^{α−k}Pₖ)+λ_{k+1}(Im tᵅ) CK(x|x|^{α−k−1}Pₖ)`,
the lower signs of (4.11), and against `ωPₖ` `λ_{k+1}(Re tᵅ) CK(x|x|^{α−k−1}Pₖ)−λₖ(Im tᵅ) CK(|x|^{α−k}Pₖ)`
(`CliffordAnalysis.eqOn_planeWaveIntegral_cpow_generalizedPower_neg_of_pos`, `CliffordAnalysis.eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_neg_of_pos`,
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
`α > −1` (`CliffordAnalysis.integral_comp_inner_mul_sphericalHarmonic_of_integrable`, `CliffordAnalysis/GeneralizedPower/FunkHeckeIntegrable.lean`), and for
`−1 < α ≤ 0` the continuity up to `x₀ = 0` comes from dominated convergence of the Funk–Hecke constants (`CliffordAnalysis.eqOn_planeWaveIntegral_cpow_generalizedPower_of_mem_Ioc`,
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
(`ClassicalAnalysis.planeWaveConst_neg_natCast_of_odd`, `ClassicalAnalysis/SpecialFunctions/PlaneWaveConstantsEntire.lean`); (4.11) holds for every real `α`, the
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
the exponent ([Errors found in the sources](../errata.md#errors-found-in-the-sources)).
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
`CliffordAnalysis.exists_prod_abs_mul_norm_coordPartialWord_boundaryFourier_le`, `CliffordAnalysis/Transform/FourierDecay.lean`). Off `x₀ = 0`,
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
`CliffordAnalysis/CKSmooth/RadonDomainsOptimal.lean`); with `Rⱼ > 0` the intersection is larger ([Errors found in the sources](../errata.md#errors-found-in-the-sources)).
For `f(ζ) = 1/(1−ζ)` this is the kernel of the generalized Radon transform, `P(x,t) = (1−⟨x,t⟩−x₀t)/((1−⟨x,t⟩)²+x₀²|t|²)`,
the inverse of `1−p(x,t)`, monogenic off `{x₀ = 0, ⟨x,t⟩ = 1}` and `∑ₖp(x,t)ᵏ` near the origin, for real `t` [BDS82, 33.7, p. 287]
(`CliffordAnalysis.radonKernel`, `CliffordAnalysis.smoothCKMonogenicOnNhd_radonKernel`, `CliffordAnalysis.hasSum_planeWavePoly_pow_radonKernel`,
`CliffordAnalysis/CKSmooth/RadonKernel.lean`). The generalized Radon transform `𝒫φ(x) = ∫P(x,t)φ(t) dt` of a density supported in
`|tⱼ| ≤ Rⱼ` is monogenic off `x₀ = 0` and in `∑ⱼ|xⱼ|Rⱼ < 1`, and in `|x₀||R|+∑ⱼ|xⱼ|Rⱼ < 1` it is the series
`∑ₖ∫p(x,t)ᵏφ(t) dt` of inner spherical monogenics [BDS82, 33.10–33.11, pp. 290–291] (`CliffordAnalysis.smoothCKMonogenicOnNhd_generalizedRadonTransform_of_subset`,
`CliffordAnalysis.hasSum_generalizedRadonTransform`, `CliffordAnalysis/Transform/Radon.lean`).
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
than `Cl_{0,n+1}`. The space in `CliffordAnalysis/Spherical/Restriction.lean` is described in
[Spherical monogenics](polynomials-and-fischer.md#spherical-monogenics).

## Constructive Fueter bases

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
Write `V_α^BDS = CK(xᵅ/α!)` for the book's divided-power normalization. The monomial rule reads
`V_α^BDS⋆V_β^BDS = [∏ᵢC(αᵢ+βᵢ,αᵢ)]V_{α+β}^BDS`,
`z₁^{⋆α₁}⋆⋯⋆zₘ^{⋆αₘ} = α! V_α^BDS`, and
`CK(∑_α(xᵅ/α!)λ_α) = ∑_α V_α^BDS λ_α` [BDS82, 14.13.2–14.14, pp. 113–115]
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
`CliffordAnalysis/FunctionTheory/CK/CKPrimitive.lean`); iterated from a base point `x₀ = c`, `f = ∂₀ˡF = (−Dₓ)ˡF`, and for
`h(x₀,x) = f(x₀,x)−f(−x₀,x)`, `D̄h = 2∂₀f` is monogenic and `h` harmonic where both points lie in `Ω` [BDS82, 26.2, 26.6, 26.8,
pp. 204–209] (`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eqOn_iterate`, `CliffordAnalysis.smoothCKConjugateDirac_sub_comp_neg`,
`CliffordAnalysis/Hardy/BoundaryValuePrimitives.lean`). The spatial primitives reduce to it: with `σ` exchanging `x₀` and `xⱼ`
and `α` the involutive automorphism `eⱼ ↦ −eⱼ`, `eₖ ↦ −eⱼeₖ` (`k ≠ j`),
`(∂₀+D)(α∘H∘σ) = eⱼ α((∂₀+D)H∘σ)`, so on an open set containing with each point the
segment in `xⱼ` from the hyperplane `xⱼ = 0` some monogenic `F` has `∂ⱼF = G` [BDS82, 20.4, p. 167], and on one
containing these segments in every variable `G = ∂ᵅF`, the derivatives in any order [BDS82, 20.5]
(`CliffordAnalysis.smoothCKDirac_ckSwapHom_comp_ckSwap`, `CliffordAnalysis.exists_smoothCKMonogenicOnNhd_smoothPartial_eq`,
`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_foldr_smoothCKPartial_eq`, `CliffordAnalysis/FunctionTheory/CK/CKSpatialPrimitive.lean`).
Consequently a harmonic
polynomial on `ℝ^{n+1}` is `F₁+F₂` with `DF₁ = 0` and `D̄F₂ = 0` [BDS82, 28.2, p. 215]
(`CliffordAnalysis.exists_harmonic_eq_add`), and so is every harmonic function on such a domain: since
`(∂₀+D)(∂₀−D) = Δ_{n+1}`, `D̄F` is monogenic, and half its primitive is `F₁`
(`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKConjugateDirac`,
`CliffordAnalysis.exists_eq_add_smoothCKMonogenicOnNhd_smoothCKConjugateDirac_eq_zero`).
The source's hypothesis, `Ω` normal with respect to the origin — every line parallel to an axis meets it in a connected set
with one point on the hyperplane — implies these segment conditions, so the primitives exist there as printed [BDS82, 20.2–20.5, pp. 166–167]
(`CliffordAnalysis.IsCKNormalOrigin.exists_smoothCKMonogenicOnNhd_smoothCKPartialMulti_eq`, `CliffordAnalysis/FunctionTheory/CK/CKNormalPrimitive.lean`).

## The Fueter expansion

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

## The classical symmetrized Fueter polynomial

The [constructive Fueter bases](#constructive-fueter-bases) use the transported product `⋆`,
which extends pointwise multiplication of the boundary data [BDS82, 14.11]. The library also
defines `V_α` by symmetrizing the ordinary product of the degree-one variables.

```math
V_\alpha=\frac{1}{|\alpha|!}\sum_{\sigma} z_{i_{\sigma(1)}}\cdots z_{i_{\sigma(|\alpha|)}},
```

The sum runs over all permutations of the `|α|` factor positions, including repeated products.
Summing distinct rearrangements with the same factor `1/|α|!` gives `V_α/α!`, the divided-power
normalization of [BDS82, 11.2.2–11.2.3]. See the
[rearrangement formula](../../CliffordAnalysis/CK/FueterRearrangement.lean).

In `CliffordAnalysis/CK/Symmetrized.lean`, the product rule for the CK operator is
`𝒟(Fzᵢ) = (𝒟F)zᵢ+[eᵢ,F]`, with `[eᵢ,zⱼ]` antisymmetric in `i,j`
(`ckDirac_mul_ckFueterVariable`). The commutator is the obstruction to monogenicity of the
ordinary product.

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

## Plane-wave spanning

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
polynomials of degree `d` (`ClassicalAnalysis.span_sum_smul_X_pow_eq_homogeneousSubmodule`,
with a finite version). With the Fischer weight `k!`, `⟨p,⟨t,x⟩ᵈ⟩ = d! p(t)` for `p` homogeneous of degree
`d`, so a `p` Fischer-orthogonal to every `⟨t,x⟩ᵈ` is zero
(`ClassicalAnalysis.fischerInner_sum_smul_X_pow`,
`ClassicalAnalysis.eq_zero_of_forall_fischerInner_sum_smul_X_pow_eq_zero`). The Clifford-valued
boundary version and the real-coefficient CK version for scalar boundary data are stated too.

The superposition itself holds as a sphere integral [DSS92, II.1.4, p. 172]: for `n ≥ 1` every
real homogeneous `R` of degree `d` is `R(x) = ∫_{S^{n−1}}⟨x,ω⟩ᵈQ(ω) dσ(ω)`
for a unique homogeneous `Q` of degree `d`, and then
`CK(R)(x₀,x) = ∫_{S^{n−1}}(⟨x,ω⟩−x₀e_ω)ᵈQ(ω) dσ(ω)`
(`ClassicalAnalysis.exists_eq_integral_planeWave`, `ClassicalAnalysis/SphericalHarmonics/PlaneWaveIntegral.lean`;
`CliffordAnalysis.exists_ckRealize_ckExtension_eq_integral`, `CliffordAnalysis/Axial/CKPlaneWaveIntegral.lean`).

## The conjugate CK operator and harmonic scalar parts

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

## Conjugate harmonics and the Riesz system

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
`n ≥ 1` variables (`ClassicalAnalysis.scalarLaplacian_surjective`, `ClassicalAnalysis/PolynomialFischer/LaplacianSurjective.lean`);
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
`k ≥ 1` [Del07, Remark 1, p. 1053] (`ClassicalAnalysis.planeHarmonicBasis`, `ClassicalAnalysis/PolynomialFischer/PlaneHarmonic.lean`).
And `D̄` is a
**linear isomorphism from the solid harmonics of degree `k+1` in `n+1` variables onto the
paravector-valued homogeneous monogenics of degree `k`** [Del07, p. 1050 and Lemma 2.1]
(`CliffordAnalysis.solidHarmonicEquivParavectorMonogenic`), with inverse through the potential
`H = (k+1)⁻¹∑ᵥxᵥFᵥ` of [Del07, (2.2)].

## The one-variable Gegenbauer polynomials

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

Use `L_{k,n} = Cₖ^{(n−2)/2}/Cₖ^{(n−2)/2}(1)` for `n = m+1 ≥ 3` and `L_{k,2} = Tₖ`, the
normalization of [BDS82, 11.1.2, p. 66]. See
[Zonal harmonics and the addition theorem](spherical-analysis.md#zonal-harmonics-and-the-addition-theorem).
Rodrigues' formula is
`L_{k,m+1}(t) = (−½)ᵏ(Γ(m/2)/Γ(k+m/2))(1−t²)^{(2−m)/2}(dᵏ/dtᵏ)(1−t²)^{k+(m−2)/2}`
on `(−1,1)` (`ClassicalAnalysis.gegenbauerPolynomial_div_eval_one_eq_rodrigues` for `m ≥ 2`,
`ClassicalAnalysis.chebyshev_T_eq_rodrigues` for `m = 1`). The derivative formula is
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
[Errors found in the sources](../errata.md#errors-found-in-the-sources)).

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

## CK extensions of the Fischer pieces

For `M` homogeneous monogenic of degree `k` on `ℝⁿ`, write `D(XᵗM) = −κₜX^{t−1}M`,
so `κₜ = t` for even `t` and `t+2k+n−1` for odd `t`. The Dirac iterates of `XˢM` vanish from
order `s+1` on, and the CK extension is the finite series

```math
\mathrm{CK}(X^sM)=\sum_{j=0}^{s}\frac{\kappa_s\kappa_{s-1}\cdots\kappa_{s-j+1}}{j!}\,x_0^j\,X^{s-j}M
\qquad(\texttt{CliffordAnalysis.ckExtension\_polynomialPositionPower}),
```

[DSS92, III.2.2, Theorem 2.2.1] in series form. The source states it in closed form through the
Gegenbauer polynomials `Cₛ^μ`, defined here by their three-term recurrence
(`ClassicalAnalysis.gegenbauerPolynomial`; mathlib has none), and that form is proved too: with `μ = (n−1)/2+k`,
`Gₛ^μ(x₀,R) = rˢCₛ^μ(x₀/r)` for `R = r² = x₀²+|x|²` (`CliffordAnalysis.eval_ckGegenbauer`)
and the source's constants `Aₖˢ` (Remark 2.2.2 (1)),

```math
\mathrm{CK}(X^sM)=A_k^s\Bigl(G_s^\mu+\frac{2\mu}{s+2\mu}\,G_{s-1}^{\mu+1}\,X\Bigr)M
```

(`CliffordAnalysis.ckExtension_polynomialPositionPower_eq_ckGegenbauerExtension`,
`CliffordAnalysis/CK/Gegenbauer.lean`), for `n+2k ≥ 2`: at `n = 1`, `k = 0` the Gegenbauer normalization degenerates, and the series form covers
that case.

`Gₛ^μ` is written with the coefficients of the explicit sum
`Cₛ^μ = ∑_l c_{s,l} X^{s−2l}` of the recurrence-defined polynomial of
[The one-variable Gegenbauer polynomials](#the-one-variable-gegenbauer-polynomials)
(`ClassicalAnalysis.gegenbauerPolynomial_eq_sum_gegenbauerCoeff`), so the closed form is
literally the source's.
**The source's equation for `A` has a sign error.** In the proof of Theorem 2.2.1 [DSS92, III.2.2,
p. 313] the equation for `A(cos θ)` is printed as
`(1−t²)A′′−(2k+m)tA′−s(2k+s+m−1)A = 0`, and the solution given is `A = λCₛ^μ` with
`μ = (m−1)/2+k`. With the minus sign `C₁^μ` is not a solution unless `μ = 0` or `μ = −½`
(`ClassicalAnalysis.gegenbauerPolynomial_one_not_printedEquation`); with `+s(s+2μ)A` it is the
Gegenbauer equation, which every `Cₛ^μ` satisfies. The theorem's conclusion is unaffected; it
is the closed form proved above (see
[Errors found in the sources](../errata.md#errors-found-in-the-sources)).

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

## The Fueter–Sce theorem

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
[Axial functions and the smooth Fueter–Sce theorem](axial-and-distributions.md#axial-functions-and-the-smooth-fuetersce-theorem).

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
