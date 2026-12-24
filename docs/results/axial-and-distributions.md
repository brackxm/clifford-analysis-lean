# Axial functions and distributions

- [Axial functions and the smooth Fueter–Sce theorem](#axial-functions-and-the-smooth-fuetersce-theorem)
- [Clifford-valued distributions](#clifford-valued-distributions)

<details>
<summary>Modules</summary>

- `CliffordAnalysis/Distribution/Basic.lean` — Clifford-valued distributions, `cliffordOfFun`
- `ClassicalAnalysis/DistributionTheory/EuclideanOpens.lean` — the whole space ℝⁿ as the open set of the distributions, `euclideanOpens n = ⊤`, and a bump about the origin as a test function
- `CliffordAnalysis/Distribution/Families.lean` — Clifford-valued distributions as families of real distributions [BDS82, 2.13]
- `ClassicalAnalysis/DistributionTheory/DistributionalDirac.lean` — the first-order operators `∑ᵢ Mᵢ ∂_{vᵢ}` on distributions: values on test functions, intertwining `mapCLM`, commutation; every distributional Dirac operator of the library is one
- `CliffordAnalysis/Distribution/Dirac.lean` — distributional Dirac extends the smooth one
- `CliffordAnalysis/Distribution/FundamentalSolution.lean` — Cauchy kernel is the fundamental solution
- `CliffordAnalysis/Distribution/FundamentalSolutionComponents.lean` — [BDeSLES12, §3] `E = −(1/a_m) x/r^m = −(1/a_m)U_{1−m}` and its components `Eⱼ = −(1/a_m)xⱼT_{−m}`, regular distributions; Lemma 2, `∂ₖEⱼ = −δⱼₖ((1/m)δ + (1/a_m) Fp 1/r^m) + (m/a_m) Fp xₖxⱼ/r^{m+2}`; `∂E = δ`; the dot and wedge parts `∂•T = ∑ⱼ ½(eⱼ∂ⱼT + ∂ⱼT eⱼ)`, `∂∧T = ∑ⱼ ½(eⱼ∂ⱼT − ∂ⱼT eⱼ)` of the Dirac operator, `∂•E = δ`, `∂∧E = 0`
- `CliffordAnalysis/Distribution/HermitianFundamentalSolution.lean` — on `ℝ^{2n}`, the complex structure `𝒥` of `ℂ_{2n}` acting on distributions, `∂_{X|} = Σₖ 𝒥[eₖ]∂ₖ` with `∂_{X|}𝒥[T] = 𝒥[∂_X T]`, `E| = 𝒥[E]` with `∂_{X|}E| = δ`; the Hermitean kernels `𝓔 = −(E + iE|)`, `𝓔† = E − iE|`, the regular distribution of `2Z/(a_{2n}|Z|^{2n})`, and `D_{(Z,Z†)}𝓔 = δ` for the circulant Dirac matrix [BDKDeS08, §4], [BDKDeSPS09, Theorem 4.1]; [BDKDeSPS09, Lemmas 4.1–4.2]: `∂_X E|`, `∂_{X|}E` with `δ` and the finite parts `Fp XX|/|X|^{2n+2}`, `Fp X|X/|X|^{2n+2}`, `Fp 1/|X|^{2n}`, `β = Σⱼ𝔣ⱼ†𝔣ⱼ` (the printed `½Σⱼ(1 − i eⱼe_{n+j})` refuted), `∂_Z𝓔`, `∂_{Z†}𝓔 = 0`, `∂_Z𝓔† = 0`, `∂_{Z†}𝓔†`, and `4D(D)† = diag(Δ, Δ)`
- `CliffordAnalysis/Distribution/IntermediateFundamentalSolution.lean` — the fundamental solutions of `ℝ^{2n+1}` [BDKDeS09, (4.1)–(4.2)]: the complex structure extended by `e₀ ↦ e₀` as an automorphism of `ℂ_{2n+1}`, `e₀∂_{y₀} + ∂_X| = Σₖ J[eₖ]∂ₖ` on distributions with `(e₀∂_{y₀} + ∂_X|)J[T] = J[(e₀∂_{x₀} + ∂_X)T]`, and `(e₀∂_{y₀} + ∂_X|)E| = δ` for `E| = J[E]`
- `CliffordAnalysis/Distribution/HermitianKernelBlade.lean` — [BDeSLES09, §3, p. 6]: the components `𝓔ⱼ = −2(E_{xⱼ} + iE_{yⱼ})`, `𝓔†ⱼ = −2(E_{xⱼ} − iE_{yⱼ})` of the Hermitean Cauchy kernels and `∂_Z · 𝓔 = ½Σⱼ∂_{zⱼ}𝓔ⱼ = ½δ = ∂_{Z†} · 𝓔†`, from `Σ_α ∂_αE_α = −δ`
- `ClassicalAnalysis/RadialDistribution/Signum.lean` — signumdistributions [Bra19, §§1, 3; Bra24b, §1]: φ(rω) is even in (r, ω) and ∂_rⁿφ(rω)|_{r=0} = Dⁿφ(0)(ω, …, ω) is a homogeneous polynomial of degree n in ω [Bra19, Lemma 1]; φ ↦ ωφ, ω = x/|x|, is one-to-one, so D(ℝ^m) ≃ Ω(ℝ^m; ℝ^m); the signumdistribution T^∨ = ωT, ⟨T^∨, ωφ⟩ = −⟨T, φ⟩, is unique, U^∧ by ⟨U^∧, φ⟩ = −⟨U, ωφ⟩, and T^{∨∧} = T, U^{∧∨} = U [Bra19, Proposition 1]; ⟨δ^∨, ωφ⟩ = −φ(0)
- `ClassicalAnalysis/RadialDistribution/SignumTestConverse.lean` — the converse of [Bra19, Lemma 1]: even φ(r, ω) with homogeneous polynomial ∂_rⁿφ(0, ω) on the sphere |ω| = 1 come from test functions on ℝ^m
- `ClassicalAnalysis/Fourier/SignumFourier.lean` — the signumFourier transform [Bra24b, §§2–3, 6]: tempered signumdistributions as functionals on Ω_𝓢 = ω𝓢(V, ℂ), 𝓢 ≃ Ω_𝓢; F[T] = T ∘ F⁻¹ and G = ∨ ∘ F ∘ ∧, so G[ωT] = ξ F[T] [Bra24b, Definition 3] and G is one-to-one and onto; on the strip −d < λ < 0, F[T_λ] = π^{−λ−d/2} Γ((λ + d)/2)/Γ(−λ/2) T_{−λ−d} [Bra24b, §2] and G[ωT_λ] = π^{−λ−d/2} Γ((λ + d)/2)/Γ(−λ/2) ωT_{−λ−d}, T_λ = |x|^λ [Bra24b, Example 9], from Riesz's formula; ⟨G[ωT], ωφ⟩ = ⟨ωT, ωF⁻¹φ⟩ [Bra24b, Proposition 8]; the Fourier symbols F[E_x f] = −(E_y + d)F[f], F[L_{jk} f] = L_{jk}F[f], F[Δf] = −4π²|y|²F[f] on 𝓢(V, ℂ) [Bra24b, §2 (i)–(iii)]
- `ClassicalAnalysis/Seminormed/SeminormedDifferentiability.lean` — [Bra78s, §§1–3]: functions on a normed real space with values in a space with a separating system of seminorms; the operator seminorms `q_p` on `L(V, E)`, differentiability (Definition 2.1) with uniqueness of the derivative, a Hahn–Banach functional for a seminorm and the mean value theorem, uniform and nonuniform differentiability with Theorem 2.1 (a point of uniform differentiability is a point of continuity of `x ↦ D_{f,x}` for every `q_p`), the sets `G_{p,α}` open and dense when `V` is a Baire space, and the points of nonuniform differentiability a meagre set (Theorem 3.1); for a normed `E` with its norm, the derivative is mathlib's
- `ClassicalAnalysis/Seminormed/SeminormedConvergence.lean` — [Bra78s, §4]: continuity through convergence on neighbourhoods (Proposition 4.1), the remainder quotient `g_{x₀}` and differentiability as its continuity (Theorem 4.1), quasi-uniform convergence (Proposition 4.2), Theorem 4.2 with differentiability relative to `K`, and the witness against its printed form
- `ClassicalAnalysis/Seminormed/SeminormedDifferentiabilityIncomplete.lean` — the finitely supported sequences in `ℓ²`, separable and not complete, and `f(x) = ∑ xₖ² sin(1/xₖ)` on them, differentiable everywhere with no point of uniform differentiability: the witness against [Bra78s, Lemma 3.3] without completeness
- `ClassicalAnalysis/Operator/CirculantHilbertInvolution.lean` — circulant `2 × 2` matrices `½[[T + T', −T + T'], [−T + T', T + T']]` of two operators, diagonal in `(g₁ − g₂, g₁ + g₂)`: products, matrix-valued pairings and adjoints; the circulant of two Hilbert involutions and its Hardy space, conjugation by a unitary, and the orthogonal decomposition `X = H₂⁺ ⊕⊥ νH₂⁺` [BDKDeS08, §5]
- `ClassicalAnalysis/Operator/CirculantQuaternionInvolution.lean` — circulant `4 × 4` operators over a unit `J` with `J² = −1` [ABBDeSS13, (11)]: the `J`-Fourier transform and its inverse diagonalize them, so the circulant operator of four involutions commuting with `J` is an involution; the printed column `¼(H₀₀ + H₁₁ + H₂₂ + H₃₃, …)` from the four Fourier operators; the projections `½(1 ± H)` of an involution and the complementary ranges
- `ClassicalAnalysis/Operator/HilbertInvolutionAlgebra.lean` — the operator algebra of an involution `H` (`H² = 1`) on a real Hilbert space with a skew unitary `ν` (`ν² = −1`, `ν* = −ν`) and `H* = νHν` [BDeS08, §§5–8]: the projections `C^± = ½(1 ± H)`, the Kerzman–Stein operator `A = C⁺ − (C⁺)*`, the Szegő projections `P`, `P^⊥` and their formulas through `A`, `(1 + A)` invertible, and the second decomposition with `Q = νP^⊥ν⁻¹`
- `ClassicalAnalysis/Operator/DirichletOperatorCalculus.lean` — the operator calculus of a Dirac operator `D` on a bounded domain [ABBDeSMS14, §§3–4] (`DirichletCalculus`): from a Sobolev scale, the Teodorescu transform `T`, the Cauchy integral `C`, the trace, the Borel–Pompeiu formula, `DT = c`, the Plemelj–Sokhotski formulae, `4D² = σΔ` and the Dirichlet problem for `Δ`, the operators `P^±` (`P⁺ + P⁻ = c`, `(P^±)² = cP^±`), the orthogonal decomposition `Wᵏ = (Wᵏ ∩ ker D) ⊕ D(W̊¹ ∩ W^{k+1})` with its projections `ℙ`, `ℚ`, `tr T F = 0 ⟺ F ∈ im ℚ`, the first-order problem `DΞ = F`, `tr Ξ = G` (solvable iff `P⁻G = tr T F`, `Ξ = c⁻¹(CG + TF)`), the second-order problem `D²Ξ = F`, `tr Ξ = G` (`Ξ = c⁻¹(CG + TℙDH) + c⁻²TℚTF`), `tr T C : W^{k+½} ∩ im P⁺ → W^{k+3/2} ∩ im P⁻` bijective, `ℙ = C(tr T C)⁻¹ tr T`; a model of the hypotheses with any `c ≠ 0`
- `ClassicalAnalysis/Fractal/BoxDimension.lean` — box dimension and `d`-summable sets [ABBDeSS12, §2.3]: `N_E(τ)` the external covering number, antitone; the upper box dimension `limsup log N_E(τ)/(−log τ)`; `E` `d`-summable iff `∫₀¹ N_E(τ)τ^{d−1}dτ < ∞`; Lemma 1: `d`-summable implies box dimension `≤ d` (`d ≥ 0`), a compact set of box dimension `< d` is `d`-summable, `d`-summable implies `(d + ε)`-summable; lower Ahlfors–David regularity `c r^s ≤ μ(Γ ∩ B(u, r))`, the packing bound `N_Γ(τ) c (τ/2)^s ≤ μ(Γ)`, `|Γ| ≤ (μ(Γ)/c)^{1/s}`, and `(s + ε)`-summability
- `ClassicalAnalysis/Fractal/WhitneyDecomposition.lean` — the dyadic Whitney decomposition of a bounded `Ω ⊂ ℝᵐ` [ABBDeSS12, §2.3]: interior and Whitney cubes, the `d`-sum `s(d) = ∑_{Q ∈ 𝒲}|Q|^d`; the Whitney cubes cover an open `Ω` and keep their side from `frontier Ω`; `diam Ω ≤ diam (frontier Ω)`; `#𝒲ⱼ ≤ N_Γ(2^{−j})K^m`; `∫_Ω f ≤ B(√m)^{−(m+e)}s(m + e)` for `f ≤ B dist(·, Γ)^e`, `e ≤ 0`; Lemma 2, `s(d) < ∞` for `d`-summable frontier; `s(m − 1 + ε) ≤ Cμ(Γ)/ε` for lower Ahlfors–David regular frontier, `0 < ε ≤ 1`, `C` depending on `m`, the regularity constant and a bound for `|Γ|`
- `ClassicalAnalysis/Fractal/HolderHilbertCalculus.lean` — the Hölder norm of a fractal Hilbert transform [ABBDeSS12, §§3–4]: the Hölder seminorm and norm for a seminorm `ν`; `HolderTeodorescuCalculus`, a Whitney type extension with Stein's estimates and a Teodorescu transform with the `L_p`–Hölder estimates of Gürlebeck–Habetha–Sprössig, Proposition 8.1, as hypotheses; `𝓗*_Γ G = G − κT_Ω𝒟G̃`; the `L_p` estimate of `𝒟G̃` over the Whitney cubes; Theorem 1 (`T_Ω𝒟G̃` Hölder on `ℝᵐ`, `𝓗*_Γ G ∈ C^{0,β}`), Theorem 2 (`‖𝓗*_Γ‖ ≤ 1 + |Γ|^{α−β} + c₁s(𝐝)^{(1−β)/m} + c₂s(𝐝)^{(1−β)/m}|Γ|^β`) and Theorem 3 (its Ahlfors–David regular form)
- `ClassicalAnalysis/Operator/RiemannOperatorCalculus.lean` — the operator calculus of a perturbed Dirac operator `𝒟^𝒦 = 𝒟 + 𝒦` and its Riemann boundary value problems [ABBDeSS12b, §§3–5] (`RiemannCalculus`): the constants `K = −¼(k − ik)`, `K† = K̄` with `8KK† = k²`, `K² + K†² = 0`, and the component systems of the Helmholtz (h-, H-)monogenic functions in any `ℂ`-module; from the Plemelj–Sokhotski formulae and the boundedness of `H`, a compact weakly singular part `W` continuous across `Γ`, the Borel–Pompeiu formula and `𝒟^𝒦 T = c` on `C¹(Ω̄)` and the Cauchy formulae in `Ω^±` for null solutions continuous up to `Γ`: the Plemelj–Sokhotski formulae of the perturbed Cauchy integral with `H^K = H + (2/c)W`, `(H^K)² = 1` and bounded, `P⁺ − P⁻ = c`, `(P^±)² = ±cP^±`, `P^±P^∓ = 0`; `(Δ + k²)(TG + F) = 0` iff `(𝒟^𝒦)†G = 0`; the transmission problem `[Φ]⁺ = G[Φ]⁻ + F` with the unique solution `c⁻¹XC[G⁻¹F]` for constant invertible `G`, its reduction to `cφ = (G − 1)P⁻φ + F` and, for `c_Γ‖G − 1‖ < 1`, existence and uniqueness by the contraction principle; the printed normalizations refuted; a model of the hypotheses
- `ClassicalAnalysis/Operator/SchurTest.lean` — the Schur test: an integral operator whose kernel has bounded row and column integrals is bounded on `L²` with norm at most the geometric mean of the bounds
- `ClassicalAnalysis/SmoothDomain/DefiningFunction.lean` — bounded domains with a smooth global defining function `ρ` (`Ω = {ρ < 0}` bounded, `∇ρ ≠ 0` on `∂Ω`), the outward unit normal, a collar, curvature bounds and normal offsets
- `ClassicalAnalysis/SmoothDomain/SurfaceMeasure.lean` — the surface measure of a smooth domain as the Riesz–Markov measure of the slab limits `lim (2ε)⁻¹ ∫_{|ρ| < ε} φ|∇ρ|`, the divergence theorem inside and outside, and `vol(∂Ω) = 0`
- `ClassicalAnalysis/SmoothDomain/SurfaceBounds.lean` — Ahlfors-regular upper and lower bounds for the surface measure of balls, spheres null for almost every radius, the integrals of `|ζ − x|^{−α}`, `α < m − 1`, and the Schur test for weakly singular kernels on `∂Ω`
- `ClassicalAnalysis/SmoothDomain/WeaklySingularContinuity.lean` — weakly singular integrals over the boundary of a smooth domain: for `F(x, ζ)` continuous off the diagonal with `‖F(x, ζ)‖ ≤ C\|x − ζ\|^{−α}`, `α < m − 1`, every `F(x, ·)` is integrable and `x ↦ ∫_{∂Ω} F(x, ζ) dσ(ζ)` is continuous on `ℝᵐ`, across `∂Ω`; for a kernel with `‖F(x, ζ)‖ ≤ A\|x − ζ\|^{2−m}` and the Lipschitz bound `A\|x − x'\|\|x − ζ\|^{1−m}` for `2\|x − x'\| ≤ \|x − ζ\|` on `∂Ω`, the integral is bounded by `KA` and `α`-Hölder on `∂Ω` with constant `KA` for every `0 < α < 1` (`exists_holder_integral_of_weaklySingular`)
- `ClassicalAnalysis/SmoothDomain/ParallelDomain.lean` — images of smooth domains under diffeomorphisms, and the parallel domains `Φ_s(Ω)`, `Φ_s = id − sN`, with the change of variables for the surface measure
- `ClassicalAnalysis/SmoothDomain/ParallelLimit.lean` — the passage to the limit over the parallel surfaces of a smooth domain: for `G(y, v)` continuous on `A × E` and bounded on `A ×` the unit ball, `∂Ω ⊆ A`, `Φ_s(∂Ω) ⊆ A`, `∫_{∂Ω_s} G(y, ν_s(y)) dσ_s → ∫_{∂Ω} G(ζ, ν(ζ)) dσ` (`tendsto_integral_parallelDomain`), by transport to `∂Ω` and dominated convergence.
- `ClassicalAnalysis/SmoothDomain/ShellDomain.lean` — the ball `B(0, R)` as a smooth domain (`ballDomain`), its surface measure `R^{m−1}` times the image of the measure of the unit sphere (`surfaceMeasure_ballDomain`) and its normal `x/R`; for a smooth domain with `{ρ ≤ 1}` inside `B(0, R)`, the shell `Ω⁻ ∩ B(0, R)` as a smooth domain (`shellDomain`, `ρ(x)(|x|² − R²)`), its normal `−ν` on `∂Ω` and `x/R` on the sphere, and its surface measure the sum of those of `∂Ω` and of the sphere (`surfaceMeasure_shellDomain`), by the divergence theorem on the three domains (`integral_surfaceMeasure_eq_ballDiv`).
- `ClassicalAnalysis/SmoothDomain/ParallelVolume.lean` — volume integrals over a collar band as integrals of traces on the parallel surfaces
- `ClassicalAnalysis/SmoothDomain/DomainDivergence.lean` — the divergence theorem for operator fields `F : ℝᵐ → L(ℝᵐ, V)` on `Ω⁺`, on `Ω⁻` and between `∂Ω` and a large sphere; boundary integrals of bilinear products; the domains `Ω⁺`, `Ω⁻`, `∂Ω` in the coordinates `EuclideanPoint m` (`domainInner`, `domainOuter`, `domainBoundary`), their closures and compactness
- `ClassicalAnalysis/SmoothDomain/NormalTube.lean` — normal neighbourhoods of a set `S` with a normal field `N` [BDS84, Definition 5]: every `x = p_x + n_x N(p_x)`, the normal segment in the neighbourhood, `p_x`, `n_x` `C^∞`, the pair unique among those whose segment lies in it (as printed, unique among all pairs); feet of points of `S`, of the segment; unique continuation of analytic functions along the normal segments; shrinking to the points whose segment lies in a cover of `S`; unions of chains; the tubular neighbourhood theorem from local normal charts and `‖N‖ ≤ 1`
- `ClassicalAnalysis/SmoothDomain/AnalyticHypersurface.lean` — analytic surfaces of `ℝ × ℝⁿ`, locally the regular zero set of an analytic `φ` with unit normal `∇φ/|∇φ|`, and functions analytic on them [BDS84, §7]; `Dφ(∇φ) = |∇φ|²`, the unit normal `C^∞` and of norm `≤ 1`; the local normal chart through the straightening chart and the smooth inverse function theorem; every analytic surface has a normal neighbourhood; the unit sphere is an analytic surface with no normal neighbourhood as printed [BDS84, Definition 5]
- `ClassicalAnalysis/Algebra/MetricTensor.lean` — a positive definite metric tensor `G̃` on `ℝ^{m+1}`: `|x|²_g = xᵀG̃x`, a factor `LᵀL = G̃`, the spatial block `G`, the mixed row `u` and the Schur complement `g₀₀ − uᵀG⁻¹u`, `det G̃ = det G · (g₀₀ − uᵀG⁻¹u)`, the metric built from `(g₀₀, u, G)` and its positivity [BDKD07b, §§2, 5]
- `ClassicalAnalysis/Algebra/TensorTransformation.lean` — [BDeSS06f, §2.1]: the transformation laws of contravariant and covariant vectors and of rank-2 and rank-3 tensors for the Jacobian `J = (∂x̃ʲ/∂xᵏ)`, the chain rule for the differentials, `x̃ = xA`, outer products, `δ` and `J` as mixed tensors, the invariance of contractions and of the inner product
- `ClassicalAnalysis/Algebra/GrassmannClifford.lean` — [BDeSS06f, §2.2]: Grassmann dual pairs `𝔣ⱼ`, `𝔣⁺ᵏ` in a `ℂ`-algebra with (2.1)–(2.2), modelled in the Clifford algebra of `QuadraticForm.dualProd`; for `G` symmetric invertible the covariant and contravariant bases `𝔣ⱼ⁺ = gⱼₖ𝔣⁺ᵏ`, `𝔣ʲ = gʲᵏ𝔣ₖ`, `eⱼ = 𝔣ⱼ − 𝔣ⱼ⁺`, `e_{m+j} = i(𝔣ⱼ + 𝔣ⱼ⁺)` and their reciprocals, Propositions 2.9–2.17: `eⱼeₖ + eₖeⱼ = −2gⱼₖ`, `eʲeᵏ + eᵏeʲ = −2gʲᵏ`, `eⱼeᵏ + eᵏeⱼ = −2δ`, `∑eⱼeʲ = −m`, the transformation law of (2.2)
- `ClassicalAnalysis/PotentialTheory/MetricPoisson.lean` — the metric Poisson kernels on the half space: their masses, the limit `P_g → δ/√det G̃` and the principal value over `G`-ellipsoids of the conjugate kernel [BDKD07b, §3]
- `ClassicalAnalysis/Fourier/MetricRieszL2.lean` — the metric Riesz transforms on `L²(ℝᵐ)` as Fourier multipliers: bounded, skew-adjoint, commuting, `∑ g_{kl} R_k R_l = −(det G)⁻¹` [BDKD07b, §4]
- `ClassicalAnalysis/Fourier/FourierMultiplierPlaneWave.lean` — a Fourier multiplier on `L²` with a bounded symbol smooth off the origin acts on the plane wave `e^{2πi⟨a, x⟩}` by the symbol at `a`, against Schwartz functions with Fourier transform of compact support off the origin; the metric Riesz transforms on the plane wave [BDKD07b, conference version, §4]
- `ClassicalAnalysis/Grid/GridDifference.lean` — functions on the grid `ℤᵐ`: the forward and backward differences `Δⱼ^±`, Leibniz's rule `Δⱼ^±[fg] = Δⱼ^±[f]g + fΔⱼ^±[g] ± Δⱼ^±[f]Δⱼ^±[g]`, the star and cross Laplacians, summation by parts `∑ fΔⱼ^±[g] = −∑ Δⱼ^∓[f]g`, bounded sets of `ℤᵐ` finite, and the boundary points of a set [BDeSSV09, §§2–4]
- `ClassicalAnalysis/Grid/GridFourier.lean` — the discrete-time Fourier transform on `ℤᵐ`: translations, differences `𝓕[Δⱼ^±f] = ∓(1 − e^{±iξⱼ})𝓕[f]`, `𝓕[δ] = 1`, periodic, continuous and bounded; `∫_{[−π,π]ᵐ} e^{i⟨ξ,x⟩}dξ = (2π)ᵐδₓ₀` and the Fourier coefficients on the torus; the denominator `D_g(ξ)` of (4.7) with its lower bound and its zeros [BDeSSV09, §4]
- `ClassicalAnalysis/Grid/GridGraph.lean` — the graph Laplacian `Δ_G f(x) = ∑_{y ∼ x}(f(y) − f(x))` of a locally finite graph and the grid graph of `ℤᵐ`, each point with `2m` neighbours `x ± eⱼ`, whose graph Laplacian is the star Laplacian `Δ*` [BDeSSV09b, Definition 1, (2)]
- `ClassicalAnalysis/Grid/PolynomialDifference.lean` — polynomials on the grid: the shifts and differences `Δⱼ^±` of `MvPolynomial`s, compatible with evaluation on `ℤᵐ`, a polynomial determined by its values on `ℤᵐ`, and Lemma 5 of [BDeSSV09b]: `Δⱼ^± − ∂ⱼ` lowers the degree of a homogeneous polynomial by two
- `ClassicalAnalysis/DiracWeyl/DiracPositionInverse.lean` — an abstract grading of operators `D`, `X` with `XD + DX = −(2k + m)` on degree `k`: `DX − λ` is bijective on each degree for every admissible `λ`, by induction on the degree
- `ClassicalAnalysis/Grid/AlgebraValuedPolynomial.lean` — polynomials with values in an algebra `A` over a field of characteristic zero (`A ⊗ K[x]`): homogeneous components, degree bounds, evaluation on `ℤᵐ` (injective), `∂ₓ = ∑ⱼ eⱼ∂ⱼ` and `x = ∑ⱼ eⱼxⱼ` for any vectors with `eⱼeₖ + eₖeⱼ = −2δⱼₖ`, `x∂ₓ + ∂ₓx = −(2k + m)` on degree `k` and `∂ₓx` bijective on each degree
- `ClassicalAnalysis/Grid/MetricMatrix.lean` — `det(cI + dJ) = cᵐ + m d cᵐ⁻¹` for the all-ones matrix `J`, block determinants and ranks of `[[A, −A], [A, A]]`-type matrices, the rank of `cI + dJ`, and the complex structure `J` on `ℝ²ᵐ`: `J² = −1`, `JJᵀ = 1`, `det J = 1`, `J ∈ SO(2m)` [BDeSSV09b, §§2–3, 7]
- `ClassicalAnalysis/Grid/UmbrellaVectors.lean` — `m` unit vectors with pairwise inner product `−4g`, the curvature vectors `Bⱼ` [BDeSSV09, §2], exist iff `−1/4 ≤ g ≤ 1/(4(m − 1))`, explicitly, and not for `m = 3`, `g = 1/4`, inside the printed range `]−1/4, 1/4]`; their angle `cos α = −4g`, all equal at `g = −1/4`, summing to `0` at `g = 1/(4(m − 1))`, the dimension `1`, resp. `m − 1`, of their span, and the angle `2π/3` for `m = 3` [BDeSSV09b, §7]
- `ClassicalAnalysis/RadialDistribution/RadialDeltaRelations.lean` — the relations of [BSV17, §3] on δ as identities of real distributions: r²T, xⱼT, ∂ₖT, ΔT and E = ∑ₖ xₖ∂ₖ by transposition, ⟨∂ˢⱼδ, φ⟩ = (−1)ˢ∂ˢⱼφ(0) [BSV17, §2], r²δ = 0 and r²∂ⱼδ = 0, xⱼΔᵏ⁺¹δ = −2(k + 1)Δᵏ∂ⱼδ, r²Δᵏ⁺¹∂ⱼδ = 2(k + 1)(m + 2k + 2)Δᵏ∂ⱼδ and its iterate, the identities (ii)–(iv) before [BSV17, Proposition 3] in components, EΔʲδ = −(m + 2j)Δʲδ, r²Δʲ⁺¹δ = 2(j + 1)(m + 2j)Δʲδ and its iterate, xⱼ∂ₖδ = −δⱼₖδ; distributions A, B with B + A = −(m + 2j)B and ΔT = A + (m − 1)B on T = Δʲδ are A = (m + 2j + 1)/(2(j + 1)) Δʲ⁺¹δ, B = −Δʲ⁺¹δ/(2(j + 1)), which satisfy them and r²A = E(ET) − ET, r²B = ET: (∂_r²)δ = ½(m + 1)Δδ and (r⁻¹∂_r)δ = −½Δδ are the unique values the relations allow [BSV17, Proposition 1], and iterated, (r⁻¹∂_r)ᵏδ = (−1)ᵏΔᵏδ/(2ᵏk!), ∂_r^{2k}δ = (m + 1)(m + 3)⋯(m + 2k − 1)Δᵏδ/(2ᵏk!) and r^{2l}∂_r^{2k}δ [BSV17, Corollaries 1–2, Proposition 3 (i)]; ∂δ solves xS = −Eδ [BSV17, Proposition 2]
- `ClassicalAnalysis/RadialDistribution/SphericalRepresentation.lean` — spherical representations of a distribution [Bra18, §1, Example 1]: test functions on ℝ × S^{m−1} read as smooth functions on ℝ × ℝ^m, V the image of φ ↦ φ(rω), the radial derivatives ⟨∂_rⁿT, Ξ⟩ = (−1)ⁿ⟨T, ∂_rⁿΞ⟩ (5); Σ⁰[Ξ(0, ·)] and the evaluation at (0, v) both represent δ; on V the even derivatives of the first are Δ^ℓφ(0)/C(ℓ), the odd ones vanish; the first and the second radial derivatives of the two differ on V (m ≥ 2 for the second)
- `ClassicalAnalysis/DistributionTheory/ParameterDifferenceQuotient.lean` — difference quotients of a smooth family Φ(t, x) of test functions converge to ∂_tΦ(0, ·) with every derivative, ‖Dⁱ(θ⁻¹(Φ(θ, ·) − Φ(0, ·)) − ∂_tΦ(0, ·))‖ ≤ Mθ (the x-derivatives commuting with ∂_t by symmetry), so t ↦ T(Φ(t, ·)) has derivative T(∂_tΦ(0, ·)) at 0 for a continuous T; the rotations R_θ of a coordinate plane, |R_θx| = |x|, R_aR_b = R_{a+b}, as continuous linear equivalences, d/dθ T(φ∘R_θ) = T(L_{jk}(φ∘R_θ)): a continuous functional is invariant under the R_θ iff it annihilates L_{jk}
- `ClassicalAnalysis/Algebra/PlaneRotationGenerators.lean` — the rotation R_θ of a coordinate plane as an element of SO(m) (det R_θ = (det R_{θ/2})²), and SO(m) generated by them, by Givens' reduction; Q ∈ SO(m) as a continuous linear equivalence of ℝ^m
- `ClassicalAnalysis/RadialDistribution/RotationInvariantMeans.lean` — the spherical mean Σ⁰[φ] and ⟨T_λ, φ⟩ unchanged by φ ↦ φ∘Q, Q ∈ SO(m)
- `ClassicalAnalysis/RadialDistribution/SphericalTestTopology.lean` — [Bra18, §1] the topology of D(ℝ^m) through V: a functional bounded through V (by the seminorms of D(ℝ × S^{m−1}) on φ̃(r, ω) = φ(rω)) is continuous, by Faà di Bruno, and conversely, m ≥ 1, by ‖Dʲφ(x)‖ ≤ max_{n ≤ 2j} sup ‖Dⁿφ̃‖ (Taylor's formula for sʲDʲφ(sv) at 0)
- `CliffordAnalysis/Distribution/ComplexCliffordDistribution.lean` — [Bra24a] distributions with values in `ℂ ⊗ ℝ_{0,m}` (`CliffordDist m`, a `ℂ`-module): `xⱼ`, `∂ⱼ`, left and right constants, `x`, `∂`, `E`, `L_{jk}`, `Γ`, `Δ`, `r²`, `δ`, `∂ᵏδ`, the identities `x∂ = −E − Γ` (2), `x² = −r²`, `∂² = −Δ`, `[E, ∂] = −∂`, `[E, x] = x` and the `δ`-calculus `x∂^{2l}δ`, `E∂ᵏδ`, `Γ∂ᵏδ`
- `CliffordAnalysis/Distribution/RadialFamilies.lean` — [Bra24a, §§1, 3, 8.2–8.4] `T_λ`, `U_λ` for every `λ ∈ ℂ` (Definition 1), `C(m, ℓ)`, `U_λ = Σₖ(xₖT_{λ−1})eₖ`, `r²T_λ = T_{λ+2}`, `L_{jk}T_λ = 0`, `∂ⱼT_λ`; `x`, `∂`, `Δ`, `E`, `Γ` on `T_λ`, `U_λ` at every `λ`, the exceptional values included, (6)–(19), (28)–(33)
- `CliffordAnalysis/Distribution/SignumCalculus.lean` — [Bra24a, §§2–7] signumdistributions as functionals on `Ω` (`CliffordSignum`), `T^∨ = ωT` (1), `ˢU^∧`, signum-pairs `P^∨ = ωP(−ω)`, the classes `[x⁻¹T]`, `[r⁻²T]` (`S + δc` stays in `[x⁻¹T]`), Definition 2 (3)–(4), Propositions 1–3, Remark 1, the cross operators `ωT`, `rT`, `[∂_rT]`, `∂_ωT`, `[r⁻¹T]`, `ωⱼT`, `∂_{ωⱼ}T` (Definitions 3–9, Remark 4, Example 1), `dⱼ` (Definition 11), Remark 6 (`∂ = Σⱼeⱼdⱼ + (m − 1)x/r²`, `D = −Σⱼeⱼdⱼ − 2x⁻¹E` as members of their classes); `xS = 0` has the solution `e₁∂₂δ + e₂∂₁δ ≠ δc` for `m ≥ 2`
- `CliffordAnalysis/Distribution/RadialFamiliesSignum.lean` — [Bra24a, §§8.1–8.5, Definition 10] `ˢT_λ`, `ˢU_λ`, `T_λ^∨ = ˢU_λ`, `U_λ^∨ = −ˢT_λ`, the partner operators `D`, `Z`, … and `x`, `r`, `r²`, `∂`, `D`, `Δ`, `Z`, `E`, `Γ`, `∂_ω`, `∂_ωω`, `Δ*`, `Z*`, `x⁻¹`, `r⁻¹`, `r⁻²` on the four families, (20)–(27), (34)–(39); radial and signum-radial (`T_λ`, `ˢU_λ`); §6, the action uniqueness (i)–(v) on the classes `S + δc`, `S + δc + Σⱼ∂ⱼδcⱼ` that Lemma 1 and Proposition 2 parametrize; on the full classes of all solutions (ii) and (iii) fail for `m ≥ 2`, members with a radial difference still coinciding ((i), (iv), (v) on the full classes: `Distribution/PointSupportClasses.lean`)
- `CliffordAnalysis/Distribution/RadialFamiliesSpherical.lean` — [Bra24a, §§8.6–8.9] `ωⱼ`, `ω∂_r`, `r⁻¹∂_ω`, `∂_r`, `D`, `Z`, `∂_r²`, `r⁻¹∂_r`, `r⁻²Δ*`, `r⁻²Z*` on `T_λ`, `U_λ`, `ˢT_λ`, `ˢU_λ` for every `λ` as members of their classes, (40)–(104), the entanglement conditions fixing the constants, Definition 12 and Remark 8
- `CliffordAnalysis/Distribution/RadialFamiliesCartesian.lean` — [Bra24a, §9] `∂ⱼ`, `∂ₖ∂ⱼ` on `T_λ`, `U_λ` and `dⱼ`, `dₖdⱼ` on `ˢU_λ`, `ˢT_λ` (unique), `dⱼ`, `dₖdⱼ` on distributions and `∂ⱼ`, `∂ₖ∂ⱼ` on signumdistributions (classes), `Σⱼdⱼ² = Z`, the constants `c*`, `αⱼ`, right actions `U_λx = −T_{λ+1}`, `U_λ∂ = ∂U_λ`; Remark 6 for the partner pairs `[D, ∂]`, `[dⱼ, ∂ⱼ]`
- `CliffordAnalysis/Distribution/CliffordPowers.lean` — [Bra24a, §10] `x^k` and `ˢx^k` as regular (signum)distributions, `Fp x^k`, `Fp ˢx^k` (Definition 13), `(ix)^λ`, `ˢ(ix)^λ` (Definitions 14–15) in odd and even dimension, (105)–(108), Remarks 10–11; [Bra25, §2] `xy + yx = −2⟨x, y⟩` and `ωω = −1` pointwise
- `CliffordAnalysis/Distribution/NormalizedFamilies.lean` — [Bra24a, §11] `T*_λ`, `U*_λ`, `ˢT*_λ`, `ˢU*_λ` and their properties (i)–(iv), the Fourier transforms of `T*_λ`, `U*_λ` through the tempered `T*`, `U*`, Lemma 2, Propositions 4–8, Remark 12; [Bra25, Appendix B, (iii)–(iv)] `ET*_λ = λT*_λ`, `EU*_λ = λU*_λ`, `ΓT*_λ = 0`, `ΓU*_λ = (m − 1)U*_λ` for every `λ`
- `CliffordAnalysis/Distribution/RadialFamiliesPhysics.lean` — [Bra24a, §12] `∂ ∧ U_λ = 0`, Lemma 3, (109)–(115) in `ℝ³`, the electric and magnetic dipole fields of §12.4 and §12.5, with the computations of pp. 97–99 (`(p·U_λ)x = (p·x)U_λ`, `∂E = Δφ`, `∇∘(x/r^m) = a_mδ`)
- `CliffordAnalysis/Distribution/RadialFamiliesMeromorphic.lean` — [Bra24a, Appendix 2, §§8, 10.3–10.4] `λ ↦ ⟨T_λ, φ⟩`, `⟨U_λ, φ⟩ⱼ` meromorphic, holomorphic off the poles, removable points and residues; the coefficients of `(ix)^λ` (odd `m`) and `ˢ(ix)^λ` (even `m`) are not continuous at `λ = −m − 2ℓ`
- `CliffordAnalysis/Distribution/RadialFamiliesSpecial.lean` — [Bra24a, Appendix 3] `T₀ = 1`, `U₀ = ω`, the cartesian and spherical properties of `T_{−m+2}`, `T_{−m+1}`, `U_{−m+1}`, `T_{−m}`, `U_{−m}`, `T_{−m−1}`, `ln r` with `∂ ln r = U_{−1}`, `T_{−m}` as the finite part `lim (∫_{r>ε} φ/r^m + a_mφ(0) ln ε)`, `U_{−m} = Pv ω/r^m`, the kernel of `H∂` and the fundamental solutions of `Δ` and `∂` (pp. 112, 114)
- `ClassicalAnalysis/DistributionTheory/TemperedReflection.lean` — the flip operator R on tempered distributions, ⟨RT, φ⟩ = ⟨T, φ(−·)⟩, through the composition of Schwartz functions with −id, and F⁻¹ = RF = FR [Bra24b, §2, p. 7], from 𝓕⁻f(w) = 𝓕f(−w)
- `CliffordAnalysis/Distribution/TemperedClifford.lean` — tempered distributions with values in ℂ ⊗ ℝ_{0,m} [Bra24b, §§2–6]: a distribution T ∈ D′(ℝ^m) is tempered when it is the restriction of a family ℓ ↦ ℓ(T) ∈ 𝓢′(ℝ^m), linear in the functional ℓ on the algebra; the extension is unique, the test functions being dense in 𝓢; the Fourier transform F[T] and F⁻¹[T] through the extension, the flip operator ⟨RT, φ⟩ = ⟨T, φ(−·)⟩ and F⁻¹ = RF = FR [Bra24b, p. 7], F[∂ⱼT] = 2πi yⱼF[T], F[xⱼT] = −(1/2πi)∂ⱼF[T], and from them F[∂T] = 2πi yF[T], F[xT] = −(1/2πi)∂F[T], F[ET] = −(E + m)F[T], F[ΓT] = ΓF[T], F[ΔT] = −4π²r²F[T], F[r²T] = −(1/4π²)ΔF[T], F[Δ*T] = Δ*F[T]; tempered signumdistributions (Definition 4), the signumFourier transform G[ˢU] = ξF[(−ω)ˢU], G[ωT] = ξF[T] (Definition 3), and G[L^∨ˢU] = L̃^∨G[ˢU] for a signum-partner L^∨ = ωL(−ω) (Proposition 7)
- `CliffordAnalysis/Distribution/TemperedRadialFamilies.lean` — [Bra24b, §2]: δ and 1 are tempered, F[δ] = 1, F[1] = δ, T₀ = 1; T_λ is tempered for λ ≠ −m − 2ℓ and U_λ for λ ≠ −m − 2ℓ − 1, the restrictions of π^{−(λ+m)/2}Γ((λ + m)/2)T*_λ and π^{−(λ+m+1)/2}Γ((λ + m + 1)/2)U*_λ; F[T_λ] = π^{−λ−m/2}Γ((λ + m)/2)/Γ(−λ/2) T_{−λ−m} (λ ≠ −m − 2ℓ, 2ℓ) and F[U_λ] = −iπ^{−λ−m/2}Γ((λ + m + 1)/2)/Γ((−λ + 1)/2) U_{−λ−m} (λ ≠ −m − 2ℓ − 1, 2ℓ + 1)
- `CliffordAnalysis/Distribution/SignumFourierTransform.lean` — [Bra24b, §§2–5]: F[ω] = −iΓ((m + 1)/2)/π^{(m+1)/2} U_{−m}, F[U_{−m}], F[x] = −(1/2πi)∂δ, F[∂δ] = 2πiy; Examples 1–2 (F[∂T_λ] = 2πiyF[T_λ], F[xT_λ] = −(1/2πi)∂F[T_λ]) and 5–20; G[rT] = (1/2πi)ξ∂F[T] (Proposition 2), G[∂_rT] ∋ ξF[S] + ξc for xS = ET, the radial case G[∂_rT] = 2πiρF[T] (Proposition 3), G[∂_ωT] = ∂_ξF[T] (Proposition 4), G[x(ωT)] = −(1/2πi)DG[ωT] and G[D(ωT)] = 2πiyG[ωT] = −2πiρF[T] (Proposition 5), Proposition 6 (i)–(vi); for m ≥ 2 the class G[∂_rT] is not ξF[S] + ξc, and G[ZωT] ≠ −4πρ²G[ωT]
- `CliffordAnalysis/Distribution/TemperedCliffordProduct.lean` — genuine products and convolutions of tempered distributions with values in ℂ ⊗ ℝ_{0,m} [Bra24b, §2, pp. 7–8, §7]: S · T in the coordinates of Chevalley's basis, each coordinate product a genuine product of functions or with a smooth factor; S ∗ T = W when F[W] = F[S] · F[T]; both unique; functions as distributions; 1 · T = T, y · T = yT, ξ · ξ = −1, iξ · iξ = 1, ξ · 1 = ξ, ξ · y = y · ξ = −ρ, ρ · ρ = r², iξ · 2πiy = 2πρ; the Hilbert kernel H = −(2/a_{m+1})U_{−m}, F[H] = iξ, F⁻¹[−ξ] = iH, H ∗ H = δ, δ ∗ T = T, ∂δ ∗ T = ∂T, F⁻¹[x · T] = F⁻¹[x] ∗ F⁻¹[T]; ∂H = H∂ = −(2/a_{m+1})T_{−m−1}, F[H∂] = 2πρ, H ∗ ∂δ = H∂ and H∂ ∗ H∂ = −Δδ (the kernel of (−Δ)^{1/2}, not of (−Δ)^{−1/2}); iξ · 2πy ≠ 2πρ
- `CliffordAnalysis/Distribution/SignumHilbertTransform.lean` — [Bra24b, §§6–7]: the convolutions (ωS) ∗ T = ω(S ∗ T), S ∗ (ωT) = ω(S ∗ T), (ωS) ∗ (ωT) = −S ∗ T and the products with ξ (Definitions 5–6), Examples 21–25, Proposition 9; the Hilbert transform H[T] = H ∗ T (Definition 7) with F[H[T]] = iξ · F[T] (8), H[δ] = H, H[H] = δ, H[H[T]] = T and H[∂T] = ∂H[T] for T with F[T] a function, H[∂δ] = H∂; the Hilbert transform of signumdistributions H[ˢU] = ωH[(−ω)ˢU] (Definition 8), Examples 26–29 and the diagram of p. 24
- `CliffordAnalysis/Distribution/PointSupportClasses.lean` — [Bra24a, §6] (i), (iv), (v) on the full classes of all solutions, for the continuous members (every functional on ℂ ⊗ ℝ_{0,m} gives a continuous scalar distribution): [x⁻¹T] = {S : xS = T} has at most one signum-radial member, [r⁻²T] = {S : r²S = T} at most one radial member homogeneous of degree k − 2 for k ≠ −m + 2 and at most one signum-radial one for k ≠ −m + 1 (m ≥ 2); a continuous null-solution of r² is supported at the origin, vanishes when homogeneous of a degree outside {−m, −m − 1, …}, and is δc when homogeneous of degree −m; ⟨ET, φ⟩ = −⟨T, mφ + Eφ⟩ and Δr² = r²Δ + 4E + 2m on distributions
- `CliffordAnalysis/Distribution/DivisionProblems.lean` — the division problem xS = T: for m ≥ 1 every T has a solution of r²U = T, xS = T and xᵏS = T, a continuous one when T is continuous (through `ClassicalAnalysis/DistributionTheory/NormSqDivision.lean`), and the class [x⁻¹T] is S₀ + [x⁻¹0]; a continuous distribution supported at the origin is ∑_β ∂^βδ c_β, separated by its moments ⟨x^γS, χ⟩; a continuous S solves xS = 0 if and only if S = ∑_β ∂^βδ c_β with ∑_β ξ^β c_β a left monogenic polynomial, and r²S = 0 if and only if that polynomial is harmonic, so the continuous solutions of xS = T are S₀ plus these ([Bra24a, Lemma 1] corrected); for T homogeneous of degree k, [x⁻¹T] has at most one continuous member homogeneous of degree k − 1 if and only if k ∉ {1 − m, −m, −m − 1, …} (m ≥ 2; at k = 1 − m − j the witness Wʲδ, W dual to the monogenic ξ₁ + ξ₂e₂e₁)
- `CliffordAnalysis/Distribution/RadialDerivativeDeltaAgreement.lean` — [Bra18] and [BSV17] agree on the radial derivatives of δ: continuity of δ, ∂ⱼ, xⱼ, constants and sums (`IsContinuousD`), real distributions as scalar ones, (3)'s ∂_r^{2k}δ = (m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏk!)Δᵏδ the value [BSV17]'s relations force, and the continuous radial (signum-radial) members of ∂_r²δ, r⁻¹∂_rδ, (ω∂_r)δ, [∂_rδ] are ½(m + 1)Δδ, −½Δδ, ∂δ, −ω∂δ (m ≥ 2)
- `CliffordAnalysis/Distribution/SphericalCoordinateActions.lean` — [Bra18, §§4, 6–9] on general distributions: Cases 1–2 of §4, x⁻¹T = −(1/k)∂T for T radial homogeneous, ∂_rT = (−∂T)^∨ for T radial (Remark 5), Corollary 1, the entanglement of Example 3, the pair (Γ² − 2(m − 1)Γ + (m − 1)², Γ²), Propositions 8–9 and Corollary 3, the composite actions r(ωT) = xT, r(∂_rT) = ET, r(∂_ωT) = xΓT, ω[∂_rT] = [(ω∂_r)T], ∂_r(∂_rT) ⊆ ∂_r²T (§8), Z*δ = −(m − 1)δ, D∂δ = ½(m + 1)∂²δ
- `CliffordAnalysis/Distribution/RotationInvariance.lean` — [Bra24a, Definition 10] with the rotation group: radial (signum)distributions as the SO(m)-invariant ones, equivalently invariant under the rotations of the coordinate planes; a continuous one is radial iff it is radial in the infinitesimal reading L_{jk}T = 0 of §6; T_λ, ˢU_λ and δ rotation invariant
- `CliffordAnalysis/Distribution/SignumContinuity.lean` — [Bra18, §2; Bra19, §3] signumdistributions as bounded functionals on Ω through W ≅ V (IsSignumDistribution): exactly those whose associated distribution is continuous; T^∨ is one iff T is continuous
- `ClassicalAnalysis/DistributionTheory/RealLineDelta.lean` — [Bra24c, §3]: distributions on the line, `δ`, `δ^{(k)}`, of finite order `k` and pointly supported, `δ(−t) = δ(t)`, `δ(at) = |a|⁻¹δ(t)`, `t δ^{(k+1)} = −(k + 1)δ^{(k)}`, `t^jδ^{(k)}`, the classes `t⁻ʲT` with `t⁻ʲδ^{(k)} ∋ (−1)ʲk!/(k + j)! δ^{(k+j)}`, unique among the homogeneous members of the class `S + ∑_{i<j}cᵢδ^{(i)}`
- `CliffordAnalysis/Distribution/DeltaMultiplication.lean` — [Bra24c, §§2, 4–7]: `x·∂`, `x∧∂`, `∂·x`, `∂∧x` and `x∂ = x·∂ + x∧∂`; `δ(Ax)` for linear automorphisms; `x∂^nδ` and `x^k∂^nδ` in closed form; `xⱼ` and `∂ₖ` on `δ` (Lemmas 2–4, Propositions 1–5, the step of Proposition 3, `x^α∂^βδ = (−1)^{|α|}∏ βⱼ!/(βⱼ − αⱼ)! ∂^{β−α}δ`); the classes `x⁻ᵏT` and `x⁻ᵏ∂ⁿδ` for all parities; Proposition 3's (3) as printed, through the injections `{1, …, p} → {1, …, q}` and their index set (the subsets of `s` indices and the bijections onto the complement), and its case `p = 2`, `q = 4`
- `CliffordAnalysis/Distribution/DeltaRadialCalculus.lean` — [Bra24c, §§9–11]: `∂²ᵏδ` radial and homogeneous, uniqueness on the classes, `(ω∂_r)ⁿ∂ˢδ`, `∂_r^{2k}δ`, `ω∂_r^{2k+1}δ`, `(r⁻¹∂_r)ᵏδ` (Propositions 8–11, Corollaries 3–4), `r⁻¹∂_ω` and `Δ*` on `∂ⁿδ`, the spherical means of `∂ⁿδ` and Lemma 5; [Bra25, Lemmas A5, A8–A9]: `Σ¹[ωφ]` scalar (`Σ¹ⱼ[ωₖφ] = Σ¹ₖ[ωⱼφ]`), `{∂_r^{2ℓ}Σ⁰[φ]}(0) = (−1)^ℓ(2ℓ)!(m + 2ℓ)/C(m, ℓ){∂^{2ℓ}φ}(0)` and `{∂_r^{2ℓ+1}Σ¹[φ]}(0) = (−1)^ℓ(2ℓ + 1)!/C(m, ℓ){∂^{2ℓ+1}φ}(0)`
- `CliffordAnalysis/Distribution/DeltaSignumCalculus.lean` — [Bra24c, §§16–20]: `rδ = 0`, `r∂^{2k+1}δ`, `r∂^{2k+2}δ`, `∂_r` and `ω∂_r^{2k+1}δ`, the signum-partners `ˢ(ω∂_r)`, `ˢr`, `ˢ∂_r`, `D` and `Z` on `ωδ`; the operator `F = x⁻¹(−E − (m − 1))` with `FT = DT` on radial and `FT ∋ ∂T` on signum-radial distributions; §14: `xΓ = (m − 1 − Γ)x`, `r²Z = E(E − 1) + (m − 1)E + Z*` on the class `ZT`, `Z = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Z*` on the classes of distributions and of signumdistributions, `(∂_r²)^∨ = ∂_r²`, `(r⁻¹∂_r)^∨ = r⁻¹∂_r`, `(r⁻²Δ*)^∨ = r⁻²Z*`
- `CliffordAnalysis/Distribution/DeltaRadialQuotients.lean` — [Bra24c, §18]: the classes `r^{−2k}T`, `r^{−2k−1}T` and their signum-partners, Definitions 21–24, `r⁻ᵏ∂ⁿδ` and `r⁻ᵏ∂_rⁿδ` in all four parities
- `CliffordAnalysis/Distribution/DeltaCoordinateQuotients.lean` — [Bra18, Examples 16, 25]: the components `(−xⱼ/r²)` of `x⁻¹ = −x/r²` on `∂^{2ℓ}δ`, `∂^{2ℓ+1}δ` and `∂ₖ∂^{2ℓ}δ`, `xⱼ∂^{2ℓ+3}δ = −∂^{2ℓ+2}δeⱼ + (2ℓ + 2)∂ⱼ∂^{2ℓ+1}δ`, `x⁻¹∂ₖ∂^{2ℓ}δ`, and a member of `dⱼ∂ₖΔˡδ`
- `CliffordAnalysis/Distribution/DiracFundamentalPowers.lean` — [Bra24c, §§21–22, 24]: `E_{2ℓ+2} = T_{−m+2ℓ+2}/(2^ℓℓ!(m − 2)⋯(m − 2ℓ − 2)a_m)` and `E_{2ℓ+1}` with `∂ⁿEₙ = δ` (38), (39) and their Gamma forms, `Dⁿ(ωT) = ω∂ⁿT`, `∂^{−1}δ = E₁`; (50) at `μ = 2ℓ, 2ℓ + 1, −2ℓ − 1, −2ℓ − 2`, the printed exponent of `π` at `μ = −2ℓ − 1` refuted; Definition 33's "applies to all tempered distributions" refuted: no operator commuting with the `∂ⱼ` is a right inverse of `∂` on the tempered distributions, as `∂ⱼ1 = 0`; `E₁ ⋆ φ` for real `φ` in components, its far field `⟨x, (E₁ ⋆ φ)(x)⟩ < 0` for `φ ≥ 0`, `φ ≠ 0`, so that `E₁ ⋆ φ ∉ 𝒟` in general, the printed "for each test function" refuted at `φ = 0`
- `CliffordAnalysis/Distribution/SphericalCoordinateOperators.lean` — [Bra24c, §8]: the Clifford-valued spherical operators at a point off the origin: `∂ = ω∂_r + r⁻¹∂_ω`, `Γ = −ω∂_ω`, `∂_ω = ωΓ` with `Γω = −ωΓ`, `∂_ω = ∑ⱼ∑ₖωⱼeₖL_{jk}`, `∂_{ωⱼ}[ω] = ∂_ω[ωⱼ] = eⱼ − ωⱼω`, `∂_ω[ω] = 1 − m`, `x∂_rad = −E`, `x∂_ang = −Γ`, the four products `∂_rad∂_rad = −∂_r²`, `∂_rad∂_ang`, `∂_ang∂_rad`, `∂_ang∂_ang = r⁻²∂_ω²` summing to `−Δ`, `∂_ω² = ∂_ω·∂_ω + ∂_ω∧∂_ω`, `ω∧∂_ω = ∂_ω∧∂_ω = −Γ`, `Δ* = ω∂_ω − ∂_ω²`; in dimensions 2 and 3 `∂`, `∂_ω = e_θ∂_θ (+ e_φ(1/sin θ)∂_φ)` and `Γ` in polar and spherical coordinates, `−Γ` for `m = 3` in [Bra18]'s form
- `CliffordAnalysis/Distribution/RightDirac.lean` — distributional right Dirac operator
- `CliffordAnalysis/Axial/Basic.lean` — axial functions `a+x b` and CK operators; the splitting `ckPointEquiv : ℝ^{n+1} ≃L ℝ × ℝⁿ`
- `CliffordAnalysis/Axial/CKPointModel.lean` — the CK operator on `ℝ^{n+1}` (`ckPartial`, `ckPointDirac`, `ckPointRightDirac`) and its bridge to `ℝ × ℝⁿ`: `∂₀`, `D`, `∂₀ + D` and monogenicity read through `ckPointEquiv`, which preserves the measure
- `CliffordAnalysis/Axial/Domain.lean` — axial domains are the `O(n)`-invariant sets
- `ClassicalAnalysis/Sphere/AxialDomain.lean` — axial domains `{(x₀, x) : (x₀, |x|²) ∈ U}`: the open `O(n)`-invariant sets
- `CliffordAnalysis/Axial/FueterSceSlice.lean` — Fueter–Sce for holomorphic `α+iβ` off the axis
- `CliffordAnalysis/Axial/RadialVariable.lean` — axial functions `(u(x₀, r) + ω v(x₀, r)) Q(x)` in the radial variable: `Δ` acts as `Δ_z + cD` on `u`, `Δ_z + cD̄` on `v`, and the Vekua-type system of weight `ν` gives monogenicity [PS10, (1)–(2)]; `∂₀` and `∂₀ + ∂ₓ` on `(u + ωv) Q` with no system [PS11, Lemma 3, proof]; the planar `sqPull` chain and `Δ` on `(u + ωv) Q` for `C²` coefficients [PS15, (5)–(6)]
- `CliffordAnalysis/Axial/FueterSceHolomorphic.lean` — Fueter–Sce for intrinsic holomorphic `f`, axis included
- `CliffordAnalysis/Axial/FueterSce.lean` — smooth Fueter–Sce theorem via radial Laplacians
- `CliffordAnalysis/Axial/FueterSceLocal.lean` — Fueter–Sce and Sommen on axial domains
- `CliffordAnalysis/Axial/PolarAxialMonogenic.lean` — axial monogenic functions in polar form off the axis: (A + ωB)P_k(ω) is monogenic iff (A, B) solve the system (II)', and any monogenic function of this form has smooth A, B [DSS92, III.2.1; III.3.1]
- `CliffordAnalysis/Axial/PolarAxialSeries.lean` — power series in x₀: (II)' holds iff the recurrence (III)–(IV) of the coefficients, and smooth sums give monogenic functions [DSS92, III.2.1, (II)'–(IV)]
- `CliffordAnalysis/Axial/Realization.lean` — CK polynomial realization on axial monomials
- `CliffordAnalysis/Axial/RealizationIntertwining.lean` — realization intertwines CK operators; injective
- `CliffordAnalysis/Axial/CKPlaneWaveIntegral.lean` — the CK extension as an integral of monogenic plane waves
- `CliffordAnalysis/Axial/AppellPolynomial.lean` — the Appell polynomials Q_k, generalized CK extensions of x₀ᵏ
- `CliffordAnalysis/Axial/ShiftedAppellSequence.lean` — [Pen13]: **shifted Appell sequences** (monogenic, `½∂̄Mⱼ = jMⱼ₋₁`, `M₀` any monogenic polynomial), a right `ℝ_{0,m}`-module; `½∂̄CK[g] = −∂ₓCK[g] = −CK[∂ₓg]`; the CK extension of polynomial data on `ℝ^{m+1}` with its series; **Lemma 1**: `λₙCK[x^{ν+n}P]`, `λₙ = n!/∏_{s=1}^{n}β(ν + s)`, is a shifted Appell sequence of homogeneous polynomials, with its explicit form; **Theorem 1**: every (homogeneous) monogenic polynomial starts a shifted Appell sequence (`m ≥ 1`); `P = 1`, `ν = 0` gives [DDG23]'s `Q_k`
- `CliffordAnalysis/Axial/AppellPrinted.lean` — the printed Appell polynomials of [DDG23, (4.8)], ∑_j T_j^k x̄^{k−j} x^j, are not monogenic at k = 1; with the bars exchanged they give Q_1
- `CliffordAnalysis/Axial/AppellPochhammer.lean` — the Appell polynomials of [DDG23, (4.8)] in Pochhammer form: ∑_j T_j^k(n) = 1 (Chu–Vandermonde), ∑_j T_j^k x^{k−j} x̄^j = Q_k for every k, and the printed ∑_j T_j^k x̄^{k−j} x^j = Q_k(x₀, −x) is not monogenic for any k ≥ 1, n ≥ 1
- `CliffordAnalysis/Axial/AppellPlaneWave.lean` — Q_k as the mean of the plane waves (x₀ + ⟨x, ω⟩ω)ᵏ
- `CliffordAnalysis/Axial/PlaneWaveMoments.lean` — the plane-wave moments `∫ ⟨x, ω⟩ʲ P_k(ω) dS_ω` (Funk–Hecke) for `k = 0, 1` and for every scalar harmonic `P_k`, `n ≥ 2`: `C(n, j, k)|x|^{j−k}P_k(x)` for `j − k` even, `0` for `j − k` odd; (4.1), (4.2) for the powers of the vector variable; Theorem 4.2 as printed refuted [DG26, Theorem 4.2, (4.1), (4.2), p. 13]
- `CliffordAnalysis/Axial/HarmonicAppellPolynomial.lean` — the harmonic Appell polynomials `P_k = ∑_s T̃_s^k(n) x^{k−s} x̄ˢ`: Lemma 6.2, `(n − 1)P_k = (k + n − 1)Q_k − k x Q_{k−1}`, `ΔP_k = 0`, `P_k` axial and real, the Gegenbauer form `k!/(n − 1)_k |x|ᵏ C_k^{((n−1)/2)}(x₀/|x|)` (the printed argument `x/|x|` refuted), the Riesz potential `|1 − x|^{−(n−1)} = ∑_k (n − 1)_k/k! P_k(x)`, Lemma 6.7, Remark 6.11 [DG26, §6, Definition 6.1, Lemma 6.2, Proposition 6.3, Theorems 6.4–6.5, Proposition 6.6, Lemma 6.7]
- `CliffordAnalysis/Axial/Sommen.lean` — Sommen's generalization for smooth axial data
- `CliffordAnalysis/Axial/AxialExponential.lean` — the axially exponential functions, monogenic eigenfunctions of D
- `CliffordAnalysis/Axial/VectorPowerEigen.lean` — powers x^α of a vector from the axioms (P.1)–(P.2); E_k(−λx)P_k(x) an eigenfunction of ∂ₓ with eigenvalue λ [DSS92, III.2.3–III.2.4]
- `CliffordAnalysis/Axial/EigenExpansion.lean` — eigenfunctions of ∂ₓ degree by degree: E_k(−λx)P = ∑ a_{k,s}λˢxˢP, and every homogeneous eigen-sequence is ∑_{k≤j} a_{k,j−k}λ^{j−k}x^{j−k}P_k with unique P_k [DSS92, III.2.4]
- `ClassicalAnalysis/Sphere/SpecialOrthogonal.lean` — `SO(n)`-invariance suffices for `n ≠ 1`
- `CliffordAnalysis/Axial/SpecialOrthogonalHaar.lean` — `SO(m)` as a compact topological group acting continuously on `ℝᵐ`, its Haar measure of total mass `σ(S^{m−1})`, the rotation average `∫_{SO(m)} H(R⁻¹ω) dR = ∫_{S^{m−1}} H dσ` (`m ≥ 2`) and `∫_{SO(m)}∫₀^∞ h(aR⁻¹ξ) da/a dR = ∫ h(u)/|u|ᵐ du`, polar coordinates for `∫⁻`, the map `Spin(m) → SO(m)`, a section of it and the Haar measure of `Spin(m)` [BS01, §4]
- `CliffordAnalysis/IndependentProofs/FueterSceFromSmooth.lean` — polynomial Fueter–Sce from the smooth theorem

</details>

## Axial functions and the smooth Fueter–Sce theorem

The polynomial Fueter–Sce and Sommen theorems are in
[The Fueter–Sce theorem](ck-and-fueter.md#the-fuetersce-theorem); this section proves them for smooth axial data.

**Axial functions.** The source's theorem is about
`α(x₀,r)+ω β(x₀,r)`, `r = |x|`, `ω = x/r`, which is undefined on the axis.
`CliffordAnalysis/Axial/Basic.lean` writes the same functions as
`F = a(x₀,|x|²)+x b(x₀,|x|²)` (`CliffordAnalysis.smoothAxial`), with real coefficients
`a,b` of `(x₀,s)`, on `ℝ×ℝⁿ` with the operators `∂₀`, `D` of each
slice, `∂₀±D` and `Δ_{n+1} = ∂₀²+Δ` (`CliffordAnalysis.smoothCKDirac`,
`CliffordAnalysis.smoothCKLaplacian`). `F` is `Cᵏ` on all of `ℝ^{n+1}`, the axis included,
when `a` and `b` are (`CliffordAnalysis.contDiff_ckCoordinates_smoothAxial`), and off the axis it is
the source's form with `α = a(x₀,r²)` even and `β = r b(x₀,r²)` odd in `r`
(`CliffordAnalysis.smoothAxial_apply_eq_omega`). With `s = |x|²` and `C¹`, respectively `C²`,
coefficients,

```math
(\partial_0+D)F=(\partial_0a-n\,b-2s\,\partial_sb)+x\,(\partial_0b+2\,\partial_sa),
```

```math
\Delta_{n+1}F=(\partial_0^2a+2n\,\partial_sa+4s\,\partial_s^2a)+x\,(\partial_0^2b+(2n+4)\,\partial_sb+4s\,\partial_s^2b)
```

(`CliffordAnalysis.smoothCKDirac_smoothAxial`, `CliffordAnalysis.smoothCKLaplacian_smoothAxial`, and
`CliffordAnalysis.smoothCKConjugateDirac_smoothAxial` for `∂₀−D`). If
`∂₀a = b+2s ∂ₛb` and `∂₀b = −2 ∂ₛa`, then `α+iβ` satisfies the
Cauchy–Riemann equations (`CliffordAnalysis.axial_cauchyRiemann`) and
`(∂₀+D)F = −(n−1) b` (`CliffordAnalysis.smoothCKDirac_smoothAxial_of_cauchyRiemann`).
`CliffordAnalysis/Axial/Realization.lean` realizes CK
polynomials as functions of `(x₀,x)` and checks both formulas against the index shifts on the
axial monomials, where `x₀ᵃx^{2k}` and `x₀ᵃx^{2k+1}` are the axial functions with coefficients
`x₀ᵃ(−s)ᵏ` (`CliffordAnalysis.smoothCKDirac_ckRealize_ckAxialMonomial`,
`CliffordAnalysis.smoothCKLaplacian_ckRealize_ckAxialMonomial`).

**The analytic theorem.** For odd `n = 2m+1` and `C^∞` coefficients with
`∂₀a = b+2s ∂ₛb` and `∂₀b = −2 ∂ₛa`,

```math
(\partial_0+D)\,\Delta_{n+1}^m F=0,\qquad \Delta_{n+1}^m F=4^m\,m!\,\bigl(\partial_s^ma+x\,\partial_s^mb\bigr)
```

on all of `ℝ^{n+1}`, the axis included
(`CliffordAnalysis.smoothCKDirac_smoothCKLaplacian_iterate_smoothAxial`,
`CliffordAnalysis.smoothCKLaplacian_iterate_smoothAxial_odd`, `CliffordAnalysis/Axial/FueterSce.lean`)
— [DDG23, (1.2), p. 2, and Theorem 3.2, p. 8] on `ℝ^{n+1}` for `f` given through `a` and
`b`; with `ℓ = (1/r) ∂ᵣ = 2 ∂ₛ` the closed form is
`2ᵐm! (ℓᵐα+ω r ℓᵐ(β/r))`. On
axial functions `Δ_{n+1}` acts through the radial Laplacians
`L_ν = ∂₀²+2ν ∂ₛ+4s ∂ₛ²`, as `Lₙ` on `a` and `L_{n+2}` on `b`
(`CliffordAnalysis.smoothCKLaplacian_smoothAxial_eq_axialRadialLaplacian`). Under the axial
Cauchy–Riemann system of weight `c`, `∂₀a = c b+2s ∂ₛb`, `∂₀b = −2 ∂ₛa`
(`CliffordAnalysis.AxialCauchyRiemann`),
`L_{ν}a = 2(ν−c) ∂ₛa` and `L_{ν}b = 2(ν−c−2) ∂ₛb`
(`CliffordAnalysis.axialRadialLaplacian_fst_of_axialCauchyRiemann`,
`CliffordAnalysis.axialRadialLaplacian_snd_of_axialCauchyRiemann`); `∂ₛ` raises the weight by
two (`CliffordAnalysis.AxialCauchyRiemann.radialShift`); and
`(∂₀+D)F = (c−n) b`, so weight `n` is monogenicity
(`CliffordAnalysis.smoothCKDirac_smoothAxial_of_axialCauchyRiemann`). Holomorphic is weight `1`.
Also `Lₙᵐ b = 0`, i.e.
`Δ_{n+1}ᵐ b(x₀,|x|²) = 0` for `m ≥ 1`
(`CliffordAnalysis.smoothCKLaplacian_iterate_smoothAxial_scalar`).

**Sommen's generalization for smooth axial functions.** For `Q` smooth monogenic with Euler
eigenvalue `λ`, `∂₀` and `D` act on `(a+x b) Q` as on axial functions in
dimension `n+2λ`:
`D((a+x b)Q) = ((−(n+2λ)b−2s ∂ₛb)+x 2∂ₛa)Q`
(`CliffordAnalysis.smoothCKSpatialDirac_smoothAxialMul`); so
`Δ_{n+1}((a+x b)Q) = (L_{n+2λ}a+x L_{n+2λ+2}b) Q`
(`CliffordAnalysis.smoothCKLaplacian_smoothAxialMul`) and weight `n+2λ` is monogenicity of
`(a+x b)Q` (`CliffordAnalysis.smoothCKDirac_smoothAxialMul_of_axialCauchyRiemann`). For odd
`n = 2m+1`, `Pₖ` homogeneous monogenic of degree `k` and holomorphic coefficients as above,

```math
(\partial_0+D)\,\Delta_{n+1}^{k+m}\bigl[(a+x\,b)P_k\bigr]=0,\qquad \Delta_{n+1}^{k+m}\bigl[(a+x\,b)P_k\bigr]=4^{k+m}(k+m)!\,\bigl(\partial_s^{k+m}a+x\,\partial_s^{k+m}b\bigr)P_k
```

on all of `ℝ^{n+1}`
(`CliffordAnalysis.smoothCKDirac_smoothCKLaplacian_iterate_smoothAxialMul_polynomial`,
`CliffordAnalysis.smoothCKLaplacian_iterate_smoothAxialMul_odd`,
`CliffordAnalysis/Axial/Sommen.lean`) — [Som00, Theorem 1, p. 900] for `f` given through
`a` and `b`, by the route of its §3, p. 901. At `k = 0` it is the theorem above.

**Axially exponential functions** [DSS92, III.2.4, pp. 326–327]. For `Pₖ` a homogeneous monogenic polynomial of
degree `k` and `ν = n+2k ≥ 1`, `e^{x₀}(α(|x|²)−2x α′(|x|²))Pₖ(x)` is monogenic on
`ℝ^{n+1}`, with `α(s) = ∑ᵢ(−s)ⁱ/(4ⁱi! (ν/2)ᵢ)` the entire solution of Bessel's equation
`α+2να′+4sα′′ = 0` with `α(0) = 1`, and is an eigenfunction of `D` with eigenvalue `−1`
(`CliffordAnalysis.smoothCKDirac_axialExponential`, `CliffordAnalysis.smoothCKSpatialDirac_axialExponential`,
`CliffordAnalysis.axialExpCoeff_ode`, `CliffordAnalysis/Axial/AxialExponential.lean`), and scaled, `Eₖ(−λx)Pₖ(x)` is an eigenfunction with eigenvalue `λ` for every real `λ ≠ 0`, beside the powers
`xᵅ = ρᵅ(cos(πα/2)+ω sin(πα/2))`, the continuous solutions of `p_{α}pᵦ = p_{α+β}`, `p₁ = x` [DSS92, III.2.3–III.2.4,
pp. 317–327] (`CliffordAnalysis.smoothDirac_axialEigenfunction`, `CliffordAnalysis.exists_eq_vectorPowerBranch_of_continuous`, `CliffordAnalysis/Axial/VectorPowerEigen.lean`); power series with coefficients
summable against every `Rⁱ` are smooth and differentiated termwise
(`CliffordAnalysis.contDiff_entirePowerSeries`, `CliffordAnalysis.hasDerivAt_entirePowerSeries`).

**On axially symmetric open sets.** For an open set `U` of the `(x₀,s)`-plane and
`Ω = {(x₀,x):(x₀,|x|²) ∈ U}` (`ClassicalAnalysis.axialDomain`), both theorems hold on
`Ω` for `a`, `b` smooth on `U` with the Cauchy–Riemann equations on `U` only
(`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial`,
`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial`,
with the closed forms on `Ω`, `CliffordAnalysis/Axial/FueterSceLocal.lean`) — [DDG23,
Theorem 3.2, p. 8] on its axially symmetric domains, which are of this form. Monogenic on
`Ω` is `CliffordAnalysis.SmoothCKMonogenicOnNhd`, `Smooth/Local.lean`'s pointwise notion
for `∂₀+D`: smooth at, and annihilated at, every point of `Ω`.

**On rotation-invariant open sets.** For `n ≥ 1` a set `Ω ⊆ ℝ×ℝⁿ`
is invariant under `(x₀,x) ↦ (x₀,Ax)` for all `A ∈ O(n)` if and only if membership of
`(x₀,x)` depends only on `x₀` and `|x|`
(`ClassicalAnalysis.orthogonalInvariant_iff_axiallySymmetric`,
`CliffordAnalysis/Axial/Domain.lean`), and then
`Ω = {(x₀,x):(x₀,|x|²) ∈ U}` for the profile `U = {(u,s):(u,√s e₁) ∈ Ω}`,
open when `Ω` is (`ClassicalAnalysis.axialDomain_axialProfile`,
`ClassicalAnalysis.isOpen_axialProfile`). So the open sets above are exactly the open
`O(n)`-invariant ones (`ClassicalAnalysis.exists_isOpen_axialDomain_eq_iff`, every `n`; at
`n = 0` every set is of this form), and both theorems hold on every open `O(n)`-invariant
`Ω` for `a`, `b` given on its profile
(`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial_of_invariant`,
`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial_of_invariant`).
For `n ≠ 1` the rotations suffice
(`ClassicalAnalysis.specialOrthogonalInvariant_iff_axiallySymmetric`,
`ClassicalAnalysis.exists_isOpen_axialDomain_eq_iff_specialOrthogonal`,
`ClassicalAnalysis/Sphere/SpecialOrthogonal.lean`). For `n = 1`, `SO(1) = {1}` and the open
half-space `{(x₀,x):x > 0}` is `SO(1)`-invariant but not axially symmetric
(`ClassicalAnalysis.exists_specialOrthogonalInvariant_not_axiallySymmetric`). From a holomorphic
`α+iβ`: off the axis the slice function `α(x₀,|x|)+(x/|x|)β(x₀,|x|)` is axial with
`a(t,s) = α(t,√s)`, `b(t,s) = β(t,√s)/√s`, and the Cauchy–Riemann equations for `α`,
`β` become the axial ones, so for `n = 2m+1`, `Δᵐ` of it is monogenic on every open
`O(n)`-invariant set missing the axis [DDG23, Theorems 3.2–3.3, pp. 8–9]
(`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_slice`,
`CliffordAnalysis.axialCauchyRiemann_sliceA_sliceB`, `CliffordAnalysis/Axial/FueterSceSlice.lean`). For `f`
holomorphic on an open `D ⊆ ℂ` with `f(z̄) = conj(f(z))` the axis is included: with
`w² = −s`, `a(t,s) = Re ½(f(t+w)+f(t−w))` and `b(t,s) = Re((f(t+w)−f(t−w))/(2w))`
are integrals over a circle `|z| = R` of kernels `z/(z²+s)`, `1/(z²+s)` smooth in `(t,s)`, hence smooth
across `s = 0`, and satisfy the axial Cauchy–Riemann equations there by continuity; so for `n = 2m+1`,
`Δᵐ` of the slice function of `f` (`Re f(x₀)` on the axis) is monogenic on
`{x₀+x:x₀±i|x| ∈ D}` [DDG23, Theorems 3.2–3.3, pp. 8–9]
(`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic`,
`CliffordAnalysis.contDiffOn_holA_holB`, `CliffordAnalysis.holA_holB_cauchyRiemann`,
`CliffordAnalysis/Axial/FueterSceHolomorphic.lean`). The same data give **Sommen's generalization**, `Δ^{k+m}[F Pₖ]` monogenic there for `Pₖ` homogeneous monogenic of degree `k` [Som00, Theorem 1, p. 900] (`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphicMul_polynomial`). Off the axis, in the variables
`(x₀, r)` and for `f = u + iv` on an open set `Ξ` of the upper half plane, `Δ` acts on `(u + ωv)Pₖ` as `Δ_z + (2k + n − 1)D` on `u`
and `Δ_z + (2k + n − 1)D̄` on `v`, `D = (1/r)∂ᵣ`, `D̄ = ∂ᵣ(·/r)` [PS10, Lemma 2, (1)–(2), pp. 4–5]
(`CliffordAnalysis.smoothCKLaplacian_iterate_radialAxialMul`, `CliffordAnalysis/Axial/RadialVariable.lean`); so **the higher-order
Fueter theorem** holds: if `∂_z̄Δ_zᵖ f = 0`, then `Δ^{p+k+m}[(u + ωv)Pₖ]` is monogenic on `{x : (x₀, |x|) ∈ Ξ}` [PS10, Theorem 2, p. 6]
(`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_radialAxialMul`), and **Fueter's theorem with a monogenic factor
`Pₖ(x₀, x)`** of `ℝ^{n+1}`: `Δ^{k+m}[(u + ωv)Pₖ(x₀, x)]` monogenic for `f` holomorphic [PS10, Theorem 5, p. 8]
(`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic_mul_ckRealize`,
`CliffordAnalysis/GeneralizedPower/FueterHigherOrder.lean`; the planar algebra in `ClassicalAnalysis/Calculus/PlanarVekua.lean` and
`ClassicalAnalysis/Calculus/PlanarPolyanalytic.lean`). For **biregular functions** of two variables `x`, `y` of `ℝ^{n+1}`, `n` odd, and `u₁ + iv₁`,
`u₂ + iv₂` holomorphic in `z₁`, `u₁ + iu₂`, `v₁ + iv₂` holomorphic in `z₂`,
`Δₓ^{k+m}Δ_y^{l+m}(u₁Pₖ,ₗ + v₁ωPₖ,ₗ + u₂Pₖ,ₗν + v₂ωPₖ,ₗν)` is biregular for `Pₖ,ₗ` homogeneous biregular [PS11, Theorem 2, p. 9]
(`CliffordAnalysis.isCKBiregular_biLaplacian_iterate_biRadialMul`, `CliffordAnalysis/GeneralizedPower/BiregularFueter.lean`). On `ℝᵖ ⊕ ℝ^q`, `p ≥ 3`, `q` odd, for `h = u + iv`
holomorphic on an open set of the upper half plane invariant under `(r, ρ) ↦ (rt, ρ)`, `|t| ≤ 1`, and `Pₖ`, `Pℓ` homogeneous monogenic, `Pₖ` with even values,
**the Fueter–Funk–Hecke function** `Ft_{p,q}[h, Pₖ, Pℓ] = (Δₓ + Δ_y)^{ℓ+(q−1)/2}[(A(r, ρ) − ων B(r, ρ)) Pₖ(x) Pℓ(y)]`, `A`, `B` the Funk–Hecke
transforms (7), (8) of `u`, `v`, is monogenic on `{(x, y) : (|x|, |y|) ∈ Ξ}` [PS15, Theorem 4, p. 8] (`CliffordAnalysis.smoothMonogenicOnNhd_fueterFunkHecke`,
`CliffordAnalysis/Polyaxial/FueterFunkHecke.lean`), of the form `(M + ωνN) Pₖ Pℓ` with a Vekua-type system [PS15, Remark 2, p. 10]
(`CliffordAnalysis.exists_vekua_fueterFunkHecke`, `CliffordAnalysis/Polyaxial/BiaxialDirac.lean`); for `h = zⁿ` it is `H(x, y) Pₖ Pℓ`, `H` homogeneous of
degree `n − (k + 2ℓ + q − 1)` [PS15, p. 11] (`CliffordAnalysis.fueterFunkHecke_pow_eqOn`, `CliffordAnalysis/Polyaxial/FueterFunkHeckePower.lean`). For `p`, `q` odd and `w = u + iv`
of class `C^{2μ+1}` with `∂_zΔ^μ w = 0` on an open `Ξ` of the quadrant, **`Ft^{μ,±}_{p,q}[w, Pₖ, Pℓ] = Δ^{μ+k+ℓ+(m−2)/2}[(u + ωνv) Pₖ Pℓ]`**, resp. `[(ωu + νv) Pₖ Pℓ]`, is monogenic
[PSS17, Theorem 3, p. 7] (`CliffordAnalysis.smoothMonogenicOnNhd_biaxialFueterPlus`, `CliffordAnalysis/Polyaxial/BiaxialFueter.lean`), and for `w` antiholomorphic the same holds with `Pₖ`, `Pℓ`
homogeneous only [PSS17, Theorem 5, p. 8] (`CliffordAnalysis.smoothMonogenicOnNhd_biaxialFueter_homogeneous`, `CliffordAnalysis/Polyaxial/BiaxialFueterHomogeneous.lean`). For `Pₖ,ₗ` homogeneous two-sided monogenic of degree `k` with `l`-vector values and `A₁`, `A₂`, `A₃` of class `C¹` on an open `Ξ` of the half plane solving the
overdetermined Vekua-type system (5), **`A₁Pₖ,ₗ + A₂xPₖ,ₗ + A₂Pₖ,ₗx + A₃xPₖ,ₗx` is two-sided monogenic** in `{(x₀, x) : (x₀, |x|) ∈ Ξ}` [PS12, Proposition 1, p. 5]
(`CliffordAnalysis.isTwoSidedMonogenic_twoSidedAxialMul`, `CliffordAnalysis/GeneralizedPower/TwoSidedAxial.lean`), and so is `exp(x₀)(a₁Pₖ,ₗ + a₂xPₖ,ₗ + a₂Pₖ,ₗx + a₃xPₖ,ₗx)`
off the axis for `a₂ = r^{−ν}Z_ν`, `a₃ = r^{−ν−1}Z_{ν+1}`, `ν = k + m/2`, `Z` any family with the Bessel recurrences, `C₁J + C₂Y` [PS12, Proposition 2, p. 6]
(`CliffordAnalysis.isTwoSidedMonogenic_exp_cylinder`, `CliffordAnalysis.isTwoSidedMonogenic_exp_besselJ_besselY`; the systems in `ClassicalAnalysis/Calculus/TwoSidedVekua.lean`, the Bessel solution in
`ClassicalAnalysis/SpecialFunctions/CylinderVekua.lean`). The Fueter–Sce function `Δᵐ F` is **a multiple of the generalized CK extension of `f^{(2m)}`**:
`Δᵐ[f(x₀+x)] = γₘ GCK[f^{(2m)}]` near the axis, `γₘ = (−4)ᵐ(m!)²/(2m)! = (−1)ᵐ(2m)!!/(2m−1)!!`
`= (−1)^{(1−n)/2}2^{n−1}Γ((n+1)/2)²/(n−1)!`
[DDG23, Theorem 4.2, pp. 9–10; Remark 4.8, p. 13] (`CliffordAnalysis.eqOn_smoothCKLaplacian_iterate_holomorphic_generalizedCKAnalytic`,
`CliffordAnalysis.fueterSceConst_eq`, `CliffordAnalysis.fueterSceConst_eq_Gamma`, `CliffordAnalysis/GeneralizedPower/FueterSceGeneralizedCK.lean`): the axial Cauchy–Riemann system gives
`∂ₜ²∂ₛʲa = −(4j+2)∂ₛ^{j+1}a−4s ∂ₛ^{j+2}a`, so on the axis
`∂ₛʲa = (−1)ʲ Re f^{(2j)}/∏_{i<j}(4i+2)`, and `Δᵐ(a+xb) = 4ᵐm!(∂ₛᵐa+x ∂ₛᵐb)` is axial
monogenic, the generalized CK extension of its values on the axis. In the radius `r = |x|`, with `α = a(x₀,r²)` and
`β = r b(x₀,r²)`, that is the source's Lemma 4.1, `Δᵐ[α+ωβ] = (n−1)!! ((1/r)∂ᵣ)ᵐα+ω (n−1)!! (∂ᵣ(1/r))ᵐβ`
(`CliffordAnalysis.smoothCKLaplacian_iterate_slice`, `CliffordAnalysis/CKSmooth/FueterSceSlice.lean`). With the plane wave decomposition this is
[DDG23, Theorem 5.3, p. 16] for odd `n`, `σ Δᵐ[f(x₀+x)] = γₘ∫f^{(2m)}(x₀+⟨x,ω⟩ω) dσ(ω)`
(`CliffordAnalysis.integral_planeWave_eq_smoothCKLaplacian_iterate_holomorphic`).

**The monogenic monomials of negative order as generalized CK extensions** [DDG23, Definition 4.3, p. 10, and
Proposition 4.6 (4.3), pp. 11–12]: the Cauchy kernel `x̄/|x|^{n+1} = a+x b`, `a = x₀ρ^{−(n+1)/2}`,
`b = −ρ^{−(n+1)/2}`, `ρ = x₀²+|x|²`, solves the axial Cauchy–Riemann system, so it is monogenic off the origin
(`CliffordAnalysis.smoothCKMonogenicOnNhd_ckCauchyKernel`); near every axis point `t₀ ≠ 0` it is the generalized CK
extension of `sgn(x₀)|x₀|^{−n}`, and by the Appell property so are its derivatives,
`∂₀ʲ(x̄/|x|^{n+1}) = GCK[(sgn(x₀)|x₀|^{−n})^{(j)}]`, `n ≥ 1`
(`CliffordAnalysis.eqOn_iterate_smoothCKTimeDerivative_ckCauchyKernel`, `CliffordAnalysis/GeneralizedPower/GeneralizedCKCauchyKernel.lean`).
With the plane wave decomposition of the generalized CK extension, for `f` holomorphic on a disc about a real `t₀`
with real derivatives there, `∫ψ_ω(f(x₀−i⟨x,ω⟩)) dσ(ω) = σ GCK[f|_ℝ]`,
`ψ_ω(i) = −ω` (`CliffordAnalysis.integral_planeWave_holomorphic_eq_generalizedCKAnalytic`), this gives the plane wave
decomposition of the Cauchy kernel [DDG23, Remark 5.5, p. 16]:
`x̄/|x|^{n+1} = sgn(x₀)^{n+1}σ⁻¹∫(x₀+⟨x,ω⟩ω)^{−n} dσ(ω)` near every axis point
`t₀ ≠ 0` (`CliffordAnalysis.integral_planeWave_ckCauchyKernel`, `CliffordAnalysis/GeneralizedPower/GeneralizedCKCauchyPlaneWave.lean`), by the identity theorem on the
whole half spaces `x₀ ≠ 0`, Sommen's decomposition [Som88, Corollary 1] (`CliffordAnalysis.integral_planeWave_ckCauchyKernel_of_ne_zero`,
`CliffordAnalysis.integral_planeWave_iterate_ckCauchyKernel_of_ne_zero` for the derivatives, `CliffordAnalysis/GeneralizedPower/PlaneWaveGlobal.lean`), with Sommen's constant
`(m−1)!/(2(2π)ᵐ) = 1/(σ(S^{m−1}) ω_{m+1})` (`CliffordAnalysis.factorial_div_two_pi_pow_eq_inv_sphereMeasure`), and for its
derivatives, the monogenic monomials of negative order,
`∏_{i<j}(−n−i)∫(x₀+⟨x,ω⟩ω)^{−n−j} dσ(ω) = sgn(x₀)^{n+1}σ ∂₀ʲ(x̄/|x|^{n+1})`
(`CliffordAnalysis.integral_planeWave_iterate_ckCauchyKernel`, `CliffordAnalysis/GeneralizedPower/GeneralizedCKMonomialPlaneWave.lean`); and Theorem 5.3 in the
source's form, `γₘ∫f^{(2m)}(x₀+⟨x,ω⟩ω) dσ(ω) = σ Δᵐ[f(x₀+x)]` near the axis, `n = 2m+1`
(`CliffordAnalysis.smul_integral_planeWave_iteratedDeriv_eq_smoothCKLaplacian_iterate`), by the identity theorem on every connected domain meeting
the axis whose plane-wave points stay in `D`, the whole ball `(x₀−c)²+|x|² < R²` for the disc `|z−c| < R`
(`CliffordAnalysis.smul_integral_planeWave_iteratedDeriv_eqOn_smoothCKLaplacian_iterate`,
`CliffordAnalysis.smul_integral_planeWave_iteratedDeriv_eq_smoothCKLaplacian_iterate_of_ball`, `CliffordAnalysis/GeneralizedPower/PlaneWaveGlobal.lean`).
Likewise `σ⁻¹∫ψ_ω(f(x₀−i⟨x,ω⟩)) dσ(ω)` is monogenic on the whole ball `(x₀−c)²+|x|² < R²` for `f` holomorphic on
`|z−c| < R`, `c` real, so it continues `GCK[Re f|_ℝ]` from `|x₀−c|+|x| < R` [DDG23, Theorem 5.2]
(`CliffordAnalysis.smoothCKMonogenicOnNhd_integral_planeWave_of_ball`).
Together with the Fueter–Sce map as a generalized CK extension this gives [DDG23, Theorem 4.4, p. 11] on negative powers
for odd `n = 2m+1`: near every axis point `t₀ ≠ 0`,
`Δᵐ[(x₀+x)^{−(j+1)}] = (−4)ᵐ(m!)² (−1)ʲ/j! ∂₀ʲ(x̄/|x|^{n+1})`, where `(x₀+x)^{−(j+1)}` is the slice
function of `z^{−(j+1)}`, inverse to `(x₀+x)^{j+1}` off the origin (`CliffordAnalysis.eqOn_smoothCKLaplacian_iterate_zpow_neg`,
`CliffordAnalysis.smoothAxial_holA_holB_zpow_neg_mul_pow`, `CliffordAnalysis/GeneralizedPower/FueterSceNegativePower.lean`).

**The Kelvin inversion of `∂₀+D`** [DDG23, (3.2), p. 8, and Lemma 4.5 i), p. 11]: for
`I f(x) = x̄/|x|^{n+1} f(x̄/|x|²)`, off the origin
`(∂₀+D)(I f)(x) = −|x|^{−n−3} x ((∂₀+D)f)(x̄/|x|²)`, so `I` carries monogenic functions to monogenic
functions, `I1` is the Cauchy kernel, and `I` and `x ↦ x̄/|x|²` are involutions (`CliffordAnalysis.smoothCKDirac_ckInversion_apply`,
`CliffordAnalysis.SmoothCKMonogenicOnNhd.ckInversion`, `CliffordAnalysis.ckInversion_ckInversion`, `CliffordAnalysis/GeneralizedPower/CKInversion.lean`); it
sends functions homogeneous of degree `s` to functions homogeneous of degree `−n−s` (`CliffordAnalysis.ckInversion_smul`). For `Pₖ` homogeneous
monogenic in `x`, `I[Pₖ] = (−1)ᵏEₖ` with the generalized Cauchy kernel `Eₖ(x) = x̄Pₖ(x)/|x|^{n+1+2k}` [DSS92, III.3.1], monogenic
off the origin and homogeneous of degree `−(n+k)` (`CliffordAnalysis.ckInversion_cliffordPolynomialRealize_snd`,
`CliffordAnalysis.smoothCKMonogenicOnNhd_generalizedCauchyKernel`, `CliffordAnalysis.generalizedCauchyKernel_smul`, `CliffordAnalysis/GeneralizedPower/GeneralizedCauchyKernel.lean`); integrated along the axis
against a continuous density `f` on `[0,R]`, `∫₀^{R}f(t)Eₖ(x₀±t,x) dt` is monogenic off the segment `{(∓t,0) | 0 ≤ t ≤ R}`, the Cauchy type
integral of [DSS92, III.3.1] (`CliffordAnalysis.smoothCKMonogenicOnNhd_cauchyTypeIntegral`, from `CliffordAnalysis.smoothCKMonogenicOnNhd_integral_shift`,
`CliffordAnalysis/GeneralizedPower/CauchyTypeIntegral.lean`); for `f` with a continuous derivative,
`±∂₀∫₀^{R}f(t)Eₖ(x₀±t,x) dt = f(R)Eₖ(x₀±R,x)−f(0)Eₖ(x)−∫₀^{R}f′(t)Eₖ(x₀±t,x) dt` and `D = −∂₀` on it, the source's (3.2) with
the boundary terms, and `f = 1` gives its generalized logarithm (`CliffordAnalysis.smul_smoothCKTimeDerivative_cauchyTypeIntegral`,
`CliffordAnalysis.smul_smoothCKSpatialDirac_cauchyTypeIntegral`, `CliffordAnalysis.smul_smoothCKTimeDerivative_cauchyTypeIntegral_one`). Against `tᵅ` on the whole
half line, `−1 < α < n+2k−1`, the integral `∫₀^{∞}tᵅEₖ(x₀+t,x) dt` is monogenic off `{(x₀,0) | x₀ ≤ 0}`, by Weierstrass' theorem
on its truncations, and for `n ≥ 2` equals `σ(α+1) CK(|x|^{α+1−n−2k}Pₖ)−σ(α) CK(x|x|^{α−n−2k}Pₖ)` on
`{|x₀| < |x|}`, `σ(β) = Γ((β+1)/2)Γ(a−(β+1)/2)/(2Γ(a))`, `a = (n+1)/2+k`: the integral representation of the
generalized powers [DSS92, III.3.2, (3.4)–(3.7), pp. 334–335] (`CliffordAnalysis.smoothCKMonogenicOnNhd_generalizedPowerIntegral`,
`CliffordAnalysis.eqOn_generalizedPowerIntegral`, `CliffordAnalysis/GeneralizedPower/Integral.lean`), and for `0 < α < n+2k−1` it satisfies the recursion
`∂₀Λ_α = −αΛ_{α−1}` on `{|x₀| < |x|}` [DSS92, III.3.2, p. 334], by the derivatives of the generalized powers and
`σ(α+1)(n+2k−1−α) = α σ(α−1)` (`CliffordAnalysis.eqOn_smoothCKTimeDerivative_generalizedPowerIntegral`). Along the other half line,
`Λ⁻_α(x) = ∫₀^{∞}tᵅEₖ(x₀−t,x) dt = (−1)^{k+1}Λ_α(−x)` equals
`−σ(α+1) CK(|x|^{α+1−n−2k}Pₖ)−σ(α) CK(x|x|^{α−n−2k}Pₖ)` on `{|x₀| < |x|}`, by the parity of the
generalized powers, and the inversion exchanges the two integrals, `Λ⁻_{n−2+2k−α} = JΛ_α`, by (2.11) and
`σ(n−1+2k−β) = σ(β)` [DSS92, III.3.2, pp. 335–336] (`CliffordAnalysis.eqOn_generalizedPowerIntegralNeg`,
`CliffordAnalysis.eqOn_generalizedPowerIntegralNeg_ckReflectedInversion`, `CliffordAnalysis/GeneralizedPower/IntegralInversion.lean`). The recursion (3.5) continues `Λ_α` to
every real `α < n+2k−1`, monogenic off the half line, with (3.7) off the integers `≤ −1`, and its residues are the generalized powers,
`(α+2l+1)Λ_α → −ρₗ CK(x|x|^{−n−2k−2l−1}Pₖ)`, `(α+2l+2)Λ_α → ρₗ CK(|x|^{−n−2k−2l−1}Pₖ)`, `ρₗ = (−1)ˡΓ(a+l)/(l! Γ(a))`
[DSS92, III.3.2, pp. 334–335], the source's `σₗ` corrected (`CliffordAnalysis.tendsto_mul_generalizedPowerIntegralCont_odd`, `CliffordAnalysis/GeneralizedPower/IntegralContinuation.lean`). The difference and the sum of the two
integrals isolate the generalized powers, `CK(|x|^{β+1−n−2k}Pₖ) = (Λᵦ−Λ⁻ᵦ)/(2σ(β+1))` and
`CK(x|x|^{β−n−2k}Pₖ) = −(Λᵦ+Λ⁻ᵦ)/(2σ(β))`, so `CK(|x|ᵞPₖ)`, `−n−2k < γ < 0`, and `CK(x|x|ᵞPₖ)`,
`−n−2k−1 < γ < −1`, continue monogenically from the cone to `{x ≠ 0}`, and by `∂₀² CK(|x|ᵅPₖ) = −α(n+2k+α−2) CK(|x|^{α−2}Pₖ)`
so do the inner powers for every `γ < 0` and the outer ones for every `γ < −1` off two lattices; the inversion `J` carries these to
every real exponent off `{−n−2k−2i}∪{2i+1}` (inner) and `{−n−2k−2−2i}∪{2i−1}` (outer) (`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower_of_ne`,
`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower_of_ne`, unique by `CliffordAnalysis.eqOn_compl_axis_of_eqOn_generalizedPowerDomain`, `CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower_of_neg`,
`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower_of_lt`, `CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eqOn_innerGeneralizedPower`,
`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eqOn_outerGeneralizedPower`, `CliffordAnalysis/GeneralizedPower/Continuation.lean`). The proof is direct, as for
`D` alone: the product rule, `(∂₀+D)E = 0`, the Jacobian of the inversion and the Clifford identities
`x̄−2x₀ = −x`, `eⱼx̄−2xⱼ = x eⱼ`. The inversion keeps the axial form and axial monogenicity [DDG23, Lemma 4.5 i)], in every degree `k` up to the factor
`(−1)ᵏ|x|^{−2k}` (`CliffordAnalysis.smoothCKMonogenicOnNhd_smoothAxial_kelvin`, `CliffordAnalysis.ckInversion_smoothAxialMul`), so near every axis point `t₀ ≠ 0`
it carries generalized CK extensions to generalized CK extensions [DDG23, Lemma 4.5 ii), p. 11],
`I GCK[f₀] = GCK[sgn(x₀)^{n+1}x₀^{−n}f₀(1/x₀)]` (`CliffordAnalysis.eqOn_ckInversion_generalizedCKAnalytic`), and the
monogenic monomials of positive order are those of [DDG23, Proposition 4.6 (4.4), p. 12]:
`I[∂₀ʲ(x̄/|x|^{n+1})] = ∏_{i<j}(−n−i) GCK[x₀ʲ]`
(`CliffordAnalysis.eqOn_ckInversion_iterate_ckCauchyKernel`, `CliffordAnalysis/GeneralizedPower/GeneralizedCKKelvin.lean`).
On nonnegative powers, for odd `n = 2m+1`, the slice function of `z^ℓ` is `(x₀+x)^ℓ`, `GCK[x₀ᵏ]` is the
CK–Appell polynomial `Qₖ`, and near every axis point `Δᵐ[(x₀+x)^ℓ] = γₘ∏_{i<2m}(ℓ−i) Q_{ℓ−2m}`, which
vanishes for `ℓ ≤ n−2` [DDG23, Theorem 4.4, p. 11] (`CliffordAnalysis.eqOn_smoothCKLaplacian_iterate_pow`,
`CliffordAnalysis.eqOn_smoothCKLaplacian_iterate_pow_zero`, `CliffordAnalysis.generalizedCKAnalytic_pow_smul_one`,
`CliffordAnalysis/GeneralizedPower/FueterScePositivePower.lean`); with the negative powers this is the theorem for odd `n` and every `ℓ ∈ ℤ`.
By the identity theorem these identities hold on all of `ℝ^{n+1}`, for `ℓ ≥ 0`, and on the connected `ℝ^{n+1}∖{0}`,
for `ℓ < 0` and for `I[∂₀ʲ(x̄/|x|^{n+1})] = ∏_{i<j}(−n−i) Qⱼ`, a polynomial, and so by `I² = id` the Kelvin inversions of the `Qⱼ` are the `∂₀ʲ(x̄/|x|^{n+1})` up to constants (`CliffordAnalysis.smoothCKLaplacian_iterate_pow_eq`, `CliffordAnalysis.eqOn_ckInversion_ckAppellPolynomial`,
`CliffordAnalysis.eqOn_smoothCKLaplacian_iterate_zpow_neg_global`, `CliffordAnalysis.eqOn_ckInversion_iterate_ckCauchyKernel_global`,
`CliffordAnalysis/GeneralizedPower/FueterSceGlobal.lean`), `∂₀` preserving monogenicity on open sets. So for odd `n` the source's
definition (3.3) of the Fueter–Sce–Qian map on high powers through the Kelvin inversion agrees with `Δᵐ` [DDG23, p. 8]:
`Δᵐ[(x₀+x)^ℓ] = I[Δᵐ[(x₀+x)^{−ℓ+n−2}]]` off the origin for `ℓ ≥ n−1`, both sides being
`(−4)ᵐ(m!)²C(ℓ,2m)Q_{ℓ−2m}` (`CliffordAnalysis.eqOn_smoothCKLaplacian_iterate_pow_ckInversion`); in the source's form, Corollary 4.9,
`Δᵐ[(x₀+x)^{2m+k}] = γₘ((2m+k)!/k!)Qₖ` (`CliffordAnalysis.smoothCKLaplacian_iterate_pow_add_eq`), which the polynomial model's
constant `c(m,k)P(k)/k!` so equals (`CliffordAnalysis.fueterSceConstant_mul_appellDenominator`).

**Axial monogenic functions are determined by their values on the axis** [DDG23, Theorem 2.10, p. 7, used in the
proof of Theorem 4.2, p. 10]: for every `n ≥ 1`, if `F = a(x₀,|x|²)+x b(x₀,|x|²)`, `a`, `b` smooth on an open `U`,
is monogenic on the connected set `{(x₀,x):(x₀,|x|²) ∈ U}` meeting the axis and `F(x₀,0) = 0` there, then `F = 0`
(`CliffordAnalysis.eqOn_zero_of_smoothAxial_axis`, `CliffordAnalysis/CKSmooth/AxialUniquenessDegree.lean`). Monogenicity gives
the axial Cauchy–Riemann equations on `s ≥ 0` (`CliffordAnalysis.axialCauchyRiemann_of_smoothCKMonogenicOnNhd`); in
`r = √s` they force every `∂ᵣᵏ` of `a(t,r²)` and `b(t,r²)` to vanish on the axis, and the analyticity
of monogenic functions along `r ↦ (t,re₁)` and the identity theorem do the rest. The same holds with the source's
Clifford-valued coefficients, `F = ∑_S(a_S(x₀,|x|²)+x b_S(x₀,|x|²))e_S` (`CliffordAnalysis.eqOn_zero_of_sum_smoothAxial_axis`,
`CliffordAnalysis/CKSmooth/AxialUniquenessClifford.lean`): `(∂₀+D)F = α+xβ` vanishes at `x` and at `−x`, so
`α = 0 = β` and every pair satisfies the axial Cauchy–Riemann system on its own. And it holds in every degree
[DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268]: for `Q` homogeneous monogenic of degree `k`, not zero, an axial monogenic
function `F = (a(x₀,|x|²)+x b(x₀,|x|²))Q(x)` with `a(x₀,0) = 0` vanishes (`CliffordAnalysis.eqOn_zero_of_smoothAxialMul_axis`,
`CliffordAnalysis.eqOn_smoothAxialMul_of_axis`, `CliffordAnalysis/CKSmooth/AxialUniquenessDegree.lean`): the system has weight
`n+2k`, `(α−xβ)(α+xβ) = α²+|x|²β²` separates it from `Q(x) ≠ 0`, and along `±re` with
`Q(e) ≠ 0` the analytic `F(t,±re) = rᵏ(a±r b e)Q(±e)` is flat at `r = 0`. The leading coefficient is the generalized Taylor
coefficient, `ρ^{−k}F(t,ρξ) → a(t,0)Q(ξ)`, which so determines `F` (`CliffordAnalysis.tendsto_smoothAxialMul_div_pow`,
`CliffordAnalysis.eqOn_smoothAxialMul_of_tendsto`); the axially exponential function of [DSS92, III.2.4] is the only one with
leading coefficient `e^{x₀}` (`CliffordAnalysis.eqOn_axialExponential_of_axis`).

**The generalized CK extension** [DDG23, Theorem 2.10, p. 7], existence: for `n ≥ 1` and Clifford coefficients
`cₖ` with `∑ₖ|cₖ|rᵏ < ∞` for every `r < R`, the series `∑ₖQₖ(x₀−t₀,x) cₖ` of Appell polynomials
converges and is monogenic on `|x₀−t₀|+|x| < R`, on all of `ℝ^{n+1}` for an entire series, and is
`∑ₖ(x₀−t₀)ᵏcₖ` on the axis; so every function with a power series on `|x₀−t₀| < R` has a monogenic
extension to the axially symmetric neighbourhood `|x₀−t₀|+|x| < R` of that interval
(`CliffordAnalysis.smoothCKMonogenicOnNhd_generalizedCKSeries`,
`CliffordAnalysis.generalizedCKSeries_axis`,
`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eq_of_hasFPowerSeriesOnBall`,
`CliffordAnalysis/CKSmooth/GeneralizedCKExtension.lean`). The bound
`|Qₖ(x₀,x)c| ≤ K(|x₀|+|x|)ᵏ|c|` comes from `P(b) ≥ b!` in the coefficients of `Qₖ`, and
Weierstrass' theorem does the rest; translation in `x₀` and right multiplication by a constant preserve monogenicity
(`CliffordAnalysis.SmoothCKMonogenicAt.comp_sub`, `CliffordAnalysis.SmoothCKMonogenicAt.mul_const`).
It is **the mean of the slice extension over the plane waves** [DDG23, Theorem 5.2, pp. 15–16]: with
`f(q) = ∑ₖ(q−t₀)ᵏcₖ`, `∫_{S^{n−1}}f(x₀+⟨x,ω⟩ω) dσ(ω) = σ(S^{n−1}) GCK[f₀](x₀,x)`
on `|x₀−t₀|+|x| < R` (`CliffordAnalysis.integral_sliceSeries_planeWave`, `CliffordAnalysis/CKSmooth/GeneralizedCKPlaneWave.lean`),
Corollary 5.4 summed under the bound `|(u+λω)ᵏc| ≤ K(|u|+|λ|)ᵏ|c|`.
Regrouped by the power of `x` it is **the source's series** `GCK[f₀](x₀,x) = ∑ⱼxʲf₀^{(j)}(x₀)/P(j)`
[DDG23, Theorem 2.10, (2.8), Remark 2.9, p. 7], the Bessel formula (2.8) expanded
(`CliffordAnalysis.generalizedCKSeries_eq_tsum_iteratedDeriv`, `CliffordAnalysis/CKSmooth/GeneralizedCKAxisSeries.lean`), the inner series
being the derivatives of `f₀` differentiated termwise (`CliffordAnalysis.iteratedDeriv_powSeries`). Hence **every
real-analytic `f₀` has a generalized CK extension**: for `f₀` analytic near every point of a set `Ω₁ ⊆ ℝ`,
`∑ⱼxʲf₀^{(j)}(x₀)/P(j)` is monogenic on an open neighbourhood of `Ω₁×{0}` and is `f₀` on the axis
(`CliffordAnalysis.smoothCKMonogenicOnNhd_generalizedCKAnalytic`, `CliffordAnalysis.generalizedCKAnalytic_axis`): near `(t,0)` it is the
extension of the power series of `f₀` at `t`, so the local extensions are one formula. Split by the parity of `j`
it is **axial**, `GCK[f₀] = ∑_S(A_S(x₀,|x|²)+x B_S(x₀,|x|²))e_S` with `A_S`, `B_S` double power series in
`x₀−t₀` and `s = |x|²`, analytic and so smooth near `(t₀,0)`, `s < 0` included (`CliffordAnalysis.generalizedCKSeries_eq_sum_smoothAxial`,
`CliffordAnalysis.analyticAt_doubleSeries`), and with the Clifford-valued uniqueness above **it is the only axial monogenic
function with the values `f₀` on the axis**, near the axis (`CliffordAnalysis.eqOn_generalizedCKSeries_of_axial`,
`CliffordAnalysis/CKSmooth/GeneralizedCKAxial.lean`) [DDG23, Theorem 2.10, p. 7]. Conversely **every axial monogenic function is the
generalized CK extension of its restriction to the axis**, which is real-analytic since the coordinates are harmonic
(`CliffordAnalysis.eqOn_generalizedCKAnalytic_of_axial`): near the axis, `GCK` is the source's isomorphism onto the axial
monogenic functions, with the restriction as inverse. It has **the Appell property**
`∂₀ GCK[f₀] = ½(∂₀−D) GCK[f₀] = GCK[f₀′]` near the axis, [DDG23, (4.8) ii), p. 14] for every
real-analytic `f₀` (`CliffordAnalysis.smoothCKTimeDerivative_generalizedCKAnalytic`, `CliffordAnalysis.smoothCKConjugateDirac_generalizedCKAnalytic`,
`CliffordAnalysis/GeneralizedPower/GeneralizedCKAppell.lean`): `∂₀ GCK[f₀]` is again axial with smooth coefficients and monogenic,
with the values `f₀′` on the axis, so it is `GCK[f₀′]` by the surjectivity above.

**The Clifford–Appell polynomials** `P_k = GCK[x₀ᵏ]` satisfy `|P_k(x)| ≤ |x|ᵏ` [DDG23b, (3.10), p. 11]
(`CliffordAnalysis.cliffordAbs_ckAppellPolynomial_le`, `CliffordAnalysis/GeneralizedPower/AppellEstimate.lean`), so a Clifford–Appell series
`∑ₖP_k(x)cₖ` is monogenic on the Euclidean ball where `∑ₖ|cₖ|rᵏ` converges, and for odd `n = 2m+1`
**the Fueter–Sce map on a slice power series** is `Δᵐ∑ₖxᵏcₖ = γₙ∑ₖ((2m+k)!/k!)P_k c_{2m+k}` on that ball
[DDG23b, Theorems 3.8, 4.3] (`CliffordAnalysis.smoothCKLaplacian_iterate_sliceSeries`,
`CliffordAnalysis/GeneralizedPower/FueterSceAppellSeries.lean`); it vanishes exactly on the polynomials of degree at most `n−2`
[DDG23b, Theorem 4.7] (`CliffordAnalysis.smoothCKLaplacian_iterate_eq_zero_iff`). On entire functions this gives the monogenic
`EXP`, `SINH`, `COSH`, `SIN`, `COS` as Clifford–Appell series on `ℝ^{n+1}` (`CliffordAnalysis/GeneralizedPower/FueterSceElementary.lean`),
with `COS⊙COS+SIN⊙SIN = γₙ²` for the generalized CK product `A⊙B = GCK[A(x₀,0)B(x₀,0)]`
(`CliffordAnalysis/GeneralizedPower/GeneralizedCKProduct.lean`). With the weight `bₖ` of (4.5) the map is, up to `|γₙ|`, an isometry
of the slice monogenic weighted space `HS(Ω_c)` onto the module `HM(Ω_b)` with reproducing kernel
`∑ₖP_k(x)P̄_k(y)/bₖ` [DDG23b, Theorems 4.2–4.3, Corollary 4.5] (`CliffordAnalysis.appellNorm_fueterSceCoeff`,
`CliffordAnalysis/GeneralizedPower/AppellHilbertModule.lean`); for the Fock weight `k!` and the Hardy weight `1`
the Clifford–Appell–Fock and –Hardy spaces have `|f(x)| ≤ e^{|x|²/2}‖f‖`, resp. `(1−|x|²)^{−1/2}‖f‖`,
`[∂̄/2, M_{P₁}] = I`, and the backward shift adjoint to `M_{P₁}` [DDG23b, Theorems 5.3, 6.3, 6.8, Proposition 5.9]
(`CliffordAnalysis/GeneralizedPower/AppellFockHardy.lean`). A slice polyanalytic function of order `M+1` is
`∑_{k≤M}x̄ᵏfₖ` with unique slice monogenic `fₖ` [DDG23b, Proposition 7.2] (`CliffordAnalysis.isSlicePolyanalyticOn_iff`,
`CliffordAnalysis/GeneralizedPower/SlicePolyanalytic.lean`), and the polyanalytic Fueter–Sce maps
`C_{M+1}(f) = ∑ₖx₀ᵏΔᵐfₖ`, `τ_{M+1}(f) = ΔᵐVᴹf` satisfy `∂ᴹC_{M+1} = 2^{−M}τ_{M+1}` off the axis
[DDG23b, Theorem 7.8] (`CliffordAnalysis.smoothCKDirac_iterate_polyFueterSceC`,
`CliffordAnalysis/GeneralizedPower/PolyanalyticFueterSce.lean`, with `CliffordAnalysis/CKSmooth/PolyanalyticMonogenic.lean` for the
polyanalytic monogenic side and `CliffordAnalysis/GeneralizedPower/PolyanalyticAppellSeries.lean` for series).

**The harmonic generalized CK extension** of two initial functions `A₀`, `A₁` on the axis,
`HGCK[A₀, A₁] = Γ(m/2)(|x|∂₀/2)^{−m/2}[(|x|∂₀/2)J_{m/2−1}(|x|∂₀)A₀ + (mx/2)J_{m/2}(|x|∂₀)A₁]`
[DG26, Theorem 3.1, (3.2), p. 9], is read off the generalized CK extension:
`HGCK[A₀, A₁] = ½(GCK[A₀](x) + GCK[A₀](−x)) + (m/2)(GCK[𝒜₁](x) − GCK[𝒜₁](−x))` for a primitive `𝒜₁` of `A₁`
(`CliffordAnalysis.harmonicGeneralizedCK_eq_half`, `CliffordAnalysis/GeneralizedPower/HarmonicGeneralizedCK.lean`), so it is harmonic near the
axis (`CliffordAnalysis.exists_smoothCKHarmonicOnNhd_harmonicGeneralizedCK`), with `𝒟̄ HGCK[A₀, A₁] = GCK[A₀′] + m GCK[A₁]`
(`CliffordAnalysis.smoothCKConjugateDirac_harmonicGeneralizedCK`). An axially harmonic function with both initial functions zero
vanishes on a connected axially symmetric open set meeting the axis, and every axially harmonic function is the
harmonic generalized CK extension of its initial functions (`CliffordAnalysis.eqOn_zero_of_sum_smoothAxial_harmonic`,
`CliffordAnalysis.eqOn_harmonicGeneralizedCK_of_axial`, `CliffordAnalysis/GeneralizedPower/AxialHarmonicUniqueness.lean`). For odd
`m = 2M + 3` and `f` intrinsic holomorphic, **the factorized Fueter–Sce map** is
`Δ^{(m−3)/2}𝒟[f(x₀ + x)] = γ_m HGCK[f^{(m−2)}, 0]` near the axis [DG26, Theorem 5.6, p. 15]
(`CliffordAnalysis.eqOn_smoothCKLaplacian_iterate_smoothCKDirac_harmonicGeneralizedCK`,
`CliffordAnalysis/GeneralizedPower/HarmonicFueterSceCK.lean`; `γ₃ = −2` is the factor the printed (5.9) misses). The
plane wave decomposition is `σ HGCK[A₀, A₁] = ∫[cosh(⟨x, ω⟩ω∂₀)[A₀] + m sinh(⟨x, ω⟩ω∂₀)[𝒜₁]] dσ`
[DG26, Theorem 4.3, corrected] (`CliffordAnalysis.smul_harmonicGeneralizedCK_eq_integral_cosh_sinh_primitive`,
`CliffordAnalysis/GeneralizedPower/HarmonicCKPlaneWave.lean`). The harmonic Appell polynomials `P_k` are harmonic and give the
Riesz potential `|1 − x|^{−(m−1)} = ∑_k (m − 1)_k/k! P_k(x)` [DG26, Theorems 6.4–6.5]
(`CliffordAnalysis.ckLaplacian_harmonicAppellPolynomial`, `CliffordAnalysis.hasSum_harmonicAppellPolynomial`,
`CliffordAnalysis/Axial/HarmonicAppellPolynomial.lean`); `H⁰_k = HGCK[x₀ᵏ, 0] = [Q_k]₀` and `H¹_k = HGCK[0, x₀ᵏ] = (m/(k + 1))[Q_{k+1}]₁`
generate the axially harmonic functions near the origin [DG26, Theorem 6.12, p. 24]
(`CliffordAnalysis.harmonicAppellScalar_eq_gradeProj`, `CliffordAnalysis.harmonicAppellVector_eq_gradeProj`,
`CliffordAnalysis.harmonicGeneralizedCK_eq_tsum_harmonicAppell`, `CliffordAnalysis/GeneralizedPower/HarmonicAppellBasis.lean`), and
`H⁰_k = P_k` [DG26, Theorem 6.8, (6.13)] (`CliffordAnalysis.exists_eqOn_harmonicAppellScalar`).

**The inverse Fueter mapping theorem** [CPSS14, Theorem 3, p. 7]: for odd `m`, `N = k + (m − 1)/2 ≥ 1` and
`A`, `B` of class `C¹` near `[a, b] × [c, d]`, `c > 0`, solving the Vekua system of degree `k`, the axial
monogenic `(A + ωB)Pₖ` is `Ft[h, Pₖ]` for `h = u + iv`,
`u = K_N∫_c^r t(r² − t²)^{N−1}A(x₀, t)dt + ∑ⱼαⱼ(x₀)r^{2j}`, `v = K_N r∫_c^r(r² − t²)^{N−1}B(x₀, t)dt + ∑ⱼβⱼ(x₀)r^{2j+1}`,
`K_N = 1/(2N((2N − 2)!!)²)`, exactly when the `αⱼ`, `βⱼ` solve the system (10)–(12), which always has
solutions; and every Fueter primitive is of this form (`CliffordAnalysis.fueterMap_inverseFueter`,
`CliffordAnalysis.exists_inverseFueterCoeff_of_fueterMap_eq`, `CliffordAnalysis/GeneralizedPower/InverseFueter.lean`, the plane part in
`ClassicalAnalysis/Calculus/InverseVekua.lean`). The kernel of `Ft[·, Pₖ]`, `Pₖ ≠ 0`, on a connected open set is
the real polynomials of degree at most `2k + m − 2` [CPSS14, Corollary 1, p. 9]
(`CliffordAnalysis.fueterMap_eq_zero_iff`). Integrating from the axis `r = 0` instead gives **the inverse
Fueter–Sce theorem** on axially symmetric slice domains `Ω_D`, `D` vertically convex towards the real
axis: every axially monogenic function is `Δ^{(n−1)/2}` of a slice monogenic one, and the polyanalytic
maps `τ_{M+1}`, `C_{M+1}` are onto [DDG23b, Remark 7.17, p. 31]
(`CliffordAnalysis.exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq`, `CliffordAnalysis/GeneralizedPower/FueterSceInverse.lean`).
Gluing the local Fueter primitives, which differ by real polynomials of degree `≤ n − 2`, extends this to
every `Ω_D` with `D ∩ {Im z > 0}` simply connected, annuli about a real point among them
(`CliffordAnalysis.exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq_of_isSimplyConnected`); the
condition cannot be dropped: on `D = ℂ ∖ {±i}`, `n ≥ 3`, the two intrinsic branches of `arctan` differ by
the constant `π`, so `τ(arctan) = Δ^{(n−1)/2} S_C[arctan]` is axially monogenic, but it is no
`Δ^{(n−1)/2} f` with `f` slice monogenic, and Remark 7.17 as printed fails
(`CliffordAnalysis.exists_not_smoothCKLaplacian_iterate_eq_of_ne_I`,
`CliffordAnalysis/GeneralizedPower/FueterSceInverseGlobal.lean`).

**The CK extension of a convergent multiple power series** [BDS82, 14.2, pp. 108–109; 14.4, p. 110; 14.6, p. 111]: for
`n ≥ 1` and `∑_α|a_α|r^{|α|} < ∞` for every `r < R`, the series `∑_{α}V_α(x₀,x−c) a_α` of
Fueter polynomials `V_α = CK(xᵅ)` converges and is monogenic on the ball `‖(x₀,x−c)‖ < R/K` (sup norm,
`K` depending on `n` only), is `∑_α(x−c)ᵅa_α` on `x₀ = 0` and is the only monogenic function on that
ball with these values; for an entire series it is monogenic on `ℝ^{n+1}`
(`CliffordAnalysis.smoothCKMonogenicOnNhd_ckAnalyticSeries`, `CliffordAnalysis.ckAnalyticSeries_zero_fst`,
`CliffordAnalysis.eqOn_ckAnalyticSeries`, `CliffordAnalysis.smoothCKMonogenicOnNhd_univ_ckAnalyticSeries`,
`CliffordAnalysis/CKSmooth/AnalyticCKExtension.lean`). As in the source, `V_α` is the symmetrized product of the
`zᵢ = xᵢ−x₀eᵢ`, and `|zᵢv| ≤ K‖(x₀,x)‖|v|` in coordinates bounds it by `(K‖(x₀,x)‖)^{|α|}`
(`CliffordAnalysis.norm_ckRealize_ckFueterMonomial_mul_le`). A function given near every point of an open `Ω ⊆ ℝⁿ`
by such a series has a monogenic extension to an open neighbourhood of `{0}×Ω` [BDS82, 14.4]: the local
extensions agree on the overlaps of their balls, which are convex and meet `x₀ = 0`
(`CliffordAnalysis.exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt`). The directional derivatives of a monogenic
function of `(x₀,x)` are monogenic, by the symmetry of second derivatives (`CliffordAnalysis.SmoothCKMonogenicOnNhd.ckDirDeriv`), so
**the CK extension commutes with the spatial derivatives**, `∂ⱼf* = (∂ⱼf)*` [BDS82, 14.10, p. 112]
(`CliffordAnalysis.ckDirDeriv_zero_fst`, `CliffordAnalysis.exists_ckExtension_dirDeriv`, `CliffordAnalysis/CKSmooth/CKDerivative.lean`).

**Generalized powers** [DSS92, III.2.3, pp. 317–325]: for every real `α` and `Pₖ` homogeneous monogenic of degree
`k` in `ℝⁿ`, the CK extensions of `|x|ᵅPₖ(x)` and of `x|x|ᵅPₖ(x)` to `|x₀| < |x|` are
`(a(x₀,|x|²)+x b(x₀,|x|²))Pₖ` with `a = s^{α/2}g(x₀²/s)`, `b = x₀s^{α/2−1}h(x₀²/s)` (and the outer
analogues), `g`, `h` power series with the recursion of the hypergeometric series, solving the axial Cauchy–Riemann
system of weight `n+2k`; so the generalized power function, the CK extension of
`ωᵅPₖ = |x|ᵅ(cos(πα/2)+ω sin(πα/2))Pₖ`, is monogenic there and, by
unique continuation from `x₀ = 0`, the only such extension [DSS92, III.2.3, Theorem 2.3.1]
(`CliffordAnalysis.smoothCKMonogenicOnNhd_generalizedPower`, `CliffordAnalysis.generalizedPower_zero_fst`,
`CliffordAnalysis.eqOn_generalizedPower`, `CliffordAnalysis.eqOn_generalizedPower_axialDomain`, `CliffordAnalysis.eqOn_innerGeneralizedPower`, `CliffordAnalysis.eqOn_outerGeneralizedPower`,
`CliffordAnalysis/CKSmooth/GeneralizedPower.lean`). As series in `x₀`, with `(Ix)ᵅ = (xᵅ,(−x)ᵅ)`, `∂ₓ[(Ix)ᵅPₖ] = −Gₖ(α)(Ix)^{α−1}Pₖ`,
`Gₖ(α) = αI+(k+(n−1)/2)(I+J)`, and `CK((Ix)ᵅPₖ) = ∑ⱼx₀ʲ/j! Gₖ(α)⋯Gₖ(α−j+1)(Ix)^{α−j}Pₖ = exp(−x₀∂ₓ)(Ix)ᵅPₖ`
on `|x₀| < |x|` [DSS92, III.2.3, (2.12), pp. 324–325] (`CliffordAnalysis.hasSum_ixGeneralizedPower`, `CliffordAnalysis/CKSmooth/GeneralizedPowerSeries.lean`). The inversion `Jf(x) = x̄|x|^{−n−1}f(−x̄/|x|²)`, the Kelvin inversion after
`x ↦ −x`, exchanges them [DSS92, III.2.3, Remarks 2.3.2 (3), (2.11)]: for `n ≥ 2`, on `|x₀| < |x|`,
`J[CK(|x|ᵅPₖ)] = −CK(x|x|^{−n−1−α−2k}Pₖ)` and `J[CK(x|x|ᵝPₖ)] = CK(|x|^{−n−1−β−2k}Pₖ)`
(`CliffordAnalysis.eqOn_ckReflectedInversion_innerGeneralizedPower`, `CliffordAnalysis.eqOn_ckReflectedInversion_outerGeneralizedPower`,
`CliffordAnalysis/GeneralizedPower/Kelvin.lean`), and the point reflection alone gives the CK extension of `(−ω)ᵅPₖ` as
`(−1)ᵏXₖᵅ(−x)Pₖ(−x)` [Remarks 2.3.2 (4)] (`CliffordAnalysis.eqOn_generalizedPower_comp_neg`). And `∂₀` acts on them through
`∂₀ CK(f) = −CK(Df)` [Remarks 2.3.2 (6)]: `∂₀ CK(|x|ᵅPₖ) = −α CK(x|x|^{α−2}Pₖ)` and
`∂₀ CK(x|x|ᵝPₖ) = (n+2k+β) CK(|x|ᵝPₖ)` (`CliffordAnalysis.eqOn_smoothCKTimeDerivative_innerGeneralizedPower`,
`CliffordAnalysis.eqOn_smoothCKTimeDerivative_outerGeneralizedPower`, `CliffordAnalysis/GeneralizedPower/Derivative.lean`). At even integers they are the
polynomial CK extensions, `CK(|x|^{2l}Pₖ) = (−1)ˡ CK(x^{2l}Pₖ)`, `CK(x|x|^{2l}Pₖ) = (−1)ˡ CK(x^{2l+1}Pₖ)`
(`CliffordAnalysis.eqOn_innerGeneralizedPower_two_mul`, `CliffordAnalysis.eqOn_outerGeneralizedPower_two_mul`, `CliffordAnalysis/CKSmooth/GeneralizedPowerPolynomial.lean`).

**The polynomial theorems from the smooth ones.** The realization of a CK polynomial `f` on
`ℝ×ℝⁿ` is `C^∞` (`CliffordAnalysis.ckRealize_ckSmooth`), and the smooth
operators of the realization are the realizations of the polynomial ones:

```math
\partial_0 f^\sharp=(\partial_0f)^\sharp,\quad D f^\sharp=(Df)^\sharp,\quad (\partial_0\pm D)f^\sharp=\bigl((\partial_0\pm D)f\bigr)^\sharp,\quad \Delta_{n+1}f^\sharp=(\Delta_{n+1}f)^\sharp
```

for every `f` (`CliffordAnalysis.smoothCKTimeDerivative_ckRealize`,
`CliffordAnalysis.smoothCKSpatialDirac_ckRealize`, `CliffordAnalysis.smoothCKDirac_ckRealize`,
`CliffordAnalysis.smoothCKConjugateDirac_ckRealize`, `CliffordAnalysis.smoothCKLaplacian_ckRealize`,
`CliffordAnalysis/Axial/RealizationIntertwining.lean`). The realization is injective
(`CliffordAnalysis.ckRealize_injective`), so `f^♯` is smooth
monogenic if and only if `f` is CK-monogenic
(`CliffordAnalysis.ckSmooth_and_smoothCKDirac_ckRealize_eq_zero_iff`). `(x₀+x)ᵏ` realizes to the axial function
with polynomial coefficients `a_{k+1} = x₀aₖ−s bₖ`, `b_{k+1} = aₖ+x₀bₖ`, `(a₀,b₀) = (1,0)`
(`CliffordAnalysis.ckRealize_ckPosition_pow`), which satisfy the Cauchy–Riemann equations above
(`CliffordAnalysis.paravectorPowAxial_cauchyRiemann`). The polynomial Fueter–Sce and Sommen theorems
therefore follow from the smooth ones a second time, without Sce's recursion on
coefficient arrays (`CliffordAnalysis.ckDirac_ckLaplacian_iterate_ckPosition_pow_of_smooth`,
`CliffordAnalysis.ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_of_smooth`,
`CliffordAnalysis/IndependentProofs/FueterSceFromSmooth.lean`), and the
smooth closed forms are the realizations of the two polynomials
(`CliffordAnalysis.ckRealize_ckLaplacian_iterate_ckPosition_pow`,
`CliffordAnalysis.ckRealize_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift`).

## Clifford-valued distributions

The `CliffordAnalysis/Distribution/` layer extends the smooth theory to distributions. It is
built directly on mathlib's `Mathlib/Analysis/Distribution/`, so the test-function space and its
LF topology are mathlib's rather than this project's.

Clifford-valued distributions are distributions valued in the *coordinate* space
`Finset (Fin n) → ℝ`, the same finite real model the smooth layer uses:

```text
CliffordDistribution n := 𝓓'(⊤, EuclideanCliffordCoordinates n)
```

so **no norm is installed on the Clifford algebra**. As a topological vector space this is the family of real
distributions `(T_B)_B`, one for each `e_B`, and a left `ℝ_{0,n}`-linear functional on `ℝ_{0,n}⊗Y` is
`∑_{A,B}T_B(φ_A) e_{A}e_B` for a unique family of real functionals [BDS82, 2.12–2.13, p. 21]
(`CliffordAnalysis.cliffordDistributionEquiv`, `CliffordAnalysis.existsUnique_cliffordLeftExtension_family`,
`CliffordAnalysis/Distribution/Families.lean`). A smooth Clifford-valued function induces a distribution through
`CliffordAnalysis.cliffordOfFun`, and this assignment is injective.

The distributional Dirac operator is assembled from mathlib's combinators,

```math
D_{\mathrm{distr}}=\sum_i \mathrm{map}(e_i\,\cdot)\circ\partial_{\varepsilon_i},
```

an instance of the Clifford-free `∑ᵢ Mᵢ ∂_{vᵢ}` on distributions
(`ClassicalAnalysis.distributionalDiracWith`, `ClassicalAnalysis/DistributionTheory/DistributionalDirac.lean`), of
which the right, metric, CK and quaternion operators are instances too, and extends the classical one, `CliffordAnalysis.distributionalDirac_cliffordOfFun`:

```math
D_{\mathrm{distr}}(T_f)=T_{D_{\mathrm{smooth}}f}
\qquad\text{for every smooth } f.
```

Consequently `CliffordAnalysis.smoothMonogenic_iff_distributionalMonogenic`: a smooth function is
monogenic exactly when the distribution it induces is.

The right Dirac operator `∑ᵢ∂_{εᵢ}(·) eᵢ` is assembled the same way,
with right multiplication, and extends `smoothRightDirac`
(`CliffordAnalysis.distributionalRightDirac_cliffordOfFun`, `Distribution/RightDirac.lean`).

**The fundamental solution.** `CliffordAnalysis.fundamentalSolution n` is the Cauchy kernel of
[DSS92, II.0.2.2, p. 146] with its constant, `E(x) = x̄/(Aₙ|x|ⁿ) = −x/(σ(S^{n−1})|x|ⁿ)`,
`σ(S^{n−1}) = 2π^{n/2}/Γ(n/2)`. Its coordinates are locally integrable, for every `n`
(`CliffordAnalysis.locallyIntegrable_cliffordCoordinates_cauchyKernel`, property (3)), so
`cliffordOfFun` is the honest distribution `φ ↦ ∫φE` and not the zero
fallback, and for `n ≥ 1`

```math
D_{\mathrm{distr}}(T_E)=\delta,\qquad D^{r}_{\mathrm{distr}}(T_E)=\delta,
\qquad\text{i.e. }\ \langle DE,\varphi\rangle=\varphi(0)\cdot1\ \text{for every test function }\varphi
```

(`CliffordAnalysis.distributionalDirac_cliffordOfFun_fundamentalSolution`,
`CliffordAnalysis.distributionalRightDirac_cliffordOfFun_fundamentalSolution`, property (4)),
with `δ` = `CliffordAnalysis.cliffordDelta n`, mathlib's `Distribution.delta 0` times `1`.
Unnormalized, `D(x/|x|ⁿ) = −σ(S^{n−1}) δ` for every `n`, both sides `0` at
`n = 0` (`CliffordAnalysis.distributionalDirac_cliffordOfFun_cauchyKernel`).

The layer works on the whole of `ℝⁿ`; the agreement theorem is stated for smooth
functions, and the Cauchy kernel enters through its local integrability.

**The components of `E` and the dot and wedge Dirac operators** [BDeSLES12, §3]: in the
`ℂ ⊗ ℝ_{0,m}`-valued distributions of the radial families, `E = −(1/a_m)U_{1−m} = ∑ⱼ Eⱼeⱼ` with
`Eⱼ = −(1/a_m)xⱼ/r^m` regular, and

```math
\partial_k E_j=-\delta_{jk}\Bigl(\frac1m\,\delta+\frac1{a_m}\,\mathrm{Fp}\,\frac1{r^m}\Bigr)+\frac m{a_m}\,\mathrm{Fp}\,\frac{x_kx_j}{r^{m+2}}
```

with `Fp 1/r^m = T_{−m}` and `Fp xₖxⱼ/r^{m+2} = xₖxⱼT_{−m−2}`
(`CliffordAnalysis.coordDerivD_fundamentalSolutionCompD`); splitting the Clifford product into its
dot and wedge parts, `∂•T = ∑ⱼ ½(eⱼ∂ⱼT + ∂ⱼT eⱼ)` and `∂∧T = ∑ⱼ ½(eⱼ∂ⱼT − ∂ⱼT eⱼ)`, `E` is the
fundamental solution of `∂•` and `∂∧E = 0` (`CliffordAnalysis.diracDotD_fundamentalSolutionD`,
`CliffordAnalysis.diracWedgeD_fundamentalSolutionD`,
`CliffordAnalysis/Distribution/FundamentalSolutionComponents.lean`). Beside it, the two classical
formulas of several complex variables that [BDeSLES12, §1] sets against the Clifford–Cauchy formula:
the Cauchy formula on a polydisc over its distinguished boundary
(`ClassicalAnalysis.torusIntegral_prod_sub_inv_smul`, `ClassicalAnalysis/Calculus/PolydiscCauchy.lean`)
and the Martinelli–Bochner formula on balls of `ℂⁿ` for holomorphic `f`
(`ClassicalAnalysis.integral_sphere_bochnerMartinelli`,
`ClassicalAnalysis/PotentialTheory/BochnerMartinelliBall.lean`).

**The components of the Teodorescu transform** [BDeSLES12b, §3]: for `u` of class `C¹` on an open
`Ω ⊆ ℝ^m` and integrable there, the components `T_α[u](x) = −∫_Ω E_α(y − x) u(y) dV(y)` of
`T[u] = ∑_α e_α T_α[u]` are differentiable in `Ω` with

```math
\partial_{x_\beta}T_\alpha[u](x)=-\frac{\delta_{\alpha\beta}}m\,u(x)+\lim_{\varepsilon\to0^+}\int_{\Omega,\ |x-y|>\varepsilon}\partial_\beta E_\alpha(x-y)\,u(y)\,dV(y)
```

(`ClassicalAnalysis.differentiableAt_teodorescuComp_and_tendsto`), equivalently with the finite parts
`Fp ∫ u/|x − y|^m` and `Fp ∫ (x_α − y_α)(x_β − y_β)/|x − y|^{m+2} u`
(`ClassicalAnalysis.fderiv_teodorescuComp_eq_finitePart`); hence `−∑_α ∂_αT_α[u] = u` and
`∂_αT_β[u] = ∂_βT_α[u]`, the dot and wedge parts of `∂T[u] = u`
(`CliffordAnalysis/Harmonic/TeodorescuComponents.lean`). On `ℝ^{2n} ≅ ℂⁿ` this gives (`ClassicalAnalysis/PotentialTheory/TeodorescuComplexKernel.lean`)
`∑ⱼ ∂_{zⱼ} ∫_Ω (2/a_{2n})(zⱼ − wⱼ)/ρ^{2n} f dV = f` for complex `f` and, for `n = 1`, the planar
Teodorescu operator `−(1/π) ∫_Ω u(ζ)/(ζ − z) dV` with `∂̄T[u] = u`.
