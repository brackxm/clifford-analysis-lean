# Several complex variables

The one-variable Cauchy transform with parameters, compactly supported `(0, 1)`-forms, Hartogs'
extension theorem, `(0, q)`-forms with `∂̄² = 0` and the Dolbeault–Grothendieck lemma, Runge
approximation on polydiscs, and the solution of `∂̄u = f` for every `∂̄`-closed smooth `(0, q)`-form,
`q ≥ 1`, on polydiscs and on `ℂⁿ`, after Hörmander, Chapter 2.

## Modules

<details>
<summary>12 modules</summary>

- `ClassicalAnalysis/SeveralComplex/BigradedForms.lean` — `(p, q)`-forms `∑ ω_{J,K} dz_J ∧ dz̄_K` on an open `U ⊆ ℂⁿ` with `∂`, `∂̄`, `∂* = ∑ ∂_{z̄ⱼ}(−2∂_{zⱼ}⌋)`, `∂̄* = ∑ ∂_{zⱼ}(−2∂_{z̄ⱼ}⌋)`; [BDeSLS13, Theorems 4', 5 (pp. 10–11), 5', 6, 6'] where the `∂̄`-problem is solvable and `Δ` is onto
- `ClassicalAnalysis/SeveralComplex/CauchyTransform.lean` — the Cauchy transform `T g = (1/(πw)) ⋆ g` on `ℂ`: as smooth as `g`, `D(T g) = T(Dg)`, `∂̄T g = T∂̄g = g` for compactly supported `C¹` `g`; the transform `Tⱼ` in one variable of `ℂⁿ`, jointly smooth in all variables, `∂̄ⱼTⱼg = g`, `∂̄ₖTⱼg = Tⱼ∂̄ₖg`
- `ClassicalAnalysis/SeveralComplex/CompactDbar.lean` — the Cauchy–Riemann equation from `∂̄f = 0`; the `∂̄`-problem with compact support on `ℂⁿ`, `n ≥ 2`: a `∂̄`-closed `(0, 1)`-form of class `C^k`, `k ≥ 1`, with compact support is `∂̄u` with `u = Tⱼfⱼ` of class `C^k` with compact support (the Hartogs phenomenon)
- `ClassicalAnalysis/SeveralComplex/DbarForms.lean` — `(0, q)`-forms on `ℂⁿ` as coefficient families, the Koszul operator `(∂̄f)_K = ∑_{k ∈ K} ε(k, K) ∂̄ₖ f_{K ∖ k}`, `∂̄² = 0`, linearity, locality
- `ClassicalAnalysis/SeveralComplex/Hartogs.lean` — Hartogs' extension theorem: for `n ≥ 2`, a function holomorphic on `Ω ∖ K`, `K ⊆ Ω` compact, `Ω ∖ K` connected, extends holomorphically to `Ω`; the Cauchy–Riemann equations on `ℂⁿ`, holomorphic functions of several variables are `C¹`, the identity theorem, `∂̄ₖ∂̄ⱼ = ∂̄ⱼ∂̄ₖ`
- `ClassicalAnalysis/SeveralComplex/KoszulFamilies.lean` — coefficient families `∑_K f_K w_K` of forms: the exterior multiplication `w_k ∧` and the contraction `w_k*⌋` with their anticommutation relations, operators on every coefficient, the Koszul Laplacian `{∑ w_k ∧ a_k, ∑ w_k*⌋ b_k} = ∑ a_k b_k` for commuting `a_k`, `b_k`, the parts of degree `d`, the complement map `⋆` with `⋆ w_k*⌋ = w_k ∧ ⋆` and `⋆⋆ = ±1`, and the harmonic primitive `α + ABβ` of a projection-compatible pair of square-zero operators
- `ClassicalAnalysis/SeveralComplex/ParametricDolbeault.lean` — the conjugation of some coordinates of `ℂ^m` and the Wirtinger derivatives; the `∂̄`-, `∂`- and `∂̃_z†`-problems in `z̃ = (z₀, …, z_{n−1})` on a smaller polydisc of `ℂ^{n+1}` with a holomorphic (resp. antiholomorphic) parameter `z_L`, from Hörmander's induction; families smooth on `ℂ^{n+1}` with `∂̃_z`, `∂̃_z†`, `¼Δ̃` and their locality; the cut-off Cauchy transform in `z_L` and its conjugate, commuting with the `z̃`-derivatives
- `ClassicalAnalysis/SeveralComplex/ParametricPoisson.lean` — Poisson's equation `∑_{j<n} ∂_{z_j}∂_{z̄_j} u = f` in `z̃ = (z₀, …, z_{n−1})` on a smaller polydisc of `ℂ^{n+1}`, `n ≥ 1`, with `u` holomorphic (resp. antiholomorphic) in `z_L` where `f` is: a Newtonian (for `n = 1` logarithmic) potential in `z̃` with `z_L` as a parameter; the coordinates `ℝ^{2n} ≅ ℂⁿ` and the Laplacian through them
- `ClassicalAnalysis/SeveralComplex/PolydiscDolbeault.lean` — the Dolbeault–Grothendieck lemma on a smaller polydisc: a smooth `∂̄`-closed form with no component of degree `0` on `∏ⱼ B(cⱼ, Rⱼ)` is `∂̄u` on `∏ⱼ B(cⱼ, R'ⱼ)`, `R'ⱼ < Rⱼ`, `u` smooth on `ℂⁿ`; product cutoffs on polydiscs
- `ClassicalAnalysis/SeveralComplex/PolydiscExhaustion.lean` — the `∂̄`-problem for `(0, q)`-forms, `q ≥ 1`, on a polydisc `∏ⱼ B(cⱼ, Rⱼ)` and on `ℂⁿ`, by exhaustion with increasing polydiscs, corrected in degree `1` by Runge approximation
- `ClassicalAnalysis/SeveralComplex/PolydiscRunge.lean` — holomorphic functions of several variables: Cauchy's estimate `‖Df(z)‖ ≤ M/r`, locally uniform limits and dominated series of holomorphic functions are holomorphic, `Df` is holomorphic, holomorphic functions on open sets of `ℂᵐ` are `C^∞`; Runge approximation on polydiscs by partial sums of the Taylor series
- `ClassicalAnalysis/SeveralComplex/SmoothFamilies.lean` — the smooth functions on an open `U ⊆ ℂⁿ` with the Weyl relations on `ℝ^{2n}`, `∂_{zⱼ}`, `∂_{z̄ⱼ}` and conjugation; on a `U` where the `∂̄`-problem is solvable (open polydiscs, `ℂⁿ`), the Poincaré lemmata of `∑ w ∧ ∂̄`, `∑ w ∧ ∂`, `∑ w*⌋ ∂̄`, `∑ w*⌋ ∂` on coefficient families, and, where moreover `Δ` is onto, their primitives in the kernel of the adjoint operator

</details>
