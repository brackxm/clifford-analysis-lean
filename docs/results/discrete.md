# Discrete Clifford analysis

The discrete Dirac operators on `ℤᵐ`, with Stokes' and Cauchy's formulae and the discrete Fischer
decomposition.

## Modules

<details>
<summary>7 modules</summary>

- `CliffordAnalysis/Discrete/Cauchy.lean` — on the grid `ℤᵐ` [BDeSSV09, §4]: Leibniz's rule for `∂̌`, Stokes' theorem `∫ f(∂g) = −∫ (f∂̌)g`, Cauchy's theorem `∫ (ψ_B∂̌)f = 0`, the grid tension term (4.3), the Cauchy–Pompeiu formula and Cauchy's integral formula, with an explicit fundamental solution for `m = 1`
- `CliffordAnalysis/Discrete/CurvatureModel.lean` — the model of [BDeSSV09b, §7] in `ℂ ⊗ Cl_{0,2m}`: the Witt vectors through the Fock space, `𝔣ⱼ = ½(eⱼ ± iJ[eⱼ])` with the complex structure, `εₗ = i e_{m+l}`, the curvature vectors `Bⱼ = ∑ₗ bⱼ⁽ˡ⁾εₗ` and `eⱼ^± = ½(eⱼ ± Bⱼ)` a forward and backward basis for every umbrella, hence for every `−1/4 ≤ g ≤ 1/(4(m − 1))`, and the symbol `G(ξ)` in the model, `G² = 0` iff `G = 0`
- `CliffordAnalysis/Discrete/Dirac.lean` — the discrete Dirac operators `∂ = ∑ⱼ eⱼ⁺Δⱼ⁺ + eⱼ⁻Δⱼ⁻` and `∂̌ = ∑ⱼ eⱼ⁺Δⱼ⁻ + eⱼ⁻Δⱼ⁺` [BDeSSV09, §§2–3]: the factorization (2.1) `∂² = (4(m − 1)g − 1)Δ* − 2g∑_{j<k}Δ̃ⱼₖ`, the oriented boundary `ψ_B∂̌`, its support, the interior and exterior of `B ⊂ ℤᵐ`, discrete monogenicity and the polynomial of Example 3.2
- `CliffordAnalysis/Discrete/ForwardBackward.lean` — forward and backward basis vectors `eⱼ^±` with a metric scalar `g` [BDeSSV09, §2]: the square of a vector, `eⱼ = eⱼ⁺ + eⱼ⁻` generating `ℝ_{0,m}`, the curvature vectors `Bⱼ = eⱼ⁺ − eⱼ⁻`, the isotropy `(eⱼ^±)² = 0` forced, the model quadratic form, non-degenerate iff `g ≠ −1/4, 1/(4(m − 1))`, and the Witt basis model for `g = 0`
- `CliffordAnalysis/Discrete/FundamentalSolution.lean` — the fundamental solution of `∂̌` [BDeSSV09, §4]: the symbol `G(ξ)` of (4.5), `𝓕[f∂̌] = 𝓕[f]G`, `G(ξ)² = 4D_g(ξ)`, `Ê = G/G²` the unique solution of `ÊG = 1` where `G² ≠ 0` (4.6), `E = (2π)^{−m}∫ Ê(ξ)e^{i⟨ξ,x⟩}dξ` with `E∂̌ = δ` for `m ≥ 2` and `4(m − 1)g < 1`, and no finitely supported fundamental solution
- `CliffordAnalysis/Discrete/MetricTensor.lean` — the metric scalars of [BDeSSV09b, §2]: `λ + μ = ½`, `g + M = 0`, the overview's forms of `∂²` with `λ` and with the mixed Laplacians, the mixed Laplacian of a discrete monogenic function zero, the metric tensors `M` of `(eⱼ^±)` and `M̃` of `(eⱼ, Bⱼ)` as Clifford dot products, `det M = (−1)ᵐ(1 + 4g)ᵐ⁻¹(1 − 4(m − 1)g)/4ᵐ`, `det M̃`, and `rank M̃ = m + 1` at `g = −1/4`, `2m − 1` at `g = 1/(4(m − 1))`
- `CliffordAnalysis/Discrete/Polynomial.lean` — discrete monogenic polynomials [BDeSSV09b, §6]: `∂` on `A`-valued polynomials, Corollaries 2–4 and Proposition 1 (`∂ − ∂ₓ` lowers the degree by two, so a discrete monogenic polynomial has a monogenic top part), Proposition 2 (every `Pₖ` monogenic completes uniquely to a discrete monogenic `Pₖ + Rₖ₋₂`), Definition 4, Theorem 4 and Corollary 5 (the discrete Fischer decomposition, unique), and a monogenic quadratic that is not discrete monogenic

</details>
