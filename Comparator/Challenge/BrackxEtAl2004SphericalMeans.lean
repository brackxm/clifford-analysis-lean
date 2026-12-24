/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.RadialDistribution.FinitePartResidue
public import CliffordAnalysis.Hardy.DiracEigenHardyModes
public import CliffordAnalysis.Harmonic.MonogenicModule
public import ClassicalAnalysis.DistributionTheory.PrincipalValueInverse
public import CliffordAnalysis.Spherical.SphericalMonogenicPrincipalValue

/-!
# The comparator challenge: [BDS04]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2004SphericalMeans.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Filter MeasureTheory Set Topology

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDS04

/-! ### §1: the distribution `Fp x₊^μ` -/

/-- **[BDS04, §1], p. 2**: for `−n − 1 < μ < −n`, or `n = 0` and `μ > −1`, the integral
`∫₀^∞ x^μ(φ(x) − φ(0) − φ′(0)x − ⋯ − φ^{(n−1)}(0)xⁿ⁻¹/(n − 1)!) dx` defining
`⟨Fp x₊^μ, φ⟩` converges. -/
theorem section_1_integrable {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {n : ℕ} {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    IntegrableOn (fun x => x ^ μ * (φ x - taylorAtZero φ n x)) (Ioi 0) := sorry

/-- **[BDS04, §1], p. 2**: for `−n − 1 < μ < −n`,
`⟨Fp x₊^μ, φ⟩ = lim_{ε→0⁺} (∫_ε^∞ x^μ φ(x) dx + φ(0) ε^{μ+1}/(μ + 1) + ⋯ +
φ^{(n−1)}(0)/(n − 1)! ε^{μ+n}/(μ + n))`. -/
theorem section_1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {n : ℕ} {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ μ * φ x) + ∑ j ∈ Finset.range n,
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * (ε ^ (μ + j + 1) / (μ + j + 1)))
      (𝓝[>] 0) (𝓝 (finitePart n μ φ)) := sorry

/-- **[BDS04, §1], p. 2**: as a function of `μ`, `⟨x₊^μ, φ⟩ = ∫₀^∞ x^μφ` is holomorphic in
`Re μ > −1`, and by analytic continuation `⟨Fp x₊^μ, φ⟩` is holomorphic in `ℂ ∖ {−1, −2, …}`, equal
to the finite part on the real strips; the singular points `−n` are simple poles with residue
`(−1)^{n−1}/(n − 1)! δ^{(n−1)}` (here at `−n − 1`, `(−1)ⁿ/n! δ⁽ⁿ⁾`). -/
theorem section_1_holomorphic {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    (∀ μ : ℂ, -1 < μ.re → DifferentiableAt ℂ
        (fun μ : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * (φ t : ℂ)) μ) ∧
      (∀ μ : ℂ, (∀ n : ℕ, μ ≠ -(n : ℂ) - 1) →
        DifferentiableAt ℂ (finitePartCont fun x => (φ x : ℂ)) μ) ∧
      (∀ μ : ℂ, -1 < μ.re → finitePartCont (fun x => (φ x : ℂ)) μ =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * (φ t : ℂ)) ∧
      (∀ (N : ℕ) (μ : ℝ), -(N : ℝ) - 1 < μ → (N = 0 ∨ μ < -(N : ℝ)) →
        finitePartCont (fun x => (φ x : ℂ)) μ = finitePart N μ φ) ∧
      ∀ n : ℕ, Tendsto (fun μ : ℂ => (μ + n + 1) * finitePartCont (fun x => (φ x : ℂ)) μ)
        (𝓝[≠] (-(n : ℂ) - 1))
        (𝓝 ((-1) ^ n / (n.factorial : ℂ) * ((-1) ^ n * ((iteratedDeriv n φ 0 : ℝ) : ℂ)))) := sorry

/-- **[BDS04, §1], p. 3**: the functional `⟨x₊^μ/Γ(μ + 1), φ⟩` is an entire function, so that
`x₊^μ/Γ(μ + 1)` is well defined at `μ = −n`, where `[x₊^μ/Γ(μ + 1)]_{μ=−n} = δ^{(n−1)}` (here at
`−n − 1`: `⟨δ⁽ⁿ⁾, φ⟩ = (−1)ⁿφ⁽ⁿ⁾(0)`). -/
theorem section_1_entire {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    Differentiable ℂ (finitePartGammaCont fun x => (φ x : ℂ)) ∧
      (∀ μ : ℂ, -1 < μ.re → finitePartGammaCont (fun x => (φ x : ℂ)) μ =
        (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * (φ t : ℂ)) / Complex.Gamma (μ + 1)) ∧
      (∀ μ : ℂ, (∀ n : ℕ, μ ≠ -(n : ℂ) - 1) → finitePartGammaCont (fun x => (φ x : ℂ)) μ =
        finitePartCont (fun x => (φ x : ℂ)) μ / Complex.Gamma (μ + 1)) ∧
      ∀ n : ℕ, finitePartGammaCont (fun x => (φ x : ℂ)) (-(n : ℂ) - 1) =
        (-1) ^ n * ((iteratedDeriv n φ 0 : ℝ) : ℂ) := sorry

/-- **[BDS04, §1], p. 2**: the singular points `μ = −n`, `n ∈ ℕ`, of `Fp x₊^μ` are simple poles
with residue `(−1)^{n−1}/(n − 1)! δ^{(n−1)}`: `(μ + n)⟨Fp x₊^μ, φ⟩` tends to
`(−1)^{n−1}/(n − 1)! ⟨δ^{(n−1)}, φ⟩` as `μ → −n` from the strip below and from the strip above. -/
theorem section_1_residue {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun μ => (μ + n) * finitePart n μ φ) (𝓝[<] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) / ((n - 1).factorial : ℝ) * ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0))) ∧
      Tendsto (fun μ => (μ + n) * finitePart (n - 1) μ φ) (𝓝[>] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) / ((n - 1).factorial : ℝ) * ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0))) := sorry

/-- **[BDS04, §1], p. 2**: the derivative `(d/dx) Fp x₊^μ = μ Fp x₊^{μ−1}`, `μ ≠ 0, −1, −2, …`:
`−⟨Fp x₊^μ, φ′⟩ = μ⟨Fp x₊^{μ−1}, φ⟩` for `−N < μ < −N + 1`, or `N = 0` and `μ > 0`. -/
theorem section_1_derivative {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {N : ℕ} {μ : ℝ} (h1 : -(N : ℝ) < μ)
    (h2 : N = 0 ∨ μ < -(N : ℝ) + 1) :
    -finitePart (N - 1) μ (deriv φ) = μ * finitePart N (μ - 1) φ := sorry

/-- **[BDS04, §1], p. 2**: the multiplication rule `x Fp x₊^μ = Fp x₊^{μ+1}`,
`μ ≠ −1, −2, …`: `⟨Fp x₊^μ, xφ⟩ = ⟨Fp x₊^{μ+1}, φ⟩`, the strip index `n` of `μ` becoming `n − 1`
for `μ + 1`. -/
theorem section_1_multiplication {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (n : ℕ) (μ : ℝ) : finitePart n μ (fun x => x * φ x) = finitePart (n - 1) (μ + 1) φ := sorry

/-- **[BDS04, §1], p. 3**: the normalization `[Fp x₊^μ/Γ(μ + 1)]_{μ=−n} = δ^{(n−1)}`, `n ∈ ℕ`:
`⟨Fp x₊^μ, φ⟩/Γ(μ + 1)` tends to `⟨δ^{(n−1)}, φ⟩` as `μ → −n` from the strip below and from the
strip above. -/
theorem section_1_normalization {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun μ => finitePart n μ φ / Real.Gamma (μ + 1)) (𝓝[<] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0)) ∧
      Tendsto (fun μ => finitePart (n - 1) μ φ / Real.Gamma (μ + 1)) (𝓝[>] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0)) := sorry

/-- **[BDS04, §1], p. 3**: the monomial pseudofunctions `Fp x₊^{−n}`, `n ∈ ℕ`:
`⟨Fp x₊^{−n}, φ⟩ = lim_{ε→0⁺} (∫_ε^∞ x^{−n}φ(x) dx + φ(0) ε^{−n+1}/(−n + 1) + ⋯ +
φ^{(n−2)}(0)/(n − 2)! ε^{−1}/(−1) + φ^{(n−1)}(0)/(n − 1)! ln ε)`. -/
theorem section_1_pseudofunction {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ (-(n : ℝ)) * φ x) + ∑ j ∈ Finset.range (n - 1),
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * (ε ^ ((j : ℝ) - n + 1) / ((j : ℝ) - n + 1)) +
        iteratedDeriv (n - 1) φ 0 / ((n - 1).factorial : ℝ) * Real.log ε)
      (𝓝[>] 0) (𝓝 (pseudofunction n φ)) := sorry

/-- **[BDS04, §1], p. 3**: the derivatives of the pseudofunctions,
`(d/dx) Fp x₊^{−n} = (−n) Fp x₊^{−n−1} + (−1)ⁿ (1/n!) δ⁽ⁿ⁾`, `⟨δ⁽ⁿ⁾, φ⟩ = (−1)ⁿφ⁽ⁿ⁾(0)`. -/
theorem section_1_pseudofunction_derivative {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hc : HasCompactSupport φ) (n : ℕ) :
    -pseudofunction n (deriv φ) = -(n : ℝ) * pseudofunction (n + 1) φ +
      (-1) ^ n / (n.factorial : ℝ) * ((-1) ^ n * iteratedDeriv n φ 0) := sorry

/-- **[BDS04, §1], p. 3**: the multiplication rule `x Fp x₊^{−1} = Y(x)`, the Heaviside
distribution: `⟨Fp x₊^{−1}, xφ⟩ = ∫₀^∞ φ`. -/
theorem section_1_pseudofunction_mul_one {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    pseudofunction 1 (fun x => x * φ x) = ∫ x in Ioi 0, φ x := sorry

/-- **[BDS04, §1], p. 3**: the multiplication rule `x Fp x₊^{−n} = Fp x₊^{−n+1}`,
`n = 2, 3, 4, …`, here for `n + 1`: `⟨Fp x₊^{−n−1}, xφ⟩ = ⟨Fp x₊^{−n}, φ⟩`. -/
theorem section_1_pseudofunction_mul {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (n : ℕ) : pseudofunction (n + 1) (fun x => x * φ x) = pseudofunction n φ := sorry

/-- **[BDS04, Lemma 1.1], p. 3**: if `φ(0) = φ′(0) = ⋯ = φ^{(k−1)}(0) = 0`, then
`⟨Fp x₊^μ, (1/xᵏ)φ⟩ = ⟨Fp x₊^{μ−k}, φ⟩` for `μ ∉ {0, 1, …, k − 1}` and
`⟨x₊ⁿ, (1/xᵏ)φ⟩ = ⟨Fp x₊^{n−k}, φ⟩` for `n = 0, 1, …, k − 1`; `(1/xᵏ)φ` is a test function. -/
theorem lemma_1_1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {k : ℕ} (h0 : ∀ j < k, iteratedDeriv j φ 0 = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      (∀ x, x ≠ 0 → ψ x = φ x / x ^ k) ∧
      (∀ μ : ℝ, (∀ i : ℕ, i < k → μ ≠ i) → finitePartPow μ ψ = finitePartPow (μ - k) φ) ∧
      ∀ n : ℕ, n < k → ∫ x in Ioi 0, x ^ n * ψ x = finitePartPow ((n : ℝ) - k) φ := sorry

/-! ### §2: Clifford analysis (I) -/

/-- **[BDS04, §2], p. 5**: for a vector `x`, `x² = x • x = −|x|²`. -/
theorem section_2_sq {m : ℕ} (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra m) := sorry

/-- **[BDS04, §2], p. 5**: for vectors, `x • y = −⟨x, y⟩ = ½(xy + yx)`: `xy + yx = −2⟨x, y⟩`. -/
theorem section_2_dot {m : ℕ} (x y : Fin m → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * CliffordAlgebra.ι (euclideanQuadraticForm m) y +
        CliffordAlgebra.ι (euclideanQuadraticForm m) y * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      algebraMap ℝ _ (-2 * dotProduct x y) := sorry

/-- **[BDS04, §2], p. 6**: for a vector `x`, `x̄ = −x`. -/
theorem section_2_conj {m : ℕ} (x : Fin m → ℝ) :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      -CliffordAlgebra.ι (euclideanQuadraticForm m) x := sorry

/-- **[BDS04, §2], p. 6**: `(∂f)‾ = f̄∂̄ = −f̄∂`, so that `f` is left monogenic iff `f̄` is right
monogenic: `f̄∂ = −(∂f)‾`. -/
theorem section_2_conj_dirac {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothRightDirac (fun y => cliffordConj (f y)) x = -cliffordConj (smoothDirac f x) := sorry

/-- **[BDS04, §2], p. 6**: the Dirac operator factorizes the Laplace operator, `−∂² = Δ`. -/
theorem section_2_laplace {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : smoothDirac (smoothDirac f) = -smoothLaplacian f := sorry

/-- **[BDS04, §2], p. 6**: a monogenic function in `Ω` is harmonic in `Ω`. -/
theorem section_2_harmonic {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) :
    monogenicFunctions Ω ⊆ harmonicFunctions Ω := sorry

/-- **[BDS04, §2], p. 6**: `Eₘ(x) = (1/a_m) x̄/|x|^m` is the fundamental solution of the Dirac
operator, `∂Eₘ = δ`. -/
theorem section_2_fundamental_solution {m : ℕ} (hm : 0 < m) :
    distributionalDirac m (cliffordOfFun (fundamentalSolution m)) = cliffordDelta m := sorry

/-- **[BDS04, §2], p. 6**: in spherical coordinates `∂ = ω∂_r + (1/r)∂_ω = ω(∂_r − (1/r)ω∂_ω)`,
here `∂ = ω(∂_r + Γ/r)` with `Γ = −ω∂_ω`, at `x ≠ 0`. -/
theorem section_2_spherical {m : ℕ} (x : EuclideanPoint m) (hx : x ≠ 0)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac f x = CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm x)⁻¹ • x) *
      ((euclideanCliffordCoordinateEquiv m).symm (fderiv ℝ (cliffordCoordinates f) x
          ((euclideanNorm x)⁻¹ • x)) + (euclideanNorm x)⁻¹ • smoothAngular f x) := sorry

/-! ### §3: generalized spherical means (I) -/

/-- **[BDS04, Proposition 3.1 (i)], p. 8**: `Σ⁰[∂φ] = (∂_r + (m − 1)/r)Σ¹[φ]`, in coordinates,
times `a_m` and `r > 0`: `r ∫ ∂ⱼφ(rω) dS = r ∂_r ∫ ωⱼφ(rω) dS + (m − 1) ∫ ωⱼφ(rω) dS`. -/
theorem proposition_3_1_i {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (j : Fin m) {r : ℝ} (hr : 0 < r) :
    r * sphereIntegralRadial m (coordDeriv j φ) r =
      r * deriv (sphereIntegralRadialCoord m j φ) r +
        ((m : ℝ) - 1) * sphereIntegralRadialCoord m j φ r := sorry

/-- **[BDS04, Proposition 3.1 (ii)], p. 8**: `Σ¹[∂φ] = −∂_rΣ⁰[φ]`, the scalar part, times `a_m`
and `r`: `r ∑ⱼ ∫ ωⱼ∂ⱼφ(rω) dS = r ∂_r ∫ φ(rω) dS`. -/
theorem proposition_3_1_ii {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (r : ℝ) :
    r * ∑ j, sphereIntegralRadialCoord m j (coordDeriv j φ) r =
      r * deriv (sphereIntegralRadial m φ) r := sorry

/-- **[BDS04, Proposition 3.1 (ii)], p. 8**: `Σ¹[∂φ] = −∂_rΣ⁰[φ]` is scalar, its bivector part
vanishing: `∫ ωⱼ∂ₖφ(rω) dS = ∫ ωₖ∂ⱼφ(rω) dS`. -/
theorem proposition_3_1_ii_bivector {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (r : ℝ) (j k : Fin m) :
    sphereIntegralRadialCoord m j (coordDeriv k φ) r =
      sphereIntegralRadialCoord m k (coordDeriv j φ) r := sorry

/-- **[BDS04, Proposition 3.1 (iii)], p. 8**: `Σ⁰[∂_ωφ] = (m − 1)Σ¹[φ]`, in coordinates and times
`a_m`, `r > 0`. -/
theorem proposition_3_1_iii {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (j : Fin m) {r : ℝ} (hr : 0 < r) :
    sphereIntegralRadial m (angularDeriv m j φ) r =
      ((m : ℝ) - 1) * sphereIntegralRadialCoord m j φ r := sorry

/-- **[BDS04, Proposition 3.1 (iv)], p. 8**: `Σ¹[∂_ωφ] = 0`, its scalar part times `a_m`,
`r > 0`: `∑ⱼ ∫ ωⱼ(∂_ωφ)ⱼ(rω) dS = 0`. -/
theorem proposition_3_1_iv {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) {r : ℝ} (hr : 0 < r) :
    ∑ j, sphereIntegralRadialCoord m j (angularDeriv m j φ) r = 0 := sorry

/-- **[BDS04, Proposition 3.1 (iv)], p. 8**: `Σ¹[∂_ωφ] = 0`, its bivector part:
`∫ ωⱼ(∂_ωφ)ₖ(rω) dS = ∫ ωₖ(∂_ωφ)ⱼ(rω) dS`, `r > 0`. -/
theorem proposition_3_1_iv_bivector {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (j k : Fin m) {r : ℝ} (hr : 0 < r) :
    sphereIntegralRadialCoord m j (angularDeriv m k φ) r =
      sphereIntegralRadialCoord m k (angularDeriv m j φ) r := sorry

/-- **[BDS04, Proposition 3.2], p. 9**: `Σ⁰[φ]` is an even test function on the real `r`-axis,
its derivatives of odd order vanish at `r = 0`, and
`{∂^{2l}φ(x)}_{x=0} = (−1)ˡC(l){∂_r^{2l}Σ⁰[φ]}_{r=0}`,
`C(l) = 2^{2l}l!/(2l)! (m/2 + l − 1)⋯(m/2)`; `∂^{2l} = (−Δ)ˡ`. -/
theorem proposition_3_2 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    (∀ r, sphericalMean m φ (-r) = sphericalMean m φ r) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (sphericalMean m φ) ∧
      HasCompactSupport (sphericalMean m φ) ∧
      (∀ k : ℕ, Odd k → iteratedDeriv k (sphericalMean m φ) 0 = 0) ∧
      ∀ l : ℕ, (-1) ^ l * (hessianTrace^[l] φ) 0 =
        (-1) ^ l * sphericalMeanCoeff m l * iteratedDeriv (2 * l) (sphericalMean m φ) 0 := sorry

/-- **[BDS04, Proposition 3.3], p. 11**: `Σ¹[φ]` is an odd test function on the real `r`-axis,
its derivatives of even order vanish at `r = 0`, and
`{∂^{2l+1}φ(x)}_{x=0} = (−1)ˡC(l + 1){∂_r^{2l+1}Σ¹[φ]}_{r=0}`, in coordinates;
`∂^{2l+1} = ∂(−Δ)ˡ`. -/
theorem proposition_3_3 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    (∀ r, sphericalMeanCoord m j φ (-r) = -sphericalMeanCoord m j φ r) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (sphericalMeanCoord m j φ) ∧
      HasCompactSupport (sphericalMeanCoord m j φ) ∧
      (∀ k : ℕ, Even k → iteratedDeriv k (sphericalMeanCoord m j φ) 0 = 0) ∧
      ∀ l : ℕ, (-1) ^ l * coordDeriv j (hessianTrace^[l] φ) 0 =
        (-1) ^ l * sphericalMeanCoeff m (l + 1) *
          iteratedDeriv (2 * l + 1) (sphericalMeanCoord m j φ) 0 := sorry

/-- **[BDS04, §3], p. 11**: `{Σ⁰[φ]}_{r=0} = φ(0)`, while `{Σ¹[φ]}_{r=0} = 0`, or
`∫_{S^{m−1}} ω dS(ω) = 0`. -/
theorem section_3 {m : ℕ} (hm : 0 < m) (φ : EuclideanPoint m → ℝ) :
    sphericalMean m φ 0 = φ 0 ∧ (∀ j, sphericalMeanCoord m j φ 0 = 0) ∧
      ∀ j : Fin m, ∫ w : unitSphere m, (w : EuclideanSpace ℝ (Fin m)) j ∂sphereMeasure m = 0 := sorry

/-! ### §4: classical and Clifford distributions in Euclidean space -/

/-- **[BDS04, §4], p. 12**: for `λ > −m`, `⟨r^λ, φ⟩ = a_m⟨r₊^μ, Σ⁰[φ]⟩`, `μ = λ + m − 1`: `T_λ` is
the locally integrable function `r^λ`, `⟨T_λ, φ⟩ = ∫ |x|^λ φ(x) dV(x)`. -/
theorem section_4 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hs : -(m : ℝ) < s) : radialFinitePart m s φ = ∫ y, euclideanNorm y ^ s * φ y := sorry

/-- **[BDS04, §4], p. 12**: at `μ = λ + m − 1 = −2l` the finite part of `T_λ` is
`a_m⟨Fp r₊^{−2l}, Σ⁰[φ]⟩`, the pseudofunction, `Σ⁰[φ]` being even. -/
theorem section_4_T {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ)
    {s : ℝ} {l : ℕ} (hs : s + m - 1 = -((2 * l : ℕ) : ℝ)) :
    radialFinitePart m s φ = pseudofunction (2 * l) (sphereIntegralRadial m φ) := sorry

/-- **[BDS04, §4], p. 12**: at `μ = λ + m − 1 = −2l − 1` the finite part of `U_λ` is
`a_m⟨Fp r₊^{−2l−1}, Σ¹[φ]⟩`, the pseudofunction, `Σ¹[φ]` being odd. -/
theorem section_4_U {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ)
    (j : Fin m) {s : ℝ} {l : ℕ} (hs : s + m - 1 = -((2 * l + 1 : ℕ) : ℝ)) :
    radialFinitePartCoord m j s φ = pseudofunction (2 * l + 1) (sphereIntegralRadialCoord m j φ) := sorry

/-- **[BDS04, Proposition 4.1], p. 12**: for `μ = λ + m − 1` with `−2l − 1 < μ < −2l + 1`,
`⟨T_λ, φ⟩ = lim_{ε→0⁺} (∫_{ℝ^m∖B(0,ε)} r^λφ(x) dV(x) +
∑_{j=0}^{l} C̃(j)(Δʲφ)(0) ε^{λ+m+2j}/(λ + m + 2j))`, `C̃(j) = a_m/((2j)! C(j))`. -/
theorem proposition_4_1 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {s : ℝ} {l : ℕ}
    (h1 : -(2 * (l : ℝ)) - 1 < s + m - 1) (h2 : s + m - 1 < -(2 * (l : ℝ)) + 1) :
    Tendsto (fun ε : ℝ => (∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ s * φ y) + ∑ j ∈ Finset.range (l + 1),
        radialResidueCoeff m j * (hessianTrace^[j] φ) 0 * (ε ^ (s + m + 2 * j) / (s + m + 2 * j)))
      (𝓝[>] 0) (𝓝 (radialFinitePart m s φ)) := sorry

/-- **[BDS04, Proposition 4.1], p. 12**: for `l = 0, 1, 2, …`,
`⟨T_{−m−2l}, φ⟩ = lim_{ε→0⁺} (∫_{ℝ^m∖B(0,ε)} r^{−m−2l}φ(x) dV(x) +
∑_{j=0}^{l−1} C̃(j)(Δʲφ)(0) ε^{2j−2l}/(2j − 2l) + C̃(l)(Δˡφ)(0) ln ε)`, with
`⟨T_{−m−2l}, φ⟩ = a_m⟨Fp r₊^{−2l−1}, Σ⁰[φ]⟩`. -/
theorem proposition_4_1_exceptional {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    Tendsto (fun ε : ℝ => (∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ) - 2 * l) * φ y) + ∑ j ∈ Finset.range l,
        radialResidueCoeff m j * (hessianTrace^[j] φ) 0 *
          (ε ^ (2 * (j : ℝ) - 2 * l) / (2 * (j : ℝ) - 2 * l)) +
        radialResidueCoeff m l * (hessianTrace^[l] φ) 0 * Real.log ε)
      (𝓝[>] 0) (𝓝 (pseudofunction (2 * l + 1) (sphereIntegralRadial m φ))) := sorry

/-! ### §5: the action of the Dirac operator on `T_λ` and `U_λ` -/

/-- **[BDS04, Proposition 5.1], p. 13**: for `λ ∉ {−m − 2l : l = 0, 1, 2, …}`,
`∂T_λ = λU_{λ−1}`: `−⟨T_λ, ∂ⱼφ⟩ = λ⟨U_{λ−1}, φ⟩ⱼ`. -/
theorem proposition_5_1 {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l) :
    -radialFinitePart m s (coordDeriv j φ) = s * radialFinitePartCoord m j (s - 1) φ := sorry

/-- **[BDS04, Proposition 5.1], p. 13**: in particular `∂T_0 = ∂1 = 0`: `⟨T_0, ∂ⱼφ⟩ = 0`. -/
theorem proposition_5_1_zero {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    radialFinitePart m 0 (coordDeriv j φ) = 0 := sorry

/-- **[BDS04, Proposition 5.1], p. 13**: for `l = 0, 1, 2, …`,
`∂T_{−m−2l} = −(m + 2l)U_{−m−2l−1} + (−1)^{l+1} 2(l + 1) C̃(l + 1) ∂^{2l+1}δ(x)`, with
`⟨T_{−m−2l}, φ⟩ = a_m⟨Fp r₊^{−2l−1}, Σ⁰[φ]⟩`, `⟨U_{−m−2l−1}, φ⟩ⱼ = a_m⟨Fp r₊^{−2l−2}, Σ¹ⱼ[φ]⟩` and
`⟨∂^{2l+1}δ, φ⟩ⱼ = −(−1)ˡ∂ⱼΔˡφ(0)`. -/
theorem proposition_5_1_exceptional {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) (l : ℕ) :
    -pseudofunction (2 * l + 1) (sphereIntegralRadial m (coordDeriv j φ)) =
      -((m : ℝ) + 2 * l) * pseudofunction (2 * l + 2) (sphereIntegralRadialCoord m j φ) +
        (-1) ^ (l + 1) * (2 * ((l : ℝ) + 1)) * radialResidueCoeff m (l + 1) *
          (-(-1) ^ l * coordDeriv j (hessianTrace^[l] φ) 0) := sorry

/-- **[BDS04, Proposition 5.1], p. 13**: `∂ ln r = U_{−1}`: `−⟨ln r, ∂ⱼφ⟩ = ⟨U_{−1}, φ⟩ⱼ`. -/
theorem proposition_5_1_log {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    -∫ y, Real.log (euclideanNorm y) * coordDeriv j φ y = radialFinitePartCoord m j (-1) φ := sorry

/-- **[BDS04, Proposition 5.2], p. 14**: for `λ ∉ {−m − 2l − 1 : l = −1, 0, 1, 2, …}`,
`∂U_λ = U_λ∂ = −(λ + m − 1)T_{λ−1}`: the scalar part `∑ⱼ⟨U_λ, ∂ⱼφ⟩ⱼ = −(λ + m − 1)⟨T_{λ−1}, φ⟩`. -/
theorem proposition_5_2 {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l + 1) :
    ∑ j, radialFinitePartCoord m j s (coordDeriv j φ) =
      -((s + m - 1) * radialFinitePart m (s - 1) φ) := sorry

/-- **[BDS04, Proposition 5.2], p. 14**: `∂U_λ` and `U_λ∂` are scalar: their bivector part
`⟨U_λ, ∂ⱼφ⟩ₖ − ⟨U_λ, ∂ₖφ⟩ⱼ` vanishes, for every `λ`. -/
theorem proposition_5_2_bivector {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (j k : Fin m) (s : ℝ) :
    radialFinitePartCoord m k s (coordDeriv j φ) = radialFinitePartCoord m j s (coordDeriv k φ) := sorry

/-- **[BDS04, Proposition 5.2], p. 15**: for `l = 0, 1, 2, …`,
`∂U_{−m−2l−1} = U_{−m−2l−1}∂ = (2l + 2)T_{−m−2l−2} − C̃(l + 1)Δ^{l+1}δ(x)`, the scalar part, with
`⟨U_{−m−2l−1}, φ⟩ⱼ = a_m⟨Fp r₊^{−2l−2}, Σ¹ⱼ[φ]⟩` and `⟨T_{−m−2l−2}, φ⟩ = a_m⟨Fp r₊^{−2l−3}, Σ⁰[φ]⟩`. -/
theorem proposition_5_2_exceptional {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    ∑ j, pseudofunction (2 * l + 2) (sphereIntegralRadialCoord m j (coordDeriv j φ)) =
      (2 * (l : ℝ) + 2) * pseudofunction (2 * l + 3) (sphereIntegralRadial m φ) -
        radialResidueCoeff m (l + 1) * (hessianTrace^[l + 1] φ) 0 := sorry

/-- **[BDS04, Proposition 5.2], p. 15**: `∂U_{−m−2l−1}` is scalar, its bivector part vanishing. -/
theorem proposition_5_2_exceptional_bivector {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (j k : Fin m) (l : ℕ) :
    pseudofunction (2 * l + 2) (sphereIntegralRadialCoord m k (coordDeriv j φ)) =
      pseudofunction (2 * l + 2) (sphereIntegralRadialCoord m j (coordDeriv k φ)) := sorry

/-- **[BDS04, Proposition 5.2], p. 15**: `∂U_{−m+1} = U_{−m+1}∂ = −a_mδ(x)`, the scalar part
`∑ⱼ⟨U_{1−m}, ∂ⱼφ⟩ⱼ = −a_mφ(0)`. -/
theorem proposition_5_2_delta {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    ∑ j, radialFinitePartCoord m j (1 - m) (coordDeriv j φ) =
      -((sphereMeasure m).real univ * φ 0) := sorry

/-! ### §6: some specific distributions in Euclidean space -/

/-- **[BDS04, §6.1], p. 16**: `U_0` is the locally integrable function `ω`,
`⟨U_0, φ⟩ = ∫ ω φ(x) dV(x)`, in coordinates. -/
theorem section_6_1 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (i : Fin m) :
    radialFinitePartCoord m i 0 φ = ∫ y, y i / euclideanNorm y * φ y := sorry

/-- **[BDS04, §6.1], p. 16**: `∂T_1 = ∂r = U_0 = ω`: `−⟨T_1, ∂ⱼφ⟩ = ⟨U_0, φ⟩ⱼ`. -/
theorem section_6_1_dirac_r {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    -radialFinitePart m 1 (coordDeriv j φ) = radialFinitePartCoord m j 0 φ := sorry

/-- **[BDS04, §6.1], p. 16**: `∂ω = ω∂ = −(m − 1)T_{−1} = −(m − 1)/r = −Δr`, `m ≥ 2`: the scalar
part `∑ⱼ⟨U_0, ∂ⱼφ⟩ⱼ = −(m − 1)⟨T_{−1}, φ⟩`, and `⟨Δr, φ⟩ = ⟨T_1, Δφ⟩ = (m − 1)⟨T_{−1}, φ⟩`. -/
theorem section_6_1_dirac_omega {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 2 ≤ m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    ∑ j, radialFinitePartCoord m j 0 (coordDeriv j φ) = -(((m : ℝ) - 1) * radialFinitePart m (-1) φ) ∧
      radialFinitePart m 1 (hessianTrace φ) = ((m : ℝ) - 1) * radialFinitePart m (-1) φ := sorry

/-- **[BDS04, §6.1], p. 16**: `Δω = (m − 1)∂(1/r) = −(m − 1)U_{−2} = (m − 1)ω̄/r²`, `m ≥ 2`:
`⟨U_0, Δφ⟩ⱼ = −(m − 1)⟨U_{−2}, φ⟩ⱼ` (printed `U₂`, `section_6_1_printed`). -/
theorem section_6_1_laplace_omega {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 2 ≤ m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    radialFinitePartCoord m j 0 (hessianTrace φ) =
      -(((m : ℝ) - 1) * radialFinitePartCoord m j (-2) φ) := sorry

/-- **[BDS04, §6.2], p. 16**: `⟨U_{−m}, φ⟩ = a_m⟨Fp r₊^{−1}, Σ¹[φ]⟩ = ∫₀^∞ (1/r) dr ∫ ωφ dS(ω)`,
in coordinates. -/
theorem section_6_2 {m : ℕ} (φ : EuclideanPoint m → ℝ) (j : Fin m) :
    radialFinitePartCoord m j (-(m : ℝ)) φ =
      ∫ r in Ioi 0, r ^ (-1 : ℝ) * sphereIntegralRadialCoord m j φ r := sorry

/-- **[BDS04, §6.2], p. 16**: `⟨U_{−m}, φ⟩ = lim_{ε→0⁺} ∫_{ℝ^m∖B(0,ε)} (ω/r^m)φ(x) dV(x)`, so that
`U_{−m} = −Pv ω̄/r^m`, in coordinates. -/
theorem section_6_2_principal_value {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * φ y))
      (𝓝[>] 0) (𝓝 (radialFinitePartCoord m j (-(m : ℝ)) φ)) := sorry

/-- **[BDS04, §6.2], p. 16**: `⟨U_{−m}, φ⟩ = ∫_{ℝ^m} (ω/r^m)(φ(x) − φ(0)) dV(x)`, the integral
taken as `lim_{R→∞} ∫_{|x|<R}`, in coordinates. -/
theorem section_6_2_improper {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    Tendsto (fun R : ℝ => ∫ y in {y : EuclideanPoint m | euclideanNorm y < R},
        y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * (φ y - φ 0)))
      atTop (𝓝 (radialFinitePartCoord m j (-(m : ℝ)) φ)) := sorry

/-- **[BDS04, §6.2], p. 17**: the one-dimensional `Pv 1/x`,
`⟨Pv 1/x, φ⟩ = lim_{ε→0⁺} (∫_{−∞}^{−ε} + ∫_ε^{+∞}) φ(x)/x dx = ∫_{−∞}^{+∞} (φ(x) − φ(0))/x dx`, the
last as `lim_{R→∞} ∫_{−R}^{R}`, both equal to `∫₀^∞ (φ(x) − φ(−x))/x dx`. -/
theorem section_6_2_principal_value_one {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hc : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => (∫ x in Iic (-ε), φ x / x) + ∫ x in Ioi ε, φ x / x) (𝓝[>] 0)
        (𝓝 (∫ x in Ioi 0, (φ x - φ (-x)) / x)) ∧
      Tendsto (fun R : ℝ => ∫ x in -R..R, (φ x - φ 0) / x) atTop
        (𝓝 (∫ x in Ioi 0, (φ x - φ (-x)) / x)) := sorry

/-- **[BDS04, §6.2], p. 17**: `Pv ω̄/r^m` is a convolution operator,
`(Pv ω̄/r^m ∗ φ)(y) = lim_{ε→0⁺} ∫_{|y−x|>ε} ((y − x)‾/|y − x|) φ(x)/|y − x|^m dV(x)`, with
`(Pv ω̄/r^m ∗ φ)(y) = ⟨Pv ω̄/r^m, φ(y − ·)⟩ = −⟨U_{−m}, φ(y − ·)⟩`, in coordinates. -/
theorem section_6_2_convolution {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m)
    (y : EuclideanPoint m) :
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm (y - x)},
        -((y - x) j / euclideanNorm (y - x)) * (euclideanNorm (y - x) ^ (-(m : ℝ)) * φ x))
      (𝓝[>] 0) (𝓝 (-radialFinitePartCoord m j (-(m : ℝ)) fun z => φ (y - z))) := sorry

/-- **[BDS04, §6.2 (i)], p. 17**: `r^m ω Pv ω̄/r^m = 1`: the scalar part
`∑ⱼ⟨U_{−m}, xⱼ|x|^{m−1}φ⟩ⱼ = ∫ φ` (`Pv ω̄/r^m = −U_{−m}`, `ωω̄ = 1`), and the bivector part
vanishes. -/
theorem section_6_2_i {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    ∑ j, radialFinitePartCoord m j (-(m : ℝ)) (fun x => x j * euclideanNorm x ^ (m - 1) * φ x) =
        ∫ y, φ y ∧
      ∀ j k : Fin m,
        radialFinitePartCoord m k (-(m : ℝ)) (fun x => x j * euclideanNorm x ^ (m - 1) * φ x) =
          radialFinitePartCoord m j (-(m : ℝ)) (fun x => x k * euclideanNorm x ^ (m - 1) * φ x) := sorry

/-- **[BDS04, §6.2 (ii)], p. 17**: `Pv ω̄/r^m = (1/(m − 1)) ∂(1/r^{m−1})`, `m ≥ 2`:
`−⟨U_{−m}, φ⟩ⱼ = (1/(m − 1))(−⟨T_{1−m}, ∂ⱼφ⟩)`. -/
theorem section_6_2_ii {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 2 ≤ m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    -radialFinitePartCoord m j (-(m : ℝ)) φ =
      1 / ((m : ℝ) - 1) * -radialFinitePart m (1 - m) (coordDeriv j φ) := sorry

/-- **[BDS04, §6.2 (iii)], p. 17**: `∂(Pv ω̄/r^m) = −∂U_{−m} = −T_{−m−1} = −Fp 1/r^{m+1}`, the
scalar part `−∑ⱼ⟨U_{−m}, ∂ⱼφ⟩ⱼ = −⟨T_{−m−1}, φ⟩` (its bivector part vanishes,
`proposition_5_2_bivector`). -/
theorem section_6_2_iii {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    -∑ j, radialFinitePartCoord m j (-(m : ℝ)) (coordDeriv j φ) =
      -radialFinitePart m (-(m : ℝ) - 1) φ := sorry

/-- **[BDS04, §6.2 (iv)], p. 17**: `Δ(Pv ω̄/r^m) = ∂T_{−m−1} = −(m + 1)U_{−m−2} =
(m + 1)Fp ω̄/r^{m+2}`: `−⟨U_{−m}, Δφ⟩ⱼ = −(m + 1)⟨U_{−m−2}, φ⟩ⱼ`. -/
theorem section_6_2_iv {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    -radialFinitePartCoord m j (-(m : ℝ)) (hessianTrace φ) =
      -(((m : ℝ) + 1) * radialFinitePartCoord m j (-(m : ℝ) - 2) φ) := sorry

/-- **[BDS04, §6.3], p. 17**: `−(1/a_m)U_{−m+1} = (1/a_m) ω̄/r^{m−1}` is the fundamental solution of
the Dirac operator: `U_{1−m}` is the function `ω r^{1−m}`, `⟨U_{1−m}, φ⟩ᵢ = ∫ (xᵢ/|x|)|x|^{1−m}φ`
(with `proposition_5_2_delta`, `∂U_{−m+1} = −a_mδ`). -/
theorem section_6_3_dirac {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (i : Fin m) :
    radialFinitePartCoord m i (1 - m) φ =
      ∫ y, y i / euclideanNorm y * (euclideanNorm y ^ ((1 : ℝ) - m) * φ y) := sorry

/-- **[BDS04, §6.3], p. 17**: `∂²T_{−m+2} = ∂((−m + 2)U_{−m+1})`: `−⟨T_{2−m}, ∂ⱼφ⟩ =
(2 − m)⟨U_{1−m}, φ⟩ⱼ`. -/
theorem section_6_3_dirac_T {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    -radialFinitePart m (2 - m) (coordDeriv j φ) = (2 - m) * radialFinitePartCoord m j (1 - m) φ := sorry

/-- **[BDS04, §6.3], p. 17**: `∂²T_{−m+2} = (m − 2)a_mδ(x)`, so `−(1/a_m)(1/(m − 2))T_{−m+2}` is the
fundamental solution of the Laplace operator: `⟨T_{2−m}, Δφ⟩ = (2 − m)a_mφ(0)`, `∂² = −Δ`. -/
theorem section_6_3_laplace {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    radialFinitePart m (2 - m) (hessianTrace φ) = (2 - m) * ((sphereMeasure m).real univ * φ 0) := sorry

/-- **[BDS04, §6.3], p. 17**: the fundamental solutions of the natural powers of the Laplace
operator, `1 ≤ l`, `2l < m`:
`∂^{2l}((1/(2l − 2)) ⋯ (1/4)(1/2)(1/a_m)(1/(m − 2))(1/(m − 4)) ⋯ (1/(m − 2l)) T_{−m+2l}) = δ(x)`,
`⟨∂^{2l}T, φ⟩ = ⟨T, (−Δ)ˡφ⟩`. -/
theorem section_6_3_even {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {l : ℕ} (hl : 1 ≤ l)
    (hlm : 2 * l < m) :
    (∏ i ∈ Finset.range (l - 1), (1 / (2 * ((i : ℝ) + 1)))) * (1 / (sphereMeasure m).real univ) *
        (∏ i ∈ Finset.range l, (1 / ((m : ℝ) - 2 * ((i : ℝ) + 1)))) *
        ((-1) ^ l * radialFinitePart m (2 * l - m) (hessianTrace^[l] φ)) =
      φ 0 := sorry

/-- **[BDS04, §6.3], p. 18**: the fundamental solutions of the odd powers of the Dirac operator,
`2l + 1 < m`: `∂^{2l+1}(−(1/(2l)) ⋯ (1/4)(1/2)(1/a_m)(1/(m − 2)) ⋯ (1/(m − 2l)) U_{−m+2l+1}) = δ(x)`,
the scalar part, `⟨∂^{2l+1}U, φ⟩ = ⟨∂U, (−Δ)ˡφ⟩`. -/
theorem section_6_3_odd {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {l : ℕ}
    (hlm : 2 * l + 1 < m) :
    -((∏ i ∈ Finset.range l, (1 / (2 * ((i : ℝ) + 1)))) * (1 / (sphereMeasure m).real univ) *
          (∏ i ∈ Finset.range l, (1 / ((m : ℝ) - 2 * ((i : ℝ) + 1))))) *
        ((-1) ^ l * ∑ j, radialFinitePartCoord m j (2 * l + 1 - m)
          (coordDeriv j (hessianTrace^[l] φ))) =
      φ 0 := sorry

/-! ### §7: Clifford analysis (II) -/

/-- **[BDS04, §7], p. 18**: for a vector-valued homogeneous monogenic `P_p` of degree `p`,
`∂(xP_p(x)) = (P_p(x)x)∂ = −(m + 2p)P_p(x)` and `ΔP_p = 0`; in coordinates,
`∑ⱼᵢₖ ∂ⱼ(xᵢPₖ) eⱼeᵢeₖ = ∑ⱼᵢₖ ∂ⱼ(xᵢPₖ) eₖeᵢeⱼ = −(m + 2p)∑ₖ Pₖ eₖ` and `ΔPₖ = 0`. -/
theorem section_7 {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (x : EuclideanPoint m) :
    (∑ j, ∑ i, ∑ k, coordDeriv j (fun y => y i * P k y) x •
        (euclideanCliffordGenerator j *
          (euclideanCliffordGenerator i * euclideanCliffordGenerator k))
      = ∑ k, P k x • (-((m : ℝ) + 2 * p) • euclideanCliffordGenerator k)) ∧
    (∑ j, ∑ i, ∑ k, coordDeriv j (fun y => y i * P k y) x •
        ((euclideanCliffordGenerator k * euclideanCliffordGenerator i) *
          euclideanCliffordGenerator j)
      = ∑ k, P k x • (-((m : ℝ) + 2 * p) • euclideanCliffordGenerator k)) ∧
    ∀ k, hessianTrace (P k) = 0 := sorry

/-- **[BDS04, Lemma 7.1], p. 18**: for a vector-valued monogenic homogeneous polynomial `P_p` of
degree `p`, `∂(xP_p(x)x) = −(m + 2p + 2)P_p(x)x − (m − 2)xP_p(x)` (for every `p`, the source's
`p ≠ 0` included). -/
theorem lemma_7_1 {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (x : EuclideanPoint m) :
    smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
      -((m : ℝ) + 2 * p + 2) • ((∑ k, P k x • euclideanCliffordGenerator k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) -
        ((m : ℝ) - 2) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          ∑ k, P k x • euclideanCliffordGenerator k) := sorry

/-- **[BDS04, Lemma 7.2], p. 20**, as its proof and the list before it conclude:
`∂_ω(P_p(ω)ω) = −(p + 1)ωP_p(ω)ω + (m − 2)P_p(ω)` on the unit sphere, with `∂_ω = ωΓ_ω`
(`Γ_ω = −ω∂_ω`, [BDS04, §2]), `Γ` acting on the homogeneous extension `P_p(x)x`. -/
theorem lemma_7_2 {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {x : EuclideanPoint m} (hx : euclideanNorm x = 1) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * smoothAngular
        (fun y => (∑ k, P k y • euclideanCliffordGenerator k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
      -((p : ℝ) + 1) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          (∑ k, P k x • euclideanCliffordGenerator k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) +
        ((m : ℝ) - 2) • ∑ k, P k x • euclideanCliffordGenerator k := sorry

/-- **[BDS04, §7], p. 18**: `(xP_p)∂ = (m − 2)P_p`, `(P_px)∂ = −(m + 2p)P_p` and
`(xP_px)∂ = −(m + 2p + 2)xP_p − (m − 2)P_px`, with `∂(xP_p) = −(m + 2p)P_p` and
`∂(P_px) = (m − 2)P_p`. -/
theorem section_7_dirac {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (x : EuclideanPoint m) :
    smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • euclideanCliffordGenerator k) x =
        -((m : ℝ) + 2 * p) • ∑ k, P k x • euclideanCliffordGenerator k ∧
      smoothDirac (fun y => (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        ((m : ℝ) - 2) • ∑ k, P k x • euclideanCliffordGenerator k ∧
      smoothRightDirac (fun y => (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        -((m : ℝ) + 2 * p) • ∑ k, P k x • euclideanCliffordGenerator k ∧
      smoothRightDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • euclideanCliffordGenerator k) x =
        ((m : ℝ) - 2) • ∑ k, P k x • euclideanCliffordGenerator k ∧
      smoothRightDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        -((m : ℝ) + 2 * p + 2) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          ∑ k, P k x • euclideanCliffordGenerator k) -
        ((m : ℝ) - 2) • ((∑ k, P k x • euclideanCliffordGenerator k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) := sorry

/-- **[BDS04, §7], p. 18**, with `Δ = −∂²`: `ΔP_p = Δ(xP_p) = Δ(P_px) = 0` and, as `∂` applied to
Lemma 7.1 gives, `Δ(xP_px) = 2(m − 2)P_p` (printed `−2(m − 2)P_p`, `section_7_laplace_printed`). -/
theorem section_7_laplace {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (x : EuclideanPoint m) :
    (-smoothDirac (smoothDirac (fun y => ∑ k, P k y • euclideanCliffordGenerator k)) x = 0 ∧
      -smoothDirac (smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • euclideanCliffordGenerator k)) x = 0 ∧
      -smoothDirac (smoothDirac (fun y => (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y)) x = 0) ∧
    -smoothDirac (smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y)) x =
      (2 * ((m : ℝ) - 2)) • ∑ k, P k x • euclideanCliffordGenerator k := sorry

/-- **[BDS04, §7], p. 19**: for `P_p = ∂S_{p+1}`, `S_{p+1}` homogeneous of degree `p + 1`,
`xP_p(x) + P_p(x)x = −2(p + 1)S_{p+1}(x)` (and so `ωP_p(ω) + P_p(ω)ω = −2(p + 1)S_{p+1}(ω)`,
p. 21). -/
theorem section_7_scalar {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} {S : EuclideanPoint m → ℝ}
    (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x) (x : EuclideanPoint m) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * (∑ k, P k x • euclideanCliffordGenerator k) +
        (∑ k, P k x • euclideanCliffordGenerator k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x =
      (-2 * ((p : ℝ) + 1) * S x) • (1 : EuclideanCliffordAlgebra m) := sorry

/-- **[BDS04, §7], p. 20**, the formulas for `∂_ω` on the unit sphere, `∂_ωF = ∂F − ωEF`,
`F∂_ω = F∂ − (EF)ω` (`∂ = ω∂_r + ∂_ω/r`, `E = r∂_r`), each function read through its homogeneous
polynomial extension: `∂_ωP_p = −pωP_p`, `P_p∂_ω = −pP_pω`, `ω∂_ωP_p = P_p∂_ωω = pP_p`,
`∂_ω(ωP_p) = (P_pω)∂_ω = −(m + p − 1)P_p`, `∂_ω(P_pω) = (ωP_p)∂_ω = (m − 2)P_p − (p + 1)ωP_pω`,
`∂_ω(ωP_pω) = −(m + p)P_pω − (m − 2)ωP_p`, `(ωP_pω)∂_ω = −(m + p)ωP_p − (m − 2)P_pω`, and
`∂_ω²P_p = P_p∂_ω² = p(m + p − 1)P_p`. -/
theorem section_7_omega {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {x : EuclideanPoint m} (hx : euclideanNorm x = 1) :
    (sphericalDiracOmega (fun y => ∑ k, P k y • euclideanCliffordGenerator k) x =
        -(p : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          ∑ k, P k x • euclideanCliffordGenerator k) ∧
      sphericalDiracOmegaRight (fun y => ∑ k, P k y • euclideanCliffordGenerator k) x =
        -(p : ℝ) • ((∑ k, P k x • euclideanCliffordGenerator k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x)) ∧
    (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
        sphericalDiracOmega (fun y => ∑ k, P k y • euclideanCliffordGenerator k) x =
        (p : ℝ) • ∑ k, P k x • euclideanCliffordGenerator k ∧
      sphericalDiracOmegaRight (fun y => ∑ k, P k y • euclideanCliffordGenerator k) x *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x =
        (p : ℝ) • ∑ k, P k x • euclideanCliffordGenerator k) ∧
    (sphericalDiracOmega (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • euclideanCliffordGenerator k) x =
        -((m : ℝ) + p - 1) • ∑ k, P k x • euclideanCliffordGenerator k ∧
      sphericalDiracOmegaRight (fun y => (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        -((m : ℝ) + p - 1) • ∑ k, P k x • euclideanCliffordGenerator k) ∧
    (sphericalDiracOmega (fun y => (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        ((m : ℝ) - 2) • ∑ k, P k x • euclideanCliffordGenerator k -
          ((p : ℝ) + 1) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
            (∑ k, P k x • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x) ∧
      sphericalDiracOmegaRight (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • euclideanCliffordGenerator k) x =
        ((m : ℝ) - 2) • ∑ k, P k x • euclideanCliffordGenerator k -
          ((p : ℝ) + 1) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
            (∑ k, P k x • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x)) ∧
    (sphericalDiracOmega (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        -((m : ℝ) + p) • ((∑ k, P k x • euclideanCliffordGenerator k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) -
          ((m : ℝ) - 2) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
            ∑ k, P k x • euclideanCliffordGenerator k) ∧
      sphericalDiracOmegaRight (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        -((m : ℝ) + p) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x *
          ∑ k, P k x • euclideanCliffordGenerator k) -
          ((m : ℝ) - 2) • ((∑ k, P k x • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x)) ∧
    (sphericalDiracOmega (fun y => -(p : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • euclideanCliffordGenerator k)) x =
        ((p : ℝ) * ((m : ℝ) + p - 1)) • ∑ k, P k x • euclideanCliffordGenerator k ∧
      sphericalDiracOmegaRight (fun y => -(p : ℝ) • ((∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y)) x =
        ((p : ℝ) * ((m : ℝ) + p - 1)) • ∑ k, P k x • euclideanCliffordGenerator k) := sorry

/-- **[BDS04, §7], p. 20**: `Δ*P_p = −p(p + m − 2)P_p` on the unit sphere, in coordinates, `Δ*`
read through `Δ = ∂_r² + ((m − 1)/r)∂_r + Δ*/r²` of §2: `Δ* = r²Δ − E² − (m − 2)E`. -/
theorem section_7_laplace_beltrami {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (k : Fin m) {x : EuclideanPoint m}
    (hx : euclideanNorm x = 1) :
    euclideanNorm x ^ 2 * hessianTrace (P k) x - eulerOp (eulerOp (P k)) x -
        ((m : ℝ) - 2) * eulerOp (P k) x = -((p : ℝ) * (p + m - 2)) * P k x := sorry

/-! ### §8: generalized spherical means (II) -/

/-- **[BDS04, Proposition 8.1], p. 22**: `Σ⁰_p[φ]` is an even test function on the real `r`-axis,
its derivatives of odd order vanish at `r = 0`, and
`{∂_r^{2l} Σ⁰_p[φ]}_{r=0} = (2l)!/((2k + 2l)! C(k + l)) Δ^{k+l}(φP_p)(0)`, `k = ⌊p/2⌋`,
`C(l) = 2^{2l} l!/(2l)! · Γ(m/2 + l)/Γ(m/2)`; in coordinates and times `a_m`,
`a_mΣ⁰_p[φ](r) = ∑ₖ rᵉ∫ Pₖ(ω)φ(rω) dσ eₖ`. -/
theorem proposition_8_1 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (k : Fin m) :
    (∀ r, (-r) ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ (-r) =
      r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) ∧
    (∀ n : ℕ, Odd n → iteratedDeriv n
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) 0 = 0) ∧
    ∀ l : ℕ, iteratedDeriv (2 * l)
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) 0 =
        (2 * l).factorial / ((2 * (p / 2 + l)).factorial *
          (2 ^ (2 * (p / 2 + l)) * (p / 2 + l).factorial / (2 * (p / 2 + l)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l : ℕ)) / Real.Gamma (m / 2)))) *
          ((sphereMeasure m).real univ * (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0) := sorry

/-- **[BDS04, Remark 8.3], p. 23**: `∫_{S^{m−1}} P_p(ω) dS(ω) = 0` for `p ≥ 1`, `P_p(ω)` being a
spherical harmonic, hence `{Σ⁰_p[φ]}_{r=0} = 0`; in coordinates. -/
theorem remark_8_3 {m p : ℕ} (hp : 1 ≤ p) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (φ : EuclideanPoint m → ℝ) (k : Fin m) :
    ∫ u, P k (euclideanSpaceEquiv m u) ∂sphereMeasure m = 0 ∧
      sphereIntegralRadialWeight m (P k) φ 0 = 0 := sorry

/-- **[BDS04, Proposition 8.4], p. 23**: `Σ¹_p[φ]` and `Σ³_p[φ]` are odd test functions on the
real `r`-axis, their derivatives of even order vanish at `r = 0`, and the derivatives of odd
order are `{∂_r^{2l+1} Σ¹_p[φ]}_{r=0} = (−1)^{k+l+1}(2l + 1)!/((2k + 2l + 1)! C(k + l + 1))
⟨(∂^{2k+2l+1}δ)P_p, φ⟩`, `k = ⌊p/2⌋`; in coordinates (`Σ¹_p` and `Σ³_p` have the same, assembled
with `eⱼeₖ` and `eₖeⱼ`) and times `a_m`, the pairing written out by [BDS04, Remark 8.5] as
`⟨(∂^{2K+1}δ)P_p, φ⟩ = (−1)^{K+1} ∑ⱼₖ ∂ⱼΔ^K(Pₖφ)(0) eⱼeₖ`. -/
theorem proposition_8_4 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (j k : Fin m) :
    (∀ r, (-r) ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ (-r) =
      -(r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r)) ∧
    (∀ n : ℕ, Even n → iteratedDeriv n
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) 0 = 0) ∧
    ∀ l : ℕ, iteratedDeriv (2 * l + 1)
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) 0 =
        (2 * l + 1).factorial / ((2 * (p / 2 + l) + 1).factorial *
          (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
            (2 * (p / 2 + l + 1)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) *
          ((sphereMeasure m).real univ *
            coordDeriv j (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0) := sorry

/-- **[BDS04, Proposition 8.7 (i), (ii)], p. 25**: `Σ⁰_p[φ∂] = (∂_r + (m + 2k − 1)/r) Σ¹_p[φ]`,
`k = ⌊p/2⌋`, where `Σ⁰_p[φ∂]` is the mean of `rᵉ ∂φ P_p(ω)`; times `a_m r`, `r > 0`. -/
theorem proposition_8_7_i_ii {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) (coordDeriv j φ) r) •
        (euclideanCliffordGenerator j * euclideanCliffordGenerator k) =
      r • ∑ j, ∑ k, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * P k x) φ t) r •
          (euclideanCliffordGenerator j * euclideanCliffordGenerator k) +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) - 1) • ∑ j, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) •
          (euclideanCliffordGenerator j * euclideanCliffordGenerator k) := sorry

/-- **[BDS04, Proposition 8.7 (iii), (iv)], p. 25**: `Σ⁰_p[∂φ] = (∂_r + (m + 2k − 1)/r) Σ³_p[φ]`,
where `Σ⁰_p[∂φ]` is the mean of `rᵉ P_p(ω) ∂φ`; times `a_m r`, `r > 0`. -/
theorem proposition_8_7_iii_iv {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) (coordDeriv j φ) r) •
        (euclideanCliffordGenerator k * euclideanCliffordGenerator j) =
      r • ∑ j, ∑ k, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * P k x) φ t) r •
          (euclideanCliffordGenerator k * euclideanCliffordGenerator j) +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) - 1) • ∑ j, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) •
          (euclideanCliffordGenerator k * euclideanCliffordGenerator j) := sorry

/-- **[BDS04, Proposition 8.8 (i), (ii)], p. 26**: `rΣ¹_{2k}[φ∂] = (−r∂_r + 2k)Σ⁰_{2k}[φ]` and
`rΣ¹_{2k+1}[φ∂] = (−r∂_r + 2k + 2)Σ⁰_{2k+1}[φ]`, i.e. `(−r∂_r + p + e)Σ⁰_p[φ]`, where
`Σ¹_p[φ∂]` is the mean of `rᵉ ∂φ ωP_p(ω)`; times `a_m`, `r > 0`. -/
theorem proposition_8_8_i_ii {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        (euclideanCliffordGenerator j *
          (euclideanCliffordGenerator i * euclideanCliffordGenerator k)) =
      -r • ∑ k, deriv (fun t => t ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ t) r •
          euclideanCliffordGenerator k +
        ((p : ℝ) + ((p % 2 : ℕ) : ℝ)) •
          ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) •
            euclideanCliffordGenerator k := sorry

/-- **[BDS04, Proposition 8.8 (iii), (iv)], p. 26**: `rΣ³_p[∂φ] = (−r∂_r + p + e)Σ⁰_p[φ]`, where
`Σ³_p[∂φ]` is the mean of `rᵉ P_p(ω) ω ∂φ`; times `a_m`, `r > 0`. -/
theorem proposition_8_8_iii_iv {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        ((euclideanCliffordGenerator k * euclideanCliffordGenerator i) *
          euclideanCliffordGenerator j) =
      -r • ∑ k, deriv (fun t => t ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ t) r •
          euclideanCliffordGenerator k +
        ((p : ℝ) + ((p % 2 : ℕ) : ℝ)) •
          ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) •
            euclideanCliffordGenerator k := sorry

/-- **[BDS04, Remark 8.6], p. 24**: `∫_{S^{m−1}} ωP_p(ω) dS = ∫_{S^{m−1}} P_p(ω)ω dS = 0`
(`p + m ≥ 2`), in coordinates assembled, and hence `{∂_rΣ¹_{2k+1}[φ]}_{r=0} =
{∂_rΣ³_{2k+1}[φ]}_{r=0} = 0`, times `a_m`. -/
theorem remark_8_6 {m p : ℕ} (hpm : 1 < p + m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) :
    ∑ j, ∑ k, (∫ u, (euclideanSpaceEquiv m u) j * P k (euclideanSpaceEquiv m u) ∂sphereMeasure m) •
        (euclideanCliffordGenerator j * euclideanCliffordGenerator k) = 0 ∧
      ∑ j, ∑ k, (∫ u, (euclideanSpaceEquiv m u) j * P k (euclideanSpaceEquiv m u)
        ∂sphereMeasure m) • (euclideanCliffordGenerator k * euclideanCliffordGenerator j) = 0 := sorry

/-- **[BDS04, Remark 8.6], p. 24**: `{∂_rΣ¹_{2k+1}[φ]}_{r=0} = {∂_rΣ³_{2k+1}[φ]}_{r=0} = 0`, times
`a_m`, in coordinates assembled. -/
theorem remark_8_6_derivative {m p : ℕ} (hp : Odd p) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ∑ j, ∑ k, deriv (fun r => r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) 0 •
        (euclideanCliffordGenerator j * euclideanCliffordGenerator k) = 0 ∧
      ∑ j, ∑ k, deriv (fun r => r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) 0 •
        (euclideanCliffordGenerator k * euclideanCliffordGenerator j) = 0 := sorry

/-! ### §9: the distributions `T_{λ,p}`, `U_{λ,p}`, `V_{λ,p}` -/

/-- **[BDS04, Example 9.1], p. 27**: `T_{−m−p,p} = Pv P_p(ω)/r^m`, `p ≥ 1`: in coordinates,
`⟨T_{−m−p,p}, φ⟩ = ∑ₖ cₖ eₖ` with `cₖ = lim_{ε→0⁺} ∫_{|x|>ε} Pₖ(ω) φ(x)/|x|^m dV(x)`. -/
theorem example_9_1 {m p : ℕ} (hp : 1 ≤ p) (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    ∃ c : Fin m → ℝ, (∀ k, Tendsto (fun ε : ℝ =>
        ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
          euclideanNorm y ^ (-(m : ℝ)) * (P k ((euclideanNorm y)⁻¹ • y) * φ y))
      (𝓝[>] 0) (𝓝 (c k))) ∧
      sphericalMonogenicT m p P (-(m : ℝ) - p) φ = ∑ k, c k • euclideanCliffordGenerator k := sorry

/-- **[BDS04, §9], p. 27**, `λ` complex, in coordinates: with `G = rᵉ∫Pₖ(ω)φ(rω)dσ` (for `T`)
and `μ = λ + m − 1 + p_e`, `⟨Fp r₊^μ, G⟩` (`finitePartCont`) is holomorphic off
`{−1, −2, …}`, is the finite part on the real strips, has at `μ = −2l − 1` the residue
`a_mΔ^K(Pₖφ)(0)/((2K)! C(K))`, `K = l + ⌊p/2⌋`, no pole at `μ = −2l − 2`, and `⟨x₊^μ/Γ(μ + 1), G⟩`
is entire. -/
theorem section_9_T {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (k : Fin m) :
    (∀ μ : ℂ, (∀ n : ℕ, μ ≠ -(n : ℂ) - 1) →
      DifferentiableAt ℂ (finitePartCont fun x => ((fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) x : ℂ)) μ) ∧
    (∀ (N : ℕ) (μ : ℝ), -(N : ℝ) - 1 < μ → (N = 0 ∨ μ < -(N : ℝ)) →
      finitePartCont (fun x => ((fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) x : ℂ)) μ = finitePart N μ (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r)) ∧
    (∀ l : ℕ, Tendsto (fun μ : ℂ => (μ + (2 * l : ℕ) + 1) * finitePartCont (fun x => ((fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) x : ℂ)) μ)
      (𝓝[≠] (-((2 * l : ℕ) : ℂ) - 1))
      (𝓝 (((sphereMeasure m).real univ * (hessianTrace^[l + p / 2] (fun x => P k x * φ x)) 0 /
        (2 ^ (2 * (l + p / 2)) * (l + p / 2).factorial / (2 * (l + p / 2)).factorial *
          (Real.Gamma (m / 2 + (l + p / 2 : ℕ)) / Real.Gamma (m / 2))) /
        ((2 * (l + p / 2)).factorial : ℝ) : ℝ) : ℂ))) ∧
    (∀ l : ℕ, Tendsto (fun μ : ℂ =>
        (μ + (2 * l + 1 : ℕ) + 1) * finitePartCont (fun x => ((fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) x : ℂ)) μ)
      (𝓝[≠] (-((2 * l + 1 : ℕ) : ℂ) - 1)) (𝓝 0)) ∧
    Differentiable ℂ (finitePartGammaCont fun x => ((fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) x : ℂ)) := sorry

/-- **[BDS04, §9], p. 27**, `λ` complex, for `U_{λ,p}` and `V_{λ,p}` in coordinates: with
`G = rᵉ∫ωⱼPₖ(ω)φ(rω)dσ`, the continuation is holomorphic off `{−1, −2, …}`, is the finite part
on the real strips, has at `μ = −2l − 2` the residue `a_m∂ⱼΔ^K(Pₖφ)(0)/((2K + 1)! C(K + 1))`, no
pole at `μ = −2l − 1`, and its `Γ`-normalization is entire. -/
theorem section_9_UV {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j k : Fin m) :
    (∀ μ : ℂ, (∀ n : ℕ, μ ≠ -(n : ℂ) - 1) →
      DifferentiableAt ℂ (finitePartCont fun x => ((fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) x : ℂ)) μ) ∧
    (∀ (N : ℕ) (μ : ℝ), -(N : ℝ) - 1 < μ → (N = 0 ∨ μ < -(N : ℝ)) →
      finitePartCont (fun x => ((fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) x : ℂ)) μ = finitePart N μ (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r)) ∧
    (∀ l : ℕ, Tendsto (fun μ : ℂ =>
        (μ + (2 * l + 1 : ℕ) + 1) * finitePartCont (fun x => ((fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) x : ℂ)) μ)
      (𝓝[≠] (-((2 * l + 1 : ℕ) : ℂ) - 1))
      (𝓝 (((sphereMeasure m).real univ *
          coordDeriv j (hessianTrace^[l + p / 2] (fun x => P k x * φ x)) 0 /
        (2 ^ (2 * (l + p / 2 + 1)) * (l + p / 2 + 1).factorial / (2 * (l + p / 2 + 1)).factorial *
          (Real.Gamma (m / 2 + (l + p / 2 + 1 : ℕ)) / Real.Gamma (m / 2))) /
        ((2 * (l + p / 2) + 1).factorial : ℝ) : ℝ) : ℂ))) ∧
    (∀ l : ℕ, Tendsto (fun μ : ℂ => (μ + (2 * l : ℕ) + 1) * finitePartCont (fun x => ((fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) x : ℂ)) μ)
      (𝓝[≠] (-((2 * l : ℕ) : ℂ) - 1)) (𝓝 0)) ∧
    Differentiable ℂ (finitePartGammaCont fun x => ((fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) x : ℂ)) := sorry

/-- **[BDS04, Example 9.1], p. 28**: `U_{−m−p,p} = Pv ωP_p(ω)/r^m` (for `p = 2k` this is the
`U_{−m−2k,2k}` of Remark 10.4, p. 30), the Clifford-valued principal value read through every
linear functional `ℓ` of `R_{0,m}`:
`ℓ⟨U_{−m−p,p}, φ⟩ = lim_{ε→0⁺} ∫_{|x|>ε} ℓ(ωP_p(ω)) φ(x)/|x|^m dV(x)`. -/
theorem example_9_1_U {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y) *
            ∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicU m p P (-(m : ℝ) - p) φ))) := sorry

/-- **[BDS04, Example 9.1], p. 28**: `V_{−m−p,p} = Pv P_p(ω)ω/r^m`, read through every linear
functional. -/
theorem example_9_1_V {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ ((∑ k, P k ((euclideanNorm y)⁻¹ • y) • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNorm y)⁻¹ • y)) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicV m p P (-(m : ℝ) - p) φ))) := sorry

/-- **[BDS04, Example 9.1], p. 28**: `Pv ωP_p(ω)/r^m + Pv P_p(ω)ω/r^m = −2(p + 1) Pv S_{p+1}(ω)/r^m`
for `P_p = ∂S_{p+1}`: `⟨U_{−m−p,p}, φ⟩ + ⟨V_{−m−p,p}, φ⟩ = −2(p + 1)c`, where
`c = lim_{ε→0⁺} ∫_{|x|>ε} S_{p+1}(ω)φ(x)/|x|^m dV(x)`. -/
theorem example_9_1_decomposition {m p : ℕ} (hm : 0 < m) (hpm : 1 < p + m)
    {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    {S : EuclideanPoint m → ℝ} (hS : ∀ k, P k = coordDeriv k S)
    (hSs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S) (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hcs : HasCompactSupport φ) :
    ∃ c : ℝ, Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) * (S ((euclideanNorm y)⁻¹ • y) * φ y)) (𝓝[>] 0) (𝓝 c) ∧
      sphericalMonogenicU m p P (-(m : ℝ) - p) φ + sphericalMonogenicV m p P (-(m : ℝ) - p) φ =
        (-2 * ((p : ℝ) + 1) * c) • (1 : EuclideanCliffordAlgebra m) := sorry

/-! ### §10: the Dirac operator on `T_{λ,p}` -/

/-- **[BDS04, Proposition 10.1], p. 28**: for `λ + m − 1 + p_e ≠ 0, −1, −2, …`,
`∂T_{λ,p} = λU_{λ−1,p}` and `T_{λ,p}∂ = λV_{λ−1,p}`. -/
theorem proposition_10_1 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hs : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    leftDiracFunctional (sphericalMonogenicT m p P s) φ =
        s • sphericalMonogenicU m p P (s - 1) φ ∧
      rightDiracFunctional (sphericalMonogenicT m p P s) φ =
        s • sphericalMonogenicV m p P (s - 1) φ := sorry

/-- **[BDS04, Example 10.2], p. 29**, `m ≥ 2`: `T_{−p,p} = P_p(ω)`, `U_{−p−1,p} = ωP_p(ω)/r`,
`V_{−p−1,p} = P_p(ω)ω/r`, and by Proposition 10.1 `∂P_p(ω) = −(p/r)ωP_p(ω)`,
`P_p(ω)∂ = −(p/r)P_p(ω)ω`; `ω = y/|y|`. -/
theorem example_10_2 {m p : ℕ} (hm : 2 ≤ m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    sphericalMonogenicT m p P (-p) φ =
        ∑ k, (∫ y, P k ((euclideanNorm y)⁻¹ • y) * φ y) • euclideanCliffordGenerator k ∧
      sphericalMonogenicU m p P (-p - 1) φ = ∑ i, ∑ k, (∫ y, euclideanNorm y ^ (-1 : ℝ) *
        (((euclideanNorm y)⁻¹ • y) i * P k ((euclideanNorm y)⁻¹ • y) * φ y)) •
        (euclideanCliffordGenerator i * euclideanCliffordGenerator k) ∧
      sphericalMonogenicV m p P (-p - 1) φ = ∑ i, ∑ k, (∫ y, euclideanNorm y ^ (-1 : ℝ) *
        (((euclideanNorm y)⁻¹ • y) i * P k ((euclideanNorm y)⁻¹ • y) * φ y)) •
        (euclideanCliffordGenerator k * euclideanCliffordGenerator i) ∧
      leftDiracFunctional (sphericalMonogenicT m p P (-p)) φ =
        (-(p : ℝ)) • sphericalMonogenicU m p P (-p - 1) φ ∧
      rightDiracFunctional (sphericalMonogenicT m p P (-p)) φ =
        (-(p : ℝ)) • sphericalMonogenicV m p P (-p - 1) φ := sorry

/-- **[BDS04, Proposition 10.3], p. 29**: for `λ + m − 1 + p_e = 0`,
`∂T_{−m+1−p_e,p} = −(m + p_e − 1)U_{−m−p_e,p}` and
`T_{−m+1−p_e,p}∂ = −(m + p_e − 1)V_{−m−p_e,p}`. -/
theorem proposition_10_3 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    leftDiracFunctional (sphericalMonogenicT m p P (-m + 1 - ((2 * (p / 2) : ℕ) : ℝ))) φ =
        (-((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) - 1)) •
          sphericalMonogenicU m p P (-m - ((2 * (p / 2) : ℕ) : ℝ)) φ ∧
      rightDiracFunctional (sphericalMonogenicT m p P (-m + 1 - ((2 * (p / 2) : ℕ) : ℝ))) φ =
        (-((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) - 1)) •
          sphericalMonogenicV m p P (-m - ((2 * (p / 2) : ℕ) : ℝ)) φ := sorry

/-- **[BDS04, Remark 10.4], p. 30**: the distributions of Proposition 10.3 and their neighbours
are locally integrable functions, `T_{−m−2k+1,2k} = P_{2k}(ω)/r^{m−1}`,
`T_{−m−2k+1,2k+1} = P_{2k+1}(ω)/r^{m−2}`, `U_{−m−2k,2k+1} = ωP_{2k+1}(ω)/r^{m−1}`; stated for
every `λ` with `λ + p > −m`: `T_{λ,p} = r^{λ+p}P_p(ω)`, `U_{λ,p} = r^{λ+p}ωP_p(ω)`,
`V_{λ,p} = r^{λ+p}P_p(ω)ω`, `ω = y/|y|`. -/
theorem remark_10_4 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hs : -(m : ℝ) < s + p) :
    sphericalMonogenicT m p P s φ = ∑ k, (∫ y, euclideanNorm y ^ (s + p) *
        (P k ((euclideanNorm y)⁻¹ • y) * φ y)) • euclideanCliffordGenerator k ∧
      sphericalMonogenicU m p P s φ = ∑ i, ∑ k, (∫ y, euclideanNorm y ^ (s + p) *
        (((euclideanNorm y)⁻¹ • y) i * P k ((euclideanNorm y)⁻¹ • y) * φ y)) •
        (euclideanCliffordGenerator i * euclideanCliffordGenerator k) ∧
      sphericalMonogenicV m p P s φ = ∑ i, ∑ k, (∫ y, euclideanNorm y ^ (s + p) *
        (((euclideanNorm y)⁻¹ • y) i * P k ((euclideanNorm y)⁻¹ • y) * φ y)) •
        (euclideanCliffordGenerator k * euclideanCliffordGenerator i) := sorry

/-- **[BDS04, Proposition 10.5 (i), (iii)], p. 30**: for `λ + m − 1 + p_e = −2l`,
`∂T_{−m+1−p_e−2l,p} = −(m + p_e + 2l − 1)U_{−m−p_e−2l,p}` (`p_e = 2k`), and the same for
`T_{λ,p}∂` with `V` ("similar formulae"); stated for every `l`, `l = 0` being Proposition 10.3. -/
theorem proposition_10_5_i_iii {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    leftDiracFunctional
        (sphericalMonogenicT m p P (-m + 1 - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l - 1)) •
          sphericalMonogenicU m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ ∧
      rightDiracFunctional
        (sphericalMonogenicT m p P (-m + 1 - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l - 1)) •
          sphericalMonogenicV m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ := sorry

/-- **[BDS04, Proposition 10.5 (ii), (iv)], p. 30**: for `λ + m − 1 + p_e = −2l − 1`,
`∂T_{−m−p_e−2l,p} = −(m + p_e + 2l)U_{−m−p_e−2l−1,p} +
a_m(−1)^{k+l+1}(∂^{2k+2l+1}δ)P_p/((2k + 2l + 1)! C(k + l + 1))`, `k = ⌊p/2⌋`, and the same for
`T_{λ,p}∂` with `V` and `P_p(∂^{2k+2l+1}δ)`; the last term applied to `φ` written out by
[BDS04, Remark 8.5], `(−1)^{K+1}⟨(∂^{2K+1}δ)P_p, φ⟩ = ∑ⱼₖ ∂ⱼΔ^K(Pₖφ)(0) eⱼeₖ`, `K = k + l`. -/
theorem proposition_10_5_ii_iv {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    leftDiracFunctional (sphericalMonogenicT m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l)) •
          sphericalMonogenicU m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ +
        ∑ j, ∑ k, ((sphereMeasure m).real univ *
          coordDeriv j (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0 /
          ((2 * (p / 2 + l) + 1).factorial *
            (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
              (2 * (p / 2 + l + 1)).factorial *
              (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2))))) •
          (euclideanCliffordGenerator j * euclideanCliffordGenerator k) ∧
      rightDiracFunctional
        (sphericalMonogenicT m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l)) •
          sphericalMonogenicV m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ +
        ∑ j, ∑ k, ((sphereMeasure m).real univ *
          coordDeriv j (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0 /
          ((2 * (p / 2 + l) + 1).factorial *
            (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
              (2 * (p / 2 + l + 1)).factorial *
              (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2))))) •
          (euclideanCliffordGenerator k * euclideanCliffordGenerator j) := sorry

/-! ### §11: the Dirac operator on `U_{λ,p}` and `V_{λ,p}` -/

/-- **[BDS04, Proposition 11.1], p. 31**: for `λ + m − 1 + p_e ≠ 0, −1, −2, …`,
`∂U_{λ,p} = V_{λ,p}∂ = −(λ + m − 1 + 2p)T_{λ−1,p}`, i.e. `−(λ + m − 1 + 4k)T_{λ−1,2k}` and
`−(λ + m + 1 + 4k)T_{λ−1,2k+1}`. -/
theorem proposition_11_1 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hs : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    leftDiracFunctional (sphericalMonogenicU m p P s) φ =
        (-(s + m - 1 + 2 * p)) • sphericalMonogenicT m p P (s - 1) φ ∧
      rightDiracFunctional (sphericalMonogenicV m p P s) φ =
        (-(s + m - 1 + 2 * p)) • sphericalMonogenicT m p P (s - 1) φ := sorry

/-- **[BDS04, Example 11.2], p. 31**: `U_{1,p} = r^{p+1}ωP_p(ω)`, `T_{0,p} = r^pP_p(ω)`, and
`∂U_{1,p} = −(m + 2p)r^pP_p(ω)`, also for `V_{1,p}∂`. -/
theorem example_11_2 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    sphericalMonogenicU m p P 1 φ = ∑ i, ∑ k, (∫ y, euclideanNorm y ^ ((p : ℝ) + 1) *
        (((euclideanNorm y)⁻¹ • y) i * P k ((euclideanNorm y)⁻¹ • y) * φ y)) •
        (euclideanCliffordGenerator i * euclideanCliffordGenerator k) ∧
      sphericalMonogenicT m p P 0 φ = ∑ k, (∫ y, euclideanNorm y ^ (p : ℝ) *
        (P k ((euclideanNorm y)⁻¹ • y) * φ y)) • euclideanCliffordGenerator k ∧
      leftDiracFunctional (sphericalMonogenicU m p P 1) φ =
        (-((m : ℝ) + 2 * p)) • sphericalMonogenicT m p P 0 φ ∧
      rightDiracFunctional (sphericalMonogenicV m p P 1) φ =
        (-((m : ℝ) + 2 * p)) • sphericalMonogenicT m p P 0 φ := sorry

/-- **[BDS04, Example 11.3], p. 31**, `p ≥ 1`, `m ≥ 2`: `U_{−p,p} = ωP_p(ω) = Q^{(l)}_p`,
`V_{−p,p} = P_p(ω)ω = Q^{(r)}_p`, `T_{−p−1,p} = P_p(ω)/r`, and
`∂U_{−p,p} = V_{−p,p}∂ = −(m + p − 1)T_{−p−1,p}`: `∂(ωP_p(ω)) = (P_p(ω)ω)∂ =
−(m + p − 1)P_p(ω)/r`. -/
theorem example_11_3 {m p : ℕ} (hp : 1 ≤ p) (hm : 2 ≤ m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    sphericalMonogenicU m p P (-p) φ = ∑ i, ∑ k, (∫ y, ((euclideanNorm y)⁻¹ • y) i *
        P k ((euclideanNorm y)⁻¹ • y) * φ y) •
        (euclideanCliffordGenerator i * euclideanCliffordGenerator k) ∧
      sphericalMonogenicV m p P (-p) φ = ∑ i, ∑ k, (∫ y, ((euclideanNorm y)⁻¹ • y) i *
        P k ((euclideanNorm y)⁻¹ • y) * φ y) •
        (euclideanCliffordGenerator k * euclideanCliffordGenerator i) ∧
      sphericalMonogenicT m p P (-p - 1) φ = ∑ k, (∫ y, euclideanNorm y ^ (-1 : ℝ) *
        (P k ((euclideanNorm y)⁻¹ • y) * φ y)) • euclideanCliffordGenerator k ∧
      leftDiracFunctional (sphericalMonogenicU m p P (-p)) φ =
        (-((m : ℝ) + p - 1)) • sphericalMonogenicT m p P (-p - 1) φ ∧
      rightDiracFunctional (sphericalMonogenicV m p P (-p)) φ =
        (-((m : ℝ) + p - 1)) • sphericalMonogenicT m p P (-p - 1) φ := sorry

/-- **[BDS04, Proposition 11.4], p. 32**: for `λ + m − 1 + p_e = 0`,
`∂U_{−m−p_e+1,p} = V_{−m−p_e+1,p}∂ = −(2p − p_e)T_{−m−p_e,p} − a_m/((2k)! C(k)) P_p Δ^kδ`, i.e.
`−2kT_{−m−2k,2k}` and `−(2k + 2)T_{−m−2k,2k+1}`, `k = ⌊p/2⌋`; `⟨P_pΔ^kδ, φ⟩ = Δ^k(P_pφ)(0)`. -/
theorem proposition_11_4 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    leftDiracFunctional
        (sphericalMonogenicU m p P (-m + 1 - ((2 * (p / 2) : ℕ) : ℝ))) φ =
        (((2 * (p / 2) : ℕ) : ℝ) - 2 * p) •
          sphericalMonogenicT m p P (-m - ((2 * (p / 2) : ℕ) : ℝ)) φ -
        ∑ k, ((sphereMeasure m).real univ / ((2 * (p / 2)).factorial *
          (2 ^ (2 * (p / 2)) * (p / 2).factorial / (2 * (p / 2)).factorial *
            (Real.Gamma (m / 2 + (p / 2 : ℕ)) / Real.Gamma (m / 2)))) *
          (hessianTrace^[p / 2] (fun x => P k x * φ x)) 0) • euclideanCliffordGenerator k ∧
      rightDiracFunctional
        (sphericalMonogenicV m p P (-m + 1 - ((2 * (p / 2) : ℕ) : ℝ))) φ =
        (((2 * (p / 2) : ℕ) : ℝ) - 2 * p) •
          sphericalMonogenicT m p P (-m - ((2 * (p / 2) : ℕ) : ℝ)) φ -
        ∑ k, ((sphereMeasure m).real univ / ((2 * (p / 2)).factorial *
          (2 ^ (2 * (p / 2)) * (p / 2).factorial / (2 * (p / 2)).factorial *
            (Real.Gamma (m / 2 + (p / 2 : ℕ)) / Real.Gamma (m / 2)))) *
          (hessianTrace^[p / 2] (fun x => P k x * φ x)) 0) • euclideanCliffordGenerator k := sorry

/-- **[BDS04, Proposition 11.5], p. 32**: for `λ + m − 1 + p_e = −s`, `s ≥ 1`: at `s = 2l`,
`∂U_{−m−p_e−2l+1,p} = (2l + p_e − 2p)T_{−m−p_e−2l,p} − a_m/((2k + 2l)! C(k + l)) P_p Δ^{k+l}δ`
(`(2l − 2k)T` and `(2l − 2k − 2)T`); at `s = 2l + 1`, `∂U_{−m−p_e−2l,p} =
(2l + p_e + 1 − 2p)T_{−m−p_e−2l−1,p}` (`(2l − 2k + 1)T` and `(2l − 2k − 1)T`); `k = ⌊p/2⌋`,
also for `V_{λ,p}∂`. -/
theorem proposition_11_5 {m p : ℕ} (hm : 0 < m) {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    (leftDiracFunctional
        (sphericalMonogenicU m p P (-m + 1 - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((2 * l : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) - 2 * p) •
          sphericalMonogenicT m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
        ∑ k, ((sphereMeasure m).real univ / ((2 * (p / 2 + l)).factorial *
          (2 ^ (2 * (p / 2 + l)) * (p / 2 + l).factorial / (2 * (p / 2 + l)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l : ℕ)) / Real.Gamma (m / 2)))) *
          (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0) • euclideanCliffordGenerator k ∧
      rightDiracFunctional
        (sphericalMonogenicV m p P (-m + 1 - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((2 * l : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) - 2 * p) •
          sphericalMonogenicT m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
        ∑ k, ((sphereMeasure m).real univ / ((2 * (p / 2 + l)).factorial *
          (2 ^ (2 * (p / 2 + l)) * (p / 2 + l).factorial / (2 * (p / 2 + l)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l : ℕ)) / Real.Gamma (m / 2)))) *
          (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0) • euclideanCliffordGenerator k) ∧
    (leftDiracFunctional (sphericalMonogenicU m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((2 * l : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 1 - 2 * p) •
          sphericalMonogenicT m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ ∧
      rightDiracFunctional
        (sphericalMonogenicV m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((2 * l : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 1 - 2 * p) •
          sphericalMonogenicT m p P (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ) := sorry

/-! ### Errata: the printed forms that fail -/

/-- **[BDS04, §4], p. 12**, as printed: `⟨r^λ, φ⟩ = ∫₀^∞ r^μΣ⁰[φ] dr = ⟨r₊^μ, Σ⁰[φ]⟩`,
`μ = λ + m − 1`, which drops the factor `a_m` (`section_4`); it fails at `m = 2`, `λ = 0`. -/
theorem section_4_printed :
    ∃ φ : EuclideanPoint 2 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
      ∫ y, euclideanNorm y ^ (0 : ℝ) * φ y ≠
        ∫ r in Ioi 0, r ^ ((0 : ℝ) + 2 - 1) * sphericalMean 2 φ r := sorry

/-- **[BDS04, §6.1], p. 16**, as printed: `Δω = −(m − 1)U₂`, for `U_{−2}` (`section_6_1_laplace_omega`);
it fails for every `m ≥ 3`. -/
theorem section_6_1_printed {m : ℕ} (hm : 3 ≤ m) :
    ∃ (j : Fin m) (φ : EuclideanPoint m → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
      HasCompactSupport φ ∧
      radialFinitePartCoord m j 0 (hessianTrace φ) ≠ -(((m : ℝ) - 1) * radialFinitePartCoord m j 2 φ) := sorry

/-- **[BDS04, Lemma 7.2], p. 20**, as printed: `∂_ω(P_p(ω)ω) = −(p + 1)ωP_p(ω) + (m − 2)P_p(ω)`;
it fails at `m = 2`, `p = 1`, `P_1 = (x₁, x₀)` (the gradient of `x₀x₁`), `ω = e₀`, where the two
sides are `−2e₁` and `−2e₀e₁`. -/
theorem lemma_7_2_printed :
    IsVectorMonogenicHomogeneous 1 gradientProductPlane ∧
      ∃ x : EuclideanPoint 2, euclideanNorm x = 1 ∧
        CliffordAlgebra.ι (euclideanQuadraticForm 2) x * smoothAngular
            (fun y => (∑ k, gradientProductPlane k y • euclideanCliffordGenerator k) *
              CliffordAlgebra.ι (euclideanQuadraticForm 2) y) x ≠
          -(((1 : ℕ) : ℝ) + 1) • (CliffordAlgebra.ι (euclideanQuadraticForm 2) x *
            ∑ k, gradientProductPlane k x • euclideanCliffordGenerator k) +
          (((2 : ℕ) : ℝ) - 2) • ∑ k, gradientProductPlane k x • euclideanCliffordGenerator k := sorry

/-- **[BDS04, Remark 10.4], p. 30**, as printed: `∂(P_{2k+1}(ω)/r^{m−2}) =
−(m + 2k − 1)a_mE_m(x)P_{2k+1}(ω)`, with `E_m(x) = x̄/(a_m|x|^m)` of [BDS04, §2], i.e.
`a_mE_m(x)P_{2k+1}(ω) = −∑ᵢₖ xᵢPₖ(ω)/|x|^m eᵢeₖ`; it fails at `m = 2`, `k = 0`,
`P_1 = (x₁, x₀)`: Proposition 10.3 gives `∂T_{−1,1} = −U_{−2,1}`, the printed form `+U_{−2,1}`,
and `U_{−2,1} ≠ 0`. -/
theorem remark_10_4_printed :
    IsVectorMonogenicHomogeneous 1 gradientProductPlane ∧
      ∃ φ : EuclideanPoint 2 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
        leftDiracFunctional (sphericalMonogenicT 2 1 gradientProductPlane (-1)) φ ≠
          (-1 : ℝ) • ∑ i, ∑ k, (∫ y, -(y i / euclideanNorm y ^ (2 : ℕ)) *
            (gradientProductPlane k ((euclideanNorm y)⁻¹ • y) * φ y)) •
            (euclideanCliffordGenerator i * euclideanCliffordGenerator k) := sorry

/-- **[BDS04, §7], p. 18**, as printed: `Δ(xP_p(x)x) = −2(m − 2)P_p(x)`; with `Δ = −∂²` it is
`2(m − 2)P_p` (`section_7_laplace`), and it fails at `m = 3` for the constant `P_0 = e₀` at `x = 0`. -/
theorem section_7_laplace_printed :
    -smoothDirac (smoothDirac (fun y : EuclideanPoint 3 =>
        CliffordAlgebra.ι (euclideanQuadraticForm 3) y *
        (∑ k, (if k = (0 : Fin 3) then (1 : ℝ) else 0) • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm 3) y)) 0 ≠
      (-2 * (((3 : ℕ) : ℝ) - 2)) •
        ∑ k, (if k = (0 : Fin 3) then (1 : ℝ) else 0) • euclideanCliffordGenerator k := sorry

end CliffordAnalysis.Comparator.BDS04
