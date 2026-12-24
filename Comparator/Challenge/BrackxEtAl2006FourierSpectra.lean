/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.SphericalMonogenicFourier
public import ClassicalAnalysis.PolynomialFischer.HeckeFourier
public import CliffordAnalysis.Harmonic.MonogenicModule
public import CliffordAnalysis.Distribution.FundamentalSolution

/-!
# The comparator challenge: [BDKD06]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2006FourierSpectra.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Filter MeasureTheory Set Topology Module

open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDKD06

/-! ### §2: Clifford analysis, pp. 3–5 -/

/-- **[BDKD06, §2], p. 4**: `E_m(x) = (1/a_m) x̄/|x|^m` is the fundamental solution of `∂`. -/
theorem section_2_fundamental_solution {m : ℕ} (hm : 0 < m) :
    distributionalDirac m (cliffordOfFun (fundamentalSolution m)) = cliffordDelta m := sorry

/-- **[BDKD06, §2], p. 4**: a monogenic function is harmonic. -/
theorem section_2_harmonic {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) :
    monogenicFunctions Ω ⊆ harmonicFunctions Ω := sorry

/-- **[BDKD06, §2], p. 4**: `∂(xP_p) = −(m + 2p)P_p` and `∂(P_px) = (m − 2)P_p`. -/
theorem section_2_dirac {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (x : EuclideanPoint m) :
    smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • euclideanCliffordGenerator k) x =
        -((m : ℝ) + 2 * p) • ∑ k, P k x • euclideanCliffordGenerator k ∧
      smoothDirac (fun y => (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        ((m : ℝ) - 2) • ∑ k, P k x • euclideanCliffordGenerator k := sorry

/-- **[BDKD06, §2], p. 4**: `ΔP_p = Δ(xP_p) = Δ(P_px) = 0`, `Δ = −∂²`. -/
theorem section_2_laplace {m p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (x : EuclideanPoint m) :
    -smoothDirac (smoothDirac (fun y => ∑ k, P k y • euclideanCliffordGenerator k)) x = 0 ∧
      -smoothDirac (smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        ∑ k, P k y • euclideanCliffordGenerator k)) x = 0 ∧
      -smoothDirac (smoothDirac (fun y => (∑ k, P k y • euclideanCliffordGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) y)) x = 0 := sorry

/-- **[BDKD06, §2], p. 5**: `F[∂_j f](y) = 2πiy_j F[f](y)`, in each direction. -/
theorem section_2_fourier_dirac {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (v : V) (T : 𝓢'(V, ℂ)) :
    𝓕 (∂_{v} T) = (2 * Real.pi * Complex.I) • innerCoordMul V v (𝓕 T) := sorry

/-- **[BDKD06, §2], p. 5**: `2πi F[x_j f] = −∂_j F[f]`, in each direction. -/
theorem section_2_fourier_mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (v : V) (T : 𝓢'(V, ℂ)) :
    ∂_{v} (𝓕 T) = 𝓕 (-(2 * Real.pi * Complex.I) • TemperedDistribution.smulLeftCLM ℂ
      (inner ℝ · v) T) := sorry

/-- **[BDKD06, §2], p. 5**: `F[δ] = 1`. -/
theorem section_2_fourier_delta {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    𝓕 (TemperedDistribution.delta (0 : V)) = volume.toTemperedDistribution := sorry

/-- **[BDKD06, §2], p. 5**: `F[1] = δ`. -/
theorem section_2_fourier_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    𝓕 (volume.toTemperedDistribution : 𝓢'(V, ℂ)) = TemperedDistribution.delta 0 := sorry

/-! ### §3.1: the distributions `T_{λ,p}`, pp. 5–7 -/

/-- **[BDKD06, §3.1], p. 5**: the finite part `⟨Fp x₊^μ, φ⟩ = lim_{ε→0⁺}(∫_ε^∞ x^μφ + ⋯)` for
`−n − 1 < μ < −n` (or `n = 0`, `μ > −1`). -/
theorem section_3_1_finite_part {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {n : ℕ} {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ μ * φ x) + ∑ j ∈ Finset.range n,
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * (ε ^ (μ + j + 1) / (μ + j + 1)))
      (𝓝[>] 0) (𝓝 (finitePart n μ φ)) := sorry

/-- **[BDKD06, §3.1], p. 5**: `Fp x₊^μ` is holomorphic in `ℂ ∖ {−1, −2, …}` with simple poles of
residue `(−1)^{n−1}/(n − 1)! δ^{(n−1)}` (here at `−n − 1`). -/
theorem section_3_1_holomorphic {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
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

/-- **[BDKD06, §3.1], p. 6**: `(d/dx) Fp x₊^μ = μ Fp x₊^{μ−1}`, `μ ≠ 0, −1, …`. -/
theorem section_3_1_derivative {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {N : ℕ} {μ : ℝ} (h1 : -(N : ℝ) < μ) (h2 : N = 0 ∨ μ < -(N : ℝ) + 1) :
    -finitePart (N - 1) μ (deriv φ) = μ * finitePart N (μ - 1) φ := sorry

/-- **[BDKD06, §3.1], p. 6**: `x Fp x₊^μ = Fp x₊^{μ+1}`, `μ ≠ −1, −2, …`. -/
theorem section_3_1_multiplication {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) (μ : ℝ) :
    finitePart n μ (fun x => x * φ x) = finitePart (n - 1) (μ + 1) φ := sorry

/-- **[BDKD06, Remark 1], p. 6**: the monomial pseudofunctions `Fp x₊^{−n}`. -/
theorem remark_1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {n : ℕ}
    (hn : 1 ≤ n) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ (-(n : ℝ)) * φ x) + ∑ j ∈ Finset.range (n - 1),
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * (ε ^ ((j : ℝ) - n + 1) / ((j : ℝ) - n + 1)) +
        iteratedDeriv (n - 1) φ 0 / ((n - 1).factorial : ℝ) * Real.log ε)
      (𝓝[>] 0) (𝓝 (pseudofunction n φ)) := sorry

/-- **[BDKD06, Remark 1], p. 6**: `(d/dx) Fp x₊^{−n} = (−n)Fp x₊^{−n−1} + (−1)ⁿ(1/n!)δ⁽ⁿ⁾`. -/
theorem remark_1_derivative {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (n : ℕ) :
    -pseudofunction n (deriv φ) = -(n : ℝ) * pseudofunction (n + 1) φ +
      (-1) ^ n / (n.factorial : ℝ) * ((-1) ^ n * iteratedDeriv n φ 0) := sorry

/-- **[BDKD06, Remark 1], p. 6**: `x Fp x₊^{−n} = Fp x₊^{−n+1}`, here for `n + 1`. -/
theorem remark_1_multiplication {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (n : ℕ) :
    pseudofunction (n + 1) (fun x => x * φ x) = pseudofunction n φ := sorry

/-- **[BDKD06, (3.2)], p. 6: `T_{λ,p} = T_λP_p`** for `λ ∉ {−m − n} ∪ {−m − n − p_e}`, complex `λ`,
coordinate `bₖ`: `⟨Fp r₊^{μ+p_e}, rᵉM_{Pₖ}[φ]⟩ = ⟨Fp r₊^μ, M[Pₖφ]⟩`, `μ = λ + m − 1`. -/
theorem eq_3_2 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    (hb : LinearIndependent ℝ b) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (k : ι) {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(m : ℂ) - n) :
    weightedFinitePartCont m (p % 2) (P k) φ (s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) =
      finitePartCont (fun r => (sphereIntegralRadial m (fun x => P k x * φ x) r : ℂ))
        (s + m - 1) := sorry

/-! ### §3.2: the singularities of `T_{λ,p}`, pp. 7–8 -/

/-- **[BDKD06, (3.3)], p. 7**: at `λ = −m − p_e − n`, the residue of `⟨T_{λ,p}, φ⟩` (coordinate `bₖ`)
is `a_m⟨(−1)ⁿ/n! δ_r⁽ⁿ⁾, Σ⁰_p[φ]⟩ = (−1)ⁿ/n! (−1)ⁿ(rᵉM_{Pₖ})⁽ⁿ⁾(0)`. -/
theorem eq_3_3 {m p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) (n : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - n)) *
        weightedFinitePartCont m (p % 2) (P k) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - n))
      (𝓝 ((-1) ^ n / (n.factorial : ℂ) * ((-1) ^ n * ((iteratedDeriv n
        (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) 0 : ℝ) : ℂ)))) := sorry

/-- **[BDKD06, Proposition 1], p. 7**, as [2] = [BDS04, Proposition 8.1] states it: `Σ⁰_p[φ]` is
even, its odd derivatives vanish at `0`, and its derivative of order `2l` at `0` is
`(2l)!/((2K)! C(K)) Δ^K(Pₖφ)(0)`, `K = l + ⌊p/2⌋`, times `a_m` (the printed form with `∂^{2l}φ` is
refuted, `proposition_1_printed`). -/
theorem proposition_1 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (k : ι) :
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

/-- **[BDKD06, Proposition 2, (3.5)], p. 7**: `P_p(∂)r^{2l} = 2ᵖ l!/(l − p)! P_p(x)r^{2(l−p)}` for
`l ≥ p` and `0` for `l < p`, for each coordinate, a solid harmonic `Q` of degree `p`. -/
theorem proposition_2_3_5 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {p : ℕ} {Q : V → ℝ}
    (hQ : IsSolidHarmonic p Q) (l : ℕ) :
    polyDerivOp V Q p (normSqPowDist V l) =
      if p ≤ l then ((2 : ℂ) ^ p * (l.factorial / (l - p).factorial : ℂ)) •
        solidMul V Q (normSqPowDist V (l - p)) else 0 := sorry

/-- **[BDKD06, Proposition 2, (3.6)], p. 7**: `P_p(x)∂^{2l}δ = 2ᵖ l!/(l − p)! P_p(∂)∂^{2(l−p)}δ` for
`l ≥ p`, coordinatewise. -/
theorem proposition_2_3_6 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {p : ℕ} {Q : V → ℝ}
    (hQ : IsSolidHarmonic p Q) {l : ℕ} (hl : p ≤ l) :
    solidMul V Q (negLapPowDelta V l) =
      ((2 : ℂ) ^ p * (l.factorial / (l - p).factorial : ℂ)) •
        polyDerivOp V Q p (negLapPowDelta V (l - p)) := sorry

/-- **[BDKD06, Proposition 2, (3.6)] for `l < p`**, p. 7: `P_p(x)∂^{2l}δ = 0`, on test functions:
`Δˡ(Qφ)(0) = 0`. -/
theorem proposition_2_3_6_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {p : ℕ} {Q : V → ℝ}
    (hQ : IsSolidHarmonic p Q) {l : ℕ} (hl : l < p) (φ : 𝓢(V, ℂ)) :
    ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (schwartzMul Q φ)) 0 = 0 := sorry

/-- **CASE A of [BDKD06, §3.2]**, p. 8: at `λ = −m − p_e − 2l − 1` the residue vanishes. -/
theorem case_A {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) (l : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l + 1 : ℕ))) *
        weightedFinitePartCont m (p % 2) (P k) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l + 1 : ℕ))) (𝓝 0) := sorry

/-- **CASE B of [BDKD06, §3.2], (3.7)**, p. 8: at `λ = −m − p_e − 2l` the residue of
`⟨T_{λ,p}, φ⟩ₖ` is `a_m/((p_e + 2l)! C(p_e/2 + l)) ⟨P_pΔ^{p_e/2+l}δ, φ⟩ₖ`. -/
theorem eq_3_7 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) (l : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ))) *
        weightedFinitePartCont m (p % 2) (P k) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ)))
      (𝓝 ((radialResidueCoeff m (p / 2 + l) *
        hessianTrace^[p / 2 + l] (fun x => P k x * φ x) 0 : ℝ) : ℂ)) := sorry

/-- **CASE B of [BDKD06, §3.2]**, p. 8: by (3.6), no genuine singularity at `λ = −m − p_e − 2l` for
`l < p − p_e/2`. -/
theorem case_B_removable {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) {l : ℕ}
    (hl : p / 2 + l < p) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ))) *
        weightedFinitePartCont m (p % 2) (P k) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - ((2 * (p / 2) : ℕ) : ℂ) - (2 * l : ℕ))) (𝓝 0) := sorry

/-- **[BDKD06, Theorem 1]**, p. 8: `T_{λ,p}` has simple poles at `λ = −m − 2p − 2l` with residue
`a_m/((2p + 2l)! C(p + l)) P_pΔ^{p+l}δ`, coordinate `bₖ`. -/
theorem theorem_1 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) (l : ℕ) :
    Tendsto (fun z : ℂ => (z - (-(m : ℂ) - 2 * p - 2 * l)) *
        weightedFinitePartCont m (p % 2) (P k) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)))
      (𝓝[≠] (-(m : ℂ) - 2 * p - 2 * l))
      (𝓝 ((radialResidueCoeff m (p + l) *
        hessianTrace^[p + l] (fun x => P k x * φ x) 0 : ℝ) : ℂ)) := sorry

/-- **[BDKD06, Remark 2]**, p. 8: `T_λP_p = T_{λ,p}` extends holomorphically to all `λ` with
`λ + 2p ≠ −m − 2l`. -/
theorem remark_2 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    (hb : LinearIndependent ℝ b) {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (k : ι) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | ∀ l : ℕ, z ≠ -(m : ℂ) - 2 * p - 2 * l} ∧
      ∀ z : ℂ, (∀ n : ℕ, z ≠ -(m : ℂ) - n) →
        F z = finitePartCont (fun r => (sphereIntegralRadial m (fun x => P k x * φ x) r : ℂ))
          (z + m - 1) ∧
        F z = weightedFinitePartCont m (p % 2) (P k) φ (z + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) := sorry

/-! ### §3.3: the distributions `T*_{λ,p}`, p. 9 -/

/-- **[BDKD06, §3.3]**, p. 9: `Res_{λ=−m−2p−2l} Γ((λ + m + 2p)/2) = 2(−1)ˡ/l!`, real `λ`. -/
theorem section_3_3_Gamma (m p l : ℕ) :
    Tendsto (fun s : ℝ => (s - (-(m : ℝ) - 2 * p - 2 * l)) * Real.Gamma ((s + m + 2 * p) / 2))
      (𝓝[≠] (-(m : ℝ) - 2 * p - 2 * l)) (𝓝 (2 * ((-1) ^ l / (l.factorial : ℝ)))) := sorry

/-- **[BDKD06, §3.3]**, p. 9: `T*_{λ,p} = π^{(λ+m)/2+p}T_{λ,p}/Γ((λ+m)/2+p)` for complex `λ` off the
poles of the finite part, coordinate `bₖ`. -/
theorem section_3_3_normalization {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) {s : ℂ}
    (hs : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1) :
    sphericalTStarCoord m p P k s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        weightedFinitePartCont m (p % 2) (P k) φ (s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) := sorry

/-- **[BDKD06, §3.3]**, p. 9: `T*_{λ,p} = π^{(λ+m)/2+p}T_{λ,p}/Γ((λ+m)/2+p)` for every real
`λ ≠ −m − 2p − 2l`, `T_{λ,p}` interpreted through the monomial pseudofunctions at
`λ = −m − p_e − n + 1`. -/
theorem section_3_3_normalization_real {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * p - 2 * l) :
    sphericalTStarCoord m p P k s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p) *
        (weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (P k) φ : ℂ) := sorry

/-- **[BDKD06, §3.3]**, p. 9: `T*_{−m−2p−2l,p} = (−1)ˡ l! π^{m/2−l}/(2^{2p+2l}(p + l)! Γ(m/2 + p + l))
P_pΔ^{p+l}δ`, coordinate `bₖ`. -/
theorem section_3_3_exceptional {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : ι) (l : ℕ) :
    sphericalTStarCoord m p P k (-(m : ℂ) - 2 * p - 2 * l) (testSchwartz hφ hcs) =
      (-1) ^ l * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l)) : ℝ) : ℂ) *
          ((hessianTrace^[p + l] (fun x => P k x * φ x) 0 : ℝ) : ℂ) := sorry

/-- **[BDKD06, §3.3]**, p. 9: for `p = 0` the definition is that of `T*_λ` [BDeS05]. -/
theorem section_3_3_p_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {Q : V → ℝ}
    (hQ : IsSolidHarmonic 0 Q) (s : ℂ) :
    solidHarmonicTStar V Q 0 s = ((Q 0 : ℝ) : ℂ) • tStar V s := sorry

/-! ### §4: the Fourier spectra of `T*_{λ,p}`, pp. 9–10 -/

/-- **[BDKD06, (4.1)]**, p. 9, from [Stein–Weiss, IV, Theorem 4.1]: on the strip
`−m − p < λ < −p`, `F[T_λP_p] = i^{−p}π^{−m/2−λ−p}Γ((λ+m)/2+p)/Γ(−λ/2) T_{−λ−m−2p}P_p`, here with
`λ = −a`, `p < a < m + p`, for a harmonic polynomial. -/
theorem eq_4_1 {d : ℕ} (hd : 0 < d) {p : ℕ} {q : MvPolynomial (Fin d) ℝ} (hh : q.IsHomogeneous p)
    (hq : ScalarHarmonic q) {a : ℝ} (ha : (p : ℝ) < a) (had : a < d + p)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∫ x, (‖x‖ ^ (-a) * polyEval q x) • 𝓕 (⇑φ) x =
      ((-Complex.I) ^ p * ((Real.pi ^ (a - d / 2 - p) * Real.Gamma ((d + 2 * p - a) / 2) /
        Real.Gamma (a / 2) : ℝ) : ℂ)) •
        ∫ ξ, (‖ξ‖ ^ (a - d - 2 * p) * polyEval q ξ) • φ ξ := sorry

/-- **[BDKD06, Theorem 2]**, p. 10: `F[T*_{λ,p}] = i^{−p}T*_{−λ−m−2p,p}` for every
`(λ, p) ∈ ℂ × ℕ₀`, coordinate `bₖ`. -/
theorem theorem_2 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    (hb : LinearIndependent ℝ b) (k : ι) (s : ℂ) :
    𝓕 (sphericalTStarCoord m p P k s) =
      ((-Complex.I) ^ p) • sphericalTStarCoord m p P k (-s - m - 2 * p) := sorry

/-- **[BDKD06, Theorem 2]** for a solid harmonic of degree `p` on any `V`, `dim V = d ≥ 1`. -/
theorem theorem_2_solid {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {p : ℕ} {Q : V → ℝ}
    (hQ : IsSolidHarmonic p Q) (s : ℂ) :
    𝓕 (solidHarmonicTStar V Q p s) =
      ((-Complex.I) ^ p) • solidHarmonicTStar V Q p (-s - finrank ℝ V - 2 * p) := sorry

/-- **[BDKD06, (4.2)]**, p. 10: `F[T*_{−m−2p−2l,p}] = i^{−p}π^{m/2+p+l}/Γ(m/2 + p + l) ρ^{2l}P_p(y)
= i^{−p}T*_{2l,p}`, coordinate `bₖ`. -/
theorem eq_4_2 {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
    (hb : LinearIndependent ℝ b) (k : ι) (l : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    𝓕 (sphericalTStarCoord m p P k (-(m : ℂ) - 2 * p - 2 * l)) φ =
      (-Complex.I) ^ p * (((Real.pi ^ ((m : ℝ) / 2 + p + l) / Real.Gamma (m / 2 + p + l)) : ℝ) : ℂ) *
        ∫ y, (‖y‖ : ℂ) ^ (2 * l) * (P k (euclideanSpaceEquiv m y) : ℂ) * φ y := sorry

/-! ### §5: the Fourier spectra of `U*_{λ,p}` and `V*_{λ,p}`, pp. 11–12 -/

/-- **[BDKD06, §5]**, p. 11: for `p = 0` and `P_0 = 1`, `Σ³_0[φ] = Σ¹_0[φ]`: `U_{λ,0} = V_{λ,0}`. -/
theorem section_5_p_zero {m : ℕ} (P : Unit → EuclideanPoint m → ℝ) (s : ℝ)
    (φ : EuclideanPoint m → ℝ) :
    cliffordSphericalU m 0 P (fun _ => 1) s φ = cliffordSphericalV m 0 P (fun _ => 1) s φ := sorry

/-- **[BDKD06, §5]**, p. 12: `U*_{λ,p} = π^{(λ+m+1)/2+p}U_{λ,p}/Γ((λ+m+1)/2+p)` off the poles of the
finite part, complex `λ`, every coordinate `ℓ`. -/
theorem section_5_normalization_U {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℂ}
    (hs : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1) :
    sphericalUStarCoord m p P b ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        weightedFinitePartCont m (p % 2) (weightU P b ℓ) φ (s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) := sorry

/-- **[BDKD06, §5]**, p. 12: the same for `V*_{λ,p}`. -/
theorem section_5_normalization_V {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℂ}
    (hs : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ) ≠ -(n : ℂ) - 1) :
    sphericalVStarCoord m p P b ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        weightedFinitePartCont m (p % 2) (weightV P b ℓ) φ (s + m - 1 + ((2 * (p / 2) : ℕ) : ℂ)) := sorry

/-- **[BDKD06, §5]**, p. 12: `U*_{λ,p} = π^{(λ+m+1)/2+p}U_{λ,p}/Γ((λ+m+1)/2+p)` with [BDS04]'s
`U_{λ,p}`, real `λ` off the integers of the finite part. -/
theorem section_5_normalization_U_real {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ n : ℕ, 0 < n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -(n : ℝ)) :
    sphericalUStarCoord m p P b ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        (ℓ (cliffordSphericalU m p P b s φ) : ℂ) := sorry

/-- **[BDKD06, §5]**, p. 12: the same for `V*_{λ,p}`. -/
theorem section_5_normalization_V_real {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {s : ℝ}
    (hs : ∀ n : ℕ, 0 < n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -(n : ℝ)) :
    sphericalVStarCoord m p P b ℓ s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 2 * p + 1) *
        (ℓ (cliffordSphericalV m p P b s φ) : ℂ) := sorry

/-- **[BDKD06, §5]**, p. 12: `U*_{−m−2p−2l−1,p} = (−1)^{p+1} l! π^{m/2−l}/(2^{2p+2l+1}(p + l)!
Γ(m/2 + p + l + 1)) (∂^{2p+2l+1}δ)P_p`, every coordinate `ℓ`. -/
theorem section_5_exceptional_U {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalUStarCoord m p P b ℓ (-(m : ℂ) - 2 * p - 2 * l - 1) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) : ℝ) :
          ℂ) * ((ℓ (∑ i, ∑ k, (-(-1) ^ (p + l) *
            coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
              (euclideanCliffordGenerator i * b k)) : ℝ) : ℂ) := sorry

/-- **[BDKD06, §5]**, p. 12: `V*_{−m−2p−2l−1,p} = (−1)^{p+1} l! π^{m/2−l}/(2^{2p+2l+1}(p + l)!
Γ(m/2 + p + l + 1)) P_p(∂^{2p+2l+1}δ)`, every coordinate `ℓ`. -/
theorem section_5_exceptional_V {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (l : ℕ) :
    sphericalVStarCoord m p P b ℓ (-(m : ℂ) - 2 * p - 2 * l - 1) (testSchwartz hφ hcs) =
      (-1) ^ (p + 1) * (l.factorial : ℂ) * ((Real.pi ^ ((m : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l + 1) * ((p + l).factorial : ℝ) * Real.Gamma (m / 2 + p + l + 1)) : ℝ) :
          ℂ) * ((ℓ (∑ i, ∑ k, (-(-1) ^ (p + l) *
            coordDeriv i (hessianTrace^[p + l] (fun x => P k x * φ x)) 0) •
              (b k * euclideanCliffordGenerator i)) : ℝ) : ℂ) := sorry

/-- **[BDKD06, Proposition 3]**, p. 12: `F[U*_{λ,p}] = i^{−p−1}U*_{−λ−m−2p,p}`, every `λ`, every
coordinate `ℓ`. -/
theorem proposition_3_U {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℂ) :
    𝓕 (sphericalUStarCoord m p P b ℓ s) =
      ((-Complex.I) ^ (p + 1)) • sphericalUStarCoord m p P b ℓ (-s - m - 2 * p) := sorry

/-- **[BDKD06, Proposition 3]**, p. 12: `F[V*_{λ,p}] = i^{−p−1}V*_{−λ−m−2p,p}`. -/
theorem proposition_3_V {m p : ℕ} (hm : 0 < m) {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} {b : ι → EuclideanCliffordAlgebra m}
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℂ) :
    𝓕 (sphericalVStarCoord m p P b ℓ s) =
      ((-Complex.I) ^ (p + 1)) • sphericalVStarCoord m p P b ℓ (-s - m - 2 * p) := sorry

/-! ### Errata: the printed forms that fail -/

/-- **[BDKD06, Proposition 1], (3.4), p. 7**, as printed: `{∂^{2l}φ}_{x=0} = (−1)ˡC(l)
{∂_r^{2l}Σ⁰_p[φ]}_{r=0}` for the mean `Σ⁰_p` of `P_p(ω)φ`; it holds for `p = 0` only (for `p ≥ 1` the
coefficients are `proposition_1`'s); it fails at `m = 2`, `p = 1`, `l = 0`, `P = (x₁, x₀)` and a bump
`φ` about `0`, where `Σ⁰_1[φ](0) = 0 ≠ φ(0)`. -/
theorem proposition_1_printed :
    ¬ ∀ (P : Fin 2 → EuclideanPoint 2 → ℝ), IsVectorMonogenicHomogeneous 1 P →
      ∀ φ : EuclideanPoint 2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ l : ℕ,
        ((-1 : ℝ) ^ l * hessianTrace^[l] φ 0) • (1 : EuclideanCliffordAlgebra 2) =
          ((-1 : ℝ) ^ l * sphericalMeanCoeff 2 l / (sphereMeasure 2).real univ) •
            ∑ k, iteratedDeriv (2 * l)
              (fun r => r ^ (1 % 2) * sphereIntegralRadialWeight 2 (P k) φ r) 0 •
                euclideanCliffordGenerator k := sorry

end CliffordAnalysis.Comparator.BDKD06
