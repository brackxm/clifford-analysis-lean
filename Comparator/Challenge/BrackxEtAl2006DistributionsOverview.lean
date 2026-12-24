/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.RadialDistribution.FinitePartRadialPrincipalValue
public import ClassicalAnalysis.RadialDistribution.FinitePartResidue

/-!
# The comparator challenge: [BDKS05]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2006DistributionsOverview.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Filter MeasureTheory Set Topology

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDKS05

/-! ### §1: the distribution `Fp x₊^μ` -/

/-- **[BDKS05, (1.1)], §1, p. 60**: for `−n − 1 < μ < −n` (CASE B), or `n = 0` and `μ > −1`
(CASE A), the integral `∫₀^∞ x^μ(φ(x) − φ(0) − ⋯ − φ^{(n−1)}(0)xⁿ⁻¹/(n − 1)!) dx` defining
`⟨Fp x₊^μ, φ⟩` converges. -/
theorem equation_1_1_integrable {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {n : ℕ} {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    IntegrableOn (fun x => x ^ μ * (φ x - taylorAtZero φ n x)) (Ioi 0) := sorry

/-- **[BDKS05, (1.1)], §1, p. 60**: for `−n − 1 < μ < −n`,
`⟨Fp x₊^μ, φ⟩ = lim_{ε→0⁺} (∫_ε^∞ x^μ φ(x) dx + φ(0) ε^{μ+1}/(μ + 1) + ⋯ +
φ^{(n−1)}(0)/(n − 1)! · ε^{μ+n}/(μ + n))`. -/
theorem equation_1_1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {n : ℕ} {μ : ℝ} (h1 : -(n : ℝ) - 1 < μ) (h2 : n = 0 ∨ μ < -(n : ℝ)) :
    Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ μ * φ x) + ∑ j ∈ Finset.range n,
        iteratedDeriv j φ 0 / (j.factorial : ℝ) * (ε ^ (μ + j + 1) / (μ + j + 1)))
      (𝓝[>] 0) (𝓝 (finitePart n μ φ)) := sorry

/-- **[BDKS05, Proposition 1.1 (i)], §1, p. 61**: the multiplication rule
`x Fp x₊^μ = Fp x₊^{μ+1}`, `⟨Fp x₊^μ, xφ⟩ = ⟨Fp x₊^{μ+1}, φ⟩`, the strip index `n` of `μ`
becoming `n − 1` for `μ + 1`. -/
theorem proposition_1_1_i {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (n : ℕ)
    (μ : ℝ) : finitePart n μ (fun x => x * φ x) = finitePart (n - 1) (μ + 1) φ := sorry

/-- **[BDKS05, Proposition 1.1 (ii)], §1, p. 61**: the derivative rule
`(d/dx) Fp x₊^μ = μ Fp x₊^{μ−1}`, `μ ≠ 0, −1, −2, …`: `−⟨Fp x₊^μ, φ′⟩ = μ⟨Fp x₊^{μ−1}, φ⟩` for
`−N < μ < −N + 1`, or `N = 0` and `μ > 0`. -/
theorem proposition_1_1_ii {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {N : ℕ} {μ : ℝ} (h1 : -(N : ℝ) < μ)
    (h2 : N = 0 ∨ μ < -(N : ℝ) + 1) :
    -finitePart (N - 1) μ (deriv φ) = μ * finitePart N (μ - 1) φ := sorry

/-- **[BDKS05, §1], p. 60**: the singular points `μ = −n`, `n ∈ ℕ`, of `Fp x₊^μ` are simple poles
with residue `(−1)^{n−1}/(n − 1)! δ^{(n−1)}`: `(μ + n)⟨Fp x₊^μ, φ⟩` tends to
`(−1)^{n−1}/(n − 1)! ⟨δ^{(n−1)}, φ⟩` as `μ → −n` from the strip below and from the strip above. -/
theorem section_1_residue {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun μ => (μ + n) * finitePart n μ φ) (𝓝[<] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) / ((n - 1).factorial : ℝ) * ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0))) ∧
      Tendsto (fun μ => (μ + n) * finitePart (n - 1) μ φ) (𝓝[>] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) / ((n - 1).factorial : ℝ) * ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0))) := sorry

/-- **[BDKS05, §1], p. 61**: the normalization `[Fp x₊^μ/Γ(μ + 1)]_{μ=−n} = δ^{(n−1)}`, `n ∈ ℕ`:
`⟨Fp x₊^μ, φ⟩/Γ(μ + 1)` tends to `⟨δ^{(n−1)}, φ⟩` as `μ → −n` from the strip below and from the
strip above. -/
theorem section_1_normalization {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun μ => finitePart n μ φ / Real.Gamma (μ + 1)) (𝓝[<] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0)) ∧
      Tendsto (fun μ => finitePart (n - 1) μ φ / Real.Gamma (μ + 1)) (𝓝[>] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0)) := sorry

/-! ### §3: generalized spherical means -/

/-- **[BDKS05, Proposition 3.3 (i)], §3, p. 64**, at `p = 0`: `Σ⁰_0[φ]` is an even function on
the real `r`-axis, its derivatives of odd order vanish at `r = 0`, and
`{∂_r^{2l} Σ⁰_0[φ]}_{r=0} = (−1)^l/C(l) ⟨∂^{2l}δ, φ⟩ = Δ^lφ(0)/C(l)`, with
`C(l) = 2^{2l} l!/(2l)! · Γ(m/2 + l)/Γ(m/2)`; here for `a_m Σ⁰_0[φ]`. -/
theorem proposition_3_3_i {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    (∀ r, sphereIntegralRadial m φ (-r) = sphereIntegralRadial m φ r) ∧
      (∀ k : ℕ, Odd k → iteratedDeriv k (sphereIntegralRadial m φ) 0 = 0) ∧
      ∀ l : ℕ, iteratedDeriv (2 * l) (sphereIntegralRadial m φ) 0 =
        (sphereMeasure m).real univ * (hessianTrace^[l] φ) 0 /
          (2 ^ (2 * l) * l.factorial / (2 * l).factorial *
            (Real.Gamma (m / 2 + l) / Real.Gamma (m / 2))) := sorry

/-- **[BDKS05, Proposition 3.3 (ii)], §3, p. 64**, at `p = 0`: `Σ³_0[φ]` is an odd function on
the real `r`-axis, its derivatives of even order vanish at `r = 0`, and
`{∂_r^{2l+1} Σ³_0[φ]}_{r=0} = ∂ⱼΔ^lφ(0)/C(l + 1)` in coordinates, `C` as in (i); here for
`a_m Σ³_0[φ]`. -/
theorem proposition_3_3_ii {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (j : Fin m) :
    (∀ r, sphereIntegralRadialCoord m j φ (-r) = -sphereIntegralRadialCoord m j φ r) ∧
      (∀ k : ℕ, Even k → iteratedDeriv k (sphereIntegralRadialCoord m j φ) 0 = 0) ∧
      ∀ l : ℕ, iteratedDeriv (2 * l + 1) (sphereIntegralRadialCoord m j φ) 0 =
        (sphereMeasure m).real univ * coordDeriv j (hessianTrace^[l] φ) 0 /
          (2 ^ (2 * (l + 1)) * (l + 1).factorial / (2 * (l + 1)).factorial *
            (Real.Gamma (m / 2 + (l + 1)) / Real.Gamma (m / 2))) := sorry

/-- **[BDKS05, Proposition 3.4 (ii)], §3, p. 65**, at `p = 0`:
`Σ⁰_0[∂φ] = (∂_r + (m − 1)/r) Σ³_0[φ]`, in coordinates and times `r > 0`:
`r ∫ ∂ⱼφ(rω) dσ = r (d/dr) ∫ ωⱼφ(rω) dσ + (m − 1) ∫ ωⱼφ(rω) dσ`. -/
theorem proposition_3_4_ii {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (j : Fin m) {r : ℝ} (hr : 0 < r) :
    r * sphereIntegralRadial m (coordDeriv j φ) r =
      r * deriv (sphereIntegralRadialCoord m j φ) r +
        ((m : ℝ) - 1) * sphereIntegralRadialCoord m j φ r := sorry

/-- **[BDKS05, Proposition 3.4 (i)], §3, p. 65**, at `p = 0`:
`Σ⁰_0[φ∂] = (∂_r + (m − 1)/r) Σ¹_0[φ]`, in coordinates and times `r > 0`:
`r ∫ ∂ⱼφ(rω) dσ = r (d/dr) ∫ ωⱼφ(rω) dσ + (m − 1) ∫ ωⱼφ(rω) dσ`, as (ii), `φ∂ = ∂φ` for scalar
`φ` and `Σ¹_0 = Σ³_0`. -/
theorem proposition_3_4_i {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (j : Fin m) {r : ℝ} (hr : 0 < r) :
    r * sphereIntegralRadial m (coordDeriv j φ) r =
      r * deriv (sphereIntegralRadialCoord m j φ) r +
        ((m : ℝ) - 1) * sphereIntegralRadialCoord m j φ r := sorry

/-- **[BDKS05, Proposition 3.4 (iii)], §3, p. 65**, at `p = 0`, the bivector part:
`r Σ¹_0[φ∂] = r Σ³_0[∂φ] = −r ∂_r Σ⁰_0[φ]` is scalar, its bivector part vanishing, in coordinates
`∫ ωⱼ ∂ₖφ(rω) dσ = ∫ ωₖ ∂ⱼφ(rω) dσ`. -/
theorem proposition_3_4_iii_bivector {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (r : ℝ) (j k : Fin m) :
    sphereIntegralRadialCoord m j (coordDeriv k φ) r =
      sphereIntegralRadialCoord m k (coordDeriv j φ) r := sorry

/-- **[BDKS05, Proposition 3.4 (iii)], §3, p. 65**, at `p = 0`, the scalar part:
`r Σ¹_0[φ∂] = r Σ³_0[∂φ] = −r ∂_r Σ⁰_0[φ]`, in coordinates
`r ∑ⱼ ∫ ωⱼ ∂ⱼφ(rω) dσ = r (d/dr) ∫ φ(rω) dσ`. -/
theorem proposition_3_4_iii {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (r : ℝ) :
    r * ∑ j, sphereIntegralRadialCoord m j (coordDeriv j φ) r =
        r * deriv (sphereIntegralRadial m φ) r := sorry

/-! ### §4: four families of distributions -/

/-- **[BDKS05, §4], p. 65**: for `λ > −m`, `⟨r^λ, φ⟩ = a_m⟨r₊^μ, Σ⁰[φ]⟩`, `μ = λ + m − 1`:
`T_λ` is the locally integrable function `r^λ`, `⟨T_λ, φ⟩ = ∫ |x|^λ φ(x) dV(x)`. -/
theorem section_4 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hs : -(m : ℝ) < s) : radialFinitePart m s φ = ∫ y, euclideanNorm y ^ s * φ y := sorry

/-- **[BDKS05, §4 (i)], p. 66**, at `p = 0`, for complex `λ`: `⟨T_λ, φ⟩` on the strip
`−N − 1 < λ + m − 1 < −N` (or `N = 0`, `λ > −m`) is the analytic continuation of
`⟨r^λ, φ⟩` (`radialPowerCont m φ N`), by which `T_λ` is read for complex `λ`. -/
theorem section_4_continuation {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {N : ℕ} {s : ℝ}
    (h1 : -(N : ℝ) - 1 < s + m - 1) (h2 : N = 0 ∨ s + m - 1 < -(N : ℝ)) :
    ((radialFinitePart m s φ : ℝ) : ℂ) = radialPowerCont m φ N s := sorry

/-- **[BDKS05, Proposition 4.2 (i)], §4, p. 66**, at `p = 0`: `∂T_λ = λU_{λ−1}`, in coordinates,
`−⟨T_λ, ∂ⱼφ⟩ = λ⟨U_{λ−1}, φ⟩ⱼ`, for `−N < λ + m − 1 < −N + 1` (or `N = 0`, `λ + m − 1 > 0`). -/
theorem proposition_4_2_i {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) {N : ℕ}
    {s : ℝ} (h1 : -(N : ℝ) < s + m - 1) (h2 : N = 0 ∨ s + m - 1 < -(N : ℝ) + 1) :
    -radialFinitePart m s (coordDeriv j φ) = s * radialFinitePartCoord m j (s - 1) φ := sorry

/-- **[BDKS05, Proposition 4.2 (ii)], §4, p. 66**, at `p = 0`: `∂U_λ = −(λ + m − 1)T_{λ−1}`: its
scalar part `∑ⱼ⟨U_λ, ∂ⱼφ⟩ⱼ = −(λ + m − 1)⟨T_{λ−1}, φ⟩`, for `−N < λ + m − 1 < −N + 1` (or
`N = 0`, `λ + m − 1 > 0`), and its bivector part vanishes, `⟨U_λ, ∂ⱼφ⟩ₖ = ⟨U_λ, ∂ₖφ⟩ⱼ`. -/
theorem proposition_4_2_ii {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {N : ℕ} {s : ℝ}
    (h1 : -(N : ℝ) < s + m - 1) (h2 : N = 0 ∨ s + m - 1 < -(N : ℝ) + 1) :
    ∑ j, radialFinitePartCoord m j s (coordDeriv j φ) =
        -((s + m - 1) * radialFinitePart m (s - 1) φ) ∧
      ∀ j k : Fin m, radialFinitePartCoord m k s (coordDeriv j φ) =
        radialFinitePartCoord m j s (coordDeriv k φ) := sorry

/-- **[BDKS05, Example 4.3], §4, p. 67**: `U_{0,0}` is the locally integrable function `ω`, the
higher-dimensional signum: `⟨U_{0,0}, φ⟩ = ∫ ω φ(x) dV(x)`, in coordinates. -/
theorem example_4_3 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (i : Fin m) :
    radialFinitePartCoord m i 0 φ = ∫ y, y i / euclideanNorm y * φ y := sorry

/-- **[BDKS05, Example 4.4], §4, p. 67**: `∂U_{−m+1} = −a_mδ`, so `−U_{−m+1}/a_m` is the
fundamental solution of the Dirac operator: its scalar part
`∑ⱼ⟨U_{1−m}, ∂ⱼφ⟩ⱼ = −a_mφ(0)`, and its bivector part vanishes. -/
theorem example_4_4_dirac {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    ∑ j, radialFinitePartCoord m j (1 - m) (coordDeriv j φ) =
        -((sphereMeasure m).real univ * φ 0) ∧
      ∀ j k : Fin m, radialFinitePartCoord m k (1 - m) (coordDeriv j φ) =
        radialFinitePartCoord m j (1 - m) (coordDeriv k φ) := sorry

/-- **[BDKS05, Example 4.4], §4, p. 67**: `∂²T_{−m+2} = a_m(m − 2)δ`, so
`−T_{−m+2}/(a_m(m − 2))` is the fundamental solution of the Laplace operator:
`∑ⱼ⟨T_{2−m}, ∂ⱼ∂ⱼφ⟩ = ⟨T_{2−m}, Δφ⟩ = (2 − m)a_mφ(0)`, `∂² = −Δ`. -/
theorem example_4_4_laplace {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) :
    ∑ j, radialFinitePart m (2 - m) (coordDeriv j (coordDeriv j φ)) =
        (2 - m) * ((sphereMeasure m).real univ * φ 0) ∧
      radialFinitePart m (2 - m) (hessianTrace φ) = (2 - m) * ((sphereMeasure m).real univ * φ 0) := sorry

/-- **[BDKS05, Example 4.4], §4, p. 67**, the even powers: for `1 ≤ l` and `2l < m`,
`∂^{2l}((1/(2l − 2)) ⋯ (1/2) (1/a_m) (1/(m − 2)) ⋯ (1/(m − 2l)) T_{−m+2l}) = δ`, on test functions,
`⟨∂^{2l}T, φ⟩ = ⟨T, (−Δ)^lφ⟩`. -/
theorem example_4_4_even {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {l : ℕ} (hl : 1 ≤ l)
    (hlm : 2 * l < m) :
    (∏ i ∈ Finset.range (l - 1), (1 / (2 * ((i : ℝ) + 1)))) * (1 / (sphereMeasure m).real univ) *
        (∏ i ∈ Finset.range l, (1 / ((m : ℝ) - 2 * ((i : ℝ) + 1)))) *
        ((-1) ^ l * radialFinitePart m (2 * l - m) (hessianTrace^[l] φ)) =
      φ 0 := sorry

/-- **[BDKS05, Example 4.4], §4, p. 67**, the odd powers: for `2l + 1 < m`,
`∂^{2l+1}(−(1/(2l)) ⋯ (1/2) (1/a_m) (1/(m − 2)) ⋯ (1/(m − 2l)) U_{−m+2l+1}) = δ`, on test functions:
the scalar part of `⟨∂^{2l+1}U, φ⟩ = ⟨∂U, (−Δ)^lφ⟩` is `∑ⱼ⟨U, ∂ⱼ(−Δ)^lφ⟩ⱼ`, and its bivector part
vanishes. -/
theorem example_4_4_odd {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {l : ℕ}
    (hlm : 2 * l + 1 < m) :
    -((∏ i ∈ Finset.range l, (1 / (2 * ((i : ℝ) + 1)))) * (1 / (sphereMeasure m).real univ) *
          (∏ i ∈ Finset.range l, (1 / ((m : ℝ) - 2 * ((i : ℝ) + 1))))) *
        ((-1) ^ l * ∑ j, radialFinitePartCoord m j (2 * l + 1 - m)
          (coordDeriv j (hessianTrace^[l] φ))) =
      φ 0 ∧
    ∀ j k : Fin m, radialFinitePartCoord m k (2 * l + 1 - m) (coordDeriv j (hessianTrace^[l] φ)) =
      radialFinitePartCoord m j (2 * l + 1 - m) (coordDeriv k (hessianTrace^[l] φ)) := sorry

/-- **[BDKS05, Example 4.5], §4, p. 68**, at `p = 0`: `U_{−m,0} = Fp (1/r) ω = Pv ω/r^m` is a
principal value distribution, in coordinates:
`⟨U_{−m}, φ⟩ⱼ = lim_{ε→0⁺} ∫_{|x| > ε} ωⱼ φ(x)/|x|^m dV(x)`. -/
theorem example_4_5 {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * φ y))
      (𝓝[>] 0) (𝓝 (radialFinitePartCoord m j (-(m : ℝ)) φ)) := sorry

/-! ### §5: the normalized distributions -/

/-- **[BDKS05, (5.1)], §5.1, p. 68**, at `p = 0`: `T_λ` inherits the simple poles of
`Fp r₊^μ` at `λ = −m − n + 1`, `n ∈ ℕ`, with residue
`Res_{λ=−m−n+1} ⟨T_λ, φ⟩ = a_m ⟨(−1)^{n−1}/(n − 1)! δ_r^{(n−1)}, Σ⁰_0[φ]⟩`; with `j = n − 1`,
`(λ + m + j)⟨T_λ, φ⟩ → a_m Σ⁰_0[φ]^{(j)}(0)/j!` as `λ → −m − j`. -/
theorem equation_5_1 {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {N j : ℕ}
    (hj : j < N) :
    Tendsto (fun α : ℂ => (α + m + j) * radialPowerCont m φ N α)
      (𝓝[≠] (-((m : ℂ) + j)))
      (𝓝 (iteratedDeriv j (fun r => (sphereIntegralRadial m φ r : ℂ)) 0 / (j.factorial : ℂ))) := sorry

/-- **[BDKS05, Theorem 5.1], §5.1, p. 69**, at `p = 0`: considered as a function of `λ ∈ ℂ`,
`T_λ` is holomorphic on `Re λ > −m − N` off the points `λ = −m − k`, `k ≤ N`. -/
theorem theorem_5_1_holomorphic {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (N : ℕ) {α : ℂ}
    (hα : -(m : ℝ) - N < α.re) (hpole : ∀ k ∈ Finset.range (N + 1), α + m + k ≠ 0) :
    DifferentiableAt ℂ (radialPowerCont m φ N) α := sorry

/-- **[BDKS05, Theorem 5.1], §5.1, p. 69**, at `p = 0`: `T_λ` has simple poles at
`λ = −m − 2l` with residue `Res_{λ=−m−2l} T_λ = a_m/((2l)! C(l)) Δ^lδ`,
`C(l) = 2^{2l} l!/(2l)! · Γ(m/2 + l)/Γ(m/2)`: `(λ + m + 2l)⟨T_λ, φ⟩ → a_m Δ^lφ(0)/((2l)! C(l))`
as `λ → −m − 2l`. -/
theorem theorem_5_1 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {N l : ℕ}
    (hN : 2 * l < N) :
    Tendsto (fun α : ℂ => (α + m + 2 * l) * radialPowerCont m φ N α)
      (𝓝[≠] (-((m : ℂ) + 2 * l)))
      (𝓝 (((sphereMeasure m).real univ / ((2 * l).factorial *
        (2 ^ (2 * l) * l.factorial / (2 * l).factorial *
          (Real.Gamma (m / 2 + l) / Real.Gamma (m / 2)))) * (hessianTrace^[l] φ) 0 : ℝ) : ℂ)) := sorry

/-- **[BDKS05, §5.1, CASE A], p. 69**, at `p = 0`: `T_λ` shows no genuine poles at
`λ = −m − j`, `j` odd: `(λ + m + j)⟨T_λ, φ⟩ → 0` as `λ → −m − j`. -/
theorem section_5_1_case_A {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {N j : ℕ}
    (hj : j < N) (hodd : Odd j) :
    Tendsto (fun α : ℂ => (α + m + j) * radialPowerCont m φ N α)
      (𝓝[≠] (-((m : ℂ) + j))) (𝓝 0) := sorry

/-- **[BDKS05, Remark 5.5], §5.3, p. 72**: at `p = 0` the distributions `U_{λ,0}` coincide with
`U_λ = Fp r^λ ω`; for `λ > −m` this is the locally integrable function `ω r^λ`:
`⟨U_λ, φ⟩ = ∫ ω |x|^λ φ(x) dV(x)`, in coordinates. -/
theorem remark_5_5 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (i : Fin m) {s : ℝ}
    (hs : -(m : ℝ) < s) :
    radialFinitePartCoord m i s φ = ∫ y, y i / euclideanNorm y * (euclideanNorm y ^ s * φ y) := sorry

/-! ### Errata: the printed forms that fail -/

/-- **[BDKS05, Remark 5.5], p. 72**, as printed: putting `P_0 = 1` in Proposition 4.2 (ii), p. 66,
`U_{λ,0} ∂ = (m − 2)T_{λ−1} + (λ − 1)W_{λ−1,0}` with `W_{λ−1,0} = −T_{λ−1}` gives
`U_λ ∂ = (m − 1 − λ)T_{λ−1}`; for `m ≥ 2` its scalar part fails at `λ = 1`:
`∑ⱼ ⟨U_1, ∂ⱼφ⟩ⱼ ≠ (m − 2)⟨T_0, φ⟩` for some test function `φ`. -/
theorem remark_5_5_printed {m : ℕ} (hm : 2 ≤ m) :
    ∃ φ : EuclideanPoint m → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
      ∑ j, radialFinitePartCoord m j 1 (coordDeriv j φ) ≠
        ((m : ℝ) - 1 - 1) * radialFinitePart m (1 - 1) φ := sorry

end CliffordAnalysis.Comparator.BDKS05
