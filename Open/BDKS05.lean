/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.FinitePartRadialDirac
public import CliffordAnalysis.Spherical.RadialPowerResidueLaplacianIterate

/-!
# [BDKS05], the open results

The results of [BDKS05] that `CliffordAnalysis/Literature/BDKS05.lean` does not yet state, stated as
the overview states them and proved by `sorry`: the specification of what is left.  The setting is
that file's: real test functions, smooth with compact support, on the real line and on
`EuclideanPoint m`; `⟨Fp x₊^μ, φ⟩` for `−n − 1 < μ < −n` (or `n = 0`, `μ > −1`) is
`finitePart n μ φ`, `⟨δ^{(k)}, φ⟩ = (−1)ᵏ φ^{(k)}(0)`; at `p = 0`, `P_0 = 1`, `a_m Σ⁰_0[φ](r)` is
`sphereIntegralRadial m φ r` and `a_m Σ¹_0[φ] = a_m Σ³_0[φ]` has the coordinates
`sphereIntegralRadialCoord m j φ r`; `T_λ`, `U_λ` are `radialFinitePart m λ` and the coordinates
`radialFinitePartCoord m j λ`, `a_m = (sphereMeasure m).real univ`, `∂ⱼφ` is `coordDeriv j φ` and
`Δ` is `hessianTrace`; a distribution `∂ⱼT` acts by `⟨∂ⱼT, φ⟩ = −⟨T, ∂ⱼφ⟩`, so that the scalar part
of `⟨∂U, φ⟩` is `∑ⱼ⟨U, ∂ⱼφ⟩ⱼ`.  As there, `μ` and `λ` are real and the results of §§3–4 are at
`p = 0`.  At `p = 0` Proposition 3.4 (i) is (ii), both of which the `Literature` file states, as it
states the bivector part of (iii); (iv)–(vi) fail for `m ≥ 2`, like the formulas for `W_{λ,p}` of
Proposition 4.2 they lead to: with `P_0 = 1`, `Σ²_0 = −Σ⁰_0` and `Σ¹_0[∂φ] = Σ¹_0[φ∂]`, (iii) and
(iv) give `(m − 1)Σ⁰_0[φ] = 0`; they are not stated.  When a result here is proved, it moves to the `Literature` file (decision D24).

This module is not part of the library: it lives in the `Open` library, outside the default build
target, and nothing imports it.

Not stated here, because the library cannot yet express them in the overview's terms: CASE C, the
monomial pseudofunctions `Fp x₊^{−n}`, and the second line of Proposition 1.1 (ii), which need them;
the holomorphy of `Fp x₊^μ` and the entireness of `Fp x₊^μ/Γ(μ + 1)` in the complex `μ`, which need
complex exponents in `finitePart`; Proposition 2.1 and the formulas of §2, which need `P_p(∂)` for
Clifford polynomials and the distributions `P_p(x)∂^kδ`; the spherical means, the families
`T_{λ,p}`, `U_{λ,p}`, `V_{λ,p}`, `W_{λ,p}` and Propositions 3.3, 3.4 and 4.2 for `p ≥ 1`, which need
the generalized spherical means `Σ^{(k)}_p`; Example 4.5 for `p ≥ 1` and its convolution operators
`K ∗ φ`; and the normalized distributions of §5, Propositions 5.2–5.4 and Remark 5.5 beyond
`U_{λ,0}`, none of which the library builds.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace CliffordAnalysis.BDKS05.Open

/-! ### §1: the distribution `Fp x₊^μ` -/

/-- **[BDKS05, §1], p. 60**: the singular points `μ = −n`, `n ∈ ℕ`, of `Fp x₊^μ` are simple poles
with residue `(−1)^{n−1}/(n − 1)! δ^{(n−1)}`: `(μ + n)⟨Fp x₊^μ, φ⟩` tends to
`(−1)^{n−1}/(n − 1)! ⟨δ^{(n−1)}, φ⟩` as `μ → −n` from the strip below and from the strip above. -/
theorem section_1_residue {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun μ => (μ + n) * finitePart n μ φ) (𝓝[<] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) / ((n - 1).factorial : ℝ) * ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0))) ∧
      Tendsto (fun μ => (μ + n) * finitePart (n - 1) μ φ) (𝓝[>] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) / ((n - 1).factorial : ℝ) * ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0))) :=
  sorry

/-- **[BDKS05, §1], p. 61**: the normalization `[Fp x₊^μ/Γ(μ + 1)]_{μ=−n} = δ^{(n−1)}`, `n ∈ ℕ`:
`⟨Fp x₊^μ, φ⟩/Γ(μ + 1)` tends to `⟨δ^{(n−1)}, φ⟩` as `μ → −n` from the strip below and from the
strip above. -/
theorem section_1_normalization {φ : ℝ → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun μ => finitePart n μ φ / Real.Gamma (μ + 1)) (𝓝[<] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0)) ∧
      Tendsto (fun μ => finitePart (n - 1) μ φ / Real.Gamma (μ + 1)) (𝓝[>] (-(n : ℝ)))
        (𝓝 ((-1) ^ (n - 1) * iteratedDeriv (n - 1) φ 0)) :=
  sorry

/-! ### §3: generalized spherical means -/

/-- **[BDKS05, Proposition 3.3 (ii)], §3, p. 65**, at `p = 0`: `Σ¹_0[φ]` is an odd function on the
real `r`-axis, its derivatives of even order vanish at `r = 0`, and
`{∂_r^{2l+1} Σ¹_0[φ]}_{r=0} = (−1)^{l+1}/C(l + 1) ⟨∂^{2l+1}δ, φ⟩ = ∑ⱼ eⱼ ∂ⱼΔ^lφ(0)/C(l + 1)`, with
`C(l) = 2^{2l} l!/(2l)! · Γ(m/2 + l)/Γ(m/2)`; here in coordinates and for `a_m Σ¹_0[φ]`. -/
theorem proposition_3_3_ii {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (j : Fin m) :
    (∀ r, sphereIntegralRadialCoord m j φ (-r) = -sphereIntegralRadialCoord m j φ r) ∧
      (∀ k : ℕ, Even k → iteratedDeriv k (sphereIntegralRadialCoord m j φ) 0 = 0) ∧
      ∀ l : ℕ, iteratedDeriv (2 * l + 1) (sphereIntegralRadialCoord m j φ) 0 =
        (sphereMeasure m).real univ * coordDeriv j (hessianTrace^[l] φ) 0 /
          (2 ^ (2 * (l + 1)) * (l + 1).factorial / (2 * (l + 1)).factorial *
            (Real.Gamma (m / 2 + (l + 1)) / Real.Gamma (m / 2))) :=
  sorry

/-- **[BDKS05, Proposition 3.4 (iii)], §3, p. 65**, at `p = 0`, the scalar part:
`r Σ¹_0[φ∂] = r Σ³_0[∂φ] = −r ∂_r Σ⁰_0[φ]`, in coordinates
`r ∑ⱼ ∫ ωⱼ ∂ⱼφ(rω) dσ = r (d/dr) ∫ φ(rω) dσ` (the bivector part is in the `Literature` file). -/
theorem proposition_3_4_iii {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (r : ℝ) :
    r * ∑ j, sphereIntegralRadialCoord m j (coordDeriv j φ) r =
        r * deriv (sphereIntegralRadial m φ) r :=
  sorry

/-! ### §4: four families of distributions -/

/-- **[BDKS05, Example 4.4], §4, p. 67**, the even powers: for `1 ≤ l` and `2l < m`,
`∂^{2l}((1/(2l − 2)) ⋯ (1/2) (1/a_m) (1/(m − 2)) ⋯ (1/(m − 2l)) T_{−m+2l}) = δ`, on test functions,
`⟨∂^{2l}T, φ⟩ = ⟨T, (−Δ)^lφ⟩`. -/
theorem example_4_4_even {m : ℕ} {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) {l : ℕ} (hl : 1 ≤ l)
    (hlm : 2 * l < m) :
    (∏ i ∈ Finset.range (l - 1), (1 / (2 * ((i : ℝ) + 1)))) * (1 / (sphereMeasure m).real univ) *
        (∏ i ∈ Finset.range l, (1 / ((m : ℝ) - 2 * ((i : ℝ) + 1)))) *
        ((-1) ^ l * radialFinitePart m (2 * l - m) (hessianTrace^[l] φ)) =
      φ 0 :=
  sorry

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
      radialFinitePartCoord m j (2 * l + 1 - m) (coordDeriv k (hessianTrace^[l] φ)) :=
  sorry

/-- **[BDKS05, Example 4.5], §4, p. 68**, at `p = 0`: `U_{−m,0} = Fp (1/r) ω = Pv ω/r^m` is a
principal value distribution, in coordinates:
`⟨U_{−m}, φ⟩ⱼ = lim_{ε→0⁺} ∫_{|x| > ε} ωⱼ φ(x)/|x|^m dV(x)`. -/
theorem example_4_5 {m : ℕ} (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * φ y))
      (𝓝[>] 0) (𝓝 (radialFinitePartCoord m j (-(m : ℝ)) φ)) :=
  sorry

end CliffordAnalysis.BDKS05.Open
