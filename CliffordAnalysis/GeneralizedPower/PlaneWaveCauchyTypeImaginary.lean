/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PlaneWaveCauchyTypeNegative

/-!
# The plane-wave integrals as Cauchy type integrals through the odd constants: (4.14)

[DSS92, III.4.3, Remarks 4.3.2 (1), (4.14), p. 343] derives, besides (4.12)
`C_α^±(Pₖ) = A_{m−1} C_k(α)/σ_{m,k}(α + k + m) · Λ^±_{α+k+m−1} Pₖ`, the second identity

`(4.14)  C_α^±(Pₖ) = A_{m−1} S_k(α)/σ_{m,k}(α + k + m − 1) · Λ^±_{α+k+m−1} Pₖ`,

and combines the two into Sommen's ratio (4.15).  Here (4.12) is
`planeWaveIntegral_cpow_eq_generalizedPowerIntegral_of_neg_one_lt` and its lower-sign companion
(`GeneralizedPower/PlaneWaveCauchyTypeNegative.lean`), and the ratio is
`betaHalf_mul_funkHeckeCoefficient_im_cpow_of_neg_one_lt`, so (4.14) follows from them:

* `betaHalf_pred_pos_of_neg_one_lt` — `σ(η) > 0`, `η = α + k + n − 1`, for `n ≥ 1`,
  `−1 < α < k + 1`.
* `planeWaveIntegral_cpow_eq_generalizedPowerIntegral_im`,
  `planeWaveIntegral_cpow_eq_generalizedPowerIntegralNeg_im` — **(4.14)**: for `n ≥ 2`, `−1 < α`,
  `k − 1 < α < k`, on `±x₀ > 0`,
  `∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) = ±λ_{k+1}(Im t^α)/σ(η) · Λ^±_η`.

## Deviations from the source

The source derives (4.14) by rerunning the proof of Theorem 4.3.1 on the difference `C_α⁺ − C_α⁻`
and obtains (4.15) from it; here the order is reversed, as for (4.12): Sommen's ratio is proved
first, from the closed forms (4.17), and (4.14) is read off (4.12) with it. The source's `A_{m−1}
S_k(α)` is the library's `λ_{k+1}(Im t^α)` (the weight `ω Pₖ` has degree `k + 1`), and its `σ_{m,k}`
and `Λ^±` are read without the factors `±1/A_{m+1}`, as in
`GeneralizedPower/PlaneWaveCauchyType.lean`: `Λ^±_η(x) = ∫₀^∞ t^η Eₖ(x₀ ± t, x) dt`
(`generalizedPowerIntegral`, `generalizedPowerIntegralNeg`), `σ(β) = betaHalf β ((n + 1)/2 + k)`.
Real `α`, in the windows `k − 1 < α < k`, `α > −1`, where (4.12) is proved.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set

namespace CliffordAnalysis

variable {n : ℕ}

/-- The Beta constant `σ(η)`, `η = α + k + n − 1`, is positive for `n ≥ 1`, `−1 < α < k + 1`. -/
theorem betaHalf_pred_pos_of_neg_one_lt (hn : 1 ≤ n) (k : ℕ) {α : ℝ} (hα : -1 < α)
    (hαk' : α < k + 1) :
    0 < betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) := by
  unfold betaHalf
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := Real.Gamma_pos_of_pos (show 0 < (α + k + n - 1 + 1) / 2 by linarith)
  have h2 := Real.Gamma_pos_of_pos
    (show 0 < ((n : ℝ) + 1) / 2 + k - (α + k + n - 1 + 1) / 2 by linarith)
  have h3 := Real.Gamma_pos_of_pos (show 0 < ((n : ℝ) + 1) / 2 + k by positivity)
  positivity

/-- `c/σ(η + 1) = d/σ(η)` from Sommen's ratio `σ(η + 1) d = σ(η) c`. -/
theorem div_betaHalf_eq_of_ratio (hn : 2 ≤ n) (k : ℕ) {α : ℝ} (hα : -1 < α)
    (hαk : (k : ℝ) - 1 < α) (hαk' : α < k) :
    funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
        betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) =
      funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) /
        betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) := by
  have hσ1 := betaHalf_pos_of_lt (n := n) k hα hαk'
  have hσ0 := betaHalf_pred_pos_of_neg_one_lt (n := n) (by omega) k hα (by linarith)
  have hratio := betaHalf_mul_funkHeckeCoefficient_im_cpow_of_neg_one_lt hn k hα hαk hαk'
  rw [div_eq_div_iff hσ1.ne' hσ0.ne']
  linarith

/-- **(4.14) above the hyperplane** [DSS92, III.4.3, Remarks 4.3.2 (1), (4.14), p. 343], `n ≥ 2`,
`−1 < α`, `k − 1 < α < k`: on `x₀ > 0`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) = λ_{k+1}(Im t^α)/σ(η) · ∫₀^∞ t^η Eₖ(x₀ + t, x) dt`,
`η = α + k + n − 1`. -/
theorem planeWaveIntegral_cpow_eq_generalizedPowerIntegral_im (hn : 2 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα : -1 < α) (hαk : (k : ℝ) - 1 < α) (hαk' : α < k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) /
          betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k)) •
        generalizedPowerIntegral (α + k + n - 1) k M p)
      {p | 0 < p.1} := fun p hp => by
  rw [planeWaveIntegral_cpow_eq_generalizedPowerIntegral_of_neg_one_lt hn hM hα hαk hαk' hp,
    div_betaHalf_eq_of_ratio hn k hα hαk hαk']

/-- **(4.14) below the hyperplane** [DSS92, III.4.3, Remarks 4.3.2 (1), (4.14), p. 343], `n ≥ 2`,
`−1 < α`, `k − 1 < α < k`: on `x₀ < 0`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) = −λ_{k+1}(Im t^α)/σ(η) · ∫₀^∞ t^η Eₖ(x₀ − t, x) dt`,
`η = α + k + n − 1`. -/
theorem planeWaveIntegral_cpow_eq_generalizedPowerIntegralNeg_im (hn : 2 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα : -1 < α) (hαk : (k : ℝ) - 1 < α) (hαk' : α < k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (-(funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) /
          betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k))) •
        generalizedPowerIntegralNeg (α + k + n - 1) k M p)
      {p | p.1 < 0} := fun p hp => by
  rw [planeWaveIntegral_cpow_eq_generalizedPowerIntegralNeg_of_neg_one_lt hn hM hα hαk hαk' hp,
    div_betaHalf_eq_of_ratio hn k hα hαk hαk']

end CliffordAnalysis
