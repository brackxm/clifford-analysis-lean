/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PlaneWaveConstantsNegative
public import CliffordAnalysis.GeneralizedPower.PlaneWaveNegativeLower
public import CliffordAnalysis.GeneralizedPower.PlaneWaveCauchyType

/-!
# The plane-wave integrals as Cauchy type integrals, `α > −1`

[Som88, Theorem 1, p. 107]; [DSS92, III.4.3, Theorem 4.3.1, pp. 341–343].
`GeneralizedPower/PlaneWaveCauchyType.lean` identifies `C_α(Pₖ)` with `λ_k(Re t^α)/σ(η + 1) ·
Λ^±_η`, `η = α + k + n − 1`, on the half spaces `±x₀ > 0` in the windows `k − 1 < α < k`, `α > 0`.
With (4.11) both signs and Sommen's ratio for `α > −1` (`GeneralizedPower/PlaneWaveNegative.lean`,
`GeneralizedPower/PlaneWaveNegativeLower.lean`, `GeneralizedPower/PlaneWaveConstantsNegative.lean`)
the same proof gives every window `k − 1 < α < k`, `α > −1`
(`planeWaveIntegral_cpow_eq_generalizedPowerIntegral_of_neg_one_lt`,
`planeWaveIntegral_cpow_eq_generalizedPowerIntegralNeg_of_neg_one_lt`); new is `k = 0`,
`−1 < α < 0`, inside the source's range `−1 < Re α < 0` of Theorem 4.3.1; for `k ≥ 1` that range is
`GeneralizedPower/SommenRatioNegative.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace CliffordAnalysis

variable {n : ℕ}

/-- (4.11), lower signs, against `Pₖ`, for every real `α > −1`. -/
theorem eqOn_planeWaveIntegral_cpow_generalizedPower_neg (hn : 2 ≤ n) {α : ℝ}
    (hα : -1 < α) {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          innerGeneralizedPower (α - k) k M p +
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          outerGeneralizedPower (α - k - 1) k M p)
      (axialDomain n generalizedPowerDomain ∩ {p | p.1 < 0}) := by
  rcases le_or_gt α 0 with h | h
  · exact eqOn_planeWaveIntegral_cpow_generalizedPower_neg_of_mem_Ioc hn hα h hM
  · exact eqOn_planeWaveIntegral_cpow_generalizedPower_neg_of_pos hn h hM

@[deprecated (since := "2026-11-18")]
alias eqOn_planeWaveIntegral_cpow_generalizedPower_neg_of_gt_neg_one :=
  eqOn_planeWaveIntegral_cpow_generalizedPower_neg

/-- **The plane-wave integrals are Cauchy type integrals above the hyperplane** [Som88, Theorem 1,
p. 107; DSS92, III.4.3, Theorem 4.3.1, p. 341], `n ≥ 2`, `−1 < α`, `k − 1 < α < k`: on `x₀ > 0`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) = λ_k(Re t^α)/σ(η + 1) · ∫₀^∞ t^η Eₖ(x₀ + t, x) dt`,
`η = α + k + n − 1`. -/
theorem planeWaveIntegral_cpow_eq_generalizedPowerIntegral_of_neg_one_lt (hn : 2 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα : -1 < α) (hαk : (k : ℝ) - 1 < α) (hαk' : α < k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k)) •
        generalizedPowerIntegral (α + k + n - 1) k M p)
      {p | 0 < p.1} :=
  planeWaveIntegral_cpow_eq_generalizedPowerIntegral_of_eqOn hn hM hα hαk'
    (betaHalf_mul_funkHeckeCoefficient_im_cpow_of_neg_one_lt hn k hα hαk hαk')
    (eqOn_planeWaveIntegral_cpow_generalizedPower hn hα hM)

/-- **The plane-wave integrals are Cauchy type integrals below the hyperplane** [Som88, Theorem 1,
p. 107; DSS92, III.4.3, Theorem 4.3.1, p. 341], `n ≥ 2`, `−1 < α`, `k − 1 < α < k`: on `x₀ < 0`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) = −λ_k(Re t^α)/σ(η + 1) · ∫₀^∞ t^η Eₖ(x₀ − t, x) dt`,
`η = α + k + n − 1`. -/
theorem planeWaveIntegral_cpow_eq_generalizedPowerIntegralNeg_of_neg_one_lt (hn : 2 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα : -1 < α) (hαk : (k : ℝ) - 1 < α) (hαk' : α < k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (-(funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k))) •
        generalizedPowerIntegralNeg (α + k + n - 1) k M p)
      {p | p.1 < 0} :=
  planeWaveIntegral_cpow_eq_generalizedPowerIntegralNeg_of_eqOn hn hM hα hαk'
    (betaHalf_mul_funkHeckeCoefficient_im_cpow_of_neg_one_lt hn k hα hαk hαk')
    (eqOn_planeWaveIntegral_cpow_generalizedPower_neg hn hα hM)

end CliffordAnalysis
