/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.GenPowerPlaneWaveConstantsNeg
import CliffordAnalysis.Hardy.GenPowerPlaneWaveNegLower
import CliffordAnalysis.Hardy.PlaneWaveCauchyType

/-!
# The plane-wave integrals as Cauchy type integrals, `α > −1`

[Som88, Theorem 1, p. 107]; [DSS92, III.4.3, Theorem 4.3.1, pp. 341–343].
`Hardy/PlaneWaveCauchyType.lean` identifies `C_α(Pₖ)` with `λ_k(Re t^α)/σ(η + 1) · Λ^±_η`,
`η = α + k + n − 1`, on the half spaces `±x₀ > 0` in the windows `k − 1 < α < k`, `α > 0`.
With (4.11) both signs and Sommen's ratio for `α > −1` (`Hardy/GenPowerPlaneWaveNeg.lean`,
`Hardy/GenPowerPlaneWaveNegLower.lean`, `Hardy/GenPowerPlaneWaveConstantsNeg.lean`) the same proof
gives every window `k − 1 < α < k`, `α > −1`
(`planeWaveIntegral_cpow_eq_genPowerIntegral_of_neg_one_lt`,
`planeWaveIntegral_cpow_eq_genPowerIntegralNeg_of_neg_one_lt`); new is `k = 0`, `−1 < α < 0`,
inside the source's range `−1 < Re α < 0` of Theorem 4.3.1; for `k ≥ 1` that range is
`Hardy/SommenRatioNeg.lean`.

See the reference key in `references.md`.
-/

noncomputable section

open Set Filter Topology

namespace CliffordAnalysis

variable {n : ℕ}

/-- (4.11), lower signs, against `Pₖ`, for every real `α > −1`. -/
theorem eqOn_planeWaveIntegral_cpow_genPower_neg_of_gt_neg_one (hn : 2 ≤ n) {α : ℝ}
    (hα : -1 < α) {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          innerGenPower (α - k) k M p +
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          outerGenPower (α - k - 1) k M p)
      (axialDomain n genPowDomain ∩ {p | p.1 < 0}) := by
  rcases le_or_gt α 0 with h | h
  · exact eqOn_planeWaveIntegral_cpow_genPower_neg_of_neg_one_lt hn hα h hM
  · exact eqOn_planeWaveIntegral_cpow_genPower_neg hn h hM

/-- The Beta constant `σ(η + 1)`, `η = α + k + n − 1`, is positive for `−1 < α < k`. -/
theorem betaHalf_pos_of_lt_of_neg_one_lt (k : ℕ) {α : ℝ} (hα : -1 < α) (hαk' : α < k) :
    0 < betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) := by
  unfold betaHalf
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hn' : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 := Real.Gamma_pos_of_pos (show 0 < (α + k + n + 1) / 2 by linarith)
  have h2 := Real.Gamma_pos_of_pos
    (show 0 < ((n : ℝ) + 1) / 2 + k - (α + k + n + 1) / 2 by linarith)
  have h3 := Real.Gamma_pos_of_pos (show 0 < ((n : ℝ) + 1) / 2 + k by positivity)
  positivity

/-- **The plane-wave integrals are Cauchy type integrals above the hyperplane** [Som88, Theorem 1,
p. 107; DSS92, III.4.3, Theorem 4.3.1, p. 341], `n ≥ 2`, `−1 < α`, `k − 1 < α < k`: on `x₀ > 0`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) = λ_k(Re t^α)/σ(η + 1) · ∫₀^∞ t^η Eₖ(x₀ + t, x) dt`,
`η = α + k + n − 1`. -/
theorem planeWaveIntegral_cpow_eq_genPowerIntegral_of_neg_one_lt (hn : 2 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα : -1 < α) (hαk : (k : ℝ) - 1 < α) (hαk' : α < k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k)) •
        genPowerIntegral (α + k + n - 1) k M p)
      {p | 0 < p.1} := by
  set c := funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re)
  have hσ := betaHalf_pos_of_lt_of_neg_one_lt (n := n) k hα hαk'
  have hratio := betaHalf_mul_funkHeckeCoefficient_im_cpow_of_neg_one_lt hn k hα hαk hαk'
  have hη : -1 < α + k + n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hηn : α + k + n - 1 < n + 2 * k - 1 := by linarith
  have hPos : IsOpen {p : ℝ × EuclideanPoint n | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hC := (smoothCKMonogenicOnNhd_planeWaveIntegral_cpow (α : ℂ) (sphereRestrictCoord n M)).mono
    (fun p (hp : 0 < p.1) => ne_of_gt hp)
  have hΛ : SmoothCKMonogenicOnNhd (fun p => (c / betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k)) •
      genPowerIntegral (α + k + n - 1) k M p) {p | 0 < p.1} :=
    ((smoothCKMonogenicOnNhd_genPowerIntegral (by omega) hM hη hηn).mono
      fun p (hp : 0 < p.1) hH => by have := hH.2; linarith).const_smul hPos _
  have hU := isOpen_genPowDomain_inter_pos (n := n)
  obtain ⟨p₀, hp₀⟩ := nonempty_genPowDomain_inter_pos (n := n) (by omega)
  have hloc : EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (c / betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k)) •
          genPowerIntegral (α + k + n - 1) k M p)
      (axialDomain n genPowDomain ∩ {p | 0 < p.1}) := by
    intro p hp
    rw [eqOn_planeWaveIntegral_cpow_genPower_of_gt_neg_one (by omega) hα hM hp]
    dsimp only
    rw [eqOn_genPowerIntegral (by omega) hM hη hηn hp.1]
    have e1 : α + k + n - n - 2 * k = α - k := by ring
    have e2 : α + k + n - 1 - n - 2 * k = α - k - 1 := by ring
    have e3 : α + k + n - 1 + 1 = α + k + n := by ring
    simp only [e1, e2, e3]
    have hs : funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) * c /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) := by
      rw [eq_div_iff hσ.ne', mul_comm]; exact hratio
    rw [hs, smul_sub, smul_smul, smul_smul, div_mul_cancel₀ _ hσ.ne']
    congr 2
    ring
  have hev : planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M) =ᶠ[𝓝 _]
      fun p => (c / betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k)) •
          genPowerIntegral (α + k + n - 1) k M p :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hp₀) hloc
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) hPos isPreconnected_fst_pos hC hΛ
    hp₀.2 hev

/-- **The plane-wave integrals are Cauchy type integrals below the hyperplane** [Som88, Theorem 1,
p. 107; DSS92, III.4.3, Theorem 4.3.1, p. 341], `n ≥ 2`, `−1 < α`, `k − 1 < α < k`: on `x₀ < 0`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) = −λ_k(Re t^α)/σ(η + 1) · ∫₀^∞ t^η Eₖ(x₀ − t, x) dt`,
`η = α + k + n − 1`. -/
theorem planeWaveIntegral_cpow_eq_genPowerIntegralNeg_of_neg_one_lt (hn : 2 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα : -1 < α) (hαk : (k : ℝ) - 1 < α) (hαk' : α < k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (-(funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k))) •
        genPowerIntegralNeg (α + k + n - 1) k M p)
      {p | p.1 < 0} := by
  set c := funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re)
  have hσ := betaHalf_pos_of_lt_of_neg_one_lt (n := n) k hα hαk'
  have hratio := betaHalf_mul_funkHeckeCoefficient_im_cpow_of_neg_one_lt hn k hα hαk hαk'
  have hη : -1 < α + k + n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hηn : α + k + n - 1 < n + 2 * k - 1 := by linarith
  have hNeg : IsOpen {p : ℝ × EuclideanPoint n | p.1 < 0} :=
    isOpen_lt continuous_fst continuous_const
  have hC := (smoothCKMonogenicOnNhd_planeWaveIntegral_cpow (α : ℂ) (sphereRestrictCoord n M)).mono
    (fun p (hp : p.1 < 0) => ne_of_lt hp)
  have hΛ : SmoothCKMonogenicOnNhd (fun p => (-(c / betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k))) •
      genPowerIntegralNeg (α + k + n - 1) k M p) {p | p.1 < 0} :=
    ((smoothCKMonogenicOnNhd_genPowerIntegralNeg (by omega) hM hη hηn).mono
      fun p (hp : p.1 < 0) hH => by
        have := hH.2
        simp only [Prod.fst_neg] at this
        linarith).const_smul hNeg _
  have hU : IsOpen (axialDomain n genPowDomain ∩ {p : ℝ × EuclideanPoint n | p.1 < 0}) :=
    (isOpen_axialDomain isOpen_genPowDomain).inter hNeg
  obtain ⟨q₀, hq₀⟩ := nonempty_genPowDomain_inter_pos (n := n) (by omega)
  have hp₀ : ((-q₀.1, q₀.2) : ℝ × EuclideanPoint n) ∈
      axialDomain n genPowDomain ∩ {p | p.1 < 0} := by
    refine ⟨?_, show -q₀.1 < 0 by linarith [show 0 < q₀.1 from hq₀.2]⟩
    have h1 := hq₀.1
    rw [mem_axialDomain_genPowDomain] at h1 ⊢
    exact ⟨h1.1, by simpa [neg_sq] using h1.2⟩
  have hloc : EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (-(c / betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k))) •
          genPowerIntegralNeg (α + k + n - 1) k M p)
      (axialDomain n genPowDomain ∩ {p | p.1 < 0}) := by
    intro p hp
    rw [eqOn_planeWaveIntegral_cpow_genPower_neg_of_gt_neg_one (by omega) hα hM hp]
    dsimp only
    rw [eqOn_genPowerIntegralNeg (by omega) hM hη hηn hp.1]
    have e1 : α + k + n - n - 2 * k = α - k := by ring
    have e2 : α + k + n - 1 - n - 2 * k = α - k - 1 := by ring
    have e3 : α + k + n - 1 + 1 = α + k + n := by ring
    simp only [e1, e2, e3]
    have hs : funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) * c /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) := by
      rw [eq_div_iff hσ.ne', mul_comm]; exact hratio
    rw [hs, smul_sub, smul_neg, smul_smul, smul_smul, neg_mul, neg_mul, neg_smul, neg_neg,
      neg_smul, sub_neg_eq_add, div_mul_cancel₀ _ hσ.ne']
    congr 2
    ring
  have hev : planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M) =ᶠ[𝓝 _]
      fun p => (-(c / betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k))) •
          genPowerIntegralNeg (α + k + n - 1) k M p :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hp₀) hloc
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) hNeg isPreconnected_fst_neg hC
    hΛ hp₀.2 hev

end CliffordAnalysis
