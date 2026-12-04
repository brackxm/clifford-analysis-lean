/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PlaneWaveGamma
public import CliffordAnalysis.GeneralizedPower.PlaneWaveLower
public import CliffordAnalysis.GeneralizedPower.IntegralInversion

/-!
# The plane-wave integrals as Cauchy type integrals

[Som88, Theorem 1, p. 107]; [DSS92, III.4.3, Theorem 4.3.1, pp. 341–343]. The generalized power
plane-wave integrals `C_α(Pₖ) = ∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ dσ` and the Cauchy type integrals
`Λ^±_η(x) = ∫₀^∞ t^η Eₖ(x₀ ± t, x) dt` of `GeneralizedPower/Integral.lean` are both combinations of
the same two generalized powers on `{|x₀| < |x|}` (`GeneralizedPower/PlaneWaveCK.lean`,
`GeneralizedPower/PlaneWaveLower.lean`, `GeneralizedPower/IntegralInversion.lean`), and Sommen's
ratio `σ(η + 1) λ_{k+1}(Im t^α) = σ(η) λ_k(Re t^α)`, `η = α + k + n − 1`
(`GeneralizedPower/PlaneWaveGamma.lean`), says the two combinations are proportional. So for `n ≥ 2`
and `k − 1 < α < k`, `α > 0`,

`C_α(Pₖ) = λ_k(Re t^α)/σ(η + 1) · Λ⁺_η`   on `x₀ > 0`
  (`planeWaveIntegral_cpow_eq_generalizedPowerIntegral`),
`C_α(Pₖ) = −λ_k(Re t^α)/σ(η + 1) · Λ⁻_η`   on `x₀ < 0`
  (`planeWaveIntegral_cpow_eq_generalizedPowerIntegralNeg`),

first on `{0 < ±x₀ < |x|}` and then on the whole half spaces by the identity theorem, both sides
being monogenic there. This is Sommen's
`C_α^±(Pₖ)/(ω_{m−1} C_k(α)) = Λ^±_η Pₖ/σ_{m,k}(η + 1)`, up to the source's factors `±1/A_{m+1}` in
`Λ^±` and `σ_{m,k}`, which it proves for `−1 < α < 0`; here in the window `k − 1 < α < k`, where
`Λ_η` converges (`η < n + 2k − 1`) and the Gamma quotients have no poles.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The half space `{x₀ > 0}` is preconnected. -/
theorem isPreconnected_fst_pos : IsPreconnected {p : ℝ × EuclideanPoint n | 0 < p.1} := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
  show 0 < a * x.1 + b * y.1
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hy
  · nlinarith [mul_pos ha' (show (0 : ℝ) < x.1 from hx), mul_nonneg hb (show (0 : ℝ) ≤ y.1 from
      le_of_lt hy)]

/-- The half space `{x₀ < 0}` is preconnected. -/
theorem isPreconnected_fst_neg : IsPreconnected {p : ℝ × EuclideanPoint n | p.1 < 0} := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
  show a * x.1 + b * y.1 < 0
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simpa using hy
  · nlinarith [mul_pos ha' (show (0 : ℝ) < -x.1 by linarith [show x.1 < 0 from hx]),
      mul_nonneg hb (show (0 : ℝ) ≤ -y.1 by linarith [show y.1 < 0 from hy])]

/-- The Beta constant `σ(η + 1)`, `η = α + k + n − 1`, is positive for `−1 < α < k`. -/
theorem betaHalf_pos_of_lt (k : ℕ) {α : ℝ} (hα : -1 < α) (hαk' : α < k) :
    0 < betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) := by
  unfold betaHalf
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hn' : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 := Real.Gamma_pos_of_pos (show 0 < (α + k + n + 1) / 2 by linarith)
  have h2 := Real.Gamma_pos_of_pos
    (show 0 < ((n : ℝ) + 1) / 2 + k - (α + k + n + 1) / 2 by linarith)
  have h3 := Real.Gamma_pos_of_pos (show 0 < ((n : ℝ) + 1) / 2 + k by positivity)
  positivity

/-- `planeWaveIntegral_cpow_eq_generalizedPowerIntegral` for `−1 < α < k`, given (4.11), upper
signs, and Sommen's ratio at `α`. -/
theorem planeWaveIntegral_cpow_eq_generalizedPowerIntegral_of_eqOn (hn : 2 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα : -1 < α) (hαk' : α < k)
    (hratio : betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re))
    (hrep : EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          innerGeneralizedPower (α - k) k M p -
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          outerGeneralizedPower (α - k - 1) k M p)
      (axialDomain n generalizedPowerDomain ∩ {p | 0 < p.1})) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k)) •
        generalizedPowerIntegral (α + k + n - 1) k M p)
      {p | 0 < p.1} := by
  set c := funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re)
  have hσ := betaHalf_pos_of_lt (n := n) k hα hαk'
  have hη : -1 < α + k + n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hηn : α + k + n - 1 < n + 2 * k - 1 := by linarith
  have hPos : IsOpen {p : ℝ × EuclideanPoint n | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hC := (smoothCKMonogenicOnNhd_planeWaveIntegral_cpow (α : ℂ) (sphereRestrictCoord n M)).mono
    (fun p (hp : p ∈ {p : ℝ × EuclideanPoint n | 0 < p.1}) => ne_of_gt hp)
  have hΛ : SmoothCKMonogenicOnNhd (fun p => (c / betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k)) •
      generalizedPowerIntegral (α + k + n - 1) k M p) {p | 0 < p.1} :=
    ((smoothCKMonogenicOnNhd_generalizedPowerIntegral (by omega) hM hη hηn).mono
      fun p (hp : p ∈ {p : ℝ × EuclideanPoint n | 0 < p.1}) => Set.mem_compl fun hH => by
        have : 0 < p.1 := hp; have := hH.2; linarith).const_smul hPos _
  have hU := isOpen_generalizedPowerDomain_inter_pos (n := n)
  obtain ⟨p₀, hp₀⟩ := nonempty_generalizedPowerDomain_inter_pos (n := n) (by omega)
  have hloc : EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (c / betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k)) •
          generalizedPowerIntegral (α + k + n - 1) k M p)
      (axialDomain n generalizedPowerDomain ∩ {p | 0 < p.1}) := by
    intro p hp
    rw [hrep hp]
    dsimp only
    rw [eqOn_generalizedPowerIntegral (by omega) hM hη hηn hp.1]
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
          generalizedPowerIntegral (α + k + n - 1) k M p :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hp₀) hloc
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) hPos isPreconnected_fst_pos hC hΛ
    hp₀.2 hev

/-- **The plane-wave integrals are Cauchy type integrals above the hyperplane** [Som88, Theorem 1,
p. 107; DSS92, III.4.3, Theorem 4.3.1, p. 341], `n ≥ 2`, `0 < α`, `k − 1 < α < k`: on `x₀ > 0`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) = λ_k(Re t^α)/σ(η + 1) · ∫₀^∞ t^η Eₖ(x₀ + t, x) dt`,
`η = α + k + n − 1`. -/
theorem planeWaveIntegral_cpow_eq_generalizedPowerIntegral (hn : 2 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα : 0 < α) (hαk : (k : ℝ) - 1 < α) (hαk' : α < k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k)) •
        generalizedPowerIntegral (α + k + n - 1) k M p)
      {p | 0 < p.1} :=
  planeWaveIntegral_cpow_eq_generalizedPowerIntegral_of_eqOn hn hM (by linarith) hαk'
    (betaHalf_mul_funkHeckeCoefficient_im_cpow hn k hα hαk hαk')
    (eqOn_planeWaveIntegral_cpow_generalizedPower_of_pos hn hα hM)

/-- `planeWaveIntegral_cpow_eq_generalizedPowerIntegralNeg` for `−1 < α < k`, given (4.11), lower
signs, and Sommen's ratio at `α`. -/
theorem planeWaveIntegral_cpow_eq_generalizedPowerIntegralNeg_of_eqOn (hn : 2 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα : -1 < α) (hαk' : α < k)
    (hratio : betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re))
    (hrep : EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          innerGeneralizedPower (α - k) k M p +
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          outerGeneralizedPower (α - k - 1) k M p)
      (axialDomain n generalizedPowerDomain ∩ {p | p.1 < 0})) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (-(funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k))) •
        generalizedPowerIntegralNeg (α + k + n - 1) k M p)
      {p | p.1 < 0} := by
  set c := funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re)
  have hσ := betaHalf_pos_of_lt (n := n) k hα hαk'
  have hη : -1 < α + k + n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hηn : α + k + n - 1 < n + 2 * k - 1 := by linarith
  have hNeg : IsOpen {p : ℝ × EuclideanPoint n | p.1 < 0} :=
    isOpen_lt continuous_fst continuous_const
  have hC := (smoothCKMonogenicOnNhd_planeWaveIntegral_cpow (α : ℂ) (sphereRestrictCoord n M)).mono
    (fun p (hp : p ∈ {p : ℝ × EuclideanPoint n | p.1 < 0}) => ne_of_lt hp)
  have hΛ : SmoothCKMonogenicOnNhd (fun p => (-(c / betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k))) •
      generalizedPowerIntegralNeg (α + k + n - 1) k M p) {p | p.1 < 0} :=
    ((smoothCKMonogenicOnNhd_generalizedPowerIntegralNeg (by omega) hM hη hηn).mono
      fun p (hp : p ∈ {p : ℝ × EuclideanPoint n | p.1 < 0}) => Set.mem_compl fun hH => by
        have : p.1 < 0 := hp
        have := hH.2
        simp only [Prod.fst_neg] at this
        linarith).const_smul hNeg _
  have hU : IsOpen (axialDomain n generalizedPowerDomain ∩ {p : ℝ × EuclideanPoint n | p.1 < 0}) :=
    (isOpen_axialDomain isOpen_generalizedPowerDomain).inter hNeg
  obtain ⟨q₀, hq₀⟩ := nonempty_generalizedPowerDomain_inter_pos (n := n) (by omega)
  have hp₀ : ((-q₀.1, q₀.2) : ℝ × EuclideanPoint n) ∈
      axialDomain n generalizedPowerDomain ∩ {p | p.1 < 0} := by
    refine ⟨?_, show -q₀.1 < 0 by linarith [show 0 < q₀.1 from hq₀.2]⟩
    have h1 := hq₀.1
    rw [mem_axialDomain_generalizedPowerDomain] at h1 ⊢
    exact ⟨h1.1, by simpa [neg_sq] using h1.2⟩
  have hloc : EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (-(c / betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k))) •
          generalizedPowerIntegralNeg (α + k + n - 1) k M p)
      (axialDomain n generalizedPowerDomain ∩ {p | p.1 < 0}) := by
    intro p hp
    rw [hrep hp]
    dsimp only
    rw [eqOn_generalizedPowerIntegralNeg (by omega) hM hη hηn hp.1]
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
          generalizedPowerIntegralNeg (α + k + n - 1) k M p :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hp₀) hloc
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) hNeg isPreconnected_fst_neg hC
    hΛ hp₀.2 hev

/-- **The plane-wave integrals are Cauchy type integrals below the hyperplane** [Som88, Theorem 1,
p. 107; DSS92, III.4.3, Theorem 4.3.1, p. 341], `n ≥ 2`, `0 < α`, `k − 1 < α < k`: on `x₀ < 0`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) = −λ_k(Re t^α)/σ(η + 1) · ∫₀^∞ t^η Eₖ(x₀ − t, x) dt`,
`η = α + k + n − 1`. -/
theorem planeWaveIntegral_cpow_eq_generalizedPowerIntegralNeg (hn : 2 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {α : ℝ}
    (hα : 0 < α) (hαk : (k : ℝ) - 1 < α) (hαk' : α < k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => (-(funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) /
          betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k))) •
        generalizedPowerIntegralNeg (α + k + n - 1) k M p)
      {p | p.1 < 0} :=
  planeWaveIntegral_cpow_eq_generalizedPowerIntegralNeg_of_eqOn hn hM (by linarith) hαk'
    (betaHalf_mul_funkHeckeCoefficient_im_cpow hn k hα hαk hαk')
    (eqOn_planeWaveIntegral_cpow_generalizedPower_neg_of_pos hn hα hM)

end CliffordAnalysis
