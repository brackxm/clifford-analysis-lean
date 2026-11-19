/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.Continuation
public import CliffordAnalysis.GeneralizedPower.PlaneWaveCauchyTypeNegative

/-!
# The generalized power plane-wave integrals on the half spaces

[DSS92, III.4.3, (4.11), p. 341]. The source states (4.11) for the integrals on the half spaces
`ℝ^{m+1}_±`. With the continuations of `GeneralizedPower/Continuation.lean` it holds there off the
axis: if `G_I` and `G_O` are monogenic on `{x ≠ 0}` and equal to `CK(|x|^{α−k} Pₖ)` and `CK(x
|x|^{α−k−1} Pₖ)` on `{|x₀| < |x|}`, then, `n ≥ 2`, `α > −1`,

`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ dσ = λ_k(Re t^α) G_I ∓ λ_{k+1}(Im t^α) G_O`
  on `{±x₀ > 0, x ≠ 0}`   (`eqOn_planeWaveIntegral_cpow_halfSpace_pos`, `…_neg`),

`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) ω Pₖ dσ = λ_{k+1}(Re t^α) G_O ± λ_k(Im t^α) G_I`
  on `{±x₀ > 0, x ≠ 0}`   (`eqOn_planeWaveIntegral_cpow_sphereMulWeight_halfSpace_pos`, `…_neg`),

by the identity theorem on the connected sets `(0, ∞) × (ℝⁿ ∖ {0})` and `(−∞, 0) × (ℝⁿ ∖ {0})` from
the cone (`GeneralizedPower/PlaneWaveCK.lean`, `GeneralizedPower/PlaneWaveLower.lean`, and for `−1 <
α ≤ 0` `GeneralizedPower/PlaneWaveNegative.lean`, `GeneralizedPower/PlaneWaveNegativeLower.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace CliffordAnalysis

variable {n : ℕ}

/-- The half spaces off the axis are connected for `n ≥ 2`. -/
theorem isPreconnected_halfSpace_compl_axis (hn : 2 ≤ n) (s : Set ℝ) (hs : IsPreconnected s) :
    IsPreconnected {p : ℝ × EuclideanPoint n | p.1 ∈ s ∧ p.2 ≠ 0} := by
  have hrank : 1 < Module.rank ℝ (EuclideanPoint n) := by
    rw [rank_fin_fun]; exact_mod_cast hn
  have h := hs.prod
    (isConnected_compl_singleton_of_one_lt_rank hrank (0 : EuclideanPoint n)).isPreconnected
  convert h using 1
  ext p
  simp [Set.mem_prod]

/-- **The identity theorem from the cone to a half space off the axis**: two functions monogenic
on `{x₀ ∈ s, x ≠ 0}`, `s` open and preconnected, agreeing on `{x₀ ∈ s} ∩ {|x₀| < |x|}` at a point,
agree on `{x₀ ∈ s, x ≠ 0}`. -/
theorem eqOn_halfSpace_of_eqOn_cone (hn : 2 ≤ n) {s : Set ℝ} (hso : IsOpen s)
    (hsc : IsPreconnected s) {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F {p | p.1 ∈ s ∧ p.2 ≠ 0})
    (hG : SmoothCKMonogenicOnNhd G {p | p.1 ∈ s ∧ p.2 ≠ 0})
    {p₀ : ℝ × EuclideanPoint n} (hp₀ : p₀ ∈ axialDomain n generalizedPowerDomain ∩ {p | p.1 ∈ s})
    (h : EqOn F G (axialDomain n generalizedPowerDomain ∩ {p | p.1 ∈ s})) :
    EqOn F G {p | p.1 ∈ s ∧ p.2 ≠ 0} := by
  have hΩ : IsOpen {p : ℝ × EuclideanPoint n | p.1 ∈ s ∧ p.2 ≠ 0} :=
    (hso.preimage continuous_fst).inter (isOpen_ne_fun continuous_snd continuous_const)
  have hU : IsOpen (axialDomain n generalizedPowerDomain ∩ {p : ℝ × EuclideanPoint n | p.1 ∈ s}) :=
    (isOpen_axialDomain isOpen_generalizedPowerDomain).inter (hso.preimage continuous_fst)
  have hp₀' : p₀ ∈ {p : ℝ × EuclideanPoint n | p.1 ∈ s ∧ p.2 ≠ 0} := by
    refine ⟨hp₀.2, fun h0 => ?_⟩
    have := (mem_axialDomain_generalizedPowerDomain.1 hp₀.1).1
    rw [h0] at this
    simp [euclideanNormSq] at this
  exact eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) hΩ
    (isPreconnected_halfSpace_compl_axis hn s hsc) hF hG hp₀'
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hp₀) h)

/-- Points `(±1/2, e₀)` of the cone in each half space. -/
theorem mem_generalizedPowerDomain_halfSpace (hn : 1 ≤ n) (t : ℝ) (ht : t ^ 2 < 1) :
    ((t, (Pi.single ⟨0, by omega⟩ 1 : EuclideanPoint n)) : ℝ × EuclideanPoint n) ∈
      axialDomain n generalizedPowerDomain := by
  have he : euclideanNormSq (Pi.single ⟨0, by omega⟩ 1 : EuclideanPoint n) = 1 := by
    simp only [euclideanNormSq]
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [mem_axialDomain_generalizedPowerDomain, he]
  exact ⟨one_pos, ht⟩

variable {α : ℝ} {k : ℕ} {M : CliffordPolynomial n}
  {GI GO : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}

/-- (4.11), lower signs, against `ω Pₖ`, for every real `α > −1`. -/
theorem eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_neg (hn : 2 ≤ n)
    {α : ℝ} (hα : -1 < α) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M)))
      (fun p => funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          outerGeneralizedPower (α - k - 1) k M p -
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          innerGeneralizedPower (α - k) k M p)
      (axialDomain n generalizedPowerDomain ∩ {p | p.1 < 0}) := by
  rcases le_or_gt α 0 with h | h
  · exact eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_neg_of_mem_Ioc hn hα h hM
  · exact eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_neg_of_pos hn h hM

@[deprecated (since := "2026-11-18")]
alias eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_neg_of_gt_neg_one :=
  eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_neg

/-- **(4.11) on the upper half space** [DSS92, III.4.3, (4.11), p. 341, upper signs], `n ≥ 2`,
`α > −1`: with continuations `G_I`, `G_O` of `CK(|x|^{α−k} Pₖ)`, `CK(x |x|^{α−k−1} Pₖ)` to
`{x ≠ 0}`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ dσ = λ_k(Re t^α) G_I − λ_{k+1}(Im t^α) G_O` on `{x₀ > 0, x ≠ 0}`. -/
theorem eqOn_planeWaveIntegral_cpow_halfSpace_pos (hn : 2 ≤ n) (hα : -1 < α)
    (hM : M ∈ homogeneousMonogenicSubmodule n k)
    (hGI : SmoothCKMonogenicOnNhd GI {p | p.2 ≠ 0})
    (hGIe : EqOn GI (innerGeneralizedPower (α - k) k M) (axialDomain n generalizedPowerDomain))
    (hGO : SmoothCKMonogenicOnNhd GO {p | p.2 ≠ 0})
    (hGOe : EqOn GO (outerGeneralizedPower (α - k - 1) k M)
        (axialDomain n generalizedPowerDomain)) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) • GI p -
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) • GO p)
      {p | p.1 ∈ Ioi 0 ∧ p.2 ≠ 0} := by
  have hΩ : IsOpen {p : ℝ × EuclideanPoint n | p.1 ∈ Ioi 0 ∧ p.2 ≠ 0} :=
    (isOpen_Ioi.preimage continuous_fst).inter (isOpen_ne_fun continuous_snd continuous_const)
  have hsub₁ : {q : ℝ × EuclideanPoint n | q.1 ∈ Ioi 0 ∧ q.2 ≠ 0} ⊆ {q | q.1 ≠ 0} :=
    fun q hq => ne_of_gt hq.1
  have hsub₂ : {q : ℝ × EuclideanPoint n | q.1 ∈ Ioi 0 ∧ q.2 ≠ 0} ⊆ {q | q.2 ≠ 0} :=
    fun q hq => hq.2
  refine eqOn_halfSpace_of_eqOn_cone hn isOpen_Ioi isPreconnected_Ioi
    ((smoothCKMonogenicOnNhd_planeWaveIntegral_cpow _ _).mono hsub₁)
    (((hGI.mono hsub₂).const_smul hΩ _).sub hΩ ((hGO.mono hsub₂).const_smul hΩ _))
    (p₀ := ((1 : ℝ) / 2, Pi.single ⟨0, by omega⟩ 1))
    ⟨mem_generalizedPowerDomain_halfSpace (by omega) _ (by norm_num), show (0 : ℝ) < 1 /
        2 by norm_num⟩
    fun p hp => ?_
  rw [eqOn_planeWaveIntegral_cpow_generalizedPower hn hα hM ⟨hp.1, hp.2⟩]
  dsimp only
  rw [hGIe hp.1, hGOe hp.1]

/-- **(4.11) on the lower half space** [DSS92, III.4.3, (4.11), p. 341, lower signs], `n ≥ 2`,
`α > −1`: on `{x₀ < 0, x ≠ 0}`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ dσ = λ_k(Re t^α) G_I + λ_{k+1}(Im t^α) G_O`. -/
theorem eqOn_planeWaveIntegral_cpow_halfSpace_neg (hn : 2 ≤ n) (hα : -1 < α)
    (hM : M ∈ homogeneousMonogenicSubmodule n k)
    (hGI : SmoothCKMonogenicOnNhd GI {p | p.2 ≠ 0})
    (hGIe : EqOn GI (innerGeneralizedPower (α - k) k M) (axialDomain n generalizedPowerDomain))
    (hGO : SmoothCKMonogenicOnNhd GO {p | p.2 ≠ 0})
    (hGOe : EqOn GO (outerGeneralizedPower (α - k - 1) k M)
        (axialDomain n generalizedPowerDomain)) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) • GI p +
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) • GO p)
      {p | p.1 ∈ Iio 0 ∧ p.2 ≠ 0} := by
  have hΩ : IsOpen {p : ℝ × EuclideanPoint n | p.1 ∈ Iio 0 ∧ p.2 ≠ 0} :=
    (isOpen_Iio.preimage continuous_fst).inter (isOpen_ne_fun continuous_snd continuous_const)
  have hsub₁ : {q : ℝ × EuclideanPoint n | q.1 ∈ Iio 0 ∧ q.2 ≠ 0} ⊆ {q | q.1 ≠ 0} :=
    fun q hq => ne_of_lt hq.1
  have hsub₂ : {q : ℝ × EuclideanPoint n | q.1 ∈ Iio 0 ∧ q.2 ≠ 0} ⊆ {q | q.2 ≠ 0} :=
    fun q hq => hq.2
  refine eqOn_halfSpace_of_eqOn_cone hn isOpen_Iio isPreconnected_Iio
    ((smoothCKMonogenicOnNhd_planeWaveIntegral_cpow _ _).mono hsub₁)
    (((hGI.mono hsub₂).const_smul hΩ _).add hΩ ((hGO.mono hsub₂).const_smul hΩ _))
    (p₀ := ((-1 : ℝ) / 2, Pi.single ⟨0, by omega⟩ 1))
    ⟨mem_generalizedPowerDomain_halfSpace (by omega) _ (by norm_num), show (-1 : ℝ) / 2 <
        0 by norm_num⟩
    fun p hp => ?_
  rw [eqOn_planeWaveIntegral_cpow_generalizedPower_neg hn hα hM ⟨hp.1, hp.2⟩]
  dsimp only
  rw [hGIe hp.1, hGOe hp.1]

/-- **(4.11) for `ω Pₖ` on the upper half space** [DSS92, III.4.3, (4.11), p. 341], `n ≥ 2`,
`α > −1`: on `{x₀ > 0, x ≠ 0}`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) ω Pₖ dσ = λ_{k+1}(Re t^α) G_O + λ_k(Im t^α) G_I`. -/
theorem eqOn_planeWaveIntegral_cpow_sphereMulWeight_halfSpace_pos (hn : 2 ≤ n) (hα : -1 < α)
    (hM : M ∈ homogeneousMonogenicSubmodule n k)
    (hGI : SmoothCKMonogenicOnNhd GI {p | p.2 ≠ 0})
    (hGIe : EqOn GI (innerGeneralizedPower (α - k) k M) (axialDomain n generalizedPowerDomain))
    (hGO : SmoothCKMonogenicOnNhd GO {p | p.2 ≠ 0})
    (hGOe : EqOn GO (outerGeneralizedPower (α - k - 1) k M)
        (axialDomain n generalizedPowerDomain)) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M)))
      (fun p => funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) • GO p +
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) • GI p)
      {p | p.1 ∈ Ioi 0 ∧ p.2 ≠ 0} := by
  have hΩ : IsOpen {p : ℝ × EuclideanPoint n | p.1 ∈ Ioi 0 ∧ p.2 ≠ 0} :=
    (isOpen_Ioi.preimage continuous_fst).inter (isOpen_ne_fun continuous_snd continuous_const)
  have hsub₁ : {q : ℝ × EuclideanPoint n | q.1 ∈ Ioi 0 ∧ q.2 ≠ 0} ⊆ {q | q.1 ≠ 0} :=
    fun q hq => ne_of_gt hq.1
  have hsub₂ : {q : ℝ × EuclideanPoint n | q.1 ∈ Ioi 0 ∧ q.2 ≠ 0} ⊆ {q | q.2 ≠ 0} :=
    fun q hq => hq.2
  refine eqOn_halfSpace_of_eqOn_cone hn isOpen_Ioi isPreconnected_Ioi
    ((smoothCKMonogenicOnNhd_planeWaveIntegral_cpow _ _).mono hsub₁)
    (((hGO.mono hsub₂).const_smul hΩ _).add hΩ ((hGI.mono hsub₂).const_smul hΩ _))
    (p₀ := ((1 : ℝ) / 2, Pi.single ⟨0, by omega⟩ 1))
    ⟨mem_generalizedPowerDomain_halfSpace (by omega) _ (by norm_num), show (0 : ℝ) < 1 /
        2 by norm_num⟩
    fun p hp => ?_
  rw [eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower hn hα hM
      ⟨hp.1, hp.2⟩]
  dsimp only
  rw [hGIe hp.1, hGOe hp.1]

/-- **(4.11) for `ω Pₖ` on the lower half space** [DSS92, III.4.3, (4.11), p. 341], `n ≥ 2`,
`α > −1`: on `{x₀ < 0, x ≠ 0}`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) ω Pₖ dσ = λ_{k+1}(Re t^α) G_O − λ_k(Im t^α) G_I`. -/
theorem eqOn_planeWaveIntegral_cpow_sphereMulWeight_halfSpace_neg (hn : 2 ≤ n) (hα : -1 < α)
    (hM : M ∈ homogeneousMonogenicSubmodule n k)
    (hGI : SmoothCKMonogenicOnNhd GI {p | p.2 ≠ 0})
    (hGIe : EqOn GI (innerGeneralizedPower (α - k) k M) (axialDomain n generalizedPowerDomain))
    (hGO : SmoothCKMonogenicOnNhd GO {p | p.2 ≠ 0})
    (hGOe : EqOn GO (outerGeneralizedPower (α - k - 1) k M)
        (axialDomain n generalizedPowerDomain)) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M)))
      (fun p => funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) • GO p -
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) • GI p)
      {p | p.1 ∈ Iio 0 ∧ p.2 ≠ 0} := by
  have hΩ : IsOpen {p : ℝ × EuclideanPoint n | p.1 ∈ Iio 0 ∧ p.2 ≠ 0} :=
    (isOpen_Iio.preimage continuous_fst).inter (isOpen_ne_fun continuous_snd continuous_const)
  have hsub₁ : {q : ℝ × EuclideanPoint n | q.1 ∈ Iio 0 ∧ q.2 ≠ 0} ⊆ {q | q.1 ≠ 0} :=
    fun q hq => ne_of_lt hq.1
  have hsub₂ : {q : ℝ × EuclideanPoint n | q.1 ∈ Iio 0 ∧ q.2 ≠ 0} ⊆ {q | q.2 ≠ 0} :=
    fun q hq => hq.2
  refine eqOn_halfSpace_of_eqOn_cone hn isOpen_Iio isPreconnected_Iio
    ((smoothCKMonogenicOnNhd_planeWaveIntegral_cpow _ _).mono hsub₁)
    (((hGO.mono hsub₂).const_smul hΩ _).sub hΩ ((hGI.mono hsub₂).const_smul hΩ _))
    (p₀ := ((-1 : ℝ) / 2, Pi.single ⟨0, by omega⟩ 1))
    ⟨mem_generalizedPowerDomain_halfSpace (by omega) _ (by norm_num), show (-1 : ℝ) / 2 <
        0 by norm_num⟩
    fun p hp => ?_
  rw [eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_neg hn hα hM
    ⟨hp.1, hp.2⟩]
  dsimp only
  rw [hGIe hp.1, hGOe hp.1]

end CliffordAnalysis
