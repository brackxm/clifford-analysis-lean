/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.GeneralizedCKAxial
public import CliffordAnalysis.FunctionTheory.CKPrimitive

/-!
# The Appell property of the generalized CK extension

[DDG23, (4.8) ii), p. 14], for every real-analytic `f₀`. The Appell polynomials satisfy
`½(∂₀ − D) Q_{k+1} = (k + 1) Q_k`; for the generalized CK extension of any real-analytic `f₀`,

`∂₀ GCK[f₀] = GCK[f₀′]`   and   `½(∂₀ − D) GCK[f₀] = GCK[f₀′]`

near every axis point (`smoothCKTimeDerivative_generalizedCKAnalytic`,
`smoothCKConjugateDirac_generalizedCKAnalytic`): `GCK` intertwines `d/dx₀` with the hypercomplex
derivative. No series is differentiated: near the axis `∂₀ GCK[f₀]` is again axial with smooth
coefficients (`∂₀ (a + x b) = ∂₀ a + x ∂₀ b`) and monogenic, its values on the axis are `f₀′`, and
an axial monogenic function is the generalized CK extension of its restriction
(`eqOn_generalizedCKAnalytic_of_axial`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- `∂₀ (∑ᵢ Gᵢ cᵢ) = ∑ᵢ (∂₀ Gᵢ) cᵢ` at a point where the `Gᵢ` are differentiable. -/
theorem smoothCKTimeDerivative_sum_mul_const {ι : Type*} (s : Finset ι)
    {G : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (c : ι → EuclideanCliffordAlgebra n)
    {p : ℝ × EuclideanPoint n} (hG : ∀ i ∈ s, DifferentiableAt ℝ (ckCoordinates (G i)) p) :
    smoothCKTimeDerivative (fun q => ∑ i ∈ s, G i q * c i) p =
      ∑ i ∈ s, smoothCKTimeDerivative (G i) p * c i := by
  set R : ι → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    fun i => cliffordCoordinateMulRight (c i)
  have hcoord : ckCoordinates (fun q => ∑ i ∈ s, G i q * c i) =
      fun q => ∑ i ∈ s, R i (ckCoordinates (G i) q) := by
    funext q
    simp [R, cliffordCoordinateMulRight_apply, ckCoordinates, map_sum]
  have hdiff : ∀ i ∈ s, DifferentiableAt ℝ (fun q => R i (ckCoordinates (G i) q)) p :=
    fun i hi => (R i).differentiableAt.comp p (hG i hi)
  have hD : DifferentiableAt ℝ (ckCoordinates (fun q => ∑ i ∈ s, G i q * c i)) p := by
    rw [hcoord]; exact DifferentiableAt.fun_sum hdiff
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hD, map_sum, hcoord,
    fderiv_fun_sum hdiff]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show (fun q => R i (ckCoordinates (G i) q)) = (R i) ∘ ckCoordinates (G i) from rfl,
    ((R i).hasFDerivAt.comp p (hG i hi).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
    ← euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative (hG i hi)]
  simp [R, cliffordCoordinateMulRight_apply]

/-- `∂₀ (a + x b) = ∂₀ a + x ∂₀ b` at a point of `axialDomain n U`, for `a`, `b` smooth on `U`. -/
theorem smoothCKTimeDerivative_smoothAxial_of_mem {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {a b : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ axialDomain n U) :
    smoothCKTimeDerivative (smoothAxial n a b) p =
      smoothAxial n (axialTimeDeriv a) (axialTimeDeriv b) p := by
  have hq : (p.1, euclideanSqNorm p.2) ∈ U := hp
  obtain ⟨a', ha', haa'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn ha hU hq
  obtain ⟨b', hb', hbb'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn hb hU hq
  rw [smoothCKTimeDerivative_congr_of_eventuallyEq (smoothAxial_eventuallyEq haa' hbb'),
    smoothCKTimeDerivative_smoothAxial (ha'.differentiable (by simp))
      (hb'.differentiable (by simp))]
  simp only [smoothAxial]
  rw [(axialTimeDeriv_eventuallyEq haa').eq_of_nhds, (axialTimeDeriv_eventuallyEq hbb').eq_of_nhds]

/-- The formula `∑ⱼ xʲ f₀⁽ʲ⁾(x₀)/P(j)` at `p` only depends on the germ of `f₀` at `p.1`. -/
theorem generalizedCKAnalytic_congr {f g : ℝ → EuclideanCliffordCoordinates n}
    {p : ℝ × EuclideanPoint n}
    (h : f =ᶠ[𝓝 p.1] g) : generalizedCKAnalytic f p = generalizedCKAnalytic g p := by
  simp only [generalizedCKAnalytic]
  congr 1
  refine tsum_congr fun j => ?_
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    (h.iteratedFDeriv ℝ j).eq_of_nhds]

/-- **`∂₀ GCK[f₀] = GCK[f₀′]`** near `(t₀, 0)`, `n ≥ 1`, for `f₀` analytic at `t₀`. -/
theorem smoothCKTimeDerivative_generalizedCKAnalytic (hn : n ≠ 0)
    {f₀ : ℝ → EuclideanCliffordCoordinates n}
    {t₀ : ℝ} (hf : AnalyticAt ℝ f₀ t₀) :
    ∃ ε > 0, EqOn (smoothCKTimeDerivative (generalizedCKAnalytic f₀))
        (generalizedCKAnalytic (deriv f₀))
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  obtain ⟨R, hR, c, hc, hfc⟩ := exists_powSeries_of_analyticAt hf
  set R₀ := generalizedCKRadius R
  have hR₀ : 0 < R₀ := generalizedCKRadius_pos hR
  set V : Set (ℝ × ℝ) := Metric.ball (t₀, 0) R₀
  have hVo : IsOpen V := Metric.isOpen_ball
  have hDo : IsOpen (axialDomain n V) := isOpen_axialDomain hVo
  set A := fun S => generalizedCKCoordA t₀ c S
  set B := fun S => generalizedCKCoordB t₀ c S
  have hA : ∀ S, ContDiffOn ℝ ∞ (A S) V := fun S =>
      (contDiffOn_generalizedCKCoordA_generalizedCKCoordB hn t₀ hR hc S).1
  have hB : ∀ S, ContDiffOn ℝ ∞ (B S) V := fun S =>
      (contDiffOn_generalizedCKCoordA_generalizedCKCoordB hn t₀ hR hc S).2
  set G := generalizedCKSeries t₀ c
  -- on `axialDomain n V` the formula is `G`, an axial function
  have hGa : ∀ p ∈ axialDomain n V, generalizedCKAnalytic f₀ p = G p := fun p hp =>
    (generalizedCKSeries_eq_generalizedCKAnalytic hn hc hfc
        (abs_add_euclideanNorm_lt_of_mem hR le_rfl hp)).symm
  have hGax : ∀ p ∈ axialDomain n V,
      G p = ∑ S, smoothAxial n (A S) (B S) p * euclideanCliffordBasis n S :=
    fun p hp => generalizedCKSeries_eq_sum_smoothAxial hn t₀ hR hc hp
  -- `G` is monogenic on the diamond, hence near `axialDomain n V`
  set Δ : Set (ℝ × EuclideanPoint n) := {p | ENNReal.ofReal (|p.1 - t₀| + euclideanNorm p.2) <
    ENNReal.ofReal R}
  have hGm : SmoothCKMonogenicOnNhd G Δ := smoothCKMonogenicOnNhd_generalizedCKSeries hn t₀
    (fun r hr => hc r r.2 ((ENNReal.ofReal_lt_ofReal_iff hR).1 (by simpa using hr)))
  have hΔo : IsOpen Δ := isOpen_lt (ENNReal.continuous_ofReal.comp
    ((continuous_fst.sub continuous_const).abs.add (continuous_euclideanNorm.comp continuous_snd)))
    continuous_const
  have hVΔ : axialDomain n V ⊆ Δ := fun p hp =>
    (ENNReal.ofReal_lt_ofReal_iff hR).2 (abs_add_euclideanNorm_lt_of_mem hR le_rfl hp)
  -- `∂₀ G` is monogenic: `(∂₀ − D) G = 2 ∂₀ G`
  have hconj : SmoothCKMonogenicOnNhd (smoothCKConjugateDirac G) Δ :=
    smoothCKMonogenicOnNhd_smoothCKConjugateDirac (by omega) hΔo
      (harmonicOnNhd_ckCoordinates_comp hΔo hGm)
  have hT : ∀ p ∈ Δ, smoothCKTimeDerivative G p = (1 / 2 : ℝ) • smoothCKConjugateDirac G p := by
    intro p hp
    have h0 := (hGm p hp).2
    rw [smoothCKDirac] at h0
    rw [smoothCKConjugateDirac, eq_neg_of_add_eq_zero_right h0]
    rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  have hTm : SmoothCKMonogenicOnNhd (smoothCKTimeDerivative G) Δ := fun p hp =>
    ((hconj.const_smul hΔo (1 / 2 : ℝ)) p hp).congr_of_eventuallyEq (by
      filter_upwards [hΔo.mem_nhds hp] with q hq
      exact (hT q hq).symm)
  -- `∂₀ G` is axial with smooth coefficients on `axialDomain n V`
  set H := fun p => ∑ S, smoothAxial n (axialTimeDeriv (A S)) (axialTimeDeriv (B S)) p *
    euclideanCliffordBasis n S
  have hTH : ∀ p ∈ axialDomain n V, smoothCKTimeDerivative G p = H p := by
    intro p hp
    have hev : G =ᶠ[𝓝 p] fun q =>
        ∑ S, smoothAxial n (A S) (B S) q * euclideanCliffordBasis n S := by
      filter_upwards [hDo.mem_nhds hp] with q hq
      exact hGax q hq
    rw [smoothCKTimeDerivative_congr_of_eventuallyEq hev,
      smoothCKTimeDerivative_sum_mul_const _ _ fun S _ =>
        ((contDiffOn_ckCoordinates_smoothAxial (hA S) (hB S)).contDiffAt
          (hDo.mem_nhds hp)).differentiableAt (by simp)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [smoothCKTimeDerivative_smoothAxial_of_mem hVo (hA S) (hB S) hp]
  have hHm : SmoothCKMonogenicOnNhd H (axialDomain n V) := fun p hp =>
    (hTm p (hVΔ hp)).congr_of_eventuallyEq (by
      filter_upwards [hDo.mem_nhds hp] with q hq
      exact hTH q hq)
  have hAt : ∀ S, ContDiffOn ℝ ∞ (axialTimeDeriv (A S)) V := fun S =>
    contDiffOn_axialTimeDeriv_of_isOpen (hA S) hVo
  have hBt : ∀ S, ContDiffOn ℝ ∞ (axialTimeDeriv (B S)) V := fun S =>
    contDiffOn_axialTimeDeriv_of_isOpen (hB S) hVo
  obtain ⟨-, ε, hε, hEq⟩ := eqOn_generalizedCKAnalytic_of_axial hn hVo hAt hBt hHm
    (Metric.mem_ball_self hR₀)
  -- the values of `∂₀ G` on the axis are `f₀′`
  have haxis : ∀ t, |t - t₀| < R₀ → 𝔈 (H (t, 0)) = deriv f₀ t := by
    intro t ht
    have htD : ((t, 0) : ℝ × EuclideanPoint n) ∈ axialDomain n V := by
      rw [mem_axialDomain]
      simpa [V, Metric.mem_ball, Prod.dist_eq, Real.dist_eq, euclideanSqNorm, euclideanNormSq,
        hR₀] using ht
    rw [← hTH _ htD]
    have hd : DifferentiableAt ℝ (ckCoordinates G) (t, 0) :=
      ((hGm _ (hVΔ htD)).1).differentiableAt (by simp)
    rw [euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hd]
    have hR₀R : R₀ < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hev : (fun s : ℝ => ckCoordinates G (s, 0)) =ᶠ[𝓝 t] f₀ := by
      have hI : IsOpen {s : ℝ | |s - t₀| < R} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      filter_upwards [hI.mem_nhds (ht.trans hR₀R)] with s hs
      simp only [ckCoordinates, G, generalizedCKSeries_axis, LinearEquiv.apply_symm_apply]
      exact (hfc s hs).symm
    have hcomp : HasDerivAt (fun s : ℝ => ckCoordinates G (s, 0))
        (fderiv ℝ (ckCoordinates G) (t, 0) ((1 : ℝ), (0 : EuclideanPoint n))) t := by
      have h1 : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × EuclideanPoint n)) ((1 : ℝ), 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : EuclideanPoint n))
      exact hd.hasFDerivAt.comp_hasDerivAt t h1
    rw [← hcomp.deriv, hev.deriv_eq]
  -- conclude on a small ball
  refine ⟨min ε R₀, lt_min hε hR₀, fun p hp => ?_⟩
  have hpV : p ∈ axialDomain n V := Metric.ball_subset_ball (min_le_right _ _) hp
  have hpε : p ∈ axialDomain n (Metric.ball (t₀, 0) ε) :=
    Metric.ball_subset_ball (min_le_left _ _) hp
  have hp1 : |p.1 - t₀| < R₀ := by
    have hq : dist ((p.1, euclideanSqNorm p.2) : ℝ × ℝ) (t₀, 0) < R₀ := hpV
    rw [Prod.dist_eq, Real.dist_eq] at hq
    exact (le_max_left _ _).trans_lt hq
  have hI : IsOpen {s : ℝ | |s - t₀| < R₀} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hfg : (fun t => 𝔈 (H (t, 0))) =ᶠ[𝓝 p.1] deriv f₀ := by
    filter_upwards [hI.mem_nhds hp1] with s hs
    exact haxis s hs
  have hDG : smoothCKTimeDerivative (generalizedCKAnalytic f₀) p = smoothCKTimeDerivative G p :=
    smoothCKTimeDerivative_congr_of_eventuallyEq (by
      filter_upwards [hDo.mem_nhds hpV] with q hq
      exact hGa q hq)
  rw [hDG, hTH p hpV]
  exact (hEq hpε).trans (generalizedCKAnalytic_congr hfg)

/-- **The Appell property of the generalized CK extension** [DDG23, (4.8) ii), p. 14], `n ≥ 1`:
`½(∂₀ − D) GCK[f₀] = GCK[f₀′]` near `(t₀, 0)`, for `f₀` analytic at `t₀`. -/
theorem smoothCKConjugateDirac_generalizedCKAnalytic (hn : n ≠ 0)
    {f₀ : ℝ → EuclideanCliffordCoordinates n}
    {t₀ : ℝ} (hf : AnalyticAt ℝ f₀ t₀) :
    ∃ ε > 0, EqOn (fun p => (1 / 2 : ℝ) • smoothCKConjugateDirac (generalizedCKAnalytic f₀) p)
      (generalizedCKAnalytic (deriv f₀)) (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  obtain ⟨ε₁, hε₁, h1⟩ := smoothCKTimeDerivative_generalizedCKAnalytic hn hf
  obtain ⟨U, hUo, hU, hm⟩ := smoothCKMonogenicOnNhd_generalizedCKAnalytic hn
    (Ω₁ := {t₀}) (fun t ht => by rw [Set.mem_singleton_iff.1 ht]; exact hf)
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.isOpen_iff.1 hUo _ (hU t₀ rfl)
  refine ⟨min ε₁ (min ε₂ (ε₂ ^ 2)), lt_min hε₁ (lt_min hε₂ (by positivity)), fun p hp => ?_⟩
  have hp1 : p ∈ axialDomain n (Metric.ball (t₀, 0) ε₁) :=
    Metric.ball_subset_ball (min_le_left _ _) hp
  have hq : dist ((p.1, euclideanSqNorm p.2) : ℝ × ℝ) (t₀, 0) < min ε₁ (min ε₂ (ε₂ ^ 2)) := hp
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero] at hq
  have ht : |p.1 - t₀| < ε₂ :=
    ((le_max_left _ _).trans_lt hq).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hs : euclideanSqNorm p.2 < ε₂ ^ 2 :=
    (le_abs_self _).trans_lt (((le_max_right _ _).trans_lt hq).trans_le
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hx : ‖p.2‖ < ε₂ := by
    have hE : euclideanNorm p.2 < ε₂ := by
      rw [euclideanNorm, show ε₂ = Real.sqrt (ε₂ ^ 2) from (Real.sqrt_sq hε₂.le).symm]
      exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _) hs
    refine (pi_norm_lt_iff hε₂).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact (abs_apply_le_euclideanNorm p.2 i).trans_lt hE
  have hpU : p ∈ U := hball (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_zero_right]
    exact max_lt ht hx)
  have h0 := (hm p hpU).2
  rw [smoothCKDirac] at h0
  simp only
  rw [smoothCKConjugateDirac, eq_neg_of_add_eq_zero_right h0, sub_neg_eq_add, ← two_smul ℝ,
    smul_smul]
  norm_num
  exact h1 hp1

end CliffordAnalysis
