/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Subharmonic.ArcsinePotential
public import ClassicalAnalysis.Subharmonic.Basic

/-!
# Lelong's lemma on `[−1, 1]` and on products of ellipses

For [BP84, Theorem 2.4] (`FunctionTheory/CK/CKBiregularHartogs.lean`), following [Bom17]; the proof of
Lelong's lemma on `[−1, 1]` through the arcsine potential replaces [Bom17]'s polar sets.

* The potential `U_E` of the arcsine measure `μ` restricted to a closed `E ⊆ ℝ` is harmonic off
  `E` (`harmonicOn_logPotential_restrict`): on a circle missing `E` Jensen's formula gives
  `⨍ log |c + re^{iθ} − t| dθ = log |c − t|`, and the kernel is bounded on the circle times the
  compact `E ∩ [−1, 1]`, so Fubini applies.
* **Lelong's lemma on `[−1, 1]`** (`lelong_interval`): subharmonic `φ_k ≤ B` on the closed ellipse `ellipse R`, `R > 1`,
  with `limsup φ_k ≤ A` at each point of `[−1, 1]`, are eventually at most
  `A + (B − A) h_R + η` on the whole ellipse, `h_R = log ρ / log R`.  The closed sets
  `E_m = {t : φ_k(t) ≤ A + η for k ≥ m}` exhaust `[−1, 1]`; on `G_r ∖ E_m`, `1 < r < R`, the
  maximum principle compares `φ_k` with `A + η + κ(U_{E_m} + log 2 + ε)`, `κ = (B − A − η)/log r`,
  by the arcsine potential (`U + log 2 = log ρ`, `logPotential_arcsineMeasure`) and
  `|U − U_{E_m}| ≤ ε` once `μ([−1, 1] ∖ E_m)` is small (`abs_setIntegral_log_le`); the maximum
  principle is applied on the open set `G_r ∖ E_m` (`SubharmonicOn.maximum_principle_frontier`),
  since `E_m` has empty interior in `ℂ`.
* **Lelong's lemma on a product of ellipses** (`lelong_polyEllipse`): the same in each variable of `ℂ^d` separately gives
  `limsup φ_k ≤ B − (B − A) ∏ (1 − h_R(zᵢ))`, by induction on the set of complexified coordinates.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace ClassicalAnalysis

theorem arcsineMeasure_restrict_Icc : arcsineMeasure.restrict (Icc (-1) 1) = arcsineMeasure :=
  Measure.restrict_eq_self_of_ae_mem ae_arcsineMeasure_mem_Icc

theorem itau_eq : itau = Ioc 0 (2 * π) := rfl

/-- **Harmonicity of the restricted potentials**: off a closed `E ⊆ ℝ`, the potential of `arcsineMeasure.restrict E` is harmonic
(Fubini and Jensen's formula on each circle that misses `E`). -/
theorem harmonicOn_logPotential_restrict {E : Set ℝ} (hE : IsClosed E) :
    HarmonicOn (logPotential (arcsineMeasure.restrict E)) ((fun t : ℝ ↦ (t : ℂ)) '' E)ᶜ := by
  refine ⟨(continuous_logPotential_restrict hE.measurableSet).continuousOn, ?_⟩
  intro c r hr hball
  set E' := E ∩ Icc (-1 : ℝ) 1 with hE'
  have hE'm : MeasurableSet E' := hE.measurableSet.inter measurableSet_Icc
  have hν : arcsineMeasure.restrict E = arcsineMeasure.restrict E' := by
    rw [hE', ← Measure.restrict_restrict hE.measurableSet, arcsineMeasure_restrict_Icc]
  rw [hν]
  set ν := arcsineMeasure.restrict E' with hνdef
  have hE'c : IsCompact E' := isCompact_Icc.inter_left hE
  have hcm : ∀ θ, ‖circleMap c r θ - c‖ = r := fun θ ↦ by
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
  -- the points of `E'` lie outside the closed disc
  have hout : ∀ t ∈ E', r < ‖c - t‖ := by
    intro t ht
    by_contra h
    refine hball (mem_closedBall.2 ?_) ⟨t, ht.1, rfl⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact not_lt.1 h
  obtain ⟨d, hd, hdE⟩ := hE'c.exists_forall_le' (f := fun t : ℝ ↦ ‖c - t‖ - r)
    (by fun_prop) (a := 0) (fun t ht ↦ sub_pos.2 (hout t ht))
  have hlow : ∀ t ∈ E', ∀ θ, d ≤ ‖circleMap c r θ - t‖ := by
    intro t ht θ
    have h1 : d ≤ ‖c - t‖ - r := hdE t ht
    have : ‖c - t‖ ≤ ‖circleMap c r θ - t‖ + r := by
      calc ‖c - t‖ = ‖(circleMap c r θ - t) - (circleMap c r θ - c)‖ := by congr 1; ring
        _ ≤ ‖circleMap c r θ - t‖ + ‖circleMap c r θ - c‖ := norm_sub_le _ _
        _ = _ := by rw [hcm]
    linarith
  set D := ‖c‖ + r + 1
  have hup : ∀ t ∈ E', ∀ θ, ‖circleMap c r θ - t‖ ≤ D := by
    intro t ht θ
    have h1 : ‖circleMap c r θ‖ ≤ ‖c‖ + r := by
      calc ‖circleMap c r θ‖ = ‖c + (circleMap c r θ - c)‖ := by congr 1; ring
        _ ≤ ‖c‖ + ‖circleMap c r θ - c‖ := norm_add_le _ _
        _ = ‖c‖ + r := by rw [hcm]
    have h2 : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨ht.2.1, ht.2.2⟩
    linarith [norm_sub_le (circleMap c r θ) (t : ℂ)]
  have hbound : ∀ t ∈ E', ∀ θ,
      |Real.log ‖circleMap c r θ - t‖| ≤ |Real.log d| + |Real.log D| := by
    intro t ht θ
    have h1 := hlow t ht θ
    have h2 := hup t ht θ
    have hpos : 0 < ‖circleMap c r θ - t‖ := hd.trans_le h1
    have l1 := Real.log_le_log hd h1
    have l2 := Real.log_le_log hpos h2
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log d), le_abs_self (Real.log D),
      abs_nonneg (Real.log d), abs_nonneg (Real.log D)]
  have : IsFiniteMeasure (volume.restrict itau) := by rw [itau_eq]; infer_instance
  have hmeas : Measurable fun p : ℝ × ℝ ↦ Real.log ‖circleMap c r p.2 - p.1‖ :=
    Measurable.log ((((continuous_circleMap c r).comp continuous_snd).sub
      (Complex.continuous_ofReal.comp continuous_fst)).norm.measurable)
  have hG : Integrable (Function.uncurry fun (t : ℝ) (θ : ℝ) ↦ Real.log ‖circleMap c r θ - t‖)
      (ν.prod (volume.restrict itau)) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (|Real.log d| + |Real.log D|) ?_
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(ν.prod (volume.restrict itau)), p.1 ∈ E' :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hE'm)
    filter_upwards [h1] with p hp
    rw [Real.norm_eq_abs]
    exact hbound p.1 hp p.2
  have hint : ∀ t ∈ E', ∫ θ in itau, Real.log ‖circleMap c r θ - t‖ =
      2 * π * Real.log ‖c - t‖ := by
    intro t ht
    have h := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (c := c) (a := (t : ℂ))
      hr.ne'
    have hct : 0 < ‖c - t‖ := hr.trans (hout t ht)
    have h1 : 1 ≤ |r⁻¹ * ‖c - t‖| := by
      rw [abs_of_pos (by positivity), inv_mul_eq_div, one_le_div hr]
      exact (hout t ht).le
    rw [Real.circleAverage_def, smul_eq_mul, Real.posLog_eq_log h1,
      Real.log_mul (inv_ne_zero hr.ne') hct.ne', Real.log_inv] at h
    have hπ : (2 * π) ≠ 0 := by positivity
    rw [itau_eq, ← intervalIntegral.integral_of_le (by positivity)]
    calc ∫ θ in 0..2 * π, Real.log ‖circleMap c r θ - t‖
        = 2 * π * ((2 * π)⁻¹ * ∫ θ in 0..2 * π, Real.log ‖circleMap c r θ - t‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hπ, one_mul]
      _ = 2 * π * Real.log ‖c - t‖ := by rw [h]; ring
  rw [setAverage_eq, itau_eq, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul,
    sub_zero]
  simp only [logPotential]
  rw [← itau_eq, ← integral_integral_swap hG]
  have : ∫ t : ℝ, (∫ θ in itau, Real.log ‖circleMap c r θ - (t : ℂ)‖) ∂ν =
      ∫ t : ℝ, 2 * π * Real.log ‖c - (t : ℂ)‖ ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hE'm] with t ht using hint t ht
  rw [this, integral_const_mul]
  have hπ : (2 * π) ≠ 0 := by positivity
  field_simp

/-- The comparison step of `lelong_interval`: `φ ≤ B` subharmonic on `ellipse R`, `φ ≤ a` on a closed
`E ⊆ [−1, 1]` and `|U − U_E| ≤ ε` on `ellipse R` give, for `1 < r ≤ R` and
`κ log r = B − a`, `φ ≤ a + κ log ρ + 2κε` on `G_r ∖ E`, by the maximum principle for
`φ − κ U_E`, subharmonic on the open set `G_r ∖ E` and at most `a + κ(log 2 + ε)` on its
frontier. -/
theorem le_of_maximum_principle {R r a B κ ε : ℝ} {φ : ℂ → ℝ} {E : Set ℝ} (hr1 : 1 < r)
    (hrR : r ≤ R) (hφ : SubharmonicOn φ (ellipse R)) (hB : ∀ z ∈ ellipse R, φ z ≤ B)
    (hE : IsClosed E) (hEI : E ⊆ Icc (-1) 1) (hφE : ∀ t ∈ E, φ t ≤ a) (hκ0 : 0 < κ)
    (hκr : κ * Real.log r = B - a)
    (hdiff : ∀ z ∈ ellipse R,
      |logPotential arcsineMeasure z - logPotential (arcsineMeasure.restrict E) z| ≤ ε)
    {z : ℂ} (hzr : joukowskiRadius z < r) (hzE : z ∉ (fun t : ℝ ↦ (t : ℂ)) '' E) :
    φ z ≤ a + κ * Real.log (joukowskiRadius z) + 2 * κ * ε := by
  set U := logPotential arcsineMeasure
  set Um := logPotential (arcsineMeasure.restrict E)
  have hU : ∀ z, U z = Real.log (joukowskiRadius z) - Real.log 2 :=
    logPotential_arcsineMeasure
  set D := {w : ℂ | joukowskiRadius w < r} ∩ ((fun t : ℝ ↦ (t : ℂ)) '' E)ᶜ with hD
  have hEimg : IsClosed ((fun t : ℝ ↦ (t : ℂ)) '' E) :=
    ((isCompact_Icc.of_isClosed_subset hE hEI).image Complex.continuous_ofReal).isClosed
  have hDopen : IsOpen D :=
    (isOpen_lt continuous_joukowskiRadius continuous_const).inter hEimg.isOpen_compl
  have hclD : closure D ⊆ ellipse r :=
    (closure_mono inter_subset_left).trans
      (closure_lt_subset_le continuous_joukowskiRadius continuous_const)
  have hrRe : ellipse r ⊆ ellipse R := fun w hw ↦ le_trans hw hrR
  have hDc : IsCompact (closure D) :=
    (isCompact_ellipse r).of_isClosed_subset isClosed_closure hclD
  have hDn : D.Nonempty := by
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1
      (isOpen_lt continuous_joukowskiRadius continuous_const) 0
      (show joukowskiRadius 0 < r by
        rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, joukowskiRadius_ofReal (by norm_num)]
        exact hr1)
    refine ⟨(ε₀ / 2 : ℝ) * Complex.I, hball ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · rintro ⟨t, -, ht⟩
      have := congrArg Complex.im ht
      simp at this
      linarith
  set v : ℂ → ℝ := fun w ↦ φ w + κ * (-Um) w with hv
  have hvc : ContinuousOn v (closure D) :=
    (hφ.cont.mono (hclD.trans hrRe)).add
      (continuousOn_const.mul
        ((continuous_logPotential_restrict hE.measurableSet).neg.continuousOn))
  have hvs : SubharmonicOn v D := by
    have h1 : SubharmonicOn φ D := hφ.mono ((subset_closure.trans hclD).trans hrRe)
    have h2 : SubharmonicOn (fun w ↦ κ * (fun w ↦ (-Um) w) w) D :=
      (((harmonicOn_logPotential_restrict hE).neg.subharmonicOn).const_mul
        hκ0.le).mono inter_subset_right
    exact h1.add h2
  obtain ⟨w, hwf, hwmax⟩ := SubharmonicOn.maximum_principle_frontier hDopen hDc hDn hvc hvs
  -- the boundary values
  have hvw : v w ≤ a + κ * (Real.log 2 + ε) := by
    rw [hDopen.frontier_eq] at hwf
    obtain ⟨hwcl, hwD⟩ := hwf
    have hwr : w ∈ ellipse r := hclD hwcl
    have hwR : w ∈ ellipse R := hrRe hwr
    have hdw := hdiff w hwR
    rw [abs_le] at hdw
    simp only [hv, Pi.neg_apply]
    by_cases hwE : w ∈ (fun t : ℝ ↦ (t : ℂ)) '' E
    · obtain ⟨t, ht, rfl⟩ := hwE
      have h1 := hφE t ht
      have h2 : U t = -Real.log 2 := by
        rw [hU, joukowskiRadius_ofReal (hEI ht), Real.log_one, zero_sub]
      nlinarith
    · have hwr' : joukowskiRadius w = r := by
        by_contra hne
        exact hwD ⟨lt_of_le_of_ne hwr hne, hwE⟩
      have h1 := hB w hwR
      have h2 : U w = Real.log r - Real.log 2 := by rw [hU, hwr']
      nlinarith
  have hzD : z ∈ D := ⟨hzr, hzE⟩
  have hvz := (hwmax z (subset_closure hzD)).trans hvw
  have hdz := hdiff z (hrRe (le_of_lt hzr))
  rw [abs_le] at hdz
  simp only [hv, Pi.neg_apply] at hvz
  have hUz := hU z
  nlinarith

/-- **Lelong's lemma on `[−1, 1]`**: let `φ_k` be subharmonic on the closed ellipse
`ellipse R`, `R > 1`, bounded above by `B` there, with `limsup φ_k(t) ≤ A` at each `t ∈ [−1, 1]`.
Then, uniformly on the ellipse, `limsup φ_k ≤ A + (B − A) h`, `h = joukowskiGreen R`.

`E_m = {t ∈ [−1, 1] : ∀ k ≥ m, φ_k(t) ≤ A + η}` are closed, increasing and cover `[−1, 1]`;
compare `φ_k`, `k ≥ m`, with `A + η + κ(U_m + log 2 + ε)` by
`SubharmonicOn.maximum_principle_frontier` on `G_r ∖ E_m`, `U_m` the potential of `μ|_{E_m}`,
`κ = (B − A − η)/log r`, `1 < r < R`; then `r → R`, `m → ∞`, `η → 0`. -/
theorem lelong_interval {R A B : ℝ} (hR : 1 < R) {φ : ℕ → ℂ → ℝ}
    (hφ : ∀ k, SubharmonicOn (φ k) (ellipse R)) (hB : ∀ k, ∀ z ∈ ellipse R, φ k z ≤ B)
    (hA : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ η > 0, ∀ᶠ k in atTop, φ k t ≤ A + η) :
    ∀ η > 0, ∀ᶠ k in atTop, ∀ z ∈ ellipse R, φ k z ≤ A + (B - A) * joukowskiGreen R z + η := by
  intro η hη
  have hlogR : 0 < Real.log R := Real.log_pos hR
  -- the trivial case
  by_cases hBA : B - A ≤ η
  · refine Eventually.of_forall fun k z hz ↦ ?_
    have h0 := joukowskiGreen_nonneg hR z
    have h1 := joukowskiGreen_le_one hR hz
    have := hB k z hz
    rcases le_total (B - A) 0 with h | h
    · nlinarith
    · nlinarith
  push Not at hBA
  set η₁ := η / 3 with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  -- the intermediate radius `r = R^s`
  set s := 1 - min (1 / 2) (η₁ / (B - A)) with hs
  have hmin0 : 0 < min (1 / 2 : ℝ) (η₁ / (B - A)) := lt_min (by norm_num) (by
    have : 0 < B - A := hη.trans hBA
    positivity)
  have hs0 : 0 < s := by have := min_le_left (1 / 2 : ℝ) (η₁ / (B - A)); linarith
  have hs1 : s < 1 := by linarith
  have hsB : (B - A) * (1 - s) ≤ η₁ := by
    have : 0 < B - A := hη.trans hBA
    have h := min_le_right (1 / 2 : ℝ) (η₁ / (B - A))
    rw [hs, sub_sub_cancel]
    calc (B - A) * min (1 / 2) (η₁ / (B - A)) ≤ (B - A) * (η₁ / (B - A)) := by gcongr
      _ = η₁ := by field_simp
  set r := R ^ s with hr
  have hr1 : 1 < r := Real.one_lt_rpow hR hs0
  have hrR : r < R := Real.rpow_lt_self_of_one_lt hR hs1
  have hlogr : Real.log r = s * Real.log R := Real.log_rpow (by linarith) s
  have hlogr0 : 0 < Real.log r := Real.log_pos hr1
  set κ := (B - A - η₁) / Real.log r with hκ
  have hκ0 : 0 < κ := div_pos (by linarith) hlogr0
  have hκr : κ * Real.log r = B - A - η₁ := by rw [hκ]; field_simp
  set ε := η₁ / (2 * κ) with hε
  have hε0 : 0 < ε := by positivity
  have hκε : 2 * κ * ε = η₁ := by rw [hε]; field_simp
  obtain ⟨δ, hδ, hδS⟩ := abs_setIntegral_log_le (ρ := R) hε0
  -- the sets `E_m`
  set Em : ℕ → Set ℝ := fun m ↦ {t ∈ Icc (-1 : ℝ) 1 | ∀ k ≥ m, φ k t ≤ A + η₁} with hEm
  have hcont : ∀ k, ContinuousOn (fun t : ℝ ↦ φ k t) (Icc (-1) 1) := fun k ↦
    (hφ k).cont.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ ofReal_mem_ellipse hR.le ht
  have hEclosed : ∀ m, IsClosed (Em m) := by
    intro m
    have : Em m = Icc (-1) 1 ∩
        ⋂ k ∈ Ici m, (Icc (-1) 1 ∩ (fun t : ℝ ↦ φ k t) ⁻¹' Iic (A + η₁)) := by
      ext t
      simp only [hEm, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_Ici, mem_preimage, mem_Iic]
      constructor
      · rintro ⟨ht, h⟩; exact ⟨ht, fun k hk ↦ ⟨ht, h k hk⟩⟩
      · rintro ⟨ht, h⟩; exact ⟨ht, fun k hk ↦ (h k hk).2⟩
    rw [this]
    exact isClosed_Icc.inter (isClosed_biInter fun k _ ↦
      (hcont k).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have hEmono : Monotone Em := fun m n hmn t ht ↦ ⟨ht.1, fun k hk ↦ ht.2 k (hmn.trans hk)⟩
  have hEcover : ∀ t ∈ Icc (-1 : ℝ) 1, ∃ m, t ∈ Em m := by
    intro t ht
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hA t ht η₁ hη₁0)
    exact ⟨m, ht, hm⟩
  -- the removed mass goes to `0`
  obtain ⟨m, hm⟩ : ∃ m, arcsineMeasure (Em m)ᶜ < ENNReal.ofReal δ := by
    have h := tendsto_measure_iInter_atTop (μ := arcsineMeasure) (s := fun m ↦ (Em m)ᶜ)
      (fun m ↦ (hEclosed m).isOpen_compl.measurableSet.nullMeasurableSet)
      (fun m n hmn ↦ compl_subset_compl.2 (hEmono hmn)) ⟨0, measure_ne_top _ _⟩
    have h0 : arcsineMeasure (⋂ m, (Em m)ᶜ) = 0 := by
      refine measure_mono_null (t := (Icc (-1 : ℝ) 1)ᶜ) (fun t ht ↦ ?_)
        (measure_eq_zero_iff_ae_notMem.2 (by
          filter_upwards [ae_arcsineMeasure_mem_Icc] with t ht using fun h ↦ h ht))
      intro htI
      obtain ⟨m, hm⟩ := hEcover t htI
      exact (mem_iInter.1 ht m) hm
    rw [h0] at h
    exact ((tendsto_order.1 h).2 _ (ENNReal.ofReal_pos.2 hδ)).exists
  set U := logPotential arcsineMeasure
  set Um := logPotential (arcsineMeasure.restrict (Em m))
  have hEmm : MeasurableSet (Em m) := (hEclosed m).measurableSet
  have hdiff : ∀ z ∈ ellipse R, |U z - Um z| ≤ ε := by
    intro z hz
    have hzR : ‖z‖ ≤ R := by simpa using ellipse_subset_closedBall R hz
    have := integral_add_compl hEmm (integrable_log_norm_sub z)
    have heq : U z - Um z = ∫ t in (Em m)ᶜ, Real.log ‖z - t‖ ∂arcsineMeasure := by
      simp only [U, Um, logPotential]; linarith
    rw [heq]
    exact (abs_integral_le_integral_abs).trans
      (hδS _ hEmm.compl hm z hzR)
  have hU : ∀ z, U z = Real.log (joukowskiRadius z) - Real.log 2 :=
    logPotential_arcsineMeasure
  refine eventually_atTop.2 ⟨m, fun k hk z hz ↦ ?_⟩
  have hρ1 := one_le_joukowskiRadius z
  have hρpos := joukowskiRadius_pos z
  have hh : joukowskiGreen R z = Real.log (joukowskiRadius z) / Real.log R := rfl
  have hL0 : 0 ≤ Real.log (joukowskiRadius z) := Real.log_nonneg hρ1
  rcases le_or_gt r (joukowskiRadius z) with hzr | hzr
  · -- outside `G_r`
    have h1 : s ≤ joukowskiGreen R z := by
      rw [hh, le_div_iff₀ hlogR, ← hlogr]
      exact Real.log_le_log (by linarith) hzr
    have := hB k z hz
    have hBA0 : 0 < B - A := hη.trans hBA
    nlinarith
  by_cases hzE : z ∈ (fun t : ℝ ↦ (t : ℂ)) '' Em m
  · -- on `E_m`
    obtain ⟨t, ht, rfl⟩ := hzE
    have := ht.2 k hk
    have h0 := joukowskiGreen_nonneg hR (t : ℂ)
    have hBA0 : 0 < B - A := hη.trans hBA
    nlinarith
  -- in `G_r ∖ E_m`: the maximum principle
  have hvz := le_of_maximum_principle hr1 hrR.le (hφ k) (hB k) (hEclosed m)
    (fun t ht ↦ ht.1) (fun t ht ↦ ht.2 k hk) hκ0 (by rw [hκr]; ring) hdiff hzr hzE
  -- `κ log ρ ≤ (B − A) log ρ / log R + η₁`
  set L := Real.log (joukowskiRadius z) with hLdef
  have hLr : L ≤ Real.log r := Real.log_le_log hρpos hzr.le
  have hBA0 : 0 < B - A := hη.trans hBA
  have hkey : κ * L ≤ (B - A) * (L / Real.log R) + η₁ := by
    have e1 : κ * L = (B - A - η₁) * L / (s * Real.log R) := by
      rw [hκ, hlogr]; ring
    rw [e1, div_le_iff₀ (by positivity)]
    have : (B - A) * (1 - s) * L ≤ η₁ * (s * Real.log R) := by
      calc (B - A) * (1 - s) * L ≤ (B - A) * (1 - s) * (s * Real.log R) := by
            rw [← hlogr]; gcongr
        _ ≤ η₁ * (s * Real.log R) := by gcongr
    have hLR : (B - A) * (L / Real.log R) * (s * Real.log R) = (B - A) * L * s := by
      field_simp
    nlinarith
  rw [hh]
  linarith

/-- The closed product of ellipses `ellipse R × ⋯ × ellipse R ⊆ ℂ^d`. -/
def polyEllipse (d : ℕ) (R : ℝ) : Set (Fin d → ℂ) :=
  univ.pi fun _ ↦ ellipse R

/-- The real points `(t₁, …, t_d)` of `ℂ^d`. -/
def realPoint {d : ℕ} (t : Fin d → ℝ) : Fin d → ℂ :=
  fun i ↦ (t i : ℂ)

/-- The majorant of `lelong_polyEllipse`: `H(z) = B − (B − A) ∏ (1 − h(zᵢ))`.  It is continuous, equal to `A` on the
real cube `[−1, 1]^d` and at most `B` on `polyEllipse d R`. -/
def lelongMajorant {d : ℕ} (R A B : ℝ) (z : Fin d → ℂ) : ℝ :=
  B - (B - A) * ∏ i, (1 - joukowskiGreen R (z i))

theorem continuous_lelongMajorant {d : ℕ} (R A B : ℝ) :
    Continuous (lelongMajorant (d := d) R A B) :=
  continuous_const.sub (continuous_const.mul (continuous_finsetProd _ fun i _ ↦
    continuous_const.sub ((continuous_joukowskiGreen R).comp (continuous_apply i))))

theorem lelongMajorant_realPoint {d : ℕ} (R A B : ℝ) {t : Fin d → ℝ}
    (ht : ∀ i, t i ∈ Icc (-1 : ℝ) 1) : lelongMajorant R A B (realPoint t) = A := by
  simp [lelongMajorant, realPoint, joukowskiGreen_ofReal R (ht _)]

/-- `lelongMajorant ≤ B` on `polyEllipse d R` when `A ≤ B`. -/
theorem lelongMajorant_le {d : ℕ} {R A B : ℝ} (hR : 1 < R) (hAB : A ≤ B) {z : Fin d → ℂ}
    (hz : z ∈ polyEllipse d R) : lelongMajorant R A B z ≤ B := by
  have : 0 ≤ ∏ i, (1 - joukowskiGreen R (z i)) := Finset.prod_nonneg fun i _ ↦
    sub_nonneg.2 (joukowskiGreen_le_one hR (hz i (mem_univ i)))
  have := mul_nonneg (sub_nonneg.2 hAB) this
  rw [lelongMajorant]
  linarith

/-- **Lelong's lemma on a product of ellipses**, iterated over the coordinates: let `φ_k` be subharmonic in each
variable separately on `polyEllipse d R` (each slice `w ↦ φ_k(z₁, …, w, …, z_d)` through a point
of `polyEllipse d R` subharmonic on `ellipse R`), bounded above by `B`, with `limsup φ_k ≤ A`
at each point of the real cube.  Then `limsup φ_k ≤ lelongMajorant R A B` pointwise on
`polyEllipse d R`.

By induction on the set `T` of complexified coordinates: at points with `zᵢ` real in `[−1, 1]`
for `i ∉ T`, `limsup φ_k ≤ B − (B − A) ∏_{i ∈ T} (1 − h(zᵢ))`; the step is `lelong_interval` in the new
coordinate, with `A` replaced by the bound for `T`.  Joint continuity is not needed. -/
theorem lelong_polyEllipse {d : ℕ} {R A B : ℝ} (hR : 1 < R) {φ : ℕ → (Fin d → ℂ) → ℝ}
    (hφ : ∀ k, ∀ z ∈ polyEllipse d R, ∀ i,
      SubharmonicOn (fun w ↦ φ k (Function.update z i w)) (ellipse R))
    (hB : ∀ k, ∀ z ∈ polyEllipse d R, φ k z ≤ B)
    (hA : ∀ t : Fin d → ℝ, (∀ i, t i ∈ Icc (-1 : ℝ) 1) →
      ∀ η > 0, ∀ᶠ k in atTop, φ k (realPoint t) ≤ A + η) :
    ∀ z ∈ polyEllipse d R, ∀ η > 0, ∀ᶠ k in atTop, φ k z ≤ lelongMajorant R A B z + η := by
  have hupd : ∀ z ∈ polyEllipse d R, ∀ j, ∀ w ∈ ellipse R,
      Function.update z j w ∈ polyEllipse d R := by
    intro z hz j w hw i _
    by_cases hij : i = j
    · subst hij; simpa using hw
    · rw [Function.update_of_ne hij]; exact hz i (mem_univ i)
  have key : ∀ T : Finset (Fin d), ∀ z ∈ polyEllipse d R,
      (∀ i ∉ T, ∃ t ∈ Icc (-1 : ℝ) 1, z i = t) → ∀ η > 0,
      ∀ᶠ k in atTop, φ k z ≤ B - (B - A) * ∏ i ∈ T, (1 - joukowskiGreen R (z i)) + η := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro z _ hreal η hη
      choose t ht hzt using fun i ↦ hreal i (Finset.notMem_empty i)
      have : z = realPoint t := funext hzt
      subst this
      filter_upwards [hA t ht η hη] with k hk
      simpa using hk
    | insert j T hj ih =>
      intro z hz hreal η hη
      set A' := B - (B - A) * ∏ i ∈ T, (1 - joukowskiGreen R (z i)) with hA'
      have hslice : ∀ k, SubharmonicOn (fun w ↦ φ k (Function.update z j w)) (ellipse R) :=
        fun k ↦ hφ k z hz j
      have hB' : ∀ k, ∀ w ∈ ellipse R, φ k (Function.update z j w) ≤ B :=
        fun k w hw ↦ hB k _ (hupd z hz j w hw)
      have hA'' : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ η > 0, ∀ᶠ k in atTop,
          φ k (Function.update z j (t : ℂ)) ≤ A' + η := by
        intro t ht η hη
        have h := ih (Function.update z j (t : ℂ))
          (hupd z hz j _ (ofReal_mem_ellipse hR.le ht)) (fun i hi ↦ ?_) η hη
        · have hprod : ∏ i ∈ T, (1 - joukowskiGreen R (Function.update z j (t : ℂ) i)) =
              ∏ i ∈ T, (1 - joukowskiGreen R (z i)) :=
            Finset.prod_congr rfl fun i hi ↦ by
              rw [Function.update_of_ne (fun h : i = j ↦ hj (h ▸ hi))]
          rwa [hprod] at h
        · by_cases hij : i = j
          · subst hij; exact ⟨t, ht, by simp⟩
          · rw [Function.update_of_ne hij]
            exact hreal i (by simp [hij, hi])
      filter_upwards [lelong_interval hR hslice hB' hA'' η hη] with k hk
      have h := hk (z j) (hz j (mem_univ _))
      rw [Function.update_eq_self] at h
      rw [Finset.prod_insert hj]
      have : A' + (B - A') * joukowskiGreen R (z j) =
          B - (B - A) * ((1 - joukowskiGreen R (z j)) *
            ∏ i ∈ T, (1 - joukowskiGreen R (z i))) := by
        rw [hA']; ring
      linarith
  intro z hz η hη
  simpa [lelongMajorant] using
    key Finset.univ z hz (fun i hi ↦ absurd (Finset.mem_univ i) hi) η hη

end ClassicalAnalysis
