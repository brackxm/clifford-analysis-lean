/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Subharmonic.ArcsineMeasure
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Potentials of restrictions of the arcsine measure

For [BP84, Theorem 2.4], through Lelong's lemma (`Subharmonic/Lelong.lean`): the logarithmic
kernel is uniformly integrable against
the arcsine measure `μ`, uniformly in the pole on bounded sets (`abs_setIntegral_log_le`): for
`‖z‖ ≤ ρ` and `μ(S) < δ`, `∫_S |log |z − t|| dμ(t) ≤ ε`.  With `x = Re z`,
`|log |z − t|| ≤ log(ρ + 1) + log⁻ |x − t|` on `[−1, 1]`, and Young's inequality
`ab ≤ a^{3/2} + b³` bounds `log⁻ |x − t| · π ρ_μ(t)` by `(1 − t²)^{−3/4} + (log⁻ |x − t|)³`, an
integrable function plus a translate of one; the density `ρ_μ ≥ 1/π` turns `μ(S)` small into
`|S|` small.  It replaces Hölder's inequality with the density in `L^{3/2}`.

As a consequence the potential of the restriction of `μ` to any measurable `E` is continuous on `ℂ`
(`continuous_logPotential_restrict`): the truncations `log max(|z − t|, e^{−N})` give continuous
potentials, which converge to it locally uniformly.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace ClassicalAnalysis

/-- `log⁻ |u| = max 0 (−log |u|)`. -/
def logNeg (u : ℝ) : ℝ := max 0 (-Real.log |u|)

theorem logNeg_nonneg (u : ℝ) : 0 ≤ logNeg u := le_max_left _ _

@[fun_prop]
theorem measurable_logNeg : Measurable logNeg := by
  unfold logNeg; fun_prop

/-- Young's inequality `ab ≤ a^{3/2} + b³`. -/
theorem mul_le_rpow_three_halves_add_pow_three {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ a ^ (3 / 2 : ℝ) + b ^ 3 := by
  have e : a * √a = a ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' ha (by norm_num)]; norm_num
  have h0 : 0 ≤ a ^ (3 / 2 : ℝ) := Real.rpow_nonneg ha _
  rcases le_total b (√a) with h | h
  · have := mul_le_mul_of_nonneg_left h ha
    nlinarith [pow_nonneg hb 3]
  · have hsq := Real.sq_sqrt ha
    have : a ≤ b ^ 2 := by nlinarith [Real.sqrt_nonneg a]
    nlinarith [mul_le_mul_of_nonneg_right this hb]

/-- The dominating function `(1 − t)^{−3/4} + (1 + t)^{−3/4}` of `(π ρ_μ)^{3/2}`. -/
def densityMajorant (t : ℝ) : ℝ := (1 - t) ^ (-3 / 4 : ℝ) + (1 + t) ^ (-3 / 4 : ℝ)

@[fun_prop]
theorem measurable_densityMajorant : Measurable densityMajorant := by
  unfold densityMajorant; fun_prop

theorem densityMajorant_nonneg {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : 0 ≤ densityMajorant t :=
  add_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _) (Real.rpow_nonneg (by linarith [ht.1]) _)

theorem rpow_density_le {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (π * arcsineDensity t) ^ (3 / 2 : ℝ) ≤ densityMajorant t := by
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : 0 < 1 + t := by linarith [ht.1]
  have hq : 0 < 1 - t ^ 2 := by nlinarith
  have e : (π * arcsineDensity t) ^ (3 / 2 : ℝ) = (1 - t ^ 2) ^ (-3 / 4 : ℝ) := by
    have hπ := Real.pi_pos.ne'
    rw [arcsineDensity, mul_one_div, div_mul_cancel_left₀ hπ, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hq.le, ← Real.rpow_mul hq.le]
    norm_num
  rw [e, densityMajorant]
  rcases le_total 0 t with h | h
  · have : (1 - t ^ 2) ^ (-3 / 4 : ℝ) ≤ (1 - t) ^ (-3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos h1 (by nlinarith) (by norm_num)
    linarith [Real.rpow_nonneg h2.le (-3 / 4 : ℝ)]
  · have : (1 - t ^ 2) ^ (-3 / 4 : ℝ) ≤ (1 + t) ^ (-3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos h2 (by nlinarith) (by norm_num)
    linarith [Real.rpow_nonneg h1.le (-3 / 4 : ℝ)]

theorem integrableOn_densityMajorant : IntegrableOn densityMajorant (Icc (-1) 1) := by
  have hr : (-1 : ℝ) < -3 / 4 := by norm_num
  have i1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-3 / 4 : ℝ)) volume (-1) 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' hr (a := 2) (b := 0)).comp_sub_left 1
    norm_num at this ⊢
    exact this
  have i2 : IntervalIntegrable (fun t : ℝ ↦ (1 + t) ^ (-3 / 4 : ℝ)) volume (-1) 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := 2)).comp_add_left 1
    norm_num at this ⊢
    exact this
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).1 (i1.add i2)

/-- `log⁻ |u| ≤ 4 |u|^{−1/4}`, from `log y ≤ 4 y^{1/4}`. -/
theorem logNeg_le (u : ℝ) : logNeg u ≤ 4 * |u| ^ (-1 / 4 : ℝ) := by
  have h0 : 0 ≤ 4 * |u| ^ (-1 / 4 : ℝ) := by positivity
  refine max_le h0 ?_
  have := Real.log_le_rpow_div (inv_nonneg.2 (abs_nonneg u)) (ε := 1 / 4) (by norm_num)
  rw [Real.log_inv, Real.inv_rpow (abs_nonneg u), ← Real.rpow_neg (abs_nonneg u)] at this
  linarith

theorem logNeg_eq_zero {u : ℝ} (hu : 1 ≤ |u|) : logNeg u = 0 :=
  max_eq_left (by linarith [Real.log_nonneg hu])

theorem logNeg_pow_three_le (u : ℝ) : logNeg u ^ 3 ≤ 64 * |u| ^ (-3 / 4 : ℝ) := by
  have h := pow_le_pow_left₀ (logNeg_nonneg u) (logNeg_le u) 3
  rw [mul_pow, ← Real.rpow_natCast (|u| ^ (-1 / 4 : ℝ)), ← Real.rpow_mul (abs_nonneg u)] at h
  norm_num at h ⊢
  exact h

theorem integrableOn_abs_rpow : IntegrableOn (fun u : ℝ ↦ |u| ^ (-3 / 4 : ℝ)) (Icc (-1) 1) := by
  have hr : (-1 : ℝ) < -3 / 4 := by norm_num
  have i1 : IntegrableOn (fun u : ℝ ↦ |u| ^ (-3 / 4 : ℝ)) (Icc 0 1) := by
    have := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := 1))
    refine this.congr_fun (fun u hu ↦ ?_) measurableSet_Icc
    simp [abs_of_nonneg hu.1]
  have i2 : IntegrableOn (fun u : ℝ ↦ |u| ^ (-3 / 4 : ℝ)) (Icc (-1) 0) := by
    have := (intervalIntegral.intervalIntegrable_rpow' hr (a := 1) (b := 0)).comp_sub_left 0
    have := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) - 1 ≤ 0 - 0)).1
      this
    norm_num at this
    refine this.congr_fun (fun u hu ↦ ?_) measurableSet_Icc
    simp [abs_of_nonpos hu.2, neg_div]
  have := i2.union i1
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this

/-- `(log⁻ |u|)³` has finite integral over `ℝ`. -/
theorem lintegral_logNeg_pow_three_lt_top :
    ∫⁻ u, ENNReal.ofReal (logNeg u ^ 3) < ∞ := by
  have hint : IntegrableOn (fun u ↦ logNeg u ^ 3) (Icc (-1) 1) := by
    refine Integrable.mono' (integrableOn_abs_rpow.const_mul 64)
      (measurable_logNeg.pow_const 3).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (logNeg_nonneg u) 3)]
    exact logNeg_pow_three_le u
  have hsupp : ∫⁻ u, ENNReal.ofReal (logNeg u ^ 3) =
      ∫⁻ u in Icc (-1) 1, ENNReal.ofReal (logNeg u ^ 3) := by
    refine (setLIntegral_eq_of_support_subset fun u hu ↦ ?_).symm
    by_contra h
    have : 1 ≤ |u| := by
      simp only [mem_Icc, not_and_or, not_le] at h
      rcases h with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [logNeg_eq_zero this] at hu
  rw [hsupp]
  exact hint.lintegral_lt_top

/-- On `[−1, 1]`, `|log ‖z − t‖| ≤ log(ρ + 1) + log⁻ |Re z − t|` for `‖z‖ ≤ ρ`, `t ≠ Re z`. -/
theorem abs_log_norm_sub_le {z : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (htx : t ≠ z.re) : |Real.log ‖z - t‖| ≤ Real.log (ρ + 1) + logNeg (z.re - t) := by
  have hρ : 0 ≤ ρ := (norm_nonneg z).trans hz
  have hC : 0 ≤ Real.log (ρ + 1) := Real.log_nonneg (by linarith)
  have hL := logNeg_nonneg (z.re - t)
  have hre : |z.re - t| ≤ ‖z - t‖ := by
    simpa using Complex.abs_re_le_norm (z - t)
  have hx : 0 < |z.re - t| := abs_pos.2 (sub_ne_zero.2 htx.symm)
  have ha : 0 < ‖z - t‖ := hx.trans_le hre
  rcases le_total 1 ‖z - t‖ with h | h
  · have hle : ‖z - t‖ ≤ ρ + 1 := by
      refine (norm_sub_le _ _).trans ?_
      have : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨ht.1, ht.2⟩
      linarith
    rw [abs_of_nonneg (Real.log_nonneg h)]
    linarith [Real.log_le_log ha hle]
  · rw [abs_of_nonpos (Real.log_nonpos ha.le h)]
    have : Real.log |z.re - t| ≤ Real.log ‖z - t‖ := Real.log_le_log hx hre
    have : -Real.log |z.re - t| ≤ logNeg (z.re - t) := le_max_right _ _
    linarith

/-- The pointwise bound behind `abs_setIntegral_log_le`. -/
theorem density_mul_abs_log_le {z : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) (htx : t ≠ z.re) :
    arcsineDensity t * |Real.log ‖z - t‖| ≤
      Real.log (ρ + 1) * arcsineDensity t + densityMajorant t / π +
        logNeg (z.re - t) ^ 3 / π := by
  have hg := arcsineDensity_nonneg t
  have h1 := abs_log_norm_sub_le hz (Ioo_subset_Icc_self ht) htx
  have hY := mul_le_rpow_three_halves_add_pow_three (mul_nonneg Real.pi_pos.le hg)
    (logNeg_nonneg (z.re - t))
  have hD := rpow_density_le ht
  have hπ := Real.pi_pos
  have : arcsineDensity t * logNeg (z.re - t) ≤
      densityMajorant t / π + logNeg (z.re - t) ^ 3 / π := by
    rw [← add_div, le_div_iff₀ hπ]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hg]

theorem setLIntegral_arcsineMeasure {S : Set ℝ} (hS : MeasurableSet S) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ t in S, F t ∂arcsineMeasure =
      ∫⁻ t in S ∩ Icc (-1) 1, ENNReal.ofReal (arcsineDensity t) * F t := by
  rw [arcsineMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul _
    (by fun_prop) hF hS, Measure.restrict_restrict hS]
  rfl

theorem arcsineMeasure_apply {S : Set ℝ} (hS : MeasurableSet S) :
    arcsineMeasure S = ∫⁻ t in S ∩ Icc (-1) 1, ENNReal.ofReal (arcsineDensity t) := by
  rw [arcsineMeasure_def, withDensity_apply _ hS, Measure.restrict_restrict hS]

/-- `ρ_μ ≥ 1/π`, so Lebesgue measure on `[−1, 1]` is at most `π μ`. -/
theorem volume_inter_Icc_le {S : Set ℝ} (hS : MeasurableSet S) :
    volume (S ∩ Icc (-1) 1) ≤ ENNReal.ofReal π * arcsineMeasure S := by
  rw [arcsineMeasure_apply hS]
  have : ENNReal.ofReal (1 / π) * volume (S ∩ Icc (-1) 1) ≤
      ∫⁻ t in S ∩ Icc (-1) 1, ENNReal.ofReal (arcsineDensity t) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono_ae (by fun_prop) ?_
    have hnull : volume ({-1, 1} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with t ht hts
    refine ENNReal.ofReal_le_ofReal ?_
    have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_ne hts.2.1 (by
      rintro rfl; simp at ht), lt_of_le_of_ne hts.2.2 (by rintro rfl; simp at ht)⟩
    have hq : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
    have hs : √(1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
    rw [arcsineDensity]
    gcongr
    exact mul_le_of_le_one_right Real.pi_pos.le hs
  calc volume (S ∩ Icc (-1) 1)
      = ENNReal.ofReal π * (ENNReal.ofReal (1 / π) * volume (S ∩ Icc (-1) 1)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le, mul_one_div_cancel
          Real.pi_pos.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by gcongr

/-- The bound behind `abs_setIntegral_log_le`, as a Lebesgue integral. -/
theorem lintegral_abs_log_le {z : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫⁻ t in S, ENNReal.ofReal |Real.log ‖z - t‖| ∂arcsineMeasure ≤
      ENNReal.ofReal (Real.log (ρ + 1)) * arcsineMeasure S +
        (∫⁻ t in S ∩ Icc (-1) 1, ENNReal.ofReal (densityMajorant t / π)) +
        ∫⁻ u in (fun t ↦ z.re - t) ⁻¹' (S ∩ Icc (-1) 1),
          ENNReal.ofReal (logNeg u ^ 3 / π) := by
  have hρ : 0 ≤ ρ := (norm_nonneg z).trans hz
  have hC : 0 ≤ Real.log (ρ + 1) := Real.log_nonneg (by linarith)
  have hSI : MeasurableSet (S ∩ Icc (-1) 1) := hS.inter measurableSet_Icc
  rw [setLIntegral_arcsineMeasure hS (Measurable.ennreal_ofReal (by fun_prop))]
  -- translate the last integral
  have hmp := Measure.measurePreserving_sub_left volume z.re
  have htr : ∫⁻ u in (fun t ↦ z.re - t) ⁻¹' (S ∩ Icc (-1) 1),
      ENNReal.ofReal (logNeg u ^ 3 / π) =
      ∫⁻ t in S ∩ Icc (-1) 1, ENNReal.ofReal (logNeg (z.re - t) ^ 3 / π) := by
    rw [← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft z.re).measurableEmbedding]
    congr 2
    ext t; simp
  rw [htr]
  calc _ ≤ ∫⁻ t in S ∩ Icc (-1) 1, (ENNReal.ofReal (Real.log (ρ + 1)) *
          ENNReal.ofReal (arcsineDensity t) + ENNReal.ofReal (densityMajorant t / π) +
          ENNReal.ofReal (logNeg (z.re - t) ^ 3 / π)) := ?_
    _ = _ := by
      rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
        lintegral_const_mul _ (by fun_prop), arcsineMeasure_apply hS]
  have hnull : volume ({-1, 1, z.re} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull),
    ae_restrict_mem hSI] with t ht hts
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_ne hts.2.1 (Ne.symm ht.1),
    lt_of_le_of_ne hts.2.2 ht.2.1⟩
  have hb := density_mul_abs_log_le hz ht' ht.2.2
  have hg := arcsineDensity_nonneg t
  rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul hg, ← ENNReal.ofReal_add
    (mul_nonneg hC hg) (div_nonneg (densityMajorant_nonneg hts.2) Real.pi_pos.le),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hC hg)
      (div_nonneg (densityMajorant_nonneg hts.2) Real.pi_pos.le))
      (div_nonneg (pow_nonneg (logNeg_nonneg _) 3)
      Real.pi_pos.le)]
  exact ENNReal.ofReal_le_ofReal hb

theorem lintegral_densityMajorant_lt_top :
    ∫⁻ t in Icc (-1) 1, ENNReal.ofReal (densityMajorant t / π) < ∞ :=
  (integrableOn_densityMajorant.div_const π).lintegral_lt_top

theorem lintegral_logNeg_pow_three_div_lt_top :
    ∫⁻ u, ENNReal.ofReal (logNeg u ^ 3 / π) < ∞ := by
  have : (fun u ↦ ENNReal.ofReal (logNeg u ^ 3 / π)) =
      fun u ↦ ENNReal.ofReal (π⁻¹) * ENNReal.ofReal (logNeg u ^ 3) := by
    ext u
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le), div_eq_inv_mul]
  rw [this, lintegral_const_mul _ (by fun_prop)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top lintegral_logNeg_pow_three_lt_top

/-- The logarithmic kernel is integrable against the arcsine measure. -/
theorem integrable_log_norm_sub (z : ℂ) :
    Integrable (fun t : ℝ ↦ Real.log ‖z - t‖) arcsineMeasure := by
  refine ⟨(Measurable.log (by fun_prop)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  have h := lintegral_abs_log_le (le_refl ‖z‖) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  refine h.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top (measure_lt_top _ _), ?_⟩, ?_⟩)
  · exact (lintegral_mono_set inter_subset_right).trans_lt
      lintegral_densityMajorant_lt_top
  · exact (setLIntegral_le_lintegral _ _).trans_lt lintegral_logNeg_pow_three_div_lt_top

/-- **Uniform smallness of the removed potential**: the potentials of the restrictions converge uniformly on bounded sets as the
removed mass goes to `0`: `∫_S |log |z − t|| dμ(t) ≤ ε` for `μ(S) < δ` and `‖z‖ ≤ ρ`. -/
theorem abs_setIntegral_log_le {ρ ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ S : Set ℝ, MeasurableSet S → arcsineMeasure S < ENNReal.ofReal δ →
      ∀ z : ℂ, ‖z‖ ≤ ρ → ∫ t in S, |Real.log ‖z - t‖| ∂arcsineMeasure ≤ ε := by
  set C := Real.log (max ρ 0 + 1)
  have hC : 0 ≤ C := Real.log_nonneg (by linarith [le_max_right ρ 0])
  have he : ENNReal.ofReal (ε / 3) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; positivity
  obtain ⟨δG, hδG, hG⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (μ := volume.restrict (Icc (-1) 1)) (f := fun t ↦ ENNReal.ofReal (densityMajorant t / π))
    lintegral_densityMajorant_lt_top.ne he
  obtain ⟨δK, hδK, hK⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (μ := volume) (f := fun u ↦ ENNReal.ofReal (logNeg u ^ 3 / π))
    lintegral_logNeg_pow_three_div_lt_top.ne he
  obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_min hδG hδK)
  have hr0' : 0 < r := ENNReal.ofReal_pos.1 hr0
  refine ⟨min (r / π) (ε / (3 * (C + 1))), lt_min (div_pos hr0' Real.pi_pos)
    (div_pos hε (by linarith)),
    fun S hS hμS z hz ↦ ?_⟩
  have hz' : ‖z‖ ≤ max ρ 0 := hz.trans (le_max_left _ _)
  have hSI : MeasurableSet (S ∩ Icc (-1) 1) := hS.inter measurableSet_Icc
  -- the Lebesgue measure of `S ∩ [−1, 1]` is small
  have hvol : volume (S ∩ Icc (-1) 1) < ENNReal.ofReal r := by
    refine (volume_inter_Icc_le hS).trans_lt ?_
    calc ENNReal.ofReal π * arcsineMeasure S
        < ENNReal.ofReal π * ENNReal.ofReal (r / π) := by
          refine ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
            ENNReal.ofReal_ne_top ?_
          exact hμS.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
      _ = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_mul Real.pi_pos.le, mul_div_cancel₀ _ Real.pi_pos.ne']
  have h1 : ENNReal.ofReal C * arcsineMeasure S ≤ ENNReal.ofReal (ε / 3) := by
    calc ENNReal.ofReal C * arcsineMeasure S
        ≤ ENNReal.ofReal C * ENNReal.ofReal (ε / (3 * (C + 1))) := by
          gcongr
          exact hμS.le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
      _ = ENNReal.ofReal (C * (ε / (3 * (C + 1)))) := (ENNReal.ofReal_mul hC).symm
      _ ≤ ENNReal.ofReal (ε / 3) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have h2 : ∫⁻ t in S ∩ Icc (-1) 1, ENNReal.ofReal (densityMajorant t / π) <
      ENNReal.ofReal (ε / 3) := by
    have := hG S (by
      rw [Measure.restrict_apply hS]
      exact hvol.trans (hr.trans_le (min_le_left _ _)))
    rwa [Measure.restrict_restrict hS] at this
  have h3 : ∫⁻ u in (fun t ↦ z.re - t) ⁻¹' (S ∩ Icc (-1) 1),
      ENNReal.ofReal (logNeg u ^ 3 / π) < ENNReal.ofReal (ε / 3) := by
    refine hK _ ?_
    rw [(Measure.measurePreserving_sub_left volume z.re).measure_preimage hSI.nullMeasurableSet]
    exact hvol.trans (hr.trans_le (min_le_right _ _))
  have htot : ∫⁻ t in S, ENNReal.ofReal |Real.log ‖z - t‖| ∂arcsineMeasure ≤
      ENNReal.ofReal ε := by
    refine (lintegral_abs_log_le hz' hS).trans ?_
    calc _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := by
          gcongr
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t ↦ abs_nonneg _)
    ((continuous_abs.measurable.comp (Measurable.log (by fun_prop))).aestronglyMeasurable)]
  exact ENNReal.toReal_le_of_le_ofReal hε.le htot

theorem arcsineMeasure_singleton (x : ℝ) : arcsineMeasure {x} = 0 := by
  rw [arcsineMeasure_def]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null inter_subset_left (Real.volume_singleton)

theorem lintegral_arcsineDensity_Icc :
    ∫⁻ t in Icc (-1) 1, ENNReal.ofReal (arcsineDensity t) = 1 := by
  rw [← univ_inter (Icc (-1 : ℝ) 1), ← arcsineMeasure_apply MeasurableSet.univ, measure_univ]

/-- `|log max(a, e^{−N})| ≤ N + log(a + 1)`. -/
theorem abs_log_max_exp_le {a N : ℝ} (ha : 0 ≤ a) (hN : 0 ≤ N) :
    |Real.log (max a (Real.exp (-N)))| ≤ N + Real.log (a + 1) := by
  have hm : 0 < max a (Real.exp (-N)) := lt_max_of_lt_right (Real.exp_pos _)
  have hl : 0 ≤ Real.log (a + 1) := Real.log_nonneg (by linarith)
  rcases le_total (max a (Real.exp (-N))) 1 with h | h
  · rw [abs_of_nonpos (Real.log_nonpos hm.le h)]
    have : Real.log (Real.exp (-N)) ≤ Real.log (max a (Real.exp (-N))) :=
      Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
    rw [Real.log_exp] at this
    linarith
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have : max a (Real.exp (-N)) ≤ a + 1 :=
      max_le (by linarith) ((Real.exp_le_one_iff.2 (by linarith)).trans (by linarith))
    linarith [Real.log_le_log hm this]

/-- `|log max(a, e^{−N})| ≤ |log a| + N`. -/
theorem abs_log_max_exp_le_abs_log_add {a N : ℝ} (hN : 0 ≤ N) :
    |Real.log (max a (Real.exp (-N)))| ≤ |Real.log a| + N := by
  rcases le_total (Real.exp (-N)) a with h | h
  · rw [max_eq_left h]; linarith
  · rw [max_eq_right h, Real.log_exp, abs_neg, abs_of_nonneg hN]
    linarith [abs_nonneg (Real.log a)]

/-- The truncation error `|log a − log max(a, e^{−N})|` vanishes for `a ≥ e^{−N}` and is at most
`|log a|` otherwise. -/
theorem abs_log_sub_log_max_exp_le {a N : ℝ} (ha : 0 < a) (hN : 0 ≤ N) :
    |Real.log a - Real.log (max a (Real.exp (-N)))| ≤
      if a < Real.exp (-N) then |Real.log a| else 0 := by
  split_ifs with h
  · rw [max_eq_right h.le, Real.log_exp]
    have : Real.log a < -N := by
      rw [← Real.log_exp (-N)]; exact Real.log_lt_log ha h
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith
  · rw [max_eq_left (not_lt.1 h), sub_self, abs_zero]

/-- **Continuity of the restricted potentials**: the potential of the arcsine measure restricted to a measurable `E` is continuous
on `ℂ`: the truncated potentials `∫ log max(|z − t|, e^{−N}) dμ_E(t)` are continuous by dominated
convergence and converge to it locally uniformly, by `abs_setIntegral_log_le` on the intervals
`|t − Re z| < e^{−N}`, whose `μ`-measure is small uniformly in `z`. -/
theorem continuous_logPotential_restrict {E : Set ℝ} (hE : MeasurableSet E) :
    Continuous (logPotential (arcsineMeasure.restrict E)) := by
  set ν := arcsineMeasure.restrict E with hν
  set F : ℕ → ℂ → ℝ := fun N z ↦ ∫ t, Real.log (max ‖z - t‖ (Real.exp (-N))) ∂ν with hF
  have hmeasF : ∀ (N : ℕ) (z : ℂ),
      Measurable fun t : ℝ ↦ Real.log (max ‖z - t‖ (Real.exp (-N))) :=
    fun N z ↦ Measurable.log (by fun_prop)
  have hFc : ∀ (N : ℕ) (z₀ : ℂ), ContinuousAt (F N) z₀ := by
    intro N z₀
    refine continuousAt_of_dominated (bound := fun _ ↦ (N : ℝ) + Real.log (‖z₀‖ + 3))
      (Eventually.of_forall fun z ↦ (hmeasF N z).aestronglyMeasurable) ?_
      (integrable_const _) (Eventually.of_forall fun t ↦ ?_)
    · filter_upwards [ball_mem_nhds z₀ one_pos] with z hz
      filter_upwards [ae_restrict_of_ae ae_arcsineMeasure_mem_Icc] with t ht
      rw [Real.norm_eq_abs]
      refine (abs_log_max_exp_le (norm_nonneg _) (Nat.cast_nonneg N)).trans ?_
      have hzt : ‖z - t‖ ≤ ‖z₀‖ + 2 := by
        have h1 : ‖z‖ ≤ ‖z₀‖ + 1 := by
          have := norm_le_norm_add_norm_sub' z z₀
          rw [mem_ball, dist_eq_norm] at hz
          linarith
        have h2 : ‖(t : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨ht.1, ht.2⟩
        linarith [norm_sub_le z (t : ℂ)]
      have := Real.log_le_log (by positivity) (by linarith : ‖z - t‖ + 1 ≤ ‖z₀‖ + 3)
      linarith
    · exact ContinuousAt.log (by fun_prop) (lt_max_of_lt_right (Real.exp_pos _)).ne'
  refine continuous_iff_continuousAt.2 fun z₀ ↦
    continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu ↦ ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨δ, hδ, hδS⟩ := abs_setIntegral_log_le (ρ := ‖z₀‖ + 1) (half_pos hε)
  obtain ⟨η, hη, hηS⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (μ := volume.restrict (Icc (-1) 1)) (f := fun t ↦ ENNReal.ofReal (arcsineDensity t))
    (by rw [lintegral_arcsineDensity_Icc]; exact ENNReal.one_ne_top)
    (ε := ENNReal.ofReal δ) (by rw [ENNReal.ofReal_ne_zero_iff]; exact hδ)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ENNReal.ofReal (2 * Real.exp (-N)) < η := by
    have h : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (2 * Real.exp (-N))) atTop (𝓝 0) := by
      have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul 2)
      rw [mul_zero] at this
      simpa using ENNReal.tendsto_ofReal this
    exact ((tendsto_order.1 h).2 η hη).exists
  refine ⟨ball z₀ 1, ball_mem_nhds _ one_pos, F N, hFc N z₀, fun y hy ↦ hεu ?_⟩
  have hy' : ‖y‖ ≤ ‖z₀‖ + 1 := by
    have := norm_le_norm_add_norm_sub' y z₀
    rw [mem_ball, dist_eq_norm] at hy
    linarith
  set T := Ioo (y.re - Real.exp (-N)) (y.re + Real.exp (-N)) with hT
  have hTm : MeasurableSet T := measurableSet_Ioo
  have hμT : arcsineMeasure (T ∩ E) < ENNReal.ofReal δ := by
    refine (measure_mono inter_subset_left).trans_lt ?_
    rw [arcsineMeasure_apply hTm, ← Measure.restrict_restrict hTm]
    refine hηS T ?_
    refine (Measure.restrict_apply_le _ _).trans_lt ?_
    rw [Real.volume_Ioo]
    convert hN using 2
    ring
  have hfi : Integrable (fun t : ℝ ↦ Real.log ‖y - t‖) ν := (integrable_log_norm_sub y).restrict
  have hgi : Integrable (fun t : ℝ ↦ Real.log (max ‖y - t‖ (Real.exp (-N)))) ν := by
    refine Integrable.mono' (hfi.abs.add (integrable_const (N : ℝ)))
      (hmeasF N y).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_log_max_exp_le_abs_log_add (Nat.cast_nonneg N)
  have hnull : ∀ᵐ t ∂ν, t ≠ y.re := by
    refine ae_restrict_of_ae ?_
    have := measure_eq_zero_iff_ae_notMem.1 (arcsineMeasure_singleton y.re)
    filter_upwards [this] with t ht using ht
  rw [Real.dist_eq]
  calc |logPotential ν y - F N y|
      = |∫ t, (Real.log ‖y - t‖ - Real.log (max ‖y - t‖ (Real.exp (-N)))) ∂ν| := by
        rw [integral_sub hfi hgi]; rfl
    _ ≤ ∫ t, |Real.log ‖y - t‖ - Real.log (max ‖y - t‖ (Real.exp (-N)))| ∂ν :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t, T.indicator (fun t ↦ |Real.log ‖y - t‖|) t ∂ν := by
        refine integral_mono_ae (hfi.sub hgi).abs (hfi.abs.indicator hTm) ?_
        filter_upwards [hnull] with t ht
        have hre : |y.re - t| ≤ ‖y - t‖ := by simpa using Complex.abs_re_le_norm (y - t)
        have hpos : 0 < ‖y - t‖ :=
          (abs_pos.2 (sub_ne_zero.2 (Ne.symm ht))).trans_le hre
        refine (abs_log_sub_log_max_exp_le hpos (Nat.cast_nonneg N)).trans ?_
        split_ifs with h
        · have hmem : t ∈ T := by
            have := hre.trans_lt h
            rw [abs_lt] at this
            exact ⟨by linarith, by linarith⟩
          rw [indicator_of_mem hmem]
        · exact indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
    _ = ∫ t in T ∩ E, |Real.log ‖y - t‖| ∂arcsineMeasure := by
        rw [integral_indicator hTm, hν, Measure.restrict_restrict hTm]
    _ ≤ ε / 2 := hδS _ (hTm.inter hE) hμT y hy'
    _ < ε := half_lt_self hε

end ClassicalAnalysis
