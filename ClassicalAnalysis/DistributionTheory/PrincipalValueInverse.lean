/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The principal value `Pv 1/x` on the real line

[BDS04, §6.2]: `⟨Pv 1/x, φ⟩ = lim_{ε→0⁺} (∫_{−∞}^{−ε} + ∫_ε^{+∞}) φ(x)/x dx =
∫_{−∞}^{+∞} (φ(x) − φ(0))/x dx`. The last integral converges only as `lim_{R→∞} ∫_{−R}^{R}`
(its integrand is `−φ(0)/x` beyond the support), and both limits are
`∫₀^∞ (φ(x) − φ(−x))/x dx` (`tendsto_principalValue_inv`), for `φ` real, smooth with compact
support.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ClassicalAnalysis

variable {φ : ℝ → ℝ}

/-- **`Pv 1/x`** [BDS04, §6.2]: `(∫_{−∞}^{−ε} + ∫_ε^∞) φ(x)/x dx → ∫₀^∞ (φ(x) − φ(−x))/x dx` as
`ε → 0⁺`, and `∫_{−R}^{R} (φ(x) − φ(0))/x dx` tends to the same as `R → ∞`. -/
theorem tendsto_principalValue_inv (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => (∫ x in Iic (-ε), φ x / x) + ∫ x in Ioi ε, φ x / x) (𝓝[>] 0)
        (𝓝 (∫ x in Ioi 0, (φ x - φ (-x)) / x)) ∧
      Tendsto (fun R : ℝ => ∫ x in -R..R, (φ x - φ 0) / x) atTop
        (𝓝 (∫ x in Ioi 0, (φ x - φ (-x)) / x)) := by
  obtain ⟨K, hK⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by simp)
  have hlip : ∀ x y, |φ x - φ y| ≤ K * |x - y| := fun x y => by
    have := hK.dist_le_mul x y
    rwa [Real.dist_eq, Real.dist_eq] at this
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hzero : ∀ x, R₀ < |x| → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hR₀ h
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      linarith
  set ψ : ℝ → ℝ := fun x => (φ x - φ (-x)) / x with hψ
  have hψb : ∀ x, 0 < x → |ψ x| ≤ 2 * K := fun x hx => by
    have := hlip x (-x)
    rw [hψ, abs_div, abs_of_pos hx, div_le_iff₀ hx]
    rw [show x - -x = 2 * x by ring, abs_of_pos (by linarith : 0 < 2 * x)] at this
    linarith
  have hψc : ContinuousOn ψ (Ioi 0) := fun x hx =>
    ((hφ.continuous.sub (hφ.continuous.comp continuous_neg)).continuousAt.div
      continuousAt_id (ne_of_gt hx)).continuousWithinAt
  set R := max R₀ 1 with hR
  have hR1 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hψz : ∀ x, R < x → ψ x = 0 := fun x hx => by
    have h1 : R₀ < |x| := by rw [abs_of_pos (by linarith)]; exact (le_max_left _ _).trans_lt hx
    have h2 : R₀ < |-x| := by rw [abs_neg]; exact h1
    simp [hψ, hzero x h1, hzero (-x) h2]
  -- `ψ` is integrable on `(0, ∞)`
  have hψi : IntegrableOn ψ (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hR1.le]
    refine IntegrableOn.union ?_ (integrableOn_zero.congr_fun (fun x hx => (hψz x hx).symm)
      measurableSet_Ioi)
    have hψm : Measurable ψ := (hφ.continuous.measurable.sub
      (hφ.continuous.comp continuous_neg).measurable).div measurable_id
    refine Measure.integrableOn_of_bounded (M := 2 * K) (by simp) hψm.aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs]; exact hψb x hx.1)
  set L := ∫ x in Ioi 0, ψ x
  -- `∫_ε^∞ ψ → L`
  have hprim : Tendsto (fun ε : ℝ => ∫ x in Ioi ε, ψ x) (𝓝[>] 0) (𝓝 L) := by
    have hsmall : Tendsto (fun ε : ℝ => ∫ x in (0 : ℝ)..ε, ψ x) (𝓝[>] 0) (𝓝 0) := by
      have hlim : Tendsto (fun ε : ℝ => 2 * K * |ε - 0|) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_const.mul ((continuous_id.sub continuous_const).abs)).tendsto' (0 : ℝ) 0
          (by simp)).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [uIoc_of_le hε.le] at hx
      rw [Real.norm_eq_abs]; exact hψb x hx.1
    have := (tendsto_const_nhds (x := L)).sub hsmall
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [intervalIntegral.integral_of_le hε.le, sub_eq_iff_eq_add', ← setIntegral_union
      Ioc_disjoint_Ioi_same measurableSet_Ioi (hψi.mono_set Ioc_subset_Ioi_self)
      (hψi.mono_set (Ioi_subset_Ioi hε.le)), Ioc_union_Ioi_eq_Ioi hε.le]
  refine ⟨hprim.congr' ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hi : ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g →
        IntegrableOn (fun x => g x / x) (Ioi ε) := fun g hg hgc => by
      refine ((hg.integrable_of_hasCompactSupport hgc).integrableOn.div_const ε).abs.mono'
        ((hg.continuousOn.div continuousOn_id fun x hx => (hε.trans hx).ne').aestronglyMeasurable
          measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2
            (Eventually.of_forall fun x (hx : ε < x) => ?_))
      rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos (hε.trans hx), abs_of_pos hε]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hε hx.le
    have hneg : ∫ x in Iic (-ε), φ x / x = ∫ x in Ioi ε, -(φ (-x) / x) := by
      rw [← integral_comp_neg_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [div_neg]
    have h1 : IntegrableOn (fun x => -(φ (-x) / x)) (Ioi ε) :=
      (hi (fun x => φ (-x)) (hφ.continuous.comp continuous_neg)
        (hc.comp_homeomorph (Homeomorph.neg ℝ))).neg
    rw [hneg, ← integral_add h1 (hi _ hφ.continuous hc)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [hψ]
    ring
  · -- `∫_{−R}^{R} (φ − φ(0))/x = ∫₀^R ψ`, which is `L` for `R ≥ R₀`
    set g : ℝ → ℝ := fun x => (φ x - φ 0) / x with hg
    have hgb : ∀ x, |g x| ≤ K := fun x => by
      rcases eq_or_ne x 0 with rfl | hx
      · simp [hg]
      · have := hlip x 0
        rw [sub_zero] at this
        rw [hg, abs_div, div_le_iff₀ (abs_pos.2 hx)]
        exact this
    have hgm : Measurable g := (hφ.continuous.measurable.sub_const _).div measurable_id
    have hgi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b =>
      (intervalIntegrable_const (c := (K : ℝ))).mono_fun hgm.aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hgb x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R] with T hT
    have hT0 : 0 < T := hR1.trans_le hT
    rw [← intervalIntegral.integral_add_adjacent_intervals (hgi (-T) 0) (hgi 0 T)]
    have hneg : ∫ x in -T..0, g x = ∫ x in (0 : ℝ)..T, g (-x) := by
      rw [intervalIntegral.integral_comp_neg]; simp
    have hgi' : IntervalIntegrable (fun x => g (-x)) volume 0 T :=
      (intervalIntegrable_const (c := (K : ℝ))).mono_fun (hgm.comp measurable_neg).aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hgb (-x))
    rw [hneg, ← intervalIntegral.integral_add hgi' (hgi 0 T)]
    have heq : ∫ x in (0 : ℝ)..T, (g (-x) + g x) = ∫ x in (0 : ℝ)..T, ψ x := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
      rw [uIoc_of_le hT0.le] at hx
      have hx0 : x ≠ 0 := hx.1.ne'
      simp only [hg, hψ]
      field_simp
      ring
    rw [heq, intervalIntegral.integral_of_le hT0.le]
    show ∫ x in Ioi 0, ψ x = _
    have hsplit := setIntegral_union (f := ψ) Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hψi.mono_set Ioc_subset_Ioi_self) (hψi.mono_set (Ioi_subset_Ioi hT0.le))
    rw [Ioc_union_Ioi_eq_Ioi hT0.le] at hsplit
    have : ∫ x in Ioi T, ψ x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => hψz x (hT.trans_lt hx)
    linarith

end ClassicalAnalysis
