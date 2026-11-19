/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Measures with an `Lᵖ` density

On a pseudometric space with finite Borel measures `μ`, `ν`, `1/p + 1/q = 1`: if
`∫ ψ dν ≤ M ‖ψ‖_{L^q(μ)}` for every bounded continuous `ψ ≥ 0`, `M < ∞`, then `ν ≪ μ` and
`∫ (dν/dμ)ᵖ dμ ≤ Mᵖ` (`absolutelyContinuous_and_lintegral_rnDeriv_rpow_le`): the part of the duality
`(L^q)* = Lᵖ` that weak limits in `Lᵖ` need.

## The argument

The thickened indicators of a closed `F` give `ν(F) ≤ M μ(F)^{1/q}`
(`measure_le_of_lintegral_le_eLpNorm`), and inner regularity for closed sets gives `ν ≪ μ`
(`absolutelyContinuous_of_lintegral_le_eLpNorm`). Bounded continuous functions are dense in
`L^q(μ + ν)`, and clamping them to the range of a bounded measurable `φ ≥ 0` extends the bound to
`φ` (`lintegral_le_eLpNorm_of_bounded`). With `h = dν/dμ` and `φ = min(h, n)^{p−1}`, `(p − 1)q = p`
gives `∫ min(h, n)ᵖ ≤ M (∫ min(h, n)ᵖ)^{1/q}`, so `∫ min(h, n)ᵖ ≤ Mᵖ`, and monotone convergence.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ClassicalAnalysis

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {q : ℝ} {M : ℝ≥0∞}

/-- **The bound on closed sets**: if `∫ ψ dν ≤ M ‖ψ‖_{L^q(μ)}` for bounded continuous `ψ ≥ 0`,
`q ≥ 1`, then `ν(F) ≤ M μ(F)^{1/q}` for closed `F`, through the thickened indicators of `F`. -/
theorem measure_le_of_lintegral_le_eLpNorm (hq : 1 ≤ q) (hM : M ≠ ∞)
    (h : ∀ ψ : X →ᵇ ℝ≥0, ∫⁻ x, ψ x ∂ν ≤ M * eLpNorm (fun x => (ψ x : ℝ)) (ENNReal.ofReal q) μ)
    {F : Set X} (hF : IsClosed F) : ν F ≤ M * μ F ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  set δs : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have δs_pos : ∀ n, 0 < δs n := fun n => by positivity
  have δs_lim : Tendsto δs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := tendsto_lintegral_thickenedIndicator_of_isClosed ν hF δs_pos δs_lim
  have h2 := tendsto_lintegral_thickenedIndicator_of_isClosed μ hF δs_pos δs_lim
  have h3 : Tendsto (fun n => M * (∫⁻ x, (thickenedIndicator (δs_pos n) F x : ℝ≥0∞) ∂μ) ^ (1 / q))
      atTop (𝓝 (M * μ F ^ (1 / q))) := by
    refine ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const.tendsto _).comp h2) ?_
    exact Or.inr hM
  refine le_of_tendsto_of_tendsto' h1 h3 fun n => (h _).trans ?_
  gcongr
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
    (f := fun x => ((thickenedIndicator (δs_pos n) F x : ℝ≥0) : ℝ))
    (NNReal.continuous_coe.comp (thickenedIndicator (δs_pos n) F).continuous).aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  gcongr with x
  have hle := thickenedIndicator_le_one (δs_pos n) F x
  simp only [Real.eNorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  exact ENNReal.rpow_le_self_of_le_one (by exact_mod_cast hle) hq

/-- **Absolute continuity**: under the same bound, `ν ≪ μ`: a set of `μ`-measure `0` has closed
subsets of `ν`-measure `0` only, and `ν` is inner regular for closed sets. -/
theorem absolutelyContinuous_of_lintegral_le_eLpNorm (hq : 1 ≤ q) (hM : M ≠ ∞)
    (h : ∀ ψ : X →ᵇ ℝ≥0, ∫⁻ x, ψ x ∂ν ≤ M * eLpNorm (fun x => (ψ x : ℝ)) (ENNReal.ofReal q) μ) :
    ν ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hμs => ?_
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  have hε' : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  obtain ⟨F, hFs, hFc, hF⟩ := hs.exists_isClosed_lt_add (μ := ν) (measure_ne_top ν s) hε'
  have hq0 : 0 < 1 / q := by have : 0 < q := by linarith
                             positivity
  have h0 : ν F = 0 := by
    refine le_antisymm ((measure_le_of_lintegral_le_eLpNorm hq hM h hFc).trans ?_) zero_le
    rw [measure_mono_null hFs hμs, ENNReal.zero_rpow_of_pos hq0, mul_zero]
  rw [h0, zero_add] at hF
  rw [zero_add]; exact hF.le

/-- Clamping to `[0, B]` does not increase the distance to a point of `[0, B]`. -/
theorem abs_sub_clamp_le {a b B : ℝ} (ha : 0 ≤ a) (haB : a ≤ B) :
    |a - max 0 (min b B)| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  rcases le_total b B with hb | hb <;> rcases le_total 0 (min b B) with hm | hm
  · rw [min_eq_left hb] at hm ⊢; rw [max_eq_right hm]
  · rw [min_eq_left hb] at hm ⊢; rw [max_eq_left hm, abs_le]; constructor <;> linarith
  · rw [min_eq_right hb] at hm ⊢; rw [max_eq_right hm, abs_le]; constructor <;> linarith
  · rw [min_eq_right hb] at hm ⊢; rw [max_eq_left hm, abs_le]; constructor <;> linarith

/-- **The bound for bounded measurable functions**: under the same bound, `∫ φ dν ≤ M ‖φ‖_{L^q(μ)}`
for `φ ≥ 0` bounded and measurable, by approximation in `L^q(μ + ν)` by bounded continuous functions
clamped to the range of `φ`. -/
theorem lintegral_le_eLpNorm_of_bounded (hq : 1 ≤ q) (hM : M ≠ ∞)
    (h : ∀ ψ : X →ᵇ ℝ≥0, ∫⁻ x, ψ x ∂ν ≤ M * eLpNorm (fun x => (ψ x : ℝ)) (ENNReal.ofReal q) μ)
    {φ : X → ℝ≥0} (hφ : Measurable φ) {B : ℝ≥0} (hB : ∀ x, φ x ≤ B) :
    ∫⁻ x, φ x ∂ν ≤ M * eLpNorm (fun x => (φ x : ℝ)) (ENNReal.ofReal q) μ := by
  set f : X → ℝ := fun x => φ x
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hfm : ∀ m : Measure X, AEStronglyMeasurable f m := fun m =>
    (measurable_coe_nnreal_real.comp hφ).aestronglyMeasurable
  have hf : MemLp f (ENNReal.ofReal q) (μ + ν) :=
    MemLp.of_bound (hfm _) B (ae_of_all _ fun x => by simp [f, hB x])
  set c : ℝ≥0∞ := ν univ ^ (1 - 1 / q)
  have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by
    have : 1 / q ≤ 1 := by rw [div_le_one (by linarith)]; exact hq
    linarith) (measure_ne_top ν univ)
  have key : ∀ ε : ℝ≥0∞, ε ≠ 0 →
      ∫⁻ x, φ x ∂ν ≤ M * eLpNorm f (ENNReal.ofReal q) μ + ε * (M + c) := by
    intro ε hε
    obtain ⟨g, hg, -⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofReal_ne_top hε
    set g' : X →ᵇ ℝ≥0 := (g ⊓ BoundedContinuousFunction.const X (B : ℝ)).nnrealPart
    have hg'x : ∀ x, (g' x : ℝ) = max 0 (min (g x) B) := fun x => by
      simp [g', BoundedContinuousFunction.nnrealPart, Real.coe_toNNReal', max_comm]
    set d : X → ℝ := fun x => f x - g' x
    have hdm : ∀ m : Measure X, AEStronglyMeasurable d m := fun m =>
      ((measurable_coe_nnreal_real.comp hφ).sub
        (NNReal.continuous_coe.comp g'.continuous).measurable).aestronglyMeasurable
    have hdμν : eLpNorm d (ENNReal.ofReal q) (μ + ν) ≤ ε := by
      refine (eLpNorm_mono (hdm _) fun x => ?_).trans hg
      simp only [d, Real.norm_eq_abs, hg'x, Pi.sub_apply]
      exact abs_sub_clamp_le (by positivity) (by exact_mod_cast hB x)
    have hdμ : eLpNorm d (ENNReal.ofReal q) μ ≤ ε :=
      (eLpNorm_mono_measure d (Measure.le_add_right le_rfl)).trans hdμν
    have hdν : eLpNorm d (ENNReal.ofReal q) ν ≤ ε :=
      (eLpNorm_mono_measure d (Measure.le_add_left le_rfl)).trans hdμν
    have hpt : ∀ x, (φ x : ℝ≥0∞) ≤ g' x + ‖d x‖ₑ := fun x => by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := le_abs_self (d x)
      simp only [d, f] at this
      linarith
    have hg'eq : (fun x => (g' x : ℝ)) = f - d := funext fun x => by simp [d]
    calc ∫⁻ x, φ x ∂ν ≤ ∫⁻ x, ((g' x : ℝ≥0∞) + ‖d x‖ₑ) ∂ν := lintegral_mono hpt
      _ = ∫⁻ x, (g' x : ℝ≥0∞) ∂ν + ∫⁻ x, ‖d x‖ₑ ∂ν :=
          lintegral_add_left (by fun_prop) _
      _ ≤ M * eLpNorm (fun x => (g' x : ℝ)) (ENNReal.ofReal q) μ +
            eLpNorm d (ENNReal.ofReal q) ν * c := by
          refine add_le_add (h g') ?_
          rw [← eLpNorm_one_eq_lintegral_eNorm]
          refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq1 (hdm ν)).trans ?_
          rw [ENNReal.toReal_ofReal (show (0 : ℝ) ≤ q by linarith), ENNReal.toReal_one, div_one]
          exact hdm ν
      _ ≤ M * (eLpNorm f (ENNReal.ofReal q) μ + ε) + ε * c := by
          rw [hg'eq]
          gcongr
          exact (eLpNorm_sub_le hq1).trans (add_le_add le_rfl hdμ)
      _ = M * eLpNorm f (ENNReal.ofReal q) μ + ε * (M + c) := by ring
  have ht : Tendsto (fun n : ℕ => M * eLpNorm f (ENNReal.ofReal q) μ + (n : ℝ≥0∞)⁻¹ * (M + c))
      atTop (𝓝 (M * eLpNorm f (ENNReal.ofReal q) μ + 0 * (M + c))) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (ENNReal.add_ne_top.2 ⟨hM, hc⟩)))
  rw [zero_mul, add_zero] at ht
  exact ge_of_tendsto' ht fun n => key _ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))

/-- `m · m^{p−1} = m^p` for `m < ∞`, `p > 1`. -/
theorem ennreal_mul_rpow_sub_one {m : ℝ≥0∞} (hm : m ≠ ∞) {p : ℝ} (hp : 1 < p) :
    m * m ^ (p - 1) = m ^ p := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [zero_mul, ENNReal.zero_rpow_of_pos (by linarith)]
  · calc m * m ^ (p - 1) = m ^ (1 : ℝ) * m ^ (p - 1) := by rw [ENNReal.rpow_one]
      _ = m ^ p := by rw [← ENNReal.rpow_add _ _ hm0 hm, add_sub_cancel]

/-- **The `Lᵖ` bound of the density**: if `∫ ψ dν ≤ M ‖ψ‖_{L^q(μ)}` for bounded continuous `ψ ≥ 0`,
`1/p + 1/q = 1`, then `ν ≪ μ` and `∫ (dν/dμ)ᵖ dμ ≤ Mᵖ`, by testing with `min(dν/dμ, n)^{p−1}`. -/
theorem absolutelyContinuous_and_lintegral_rnDeriv_rpow_le {p : ℝ} (hpq : p.HolderConjugate q)
    (hM : M ≠ ∞)
    (h : ∀ ψ : X →ᵇ ℝ≥0, ∫⁻ x, ψ x ∂ν ≤ M * eLpNorm (fun x => (ψ x : ℝ)) (ENNReal.ofReal q) μ) :
    ν ≪ μ ∧ ∫⁻ x, ν.rnDeriv μ x ^ p ∂μ ≤ M ^ p := by
  have hq1 : 1 ≤ q := hpq.symm.lt.le
  have hp1 : 1 < p := hpq.lt
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hac := absolutelyContinuous_of_lintegral_le_eLpNorm hq1 hM h
  refine ⟨hac, ?_⟩
  set H := ν.rnDeriv μ
  have hHm : Measurable H := Measure.measurable_rnDeriv ν μ
  have hν : μ.withDensity H = ν := Measure.withDensity_rnDeriv_eq ν μ hac
  set m : ℕ → X → ℝ≥0∞ := fun n x => min (H x) n
  have hmtop : ∀ n x, m n x ≠ ∞ := fun n x =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
  have hmm : ∀ n, Measurable (m n) := fun n => hHm.min measurable_const
  -- the truncated bound
  have hI : ∀ n, ∫⁻ x, m n x ^ p ∂μ ≤ M ^ p := by
    intro n
    set I := ∫⁻ x, m n x ^ p ∂μ
    set φ : X → ℝ≥0 := fun x => (m n x).toNNReal ^ (p - 1)
    have hφm : Measurable φ :=
      (ENNReal.measurable_toNNReal.comp (hmm n)).pow_const _
    have hφ : ∀ x, (φ x : ℝ≥0∞) = m n x ^ (p - 1) := fun x => by
      rw [ENNReal.coe_rpow_of_nonneg _ (by linarith), ENNReal.coe_toNNReal (hmtop n x)]
    have hB : ∀ x, φ x ≤ (n : ℝ≥0) ^ (p - 1) := fun x => by
      refine NNReal.rpow_le_rpow ?_ (by linarith)
      have h1 : m n x ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_natCast]; exact min_le_right _ _
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (hmtop n x)]
      exact h1
    have h1 := lintegral_le_eLpNorm_of_bounded hq1 hM h hφm hB
    -- the left side is at least `I`
    have hL : I ≤ ∫⁻ x, φ x ∂ν := by
      rw [← hν, lintegral_withDensity_eq_lintegral_mul μ (f := H) hHm
        (g := fun x => (φ x : ℝ≥0∞)) (by fun_prop)]
      refine lintegral_mono fun x => ?_
      simp only [Pi.mul_apply, hφ]
      rw [← ennreal_mul_rpow_sub_one (hmtop n x) hp1]
      gcongr
      exact min_le_left _ _
    -- the right side is `M I^{1/q}`
    have hR : eLpNorm (fun x => (φ x : ℝ)) (ENNReal.ofReal q) μ = I ^ (1 / q) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
        (f := fun x => (φ x : ℝ)) (measurable_coe_nnreal_real.comp hφm).aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [Real.eNorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, hφ,
        ← ENNReal.rpow_mul, hpq.sub_one_mul_conj]
    have hIle : I ≤ M * I ^ (1 / q) := (hL.trans h1).trans_eq (by rw [hR])
    have hItop : I ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _, (n : ℝ≥0∞) ^ p ∂μ) ?_ (lintegral_mono fun x => ?_)
      · rw [lintegral_const]
        exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top n))
          (measure_ne_top μ univ)
      · exact ENNReal.rpow_le_rpow (min_le_right _ _) hp0.le
    have hIp : I ^ (1 / p) ≤ M := by
      rcases eq_or_ne I 0 with hI0 | hI0
      · rw [hI0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
      · have hsplit : I = I ^ (1 / p) * I ^ (1 / q) := by
          rw [← ENNReal.rpow_add _ _ hI0 hItop, one_div, one_div, hpq.inv_add_inv_eq_one,
            ENNReal.rpow_one]
        have hpos : I ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hI0) hItop).ne'
        have hfin : I ^ (1 / q) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hItop
        refine (ENNReal.mul_le_mul_iff_left hpos hfin).1 ?_
        rw [← hsplit]
        exact hIle
    calc I = (I ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
      _ ≤ M ^ p := ENNReal.rpow_le_rpow hIp hp0.le
  -- monotone convergence
  have hlim : Tendsto (fun n => ∫⁻ x, m n x ^ p ∂μ) atTop (𝓝 (∫⁻ x, H x ^ p ∂μ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ((hmm n).pow_const p).aemeasurable)
      (Eventually.of_forall fun x a b hab => ENNReal.rpow_le_rpow
        (min_le_min le_rfl (by exact_mod_cast hab)) hp0.le) (Eventually.of_forall fun x => ?_)
    refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
    rcases eq_or_ne (H x) ∞ with hx | hx
    · simp only [m, hx, min_eq_right le_top]
      exact ENNReal.tendsto_nat_nhds_top
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hx
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (min_eq_left (hN.le.trans (by exact_mod_cast hn))).symm
  exact le_of_tendsto' hlim hI

end ClassicalAnalysis
