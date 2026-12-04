/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordBesselWavelet
public import CliffordAnalysis.Transform.CliffordWaveletSpin

/-!
# The Clifford–Bessel continuous wavelet transforms

[BS02, §§5–7]: the Fourier transform of the basic Clifford–Bessel wavelet `ψ_α` of
`Transform/CliffordBesselWavelet.lean` is

`ψ̂_α(y) = (2π)^{m/2} χ_{1≤ρ≤α} (1 − iξ)/ρ^{m−1}`,  `y = ρξ`  (`besselWaveletHat`),

an integrable, square-integrable function supported in the shell `1 ≤ |y| ≤ α`:
`ψ_α(x) = (2π)^{−m} ∫ e^{i⟨x, y⟩} ψ̂_α(y) dy` (`besselWaveletC_eq_integral`), by polar coordinates and
the plane-wave integral of `Transform/CliffordBesselFourier.lean`; hence `ψ_α ∈ L²` with that
Fourier transform (`memLp_besselWaveletC`, `fourier_besselWaveletC`); `ψ̂_α` vanishes on the unit ball
(`besselWaveletHat_eq_zero_of_norm_lt`), and `(ψ̂_α)^(u) = (2π)ᵐψ_α(−u)`
(`integral_cexp_neg_smul_besselWaveletHat`, the printed `(2π)^{m/2}ψ_α(u)` refuted).

## Main results

* `cliffordSpinRotate_besselWaveletC` — `ψ_α` is of radial type, hence `Spin(m)`-invariant: the
  rotations drop out of the family `ψ_α^{a,b,s}`.
* `cliffordWaveletFamily_of_fourierInv`, `cliffordWaveletTransform_of_fourierInv` — the family and the
  transform of any wavelet given as the inverse Fourier transform of an integrable function.
* `cliffordSpinWaveletTransform_besselWaveletC` — **the Clifford–Bessel CWT in frequency space**,
  `F(a, b, s) = (2π)^{−m/2} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} (1 − iξ)/ρ^{m−1} f̂(y) dy`; its kernel
  contains the signals with `(1 − iξ)f̂ = 0` (`cliffordSpinWaveletTransform_besselWaveletC_eq_zero`), and
  `F = 2F⁻` for the twin transforms `F^±` on the Clifford–Heaviside symbols `½(1 ± iξ)`
  (`besselTwinTransform`, `cliffordSpinWaveletTransform_besselWaveletC_eq_two_smul`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory SchwartzMap FourierTransform
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## The wavelets in `ℂ_m` -/

theorem cliffordC_cliffordIntervalIntegral {a b : ℝ} {F : ℝ → EuclideanCliffordAlgebra m}
    (hF : IntervalIntegrable (fun t => 𝔈 (F t)) volume a b) :
    cliffordC m (cliffordIntervalIntegral m a b F) = ∫ t in a..b, cliffordC m (F t) := by
  rw [← cliffordCoordsC_coords, coords_cliffordIntervalIntegral,
    ← (cliffordCoordsC m).intervalIntegral_comp_comm hF]
  rfl

variable (m) in
/-- `ψ_α` as a `ℂ_m`-valued function on `ℝᵐ = EuclideanSpace ℝ (Fin m)`. -/
def besselWaveletC (α : ℝ) (x : E) : V := cliffordC m (besselWavelet m α (WithLp.ofLp x))

/-- `ψ_α(x) = ∫₁^α φ(λx) dλ` in `ℂ_m`. -/
theorem besselWaveletC_eq_intervalIntegral (hm : 1 ≤ m) (α : ℝ) (x : E) :
    besselWaveletC m α x = ∫ t in (1 : ℝ)..α, besselPrimitiveC m (t • x) := by
  rw [besselWaveletC, besselWavelet, cliffordC_cliffordIntervalIntegral
    ((continuous_coords_besselPrimitive_smul hm _).intervalIntegrable 1 α)]
  rfl

variable (m) in
/-- **`ψ̂_α(y) = (2π)^{m/2} χ_{1≤ρ≤α} (1 − iξ)/ρ^{m−1}`** [BS02, §5], `y = ρξ`. -/
def besselWaveletHat (α : ℝ) (y : E) : V :=
  indicator {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}
    (fun y => ((2 * π) ^ ((m : ℝ) / 2) * ‖y‖ ^ (1 - (m : ℝ))) • oneSubIVec (‖y‖⁻¹ • y)) y

theorem continuous_oneSubIVecE : Continuous fun u : E => oneSubIVec u := by
  have : Continuous fun u : E => cliffordC m (euclideanVec u) :=
    (LinearMap.toContinuousLinearMap ((cliffordC m) ∘ₗ ((CliffordAlgebra.ι (euclideanQuadraticForm m)) ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap))).continuous
  exact continuous_const.sub (this.const_smul Complex.I)

theorem measurableSet_besselShell (c d : ℝ) : MeasurableSet {y : E | c ≤ ‖y‖ ∧ ‖y‖ ≤ d} :=
  (measurableSet_le measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)

theorem measurable_besselWaveletHat (α : ℝ) : Measurable (besselWaveletHat m α) := by
  refine Measurable.indicator ?_ (measurableSet_besselShell 1 α)
  exact (measurable_const.mul (measurable_norm.pow_const _)).smul
    (continuous_oneSubIVecE.measurable.comp (measurable_norm.inv.smul measurable_id))

/-- `‖1 − iξ‖ ≤ K` for `|ξ| ≤ 1`. -/
theorem exists_norm_oneSubIVec_le : ∃ K : ℝ, ∀ u : E, ‖u‖ ≤ 1 → ‖oneSubIVec u‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    continuous_oneSubIVecE.continuousOn
  exact ⟨K, fun u hu => hK u (by simpa using hu)⟩

/-- `ψ̂_α` is bounded by a multiple of the indicator of the ball of radius `α`. -/
theorem exists_norm_besselWaveletHat_le (hm : 1 ≤ m) (α : ℝ) :
    ∃ K : ℝ, ∀ y : E, ‖besselWaveletHat m α y‖ ≤ indicator (Metric.closedBall (0 : E) α) (fun _ => K) y := by
  obtain ⟨K, hK⟩ := exists_norm_oneSubIVec_le (m := m)
  refine ⟨(2 * π) ^ ((m : ℝ) / 2) * K, fun y => ?_⟩
  by_cases hy : 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α
  · have hyb : y ∈ Metric.closedBall (0 : E) α := by simpa using hy.2
    rw [besselWaveletHat, indicator_of_mem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) hy, indicator_of_mem hyb,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hy0 : 0 < ‖y‖ := lt_of_lt_of_le one_pos hy.1
    have h1 : ‖y‖ ^ (1 - (m : ℝ)) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos hy.1 (by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm])
    have h2 : ‖oneSubIVec (‖y‖⁻¹ • y)‖ ≤ K := hK _ (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne'])
    have hK0 : 0 ≤ K := le_trans (norm_nonneg _) h2
    calc (2 * π) ^ ((m : ℝ) / 2) * ‖y‖ ^ (1 - (m : ℝ)) * ‖oneSubIVec (‖y‖⁻¹ • y)‖
        ≤ (2 * π) ^ ((m : ℝ) / 2) * 1 * K := by gcongr
      _ = _ := by ring
  · rw [besselWaveletHat, indicator_of_notMem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) hy, norm_zero]
    have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 0 (by simp))
    exact indicator_nonneg (fun _ _ => by positivity) y

theorem exists_norm_besselWaveletHat_le' (hm : 1 ≤ m) (α : ℝ) :
    ∃ g : E → ℝ, MemLp g 1 ∧ MemLp g 2 ∧ ∀ y, ‖besselWaveletHat m α y‖ ≤ ‖g y‖ := by
  obtain ⟨K, hK⟩ := exists_norm_besselWaveletHat_le hm α
  refine ⟨indicator (Metric.closedBall (0 : E) α) (fun _ => K),
    memLp_indicator_const (μ := (volume : Measure E)) 1 Metric.isClosed_closedBall.measurableSet.nullMeasurableSet K
      (Or.inr measure_closedBall_lt_top.ne),
    memLp_indicator_const (μ := (volume : Measure E)) 2 Metric.isClosed_closedBall.measurableSet.nullMeasurableSet K
      (Or.inr measure_closedBall_lt_top.ne),
    fun y => le_trans (hK y) (le_abs_self _)⟩

theorem integrable_besselWaveletHat (hm : 1 ≤ m) (α : ℝ) : Integrable (besselWaveletHat m α) := by
  obtain ⟨g, hg1, -, hg⟩ := exists_norm_besselWaveletHat_le' hm α
  exact memLp_one_iff_integrable.1 (hg1.of_le (measurable_besselWaveletHat α).aestronglyMeasurable
    (Filter.Eventually.of_forall hg))

theorem memLp_two_besselWaveletHat (hm : 1 ≤ m) (α : ℝ) : MemLp (besselWaveletHat m α) 2 := by
  obtain ⟨g, -, hg2, hg⟩ := exists_norm_besselWaveletHat_le' hm α
  exact hg2.of_le (measurable_besselWaveletHat α).aestronglyMeasurable (Filter.Eventually.of_forall hg)

theorem integrable_cexp_smul_besselWaveletHat (hm : 1 ≤ m) (α : ℝ) (x : E) :
    Integrable fun y : E => Complex.exp (Complex.I * ⟪x, y⟫) • besselWaveletHat m α y :=
  Integrable.mono' (integrable_besselWaveletHat hm α).norm
    (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id)))).aestronglyMeasurable).smul
      (measurable_besselWaveletHat α).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => by rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul])

/-- The values of `ψ̂_α` on a ray: `ψ̂_α(rξ) = χ_{[1,α]}(r) (2π)^{m/2} r^{1−m} (1 − iξ)`, `r > 0`, `|ξ| = 1`. -/
theorem besselWaveletHat_smul (α : ℝ) {r : ℝ} (hr : 0 < r) (u : unitSphere m) :
    besselWaveletHat m α (r • (u : E)) =
      indicator (Icc 1 α) (fun r => ((2 * π) ^ ((m : ℝ) / 2) * r ^ (1 - (m : ℝ))) • oneSubIVec (u : E)) r := by
  have hn : ‖r • (u : E)‖ = r := by rw [norm_smul, norm_coe_unitSphere, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  by_cases h : r ∈ Icc 1 α
  · rw [indicator_of_mem h, besselWaveletHat, indicator_of_mem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) (by
      show 1 ≤ ‖r • (u : E)‖ ∧ ‖r • (u : E)‖ ≤ α
      rw [hn]; exact h), hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · rw [indicator_of_notMem h, besselWaveletHat, indicator_of_notMem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) (by
      show ¬(1 ≤ ‖r • (u : E)‖ ∧ ‖r • (u : E)‖ ≤ α)
      rw [hn]; exact h)]

/-- **`ψ_α` is the inverse Fourier transform of `ψ̂_α`** [BS02, §5]:
`ψ_α(x) = (2π)^{−m} ∫ e^{i⟨x, y⟩} ψ̂_α(y) dy`, `α ≥ 1`. -/
theorem besselWaveletC_eq_integral (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (x : E) :
    besselWaveletC m α x = ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, Complex.exp (Complex.I * ⟪x, y⟫) • besselWaveletHat m α y := by
  have hm0 : 0 < m := by omega
  set g : E → V := fun y => Complex.exp (Complex.I * ⟪x, y⟫) • besselWaveletHat m α y
  have hg := integrable_cexp_smul_besselWaveletHat hm α x
  -- polar coordinates
  set f : EuclideanPoint m → V := fun z => g ((euclideanSpaceEquiv m).symm z)
  have hfg : ∫ y, g y = ∫ z, f z := by
    rw [← integral_euclideanSpaceEquiv f]
    simp [f]
  have hf : Integrable f :=
    ((measurePreserving_euclideanSpaceEquiv_symm (n := m)).integrable_comp hg.aestronglyMeasurable).2 hg
  rw [hfg, integral_eq_integral_Ioi_integral_unitSphere hm0 hf]
  have hray : ∀ r ∈ Ioi (0 : ℝ), r ^ (m - 1) • ∫ u, f (r • euclideanSpaceEquiv m u) ∂sphereMeasure m =
      indicator (Icc 1 α) (fun r => ((2 * π) ^ m : ℝ) • besselPrimitiveC m (r • x)) r := by
    intro r hr
    have hpt : ∀ u : unitSphere m, f (r • euclideanSpaceEquiv m u) =
        indicator (Icc 1 α) (fun r => ((2 * π) ^ ((m : ℝ) / 2) * r ^ (1 - (m : ℝ))) •
          (Complex.exp (Complex.I * ⟪r • x, (u : E)⟫) • oneSubIVec (u : E))) r := fun u => by
      simp only [f, g, ← map_smul, ContinuousLinearEquiv.symm_apply_apply]
      rw [besselWaveletHat_smul α hr u]
      by_cases h : r ∈ Icc 1 α
      · rw [indicator_of_mem h, indicator_of_mem h, real_inner_smul_left, real_inner_smul_right, smul_comm]
      · rw [indicator_of_notMem h, indicator_of_notMem h, smul_zero]
    simp_rw [hpt]
    by_cases h : r ∈ Icc 1 α
    · simp only [indicator_of_mem h]
      rw [integral_smul, integral_sphere_cexp_smul_one_sub hm0, smul_smul, smul_smul]
      congr 1
      have hr0 : 0 < r := hr
      have e1 : r ^ (m - 1) * r ^ (1 - (m : ℝ)) = 1 := by
        rw [← rpow_natCast, ← rpow_add hr0, Nat.cast_sub hm, Nat.cast_one]
        norm_num
      have e2 : (2 * π) ^ ((m : ℝ) / 2) * (2 * π) ^ ((m : ℝ) / 2) = (2 * π) ^ m := by
        rw [← rpow_add (by positivity), add_halves, rpow_natCast]
      calc r ^ (m - 1) * ((2 * π) ^ ((m : ℝ) / 2) * r ^ (1 - (m : ℝ))) * (2 * π) ^ ((m : ℝ) / 2)
          = (r ^ (m - 1) * r ^ (1 - (m : ℝ))) * ((2 * π) ^ ((m : ℝ) / 2) * (2 * π) ^ ((m : ℝ) / 2)) := by ring
        _ = _ := by rw [e1, e2, one_mul]
    · simp only [indicator_of_notMem h, integral_zero, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hray, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.2 (fun r (hr : r ∈ Icc 1 α) => (lt_of_lt_of_le one_pos hr.1 : (0 : ℝ) < r)),
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hα, intervalIntegral.integral_smul, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul, besselWaveletC_eq_intervalIntegral hm]

/-! ## `ψ_α ∈ L²` and its Fourier transform -/

/-- `ψ_α = 𝓕⁻[ψ̂_α(2π ·)]`, mathlib's normalization. -/
theorem besselWaveletC_eq_fourierInv (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) :
    besselWaveletC m α = 𝓕⁻ (fun ξ : E => besselWaveletHat m α ((2 * π) • ξ)) := by
  funext x
  rw [besselWaveletC_eq_integral hm hα, Real.fourierInv_eq']
  have hc := Measure.integral_comp_smul (volume : Measure E)
    (fun y => Complex.exp (Complex.I * ⟪x, y⟫) • besselWaveletHat m α y) (2 * π)
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at hc
  rw [← hc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  congr 2
  rw [real_inner_smul_right, real_inner_comm]
  push_cast; ring

theorem memLp_two_besselWaveletHat_smul (hm : 1 ≤ m) (α : ℝ) :
    Integrable (fun ξ : E => besselWaveletHat m α ((2 * π) • ξ)) ∧
      MemLp (fun ξ : E => besselWaveletHat m α ((2 * π) • ξ)) 2 := by
  obtain ⟨K, hK⟩ := exists_norm_besselWaveletHat_le hm α
  have hb : ∀ ξ : E, ‖besselWaveletHat m α ((2 * π) • ξ)‖ ≤
      ‖indicator (Metric.closedBall (0 : E) (α / (2 * π))) (fun _ => K) ξ‖ := fun ξ => by
    refine le_trans (hK _) (le_trans (le_of_eq ?_) (le_abs_self _))
    have h2 : (0 : ℝ) < 2 * π := by positivity
    by_cases hξ : ξ ∈ Metric.closedBall (0 : E) (α / (2 * π))
    · have : (2 * π) • ξ ∈ Metric.closedBall (0 : E) α := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos h2] at hξ ⊢
        rw [le_div_iff₀ h2] at hξ; linarith
      rw [indicator_of_mem hξ, indicator_of_mem this]
    · have : (2 * π) • ξ ∉ Metric.closedBall (0 : E) α := by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos h2,
          not_le] at hξ ⊢
        rw [div_lt_iff₀ h2] at hξ; linarith
      rw [indicator_of_notMem hξ, indicator_of_notMem this]
  have hmeas : AEStronglyMeasurable (fun ξ : E => besselWaveletHat m α ((2 * π) • ξ)) volume :=
    ((measurable_besselWaveletHat α).comp (measurable_const_smul (2 * π))).aestronglyMeasurable
  refine ⟨memLp_one_iff_integrable.1 ((memLp_indicator_const (μ := (volume : Measure E)) 1
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet K (Or.inr measure_closedBall_lt_top.ne)).of_le
      hmeas (Filter.Eventually.of_forall hb)), ?_⟩
  exact (memLp_indicator_const (μ := (volume : Measure E)) 2
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet K (Or.inr measure_closedBall_lt_top.ne)).of_le
      hmeas (Filter.Eventually.of_forall hb)

/-- **`ψ_α ∈ L²(ℝᵐ)`** [BS02, §5]. -/
theorem memLp_besselWaveletC (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) : MemLp (besselWaveletC m α) 2 := by
  obtain ⟨hg1, hg2⟩ := memLp_two_besselWaveletHat_smul hm α
  have h := coeFn_fourierInv_toLp_ae_eq hg1 hg2
  rw [← besselWaveletC_eq_fourierInv hm hα] at h
  exact (Lp.memLp _).ae_eq h

/-- **The Fourier transform of `ψ_α` in `L²`** [BS02, §5]: `𝓕ψ_α(ξ) = ψ̂_α(2πξ)`, i.e. in the
paper's normalization `ψ̂_α(y) = (2π)^{m/2} χ_{1≤ρ≤α} (1 − iξ)/ρ^{m−1}`. -/
theorem fourier_besselWaveletC (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) :
    ((𝓕 ((memLp_besselWaveletC hm hα).toLp _) : Lp V 2 (volume : Measure E)) : E → V) =ᵐ[volume]
      fun ξ => besselWaveletHat m α ((2 * π) • ξ) := by
  obtain ⟨hg1, hg2⟩ := memLp_two_besselWaveletHat_smul hm α
  have h := coeFn_fourierInv_toLp_ae_eq hg1 hg2
  rw [← besselWaveletC_eq_fourierInv hm hα] at h
  have he : (memLp_besselWaveletC hm hα).toLp _ = 𝓕⁻ (hg2.toLp _) :=
    Lp.ext (((memLp_besselWaveletC hm hα).coeFn_toLp).trans h.symm)
  rw [he, FourierTransform.fourier_fourierInv_eq]
  exact hg2.coeFn_toLp

/-- **`ψ̂_α` vanishes on the unit ball** [BS02, §5]: its support lies in `1 ≤ ρ ≤ α`, so every
derivative of `ψ̂_α` at the origin, the moments of `ψ_α`, vanishes. -/
theorem besselWaveletHat_eq_zero_of_norm_lt (α : ℝ) {y : E} (hy : ‖y‖ < 1) : besselWaveletHat m α y = 0 :=
  indicator_of_notMem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) (fun h => absurd h.1 (not_le.2 hy)) _

/-- **The Fourier transform of `ψ̂_α`** [BS02, §5], corrected: `∫ e^{−i⟨y, u⟩} ψ̂_α(y) dy = (2π)ᵐ ψ_α(−u)`. -/
theorem integral_cexp_neg_smul_besselWaveletHat (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (u : E) :
    ∫ y, Complex.exp (-(Complex.I * ⟪y, u⟫)) • besselWaveletHat m α y = ((2 * π) ^ m : ℝ) • besselWaveletC m α (-u) := by
  rw [besselWaveletC_eq_integral hm hα, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [inner_neg_left, real_inner_comm, Complex.ofReal_neg, mul_neg]

theorem besselWaveletC_zero (α : ℝ) :
    besselWaveletC m α 0 = (((α - 1) * (besselWaveletConst m)⁻¹ : ℝ) : ℂ) • cliffordC m 1 := by
  rw [besselWaveletC, WithLp.ofLp_zero, besselWavelet_zero, map_smul, Complex.coe_smul]

/-- **The printed Fourier transform of `ψ̂_α` fails** [BS02, §5, p. 10]: `(ψ̂_α)^(u) = (2π)^{m/2} ψ_α(u)`
is false at `u = 0` for `α > 1`; the value is `(2π)ᵐ ψ_α(−u)`. -/
theorem not_forall_integral_cexp_neg_smul_besselWaveletHat_printed (hm : 1 ≤ m) {α : ℝ} (hα : 1 < α) :
    ¬ ∀ u : E, ∫ y, Complex.exp (-(Complex.I * ⟪y, u⟫)) • besselWaveletHat m α y =
      ((2 * π) ^ ((m : ℝ) / 2) : ℝ) • besselWaveletC m α u := by
  intro h
  have h0 := h 0
  rw [integral_cexp_neg_smul_besselWaveletHat hm hα.le, neg_zero, besselWaveletC_zero] at h0
  have h1 := congrArg (fun v : V => v ∅) h0
  simp only [PiLp.smul_apply, cliffordC_one_empty, smul_eq_mul, mul_one, Complex.real_smul] at h1
  have hc := (besselWaveletConst_pos (m := m) (by omega))
  have hne : (((α - 1) * (besselWaveletConst m)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (by linarith) (inv_ne_zero hc.ne')
  have h2 : (((2 * π) ^ m : ℝ) : ℂ) = (((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) := mul_right_cancel₀ hne h1
  have h3 : (2 * π) ^ m = (2 * π) ^ ((m : ℝ) / 2) := by exact_mod_cast h2
  rw [← rpow_natCast] at h3
  have h4 : (2 * π) ^ ((m : ℝ) / 2) < (2 * π) ^ (m : ℝ) :=
    rpow_lt_rpow_of_exponent_lt (by linarith [Real.pi_gt_three]) (by
      have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      linarith)
  linarith

/-! ## Spin invariance -/

/-- **`ψ_α` is of radial type**: `ψ_α(x) = a(|x|²) + b(|x|²) x`. -/
theorem besselWavelet_radialType (hm : 1 ≤ m) (α : ℝ) (x : EuclideanPoint m) :
    besselWavelet m α x =
      (∫ t in (1 : ℝ)..α, besselProfileA m (t ^ 2 * euclideanNormSq x)) • (1 : EuclideanCliffordAlgebra m) +
        (∫ t in (1 : ℝ)..α, t * besselProfileB m (t ^ 2 * euclideanNormSq x)) • ιₘ x := by
  have h1 := besselWaveletScalar_eq α x
  have h2 := besselWaveletVector_eq α x
  have hS := besselWaveletScalar_eq_half hm α x
  have hV := besselWaveletVector_eq_half hm α x
  simp_rw [ClassicalAnalysis.euclideanNormSq_smul] at h1 h2
  have : besselWavelet m α x = besselWaveletScalar m α x - besselWaveletVector m α x := by
    rw [hS, hV]; module
  rw [this, h1, h2, neg_smul, sub_neg_eq_add]

/-- **`ψ_α` is `Spin(m)`-invariant**: `s ψ_α(s̄ x s) s̄ = ψ_α(x)`, so the rotations drop out of the
family `ψ_α^{a,b,s}`. -/
theorem cliffordSpinRotate_besselWaveletC (hm : 1 ≤ m) (α : ℝ) (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinRotate s (besselWaveletC m α) = besselWaveletC m α := by
  funext y
  rw [cliffordSpinRotate, besselWaveletC, cliffordSpinConj_cliffordC, besselWaveletC]
  congr 1
  obtain ⟨x, rfl⟩ : ∃ x, y = spinSandwich s x := ⟨(spinSandwich s).symm y, by simp⟩
  rw [LinearIsometryEquiv.symm_apply_apply, besselWavelet_radialType hm, besselWavelet_radialType hm]
  exact (radialType_spinSandwich (fun σ => ∫ t in (1 : ℝ)..α, besselProfileA m (t ^ 2 * σ))
    (fun σ => ∫ t in (1 : ℝ)..α, t * besselProfileB m (t ^ 2 * σ)) s x).symm

/-! ## The transform in frequency space -/

theorem rpow_neg_half_mul_pow {a : ℝ} (ha : 0 < a) (m : ℕ) :
    a ^ (-(m : ℝ) / 2) * a ^ m = a ^ ((m : ℝ) / 2) := by
  rw [← rpow_natCast, ← rpow_add ha]; ring_nf

/-- **The family of an inverse Fourier transform**: for `w = (2π)^{−m} ∫ e^{i⟨·, y⟩} k(y) dy`,
`w^{a,b}(x) = (2π)^{−m} ∫ e^{i⟨x, y⟩} e^{−i⟨b, y⟩} a^{m/2} k(ay) dy`, `a > 0`. -/
theorem cliffordWaveletFamily_of_fourierInv {w k : E → V}
    (hw : ∀ x, w x = ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, Complex.exp (Complex.I * ⟪x, y⟫) • k y) {a : ℝ} (ha : 0 < a)
    (b x : E) :
    cliffordWaveletFamily w a b x = ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, Complex.exp (Complex.I * ⟪x, y⟫) •
      (Complex.exp (-(Complex.I * ⟪b, y⟫)) • (a ^ ((m : ℝ) / 2)) • k (a • y)) := by
  rw [cliffordWaveletFamily, hw]
  have hc := Measure.integral_comp_smul (volume : Measure E)
    (fun y => Complex.exp (Complex.I * ⟪a⁻¹ • (x - b), y⟫) • k y) a
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 (pow_pos ha m))] at hc
  have hpt : (fun y : E => Complex.exp (Complex.I * ⟪a⁻¹ • (x - b), a • y⟫) • k (a • y)) =
      fun y => Complex.exp (Complex.I * ⟪x - b, y⟫) • k (a • y) := funext fun y => by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  rw [hpt] at hc
  have he : ∫ y, Complex.exp (Complex.I * ⟪a⁻¹ • (x - b), y⟫) • k y =
      (a ^ m : ℝ) • ∫ y, Complex.exp (Complex.I * ⟪x - b, y⟫) • k (a • y) := by
    rw [hc, smul_smul, mul_inv_cancel₀ (pow_pos ha m).ne', one_smul]
  have hin : (fun y : E => Complex.exp (Complex.I * ⟪x, y⟫) •
      (Complex.exp (-(Complex.I * ⟪b, y⟫)) • (a ^ ((m : ℝ) / 2)) • k (a • y))) =
      fun y => (a ^ ((m : ℝ) / 2)) • (Complex.exp (Complex.I * ⟪x - b, y⟫) • k (a • y)) := funext fun y => by
    rw [smul_comm (Complex.exp (-(Complex.I * ⟪b, y⟫))) (a ^ ((m : ℝ) / 2)),
      smul_comm (Complex.exp (Complex.I * ⟪x, y⟫)) (a ^ ((m : ℝ) / 2)), smul_smul, ← Complex.exp_add, inner_sub_left]
    congr 3
    push_cast; ring
  rw [he, hin, integral_smul, smul_comm _ ((2 * π) ^ m : ℝ)⁻¹, smul_smul, smul_smul, mul_assoc,
    rpow_neg_half_mul_pow ha, ← smul_smul]

/-- **The transform in frequency space**: for `w = (2π)^{−m} ∫ e^{i⟨·, y⟩} k(y) dy`, `k` integrable,
and Schwartz `f`, `T_w f(a, b) = (2π)^{−m} ⟨ŵ^{a,b}, f̂⟩ = (2π)^{−m} ∫ (e^{−i⟨b, y⟩} a^{m/2} k(ay))† f̂(y) dy`. -/
theorem cliffordWaveletTransform_of_fourierInv {w k : E → V} (hk : Integrable k) (hkm : Measurable k)
    (hw : ∀ x, w x = ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, Complex.exp (Complex.I * ⟪x, y⟫) • k y) (f : 𝓢(E, V))
    {a : ℝ} (ha : 0 < a) (b : E) :
    cliffordWaveletTransform w f a b = ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, cliffordPairingC m
      (Complex.exp (-(Complex.I * ⟪b, y⟫)) • (a ^ ((m : ℝ) / 2)) • k (a • y)) (cliffordHat f y) := by
  set K : E → V := fun y => Complex.exp (-(Complex.I * ⟪b, y⟫)) • (a ^ ((m : ℝ) / 2)) • k (a • y)
  have hKm : Measurable K := by
    refine ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id))).neg).measurable).smul ?_
    exact (hkm.comp (measurable_const_smul a)).const_smul (a ^ ((m : ℝ) / 2))
  have hK : Integrable K := by
    refine Integrable.mono' ((hk.comp_smul ha.ne').norm.const_mul (a ^ ((m : ℝ) / 2))) hKm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos ha _), Complex.norm_exp]
    simp
  have hf : Integrable (f : E → V) := f.integrable
  set L := cliffordCoordMulL m
  have hfam : ∀ x, cliffordWaveletFamily w a b x = ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, Complex.exp (Complex.I * ⟪x, y⟫) • K y :=
    cliffordWaveletFamily_of_fourierInv hw ha b
  have hdK : Measurable fun y => cliffordDagger m (K y) := (cliffordDaggerCLE m).continuous.measurable.comp hKm
  have hpt : ∀ x, cliffordPairingC m (cliffordWaveletFamily w a b x) (f x) =
      ((2 * π) ^ m : ℝ)⁻¹ • ∫ y, Complex.exp (-(Complex.I * ⟪x, y⟫)) • L (cliffordDagger m (K y)) (f x) := by
    intro x
    have hi : Integrable fun y => Complex.exp (-(Complex.I * ⟪x, y⟫)) • cliffordDagger m (K y) :=
      Integrable.mono' hK.norm (((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))).neg).aestronglyMeasurable).smul
        hdK.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_smul, Complex.norm_exp, norm_cliffordDagger]; simp)
    have hdag : cliffordDagger m (∫ y, Complex.exp (Complex.I * ⟪x, y⟫) • K y) =
        ∫ y, Complex.exp (-(Complex.I * ⟪x, y⟫)) • cliffordDagger m (K y) := by
      rw [cliffordDagger_integral]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only
      rw [cliffordDagger_smul, ← Complex.exp_conj]
      congr 2
      simp [Complex.conj_ofReal]
    rw [cliffordPairingC_apply, hfam x, map_smul, hdag]
    change L ((((2 * π) ^ m : ℝ)⁻¹) • _) (f x) = _
    rw [ContinuousLinearMap.map_smul_of_tower, smul_apply, ← ContinuousLinearMap.flip_apply,
      ← (L.flip (f x)).integral_comp_comm hi]
    simp [map_smul]
  have hint : Integrable (fun p : E × E => Complex.exp (-(Complex.I * ⟪p.1, p.2⟫)) •
      L (cliffordDagger m (K p.2)) (f p.1)) ((volume : Measure E).prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : E × E => Complex.exp (-(Complex.I * ⟪p.1, p.2⟫)) •
        L (cliffordDagger m (K p.2)) (f p.1)) ((volume : Measure E).prod volume) := by
      refine ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_fst.inner continuous_snd))).neg).aestronglyMeasurable).smul ?_
      exact (L.continuous₂.measurable.comp ((hdK.comp measurable_snd).prodMk
        (f.continuous.measurable.comp measurable_fst))).aestronglyMeasurable
    refine Integrable.mono' ((hf.norm.mul_prod hK.norm).const_mul ‖L‖) hmeas
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_smul, Complex.norm_exp]
    simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, neg_zero, Real.exp_zero, one_mul]
    calc ‖L (cliffordDagger m (K p.2)) (f p.1)‖ ≤ ‖L‖ * ‖cliffordDagger m (K p.2)‖ * ‖f p.1‖ := L.le_opNorm₂ _ _
      _ = ‖L‖ * (‖f p.1‖ * ‖K p.2‖) := by rw [norm_cliffordDagger]; ring
  rw [cliffordWaveletTransform]
  simp_rw [hpt]
  rw [integral_smul]
  congr 1
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change _ = L (cliffordDagger m (K y)) (cliffordHat f y)
  rw [cliffordHat, ← (L (cliffordDagger m (K y))).integral_comp_comm (integrable_cexp_smul f y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_smul]

/-! ## The Clifford–Bessel CWT -/

variable (m) in
/-- The weight `χ_{1/a≤ρ≤α/a} ρ^{1−m}` of the transforms. -/
def besselShell (α a : ℝ) (y : E) : ℝ :=
  indicator {y : E | a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a} (fun y => ‖y‖ ^ (1 - (m : ℝ))) y

theorem cliffordDagger_oneSubIVec (u : E) : cliffordDagger m (oneSubIVec u) = oneSubIVec u := by
  rw [oneSubIVec, map_sub, cliffordDagger_cliffordC, cliffordConj_one, cliffordDagger_smul, cliffordDagger_cliffordC,
    euclideanVec, cliffordConj_ι, map_neg, smul_neg, sub_neg_eq_add, Complex.conj_I, neg_smul, sub_eq_add_neg]

/-- `ψ̂_α(ay) = (2π)^{m/2} a^{1−m} χ_{1/a≤ρ≤α/a} ρ^{1−m} (1 − iξ)`. -/
theorem besselWaveletHat_smul_eq {α a : ℝ} (ha : 0 < a) (y : E) :
    besselWaveletHat m α (a • y) =
      ((2 * π) ^ ((m : ℝ) / 2) * a ^ (1 - (m : ℝ)) * besselShell m α a y) • oneSubIVec (‖y‖⁻¹ • y) := by
  have hn : ‖a • y‖ = a * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  by_cases h : a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a
  · have hy0 : 0 < ‖y‖ := lt_of_lt_of_le (inv_pos.2 ha) h.1
    have h' : 1 ≤ ‖a • y‖ ∧ ‖a • y‖ ≤ α := by
      rw [hn]; constructor
      · rw [← inv_mul_le_iff₀ ha, mul_one]; exact h.1
      · rw [← le_div_iff₀' ha]; exact h.2
    rw [besselWaveletHat, indicator_of_mem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) h', besselShell,
      indicator_of_mem (s := {y : E | a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a}) h, hn, mul_rpow ha.le hy0.le, smul_smul,
      show (a * ‖y‖)⁻¹ * a = ‖y‖⁻¹ by field_simp]
    congr 1
    ring
  · have h' : ¬(1 ≤ ‖a • y‖ ∧ ‖a • y‖ ≤ α) := by
      rw [hn]; intro h''; apply h; constructor
      · rw [← inv_mul_le_iff₀ ha, mul_one] at h''; exact h''.1
      · rw [← le_div_iff₀' ha] at h''; exact h''.2
    rw [besselWaveletHat, indicator_of_notMem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) h', besselShell,
      indicator_of_notMem (s := {y : E | a⁻¹ ≤ ‖y‖ ∧ ‖y‖ ≤ α / a}) h, mul_zero, zero_smul]

theorem two_pi_rpow_identity {a : ℝ} (ha : 0 < a) :
    ((2 * π) ^ m : ℝ)⁻¹ * a ^ ((m : ℝ) / 2) * ((2 * π) ^ ((m : ℝ) / 2) * a ^ (1 - (m : ℝ))) =
      (2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2) := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  rw [← rpow_natCast, show (2 * π) ^ (-((m : ℝ) / 2)) = ((2 * π) ^ (m : ℝ))⁻¹ * (2 * π) ^ ((m : ℝ) / 2) by
      rw [← rpow_neg h2.le, ← rpow_add h2]; ring_nf,
    show a ^ (1 - (m : ℝ) / 2) = a ^ ((m : ℝ) / 2) * a ^ (1 - (m : ℝ)) by rw [← rpow_add ha]; ring_nf]
  ring

/-- **The Clifford–Bessel CWT in frequency space** [BS02, §6]: for Schwartz `f`, `a > 0`,
`F(a, b, s) = ⟨ψ_α^{a,b,s}, f⟩ = (2π)^{−m/2} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} (1 − iξ)/ρ^{m−1} f̂(y) dy`,
independent of `s`. -/
theorem cliffordSpinWaveletTransform_besselWaveletC (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (f : 𝓢(E, V))
    {a : ℝ} (ha : 0 < a) (b : E) (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinWaveletTransform (besselWaveletC m α) f a b s =
      ((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2)) • ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) •
        (besselShell m α a y • cliffordCoordMul (oneSubIVec (‖y‖⁻¹ • y)) (cliffordHat f y)) := by
  have hpt : ∀ y : E, cliffordPairingC m (Complex.exp (-(Complex.I * ⟪b, y⟫)) • (a ^ ((m : ℝ) / 2)) •
      besselWaveletHat m α (a • y)) (cliffordHat f y) =
      (a ^ ((m : ℝ) / 2) * ((2 * π) ^ ((m : ℝ) / 2) * a ^ (1 - (m : ℝ)))) • (Complex.exp (Complex.I * ⟪b, y⟫) •
        (besselShell m α a y • cliffordCoordMul (oneSubIVec (‖y‖⁻¹ • y)) (cliffordHat f y))) := by
    intro y
    have hc : (starRingEnd ℂ) (-(Complex.I * ⟪b, y⟫)) = Complex.I * ⟪b, y⟫ := by simp [Complex.conj_ofReal]
    rw [besselWaveletHat_smul_eq ha, cliffordPairingC_apply, cliffordDagger_smul, map_smul, map_smul,
      cliffordDagger_oneSubIVec, ← Complex.exp_conj, hc,
      ← Complex.coe_smul (a ^ ((m : ℝ) / 2)),
      ← Complex.coe_smul ((2 * π) ^ ((m : ℝ) / 2) * a ^ (1 - (m : ℝ)) * besselShell m α a y), smul_smul, smul_smul,
      ← Complex.coe_smul (besselShell m α a y),
      ← Complex.coe_smul (a ^ ((m : ℝ) / 2) * ((2 * π) ^ ((m : ℝ) / 2) * a ^ (1 - (m : ℝ))))]
    change cliffordCoordMulL m _ _ = _ • _ • _ • cliffordCoordMulL m _ _
    rw [map_smul, smul_apply, smul_smul, smul_smul]
    congr 1
    push_cast; ring
  rw [cliffordSpinWaveletTransform, cliffordSpinRotate_besselWaveletC hm,
    cliffordWaveletTransform_of_fourierInv (integrable_besselWaveletHat hm α) (measurable_besselWaveletHat α)
      (besselWaveletC_eq_integral hm hα) f ha b]
  simp_rw [hpt]
  rw [integral_smul, smul_smul, ← two_pi_rpow_identity ha]
  congr 1
  ring

/-! ## The kernel, the twin transforms and the complete transform -/

/-- **The Clifford–Bessel CWT has a non-trivial kernel** [BS02, §6]: if `(1 − iξ) f̂ = 0`, i.e.
`f = P⁺f`, then `F(a, b, s) = 0`. -/
theorem cliffordSpinWaveletTransform_besselWaveletC_eq_zero (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) {f : 𝓢(E, V)}
    (hf : ∀ y : E, cliffordCoordMul (oneSubIVec (‖y‖⁻¹ • y)) (cliffordHat f y) = 0) {a : ℝ} (ha : 0 < a) (b : E)
    (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinWaveletTransform (besselWaveletC m α) f a b s = 0 := by
  rw [cliffordSpinWaveletTransform_besselWaveletC hm hα f ha b s]
  simp [hf]

variable (m) in
/-- **The Clifford–Heaviside symbols** `½(1 ± iξ)` of `P^±` [BS02, §2]. -/
def heavisideC (σ : ℝ) (u : E) : V := (1 / 2 : ℂ) • (cliffordC m 1 + (σ : ℂ) • (Complex.I • cliffordC m (euclideanVec u)))

theorem oneSubIVec_eq_two_smul_heavisideC (u : E) : oneSubIVec u = (2 : ℂ) • heavisideC m (-1) u := by
  rw [heavisideC, oneSubIVec]
  push_cast
  module

theorem heavisideC_add (u : E) : heavisideC m 1 u + heavisideC m (-1) u = cliffordC m 1 := by
  rw [heavisideC, heavisideC]
  push_cast
  module

theorem heavisideC_sub (u : E) :
    heavisideC m 1 u - heavisideC m (-1) u = Complex.I • cliffordC m (euclideanVec u) := by
  rw [heavisideC, heavisideC]
  push_cast
  module

variable (m) in
/-- **The twin transforms** `F^±(a, b, s) = (2π)^{−m/2} a^{1−m/2} ∫ e^{i⟨b, y⟩} χ_{1/a≤ρ≤α/a} ρ^{1−m}
(P^±f)^(y) dy` [BS02, §6], `σ = ±1`; independent of `s`. -/
def besselTwinTransform (σ α : ℝ) (f : E → V) (a : ℝ) (b : E) (_s : spinGroup (euclideanQuadraticForm m)) : V :=
  ((2 * π) ^ (-((m : ℝ) / 2)) * a ^ (1 - (m : ℝ) / 2)) • ∫ y, Complex.exp (Complex.I * ⟪b, y⟫) •
    (besselShell m α a y • cliffordCoordMul (heavisideC m σ (‖y‖⁻¹ • y)) (cliffordHat f y))

/-- **`F = 2F⁻`** [BS02, §6]: the Clifford–Bessel CWT is twice the twin transform of `P⁻f`. -/
theorem cliffordSpinWaveletTransform_besselWaveletC_eq_two_smul (hm : 1 ≤ m) {α : ℝ} (hα : 1 ≤ α) (f : 𝓢(E, V))
    {a : ℝ} (ha : 0 < a) (b : E) (s : spinGroup (euclideanQuadraticForm m)) :
    cliffordSpinWaveletTransform (besselWaveletC m α) f a b s = (2 : ℂ) • besselTwinTransform m (-1) α f a b s := by
  have hpt : ∀ y : E, Complex.exp (Complex.I * ⟪b, y⟫) •
      (besselShell m α a y • cliffordCoordMul (oneSubIVec (‖y‖⁻¹ • y)) (cliffordHat f y)) =
      (2 : ℂ) • (Complex.exp (Complex.I * ⟪b, y⟫) •
        (besselShell m α a y • cliffordCoordMul (heavisideC m (-1) (‖y‖⁻¹ • y)) (cliffordHat f y))) := fun y => by
    rw [oneSubIVec_eq_two_smul_heavisideC]
    change _ • _ • cliffordCoordMulL m _ _ = (2 : ℂ) • _ • _ • cliffordCoordMulL m _ _
    rw [map_smul, smul_apply, smul_comm (besselShell m α a y) (2 : ℂ), smul_comm (Complex.exp _) (2 : ℂ)]
  rw [cliffordSpinWaveletTransform_besselWaveletC hm hα f ha b s, besselTwinTransform]
  simp_rw [hpt]
  rw [integral_smul, smul_comm (2 : ℂ)]

variable (m) in
/-- **`Ψ̂_α(y) = (2π)^{m/2} χ_{1≤ρ≤α} ρ^{1−m}`** [BS02, §7], in `ℂ_m`. -/
def besselWaveletScalarHat (α : ℝ) (y : E) : V :=
  indicator {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α} (fun y => ((2 * π) ^ ((m : ℝ) / 2) * ‖y‖ ^ (1 - (m : ℝ))) • cliffordC m 1) y

variable (m) in
/-- **`Ψ̃̂_α(y) = (2π)^{m/2} χ_{1≤ρ≤α} iξ/ρ^{m−1}`** [BS02, §7], in `ℂ_m`. -/
def besselWaveletVectorHat (α : ℝ) (y : E) : V :=
  indicator {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}
    (fun y => ((2 * π) ^ ((m : ℝ) / 2) * ‖y‖ ^ (1 - (m : ℝ))) • (Complex.I • cliffordC m (euclideanVec (‖y‖⁻¹ • y)))) y

theorem besselWaveletHat_neg (α : ℝ) (y : E) :
    besselWaveletHat m α (-y) = indicator {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}
      (fun y => ((2 * π) ^ ((m : ℝ) / 2) * ‖y‖ ^ (1 - (m : ℝ))) • oneAddIVec (‖y‖⁻¹ • y)) y := by
  by_cases h : 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α
  · rw [besselWaveletHat, indicator_of_mem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) (by simpa using h),
      indicator_of_mem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) h, norm_neg, smul_neg, oneSubIVec_neg]
  · rw [besselWaveletHat, indicator_of_notMem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) (by simpa using h),
      indicator_of_notMem (s := {y : E | 1 ≤ ‖y‖ ∧ ‖y‖ ≤ α}) h]

end CliffordAnalysis
