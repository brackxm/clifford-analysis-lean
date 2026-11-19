/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The one-dimensional continuous wavelet transform and the admissibility condition

[BDeSSqh, §5.1] recalls the one-dimensional continuous wavelet transform
`L(a, b) = ∫ \overline{g^{a,b}}(x) L(x) dx` with the dilated translates
`g^{a,b}(x) = a^{−1/2} g((x − b)/a)`, `a > 0`, `b ∈ ℝ`, of a mother wavelet `g` subject to the
admissibility condition `C_g = ∫ |ĝ(ξ)|²/|ξ| dξ < ∞`, `ĝ(ξ) = ∫ e^{−iξx} g(x) dx`, and states:
"In the case where `g` is also `L₁`, this admissibility condition implies that `g` has mean value
zero, is oscillating and decays to zero at infinity."

## Main results

* `waveletFourier`, the Fourier transform `ĝ(ξ) = ∫ e^{−iξx} g(x) dx`, continuous for `g ∈ L¹`
  (`continuous_waveletFourier`), with `ĝ(0) = ∫ g` (`waveletFourier_zero`);
* `waveletDilateTranslate` (`g^{a,b}`), `continuousWaveletTransform` (`L(a, b)`),
  `WaveletAdmissible` (`|ĝ(ξ)|²/|ξ|` integrable) and `waveletAdmissibilityConst` (`C_g`);
* `integral_eq_zero_of_waveletAdmissible`: an admissible `g ∈ L¹` has mean value zero;
* `exists_pos_neg_of_integral_eq_zero`, `exists_pos_neg_of_waveletAdmissible`: a real
  `g ∈ L¹` of mean value zero, not a.e. zero, takes positive values and negative values on sets
  of positive measure ("oscillating");
* `tendsto_integral_norm_abs_gt`: `∫_{|x|>R} |g| → 0` as `R → ∞` for every `g ∈ L¹`.

## Reading of the source

"Mean value zero" is `∫ g = 0`.  "Oscillating" is read for real `g`: `g` takes both signs on sets
of positive measure.  "Decays to zero at infinity" is read in the `L¹` sense, `∫_{|x|>R} |g| → 0`;
this holds for every `g ∈ L¹`, without the admissibility condition, and a pointwise decay
`g(x) → 0` does not follow from `g ∈ L¹` with the admissibility condition alone.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology

namespace ClassicalAnalysis

/-- **The Fourier transform** of [BDeSSqh, §5.1], `ĝ(ξ) = ∫ e^{−iξx} g(x) dx`. -/
def waveletFourier (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-(Complex.I * ξ * x)) * g x

/-- The dilated translate `g^{a,b}(x) = a^{−1/2} g((x − b)/a)` of a mother wavelet `g`
[BDeSSqh, §5.1]. -/
def waveletDilateTranslate (g : ℝ → ℂ) (a b x : ℝ) : ℂ :=
  ((√a)⁻¹ : ℝ) • g ((x - b) / a)

/-- **The continuous wavelet transform** `L(a, b) = ∫ \overline{g^{a,b}}(x) L(x) dx`
[BDeSSqh, §5.1]. -/
def continuousWaveletTransform (g L : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ x, (starRingEnd ℂ) (waveletDilateTranslate g a b x) * L x

/-- **The admissibility condition** `C_g = ∫ |ĝ(ξ)|²/|ξ| dξ < ∞` [BDeSSqh, §5.1]: the
nonnegative integrand is integrable. -/
def WaveletAdmissible (g : ℝ → ℂ) : Prop :=
  Integrable fun ξ : ℝ => ‖waveletFourier g ξ‖ ^ 2 / |ξ|

/-- **The admissibility constant** `C_g = ∫ |ĝ(ξ)|²/|ξ| dξ` [BDeSSqh, §5.1]. -/
def waveletAdmissibilityConst (g : ℝ → ℂ) : ℝ :=
  ∫ ξ : ℝ, ‖waveletFourier g ξ‖ ^ 2 / |ξ|

/-- `ĝ(0) = ∫ g`. -/
theorem waveletFourier_zero (g : ℝ → ℂ) : waveletFourier g 0 = ∫ x, g x := by
  simp [waveletFourier]

/-- The Fourier transform of an integrable function is continuous. -/
theorem continuous_waveletFourier {g : ℝ → ℂ} (hg : Integrable g) :
    Continuous (waveletFourier g) := by
  refine continuous_of_dominated (bound := fun x => ‖g x‖) (fun ξ => ?_) (fun ξ => ?_) hg.norm ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hg.1
  · exact Eventually.of_forall fun x => by rw [norm_mul, Complex.norm_exp]; simp
  · exact Eventually.of_forall fun x => by fun_prop

/-- **[BDeSSqh, §5.1]**, mean value zero: an admissible `g ∈ L¹` has `∫ g = 0`.  Otherwise
`|ĝ(ξ)|² ≥ c > 0` near `0` and `|ĝ(ξ)|²/|ξ| ≥ c/|ξ|` is not integrable there. -/
theorem integral_eq_zero_of_waveletAdmissible {g : ℝ → ℂ} (hg : Integrable g)
    (hC : WaveletAdmissible g) : ∫ x, g x = 0 := by
  by_contra h0
  set c := ‖waveletFourier g 0‖ ^ 2 with hc
  have hc0 : 0 < c := by rw [hc, waveletFourier_zero]; positivity
  have hcont : Continuous fun ξ => ‖waveletFourier g ξ‖ ^ 2 :=
    ((continuous_waveletFourier hg).norm).pow 2
  have hev : ∀ᶠ ξ in 𝓝 (0 : ℝ), c / 2 < ‖waveletFourier g ξ‖ ^ 2 :=
    hcont.continuousAt.eventually (lt_mem_nhds (by linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := ε / 2
  have hδ : 0 < δ := by positivity
  have hint : IntegrableOn (fun ξ : ℝ => ξ⁻¹) (Ioc 0 δ) := by
    refine ((hC.integrableOn (s := Ioc 0 δ)).const_mul (2 / c)).mono' ?_ ?_
    · exact (measurable_inv.aestronglyMeasurable)
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun ξ hξ => ?_
      have hξ0 : 0 < ξ := hξ.1
      have hd : dist ξ 0 < ε := by
        have : ξ ≤ ε / 2 := hξ.2
        rw [Real.dist_eq, sub_zero, abs_of_pos hξ0]; linarith
      have hb := hball hd
      have h1 : 1 ≤ 2 / c * ‖waveletFourier g ξ‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc0]; linarith
      calc ‖ξ⁻¹‖ = 1 * ξ⁻¹ := by rw [Real.norm_eq_abs, abs_inv, abs_of_pos hξ0, one_mul]
        _ ≤ (2 / c * ‖waveletFourier g ξ‖ ^ 2) * ξ⁻¹ := by gcongr
        _ = 2 / c * (‖waveletFourier g ξ‖ ^ 2 / |ξ|) := by rw [abs_of_pos hξ0]; ring
  have hii : IntervalIntegrable (fun ξ : ℝ => ξ⁻¹) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).2 hint
  rcases intervalIntegrable_inv_iff.1 hii with h | h
  · exact hδ.ne h
  · exact h (Set.left_mem_uIcc)

/-- **[BDeSSqh, §5.1]**, oscillating: a real `g ∈ L¹` with `∫ g = 0`, not a.e. zero, takes
positive values and negative values on sets of positive measure. -/
theorem exists_pos_neg_of_integral_eq_zero {g : ℝ → ℝ} (hg : Integrable g) (h0 : ∫ x, g x = 0)
    (hne : ¬ g =ᵐ[volume] 0) :
    0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} := by
  constructor
  · rw [pos_iff_ne_zero]
    intro hpos
    have hle : g ≤ᵐ[volume] 0 := by
      rw [EventuallyLE, ae_iff]
      simpa [not_le] using hpos
    have hn : 0 ≤ᵐ[volume] (-g) := hle.mono fun x hx => by simpa using hx
    have := (integral_eq_zero_iff_of_nonneg_ae hn hg.neg).1 (by
      rw [show (∫ x, (-g) x) = -∫ x, g x from integral_neg g, h0, neg_zero])
    exact hne (this.mono fun x hx => by simpa using hx)
  · rw [pos_iff_ne_zero]
    intro hneg
    have hn : 0 ≤ᵐ[volume] g := by
      rw [EventuallyLE, ae_iff]
      simpa [not_le] using hneg
    exact hne ((integral_eq_zero_iff_of_nonneg_ae hn hg).1 h0)

/-- **[BDeSSqh, §5.1]**: an admissible real `g ∈ L¹`, not a.e. zero, is oscillating. -/
theorem exists_pos_neg_of_waveletAdmissible {g : ℝ → ℝ} (hg : Integrable g)
    (hC : WaveletAdmissible fun x => (g x : ℂ)) (hne : ¬ g =ᵐ[volume] 0) :
    0 < volume {x | 0 < g x} ∧ 0 < volume {x | g x < 0} := by
  have h := integral_eq_zero_of_waveletAdmissible hg.ofReal hC
  rw [integral_ofReal, RCLike.ofReal_eq_zero] at h
  exact exists_pos_neg_of_integral_eq_zero hg h hne

/-- **[BDeSSqh, §5.1]**, decay at infinity in the `L¹` sense: `∫_{|x|>R} |g| → 0` as `R → ∞`,
for every `g ∈ L¹`. -/
theorem tendsto_integral_norm_abs_gt {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg : Integrable g) :
    Tendsto (fun R : ℝ => ∫ x in {x : ℝ | R < |x|}, ‖g x‖) atTop (𝓝 0) := by
  have hm : ∀ R : ℝ, MeasurableSet {x : ℝ | R < |x|} := fun R =>
    measurableSet_lt measurable_const continuous_abs.measurable
  simp_rw [← integral_indicator (hm _)]
  rw [← integral_zero ℝ ℝ]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
    (Eventually.of_forall fun R => (hg.norm.indicator (hm R)).1)
    (Eventually.of_forall fun R => Eventually.of_forall fun x => ?_) hg.norm
    (Eventually.of_forall fun x => ?_)
  · rw [Set.indicator]
    split_ifs <;> simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |x|] with R hR
    rw [Set.indicator_of_notMem (by simpa using hR)]

end ClassicalAnalysis
