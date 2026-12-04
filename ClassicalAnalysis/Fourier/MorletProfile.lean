/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.HermiteWavelet
public import ClassicalAnalysis.HermiteTransform.HermiteTransformBenchmark

/-!
# The Morlet profile `e^{iku} u e^{−u²/2}` on the line

Measured along the axis of a rod, the transforms of [BS02b, §4] with the Clifford–Morlet wavelet
of order one reduce to integrals of the profile `e^{iku} u e^{−u²/2}` (`morletProfile k`), the
wave number `k` the component of the rotated wave vector along the rod, over the parameter interval
of the rod after the substitution `u = (t − b)/a`.  This file collects these integrals:

* `integral_morletProfile` — `∫ e^{iku} u e^{−u²/2} du = ĝ(−k) = i√(2π) k e^{−k²/2}`, `ĝ` the
  Fourier transform of `g(u) = u e^{−u²/2}` (`waveletFourier_hermiteWavelet`);
* `integral_comp_sub_div_eq_smul`, `setIntegral_comp_sub_div`, `setIntegral_Ioi_comp_sub_div`,
  `setIntegral_Icc_comp_sub_div` — the substitution `u = (t − b)/a`, `a > 0`, on the line, a
  measurable set, a half-line and a segment;
* `tendsto_setIntegral_Ioi_atBot` — `∫_c^∞ F → ∫ F` as `c → −∞`, for integrable `F` (the limit `0` as
  `c → +∞` is mathlib's `tendsto_integral_Ioi_zero`);
* `setIntegral_Ioi_morletProfile_zero`, `intervalIntegral_morletProfile_zero` — at `k = 0`,
  `∫_c^∞ u e^{−u²/2} du = e^{−c²/2}` and `∫_c^d u e^{−u²/2} du = e^{−c²/2} − e^{−d²/2}`;
* `intervalIntegral_morletProfile_one_ne_zero` — `∫_{−1}^1 e^{iu} u e^{−u²/2} du ≠ 0`, its
  imaginary part `∫_{−1}^1 u sin u e^{−u²/2} du` being positive.

Classical. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Complex Filter Topology Set

namespace ClassicalAnalysis

/-! ## Substitution and tails on the line -/

section Line

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The substitution `u = (t − b)/a`**, `a > 0`, on a measurable set:
`∫_S F((t − b)/a) dt = a ∫_{a⁻¹(S − b)} F(u) du`. -/
theorem setIntegral_comp_sub_div (F : ℝ → G) {a : ℝ} (ha : 0 < a) (b : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) :
    ∫ t in S, F ((t - b) / a) = a • ∫ u in (fun u => a * u + b) ⁻¹' S, F u := by
  have hS' : MeasurableSet ((fun u => a * u + b) ⁻¹' S) := hS.preimage (by fun_prop)
  rw [← integral_indicator hS, ← integral_indicator hS']
  set k : ℝ → G := ((fun u => a * u + b) ⁻¹' S).indicator F
  have hk : ∀ t, S.indicator (fun t => F ((t - b) / a)) t = (fun t => k (t / a)) (t - b) := fun t => by
    have h : a * ((t - b) / a) + b = t := by field_simp; exact sub_add_cancel t b
    show _ = k ((t - b) / a)
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht]
      exact (indicator_of_mem (show (t - b) / a ∈ (fun u => a * u + b) ⁻¹' S by
        rw [mem_preimage, h]; exact ht) F).symm
    · rw [indicator_of_notMem ht]
      exact (indicator_of_notMem (show (t - b) / a ∉ (fun u => a * u + b) ⁻¹' S by
        rw [mem_preimage, h]; exact ht) F).symm
  simp_rw [hk]
  rw [integral_sub_right_eq_self (fun t => k (t / a)) b, Measure.integral_comp_div, abs_of_pos ha]

/-- The substitution `u = (t − b)/a` on the line: `∫ F((t − b)/a) dt = a ∫ F(u) du`, `a > 0`. -/
theorem integral_comp_sub_div_eq_smul (F : ℝ → G) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ t, F ((t - b) / a) = a • ∫ u, F u := by
  simpa only [Measure.restrict_univ, preimage_univ] using setIntegral_comp_sub_div F ha b MeasurableSet.univ

/-- The substitution `u = (t − b)/a` on the half-line `t > 0`: `∫_0^∞ F((t − b)/a) dt =
a ∫_{−b/a}^∞ F(u) du`. -/
theorem setIntegral_Ioi_comp_sub_div (F : ℝ → G) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ t in Ioi 0, F ((t - b) / a) = a • ∫ u in Ioi (-b / a), F u := by
  rw [setIntegral_comp_sub_div F ha b measurableSet_Ioi]
  congr 3
  ext u
  simp only [mem_preimage, mem_Ioi, div_lt_iff₀ ha]
  constructor <;> intro h <;> linarith

/-- The substitution `u = (t − b)/a` on the segment `[−1, 1]`: `∫_{−1}^1 F((t − b)/a) dt =
a ∫_{(−1−b)/a}^{(1−b)/a} F(u) du`. -/
theorem setIntegral_Icc_comp_sub_div (F : ℝ → G) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ t in Icc (-1) 1, F ((t - b) / a) = a • ∫ u in (-1 - b) / a..(1 - b) / a, F u := by
  rw [setIntegral_comp_sub_div F ha b measurableSet_Icc,
    intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith) ha.le), ← integral_Icc_eq_integral_Ioc]
  congr 3
  ext u
  simp only [mem_preimage, mem_Icc, div_le_iff₀ ha, le_div_iff₀ ha]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- `∫_c^∞ F → ∫ F` as `c → −∞`, for integrable `F`. -/
theorem tendsto_setIntegral_Ioi_atBot {F : ℝ → G} (hF : Integrable F) :
    Tendsto (fun c => ∫ x in Ioi c, F x) atBot (𝓝 (∫ x, F x)) := by
  simp_rw [← integral_indicator measurableSet_Ioi]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖)
    (Eventually.of_forall fun c => hF.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun c => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
    hF.norm (Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_lt_atBot x] with c hc
  rw [indicator_of_mem (show x ∈ Ioi c from hc)]

end Line

/-! ## The Morlet profile -/

/-- **The Morlet profile** `e^{iku} u e^{−u²/2}`. -/
def morletProfile (k u : ℝ) : ℂ := cexp (k * u * I) * ((u * rexp (-(u ^ 2) / 2) : ℝ) : ℂ)

/-- `u e^{−u²/2}` is the Hermite wavelet `ψ₁` of the line. -/
theorem hermiteWavelet_one (u : ℝ) : hermiteWavelet 1 u = u * rexp (-(u ^ 2) / 2) := by
  simp [hermiteWavelet, mul_comm]

theorem continuous_morletProfile (k : ℝ) : Continuous (morletProfile k) := by
  unfold morletProfile; fun_prop

theorem norm_morletProfile (k u : ℝ) : ‖morletProfile k u‖ = |u * rexp (-(u ^ 2) / 2)| := by
  rw [morletProfile, norm_mul, show (k : ℂ) * u * I = ((k * u : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem integrable_morletProfile (k : ℝ) : Integrable (morletProfile k) := by
  have h : Integrable fun u : ℝ => |u * rexp (-(u ^ 2) / 2)| := by
    simpa only [hermiteWavelet_one] using (integrable_hermiteWavelet 1).abs
  exact h.mono' (continuous_morletProfile k).aestronglyMeasurable
    (Eventually.of_forall fun u => (norm_morletProfile k u).le)

/-- **`∫ e^{iku} u e^{−u²/2} du = ĝ(−k) = i√(2π) k e^{−k²/2}`**, `ĝ` the Fourier transform of
`g(u) = u e^{−u²/2}`. -/
theorem integral_morletProfile (k : ℝ) :
    ∫ u, morletProfile k u = waveletFourier (fun u => ((u * rexp (-(u ^ 2) / 2) : ℝ) : ℂ)) (-k) ∧
      ∫ u, morletProfile k u = I * √(2 * π) * k * rexp (-(k ^ 2) / 2) := by
  have h1 : ∫ u, morletProfile k u = waveletFourier (fun u => ((u * rexp (-(u ^ 2) / 2) : ℝ) : ℂ)) (-k) := by
    rw [waveletFourier]
    congr 1; funext u
    rw [morletProfile]; congr 2; push_cast; ring
  refine ⟨h1, ?_⟩
  rw [h1, show (fun u : ℝ => ((u * rexp (-(u ^ 2) / 2) : ℝ) : ℂ)) = fun u => (hermiteWavelet 1 u : ℂ) from
    funext fun u => by rw [hermiteWavelet_one], waveletFourier_hermiteWavelet, neg_sq]
  push_cast
  ring

/-- At `k = 0`: `∫_c^∞ u e^{−u²/2} du = e^{−c²/2}`. -/
theorem setIntegral_Ioi_morletProfile_zero (c : ℝ) :
    ∫ u in Ioi c, morletProfile 0 u = rexp (-(c ^ 2) / 2) := by
  have h := integral_Ioi_sub_mul_exp_neg_sub_sq_div (Real.sqrt_pos.2 two_pos) c 0
  simp only [sub_zero, Real.sq_sqrt zero_le_two] at h
  have h2 : (fun u : ℝ => morletProfile 0 u) = fun u => ((u * rexp (-u ^ 2 / 2) : ℝ) : ℂ) := by
    funext u; simp [morletProfile, neg_div]
  rw [h2, integral_complex_ofReal, h]
  norm_num [neg_div]

/-- At `k = 0`: `∫_c^d u e^{−u²/2} du = e^{−c²/2} − e^{−d²/2}`. -/
theorem intervalIntegral_morletProfile_zero (c d : ℝ) :
    ∫ u in c..d, morletProfile 0 u = rexp (-(c ^ 2) / 2) - rexp (-(d ^ 2) / 2) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u => -rexp (-(u ^ 2) / 2)) (u * rexp (-(u ^ 2) / 2)) u := fun u => by
    have := ((((hasDerivAt_id' u).fun_pow 2).fun_neg.div_const 2).exp).fun_neg
    convert this using 1
    simp; ring
  have h2 : (fun u : ℝ => morletProfile 0 u) = fun u => ((u * rexp (-(u ^ 2) / 2) : ℝ) : ℂ) := by
    funext u; simp [morletProfile]
  rw [h2, intervalIntegral.integral_ofReal, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((continuous_id.mul (by fun_prop)).intervalIntegrable c d)]
  push_cast
  ring

/-- **`∫_{−1}^1 e^{iu} u e^{−u²/2} du ≠ 0`**: its imaginary part `∫_{−1}^1 u sin u e^{−u²/2} du` is
positive. -/
theorem intervalIntegral_morletProfile_one_ne_zero : ∫ u in (-1 : ℝ)..1, morletProfile 1 u ≠ 0 := by
  set f : ℝ → ℝ := fun u => Real.sin u * (u * rexp (-(u ^ 2) / 2))
  have hf : Continuous f := by fun_prop
  have him : (∫ u in (-1 : ℝ)..1, morletProfile 1 u).im = ∫ u in (-1 : ℝ)..1, f u := by
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((continuous_morletProfile 1).intervalIntegrable _ _)]
    congr 1; funext u
    rw [Complex.imCLM_apply]
    simp only [morletProfile, f, Complex.ofReal_one, one_mul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add]
    rw [show (u : ℂ) * I = ((u : ℝ) : ℂ) * I from rfl, Complex.exp_ofReal_mul_I_im]
  have hneg : 0 ≤ ∫ u in (-1 : ℝ)..0, f u := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun u hu => ?_
    have hs : Real.sin u ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hu.2 (by linarith [hu.1, Real.two_le_pi])
    have : u * rexp (-(u ^ 2) / 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu.2 (Real.exp_pos _).le
    exact mul_nonneg_of_nonpos_of_nonpos hs this
  have hpos : 0 < ∫ u in (0 : ℝ)..1, f u := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hf.intervalIntegrable _ _) (fun u hu => ?_) zero_lt_one
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.two_le_pi]))
      (mul_pos hu.1 (Real.exp_pos _))
  intro h0
  have h := him
  rw [h0, Complex.zero_im, ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-1) 0)
    (hf.intervalIntegrable 0 1)] at h
  linarith

end ClassicalAnalysis
