/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.MehlerFormula


/-!
# Positivity and the sharp `L² → L^∞` bound of the oscillator semigroup

From Mehler's kernel and the Chapman–Kolmogorov equation (`ClassicalAnalysis/Gaussian/MehlerFormula.lean`):

* `mehlerKernel_pos`, `oscillatorSemigroup_nonneg` — `Mₜ > 0`, so **`e^{−tH}` preserves positivity**:
  `F ≥ 0` a.e. gives `e^{−tH} F ≥ 0` a.e.;
* `norm_mehlerKernelLp_sq` — `‖Mₜ(x, ·)‖₂² = M₂ₜ(x, x)`;
* `mehlerKernel_diag_le` — `Mₜ(x, x) ≤ Mₜ(0, 0)`;
* `ae_abs_oscillatorSemigroup_le_sqrt` — **`|(e^{−tH} F)(x)| ≤ √(M₂ₜ(0, 0)) ‖F‖₂`** a.e.,
  `M₂ₜ(0, 0) = e^{−2t} (π (1 − e^{−8t}))^{−1/2}`, sharpening `ClassicalAnalysis/Gaussian/OscillatorUltracontractive.lean`;
* `sqrt_mehlerKernel_le_of_ae_abs_oscillatorSemigroup_le` — **the constant is sharp**: any `C` with
  `|(e^{−tH} F)(x)| ≤ C ‖F‖₂` a.e. for every `F` has `C ≥ √(M₂ₜ(0, 0))`, by `F = Mₜ(0, ·)`, for
  which `e^{−tH} F = M₂ₜ(·, 0)` is continuous with `M₂ₜ(0, 0) = √(M₂ₜ(0, 0)) ‖F‖₂`;
* `tendsto_exp_mul_mehlerKernel` — **decay onto the ground state**: `eᵗ Mₜ(x, y) → π^{−1/2} e^{−(x² + y²)/2}`
  as `t → ∞`, the kernel of the projection onto `h₀`, and so (`tendsto_exp_mul_integral_mehlerKernel_mul`)
  `eᵗ (e^{−tH} F)(x) → ⟪h₀, F⟫/√π · h₀(x)` at every `x`, for the continuous representative.

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology

namespace ClassicalAnalysis

theorem mehlerKernel_pos {t : ℝ} (ht : 0 < t) (x y : ℝ) : 0 < mehlerKernel t x y := by
  have ha : rexp (-(2 * t)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hb : 0 < 1 - rexp (-(2 * t)) ^ 2 := by nlinarith [Real.exp_pos (-(2 * t))]
  unfold mehlerKernel
  have : 0 < √(π * (1 - rexp (-(2 * t)) ^ 2)) := Real.sqrt_pos.2 (by positivity)
  positivity

/-- **`e^{−tH}` preserves positivity**: `F ≥ 0` a.e. implies `e^{−tH} F ≥ 0` a.e., `t > 0`, Mehler's
kernel being positive. -/
theorem oscillatorSemigroup_nonneg {t : ℝ} (ht : 0 < t) {F : Lp ℝ 2 (volume : Measure ℝ)}
    (hF : 0 ≤ᵐ[volume] (F : ℝ → ℝ)) : 0 ≤ᵐ[volume] (oscillatorSemigroup t F : ℝ → ℝ) := by
  filter_upwards [oscillatorSemigroup_ae_eq_integral_mehlerKernel ht F] with x hx
  rw [Pi.zero_apply, hx]
  exact integral_nonneg_of_ae (hF.mono fun y hy => mul_nonneg (mehlerKernel_pos ht x y).le hy)

/-- `‖Mₜ(x, ·)‖₂² = M₂ₜ(x, x)`, by Chapman–Kolmogorov. -/
theorem norm_mehlerKernelLp_sq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ‖mehlerKernelLp ht x‖ ^ 2 = mehlerKernel (2 * t) x x := by
  rw [← real_inner_self_eq_norm_sq, inner_mehlerKernelLp, two_mul,
    ← integral_mehlerKernel_mul_mehlerKernel ht ht x x]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_mehlerKernel ht x).coeFn_toLp] with z hz
  change mehlerKernel t x z * ((memLp_mehlerKernel ht x).toLp _ : ℝ → ℝ) z = _
  rw [hz, mehlerKernel_comm t x z]

/-- `Mₜ(x, x) ≤ Mₜ(0, 0) = e^{−t} (π (1 − e^{−4t}))^{−1/2}`. -/
theorem mehlerKernel_diag_le {t : ℝ} (ht : 0 < t) (x : ℝ) :
    mehlerKernel t x x ≤ mehlerKernel t 0 0 := by
  set a := rexp (-(2 * t))
  have ha1 : a < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have ha0 : 0 < a := Real.exp_pos _
  have hb : 0 < 1 - a ^ 2 := by nlinarith
  unfold mehlerKernel
  have haval : rexp (-(2 * t)) = a := rfl
  simp only [haval]
  have hc : 0 < rexp (-t) * (√(π * (1 - a ^ 2)))⁻¹ := by
    have : 0 < √(π * (1 - a ^ 2)) := Real.sqrt_pos.2 (by positivity)
    positivity
  rw [mul_le_mul_iff_right₀ hc, Real.exp_le_exp]
  have : 0 ≤ (1 - a) ^ 2 * x ^ 2 := by positivity
  rw [div_le_div_iff_of_pos_right (by positivity)]
  nlinarith

/-- **The sharp ultracontractive bound**: `|(e^{−tH} F)(x)| ≤ √(M₂ₜ(0, 0)) ‖F‖₂` for almost every
`x`, `M₂ₜ(0, 0) = e^{−2t} (π (1 − e^{−8t}))^{−1/2}`, by Cauchy–Schwarz against `Mₜ(x, ·)`. -/
theorem ae_abs_oscillatorSemigroup_le_sqrt {t : ℝ} (ht : 0 < t) (F : Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ x ∂(volume : Measure ℝ), |(oscillatorSemigroup t F : ℝ → ℝ) x| ≤
      √(mehlerKernel (2 * t) 0 0) * ‖F‖ := by
  filter_upwards [oscillatorSemigroup_ae_eq_integral_mehlerKernel ht F] with x hx
  rw [hx, ← inner_mehlerKernelLp ht]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← Real.sqrt_sq (norm_nonneg _), norm_mehlerKernelLp_sq]
  exact Real.sqrt_le_sqrt (mehlerKernel_diag_le (by linarith) x)

/-- **The ultracontractive constant is sharp**: if `|(e^{−tH} F)(x)| ≤ C ‖F‖₂` for almost every `x`
and every `F ∈ L²(ℝ)`, then `√(M₂ₜ(0, 0)) ≤ C`; `F = Mₜ(0, ·)` has `e^{−tH} F = M₂ₜ(·, 0)` by
Chapman–Kolmogorov, continuous with value `M₂ₜ(0, 0) = √(M₂ₜ(0, 0)) ‖F‖₂` at `0`. -/
theorem sqrt_mehlerKernel_le_of_ae_abs_oscillatorSemigroup_le {t C : ℝ} (ht : 0 < t)
    (h : ∀ F : Lp ℝ 2 (volume : Measure ℝ),
      ∀ᵐ x ∂(volume : Measure ℝ), |(oscillatorSemigroup t F : ℝ → ℝ) x| ≤ C * ‖F‖) :
    √(mehlerKernel (2 * t) 0 0) ≤ C := by
  set F := mehlerKernelLp ht 0
  set M := mehlerKernel (2 * t) 0 0
  have hM : 0 < M := mehlerKernel_pos (by linarith) 0 0
  have hnorm : ‖F‖ = √M := by
    rw [← Real.sqrt_sq (norm_nonneg F), norm_mehlerKernelLp_sq]
  set g : ℝ → ℝ := fun x => mehlerKernel (2 * t) x 0
  have hg : Continuous g := by
    simp only [g, mehlerKernel_comm _ _ 0]
    exact continuous_mehlerKernel _ _
  have hF : (oscillatorSemigroup t F : ℝ → ℝ) =ᵐ[volume] g := by
    filter_upwards [oscillatorSemigroup_ae_eq_integral_mehlerKernel ht F] with x hx
    rw [hx]
    have : ∫ y, mehlerKernel t x y * F y = ∫ y, mehlerKernel t x y * mehlerKernel t y 0 := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_mehlerKernel ht 0).coeFn_toLp] with y hy
      change mehlerKernel t x y * ((memLp_mehlerKernel ht 0).toLp _ : ℝ → ℝ) y = _
      rw [hy, mehlerKernel_comm t 0 y]
    rw [this, integral_mehlerKernel_mul_mehlerKernel ht ht, ← two_mul]
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), |g x| ≤ C * √M := by
    filter_upwards [h F, hF] with x hx hx'
    rwa [← hx', ← hnorm]
  have h0 : |g 0| ≤ C * √M := by
    by_contra hc
    have hU : IsOpen {x | C * √M < |g x|} := isOpen_lt continuous_const hg.abs
    have hpos := hU.measure_pos volume ⟨0, not_le.1 hc⟩
    have hnull : volume {x | C * √M < |g x|} = 0 := by
      have := ae_iff.1 hae
      simpa only [not_le] using this
    exact hpos.ne' hnull
  have hg0 : g 0 = M := rfl
  rw [hg0, abs_of_pos hM] at h0
  have hs : 0 < √M := Real.sqrt_pos.2 hM
  have : √M * √M ≤ C * √M := by rwa [Real.mul_self_sqrt hM.le]
  exact le_of_mul_le_mul_right this hs

/-- **Mehler's kernel decays onto the ground state**: `eᵗ Mₜ(x, y) → π^{−1/2} e^{−(x² + y²)/2}` as
`t → ∞`, the kernel `h₀(x) h₀(y)/‖h₀‖²` of the projection onto `h₀ = e^{−y²/2}`. -/
theorem tendsto_exp_mul_mehlerKernel (x y : ℝ) :
    Tendsto (fun t => rexp t * mehlerKernel t x y) atTop
      (𝓝 ((√π)⁻¹ * rexp (-(x ^ 2 + y ^ 2) / 2))) := by
  have ha : Tendsto (fun t : ℝ => rexp (-(2 * t))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos)
  set F : ℝ → ℝ := fun a => (√(π * (1 - a ^ 2)))⁻¹ *
    rexp (-((1 + a ^ 2) * (x ^ 2 + y ^ 2) - 4 * a * x * y) / (2 * (1 - a ^ 2)))
  have hF : ContinuousAt F 0 := by
    have hpi : √(π * (1 - 0 ^ 2)) ≠ 0 := by simpa using (Real.sqrt_pos.2 Real.pi_pos).ne'
    refine ContinuousAt.mul ((continuous_const.mul (continuous_const.sub
      (continuous_pow 2))).sqrt.continuousAt.inv₀ hpi) ?_
    refine Real.continuous_exp.continuousAt.comp ?_
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  have h := (hF.tendsto.comp ha)
  have hF0 : F 0 = (√π)⁻¹ * rexp (-(x ^ 2 + y ^ 2) / 2) := by
    simp only [F]; norm_num
  rw [hF0] at h
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, F, mehlerKernel]
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- **Pointwise decay onto the ground state**: for every `F ∈ L²(ℝ)` and every `x`,
`eᵗ ∫ Mₜ(x, y) F(y) dy → ⟪h₀, F⟫/√π · h₀(x)` as `t → ∞`, as
`‖eᵗ Mₜ(x, ·) − h₀(x) h₀/√π‖² = e^{2t} M₂ₜ(x, x) − h₀(x)²/√π → 0`. -/
theorem tendsto_exp_mul_integral_mehlerKernel_mul (F : Lp ℝ 2 (volume : Measure ℝ)) (x : ℝ) :
    Tendsto (fun t => rexp t * ∫ y, mehlerKernel t x y * F y) atTop
      (𝓝 (inner ℝ (hermiteLpR 0) F / √π * hermiteFunction 0 x)) := by
  set e₀ := hermiteLpR 0
  set c := hermiteFunction 0 x / √π
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hn₀ : ‖e₀‖ ^ 2 = √π := by simpa using norm_hermiteLpR_sq 0
  have hbound : ∀ t, 0 < t → |(rexp t * ∫ y, mehlerKernel t x y * F y) -
      inner ℝ e₀ F / √π * hermiteFunction 0 x| ≤
      √(rexp (2 * t) * mehlerKernel (2 * t) x x - hermiteFunction 0 x ^ 2 / √π) * ‖F‖ :=
    fun t ht => by
    set K := mehlerKernelLp ht x
    have hKe : inner ℝ K e₀ = rexp (-t) * hermiteFunction 0 x := by
      rw [real_inner_comm, inner_hermiteLpR_mehlerKernelLp]; simp
    have hnorm : ‖rexp t • K - c • e₀‖ ^ 2 =
        rexp (2 * t) * mehlerKernel (2 * t) x x - hermiteFunction 0 x ^ 2 / √π := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, norm_mehlerKernelLp_sq, hn₀,
        real_inner_smul_left, real_inner_smul_right, hKe, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      have h1 : rexp t * rexp (-t) = 1 := by rw [← Real.exp_add]; simp
      have h2 : rexp t ^ 2 = rexp (2 * t) := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      simp only [c]
      field_simp
      linear_combination (-2 * hermiteFunction 0 x ^ 2) * h1
    have hlhs : (rexp t * ∫ y, mehlerKernel t x y * F y) - inner ℝ e₀ F / √π * hermiteFunction 0 x =
        inner ℝ (rexp t • K - c • e₀) F := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_mehlerKernelLp]
      simp only [c]; ring
    rw [hlhs, ← hnorm, Real.sqrt_sq (norm_nonneg _)]
    exact abs_real_inner_le_norm _ _
  have hK : Tendsto (fun t => rexp (2 * t) * mehlerKernel (2 * t) x x) atTop
      (𝓝 ((√π)⁻¹ * rexp (-(x ^ 2 + x ^ 2) / 2))) :=
    (tendsto_exp_mul_mehlerKernel x x).comp (tendsto_id.const_mul_atTop two_pos)
  have hval : (√π)⁻¹ * rexp (-(x ^ 2 + x ^ 2) / 2) = hermiteFunction 0 x ^ 2 / √π := by
    have e : rexp (-(x ^ 2 + x ^ 2) / 2) = rexp (-(x ^ 2) / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hermiteFunction_zero, e]; ring
  rw [hval] at hK
  have hB : Tendsto (fun t => √(rexp (2 * t) * mehlerKernel (2 * t) x x -
      hermiteFunction 0 x ^ 2 / √π) * ‖F‖) atTop (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto _).comp (hK.sub_const (hermiteFunction 0 x ^ 2 / √π))).mul_const ‖F‖
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  exact hbound t ht

end ClassicalAnalysis
