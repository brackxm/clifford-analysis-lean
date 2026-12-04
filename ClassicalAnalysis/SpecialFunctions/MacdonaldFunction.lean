/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.FerrersLaplaceBessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The Macdonald function `K_ν`

Clifford-free.  The modified Bessel function of the second kind (Macdonald function) of real order
`ν` [BDeSS04b, §4.2, p. 16], for `x > 0`,

`K_ν(x) = ½ ∫₀^∞ t^{ν−1} e^{−(x/2)(t + 1/t)} dt`

(`macdonaldK`), and its properties used for the Clifford–Gegenbauer wavelets:

* `integral_rpow_mul_exp_neg_sub_div` — **the Bessel–Laplace integral**
  `∫₀^∞ τ^{μ−1} e^{−τ − ρ²/(4τ)} dτ = 2(ρ/2)^μ K_μ(ρ)`, `ρ > 0`, the form in which `K` enters every
  Fourier transform below (Gaussian subordination);
* `macdonaldK_neg` — `K_{−ν} = K_ν`; `macdonaldK_pos` — `K_ν(x) > 0`;
* `hasDerivAt_rpow_neg_mul_macdonaldK` — `d/dρ (ρ^{−ν} K_ν(ρ)) = −ρ^{−ν} K_{ν+1}(ρ)`; `macdonaldK_add_one` —
  the recurrence `K_{ν+1}(x) = K_{ν−1}(x) + (2ν/x) K_ν(x)` [BDeSS06d, §4.2]; `measurable_macdonaldK`;
* `rpow_abs_mul_macdonaldK_le`, `macdonaldK_le_exp_mul` — `x^{|ν|} K_ν(x) ≤ 2^{|ν|−1} Γ(|ν|)` for
  `ν ≠ 0` and `K_ν(x) ≤ e^{−x/2} K_ν(x/2)`; `integrableOn_rpow_mul_macdonaldK_sq` —
  `∫₀^∞ ρ^p K_ν(ρ)² dρ < ∞` for `p > 2|ν| − 1`;
* `tendsto_macdonaldK_div_zero` — **the behaviour at `0`**: `K_ν(x) ~ ½ Γ(|ν|) (2/x)^{|ν|}`,
  `ν ≠ 0`; `tendsto_macdonaldK_div_atTop` — **the behaviour at `∞`**:
  `K_ν(x) ~ (π/(2x))^{1/2} e^{−x}`, by Laplace's method in the form
  `K_ν(x) = ½ ∫_ℝ e^{νu − x cosh u} du`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology Set
open scoped Nat

namespace ClassicalAnalysis

/-- **The Macdonald function** `K_ν(x) = ½ ∫₀^∞ t^{ν−1} e^{−(x/2)(t + 1/t)} dt`, meant for `x > 0`. -/
def macdonaldK (ν x : ℝ) : ℝ :=
  (1 / 2) * ∫ t in Ioi (0 : ℝ), t ^ (ν - 1) * Real.exp (-(x / 2) * (t + t⁻¹))

/-- The integrand of the Bessel–Laplace integral, `τ^{μ−1} e^{−τ − ρ²/(4τ)}`. -/
def besselLaplaceIntegrand (μ ρ τ : ℝ) : ℝ :=
  τ ^ (μ - 1) * Real.exp (-τ - ρ ^ 2 / (4 * τ))

/-- `e^{−y} ≤ n!/yⁿ` for `y > 0`. -/
theorem exp_neg_le_factorial_div_pow {y : ℝ} (hy : 0 < y) (n : ℕ) :
    Real.exp (-y) ≤ n ! / y ^ n := by
  have h := Real.pow_div_factorial_le_exp (x := y) hy.le n
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos y) (by positivity), inv_div]
  exact h

theorem integrableOn_besselLaplaceIntegrand (μ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (besselLaplaceIntegrand μ ρ) (Ioi 0) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-μ)
  have hs : 0 < μ + n := by linarith
  have hint := (Real.GammaIntegral_convergent hs).const_mul (n ! * (4 / ρ ^ 2) ^ n)
  refine hint.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun τ hτ => ?_) measurableSet_Ioi
    have hτ : (0 : ℝ) < τ := hτ
    unfold besselLaplaceIntegrand
    exact ((continuousAt_rpow_const _ _ (Or.inl hτ.ne')).mul
      (Real.continuous_exp.continuousAt.comp (by fun_prop (disch := positivity)))).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ : (0 : ℝ) < τ := hτ
    unfold besselLaplaceIntegrand
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hy : 0 < ρ ^ 2 / (4 * τ) := by positivity
    have h1 := exp_neg_le_factorial_div_pow hy n
    rw [show -τ - ρ ^ 2 / (4 * τ) = -τ + -(ρ ^ 2 / (4 * τ)) by ring, Real.exp_add]
    calc τ ^ (μ - 1) * (Real.exp (-τ) * Real.exp (-(ρ ^ 2 / (4 * τ))))
        ≤ τ ^ (μ - 1) * (Real.exp (-τ) * (n ! / (ρ ^ 2 / (4 * τ)) ^ n)) := by gcongr
      _ = n ! * (4 / ρ ^ 2) ^ n * (Real.exp (-τ) * τ ^ (μ + n - 1)) := by
        have e : (n ! : ℝ) / (ρ ^ 2 / (4 * τ)) ^ n = n ! * (4 / ρ ^ 2) ^ n * τ ^ n := by
          rw [div_pow, div_pow, mul_pow, div_div_eq_mul_div, mul_div_assoc]
          field_simp
        rw [e, show μ + (n : ℝ) - 1 = (μ - 1) + n by ring, Real.rpow_add hτ, Real.rpow_natCast]
        ring

/-- **The Bessel–Laplace integral**: `∫₀^∞ τ^{μ−1} e^{−τ − ρ²/(4τ)} dτ = 2(ρ/2)^μ K_μ(ρ)`, `ρ > 0`. -/
theorem integral_rpow_mul_exp_neg_sub_div (μ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ τ in Ioi (0 : ℝ), τ ^ (μ - 1) * Real.exp (-τ - ρ ^ 2 / (4 * τ)) =
      2 * (ρ / 2) ^ μ * macdonaldK μ ρ := by
  have hb : 0 < ρ / 2 := by positivity
  have h := integral_comp_mul_left_Ioi (fun τ => τ ^ (μ - 1) * Real.exp (-τ - ρ ^ 2 / (4 * τ))) 0 hb
  rw [mul_zero, smul_eq_mul] at h
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (ρ / 2 * t) ^ (μ - 1) * Real.exp (-(ρ / 2 * t) - ρ ^ 2 / (4 * (ρ / 2 * t)))
      = (ρ / 2) ^ (μ - 1) * (t ^ (μ - 1) * Real.exp (-(ρ / 2) * (t + t⁻¹))) := fun t ht => by
    have ht : (0 : ℝ) < t := ht
    have e : -(ρ / 2 * t) - ρ ^ 2 / (4 * (ρ / 2 * t)) = -(ρ / 2) * (t + t⁻¹) := by
      field_simp; ring
    rw [Real.mul_rpow hb.le ht.le, e]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul] at h
  unfold macdonaldK
  have h2 : (∫ τ in Ioi (0 : ℝ), τ ^ (μ - 1) * Real.exp (-τ - ρ ^ 2 / (4 * τ))) =
      (ρ / 2) * ((ρ / 2) ^ (μ - 1) *
        ∫ t in Ioi (0 : ℝ), t ^ (μ - 1) * Real.exp (-(ρ / 2) * (t + t⁻¹))) := by
    rw [h, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  rw [h2, Real.rpow_sub hb, Real.rpow_one]
  field_simp

theorem integrableOn_macdonald_integrand (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t ^ (ν - 1) * Real.exp (-(x / 2) * (t + t⁻¹))) (Ioi 0) := by
  have hb : 0 < x / 2 := by positivity
  have h := (integrableOn_Ioi_comp_mul_left_iff (besselLaplaceIntegrand ν x) 0 hb).2
    (by rw [mul_zero]; exact integrableOn_besselLaplaceIntegrand ν hx)
  refine IntegrableOn.congr_fun (h.const_mul ((x / 2) ^ (1 - ν))) (fun t ht => ?_) measurableSet_Ioi
  have ht : (0 : ℝ) < t := ht
  simp only [besselLaplaceIntegrand]
  rw [Real.mul_rpow hb.le ht.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hb,
    show 1 - ν + (ν - 1) = 0 by ring, Real.rpow_zero, one_mul]
  congr 2
  field_simp
  ring

/-- `K_ν(x) > 0` for `x > 0`. -/
theorem macdonaldK_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) : 0 < macdonaldK ν x := by
  unfold macdonaldK
  refine mul_pos one_half_pos ?_
  refine (integral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_macdonald_integrand ν hx)).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : (0 : ℝ) < t := ht
    exact (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)).le
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support
        (fun t : ℝ => t ^ (ν - 1) * Real.exp (-(x / 2) * (t + t⁻¹))) := fun t ht =>
      (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)).ne'
    rw [Measure.restrict_apply' measurableSet_Ioi]
    refine lt_of_lt_of_le ?_ (measure_mono (Set.subset_inter hsub le_rfl))
    simp

/-- **`K` is even in the order**: `K_{−ν} = K_ν`, by `t ↦ 1/t`. -/
theorem macdonaldK_neg (ν x : ℝ) : macdonaldK (-ν) x = macdonaldK ν x := by
  unfold macdonaldK
  congr 1
  rw [← integral_comp_rpow_Ioi (fun t : ℝ => t ^ (ν - 1) * Real.exp (-(x / 2) * (t + t⁻¹)))
    (p := -1) (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : (0 : ℝ) < t := ht
  simp only [smul_eq_mul, abs_neg, abs_one, one_mul]
  rw [Real.rpow_neg_one, ← Real.rpow_neg_one t, ← Real.rpow_mul ht.le, Real.rpow_neg_one,
    inv_inv, ← mul_assoc, ← Real.rpow_add ht]
  congr 2
  · ring_nf
  · ring

/-- `K_{|ν|} = K_ν`. -/
theorem macdonaldK_abs (ν x : ℝ) : macdonaldK |ν| x = macdonaldK ν x := by
  rcases abs_choice ν with h | h <;> rw [h]
  exact macdonaldK_neg ν x

/-- **The subordination form**: `ρ^{−ν} K_ν(ρ) = 2^{−ν−1} ∫₀^∞ τ^{−ν−1} e^{−τ − ρ²/(4τ)} dτ`. -/
theorem rpow_neg_mul_macdonaldK_eq (ν : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ (-ν) * macdonaldK ν ρ =
      2 ^ (-ν - 1) * ∫ τ in Ioi (0 : ℝ), τ ^ (-ν - 1) * Real.exp (-τ - ρ ^ 2 / (4 * τ)) := by
  rw [integral_rpow_mul_exp_neg_sub_div (-ν) hρ, macdonaldK_neg, Real.div_rpow hρ.le two_pos.le,
    Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_neg two_pos.le]
  field_simp

/-- `x^μ K_μ(x) = 2^{μ−1} ∫₀^∞ τ^{μ−1} e^{−τ − x²/(4τ)} dτ`. -/
theorem rpow_mul_macdonaldK_eq (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ μ * macdonaldK μ x =
      2 ^ (μ - 1) * ∫ τ in Ioi (0 : ℝ), τ ^ (μ - 1) * Real.exp (-τ - x ^ 2 / (4 * τ)) := by
  rw [integral_rpow_mul_exp_neg_sub_div μ hx, Real.div_rpow hx.le two_pos.le,
    Real.rpow_sub two_pos, Real.rpow_one]
  have : (2 : ℝ) ^ μ ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  field_simp

/-! ## The derivative of `ρ^{−ν} K_ν(ρ)` -/

/-- **`d/dρ (ρ^{−ν} K_ν(ρ)) = −ρ^{−ν} K_{ν+1}(ρ)`**, `ρ > 0`. -/
theorem hasDerivAt_rpow_neg_mul_macdonaldK (ν : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r => r ^ (-ν) * macdonaldK ν r) (-(ρ ^ (-ν) * macdonaldK (ν + 1) ρ)) ρ := by
  set h : ℝ → ℝ → ℝ := fun r τ => τ ^ (-ν - 1) * Real.exp (-τ - r ^ 2 / (4 * τ)) with hh
  set h' : ℝ → ℝ → ℝ := fun r τ => -(r / 2) * (τ ^ (-ν - 2) * Real.exp (-τ - r ^ 2 / (4 * τ)))
    with hh'
  have hmeas : ∀ c : ℝ, ∀ g : ℝ → ℝ, Continuous g →
      AEStronglyMeasurable (fun τ : ℝ => g τ * τ ^ c * Real.exp (-τ - g τ ^ 2 / (4 * τ)))
        (volume.restrict (Ioi 0)) := by
    intro c g hg
    refine ContinuousOn.aestronglyMeasurable (fun τ hτ => ?_) measurableSet_Ioi
    have hτ : (0 : ℝ) < τ := hτ
    exact ((hg.continuousAt.mul (continuousAt_rpow_const _ _ (Or.inl hτ.ne'))).mul
      (Real.continuous_exp.continuousAt.comp (by fun_prop (disch := positivity)))).continuousWithinAt
  have hderiv : ∀ τ ∈ Ioi (0 : ℝ), ∀ r : ℝ, HasDerivAt (fun r => h r τ) (h' r τ) r := by
    intro τ hτ r
    have hτ : (0 : ℝ) < τ := hτ
    have h1 : HasDerivAt (fun r : ℝ => -τ - r ^ 2 / (4 * τ)) (-(2 * r / (4 * τ))) r := by
      have := ((hasDerivAt_pow 2 r).div_const (4 * τ)).const_sub (-τ)
      convert this using 1
      push_cast
      ring
    have h2 := (h1.exp).const_mul (τ ^ (-ν - 1))
    convert h2 using 1
    simp only [hh']
    rw [show -ν - 2 = (-ν - 1) - 1 by ring, Real.rpow_sub_one hτ.ne']
    field_simp
    ring
  have hF := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := h) (F' := h') (x₀ := ρ) (s := Metric.ball ρ (ρ / 2))
    (bound := fun τ => ρ * besselLaplaceIntegrand (-ν - 1) (ρ / 2) τ)
    (Metric.ball_mem_nhds ρ (half_pos hρ))
    (Eventually.of_forall fun r => by
      refine ContinuousOn.aestronglyMeasurable (fun τ hτ => ?_) measurableSet_Ioi
      have hτ : (0 : ℝ) < τ := hτ
      exact ((continuousAt_rpow_const _ _ (Or.inl hτ.ne')).mul
        (Real.continuous_exp.continuousAt.comp
          (by fun_prop (disch := positivity)))).continuousWithinAt)
    (by
      refine IntegrableOn.congr_fun (integrableOn_besselLaplaceIntegrand (-ν) hρ) (fun τ _ => ?_)
        measurableSet_Ioi
      simp only [besselLaplaceIntegrand, hh])
    (by
      refine ContinuousOn.aestronglyMeasurable (fun τ hτ => ?_) measurableSet_Ioi
      have hτ : (0 : ℝ) < τ := hτ
      exact (continuousAt_const.mul ((continuousAt_rpow_const _ _ (Or.inl hτ.ne')).mul
        (Real.continuous_exp.continuousAt.comp
          (by fun_prop (disch := positivity))))).continuousWithinAt)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ r hr
      have hτ : (0 : ℝ) < τ := hτ
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hr
      have hr0 : 0 < r := by linarith
      simp only [hh', besselLaplaceIntegrand, norm_mul, norm_neg, Real.norm_eq_abs,
        abs_of_pos (half_pos hr0), abs_of_pos (Real.rpow_pos_of_pos hτ _), abs_of_pos (Real.exp_pos _)]
      rw [show -ν - 1 - 1 = -ν - 2 by ring]
      have e1 : r / 2 ≤ ρ := by linarith
      have e2 : Real.exp (-τ - r ^ 2 / (4 * τ)) ≤ Real.exp (-τ - (ρ / 2) ^ 2 / (4 * τ)) := by
        refine Real.exp_le_exp.2 ?_
        have : (ρ / 2) ^ 2 ≤ r ^ 2 := by nlinarith
        have : (ρ / 2) ^ 2 / (4 * τ) ≤ r ^ 2 / (4 * τ) := by gcongr
        linarith
      calc r / 2 * (τ ^ (-ν - 2) * Real.exp (-τ - r ^ 2 / (4 * τ)))
          ≤ ρ * (τ ^ (-ν - 2) * Real.exp (-τ - (ρ / 2) ^ 2 / (4 * τ))) := by gcongr
        _ = _ := rfl)
    ((integrableOn_besselLaplaceIntegrand (-ν - 1) (half_pos hρ)).const_mul ρ)
    ((ae_restrict_mem measurableSet_Ioi).mono fun τ hτ r _ => hderiv τ hτ r)
  have hrep : (fun r => r ^ (-ν) * macdonaldK ν r) =ᶠ[𝓝 ρ]
      fun r => 2 ^ (-ν - 1) * ∫ τ in Ioi (0 : ℝ), h r τ := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    exact rpow_neg_mul_macdonaldK_eq ν hr
  refine ((hF.2.const_mul (2 ^ (-ν - 1))).congr_of_eventuallyEq hrep).congr_deriv ?_
  simp only [hh']
  rw [integral_const_mul, show -ν - 2 = (-(ν + 1)) - 1 by ring,
    integral_rpow_mul_exp_neg_sub_div _ hρ, macdonaldK_neg, Real.div_rpow hρ.le two_pos.le,
    Real.rpow_neg hρ.le, Real.rpow_neg two_pos.le, Real.rpow_sub two_pos, Real.rpow_neg two_pos.le,
    Real.rpow_add hρ, Real.rpow_add two_pos]
  simp only [Real.rpow_one, Real.rpow_neg hρ.le]
  have h2 : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have h3 : ρ ^ ν ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
  field_simp

theorem continuousOn_macdonaldK (ν : ℝ) : ContinuousOn (macdonaldK ν) (Ioi 0) := by
  intro ρ hρ
  have hρ : (0 : ℝ) < ρ := hρ
  have h1 := (hasDerivAt_rpow_neg_mul_macdonaldK ν hρ).continuousAt
  have h2 : ContinuousAt (fun r : ℝ => r ^ ν) ρ := continuousAt_rpow_const _ _ (Or.inl hρ.ne')
  refine ((h2.mul h1).congr ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds hρ] with r hr
  have hr : (0 : ℝ) < r := hr
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]

/-! ## Bounds -/

/-- `x^{|ν|} K_ν(x) ≤ 2^{|ν|−1} Γ(|ν|)` for `ν ≠ 0`, `x > 0`. -/
theorem rpow_abs_mul_macdonaldK_le {ν : ℝ} (hν : ν ≠ 0) {x : ℝ} (hx : 0 < x) :
    x ^ |ν| * macdonaldK ν x ≤ 2 ^ (|ν| - 1) * Gamma |ν| := by
  have hν' : 0 < |ν| := abs_pos.2 hν
  rw [← macdonaldK_abs, rpow_mul_macdonaldK_eq _ hx, Real.Gamma_eq_integral hν']
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on (integrableOn_besselLaplaceIntegrand _ hx)
    (Real.GammaIntegral_convergent hν') measurableSet_Ioi fun τ hτ => ?_
  have hτ : (0 : ℝ) < τ := hτ
  rw [mul_comm (Real.exp (-τ))]
  gcongr
  have : 0 ≤ x ^ 2 / (4 * τ) := by positivity
  linarith

/-- `K_ν(x) ≤ e^{−x/2} K_ν(x/2)`, from `t + 1/t ≥ 2`. -/
theorem macdonaldK_le_exp_mul (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    macdonaldK ν x ≤ Real.exp (-(x / 2)) * macdonaldK ν (x / 2) := by
  unfold macdonaldK
  rw [mul_left_comm, ← integral_const_mul (Real.exp (-(x / 2)))]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine setIntegral_mono_on (integrableOn_macdonald_integrand ν hx)
    ((integrableOn_macdonald_integrand ν (half_pos hx)).const_mul _) measurableSet_Ioi fun t ht => ?_
  have ht : (0 : ℝ) < t := ht
  rw [mul_left_comm, ← Real.exp_add]
  gcongr
  have h2 : 2 ≤ t + t⁻¹ := by
    have : 0 ≤ (t - 1) ^ 2 / t := by positivity
    have e : (t - 1) ^ 2 / t = t + t⁻¹ - 2 := by field_simp; ring
    linarith
  nlinarith

/-- `K_0 ≤ 2 K_ε` for `ε ≥ 0`, from `t⁻¹ ≤ t^{ε−1} + t^{−ε−1}`. -/
theorem macdonaldK_zero_le (ε : ℝ) {x : ℝ} (hx : 0 < x) : macdonaldK 0 x ≤ 2 * macdonaldK ε x := by
  have hK : macdonaldK ε x = macdonaldK (-ε) x := (macdonaldK_neg ε x).symm
  have e : 2 * macdonaldK ε x = macdonaldK ε x + macdonaldK (-ε) x := by rw [← hK]; ring
  rw [e]
  unfold macdonaldK
  rw [← mul_add, ← integral_add (integrableOn_macdonald_integrand ε hx)
    (integrableOn_macdonald_integrand (-ε) hx)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine setIntegral_mono_on (integrableOn_macdonald_integrand 0 hx)
    ((integrableOn_macdonald_integrand ε hx).add (integrableOn_macdonald_integrand (-ε) hx))
    measurableSet_Ioi fun t ht => ?_
  have ht : (0 : ℝ) < t := ht
  rw [← add_mul]
  gcongr
  have h1 : 0 < t ^ ε := Real.rpow_pos_of_pos ht ε
  rw [Real.rpow_sub ht, Real.rpow_sub ht, Real.rpow_sub ht, Real.rpow_zero, Real.rpow_one,
    Real.rpow_neg ht.le, ← add_div]
  refine div_le_div_of_nonneg_right ?_ ht.le
  have : 2 ≤ t ^ ε + (t ^ ε)⁻¹ := by
    have : 0 ≤ (t ^ ε - 1) ^ 2 / t ^ ε := by positivity
    have e : (t ^ ε - 1) ^ 2 / t ^ ε = t ^ ε + (t ^ ε)⁻¹ - 2 := by field_simp; ring
    linarith
  linarith

/-- `K_ν(x) ≤ C x^{−ε} e^{−x/2}` for `ε ≥ |ν|`, `ε > 0`. -/
theorem macdonaldK_le_rpow_mul_exp {ν ε : ℝ} (hε : 0 < ε) (hνε : |ν| ≤ ε) :
    ∃ C, ∀ x : ℝ, 0 < x → macdonaldK ν x ≤ C * x ^ (-ε) * Real.exp (-(x / 2)) := by
  -- first for `|ν| = ε`, then compare
  have hbase : ∀ μ : ℝ, μ ≠ 0 → ∀ x : ℝ, 0 < x →
      macdonaldK μ x ≤ 2 ^ (|μ| - 1) * Gamma |μ| * 2 ^ |μ| * x ^ (-|μ|) * Real.exp (-(x / 2)) := by
    intro μ hμ x hx
    have h1 := macdonaldK_le_exp_mul μ hx
    have h2 := rpow_abs_mul_macdonaldK_le hμ (half_pos hx)
    have hp : 0 < (x / 2) ^ |μ| := Real.rpow_pos_of_pos (half_pos hx) _
    have h3 : macdonaldK μ (x / 2) ≤ 2 ^ (|μ| - 1) * Gamma |μ| / (x / 2) ^ |μ| := by
      rw [le_div_iff₀ hp, mul_comm]; exact h2
    calc macdonaldK μ x ≤ Real.exp (-(x / 2)) * macdonaldK μ (x / 2) := h1
      _ ≤ Real.exp (-(x / 2)) * (2 ^ (|μ| - 1) * Gamma |μ| / (x / 2) ^ |μ|) := by gcongr
      _ = _ := by
        rw [Real.div_rpow hx.le two_pos.le, Real.rpow_neg hx.le]
        have : x ^ |μ| ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
        field_simp
  refine ⟨2 * (2 ^ (ε - 1) * Gamma ε * 2 ^ ε), fun x hx => ?_⟩
  have hεabs : |ε| = ε := abs_of_pos hε
  have hKε := hbase ε hε.ne' x hx
  rw [hεabs] at hKε
  have hKpos := macdonaldK_pos ν hx
  have hCpos : 0 ≤ 2 ^ (ε - 1) * Gamma ε * 2 ^ ε * x ^ (-ε) * Real.exp (-(x / 2)) := by
    have := Real.Gamma_pos_of_pos hε; positivity
  -- `K_ν ≤ K_0`-type comparison through `K_ν ≤ K_ε + K_{−ε}`-free route: monotonicity in the order
  have hmono : macdonaldK ν x ≤ 2 * macdonaldK ε x := by
    rw [← macdonaldK_abs ν]
    unfold macdonaldK
    rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 / 2 * 2 by ring, mul_assoc,
      ← integral_const_mul (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hK : (fun t : ℝ => t ^ (ε - 1) * Real.exp (-(x / 2) * (t + t⁻¹))) =ᵐ[volume.restrict (Ioi 0)]
        fun t => t ^ (ε - 1) * Real.exp (-(x / 2) * (t + t⁻¹)) := EventuallyEq.rfl
    have hsum := (integrableOn_macdonald_integrand ε hx).add (integrableOn_macdonald_integrand (-ε) hx)
    have hEq : ∫ t in Ioi (0 : ℝ), 2 * (t ^ (ε - 1) * Real.exp (-(x / 2) * (t + t⁻¹))) =
        ∫ t in Ioi (0 : ℝ), (t ^ (ε - 1) * Real.exp (-(x / 2) * (t + t⁻¹)) +
          t ^ (-ε - 1) * Real.exp (-(x / 2) * (t + t⁻¹))) := by
      rw [integral_const_mul, integral_add (integrableOn_macdonald_integrand ε hx)
        (integrableOn_macdonald_integrand (-ε) hx)]
      have e1 := macdonaldK_neg ε x
      unfold macdonaldK at e1
      have e2 : ∫ t in Ioi (0 : ℝ), t ^ (-ε - 1) * Real.exp (-(x / 2) * (t + t⁻¹)) =
          ∫ t in Ioi (0 : ℝ), t ^ (ε - 1) * Real.exp (-(x / 2) * (t + t⁻¹)) := by linarith
      rw [e2]; ring
    rw [hEq]
    refine setIntegral_mono_on (integrableOn_macdonald_integrand |ν| hx) hsum measurableSet_Ioi
      fun t ht => ?_
    have ht : (0 : ℝ) < t := ht
    rw [← add_mul]
    gcongr
    have habs : 0 ≤ |ν| := abs_nonneg ν
    rcases le_or_gt 1 t with h1 | h1
    · have : t ^ (|ν| - 1) ≤ t ^ (ε - 1) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      have : 0 ≤ t ^ (-ε - 1) := (Real.rpow_pos_of_pos ht _).le
      linarith
    · have : t ^ (|ν| - 1) ≤ t ^ (-ε - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht h1.le (by linarith)
      have : 0 ≤ t ^ (ε - 1) := (Real.rpow_pos_of_pos ht _).le
      linarith
  calc macdonaldK ν x ≤ 2 * macdonaldK ε x := hmono
    _ ≤ 2 * (2 ^ (ε - 1) * Gamma ε * 2 ^ ε * x ^ (-ε) * Real.exp (-(x / 2))) := by gcongr
    _ = _ := by ring

/-- **`∫₀^∞ ρ^p K_ν(ρ)² dρ < ∞`** for `p > 2|ν| − 1`. -/
theorem integrableOn_rpow_mul_macdonaldK_sq {ν p : ℝ} (hp : 2 * |ν| - 1 < p) :
    IntegrableOn (fun ρ => ρ ^ p * macdonaldK ν ρ ^ 2) (Ioi 0) := by
  obtain ⟨ε, hε, hνε, hpε⟩ : ∃ ε : ℝ, 0 < ε ∧ |ν| ≤ ε ∧ 2 * ε - 1 < p := by
    refine ⟨max |ν| ((p + 1) / 4), lt_max_of_lt_right ?_, le_max_left _ _, ?_⟩
    · have := abs_nonneg ν; linarith
    · rcases le_total |ν| ((p + 1) / 4) with h | h
      · rw [max_eq_right h]; have := abs_nonneg ν; linarith
      · rw [max_eq_left h]; linarith
  obtain ⟨C, hC⟩ := macdonaldK_le_rpow_mul_exp hε hνε
  have hint := (integrableOn_rpow_mul_exp_neg_mul (s := p - 2 * ε + 1) (p := 1) (by linarith)
    one_pos).const_mul (C ^ 2)
  refine hint.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun ρ hρ => ?_) measurableSet_Ioi
    have hρ : (0 : ℝ) < ρ := hρ
    exact ((continuousAt_rpow_const _ _ (Or.inl hρ.ne')).continuousWithinAt).mul
      ((continuousOn_macdonaldK ν ρ hρ).pow 2)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρ : (0 : ℝ) < ρ := hρ
    have hK := hC ρ hρ
    have hKpos := macdonaldK_pos ν hρ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hb : 0 ≤ C * ρ ^ (-ε) * Real.exp (-(ρ / 2)) := hKpos.le.trans hK
    calc ρ ^ p * macdonaldK ν ρ ^ 2 ≤ ρ ^ p * (C * ρ ^ (-ε) * Real.exp (-(ρ / 2))) ^ 2 := by
          gcongr
      _ = C ^ 2 * (ρ ^ (p - 2 * ε + 1 - 1) * Real.exp (-(1 * ρ))) := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast (ρ ^ (-ε)), ← Real.rpow_mul hρ.le,
          show p - 2 * ε + 1 - 1 = p + -ε * ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hρ]
        push_cast
        ring_nf

/-! ## The behaviour at `0` -/

/-- `x^μ K_μ(x) → 2^{μ−1} Γ(μ)` as `x → 0⁺`, `μ > 0`. -/
theorem tendsto_rpow_mul_macdonaldK_zero {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun x => x ^ μ * macdonaldK μ x) (𝓝[>] 0) (𝓝 (2 ^ (μ - 1) * Gamma μ)) := by
  have hrep : (fun x => x ^ μ * macdonaldK μ x) =ᶠ[𝓝[>] 0]
      fun x => 2 ^ (μ - 1) * ∫ τ in Ioi (0 : ℝ), τ ^ (μ - 1) * Real.exp (-τ - x ^ 2 / (4 * τ)) :=
    eventually_nhdsWithin_of_forall fun x hx => rpow_mul_macdonaldK_eq μ hx
  refine Tendsto.congr' hrep.symm (Tendsto.const_mul _ ?_)
  rw [Real.Gamma_eq_integral hμ]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun τ => Real.exp (-τ) * τ ^ (μ - 1)) ?_ ?_ (Real.GammaIntegral_convergent hμ) ?_
  · refine eventually_nhdsWithin_of_forall fun x hx => ?_
    exact (integrableOn_besselLaplaceIntegrand μ hx).aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun x hx => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ : (0 : ℝ) < τ := hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm (Real.exp (-τ))]
    gcongr
    have : 0 ≤ x ^ 2 / (4 * τ) := by positivity
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ : (0 : ℝ) < τ := hτ
    rw [mul_comm (Real.exp (-τ))]
    refine Tendsto.const_mul _ ?_
    have : Tendsto (fun x : ℝ => -τ - x ^ 2 / (4 * τ)) (𝓝[>] 0) (𝓝 (-τ - 0 ^ 2 / (4 * τ))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have h2 := (Real.continuous_exp.tendsto _).comp this
    simpa [Function.comp_def] using h2

/-- **The behaviour of `K_ν` at `0`**: `K_ν(x)/(½ Γ(|ν|) (2/x)^{|ν|}) → 1` as `x → 0⁺`, `ν ≠ 0`. -/
theorem tendsto_macdonaldK_div_zero {ν : ℝ} (hν : ν ≠ 0) :
    Tendsto (fun x => macdonaldK ν x / (Gamma |ν| / 2 * (2 / x) ^ |ν|)) (𝓝[>] 0) (𝓝 1) := by
  have hν' : 0 < |ν| := abs_pos.2 hν
  have hG : 0 < Gamma |ν| := Real.Gamma_pos_of_pos hν'
  have h := (tendsto_rpow_mul_macdonaldK_zero hν').const_mul (2 ^ (1 - |ν|) / Gamma |ν|)
  have h22 : (2 : ℝ) ^ (1 - |ν|) * 2 ^ (|ν| - 1) = 1 := by
    rw [← Real.rpow_add two_pos]; norm_num
  have hc : 2 ^ (1 - |ν|) / Gamma |ν| * (2 ^ (|ν| - 1) * Gamma |ν|) = 1 := by
    calc _ = (2 ^ (1 - |ν|) * 2 ^ (|ν| - 1)) * (Gamma |ν| / Gamma |ν|) := by ring
      _ = 1 := by rw [h22, div_self hG.ne', one_mul]
  rw [hc] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
  have hx : (0 : ℝ) < x := hx
  dsimp only
  rw [← macdonaldK_abs ν x, Real.div_rpow two_pos.le hx.le, Real.rpow_sub two_pos, Real.rpow_one]
  have : x ^ |ν| ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have : (2 : ℝ) ^ |ν| ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  field_simp

/-- **The printed form of the behaviour at `0`**: for `|ν|` not an integer,
`K_ν(x)/((π/(2 sin(π|ν|))) (1/Γ(1 − |ν|)) (2/x)^{|ν|}) → 1` as `x → 0⁺` (Euler's reflection formula,
`(−|ν|)! = Γ(1 − |ν|)`). -/
theorem tendsto_macdonaldK_div_zero_sin {ν : ℝ} (hν : ∀ n : ℤ, |ν| ≠ n) :
    Tendsto (fun x => macdonaldK ν x / (π / (2 * Real.sin (π * |ν|)) * (1 / Gamma (1 - |ν|)) *
      (2 / x) ^ |ν|)) (𝓝[>] 0) (𝓝 1) := by
  have hν0 : ν ≠ 0 := fun h => hν 0 (by simp [h])
  refine (tendsto_macdonaldK_div_zero hν0).congr fun x => ?_
  congr 2
  have hs : Real.sin (π * |ν|) ≠ 0 := by
    rw [Ne, Real.sin_eq_zero_iff]
    rintro ⟨n, hn⟩
    exact hν n (by field_simp at hn; linarith [Real.pi_pos])
  have hrefl := Real.Gamma_mul_Gamma_one_sub |ν|
  have hG1 : Gamma (1 - |ν|) ≠ 0 := by
    intro h; rw [h, mul_zero] at hrefl
    exact div_ne_zero Real.pi_pos.ne' hs hrefl.symm
  rw [show π / (2 * Real.sin (π * |ν|)) = (π / Real.sin (π * |ν|)) / 2 by ring, ← hrefl]
  field_simp

/-! ## The behaviour at `∞` -/

/-- `K_ν(x) = ½ ∫_ℝ e^{νu − x cosh u} du`, by `t = eᵘ`. -/
theorem macdonaldK_eq_integral_cosh (ν x : ℝ) :
    macdonaldK ν x = (1 / 2) * ∫ u : ℝ, Real.exp (ν * u - x * Real.cosh u) := by
  unfold macdonaldK
  rw [← integral_comp_exp]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul]
  rw [← Real.exp_neg, Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, Real.cosh_eq, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

/-- `1 + w²/2 ≤ cosh w`. -/
theorem one_add_sq_div_two_le_cosh (w : ℝ) : 1 + w ^ 2 / 2 ≤ Real.cosh w := by
  have h : Real.cosh w - 1 = 2 * Real.sinh (w / 2) ^ 2 := by
    rw [show w = 2 * (w / 2) by ring, Real.cosh_two_mul, Real.cosh_sq]
    ring_nf
  have hs : (w / 2) ^ 2 ≤ Real.sinh (w / 2) ^ 2 := by
    rw [sq_le_sq]
    rcases le_total 0 (w / 2) with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sinh_nonneg_iff.2 h0)]
      exact Real.self_le_sinh_iff.2 h0
    · rw [abs_of_nonpos h0, abs_of_nonpos (Real.sinh_nonpos_iff.2 h0)]
      have := Real.sinh_le_self_iff.2 h0
      linarith
  nlinarith

/-- `x (cosh(v/√x) − 1) → v²/2` as `x → ∞`. -/
theorem tendsto_mul_cosh_sub_one (v : ℝ) :
    Tendsto (fun x : ℝ => x * (Real.cosh (v / √x) - 1)) atTop (𝓝 (v ^ 2 / 2)) := by
  -- `cosh w − 1 = 2 sinh²(w/2)` and `sinh y / y → 1`
  have hs : Tendsto (fun y : ℝ => Real.sinh y / y) (𝓝[≠] 0) (𝓝 1) := by
    have := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    simp only [zero_add, Real.sinh_zero, sub_zero, Real.cosh_zero, smul_eq_mul] at this
    refine this.congr fun y => ?_
    rw [div_eq_inv_mul]
  have hw : Tendsto (fun x : ℝ => v / √x / 2) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => √x) atTop atTop := Real.tendsto_sqrt_atTop
    simpa using ((tendsto_const_nhds (x := v)).div_atTop this).div_const 2
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hw' : Tendsto (fun x : ℝ => v / √x / 2) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hw, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with x hx
    have : 0 < √x := Real.sqrt_pos.2 hx
    exact div_ne_zero (div_ne_zero hv this.ne') two_ne_zero
  have h := ((hs.comp hw').pow 2).const_mul (v ^ 2 / 2)
  rw [one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hsx : 0 < √x := Real.sqrt_pos.2 hx
  have hxx : √x ^ 2 = x := Real.sq_sqrt hx.le
  have e : Real.cosh (v / √x) - 1 = 2 * Real.sinh (v / √x / 2) ^ 2 := by
    rw [show v / √x = 2 * (v / √x / 2) by ring, Real.cosh_two_mul, Real.cosh_sq]
    ring_nf
  simp only [Function.comp, e]
  field_simp
  rw [hxx]

/-- **The behaviour of `K_ν` at `∞`**: `K_ν(x)/((π/(2x))^{1/2} e^{−x}) → 1` as `x → ∞`. -/
theorem tendsto_macdonaldK_div_atTop (ν : ℝ) :
    Tendsto (fun x => macdonaldK ν x / ((π / (2 * x)) ^ (1 / 2 : ℝ) * Real.exp (-x))) atTop (𝓝 1) := by
  -- `√x eˣ K_ν(x) = ½ ∫ e^{νv/√x − x(cosh(v/√x) − 1)} dv → ½ ∫ e^{−v²/2} dv = √(π/2)`
  set G : ℝ → ℝ → ℝ := fun x v => Real.exp (ν * (v / √x) - x * (Real.cosh (v / √x) - 1)) with hG
  have hrep : ∀ x : ℝ, 0 < x → √x * Real.exp x * macdonaldK ν x = (1 / 2) * ∫ v : ℝ, G x v := by
    intro x hx
    have hsx : 0 < √x := Real.sqrt_pos.2 hx
    rw [macdonaldK_eq_integral_cosh]
    have h := Measure.integral_comp_mul_left (fun u : ℝ => Real.exp (ν * u - x * Real.cosh u) * Real.exp x)
      (√x)⁻¹
    rw [inv_inv, abs_of_pos hsx, smul_eq_mul] at h
    simp only [hG]
    have e : ∫ v : ℝ, Real.exp (ν * (v / √x) - x * (Real.cosh (v / √x) - 1)) =
        ∫ v : ℝ, Real.exp (ν * ((√x)⁻¹ * v) - x * Real.cosh ((√x)⁻¹ * v)) * Real.exp x := by
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only
      rw [← Real.exp_add, div_eq_inv_mul]
      ring_nf
    rw [e, h, integral_mul_const]
    ring
  have hlim : Tendsto (fun x => ∫ v : ℝ, G x v) atTop (𝓝 (∫ v : ℝ, Real.exp (-(1 / 2) * v ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => Real.exp (ν ^ 2) * Real.exp (-(1 / 4) * v ^ 2)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x => (by fun_prop : Continuous (G x)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with x hx
      refine Eventually.of_forall fun v => ?_
      have hx0 : 0 < x := by linarith
      have hsx : 1 ≤ √x := by rw [Real.one_le_sqrt]; exact hx
      have hsx0 : 0 < √x := by linarith
      simp only [hG]
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hc := one_add_sq_div_two_le_cosh (v / √x)
      have hxx : x * (v / √x) ^ 2 = v ^ 2 := by
        rw [div_pow, Real.sq_sqrt hx0.le]; field_simp
      have h1 : x * (v ^ 2 / 2 / x) ≤ x * (Real.cosh (v / √x) - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hx0.le
        rw [div_pow, Real.sq_sqrt hx0.le] at hc
        have : v ^ 2 / 2 / x = v ^ 2 / x / 2 := by ring
        linarith
      rw [show x * (v ^ 2 / 2 / x) = v ^ 2 / 2 by field_simp] at h1
      have h2 : ν * (v / √x) ≤ |ν| * |v| := by
        calc ν * (v / √x) ≤ |ν * (v / √x)| := le_abs_self _
          _ = |ν| * (|v| / √x) := by rw [abs_mul, abs_div, abs_of_pos hsx0]
          _ ≤ |ν| * |v| := by
            gcongr
            exact div_le_self (abs_nonneg v) hsx
      have h3 : |ν| * |v| ≤ ν ^ 2 + v ^ 2 / 4 := by
        nlinarith [sq_nonneg (|ν| - |v| / 2), sq_abs ν, sq_abs v]
      linarith
    · exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
    · refine Eventually.of_forall fun v => ?_
      have h1 : Tendsto (fun x : ℝ => ν * (v / √x)) atTop (𝓝 0) := by
        have : Tendsto (fun x : ℝ => √x) atTop atTop := Real.tendsto_sqrt_atTop
        simpa using ((tendsto_const_nhds (x := v)).div_atTop this).const_mul ν
      have h2 := h1.sub (tendsto_mul_cosh_sub_one v)
      have h3 := (Real.continuous_exp.tendsto _).comp h2
      rw [show (0 : ℝ) - v ^ 2 / 2 = -(1 / 2) * v ^ 2 by ring] at h3
      exact h3
  have hgauss : ∫ v : ℝ, Real.exp (-(1 / 2) * v ^ 2) = √(2 * π) := by
    rw [integral_gaussian]; congr 1; field_simp
  rw [hgauss] at hlim
  have hfin := hlim.const_mul ((1 / 2) / √(π / 2))
  have hval : 1 / 2 / √(π / 2) * √(2 * π) = 1 := by
    have hp : 0 < √(π / 2) := Real.sqrt_pos.2 (by positivity)
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq hp.ne', one_div_mul_eq_div,
      show (2 * π) = 2 ^ 2 * (π / 2) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
    ring
  rw [hval] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hsx : 0 < √x := Real.sqrt_pos.2 hx
  have e1 : ∫ v : ℝ, G x v = 2 * (√x * Real.exp x * macdonaldK ν x) := by
    rw [hrep x hx]; ring
  rw [e1, ← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 * x),
    Real.sqrt_mul two_pos.le, Real.exp_neg]
  have hp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  rw [Real.sqrt_div' _ two_pos.le]
  field_simp

/-! ## The recurrence relation -/

/-- **`d/dρ (ρ^ν K_ν(ρ)) = −ρ^ν K_{ν−1}(ρ)`**, `ρ > 0`. -/
theorem hasDerivAt_rpow_mul_macdonaldK (ν : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r => r ^ ν * macdonaldK ν r) (-(ρ ^ ν * macdonaldK (ν - 1) ρ)) ρ := by
  have h := hasDerivAt_rpow_neg_mul_macdonaldK (-ν) hρ
  simp only [neg_neg, macdonaldK_neg] at h
  rwa [show -ν + 1 = -(ν - 1) by ring, macdonaldK_neg] at h

/-- **The recurrence relation** `K_{ν+1}(x) = K_{ν−1}(x) + (2ν/x) K_ν(x)`, `x > 0`. -/
theorem macdonaldK_add_one (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    macdonaldK (ν + 1) x = macdonaldK (ν - 1) x + 2 * ν / x * macdonaldK ν x := by
  have h1 := hasDerivAt_rpow_mul_macdonaldK ν hx
  have h2 := ((Real.hasDerivAt_rpow_const (p := 2 * ν) (Or.inl hx.ne')).mul
    (hasDerivAt_rpow_neg_mul_macdonaldK ν hx))
  have heq : (fun r => r ^ (2 * ν) * (r ^ (-ν) * macdonaldK ν r)) =ᶠ[𝓝 x] fun r => r ^ ν * macdonaldK ν r := by
    filter_upwards [Ioi_mem_nhds hx] with r hr
    have hr : (0 : ℝ) < r := hr
    rw [← mul_assoc, ← Real.rpow_add hr]; ring_nf
  have hu := (h2.congr_of_eventuallyEq heq.symm).unique h1
  have hxν : 0 < x ^ ν := Real.rpow_pos_of_pos hx ν
  have e1 : x ^ (2 * ν - 1) * x ^ (-ν) = x ^ ν / x := by
    rw [← Real.rpow_add hx, show 2 * ν - 1 + -ν = ν - 1 by ring, Real.rpow_sub_one hx.ne']
  have e2 : x ^ (2 * ν) * x ^ (-ν) = x ^ ν := by
    rw [← Real.rpow_add hx]; ring_nf
  have key : 2 * ν * (x ^ ν / x) * macdonaldK ν x - x ^ ν * macdonaldK (ν + 1) x =
      -(x ^ ν * macdonaldK (ν - 1) x) := by
    rw [← hu, ← e1, ← e2]; ring
  have h0 : x ^ ν * (macdonaldK (ν + 1) x - macdonaldK (ν - 1) x - 2 * ν / x * macdonaldK ν x) = 0 := by
    linear_combination (-1 : ℝ) * key
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h hxν.ne'
  · linarith

/-- `K_ν` is measurable. -/
theorem measurable_macdonaldK (ν : ℝ) : Measurable (macdonaldK ν) := by
  have h : StronglyMeasurable (Function.uncurry fun (x t : ℝ) => t ^ (ν - 1) * Real.exp (-(x / 2) * (t + t⁻¹))) :=
    (((measurable_snd.pow_const _).mul (((measurable_fst.div_const 2).neg.mul
      (measurable_snd.add measurable_snd.inv)).exp))).stronglyMeasurable
  exact measurable_const.mul (h.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

end ClassicalAnalysis
