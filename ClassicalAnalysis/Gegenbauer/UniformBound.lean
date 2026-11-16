/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gegenbauer.GeneratingFunction

/-!
# The uniform bound of the Gegenbauer polynomials

**The bound** [DLMF, (18.14.4)]: for `μ > 0` and `t ∈ [−1, 1]`,

`|C_n^μ(t)| ≤ C_n^μ(1)`   (`abs_gegenbauerPolynomial_eval_le_eval_one`).

## The argument

For `e` on the unit circle, `1 − 2 Re(e) w + w² = (1 − we)(1 − wē)`, and for `|w| < 1` both factors
have positive real part, so the principal powers multiply (`mul_cpow_of_re_pos`) and the generating
function is the product of two binomial series `∑ₖ aₖ (we)ᵏ`, `∑ₖ aₖ (wē)ᵏ`,
`aₖ = (μ)ₖ/k!` (`gegenbauerBinomialCoeff`).  Their Cauchy product and the uniqueness of
power-series coefficients at `0` give **the expansion on the unit circle** [DLMF, (18.5.11)]

`C_n^μ(Re e) = ∑_{k ≤ n} aₖ a_{n−k} eᵏ ē^{n−k}`   (`ofReal_gegenbauerPolynomial_eval_re_eq_sum`),

i.e. `C_n^μ(cos θ) = ∑_k aₖ a_{n−k} cos((n − 2k)θ)`.  For `μ > 0` every `aₖ` is positive, so the
triangle inequality bounds `|C_n^μ(t)|`, `t = Re e`, by the value `∑_k aₖ a_{n−k}` of the sum at
`e = 1`, which is `C_n^μ(1)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Nat ComplexConjugate

open Finset

namespace ClassicalAnalysis

/-- The coefficient `aₖ = (μ)ₖ/k!` of the binomial series `(1 − u)^{−μ} = ∑ₖ aₖ uᵏ`. -/
def gegenbauerBinomialCoeff (μ : ℝ) (k : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval μ / (k ! : ℝ)

theorem gegenbauerBinomialCoeff_pos {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    0 < gegenbauerBinomialCoeff μ k :=
  div_pos (ascPochhammer_pos k μ hμ) (Nat.cast_pos.2 (Nat.factorial_pos k))

/-- `|aₖ(μ)| ≤ aₖ(|μ|)`. -/
theorem abs_gegenbauerBinomialCoeff_le (μ : ℝ) (k : ℕ) :
    |gegenbauerBinomialCoeff μ k| ≤ gegenbauerBinomialCoeff |μ| k := by
  rw [gegenbauerBinomialCoeff, gegenbauerBinomialCoeff, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_ascPochhammer_eval_le μ k)
    (Nat.cast_nonneg _)

/-- **Principal powers multiply on the right half-plane**: `(ab)^μ = a^μ b^μ` for
`Re a, Re b > 0`. -/
theorem mul_cpow_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (μ : ℂ) :
    (a * b) ^ μ = a ^ μ * b ^ μ := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ha))
  have h2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hb))
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hb0), Complex.cpow_def_of_ne_zero ha0,
    Complex.cpow_def_of_ne_zero hb0,
    Complex.log_mul ha0 hb0 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩, add_mul,
    Complex.exp_add]

/-- The binomial series `∑ₖ aₖ uᵏ` converges absolutely for `‖u‖ < 1`. -/
theorem summable_norm_gegenbauerBinomialCoeff_mul_pow (μ : ℝ) {u : ℂ} (hu : ‖u‖ < 1) :
    Summable fun k => ‖((gegenbauerBinomialCoeff μ k : ℝ) : ℂ) * u ^ k‖ := by
  have hs := (hasSum_ascPochhammer_div_factorial_mul_pow |μ|
    (u := ‖u‖) (by rwa [abs_norm])).summable
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_gegenbauerBinomialCoeff_le μ k) (by positivity)

/-- The coefficients of the product of the two binomial series:
`∑_{k ≤ n} aₖ a_{n−k} eᵏ ē^{n−k}`. -/
def gegenbauerCircleCoeff (μ : ℝ) (e : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ range (n + 1), ((gegenbauerBinomialCoeff μ k * gegenbauerBinomialCoeff μ (n - k) : ℝ) : ℂ) *
    e ^ k * conj e ^ (n - k)

/-- The Cauchy product of `∑ₖ aₖ (we)ᵏ` and `∑ₖ aₖ (wē)ᵏ`, termwise. -/
theorem sum_range_mul_gegenbauerBinomialCoeff (μ : ℝ) (e w : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1), ((gegenbauerBinomialCoeff μ k : ℝ) : ℂ) * (w * e) ^ k *
        (((gegenbauerBinomialCoeff μ (n - k) : ℝ) : ℂ) * (w * conj e) ^ (n - k)) =
      gegenbauerCircleCoeff μ e n * w ^ n := by
  rw [gegenbauerCircleCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hw : w ^ n = w ^ k * w ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [hw, mul_pow, mul_pow]
  push_cast
  ring

/-- **The generating function as a product** on the unit disc: for `‖e‖ = 1`, `‖w‖ < 1`,
`∑_n (∑_{k ≤ n} aₖ a_{n−k} eᵏ ē^{n−k}) wⁿ = (1 − 2 Re(e) w + w²)^{−μ}`. -/
theorem hasSum_gegenbauerCircleCoeff_mul_pow (μ : ℝ) {e : ℂ} (he : ‖e‖ = 1) {w : ℂ}
    (hw : ‖w‖ < 1) :
    HasSum (fun n => gegenbauerCircleCoeff μ e n * w ^ n)
      (gegenbauerGeneratingFunction μ e.re w) := by
  have hwe : ‖w * e‖ < 1 := by rwa [norm_mul, he, mul_one]
  have hwe' : ‖w * conj e‖ < 1 := by rwa [norm_mul, Complex.norm_conj, he, mul_one]
  have h := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_gegenbauerBinomialCoeff_mul_pow μ hwe)
    (summable_norm_gegenbauerBinomialCoeff_mul_pow μ hwe')
  simp only [sum_range_mul_gegenbauerBinomialCoeff] at h
  have h1 : ∑' k, ((gegenbauerBinomialCoeff μ k : ℝ) : ℂ) * (w * e) ^ k =
      1 / (1 - w * e) ^ (μ : ℂ) :=
    (hasSum_ascPochhammer_div_factorial_mul_pow_complex μ hwe).tsum_eq
  have h2 : ∑' k, ((gegenbauerBinomialCoeff μ k : ℝ) : ℂ) * (w * conj e) ^ k =
      1 / (1 - w * conj e) ^ (μ : ℂ) :=
    (hasSum_ascPochhammer_div_factorial_mul_pow_complex μ hwe').tsum_eq
  rw [h1, h2] at h
  convert h using 1
  have hre : ∀ v : ℂ, ‖v‖ = 1 → 0 < (1 - w * v).re := fun v hv => by
    have := Complex.re_le_norm (w * v)
    rw [norm_mul, hv, mul_one] at this
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hfac : 1 - 2 * (e.re : ℂ) * w + w ^ 2 = (1 - w * e) * (1 - w * conj e) := by
    have hadd : e + conj e = 2 * (e.re : ℂ) := by rw [Complex.add_conj]; push_cast; ring
    have hmul : e * conj e = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]; norm_num
    linear_combination w * hadd - w ^ 2 * hmul
  rw [gegenbauerGeneratingFunction, hfac,
    mul_cpow_of_re_pos (hre e he) (hre _ (by rw [Complex.norm_conj, he])), one_div_mul_one_div]

/-- The product series as a power series at `0` on the ball of radius `1/2`. -/
theorem hasFPowerSeriesOnBall_gegenbauerCircleCoeff (μ : ℝ) {e : ℂ} (he : ‖e‖ = 1) :
    HasFPowerSeriesOnBall (gegenbauerGeneratingFunction μ e.re)
      (FormalMultilinearSeries.ofScalars ℂ (gegenbauerCircleCoeff μ e)) 0 (1 / 2 : NNReal) where
  r_le := by
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    have hw : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by rw [Complex.norm_real]; norm_num
    have hwe : ‖((1 / 2 : ℝ) : ℂ) * e‖ < 1 := by rwa [norm_mul, he, mul_one]
    have hwe' : ‖((1 / 2 : ℝ) : ℂ) * conj e‖ < 1 := by
      rwa [norm_mul, Complex.norm_conj, he, mul_one]
    have hs := summable_norm_sum_mul_range_of_summable_norm
      (summable_norm_gegenbauerBinomialCoeff_mul_pow μ hwe)
      (summable_norm_gegenbauerBinomialCoeff_mul_pow μ hwe')
    simp only [sum_range_mul_gegenbauerBinomialCoeff] at hs
    refine hs.congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real]
    norm_num
  r_pos := by norm_num
  hasSum := fun {y} hy => by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] at hy
    have hy' : ‖y‖ < 1 / 2 := by
      have : (‖y‖₊ : ENNReal) < ((1 / 2 : NNReal) : ENNReal) := hy
      exact_mod_cast ENNReal.coe_lt_coe.mp this
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    exact hasSum_gegenbauerCircleCoeff_mul_pow μ he (by linarith)

/-- **The expansion on the unit circle** [DLMF, (18.5.11)]: for every real `μ` and `‖e‖ = 1`,
`C_n^μ(Re e) = ∑_{k ≤ n} aₖ a_{n−k} eᵏ ē^{n−k}`, `aₖ = (μ)ₖ/k!`; for `e = e^{iθ}` this is
`C_n^μ(cos θ) = ∑_k aₖ a_{n−k} cos((n − 2k)θ)`. -/
theorem ofReal_gegenbauerPolynomial_eval_re_eq_sum (μ : ℝ) {e : ℂ} (he : ‖e‖ = 1) (n : ℕ) :
    (((gegenbauerPolynomial μ n).eval e.re : ℝ) : ℂ) = gegenbauerCircleCoeff μ e n := by
  have ht : |e.re| ≤ 1 := he ▸ Complex.abs_re_le_norm e
  have h := (hasFPowerSeriesOnBall_gegenbauerGeneratingFunction μ ht).hasFPowerSeriesAt
    |>.eq_formalMultilinearSeries (hasFPowerSeriesOnBall_gegenbauerCircleCoeff μ he).hasFPowerSeriesAt
  have := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n fun _ => 1) h
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
    using this

/-- `C_n^μ(1) = ∑_{k ≤ n} aₖ a_{n−k}`. -/
theorem gegenbauerPolynomial_eval_one_eq_sum (μ : ℝ) (n : ℕ) :
    (gegenbauerPolynomial μ n).eval 1 =
      ∑ k ∈ range (n + 1), gegenbauerBinomialCoeff μ k * gegenbauerBinomialCoeff μ (n - k) := by
  have h := ofReal_gegenbauerPolynomial_eval_re_eq_sum μ (e := 1) (by simp) n
  rw [gegenbauerCircleCoeff] at h
  simp only [Complex.one_re, map_one, one_pow, mul_one] at h
  exact_mod_cast h

/-- **The uniform bound of the Gegenbauer polynomials** [DLMF, (18.14.4)]:
`|C_n^μ(t)| ≤ C_n^μ(1)` for `μ > 0` and `t ∈ [−1, 1]`. -/
theorem abs_gegenbauerPolynomial_eval_le_eval_one {μ : ℝ} (hμ : 0 < μ) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(gegenbauerPolynomial μ n).eval t| ≤ (gegenbauerPolynomial μ n).eval 1 := by
  set e : ℂ := Complex.exp ((Real.arccos t : ℂ) * Complex.I)
  have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hre : e.re = t := by rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos ht.1 ht.2]
  have h := ofReal_gegenbauerPolynomial_eval_re_eq_sum μ he n
  rw [hre] at h
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h,
    gegenbauerPolynomial_eval_one_eq_sum, gegenbauerCircleCoeff]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, he, one_pow, one_pow, mul_one,
    mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (gegenbauerBinomialCoeff_pos hμ k) (gegenbauerBinomialCoeff_pos hμ _))]

end ClassicalAnalysis
