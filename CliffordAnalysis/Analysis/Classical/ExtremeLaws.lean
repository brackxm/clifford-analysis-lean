/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Classical.ClassicalLaws
public import CliffordAnalysis.Analysis.Classical.DiscreteLaws
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Extremes of independent variables

Maxima and minima of `n` independent variables under mathlib's product measure on `Fin n → ℝ`,
their extreme value limits, the mean of exponential maxima, and the sums of uniforms and of
exponentials:

* `measureReal_pi_forall_le`, `measureReal_pi_uniform_forall_le`,
  `tendsto_measureReal_pi_expMeasure_le_add_log` — `P(max_{i ≤ n} Xᵢ ≤ t) = F(t)ⁿ`, so `tⁿ` for uniforms,
  and **the Gumbel limit** `P(max_{i ≤ n} Xᵢ − log n ≤ t) → e^{−e^{−t}}` for independent `Exp(1)` variables.
* `measureReal_pi_forall_gt`, `measureReal_pi_expMeasure_forall_gt`,
  `tendsto_measureReal_pi_uniform_forall_gt`, `tendsto_measureReal_pi_paretoMeasure_le` — the minimum
  of `n` independent `Exp(r)` variables is `Exp(nr)`, `n min_i Uᵢ` tends to `Exp(1)` for uniforms, and
  **the Fréchet limit** `P(max_{i ≤ n} Xᵢ ≤ n^{1/r} t) → e^{−t^{−r}}` for `Pareto(1, r)` variables.
* `tendsto_measureReal_pi_uniform_forall_le_one_sub` — the Weibull limit
  `P(n(1 − max_i Uᵢ) ≥ t) → e^{−t}` for uniforms.
* `integrableOn_exp_mul_one_sub_exp_pow`, `integral_Ioi_exp_mul_one_sub_exp_pow`,
  `integral_iSup_pi_expMeasure` — **the mean of the maximum of `n` exponential variables is the
  harmonic number**, `E max_{i ≤ n} Xᵢ = 1 + 1/2 + ⋯ + 1/n` for `Exp(1)`, by the layer-cake formula,
  so `E max_{i ≤ n} Xᵢ − log n → γ` (`tendsto_integral_iSup_pi_expMeasure_sub_log`), the mean of the
  Gumbel limit;
  for uniforms the maximum of `n` is `Beta(n, 1)` (`map_iSup_pi_uniform`), of mean `n/(n + 1)`
  (`integral_iSup_pi_uniform`), and the minimum `Beta(1, n)` (`map_iInf_pi_uniform`), of mean
  `1/(n + 1)` (`integral_iInf_pi_uniform`), so the range has mean `(n − 1)/(n + 1)`
  (`integral_iSup_sub_iInf_pi_uniform`), `E|U − V| = 1/3` for two.
* `measureReal_broken_stick_section`, `measureReal_broken_stick` — **the broken stick**: two
  independent uniform cuts of `[0, 1]` give three pieces forming a triangle with probability `1/4`,
  the section at `u` having length `min(u, 1 − u)`.
* `measureReal_restrict_Ioo_zero_one_Iio`, `measureReal_buffon` — **Buffon's needle**: a needle of
  length `l` on a floor ruled at spacing `d ≥ l` crosses a line with probability `2l/(πd)`.
* `integral_zero_one_sqrt_one_sub_sq`, `measureReal_prod_uniform_sq_add_sq_le_one` — **Monte Carlo for
  `π`**: two independent uniforms fall in the quarter disc `U² + V² ≤ 1` with probability `π/4`;
  `measureReal_prod_uniform_sq_add_sq_le`, `measureReal_prod_uniform_sq_add_sq_add_sq_le_one` — of
  radius `r ≤ 1`, `πr²/4`, and three fall in the octant of the unit ball with probability `π/6`;
  `ae_tendsto_sum_infinitePi_div`, `ae_tendsto_card_sq_add_sq_le_one_div` — Monte Carlo integration
  converges almost surely, `(1/n) ∑_{i < n} f(ωᵢ) → ∫ f dμ` for independent samples `ωᵢ ~ μ` (the
  strong law), so the proportion of uniform points of the square in the quarter disc tends to `π/4`.
* `card_sq_add_sq_le_eq_sum`, `integral_zero_sqrt_sq_sub_sq`, `tendsto_card_sq_add_sq_le_div_sq` —
  **Gauss's circle problem, the leading term**: the lattice points `(a, b) ∈ ℕ²` with `a² + b² ≤ R²`
  number `~ πR²/4`, by comparing the column heights `⌊√(R² − a²)⌋` with `∫₀^R √(R² − t²) dt`.
* `map_sum_indicator_pi_uniform` — **the number of uniforms below `t` is binomial**:
  `#{i : Uᵢ ≤ t} ~ Bin(n, t)` for `n` independent uniforms; `hasDerivAt_binomial_term`,
  `sum_Icc_binomial_eq_integral`, `measureReal_pi_uniform_le_card_eq_integral` — the binomial tail is an
  incomplete Beta integral, so **the `k`-th smallest of `n` uniforms is `Beta(k, n + 1 − k)`**.
* `gaussianPDFReal_add_div_div`, `tendsto_measureReal_pi_gaussianReal_forall_le`,
  `gaussianPDFReal_le_of_le`, `exists_gaussian_maxima_constants`,
  `exists_tendsto_measureReal_pi_gaussianReal_forall_le` — **the Gumbel limit for Gaussian maxima**:
  `P(max_{i < n} Xᵢ ≤ aₙ + x/aₙ) → e^{−e^{−x}}` for independent standard Gaussians, for any `aₙ → ∞`
  with `n φ(aₙ)/aₙ → 1`, through the Mills ratio `u γ(u, ∞)/φ(u) → 1` and
  `φ(aₙ + x/aₙ)/φ(aₙ) = e^{−x − x²/(2aₙ²)}`; such `aₙ` exist, with `n φ(aₙ)/aₙ = 1`.
* `measureReal_pi_uniform_sum_le`, `hasSum_measureReal_pi_uniform_sum_le_one` — **the volume of
  the simplex**, `P(U₁ + ⋯ + Uₙ ≤ t) = tⁿ/n!` for `0 ≤ t ≤ 1`, by integrating out one coordinate,
  so **`e` from uniform variables**: `∑_{n ≥ 0} P(U₁ + ⋯ + Uₙ ≤ 1) = e`, the mean number of
  uniforms needed to exceed `1`.
* `map_sum_pi_expMeasure`, `measureReal_pi_expMeasure_sum_le_lt` — **exponential interarrival times
  give a Poisson count**: the sum of `n + 1` independent `Exp(r)` variables is `Γ(n + 1, r)`, and
  `P(S_{m+1} ≤ t < S_{m+2}) = e^{−rt} (rt)^{m+1}/(m + 1)!` for the partial sums `Sₖ`.

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Nat

namespace CliffordAnalysis

/-- The distribution function of the maximum of `n` independent variables:
`P(max_i Xᵢ ≤ t) = F(t)ⁿ`. -/
theorem measureReal_pi_forall_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (t : ℝ) :
    (Measure.pi fun _ : Fin n => μ).real {x | ∀ i, x i ≤ t} = μ.real (Iic t) ^ n := by
  have e : {x : Fin n → ℝ | ∀ i, x i ≤ t} = Set.pi univ fun _ => Iic t := by
    ext x; simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, mem_Iic, forall_const]
  rw [e, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ← measureReal_def]

/-- **The Gumbel limit for exponential maxima**: for independent `X₁, …, Xₙ ~ Exp(1)`,
`P(max_i Xᵢ − log n ≤ t) → e^{−e^{−t}}`. -/
theorem tendsto_measureReal_pi_expMeasure_le_add_log (t : ℝ) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => expMeasure 1).real
        {x | ∀ i, x i ≤ t + Real.log n}) atTop (𝓝 (rexp (-rexp (-t)))) := by
  have := isProbabilityMeasure_expMeasure one_pos
  have h := Real.tendsto_one_add_div_pow_exp (-rexp (-t))
  refine h.congr' ?_
  have hev : ∀ᶠ n : ℕ in atTop, rexp (-t) ≤ n := by
    obtain ⟨N, hN⟩ := exists_nat_ge (rexp (-t))
    exact eventually_atTop.2 ⟨N, fun n hn => hN.trans (by exact_mod_cast hn)⟩
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpos : 0 ≤ t + Real.log n := by
    have := Real.log_le_log (Real.exp_pos _) hn
    rw [Real.log_exp] at this
    linarith
  rw [measureReal_pi_forall_le, ← cdf_eq_real, cdf_expMeasure_eq one_pos]
  simp only [hpos, ↓reduceIte, one_mul]
  congr 1
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log n), Real.exp_log hn']
  ring

/-- The maximum of `n` independent uniform variables: `P(max_i Uᵢ ≤ t) = tⁿ`, `0 ≤ t ≤ 1`, the
distribution function of `Beta(n, 1)`. -/
theorem measureReal_pi_uniform_forall_le (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Ioo 0 1)).real
      {x | ∀ i, x i ≤ t} = t ^ n := by
  have := isProbabilityMeasureBeta (α := 1) (β := 1) one_pos one_pos
  rw [← betaMeasure_one_one, measureReal_pi_forall_le, measureReal_betaMeasure_one_Iic one_pos ht0 ht1,
    Real.rpow_one]

/-- The survival function of the minimum of `n` independent variables:
`P(min_i Xᵢ > t) = P(X > t)ⁿ`. -/
theorem measureReal_pi_forall_gt (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (t : ℝ) :
    (Measure.pi fun _ : Fin n => μ).real {x | ∀ i, t < x i} = μ.real (Ioi t) ^ n := by
  have e : {x : Fin n → ℝ | ∀ i, t < x i} = Set.pi univ fun _ => Ioi t := by
    ext x; simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, mem_Ioi, forall_const]
  rw [e, measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ← measureReal_def]

/-- **The minimum of `n` exponential variables**: `P(min_i Xᵢ > t) = e^{−nrt}` for independent
`X₁, …, Xₙ ~ Exp(r)`, `t ≥ 0`. -/
theorem measureReal_pi_expMeasure_forall_gt {r : ℝ} (hr : 0 < r) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => expMeasure r).real {x | ∀ i, t < x i} = rexp (-(n * r * t)) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [measureReal_pi_forall_gt, measureReal_expMeasure_Ioi hr ht, ← Real.exp_nat_mul]
  ring_nf

/-- **The minimum of `n` uniform variables, rescaled, is asymptotically exponential**:
`P(n min_i Uᵢ > t) → e^{−t}`, `t ≥ 0`. -/
theorem tendsto_measureReal_pi_uniform_forall_gt {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Ioo 0 1)).real
        {x | ∀ i, t / n < x i}) atTop (𝓝 (rexp (-t))) := by
  have hμ : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo 0 1)) := ⟨by simp⟩
  refine (Real.tendsto_one_add_div_pow_exp (-t)).congr' ?_
  have hev : ∀ᶠ n : ℕ in atTop, t ≤ n := by
    obtain ⟨N, hN⟩ := exists_nat_ge t
    exact eventually_atTop.2 ⟨N, fun n hn => hN.trans (by exact_mod_cast hn)⟩
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [measureReal_pi_forall_gt, measureReal_def, Measure.restrict_apply measurableSet_Ioi]
  have h0 : 0 ≤ t / n := by positivity
  have h1 : t / n ≤ 1 := (div_le_one hn').2 hn
  rcases h1.lt_or_eq with h1 | h1
  · rw [show Ioi (t / n) ∩ Ioo 0 1 = Ioo (t / n) 1 by
        ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]; constructor
        · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    congr 1
    ring
  · rw [h1, show Ioi (1 : ℝ) ∩ Ioo 0 1 = ∅ by
        ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
        intro h _; linarith, measure_empty, ENNReal.toReal_zero]
    rw [div_eq_one_iff_eq hn'.ne'] at h1
    rw [h1, neg_div, div_self hn'.ne']
    norm_num

/-- **The Fréchet limit for Pareto maxima**: for independent `X₁, …, Xₙ ~ Pareto(1, r)`,
`P(max_i Xᵢ ≤ n^{1/r} t) → e^{−t^{−r}}`, `t > 0`. -/
theorem tendsto_measureReal_pi_paretoMeasure_le {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => paretoMeasure 1 r).real
        {x | ∀ i, x i ≤ (n : ℝ) ^ r⁻¹ * t}) atTop (𝓝 (rexp (-t ^ (-r)))) := by
  have := isProbabilityMeasure_paretoMeasure one_pos hr
  refine (Real.tendsto_one_add_div_pow_exp (-t ^ (-r))).congr' ?_
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) ^ r⁻¹ * t := by
    filter_upwards [((tendsto_rpow_atTop (inv_pos.2 hr)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / t)] with n hn
    simp only [Function.comp_apply] at hn
    rw [div_le_iff₀ ht] at hn
    exact hn
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [measureReal_pi_forall_le, ← cdf_eq_real, cdf_paretoMeasure one_pos hr]
  simp only [hn, ↓reduceIte]
  congr 1
  rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow, Real.mul_rpow (by positivity) ht.le,
    ← Real.rpow_mul hn'.le, inv_mul_cancel₀ hr.ne', Real.rpow_one, Real.rpow_neg ht.le]
  field_simp
  ring

/-- **The Weibull limit for uniform maxima**: for independent uniforms `U₁, …, Uₙ`,
`P(n(1 − max_i Uᵢ) ≥ t) = P(max_i Uᵢ ≤ 1 − t/n) → e^{−t}`, `t ≥ 0`. -/
theorem tendsto_measureReal_pi_uniform_forall_le_one_sub {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Ioo 0 1)).real
        {x | ∀ i, x i ≤ 1 - t / n}) atTop (𝓝 (rexp (-t))) := by
  refine (Real.tendsto_one_add_div_pow_exp (-t)).congr' ?_
  have hev : ∀ᶠ n : ℕ in atTop, t ≤ n := by
    obtain ⟨N, hN⟩ := exists_nat_ge t
    exact eventually_atTop.2 ⟨N, fun n hn => hN.trans (by exact_mod_cast hn)⟩
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h0 : 0 ≤ 1 - t / n := by rw [sub_nonneg, div_le_one hn']; exact hn
  have h1 : 1 - t / n ≤ 1 := sub_le_self 1 (by positivity)
  rw [measureReal_pi_uniform_forall_le n h0 h1]
  congr 1
  ring

/-- `t ↦ e^{−t} (1 − e^{−t})ᵏ` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_mul_one_sub_exp_pow (k : ℕ) :
    IntegrableOn (fun t => rexp (-t) * (1 - rexp (-t)) ^ k) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_exp_neg_Ioi 0) (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) => ?_)
  have h1 : 0 ≤ 1 - rexp (-t) := by
    have := Real.exp_le_one_iff.2 (show -t ≤ 0 by linarith); linarith
  have h2 : 1 - rexp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc rexp (-t) * (1 - rexp (-t)) ^ k ≤ rexp (-t) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ h1 h2) (Real.exp_pos _).le
    _ = rexp (-t) := mul_one _

/-- `∫_0^∞ e^{−t} (1 − e^{−t})ᵏ dt = 1/(k + 1)`. -/
theorem integral_Ioi_exp_mul_one_sub_exp_pow (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), rexp (-t) * (1 - rexp (-t)) ^ k = 1 / (k + 1) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t => (1 - rexp (-t)) ^ (k + 1) / ((k : ℝ) + 1))
      (rexp (-t) * (1 - rexp (-t)) ^ k) t := fun t _ => by
    have h := (((hasDerivAt_neg t).exp.const_sub 1).pow (k + 1)).div_const ((k : ℝ) + 1)
    convert h using 1
    push_cast
    field_simp
  have hint := integrableOn_exp_mul_one_sub_exp_pow k
  have hlim : Tendsto (fun t => (1 - rexp (-t)) ^ (k + 1) / ((k : ℝ) + 1)) atTop
      (𝓝 (1 / ((k : ℝ) + 1))) := by
    have : Tendsto (fun t : ℝ => 1 - rexp (-t)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero
    simpa using (this.pow (k + 1)).div_const ((k : ℝ) + 1)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop) hd hint hlim]
  simp

/-- **The mean of the maximum of `n` exponential variables is the harmonic number**:
`E max_{i ≤ n} Xᵢ = 1 + 1/2 + ⋯ + 1/n` for independent `X₁, …, Xₙ ~ Exp(1)`, by the layer-cake
formula, `1 − (1 − e^{−t})ⁿ = e^{−t} ∑_{k < n} (1 − e^{−t})ᵏ`. -/
theorem integral_iSup_pi_expMeasure (n : ℕ) :
    ∫ x, (⨆ i, x i) ∂(Measure.pi fun _ : Fin n => expMeasure 1) =
      ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) := by
  rcases n with _ | m
  · simp
  have := isProbabilityMeasure_expMeasure one_pos
  set μ := Measure.pi fun _ : Fin (m + 1) => expMeasure 1
  have hmeas : Measurable (fun x : Fin (m + 1) → ℝ => ⨆ i, x i) :=
    Measurable.iSup fun i => measurable_pi_apply i
  have hpos : ∀ᵐ x ∂μ, ∀ i, 0 < x i := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (μ := fun _ : Fin (m + 1) => expMeasure 1) i).quasiMeasurePreserving.ae
      (ae_pos_gammaMeasure 1 1)
  have hnn : 0 ≤ᵐ[μ] (fun x : Fin (m + 1) → ℝ => ⨆ i, x i) :=
    hpos.mono fun x hx => (hx 0).le.trans (le_ciSup (Finite.bddAbove_range _) 0)
  have hid : Integrable (fun x : ℝ => |x|) (expMeasure 1) := by
    have h := integrable_rpow_gammaMeasure one_pos one_pos (p := 1) (by norm_num)
    simp only [Real.rpow_one] at h
    exact h.abs
  have hint : Integrable (fun x : Fin (m + 1) → ℝ => ⨆ i, x i) μ := by
    refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ =>
      integrable_comp_eval (μ := fun _ : Fin (m + 1) => expMeasure 1) (i := i) hid)
      hmeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i => x i)
    rw [← hj, Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  rw [hint.integral_eq_integral_meas_lt hnn]
  have htail : ∀ t ∈ Ioi (0 : ℝ), μ.real {x | t < ⨆ i, x i} =
      ∑ k ∈ Finset.range (m + 1), rexp (-t) * (1 - rexp (-t)) ^ k := fun t ht => by
    have e : {x : Fin (m + 1) → ℝ | t < ⨆ i, x i} = {x | ∀ i, x i ≤ t}ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_compl_iff, not_forall, not_le]
      rw [lt_ciSup_iff (Finite.bddAbove_range _)]
    have hm' : MeasurableSet {x : Fin (m + 1) → ℝ | ∀ i, x i ≤ t} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
    rw [e, measureReal_compl hm', measureReal_pi_forall_le, ← cdf_eq_real,
      cdf_expMeasure_eq one_pos]
    simp only [show (0 : ℝ) ≤ t from le_of_lt ht, ↓reduceIte, one_mul, probReal_univ]
    have hg := geom_sum_mul (1 - rexp (-t)) (m + 1)
    rw [← Finset.mul_sum]
    linear_combination hg
  rw [setIntegral_congr_fun measurableSet_Ioi htail, integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ => integral_Ioi_exp_mul_one_sub_exp_pow k
  · exact fun k _ => integrableOn_exp_mul_one_sub_exp_pow k

/-- The ratio of Gaussian densities at `a + x/a` and `a`: `φ(a + x/a)/φ(a) = e^{−x − x²/(2a²)}`. -/
theorem gaussianPDFReal_add_div_div {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    gaussianPDFReal 0 1 (a + x / a) / gaussianPDFReal 0 1 a = rexp (-x - x ^ 2 / (2 * a ^ 2)) := by
  have hφ := gaussianPDFReal_pos 0 1 a one_ne_zero
  rw [div_eq_iff hφ.ne']
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- **The Gumbel limit for Gaussian maxima**: for independent standard Gaussians and any `aₙ → ∞`
with `n φ(aₙ)/aₙ → 1`, `P(max_{i < n} Xᵢ ≤ aₙ + x/aₙ) → e^{−e^{−x}}`; the Mills ratio
`u γ(u, ∞)/φ(u) → 1` and `φ(aₙ + x/aₙ)/φ(aₙ) → e^{−x}` give `n γ(aₙ + x/aₙ, ∞) → e^{−x}`. -/
theorem tendsto_measureReal_pi_gaussianReal_forall_le {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hna : Tendsto (fun n : ℕ => n * (gaussianPDFReal 0 1 (a n) / a n)) atTop (𝓝 1)) (x : ℝ) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
        {y | ∀ i, y i ≤ a n + x / a n}) atTop (𝓝 (rexp (-rexp (-x)))) := by
  set u : ℕ → ℝ := fun n => a n + x / a n
  have hxa : Tendsto (fun n => x / a n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ha
  have hu : Tendsto u atTop atTop := ha.atTop_add hxa
  have hφ : ∀ y, 0 < gaussianPDFReal 0 1 y := fun y => gaussianPDFReal_pos 0 1 y one_ne_zero
  -- the four factors of `n γ(uₙ, ∞)`
  have h1 := tendsto_mul_millsRatio_atTop.comp hu
  have h2 : Tendsto (fun n => gaussianPDFReal 0 1 (u n) / gaussianPDFReal 0 1 (a n)) atTop
      (𝓝 (rexp (-x))) := by
    have hsq : Tendsto (fun n => x ^ 2 / (2 * a n ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_pow_atTop two_ne_zero).comp ha).const_mul_atTop two_pos)
    have h := ((tendsto_const_nhds (x := -x)).sub hsq).rexp
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [ha.eventually_gt_atTop 0] with n hn
    exact (gaussianPDFReal_add_div_div hn.ne' x).symm
  have h3 : Tendsto (fun n => a n / u n) atTop (𝓝 1) := by
    have hsq : Tendsto (fun n => x / a n ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp ha)
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := (1 : ℝ))).add hsq)
      (by norm_num)
    rw [add_zero, div_one] at h
    refine h.congr' ?_
    filter_upwards [ha.eventually_gt_atTop 0] with n hn
    simp only [Pi.div_apply, u]
    field_simp
  have hQ : Tendsto (fun n : ℕ => n * (gaussianReal 0 1).real (Ioi (u n))) atTop
      (𝓝 (rexp (-x))) := by
    have h := ((h1.mul h2).mul h3).mul hna
    rw [one_mul, mul_one, mul_one] at h
    refine h.congr' ?_
    filter_upwards [ha.eventually_gt_atTop 0, hu.eventually_gt_atTop 0] with n hn hun
    simp only [Function.comp_apply]
    have := hφ (u n); have := hφ (a n)
    field_simp
  have h := Real.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n => -(gaussianReal 0 1).real (Ioi (u n))) (t := -rexp (-x))
    (by simpa only [mul_neg] using hQ.neg)
  refine h.congr fun n => ?_
  rw [measureReal_pi_forall_le, ← sub_eq_add_neg, ← compl_Iic,
    measureReal_compl measurableSet_Iic, probReal_univ, sub_sub_cancel]

/-- `φ` decreases on `[0, ∞)`. -/
theorem gaussianPDFReal_le_of_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    gaussianPDFReal 0 1 t ≤ gaussianPDFReal 0 1 s := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  gcongr

/-- **Normalising constants for Gaussian maxima**: there are `aₙ → ∞` with `n φ(aₙ)/aₙ = 1` for
`n ≥ 1`, by the intermediate value theorem for the decreasing `φ(a)/a` on `(0, ∞)`. -/
theorem exists_gaussian_maxima_constants :
    ∃ a : ℕ → ℝ, Tendsto a atTop atTop ∧
      Tendsto (fun n : ℕ => n * (gaussianPDFReal 0 1 (a n) / a n)) atTop (𝓝 1) := by
  have hφ : ∀ y, 0 < gaussianPDFReal 0 1 y := fun y => gaussianPDFReal_pos 0 1 y one_ne_zero
  have hc := continuous_gaussianPDFReal_zero_one
  have hex : ∀ n : ℕ, 0 < n → ∃ b : ℝ, 0 < b ∧ gaussianPDFReal 0 1 b / b = 1 / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set ε := min 1 (n * gaussianPDFReal 0 1 1)
    set M := max 1 (n * gaussianPDFReal 0 1 0)
    have hε : 0 < ε := lt_min one_pos (mul_pos hn' (hφ 1))
    have hεM : ε ≤ M := (min_le_left _ _).trans (le_max_left _ _)
    have hcont : ContinuousOn (fun b => gaussianPDFReal 0 1 b / b) (Icc ε M) :=
      hc.continuousOn.div continuousOn_id fun b hb => (hε.trans_le hb.1).ne'
    have hlo : gaussianPDFReal 0 1 M / M ≤ 1 / n := by
      have hM : 0 < M := one_pos.trans_le (le_max_left _ _)
      rw [div_le_div_iff₀ hM hn', one_mul]
      calc gaussianPDFReal 0 1 M * n ≤ gaussianPDFReal 0 1 0 * n := by
            gcongr; exact gaussianPDFReal_le_of_le le_rfl hM.le
        _ = n * gaussianPDFReal 0 1 0 := mul_comm _ _
        _ ≤ M := le_max_right _ _
    have hhi : 1 / n ≤ gaussianPDFReal 0 1 ε / ε := by
      rw [div_le_div_iff₀ hn' hε, one_mul]
      calc ε ≤ n * gaussianPDFReal 0 1 1 := min_le_right _ _
        _ ≤ n * gaussianPDFReal 0 1 ε := by
            gcongr; exact gaussianPDFReal_le_of_le hε.le (min_le_left _ _)
        _ = gaussianPDFReal 0 1 ε * n := mul_comm _ _
    obtain ⟨b, hb, hb'⟩ := intermediate_value_Icc' hεM hcont ⟨hlo, hhi⟩
    exact ⟨b, hε.trans_le hb.1, hb'⟩
  choose! b hb0 hb using hex
  refine ⟨b, ?_, ?_⟩
  · rw [tendsto_atTop]
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt (max B 1 / gaussianPDFReal 0 1 (max B 1))
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    have hn0 : 0 < n := by omega
    by_contra hlt
    replace hlt := (not_le.1 hlt).le
    have hB : 0 < max B 1 := one_pos.trans_le (le_max_right _ _)
    have hle : b n ≤ max B 1 := hlt.trans (le_max_left _ _)
    have h1 := hb n hn0
    have h2 : gaussianPDFReal 0 1 (max B 1) / max B 1 ≤ gaussianPDFReal 0 1 (b n) / b n :=
      div_le_div₀ (hφ _).le (gaussianPDFReal_le_of_le (hb0 n hn0).le hle) (hb0 n hn0) hle
    rw [h1] at h2
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_le_div_iff₀ hB hn', one_mul] at h2
    have : (n : ℝ) ≤ max B 1 / gaussianPDFReal 0 1 (max B 1) := by
      rw [le_div_iff₀ (hφ _)]; linarith
    have : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hb n hn]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp

/-- **The Gumbel limit for Gaussian maxima, with constants**: there are `aₙ → ∞` such that
`P(max_{i < n} Xᵢ ≤ aₙ + x/aₙ) → e^{−e^{−x}}` for every `x`, for independent standard Gaussians. -/
theorem exists_tendsto_measureReal_pi_gaussianReal_forall_le :
    ∃ a : ℕ → ℝ, Tendsto a atTop atTop ∧ ∀ x : ℝ,
      Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => gaussianReal 0 1).real
        {y | ∀ i, y i ≤ a n + x / a n}) atTop (𝓝 (rexp (-rexp (-x)))) := by
  obtain ⟨a, ha, hna⟩ := exists_gaussian_maxima_constants
  exact ⟨a, ha, tendsto_measureReal_pi_gaussianReal_forall_le ha hna⟩

/-- **The volume of the simplex**: for independent uniforms `U₁, …, Uₙ` on `(0, 1)`,
`P(U₁ + ⋯ + Uₙ ≤ t) = tⁿ/n!` for `0 ≤ t ≤ 1`, and `0` for `t < 0`. -/
theorem measureReal_pi_uniform_sum_le (n : ℕ) {t : ℝ} (ht : t ≤ 1) :
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Ioo 0 1)).real
        {x | ∑ i, x i ≤ t} = if t < 0 then 0 else t ^ n / n ! := by
  have hU : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo 0 1)) := ⟨by simp⟩
  induction n generalizing t with
  | zero =>
    by_cases h : t < 0
    · simp [h, not_le.2 h]
    · simp [h, not_lt.1 h]
  | succ n ih =>
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => (volume : Measure ℝ).restrict (Ioo 0 1)) 0
    have hT : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 + ∑ j, p.2 j ≤ t} :=
      measurableSet_le (by fun_prop) measurable_const
    have he : {x : Fin (n + 1) → ℝ | ∑ i, x i ≤ t} =
        MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0 ⁻¹'
          {p : ℝ × (Fin n → ℝ) | p.1 + ∑ j, p.2 j ≤ t} := by
      ext x
      simp [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.tail]
    rw [he, measureReal_def, hmp.measure_preimage hT.nullMeasurableSet, ← measureReal_def,
      measureReal_prod_eq_integral_fst hT]
    set f : ℝ → ℝ := fun a => if t - a < 0 then 0 else (t - a) ^ n / (n ! : ℝ)
    have hslice : ∫ a, (Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Ioo 0 1)).real
        {y | (a, y) ∈ {p : ℝ × (Fin n → ℝ) | p.1 + ∑ j, p.2 j ≤ t}}
          ∂((volume : Measure ℝ).restrict (Ioo 0 1)) = ∫ a in Ioo 0 1, f a := by
      refine setIntegral_congr_fun measurableSet_Ioo fun a (ha : 0 < a ∧ a < 1) => ?_
      rw [show {y : Fin n → ℝ | (a, y) ∈ {p : ℝ × (Fin n → ℝ) | p.1 + ∑ j, p.2 j ≤ t}} =
        {y | ∑ j, y j ≤ t - a} by ext y; simp only [mem_ofPred_eq]; constructor <;> intro h <;>
          linarith, ih (by linarith)]
    rw [hslice]
    by_cases h0 : t < 0
    · simp only [h0, ↓reduceIte]
      refine integral_eq_zero_of_ae ((ae_restrict_iff' measurableSet_Ioo).2
        (ae_of_all _ fun a (ha : 0 < a ∧ a < 1) => ?_))
      simp only [f, Pi.zero_apply]
      rw [ite_eq_left (by linarith [ha.1])]
    · have ht0 : 0 ≤ t := not_lt.1 h0
      have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t := by
        rw [ae_iff]; simp
      rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
          (Ioo_subset_Ioo_right ht) (hne.mono fun x hx hxd => ?_)]
      · rw [setIntegral_congr_fun measurableSet_Ioo (g := fun a => (t - a) ^ n / (n ! : ℝ))
          fun a (ha : 0 < a ∧ a < t) => by simp only [f]; rw [ite_eq_right (by linarith [ha.2])],
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0,
          intervalIntegral.integral_comp_sub_left (fun x => x ^ n / (n ! : ℝ)) t,
          intervalIntegral.integral_div, integral_pow]
        simp only [h0, ↓reduceIte, sub_self, sub_zero, ne_eq, add_eq_zero, one_ne_zero,
          and_false, not_false_eq_true, zero_pow, Nat.factorial_succ, Nat.cast_mul]
        push_cast
        field_simp
      · obtain ⟨⟨h1, h2⟩, h3⟩ := hxd
        have : t < x := by
          rcases lt_or_ge x t with h | h
          · exact absurd ⟨h1, h⟩ h3
          · exact lt_of_le_of_ne h (Ne.symm hx)
        simp only [f]
        rw [ite_eq_left (by linarith)]

/-- **`e` from uniform variables**: `∑_{n ≥ 0} P(U₁ + ⋯ + Uₙ ≤ 1) = ∑ 1/n! = e`, so the number
`N = min{n : U₁ + ⋯ + Uₙ > 1}` of independent uniforms needed to exceed `1` has mean
`E N = ∑_{n ≥ 0} P(N > n) = e`. -/
theorem hasSum_measureReal_pi_uniform_sum_le_one :
    HasSum (fun n : ℕ => (Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Ioo 0 1)).real
      {x | ∑ i, x i ≤ 1}) (rexp 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h
  convert h using 1
  ext n
  rw [measureReal_pi_uniform_sum_le n le_rfl]
  simp

/-- **The maximum of `n` independent uniforms is `Beta(n, 1)`**, `n ≥ 1`: both have the distribution
function `tⁿ` on `[0, 1]`. -/
theorem map_iSup_pi_uniform (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ).restrict (Ioo 0 1)).map
      (fun x => ⨆ i, x i) = betaMeasure ((n : ℝ) + 1) 1 := by
  set μ := (volume : Measure ℝ).restrict (Ioo 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hn : (0 : ℝ) < n + 1 := by positivity
  have := isProbabilityMeasureBeta hn one_pos
  have hm : Measurable (fun x : Fin (n + 1) → ℝ => ⨆ i, x i) :=
    Measurable.iSup fun i => measurable_pi_apply i
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
  have e : (fun x : Fin (n + 1) → ℝ => ⨆ i, x i) ⁻¹' Iic t = {x | ∀ i, x i ≤ t} := by
    ext x; simp only [mem_preimage, mem_Iic, mem_ofPred_eq]; exact ciSup_le_iff (Finite.bddAbove_range _)
  rw [e]
  have hB : ∀ s, 0 ≤ s → s ≤ 1 → (betaMeasure ((n : ℝ) + 1) 1).real (Iic s) = s ^ (n + 1) :=
    fun s h0 h1 => by
      rw [measureReal_betaMeasure_one_Iic hn h0 h1, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
  rcases lt_or_ge t 0 with ht | ht
  · have h0 : (Measure.pi fun _ : Fin (n + 1) => μ).real {x | ∀ i, x i ≤ t} = 0 := by
      rw [measureReal_pi_forall_le, measureReal_def, Measure.restrict_apply measurableSet_Iic,
        show Iic t ∩ Ioo 0 1 = ∅ by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
          intro h1 h2; linarith]
      simp
    rw [h0]
    have hb0 := hB 0 le_rfl zero_le_one
    have := measureReal_mono (μ := betaMeasure ((n : ℝ) + 1) 1) (Iic_subset_Iic.2 ht.le)
    rw [hb0, zero_pow (Nat.succ_ne_zero n)] at this
    linarith [measureReal_nonneg (μ := betaMeasure ((n : ℝ) + 1) 1) (s := Iic t)]
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [measureReal_pi_uniform_forall_le _ ht ht1, hB t ht ht1]
  · have h1 : (Measure.pi fun _ : Fin (n + 1) => μ).real {x | ∀ i, x i ≤ t} = 1 := by
      rw [measureReal_pi_forall_le, measureReal_def, Measure.restrict_apply measurableSet_Iic,
        show Iic t ∩ Ioo 0 1 = Ioo 0 1 by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, and_iff_right_iff_imp]
          rintro ⟨-, h2⟩; linarith]
      simp
    rw [h1]
    have hb1 := hB 1 zero_le_one le_rfl
    rw [one_pow] at hb1
    have := measureReal_mono (μ := betaMeasure ((n : ℝ) + 1) 1) (Iic_subset_Iic.2 ht1.le)
    rw [hb1] at this
    linarith [measureReal_le_one (μ := betaMeasure ((n : ℝ) + 1) 1) (s := Iic t)]

/-- **The mean of the maximum of `n` uniforms**: `E max_{i ≤ n} Uᵢ = n/(n + 1)` (with `n + 1`
variables, `(n + 1)/(n + 2)`), the mean of `Beta(n, 1)`. -/
theorem integral_iSup_pi_uniform (n : ℕ) :
    ∫ x, (⨆ i, x i) ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ).restrict (Ioo 0 1)) =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
  have hm : Measurable (fun x : Fin (n + 1) → ℝ => ⨆ i, x i) :=
    Measurable.iSup fun i => measurable_pi_apply i
  have e := integral_map (μ := Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ).restrict (Ioo 0 1))
    hm.aemeasurable (f := fun y : ℝ => y) aestronglyMeasurable_id
  rw [← e, map_iSup_pi_uniform,
    (integral_id_betaMeasure (by positivity) one_pos).1]
  ring_nf

/-- **The sum of `n + 1` independent `Exp(r)` variables is `Γ(n + 1, r)`**, under the product
measure, by characteristic functions. -/
theorem map_sum_pi_expMeasure {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) => expMeasure r).map (fun x => ∑ i, x i) =
      gammaMeasure ((n : ℝ) + 1) r := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_gammaMeasure (a := (n : ℝ) + 1) (by positivity) hr
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_sum_pi_eq_prod, charFun_gammaMeasure_nat hr]
  simp [charFun_expMeasure hr, div_pow]

/-- **Exponential interarrival times give a Poisson count**: for independent `X₁, X₂, … ~ Exp(r)`
and `Sₖ = X₁ + ⋯ + Xₖ`, `P(S_{m+1} ≤ t < S_{m+2}) = e^{−rt} (rt)^{m+1}/(m + 1)!`, `t ≥ 0`: the
number of arrivals by time `t` of the process with these interarrival times is `Po(rt)`. -/
theorem measureReal_pi_expMeasure_sum_le_lt {r : ℝ} (hr : 0 < r) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin (m + 2) => expMeasure r).real
        {x | ∑ j : Fin (m + 1), x (Fin.castSucc j) ≤ t ∧ t < ∑ i, x i} =
      rexp (-(r * t)) * (r * t) ^ (m + 1) / (m + 1)! := by
  have hE := isProbabilityMeasure_expMeasure hr
  set μ := Measure.pi fun _ : Fin (m + 2) => expMeasure r
  set A := {x : Fin (m + 2) → ℝ | ∑ j : Fin (m + 1), x (Fin.castSucc j) ≤ t}
  set B := {x : Fin (m + 2) → ℝ | ∑ i, x i ≤ t}
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hB : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  have hset : {x : Fin (m + 2) → ℝ | ∑ j : Fin (m + 1), x (Fin.castSucc j) ≤ t ∧ t < ∑ i, x i} =
      A \ B := by
    ext x; simp only [mem_ofPred_eq, Set.mem_sdiff, not_le, A, B]
  -- `P(A) = Γ(m + 1, r)(−∞, t]`, the marginal of the first `m + 1` coordinates
  have hPA : μ.real A = (gammaMeasure ((m : ℝ) + 1) r).real (Iic t) := by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => expMeasure r) (Fin.last _)
    have hT : MeasurableSet {p : ℝ × (Fin (m + 1) → ℝ) | ∑ j, p.2 j ≤ t} :=
      measurableSet_le (by fun_prop) measurable_const
    have he : A = MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last _) ⁻¹'
        {p : ℝ × (Fin (m + 1) → ℝ) | ∑ j, p.2 j ≤ t} := by
      ext x
      simp [A, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.init]
    rw [he, measureReal_def, hmp.measure_preimage hT.nullMeasurableSet,
      show {p : ℝ × (Fin (m + 1) → ℝ) | ∑ j, p.2 j ≤ t} = univ ×ˢ {y | ∑ j, y j ≤ t} by
        ext p; simp, Measure.prod_prod, measure_univ, one_mul, ← map_sum_pi_expMeasure hr m,
      map_measureReal_apply (by fun_prop : Measurable fun y : Fin (m + 1) → ℝ => ∑ i, y i)
        measurableSet_Iic]
    rfl
  -- `P(B) = Γ(m + 2, r)(−∞, t]`
  have hPB : μ.real B = (gammaMeasure (((m + 1 : ℕ) : ℝ) + 1) r).real (Iic t) := by
    rw [← map_sum_pi_expMeasure hr (m + 1), map_measureReal_apply (by fun_prop) measurableSet_Iic]
    rfl
  -- `B ⊆ A` almost surely, as the last interarrival time is positive
  have hAB : μ.real (A ∩ B) = μ.real B := by
    refine measureReal_congr ?_
    have hpos := (measurePreserving_eval (μ := fun _ : Fin (m + 2) => expMeasure r)
      (Fin.last _)).quasiMeasurePreserving.ae (ae_pos_gammaMeasure 1 r)
    filter_upwards [hpos] with x hx
    simp only [A, B, eq_iff_iff, mem_inter_iff, mem_ofPred_eq, and_iff_right_iff_imp]
    intro h
    rw [Fin.sum_univ_castSucc] at h
    linarith
  rw [hset, show A \ B = A \ (A ∩ B) by simp, measureReal_sdiff inter_subset_left (hA.inter hB),
    hAB, hPA, hPB, measureReal_gammaMeasure_Iic_nat hr m ht,
    measureReal_gammaMeasure_Iic_nat hr (m + 1) ht, Finset.sum_range_succ (n := m + 1)]
  ring

/-- **The minimum of `n` independent uniforms is `Beta(1, n)`**: `min x = 1 − max(1 − x)` and
`x ↦ 1 − x` preserves the uniform law, so the law is the image of `Beta(n, 1)` under `x ↦ 1 − x`. -/
theorem map_iInf_pi_uniform (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ).restrict (Ioo 0 1)).map
      (fun x => ⨅ i, x i) = betaMeasure 1 ((n : ℝ) + 1) := by
  set U := (volume : Measure ℝ).restrict (Ioo 0 1)
  have hU : U.map (fun x => 1 - x) = U := by
    rw [show U = betaMeasure 1 1 from betaMeasure_one_one.symm, map_one_sub_betaMeasure]
  have hm1 : Measurable fun x : Fin (n + 1) → ℝ => fun i => 1 - x i := by fun_prop
  have hsup : Measurable (fun x : Fin (n + 1) → ℝ => ⨆ i, x i) :=
    Measurable.iSup fun i => measurable_pi_apply i
  have hpi : (Measure.pi fun _ : Fin (n + 1) => U).map (fun x i => 1 - x i) =
      Measure.pi fun _ : Fin (n + 1) => U := by
    have := isProbabilityMeasureBeta (α := 1) (β := 1) one_pos one_pos
    rw [Measure.pi_map_pi (fun _ => by fun_prop), hU]
  have e : (fun x : Fin (n + 1) → ℝ => ⨅ i, x i) =
      (fun y => 1 - y) ∘ (fun x : Fin (n + 1) → ℝ => ⨆ i, x i) ∘ (fun x i => 1 - x i) := by
    ext x
    simp only [Function.comp_apply]
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun i => x i)
    have h : (⨆ i, (1 - x i)) = 1 - ⨅ i, x i := by
      rw [← hj]
      refine le_antisymm (ciSup_le fun i => ?_) ?_
      · have := ciInf_le (Finite.bddBelow_range (fun i => x i)) i
        rw [← hj] at this
        linarith
      · exact le_ciSup (Finite.bddAbove_range (fun i => 1 - x i)) j
    rw [h]
    ring
  conv_lhs => rw [e, ← Measure.map_map (by fun_prop) (hsup.comp hm1),
    ← Measure.map_map hsup hm1, hpi]
  rw [map_iSup_pi_uniform, map_one_sub_betaMeasure]

/-- The mean of the minimum of `n` uniforms: `E min_{i ≤ n} Uᵢ = 1/(n + 1)` (with `n + 1` variables,
`1/(n + 2)`). -/
theorem integral_iInf_pi_uniform (n : ℕ) :
    ∫ x, (⨅ i, x i) ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ).restrict (Ioo 0 1)) =
      1 / ((n : ℝ) + 2) := by
  have hm : Measurable (fun x : Fin (n + 1) → ℝ => ⨅ i, x i) :=
    Measurable.iInf fun i => measurable_pi_apply i
  have e := integral_map (μ := Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ).restrict (Ioo 0 1))
    hm.aemeasurable (f := fun y : ℝ => y) aestronglyMeasurable_id
  rw [← e, map_iInf_pi_uniform, (integral_id_betaMeasure one_pos (by positivity)).1]
  ring_nf

/-- **The mean range of uniform variables**: `E(max_{i ≤ n} Uᵢ − min_{i ≤ n} Uᵢ) = n/(n + 2)` for
`n + 1` independent uniforms, so `E|U − V| = 1/3` for two. -/
theorem integral_iSup_sub_iInf_pi_uniform (n : ℕ) :
    ∫ x, ((⨆ i, x i) - ⨅ i, x i)
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ).restrict (Ioo 0 1)) =
      (n : ℝ) / ((n : ℝ) + 2) := by
  have h1 := integral_iSup_pi_uniform n
  have h2 := integral_iInf_pi_uniform n
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [integral_sub (Integrable.of_integral_ne_zero (by rw [h1]; positivity))
    (Integrable.of_integral_ne_zero (by rw [h2]; positivity)), h1, h2]
  field_simp
  ring

/-- The section of the broken-stick event at a cut `u` has length `min(u, 1 − u)` for `u ≠ 1/2`. -/
theorem measureReal_broken_stick_section {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (h2 : u ≠ 1 / 2) :
    ((volume : Measure ℝ).restrict (Ioo 0 1)).real
        {v | min u v < 1 / 2 ∧ max u v - min u v < 1 / 2 ∧ 1 / 2 < max u v} = min u (1 - u) := by
  obtain ⟨hu0, hu1⟩ := hu
  rcases h2.lt_or_gt with h | h
  · have e : {v | min u v < 1 / 2 ∧ max u v - min u v < 1 / 2 ∧ 1 / 2 < max u v} =
        Ioo (1 / 2) (u + 1 / 2) := by
      ext v
      simp only [mem_ofPred_eq, mem_Ioo]
      rcases le_total u v with huv | huv
      · rw [min_eq_left huv, max_eq_right huv]
        constructor
        · rintro ⟨-, h1, h2⟩; constructor <;> linarith
        · rintro ⟨h1, h2⟩; refine ⟨by linarith, by linarith, h1⟩
      · rw [min_eq_right huv, max_eq_left huv]
        constructor
        · rintro ⟨-, -, h2⟩; linarith
        · rintro ⟨h1, -⟩; linarith
    rw [e, measureReal_restrict_apply measurableSet_Ioo,
      Ioo_inter_Ioo, max_eq_left (by norm_num), min_eq_left (by linarith), Real.volume_real_Ioo_of_le
        (by linarith), min_eq_left (by linarith)]
    ring
  · have e : {v | min u v < 1 / 2 ∧ max u v - min u v < 1 / 2 ∧ 1 / 2 < max u v} =
        Ioo (u - 1 / 2) (1 / 2) := by
      ext v
      simp only [mem_ofPred_eq, mem_Ioo]
      rcases le_total u v with huv | huv
      · rw [min_eq_left huv, max_eq_right huv]
        constructor
        · rintro ⟨h1, -, -⟩; linarith
        · rintro ⟨-, h2⟩; linarith
      · rw [min_eq_right huv, max_eq_left huv]
        constructor
        · rintro ⟨h1, h2, -⟩; constructor <;> linarith
        · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith, h⟩
    rw [e, measureReal_restrict_apply measurableSet_Ioo,
      Ioo_inter_Ioo, max_eq_left (by linarith : (0 : ℝ) ≤ u - 1 / 2),
      min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1), Real.volume_real_Ioo_of_le (by linarith),
      min_eq_right (by linarith)]
    ring

/-- **The broken stick**: cutting `[0, 1]` at two independent uniform points, the three pieces form
a triangle (each shorter than `1/2`) with probability `1/4`. -/
theorem measureReal_broken_stick :
    (((volume : Measure ℝ).restrict (Ioo 0 1)).prod ((volume : Measure ℝ).restrict (Ioo 0 1))).real
        {q : ℝ × ℝ | min q.1 q.2 < 1 / 2 ∧ max q.1 q.2 - min q.1 q.2 < 1 / 2 ∧
          1 / 2 < max q.1 q.2} = 1 / 4 := by
  have hU : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hS : MeasurableSet {q : ℝ × ℝ | min q.1 q.2 < 1 / 2 ∧ max q.1 q.2 - min q.1 q.2 < 1 / 2 ∧
      1 / 2 < max q.1 q.2} := by
    have hmin : Measurable fun q : ℝ × ℝ => min q.1 q.2 := measurable_fst.min measurable_snd
    have hmax : Measurable fun q : ℝ × ℝ => max q.1 q.2 := measurable_fst.max measurable_snd
    exact (measurableSet_lt hmin measurable_const).inter
      ((measurableSet_lt (hmax.sub hmin) measurable_const).inter
        (measurableSet_lt measurable_const hmax))
  rw [measureReal_prod_eq_integral_fst hS]
  change ∫ u, ((volume : Measure ℝ).restrict (Ioo 0 1)).real
    {v | min u v < 1 / 2 ∧ max u v - min u v < 1 / 2 ∧ 1 / 2 < max u v}
      ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) = 1 / 4
  have hae : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)),
      ((volume : Measure ℝ).restrict (Ioo 0 1)).real
        {v | min u v < 1 / 2 ∧ max u v - min u v < 1 / 2 ∧ 1 / 2 < max u v} = min u (1 - u) := by
    have h1 : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)), u ≠ 1 / 2 :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 / 2 : ℝ)))
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with u hu1 hu2
    exact measureReal_broken_stick_section hu2 hu1
  have hc : Continuous fun u : ℝ => min u (1 - u) := continuous_id.min (continuous_const.sub continuous_id)
  have h0 : ∫ u in (0 : ℝ)..1 / 2, min u (1 - u) = ∫ u in (0 : ℝ)..1 / 2, u :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le (by norm_num)] at hu
      exact min_eq_left (by linarith [hu.2])
  have h1 : ∫ u in (1 / 2 : ℝ)..1, min u (1 - u) = ∫ u in (1 / 2 : ℝ)..1, (1 - u) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le (by norm_num)] at hu
      exact min_eq_right (by linarith [hu.1])
  rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), h0, h1, intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, integral_id, integral_id, intervalIntegral.integral_const]
  norm_num

/-- `U(0, 1)` gives `(−∞, a)` the mass `a` for `0 ≤ a ≤ 1`. -/
theorem measureReal_restrict_Ioo_zero_one_Iio {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ((volume : Measure ℝ).restrict (Ioo 0 1)).real (Iio a) = a := by
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iio,
    show Iio a ∩ Ioo 0 1 = Ioo 0 a by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioo]; constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩,
    Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ha0]

/-- **Buffon's needle**: a needle of length `l` dropped on a floor ruled by parallel lines at
spacing `d ≥ l` crosses a line with probability `2l/(πd)`. With `c = l/d`, the distance of its
centre to the nearest line, in units of `d/2`, is uniform on `(0, 1)`, its angle with the lines
uniform on `(0, π/2)`, and it crosses when the distance is less than `c sin θ`; by Fubini the
probability is `(2/π) ∫₀^{π/2} c sin θ dθ`. -/
theorem measureReal_buffon {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ((ENNReal.ofReal (2 / π) • (volume : Measure ℝ).restrict (Ioo 0 (π / 2))).prod
        ((volume : Measure ℝ).restrict (Ioo 0 1))).real
      {q : ℝ × ℝ | q.2 < c * sin q.1} = 2 * c / π := by
  have hU : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hπ : 0 < π := Real.pi_pos
  have hΘ : IsProbabilityMeasure
      (ENNReal.ofReal (2 / π) • (volume : Measure ℝ).restrict (Ioo 0 (π / 2))) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioo, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
    rw [show 2 / π * (π / 2) = 1 by field_simp, ENNReal.ofReal_one]
  have hS : MeasurableSet {q : ℝ × ℝ | q.2 < c * sin q.1} :=
    measurableSet_lt measurable_snd (measurable_const.mul (Real.continuous_sin.measurable.comp
      measurable_fst))
  rw [measureReal_prod_eq_integral_fst hS]
  change ∫ θ, ((volume : Measure ℝ).restrict (Ioo 0 1)).real (Iio (c * sin θ))
    ∂(ENNReal.ofReal (2 / π) • (volume : Measure ℝ).restrict (Ioo 0 (π / 2))) = 2 * c / π
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  have hae : ∀ᵐ θ ∂(volume : Measure ℝ).restrict (Ioo 0 (π / 2)),
      ((volume : Measure ℝ).restrict (Ioo 0 1)).real (Iio (c * sin θ)) = c * sin θ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hs0 : 0 ≤ sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2])
    exact measureReal_restrict_Ioo_zero_one_Iio (mul_nonneg hc0 hs0)
      (by nlinarith [Real.sin_le_one θ])
  rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_const_mul,
    integral_sin, Real.cos_zero, Real.cos_pi_div_two, smul_eq_mul]
  field_simp
  ring


open Complex in
/-- **The number of uniforms below `t` is binomial**: for `n` independent `U(0, 1)` variables and
`0 ≤ t ≤ 1`, `#{i : Uᵢ ≤ t} ~ Bin(n, t)`, by characteristic functions, each indicator `1[Uᵢ ≤ t]`
having `1 − t + t e^{iu}`. -/
theorem map_sum_indicator_pi_uniform (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Ioo 0 1)).map
        (fun x => ∑ i, (Iic t).indicator (1 : ℝ → ℝ) (x i)) =
      (binomial n ⟨t, ht0, ht1⟩).map (Nat.cast : ℕ → ℝ) := by
  set U := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)
  have hU : IsProbabilityMeasure U := ⟨by simp [U, Real.volume_Ioo]⟩
  set g : ℝ → ℝ := (Iic t).indicator 1
  have hg : Measurable g := measurable_one.indicator measurableSet_Iic
  have hUg : IsProbabilityMeasure (U.map g) := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 hU
  have hsplit : (Measure.pi fun _ : Fin n => U).map (fun x => ∑ i, g (x i)) =
      ((Measure.pi fun _ : Fin n => U.map g)).map (fun p => ∑ i, p i) := by
    rw [← Measure.pi_map_pi (fun _ => hg.aemeasurable),
      Measure.map_map (by fun_prop : Measurable fun p : Fin n → ℝ => ∑ i, p i)
        (show Measurable fun x : Fin n → ℝ => fun i => g (x i) from
          measurable_pi_iff.2 fun i => hg.comp (measurable_pi_apply i))]
    rfl
  rw [hsplit]
  have hB : IsProbabilityMeasure ((binomial n ⟨t, ht0, ht1⟩).map (Nat.cast : ℕ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_of_charFun (funext fun u => ?_)
  rw [charFun_map_sum_pi_eq_prod, Finset.prod_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, charFun_map_cast_binomial]
  congr 1
  have hIic : U.real (Iic t) = t := by
    rw [measureReal_congr Iio_ae_eq_Iic.symm]
    exact measureReal_restrict_Ioo_zero_one_Iio ht0 ht1
  rw [charFun_apply, integral_map hg.aemeasurable (by fun_prop)]
  have hf : (fun x : ℝ => cexp ((inner ℝ (g x) u : ℝ) * I)) =
      fun x => 1 + (Iic t).indicator (fun _ => cexp (u * I) - 1) x := by
    ext x
    by_cases hx : x ∈ Iic t
    · simp [g, hx]
    · simp [g, hx]
  rw [hf, integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Iic),
    integral_const, integral_indicator_const _ measurableSet_Iic, hIic]
  simp only [probReal_univ, one_smul, Complex.real_smul]
  ring


/-- **The centred maximum of exponential variables has mean `→ γ`**: `E max_{i ≤ n} Xᵢ − log n =
Hₙ − log n → γ` for independent `Exp(1)` variables — the mean of the Gumbel limit. -/
theorem tendsto_integral_iSup_pi_expMeasure_sub_log :
    Tendsto (fun n : ℕ => (∫ x, (⨆ i, x i) ∂(Measure.pi fun _ : Fin n => expMeasure 1)) -
      Real.log n) atTop (𝓝 eulerMascheroniConstant) := by
  refine Real.tendsto_harmonic_sub_log.congr fun n => ?_
  rw [integral_iSup_pi_expMeasure, harmonic]
  push_cast
  simp_rw [one_div]


/-- `∫₀¹ √(1 − x²) dx = π/4`, the quarter disc, by the evenness of the integrand. -/
theorem integral_zero_one_sqrt_one_sub_sq : ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) = π / 4 := by
  have h := integral_sqrt_one_sub_sq
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)] at h
  have hneg : ∫ x in (-1 : ℝ)..0, √(1 - x ^ 2) = ∫ x in (0 : ℝ)..1, √(1 - x ^ 2) := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (fun x : ℝ => √(1 - x ^ 2))
    simp only [neg_zero, neg_sq] at this
    exact this.symm
  rw [hneg] at h
  linarith

/-- **Monte Carlo for `π`**: two independent uniforms on `(0, 1)` fall in the quarter disc,
`U² + V² ≤ 1`, with probability `π/4`; the section at `u` has length `√(1 − u²)`. -/
theorem measureReal_prod_uniform_sq_add_sq_le_one :
    (((volume : Measure ℝ).restrict (Ioo 0 1)).prod ((volume : Measure ℝ).restrict (Ioo 0 1))).real
      {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1} = π / 4 := by
  have hU : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [measureReal_prod_eq_integral_fst hS]
  have hsec : ∀ u ∈ Ioo (0 : ℝ) 1, ((volume : Measure ℝ).restrict (Ioo 0 1)).real
      {v | (u, v) ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1}} = √(1 - u ^ 2) := fun u hu => by
    have h0 : 0 ≤ √(1 - u ^ 2) := Real.sqrt_nonneg _
    have h1 : √(1 - u ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith [hu.1]
    have hset : {v | (u, v) ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1}} ∩ Ioo 0 1 =
        Iic (√(1 - u ^ 2)) ∩ Ioo 0 1 := by
      ext v
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Iic, mem_Ioo]
      constructor
      · rintro ⟨h, hv⟩
        refine ⟨Real.le_sqrt_of_sq_le (by linarith), hv⟩
      · rintro ⟨h, hv⟩
        refine ⟨?_, hv⟩
        have := pow_le_pow_left₀ hv.1.le h 2
        rw [Real.sq_sqrt (by nlinarith [hu.1, hu.2])] at this
        linarith
    rw [measureReal_def, Measure.restrict_apply' measurableSet_Ioo, hset,
      ← Measure.restrict_apply' measurableSet_Ioo, ← measureReal_def,
      measureReal_congr Iio_ae_eq_Iic.symm]
    exact measureReal_restrict_Ioo_zero_one_Iio h0 h1
  rw [setIntegral_congr_fun measurableSet_Ioo hsec, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_zero_one_sqrt_one_sub_sq]


open Finset in
/-- The lattice points of the closed quarter disc of radius `R`, column by column:
`#{(a, b) ∈ {0, …, R}² | a² + b² ≤ R²} = ∑_{a ≤ R} (⌊√(R² − a²)⌋ + 1)`. -/
theorem card_sq_add_sq_le_eq_sum (R : ℕ) :
    #{p ∈ Finset.range (R + 1) ×ˢ Finset.range (R + 1) | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} =
      ∑ a ∈ Finset.range (R + 1), (Nat.sqrt (R ^ 2 - a ^ 2) + 1) := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  rw [← Finset.card_filter]
  have hset : (Finset.range (R + 1)).filter (fun b => a ^ 2 + b ^ 2 ≤ R ^ 2) =
      Finset.range (Nat.sqrt (R ^ 2 - a ^ 2) + 1) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_sqrt']
    have ha2 : a ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left (by omega) 2
    constructor
    · rintro ⟨-, h⟩; omega
    · intro h
      refine ⟨?_, by omega⟩
      by_contra hb
      have : (R + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hb2 : b ^ 2 ≤ R ^ 2 := h.trans (Nat.sub_le _ _)
      nlinarith
  rw [hset, Finset.card_range]

/-- `∫₀^R √(R² − t²) dt = π R²/4`. -/
theorem integral_zero_sqrt_sq_sub_sq (R : ℝ) (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, √(R ^ 2 - t ^ 2) = π * R ^ 2 / 4 := by
  rcases hR.eq_or_lt with rfl | hR
  · simp
  have h := intervalIntegral.integral_comp_mul_left (fun t => √(R ^ 2 - t ^ 2)) (c := R) hR.ne'
    (a := 0) (b := 1)
  simp only [mul_zero, mul_one] at h
  have : ∀ x : ℝ, √(R ^ 2 - (R * x) ^ 2) = R * √(1 - x ^ 2) := fun x => by
    rw [show R ^ 2 - (R * x) ^ 2 = R ^ 2 * (1 - x ^ 2) by ring, Real.sqrt_mul (sq_nonneg R),
      Real.sqrt_sq hR.le]
  simp_rw [this] at h
  rw [intervalIntegral.integral_const_mul, integral_zero_one_sqrt_one_sub_sq, smul_eq_mul] at h
  have hR0 : R ≠ 0 := hR.ne'
  field_simp at h
  linarith

open Finset in
/-- **Gauss's circle problem, the leading term**: the lattice points `(a, b) ∈ ℕ²` with
`a² + b² ≤ R²` number `~ π R²/4`, i.e. a point drawn uniformly from `{0, …, R}²` lies in the
quarter disc with probability `→ π/4`. The columns give `∑_{a ≤ R} (⌊√(R² − a²)⌋ + 1)`, and the
decreasing `t ↦ √(R² − t²)` has `∫₀^R ≤ ∑_{a ≤ R} ≤ ∫₀^R + R`. -/
theorem tendsto_card_sq_add_sq_le_div_sq :
    Tendsto (fun R : ℕ =>
        (#{p ∈ Finset.range (R + 1) ×ˢ Finset.range (R + 1) | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} : ℝ) /
          (R : ℝ) ^ 2) atTop (𝓝 (π / 4)) := by
  set f : ℕ → ℝ → ℝ := fun R t => √((R : ℝ) ^ 2 - t ^ 2)
  have hanti : ∀ R : ℕ, AntitoneOn (f R) (Icc 0 (0 + (R : ℝ))) := fun R x hx y hy hxy => by
    simp only [f, zero_add, Set.mem_Icc] at hx hy ⊢
    exact Real.sqrt_le_sqrt (by nlinarith [hx.1, hxy])
  have hI : ∀ R : ℕ, ∫ t in (0 : ℝ)..0 + R, f R t = π * R ^ 2 / 4 := fun R => by
    simp only [f, zero_add]; exact integral_zero_sqrt_sq_sub_sq R (Nat.cast_nonneg R)
  -- the sum of the column heights
  have hlow : ∀ R : ℕ, π * R ^ 2 / 4 ≤ ∑ a ∈ Finset.range (R + 1), f R a := fun R => by
    have := (hanti R).integral_le_sum
    rw [hI] at this
    rw [Finset.sum_range_succ]
    simp only [zero_add] at this
    have h0 : 0 ≤ f R R := Real.sqrt_nonneg _
    linarith
  have hup : ∀ R : ℕ, ∑ a ∈ Finset.range (R + 1), f R a ≤ π * R ^ 2 / 4 + R := fun R => by
    have := (hanti R).sum_le_integral
    rw [hI] at this
    rw [Finset.sum_range_succ']
    simp only [zero_add, Nat.cast_add, Nat.cast_one] at this
    have h0 : f R 0 = R := by
      simp only [f]; rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq (Nat.cast_nonneg R)]
    push_cast
    linarith
  -- `⌊√m⌋` against `√m`
  have hcol : ∀ R : ℕ, ∀ a ∈ Finset.range (R + 1),
      f R a - 1 ≤ (Nat.sqrt (R ^ 2 - a ^ 2) : ℝ) ∧ (Nat.sqrt (R ^ 2 - a ^ 2) : ℝ) ≤ f R a :=
    fun R a ha => by
    rw [Finset.mem_range] at ha
    have hc : ((R ^ 2 - a ^ 2 : ℕ) : ℝ) = (R : ℝ) ^ 2 - (a : ℝ) ^ 2 := by
      rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) 2)]; push_cast; ring
    have h1 := Real.nat_sqrt_le_real_sqrt (a := R ^ 2 - a ^ 2)
    have h2 := Real.real_sqrt_le_nat_sqrt_succ (a := R ^ 2 - a ^ 2)
    rw [hc] at h1 h2
    exact ⟨by simp only [f]; linarith, h1⟩
  have hcard : ∀ R : ℕ,
      (#{p ∈ Finset.range (R + 1) ×ˢ Finset.range (R + 1) | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} : ℝ) =
        ∑ a ∈ Finset.range (R + 1), ((Nat.sqrt (R ^ 2 - a ^ 2) : ℝ) + 1) := fun R => by
    rw [card_sq_add_sq_le_eq_sum]; push_cast; rfl
  -- the squeeze
  have hU : Tendsto (fun R : ℕ => π / 4 + (2 * (R : ℝ) + 1) / (R : ℝ) ^ 2) atTop (𝓝 (π / 4)) := by
    have h1 : Tendsto (fun R : ℕ => (2 * (R : ℝ) + 1) / (R : ℝ) ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
      have ha := h0.const_mul 2
      have hb := h0.pow 2
      rw [mul_zero] at ha
      rw [zero_pow two_ne_zero] at hb
      have hab := ha.add hb
      rw [add_zero] at hab
      refine hab.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with R hR
      have : (R : ℝ) ≠ 0 := by have : 0 < R := hR; positivity
      field_simp
    simpa using tendsto_const_nhds.add h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with R hR
    have hR' : (0 : ℝ) < (R : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) < R := (by exact_mod_cast hR)
      positivity
    rw [le_div_iff₀ hR', hcard, Finset.sum_add_distrib]
    have hs : ∑ a ∈ Finset.range (R + 1), (f R a - 1) ≤
        ∑ a ∈ Finset.range (R + 1), (Nat.sqrt (R ^ 2 - a ^ 2) : ℝ) :=
      Finset.sum_le_sum fun a ha => (hcol R a ha).1
    rw [Finset.sum_sub_distrib] at hs
    have := hlow R
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs ⊢
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with R hR
    have hR' : (0 : ℝ) < (R : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) < R := (by exact_mod_cast hR)
      positivity
    rw [div_le_iff₀ hR', hcard, Finset.sum_add_distrib]
    have hs : ∑ a ∈ Finset.range (R + 1), (Nat.sqrt (R ^ 2 - a ^ 2) : ℝ) ≤
        ∑ a ∈ Finset.range (R + 1), f R a := Finset.sum_le_sum fun a ha => (hcol R a ha).2
    have := hup R
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hR0 : (R : ℝ) ≠ 0 := by positivity
    rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hR0)]
    push_cast
    nlinarith


/-- The quarter disc of radius `r ≤ 1`: `P(U² + V² ≤ r²) = πr²/4` for independent uniforms on
`(0, 1)`, the section at `u < r` having length `√(r² − u²)`. -/
theorem measureReal_prod_uniform_sq_add_sq_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (((volume : Measure ℝ).restrict (Ioo 0 1)).prod ((volume : Measure ℝ).restrict (Ioo 0 1))).real
      {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2} = π * r ^ 2 / 4 := by
  have hU : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [measureReal_prod_eq_integral_fst hS]
  have hsec : ∀ u ∈ Ioo (0 : ℝ) 1, ((volume : Measure ℝ).restrict (Ioo 0 1)).real
      {v | (u, v) ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2}} = √(r ^ 2 - u ^ 2) := fun u hu => by
    by_cases hur : u < r
    · have h0 : 0 ≤ √(r ^ 2 - u ^ 2) := Real.sqrt_nonneg _
      have h1 : √(r ^ 2 - u ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]; nlinarith [hu.1]
      have hset : {v | (u, v) ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2}} ∩ Ioo 0 1 =
          Iic (√(r ^ 2 - u ^ 2)) ∩ Ioo 0 1 := by
        ext v
        simp only [mem_inter_iff, mem_ofPred_eq, mem_Iic, mem_Ioo]
        constructor
        · rintro ⟨h, hv⟩
          exact ⟨Real.le_sqrt_of_sq_le (by linarith), hv⟩
        · rintro ⟨h, hv⟩
          refine ⟨?_, hv⟩
          have := pow_le_pow_left₀ hv.1.le h 2
          rw [Real.sq_sqrt (by nlinarith [hu.1])] at this
          linarith
      rw [measureReal_def, Measure.restrict_apply' measurableSet_Ioo, hset,
        ← Measure.restrict_apply' measurableSet_Ioo, ← measureReal_def,
        measureReal_congr Iio_ae_eq_Iic.symm]
      exact measureReal_restrict_Ioo_zero_one_Iio h0 h1
    · have hru : r ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hr0 (not_lt.1 hur) 2
      have hset : {v | (u, v) ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2}} ∩ Ioo 0 1 = ∅ := by
        ext v
        simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
        intro h hv _
        nlinarith
      rw [measureReal_def, Measure.restrict_apply' measurableSet_Ioo, hset, measure_empty,
        ENNReal.toReal_zero, Real.sqrt_eq_zero'.2 (by linarith)]
  rw [setIntegral_congr_fun measurableSet_Ioo hsec]
  have hc : Continuous fun u : ℝ => √(r ^ 2 - u ^ 2) := by fun_prop
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := r) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have h2 : ∫ u in r..1, √(r ^ 2 - u ^ 2) = 0 := by
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun u hu => ?_)
    rw [uIoc_of_le hr1] at hu
    have : r ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hr0 hu.1.le 2
    exact Real.sqrt_eq_zero'.2 (by linarith)
  rw [h2, add_zero, integral_zero_sqrt_sq_sub_sq r hr0]

/-- **Monte Carlo for the ball**: three independent uniforms on `(0, 1)` fall in the octant of the
unit ball, `U² + V² + W² ≤ 1`, with probability `π/6`; the section at `u` is the quarter disc of
radius `√(1 − u²)`, of area `π(1 − u²)/4`. -/
theorem measureReal_prod_uniform_sq_add_sq_add_sq_le_one :
    (((volume : Measure ℝ).restrict (Ioo 0 1)).prod (((volume : Measure ℝ).restrict (Ioo 0 1)).prod
        ((volume : Measure ℝ).restrict (Ioo 0 1)))).real
      {q : ℝ × ℝ × ℝ | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1} = π / 6 := by
  have hU : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hS : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [measureReal_prod_eq_integral_fst hS]
  have hsec : ∀ u ∈ Ioo (0 : ℝ) 1,
      (((volume : Measure ℝ).restrict (Ioo 0 1)).prod ((volume : Measure ℝ).restrict (Ioo 0 1))).real
        {p | (u, p) ∈ {q : ℝ × ℝ × ℝ | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1}} =
        π * (1 - u ^ 2) / 4 := fun u hu => by
    have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hr1 : √(1 - u ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith [hu.1]
    have hset : {p | (u, p) ∈ {q : ℝ × ℝ × ℝ | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ 1}} =
        {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ √(1 - u ^ 2) ^ 2} := by
      ext p
      simp only [mem_ofPred_eq, Real.sq_sqrt h1u]
      constructor <;> intro h <;> linarith
    rw [hset, measureReal_prod_uniform_sq_add_sq_le (Real.sqrt_nonneg _) hr1, Real.sq_sqrt h1u]
  rw [setIntegral_congr_fun measurableSet_Ioo hsec, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have e : ∀ u : ℝ, π * (1 - u ^ 2) / 4 = π / 4 - π / 4 * u ^ 2 := fun u => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  ring


/-- The derivative of a binomial term: `d/ds [C(n, j) sʲ (1 − s)ⁿ⁻ʲ]
= n C(n − 1, j − 1) s^{j−1} (1 − s)ⁿ⁻ʲ − n C(n − 1, j) sʲ (1 − s)^{n−j−1}`, `1 ≤ j < n`. -/
theorem hasDerivAt_binomial_term {n j : ℕ} (hj : 1 ≤ j) (hjn : j < n) (s : ℝ) :
    HasDerivAt (fun s : ℝ => (n.choose j : ℝ) * s ^ j * (1 - s) ^ (n - j))
      (n * ((n - 1).choose (j - 1) : ℝ) * s ^ (j - 1) * (1 - s) ^ (n - j) -
        n * ((n - 1).choose j : ℝ) * s ^ j * (1 - s) ^ (n - j - 1)) s := by
  have h1 := ((hasDerivAt_pow j s).const_mul (n.choose j : ℝ)).mul
    (((hasDerivAt_id s).const_sub 1).pow (n - j))
  have hA : (n : ℝ) * ((n - 1).choose (j - 1) : ℝ) = (n.choose j : ℝ) * j := by
    have := Nat.add_one_mul_choose_eq (n - 1) (j - 1)
    rw [show n - 1 + 1 = n by omega, show j - 1 + 1 = j by omega] at this
    exact_mod_cast this
  have hB : (n : ℝ) * ((n - 1).choose j : ℝ) = (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) := by
    have := Nat.choose_mul_succ_eq (n - 1) j
    rw [show n - 1 + 1 = n by omega] at this
    rw [mul_comm]
    exact_mod_cast this
  convert h1 using 1
  · funext x; simp only [Pi.mul_apply, Pi.pow_apply, id]
  · rw [hA, hB]
    simp only [Pi.pow_apply, id]
    ring

/-- **The binomial tail is an incomplete Beta integral**: for `1 ≤ k ≤ n`,
`∑_{j = k}^{n} C(n, j) tʲ (1 − t)ⁿ⁻ʲ = ∫₀ᵗ n C(n − 1, k − 1) s^{k−1} (1 − s)^{n−k} ds`, by downward
induction on `k`, each step the integral of the derivative of a binomial term. -/
theorem sum_Icc_binomial_eq_integral {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (t : ℝ) :
    ∑ j ∈ Finset.Icc k n, (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) =
      ∫ s in (0 : ℝ)..t, n * ((n - 1).choose (k - 1) : ℝ) * s ^ (k - 1) * (1 - s) ^ (n - k) := by
  -- the statement for `k = n − m`
  suffices H : ∀ m : ℕ, m + 1 ≤ n → ∑ j ∈ Finset.Icc (n - m) n,
      (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j) = ∫ s in (0 : ℝ)..t,
        n * ((n - 1).choose (n - m - 1) : ℝ) * s ^ (n - m - 1) * (1 - s) ^ (n - (n - m)) by
    have := H (n - k) (by omega)
    rwa [show n - (n - k) = k by omega] at this
  intro m
  induction m with
  | zero =>
    intro hn
    simp only [Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.sub_self,
      pow_zero, mul_one, Nat.cast_one, one_mul]
    rw [intervalIntegral.integral_const_mul, integral_pow, Nat.sub_add_cancel (by omega : 1 ≤ n),
      zero_pow (by omega : n ≠ 0), sub_zero]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    rw [sub_add_cancel, mul_div_cancel₀ _ hn0]
  | succ m ih =>
    intro hn
    have ih := ih (by omega)
    set k := n - (m + 1)
    have hk1 : 1 ≤ k := by omega
    have hkn : k < n := by omega
    have hk' : n - m = k + 1 := by omega
    rw [hk'] at ih
    rw [show n - (m + 1) - 1 = k - 1 by omega, show n - (n - (m + 1)) = n - k by omega]
    rw [show k + 1 - 1 = k by omega, show n - (k + 1) = n - k - 1 by omega] at ih
    -- peel off the term `j = k`
    rw [show Finset.Icc k n = insert k (Finset.Icc (k + 1) n) by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), ih]
    -- the step as an integral of a derivative
    have hd := fun s => hasDerivAt_binomial_term (n := n) (j := k) hk1 hkn s
    have hstep := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ => hd s) (by apply Continuous.intervalIntegrable; fun_prop)
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)] at hstep
    rw [zero_pow (by omega : k ≠ 0), mul_zero, zero_mul, sub_zero] at hstep
    linarith

/-- **The order statistics of uniforms are Beta**: for `n` independent `U(0, 1)` variables,
`1 ≤ k ≤ n` and `0 ≤ t ≤ 1`, at least `k` of them are `≤ t` — the `k`-th smallest is `≤ t` — with
probability `∫₀ᵗ n C(n − 1, k − 1) s^{k−1} (1 − s)^{n−k} ds`, the distribution function of
`Beta(k, n + 1 − k)`. -/
theorem measureReal_pi_uniform_le_card_eq_integral {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Ioo 0 1)).real
        {x | (k : ℝ) ≤ ∑ i, (Iic t).indicator (1 : ℝ → ℝ) (x i)} =
      ∫ s in (0 : ℝ)..t, n * ((n - 1).choose (k - 1) : ℝ) * s ^ (k - 1) * (1 - s) ^ (n - k) := by
  have hm : Measurable fun x : Fin n → ℝ => ∑ i, (Iic t).indicator (1 : ℝ → ℝ) (x i) := by
    have : Measurable ((Iic t).indicator (1 : ℝ → ℝ)) := measurable_one.indicator measurableSet_Iic
    fun_prop
  have hS : MeasurableSet {y : ℝ | (k : ℝ) ≤ y} := measurableSet_Ici
  rw [show {x : Fin n → ℝ | (k : ℝ) ≤ ∑ i, (Iic t).indicator (1 : ℝ → ℝ) (x i)} =
      (fun x : Fin n → ℝ => ∑ i, (Iic t).indicator (1 : ℝ → ℝ) (x i)) ⁻¹' {y | (k : ℝ) ≤ y} from rfl,
    ← map_measureReal_apply hm hS, map_sum_indicator_pi_uniform n ht0 ht1,
    ← integral_indicator_one hS, integral_map_cast_binomial, ← sum_Icc_binomial_eq_integral hk hkn]
  rw [← Finset.sum_filter_of_ne (p := fun j => k ≤ j) (fun j _ h => by
      by_contra hj
      apply h
      simp [indicator, show ¬ (k : ℝ) ≤ j by exact_mod_cast hj])]
  refine Finset.sum_congr ?_ fun j hj => ?_
  · ext j; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]; omega
  · have : (k : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
    simp [indicator, this]

/-- **The strong law for independent samples**: for independent draws `ω₀, ω₁, …` from a
probability measure `μ` and an integrable measurable `f`, `(1/n) ∑_{i < n} f(ωᵢ) → ∫ f dμ` almost
surely, so Monte Carlo integration converges almost surely. -/
theorem ae_tendsto_sum_infinitePi_div {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) (hint : Integrable f μ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => μ),
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (ω i)) / n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  set P := Measure.infinitePi fun _ : ℕ => μ
  have hev : ∀ i, MeasurePreserving (fun ω : ℕ → α => ω i) P μ := fun i =>
    measurePreserving_eval_infinitePi _ i
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ => f) fun _ => hf
  have hpair : Pairwise fun i j => IndepFun (fun ω : ℕ → α => f (ω i)) (fun ω => f (ω j)) P :=
    fun i j hij => hind.indepFun hij
  have hident : ∀ i, IdentDistrib (fun ω : ℕ → α => f (ω i)) (fun ω => f (ω 0)) P P := fun i =>
    ⟨(hf.comp (hev i).measurable).aemeasurable, (hf.comp (hev 0).measurable).aemeasurable, by
      have e := fun j => Measure.map_map (μ := P) hf (hev j).measurable
      simp only [Function.comp_def] at e
      rw [← e i, ← e 0, (hev i).map_eq, (hev 0).map_eq]⟩
  have hint0 : Integrable (fun ω : ℕ → α => f (ω 0)) P :=
    (hev 0).integrable_comp_of_integrable hint
  have h := strong_law_ae_real (fun (i : ℕ) (ω : ℕ → α) => f (ω i)) hint0 hpair hident
  have hmean : ∫ ω, f (ω 0) ∂P = ∫ x, f x ∂μ := by
    conv_rhs => rw [← (hev 0).map_eq]
    exact (integral_map (hev 0).measurable.aemeasurable hf.aestronglyMeasurable).symm
  rw [hmean] at h
  exact h

/-- **Monte Carlo estimation of `π` converges almost surely**: for independent uniform points
`ωᵢ` of the unit square, the proportion of those in the quarter disc `x² + y² ≤ 1` tends to `π/4`
almost surely. -/
theorem ae_tendsto_card_sq_add_sq_le_one_div :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ =>
      ((volume : Measure ℝ).restrict (Ioo 0 1)).prod ((volume : Measure ℝ).restrict (Ioo 0 1))),
      Tendsto (fun n : ℕ => ((Finset.range n).filter fun i =>
        (ω i).1 ^ 2 + (ω i).2 ^ 2 ≤ 1).card / (n : ℝ)) atTop (𝓝 (π / 4)) := by
  have hU : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  set D := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1}
  have hD : MeasurableSet D := measurableSet_le (by fun_prop) (by fun_prop)
  have h := ae_tendsto_sum_infinitePi_div
    (μ := ((volume : Measure ℝ).restrict (Ioo 0 1)).prod ((volume : Measure ℝ).restrict (Ioo 0 1)))
    (measurable_const.indicator hD : Measurable (D.indicator fun _ => (1 : ℝ)))
    ((integrable_const (1 : ℝ)).indicator hD)
  rw [integral_indicator hD, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_prod_uniform_sq_add_sq_le_one] at h
  filter_upwards [h] with ω hω
  refine hω.congr fun n => ?_
  congr 1
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [indicator, D, mem_ofPred_eq]

end CliffordAnalysis
