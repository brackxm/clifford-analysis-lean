/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.GaussianMoments
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.MeasureTheory.Function.Floor

/-!
# The classical laws around the Gaussian

The exponential, gamma, Laplace, Cauchy, Beta and Pareto laws, their relations and their relations to the
Poisson and geometric laws:

* `eq_mul_of_add_of_antitoneOn`, `measureReal_expMeasure_Ioi`, `eq_dirac_or_expMeasure_of_memoryless` —
  **the exponential laws are the memoryless laws**: `Exp(r)(t, ∞) = e^{−rt}`, and a probability
  measure on `[0, ∞)` with `μ(s + t, ∞) = μ(s, ∞) μ(t, ∞)` is `δ₀` or some `Exp(r)`, through Cauchy's
  equation for the antitone `log μ(t, ∞)`.
* `map_min_prod_expMeasure`, `measureReal_prod_expMeasure_lt` — for independent `X ~ Exp(r)`,
  `Y ~ Exp(s)`, **`min(X, Y) ~ Exp(r + s)`** and `P(X < Y) = r/(r + s)`.
* `measureReal_prod_eq_integral_fst`, `integral_Ioi_exp_neg_mul_expMeasure`,
  `measureReal_prod_expMeasure_lt_min` — **the first clock and the time it rings are
  independent**: `P(min(X, Y) > t, X < Y) = r/(r + s) · e^{−(r+s)t}`, by slicing the product
  measure, `(μ ⊗ ν)(S) = ∫ ν{y : (x, y) ∈ S} dμ(x)`.
* `gammaPDFReal_div_div`, `map_const_mul_gammaMeasure`, `map_const_mul_expMeasure` — **the scaling of
  the gamma laws**: `c X ~ Γ(a, r/c)` for `X ~ Γ(a, r)`, `c > 0`.
* `iterate_conv_expMeasure`, `integral_id_expMeasure` — **the Erlang law**: the sum of `n`
  independent `Exp(r)` variables is `Γ(n, r)`; `Exp(r)` has mean `1/r` and variance `1/r²`.
* `hasDerivAt_poissonPartialSum`, `measureReal_gammaMeasure_Iic_nat` — **the gamma–Poisson
  duality** `Γ(n + 1, r)(−∞, t] = 1 − ∑_{k ≤ n} e^{−rt} (rt)ᵏ/k!`, `t ≥ 0`, which is `Po(rt){k > n}`
  (`measureReal_gammaMeasure_Iic_eq_poissonMeasure`).
* `expMeasure_singleton`, `measureReal_expMeasure_Iio`, `map_floor_expMeasure` — **the integer part
  of an exponential variable is geometric**: `⌊X⌋ ~ Geom(1 − e^{−r})` for `X ~ Exp(r)`.
* `measureReal_prod_eq_integral`, `measureReal_prod_expMeasure_sub_le` — **the difference of two
  independent `Exp(r)` variables is Laplace**: `P(X − Y ≤ t) = 1 − e^{−rt}/2`, `t ≥ 0`, and
  `e^{rt}/2`, `t < 0`.
* `integral_abs_mul_gaussianPDFReal_mul`, `hasDerivAt_measureReal_gaussianReal_Iic`,
  `hasDerivAt_integral_measureReal_gaussianReal_Iic`, `integral_measureReal_gaussianReal_Iic_mul_abs`,
  `cdf_cauchyMeasure_zero_one`, `map_div_prod_gaussianReal` — **the ratio of two independent
  standard Gaussians is Cauchy**: `P(X/Y ≤ t) = ∫ Φ(t |y|) dγ(y) = ½ + arctan t/π`, differentiating
  under the integral, `d/dt ∫ Φ(t |y|) dγ(y) = 1/(π(1 + t²))`; so the reciprocal of a standard
  Cauchy variable is standard Cauchy (`map_inv_cauchyMeasure_zero_one`), and the Rayleigh law
  `P(√(X² + Y²) ≤ t) = 1 − e^{−t²/2}` (`measureReal_sqrt_sq_add_sq_le`).
* `not_integrable_id_cauchyMeasure` — **the Cauchy law has no mean**.
* `map_tan_uniform_eq_cauchyMeasure` — **the Cauchy law is the tangent of a uniform angle** on
  `(−π/2, π/2)`.
* `integral_min_prod_expMeasure`, `measureReal_conv_expMeasure_Iic` — `E min(X, Y) = 1/(r + s)`, and
  `P(X + Y ≤ t) = 1 − e^{−rt}(1 + rt)` for independent `Exp(r)` variables.
* `hasDerivAt_cdf_gammaMeasure`, `integral_mul_gammaPDFReal_gammaMeasure`,
  `hasDerivAt_integral_cdf_gammaMeasure`, `measureReal_prod_gammaMeasure_le_mul`,
  `map_div_add_prod_gammaMeasure` — **the Beta law from two gamma laws**: `X/(X + Y) ~ Beta(a, b)` for
  independent `X ~ Γ(a, r)`, `Y ~ Γ(b, r)`, as `G(t) = P(X ≤ tY/(1 − t))` has the Beta density as
  derivative under the integral and vanishes as `t → 0⁺`.
* `fourier_exp_neg_abs`, `integral_cauchyPDFReal_mul_exp`, `charFun_cauchyMeasure` — **the
  characteristic function of the Cauchy laws** `E e^{itX} = e^{itx₀ − σ|t|}`, by Fourier inversion of
  `e^{−|x|}`, whose transform is `2/(1 + 4π² w²)`.
* `cauchyMeasure_conv_cauchyMeasure`, `map_const_mul_cauchyMeasure`,
  `map_div_iterate_conv_cauchyMeasure` — **the Cauchy laws are stable**:
  `C(x₀, σ) ∗ C(x₁, δ) = C(x₀ + x₁, σ + δ)`, so the mean of `n` independent `C(x₀, σ)` variables is
  again `C(x₀, σ)`.
* `sum_smul_gammaMeasure_eq_expMeasure`, `sum_smul_iterate_conv_expMeasure` — **Rényi's theorem**:
  `∑ₙ p(1 − p)ⁿ Exp(r)^{∗(n+1)} = Exp(pr)`, the sum of a geometric number of independent `Exp(r)`
  variables is exponential, through the exponential series of the Erlang densities.
* `map_neg_log_uniform_eq_expMeasure` — **the inversion of the exponential distribution function**:
  `−log U / r ~ Exp(r)` for `U` uniform on `(0, 1)`.
* `charFun_expMeasure`, `charFun_gammaMeasure_nat`, `charFun_map_sub_prod_expMeasure` — **the
  characteristic functions** `r/(r − it)` of `Exp(r)`, `(r/(r − it))ⁿ⁺¹` of `Γ(n + 1, r)` and
  `r²/(r² + t²)` of the Laplace law of `X − Y`.
* `integral_betaPDFReal`, `integral_rpow_betaMeasure`, `integral_id_betaMeasure` — **the moments of
  the Beta laws** `∫ xᵖ dBeta(a, b) = B(a + p, b)/B(a, b)`, `p > −a`, so `Beta(a, b)` has mean
  `a/(a + b)` and variance `ab/((a + b)² (a + b + 1))`.
* `integrable_paretoPDFReal`, `cdf_paretoMeasure`, `map_mul_exp_expMeasure` — **the Pareto law**:
  its distribution function `1 − (t/x)^r`, `x ≥ t`, and `t e^X ~ Pareto(t, r)` for `X ~ Exp(r)`.
* `measureReal_betaMeasure_one_Iic`, `map_rpow_uniform_eq_betaMeasure` — `Beta(a, 1)(−∞, t] = tᵃ` on
  `[0, 1]`, so **`U^{1/a} ~ Beta(a, 1)`** for `U` uniform on `(0, 1)`.
* `map_one_sub_betaMeasure`, `betaMeasure_one_one` — `1 − X ~ Beta(b, a)` for `X ~ Beta(a, b)`, and
  `Beta(1, 1)` is the uniform law on `(0, 1)`.
* `integrable_laplacePDF`, `integral_laplacePDF_mul_exp`, `map_sub_prod_expMeasure_eq_withDensity` —
  **the Laplace density**: `X − Y` has the density `(r/2) e^{−r|x|}` for independent `X, Y ~ Exp(r)`,
  both having the characteristic function `r²/(r² + t²)`.
* `map_const_add_cauchyMeasure` — `c + X ~ C(c + x₀, σ)` for `X ~ C(x₀, σ)`.
* `integral_pow_expMeasure` — the moments `E Xⁿ = n!/rⁿ` of `Exp(r)`.
* `integral_id_paretoMeasure` — the mean `rt/(r − 1)` of `Pareto(t, r)`, `r > 1`.
* `integral_id_uniform` — the uniform law on `(0, 1)` has mean `1/2` and variance `1/12`.
* `measureReal_prod_uniform_add_le`, `measureReal_prod_uniform_add_le_of_one_le` — the triangular law
  `P(U + V ≤ t) = t²/2`, `0 ≤ t ≤ 1`, and `1 − (2 − t)²/2`, `1 ≤ t ≤ 2`, of the sum of two independent
  uniform variables.
* `measureReal_prod_max_le`, `map_max_prod_uniform` — `P(max(X, Y) ≤ t) = F(t)²` for independent
  `X, Y`, so the maximum of two independent uniform variables is `Beta(2, 1)`.
* `map_min_prod_uniform` — and the minimum is `Beta(1, 2)`.
* `integral_sub_prod_expMeasure` — the Laplace law of `X − Y` has mean `0` and variance `2/r²`.
* `integral_rpow_mul_one_sub_rpow_betaMeasure` — the mixed moments
  `∫ xᵖ (1 − x)^q dBeta(a, b) = B(a + p, b + q)/B(a, b)`.
* `integral_max_prod_expMeasure` — `E max(X, Y) = 1/r + 1/s − 1/(r + s)` for independent `X ~ Exp(r)`,
  `Y ~ Exp(s)`.
* `map_div_add_prod_expMeasure`, `integral_charFun_gaussianReal_expMeasure` — `X/(X + Y)` is uniform
  on `(0, 1)` for independent `X, Y ~ Exp(r)`, and **the Laplace law is a Gaussian with exponential
  variance**: `∫ φ_{N(0,v)}(t) dExp(l)(v)` is the characteristic function of `X − Y`, `X, Y ~ Exp(√(2l))`.
* `map_div_prod_gammaMeasure` — **the ratio of two gamma variables is beta prime**: `X/Y ~ T/(1 − T)`,
  `T ~ Beta(a, b)`, for independent `X ~ Γ(a, r)`, `Y ~ Γ(b, r)`.
* `map_sub_restrict_expMeasure`, `setIntegral_Ioi_id_expMeasure` — **the residual life**: given
  `X > s`, `X − s ~ Exp(r)`, so `E[X | X > s] = s + 1/r`.
* `integral_inv_gammaMeasure`, `integral_sq_paretoMeasure` — `E[1/X] = r/(a − 1)` for `X ~ Γ(a, r)`,
  `a > 1`, and the variance `rt²/((r − 1)² (r − 2))` of `Pareto(t, r)`, `r > 2`.

Classical; the discrete laws and their mixtures are in `ClassicalAnalysis/Probability/DiscreteLaws.lean`, the laws in the
plane obtained by Jacobian changes of variables in `ClassicalAnalysis/Probability/PlanarLaws.lean`, the extremes of `n`
independent variables in `ClassicalAnalysis/Probability/ExtremeLaws.lean`, the lognormal, Lévy, Student and
Fisher–Snedecor laws and the rule of succession in `ClassicalAnalysis/Probability/DerivedLaws.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real ProbabilityTheory Filter Topology Set Complex Polynomial
open scoped NNReal Nat ENNReal FourierTransform

namespace ClassicalAnalysis

local notation "γ" => gaussianReal 0 1

/-- **Cauchy's equation for antitone functions on `[0, ∞)`**: an `L` antitone on `[0, ∞)` and
additive there has `L x = x L(1)`, through the rationals `⌊k x⌋/k ≤ x ≤ (⌊k x⌋ + 1)/k`. -/
theorem eq_mul_of_add_of_antitoneOn {L : ℝ → ℝ} (hL : AntitoneOn L (Ici 0))
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → L (x + y) = L x + L y) {x : ℝ} (hx : 0 ≤ x) :
    L x = x * L 1 := by
  have h0 : L 0 = 0 := by have := hadd 0 0 le_rfl le_rfl; simp at this; linarith
  have hn : ∀ n : ℕ, ∀ y, 0 ≤ y → L (n * y) = n * L y := fun n => by
    induction n with
    | zero => intro y _; simp [h0]
    | succ n ih =>
      intro y hy
      push_cast
      rw [add_mul, one_mul, hadd _ _ (by positivity) hy, ih y hy]
      ring
  have hq : ∀ n m : ℕ, 0 < m → L (n / m) = n / m * L 1 := fun n m hm => by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : L 1 = m * L (1 / m) := by
      rw [← hn m _ (by positivity), mul_one_div_cancel hm'.ne']
    rw [show (n : ℝ) / m = n * (1 / m) by ring, hn n _ (by positivity), h1]
    field_simp
  have ht : Tendsto (fun k : ℕ => (⌊x * k⌋₊ : ℝ) / k) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun k : ℕ => ((⌊x * k⌋₊ + 1 : ℕ) : ℝ) / k) atTop (𝓝 x) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / k) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 1
    simpa [add_div] using ht.add h1
  -- `L(q') ≤ L(x) ≤ L(q)` for the two rationals
  have hlow : ∀ᶠ k : ℕ in atTop, ((⌊x * k⌋₊ + 1 : ℕ) : ℝ) / k * L 1 ≤ L x := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [← hq _ k hk]
    refine hL (mem_Ici.2 hx) (mem_Ici.2 (by positivity)) ?_
    rw [le_div_iff₀ hk']
    have := Nat.lt_floor_add_one (x * k)
    push_cast
    linarith
  have hupp : ∀ᶠ k : ℕ in atTop, L x ≤ (⌊x * k⌋₊ : ℝ) / k * L 1 := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [← hq _ k hk]
    refine hL (mem_Ici.2 (by positivity)) (mem_Ici.2 hx) ?_
    rw [div_le_iff₀ hk']
    exact Nat.floor_le (by positivity)
  exact le_antisymm (ge_of_tendsto (ht.mul_const (L 1)) hupp)
    (le_of_tendsto (ht'.mul_const (L 1)) hlow)

/-- **The exponential laws are memoryless**: `Exp(r)(s + t, ∞) = Exp(r)(s, ∞) Exp(r)(t, ∞)` for
`s, t ≥ 0`, as `Exp(r)(t, ∞) = e^{−rt}`. -/
theorem measureReal_expMeasure_Ioi {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure r).real (Ioi t) = rexp (-(r * t)) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq hr]
  simp only [ht, ↓reduceIte]
  ring

/-- **The memorylessness characterization of the exponential laws**: a probability measure `μ`
on `[0, ∞)` with `μ(s + t, ∞) = μ(s, ∞) μ(t, ∞)` for all `s, t ≥ 0` is the Dirac mass at `0` or an
exponential law; `log μ(t, ∞)` solves Cauchy's equation as an antitone function. -/
theorem eq_dirac_or_expMeasure_of_memoryless {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0)
    (hm : ∀ s t, 0 ≤ s → 0 ≤ t → μ.real (Ioi (s + t)) = μ.real (Ioi s) * μ.real (Ioi t)) :
    μ = Measure.dirac 0 ∨ ∃ r, 0 < r ∧ μ = expMeasure r := by
  set G : ℝ → ℝ := fun t => μ.real (Ioi t)
  have hG : ∀ t, G t = 1 - cdf μ t := fun t => by
    simp only [G]
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  have hanti : Antitone G := fun a b hab => measureReal_mono (Ioi_subset_Ioi hab)
  have hcdf_neg : ∀ t, t < 0 → cdf μ t = 0 := fun t ht => by
    rw [cdf_eq_real, measureReal_def,
      measure_mono_null (Iic_subset_Iio.2 ht) h0, ENNReal.toReal_zero]
  have hG0 : G 0 = G 0 * G 0 := by have := hm 0 0 le_rfl le_rfl; simpa using this
  rcases eq_or_ne (G 0) 0 with hz | hnz
  · -- `μ` is the Dirac mass at `0`
    left
    refine Measure.eq_of_cdf _ _ ?_
    ext t
    rw [cdf_eq_real (μ := Measure.dirac 0)]
    rcases lt_or_ge t 0 with ht | ht
    · rw [hcdf_neg t ht, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
        Set.indicator_of_notMem (by simpa using ht)]
      simp
    · have : G t = 0 := le_antisymm (hz ▸ hanti ht) measureReal_nonneg
      rw [hG] at this
      rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
        Set.indicator_of_mem (by simpa using ht)]
      simp only [Pi.one_apply, ENNReal.toReal_one]
      linarith
  · right
    have h1 : G 0 = 1 := mul_left_cancel₀ hnz (by rw [mul_one]; exact hG0.symm)
    have hc0 : cdf μ 0 = 0 := by have := hG 0; linarith
    have hlim0 : Tendsto (fun m : ℕ => G (1 / ((m : ℝ) + 1))) atTop (𝓝 1) := by
      have hc := (cdf μ).right_continuous 0
      have hseq : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝[≥] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun m => mem_Ici.2 (by positivity)⟩
      have := (hc.tendsto.comp hseq).const_sub 1
      rw [hc0, sub_zero] at this
      refine this.congr fun m => ?_
      simp only [Function.comp_apply]
      rw [hG]
    have hpos : ∀ t, 0 ≤ t → 0 < G t := by
      intro t ht
      by_contra hc
      have hz : G t = 0 := le_antisymm (not_lt.1 hc) measureReal_nonneg
      have hz2 : ∀ n : ℕ, G (t / 2 ^ n) = 0 := fun n => by
        induction n with
        | zero => simpa using hz
        | succ n ih =>
          have := hm (t / 2 ^ (n + 1)) (t / 2 ^ (n + 1)) (by positivity) (by positivity)
          rw [show t / 2 ^ (n + 1) + t / 2 ^ (n + 1) = t / 2 ^ n by rw [pow_succ]; ring] at this
          change G _ = G _ * G _ at this
          rw [ih] at this
          exact mul_self_eq_zero.1 this.symm
      have hall : ∀ m : ℕ, G (1 / ((m : ℝ) + 1)) = 0 := fun m => by
        have htend : Tendsto (fun n : ℕ => t / 2 ^ n) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
        obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by
          positivity))).exists
        exact le_antisymm ((hanti hn.le).trans (hz2 n).le) measureReal_nonneg
      have := tendsto_nhds_unique hlim0 (tendsto_const_nhds.congr fun m => (hall m).symm)
      exact one_ne_zero this
    set L : ℝ → ℝ := fun t => Real.log (G t)
    have hadd : ∀ x y, 0 ≤ x → 0 ≤ y → L (x + y) = L x + L y := fun x y hx hy => by
      simp only [L]
      rw [show G (x + y) = G x * G y from hm x y hx hy,
        Real.log_mul (hpos x hx).ne' (hpos y hy).ne']
    have hantiL : AntitoneOn L (Ici 0) := fun a ha b hb hab =>
      Real.log_le_log (hpos b hb) (hanti hab)
    set r := -L 1
    have hGexp : ∀ t, 0 ≤ t → G t = rexp (-(r * t)) := fun t ht => by
      rw [show -(r * t) = t * L 1 by simp only [r]; ring, ← eq_mul_of_add_of_antitoneOn hantiL hadd ht]
      exact (Real.exp_log (hpos t ht)).symm
    have hr : 0 < r := by
      by_contra hr0
      have hge : ∀ t, 0 ≤ t → cdf μ t ≤ 0 := fun t ht => by
        have := hG t
        rw [hGexp t ht] at this
        have : 1 ≤ rexp (-(r * t)) := Real.one_le_exp (by nlinarith)
        linarith
      obtain ⟨t, ht⟩ := ((tendsto_cdf_atTop (μ := μ)).eventually
        (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).exists_forall_of_atTop
      have := ht (max t 0) (le_max_left _ _)
      linarith [hge (max t 0) (le_max_right _ _)]
    have := isProbabilityMeasure_expMeasure hr
    refine ⟨r, hr, Measure.eq_of_cdf _ _ ?_⟩
    ext t
    rw [cdf_expMeasure_eq hr]
    rcases lt_or_ge t 0 with ht | ht
    · simp only [not_le.2 ht, ↓reduceIte]
      exact hcdf_neg t ht
    · simp only [ht, ↓reduceIte]
      have := hG t
      rw [hGexp t ht] at this
      linarith

/-- **The minimum of independent exponential variables is exponential**:
`min(X, Y) ~ Exp(r + s)` for `X ~ Exp(r)`, `Y ~ Exp(s)` independent, the survival functions
multiplying, `{min > t} = (t, ∞) × (t, ∞)`. -/
theorem map_min_prod_expMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ((expMeasure r).prod (expMeasure s)).map (fun q : ℝ × ℝ => min q.1 q.2) = expMeasure (r + s) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hs
  have := isProbabilityMeasure_expMeasure (add_pos hr hs)
  have hm : Measurable fun q : ℝ × ℝ => min q.1 q.2 := by fun_prop
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [cdf_eq_real, cdf_expMeasure_eq (add_pos hr hs), map_measureReal_apply hm measurableSet_Iic]
  have hpre : (fun q : ℝ × ℝ => min q.1 q.2) ⁻¹' Iic t = (Ioi t ×ˢ Ioi t)ᶜ := by
    ext q
    simp only [mem_preimage, mem_Iic, mem_compl_iff, mem_prod, mem_Ioi, min_le_iff, not_and_or,
      not_lt]
  rw [hpre, probReal_compl_eq_one_sub (measurableSet_Ioi.prod measurableSet_Ioi),
    measureReal_prod_prod]
  rcases lt_or_ge t 0 with ht | ht
  · have h1 : (expMeasure r).real (Ioi t) = 1 := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
        cdf_expMeasure_eq hr]
      simp [not_le.2 ht]
    have h2 : (expMeasure s).real (Ioi t) = 1 := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
        cdf_expMeasure_eq hs]
      simp [not_le.2 ht]
    rw [h1, h2]
    simp [not_le.2 ht]
  · rw [measureReal_expMeasure_Ioi hr ht, measureReal_expMeasure_Ioi hs ht, ← Real.exp_add]
    simp only [ht, ↓reduceIte]
    congr 2
    ring

/-- **The race of two exponential clocks**: `P(X < Y) = r/(r + s)` for independent `X ~ Exp(r)`,
`Y ~ Exp(s)`, by Fubini, `P(Y > x) = e^{−sx}` and `∫ e^{−sx} dExp(r)(x) = r/(r + s)`. -/
theorem measureReal_prod_expMeasure_lt {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ((expMeasure r).prod (expMeasure s)).real {q : ℝ × ℝ | q.1 < q.2} = r / (r + s) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hs
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} := measurableSet_lt measurable_fst measurable_snd
  have hi : Integrable ({q : ℝ × ℝ | q.1 < q.2}.indicator (1 : ℝ × ℝ → ℝ))
      ((expMeasure r).prod (expMeasure s)) := (integrable_const (1 : ℝ)).indicator hS
  rw [← integral_indicator_one hS, integral_prod _ hi]
  have hin : ∀ x, ∫ y, {q : ℝ × ℝ | q.1 < q.2}.indicator 1 (x, y) ∂(expMeasure s) =
      (expMeasure s).real (Ioi x) := fun x => by
    rw [← integral_indicator_one measurableSet_Ioi]
    congr 1
  simp_rw [hin]
  -- `Exp(r)` lives on `[0, ∞)`
  have hsupp : ∀ᵐ x ∂(expMeasure r), 0 ≤ x := by
    rw [ae_iff]
    have : {a : ℝ | ¬0 ≤ a} = Iio 0 := by ext a; simp
    rw [this]
    have h := cdf_expMeasure_eq hr 0
    rw [cdf_eq_real] at h
    simp only [le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero, sub_self] at h
    exact measure_mono_null Iio_subset_Iic_self ((measureReal_eq_zero_iff).1 h)
  rw [integral_congr_ae (hsupp.mono fun x hx => measureReal_expMeasure_Ioi hs hx)]
  have h := integral_exp_mul_gammaMeasure (a := 1) (r := r) (s := -s) one_pos hr (by linarith)
  simp_rw [show ∀ x : ℝ, -(s * x) = -s * x from fun x => by ring]
  rw [expMeasure, h, Real.rpow_neg_one, show 1 - -s / r = (r + s) / r by field_simp; ring,
    inv_div]

/-- The slices of a product measure in the second variable: `(μ ⊗ ν)(S) = ∫ ν{y : (x, y) ∈ S} dμ(x)`. -/
theorem measureReal_prod_eq_integral_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ x, ν.real {y | (x, y) ∈ S} ∂μ := by
  have hi : Integrable (S.indicator (1 : α × β → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [← integral_indicator_one hS, integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have e : ∀ y, S.indicator (1 : α × β → ℝ) (x, y) = (Prod.mk x ⁻¹' S).indicator 1 y :=
    fun y => rfl
  simp only [e]
  rw [integral_indicator_one (measurable_prodMk_left hS)]
  rfl

/-- `∫_{(t, ∞)} e^{−sx} dExp(r)(x) = r e^{−(r+s)t}/(r + s)`, `t ≥ 0`. -/
theorem integral_Ioi_exp_neg_mul_expMeasure {r s t : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ x in Ioi t, rexp (-(s * x)) ∂(expMeasure r) = r / (r + s) * rexp (-((r + s) * t)) := by
  have hrs : 0 < r + s := by linarith
  have hdens : ∫ x in Ioi t, rexp (-(s * x)) ∂(expMeasure r) =
      ∫ x in Ioi t, r * rexp (-((r + s) * x)) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    unfold expMeasure gammaMeasure
    change ∫ x, (Ioi t).indicator (fun x => rexp (-(s * x))) x ∂volume.withDensity
      (fun x => ((gammaPDFReal 1 r x).toNNReal : ℝ≥0∞)) = _
    rw [integral_withDensity_eq_integral_smul (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (gammaPDFReal_nonneg one_pos hr x)]
    by_cases hx : x ∈ Ioi t
    · have hx0 : 0 ≤ x := le_trans ht (le_of_lt hx)
      simp only [indicator, hx, ↓reduceIte, gammaPDFReal, hx0, Real.rpow_one, sub_self,
        Real.rpow_zero, Real.Gamma_one, div_one, mul_one]
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    · simp [indicator, hx]
  rw [hdens, integral_const_mul]
  have h := integral_comp_mul_left_Ioi (fun x => rexp (-x)) t hrs
  simp only [smul_eq_mul] at h
  rw [h, integral_exp_neg_Ioi]
  field_simp

/-- **The first clock and the time it rings are independent**: for independent `X ~ Exp(r)`,
`Y ~ Exp(s)` and `t ≥ 0`, `P(min(X, Y) > t, X < Y) = r/(r + s) · e^{−(r+s)t}`, the product of
`P(X < Y) = r/(r + s)` and `P(min(X, Y) > t) = e^{−(r+s)t}`. -/
theorem measureReal_prod_expMeasure_lt_min {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 ≤ t) :
    ((expMeasure r).prod (expMeasure s)).real {q : ℝ × ℝ | t < q.1 ∧ q.1 < q.2} =
      r / (r + s) * rexp (-((r + s) * t)) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hs
  have hS : MeasurableSet {q : ℝ × ℝ | t < q.1 ∧ q.1 < q.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  rw [measureReal_prod_eq_integral_fst hS, ← integral_Ioi_exp_neg_mul_expMeasure hr hs.le ht]
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : t < x
  · simp only [indicator, mem_Ioi, hx, ↓reduceIte, true_and, mem_ofPred_eq]
    exact measureReal_expMeasure_Ioi hs (ht.trans hx.le)
  · simp only [indicator, mem_Ioi, hx, ↓reduceIte, false_and, mem_ofPred_eq, ofPred_false,
      measureReal_empty]

/-- `g_{a,r}(u/c)/c = g_{a,r/c}(u)` for the gamma densities, `c > 0`. -/
theorem gammaPDFReal_div_div {a r c : ℝ} (hr : 0 < r) (hc : 0 < c) (u : ℝ) :
    gammaPDFReal a r (u / c) / c = gammaPDFReal a (r / c) u := by
  rcases lt_or_ge u 0 with hu | hu
  · have : u / c < 0 := div_neg_of_neg_of_pos hu hc
    simp [gammaPDFReal, not_le.2 hu, not_le.2 this]
  · have : 0 ≤ u / c := div_nonneg hu hc.le
    simp only [gammaPDFReal, hu, this, ↓reduceIte]
    rw [Real.div_rpow hu hc.le, Real.div_rpow hr.le hc.le, Real.rpow_sub_one hc.ne',
      show r * (u / c) = r / c * u by ring]
    have h1 := (Real.rpow_pos_of_pos hc a).ne'
    field_simp

/-- **The scaling of the gamma laws**: `c X ~ Γ(a, r/c)` for `X ~ Γ(a, r)` and `c > 0`, by the
substitution `u = c x` in the distribution function. -/
theorem map_const_mul_gammaMeasure {a r c : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : 0 < c) :
    (gammaMeasure a r).map (c * ·) = gammaMeasure a (r / c) := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have := isProbabilityMeasure_gammaMeasure ha (div_pos hr hc)
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  have hpre : (c * ·) ⁻¹' Iic t = Iic (t / c) := by
    ext x; simp only [mem_preimage, mem_Iic]; rw [le_div_iff₀ hc, mul_comm]
  rw [cdf_eq_real, map_measureReal_apply (measurable_const_mul c) measurableSet_Iic, hpre,
    ← cdf_eq_real, cdf_gammaMeasure_eq_integral ha hr,
    cdf_gammaMeasure_eq_integral ha (div_pos hr hc)]
  simp_rw [← gammaPDFReal_div_div hr hc]
  rw [integral_div, ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  have e : (Iic t).indicator (fun u => gammaPDFReal a r (u / c)) =
      fun u => (Iic (t / c)).indicator (gammaPDFReal a r) (c⁻¹ * u) := by
    funext u
    by_cases hu : u ≤ t
    · rw [indicator_of_mem (mem_Iic.2 hu), indicator_of_mem (mem_Iic.2 (by
        rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_right hu hc.le)), inv_mul_eq_div]
    · rw [indicator_of_notMem (by simpa using hu), indicator_of_notMem (by
        rw [mem_Iic, inv_mul_eq_div, div_le_div_iff_of_pos_right hc]; exact hu)]
  rw [e, Measure.integral_comp_mul_left, inv_inv, abs_of_pos hc, smul_eq_mul]
  field_simp

/-- `c X ~ Exp(r/c)` for `X ~ Exp(r)`, `c > 0`. -/
theorem map_const_mul_expMeasure {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    (expMeasure r).map (c * ·) = expMeasure (r / c) :=
  map_const_mul_gammaMeasure one_pos hr hc

/-- **The Erlang law**: the `(n + 1)`-fold convolution of `Exp(r)`, the law of the sum of `n + 1`
independent `Exp(r)` variables, is `Γ(n + 1, r)`. -/
theorem iterate_conv_expMeasure {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (fun μ => μ ∗ expMeasure r)^[n] (expMeasure r) = gammaMeasure (n + 1) r := by
  induction n with
  | zero => simp [expMeasure]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, expMeasure,
      gammaMeasure_conv_gammaMeasure (by positivity) one_pos hr]
    push_cast
    ring_nf

/-- The mean and the variance of `Exp(r)`: `1/r` and `1/r²`. -/
theorem integral_id_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x, x ∂(expMeasure r) = 1 / r ∧
      ∫ x, x ^ 2 ∂(expMeasure r) - (∫ x, x ∂(expMeasure r)) ^ 2 = 1 / r ^ 2 := by
  unfold expMeasure
  rw [integral_id_gammaMeasure one_pos hr, integral_sq_gammaMeasure one_pos hr]
  refine ⟨rfl, ?_⟩
  field_simp
  ring

/-- The Poisson partial sums `Sₙ(t) = ∑_{k ≤ n} e^{−rt} (rt)ᵏ/k!` have `Sₙ′ = −r e^{−rt} (rt)ⁿ/n!`. -/
theorem hasDerivAt_poissonPartialSum (r : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun t => ∑ k ∈ Finset.range (n + 1), rexp (-(r * t)) * (r * t) ^ k / k.factorial)
      (-(r * (rexp (-(r * t)) * (r * t) ^ n / n.factorial))) t := by
  have hm : ∀ t : ℝ, HasDerivAt (fun t : ℝ => r * t) r t := fun t => by
    simpa using (hasDerivAt_id t).const_mul r
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => rexp (-(r * t))) (rexp (-(r * t)) * (-r)) t :=
    fun t => (hm t).neg.exp
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]
    convert hl t using 1; ring
  | succ n ih =>
    have hT : HasDerivAt (fun t => rexp (-(r * t)) * (r * t) ^ (n + 1) / ((n + 1).factorial : ℝ))
        (r * (rexp (-(r * t)) * (r * t) ^ n / n.factorial) -
          r * (rexp (-(r * t)) * (r * t) ^ (n + 1) / (n + 1).factorial)) t := by
      have h2 := (hm t).pow (n + 1)
      have := ((hl t).mul h2).div_const ((n + 1).factorial : ℝ)
      refine this.congr_deriv ?_
      have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      rw [Nat.factorial_succ]
      push_cast
      simp only [Pi.pow_apply]
      field_simp
      ring
    have := ih.add hT
    rw [show (fun t => ∑ k ∈ Finset.range (n + 1 + 1), rexp (-(r * t)) * (r * t) ^ k / k.factorial) =
      fun t => (∑ k ∈ Finset.range (n + 1), rexp (-(r * t)) * (r * t) ^ k / k.factorial) +
        rexp (-(r * t)) * (r * t) ^ (n + 1) / ((n + 1).factorial : ℝ) from
      funext fun t => Finset.sum_range_succ _ _]
    refine this.congr_deriv ?_
    ring

/-- **The gamma–Poisson duality**: for integer shape, `Γ(n + 1, r)(−∞, t] = 1 − ∑_{k ≤ n} e^{−rt} (rt)ᵏ/k!`,
`t ≥ 0`: the `(n + 1)`-th arrival of a Poisson process of rate `r` is before `t` iff more than `n`
arrivals fall in `[0, t]`. -/
theorem measureReal_gammaMeasure_Iic_nat {r : ℝ} (hr : 0 < r) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (gammaMeasure ((n : ℝ) + 1) r).real (Iic t) =
      1 - ∑ k ∈ Finset.range (n + 1), rexp (-(r * t)) * (r * t) ^ k / k.factorial := by
  have ha : (0 : ℝ) < n + 1 := by positivity
  have := isProbabilityMeasure_gammaMeasure ha hr
  set g := gammaPDFReal ((n : ℝ) + 1) r
  have hgi : Integrable g := by
    have h := integrable_toReal_of_lintegral_ne_top (μ := volume) (f := gammaPDF ((n : ℝ) + 1) r)
      (measurable_gammaPDFReal _ _).ennreal_ofReal.aemeasurable
      (by rw [lintegral_gammaPDF_eq_one ha hr]; exact ENNReal.one_ne_top)
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [gammaPDF, g]
    exact ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x)
  rw [← cdf_eq_real, cdf_gammaMeasure_eq_integral ha hr]
  have hsplit := intervalIntegral.integral_Iic_sub_Iic (f := g) hgi.integrableOn hgi.integrableOn
    (a := 0) (b := t)
  have h0 : ∫ x in Iic 0, g x = 0 := by
    rw [integral_Iic_eq_integral_Iio]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
      simp [g, gammaPDFReal, not_le.2 (mem_Iio.1 hx)]
  have hpt : ∀ x, 0 ≤ x → g x = r * (rexp (-(r * x)) * (r * x) ^ n / n.factorial) := fun x hx => by
    simp only [g, gammaPDFReal, hx, ↓reduceIte]
    rw [show (n : ℝ) + 1 - 1 = n by ring, Real.rpow_natCast, Real.Gamma_nat_eq_factorial,
      show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
    ring
  have hF : ∫ x in (0 : ℝ)..t, g x =
      1 - ∑ k ∈ Finset.range (n + 1), rexp (-(r * t)) * (r * t) ^ k / k.factorial := by
    rw [intervalIntegral.integral_congr (g := fun x => r * (rexp (-(r * x)) * (r * x) ^ n /
      n.factorial)) fun x hx => hpt x (by rw [uIcc_of_le ht] at hx; exact hx.1)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -∑ k ∈ Finset.range (n + 1), rexp (-(r * x)) * (r * x) ^ k / k.factorial)
      (fun x _ => by convert (hasDerivAt_poissonPartialSum r n x).neg using 1; ring)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    have hS0 : ∑ k ∈ Finset.range (n + 1), rexp (-(r * 0)) * (r * 0) ^ k / k.factorial = 1 := by
      rw [Finset.sum_range_succ']
      simp
    simp only [hS0]
    ring
  linarith

/-- **The gamma–Poisson duality, as laws**: `Γ(n + 1, r)(−∞, t] = Po(rt){k : k > n}` for `t ≥ 0`,
the `(n + 1)`-th arrival of a Poisson process of rate `r` falling before `t` iff more than `n`
arrivals fall in `[0, t]`. -/
theorem measureReal_gammaMeasure_Iic_eq_poissonMeasure {r : ℝ} (hr : 0 < r) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    (gammaMeasure ((n : ℝ) + 1) r).real (Iic t) =
      (poissonMeasure (r * t).toNNReal).real {k | n < k} := by
  rw [measureReal_gammaMeasure_Iic_nat hr n ht]
  have hc : {k : ℕ | n < k} = (↑(Finset.range (n + 1)) : Set ℕ)ᶜ := by
    ext k; simp
  rw [hc, probReal_compl_eq_one_sub (Finset.measurableSet _), ← sum_measureReal_singleton]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ (mul_nonneg hr.le ht)]

/-- `Exp(r)` has no atoms. -/
theorem expMeasure_singleton {r : ℝ} (x : ℝ) : expMeasure r {x} = 0 := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ (Real.volume_singleton)

/-- `Exp(r)(−∞, x) = 1 − e^{−rx}` for `x ≥ 0`. -/
theorem measureReal_expMeasure_Iio {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure r).real (Iio x) = 1 - rexp (-(r * x)) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [measureReal_congr (Iio_ae_eq_Iic' (expMeasure_singleton x)), ← cdf_eq_real,
    cdf_expMeasure_eq hr]
  simp [hx]

/-- **The integer part of an exponential variable is geometric**: `⌊X⌋ ~ Geom(1 − e^{−r})` for
`X ~ Exp(r)`, `P(⌊X⌋ = n) = e^{−rn}(1 − e^{−r})`. -/
theorem map_floor_expMeasure {r : ℝ} (hr : 0 < r) :
    (expMeasure r).map (fun x : ℝ => ⌊x⌋₊) =
      geometricMeasure ⟨1 - rexp (-r), by
        constructor
        · linarith [Real.exp_le_one_iff.2 (show -r ≤ 0 by linarith)]
        · linarith [Real.exp_pos (-r)]⟩ := by
  have := isProbabilityMeasure_expMeasure hr
  have hm : Measurable fun x : ℝ => ⌊x⌋₊ := Nat.measurable_floor
  set p : unitInterval := ⟨1 - rexp (-r), by
        constructor
        · linarith [Real.exp_le_one_iff.2 (show -r ≤ 0 by linarith)]
        · linarith [Real.exp_pos (-r)]⟩
  have hp : p ≠ 0 := fun h => by
    have : (1 : ℝ) - rexp (-r) = 0 := congrArg Subtype.val h
    have := Real.exp_lt_one_iff.2 (show -r < 0 by linarith)
    linarith
  refine Measure.ext_iff_singleton.2 fun n => ?_
  rw [Measure.map_apply hm (measurableSet_singleton n)]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← ENNReal.ofReal_toReal (measure_ne_top _ {n})]
  congr 1
  change (expMeasure r).real _ = (geometricMeasure p).real {n}
  rw [geometricMeasure_real_singleton hp]
  change _ = (1 - (1 - rexp (-r))) ^ n * (1 - rexp (-r))
  have e1 : (1 : ℝ) - (1 - rexp (-r)) = rexp (-r) := by ring
  rw [e1, ← Real.exp_nat_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (fun x : ℝ => ⌊x⌋₊) ⁻¹' {0} = Iio 1 := by
      ext x; simp
    rw [this, measureReal_expMeasure_Iio hr zero_le_one]
    simp
  · have : (fun x : ℝ => ⌊x⌋₊) ⁻¹' {n} = Iio ((n : ℝ) + 1) \ Iio n := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_Iio, not_lt]
      rw [Nat.floor_eq_iff' hn.ne']
      tauto
    rw [this, measureReal_sdiff (Iio_subset_Iio (by linarith)) measurableSet_Iio,
      measureReal_expMeasure_Iio hr (by positivity), measureReal_expMeasure_Iio hr (by positivity)]
    rw [show -(r * ((n : ℝ) + 1)) = ↑n * -r + -r by ring, Real.exp_add,
      show -(r * (n : ℝ)) = ↑n * -r by ring]
    ring

/-- Fubini for the probability of a measurable set under `μ ⊗ μ`, integrating in `x` first. -/
theorem measureReal_prod_eq_integral {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) : (μ.prod μ).real S = ∫ y, μ.real {x | (x, y) ∈ S} ∂μ := by
  have hi : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [← integral_indicator_one hS, integral_prod_symm _ hi]
  congr 1
  funext y
  change _ = μ.real ((fun x => (x, y)) ⁻¹' S)
  rw [← integral_indicator_one (measurable_prodMk_right hS)]
  rfl

/-- **The difference of two independent exponential variables is Laplace**: for `X`, `Y ~ Exp(r)`
independent, `P(X − Y ≤ t) = 1 − e^{−rt}/2` for `t ≥ 0` and `e^{rt}/2` for `t < 0`, the
distribution function of the density `(r/2) e^{−r|t|}`. -/
theorem measureReal_prod_expMeasure_sub_le {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ((expMeasure r).prod (expMeasure r)).real {q : ℝ × ℝ | q.1 - q.2 ≤ t} =
      if 0 ≤ t then 1 - rexp (-(r * t)) / 2 else rexp (r * t) / 2 := by
  have := isProbabilityMeasure_expMeasure hr
  set μ := expMeasure r
  have hsupp : ∀ᵐ y ∂μ, 0 ≤ y := by
    rw [ae_iff]
    have : {a : ℝ | ¬0 ≤ a} = Iio 0 := by ext a; simp
    rw [this]
    exact measure_mono_null Iio_subset_Iic_self (by
      have h := cdf_expMeasure_eq hr 0
      rw [cdf_eq_real] at h
      simp only [le_refl, ↓reduceIte, mul_zero, neg_zero, Real.exp_zero, sub_self] at h
      exact (measureReal_eq_zero_iff).1 h)
  have hmgf : ∫ y, rexp (-(r * y)) ∂μ = 1 / 2 := by
    have h := integral_exp_mul_gammaMeasure (a := 1) (r := r) (s := -r) one_pos hr (by linarith)
    simp_rw [show ∀ y : ℝ, -(r * y) = -r * y from fun y => by ring]
    simp only [μ, expMeasure]
    rw [h, Real.rpow_neg_one, show 1 - -r / r = 2 by field_simp; ring]
    norm_num
  -- the case `t ≥ 0`
  have hpos : ∀ s, 0 ≤ s → (μ.prod μ).real {q : ℝ × ℝ | q.1 - q.2 ≤ s} = 1 - rexp (-(r * s)) / 2 :=
    fun s hs => by
    rw [measureReal_prod_eq_integral (measurableSet_le (by fun_prop) measurable_const)]
    have hsec : ∀ y, {x : ℝ | (x, y) ∈ {q : ℝ × ℝ | q.1 - q.2 ≤ s}} = Iic (s + y) := fun y => by
      ext x; simp only [mem_ofPred_eq, mem_Iic]; constructor <;> intro h <;> linarith
    simp_rw [hsec]
    rw [integral_congr_ae (hsupp.mono fun y hy => show μ.real (Iic (s + y)) =
      1 - rexp (-(r * s)) * rexp (-(r * y)) by
        rw [← cdf_eq_real, cdf_expMeasure_eq hr]
        simp only [show 0 ≤ s + y by linarith, ↓reduceIte]
        rw [← Real.exp_add]; ring_nf)]
    have hi : Integrable (fun y => rexp (-(r * y))) μ := by
      by_contra hn
      rw [integral_undef hn] at hmgf
      norm_num at hmgf
    rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul, hmgf]
    simp
    ring
  -- the case `t < 0`, by the symmetry `(x, y) ↦ (y, x)` and the absence of atoms
  have hatom : ∀ s, (μ.prod μ).real {q : ℝ × ℝ | q.1 - q.2 = s} = 0 := fun s => by
    rw [measureReal_prod_eq_integral (measurableSet_eq_fun (by fun_prop) measurable_const)]
    have hsec : ∀ y, {x : ℝ | (x, y) ∈ {q : ℝ × ℝ | q.1 - q.2 = s}} = {s + y} := fun y => by
      ext x; simp only [mem_ofPred_eq, mem_singleton_iff]; constructor <;> intro h <;> linarith
    have hμ0 : ∀ x, μ.real {x} = 0 := fun x => by
      rw [measureReal_def, show μ {x} = 0 from expMeasure_singleton x, ENNReal.toReal_zero]
    simp_rw [hsec, hμ0, integral_zero]
  have hswap : (μ.prod μ).real {q : ℝ × ℝ | q.1 - q.2 ≤ t} =
      (μ.prod μ).real {q : ℝ × ℝ | -t ≤ q.1 - q.2} := by
    have e : {q : ℝ × ℝ | q.1 - q.2 ≤ t} = Prod.swap ⁻¹' {q : ℝ × ℝ | -t ≤ q.1 - q.2} := by
      ext q; simp only [mem_ofPred_eq, mem_preimage, Prod.fst_swap, Prod.snd_swap]
      constructor <;> intro h <;> linarith
    rw [e, ← map_measureReal_apply measurable_swap
      (measurableSet_le measurable_const (by fun_prop)), Measure.prod_swap]
  split_ifs with ht
  · exact hpos t ht
  · have hlt : 0 ≤ -t := by linarith
    have hc : {q : ℝ × ℝ | -t ≤ q.1 - q.2} = {q : ℝ × ℝ | q.1 - q.2 ≤ -t}ᶜ ∪
        {q : ℝ × ℝ | q.1 - q.2 = -t} := by
      ext q; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, not_le]
      constructor
      · intro h; rcases h.lt_or_eq with h | h
        · left; exact h
        · right; exact h.symm
      · rintro (h | h) <;> linarith
    rw [hswap, hc]
    have hA : MeasurableSet {q : ℝ × ℝ | q.1 - q.2 ≤ -t} :=
      measurableSet_le (by fun_prop) measurable_const
    have h1 := measureReal_union_le (μ := μ.prod μ) ({q : ℝ × ℝ | q.1 - q.2 ≤ -t}ᶜ)
      {q : ℝ × ℝ | q.1 - q.2 = -t}
    have h2 := measureReal_mono (μ := μ.prod μ)
      (subset_union_left (s := {q : ℝ × ℝ | q.1 - q.2 ≤ -t}ᶜ) (t := {q : ℝ × ℝ | q.1 - q.2 = -t}))
    rw [hatom, add_zero] at h1
    rw [probReal_compl_eq_one_sub hA, hpos (-t) hlt] at h1 h2
    rw [show -(r * -t) = r * t by ring] at h1 h2
    linarith

/-- `∫ |y| φ(t y) dγ(y) = 1/(π (1 + t²))`. -/
theorem integral_abs_mul_gaussianPDFReal_mul (t : ℝ) :
    ∫ y, |y| * gaussianPDFReal 0 1 (t * y) ∂γ = 1 / (π * (1 + t ^ 2)) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have e : ∀ y : ℝ, gaussianPDFReal 0 1 y * (|y| * gaussianPDFReal 0 1 (t * y)) =
      (fun u => (2 * π)⁻¹ * (u * rexp (-((1 + t ^ 2) / 2) * u ^ (2 : ℝ)))) |y| := fun y => by
    simp only [gaussianPDFReal_zero_one, Real.rpow_two, sq_abs]
    rw [show (√(2 * π))⁻¹ * rexp (-y ^ 2 / 2) * (|y| * ((√(2 * π))⁻¹ * rexp (-(t * y) ^ 2 / 2))) =
      ((√(2 * π))⁻¹ * (√(2 * π))⁻¹) * (|y| * (rexp (-y ^ 2 / 2) * rexp (-(t * y) ^ 2 / 2))) by ring,
      ← Real.exp_add, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    congr 3
    ring
  simp_rw [e]
  rw [integral_comp_abs (f := fun u => (2 * π)⁻¹ * (u * rexp (-((1 + t ^ 2) / 2) * u ^ (2 : ℝ)))),
    integral_const_mul]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := (1 + t ^ 2) / 2) two_pos
    (by norm_num) (by positivity)
  simp only [Real.rpow_one] at h
  rw [h, show (1 + 1 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, show -(1 + 1 : ℝ) / 2 = -1 by norm_num,
    Real.rpow_neg_one]
  have : (0 : ℝ) < 1 + t ^ 2 := by positivity
  field_simp

/-- `Φ′ = φ` for `Φ(s) = γ(−∞, s]`. -/
theorem hasDerivAt_measureReal_gaussianReal_Iic (s : ℝ) :
    HasDerivAt (fun s => (γ).real (Iic s)) (gaussianPDFReal 0 1 s) s := by
  have e : (fun s => (γ).real (Iic s)) = fun s => 1 - (γ).real (Ioi s) := funext fun s => by
    rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]
  rw [e]
  simpa using (hasDerivAt_measureReal_gaussianReal_Ioi s).const_sub 1

/-- `G(t) = ∫ Φ(t |y|) dγ(y)` has `G′(t) = 1/(π (1 + t²))`. -/
theorem hasDerivAt_integral_measureReal_gaussianReal_Iic (t : ℝ) :
    HasDerivAt (fun t => ∫ y, (γ).real (Iic (t * |y|)) ∂γ) (1 / (π * (1 + t ^ 2))) t := by
  have hΦc : Continuous fun s => (γ).real (Iic s) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_measureReal_gaussianReal_Iic s).continuousAt
  have hc : 0 < (√(2 * π))⁻¹ := by positivity
  have hφle : ∀ x, gaussianPDFReal 0 1 x ≤ (√(2 * π))⁻¹ := fun x => by
    rw [gaussianPDFReal_zero_one]
    exact mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x]))
  have habs : Integrable (fun y : ℝ => |y|) γ := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) 1
    exact (memLp_one_iff_integrable.1 this).abs
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ) (x₀ := t)
    (F := fun t y => (γ).real (Iic (t * |y|)))
    (F' := fun t y => |y| * gaussianPDFReal 0 1 (t * y))
    (bound := fun y => (√(2 * π))⁻¹ * |y|) (Filter.univ_mem)
    (Eventually.of_forall fun t => (hΦc.comp (by fun_prop)).aestronglyMeasurable)
    (Integrable.of_bound (hΦc.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
    (by
      have : Continuous fun y => |y| * gaussianPDFReal 0 1 (t * y) := by
        refine continuous_abs.mul (continuous_gaussianPDFReal_zero_one.comp (by fun_prop))
      exact this.aestronglyMeasurable)
    (ae_of_all _ fun y s _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hφle _) (abs_nonneg _))
    (habs.const_mul _)
    (ae_of_all _ fun y s _ => by
      have := (hasDerivAt_measureReal_gaussianReal_Iic (s * |y|)).comp s
        ((hasDerivAt_id s).mul_const |y|)
      refine this.congr_deriv ?_
      simp only [one_mul]
      rw [mul_comm]
      congr 1
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]
      · rw [abs_of_nonpos hy, mul_neg, ← gaussianPDFReal_zero_one_neg (s * y)])
  rw [integral_abs_mul_gaussianPDFReal_mul] at h
  exact h.2

/-- **`G(t) = ∫ Φ(t |y|) dγ(y) = ½ + arctan t/π`**. -/
theorem integral_measureReal_gaussianReal_Iic_mul_abs (t : ℝ) :
    ∫ y, (γ).real (Iic (t * |y|)) ∂γ = 1 / 2 + arctan t / π := by
  set H : ℝ → ℝ := fun t => ∫ y, (γ).real (Iic (t * |y|)) ∂γ - (1 / 2 + arctan t / π)
  have hH : ∀ t, HasDerivAt H 0 t := fun t => by
    have := (hasDerivAt_integral_measureReal_gaussianReal_Iic t).sub
      (((hasDerivAt_arctan t).div_const π).const_add (1 / 2))
    refine this.congr_deriv ?_
    have : (0 : ℝ) < 1 + t ^ 2 := by positivity
    field_simp
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hH t).differentiableAt) fun t => (hH t).deriv
  have h0 : H 0 = 0 := by
    simp only [H, zero_mul, arctan_zero, zero_div, add_zero, integral_const, smul_eq_mul]
    have hu : (γ).real Set.univ = 1 := by simp
    rw [hu, one_mul, ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi,
      measureReal_gaussianReal_Ioi, integral_Ioi_zero_gaussianPDFReal]
    norm_num
  have := hc t 0
  rw [h0] at this
  simp only [H] at this
  linarith

/-- The distribution function of the standard Cauchy law: `½ + arctan t/π`. -/
theorem cdf_cauchyMeasure_zero_one (t : ℝ) : cdf (cauchyMeasure 0 1) t = 1 / 2 + arctan t / π := by
  rw [cdf_eq_real, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, measureReal_def,
    withDensity_apply _ measurableSet_Iic]
  simp_rw [cauchyPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_cauchyPDFReal 0).integrableOn
      (ae_of_all _ fun x => (cauchyPDF_pos 0 one_ne_zero x).le),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ =>
      (cauchyPDF_pos 0 one_ne_zero x).le)]
  have hd : ∀ x ∈ Iio t, HasDerivAt (fun x => arctan x / π) (cauchyPDFReal 0 1 x) x := fun x _ => by
    refine ((hasDerivAt_arctan x).div_const π).congr_deriv ?_
    rw [cauchyPDFReal_def]
    simp
    ring
  have hlim : Tendsto (fun x => arctan x / π) atBot (𝓝 (-(π / 2) / π)) :=
    (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).div_const π
  rw [integral_Iic_of_hasDerivAt_of_tendsto (continuousAt_arctan.div_const π).continuousWithinAt hd
    (integrable_cauchyPDFReal 0).integrableOn hlim]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **The ratio of two independent standard Gaussians is Cauchy**: `(x, y) ↦ x/y` maps `γ ⊗ γ`
to the standard Cauchy law; given `y`, `x/y ≤ t` has probability `Φ(t |y|)`, and
`∫ Φ(t |y|) dγ(y) = ½ + arctan t/π`. -/
theorem map_div_prod_gaussianReal : ((γ).prod γ).map (fun q : ℝ × ℝ => q.1 / q.2) =
    cauchyMeasure 0 1 := by
  have hm : Measurable fun q : ℝ × ℝ => q.1 / q.2 := by fun_prop
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [cdf_cauchyMeasure_zero_one, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic,
    ← integral_measureReal_gaussianReal_Iic_mul_abs t]
  rw [measureReal_prod_eq_integral (hm measurableSet_Iic)]
  have hnull : ∀ᵐ y ∂γ, y ≠ 0 := by
    have : (γ) {0} = 0 := by
      rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ (measurableSet_singleton 0)]
      exact setLIntegral_measure_zero _ _ (Real.volume_singleton)
    exact measure_eq_zero_iff_ae_notMem.1 this |>.mono fun y hy => by simpa using hy
  refine integral_congr_ae (hnull.mono fun y hy => ?_)
  dsimp only
  rcases hy.lt_or_gt with hy | hy
  · have e : {x : ℝ | (x, y) ∈ (fun q : ℝ × ℝ => q.1 / q.2) ⁻¹' Iic t} =
        (fun x : ℝ => -x) ⁻¹' Iic (t * |y|) := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, mem_Iic, abs_of_neg hy]
      rw [div_le_iff_of_neg hy]
      constructor <;> intro h <;> linarith
    rw [e, ← map_measureReal_apply (by fun_prop) measurableSet_Iic, gaussianReal_map_neg, neg_zero]
  · have e : {x : ℝ | (x, y) ∈ (fun q : ℝ × ℝ => q.1 / q.2) ⁻¹' Iic t} = Iic (t * |y|) := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, mem_Iic, abs_of_pos hy]
      rw [div_le_iff₀ hy]
    rw [e]

/-- **The reciprocal of a standard Cauchy variable is standard Cauchy**: `C = X/Y` and
`1/C = Y/X`, which has the same law by the symmetry `(x, y) ↦ (y, x)` of `γ ⊗ γ`. -/
theorem map_inv_cauchyMeasure_zero_one : (cauchyMeasure 0 1).map (fun x : ℝ => x⁻¹) =
    cauchyMeasure 0 1 := by
  rw [← map_div_prod_gaussianReal, Measure.map_map (by fun_prop) (by fun_prop)]
  have e : ((fun x : ℝ => x⁻¹) ∘ fun q : ℝ × ℝ => q.1 / q.2) =
      (fun q : ℝ × ℝ => q.1 / q.2) ∘ Prod.swap := by
    funext q; simp [inv_div]
  rw [e, ← Measure.map_map (by fun_prop) measurable_swap, Measure.prod_swap]

/-- **The Rayleigh law**: `P(√(X² + Y²) ≤ t) = 1 − e^{−t²/2}` for `t ≥ 0`, from `X² + Y² ~ Exp(½)`. -/
theorem measureReal_sqrt_sq_add_sq_le {t : ℝ} (ht : 0 ≤ t) :
    ((γ).prod γ).real {q : ℝ × ℝ | √(q.1 ^ 2 + q.2 ^ 2) ≤ t} = 1 - rexp (-(t ^ 2) / 2) := by
  have e : {q : ℝ × ℝ | √(q.1 ^ 2 + q.2 ^ 2) ≤ t} =
      (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) ⁻¹' Iic (t ^ 2) := by
    ext q
    simp only [mem_ofPred_eq, mem_preimage, mem_Iic]
    rw [Real.sqrt_le_left ht]
  have := isProbabilityMeasure_expMeasure (r := 1 / 2) (by norm_num)
  rw [e, ← map_measureReal_apply (by fun_prop) measurableSet_Iic, map_sq_add_sq_prod_gaussianReal,
    ← cdf_eq_real, cdf_expMeasure_eq (by norm_num)]
  simp only [sq_nonneg, ↓reduceIte]
  ring_nf

/-- **The standard Cauchy law has no mean**: `x ↦ x` is not integrable, as
`x/(π(1 + x²)) ≥ 1/(2π x)` on `(1, ∞)`. -/
theorem not_integrable_id_cauchyMeasure : ¬ Integrable (fun x : ℝ => x) (cauchyMeasure 0 1) := by
  intro h
  rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_cauchyPDF 0 1)
      (ae_of_all _ fun x => by simp [cauchyPDF_def])] at h
  have h' : IntegrableOn (fun x : ℝ => (2 * π)⁻¹ * x⁻¹) (Ioi 1) := by
    refine h.integrableOn.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun x (hx : 1 < x) => ?_))
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [cauchyPDF_def, smul_eq_mul, cauchyPDFReal_def, NNReal.coe_one, sub_zero, one_pow,
      mul_one]
    rw [ENNReal.toReal_ofReal (by positivity)]
    have hp := Real.pi_pos
    rw [show (2 * π)⁻¹ * x⁻¹ = π⁻¹ * (1 / (2 * x)) by field_simp,
      show π⁻¹ * (x ^ 2 + 1)⁻¹ * x = π⁻¹ * (x / (x ^ 2 + 1)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have := h'.const_mul (2 * π)
  simp only [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), one_mul] at this
  exact not_integrableOn_Ioi_inv this

/-- **The Cauchy law is the tangent of a uniform angle**: `tan Θ` is standard Cauchy for `Θ`
uniform on `(−π/2, π/2)`, as `tan Θ ≤ t` iff `Θ ≤ arctan t`. -/
theorem map_tan_uniform_eq_cauchyMeasure :
    (ENNReal.ofReal π⁻¹ • (volume : Measure ℝ).restrict (Ioo (-(π / 2)) (π / 2))).map Real.tan =
      cauchyMeasure 0 1 := by
  set μ := ENNReal.ofReal π⁻¹ • (volume : Measure ℝ).restrict (Ioo (-(π / 2)) (π / 2))
  have hp := Real.pi_pos
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioo, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by positivity), show π⁻¹ * (π / 2 - -(π / 2)) = 1 by field_simp; ring,
      ENNReal.ofReal_one]⟩
  have htan : Measurable Real.tan := by
    rw [show Real.tan = fun x => Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]; fun_prop
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [cdf_cauchyMeasure_zero_one, cdf_eq_real, map_measureReal_apply htan measurableSet_Iic]
  have e : Ioo (-(π / 2)) (π / 2) ∩ Real.tan ⁻¹' Iic t = Ioc (-(π / 2)) (arctan t) := by
    ext θ
    simp only [mem_inter_iff, mem_Ioo, mem_preimage, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_⟩
      rw [← arctan_tan h1 h2]
      exact arctan_mono h3
    · rintro ⟨h1, h2⟩
      have h3 := arctan_lt_pi_div_two t
      refine ⟨⟨h1, h2.trans_lt h3⟩, ?_⟩
      rw [← tan_arctan t]
      exact strictMonoOn_tan.monotoneOn ⟨h1, h2.trans_lt h3⟩ ⟨neg_pi_div_two_lt_arctan t, h3⟩ h2
  rw [measureReal_def]
  simp only [μ, Measure.smul_apply, Measure.restrict_apply (htan measurableSet_Iic), smul_eq_mul]
  rw [inter_comm, e, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by linarith [neg_pi_div_two_lt_arctan t]))]
  field_simp
  ring

/-- `E min(X, Y) = 1/(r + s)` for independent `X ~ Exp(r)`, `Y ~ Exp(s)`. -/
theorem integral_min_prod_expMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∫ q, min q.1 q.2 ∂((expMeasure r).prod (expMeasure s)) = 1 / (r + s) := by
  rw [← integral_map (f := fun x : ℝ => x) (by fun_prop) (by
    rw [map_min_prod_expMeasure hr hs]; fun_prop), map_min_prod_expMeasure hr hs]
  exact (integral_id_expMeasure (add_pos hr hs)).1

/-- **The sum of two independent `Exp(r)` variables**: `P(X + Y ≤ t) = 1 − e^{−rt}(1 + rt)`, `t ≥ 0`,
the law being `Γ(2, r)`. -/
theorem measureReal_conv_expMeasure_Iic {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure r ∗ expMeasure r).real (Iic t) = 1 - rexp (-(r * t)) * (1 + r * t) := by
  have h := iterate_conv_expMeasure hr 1
  simp only [Function.iterate_one, Nat.cast_one] at h
  rw [h, show (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, measureReal_gammaMeasure_Iic_nat hr 1 ht]
  simp [Finset.sum_range_succ]
  ring

/-- The gamma density is integrable. -/
theorem integrable_gammaPDFReal {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (gammaPDFReal a r) := by
  have h := integrable_toReal_of_lintegral_ne_top (μ := volume) (f := gammaPDF a r)
    (measurable_gammaPDFReal _ _).ennreal_ofReal.aemeasurable
    (by rw [lintegral_gammaPDF_eq_one ha hr]; exact ENNReal.one_ne_top)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [gammaPDF]
  exact ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x)

/-- `F_a′ = g_a` on `(0, ∞)` for the gamma distribution function. -/
theorem hasDerivAt_cdf_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => (gammaMeasure a r).real (Iic s)) (gammaPDFReal a r s) s := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have hgi := integrable_gammaPDFReal ha hr
  have e : ∀ u, (gammaMeasure a r).real (Iic u) =
      (∫ x in Iic (s / 2), gammaPDFReal a r x) + ∫ x in (s / 2)..u, gammaPDFReal a r x := fun u => by
    rw [← cdf_eq_real, cdf_gammaMeasure_eq_integral ha hr]
    linarith [intervalIntegral.integral_Iic_sub_Iic (f := gammaPDFReal a r) hgi.integrableOn
      hgi.integrableOn (a := s / 2) (b := u)]
  simp_rw [e]
  have hcont : ContinuousOn (gammaPDFReal a r) (Ioi 0) := by
    have : ContinuousOn (fun x : ℝ => r ^ a / Real.Gamma a * x ^ (a - 1) * rexp (-(r * x)))
        (Ioi 0) := by
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) (by fun_prop)
      exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
    refine this.congr fun x hx => ?_
    simp only [gammaPDFReal, le_of_lt (mem_Ioi.1 hx), ↓reduceIte]
  have hca : ContinuousAt (gammaPDFReal a r) s := hcont.continuousAt (Ioi_mem_nhds hs)
  refine (intervalIntegral.integral_hasDerivAt_right hgi.intervalIntegrable
    ((measurable_gammaPDFReal a r).stronglyMeasurable.stronglyMeasurableAtFilter) hca).const_add _

/-- `y ↦ y^p` is integrable for `Γ(b, r)`, `p > −b`. -/
theorem integrable_rpow_gammaMeasure {b r p : ℝ} (hb : 0 < b) (hr : 0 < r) (hp : -b < p) :
    Integrable (fun y : ℝ => y ^ p) (gammaMeasure b r) := by
  by_contra hn
  have h := integral_rpow_gammaMeasure hb hr hp
  rw [integral_undef hn] at h
  have : 0 < Real.Gamma (b + p) / (Real.Gamma b * r ^ p) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.Gamma_pos_of_pos hb) (Real.rpow_pos_of_pos hr p))
  linarith

/-- `∫ y g_a(c y) dΓ(b, r)(y) = r^{a+b} c^{a−1} Γ(a + b)/(Γ(a) Γ(b) (r(1 + c))^{a+b})`, `c > 0`. -/
theorem integral_mul_gammaPDFReal_gammaMeasure {a b r c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hc : 0 < c) :
    ∫ y, y * gammaPDFReal a r (c * y) ∂(gammaMeasure b r) =
      r ^ (a + b) * c ^ (a - 1) * Real.Gamma (a + b) /
        (Real.Gamma a * Real.Gamma b * (r * (1 + c)) ^ (a + b)) := by
  unfold gammaMeasure
  change ∫ y, y * gammaPDFReal a r (c * y) ∂volume.withDensity
    (fun x => ((gammaPDFReal b r x).toNNReal : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  have e : ∀ y, y ≠ 0 → (gammaPDFReal b r y).toNNReal • (y * gammaPDFReal a r (c * y)) =
      (Ioi 0).indicator (fun y => r ^ b / Real.Gamma b * (r ^ a / Real.Gamma a * c ^ (a - 1)) *
        (y ^ (a + b - 1) * rexp (-(r * (1 + c)) * y ^ (1 : ℝ)))) y := fun y hy0 => by
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (gammaPDFReal_nonneg hb hr y)]
    by_cases hy : 0 < y
    · have hcy : 0 ≤ c * y := by positivity
      simp only [indicator, mem_Ioi, hy, ↓reduceIte, gammaPDFReal, hy.le, hcy, Real.rpow_one]
      rw [Real.mul_rpow hc.le hy.le, show a + b - 1 = (b - 1) + (a - 1) + 1 by ring,
        Real.rpow_add hy, Real.rpow_add hy, Real.rpow_one]
      have : rexp (-(r * y)) * rexp (-(r * (c * y))) = rexp (-(r * (1 + c)) * y) := by
        rw [← Real.exp_add]; ring_nf
      linear_combination (r ^ b / Real.Gamma b * y ^ (b - 1) * y * (r ^ a / Real.Gamma a) *
        (c ^ (a - 1) * y ^ (a - 1))) * this
    · simp only [indicator, mem_Ioi, hy, ↓reduceIte]
      rcases (not_lt.1 hy).lt_or_eq with h | h
      · simp [gammaPDFReal, not_le.2 h]
      · exact absurd h hy0
  rw [integral_congr_ae ((Set.countable_singleton (0 : ℝ)).ae_notMem volume |>.mono fun x hx =>
    e x hx), integral_indicator measurableSet_Ioi, integral_const_mul,
    _root_.integral_rpow_mul_exp_neg_mul_rpow one_pos (by linarith) (by positivity),
    show (a + b - 1 + 1) / 1 = a + b by ring, show -(a + b - 1 + 1) / 1 = -(a + b) by ring,
    Real.rpow_neg (by positivity)]
  have h1 := (Real.Gamma_pos_of_pos ha).ne'
  have h2 := (Real.Gamma_pos_of_pos hb).ne'
  have h3 := (Real.rpow_pos_of_pos (show 0 < r * (1 + c) by positivity) (a + b)).ne'
  rw [Real.rpow_add hr]
  field_simp

/-- At `c = t/(1 − t)`, `I(c)/(1 − t)² ` is the Beta density at `t ∈ (0, 1)`. -/
theorem integral_mul_gammaPDFReal_gammaMeasure_eq_betaPDFReal {a b r t : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hr : 0 < r) (ht0 : 0 < t) (ht1 : t < 1) :
    1 / (1 - t) ^ 2 * ∫ y, y * gammaPDFReal a r (t / (1 - t) * y) ∂(gammaMeasure b r) =
      betaPDFReal a b t := by
  have hs : 0 < 1 - t := by linarith
  rw [integral_mul_gammaPDFReal_gammaMeasure ha hb hr (div_pos ht0 hs), betaPDFReal,
    ite_eq_left ⟨ht0, ht1⟩, ProbabilityTheory.beta]
  rw [show r * (1 + t / (1 - t)) = r / (1 - t) by field_simp; ring, Real.div_rpow ht0.le hs.le,
    Real.div_rpow hr.le hs.le, show a + b = (a - 1) + (b - 1) + 2 by ring, Real.rpow_add hs,
    Real.rpow_add hs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (a - 1) + (b - 1) + ((2 : ℕ) : ℝ) = a + b by push_cast; ring]
  have h1 := (Real.Gamma_pos_of_pos ha).ne'
  have h2 := (Real.Gamma_pos_of_pos hb).ne'
  have h3 := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have h4 := (Real.rpow_pos_of_pos hs (a - 1)).ne'
  have h5 := (Real.rpow_pos_of_pos hs (b - 1)).ne'
  have h6 := (Real.rpow_pos_of_pos hr (a + b)).ne'
  field_simp

/-- `Γ(b, r)` lives on `(0, ∞)`. -/
theorem ae_pos_gammaMeasure (b r : ℝ) : ∀ᵐ y ∂(gammaMeasure b r), 0 < y := by
  rw [ae_iff]
  have : {a : ℝ | ¬0 < a} = Iic 0 := by ext a; simp
  rw [this]
  refine measure_mono_null (show Iic (0 : ℝ) ⊆ Iio 0 ∪ {0} from fun x hx =>
    (lt_or_eq_of_le (mem_Iic.1 hx)).elim Or.inl (fun h => Or.inr h)) ?_
  refine measure_union_null ?_ ?_
  · rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
    exact setLIntegral_eq_zero measurableSet_Iio fun x (hx : x < 0) => gammaPDF_of_neg hx
  · rw [gammaMeasure, withDensity_apply _ (measurableSet_singleton 0)]
    exact setLIntegral_measure_zero _ _ Real.volume_singleton

/-- `c ↦ c^{a−1}` on `[c₁, c₂]`, `0 < c₁`, is at most `c₁^{a−1} + c₂^{a−1}`. -/
theorem rpow_le_add_rpow {c c₁ c₂ e : ℝ} (h1 : 0 < c₁) (hc1 : c₁ ≤ c) (hc2 : c ≤ c₂) :
    c ^ e ≤ c₁ ^ e + c₂ ^ e := by
  rcases le_total 0 e with he | he
  · have := Real.rpow_le_rpow (h1.le.trans hc1) hc2 he
    linarith [Real.rpow_nonneg h1.le e]
  · have := Real.rpow_le_rpow_of_nonpos h1 hc1 he
    linarith [Real.rpow_nonneg (h1.le.trans (hc1.trans hc2)) e]

/-- **The derivative of `G(t) = P(X/(X + Y) ≤ t) = ∫ F_a(t y/(1 − t)) dΓ(b, r)(y)`** is the Beta
density on `(0, 1)`. -/
theorem hasDerivAt_integral_cdf_gammaMeasure {a b r t₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (h0 : 0 < t₀) (h1 : t₀ < 1) :
    HasDerivAt (fun t => ∫ y, (gammaMeasure a r).real (Iic (t / (1 - t) * y)) ∂(gammaMeasure b r))
      (betaPDFReal a b t₀) t₀ := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have := isProbabilityMeasure_gammaMeasure hb hr
  set u₁ := t₀ / 2
  set u₂ := (1 + t₀) / 2
  have hu₁ : 0 < u₁ := by positivity
  have hu₂ : u₂ < 1 := by simp only [u₂]; linarith
  set c₁ := u₁ / (1 - u₁)
  set c₂ := u₂ / (1 - u₂)
  have hc₁ : 0 < c₁ := div_pos hu₁ (by simp only [u₁]; linarith)
  set D := 1 / (1 - u₂) ^ 2
  set K := r ^ a / Real.Gamma a * (c₁ ^ (a - 1) + c₂ ^ (a - 1)) * D
  have hFm : Measurable fun s => (gammaMeasure a r).real (Iic s) := by
    simp_rw [← cdf_eq_real]; exact (cdf _).mono.measurable
  have hs : Ioo u₁ u₂ ∈ 𝓝 t₀ := Ioo_mem_nhds (by simp only [u₁]; linarith)
    (by simp only [u₂]; linarith)
  have hcd : ∀ t, t < 1 → ∀ y : ℝ, HasDerivAt (fun t => t / (1 - t) * y) (y / (1 - t) ^ 2) t :=
    fun t ht y => by
    have hne : (1 : ℝ) - t ≠ 0 := by linarith
    have := ((hasDerivAt_id t).div ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) hne).mul_const y
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, id]
    field_simp
    ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gammaMeasure b r) (x₀ := t₀)
    (F := fun t y => (gammaMeasure a r).real (Iic (t / (1 - t) * y)))
    (F' := fun t y => gammaPDFReal a r (t / (1 - t) * y) * (y / (1 - t) ^ 2))
    (bound := fun y => K * y ^ a) hs
    (Eventually.of_forall fun t => (hFm.comp (measurable_const_mul _)).aestronglyMeasurable)
    (Integrable.of_bound (hFm.comp (measurable_const_mul _)).aestronglyMeasurable 1
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
    (((measurable_gammaPDFReal a r).comp (measurable_const_mul _)).mul
      (measurable_id.div_const _)).aestronglyMeasurable
    ((ae_pos_gammaMeasure b r).mono fun y hy t ht => by
      have ht1 : t < 1 := ht.2.trans hu₂
      have ht0 : 0 < t := hu₁.trans ht.1
      have hs1 : 0 < 1 - t := by linarith
      have hc : 0 < t / (1 - t) := div_pos ht0 hs1
      have hcy : 0 ≤ t / (1 - t) * y := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gammaPDFReal_nonneg ha hr _) (by positivity))]
      simp only [gammaPDFReal, hcy, ↓reduceIte]
      rw [Real.mul_rpow hc.le hy.le]
      -- the three factors
      have hcb : (t / (1 - t)) ^ (a - 1) ≤ c₁ ^ (a - 1) + c₂ ^ (a - 1) := by
        refine rpow_le_add_rpow hc₁ ?_ ?_
        · rw [div_le_div_iff₀ (by simp only [u₁]; linarith) hs1]; nlinarith [ht.1]
        · rw [div_le_div_iff₀ hs1 (by linarith)]; nlinarith [ht.2]
      have hdb : y / (1 - t) ^ 2 ≤ D * y := by
        simp only [D]
        rw [div_le_iff₀ (by positivity), one_div, mul_assoc, mul_comm, ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos (by linarith) 2)]
        have : (1 - u₂) ^ 2 ≤ (1 - t) ^ 2 := by
          have : 0 < 1 - u₂ := by linarith
          nlinarith [ht.2]
        nlinarith
      have he : rexp (-(r * (t / (1 - t) * y))) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 ≤ r * (t / (1 - t) * y) := by positivity
        linarith)
      have hya : y ^ (a - 1) * y = y ^ a := by
        rw [← Real.rpow_add_one hy.ne']; ring_nf
      have hG := (Real.Gamma_pos_of_pos ha)
      have hra := Real.rpow_pos_of_pos hr a
      have hy1 := Real.rpow_pos_of_pos hy (a - 1)
      calc r ^ a / Real.Gamma a * ((t / (1 - t)) ^ (a - 1) * y ^ (a - 1)) *
            rexp (-(r * (t / (1 - t) * y))) * (y / (1 - t) ^ 2)
          ≤ r ^ a / Real.Gamma a * ((c₁ ^ (a - 1) + c₂ ^ (a - 1)) * y ^ (a - 1)) * 1 * (D * y) := by
            gcongr
          _ = K * y ^ a := by simp only [K]; rw [← hya]; ring)
    ((integrable_rpow_gammaMeasure hb hr (by linarith)).const_mul K)
    ((ae_pos_gammaMeasure b r).mono fun y hy t ht => by
      have ht1 : t < 1 := ht.2.trans hu₂
      have ht0 : 0 < t := hu₁.trans ht.1
      have hpos : 0 < t / (1 - t) * y := mul_pos (div_pos ht0 (by linarith)) hy
      exact (hasDerivAt_cdf_gammaMeasure ha hr hpos).comp t (hcd t ht1 y))
  rw [← integral_mul_gammaPDFReal_gammaMeasure_eq_betaPDFReal ha hb hr h0 h1, ← integral_const_mul]
  refine h.2.congr_deriv (integral_congr_ae (ae_of_all _ fun y => ?_))
  simp only
  ring

/-- The Beta density is integrable. -/
theorem integrable_betaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (betaPDFReal a b) := by
  have h := integrable_toReal_of_lintegral_ne_top (μ := volume) (f := betaPDF a b)
    (measurable_betaPDFReal _ _).ennreal_ofReal.aemeasurable
    (by rw [lintegral_betaPDF_eq_one ha hb]; exact ENNReal.one_ne_top)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [betaPDF]
  refine ENNReal.toReal_ofReal ?_
  by_cases hx : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos hx.1 hx.2 ha hb).le
  · simp [betaPDFReal, hx]

/-- The Beta primitive `B(t) = ∫_0^t β_{a,b}` has `B′ = β_{a,b}` on `(0, 1)`. -/
theorem hasDerivAt_integral_betaPDFReal {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < t)
    (h1 : t < 1) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, betaPDFReal a b x) (betaPDFReal a b t) t := by
  have hcont : ContinuousOn (betaPDFReal a b) (Ioo 0 1) := by
    have : ContinuousOn (fun x : ℝ => 1 / ProbabilityTheory.beta a b * x ^ (a - 1) * (1 - x) ^ (b - 1))
        (Ioo 0 1) := by
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
      · exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx.1)
      · exact (continuousOn_const.sub continuousOn_id).rpow_const fun x hx =>
          Or.inl (sub_pos.2 hx.2).ne'
    refine this.congr fun x hx => ?_
    simp only [betaPDFReal, hx.1, hx.2, and_self, ↓reduceIte]
  exact intervalIntegral.integral_hasDerivAt_right
    ((integrable_betaPDFReal ha hb).intervalIntegrable)
    ((measurable_betaPDFReal a b).stronglyMeasurable.stronglyMeasurableAtFilter)
    (hcont.continuousAt (Ioo_mem_nhds h0 h1))

/-- Fubini for the probability of a measurable set under `μ ⊗ ν`, integrating in `x` first. -/
theorem measureReal_prod_eq_integral₂ {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ y, μ.real {x | (x, y) ∈ S} ∂ν := by
  have hi : Integrable (S.indicator (1 : ℝ × ℝ → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [← integral_indicator_one hS, integral_prod_symm _ hi]
  congr 1
  funext y
  change _ = μ.real ((fun x => (x, y)) ⁻¹' S)
  rw [← integral_indicator_one (measurable_prodMk_right hS)]
  rfl

/-- **`P(X ≤ t Y/(1 − t)) = ∫_0^t β_{a,b}`** for independent `X ~ Γ(a, r)`, `Y ~ Γ(b, r)` and
`t ∈ (0, 1)`. -/
theorem measureReal_prod_gammaMeasure_le_mul {a b r t : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (h0 : 0 < t) (h1 : t < 1) :
    ((gammaMeasure a r).prod (gammaMeasure b r)).real {q : ℝ × ℝ | q.1 ≤ t / (1 - t) * q.2} =
      ∫ x in (0 : ℝ)..t, betaPDFReal a b x := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have := isProbabilityMeasure_gammaMeasure hb hr
  set P := (gammaMeasure a r).prod (gammaMeasure b r)
  set G : ℝ → ℝ := fun t => ∫ y, (gammaMeasure a r).real (Iic (t / (1 - t) * y)) ∂(gammaMeasure b r)
  set B : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, betaPDFReal a b x
  have hS : ∀ c : ℝ, MeasurableSet {q : ℝ × ℝ | q.1 ≤ c * q.2} := fun c =>
    measurableSet_le measurable_fst (measurable_snd.const_mul c)
  have hGP : ∀ t, P.real {q : ℝ × ℝ | q.1 ≤ t / (1 - t) * q.2} = G t := fun t => by
    rw [measureReal_prod_eq_integral₂ (hS _)]
    rfl
  -- `G − B` is constant on `(0, 1)`
  have hH : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => G t - B t) 0 u := fun u hu => by
    have := (hasDerivAt_integral_cdf_gammaMeasure ha hb hr hu.1 hu.2).sub
      (hasDerivAt_integral_betaPDFReal ha hb hu.1 hu.2)
    rw [sub_self] at this
    exact this
  have hconst : ∀ u v, u ∈ Ioo (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 → u ≤ v →
      G v - B v = G u - B u := fun u v hu hv huv => by
    have := constant_of_has_deriv_right_zero (f := fun t => G t - B t) (a := u) (b := v)
      (HasDerivAt.continuousOn fun x hx => hH x ⟨hu.1.trans_le hx.1, hx.2.trans_lt hv.2⟩)
      (fun x hx => (hH x ⟨hu.1.trans_le hx.1, hx.2.trans hv.2⟩).hasDerivWithinAt) v
      ⟨huv, le_rfl⟩
    exact this
  -- the limit along `tₙ = 1/(n + 2)`, where `tₙ/(1 − tₙ) = 1/(n + 1)`
  set tn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have htn : ∀ n, tn n ∈ Ioo (0 : ℝ) 1 := fun n => by
    simp only [tn, mem_Ioo]
    constructor
    · positivity
    · rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcn : ∀ n, tn n / (1 - tn n) = 1 / ((n : ℝ) + 1) := fun n => by
    simp only [tn]
    have h2 : (0 : ℝ) < n + 2 := by positivity
    have : (1 : ℝ) - 1 / ((n : ℝ) + 2) = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by field_simp; ring
    rw [this]
    have : (0 : ℝ) < n + 1 := by positivity
    field_simp
  have hP0 : Tendsto (fun n : ℕ => P.real {q : ℝ × ℝ | q.1 ≤ 1 / ((n : ℝ) + 1) * q.2}) atTop (𝓝 0) := by
    have hpos1 : ∀ᵐ q ∂P, 0 < q.1 := Measure.quasiMeasurePreserving_fst.ae (ae_pos_gammaMeasure a r)
    have hpos2 : ∀ᵐ q ∂P, 0 < q.2 := Measure.quasiMeasurePreserving_snd.ae (ae_pos_gammaMeasure b r)
    set T : ℕ → Set (ℝ × ℝ) := fun n => {q | 0 < q.2 ∧ q.1 ≤ 1 / ((n : ℝ) + 1) * q.2}
    have hT : ∀ n, MeasurableSet (T n) := fun n =>
      (measurableSet_lt measurable_const measurable_snd).inter (hS _)
    have heq : ∀ n : ℕ, P.real {q : ℝ × ℝ | q.1 ≤ 1 / ((n : ℝ) + 1) * q.2} = P.real (T n) := fun n =>
      measureReal_congr (Filter.eventuallyEqSet_iff.2 (hpos2.mono fun q hq =>
        ⟨fun h => ⟨hq, h⟩, fun h => h.2⟩))
    have hanti : Antitone T := fun n m hnm q hq => by
      refine ⟨hq.1, hq.2.trans ?_⟩
      have : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
      exact mul_le_mul_of_nonneg_right this hq.1.le
    have hlim := tendsto_measure_iInter_atTop (μ := P) (fun n => (hT n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have hnull : P (⋂ n, T n) = 0 := by
      refine measure_mono_null (fun q hq => ?_) (ae_iff.1 hpos1)
      simp only [mem_iInter] at hq
      simp only [mem_ofPred_eq, not_lt]
      have h' : ∀ n : ℕ, q.1 ≤ 1 / ((n : ℝ) + 1) * q.2 := fun n => (hq n).2
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * q.2) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const q.2
      exact ge_of_tendsto ht (Eventually.of_forall h') |> fun h => by linarith
    rw [hnull] at hlim
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    simp only [ENNReal.toReal_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [heq n, measureReal_def]
  have hB0 : Tendsto (fun n => B (tn n)) atTop (𝓝 0) := by
    have hc := (intervalIntegral.continuous_primitive (fun a' b' =>
      (integrable_betaPDFReal ha hb).intervalIntegrable (a := a') (b := b')) 0).tendsto 0
    have htn0 : Tendsto tn atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun n => ?_
      simp only [Function.comp_apply, tn]
      push_cast
      ring
    have := hc.comp htn0
    simp only [intervalIntegral.integral_same] at this
    exact this
  -- conclusion
  have hlimH : Tendsto (fun n => G (tn n) - B (tn n)) atTop (𝓝 0) := by
    have := hP0.sub hB0
    simp only [sub_zero] at this
    refine this.congr fun n => ?_
    rw [← hcn n, hGP]
  have htn0 : ∀ᶠ n in atTop, tn n ≤ t := by
    have : Tendsto tn atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun n => ?_
      simp only [Function.comp_apply, tn]
      push_cast
      ring
    exact this.eventually (ge_mem_nhds h0)
  have hev : ∀ᶠ n in atTop, G (tn n) - B (tn n) = G t - B t := htn0.mono fun n hn =>
    (hconst (tn n) t (htn n) ⟨h0, h1⟩ hn).symm
  have hlim2 : Tendsto (fun n => G (tn n) - B (tn n)) atTop (𝓝 (G t - B t)) :=
    tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  have := tendsto_nhds_unique hlimH hlim2
  rw [hGP]
  linarith

/-- **The Beta law from two gamma laws**: for independent `X ~ Γ(a, r)` and `Y ~ Γ(b, r)`,
`X/(X + Y) ~ Beta(a, b)`. -/
theorem map_div_add_prod_gammaMeasure {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ((gammaMeasure a r).prod (gammaMeasure b r)).map (fun q : ℝ × ℝ => q.1 / (q.1 + q.2)) =
      betaMeasure a b := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have := isProbabilityMeasure_gammaMeasure hb hr
  have := isProbabilityMeasureBeta ha hb
  set P := (gammaMeasure a r).prod (gammaMeasure b r)
  have hm : Measurable fun q : ℝ × ℝ => q.1 / (q.1 + q.2) := by fun_prop
  have hpos : ∀ᵐ q ∂P, 0 < q.1 ∧ 0 < q.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_pos_gammaMeasure a r)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_pos_gammaMeasure b r))
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
  rcases le_or_gt t 0 with ht0 | ht0
  · -- `t ≤ 0`: both vanish
    have h1 : P.real ((fun q : ℝ × ℝ => q.1 / (q.1 + q.2)) ⁻¹' Iic t) = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
      left
      refine measure_mono_null (fun q hq => ?_) (ae_iff.1 hpos)
      simp only [mem_preimage, mem_Iic] at hq
      simp only [mem_ofPred_eq, not_and_or, not_lt]
      by_contra hc
      simp only [not_or, not_le] at hc
      have : 0 < q.1 / (q.1 + q.2) := div_pos hc.1 (add_pos hc.1 hc.2)
      linarith
    have h2 : (betaMeasure a b).real (Iic t) = 0 := by
      rw [measureReal_def, betaMeasure, withDensity_apply _ measurableSet_Iic,
        setLIntegral_eq_zero measurableSet_Iic fun x (hx : x ≤ t) =>
          betaPDF_eq_zero_of_nonpos (hx.trans ht0)]
      simp
    rw [h1, h2]
  rcases lt_or_ge t 1 with ht1 | ht1
  · -- `0 < t < 1`
    have hset : (fun q : ℝ × ℝ => q.1 / (q.1 + q.2)) ⁻¹' Iic t =ᵐ[P]
        {q : ℝ × ℝ | q.1 ≤ t / (1 - t) * q.2} := Filter.eventuallyEqSet_iff.2 (hpos.mono
      fun q hq => by
        simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
        have hs : 0 < q.1 + q.2 := add_pos hq.1 hq.2
        rw [div_le_iff₀ hs, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        constructor <;> intro h <;> nlinarith)
    rw [measureReal_congr hset, measureReal_prod_gammaMeasure_le_mul ha hb hr ht0 ht1,
      measureReal_def, betaMeasure, withDensity_apply _ measurableSet_Iic]
    simp only [betaPDF]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_betaPDFReal ha hb).integrableOn
      (ae_of_all _ fun x => ?_)]
    · rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ => ?_)]
      · have hsplit := intervalIntegral.integral_Iic_sub_Iic (f := betaPDFReal a b)
          (integrable_betaPDFReal ha hb).integrableOn (integrable_betaPDFReal ha hb).integrableOn
          (a := 0) (b := t)
        have h0 : ∫ x in Iic 0, betaPDFReal a b x = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun x (hx : x ≤ 0) => by
            simp [betaPDFReal, not_lt.2 hx]
        linarith
      · by_cases hx : 0 < x ∧ x < 1
        · exact (betaPDFReal_pos hx.1 hx.2 ha hb).le
        · simp [betaPDFReal, hx]
    · by_cases hx : 0 < x ∧ x < 1
      · exact (betaPDFReal_pos hx.1 hx.2 ha hb).le
      · simp [betaPDFReal, hx]
  · -- `t ≥ 1`: both are `1`
    have h1 : P.real ((fun q : ℝ × ℝ => q.1 / (q.1 + q.2)) ⁻¹' Iic t) = 1 := by
      rw [measureReal_congr (Filter.eventuallyEqSet_iff.2 (hpos.mono fun q hq =>
        show q ∈ (fun q : ℝ × ℝ => q.1 / (q.1 + q.2)) ⁻¹' Iic t ↔ q ∈ univ by
          simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
          rw [div_le_iff₀ (add_pos hq.1 hq.2)]
          nlinarith [hq.1, hq.2])), probReal_univ]
    have h2 : (betaMeasure a b).real (Iic t) = 1 := by
      rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, measureReal_def, betaMeasure,
        withDensity_apply _ measurableSet_Ioi,
        setLIntegral_eq_zero measurableSet_Ioi fun x (hx : t < x) =>
          betaPDF_eq_zero_of_one_le (ht1.trans hx.le)]
      simp
    rw [h1, h2]

/-- The Fourier transform of `e^{−|x|}` is `2/(1 + 4π² w²)`. -/
theorem fourier_exp_neg_abs (w : ℝ) :
    𝓕 (fun x : ℝ => ((rexp (-|x|) : ℝ) : ℂ)) w = 2 / (1 + 4 * π ^ 2 * w ^ 2) := by
  rw [fourier_real_eq_integral_exp_smul]
  set a₁ : ℂ := -1 - 2 * π * w * Complex.I
  set a₂ : ℂ := 1 - 2 * π * w * Complex.I
  have h1 : ∀ v ∈ Ioi (0 : ℝ), Complex.exp (↑(-2 * π * v * w) * Complex.I) • ((rexp (-|v|) : ℝ) : ℂ)
      = Complex.exp (a₁ * v) := fun v (hv : 0 < v) => by
    rw [abs_of_pos hv, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h2 : ∀ v ∈ Iic (0 : ℝ), Complex.exp (↑(-2 * π * v * w) * Complex.I) • ((rexp (-|v|) : ℝ) : ℂ)
      = Complex.exp (a₂ * v) := fun v (hv : v ≤ 0) => by
    rw [abs_of_nonpos hv, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have ha₁ : a₁.re < 0 := by simp [a₁]
  have ha₂ : 0 < a₂.re := by simp [a₂]
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0)
      ((integrableOn_exp_mul_complex_Iic ha₂ 0).congr_fun (fun v hv => (h2 v hv).symm)
        measurableSet_Iic)
      ((integrableOn_exp_mul_complex_Ioi ha₁ 0).congr_fun (fun v hv => (h1 v hv).symm)
        measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Iic h2, setIntegral_congr_fun measurableSet_Ioi h1,
    integral_exp_mul_complex_Iic ha₂, integral_exp_mul_complex_Ioi ha₁]
  have n1 : a₁ ≠ 0 := fun h => by simp [h] at ha₁
  have n2 : a₂ ≠ 0 := fun h => by simp [h] at ha₂
  have n3 : (1 + 4 * π ^ 2 * w ^ 2 : ℂ) ≠ 0 := by
    norm_cast; positivity
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  simp only [a₁, a₂]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `e^{−|x|}` is integrable. -/
theorem integrable_exp_neg_abs : Integrable (fun x : ℝ => ((rexp (-|x|) : ℝ) : ℂ)) := by
  have h1 : IntegrableOn (fun x : ℝ => ((rexp (-|x|) : ℝ) : ℂ)) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic (a := 1) (by simp) 0).congr_fun (fun v (hv : v ≤ 0) => by
      simp [abs_of_nonpos hv, Complex.ofReal_exp]) measurableSet_Iic
  have h2 : IntegrableOn (fun x : ℝ => ((rexp (-|x|) : ℝ) : ℂ)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (a := -1) (by simp) 0).congr_fun (fun v (hv : 0 < v) => by
      rw [abs_of_pos hv, Complex.ofReal_exp]; push_cast; ring_nf) measurableSet_Ioi
  have := h1.union h2
  rwa [Iic_union_Ioi, integrableOn_univ] at this

/-- **The characteristic function of the standard Cauchy law** in integral form:
`∫ e^{isu}/(π(1 + u²)) du = e^{−|s|}`, by Fourier inversion of `e^{−|x|}`. -/
theorem integral_cauchyPDFReal_mul_exp (s : ℝ) :
    ∫ u : ℝ, ((π⁻¹ * (u ^ 2 + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (s * u * Complex.I) = rexp (-|s|) := by
  have hF : Integrable (𝓕 (fun x : ℝ => ((rexp (-|x|) : ℝ) : ℂ))) := by
    rw [funext fourier_exp_neg_abs]
    have h := (integrable_inv_one_add_sq.comp_mul_left' (two_pi_pos.ne')).const_mul 2
    refine (h.ofReal (𝕜 := ℂ)).congr (ae_of_all _ fun w => ?_)
    change ((2 * (1 + (2 * π * w) ^ 2)⁻¹ : ℝ) : ℂ) = _
    push_cast
    ring
  have hc : Continuous (fun x : ℝ => ((rexp (-|x|) : ℝ) : ℂ)) := by fun_prop
  have h := integrable_exp_neg_abs.fourierInv_fourier_eq hF hc.continuousAt (v := s)
  rw [fourierInv_eq', funext fourier_exp_neg_abs] at h
  rw [← h]
  have hpi : (0 : ℝ) < 2 * π := two_pi_pos
  have e := Measure.integral_comp_mul_left (fun u : ℝ =>
    ((π⁻¹ * (u ^ 2 + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (s * u * Complex.I)) (2 * π)
  rw [abs_of_pos (inv_pos.2 hpi)] at e
  rw [show (∫ u : ℝ, ((π⁻¹ * (u ^ 2 + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (s * u * Complex.I))
      = (2 * π) • ∫ x : ℝ, ((π⁻¹ * ((2 * π * x) ^ 2 + 1)⁻¹ : ℝ) : ℂ)
          * Complex.exp (s * ↑(2 * π * x) * Complex.I) by
    rw [e, smul_smul, mul_inv_cancel₀ hpi.ne', one_smul], ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.real_smul]
  have hp := Real.pi_pos.ne'
  have n3 : (1 + 4 * π ^ 2 * w ^ 2 : ℂ) ≠ 0 := by norm_cast; positivity
  have n4 : ((2 * π * w) ^ 2 + 1 : ℂ) ≠ 0 := by norm_cast; positivity
  push_cast
  field_simp
  ring_nf

/-- **The characteristic function of the Cauchy laws**: `E e^{itX} = e^{itx₀ − σ|t|}` for
`X ~ C(x₀, σ)`, by the substitution `x = x₀ + σu`. -/
theorem charFun_cauchyMeasure (x₀ : ℝ) (σ : ℝ≥0) (t : ℝ) :
    charFun (cauchyMeasure x₀ σ) t = Complex.exp (t * x₀ * Complex.I - σ * |t|) := by
  by_cases hσ : σ = 0
  · subst hσ
    simp only [cauchyMeasure_zero_scale, charFun_dirac, RCLike.inner_apply, conj_trivial,
      NNReal.coe_zero]
    push_cast; ring_nf
  have hσ' : (0 : ℝ) < σ := lt_of_le_of_ne σ.2 (Ne.symm (by exact_mod_cast hσ))
  rw [charFun_apply_real, cauchyMeasure_of_scale_ne_zero _ hσ,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF x₀ σ)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos x₀ hσ _).le, Complex.real_smul]
  set F : ℝ → ℂ := fun x => ((cauchyPDFReal x₀ σ x : ℝ) : ℂ) * Complex.exp (t * x * Complex.I)
  change ∫ x, F x = _
  have e1 := Measure.integral_comp_mul_left (fun y => F (x₀ + y)) (σ : ℝ)
  rw [abs_of_pos (inv_pos.2 hσ'), integral_add_left_eq_self] at e1
  have e2 : ∫ x, F x = ((σ : ℝ) : ℂ) * ∫ u, F (x₀ + σ * u) := by
    rw [e1, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hσ'.ne',
      Complex.ofReal_one, one_mul]
  rw [e2, ← integral_const_mul]
  have key := integral_cauchyPDFReal_mul_exp (t * σ)
  rw [show (∫ u, ((σ : ℝ) : ℂ) * F (x₀ + σ * u)) = ∫ u : ℝ, Complex.exp (t * x₀ * Complex.I) *
      (((π⁻¹ * (u ^ 2 + 1)⁻¹ : ℝ) : ℂ) * Complex.exp (↑(t * σ) * u * Complex.I)) from
    integral_congr_ae (ae_of_all _ fun u => ?_), integral_const_mul, key, Complex.ofReal_exp,
    ← Complex.exp_add, abs_mul, abs_of_pos hσ']
  · congr 1; push_cast; ring
  simp only [F, cauchyPDFReal_def]
  have hp := Real.pi_pos.ne'
  have n1 : ((σ : ℝ) * u) ^ 2 + (σ : ℝ) ^ 2 ≠ 0 := by positivity
  have n2 : u ^ 2 + 1 ≠ 0 := by positivity
  rw [show x₀ + σ * u - x₀ = σ * u by ring]
  push_cast
  rw [show Complex.exp (t * (x₀ + σ * u) * Complex.I) = Complex.exp (t * x₀ * Complex.I) *
    Complex.exp (t * σ * u * Complex.I) by rw [← Complex.exp_add]; ring_nf]
  have n1' : ((σ : ℂ) * u) ^ 2 + (σ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast n1
  have n2' : (u : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast n2
  have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ'.ne'
  field_simp

/-- **The Cauchy laws are stable**: `C(x₀, σ) ∗ C(x₁, δ) = C(x₀ + x₁, σ + δ)`. -/
theorem cauchyMeasure_conv_cauchyMeasure (x₀ x₁ : ℝ) (σ δ : ℝ≥0) :
    cauchyMeasure x₀ σ ∗ cauchyMeasure x₁ δ = cauchyMeasure (x₀ + x₁) (σ + δ) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_conv, charFun_cauchyMeasure, charFun_cauchyMeasure,
    charFun_cauchyMeasure, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- The scaling of the Cauchy laws: `c X ~ C(c x₀, |c| σ)` for `X ~ C(x₀, σ)`. -/
theorem map_const_mul_cauchyMeasure (c x₀ : ℝ) (σ : ℝ≥0) :
    (cauchyMeasure x₀ σ).map (c * ·) = cauchyMeasure (c * x₀) (Real.nnabs c * σ) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_mul, charFun_cauchyMeasure, charFun_cauchyMeasure]
  congr 1; simp only [NNReal.coe_mul, Real.coe_nnabs, abs_mul]; push_cast; ring

/-- **The mean of `n` independent `C(x₀, σ)` variables is `C(x₀, σ)`**: the law of large numbers
fails for the Cauchy laws. -/
theorem map_div_iterate_conv_cauchyMeasure (x₀ : ℝ) (σ : ℝ≥0) (n : ℕ) :
    ((fun μ => μ ∗ cauchyMeasure x₀ σ)^[n] (cauchyMeasure x₀ σ)).map ((((n : ℝ) + 1)⁻¹) * ·)
      = cauchyMeasure x₀ σ := by
  have h : ∀ k : ℕ, (fun μ => μ ∗ cauchyMeasure x₀ σ)^[k] (cauchyMeasure x₀ σ)
      = cauchyMeasure (((k : ℝ) + 1) * x₀) (((k : ℝ≥0) + 1) * σ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, cauchyMeasure_conv_cauchyMeasure]
      congr 1 <;> push_cast <;> ring
  rw [h, map_const_mul_cauchyMeasure]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  congr 1
  · field_simp
  · rw [← NNReal.coe_inj]
    simp only [NNReal.coe_mul, Real.coe_nnabs, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    rw [abs_of_pos (by positivity)]
    field_simp

/-- **Rényi's theorem on geometric sums of exponentials**: the mixture
`∑ₙ p(1 − p)ⁿ Γ(n + 1, r)` is `Exp(pr)`, `0 < p ≤ 1`; so the sum of a geometric number `N ≥ 1`
of independent `Exp(r)` variables is `Exp(pr)`. -/
theorem sum_smul_gammaMeasure_eq_expMeasure {p r : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r) :
    Measure.sum (fun n : ℕ => ENNReal.ofReal (p * (1 - p) ^ n) • gammaMeasure ((n : ℝ) + 1) r)
      = expMeasure (p * r) := by
  have h1p : 0 ≤ 1 - p := by linarith
  have hmeas : ∀ n : ℕ, Measurable (gammaPDF ((n : ℝ) + 1) r) := fun n =>
    (measurable_gammaPDFReal _ _).ennreal_ofReal
  simp_rw [gammaMeasure, ← withDensity_smul _ (hmeas _)]
  rw [← withDensity_tsum (fun n => (hmeas n).const_smul _), expMeasure, gammaMeasure]
  congr 1
  funext x
  rw [ENNReal.tsum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases lt_or_ge x 0 with hx | hx
  · simp [gammaPDF_of_neg hx]
  have hfun : ∀ n : ℕ, p * (1 - p) ^ n * (r ^ ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + 1) *
      x ^ ((n : ℝ) + 1 - 1) * rexp (-(r * x)))
      = (p * r * rexp (-(r * x))) * (((1 - p) * r * x) ^ n / n !) := by
    intro n
    rw [show (n : ℝ) + 1 - 1 = (n : ℕ) by ring, Real.rpow_natCast, ← Nat.cast_succ, Real.rpow_natCast,
      Nat.cast_succ, Real.Gamma_nat_eq_factorial, pow_succ, mul_pow, mul_pow]
    ring
  have hs := NormedSpace.expSeries_div_hasSum_exp ((1 - p) * r * x)
  rw [← Real.exp_eq_exp_ℝ] at hs
  have hs' := hs.mul_left (p * r * rexp (-(r * x)))
  simp_rw [gammaPDF_of_nonneg hx, ← ENNReal.ofReal_mul (mul_nonneg hp0.le (pow_nonneg h1p _)), hfun]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
      have := pow_nonneg (mul_nonneg (mul_nonneg h1p hr.le) hx) n
      positivity) hs'.summable, hs'.tsum_eq]
  congr 1
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The same as a geometric sum: `∑ₙ p(1 − p)ⁿ Exp(r)^{∗(n+1)} = Exp(pr)`. -/
theorem sum_smul_iterate_conv_expMeasure {p r : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r) :
    Measure.sum (fun n : ℕ => ENNReal.ofReal (p * (1 - p) ^ n) •
      (fun μ => μ ∗ expMeasure r)^[n] (expMeasure r)) = expMeasure (p * r) := by
  simp_rw [iterate_conv_expMeasure hr]
  exact sum_smul_gammaMeasure_eq_expMeasure hp0 hp1 hr

/-- **The exponential law by inversion of its distribution function**: `−log U / r ~ Exp(r)` for
`U` uniform on `(0, 1)`, as `−log u / r ≤ t` iff `u ≥ e^{−rt}`. -/
theorem map_neg_log_uniform_eq_expMeasure {r : ℝ} (hr : 0 < r) :
    ((volume : Measure ℝ).restrict (Ioo 0 1)).map (fun u => -Real.log u / r) = expMeasure r := by
  have hμ : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo 0 1)) := ⟨by simp⟩
  have := isProbabilityMeasure_expMeasure hr
  have hm : Measurable (fun u : ℝ => -Real.log u / r) := by fun_prop
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [cdf_expMeasure_eq hr, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
  have e : (fun u : ℝ => -Real.log u / r) ⁻¹' Iic t ∩ Ioo 0 1 = Ico (rexp (-(r * t))) 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ico]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h3⟩
      rw [← Real.le_log_iff_exp_le h2]
      rw [div_le_iff₀ hr] at h1
      linarith
    · rintro ⟨h1, h2⟩
      have h0 : 0 < u := (Real.exp_pos _).trans_le h1
      refine ⟨?_, h0, h2⟩
      rw [div_le_iff₀ hr]
      have := (Real.le_log_iff_exp_le h0).2 h1
      linarith
  rw [measureReal_def, Measure.restrict_apply (hm measurableSet_Iic), e, Real.volume_Ico]
  split_ifs with ht
  · rw [ENNReal.toReal_ofReal]
    have : rexp (-(r * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    linarith
  · rw [ENNReal.ofReal_of_nonpos, ENNReal.toReal_zero]
    have : 1 ≤ rexp (-(r * t)) := Real.one_le_exp_iff.2 (by nlinarith)
    linarith

/-- **The characteristic function of the exponential law**: `E e^{itX} = r/(r − it)` for
`X ~ Exp(r)`. -/
theorem charFun_expMeasure {r : ℝ} (hr : 0 < r) (t : ℝ) :
    charFun (expMeasure r) t = r / (r - t * Complex.I) := by
  rw [charFun_apply_real, expMeasure, gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul (f := gammaPDF 1 r)
      (measurable_gammaPDFReal 1 r).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos hr _)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0) (fun x hx => by
    simp only [mem_Ici, not_le] at hx
    simp [gammaPDFReal, not_le.2 hx]), integral_Ici_eq_integral_Ioi]
  have ha : (-r + t * Complex.I).re < 0 := by simp [hr]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ => (r : ℂ) *
      Complex.exp ((-r + t * Complex.I) * x)) (fun x (hx : 0 < x) => by
    simp only [gammaPDFReal, hx.le, ↓reduceIte, Real.rpow_one, Real.Gamma_one, div_one, sub_self,
      Real.rpow_zero, mul_one, Complex.real_smul]
    push_cast
    rw [mul_right_comm, mul_assoc, ← Complex.exp_add]
    ring_nf), integral_const_mul, integral_exp_mul_complex_Ioi ha]
  have hne : (r : ℂ) - t * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne' : -(r : ℂ) + t * Complex.I ≠ 0 := by
    intro h; apply hne; linear_combination -h
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring

/-- The characteristic function of the Erlang law `Γ(n + 1, r)`: `(r/(r − it))ⁿ⁺¹`. -/
theorem charFun_gammaMeasure_nat {r : ℝ} (hr : 0 < r) (n : ℕ) (t : ℝ) :
    charFun (gammaMeasure ((n : ℝ) + 1) r) t = (r / (r - t * Complex.I)) ^ (n + 1) := by
  induction n with
  | zero => simpa [expMeasure] using charFun_expMeasure hr t
  | succ n ih =>
    have h := iterate_conv_expMeasure hr (n + 1)
    rw [Function.iterate_succ_apply', iterate_conv_expMeasure hr n] at h
    have := isProbabilityMeasure_gammaMeasure (a := (n : ℝ) + 1) (by positivity) hr
    have := isProbabilityMeasure_expMeasure hr
    rw [← h, charFun_conv, ih, charFun_expMeasure hr]
    ring

/-- **The characteristic function of the Laplace law**: for independent `X, Y ~ Exp(r)`,
`E e^{it(X − Y)} = r²/(r² + t²)`. -/
theorem charFun_map_sub_prod_expMeasure {r : ℝ} (hr : 0 < r) (t : ℝ) :
    charFun (((expMeasure r).prod (expMeasure r)).map (fun q : ℝ × ℝ => q.1 - q.2)) t =
      r ^ 2 / (r ^ 2 + t ^ 2) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [show (fun q : ℝ × ℝ => q.1 - q.2) = fun q => 1 * q.1 + -1 * q.2 by ext; ring,
    charFun_map_prod_add, charFun_expMeasure hr, charFun_expMeasure hr]
  have h1 : (r : ℂ) - ↑(1 * t) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (r : ℂ) - ↑(-1 * t) * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : (r : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by norm_cast; positivity
  field_simp
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring_nf
  field_simp
  ring

/-- The Beta density integrates to one. -/
theorem integral_betaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, betaPDFReal a b x = 1 := by
  have h := lintegral_betaPDF_eq_one ha hb
  rw [← ENNReal.toReal_eq_one_iff] at h
  rw [← h, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => ?_)
    (measurable_betaPDFReal a b).aestronglyMeasurable]
  · rfl
  · unfold betaPDFReal
    split_ifs with hx
    · exact (betaPDFReal_pos hx.1 hx.2 ha hb).le.trans_eq (by rw [betaPDFReal, ite_eq_left hx])
    · rfl

/-- **The moments of the Beta laws**: `∫ xᵖ dBeta(a, b) = B(a + p, b)/B(a, b)`, `p > −a`. -/
theorem integral_rpow_betaMeasure {a b p : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < a + p) :
    ∫ x, x ^ p ∂(betaMeasure a b) = beta (a + p) b / beta a b := by
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul (f := betaPDF a b)
      (measurable_betaPDFReal a b).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hB := beta_pos ha hb
  have hB' := beta_pos hp hb
  rw [show (fun x => (betaPDF a b x).toReal • x ^ p) =
      fun x => beta (a + p) b / beta a b * betaPDFReal (a + p) b x from funext fun x => ?_,
    integral_const_mul, integral_betaPDFReal hp hb, mul_one]
  rw [betaPDF, betaPDFReal, betaPDFReal, smul_eq_mul]
  split_ifs with hx
  · rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (one_div_nonneg.2 hB.le)
      (Real.rpow_nonneg hx.1.le _)) (Real.rpow_nonneg (by linarith [hx.2]) _)),
      show a + p - 1 = (a - 1) + p by ring, Real.rpow_add hx.1]
    field_simp
  · simp

/-- The mean and the variance of the Beta laws: `E X = a/(a + b)` and
`Var X = ab/((a + b)² (a + b + 1))` for `X ~ Beta(a, b)`. -/
theorem integral_id_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x, x ∂(betaMeasure a b) = a / (a + b) ∧
      ∫ x, x ^ 2 ∂(betaMeasure a b) - (∫ x, x ∂(betaMeasure a b)) ^ 2 =
        a * b / ((a + b) ^ 2 * (a + b + 1)) := by
  have h1 := integral_rpow_betaMeasure ha hb (p := 1) (by linarith)
  have h2 := integral_rpow_betaMeasure ha hb (p := 2) (by linarith)
  simp only [Real.rpow_one] at h1
  rw [show (fun x : ℝ => x ^ (2 : ℝ)) = fun x => x ^ 2 from funext fun x => by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]] at h2
  have hG : ∀ c : ℝ, 0 < c → Real.Gamma (c + 1) = c * Real.Gamma c := fun c hc =>
    Real.Gamma_add_one hc.ne'
  have hGa := Real.Gamma_pos_of_pos ha
  have hGb := Real.Gamma_pos_of_pos hb
  have hGab := Real.Gamma_pos_of_pos (add_pos ha hb)
  have e1 : beta (a + 1) b / beta a b = a / (a + b) := by
    unfold beta
    rw [hG a ha, show a + 1 + b = (a + b) + 1 by ring, hG (a + b) (by linarith)]
    field_simp
  have e2 : beta (a + 2) b / beta a b = a * (a + 1) / ((a + b) * (a + b + 1)) := by
    unfold beta
    rw [show a + 2 = (a + 1) + 1 by ring, hG (a + 1) (by linarith), hG a ha,
      show a + 1 + 1 + b = ((a + b) + 1) + 1 by ring, hG ((a + b) + 1) (by linarith),
      hG (a + b) (by linarith)]
    field_simp
  rw [h1, h2, e1, e2]
  refine ⟨rfl, ?_⟩
  field_simp
  ring

/-- The Pareto density is integrable. -/
theorem integrable_paretoPDFReal {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    Integrable (paretoPDFReal t r) :=
  ⟨(measurable_paretoPDFReal t r).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (paretoPDFReal_nonneg ht.le hr.le))).2 (by
      change ∫⁻ x, paretoPDF t r x < ⊤
      rw [lintegral_paretoPDF_eq_one ht hr]
      exact ENNReal.one_lt_top)⟩

/-- **The distribution function of the Pareto law**: `P(X ≤ x) = 1 − (t/x)^r` for `x ≥ t`. -/
theorem cdf_paretoMeasure {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (x : ℝ) :
    cdf (paretoMeasure t r) x = if t ≤ x then 1 - (t / x) ^ r else 0 := by
  rw [cdf_paretoMeasure_eq_integral ht hr]
  have hI := integrable_paretoPDFReal ht hr
  split_ifs with hx
  · have h0 : ∫ y in Iic t, paretoPDFReal t r y = 0 := by
      rw [integral_Iic_eq_integral_Iio]
      exact setIntegral_eq_zero_of_forall_eq_zero fun y (hy : y < t) => by
        simp [paretoPDFReal, not_le.2 hy]
    have e := intervalIntegral.integral_Iic_sub_Iic hI.integrableOn hI.integrableOn (a := t) (b := x)
    rw [h0, sub_zero] at e
    rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => -(t ^ r * y ^ (-r)))
      (fun y hy => ?_) (hI.intervalIntegrable)]
    · have hx0 : 0 < x := ht.trans_le hx
      rw [Real.rpow_neg ht.le, Real.rpow_neg hx0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos ht r).ne',
        Real.div_rpow ht.le hx0.le]
      ring
    · rw [uIcc_of_le hx] at hy
      have hy0 : 0 < y := ht.trans_le hy.1
      have hd := ((Real.hasDerivAt_rpow_const (p := -r) (Or.inl hy0.ne')).const_mul (t ^ r)).neg
      convert hd using 1
      simp only [paretoPDFReal, hy.1, ↓reduceIte]
      rw [show -r - 1 = -(r + 1) by ring]
      ring
  · exact setIntegral_eq_zero_of_forall_eq_zero fun y (hy : y ≤ x) => by
      simp [paretoPDFReal, not_le.2 (hy.trans_lt (not_le.1 hx))]

/-- **The exponential of an exponential variable is Pareto**: `t e^X ~ Pareto(t, r)` for
`X ~ Exp(r)`, `t > 0`. -/
theorem map_mul_exp_expMeasure {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    (expMeasure r).map (fun x => t * rexp x) = paretoMeasure t r := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_paretoMeasure ht hr
  have hm : Measurable (fun x : ℝ => t * rexp x) := by fun_prop
  refine Measure.eq_of_cdf _ _ ?_
  ext y
  rw [cdf_paretoMeasure ht hr, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
  rcases le_or_gt y 0 with hy | hy
  · have e : (fun x : ℝ => t * rexp x) ⁻¹' Iic y = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hy.trans_lt (by positivity)
    rw [e, measureReal_empty]
    simp only [not_le.2 (hy.trans_lt ht), ↓reduceIte]
  · have e : (fun x : ℝ => t * rexp x) ⁻¹' Iic y = Iic (Real.log (y / t)) := by
      ext x
      simp only [mem_preimage, mem_Iic]
      rw [Real.le_log_iff_exp_le (div_pos hy ht), le_div_iff₀ ht, mul_comm]
    rw [e, ← cdf_eq_real, cdf_expMeasure_eq hr]
    have hl : 0 ≤ Real.log (y / t) ↔ t ≤ y := by
      rw [Real.log_nonneg_iff (div_pos hy ht), one_le_div ht]
    by_cases hty : t ≤ y
    · simp only [hl.2 hty, hty, ↓reduceIte]
      rw [Real.rpow_def_of_pos (div_pos ht hy),
        show Real.log (t / y) = -Real.log (y / t) by rw [← Real.log_inv, inv_div]]
      congr 2
      ring
    · have : ¬ 0 ≤ Real.log (y / t) := fun h => hty (hl.1 h)
      simp only [this, hty, ↓reduceIte]

/-- The distribution function of `Beta(a, 1)`: `P(X ≤ t) = tᵃ` for `0 ≤ t ≤ 1`. -/
theorem measureReal_betaMeasure_one_Iic {a : ℝ} (ha : 0 < a) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (betaMeasure a 1).real (Iic t) = t ^ a := by
  have hI := integrable_betaPDFReal ha one_pos
  have hnn : ∀ x, 0 ≤ betaPDFReal a 1 x := fun x => by
    unfold betaPDFReal
    split_ifs with hx
    · exact (betaPDFReal_pos hx.1 hx.2 ha one_pos).le.trans_eq (by rw [betaPDFReal, ite_eq_left hx])
    · rfl
  rw [measureReal_def, betaMeasure, withDensity_apply _ measurableSet_Iic]
  change (∫⁻ x in Iic t, ENNReal.ofReal (betaPDFReal a 1 x)).toReal = _
  rw [← ofReal_integral_eq_lintegral_ofReal hI.integrableOn (ae_of_all _ fun x => hnn x),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ => hnn x)]
  have h0 : ∫ x in Iic 0, betaPDFReal a 1 x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x (hx : x ≤ 0) => by
      simp [betaPDFReal, not_lt.2 hx]
  have e := intervalIntegral.integral_Iic_sub_Iic hI.integrableOn hI.integrableOn (a := 0) (b := t)
  rw [h0, sub_zero] at e
  have hB : beta a 1 = a⁻¹ := by
    unfold beta
    rw [Real.Gamma_one, mul_one, Real.Gamma_add_one ha.ne']
    have := (Real.Gamma_pos_of_pos ha).ne'
    field_simp
  rw [e, intervalIntegral.integral_of_le ht0, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo (g := fun x => a * x ^ (a - 1)) (fun x hx => by
      simp only [betaPDFReal, hx.1, (hx.2.trans_le ht1), and_self, ↓reduceIte, hB, sub_self,
        Real.rpow_zero, mul_one, one_div, inv_inv]),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]
  field_simp

/-- **`U^{1/a} ~ Beta(a, 1)`** for `U` uniform on `(0, 1)`, `a > 0`. -/
theorem map_rpow_uniform_eq_betaMeasure {a : ℝ} (ha : 0 < a) :
    ((volume : Measure ℝ).restrict (Ioo 0 1)).map (fun u => u ^ a⁻¹) = betaMeasure a 1 := by
  have hμ : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioo 0 1)) := ⟨by simp⟩
  have := isProbabilityMeasureBeta ha one_pos
  have hm : Measurable (fun u : ℝ => u ^ a⁻¹) := by fun_prop
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic, measureReal_def,
    Measure.restrict_apply (hm measurableSet_Iic)]
  rcases lt_or_ge t 0 with ht | ht
  · have e : (fun u : ℝ => u ^ a⁻¹) ⁻¹' Iic t ∩ Ioo 0 1 = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false,
        not_and, not_lt]
      intro h hu
      exact absurd (h.trans_lt ht) (not_lt.2 (Real.rpow_nonneg hu.le _))
    have h0 := measureReal_betaMeasure_one_Iic ha le_rfl zero_le_one
    rw [Real.zero_rpow ha.ne'] at h0
    rw [e, measure_empty, ENNReal.toReal_zero]
    exact (le_antisymm (h0 ▸ measureReal_mono (μ := betaMeasure a 1) (Iic_subset_Iic.2 ht.le)) measureReal_nonneg).symm
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [measureReal_betaMeasure_one_Iic ha ht ht1]
    have e : (fun u : ℝ => u ^ a⁻¹) ⁻¹' Iic t ∩ Ioo 0 1 = Ioc 0 (t ^ a) ∩ Ioo 0 1 := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨h, h0, h1⟩
        exact ⟨⟨h0, (Real.rpow_inv_le_iff_of_pos h0.le ht ha).1 h⟩, h0, h1⟩
      · rintro ⟨⟨h0, h⟩, -, h1⟩
        exact ⟨(Real.rpow_inv_le_iff_of_pos h0.le ht ha).2 h, h0, h1⟩
    have hta : t ^ a ≤ 1 := Real.rpow_le_one ht ht1 ha.le
    rw [e]
    rcases hta.lt_or_eq with hlt | heq
    · have hs : Ioc 0 (t ^ a) ∩ Ioo 0 1 = Ioc 0 (t ^ a) :=
        inter_eq_left.2 fun u hu => ⟨hu.1, hu.2.trans_lt hlt⟩
      rw [hs, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (Real.rpow_nonneg ht _)]
    · rw [heq, inter_eq_right.2 Ioo_subset_Ioc_self, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal zero_le_one]
  · have e : (fun u : ℝ => u ^ a⁻¹) ⁻¹' Iic t ∩ Ioo 0 1 = Ioo 0 1 := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, and_iff_right_iff_imp]
      rintro ⟨h0, h1⟩
      exact (Real.rpow_le_one h0.le h1.le (inv_pos.2 ha).le).trans ht1.le
    have h1 := measureReal_betaMeasure_one_Iic ha zero_le_one le_rfl
    rw [Real.one_rpow] at h1
    rw [e, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one]
    exact (le_antisymm measureReal_le_one
      (h1.symm.le.trans (measureReal_mono (μ := betaMeasure a 1) (Iic_subset_Iic.2 ht1.le)))).symm

/-- **The reflection of the Beta laws**: `1 − X ~ Beta(b, a)` for `X ~ Beta(a, b)`. -/
theorem map_one_sub_betaMeasure (a b : ℝ) :
    (betaMeasure a b).map (fun x => 1 - x) = betaMeasure b a := by
  have hf : MeasurePreserving (fun x : ℝ => 1 - x) volume volume :=
    (volume : Measure ℝ).measurePreserving_sub_left 1
  have hm : Measurable (fun x : ℝ => 1 - x) := by fun_prop
  ext s hs
  rw [Measure.map_apply hm hs, betaMeasure, betaMeasure, withDensity_apply _ (hm hs),
    withDensity_apply _ hs, ← hf.setLIntegral_comp_preimage hs (f := betaPDF b a)
      (measurable_betaPDFReal b a).ennreal_ofReal]
  refine setLIntegral_congr_fun (hm hs) fun x _ => ?_
  simp only [betaPDF, betaPDFReal]
  have hB : beta b a = beta a b := by unfold beta; rw [mul_comm, add_comm]
  congr 1
  by_cases hx : 0 < x ∧ x < 1
  · have hx' : 0 < 1 - x ∧ 1 - x < 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [hx, hx', and_self, ↓reduceIte, sub_sub_cancel, hB]
    ring
  · have hx' : ¬ (0 < 1 - x ∧ 1 - x < 1) := fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩
    simp only [hx, hx', ↓reduceIte]

/-- `Beta(1, 1)` is the uniform law on `(0, 1)`. -/
theorem betaMeasure_one_one : betaMeasure 1 1 = (volume : Measure ℝ).restrict (Ioo 0 1) := by
  rw [betaMeasure, ← withDensity_one (μ := (volume : Measure ℝ).restrict (Ioo 0 1)),
    ← withDensity_indicator measurableSet_Ioo]
  congr 1
  funext x
  have hB : beta 1 1 = 1 := by
    unfold beta
    rw [show (1 : ℝ) + 1 = 1 + 1 by rfl, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    norm_num
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hx, betaPDF_of_pos_lt_one hx.1 hx.2, hB]
    simp
  · rw [indicator_of_notMem hx]
    have hx' : ¬ (0 < x ∧ x < 1) := hx
    simp only [betaPDF, betaPDFReal, hx', ↓reduceIte, ENNReal.ofReal_zero]

/-- The Laplace density `(r/2) e^{−r|x|}` is integrable. -/
theorem integrable_laplacePDF {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ => r / 2 * rexp (-(r * |x|))) := by
  have h := (integrable_exp_neg_abs.comp_mul_left' hr.ne').norm.const_mul (r / 2)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr,
    abs_exp]

/-- **The characteristic function of the Laplace density**:
`∫ e^{itx} (r/2) e^{−r|x|} dx = r²/(r² + t²)`, from the Fourier transform of `e^{−|x|}`. -/
theorem integral_laplacePDF_mul_exp {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∫ x : ℝ, ((r / 2 * rexp (-(r * |x|)) : ℝ) : ℂ) * Complex.exp (t * x * Complex.I) =
      r ^ 2 / (r ^ 2 + t ^ 2) := by
  have hF := fourier_exp_neg_abs (-(t / r) / (2 * π))
  rw [fourier_real_eq_integral_exp_smul] at hF
  have e := Measure.integral_comp_mul_left (fun y : ℝ =>
    ((r / 2 * rexp (-|y|) : ℝ) : ℂ) * Complex.exp ((t / r) * y * Complex.I)) r
  rw [abs_of_pos (inv_pos.2 hr)] at e
  have hp := Real.pi_pos.ne'
  have hr' := hr.ne'
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr'
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hp
  calc ∫ x : ℝ, ((r / 2 * rexp (-(r * |x|)) : ℝ) : ℂ) * Complex.exp (t * x * Complex.I)
      = ∫ x : ℝ, ((r / 2 * rexp (-|r * x|) : ℝ) : ℂ) *
          Complex.exp ((t / r) * ↑(r * x) * Complex.I) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only
        rw [abs_mul, abs_of_pos hr]
        congr 2
        push_cast
        field_simp
    _ = r⁻¹ • ∫ y : ℝ, ((r / 2 * rexp (-|y|) : ℝ) : ℂ) * Complex.exp ((t / r) * y * Complex.I) := e
    _ = r⁻¹ • ((r / 2 : ℂ) * ∫ v : ℝ, Complex.exp (↑(-2 * π * v * (-(t / r) / (2 * π))) *
          Complex.I) • ((rexp (-|v|) : ℝ) : ℂ)) := by
        congr 1
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        simp only [smul_eq_mul]
        rw [show ((-2 * π * v * (-(t / r) / (2 * π)) : ℝ) : ℂ) = t / r * v by
          push_cast; field_simp]
        push_cast
        ring
    _ = r ^ 2 / (r ^ 2 + t ^ 2) := by
        rw [hF, Complex.real_smul]
        have n1 : ((r : ℂ) ^ 2 + (t : ℂ) ^ 2) ≠ 0 := by norm_cast; positivity
        have n2 : (1 + 4 * (π : ℂ) ^ 2 * (↑(-(t / r) / (2 * π)) : ℂ) ^ 2) ≠ 0 := by
          norm_cast; positivity
        rw [show (1 + 4 * (π : ℂ) ^ 2 * (↑(-(t / r) / (2 * π)) : ℂ) ^ 2) =
          (r ^ 2 + t ^ 2) / r ^ 2 by push_cast; field_simp; ring]
        push_cast
        field_simp

/-- **The difference of two independent `Exp(r)` variables has the Laplace density**
`(r/2) e^{−r|x|}`. -/
theorem map_sub_prod_expMeasure_eq_withDensity {r : ℝ} (hr : 0 < r) :
    ((expMeasure r).prod (expMeasure r)).map (fun q : ℝ × ℝ => q.1 - q.2) =
      volume.withDensity (fun x => ENNReal.ofReal (r / 2 * rexp (-(r * |x|)))) := by
  have := isProbabilityMeasure_expMeasure hr
  have hI := integrable_laplacePDF hr
  have : IsFiniteMeasure (volume.withDensity
      (fun x : ℝ => ENNReal.ofReal (r / 2 * rexp (-(r * |x|))))) :=
    isFiniteMeasure_withDensity_ofReal hI.hasFiniteIntegral
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_sub_prod_expMeasure hr, charFun_apply_real,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ r / 2 * rexp (-(r * |_|))),
    Complex.real_smul]
  exact (integral_laplacePDF_mul_exp hr t).symm

/-- The translation of the Cauchy laws: `c + X ~ C(c + x₀, σ)` for `X ~ C(x₀, σ)`. -/
theorem map_const_add_cauchyMeasure (c x₀ : ℝ) (σ : ℝ≥0) :
    (cauchyMeasure x₀ σ).map (c + ·) = cauchyMeasure (c + x₀) σ := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_const_add, charFun_cauchyMeasure, charFun_cauchyMeasure, Real.inner_apply,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **The moments of the exponential law**: `E Xⁿ = n!/rⁿ` for `X ~ Exp(r)`. -/
theorem integral_pow_expMeasure {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∫ x, x ^ n ∂(expMeasure r) = n ! / r ^ n := by
  have h := integral_rpow_gammaMeasure one_pos hr (p := n) (by linarith [n.cast_nonneg (α := ℝ)])
  have e : ∀ᵐ x ∂(expMeasure r), x ^ (n : ℝ) = x ^ n :=
    ae_of_all _ fun x => Real.rpow_natCast x n
  rw [← integral_congr_ae e]
  unfold expMeasure
  rw [h, Real.rpow_natCast, Real.Gamma_one, one_mul, add_comm, Real.Gamma_nat_eq_factorial]

/-- **The mean of the Pareto law**: `E X = rt/(r − 1)` for `X ~ Pareto(t, r)`, `r > 1`, through
`X = t e^Y` with `Y ~ Exp(r)` and `E e^Y = r/(r − 1)`. -/
theorem integral_id_paretoMeasure {t r : ℝ} (ht : 0 < t) (hr : 1 < r) :
    ∫ x, x ∂(paretoMeasure t r) = r * t / (r - 1) := by
  have hr0 : 0 < r := by linarith
  rw [← map_mul_exp_expMeasure ht hr0, integral_map (by fun_prop) (by fun_prop),
    integral_const_mul]
  have h := integral_exp_mul_gammaMeasure one_pos hr0 (s := 1) hr
  simp only [one_mul] at h
  unfold expMeasure
  rw [h, Real.rpow_neg_one, show 1 - 1 / r = (r - 1) / r by field_simp]
  have : r - 1 ≠ 0 := by linarith
  field_simp

/-- The uniform law on `(0, 1)` has mean `1/2` and variance `1/12`, as `Beta(1, 1)`. -/
theorem integral_id_uniform :
    ∫ x in Ioo (0 : ℝ) 1, x = 1 / 2 ∧
      (∫ x in Ioo (0 : ℝ) 1, x ^ 2) - (∫ x in Ioo (0 : ℝ) 1, x) ^ 2 = 1 / 12 := by
  have h := integral_id_betaMeasure (a := 1) (b := 1) one_pos one_pos
  rw [betaMeasure_one_one] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩

/-- The mean and the variance of the Laplace law: `E(X − Y) = 0` and `E(X − Y)² = 2/r²` for
independent `X, Y ~ Exp(r)`. -/
theorem integral_sub_prod_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ q, (q.1 - q.2) ∂((expMeasure r).prod (expMeasure r)) = 0 ∧
      ∫ q, (q.1 - q.2) ^ 2 ∂((expMeasure r).prod (expMeasure r)) = 2 / r ^ 2 := by
  have := isProbabilityMeasure_expMeasure hr
  obtain ⟨m1, v1⟩ := integral_id_expMeasure hr
  set μ := expMeasure r
  have hp : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ := fun n => by
    have h := integrable_rpow_gammaMeasure one_pos hr (p := n)
      (by linarith [n.cast_nonneg (α := ℝ)])
    simp only [Real.rpow_natCast] at h
    exact h
  have h1 : Integrable (fun x : ℝ => x) μ := by simpa using hp 1
  have hc : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const 1
  have m2 : ∫ x, x ^ 2 ∂μ = 2 / r ^ 2 := by
    have := v1; rw [m1] at this; linear_combination this
  have i1 : Integrable (fun q : ℝ × ℝ => q.1) (μ.prod μ) := by simpa using h1.mul_prod hc
  have i2 : Integrable (fun q : ℝ × ℝ => q.2) (μ.prod μ) := by simpa using hc.mul_prod h1
  have i11 : Integrable (fun q : ℝ × ℝ => q.1 ^ 2) (μ.prod μ) := by
    simpa using (hp 2).mul_prod hc
  have i22 : Integrable (fun q : ℝ × ℝ => q.2 ^ 2) (μ.prod μ) := by
    simpa using hc.mul_prod (hp 2)
  have i12 : Integrable (fun q : ℝ × ℝ => q.1 * q.2) (μ.prod μ) := h1.mul_prod h1
  have A1 : ∫ q : ℝ × ℝ, q.1 ∂(μ.prod μ) = 1 / r := by
    simpa [m1] using integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ => x) (fun _ : ℝ => (1 : ℝ))
  have A2 : ∫ q : ℝ × ℝ, q.2 ∂(μ.prod μ) = 1 / r := by
    simpa [m1] using integral_prod_mul (μ := μ) (ν := μ) (fun _ : ℝ => (1 : ℝ)) (fun x : ℝ => x)
  have B1 : ∫ q : ℝ × ℝ, q.1 ^ 2 ∂(μ.prod μ) = 2 / r ^ 2 := by
    rw [← m2]
    simpa using integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ => x ^ 2) (fun _ : ℝ => (1 : ℝ))
  have B2 : ∫ q : ℝ × ℝ, q.2 ^ 2 ∂(μ.prod μ) = 2 / r ^ 2 := by
    rw [← m2]
    simpa using integral_prod_mul (μ := μ) (ν := μ) (fun _ : ℝ => (1 : ℝ)) (fun x : ℝ => x ^ 2)
  have C : ∫ q : ℝ × ℝ, q.1 * q.2 ∂(μ.prod μ) = 1 / r * (1 / r) := by
    rw [integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y), m1]
  constructor
  · rw [integral_sub i1 i2, A1, A2, sub_self]
  · have e : (fun q : ℝ × ℝ => (q.1 - q.2) ^ 2) = fun q => q.1 ^ 2 + q.2 ^ 2 - 2 * (q.1 * q.2) := by
      ext q; ring
    have i3 : Integrable (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) (μ.prod μ) := i11.add i22
    have i4 : Integrable (fun q : ℝ × ℝ => 2 * (q.1 * q.2)) (μ.prod μ) := i12.const_mul 2
    rw [e, integral_sub i3 i4, integral_add i11 i22, integral_const_mul,
      B1, B2, C]
    field_simp
    ring

/-- **The mixed moments of the Beta laws**:
`∫ xᵖ (1 − x)^q dBeta(a, b) = B(a + p, b + q)/B(a, b)` for `a + p > 0`, `b + q > 0`. -/
theorem integral_rpow_mul_one_sub_rpow_betaMeasure {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < a + p) (hq : 0 < b + q) :
    ∫ x, x ^ p * (1 - x) ^ q ∂(betaMeasure a b) = beta (a + p) (b + q) / beta a b := by
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul (f := betaPDF a b)
      (measurable_betaPDFReal a b).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hB := beta_pos ha hb
  have hB' := beta_pos hp hq
  rw [show (fun x => (betaPDF a b x).toReal • (x ^ p * (1 - x) ^ q)) =
      fun x => beta (a + p) (b + q) / beta a b * betaPDFReal (a + p) (b + q) x from
        funext fun x => ?_,
    integral_const_mul, integral_betaPDFReal hp hq, mul_one]
  rw [betaPDF, betaPDFReal, betaPDFReal, smul_eq_mul]
  split_ifs with hx
  · have h1 : 0 < 1 - x := by linarith [hx.2]
    rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (one_div_nonneg.2 hB.le)
      (Real.rpow_nonneg hx.1.le _)) (Real.rpow_nonneg h1.le _)),
      show a + p - 1 = (a - 1) + p by ring, Real.rpow_add hx.1,
      show b + q - 1 = (b - 1) + q by ring, Real.rpow_add h1]
    field_simp
  · simp

/-- **The mean of the maximum of two exponential variables**: `E max(X, Y) = 1/r + 1/s − 1/(r + s)`
for independent `X ~ Exp(r)`, `Y ~ Exp(s)`, as `min + max = X + Y`. -/
theorem integral_max_prod_expMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∫ q, max q.1 q.2 ∂((expMeasure r).prod (expMeasure s)) = 1 / r + 1 / s - 1 / (r + s) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hs
  have hexp : ∀ c : ℝ, 0 < c → Integrable (fun x : ℝ => x) (expMeasure c) := fun c hc => by
    have h := integrable_rpow_gammaMeasure one_pos hc (p := 1) (by norm_num)
    simp only [Real.rpow_one] at h
    exact h
  have ir := hexp r hr
  have is := hexp s hs
  have i1 : Integrable (fun q : ℝ × ℝ => q.1) ((expMeasure r).prod (expMeasure s)) := by
    simpa using ir.mul_prod (integrable_const (1 : ℝ) (μ := expMeasure s))
  have i2 : Integrable (fun q : ℝ × ℝ => q.2) ((expMeasure r).prod (expMeasure s)) := by
    simpa using (integrable_const (1 : ℝ) (μ := expMeasure r)).mul_prod is
  have imin : Integrable (fun q : ℝ × ℝ => min q.1 q.2) ((expMeasure r).prod (expMeasure s)) := by
    have h : Integrable (fun x : ℝ => x)
        (((expMeasure r).prod (expMeasure s)).map (fun q : ℝ × ℝ => min q.1 q.2)) := by
      rw [map_min_prod_expMeasure hr hs]
      exact hexp _ (add_pos hr hs)
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).1 h
  have A1 : ∫ q : ℝ × ℝ, q.1 ∂((expMeasure r).prod (expMeasure s)) = 1 / r := by
    rw [← (integral_id_expMeasure hr).1]
    simpa using integral_prod_mul (μ := expMeasure r) (ν := expMeasure s) (fun x : ℝ => x)
      (fun _ : ℝ => (1 : ℝ))
  have A2 : ∫ q : ℝ × ℝ, q.2 ∂((expMeasure r).prod (expMeasure s)) = 1 / s := by
    rw [← (integral_id_expMeasure hs).1]
    simpa using integral_prod_mul (μ := expMeasure r) (ν := expMeasure s) (fun _ : ℝ => (1 : ℝ))
      (fun x : ℝ => x)
  have e : (fun q : ℝ × ℝ => max q.1 q.2) = fun q => q.1 + q.2 - min q.1 q.2 := by
    ext q; linarith [min_add_max q.1 q.2]
  have i3 : Integrable (fun q : ℝ × ℝ => q.1 + q.2) ((expMeasure r).prod (expMeasure s)) :=
    i1.add i2
  rw [e, integral_sub i3 imin, integral_add i1 i2, A1, A2, integral_min_prod_expMeasure hr hs]

/-- `X/(X + Y)` is uniform on `(0, 1)` for independent `X, Y ~ Exp(r)`. -/
theorem map_div_add_prod_expMeasure {r : ℝ} (hr : 0 < r) :
    ((expMeasure r).prod (expMeasure r)).map (fun q : ℝ × ℝ => q.1 / (q.1 + q.2)) =
      (volume : Measure ℝ).restrict (Ioo 0 1) := by
  rw [expMeasure, map_div_add_prod_gammaMeasure one_pos one_pos hr, betaMeasure_one_one]

/-- **The Laplace law is a Gaussian with exponential variance**: averaging the characteristic
function `e^{−vt²/2}` of `N(0, v)` over `v ~ Exp(l)` gives that of `X − Y` for independent
`X, Y ~ Exp(√(2l))`. -/
theorem integral_charFun_gaussianReal_expMeasure {l : ℝ} (hl : 0 < l) (t : ℝ) :
    ∫ v, charFun (gaussianReal 0 v.toNNReal) t ∂(expMeasure l) =
      charFun (((expMeasure (√(2 * l))).prod (expMeasure (√(2 * l)))).map
        (fun q : ℝ × ℝ => q.1 - q.2)) t := by
  have hr : 0 < √(2 * l) := Real.sqrt_pos.2 (by linarith)
  rw [charFun_map_sub_prod_expMeasure hr, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  have e : ∀ᵐ v ∂(expMeasure l), charFun (gaussianReal 0 v.toNNReal) t =
      ((rexp ((-(t ^ 2 / 2)) * v) : ℝ) : ℂ) := by
    filter_upwards [ae_pos_gammaMeasure 1 l] with v hv
    rw [charFun_gaussianReal, Real.coe_toNNReal _ hv.le, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [integral_congr_ae e, integral_complex_ofReal, expMeasure,
    integral_exp_mul_gammaMeasure one_pos hl (by nlinarith [sq_nonneg t]), Real.rpow_neg_one]
  have h1 : 1 - -(t ^ 2 / 2) / l = (2 * l + t ^ 2) / (2 * l) := by field_simp; ring
  have h2 : (2 * l + t ^ 2) ≠ 0 := by positivity
  rw [h1, inv_div]
  push_cast
  ring

/-- **The ratio of two gamma variables is beta prime**: for independent `X ~ Γ(a, r)`,
`Y ~ Γ(b, r)`, `X/Y` has the law of `T/(1 − T)`, `T ~ Beta(a, b)`. -/
theorem map_div_prod_gammaMeasure {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ((gammaMeasure a r).prod (gammaMeasure b r)).map (fun q : ℝ × ℝ => q.1 / q.2) =
      (betaMeasure a b).map (fun t => t / (1 - t)) := by
  rw [← map_div_add_prod_gammaMeasure ha hb hr, Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.map_congr ?_
  have h1 := Measure.quasiMeasurePreserving_fst (μ := gammaMeasure a r) (ν := gammaMeasure b r)
  have h2 := Measure.quasiMeasurePreserving_snd (μ := gammaMeasure a r) (ν := gammaMeasure b r)
  filter_upwards [h1.ae (ae_pos_gammaMeasure a r), h2.ae (ae_pos_gammaMeasure b r)] with q hq1 hq2
  simp only [Function.comp_apply]
  have : q.1 + q.2 ≠ 0 := by linarith
  rw [show 1 - q.1 / (q.1 + q.2) = q.2 / (q.1 + q.2) by field_simp; ring]
  field_simp

/-- **The residual life of an exponential variable**: given `X > s`, `X − s ~ Exp(r)`; as measures,
`(Exp(r)|_{(s, ∞)}).map (· − s) = e^{−rs} Exp(r)`, `s ≥ 0`. -/
theorem map_sub_restrict_expMeasure {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) :
    ((expMeasure r).restrict (Ioi s)).map (fun x => x - s) =
      ENNReal.ofReal (rexp (-(r * s))) • expMeasure r := by
  have := isProbabilityMeasure_expMeasure hr
  have hm : Measurable (fun x : ℝ => x - s) := by fun_prop
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply (hm measurableSet_Iic),
    Measure.smul_apply, smul_eq_mul]
  have e : (fun x : ℝ => x - s) ⁻¹' Iic t ∩ Ioi s = Ioc s (s + t) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_Ioc]; constructor <;>
      rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e, ← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top _ _),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [← cdf_eq_real, cdf_expMeasure_eq hr]
  rcases lt_or_ge t 0 with ht | ht
  · rw [Ioc_eq_empty (by linarith), measureReal_empty]
    simp [not_le.2 ht]
  · rw [← Ioi_sdiff_Ioi, measureReal_sdiff (Ioi_subset_Ioi (by linarith)) measurableSet_Ioi,
      measureReal_expMeasure_Ioi hr hs, measureReal_expMeasure_Ioi hr (by linarith)]
    simp only [ht, ↓reduceIte]
    rw [show -(r * (s + t)) = -(r * s) + -(r * t) by ring, Real.exp_add]
    ring

/-- The mean beyond a threshold: `∫_{(s, ∞)} x dExp(r) = e^{−rs} (s + 1/r)`, `s ≥ 0`, so
`E[X | X > s] = s + 1/r`. -/
theorem setIntegral_Ioi_id_expMeasure {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x in Ioi s, x ∂(expMeasure r) = rexp (-(r * s)) * (s + 1 / r) := by
  have := isProbabilityMeasure_expMeasure hr
  have hm : Measurable (fun x : ℝ => x - s) := by fun_prop
  have hid : Integrable (fun x : ℝ => x) (expMeasure r) := by
    have h := integrable_rpow_gammaMeasure one_pos hr (p := 1) (by norm_num)
    simp only [Real.rpow_one] at h
    exact h
  have e : ∫ x in Ioi s, x ∂(expMeasure r) =
      ∫ y, (y + s) ∂(((expMeasure r).restrict (Ioi s)).map (fun x => x - s)) := by
    rw [integral_map hm.aemeasurable (by fun_prop)]
    simp
  rw [e, map_sub_restrict_expMeasure hr hs, integral_smul_measure,
    integral_add hid (integrable_const s), (integral_id_expMeasure hr).1, integral_const,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have h1 : (expMeasure r).real univ = 1 := by simp
  rw [h1, smul_eq_mul]
  ring

/-- The inverse moment of the gamma laws: `E[1/X] = r/(a − 1)` for `X ~ Γ(a, r)`, `a > 1`. -/
theorem integral_inv_gammaMeasure {a r : ℝ} (ha : 1 < a) (hr : 0 < r) :
    ∫ x, x⁻¹ ∂(gammaMeasure a r) = r / (a - 1) := by
  have h := integral_rpow_gammaMeasure (a := a) (r := r) (p := -1) (by linarith) hr (by linarith)
  simp only [Real.rpow_neg_one] at h
  rw [h, show a + -1 = (a - 1) by ring]
  have hG : Real.Gamma a = (a - 1) * Real.Gamma (a - 1) := by
    rw [← Real.Gamma_add_one (by linarith : a - 1 ≠ 0), sub_add_cancel]
  rw [hG]
  have := (Real.Gamma_pos_of_pos (by linarith : 0 < a - 1)).ne'
  have : a - 1 ≠ 0 := by linarith
  field_simp

/-- **The second moment and the variance of the Pareto law**: `E X² = rt²/(r − 2)` and
`Var X = rt²/((r − 1)² (r − 2))` for `X ~ Pareto(t, r)`, `r > 2`. -/
theorem integral_sq_paretoMeasure {t r : ℝ} (ht : 0 < t) (hr : 2 < r) :
    ∫ x, x ^ 2 ∂(paretoMeasure t r) = r * t ^ 2 / (r - 2) ∧
      ∫ x, x ^ 2 ∂(paretoMeasure t r) - (∫ x, x ∂(paretoMeasure t r)) ^ 2 =
        r * t ^ 2 / ((r - 1) ^ 2 * (r - 2)) := by
  have hr0 : 0 < r := by linarith
  have h2 : ∫ x, x ^ 2 ∂(paretoMeasure t r) = r * t ^ 2 / (r - 2) := by
    rw [← map_mul_exp_expMeasure ht hr0, integral_map (by fun_prop) (by fun_prop)]
    have e : (fun x : ℝ => (t * rexp x) ^ 2) = fun x => t ^ 2 * rexp (2 * x) := by
      ext x; rw [mul_pow, ← Real.exp_nat_mul]; norm_num
    rw [e, integral_const_mul]
    have h := integral_exp_mul_gammaMeasure one_pos hr0 (s := 2) hr
    unfold expMeasure
    rw [h, Real.rpow_neg_one, show 1 - 2 / r = (r - 2) / r by field_simp]
    have : r - 2 ≠ 0 := by linarith
    field_simp
  refine ⟨h2, ?_⟩
  rw [h2, integral_id_paretoMeasure ht (by linarith)]
  have : r - 2 ≠ 0 := by linarith
  have : r - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **The sum of two independent uniform variables** has the triangular distribution function
`P(U + V ≤ t) = t²/2` for `0 ≤ t ≤ 1`. -/
theorem measureReal_prod_uniform_add_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (((volume : Measure ℝ).restrict (Ioo 0 1)).prod ((volume : Measure ℝ).restrict (Ioo 0 1))).real
      {q : ℝ × ℝ | q.1 + q.2 ≤ t} = t ^ 2 / 2 := by
  set μ := (volume : Measure ℝ).restrict (Ioo 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  rw [measureReal_prod_eq_integral (measurableSet_le (by fun_prop) (by fun_prop))]
  have hsec : ∀ y ∈ Ioo (0 : ℝ) 1, μ.real {x | (x, y) ∈ {q : ℝ × ℝ | q.1 + q.2 ≤ t}} =
      max (t - y) 0 := fun y hy => by
    have e : {x | (x, y) ∈ {q : ℝ × ℝ | q.1 + q.2 ≤ t}} = Iic (t - y) := by
      ext x; simp only [mem_ofPred_eq, mem_Iic]; constructor <;> intro h <;> linarith
    rw [e, measureReal_def, Measure.restrict_apply measurableSet_Iic]
    rcases le_or_gt (t - y) 0 with h | h
    · have e2 : Iic (t - y) ∩ Ioo 0 1 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; linarith
      rw [max_eq_right h, e2, measure_empty, ENNReal.toReal_zero]
    · have e2 : Iic (t - y) ∩ Ioo 0 1 = Ioc 0 (t - y) := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        constructor
        · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith [hy.1]⟩
      rw [max_eq_left h.le, e2, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal h.le]
  rw [show (∫ y, μ.real {x | (x, y) ∈ {q : ℝ × ℝ | q.1 + q.2 ≤ t}} ∂μ) =
      ∫ y in Ioo (0 : ℝ) 1, max (t - y) 0 from setIntegral_congr_fun measurableSet_Ioo hsec,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := t)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h1 : ∫ y in t..1, max (t - y) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun y hy => by
      rw [uIcc_of_le ht1] at hy
      simp only
      rw [max_eq_right (by linarith [hy.1])]]
    simp
  have h2 : ∫ y in (0 : ℝ)..t, max (t - y) 0 = ∫ y in (0 : ℝ)..t, (t - y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le ht0] at hy
    rw [max_eq_left (by linarith [hy.2])]
  rw [h1, add_zero, h2, intervalIntegral.integral_sub (f := fun _ : ℝ => t) (g := fun y : ℝ => y)
    intervalIntegrable_const (Continuous.intervalIntegrable continuous_id _ _),
    intervalIntegral.integral_const, integral_id]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- The triangular law on `[1, 2]`: `P(U + V ≤ t) = 1 − (2 − t)²/2` for `1 ≤ t ≤ 2`. -/
theorem measureReal_prod_uniform_add_le_of_one_le {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    (((volume : Measure ℝ).restrict (Ioo 0 1)).prod ((volume : Measure ℝ).restrict (Ioo 0 1))).real
      {q : ℝ × ℝ | q.1 + q.2 ≤ t} = 1 - (2 - t) ^ 2 / 2 := by
  set μ := (volume : Measure ℝ).restrict (Ioo 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  rw [measureReal_prod_eq_integral (measurableSet_le (by fun_prop) (by fun_prop))]
  have hsec : ∀ y ∈ Ioo (0 : ℝ) 1, μ.real {x | (x, y) ∈ {q : ℝ × ℝ | q.1 + q.2 ≤ t}} =
      min (t - y) 1 := fun y hy => by
    have e : {x | (x, y) ∈ {q : ℝ × ℝ | q.1 + q.2 ≤ t}} = Iic (t - y) := by
      ext x; simp only [mem_ofPred_eq, mem_Iic]; constructor <;> intro h <;> linarith
    rw [e, measureReal_def, Measure.restrict_apply measurableSet_Iic]
    rcases le_or_gt 1 (t - y) with h | h
    · have e2 : Iic (t - y) ∩ Ioo 0 1 = Ioo 0 1 := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, and_iff_right_iff_imp]
        rintro ⟨-, h2⟩; linarith
      rw [min_eq_right h, e2, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one]
    · have e2 : Iic (t - y) ∩ Ioo 0 1 = Ioc 0 (t - y) := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        constructor
        · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
      rw [min_eq_left h.le, e2, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by linarith [hy.2])]
  rw [show (∫ y, μ.real {x | (x, y) ∈ {q : ℝ × ℝ | q.1 + q.2 ≤ t}} ∂μ) =
      ∫ y in Ioo (0 : ℝ) 1, min (t - y) 1 from setIntegral_congr_fun measurableSet_Ioo hsec,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := t - 1)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h1 : ∫ y in (0 : ℝ)..(t - 1), min (t - y) 1 = ∫ y in (0 : ℝ)..(t - 1), (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by linarith)] at hy
    rw [min_eq_right (by linarith [hy.2])]
  have h2 : ∫ y in (t - 1)..1, min (t - y) 1 = ∫ y in (t - 1)..1, (t - y) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by linarith)] at hy
    rw [min_eq_left (by linarith [hy.1])]
  rw [h1, h2, intervalIntegral.integral_sub (f := fun _ : ℝ => t) (g := fun y : ℝ => y)
    intervalIntegrable_const (Continuous.intervalIntegrable continuous_id _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  ring

/-- The distribution function of the maximum: `P(max(X, Y) ≤ t) = F(t)²` for independent `X, Y`
with law `μ`. -/
theorem measureReal_prod_max_le (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    (μ.prod μ).real {q : ℝ × ℝ | max q.1 q.2 ≤ t} = μ.real (Iic t) ^ 2 := by
  have e : {q : ℝ × ℝ | max q.1 q.2 ≤ t} = Iic t ×ˢ Iic t := by
    ext q; simp only [mem_ofPred_eq, mem_prod, mem_Iic, max_le_iff]
  rw [e, measureReal_prod_prod, sq]

/-- **The maximum of two independent uniform variables is `Beta(2, 1)`**. -/
theorem map_max_prod_uniform :
    (((volume : Measure ℝ).restrict (Ioo 0 1)).prod ((volume : Measure ℝ).restrict (Ioo 0 1))).map
      (fun q : ℝ × ℝ => max q.1 q.2) = betaMeasure 2 1 := by
  set μ := (volume : Measure ℝ).restrict (Ioo 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have := isProbabilityMeasureBeta (α := 2) (β := 1) two_pos one_pos
  have hm : Measurable (fun q : ℝ × ℝ => max q.1 q.2) := by fun_prop
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
  change (μ.prod μ).real {q : ℝ × ℝ | max q.1 q.2 ≤ t} = _
  rw [measureReal_prod_max_le, measureReal_def, Measure.restrict_apply measurableSet_Iic]
  have hB : ∀ s, 0 ≤ s → s ≤ 1 → (betaMeasure 2 1).real (Iic s) = s ^ 2 := fun s h0 h1 => by
    rw [measureReal_betaMeasure_one_Iic two_pos h0 h1, show (2 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  rcases lt_or_ge t 0 with ht | ht
  · have e : Iic t ∩ Ioo 0 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith
    have h0 := hB 0 le_rfl zero_le_one
    rw [e, measure_empty, ENNReal.toReal_zero]
    have := measureReal_mono (μ := betaMeasure 2 1) (Iic_subset_Iic.2 ht.le)
    rw [h0] at this
    nlinarith [measureReal_nonneg (μ := betaMeasure 2 1) (s := Iic t)]
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [hB t ht ht1]
    rcases ht1.lt_or_eq with hlt | heq
    · have e : Iic t ∩ Ioo 0 1 = Ioc 0 t := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        constructor
        · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
      rw [e, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht]
    · have e : Iic t ∩ Ioo 0 1 = Ioo 0 1 := by
        ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, and_iff_right_iff_imp]
        rintro ⟨-, h2⟩; linarith
      rw [e, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, heq]
  · have e : Iic t ∩ Ioo 0 1 = Ioo 0 1 := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, and_iff_right_iff_imp]
      rintro ⟨-, h2⟩; linarith
    have h1 := hB 1 zero_le_one le_rfl
    rw [e, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_pow]
    rw [one_pow] at h1
    exact (le_antisymm measureReal_le_one
      (h1.symm.le.trans (measureReal_mono (μ := betaMeasure 2 1) (Iic_subset_Iic.2 ht1.le)))).symm

/-- **The minimum of two independent uniform variables is `Beta(1, 2)`**, by the reflection
`u ↦ 1 − u`, which preserves the uniform law and exchanges minimum and maximum. -/
theorem map_min_prod_uniform :
    (((volume : Measure ℝ).restrict (Ioo 0 1)).prod ((volume : Measure ℝ).restrict (Ioo 0 1))).map
      (fun q : ℝ × ℝ => min q.1 q.2) = betaMeasure 1 2 := by
  have hU : ((volume : Measure ℝ).restrict (Ioo 0 1)).map (fun x => 1 - x) =
      (volume : Measure ℝ).restrict (Ioo 0 1) := by
    rw [← betaMeasure_one_one, map_one_sub_betaMeasure]
  have e : (fun q : ℝ × ℝ => min q.1 q.2) =
      (fun x => 1 - x) ∘ (fun q : ℝ × ℝ => max q.1 q.2) ∘
        Prod.map (fun x : ℝ => 1 - x) (fun x : ℝ => 1 - x) := by
    funext q
    simp only [Function.comp_apply, Prod.map]
    rw [max_sub_sub_left]
    ring_nf
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map_of_aemeasurable _ _ (by fun_prop) (by fun_prop), hU,
    map_max_prod_uniform, map_one_sub_betaMeasure]

end ClassicalAnalysis
