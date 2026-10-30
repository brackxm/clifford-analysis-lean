/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Classical.ClassicalLaws
public import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Laws derived from the Gaussian and gamma laws

The lognormal law and its moment problem, the Lévy law of `1/X²`, the moments of Student's `t` and the
Fisher–Snedecor `F` laws, and Laplace's rule of succession:

* `integral_exp_mul_sin_gaussianReal`, `integral_cos_mul_gaussianReal`, `heydeMeasure`,
  `integral_exp_mul_heydeMeasure`, `heydeMeasure_ne_gaussianReal`, `lognormal_not_determined_by_moments`
  — **the lognormal law is not determined by its moments**: `∫ e^{ky} sin(2πy) dγ(y) = 0` for every
  integer `k`, the tilt by `e^{ky}` being the shift by `k`, so the Gaussian with density
  `1 + sin(2πy)` has the exponential moments `e^{k²/2}` of `γ` without being `γ`, and its image under
  `exp` has all the moments of the lognormal law `exp_* γ` without being it; whereas a law on a
  bounded interval is determined by its moments (`eq_of_integral_pow_eq_of_bounded`).
* `integral_rpow_map_exp_gaussianReal`, `integral_id_map_exp_gaussianReal`,
  `map_mul_prod_map_exp_gaussianReal` — **the lognormal laws**: `∫ xˢ d(exp_* N(μ, v)) = e^{sμ + vs²/2}`
  for real `s`, so mean `e^{μ + v/2}` and variance `e^{2μ + v} (eᵛ − 1)`, and the product of
  independent lognormal variables is lognormal, `exp_* N(μ₁, v₁)` times `exp_* N(μ₂, v₂)` being
  `exp_* N(μ₁ + μ₂, v₁ + v₂)`.
* `image_sub_div_Ioi`, `integral_Ioi_exp_neg_sub_div_sq`, `integral_exp_neg_div_sq_gaussianReal`,
  `integral_exp_neg_div_sq_add_div_sq_prod_gaussianReal` — **the Lévy law**: `E e^{−s/X²} = e^{−√(2s)}`
  for `X ~ N(0, 1)`, `s ≥ 0`, by the substitution `t = x − b/x`, `∫_0^∞ e^{−(x − b/x)²/2} dx = √(2π)/2`;
  so `1/X² + 1/Y²` and `4/X²` have the same Laplace transform for independent `X, Y ~ N(0, 1)`, the
  stability of index `½`; and **the Cauchy law is a Gaussian scale mixture with Lévy-distributed
  variance** (`integral_exp_neg_sq_div_sq_gaussianReal`), `∫ e^{−t²/(2y²)} dγ(y) = e^{−|t|}`; the
  Lévy law has no mean (`not_integrable_inv_sq_gaussianReal`): `1/X²` is not integrable.
* `integral_abs_rpow_student`, `integral_sq_student` — **the moments of Student's `t` law**: for
  `T = X/√(V/ν)`, `X ~ N(0, 1)` and `V ~ χ²_ν` independent,
  `E|T|ᵖ = ν^{p/2} Γ((p + 1)/2) Γ((ν − p)/2)/(√π Γ(ν/2))`, `−1 < p < ν`, so `E T² = ν/(ν − 2)`, `ν > 2`.
* `integral_rpow_fisher`, `integral_fisher` — **the moments of the Fisher–Snedecor `F` law**: for
  `F = (U/m)/(V/n)`, `U ~ χ²_m` and `V ~ χ²_n` independent,
  `E Fᵖ = (n/m)ᵖ Γ(m/2 + p) Γ(n/2 − p)/(Γ(m/2) Γ(n/2))`, `−m/2 < p < n/2`, so `E F = n/(n − 2)`.
* `beta_add_one_left`, `rule_of_succession` — **Laplace's rule of succession**: with a uniform prior,
  after `k` successes in `n` trials the posterior mean of the success probability is `(k + 1)/(n + 2)`,
  as `B(a + 1, b) = a/(a + b) B(a, b)`.
* `integral_max_zero_gaussianReal` — **the mean of the positive part of a standard Gaussian**,
  `E max(X, 0) = 1/√(2π)`, from `max(x, 0) = (x + |x|)/2`.
* `integral_sqrt_iterate_conv_map_sq_gaussianReal`, `integral_sqrt_maxwell` — **the mean of the chi
  law**, `E √χ²ₙ₊₁ = √2 Γ((n + 2)/2)/Γ((n + 1)/2)`, so the Maxwell law has mean `2√(2/π)`.
* `measureReal_prod_gammaMeasure_lt_expMeasure` — **an exponential clock against a gamma time**:
  `P(W < X) = (s/(r + s))ᵃ` for independent `W ~ Γ(a, s)` and `X ~ Exp(r)`, the Laplace transform
  of `Γ(a, s)` at `r`.
* `integral_abs_sub_prod_expMeasure` — **the mean distance of two exponential times**,
  `E|X − Y| = 1/r` for independent `X, Y ~ Exp(r)`, as `|x − y| = x + y − 2 min(x, y)` and
  `min(X, Y) ~ Exp(2r)`.
* `integral_exp_neg_mul_expMeasure`, `measureReal_prod_expMeasure_lt_lt` — **the order of three
  exponential clocks**: `P(X < Y < Z) = r/(r + s + t) · s/(s + t)` for independent `X ~ Exp(r)`,
  `Y ~ Exp(s)`, `Z ~ Exp(t)`.
* `integral_log_expMeasure` — **the mean logarithm of an exponential time**, `E log X = −γ − log r`
  for `X ~ Exp(r)`, from `Γ'(1) = −γ`.
* `kelly_le`, `kelly_eq` — **the Kelly criterion**: staking the fraction `f` of one's capital on a
  bet won with probability `p`, the mean growth rate `p log(1 + f) + q log(1 − f)` is at most
  `log 2 + p log p + q log q`, attained at `f = p − q`.

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real ProbabilityTheory Filter Topology Set Complex Polynomial
open scoped NNReal Nat ENNReal

namespace CliffordAnalysis

/-- Tilting the standard Gaussian density by `e^{ky}` shifts it: `φ(y) e^{ky} = e^{k²/2} φ(y − k)`. -/
theorem gaussianPDFReal_mul_exp (k y : ℝ) :
    gaussianPDFReal 0 1 y * rexp (k * y) = rexp (k ^ 2 / 2) * gaussianPDFReal k 1 y := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_comm (rexp (k ^ 2 / 2)), mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- `∫ e^{ky} sin(2πy) dγ(y) = 0` for every integer `k`: the tilt by `e^{ky}` is the shift by `k`,
which the sine ignores, and the sine is odd. -/
theorem integral_exp_mul_sin_gaussianReal (k : ℤ) :
    ∫ y, rexp (k * y) * Real.sin (2 * π * y) ∂(gaussianReal 0 1) = 0 := by
  have h1 : ∫ y, rexp (k * y) * Real.sin (2 * π * y) ∂(gaussianReal 0 1) =
      rexp ((k : ℝ) ^ 2 / 2) * ∫ y, Real.sin (2 * π * y) ∂(gaussianReal k 1) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
      integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [smul_eq_mul]
    rw [← mul_assoc, gaussianPDFReal_mul_exp]
    ring
  have h2 : ∫ y, Real.sin (2 * π * y) ∂(gaussianReal k 1) =
      ∫ z, Real.sin (2 * π * z) ∂(gaussianReal 0 1) := by
    rw [show gaussianReal (k : ℝ) 1 = (gaussianReal 0 1).map (· + (k : ℝ)) by
      rw [gaussianReal_map_add_const, zero_add], integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [mul_add, show 2 * π * (k : ℝ) = (k : ℝ) * (2 * π) by ring, Real.sin_add_int_mul_two_pi]
  have h3 : ∫ z, Real.sin (2 * π * z) ∂(gaussianReal 0 1) = 0 := by
    have h := integral_map (by fun_prop : AEMeasurable (fun z : ℝ => -z) (gaussianReal 0 1))
      (f := fun z : ℝ => Real.sin (2 * π * z)) (by fun_prop)
    rw [gaussianReal_map_neg, neg_zero] at h
    simp only [mul_neg, Real.sin_neg, integral_neg] at h
    linarith
  rw [h1, h2, h3, mul_zero]

/-- `∫ cos(ty) dγ(y) = e^{−t²/2}`, the real part of the characteristic function. -/
theorem integral_cos_mul_gaussianReal (t : ℝ) :
    ∫ y, Real.cos (t * y) ∂(gaussianReal 0 1) = rexp (-(t ^ 2 / 2)) := by
  have h := congrArg Complex.re (charFun_gaussianReal (μ := 0) (v := 1) t)
  have hint : Integrable (fun y : ℝ => Complex.exp (t * y * Complex.I)) (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [show (t : ℂ) * y = ((t * y : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at hre
  rw [charFun_apply_real, ← hre] at h
  simp only [show ∀ y : ℝ, (t : ℂ) * y = ((t * y : ℝ) : ℂ) from fun y => by push_cast; ring,
    Complex.exp_ofReal_mul_I_re] at h
  rw [h]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one, one_mul,
    zero_sub]
  rw [show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]

/-- **Heyde's measure**: the standard Gaussian with density `1 + sin(2πy)`. -/
def heydeMeasure : Measure ℝ :=
  (gaussianReal 0 1).withDensity fun y => ENNReal.ofReal (1 + Real.sin (2 * π * y))

/-- The density `1 + sin(2πy)` of Heyde's measure is nonnegative. -/
theorem one_add_sin_nonneg (y : ℝ) : 0 ≤ 1 + Real.sin (2 * π * y) := by
  linarith [Real.neg_one_le_sin (2 * π * y)]

/-- Integrals against Heyde's measure: `∫ g d heyde = ∫ (1 + sin 2πy) g(y) dγ(y)`. -/
theorem integral_heydeMeasure (g : ℝ → ℝ) :
    ∫ y, g y ∂heydeMeasure = ∫ y, (1 + Real.sin (2 * π * y)) * g y ∂(gaussianReal 0 1) := by
  rw [heydeMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (one_add_sin_nonneg y)]

/-- Heyde's tilts: `∫ e^{ky} (1 + sin 2πy) dγ = ∫ e^{ky} dγ` for every integer `k`. -/
theorem integral_exp_mul_heydeMeasure (k : ℤ) :
    ∫ y, rexp (k * y) ∂heydeMeasure = ∫ y, rexp (k * y) ∂(gaussianReal 0 1) := by
  have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (k : ℝ)
  have hs : Integrable (fun y => rexp (k * y) * Real.sin (2 * π * y)) (gaussianReal 0 1) := by
    refine hi.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  rw [integral_heydeMeasure]
  simp only [add_mul, one_mul]
  rw [integral_add hi (by simpa only [mul_comm] using hs)]
  simp only [mul_comm (Real.sin _)]
  rw [integral_exp_mul_sin_gaussianReal, add_zero]

/-- Heyde's measure is a probability measure, the case `k = 0` of the tilts. -/
theorem isProbabilityMeasure_heydeMeasure : IsProbabilityMeasure heydeMeasure := by
  constructor
  have hi : Integrable (fun y => 1 + Real.sin (2 * π * y)) (gaussianReal 0 1) :=
    (integrable_const (2 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (one_add_sin_nonneg y)]
      linarith [Real.sin_le_one (2 * π * y)])
  have h := integral_exp_mul_heydeMeasure 0
  rw [integral_heydeMeasure] at h
  simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one, integral_const, smul_eq_mul,
    probReal_univ] at h
  rw [heydeMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ one_add_sin_nonneg), h, ENNReal.ofReal_one]

/-- Heyde's measure is not the Gaussian: `∫ sin 2πy d heyde − ∫ sin 2πy dγ = ∫ sin² 2πy dγ =
(1 − e^{−8π²})/2 > 0`. -/
theorem heydeMeasure_ne_gaussianReal : heydeMeasure ≠ gaussianReal 0 1 := by
  intro he
  have hs : Integrable (fun y => Real.sin (2 * π * y)) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hs2 : Integrable (fun y => Real.sin (2 * π * y) ^ 2) (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))
  have h := integral_heydeMeasure (fun y => Real.sin (2 * π * y))
  rw [he] at h
  simp only [add_mul, one_mul, ← pow_two] at h
  rw [integral_add hs hs2, left_eq_add] at h
  have hc : ∀ y, Real.sin (2 * π * y) ^ 2 = 1 / 2 - Real.cos ((4 * π) * y) / 2 := fun y => by
    rw [Real.sin_sq_eq_half_sub, show 2 * (2 * π * y) = 4 * π * y by ring]
  simp only [hc] at h
  rw [integral_sub (integrable_const _) (by
      refine (integrable_const (1 / 2 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_div, abs_two]
      linarith [Real.abs_cos_le_one (4 * π * y)]),
    integral_div, integral_div, integral_cos_mul_gaussianReal, integral_const] at h
  simp only [probReal_univ, smul_eq_mul, one_mul] at h
  have : rexp (-((4 * π) ^ 2 / 2)) < 1 := Real.exp_lt_one_iff.2 (by
    have := Real.pi_pos; nlinarith)
  linarith

/-- **Heyde's theorem: the lognormal law is not determined by its moments.** The image of
Heyde's measure under `exp` has all the moments of the lognormal law `exp_* γ`,
`∫ xᵏ = e^{k²/2}`, but is a different law. -/
theorem lognormal_not_determined_by_moments :
    (∀ k : ℕ, ∫ x, x ^ k ∂(heydeMeasure.map rexp) = ∫ x, x ^ k ∂((gaussianReal 0 1).map rexp)) ∧
      heydeMeasure.map rexp ≠ (gaussianReal 0 1).map rexp := by
  refine ⟨fun k => ?_, fun he => heydeMeasure_ne_gaussianReal ?_⟩
  · rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
    simp only [← Real.exp_nat_mul]
    exact_mod_cast integral_exp_mul_heydeMeasure k
  · have h := congrArg (Measure.map Real.log) he
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
      at h
    simpa only [Function.comp_def, Real.log_exp, Measure.map_id'] using h

/-- **The moments of the lognormal law**: `∫ xˢ d(exp_* N(μ, v)) = e^{sμ + vs²/2}` for every real
`s`, the moment generating function of `N(μ, v)`. -/
theorem integral_rpow_map_exp_gaussianReal (μ : ℝ) (v : ℝ≥0) (s : ℝ) :
    ∫ x, x ^ s ∂((gaussianReal μ v).map rexp) = rexp (s * μ + v * s ^ 2 / 2) := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  have h := mgf_gaussianReal (μ := μ) (v := v) (X := id) (p := gaussianReal μ v) (by simp) s
  rw [mgf] at h
  simp only [id] at h
  rw [mul_comm s μ, ← h]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [← Real.exp_mul, mul_comm]

/-- The lognormal law `exp_* N(μ, v)` has mean `e^{μ + v/2}` and variance `e^{2μ + v} (eᵛ − 1)`. -/
theorem integral_id_map_exp_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x, x ∂((gaussianReal μ v).map rexp) = rexp (μ + v / 2) ∧
      ∫ x, x ^ 2 ∂((gaussianReal μ v).map rexp) - (∫ x, x ∂((gaussianReal μ v).map rexp)) ^ 2 =
        rexp (2 * μ + v) * (rexp v - 1) := by
  have h1 := integral_rpow_map_exp_gaussianReal μ v 1
  have h2 := integral_rpow_map_exp_gaussianReal μ v 2
  simp only [Real.rpow_one] at h1
  rw [show (fun x : ℝ => x ^ (2 : ℝ)) = fun x => x ^ 2 from funext fun x => Real.rpow_two x] at h2
  rw [h1, h2]
  refine ⟨by ring_nf, ?_⟩
  rw [mul_sub, mul_one, ← Real.exp_add, ← Real.exp_nat_mul]
  ring_nf


/-- **The product of independent lognormal variables is lognormal**:
`(x, y) ↦ xy` maps `exp_* N(μ₁, v₁) ⊗ exp_* N(μ₂, v₂)` to `exp_* N(μ₁ + μ₂, v₁ + v₂)`, as
`e^a e^b = e^{a+b}` and `N(μ₁, v₁) ∗ N(μ₂, v₂) = N(μ₁ + μ₂, v₁ + v₂)`. -/
theorem map_mul_prod_map_exp_gaussianReal (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0) :
    (((gaussianReal μ₁ v₁).map rexp).prod ((gaussianReal μ₂ v₂).map rexp)).map
        (fun q : ℝ × ℝ => q.1 * q.2) = (gaussianReal (μ₁ + μ₂) (v₁ + v₂)).map rexp := by
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop)
    (by fun_prop), ← gaussianReal_conv_gaussianReal, Measure.conv, Measure.map_map (by fun_prop)
    (by fun_prop)]
  congr 1
  ext q
  simp [Real.exp_add]

/-- `x ↦ x − b/x` maps `(0, ∞)` onto `ℝ`, `b > 0`. -/
theorem image_sub_div_Ioi {b : ℝ} (hb : 0 < b) : (fun x : ℝ => x - b / x) '' Ioi 0 = univ := by
  refine eq_univ_of_forall fun t => ⟨(t + √(t ^ 2 + 4 * b)) / 2, ?_, ?_⟩
  · have h1 : |t| < √(t ^ 2 + 4 * b) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    simp only [mem_Ioi]
    linarith [neg_abs_le t]
  · have hs := Real.sq_sqrt (show 0 ≤ t ^ 2 + 4 * b by positivity)
    have hpos : 0 < t + √(t ^ 2 + 4 * b) := by
      have h1 : |t| < √(t ^ 2 + 4 * b) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      linarith [neg_abs_le t]
    simp only
    field_simp
    nlinarith

/-- `x ↦ x − b/x` is strictly increasing on `(0, ∞)`, `b > 0`. -/
theorem strictMonoOn_sub_div {b : ℝ} (hb : 0 < b) : StrictMonoOn (fun x : ℝ => x - b / x) (Ioi 0) :=
  fun x (hx : 0 < x) y (hy : 0 < y) hxy => by
    have : b / y < b / x := div_lt_div_of_pos_left hb hx hxy
    simp only
    linarith

/-- `∫_0^∞ e^{−(x − b/x)²/2} dx = √(2π)/2` for `b > 0`: the substitution `t = x − b/x` gives
`∫_0^∞ (1 + b/x²) e^{−(x − b/x)²/2} dx = √(2π)`, and `u = b/x` turns the `b/x²` part into the
first. -/
theorem integral_Ioi_exp_neg_sub_div_sq {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), rexp (-(x - b / x) ^ 2 / 2) = √(2 * π) / 2 := by
  set g : ℝ → ℝ := fun t => rexp (-t ^ 2 / 2)
  have hφ : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => x - b / x) (1 + b / x ^ 2) (Ioi 0) x :=
    fun x (hx : 0 < x) => by
      have := ((hasDerivAt_id x).sub ((hasDerivAt_inv hx.ne').const_mul b)).hasDerivWithinAt
        (s := Ioi 0)
      convert this using 1
      · ext y; simp [div_eq_mul_inv]
      · field_simp; ring
  have hψ : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => b / u) (-(b / u ^ 2)) (Ioi 0) u :=
    fun u (hu : 0 < u) => by
      have := ((hasDerivAt_inv hu.ne').const_mul b).hasDerivWithinAt (s := Ioi 0)
      convert this using 1
      · ext y; simp [div_eq_mul_inv]
      · field_simp
  have hψi : (fun u : ℝ => b / u) '' Ioi 0 = Ioi 0 := by
    ext x; constructor
    · rintro ⟨u, (hu : 0 < u), rfl⟩; exact div_pos hb hu
    · intro (hx : 0 < x); exact ⟨b / x, div_pos hb hx, by field_simp⟩
  have hψinj : InjOn (fun u : ℝ => b / u) (Ioi 0) := fun u (hu : 0 < u) v (hv : 0 < v) h => by
    simp only at h; field_simp at h; nlinarith
  have hgφ : IntegrableOn (fun x => g (x - b / x)) (Ioi 0) := by
    refine ((integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul
      (rexp b)).integrableOn.mono' (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 0 < x) => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (x - b / x) ^ 2 = x ^ 2 - 2 * b + (b / x) ^ 2 := by field_simp; ring
    rw [this]
    nlinarith [sq_nonneg (b / x)]
  -- the `b/x²` part
  have h2 : ∫ x in Ioi (0 : ℝ), (b / x ^ 2) * g (x - b / x) = ∫ x in Ioi (0 : ℝ), g (x - b / x) := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ hψinj
      (fun x => g (x - b / x))
    rw [hψi] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
    simp only [smul_eq_mul, abs_neg, abs_of_pos (div_pos hb (pow_pos hu 2)), g]
    congr 2
    field_simp
    ring
  have h2i : IntegrableOn (fun x => (b / x ^ 2) * g (x - b / x)) (Ioi 0) := by
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hψ hψinj
      (fun x => g (x - b / x))).1 (by rw [hψi]; exact hgφ)
    refine h.congr_fun (fun u (hu : 0 < u) => ?_) measurableSet_Ioi
    simp only [smul_eq_mul, abs_neg, abs_of_pos (div_pos hb (pow_pos hu 2)), g]
    congr 2
    field_simp
    ring
  -- the substitution `t = x − b/x`
  have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ
    (strictMonoOn_sub_div hb).injOn g
  rw [image_sub_div_Ioi hb, Measure.restrict_univ] at h1
  have hg : ∫ t, g t = √(2 * π) := by
    have := integral_gaussian (1 / 2)
    simp only [g]
    rw [show √(2 * π) = √(π / (1 / 2)) by congr 1; ring, ← this]
    congr 1; ext t; congr 1; ring
  rw [hg] at h1
  have h3 : ∫ x in Ioi (0 : ℝ), |1 + b / x ^ 2| • g (x - b / x) =
      ∫ x in Ioi (0 : ℝ), (g (x - b / x) + (b / x ^ 2) * g (x - b / x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    rw [abs_of_pos (by positivity), smul_eq_mul]
    ring
  rw [h3, integral_add hgφ h2i, h2] at h1
  rw [h1]
  ring

/-- **The Laplace transform of the Lévy law**: `E e^{−s/X²} = e^{−√(2s)}` for `X ~ N(0, 1)`,
`s ≥ 0`, so `1/X²` is the Lévy law of Laplace transform `e^{−√(2s)}`; from
`x²/2 + s/x² = (x − b/x)²/2 + b`, `b = √(2s)`, and `∫_0^∞ e^{−(x − b/x)²/2} dx = √(2π)/2`. -/
theorem integral_exp_neg_div_sq_gaussianReal {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, rexp (-(s / x ^ 2)) ∂(gaussianReal 0 1) = rexp (-√(2 * s)) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  set b := √(2 * s)
  have hb : 0 < b := Real.sqrt_pos.2 (by linarith)
  have hb2 : b ^ 2 = 2 * s := Real.sq_sqrt (by linarith)
  set F : ℝ → ℝ := fun y => (√(2 * π))⁻¹ * rexp (-(y ^ 2 / 2)) * rexp (-(s / y ^ 2))
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hF : ∀ x : ℝ, gaussianPDFReal 0 1 x • rexp (-(s / x ^ 2)) = F |x| := fun x => by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, F, sq_abs]
    congr 3
    ring
  simp only [hF]
  rw [integral_comp_abs (f := F)]
  have hI : ∫ y in Ioi (0 : ℝ), F y =
      ∫ y in Ioi (0 : ℝ), (√(2 * π))⁻¹ * rexp (-b) * rexp (-(y - b / y) ^ 2 / 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
    simp only [F]
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    rw [show s = b ^ 2 / 2 by linarith]
    field_simp
    ring
  rw [hI, integral_const_mul, integral_Ioi_exp_neg_sub_div_sq hb]
  have : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  field_simp

/-- **The Lévy law is stable of index `½`**, on Laplace transforms: for independent standard
Gaussians `X, Y`, `E e^{−s(1/X² + 1/Y²)} = e^{−2√(2s)} = E e^{−s · 4/X²}`, `s ≥ 0`. -/
theorem integral_exp_neg_div_sq_add_div_sq_prod_gaussianReal {s : ℝ} (hs : 0 ≤ s) :
    ∫ q, rexp (-(s / q.1 ^ 2 + s / q.2 ^ 2)) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ x, rexp (-(4 * s / x ^ 2)) ∂(gaussianReal 0 1) := by
  have h := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (fun x => rexp (-(s / x ^ 2))) (fun y => rexp (-(s / y ^ 2)))
  simp only [← Real.exp_add, ← neg_add] at h
  rw [h, integral_exp_neg_div_sq_gaussianReal hs, integral_exp_neg_div_sq_gaussianReal (by linarith),
    ← Real.exp_add]
  congr 1
  rw [show 2 * (4 * s) = 2 ^ 2 * (2 * s) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) (2 * s),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- **The Cauchy law is a Gaussian scale mixture with Lévy-distributed variance**: averaging the
characteristic function `e^{−t²/(2y²)}` of `N(0, 1/y²)` over `y ~ N(0, 1)` gives `e^{−|t|}`, the
characteristic function of the standard Cauchy law (the Lévy Laplace transform at `s = t²/2`). -/
theorem integral_exp_neg_sq_div_sq_gaussianReal (t : ℝ) :
    ∫ y, rexp (-(t ^ 2 / 2 / y ^ 2)) ∂(gaussianReal 0 1) = rexp (-|t|) ∧
      charFun (cauchyMeasure 0 1) t = ((rexp (-|t|) : ℝ) : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [integral_exp_neg_div_sq_gaussianReal (by positivity)]
    congr 2
    rw [show 2 * (t ^ 2 / 2) = t ^ 2 by ring, Real.sqrt_sq_eq_abs]
  · rw [charFun_cauchyMeasure]
    push_cast
    simp

/-- **The Lévy law has no mean**: `x ↦ 1/x²` is not integrable for the standard Gaussian, its
density being at least `e^{−1/2}/√(2π)` on `(0, 1)`, where `x^{−2}` is not integrable. -/
theorem not_integrable_inv_sq_gaussianReal :
    ¬ Integrable (fun x : ℝ => (x ^ 2)⁻¹) (gaussianReal 0 1) := by
  intro h
  set c : ℝ := (√(2 * π))⁻¹ * rexp (-(1 / 2))
  have hc : 0 < c := by positivity
  have hm : ENNReal.ofReal c • (volume : Measure ℝ).restrict (Ioo 0 1) ≤
      (gaussianReal 0 1).restrict (Ioo 0 1) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, restrict_withDensity measurableSet_Ioo,
      ← withDensity_const]
    refine withDensity_mono ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_))
    simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    linarith
  have h1 := (integrable_smul_measure (by simpa using hc) ENNReal.ofReal_ne_top).1
    (h.restrict.mono_measure hm)
  have h2 : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioo 0 1) := by
    refine IntegrableOn.congr_fun (h1 : IntegrableOn _ _ _) (fun x (hx : 0 < x ∧ x < 1) => ?_)
      measurableSet_Ioo
    simp only [Real.rpow_neg hx.1.le, Real.rpow_two]
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).1 h2
  norm_num at this

/-- **The absolute moments of Student's `t` law**: for `T = X/√(V/ν)` with independent `X ~ N(0, 1)`
and `V ~ χ²_ν = Γ(ν/2, 1/2)`, `E|T|ᵖ = ν^{p/2} Γ((p + 1)/2) Γ((ν − p)/2)/(√π Γ(ν/2))`, `−1 < p < ν`,
the product of the Gaussian moment `E|X|ᵖ` and the gamma moment `E (V/ν)^{−p/2}`. -/
theorem integral_abs_rpow_student {ν p : ℝ} (hν : 0 < ν) (hp : -1 < p) (hpν : p < ν) :
    ∫ q, |q.1 / √(q.2 / ν)| ^ p ∂((gaussianReal 0 1).prod (gammaMeasure (ν / 2) (1 / 2))) =
      ν ^ (p / 2) * Real.Gamma ((p + 1) / 2) * Real.Gamma ((ν - p) / 2) /
        (√π * Real.Gamma (ν / 2)) := by
  have := isProbabilityMeasure_gammaMeasure (a := ν / 2) (r := 1 / 2) (by positivity) (by norm_num)
  have hae : ∀ᵐ q ∂((gaussianReal 0 1).prod (gammaMeasure (ν / 2) (1 / 2))),
      |q.1 / √(q.2 / ν)| ^ p = |q.1| ^ p * (ν ^ (p / 2) * q.2 ^ (-(p / 2))) :=
    (Measure.quasiMeasurePreserving_snd.ae (ae_pos_gammaMeasure (ν / 2) (1 / 2))).mono fun q hq => by
      rw [abs_div, abs_of_pos (Real.sqrt_pos.2 (div_pos hq hν)), Real.div_rpow (abs_nonneg _)
        (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (div_pos hq hν).le,
        Real.div_rpow hq.le hν.le, div_eq_mul_inv, Real.rpow_neg hq.le]
      field_simp
  rw [integral_congr_ae hae, integral_prod_mul (fun x : ℝ => |x| ^ p)
    (fun v : ℝ => ν ^ (p / 2) * v ^ (-(p / 2))), integral_const_mul,
    integral_abs_rpow_gaussianReal hp, integral_rpow_gammaMeasure (by positivity) (by norm_num)
      (by linarith)]
  have h1 : (1 / 2 : ℝ) ^ (-(p / 2)) = 2 ^ (p / 2) := by
    rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
  rw [h1, show ν / 2 + -(p / 2) = (ν - p) / 2 by ring]
  have hG : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h2 : (0 : ℝ) < 2 ^ (p / 2) := by positivity
  field_simp

/-- **The variance of Student's `t` law**: `E T² = ν/(ν − 2)` for `ν > 2`. -/
theorem integral_sq_student {ν : ℝ} (hν : 2 < ν) :
    ∫ q, (q.1 / √(q.2 / ν)) ^ 2 ∂((gaussianReal 0 1).prod (gammaMeasure (ν / 2) (1 / 2))) =
      ν / (ν - 2) := by
  have h := integral_abs_rpow_student (by linarith : (0 : ℝ) < ν) (p := 2) (by norm_num) hν
  simp only [Real.rpow_two, sq_abs] at h
  have e1 : Real.Gamma ((2 + 1) / 2) = √π / 2 := by
    rw [show (2 + 1) / 2 = (1 : ℝ) / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have e2 : Real.Gamma (ν / 2) = (ν - 2) / 2 * Real.Gamma ((ν - 2) / 2) := by
    rw [show ν / 2 = (ν - 2) / 2 + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hG : 0 < Real.Gamma ((ν - 2) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  rw [h, e1, e2, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  have : ν - 2 ≠ 0 := by linarith
  field_simp

/-- **The moments of the Fisher–Snedecor `F` law**: for `F = (U/m)/(V/n)` with independent
`U ~ χ²_m`, `V ~ χ²_n`, `E Fᵖ = (n/m)ᵖ Γ(m/2 + p) Γ(n/2 − p)/(Γ(m/2) Γ(n/2))`, `−m/2 < p < n/2`. -/
theorem integral_rpow_fisher {m n p : ℝ} (hm : 0 < m) (hn : 0 < n) (hpm : -(m / 2) < p)
    (hpn : p < n / 2) :
    ∫ q, ((q.1 / m) / (q.2 / n)) ^ p ∂((gammaMeasure (m / 2) (1 / 2)).prod
        (gammaMeasure (n / 2) (1 / 2))) =
      (n / m) ^ p * Real.Gamma (m / 2 + p) * Real.Gamma (n / 2 - p) /
        (Real.Gamma (m / 2) * Real.Gamma (n / 2)) := by
  have := isProbabilityMeasure_gammaMeasure (a := m / 2) (r := 1 / 2) (by positivity) (by norm_num)
  have := isProbabilityMeasure_gammaMeasure (a := n / 2) (r := 1 / 2) (by positivity) (by norm_num)
  have hae : ∀ᵐ q ∂((gammaMeasure (m / 2) (1 / 2)).prod (gammaMeasure (n / 2) (1 / 2))),
      ((q.1 / m) / (q.2 / n)) ^ p = ((n / m) ^ p * q.1 ^ p) * q.2 ^ (-p) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_pos_gammaMeasure (m / 2) (1 / 2)),
      Measure.quasiMeasurePreserving_snd.ae (ae_pos_gammaMeasure (n / 2) (1 / 2))] with q h1 h2
    rw [show (q.1 / m) / (q.2 / n) = (n / m) * q.1 * q.2⁻¹ by field_simp,
      Real.mul_rpow (by positivity) (inv_nonneg.2 h2.le), Real.mul_rpow (by positivity) h1.le,
      Real.inv_rpow h2.le, Real.rpow_neg h2.le]
  rw [integral_congr_ae hae, integral_prod_mul (fun x : ℝ => (n / m) ^ p * x ^ p)
    (fun v : ℝ => v ^ (-p)), integral_const_mul,
    integral_rpow_gammaMeasure (by positivity) (by norm_num) hpm,
    integral_rpow_gammaMeasure (by positivity) (by norm_num) (by linarith)]
  have hA : 0 < Real.Gamma (m / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hB : 0 < Real.Gamma (n / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : (0 : ℝ) < (1 / 2) ^ p := by positivity
  rw [show n / 2 + -p = n / 2 - p by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  field_simp

/-- **The mean of the `F` law**: `E F = n/(n − 2)` for `n > 2`. -/
theorem integral_fisher {m n : ℝ} (hm : 0 < m) (hn : 2 < n) :
    ∫ q, (q.1 / m) / (q.2 / n) ∂((gammaMeasure (m / 2) (1 / 2)).prod
        (gammaMeasure (n / 2) (1 / 2))) = n / (n - 2) := by
  have h := integral_rpow_fisher hm (by linarith : (0 : ℝ) < n) (p := 1) (by linarith)
    (by linarith)
  simp only [Real.rpow_one] at h
  rw [h, Real.Gamma_add_one (by positivity), show n / 2 = (n / 2 - 1) + 1 by ring,
    Real.Gamma_add_one (by linarith), show n / 2 - 1 + 1 - 1 = n / 2 - 1 by ring]
  have hA : 0 < Real.Gamma (m / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hB : 0 < Real.Gamma (n / 2 - 1) := Real.Gamma_pos_of_pos (by linarith)
  have : n - 2 ≠ 0 := by linarith
  field_simp

/-- `B(a + 1, b) = a/(a + b) · B(a, b)`. -/
theorem beta_add_one_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    beta (a + 1) b = a / (a + b) * beta a b := by
  have h1 : 0 < Real.Gamma (a + b) := Real.Gamma_pos_of_pos (by linarith)
  simp only [beta]
  rw [Real.Gamma_add_one ha.ne', show a + 1 + b = (a + b) + 1 by ring,
    Real.Gamma_add_one (by linarith)]
  have : a + b ≠ 0 := by linarith
  field_simp

/-- **Laplace's rule of succession**: with a uniform prior on the success probability `x`, after `k`
successes in `n` trials the posterior mean of `x` is
`∫ x · xᵏ (1 − x)ⁿ⁻ᵏ dx / ∫ xᵏ (1 − x)ⁿ⁻ᵏ dx = (k + 1)/(n + 2)`. -/
theorem rule_of_succession {n k : ℕ} (hk : k ≤ n) :
    (∫ x, x * (x ^ k * (1 - x) ^ (n - k)) ∂(betaMeasure 1 1)) /
        ∫ x, x ^ k * (1 - x) ^ (n - k) ∂(betaMeasure 1 1) = (k + 1) / (n + 2) := by
  have e1 : ∫ x, x * (x ^ k * (1 - x) ^ (n - k)) ∂(betaMeasure 1 1) =
      beta (1 + ((k + 1 : ℕ) : ℝ)) (1 + ((n - k : ℕ) : ℝ)) / beta 1 1 := by
    rw [← integral_rpow_mul_one_sub_rpow_betaMeasure one_pos one_pos (by positivity) (by positivity)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Real.rpow_natCast]
    ring
  have e2 : ∫ x, x ^ k * (1 - x) ^ (n - k) ∂(betaMeasure 1 1) =
      beta (1 + (k : ℝ)) (1 + ((n - k : ℕ) : ℝ)) / beta 1 1 := by
    rw [← integral_rpow_mul_one_sub_rpow_betaMeasure one_pos one_pos (by positivity) (by positivity)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Real.rpow_natCast]
  rw [e1, e2, show (1 : ℝ) + ((k + 1 : ℕ) : ℝ) = (1 + k) + 1 by push_cast; ring,
    beta_add_one_left (by positivity) (by positivity)]
  have hb1 : 0 < beta 1 1 := beta_pos one_pos one_pos
  rw [Nat.cast_sub hk]
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hb : 0 < beta (1 + (k : ℝ)) (1 + ((n : ℝ) - k)) := beta_pos (by positivity) (by linarith)
  field_simp
  ring

/-- **A law on a bounded interval is determined by its moments**: if `ν` lives on `[−M, M]` and a
probability measure `μ` with all moments has the moments of `ν`, then `μ = ν`; `e^{sx}` is bounded on
`[−M, M]`, so the determinacy criterion `eq_of_integral_pow_eq` applies (in contrast with the lognormal law,
`lognormal_not_determined_by_moments`). -/
theorem eq_of_integral_pow_eq_of_bounded {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {M : ℝ} (hν : ∀ᵐ x ∂ν, |x| ≤ M)
    (hμk : ∀ k : ℕ, Integrable (fun x => x ^ k) μ) (h : ∀ k : ℕ, ∫ x, x ^ k ∂μ = ∫ x, x ^ k ∂ν) :
    μ = ν := by
  have hνk : ∀ k : ℕ, Integrable (fun x => x ^ k) ν := fun k =>
    (integrable_const (M ^ k)).mono' (by fun_prop) (hν.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) hx k)
  refine eq_of_integral_pow_eq (fun s => ?_) hμk hνk h
  refine (integrable_const (rexp (|s| * M))).mono' (by fun_prop) (hν.mono fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc s * x ≤ |s * x| := le_abs_self _
    _ = |s| * |x| := abs_mul s x
    _ ≤ |s| * M := mul_le_mul_of_nonneg_left hx (abs_nonneg s)

/-- **The mean of the positive part of a standard Gaussian**: `E max(X, 0) = 1/√(2π)`, as
`max(x, 0) = (x + |x|)/2`, `E X = 0` and `E|X| = √(2/π)`. -/
theorem integral_max_zero_gaussianReal : ∫ x, max x 0 ∂(gaussianReal 0 1) = 1 / √(2 * π) := by
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have e : (fun x : ℝ => max x 0) = fun x => (1 / 2 : ℝ) * (x + |x|) := by
    funext x
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  rw [e, integral_const_mul, integral_add hi hi.abs, integral_id_gaussianReal,
    integral_abs_gaussianReal, zero_add, Real.sqrt_div' _ Real.pi_pos.le,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hπ : (0 : ℝ) < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  exact Real.sq_sqrt (by norm_num)

/-- **The mean of the chi law**: for `χ²ₙ₊₁`, the law of a sum of `n + 1` squares of independent
standard Gaussians, `E √χ²ₙ₊₁ = √2 Γ((n + 2)/2)/Γ((n + 1)/2)`. -/
theorem integral_sqrt_iterate_conv_map_sq_gaussianReal (n : ℕ) :
    ∫ x, √x ∂((fun μ => μ ∗ (gaussianReal 0 1).map (fun x => x ^ 2))^[n]
      ((gaussianReal 0 1).map (fun x => x ^ 2))) =
      √2 * Real.Gamma (((n : ℝ) + 2) / 2) / Real.Gamma (((n : ℝ) + 1) / 2) := by
  rw [iterate_conv_map_sq_gaussianReal]
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow_gammaMeasure (by positivity) (by norm_num) (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)]
  rw [show ((n : ℝ) + 1) / 2 + 1 / 2 = ((n : ℝ) + 2) / 2 by ring,
    Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
  have hG : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : (0 : ℝ) < 2 ^ (1 / 2 : ℝ) := by positivity
  field_simp

/-- **The mean of the Maxwell law**: the length of a standard Gaussian vector in `ℝ³` has mean
`E √(X² + Y² + Z²) = 2√(2/π)`, through `χ²₃`. -/
theorem integral_sqrt_maxwell :
    ∫ x, √x ∂((fun μ => μ ∗ (gaussianReal 0 1).map (fun x => x ^ 2))^[2]
      ((gaussianReal 0 1).map (fun x => x ^ 2))) = 2 * √(2 / π) := by
  have g2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have g32 : Real.Gamma (3 / 2) = √π / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [integral_sqrt_iterate_conv_map_sq_gaussianReal,
    show (((2 : ℕ) : ℝ) + 2) / 2 = 2 by norm_num, show (((2 : ℕ) : ℝ) + 1) / 2 = 3 / 2 by norm_num,
    g2, g32, Real.sqrt_div' _ Real.pi_pos.le]
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp

/-- **An exponential clock against a gamma time**: `P(W < X) = E e^{−rW} = (s/(r + s))ᵃ` for
independent `W ~ Γ(a, s)` and `X ~ Exp(r)`, by Fubini, `P(X > w) = e^{−rw}` and the Laplace
transform of the gamma law. For `a = n` it is the chance that `n` arrivals of a Poisson process of
rate `s` come before a competing exponential clock of rate `r`. -/
theorem measureReal_prod_gammaMeasure_lt_expMeasure {a r s : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hs : 0 < s) :
    ((gammaMeasure a s).prod (expMeasure r)).real {q : ℝ × ℝ | q.1 < q.2} = (s / (r + s)) ^ a := by
  have := isProbabilityMeasure_gammaMeasure ha hs
  have := isProbabilityMeasure_expMeasure hr
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} := measurableSet_lt measurable_fst measurable_snd
  have hi : Integrable ({q : ℝ × ℝ | q.1 < q.2}.indicator (1 : ℝ × ℝ → ℝ))
      ((gammaMeasure a s).prod (expMeasure r)) := (integrable_const (1 : ℝ)).indicator hS
  rw [← integral_indicator_one hS, integral_prod _ hi]
  have hin : ∀ w, ∫ x, {q : ℝ × ℝ | q.1 < q.2}.indicator 1 (w, x) ∂(expMeasure r) =
      (expMeasure r).real (Ioi w) := fun w => by
    rw [← integral_indicator_one measurableSet_Ioi]
    congr 1
  simp_rw [hin]
  rw [integral_congr_ae ((ae_pos_gammaMeasure a s).mono fun w hw =>
    measureReal_expMeasure_Ioi hr hw.le)]
  have h := integral_exp_mul_gammaMeasure (a := a) (r := s) (s := -r) ha hs (by linarith)
  simp_rw [show ∀ w : ℝ, -(r * w) = -r * w from fun w => by ring]
  rw [h, show 1 - -r / s = (r + s) / s by field_simp; ring, Real.rpow_neg (by positivity),
    ← Real.inv_rpow (by positivity), inv_div]


/-- **The mean distance of two exponential times**: `E|X − Y| = 1/r` for independent
`X, Y ~ Exp(r)`, by `|x − y| = x + y − 2 min(x, y)`, the means `1/r` of `X` and `Y` and the law
`Exp(2r)` of `min(X, Y)`. -/
theorem integral_abs_sub_prod_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ q, |q.1 - q.2| ∂((expMeasure r).prod (expMeasure r)) = 1 / r := by
  have := isProbabilityMeasure_expMeasure hr
  have hid : Integrable (fun x : ℝ => x) (expMeasure r) := by
    have h := integrable_rpow_gammaMeasure (b := 1) (r := r) (p := 1) one_pos hr (by norm_num)
    unfold expMeasure
    simpa only [Real.rpow_one] using h
  have h1 : Integrable (fun q : ℝ × ℝ => q.1) ((expMeasure r).prod (expMeasure r)) :=
    hid.comp_fst _
  have h2 : Integrable (fun q : ℝ × ℝ => q.2) ((expMeasure r).prod (expMeasure r)) :=
    hid.comp_snd _
  have hmap := map_min_prod_expMeasure hr hr
  have hm : Integrable (fun q : ℝ × ℝ => min q.1 q.2) ((expMeasure r).prod (expMeasure r)) := by
    have hid' : Integrable (fun x : ℝ => x) (expMeasure (r + r)) := by
      have h := integrable_rpow_gammaMeasure (b := 1) (r := r + r) (p := 1) one_pos (by linarith)
        (by norm_num)
      unfold expMeasure
      simpa only [Real.rpow_one] using h
    rw [← hmap] at hid'
    exact (integrable_map_measure aestronglyMeasurable_id
      (measurable_fst.min measurable_snd).aemeasurable).1 hid'
  have hmin : ∫ q, min q.1 q.2 ∂((expMeasure r).prod (expMeasure r)) = 1 / (r + r) := by
    rw [← (integral_id_expMeasure (by linarith : 0 < r + r)).1, ← hmap]
    exact (integral_map (measurable_fst.min measurable_snd).aemeasurable
      aestronglyMeasurable_id).symm
  have habs : (fun q : ℝ × ℝ => |q.1 - q.2|) = fun q => q.1 + q.2 - 2 * min q.1 q.2 := by
    ext q
    rcases le_total q.1 q.2 with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  rw [habs, integral_sub (f := fun q : ℝ × ℝ => q.1 + q.2) (h1.add h2) (hm.const_mul 2),
    integral_add h1 h2, integral_const_mul,
    hmin, integral_fun_fst (f := fun x : ℝ => x), integral_fun_snd (f := fun x : ℝ => x),
    (integral_id_expMeasure hr).1]
  simp only [probReal_univ, one_smul]
  field_simp
  ring


/-- `E e^{−cY} = s/(s + c)` for `Y ~ Exp(s)`, `c ≥ 0`. -/
theorem integral_exp_neg_mul_expMeasure {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) :
    ∫ y, rexp (-(c * y)) ∂(expMeasure s) = s / (s + c) := by
  have h := integral_exp_mul_gammaMeasure (a := 1) (r := s) (s := -c) one_pos hs (by linarith)
  simp_rw [show ∀ y : ℝ, -(c * y) = -c * y from fun y => by ring]
  rw [expMeasure, h, Real.rpow_neg_one, show 1 - -c / s = (s + c) / s by field_simp; ring, inv_div]

/-- **The order of three exponential clocks**: `P(X < Y < Z) = r/(r + s + t) · s/(s + t)` for
independent `X ~ Exp(r)`, `Y ~ Exp(s)`, `Z ~ Exp(t)`: by Fubini over `X` and then `Z`, it is
`∫ (1 − e^{−ry}) e^{−ty} dExp(s)(y) = s/(s + t) − s/(r + s + t)`. -/
theorem measureReal_prod_expMeasure_lt_lt {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    ((expMeasure r).prod ((expMeasure s).prod (expMeasure t))).real
      {q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ q.2.1 < q.2.2} = r / (r + s + t) * (s / (s + t)) := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure hs
  have := isProbabilityMeasure_expMeasure ht
  set S := {q : ℝ × ℝ × ℝ | q.1 < q.2.1 ∧ q.2.1 < q.2.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd))
  have hi : Integrable (S.indicator (1 : ℝ × ℝ × ℝ → ℝ))
      ((expMeasure r).prod ((expMeasure s).prod (expMeasure t))) :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [← integral_indicator_one hS, integral_prod_symm _ hi]
  set T := {w : ℝ × ℝ | w.1 < w.2}
  have hT : MeasurableSet T := measurableSet_lt measurable_fst measurable_snd
  set f : ℝ → ℝ := fun y => (expMeasure r).real (Iio y)
  have hf : Measurable f := (Monotone.measurable fun a b hab =>
    measureReal_mono (Iio_subset_Iio hab))
  have hin : ∀ w : ℝ × ℝ, ∫ x, S.indicator 1 (x, w) ∂(expMeasure r) =
      T.indicator (fun w => f w.1) w := fun w => by
    by_cases h : w.1 < w.2
    · rw [indicator_of_mem (show w ∈ T from h)]
      change _ = (expMeasure r).real (Iio w.1)
      rw [← integral_indicator_one measurableSet_Iio]
      congr 1
      ext x
      simp only [S, indicator, mem_ofPred_eq, mem_Iio, h, and_true, Pi.one_apply]
    · rw [indicator_of_notMem (show w ∉ T from h)]
      have : ∀ x, S.indicator (1 : ℝ × ℝ × ℝ → ℝ) (x, w) = 0 := fun x =>
        indicator_of_notMem (fun hx => h hx.2) _
      simp_rw [this, integral_zero]
  simp_rw [hin]
  have hgi : Integrable (T.indicator fun w : ℝ × ℝ => f w.1)
      ((expMeasure s).prod (expMeasure t)) := by
    refine ((integrable_const (1 : ℝ)).mono' ?_ ?_).indicator hT
    · exact (hf.comp measurable_fst).aestronglyMeasurable
    · exact Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one
  rw [integral_prod _ hgi]
  have hin2 : ∀ y, ∫ z, T.indicator (fun w : ℝ × ℝ => f w.1) (y, z) ∂(expMeasure t) =
      f y * (expMeasure t).real (Ioi y) := fun y => by
    rw [← smul_eq_mul, ← integral_indicator_one measurableSet_Ioi, ← integral_smul]
    congr 1
    ext z
    by_cases h : y < z
    · simp [T, indicator, h]
    · simp [T, indicator, h]
  simp_rw [hin2]
  have hpos : ∀ᵐ y ∂(expMeasure s), 0 ≤ y := by
    have h := ae_pos_gammaMeasure 1 s
    unfold expMeasure
    exact h.mono fun y hy => hy.le
  rw [integral_congr_ae (hpos.mono fun y hy => show f y * (expMeasure t).real (Ioi y) =
      rexp (-(t * y)) - rexp (-((r + t) * y)) by
    simp only [f]
    rw [measureReal_expMeasure_Iio hr hy, measureReal_expMeasure_Ioi ht hy, sub_mul, one_mul,
      ← Real.exp_add]
    ring_nf)]
  have hb : ∀ c : ℝ, 0 ≤ c → Integrable (fun y => rexp (-(c * y))) (expMeasure s) := fun c hc =>
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (hpos.mono fun y hy => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      nlinarith)
  rw [integral_sub (hb t ht.le) (hb (r + t) (by linarith)), integral_exp_neg_mul_expMeasure hs ht.le,
    integral_exp_neg_mul_expMeasure hs (by linarith)]
  field_simp
  ring


/-- **The mean logarithm of an exponential time**: `E log X = −γ − log r` for `X ~ Exp(r)`, `γ` the
Euler–Mascheroni constant: `−γ = Γ'(1) = ∫₀^∞ log t e^{−t} dt`, and `X = T/r`, `T ~ Exp(1)`. -/
theorem integral_log_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x, Real.log x ∂(expMeasure r) = -eulerMascheroniConstant - Real.log r := by
  -- the density form
  have hdens : ∫ x, Real.log x ∂(expMeasure r) = r * ∫ x in Ioi 0, Real.log x * rexp (-(r * x)) := by
    unfold expMeasure gammaMeasure
    change ∫ x, Real.log x ∂volume.withDensity
      (fun x => ((gammaPDFReal 1 r x).toNNReal : ℝ≥0∞)) = _
    rw [integral_withDensity_eq_integral_smul (by fun_prop), ← integral_const_mul,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ((Set.countable_singleton (0 : ℝ)).ae_notMem volume |>.mono
      fun x hx0 => ?_)
    beta_reduce
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (gammaPDFReal_nonneg one_pos hr x)]
    by_cases hx : 0 < x
    · simp only [indicator, mem_Ioi, hx, ↓reduceIte, gammaPDFReal, hx.le, Real.rpow_one,
        sub_self, Real.rpow_zero, Real.Gamma_one, div_one, mul_one]
      ring_nf
    · have hx' : x < 0 := lt_of_le_of_ne (not_lt.1 hx) hx0
      simp [indicator, hx, gammaPDFReal, not_le.2 hx']
  rw [hdens]
  -- the substitution `x = t/r`
  have hsub : ∫ x in Ioi 0, Real.log x * rexp (-(r * x)) =
      r⁻¹ * ∫ t in Ioi 0, Real.log (t / r) * rexp (-t) := by
    have h := integral_comp_mul_left_Ioi (fun t => Real.log (t / r) * rexp (-t)) 0 hr
    simp only [mul_zero, smul_eq_mul] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [mul_div_cancel_left₀ _ hr.ne']
  rw [hsub, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hγ := eulerMascheroniConstant_eq_neg_integral_log
  have hi1 : IntegrableOn (fun t => Real.log t * rexp (-t)) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    have := one_half_lt_eulerMascheroniConstant
    intro h0
    rw [h0, neg_zero] at hγ
    linarith
  have hi2 : IntegrableOn (fun t : ℝ => rexp (-t)) (Ioi 0) := integrableOn_exp_neg_Ioi 0
  have hsplit : ∫ t in Ioi 0, Real.log (t / r) * rexp (-t) =
      ∫ t in Ioi 0, (Real.log t * rexp (-t) - Real.log r * rexp (-t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Real.log_div (ne_of_gt ht) hr.ne']
    ring
  rw [hsplit, integral_sub hi1 (hi2.const_mul _), integral_const_mul, integral_exp_neg_Ioi_zero,
    mul_one]
  linarith

/-- **The Kelly criterion**: betting the fraction `f ∈ (−1, 1)` of one's capital on a bet won with
probability `p` and lost with `q = 1 − p`, the capital grows at the mean rate
`p log(1 + f) + q log(1 − f) ≤ log 2 + p log p + q log q`, by `log x ≤ x − 1` at
`x = (1 + f)/(2p)` and `(1 − f)/(2q)`. -/
theorem kelly_le {p q f : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hf1 : -1 < f)
    (hf2 : f < 1) :
    p * Real.log (1 + f) + q * Real.log (1 - f) ≤ Real.log 2 + p * Real.log p + q * Real.log q := by
  have key : ∀ {r x : ℝ}, 0 < r → 0 < x →
      r * Real.log x ≤ r * (Real.log 2 + Real.log r) + x / 2 - r := fun {r x} hr hx => by
    have h := Real.log_le_sub_one_of_pos (div_pos hx (mul_pos two_pos hr))
    rw [Real.log_div hx.ne' (by positivity), Real.log_mul two_ne_zero hr.ne'] at h
    have := mul_le_mul_of_nonneg_left h hr.le
    have e : r * (x / (2 * r) - 1) = x / 2 - r := by
      field_simp
    linarith
  have h1 := key hp (by linarith : 0 < 1 + f)
  have h2 := key hq (by linarith : 0 < 1 - f)
  linear_combination h1 + h2 + (Real.log 2 - 1) * hpq

/-- The Kelly fraction `f = p − q` attains the rate `log 2 + p log p + q log q`. -/
theorem kelly_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    p * Real.log (1 + (p - q)) + q * Real.log (1 - (p - q)) =
      Real.log 2 + p * Real.log p + q * Real.log q := by
  rw [show 1 + (p - q) = 2 * p by linarith, show 1 - (p - q) = 2 * q by linarith,
    Real.log_mul two_ne_zero hp.ne', Real.log_mul two_ne_zero hq.ne']
  linear_combination Real.log 2 * hpq

end CliffordAnalysis
