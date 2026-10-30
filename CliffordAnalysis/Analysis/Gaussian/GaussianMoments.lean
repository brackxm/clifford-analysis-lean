/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.GaussianLogSobolev
public import CliffordAnalysis.Analysis.Gaussian.GaussianTails
public import CliffordAnalysis.Analysis.Gaussian.HermiteIdentities
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma


/-!
# The moments of the Gaussian and the characterizations they give

The moments `∫ xᵏ dγ` of the standard Gaussian, their relation to the Hermite polynomials, and the
characterizations of `γ` through its moments:

* `integral_deriv_eq_integral_id_mul_of_memLp`, `integral_pow_two_mul_gaussianReal`,
  `integral_sub_pow_two_mul_gaussianReal` — Stein's identity for `f`, `f′ ∈ L²(γ)`, so
  `∫ x^{n+2} dγ = (n + 1) ∫ xⁿ dγ` and **the moments** `∫ x^{2k} dγ = (2k − 1)‼`,
  `∫ (x − m)^{2k} dN(m, v) = vᵏ (2k − 1)‼`, the odd ones `0`.
* `integral_abs_rpow_gaussianReal`, `integral_abs_gaussianReal`,
  `integral_abs_sub_rpow_gaussianReal` — **the absolute moments** `∫ |x|ᵖ dγ = 2^{p/2} Γ((p + 1)/2)/√π`,
  `p > −1`, so `∫ |x| dγ = √(2/π)`, and `∫ |x − m|ᵖ dN(m, v) = v^{p/2} 2^{p/2} Γ((p + 1)/2)/√π`.
* `integral_abs_sub_prod_gaussianReal`, `integral_max_prod_gaussianReal` — for independent
  standard Gaussians, `E|X − Y| = 2/√π` and `E max(X, Y) = 1/√π`, with `E max(X, Y)² = 1`, so
  `Var max(X, Y) = 1 − 1/π` (`integral_max_sq_prod_gaussianReal`); and **`E max(X, Y, Z) = 3/(2√π)`** for
  three (`integral_max_three_gaussianReal`), `max − min` being half the sum of the three distances.
* `gammaPDFReal_half_sq_mul`, `map_sq_gaussianReal` — **the square of a standard Gaussian is
  `χ²₁ = Γ(½, ½)`**, by the substitution `u = x²` in its distribution function.
* `integral_rpow_mul_sub_rpow`, `lconvolution_gammaPDF`, `gammaMeasure_conv_gammaMeasure`,
  `iterate_conv_map_sq_gaussianReal` — the Beta integral
  `∫_0^x y^{a−1} (x − y)^{b−1} dy = x^{a+b−1} Γ(a) Γ(b)/Γ(a + b)`, so **the gamma laws form a
  convolution semigroup**, `Γ(a, r) ∗ Γ(b, r) = Γ(a + b, r)`, and **`χ²ₙ = Γ(n/2, ½)`**: the
  `n`-fold convolution of the law of `X²` is the gamma law of shape `n/2`; with the moments
  `∫ xᵖ dΓ(a, r) = Γ(a + p)/(Γ(a) rᵖ)`, `p > −a` (`integral_rpow_gammaMeasure`,
  `integral_id_gammaMeasure`, `integral_sq_gammaMeasure`), `χ²ₙ` has mean `n` and variance `2n`
  (`integral_id_iterate_conv_map_sq_gaussianReal`, `variance_iterate_conv_map_sq_gaussianReal`).
* `integral_exp_mul_gammaMeasure`, `measureReal_gammaMeasure_Ici_le` — the moment generating
  function `∫ e^{sx} dΓ(a, r) = (1 − s/r)^{−a}`, `s < r`, and **the Chernoff bound**
  `Γ(a, r)[t, ∞) ≤ (rt/a)^a e^{a − rt}` for `t ≥ a/r`, and the same bound for `Γ(a, r)(−∞, t]`,
  `0 < t ≤ a/r` (`measureReal_gammaMeasure_Iic_le`).
* `measureReal_chiSq_le`, `measureReal_chiSq_le_lower` — **the concentration of `χ²ₙ`**:
  `χ²ₙ[n(1 + ε), ∞) ≤ ((1 + ε) e^{−ε})^{n/2}` and `χ²ₙ(−∞, n(1 − ε)] ≤ ((1 − ε) e^{ε})^{n/2}`.
* `prod_gaussianReal_eq_withDensity`, `integral_mul_exp_neg_sq_div_two`,
  `map_sq_add_sq_prod_gaussianReal` — **the sum of the squares of two independent standard
  Gaussians is exponential of rate `½`** (`χ²₂`), `γ ⊗ γ{x² + y² ≤ t} = 1 − e^{−t/2}`, by polar
  coordinates, so the Rayleigh law has mean `E √(X² + Y²) = √(π/2)`
  (`integral_sqrt_sq_add_sq_prod_gaussianReal`).
* `pow_eq_sum_moment_mul_hermite`, `pow_eq_sum_hermite` — **the inverse expansion**
  `xⁿ = ∑_k C(n, 2k) (2k − 1)‼ Heₙ₋₂ₖ(x)`, by integrating the Appell formula against `γ`.
* `integral_add_mul_I_pow` — **`Heₙ(x) = ∫ (x + i y)ⁿ dγ(y)`**, by the moments and the explicit
  formula.
* `lintegral_cosh_mul_eq_tsum`, `eq_of_integral_pow_eq`, `eq_gaussianReal_of_moments` — **the
  Gaussian is determined by its moments**: a probability measure with the moments of a measure `ν`
  with all exponential moments is `ν`, through the moment series of `cosh(sx)`, dominated
  convergence for the moment generating functions, and their uniqueness theorem.
* `eq_gaussianReal_of_integral_pow_add_two`, `integrable_aeval_of_integrable_pow`,
  `eq_gaussianReal_of_integral_hermite` — so `γ` is the only probability measure with all moments
  satisfying Stein's identity on the powers, and the only one with `∫ Heₙ dμ = 0` for all `n ≥ 1`.
* `eq_gaussianReal_of_ornsteinUhlenbeck_invariant` — **`γ` is the only invariant probability
  measure of the Ornstein–Uhlenbeck semigroup** with all moments, as `Pₜ Heₙ = e^{−nt} Heₙ`.
* `sqrt_two_pow_mul_integral_pow_of_map_eq`, `eq_gaussianReal_of_map_add_div_sqrt_two` —
  **Pólya's characterization**: a probability measure with all moments, `∫ x² dμ = 1` and invariant
  under `(X + Y)/√2` is `γ`, as `(√2)ᵏ mₖ = ∑_j C(k, j) mⱼ mₖ₋ⱼ` fixes every moment.
* `integral_pow_of_map_eq`, `eq_gaussianReal_of_map_eq` — the same for invariance under `aX + bY`,
  `a, b > 0`, `a² + b² = 1`, since `aᵏ + bᵏ < 1` for `k ≥ 3`.
* `charFun_map_prod_add`, `eq_mul_of_add_of_continuous`, `exists_eq_gaussianReal_of_map_eq` —
  **the Herschel–Maxwell characterization**, without moments: a probability measure invariant
  under `aX + bY` for all `a² + b² = 1` is `N(0, v)`, its characteristic function `ψ` being real,
  even and `≥ 0` with `ψ(s) ψ(u) = ψ(√(s² + u²))`, so that Cauchy's equation on `[0, ∞)`
  (`eq_mul_of_add_of_continuous`) makes `log ψ(√x)` linear.
* `charFunDual_prod_gaussianReal`, `map_rotation_prod_gaussianReal` — conversely **`γ ⊗ γ` is
  rotation invariant**, its characteristic function on `ℝ²` being `exp(−|ξ|²/2)`.

Classical; the exponential, gamma, Poisson, geometric, Cauchy and Beta laws built on these are in
`Analysis/Classical/ClassicalLaws.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real ProbabilityTheory Filter Topology Set Complex Polynomial
open scoped NNReal Nat ENNReal

namespace CliffordAnalysis

local notation "γ" => gaussianReal 0 1

/-- **Stein's identity in `L²(γ)`**: `∫ f′ dγ = ∫ x f dγ` for differentiable `f` with `f`,
`f′ ∈ L²(γ)`. -/
theorem integral_deriv_eq_integral_id_mul_of_memLp {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hf : MemLp f 2 γ) (hf' : MemLp f' 2 γ) :
    ∫ x, f' x ∂γ = ∫ x, x * f x ∂γ := by
  simpa [hermite_zero, hermite_one] using integral_aeval_hermite_mul_deriv hd hf hf' 0

/-- `∫ x^{n+2} dγ = (n + 1) ∫ xⁿ dγ`. -/
theorem integral_pow_add_two_gaussianReal (n : ℕ) :
    ∫ x, x ^ (n + 2) ∂γ = (n + 1) * ∫ x, x ^ n ∂γ := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := fun x => by
    simpa using hasDerivAt_pow (n + 1) x
  have hm : ∀ k : ℕ, MemLp (fun x : ℝ => x ^ k) 2 γ := fun k => by
    simpa using memLp_aeval_gaussianReal (X ^ k)
  have h := integral_deriv_eq_integral_id_mul_of_memLp hd (hm _) ((hm n).const_mul _)
  rw [integral_const_mul] at h
  push_cast at h
  rw [h]
  congr 1; funext x; ring

/-- **The moments of the standard Gaussian**: `∫ x^{2k} dγ = (2k − 1)‼`. -/
theorem integral_pow_two_mul_gaussianReal (k : ℕ) : ∫ x, x ^ (2 * k) ∂γ = ((2 * k - 1)‼ : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, integral_pow_add_two_gaussianReal, ih]
    rcases k with _ | k
    · simp
    · rw [show 2 * (k + 1) + 2 - 1 = (2 * k + 1) + 2 by omega, Nat.doubleFactorial_add_two,
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      push_cast; ring

/-- The odd moments of the standard Gaussian vanish: `∫ x^{2k+1} dγ = 0`. -/
theorem integral_pow_two_mul_add_one_gaussianReal (k : ℕ) : ∫ x, x ^ (2 * k + 1) ∂γ = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, integral_pow_add_two_gaussianReal, ih,
      mul_zero]

/-- **The central moments of `N(m, v)`**: `∫ (x − m)^{2k} dN(m, v) = v^k (2k − 1)‼`. -/
theorem integral_sub_pow_two_mul_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    ∫ x, (x - m) ^ (2 * k) ∂(gaussianReal m v) = (v : ℝ) ^ k * ((2 * k - 1)‼ : ℕ) := by
  rw [integral_gaussianReal_eq (h := fun x => (x - m) ^ (2 * k)) (by fun_prop)]
  simp_rw [add_sub_cancel_left, mul_pow]
  rw [integral_const_mul, integral_pow_two_mul_gaussianReal, pow_mul, Real.sq_sqrt v.coe_nonneg]

/-- The odd central moments of `N(m, v)` vanish. -/
theorem integral_sub_pow_two_mul_add_one_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    ∫ x, (x - m) ^ (2 * k + 1) ∂(gaussianReal m v) = 0 := by
  rw [integral_gaussianReal_eq (h := fun x => (x - m) ^ (2 * k + 1)) (by fun_prop)]
  simp_rw [add_sub_cancel_left, mul_pow]
  rw [integral_const_mul, integral_pow_two_mul_add_one_gaussianReal, mul_zero]

/-- **The absolute moments of the Gaussian**: `∫ |x|ᵖ dγ = 2^{p/2} Γ((p + 1)/2)/√π` for `p > −1`. -/
theorem integral_abs_rpow_gaussianReal {p : ℝ} (hp : -1 < p) :
    ∫ x, |x| ^ p ∂γ = 2 ^ (p / 2) * Real.Gamma ((p + 1) / 2) / √π := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have e : ∀ x : ℝ, gaussianPDFReal 0 1 x * |x| ^ p =
      (fun y => (√(2 * π))⁻¹ * (y ^ p * rexp (-(1 / 2) * y ^ 2))) |x| := fun x => by
    simp only [gaussianPDFReal_zero_one, sq_abs]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  simp_rw [e]
  rw [integral_comp_abs (f := fun y => (√(2 * π))⁻¹ * (y ^ p * rexp (-(1 / 2) * y ^ 2))),
    integral_const_mul]
  have h := integral_rpow_mul_exp_neg_mul_rpow two_pos hp (by norm_num : (0 : ℝ) < 1 / 2)
  simp only [Real.rpow_two] at h
  rw [h]
  have h1 : (1 / 2 : ℝ) ^ (-(p + 1) / 2) = 2 ^ (p / 2) * √2 := by
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_div, neg_neg,
      Real.sqrt_eq_rpow, ← Real.rpow_add two_pos]
    ring_nf
  have h2 : √(2 * π) = √2 * √π := Real.sqrt_mul zero_le_two π
  have h3 : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have h4 : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [h1, h2]
  field_simp

/-- **The mean absolute deviation of the Gaussian**: `∫ |x| dγ = √(2/π)`. -/
theorem integral_abs_gaussianReal : ∫ x, |x| ∂γ = √(2 / π) := by
  have h := integral_abs_rpow_gaussianReal (p := 1) (by norm_num)
  simp only [Real.rpow_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one, mul_one] at h
  rw [h, Real.sqrt_div zero_le_two, Real.sqrt_eq_rpow 2]

/-- **The absolute central moments of `N(m, v)`**: `∫ |x − m|ᵖ dN(m, v) = v^{p/2} 2^{p/2} Γ((p + 1)/2)/√π`
for `p > −1`. -/
theorem integral_abs_sub_rpow_gaussianReal (m : ℝ) (v : ℝ≥0) {p : ℝ} (hp : -1 < p) :
    ∫ x, |x - m| ^ p ∂(gaussianReal m v) =
      (v : ℝ) ^ (p / 2) * (2 ^ (p / 2) * Real.Gamma ((p + 1) / 2) / √π) := by
  rw [integral_gaussianReal_eq (h := fun x => |x - m| ^ p) (by fun_prop)]
  simp_rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _)]
  rw [integral_const_mul, integral_abs_rpow_gaussianReal hp, Real.sqrt_eq_rpow,
    ← Real.rpow_mul v.coe_nonneg]
  ring_nf

/-- **The mean distance of two independent standard Gaussians**: `E|X − Y| = 2/√π`, as
`(X − Y)/√2` is standard Gaussian. -/
theorem integral_abs_sub_prod_gaussianReal : ∫ q, |q.1 - q.2| ∂((γ).prod γ) = 2 / √π := by
  have h2 : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hab : (1 / √2) ^ 2 + (-(1 / √2)) ^ 2 = 1 := by
    rw [neg_sq, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hmap := map_prod_gaussianReal hab
  have e : ∀ q : ℝ × ℝ, |q.1 - q.2| = √2 * |1 / √2 * q.1 + -(1 / √2) * q.2| := fun q => by
    rw [show 1 / √2 * q.1 + -(1 / √2) * q.2 = (q.1 - q.2) / √2 by ring, abs_div,
      abs_of_pos (Real.sqrt_pos.2 two_pos)]
    field_simp
  simp_rw [e]
  rw [integral_const_mul]
  have := integral_map (f := fun z : ℝ => |z|)
    (by fun_prop : AEMeasurable (fun q : ℝ × ℝ => 1 / √2 * q.1 + -(1 / √2) * q.2) ((γ).prod γ))
    (by fun_prop)
  rw [hmap] at this
  rw [← this, integral_abs_gaussianReal, Real.sqrt_div zero_le_two]
  have hpi : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp
  rw [Real.sq_sqrt zero_le_two]

/-- **The mean of the larger of two independent standard Gaussians**: `E max(X, Y) = 1/√π`, from
`max(x, y) = (x + y + |x − y|)/2`. -/
theorem integral_max_prod_gaussianReal : ∫ q, max q.1 q.2 ∂((γ).prod γ) = 1 / √π := by
  have hi : ∀ {a b : ℝ}, a ^ 2 + b ^ 2 = 1 →
      Integrable (fun q : ℝ × ℝ => a * q.1 + b * q.2) ((γ).prod γ) ∧
        ∫ q, (a * q.1 + b * q.2) ∂((γ).prod γ) = 0 := fun {a b} hab => by
    have hmap := map_prod_gaussianReal hab
    have hid : Integrable (fun z : ℝ => z) γ := by
      have := memLp_id_gaussianReal (μ := 0) (v := 1) 1
      exact (memLp_one_iff_integrable.1 this)
    refine ⟨?_, ?_⟩
    · have := (integrable_map_measure (f := fun q : ℝ × ℝ => a * q.1 + b * q.2)
        (g := fun z : ℝ => z) (by rw [hmap]; exact hid.aestronglyMeasurable) (by fun_prop)).1
        (by rw [hmap]; exact hid)
      exact this
    · rw [← integral_map (f := fun z : ℝ => z)
        (by fun_prop : AEMeasurable (fun q : ℝ × ℝ => a * q.1 + b * q.2) ((γ).prod γ))
        (by rw [hmap]; exact hid.aestronglyMeasurable), hmap, integral_id_gaussianReal]
  obtain ⟨i1, e1⟩ := hi (a := 1) (b := 0) (by norm_num)
  obtain ⟨i2, e2⟩ := hi (a := 0) (b := 1) (by norm_num)
  simp only [one_mul, zero_mul, add_zero, zero_add] at i1 e1 i2 e2
  have i3 : Integrable (fun q : ℝ × ℝ => |q.1 - q.2|) ((γ).prod γ) := (i1.sub i2).abs
  have e : ∀ q : ℝ × ℝ, max q.1 q.2 = (q.1 + q.2 + |q.1 - q.2|) / 2 := fun q => by
    rcases le_total q.1 q.2 with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp_rw [e]
  have i12 : Integrable (fun q : ℝ × ℝ => q.1 + q.2) ((γ).prod γ) := i1.add i2
  rw [integral_div, integral_add i12 i3, integral_add i1 i2, e1, e2,
    integral_abs_sub_prod_gaussianReal]
  ring

/-- **The variance of the larger of two independent standard Gaussians**: `E max(X, Y)² = 1`, so
`Var max(X, Y) = 1 − 1/π`; `max(x, y)² = (x² + y²)/2 + (x + y)|x − y|/2`, and the last term is odd
under `(x, y) ↦ (−x, −y)`, which preserves `γ ⊗ γ`. -/
theorem integral_max_sq_prod_gaussianReal :
    ∫ q, max q.1 q.2 ^ 2 ∂((γ).prod γ) = 1 ∧
      ∫ q, max q.1 q.2 ^ 2 ∂((γ).prod γ) - (∫ q, max q.1 q.2 ∂((γ).prod γ)) ^ 2 = 1 - 1 / π := by
  have hX : MemLp (fun x : ℝ => x) 2 γ := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    exact this
  have h1 : MemLp (fun q : ℝ × ℝ => q.1) 2 ((γ).prod γ) := hX.comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (fun q : ℝ × ℝ => q.2) 2 ((γ).prod γ) := hX.comp_measurePreserving measurePreserving_snd
  have hx2 : ∫ q, q.1 ^ 2 ∂((γ).prod γ) = 1 := by
    rw [← integral_map (f := fun x : ℝ => x ^ 2) measurable_fst.aemeasurable (by fun_prop),
      measurePreserving_fst.map_eq]
    simpa using integral_sub_pow_two_mul_gaussianReal 0 1 1
  have hy2 : ∫ q, q.2 ^ 2 ∂((γ).prod γ) = 1 := by
    rw [← integral_map (f := fun x : ℝ => x ^ 2) measurable_snd.aemeasurable (by fun_prop),
      measurePreserving_snd.map_eq]
    simpa using integral_sub_pow_two_mul_gaussianReal 0 1 1
  have i1 : Integrable (fun q : ℝ × ℝ => q.1 ^ 2) ((γ).prod γ) := h1.integrable_sq
  have i2 : Integrable (fun q : ℝ × ℝ => q.2 ^ 2) ((γ).prod γ) := h2.integrable_sq
  have i3 : Integrable (fun q : ℝ × ℝ => (q.1 + q.2) * |q.1 - q.2|) ((γ).prod γ) :=
    (h1.add h2).integrable_mul (h1.sub h2).abs
  have hneg : ((γ).prod γ).map (fun q : ℝ × ℝ => (-q.1, -q.2)) = (γ).prod γ := by
    rw [show (fun q : ℝ × ℝ => (-q.1, -q.2)) = Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x) from rfl,
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussianReal_map_neg, neg_zero]
  have h0 : ∫ q, (q.1 + q.2) * |q.1 - q.2| ∂((γ).prod γ) = 0 := by
    have e := integral_map (μ := (γ).prod γ) (f := fun q : ℝ × ℝ => (q.1 + q.2) * |q.1 - q.2|)
      (by fun_prop : AEMeasurable (fun q : ℝ × ℝ => (-q.1, -q.2)) ((γ).prod γ)) (by
        rw [hneg]; exact i3.aestronglyMeasurable)
    rw [hneg] at e
    have e2 : ∀ q : ℝ × ℝ, (-q.1 + -q.2) * |-q.1 - -q.2| = -((q.1 + q.2) * |q.1 - q.2|) :=
      fun q => by rw [show -q.1 - -q.2 = -(q.1 - q.2) by ring, abs_neg]; ring
    simp only [e2, integral_neg] at e
    linarith
  have emax : ∀ q : ℝ × ℝ, max q.1 q.2 ^ 2 =
      (q.1 ^ 2 + q.2 ^ 2) / 2 + (q.1 + q.2) * |q.1 - q.2| / 2 := fun q => by
    rcases le_total q.1 q.2 with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  have hsq : ∫ q, max q.1 q.2 ^ 2 ∂((γ).prod γ) = 1 := by
    simp_rw [emax]
    have i12 : Integrable (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2) / 2) ((γ).prod γ) :=
      (i1.add i2).div_const 2
    rw [integral_add i12 (i3.div_const 2), integral_div, integral_div, integral_add i1 i2, hx2,
      hy2, h0]
    norm_num
  refine ⟨hsq, ?_⟩
  rw [hsq, integral_max_prod_gaussianReal, div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le]

/-- `gammaPDFReal ½ ½ (x²) · 2x = 2 φ(x)` for `x > 0`. -/
theorem gammaPDFReal_half_sq_mul {x : ℝ} (hx : 0 < x) :
    gammaPDFReal (1 / 2) (1 / 2) (x ^ 2) * (2 * x) = 2 * gaussianPDFReal 0 1 x := by
  simp only [gammaPDFReal, sq_nonneg x, ↓reduceIte]
  rw [Real.Gamma_one_half_eq, gaussianPDFReal_zero_one]
  have h1 : (x ^ 2) ^ ((1 : ℝ) / 2 - 1) = x⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg (sq_nonneg x),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hx.le]
  have h2 : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) = (√2)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div' 1 zero_le_two, Real.sqrt_one, one_div]
  rw [h1, h2, Real.sqrt_mul zero_le_two]
  have : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

/-- **The square of a standard Gaussian is `χ²₁ = Γ(½, ½)`**: `x ↦ x²` maps `γ` to the gamma
distribution of shape `½` and rate `½`. -/
theorem map_sq_gaussianReal : (γ).map (fun x => x ^ 2) = gammaMeasure (1 / 2) (1 / 2) := by
  have hm : Measurable fun x : ℝ => x ^ 2 := by fun_prop
  have := isProbabilityMeasure_gammaMeasure (a := 1 / 2) (r := 1 / 2) (by norm_num) (by norm_num)
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [cdf_eq_real, cdf_gammaMeasure_eq_integral (by norm_num) (by norm_num),
    map_measureReal_apply hm measurableSet_Iic]
  set g := gammaPDFReal (1 / 2) (1 / 2)
  have hg0 : ∀ x ≤ 0, g x = 0 := fun x hx => by
    rcases hx.lt_or_eq with h | rfl
    · simp [g, gammaPDFReal, not_le.2 h]
    · simp only [g, gammaPDFReal, le_refl, ↓reduceIte, mul_eq_zero]
      exact Or.inl (Or.inr (Real.zero_rpow (by norm_num)))
  have hgi : Integrable g := by
    have h := integrable_toReal_of_lintegral_ne_top (μ := volume) (f := gammaPDF (1 / 2) (1 / 2))
      (measurable_gammaPDFReal _ _).ennreal_ofReal.aemeasurable
      (by rw [lintegral_gammaPDF_eq_one (by norm_num) (by norm_num)]; exact ENNReal.one_ne_top)
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [gammaPDF, g]
    exact ENNReal.toReal_ofReal (gammaPDFReal_nonneg (by norm_num) (by norm_num) x)
  rcases lt_or_ge t 0 with ht | ht
  · have hpre : (fun x : ℝ => x ^ 2) ⁻¹' Iic t = ∅ := by
      ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      nlinarith [sq_nonneg x]
    rw [hpre, measureReal_empty, setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      hg0 x ((mem_Iic.1 hx).trans ht.le)]
  have hst := Real.sqrt_nonneg t
  have hpre : (fun x : ℝ => x ^ 2) ⁻¹' Iic t = Icc (-√t) √t := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_Icc]
    rw [← abs_le, ← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt_iff ht).symm
  rw [hpre, measureReal_gaussianReal_Icc (by linarith)]
  have hφc := continuous_gaussianPDFReal_zero_one
  have hL : ∫ x in -√t..√t, gaussianPDFReal 0 1 x = 2 * ∫ x in (0 : ℝ)..√t, gaussianPDFReal 0 1 x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hφc.intervalIntegrable _ _)
      (hφc.intervalIntegrable _ _)]
    have : ∫ x in -√t..0, gaussianPDFReal 0 1 x = ∫ x in (0 : ℝ)..√t, gaussianPDFReal 0 1 x := by
      have h := intervalIntegral.integral_comp_neg (a := 0) (b := √t) (gaussianPDFReal 0 1)
      simp_rw [gaussianPDFReal_zero_one_neg, neg_zero] at h
      exact h.symm
    rw [this]; ring
  have hR : ∫ x in Iic t, g x = ∫ x in (0 : ℝ)..t, g x := by
    rw [← intervalIntegral.integral_Iic_sub_Iic hgi.integrableOn hgi.integrableOn,
      setIntegral_eq_zero_of_forall_eq_zero (t := Iic 0) fun x hx => hg0 x hx, sub_zero]
  have hgc : ContinuousOn g (Ioi 0) := by
    have : ContinuousOn (fun x : ℝ => (1 / 2 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) *
        x ^ ((1 : ℝ) / 2 - 1) * rexp (-(1 / 2 * x))) (Ioi 0) := by
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) (by fun_prop)
      exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
    refine this.congr fun x hx => ?_
    simp only [g, gammaPDFReal, le_of_lt (mem_Ioi.1 hx), ↓reduceIte]
  have hsub := intervalIntegral.integral_comp_mul_deriv''' (a := 0) (b := √t)
    (f := fun x => x ^ 2) (f' := fun x => 2 * x) (g := g) (by fun_prop)
    (fun x _ => by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
    (hgc.mono (by
      rintro _ ⟨x, hx, rfl⟩
      simp only [min_eq_left hst, max_eq_right hst] at hx
      exact mem_Ioi.2 (pow_pos hx.1 2)))
    hgi.integrableOn (by
      rw [uIcc_of_le hst, integrableOn_Icc_iff_integrableOn_Ioc]
      refine (((hφc.const_mul 2).integrableOn_Icc (a := 0) (b := √t)).mono_set
        Ioc_subset_Icc_self).congr_fun (fun x hx => ?_) measurableSet_Ioc
      exact (gammaPDFReal_half_sq_mul hx.1).symm)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sq_sqrt ht] at hsub
  rw [hL, hR, ← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
  rw [uIoc_of_le hst] at hx
  exact (gammaPDFReal_half_sq_mul hx.1).symm

/-- **The Beta integral**: `∫_0^x y^{a−1} (x − y)^{b−1} dy = x^{a+b−1} Γ(a) Γ(b)/Γ(a + b)` for
`a, b, x > 0`, from mathlib's complex Beta function. -/
theorem integral_rpow_mul_sub_rpow {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    ∫ y in (0 : ℝ)..x, y ^ (a - 1) * (x - y) ^ (b - 1) =
      x ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have hc := Complex.betaIntegral_scaled (a : ℂ) (b : ℂ) hx
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ))
    (by simpa using ha) (by simpa using hb)
  have hab : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hG
  have hB : Complex.betaIntegral a b = ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) : ℝ) : ℂ) := by
    push_cast
    rw [hG, mul_div_cancel_left₀ _ (by exact_mod_cast hab)]
  rw [hB] at hc
  have hl : ∫ y in (0 : ℝ)..x, (y : ℂ) ^ ((a : ℂ) - 1) * ((x : ℂ) - y) ^ ((b : ℂ) - 1) =
      ((∫ y in (0 : ℝ)..x, y ^ (a - 1) * (x - y) ^ (b - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.le] at hy
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hy.1, Complex.ofReal_cpow (sub_nonneg.2 hy.2)]
    push_cast
    ring_nf
  rw [hl, show (a : ℂ) + b - 1 = ((a + b - 1 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_mul] at hc
  exact_mod_cast hc

/-- The convolution of the gamma densities of shapes `a`, `b` and rate `r` at `x > 0`. -/
theorem lconvolution_gammaPDF {a b r x : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hx : 0 < x) :
    (gammaPDF a r ⋆ₗ[volume] gammaPDF b r) x = gammaPDF (a + b) r x := by
  set K := r ^ a / Real.Gamma a * (r ^ b / Real.Gamma b) * rexp (-(r * x))
  set β : ℝ → ℝ := fun y => y ^ (a - 1) * (x - y) ^ (b - 1)
  have hβ := integral_rpow_mul_sub_rpow ha hb hx
  have hGab := Real.Gamma_pos_of_pos (add_pos ha hb)
  have hβi : IntervalIntegrable β volume 0 x := by
    by_contra hn
    rw [intervalIntegral.integral_undef hn] at hβ
    have : 0 < x ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
      have := Real.Gamma_pos_of_pos ha; have := Real.Gamma_pos_of_pos hb
      positivity
    linarith
  have hβIcc : IntegrableOn β (Icc 0 x) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1 hβi
  have hK : 0 ≤ K := by
    have := Real.Gamma_pos_of_pos ha; have := Real.Gamma_pos_of_pos hb; positivity
  have hpt : ∀ y, gammaPDF a r y * gammaPDF b r (-y + x) =
      (Icc 0 x).indicator (fun y => ENNReal.ofReal (K * β y)) y := fun y => by
    by_cases hy : y ∈ Icc 0 x
    · rw [indicator_of_mem hy, gammaPDF_of_nonneg hy.1, gammaPDF_of_nonneg (by linarith [hy.2]),
        ← ENNReal.ofReal_mul (by have := Real.Gamma_pos_of_pos ha; have := hy.1; positivity)]
      congr 1
      simp only [K, β]
      rw [show -y + x = x - y by ring]
      have : rexp (-(r * y)) * rexp (-(r * (x - y))) = rexp (-(r * x)) := by
        rw [← Real.exp_add]; ring_nf
      linear_combination (r ^ a / Real.Gamma a * y ^ (a - 1) * (r ^ b / Real.Gamma b) *
        (x - y) ^ (b - 1)) * this
    · rw [indicator_of_notMem hy]
      rcases lt_or_ge y 0 with h | h
      · rw [gammaPDF_of_neg h, zero_mul]
      · have : x < y := by
          by_contra h'; exact hy ⟨h, not_lt.1 h'⟩
        rw [gammaPDF_of_neg (by linarith : -y + x < 0), mul_zero]
  rw [lconvolution_def]
  simp_rw [hpt]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal
    (hβIcc.const_mul K)
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun y hy => ?_))]
  · rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx.le, hβ, gammaPDF_of_nonneg hx.le]
    congr 1
    simp only [K]
    rw [Real.rpow_add hr]
    field_simp
  · simp only [Pi.zero_apply, β]
    have h1 := Real.rpow_nonneg hy.1 (a - 1)
    have h2 := Real.rpow_nonneg (sub_nonneg.2 hy.2) (b - 1)
    positivity

/-- **The gamma laws form a convolution semigroup**: `Γ(a, r) ∗ Γ(b, r) = Γ(a + b, r)`, the
convolution of the densities being the Beta integral. -/
theorem gammaMeasure_conv_gammaMeasure {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    gammaMeasure a r ∗ gammaMeasure b r = gammaMeasure (a + b) r := by
  unfold gammaMeasure
  rw [conv_withDensity_eq_lconvolution (f := gammaPDF a r) (g := gammaPDF b r)
    (measurable_gammaPDFReal a r).ennreal_ofReal (measurable_gammaPDFReal b r).ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with x hx
  rcases lt_or_gt_of_ne (show x ≠ 0 from hx) with h | h
  · rw [gammaPDF_of_neg h, lconvolution_def]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y => ?_)
    rcases lt_or_ge y 0 with hy | hy
    · simp [gammaPDF_of_neg hy]
    · simp [gammaPDF_of_neg (by linarith : -y + x < 0)]
  · exact lconvolution_gammaPDF ha hb hr h

/-- **`χ²ₙ = Γ(n/2, ½)`**: the `n`-fold convolution of the law of `X²`, `X` standard Gaussian, which
is the law of `X₁² + ⋯ + Xₙ²` for independent standard Gaussians (`μ ∗ ν` being the image of
`μ ⊗ ν` under addition), is the gamma law of shape `n/2` and rate `½`. -/
theorem iterate_conv_map_sq_gaussianReal (n : ℕ) :
    (fun μ => μ ∗ (gaussianReal 0 1).map (fun x => x ^ 2))^[n]
      ((gaussianReal 0 1).map (fun x => x ^ 2)) = gammaMeasure ((n + 1) / 2) (1 / 2) := by
  induction n with
  | zero => rw [Function.iterate_zero_apply, map_sq_gaussianReal]; norm_num
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sq_gaussianReal,
      gammaMeasure_conv_gammaMeasure (by positivity) (by norm_num) (by norm_num)]
    congr 1
    push_cast
    ring

/-- **The moments of the gamma law**: `∫ xᵖ dΓ(a, r)(x) = Γ(a + p)/(Γ(a) rᵖ)` for `a, r > 0`,
`p > −a`. -/
theorem integral_rpow_gammaMeasure {a r p : ℝ} (ha : 0 < a) (hr : 0 < r) (hp : -a < p) :
    ∫ x, x ^ p ∂(gammaMeasure a r) = Real.Gamma (a + p) / (Real.Gamma a * r ^ p) := by
  unfold gammaMeasure
  change ∫ x, x ^ p ∂volume.withDensity (fun x => ((gammaPDFReal a r x).toNNReal : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  have e : ∀ x, x ≠ 0 → (gammaPDFReal a r x).toNNReal • x ^ p = (Ioi 0).indicator
      (fun x => r ^ a / Real.Gamma a * (x ^ (a + p - 1) * rexp (-r * x ^ (1 : ℝ)))) x :=
    fun x hx0 => by
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (gammaPDFReal_nonneg ha hr x)]
    by_cases hx : 0 < x
    · simp only [indicator, mem_Ioi, hx, ↓reduceIte, gammaPDFReal, hx.le, Real.rpow_one]
      rw [show a + p - 1 = (a - 1) + p by ring, Real.rpow_add hx]
      ring_nf
    · simp only [indicator, mem_Ioi, hx, ↓reduceIte]
      rcases (not_lt.1 hx).lt_or_eq with h | h
      · simp [gammaPDFReal, not_le.2 h]
      · exact absurd h hx0
  rw [integral_congr_ae ((Set.countable_singleton (0 : ℝ)).ae_notMem volume |>.mono fun x hx =>
    e x hx), integral_indicator measurableSet_Ioi, integral_const_mul]
  rw [_root_.integral_rpow_mul_exp_neg_mul_rpow one_pos (by linarith) hr,
    show (a + p - 1 + 1) / 1 = a + p by ring, show -(a + p - 1 + 1) / 1 = -a + -p by ring,
    Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_neg hr.le]
  have hG := (Real.Gamma_pos_of_pos ha).ne'
  have hra := (Real.rpow_pos_of_pos hr a).ne'
  have hrp := (Real.rpow_pos_of_pos hr p).ne'
  field_simp

/-- **The mean of the gamma law**: `∫ x dΓ(a, r)(x) = a/r` for `a, r > 0`. -/
theorem integral_id_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, x ∂(gammaMeasure a r) = a / r := by
  have h := integral_rpow_gammaMeasure ha hr (p := 1) (by linarith)
  simp only [Real.rpow_one] at h
  rw [h, Real.Gamma_add_one ha.ne']
  have hG := (Real.Gamma_pos_of_pos ha).ne'
  field_simp

/-- `∫ x² dΓ(a, r) = a (a + 1)/r²`. -/
theorem integral_sq_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, x ^ 2 ∂(gammaMeasure a r) = a * (a + 1) / r ^ 2 := by
  have h := integral_rpow_gammaMeasure ha hr (p := 2) (by linarith)
  simp only [Real.rpow_two] at h
  rw [h, show a + 2 = (a + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
    Real.Gamma_add_one ha.ne']
  have hG := (Real.Gamma_pos_of_pos ha).ne'
  field_simp

/-- **The moment generating function of the gamma law**: `∫ e^{sx} dΓ(a, r)(x) = (1 − s/r)^{−a}`
for `a, r > 0`, `s < r`. -/
theorem integral_exp_mul_gammaMeasure {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : s < r) :
    ∫ x, rexp (s * x) ∂(gammaMeasure a r) = (1 - s / r) ^ (-a) := by
  unfold gammaMeasure
  change ∫ x, rexp (s * x) ∂volume.withDensity
    (fun x => ((gammaPDFReal a r x).toNNReal : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  have e : ∀ x, x ≠ 0 → (gammaPDFReal a r x).toNNReal • rexp (s * x) = (Ioi 0).indicator
      (fun x => r ^ a / Real.Gamma a * (x ^ (a - 1) * rexp (-(r - s) * x ^ (1 : ℝ)))) x :=
    fun x hx0 => by
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (gammaPDFReal_nonneg ha hr x)]
    by_cases hx : 0 < x
    · simp only [indicator, mem_Ioi, hx, ↓reduceIte, gammaPDFReal, hx.le, Real.rpow_one]
      have : rexp (-(r * x)) * rexp (s * x) = rexp (-(r - s) * x) := by
        rw [← Real.exp_add]; ring_nf
      rw [mul_assoc, this]; ring
    · simp only [indicator, mem_Ioi, hx, ↓reduceIte]
      rcases (not_lt.1 hx).lt_or_eq with h | h
      · simp [gammaPDFReal, not_le.2 h]
      · exact absurd h hx0
  rw [integral_congr_ae ((Set.countable_singleton (0 : ℝ)).ae_notMem volume |>.mono fun x hx =>
    e x hx), integral_indicator measurableSet_Ioi, integral_const_mul,
    _root_.integral_rpow_mul_exp_neg_mul_rpow one_pos (by linarith) (by linarith),
    show (a - 1 + 1) / 1 = a by ring, show -(a - 1 + 1) / 1 = -a by ring]
  have hG := (Real.Gamma_pos_of_pos ha).ne'
  have hrs : 0 < r - s := by linarith
  rw [show 1 - s / r = (r - s) / r by field_simp, Real.div_rpow hrs.le hr.le,
    Real.rpow_neg hrs.le, Real.rpow_neg hr.le]
  field_simp

/-- **The Chernoff bound for the gamma laws**: `Γ(a, r)[t, ∞) ≤ (r t/a)^a e^{a − r t}` for
`t ≥ a/r`, from `1_{x ≥ t} ≤ e^{s(x − t)}` at `s = r − a/t`. -/
theorem measureReal_gammaMeasure_Ici_le {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : a / r ≤ t) :
    (gammaMeasure a r).real (Ici t) ≤ (r * t / a) ^ a * rexp (a - r * t) := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have ht0 : 0 < t := lt_of_lt_of_le (div_pos ha hr) ht
  set s := r - a / t
  have hs0 : 0 ≤ s := by
    simp only [s, sub_nonneg]; rw [div_le_iff₀ ht0]; rw [div_le_iff₀ hr] at ht; linarith
  have hsr : s < r := by simp only [s]; linarith [div_pos ha ht0]
  have hmgf := integral_exp_mul_gammaMeasure ha hr hsr
  have hint : Integrable (fun x => rexp (s * x)) (gammaMeasure a r) := by
    by_contra hn
    rw [integral_undef hn] at hmgf
    have : 0 < (1 - s / r) ^ (-a) := Real.rpow_pos_of_pos (by
      rw [sub_pos, div_lt_one hr]; exact hsr) _
    linarith
  rw [← integral_indicator_one measurableSet_Ici]
  calc ∫ x, (Ici t).indicator 1 x ∂(gammaMeasure a r)
      ≤ ∫ x, rexp (-(s * t)) * rexp (s * x) ∂(gammaMeasure a r) := by
        refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Ici)
          (hint.const_mul _) fun x => ?_
        by_cases hx : x ∈ Ici t
        · rw [indicator_of_mem hx, Pi.one_apply, ← Real.exp_add]
          exact Real.one_le_exp (by nlinarith [mem_Ici.1 hx])
        · rw [indicator_of_notMem hx]; positivity
    _ = (r * t / a) ^ a * rexp (a - r * t) := by
        rw [integral_const_mul, hmgf]
        have e1 : 1 - s / r = a / (r * t) := by
          simp only [s]; field_simp; ring
        rw [e1, Real.div_rpow ha.le (by positivity), Real.rpow_neg ha.le,
          Real.rpow_neg (by positivity), Real.div_rpow (by positivity) ha.le]
        rw [show -(s * t) = a - r * t by simp only [s]; field_simp; ring]
        have h1 := (Real.rpow_pos_of_pos ha a).ne'
        have h2 := (Real.rpow_pos_of_pos (mul_pos hr ht0) a).ne'
        field_simp

/-- **The lower Chernoff bound for the gamma laws**: `Γ(a, r)(−∞, t] ≤ (r t/a)^a e^{a − r t}` for
`0 < t ≤ a/r`, from `1_{x ≤ t} ≤ e^{s(x − t)}` at `s = r − a/t ≤ 0`. -/
theorem measureReal_gammaMeasure_Iic_le {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (ht0 : 0 < t)
    (ht : t ≤ a / r) :
    (gammaMeasure a r).real (Iic t) ≤ (r * t / a) ^ a * rexp (a - r * t) := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  set s := r - a / t
  have hs0 : s ≤ 0 := by
    simp only [s, sub_nonpos]; rw [le_div_iff₀ ht0]; rw [le_div_iff₀ hr] at ht; linarith
  have hsr : s < r := by simp only [s]; linarith [div_pos ha ht0]
  have hmgf := integral_exp_mul_gammaMeasure ha hr hsr
  have hint : Integrable (fun x => rexp (s * x)) (gammaMeasure a r) := by
    by_contra hn
    rw [integral_undef hn] at hmgf
    have : 0 < (1 - s / r) ^ (-a) := Real.rpow_pos_of_pos (by
      rw [sub_pos, div_lt_one hr]; exact hsr) _
    linarith
  rw [← integral_indicator_one measurableSet_Iic]
  calc ∫ x, (Iic t).indicator 1 x ∂(gammaMeasure a r)
      ≤ ∫ x, rexp (-(s * t)) * rexp (s * x) ∂(gammaMeasure a r) := by
        refine integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
          (hint.const_mul _) fun x => ?_
        by_cases hx : x ∈ Iic t
        · rw [indicator_of_mem hx, Pi.one_apply, ← Real.exp_add]
          exact Real.one_le_exp (by nlinarith [mem_Iic.1 hx])
        · rw [indicator_of_notMem hx]; positivity
    _ = (r * t / a) ^ a * rexp (a - r * t) := by
        rw [integral_const_mul, hmgf]
        have e1 : 1 - s / r = a / (r * t) := by
          simp only [s]; field_simp; ring
        rw [e1, Real.div_rpow ha.le (by positivity), Real.rpow_neg ha.le,
          Real.rpow_neg (by positivity), Real.div_rpow (by positivity) ha.le]
        rw [show -(s * t) = a - r * t by simp only [s]; field_simp; ring]
        have h1 := (Real.rpow_pos_of_pos ha a).ne'
        have h2 := (Real.rpow_pos_of_pos (mul_pos hr ht0) a).ne'
        field_simp

/-- **The mean of `χ²ₙ` is `n`**: `∫ x dχ²ₙ₊₁(x) = n + 1` for the `(n + 1)`-fold convolution of the law
of `X²`. -/
theorem integral_id_iterate_conv_map_sq_gaussianReal (n : ℕ) :
    ∫ x : ℝ, x ∂((fun μ => μ ∗ (gaussianReal 0 1).map (fun x : ℝ => x ^ 2))^[n]
      ((gaussianReal 0 1).map (fun x : ℝ => x ^ 2))) = (n : ℝ) + 1 := by
  rw [iterate_conv_map_sq_gaussianReal, integral_id_gammaMeasure (by positivity) (by norm_num)]
  ring

/-- **The variance of `χ²ₙ` is `2n`**: `∫ x² dχ²ₙ₊₁ − (∫ x dχ²ₙ₊₁)² = 2(n + 1)`. -/
theorem variance_iterate_conv_map_sq_gaussianReal (n : ℕ) :
    ∫ x : ℝ, x ^ 2 ∂((fun μ => μ ∗ (gaussianReal 0 1).map (fun x : ℝ => x ^ 2))^[n]
      ((gaussianReal 0 1).map (fun x : ℝ => x ^ 2))) -
      (∫ x : ℝ, x ∂((fun μ => μ ∗ (gaussianReal 0 1).map (fun x : ℝ => x ^ 2))^[n]
      ((gaussianReal 0 1).map (fun x : ℝ => x ^ 2)))) ^ 2 = 2 * ((n : ℝ) + 1) := by
  rw [integral_id_iterate_conv_map_sq_gaussianReal, iterate_conv_map_sq_gaussianReal,
    integral_sq_gammaMeasure (by positivity) (by norm_num)]
  ring

/-- **The concentration of `χ²ₙ` about its mean**: for the law `χ²ₙ₊₁ = Γ((n + 1)/2, ½)` and
`ε ≥ 0`, `χ²ₙ₊₁[(n + 1)(1 + ε), ∞) ≤ ((1 + ε) e^{−ε})^{(n+1)/2}`, and for `0 ≤ ε < 1`,
`χ²ₙ₊₁(−∞, (n + 1)(1 − ε)] ≤ ((1 − ε) e^{ε})^{(n+1)/2}`. -/
theorem measureReal_chiSq_le (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ((fun μ => μ ∗ (gaussianReal 0 1).map (fun x : ℝ => x ^ 2))^[n]
      ((gaussianReal 0 1).map (fun x : ℝ => x ^ 2))).real (Ici ((n + 1) * (1 + ε))) ≤
      ((1 + ε) * rexp (-ε)) ^ (((n : ℝ) + 1) / 2) := by
  rw [iterate_conv_map_sq_gaussianReal]
  have ha : (0 : ℝ) < (n + 1) / 2 := by positivity
  refine (measureReal_gammaMeasure_Ici_le ha (by norm_num) ?_).trans_eq ?_
  · rw [div_div_eq_mul_div, div_one]
    rw [show ((n : ℝ) + 1) / 2 * 2 = n + 1 by ring]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · have e1 : 1 / 2 * ((n + 1) * (1 + ε)) / (((n : ℝ) + 1) / 2) = 1 + ε := by
      field_simp
    have e2 : ((n : ℝ) + 1) / 2 - 1 / 2 * ((n + 1) * (1 + ε)) = -ε * (((n : ℝ) + 1) / 2) := by
      ring
    rw [e1, e2, Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul]

/-- The lower tail: `χ²ₙ₊₁(−∞, (n + 1)(1 − ε)] ≤ ((1 − ε) e^{ε})^{(n+1)/2}`, `0 ≤ ε < 1`. -/
theorem measureReal_chiSq_le_lower (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) :
    ((fun μ => μ ∗ (gaussianReal 0 1).map (fun x : ℝ => x ^ 2))^[n]
      ((gaussianReal 0 1).map (fun x : ℝ => x ^ 2))).real (Iic ((n + 1) * (1 - ε))) ≤
      ((1 - ε) * rexp ε) ^ (((n : ℝ) + 1) / 2) := by
  rw [iterate_conv_map_sq_gaussianReal]
  have ha : (0 : ℝ) < (n + 1) / 2 := by positivity
  refine (measureReal_gammaMeasure_Iic_le ha (by norm_num) (by
    have := Nat.cast_nonneg (α := ℝ) n; nlinarith) ?_).trans_eq ?_
  · rw [div_div_eq_mul_div, div_one]
    rw [show ((n : ℝ) + 1) / 2 * 2 = n + 1 by ring]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · have e1 : 1 / 2 * ((n + 1) * (1 - ε)) / (((n : ℝ) + 1) / 2) = 1 - ε := by
      field_simp
    have e2 : ((n : ℝ) + 1) / 2 - 1 / 2 * ((n + 1) * (1 - ε)) = ε * (((n : ℝ) + 1) / 2) := by
      ring
    rw [e1, e2, Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul]

/-- `γ ⊗ γ` has the density `φ(x) φ(y)` on `ℝ²`. -/
theorem prod_gaussianReal_eq_withDensity : (γ).prod γ =
    (volume : Measure (ℝ × ℝ)).withDensity
      (fun q => ENNReal.ofReal (gaussianPDFReal 0 1 q.1 * gaussianPDFReal 0 1 q.2)) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity₀ (by fun_prop) (by fun_prop),
    ← Measure.volume_eq_prod]
  congr 1
  funext q
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

/-- `∫_0^a r e^{−r²/2} dr = 1 − e^{−a²/2}`. -/
theorem integral_mul_exp_neg_sq_div_two (a : ℝ) :
    ∫ r in (0 : ℝ)..a, r * rexp (-(r ^ 2) / 2) = 1 - rexp (-(a ^ 2) / 2) := by
  have hd : ∀ r ∈ uIcc (0 : ℝ) a, HasDerivAt (fun r : ℝ => -rexp (-(r ^ 2) / 2))
      (r * rexp (-(r ^ 2) / 2)) r := fun r _ => by
    have h : HasDerivAt (fun r : ℝ => -(r ^ 2) / 2) (-r) r := by
      convert ((hasDerivAt_pow 2 r).neg.div_const 2) using 1; push_cast; ring
    convert h.exp.neg using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp; ring

/-- **The sum of the squares of two independent standard Gaussians is exponential**:
`γ ⊗ γ{x² + y² ≤ t} = 1 − e^{−t/2}` for `t ≥ 0`, so `(x, y) ↦ x² + y²` maps `γ ⊗ γ` to the
exponential distribution of rate `½` (`χ²₂`), by polar coordinates. -/
theorem map_sq_add_sq_prod_gaussianReal :
    ((γ).prod γ).map (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) = expMeasure (1 / 2) := by
  have hm : Measurable fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 := by fun_prop
  have := isProbabilityMeasure_expMeasure (r := 1 / 2) (by norm_num)
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [cdf_eq_real, cdf_expMeasure_eq (by norm_num), map_measureReal_apply hm measurableSet_Iic]
  set f : ℝ × ℝ → ℝ := fun q => gaussianPDFReal 0 1 q.1 * gaussianPDFReal 0 1 q.2
  set A := (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) ⁻¹' Iic t
  have hA : MeasurableSet A := hm measurableSet_Iic
  have hfi : Integrable f := by
    rw [Measure.volume_eq_prod]
    exact (integrable_gaussianPDFReal 0 1).mul_prod (integrable_gaussianPDFReal 0 1)
  have hf0 : ∀ q, 0 ≤ f q := fun q => mul_nonneg (gaussianPDFReal_nonneg _ _ _)
    (gaussianPDFReal_nonneg _ _ _)
  have h1 : ((γ).prod γ).real A = ∫ q, A.indicator f q := by
    rw [prod_gaussianReal_eq_withDensity, measureReal_def, withDensity_apply _ hA,
      ← ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (ae_of_all _ fun q => hf0 q),
      ENNReal.toReal_ofReal (setIntegral_nonneg hA fun q _ => hf0 q), integral_indicator hA]
  rw [h1, ← integral_comp_polarCoord_symm]
  set h : ℝ → ℝ := fun r => r * ((2 * π)⁻¹ * rexp (-(r ^ 2) / 2))
  set g : ℝ → ℝ := (Iic √t).indicator h
  have hpi2 : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hcongr : ∀ p ∈ polarCoord.target,
      p.1 • A.indicator f (polarCoord.symm p) = g p.1 * (fun _ : ℝ => (1 : ℝ)) p.2 := by
    rintro ⟨r, θ⟩ hp
    rw [polarCoord_target, mem_prod] at hp
    have hr : 0 < r := hp.1
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      have := Real.cos_sq_add_sin_sq θ
      linear_combination r ^ 2 * this
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one, g, A, f, h]
    by_cases ht : r ^ 2 ≤ t
    · have hA' : (r * Real.cos θ, r * Real.sin θ) ∈ (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) ⁻¹' Iic t := by
        simp only [mem_preimage, mem_Iic]; rw [hsq]; exact ht
      have hI : r ∈ Iic √t := mem_Iic.2 ((Real.le_sqrt' hr).2 ht)
      rw [indicator_of_mem hA', indicator_of_mem hI, gaussianPDFReal_zero_one,
        gaussianPDFReal_zero_one]
      rw [show (√(2 * π))⁻¹ * rexp (-(r * Real.cos θ) ^ 2 / 2) *
          ((√(2 * π))⁻¹ * rexp (-(r * Real.sin θ) ^ 2 / 2)) =
          (√(2 * π))⁻¹ * (√(2 * π))⁻¹ * rexp (-((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) / 2) by
        rw [show -((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) / 2 =
          -(r * Real.cos θ) ^ 2 / 2 + -(r * Real.sin θ) ^ 2 / 2 by ring, Real.exp_add]; ring,
        hsq, hpi2]
    · have hA' : (r * Real.cos θ, r * Real.sin θ) ∉ (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) ⁻¹' Iic t := by
        simp only [mem_preimage, mem_Iic]; rw [hsq]; exact ht
      have hI : r ∉ Iic √t := fun h' => ht ((Real.le_sqrt' hr).1 (mem_Iic.1 h'))
      rw [indicator_of_notMem hA', indicator_of_notMem hI, mul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target,
    Measure.volume_eq_prod, setIntegral_prod_mul g (fun _ => (1 : ℝ))]
  have hθ : ∫ _ in Ioo (-π) π, (1 : ℝ) = 2 * π := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  have hr : ∫ r in Ioi 0, g r = (2 * π)⁻¹ * (1 - rexp (-(√t ^ 2) / 2)) := by
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le (Real.sqrt_nonneg t)]
    have e : (fun r => h r) = fun r => (2 * π)⁻¹ * (r * rexp (-(r ^ 2) / 2)) := by
      funext r; simp only [h]; ring
    rw [e, intervalIntegral.integral_const_mul, integral_mul_exp_neg_sq_div_two]
  rw [hθ, hr]
  have hp : (2 * π)⁻¹ * (2 * π) = 1 := inv_mul_cancel₀ (by positivity)
  split_ifs with ht
  · rw [Real.sq_sqrt ht]
    rw [show -t / 2 = -(1 / 2 * t) by ring]
    linear_combination (1 - rexp (-(1 / 2 * t))) * hp
  · rw [Real.sqrt_eq_zero'.2 (not_le.1 ht).le]
    simp

/-- **The mean of the Rayleigh law**: `E √(X² + Y²) = √(π/2)` for independent standard Gaussians,
from `X² + Y² ~ Γ(1, ½)` and `∫ √x dΓ(1, ½) = Γ(3/2)/(½)^{1/2}`. -/
theorem integral_sqrt_sq_add_sq_prod_gaussianReal :
    ∫ q, √(q.1 ^ 2 + q.2 ^ 2) ∂((γ).prod γ) = √(π / 2) := by
  have hm := map_sq_add_sq_prod_gaussianReal
  have e := integral_map (μ := (γ).prod γ) (f := fun u : ℝ => √u)
    (by fun_prop : AEMeasurable (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) ((γ).prod γ))
    (by fun_prop)
  rw [hm] at e
  rw [← e, expMeasure]
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow_gammaMeasure one_pos (by norm_num) (by norm_num),
    show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, Real.Gamma_one, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_div' π zero_le_two, Real.sqrt_div' 1 zero_le_two, Real.sqrt_one]
  have h2 : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  field_simp
  rw [Real.sq_sqrt zero_le_two]

/-- **The inverse expansion**: `xⁿ = ∑_k C(n, k) mₖ Heₙ₋ₖ(x)` with `mₖ = ∫ yᵏ dγ` the moments of
`γ`, by integrating the Appell formula. -/
theorem pow_eq_sum_moment_mul_hermite (n : ℕ) (x : ℝ) :
    x ^ n = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (∫ y, y ^ k ∂γ) * aeval x (hermite (n - k)) := by
  rw [← integral_aeval_add_hermite n x]
  simp_rw [add_comm _ x, aeval_add_hermite n x]
  rw [integral_finsetSum _ fun k _ => (integrable_pow_gaussianReal k).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]; ring

/-- **`xⁿ = ∑_k C(n, 2k) (2k − 1)‼ Heₙ₋₂ₖ(x)`**. -/
theorem pow_eq_sum_hermite (n : ℕ) (x : ℝ) :
    x ^ n = ∑ j ∈ Finset.range (n / 2 + 1),
      (n.choose (2 * j) : ℝ) * (((2 * j - 1)‼ : ℕ) : ℝ) * aeval x (hermite (n - 2 * j)) := by
  rw [pow_eq_sum_moment_mul_hermite]
  have hinj : Set.InjOn (fun j : ℕ => 2 * j) (Finset.range (n / 2 + 1) : Set ℕ) :=
    fun a _ b _ h => by simpa using h
  have himg : (Finset.range (n / 2 + 1)).image (fun j => 2 * j) ⊆ Finset.range (n + 1) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
    rw [Finset.mem_range] at hj ⊢; omega
  rw [← Finset.sum_subset himg (fun k hk hk' => ?_), Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_pow_two_mul_gaussianReal]
  · rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · refine absurd (Finset.mem_image.2 ⟨j, ?_, by ring⟩) hk'
      rw [Finset.mem_range] at hk ⊢; omega
    · rw [integral_pow_two_mul_add_one_gaussianReal, mul_zero, zero_mul]

/-- **The Hermite polynomials as complex Gaussian moments**: `Heₙ(x) = ∫ (x + i y)ⁿ dγ(y)`. -/
theorem integral_add_mul_I_pow (n : ℕ) (x : ℝ) :
    ∫ y, ((x : ℂ) + y * I) ^ n ∂γ = (aeval x (hermite n) : ℂ) := by
  have e : ∀ y : ℝ, ((x : ℂ) + y * I) ^ n = ∑ j ∈ Finset.range (n + 1),
      ((n.choose j : ℝ) * x ^ (n - j) : ℂ) * I ^ j * ((y ^ j : ℝ) : ℂ) := fun y => by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  simp_rw [e]
  have hI : ∀ j ∈ Finset.range (n + 1), Integrable (fun y : ℝ =>
      ((n.choose j : ℝ) * x ^ (n - j) : ℂ) * I ^ j * ((y ^ j : ℝ) : ℂ)) γ := fun j _ =>
    ((integrable_pow_gaussianReal j).ofReal (𝕜 := ℂ)).const_mul _
  rw [integral_finsetSum _ hI]
  simp_rw [integral_const_mul, integral_complex_ofReal]
  rw [aeval_hermite_eq_sum]
  push_cast
  -- only the even `j = 2k` survive
  have hinj : Set.InjOn (fun k : ℕ => 2 * k) (Finset.range (n / 2 + 1) : Set ℕ) :=
    fun a _ b _ h => by simpa using h
  have himg : (Finset.range (n / 2 + 1)).image (fun k => 2 * k) ⊆ Finset.range (n + 1) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
    rw [Finset.mem_range] at hk ⊢; omega
  rw [← Finset.sum_subset himg (fun j hj hj' => ?_), Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_pow_two_mul_gaussianReal, pow_mul, I_sq]
    push_cast; ring
  · rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine absurd (Finset.mem_image.2 ⟨k, ?_, by ring⟩) hj'
      rw [Finset.mem_range] at hj ⊢; omega
    · rw [integral_pow_two_mul_add_one_gaussianReal]; simp

/-- `∫⁻ cosh(s x) dρ = ∑ⱼ ∫ (s x)^{2j}/(2j)! dρ` for a measure with all moments. -/
theorem lintegral_cosh_mul_eq_tsum {ρ : Measure ℝ} (hρ : ∀ k : ℕ, Integrable (fun x => x ^ k) ρ)
    (s : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.cosh (s * x)) ∂ρ =
      ∑' j : ℕ, ENNReal.ofReal (s ^ (2 * j) / ((2 * j)! : ℝ) * ∫ x, x ^ (2 * j) ∂ρ) := by
  have hterm : ∀ (j : ℕ) (x : ℝ), 0 ≤ (s * x) ^ (2 * j) / ((2 * j)! : ℝ) := fun j x => by
    rw [pow_mul]; positivity
  have e : ∀ x, ENNReal.ofReal (Real.cosh (s * x)) =
      ∑' j : ℕ, ENNReal.ofReal ((s * x) ^ (2 * j) / ((2 * j)! : ℝ)) := fun x => by
    rw [← (Real.hasSum_cosh (s * x)).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (hterm · x) (Real.hasSum_cosh (s * x)).summable]
  simp_rw [e]
  rw [lintegral_tsum fun j => by fun_prop]
  refine tsum_congr fun j => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (by
      simpa [mul_pow, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
        ((hρ (2 * j)).const_mul (s ^ (2 * j) / ((2 * j)! : ℝ))))
    (ae_of_all _ (hterm j))]
  congr 1
  rw [← integral_const_mul]
  congr 1; funext x; ring

/-- **A probability measure on `ℝ` is determined by its moments when they are those of a measure
with all exponential moments**: if `ν` has `∫ e^{sx} dν < ∞` for all `s` and `μ` has the moments of
`ν`, then `μ = ν`; the moment series of `cosh(sx)` makes `e^{sx}` `μ`-integrable, dominated
convergence equates the moment generating functions, and they determine the measure. -/
theorem eq_of_integral_pow_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ∀ s : ℝ, Integrable (fun x => rexp (s * x)) ν)
    (hμk : ∀ k : ℕ, Integrable (fun x => x ^ k) μ) (hνk : ∀ k : ℕ, Integrable (fun x => x ^ k) ν)
    (h : ∀ k : ℕ, ∫ x, x ^ k ∂μ = ∫ x, x ^ k ∂ν) : μ = ν := by
  -- `cosh(s ·)` is `μ`-integrable
  have hcosh : ∀ s : ℝ, Integrable (fun x => Real.cosh (s * x)) μ := fun s => by
    have hνc : Integrable (fun x => Real.cosh (s * x)) ν := by
      simp_rw [Real.cosh_eq]
      refine ((hν s).add ?_).div_const 2
      simpa [neg_mul] using hν (-s)
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.cosh_pos _).le),
      lintegral_cosh_mul_eq_tsum hμk]
    simp_rw [h]
    rw [← lintegral_cosh_mul_eq_tsum hνk]
    exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.cosh_pos _).le)).1 hνc.2)
  have hexp : ∀ s : ℝ, Integrable (fun x => rexp (s * x)) μ := fun s =>
    ((hcosh s).const_mul 2).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.cosh_eq]
      nlinarith [Real.exp_pos (-(s * x))])
  -- the moment generating functions agree
  have hmgf : ∀ s : ℝ, ∫ x, rexp (s * x) ∂μ = ∫ x, rexp (s * x) ∂ν := fun s => by
    set F : ℕ → ℝ → ℝ := fun N x => ∑ k ∈ Finset.range N, (s * x) ^ k / (k ! : ℝ)
    have hF : ∀ ρ : Measure ℝ, (∀ k : ℕ, Integrable (fun x => x ^ k) ρ) →
        Integrable (fun x => Real.cosh (s * x)) ρ →
        Tendsto (fun N => ∫ x, F N x ∂ρ) atTop (𝓝 (∫ x, rexp (s * x) ∂ρ)) := fun ρ hk hc => by
      refine tendsto_integral_of_dominated_convergence (fun x => 2 * Real.cosh (s * x))
        (fun N => by fun_prop) (hc.const_mul 2) (fun N => ae_of_all _ fun x => ?_)
        (ae_of_all _ fun x => ?_)
      · rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have e : ∀ k : ℕ, |(s * x) ^ k / (k ! : ℝ)| = |s * x| ^ k / (k ! : ℝ) := fun k => by
          rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < k !)]
        simp_rw [e]
        refine (Real.sum_le_exp_of_nonneg (abs_nonneg _) N).trans ?_
        rw [Real.cosh_eq]
        rcases le_total 0 (s * x) with h0 | h0
        · rw [abs_of_nonneg h0]; nlinarith [Real.exp_pos (-(s * x))]
        · rw [abs_of_nonpos h0]; nlinarith [Real.exp_pos (s * x)]
      · have := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (s * x)).tendsto_sum_nat
        rwa [← Real.exp_eq_exp_ℝ] at this
    have hint : ∀ ρ : Measure ℝ, (∀ k : ℕ, Integrable (fun x => x ^ k) ρ) → ∀ N,
        ∫ x, F N x ∂ρ = ∑ k ∈ Finset.range N, s ^ k / (k ! : ℝ) * ∫ x, x ^ k ∂ρ := fun ρ hk N => by
      simp only [F]
      rw [integral_finsetSum _ fun k _ => by
        simpa [mul_pow, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using
          (hk k).const_mul (s ^ k / (k ! : ℝ))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← integral_const_mul]; congr 1; funext x; ring
    have hcν : Integrable (fun x => Real.cosh (s * x)) ν := by
      simp_rw [Real.cosh_eq]
      refine ((hν s).add ?_).div_const 2
      simpa [neg_mul] using hν (-s)
    have l1 := hF μ hμk (hcosh s)
    have l2 := hF ν hνk hcν
    have heq : (fun N => ∫ x, F N x ∂μ) = fun N => ∫ x, F N x ∂ν := funext fun N => by
      rw [hint μ hμk, hint ν hνk]; simp_rw [h]
    rw [heq] at l1
    exact tendsto_nhds_unique l1 l2
  -- conclusion through the complex moment generating functions
  have hm : mgf id μ = mgf id ν := funext fun s => by simpa [mgf] using hmgf s
  have hset : integrableExpSet id μ = Set.univ := Set.eq_univ_of_forall fun s => by
    simpa [integrableExpSet] using hexp s
  have hc := eqOn_complexMGF_of_mgf hm
  rw [hset, interior_univ] at hc
  exact Measure.ext_of_complexMGF_id_eq (funext fun z => hc (Set.mem_univ _))

/-- **The Gaussian is determined by its moments**: a probability measure on `ℝ` with
`∫ x^{2k} dμ = (2k − 1)‼` and `∫ x^{2k+1} dμ = 0` for all `k` is `γ`. -/
theorem eq_gaussianReal_of_moments {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμk : ∀ k : ℕ, Integrable (fun x => x ^ k) μ)
    (heven : ∀ k : ℕ, ∫ x, x ^ (2 * k) ∂μ = ((2 * k - 1)‼ : ℕ))
    (hodd : ∀ k : ℕ, ∫ x, x ^ (2 * k + 1) ∂μ = 0) : μ = γ := by
  refine eq_of_integral_pow_eq (fun s => integrable_exp_mul_gaussianReal s) hμk
    integrable_pow_gaussianReal fun k => ?_
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by ring, heven, integral_pow_two_mul_gaussianReal]
  · rw [hodd, integral_pow_two_mul_add_one_gaussianReal]

/-- **Stein's characterization on the powers**: a probability measure with all moments,
`∫ x dμ = 0` and `∫ x^{k+2} dμ = (k + 1) ∫ xᵏ dμ` (Stein's identity for `f = x^{k+1}`) is `γ`. -/
theorem eq_gaussianReal_of_integral_pow_add_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμk : ∀ k : ℕ, Integrable (fun x => x ^ k) μ) (h1 : ∫ x, x ∂μ = 0)
    (hrec : ∀ k : ℕ, ∫ x, x ^ (k + 2) ∂μ = (k + 1) * ∫ x, x ^ k ∂μ) : μ = γ := by
  refine eq_of_integral_pow_eq (fun s => integrable_exp_mul_gaussianReal s) hμk
    integrable_pow_gaussianReal fun k => ?_
  have key : ∀ k, ∫ x, x ^ k ∂μ = ∫ x, x ^ k ∂γ ∧ ∫ x, x ^ (k + 1) ∂μ = ∫ x, x ^ (k + 1) ∂γ := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp only [zero_add, pow_one, h1]
      simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec, integral_pow_add_two_gaussianReal, ih.1]
  exact (key k).1

/-- Polynomials are `μ`-integrable when the powers are. -/
theorem integrable_aeval_of_integrable_pow {μ : Measure ℝ}
    (hμk : ∀ k : ℕ, Integrable (fun x => x ^ k) μ) (p : ℤ[X]) :
    Integrable (fun x : ℝ => aeval x p) μ := by
  simp_rw [aeval_eq_sum_range]
  exact integrable_finsetSum _ fun i _ => by
    simpa [zsmul_eq_mul] using (hμk i).const_mul (p.coeff i : ℝ)

/-- **`γ` is the only probability measure with all moments orthogonal to every `Heₙ`, `n ≥ 1`**:
`∫ Heₙ dμ = 0` for all `n ≥ 1` gives `μ = γ`, by the inverse expansion of the powers. -/
theorem eq_gaussianReal_of_integral_hermite {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμk : ∀ k : ℕ, Integrable (fun x => x ^ k) μ)
    (h : ∀ n : ℕ, 0 < n → ∫ x, aeval x (hermite n) ∂μ = 0) : μ = γ := by
  have hH : ∀ m : ℕ, ∫ x, aeval x (hermite m) ∂μ = ∫ x, aeval x (hermite m) ∂γ := fun m => by
    rcases m with _ | m
    · simp
    · rw [h _ m.succ_pos]
      have := integral_aeval_hermite_mul_aeval_hermite_gaussianReal (m + 1) 0
      simp only [hermite_zero, map_one, mul_one] at this
      rw [this]; simp
  refine eq_of_integral_pow_eq (fun s => integrable_exp_mul_gaussianReal s) hμk
    integrable_pow_gaussianReal fun k => ?_
  have e : ∀ ρ : Measure ℝ, (∀ k : ℕ, Integrable (fun x => x ^ k) ρ) →
      ∫ x, x ^ k ∂ρ = ∑ j ∈ Finset.range (k / 2 + 1), (k.choose (2 * j) : ℝ) *
        (((2 * j - 1)‼ : ℕ) : ℝ) * ∫ x, aeval x (hermite (k - 2 * j)) ∂ρ := fun ρ hρ => by
    simp_rw [pow_eq_sum_hermite k]
    rw [integral_finsetSum _ fun j _ => (integrable_aeval_of_integrable_pow hρ _).const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  rw [e μ hμk, e γ integrable_pow_gaussianReal]
  simp_rw [hH]

/-- **`γ` is the only invariant measure of the Ornstein–Uhlenbeck semigroup**: a probability measure
`μ` with all moments and `∫ Pₜ p dμ = ∫ p dμ` for every polynomial `p` and one `t > 0`, where
`Pₜ p(x) = ∫ p(e^{−t} x + √(1 − e^{−2t}) y) dγ(y)`, is `γ`: on `Heₙ`, `Pₜ` is `e^{−nt}`. -/
theorem eq_gaussianReal_of_ornsteinUhlenbeck_invariant {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμk : ∀ k : ℕ, Integrable (fun x => x ^ k) μ) {t : ℝ} (ht : 0 < t)
    (hinv : ∀ p : ℝ[X], ∫ x, (∫ y, p.eval (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) ∂γ) ∂μ =
      ∫ x, p.eval x ∂μ) : μ = γ := by
  refine eq_gaussianReal_of_integral_hermite hμk fun n hn => ?_
  have h := hinv (hermiteReal n)
  simp_rw [eval_hermiteReal, integral_aeval_hermite_mehler ht.le, integral_const_mul] at h
  have hlt : rexp (-(n * t)) < 1 := by
    rw [Real.exp_lt_one_iff]; have : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  have : (1 - rexp (-(n * t))) * ∫ x, aeval x (hermite n) ∂μ = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · exact h1

/-- The moment equation of a measure stable under `(X + Y)/√2`:
`(√2)ᵏ mₖ = ∑_j C(k, j) mⱼ mₖ₋ⱼ`. -/
theorem sqrt_two_pow_mul_integral_pow_of_map_eq {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hk : ∀ k : ℕ, Integrable (fun x => x ^ k) ρ)
    (hst : (ρ.prod ρ).map (fun q : ℝ × ℝ => (q.1 + q.2) / √2) = ρ) (k : ℕ) :
    √2 ^ k * ∫ x, x ^ k ∂ρ = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (∫ x, x ^ j ∂ρ) * ∫ x, x ^ (k - j) ∂ρ := by
  have hs : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  conv_lhs => rw [← hst]
  rw [integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  have e : ∀ q : ℝ × ℝ, √2 ^ k * ((q.1 + q.2) / √2) ^ k = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (q.1 ^ j * q.2 ^ (k - j)) := fun q => by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hs), add_pow]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => ((hk j).mul_prod (hk (k - j))).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_prod_mul (fun x : ℝ => x ^ j) (fun x : ℝ => x ^ (k - j)), mul_assoc]

/-- **Pólya's characterization of the Gaussian**: a probability measure on `ℝ` with all moments,
`∫ x² dμ = 1` and invariant under `(X + Y)/√2` for independent `X, Y ∼ μ` is `γ`. -/
theorem eq_gaussianReal_of_map_add_div_sqrt_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμk : ∀ k : ℕ, Integrable (fun x => x ^ k) μ) (h2 : ∫ x, x ^ 2 ∂μ = 1)
    (hst : (μ.prod μ).map (fun q : ℝ × ℝ => (q.1 + q.2) / √2) = μ) : μ = γ := by
  have hγ : ((γ).prod γ).map (fun q : ℝ × ℝ => (q.1 + q.2) / √2) = γ := by
    have hab : (1 / √2) ^ 2 + (1 / √2) ^ 2 = (1 : ℝ) := by
      rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    conv_rhs => rw [← map_prod_gaussianReal hab]
    congr 1; funext q; ring
  have Eμ := sqrt_two_pow_mul_integral_pow_of_map_eq hμk hst
  have Eγ := sqrt_two_pow_mul_integral_pow_of_map_eq integrable_pow_gaussianReal hγ
  refine eq_of_integral_pow_eq (fun s => integrable_exp_mul_gaussianReal s) hμk
    integrable_pow_gaussianReal fun k => ?_
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | _ | n
    · simp
    · -- `m₁ = √2 m₁`
      have h1 : ∀ ρ : Measure ℝ, (√2 ^ 1 * ∫ x, x ^ 1 ∂ρ = ∑ j ∈ Finset.range 2,
          ((1 : ℕ).choose j : ℝ) * (∫ x, x ^ j ∂ρ) * ∫ x, x ^ (1 - j) ∂ρ) →
          IsProbabilityMeasure ρ → ∫ x, x ^ 1 ∂ρ = 0 := fun ρ hE _ => by
        simp [Finset.sum_range_succ] at hE
        have hs : √2 ≠ 2 := by
          intro h; have := Real.sq_sqrt (zero_le_two (α := ℝ)); rw [h] at this; norm_num at this
        have : (√2 - 2) * ∫ x, x ∂ρ = 0 := by linarith
        simpa [sub_ne_zero.2 hs] using this
      rw [h1 μ (Eμ 1) inferInstance, h1 γ (Eγ 1) inferInstance]
    · rw [h2]; simpa using (integral_pow_two_mul_gaussianReal 1).symm
    · -- `k = n + 3`: `(√2^k − 2) mₖ` is the same sum of lower moments for `μ` and `γ`
      set k := n + 1 + 1 + 1
      have hsplit : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ →
          √2 ^ k * ∫ x, x ^ k ∂ρ = ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * (∫ x, x ^ j ∂ρ) * ∫ x, x ^ (k - j) ∂ρ →
          (√2 ^ k - 2) * ∫ x, x ^ k ∂ρ = ∑ j ∈ Finset.range (n + 2),
            (k.choose (j + 1) : ℝ) * (∫ x, x ^ (j + 1) ∂ρ) * ∫ x, x ^ (k - (j + 1)) ∂ρ :=
        fun ρ _ hE => by
        have h0 : ∫ x, x ^ 0 ∂ρ = 1 := by simp
        rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hE
        simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, h0,
          mul_one, one_mul, Nat.cast_one] at hE
        linarith
      have hμs := hsplit μ inferInstance (Eμ k)
      have hγs := hsplit γ inferInstance (Eγ k)
      have hsum : ∑ j ∈ Finset.range (n + 2),
            (k.choose (j + 1) : ℝ) * (∫ x, x ^ (j + 1) ∂μ) * ∫ x, x ^ (k - (j + 1)) ∂μ =
          ∑ j ∈ Finset.range (n + 2),
            (k.choose (j + 1) : ℝ) * (∫ x, x ^ (j + 1) ∂γ) * ∫ x, x ^ (k - (j + 1)) ∂γ :=
        Finset.sum_congr rfl fun j hj => by
          rw [Finset.mem_range] at hj
          rw [ih (j + 1) (by omega), ih (k - (j + 1)) (by omega)]
      have hne : √2 ^ k - 2 ≠ 0 := by
        have h8 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
        have h1 : 1 < √2 := by
          rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
        have : √2 ^ 2 < √2 ^ k := pow_lt_pow_right₀ h1 (by omega)
        linarith
      rw [hsum] at hμs
      exact mul_left_cancel₀ hne (hμs.trans hγs.symm)

/-- The moment equation of a measure stable under `aX + bY`: `mₖ = ∑_j C(k, j) aʲ bᵏ⁻ʲ mⱼ mₖ₋ⱼ`. -/
theorem integral_pow_of_map_eq {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hk : ∀ k : ℕ, Integrable (fun x => x ^ k) ρ) {a b : ℝ}
    (hst : (ρ.prod ρ).map (fun q : ℝ × ℝ => a * q.1 + b * q.2) = ρ) (k : ℕ) :
    ∫ x, x ^ k ∂ρ = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * a ^ j * b ^ (k - j) * (∫ x, x ^ j ∂ρ) * ∫ x, x ^ (k - j) ∂ρ := by
  conv_lhs => rw [← hst]
  rw [integral_map (by fun_prop) (by fun_prop)]
  have e : ∀ q : ℝ × ℝ, (a * q.1 + b * q.2) ^ k = ∑ j ∈ Finset.range (k + 1),
      ((k.choose j : ℝ) * a ^ j * b ^ (k - j)) * (q.1 ^ j * q.2 ^ (k - j)) := fun q => by
    rw [add_pow]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => ((hk j).mul_prod (hk (k - j))).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_prod_mul (fun x : ℝ => x ^ j) (fun x : ℝ => x ^ (k - j))]
  ring

/-- **The Pólya–Maxwell characterization of the Gaussian**: for `a, b > 0` with `a² + b² = 1`, a
probability measure with all moments, `∫ x² dμ = 1` and invariant under `aX + bY` for independent
`X, Y ∼ μ` is `γ`. -/
theorem eq_gaussianReal_of_map_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμk : ∀ k : ℕ, Integrable (fun x => x ^ k) μ) (h2 : ∫ x, x ^ 2 ∂μ = 1) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = 1)
    (hst : (μ.prod μ).map (fun q : ℝ × ℝ => a * q.1 + b * q.2) = μ) : μ = γ := by
  have Eμ := integral_pow_of_map_eq hμk hst
  have Eγ := integral_pow_of_map_eq integrable_pow_gaussianReal (map_prod_gaussianReal hab)
  have ha1 : a < 1 := by nlinarith
  have hb1 : b < 1 := by nlinarith
  refine eq_of_integral_pow_eq (fun s => integrable_exp_mul_gaussianReal s) hμk
    integrable_pow_gaussianReal fun k => ?_
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | _ | n
    · simp
    · -- `m₁ = (a + b) m₁` with `a + b > 1`
      have h1 : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → (∫ x, x ^ 1 ∂ρ = ∑ j ∈ Finset.range 2,
          ((1 : ℕ).choose j : ℝ) * a ^ j * b ^ (1 - j) * (∫ x, x ^ j ∂ρ) * ∫ x, x ^ (1 - j) ∂ρ) →
          ∫ x, x ^ 1 ∂ρ = 0 := fun ρ _ hE => by
        simp [Finset.sum_range_succ] at hE
        have hab1 : a + b - 1 ≠ 0 := by nlinarith
        have : (a + b - 1) * ∫ x, x ∂ρ = 0 := by linarith
        simpa [hab1] using this
      rw [h1 μ inferInstance (Eμ 1), h1 γ inferInstance (Eγ 1)]
    · rw [h2]; simpa using (integral_pow_two_mul_gaussianReal 1).symm
    · set k := n + 1 + 1 + 1
      have hsplit : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ →
          ∫ x, x ^ k ∂ρ = ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * a ^ j * b ^ (k - j) * (∫ x, x ^ j ∂ρ) * ∫ x, x ^ (k - j) ∂ρ →
          (1 - a ^ k - b ^ k) * ∫ x, x ^ k ∂ρ = ∑ j ∈ Finset.range (n + 2),
            (k.choose (j + 1) : ℝ) * a ^ (j + 1) * b ^ (k - (j + 1)) * (∫ x, x ^ (j + 1) ∂ρ) *
              ∫ x, x ^ (k - (j + 1)) ∂ρ := fun ρ _ hE => by
        have h0 : ∫ _x : ℝ, (1 : ℝ) ∂ρ = 1 := by simp
        rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hE
        simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero] at hE
        simp only [h0, mul_one, one_mul, Nat.cast_one, pow_zero] at hE
        linarith
      have hμs := hsplit μ inferInstance (Eμ k)
      have hγs := hsplit γ inferInstance (Eγ k)
      have hsum : ∑ j ∈ Finset.range (n + 2),
            (k.choose (j + 1) : ℝ) * a ^ (j + 1) * b ^ (k - (j + 1)) * (∫ x, x ^ (j + 1) ∂μ) *
              ∫ x, x ^ (k - (j + 1)) ∂μ =
          ∑ j ∈ Finset.range (n + 2),
            (k.choose (j + 1) : ℝ) * a ^ (j + 1) * b ^ (k - (j + 1)) * (∫ x, x ^ (j + 1) ∂γ) *
              ∫ x, x ^ (k - (j + 1)) ∂γ :=
        Finset.sum_congr rfl fun j hj => by
          rw [Finset.mem_range] at hj
          rw [ih (j + 1) (by omega), ih (k - (j + 1)) (by omega)]
      have hne : 1 - a ^ k - b ^ k ≠ 0 := by
        have h3 : a ^ k < a ^ 2 := pow_lt_pow_right_of_lt_one₀ ha ha1 (by omega)
        have h4 : b ^ k < b ^ 2 := pow_lt_pow_right_of_lt_one₀ hb hb1 (by omega)
        linarith
      rw [hsum] at hμs
      exact mul_left_cancel₀ hne (hμs.trans hγs.symm)

/-- The characteristic function of the image of `μ ⊗ μ` under `(x, y) ↦ a x + b y`:
`φ(a t) φ(b t)`. -/
theorem charFun_map_prod_add {μ : Measure ℝ} [IsProbabilityMeasure μ] (a b t : ℝ) :
    charFun ((μ.prod μ).map (fun q : ℝ × ℝ => a * q.1 + b * q.2)) t =
      charFun μ (a * t) * charFun μ (b * t) := by
  have h1 : (fun q : ℝ × ℝ => a * q.1 + b * q.2) =
      (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map (a * ·) (b * ·) := rfl
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  change charFun ((μ.map (a * ·)) ∗ (μ.map (b * ·))) t = _
  rw [charFun_conv, charFun_map_mul, charFun_map_mul, mul_comm a, mul_comm b]

/-- **Cauchy's equation on `[0, ∞)`**: a continuous `L` additive on `[0, ∞)` is linear there,
`L x = x L(1)`, through the rationals `⌊k x⌋/k`. -/
theorem eq_mul_of_add_of_continuous {L : ℝ → ℝ} (hc : Continuous L)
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
  have h1 : Tendsto (fun k : ℕ => L ((⌊x * k⌋₊ : ℝ) / k)) atTop (𝓝 (L x)) :=
    (hc.tendsto x).comp ht
  have h2 : Tendsto (fun k : ℕ => L ((⌊x * k⌋₊ : ℝ) / k)) atTop (𝓝 (x * L 1)) := by
    refine (ht.mul_const (L 1)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact (hq _ k hk).symm
  exact tendsto_nhds_unique h1 h2

/-- **The Herschel–Maxwell characterization of the centred Gaussians**: a probability measure `μ`
on `ℝ` with `(μ ⊗ μ).map (a x + b y) = μ` whenever `a² + b² = 1` is `N(0, v)` for some `v ≥ 0`, with
no moment assumption: its characteristic function is real, even and `≥ 0`, with
`ψ(s) ψ(u) = ψ(√(s² + u²))`, so `x ↦ log ψ(√x)` is continuous and additive on `[0, ∞)`, hence linear. -/
theorem exists_eq_gaussianReal_of_map_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      (μ.prod μ).map (fun q : ℝ × ℝ => a * q.1 + b * q.2) = μ) :
    ∃ v : ℝ≥0, μ = gaussianReal 0 v := by
  set ψ := charFun μ
  have hrel : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ∀ t, ψ t = ψ (a * t) * ψ (b * t) :=
    fun a b hab t => by rw [← charFun_map_prod_add, h a b hab]
  have hψ0 : ψ 0 = 1 := by simp [ψ, charFun_zero]
  have hneg : ∀ t, ψ (-t) = ψ t := fun t => by
    have := hrel (-1) 0 (by norm_num) t
    simp only [neg_mul, one_mul, zero_mul, hψ0, mul_one] at this
    exact this.symm
  have hreal : ∀ t, ψ t = ((ψ t).re : ℂ) := fun t => by
    have h1 := charFun_neg (μ := μ) t
    change ψ (-t) = _ at h1
    rw [hneg] at h1
    exact (Complex.conj_eq_iff_re.1 h1.symm).symm
  set f : ℝ → ℝ := fun t => (ψ t).re
  have hfc : Continuous f := Complex.continuous_re.comp continuous_charFun
  have hf0 : f 0 = 1 := by simp [f, hψ0]
  have hfrel : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ∀ t, f t = f (a * t) * f (b * t) := fun a b hab t => by
    have := hrel a b hab t
    rw [hreal t, hreal (a * t), hreal (b * t)] at this
    exact_mod_cast this
  have hfle : ∀ t, f t ≤ 1 := fun t =>
    (Complex.re_le_norm _).trans (norm_charFun_le_one t)
  have hsum : ∀ s u, f s * f u = f √(s ^ 2 + u ^ 2) := fun s u => by
    set r := √(s ^ 2 + u ^ 2)
    rcases (Real.sqrt_nonneg (s ^ 2 + u ^ 2)).lt_or_eq with hr | hr
    · have hr2 : r ^ 2 = s ^ 2 + u ^ 2 := Real.sq_sqrt (by positivity)
      have hab : (s / r) ^ 2 + (u / r) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, ← hr2, div_self (by positivity)]
      rw [hfrel _ _ hab r, div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne']
    · have h0 : s ^ 2 + u ^ 2 = 0 := by
        have := Real.sqrt_eq_zero'.1 hr.symm; nlinarith [sq_nonneg s, sq_nonneg u]
      have hs : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg u]
      have hu : u = 0 := by nlinarith [sq_nonneg s, sq_nonneg u]
      rw [show r = 0 from hr.symm, hs, hu, hf0, mul_one]
  set g : ℝ → ℝ := fun x => f √x
  have hgc : Continuous g := hfc.comp Real.continuous_sqrt
  have hg0 : g 0 = 1 := by simp [g, hf0]
  have hg : ∀ x y, 0 ≤ x → 0 ≤ y → g (x + y) = g x * g y := fun x y hx hy => by
    simp only [g]
    rw [hsum, Real.sq_sqrt hx, Real.sq_sqrt hy]
  have hgnn : ∀ x, 0 ≤ g x := fun x => by
    rcases le_or_gt 0 x with hx | hx
    · have := hg (x / 2) (x / 2) (by positivity) (by positivity)
      rw [add_halves] at this
      rw [this]; exact mul_self_nonneg _
    · simp [g, Real.sqrt_eq_zero'.2 hx.le, hf0]
  have hgpos : ∀ x, 0 < g x := fun x => by
    refine (hgnn x).lt_of_ne fun hx0 => ?_
    rcases le_or_gt 0 x with hx | hx
    · have hz : ∀ n : ℕ, g (x / 2 ^ n) = 0 := fun n => by
        induction n with
        | zero => simpa using hx0.symm
        | succ n ih =>
          have := hg (x / 2 ^ (n + 1)) (x / 2 ^ (n + 1)) (by positivity) (by positivity)
          rw [show x / 2 ^ (n + 1) + x / 2 ^ (n + 1) = x / 2 ^ n by rw [pow_succ]; ring, ih] at this
          exact mul_self_eq_zero.1 this.symm
      have ht : Tendsto (fun n : ℕ => x / 2 ^ n) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      have h1 := (hgc.tendsto 0).comp ht
      simp only [Function.comp_def, hz, hg0] at h1
      exact one_ne_zero (tendsto_nhds_unique h1 tendsto_const_nhds)
    · simp [g, Real.sqrt_eq_zero'.2 hx.le, hf0] at hx0
  set L : ℝ → ℝ := fun x => Real.log (g x)
  have hLc : Continuous L := hgc.log fun x => (hgpos x).ne'
  have hL : ∀ x, 0 ≤ x → L x = x * L 1 := fun x hx =>
    eq_mul_of_add_of_continuous hLc (fun x y hx hy => by
      simp only [L]; rw [hg x y hx hy, Real.log_mul (hgpos x).ne' (hgpos y).ne']) hx
  have hL1 : L 1 ≤ 0 := Real.log_nonpos (hgnn 1) (hfle _)
  set v : ℝ≥0 := ⟨-2 * L 1, by linarith⟩
  refine ⟨v, Measure.ext_of_charFun (funext fun t => ?_)⟩
  rw [charFun_gaussianReal]
  change ψ t = _
  have hft : f t = g (t ^ 2) := by
    simp only [g, Real.sqrt_sq_eq_abs]
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht]; simp only [f]; rw [hneg]
  have hgt : g (t ^ 2) = Real.exp (t ^ 2 * L 1) := by
    rw [← hL _ (sq_nonneg t)]; exact (Real.exp_log (hgpos _)).symm
  rw [hreal t]
  change ((f t : ℝ) : ℂ) = _
  rw [hft, hgt, Complex.ofReal_exp]
  congr 1
  have hv : ((v : ℝ) : ℂ) = ((-2 * L 1 : ℝ) : ℂ) := rfl
  rw [hv]
  push_cast
  ring

/-- The characteristic function of `γ ⊗ γ` on `ℝ²`: `exp(−(L(1, 0)² + L(0, 1)²)/2)`. -/
theorem charFunDual_prod_gaussianReal (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual ((γ).prod γ) L = cexp (-((L (1, 0) ^ 2 + L (0, 1) ^ 2 : ℝ) : ℂ) / 2) := by
  have hL : ∀ q : ℝ × ℝ, L q = L (1, 0) * q.1 + L (0, 1) * q.2 := fun q => by
    have : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [charFunDual_apply]
  have e : ∀ q : ℝ × ℝ, cexp ((L q : ℂ) * I) =
      cexp (((L (1, 0) * q.1 : ℝ) : ℂ) * I) * cexp (((L (0, 1) * q.2 : ℝ) : ℂ) * I) := fun q => by
    rw [← Complex.exp_add, hL q]; push_cast; ring_nf
  simp_rw [e]
  rw [integral_prod_mul (fun x : ℝ => cexp (((L (1, 0) * x : ℝ) : ℂ) * I))
    (fun y : ℝ => cexp (((L (0, 1) * y : ℝ) : ℂ) * I))]
  have h1 := charFun_gaussianReal (μ := 0) (v := 1) (L (1, 0))
  have h2 := charFun_gaussianReal (μ := 0) (v := 1) (L (0, 1))
  rw [charFun_apply_real] at h1 h2
  push_cast at h1 h2 ⊢
  rw [h1, h2, ← Complex.exp_add]
  congr 1
  ring

/-- **`γ ⊗ γ` is rotation invariant**: `(x, y) ↦ (a x − b y, b x + a y)` preserves it for
`a² + b² = 1`, both measures having the characteristic function `exp(−|ξ|²/2)`. -/
theorem map_rotation_prod_gaussianReal {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ((γ).prod γ).map (fun q : ℝ × ℝ => (a * q.1 - b * q.2, b * q.1 + a * q.2)) = (γ).prod γ := by
  set R : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (a • ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (b • ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hR : ⇑R = fun q : ℝ × ℝ => (a * q.1 - b * q.2, b * q.1 + a * q.2) := by
    funext q; simp [R]
  rw [← hR]
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_map, charFunDual_prod_gaussianReal, charFunDual_prod_gaussianReal]
  congr 3
  norm_cast
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hR, mul_one, mul_zero, sub_zero,
    zero_add, zero_sub, add_zero]
  have e1 : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have e2 : ((-b, a) : ℝ × ℝ) = (-b) • ((1 : ℝ), (0 : ℝ)) + a • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e1, e2, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  linear_combination (L (1, 0) ^ 2 + L (0, 1) ^ 2) * hab

/-- **The maximum of three independent standard Gaussians has mean `3/(2√π)`**: `max − min` of
three reals is half the sum of their three distances, `E min = −E max` by `x ↦ −x`, and each pair
has `E|X − Y| = 2/√π`. -/
theorem integral_max_three_gaussianReal :
    ∫ q, max q.1 (max q.2.1 q.2.2)
      ∂((gaussianReal 0 1).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) = 3 / (2 * √π) := by
  set μ := (γ).prod ((γ).prod γ)
  -- marginals of pairs
  have P12 : ∀ F : ℝ × ℝ → ℝ, ∫ q, F (q.1, q.2.1) ∂μ = ∫ p, F p ∂((γ).prod γ) := fun F => by
    rw [← (measurePreserving_prodAssoc (γ) (γ) (γ)).integral_comp' (fun q => F (q.1, q.2.1))]
    simp only [MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply]
    exact integral_fun_fst (f := F) |>.trans (by simp)
  have P23 : ∀ F : ℝ × ℝ → ℝ, ∫ q, F q.2 ∂μ = ∫ p, F p ∂((γ).prod γ) := fun F => by
    rw [integral_fun_snd]; simp
  set eS : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm
  have hswap : MeasurePreserving eS μ μ :=
    (MeasurePreserving.id (γ)).prod (Measure.measurePreserving_swap (μ := (γ)) (ν := (γ)))
  have P13 : ∀ F : ℝ × ℝ → ℝ, ∫ q, F (q.1, q.2.2) ∂μ = ∫ p, F p ∂((γ).prod γ) := fun F => by
    rw [← P12, ← hswap.integral_comp' (fun q => F (q.1, q.2.1))]
    rfl
  have hd : ∫ p, |p.1 - p.2| ∂((γ).prod γ) = 2 / √π := integral_abs_sub_prod_gaussianReal
  have hπ : (0 : ℝ) < √π := Real.sqrt_pos.2 Real.pi_pos
  have i12 : ∫ q, |q.1 - q.2.1| ∂μ = 2 / √π := (P12 fun p => |p.1 - p.2|).trans hd
  have i23 : ∫ q, |q.2.1 - q.2.2| ∂μ = 2 / √π := (P23 fun p => |p.1 - p.2|).trans hd
  have i13 : ∫ q, |q.1 - q.2.2| ∂μ = 2 / √π := (P13 fun p => |p.1 - p.2|).trans hd
  have ne : (2 : ℝ) / √π ≠ 0 := by positivity
  have I12 : Integrable (fun q : ℝ × ℝ × ℝ => |q.1 - q.2.1|) μ :=
    .of_integral_ne_zero (i12 ▸ ne)
  have I23 : Integrable (fun q : ℝ × ℝ × ℝ => |q.2.1 - q.2.2|) μ :=
    .of_integral_ne_zero (i23 ▸ ne)
  have I13 : Integrable (fun q : ℝ × ℝ × ℝ => |q.1 - q.2.2|) μ :=
    .of_integral_ne_zero (i13 ▸ ne)
  -- integrability of the extremes
  have hid : Integrable (fun x : ℝ => x) γ := (memLp_id_gaussianReal 1).integrable le_rfl
  have h1 : Integrable (fun q : ℝ × ℝ × ℝ => q.1) μ := hid.comp_fst _
  have h2 : Integrable (fun q : ℝ × ℝ × ℝ => q.2.1) μ := (hid.comp_fst (γ)).comp_snd (γ)
  have h3 : Integrable (fun q : ℝ × ℝ × ℝ => q.2.2) μ := (hid.comp_snd (γ)).comp_snd (γ)
  have hb := ((h1.norm.add h2.norm).add h3.norm)
  have hmaxb : ∀ a b : ℝ, |max a b| ≤ |a| + |b| := fun a b =>
    (abs_max_le_max_abs_abs).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  have hminb : ∀ a b : ℝ, |min a b| ≤ |a| + |b| := fun a b =>
    (abs_min_le_max_abs_abs).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  have IM : Integrable (fun q : ℝ × ℝ × ℝ => max q.1 (max q.2.1 q.2.2)) μ :=
    hb.mono' (by fun_prop) (Eventually.of_forall fun q => by
      simp only [Real.norm_eq_abs, Pi.add_apply]
      linarith [hmaxb q.1 (max q.2.1 q.2.2), hmaxb q.2.1 q.2.2])
  have Im : Integrable (fun q : ℝ × ℝ × ℝ => min q.1 (min q.2.1 q.2.2)) μ :=
    hb.mono' (by fun_prop) (Eventually.of_forall fun q => by
      simp only [Real.norm_eq_abs, Pi.add_apply]
      linarith [hminb q.1 (min q.2.1 q.2.2), hminb q.2.1 q.2.2])
  -- symmetry
  have hneg : MeasurePreserving (fun x : ℝ => -x) (γ) (γ) :=
    ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  set eN : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ := MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ)
    (MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.neg ℝ))
  have hψ : MeasurePreserving eN μ μ := hneg.prod (hneg.prod hneg)
  have hmin : ∫ q, min q.1 (min q.2.1 q.2.2) ∂μ = -∫ q, max q.1 (max q.2.1 q.2.2) ∂μ := by
    rw [← integral_neg, ← hψ.integral_comp' (fun q => -max q.1 (max q.2.1 q.2.2))]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    show min q.1 (min q.2.1 q.2.2) = -max (-q.1) (max (-q.2.1) (-q.2.2))
    rw [max_neg_neg, max_neg_neg, neg_neg]
  -- `max − min` as distances
  have hpt : ∀ q : ℝ × ℝ × ℝ, max q.1 (max q.2.1 q.2.2) - min q.1 (min q.2.1 q.2.2) =
      (|q.1 - q.2.1| + |q.2.1 - q.2.2| + |q.1 - q.2.2|) / 2 := fun q => by
    rw [← max_sub_min_eq_abs, ← max_sub_min_eq_abs, ← max_sub_min_eq_abs]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  have hsum : ∫ q, (max q.1 (max q.2.1 q.2.2) - min q.1 (min q.2.1 q.2.2)) ∂μ = 3 / √π := by
    simp_rw [hpt]
    rw [integral_div, integral_add (f := fun q : ℝ × ℝ × ℝ => |q.1 - q.2.1| + |q.2.1 - q.2.2|)
      (I12.add I23) I13, integral_add I12 I23, i12, i23, i13]
    ring
  rw [integral_sub IM Im, hmin, sub_neg_eq_add] at hsum
  rw [show (3 : ℝ) / (2 * √π) = (3 / √π) / 2 by field_simp, ← hsum]
  ring


end CliffordAnalysis
