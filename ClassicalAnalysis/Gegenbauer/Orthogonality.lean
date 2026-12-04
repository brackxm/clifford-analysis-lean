/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.Gegenbauer.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Orthogonality and norms of the Gegenbauer polynomials on `[−1, 1]`

For `μ > −1/2` the weight `(1 − t²)^{μ − 1/2}` is integrable on `(−1, 1)`
(`intervalIntegrable_gegenbauerWeight`), and the Gegenbauer polynomials `C_k^μ` of
`Gegenbauer/Basic.lean` are orthogonal for it [DLMF, (18.2.1) and Table 18.3.1]:

`∫_{−1}^{1} (1 − t²)^{μ − 1/2} C_k^μ(t) C_l^μ(t) dt = 0`,  `k ≠ l`

(`integral_gegenbauerPolynomial_mul_gegenbauerPolynomial`), with the norms
[DLMF, (18.2.5) and Table 18.3.1]

`h_k = ∫_{−1}^{1} (1 − t²)^{μ − 1/2} (C_k^μ(t))² dt = 2^{1−2μ} π Γ(k + 2μ) / ((k + μ) Γ(μ)² k!)`

for `μ > −1/2`, `μ ≠ 0` (`integral_gegenbauerPolynomial_sq`).  At `μ = 0` the polynomials
`C_k^0`, `k ≥ 1`, vanish in this normalization (their leading coefficient `2^k (0)_k / k!` is
`0`), the closed form is undefined, and only `h_0 = π` survives; the recurrence
`integral_gegenbauerPolynomial_sq_succ` holds for every `μ > −1/2`.  The hypothesis `μ > −1/2` is
exactly the integrability of the weight.

The proofs are the Sturm–Liouville ones.  For a polynomial `p`, the function
`(1 − t²)^{μ + 1/2} p(t)` is continuous on `[−1, 1]`, vanishes at `±1` and has derivative
`(1 − t²)^{μ − 1/2} ((1 − t²) p' − (2μ + 1) t p)` on `(−1, 1)`, so the weighted integral of the
latter vanishes (`gegenbauerIntegral_sturmLiouville`); no boundary term needs a limit, also for
`−1/2 < μ < 1/2` where the weight is unbounded.  Applied to the Wronskian `C_k' C_l − C_k C_l'`
and the differential equation it gives `(l(l + 2μ) − k(k + 2μ)) ∫ C_k C_l w = 0`.  The norms
follow from the three-term recurrence and orthogonality,
`(k + 1)(k + 1 + μ) h_{k+1} = (k + μ)(k + 2μ) h_k`, and from the Beta integral
`h_0 = ∫_{−1}^{1} (1 − t²)^{μ − 1/2} dt = √π Γ(μ + 1/2) / Γ(μ + 1)` (`integral_gegenbauerWeight`),
obtained from mathlib's `Complex.betaIntegral` by `t = 2s − 1` and matched to the table through
Legendre's duplication formula.  The Beta integral after `u = √s`,
`∫₀¹ u^β (1 − u²)^γ du = Γ((β+1)/2) Γ(γ+1)/(2 Γ((β+1)/2 + γ + 1))` for `β, γ > −1`
(`integral_rpow_mul_one_sub_sq_rpow`, `intervalIntegrable_rpow_mul_one_sub_sq_rpow`), is the one
[GR, pp. 426–427] and the plane-wave constants integrate against.

[DSS92, III.1.1, p. 282] uses the Gegenbauer polynomials on the line without stating their
orthogonality; the table entries above were checked against DLMF §18.3.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Real

namespace ClassicalAnalysis

open Polynomial MeasureTheory intervalIntegral Set

/-! ### The weight -/

/-- `(1 − t)^ν` is interval integrable on `[0, 1]` for `ν > −1`. -/
theorem intervalIntegrable_one_sub_rpow {ν : ℝ} (hν : -1 < ν) :
    IntervalIntegrable (fun t : ℝ => (1 - t) ^ ν) volume 0 1 := by
  simpa using (intervalIntegrable_rpow' (a := 1) (b := 0) hν).comp_sub_left 1

/-- `(1 − t²)^ν` is interval integrable on `[0, 1]` for `ν > −1`. -/
theorem intervalIntegrable_one_sub_sq_rpow_zero_one {ν : ℝ} (hν : -1 < ν) :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ ν) volume 0 1 := by
  have hc : ContinuousOn (fun t : ℝ => (1 + t) ^ ν) (uIcc 0 1) := by
    refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    exact Or.inl (by linarith [hx.1])
  refine ((intervalIntegrable_one_sub_rpow hν).mul_continuousOn hc).congr fun t ht => ?_
  rw [uIoc_of_le zero_le_one] at ht
  show (1 - t) ^ ν * (1 + t) ^ ν = (1 - t ^ 2) ^ ν
  rw [← Real.mul_rpow (by linarith [ht.2]) (by linarith [ht.1])]
  ring_nf

/-- **The Gegenbauer weight** `(1 − t²)^ν` is interval integrable on `[−1, 1]` for `ν > −1`,
i.e. `(1 − t²)^{μ − 1/2}` for `μ > −1/2`. -/
theorem intervalIntegrable_gegenbauerWeight {ν : ℝ} (hν : -1 < ν) :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ ν) volume (-1) 1 := by
  have h := intervalIntegrable_one_sub_sq_rpow_zero_one hν
  have hneg : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ ν) volume (-0) (-1) := by
    simpa only [neg_sq] using (IntervalIntegrable.iff_comp_neg (by finiteness)).mp h
  exact (by simpa using hneg.symm : IntervalIntegrable _ volume (-1) 0).trans h

/-- The weighted integral `∫_{−1}^{1} (1 − t²)^{μ − 1/2} p(t) dt` of a polynomial `p`. -/
def gegenbauerIntegral (μ : ℝ) (p : ℝ[X]) : ℝ :=
  ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) * p.eval t

/-- The weighted integrand is interval integrable on `[−1, 1]` for `μ > −1/2`. -/
theorem intervalIntegrable_gegenbauerIntegrand {μ : ℝ} (hμ : -1 / 2 < μ) (p : ℝ[X]) :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (μ - 1 / 2) * p.eval t) volume (-1) 1 :=
  (intervalIntegrable_gegenbauerWeight (by linarith)).mul_continuousOn p.continuous.continuousOn

/-- `gegenbauerIntegral μ` is additive for `μ > −1/2`. -/
theorem gegenbauerIntegral_add {μ : ℝ} (hμ : -1 / 2 < μ) (p q : ℝ[X]) :
    gegenbauerIntegral μ (p + q) = gegenbauerIntegral μ p + gegenbauerIntegral μ q := by
  simp only [gegenbauerIntegral, eval_add, mul_add]
  exact integral_add (intervalIntegrable_gegenbauerIntegrand hμ p)
    (intervalIntegrable_gegenbauerIntegrand hμ q)

/-- `gegenbauerIntegral μ` commutes with subtraction for `μ > −1/2`. -/
theorem gegenbauerIntegral_sub {μ : ℝ} (hμ : -1 / 2 < μ) (p q : ℝ[X]) :
    gegenbauerIntegral μ (p - q) = gegenbauerIntegral μ p - gegenbauerIntegral μ q := by
  simp only [gegenbauerIntegral, eval_sub, mul_sub]
  exact integral_sub (intervalIntegrable_gegenbauerIntegrand hμ p)
    (intervalIntegrable_gegenbauerIntegrand hμ q)

/-- Constants pull out of `gegenbauerIntegral μ`. -/
theorem gegenbauerIntegral_C_mul (μ c : ℝ) (p : ℝ[X]) :
    gegenbauerIntegral μ (C c * p) = c * gegenbauerIntegral μ p := by
  simp only [gegenbauerIntegral, eval_mul, eval_C, ← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  ring

/-! ### The Sturm–Liouville identity -/

/-- **The Sturm–Liouville identity**: for `μ > −1/2` and every polynomial `p`,
`∫_{−1}^{1} (1 − t²)^{μ − 1/2} ((1 − t²) p'(t) − (2μ + 1) t p(t)) dt = 0`, the integrand being
the derivative of `(1 − t²)^{μ + 1/2} p(t)`, which vanishes at `±1`. -/
theorem gegenbauerIntegral_sturmLiouville {μ : ℝ} (hμ : -1 / 2 < μ) (p : ℝ[X]) :
    gegenbauerIntegral μ ((1 - X ^ 2) * derivative p - C (2 * μ + 1) * X * p) = 0 := by
  set G : ℝ → ℝ := fun t => (1 - t ^ 2) ^ (μ + 1 / 2) * p.eval t with hG
  have hpos : 0 < μ + 1 / 2 := by linarith
  have hcont : Continuous G :=
    ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ => Or.inr hpos.le).mul
      p.continuous
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt G
      ((1 - t ^ 2) ^ (μ - 1 / 2) *
        ((1 - X ^ 2) * derivative p - C (2 * μ + 1) * X * p).eval t) t := by
    intro t ht
    have hne : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_sub 1
    have h2 := (h1.rpow_const (p := μ + 1 / 2) (Or.inl hne)).mul (p.hasDerivAt t)
    convert h2 using 1
    have hsplit : (1 - t ^ 2) ^ (μ + 1 / 2) = (1 - t ^ 2) ^ (μ - 1 / 2) * (1 - t ^ 2) := by
      rw [← Real.rpow_add_one hne]
      ring_nf
    rw [hsplit, show μ + 1 / 2 - 1 = μ - 1 / 2 by ring]
    simp only [eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C]
    ring
  have hftc := integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont.continuousOn hderiv
    (intervalIntegrable_gegenbauerIntegrand hμ _)
  rw [gegenbauerIntegral, hftc, hG]
  simp [Real.zero_rpow (show μ + 2⁻¹ ≠ 0 by linarith)]

/-! ### Orthogonality -/

/-- The Wronskian identity: with `λ_k = k(k + 2μ)`,
`(1 − X²) W' − (2μ + 1) X W = (λ_l − λ_k) C_k C_l` for `W = C_k' C_l − C_k C_l'`. -/
theorem gegenbauerPolynomial_wronskian (μ : ℝ) (k l : ℕ) :
    (1 - X ^ 2) * derivative (derivative (gegenbauerPolynomial μ k) * gegenbauerPolynomial μ l -
        gegenbauerPolynomial μ k * derivative (gegenbauerPolynomial μ l)) -
      C (2 * μ + 1) * X * (derivative (gegenbauerPolynomial μ k) * gegenbauerPolynomial μ l -
        gegenbauerPolynomial μ k * derivative (gegenbauerPolynomial μ l)) =
      C ((l : ℝ) * (l + 2 * μ)) * (gegenbauerPolynomial μ k * gegenbauerPolynomial μ l) -
        C ((k : ℝ) * (k + 2 * μ)) * (gegenbauerPolynomial μ k * gegenbauerPolynomial μ l) := by
  rw [derivative_sub, derivative_mul, derivative_mul]
  linear_combination gegenbauerPolynomial μ l * gegenbauerPolynomial_differentialEquation μ k -
    gegenbauerPolynomial μ k * gegenbauerPolynomial_differentialEquation μ l

/-- Orthogonality in terms of `gegenbauerIntegral`. -/
theorem gegenbauerIntegral_gegenbauerPolynomial_mul {μ : ℝ} (hμ : -1 / 2 < μ) {k l : ℕ}
    (hkl : k ≠ l) :
    gegenbauerIntegral μ (gegenbauerPolynomial μ k * gegenbauerPolynomial μ l) = 0 := by
  have h := gegenbauerIntegral_sturmLiouville hμ
    (derivative (gegenbauerPolynomial μ k) * gegenbauerPolynomial μ l -
      gegenbauerPolynomial μ k * derivative (gegenbauerPolynomial μ l))
  rw [gegenbauerPolynomial_wronskian, gegenbauerIntegral_sub hμ, gegenbauerIntegral_C_mul,
    gegenbauerIntegral_C_mul, ← sub_mul] at h
  refine (mul_eq_zero.mp h).resolve_left ?_
  have hkl' : (l : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hkl.symm)
  have hsum : 0 < (l : ℝ) + k + 2 * μ := by
    have : (1 : ℝ) ≤ l + k := by exact_mod_cast (show 1 ≤ l + k by omega)
    linarith
  have : (l : ℝ) * (l + 2 * μ) - k * (k + 2 * μ) = (l - k) * (l + k + 2 * μ) := by ring
  rw [this]
  exact mul_ne_zero hkl' hsum.ne'

/-- **Orthogonality of the Gegenbauer polynomials** [DLMF, (18.2.1) and Table 18.3.1]: for
`μ > −1/2` and `k ≠ l`, `∫_{−1}^{1} (1 − t²)^{μ − 1/2} C_k^μ(t) C_l^μ(t) dt = 0`. -/
theorem integral_gegenbauerPolynomial_mul_gegenbauerPolynomial {μ : ℝ} (hμ : -1 / 2 < μ)
    {k l : ℕ} (hkl : k ≠ l) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) *
      ((gegenbauerPolynomial μ k).eval t * (gegenbauerPolynomial μ l).eval t) = 0 := by
  simpa only [gegenbauerIntegral, eval_mul] using
    gegenbauerIntegral_gegenbauerPolynomial_mul hμ hkl

/-! ### Norms -/

/-- **The norm recurrence**: for `μ > −1/2`, with `h_k = ∫_{−1}^{1} (1 − t²)^{μ − 1/2} (C_k^μ)²`,
`(k + 1)(k + 1 + μ) h_{k+1} = (k + μ)(k + 2μ) h_k`. -/
theorem gegenbauerIntegral_sq_succ {μ : ℝ} (hμ : -1 / 2 < μ) (k : ℕ) :
    ((k : ℝ) + 1) * ((k : ℝ) + 1 + μ) *
        gegenbauerIntegral μ (gegenbauerPolynomial μ (k + 1) * gegenbauerPolynomial μ (k + 1)) =
      ((k : ℝ) + μ) * ((k : ℝ) + 2 * μ) *
        gegenbauerIntegral μ (gegenbauerPolynomial μ k * gegenbauerPolynomial μ k) := by
  -- the recurrence `R(j)` multiplied by `C_m` and integrated
  have step : ∀ j m : ℕ, ((j : ℝ) + 2) *
      gegenbauerIntegral μ (gegenbauerPolynomial μ (j + 2) * gegenbauerPolynomial μ m) =
      2 * ((j : ℝ) + 1 + μ) *
        gegenbauerIntegral μ (X * gegenbauerPolynomial μ (j + 1) * gegenbauerPolynomial μ m) -
      ((j : ℝ) + 2 * μ) *
        gegenbauerIntegral μ (gegenbauerPolynomial μ j * gegenbauerPolynomial μ m) := by
    intro j m
    have e : C ((j : ℝ) + 2) * (gegenbauerPolynomial μ (j + 2) * gegenbauerPolynomial μ m) =
        C (2 * ((j : ℝ) + 1 + μ)) *
          (X * gegenbauerPolynomial μ (j + 1) * gegenbauerPolynomial μ m) -
        C ((j : ℝ) + 2 * μ) * (gegenbauerPolynomial μ j * gegenbauerPolynomial μ m) := by
      linear_combination gegenbauerPolynomial μ m * gegenbauerPolynomial_recurrence μ j
    have := congrArg (gegenbauerIntegral μ) e
    rwa [gegenbauerIntegral_sub hμ, gegenbauerIntegral_C_mul, gegenbauerIntegral_C_mul,
      gegenbauerIntegral_C_mul] at this
  rcases k with _ | k
  · -- `C_1² = 2μ · X C_1 C_0`, and `R(0)` against `C_0`
    have e0 := step 0 0
    rw [gegenbauerIntegral_gegenbauerPolynomial_mul hμ (by omega)] at e0
    have h1 : gegenbauerPolynomial μ 1 * gegenbauerPolynomial μ 1 =
        C (2 * μ) * (X * gegenbauerPolynomial μ 1 * gegenbauerPolynomial μ 0) := by
      simp only [gegenbauerPolynomial_one, gegenbauerPolynomial_zero, C_mul]
      ring
    rw [zero_add, h1, gegenbauerIntegral_C_mul]
    rw [zero_add] at e0
    push_cast at e0 ⊢
    linear_combination (-μ) * e0
  · have e1 := step k (k + 2)
    have e2 := step (k + 1) (k + 1)
    rw [gegenbauerIntegral_gegenbauerPolynomial_mul hμ (k := k) (l := k + 2) (by omega)] at e1
    rw [gegenbauerIntegral_gegenbauerPolynomial_mul hμ (k := k + 1 + 2) (l := k + 1) (by omega)]
      at e2
    have hA : X * gegenbauerPolynomial μ (k + 1 + 1) * gegenbauerPolynomial μ (k + 1) =
        X * gegenbauerPolynomial μ (k + 1) * gegenbauerPolynomial μ (k + 2) := by ring
    rw [hA] at e2
    push_cast at e1 e2 ⊢
    linear_combination ((k : ℝ) + 2 + μ) * e1 - ((k : ℝ) + 1 + μ) * e2

/-- The Beta integral `∫_0^1 s^a (1 − s)^b ds = Γ(a + 1) Γ(b + 1) / Γ(a + b + 2)` for
`a, b > −1`, from mathlib's `Complex.betaIntegral`. -/
theorem integral_rpow_mul_one_sub_rpow {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    ∫ s in (0 : ℝ)..1, s ^ a * (1 - s) ^ b =
      Real.Gamma (a + 1) * Real.Gamma (b + 1) / Real.Gamma (a + b + 2) := by
  have hB := Complex.betaIntegral_eq_Gamma_mul_div ((a : ℂ) + 1) ((b : ℂ) + 1)
    (by simp; linarith) (by simp; linarith)
  rw [← Complex.ofReal_inj, ← intervalIntegral.integral_ofReal]
  have hint : (∫ s in (0 : ℝ)..1, ((s ^ a * (1 - s) ^ b : ℝ) : ℂ)) =
      Complex.betaIntegral ((a : ℂ) + 1) ((b : ℂ) + 1) := by
    rw [Complex.betaIntegral]
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hs.1, Complex.ofReal_cpow (by linarith [hs.2]),
      Complex.ofReal_sub, Complex.ofReal_one]
    ring_nf
  rw [hint, hB, show (a : ℂ) + 1 + ((b : ℂ) + 1) = ((a + b + 2 : ℝ) : ℂ) by push_cast; ring]
  rw [show (a : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) by push_cast; ring,
    show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; ring]
  simp only [Complex.Gamma_ofReal]
  push_cast
  ring

/-- **`∫₀¹ u^β (1 − u²)^γ du = Γ((β+1)/2) Γ(γ+1) / (2 Γ((β+1)/2 + γ + 1))`**, `β, γ > −1`: the Beta
integral after `u = √s`. -/
theorem integral_rpow_mul_one_sub_sq_rpow {β γ : ℝ} (hβ : -1 < β) (hγ : -1 < γ) :
    ∫ u in (0 : ℝ)..1, u ^ β * (1 - u ^ 2) ^ γ =
      Real.Gamma ((β + 1) / 2) * Real.Gamma (γ + 1) /
        (2 * Real.Gamma ((β + 1) / 2 + γ + 1)) := by
  set a : ℝ := (β - 1) / 2
  set g : ℝ → ℝ := (Iio (1 : ℝ)).indicator fun y => y ^ a * (1 - y) ^ γ
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) (p := 2) (by norm_num)
  have hR : ∫ y in Ioi (0 : ℝ), g y = ∫ y in (0 : ℝ)..1, y ^ a * (1 - y) ^ γ := by
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, intervalIntegral.integral_of_le
      zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hL : ∫ x in Ioi (0 : ℝ), ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)) =
      2 * ∫ u in (0 : ℝ)..1, u ^ β * (1 - u ^ 2) ^ γ := by
    have hpt : ∀ x ∈ Ioi (0 : ℝ), ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)) =
        (Iio (1 : ℝ)).indicator (fun u => 2 * (u ^ β * (1 - u ^ 2) ^ γ)) x := by
      intro x hx
      have hx0 : 0 < x := hx
      have hx2 : x ^ (2 : ℝ) = x ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      simp only [g, hx2, smul_eq_mul]
      by_cases h1 : x < 1
      · have h2 : x ^ 2 < 1 := by nlinarith
        rw [indicator_of_mem (show x ^ 2 ∈ Iio (1 : ℝ) from h2),
          indicator_of_mem (show x ∈ Iio (1 : ℝ) from h1)]
        have e : (x ^ 2) ^ a = x ^ (β - 1) := by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]
          congr 1; simp only [a]; push_cast; ring
        rw [e, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
        have e2 : x * x ^ (β - 1) = x ^ β := by
          have := Real.rpow_add hx0 1 (β - 1)
          rw [Real.rpow_one] at this
          rw [← this]; congr 1; ring
        calc 2 * x * (x ^ (β - 1) * (1 - x ^ 2) ^ γ)
            = 2 * ((x * x ^ (β - 1)) * (1 - x ^ 2) ^ γ) := by ring
          _ = _ := by rw [e2]
      · have h2 : ¬ x ^ 2 < 1 := by push Not at h1 ⊢; nlinarith
        rw [indicator_of_notMem (show x ^ 2 ∉ Iio (1 : ℝ) from h2),
          indicator_of_notMem (show x ∉ Iio (1 : ℝ) from h1), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Iio,
      Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul]
  have hB := integral_rpow_mul_one_sub_rpow (a := a) (b := γ) (by simp only [a]; linarith) hγ
  rw [hL, hR, hB] at hsub
  have ha1 : a + 1 = (β + 1) / 2 := by simp only [a]; ring
  have ha2 : a + γ + 2 = (β + 1) / 2 + γ + 1 := by simp only [a]; ring
  rw [ha1, ha2] at hsub
  have hΓ : 0 < Real.Gamma ((β + 1) / 2 + γ + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [eq_div_iff (by positivity)]
  calc (∫ u in (0 : ℝ)..1, u ^ β * (1 - u ^ 2) ^ γ) * (2 * Real.Gamma ((β + 1) / 2 + γ + 1))
      = (2 * ∫ u in (0 : ℝ)..1, u ^ β * (1 - u ^ 2) ^ γ) * Real.Gamma ((β + 1) / 2 + γ + 1) := by
        ring
    _ = _ := by rw [hsub, div_mul_cancel₀ _ hΓ.ne']

/-- `u ↦ u^β (1 − u²)^γ` is integrable on `[0, 1]` for `β, γ > −1`: its integral is a positive
Beta value. -/
theorem intervalIntegrable_rpow_mul_one_sub_sq_rpow {β γ : ℝ} (hβ : -1 < β) (hγ : -1 < γ) :
    IntervalIntegrable (fun u : ℝ => u ^ β * (1 - u ^ 2) ^ γ) volume 0 1 := by
  refine intervalIntegral.intervalIntegrable_of_integral_ne_zero ?_
  rw [integral_rpow_mul_one_sub_sq_rpow hβ hγ]
  have h1 : 0 < (β + 1) / 2 := by linarith
  have h2 : 0 < γ + 1 := by linarith
  have := Real.Gamma_pos_of_pos h1
  have := Real.Gamma_pos_of_pos h2
  have := Real.Gamma_pos_of_pos (by linarith : 0 < (β + 1) / 2 + γ + 1)
  positivity

/-- **The total mass of the weight**: `∫_{−1}^{1} (1 − t²)^{μ − 1/2} dt = √π Γ(μ + 1/2) / Γ(μ + 1)`
for `μ > −1/2`, i.e. `h_0` [DLMF, Table 18.3.1, at `n = 0`]. -/
theorem integral_gegenbauerWeight {μ : ℝ} (hμ : -1 / 2 < μ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) =
      √π * Real.Gamma (μ + 1 / 2) / Real.Gamma (μ + 1) := by
  set ν := μ - 1 / 2 with hν
  have hν1 : -1 < ν := by linarith
  -- `t = 2s − 1`, `1 − t² = 4 s (1 − s)`
  have hsub := intervalIntegral.integral_comp_mul_sub (a := 0) (b := 1)
    (fun t : ℝ => (1 - t ^ 2) ^ ν) (two_ne_zero' ℝ) 1
  simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
    smul_eq_mul] at hsub
  have hcongr : (∫ s in (0 : ℝ)..1, (1 - (2 * s - 1) ^ 2) ^ ν) =
      ∫ s in (0 : ℝ)..1, (4 : ℝ) ^ ν * (s ^ ν * (1 - s) ^ ν) := by
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [← Real.mul_rpow hs.1 (by linarith [hs.2]), ← Real.mul_rpow (by norm_num)
      (mul_nonneg hs.1 (by linarith [hs.2]))]
    ring_nf
  rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow_mul_one_sub_rpow hν1 hν1]
    at hsub
  have hI : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ν =
      2 * ((4 : ℝ) ^ ν * (Real.Gamma (ν + 1) * Real.Gamma (ν + 1) / Real.Gamma (ν + ν + 2))) := by
    rw [hsub]
    field_simp
  rw [hI]
  have e1 : ν + 1 = μ + 1 / 2 := by rw [hν]; ring
  have e2 : ν + ν + 2 = 2 * (μ + 1 / 2) := by rw [hν]; ring
  have h4 : (2 : ℝ) * (4 : ℝ) ^ ν = (2 : ℝ) ^ (2 * μ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show 2 * μ = 1 + 2 * ν by rw [hν]; ring, Real.rpow_add (by norm_num), Real.rpow_one]
  have hdup := Real.Gamma_mul_Gamma_add_half (μ + 1 / 2)
  rw [show μ + 1 / 2 + 1 / 2 = μ + 1 by ring,
    show 1 - 2 * (μ + 1 / 2) = -(2 * μ) by ring, Real.rpow_neg (by norm_num)] at hdup
  have hΓ1 : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Real.Gamma (2 * (μ + 1 / 2)) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < (2 : ℝ) ^ (2 * μ) := Real.rpow_pos_of_pos (by norm_num) _
  rw [e1, e2, ← mul_assoc, h4, eq_div_iff hΓ1.ne']
  calc (2 : ℝ) ^ (2 * μ) * (Real.Gamma (μ + 1 / 2) * Real.Gamma (μ + 1 / 2) /
          Real.Gamma (2 * (μ + 1 / 2))) * Real.Gamma (μ + 1)
      = (2 : ℝ) ^ (2 * μ) * Real.Gamma (μ + 1 / 2) *
          (Real.Gamma (μ + 1 / 2) * Real.Gamma (μ + 1)) / Real.Gamma (2 * (μ + 1 / 2)) := by ring
    _ = √π * Real.Gamma (μ + 1 / 2) := by
      rw [hdup, div_eq_iff hΓ2.ne']
      have h2' := h2.ne'
      field_simp

/-- **The norms of the Gegenbauer polynomials** [DLMF, (18.2.5) and Table 18.3.1]: for
`μ > −1/2`, `μ ≠ 0`,
`∫_{−1}^{1} (1 − t²)^{μ − 1/2} (C_k^μ(t))² dt = 2^{1−2μ} π Γ(k + 2μ) / ((k + μ) Γ(μ)² k!)`. -/
theorem integral_gegenbauerPolynomial_sq {μ : ℝ} (hμ : -1 / 2 < μ) (hμ0 : μ ≠ 0) (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval t ^ 2 =
      2 ^ (1 - 2 * μ) * π * Real.Gamma (k + 2 * μ) /
        ((k + μ) * Real.Gamma μ ^ 2 * (k.factorial : ℝ)) := by
  have hΓ : Real.Gamma μ ≠ 0 := by
    refine Real.Gamma_ne_zero fun m hm => ?_
    rcases m with _ | m
    · exact hμ0 (by simpa using hm)
    · push_cast at hm
      linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hsq : ∀ j, ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) *
      (gegenbauerPolynomial μ j).eval t ^ 2 =
      gegenbauerIntegral μ (gegenbauerPolynomial μ j * gegenbauerPolynomial μ j) := by
    intro j
    simp only [gegenbauerIntegral, eval_mul, sq]
  simp only [hsq]
  induction k with
  | zero =>
    have h0 : gegenbauerIntegral μ (gegenbauerPolynomial μ 0 * gegenbauerPolynomial μ 0) =
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) := by
      simp [gegenbauerIntegral]
    rw [h0, integral_gegenbauerWeight hμ, Real.Gamma_add_one hμ0]
    have hdup := Real.Gamma_mul_Gamma_add_half μ
    have hpi : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
    simp only [CharP.cast_eq_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [div_eq_div_iff (by simp [hμ0, hΓ]) (by simp [hμ0, hΓ])]
    linear_combination (√π * μ * Real.Gamma μ) * hdup +
      (μ * Real.Gamma μ * 2 ^ (1 - 2 * μ) * Real.Gamma (2 * μ)) * hpi
  | succ k ih =>
    have hk1 : (0 : ℝ) < k + 1 + μ := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have hk2 : (k : ℝ) + 2 * μ ≠ 0 := by
      rcases k with _ | k
      · simpa using hμ0
      · push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have hk3 : (k : ℝ) + μ ≠ 0 := by
      rcases k with _ | k
      · simpa using hμ0
      · push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have hrec := gegenbauerIntegral_sq_succ hμ k
    rw [ih] at hrec
    have hfac : (0 : ℝ) < k.factorial := by positivity
    have hG : Real.Gamma (((k + 1 : ℕ) : ℝ) + 2 * μ) = ((k : ℝ) + 2 * μ) *
        Real.Gamma ((k : ℝ) + 2 * μ) := by
      rw [← Real.Gamma_add_one hk2]
      push_cast
      ring_nf
    rw [hG, Nat.factorial_succ]
    push_cast
    have hk1' : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    field_simp at hrec
    linear_combination (norm := ring_nf) hrec

/-- **The norm recurrence** in integral form: for `μ > −1/2`,
`(k + 1)(k + 1 + μ) h_{k+1} = (k + μ)(k + 2μ) h_k`, where
`h_k = ∫_{−1}^{1} (1 − t²)^{μ − 1/2} (C_k^μ(t))² dt`. -/
theorem integral_gegenbauerPolynomial_sq_succ {μ : ℝ} (hμ : -1 / 2 < μ) (k : ℕ) :
    ((k : ℝ) + 1) * ((k : ℝ) + 1 + μ) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ (k + 1)).eval t ^ 2 =
      ((k : ℝ) + μ) * ((k : ℝ) + 2 * μ) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) * (gegenbauerPolynomial μ k).eval t ^ 2 := by
  simpa only [gegenbauerIntegral, eval_mul, sq] using gegenbauerIntegral_sq_succ hμ k

end ClassicalAnalysis
