/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Analytic.Binomial
public import ClassicalAnalysis.SpecialFunctions.PochhammerVandermonde
public import ClassicalAnalysis.Gegenbauer.Basic

/-!
# Integrals of binomial powers as Gauss hypergeometric functions

Clifford-free.  For `m ≥ 1`, `x ≥ 0` and `|y|x² < 1`,

`∫₀^x t^{m−1}(1 + yt²)^{−s} dt = (x^m/m) ₂F₁(s, m/2; m/2 + 1; −yx²)`

(`integral_pow_mul_one_add_mul_sq_rpow`), mathlib's `₂F₁` being the sum of its power series: the
binomial series of `(1 + yt²)^{−s}` integrated term by term, the factor `1/(m + 2n)` of the `n`-th
term being `(1/m)(m/2)_n/(m/2 + 1)_n`.  [BDeBDeS14, (3.4), (3.6)] read off it.

Terminating series: `₂F₁(−K/2, (1 − K)/2; c; z)` is the finite sum over `n ≤ K/2`
(`ordinaryHypergeometric_neg_half_eq_sum`, by the duplication `(a)_n(a + 1/2)_n 4^n = (2a)_{2n}`),
and `₂F₁(−1, b; c; z) = 1 − bz/c` (`ordinaryHypergeometric_neg_one`); the Gegenbauer polynomial at
an imaginary point is such a series, `i^K C_K^λ(iw) = (−1)^K(2w)^K((λ)_K/K!)
₂F₁(−K/2, (1 − K)/2; 1 − K − λ; −1/w²)` for `1 − K − λ > 0` [DLMF, (18.5.10)]
(`gegenbauerPolynomial_I_eq_hypergeometric`).
-/

@[expose] public section

noncomputable section

open Nat Filter Topology MeasureTheory Set

namespace ClassicalAnalysis

/-- `(b)_n (b + n) = b (b + 1)_n`. -/
theorem ascPochhammer_eval_mul_add (b : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval b * (b + n) = b * (ascPochhammer ℝ n).eval (b + 1) :=
  (ascPochhammer_eval_succ n b).symm

/-- `(s)_n (m/2)_n/((m/2 + 1)_n n!) = ((s)_n/n!) m/(m + 2n)`. -/
theorem ordinaryHypergeometricCoefficient_half (s : ℝ) {m : ℝ} (hm : 0 < m) (n : ℕ) :
    ordinaryHypergeometricCoefficient s (m / 2) (m / 2 + 1) n =
      ordinaryHypergeometricCoefficient s 1 1 n * (m / (m + 2 * n)) := by
  have h1 := ascPochhammer_eval_mul_add (m / 2) n
  have hp : 0 < (ascPochhammer ℝ n).eval (m / 2 + 1) := ascPochhammer_pos n _ (by positivity)
  have hq : 0 < (ascPochhammer ℝ n).eval (1 : ℝ) := ascPochhammer_pos n _ one_pos
  have hmn : 0 < m + 2 * n := by positivity
  have h2 : (ascPochhammer ℝ n).eval (m / 2) = m * (ascPochhammer ℝ n).eval (m / 2 + 1) /
      (m + 2 * n) := by
    rw [eq_div_iff hmn.ne']
    linear_combination 2 * h1
  have hp' : (ascPochhammer ℝ n).eval ((m + 2) / 2) ≠ 0 := by
    rw [show (m + 2) / 2 = m / 2 + 1 by ring]; exact hp.ne'
  simp only [ordinaryHypergeometricCoefficient, h2]
  field_simp

/-- `C(−s, n) = (−1)ⁿ (s)_n/n!`. -/
theorem ringChoose_neg_eq (s : ℝ) (n : ℕ) :
    Ring.choose (-s) n = (-1) ^ n * ordinaryHypergeometricCoefficient s 1 1 n := by
  have h := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p n fun _ => 1)
    (binomialSeries_eq_ordinaryHypergeometricSeries (𝔸 := ℝ) (a := -s) (b := (1 : ℝ))
      fun k => by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, one_pow, smul_eq_mul,
    mul_one, FormalMultilinearSeries.compContinuousLinearMap_apply] at h
  rw [h, show (⇑(-ContinuousLinearMap.id ℝ ℝ) ∘ fun _ : Fin n => (1 : ℝ)) = fun _ => -1 from
    funext fun _ => by simp, ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, mul_comm, neg_neg]

/-- The binomial series of `(1 + z)^{−s}` for `|z| < 1`. -/
theorem hasSum_ringChoose_mul_pow (s : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n => Ring.choose (-s) n * z ^ n) ((1 + z) ^ (-s)) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -s)).hasSum (y := z)
    (by simpa [edist_dist, Real.dist_eq] using hz)
  simpa [binomialSeries, FormalMultilinearSeries.coeff_ofScalars, mul_comm] using h

/-- `∑ |C(−s, n)| rⁿ < ∞` for `0 ≤ r < 1`. -/
theorem summable_abs_ringChoose_mul_pow (s : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n => |Ring.choose (-s) n| * r ^ n := by
  have hrad := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -s)).r_le
  have h := (binomialSeries ℝ (-s)).summable_norm_mul_pow (r := r.toNNReal)
    (lt_of_lt_of_le (by rw [ENNReal.coe_lt_one_iff]; exact Real.toNNReal_lt_one.mpr hr1) hrad)
  simpa [binomialSeries, FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ hr] using h

/-- **`∫₀^x t^{m−1}(1 + yt²)^{−s} dt = (x^m/m) ₂F₁(s, m/2; m/2 + 1; −yx²)`** for `x ≥ 0`,
`|y|x² < 1`, `m ≥ 1`. -/
theorem integral_pow_mul_one_add_mul_sq_rpow {m : ℕ} (hm : 1 ≤ m) (s y : ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hyx : |y| * x ^ 2 < 1) :
    ∫ t in (0 : ℝ)..x, t ^ (m - 1) * (1 + y * t ^ 2) ^ (-s) =
      x ^ m / m * ₂F₁ s ((m : ℝ) / 2) ((m : ℝ) / 2 + 1) (-(y * x ^ 2)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set c : ℕ → ℝ := fun n => Ring.choose (-s) n
  have hsum := summable_abs_ringChoose_mul_pow s (by positivity) hyx
  -- the term-by-term integration
  have hI : HasSum (fun n => c n * y ^ n * (x ^ (m + 2 * n) / (m + 2 * n : ℕ)))
      (∫ t in (0 : ℝ)..x, t ^ (m - 1) * (1 + y * t ^ 2) ^ (-s)) := by
    have hdct := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
      (a := 0) (b := x) (F := fun n t => c n * y ^ n * t ^ (m - 1 + 2 * n))
      (f := fun t => t ^ (m - 1) * (1 + y * t ^ 2) ^ (-s))
      (fun n _ => |c n| * (|y| * x ^ 2) ^ n * x ^ (m - 1))
      (fun n => (Continuous.aestronglyMeasurable (by fun_prop)))
      (fun n => Eventually.of_forall fun t ht => ?_)
      (Eventually.of_forall fun t _ => (hsum.mul_right _))
      intervalIntegrable_const
      (Eventually.of_forall fun t ht => ?_)
    · refine hdct.congr_fun fun n => ?_
      have hk : ((m - 1 + 2 * n : ℕ) : ℝ) + 1 = ((m + 2 * n : ℕ) : ℝ) := by
        rw [← Nat.cast_add_one, show m - 1 + 2 * n + 1 = m + 2 * n by omega]
      rw [intervalIntegral.integral_const_mul, integral_pow, hk]
      simp only [show m - 1 + 2 * n + 1 = m + 2 * n by omega, zero_pow (by omega : m + 2 * n ≠ 0),
        sub_zero]
    · rw [uIoc_of_le hx] at ht
      have ht0 : 0 ≤ t := ht.1.le
      rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ t ^ (m - 1 + 2 * n)), pow_add, mul_pow, pow_mul]
      have h1 : t ^ (m - 1) ≤ x ^ (m - 1) := pow_le_pow_left₀ ht0 ht.2 _
      have h2 : (t ^ 2) ^ n ≤ (x ^ 2) ^ n := pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ ht0 ht.2 _) _
      have := abs_nonneg (c n)
      calc |c n| * |y| ^ n * (t ^ (m - 1) * (t ^ 2) ^ n)
          ≤ |c n| * |y| ^ n * (x ^ (m - 1) * (x ^ 2) ^ n) := by gcongr
        _ = _ := by ring
    · rw [uIoc_of_le hx] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have hz : |y * t ^ 2| < 1 := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2)]
        calc |y| * t ^ 2 ≤ |y| * x ^ 2 := by gcongr; exact ht.2
          _ < 1 := hyx
      have := (hasSum_ringChoose_mul_pow s hz).mul_left (t ^ (m - 1))
      refine this.congr_fun fun n => ?_
      simp only [c, pow_add, mul_pow, pow_mul]
      ring
  -- the hypergeometric series
  have hF : HasSum (fun n => x ^ m / m * (ordinaryHypergeometricCoefficient s ((m : ℝ) / 2)
      ((m : ℝ) / 2 + 1) n * (-(y * x ^ 2)) ^ n))
      (∫ t in (0 : ℝ)..x, t ^ (m - 1) * (1 + y * t ^ 2) ^ (-s)) := by
    refine hI.congr_fun fun n => ?_
    simp only [c]
    rw [ordinaryHypergeometricCoefficient_half s hm0, ringChoose_neg_eq, neg_pow, mul_pow, ← pow_mul,
      pow_add]
    push_cast
    field_simp
  rcases hx.eq_or_lt with rfl | hx0
  · simp [zero_pow (by omega : m ≠ 0)]
  · have hxm : x ^ m / m ≠ 0 := by positivity
    have h2 := ((hF.div_const (x ^ m / m)).congr_fun fun n => by
      rw [mul_div_cancel_left₀ _ hxm]).tsum_eq
    simp only [ordinaryHypergeometricCoefficient] at h2
    rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
    simp only [smul_eq_mul]
    rw [h2]
    field_simp

/-! ### Terminating series -/

/-- **The terminating `₂F₁(−K/2, (1 − K)/2; c; z)`** is the finite sum over `n ≤ K/2`. -/
theorem ordinaryHypergeometric_neg_half_eq_sum (K : ℕ) (c z : ℝ) :
    ordinaryHypergeometric (-(K : ℝ) / 2) ((1 - (K : ℝ)) / 2) c z =
      ∑ n ∈ Finset.range (K / 2 + 1), ((n.factorial : ℝ)⁻¹ *
        (ascPochhammer ℝ n).eval (-(K : ℝ) / 2) * (ascPochhammer ℝ n).eval ((1 - (K : ℝ)) / 2) *
          ((ascPochhammer ℝ n).eval c)⁻¹) * z ^ n := by
  rw [ordinaryHypergeometric_eq_tsum]
  refine (tsum_eq_sum fun n hn => ?_).trans (Finset.sum_congr rfl fun n _ => smul_eq_mul _ _)
  have h2 : K < 2 * n := by simp only [Finset.mem_range, not_lt] at hn; omega
  have hd := ascPochhammer_eval_two_mul (-(K : ℝ) / 2) n
  rw [show -(K : ℝ) / 2 + 1 / 2 = (1 - K) / 2 by ring, show 2 * (-(K : ℝ) / 2) = -K by ring,
    (ascPochhammer_eval_eq_zero_iff _ _).2 ⟨K, h2, by simp⟩, mul_assoc] at hd
  have hab : (ascPochhammer ℝ n).eval (-(K : ℝ) / 2) *
      (ascPochhammer ℝ n).eval ((1 - (K : ℝ)) / 2) = 0 :=
    (mul_eq_zero.1 hd.symm).resolve_left (by positivity)
  rw [smul_eq_mul, mul_assoc ((n.factorial : ℝ)⁻¹), hab]
  simp

/-- `₂F₁(−1, b; c; z) = 1 − bz/c`. -/
theorem ordinaryHypergeometric_neg_one (b c z : ℝ) :
    ordinaryHypergeometric (-1 : ℝ) b c z = 1 - b * z / c := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) fun n hn => ?_]
  · simp [Finset.sum_range_succ]
    ring
  · have h0 : (ascPochhammer ℝ n).eval (-1 : ℝ) = 0 :=
      (ascPochhammer_eval_eq_zero_iff _ _).2 ⟨1, by simp at hn; omega, by simp⟩
    simp [h0]

/-! ## Gegenbauer polynomials at imaginary points -/

open Polynomial in
/-- **The Gegenbauer polynomial at an imaginary point as a terminating `₂F₁`**:
`i^K C_K^λ(iw) = (−1)^K (2w)^K ((λ)_K/K!) ₂F₁(−K/2, (1 − K)/2; 1 − K − λ; −1/w²)` for `w ≠ 0`
when `1 − K − λ > 0` [DLMF, (18.5.10)]. -/
theorem gegenbauerPolynomial_I_eq_hypergeometric (K : ℕ) {l : ℝ} (hc : 0 < 1 - K - l) {w : ℝ}
    (hw : w ≠ 0) :
    Complex.I ^ K * ((gegenbauerPolynomial l K).map (algebraMap ℝ ℂ)).eval (Complex.I * w) =
      (((-1) ^ K * (2 * w) ^ K * ((ascPochhammer ℝ K).eval l / (K.factorial : ℝ)) *
        ordinaryHypergeometric (-(K : ℝ) / 2) ((1 - (K : ℝ)) / 2) (1 - K - l) (-1 / w ^ 2) : ℝ) : ℂ) := by
  rw [gegenbauerPolynomial_eq_sum, Polynomial.map_sum, eval_finsetSum, Finset.mul_sum,
    ordinaryHypergeometric_neg_half_eq_sum, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨d, rfl⟩ : ∃ d, K = 2 * j + d := ⟨K - 2 * j, by
    simp only [Finset.mem_range] at hj; omega⟩
  have hKj : 2 * j + d - j = j + d := by omega
  have hKd : 2 * j + d - 2 * j = d := by omega
  -- the imaginary unit
  have hI : Complex.I ^ (2 * j + d) * (2 * (Complex.I * w)) ^ d =
      (((-1) ^ (j + d) * (2 * w) ^ d : ℝ) : ℂ) := by
    rw [mul_pow, mul_pow, show Complex.I ^ (2 * j + d) * (2 ^ d * (Complex.I ^ d * (w : ℂ) ^ d)) =
      (Complex.I ^ 2) ^ (j + d) * (2 ^ d * (w : ℂ) ^ d) by ring, Complex.I_sq]
    push_cast; ring
  -- the rising factorials
  have hd := ascPochhammer_eval_two_mul (-((2 * j + d : ℕ) : ℝ) / 2) j
  rw [show -((2 * j + d : ℕ) : ℝ) / 2 + 1 / 2 = (1 - ((2 * j + d : ℕ) : ℝ)) / 2 by ring,
    show 2 * (-((2 * j + d : ℕ) : ℝ) / 2) = -((2 * j + d : ℕ) : ℝ) by ring,
    ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial] at hd
  have hfac : ((2 * j + d).descFactorial (2 * j) : ℝ) * (d.factorial : ℝ) =
      ((2 * j + d).factorial : ℝ) := by
    have := Nat.factorial_mul_descFactorial (show 2 * j ≤ 2 * j + d by omega)
    rw [show 2 * j + d - 2 * j = d by omega] at this
    exact_mod_cast (mul_comm _ _).trans this
  have hl := ascPochhammer_eval_add l (j + d) j
  rw [show j + d + j = 2 * j + d by ring] at hl
  have hrev : (ascPochhammer ℝ j).eval (l + ((j + d : ℕ) : ℝ)) =
      (-1) ^ j * (ascPochhammer ℝ j).eval (1 - ((2 * j + d : ℕ) : ℝ) - l) := by
    rw [show l + ((j + d : ℕ) : ℝ) = -(-(l + ((j + d : ℕ) : ℝ))) by ring,
      ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_ascPochhammer]
    congr 2
    push_cast; ring
  have hc' : (ascPochhammer ℝ j).eval (1 - ((2 * j + d : ℕ) : ℝ) - l) ≠ 0 :=
    (ascPochhammer_pos _ _ hc).ne'
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eval_mul,
    eval_C, eval_pow, eval_X, Complex.coe_algebraMap, Complex.ofReal_ofNat, hKj, hKd]
  rw [show Complex.I ^ (2 * j + d) * ((((-1) ^ j * (ascPochhammer ℝ (j + d)).eval l /
      ((j.factorial : ℝ) * (d.factorial : ℝ)) : ℝ) : ℂ) * (2 * (Complex.I * w)) ^ d) =
      (((-1) ^ j * (ascPochhammer ℝ (j + d)).eval l / ((j.factorial : ℝ) * (d.factorial : ℝ)) : ℝ) : ℂ) *
        (Complex.I ^ (2 * j + d) * (2 * (Complex.I * w)) ^ d) by ring, hI, ← Complex.ofReal_mul]
  congr 1
  rw [hl, hrev]
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
  have hdf : (d.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
  have hab : (ascPochhammer ℝ j).eval (-((2 * j + d : ℕ) : ℝ) / 2) *
      (ascPochhammer ℝ j).eval ((1 - ((2 * j + d : ℕ) : ℝ)) / 2) =
        ((2 * j + d).factorial : ℝ) / (d.factorial : ℝ) / 4 ^ j := by
    rw [pow_mul, neg_one_sq, one_pow, one_mul] at hd
    rw [eq_div_iff h4, eq_div_iff hdf]
    linear_combination hfac - (d.factorial : ℝ) * hd
  have h4' : (4 : ℝ) ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
  rw [mul_assoc ((j.factorial : ℝ)⁻¹), hab, h4', mul_pow, pow_add, pow_add, pow_add, div_pow,
    pow_mul (-1 : ℝ) 2 j, show ((-1 : ℝ) ^ 2) = 1 by norm_num, one_pow,
    show (w ^ 2) ^ j = w ^ (2 * j) by rw [pow_mul]]
  field_simp
  ring

end ClassicalAnalysis
