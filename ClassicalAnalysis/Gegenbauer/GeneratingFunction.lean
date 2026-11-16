/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gegenbauer.Basic
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The generating function of the Gegenbauer polynomials

**The generating function** [DLMF, (18.12.4)]: for every real `μ`,

`∑_k C_k^μ(t) zᵏ = (1 − 2tz + z²)^{−μ}`

* for `t ∈ [−1, 1]` and `|z| < 1`, the classical range
  (`hasSum_gegenbauerPolynomial_eval_mul_pow_of_abs_le_one`), and for complex `‖w‖ < 1` with the
  principal branch (`hasSum_gegenbauerPolynomial_eval_mul_pow_of_norm_lt_one`);
* for every real `t` and `|z| (2|t| + |z|) < 1` (`hasSum_gegenbauerPolynomial_eval_mul_pow`), and
  for complex `z` in the same range (`hasSum_gegenbauerPolynomial_eval_mul_pow_complex`).

For `t ∈ [−1, 1]` the real generating function has the Gegenbauer series as its power series at
`0` (`hasFPowerSeriesOnBall_gegenbauerGeneratingFunction_real`).

## The argument

Put `u = z(2t − z)`, so that `1 − 2tz + z² = 1 − u` and `|u| ≤ |z| (2|t| + |z|) < 1`.  Mathlib's
binomial series (`Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero`, and its complex form)
gives `(1 − u)^{−μ} = ∑_n (μ)_n/n! uⁿ`, and the binomial theorem gives
`uⁿ = ∑_j C(n, j) (2t)^{n−j} (−z)^j zⁿ`.  The double series over `(j, n)` converges absolutely,
being dominated termwise by the same series for `|μ|`, `2|t|` and `|z|`
(`abs_ascPochhammer_eval_le`); summed along `n + j = k` its terms are
`∑_{j ≤ k/2} (−1)^j (μ)_{k−j}/(j! (k−2j)!) (2t)^{k−2j} zᵏ = C_k^μ(t) zᵏ` by the explicit sum
`gegenbauerPolynomial_eq_sum`.  This is done once over `𝕜 = ℝ` or `ℂ`
(`hasSum_gegenbauerPolynomial_eval_mul_pow_of_hasSum`).

The full disc needs more than the binomial series, whose domination fails for
`|z| (2|t| + |z|) ≥ 1`.  For `t ∈ [−1, 1]`, `1 − 2tw + w² = (1 − we)(1 − wē)` with
`e = t + i√(1 − t²)` on the unit circle, so for `|w| < 1` both factors have positive real part and
their product avoids `(−∞, 0]` (`one_sub_two_mul_add_sq_mem_slitPlane`).  The complex generating
function, with the principal branch, is therefore holomorphic on the unit disc; its Cauchy power
series on every closed disc of radius `R < 1` is, by uniqueness of power-series coefficients at
`0`, the Gegenbauer series, which therefore converges to it for `|z| < 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Nat

namespace ClassicalAnalysis

open Polynomial Finset

/-- The binomial coefficient of mathlib's binomial series, in Pochhammer form:
`binom(μ + n − 1, n) = (μ)_n / n!`. -/
theorem ringChoose_add_sub_one_eq_ascPochhammer (μ : ℝ) (n : ℕ) :
    Ring.choose (μ + n - 1) n = (ascPochhammer ℝ n).eval μ / (n ! : ℝ) := by
  rw [← Ring.multichoose_eq]
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer μ n
  rw [ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h
  rw [← h]
  field_simp

/-- **The binomial series** `(1 − u)^{−μ} = ∑ (μ)_n/n! uⁿ`, `|u| < 1`, every real `μ`. -/
theorem hasSum_ascPochhammer_div_factorial_mul_pow (μ : ℝ) {u : ℝ} (hu : |u| < 1) :
    HasSum (fun n => (ascPochhammer ℝ n).eval μ / (n ! : ℝ) * u ^ n) (1 / (1 - u) ^ μ) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero μ).hasSum
    (y := u) (by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      exact_mod_cast (show ‖u‖₊ < 1 by rw [← NNReal.coe_lt_coe]; simpa using hu))
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at h
  simpa only [ringChoose_add_sub_one_eq_ascPochhammer] using h

/-- `|(μ)_n| ≤ (|μ|)_n`. -/
theorem abs_ascPochhammer_eval_le (μ : ℝ) : ∀ n : ℕ,
    |(ascPochhammer ℝ n).eval μ| ≤ (ascPochhammer ℝ n).eval |μ|
  | 0 => by simp
  | n + 1 => by
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
      have h0 : 0 ≤ |(ascPochhammer ℝ n).eval μ| := abs_nonneg _
      have h1 : |μ + n| ≤ |μ| + n := (abs_add_le _ _).trans (by simp)
      exact mul_le_mul (abs_ascPochhammer_eval_le μ n) h1 (abs_nonneg _) (h0.trans
        (abs_ascPochhammer_eval_le μ n))

/-- The double series: the term `(j, n)` of `∑_n (μ)_n/n! zⁿ (2t − z)ⁿ` expanded binomially. -/
def gegenbauerGeneratingTerm (μ t z : ℝ) (p : ℕ × ℕ) : ℝ :=
  (ascPochhammer ℝ p.2).eval μ / (p.2 ! : ℝ) * (p.2.choose p.1 : ℝ) * (2 * t) ^ (p.2 - p.1) *
    (-z) ^ p.1 * z ^ p.2

/-- Its antidiagonal `k`: `C_k^μ(t) zᵏ`. -/
theorem sum_antidiagonal_gegenbauerGeneratingTerm (μ t z : ℝ) (k : ℕ) :
    ∑ p ∈ antidiagonal k, gegenbauerGeneratingTerm μ t z p =
      (gegenbauerPolynomial μ k).eval t * z ^ k := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun j n => gegenbauerGeneratingTerm μ t z (j, n)),
    gegenbauerPolynomial_eq_sum, eval_finsetSum, sum_mul]
  rw [← sum_subset (range_subset_range.mpr (by omega : k / 2 + 1 ≤ k + 1))]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hjk : j ≤ k - j := by omega
    simp only [gegenbauerGeneratingTerm, eval_mul, eval_C, eval_pow, eval_X]
    rw [Nat.cast_choose ℝ hjk, show k - j - j = k - 2 * j by omega]
    have hf : ((k - j) ! : ℝ) ≠ 0 := by positivity
    have hz : (-z) ^ j * z ^ (k - j) = (-1) ^ j * z ^ k := by
      rw [neg_pow, mul_assoc, ← pow_add, show j + (k - j) = k by omega]
    rw [mul_assoc _ ((-z) ^ j), hz]
    field_simp
  · intro j hj hj'
    rw [mem_range] at hj hj'
    simp [gegenbauerGeneratingTerm, Nat.choose_eq_zero_of_lt (by omega : k - j < j)]

/-- The majorant of the double series: the same terms for `|μ|`, `2|t|` and `|z|`, all
nonnegative. -/
def gegenbauerGeneratingMajorant (μ t z : ℝ) (p : ℕ × ℕ) : ℝ :=
  (ascPochhammer ℝ p.2).eval |μ| / (p.2 ! : ℝ) * (p.2.choose p.1 : ℝ) * (2 * |t|) ^ (p.2 - p.1) *
    |z| ^ p.1 * |z| ^ p.2

theorem gegenbauerGeneratingMajorant_nonneg (μ t z : ℝ) (p : ℕ × ℕ) :
    0 ≤ gegenbauerGeneratingMajorant μ t z p := by
  have := (abs_nonneg _).trans (abs_ascPochhammer_eval_le μ p.2)
  unfold gegenbauerGeneratingMajorant
  positivity

/-- The majorant's row `n`: `(|μ|)_n/n! (|z| (2|t| + |z|))ⁿ`. -/
theorem hasSum_gegenbauerGeneratingMajorant_row (μ t z : ℝ) (n : ℕ) :
    HasSum (fun j => gegenbauerGeneratingMajorant μ t z (j, n))
      ((ascPochhammer ℝ n).eval |μ| / (n ! : ℝ) * (|z| * (2 * |t| + |z|)) ^ n) := by
  have hsum : (|z| * (2 * |t| + |z|)) ^ n =
      ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (2 * |t|) ^ (n - j) * |z| ^ j * |z| ^ n := by
    rw [mul_pow, mul_comm, add_comm, add_pow, sum_mul]
    refine sum_congr rfl fun j _ => by ring
  rw [hsum, mul_sum]
  convert hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (f := fun j => gegenbauerGeneratingMajorant μ t z (j, n)) (s := range (n + 1)) ?_ using 1
  · refine sum_congr rfl fun j _ => ?_
    simp only [gegenbauerGeneratingMajorant]
    ring
  intro j hj
  rw [mem_range, not_lt] at hj
  simp [gegenbauerGeneratingMajorant, Nat.choose_eq_zero_of_lt (by omega : n < j)]

/-- The double series over `𝕜 = ℝ` or `ℂ`: the real coefficient of the term `(j, n)`, times
`z^{j+n}`. -/
def gegenbauerGeneratingTermOf {𝕜 : Type*} [RCLike 𝕜] (μ t : ℝ) (z : 𝕜) (p : ℕ × ℕ) : 𝕜 :=
  (gegenbauerGeneratingTerm μ t 1 p : 𝕜) * z ^ (p.1 + p.2)

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Its row `n`: `(μ)_n/n! (z(2t − z))ⁿ`. -/
theorem hasSum_gegenbauerGeneratingTermOf_row (μ t : ℝ) (z : 𝕜) (n : ℕ) :
    HasSum (fun j => gegenbauerGeneratingTermOf μ t z (j, n))
      ((((ascPochhammer ℝ n).eval μ / (n ! : ℝ) : ℝ) : 𝕜) * (z * (2 * (t : 𝕜) - z)) ^ n) := by
  have hsum : (z * (2 * (t : 𝕜) - z)) ^ n =
      ∑ j ∈ range (n + 1), (n.choose j : 𝕜) * (2 * (t : 𝕜)) ^ (n - j) * (-z) ^ j * z ^ n := by
    rw [mul_pow, mul_comm, sub_eq_add_neg, add_comm, add_pow, sum_mul]
    refine sum_congr rfl fun j _ => by ring
  rw [hsum, mul_sum]
  convert hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (f := fun j => gegenbauerGeneratingTermOf μ t z (j, n)) (s := range (n + 1)) ?_ using 1
  · refine sum_congr rfl fun j _ => ?_
    simp only [gegenbauerGeneratingTermOf, gegenbauerGeneratingTerm, one_pow, mul_one]
    push_cast
    rw [neg_pow z, pow_add]
    ring
  intro j hj
  rw [mem_range, not_lt] at hj
  simp [gegenbauerGeneratingTermOf, gegenbauerGeneratingTerm,
    Nat.choose_eq_zero_of_lt (by omega : n < j)]

/-- Its antidiagonal `k`: `C_k^μ(t) zᵏ`. -/
theorem sum_antidiagonal_gegenbauerGeneratingTermOf (μ t : ℝ) (z : 𝕜) (k : ℕ) :
    ∑ p ∈ antidiagonal k, gegenbauerGeneratingTermOf μ t z p =
      (((gegenbauerPolynomial μ k).eval t : ℝ) : 𝕜) * z ^ k := by
  have h := sum_antidiagonal_gegenbauerGeneratingTerm μ t 1 k
  rw [one_pow, mul_one] at h
  rw [← h, RCLike.ofReal_sum, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [gegenbauerGeneratingTermOf, hp]

theorem norm_gegenbauerGeneratingTermOf_le (μ t : ℝ) (z : 𝕜) (p : ℕ × ℕ) :
    ‖gegenbauerGeneratingTermOf μ t z p‖ ≤ gegenbauerGeneratingMajorant μ t ‖z‖ p := by
  have hP := abs_ascPochhammer_eval_le μ p.2
  have e : ‖gegenbauerGeneratingTermOf μ t z p‖ =
      |(ascPochhammer ℝ p.2).eval μ| / (p.2 ! : ℝ) * (p.2.choose p.1 : ℝ) *
        (2 * |t|) ^ (p.2 - p.1) * ‖z‖ ^ p.1 * ‖z‖ ^ p.2 := by
    simp only [gegenbauerGeneratingTermOf, gegenbauerGeneratingTerm, norm_mul, norm_pow,
      RCLike.norm_ofReal, abs_mul, abs_div, abs_pow, abs_neg, Nat.abs_cast, abs_two, abs_one,
      one_pow, mul_one, pow_add]
    ring
  rw [e, gegenbauerGeneratingMajorant, abs_norm]
  gcongr

/-- The double series converges absolutely when `‖z‖ (2|t| + ‖z‖) < 1`. -/
theorem summable_gegenbauerGeneratingTermOf (μ t : ℝ) {z : 𝕜} (h : ‖z‖ * (2 * |t| + ‖z‖) < 1) :
    Summable (gegenbauerGeneratingTermOf μ t z) := by
  refine Summable.of_norm_bounded ?_ (norm_gegenbauerGeneratingTermOf_le μ t z)
  have hr : |(|‖z‖| * (2 * |t| + |‖z‖|))| < 1 := by
    rwa [abs_norm, abs_of_nonneg (by positivity)]
  rw [← (Equiv.prodComm ℕ ℕ).summable_iff]
  refine (summable_prod_of_nonneg fun p => gegenbauerGeneratingMajorant_nonneg μ t ‖z‖ _).2
    ⟨fun n => (hasSum_gegenbauerGeneratingMajorant_row μ t ‖z‖ n).summable, ?_⟩
  refine ((hasSum_ascPochhammer_div_factorial_mul_pow |μ| hr).summable).congr fun n => ?_
  exact ((hasSum_gegenbauerGeneratingMajorant_row μ t ‖z‖ n).tsum_eq).symm

/-- The generating function from the binomial series: if `∑ (μ)_n/n! uⁿ = v` at
`u = z(2t − z)`, then `∑ C_k^μ(t) zᵏ = v`, when `‖z‖ (2|t| + ‖z‖) < 1`. -/
theorem hasSum_gegenbauerPolynomial_eval_mul_pow_of_hasSum {μ t : ℝ} {z : 𝕜}
    (h : ‖z‖ * (2 * |t| + ‖z‖) < 1) {v : 𝕜}
    (hv : HasSum (fun n => (((ascPochhammer ℝ n).eval μ / (n ! : ℝ) : ℝ) : 𝕜) *
      (z * (2 * (t : 𝕜) - z)) ^ n) v) :
    HasSum (fun k => (((gegenbauerPolynomial μ k).eval t : ℝ) : 𝕜) * z ^ k) v := by
  have hs := summable_gegenbauerGeneratingTermOf μ t h
  have hrows := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum).prod_fiberwise
    fun n => hasSum_gegenbauerGeneratingTermOf_row μ t z n
  rw [hv.unique hrows]
  have hsig := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr
    hs.hasSum
  refine hsig.sigma fun k => ?_
  rw [← sum_antidiagonal_gegenbauerGeneratingTermOf]
  convert hasSum_fintype (fun q : antidiagonal k => gegenbauerGeneratingTermOf μ t z q) using 1
  all_goals first
    | rfl
    | exact (Finset.sum_coe_sort (antidiagonal k) (gegenbauerGeneratingTermOf μ t z)).symm

/-- `‖z(2t − z)‖ ≤ ‖z‖ (2|t| + ‖z‖)`. -/
theorem norm_mul_two_mul_sub_le (t : ℝ) (z : 𝕜) :
    ‖z * (2 * (t : 𝕜) - z)‖ ≤ ‖z‖ * (2 * |t| + ‖z‖) := by
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg z)
  rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_two]

/-- **The generating function of the Gegenbauer polynomials** [DLMF, (18.12.4)]:
`∑_k C_k^μ(t) zᵏ = (1 − 2tz + z²)^{−μ}` for every real `μ`, when `|z| (2|t| + |z|) < 1`. -/
theorem hasSum_gegenbauerPolynomial_eval_mul_pow (μ t z : ℝ) (h : |z| * (2 * |t| + |z|) < 1) :
    HasSum (fun k => (gegenbauerPolynomial μ k).eval t * z ^ k)
      (1 / (1 - 2 * t * z + z ^ 2) ^ μ) := by
  have hu : |z * (2 * t - z)| < 1 := (norm_mul_two_mul_sub_le (𝕜 := ℝ) t z).trans_lt h
  have hv := hasSum_ascPochhammer_div_factorial_mul_pow μ hu
  rw [show 1 - z * (2 * t - z) = 1 - 2 * t * z + z ^ 2 by ring] at hv
  simpa using hasSum_gegenbauerPolynomial_eval_mul_pow_of_hasSum (𝕜 := ℝ) (t := t)
    (z := z) h (by simpa using hv)

/-! ### The full disc `|z| < 1` for `t ∈ [−1, 1]` -/

/-- **The complex binomial series** `(1 − u)^{−μ} = ∑ (μ)_n/n! uⁿ`, `‖u‖ < 1`, real `μ`. -/
theorem hasSum_ascPochhammer_div_factorial_mul_pow_complex (μ : ℝ) {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun n => (((ascPochhammer ℝ n).eval μ / (n ! : ℝ) : ℝ) : ℂ) * u ^ n)
      (1 / (1 - u) ^ (μ : ℂ)) := by
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (μ : ℂ)).hasSum
    (y := u) (by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      exact_mod_cast (show ‖u‖₊ < 1 by rw [← NNReal.coe_lt_coe]; simpa using hu))
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at h
  convert h using 3 with n
  rw [← ringChoose_add_sub_one_eq_ascPochhammer, Complex.ofReal_choose]
  push_cast
  rfl

/-- The generating function for complex `w` with `‖w‖ (2|t| + ‖w‖) < 1`. -/
theorem hasSum_gegenbauerPolynomial_eval_mul_pow_complex (μ t : ℝ) {w : ℂ}
    (h : ‖w‖ * (2 * |t| + ‖w‖) < 1) :
    HasSum (fun k => (((gegenbauerPolynomial μ k).eval t : ℝ) : ℂ) * w ^ k)
      (1 / (1 - 2 * (t : ℂ) * w + w ^ 2) ^ (μ : ℂ)) := by
  have hv := hasSum_ascPochhammer_div_factorial_mul_pow_complex μ
    ((norm_mul_two_mul_sub_le t w).trans_lt h)
  convert hasSum_gegenbauerPolynomial_eval_mul_pow_of_hasSum h hv using 3
  simp only [RCLike.ofReal_eq_complex_ofReal]
  ring

/-- A product of two complex numbers with positive real parts is not a nonpositive real. -/
theorem mul_mem_slitPlane_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    a * b ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨hre, him⟩ := hcon
  rw [Complex.mul_re] at hre
  rw [Complex.mul_im] at him
  have h1 := mul_le_mul_of_nonneg_left hre ha.le
  have h2 : a.im * (a.re * b.im + a.im * b.re) = 0 := by rw [him, mul_zero]
  nlinarith [mul_pos (mul_pos ha ha) hb, mul_nonneg (sq_nonneg a.im) hb.le]

/-- **The base stays in the slit plane**: for `t ∈ [−1, 1]` and `‖w‖ < 1`,
`1 − 2tw + w² = (1 − we)(1 − wē)` with `e = t + i√(1 − t²)` on the unit circle, and both
factors have positive real part. -/
theorem one_sub_two_mul_add_sq_mem_slitPlane {t : ℝ} (ht : |t| ≤ 1) {w : ℂ} (hw : ‖w‖ < 1) :
    1 - 2 * (t : ℂ) * w + w ^ 2 ∈ Complex.slitPlane := by
  set s := Real.sqrt (1 - t ^ 2)
  have hs : s ^ 2 = 1 - t ^ 2 :=
    Real.sq_sqrt (by nlinarith [abs_le.mp ht, sq_abs t, abs_nonneg t])
  set e : ℂ := (t : ℂ) + (s : ℂ) * Complex.I
  have hsC : (s : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by exact_mod_cast hs
  have he : ‖e‖ = 1 := by
    have : ‖e‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [e, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
      nlinarith [hs]
    nlinarith [norm_nonneg e]
  have hfac : 1 - 2 * (t : ℂ) * w + w ^ 2 = (1 - w * e) * (1 - w * (starRingEnd ℂ) e) := by
    simp only [e, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    linear_combination (-w ^ 2) * hsC + (w ^ 2 * (s : ℂ) ^ 2) * Complex.I_sq
  have hre : ∀ v : ℂ, ‖v‖ = 1 → 0 < (1 - w * v).re := fun v hv => by
    have := Complex.re_le_norm (w * v)
    rw [norm_mul, hv, mul_one] at this
    rw [Complex.sub_re, Complex.one_re]
    linarith
  rw [hfac]
  exact mul_mem_slitPlane_of_re_pos (hre e he) (hre _ (by rw [Complex.norm_conj, he]))

/-- The generating function on `ℂ`, `(1 − 2tw + w²)^{−μ}` with the principal branch. -/
def gegenbauerGeneratingFunction (μ t : ℝ) (w : ℂ) : ℂ :=
  1 / (1 - 2 * (t : ℂ) * w + w ^ 2) ^ (μ : ℂ)

theorem differentiableOn_gegenbauerGeneratingFunction (μ : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    DifferentiableOn ℂ (gegenbauerGeneratingFunction μ t) (Metric.ball 0 1) := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hslit := one_sub_two_mul_add_sq_mem_slitPlane ht hw
  have hq : DifferentiableAt ℂ (fun w : ℂ => 1 - 2 * (t : ℂ) * w + w ^ 2) w := by fun_prop
  refine (DifferentiableAt.div (differentiableAt_const _) (hq.cpow_const hslit) ?_)
    |>.differentiableWithinAt
  rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
  exact Or.inl (Complex.slitPlane_ne_zero hslit)

/-- On the small disc `‖w‖ < 1/3` the generating function is the sum of its Gegenbauer series,
as a power series at `0`. -/
theorem hasFPowerSeriesOnBall_gegenbauerGeneratingFunction (μ : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    HasFPowerSeriesOnBall (gegenbauerGeneratingFunction μ t)
      (FormalMultilinearSeries.ofScalars ℂ
        fun k => (((gegenbauerPolynomial μ k).eval t : ℝ) : ℂ)) 0 (1 / 3 : NNReal) where
  r_le := by
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    have hsr := (hasSum_gegenbauerPolynomial_eval_mul_pow μ t (1 / 3) (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      nlinarith [abs_nonneg t])).summable.abs
    refine hsr.congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    norm_num
  r_pos := by norm_num
  hasSum := fun {y} hy => by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] at hy
    have hy' : ‖y‖ < 1 / 3 := by
      have : (‖y‖₊ : ENNReal) < ((1 / 3 : NNReal) : ENNReal) := hy
      exact_mod_cast ENNReal.coe_lt_coe.mp this
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    exact hasSum_gegenbauerPolynomial_eval_mul_pow_complex μ t (by
      nlinarith [norm_nonneg y, abs_nonneg t])

/-- **The generating function of the Gegenbauer polynomials on the full disc**
[DLMF, (18.12.4)]: `∑_k C_k^μ(t) zᵏ = (1 − 2tz + z²)^{−μ}` for every real `μ`, every
`t ∈ [−1, 1]` and every `|z| < 1`.  The complex generating function is holomorphic on the unit
disc (`one_sub_two_mul_add_sq_mem_slitPlane`), so its Taylor series at `0` converges there, and
that series is the Gegenbauer series by uniqueness of coefficients. -/
theorem hasSum_gegenbauerPolynomial_eval_mul_pow_of_abs_le_one (μ : ℝ) {t z : ℝ} (ht : |t| ≤ 1)
    (hz : |z| < 1) :
    HasSum (fun k => (gegenbauerPolynomial μ k).eval t * z ^ k)
      (1 / (1 - 2 * t * z + z ^ 2) ^ μ) := by
  set R : NNReal := ⟨(|z| + 1) / 2, by positivity⟩
  have hR1 : (R : ℝ) < 1 := by show (|z| + 1) / 2 < 1; linarith
  have hzR : |z| < R := by show |z| < (|z| + 1) / 2; linarith
  have hd : DifferentiableOn ℂ (gegenbauerGeneratingFunction μ t) (Metric.closedBall 0 R) :=
    (differentiableOn_gegenbauerGeneratingFunction μ ht).mono
      (Metric.closedBall_subset_ball hR1)
  have hc := hd.hasFPowerSeriesOnBall (by
    rw [← NNReal.coe_pos]; show 0 < (|z| + 1) / 2; positivity)
  rw [hc.hasFPowerSeriesAt.eq_formalMultilinearSeries
    (hasFPowerSeriesOnBall_gegenbauerGeneratingFunction μ ht).hasFPowerSeriesAt] at hc
  have hs := hc.hasSum (y := (z : ℂ)) (by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    exact_mod_cast (show ‖(z : ℂ)‖₊ < R by
      rw [← NNReal.coe_lt_coe, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs]; exact hzR))
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at hs
  have hbase : 0 ≤ 1 - 2 * t * z + z ^ 2 := by
    nlinarith [sq_nonneg (z - t), abs_le.mp ht, sq_abs t, abs_nonneg t]
  rw [← Complex.hasSum_ofReal]
  convert hs using 1
  · funext k; push_cast; rfl
  · rw [gegenbauerGeneratingFunction, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_cpow hbase]
    push_cast
    rfl

/-- **The generating function of the Gegenbauer polynomials on the complex unit disc**:
`∑_k C_k^μ(t) w^k = (1 − 2tw + w²)^{−μ}` (principal branch) for `t ∈ [−1, 1]`, `|w| < 1`. -/
theorem hasSum_gegenbauerPolynomial_eval_mul_pow_of_norm_lt_one (μ : ℝ) {t : ℝ} (ht : |t| ≤ 1)
    {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k => (((gegenbauerPolynomial μ k).eval t : ℝ) : ℂ) * w ^ k)
      (gegenbauerGeneratingFunction μ t w) := by
  set R : NNReal := ⟨(‖w‖ + 1) / 2, by positivity⟩
  have hR1 : (R : ℝ) < 1 := by show (‖w‖ + 1) / 2 < 1; linarith
  have hwR : ‖w‖ < R := by show ‖w‖ < (‖w‖ + 1) / 2; linarith
  have hd : DifferentiableOn ℂ (gegenbauerGeneratingFunction μ t) (Metric.closedBall 0 R) :=
    (differentiableOn_gegenbauerGeneratingFunction μ ht).mono
      (Metric.closedBall_subset_ball hR1)
  have hc := hd.hasFPowerSeriesOnBall (by
    rw [← NNReal.coe_pos]; show 0 < (‖w‖ + 1) / 2; positivity)
  rw [hc.hasFPowerSeriesAt.eq_formalMultilinearSeries
    (hasFPowerSeriesOnBall_gegenbauerGeneratingFunction μ ht).hasFPowerSeriesAt] at hc
  have hs := hc.hasSum (y := w) (by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
    exact_mod_cast (show ‖w‖₊ < R by rw [← NNReal.coe_lt_coe, coe_nnnorm]; exact hwR))
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at hs
  exact hs

/-! ### The generating function as a power series at `0` -/

/-- On `|z| < 1/3` the real generating function is the sum of its Gegenbauer series, as a power
series at `0`. -/
theorem hasFPowerSeriesOnBall_gegenbauerGeneratingFunction_real (μ : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    HasFPowerSeriesOnBall (fun z : ℝ => 1 / (1 - 2 * t * z + z ^ 2) ^ μ)
      (FormalMultilinearSeries.ofScalars ℝ fun k => (gegenbauerPolynomial μ k).eval t) 0
      (1 / 3 : NNReal) where
  r_le := by
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    have hsr := (hasSum_gegenbauerPolynomial_eval_mul_pow μ t (1 / 3) (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      nlinarith [abs_nonneg t])).summable.abs
    refine hsr.congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    norm_num
  r_pos := by norm_num
  hasSum := fun {y} hy => by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm] at hy
    have hy' : |y| < 1 / 3 := by
      have : (‖y‖₊ : ENNReal) < ((1 / 3 : NNReal) : ENNReal) := hy
      have h := ENNReal.coe_lt_coe.mp this
      rw [← NNReal.coe_lt_coe, coe_nnnorm, Real.norm_eq_abs] at h
      simpa using h
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    exact hasSum_gegenbauerPolynomial_eval_mul_pow μ t y (by
      nlinarith [abs_nonneg y, abs_nonneg t])

/-! ### The Poisson-type series -/

/-- **`(k + μ) C_k^μ = μ (C_k^{μ+1} − C_{k−2}^{μ+1})`** [DLMF, (18.9.7)], with `k + 2` for `k`;
coefficientwise, from `(μ)_{m+1} = μ (μ + 1)_m`. -/
theorem gegenbauerPolynomial_add_two_mul_add_eq (μ : ℝ) (k : ℕ) :
    C ((k : ℝ) + 2 + μ) * gegenbauerPolynomial μ (k + 2) =
      C μ * (gegenbauerPolynomial (μ + 1) (k + 2) - gegenbauerPolynomial (μ + 1) k) := by
  ext i
  rw [coeff_C_mul, coeff_C_mul, coeff_sub]
  rcases lt_or_ge (k + 2) i with hi | hi
  · rw [coeff_gegenbauerPolynomial_of_lt μ hi, coeff_gegenbauerPolynomial_of_lt _ hi,
      coeff_gegenbauerPolynomial_of_lt _ (by omega : k < i)]
    ring
  obtain ⟨d, hd⟩ : ∃ d, k + 2 = i + d := ⟨k + 2 - i, by omega⟩
  rcases Nat.even_or_odd d with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by ring] at hd
    rw [hd, coeff_gegenbauerPolynomial_add_two_mul, coeff_gegenbauerPolynomial_add_two_mul]
    rcases j with _ | j
    · -- `i = k + 2`: the lower polynomial has degree below `i`
      rw [coeff_gegenbauerPolynomial_of_lt _ (by omega : k < i)]
      simp only [gegenbauerPolynomialCoeff, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
        add_zero, sub_zero]
      have hk : (k : ℝ) + 2 = i := by exact_mod_cast (by omega : k + 2 = i)
      have key : ((i : ℝ) + μ) * (ascPochhammer ℝ i).eval μ =
          μ * (ascPochhammer ℝ i).eval (μ + 1) := by
        rw [← eval_ascPochhammer_succ_eq_mul_eval_add_one, ascPochhammer_succ_eval]
        ring
      rw [hk, mul_div_assoc', mul_div_assoc', ← mul_assoc, key, mul_assoc]
    · have hk : k = i + 2 * j := by omega
      rw [hk, coeff_gegenbauerPolynomial_add_two_mul]
      simp only [gegenbauerPolynomialCoeff]
      have hP1 : (ascPochhammer ℝ (i + (j + 1))).eval μ =
          μ * (ascPochhammer ℝ (i + j)).eval (μ + 1) := by
        rw [← add_assoc, eval_ascPochhammer_succ_eq_mul_eval_add_one]
      have hP2 : (ascPochhammer ℝ (i + (j + 1))).eval (μ + 1) =
          (ascPochhammer ℝ (i + j)).eval (μ + 1) * (μ + 1 + (i + j : ℕ)) := by
        rw [← add_assoc, ascPochhammer_succ_eval]
      have hi' : ((i + 2 * j : ℕ) : ℝ) = i + 2 * j := by push_cast; ring
      rw [hP1, hP2, Nat.factorial_succ]
      push_cast
      have hjf : (j.factorial : ℝ) ≠ 0 := by positivity
      have hif : (i.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
  · rw [show i + (2 * j + 1) = i + 2 * j + 1 by ring] at hd
    rw [hd, coeff_gegenbauerPolynomial_add_two_mul_add_one,
      coeff_gegenbauerPolynomial_add_two_mul_add_one]
    rcases j with _ | j
    · rw [coeff_gegenbauerPolynomial_of_lt _ (by omega : k < i)]
      ring
    · rw [show k = i + 2 * j + 1 by omega, coeff_gegenbauerPolynomial_add_two_mul_add_one]
      ring

/-- The identity pointwise, for every `k`: `(k + μ) C_k^μ(t) = μ (C_k^{μ+1}(t) − C_{k−2}^{μ+1}(t))`,
with `C_{−2}^{μ+1} = C_{−1}^{μ+1} = 0`. -/
theorem add_mul_gegenbauerPolynomial_eval (μ t : ℝ) (k : ℕ) :
    ((k : ℝ) + μ) * (gegenbauerPolynomial μ k).eval t =
      μ * ((gegenbauerPolynomial (μ + 1) k).eval t -
        if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval t else 0) := by
  rcases k with _ | _ | k
  · simp
  · simp
    ring
  · have h := congrArg (eval t) (gegenbauerPolynomial_add_two_mul_add_eq μ k)
    simp only [eval_mul, eval_C, eval_sub] at h
    simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, show k + 2 - 2 = k by omega]
    push_cast
    linarith [h]

/-- **The generating function times `1 − r²`**: for every real `ν`, `t ∈ [−1, 1]` and `|r| < 1`,
`∑_k (C_k^ν(t) − C_{k−2}^ν(t)) rᵏ = (1 − r²) / (1 − 2tr + r²)^ν`, with `C_{−2}^ν = C_{−1}^ν = 0`. -/
theorem hasSum_gegenbauerPolynomial_sub_eval_mul_pow (ν : ℝ) {t r : ℝ} (ht : |t| ≤ 1)
    (hr : |r| < 1) :
    HasSum (fun k : ℕ => ((gegenbauerPolynomial ν k).eval t -
        if 2 ≤ k then (gegenbauerPolynomial ν (k - 2)).eval t else 0) * r ^ k)
      ((1 - r ^ 2) / (1 - 2 * t * r + r ^ 2) ^ ν) := by
  set G := 1 / (1 - 2 * t * r + r ^ 2) ^ ν
  have hf := hasSum_gegenbauerPolynomial_eval_mul_pow_of_abs_le_one ν ht hr
  set f : ℕ → ℝ := fun k => (gegenbauerPolynomial ν k).eval t * r ^ k
  set g : ℕ → ℝ := fun k => if 2 ≤ k then (gegenbauerPolynomial ν (k - 2)).eval t * r ^ k
    else 0
  have hg : HasSum g (r ^ 2 * G) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [g, Finset.sum_range_succ, Finset.sum_range_zero, show ¬ 2 ≤ 0 by omega,
      show ¬ 2 ≤ 1 by omega, ↓reduceIte, add_zero, sub_zero]
    convert hf.mul_left (r ^ 2) using 1
    funext k
    simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, show k + 2 - 2 = k by omega, pow_add, f]
    ring
  convert hf.sub hg using 1
  · funext k
    simp only [f, g]
    split_ifs <;> ring
  · simp only [G]
    ring

/-- **The Poisson-type series** [DLMF, (18.12.4) differentiated]:
`∑_k (k + μ) C_k^μ(t) rᵏ = μ (1 − r²) / (1 − 2tr + r²)^{μ+1}` for every real `μ`,
`t ∈ [−1, 1]` and `|r| < 1` — the generating function of the `C_k^{μ+1}` times `1 − r²`. -/
theorem hasSum_add_mul_gegenbauerPolynomial_eval_mul_pow (μ : ℝ) {t r : ℝ} (ht : |t| ≤ 1)
    (hr : |r| < 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + μ) * (gegenbauerPolynomial μ k).eval t * r ^ k)
      (μ * (1 - r ^ 2) / (1 - 2 * t * r + r ^ 2) ^ (μ + 1)) := by
  convert (hasSum_gegenbauerPolynomial_sub_eval_mul_pow (μ + 1) ht hr).mul_left μ using 1
  · funext k
    rw [add_mul_gegenbauerPolynomial_eval]
    ring
  · ring

end ClassicalAnalysis
