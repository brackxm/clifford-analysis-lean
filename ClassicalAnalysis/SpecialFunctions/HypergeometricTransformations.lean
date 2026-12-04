/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.BinomialHypergeometric
public import ClassicalAnalysis.SpecialFunctions.WatsonSummation

/-!
# The Gauss hypergeometric function: its Gamma form, Pfaff's and a quadratic transformation

Clifford-free.  Mathlib's `₂F₁ a b c` (`ordinaryHypergeometric`, here over `ℝ`) is the sum of its
power series `∑ (a)_n (b)_n/((c)_n n!) zⁿ`.  This file adds:

* `one_le_radius_ordinaryHypergeometricSeries`, `hasSum_ordinaryHypergeometric`,
  `summable_abs_ordinaryHypergeometric`, `analyticAt_ordinaryHypergeometric` — for `c` not a
  nonpositive integer the series converges absolutely on `|z| < 1`, to `₂F₁ a b c z`, which is
  real-analytic there (whatever `a` and `b`);
* `gammaHypergeometric`, `gammaHypergeometric_eq_ordinaryHypergeometric` — the form
  `F(a, b; c; z) = Γ(c)/(Γ(a)Γ(b)) ∑ Γ(a + n)Γ(b + n)/Γ(c + n) zⁿ/n!` of [BDeSS04, §4, p. 10],
  equal to `₂F₁` when none of `a`, `b`, `c` is a nonpositive integer;
* `hasSum_sum_antidiagonal_binomial` — the rearrangement of `∑ₖ αₖ zᵏ (1 + εz)^{−(s + qk)}`
  into a power series of `z`, the rows expanded by the binomial series;
* `ordinaryHypergeometric_pfaff` — **Pfaff's transformation**
  `₂F₁(a, b; c; z) = (1 − z)^{−a} ₂F₁(a, c − b; c; z/(z − 1))`, `|z| < 1/2`;
* `ordinaryHypergeometric_quadratic` — **the quadratic transformation**
  `₂F₁(a, b; a − b + 1; z) = (1 + z)^{−a} ₂F₁(a/2, (a + 1)/2; a − b + 1; 4z/(1 + z)²)`,
  `|z| < 1/6`.

Both transformations hold on larger discs; the small discs are where the double series
converges absolutely, which is all the identity theorem needs downstream
(`ClassicalAnalysis/SpecialFunctions/FerrersLaplaceBessel.lean`).  The coefficient identities are
the Chu–Vandermonde identity `sum_antidiagonal_choose_mul_ascPochhammer`: for Pfaff's
`∑ₖ C(n, k)(−1)ᵏ (c − b)_k (c + k)_{n−k} = (b)_n`, for the quadratic one
`(a)_{2k}(a + 2k)_{n−k} = (a)_n (a + n)_k` and `∑ₖ C(n, k)(−1)ᵏ (a + n)_k (c + k)_{n−k}
= (c − a − n)_n = (−1)ⁿ (a + 1 − c)_n`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Finset Polynomial Filter Topology
open scoped Nat

namespace ClassicalAnalysis

/-! ### Convergence and analyticity of `₂F₁` on the unit disc -/

/-- The radius of convergence of `₂F₁(a, b; c; ·)` is at least `1` when `c` is not a nonpositive
integer (it is `∞` when `a` or `b` is one). -/
theorem one_le_radius_ordinaryHypergeometricSeries (a b : ℝ) {c : ℝ}
    (hc : ∀ n : ℕ, (n : ℝ) ≠ -c) : 1 ≤ (ordinaryHypergeometricSeries ℝ a b c).radius := by
  by_cases ha : ∃ k : ℕ, (k : ℝ) = -a
  · obtain ⟨k, hk⟩ := ha
    rw [show a = -(k : ℝ) by linarith, ordinaryHypergeometric_radius_top_of_neg_nat₁]
    exact le_top
  by_cases hb : ∃ k : ℕ, (k : ℝ) = -b
  · obtain ⟨k, hk⟩ := hb
    rw [show b = -(k : ℝ) by linarith, ordinaryHypergeometric_radius_top_of_neg_nat₂]
    exact le_top
  push Not at ha hb
  rw [ordinaryHypergeometricSeries_radius_eq_one _ a b c fun k => ⟨ha k, hb k, hc k⟩]

/-- `|x| < 1` lies in the disc of convergence of `₂F₁(a, b; c; ·)`, `c` not a nonpositive
integer. -/
theorem mem_eball_radius_ordinaryHypergeometricSeries (a b : ℝ) {c : ℝ}
    (hc : ∀ n : ℕ, (n : ℝ) ≠ -c) {x : ℝ} (hx : |x| < 1) :
    x ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius := by
  rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
  refine lt_of_lt_of_le ?_ (one_le_radius_ordinaryHypergeometricSeries a b hc)
  exact_mod_cast (show ‖x‖₊ < 1 by rw [← NNReal.coe_lt_coe]; simpa using hx)

/-- The series of `₂F₁(a, b; c; x)` sums to `₂F₁ a b c x` for `|x| < 1`, `c` not a nonpositive
integer. -/
theorem hasSum_ordinaryHypergeometric (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, (n : ℝ) ≠ -c) {x : ℝ}
    (hx : |x| < 1) :
    HasSum (fun n => ordinaryHypergeometricCoefficient a b c n * x ^ n) (₂F₁ a b c x) := by
  have h := (ordinaryHypergeometricSeries ℝ a b c).hasSum
    (mem_eball_radius_ordinaryHypergeometricSeries a b hc hx)
  rw [ordinaryHypergeometricSeries_apply_eq'] at h
  exact h

/-- The series of `₂F₁(a, b; c; x)` converges absolutely for `|x| < 1`. -/
theorem summable_abs_ordinaryHypergeometric (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, (n : ℝ) ≠ -c)
    {x : ℝ} (hx : |x| < 1) :
    Summable fun n => |ordinaryHypergeometricCoefficient a b c n| * |x| ^ n := by
  have h := (ordinaryHypergeometricSeries ℝ a b c).summable_norm_apply
    (mem_eball_radius_ordinaryHypergeometricSeries a b hc hx)
  refine h.congr fun n => ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pow]

/-- `₂F₁ a b c` is real-analytic on `|x| < 1`, `c` not a nonpositive integer. -/
theorem analyticAt_ordinaryHypergeometric (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, (n : ℝ) ≠ -c)
    {x : ℝ} (hx : |x| < 1) : AnalyticAt ℝ (₂F₁ a b c) x := by
  have hpos : 0 < (ordinaryHypergeometricSeries ℝ a b c).radius :=
    lt_of_lt_of_le zero_lt_one (one_le_radius_ordinaryHypergeometricSeries a b hc)
  exact ((ordinaryHypergeometricSeries ℝ a b c).hasFPowerSeriesOnBall hpos).analyticAt_of_mem
    (mem_eball_radius_ordinaryHypergeometricSeries a b hc hx)

/-- `₂F₁(a, b; c; x) = ₂F₁(b, a; c; x)`. -/
theorem ordinaryHypergeometric_comm (a b c x : ℝ) : ₂F₁ a b c x = ₂F₁ b a c x := by
  unfold ordinaryHypergeometric
  rw [ordinaryHypergeometricSeries_symm]

/-! ### The Gamma form of [BDeSS04] -/

/-- **The hypergeometric function** in the form of [BDeSS04, §4, p. 10]:
`F(a, b; c; z) = Γ(c)/(Γ(a)Γ(b)) ∑ₙ Γ(a + n)Γ(b + n)/Γ(c + n) zⁿ/n!`, meant for `|z| < 1`. -/
def gammaHypergeometric (a b c z : ℝ) : ℝ :=
  Gamma c / (Gamma a * Gamma b) *
    ∑' n : ℕ, Gamma (a + n) * Gamma (b + n) / Gamma (c + n) * z ^ n / (n ! : ℝ)

/-- `(c)_n ≠ 0` when `c` is not a nonpositive integer. -/
theorem ascPochhammer_eval_ne_zero_of_ne_neg_nat {c : ℝ} (hc : ∀ n : ℕ, (n : ℝ) ≠ -c) (n : ℕ) :
    (ascPochhammer ℝ n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, -, hk⟩
  exact hc k (by linarith)

/-- `Γ(c) ≠ 0` when `c` is not a nonpositive integer. -/
theorem Gamma_ne_zero_of_ne_neg_nat {c : ℝ} (hc : ∀ n : ℕ, (n : ℝ) ≠ -c) : Gamma c ≠ 0 :=
  Real.Gamma_ne_zero fun m hm => hc m (by linarith)

/-- `Γ(c + n) = (c)_n Γ(c)` when `c` is not a nonpositive integer. -/
theorem Gamma_add_nat_of_ne_neg_nat {c : ℝ} (hc : ∀ n : ℕ, (n : ℝ) ≠ -c) (n : ℕ) :
    Gamma (c + n) = (ascPochhammer ℝ n).eval c * Gamma c :=
  Gamma_add_nat_eq_mul_ascPochhammer fun i _ h => hc i (by linarith)

/-- **[BDeSS04, §4, p. 10]**: the Gamma form of the hypergeometric function is mathlib's `₂F₁`
when none of `a`, `b`, `c` is a nonpositive integer. -/
theorem gammaHypergeometric_eq_ordinaryHypergeometric {a b c : ℝ} (ha : ∀ n : ℕ, (n : ℝ) ≠ -a)
    (hb : ∀ n : ℕ, (n : ℝ) ≠ -b) (hc : ∀ n : ℕ, (n : ℝ) ≠ -c) (z : ℝ) :
    gammaHypergeometric a b c z = ₂F₁ a b c z := by
  rw [gammaHypergeometric, ordinaryHypergeometric_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [Gamma_add_nat_of_ne_neg_nat ha, Gamma_add_nat_of_ne_neg_nat hb,
    Gamma_add_nat_of_ne_neg_nat hc, smul_eq_mul]
  have h1 := Gamma_ne_zero_of_ne_neg_nat ha
  have h2 := Gamma_ne_zero_of_ne_neg_nat hb
  have h3 := Gamma_ne_zero_of_ne_neg_nat hc
  have h4 := ascPochhammer_eval_ne_zero_of_ne_neg_nat hc n
  have h5 : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### Rearranging binomially expanded rows -/

/-- `C(−t, j) = (−1)ʲ (t)_j/j!`. -/
theorem ringChoose_neg_eq_div (t : ℝ) (j : ℕ) :
    Ring.choose (-t) j = (-1) ^ j * ((ascPochhammer ℝ j).eval t / (j ! : ℝ)) := by
  rw [ringChoose_neg_eq, ordinaryHypergeometricCoefficient,
    mul_inv_cancel_right₀ (ascPochhammer_pos j (1 : ℝ) one_pos).ne', div_eq_inv_mul]

/-- **Rearranging binomially expanded rows**: if `∑ₖ |αₖ| (|z|/(1 − |z|)^q)ᵏ < ∞`, `|z| < 1`
and `|ε| = 1`, then `∑ₖ αₖ zᵏ (1 + εz)^{−(s + qk)} = ∑ₙ dₙ zⁿ` with
`dₙ = ∑_{k + j = n} αₖ C(−(s + qk), j) εʲ`. -/
theorem hasSum_sum_antidiagonal_binomial {α : ℕ → ℝ} (s : ℝ) (q : ℕ) {ε z : ℝ} (hε : |ε| = 1)
    (hz : |z| < 1) (hα : Summable fun k => |α k| * (|z| / (1 - |z|) ^ q) ^ k) :
    HasSum (fun n => (∑ kj ∈ antidiagonal n,
        α kj.1 * Ring.choose (-(s + q * kj.1)) kj.2 * ε ^ kj.2) * z ^ n)
      (∑' k : ℕ, α k * z ^ k * (1 + ε * z) ^ (-(s + q * k))) := by
  set r := |z| with hr
  have hr0 : 0 ≤ r := abs_nonneg z
  have h1r : 0 < 1 - r := by linarith
  have h1r' : 1 - r ≤ 1 := by linarith
  have hεz : |ε * z| < 1 := by rw [abs_mul, hε, one_mul]; exact hz
  have hr1 : |r| < 1 := by rw [abs_of_nonneg hr0]; exact hz
  set T : ℕ × ℕ → ℝ := fun p =>
    α p.1 * z ^ p.1 * (Ring.choose (-(s + q * p.1)) p.2 * (ε * z) ^ p.2) with hT
  have hrow : ∀ k : ℕ, HasSum (fun j => T (k, j))
      (α k * z ^ k * (1 + ε * z) ^ (-(s + q * k))) :=
    fun k => (hasSum_ringChoose_mul_pow (s + q * k) hεz).mul_left _
  -- the majorant
  set M : ℕ × ℕ → ℝ := fun p => |α p.1| * r ^ p.1 *
    ((ascPochhammer ℝ p.2).eval |s + q * p.1| / (p.2 ! : ℝ) * r ^ p.2) with hM
  have hM0 : 0 ≤ M := fun p => by
    have := (abs_nonneg _).trans (abs_ascPochhammer_eval_le (s + q * p.1) p.2)
    simp only [hM, Pi.zero_apply]
    positivity
  have hTM : ∀ p, ‖T p‖ ≤ M p := fun p => by
    simp only [hT, hM, Real.norm_eq_abs, abs_mul, abs_pow, hε, one_mul, ← hr]
    rw [ringChoose_neg_eq_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div,
      Nat.abs_cast]
    have h1 := abs_ascPochhammer_eval_le (s + q * p.1) p.2
    have h2 : (0 : ℝ) < p.2 ! := by positivity
    gcongr
  have hrowM : ∀ k : ℕ, HasSum (fun j => M (k, j))
      (|α k| * r ^ k * (1 / (1 - r) ^ |s + q * k|)) :=
    fun k => (hasSum_ascPochhammer_div_factorial_mul_pow |s + q * k| hr1).mul_left _
  have hbound : ∀ k : ℕ, |α k| * r ^ k * (1 / (1 - r) ^ |s + q * k|) ≤
      (1 / (1 - r) ^ |s|) * (|α k| * (r / (1 - r) ^ q) ^ k) := fun k => by
    have hle : |s + q * k| ≤ |s| + ((q * k : ℕ) : ℝ) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (show (0 : ℝ) ≤ q * k by positivity)]
      push_cast
      rfl
    have h1 : (1 - r) ^ (|s| + ((q * k : ℕ) : ℝ)) ≤ (1 - r) ^ |s + q * k| :=
      Real.rpow_le_rpow_of_exponent_ge h1r h1r' hle
    have h2 : (1 - r) ^ (|s| + ((q * k : ℕ) : ℝ)) = (1 - r) ^ |s| * ((1 - r) ^ q) ^ k := by
      rw [rpow_add h1r, rpow_natCast, pow_mul]
    rw [h2] at h1
    have h3 : 0 < (1 - r) ^ |s| := rpow_pos_of_pos h1r _
    have h4 : 0 < ((1 - r) ^ q) ^ k := by positivity
    have hA : 0 ≤ |α k| * r ^ k := by have := abs_nonneg (α k); positivity
    calc |α k| * r ^ k * (1 / (1 - r) ^ |s + q * k|) = |α k| * r ^ k / (1 - r) ^ |s + q * k| := by
          ring
      _ ≤ |α k| * r ^ k / ((1 - r) ^ |s| * ((1 - r) ^ q) ^ k) :=
          div_le_div_of_nonneg_left hA (by positivity) h1
      _ = _ := by rw [div_pow]; field_simp
  have hMs : Summable M := by
    rw [summable_prod_of_nonneg hM0]
    refine ⟨fun k => (hrowM k).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hα.mul_left (1 / (1 - r) ^ |s|))
    · rw [(hrowM k).tsum_eq]; have := abs_nonneg (α k); positivity
    · rw [(hrowM k).tsum_eq]; exact hbound k
  have htot : HasSum T (∑' p, T p) := (Summable.of_norm_bounded hMs hTM).hasSum
  have h1 := htot.prod_fiberwise hrow
  have h2 : HasSum (fun n => ∑ kj ∈ antidiagonal n, T kj) (∑' p, T p) := by
    have h := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr htot
    refine h.sigma fun n => ?_
    rw [← Finset.sum_coe_sort (antidiagonal n) T]
    exact hasSum_fintype _
  rw [h1.tsum_eq.symm] at h2
  refine h2.congr_fun fun n => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun kj hkj => ?_
  rw [mem_antidiagonal] at hkj
  simp only [hT, mul_pow, ← hkj, pow_add]
  ring

/-- `C(−t, j)(−1)ʲ = (t)_j/j!`. -/
theorem ringChoose_neg_mul_neg_one_pow (t : ℝ) (j : ℕ) :
    Ring.choose (-t) j * (-1) ^ j = (ascPochhammer ℝ j).eval t / (j ! : ℝ) := by
  rw [ringChoose_neg_eq_div, mul_comm, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul]

/-! ### Pfaff's transformation -/

/-- Pfaff's coefficient identity: `∑_{k + j = n} (a)_k (c − b)_k/((c)_k k!) (−1)ᵏ C(−(a + k), j)
(−1)ʲ = (a)_n (b)_n/((c)_n n!)`, by Chu–Vandermonde. -/
theorem sum_antidiagonal_pfaff (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, (n : ℝ) ≠ -c) (n : ℕ) :
    ∑ kj ∈ antidiagonal n, ordinaryHypergeometricCoefficient a (c - b) c kj.1 * (-1) ^ kj.1 *
      Ring.choose (-(a + ((1 : ℕ) : ℝ) * kj.1)) kj.2 * (-1) ^ kj.2 =
    ordinaryHypergeometricCoefficient a b c n := by
  have key : ∀ kj ∈ antidiagonal n,
      ordinaryHypergeometricCoefficient a (c - b) c kj.1 * (-1) ^ kj.1 *
        Ring.choose (-(a + ((1 : ℕ) : ℝ) * kj.1)) kj.2 * (-1) ^ kj.2 =
      (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval c * (n ! : ℝ)) *
        ((n.choose kj.1 : ℝ) * ((-1) ^ kj.1 * (ascPochhammer ℝ kj.1).eval (c - b) *
          (ascPochhammer ℝ kj.2).eval (c + kj.1))) := by
    rintro ⟨k, j⟩ hkj
    rw [mem_antidiagonal] at hkj
    subst hkj
    simp only
    rw [mul_assoc _ (Ring.choose _ _), ringChoose_neg_mul_neg_one_pow, Nat.cast_one, one_mul,
      ascPochhammer_eval_add a k j, ascPochhammer_eval_add c k j,
      ← Nat.add_choose_mul_factorial_mul_factorial k j, ← Nat.choose_symm_add]
    have h1 := ascPochhammer_eval_ne_zero_of_ne_neg_nat hc k
    have h2 : (ascPochhammer ℝ j).eval (c + k) ≠ 0 := by
      have := ascPochhammer_eval_ne_zero_of_ne_neg_nat hc (k + j)
      rw [ascPochhammer_eval_add] at this
      exact right_ne_zero_of_mul this
    have h3 : ((k + j).choose k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_right k j)).ne'
    have h4 : (k ! : ℝ) ≠ 0 := by positivity
    have h5 : (j ! : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [sum_congr rfl key, ← mul_sum, sum_antidiagonal_choose_mul_ascPochhammer,
    sub_sub_cancel, ordinaryHypergeometricCoefficient]
  have h1 := ascPochhammer_eval_ne_zero_of_ne_neg_nat hc n
  have h5 : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Pfaff's transformation** `₂F₁(a, b; c; z) = (1 − z)^{−a} ₂F₁(a, c − b; c; z/(z − 1))` for
`|z| < 1/2`, `c` not a nonpositive integer. -/
theorem ordinaryHypergeometric_pfaff (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, (n : ℝ) ≠ -c) {z : ℝ}
    (hz : |z| < 1 / 2) :
    ₂F₁ a b c z = (1 - z) ^ (-a) * ₂F₁ a (c - b) c (z / (z - 1)) := by
  set β := ordinaryHypergeometricCoefficient a (c - b) c with hβ
  have hz1 : |z| < 1 := by linarith
  have h1z : 0 < 1 - z := by linarith [le_abs_self z]
  have hr0 : 0 ≤ |z| / (1 - |z|) ^ 1 := by
    have : 0 < 1 - |z| := by linarith
    positivity
  have hr : |z| / (1 - |z|) ^ 1 < 1 := by
    rw [pow_one, div_lt_one (by linarith)]
    linarith
  have hw : |z / (z - 1)| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr (by linarith [le_abs_self z]))]
    rw [abs_sub_comm]
    calc |z| < 1 - |z| := by linarith
      _ ≤ |1 - z| := by
        have := abs_sub_abs_le_abs_sub 1 z
        rw [abs_one] at this
        exact this
  have hα : Summable fun k => |β k * (-1) ^ k| * (|z| / (1 - |z|) ^ 1) ^ k := by
    refine (summable_abs_ordinaryHypergeometric a (c - b) hc
      (x := |z| / (1 - |z|) ^ 1) (by rwa [abs_of_nonneg hr0])).congr fun k => ?_
    simp only [hβ, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg hr0]
  have h := hasSum_sum_antidiagonal_binomial (α := fun k => β k * (-1) ^ k) a 1 (ε := -1)
    (by simp) hz1 hα
  simp only [hβ, sum_antidiagonal_pfaff a b hc] at h
  rw [(hasSum_ordinaryHypergeometric a b hc hz1).unique h,
    ← (hasSum_ordinaryHypergeometric a (c - b) hc hw).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [show (1 + -1 * z) = 1 - z by ring,
    show -(a + ((1 : ℕ) : ℝ) * k) = -a + -(k : ℝ) by push_cast; ring, rpow_add h1z,
    rpow_neg h1z.le (k : ℝ), rpow_natCast,
    show z / (z - 1) = -z / (1 - z) by rw [← neg_sub, div_neg, neg_div], div_pow, neg_pow z]
  have : (1 - z) ^ k ≠ 0 := pow_ne_zero _ h1z.ne'
  field_simp

/-! ### The quadratic transformation -/

/-- `(−1)ⁿ (c − (a + n))_n = (a + 1 − c)_n`. -/
theorem neg_one_pow_mul_ascPochhammer_eval_sub (a c : ℝ) (n : ℕ) :
    (-1) ^ n * (ascPochhammer ℝ n).eval (c - (a + n)) = (ascPochhammer ℝ n).eval (a + 1 - c) := by
  rw [show c - (a + n) = -(a + n - c) by ring, ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_ascPochhammer, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul, show a + n - c - n + 1 = a + 1 - c by ring]

/-- The coefficient identity of the quadratic transformation:
`∑_{k + j = n} (a/2)_k ((a + 1)/2)_k/((c)_k k!) 4ᵏ C(−(a + 2k), j)
= (a)_n (a + 1 − c)_n/((c)_n n!)`,
by `(a)_{2k}(a + 2k)_j = (a)_n (a + n)_k` and Chu–Vandermonde. -/
theorem sum_antidiagonal_quadratic (a : ℝ) {c : ℝ} (hc : ∀ n : ℕ, (n : ℝ) ≠ -c) (n : ℕ) :
    ∑ kj ∈ antidiagonal n, ordinaryHypergeometricCoefficient (a / 2) ((a + 1) / 2) c kj.1 *
      4 ^ kj.1 * Ring.choose (-(a + ((2 : ℕ) : ℝ) * kj.1)) kj.2 * 1 ^ kj.2 =
    ordinaryHypergeometricCoefficient a (a + 1 - c) c n := by
  have key : ∀ kj ∈ antidiagonal n,
      ordinaryHypergeometricCoefficient (a / 2) ((a + 1) / 2) c kj.1 *
        4 ^ kj.1 * Ring.choose (-(a + ((2 : ℕ) : ℝ) * kj.1)) kj.2 * 1 ^ kj.2 =
      (-1) ^ n * ((ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval c * (n ! : ℝ))) *
        ((n.choose kj.1 : ℝ) * ((-1) ^ kj.1 * (ascPochhammer ℝ kj.1).eval (a + n) *
          (ascPochhammer ℝ kj.2).eval (c + kj.1))) := by
    rintro ⟨k, j⟩ hkj
    rw [mem_antidiagonal] at hkj
    subst hkj
    simp only
    have hsign : (-1 : ℝ) ^ j = (-1) ^ (k + j) * (-1) ^ k := by
      rw [pow_add, mul_comm ((-1 : ℝ) ^ k) ((-1) ^ j), mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
        one_pow, mul_one]
    have hdup := ascPochhammer_eval_two_mul (a / 2) k
    rw [show 2 * (a / 2) = a by ring, show a / 2 + 1 / 2 = (a + 1) / 2 by ring] at hdup
    have hp1 := ascPochhammer_eval_add a (2 * k) j
    have hp2 := ascPochhammer_eval_add a (k + j) k
    rw [show k + j + k = 2 * k + j by ring] at hp2
    have h1 := ascPochhammer_eval_ne_zero_of_ne_neg_nat hc k
    have h2 : (ascPochhammer ℝ j).eval (c + k) ≠ 0 := by
      have := ascPochhammer_eval_ne_zero_of_ne_neg_nat hc (k + j)
      rw [ascPochhammer_eval_add] at this
      exact right_ne_zero_of_mul this
    have h3 : ((k + j).choose j : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_left j k)).ne'
    have h4 : (k ! : ℝ) ≠ 0 := by positivity
    have h5 : (j ! : ℝ) ≠ 0 := by positivity
    have e : (ascPochhammer ℝ k).eval (a / 2) * (ascPochhammer ℝ k).eval ((a + 1) / 2) * 4 ^ k *
        (ascPochhammer ℝ j).eval (a + ((2 : ℕ) : ℝ) * k) =
        (ascPochhammer ℝ (k + j)).eval a * (ascPochhammer ℝ k).eval (a + ((k + j : ℕ) : ℝ)) := by
      rw [← hp2, hp1, hdup]
      push_cast
      ring
    have hL : ordinaryHypergeometricCoefficient (a / 2) ((a + 1) / 2) c k * 4 ^ k *
        Ring.choose (-(a + ((2 : ℕ) : ℝ) * k)) j * 1 ^ j =
        ((ascPochhammer ℝ k).eval (a / 2) * (ascPochhammer ℝ k).eval ((a + 1) / 2) * 4 ^ k *
          (ascPochhammer ℝ j).eval (a + ((2 : ℕ) : ℝ) * k)) * (-1) ^ j /
          ((k ! : ℝ) * (ascPochhammer ℝ k).eval c * (j ! : ℝ)) := by
      rw [ringChoose_neg_eq_div, one_pow, mul_one, ordinaryHypergeometricCoefficient]
      field_simp
    rw [hL, e, hsign, ascPochhammer_eval_add c k j,
      ← Nat.add_choose_mul_factorial_mul_factorial k j, ← Nat.choose_symm_add]
    rw [← Nat.choose_symm_add] at h3
    push_cast
    field_simp
  rw [sum_congr rfl key, ← mul_sum, sum_antidiagonal_choose_mul_ascPochhammer,
    ordinaryHypergeometricCoefficient, ← neg_one_pow_mul_ascPochhammer_eval_sub a c n]
  have h1 := ascPochhammer_eval_ne_zero_of_ne_neg_nat hc n
  have h5 : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **The quadratic transformation**
`₂F₁(a, b; a − b + 1; z) = (1 + z)^{−a} ₂F₁(a/2, (a + 1)/2; a − b + 1; 4z/(1 + z)²)` for
`|z| < 1/6`, `a − b + 1` not a nonpositive integer. -/
theorem ordinaryHypergeometric_quadratic (a b : ℝ) (hc : ∀ n : ℕ, (n : ℝ) ≠ -(a - b + 1))
    {z : ℝ} (hz : |z| < 1 / 6) :
    ₂F₁ a b (a - b + 1) z =
      (1 + z) ^ (-a) * ₂F₁ (a / 2) ((a + 1) / 2) (a - b + 1) (4 * z / (1 + z) ^ 2) := by
  set c := a - b + 1 with hcdef
  set γ := ordinaryHypergeometricCoefficient (a / 2) ((a + 1) / 2) c with hγ
  have hz0 := abs_nonneg z
  have hz1 : |z| < 1 := by linarith
  have h1z : 0 < 1 + z := by linarith [neg_abs_le z]
  have h1r : 0 < 1 - |z| := by linarith
  have hr0 : 0 ≤ |z| / (1 - |z|) ^ 2 := by positivity
  have hr4 : 4 * (|z| / (1 - |z|) ^ 2) < 1 := by
    have : 0 < (1 - |z|) ^ 2 := by positivity
    rw [← mul_div_assoc, div_lt_one this]
    nlinarith
  have hw : |4 * z / (1 + z) ^ 2| < 1 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (show (0 : ℝ) < (1 + z) ^ 2 by positivity)]
    calc 4 * |z| / (1 + z) ^ 2 ≤ 4 * |z| / (1 - |z|) ^ 2 := by
          gcongr
          linarith [neg_abs_le z]
      _ = 4 * (|z| / (1 - |z|) ^ 2) := by ring
      _ < 1 := hr4
  have h4r : 0 ≤ 4 * (|z| / (1 - |z|) ^ 2) := by positivity
  have hα : Summable fun k => |γ k * 4 ^ k| * (|z| / (1 - |z|) ^ 2) ^ k := by
    refine (summable_abs_ordinaryHypergeometric (a / 2) ((a + 1) / 2) hc
      (x := 4 * (|z| / (1 - |z|) ^ 2)) (by rwa [abs_of_nonneg h4r])).congr fun k => ?_
    simp only [hγ, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg h4r,
      mul_pow]
    ring
  have h := hasSum_sum_antidiagonal_binomial (α := fun k => γ k * 4 ^ k) a 2 (ε := 1)
    (by simp) hz1 hα
  simp only [hγ, sum_antidiagonal_quadratic a hc] at h
  rw [show a + 1 - c = b by rw [hcdef]; ring] at h
  rw [(hasSum_ordinaryHypergeometric a b hc hz1).unique h,
    ← (hasSum_ordinaryHypergeometric (a / 2) ((a + 1) / 2) hc hw).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [one_mul, show -(a + ((2 : ℕ) : ℝ) * k) = -a + -((2 * k : ℕ) : ℝ) by push_cast; ring,
    rpow_add h1z, rpow_neg h1z.le ((2 * k : ℕ) : ℝ), rpow_natCast, div_pow, mul_pow, ← pow_mul]
  have : (1 + z) ^ (2 * k) ≠ 0 := pow_ne_zero _ h1z.ne'
  field_simp

end ClassicalAnalysis
