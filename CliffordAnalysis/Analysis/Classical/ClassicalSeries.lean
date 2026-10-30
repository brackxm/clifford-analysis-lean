/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Classical.AsymptoticLaws
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Classical series

Classical series and inequalities (classical): Carleman's and Hardy's inequalities, the
Stolz–Cesàro and Silverman–Toeplitz theorems, Kronecker's lemma, the Tauberian theorems of Tauber
and Frobenius, Mertens' theorem on Cauchy products, the tests of Raabe, Kummer and Abel, the
Bertrand series, the odd and alternating zeta series and the irrationality of `e`:

* `prod_carleman_weight`, `geom_mean_le_carleman`, `sum_Ico_inv_mul_succ_le`, `carleman` —
  **Carleman's inequality** `∑_{n < N} (a₀ ⋯ aₙ)^{1/(n+1)} ≤ e ∑_{k < N} a_k`, `a_k ≥ 0`, by Pólya's
  weights `c_k = (k + 2)^{k+1}/(k + 1)ᵏ`, AM–GM and `(1 + 1/(k + 1))^{k+1} ≤ e`.
* `hardy_two` — **Hardy's inequality** for `p = 2`, `∑_{n < N} (Aₙ/(n + 1))² ≤ 4 ∑_{n < N} aₙ²`,
  `Aₙ = a₀ + ⋯ + aₙ`, by a telescoping bound and Cauchy–Schwarz.
* `schur_of_le`, `schur` — **Schur's inequality**
  `xᵗ(x − y)(x − z) + yᵗ(y − x)(y − z) + zᵗ(z − x)(z − y) ≥ 0` for `x, y, z ≥ 0`, `t ∈ ℕ`.
* `tendsto_div_of_tendsto_sub_div_sub` — **the Stolz–Cesàro theorem**: `aₙ/bₙ → L` when `bₙ`
  increases strictly to `∞` and `(a_{n+1} − aₙ)/(b_{n+1} − bₙ) → L`.
* `tendsto_sum_mul_of_regular` — **the Silverman–Toeplitz theorem** for triangular matrices: columns
  tending to `0`, row sums to `1` and bounded absolute row sums make `∑_{k ≤ n} c_{n,k} x_k → lim x`.
* `tendsto_sum_div_of_tendsto_sum_div` — **Kronecker's lemma**: `(1/bₙ) ∑_{k < n} x_k → 0` when
  `bₙ > 0` increases strictly to `∞` and `∑ x_k/b_k` converges, by summation by parts and
  Stolz–Cesàro.
* `one_sub_pow_le_mul_one_sub`, `tendsto_sum_of_tendsto_tsum_mul_pow` — **Tauber's theorem**: if
  `n aₙ → 0` and `∑ aₙ xⁿ → s` as `x → 1⁻`, then `∑ aₙ = s`.
* `hasSum_sub_prev_mul_pow`, `tendsto_tsum_mul_pow_of_cesaro` — **Frobenius' theorem**: a Cesàro
  summable series is Abel summable to the same sum, as `∑ aₙ xⁿ = (1 − x)² ∑ Tₙ xⁿ` for the sums
  `Tₙ` of the partial sums.
* `tendsto_sum_cauchy_product` — **Mertens' theorem on Cauchy products**: if `∑ |aₙ|` converges and
  `∑ bₙ = B`, then `∑ₙ ∑_{k ≤ n} a_k b_{n−k} = (∑ aₙ) B`.
* `summable_of_raabe` — **Raabe's test**: a positive series converges if `n (aₙ/a_{n+1} − 1) ≥ r`
  eventually, for some `r > 1`.
* `summable_of_kummer` — **Kummer's test**: a positive series converges if
  `cₙ aₙ/a_{n+1} − c_{n+1} ≥ δ > 0` eventually for some positive `cₙ`.
* `one_div_mul_log_rpow_antitone`, `condensed_one_div_mul_log_rpow`,
  `summable_one_div_mul_log_rpow_iff` — **the Bertrand series** `∑ 1/(n (log n)^p)` converges iff
  `p > 1`, by Cauchy condensation.
* `exists_tendsto_sum_mul_of_monotone` — **Abel's test**: `∑ bₙ aₙ` converges if `∑ aₙ` does and
  `bₙ` is monotone and bounded, by Dirichlet's test for `bₙ − lim b`.
* `sum_mul_eq_by_parts`, `abs_sum_mul_le_of_antitone` — **Abel's inequality**
  `|∑_{k ≤ n} a_k b_k| ≤ M b₀` for `b₀ ≥ b₁ ≥ ⋯ ≥ 0` and partial sums of `a` bounded by `M`, by
  summation by parts.
* `tsum_one_div_two_mul_sq`, `tsum_one_div_odd_sq`, `tsum_neg_one_pow_div_sq` — from Basel's
  `π²/6`: **`∑ 1/(2k + 1)² = π²/8`** and **`∑ (−1)^{n+1}/n² = π²/12`**.
* `tsum_one_div_odd_pow`, `tsum_neg_one_pow_div_pow`, `tsum_one_div_odd_pow_four`,
  `tsum_neg_one_pow_div_pow_four` — `∑ 1/(2n + 1)ᵏ = (1 − 2^{−k}) ζ(k)` and the alternating
  `∑ (−1)^{n+1}/nᵏ = (1 − 2^{1−k}) ζ(k)`, `k ≥ 2`; at `k = 4`, `π⁴/96` and `7π⁴/720`.
* `irrational_exp_one` — **`e` is irrational** (Fourier), `b!(e − ∑_{k ≤ b} 1/k!)` being an integer
  in `(0, 1)` were `e = a/b`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real ProbabilityTheory Filter Topology Set Complex
open scoped NNReal Nat ENNReal

namespace CliffordAnalysis

/-- Pólya's weights `c_k = (k + 2)^{k+1}/(k + 1)ᵏ` multiply up to `(n + 2)^{n+1}`. -/
theorem prod_carleman_weight (n : ℕ) :
    ∏ k ∈ Finset.range (n + 1), ((k + 2 : ℝ) ^ (k + 1) / (k + 1 : ℝ) ^ k) =
      (n + 2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    have : (n + 2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- **The geometric mean against Pólya's weights**: `(a₀ ⋯ aₙ)^{1/(n+1)} ≤ ∑_{k ≤ n} c_k a_k /
((n + 1)(n + 2))`, by the AM–GM inequality for the `c_k a_k`. -/
theorem geom_mean_le_carleman {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (n : ℕ) :
    (∏ k ∈ Finset.range (n + 1), a k) ^ ((n + 1 : ℝ)⁻¹) ≤
      (∑ k ∈ Finset.range (n + 1), ((k + 2 : ℝ) ^ (k + 1) / (k + 1 : ℝ) ^ k) * a k) /
        ((n + 1) * (n + 2)) := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun k : ℕ => ((k : ℝ) + 2) ^ (k + 1) / ((k : ℝ) + 1) ^ k :=
    ⟨_, rfl⟩
  rw [show (∑ k ∈ Finset.range (n + 1), ((k + 2 : ℝ) ^ (k + 1) / (k + 1 : ℝ) ^ k) * a k) =
    ∑ k ∈ Finset.range (n + 1), c k * a k by rw [hc]]
  have hc0 : ∀ k, 0 < c k := fun k => by rw [hc]; positivity
  have hca : ∀ k ∈ Finset.range (n + 1), 0 ≤ c k * a k := fun k _ =>
    mul_nonneg (hc0 k).le (ha k)
  have hprodc : ∏ k ∈ Finset.range (n + 1), c k = (n + 2 : ℝ) ^ (n + 1) := by
    rw [hc]; exact prod_carleman_weight n
  have hsplit : ∏ k ∈ Finset.range (n + 1), a k =
      (∏ k ∈ Finset.range (n + 1), c k * a k) / ∏ k ∈ Finset.range (n + 1), c k := by
    rw [Finset.prod_mul_distrib, mul_div_cancel_left₀]
    exact Finset.prod_ne_zero_iff.2 fun k _ => (hc0 k).ne'
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hsplit, Real.div_rpow (Finset.prod_nonneg hca) (Finset.prod_nonneg fun k _ => (hc0 k).le),
    hprodc]
  have hroot : ((n + 2 : ℝ) ^ (n + 1)) ^ ((n + 1 : ℝ)⁻¹) = n + 2 := by
    have := Real.pow_rpow_inv_natCast (x := (n + 2 : ℝ)) (by positivity) (n := n + 1) (by omega)
    push_cast at this
    exact this
  rw [hroot]
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.range (n + 1))
    (fun _ => ((n + 1 : ℝ)⁻¹)) (fun k => c k * a k) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp) hca
  rw [Real.finsetProd_rpow _ _ hca, ← Finset.mul_sum] at hamgm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (∏ k ∈ Finset.range (n + 1), c k * a k) ^ ((n + 1 : ℝ)⁻¹) * ((n + 1) * (n + 2)) ≤
      ((n + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), c k * a k) * ((n + 1) * (n + 2)) := by
        gcongr
    _ = (∑ k ∈ Finset.range (n + 1), c k * a k) * (n + 2) := by field_simp

/-- `∑_{k ≤ n < N} 1/((n + 1)(n + 2)) ≤ 1/(k + 1)`, telescoping. -/
theorem sum_Ico_inv_mul_succ_le (k N : ℕ) :
    ∑ n ∈ Finset.Ico k N, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 1 / ((k : ℝ) + 1) := by
  rcases le_or_gt k N with hkN | hkN
  · have h : ∀ M, k ≤ M → ∑ n ∈ Finset.Ico k M, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
        1 / ((k : ℝ) + 1) - 1 / ((M : ℝ) + 1) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hM ih =>
        rw [Finset.sum_Ico_succ_top hM, ih]
        push_cast
        field_simp
        ring
    rw [h N hkN]
    have : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- **Carleman's inequality**: `∑_{n < N} (a₀ ⋯ aₙ)^{1/(n+1)} ≤ e ∑_{k < N} a_k` for `a_k ≥ 0`
(Pólya's proof): against the weights `c_k`, AM–GM bounds the geometric means by
`∑_{k ≤ n} c_k a_k/((n + 1)(n + 2))`, and `c_k/(k + 1) = (1 + 1/(k + 1))^{k+1} ≤ e`. -/
theorem carleman {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (N : ℕ) :
    ∑ n ∈ Finset.range N, (∏ k ∈ Finset.range (n + 1), a k) ^ ((n + 1 : ℝ)⁻¹) ≤
      Real.exp 1 * ∑ k ∈ Finset.range N, a k := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun k : ℕ => ((k : ℝ) + 2) ^ (k + 1) / ((k : ℝ) + 1) ^ k :=
    ⟨_, rfl⟩
  have hc0 : ∀ k, 0 ≤ c k := fun k => by rw [hc]; positivity
  calc ∑ n ∈ Finset.range N, (∏ k ∈ Finset.range (n + 1), a k) ^ ((n + 1 : ℝ)⁻¹)
      ≤ ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
          c k * a k * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
        refine Finset.sum_le_sum fun n _ => ?_
        refine (geom_mean_le_carleman ha n).trans (le_of_eq ?_)
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hc]
        ring
    _ = ∑ k ∈ Finset.range N, c k * a k *
          ∑ n ∈ Finset.Ico k N, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        rw [Finset.sum_comm' (t' := Finset.range N) (s' := fun k => Finset.Ico k N)]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
        · intro n k
          simp only [Finset.mem_range, Finset.mem_Ico]
          omega
    _ ≤ ∑ k ∈ Finset.range N, c k * a k * (1 / ((k : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (sum_Ico_inv_mul_succ_le k N)
          (mul_nonneg (hc0 k) (ha k))
    _ ≤ ∑ k ∈ Finset.range N, Real.exp 1 * a k := by
        refine Finset.sum_le_sum fun k _ => ?_
        have he : c k * (1 / ((k : ℝ) + 1)) = (1 + (((k + 1 : ℕ) : ℝ))⁻¹) ^ (k + 1) := by
          simp only [hc]
          push_cast
          have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (1 + ((k : ℝ) + 1)⁻¹) = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
            field_simp; ring
          rw [h2, div_pow, pow_succ ((k : ℝ) + 1) k]
          field_simp
        have hle : c k * (1 / ((k : ℝ) + 1)) ≤ Real.exp 1 := by
          rw [he]; exact Real.one_add_inv_pow_le_exp
        calc c k * a k * (1 / ((k : ℝ) + 1)) = c k * (1 / ((k : ℝ) + 1)) * a k := by ring
          _ ≤ Real.exp 1 * a k := mul_le_mul_of_nonneg_right hle (ha k)
    _ = Real.exp 1 * ∑ k ∈ Finset.range N, a k := (Finset.mul_sum _ _ _).symm

/-- **Hardy's inequality** for `p = 2`: `∑_{n < N} (Aₙ/(n + 1))² ≤ 4 ∑_{n < N} aₙ²`,
`Aₙ = a₀ + ⋯ + aₙ`. With `αₙ = Aₙ/(n + 1)`, `αₙ² − 2aₙαₙ ≤ n α_{n−1}² − (n + 1) αₙ²` telescopes to
`∑ αₙ² ≤ 2 ∑ aₙαₙ`, and Cauchy–Schwarz gives the factor `4`. -/
theorem hardy_two (a : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((∑ k ∈ Finset.range (n + 1), a k) / (n + 1)) ^ 2 ≤
      4 * ∑ n ∈ Finset.range N, a n ^ 2 := by
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, α = fun n => (∑ k ∈ Finset.range (n + 1), a k) / (n + 1) :=
    ⟨_, rfl⟩
  rw [show (∑ n ∈ Finset.range N, ((∑ k ∈ Finset.range (n + 1), a k) / (n + 1)) ^ 2) =
    ∑ n ∈ Finset.range N, α n ^ 2 by rw [hα]]
  -- `a_{n+1} = (n + 2) α_{n+1} − (n + 1) αₙ`
  have hrec : ∀ n : ℕ, a (n + 1) = (n + 2) * α (n + 1) - (n + 1) * α n := fun n => by
    rw [hα]
    simp only
    rw [Finset.sum_range_succ _ (n + 1)]
    push_cast
    field_simp
    ring
  have h0 : α 0 = a 0 := by rw [hα]; simp
  -- the telescoping bound
  have htel : ∀ M,
      ∑ n ∈ Finset.range (M + 1), (α n ^ 2 - 2 * a n * α n) ≤ -((M + 1) * α M ^ 2) := fun M => by
      induction M with
      | zero => simp [h0]; nlinarith [sq_nonneg (a 0)]
      | succ M ih =>
        rw [Finset.sum_range_succ, hrec M]
        push_cast
        nlinarith [sq_nonneg (α (M + 1) - α M)]
  have hsum : ∑ n ∈ Finset.range N, α n ^ 2 ≤ 2 * ∑ n ∈ Finset.range N, a n * α n := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h := htel M
    rw [Finset.sum_sub_distrib] at h
    have h2 : ∑ x ∈ Finset.range (M + 1), 2 * a x * α x =
        2 * ∑ x ∈ Finset.range (M + 1), a x * α x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; ring
    have : 0 ≤ ((M : ℝ) + 1) * α M ^ 2 := by positivity
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a α
  have hS0 : 0 ≤ ∑ n ∈ Finset.range N, α n ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hT0 : 0 ≤ ∑ n ∈ Finset.range N, a n ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
  nlinarith

/-- **The Stolz–Cesàro theorem**: if `bₙ` increases strictly to `∞` and
`(a_{n+1} − aₙ)/(b_{n+1} − bₙ) → L`, then `aₙ/bₙ → L`. Summing `|Δa − L Δb| ≤ (ε/3) Δb` from `N`
on gives `|aₙ − a_N − L(bₙ − b_N)| ≤ (ε/3)(bₙ − b_N)`, and `bₙ → ∞` absorbs the rest. -/
theorem tendsto_div_of_tendsto_sub_div_sub {a b : ℕ → ℝ} (hb : StrictMono b)
    (hbt : Tendsto b atTop atTop) {L : ℝ}
    (h : Tendsto (fun n => (a (n + 1) - a n) / (b (n + 1) - b n)) atTop (𝓝 L)) :
    Tendsto (fun n => a n / b n) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h (ε / 3) (by positivity)
  have hΔ : ∀ n ≥ N, |a (n + 1) - a n - L * (b (n + 1) - b n)| ≤ ε / 3 * (b (n + 1) - b n) := by
    intro n hn
    have hpos : 0 < b (n + 1) - b n := sub_pos.2 (hb (Nat.lt_succ_self n))
    have h1 := (hN n hn).le
    rw [Real.dist_eq, show (a (n + 1) - a n) / (b (n + 1) - b n) - L =
      (a (n + 1) - a n - L * (b (n + 1) - b n)) / (b (n + 1) - b n) by field_simp,
      abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at h1
    exact h1
  have hsum : ∀ n ≥ N, |a n - a N - L * (b n - b N)| ≤ ε / 3 * (b n - b N) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      calc |a (n + 1) - a N - L * (b (n + 1) - b N)|
          = |(a n - a N - L * (b n - b N)) + (a (n + 1) - a n - L * (b (n + 1) - b n))| := by
            ring_nf
        _ ≤ |a n - a N - L * (b n - b N)| + |a (n + 1) - a n - L * (b (n + 1) - b n)| :=
            abs_add_le _ _
        _ ≤ ε / 3 * (b n - b N) + ε / 3 * (b (n + 1) - b n) := add_le_add ih (hΔ n hn)
        _ = ε / 3 * (b (n + 1) - b N) := by ring
  -- `bₙ` eventually dominates the constants
  obtain ⟨C, hC⟩ : ∃ C, C = |a N - L * b N| := ⟨_, rfl⟩
  have hev : ∀ᶠ n in atTop, max (2 * |b N|) (2 * C / ε) + 1 ≤ b n :=
    hbt.eventually_ge_atTop _
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  refine ⟨max M N, fun n hn => ?_⟩
  have hbn := hM n (le_of_max_le_left hn)
  have hnN : n ≥ N := le_of_max_le_right hn
  have hbpos : 0 < b n := by
    have := le_max_left (2 * |b N|) (2 * C / ε)
    have := abs_nonneg (b N)
    linarith
  have h2 : |b N| ≤ b n / 2 := by
    have := le_max_left (2 * |b N|) (2 * C / ε); linarith
  have h3 : C < ε / 2 * b n := by
    have := le_max_right (2 * |b N|) (2 * C / ε)
    have h4 : 2 * C / ε < b n := by linarith
    rw [div_lt_iff₀ hε] at h4
    linarith
  rw [Real.dist_eq, show a n / b n - L =
    ((a n - a N - L * (b n - b N)) + (a N - L * b N)) / b n by field_simp; ring,
    abs_div, abs_of_pos hbpos, div_lt_iff₀ hbpos]
  calc |(a n - a N - L * (b n - b N)) + (a N - L * b N)|
      ≤ |a n - a N - L * (b n - b N)| + C := hC ▸ abs_add_le _ _
    _ ≤ ε / 3 * (b n - b N) + C := by gcongr; exact hsum n hnN
    _ < ε * b n := by
        have : b n - b N ≤ 3 / 2 * b n := by
          have := neg_abs_le (b N); linarith
        nlinarith

/-- **Kronecker's lemma**: if `bₙ > 0` increases strictly to `∞` and the partial sums
`sₙ = ∑_{k < n} x_k/b_k` converge, then `(1/bₙ) ∑_{k < n} x_k → 0`. By summation by parts
`∑_{k < n} x_k = bₙ sₙ − ∑_{k < n} (b_{k+1} − b_k) s_{k+1}`, and the last sum over `bₙ` tends to
`lim s` by the Stolz–Cesàro theorem. -/
theorem tendsto_sum_div_of_tendsto_sum_div {x b : ℕ → ℝ} (hb : StrictMono b) (hb0 : 0 < b 0)
    (hbt : Tendsto b atTop atTop) {S : ℝ}
    (hs : Tendsto (fun n => ∑ k ∈ Finset.range n, x k / b k) atTop (𝓝 S)) :
    Tendsto (fun n => (∑ k ∈ Finset.range n, x k) / b n) atTop (𝓝 0) := by
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ → ℝ, s = fun n => ∑ k ∈ Finset.range n, x k / b k := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, T = fun n => ∑ k ∈ Finset.range n, (b (k + 1) - b k) * s (k + 1) :=
    ⟨_, rfl⟩
  have hbpos : ∀ n, 0 < b n := fun n => hb0.trans_le (hb.monotone (Nat.zero_le n))
  -- summation by parts
  have hparts : ∀ n, ∑ k ∈ Finset.range n, x k = b n * s n - T n := fun n => by
    induction n with
    | zero => simp [hsdef, hT]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [hsdef, hT, Finset.sum_range_succ]
      have := (hbpos n).ne'
      field_simp
      ring
  -- `T n / b n → S`
  have hTlim : Tendsto (fun n => T n / b n) atTop (𝓝 S) := by
    refine tendsto_div_of_tendsto_sub_div_sub hb hbt ?_
    have : (fun n => (T (n + 1) - T n) / (b (n + 1) - b n)) = fun n => s (n + 1) := by
      funext n
      have hpos : b (n + 1) - b n ≠ 0 := (sub_pos.2 (hb (Nat.lt_succ_self n))).ne'
      simp only [hT, Finset.sum_range_succ, add_sub_cancel_left]
      field_simp
    rw [this]
    rw [hsdef]
    exact hs.comp (tendsto_add_atTop_nat 1)
  have hlim := (hsdef ▸ hs).sub hTlim
  rw [sub_self] at hlim
  refine hlim.congr fun n => ?_
  rw [hparts, sub_div, mul_div_cancel_left₀ _ (hbpos n).ne']

/-- `1 − xⁿ ≤ n (1 − x)` for `0 ≤ x ≤ 1`. -/
theorem one_sub_pow_le_mul_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - x ^ n ≤ n * (1 - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : x ^ n * (1 - x) ≤ 1 - x := by
      have := pow_le_one₀ hx0 hx1 (n := n)
      nlinarith
    rw [pow_succ]; push_cast; nlinarith

/-- **Tauber's theorem**: if `n aₙ → 0` and `∑ aₙ xⁿ → s` as `x → 1⁻`, then `∑ aₙ = s`. At
`x = 1 − 1/(N + 1)`, `|∑_{n < N} aₙ − ∑ aₙ xⁿ|` is at most `(1/(N + 1)) ∑_{n < N} n|aₙ|`, a Cesàro
mean tending to `0`, plus `∑_{n ≥ N} |aₙ| xⁿ ≤ (sup_{n ≥ N} n|aₙ|)(N + 1)/N`. -/
theorem tendsto_sum_of_tendsto_tsum_mul_pow {a : ℕ → ℝ} {s : ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * a n) atTop (𝓝 0))
    (hf : Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[<] 1) (𝓝 s)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop (𝓝 s) := by
  -- `a` is bounded
  obtain ⟨B, hB⟩ : ∃ B, ∀ n, |a n| ≤ B := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ ha).subset_closedBall 0
    refine ⟨max C |a 0|, fun n => ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact le_max_right _ _
    · have h := hC ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
        Nat.abs_cast] at h
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : |a n| ≤ (n : ℝ) * |a n| := le_mul_of_one_le_left (abs_nonneg _) hn1
      exact (this.trans h).trans (le_max_left _ _)
  have hsum : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable fun n => a n * x ^ n := fun x hx0 hx1 =>
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hx0 hx1).mul_left B) fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 n)]
      exact mul_le_mul_of_nonneg_right (hB n) (pow_nonneg hx0 n)
  -- the points `x_N = 1 − 1/(N + 1)`
  obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℝ, x = fun N : ℕ => 1 - 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  have hx0 : ∀ N, 0 ≤ x N := fun N => by
    rw [hxdef]; simp only
    rw [sub_nonneg, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hx1 : ∀ N, x N < 1 := fun N => by
    rw [hxdef]; simp only; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
  have hxlim : Tendsto x atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hx1⟩
    rw [hxdef]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub (1 : ℝ)
    simpa using this
  have hfx := hf.comp hxlim
  -- the difference tends to `0`
  have hD : Tendsto (fun N => ∑ n ∈ Finset.range N, a n - ∑' n, a n * x N ^ n) atTop (𝓝 0) := by
    have hces := (ha.abs.cesaro)
    rw [abs_zero] at hces
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 ha (ε / 4) (by positivity)
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hces (ε / 2) (by positivity)
    refine ⟨max (max N1 N2) 1, fun N hN => ?_⟩
    have hNN1 : N1 ≤ N := by omega
    have hNN2 : N2 ≤ N := by omega
    have hN1' : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1'
    rw [Real.dist_eq, sub_zero]
    rw [← (hsum (x N) (hx0 N) (hx1 N)).sum_add_tsum_nat_add N]
    have hsplit : ∑ n ∈ Finset.range N, a n -
        (∑ n ∈ Finset.range N, a n * x N ^ n + ∑' k, a (k + N) * x N ^ (k + N)) =
        ∑ n ∈ Finset.range N, a n * (1 - x N ^ n) - ∑' k, a (k + N) * x N ^ (k + N) := by
      have : ∑ n ∈ Finset.range N, a n * (1 - x N ^ n) =
          ∑ n ∈ Finset.range N, a n - ∑ n ∈ Finset.range N, a n * x N ^ n := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun n _ => by ring
      rw [this]; ring
    rw [hsplit]
    have hxN : 1 - x N = 1 / ((N : ℝ) + 1) := by rw [hxdef]; ring
    -- the head
    have h1 : |∑ n ∈ Finset.range N, a n * (1 - x N ^ n)| < ε / 2 := by
      have hc := hN2 N hNN2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hc
      calc |∑ n ∈ Finset.range N, a n * (1 - x N ^ n)|
          ≤ ∑ n ∈ Finset.range N, |a n * (1 - x N ^ n)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range N, |(n : ℝ) * a n| * (1 - x N) := by
            refine Finset.sum_le_sum fun n _ => ?_
            have hb := one_sub_pow_le_mul_one_sub (hx0 N) (hx1 N).le n
            have h0 : 0 ≤ 1 - x N ^ n := sub_nonneg.2 (pow_le_one₀ (hx0 N) (hx1 N).le)
            rw [abs_mul, abs_of_nonneg h0, abs_mul, Nat.abs_cast]
            calc |a n| * (1 - x N ^ n) ≤ |a n| * (n * (1 - x N)) :=
                  mul_le_mul_of_nonneg_left hb (abs_nonneg _)
              _ = n * |a n| * (1 - x N) := by ring
        _ = (1 / ((N : ℝ) + 1)) * ∑ n ∈ Finset.range N, |(n : ℝ) * a n| := by
            rw [← Finset.sum_mul, hxN, mul_comm]
        _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |(n : ℝ) * a n| := by
            have hs0 : 0 ≤ ∑ n ∈ Finset.range N, |(n : ℝ) * a n| :=
              Finset.sum_nonneg fun n _ => abs_nonneg _
            have : 1 / ((N : ℝ) + 1) ≤ (N : ℝ)⁻¹ := by
              rw [one_div]; exact inv_anti₀ hNpos (by linarith)
            exact mul_le_mul_of_nonneg_right this hs0
        _ < ε / 2 := hc
    -- the tail
    have h2 : |∑' k, a (k + N) * x N ^ (k + N)| ≤ ε / 2 := by
      have hg : HasSum (fun k : ℕ => ε / 4 / N * x N ^ N * x N ^ k)
          (ε / 4 / N * x N ^ N * (1 - x N)⁻¹) :=
        (hasSum_geometric_of_lt_one (hx0 N) (hx1 N)).mul_left _
      have hb := tsum_of_norm_bounded (f := fun k => a (k + N) * x N ^ (k + N)) hg
        fun k => by
        have hk := hN1 (k + N) (by omega)
        rw [Real.dist_eq, sub_zero, abs_mul] at hk
        push_cast at hk
        have hkN : (0 : ℝ) < (k : ℝ) + N := by positivity
        rw [abs_of_pos hkN] at hk
        have hak : |a (k + N)| ≤ ε / 4 / N := by
          rw [le_div_iff₀ hNpos]
          have : |a (k + N)| * N ≤ |a (k + N)| * ((k : ℝ) + N) :=
            mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
              (abs_nonneg _)
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (hx0 N) _)]
        calc |a (k + N)| * x N ^ (k + N) ≤ ε / 4 / N * x N ^ (k + N) :=
              mul_le_mul_of_nonneg_right hak (pow_nonneg (hx0 N) _)
          _ = ε / 4 / N * x N ^ N * x N ^ k := by rw [pow_add]; ring
      rw [Real.norm_eq_abs] at hb
      refine hb.trans ?_
      rw [hxN, one_div, inv_inv]
      have hxp : x N ^ N ≤ 1 := pow_le_one₀ (hx0 N) (hx1 N).le
      calc ε / 4 / N * x N ^ N * ((N : ℝ) + 1) ≤ ε / 4 / N * 1 * ((N : ℝ) + 1) := by
            gcongr
        _ ≤ ε / 2 := by
            rw [mul_one, div_mul_eq_mul_div, div_le_iff₀ hNpos]
            have : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
            nlinarith
    calc |∑ n ∈ Finset.range N, a n * (1 - x N ^ n) - ∑' k, a (k + N) * x N ^ (k + N)|
        ≤ |∑ n ∈ Finset.range N, a n * (1 - x N ^ n)| + |∑' k, a (k + N) * x N ^ (k + N)| :=
          abs_sub _ _
      _ < ε := by linarith
  have := hD.add hfx
  rw [zero_add] at this
  refine this.congr fun N => ?_
  simp

/-- **Mertens' theorem on Cauchy products**: if `∑ |aₙ|` converges and `∑ bₙ = B`, then the Cauchy
product `cₙ = ∑_{k ≤ n} a_k b_{n−k}` has `∑ cₙ = (∑ aₙ) B`. The partial sums are
`∑_{k < N} a_k B_{N−k}`, and `∑_{k < N} a_k (B_{N−k} − B) → 0`: the first `K` terms by
`B_m → B`, the rest by the tail of `∑ |a_k|`. -/
theorem tendsto_sum_cauchy_product {a b : ℕ → ℝ} {B : ℝ} (ha : Summable fun n => |a n|)
    (hb : Tendsto (fun N => ∑ n ∈ Finset.range N, b n) atTop (𝓝 B)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) atTop
      (𝓝 ((∑' n, a n) * B)) := by
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℕ → ℝ, Bs = fun m => ∑ j ∈ Finset.range m, b j := ⟨_, rfl⟩
  have hC : ∀ N, ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), a k * b (n - k) =
      ∑ k ∈ Finset.range N, a k * Bs (N - k) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k => a k * Bs (N + 1 - k)),
        Finset.sum_range_succ (fun k => a k * b (N - k))]
      have h1 : ∀ k ∈ Finset.range N, a k * Bs (N + 1 - k) = a k * Bs (N - k) + a k * b (N - k) :=
        fun k hk => by
          simp only [Finset.mem_range] at hk
          rw [hBs, show N + 1 - k = (N - k) + 1 by omega]
          simp only [Finset.sum_range_succ]
          ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Nat.sub_self, Nat.add_sub_cancel_left]
      simp [hBs]
      ring
  have hA : Tendsto (fun N => ∑ k ∈ Finset.range N, a k) atTop (𝓝 (∑' n, a n)) :=
    (Summable.of_abs ha).hasSum.tendsto_sum_nat
  -- the error term
  have hE : Tendsto (fun N => ∑ k ∈ Finset.range N, a k * (Bs (N - k) - B)) atTop (𝓝 0) := by
    have hβ : Tendsto (fun m => Bs m - B) atTop (𝓝 0) := by
      have := hb.sub_const B; rw [sub_self] at this; rw [hBs]; exact this
    obtain ⟨M, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ m, |Bs m - B| ≤ M := by
      obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hβ).subset_closedBall 0
      refine ⟨max C 0, le_max_right _ _, fun m => ?_⟩
      have h := hC ⟨m, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    obtain ⟨S, hS⟩ : ∃ S, S = ∑' n, |a n| := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := hS ▸ tsum_nonneg fun n => abs_nonneg _
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail := tendsto_sum_nat_add fun n => |a n|
    have hM1 : (0 : ℝ) < 2 * (M + 1) := by linarith [hM.1]
    have hS1 : (0 : ℝ) < 2 * (S + 1) := by linarith
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 htail (ε / (2 * (M + 1))) (div_pos hε hM1)
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hβ (ε / (2 * (S + 1))) (div_pos hε hS1)
    refine ⟨K + N0, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, ← Finset.sum_range_add_sum_Ico _ (by omega : K ≤ N)]
    have h1 : |∑ k ∈ Finset.range K, a k * (Bs (N - k) - B)| ≤ S * (ε / (2 * (S + 1))) := by
      calc |∑ k ∈ Finset.range K, a k * (Bs (N - k) - B)|
          ≤ ∑ k ∈ Finset.range K, |a k| * (ε / (2 * (S + 1))) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
            simp only [Finset.mem_range] at hk
            have := hN0 (N - k) (by omega)
            rw [Real.dist_eq, sub_zero] at this
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left this.le (abs_nonneg _)
        _ = (∑ k ∈ Finset.range K, |a k|) * (ε / (2 * (S + 1))) := (Finset.sum_mul _ _ _).symm
        _ ≤ S * (ε / (2 * (S + 1))) := by
            gcongr
            exact hS ▸ ha.sum_le_tsum _ fun k _ => abs_nonneg _
    have h2 : |∑ k ∈ Finset.Ico K N, a k * (Bs (N - k) - B)| ≤ M * (ε / (2 * (M + 1))) := by
      have hK' := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n => abs_nonneg _)] at hK'
      calc |∑ k ∈ Finset.Ico K N, a k * (Bs (N - k) - B)|
          ≤ ∑ k ∈ Finset.Ico K N, |a k| * M := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hM.2 _) (abs_nonneg _)
        _ = M * ∑ i ∈ Finset.range (N - K), |a (K + i)| := by
            rw [← Finset.sum_mul, Finset.sum_Ico_eq_sum_range, mul_comm]
        _ ≤ M * ∑' i, |a (i + K)| := by
            refine mul_le_mul_of_nonneg_left ?_ hM.1
            have hs : Summable fun i => |a (i + K)| := (summable_nat_add_iff K).2 ha
            calc ∑ i ∈ Finset.range (N - K), |a (K + i)| =
                ∑ i ∈ Finset.range (N - K), |a (i + K)| := by simp only [add_comm]
              _ ≤ _ := hs.sum_le_tsum _ fun i _ => abs_nonneg _
        _ ≤ M * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hK'.le hM.1
    have h3 : S * (ε / (2 * (S + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ hS1 (by norm_num)]; nlinarith
    have h4 : M * (ε / (2 * (M + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ hM1 (by norm_num)]; nlinarith [hM.1]
    calc |∑ k ∈ Finset.range K, a k * (Bs (N - k) - B) +
          ∑ k ∈ Finset.Ico K N, a k * (Bs (N - k) - B)|
        ≤ |∑ k ∈ Finset.range K, a k * (Bs (N - k) - B)| +
          |∑ k ∈ Finset.Ico K N, a k * (Bs (N - k) - B)| := abs_add_le _ _
      _ < ε := by linarith
  have := hE.add (hA.mul_const B)
  rw [zero_add] at this
  refine this.congr fun N => ?_
  rw [hC, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **Raabe's test**: a positive series `∑ aₙ` converges if `n (aₙ/a_{n+1} − 1) ≥ r` eventually,
for some `r > 1`: then `n aₙ − (n + 1) a_{n+1} ≥ (r − 1) a_{n+1}`, which telescopes to a bound on
the partial sums. -/
theorem summable_of_raabe {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) {r : ℝ} (hr : 1 < r)
    (h : ∀ᶠ n in atTop, r ≤ n * (a n / a (n + 1) - 1)) : Summable a := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hstep : ∀ n ≥ N, (r - 1) * a (n + 1) ≤ n * a n - (n + 1) * a (n + 1) := fun n hn => by
    have h1 := hN n hn
    have hpos := ha (n + 1)
    rw [mul_sub, mul_one, mul_div_assoc', le_sub_iff_add_le, le_div_iff₀ hpos] at h1
    nlinarith
  have htel : ∀ m, (r - 1) * ∑ i ∈ Finset.range m, a (i + N + 1) ≤
      N * a N - (N + m) * a (N + m) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have := hstep (N + m) (by omega)
      push_cast at this ⊢
      rw [show m + N + 1 = N + m + 1 by ring, show N + (m + 1) = N + m + 1 by ring]
      nlinarith
  have hbound : ∀ m, ∑ i ∈ Finset.range m, a (i + (N + 1)) ≤ N * a N / (r - 1) := fun m => by
    rw [le_div_iff₀ (by linarith)]
    have h1 := htel m
    have h2 : 0 ≤ ((N : ℝ) + m) * a (N + m) := mul_nonneg (by positivity) (ha _).le
    have h3 : ∑ i ∈ Finset.range m, a (i + (N + 1)) = ∑ i ∈ Finset.range m, a (i + N + 1) :=
      Finset.sum_congr rfl fun i _ => by rw [add_assoc]
    rw [h3]
    nlinarith
  have hs : Summable fun i => a (i + (N + 1)) :=
    summable_of_sum_range_le (fun i => (ha _).le) hbound
  exact (summable_nat_add_iff (N + 1)).1 hs

/-- `1/(n (log n)^p)` decreases from `n = 2` on, `p ≥ 0`. -/
theorem one_div_mul_log_rpow_antitone {p : ℝ} (hp : 0 ≤ p) :
    ∀ᶠ k : ℕ in atTop, 1 / (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) ^ p) ≤
      1 / ((k : ℝ) * Real.log (k : ℝ) ^ p) := by
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 0 < Real.log k := Real.log_pos (by linarith)
  push_cast
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : Real.log k ≤ Real.log (k + 1) := Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log k ^ p ≤ Real.log (k + 1) ^ p := Real.rpow_le_rpow hlog.le h1 hp
  have h3 : 0 ≤ Real.log k ^ p := Real.rpow_nonneg hlog.le p
  nlinarith

/-- The condensed terms: `2ᵏ · 1/(2ᵏ (log 2ᵏ)^p) = (log 2)^{−p} (kᵖ)⁻¹`, `p ≠ 0`. -/
theorem condensed_one_div_mul_log_rpow {p : ℝ} (hp : p ≠ 0) (k : ℕ) :
    (2 : ℝ) ^ k * (1 / (((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) ^ p)) =
      (Real.log 2 ^ p)⁻¹ * ((k : ℝ) ^ p)⁻¹ := by
  push_cast
  rw [Real.log_pow, Real.mul_rpow (Nat.cast_nonneg k) (Real.log_nonneg one_le_two)]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.zero_rpow hp]
  · have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have hl : 0 < Real.log 2 ^ p := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) p
    have hkp : 0 < (k : ℝ) ^ p := Real.rpow_pos_of_pos (by exact_mod_cast hk) p
    field_simp

/-- **The Bertrand series**: `∑ 1/(n (log n)^p)` converges iff `p > 1`, by Cauchy condensation,
the condensed series being `(log 2)^{−p} ∑ k^{−p}`; for `p ≤ 1` it dominates `∑ 1/(n log n)`. -/
theorem summable_one_div_mul_log_rpow_iff {p : ℝ} :
    Summable (fun n : ℕ => 1 / ((n : ℝ) * Real.log n ^ p)) ↔ 1 < p := by
  have hnn : ∀ q : ℝ, 0 ≤ᶠ[atTop] fun n : ℕ => 1 / ((n : ℝ) * Real.log n ^ q) := fun q => by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg this q))
  -- the case `p = 1` diverges
  have hone : ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) * Real.log n ^ (1 : ℝ))) := by
    rw [← summable_condensed_iff_of_eventually_nonneg (hnn 1)
      (one_div_mul_log_rpow_antitone zero_le_one)]
    simp_rw [condensed_one_div_mul_log_rpow one_ne_zero, Real.rpow_one]
    rw [summable_mul_left_iff (inv_ne_zero (Real.log_pos one_lt_two).ne')]
    exact Real.not_summable_natCast_inv
  constructor
  · intro hs
    by_contra hp
    rw [not_lt] at hp
    apply hone
    refine (summable_nat_add_iff 3).1 ?_
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) ((summable_nat_add_iff 3).2 hs)
    · have : (1 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 3)
      exact div_nonneg zero_le_one (mul_nonneg (by positivity)
        (Real.rpow_nonneg (Real.log_nonneg this) _))
    · have h3 : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
      have hl1 : 1 ≤ Real.log ((n + 3 : ℕ) : ℝ) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        exact (Real.exp_one_lt_three.le).trans h3
      apply one_div_le_one_div_of_le
      · exact mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl1 hp) (by linarith)
  · intro hp
    rw [← summable_condensed_iff_of_eventually_nonneg (hnn p)
      (one_div_mul_log_rpow_antitone (by linarith))]
    simp_rw [condensed_one_div_mul_log_rpow (by linarith : p ≠ 0)]
    exact (Real.summable_nat_rpow_inv.2 hp).mul_left _

/-- **Abel's test**: if `∑ aₙ` converges and `bₙ` is monotone and bounded, then `∑ bₙ aₙ`
converges: `bₙ → β`, `∑ (bₙ − β) aₙ` converges by Dirichlet's test, and `∑ β aₙ` does. -/
theorem exists_tendsto_sum_mul_of_monotone {a b : ℕ → ℝ} {A : ℝ}
    (ha : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop (𝓝 A)) (hb : Monotone b)
    (hbb : BddAbove (Set.range b)) :
    ∃ L, Tendsto (fun n => ∑ i ∈ Finset.range n, b i * a i) atTop (𝓝 L) := by
  obtain ⟨β, hβ⟩ : ∃ β, Tendsto b atTop (𝓝 β) := ⟨_, tendsto_atTop_ciSup hb hbb⟩
  -- the partial sums of `a` are bounded
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, ‖∑ i ∈ Finset.range n, a i‖ ≤ C := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ ha).subset_closedBall 0
    exact ⟨C, fun n => by simpa using hC ⟨n, rfl⟩⟩
  have hmono : Monotone fun n => b n - β := fun m n h => sub_le_sub_right (hb h) β
  have hzero : Tendsto (fun n => b n - β) atTop (𝓝 0) := by
    have := hβ.sub_const β; rwa [sub_self] at this
  have hcs := hmono.cauchySeq_series_mul_of_tendsto_zero_of_bounded hzero hC
  obtain ⟨L₁, hL₁⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨L₁ + β * A, (hL₁.add (ha.const_mul β)).congr fun n => ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Kummer's test**: a positive series `∑ aₙ` converges if, for some positive `cₙ` and `δ > 0`,
`cₙ aₙ/a_{n+1} − c_{n+1} ≥ δ` eventually: `cₙ aₙ − c_{n+1} a_{n+1} ≥ δ a_{n+1}` telescopes to
`δ ∑_{N < n ≤ M} aₙ ≤ c_N a_N`. Raabe's test is `cₙ = n`. -/
theorem summable_of_kummer {a c : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hc : ∀ n, 0 < c n) {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ᶠ n in atTop, δ ≤ c n * (a n / a (n + 1)) - c (n + 1)) : Summable a := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hstep : ∀ n ≥ N, δ * a (n + 1) ≤ c n * a n - c (n + 1) * a (n + 1) := fun n hn => by
    have h1 := hN n hn
    have hpos := ha (n + 1)
    rw [mul_div_assoc', le_sub_iff_add_le, le_div_iff₀ hpos] at h1
    nlinarith
  have htel : ∀ m, δ * ∑ i ∈ Finset.range m, a (i + (N + 1)) ≤
      c N * a N - c (N + m) * a (N + m) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have := hstep (N + m) (by omega)
      rw [show m + (N + 1) = N + m + 1 by ring, show N + (m + 1) = N + m + 1 by ring]
      nlinarith
  have hbound : ∀ m, ∑ i ∈ Finset.range m, a (i + (N + 1)) ≤ c N * a N / δ := fun m => by
    rw [le_div_iff₀ hδ]
    have h1 := htel m
    have h2 : 0 ≤ c (N + m) * a (N + m) := (mul_pos (hc _) (ha _)).le
    nlinarith
  exact (summable_nat_add_iff (N + 1)).1
    (summable_of_sum_range_le (fun i => (ha _).le) hbound)

/-- **The Silverman–Toeplitz theorem**, triangular form: if every column `c_{n,k} → 0`, the row
sums `∑_{k ≤ n} c_{n,k} → 1` and `∑_{k ≤ n} |c_{n,k}| ≤ M`, then `x_k → L` implies
`∑_{k ≤ n} c_{n,k} x_k → L`. The first `K` terms of `∑ c_{n,k}(x_k − L)` vanish in the limit and
the rest are at most `M sup_{k ≥ K} |x_k − L|`. -/
theorem tendsto_sum_mul_of_regular {c : ℕ → ℕ → ℝ} {M : ℝ}
    (hcol : ∀ k, Tendsto (fun n => c n k) atTop (𝓝 0))
    (hrow : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), c n k) atTop (𝓝 1))
    (hbd : ∀ n, ∑ k ∈ Finset.range (n + 1), |c n k| ≤ M) {x : ℕ → ℝ} {L : ℝ}
    (hx : Tendsto x atTop (𝓝 L)) :
    Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), c n k * x k) atTop (𝓝 L) := by
  have hM : 0 ≤ M := (Finset.sum_nonneg fun k _ => abs_nonneg _).trans (hbd 0)
  have hE : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), c n k * (x k - L)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hM1 : (0 : ℝ) < 2 * (M + 1) := by linarith
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hx (ε / (2 * (M + 1))) (div_pos hε hM1)
    have hfin : Tendsto (fun n => ∑ k ∈ Finset.range K, c n k * (x k - L)) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range K) fun k _ => (hcol k).mul_const (x k - L)
      simpa using this
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 hfin (ε / 2) (by positivity)
    refine ⟨max N1 K, fun n hn => ?_⟩
    have hKn : K ≤ n + 1 := by omega
    rw [Real.dist_eq, sub_zero, ← Finset.sum_range_add_sum_Ico _ hKn]
    have h1 := hN1 n (by omega)
    rw [Real.dist_eq, sub_zero] at h1
    have h2 : |∑ k ∈ Finset.Ico K (n + 1), c n k * (x k - L)| ≤ M * (ε / (2 * (M + 1))) := by
      calc |∑ k ∈ Finset.Ico K (n + 1), c n k * (x k - L)|
          ≤ ∑ k ∈ Finset.Ico K (n + 1), |c n k| * (ε / (2 * (M + 1))) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
            simp only [Finset.mem_Ico] at hk
            have := hK k hk.1
            rw [Real.dist_eq] at this
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left this.le (abs_nonneg _)
        _ = (∑ k ∈ Finset.Ico K (n + 1), |c n k|) * (ε / (2 * (M + 1))) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ M * (ε / (2 * (M + 1))) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_pos hε hM1).le
            refine le_trans ?_ (hbd n)
            rw [← Finset.sum_range_add_sum_Ico _ hKn]
            exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => abs_nonneg _)
    have h3 : M * (ε / (2 * (M + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ hM1 (by norm_num)]; nlinarith
    calc |∑ k ∈ Finset.range K, c n k * (x k - L) +
          ∑ k ∈ Finset.Ico K (n + 1), c n k * (x k - L)|
        ≤ |∑ k ∈ Finset.range K, c n k * (x k - L)| +
          |∑ k ∈ Finset.Ico K (n + 1), c n k * (x k - L)| := abs_add_le _ _
      _ < ε := by linarith
  have := hE.add (hrow.mul_const L)
  rw [zero_add, one_mul] at this
  refine this.congr fun n => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Schur's inequality for `x ≥ y ≥ z ≥ 0`. -/
theorem schur_of_le {x y z : ℝ} (t : ℕ) (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    0 ≤ x ^ t * (x - y) * (x - z) + y ^ t * (y - x) * (y - z) + z ^ t * (z - x) * (z - y) := by
  have hy : 0 ≤ y := hz.trans hzy
  have hxy : y ^ t ≤ x ^ t := pow_le_pow_left₀ hy hyx t
  have h1 : 0 ≤ (x - y) * (x ^ t * (x - z) - y ^ t * (y - z)) := by
    apply mul_nonneg (by linarith)
    have : y ^ t * (y - z) ≤ x ^ t * (y - z) := mul_le_mul_of_nonneg_right hxy (by linarith)
    have : x ^ t * (y - z) ≤ x ^ t * (x - z) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (hy.trans hyx) t)
    linarith
  have h2 : 0 ≤ z ^ t * (z - x) * (z - y) := by
    rw [mul_assoc]
    exact mul_nonneg (pow_nonneg hz t) (by nlinarith)
  nlinarith

/-- **Schur's inequality** `xᵗ(x − y)(x − z) + yᵗ(y − x)(y − z) + zᵗ(z − x)(z − y) ≥ 0` for
`x, y, z ≥ 0`: with `x ≥ y ≥ z`, the first two terms are `(x − y)(xᵗ(x − z) − yᵗ(y − z)) ≥ 0`. -/
theorem schur {x y z : ℝ} (t : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ x ^ t * (x - y) * (x - z) + y ^ t * (y - x) * (y - z) + z ^ t * (z - x) * (z - y) := by
  rcases le_total y x with hxy | hxy <;> rcases le_total z y with hyz | hyz <;>
    rcases le_total z x with hxz | hxz
  all_goals first
    | (have := schur_of_le t hz hyz hxy; linarith)
    | (have := schur_of_le t hy (show y ≤ z by linarith) hxz; linarith)
    | (have := schur_of_le t hz hxz (show x ≤ y by linarith); linarith)
    | (have := schur_of_le t hx (show x ≤ z by linarith) (show z ≤ y by linarith); linarith)
    | (have := schur_of_le t hy hxy (show x ≤ z by linarith); linarith)
    | (have := schur_of_le t hx (show x ≤ y by linarith) hyz; linarith)

/-- Summation by parts: `∑_{k ≤ n} a_k b_k = Aₙ bₙ + ∑_{k < n} A_k (b_k − b_{k+1})`,
`A_k = a₀ + ⋯ + a_k`. -/
theorem sum_mul_eq_by_parts (a b : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), a k * b k =
      (∑ j ∈ Finset.range (n + 1), a j) * b n +
        ∑ k ∈ Finset.range n, (∑ j ∈ Finset.range (k + 1), a j) * (b k - b (k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun k => a k * b k), ih,
      Finset.sum_range_succ (fun k => _ * (_ - _)), Finset.sum_range_succ (fun j => a j) (n + 1)]
    ring

/-- **Abel's inequality**: for `b₀ ≥ b₁ ≥ ⋯ ≥ 0` and partial sums `|a₀ + ⋯ + a_m| ≤ M`,
`|∑_{k ≤ n} a_k b_k| ≤ M b₀`, by summation by parts. -/
theorem abs_sum_mul_le_of_antitone {a b : ℕ → ℝ} (hb : Antitone b) (hb0 : ∀ k, 0 ≤ b k) {M : ℝ}
    (hM : ∀ m, |∑ j ∈ Finset.range (m + 1), a j| ≤ M) (n : ℕ) :
    |∑ k ∈ Finset.range (n + 1), a k * b k| ≤ M * b 0 := by
  rw [sum_mul_eq_by_parts]
  have h1 : |(∑ j ∈ Finset.range (n + 1), a j) * b n| ≤ M * b n := by
    rw [abs_mul, abs_of_nonneg (hb0 n)]
    exact mul_le_mul_of_nonneg_right (hM n) (hb0 n)
  have h2 : |∑ k ∈ Finset.range n, (∑ j ∈ Finset.range (k + 1), a j) * (b k - b (k + 1))| ≤
      ∑ k ∈ Finset.range n, M * (b k - b (k + 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hd : 0 ≤ b k - b (k + 1) := sub_nonneg.2 (hb (Nat.le_succ k))
    rw [abs_mul, abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_right (hM k) hd
  have h3 : ∑ k ∈ Finset.range n, M * (b k - b (k + 1)) = M * (b 0 - b n) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub']
  linarith [abs_add_le ((∑ j ∈ Finset.range (n + 1), a j) * b n)
    (∑ k ∈ Finset.range n, (∑ j ∈ Finset.range (k + 1), a j) * (b k - b (k + 1)))]

/-- The Abel transform of a power series: if `∑ vₙ xⁿ = V`, then
`∑ (vₙ − v_{n−1}) xⁿ = (1 − x) V`, `v_{−1} = 0`. -/
theorem hasSum_sub_prev_mul_pow {v : ℕ → ℝ} {x V : ℝ} (h : HasSum (fun n => v n * x ^ n) V) :
    HasSum (fun n => (v n - if n = 0 then 0 else v (n - 1)) * x ^ n) ((1 - x) * V) := by
  have hshift : HasSum (fun n => (if n = 0 then 0 else v (n - 1)) * x ^ n) (x * V) := by
    rw [← hasSum_nat_add_iff' 1]
    convert h.mul_left x using 1
    · funext n; simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]; ring
    · simp
  have := h.sub hshift
  rw [show V - x * V = (1 - x) * V by ring] at this
  refine this.congr_fun fun n => ?_
  ring

/-- **Frobenius' theorem**: a Cesàro summable series is Abel summable to the same sum. If the means
`(S₀ + ⋯ + Sₙ)/(n + 1)` of the partial sums tend to `s`, then `∑ aₙ xⁿ → s` as `x → 1⁻`: two Abel
transforms give `∑ aₙ xⁿ = (1 − x)² ∑ Tₙ xⁿ`, `Tₙ = S₀ + ⋯ + Sₙ`, and the weights
`(1 − x)² (n + 1) xⁿ` add up to `1`. -/
theorem tendsto_tsum_mul_pow_of_cesaro {a : ℕ → ℝ} {s : ℝ}
    (h : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1), a j) /
      ((n : ℝ) + 1)) atTop (𝓝 s)) :
    Tendsto (fun x : ℝ => ∑' n, a n * x ^ n) (𝓝[<] 1) (𝓝 s) := by
  obtain ⟨S, hSd⟩ : ∃ S : ℕ → ℝ, S = fun n => ∑ j ∈ Finset.range (n + 1), a j := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ T : ℕ → ℝ, T = fun n => ∑ k ∈ Finset.range (n + 1), S k := ⟨_, rfl⟩
  have h' : Tendsto (fun n : ℕ => T n / ((n : ℝ) + 1)) atTop (𝓝 s) := by
    refine h.congr fun n => ?_; rw [hTd, hSd]
  have hS : ∀ n, S n - (if n = 0 then 0 else S (n - 1)) = a n := fun n => by
    rcases n with _ | n
    · simp [hSd]
    · simp [hSd, Finset.sum_range_succ _ (n + 1)]
  have hT : ∀ n, T n - (if n = 0 then 0 else T (n - 1)) = S n := fun n => by
    rcases n with _ | n
    · simp [hTd]
    · simp [hTd, Finset.sum_range_succ _ (n + 1)]
  -- `|Tₙ| ≤ C (n + 1)`
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, |T n| ≤ C * ((n : ℝ) + 1) := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ h').subset_closedBall 0
    refine ⟨C, fun n => ?_⟩
    have := hC ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < n + 1), div_le_iff₀ (by positivity)] at this
    exact this
  -- the weights `(n + 1) xⁿ`
  have hw : ∀ x : ℝ, 0 ≤ x → x < 1 → HasSum (fun n : ℕ => ((n : ℝ) + 1) * x ^ n) ((1 - x) ^ 2)⁻¹ :=
    fun x hx0 hx1 => by
      have hn : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
      have := (hasSum_coe_mul_geometric_of_norm_lt_one hn).add (hasSum_geometric_of_lt_one hx0 hx1)
      convert this using 1
      · funext n; ring
      · have : (1 - x) ≠ 0 := by linarith
        field_simp; ring
  have hTsum : ∀ x : ℝ, 0 ≤ x → x < 1 → Summable fun n => T n * x ^ n := fun x hx0 hx1 =>
    Summable.of_norm_bounded ((hw x hx0 hx1).summable.mul_left C) fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 n)]
      calc |T n| * x ^ n ≤ C * ((n : ℝ) + 1) * x ^ n :=
            mul_le_mul_of_nonneg_right (hC n) (pow_nonneg hx0 n)
        _ = C * (((n : ℝ) + 1) * x ^ n) := by ring
  -- `∑ aₙ xⁿ = (1 − x)² ∑ Tₙ xⁿ`
  have hident : ∀ x : ℝ, 0 ≤ x → x < 1 →
      ∑' n, a n * x ^ n = (1 - x) ^ 2 * ∑' n, T n * x ^ n := fun x hx0 hx1 => by
    have h1 := hasSum_sub_prev_mul_pow (hTsum x hx0 hx1).hasSum
    simp only [hT] at h1
    have h2 := hasSum_sub_prev_mul_pow h1
    simp only [hS] at h2
    rw [h2.tsum_eq]; ring
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h' (ε / 2) (by positivity)
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ n ∈ Finset.range N, |T n - s * ((n : ℝ) + 1)| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ Finset.sum_nonneg fun n _ => abs_nonneg _
  refine ⟨min 1 (ε / (2 * (K + 1))), lt_min one_pos (by positivity), fun x hx hdist => ?_⟩
  simp only [Set.mem_Iio] at hx
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)] at hdist
  have hx0 : 0 ≤ x := by linarith [min_le_left 1 (ε / (2 * (K + 1)))]
  have hδ : 1 - x < ε / (2 * (K + 1)) := lt_of_lt_of_le hdist (min_le_right _ _)
  have hx1' : 0 < 1 - x := by linarith
  -- `f(x) − s = (1 − x)² ∑ (Tₙ − s(n + 1)) xⁿ`
  have hdiff : ∑' n, a n * x ^ n - s =
      (1 - x) ^ 2 * ∑' n, (T n - s * ((n : ℝ) + 1)) * x ^ n := by
    have hd : HasSum (fun n => (T n - s * ((n : ℝ) + 1)) * x ^ n)
        (∑' n, T n * x ^ n - s * ((1 - x) ^ 2)⁻¹) := by
      have := (hTsum x hx0 hx).hasSum.sub ((hw x hx0 hx).mul_left s)
      refine this.congr_fun fun n => ?_; ring
    rw [hd.tsum_eq, hident x hx0 hx, mul_sub]
    field_simp
  -- the bound
  have hbound : |∑' n, (T n - s * ((n : ℝ) + 1)) * x ^ n| ≤ K + ε / 2 * ((1 - x) ^ 2)⁻¹ := by
    have hg : HasSum (fun n : ℕ => (if n ∈ Finset.range N then |T n - s * ((n : ℝ) + 1)| else 0) +
        ε / 2 * (((n : ℝ) + 1) * x ^ n)) (K + ε / 2 * ((1 - x) ^ 2)⁻¹) := by
      refine HasSum.add ?_ ((hw x hx0 hx).mul_left _)
      rw [hK]
      have : HasSum (fun n : ℕ => if n ∈ Finset.range N then |T n - s * ((n : ℝ) + 1)| else 0)
          (∑ b ∈ Finset.range N,
            if b ∈ Finset.range N then |T b - s * ((b : ℝ) + 1)| else 0) :=
        hasSum_sum_of_ne_finset_zero fun b hb => by simp [hb]
      convert this using 1
      exact Finset.sum_congr rfl fun n hn => by simp [hn]
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded (f := fun n => (T n - s * ((n : ℝ) + 1)) * x ^ n) hg fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 n)]
    have hxn : x ^ n ≤ 1 := pow_le_one₀ hx0 hx.le
    have hpos : 0 ≤ ε / 2 * (((n : ℝ) + 1) * x ^ n) := by positivity
    by_cases hn : n ∈ Finset.range N
    · simp only [hn, ite_true]
      have : |T n - s * ((n : ℝ) + 1)| * x ^ n ≤ |T n - s * ((n : ℝ) + 1)| :=
        mul_le_of_le_one_right (abs_nonneg _) hxn
      linarith
    · simp only [hn, ite_false, zero_add]
      simp only [Finset.mem_range, not_lt] at hn
      have h1 := hN n hn
      rw [Real.dist_eq, show T n / ((n : ℝ) + 1) - s = (T n - s * ((n : ℝ) + 1)) / ((n : ℝ) + 1)
        by field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1),
        div_lt_iff₀ (by positivity)] at h1
      calc |T n - s * ((n : ℝ) + 1)| * x ^ n ≤ ε / 2 * ((n : ℝ) + 1) * x ^ n :=
            mul_le_mul_of_nonneg_right h1.le (pow_nonneg hx0 n)
        _ = ε / 2 * (((n : ℝ) + 1) * x ^ n) := by ring
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 - x) ^ 2 * |∑' n, (T n - s * ((n : ℝ) + 1)) * x ^ n|
      ≤ (1 - x) ^ 2 * (K + ε / 2 * ((1 - x) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (1 - x) ^ 2 * K + ε / 2 := by field_simp
    _ < ε := by
        have h1 : (1 - x) ^ 2 ≤ 1 - x := by nlinarith
        have h2 : (1 - x) * K ≤ ε / (2 * (K + 1)) * K :=
          mul_le_mul_of_nonneg_right hδ.le hK0
        have h3 : ε / (2 * (K + 1)) * K < ε / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        nlinarith

/-- The even terms of Basel's series: `∑ 1/(2k)² = π²/24`. -/
theorem tsum_one_div_two_mul_sq : ∑' k : ℕ, 1 / ((2 * k : ℕ) : ℝ) ^ 2 = π ^ 2 / 24 := by
  have h : (fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 2) = fun k : ℕ => 1 / 4 * (1 / (k : ℝ) ^ 2) := by
    funext k; push_cast; rcases eq_or_ne (k : ℝ) 0 with h | h
    · simp [h]
    · field_simp; ring
  rw [h, tsum_mul_left, hasSum_zeta_two.tsum_eq]; ring

/-- **`∑ 1/(2k + 1)² = π²/8`**: Basel's `π²/6` less its even terms `π²/24`. -/
theorem tsum_one_div_odd_sq : ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = π ^ 2 / 8 := by
  have hs := hasSum_zeta_two.summable
  have he : Summable fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 2 :=
    hs.comp_injective (i := fun k : ℕ => 2 * k) (fun a b h => by simp only at h; omega)
  have ho : Summable fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 :=
    hs.comp_injective (i := fun k : ℕ => 2 * k + 1) (fun a b h => by simp only at h; omega)
  have h := tsum_even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) he ho
  rw [hasSum_zeta_two.tsum_eq, tsum_one_div_two_mul_sq] at h
  linarith

/-- **`∑_{n ≥ 1} (−1)^{n+1}/n² = π²/12`**: the odd terms `π²/8` less the even ones `π²/24`. -/
theorem tsum_neg_one_pow_div_sq :
    ∑' n : ℕ, (-1) ^ (n + 1) / (n : ℝ) ^ 2 = π ^ 2 / 12 := by
  have hs := hasSum_zeta_two.summable
  have he : Summable fun k : ℕ => (-1) ^ (2 * k + 1) / ((2 * k : ℕ) : ℝ) ^ 2 := by
    have := (hs.comp_injective (i := fun k : ℕ => 2 * k) (fun a b h => by simp only at h; omega) :
      Summable fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 2).neg
    refine this.congr fun k => ?_
    rw [pow_succ, pow_mul]; norm_num; ring
  have ho : Summable fun k : ℕ => (-1) ^ (2 * k + 1 + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
    have := (hs.comp_injective (i := fun k : ℕ => 2 * k + 1)
      (fun a b h => by simp only at h; omega) : Summable fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2)
    refine this.congr fun k => ?_
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
  have h := tsum_even_add_odd (f := fun n : ℕ => (-1) ^ (n + 1) / (n : ℝ) ^ 2)
    (by simpa using he) (by simpa using ho)
  rw [← h]
  have h1 : ∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1) / ((2 * k : ℕ) : ℝ) ^ 2 = -(π ^ 2 / 24) := by
    rw [← tsum_one_div_two_mul_sq, ← tsum_neg]
    refine tsum_congr fun k => ?_
    rw [pow_succ, pow_mul]; norm_num; ring
  have h2 : ∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1 + 1) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = π ^ 2 / 8 := by
    rw [← tsum_one_div_odd_sq]
    refine tsum_congr fun k => ?_
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
  rw [h1, h2]; ring

/-- **`∑ 1/(2n + 1)ᵏ = (1 − 2^{−k}) ζ(k)`**, `k ≥ 2`, the even terms being `2^{−k} ζ(k)`. -/
theorem tsum_one_div_odd_pow {k : ℕ} (hk : 2 ≤ k) :
    ∑' n : ℕ, 1 / ((2 * n + 1 : ℕ) : ℝ) ^ k = (1 - 1 / 2 ^ k) * ∑' n : ℕ, 1 / (n : ℝ) ^ k := by
  have hs : Summable fun n : ℕ => 1 / (n : ℝ) ^ k := Real.summable_one_div_nat_pow.2 (by omega)
  have he : Summable fun n : ℕ => 1 / ((2 * n : ℕ) : ℝ) ^ k :=
    hs.comp_injective (i := fun n : ℕ => 2 * n) (fun a b h => by simp only at h; omega)
  have ho : Summable fun n : ℕ => 1 / ((2 * n + 1 : ℕ) : ℝ) ^ k :=
    hs.comp_injective (i := fun n : ℕ => 2 * n + 1) (fun a b h => by simp only at h; omega)
  have h := tsum_even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ k) he ho
  have heven : ∑' n : ℕ, 1 / ((2 * n : ℕ) : ℝ) ^ k = 1 / 2 ^ k * ∑' n : ℕ, 1 / (n : ℝ) ^ k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    push_cast
    rw [mul_pow, one_div_mul_one_div]
  rw [heven] at h
  linarith

/-- **The alternating zeta series** `∑ (−1)^{n+1}/nᵏ = (1 − 2^{1−k}) ζ(k)`, `k ≥ 2`. -/
theorem tsum_neg_one_pow_div_pow {k : ℕ} (hk : 2 ≤ k) :
    ∑' n : ℕ, (-1) ^ (n + 1) / (n : ℝ) ^ k = (1 - 2 / 2 ^ k) * ∑' n : ℕ, 1 / (n : ℝ) ^ k := by
  have hs : Summable fun n : ℕ => 1 / (n : ℝ) ^ k := Real.summable_one_div_nat_pow.2 (by omega)
  have he' : Summable fun n : ℕ => 1 / ((2 * n : ℕ) : ℝ) ^ k :=
    hs.comp_injective (i := fun n : ℕ => 2 * n) (fun a b h => by simp only at h; omega)
  have ho' : Summable fun n : ℕ => 1 / ((2 * n + 1 : ℕ) : ℝ) ^ k :=
    hs.comp_injective (i := fun n : ℕ => 2 * n + 1) (fun a b h => by simp only at h; omega)
  have hev : ∀ n : ℕ, (-1 : ℝ) ^ (2 * n + 1) / ((2 * n : ℕ) : ℝ) ^ k =
      -(1 / ((2 * n : ℕ) : ℝ) ^ k) := fun n => by rw [pow_succ, pow_mul]; norm_num; ring
  have hod : ∀ n : ℕ, (-1 : ℝ) ^ (2 * n + 1 + 1) / ((2 * n + 1 : ℕ) : ℝ) ^ k =
      1 / ((2 * n + 1 : ℕ) : ℝ) ^ k := fun n => by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, pow_mul]; norm_num
  have h := tsum_even_add_odd (f := fun n : ℕ => (-1) ^ (n + 1) / (n : ℝ) ^ k)
    (he'.neg.congr fun n => (hev n).symm) (ho'.congr fun n => (hod n).symm)
  rw [← h, tsum_congr hev, tsum_congr hod, tsum_neg, tsum_one_div_odd_pow hk]
  have heven : ∑' n : ℕ, 1 / ((2 * n : ℕ) : ℝ) ^ k = 1 / 2 ^ k * ∑' n : ℕ, 1 / (n : ℝ) ^ k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    push_cast
    rw [mul_pow, one_div_mul_one_div]
  rw [heven]; ring

/-- `∑ 1/(2n + 1)⁴ = π⁴/96`. -/
theorem tsum_one_div_odd_pow_four : ∑' n : ℕ, 1 / ((2 * n + 1 : ℕ) : ℝ) ^ 4 = π ^ 4 / 96 := by
  rw [tsum_one_div_odd_pow (by norm_num), hasSum_zeta_four.tsum_eq]; ring

/-- `∑ (−1)^{n+1}/n⁴ = 7π⁴/720`. -/
theorem tsum_neg_one_pow_div_pow_four :
    ∑' n : ℕ, (-1) ^ (n + 1) / (n : ℝ) ^ 4 = 7 * π ^ 4 / 720 := by
  rw [tsum_neg_one_pow_div_pow (by norm_num), hasSum_zeta_four.tsum_eq]; ring

open Nat in
/-- **`e` is irrational** (Fourier): were `e = a/b`, `b! (e − ∑_{k ≤ b} 1/k!)` would be an integer,
but it lies in `(0, (b + 2)/(b + 1)²] ⊆ (0, 1)`. -/
theorem irrational_exp_one : Irrational (Real.exp 1) := by
  rintro ⟨q, hq⟩
  obtain ⟨b, hbd⟩ : ∃ b, b = q.den := ⟨_, rfl⟩
  have hb : 1 ≤ b := hbd ▸ q.pos
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ i ∈ Finset.range (b + 1), (1 : ℝ) ^ i / (i ! : ℝ) := ⟨_, rfl⟩
  -- `b! e` and `b! S` are integers
  have he : ∃ m : ℤ, (b ! : ℝ) * Real.exp 1 = m := by
    refine ⟨q.num * ((b - 1)! : ℕ), ?_⟩
    rw [← hq, Rat.cast_def, ← hbd]
    have hfac : (b ! : ℝ) = b * ((b - 1)! : ℕ) := by
      rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
    have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    rw [hfac]; push_cast; field_simp
  have hs : ∃ m : ℤ, (b ! : ℝ) * S = m := by
    refine ⟨∑ i ∈ Finset.range (b + 1), ((b ! / i ! : ℕ) : ℤ), ?_⟩
    rw [hS, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [Int.cast_natCast, Nat.cast_div (Nat.factorial_dvd_factorial (by omega))
      (by positivity), one_pow]
    ring
  obtain ⟨m₁, hm₁⟩ := he
  obtain ⟨m₂, hm₂⟩ := hs
  -- `0 < e − S ≤ (b + 2)/((b + 1)! (b + 1))`
  have hup := Real.exp_bound (x := 1) (by norm_num) (n := b + 1) (by omega)
  rw [← hS, abs_one, one_pow, one_mul] at hup
  have hlow : S < Real.exp 1 := by
    have h1 := Real.sum_le_exp_of_nonneg (x := 1) zero_le_one (b + 2)
    rw [Finset.sum_range_succ, ← hS] at h1
    have : (0 : ℝ) < 1 ^ (b + 1) / ((b + 1)! : ℝ) := by positivity
    linarith
  have hpos : (0 : ℝ) < (m₁ - m₂ : ℤ) := by
    push_cast; rw [← hm₁, ← hm₂, ← mul_sub]
    exact mul_pos (by positivity) (by linarith)
  have hlt : ((m₁ - m₂ : ℤ) : ℝ) < 1 := by
    push_cast; rw [← hm₁, ← hm₂, ← mul_sub]
    have h1 : Real.exp 1 - S ≤ ((b + 1).succ : ℝ) / ((b + 1)! * (b + 1 : ℕ)) := by
      have := le_abs_self (Real.exp 1 - S); linarith
    have hfac : ((b + 1)! : ℝ) = (b + 1) * b ! := by push_cast [Nat.factorial_succ]; ring
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hbf : (0 : ℝ) < b ! := by positivity
    calc (b ! : ℝ) * (Real.exp 1 - S) ≤ b ! * (((b + 1).succ : ℝ) / ((b + 1)! * (b + 1 : ℕ))) :=
          mul_le_mul_of_nonneg_left h1 hbf.le
      _ = (b + 2) / ((b + 1) * (b + 1)) := by
          rw [hfac]; push_cast; field_simp; ring
      _ < 1 := by
          rw [div_lt_one (by positivity)]; nlinarith
  have h0 : (0 : ℤ) < m₁ - m₂ := by exact_mod_cast hpos
  have h1 : m₁ - m₂ < 1 := by exact_mod_cast hlt
  omega

end CliffordAnalysis
