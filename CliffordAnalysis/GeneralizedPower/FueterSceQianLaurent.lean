/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterSceQianGeneralizedCK
public import CliffordAnalysis.GeneralizedPower.FueterSceGlobal
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# The Fueter–Sce–Qian map on Laurent series

[DDG23, Theorem 4.7, p. 12, with its proof]: for an intrinsic holomorphic `f` with Laurent expansion
`f(z) = ∑_{ℓ∈ℤ} a_ℓ zˡ`, `a_ℓ` real, the Fueter–Sce–Qian map acts termwise,
`τₙ[f] = ∑_ℓ a_ℓ τₙ[xˡ]`, and the series is `λₙ/(n−1)! GCK[∂^{n−1} f]`. On Laurent polynomials this is
`eqOn_sum_fueterSceQianPow_generalizedCKAnalytic` (`GeneralizedPower/FueterSceQianGeneralizedCK.lean`);
here for Laurent series absolutely convergent on an annulus `r₁ < |t| < r₂`, near every axis point
`t₀` of the annulus. The source writes "the action of `τₘ` does not affect the convergence", citing
its [25]; here the convergence is proved.

The argument: each `τₙ[xˡ]` is, on the neighbourhood `|x₀ − t₀| + |x| < |t₀|` of `(t₀, 0)` that does
not depend on `ℓ`, `λₙ/(n−1)!` times the generalized CK extension `∑ₖ Q_k(x₀ − t₀, x) c_{ℓ,k}` of the
Taylor series of `∂^{n−1} x₀ˡ` about `t₀`; both sides are monogenic there and agree near `(t₀, 0)`
(the identity theorem). The coefficients `c_{ℓ,k}` are binomial, with
`∑ₖ |c_{ℓ,k}| ρᵏ = |(ℓ)_{n−1}| (|t₀| ± ρ)^{ℓ−n+1}`, so the double series `∑_{ℓ,k} a_ℓ c_{ℓ,k} Q_k` converges
absolutely when `[|t₀| − ρ, |t₀| + ρ]` lies in the annulus, and its two orders of summation give the
two sides.

* `intBinom`, `intBinom_natCast`, `intBinom_neg`, `hasSum_intBinom_pow_nat`,
  `hasSum_intBinom_zpow_negSucc`, `hasSum_intBinom_zpow`, `hasSum_abs_intBinom` — the binomial
  expansion of `s^N` about `t₀`, `N ∈ ℤ`, and `∑ₖ |binom(N, k)| a^{N−k} ρᵏ = (a ± ρ)^N`.
* `laurentPowCoeff`, `hasSum_laurentPowCoeff` — the Taylor series of `∂^{n−1} tˡ` about `t₀`.
* `smoothCKMonogenicOnNhd_monogenicMonomialNeg`, `smoothCKMonogenicOnNhd_monogenicMonomialPos`,
  `smoothCKMonogenicOnNhd_fueterSceQianPow` — `τₙ[xˡ]` monogenic on the half space of `t₀`.
* `laurentDomain`, `eqOn_fueterSceQianPow_generalizedCKSeries` — **`τₙ[xˡ]` on the uniform
  neighbourhood** as `λₙ/(n−1)! ∑ₖ Q_k c_{ℓ,k}`.
* `hasSum_smul_tsum_swap` — the exchange of the two sums.
* `exists_pow_mul_geometric_le`, `summable_abs_mul_pow_mul_zpow`, `abs_prod_sub_le` — polynomial
  weights keep the annulus of convergence of a Laurent series.
* `summable_abs_laurent_mul_laurentPowCoeff`, `laurentSeriesCoeff`,
  `summable_norm_laurentSeriesCoeff` — the double series and the Taylor coefficients of
  `∑_ℓ a_ℓ ∂^{n−1} tˡ`.
* `hasSum_fueterSceQianPow_laurent` — **Theorem 4.7 on Laurent series**, with
  `∑_ℓ a_ℓ ∂^{n−1} tˡ`.
* `laurentAnnulus`, `iterate_deriv_tsum_zpow_smul` — the derivatives of the Laurent series,
  termwise; `hasSum_fueterSceQianPow_laurent_iterate_deriv` — **Theorem 4.7 in the source's form**,
  `τₙ[f] = λₙ/(n−1)! GCK[∂^{n−1} f]`.

## Deviations from the source

As in `GeneralizedPower/FueterSceQianGeneralizedCK.lean`, `τₙ[xˡ]` is the right-hand side of
[DDG23, Theorem 4.4], the Fourier-multiplier definition (3.3) not being formalized, and the factor
`(−1)^{(1−n)/2}` is left out of both sides; `τₙ[f]` is then the series `∑_ℓ a_ℓ τₙ[xˡ]`, whose
convergence is part of the statement. The Laurent series is about `0`, on an annulus
`r₁ < |z| < r₂` with `0 ≤ r₁`, absolutely convergent there; the source's translation step for
domains not of this form is not formalized. Statements are in the coordinates of `Cl_{0,n}`,
which carries no topology in the library.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Filter Set
open scoped Nat

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ### The binomial series of `s^N` about `t₀`, `N ∈ ℤ` -/

/-- The generalized binomial coefficient `N(N − 1)⋯(N − k + 1)/k!`, `N ∈ ℤ`. -/
def intBinom (N : ℤ) (k : ℕ) : ℝ :=
  (∏ i ∈ range k, ((N : ℝ) - i)) / k !

theorem prod_range_cast_sub_eq_descFactorial (M k : ℕ) :
    ∏ i ∈ range k, ((M : ℝ) - i) = (M.descFactorial k : ℝ) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  by_cases hk : k ≤ M
  · exact prod_congr rfl fun i hi => by
      rw [Nat.cast_sub (by have := mem_range.1 hi; omega)]
  · rw [prod_eq_zero (i := M) (mem_range.2 (by omega)) (by simp),
      prod_eq_zero (i := M) (mem_range.2 (by omega)) (by simp)]

theorem intBinom_natCast (M k : ℕ) : intBinom M k = (M.choose k : ℝ) := by
  rw [intBinom, Int.cast_natCast, prod_range_cast_sub_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

theorem prod_range_add_mul_factorial (M k : ℕ) :
    (∏ i ∈ range k, ((M : ℝ) + 1 + i)) * M ! = (M + k) ! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, mul_right_comm, ih, show M + (k + 1) = (M + k) + 1 by ring,
      Nat.factorial_succ]
    push_cast
    ring

theorem intBinom_neg (M k : ℕ) :
    intBinom (-((M : ℤ) + 1)) k = (-1) ^ k * ((k + M).choose M : ℝ) := by
  have hprod : ∏ i ∈ range k, (((-((M : ℤ) + 1) : ℤ) : ℝ) - i) =
      (-1) ^ k * ∏ i ∈ range k, ((M : ℝ) + 1 + i) := by
    rw [show (-1 : ℝ) ^ k = ∏ _i ∈ range k, (-1 : ℝ) by simp, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by push_cast; ring
  have hc : ((k + M).choose M : ℝ) * k ! * M ! = (k + M) ! := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial k M
  have hM : (M ! : ℝ) ≠ 0 := by positivity
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  have hP : ∏ i ∈ range k, ((M : ℝ) + 1 + i) = ((k + M).choose M : ℝ) * k ! :=
    mul_right_cancel₀ hM (by rw [prod_range_add_mul_factorial, show M + k = k + M by ring, ← hc])
  rw [intBinom, hprod, hP]
  field_simp

theorem hasSum_intBinom_pow_nat (t₀ s : ℝ) (M : ℕ) :
    HasSum (fun k : ℕ => intBinom M k * t₀ ^ ((M : ℤ) - k) * (s - t₀) ^ k) (s ^ M) := by
  have h := add_pow (s - t₀) t₀ M
  rw [sub_add_cancel] at h
  rw [h]
  have h2 : ∑ k ∈ range (M + 1), (s - t₀) ^ k * t₀ ^ (M - k) * (M.choose k : ℝ) =
      ∑ k ∈ range (M + 1), intBinom M k * t₀ ^ ((M : ℤ) - k) * (s - t₀) ^ k := by
    refine sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [intBinom_natCast, show ((M : ℤ) - k) = ((M - k : ℕ) : ℤ) by omega, zpow_natCast]
    ring
  rw [h2]
  exact hasSum_sum_of_ne_finset_zero (f := fun k : ℕ => intBinom M k * t₀ ^ ((M : ℤ) - k) *
    (s - t₀) ^ k) fun k hk => by
    rw [Finset.mem_range, not_lt] at hk
    rw [intBinom_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem hasSum_intBinom_zpow_negSucc {t₀ s : ℝ} (ht₀ : t₀ ≠ 0) (hs : |s - t₀| < |t₀|) (M : ℕ) :
    HasSum (fun k : ℕ => intBinom (-((M : ℤ) + 1)) k * t₀ ^ (-((M : ℤ) + 1) - k) * (s - t₀) ^ k)
      (s ^ (-((M : ℤ) + 1))) := by
  set r : ℝ := -((s - t₀) / t₀)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_neg, abs_div, div_lt_one (abs_pos.2 ht₀)]
    exact hs
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one M hr).mul_left (t₀ ^ (-((M : ℤ) + 1)))
  have h1r : 1 - r = s / t₀ := by
    simp only [r]
    field_simp
    ring
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, zero_sub, abs_neg] at hs
    exact lt_irrefl _ hs
  have hM : -((M : ℤ) + 1) = -((M + 1 : ℕ) : ℤ) := by push_cast; ring
  convert h using 1
  · funext k
    rw [intBinom_neg, show (-((M : ℤ) + 1) - k) = -((M + 1 + k : ℕ) : ℤ) by push_cast; ring,
      hM, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have hr' : r ^ k = (-1) ^ k * (s - t₀) ^ k * (t₀ ^ k)⁻¹ := by
      rw [show r = (-1) * ((s - t₀) * t₀⁻¹) by simp only [r]; ring, mul_pow, mul_pow, inv_pow,
        mul_assoc]
    rw [hr', pow_add, mul_inv]
    ring
  · rw [h1r, div_pow, one_div, inv_div, hM, zpow_neg, zpow_natCast, div_eq_mul_inv, ← mul_assoc,
      zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ ht₀), one_mul]

/-- **The binomial expansion of `s^N` about `t₀ ≠ 0`**, `N ∈ ℤ`:
`s^N = ∑ₖ binom(N, k) t₀^{N−k} (s − t₀)ᵏ` for `|s − t₀| < |t₀|`. -/
theorem hasSum_intBinom_zpow {t₀ s : ℝ} (ht₀ : t₀ ≠ 0) (hs : |s - t₀| < |t₀|) (N : ℤ) :
    HasSum (fun k : ℕ => intBinom N k * t₀ ^ (N - k) * (s - t₀) ^ k) (s ^ N) := by
  cases N with
  | ofNat M => simpa using hasSum_intBinom_pow_nat t₀ s M
  | negSucc M => simpa [Int.negSucc_eq] using hasSum_intBinom_zpow_negSucc ht₀ hs M

theorem intBinom_natCast_nonneg (M k : ℕ) : 0 ≤ intBinom M k := by
  rw [intBinom_natCast]; positivity

/-- **The absolute binomial sums**: for `0 ≤ ρ < a`,
`∑ₖ |binom(N, k)| a^{N−k} ρᵏ = (a + ρ)^N` for `N ≥ 0` and `(a − ρ)^N` for `N < 0`. -/
theorem hasSum_abs_intBinom {a ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ) (hρa : ρ < a) (N : ℤ) :
    HasSum (fun k : ℕ => |intBinom N k| * a ^ (N - k) * ρ ^ k)
      (if 0 ≤ N then (a + ρ) ^ N else (a - ρ) ^ N) := by
  cases N with
  | ofNat M =>
    have h := hasSum_intBinom_pow_nat a (a + ρ) M
    simp only [add_sub_cancel_left] at h
    simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, zpow_natCast]
    convert h using 2 with k
    rw [abs_of_nonneg (intBinom_natCast_nonneg M k)]
  | negSucc M =>
    have h := hasSum_intBinom_zpow_negSucc (t₀ := a) (s := a - ρ) ha.ne'
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hρ, abs_of_pos ha]; exact hρa) M
    have hneg : Int.negSucc M = -((M : ℤ) + 1) := Int.negSucc_eq M
    have hN : ¬ (0 ≤ Int.negSucc M) := by rw [hneg]; omega
    simp only [hN, ↓reduceIte]
    rw [hneg]
    convert h using 2 with k
    rw [intBinom_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast, sub_sub_cancel_left, neg_pow ρ]
    have h1 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(((k + M).choose M : ℝ) * a ^ (-((M : ℤ) + 1) - k) * ρ ^ k)) * h1

/-! ### The Taylor coefficients of `∂₀^{n−1} x₀ˡ` about `t₀` -/

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- The `k`-th Taylor coefficient at `t₀` of `∂^{n−1} tˡ = (ℓ)_{n−1} t^{ℓ−n+1}`,
`(ℓ)_{n−1} binom(ℓ − n + 1, k) t₀^{ℓ−n+1−k}`. -/
def laurentPowCoeff (n : ℕ) (t₀ : ℝ) (ℓ : ℤ) (k : ℕ) : ℝ :=
  (∏ i ∈ range (n - 1), ((ℓ : ℝ) - i)) * intBinom (ℓ - (n - 1 : ℕ)) k *
    t₀ ^ (ℓ - (n - 1 : ℕ) - k)

/-- **`∂^{n−1} tˡ` as its Taylor series about `t₀ ≠ 0`**, for `|t − t₀| < |t₀|`. -/
theorem hasSum_laurentPowCoeff {t₀ t : ℝ} (ht₀ : t₀ ≠ 0) (ht : |t - t₀| < |t₀|) (ℓ : ℤ) :
    HasSum (fun k : ℕ => (t - t₀) ^ k • 𝔈 (laurentPowCoeff n t₀ ℓ k • 1))
      (deriv^[n - 1] (fun s : ℝ => s ^ ℓ • 𝔈 1) t) := by
  have ht0 : t ≠ 0 := ne_zero_of_abs_sub_lt ht
  rw [iterate_deriv_zpow_smul ℓ (n - 1) (𝔈 1) ht0]
  have h := ((hasSum_intBinom_zpow ht₀ ht (ℓ - (n - 1 : ℕ))).mul_left
    (∏ i ∈ range (n - 1), ((ℓ : ℝ) - i))).smul_const (𝔈 1)
  convert h using 1
  funext k
  rw [map_smul, smul_smul, laurentPowCoeff]
  congr 1
  ring

/-! ### The monogenic monomials on the uniform neighbourhood -/

theorem smoothCKMonogenicOnNhd_monogenicMonomialNeg (hn : n ≠ 0) (j : ℕ) :
    SmoothCKMonogenicOnNhd (monogenicMonomialNeg n j) {p | p ≠ 0} := by
  have hE : SmoothCKMonogenicOnNhd (ckCauchyKernel n) {p | p ≠ 0} :=
    smoothCKMonogenicOnNhd_ckCauchyKernel.mono fun p hp => mem_ckKernelDomain hp
  exact (hE.iterate_smoothCKTimeDerivative hn isOpen_ne j).const_smul isOpen_ne _

theorem smoothCKMonogenicOnNhd_monogenicMonomialPos (hn : n ≠ 0) (j : ℕ) :
    SmoothCKMonogenicOnNhd (monogenicMonomialPos n j) {p | p ≠ 0} := by
  refine (smoothCKMonogenicOnNhd_monogenicMonomialNeg hn j).ckInversion.mono fun p hp => ⟨hp, ?_⟩
  show ckInversionMap p ≠ 0
  intro h0
  have h := ckNormSq_ckInversionMap p
  rw [h0] at h
  have : ckNormSq (0 : ℝ × EuclideanPoint n) = 0 := by
    simp [ckNormSq, euclideanNormSq]
  rw [this] at h
  exact (inv_ne_zero (ckNormSq_pos hp).ne') h.symm

/-- **`τₙ[xˡ]` is monogenic on the half space of `t₀`**, `n ≥ 1`. -/
theorem smoothCKMonogenicOnNhd_fueterSceQianPow (hn : n ≠ 0) (ℓ : ℤ) {t₀ : ℝ} :
    SmoothCKMonogenicOnNhd (fueterSceQianPow n ℓ) {p | 0 < p.1 * t₀} := by
  have hH : IsOpen {p : ℝ × EuclideanPoint n | 0 < p.1 * t₀} :=
    isOpen_lt continuous_const (continuous_fst.mul continuous_const)
  intro p hp
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  by_cases hℓ : ℓ < 0
  · obtain ⟨j, rfl⟩ : ∃ j, ℓ = Int.negSucc j := ⟨(-ℓ - 1).toNat, by omega⟩
    have hM := ((smoothCKMonogenicOnNhd_monogenicMonomialNeg hn j).const_smul isOpen_ne
      ((SignType.sign (-t₀) : ℝ) ^ (n - 1))) p hp0
    refine hM.congr_of_eventuallyEq ?_
    filter_upwards [hH.mem_nhds hp] with q hq
    have hs : SignType.sign (-q.1) = SignType.sign (-t₀) := by
      rcases lt_trichotomy t₀ 0 with h | h | h
      · have : q.1 < 0 := by nlinarith
        simp [this, h]
      · simp [h] at hq
      · have : 0 < q.1 := by nlinarith
        simp [this, h]
    simp only [fueterSceQianPow, Int.negSucc_lt_zero j, ↓reduceIte, monogenicMonomial, hs]
  · by_cases hℓ2 : ℓ ≤ (n : ℤ) - 2
    · have hM := ((smoothCKMonogenicOnNhd_monogenicMonomialNeg hn 0).const_smul isOpen_ne 0) p hp0
      refine hM.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
      simp only [fueterSceQianPow, hℓ, hℓ2, ↓reduceIte, zero_smul]
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, ℓ + 1 - n = (j : ℤ) := ⟨(ℓ + 1 - n).toNat, by omega⟩
      have hM := (smoothCKMonogenicOnNhd_monogenicMonomialPos hn j) p hp0
      refine hM.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
      simp only [fueterSceQianPow, hℓ, hℓ2, ↓reduceIte, hj, monogenicMonomial]

/-- The neighbourhood `|x₀ − t₀| + |x| < ρ` of the axis point `t₀`. -/
def laurentDomain (n : ℕ) (t₀ ρ : ℝ) : Set (ℝ × EuclideanPoint n) :=
  {p | |p.1 - t₀| + euclideanNorm p.2 < ρ}

theorem isOpen_laurentDomain (t₀ ρ : ℝ) : IsOpen (laurentDomain n t₀ ρ) :=
  isOpen_lt (((continuous_fst.sub continuous_const).abs).add
    (continuous_euclideanNorm.comp continuous_snd)) continuous_const

theorem starConvex_laurentDomain (t₀ ρ : ℝ) :
    StarConvex ℝ ((t₀, 0) : ℝ × EuclideanPoint n) (laurentDomain n t₀ ρ) := by
  intro y hy a b ha hb hab
  show |a * t₀ + b * y.1 - t₀| + euclideanNorm (a • (0 : EuclideanPoint n) + b • y.2) < ρ
  rw [smul_zero, zero_add, euclideanNorm_smul, abs_of_nonneg hb,
    show a * t₀ + b * y.1 - t₀ = b * (y.1 - t₀) by rw [show a = 1 - b by linarith]; ring,
    abs_mul, abs_of_nonneg hb]
  have hy' : |y.1 - t₀| + euclideanNorm y.2 < ρ := hy
  have hb1 : b ≤ 1 := by linarith
  have h0 : 0 ≤ |y.1 - t₀| + euclideanNorm y.2 := add_nonneg (abs_nonneg _) (euclideanNorm_nonneg _)
  nlinarith

theorem laurentDomain_subset_halfSpace {t₀ : ℝ} :
    laurentDomain n t₀ |t₀| ⊆ {p | 0 < p.1 * t₀} := by
  intro p hp
  have h : |p.1 - t₀| < |t₀| := lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _)) hp
  show 0 < p.1 * t₀
  rcases lt_trichotomy t₀ 0 with h0 | h0 | h0
  · rw [abs_of_neg h0, abs_lt] at h; nlinarith
  · rw [h0, sub_zero, abs_zero] at h; exact absurd h (not_lt.2 (abs_nonneg _))
  · rw [abs_of_pos h0, abs_lt] at h; nlinarith

theorem norm_laurentPowCoeff_smul_one (t₀ : ℝ) (ℓ : ℤ) (k : ℕ) :
    ‖𝔈 (laurentPowCoeff n t₀ ℓ k • (1 : EuclideanCliffordAlgebra n))‖ =
      |∏ i ∈ range (n - 1), ((ℓ : ℝ) - i)| * |intBinom (ℓ - (n - 1 : ℕ)) k| *
        |t₀| ^ (ℓ - (n - 1 : ℕ) - k) * ‖𝔈 1‖ := by
  rw [map_smul, norm_smul, Real.norm_eq_abs, laurentPowCoeff, abs_mul, abs_mul, abs_zpow]

/-- The Taylor coefficients of `∂^{n−1} tˡ` about `t₀` are summable on `|s − t₀| < |t₀|`, with
`∑ₖ |c_k| ρᵏ = |(ℓ)_{n−1}| (|t₀| ± ρ)^{ℓ−n+1} ‖𝔈 1‖`. -/
theorem hasSum_norm_laurentPowCoeff {t₀ ρ : ℝ} (ht₀ : t₀ ≠ 0) (hρ : 0 ≤ ρ) (hρt : ρ < |t₀|)
    (ℓ : ℤ) :
    HasSum (fun k : ℕ => ‖𝔈 (laurentPowCoeff n t₀ ℓ k • (1 : EuclideanCliffordAlgebra n))‖ * ρ ^ k)
      (|∏ i ∈ range (n - 1), ((ℓ : ℝ) - i)| *
        (if 0 ≤ ℓ - (n - 1 : ℕ) then (|t₀| + ρ) ^ (ℓ - (n - 1 : ℕ))
          else (|t₀| - ρ) ^ (ℓ - (n - 1 : ℕ))) * ‖𝔈 1‖) := by
  have h := ((hasSum_abs_intBinom (abs_pos.2 ht₀) hρ hρt (ℓ - (n - 1 : ℕ))).mul_left
    |∏ i ∈ range (n - 1), ((ℓ : ℝ) - i)|).mul_right ‖𝔈 1‖
  convert h using 1
  funext k
  rw [norm_laurentPowCoeff_smul_one]
  ring

/-- **`τₙ[xˡ]` on the uniform neighbourhood** `|x₀ − t₀| + |x| < |t₀|`: there it is `λₙ/(n−1)!` times the
generalized CK extension `∑ₖ Q_k(x₀ − t₀, x) c_k` of the Taylor series of `∂^{n−1} x₀ˡ` about `t₀`. -/
theorem eqOn_fueterSceQianPow_generalizedCKSeries (hn : n ≠ 0) (ℓ : ℤ) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    EqOn (fueterSceQianPow n ℓ)
      (fun p => (qianLambda n / (n - 1)!) • generalizedCKSeries t₀
        (fun k => laurentPowCoeff n t₀ ℓ k • (1 : EuclideanCliffordAlgebra n)) p)
      (laurentDomain n t₀ |t₀|) := by
  set c : ℕ → EuclideanCliffordAlgebra n := fun k => laurentPowCoeff n t₀ ℓ k • 1
  have hc : ∀ r, 0 ≤ r → r < |t₀| → Summable fun k => ‖𝔈 (c k)‖ * r ^ k :=
    fun r hr hrt => (hasSum_norm_laurentPowCoeff ht₀ hr hrt ℓ).summable
  have hfc : ∀ s, |s - t₀| < |t₀| →
      deriv^[n - 1] (fun s : ℝ => s ^ ℓ • 𝔈 1) s = ∑' k, (s - t₀) ^ k • 𝔈 (c k) :=
    fun s hs => (hasSum_laurentPowCoeff ht₀ hs ℓ).tsum_eq.symm
  have hΩ := isOpen_laurentDomain (n := n) t₀ |t₀|
  have hmem : ((t₀, 0) : ℝ × EuclideanPoint n) ∈ laurentDomain n t₀ |t₀| := by
    show |t₀ - t₀| + euclideanNorm (0 : EuclideanPoint n) < |t₀|
    simpa [euclideanNorm, euclideanNormSq] using abs_pos.2 ht₀
  -- both sides are monogenic there
  have h₁ := (smoothCKMonogenicOnNhd_fueterSceQianPow hn ℓ (t₀ := t₀)).mono
    (laurentDomain_subset_halfSpace (n := n))
  have h₂ : SmoothCKMonogenicOnNhd (fun p => (qianLambda n / (n - 1)!) •
      generalizedCKSeries t₀ c p) (laurentDomain n t₀ |t₀|) := by
    have hS : {p : ℝ × EuclideanPoint n | ENNReal.ofReal (|p.1 - t₀| + euclideanNorm p.2) <
        ENNReal.ofReal |t₀|} = laurentDomain n t₀ |t₀| := by
      ext p
      exact ENNReal.ofReal_lt_ofReal_iff (abs_pos.2 ht₀)
    have hG := smoothCKMonogenicOnNhd_generalizedCKSeries hn t₀ (R := ENNReal.ofReal |t₀|)
      (c := c) fun r hr => hc r r.2 (by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (abs_pos.2 ht₀)] at hr
        exact hr)
    rw [hS] at hG
    exact hG.const_smul hΩ _
  -- they agree near `(t₀, 0)`
  obtain ⟨ε, hε, hloc⟩ := eqOn_fueterSceQianPow_generalizedCKAnalytic hn ℓ ht₀
  refine eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) hΩ
    ((StarConvex.isPathConnected (starConvex_laurentDomain (n := n) t₀ |t₀|) hmem).isConnected
      |>.isPreconnected) h₁ h₂ hmem ?_
  filter_upwards [axialDomain_ball_mem_nhds t₀ hε, hΩ.mem_nhds hmem] with q hq hqΩ
  rw [hloc hq]
  simp only
  rw [generalizedCKSeries_eq_generalizedCKAnalytic hn hc hfc hqΩ]

/-! ### Exchanging the two sums -/

/-- **The double series of the Laurent and Taylor coefficients**: for `‖q_k‖ ≤ M ρᵏ`, `ρ > 0`, and
`∑_{ℓ,k} |a_ℓ| |z_{ℓ,k}| ρᵏ < ∞`, `∑_ℓ a_ℓ ∑_k z_{ℓ,k} q_k = ∑_k (∑_ℓ a_ℓ z_{ℓ,k}) q_k`. -/
theorem hasSum_smul_tsum_swap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (a : ℤ → ℝ) (z : ℤ → ℕ → ℝ) (q : ℕ → V) {M ρ : ℝ} (hρ : 0 < ρ)
    (hq : ∀ k, ‖q k‖ ≤ M * ρ ^ k)
    (hs : Summable fun x : ℤ × ℕ => |a x.1| * |z x.1 x.2| * ρ ^ x.2) :
    HasSum (fun ℓ => a ℓ • ∑' k, z ℓ k • q k) (∑' k, (∑' ℓ, a ℓ * z ℓ k) • q k) := by
  set F : ℤ × ℕ → V := fun x => (a x.1 * z x.1 x.2) • q x.2
  have hF : Summable F := by
    refine Summable.of_norm_bounded (hs.mul_left M) fun x => ?_
    simp only [F, norm_smul, Real.norm_eq_abs, abs_mul]
    have := hq x.2
    nlinarith [abs_nonneg (a x.1), abs_nonneg (z x.1 x.2), norm_nonneg (q x.2),
      mul_nonneg (abs_nonneg (a x.1)) (abs_nonneg (z x.1 x.2))]
  -- each fibre over `ℓ` and over `k` is summable
  have hfib1 : ∀ ℓ, HasSum (fun k => F (ℓ, k)) (a ℓ • ∑' k, z ℓ k • q k) := by
    intro ℓ
    by_cases ha : a ℓ = 0
    · simp only [F, ha, zero_mul, zero_smul]
      exact hasSum_zero
    have hsk : Summable fun k => z ℓ k • q k := by
      refine Summable.of_norm_bounded ((hs.prod_factor ℓ).mul_left (M / |a ℓ|)) fun k => ?_
      have hpos : 0 < |a ℓ| := abs_pos.2 ha
      simp only [norm_smul, Real.norm_eq_abs]
      have h := hq k
      calc |z ℓ k| * ‖q k‖ ≤ |z ℓ k| * (M * ρ ^ k) :=
            mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ = M / |a ℓ| * (|a (ℓ, k).1| * |z (ℓ, k).1 (ℓ, k).2| * ρ ^ (ℓ, k).2) := by
            field_simp
    have := (hsk.hasSum.const_smul (a ℓ))
    simpa [F, smul_smul] using this
  have hfib2 : ∀ k, HasSum (fun ℓ => F (ℓ, k)) ((∑' ℓ, a ℓ * z ℓ k) • q k) := by
    intro k
    have hsl : Summable fun ℓ => a ℓ * z ℓ k := by
      refine Summable.of_norm_bounded ((hs.comp_injective (fun x y h => by
        simpa using h : Function.Injective fun ℓ : ℤ => (ℓ, k))).mul_left (ρ ^ k)⁻¹) fun ℓ => ?_
      simp only [Function.comp_apply, Real.norm_eq_abs, abs_mul]
      rw [mul_comm (ρ ^ k)⁻¹, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hρ.ne'), mul_one]
    exact hsl.hasSum.smul_const (q k)
  have h1 := hF.hasSum.prod_fiberwise hfib1
  have hG : HasSum (F ∘ (Equiv.prodComm ℕ ℤ)) (∑' x, F x) :=
    (Equiv.prodComm ℕ ℤ).hasSum_iff.2 hF.hasSum
  have h2 := hG.prod_fiberwise (g := fun k => (∑' ℓ, a ℓ * z ℓ k) • q k) fun k => hfib2 k
  rwa [← h2.tsum_eq] at h1

/-! ### Polynomial weights inside the annulus of convergence -/

theorem exists_pow_mul_geometric_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (d : ℕ) :
    ∃ C, ∀ m : ℕ, ((m : ℝ) + d) ^ d * q ^ m ≤ C := by
  obtain ⟨B, hB⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one d
    (show |q| < 1 by rwa [abs_of_nonneg hq0])).bddAbove_range
  refine ⟨2 ^ d * B + (2 * d) ^ d, fun m => ?_⟩
  have hm : ((m : ℝ) ^ d * q ^ m) ≤ B := hB ⟨m, rfl⟩
  have hqm : q ^ m ≤ 1 := pow_le_one₀ hq0 hq.le
  have hqm0 : 0 ≤ q ^ m := pow_nonneg hq0 m
  have hsum : ((m : ℝ) + d) ^ d ≤ (2 * m) ^ d + (2 * d) ^ d := by
    rcases le_total (m : ℝ) d with h | h
    · calc ((m : ℝ) + d) ^ d ≤ (2 * d) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · calc ((m : ℝ) + d) ^ d ≤ (2 * m) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  calc ((m : ℝ) + d) ^ d * q ^ m ≤ ((2 * m) ^ d + (2 * d) ^ d) * q ^ m :=
        mul_le_mul_of_nonneg_right hsum hqm0
    _ = 2 ^ d * ((m : ℝ) ^ d * q ^ m) + (2 * d) ^ d * q ^ m := by rw [mul_pow]; ring
    _ ≤ 2 ^ d * B + (2 * d) ^ d := by
        gcongr
        calc (2 * (d : ℝ)) ^ d * q ^ m ≤ (2 * d) ^ d * 1 :=
              mul_le_mul_of_nonneg_left hqm (by positivity)
          _ = _ := mul_one _

/-- **Polynomial weights do not change the annulus of convergence of a Laurent series**: if
`∑_ℓ |a_ℓ| sˡ < ∞` for `r₁ < s < r₂`, `0 ≤ r₁`, then `∑_ℓ |a_ℓ| (|ℓ| + d)ᵈ uˡ < ∞` there. -/
theorem summable_abs_mul_pow_mul_zpow {a : ℤ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (ha : ∀ s, r₁ < s → s < r₂ → Summable fun ℓ => |a ℓ| * s ^ ℓ) (d : ℕ) {u : ℝ}
    (hu₁ : r₁ < u) (hu₂ : u < r₂) :
    Summable fun ℓ : ℤ => |a ℓ| * (|(ℓ : ℝ)| + d) ^ d * u ^ ℓ := by
  set u' := (u + r₂) / 2
  set u'' := (r₁ + u) / 2
  have hu : 0 < u := by linarith
  have hu' : u < u' := by simp only [u']; linarith
  have hu'' : u'' < u := by simp only [u'']; linarith
  have hu''0 : 0 < u'' := by simp only [u'']; linarith
  have hu'0 : 0 < u' := by linarith
  set q := max (u / u') (u'' / u)
  have hq0 : 0 ≤ q := le_max_of_le_left (div_nonneg hu.le hu'0.le)
  have hq1 : q < 1 := max_lt ((div_lt_one (by linarith)).2 hu') ((div_lt_one hu).2 hu'')
  obtain ⟨C, hC⟩ := exists_pow_mul_geometric_le hq0 hq1 d
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  refine Summable.of_nonneg_of_le (fun ℓ => mul_nonneg (mul_nonneg (abs_nonneg _)
    (pow_nonneg (by positivity) _)) (zpow_nonneg hu.le _)) (fun ℓ => ?_)
    (((ha u' (by simp only [u']; linarith) (by simp only [u']; linarith)).add
      (ha u'' (by simp only [u'']; linarith) (by simp only [u'']; linarith))).mul_left C)
  -- `(|ℓ| + d)ᵈ uˡ ≤ C (u'ˡ + u''ˡ)`
  have key : (|(ℓ : ℝ)| + d) ^ d * u ^ ℓ ≤ C * (u' ^ ℓ + u'' ^ ℓ) := by
    rcases Int.eq_nat_or_neg ℓ with ⟨m, rfl | rfl⟩
    · have h1 : u ^ m = (u / u') ^ m * u' ^ m := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (by linarith))]
      have h2 : (u / u') ^ m ≤ q ^ m :=
        pow_le_pow_left₀ (div_nonneg hu.le hu'0.le) (le_max_left _ _) m
      simp only [Int.cast_natCast, zpow_natCast, Nat.abs_cast]
      calc ((m : ℝ) + d) ^ d * u ^ m = ((m : ℝ) + d) ^ d * (u / u') ^ m * u' ^ m := by
            rw [h1, mul_assoc]
        _ ≤ ((m : ℝ) + d) ^ d * q ^ m * u' ^ m :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
              (pow_nonneg hu'0.le m)
        _ ≤ C * u' ^ m := mul_le_mul_of_nonneg_right (hC m) (pow_nonneg hu'0.le m)
        _ ≤ C * (u' ^ m + u'' ^ m) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hu''0.le m)) hC0
    · have h1 : u ^ (-(m : ℤ)) = (u'' / u) ^ m * u'' ^ (-(m : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow]
        field_simp
      have h2 : (u'' / u) ^ m ≤ q ^ m :=
        pow_le_pow_left₀ (div_nonneg hu''0.le hu.le) (le_max_right _ _) m
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
      calc ((m : ℝ) + d) ^ d * u ^ (-(m : ℤ)) =
            ((m : ℝ) + d) ^ d * (u'' / u) ^ m * u'' ^ (-(m : ℤ)) := by rw [h1, mul_assoc]
        _ ≤ ((m : ℝ) + d) ^ d * q ^ m * u'' ^ (-(m : ℤ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity))
              (zpow_nonneg hu''0.le _)
        _ ≤ C * u'' ^ (-(m : ℤ)) := mul_le_mul_of_nonneg_right (hC m) (zpow_nonneg hu''0.le _)
        _ ≤ C * (u' ^ (-(m : ℤ)) + u'' ^ (-(m : ℤ))) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (zpow_nonneg hu'0.le _)) hC0
  calc |a ℓ| * (|(ℓ : ℝ)| + d) ^ d * u ^ ℓ = |a ℓ| * ((|(ℓ : ℝ)| + d) ^ d * u ^ ℓ) := by ring
    _ ≤ |a ℓ| * (C * (u' ^ ℓ + u'' ^ ℓ)) := mul_le_mul_of_nonneg_left key (abs_nonneg _)
    _ = C * (|a ℓ| * u' ^ ℓ + |a ℓ| * u'' ^ ℓ) := by ring

theorem abs_prod_sub_le (ℓ : ℤ) (r : ℕ) :
    |∏ i ∈ range r, ((ℓ : ℝ) - i)| ≤ (|(ℓ : ℝ)| + r) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [prod_range_succ, abs_mul, pow_succ]
    have h1 : |(ℓ : ℝ) - r| ≤ |(ℓ : ℝ)| + (r + 1 : ℕ) := by
      calc |(ℓ : ℝ) - r| ≤ |(ℓ : ℝ)| + |(r : ℝ)| := abs_sub _ _
        _ ≤ _ := by rw [Nat.abs_cast]; push_cast; linarith
    have h2 : (|(ℓ : ℝ)| + r) ^ r ≤ (|(ℓ : ℝ)| + (r + 1 : ℕ)) ^ r :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith) r
    exact mul_le_mul (ih.trans h2) h1 (abs_nonneg _) (by positivity)

/-! ### Theorem 4.7 on Laurent series -/

theorem hasSum_abs_laurentPowCoeff {t₀ ρ : ℝ} (ht₀ : t₀ ≠ 0) (hρ : 0 ≤ ρ) (hρt : ρ < |t₀|)
    (ℓ : ℤ) :
    HasSum (fun k : ℕ => |laurentPowCoeff n t₀ ℓ k| * ρ ^ k)
      (|∏ i ∈ range (n - 1), ((ℓ : ℝ) - i)| *
        (if 0 ≤ ℓ - (n - 1 : ℕ) then (|t₀| + ρ) ^ (ℓ - (n - 1 : ℕ))
          else (|t₀| - ρ) ^ (ℓ - (n - 1 : ℕ)))) := by
  have h := (hasSum_abs_intBinom (abs_pos.2 ht₀) hρ hρt (ℓ - (n - 1 : ℕ))).mul_left
    |∏ i ∈ range (n - 1), ((ℓ : ℝ) - i)|
  convert h using 1
  funext k
  rw [laurentPowCoeff, abs_mul, abs_mul, abs_zpow]
  ring

/-- The double series `∑_{ℓ,k} |a_ℓ| |c_{ℓ,k}| ρᵏ` of the Laurent coefficients and the Taylor
coefficients about `t₀` converges when `[|t₀| − ρ, |t₀| + ρ]` lies in the annulus. -/
theorem summable_abs_laurent_mul_laurentPowCoeff {a : ℤ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (ha : ∀ s, r₁ < s → s < r₂ → Summable fun ℓ => |a ℓ| * s ^ ℓ) {t₀ ρ : ℝ} (ht₀ : t₀ ≠ 0)
    (hρ : 0 ≤ ρ) (hρt : ρ < |t₀|) (h₁ : r₁ < |t₀| - ρ) (h₂ : |t₀| + ρ < r₂) :
    Summable fun x : ℤ × ℕ => |a x.1| * |laurentPowCoeff n t₀ x.1 x.2| * ρ ^ x.2 := by
  rw [summable_prod_of_nonneg (fun x => by positivity)]
  set u := |t₀| + ρ
  set v := |t₀| - ρ
  have hu0 : 0 < u := by simp only [u]; positivity
  have hv0 : 0 < v := by simp only [v]; linarith
  refine ⟨fun ℓ => ?_, ?_⟩
  · simpa [mul_assoc] using ((hasSum_abs_laurentPowCoeff ht₀ hρ hρt ℓ).summable.mul_left |a ℓ|)
  · have hW := ((summable_abs_mul_pow_mul_zpow hr₁ ha (n - 1) (by linarith : r₁ < u)
      (by linarith : u < r₂)).mul_right (u ^ (-((n - 1 : ℕ) : ℤ)))).add
      ((summable_abs_mul_pow_mul_zpow hr₁ ha (n - 1) h₁ (by linarith : v < r₂)).mul_right
        (v ^ (-((n - 1 : ℕ) : ℤ))))
    refine Summable.of_nonneg_of_le (fun ℓ => tsum_nonneg fun k => by positivity) (fun ℓ => ?_) hW
    have htsum : ∑' k, |a ℓ| * |laurentPowCoeff n t₀ ℓ k| * ρ ^ k =
        |a ℓ| * (|∏ i ∈ range (n - 1), ((ℓ : ℝ) - i)| *
          (if 0 ≤ ℓ - (n - 1 : ℕ) then u ^ (ℓ - (n - 1 : ℕ)) else v ^ (ℓ - (n - 1 : ℕ)))) := by
      simp only [mul_assoc]
      rw [tsum_mul_left, (hasSum_abs_laurentPowCoeff ht₀ hρ hρt ℓ).tsum_eq]
    rw [htsum]
    have hite : (if 0 ≤ ℓ - (n - 1 : ℕ) then u ^ (ℓ - (n - 1 : ℕ)) else v ^ (ℓ - (n - 1 : ℕ))) ≤
        u ^ ℓ * u ^ (-((n - 1 : ℕ) : ℤ)) + v ^ ℓ * v ^ (-((n - 1 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hu0.ne', ← zpow_add₀ hv0.ne', ← sub_eq_add_neg]
      split_ifs
      · exact le_add_of_nonneg_right (zpow_nonneg hv0.le _)
      · exact le_add_of_nonneg_left (zpow_nonneg hu0.le _)
    have hP := abs_prod_sub_le ℓ (n - 1)
    calc |a ℓ| * (|∏ i ∈ range (n - 1), ((ℓ : ℝ) - i)| *
          (if 0 ≤ ℓ - (n - 1 : ℕ) then u ^ (ℓ - (n - 1 : ℕ)) else v ^ (ℓ - (n - 1 : ℕ))))
        ≤ |a ℓ| * ((|(ℓ : ℝ)| + (n - 1 : ℕ)) ^ (n - 1) *
          (u ^ ℓ * u ^ (-((n - 1 : ℕ) : ℤ)) + v ^ ℓ * v ^ (-((n - 1 : ℕ) : ℤ)))) := by
          gcongr
      _ = _ := by ring

/-- The Taylor coefficients about `t₀` of `∑_ℓ a_ℓ ∂^{n−1} tˡ`, `∑_ℓ a_ℓ c_{ℓ,k}`. -/
def laurentSeriesCoeff (n : ℕ) (a : ℤ → ℝ) (t₀ : ℝ) (k : ℕ) : ℝ :=
  ∑' ℓ, a ℓ * laurentPowCoeff n t₀ ℓ k

theorem summable_norm_laurentSeriesCoeff {a : ℤ → ℝ} {t₀ ε : ℝ}
    (hS : ∀ ρ, 0 ≤ ρ → ρ < ε →
      Summable fun x : ℤ × ℕ => |a x.1| * |laurentPowCoeff n t₀ x.1 x.2| * ρ ^ x.2)
    {r : ℝ} (hr : 0 ≤ r) (hrε : r < ε) :
    Summable fun k => ‖𝔈 (laurentSeriesCoeff n a t₀ k • (1 : EuclideanCliffordAlgebra n))‖ *
      r ^ k := by
  set r' := (r + ε) / 2
  have hr'0 : 0 < r' := by simp only [r']; linarith
  have hrr' : r ≤ r' := by simp only [r']; linarith
  have hS' := hS r' hr'0.le (by simp only [r']; linarith)
  have hswap : Summable fun x : ℕ × ℤ => |a x.2| * |laurentPowCoeff n t₀ x.2 x.1| * r' ^ x.1 :=
    (Equiv.prodComm ℕ ℤ).summable_iff.2 hS'
  obtain ⟨hfib, hk⟩ := (summable_prod_of_nonneg (fun x => by positivity)).1 hswap
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hk.mul_right ‖𝔈 1‖)
  have hsl : Summable fun ℓ => |a ℓ * laurentPowCoeff n t₀ ℓ k| := by
    have := (hfib k).mul_right (r' ^ k)⁻¹
    refine this.congr fun ℓ => ?_
    simp only
    rw [abs_mul, mul_inv_cancel_right₀ (pow_ne_zero _ hr'0.ne')]
  have hC : |laurentSeriesCoeff n a t₀ k| ≤ ∑' ℓ, |a ℓ * laurentPowCoeff n t₀ ℓ k| :=
    norm_tsum_le_tsum_norm (f := fun ℓ => a ℓ * laurentPowCoeff n t₀ ℓ k) hsl
  rw [map_smul, norm_smul, Real.norm_eq_abs]
  calc |laurentSeriesCoeff n a t₀ k| * ‖𝔈 1‖ * r ^ k
      ≤ (∑' ℓ, |a ℓ * laurentPowCoeff n t₀ ℓ k|) * ‖𝔈 1‖ * r' ^ k := by
        gcongr
    _ = (∑' ℓ, |a ℓ| * |laurentPowCoeff n t₀ ℓ k| * r' ^ k) * ‖𝔈 1‖ := by
        rw [tsum_mul_right]
        simp only [abs_mul]
        ring

/-- **Theorem 4.7 on Laurent series** [DDG23, Theorem 4.7, p. 12]: for `f(z) = ∑_{ℓ∈ℤ} a_ℓ zˡ`,
real `a_ℓ`, converging absolutely on `r₁ < |z| < r₂`, `0 ≤ r₁`, and an axis point `t₀` of the
annulus, near `(t₀, 0)` the series `∑_ℓ a_ℓ τₙ[xˡ]` converges and
`τₙ[f] = ∑_ℓ a_ℓ τₙ[xˡ] = λₙ/(n−1)! GCK[∂^{n−1} f]`, with `∂^{n−1} f = ∑_ℓ a_ℓ ∂^{n−1} tˡ`
termwise; in coordinates. -/
theorem hasSum_fueterSceQianPow_laurent (hn : n ≠ 0) {a : ℤ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (ha : ∀ s, r₁ < s → s < r₂ → Summable fun ℓ => |a ℓ| * s ^ ℓ) {t₀ : ℝ} (ht₀ : t₀ ≠ 0)
    (h₁ : r₁ < |t₀|) (h₂ : |t₀| < r₂) :
    ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => 𝔈 (a ℓ • fueterSceQianPow n ℓ p))
        (𝔈 ((qianLambda n / (n - 1)!) • generalizedCKAnalytic
          (fun s => ∑' ℓ, a ℓ • deriv^[n - 1] (fun s : ℝ => s ^ ℓ • 𝔈 1) s) p)) := by
  set ε := min |t₀| (min (r₂ - |t₀|) (|t₀| - r₁))
  have hε : 0 < ε := lt_min (abs_pos.2 ht₀) (lt_min (by linarith) (by linarith))
  have hεt : ε ≤ |t₀| := min_le_left _ _
  have hε₂ : ε ≤ r₂ - |t₀| := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁ : ε ≤ |t₀| - r₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hS : ∀ ρ, 0 ≤ ρ → ρ < ε →
      Summable fun x : ℤ × ℕ => |a x.1| * |laurentPowCoeff n t₀ x.1 x.2| * ρ ^ x.2 :=
    fun ρ hρ hρε => summable_abs_laurent_mul_laurentPowCoeff hr₁ ha ht₀ hρ (by linarith)
      (by linarith) (by linarith)
  set lam := qianLambda n / (n - 1)!
  set h : ℝ → EuclideanCliffordCoordinates n :=
    fun s => ∑' ℓ, a ℓ • deriv^[n - 1] (fun s : ℝ => s ^ ℓ • 𝔈 1) s
  -- the Taylor series of `h` about `t₀`
  have hfc : ∀ s, |s - t₀| < ε →
      h s = ∑' k, (s - t₀) ^ k • 𝔈 (laurentSeriesCoeff n a t₀ k • 1) := by
    intro s hs
    set ρ := (|s - t₀| + ε) / 2
    have hρ0 : 0 < ρ := by simp only [ρ]; positivity
    have hρε : ρ < ε := by simp only [ρ]; linarith
    have hq : ∀ k, ‖(s - t₀) ^ k • 𝔈 1‖ ≤ ‖𝔈 1‖ * ρ ^ k := fun k => by
      rw [norm_smul, norm_pow, Real.norm_eq_abs, mul_comm]
      gcongr
      simp only [ρ]; linarith [abs_nonneg (s - t₀)]
    have hsw := hasSum_smul_tsum_swap a (fun ℓ k => laurentPowCoeff n t₀ ℓ k)
      (fun k => (s - t₀) ^ k • 𝔈 1) hρ0 hq (hS ρ hρ0.le hρε)
    have hD : ∀ ℓ, deriv^[n - 1] (fun s : ℝ => s ^ ℓ • 𝔈 1) s =
        ∑' k, laurentPowCoeff n t₀ ℓ k • ((s - t₀) ^ k • 𝔈 1) := fun ℓ => by
      rw [← (hasSum_laurentPowCoeff ht₀ (lt_of_lt_of_le hs hεt) ℓ).tsum_eq]
      exact tsum_congr fun k => by rw [map_smul, smul_comm]
    simp only [h, hD]
    rw [hsw.tsum_eq]
    exact tsum_congr fun k => by rw [map_smul, smul_comm]; rfl
  refine ⟨ε, hε, fun p hp => ?_⟩
  have hρp : |p.1 - t₀| + euclideanNorm p.2 < ε := hp
  have hρp0 : 0 ≤ |p.1 - t₀| + euclideanNorm p.2 :=
    add_nonneg (abs_nonneg _) (euclideanNorm_nonneg _)
  set ρ := (|p.1 - t₀| + euclideanNorm p.2 + ε) / 2
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have hρε : ρ < ε := by simp only [ρ]; linarith
  obtain ⟨K, hK, hKx⟩ := exists_norm_ι_mul_le (n := n)
  set q : ℕ → EuclideanCliffordCoordinates n := fun k => 𝔈 (generalizedCKTerm t₀ 1 k p)
  have hq : ∀ k, ‖q k‖ ≤ (K * ‖𝔈 1‖) * ρ ^ k := fun k =>
    (norm_generalizedCKTerm_le hn hK hKx t₀ 1 k p).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρp0 (by simp only [ρ]; linarith) k)
        (by positivity))
  have hterm : ∀ (z : ℝ) k, 𝔈 (generalizedCKTerm t₀ (z • 1) k p) = z • q k := fun z k => by
    simp only [q, generalizedCKTerm, mul_smul_comm, map_smul]
  have hser : ∀ c : ℕ → ℝ, 𝔈 (generalizedCKSeries t₀ (fun k => c k • 1) p) = ∑' k, c k • q k :=
    fun c => by simp only [generalizedCKSeries, hterm, LinearEquiv.apply_symm_apply]
  have hsw := (hasSum_smul_tsum_swap a (fun ℓ k => laurentPowCoeff n t₀ ℓ k) q hρ0 hq
    (hS ρ hρ0.le hρε)).const_smul lam
  have hpt : p ∈ laurentDomain n t₀ |t₀| := lt_of_lt_of_le hρp hεt
  convert hsw using 1
  · funext ℓ
    rw [eqOn_fueterSceQianPow_generalizedCKSeries hn ℓ ht₀ hpt, map_smul, map_smul, hser,
      smul_comm]
  · rw [map_smul, ← generalizedCKSeries_eq_generalizedCKAnalytic hn
      (fun r hr hrε => summable_norm_laurentSeriesCoeff hS hr hrε) hfc hρp, hser]
    rfl

/-! ### The derivatives of the Laurent series, termwise -/

/-- The open annulus `r₁ < |t| < r₂` of the real line. -/
def laurentAnnulus (r₁ r₂ : ℝ) : Set ℝ := {t | r₁ < |t| ∧ |t| < r₂}

theorem isOpen_laurentAnnulus (r₁ r₂ : ℝ) : IsOpen (laurentAnnulus r₁ r₂) :=
  (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)

theorem zpow_abs_le_add {u₁ u₂ t : ℝ} (hu₁ : 0 < u₁) (h₁ : u₁ ≤ |t|) (h₂ : |t| ≤ u₂) (N : ℤ) :
    |t| ^ N ≤ u₁ ^ N + u₂ ^ N := by
  rcases le_or_gt 0 N with hN | hN
  · obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le hN
    simp only [zpow_natCast]
    exact (pow_le_pow_left₀ (abs_nonneg t) h₂ M).trans (le_add_of_nonneg_left (by positivity))
  · obtain ⟨M, hM⟩ : ∃ M : ℕ, N = -((M : ℤ) + 1) := ⟨(-N - 1).toNat, by omega⟩
    subst hM
    have ht : 0 < |t| := lt_of_lt_of_le hu₁ h₁
    rw [zpow_neg, zpow_neg]
    refine le_trans ?_ (le_add_of_nonneg_right (zpow_nonneg (hu₁.le.trans (h₁.trans h₂)) _))
    exact inv_anti₀ (zpow_pos hu₁ _) (zpow_le_zpow_left₀ (by omega) hu₁.le h₁)

/-- **The derivatives of a Laurent series are the series of the derivatives**: on the open annulus
`r₁ < |t| < r₂` of absolute convergence, `0 ≤ r₁`,
`∂ᵐ (∑_ℓ a_ℓ tˡ) = ∑_ℓ a_ℓ ∂ᵐ tˡ`, Clifford coordinates of the constant `1`. -/
theorem iterate_deriv_tsum_zpow_smul {a : ℤ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (ha : ∀ s, r₁ < s → s < r₂ → Summable fun ℓ => |a ℓ| * s ^ ℓ) (m : ℕ) {t : ℝ}
    (ht : t ∈ laurentAnnulus r₁ r₂) :
    deriv^[m] (fun s => ∑' ℓ, a ℓ • (s ^ ℓ • 𝔈 (1 : EuclideanCliffordAlgebra n))) t =
      ∑' ℓ, a ℓ • deriv^[m] (fun s : ℝ => s ^ ℓ • 𝔈 1) t := by
  set A := laurentAnnulus r₁ r₂
  have hA := isOpen_laurentAnnulus r₁ r₂
  have hA0 : ∀ s ∈ A, s ≠ 0 := fun s hs h0 => by
    have := hs.1; rw [h0, abs_zero] at this; linarith
  set g : ℤ → ℝ → EuclideanCliffordCoordinates n := fun ℓ s => a ℓ • (s ^ ℓ • 𝔈 1)
  have hg : ∀ ℓ k s, s ≠ 0 → deriv^[k] (g ℓ) s =
      ((∏ i ∈ range k, ((ℓ : ℝ) - i)) * s ^ (ℓ - k)) • (a ℓ • 𝔈 1) := by
    intro ℓ k s hs
    have : g ℓ = fun s => s ^ ℓ • (a ℓ • 𝔈 1) := funext fun s => smul_comm _ _ _
    rw [this, iterate_deriv_zpow_smul ℓ k _ hs]
  have hgw : ∀ ℓ k, EqOn (iteratedDerivWithin k (g ℓ) A)
      (fun s => ((∏ i ∈ range k, ((ℓ : ℝ) - i)) * s ^ (ℓ - k)) • (a ℓ • 𝔈 1)) A :=
    fun ℓ k s hs => (iteratedDerivWithin_of_isOpen_eq_iterate hA hs).trans (hg ℓ k s (hA0 s hs))
  have hnorm : ∀ (ℓ : ℤ) (k : ℕ) (s : ℝ),
      ‖((∏ i ∈ range k, ((ℓ : ℝ) - i)) * s ^ (ℓ - k)) • (a ℓ • 𝔈 1)‖ ≤
      |a ℓ| * (|(ℓ : ℝ)| + k) ^ k * |s| ^ (ℓ - k) * ‖𝔈 (1 : EuclideanCliffordAlgebra n)‖ := by
    intro ℓ k s
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_zpow]
    have := abs_prod_sub_le ℓ k
    have h0 : 0 ≤ |s| ^ (ℓ - k) := zpow_nonneg (abs_nonneg _) _
    calc |∏ i ∈ range k, ((ℓ : ℝ) - i)| * |s| ^ (ℓ - k) * (|a ℓ| * ‖𝔈 1‖)
        ≤ (|(ℓ : ℝ)| + k) ^ k * |s| ^ (ℓ - k) * (|a ℓ| * ‖𝔈 1‖) := by gcongr
      _ = _ := by ring
  have key := iteratedDerivWithin_tsum (f := g) m hA ht
    (fun s hs => by
      refine Summable.of_norm_bounded ((ha |s| hs.1 hs.2).mul_right ‖𝔈 1‖) fun ℓ => ?_
      simp only [g, norm_smul, Real.norm_eq_abs, abs_zpow]
      exact le_of_eq (by ring))
    (fun k _ _ => by
      refine SummableLocallyUniformlyOn_of_locally_bounded hA fun K hK hKc => ?_
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · exact ⟨0, summable_zero, fun _ _ h => absurd h (Set.notMem_empty _)⟩
      obtain ⟨t₁, ht₁, hmin⟩ := hKc.exists_isMinOn hKne continuous_abs.continuousOn
      obtain ⟨t₂, ht₂, hmax⟩ := hKc.exists_isMaxOn hKne continuous_abs.continuousOn
      have h1 := hK ht₁
      have h2 := hK ht₂
      have hu₁ : 0 < |t₁| := lt_of_le_of_lt hr₁ h1.1
      have hW := ((summable_abs_mul_pow_mul_zpow hr₁ ha k h1.1 h1.2).mul_right
        (|t₁| ^ (-(k : ℤ)))).add ((summable_abs_mul_pow_mul_zpow hr₁ ha k h2.1 h2.2).mul_right
        (|t₂| ^ (-(k : ℤ))))
      refine ⟨_, hW.mul_right ‖𝔈 (1 : EuclideanCliffordAlgebra n)‖, fun ℓ s hs => ?_⟩
      rw [hgw ℓ k (hK hs)]
      refine (hnorm ℓ k s).trans ?_
      have hs1 : |t₁| ≤ |s| := isMinOn_iff.1 hmin s hs
      have hs2 : |s| ≤ |t₂| := isMaxOn_iff.1 hmax s hs
      have hu₂ : 0 < |t₂| := lt_of_lt_of_le hu₁ (hs1.trans hs2)
      have hz := zpow_abs_le_add hu₁ hs1 hs2 (ℓ - k)
      rw [sub_eq_add_neg, zpow_add₀ hu₁.ne', zpow_add₀ hu₂.ne'] at hz
      have e : |s| ^ (ℓ - (k : ℤ)) = |s| ^ (ℓ + -(k : ℤ)) := by rw [sub_eq_add_neg]
      calc |a ℓ| * (|(ℓ : ℝ)| + k) ^ k * |s| ^ (ℓ - (k : ℤ)) * ‖𝔈 1‖
          ≤ |a ℓ| * (|(ℓ : ℝ)| + k) ^ k *
            (|t₁| ^ ℓ * |t₁| ^ (-(k : ℤ)) + |t₂| ^ ℓ * |t₂| ^ (-(k : ℤ))) * ‖𝔈 1‖ := by
            rw [e]; gcongr
        _ = _ := by ring)
    (fun ℓ k r _ hr => by
      refine ((((differentiableAt_zpow (m := ℓ - k)).2 (Or.inl (hA0 r hr))).const_mul
        (∏ i ∈ range k, ((ℓ : ℝ) - i))).smul_const (a ℓ • 𝔈 1)).congr_of_eventuallyEq ?_
      filter_upwards [hA.mem_nhds hr] with s hs using hgw ℓ k hs)
  rw [← iteratedDerivWithin_of_isOpen_eq_iterate hA ht, key]
  refine tsum_congr fun ℓ => ?_
  rw [iteratedDerivWithin_of_isOpen_eq_iterate hA ht, hg ℓ m t (hA0 t ht),
    iterate_deriv_zpow_smul ℓ m _ (hA0 t ht), smul_comm]

/-- **Theorem 4.7 on Laurent series, in the source's form** [DDG23, Theorem 4.7, p. 12]: for
`f(t) = ∑_{ℓ∈ℤ} a_ℓ tˡ` absolutely convergent on `r₁ < |t| < r₂`, `0 ≤ r₁`, real `a_ℓ`, and `t₀` in
that annulus, near `(t₀, 0)`, `τₙ[f] = ∑_ℓ a_ℓ τₙ[xˡ] = λₙ/(n−1)! GCK[∂^{n−1} f]`, in coordinates. -/
theorem hasSum_fueterSceQianPow_laurent_iterate_deriv (hn : n ≠ 0) {a : ℤ → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (ha : ∀ s, r₁ < s → s < r₂ → Summable fun ℓ => |a ℓ| * s ^ ℓ) {t₀ : ℝ}
    (ht₀ : t₀ ≠ 0) (h₁ : r₁ < |t₀|) (h₂ : |t₀| < r₂) :
    ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => 𝔈 (a ℓ • fueterSceQianPow n ℓ p))
        (𝔈 ((qianLambda n / (n - 1)!) • generalizedCKAnalytic
          (deriv^[n - 1] fun s => ∑' ℓ, a ℓ • (s ^ ℓ • 𝔈 (1 : EuclideanCliffordAlgebra n))) p)) := by
  obtain ⟨ε, hε, h⟩ := hasSum_fueterSceQianPow_laurent hn hr₁ ha ht₀ h₁ h₂
  set ε' := min ε (min (r₂ - |t₀|) (|t₀| - r₁))
  have hε' : 0 < ε' := lt_min hε (lt_min (by linarith) (by linarith))
  refine ⟨ε', hε', fun p hp => ?_⟩
  have hp' : |p.1 - t₀| + euclideanNorm p.2 < ε' := hp
  have hpε : p ∈ laurentDomain n t₀ ε := lt_of_lt_of_le hp' (min_le_left _ _)
  have hp1 : |p.1 - t₀| < ε' := lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _)) hp'
  have hA : p.1 ∈ laurentAnnulus r₁ r₂ := by
    have hm₂ : ε' ≤ r₂ - |t₀| := (min_le_right _ _).trans (min_le_left _ _)
    have hm₁ : ε' ≤ |t₀| - r₁ := (min_le_right _ _).trans (min_le_right _ _)
    have e1 := abs_sub_abs_le_abs_sub p.1 t₀
    have e2 := abs_sub_abs_le_abs_sub t₀ p.1
    rw [abs_sub_comm] at e2
    exact ⟨by linarith, by linarith⟩
  convert h p hpε using 3
  refine generalizedCKAnalytic_congr ?_
  filter_upwards [(isOpen_laurentAnnulus r₁ r₂).mem_nhds hA] with s hs
  exact iterate_deriv_tsum_zpow_smul hr₁ ha (n - 1) hs

/-! ## Corollary 4.9 in every dimension -/

/-- **The Fueter–Sce–Qian map on `x^{n−1+k}`, every dimension** [DDG23, Corollary 4.9, p. 14], `n ≥ 1`:
off the origin, `τₙ[x^{n−1+k}] = λₙ/(n − 1)! · (n − 1 + k)!/k! Q_k`, the right-hand side of
Theorem 4.4 being `P^{(k)} = I[P^{(−(k+1))}]`. -/
theorem fueterSceQianPow_eq_smul_ckAppellPolynomial (hn : n ≠ 0) (k : ℕ)
    {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    fueterSceQianPow n ((n - 1 + k : ℕ) : ℤ) p =
      (qianLambda n / (n - 1)! * ((n - 1 + k)! / k ! : ℝ)) •
        ckRealize n (ckAppellPolynomial n k) p := by
  have h0 : ¬ (((n - 1 + k : ℕ) : ℤ) < 0) := by omega
  have h1 : ¬ (((n - 1 + k : ℕ) : ℤ) ≤ (n : ℤ) - 2) := by omega
  have h2 : ((n - 1 + k : ℕ) : ℤ) + 1 - n = (k : ℤ) := by omega
  have h := eqOn_ckInversion_iterate_ckCauchyKernel_global hn k (show p ∈ {p | p ≠ 0} from hp)
  simp only [fueterSceQianPow, h0, h1, ↓reduceIte, h2]
  change monogenicMonomialPos n k p = _
  simp only [ckInversion] at h
  simp only [monogenicMonomialPos, monogenicMonomialNeg, ckInversion, Pi.smul_apply,
    mul_smul_comm, h, smul_smul]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hprod := neg_one_pow_mul_prod_neg_sub m k
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  push_cast at hprod ⊢
  rw [show ((-1 : ℝ) ^ k * qianLambda (m + 1) / k !) *
      ∏ i ∈ Finset.range k, (-((m : ℝ) + 1) - i) =
      qianLambda (m + 1) / k ! * ((-1) ^ k * ∏ i ∈ Finset.range k, (-((m : ℝ) + 1) - i)) by ring,
    hprod]
  field_simp

end CliffordAnalysis
