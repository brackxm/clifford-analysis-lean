/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Classical.ClassicalLaws
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Combinatorics.Derangements.Exponential
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# The discrete classical laws

The Poisson, geometric, binomial and negative binomial laws, their moments and convolutions, and
their mixtures over the gamma and Beta laws:

* `measureReal_geometricMeasure_Ici`, `measureReal_geometricMeasure_Ici_add`,
  `eq_geometricMeasure_of_memoryless` — **the geometric laws are the memoryless laws on `ℕ`**:
  `Geom(p){k ≥ n} = (1 − p)ⁿ`, and a probability measure on `ℕ` with
  `μ{k ≥ m + n} = μ{k ≥ m} μ{k ≥ n}` is geometric.
* `hasSum_descFactorial_poissonMeasure`, `integral_descFactorial_poissonMeasure`,
  `integral_id_poissonMeasure` — **the factorial moments of the Poisson law**
  `E[N(N − 1)⋯(N − k + 1)] = rᵏ`, so `Po(r)` has mean and variance `r`.
* `hasSum_descFactorial_geometricMeasure`, `integral_descFactorial_geometricMeasure`,
  `integral_id_geometricMeasure` — **the factorial moments of the geometric law**
  `k! ((1 − p)/p)ᵏ`, so `Geom(p)` has mean `(1 − p)/p` and variance `(1 − p)/p²`.
* `measureReal_geometricMeasure_even` — **a geometric count is even with probability `1/(2 − p)`**.
* `measureReal_prod_geometricMeasure_eq` — **two independent geometric counts tie with probability
  `p/(2 − p)`**.
* `integral_descFactorial_binomial`, `variance_binomial` — **the factorial moments of the binomial
  law** `n(n − 1)⋯(n − k + 1) pᵏ`, so `Bin(n, p)` has variance `np(1 − p)`.
* `measureReal_prod_binomial_eq`, `measureReal_prod_binomial_half_eq` — **the tie of two binomial
  counts**, `P(X = Y) = ∑_{k ≤ n} (C(n, k) pᵏ (1 − p)ⁿ⁻ᵏ)²`, so `C(2n, n)/4ⁿ` for `p = ½`.
* `measureReal_binomial_even` — **a binomial count is even with probability `(1 + (1 − 2p)ⁿ)/2`**,
  by averaging the expansions of `((1 − p) ± p)ⁿ`.
* `integral_inv_succ_poissonMeasure`, `integral_inv_succ_binomial`, `integral_inv_succ_geometricMeasure`
  — **the inverse moments** `E[1/(N + 1)] = (1 − e^{−r})/r` for `N ~ Po(r)`,
  `(1 − (1 − p)ⁿ⁺¹)/((n + 1) p)` for `N ~ Bin(n, p)` and `−p log p/(1 − p)` for `N ~ Geom(p)`.
* `card_powersetCard_card_inter_eq`, `sum_card_inter_powersetCard_mul` — **the hypergeometric law**:
  `C(K, k) C(N − K, n − k)` of the `n`-subsets of an `N`-set meet a given `K`-subset in `k` points,
  `k ≤ n`, and they meet it in `nK/N` points on average; `sum_card_inter_sq_powersetCard`,
  `variance_card_inter_powersetCard` — with variance `nK(N − K)(N − n)/(N²(N − 1))`, `2 ≤ n ≤ N`.
* `sum_smul_binomial_eq_poissonMeasure` — **the thinning of the Poisson law**:
  `∑ₙ Po(r){n} Bin(n, p) = Po(pr)`.
* `charFun_map_cast_binomial`, `binomial_conv_binomial` — the characteristic function
  `(1 − p + p e^{it})ⁿ` of `Bin(n, p)`, so **`Bin(m, p) ∗ Bin(n, p) = Bin(m + n, p)`**.
* `charFun_map_cast_geometricMeasure` — the characteristic function `p/(1 − (1 − p) e^{it})` of
  `Geom(p)`.
* `integral_mul_exp_neg_expMeasure`, `integral_poisson_expMeasure` — **a Poisson count with an
  exponential rate is geometric**: `∫ e^{−λ} λⁿ/n! dExp(r)(λ) = Geom(r/(1 + r)){n}`.
* `integral_mul_exp_neg_gammaMeasure`, `integral_poisson_gammaMeasure` — **a Poisson count with a
  gamma rate is negative binomial**:
  `∫ e^{−λ} λⁿ/n! dΓ(a, r)(λ) = Γ(a + n)/(Γ(a) n!) (r/(1 + r))ᵃ (1/(1 + r))ⁿ`.
* `integral_binomial_betaMeasure` — **the beta-binomial law**
  `∫ Bin(n, x){k} dBeta(a, b)(x) = C(n, k) B(a + k, b + n − k)/B(a, b)`; for a uniform parameter it
  is uniform on `{0, …, n}` (`integral_binomial_uniform`).
* `measureReal_poissonMeasure_gt_le` — **the Chernoff bound for the Poisson tail**
  `Po(λ){k > n} ≤ e^{−λ} (eλ/(n + 1))ⁿ⁺¹`, `0 < λ ≤ n + 1`, and the same bound for `Po(λ){k ≤ n}`,
  `λ ≥ n + 1` (`measureReal_poissonMeasure_le_le`).
* `integral_exp_mul_poissonMeasure`, `poissonMeasure_real_singleton_succ` — the moment generating
  function `E e^{sN} = e^{r(e^s − 1)}` of `Po(r)`, and `Po(r){k + 1} = r/(k + 1) · Po(r){k}`.
* `measureReal_poissonMeasure_even` — **a Poisson count is even with probability
  `(1 + e^{−2r})/2`**, `e^{−r} cosh r` by the even part of the exponential series.
* `conv_singleton_nat`, `conv_real_singleton_nat`, `iterate_conv_geometricMeasure_real_singleton` —
  `(μ ∗ ν){n} = ∑_{i+j=n} μ{i} ν{j}` on `ℕ`, so **the `(k + 1)`-fold convolution of `Geom(p)` is
  negative binomial**, with atoms `C(n + k, k) p^{k+1} (1 − p)ⁿ`, by the hockey-stick identity.
* `integral_poisson_gammaMeasure_nat` — the two negative binomial laws agree: a Poisson count with a
  `Γ(k + 1, r)` rate has the law of `Geom(r/(1 + r))^{∗(k+1)}`.
* `poissonMeasure_mul_eq_binomial` — **Poisson counts conditioned on their sum are binomial**:
  `Po(r₁){k} Po(r₂){n − k} = Po(r₁ + r₂){n} Bin(n, r₁/(r₁ + r₂)){k}`, `k ≤ n`.
* `map_sub_restrict_geometricMeasure`, `setIntegral_Ici_id_geometricMeasure` — **the residual life**:
  given `N ≥ m`, `N − m ~ Geom(p)`, so `E[N | N ≥ m] = m + (1 − p)/p`.
* `map_min_prod_geometricMeasure` — the minimum of two independent `Geom(p)` variables is
  `Geom(1 − (1 − p)²)`.
* `integral_exp_mul_binomial`, `one_sub_add_mul_exp_le`, `measureReal_binomial_ge_le` — the moment
  generating function `(1 − p + p eᵗ)ⁿ` of `Bin(n, p)`, Hoeffding's lemma `1 − p + p eᵗ ≤ e^{pt + t²/8}`,
  and **Hoeffding's inequality** `Bin(n, p){k ≥ np + s} ≤ e^{−2s²/n}`.
* `measureReal_binomial_le_le`, `measureReal_binomial_abs_sub_ge_le` — the lower tail
  `Bin(n, p){k ≤ np − s} ≤ e^{−2s²/n}` and the two-sided bound `Bin(n, p){|k − np| ≥ s} ≤ 2e^{−2s²/n}`.
* `measureReal_binomial_ge_mul_le` — **the multiplicative Chernoff bound**
  `Bin(n, p){k ≥ (1 + δ)np} ≤ (e^δ/(1 + δ)^{1+δ})^{np}`, and `Bin(n, p){k ≤ (1 − δ)np} ≤
  (e^{−δ}/(1 − δ)^{1−δ})^{np}`, `0 ≤ δ < 1` (`measureReal_binomial_le_mul_le`).
* `couponProb`, `integral_coupon_collector` — **the coupon collector**: the time
  `T = ∑_{i < n} (1 + Gᵢ)`, `Gᵢ ~ Geom((n − i)/n)` independent, has mean `n (1 + 1/2 + ⋯ + 1/n)`.
* `card_perm_apply_eq_self`, `sum_card_fixedPoints_perm` — **a random permutation has one fixed point
  on average**: `(n − 1)!` permutations fix a given point, by `σ ↦ swap i j σ`, so
  `(1/n!) ∑_σ #{i : σ i = i} = 1`; `card_perm_apply_eq_self_two`, `sum_card_fixedPoints_sq_perm` —
  `(n − 2)!` permutations fix two given points, so `(1/n!) ∑_σ #{i : σ i = i}² = 2` and the number
  of fixed points has **variance `1`** for `n ≥ 2`.
* `card_forall_apply_ne_self`, `card_forall_apply_ne`, `tendsto_card_forall_apply_ne_self_div`,
  `sum_card_forall_apply_ne` — **random maps**: `(n − 1)ⁿ` of the `nⁿ` maps `Fin n → Fin n` have no
  fixed point, a proportion `(1 − 1/n)ⁿ → 1/e`, and as many miss a given point, so `n` balls in `n`
  boxes leave on average `n (1 − 1/n)ⁿ` boxes empty; `card_not_surjective_div_pow_le` — and `m` draws of
  `n` coupons miss one with probability `≤ n e^{−m/n}`, by the union bound; `card_surjective_eq_sum`,
  `sum_neg_one_pow_choose_mul_pow_eq_zero` — exactly, `∑_{k ≤ n} (−1)ᵏ C(n, k) (n − k)ᵐ` maps are onto,
  a sum that vanishes for `m < n` and is `n!` for `m = n` (`sum_neg_one_pow_choose_mul_pow_self`).
* `card_apply_eq_apply`, `sum_card_collisions` — **the mean number of shared birthdays**: the pairs
  `i < j` with `f i = f j` total `C(m, 2) n^{m−1}` over the maps `Fin m → Fin n`, so `C(m, 2)/n` on
  average.
* `card_card_apply_eq_apply_eq`, `card_card_preimage_eq`, `card_card_preimage_eq_div` — a random map
  `Fin m → Fin n` agrees with a given one at `k` points for `C(m, k) (n − 1)^{m−k}` maps, so **the load
  of a box is `Bin(m, 1/n)`**.
* `card_card_fixedPoints_eq` — **the fixed points of a random map are binomial**: `C(n, k) (n − 1)ⁿ⁻ᵏ`
  maps `Fin n → Fin n` have exactly `k` fixed points, the proportion `Bin(n, 1/n){k}`.
* `card_perm_card_fixedPoints_eq`, `tendsto_card_perm_card_fixedPoints_eq_div` — **the rencontres
  numbers**: `C(n, k) Dₙ₋ₖ` permutations of `Fin n` have exactly `k` fixed points, `Dₘ` the number
  of derangements, so the fixed points of a random permutation tend to `Po(1)`: the proportion
  tends to `e^{−1}/k!`.
* `card_perm_cycleType_singleton_div` — **a random permutation is a single `k`-cycle** with
  probability `1/(k (n − k)!)`, so cyclic with probability `1/n`.
* `card_perm_forall_mem_apply_eq`, `card_perm_mem_cycleFactorsFinset`,
  `sum_card_cycleFactorsFinset_card_support_eq_mul`, `sum_card_cycleFactorsFinset_perm`,
  `sum_card_cycles_perm` — **the cycles of a random permutation**: `(n − #T)!` permutations fix a set
  `T` pointwise, a `k`-cycle is a cycle of `(n − k)!` permutations, so there are `1/k` cycles of
  length `k` on average, `2 ≤ k ≤ n`, and `Hₙ = 1 + 1/2 + ⋯ + 1/n` cycles in all, fixed points
  included; `card_perm_card_support_cycleOf_eq`, `card_perm_card_support_cycleOf_eq_div` — **the
  cycle through a given point has a uniform length**: `(n − 1)!` permutations put it on a cycle
  with `k` points, `2 ≤ k ≤ n`, as many as fix it; `card_perm_sameCycle_mul_two` — so **two given
  points share a cycle with probability `½`**; `pow_apply_eq_self_iff_dvd`, `card_perm_pow_apply_eq_self`,
  `sum_card_fixedPoints_pow_perm`, `sum_card_fixedPoints_pow_perm_eq_card_divisors` — and **`σᵏ` has
  `d(k)` fixed points on average**, `1 ≤ k ≤ n`, a point being fixed by `σᵏ` when the length of its
  cycle divides `k`.
* `card_perm_exists_long_cycle_div`, `one_sub_sum_Ioc_fifty_hundred_gt` — **the hundred prisoners**:
  a random permutation of `n ≥ 2` points has a cycle longer than `n/2` with probability
  `∑_{n/2 < k ≤ n} 1/k`, so `100` prisoners following their cycles all succeed with probability
  `1 − ∑_{50 < k ≤ 100} 1/k > 3/10`; `tendsto_sum_Ioc_inv`, `tendsto_sum_Ioc_half_inv`,
  `tendsto_card_perm_exists_long_cycle_div` — as `n → ∞` the long cycle has probability `→ log 2`,
  through the harmonic tails `∑_{aₙ < k ≤ bₙ} 1/k → −log c` for `aₙ/bₙ → c > 0`, from
  `Hₘ − log m → γ`, so the prisoners succeed with probability `→ 1 − log 2`.
* `card_perm_lt_mul_two`, `sum_card_inversions_perm` — **a random permutation has `n(n − 1)/4`
  inversions on average**: `σ ↦ σ swap i j` exchanges `{σ j < σ i}` and `{σ i < σ j}`, so each of
  the `C(n, 2)` pairs is inverted by `n!/2` permutations.
* `sum_card_descents_perm` — **a random permutation of `n + 1` points has `n/2` descents on
  average**, each `σ(i + 1) < σ i` holding for half of the permutations.
* `card_perm_record_mul`, `sum_card_records_perm` — **a random permutation has `1 + 1/2 + ⋯ + 1/n`
  records on average**: the maximum of `σ` on `{0, …, k}` sits at each position for `n!/(k + 1)`
  permutations, by `σ ↦ σ swap k m`; `card_perm_record_record_mul`, `variance_card_records_perm` — two
  positions `i < k` are both records for `n!/((i + 1)(k + 1))` permutations, so the records have
  **variance `∑_{k ≤ n} 1/k − ∑_{k ≤ n} 1/k²`**.
* `sub_eq_pow_mul_sub_of_sub_eq_mul_sub`, `eq_add_mul_sum_pow_of_sub_eq_mul_sub`,
  `eq_div_of_gamblers_ruin`, `eq_div_of_gamblers_ruin_of_ne`, `eq_mul_sub_of_gamblers_ruin_duration`,
  `eq_sub_of_gamblers_ruin_duration_of_ne` — **the gambler's ruin**: the first-step equations force
  the probability `k/N` of reaching `N` before `0` from `k` in the fair game,
  `(1 − (q/p)ᵏ)/(1 − (q/p)ᴺ)` in the biased one, and the mean duration `k(N − k)` of the fair game,
  `k/(q − p) − N/(q − p) · (1 − (q/p)ᵏ)/(1 − (q/p)ᴺ)` of the biased one, increments in geometric
  progression.
* `card_perm_argmax_mul`, `card_perm_argmax_argmax_mul`, `card_perm_secretary_div`,
  `tendsto_card_perm_secretary_div`, `tendsto_card_perm_secretary_div_exp` — **the secretary
  problem**: rejecting the first `r ≥ 1` of `n` candidates in random order and then accepting the
  first better than all before, one hires the best with probability `(r/n) ∑_{r ≤ m < n} 1/m`, the
  best sitting at `m ≥ r` and the best of the first `m` among the first `r`, the position of a
  maximum being uniform; with `r/n → x > 0` this tends to `−x log x`, so to `1/e` for the cutoff
  `⌊n/e⌋ + 1`.
* `card_filter_eq_true_add_card_filter_eq_false`, `card_filter_card_eq_true`, `polyaUrnProb`,
  `polyaUrnProb_eq`,
  `sum_polyaUrnProb_card_eq`, `polyaUrnProb_eq_integral` — **Pólya's urn**: from one red and one
  blue ball, each drawn ball returned with another of its colour, `k` red and `n − k` blue draws in
  any order have probability `k! (n − k)!/(n + 1)!`, so the number of red draws is uniform on
  `{0, …, n}`, and the draws are independent tosses of a coin of uniform bias,
  `P(f) = ∫ x^k (1 − x)^{n−k} dBeta(1, 1)(x)`.
* `eq_harmonic_of_quicksort`, `tendsto_quicksort_div` — **the comparisons of quicksort**: the
  first-pivot equations `C₀ = 0`, `Cₙ = n − 1 + (2/n) ∑_{k < n} Cₖ` force `Cₙ = 2(n + 1)Hₙ − 4n`,
  so `Cₙ ~ 2n log n`.
* `sum_binomial_tail_succ`, `eq_sum_binomial_of_problem_of_points`, `problem_of_points_two_three` —
  **the problem of points**: the next-round equations for the chance `W(a, b)` of winning an
  interrupted game, needing `a` wins against `b`, force `W(a, b) = P(Bin(a + b − 1, p) ≥ a)`, as if
  all remaining rounds were played, the binomial tail obeying the same equations by the first
  trial; so `11/16` for `2` wins against `3` in a fair game; `sum_choose_mul_pow_eq_sum_binomial` —
  Pascal's negative binomial form `∑_{k ≤ b} C(a + k, k) p^{a+1} qᵏ`, the last round won, solves the
  same equations, so agrees with Fermat's.
* `sum_sup_powersetCard_Icc`, `sum_sup_powersetCard_Icc_div` — **the German tank problem**: the
  largest of `k + 1 ≤ N` serial numbers drawn at random from `{1, …, N}` has mean
  `(k + 1)(N + 1)/(k + 2)`, so `(k + 2)/(k + 1) · M − 1` estimates `N` without bias.
* `eq_choose_div_of_ehrenfest`, `ehrenfest_choose_div` — **the Ehrenfest urn**: the stationary law
  of `N` balls moving one at a time, at random, between two urns is `Bin(N, 1/2)`, the balance
  equations forcing detailed balance `w(k + 1)(k + 1) = w(k)(N − k)`.
* `sum_choose_add_div_two_pow`, `sum_mul_choose_add_div_two_pow`, `choose_sub_div_two_pow_reflect`,
  `sum_banach_matchbox`, `sum_mul_banach_matchbox` — **Banach's matchbox problem**: with two boxes
  of `N` matches used at random, the other box holds `k` matches when one is first found empty with
  probability `C(2N − k, N)/2^{2N − k}`, a law since `∑_{j ≤ N} C(N + j, j)/2ʲ = 2ᴺ`, of mean
  `(2N + 1) C(2N, N)/4ᴺ − 1`.
* `sum_range_sub_mul_choose_mul_pow`, `integral_abs_sub_binomial`, `integral_abs_sub_binomial_half` —
  **de Moivre's mean absolute deviation**: `E|X − Np| = 2ν C(N, ν) p^ν (1 − p)^{N+1−ν}` for
  `X ~ Bin(N, p)` and `ν − 1 ≤ Np ≤ ν`, the partial sums of `(k − Np) P(X = k)` telescoping; so
  `E|S₂ₙ| = 2n C(2n, n)/4ⁿ` for the simple random walk.
* `card_perm_lt_lt_mul_three`, `sum_card_peaks_perm` — **a random permutation of `n + 2` points
  has `n/3` peaks on average**, the largest of three positions being equally likely at each.
* `ballotLead`, `ballotLead_snoc_of_le`, `ballotLead_snoc_succ`, `ballotLead_self`,
  `card_filter_snoc_eq_true`, `BallotLeads`, `ballotLeads_snoc_iff`, `card_ballotLeads_succ`,
  `card_ballotLeads_mul`, `card_ballotLeads_div` — **Bertrand's ballot theorem**: with `a` votes for
  the first candidate and `b < a` for the second, counted in a random order, the first is strictly
  ahead throughout with probability `(a − b)/(a + b)`; by the last vote, the counts obey
  `N_{n+1}(a) = N_n(a − 1) + N_n(a)` when `n + 1 < 2a`.
* `ballotLead_succ`, `ballotLead_not`, `ballotLeads_or_of_ne_zero`, `sum_range_two_mul_sub_mul_choose`,
  `two_mul_card_ballotLeads`, `card_ballotLead_ne_zero` — **no return to the origin**: of the `4ⁿ`
  paths of `2n ≥ 2` fair steps, `C(2n, n)/2` stay positive and `C(2n, n)` never return to `0`, so the
  simple random walk avoids `0` up to time `2n` with probability `C(2n, n)/4ⁿ = P(S₂ₙ = 0)`.
* `ballotLead_append`, `card_ballotLead_last_zero`, `card_ballotLead_last_zero_div` — **the discrete
  arcsine law**: the last visit to `0` of a walk of `2k + 2m` fair steps is at time `2k` with
  probability `u₂ₖ u₂ₘ`, a path back at `0` followed by one that never returns.
* `ballotLead_cons`, `card_ballotLead_nonneg_mul` — **the weak ballot theorem**: with `a` votes for
  the first candidate and `b ≤ a` for the second, the first is never behind with probability
  `(a − b + 1)/(a + 1)`, a first vote for the first candidate in front making the lead strictly
  positive.
* `ballotLead_succ_le`, `exists_first_ballotLead_eq`, `reflectAfter`, `ballotLead_reflectAfter_of_le`,
  `ballotLead_reflectAfter`, `reflectAfter_reflectAfter`, `card_exists_ballotLead_ge` — **the
  reflection principle**: for a level `a ≥ 1`, `P(max_{k ≤ n} S_k ≥ a) = P(S_n ≥ a) + P(S_n > a)`,
  reversing the steps after the first passage at `a` exchanging the paths ending below `a` with
  those ending above; `card_max_ballotLead_eq` — so the maximum has the law
  `P(max_{k ≤ n} S_k = r) = P(S_n = r) + P(S_n = r + 1)`, `r ≥ 1`.
* `card_filter_append_eq`, `even_ballotLead_add`, `ballotLead_castAdd`, `card_first_return_mul` —
  **the first return to the origin**: the walk first returns to `0` at time `2m` with probability
  `u₂ₘ/(2m − 1)`, `u₂ₘ = C(2m, m)/4ᵐ`, the paths avoiding `0` up to `2m − 2` either returning at `2m`
  or avoiding it up to `2m`, odd times never at `0`.
* `card_image_eq`, `card_card_sdiff_image_eq` — the maps `Fin m → Fin n` missing exactly `j` values
  number `C(n, j)` times the surjections `Fin m → Fin (n − j)`.
* `ballotLead_comp_rev`, `card_first_passage_mul` — **the hitting time theorem**: the walk first
  reaches `a ≥ 1` at time `n` with probability `(a/n) P(S_n = a)`, the time-reversed path staying
  strictly positive.

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real ProbabilityTheory Filter Topology Set Complex Polynomial
open scoped NNReal Nat ENNReal

namespace CliffordAnalysis

/-- The tail of the geometric law: `P(N ≥ n) = (1 − p)ⁿ` for `N ~ Geom(p)`, `p ≠ 0`. -/
theorem measureReal_geometricMeasure_Ici {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    (geometricMeasure p).real (Ici n) = (1 - p) ^ n := by
  induction n with
  | zero => simp [show Ici (0 : ℕ) = univ from by ext; simp]
  | succ n ih =>
    have e : Ici n = {n} ∪ Ici (n + 1) := by ext k; simp; omega
    rw [e, measureReal_union (Set.disjoint_singleton_left.2 (by simp)) measurableSet_Ici,
      geometricMeasure_real_singleton hp] at ih
    linear_combination ih

/-- **The geometric law is memoryless**: `P(N ≥ m + n) = P(N ≥ m) P(N ≥ n)`. -/
theorem measureReal_geometricMeasure_Ici_add {p : unitInterval} (hp : p ≠ 0) (m n : ℕ) :
    (geometricMeasure p).real (Ici (m + n)) =
      (geometricMeasure p).real (Ici m) * (geometricMeasure p).real (Ici n) := by
  simp only [measureReal_geometricMeasure_Ici hp, pow_add]

/-- **The geometric laws are the memoryless laws on `ℕ`**: a probability measure on `ℕ` with
`μ{k ≥ m + n} = μ{k ≥ m} μ{k ≥ n}` is `Geom(p)` for some `p ≠ 0`, as `μ{k ≥ n} = qⁿ` with
`q = μ{k ≥ 1} < 1`. -/
theorem eq_geometricMeasure_of_memoryless (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h : ∀ m n : ℕ, μ.real (Ici (m + n)) = μ.real (Ici m) * μ.real (Ici n)) :
    ∃ p : unitInterval, p ≠ 0 ∧ μ = geometricMeasure p := by
  set q := μ.real (Ici 1)
  have hG : ∀ n : ℕ, μ.real (Ici n) = q ^ n := by
    intro n
    induction n with
    | zero => simp [show Ici (0 : ℕ) = univ from by ext; simp]
    | succ n ih => rw [h n 1, ih, pow_succ]
  have hs : ∀ n : ℕ, μ.real {n} = q ^ n * (1 - q) := by
    intro n
    have e : Ici n = {n} ∪ Ici (n + 1) := by ext k; simp; omega
    have := hG n
    rw [e, measureReal_union (Set.disjoint_singleton_left.2 (by simp)) measurableSet_Ici,
      hG (n + 1)] at this
    linear_combination this
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1' : q ≤ 1 := measureReal_le_one
  have hq1 : q < 1 := by
    refine lt_of_le_of_ne hq1' fun hq => IsProbabilityMeasure.ne_zero μ ?_
    refine Measure.ext_iff_singleton.2 fun n => ?_
    have := hs n
    rw [hq, sub_self, mul_zero] at this
    rw [Measure.coe_zero, Pi.zero_apply]
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 this
  set p : unitInterval := ⟨1 - q, by linarith, by linarith⟩
  have hp : p ≠ 0 := fun h0 => by
    have : (1 : ℝ) - q = 0 := congrArg Subtype.val h0
    linarith
  refine ⟨p, hp, Measure.ext_iff_singleton.2 fun n => ?_⟩
  rw [geometricMeasure_singleton hp, ← ENNReal.ofReal_toReal (measure_ne_top μ {n})]
  congr 1
  change μ.real {n} = (1 - (1 - q)) ^ n * (1 - q)
  rw [hs]
  ring

/-- The series of the factorial moments of the Poisson law:
`∑ₙ e^{−r} rⁿ/n! · n(n − 1)⋯(n − k + 1) = rᵏ`. -/
theorem hasSum_descFactorial_poissonMeasure (r : ℝ≥0) (k : ℕ) :
    HasSum (fun n : ℕ => rexp (-r) * (r : ℝ) ^ n / (n ! : ℝ) * (n.descFactorial k : ℝ))
      ((r : ℝ) ^ k) := by
  rw [← hasSum_nat_add_iff' k]
  have h0 : ∑ i ∈ Finset.range k, rexp (-r) * (r : ℝ) ^ i / (i ! : ℝ) * (i.descFactorial k : ℝ)
      = 0 := Finset.sum_eq_zero fun i hi => by
    rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hi)]
    simp
  rw [h0, sub_zero]
  convert (hasSum_one_poissonMeasure r).mul_left ((r : ℝ) ^ k) using 1
  · funext n
    have hf := Nat.factorial_mul_descFactorial (n := n + k) (k := k) (by omega)
    rw [Nat.add_sub_cancel] at hf
    have hn : (n ! : ℝ) ≠ 0 := by positivity
    rw [← hf]
    push_cast
    field_simp
    ring
  · ring

/-- **The factorial moments of the Poisson law**: `E[N(N − 1)⋯(N − k + 1)] = rᵏ` for
`N ~ Po(r)`. -/
theorem integral_descFactorial_poissonMeasure (r : ℝ≥0) (k : ℕ) :
    ∫ n, (n.descFactorial k : ℝ) ∂(poissonMeasure r) = (r : ℝ) ^ k := by
  rw [integral_poissonMeasure]
  simpa only [smul_eq_mul] using (hasSum_descFactorial_poissonMeasure r k).tsum_eq

/-- The mean and the variance of the Poisson law: `E N = r` and `Var N = r` for `N ~ Po(r)`. -/
theorem integral_id_poissonMeasure (r : ℝ≥0) :
    ∫ n, (n : ℝ) ∂(poissonMeasure r) = r ∧
      ∫ n, (n : ℝ) ^ 2 ∂(poissonMeasure r) - (∫ n, (n : ℝ) ∂(poissonMeasure r)) ^ 2 = r := by
  have h1 := integral_descFactorial_poissonMeasure r 1
  have h2 := integral_descFactorial_poissonMeasure r 2
  simp only [Nat.descFactorial_one, pow_one] at h1
  have e : ∀ n : ℕ, (n : ℝ) ^ 2 = (n.descFactorial 2 : ℝ) + n := fun n => by
    rcases n with _ | n
    · simp
    · rw [Nat.descFactorial_succ, Nat.descFactorial_one]
      push_cast
      ring
  have hint : ∀ k : ℕ, Integrable (fun n : ℕ => (n.descFactorial k : ℝ)) (poissonMeasure r) :=
    fun k => integrable_poissonMeasure_iff.2
      ((hasSum_descFactorial_poissonMeasure r k).summable.congr fun n => by rw [Real.norm_natCast])
  simp_rw [e]
  rw [integral_add (hint 2) (by simpa using hint 1), h1, h2]
  constructor
  · rfl
  · ring

/-- The series of the factorial moments of the geometric law:
`∑ₙ (1 − p)ⁿ p · n(n − 1)⋯(n − k + 1) = k! ((1 − p)/p)ᵏ`. -/
theorem hasSum_descFactorial_geometricMeasure {p : unitInterval} (hp : p ≠ 0) (k : ℕ) :
    HasSum (fun n : ℕ => (1 - (p : ℝ)) ^ n * p * (n.descFactorial k : ℝ))
      ((k ! : ℝ) * ((1 - p) / p) ^ k) := by
  have hp0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (Ne.symm fun h => hp (Subtype.ext h))
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hq : ‖(1 - (p : ℝ))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  rw [← hasSum_nat_add_iff' k]
  have h0 : ∑ i ∈ Finset.range k, (1 - (p : ℝ)) ^ i * p * (i.descFactorial k : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hi)]
      simp
  rw [h0, sub_zero]
  convert (hasSum_choose_mul_geometric_of_norm_lt_one k hq).mul_left
    ((p : ℝ) * k ! * (1 - p) ^ k) using 1
  · funext n
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  · rw [sub_sub_cancel, div_pow, pow_succ]
    field_simp

/-- **The factorial moments of the geometric law**: `E[N(N − 1)⋯(N − k + 1)] = k! ((1 − p)/p)ᵏ`
for `N ~ Geom(p)`, `p ≠ 0`. -/
theorem integral_descFactorial_geometricMeasure {p : unitInterval} (hp : p ≠ 0) (k : ℕ) :
    ∫ n, (n.descFactorial k : ℝ) ∂(geometricMeasure p) = (k ! : ℝ) * ((1 - p) / p) ^ k := by
  rw [integral_geometricMeasure hp]
  simpa only [smul_eq_mul] using (hasSum_descFactorial_geometricMeasure hp k).tsum_eq

/-- The mean and the variance of the geometric law: `E N = (1 − p)/p` and `Var N = (1 − p)/p²`. -/
theorem integral_id_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    ∫ n, (n : ℝ) ∂(geometricMeasure p) = (1 - p) / p ∧
      ∫ n, (n : ℝ) ^ 2 ∂(geometricMeasure p) - (∫ n, (n : ℝ) ∂(geometricMeasure p)) ^ 2 =
        (1 - p) / p ^ 2 := by
  have hp0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (Ne.symm fun h => hp (Subtype.ext h))
  have h1 := integral_descFactorial_geometricMeasure hp 1
  have h2 := integral_descFactorial_geometricMeasure hp 2
  simp only [Nat.descFactorial_one, pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at h1
  have e : ∀ n : ℕ, (n : ℝ) ^ 2 = (n.descFactorial 2 : ℝ) + n := fun n => by
    rcases n with _ | n
    · simp
    · rw [Nat.descFactorial_succ, Nat.descFactorial_one]
      push_cast
      ring
  have hint : ∀ k : ℕ, Integrable (fun n : ℕ => (n.descFactorial k : ℝ)) (geometricMeasure p) :=
    fun k => (integrable_geometricMeasure_iff hp).2
      ((hasSum_descFactorial_geometricMeasure hp k).summable.congr fun n => by
        rw [Real.norm_natCast])
  simp_rw [e]
  rw [integral_add (hint 2) (by simpa using hint 1), h1, h2]
  refine ⟨rfl, ?_⟩
  simp only [Nat.factorial_two, Nat.cast_ofNat]
  field_simp
  ring

/-- **The factorial moments of the binomial law**: `E[N(N − 1)⋯(N − k + 1)] = n(n − 1)⋯(n − k + 1) pᵏ`
for `N ~ Bin(n, p)`. -/
theorem integral_descFactorial_binomial (n k : ℕ) (p : unitInterval) :
    ∫ j, (j.descFactorial k : ℝ) ∂(binomial n p) = (n.descFactorial k : ℝ) * (p : ℝ) ^ k := by
  rw [integral_binomial, ← Nat.range_succ_eq_Iic]
  simp only [smul_eq_mul]
  rcases lt_or_ge n k with hnk | hkn
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 hnk, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Nat.descFactorial_eq_zero_iff_lt.2 (by have := Finset.mem_range.1 hj; omega)]
    simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [show k + m + 1 = k + (m + 1) by ring, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range k) fun j hj => by
    rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hj)]; simp, zero_add]
  have hterm : ∀ x ∈ Finset.range (m + 1),
      ((k + m).choose (k + x) : ℝ) * (p : ℝ) ^ (k + x) * (1 - p) ^ (k + m - (k + x)) *
        ((k + x).descFactorial k : ℝ) =
      ((k + m).descFactorial k : ℝ) * (p : ℝ) ^ k *
        ((p : ℝ) ^ x * (1 - p) ^ (m - x) * (m.choose x : ℝ)) := fun x hx => by
    have hx : x ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hx)
    have hc := Nat.choose_mul (n := k + m) (k := k + x) (s := k) (by omega)
    rw [show k + m - k = m by omega, show k + x - k = x by omega] at hc
    rw [show k + m - (k + x) = m - x by omega, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose, pow_add]
    have hc' : ((k + m).choose (k + x) : ℝ) * ((k + x).choose k : ℝ) =
        ((k + m).choose k : ℝ) * (m.choose x : ℝ) := by exact_mod_cast hc
    push_cast
    linear_combination ((k ! : ℝ) * (p : ℝ) ^ k * (p : ℝ) ^ x * (1 - p) ^ (m - x)) * hc'
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow, add_sub_cancel, one_pow, mul_one]

/-- The variance of the binomial law: `Var N = n p (1 − p)` for `N ~ Bin(n, p)`. -/
theorem variance_binomial (n : ℕ) (p : unitInterval) :
    ∫ j, (j : ℝ) ^ 2 ∂(binomial n p) - (∫ j, (j : ℝ) ∂(binomial n p)) ^ 2 =
      n * p * (1 - p) := by
  have h1 := integral_descFactorial_binomial n 1 p
  have h2 := integral_descFactorial_binomial n 2 p
  simp only [Nat.descFactorial_one, pow_one] at h1
  have e : ∀ j : ℕ, (j : ℝ) ^ 2 = (j.descFactorial 2 : ℝ) + j := fun j => by
    rcases j with _ | j
    · simp
    · rw [Nat.descFactorial_succ, Nat.descFactorial_one]
      push_cast
      ring
  simp_rw [e]
  rw [integral_add (integrable_binomial _) (integrable_binomial _), h1, h2]
  rcases n with _ | n
  · simp
  · rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast
    ring

/-- **The thinning of the Poisson law**: keeping each of `N ~ Po(r)` points independently with
probability `p` gives `Po(pr)`, `∑ₙ Po(r){n} Bin(n, p) = Po(pr)`. -/
theorem sum_smul_binomial_eq_poissonMeasure (r : ℝ≥0) (p : unitInterval) :
    Measure.sum (fun n : ℕ => poissonMeasure r {n} • binomial n p) =
      poissonMeasure (⟨p, p.2.1⟩ * r) := by
  set q : ℝ := 1 - p
  refine Measure.ext_iff_singleton.2 fun j => ?_
  rw [Measure.sum_apply _ (measurableSet_singleton j), poissonMeasure_singleton]
  simp only [Measure.smul_apply, smul_eq_mul, poissonMeasure_singleton, binomial_singleton]
  have hnn : ∀ n : ℕ, 0 ≤ rexp (-r) * (r : ℝ) ^ n / (n ! : ℝ) *
      ((n.choose j : ℝ) * (p : ℝ) ^ j * q ^ (n - j)) := fun n => by
    have : 0 ≤ q := by simp only [q]; linarith [p.2.2]
    have := p.2.1
    positivity
  simp_rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ rexp (-r) * (r : ℝ) ^ _ / (_ ! : ℝ))]
  have hs : HasSum (fun n : ℕ => rexp (-r) * (r : ℝ) ^ n / (n ! : ℝ) *
      ((n.choose j : ℝ) * (p : ℝ) ^ j * q ^ (n - j)))
      (rexp (-(p * r)) * ((p : ℝ) * r) ^ j / (j ! : ℝ)) := by
    rw [← hasSum_nat_add_iff' j]
    have h0 : ∑ i ∈ Finset.range j, rexp (-r) * (r : ℝ) ^ i / (i ! : ℝ) *
        ((i.choose j : ℝ) * (p : ℝ) ^ j * q ^ (i - j)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi)]
        simp
    rw [h0, sub_zero]
    have he := NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * q)
    rw [← Real.exp_eq_exp_ℝ] at he
    convert he.mul_left (rexp (-r) * ((p : ℝ) * r) ^ j / (j ! : ℝ)) using 1
    · funext m
      have hc := Nat.add_choose_mul_factorial_mul_factorial m j
      have hc' : ((m + j).choose j : ℝ) * (m ! : ℝ) * (j ! : ℝ) = ((m + j) ! : ℝ) := by
        exact_mod_cast hc
      have hm : (m ! : ℝ) ≠ 0 := by positivity
      have hj : (j ! : ℝ) ≠ 0 := by positivity
      have hmj : ((m + j) ! : ℝ) ≠ 0 := by positivity
      have hch : ((m + j).choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
      rw [Nat.add_sub_cancel, ← hc']
      field_simp
      ring_nf
    · rw [show rexp (-(p * r)) = rexp (-r) * rexp (r * q) by
        rw [← Real.exp_add]; simp only [q]; ring_nf]
      ring
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs.summable, hs.tsum_eq]
  congr 1

/-- **The characteristic function of the binomial law**: `E e^{itN} = (1 − p + p e^{it})ⁿ` for
`N ~ Bin(n, p)`. -/
theorem charFun_map_cast_binomial (n : ℕ) (p : unitInterval) (t : ℝ) :
    charFun ((binomial n p).map (Nat.cast : ℕ → ℝ)) t = (1 - p + p * cexp (t * I)) ^ n := by
  rw [charFun_apply, integral_map .of_discrete (by fun_prop), integral_binomial,
    ← Nat.range_succ_eq_Iic, add_comm _ ((p : ℂ) * _), add_pow]
  simp_rw [Real.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.real_smul]
  push_cast
  rw [mul_pow, ← Complex.exp_nat_mul]
  ring_nf

/-- **The binomial laws form a convolution semigroup**: `Bin(m, p) ∗ Bin(n, p) = Bin(m + n, p)`. -/
theorem binomial_conv_binomial (m n : ℕ) (p : unitInterval) :
    binomial m p ∗ binomial n p = binomial (m + n) p := by
  have h : (binomial m p).map (Nat.cast : ℕ → ℝ) ∗ (binomial n p).map (Nat.cast : ℕ → ℝ) =
      (binomial (m + n) p).map (Nat.cast : ℕ → ℝ) := by
    apply Measure.ext_of_charFun
    ext t
    simp only [charFun_conv, charFun_map_cast_binomial, pow_add]
  apply (MeasurableEmbedding.natCast (α := ℝ)).map_injective
  rw [← Nat.coe_castAddMonoidHom, Measure.map_conv_addMonoidHom _ (by fun_prop)]
  exact h

/-- **The characteristic function of the geometric law**: `E e^{itN} = p/(1 − (1 − p) e^{it})` for
`N ~ Geom(p)`, `p ≠ 0`. -/
theorem charFun_map_cast_geometricMeasure {p : unitInterval} (hp : p ≠ 0) (t : ℝ) :
    charFun ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) t =
      p / (1 - (1 - p) * cexp (t * I)) := by
  have hp0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (Ne.symm fun h => hp (Subtype.ext h))
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hq : ‖(1 - (p : ℂ)) * cexp (t * I)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      show (1 - (p : ℂ)) = ((1 - p : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  rw [charFun_apply, integral_map .of_discrete (by fun_prop), integral_geometricMeasure hp]
  simp_rw [Real.inner_apply]
  rw [show (p : ℂ) / (1 - (1 - p) * cexp (t * I)) = p * (1 - (1 - p) * cexp (t * I))⁻¹ by
    rw [div_eq_mul_inv], ← (hasSum_geometric_of_norm_lt_one hq).tsum_eq, ← tsum_mul_left]
  congr 1
  funext n
  rw [Complex.real_smul]
  push_cast
  rw [mul_pow, ← Complex.exp_nat_mul]
  ring_nf

/-- Tilting `Exp(r)` by `e^{−x}`: `∫ f(x) e^{−x} dExp(r) = (r/(1 + r)) ∫ f dExp(1 + r)`. -/
theorem integral_mul_exp_neg_expMeasure {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ x, f x * rexp (-x) ∂(expMeasure r) = r / (1 + r) * ∫ x, f x ∂(expMeasure (1 + r)) := by
  have hr1 : 0 < 1 + r := by linarith
  simp only [expMeasure, gammaMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul (f := gammaPDF 1 r)
      (measurable_gammaPDFReal 1 r).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (f := gammaPDF 1 (1 + r))
      (measurable_gammaPDFReal 1 (1 + r)).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos hr _),
    ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos hr1 _), smul_eq_mul]
  unfold gammaPDFReal
  split_ifs with hx
  · simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
    rw [show -((1 + r) * x) = -(r * x) + -x by ring, Real.exp_add]
    field_simp
  · simp

/-- **A Poisson count with an exponential rate is geometric**:
`∫ e^{−λ} λⁿ/n! dExp(r)(λ) = Geom(r/(1 + r)){n}`. -/
theorem integral_poisson_expMeasure {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∫ x, rexp (-x) * x ^ n / (n ! : ℝ) ∂(expMeasure r) =
      (geometricMeasure ⟨r / (1 + r), div_nonneg hr.le (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩).real {n} := by
  have hr1 : 0 < 1 + r := by linarith
  have hp : (⟨r / (1 + r), div_nonneg hr.le (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩ : unitInterval) ≠ 0 := fun h => by
    have : r / (1 + r) = 0 := congrArg Subtype.val h
    rw [div_eq_zero_iff] at this
    rcases this with h | h <;> linarith
  rw [geometricMeasure_real_singleton hp]
  have e : (fun x : ℝ => rexp (-x) * x ^ n / (n ! : ℝ)) =
      fun x => (x ^ n / (n ! : ℝ)) * rexp (-x) := by
    ext x; ring
  rw [e, integral_mul_exp_neg_expMeasure hr, integral_div, integral_pow_expMeasure hr1]
  change _ = (1 - r / (1 + r)) ^ n * (r / (1 + r))
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  rw [show 1 - r / (1 + r) = 1 / (1 + r) by field_simp; ring, div_pow, one_pow]
  field_simp

/-- Tilting `Γ(a, r)` by `e^{−x}`: `∫ f(x) e^{−x} dΓ(a, r) = (r/(1 + r))ᵃ ∫ f dΓ(a, 1 + r)`. -/
theorem integral_mul_exp_neg_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ x, f x * rexp (-x) ∂(gammaMeasure a r) =
      (r / (1 + r)) ^ a * ∫ x, f x ∂(gammaMeasure a (1 + r)) := by
  have hr1 : 0 < 1 + r := by linarith
  simp only [gammaMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul (f := gammaPDF a r)
      (measurable_gammaPDFReal a r).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (f := gammaPDF a (1 + r))
      (measurable_gammaPDFReal a (1 + r)).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _),
    ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr1 _), smul_eq_mul]
  unfold gammaPDFReal
  split_ifs with hx
  · rw [show -((1 + r) * x) = -(r * x) + -x by ring, Real.exp_add, Real.div_rpow hr.le hr1.le]
    have := (Real.rpow_pos_of_pos hr1 a).ne'
    have := (Real.Gamma_pos_of_pos ha).ne'
    field_simp
  · simp

/-- **A Poisson count with a gamma rate is negative binomial**:
`∫ e^{−λ} λⁿ/n! dΓ(a, r)(λ) = Γ(a + n)/(Γ(a) n!) (r/(1 + r))ᵃ (1/(1 + r))ⁿ`. -/
theorem integral_poisson_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    ∫ x, rexp (-x) * x ^ n / (n ! : ℝ) ∂(gammaMeasure a r) =
      Real.Gamma (a + n) / (Real.Gamma a * n !) * (r / (1 + r)) ^ a * (1 / (1 + r)) ^ n := by
  have hr1 : 0 < 1 + r := by linarith
  have e : (fun x : ℝ => rexp (-x) * x ^ n / (n ! : ℝ)) =
      fun x => (x ^ (n : ℝ) / (n ! : ℝ)) * rexp (-x) := by
    ext x; rw [Real.rpow_natCast]; ring
  rw [e, integral_mul_exp_neg_gammaMeasure ha hr, integral_div,
    integral_rpow_gammaMeasure ha hr1 (by linarith [n.cast_nonneg (α := ℝ)]), Real.rpow_natCast,
    div_pow, one_pow]
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  have := (Real.Gamma_pos_of_pos ha).ne'
  have := (pow_pos hr1 n).ne'
  field_simp

/-- **The beta-binomial law**:
`∫ Bin(n, x){k} dBeta(a, b)(x) = C(n, k) B(a + k, b + n − k)/B(a, b)`. -/
theorem integral_binomial_betaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n k : ℕ) :
    ∫ x, (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) ∂(betaMeasure a b) =
      n.choose k * beta (a + k) (b + (n - k : ℕ)) / beta a b := by
  have h := integral_rpow_mul_one_sub_rpow_betaMeasure ha hb (p := k) (q := (n - k : ℕ))
    (by positivity) (by positivity)
  have e : ∀ x : ℝ, (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) =
      (n.choose k : ℝ) * (x ^ (k : ℝ) * (1 - x) ^ ((n - k : ℕ) : ℝ)) := fun x => by
    rw [Real.rpow_natCast, Real.rpow_natCast]; ring
  simp_rw [e]
  rw [integral_const_mul, h]
  ring

/-- **The Chernoff bound for the Poisson tail**: `Po(λ){k > n} ≤ e^{−λ} (eλ/(n + 1))ⁿ⁺¹` for
`0 < λ ≤ n + 1`, through the gamma–Poisson duality and the lower Chernoff bound for `Γ(n + 1, 1)`. -/
theorem measureReal_poissonMeasure_gt_le (n : ℕ) {l : ℝ} (hl : 0 < l) (hln : l ≤ n + 1) :
    (poissonMeasure l.toNNReal).real {k | n < k} ≤
      rexp (-l) * (rexp 1 * l / (n + 1)) ^ (n + 1) := by
  have h := measureReal_gammaMeasure_Iic_eq_poissonMeasure one_pos n hl.le
  rw [one_mul] at h
  rw [← h]
  have hb := measureReal_gammaMeasure_Iic_le (a := (n : ℝ) + 1) (r := 1) (t := l)
    (by positivity) one_pos hl (by rw [div_one]; exact hln)
  refine hb.trans (le_of_eq ?_)
  rw [one_mul, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    mul_div_assoc, mul_pow, ← Real.exp_nat_mul,
    show (((n + 1 : ℕ) : ℝ) - l) = -l + ((n + 1 : ℕ) : ℝ) * 1 by ring, Real.exp_add]
  ring

/-- The lower Poisson tail: `Po(λ){k ≤ n} ≤ e^{−λ} (eλ/(n + 1))ⁿ⁺¹` for `λ ≥ n + 1`, through the
gamma–Poisson duality and the upper Chernoff bound for `Γ(n + 1, 1)`. -/
theorem measureReal_poissonMeasure_le_le (n : ℕ) {l : ℝ} (hln : n + 1 ≤ l) :
    (poissonMeasure l.toNNReal).real {k | k ≤ n} ≤
      rexp (-l) * (rexp 1 * l / (n + 1)) ^ (n + 1) := by
  have hl : 0 < l := by linarith [n.cast_nonneg (α := ℝ)]
  have := isProbabilityMeasure_gammaMeasure (a := (n : ℝ) + 1) (by positivity) one_pos
  have h := measureReal_gammaMeasure_Iic_eq_poissonMeasure one_pos n hl.le
  rw [one_mul] at h
  have hc : {k : ℕ | k ≤ n} = {k : ℕ | n < k}ᶜ := by ext k; simp
  have g1 : (gammaMeasure ((n : ℝ) + 1) 1).real (Ioi l) =
      1 - (gammaMeasure ((n : ℝ) + 1) 1).real (Iic l) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic]; simp
  have p1 : (poissonMeasure l.toNNReal).real {k | k ≤ n} =
      1 - (poissonMeasure l.toNNReal).real {k | n < k} := by
    rw [hc, measureReal_compl (MeasurableSet.of_discrete)]; simp
  rw [p1, ← h, ← g1]
  refine (measureReal_mono Ioi_subset_Ici_self).trans ((measureReal_gammaMeasure_Ici_le
    (by positivity) one_pos (by rw [div_one]; exact hln)).trans (le_of_eq ?_))
  rw [one_mul, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    mul_div_assoc, mul_pow, ← Real.exp_nat_mul,
    show (((n + 1 : ℕ) : ℝ) - l) = -l + ((n + 1 : ℕ) : ℝ) * 1 by ring, Real.exp_add]
  ring

/-- **The moment generating function of the Poisson law**: `E e^{sN} = e^{r(e^s − 1)}` for
`N ~ Po(r)`. -/
theorem integral_exp_mul_poissonMeasure (r : ℝ≥0) (s : ℝ) :
    ∫ n, rexp (s * n) ∂(poissonMeasure r) = rexp (r * (rexp s - 1)) := by
  rw [integral_poissonMeasure]
  have he := NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * rexp s)
  rw [← Real.exp_eq_exp_ℝ] at he
  refine HasSum.tsum_eq ?_
  convert he.mul_left (rexp (-r)) using 1
  · funext n
    rw [smul_eq_mul, mul_pow, ← Real.exp_nat_mul]
    ring_nf
  · rw [← Real.exp_add]
    ring_nf

/-- The recursion of the Poisson atoms: `Po(r){k + 1} = r/(k + 1) · Po(r){k}`, so the atoms
increase while `k + 1 ≤ r` and decrease afterwards. -/
theorem poissonMeasure_real_singleton_succ (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r).real {k + 1} = r / (k + 1) * (poissonMeasure r).real {k} := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ, pow_succ]
  push_cast
  have : (k ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- The atoms of a convolution on `ℕ`: `(μ ∗ ν){n} = ∑_{i + j = n} μ{i} ν{j}`. -/
theorem conv_singleton_nat (μ ν : Measure ℕ) [SFinite ν] (n : ℕ) :
    (μ ∗ ν) {n} = ∑ q ∈ Finset.antidiagonal n, μ {q.1} * ν {q.2} := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) (measurableSet_singleton n)]
  have e : (fun q : ℕ × ℕ => q.1 + q.2) ⁻¹' {n} = ↑(Finset.antidiagonal n) := by
    ext q; simp
  rw [e, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]

/-- The real form for finite measures. -/
theorem conv_real_singleton_nat (μ ν : Measure ℕ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (n : ℕ) :
    (μ ∗ ν).real {n} = ∑ q ∈ Finset.antidiagonal n, μ.real {q.1} * ν.real {q.2} := by
  rw [measureReal_def, conv_singleton_nat, ENNReal.toReal_sum fun q _ =>
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [ENNReal.toReal_mul, measureReal_def]

/-- **The negative binomial law as a sum of geometric variables**: the `(k + 1)`-fold convolution of
`Geom(p)` has the atoms `C(n + k, k) p^{k+1} (1 − p)ⁿ`. -/
theorem iterate_conv_geometricMeasure_real_singleton {p : unitInterval} (hp : p ≠ 0) (k n : ℕ) :
    ((fun μ => μ ∗ geometricMeasure p)^[k] (geometricMeasure p)).real {n} =
      ((n + k).choose k : ℝ) * (p : ℝ) ^ (k + 1) * (1 - p) ^ n := by
  have hfin : ∀ k : ℕ, IsProbabilityMeasure
      ((fun μ => μ ∗ geometricMeasure p)^[k] (geometricMeasure p)) := by
    intro k
    induction k with
    | zero => simpa using (inferInstance : IsProbabilityMeasure (geometricMeasure p))
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      infer_instance
  induction k generalizing n with
  | zero => simp [geometricMeasure_real_singleton hp]; ring
  | succ k ih =>
    have := hfin k
    rw [Function.iterate_succ_apply', conv_real_singleton_nat,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [ih, geometricMeasure_real_singleton hp]
    have e : ∀ i ∈ Finset.range (n + 1), ((i + k).choose k : ℝ) * (p : ℝ) ^ (k + 1) * (1 - p) ^ i *
        ((1 - p) ^ (n - i) * p) = (p : ℝ) ^ (k + 2) * (1 - p) ^ n * ((i + k).choose k : ℝ) :=
      fun i hi => by
        have hi : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [show (1 - (p : ℝ)) ^ n = (1 - p) ^ i * (1 - p) ^ (n - i) by
          rw [← pow_add, Nat.add_sub_cancel' hi]]
        ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_range_add_choose,
      show n + (k + 1) = n + k + 1 by ring]
    ring

/-- **The two negative binomial laws agree**: a Poisson count with a `Γ(k + 1, r)` rate has the law
of the sum of `k + 1` independent `Geom(r/(1 + r))` variables. -/
theorem integral_poisson_gammaMeasure_nat {r : ℝ} (hr : 0 < r) (k n : ℕ) :
    ∫ x, rexp (-x) * x ^ n / (n ! : ℝ) ∂(gammaMeasure ((k : ℝ) + 1) r) =
      ((fun μ => μ ∗ geometricMeasure ⟨r / (1 + r), div_nonneg hr.le (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩)^[k]
        (geometricMeasure ⟨r / (1 + r), div_nonneg hr.le (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩)).real {n} := by
  have hr1 : 0 < 1 + r := by linarith
  have hp : (⟨r / (1 + r), div_nonneg hr.le (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩ : unitInterval) ≠ 0 := fun h => by
    have : r / (1 + r) = 0 := congrArg Subtype.val h
    rw [div_eq_zero_iff] at this
    rcases this with h | h <;> linarith
  rw [integral_poisson_gammaMeasure (by positivity) hr, iterate_conv_geometricMeasure_real_singleton hp]
  change _ = ((n + k).choose k : ℝ) * (r / (1 + r)) ^ (k + 1) * (1 - r / (1 + r)) ^ n
  rw [show (k : ℝ) + 1 + n = ((n + k : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, show 1 - r / (1 + r) = 1 / (1 + r) by field_simp; ring]
  have hc := Nat.add_choose_mul_factorial_mul_factorial n k
  have hc' : ((n + k).choose k : ℝ) * (n ! : ℝ) * (k ! : ℝ) = ((n + k) ! : ℝ) := by
    exact_mod_cast hc
  rw [← hc']
  have : (n ! : ℝ) ≠ 0 := by positivity
  have : (k ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Poisson counts conditioned on their sum are binomial**: for independent `N₁ ~ Po(r₁)`,
`N₂ ~ Po(r₂)`, `P(N₁ = k, N₂ = n − k) = P(N₁ + N₂ = n) · Bin(n, r₁/(r₁ + r₂)){k}`, `k ≤ n`. -/
theorem poissonMeasure_mul_eq_binomial {r₁ r₂ : ℝ≥0} (h : 0 < r₁ + r₂) {n k : ℕ} (hk : k ≤ n) :
    (poissonMeasure r₁).real {k} * (poissonMeasure r₂).real {n - k} =
      (poissonMeasure (r₁ + r₂)).real {n} *
        (binomial n ⟨r₁ / (r₁ + r₂), div_nonneg r₁.2 (r₁ + r₂).2,
          (div_le_one (by exact_mod_cast h)).2 (by simp)⟩).real {k} := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, poissonMeasure_real_singleton,
    binomial_real_singleton]
  change _ = _ * ((n.choose k : ℝ) * (r₁ / (r₁ + r₂) : ℝ) ^ k * (1 - (r₁ / (r₁ + r₂) : ℝ)) ^ (n - k))
  have hs : (0 : ℝ) < r₁ + r₂ := by exact_mod_cast h
  have hc := Nat.choose_mul_factorial_mul_factorial hk
  have hc' : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k) ! : ℝ) = (n ! : ℝ) := by exact_mod_cast hc
  rw [show (1 - (r₁ / (r₁ + r₂) : ℝ)) = r₂ / (r₁ + r₂) by field_simp; ring, div_pow, div_pow,
    ← hc', show rexp (-((r₁ + r₂ : ℝ≥0) : ℝ)) = rexp (-r₁) * rexp (-r₂) by
      rw [← Real.exp_add]; push_cast; ring_nf]
  have h1 : ((r₁ : ℝ) + r₂) ^ n = ((r₁ : ℝ) + r₂) ^ k * ((r₁ : ℝ) + r₂) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  push_cast
  rw [h1]
  have : (k ! : ℝ) ≠ 0 := by positivity
  have : ((n - k) ! : ℝ) ≠ 0 := by positivity
  have : ((r₁ : ℝ) + r₂) ^ k ≠ 0 := by positivity
  have : ((r₁ : ℝ) + r₂) ^ (n - k) ≠ 0 := by positivity
  have : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
  field_simp

/-- **The residual life of a geometric variable**: given `N ≥ m`, `N − m ~ Geom(p)`; as measures,
`(Geom(p)|_{k ≥ m}).map (· − m) = (1 − p)ᵐ Geom(p)`. -/
theorem map_sub_restrict_geometricMeasure {p : unitInterval} (hp : p ≠ 0) (m : ℕ) :
    ((geometricMeasure p).restrict (Ici m)).map (fun k => k - m) =
      ENNReal.ofReal ((1 - p) ^ m) • geometricMeasure p := by
  refine Measure.ext_iff_singleton.2 fun n => ?_
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton n),
    Measure.restrict_apply (measurableSet_singleton n |>.preimage (by fun_prop)),
    Measure.smul_apply, smul_eq_mul]
  have e : (fun k : ℕ => k - m) ⁻¹' {n} ∩ Ici m = {n + m} := by
    ext k; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_Ici]; omega
  have hq : (0 : ℝ) ≤ 1 - p := by linarith [p.2.2]
  rw [e, geometricMeasure_singleton hp, geometricMeasure_singleton hp,
    ← ENNReal.ofReal_mul (pow_nonneg hq _)]
  congr 1
  ring

/-- The mean beyond a threshold: `∫_{k ≥ m} k dGeom(p) = (1 − p)ᵐ (m + (1 − p)/p)`, so
`E[N | N ≥ m] = m + (1 − p)/p`. -/
theorem setIntegral_Ici_id_geometricMeasure {p : unitInterval} (hp : p ≠ 0) (m : ℕ) :
    ∫ k in Ici m, (k : ℝ) ∂(geometricMeasure p) = (1 - p) ^ m * (m + (1 - p) / p) := by
  have hq : (0 : ℝ) ≤ 1 - p := by linarith [p.2.2]
  have hid : Integrable (fun k : ℕ => (k : ℝ)) (geometricMeasure p) := by
    have h := (integrable_geometricMeasure_iff hp).2
      ((hasSum_descFactorial_geometricMeasure hp 1).summable.congr fun n => by
        rw [Real.norm_natCast, Nat.descFactorial_one])
    exact h
  have e : ∫ k in Ici m, (k : ℝ) ∂(geometricMeasure p) =
      ∫ n, ((n : ℝ) + m) ∂(((geometricMeasure p).restrict (Ici m)).map (fun k => k - m)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    refine setIntegral_congr_fun measurableSet_Ici fun k (hk : m ≤ k) => ?_
    rw [Nat.cast_sub hk]
    ring
  rw [e, map_sub_restrict_geometricMeasure hp, integral_smul_measure,
    integral_add hid (integrable_const _), (integral_id_geometricMeasure hp).1, integral_const,
    ENNReal.toReal_ofReal (pow_nonneg hq _)]
  have h1 : (geometricMeasure p).real univ = 1 := by simp
  rw [h1, smul_eq_mul, smul_eq_mul]
  ring

/-- **The minimum of two independent geometric variables is geometric**:
`min(X, Y) ~ Geom(1 − (1 − p)²)` for independent `X, Y ~ Geom(p)`, as `{min ≥ n} = {k ≥ n}²`. -/
theorem map_min_prod_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    ((geometricMeasure p).prod (geometricMeasure p)).map (fun q : ℕ × ℕ => min q.1 q.2) =
      geometricMeasure ⟨1 - (1 - p) ^ 2, by nlinarith [p.2.1, p.2.2], by nlinarith [p.2.1, p.2.2]⟩ := by
  have hp0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (Ne.symm fun h => hp (Subtype.ext h))
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  set p' : unitInterval := ⟨1 - (1 - p) ^ 2, by nlinarith [p.2.1, p.2.2], by nlinarith [p.2.1, p.2.2]⟩
  have hp' : p' ≠ 0 := fun h => by
    have : (1 : ℝ) - (1 - p) ^ 2 = 0 := congrArg Subtype.val h
    nlinarith
  set μ := ((geometricMeasure p).prod (geometricMeasure p)).map (fun q : ℕ × ℕ => min q.1 q.2)
  have hm : Measurable (fun q : ℕ × ℕ => min q.1 q.2) := measurable_of_countable _
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hG : ∀ n : ℕ, μ.real (Ici n) = ((1 - p) ^ 2) ^ n := fun n => by
    rw [map_measureReal_apply hm measurableSet_Ici,
      show (fun q : ℕ × ℕ => min q.1 q.2) ⁻¹' Ici n = Ici n ×ˢ Ici n by
        ext q; simp only [mem_preimage, mem_Ici, mem_prod, le_min_iff],
      measureReal_prod_prod, measureReal_geometricMeasure_Ici hp, ← mul_pow, ← sq]
  refine Measure.ext_iff_singleton.2 fun n => ?_
  rw [geometricMeasure_singleton hp', ← ENNReal.ofReal_toReal (measure_ne_top μ {n})]
  congr 1
  change μ.real {n} = (1 - (1 - (1 - p) ^ 2)) ^ n * (1 - (1 - p) ^ 2)
  have e : Ici n = {n} ∪ Ici (n + 1) := by ext k; simp; omega
  have h := hG n
  rw [e, measureReal_union (Set.disjoint_singleton_left.2 (by simp)) measurableSet_Ici,
    hG (n + 1)] at h
  rw [show 1 - (1 - (1 - (p : ℝ)) ^ 2) = (1 - p) ^ 2 by ring]
  linear_combination h

/-- **The moment generating function of the binomial law**: `E e^{tN} = (1 − p + p eᵗ)ⁿ` for
`N ~ Bin(n, p)`. -/
theorem integral_exp_mul_binomial (n : ℕ) (p : unitInterval) (t : ℝ) :
    ∫ k, rexp (t * k) ∂(binomial n p) = (1 - p + p * rexp t) ^ n := by
  rw [integral_binomial, ← Nat.range_succ_eq_Iic, add_comm _ ((p : ℝ) * _), add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_pow, ← Real.exp_nat_mul]
  ring_nf

/-- **Hoeffding's lemma for a Bernoulli variable**: `1 − p + p eᵗ ≤ e^{pt + t²/8}`. -/
theorem one_sub_add_mul_exp_le (p : unitInterval) (t : ℝ) :
    1 - p + p * rexp t ≤ rexp (p * t + t ^ 2 / 8) := by
  have hm : AEMeasurable (fun k : ℕ => (k : ℝ) - p) (binomial 1 p) := by fun_prop
  have hb : ∀ᵐ k : ℕ ∂(binomial 1 p), (k : ℝ) - p ∈ Icc (-(p : ℝ)) (1 - p) := by
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial 1 p))] with k hk
    have : (k : ℝ) ≤ 1 := by exact_mod_cast hk
    exact ⟨by linarith [k.cast_nonneg (α := ℝ)], by linarith⟩
  have hc : ∫ k : ℕ, ((k : ℝ) - p) ∂(binomial 1 p) = 0 := by
    have h1 := integral_descFactorial_binomial 1 1 p
    simp only [Nat.descFactorial_one, Nat.descFactorial_self, Nat.factorial_one, Nat.cast_one,
      pow_one, one_mul] at h1
    rw [integral_sub (integrable_binomial _) (integrable_const _), h1, integral_const]
    simp
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm hb hc).mgf_le t
  have hmgf : mgf (fun k : ℕ => (k : ℝ) - p) (binomial 1 p) t =
      rexp (-(p * t)) * (1 - p + p * rexp t) := by
    rw [mgf, show (fun k : ℕ => rexp (t * ((k : ℝ) - p))) =
      fun k : ℕ => rexp (-(p * t)) * rexp (t * k) from funext fun k => by
        rw [← Real.exp_add]; ring_nf, integral_const_mul, integral_exp_mul_binomial, pow_one]
  rw [hmgf] at h
  have hn : ((‖(1 - (p : ℝ)) - -(p : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = 1 / 4 := by
    rw [show (1 - (p : ℝ)) - -(p : ℝ) = 1 by ring]; norm_num
  rw [hn] at h
  have he := Real.exp_pos (p * t)
  calc 1 - p + p * rexp t = rexp (p * t) * (rexp (-(p * t)) * (1 - p + p * rexp t)) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ rexp (p * t) * rexp ((1 / 4 : ℝ≥0) * t ^ 2 / 2) := by gcongr
    _ = rexp (p * t + t ^ 2 / 8) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Hoeffding's inequality for the binomial law**: `Bin(n, p){k ≥ np + s} ≤ e^{−2s²/n}` for
`s ≥ 0`, `n ≥ 1`. -/
theorem measureReal_binomial_ge_le {n : ℕ} (hn : 0 < n) (p : unitInterval) {s : ℝ} (hs : 0 ≤ s) :
    (binomial n p).real {k | (n : ℝ) * p + s ≤ (k : ℝ)} ≤ rexp (-(2 * s ^ 2 / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set t := 4 * s / n
  have ht : 0 ≤ t := by positivity
  have h := measure_ge_le_exp_mul_mgf (X := fun k : ℕ => (k : ℝ)) (μ := binomial n p)
    ((n : ℝ) * p + s) ht (integrable_binomial _)
  rw [mgf, integral_exp_mul_binomial] at h
  refine h.trans ?_
  calc rexp (-t * ((n : ℝ) * p + s)) * (1 - p + p * rexp t) ^ n
      ≤ rexp (-t * ((n : ℝ) * p + s)) * rexp (p * t + t ^ 2 / 8) ^ n := by
        gcongr
        · have := p.2.1; have := p.2.2; nlinarith [Real.exp_pos t, Real.add_one_le_exp t]
        · exact one_sub_add_mul_exp_le p t
    _ = rexp (-(2 * s ^ 2 / n)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        simp only [t]
        field_simp
        ring

/-- The lower Hoeffding tail: `Bin(n, p){k ≤ np − s} ≤ e^{−2s²/n}` for `s ≥ 0`, `n ≥ 1`. -/
theorem measureReal_binomial_le_le {n : ℕ} (hn : 0 < n) (p : unitInterval) {s : ℝ} (hs : 0 ≤ s) :
    (binomial n p).real {k | (k : ℝ) ≤ n * p - s} ≤ rexp (-(2 * s ^ 2 / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set t := -(4 * s / n)
  have ht : t ≤ 0 := by
    have : 0 ≤ 4 * s / n := by positivity
    simp only [t]; linarith
  have h := measure_le_le_exp_mul_mgf (X := fun k : ℕ => (k : ℝ)) (μ := binomial n p)
    ((n : ℝ) * p - s) ht (integrable_binomial _)
  rw [mgf, integral_exp_mul_binomial] at h
  refine h.trans ?_
  calc rexp (-t * ((n : ℝ) * p - s)) * (1 - p + p * rexp t) ^ n
      ≤ rexp (-t * ((n : ℝ) * p - s)) * rexp (p * t + t ^ 2 / 8) ^ n := by
        gcongr
        · have := p.2.1; have := p.2.2; nlinarith [Real.exp_pos t]
        · exact one_sub_add_mul_exp_le p t
    _ = rexp (-(2 * s ^ 2 / n)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        simp only [t]
        field_simp
        ring

/-- **The two-sided Hoeffding bound**: `Bin(n, p){|k − np| ≥ s} ≤ 2 e^{−2s²/n}`. -/
theorem measureReal_binomial_abs_sub_ge_le {n : ℕ} (hn : 0 < n) (p : unitInterval) {s : ℝ}
    (hs : 0 ≤ s) :
    (binomial n p).real {k | s ≤ |(k : ℝ) - n * p|} ≤ 2 * rexp (-(2 * s ^ 2 / n)) := by
  have e : {k : ℕ | s ≤ |(k : ℝ) - n * p|} ⊆
      {k | (n : ℝ) * p + s ≤ (k : ℝ)} ∪ {k | (k : ℝ) ≤ n * p - s} := by
    intro k hk
    simp only [mem_ofPred_eq, mem_union] at hk ⊢
    rcases le_abs'.1 hk with h | h
    · right; linarith
    · left; linarith
  calc (binomial n p).real {k | s ≤ |(k : ℝ) - n * p|}
      ≤ (binomial n p).real ({k | (n : ℝ) * p + s ≤ (k : ℝ)} ∪ {k | (k : ℝ) ≤ n * p - s}) :=
        measureReal_mono e
    _ ≤ (binomial n p).real {k | (n : ℝ) * p + s ≤ (k : ℝ)} +
        (binomial n p).real {k | (k : ℝ) ≤ n * p - s} := measureReal_union_le _ _
    _ ≤ rexp (-(2 * s ^ 2 / n)) + rexp (-(2 * s ^ 2 / n)) :=
        add_le_add (measureReal_binomial_ge_le hn p hs) (measureReal_binomial_le_le hn p hs)
    _ = 2 * rexp (-(2 * s ^ 2 / n)) := by ring

/-- **The multiplicative Chernoff bound for the binomial law**:
`Bin(n, p){k ≥ (1 + δ) np} ≤ (e^δ/(1 + δ)^{1+δ})^{np}` for `δ ≥ 0`, from
`1 − p + p eᵗ ≤ e^{p(eᵗ − 1)}` at `t = log(1 + δ)`. -/
theorem measureReal_binomial_ge_mul_le (n : ℕ) (p : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    (binomial n p).real {k | (1 + δ) * (n * p) ≤ (k : ℝ)} ≤
      (rexp δ / (1 + δ) ^ (1 + δ)) ^ ((n : ℝ) * p) := by
  have h1δ : 0 < 1 + δ := by linarith
  set t := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have het : rexp t = 1 + δ := Real.exp_log h1δ
  have h := measure_ge_le_exp_mul_mgf (X := fun k : ℕ => (k : ℝ)) (μ := binomial n p)
    ((1 + δ) * (n * p)) ht (integrable_binomial _)
  rw [mgf, integral_exp_mul_binomial] at h
  refine h.trans ?_
  have hp0 := p.2.1
  calc rexp (-t * ((1 + δ) * (n * p))) * (1 - p + p * rexp t) ^ n
      ≤ rexp (-t * ((1 + δ) * (n * p))) * rexp (p * (rexp t - 1)) ^ n := by
        gcongr
        · have := p.2.2; nlinarith [Real.exp_pos t]
        · linarith [Real.add_one_le_exp (p * (rexp t - 1))]
    _ = (rexp δ / (1 + δ) ^ (1 + δ)) ^ ((n : ℝ) * p) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, het, Real.div_rpow (Real.exp_pos _).le
          (Real.rpow_nonneg h1δ.le _), ← Real.exp_mul, ← Real.rpow_mul h1δ.le,
          Real.rpow_def_of_pos h1δ, ← Real.exp_sub]
        congr 1
        simp only [t]
        ring

/-- The lower multiplicative Chernoff bound:
`Bin(n, p){k ≤ (1 − δ) np} ≤ (e^{−δ}/(1 − δ)^{1−δ})^{np}` for `0 ≤ δ < 1`. -/
theorem measureReal_binomial_le_mul_le (n : ℕ) (p : unitInterval) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) :
    (binomial n p).real {k | (k : ℝ) ≤ (1 - δ) * (n * p)} ≤
      (rexp (-δ) / (1 - δ) ^ (1 - δ)) ^ ((n : ℝ) * p) := by
  have h1δ : 0 < 1 - δ := by linarith
  set t := Real.log (1 - δ)
  have ht : t ≤ 0 := Real.log_nonpos h1δ.le (by linarith)
  have het : rexp t = 1 - δ := Real.exp_log h1δ
  have h := measure_le_le_exp_mul_mgf (X := fun k : ℕ => (k : ℝ)) (μ := binomial n p)
    ((1 - δ) * (n * p)) ht (integrable_binomial _)
  rw [mgf, integral_exp_mul_binomial] at h
  refine h.trans ?_
  have hp0 := p.2.1
  calc rexp (-t * ((1 - δ) * (n * p))) * (1 - p + p * rexp t) ^ n
      ≤ rexp (-t * ((1 - δ) * (n * p))) * rexp (p * (rexp t - 1)) ^ n := by
        gcongr
        · have := p.2.2; nlinarith [Real.exp_pos t]
        · linarith [Real.add_one_le_exp (p * (rexp t - 1))]
    _ = (rexp (-δ) / (1 - δ) ^ (1 - δ)) ^ ((n : ℝ) * p) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, het, Real.div_rpow (Real.exp_pos _).le
          (Real.rpow_nonneg h1δ.le _), ← Real.exp_mul, ← Real.rpow_mul h1δ.le,
          Real.rpow_def_of_pos h1δ, ← Real.exp_sub]
        congr 1
        simp only [t]
        ring

/-- The success probability `(n − i)/n` of the `i`-th stage of the coupon collector, `i < n`. -/
def couponProb (n : ℕ) (i : Fin n) : unitInterval :=
  ⟨((n : ℝ) - i) / n, div_nonneg (by have := i.2; rw [sub_nonneg]; exact_mod_cast this.le)
    (Nat.cast_nonneg n), div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    (Nat.cast_nonneg n)⟩

/-- **The coupon collector**: the time `T = ∑_{i < n} (1 + Gᵢ)` to collect `n` coupons, with
independent `Gᵢ ~ Geom((n − i)/n)` failures at the `i`-th stage, has mean `n (1 + 1/2 + ⋯ + 1/n)`. -/
theorem integral_coupon_collector (n : ℕ) :
    ∫ x, ∑ i, (1 + (x i : ℝ)) ∂(Measure.pi fun i : Fin n => geometricMeasure (couponProb n i)) =
      n * ∑ j ∈ Finset.range n, (1 : ℝ) / (j + 1) := by
  have hp : ∀ i : Fin n, couponProb n i ≠ 0 := fun i h => by
    have h' := congrArg Subtype.val h
    simp only [couponProb, Set.Icc.coe_zero] at h'
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.2)
    have hi : (i : ℝ) < n := by exact_mod_cast i.2
    rw [div_eq_zero_iff] at h'
    rcases h' with h' | h' <;> linarith
  have hid : ∀ i : Fin n, Integrable (fun k : ℕ => (k : ℝ)) (geometricMeasure (couponProb n i)) :=
    fun i => (integrable_geometricMeasure_iff (hp i)).2
      ((hasSum_descFactorial_geometricMeasure (hp i) 1).summable.congr fun k => by
        rw [Real.norm_natCast, Nat.descFactorial_one])
  have hint : ∀ i : Fin n, Integrable (fun x : Fin n → ℕ => 1 + (x i : ℝ))
      (Measure.pi fun i : Fin n => geometricMeasure (couponProb n i)) := fun i =>
    integrable_comp_eval (μ := fun i : Fin n => geometricMeasure (couponProb n i)) (i := i)
      (f := fun k : ℕ => 1 + (k : ℝ)) ((integrable_const 1).add (hid i))
  rw [integral_finsetSum _ fun i _ => hint i]
  have hi : ∀ i : Fin n, ∫ x, (1 + (x i : ℝ)) ∂(Measure.pi fun i : Fin n =>
      geometricMeasure (couponProb n i)) = n / (n - i) := fun i => by
    have e := integral_comp_eval (μ := fun i : Fin n => geometricMeasure (couponProb n i)) (i := i)
      (f := fun k : ℕ => 1 + (k : ℝ)) (by fun_prop)
    rw [e, integral_add (integrable_const 1) (hid i), (integral_id_geometricMeasure (hp i)).1]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, couponProb]
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.2)
    have hi : (i : ℝ) < n := by exact_mod_cast i.2
    have : (n : ℝ) - i ≠ 0 := by linarith
    field_simp
    ring
  simp only [hi]
  rw [Fin.sum_univ_eq_sum_range (fun i => (n : ℝ) / (n - i)), Finset.mul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < n := Finset.mem_range.1 hj
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  have h1 : (1 + (j : ℝ)) ≠ 0 := by positivity
  field_simp
  ring_nf
  linear_combination (n : ℝ) * inv_mul_cancel₀ h1

open Equiv Finset in
/-- The permutations sending `i` to a given `j` are equinumerous for all `j`: `σ ↦ swap i j * σ`
maps `{σ i = i}` bijectively onto `{σ i = j}`. -/
theorem card_perm_apply_eq_self {n : ℕ} (i : Fin n) :
    (univ.filter fun σ : Perm (Fin n) => σ i = i).card * n = n ! := by
  have hj : ∀ j : Fin n, (univ.filter fun σ : Perm (Fin n) => σ i = j).card =
      (univ.filter fun σ : Perm (Fin n) => σ i = i).card := fun j => by
    refine card_bij (fun σ _ => swap i j * σ) (fun σ hσ => ?_) (fun σ _ τ _ h => ?_) (fun τ hτ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [Perm.mul_apply, hσ]
    · exact mul_left_cancel h
    · refine ⟨swap i j * τ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp [Perm.mul_apply, hτ]
      · rw [← mul_assoc, swap_mul_self, one_mul]
  have hsum : ∑ j : Fin n, (univ.filter fun σ : Perm (Fin n) => σ i = j).card = n ! := by
    rw [← card_eq_sum_card_fiberwise (f := fun σ : Perm (Fin n) => σ i) (fun _ _ => mem_univ _),
      card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hsum]
  simp only [hj, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

open Equiv Finset in
/-- **A random permutation has one fixed point on average**: `(1/n!) ∑_σ #{i : σ i = i} = 1` for
`n ≥ 1`. -/
theorem sum_card_fixedPoints_perm {n : ℕ} (hn : 0 < n) :
    (∑ σ : Perm (Fin n), (Finset.card (univ.filter fun i : Fin n => σ i = i) : ℝ)) / n ! = 1 := by
  have h : ∑ σ : Perm (Fin n), (univ.filter fun i : Fin n => σ i = i).card =
      ∑ i : Fin n, (univ.filter fun σ : Perm (Fin n) => σ i = i).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hall : ∀ i : Fin n, (univ.filter fun σ : Perm (Fin n) => σ i = i).card * n = n ! :=
    card_perm_apply_eq_self
  rw [div_eq_one_iff_eq (by exact_mod_cast (Nat.factorial_pos n).ne')]
  have : ∑ σ : Perm (Fin n), (univ.filter fun i : Fin n => σ i = i).card = n ! := by
    rw [h]
    have e : ∀ i : Fin n, (univ.filter fun σ : Perm (Fin n) => σ i = i).card = n ! / n := fun i => by
      rw [← hall i, Nat.mul_div_cancel _ hn]
    simp only [e, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Nat.mul_div_cancel' ⟨_, (hall ⟨0, hn⟩).symm.trans (mul_comm _ _)⟩]
  exact_mod_cast this

open Equiv Finset in
/-- For `i ≠ j`, half of the permutations invert the pair `(i, j)`: `σ ↦ σ * swap i j` exchanges
`{σ j < σ i}` and `{σ i < σ j}`, which partition the permutations. -/
theorem card_perm_lt_mul_two {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    (univ.filter fun σ : Perm (Fin n) => σ j < σ i).card * 2 = n ! := by
  have hb : (univ.filter fun σ : Perm (Fin n) => σ j < σ i).card =
      (univ.filter fun σ : Perm (Fin n) => σ i < σ j).card := by
    refine card_bij (fun σ _ => σ * swap i j) (fun σ hσ => ?_) (fun σ _ τ _ h => ?_)
      (fun τ hτ => ⟨τ * swap i j, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simpa [Perm.mul_apply, swap_apply_left, swap_apply_right] using hσ
    · exact mul_right_cancel h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      simpa [Perm.mul_apply, swap_apply_left, swap_apply_right] using hτ
    · simp [mul_assoc]
  have hu := card_filter_add_card_filter_not (s := (univ : Finset (Perm (Fin n))))
    (fun σ : Perm (Fin n) => σ j < σ i)
  have hn : (univ.filter fun σ : Perm (Fin n) => ¬σ j < σ i) =
      univ.filter fun σ : Perm (Fin n) => σ i < σ j := by
    refine filter_congr fun σ _ => ?_
    rw [not_lt, le_iff_lt_or_eq, or_iff_left fun e => h (σ.injective e)]
  rw [hn, ← hb, card_univ, Fintype.card_perm, Fintype.card_fin] at hu
  omega

open Equiv Finset in
/-- **A random permutation has `n(n − 1)/4` inversions on average**:
`(1/n!) ∑_σ #{(i, j) : i < j, σ j < σ i} = n(n − 1)/4`, each of the `C(n, 2)` pairs being inverted
by half of the permutations. -/
theorem sum_card_inversions_perm (n : ℕ) :
    (∑ σ : Perm (Fin n),
        ((univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1).card : ℝ)) / n ! =
      n * (n - 1) / 4 := by
  have h : ∑ σ : Perm (Fin n), (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1).card =
      ∑ p ∈ univ.filter fun p : Fin n × Fin n => p.1 < p.2,
        (univ.filter fun σ : Perm (Fin n) => σ p.2 < σ p.1).card := by
    simp only [Finset.card_filter, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp <;> simp [hp]
  have h2 : (∑ σ : Perm (Fin n),
      (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1).card) * 2 =
        n.choose 2 * n ! := by
    rw [h, Finset.sum_mul, ← Fintype.card_fin n, ← Fintype.card_product_filter_lt,
      Fintype.card_fin, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
    exact Finset.sum_congr rfl fun p hp =>
      card_perm_lt_mul_two (Finset.mem_filter.1 hp).2.ne
  have h3 : ((∑ σ : Perm (Fin n),
      (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1).card : ℕ) : ℝ) * 2 =
      (n * (n - 1) / 2) * n ! := by
    rw [← Nat.cast_ofNat, ← Nat.cast_mul, h2, Nat.cast_mul, Nat.cast_choose_two]
    norm_num
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  push_cast at h3
  rw [div_eq_iff hf.ne']
  linarith

open Equiv Finset in
/-- **A random permutation of `n + 1` points has `n/2` descents on average**:
`(1/(n + 1)!) ∑_σ #{i < n : σ(i + 1) < σ i} = n/2`, each position being a descent for half of the
permutations. -/
theorem sum_card_descents_perm (n : ℕ) :
    (∑ σ : Perm (Fin (n + 1)),
        ((univ.filter fun i : Fin n => σ i.succ < σ i.castSucc).card : ℝ)) / (n + 1)! =
      n / 2 := by
  have h : ∑ σ : Perm (Fin (n + 1)), (univ.filter fun i : Fin n => σ i.succ < σ i.castSucc).card =
      ∑ i : Fin n, (univ.filter fun σ : Perm (Fin (n + 1)) => σ i.succ < σ i.castSucc).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h2 : (∑ σ : Perm (Fin (n + 1)),
      (univ.filter fun i : Fin n => σ i.succ < σ i.castSucc).card) * 2 = n * (n + 1)! := by
    rw [h, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun i _ => card_perm_lt_mul_two (Fin.castSucc_lt_succ (i := i)).ne]
    simp
  have hf : (0 : ℝ) < (n + 1)! := by exact_mod_cast Nat.factorial_pos (n + 1)
  have h3 : ((∑ σ : Perm (Fin (n + 1)),
      (univ.filter fun i : Fin n => σ i.succ < σ i.castSucc).card : ℕ) : ℝ) * 2 =
      n * (n + 1)! := by exact_mod_cast h2
  push_cast at h3
  rw [div_eq_iff hf.ne']
  linarith

open Equiv Finset in
/-- The maximum of `σ` on `{0, …, k}` is equally likely at each of the `k + 1` positions: `σ ↦ σ
swap k m` maps `{σ : σ k is the maximum}` onto `{σ : σ m is the maximum}`, and these sets partition
the permutations. -/
theorem card_perm_record_mul {n : ℕ} (k : Fin n) :
    (univ.filter fun σ : Perm (Fin n) => ∀ j < k, σ j < σ k).card * ((k : ℕ) + 1) = n ! := by
  set B : Fin n → Finset (Perm (Fin n)) := fun m =>
    univ.filter fun σ => ∀ j ≤ k, j ≠ m → σ j < σ m
  have hA : (univ.filter fun σ : Perm (Fin n) => ∀ j < k, σ j < σ k) = B k := by
    refine filter_congr fun σ _ => ⟨fun h j hj hjk => h j (lt_of_le_of_ne hj hjk),
      fun h j hj => h j hj.le hj.ne⟩
  have hB : ∀ m ∈ Finset.Iic k, (B m).card = (B k).card := fun m hm => by
    rw [Finset.mem_Iic] at hm
    symm
    refine card_bij (fun σ _ => σ * swap k m) (fun σ hσ => ?_) (fun σ _ τ _ h => mul_right_cancel h)
      (fun τ hτ => ⟨τ * swap k m, ?_, by simp [mul_assoc]⟩)
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro j hj hjm
      rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right]
      by_cases hjk : j = k
      · subst hjk
        rw [swap_apply_left]
        exact hσ m hm (Ne.symm hjm)
      · rw [swap_apply_of_ne_of_ne hjk hjm]
        exact hσ j hj hjk
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      intro j hj hjk
      rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left]
      by_cases hjm : j = m
      · subst hjm
        rw [swap_apply_right]
        exact hτ k le_rfl (Ne.symm hjk)
      · rw [swap_apply_of_ne_of_ne hjk hjm]
        exact hτ j hj hjm
  have hU : (univ : Finset (Perm (Fin n))) = (Finset.Iic k).biUnion B := by
    ext σ
    simp only [Finset.mem_univ, true_iff, Finset.mem_biUnion, Finset.mem_Iic]
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.Iic k) σ ⟨k, Finset.mem_Iic.2 le_rfl⟩
    refine ⟨m, Finset.mem_Iic.1 hm, ?_⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j hj hjm => lt_of_le_of_ne (hmax j (Finset.mem_Iic.2 hj)) (fun e => hjm (σ.injective e))
  have hD : (↑(Finset.Iic k) : Set (Fin n)).PairwiseDisjoint B := by
    intro m hm m' hm' hmm'
    rw [Finset.coe_Iic, Set.mem_Iic] at hm hm'
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm (h1 m' hm' (Ne.symm hmm')) (h2 m hm hmm')
  have := congrArg Finset.card hU
  rw [card_univ, Fintype.card_perm, Fintype.card_fin, card_biUnion hD,
    Finset.sum_congr rfl hB, sum_const, Fin.card_Iic, smul_eq_mul] at this
  rw [hA, this, mul_comm]

open Equiv Finset in
/-- **A random permutation has `1 + 1/2 + ⋯ + 1/n` records on average**: position `k` is a record
(`σ j < σ k` for all `j < k`) for `n!/(k + 1)` permutations, so
`(1/n!) ∑_σ #{records of σ} = ∑_{k < n} 1/(k + 1)`. -/
theorem sum_card_records_perm (n : ℕ) :
    (∑ σ : Perm (Fin n), ((univ.filter fun k : Fin n => ∀ j < k, σ j < σ k).card : ℝ)) / n ! =
      ∑ k ∈ range n, 1 / ((k : ℝ) + 1) := by
  have h : ∑ σ : Perm (Fin n), ((univ.filter fun k : Fin n => ∀ j < k, σ j < σ k).card : ℝ) =
      ∑ k : Fin n, ((univ.filter fun σ : Perm (Fin n) => ∀ j < k, σ j < σ k).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have hk : ∀ k : Fin n, ((univ.filter fun σ : Perm (Fin n) => ∀ j < k, σ j < σ k).card : ℝ) =
      n ! * (1 / ((k : ℕ) + 1 : ℝ)) := fun k => by
    have e : ((univ.filter fun σ : Perm (Fin n) => ∀ j < k, σ j < σ k).card : ℝ) *
        ((k : ℕ) + 1 : ℝ) = n ! := by exact_mod_cast card_perm_record_mul k
    have hk1 : (0 : ℝ) < (k : ℕ) + 1 := by positivity
    field_simp
    linarith
  rw [h, Finset.sum_congr rfl fun k _ => hk k, ← Finset.mul_sum, mul_div_cancel_left₀ _ hf.ne',
    Fin.sum_univ_eq_sum_range (fun k => 1 / ((k : ℝ) + 1)) n]

/-- **A Poisson count is even with probability `(1 + e^{−2r})/2`**: `P(N even) = e^{−r} cosh r` for
`N ~ Po(r)`, by the even part of the exponential series. -/
theorem measureReal_poissonMeasure_even (r : ℝ≥0) :
    (poissonMeasure r).real {k | Even k} = (1 + Real.exp (-(2 * r))) / 2 := by
  rw [← integral_indicator_one (Set.to_countable _).measurableSet, integral_poissonMeasure]
  have h : HasSum (fun n : ℕ => (Real.exp (-r) * r ^ n / (n)!) • ({k : ℕ | Even k}.indicator 1 n : ℝ))
      (Real.exp (-r) * Real.cosh r) := by
    rw [← (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0)).hasSum_iff]
    · convert (Real.hasSum_cosh r).mul_left (Real.exp (-r)) using 1
      funext n
      simp [Function.comp, mul_div_assoc]
    · intro x hx
      have : ¬Even x := fun ⟨k, hk⟩ => hx ⟨k, by simp only; omega⟩
      simp [this]
  rw [h.tsum_eq, Real.cosh_eq]
  have e1 : Real.exp (-(r : ℝ)) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (-(r : ℝ)) * Real.exp (-r) = Real.exp (-(2 * r)) := by rw [← Real.exp_add]; ring_nf
  linear_combination e1 / 2 + e2 / 2

/-- **A binomial count is even with probability `(1 + (1 − 2p)ⁿ)/2`**: averaging the binomial
expansions of `((1 − p) + p)ⁿ` and `((1 − p) − p)ⁿ` keeps the even terms. -/
theorem measureReal_binomial_even (n : ℕ) (p : unitInterval) :
    (binomial n p).real {k | Even k} = (1 + (1 - 2 * (p : ℝ)) ^ n) / 2 := by
  rw [← integral_indicator_one (Set.to_countable _).measurableSet, integral_binomial]
  have hind : ∀ k : ℕ, ({k : ℕ | Even k}.indicator 1 k : ℝ) = (1 + (-1) ^ k) / 2 := fun k => by
    rcases Nat.even_or_odd k with h | h
    · simp [h, h.neg_one_pow]
    · simp [Nat.not_even_iff_odd.2 h, h.neg_one_pow]
  have e : Finset.Iic n = Finset.range (n + 1) := (Nat.range_succ_eq_Iic n).symm
  simp_rw [hind, smul_eq_mul, e]
  have h1 := add_pow (p : ℝ) (1 - p) n
  have h2 := add_pow (-(p : ℝ)) (1 - p) n
  rw [show (p : ℝ) + (1 - p) = 1 by ring, one_pow] at h1
  rw [show -(p : ℝ) + (1 - p) = 1 - 2 * p by ring] at h2
  have : ∑ k ∈ Finset.range (n + 1), (n.choose k * (p : ℝ) ^ k * (1 - p) ^ (n - k)) *
      ((1 + (-1) ^ k) / 2) = (∑ k ∈ Finset.range (n + 1), (p : ℝ) ^ k * (1 - p) ^ (n - k) *
        n.choose k + ∑ k ∈ Finset.range (n + 1), (-(p : ℝ)) ^ k * (1 - p) ^ (n - k) *
        n.choose k) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow]
    ring
  rw [this, ← h1, ← h2]

/-- **A geometric count is even with probability `1/(2 − p)`**: `∑ₙ p (1 − p)^{2n} = p/(1 − (1 − p)²)`
for `N ~ Geom(p)`, `p ≠ 0`. -/
theorem measureReal_geometricMeasure_even {p : unitInterval} (hp : p ≠ 0) :
    (geometricMeasure p).real {k | Even k} = 1 / (2 - (p : ℝ)) := by
  have hp0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (Ne.symm fun h => hp (Subtype.ext h))
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  rw [← integral_indicator_one (Set.to_countable _).measurableSet, integral_geometricMeasure hp]
  have hq : ((1 - (p : ℝ)) ^ 2) < 1 := by nlinarith
  have hq0 : 0 ≤ (1 - (p : ℝ)) ^ 2 := sq_nonneg _
  have h : HasSum (fun n : ℕ => ((1 - (p : ℝ)) ^ n * p) • ({k : ℕ | Even k}.indicator 1 n : ℝ))
      (p * (1 - (1 - (p : ℝ)) ^ 2)⁻¹) := by
    rw [← (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0)).hasSum_iff]
    · convert (hasSum_geometric_of_lt_one hq0 hq).mul_left (p : ℝ) using 1
      funext n
      simp [Function.comp, pow_mul]
      ring
    · intro x hx
      have : ¬Even x := fun ⟨k, hk⟩ => hx ⟨k, by simp only; omega⟩
      simp [this]
  rw [h.tsum_eq]
  have h2 : (0 : ℝ) < 2 - p := by linarith
  have h3 : 1 - (1 - (p : ℝ)) ^ 2 = p * (2 - p) := by ring
  rw [h3]
  field_simp

/-- **The uniform mixture of binomial laws is uniform**: with a uniformly distributed success
probability, the number of successes in `n` trials is uniform on `{0, …, n}`, `∫₀¹ C(n, k) xᵏ (1 − x)ⁿ⁻ᵏ dx = 1/(n + 1)`. -/
theorem integral_binomial_uniform {n k : ℕ} (hk : k ≤ n) :
    ∫ x, (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) ∂(volume.restrict (Ioo (0 : ℝ) 1)) =
      1 / ((n : ℝ) + 1) := by
  rw [← betaMeasure_one_one, integral_binomial_betaMeasure one_pos one_pos]
  have h11 : beta 1 1 = 1 := by
    simp only [beta]
    rw [show (1 : ℝ) + 1 = 1 + 1 by rfl, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    norm_num
  have hb : beta (1 + k) (1 + (n - k : ℕ)) = k ! * (n - k)! / (n + 1)! := by
    simp only [beta]
    rw [show (1 : ℝ) + k = (k : ℝ) + 1 by ring,
      show (1 : ℝ) + (n - k : ℕ) = ((n - k : ℕ) : ℝ) + 1 by ring,
      show (k : ℝ) + 1 + (((n - k : ℕ) : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) + 1 by
        push_cast [Nat.cast_sub hk]; ring,
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  rw [h11, hb, div_one]
  have hc : (n.choose k : ℝ) * k ! * (n - k)! = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [Nat.factorial_succ n]
  push_cast
  rw [← mul_div_assoc, ← mul_assoc, hc]
  field_simp

open Equiv Finset in
/-- For `i ≠ j`, the permutations fixing both `i` and `j` are `n!/(n(n − 1))` in number: the fibres
of `σ ↦ (σ i, σ j)` over the `n(n − 1)` pairs of distinct points are equinumerous, by `σ ↦ τ σ` with
`τ i = a`, `τ j = b`. -/
theorem card_perm_apply_eq_self_two {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (univ.filter fun σ : Perm (Fin n) => σ i = i ∧ σ j = j).card * (n * (n - 1)) = n ! := by
  have hfib : ∀ p ∈ (univ : Finset (Fin n)).offDiag,
      (univ.filter fun σ : Perm (Fin n) => σ i = p.1 ∧ σ j = p.2).card =
        (univ.filter fun σ : Perm (Fin n) => σ i = i ∧ σ j = j).card := fun p hp => by
    obtain ⟨a, b⟩ := p
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
    set τ : Perm (Fin n) := swap (swap i a j) b * swap i a
    have hτi : τ i = a := by
      simp only [τ, Perm.mul_apply, swap_apply_left]
      refine swap_apply_of_ne_of_ne ?_ hp
      intro h
      by_cases hja : j = a
      · subst hja
        rw [swap_apply_right] at h
        exact hij h.symm
      · rw [swap_apply_of_ne_of_ne hij.symm hja] at h
        exact hja h.symm
    have hτj : τ j = b := by simp [τ, Perm.mul_apply]
    symm
    refine card_bij (fun σ _ => τ * σ) (fun σ hσ => ?_) (fun σ _ ρ _ h => mul_left_cancel h)
      (fun ρ hρ => ⟨τ⁻¹ * ρ, ?_, by simp [← mul_assoc]⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [Perm.mul_apply, hσ.1, hσ.2, hτi, hτj]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      rw [Perm.mul_apply, Perm.mul_apply, hρ.1, hρ.2, Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq]
      exact ⟨hτi.symm, hτj.symm⟩
  have hsum : ∑ p ∈ (univ : Finset (Fin n)).offDiag,
      (univ.filter fun σ : Perm (Fin n) => σ i = p.1 ∧ σ j = p.2).card = n ! := by
    have hcard := card_eq_sum_card_fiberwise (s := (univ : Finset (Perm (Fin n))))
      (t := (univ : Finset (Fin n)).offDiag) (f := fun σ : Perm (Fin n) => (σ i, σ j))
      (fun σ _ => by
        rw [Finset.mem_coe, Finset.mem_offDiag]
        exact ⟨Finset.mem_univ _, Finset.mem_univ _, fun h => hij (σ.injective h)⟩)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin] at hcard
    rw [hcard]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
  rw [← hsum, Finset.sum_congr rfl hfib, sum_const, smul_eq_mul, offDiag_card, card_univ,
    Fintype.card_fin, mul_comm, Nat.mul_sub_one]

open Equiv Finset in
/-- **The number of fixed points of a random permutation has variance `1`**: for `n ≥ 2`,
`(1/n!) ∑_σ #{i : σ i = i}² = 2`, the pairs `i ≠ j` contributing `n(n − 1) · (n − 2)!` and the
diagonal `n · (n − 1)!`; with mean `1` the variance is `1`. -/
theorem sum_card_fixedPoints_sq_perm {n : ℕ} (hn : 2 ≤ n) :
    (∑ σ : Perm (Fin n), (Finset.card (univ.filter fun i : Fin n => σ i = i) : ℝ) ^ 2) / n ! = 2 := by
  have hsq : ∀ σ : Perm (Fin n), (Finset.card (univ.filter fun i : Fin n => σ i = i) : ℝ) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, if σ i = i ∧ σ j = j then (1 : ℝ) else 0 := fun σ => by
    rw [Finset.card_filter, Nat.cast_sum, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : σ i = i <;> by_cases hj : σ j = j <;> simp [hi, hj]
  have hswap : ∑ σ : Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n,
      (if σ i = i ∧ σ j = j then (1 : ℝ) else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((univ.filter fun σ : Perm (Fin n) => σ i = i ∧ σ j = j).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hone : ∀ i : Fin n,
      ((univ.filter fun σ : Perm (Fin n) => σ i = i ∧ σ i = i).card : ℝ) = n ! / n := fun i => by
    have h := card_perm_apply_eq_self i
    simp only [and_self]
    rw [eq_div_iff hn0.ne']
    exact_mod_cast h
  have htwo : ∀ i j : Fin n, i ≠ j →
      ((univ.filter fun σ : Perm (Fin n) => σ i = i ∧ σ j = j).card : ℝ) =
        n ! / (n * (n - 1)) := fun i j hij => by
    have h := card_perm_apply_eq_self_two hij
    rw [eq_div_iff (by positivity)]
    have e : ((n * (n - 1) : ℕ) : ℝ) = n * (n - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
    rw [← e]
    exact_mod_cast h
  have hrow : ∀ i : Fin n, ∑ j : Fin n,
      ((univ.filter fun σ : Perm (Fin n) => σ i = i ∧ σ j = j).card : ℝ) = 2 * n ! / n := fun i => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hone,
      Finset.sum_congr rfl fun j hj => htwo i j (Finset.ne_of_mem_erase hj).symm, sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega)]
    field_simp
    ring
  simp_rw [hsq]
  rw [hswap, Finset.sum_congr rfl fun i _ => hrow i, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- **Two geometric counts tie with probability `p/(2 − p)`**: `P(X = Y) = ∑ₙ ((1 − p)ⁿ p)² =
p²/(1 − (1 − p)²)` for independent `X, Y ~ Geom(p)`. -/
theorem measureReal_prod_geometricMeasure_eq {p : unitInterval} (hp : p ≠ 0) :
    ((geometricMeasure p).prod (geometricMeasure p)).real {q : ℕ × ℕ | q.1 = q.2} =
      p / (2 - p) := by
  have hp0 : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (Ne.symm fun h => hp (Subtype.ext h))
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hS : {q : ℕ × ℕ | q.1 = q.2} = ⋃ n : ℕ, {n} ×ˢ {n} := by
    ext q; simp only [mem_ofPred_eq, mem_iUnion, singleton_prod_singleton, mem_singleton_iff]
    exact ⟨fun h => ⟨q.1, Prod.ext rfl h.symm⟩, fun ⟨n, h⟩ => by rw [h]⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => ({n} ×ˢ {n} : Set (ℕ × ℕ))) :=
    fun m n hmn => by
      simp only [Function.onFun, singleton_prod_singleton, disjoint_singleton]
      exact fun h => hmn (Prod.ext_iff.1 h).1
  have hq : 0 ≤ 1 - (p : ℝ) := by linarith
  have hr : (1 - (p : ℝ)) ^ 2 < 1 := by nlinarith
  have hsum : Summable fun n : ℕ => ((1 - (p : ℝ)) ^ n * p) ^ 2 := by
    simp_rw [mul_pow, ← pow_mul, pow_mul']
    exact (summable_geometric_of_lt_one (by positivity) hr).mul_right _
  rw [measureReal_def, hS, measure_iUnion hdisj fun _ =>
      (measurableSet_singleton _).prod (measurableSet_singleton _)]
  simp_rw [Measure.prod_prod, geometricMeasure_singleton hp,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (1 - p) ^ _ * p), ← sq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => by positivity)]
  simp_rw [mul_pow, ← pow_mul, pow_mul']
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) hr]
  have h2 : 0 < 2 - (p : ℝ) := by linarith
  field_simp
  ring


/-- **The tie of two binomial counts**: `P(X = Y) = ∑_{k ≤ n} (C(n, k) pᵏ (1 − p)ⁿ⁻ᵏ)²` for
independent `X, Y ~ Bin(n, p)`, the diagonal of `ℕ × ℕ` being the disjoint union of its points. -/
theorem measureReal_prod_binomial_eq (n : ℕ) (p : unitInterval) :
    ((binomial n p).prod (binomial n p)).real {q : ℕ × ℕ | q.1 = q.2} =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k) * (p : ℝ) ^ k * (1 - p) ^ (n - k)) ^ 2 := by
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  set a : ℕ → ℝ := fun k => (n.choose k) * (p : ℝ) ^ k * (1 - p) ^ (n - k) with ha_def
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    have : 0 ≤ 1 - (p : ℝ) := by linarith
    positivity
  have hS : {q : ℕ × ℕ | q.1 = q.2} = ⋃ k : ℕ, {k} ×ˢ {k} := by
    ext q; simp only [mem_ofPred_eq, mem_iUnion, singleton_prod_singleton, mem_singleton_iff]
    exact ⟨fun h => ⟨q.1, Prod.ext rfl h.symm⟩, fun ⟨n, h⟩ => by rw [h]⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => ({k} ×ˢ {k} : Set (ℕ × ℕ))) :=
    fun m k hmk => by
      simp only [Function.onFun, singleton_prod_singleton, disjoint_singleton]
      exact fun h => hmk (Prod.ext_iff.1 h).1
  have hsing : ∀ k, binomial n p {k} = ENNReal.ofReal (a k) := fun k => by
    rw [← ofReal_measureReal (measure_ne_top _ _), binomial_real_singleton]
  have hzero : ∀ k ∉ Finset.range (n + 1), a k ^ 2 = 0 := fun k hk => by
    rw [Finset.mem_range, not_lt] at hk
    simp [ha_def, Nat.choose_eq_zero_of_lt (by omega : n < k)]
  have hsum : Summable fun k => a k ^ 2 := summable_of_ne_finset_zero hzero
  rw [measureReal_def, hS, measure_iUnion hdisj fun _ =>
      (measurableSet_singleton _).prod (measurableSet_singleton _)]
  simp_rw [Measure.prod_prod, hsing, ← ENNReal.ofReal_mul (ha0 _), ← sq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => by positivity), tsum_eq_sum hzero]

/-- **Two fair binomial counts tie with probability `C(2n, n)/4ⁿ`**: for independent
`X, Y ~ Bin(n, ½)`, by `∑_k C(n, k)² = C(2n, n)`. -/
theorem measureReal_prod_binomial_half_eq (n : ℕ) {p : unitInterval} (hp : (p : ℝ) = 1 / 2) :
    ((binomial n p).prod (binomial n p)).real {q : ℕ × ℕ | q.1 = q.2} =
      ((2 * n).choose n : ℝ) / 4 ^ n := by
  rw [measureReal_prod_binomial_eq, ← Nat.sum_range_choose_sq, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [hp, Nat.cast_pow]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk,
    mul_pow, ← pow_mul, show (4 : ℝ) ^ n = 2 ^ (n * 2) by rw [pow_mul']; norm_num]
  field_simp
  rw [mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one]


open Finset in
/-- `(n − 1)ⁿ` maps `Fin n → Fin n` have no fixed point. -/
theorem card_forall_apply_ne_self (n : ℕ) :
    #{f : Fin n → Fin n | ∀ i, f i ≠ i} = (n - 1) ^ n := by
  have : ({f : Fin n → Fin n | ∀ i, f i ≠ i} : Finset _) =
      Fintype.piFinset fun i => univ.erase i := by
    ext f; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  simp [Finset.card_erase_of_mem]

open Finset in
/-- `(n − 1)ⁿ` maps `Fin n → Fin n` miss a given point `j`. -/
theorem card_forall_apply_ne (n : ℕ) (j : Fin n) :
    #{f : Fin n → Fin n | ∀ i, f i ≠ j} = (n - 1) ^ n := by
  have : ({f : Fin n → Fin n | ∀ i, f i ≠ j} : Finset _) =
      Fintype.piFinset fun _ => univ.erase j := by
    ext f; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset]
  simp [Finset.card_erase_of_mem]

/-- **A random map has no fixed point with probability `→ 1/e`**: the proportion `(n − 1)ⁿ/nⁿ =
(1 − 1/n)ⁿ` of the maps `Fin n → Fin n` without a fixed point tends to `e^{−1}`. -/
theorem tendsto_card_forall_apply_ne_self_div :
    Tendsto (fun n : ℕ => (Finset.card {f : Fin n → Fin n | ∀ i, f i ≠ i} : ℝ) / n ^ n) atTop
      (𝓝 (rexp (-1))) := by
  refine (Real.tendsto_one_add_div_pow_exp (-1)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [card_forall_apply_ne_self, Nat.cast_pow, Nat.cast_sub hn, Nat.cast_one, ← div_pow]
  congr 1
  field_simp
  ring

open Finset in
/-- **The empty boxes**: `n` balls thrown independently and uniformly into `n` boxes leave on
average `n (1 − 1/n)ⁿ` boxes empty, a fraction tending to `1/e`; that is,
`∑_f #{j : j ∉ f(Fin n)} = n (n − 1)ⁿ` over the `nⁿ` maps `f`. -/
theorem sum_card_forall_apply_ne (n : ℕ) :
    ∑ f : Fin n → Fin n, #{j : Fin n | ∀ i, f i ≠ j} = n * (n - 1) ^ n := by
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  simp_rw [← sum_filter, ← card_eq_sum_ones]
  simp [card_forall_apply_ne]


open Finset in
/-- For `i ≠ j`, `n^{m−1}` of the maps `Fin m → Fin n` take the same value at `i` and `j`: such a
map is any map on the points other than `j`. -/
theorem card_apply_eq_apply {m n : ℕ} {i j : Fin m} (hij : i ≠ j) :
    #{f : Fin m → Fin n | f i = f j} = n ^ (m - 1) := by
  rw [← Fintype.card_subtype]
  have e : {f : Fin m → Fin n // f i = f j} ≃ ({l : Fin m // l ≠ j} → Fin n) :=
    { toFun := fun f l => f.1 l
      invFun := fun g => ⟨fun l => if h : l = j then g ⟨i, hij⟩ else g ⟨l, h⟩, by simp [hij]⟩
      left_inv := fun f => by
        ext l
        by_cases h : l = j
        · subst h; simp [f.2]
        · simp [h]
      right_inv := fun g => by
        ext ⟨l, hl⟩
        simp [hl] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  congr 1
  simp

open Finset in
/-- **The mean number of shared birthdays**: over the `nᵐ` maps `Fin m → Fin n`, the pairs
`i < j` with `f i = f j` number `C(m, 2) n^{m−1}` in all, so `m` people with birthdays uniform on
`n` days share `C(m, 2)/n` pairs of birthdays on average. -/
theorem sum_card_collisions (m n : ℕ) :
    ∑ f : Fin m → Fin n, #{p : Fin m × Fin m | p.1 < p.2 ∧ f p.1 = f p.2} =
      m.choose 2 * n ^ (m - 1) := by
  have h : ∑ f : Fin m → Fin n, #{p : Fin m × Fin m | p.1 < p.2 ∧ f p.1 = f p.2} =
      ∑ p ∈ univ.filter fun p : Fin m × Fin m => p.1 < p.2,
        #{f : Fin m → Fin n | f p.1 = f p.2} := by
    simp only [Finset.card_filter, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with hp <;> simp [hp]
  rw [h, ← Fintype.card_fin m, ← Fintype.card_product_filter_lt, Fintype.card_fin,
    Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
  exact Finset.sum_congr rfl fun p hp => card_apply_eq_apply (Finset.mem_filter.1 hp).2.ne


open Finset in
/-- **The agreements with a given map are binomial**: for `g : Fin m → Fin n`, `C(m, k) (n − 1)^{m − k}`
of the maps `Fin m → Fin n` agree with `g` at exactly `k` points — a set `S` of `k` points, and off
`S` any value but `g i`. -/
theorem card_card_apply_eq_apply_eq {m n : ℕ} (g : Fin m → Fin n) (k : ℕ) :
    #{f : Fin m → Fin n | #{i | f i = g i} = k} = m.choose k * (n - 1) ^ (m - k) := by
  have key : ∀ S : Finset (Fin m), #{f : Fin m → Fin n | ({i | f i = g i} : Finset _) = S} =
      (n - 1) ^ (m - #S) := fun S => by
    have : ({f : Fin m → Fin n | ({i | f i = g i} : Finset _) = S} : Finset _) =
        Fintype.piFinset fun i => if i ∈ S then {g i} else univ.erase (g i) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        Finset.ext_iff]
      refine forall_congr' fun i => ?_
      by_cases hi : i ∈ S <;> simp [hi]
    rw [this, Fintype.card_piFinset]
    simp only [apply_ite Finset.card, Finset.card_singleton,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    congr 1
    rw [filter_not, filter_mem_eq_inter, Finset.univ_inter,
      card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  rw [card_eq_sum_card_fiberwise (f := fun f : Fin m → Fin n => ({i | f i = g i} : Finset _))
    (t := powersetCard k univ) fun f hf => by
      simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.mem_filter] at hf ⊢
      exact ⟨Finset.subset_univ _, hf.2⟩]
  rw [sum_congr rfl fun S hS => ?_, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    smul_eq_mul]
  rw [← (mem_powersetCard.1 hS).2, ← key S]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by rw [h], h⟩

open Finset in
/-- **The fixed points of a random map are binomial**: `C(n, k) (n − 1)ⁿ⁻ᵏ` of the maps
`Fin n → Fin n` have exactly `k` fixed points, the agreements with the identity. -/
theorem card_card_fixedPoints_eq (n k : ℕ) :
    #{f : Fin n → Fin n | #{i | f i = i} = k} = n.choose k * (n - 1) ^ (n - k) :=
  card_card_apply_eq_apply_eq id k

open Equiv Finset in
/-- **The rencontres numbers**: `C(n, k) Dₙ₋ₖ` permutations of `Fin n` have exactly `k` fixed
points, `Dₘ` the number of derangements of `m` points — those fixing exactly a set `S` are the
derangements of its complement. -/
theorem card_perm_card_fixedPoints_eq (n k : ℕ) :
    #{σ : Perm (Fin n) | #{i | σ i = i} = k} = n.choose k * numDerangements (n - k) := by
  have key : ∀ S : Finset (Fin n), #{σ : Perm (Fin n) | ({i | σ i = i} : Finset _) = S} =
      numDerangements (n - #S) := fun S => by
    rw [← Fintype.card_subtype]
    have e : {σ : Perm (Fin n) // ({i | σ i = i} : Finset _) = S} ≃
        derangements {a : Fin n // a ∉ S} :=
      ((derangements.subtypeEquiv fun a : Fin n => a ∉ S).trans
        (subtypeEquivRight fun σ => by
          simp only [not_not, Function.mem_fixedPoints, Function.IsFixedPt, Finset.ext_iff,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact forall_congr' fun a => Iff.comm)).symm
    rw [Fintype.card_congr e, card_derangements_eq_numDerangements, Fintype.card_subtype]
    congr 1
    rw [filter_not, filter_mem_eq_inter, Finset.univ_inter,
      card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  rw [card_eq_sum_card_fiberwise (f := fun σ : Perm (Fin n) => ({i | σ i = i} : Finset _))
    (t := powersetCard k univ) fun σ hσ => by
      simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.mem_filter] at hσ ⊢
      exact ⟨Finset.subset_univ _, hσ.2⟩]
  rw [sum_congr rfl fun S hS => ?_, sum_const, card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  rw [← (mem_powersetCard.1 hS).2, ← key S]
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by rw [h], h⟩

open Equiv Finset in
/-- **The fixed points of a random permutation are asymptotically Poisson**: the proportion of the
permutations of `Fin n` with exactly `k` fixed points, `C(n, k) Dₙ₋ₖ/n! = (Dₙ₋ₖ/(n − k)!)/k!`,
tends to `e^{−1}/k!`. -/
theorem tendsto_card_perm_card_fixedPoints_eq_div (k : ℕ) :
    Tendsto (fun n : ℕ => (#{σ : Perm (Fin n) | #{i | σ i = i} = k} : ℝ) / n !) atTop
      (𝓝 (rexp (-1) / k !)) := by
  have h := (numDerangements_tendsto_inv_e.comp (tendsto_sub_atTop_nat k)).div_const (k ! : ℝ)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  simp only [Function.comp_apply]
  rw [card_perm_card_fixedPoints_eq, Nat.cast_mul]
  have hc := Nat.choose_mul_factorial_mul_factorial hn
  have hk : (k ! : ℝ) ≠ 0 := by positivity
  have hnk : ((n - k)! : ℝ) ≠ 0 := by positivity
  have hcR : (n.choose k : ℝ) * k ! * (n - k)! = n ! := by exact_mod_cast hc
  have hch : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  rw [← hcR]
  field_simp


open Equiv Finset in
/-- **A random permutation is a single `k`-cycle with probability `1/(k (n − k)!)`**: of the `n!`
permutations of `Fin n`, `(k − 1)! C(n, k)` are a `k`-cycle fixing the other points, `2 ≤ k ≤ n`;
for `k = n`, a random permutation is cyclic with probability `1/n`. -/
theorem card_perm_cycleType_singleton_div {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (#{σ : Perm (Fin n) | σ.cycleType = {k}} : ℝ) / n ! = 1 / (k * (n - k)!) := by
  rw [Perm.card_of_cycleType_singleton hk (by rwa [Fintype.card_fin]), Fintype.card_fin,
    Nat.cast_mul, Nat.cast_choose ℝ hkn]
  have h1 : (k : ℝ) * (k - 1)! = k ! := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
  have hk0 : ((k - 1)! : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) ≠ 0 := by positivity
  have h2 : ((n - k)! : ℝ) ≠ 0 := by positivity
  have h3 : (n ! : ℝ) ≠ 0 := by positivity
  rw [← h1]
  field_simp


open Equiv Finset in
/-- `(n − #T)!` permutations of `Fin n` fix a set `T` pointwise: they are the permutations of its
complement. -/
theorem card_perm_forall_mem_apply_eq (n : ℕ) (T : Finset (Fin n)) :
    #{σ : Perm (Fin n) | ∀ a ∈ T, σ a = a} = (n - #T)! := by
  rw [← Fintype.card_subtype]
  have e : {σ : Perm (Fin n) // ∀ a ∈ T, σ a = a} ≃ Perm {a : Fin n // a ∉ T} :=
    ((Perm.subtypeEquivSubtypePerm fun a : Fin n => a ∉ T).trans
      (subtypeEquivRight fun σ => by simp only [not_not])).symm
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_subtype]
  congr 1
  rw [filter_not, filter_mem_eq_inter, Finset.univ_inter,
    card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]

open Equiv Finset in
/-- A cycle `c` of `Fin n` with `k` points is a cycle of `(n − k)!` permutations: `σ` has the cycle
`c` iff `c⁻¹ σ` fixes the support of `c`. -/
theorem card_perm_mem_cycleFactorsFinset {n : ℕ} {c : Perm (Fin n)} (hc : c.IsCycle) :
    #{σ : Perm (Fin n) | c ∈ σ.cycleFactorsFinset} = (n - #c.support)! := by
  rw [← card_perm_forall_mem_apply_eq]
  refine card_bij' (fun σ _ => c⁻¹ * σ) (fun τ _ => c * τ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Perm.mem_cycleFactorsFinset_iff] at hσ ⊢
    intro a ha
    rw [Perm.mul_apply, ← hσ.2 a ha]
    simp
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Perm.mem_cycleFactorsFinset_iff] at hτ ⊢
    exact ⟨hc, fun a ha => by rw [Perm.mul_apply, hτ a ha]⟩
  · intro σ _; simp
  · intro τ _; simp

open Equiv Finset in
/-- **A random permutation has `1/k` cycles of length `k` on average**, `2 ≤ k ≤ n`:
`k ∑_σ #{k-cycles of σ} = n!`. Each of the `(k − 1)! C(n, k)` cycles of length `k` is a cycle of
`(n − k)!` permutations. -/
theorem sum_card_cycleFactorsFinset_card_support_eq_mul {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (∑ σ : Perm (Fin n), #{c ∈ σ.cycleFactorsFinset | #c.support = k}) * k = n ! := by
  classical
  have hcyc : ∀ c : Perm (Fin n), c.cycleType = {k} ↔ c.IsCycle ∧ #c.support = k := fun c => by
    constructor
    · intro h
      have h1 : c.IsCycle := Perm.card_cycleType_eq_one.1 (by rw [h]; rfl)
      refine ⟨h1, ?_⟩
      rw [h1.cycleType] at h
      exact Multiset.singleton_inj.1 h
    · rintro ⟨h1, h2⟩
      rw [h1.cycleType, h2]
  have hC : #{c : Perm (Fin n) | c.IsCycle ∧ #c.support = k} = (k - 1)! * n.choose k := by
    have h := Perm.card_of_cycleType_singleton (α := Fin n) hk (by rw [Fintype.card_fin]; exact hkn)
    rw [Fintype.card_fin] at h
    rw [← h]
    congr 1
    ext c
    simp [hcyc]
  have hswap : ∑ σ : Perm (Fin n), #{c ∈ σ.cycleFactorsFinset | #c.support = k} =
      ∑ c ∈ Finset.univ.filter (fun c : Perm (Fin n) => c.IsCycle ∧ #c.support = k),
        #{σ : Perm (Fin n) | c ∈ σ.cycleFactorsFinset} := by
    have : ∀ σ : Perm (Fin n), #{c ∈ σ.cycleFactorsFinset | #c.support = k} =
        ∑ c : Perm (Fin n), if c ∈ σ.cycleFactorsFinset ∧ #c.support = k then 1 else 0 := by
      intro σ
      rw [Finset.card_filter, ← Finset.sum_filter, ← Finset.sum_filter]
      congr 1
      ext c
      simp
    simp_rw [this]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c.IsCycle ∧ #c.support = k
    · simp only [hc, and_self, ↓reduceIte, and_true]
      rw [Finset.card_filter]
    · simp only [hc, ↓reduceIte]
      refine Finset.sum_eq_zero fun σ _ => ?_
      simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      intro h1 h2
      exact hc ⟨(Perm.mem_cycleFactorsFinset_iff.1 h1).1, h2⟩
  rw [hswap, Finset.sum_congr rfl fun c hc => by
      rw [card_perm_mem_cycleFactorsFinset (Finset.mem_filter.1 hc).2.1,
        (Finset.mem_filter.1 hc).2.2],
    Finset.sum_const, smul_eq_mul, hC]
  rw [← Nat.choose_mul_factorial_mul_factorial hkn,
    ← Nat.mul_factorial_pred (n := k) (by omega)]
  ring

open Equiv Finset in
/-- **A random permutation has `1/2 + ⋯ + 1/n` cycles of length at least `2` on average**: the
cycle factors of `σ` have between `2` and `n` points, and there are `1/k` of length `k` on
average. -/
theorem sum_card_cycleFactorsFinset_perm (n : ℕ) :
    (∑ σ : Perm (Fin n), (#σ.cycleFactorsFinset : ℝ)) / n ! = ∑ k ∈ Finset.Icc 2 n, 1 / (k : ℝ) := by
  classical
  have hsplit : ∀ σ : Perm (Fin n), #σ.cycleFactorsFinset =
      ∑ k ∈ Finset.Icc 2 n, #{c ∈ σ.cycleFactorsFinset | #c.support = k} := fun σ => by
    rw [card_eq_sum_card_fiberwise (f := fun c : Perm (Fin n) => #c.support)
      (t := Finset.Icc 2 n) fun c hc => by
        have h := Perm.mem_cycleFactorsFinset_iff.1 hc
        rw [Finset.mem_coe, Finset.mem_Icc]
        exact ⟨h.1.two_le_card_support, by
          simpa using Finset.card_le_univ c.support⟩]
  have hf : (n ! : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hf, Finset.sum_mul]
  simp_rw [hsplit]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have h := sum_card_cycleFactorsFinset_card_support_eq_mul hk.1 hk.2
  have hk0 : (k : ℝ) ≠ 0 := by have := hk.1; positivity
  have h' : (∑ σ : Perm (Fin n), (#{c ∈ σ.cycleFactorsFinset | #c.support = k} : ℝ)) * k = n ! := by
    exact_mod_cast h
  field_simp
  linarith

open Equiv Finset in
/-- **A random permutation has `Hₙ = 1 + 1/2 + ⋯ + 1/n` cycles on average**, fixed points counted
as cycles of length `1`. -/
theorem sum_card_cycles_perm {n : ℕ} (hn : 0 < n) :
    (∑ σ : Perm (Fin n), ((#σ.cycleFactorsFinset : ℝ) + #{i | σ i = i})) / n ! =
      ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) := by
  rw [Finset.sum_add_distrib, add_div, sum_card_cycleFactorsFinset_perm, sum_card_fixedPoints_perm hn,
    ← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 1 ≤ n)]
  simp only [Nat.cast_one, div_one]
  rw [add_comm]
  congr 1


open Equiv Finset in
/-- **The long cycle of a random permutation**: for `n ≥ 2` a permutation of `Fin n` has at most
one cycle with more than `n/2` points, so it has one with probability `∑_{n/2 < k ≤ n} 1/k`. -/
theorem card_perm_exists_long_cycle_div {n : ℕ} (hn : 2 ≤ n) :
    (#{σ : Perm (Fin n) | ∃ c ∈ σ.cycleFactorsFinset, n < 2 * #c.support} : ℝ) / n ! =
      ∑ k ∈ Finset.Ioc (n / 2) n, 1 / (k : ℝ) := by
  classical
  -- at most one long cycle
  have hle : ∀ σ : Perm (Fin n), #{c ∈ σ.cycleFactorsFinset | n < 2 * #c.support} ≤ 1 := by
    intro σ
    rw [Finset.card_le_one]
    intro c₁ h₁ c₂ h₂
    by_contra hne
    rw [Finset.mem_filter] at h₁ h₂
    have hd := (σ.cycleFactorsFinset_pairwise_disjoint h₁.1 h₂.1 hne).disjoint_support
    have := Finset.card_union_of_disjoint hd
    have hu := Finset.card_le_univ (c₁.support ∪ c₂.support)
    rw [Fintype.card_fin] at hu
    omega
  have hind : ∀ σ : Perm (Fin n), (if ∃ c ∈ σ.cycleFactorsFinset, n < 2 * #c.support then 1 else 0) =
      #{c ∈ σ.cycleFactorsFinset | n < 2 * #c.support} := by
    intro σ
    split_ifs with h
    · obtain ⟨c, hc, hc'⟩ := h
      have hpos : 0 < #{c ∈ σ.cycleFactorsFinset | n < 2 * #c.support} :=
        Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hc, hc'⟩⟩
      have := hle σ
      omega
    · symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun c hc hc' => h ⟨c, hc, hc'⟩
  have hsplit : ∀ σ : Perm (Fin n), #{c ∈ σ.cycleFactorsFinset | n < 2 * #c.support} =
      ∑ k ∈ Finset.Ioc (n / 2) n, #{c ∈ σ.cycleFactorsFinset | #c.support = k} := fun σ => by
    rw [card_eq_sum_card_fiberwise (f := fun c : Perm (Fin n) => #c.support)
      (t := Finset.Ioc (n / 2) n) fun c hc => by
        rw [Finset.mem_coe, Finset.mem_filter] at hc
        rw [Finset.mem_coe, Finset.mem_Ioc]
        have := Finset.card_le_univ c.support
        rw [Fintype.card_fin] at this
        dsimp only
        omega]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    congr 1
    ext c
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · intro h; exact ⟨⟨h.1, by omega⟩, h.2⟩
  rw [Finset.card_filter]
  simp_rw [hind, hsplit]
  rw [Finset.sum_comm]
  have hf : (n ! : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hf, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Ioc] at hk
  have h := sum_card_cycleFactorsFinset_card_support_eq_mul (n := n) (k := k) (by omega) hk.2
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h' : (∑ σ : Perm (Fin n), (#{c ∈ σ.cycleFactorsFinset | #c.support = k} : ℝ)) * k = n ! := by
    exact_mod_cast h
  field_simp
  linarith

/-- **The hundred prisoners**: following their cycles, `100` prisoners each opening `50` of `100`
boxes all find their numbers exactly when the random permutation has no cycle longer than `50`,
with probability `1 − ∑_{50 < k ≤ 100} 1/k > 3/10`. -/
theorem one_sub_sum_Ioc_fifty_hundred_gt :
    3 / 10 < 1 - ∑ k ∈ Finset.Ioc (50 : ℕ) 100, 1 / (k : ℝ) := by
  rw [show Finset.Ioc (50 : ℕ) 100 = (Finset.range 50).map (addLeftEmbedding 51) by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    constructor
    · intro h; exact ⟨k - 51, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega]
  rw [Finset.sum_map]
  norm_num [Finset.sum_range_succ]


/-- **The harmonic tails**: `∑_{aₙ < k ≤ bₙ} 1/k → −log c` when `aₙ, bₙ → ∞` and `aₙ/bₙ → c > 0`;
it is `H_{bₙ} − H_{aₙ}`, and `Hₘ − log m → γ`. -/
theorem tendsto_sum_Ioc_inv {a b : ℕ → ℕ} {c : ℝ} (hc : 0 < c) (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) (hab : ∀ᶠ n in atTop, a n ≤ b n)
    (hratio : Tendsto (fun n => (a n : ℝ) / b n) atTop (𝓝 c)) :
    Tendsto (fun n => ∑ k ∈ Finset.Ioc (a n) (b n), 1 / (k : ℝ)) atTop (𝓝 (-Real.log c)) := by
  have hH : ∀ m : ℕ, (harmonic m : ℝ) = ∑ k ∈ Finset.Ioc 0 m, 1 / (k : ℝ) := fun m => by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [show Finset.Icc 1 m = Finset.Ioc 0 m by ext k; simp; omega]
    simp_rw [one_div]
  have hsum : ∀ᶠ n in atTop, ((harmonic (b n) : ℝ) - Real.log (b n)) -
      ((harmonic (a n) : ℝ) - Real.log (a n)) + (Real.log (b n) - Real.log (a n)) =
        ∑ k ∈ Finset.Ioc (a n) (b n), 1 / (k : ℝ) := by
    filter_upwards [hab] with n hn
    rw [hH, hH, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (a n)) hn]
    ring
  refine Tendsto.congr' hsum ?_
  have hγ := Real.tendsto_harmonic_sub_log
  have hlog : Tendsto (fun n => Real.log (b n) - Real.log (a n)) atTop (𝓝 (-Real.log c)) := by
    refine ((continuousAt_log hc.ne').tendsto.comp hratio).neg.congr' ?_
    filter_upwards [ha.eventually_ge_atTop 1, hb.eventually_ge_atTop 1] with n han hbn
    have ha' : (a n : ℝ) ≠ 0 := by positivity
    have hb' : (b n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    rw [Real.log_div ha' hb']
    ring
  simpa using ((hγ.comp hb).sub (hγ.comp ha)).add hlog

/-- `∑_{n/2 < k ≤ n} 1/k → log 2`, the harmonic tail with `⌊n/2⌋/n → 1/2`. -/
theorem tendsto_sum_Ioc_half_inv :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Ioc (n / 2) n, 1 / (k : ℝ)) atTop (𝓝 (Real.log 2)) := by
  -- `⌊n/2⌋/n → 1/2`
  have hratio : Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2)) := by
    have hlow : Tendsto (fun n : ℕ => (1 : ℝ) / 2 - 1 / (2 * n)) atTop (𝓝 (1 / 2)) := by
      have : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * n)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (1 / 2 : ℝ)
      simpa using tendsto_const_nhds.sub this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h3 : (n : ℝ) ≤ (n / 2 : ℕ) * 2 + 1 := by
        have := Nat.div_add_mod n 2
        have hm : n % 2 ≤ 1 := Nat.lt_succ_iff.1 (Nat.mod_lt n (by norm_num))
        have : (n : ℝ) = 2 * (n / 2 : ℕ) + (n % 2 : ℕ) := by exact_mod_cast this.symm
        have hm' : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hm
        linarith
      rw [le_div_iff₀ hn']
      field_simp
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ hn']
      have : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
      linarith
  have h := tendsto_sum_Ioc_inv (by norm_num) (Nat.tendsto_div_const_atTop (by norm_num : 2 ≠ 0))
    tendsto_id (Eventually.of_forall fun n => Nat.div_le_self n 2) hratio
  rwa [one_div, Real.log_inv, neg_neg] at h

open Equiv Finset in
/-- **The hundred prisoners, in the limit**: a random permutation of `n` points has a cycle longer
than `n/2` with probability tending to `log 2`, so the prisoners' cycle strategy succeeds with
probability tending to `1 − log 2`. -/
theorem tendsto_card_perm_exists_long_cycle_div :
    Tendsto (fun n : ℕ =>
        (#{σ : Perm (Fin n) | ∃ c ∈ σ.cycleFactorsFinset, n < 2 * #c.support} : ℝ) / n !)
      atTop (𝓝 (Real.log 2)) := by
  refine tendsto_sum_Ioc_half_inv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (card_perm_exists_long_cycle_div hn).symm


/-- **The inverse moment of a Poisson count**: `E[1/(N + 1)] = (1 − e^{−r})/r` for `N ~ Po(r)`,
`r > 0`, as `r^k/k! · 1/(k + 1) = r^{k+1}/(k + 1)! / r` and `∑_{k ≥ 0} r^{k+1}/(k + 1)! = eʳ − 1`. -/
theorem integral_inv_succ_poissonMeasure {r : ℝ≥0} (hr : 0 < r) :
    ∫ n, 1 / ((n : ℝ) + 1) ∂(poissonMeasure r) = (1 - rexp (-r)) / r := by
  rw [integral_poissonMeasure]
  have hr' : (0 : ℝ) < r := hr
  have he := NormedSpace.expSeries_div_hasSum_exp (r : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at he
  have he1 := (hasSum_nat_add_iff' 1).2 he
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at he1
  refine HasSum.tsum_eq ?_
  convert he1.mul_left (rexp (-r) / r) using 1
  · funext n
    rw [smul_eq_mul, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  · rw [mul_sub, div_mul_eq_mul_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    field_simp

/-- **The inverse moment of a binomial count**: `E[1/(N + 1)] = (1 − (1 − p)ⁿ⁺¹)/((n + 1) p)` for
`N ~ Bin(n, p)`, `p ≠ 0`, as `C(n, k)/(k + 1) = C(n + 1, k + 1)/(n + 1)`. -/
theorem integral_inv_succ_binomial (n : ℕ) {p : unitInterval} (hp : (p : ℝ) ≠ 0) :
    ∫ k, 1 / ((k : ℝ) + 1) ∂(binomial n p) = (1 - (1 - p) ^ (n + 1)) / ((n + 1) * p) := by
  rw [integral_binomial, ← Nat.range_succ_eq_Iic]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hsum : ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k)) •
      (1 / ((k : ℝ) + 1)) = (∑ k ∈ Finset.range (n + 1),
        ((n + 1).choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1))) /
          ((n + 1) * p) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hc : ((n + 1).choose (k + 1) : ℝ) * (k + 1) = (n + 1) * n.choose k := by
      exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
    rw [smul_eq_mul, show n + 1 - (k + 1) = n - k by omega]
    field_simp
    rw [pow_succ]
    linear_combination (-((p : ℝ) ^ k * p * (1 - p) ^ (n - k))) * hc
  rw [hsum]
  congr 1
  have h := add_pow (p : ℝ) (1 - p) (n + 1)
  rw [show (p : ℝ) + (1 - p) = 1 by ring, one_pow, Finset.sum_range_succ'] at h
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, mul_one] at h
  have h' : ∑ k ∈ Finset.range (n + 1),
      ((n + 1).choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1)) =
      ∑ k ∈ Finset.range (n + 1),
        (p : ℝ) ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1)) * ((n + 1).choose (k + 1) : ℝ) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [h']
  linarith


/-- **The inverse moment of a geometric count**: `E[1/(N + 1)] = −p log p/(1 − p)` for
`N ~ Geom(p)`, `0 < p < 1`, by `∑_{k ≥ 0} q^{k+1}/(k + 1) = −log(1 − q)`. -/
theorem integral_inv_succ_geometricMeasure {p : unitInterval} (hp0 : p ≠ 0) (hp1 : (p : ℝ) < 1) :
    ∫ n, 1 / ((n : ℝ) + 1) ∂(geometricMeasure p) = -((p : ℝ) * Real.log p) / (1 - p) := by
  have hp : (0 : ℝ) < p := lt_of_le_of_ne p.2.1 (Ne.symm fun h => hp0 (Subtype.ext h))
  rw [integral_geometricMeasure hp0]
  have hq : |1 - (p : ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith
  have h := Real.hasSum_pow_div_log_of_abs_lt_one hq
  rw [sub_sub_cancel] at h
  have hq0 : (1 - (p : ℝ)) ≠ 0 := by linarith
  refine HasSum.tsum_eq ?_
  convert h.mul_left ((p : ℝ) / (1 - p)) using 1
  · funext n
    rw [smul_eq_mul, pow_succ]
    field_simp
  · field_simp


open Equiv Finset in
/-- **The cycle through a point of a random permutation has a uniform length**: for `2 ≤ k ≤ n`,
`(n − 1)!` permutations of `Fin n` put `x₀` on a cycle with `k` points — as many as fix it, so the
length is uniform on `{1, …, n}`. Each point lies on as many `k`-cycles, by conjugating with
`swap x₀ x`, and a cycle through `x₀` is the cycle of `x₀` in `(n − k)!` permutations. -/
theorem card_perm_card_support_cycleOf_eq {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (x₀ : Fin n) :
    #{σ : Perm (Fin n) | #(σ.cycleOf x₀).support = k} = (n - 1)! := by
  classical
  set C := (Finset.univ : Finset (Perm (Fin n))).filter fun c => c.IsCycle ∧ #c.support = k
  set T := C.filter fun c => x₀ ∈ c.support
  have hCcard : #C = (k - 1)! * n.choose k := by
    have h := Perm.card_of_cycleType_singleton (α := Fin n) hk
      (by rw [Fintype.card_fin]; exact hkn)
    rw [Fintype.card_fin] at h
    rw [← h]
    congr 1
    ext c
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1.cycleType, h2]
    · intro h
      have h1 : c.IsCycle := Perm.card_cycleType_eq_one.1 (by rw [h]; rfl)
      refine ⟨h1, ?_⟩
      rw [h1.cycleType] at h
      exact Multiset.singleton_inj.1 h
  -- every point lies on as many `k`-cycles
  have hsym : ∀ x : Fin n, #(C.filter fun c => x ∈ c.support) = #T := fun x => by
    set g := swap x₀ x
    refine card_nbij' (fun c => g * c * g⁻¹) (fun c => g * c * g⁻¹) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [T, C, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨⟨hc.1.1.conj, by rw [Perm.card_support_conj, hc.1.2]⟩, ?_⟩
      rw [Perm.support_conj, Finset.mem_map_equiv]
      simpa [g, swap_inv, swap_apply_right] using hc.2
    · intro c hc
      simp only [T, C, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨⟨hc.1.1.conj, by rw [Perm.card_support_conj, hc.1.2]⟩, ?_⟩
      rw [Perm.support_conj, Finset.mem_map_equiv]
      simpa [g, swap_inv, swap_apply_left] using hc.2
    · intro c _; simp [g, mul_assoc]
    · intro c _; simp [g, mul_assoc]
  -- double counting the pairs (point, cycle through it)
  have hdouble : n * #T = k * #C := by
    have h1 : ∑ x : Fin n, #(C.filter fun c => x ∈ c.support) = ∑ c ∈ C, #c.support := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext x; simp
    rw [Finset.sum_congr rfl fun x _ => hsym x, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Finset.sum_congr rfl fun c hc => (Finset.mem_filter.1 hc).2.2,
      Finset.sum_const, smul_eq_mul, mul_comm (#C)] at h1
    exact h1
  -- the cycle of `x₀`
  have hfib : #{σ : Perm (Fin n) | #(σ.cycleOf x₀).support = k} =
      ∑ c ∈ T, #{σ : Perm (Fin n) | c ∈ σ.cycleFactorsFinset} := by
    rw [card_eq_sum_card_fiberwise (f := fun σ : Perm (Fin n) => σ.cycleOf x₀) (t := T)
      fun σ hσ => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        have hx : σ x₀ ≠ x₀ := fun h => by
          rw [(Perm.cycleOf_eq_one_iff σ).2 h, Perm.support_one, Finset.card_empty] at hσ
          omega
        simp only [T, C, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨Perm.isCycle_cycleOf σ hx, hσ⟩,
          Perm.mem_support_cycleOf_iff.2 ⟨Perm.SameCycle.refl _ _, Perm.mem_support.2 hx⟩⟩]
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [T, C, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, rfl⟩
      exact Perm.cycleOf_mem_cycleFactorsFinset_iff.2
        (Perm.mem_support_cycleOf_iff.1 hc.2).2
    · intro h
      have := (Perm.cycle_is_cycleOf hc.2 h).symm
      exact ⟨by rw [this]; exact hc.1.2, this⟩
  rw [hfib, Finset.sum_congr rfl fun c hc => by
      rw [card_perm_mem_cycleFactorsFinset ((Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).2.1),
        (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).2.2],
    Finset.sum_const, smul_eq_mul]
  have hn : 0 < n := by omega
  refine Nat.eq_of_mul_eq_mul_left hn ?_
  rw [← mul_assoc, hdouble, hCcard, Nat.mul_factorial_pred hn.ne']
  calc k * ((k - 1)! * n.choose k) * (n - k)! = n.choose k * (k * (k - 1)!) * (n - k)! := by ring
    _ = n.choose k * k ! * (n - k)! := by rw [Nat.mul_factorial_pred (by omega : k ≠ 0)]
    _ = n ! := Nat.choose_mul_factorial_mul_factorial hkn

open Equiv Finset in
/-- The cycle through `x₀` has `k` points with probability `1/n`, `2 ≤ k ≤ n`. -/
theorem card_perm_card_support_cycleOf_eq_div {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (x₀ : Fin n) :
    (#{σ : Perm (Fin n) | #(σ.cycleOf x₀).support = k} : ℝ) / n ! = 1 / n := by
  rw [card_perm_card_support_cycleOf_eq hk hkn]
  have hn : 0 < n := by omega
  rw [← Nat.mul_factorial_pred hn.ne', Nat.cast_mul]
  have : ((n - 1)! : ℝ) ≠ 0 := by positivity
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp


open Equiv Finset in
/-- **Two points share a cycle with probability `½`**: for `x₀ ≠ x₁`, half of the permutations of
`Fin n` put them on the same cycle. Every `y ≠ x₀` is as likely as `x₁` to share the cycle of `x₀`
(conjugate by `swap x₁ y`), and the cycle of `x₀` has `k − 1` other points with probability `1/n`
for `2 ≤ k ≤ n`. -/
theorem card_perm_sameCycle_mul_two {n : ℕ} {x₀ x₁ : Fin n} (h01 : x₀ ≠ x₁) :
    #{σ : Perm (Fin n) | σ.SameCycle x₀ x₁} * 2 = n ! := by
  classical
  have hn : 2 ≤ n := by
    have := Finset.card_le_univ ({x₀, x₁} : Finset (Fin n))
    rw [Finset.card_pair h01, Fintype.card_fin] at this
    exact this
  -- symmetry in the second point
  have hsym : ∀ y ∈ (Finset.univ : Finset (Fin n)).erase x₀,
      #{σ : Perm (Fin n) | σ.SameCycle x₀ y} = #{σ : Perm (Fin n) | σ.SameCycle x₀ x₁} := by
    intro y hy
    have hy0 : y ≠ x₀ := Finset.ne_of_mem_erase hy
    set g := swap x₁ y
    have hg0 : g x₀ = x₀ := swap_apply_of_ne_of_ne h01 hy0.symm
    have hginv : g⁻¹ = g := swap_inv x₁ y
    refine card_nbij' (fun σ => g * σ * g⁻¹) (fun σ => g * σ * g⁻¹) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [Perm.sameCycle_conj, hginv, hg0]
      simpa [g, swap_apply_right] using hσ
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [Perm.sameCycle_conj, hginv, hg0]
      simpa [g, swap_apply_left] using hσ
    · intro σ _; simp [hginv, mul_assoc, g]
    · intro σ _; simp [hginv, mul_assoc, g]
  -- the other points on the cycle of `x₀`
  have hcount : ∀ σ : Perm (Fin n),
      #((Finset.univ.erase x₀).filter fun y => σ.SameCycle x₀ y) = #(σ.cycleOf x₀).support - 1 :=
    fun σ => by
    by_cases hx : σ x₀ = x₀
    · have h0 : (σ.cycleOf x₀).support = ∅ := by
        rw [(Perm.cycleOf_eq_one_iff σ).2 hx, Perm.support_one]
      rw [h0, Finset.card_empty, Nat.zero_sub, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y hy hs
      exact Finset.ne_of_mem_erase hy (hs.eq_of_left hx).symm
    · have hsupp : (Finset.univ.erase x₀).filter (fun y => σ.SameCycle x₀ y) =
          (σ.cycleOf x₀).support.erase x₀ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Perm.mem_support_cycleOf_iff, Perm.mem_support.2 hx]
      have hmem : x₀ ∈ (σ.cycleOf x₀).support :=
        Perm.mem_support_cycleOf_iff.2 ⟨Perm.SameCycle.refl _ _, Perm.mem_support.2 hx⟩
      rw [hsupp, Finset.card_erase_of_mem hmem]
  -- double counting
  have hdouble : (n - 1) * #{σ : Perm (Fin n) | σ.SameCycle x₀ x₁} =
      ∑ σ : Perm (Fin n), (#(σ.cycleOf x₀).support - 1) := by
    have h1 : ∑ y ∈ (Finset.univ : Finset (Fin n)).erase x₀,
        #{σ : Perm (Fin n) | σ.SameCycle x₀ y} =
        ∑ σ : Perm (Fin n), #((Finset.univ.erase x₀).filter fun y => σ.SameCycle x₀ y) := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl hsym, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun σ _ => hcount σ
  -- the sum over the length of the cycle of `x₀`
  have hlen : ∑ σ : Perm (Fin n), (#(σ.cycleOf x₀).support - 1) =
      ∑ k ∈ Finset.range (n + 1), (k - 1) * (n - 1)! := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Perm (Fin n) => #(σ.cycleOf x₀).support)
      (t := Finset.range (n + 1)) fun σ _ => by
        rw [Finset.mem_range, Nat.lt_succ_iff]
        simpa using Finset.card_le_univ (σ.cycleOf x₀).support]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2],
      Finset.sum_const, smul_eq_mul]
    rcases le_or_gt k 1 with hk1 | hk1
    · rw [show k - 1 = 0 by omega, mul_zero, zero_mul]
    · rw [card_perm_card_support_cycleOf_eq (by omega) (by omega), mul_comm]
  have hgauss : (∑ k ∈ Finset.range (n + 1), (k - 1) * (n - 1)!) * 2 =
      n * (n - 1) * (n - 1)! := by
    rw [← Finset.sum_mul, Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.zero_sub, add_zero]
    rw [mul_assoc, mul_comm (n - 1)!, ← mul_assoc, Finset.sum_range_id_mul_two]
  have hn1 : 0 < n - 1 := by omega
  refine Nat.eq_of_mul_eq_mul_left hn1 ?_
  rw [← mul_assoc, hdouble, hlen, hgauss, ← Nat.mul_factorial_pred (by omega : n ≠ 0)]
  ring


open Finset in
/-- **The hypergeometric law**: of the `n`-subsets `T` of `Fin N`, `C(K, k) C(N − K, n − k)` meet a
given `K`-subset `S` in `k` points, by `T ↦ (T ∩ S, T ∖ S)`. -/
theorem card_powersetCard_card_inter_eq {N : ℕ} (S : Finset (Fin N)) {n k : ℕ} (hkn : k ≤ n) :
    #{T ∈ Finset.powersetCard n Finset.univ | #(T ∩ S) = k} =
      (#S).choose k * (N - #S).choose (n - k) := by
  classical
  have hc : N - #S = #Sᶜ := by rw [Finset.card_compl, Fintype.card_fin]
  · rw [← Finset.card_powersetCard k S, hc, ← Finset.card_powersetCard (n - k) Sᶜ,
      ← Finset.card_product]
    refine card_bij' (fun T _ => (T ∩ S, T \ S)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
      simp only [Finset.mem_product, Finset.mem_powersetCard]
      refine ⟨⟨Finset.inter_subset_right, hT.2⟩, ⟨fun x hx => ?_, ?_⟩⟩
      · rw [Finset.mem_compl]; exact (Finset.mem_sdiff.1 hx).2
      · have := Finset.card_sdiff_add_card_inter T S
        omega
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      have hd : Disjoint p.1 p.2 := Finset.disjoint_of_subset_left hp.1.1
        (Finset.disjoint_of_subset_right hp.2.1 disjoint_compl_right)
      refine ⟨by rw [Finset.card_union_of_disjoint hd, hp.1.2, hp.2.2]; omega, ?_⟩
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hp.1.1,
        Finset.disjoint_iff_inter_eq_empty.1
          (Finset.disjoint_of_subset_left hp.2.1 disjoint_compl_left), Finset.union_empty, hp.1.2]
    · intro T _
      rw [Finset.union_comm]; exact Finset.sdiff_union_inter T S
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_powersetCard] at hp
      ext x
      · simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hx⟩
          · exact h
          · exact absurd hx (Finset.mem_compl.1 (hp.2.1 h))
        · intro h; exact ⟨Or.inl h, hp.1.1 h⟩
      · simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hx⟩
          · exact absurd (hp.1.1 h) hx
          · exact h
        · intro h; exact ⟨Or.inr h, Finset.mem_compl.1 (hp.2.1 h)⟩

open Finset in
/-- **The mean of the hypergeometric law**: over the `n`-subsets `T` of `Fin N`,
`N ∑_T #(T ∩ S) = n #S C(N, n)`, i.e. the mean `n K/N`, each point of `S` lying in `C(N − 1, n − 1)`
of them. -/
theorem sum_card_inter_powersetCard_mul {N : ℕ} (S : Finset (Fin N)) {n : ℕ} (hn : 1 ≤ n) :
    (∑ T ∈ Finset.powersetCard n Finset.univ, #(T ∩ S)) * N = n * #S * N.choose n := by
  classical
  have hx : ∀ x : Fin N, #{T ∈ Finset.powersetCard n Finset.univ | x ∈ T} = (N - 1).choose (n - 1) :=
    fun x => by
    have h := card_powersetCard_card_inter_eq ({x} : Finset (Fin N)) (n := n) (k := 1) hn
    rw [Finset.card_singleton, Nat.choose_self, one_mul] at h
    rw [← h]
    congr 1
    ext T
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [Finset.inter_singleton_of_mem h2, Finset.card_singleton]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra hT
      rw [Finset.inter_singleton_of_notMem hT, Finset.card_empty] at h2
      exact absurd h2 (by norm_num)
  have hsum : ∑ T ∈ Finset.powersetCard n Finset.univ, #(T ∩ S) = #S * (N - 1).choose (n - 1) := by
    have e : ∀ T : Finset (Fin N), #(T ∩ S) = ∑ x ∈ S, if x ∈ T then 1 else 0 := fun T => by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    simp_rw [e]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun x _ => by rw [← Finset.card_filter, hx x], Finset.sum_const,
      smul_eq_mul]
  rw [hsum]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.choose_eq_zero_of_lt (by omega : 0 < n)]
  have := Nat.add_one_mul_choose_eq (N - 1) (n - 1)
  rw [show N - 1 + 1 = N by omega, show n - 1 + 1 = n by omega] at this
  rw [mul_assoc, mul_comm ((N - 1).choose (n - 1)), this]
  ring


open Finset in
/-- **The second moment of the hypergeometric law**: over the `n`-subsets `T` of `Fin N`, `n ≥ 2`,
`∑_T #(T ∩ S)² = K C(N − 1, n − 1) + K(K − 1) C(N − 2, n − 2)`, `K = #S`: a pair of distinct points
lies in `C(N − 2, n − 2)` of them. -/
theorem sum_card_inter_sq_powersetCard {N : ℕ} (S : Finset (Fin N)) {n : ℕ} (hn : 2 ≤ n) :
    ∑ T ∈ Finset.powersetCard n Finset.univ, #(T ∩ S) ^ 2 =
      #S * (N - 1).choose (n - 1) + #S * (#S - 1) * (N - 2).choose (n - 2) := by
  classical
  -- one point and two points
  have h1 : ∀ x : Fin N, #{T ∈ Finset.powersetCard n Finset.univ | x ∈ T} = (N - 1).choose (n - 1) :=
    fun x => by
    have h := card_powersetCard_card_inter_eq ({x} : Finset (Fin N)) (n := n) (k := 1) (by omega)
    rw [Finset.card_singleton, Nat.choose_self, one_mul] at h
    rw [← h]
    congr 1
    ext T
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [Finset.inter_singleton_of_mem h2, Finset.card_singleton]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra hT
      rw [Finset.inter_singleton_of_notMem hT, Finset.card_empty] at h2
      exact absurd h2 (by norm_num)
  have h2 : ∀ x y : Fin N, x ≠ y →
      #{T ∈ Finset.powersetCard n Finset.univ | x ∈ T ∧ y ∈ T} = (N - 2).choose (n - 2) :=
    fun x y hxy => by
    have h := card_powersetCard_card_inter_eq ({x, y} : Finset (Fin N)) (n := n) (k := 2) hn
    rw [Finset.card_pair hxy, Nat.choose_self, one_mul] at h
    rw [← h]
    congr 1
    ext T
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨hx, hy⟩
      rw [show T ∩ {x, y} = {x, y} by ext z; simp; rintro (rfl | rfl) <;> assumption,
        Finset.card_pair hxy]
    · intro h2
      have hsub : T ∩ {x, y} ⊆ {x, y} := Finset.inter_subset_right
      have heq : T ∩ {x, y} = {x, y} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [h2, Finset.card_pair hxy])
      have hx : x ∈ T ∩ {x, y} := by rw [heq]; simp
      have hy : y ∈ T ∩ {x, y} := by rw [heq]; simp
      exact ⟨(Finset.mem_inter.1 hx).1, (Finset.mem_inter.1 hy).1⟩
  -- the square as a double sum over `S`
  have e : ∀ T : Finset (Fin N), #(T ∩ S) ^ 2 =
      ∑ x ∈ S, ∑ y ∈ S, if x ∈ T ∧ y ∈ T then 1 else 0 := fun T => by
    have hc : #(T ∩ S) = ∑ x ∈ S, if x ∈ T then 1 else 0 := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    rw [hc, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> simp [hx, hy]
  simp_rw [e]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
  -- split the diagonal
  have hrow : ∀ x ∈ S, ∑ y ∈ S, ∑ T ∈ Finset.powersetCard n Finset.univ,
      (if x ∈ T ∧ y ∈ T then 1 else 0) = (N - 1).choose (n - 1) + (#S - 1) * (N - 2).choose (n - 2) :=
    fun x hx => by
    rw [← Finset.add_sum_erase S _ hx]
    congr 1
    · rw [← Finset.card_filter]; simp only [and_self]; exact h1 x
    · rw [Finset.sum_congr rfl fun y hy => by
          rw [← Finset.card_filter, h2 x y (Finset.ne_of_mem_erase hy).symm],
        Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
  ring

open Finset in
/-- **The variance of the hypergeometric law**: `nK(N − K)(N − n)/(N²(N − 1))` for the number of
points that a uniform `n`-subset of `Fin N` shares with a `K`-subset, `2 ≤ n ≤ N`. -/
theorem variance_card_inter_powersetCard {N : ℕ} (S : Finset (Fin N)) {n : ℕ} (hn : 2 ≤ n)
    (hnN : n ≤ N) :
    (∑ T ∈ Finset.powersetCard n Finset.univ, (#(T ∩ S) : ℝ) ^ 2) / N.choose n -
        ((∑ T ∈ Finset.powersetCard n Finset.univ, (#(T ∩ S) : ℝ)) / N.choose n) ^ 2 =
      n * #S * (N - #S) * (N - n) / (N ^ 2 * (N - 1)) := by
  have hsq := sum_card_inter_sq_powersetCard S hn
  have hm := sum_card_inter_powersetCard_mul S (by omega : 1 ≤ n)
  have hsq' : ∑ T ∈ Finset.powersetCard n Finset.univ, (#(T ∩ S) : ℝ) ^ 2 =
      #S * (N - 1).choose (n - 1) + #S * (#S - 1 : ℕ) * (N - 2).choose (n - 2) := by
    exact_mod_cast hsq
  have hm' : (∑ T ∈ Finset.powersetCard n Finset.univ, (#(T ∩ S) : ℝ)) * N = n * #S * N.choose n := by
    exact_mod_cast hm
  -- the ratios of binomial coefficients
  have hA := Nat.add_one_mul_choose_eq (N - 1) (n - 1)
  rw [show N - 1 + 1 = N by omega, show n - 1 + 1 = n by omega] at hA
  have hB := Nat.add_one_mul_choose_eq (N - 2) (n - 2)
  rw [show N - 2 + 1 = N - 1 by omega, show n - 2 + 1 = n - 1 by omega] at hB
  have hA' : (N : ℝ) * (N - 1).choose (n - 1) = N.choose n * n := by exact_mod_cast hA
  have hB' : ((N - 1 : ℕ) : ℝ) * (N - 2).choose (n - 2) = (N - 1).choose (n - 1) * (n - 1 : ℕ) := by
    exact_mod_cast hB
  have hK : (#S : ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ S).trans (Fintype.card_fin N).le
  have hc : (0 : ℝ) < N.choose n := by exact_mod_cast Nat.choose_pos hnN
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast (hn.trans hnN)
  push_cast [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 1 ≤ n)] at hB'
  rcases Nat.eq_zero_or_pos (#S) with hS | hS
  · have hS0 : S = ∅ := Finset.card_eq_zero.1 hS
    subst hS0
    simp
  push_cast [Nat.cast_sub (by omega : 1 ≤ #S)] at hsq'
  rw [hsq']
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hmean : (∑ T ∈ Finset.powersetCard n Finset.univ, (#(T ∩ S) : ℝ)) =
      n * #S * N.choose n / N := by rw [← hm']; field_simp
  rw [hmean]
  have hc1 : ((N - 1).choose (n - 1) : ℝ) = N.choose n * n / N := by rw [← hA']; field_simp
  have hc2 : ((N - 2).choose (n - 2) : ℝ) = N.choose n * n * (n - 1) / (N * (N - 1)) := by
    rw [eq_div_iff (mul_ne_zero hN0 hN1)]
    calc ((N - 2).choose (n - 2) : ℝ) * (N * (N - 1)) = N * (((N : ℝ) - 1) * (N - 2).choose (n - 2)) := by
          ring
      _ = N.choose n * n * (n - 1) := by rw [hB']; linear_combination ((n : ℝ) - 1) * hA'
  rw [hc1, hc2]
  field_simp
  ring


open Finset in
/-- **The coupon collector's tail by the union bound**: of the `nᵐ` maps `Fin m → Fin n` — `m` draws
of `n` coupons — at most `n (n − 1)ᵐ` miss a coupon, a proportion `≤ n (1 − 1/n)ᵐ ≤ n e^{−m/n}`;
so after `m ≥ n log n + cn` draws a coupon is missing with probability `≤ e^{−c}`. -/
theorem card_not_surjective_div_pow_le (m : ℕ) {n : ℕ} (hn : 0 < n) :
    (#{f : Fin m → Fin n | ¬ Function.Surjective f} : ℝ) / (n : ℝ) ^ m ≤ n * rexp (-(m / n)) := by
  classical
  have hmiss : ∀ j : Fin n, #{f : Fin m → Fin n | ∀ i, f i ≠ j} = (n - 1) ^ m := fun j => by
    have : ({f : Fin m → Fin n | ∀ i, f i ≠ j} : Finset _) =
        Fintype.piFinset fun _ => Finset.univ.erase j := by
      ext f; simp [Fintype.mem_piFinset]
    rw [this, Fintype.card_piFinset]
    simp [Finset.card_erase_of_mem]
  have hsub : ({f : Fin m → Fin n | ¬ Function.Surjective f} : Finset _) ⊆
      Finset.univ.biUnion fun j => {f : Fin m → Fin n | ∀ i, f i ≠ j} := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.Surjective, not_forall,
      not_exists] at hf
    obtain ⟨j, hj⟩ := hf
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨j, hj⟩
  have hcard : #{f : Fin m → Fin n | ¬ Function.Surjective f} ≤ n * (n - 1) ^ m := by
    calc _ ≤ #(Finset.univ.biUnion fun j => ({f : Fin m → Fin n | ∀ i, f i ≠ j} : Finset _)) :=
          Finset.card_le_card hsub
      _ ≤ ∑ j : Fin n, #({f : Fin m → Fin n | ∀ i, f i ≠ j} : Finset _) := Finset.card_biUnion_le
      _ = n * (n - 1) ^ m := by simp [hmiss]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  rw [div_le_iff₀ hpow]
  have h1 : ((n * (n - 1) ^ m : ℕ) : ℝ) = n * ((n : ℝ) - 1) ^ m := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  calc (#{f : Fin m → Fin n | ¬ Function.Surjective f} : ℝ) ≤ n * ((n : ℝ) - 1) ^ m := by
        rw [← h1]; exact_mod_cast hcard
    _ = n * (1 - 1 / n) ^ m * (n : ℝ) ^ m := by
        rw [mul_assoc, ← mul_pow, show (1 - 1 / (n : ℝ)) * n = n - 1 by field_simp]
    _ ≤ n * rexp (-(m / n)) * (n : ℝ) ^ m := by
        gcongr
        calc (1 - 1 / (n : ℝ)) ^ m ≤ rexp (-(1 / n)) ^ m := by
              gcongr
              · rw [sub_nonneg, div_le_one hn']; exact_mod_cast hn
              · have := Real.add_one_le_exp (-(1 / (n : ℝ))); linarith
          _ = rexp (-(m / n)) := by rw [← Real.exp_nat_mul]; ring_nf


open Finset in
/-- **The surjections by inclusion–exclusion**: `∑_{k ≤ n} (−1)ᵏ C(n, k) (n − k)ᵐ` maps `Fin m → Fin n`
are onto — `m` draws find all `n` coupons with probability `∑_k (−1)ᵏ C(n, k) (1 − k/n)ᵐ`. -/
theorem card_surjective_eq_sum (m n : ℕ) :
    (#{f : Fin m → Fin n | Function.Surjective f} : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (n.choose k : ℤ) * ((n - k : ℕ) : ℤ) ^ m := by
  classical
  set A : Fin n → Finset (Fin m → Fin n) := fun j => {f | ∀ i, f i ≠ j}
  have hsurj : ({f : Fin m → Fin n | Function.Surjective f} : Finset _) =
      Finset.univ.inf fun j => (A j)ᶜ := by
    ext f
    rw [Finset.mem_inf]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, A]
    constructor
    · intro hf j _ hj
      obtain ⟨i, hi⟩ := hf j
      exact hj i hi
    · intro h j
      by_contra hc
      exact h j trivial fun i hi => hc ⟨i, hi⟩
  have hinf : ∀ t : Finset (Fin n), #(t.inf A) = (n - #t) ^ m := fun t => by
    have : t.inf A = Fintype.piFinset fun _ => Finset.univ \ t := by
      ext f
      simp only [Finset.mem_inf, A, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset, Finset.mem_sdiff]
      exact ⟨fun h i hi => h (f i) hi i rfl, fun h j hj i hij => h i (hij ▸ hj)⟩
    rw [this, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ, Fintype.card_fin]
  rw [hsurj, Finset.inclusion_exclusion_card_inf_compl]
  simp_rw [hinf]
  push_cast
  rw [Finset.sum_powerset_apply_card (f := fun k => (-1 : ℤ) ^ k * ((n - k : ℕ) : ℤ) ^ m),
    Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nsmul_eq_mul]
  ring

/-- **Fewer draws than coupons**: `∑_{k ≤ n} (−1)ᵏ C(n, k) (n − k)ᵐ = 0` for `m < n`, as no map
`Fin m → Fin n` is onto. -/
theorem sum_neg_one_pow_choose_mul_pow_eq_zero {m n : ℕ} (hmn : m < n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) * ((n - k : ℕ) : ℤ) ^ m = 0 := by
  classical
  rw [← card_surjective_eq_sum, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ hf
  have := Fintype.card_le_of_surjective f hf
  simp only [Fintype.card_fin] at this
  omega


open Finset in
/-- **`n!` by inclusion–exclusion**: `∑_{k ≤ n} (−1)ᵏ C(n, k) (n − k)ⁿ = n!`, the onto maps
`Fin n → Fin n` being the permutations. -/
theorem sum_neg_one_pow_choose_mul_pow_self (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) * ((n - k : ℕ) : ℤ) ^ n = n ! := by
  classical
  rw [← card_surjective_eq_sum]
  congr 1
  have h : #{f : Fin n → Fin n | Function.Surjective f} = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← Fintype.card_congr (Equiv.bijectiveEquiv (α := Fin n) (β := Fin n)),
      Fintype.card_subtype]
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨Finite.injective_iff_surjective.2 h, h⟩, fun h => h.2⟩
  rw [h, Fintype.card_perm, Fintype.card_fin]


open Equiv Finset in
/-- **Two records of a random permutation are independent**: for `i < k`, positions `i` and `k`
are both records for `n!/((i + 1)(k + 1))` permutations. A record at `i` puts the maximum on
`{0, …, k}` at some `m ≥ i`; for `m > i`, `σ ↦ σ swap k m` fixes `σ` on `{0, …, i}` and moves the
maximum from `k` to `m`, while `m = i` is the maximum at `i`. -/
theorem card_perm_record_record_mul {n : ℕ} {i k : Fin n} (hik : i < k) :
    #{σ : Perm (Fin n) | (∀ j < i, σ j < σ i) ∧ ∀ j < k, σ j < σ k} * ((i : ℕ) + 1) * ((k : ℕ) + 1) =
      n ! := by
  classical
  set R : Fin n → Perm (Fin n) → Prop := fun a σ => ∀ j < a, σ j < σ a
  set M : Fin n → Perm (Fin n) → Prop := fun m σ => ∀ j ≤ k, j ≠ m → σ j < σ m
  have hRM : ∀ σ, R k σ ↔ M k σ := fun σ =>
    ⟨fun h j hj hjk => h j (lt_of_le_of_ne hj hjk), fun h j hj => h j hj.le hj.ne⟩
  -- moving the maximum within `(i, k]` keeps the record at `i`
  have hmove : ∀ m, i < m → m ≤ k →
      #{σ : Perm (Fin n) | R i σ ∧ M m σ} = #{σ : Perm (Fin n) | R i σ ∧ M k σ} := by
    intro m him hmk
    refine card_nbij' (fun σ => σ * swap k m) (fun σ => σ * swap k m) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, R, M] at hσ ⊢
      refine ⟨fun j hj => ?_, fun j hj hjk => ?_⟩
      · have hjk : j ≠ k := ne_of_lt (hj.trans hik)
        have hjm : j ≠ m := ne_of_lt (hj.trans him)
        rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne hjk hjm,
          swap_apply_of_ne_of_ne hik.ne him.ne]
        exact hσ.1 j hj
      · rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left]
        by_cases hjm : j = m
        · subst hjm; rw [swap_apply_right]; exact hσ.2 k le_rfl (Ne.symm hjk)
        · rw [swap_apply_of_ne_of_ne hjk hjm]; exact hσ.2 j hj hjm
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, R, M] at hσ ⊢
      refine ⟨fun j hj => ?_, fun j hj hjm => ?_⟩
      · have hjk : j ≠ k := ne_of_lt (hj.trans hik)
        have hjm : j ≠ m := ne_of_lt (hj.trans him)
        rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne hjk hjm,
          swap_apply_of_ne_of_ne hik.ne him.ne]
        exact hσ.1 j hj
      · rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right]
        by_cases hjk : j = k
        · subst hjk; rw [swap_apply_left]; exact hσ.2 m hmk (Ne.symm hjm)
        · rw [swap_apply_of_ne_of_ne hjk hjm]; exact hσ.2 j hj hjk
    · intro σ _; simp [mul_assoc]
    · intro σ _; simp [mul_assoc]
  -- the maximum at `i` against the maximum at `k`
  have hMi : #{σ : Perm (Fin n) | M i σ} = #{σ : Perm (Fin n) | M k σ} := by
    refine card_nbij' (fun σ => σ * swap k i) (fun σ => σ * swap k i) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, M] at hσ ⊢
      intro j hj hjk
      rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left]
      by_cases hji : j = i
      · subst hji; rw [swap_apply_right]; exact hσ k le_rfl (Ne.symm hjk)
      · rw [swap_apply_of_ne_of_ne hjk hji]; exact hσ j hj hji
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, M] at hσ ⊢
      intro j hj hji
      rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right]
      by_cases hjk : j = k
      · subst hjk; rw [swap_apply_left]; exact hσ i hik.le (Ne.symm hji)
      · rw [swap_apply_of_ne_of_ne hjk hji]; exact hσ j hj hjk
    · intro σ _; simp [mul_assoc]
    · intro σ _; simp [mul_assoc]
  -- the record at `i`, split by the position of the maximum on `{0, …, k}`
  have hsplit : #{σ : Perm (Fin n) | R i σ} =
      ∑ m ∈ Finset.Icc i k, #{σ : Perm (Fin n) | R i σ ∧ M m σ} := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · intro hR
        obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.Iic k) σ
          ⟨k, Finset.mem_Iic.2 le_rfl⟩
        rw [Finset.mem_Iic] at hm
        have hM : M m σ := fun j hj hjm =>
          lt_of_le_of_ne (hmax j (Finset.mem_Iic.2 hj)) (fun e => hjm (σ.injective e))
        refine ⟨m, ⟨?_, hm⟩, hR, hM⟩
        by_contra hmi
        have h1 := hR m (lt_of_not_ge hmi)
        have h2 := hmax i (Finset.mem_Iic.2 hik.le)
        exact absurd h1 (not_lt.2 h2)
      · rintro ⟨m, -, hR, -⟩; exact hR
    · intro m hm m' hm' hmm'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ hσ hσ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ hσ'
      rw [Finset.mem_coe, Finset.mem_Icc] at hm hm'
      have h1 := hσ.2 m' hm'.2 (Ne.symm hmm')
      have h2 := hσ'.2 m hm.2 hmm'
      exact absurd h1 (not_lt.2 h2.le)
  -- assembling the counts
  have hRi : #{σ : Perm (Fin n) | R i σ} * ((i : ℕ) + 1) = n ! := card_perm_record_mul i
  have hMk : #{σ : Perm (Fin n) | M k σ} * ((k : ℕ) + 1) = n ! := by
    rw [← card_perm_record_mul k]
    congr 2
    exact Finset.filter_congr fun σ _ => (hRM σ).symm
  have hX : #{σ : Perm (Fin n) | R i σ ∧ M k σ} =
      #{σ : Perm (Fin n) | (∀ j < i, σ j < σ i) ∧ ∀ j < k, σ j < σ k} :=
    congrArg Finset.card (Finset.filter_congr fun σ _ => and_congr_right fun _ => (hRM σ).symm)
  have hMiR : #{σ : Perm (Fin n) | R i σ ∧ M i σ} = #{σ : Perm (Fin n) | M i σ} :=
    congrArg Finset.card (Finset.filter_congr fun σ _ =>
      ⟨fun h => h.2, fun h => ⟨fun j hj => h j (hj.le.trans hik.le) hj.ne, h⟩⟩)
  rw [Finset.Icc_eq_cons_Ioc hik.le, Finset.sum_cons, hMiR, hMi,
    Finset.sum_congr rfl fun m hm => hmove m (Finset.mem_Ioc.1 hm).1 (Finset.mem_Ioc.1 hm).2,
    Finset.sum_const, Fin.card_Ioc, smul_eq_mul, hX] at hsplit
  set X := #{σ : Perm (Fin n) | (∀ j < i, σ j < σ i) ∧ ∀ j < k, σ j < σ k}
  set A := #{σ : Perm (Fin n) | M k σ}
  set B := #{σ : Perm (Fin n) | R i σ}
  have hki : (i : ℕ) < k := hik
  have h1 : (B : ℤ) * ((i : ℤ) + 1) = n ! := by exact_mod_cast hRi
  have h2 : (A : ℤ) * ((k : ℤ) + 1) = n ! := by exact_mod_cast hMk
  have h3 : (B : ℤ) = A + ((k : ℤ) - i) * X := by
    rw [hsplit]; push_cast [Nat.cast_sub hki.le]; ring
  have e : ((k : ℤ) - i) * (X * ((i : ℤ) + 1) * ((k : ℤ) + 1)) = ((k : ℤ) - i) * n ! := by
    linear_combination (-((i : ℤ) + 1) * ((k : ℤ) + 1)) * h3 + ((k : ℤ) + 1) * h1 - ((i : ℤ) + 1) * h2
  have hne : (k : ℤ) - i ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hki.ne')
  have := mul_left_cancel₀ hne e
  exact_mod_cast this

open Equiv Finset in
/-- **The variance of the number of records**: `Var R = ∑_{k ≤ n} 1/k − ∑_{k ≤ n} 1/k²` for the records
`R` of a random permutation of `Fin n`, the record indicators being pairwise independent. -/
theorem variance_card_records_perm (n : ℕ) :
    (∑ σ : Perm (Fin n), (#{k : Fin n | ∀ j < k, σ j < σ k} : ℝ) ^ 2) / (n ! : ℝ) -
        ((∑ σ : Perm (Fin n), (#{k : Fin n | ∀ j < k, σ j < σ k} : ℝ)) / (n ! : ℝ)) ^ 2 =
      ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) - ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) ^ 2 := by
  classical
  set a : Fin n → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hF : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  -- the pair counts
  have hpair : ∀ k l : Fin n, (#{σ : Perm (Fin n) | (∀ j < k, σ j < σ k) ∧ ∀ j < l, σ j < σ l} : ℝ) =
      n ! * (a k * a l + if k = l then a k - a k ^ 2 else 0) := fun k l => by
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · have h := card_perm_record_record_mul hkl
      have h' : (#{σ : Perm (Fin n) | (∀ j < k, σ j < σ k) ∧ ∀ j < l, σ j < σ l} : ℝ) *
          ((k : ℝ) + 1) * ((l : ℝ) + 1) = n ! := by exact_mod_cast h
      simp only [a, hkl.ne, ite_false, add_zero]
      field_simp
      linarith
    · have h := card_perm_record_mul k
      have h' : (#{σ : Perm (Fin n) | ∀ j < k, σ j < σ k} : ℝ) * ((k : ℝ) + 1) = n ! := by
        exact_mod_cast h
      simp only [and_self, ite_true]
      rw [show a k * a k + (a k - a k ^ 2) = a k by ring]
      simp only [a]
      field_simp
      linarith
    · have h := card_perm_record_record_mul hlk
      have h' : (#{σ : Perm (Fin n) | (∀ j < l, σ j < σ l) ∧ ∀ j < k, σ j < σ k} : ℝ) *
          ((l : ℝ) + 1) * ((k : ℝ) + 1) = n ! := by exact_mod_cast h
      have hc : #{σ : Perm (Fin n) | (∀ j < k, σ j < σ k) ∧ ∀ j < l, σ j < σ l} =
          #{σ : Perm (Fin n) | (∀ j < l, σ j < σ l) ∧ ∀ j < k, σ j < σ k} :=
        congrArg Finset.card (Finset.filter_congr fun _ _ => and_comm)
      rw [hc]
      simp only [a, hlk.ne', ite_false, add_zero]
      field_simp
      linarith
  -- the second moment
  have hsq : ∀ σ : Perm (Fin n), (#{k : Fin n | ∀ j < k, σ j < σ k} : ℝ) ^ 2 =
      ∑ k : Fin n, ∑ l : Fin n,
        if (∀ j < k, σ j < σ k) ∧ ∀ j < l, σ j < σ l then (1 : ℝ) else 0 := fun σ => by
    rw [Finset.card_filter, Nat.cast_sum, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp_all
  have h2 : ∑ σ : Perm (Fin n), (#{k : Fin n | ∀ j < k, σ j < σ k} : ℝ) ^ 2 =
      n ! * ((∑ k, a k) ^ 2 + ∑ k, (a k - a k ^ 2)) := by
    simp_rw [hsq]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Perm (Fin n))))]
    simp_rw [← Finset.natCast_card_filter, hpair, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq,
      Finset.sum_mul_sum]
  have hmean := sum_card_records_perm n
  have hfin : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.range n, f k = ∑ k : Fin n, f k := fun f =>
    (Fin.sum_univ_eq_sum_range f n).symm
  rw [hfin (fun k => 1 / ((k : ℝ) + 1))] at hmean
  rw [hmean, h2, hfin, hfin, mul_div_cancel_left₀ _ hF.ne']
  simp only [a, Finset.sum_sub_distrib, div_pow, one_pow]
  ring


open Equiv Finset in
/-- A moved point `x` is fixed by `σᵏ` iff the length of its cycle divides `k`. -/
theorem pow_apply_eq_self_iff_dvd {n : ℕ} {σ : Perm (Fin n)} {x : Fin n} (hx : σ x ≠ x) (k : ℕ) :
    (σ ^ k) x = x ↔ #(σ.cycleOf x).support ∣ k := by
  have hc := σ.isCycle_cycleOf hx
  have hcx : σ.cycleOf x x ≠ x := by rwa [Perm.cycleOf_apply_self]
  rw [← Perm.cycleOf_pow_apply_self, ← hc.pow_eq_one_iff' hcx, ← hc.orderOf,
    orderOf_dvd_iff_pow_eq_one]

open Equiv Finset in
/-- **The fixed points of `σᵏ`**: `(n − 1)! · #{l ≤ n | l ∣ k}` permutations of `Fin n` have `σᵏ x = x`,
the cycle of `x` having a length uniform on `{1, …, n}`. -/
theorem card_perm_pow_apply_eq_self {n : ℕ} (x : Fin n) (k : ℕ) :
    #{σ : Perm (Fin n) | (σ ^ k) x = x} = (n - 1)! * #{l ∈ Finset.Icc 1 n | l ∣ k} := by
  classical
  have hn : 0 < n := Nat.zero_lt_of_lt x.2
  set L : Perm (Fin n) → ℕ := fun σ => #(σ.cycleOf x).support
  -- `σᵏ x = x` iff `x` is fixed or its cycle length divides `k`
  have hev : ∀ σ : Perm (Fin n), (σ ^ k) x = x ↔ σ x = x ∨ (2 ≤ L σ ∧ L σ ∣ k) := fun σ => by
    by_cases hx : σ x = x
    · simp only [hx, true_or, iff_true]
      exact Perm.pow_apply_eq_self_of_apply_eq_self hx k
    · simp only [hx, false_or, pow_apply_eq_self_iff_dvd hx]
      exact ⟨fun h => ⟨(Perm.two_le_card_support_cycleOf_iff).2 hx, h⟩, fun h => h.2⟩
  have hfix : #{σ : Perm (Fin n) | σ x = x} = (n - 1)! := by
    have h := card_perm_apply_eq_self x
    have := Nat.mul_factorial_pred hn.ne'
    exact Nat.eq_of_mul_eq_mul_right hn (by rw [h, ← this, mul_comm])
  have hsplit : #{σ : Perm (Fin n) | (σ ^ k) x = x} =
      #{σ : Perm (Fin n) | σ x = x} + #{σ : Perm (Fin n) | 2 ≤ L σ ∧ L σ ∣ k} := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hev]
    · rw [Finset.disjoint_filter]
      intro σ _ hx h
      have : σ.cycleOf x = 1 := (Perm.cycleOf_eq_one_iff σ).2 hx
      simp only [L, this, Perm.support_one, Finset.card_empty] at h
      omega
  have hmoved : #{σ : Perm (Fin n) | 2 ≤ L σ ∧ L σ ∣ k} =
      #{l ∈ Finset.Icc 2 n | l ∣ k} * (n - 1)! := by
    rw [card_eq_sum_card_fiberwise (f := L) (t := (Finset.Icc 2 n).filter (· ∣ k)) fun σ hσ => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc]
      refine ⟨⟨hσ.1, ?_⟩, hσ.2⟩
      simpa using Finset.card_le_univ (σ.cycleOf x).support]
    rw [Finset.sum_congr rfl fun l hl => ?_, Finset.sum_const, smul_eq_mul]
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl
    rw [← card_perm_card_support_cycleOf_eq hl.1.1 hl.1.2 x]
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, L]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨⟨h ▸ hl.1.1, h ▸ hl.2⟩, h⟩
  rw [hsplit, hfix, hmoved]
  have hD : #{l ∈ Finset.Icc 1 n | l ∣ k} = #{l ∈ Finset.Icc 2 n | l ∣ k} + 1 := by
    rw [show Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) by
      ext l; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.filter_insert]
    simp only [one_dvd, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp)]
  rw [hD]
  ring

open Equiv Finset in
/-- **`σᵏ` has `d(k)` fixed points on average**: for a random permutation of `Fin n`, the mean
number of fixed points of `σᵏ` is the number of divisors of `k` that are `≤ n` — `d(k)` once
`1 ≤ k ≤ n`. -/
theorem sum_card_fixedPoints_pow_perm {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (∑ σ : Perm (Fin n), (#{x : Fin n | (σ ^ k) x = x} : ℝ)) / n ! =
      #{l ∈ Finset.Icc 1 n | l ∣ k} := by
  have h : ∑ σ : Perm (Fin n), #{x : Fin n | (σ ^ k) x = x} =
      ∑ x : Fin n, #{σ : Perm (Fin n) | (σ ^ k) x = x} := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  rw [← Nat.cast_sum, h, Finset.sum_congr rfl fun x _ => card_perm_pow_apply_eq_self x k,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Nat.mul_factorial_pred hn.ne']
  have : ((n - 1)! : ℝ) ≠ 0 := by positivity
  have : (n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

open Equiv Finset in
/-- For `1 ≤ k ≤ n`, the mean number of fixed points of `σᵏ` is the divisor count `d(k)`. -/
theorem sum_card_fixedPoints_pow_perm_eq_card_divisors {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∑ σ : Perm (Fin n), (#{x : Fin n | (σ ^ k) x = x} : ℝ)) / n ! = #k.divisors := by
  rw [sum_card_fixedPoints_pow_perm (by omega)]
  congr 1
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
  · rintro ⟨h, -⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hkn⟩, h⟩


open Finset in
/-- **The load of a box is binomial**: of the maps `Fin m → Fin n` — `m` balls in `n` boxes —
`C(m, k) (n − 1)^{m − k}` put exactly `k` balls in a given box `j`, the agreements with the constant
map. -/
theorem card_card_preimage_eq (m : ℕ) {n : ℕ} (j : Fin n) (k : ℕ) :
    #{f : Fin m → Fin n | #{i | f i = j} = k} = m.choose k * (n - 1) ^ (m - k) :=
  card_card_apply_eq_apply_eq (fun _ => j) k

open Finset in
/-- The proportion of the maps `Fin m → Fin n` putting `k` balls in the box `j` is `Bin(m, 1/n){k}`. -/
theorem card_card_preimage_eq_div (m : ℕ) {n : ℕ} (j : Fin n) (k : ℕ) :
    (#{f : Fin m → Fin n | #{i | f i = j} = k} : ℝ) / (n : ℝ) ^ m =
      (binomial m ⟨1 / (n : ℝ), by positivity, by
        have : 0 < n := Nat.zero_lt_of_lt j.2
        rw [div_le_one (by exact_mod_cast this)]; exact_mod_cast this⟩).real {k} := by
  have hn : 0 < n := Nat.zero_lt_of_lt j.2
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [binomial_real_singleton, card_card_preimage_eq, Nat.cast_mul, Nat.cast_pow]
  simp only
  rcases le_or_gt k m with hk | hk
  · rw [Nat.cast_sub hn, Nat.cast_one, show (n : ℝ) ^ m = n ^ k * n ^ (m - k) by
      rw [← pow_add, Nat.add_sub_cancel' hk]]
    rw [show (1 - 1 / (n : ℝ)) = (n - 1) / n by field_simp, div_pow, div_pow, one_pow]
    field_simp
  · simp [Nat.choose_eq_zero_of_lt hk]

/-- Increments in geometric progression: if `f(k + 1) − f(k) = c (f(k) − f(k − 1))` for
`0 < k < N`, then `f(k + 1) − f(k) = cᵏ (f(1) − f(0))` for `k < N`. -/
theorem sub_eq_pow_mul_sub_of_sub_eq_mul_sub {f : ℕ → ℝ} {c : ℝ} {N : ℕ}
    (hf : ∀ k, 0 < k → k < N → f (k + 1) - f k = c * (f k - f (k - 1))) :
    ∀ k < N, f (k + 1) - f k = c ^ k * (f 1 - f 0) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hf (k + 1) k.succ_pos hk, Nat.add_sub_cancel, ih (by omega), pow_succ]
    ring

/-- The solution of the second-order recurrence: `f(k) = f(0) + (f(1) − f(0)) ∑_{j < k} cʲ` for
`k ≤ N`. -/
theorem eq_add_mul_sum_pow_of_sub_eq_mul_sub {f : ℕ → ℝ} {c : ℝ} {N : ℕ}
    (hf : ∀ k, 0 < k → k < N → f (k + 1) - f k = c * (f k - f (k - 1))) :
    ∀ k ≤ N, f k = f 0 + (f 1 - f 0) * ∑ j ∈ Finset.range k, c ^ j := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have h := sub_eq_pow_mul_sub_of_sub_eq_mul_sub hf k (by omega)
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ← ih (by omega)]
    linarith

/-- **The gambler's ruin, the fair game**: the probability `f(k)` of reaching `N` before `0` from
`k` satisfies `f(0) = 0`, `f(N) = 1` and, by the first step, `f(k) = (f(k − 1) + f(k + 1))/2` for
`0 < k < N`; these equations force `f(k) = k/N`. -/
theorem eq_div_of_gamblers_ruin {f : ℕ → ℝ} {N : ℕ} (h0 : f 0 = 0) (hN : f N = 1)
    (hf : ∀ k, 0 < k → k < N → f k = (f (k - 1) + f (k + 1)) / 2) :
    ∀ k ≤ N, f k = k / N := by
  have hrec : ∀ k, 0 < k → k < N → f (k + 1) - f k = 1 * (f k - f (k - 1)) := fun k hk hkN => by
    have := hf k hk hkN
    linarith
  have hsol := eq_add_mul_sum_pow_of_sub_eq_mul_sub hrec
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, h0,
    sub_zero, zero_add] at hsol
  have hN0 : (N : ℝ) ≠ 0 := by
    rintro h
    have : N = 0 := by exact_mod_cast h
    subst this
    rw [h0] at hN
    exact zero_ne_one hN
  have h1 : f 1 = 1 / N := by
    have := hsol N le_rfl
    rw [hN] at this
    field_simp
    linarith
  intro k hk
  rw [hsol k hk, h1]
  ring

/-- **The gambler's ruin, the biased game**: winning each round with probability `p` and losing
with `q = 1 − p ≠ p`, the probability `f(k)` of reaching `N` before `0` from `k` satisfies
`f(0) = 0`, `f(N) = 1` and `f(k) = p f(k + 1) + q f(k − 1)` for `0 < k < N`; these equations force
`f(k) = (1 − (q/p)ᵏ)/(1 − (q/p)ᴺ)`. -/
theorem eq_div_of_gamblers_ruin_of_ne {f : ℕ → ℝ} {N : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p + q = 1)
    (hne : p ≠ q) (h0 : f 0 = 0) (hN : f N = 1)
    (hf : ∀ k, 0 < k → k < N → f k = p * f (k + 1) + q * f (k - 1)) :
    ∀ k ≤ N, f k = (1 - (q / p) ^ k) / (1 - (q / p) ^ N) := by
  have hrec : ∀ k, 0 < k → k < N → f (k + 1) - f k = q / p * (f k - f (k - 1)) :=
    fun k hk hkN => by
      have := hf k hk hkN
      rw [div_mul_eq_mul_div, eq_div_iff hp.ne']
      linear_combination (-1 : ℝ) * this - f k * hpq
  have hsol := eq_add_mul_sum_pow_of_sub_eq_mul_sub hrec
  have hc : q / p ≠ 1 := by
    intro h
    exact hne ((div_eq_one_iff_eq hp.ne').1 h).symm
  have hc' : 1 - q / p ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  have hgeom : ∀ k, ∑ j ∈ Finset.range k, (q / p) ^ j = (1 - (q / p) ^ k) / (1 - q / p) :=
    fun k => by
      rw [geom_sum_eq hc]
      field_simp
      ring
  simp only [hgeom, h0, sub_zero, zero_add] at hsol
  have hcN : 1 - (q / p) ^ N ≠ 0 := by
    intro h
    have hN' := hsol N le_rfl
    rw [hN, h, zero_div, mul_zero] at hN'
    exact one_ne_zero hN'
  have h1 : f 1 = (1 - q / p) / (1 - (q / p) ^ N) := by
    have := hsol N le_rfl
    rw [hN, mul_div_assoc', eq_div_iff hc'] at this
    rw [eq_div_iff hcN]
    linarith
  intro k hk
  rw [hsol k hk, h1]
  field_simp

/-- **The duration of the fair game**: the mean time `D(k)` to reach `0` or `N` from `k` satisfies
`D(0) = D(N) = 0` and `D(k) = 1 + (D(k − 1) + D(k + 1))/2` for `0 < k < N`; these equations force
`D(k) = k (N − k)`. -/
theorem eq_mul_sub_of_gamblers_ruin_duration {D : ℕ → ℝ} {N : ℕ} (h0 : D 0 = 0) (hN : D N = 0)
    (hD : ∀ k, 0 < k → k < N → D k = 1 + (D (k - 1) + D (k + 1)) / 2) :
    ∀ k ≤ N, D k = k * (N - k) := by
  -- `g = D − k (N − k)` is harmonic with zero boundary values
  set g : ℕ → ℝ := fun k => D k - k * (N - k) with hg
  have hrec : ∀ k, 0 < k → k < N → g (k + 1) - g k = 1 * (g k - g (k - 1)) := fun k hk hkN => by
    have := hD k hk hkN
    simp only [hg, Nat.cast_add, Nat.cast_one, Nat.cast_pred hk]
    linear_combination (-2 : ℝ) * this
  have hsol := eq_add_mul_sum_pow_of_sub_eq_mul_sub hrec
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsol
  have hg0 : g 0 = 0 := by simp [hg, h0]
  have hgN : g N = 0 := by simp [hg, hN]
  intro k hk
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · subst hN0
    obtain rfl : k = 0 := by omega
    simp [h0]
  have h1 : g 1 = 0 := by
    have := hsol N le_rfl
    rw [hgN, hg0] at this
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
    have : (g 1 - 0) * N = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hN'
  have := hsol k hk
  rw [hg0, h1] at this
  simp only [hg] at this
  linarith

/-- **The duration of the biased game**: winning each round with probability `p` and losing with
`q = 1 − p ≠ p`, the mean time `D(k)` to reach `0` or `N` from `k` satisfies `D(0) = D(N) = 0` and
`D(k) = 1 + p D(k + 1) + q D(k − 1)` for `0 < k < N`; these equations force
`D(k) = k/(q − p) − N/(q − p) · (1 − (q/p)ᵏ)/(1 − (q/p)ᴺ)`. -/
theorem eq_sub_of_gamblers_ruin_duration_of_ne {D : ℕ → ℝ} {N : ℕ} {p q : ℝ} (hp : 0 < p)
    (hpq : p + q = 1) (hne : p ≠ q) (h0 : D 0 = 0) (hN : D N = 0)
    (hD : ∀ k, 0 < k → k < N → D k = 1 + p * D (k + 1) + q * D (k - 1)) :
    ∀ k ≤ N, D k = k / (q - p) - N / (q - p) * ((1 - (q / p) ^ k) / (1 - (q / p) ^ N)) := by
  have hqp : q - p ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  intro k hk
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · subst hN0
    obtain rfl : k = 0 := by omega
    simp [h0]
  -- `G = D − k/(q − p)` solves the ruin equations; rescaled, it has boundary values `0` and `1`
  have hG : ∀ k, 0 < k → k < N → D k - k / (q - p) =
      p * (D (k + 1) - ↑(k + 1) / (q - p)) + q * (D (k - 1) - ↑(k - 1) / (q - p)) :=
    fun k hk hkN => by
      have key : (k : ℝ) / (q - p) = 1 + p * ((k + 1) / (q - p)) + q * ((k - 1) / (q - p)) := by
        field_simp
        linear_combination (-(k : ℝ)) * hpq
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_pred hk]
      linear_combination hD k hk hkN - key
  set c : ℝ := -((N : ℝ) / (q - p)) with hcdef
  have hc : c ≠ 0 := neg_ne_zero.2 (div_ne_zero (by exact_mod_cast hN0.ne') hqp)
  have hsol := eq_div_of_gamblers_ruin_of_ne (f := fun k => (D k - k / (q - p)) / c) hp hpq hne
    (by simp [h0]) (by simp only [hN, zero_sub]; exact div_self hc)
    (fun k hk hkN => by
      rw [hG k hk hkN]
      ring) k hk
  rw [div_eq_iff hc, hcdef] at hsol
  linarith

open Equiv Finset in
/-- The position of the maximum over `T` is uniform on `T`, under any condition `P` invariant
under the swaps of `T`: `#{σ | P σ, σ maximal on `T` at `i`} · #T = #{σ | P σ}` for `i ∈ T`. -/
theorem card_perm_argmax_mul {n : ℕ} (T : Finset (Fin n)) (P : Perm (Fin n) → Prop)
    [DecidablePred P] (hP : ∀ σ, ∀ i ∈ T, ∀ i' ∈ T, P (σ * swap i i') ↔ P σ) {i : Fin n}
    (hi : i ∈ T) :
    (univ.filter fun σ : Perm (Fin n) => P σ ∧ ∀ x ∈ T, x ≠ i → σ x < σ i).card * T.card =
      (univ.filter fun σ : Perm (Fin n) => P σ).card := by
  set B : Fin n → Finset (Perm (Fin n)) := fun m =>
    univ.filter fun σ => P σ ∧ ∀ x ∈ T, x ≠ m → σ x < σ m
  have hB : ∀ m ∈ T, (B m).card = (B i).card := fun m hm => by
    symm
    refine card_bij (fun σ _ => σ * swap i m) (fun σ hσ => ?_) (fun σ _ τ _ h => mul_right_cancel h)
      (fun τ hτ => ⟨τ * swap i m, ?_, by simp [mul_assoc]⟩)
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨(hP σ i hi m hm).2 hσ.1, fun x hx hxm => ?_⟩
      rw [Perm.mul_apply, Perm.mul_apply, swap_apply_right]
      by_cases hxi : x = i
      · subst hxi
        rw [swap_apply_left]
        exact hσ.2 m hm (Ne.symm hxm)
      · rw [swap_apply_of_ne_of_ne hxi hxm]
        exact hσ.2 x hx hxi
    · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      refine ⟨(hP τ i hi m hm).2 hτ.1, fun x hx hxi => ?_⟩
      rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left]
      by_cases hxm : x = m
      · subst hxm
        rw [swap_apply_right]
        exact hτ.2 i hi (Ne.symm hxi)
      · rw [swap_apply_of_ne_of_ne hxi hxm]
        exact hτ.2 x hx hxm
  have hU : (univ.filter fun σ : Perm (Fin n) => P σ) = T.biUnion B := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    refine ⟨fun h => ?_, fun ⟨m, _, hm⟩ => (Finset.mem_filter.1 hm).2.1⟩
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image T σ ⟨i, hi⟩
    refine ⟨m, hm, ?_⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h, fun x hx hxm => lt_of_le_of_ne (hmax x hx) (fun e => hxm (σ.injective e))⟩
  have hD : (↑T : Set (Fin n)).PairwiseDisjoint B := by
    intro m hm m' hm' hmm'
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm (h1.2 m' hm' (Ne.symm hmm')) (h2.2 m hm hmm')
  rw [hU, card_biUnion hD, Finset.sum_congr rfl hB, sum_const, smul_eq_mul, mul_comm]

open Equiv Finset in
/-- The best of `n` candidates sits at `m` and the best of the first `m` at `j < m` for
`(n − 1)!/m` of the `n!` orders: `#{σ | σ maximal at m, σ maximal on [0, m) at j} · m · n = n!`. -/
theorem card_perm_argmax_argmax_mul {n : ℕ} {m j : Fin n} (hjm : j < m) :
    (univ.filter fun σ : Perm (Fin n) =>
        (∀ x, x ≠ m → σ x < σ m) ∧ ∀ x < m, x ≠ j → σ x < σ j).card * m * n = n ! := by
  have hall := card_perm_argmax_mul (univ : Finset (Fin n)) (fun _ => True)
    (fun _ _ _ _ _ => Iff.rfl) (Finset.mem_univ m)
  simp only [true_and, Finset.mem_univ, forall_const, card_univ, Fintype.card_fin,
    Finset.filter_true] at hall
  rw [Fintype.card_perm, Fintype.card_fin] at hall
  have hP : ∀ σ : Perm (Fin n), ∀ i ∈ Finset.Iio m, ∀ i' ∈ Finset.Iio m,
      (∀ x, x ≠ m → (σ * swap i i') x < (σ * swap i i') m) → ∀ x, x ≠ m → σ x < σ m := by
    intro σ i hi i' hi' h x hx
    rw [Finset.mem_Iio] at hi hi'
    have hm : swap i i' m = m := swap_apply_of_ne_of_ne (ne_of_gt hi) (ne_of_gt hi')
    have h' := h (swap i i' x) (fun e => hx (by
      rw [← swap_apply_self i i' x, e, hm]))
    simp only [Perm.mul_apply, swap_apply_self, hm] at h'
    exact h'
  have hmax := card_perm_argmax_mul (Finset.Iio m) (fun σ : Perm (Fin n) => ∀ x, x ≠ m → σ x < σ m)
    (fun σ i hi i' hi' => ⟨hP σ i hi i' hi', fun h => hP (σ * swap i i') i hi i' hi' (by
      rwa [mul_assoc, swap_mul_self, mul_one])⟩) (Finset.mem_Iio.2 hjm)
  simp only [Finset.mem_Iio, Fin.card_Iio] at hmax
  rw [hmax, hall]

open Equiv Finset in
/-- **The secretary problem**: interviewing `n` candidates in a random order, rejecting the first
`r ≥ 1` and then accepting the first candidate better than all before (a record at a position
`i ≥ r`), one hires the best with probability `(r/n) ∑_{r ≤ m < n} 1/m`: the best sits at `m ≥ r`
and the best of the first `m` among the first `r`. -/
theorem card_perm_secretary_div {n r : ℕ} (hr : 0 < r) :
    ((univ.filter fun σ : Perm (Fin n) => ∃ i : Fin n, r ≤ (i : ℕ) ∧ (∀ j < i, σ j < σ i) ∧
        (∀ j : Fin n, r ≤ (j : ℕ) → j < i → ¬∀ x < j, σ x < σ j) ∧ ∀ x, σ x ≤ σ i).card : ℝ) /
      n ! = r / n * ∑ m ∈ Finset.Ico r n, 1 / (m : ℝ) := by
  set C : Fin n → Fin n → Finset (Perm (Fin n)) := fun m j => univ.filter fun σ =>
    (∀ x, x ≠ m → σ x < σ m) ∧ ∀ x < m, x ≠ j → σ x < σ j with hC
  set M : Finset (Fin n) := univ.filter fun m => r ≤ (m : ℕ) with hM
  set J : Finset (Fin n) := univ.filter fun j => (j : ℕ) < r with hJ
  have hU : (univ.filter fun σ : Perm (Fin n) => ∃ i : Fin n, r ≤ (i : ℕ) ∧
      (∀ j < i, σ j < σ i) ∧ (∀ j : Fin n, r ≤ (j : ℕ) → j < i → ¬∀ x < j, σ x < σ j) ∧
        ∀ x, σ x ≤ σ i) = M.biUnion fun m => J.biUnion (C m) := by
    ext σ
    simp only [hC, hM, hJ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hri, -, hnorec, hmax⟩
      obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.Iio i) σ
        ⟨⟨0, by omega⟩, Finset.mem_Iio.2 (Fin.lt_def.2 (by simp; omega))⟩
      rw [Finset.mem_Iio] at hj
      refine ⟨i, hri, j, ?_, fun x hx => lt_of_le_of_ne (hmax x) (fun e => hx (σ.injective e)),
        fun x hx hxj => lt_of_le_of_ne (hjmax x (Finset.mem_Iio.2 hx))
          (fun e => hxj (σ.injective e))⟩
      by_contra h
      exact hnorec j (by omega) hj fun x hx => lt_of_le_of_ne
        (hjmax x (Finset.mem_Iio.2 (hx.trans hj))) (fun e => (ne_of_lt hx) (σ.injective e))
    · rintro ⟨m, hrm, j, hjr, hgl, hloc⟩
      refine ⟨m, hrm, fun x hx => hgl x hx.ne, fun x hrx hxm hrec => ?_, fun x => ?_⟩
      · have hjx : j < x := Fin.lt_def.2 (by omega)
        exact lt_asymm (hrec j hjx) (hloc x hxm (ne_of_gt hjx))
      · by_cases hx : x = m
        · rw [hx]
        · exact (hgl x hx).le
  have hDM : (↑M : Set (Fin n)).PairwiseDisjoint fun m => J.biUnion (C m) := by
    intro m _ m' _ hmm'
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [hC, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨_, _, h1, -⟩ := h1
    obtain ⟨_, _, h2, -⟩ := h2
    exact lt_asymm (h1 m' (Ne.symm hmm')) (h2 m hmm')
  have hDJ : ∀ m ∈ M, (↑J : Set (Fin n)).PairwiseDisjoint (C m) := by
    intro m hm j hj j' hj' hjj'
    simp only [hM, hJ, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hm hj hj'
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm (h1.2 j' (Fin.lt_def.2 (by omega)) (Ne.symm hjj'))
      (h2.2 j (Fin.lt_def.2 (by omega)) hjj')
  have hcard : ∀ m ∈ M, ∀ j ∈ J, ((C m j).card : ℝ) = n ! / (m * n) := by
    intro m hm j hj
    simp only [hM, hJ, Finset.mem_filter, Finset.mem_univ, true_and] at hm hj
    have h := card_perm_argmax_argmax_mul (n := n) (m := m) (j := j) (Fin.lt_def.2 (by omega))
    have hm0 : (m : ℝ) ≠ 0 := by
      have : (0 : ℕ) < m := by omega
      exact_mod_cast this.ne'
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (0 : ℕ) < n := by omega
      exact_mod_cast this.ne'
    rw [eq_div_iff (mul_ne_zero hm0 hn0), ← mul_assoc]
    exact_mod_cast h
  rw [hU, card_biUnion hDM, Finset.sum_congr rfl fun m hm => card_biUnion (hDJ m hm)]
  push_cast
  rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl (hcard m hm)]
  have hMI : M.map Fin.valEmbedding = Finset.Ico r n := by
    ext k
    simp only [hM, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    exact ⟨fun ⟨m, hm, e⟩ => e ▸ ⟨hm, m.isLt⟩, fun h => ⟨⟨k, h.2⟩, h.1, rfl⟩⟩
  rw [← hMI, Finset.sum_map]
  simp only [Fin.valEmbedding_apply, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [hM, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  have hJr : (J.card : ℝ) = r := by
    rw [hJ, Fin.card_filter_val_lt, min_eq_right (by omega)]
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  rw [hJr]
  field_simp

open Equiv Finset in
/-- **The secretary problem in the limit**: with cutoffs `rₙ ≥ 1`, `rₙ/n → x > 0`, the probability
of hiring the best tends to `−x log x`. -/
theorem tendsto_card_perm_secretary_div {r : ℕ → ℕ} {x : ℝ} (hx : 0 < x) (hr : ∀ n, 0 < r n)
    (hrn : ∀ᶠ n in atTop, r n ≤ n) (hratio : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 x)) :
    Tendsto (fun n => ((univ.filter fun σ : Perm (Fin n) => ∃ i : Fin n, r n ≤ (i : ℕ) ∧
        (∀ j < i, σ j < σ i) ∧ (∀ j : Fin n, r n ≤ (j : ℕ) → j < i → ¬∀ x < j, σ x < σ j) ∧
          ∀ x, σ x ≤ σ i).card : ℝ) / n !) atTop (𝓝 (-(x * Real.log x))) := by
  simp_rw [card_perm_secretary_div (hr _)]
  have hIco : ∀ n, Finset.Ico (r n) n = Finset.Ioc (r n - 1) (n - 1) := fun n => by
    have := hr n
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  simp_rw [hIco]
  -- `rₙ → ∞`, so `(rₙ − 1)/(n − 1) → x`
  have hrR : Tendsto (fun n => (r n : ℝ)) atTop atTop := by
    refine (hratio.pos_mul_atTop hx tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hrN : Tendsto r atTop atTop := tendsto_natCast_atTop_iff.1 hrR
  have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hratio' : Tendsto (fun n => ((r n - 1 : ℕ) : ℝ) / (n - 1 : ℕ)) atTop (𝓝 x) := by
    have h := (hratio.sub hinv).div (tendsto_const_nhds.sub hinv) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, sub_zero, div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [Nat.cast_sub (hr n), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Pi.div_apply]
    field_simp
  have hsum := tendsto_sum_Ioc_inv hx ((tendsto_sub_atTop_nat 1).comp hrN)
    (tendsto_sub_atTop_nat 1) (by filter_upwards [hrn] with n hn; exact Nat.sub_le_sub_right hn 1)
    hratio'
  have := hratio.mul hsum
  rwa [mul_neg] at this

open Equiv Finset in
/-- **The secretary problem, the optimal cutoff**: rejecting the first `⌊n/e⌋ + 1` candidates,
one hires the best with probability tending to `1/e`. -/
theorem tendsto_card_perm_secretary_div_exp :
    Tendsto (fun n => ((univ.filter fun σ : Perm (Fin n) => ∃ i : Fin n,
        ⌊n / rexp 1⌋₊ + 1 ≤ (i : ℕ) ∧ (∀ j < i, σ j < σ i) ∧
          (∀ j : Fin n, ⌊n / rexp 1⌋₊ + 1 ≤ (j : ℕ) → j < i → ¬∀ x < j, σ x < σ j) ∧
            ∀ x, σ x ≤ σ i).card : ℝ) / n !) atTop (𝓝 (rexp (-1))) := by
  have he : 0 < rexp 1 := Real.exp_pos 1
  have hratio : Tendsto (fun n : ℕ => ((⌊n / rexp 1⌋₊ + 1 : ℕ) : ℝ) / n) atTop (𝓝 (rexp 1)⁻¹) := by
    have hup : Tendsto (fun n : ℕ => (rexp 1)⁻¹ + 1 / (n : ℝ)) atTop (𝓝 (rexp 1)⁻¹) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ hn']
      push_cast
      have := Nat.lt_floor_add_one ((n : ℝ) / rexp 1)
      rw [div_lt_iff₀ he] at this
      rw [inv_mul_eq_div, div_le_iff₀ he]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ hn']
      push_cast
      have := Nat.floor_le (div_nonneg hn'.le he.le)
      rw [add_mul, one_div_mul_cancel hn'.ne', inv_mul_eq_div]
      linarith
  have h := tendsto_card_perm_secretary_div (r := fun n => ⌊n / rexp 1⌋₊ + 1) (inv_pos.2 he)
    (fun n => Nat.succ_pos _) ?_ hratio
  · rwa [Real.log_inv, Real.log_exp, mul_neg, mul_one, neg_neg, ← Real.exp_neg] at h
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : ⌊(n : ℝ) / rexp 1⌋₊ < n := by
      rw [Nat.floor_lt (div_nonneg hn'.le he.le), div_lt_iff₀ he]
      nlinarith [Real.add_one_lt_exp (one_ne_zero)]
    omega

open Finset in
/-- `#{i | f i = true} + #{i | f i = false} = n` for `f : Fin n → Bool`. -/
theorem card_filter_eq_true_add_card_filter_eq_false {n : ℕ} (f : Fin n → Bool) :
    #{i | f i = true} + #{i | f i = false} = n := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun i _ h1 h2 => by
    rw [h1] at h2; exact Bool.noConfusion h2), ← Finset.filter_or]
  simp only [Bool.eq_false_or_eq_true, Finset.filter_true, card_univ, Fintype.card_fin]

open Finset in
/-- **Pólya's urn**: the probability of the draws `f : Fin n → Bool` (`true` red, `false` blue,
`f 0` the last draw) from an urn holding one red and one blue ball, each drawn ball being returned
with another of its colour: before the last draw the urn holds `n + 1` balls, `1 + #{earlier
draws of that colour}` of the colour drawn. -/
def polyaUrnProb : (n : ℕ) → (Fin n → Bool) → ℝ
  | 0, _ => 1
  | n + 1, f => polyaUrnProb n (Fin.tail f) * (#{i : Fin n | f i.succ = f 0} + 1 : ℕ) / (n + 2 : ℕ)

open Finset in
/-- The draws of Pólya's urn are exchangeable: `k` red and `n − k` blue draws, in any order, have
probability `k! (n − k)!/(n + 1)!`. -/
theorem polyaUrnProb_eq (n : ℕ) (f : Fin n → Bool) :
    polyaUrnProb n f = (#{i | f i = true})! * (#{i | f i = false})! / (n + 1)! := by
  induction n with
  | zero => simp [polyaUrnProb]
  | succ n ih =>
    have hab := card_filter_eq_true_add_card_filter_eq_false fun i : Fin n => f i.succ
    have ht : ∀ i, Fin.tail f i = f i.succ := fun i => rfl
    rw [polyaUrnProb, ih, Fin.card_filter_univ_succ' (fun i => f i = true),
      Fin.card_filter_univ_succ' (fun i => f i = false)]
    simp only [ht]
    set a := #{i : Fin n | f i.succ = true} with ha
    set b := #{i : Fin n | f i.succ = false} with hb
    have hf : (n + 1 + 1)! = (n + 2) * (n + 1)! := Nat.factorial_succ _
    rcases Bool.eq_false_or_eq_true (f 0) with h0 | h0
    · simp only [h0, ↓reduceIte, Bool.true_eq_false, zero_add]
      rw [← ha, hf, add_comm 1 a, Nat.factorial_succ a]
      push_cast
      field_simp
    · simp only [h0, ↓reduceIte, Bool.false_eq_true, zero_add]
      rw [← hb, hf, add_comm 1 b, Nat.factorial_succ b]
      push_cast
      field_simp

open Finset in
/-- The `f : Fin n → Bool` with `k` values `true` are the `k`-subsets of `Fin n`, `C(n, k)` of
them. -/
theorem card_filter_card_eq_true (n k : ℕ) :
    #{f : Fin n → Bool | #{i | f i = true} = k} = n.choose k := by
  rw [show n.choose k = #(powersetCard k (univ : Finset (Fin n))) by
    rw [card_powersetCard, card_univ, Fintype.card_fin]]
  refine Finset.card_bij (fun f _ => univ.filter fun i => f i = true) (fun f hf => ?_)
    (fun f _ g _ h => ?_) (fun S hS => ⟨fun i => decide (i ∈ S), ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact hf
  · funext i
    have := congrArg (i ∈ ·) h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    cases hf : f i <;> cases hg : g i <;> simp_all
  · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hS]
  · ext i
    simp

open Finset in
/-- **Pólya's urn gives the uniform law**: after `n` draws from an urn starting with one red and
one blue ball, the number of red draws is uniform on `{0, …, n}`, each value `k` having
probability `C(n, k) k! (n − k)!/(n + 1)! = 1/(n + 1)`. -/
theorem sum_polyaUrnProb_card_eq {n k : ℕ} (hk : k ≤ n) :
    ∑ f : Fin n → Bool with #{i | f i = true} = k, polyaUrnProb n f = 1 / (n + 1) := by
  have hfalse := card_filter_eq_true_add_card_filter_eq_false (n := n)
  rw [Finset.sum_congr rfl fun f hf => by
    rw [polyaUrnProb_eq, (Finset.mem_filter.1 hf).2,
      show #{i | f i = false} = n - k by
        have := hfalse f; rw [(Finset.mem_filter.1 hf).2] at this; omega]]
  rw [Finset.sum_const, nsmul_eq_mul]
  rw [card_filter_card_eq_true]
  have h := Nat.choose_mul_factorial_mul_factorial hk
  have hf : (n + 1)! = (n + 1) * n ! := Nat.factorial_succ n
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  rw [hf]
  push_cast
  rw [← Nat.cast_inj (R := ℝ)] at h
  push_cast at h
  field_simp
  linear_combination h

open Finset in
/-- **Pólya's urn is a mixture of coin tossing**: the draws have the law of independent tosses of
a coin whose bias is uniform on `[0, 1]`, `P(f) = ∫ x^{#red} (1 − x)^{#blue} dBeta(1, 1)(x)`. -/
theorem polyaUrnProb_eq_integral (n : ℕ) (f : Fin n → Bool) :
    polyaUrnProb n f =
      ∫ x, x ^ #{i | f i = true} * (1 - x) ^ #{i | f i = false} ∂(betaMeasure 1 1) := by
  have hfalse := card_filter_eq_true_add_card_filter_eq_false f
  set a := #{i | f i = true}
  set b := #{i | f i = false}
  have h := integral_rpow_mul_one_sub_rpow_betaMeasure (a := 1) (b := 1) (p := a) (q := b)
    one_pos one_pos (by positivity) (by positivity)
  simp only [Real.rpow_natCast] at h
  rw [h, polyaUrnProb_eq, beta, beta, add_comm (1 : ℝ) a, add_comm (1 : ℝ) b,
    show (a : ℝ) + 1 + (b + 1) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; rw [← hfalse]; push_cast; ring,
    show (1 : ℝ) + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_one]
  simp only [Nat.factorial_one, Nat.cast_one, mul_one, div_one]
  rfl

/-- **The comparisons of quicksort**: the mean number `Cₙ` of comparisons quicksort makes on `n`
distinct keys in random order satisfies, by the first pivot, `C₀ = 0` and
`Cₙ = n − 1 + (2/n) ∑_{k < n} Cₖ`; these equations force `Cₙ = 2(n + 1)Hₙ − 4n`. -/
theorem eq_harmonic_of_quicksort {C : ℕ → ℝ} (h0 : C 0 = 0)
    (hC : ∀ n, 0 < n → C n = n - 1 + 2 / n * ∑ k ∈ Finset.range n, C k) :
    ∀ n, C n = 2 * (n + 1) * harmonic n - 4 * n := by
  -- `n Cₙ = (n + 1) Cₙ₋₁ + 2(n − 1)`, by differencing `n Cₙ = n(n − 1) + 2 ∑_{k < n} Cₖ`
  have hmul : ∀ n, 0 < n → n * C n = n * (n - 1) + 2 * ∑ k ∈ Finset.range n, C k := fun n hn => by
    rw [hC n hn]
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hstep : ∀ n : ℕ, (n + 1 : ℝ) * C (n + 1) = (n + 2) * C n + 2 * n := fun n => by
    have h1 := hmul (n + 1) n.succ_pos
    rw [Finset.sum_range_succ] at h1
    push_cast at h1
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Finset.range_zero, Finset.sum_empty, h0] at h1 ⊢
      push_cast at h1 ⊢
      linarith
    · have h2 := hmul n hn
      linear_combination h1 - h2
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have h := hstep n
    rw [ih] at h
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    rw [h, harmonic_succ]
    push_cast
    field_simp
    ring

/-- **Quicksort makes `~ 2n log n` comparisons**: under the first-pivot equations,
`Cₙ/(n log n) → 2`, through `Hₙ − log n → γ`. -/
theorem tendsto_quicksort_div {C : ℕ → ℝ} (h0 : C 0 = 0)
    (hC : ∀ n, 0 < n → C n = n - 1 + 2 / n * ∑ k ∈ Finset.range n, C k) :
    Tendsto (fun n : ℕ => C n / (n * Real.log n)) atTop (𝓝 2) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinvlog : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have hratio : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have hγ := Real.tendsto_harmonic_sub_log.mul hinvlog
  rw [mul_zero] at hγ
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul hratio).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hγ) |>.sub
    (hinvlog.const_mul 4)
  rw [mul_one, add_zero, mul_one, mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hl : Real.log n ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    exact (Real.log_pos this).ne'
  rw [eq_harmonic_of_quicksort h0 hC n]
  field_simp
  ring

/-- The binomial tail `P(Bin(m, p) ≥ a) = ∑_{a ≤ j ≤ m} C(m, j) pʲ q^{m−j}`, `q = 1 − p`, conditioned
on the first trial: `P(Bin(m + 1, p) ≥ a + 1) = p P(Bin(m, p) ≥ a) + q P(Bin(m, p) ≥ a + 1)`. -/
theorem sum_binomial_tail_succ (p q : ℝ) (a m : ℕ) :
    ∑ j ∈ Finset.range (m + 2), (if a + 1 ≤ j then (m + 1).choose j * p ^ j * q ^ (m + 1 - j) else 0) =
      p * ∑ j ∈ Finset.range (m + 1), (if a ≤ j then m.choose j * p ^ j * q ^ (m - j) else 0) +
        q * ∑ j ∈ Finset.range (m + 1),
          (if a + 1 ≤ j then m.choose j * p ^ j * q ^ (m - j) else 0) := by
  -- the trials after a first failure
  have hB : ∑ i ∈ Finset.range (m + 1),
      (if a ≤ i then (m.choose (i + 1) : ℝ) * p ^ (i + 1) * q ^ (m - i) else 0) =
        q * ∑ j ∈ Finset.range (m + 1),
          (if a + 1 ≤ j then m.choose j * p ^ j * q ^ (m - j) else 0) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun j =>
      if a + 1 ≤ j then (m.choose j : ℝ) * p ^ j * q ^ (m - j) else 0)]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, ite_self, add_zero,
      Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, add_le_add_iff_right]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i < m := Finset.mem_range.1 hi
    split_ifs
    · rw [show m - i = m - (i + 1) + 1 by omega, pow_succ]
      ring
    · ring
  rw [Finset.sum_range_succ', ← hB, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, add_zero, add_le_add_iff_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [Nat.choose_succ_succ, Nat.cast_add, show m + 1 - (i + 1) = m - i by omega, pow_succ]
    ring
  · ring

/-- **The problem of points** (Pascal, Fermat): a game interrupted when one player needs `a` more
wins and the other `b`, each round won by the first with probability `p` and by the second with
`q = 1 − p`; the first player's chance `W(a, b)` satisfies `W(0, b) = 1` for `b > 0`,
`W(a, 0) = 0` for `a > 0` and, by the next round, `W(a + 1, b + 1) = p W(a, b + 1) + q W(a + 1, b)`;
these equations force `W(a, b) = P(Bin(a + b − 1, p) ≥ a)`, as if all `a + b − 1` remaining rounds
were played. -/
theorem eq_sum_binomial_of_problem_of_points {W : ℕ → ℕ → ℝ} {p q : ℝ} (hpq : p + q = 1)
    (h0 : ∀ b, 0 < b → W 0 b = 1) (h0' : ∀ a, 0 < a → W a 0 = 0)
    (hW : ∀ a b, W (a + 1) (b + 1) = p * W a (b + 1) + q * W (a + 1) b) (a b : ℕ) :
    W a (b + 1) = ∑ j ∈ Finset.range (a + b + 1),
      (if a ≤ j then ((a + b).choose j : ℝ) * p ^ j * q ^ (a + b - j) else 0) := by
  -- by induction on the number `n = a + b` of rounds left after the next
  suffices h : ∀ n a b, a + b = n → W a (b + 1) = ∑ j ∈ Finset.range (n + 1),
      (if a ≤ j then (n.choose j : ℝ) * p ^ j * q ^ (n - j) else 0) from h _ a b rfl
  intro n
  induction n with
  | zero =>
    intro a b hab
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simp [h0 1 one_pos]
  | succ n ih =>
    intro a b hab
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [h0 _ b.succ_pos]
      simp only [zero_le, ↓reduceIte]
      have h := add_pow p q (n + 1)
      rw [hpq, one_pow] at h
      rw [h]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      have hn : a = n := by omega
      subst hn
      rw [hW, h0' _ a.succ_pos, mul_zero, add_zero, ih a 0 (by omega), sum_binomial_tail_succ]
      rw [show (∑ j ∈ Finset.range (a + 1), (if a + 1 ≤ j then (a.choose j : ℝ) * p ^ j *
          q ^ (a - j) else 0)) = 0 from Finset.sum_eq_zero fun j hj => by
        exact ite_eq_right_iff.2 fun h => absurd h (by have := Finset.mem_range.1 hj; omega)]
      ring
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [hW, ih a (b + 1) (by omega), ih (a + 1) b (by omega), sum_binomial_tail_succ]

/-- Fermat's example: needing `2` wins against `3` in a fair game, the first player wins with
probability `11/16`. -/
theorem problem_of_points_two_three {W : ℕ → ℕ → ℝ} (h0 : ∀ b, 0 < b → W 0 b = 1)
    (h0' : ∀ a, 0 < a → W a 0 = 0)
    (hW : ∀ a b, W (a + 1) (b + 1) = 1 / 2 * W a (b + 1) + 1 / 2 * W (a + 1) b) :
    W 2 3 = 11 / 16 := by
  rw [eq_sum_binomial_of_problem_of_points (by norm_num) h0 h0' hW 2 2]
  simp [Finset.sum_range_succ, Nat.choose]
  norm_num

/-- The largest of `k + 1` distinct serial numbers drawn from `{1, …, N}`, summed over the draws:
`(k + 2) ∑_S max S = (k + 1)(N + 1) C(N, k + 1)`. -/
theorem sum_sup_powersetCard_Icc (N k : ℕ) :
    (k + 2) * ∑ S ∈ (Finset.Icc 1 N).powersetCard (k + 1), S.sup id =
      (k + 1) * (N + 1) * N.choose (k + 1) := by
  induction N generalizing k with
  | zero => simp
  | succ N ih =>
    have hN : N + 1 ∉ Finset.Icc 1 N := by simp
    have hI : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hI, Finset.powersetCard_succ_insert hN, Finset.sum_union, Finset.sum_image]
    · -- the draws containing `N + 1` have it as their maximum
      have hmax : ∀ T ∈ (Finset.Icc 1 N).powersetCard k, (insert (N + 1) T).sup id = N + 1 :=
        fun T hT => by
          rw [Finset.sup_insert, id]
          refine max_eq_left (Finset.sup_le fun m hm => ?_)
          have := (Finset.mem_powersetCard.1 hT).1 hm
          rw [Finset.mem_Icc] at this
          simp only [id]
          omega
      rw [Finset.sum_congr rfl hmax, Finset.sum_const, Finset.card_powersetCard, Nat.card_Icc,
        Nat.add_sub_cancel, smul_eq_mul, mul_add, ih k]
      have F1 := Nat.add_one_mul_choose_eq N k
      have F2 := Nat.choose_mul_succ_eq N (k + 1)
      rcases le_or_gt k N with hk | hk
      · have hs : N + 1 - (k + 1) = N - k := by omega
        rw [hs] at F2
        zify [hk] at F1 F2 ⊢
        linear_combination (↑k + 2 : ℤ) * F1 + (↑k + 1 : ℤ) * F2
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : N < k + 1),
          Nat.choose_eq_zero_of_lt (by omega : N + 1 < k + 1)]
        ring
    · intro T hT T' hT' h
      have hT := Finset.mem_powersetCard.1 hT
      have hT' := Finset.mem_powersetCard.1 hT'
      have hnT : N + 1 ∉ T := fun h' => hN (hT.1 h')
      have hnT' : N + 1 ∉ T' := fun h' => hN (hT'.1 h')
      rw [← Finset.erase_insert hnT, ← Finset.erase_insert hnT', h]
    · rw [Finset.disjoint_left]
      intro S hS hS'
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.1 hS'
      exact hN ((Finset.mem_powersetCard.1 hS).1 (Finset.mem_insert_self _ _))

/-- **The German tank problem**: from `k + 1 ≤ N` distinct serial numbers drawn at random from
`{1, …, N}`, the largest `M` has mean `(k + 1)(N + 1)/(k + 2)`, so `(k + 2)/(k + 1) · M − 1` is an
unbiased estimate of `N`. -/
theorem sum_sup_powersetCard_Icc_div {N k : ℕ} (hk : k + 1 ≤ N) :
    (∑ S ∈ (Finset.Icc 1 N).powersetCard (k + 1), ((k + 2 : ℝ) / (k + 1) * S.sup id - 1)) /
      N.choose (k + 1) = N := by
  have h : ((k + 2 : ℕ) : ℝ) * ∑ S ∈ (Finset.Icc 1 N).powersetCard (k + 1), ((S.sup id : ℕ) : ℝ) =
      ((k + 1) * (N + 1) * N.choose (k + 1) : ℕ) := by
    rw [← sum_sup_powersetCard_Icc]
    push_cast
    ring
  have hc : (N.choose (k + 1) : ℝ) ≠ 0 := by
    have := Nat.choose_pos hk
    positivity
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_powersetCard,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  push_cast at h
  rw [div_eq_iff hc]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, mul_comm _ (∑ S ∈ _, _), mul_div_assoc]
  field_simp
  linear_combination h

/-- **The Ehrenfest urn**: `N` balls in two urns, a ball chosen at random moving to the other urn,
so that from `k` balls in the first urn the chain moves to `k − 1` with probability `k/N` and to
`k + 1` with probability `(N − k)/N`; a stationary law `w` on `{0, …, N}`,
`w(k) = w(k − 1)(N − k + 1)/N + w(k + 1)(k + 1)/N`, is the binomial law `Bin(N, 1/2)`, the net flow
across each edge vanishing. -/
theorem eq_choose_div_of_ehrenfest {N : ℕ} (hN : 0 < N) {w : ℕ → ℝ} (h0 : w 0 = w 1 / N)
    (hw : ∀ k, 0 < k → k < N → w k = w (k - 1) * (N - k + 1) / N + w (k + 1) * (k + 1) / N)
    (hsum : ∑ k ∈ Finset.range (N + 1), w k = 1) :
    ∀ k ≤ N, w k = N.choose k / 2 ^ N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  -- detailed balance: `w(k + 1)(k + 1) = w(k)(N − k)`
  have hdb : ∀ k < N, w (k + 1) * (k + 1) = w k * (N - k) := by
    intro k hk
    induction k with
    | zero =>
      rw [h0] at *
      field_simp
      simp
    | succ k ih =>
      have h := hw (k + 1) k.succ_pos hk
      have ih := ih (by omega)
      rw [Nat.add_sub_cancel] at h
      field_simp at h
      push_cast at h ih ⊢
      linear_combination -h + ih
  -- so `w(k) = w(0) C(N, k)`
  have hc : ∀ k ≤ N, w k = w 0 * N.choose k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hdb k (by omega)
      have hch := Nat.choose_succ_right_eq N k
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      apply mul_right_cancel₀ hk1
      rw [h, ih (by omega)]
      have : ((N.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((N.choose k * (N - k) : ℕ) : ℝ) := by
        rw [hch]
      push_cast [Nat.cast_sub (by omega : k ≤ N)] at this
      linear_combination (-(w 0)) * this
  have h00 : w 0 = 1 / 2 ^ N := by
    rw [Finset.sum_congr rfl fun k hk => hc k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)),
      ← Finset.mul_sum] at hsum
    have := Nat.sum_range_choose N
    rw [← Nat.cast_inj (R := ℝ)] at this
    push_cast at this
    rw [this] at hsum
    field_simp
    linarith
  intro k hk
  rw [hc k hk, h00]
  ring

/-- The binomial law `Bin(N, 1/2)` is stationary for the Ehrenfest urn. -/
theorem ehrenfest_choose_div {N k : ℕ} (hk : 0 < k) (hkN : k < N) :
    (N.choose k : ℝ) / 2 ^ N = N.choose (k - 1) / 2 ^ N * (N - k + 1) / N +
      N.choose (k + 1) / 2 ^ N * (k + 1) / N := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := Nat.choose_succ_right_eq N j
  have h2 := Nat.choose_succ_right_eq N (j + 1)
  have hN : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    positivity
  rw [Nat.add_sub_cancel]
  have e1 : ((N.choose (j + 1) : ℕ) : ℝ) * (j + 1) = N.choose j * (N - j) := by
    rw [← Nat.cast_sub (by omega : j ≤ N)]
    exact_mod_cast h1
  have e2 : ((N.choose (j + 1 + 1) : ℕ) : ℝ) * (j + 1 + 1) = N.choose (j + 1) * (N - (j + 1)) := by
    rw [← Nat.cast_add_one, ← Nat.cast_add_one, ← Nat.cast_sub (by omega : j + 1 ≤ N)]
    exact_mod_cast h2
  push_cast at e1 e2 ⊢
  have e : (N.choose j : ℝ) / 2 ^ N * (N - (j + 1) + 1) / N +
      N.choose (j + 1 + 1) / 2 ^ N * (j + 1 + 1) / N =
        ((N.choose j) * (N - j) + N.choose (j + 1 + 1) * (j + 1 + 1)) / (2 ^ N * N) := by
    field_simp
    ring
  rw [e, ← e1, e2]
  field_simp
  ring

/-- `∑_{j ≤ N} C(N + j, j)/2ʲ = 2ᴺ`. -/
theorem sum_choose_add_div_two_pow (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), ((N + j).choose j : ℝ) / 2 ^ j = 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    set T := ∑ j ∈ Finset.range (N + 1 + 1), ((N + 1 + j).choose j : ℝ) / 2 ^ j with hT
    -- Pascal's rule at each `j = i + 1`
    have hP : T = ∑ j ∈ Finset.range (N + 1 + 1), ((N + j).choose j : ℝ) / 2 ^ j +
        1 / 2 * ∑ i ∈ Finset.range (N + 1), ((N + 1 + i).choose i : ℝ) / 2 ^ i := by
      have key : ∀ i : ℕ, ((N + 1 + (i + 1)).choose (i + 1) : ℝ) / 2 ^ (i + 1) =
          ((N + (i + 1)).choose (i + 1) : ℝ) / 2 ^ (i + 1) +
            1 / 2 * (((N + 1 + i).choose i : ℝ) / 2 ^ i) := fun i => by
        rw [show N + 1 + (i + 1) = (N + 1 + i) + 1 by ring, Nat.choose_succ_succ,
          show N + 1 + i = N + (i + 1) by ring, pow_succ]
        push_cast
        ring
      rw [hT, Finset.sum_range_succ', Finset.sum_range_succ' (fun j => ((N + j).choose j : ℝ) / 2 ^ j),
        Finset.mul_sum, Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib]
      simp only [Nat.choose_zero_right]
      ring
    -- the last terms: `C(2N + 2, N + 1) = 2 C(2N + 1, N + 1)`
    have hlast : ((N + 1 + (N + 1)).choose (N + 1) : ℝ) = 2 * (N + (N + 1)).choose (N + 1) := by
      have h := Nat.choose_succ_succ (2 * N + 1) N
      rw [Nat.choose_symm_half] at h
      rw [show N + 1 + (N + 1) = 2 * N + 1 + 1 by ring, show N + (N + 1) = 2 * N + 1 by ring, h,
        Nat.choose_symm_half]
      push_cast
      ring
    rw [Finset.sum_range_succ (fun j => ((N + j).choose j : ℝ) / 2 ^ j), ih] at hP
    have hT' : T = ∑ i ∈ Finset.range (N + 1), ((N + 1 + i).choose i : ℝ) / 2 ^ i +
        ((N + 1 + (N + 1)).choose (N + 1) : ℝ) / 2 ^ (N + 1) := by
      rw [hT, Finset.sum_range_succ]
    rw [hlast] at hT'
    rw [pow_succ] at hT' hP
    field_simp at hT' hP
    have h3 : T * 2 ^ N = 2 * 2 ^ N * 2 ^ N := by linear_combination hP - hT'
    rw [pow_succ]
    exact mul_right_cancel₀ (by positivity : (2 : ℝ) ^ N ≠ 0) (by linear_combination h3)

/-- `∑_{j ≤ N} j C(N + j, j)/2ʲ = (N + 1) 2ᴺ − (N + 1) C(2N + 1, N)/2ᴺ`. -/
theorem sum_mul_choose_add_div_two_pow (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), (j : ℝ) * (N + j).choose j / 2 ^ j =
      (N + 1) * 2 ^ N - (N + 1) * (2 * N + 1).choose N / 2 ^ N := by
  -- `j C(N + j, j) = (N + 1) C(N + 1 + (j − 1), j − 1)`
  have key : ∀ i : ℕ, ((i + 1 : ℕ) : ℝ) * (N + (i + 1)).choose (i + 1) / 2 ^ (i + 1) =
      (N + 1) / 2 * (((N + 1 + i).choose i : ℝ) / 2 ^ i) := fun i => by
    have h := Nat.choose_succ_right_eq (N + (i + 1)) N
    rw [Nat.add_sub_cancel_left] at h
    have e1 : (N + (i + 1)).choose N = (N + (i + 1)).choose (i + 1) := Nat.choose_symm_add
    have e2 : (N + (i + 1)).choose (N + 1) = (N + 1 + i).choose i := by
      rw [show N + (i + 1) = N + 1 + i by ring]
      exact Nat.choose_symm_add
    rw [← e1, ← e2]
    have h' : ((N + (i + 1)).choose (N + 1) : ℝ) * (N + 1) = (N + (i + 1)).choose N * (i + 1) := by
      exact_mod_cast h
    rw [pow_succ]
    field_simp
    push_cast
    linear_combination (-1 : ℝ) * h'
  have hS := sum_choose_add_div_two_pow (N + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hS
  have hlast : ((N + 1 + (N + 1)).choose (N + 1) : ℝ) = 2 * (2 * N + 1).choose N := by
    have h := Nat.choose_succ_succ (2 * N + 1) N
    rw [Nat.choose_symm_half] at h
    rw [show N + 1 + (N + 1) = 2 * N + 1 + 1 by ring, h]
    push_cast
    ring
  rw [hlast, show N + 1 + N = 2 * N + 1 by ring] at hS
  rw [Finset.sum_range_succ', Finset.sum_congr rfl fun i _ => key i, ← Finset.mul_sum]
  simp only [CharP.cast_eq_zero, zero_mul, zero_div, add_zero]
  have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
  rw [pow_succ] at hS
  field_simp at hS ⊢
  linear_combination hS

/-- The terms of Banach's matchbox law, reflected: `C(2N − (N − j), N)/2^{2N − (N − j)}
= C(N + j, j)/(2ʲ 2ᴺ)` for `j ≤ N`. -/
theorem choose_sub_div_two_pow_reflect {N j : ℕ} (hj : j ≤ N) :
    ((2 * N - (N - j)).choose N : ℝ) / 2 ^ (2 * N - (N - j)) = (N + j).choose j / 2 ^ j / 2 ^ N := by
  rw [show 2 * N - (N - j) = N + j by omega, Nat.choose_symm_add, pow_add, mul_comm, div_div]

/-- **Banach's matchbox problem**: a smoker carries two boxes of `N` matches and takes a match from
either at random; when one box is first found empty the other holds `k` matches with probability
`uₖ = C(2N − k, N)/2^{2N − k}`, and these sum to `1`. -/
theorem sum_banach_matchbox (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ((2 * N - k).choose N : ℝ) / 2 ^ (2 * N - k) = 1 := by
  rw [← Finset.sum_range_reflect]
  rw [Finset.sum_congr rfl fun j hj => by
    rw [Nat.add_sub_cancel, choose_sub_div_two_pow_reflect (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]]
  rw [← Finset.sum_div, sum_choose_add_div_two_pow, div_self (by positivity)]

/-- **The mean of Banach's matchbox law**: `∑ₖ k uₖ = (2N + 1) C(2N, N)/4ᴺ − 1`. -/
theorem sum_mul_banach_matchbox (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (k : ℝ) * (2 * N - k).choose N / 2 ^ (2 * N - k) =
      (2 * N + 1) * N.centralBinom / 4 ^ N - 1 := by
  rw [← Finset.sum_range_reflect]
  have h : ∀ j ∈ Finset.range (N + 1), ((N + 1 - 1 - j : ℕ) : ℝ) * (2 * N - (N + 1 - 1 - j)).choose N /
      2 ^ (2 * N - (N + 1 - 1 - j)) = N * ((N + j).choose j / 2 ^ j / 2 ^ N) -
        j * (N + j).choose j / 2 ^ j / 2 ^ N := fun j hj => by
    have hj := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [Nat.add_sub_cancel, mul_div_assoc, choose_sub_div_two_pow_reflect hj, Nat.cast_sub hj]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    ← Finset.sum_div, sum_choose_add_div_two_pow, sum_mul_choose_add_div_two_pow]
  -- `(N + 1) C(2N + 1, N) = (2N + 1) C(2N, N)`
  have hc := Nat.add_one_mul_choose_eq (2 * N) N
  rw [Nat.choose_symm_half] at hc
  have hc' : ((N + 1) * (2 * N + 1).choose N : ℝ) = (2 * N + 1) * N.centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact_mod_cast (by rw [hc]; ring : (N + 1) * (2 * N + 1).choose N = (2 * N + 1) * (2 * N).choose N)
  have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
  rw [show (4 : ℝ) ^ N = 2 ^ N * 2 ^ N by rw [← mul_pow]; norm_num, ← hc']
  field_simp
  ring

/-- The partial sums of `(k − Np) C(N, k) pᵏ q^{N−k}` telescope:
`∑_{k < m} (k − Np) C(N, k) pᵏ q^{N−k} = −m C(N, m) pᵐ q^{N+1−m}` for `m ≤ N + 1`, `p + q = 1`. -/
theorem sum_range_sub_mul_choose_mul_pow {N m : ℕ} {p q : ℝ} (hpq : p + q = 1) (hm : m ≤ N + 1) :
    ∑ k ∈ Finset.range m, ((k : ℝ) - N * p) * (N.choose k * p ^ k * q ^ (N - k)) =
      -(m * N.choose m * p ^ m * q ^ (N + 1 - m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hmN : m ≤ N := by omega
    have hc := Nat.choose_succ_right_eq N m
    have hc' : (N.choose (m + 1) : ℝ) * (m + 1) = N.choose m * (N - m) := by
      rw [← Nat.cast_sub hmN]
      exact_mod_cast hc
    rw [show N + 1 - m = N - m + 1 by omega, show N + 1 - (m + 1) = N - m by omega, pow_succ,
      pow_succ]
    push_cast
    linear_combination (p ^ m * p * q ^ (N - m)) * hc' -
      (m * N.choose m * p ^ m * q ^ (N - m)) * hpq

/-- **De Moivre's mean absolute deviation of the binomial law**: for `X ~ Bin(N, p)` and `ν` with
`ν − 1 ≤ Np ≤ ν`, `E|X − Np| = 2ν C(N, ν) p^ν (1 − p)^{N+1−ν}`. -/
theorem integral_abs_sub_binomial (N : ℕ) (p : unitInterval) {ν : ℕ} (h1 : (ν : ℝ) - 1 ≤ N * p)
    (h2 : N * (p : ℝ) ≤ ν) :
    ∫ j, |(j : ℝ) - N * p| ∂(binomial N p) =
      2 * (ν * N.choose ν * (p : ℝ) ^ ν * (1 - p) ^ (N + 1 - ν)) := by
  have hνN : ν ≤ N + 1 := by
    have : (N : ℝ) * p ≤ N := mul_le_of_le_one_right (Nat.cast_nonneg N) p.2.2
    have : (ν : ℝ) ≤ N + 1 := by linarith
    exact_mod_cast this
  have hpq : (p : ℝ) + (1 - p) = 1 := by ring
  rw [integral_binomial, ← Nat.range_succ_eq_Iic, ← Finset.sum_range_add_sum_Ico _ hνN]
  have hlow : ∀ k ∈ Finset.range ν, ((N.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (N - k)) •
      |(k : ℝ) - N * p| = -(((k : ℝ) - N * p) * (N.choose k * (p : ℝ) ^ k * (1 - p) ^ (N - k))) :=
    fun k hk => by
      have : (k : ℝ) + 1 ≤ ν := by exact_mod_cast Finset.mem_range.1 hk
      rw [abs_of_nonpos (by linarith), smul_eq_mul]
      ring
  have hhigh : ∀ k ∈ Finset.Ico ν (N + 1), ((N.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (N - k)) •
      |(k : ℝ) - N * p| = ((k : ℝ) - N * p) * (N.choose k * (p : ℝ) ^ k * (1 - p) ^ (N - k)) :=
    fun k hk => by
      have : (ν : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.1 hk).1
      rw [abs_of_nonneg (by linarith), smul_eq_mul]
      ring
  rw [Finset.sum_congr rfl hlow, Finset.sum_congr rfl hhigh, Finset.sum_neg_distrib,
    Finset.sum_Ico_eq_sub _ hνN, sum_range_sub_mul_choose_mul_pow hpq hνN,
    sum_range_sub_mul_choose_mul_pow hpq le_rfl, Nat.choose_succ_self]
  push_cast
  ring

/-- The simple random walk's mean distance from the origin: `E|S₂ₙ| = 2n C(2n, n)/4ⁿ`, as
`S₂ₙ = 2X − 2n` with `X ~ Bin(2n, 1/2)`. -/
theorem integral_abs_sub_binomial_half (n : ℕ) :
    ∫ j, |2 * (j : ℝ) - 2 * n| ∂(binomial (2 * n) ⟨1 / 2, by norm_num, by norm_num⟩) =
      2 * n * (2 * n).choose n / 4 ^ n := by
  have h := integral_abs_sub_binomial (2 * n) ⟨1 / 2, by norm_num, by norm_num⟩ (ν := n)
    (by push_cast; linarith) (by push_cast; linarith)
  have e : ∀ j : ℕ, |2 * (j : ℝ) - 2 * n| = 2 * |(j : ℝ) - ((2 * n : ℕ) : ℝ) * (1 / 2 : ℝ)| :=
    fun j => by
      push_cast
      rw [← abs_two, ← abs_mul, abs_two]
      ring_nf
  simp only [e]
  rw [integral_const_mul]
  simp only at h
  rw [h, show 2 * n + 1 - n = n + 1 by omega, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num, pow_succ, one_div_pow]
  field_simp

open Equiv Finset in
/-- Of three positions `a, b, c`, the middle one `b` holds the largest value for a third of the
permutations: `#{σ | σ a < σ b, σ c < σ b} · 3 = n!`. -/
theorem card_perm_lt_lt_mul_three {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) :
    (univ.filter fun σ : Perm (Fin n) => σ a < σ b ∧ σ c < σ b).card * 3 = n ! := by
  have h := card_perm_argmax_mul ({a, b, c} : Finset (Fin n)) (fun _ => True)
    (fun _ _ _ _ _ => Iff.rfl) (by simp : b ∈ ({a, b, c} : Finset (Fin n)))
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at h
  simp only [true_and, Finset.filter_true, card_univ, Fintype.card_perm, Fintype.card_fin] at h
  rw [← h]
  congr 2
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨fun h => ⟨fun _ => h.1, fun hb => absurd rfl hb, fun _ => h.2⟩,
    fun h => ⟨h.1 hab, h.2.2 (Ne.symm hbc)⟩⟩

open Equiv Finset in
/-- **A random permutation of `n + 2` points has `n/3` peaks on average**: each interior position
`i + 1` is a peak, `σ i < σ (i + 1) > σ (i + 2)`, for a third of the permutations. -/
theorem sum_card_peaks_perm (n : ℕ) :
    (∑ σ : Perm (Fin (n + 2)), ((univ.filter fun i : Fin n =>
        σ i.castSucc.castSucc < σ i.succ.castSucc ∧ σ i.succ.succ < σ i.succ.castSucc).card : ℝ)) /
      (n + 2)! = n / 3 := by
  have h : ∑ σ : Perm (Fin (n + 2)), (univ.filter fun i : Fin n =>
      σ i.castSucc.castSucc < σ i.succ.castSucc ∧ σ i.succ.succ < σ i.succ.castSucc).card =
      ∑ i : Fin n, (univ.filter fun σ : Perm (Fin (n + 2)) =>
        σ i.castSucc.castSucc < σ i.succ.castSucc ∧ σ i.succ.succ < σ i.succ.castSucc).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h3 : (∑ σ : Perm (Fin (n + 2)), (univ.filter fun i : Fin n =>
      σ i.castSucc.castSucc < σ i.succ.castSucc ∧ σ i.succ.succ < σ i.succ.castSucc).card) * 3 =
      n * (n + 2)! := by
    rw [h, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun i _ => card_perm_lt_lt_mul_three
      (by simp only [Ne, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega)
      (by simp only [Ne, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega)
      (by simp only [Ne, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega)]
    simp
  have hf : (0 : ℝ) < (n + 2)! := by exact_mod_cast Nat.factorial_pos (n + 2)
  have h3' : ((∑ σ : Perm (Fin (n + 2)), (univ.filter fun i : Fin n =>
      σ i.castSucc.castSucc < σ i.succ.castSucc ∧ σ i.succ.succ < σ i.succ.castSucc).card : ℕ) :
        ℝ) * 3 = n * (n + 2)! := by exact_mod_cast h3
  push_cast at h3'
  rw [div_eq_iff hf.ne']
  linarith

/-- **Pascal's and Fermat's solutions of the problem of points agree**: needing `a + 1` wins
against `b + 1`, the first player wins the last round played having lost `k ≤ b` of the previous
`a + k`, with probability `∑_{k ≤ b} C(a + k, k) p^{a+1} qᵏ`, and this is `P(Bin(a + b + 1, p) ≥ a + 1)`;
both solve the next-round equations. -/
theorem sum_choose_mul_pow_eq_sum_binomial {p q : ℝ} (hpq : p + q = 1) (a b : ℕ) :
    ∑ k ∈ Finset.range (b + 1), ((a + k).choose k : ℝ) * p ^ (a + 1) * q ^ k =
      ∑ j ∈ Finset.range (a + 1 + b + 1),
        (if a + 1 ≤ j then ((a + 1 + b).choose j : ℝ) * p ^ j * q ^ (a + 1 + b - j) else 0) := by
  set W : ℕ → ℕ → ℝ := fun a b => if a = 0 then 1 else
    ∑ k ∈ Finset.range b, ((a - 1 + k).choose k : ℝ) * p ^ a * q ^ k with hW
  have h := eq_sum_binomial_of_problem_of_points (W := W) hpq (fun b _ => by simp [hW])
    (fun a ha => by simp [hW, ha.ne']) (fun a b => ?_) (a + 1) b
  · simpa [hW] using h
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [hW, ↓reduceIte, Nat.add_one_ne_zero, zero_add, Nat.sub_self, Nat.choose_self,
      Nat.cast_one, one_mul, pow_one, mul_one]
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, mul_one, pow_succ]
    ring_nf
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  simp only [hW, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun k => ((a + k).choose k : ℝ) *
    p ^ (a + 1) * q ^ k), mul_add, Finset.mul_sum, Finset.mul_sum]
  have key : ∀ k : ℕ, ((a + 1 + (k + 1)).choose (k + 1) : ℝ) * p ^ (a + 1 + 1) * q ^ (k + 1) =
      p * (((a + (k + 1)).choose (k + 1) : ℝ) * p ^ (a + 1) * q ^ (k + 1)) +
        q * (((a + 1 + k).choose k : ℝ) * p ^ (a + 1 + 1) * q ^ k) := fun k => by
    rw [show a + 1 + (k + 1) = (a + 1 + k) + 1 by ring, Nat.choose_succ_succ,
      show a + 1 + k = a + (k + 1) by ring]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun k _ => key k, Finset.sum_add_distrib]
  simp only [Nat.choose_zero_right, Nat.cast_one, add_zero, pow_zero]
  ring

/-- The lead of the first candidate after the first `k` of the votes `f : Fin n → Bool` (`true` a
vote for the first, `false` for the second). -/
def ballotLead {n : ℕ} (f : Fin n → Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin n, if (i : ℕ) < k then (if f i then 1 else -1) else 0

/-- Adding a last vote leaves the earlier leads unchanged. -/
theorem ballotLead_snoc_of_le {n : ℕ} (g : Fin n → Bool) (x : Bool) {k : ℕ} (hk : k ≤ n) :
    ballotLead (Fin.snoc g x : Fin (n + 1) → Bool) k = ballotLead g k := by
  simp only [ballotLead]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last, show ¬n < k from by omega,
    ↓reduceIte, add_zero]

/-- The final lead after a last vote `x`. -/
theorem ballotLead_snoc_succ {n : ℕ} (g : Fin n → Bool) (x : Bool) :
    ballotLead (Fin.snoc g x : Fin (n + 1) → Bool) (n + 1) =
      ballotLead g n + if x then 1 else -1 := by
  simp only [ballotLead]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last, Fin.snoc_last]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [show (i : ℕ) < n + 1 from by omega, i.isLt, ↓reduceIte]
  · simp only [show n < n + 1 from by omega, ↓reduceIte]

open Finset in
/-- The final lead is `2a − n` for `a` votes for the first candidate. -/
theorem ballotLead_self {n : ℕ} (g : Fin n → Bool) :
    ballotLead g n = 2 * (#{i | g i = true} : ℕ) - n := by
  have e : ∀ i : Fin n, (if (i : ℕ) < n then (if g i then (1 : ℤ) else -1) else 0) =
      2 * (if g i = true then 1 else 0) - 1 := fun i => by
    cases g i <;> simp [i.isLt]
  simp only [ballotLead, e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

open Finset in
/-- The votes for the first candidate, with a last vote `x`. -/
theorem card_filter_snoc_eq_true {n : ℕ} (g : Fin n → Bool) (x : Bool) :
    #{i | (Fin.snoc g x : Fin (n + 1) → Bool) i = true} =
      #{i | g i = true} + if x = true then 1 else 0 := by
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- The first candidate leads throughout the count of `f`: after each of the first `k + 1` votes. -/
def BallotLeads {n : ℕ} (f : Fin n → Bool) : Prop :=
  ∀ k : Fin n, 0 < ballotLead f (k + 1)

instance {n : ℕ} (f : Fin n → Bool) : Decidable (BallotLeads f) := by
  unfold BallotLeads; infer_instance

/-- Leading throughout, with a last vote `x`: leading throughout the earlier count, and at the
end. -/
theorem ballotLeads_snoc_iff {n : ℕ} (g : Fin n → Bool) (x : Bool) :
    BallotLeads (Fin.snoc g x : Fin (n + 1) → Bool) ↔
      BallotLeads g ∧ 0 < ballotLead g n + if x then 1 else -1 := by
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_⟩
    · rw [← ballotLead_snoc_of_le g x (by omega : (k : ℕ) + 1 ≤ n)]
      exact h k.castSucc
    · rw [← ballotLead_snoc_succ]
      exact h (Fin.last n)
  · rintro ⟨hg, hlast⟩ k
    rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
    · rw [Fin.val_castSucc, ballotLead_snoc_of_le g x (by omega : (j : ℕ) + 1 ≤ n)]
      exact hg j
    · rw [Fin.val_last, ballotLead_snoc_succ]
      exact hlast

open Finset in
/-- **The ballot recursion**, by the last vote: the counts with the first candidate leading
throughout and `a` of the `n + 1` votes satisfy `N_{n+1}(a) = N_n(a − 1) + N_n(a)` when
`n + 1 < 2a`, and vanish otherwise. -/
theorem card_ballotLeads_succ (n a : ℕ) :
    #{f : Fin (n + 1) → Bool | #{i | f i = true} = a ∧ BallotLeads f} =
      if n + 1 < 2 * a then
        (if 0 < a then #{g : Fin n → Bool | #{i | g i = true} = a - 1 ∧ BallotLeads g} else 0) +
          #{g : Fin n → Bool | #{i | g i = true} = a ∧ BallotLeads g}
      else 0 := by
  have hs : ∀ (x : Bool) (g : Fin n → Bool), (Fin.snocEquiv fun _ => Bool) (x, g) = Fin.snoc g x :=
    fun x g => funext fun i => rfl
  rw [Finset.card_filter, ← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [hs, card_filter_snoc_eq_true, ballotLeads_snoc_iff, ballotLead_self, ↓reduceIte,
    Bool.false_eq_true, add_zero]
  -- the conditions on the earlier votes
  have h1 : ∀ g : Fin n → Bool, (#{i | g i = true} + 1 = a ∧ BallotLeads g ∧
      0 < 2 * ((#{i | g i = true} : ℕ) : ℤ) - n + 1) ↔
        (#{i | g i = true} = a - 1 ∧ BallotLeads g) ∧ (n + 1 < 2 * a ∧ 0 < a) := fun g => by
    constructor
    · rintro ⟨h, hl, hp⟩
      exact ⟨⟨by omega, hl⟩, by omega, by omega⟩
    · rintro ⟨⟨h, hl⟩, hn, ha⟩
      exact ⟨by omega, hl, by omega⟩
  have h2 : ∀ g : Fin n → Bool, (#{i | g i = true} = a ∧ BallotLeads g ∧
      0 < 2 * ((#{i | g i = true} : ℕ) : ℤ) - n + -1) ↔
        (#{i | g i = true} = a ∧ BallotLeads g) ∧ n + 1 < 2 * a := fun g => by
    constructor
    · rintro ⟨h, hl, hp⟩
      exact ⟨⟨h, hl⟩, by omega⟩
    · rintro ⟨⟨h, hl⟩, hn⟩
      exact ⟨h, hl, by omega⟩
  simp only [h1, h2]
  have hsplit : ∀ (R : (Fin n → Bool) → Prop) [DecidablePred R] (Q : Prop) [Decidable Q],
      (∑ g : Fin n → Bool, if R g ∧ Q then 1 else 0) = if Q then #{g | R g} else 0 := by
    intro R _ Q _
    by_cases hQ : Q
    · simp only [hQ, and_true, ↓reduceIte, Finset.card_filter]
    · simp only [hQ, and_false, ↓reduceIte, Finset.sum_const_zero]
  rw [hsplit, hsplit]
  by_cases hn : n + 1 < 2 * a
  · by_cases ha : 0 < a
    · simp only [hn, ha, and_self, ↓reduceIte]
    · simp only [hn, ha, and_false, ↓reduceIte]
  · simp only [hn, false_and, ↓reduceIte, add_zero]

open Finset in
/-- **Bertrand's ballot theorem**, as a count: of the orders of `n ≥ 1` votes with `a` for the first
candidate, `max(2a − n, 0)/n · C(n, a)` keep the first candidate strictly ahead throughout the
count. -/
theorem card_ballotLeads_mul (n a : ℕ) (hn : 0 < n) :
    (#{f : Fin n → Bool | #{i | f i = true} = a ∧ BallotLeads f} : ℤ) * n =
      max (2 * a - n : ℤ) 0 * n.choose a := by
  have h0 : ∀ a, #{f : Fin 0 → Bool | #{i | f i = true} = a ∧ BallotLeads f} =
      if a = 0 then 1 else 0 := fun a => by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [BallotLeads]
    · simp [ha.ne', ha.ne, BallotLeads]
  induction n, hn using Nat.le_induction generalizing a with
  | base =>
    rw [card_ballotLeads_succ, h0, h0]
    rcases Nat.lt_or_ge a 2 with ha | ha
    · interval_cases a <;> simp
    · have : a - 1 ≠ 0 := by omega
      have : a ≠ 0 := by omega
      simp [*, Nat.choose_eq_zero_of_lt (by omega : 1 < a)]
  | succ n hn ih =>
    rw [card_ballotLeads_succ]
    by_cases h : n + 1 < 2 * a
    · have ha : 0 < a := by omega
      simp only [h, ha, ↓reduceIte]
      have ih1 := ih (a - 1)
      have ih2 := ih a
      rw [max_eq_left (by push_cast [Nat.cast_sub ha]; omega)] at ih1
      rw [max_eq_left (by omega)] at ih2
      rw [max_eq_left (by push_cast; omega)]
      have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      apply mul_left_cancel₀ hn0
      rcases Nat.lt_or_ge (n + 1) a with hbig | hle
      · -- all the binomial coefficients vanish
        rw [Nat.choose_eq_zero_of_lt (by omega : n < a - 1)] at ih1
        rw [Nat.choose_eq_zero_of_lt (by omega : n < a)] at ih2
        rw [Nat.choose_eq_zero_of_lt hbig]
        push_cast at ih1 ih2 ⊢
        have e1 := mul_right_cancel₀ hn0 (ih1.trans (by ring : _ = (0 : ℤ) * n))
        have e2 := mul_right_cancel₀ hn0 (ih2.trans (by ring : _ = (0 : ℤ) * n))
        rw [e1, e2]
        ring
      · have E1 := Nat.add_one_mul_choose_eq n (a - 1)
        rw [Nat.sub_add_cancel ha] at E1
        have E2 := Nat.choose_mul_succ_eq n a
        have E1' : ((n : ℤ) + 1) * (n.choose (a - 1) : ℕ) = ((n + 1).choose a : ℕ) * a := by
          exact_mod_cast E1
        have E2' : ((n.choose a : ℕ) : ℤ) * (n + 1) = ((n + 1).choose a : ℕ) * (n + 1 - a) := by
          have : (((n + 1 - a : ℕ)) : ℤ) = (n : ℤ) + 1 - a := by push_cast [Nat.cast_sub hle]; ring
          rw [← this]
          exact_mod_cast E2
        push_cast [Nat.cast_sub ha] at ih1 ih2 ⊢
        linear_combination ((n : ℤ) + 1) * ih1 + ((n : ℤ) + 1) * ih2 +
          (2 * (a : ℤ) - 2 - n) * E1' + (2 * (a : ℤ) - n) * E2'
    · simp only [h, ↓reduceIte, Nat.cast_zero, zero_mul]
      rw [max_eq_right (by push_cast; omega), zero_mul]

open Finset in
/-- **Bertrand's ballot theorem**: when the first candidate receives `a` votes and the second
`b < a`, counted in a random order, the first is strictly ahead throughout the count with
probability `(a − b)/(a + b)`. -/
theorem card_ballotLeads_div {a b : ℕ} (hab : b < a) :
    (#{f : Fin (a + b) → Bool | #{i | f i = true} = a ∧ BallotLeads f} : ℝ) /
      (a + b).choose a = (a - b) / (a + b) := by
  have h := card_ballotLeads_mul (a + b) a (by omega)
  rw [max_eq_left (by push_cast; omega)] at h
  have hc : ((a + b).choose a : ℝ) ≠ 0 := by
    have := Nat.choose_pos (by omega : a ≤ a + b)
    positivity
  have hn : (a : ℝ) + b ≠ 0 := by
    have : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    positivity
  have h' : (#{f : Fin (a + b) → Bool | #{i | f i = true} = a ∧ BallotLeads f} : ℝ) * (a + b) =
      (a - b) * (a + b).choose a := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at this
    linarith
  rw [div_eq_div_iff hc hn]
  linarith

/-- The lead moves by one vote at a time: `lead(k + 1) = lead(k) ± 1` for `k < n`. -/
theorem ballotLead_succ {n : ℕ} (f : Fin n → Bool) (k : Fin n) :
    ballotLead f (k + 1) = ballotLead f k + if f k then 1 else -1 := by
  simp only [ballotLead]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  simp only [lt_add_iff_pos_right, Nat.lt_irrefl, ↓reduceIte, zero_lt_one, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : (i : ℕ) ≠ k := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
  by_cases h : (i : ℕ) < k
  · simp only [h, show (i : ℕ) < k + 1 by omega, ↓reduceIte]
  · simp only [h, show ¬(i : ℕ) < k + 1 by omega, ↓reduceIte]

/-- Negating the votes negates the lead. -/
theorem ballotLead_not {n : ℕ} (f : Fin n → Bool) (k : ℕ) :
    ballotLead (fun i => !f i) k = -ballotLead f k := by
  simp only [ballotLead, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hik : (i : ℕ) < k <;> rcases Bool.eq_false_or_eq_true (f i) with h | h <;> simp [hik, h]

/-- A count that never ties keeps one leader: if the lead never vanishes, it is positive
throughout or negative throughout. -/
theorem ballotLeads_or_of_ne_zero {n : ℕ} (f : Fin n → Bool)
    (h : ∀ k : Fin n, ballotLead f (k + 1) ≠ 0) :
    BallotLeads f ∨ BallotLeads (fun i => !f i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl fun k => k.elim0
  have h0 : ballotLead f 0 = 0 := by simp [ballotLead]
  have h1 := ballotLead_succ f ⟨0, hn⟩
  simp only [zero_add, h0] at h1
  -- the sign of the first lead persists, the lead moving by `±1` without vanishing
  have hsign : ∀ m (hm : m < n), 0 < ballotLead f 1 * ballotLead f (m + 1) := by
    intro m hm
    induction m with
    | zero =>
      have := h ⟨0, hn⟩
      simp only [zero_add] at this ⊢
      exact mul_self_pos.2 this
    | succ m ih =>
      have ih := ih (by omega)
      have hstep := ballotLead_succ f ⟨m + 1, hm⟩
      have hne := h ⟨m + 1, hm⟩
      have hne' : ballotLead f 1 * ballotLead f (m + 1 + 1) ≠ 0 :=
        mul_ne_zero (by rw [h1]; split_ifs <;> norm_num) hne
      have hge : 0 ≤ ballotLead f 1 * ballotLead f (m + 1 + 1) := by
        rw [hstep, h1]
        rw [h1] at ih
        split_ifs at ih ⊢ <;> nlinarith
      exact lt_of_le_of_ne hge (Ne.symm hne')
  rcases Bool.eq_false_or_eq_true (f ⟨0, hn⟩) with ht | hf
  · left
    intro k
    have := hsign k k.isLt
    simp only [h1, ht, ↓reduceIte, one_mul] at this
    exact this
  · right
    intro k
    have := hsign k k.isLt
    simp only [h1, hf, Bool.false_eq_true, ↓reduceIte] at this
    show 0 < ballotLead (fun i => !f i) (k + 1)
    rw [ballotLead_not]
    linarith

/-- `∑_{k < m} 2(k − n) C(2n, k) = −m C(2n, m)` for `m ≤ 2n + 1`, the terms telescoping. -/
theorem sum_range_two_mul_sub_mul_choose {n m : ℕ} (hm : m ≤ 2 * n + 1) :
    ∑ k ∈ Finset.range m, 2 * ((k : ℤ) - n) * (2 * n).choose k = -(m * (2 * n).choose m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hc := Nat.choose_succ_right_eq (2 * n) m
    have hsub : ((2 * n - m : ℕ) : ℤ) = 2 * n - m := by
      push_cast [Nat.cast_sub (by omega : m ≤ 2 * n)]
      ring
    have hc' : ((2 * n).choose (m + 1) : ℤ) * (m + 1) = (2 * n).choose m * (2 * n - m) := by
      rw [← hsub]
      exact_mod_cast hc
    push_cast
    linear_combination hc'

open Finset in
/-- **The positive paths**: of the `4ⁿ` paths of `2n ≥ 2` fair steps, `C(2n, n)/2` stay strictly
positive, summing the ballot counts `max(2a − 2n, 0)/(2n) · C(2n, a)`. -/
theorem two_mul_card_ballotLeads {n : ℕ} (hn : 0 < n) :
    2 * #{f : Fin (2 * n) → Bool | BallotLeads f} = (2 * n).choose n := by
  -- by the number `a` of up-steps
  have hfib : #{f : Fin (2 * n) → Bool | BallotLeads f} = ∑ a ∈ Finset.range (2 * n + 1),
      #{f : Fin (2 * n) → Bool | #{i | f i = true} = a ∧ BallotLeads f} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin (2 * n) → Bool => #{i | f i = true})
      (t := Finset.range (2 * n + 1)) fun f _ => Finset.mem_range.2 (Nat.lt_succ_of_le
        ((Finset.card_le_univ _).trans (Fintype.card_fin _).le))]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hsum : (∑ a ∈ Finset.range (2 * n + 1), max (2 * (a : ℤ) - (2 * n : ℕ)) 0 *
      (2 * n).choose a) = n * (2 * n).choose n := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : n + 1 ≤ 2 * n + 1)]
    rw [Finset.sum_eq_zero (s := Finset.range (n + 1)) fun a ha => by
      rw [max_eq_right (by have := Finset.mem_range.1 ha; push_cast; omega), zero_mul], zero_add]
    rw [Finset.sum_congr rfl fun a ha => by
      rw [max_eq_left (by have := (Finset.mem_Ico.1 ha).1; push_cast; omega)]]
    have h1 := sum_range_two_mul_sub_mul_choose (n := n) (m := 2 * n + 1) le_rfl
    have h2 := sum_range_two_mul_sub_mul_choose (n := n) (m := n + 1) (by omega)
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : n + 1 ≤ 2 * n + 1), h2,
      Nat.choose_eq_zero_of_lt (by omega : 2 * n < 2 * n + 1)] at h1
    have hc := Nat.choose_succ_right_eq (2 * n) n
    rw [show 2 * n - n = n by omega] at hc
    have hc' : ((2 * n).choose (n + 1) : ℤ) * (n + 1) = (2 * n).choose n * n := by exact_mod_cast hc
    push_cast at h1 ⊢
    have e : ∀ a : ℕ, (2 * (a : ℤ) - 2 * n) * (2 * n).choose a =
        2 * ((a : ℤ) - n) * (2 * n).choose a := fun a => by ring
    simp only [e]
    linear_combination h1 + hc'
  have hcount : (#{f : Fin (2 * n) → Bool | BallotLeads f} : ℤ) * (2 * n : ℕ) =
      n * (2 * n).choose n := by
    rw [hfib, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun a _ => card_ballotLeads_mul (2 * n) a (by omega)]
    exact hsum
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have : ((2 * #{f : Fin (2 * n) → Bool | BallotLeads f} : ℕ) : ℤ) = (2 * n).choose n := by
    apply mul_left_cancel₀ hn'
    push_cast at hcount ⊢
    linear_combination hcount
  exact_mod_cast this

open Finset in
/-- **No return to the origin**: of the `4ⁿ` paths of `2n ≥ 2` fair steps, `C(2n, n)` never return
to `0`, so the walk avoids `0` up to time `2n` with probability `C(2n, n)/4ⁿ`, the probability of
being at `0` at time `2n`; the paths that never return stay positive or stay negative. -/
theorem card_ballotLead_ne_zero {n : ℕ} (hn : 0 < n) :
    #{f : Fin (2 * n) → Bool | ∀ k : Fin (2 * n), ballotLead f (k + 1) ≠ 0} =
      (2 * n).choose n := by
  have hpos : 0 < 2 * n := by omega
  set A := (univ : Finset (Fin (2 * n) → Bool)).filter fun f => BallotLeads f
  set B := (univ : Finset (Fin (2 * n) → Bool)).filter fun f => BallotLeads fun i => !f i
  have hU : (univ.filter fun f : Fin (2 * n) → Bool => ∀ k : Fin (2 * n), ballotLead f (k + 1) ≠ 0) =
      A ∪ B := by
    ext f
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · exact ballotLeads_or_of_ne_zero f
    · rintro (h | h) k
      · exact (h k).ne'
      · have := h k
        rw [ballotLead_not] at this
        linarith
  have hD : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro f hA hB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    have h1 := hA ⟨0, hpos⟩
    have h2 := hB ⟨0, hpos⟩
    rw [ballotLead_not] at h2
    linarith
  have hAB : #B = #A := by
    refine Finset.card_bij (fun f _ => fun i => !f i) (fun f hf => ?_) (fun f _ g _ h => ?_)
      (fun g hg => ⟨fun i => !g i, ?_, by funext i; simp⟩)
    · simpa [A, B] using hf
    · funext i
      have := congrFun h i
      simpa using this
    · simpa [A, B] using hg
  rw [hU, Finset.card_union_of_disjoint hD, hAB, ← two_mul]
  exact two_mul_card_ballotLeads hn

/-- The lead of two counts in succession: up to the first `m` votes it is the lead of the first,
and after it the final lead of the first plus the lead of the second. -/
theorem ballotLead_append {m l : ℕ} (g : Fin m → Bool) (h : Fin l → Bool) (j : ℕ) :
    ballotLead (Fin.append g h) j =
      ballotLead g (min j m) + ballotLead h (j - m) := by
  simp only [ballotLead]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have := i.isLt
    by_cases hij : (i : ℕ) < j
    · simp only [hij, show (i : ℕ) < min j m by omega, ↓reduceIte]
    · simp only [hij, show ¬(i : ℕ) < min j m by omega, ↓reduceIte]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : m + (i : ℕ) < j
    · simp only [hij, show (i : ℕ) < j - m by omega, ↓reduceIte]
    · simp only [hij, show ¬(i : ℕ) < j - m by omega, ↓reduceIte]

open Finset in
/-- **The discrete arcsine law**: of the `4^{k+m}` paths of `2k + 2m` fair steps, those whose last
visit to `0` is at time `2k` number `C(2k, k) C(2m, m)`: a path back at `0` at time `2k`, followed
by a path of `2m` steps that never returns. So the last visit is at `2k` with probability
`u₂ₖ u₂ₘ`, `u₂ⱼ = C(2j, j)/4ʲ`. -/
theorem card_ballotLead_last_zero (k m : ℕ) :
    #{f : Fin (2 * k + 2 * m) → Bool | ballotLead f (2 * k) = 0 ∧
      ∀ j : Fin (2 * m), ballotLead f (2 * k + (j + 1)) ≠ 0} =
        (2 * k).choose k * (2 * m).choose m := by
  -- split the path at time `2k`
  have hiff : ∀ (g : Fin (2 * k) → Bool) (h : Fin (2 * m) → Bool),
      (ballotLead (Fin.append g h) (2 * k) = 0 ∧
        ∀ j : Fin (2 * m), ballotLead (Fin.append g h) (2 * k + (j + 1)) ≠ 0) ↔
        (#{i | g i = true} = k ∧ ∀ j : Fin (2 * m), ballotLead h (j + 1) ≠ 0) := fun g h => by
    have h0 : ballotLead h 0 = 0 := by simp [ballotLead]
    simp only [ballotLead_append, min_self, Nat.sub_self, h0, add_zero,
      show ∀ j : Fin (2 * m), min (2 * k + (j + 1)) (2 * k) = 2 * k from fun j => by omega,
      show ∀ j : Fin (2 * m), 2 * k + (j + 1) - 2 * k = j + 1 from fun j => by omega,
      ballotLead_self]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by omega, fun j => ?_⟩
      have := h2 j
      rwa [show (2 : ℤ) * (#{i | g i = true} : ℕ) - (2 * k : ℕ) = 0 by omega, zero_add] at this
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [h1]; push_cast; ring, fun j => ?_⟩
      rw [h1]
      push_cast
      simpa using h2 j
  rw [Finset.card_filter, ← (Fin.appendEquiv (2 * k) (2 * m)).sum_comp, Fintype.sum_prod_type]
  have hs : ∀ (g : Fin (2 * k) → Bool) (h : Fin (2 * m) → Bool),
      Fin.appendEquiv (α := Bool) (2 * k) (2 * m) (g, h) = Fin.append g h := fun _ _ => rfl
  simp only [hs, hiff]
  have hinner : ∀ g : Fin (2 * k) → Bool, (∑ h : Fin (2 * m) → Bool,
      if #{i | g i = true} = k ∧ ∀ j : Fin (2 * m), ballotLead h (j + 1) ≠ 0 then 1 else 0) =
        if #{i | g i = true} = k then
          #{h : Fin (2 * m) → Bool | ∀ j : Fin (2 * m), ballotLead h (j + 1) ≠ 0} else 0 :=
    fun g => by
      by_cases hg : #{i | g i = true} = k
      · simp only [hg, true_and, ↓reduceIte, Finset.card_filter]
      · simp only [hg, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp only [hinner]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_filter_card_eq_true]
  congr 1
  -- the paths of `2m` steps that never return
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact card_ballotLead_ne_zero hm

open Finset in
/-- The discrete arcsine law as probabilities: the last visit to `0` of a walk of `2k + 2m` fair
steps is at time `2k` with probability `u₂ₖ u₂ₘ`, `u₂ⱼ = C(2j, j)/4ʲ`. -/
theorem card_ballotLead_last_zero_div (k m : ℕ) :
    (#{f : Fin (2 * k + 2 * m) → Bool | ballotLead f (2 * k) = 0 ∧
      ∀ j : Fin (2 * m), ballotLead f (2 * k + (j + 1)) ≠ 0} : ℝ) / 4 ^ (k + m) =
        (2 * k).choose k / 4 ^ k * ((2 * m).choose m / 4 ^ m) := by
  rw [card_ballotLead_last_zero, pow_add]
  push_cast
  field_simp

/-- A first vote `x`: `lead(cons x f, k + 1) = ±1 + lead(f, k)`. -/
theorem ballotLead_cons {n : ℕ} (x : Bool) (f : Fin n → Bool) (k : ℕ) :
    ballotLead (Fin.cons x f : Fin (n + 1) → Bool) (k + 1) =
      (if x then 1 else -1) + ballotLead f k := by
  simp only [ballotLead]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ,
    ↓reduceIte, add_lt_add_iff_right]

open Finset in
/-- **The weak ballot theorem**: with `a` votes for the first candidate and `b ≤ a` for the second,
counted in a random order, the first is never behind with probability `(a − b + 1)/(a + 1)`: a vote
for the first candidate put in front makes the lead strictly positive throughout. -/
theorem card_ballotLead_nonneg_mul {a b : ℕ} (hab : b ≤ a) :
    (#{f : Fin (a + b) → Bool | #{i | f i = true} = a ∧
      ∀ k : Fin (a + b), 0 ≤ ballotLead f (k + 1)} : ℤ) * (a + 1) =
        (a - b + 1) * (a + b).choose a := by
  have hstrict := card_ballotLeads_mul (a + b + 1) (a + 1) (by omega)
  rw [max_eq_left (by push_cast; omega)] at hstrict
  -- the never-behind orders, with a first vote for the first candidate in front
  have hbij : #{f : Fin (a + b) → Bool | #{i | f i = true} = a ∧
      ∀ k : Fin (a + b), 0 ≤ ballotLead f (k + 1)} =
        #{g : Fin (a + b + 1) → Bool | #{i | g i = true} = a + 1 ∧ BallotLeads g} := by
    refine Finset.card_bij (fun f _ => Fin.cons true f) (fun f hf => ?_)
      (fun f _ g _ h => Fin.cons_right_injective _ h) (fun g hg => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      refine ⟨?_, fun k => ?_⟩
      · rw [Fin.card_filter_univ_succ']
        simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceIte, hf.1]
        ring
      · rw [ballotLead_cons]
        simp only [↓reduceIte]
        rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
        · rw [hk]
          simp [ballotLead]
        · have := hf.2 ⟨k - 1, by omega⟩
          simp only [Nat.sub_add_cancel hk] at this
          linarith
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      have h0 : g 0 = true := by
        have := hg.2 0
        rw [show ((0 : Fin (a + b + 1)) : ℕ) + 1 = 0 + 1 from rfl, show g = Fin.cons (g 0)
          (Fin.tail g) from (Fin.cons_self_tail g).symm, ballotLead_cons] at this
        cases h : g 0
        · simp [h, ballotLead] at this
        · rfl
      refine ⟨Fin.tail g, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hg' := hg
        rw [← Fin.cons_self_tail g, h0] at hg'
        refine ⟨?_, fun k => ?_⟩
        · have := hg'.1
          rw [Fin.card_filter_univ_succ'] at this
          simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceIte] at this
          omega
        · have := hg'.2 k.succ
          rw [Fin.val_succ, ballotLead_cons] at this
          simp only [↓reduceIte] at this
          have hint : (0 : ℤ) < 1 + ballotLead (Fin.tail g) (k + 1) := this
          linarith
      · rw [← h0, Fin.cons_self_tail]
  have hc := Nat.add_one_mul_choose_eq (a + b) a
  have hc' : ((a + b : ℕ) + 1 : ℤ) * (a + b).choose a = (a + b + 1).choose (a + 1) * (a + 1) := by
    exact_mod_cast hc
  rw [hbij]
  have hn : ((a + b : ℕ) : ℤ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  push_cast at hstrict hc' ⊢
  linear_combination (a + 1 : ℤ) * hstrict - ((a : ℤ) - b + 1) * hc'

/-- The lead after `k + 1` votes differs from that after `k` by one, `k < n`. -/
theorem ballotLead_succ_le {n : ℕ} (f : Fin n → Bool) {k : ℕ} (hk : k < n) :
    ballotLead f (k + 1) ≤ ballotLead f k + 1 ∧ ballotLead f k - 1 ≤ ballotLead f (k + 1) := by
  have := ballotLead_succ f ⟨k, hk⟩
  simp only at this
  rw [this]
  split_ifs <;> constructor <;> linarith

/-- **The first passage at a level** `a ≥ 1`: if the lead reaches `a` by time `n`, it first does
so at a time `τ ≤ n` where it equals `a`, the lead moving by one vote at a time. -/
theorem exists_first_ballotLead_eq {n : ℕ} (f : Fin n → Bool) {a : ℕ} (ha : 0 < a)
    (h : ∃ k, k ≤ n ∧ (a : ℤ) ≤ ballotLead f k) :
    Nat.find h ≤ n ∧ ballotLead f (Nat.find h) = a ∧
      ∀ k < Nat.find h, ballotLead f k < a := by
  have hspec := Nat.find_spec h
  have hmin : ∀ k < Nat.find h, ballotLead f k < a := fun k hk => by
    have := Nat.find_min h hk
    push Not at this
    exact this (by omega)
  refine ⟨hspec.1, le_antisymm ?_ hspec.2, hmin⟩
  -- the time is positive, and one vote earlier the lead was below `a`
  have h0 : ballotLead f 0 = 0 := by simp [ballotLead]
  have hpos : 0 < Nat.find h := by
    by_contra h'
    push Not at h'
    have := hspec.2
    rw [show Nat.find h = 0 by omega, h0] at this
    have : (0 : ℤ) < a := by exact_mod_cast ha
    linarith
  have hprev := hmin (Nat.find h - 1) (by omega)
  have hstep := (ballotLead_succ_le f (k := Nat.find h - 1) (by omega)).1
  rw [Nat.sub_add_cancel hpos] at hstep
  linarith

/-- The votes `f` with every vote from the `τ`-th on reversed. -/
def reflectAfter {n : ℕ} (f : Fin n → Bool) (τ : ℕ) : Fin n → Bool :=
  fun i => if (i : ℕ) < τ then f i else !f i

/-- Reversing the votes from the `τ`-th on leaves the leads up to `τ`. -/
theorem ballotLead_reflectAfter_of_le {n : ℕ} (f : Fin n → Bool) {τ k : ℕ} (hk : k ≤ τ) :
    ballotLead (reflectAfter f τ) k = ballotLead f k := by
  simp only [ballotLead, reflectAfter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) < k
  · simp only [hi, show (i : ℕ) < τ by omega, ↓reduceIte]
  · simp only [hi, ↓reduceIte]

/-- **The reflection**: after `τ` the lead of the reversed votes is the mirror image of the lead in
its value at `τ`, `2 lead(τ) − lead(k)`. -/
theorem ballotLead_reflectAfter {n : ℕ} (f : Fin n → Bool) {τ k : ℕ} (hτk : τ ≤ k)
    (hkn : k ≤ n) :
    ballotLead (reflectAfter f τ) k = 2 * ballotLead f τ - ballotLead f k := by
  induction k, hτk using Nat.le_induction with
  | base =>
    rw [ballotLead_reflectAfter_of_le f le_rfl]
    ring
  | succ k hk ih =>
    have ih := ih (by omega)
    have hg := ballotLead_succ (reflectAfter f τ) ⟨k, by omega⟩
    have hf := ballotLead_succ f ⟨k, by omega⟩
    simp only [reflectAfter, show ¬k < τ by omega, ↓reduceIte] at hg hf
    rw [hg, hf, ih]
    cases f ⟨k, by omega⟩ <;> simp <;> ring

/-- Reversing twice restores the votes. -/
theorem reflectAfter_reflectAfter {n : ℕ} (f : Fin n → Bool) (τ : ℕ) :
    reflectAfter (reflectAfter f τ) τ = f := by
  funext i
  simp only [reflectAfter]
  split_ifs <;> simp

open Finset in
/-- **The reflection principle**: for a level `a ≥ 1`, the paths of `n` fair steps whose maximum
reaches `a` number those ending at `≥ a` plus those ending at `> a`, so
`P(max_{k ≤ n} S_k ≥ a) = P(S_n ≥ a) + P(S_n > a)`: reversing the steps after the first passage
at `a` exchanges the paths ending below `a` with those ending above. -/
theorem card_exists_ballotLead_ge {n a : ℕ} (ha : 0 < a) :
    #{f : Fin n → Bool | ∃ k, k ≤ n ∧ (a : ℤ) ≤ ballotLead f k} =
      #{f : Fin n → Bool | (a : ℤ) ≤ ballotLead f n} +
        #{f : Fin n → Bool | (a : ℤ) < ballotLead f n} := by
  -- the first passage time and the reflected path
  set H : (Fin n → Bool) → Prop := fun f => ∃ k, k ≤ n ∧ (a : ℤ) ≤ ballotLead f k with hH
  let τ : (Fin n → Bool) → ℕ := fun f => if h : H f then Nat.find h else n
  let R : (Fin n → Bool) → Fin n → Bool := fun f => reflectAfter f (τ f)
  have hτ : ∀ f (hf : H f), τ f = Nat.find hf := fun f hf => by simp only [τ, hf, ↓reduceDIte]
  have hfirst : ∀ f, H f → τ f ≤ n ∧ ballotLead f (τ f) = a ∧ ∀ k < τ f, ballotLead f k < a :=
    fun f hf => by rw [hτ f hf]; exact exists_first_ballotLead_eq f ha hf
  have hRH : ∀ f, H f → H (R f) ∧ τ (R f) = τ f := fun f hf => by
    obtain ⟨hτn, hτa, hτmin⟩ := hfirst f hf
    have hRa : ballotLead (R f) (τ f) = a := by
      simp only [R]; rw [ballotLead_reflectAfter_of_le f le_rfl, hτa]
    have hRH : H (R f) := ⟨τ f, hτn, hRa.ge⟩
    refine ⟨hRH, ?_⟩
    rw [hτ _ hRH]
    refine le_antisymm (Nat.find_min' hRH ⟨hτn, hRa.ge⟩) ?_
    by_contra hlt
    push Not at hlt
    have hspec := (Nat.find_spec hRH).2
    simp only [R] at hspec
    rw [ballotLead_reflectAfter_of_le f hlt.le] at hspec
    have := hτmin _ hlt
    linarith
  have hRR : ∀ f, H f → R (R f) = f := fun f hf => by
    simp only [R]
    rw [(hRH f hf).2]
    exact reflectAfter_reflectAfter f _
  have hRn : ∀ f, H f → ballotLead (R f) n = 2 * a - ballotLead f n := fun f hf => by
    obtain ⟨hτn, hτa, -⟩ := hfirst f hf
    simp only [R]
    rw [ballotLead_reflectAfter f hτn le_rfl, hτa]
  -- the paths reaching `a` and ending below it, against those ending above it
  have hAB : #{f : Fin n → Bool | H f ∧ ballotLead f n < a} =
      #{f : Fin n → Bool | (a : ℤ) < ballotLead f n} := by
    refine Finset.card_bij (fun f _ => R f) (fun f hf => ?_) (fun f hf g hg h => ?_)
      (fun g hg => ⟨R g, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      rw [hRn f hf.1]
      linarith [hf.2]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf hg
      rw [← hRR f hf.1, ← hRR g hg.1, h]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      have hHg : H g := ⟨n, le_rfl, hg.le⟩
      refine ⟨(hRH g hHg).1, ?_⟩
      rw [hRn g hHg]
      linarith
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      exact hRR g ⟨n, le_rfl, hg.le⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n → Bool)).filter H) (fun f => (a : ℤ) ≤ ballotLead f n)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have e1 : (univ.filter fun f : Fin n → Bool => H f ∧ (a : ℤ) ≤ ballotLead f n) =
      univ.filter fun f => (a : ℤ) ≤ ballotLead f n := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨⟨n, le_rfl, h⟩, h⟩⟩
  have e2 : (univ.filter fun f : Fin n → Bool => H f ∧ ¬(a : ℤ) ≤ ballotLead f n) =
      univ.filter fun f => H f ∧ ballotLead f n < a := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  rw [e1, e2, hAB] at hsplit
  rw [← hsplit]

/-- The votes counted in reverse order: their lead after `k ≤ n` votes is the final lead minus the
lead after the first `n − k`. -/
theorem ballotLead_comp_rev {n : ℕ} (f : Fin n → Bool) {k : ℕ} (hk : k ≤ n) :
    ballotLead (f ∘ Fin.rev) k = ballotLead f n - ballotLead f (n - k) := by
  simp only [ballotLead, Function.comp_apply]
  rw [← Fintype.sum_equiv Fin.revPerm (fun i => if ((Fin.revPerm i : Fin n) : ℕ) < k then
    (if f (Fin.revPerm (Fin.revPerm i)) then (1 : ℤ) else -1) else 0) _ (fun i => rfl)]
  simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := i.isLt
  by_cases h : n - (i + 1) < k
  · simp only [h, i.isLt, show ¬(i : ℕ) < n - k by omega, ↓reduceIte, add_zero]
  · simp only [h, i.isLt, show (i : ℕ) < n - k by omega, ↓reduceIte, zero_add]

open Finset in
/-- **The hitting time theorem**: the simple random walk first reaches a level `a ≥ 1` at time
`n ≥ 1` with probability `(a/n) P(S_n = a)`; reversed in time, a path first reaching `a` at `n`
stays strictly positive, and the ballot theorem counts those. -/
theorem card_first_passage_mul {n a : ℕ} (hn : 0 < n) (ha : 0 < a) :
    #{f : Fin n → Bool | ballotLead f n = a ∧ ∀ k < n, ballotLead f k < a} * n =
      a * #{f : Fin n → Bool | ballotLead f n = a} := by
  -- reversal in time
  have hrev : ∀ f : Fin n → Bool, (ballotLead f n = a ∧ ∀ k < n, ballotLead f k < a) ↔
      (ballotLead (f ∘ Fin.rev) n = a ∧ BallotLeads (f ∘ Fin.rev)) := fun f => by
    have h0 : ballotLead f 0 = 0 := by simp [ballotLead]
    rw [ballotLead_comp_rev f le_rfl, Nat.sub_self, h0, sub_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun k => ?_⟩
      rw [ballotLead_comp_rev f (by omega), h1]
      have := h2 (n - (k + 1)) (by omega)
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun k hk => ?_⟩
      have := h2 ⟨n - k - 1, by omega⟩
      rw [ballotLead_comp_rev f (by simp only; omega), h1,
        show n - ((n - k - 1 : ℕ) + 1) = k by omega] at this
      linarith
  have hcount : #{f : Fin n → Bool | ballotLead f n = a ∧ ∀ k < n, ballotLead f k < a} =
      #{g : Fin n → Bool | ballotLead g n = a ∧ BallotLeads g} := by
    refine Finset.card_bij (fun f _ => f ∘ Fin.rev) (fun f hf => ?_)
      (fun f _ g _ h => ?_) (fun g hg => ⟨g ∘ Fin.rev, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact (hrev f).1 hf
    · funext i
      have := congrFun h (Fin.rev i)
      simpa using this
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [hrev]
      have e : (g ∘ Fin.rev) ∘ Fin.rev = g := by funext i; simp
      rwa [e]
    · funext i
      simp
  rw [hcount]
  -- the final lead fixes the number of up-steps
  rcases Nat.even_or_odd (n + a) with ⟨c, hc⟩ | hodd
  · have hiff : ∀ g : Fin n → Bool, ballotLead g n = a ↔ #{i | g i = true} = c := fun g => by
      rw [ballotLead_self]
      omega
    simp only [hiff]
    rw [card_filter_card_eq_true]
    have h := card_ballotLeads_mul n c hn
    rw [max_eq_left (by omega)] at h
    have : ((#{g : Fin n → Bool | #{i | g i = true} = c ∧ BallotLeads g} * n : ℕ) : ℤ) =
        ((a * n.choose c : ℕ) : ℤ) := by
      push_cast
      rw [h]
      congr 1
      omega
    exact_mod_cast this
  · have hnone : ∀ g : Fin n → Bool, ballotLead g n ≠ a := fun g h => by
      rw [ballotLead_self] at h
      obtain ⟨c, hc⟩ := hodd
      omega
    simp only [hnone, false_and, Finset.filter_false, Finset.card_empty, zero_mul, mul_zero]

open Finset in
/-- **The law of the maximum of the simple random walk**: for `r ≥ 1`,
`P(max_{k ≤ n} S_k = r) = P(S_n = r) + P(S_n = r + 1)`, the reflection principle at `r` and
`r + 1`. -/
theorem card_max_ballotLead_eq {n r : ℕ} (hr : 0 < r) :
    #{f : Fin n → Bool | (∃ k, k ≤ n ∧ (r : ℤ) ≤ ballotLead f k) ∧
      ¬∃ k, k ≤ n ∧ ((r + 1 : ℕ) : ℤ) ≤ ballotLead f k} =
        #{f : Fin n → Bool | ballotLead f n = r} +
          #{f : Fin n → Bool | ballotLead f n = r + 1} := by
  have h1 := card_exists_ballotLead_ge (n := n) hr
  have h2 := card_exists_ballotLead_ge (n := n) (a := r + 1) (by omega)
  -- splitting a filter by a second condition
  have hsplit : ∀ (P Q : (Fin n → Bool) → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ f, Q f → P f) → #{f | P f} = #{f | Q f} + #{f | P f ∧ ¬Q f} := by
    intro P Q _ _ hQP
    have := Finset.card_filter_add_card_filter_not (s := univ.filter P) Q
    rw [Finset.filter_filter, Finset.filter_filter] at this
    rw [← this]
    congr 2
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨hQP f h, h⟩⟩
  have hM := hsplit (fun f => ∃ k, k ≤ n ∧ (r : ℤ) ≤ ballotLead f k)
    (fun f => ∃ k, k ≤ n ∧ ((r + 1 : ℕ) : ℤ) ≤ ballotLead f k)
    (fun f ⟨k, hk, h⟩ => ⟨k, hk, by push_cast at h; linarith⟩)
  have hA := hsplit (fun f => (r : ℤ) ≤ ballotLead f n) (fun f => (r : ℤ) < ballotLead f n)
    (fun f h => h.le)
  have hB := hsplit (fun f => (r : ℤ) < ballotLead f n)
    (fun f => ((r + 1 : ℕ) : ℤ) < ballotLead f n) (fun f h => by push_cast at h; linarith)
  have e1 : ∀ f : Fin n → Bool, ((r : ℤ) ≤ ballotLead f n ∧ ¬(r : ℤ) < ballotLead f n) ↔
      ballotLead f n = r := fun f => by omega
  have e2 : ∀ f : Fin n → Bool, ((r : ℤ) < ballotLead f n ∧ ¬((r + 1 : ℕ) : ℤ) < ballotLead f n) ↔
      ballotLead f n = r + 1 := fun f => by push_cast; omega
  have e3 : ∀ f : Fin n → Bool, ((r + 1 : ℕ) : ℤ) ≤ ballotLead f n ↔ (r : ℤ) < ballotLead f n :=
    fun f => by push_cast; omega
  simp only [e1, e2] at hA hB
  simp only [e3] at h2
  push_cast at h1 h2 hM hA hB ⊢
  omega

open Finset in
/-- The maps `Fin m → Fin n` whose image is a given `T` are the surjections onto `T`:
`#{f | im f = T} = #{g : Fin m → Fin #T | g onto}`. -/
theorem card_image_eq (m : ℕ) {n : ℕ} (T : Finset (Fin n)) :
    #{f : Fin m → Fin n | Finset.univ.image f = T} =
      #{g : Fin m → Fin #T | Function.Surjective g} := by
  classical
  set e : T ≃ Fin #T := T.equivFin
  refine Finset.card_bij (fun f hf => fun i => e ⟨f i, ?_⟩) (fun f hf => ?_) (fun f hf g hg h => ?_)
    (fun g _ => ⟨fun i => (e.symm (g i) : Fin n), ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rw [← hf]
    exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    intro y
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1
      (hf ▸ (e.symm y).2 : ((e.symm y : Fin n)) ∈ Finset.univ.image f)
    refine ⟨i, e.symm.injective ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact Subtype.ext hi
  · funext i
    have := congrFun h i
    simpa using congrArg (fun z => (e.symm z : Fin n)) this
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm (g i)).2
    · intro hy
      obtain ⟨i, hi⟩ := ‹Function.Surjective g› (e ⟨y, hy⟩)
      exact ⟨i, by rw [hi, e.symm_apply_apply]⟩
  · funext i
    simp

open Finset in
/-- **The missing coupons**: the maps `Fin m → Fin n` missing exactly `j ≤ n` values number
`C(n, j)` times the surjections `Fin m → Fin (n − j)`: the image is the complement of a `j`-set,
reached onto. -/
theorem card_card_sdiff_image_eq (m : ℕ) {n j : ℕ} (hj : j ≤ n) :
    #{f : Fin m → Fin n | #(Finset.univ \ Finset.univ.image f) = j} =
      n.choose j * #{g : Fin m → Fin (n - j) | Function.Surjective g} := by
  classical
  -- by the image `T`, a set with `#(univ \ T) = j`
  set 𝒯 := (Finset.univ : Finset (Finset (Fin n))).filter fun T => #(Finset.univ \ T) = j
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin m → Fin n => Finset.univ.image f)
    (t := 𝒯) fun f hf => by
      rw [Finset.mem_coe, Finset.mem_filter] at hf ⊢
      exact ⟨Finset.mem_univ _, hf.2⟩]
  have hfib : ∀ T ∈ 𝒯, #{f ∈ (Finset.univ.filter fun f : Fin m → Fin n =>
      #(Finset.univ \ Finset.univ.image f) = j) | Finset.univ.image f = T} =
        #{g : Fin m → Fin (n - j) | Function.Surjective g} := fun T hT => by
    simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    have hTc : #T = n - j := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [Finset.filter_filter]
    have e : (Finset.univ.filter fun f : Fin m → Fin n =>
        #(Finset.univ \ Finset.univ.image f) = j ∧ Finset.univ.image f = T) =
          Finset.univ.filter fun f => Finset.univ.image f = T := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hT, h⟩⟩
    rw [e, card_image_eq m T, hTc]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  congr 1
  -- the sets with `j`-element complements
  rw [show n.choose j = #(Finset.powersetCard j (Finset.univ : Finset (Fin n))) by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
  refine Finset.card_bij (fun T _ => Finset.univ \ T) (fun T hT => ?_) (fun T _ T' _ h => ?_)
    (fun S hS => ⟨Finset.univ \ S, ?_, ?_⟩)
  · simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hT⟩
  · have := congrArg (Finset.univ \ ·) h
    simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using this
  · simp only [𝒯, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)]
    exact (Finset.mem_powersetCard.1 hS).2
  · exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)

open Finset in
/-- A condition on the first `m` steps holds for `2^l` times as many paths of `m + l` steps:
`#{f : Fin (m + l) → Bool | P(first m steps)} = #{g : Fin m → Bool | P g} · 2^l`. -/
theorem card_filter_append_eq (m l : ℕ) (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    #{f : Fin (m + l) → Bool | P fun i => f (Fin.castAdd l i)} =
      #{g : Fin m → Bool | P g} * 2 ^ l := by
  rw [Finset.card_filter, ← (Fin.appendEquiv (α := Bool) m l).sum_comp, Fintype.sum_prod_type]
  have hs : ∀ (g : Fin m → Bool) (h : Fin l → Bool),
      (fun i => (Fin.appendEquiv (α := Bool) m l (g, h)) (Fin.castAdd l i)) = g := fun g h => by
    funext i
    simp [Fin.appendEquiv]
  simp only [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul]
  rw [Finset.card_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> simp

/-- The lead after `j` votes has the parity of `j`. -/
theorem even_ballotLead_add {n : ℕ} (f : Fin n → Bool) {j : ℕ} (hj : j ≤ n) :
    Even (ballotLead f j + j) := by
  induction j with
  | zero => simp [ballotLead]
  | succ j ih =>
    have ih := ih (by omega)
    rw [ballotLead_succ f ⟨j, by omega⟩]
    simp only
    push_cast
    split_ifs
    · rw [show ballotLead f j + 1 + (j + 1) = ballotLead f j + j + 2 by ring]
      exact ih.add even_two
    · rw [show ballotLead f j + -1 + (j + 1) = ballotLead f j + j by ring]
      exact ih

/-- The leads of the first `j ≤ m` votes of a longer count. -/
theorem ballotLead_castAdd {m l : ℕ} (f : Fin (m + l) → Bool) {j : ℕ} (hj : j ≤ m) :
    ballotLead f j = ballotLead (fun i => f (Fin.castAdd l i)) j := by
  simp only [ballotLead]
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd]
  have h0 : (∑ i : Fin l, if m + (i : ℕ) < j then (if f (Fin.natAdd m i) = true then (1 : ℤ)
      else -1) else 0) = 0 := Finset.sum_eq_zero fun i _ => by
    simp only [show ¬m + (i : ℕ) < j by omega, ↓reduceIte]
  rw [h0, add_zero]

open Finset in
/-- **The first return to the origin**: the walk first returns to `0` at time `2n + 2` for
`C(2n + 2, n + 1)/(2n + 1)` of the `4^{n+1}` paths, so `P(τ = 2m) = u₂ₘ/(2m − 1)`: avoiding `0` up
to time `2n`, a path of `2n + 2` steps either returns at `2n + 2` or avoids `0` up to `2n + 2`. -/
theorem card_first_return_mul (n : ℕ) :
    #{f : Fin (2 * n + 2) → Bool | (∀ k : Fin (2 * n), ballotLead f (k + 1) ≠ 0) ∧
      ballotLead f (2 * n + 2) = 0} * (2 * n + 1) = (2 * n + 2).choose (n + 1) := by
  -- avoiding `0` up to `2n` depends on the first `2n` steps only
  have hNR : #{f : Fin (2 * n + 2) → Bool | ∀ k : Fin (2 * n), ballotLead f (k + 1) ≠ 0} =
      (2 * n).choose n * 4 := by
    have e : (univ.filter fun f : Fin (2 * n + 2) → Bool =>
        ∀ k : Fin (2 * n), ballotLead f (k + 1) ≠ 0) = univ.filter fun f =>
          (fun g : Fin (2 * n) → Bool => ∀ k : Fin (2 * n), ballotLead g (k + 1) ≠ 0)
            fun i => f (Fin.castAdd 2 i) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact forall_congr' fun k => by rw [ballotLead_castAdd f (by omega)]
    rw [e]
    refine (card_filter_append_eq (2 * n) 2
      (fun g : Fin (2 * n) → Bool => ∀ k : Fin (2 * n), ballotLead g (k + 1) ≠ 0)).trans ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [card_ballotLead_ne_zero hn]
      norm_num
  have hNR2 : #{f : Fin (2 * n + 2) → Bool | ∀ k : Fin (2 * n + 2), ballotLead f (k + 1) ≠ 0} =
      (2 * n + 2).choose (n + 1) := card_ballotLead_ne_zero (n := n + 1) (by omega)
  -- the paths avoiding `0` up to `2n`: returning at `2n + 2`, or avoiding it up to `2n + 2`
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin (2 * n + 2) → Bool)).filter fun f =>
      ∀ k : Fin (2 * n), ballotLead f (k + 1) ≠ 0) fun f => ballotLead f (2 * n + 2) = 0
  rw [Finset.filter_filter, Finset.filter_filter, hNR] at hsplit
  have e2 : (univ.filter fun f : Fin (2 * n + 2) → Bool =>
      (∀ k : Fin (2 * n), ballotLead f (k + 1) ≠ 0) ∧ ¬ballotLead f (2 * n + 2) = 0) =
        univ.filter fun f => ∀ k : Fin (2 * n + 2), ballotLead f (k + 1) ≠ 0 := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩ k
      rcases Nat.lt_or_ge (k : ℕ) (2 * n) with hk | hk
      · exact h1 ⟨k, hk⟩
      · rcases Nat.lt_or_ge (k : ℕ) (2 * n + 1) with hk' | hk'
        · -- an odd time
          have hodd := even_ballotLead_add f (j := k + 1) (by omega)
          intro h0
          rw [h0, zero_add, show (k : ℕ) = 2 * n by omega] at hodd
          push_cast at hodd
          exact Int.not_even_two_mul_add_one n (by simpa [add_comm, add_assoc] using hodd)
        · rw [show (k : ℕ) + 1 = 2 * n + 2 by omega]
          exact h2
    · intro h
      exact ⟨fun k => h ⟨k, by omega⟩, by
        have := h ⟨2 * n + 1, by omega⟩
        simpa using this⟩
  rw [e2, hNR2] at hsplit
  have hc := Nat.succ_mul_centralBinom_succ n
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    show 2 * (n + 1) = 2 * n + 2 by ring] at hc
  zify at hsplit hc ⊢
  nlinarith

end CliffordAnalysis
