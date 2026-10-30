/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Classical.LimitLaws
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.Binomial
public import Mathlib.Probability.StrongLaw
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.NumberTheory.Primorial

/-!
# Asymptotic laws

Further asymptotics of the classical laws, beyond the limit theorems of `Analysis/Classical/LimitLaws.lean`:
the Gaussian limit of Student's `t` law, concentration from mean-square convergence and Chebyshev's
inequality, the uniform law from random binary digits with Viète's formula, the birthday problem, and
the local limits given by Stirling's formula:

* `charFun_map_student`, `tendsto_integral_exp_neg_div_of_tendsto_dirac_one`, `tendsto_map_student` —
  **Student's `t` law tends to the Gaussian**: `T = X/√(V/ν)`, `V ~ χ²_ν`, has the characteristic
  function `∫ e^{−t²ν/(2v)} dχ²_ν(v)`, and `T → N(0, 1)` in law as `ν = 2(k + 1) → ∞`, as
  `Γ(k + 1, k + 1) → δ₁` and `e^{−c/w}` is controlled near `0` by the portmanteau theorem; and for
  every `νₖ → ∞` (`tendsto_map_student_of_tendsto`), through `abs_exp_sub_exp_le_of_nonpos`,
  `abs_exp_neg_div_sub_le`, `integral_abs_sub_one_gammaMeasure` and
  `tendsto_integral_exp_neg_div_gammaMeasure`: `|∫ e^{−c/w} dΓ(a, a) − e^{−c}| ≤ (2c + 2)/√a`, as
  `Γ(a, a)` has mean `1` and variance `1/a`.
* `tendsto_dirac_of_integral_sq_sub`, `integral_sq_sub_one_gammaMeasure`, `tendsto_gammaMeasure_self`,
  `tendsto_betaMeasure_mul` — **mean-square convergence to a constant gives convergence in law**:
  `∫ (x − m)² dμₖ → 0` implies `μₖ → δ_m` weakly; so `Γ(aₖ, aₖ) → δ₁` for real `aₖ → ∞` and
  `Beta(sₖ a, sₖ b) → δ_{a/(a+b)}` for `sₖ → ∞`.
* `sin_eq_two_pow_mul_sin_mul_prod_cos`, `tendsto_prod_cos_div_two_pow`,
  `tendsto_prod_cos_pi_div_two_pow`, `charFun_rademacher`, `charFun_uniform_Ioc`,
  `tendsto_map_sum_pi_rademacher_div_two_pow` — **random binary digits give the uniform law**:
  `∑_{i < n} εᵢ/2^{i+1}` for independent signs `εᵢ = ±1` tends in law to the uniform law on `(−1, 1)`,
  as `∏_{i < n} cos(t/2^{i+1}) → sin t/t`, which at `t = π/2` is **Viète's formula**
  `2/π = ∏_{k ≥ 0} cos(π/2^{k+2})`.
* `indepFun_comp_measurePreserving`, `volume_Ico_inter_preimage_fract_mul`,
  `volume_Ico_zero_inter_preimage_fract_mul`, `measurePreserving_fract_mul`,
  `indepFun_indicator_fract_mul`, `iterate_fract_mul`, `ae_tendsto_card_digits_div`,
  `ae_forall_tendsto_card_digits_div`, `ae_tendsto_card_binary_digits_div` — **Borel's normal number
  theorem**, simple normality in every base: almost every `x ∈ [0, 1)` has, in every base `b`,
  each digit `d < b` with frequency `1/b`; `x ↦ fract(bx)` preserves the length, the first digit is
  independent of it, so the digits are pairwise independent and uniform, and the strong law of
  large numbers applies; in base `2`, the digits `1` have frequency `1/2`.
  `fract_natCast_mul_fract`, `ae_tendsto_card_blocks_div`,
  `ae_forall_tendsto_card_blocks_div` — **normality**: almost every `x ∈ [0, 1)` is normal in every
  base, each block of `k` digits occurring with frequency `b^{−k}`, the blocks at the positions
  `kq + r` being the base-`bᵏ` digits of `fract(bʳ x)`, again uniform.
* `tendsto_sum_fourier_mul_irrational_div`, `tendsto_sum_irrational_div` — **Weyl's
  equidistribution theorem**: for irrational `α`, `(1/n) ∑_{j < n} f(jα) → ∫ f` for every continuous
  `f` on the circle `ℝ/ℤ`; Weyl's sums `(1/n) ∑_{j < n} e^{2πikjα}` tend to `0` for `k ≠ 0`, and the
  functions with the property form a closed subspace of `C(ℝ/ℤ, ℂ)`, which the trigonometric
  polynomials, dense, all lie in; `volume_singleton_addCircle`, `coe_fract_addCircle`,
  `image_coe_Ico_addCircle`, `volume_image_coe_Ico_addCircle`,
  `volume_frontier_image_coe_Ico_addCircle`, `tendsto_card_fract_mul_irrational_mem_Ico_div` — so
  the fractional parts `fract(jα)` are **equidistributed in `[0, 1)`**, a proportion `→ b − a` of
  them in `[a, b)`, the empirical measures converging weakly and arcs having null frontiers;
  `frequently_fract_mul_irrational_mem_Ico` — **Kronecker's theorem**, each interval of positive
  length containing `fract(nα)` for infinitely many `n`.
* `irrational_logb_ten`, `pow_div_ten_pow_log_eq_iff`, `tendsto_card_leading_digit_pow_div`,
  `tendsto_card_leading_digit_pow_two_div` — **Benford's law for the powers of `a`**, `a ≥ 2` prime
  to `2` or to `5`, so for `2ⁿ` and `3ⁿ`: the leading decimal digit of `aⁿ` is `d` for a proportion
  `→ log₁₀(1 + 1/d)` of the `n`, as `log₁₀ a` is irrational and the digit is `d` exactly when
  `fract(n log₁₀ a) ∈ [log₁₀ d, log₁₀(d + 1))`.
* `summable_mul_pow_of_hasSum`, `continuousOn_tsum_mul_pow`, `tsum_mul_pow_le_of_le`,
  `exists_tendsto_iterate_tsum_mul_pow`, `one_sub_tsum_mul_pow`, `lt_tsum_mul_pow_of_le_one`,
  `exists_tsum_mul_pow_eq_of_one_lt`, `tendsto_iterate_tsum_mul_pow_of_le_one`,
  `exists_tendsto_iterate_tsum_mul_pow_lt_one` — **the extinction of a Galton–Watson process**: for
  the offspring generating function `G(s) = ∑ pₖ sᵏ`, the probabilities `Gⁿ(0)` of extinction by the
  `n`-th generation increase to the smallest fixed point `q` of `G` in `[0, 1]`; `q = 1` for mean
  `m ≤ 1` and `p₁ < 1`, as then `G(s) > s` on `[0, 1)`, and `q < 1` for `m > 1`, by the intermediate
  value theorem.
* `tendsto_descFactorial_div_pow`, `tendsto_choose_mul_choose_div_choose` — **sampling without
  replacement approaches sampling with replacement**: the hypergeometric probabilities
  `C(K, k) C(N − K, n − k)/C(N, n)` tend to `C(n, k) pᵏ (1 − p)^{n−k}` for `N → ∞`, `K/N → p`.
* `exp_neg_add_sq_le_one_sub`, `tendsto_prod_one_sub_div_floor_mul_sqrt` — **the birthday problem**:
  the probability `∏_{k < m} (1 − k/n)` that `m = ⌊c√n⌋` people have distinct birthdays among `n`
  equally likely days tends to `e^{−c²/2}`; `cast_descFactorial_eq_prod`, `card_embedding_fin_div_pow`,
  `prod_one_sub_div_365_lt_half` — that product is the proportion of the `nᵐ` assignments with distinct
  birthdays, and for `365` days it falls below `½` at `m = 23`, not before.
* `card_coprime_eq_sum_moebius`, `tendsto_natDiv_div_self`, `tendsto_card_coprime_div_sq`,
  `tsum_moebius_div_sq`, `tendsto_card_coprime_div_sq_six_div_pi_sq` — **two random integers are
  coprime with probability `6/π²`** (Cesàro): the coprime pairs in `[1, n]²` number
  `∑_{d ≤ n} μ(d) ⌊n/d⌋²` by Möbius inversion, so their proportion tends to `∑_d μ(d)/d² = 1/ζ(2)`
  by dominated convergence, and `ζ(2) = π²/6`; `card_gcd_eq`, `tendsto_card_gcd_eq_div_sq` — so their
  gcd is `d` with probability `→ 6/(π² d²)`; `card_coprime_add_one_eq`, `tendsto_sum_totient_div_sq` —
  the coprime pairs number `2 ∑_{k ≤ n} φ(k) − 1`, so **`∑_{k ≤ n} φ(k) ~ 3n²/π²`**;
  `totient_div_eq_sum_moebius`, `sum_totient_div_eq_sum_moebius`, `tendsto_sum_totient_div_div` — and
  `φ(k)/k = ∑_{d ∣ k} μ(d)/d` has mean `→ 6/π²`.
* `sum_dvd_one_div_eq_harmonic`, `sum_totient_div_sq_eq_sum_moebius`, `tendsto_harmonic_div_div_log`,
  `tendsto_sum_totient_div_sq_div_log`, `sum_gcd_eq_sum_totient`, `tendsto_sum_gcd_div_sq_mul_log` —
  **the mean of the gcd** (Cesàro): `(1/n²) ∑_{a, b ≤ n} gcd(a, b) ~ (6/π²) log n`, the sum being
  `∑_{d ≤ n} φ(d) ⌊n/d⌋²` by `gcd = ∑_{d ∣ gcd} φ(d)`, within `2n²` of `n² ∑_{d ≤ n} φ(d)/d²`, and
  `∑_{d ≤ n} φ(d)/d² = ∑_e (μ(e)/e²) H_{⌊n/e⌋} ~ (6/π²) log n`.
* `card_divisors_filter_squarefree`, `sum_two_pow_card_primeFactors_eq`,
  `sum_squarefree_div_eq_sum_moebius`, `tendsto_sum_squarefree_div_div_log`,
  `tendsto_sum_two_pow_card_primeFactors_div_mul_log` — **the mean number of squarefree divisors**:
  `k` has `2^{ω(k)}` of them, and `(1/n) ∑_{k ≤ n} 2^{ω(k)} ~ (6/π²) log n`, through
  `∑_{d ≤ n} [d squarefree]/d = ∑_e (μ(e)/e²) H_{⌊n/e²⌋} ~ (6/π²) log n`.
* `integral_log_div_self`, `abs_sum_log_div_sub_le`, `sum_card_divisors_div_eq_sum_harmonic`,
  `tendsto_sum_card_divisors_div_div_log_sq` — **`∑_{k ≤ n} τ(k)/k ~ log² n/2`** (Dirichlet):
  `∑_{d ≤ n} log d/d = log² n/2 + O(1)` by comparison with `∫ log x/x`, `log x/x` decreasing on
  `[e, ∞)`, and `∑_{k ≤ n} τ(k)/k = ∑_{d ≤ n} H_{⌊n/d⌋}/d` with `H_m = log m + O(1)`.
* `sq_dvd_sq_mul_iff_dvd`, `sum_moebius_sq_dvd`, `card_squarefree_eq_sum_moebius`,
  `tendsto_card_squarefree_div` — **a random integer is squarefree with probability `6/π²`**:
  `∑_{d² ∣ n} μ(d) = [n squarefree]`, so the squarefree integers in `[1, n]` number
  `∑_{d ≤ n} μ(d) ⌊n/d²⌋`, a proportion tending to `∑_d μ(d)/d²`.
* `card_gcd_eq_one_pi_eq_sum_moebius`, `tsum_moebius_div_pow`, `tendsto_card_gcd_eq_one_pi_div_pow` —
  **`k` random integers are coprime with probability `1/ζ(k)`**, `k ≥ 2`: the coprime `x ∈ [1, n]ᵏ`
  number `∑_{d ≤ n} μ(d) ⌊n/d⌋ᵏ`, and `∑_d μ(d)/dᵏ = (∑_d 1/dᵏ)⁻¹`.
* `tsum_card_divisors_div_pow`, `tsum_card_divisors_div_sq` — **`∑_d τ(d)/dᵏ = (∑_d 1/dᵏ)²`**,
  `k ≥ 2`, as `τ = ζ ⍟ ζ`; `∑_d τ(d)/d² = π⁴/36`.
* `LSeries_ofReal_natCast`, `tsum_one_div_pow_pos`, `tsum_natCast_div_pow`, `tsum_totient_div_pow`,
  `tsum_sigma_one_div_pow` — **`∑_d φ(d)/dᵏ = ζ(k − 1)/ζ(k)` and `∑_d σ(d)/dᵏ = ζ(k) ζ(k − 1)`**,
  `k ≥ 3`, from `φ ⍟ ζ = id` and `σ = ζ ⍟ id`.
* `moebiusSq`, `moebiusSq_sq`, `tsum_squarefree_div_pow`, `tsum_squarefree_div_sq` —
  **`∑_d μ²(d)/dᵏ = ζ(k)/ζ(2k)`**, `k ≥ 2`, the squarefree indicator being `moebiusSq ⍟ ζ` with
  `moebiusSq(e²) = μ(e)`; `∑_d μ²(d)/d² = 15/π²`.
* `tsum_two_pow_card_primeFactors_div_pow`, `tsum_two_pow_card_primeFactors_div_sq` —
  **`∑_d 2^{ω(d)}/dᵏ = ζ(k)²/ζ(2k)`**, `k ≥ 2`, as `2^{ω} = μ² ⍟ ζ`; `∑_d 2^{ω(d)}/d² = 5/2`.
* `IsPowerFree`, `lcm_pow_dvd`, `sum_moebius_pow_dvd`, `card_powerFree_eq_sum_moebius`,
  `tendsto_card_powerFree_div` — **a random integer is `r`-th-power-free with probability
  `1/ζ(r)`**, `r ≥ 2`: the `d` with `dʳ ∣ m` are the divisors of their least common multiple, so
  `∑_{dʳ ∣ m} μ(d) = [m r-th-power-free]`, and the `r`-th-power-free integers in `[1, n]` number
  `∑_{d ≤ n} μ(d) ⌊n/dʳ⌋`; `r = 2` is the squarefree case (`isPowerFree_two_iff`).
* `card_gcd_powerFree_pi_eq_sum_moebius`, `tendsto_card_gcd_powerFree_pi_div_pow` — **`k` random
  integers have an `r`-th-power-free gcd with probability `1/ζ(rk)`**, `rk ≥ 2`: the `x ∈ [1, n]ᵏ`
  number `∑_{d ≤ n} μ(d) ⌊n/dʳ⌋ᵏ`; `r = 1` gives the coprime tuples, `k = 1` the power-free
  integers.
* `card_powerPart_eq`, `tendsto_card_powerPart_div` — **a random integer is `dʳ` times an
  `r`-th-power-free integer with probability `1/(ζ(r) dʳ)`**: the `m ≤ n` with `m = dʳ s`, `s`
  `r`-th-power-free, are the `dʳ s` with `s ≤ ⌊n/dʳ⌋`; for `r = 2`, `d²` times a squarefree
  integer with probability `6/(π² d²)`. Every `m ≥ 1` has such a decomposition, unique
  (`exists_pow_mul_isPowerFree`, `eq_of_pow_mul_eq_pow_mul`, through
  `IsPowerFree.factorization_lt`): the exponent of `p` in `d` is `⌊v_p(m)/r⌋`.
* `tendsto_primeCounting_div` — **the primes have density zero**, `π(n)/n → 0`, from mathlib's Chebyshev
  bound.
* `log_factorial_eq_sum_primesLE`, `sum_primesLE_log_div_le`, `log_div_mul_sub_one_le`,
  `exists_abs_sum_primesLE_log_div_sub_log_le`, `tendsto_sum_primesLE_log_div_div_log` — **the prime
  harmonic sums**: `∑_{p ≤ n} log p/p = log n + O(1)`, from Legendre's formula for `log n!`, the
  Chebyshev bound `∑_{p ≤ n} log p ≤ n log 4` and `∑_p log p/(p(p − 1)) < ∞`; `sum_primesLE_succ`,
  `sum_primesLE_one_div_eq`, `sum_Ico_sub_eq_sub`, `log_log_succ_sub_bound`,
  `exists_abs_sum_primesLE_one_div_sub_log_log_le`, `tendsto_sum_primesLE_one_div_div_log_log` — so
  by summation by parts **the sum of the prime reciprocals** `∑_{p ≤ n} 1/p = log log n + O(1)`;
  `neg_log_one_sub_sub_bound`, `exists_prod_primesLE_one_sub_inv_mem_Icc` — and **the product over
  the primes** `∏_{p ≤ n} (1 − 1/p)` lies between `c/log n` and `C/log n`, `c > 0`.
* `primeFactors_eq_filter_primesLE`, `sum_card_primeFactors_eq`, `sum_card_primeFactors_mem_Icc`,
  `exists_abs_sum_card_primeFactors_div_sub_log_log_le`, `tendsto_sum_card_primeFactors_div_div_log_log`
  — **a random integer `k ≤ n` has `log log n + O(1)` distinct prime factors on average**, as
  `∑_{k ≤ n} ω(k) = ∑_{p ≤ n} ⌊n/p⌋`; `sum_card_primeFactors_sq_le`, `sum_sq_card_primeFactors_sub_le`,
  `card_abs_card_primeFactors_sub_ge_le`, `tendsto_card_abs_card_primeFactors_sub_log_log_ge_div` —
  with variance at most `3L`, `L = ∑_{p ≤ n} 1/p`, so (**the normal number of prime factors**)
  almost all `k ≤ n` have `(1 ± ε) log log n` of them; `sum_cardFactors_eq_cardFactors_factorial`,
  `cardFactors_factorial_eq_sum`, `sum_cardFactors_le`, `exists_abs_sum_cardFactors_div_sub_log_log_le`
  — counted with multiplicity, `Ω`, the mean is again `log log n + O(1)`, as `∑_{k ≤ n} Ω(k) = Ω(n!)
  = ∑_{p ≤ n} v_p(n!)` and `v_p(n!) ≤ n/(p − 1)`; `card_primeFactors_le_cardFactors`,
  `tendsto_card_abs_cardFactors_sub_log_log_ge_div` — so `∑_{k ≤ n} (Ω(k) − ω(k)) ≤ 5n`, and almost all
  `k ≤ n` have `Ω(k) = (1 ± ε) log log n` too.
* `card_filter_coprime_range_mul`, `tendsto_card_filter_coprime_range_div`,
  `tendsto_card_filter_forall_not_dvd_div` — **the integers coprime to `m` have density `φ(m)/m`**,
  one totient per period, so **the integers free of the primes up to `y`** have density
  `∏_{p ≤ y} (1 − 1/p)`, between `c/log y` and `C/log y`.
* `sum_card_divisors_eq`, `tendsto_sum_card_divisors_div_mul_log` — **Dirichlet's divisor sum**:
  `∑_{k ≤ n} τ(k) = ∑_{d ≤ n} ⌊n/d⌋`, so a random integer in `[1, n]` has `~ log n` divisors on
  average; `card_mul_le_fst_le`, `sum_div_add_sqrt_sq_eq`, `abs_sum_card_divisors_sub_le`,
  `tendsto_sum_card_divisors_div_sub_log` — sharper, **Dirichlet's divisor problem**
  `∑_{k ≤ n} τ(k) = n log n + (2γ − 1) n + O(√n)`, by the hyperbola method
  `∑_{d ≤ n} ⌊n/d⌋ + ⌊√n⌋² = 2 ∑_{d ≤ √n} ⌊n/d⌋`; `sum_sigma_one_eq_sum_mul_div`, `sum_sigma_one_eq`,
  `tendsto_sum_sigma_one_div_sq` — and
  **`∑_{k ≤ n} σ(k) ~ π² n²/12`**, through `∑_{m ≤ n} ⌊n/m⌋(⌊n/m⌋ + 1)/2`;
  `sigma_one_div_eq_sum_divisors`, `sum_sigma_one_div_eq`, `tendsto_sum_sigma_one_div_div` — and
  **`σ(k)/k = ∑_{d ∣ k} 1/d` has mean `π²/6`**; `sum_sigma_one_div_sq_eq_sum_harmonic`,
  `tendsto_sum_sigma_one_div_sq_div_log` — and `∑_{k ≤ n} σ(k)/k² ~ (π²/6) log n` through
  `∑_{d ≤ n} H_{⌊n/d⌋}/d²`; `tendsto_sum_mod_div_sq` —
  so the remainders have `∑_{k ≤ n} (n mod k) ~ (1 − π²/12) n²`.
* `sum_range_one_div_succ_sq_le_two`, `memLp_two_geometricMeasure`, `variance_coupon_collector_le`,
  `tendsto_measureReal_coupon_collector` — **the coupon collector's time concentrates**: `Var T ≤ 2n²`,
  so `P(|T − n Hₙ| ≥ ε n Hₙ) ≤ 2/(ε² Hₙ²) → 0` by Chebyshev's inequality, `Hₙ = 1 + ⋯ + 1/n`;
  exactly, `Var T = n² (1 + 1/4 + ⋯ + 1/n²) − n Hₙ` (`variance_coupon_collector`), and
  `E T/n − log n → γ` (`tendsto_integral_coupon_collector_div_sub_log`), i.e.
  `E T = n log n + γ n + o(n)`; `tendsto_pow_mul_one_sub_div_pow_floor`,
  `tendsto_choose_mul_one_sub_div_pow_floor`, `choose_mul_one_sub_div_pow_floor_le`,
  `tendsto_card_card_sdiff_image_div`, `tendsto_card_surjective_div` — **the number of missing
  coupons is asymptotically Poisson**: after `⌊n log n + cn⌋` draws it is `j` with probability
  `→ e^{−λ} λʲ/j!`, `λ = e^{−c}`, by inclusion–exclusion and dominated convergence for series; so
  (**the coupon collector's limit law**) all `n` coupons are found with probability `→ e^{−e^{−c}}`,
  and `(T − n log n)/n` tends in law to the Gumbel law.
* `sqrt_mul_choose_div_four_pow`, `tendsto_sqrt_mul_binomial_half_central` — **the return probability
  of the simple random walk**: `P(S_{2n} = 0) = Bin(2n, 1/2){n} = C(2n, n)/4ⁿ ~ 1/√(πn)`, by mathlib's
  Stirling formula; likewise `Po(n){n} = e^{−n} nⁿ/n! ~ 1/√(2πn)` (`tendsto_sqrt_mul_poissonMeasure_self`);
  `sum_choose_div_four_pow`, `tendsto_sum_choose_div_four_pow_div_sqrt` — the walk visits `0` on average
  `∑_{k ≤ n} C(2k, k)/4ᵏ = (2n + 1) C(2n, n)/4ⁿ ~ 2√(n/π)` times by time `2n`, so
  (`tendsto_sum_mul_banach_matchbox_div_sqrt`) Banach's matchbox law has mean `~ 2√(N/π)`;
  `tendsto_integral_abs_sub_binomial_half_div_sqrt` — the walk's mean distance from `0`,
  `E|S₂ₙ| = 2n C(2n, n)/4ⁿ`, is `~ √(2/π) · √(2n)`;
  `tendsto_mul_sqrt_mul_catalan_div_four_pow`, `tendsto_mul_sqrt_mul_card_dyckWord_div_four_pow` — and
  its `2n` steps form a Dyck path with probability `Cₙ/4ⁿ ~ 1/(√π n^{3/2})`, `Cₙ` the Catalan number;
  `card_ballotLead_nonneg_eq_catalan` — the orders of `n` votes each never putting the first
  candidate behind number `Cₙ`, the weak ballot theorem at `a = b`; `tendsto_choose_div_four_pow`,
  `tendsto_card_ballotLead_ne_zero_div` — **the walk is recurrent**, avoiding `0` up to time `2n`
  with probability `C(2n, n)/4ⁿ → 0`; `card_ballotLead_eq_le`, `tendsto_choose_half_div_two_pow`,
  `tendsto_card_exists_ballotLead_ge_div` — and **it reaches every level**, `P(max_{k ≤ n} S_k ≥ a)
  → 1`, the complement being `P(−a ≤ S_n < a) ≤ 2a C(n, ⌊n/2⌋)/2ⁿ`;
  `tendsto_sum_mul_first_return_div` — its **mean return time is infinite**, `2m P(τ = 2m) ≥ u₂ₘ`.
* `ringChoose_neg_half`, `sum_centralBinom_mul_centralBinom`,
  `sum_centralBinom_div_mul_centralBinom_div` — **the convolution of the central binomial
  coefficients**: `∑_{k ≤ n} C(2k, k) C(2n − 2k, n − k) = 4ⁿ`, the Chu–Vandermonde identity at
  `−1/2 + −1/2 = −1` with `C(−1/2, k) = (−1/4)ᵏ C(2k, k)`, so the return probabilities
  `u₂ₖ = C(2k, k)/4ᵏ` satisfy `∑_{k ≤ n} u₂ₖ u₂ₙ₋₂ₖ = 1`, the discrete arcsine law being a law.
* `measureReal_pi_abs_mean_sub_ge_le` — **Chebyshev's weak law of large numbers, with its rate**:
  `P(|(1/n) ∑ xᵢ − m| ≥ ε) ≤ σ²/(n ε²)` under `ν^{⊗n}` for `ν` with a second moment, the coordinates
  being independent.
* `measureReal_mean_add_le_cantelli`, `sq_mul_sq_integral_le_paley_zygmund` — **Cantelli's
  inequality** `P(X ≥ m + t) ≤ σ²/(σ² + t²)`, `t > 0`, and **the Paley–Zygmund inequality**
  `(1 − θ)² (E Z)² ≤ E[Z²] P(Z > θ E Z)` for `Z ≥ 0`, `0 ≤ θ ≤ 1`.
* `card_perm_strictMono_comp_mul`, `card_perm_exists_strictMonoOn_mul_le`,
  `tendsto_card_perm_exists_strictMonoOn_div` — **the longest increasing subsequence of a random
  permutation is at most `c√n`**, `c > e`, with probability `→ 1`: a permutation is increasing on
  `k` given positions with probability `1/k!`, so the union bound gives at most `C(n, k)/k!`, and
  `C(n, k)/k! ≤ (e² n/k²)ᵏ ≤ (e/c)^{2k}` at `k = ⌈c√n⌉`; `runEndingAt`, `runEndingAt_lt`,
  `exists_strictMonoOn_or_strictAntiOn` — while deterministically (**monotone subsequences**) `n > rs`
  distinct values contain an increasing subsequence of length `r + 1` or a decreasing one of length
  `s + 1`, the lengths of the longest runs ending at each position forming distinct pairs;
  `card_perm_exists_strictMonoOn_mul_two_ge` — so a random permutation of `n` has an increasing
  subsequence of length `k` with probability at least `1/2` when `(k − 1)² < n`, `σ ↦ rev ∘ σ`
  exchanging the increasing and decreasing ones.
* `card_forall_mem_eq_true`, `card_exists_run_le`, `tendsto_card_exists_run_div` — **the longest run
  of heads in `n` fair tosses is at most `c log₂ n`**, `c > 1`, with probability `→ 1`: `k`
  consecutive heads occur with probability at most `n/2ᵏ`, by the union bound over their start;
  `card_exists_eq_false`, `card_forall_block_exists_eq_false`, `card_not_exists_run_le`,
  `tendsto_card_not_exists_run_div` — and **at least `c log₂ n`**, `0 < c < 1`, with probability
  `→ 1`, the `⌊n/k⌋` disjoint blocks of length `k` all showing a tail with probability
  `(1 − 2^{−k})^{⌊n/k⌋} → 0`.

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real ProbabilityTheory Filter Topology Set Complex
open scoped NNReal Nat ENNReal

namespace CliffordAnalysis

/-- The characteristic function of Student's `t` law: for `T = X/√(V/ν)`,
`E e^{itT} = ∫ e^{−t²ν/(2v)} dΓ(ν/2, 1/2)(v)`, integrating out the Gaussian first. -/
theorem charFun_map_student {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    charFun (((gaussianReal 0 1).prod (gammaMeasure (ν / 2) (1 / 2))).map
        fun q : ℝ × ℝ => q.1 / √(q.2 / ν)) t =
      ((∫ v, rexp (-(t ^ 2 * ν / v) / 2) ∂(gammaMeasure (ν / 2) (1 / 2)) : ℝ) : ℂ) := by
  have := isProbabilityMeasure_gammaMeasure (a := ν / 2) (r := 1 / 2) (by positivity) (by norm_num)
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  have hint : Integrable (fun q : ℝ × ℝ => cexp (t * ((q.1 / √(q.2 / ν) : ℝ) : ℂ) * I))
      ((gaussianReal 0 1).prod (gammaMeasure (ν / 2) (1 / 2))) := by
    refine (integrable_const (1 : ℝ)).mono' ((by fun_prop : Measurable fun q : ℝ × ℝ =>
      cexp (t * ((q.1 / √(q.2 / ν) : ℝ) : ℂ) * I)).aestronglyMeasurable) (ae_of_all _ fun q => ?_)
    rw [show (t : ℂ) * ((q.1 / √(q.2 / ν) : ℝ) : ℂ) = ((t * (q.1 / √(q.2 / ν)) : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [integral_prod_symm _ hint]
  refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ))
  refine integral_congr_ae ((ae_pos_gammaMeasure (ν / 2) (1 / 2)).mono fun v hv => ?_)
  have hs : 0 < √(v / ν) := Real.sqrt_pos.2 (div_pos hv hν)
  have e : ∫ x, cexp (t * ((x / √(v / ν) : ℝ) : ℂ) * I) ∂(gaussianReal 0 1) =
      charFun (gaussianReal 0 1) (t / √(v / ν)) := by
    rw [charFun_apply_real]
    congr 1; ext x; congr 1; push_cast; ring
  simp only
  rw [e, charFun_gaussianReal]
  change _ = Complex.ofReal (rexp _)
  rw [Complex.ofReal_exp]
  congr 1
  have h2 : (t / √(v / ν)) ^ 2 = t ^ 2 * ν / v := by
    rw [div_pow, Real.sq_sqrt (div_pos hv hν).le]; field_simp
  have h2' : ((t : ℂ) / (√(v / ν) : ℂ)) ^ 2 = ((t ^ 2 * ν / v : ℝ) : ℂ) := by
    rw [← h2]; push_cast; ring
  push_cast at h2' ⊢
  rw [h2']
  ring

open BoundedContinuousFunction in
/-- If `μₖ → δ₁` weakly and each `μₖ` lives on `(0, ∞)`, then `∫ e^{−c/w} dμₖ(w) → e^{−c}`, `c ≥ 0`:
`e^{−c/w}` agrees with the bounded continuous `e^{−c/max(w, 1/2)}` on `(1/2, ∞)`, and
`μₖ(−∞, 1/2] → 0` by the portmanteau theorem. -/
theorem tendsto_integral_exp_neg_div_of_tendsto_dirac_one {μ : ℕ → ProbabilityMeasure ℝ}
    (h : Tendsto μ atTop (𝓝 ⟨Measure.dirac 1, inferInstance⟩))
    (hpos : ∀ k, ∀ᵐ w ∂(μ k : Measure ℝ), 0 < w) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun k => ∫ w, rexp (-(c / w)) ∂(μ k : Measure ℝ)) atTop (𝓝 (rexp (-c))) := by
  have hmax : ∀ w : ℝ, 0 < max w (1 / 2) := fun w => lt_max_of_lt_right (by norm_num)
  have hGc : Continuous fun w : ℝ => rexp (-(c / max w (1 / 2))) :=
    ((continuous_const.div (continuous_id.max continuous_const) fun w => (hmax w).ne').neg).rexp
  have hGb : ∀ w : ℝ, ‖rexp (-(c / max w (1 / 2)))‖ ≤ 1 := fun w => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact div_nonneg hc (hmax w).le
  set G : ℝ →ᵇ ℝ := ofNormedAddCommGroup _ hGc 1 hGb
  have hG := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h) G
  simp only [ProbabilityMeasure.coe_mk, integral_dirac, G, ofNormedAddCommGroup, coe_mk,
    show max (1 : ℝ) (1 / 2) = 1 by norm_num, div_one] at hG
  have hP := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (E := Iic (1 / 2))
    (by rw [frontier_Iic]; simp)
  simp only [ProbabilityMeasure.coe_mk] at hP
  have hP' := (ENNReal.tendsto_toReal (measure_ne_top (Measure.dirac (1 : ℝ)) _)).comp hP
  simp only [Function.comp_def] at hP'
  rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_notMem (by norm_num)] at hP'
  simp only [ENNReal.toReal_zero] at hP'
  have hdiff : Tendsto (fun k => ∫ w, rexp (-(c / w)) ∂(μ k : Measure ℝ) -
      ∫ w, rexp (-(c / max w (1 / 2))) ∂(μ k : Measure ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun k => ?_) hP'
    have hg : Integrable (fun w => rexp (-(c / w))) (μ k : Measure ℝ) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) ((hpos k).mono fun w hw => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
        exact div_nonneg hc hw.le)
    have hG' : Integrable (fun w => rexp (-(c / max w (1 / 2)))) (μ k : Measure ℝ) :=
      (integrable_const (1 : ℝ)).mono' hGc.aestronglyMeasurable (ae_of_all _ hGb)
    rw [← integral_sub hg hG', ← measureReal_def, ← integral_indicator_one measurableSet_Iic]
    refine norm_integral_le_of_norm_le ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      ((hpos k).mono fun w hw => ?_)
    by_cases hw2 : w ≤ 1 / 2
    · rw [indicator_of_mem (show w ∈ Iic (1 / 2) from hw2), Real.norm_eq_abs]
      have a1 : 0 < rexp (-(c / w)) := Real.exp_pos _
      have a2 : rexp (-(c / w)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos]; exact div_nonneg hc hw.le
      have a3 : 0 < rexp (-(c / max w (1 / 2))) := Real.exp_pos _
      have a4 := hGb w
      rw [Real.norm_eq_abs, abs_of_pos a3] at a4
      rw [Pi.one_apply, abs_le]; constructor <;> linarith
    · rw [indicator_of_notMem (show w ∉ Iic (1 / 2) from hw2), max_eq_left (by linarith), sub_self,
        norm_zero]
  simpa using hdiff.add hG

/-- **Student's `t` law tends to the Gaussian**: for `T = X/√(V/ν)`, `X ~ N(0, 1)` and `V ~ χ²_ν`
independent, `T → N(0, 1)` in law as `ν = 2(k + 1) → ∞`; the characteristic function
`∫ e^{−t²/(2w)} dΓ(ν/2, ν/2)(w)` tends to `e^{−t²/2}` as `Γ(k + 1, k + 1) → δ₁`. -/
theorem tendsto_map_student :
    Tendsto (β := ProbabilityMeasure ℝ) (fun k : ℕ => ⟨((gaussianReal 0 1).prod
        (gammaMeasure ((k : ℝ) + 1) (1 / 2))).map fun q : ℝ × ℝ => q.1 / √(q.2 / (2 * ((k : ℝ) + 1))),
        by
          have := isProbabilityMeasure_gammaMeasure (a := (k : ℝ) + 1) (r := 1 / 2) (by positivity)
            (by norm_num)
          infer_instance⟩) atTop
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_gaussianReal]
  have hν : ∀ k : ℕ, (0 : ℝ) < 2 * ((k : ℝ) + 1) := fun k => by positivity
  have e : ∀ k : ℕ, charFun (((gaussianReal 0 1).prod (gammaMeasure ((k : ℝ) + 1) (1 / 2))).map
      fun q : ℝ × ℝ => q.1 / √(q.2 / (2 * ((k : ℝ) + 1)))) t =
      ((∫ w, rexp (-((t ^ 2 / 2) / w)) ∂(gammaMeasure ((k : ℝ) + 1) (((k : ℝ) + 1) / 1)) : ℝ) : ℂ) :=
    fun k => by
      have h := charFun_map_student (hν k) t
      rw [show 2 * ((k : ℝ) + 1) / 2 = (k : ℝ) + 1 by ring] at h
      rw [h]
      congr 1
      rw [show ((k : ℝ) + 1) / 1 = (1 / 2) / (2 * ((k : ℝ) + 1))⁻¹ by field_simp,
        ← map_const_mul_gammaMeasure (by positivity) (by norm_num) (inv_pos.2 (hν k)),
        integral_map (by fun_prop) (by fun_prop)]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      field_simp
  simp only [e]
  have hlim := tendsto_integral_exp_neg_div_of_tendsto_dirac_one (tendsto_gammaMeasure_nat_div one_pos)
    (fun k => ae_pos_gammaMeasure _ _) (c := t ^ 2 / 2) (by positivity)
  simp only [ProbabilityMeasure.coe_mk] at hlim
  convert (Complex.continuous_ofReal.tendsto _).comp hlim using 2
  · simp
  · rw [Complex.ofReal_exp]
    push_cast
    ring_nf

/-- `exp` is `1`-Lipschitz on `(−∞, 0]`. -/
theorem abs_exp_sub_exp_le_of_nonpos {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |rexp x - rexp y| ≤ |x - y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (le_of_not_ge hxy)
  rw [abs_of_nonpos (by linarith [Real.exp_le_exp.2 hxy]), abs_of_nonpos (by linarith)]
  have h1 := Real.add_one_le_exp (x - y)
  have h2 : rexp x = rexp y * rexp (x - y) := by rw [← Real.exp_add]; ring_nf
  have h3 : rexp y ≤ 1 := Real.exp_le_one_iff.2 hy
  have h4 : 0 < rexp y := Real.exp_pos y
  nlinarith

/-- `|e^{−c/w} − e^{−c}| ≤ (2c + 2)|w − 1|` for `w > 0`, `c ≥ 0`. -/
theorem abs_exp_neg_div_sub_le {c w : ℝ} (hc : 0 ≤ c) (hw : 0 < w) :
    |rexp (-(c / w)) - rexp (-c)| ≤ (2 * c + 2) * |w - 1| := by
  by_cases h2 : 1 / 2 ≤ w
  · refine (abs_exp_sub_exp_le_of_nonpos (by have := div_nonneg hc hw.le; linarith)
      (by linarith)).trans ?_
    rw [show -(c / w) - -c = c * (w - 1) / w by field_simp; ring, abs_div, abs_mul,
      abs_of_nonneg hc, abs_of_pos hw, div_le_iff₀ hw]
    have h3 : c ≤ (2 * c + 2) * w := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg (w - 1))]
  · push Not at h2
    have a1 : 0 < rexp (-(c / w)) := Real.exp_pos _
    have a2 : rexp (-(c / w)) ≤ 1 := Real.exp_le_one_iff.2 (by have := div_nonneg hc hw.le; linarith)
    have a3 : 0 < rexp (-c) := Real.exp_pos _
    have a4 : rexp (-c) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hb : 1 / 2 < |w - 1| := by rw [abs_of_neg (by linarith)]; linarith
    have : |rexp (-(c / w)) - rexp (-c)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (w - 1)]

/-- `∫ |w − 1| dΓ(a, a) ≤ 1/√a`, from the mean `1` and the variance `1/a` of `Γ(a, a)`. -/
theorem integral_abs_sub_one_gammaMeasure {a : ℝ} (ha : 0 < a) :
    ∫ w, |w - 1| ∂(gammaMeasure a a) ≤ 1 / √a := by
  have := isProbabilityMeasure_gammaMeasure ha ha
  have hi1 : Integrable (fun w : ℝ => w) (gammaMeasure a a) := by
    have h := integrable_rpow_gammaMeasure ha ha (p := 1) (by linarith)
    simpa using h
  have hi2 : Integrable (fun w : ℝ => w ^ 2) (gammaMeasure a a) := by
    have h := integrable_rpow_gammaMeasure ha ha (p := 2) (by linarith)
    simpa [Real.rpow_two] using h
  have hv : ∫ w, (w - 1) ^ 2 ∂(gammaMeasure a a) = 1 / a := by
    have e : ∀ w : ℝ, (w - 1) ^ 2 = w ^ 2 - 2 * w + 1 := fun w => by ring
    simp only [e]
    have hlin : Integrable (fun w : ℝ => w ^ 2 - 2 * w) (gammaMeasure a a) :=
      hi2.sub (hi1.const_mul 2)
    rw [integral_add hlin (integrable_const _),
      integral_sub hi2 (hi1.const_mul 2), integral_const_mul, integral_sq_gammaMeasure ha ha,
      integral_id_gammaMeasure ha ha, integral_const]
    simp only [probReal_univ, smul_eq_mul, mul_one]
    field_simp
    ring
  set δ := 1 / √a
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  have hδ : 0 < δ := by positivity
  have hpt : ∀ w : ℝ, |w - 1| ≤ (δ + (w - 1) ^ 2 / δ) / 2 := fun w => by
    rw [le_div_iff₀ two_pos, show (δ + (w - 1) ^ 2 / δ) = (δ ^ 2 + (w - 1) ^ 2) / δ by
      field_simp, ← sq_abs (w - 1)]
    rw [le_div_iff₀ hδ]
    nlinarith [sq_nonneg (|w - 1| - δ)]
  have hint : Integrable (fun w : ℝ => (δ + (w - 1) ^ 2 / δ) / 2) (gammaMeasure a a) := by
    have : Integrable (fun w : ℝ => (w - 1) ^ 2) (gammaMeasure a a) := by
      have e : (fun w : ℝ => (w - 1) ^ 2) = fun w => w ^ 2 - 2 * w + 1 := funext fun w => by ring
      rw [e]
      exact (show Integrable (fun w : ℝ => w ^ 2 - 2 * w) (gammaMeasure a a) from
        hi2.sub (hi1.const_mul 2)).add (integrable_const _)
    exact ((integrable_const δ).add (this.div_const δ)).div_const 2
  calc ∫ w, |w - 1| ∂(gammaMeasure a a) ≤ ∫ w, (δ + (w - 1) ^ 2 / δ) / 2 ∂(gammaMeasure a a) :=
        integral_mono (hi1.sub (integrable_const 1)).abs hint hpt
    _ = (δ + (1 / a) / δ) / 2 := by
        rw [integral_div, integral_add (integrable_const _), integral_const, integral_div, hv]
        · simp
        · have : Integrable (fun w : ℝ => (w - 1) ^ 2) (gammaMeasure a a) := by
            have e : (fun w : ℝ => (w - 1) ^ 2) = fun w => w ^ 2 - 2 * w + 1 :=
              funext fun w => by ring
            rw [e]
            exact (show Integrable (fun w : ℝ => w ^ 2 - 2 * w) (gammaMeasure a a) from
              hi2.sub (hi1.const_mul 2)).add (integrable_const _)
          exact this.div_const δ
    _ = 1 / √a := by
        simp only [δ]
        have : √a ^ 2 = a := Real.sq_sqrt ha.le
        field_simp
        nlinarith

/-- `∫ e^{−c/w} dΓ(aₖ, aₖ) → e^{−c}` for `aₖ → ∞`, `c ≥ 0`, with the rate
`|∫ e^{−c/w} dΓ(a, a) − e^{−c}| ≤ (2c + 2)/√a`. -/
theorem tendsto_integral_exp_neg_div_gammaMeasure {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun k => ∫ w, rexp (-(c / w)) ∂(gammaMeasure (a k) (a k))) atTop (𝓝 (rexp (-c))) := by
  have hb : Tendsto (fun k => (2 * c + 2) * (1 / √(a k))) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ha)).const_mul
      (2 * c + 2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hb
  filter_upwards [ha.eventually_gt_atTop 0] with k hk
  have := isProbabilityMeasure_gammaMeasure hk hk
  have hg : Integrable (fun w => rexp (-(c / w))) (gammaMeasure (a k) (a k)) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) ((ae_pos_gammaMeasure _ _).mono fun w hw => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
      exact div_nonneg hc hw.le)
  have hi1 : Integrable (fun w : ℝ => w) (gammaMeasure (a k) (a k)) := by
    have h := integrable_rpow_gammaMeasure hk hk (p := 1) (by linarith)
    simpa using h
  calc ‖∫ w, rexp (-(c / w)) ∂(gammaMeasure (a k) (a k)) - rexp (-c)‖
      = ‖∫ w, (rexp (-(c / w)) - rexp (-c)) ∂(gammaMeasure (a k) (a k))‖ := by
        rw [integral_sub hg (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ ∫ w, (2 * c + 2) * |w - 1| ∂(gammaMeasure (a k) (a k)) :=
        norm_integral_le_of_norm_le (((hi1.sub (integrable_const 1)).abs).const_mul _)
          ((ae_pos_gammaMeasure _ _).mono fun w hw => by
            rw [Real.norm_eq_abs]; exact abs_exp_neg_div_sub_le hc hw)
    _ ≤ (2 * c + 2) * (1 / √(a k)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_abs_sub_one_gammaMeasure hk) (by linarith)

/-- **Student's `t` law tends to the Gaussian, for all degrees of freedom**: for `T = X/√(V/νₖ)`,
`X ~ N(0, 1)` and `V ~ χ²_{νₖ}` independent, `T → N(0, 1)` in law for any `νₖ → ∞`; the
characteristic function is `∫ e^{−(t²/2)/w} dΓ(νₖ/2, νₖ/2)(w)`, and `Γ(a, a)` has mean `1` and
variance `1/a`. -/
theorem tendsto_map_student_of_tendsto {ν : ℕ → ℝ} (hν : Tendsto ν atTop atTop)
    (hpos : ∀ k, 0 < ν k) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun k : ℕ => ⟨((gaussianReal 0 1).prod
        (gammaMeasure (ν k / 2) (1 / 2))).map fun q : ℝ × ℝ => q.1 / √(q.2 / ν k),
        by
          have := isProbabilityMeasure_gammaMeasure (a := ν k / 2) (r := 1 / 2)
            (half_pos (hpos k)) (by norm_num)
          infer_instance⟩) atTop
      (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_gaussianReal]
  have e : ∀ k : ℕ, charFun (((gaussianReal 0 1).prod (gammaMeasure (ν k / 2) (1 / 2))).map
      fun q : ℝ × ℝ => q.1 / √(q.2 / ν k)) t =
      ((∫ w, rexp (-((t ^ 2 / 2) / w)) ∂(gammaMeasure (ν k / 2) (ν k / 2)) : ℝ) : ℂ) := fun k => by
    rw [charFun_map_student (hpos k) t]
    congr 1
    rw [show gammaMeasure (ν k / 2) (ν k / 2) = gammaMeasure (ν k / 2) ((1 / 2) / (ν k)⁻¹) by
        congr 1; field_simp,
      ← map_const_mul_gammaMeasure (half_pos (hpos k)) (by norm_num) (inv_pos.2 (hpos k)),
      integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    field_simp
  simp only [e]
  have hlim := tendsto_integral_exp_neg_div_gammaMeasure (a := fun k => ν k / 2)
    (hν.atTop_div_const two_pos) (c := t ^ 2 / 2) (by positivity)
  convert (Complex.continuous_ofReal.tendsto _).comp hlim using 2
  · simp
  · rw [Complex.ofReal_exp]
    push_cast
    ring_nf

open BoundedContinuousFunction in
/-- **Mean-square convergence to a constant gives convergence in law**: if
`∫ (x − m)² dμₖ → 0` then `μₖ → δ_m` weakly; for a bounded continuous `f` and `|x − m| < δ ⟹
|f x − f m| < ε/2`, `|f x − f m| ≤ ε/2 + 2‖f‖ (x − m)²/δ²` everywhere. -/
theorem tendsto_dirac_of_integral_sq_sub {μ : ℕ → ProbabilityMeasure ℝ} {m : ℝ}
    (hint : ∀ k, Integrable (fun x => (x - m) ^ 2) (μ k : Measure ℝ))
    (h : Tendsto (fun k => ∫ x, (x - m) ^ 2 ∂(μ k : Measure ℝ)) atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 ⟨Measure.dirac m, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  simp only [ProbabilityMeasure.coe_mk, integral_dirac]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hf⟩ := Metric.continuous_iff.1 f.continuous m (ε / 2) (half_pos hε)
  set B := ‖f‖
  have hB : 0 ≤ B := norm_nonneg _
  have hpt : ∀ x, |f x - f m| ≤ ε / 2 + 2 * B / δ ^ 2 * (x - m) ^ 2 := fun x => by
    by_cases hx : |x - m| < δ
    · have := hf x (by rwa [Real.dist_eq])
      rw [Real.dist_eq] at this
      have : 0 ≤ 2 * B / δ ^ 2 * (x - m) ^ 2 := by positivity
      linarith
    · push Not at hx
      have h1 : |f x - f m| ≤ 2 * B := by
        have := f.norm_coe_le_norm x; have := f.norm_coe_le_norm m
        rw [Real.norm_eq_abs] at *
        calc |f x - f m| ≤ |f x| + |f m| := abs_sub _ _
          _ ≤ 2 * B := by linarith
      have h2 : 2 * B ≤ 2 * B / δ ^ 2 * (x - m) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : δ ^ 2 ≤ (x - m) ^ 2 := by
          rw [← sq_abs (x - m)]; exact pow_le_pow_left₀ hδ.le hx 2
        nlinarith
      have : 0 < ε / 2 := half_pos hε
      linarith
  have hlim := h.const_mul (2 * B / δ ^ 2)
  rw [mul_zero] at hlim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk => ?_⟩
  have hNk := hN k hk
  rw [Real.dist_eq, sub_zero] at hNk
  rw [Real.dist_eq]
  have hfi : Integrable (fun x => f x) (μ k : Measure ℝ) := f.integrable _
  calc |∫ x, f x ∂(μ k : Measure ℝ) - f m| = |∫ x, (f x - f m) ∂(μ k : Measure ℝ)| := by
        rw [integral_sub hfi (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ ∫ x, (ε / 2 + 2 * B / δ ^ 2 * (x - m) ^ 2) ∂(μ k : Measure ℝ) := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le ((integrable_const _).add ((hint k).const_mul _))
          (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hpt x)
    _ = ε / 2 + 2 * B / δ ^ 2 * ∫ x, (x - m) ^ 2 ∂(μ k : Measure ℝ) := by
        rw [integral_add (integrable_const _) ((hint k).const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul]
    _ < ε := by
        have := le_abs_self (2 * B / δ ^ 2 * ∫ x, (x - m) ^ 2 ∂(μ k : Measure ℝ))
        linarith

/-- The mean-square distance of `Γ(a, a)` from `1` is its variance `1/a`. -/
theorem integral_sq_sub_one_gammaMeasure {a : ℝ} (ha : 0 < a) :
    ∫ w, (w - 1) ^ 2 ∂(gammaMeasure a a) = 1 / a ∧
      Integrable (fun w : ℝ => (w - 1) ^ 2) (gammaMeasure a a) := by
  have := isProbabilityMeasure_gammaMeasure ha ha
  have hi1 : Integrable (fun w : ℝ => w) (gammaMeasure a a) := by
    simpa using integrable_rpow_gammaMeasure ha ha (p := 1) (by linarith)
  have hi2 : Integrable (fun w : ℝ => w ^ 2) (gammaMeasure a a) := by
    simpa [Real.rpow_two] using integrable_rpow_gammaMeasure ha ha (p := 2) (by linarith)
  have hlin : Integrable (fun w : ℝ => w ^ 2 - 2 * w) (gammaMeasure a a) := hi2.sub (hi1.const_mul 2)
  have e : (fun w : ℝ => (w - 1) ^ 2) = fun w => w ^ 2 - 2 * w + 1 := funext fun w => by ring
  refine ⟨?_, by rw [e]; exact hlin.add (integrable_const _)⟩
  rw [e, integral_add hlin (integrable_const _), integral_sub hi2 (hi1.const_mul 2),
    integral_const_mul, integral_sq_gammaMeasure ha ha, integral_id_gammaMeasure ha ha,
    integral_const]
  simp only [probReal_univ, smul_eq_mul, mul_one]
  field_simp
  ring

/-- **The gamma laws `Γ(a, a)` concentrate at `1`** for real `aₖ → ∞`: `Γ(aₖ, aₖ) → δ₁` weakly. -/
theorem tendsto_gammaMeasure_self {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) (hpos : ∀ k, 0 < a k) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun k => ⟨gammaMeasure (a k) (a k),
        isProbabilityMeasure_gammaMeasure (hpos k) (hpos k)⟩) atTop
      (𝓝 ⟨Measure.dirac 1, inferInstance⟩) := by
  refine tendsto_dirac_of_integral_sq_sub (fun k => (integral_sq_sub_one_gammaMeasure (hpos k)).2) ?_
  simp only [ProbabilityMeasure.coe_mk, fun k => (integral_sq_sub_one_gammaMeasure (hpos k)).1]
  simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ha

/-- **The Beta laws concentrate**: `Beta(sₖ a, sₖ b) → δ_{a/(a+b)}` weakly for `sₖ → ∞`, the variance
`ab/((a + b)² (sₖ(a + b) + 1))` tending to `0`. -/
theorem tendsto_betaMeasure_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) (hpos : ∀ k, 0 < s k) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun k => ⟨betaMeasure (s k * a) (s k * b),
        isProbabilityMeasureBeta (mul_pos (hpos k) ha) (mul_pos (hpos k) hb)⟩) atTop
      (𝓝 ⟨Measure.dirac (a / (a + b)), inferInstance⟩) := by
  have key : ∀ k, Integrable (fun x : ℝ => (x - a / (a + b)) ^ 2) (betaMeasure (s k * a) (s k * b)) ∧
      ∫ x, (x - a / (a + b)) ^ 2 ∂(betaMeasure (s k * a) (s k * b)) =
        a * b / ((a + b) ^ 2 * (s k * (a + b) + 1)) := fun k => by
    have hA := mul_pos (hpos k) ha
    have hB := mul_pos (hpos k) hb
    have := isProbabilityMeasureBeta hA hB
    obtain ⟨m1, v1⟩ := integral_id_betaMeasure hA hB
    have hm : s k * a / (s k * a + s k * b) = a / (a + b) := by
      have := (hpos k).ne'
      rw [← mul_add]; field_simp
    rw [hm] at m1
    rw [m1] at v1
    have hi1 : Integrable (fun x : ℝ => x) (betaMeasure (s k * a) (s k * b)) := by
      by_contra h; rw [integral_undef h] at m1
      have : 0 < a / (a + b) := by positivity
      linarith
    have hi2 : Integrable (fun x : ℝ => x ^ 2) (betaMeasure (s k * a) (s k * b)) := by
      by_contra h; rw [integral_undef h] at v1
      have : 0 < s k * a * (s k * b) / ((s k * a + s k * b) ^ 2 * (s k * a + s k * b + 1)) := by
        positivity
      nlinarith [sq_nonneg (a / (a + b))]
    have hlin : Integrable (fun x : ℝ => x ^ 2 - 2 * (a / (a + b)) * x)
        (betaMeasure (s k * a) (s k * b)) := hi2.sub (hi1.const_mul _)
    have e : (fun x : ℝ => (x - a / (a + b)) ^ 2) =
        fun x => x ^ 2 - 2 * (a / (a + b)) * x + (a / (a + b)) ^ 2 := funext fun x => by ring
    refine ⟨by rw [e]; exact hlin.add (integrable_const _), ?_⟩
    rw [e, integral_add hlin (integrable_const _), integral_sub hi2 (hi1.const_mul _),
      integral_const_mul, integral_const, m1]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    rw [show ∫ x, x ^ 2 ∂(betaMeasure (s k * a) (s k * b)) =
        s k * a * (s k * b) / ((s k * a + s k * b) ^ 2 * (s k * a + s k * b + 1)) +
          (a / (a + b)) ^ 2 by linarith]
    have := hpos k
    field_simp
    ring
  refine tendsto_dirac_of_integral_sq_sub (fun k => (key k).1) ?_
  simp only [ProbabilityMeasure.coe_mk, fun k => (key k).2]
  have hd : Tendsto (fun k => (a + b) ^ 2 * (s k * (a + b) + 1)) atTop atTop :=
    ((hs.atTop_mul_const (by positivity)).atTop_add tendsto_const_nhds).const_mul_atTop
      (by positivity)
  simpa using tendsto_const_nhds.div_atTop hd

/-- `sin t = 2ⁿ sin(t/2ⁿ) ∏_{k < n} cos(t/2^{k+1})`, by `sin 2x = 2 sin x cos x`. -/
theorem sin_eq_two_pow_mul_sin_mul_prod_cos (t : ℝ) (n : ℕ) :
    Real.sin t = 2 ^ n * Real.sin (t / 2 ^ n) * ∏ k ∈ Finset.range n, Real.cos (t / 2 ^ (k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.prod_range_succ]
    have h : Real.sin (t / 2 ^ n) = 2 * Real.sin (t / 2 ^ (n + 1)) * Real.cos (t / 2 ^ (n + 1)) := by
      rw [← Real.sin_two_mul]; congr 1; rw [pow_succ]; field_simp
    rw [h, pow_succ]
    ring

/-- **The infinite product of cosines**: `∏_{k < n} cos(t/2^{k+1}) → sin t/t` for `t ≠ 0`. -/
theorem tendsto_prod_cos_div_two_pow {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, Real.cos (t / 2 ^ (k + 1))) atTop
      (𝓝 (Real.sin t / t)) := by
  have h2 : Tendsto (fun n : ℕ => t / 2 ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  -- `sin x / x → 1` as `x → 0`
  have hs : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using Real.hasDerivAt_sin 0 |>.tendsto_slope_zero
  have h2' : Tendsto (fun n : ℕ => t / 2 ^ n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall fun n => div_ne_zero ht (by positivity)⟩
  have hq := (hs.comp h2').const_mul t
  rw [mul_one] at hq
  have hq' : Tendsto (fun n : ℕ => 2 ^ n * Real.sin (t / 2 ^ n)) atTop (𝓝 t) := by
    refine hq.congr fun n => ?_
    simp only [Function.comp_apply]
    field_simp
  have hlim := (tendsto_const_nhds (x := Real.sin t)).div hq' ht
  refine hlim.congr' ?_
  have hsm : ∀ᶠ n : ℕ in atTop, |t / 2 ^ n| < π := by
    have h := h2.abs
    rw [abs_zero] at h
    exact h.eventually (gt_mem_nhds Real.pi_pos)
  filter_upwards [hsm] with n hn
  have hx : t / 2 ^ n ≠ 0 := div_ne_zero ht (by positivity)
  have hsin : Real.sin (t / 2 ^ n) ≠ 0 := by
    rcases lt_or_gt_of_ne hx with h | h
    · have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.2 h) (by rw [abs_of_neg h] at hn; exact hn)
      rw [Real.sin_neg] at this; linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi h (by rwa [abs_of_pos h] at hn)).ne'
  simp only [Pi.div_apply]
  rw [sin_eq_two_pow_mul_sin_mul_prod_cos t n]
  field_simp

/-- **Viète's formula**: `2/π = ∏_{k ≥ 0} cos(π/2^{k+2})`, the product of cosines at `t = π/2`. -/
theorem tendsto_prod_cos_pi_div_two_pow :
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, Real.cos (π / 2 ^ (k + 2))) atTop (𝓝 (2 / π)) := by
  have h := tendsto_prod_cos_div_two_pow (t := π / 2) (by positivity)
  rw [Real.sin_pi_div_two] at h
  rw [show (2 : ℝ) / π = 1 / (π / 2) by field_simp]
  refine h.congr fun n => Finset.prod_congr rfl fun k _ => ?_
  congr 1
  rw [pow_succ]
  field_simp
  ring

/-- The characteristic function of a symmetric sign `±1`: `E e^{isε} = cos s`. -/
theorem charFun_rademacher (s : ℝ) :
    charFun ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) s =
      Real.cos s := by
  rw [charFun_apply_real, integral_add_measure (Integrable.smul_measure (integrable_dirac (by simp))
      (by simp)) (Integrable.smul_measure (integrable_dirac (by simp)) (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    Complex.ofReal_cos, Complex.cos]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Complex.real_smul]
  push_cast
  ring_nf

/-- The characteristic function of the uniform law on `(−1, 1)`: `E e^{itU} = sin t/t`, `t ≠ 0`. -/
theorem charFun_uniform_Ioc {t : ℝ} (ht : t ≠ 0) :
    charFun ((2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Ioc (-1) 1)) t =
      ((Real.sin t / t : ℝ) : ℂ) := by
  have hc : (t : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast ht) I_ne_zero
  rw [charFun_apply_real, integral_smul_measure, ← intervalIntegral.integral_of_le (by norm_num)]
  simp only [show ∀ x : ℝ, (t : ℂ) * x * I = (t * I) * x from fun x => by ring]
  rw [integral_exp_mul_complex hc]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_sin]
  rw [Complex.sin]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **Random binary digits give the uniform law**: for independent signs `εᵢ = ±1` with probability
`1/2` each, `∑_{i < n} εᵢ/2^{i+1}` tends in law to the uniform law on `(−1, 1)`, the characteristic
functions `∏_{i < n} cos(t/2^{i+1})` tending to `sin t/t`. -/
theorem tendsto_map_sum_pi_rademacher_div_two_pow :
    Tendsto (β := ProbabilityMeasure ℝ) (fun n : ℕ => ⟨(Measure.pi fun i : Fin n =>
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)).map
          fun x => x / 2 ^ (i.val + 1)).map fun x => ∑ i, x i, by
          have : IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) +
              (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) := ⟨by
            simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
            rw [ENNReal.add_halves]⟩
          infer_instance⟩) atTop
      (𝓝 ⟨(2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Ioc (-1) 1), ⟨by
        simp only [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
          Real.volume_Ioc, smul_eq_mul]
        norm_num
        exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩⟩) := by
  have : IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) := ⟨by
    simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [ENNReal.add_halves]⟩
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_map_sum_pi_eq_prod, Finset.prod_apply]
  have e : ∀ n : ℕ, ∏ i : Fin n, charFun (((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)).map fun x => x / 2 ^ (i.val + 1)) t =
      ((∏ k ∈ Finset.range n, Real.cos (t / 2 ^ (k + 1)) : ℝ) : ℂ) := fun n => by
    rw [Fin.prod_univ_eq_prod_range (fun k => charFun (((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)).map fun x => x / 2 ^ (k + 1)) t), Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [show (fun x : ℝ => x / 2 ^ (k + 1)) = fun x => ((2 : ℝ) ^ (k + 1))⁻¹ * x from
      funext fun x => by ring, charFun_map_mul, charFun_rademacher]
    congr 2
    ring
  simp only [e]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
    norm_num
  rw [charFun_uniform_Ioc ht]
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_prod_cos_div_two_pow ht)

/-- `e^{−x−x²} ≤ 1 − x` for `0 ≤ x ≤ 1/2`, from `e^y ≥ 1 + y + y²/2`. -/
theorem exp_neg_add_sq_le_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    rexp (-(x + x ^ 2)) ≤ 1 - x := by
  have hy : 0 ≤ x + x ^ 2 := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hy
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _), mul_comm]
  have : 1 ≤ (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) := by
    nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0, mul_nonneg (mul_nonneg h0 h0)
      (mul_nonneg h0 h0)]
  calc 1 ≤ (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) := this
    _ ≤ (1 - x) * rexp (x + x ^ 2) := by gcongr; linarith

/-- **The birthday problem**: the probability `∏_{k < m} (1 − k/n)` that `m = ⌊c√n⌋` people have
distinct birthdays among `n` equally likely days tends to `e^{−c²/2}`; the product lies between
`e^{−∑(xₖ + xₖ²)}` and `e^{−∑ xₖ}`, `xₖ = k/n`, with `∑ xₖ = m(m − 1)/(2n) → c²/2` and
`∑ xₖ² ≤ m³/n² → 0`. -/
theorem tendsto_prod_one_sub_div_floor_mul_sqrt {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.range ⌊c * √(n : ℝ)⌋₊, (1 - (k : ℝ) / n)) atTop
      (𝓝 (rexp (-(c ^ 2 / 2)))) := by
  set m : ℕ → ℕ := fun n => ⌊c * √(n : ℝ)⌋₊
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => (m n : ℝ) / √(n : ℝ)) atTop (𝓝 c) := by
    have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc).comp hsq
    exact h
  have hinv : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hsq
  -- `S₁ = m(m − 1)/(2n) → c²/2`
  have hS1 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (m n), (k : ℝ) / n) atTop (𝓝 (c ^ 2 / 2)) := by
    have h := ((hq.pow 2).sub (hq.mul hinv)).div_const 2
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
    have hsn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    have hsum : (∑ k ∈ Finset.range (m n), (k : ℝ)) = (m n : ℝ) * (m n - 1) / 2 := by
      have := Finset.sum_range_id_mul_two (m n)
      rcases Nat.eq_zero_or_pos (m n) with h0 | h0
      · simp [h0]
      · have : (((∑ k ∈ Finset.range (m n), k) * 2 : ℕ) : ℝ) = ((m n * (m n - 1) : ℕ) : ℝ) := by
          rw [this]
        push_cast [Nat.cast_sub h0] at this
        linarith
    rw [hsum]
    field_simp
    rw [hsn]
    ring
  -- `S₂ ≤ m³/n² → 0`
  have hS2 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (m n), ((k : ℝ) / n) ^ 2) atTop (𝓝 0) := by
    have hb := (hq.pow 3).mul hinv
    rw [mul_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun n => Finset.sum_nonneg fun k _ => sq_nonneg _)
      ?_ hb
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
    have hsn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
    calc ∑ k ∈ Finset.range (m n), ((k : ℝ) / n) ^ 2 ≤ ∑ _k ∈ Finset.range (m n), ((m n : ℝ) / n) ^ 2 :=
          Finset.sum_le_sum fun k hk => by
            have : (k : ℝ) ≤ m n := by exact_mod_cast (Finset.mem_range.1 hk).le
            gcongr
      _ = ((m n : ℝ) / √(n : ℝ)) ^ 3 * (√(n : ℝ))⁻¹ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
          rw [show √(n : ℝ) ^ 4 = (√(n : ℝ) ^ 2) ^ 2 by ring, hsn]
  -- `m/n → 0`, so eventually `k/n ≤ 1/2` for `k < m`
  have hmn : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 0) := by
    have h := hq.mul hinv
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
    rw [mul_comm, ← div_eq_inv_mul, div_div, Real.mul_self_sqrt hn'.le]
  have hlo := (hS1.add hS2).neg.rexp
  have hhi := hS1.neg.rexp
  rw [add_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hmn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun k _ => (Real.exp_pos _).le) fun k hk => ?_
    have hk' : (k : ℝ) ≤ m n := by exact_mod_cast (Finset.mem_range.1 hk).le
    refine exp_neg_add_sq_le_one_sub (by positivity) ?_
    calc (k : ℝ) / n ≤ m n / n := by gcongr
      _ ≤ 1 / 2 := hn.le
  · filter_upwards [hmn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun k hk => ?_) fun k _ => ?_
    · have hk' : (k : ℝ) ≤ m n := by exact_mod_cast (Finset.mem_range.1 hk).le
      have : (k : ℝ) / n ≤ 1 / 2 := (div_le_div_of_nonneg_right hk' hn'.le).trans hn.le
      linarith
    · linarith [Real.add_one_le_exp (-((k : ℝ) / n))]

/-- **Chebyshev's weak law of large numbers, with its rate**: for `ν` with a second moment, mean
`m` and variance `σ² = Var ν`, `P(|(1/n) ∑_{i < n} xᵢ − m| ≥ ε) ≤ σ²/(n ε²)` under `ν^{⊗n}`, `n ≥ 1`,
`ε > 0`; the variance of the mean is `σ²/n` by independence of the coordinates. -/
theorem measureReal_pi_abs_mean_sub_ge_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => ν).real {x | ε ≤ |(n : ℝ)⁻¹ * ∑ i, x i - ∫ y, y ∂ν|} ≤
      variance id ν / (n * ε ^ 2) := by
  set μ := Measure.pi fun _ : Fin n => ν
  set X : (Fin n → ℝ) → ℝ := fun x => (n : ℝ)⁻¹ * ∑ i, x i
  have hcoord : ∀ i : Fin n, MemLp (fun x : Fin n → ℝ => x i) 2 μ := fun i =>
    hν.comp_measurePreserving (measurePreserving_eval (μ := fun _ : Fin n => ν) i)
  have hXm : MemLp X 2 μ := (memLp_finsetSum _ fun i _ => hcoord i).const_mul _
  have hmean : μ[X] = ∫ y, y ∂ν := by
    simp only [X]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hcoord i).integrable one_le_two]
    have hc : ∀ i : Fin n, ∫ x, x i ∂μ = ∫ y, y ∂ν := fun i =>
      integral_comp_eval (μ := fun _ : Fin n => ν) (i := i) (f := fun y : ℝ => y)
        aestronglyMeasurable_id
    simp only [hc]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hvar : variance X μ = variance id ν / n := by
    simp only [X]
    rw [variance_const_mul]
    have hind := iIndepFun_pi (μ := fun _ : Fin n => ν) (X := fun _ : Fin n => (id : ℝ → ℝ))
      (fun _ => aemeasurable_id)
    have hsum : variance (fun x : Fin n → ℝ => ∑ i, x i) μ = ∑ i : Fin n, variance id ν := by
      have h := IndepFun.variance_sum (μ := μ) (X := fun (i : Fin n) (x : Fin n → ℝ) => x i)
        (s := Finset.univ) (fun i _ => hcoord i) (fun i _ j _ hij => hind.indepFun hij)
      convert h using 2
      · ext x; simp
      · rename_i i _
        conv_lhs => rw [← (measurePreserving_eval (μ := fun _ : Fin n => ν) i).map_eq]
        rw [variance_map aemeasurable_id (measurable_pi_apply i).aemeasurable]
        rfl
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have h := meas_ge_le_variance_div_sq hXm hε
  rw [hmean, hvar] at h
  rw [measureReal_def]
  refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 h |>.trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))
    (sq_nonneg _))]
  rw [div_div]

/-- `∑_{j < n} 1/(j + 1)² ≤ 2`. -/
theorem sum_range_one_div_succ_sq_le_two (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  have key : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      push_cast at h1 ⊢
      linarith
  rcases n with _ | n
  · simp
  · have := key n
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- The geometric law has a second moment: `k ↦ k²` is integrable for `Geom(p)`, `p ≠ 0`. -/
theorem memLp_two_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    MemLp (fun k : ℕ => (k : ℝ)) 2 (geometricMeasure p) := by
  have hint : ∀ k : ℕ, Integrable (fun n : ℕ => (n.descFactorial k : ℝ)) (geometricMeasure p) :=
    fun k => (integrable_geometricMeasure_iff hp).2
      ((hasSum_descFactorial_geometricMeasure hp k).summable.congr fun n => by
        rw [Real.norm_natCast])
  have e : (fun n : ℕ => (n : ℝ) ^ 2) = fun n : ℕ => ((n.descFactorial 2 : ℕ) : ℝ) + n :=
    funext fun n => by
    rcases n with _ | n
    · simp
    · rw [Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast; ring
  rw [memLp_two_iff_integrable_sq (by fun_prop), e]
  exact (hint 2).add (by simpa using hint 1)

/-- The variance of the coupon collector's time: `Var T ≤ 2n²`, as `Var Gᵢ = (1 − pᵢ)/pᵢ² ≤ n²/(n − i)²`
and `∑ 1/j² ≤ 2`. -/
theorem variance_coupon_collector_le (n : ℕ) :
    variance (fun x : Fin n → ℕ => ∑ i, (1 + (x i : ℝ)))
      (Measure.pi fun i : Fin n => geometricMeasure (couponProb n i)) ≤ 2 * n ^ 2 := by
  have hp : ∀ i : Fin n, couponProb n i ≠ 0 := fun i h => by
    have h' := congrArg Subtype.val h
    simp only [couponProb, Set.Icc.coe_zero] at h'
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.2)
    have hi : (i : ℝ) < n := by exact_mod_cast i.2
    rw [div_eq_zero_iff] at h'
    rcases h' with h' | h' <;> linarith
  have hY : ∀ i : Fin n, MemLp (fun x : Fin n → ℕ => 1 + (x i : ℝ)) 2 (Measure.pi fun i : Fin n => geometricMeasure (couponProb n i)) := fun i =>
    (memLp_const 1).add ((memLp_two_geometricMeasure (hp i)).comp_measurePreserving
      (measurePreserving_eval (μ := fun i : Fin n => geometricMeasure (couponProb n i)) i))
  have hind := iIndepFun_pi (μ := fun i : Fin n => geometricMeasure (couponProb n i))
    (X := fun _ : Fin n => fun k : ℕ => 1 + (k : ℝ)) (fun _ => by fun_prop)
  have hsum := IndepFun.variance_sum
    (μ := Measure.pi fun i : Fin n => geometricMeasure (couponProb n i)) (X := fun (i : Fin n) (x : Fin n → ℕ) => 1 + (x i : ℝ))
    (s := Finset.univ) (fun i _ => hY i) (fun i _ j _ hij => hind.indepFun hij)
  have hvi : ∀ i : Fin n, variance (fun x : Fin n → ℕ => 1 + (x i : ℝ)) (Measure.pi fun i : Fin n => geometricMeasure (couponProb n i)) ≤
      (n : ℝ) ^ 2 / ((n - i : ℝ)) ^ 2 := fun i => by
    rw [variance_const_add (X := fun x : Fin n → ℕ => (x i : ℝ))
      ((measurable_of_countable _).comp (measurable_pi_apply i)).aestronglyMeasurable]
    have e : variance (fun x : Fin n → ℕ => (x i : ℝ)) (Measure.pi fun i : Fin n => geometricMeasure (couponProb n i)) =
        variance (fun k : ℕ => (k : ℝ)) (geometricMeasure (couponProb n i)) := by
      rw [← (measurePreserving_eval (μ := fun i : Fin n => geometricMeasure (couponProb n i))
        i).map_eq]
      have hYm : Measurable (Function.eval i : (Fin n → ℕ) → ℕ) := measurable_pi_apply i
      rw [variance_map (X := fun k : ℕ => (k : ℝ)) (Y := (Function.eval i : (Fin n → ℕ) → ℕ))
        (measurable_of_countable _).aemeasurable hYm.aemeasurable]
      rfl
    rw [e, variance_eq_sub (memLp_two_geometricMeasure (hp i))]
    have hv := (integral_id_geometricMeasure (hp i)).2
    simp only [Pi.pow_apply] at hv ⊢
    rw [hv]
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.2)
    have hi : (i : ℝ) < n := by exact_mod_cast i.2
    have hpv : ((couponProb n i : unitInterval) : ℝ) = ((n : ℝ) - i) / n := rfl
    rw [hpv]
    have hni : (0 : ℝ) < n - i := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    field_simp
    nlinarith [mul_nonneg this hni.le, sq_nonneg ((n : ℝ) - i)]
  calc variance (fun x : Fin n → ℕ => ∑ i, (1 + (x i : ℝ))) (Measure.pi fun i : Fin n => geometricMeasure (couponProb n i))
      = ∑ i : Fin n, variance (fun x : Fin n → ℕ => 1 + (x i : ℝ)) (Measure.pi fun i : Fin n => geometricMeasure (couponProb n i)) := by
        rw [← hsum]; congr 1; ext x; simp
    _ ≤ ∑ i : Fin n, (n : ℝ) ^ 2 / ((n - i : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ => hvi i
    _ = (n : ℝ) ^ 2 * ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (n : ℝ) ^ 2 / ((n - i : ℝ)) ^ 2), Finset.mul_sum,
          ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < n := Finset.mem_range.1 hj
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        have : ((j : ℝ) + 1) ≠ 0 := by positivity
        have : ((n : ℝ) - (n - 1 - j)) = j + 1 := by ring
        rw [this]
        field_simp
    _ ≤ (n : ℝ) ^ 2 * 2 := by gcongr; exact sum_range_one_div_succ_sq_le_two n
    _ = 2 * n ^ 2 := by ring

/-- **The coupon collector's time concentrates**: `P(|T − n Hₙ| ≥ ε n Hₙ) → 0`, `Hₙ = 1 + ⋯ + 1/n`,
by Chebyshev's inequality with `Var T ≤ 2n²`, the bound being `2/(ε² Hₙ²)`; so `T/(n Hₙ) → 1` in
probability. -/
theorem tendsto_measureReal_coupon_collector {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.pi fun i : Fin n => geometricMeasure (couponProb n i)).real
        {x | ε * (n * ∑ j ∈ Finset.range n, (1 : ℝ) / (j + 1)) ≤
          |∑ i, (1 + (x i : ℝ)) - n * ∑ j ∈ Finset.range n, (1 : ℝ) / (j + 1)|}) atTop (𝓝 0) := by
  have hH := tendsto_sum_range_one_div_nat_succ_atTop
  have hb : Tendsto (fun n : ℕ => 2 / (ε ^ 2 * (∑ j ∈ Finset.range n, (1 : ℝ) / (j + 1)) ^ 2))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_pow_atTop two_ne_zero).comp hH).const_mul_atTop
      (by positivity))
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ hb
  filter_upwards [eventually_gt_atTop 0] with n hn
  set μ := Measure.pi fun i : Fin n => geometricMeasure (couponProb n i)
  set H := ∑ j ∈ Finset.range n, (1 : ℝ) / (j + 1)
  have hH0 : 0 < H := Finset.sum_pos (fun j _ => by positivity) (Finset.nonempty_range_iff.2 hn.ne')
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < ε * (n * H) := by positivity
  have hp : ∀ i : Fin n, couponProb n i ≠ 0 := fun i h => by
    have h' := congrArg Subtype.val h
    simp only [couponProb, Set.Icc.coe_zero] at h'
    have hi : (i : ℝ) < n := by exact_mod_cast i.2
    rw [div_eq_zero_iff] at h'
    rcases h' with h' | h' <;> linarith
  have hT : MemLp (fun x : Fin n → ℕ => ∑ i, (1 + (x i : ℝ))) 2 μ :=
    memLp_finsetSum _ fun i _ => (memLp_const 1).add ((memLp_two_geometricMeasure (hp i)).comp_measurePreserving
      (measurePreserving_eval (μ := fun i : Fin n => geometricMeasure (couponProb n i)) i))
  have h := meas_ge_le_variance_div_sq hT hc
  rw [integral_coupon_collector] at h
  rw [measureReal_def]
  refine ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 h).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]
  calc variance _ μ / (ε * (n * H)) ^ 2 ≤ 2 * n ^ 2 / (ε * (n * H)) ^ 2 := by
        gcongr; exact variance_coupon_collector_le n
    _ = 2 / (ε ^ 2 * H ^ 2) := by field_simp

/-- The central binomial coefficient through the Stirling sequence `sₙ = n!/(√(2n) (n/e)ⁿ)`:
`√n · C(2n, n)/4ⁿ = s_{2n}/sₙ²`, `n ≥ 1`. -/
theorem sqrt_mul_choose_div_four_pow {n : ℕ} (hn : 0 < n) :
    √(n : ℝ) * ((2 * n).choose n : ℝ) / 4 ^ n =
      Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : ((2 * n).choose n : ℝ) * (n ! : ℝ) * (n ! : ℝ) = ((2 * n) ! : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this
    exact_mod_cast this
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have h2 : √(2 * (n : ℝ)) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
  have h4 : √(2 * ((2 * n : ℕ) : ℝ)) = 2 * √(n : ℝ) := by
    push_cast
    rw [show 2 * (2 * (n : ℝ)) = 2 ^ 2 * n by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have he : (0 : ℝ) < (n / rexp 1) := by positivity
  simp only [Stirling.stirlingSeq]
  rw [h4, ← hc]
  push_cast
  rw [show (2 * (n : ℝ) / rexp 1) ^ (2 * n) = 4 ^ n * ((n / rexp 1) ^ n) ^ 2 by
    rw [mul_div_assoc, mul_pow, pow_mul, pow_mul]; norm_num; ring]
  field_simp
  rw [h2, Real.sq_sqrt hn'.le]
  ring

/-- **The return probability of the simple random walk**: `P(S_{2n} = 0) = C(2n, n)/4ⁿ ~ 1/√(πn)`,
that is `√n · Bin(2n, 1/2){n} → 1/√π`, by Stirling's formula. -/
theorem tendsto_sqrt_mul_binomial_half_central :
    Tendsto (fun n : ℕ => √(n : ℝ) * (binomial (2 * n) ⟨1 / 2, by norm_num, by norm_num⟩).real {n})
      atTop (𝓝 (1 / √π)) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2 := hs.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have hlim := h2.div (hs.pow 2) (by positivity)
  rw [Real.sq_sqrt Real.pi_pos.le, show √π / π = 1 / √π by
    rw [div_eq_div_iff Real.pi_pos.ne' (Real.sqrt_pos.2 Real.pi_pos).ne', one_mul,
      Real.mul_self_sqrt Real.pi_pos.le]] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  show Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2 = _
  rw [← sqrt_mul_choose_div_four_pow hn, binomial_real_singleton, show 2 * n - n = n by omega]
  rw [mul_assoc _ ((1 / 2 : ℝ) ^ n), ← mul_pow, show (1 / 2 : ℝ) * (1 - 1 / 2) = (4 : ℝ)⁻¹ by norm_num,
    inv_pow]
  ring

/-- **The Poisson law at its centre**: `Po(n){n} = e^{−n} nⁿ/n! ~ 1/√(2πn)`, that is
`√n · Po(n){n} → 1/√(2π)`, as `e^{−n} nⁿ/n! = 1/(sₙ √(2n))` for the Stirling sequence `s`. -/
theorem tendsto_sqrt_mul_poissonMeasure_self :
    Tendsto (fun n : ℕ => √(n : ℝ) * (poissonMeasure (n : ℝ≥0)).real {n}) atTop
      (𝓝 (1 / √(2 * π))) := by
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).div (hs.const_mul √2) (by positivity)
  rw [show √2 * √π = √(2 * π) by rw [Real.sqrt_mul (by norm_num)]] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Pi.div_apply]
  rw [poissonMeasure_real_singleton, Stirling.stirlingSeq]
  simp only [NNReal.coe_natCast]
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have h2 : √(2 * (n : ℝ)) = √2 * √(n : ℝ) := Real.sqrt_mul (by norm_num) _
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [h2, div_pow, Real.exp_neg, ← Real.exp_nat_mul, mul_one]
  field_simp

/-- **The variance of the coupon collector's time**: `Var T = n² (1 + 1/4 + ⋯ + 1/n²) − n (1 + 1/2 + ⋯
+ 1/n)`, as `Var Gᵢ = (1 − pᵢ)/pᵢ² = n i/(n − i)²` for the independent stages. -/
theorem variance_coupon_collector (n : ℕ) :
    variance (fun x : Fin n → ℕ => ∑ i, (1 + (x i : ℝ)))
      (Measure.pi fun i : Fin n => geometricMeasure (couponProb n i)) =
      (n : ℝ) ^ 2 * ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 -
        n * ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) := by
  have hp : ∀ i : Fin n, couponProb n i ≠ 0 := fun i h => by
    have h' := congrArg Subtype.val h
    simp only [couponProb, Set.Icc.coe_zero] at h'
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.2)
    have hi : (i : ℝ) < n := by exact_mod_cast i.2
    rw [div_eq_zero_iff] at h'
    rcases h' with h' | h' <;> linarith
  have hY : ∀ i : Fin n, MemLp (fun x : Fin n → ℕ => 1 + (x i : ℝ)) 2 (Measure.pi fun i : Fin n => geometricMeasure (couponProb n i)) := fun i =>
    (memLp_const 1).add ((memLp_two_geometricMeasure (hp i)).comp_measurePreserving
      (measurePreserving_eval (μ := fun i : Fin n => geometricMeasure (couponProb n i)) i))
  have hind := iIndepFun_pi (μ := fun i : Fin n => geometricMeasure (couponProb n i))
    (X := fun _ : Fin n => fun k : ℕ => 1 + (k : ℝ)) (fun _ => by fun_prop)
  have hsum := IndepFun.variance_sum
    (μ := Measure.pi fun i : Fin n => geometricMeasure (couponProb n i)) (X := fun (i : Fin n) (x : Fin n → ℕ) => 1 + (x i : ℝ))
    (s := Finset.univ) (fun i _ => hY i) (fun i _ j _ hij => hind.indepFun hij)
  have hvi : ∀ i : Fin n, variance (fun x : Fin n → ℕ => 1 + (x i : ℝ)) (Measure.pi fun i : Fin n => geometricMeasure (couponProb n i)) =
      (n : ℝ) * i / ((n - i : ℝ)) ^ 2 := fun i => by
    rw [variance_const_add (X := fun x : Fin n → ℕ => (x i : ℝ))
      ((measurable_of_countable _).comp (measurable_pi_apply i)).aestronglyMeasurable]
    have e : variance (fun x : Fin n → ℕ => (x i : ℝ)) (Measure.pi fun i : Fin n => geometricMeasure (couponProb n i)) =
        variance (fun k : ℕ => (k : ℝ)) (geometricMeasure (couponProb n i)) := by
      rw [← (measurePreserving_eval (μ := fun i : Fin n => geometricMeasure (couponProb n i))
        i).map_eq]
      have hYm : Measurable (Function.eval i : (Fin n → ℕ) → ℕ) := measurable_pi_apply i
      rw [variance_map (X := fun k : ℕ => (k : ℝ)) (Y := (Function.eval i : (Fin n → ℕ) → ℕ))
        (measurable_of_countable _).aemeasurable hYm.aemeasurable]
      rfl
    rw [e, variance_eq_sub (memLp_two_geometricMeasure (hp i))]
    have hv := (integral_id_geometricMeasure (hp i)).2
    simp only [Pi.pow_apply] at hv ⊢
    rw [hv]
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt i.2)
    have hi : (i : ℝ) < n := by exact_mod_cast i.2
    have hpv : ((couponProb n i : unitInterval) : ℝ) = ((n : ℝ) - i) / n := rfl
    rw [hpv]
    have hni : (0 : ℝ) < n - i := by linarith
    field_simp
    ring
  calc variance (fun x : Fin n → ℕ => ∑ i, (1 + (x i : ℝ))) (Measure.pi fun i : Fin n => geometricMeasure (couponProb n i))
      = ∑ i : Fin n, variance (fun x : Fin n → ℕ => 1 + (x i : ℝ)) (Measure.pi fun i : Fin n => geometricMeasure (couponProb n i)) := by
        rw [← hsum]; congr 1; ext x; simp
    _ = ∑ i : Fin n, (n : ℝ) * i / ((n - i : ℝ)) ^ 2 := Finset.sum_congr rfl fun i _ => hvi i
    _ = ∑ j ∈ Finset.range n, ((n : ℝ) ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) - n * (1 / ((j : ℝ) + 1))) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (n : ℝ) * i / ((n - i : ℝ)) ^ 2),
          ← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j < n := Finset.mem_range.1 hj
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        have : ((j : ℝ) + 1) ≠ 0 := by positivity
        have : ((n : ℝ) - (n - 1 - j)) = j + 1 := by ring
        rw [this]
        field_simp
        ring
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]

/-- `n(n − 1)⋯(n − m + 1) = ∏_{k < m} (n − k)` in `ℝ`, the factors past `n` included. -/
theorem cast_descFactorial_eq_prod (n m : ℕ) :
    (n.descFactorial m : ℝ) = ∏ k ∈ Finset.range m, ((n : ℝ) - k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, Finset.prod_range_succ]
    rcases le_or_gt m n with h | h
    · rw [ih, Nat.cast_sub h, mul_comm]
    · have h0 : (n.descFactorial m : ℝ) = 0 := by
        rw [Nat.descFactorial_eq_zero_iff_lt.2 h, Nat.cast_zero]
      rw [h0, ← ih, h0, mul_zero, zero_mul]

/-- **The birthday count**: of the `nᵐ` assignments of `n` days to `m` people, the proportion with
all birthdays distinct is `∏_{k < m} (1 − k/n)`, by counting the embeddings `Fin m ↪ Fin n`. -/
theorem card_embedding_fin_div_pow (m : ℕ) {n : ℕ} (hn : 0 < n) :
    (Fintype.card (Fin m ↪ Fin n) : ℝ) / n ^ m = ∏ k ∈ Finset.range m, (1 - k / (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, cast_descFactorial_eq_prod]
  rw [show (n : ℝ) ^ m = ∏ _k ∈ Finset.range m, (n : ℝ) by simp, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  field_simp

/-- **The birthday problem**: among `23` people with birthdays independent and uniform on `365`
days, two share a birthday with probability more than `½`; for `22` people, less. -/
theorem prod_one_sub_div_365_lt_half :
    ∏ k ∈ Finset.range 23, (1 - k / (365 : ℝ)) < 1 / 2 ∧
      1 / 2 < ∏ k ∈ Finset.range 22, (1 - k / (365 : ℝ)) := by
  constructor <;> norm_num [Finset.prod_range_succ]


open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- **The coprime pairs by Möbius inversion**: the pairs `(a, b)` with `1 ≤ a, b ≤ n` and
`gcd(a, b) = 1` number `∑_{d ≤ n} μ(d) ⌊n/d⌋²`, as `∑_{d ∣ m} μ(d) = [m = 1]`. -/
theorem card_coprime_eq_sum_moebius (n : ℕ) :
    (#{p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n | Nat.Coprime p.1 p.2} : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, (μ d : ℝ) * ((n / d : ℕ) : ℝ) ^ 2 := by
  have hdiv : ∀ m : ℕ, (∑ d ∈ m.divisors, (μ d : ℝ)) = if m = 1 then 1 else 0 := fun m => by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f m) (coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [coe_mul_zeta_apply, one_apply] at h
    rw [← h]
    simp
  rw [Finset.card_filter]
  push_cast
  have hterm : ∀ p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n, (if Nat.Coprime p.1 p.2 then (1 : ℝ) else 0) =
      ∑ d ∈ Finset.Icc 1 n, if d ∣ p.1 ∧ d ∣ p.2 then (μ d : ℝ) else 0 := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    have hg : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left _ (by omega)
    rw [show (if Nat.Coprime p.1 p.2 then (1 : ℝ) else 0) = if Nat.gcd p.1 p.2 = 1 then 1 else 0 by
      simp only [Nat.coprime_iff_gcd_eq_one], ← hdiv]
    rw [← Finset.sum_filter]
    have : (Finset.Icc 1 n).filter (fun d => d ∣ p.1 ∧ d ∣ p.2) = (Nat.gcd p.1 p.2).divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨-, h⟩; exact ⟨h, hg.ne'⟩
      · rintro ⟨h, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega), Nat.le_of_dvd (by omega) h.1 |>.trans (by omega)⟩, h⟩
    rw [this]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  rw [Finset.filter_product (p := fun a => d ∣ a) (q := fun b => d ∣ b), Finset.card_product]
  have hI : (Finset.Icc 1 n).filter (fun a => d ∣ a) = (Finset.Ioc 0 n).filter (fun a => d ∣ a) := by
    congr 1
  rw [hI, Nat.Ioc_filter_dvd_card_eq_div]
  push_cast
  ring

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- `⌊n/d⌋/n → 1/d` as `n → ∞`, every `d` (`1/0 = 0`). -/
theorem tendsto_natDiv_div_self (d : ℕ) :
    Tendsto (fun n : ℕ => ((n / d : ℕ) : ℝ) / n) atTop (𝓝 (1 / (d : ℝ))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlow : Tendsto (fun n : ℕ => 1 / (d : ℝ) - 1 / n) atTop (𝓝 (1 / d)) := by
    have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := 1 / (d : ℝ))).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : (n : ℝ) < ((n / d : ℕ) + 1) * d := by
      have := Nat.lt_div_mul_add (a := n) hd
      exact_mod_cast (by nlinarith [this] : n < (n / d + 1) * d)
    rw [sub_le_iff_le_add, div_add_div _ _ hn'.ne' hn'.ne', div_le_div_iff₀ hd' (by positivity)]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_div_iff₀ hn' hd', one_mul]
    exact_mod_cast Nat.div_mul_le_self n d

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- **The density of the coprime pairs** before evaluating the constant: the proportion of the
pairs `(a, b) ∈ [1, n]²` with `gcd(a, b) = 1` tends to `∑_d μ(d)/d²`, by dominated convergence with
the bound `1/d²`. -/
theorem tendsto_card_coprime_div_sq :
    Tendsto (fun n : ℕ =>
        (#{p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n | Nat.Coprime p.1 p.2} : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2)) := by
  set F : ℕ → ℕ → ℝ := fun n d => (μ d : ℝ) * (((n / d : ℕ) : ℝ) / n) ^ 2
  have hF : ∀ n : ℕ, (#{p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n | Nat.Coprime p.1 p.2} : ℝ) /
      (n : ℝ) ^ 2 = ∑' d, F n d := fun n => by
    rw [card_coprime_eq_sum_moebius, Finset.sum_div, tsum_eq_sum (s := Finset.Icc 1 n)]
    · refine Finset.sum_congr rfl fun d _ => ?_
      simp only [F]; ring
    · intro d hd
      simp only [F]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hd
      rcases hd with h | h
      · have : d = 0 := by omega
        simp [this]
      · simp [Nat.div_eq_of_lt h]
  simp_rw [hF]
  have hg : ∀ d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2 = (μ d : ℝ) * (1 / (d : ℝ)) ^ 2 := fun d => by ring
  simp_rw [hg]
  refine tendsto_tsum_of_dominated_convergence (bound := fun d : ℕ => 1 / (d : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.2 one_lt_two)
    (fun d => ((tendsto_natDiv_div_self d).pow 2).const_mul _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn d
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have hq0 : 0 ≤ ((n / d : ℕ) : ℝ) / n := by positivity
  have hq : ((n / d : ℕ) : ℝ) / n ≤ 1 / d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [div_le_div_iff₀ hn' hd', one_mul]
    exact_mod_cast Nat.div_mul_le_self n d
  simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hq0]
  calc |(μ d : ℝ)| * (((n / d : ℕ) : ℝ) / n) ^ 2 ≤ 1 * (1 / (d : ℝ)) ^ 2 := by
        gcongr
    _ = 1 / (d : ℝ) ^ 2 := by ring

open scoped ArithmeticFunction.Moebius in
open ArithmeticFunction LSeries in
/-- **`∑_d μ(d)/d² = 6/π²`**: the Dirichlet series of `μ` at `2` is `1/ζ(2)`, and `ζ(2) = π²/6`. -/
theorem tsum_moebius_div_sq : ∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2 = 6 / π ^ 2 := by
  have h := LSeries_zeta_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [LSeries_zeta_eq_riemannZeta (by norm_num), riemannZeta_two] at h
  have hL : LSeries (fun n => ((μ n : ℤ) : ℂ)) 2 = ((∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [term_def]
    split_ifs with hn
    · simp [hn]
    · rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      push_cast
      ring
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h6 : ((∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ) = ((6 / π ^ 2 : ℝ) : ℂ) := by
    rw [← hL]
    push_cast
    field_simp
    linear_combination 6 * h
  exact_mod_cast h6

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- **Two random integers are coprime with probability `→ 6/π²`** (Cesàro): the proportion of the
pairs `(a, b) ∈ [1, n]²` with `gcd(a, b) = 1` tends to `6/π² = 1/ζ(2)`. -/
theorem tendsto_card_coprime_div_sq_six_div_pi_sq :
    Tendsto (fun n : ℕ =>
        (#{p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n | Nat.Coprime p.1 p.2} : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (6 / π ^ 2)) := by
  rw [← tsum_moebius_div_sq]
  exact tendsto_card_coprime_div_sq


open Finset in
/-- The pairs in `[1, n]²` with `gcd = d ≥ 1` are `d` times the coprime pairs in `[1, ⌊n/d⌋]²`. -/
theorem card_gcd_eq {n d : ℕ} (hd : 0 < d) :
    #{p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n | Nat.gcd p.1 p.2 = d} =
      #{p ∈ Finset.Icc 1 (n / d) ×ˢ Finset.Icc 1 (n / d) | Nat.Coprime p.1 p.2} := by
  refine card_bij' (fun p _ => (p.1 / d, p.2 / d)) (fun q _ => (d * q.1, d * q.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hg⟩ := hp
    have hd1 : d ∣ p.1 := hg ▸ Nat.gcd_dvd_left _ _
    have hd2 : d ∣ p.2 := hg ▸ Nat.gcd_dvd_right _ _
    refine ⟨⟨⟨?_, Nat.div_le_div_right h2⟩, ?_, Nat.div_le_div_right h4⟩, ?_⟩
    · exact (Nat.le_div_iff_mul_le hd).2 (by rw [one_mul]; exact Nat.le_of_dvd (by omega) hd1)
    · exact (Nat.le_div_iff_mul_le hd).2 (by rw [one_mul]; exact Nat.le_of_dvd (by omega) hd2)
    · exact Nat.coprime_div_gcd_div_gcd (hg ▸ hd) |> fun h => by rwa [hg] at h
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, hc⟩ := hq
    refine ⟨⟨⟨by nlinarith, ?_⟩, by nlinarith, ?_⟩, ?_⟩
    · exact (Nat.le_div_iff_mul_le hd).1 h2 |>.trans' (by rw [mul_comm])
    · exact (Nat.le_div_iff_mul_le hd).1 h4 |>.trans' (by rw [mul_comm])
    · rw [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]
  · intro p hp
    simp only [Finset.mem_filter] at hp
    have hd1 : d ∣ p.1 := hp.2 ▸ Nat.gcd_dvd_left _ _
    have hd2 : d ∣ p.2 := hp.2 ▸ Nat.gcd_dvd_right _ _
    simp [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
  · intro q _
    simp [Nat.mul_div_cancel_left _ hd]

open Finset in
/-- **The gcd of two random integers**: the proportion of the pairs `(a, b) ∈ [1, n]²` with
`gcd(a, b) = d` tends to `6/(π² d²)`, `d ≥ 1` — a law on `ℕ⁺`, as `∑ 1/d² = π²/6`. -/
theorem tendsto_card_gcd_eq_div_sq {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ =>
        (#{p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n | Nat.gcd p.1 p.2 = d} : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (6 / π ^ 2 * (1 / (d : ℝ)) ^ 2)) := by
  have h1 := tendsto_card_coprime_div_sq_six_div_pi_sq.comp (Nat.tendsto_div_const_atTop hd.ne')
  have h2 := (tendsto_natDiv_div_self d).pow 2
  refine (h1.mul h2).congr' ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  have hm : 0 < n / d := Nat.div_pos hn hd
  have hm' : ((n / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n : ℝ) ≠ 0 := by have : 0 < n := hd.trans_le hn; positivity
  simp only [Function.comp_apply]
  rw [card_gcd_eq hd]
  field_simp


open Finset in
/-- **Dirichlet's divisor sum**: `∑_{k ≤ n} τ(k) = ∑_{d ≤ n} ⌊n/d⌋`, each `d` dividing `⌊n/d⌋` of
the integers in `[1, n]`. -/
theorem sum_card_divisors_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, #k.divisors = ∑ d ∈ Finset.Icc 1 n, n / d := by
  have h : ∀ k ∈ Finset.Icc 1 n, #k.divisors = #{d ∈ Finset.Icc 1 n | d ∣ k} := fun k hk => by
    rw [Finset.mem_Icc] at hk
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hk.2⟩, h⟩
    · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
  rw [Finset.sum_congr rfl h]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.card_filter]
  have : (Finset.Icc 1 n).filter (fun k => d ∣ k) = (Finset.Ioc 0 n).filter (fun k => d ∣ k) := by
    congr 1
  rw [this, Nat.Ioc_filter_dvd_card_eq_div]

open Finset in
/-- **A random integer in `[1, n]` has about `log n` divisors**: `(1/n) ∑_{k ≤ n} τ(k) ~ log n`, as
`n(Hₙ − 1) ≤ ∑_{d ≤ n} ⌊n/d⌋ ≤ n Hₙ` and `Hₙ ~ log n`. -/
theorem tendsto_sum_card_divisors_div_mul_log :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (#k.divisors : ℝ)) / (n * Real.log n)) atTop
      (𝓝 1) := by
  have hH : ∀ m : ℕ, (harmonic m : ℝ) = ∑ d ∈ Finset.Icc 1 m, 1 / (d : ℝ) := fun m => by
    rw [harmonic_eq_sum_Icc]; push_cast; simp_rw [one_div]
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (#k.divisors : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, ((n / d : ℕ) : ℝ) := fun n => by
    exact_mod_cast sum_card_divisors_eq n
  have hup : ∀ n : ℕ, ∑ d ∈ Finset.Icc 1 n, ((n / d : ℕ) : ℝ) ≤ n * harmonic n := fun n => by
    rw [hH, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    rw [mul_one_div, le_div_iff₀ (by exact_mod_cast hd.1)]
    exact_mod_cast Nat.div_mul_le_self n d
  have hlow : ∀ n : ℕ, n * (harmonic n : ℝ) - n ≤ ∑ d ∈ Finset.Icc 1 n, ((n / d : ℕ) : ℝ) :=
    fun n => by
    have hc : ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) = n := by simp
    rw [hH, Finset.mul_sum, ← hc, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd.1
    have h1 : (n : ℝ) < ((n / d : ℕ) + 1) * d := by
      have := Nat.lt_div_mul_add (a := n) hd.1
      exact_mod_cast (by nlinarith [this] : n < (n / d + 1) * d)
    rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hd']
    linarith
  have hγ := Real.tendsto_harmonic_sub_log
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- `Hₙ / log n → 1` and `(Hₙ − 1)/log n → 1`
  have hr : ∀ c : ℝ, Tendsto (fun n : ℕ => ((harmonic n : ℝ) - c) / Real.log n) atTop (𝓝 1) := by
    intro c
    have h0 : Tendsto (fun n : ℕ => ((harmonic n : ℝ) - Real.log n - c) / Real.log n) atTop (𝓝 0) :=
      ((hγ.sub_const c).div_atTop hlog)
    refine (h0.add_const 1).congr' ?_ |> fun h => by simpa using h
    filter_upwards [eventually_gt_atTop 1] with n hn
    have : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    field_simp
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hr 1) (by simpa using hr 0) ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hn' : (0 : ℝ) < n := by positivity
    rw [hsum, div_le_div_iff₀ hl (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (hlow n) hl.le]
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hn' : (0 : ℝ) < n := by positivity
    rw [hsum, div_le_div_iff₀ (by positivity) hl]
    nlinarith [mul_le_mul_of_nonneg_right (hup n) hl.le]

open Finset in
/-- The pairs `(a, b) ∈ [1, n]²` with `ab ≤ n` and `a ≤ t` number `∑_{a ≤ t} ⌊n/a⌋`, `t ≤ n`. -/
theorem card_mul_le_fst_le {n t : ℕ} (ht : t ≤ n) :
    #{p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n | p.1 * p.2 ≤ n ∧ p.1 ≤ t} =
      ∑ a ∈ Finset.Icc 1 t, n / a := by
  rw [Finset.card_filter, Finset.sum_product]
  have hrow : ∀ a ∈ Finset.Icc 1 n, (∑ b ∈ Finset.Icc 1 n, if a * b ≤ n ∧ a ≤ t then 1 else 0) =
      if a ≤ t then n / a else 0 := fun a ha => by
    have ha1 := (Finset.mem_Icc.1 ha).1
    split_ifs with hat
    · simp only [hat, and_true]
      rw [← Finset.card_filter]
      have : (Finset.Icc 1 n).filter (fun b => a * b ≤ n) = Finset.Icc 1 (n / a) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hb1, -⟩, hb⟩
          exact ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [mul_comm a b])⟩
        · rintro ⟨hb1, hb⟩
          have := (Nat.le_div_iff_mul_le (by omega)).1 hb
          refine ⟨⟨hb1, ?_⟩, by linarith [mul_comm a b]⟩
          exact hb.trans (Nat.div_le_self n a)
      rw [this, Nat.card_Icc, Nat.add_sub_cancel]
    · simp [hat]
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_filter]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

open Finset in
/-- **Dirichlet's hyperbola method**: `∑_{d ≤ n} ⌊n/d⌋ + s² = 2 ∑_{d ≤ s} ⌊n/d⌋`, `s = ⌊√n⌋`, the
pairs `ab ≤ n` having `a ≤ s` or `b ≤ s`, and both for the `s²` pairs in `[1, s]²`. -/
theorem sum_div_add_sqrt_sq_eq (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, n / d + Nat.sqrt n ^ 2 = 2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt n), n / d := by
  set s := Nat.sqrt n with hs
  have hsn : s ≤ n := Nat.sqrt_le_self n
  have hs2 : s * s ≤ n := Nat.sqrt_le n
  have hs3 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  set P := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ => p.1 * p.2 ≤ n with hP
  have hall : #P = ∑ d ∈ Finset.Icc 1 n, n / d := by
    rw [← card_mul_le_fst_le le_rfl, hP]
    congr 1
    refine Finset.filter_congr fun p hp => ?_
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    constructor
    · intro h; exact ⟨h, hp.1.2⟩
    · intro h; exact h.1
  have hA : #(P.filter fun p => p.1 ≤ s) = ∑ d ∈ Finset.Icc 1 s, n / d := by
    rw [← card_mul_le_fst_le hsn, hP, Finset.filter_filter]
  have hB : #(P.filter fun p => p.2 ≤ s) = ∑ d ∈ Finset.Icc 1 s, n / d := by
    rw [← hA]
    refine Finset.card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p _ q _ h => by
      simpa using congrArg Prod.swap h) (fun q hq => ⟨q.swap, ?_, by simp⟩)
    · simp only [hP, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [Prod.fst_swap, Prod.snd_swap, mul_comm]; exact hp.1.2⟩,
        hp.2⟩
    · simp only [hP, Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨hq.1.1.2, hq.1.1.1⟩, by rw [Prod.fst_swap, Prod.snd_swap, mul_comm]; exact hq.1.2⟩,
        hq.2⟩
  have hAB : #((P.filter fun p => p.1 ≤ s) ∩ P.filter fun p => p.2 ≤ s) = s ^ 2 := by
    have : ((P.filter fun p => p.1 ≤ s) ∩ P.filter fun p => p.2 ≤ s) =
        Finset.Icc 1 s ×ˢ Finset.Icc 1 s := by
      ext p
      simp only [hP, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨⟨⟨h1, -⟩, h2, -⟩, -⟩, h3⟩, -, h4⟩
        exact ⟨⟨h1, h3⟩, h2, h4⟩
      · rintro ⟨⟨h1, h3⟩, h2, h4⟩
        have hab : p.1 * p.2 ≤ n := (Nat.mul_le_mul h3 h4).trans hs2
        exact ⟨⟨⟨⟨⟨h1, h3.trans hsn⟩, h2, h4.trans hsn⟩, hab⟩, h3⟩,
          ⟨⟨⟨h1, h3.trans hsn⟩, h2, h4.trans hsn⟩, hab⟩, h4⟩
    rw [this, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]
  have hU : (P.filter fun p => p.1 ≤ s) ∪ P.filter fun p => p.2 ≤ s = P := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_contra hcon
      push Not at hcon
      have h1 := hcon.1 h
      have h2 := hcon.2 h
      simp only [hP, Finset.mem_filter] at h
      have : (s + 1) * (s + 1) ≤ p.1 * p.2 := Nat.mul_le_mul h1 h2
      omega
  have := Finset.card_union_add_card_inter (P.filter fun p => p.1 ≤ s) (P.filter fun p => p.2 ≤ s)
  rw [hU, hall, hA, hB, hAB] at this
  omega

open Finset in
/-- **Dirichlet's divisor problem**: `∑_{k ≤ n} τ(k) = n log n + (2γ − 1) n + O(√n)`, precisely
within `11√n`, by the hyperbola method `∑_{k ≤ n} τ(k) = 2 ∑_{d ≤ √n} ⌊n/d⌋ − ⌊√n⌋²` and
`γ < H_s − log s < γ + 1/s`. -/
theorem abs_sum_card_divisors_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |∑ k ∈ Finset.Icc 1 n, (#k.divisors : ℝ) -
      (n * Real.log n + (2 * eulerMascheroniConstant - 1) * n)| ≤ 11 * √(n : ℝ) := by
  set s := Nat.sqrt n with hs
  have hs1 : 1 ≤ s := Nat.le_sqrt.2 (by simpa using hn)
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs2 : (s : ℝ) * s ≤ n := by exact_mod_cast Nat.sqrt_le n
  have hs3 : (n : ℝ) < (s + 1) * (s + 1) := by exact_mod_cast Nat.lt_succ_sqrt n
  have hsq : (s : ℝ) ≤ √(n : ℝ) := Real.nat_sqrt_le_real_sqrt
  have hsq' : √(n : ℝ) < s + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  -- the hyperbola method
  have hD : ∑ k ∈ Finset.Icc 1 n, (#k.divisors : ℝ) =
      2 * ∑ d ∈ Finset.Icc 1 s, ((n / d : ℕ) : ℝ) - (s : ℝ) ^ 2 := by
    have h1 := sum_card_divisors_eq n
    have h2 := sum_div_add_sqrt_sq_eq n
    rw [← hs] at h2
    have h3 : (∑ k ∈ Finset.Icc 1 n, #k.divisors : ℕ) + s ^ 2 =
        2 * ∑ d ∈ Finset.Icc 1 s, n / d := by rw [h1]; exact h2
    have h4 : ((∑ k ∈ Finset.Icc 1 n, #k.divisors : ℕ) : ℝ) + (s : ℝ) ^ 2 =
        2 * ∑ d ∈ Finset.Icc 1 s, ((n / d : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    linarith
  -- `n H_s − s ≤ ∑_{d ≤ s} ⌊n/d⌋ ≤ n H_s`
  have hH : (harmonic s : ℝ) = ∑ d ∈ Finset.Icc 1 s, 1 / (d : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp_rw [one_div]
  have hup : ∑ d ∈ Finset.Icc 1 s, ((n / d : ℕ) : ℝ) ≤ n * harmonic s := by
    rw [hH, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [mul_one_div]; exact Nat.cast_div_le
  have hlow : n * (harmonic s : ℝ) - s ≤ ∑ d ∈ Finset.Icc 1 s, ((n / d : ℕ) : ℝ) := by
    rw [hH, Finset.mul_sum]
    have : (s : ℝ) = ∑ d ∈ Finset.Icc 1 s, (1 : ℝ) := by simp
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd0 : 0 < d := (Finset.mem_Icc.1 hd).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have h := Nat.lt_div_mul_add (a := n) hd0
    have h' : (n : ℝ) < ((n / d : ℕ) : ℝ) * d + d := by exact_mod_cast h
    rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hdR]
    nlinarith
  -- `γ < H_s − log s < γ + 1/s`
  have hγ1 : eulerMascheroniConstant < harmonic s - Real.log s := by
    have := eulerMascheroniConstant_lt_eulerMascheroniSeq' s
    simpa only [eulerMascheroniSeq', show s ≠ 0 by omega, ↓reduceIte] using this
  have hγ2 : (harmonic s : ℝ) - Real.log (s + 1) < eulerMascheroniConstant :=
    eulerMascheroniSeq_lt_eulerMascheroniConstant s
  have hlog1 : Real.log (s + 1) - Real.log s ≤ 1 / s := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < ((s : ℝ) + 1) / s)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have : ((s : ℝ) + 1) / s - 1 = 1 / s := by field_simp; ring
    linarith
  -- `log s ≤ (log n)/2 < log s + 1/s`
  have hlogn : Real.log √(n : ℝ) = Real.log n / 2 := Real.log_sqrt (by positivity)
  have hl1 : Real.log s ≤ Real.log n / 2 := by
    rw [← hlogn]; exact Real.log_le_log (by positivity) hsq
  have hl2 : Real.log n / 2 < Real.log (s + 1) := by
    rw [← hlogn]; exact Real.log_lt_log (by positivity) hsq'
  -- `n/s ≤ 4s`
  have hns : (n : ℝ) / s ≤ 4 * s := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hsn : (s : ℝ) ≤ √(n : ℝ) := hsq
  have h1n : (1 : ℝ) ≤ √(n : ℝ) := by rw [Real.one_le_sqrt]; exact hnR
  rw [hD, abs_le]
  have hnpos : (0 : ℝ) < n := by linarith
  have hspos : (0 : ℝ) < s := by linarith
  -- the errors, in terms of `n/s`
  have hA : (n : ℝ) * (harmonic s - Real.log s - eulerMascheroniConstant) ≤ n / s := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) hnpos.le
  have hA0 : 0 ≤ (n : ℝ) * (harmonic s - Real.log s - eulerMascheroniConstant) :=
    mul_nonneg hnpos.le (by linarith)
  have hB : (n : ℝ) * (Real.log n / 2 - Real.log s) ≤ n / s := by
    have h : Real.log n / 2 - Real.log s ≤ 1 / s := by linarith
    have := mul_le_mul_of_nonneg_left h hnpos.le
    rwa [mul_one_div] at this
  have hB0 : 0 ≤ (n : ℝ) * (Real.log n / 2 - Real.log s) := mul_nonneg hnpos.le (by linarith)
  have e1 : (n : ℝ) * (harmonic s - Real.log s - eulerMascheroniConstant) =
      n * harmonic s - n * Real.log s - n * eulerMascheroniConstant := by ring
  have e2 : (n : ℝ) * (Real.log n / 2 - Real.log s) = n * Real.log n / 2 - n * Real.log s := by ring
  have e3 : (2 * eulerMascheroniConstant - 1) * (n : ℝ) = 2 * (n * eulerMascheroniConstant) - n := by
    ring
  have e4 : (n : ℝ) < (s : ℝ) ^ 2 + 2 * s + 1 := by nlinarith
  have e5 : (s : ℝ) ^ 2 ≤ n := by nlinarith
  rw [e1] at hA hA0
  rw [e2] at hB hB0
  rw [e3]
  constructor <;> linarith

open Finset in
/-- **`(1/n) ∑_{k ≤ n} τ(k) − log n → 2γ − 1`**. -/
theorem tendsto_sum_card_divisors_div_sub_log :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (#k.divisors : ℝ)) / n - Real.log n) atTop
      (𝓝 (2 * eulerMascheroniConstant - 1)) := by
  have hlim : Tendsto (fun n : ℕ => 11 / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h0 : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (#k.divisors : ℝ)) / n - Real.log n -
      (2 * eulerMascheroniConstant - 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
    have h := abs_sum_card_divisors_sub_le hn
    rw [Real.norm_eq_abs, show (∑ k ∈ Finset.Icc 1 n, (#k.divisors : ℝ)) / n - Real.log n -
      (2 * eulerMascheroniConstant - 1) = (∑ k ∈ Finset.Icc 1 n, (#k.divisors : ℝ) -
        (n * Real.log n + (2 * eulerMascheroniConstant - 1) * n)) / n by field_simp; ring,
      abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    calc _ ≤ 11 * √(n : ℝ) := h
      _ = 11 / √(n : ℝ) * n := by
          rw [div_mul_eq_mul_div, eq_div_iff hsq.ne', mul_assoc, Real.mul_self_sqrt hn0.le]
  simpa using h0.add_const (2 * eulerMascheroniConstant - 1)


open Finset in
/-- The coprime pairs in `[1, n]²` number `2 ∑_{k ≤ n} φ(k) − 1`, `n ≥ 1`: those with `a ≤ b` are
`∑_b φ(b)`, as many have `b ≤ a`, and the two sets share only `(1, 1)`. -/
theorem card_coprime_add_one_eq (n : ℕ) (hn : 1 ≤ n) :
    #{p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n | Nat.Coprime p.1 p.2} + 1 =
      2 * ∑ k ∈ Finset.Icc 1 n, Nat.totient k := by
  set B := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  set L := B.filter fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2
  set U := B.filter fun p : ℕ × ℕ => p.2 ≤ p.1 ∧ Nat.Coprime p.1 p.2
  have hL : #L = ∑ k ∈ Finset.Icc 1 n, Nat.totient k := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_Icc] at hb
    rw [← Finset.card_filter, ← Nat.filter_coprime_Ico_eq_totient b 1]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, -⟩, h2, h3⟩; exact ⟨⟨h1, by omega⟩, h3.symm⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, by omega, h3.symm⟩
  have hU : #U = #L := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [U, L, B, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩
    · intro p hp
      simp only [U, L, B, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, hp.2.2.symm⟩
    · intro p _; rfl
    · intro p _; rfl
  have hunion : L ∪ U = B.filter fun p : ℕ × ℕ => Nat.Coprime p.1 p.2 := by
    ext p
    simp only [L, U, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h1, -, h2⟩ | ⟨h1, -, h2⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases le_total p.1 p.2 with h | h
      · exact Or.inl ⟨h1, h, h2⟩
      · exact Or.inr ⟨h1, h, h2⟩
  have hinter : L ∩ U = {(1, 1)} := by
    ext p
    simp only [L, U, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨⟨h1, -⟩, -⟩, h2, h3⟩, -, h4, -⟩
      have he : p.1 = p.2 := le_antisymm h2 h4
      have : p.1 = 1 := by
        have := h3; rw [← he, Nat.coprime_self] at this; exact this
      exact Prod.ext this (he ▸ this)
    · rintro rfl
      exact ⟨⟨⟨⟨le_rfl, hn⟩, le_rfl, hn⟩, le_rfl, Nat.coprime_one_left 1⟩,
        ⟨⟨le_rfl, hn⟩, le_rfl, hn⟩, le_rfl, Nat.coprime_one_left 1⟩
  have := Finset.card_union_add_card_inter L U
  rw [hunion, hinter, Finset.card_singleton, hU, hL] at this
  omega

open Finset in
/-- **The mean of Euler's totient**: `∑_{k ≤ n} φ(k) ~ 3n²/π²`, from Cesàro's density of the coprime
pairs and their count `2 ∑_{k ≤ n} φ(k) − 1`. -/
theorem tendsto_sum_totient_div_sq :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (Nat.totient k : ℝ)) / (n : ℝ) ^ 2) atTop
      (𝓝 (3 / π ^ 2)) := by
  have h := (tendsto_card_coprime_div_sq_six_div_pi_sq.add
    (tendsto_one_div_atTop_nhds_zero_nat.pow 2)).div_const 2
  rw [zero_pow two_ne_zero, add_zero, show 6 / π ^ 2 / 2 = 3 / π ^ 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hc := card_coprime_add_one_eq n hn
  have hc' : (#{p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n | Nat.Coprime p.1 p.2} : ℝ) + 1 =
      2 * ∑ k ∈ Finset.Icc 1 n, (Nat.totient k : ℝ) := by exact_mod_cast hc
  have hn' : (n : ℝ) ≠ 0 := by have : 0 < n := hn; positivity
  field_simp
  linarith


open scoped ArithmeticFunction.sigma in
open Finset ArithmeticFunction in
/-- `∑_{k ≤ n} σ(k) = ∑_{d ≤ n} d ⌊n/d⌋`: each `d` divides `⌊n/d⌋` of the integers in `[1, n]`. -/
theorem sum_sigma_one_eq_sum_mul_div (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (σ 1 k : ℝ) = ∑ d ∈ Finset.Icc 1 n, (d : ℝ) * (n / d : ℕ) := by
  have hk : ∀ k ∈ Finset.Icc 1 n, (σ 1 k : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, if d ∣ k then (d : ℝ) else 0 := fun k hk => by
    rw [Finset.mem_Icc] at hk
    rw [sigma_one_apply, Nat.cast_sum, ← Finset.sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hk.2⟩, h⟩
    · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
  rw [Finset.sum_congr rfl hk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have : (Finset.Icc 1 n).filter (fun k => d ∣ k) = (Finset.Ioc 0 n).filter (fun k => d ∣ k) := by
    congr 1
  rw [this, Nat.Ioc_filter_dvd_card_eq_div]

open scoped ArithmeticFunction.sigma in
open Finset ArithmeticFunction in
/-- **The divisor sums by the complementary divisor**: `∑_{k ≤ n} σ(k) = ∑_{m ≤ n} T(⌊n/m⌋)` with
`T(x) = x(x + 1)/2`: the pairs `(d, m)` with `dm ≤ n` contribute `d`. -/
theorem sum_sigma_one_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (σ 1 k : ℝ) =
      ∑ m ∈ Finset.Icc 1 n, ((n / m : ℕ) : ℝ) * ((n / m : ℕ) + 1) / 2 := by
  have h1 := sum_sigma_one_eq_sum_mul_div n
  -- `d ⌊n/d⌋ = ∑_{m ≤ n/d} d`, and exchange
  have h2 : ∑ d ∈ Finset.Icc 1 n, (d : ℝ) * (n / d : ℕ) =
      ∑ m ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 (n / m), (d : ℝ) := by
    have : ∀ d ∈ Finset.Icc 1 n, (d : ℝ) * (n / d : ℕ) = ∑ m ∈ Finset.Icc 1 (n / d), (d : ℝ) :=
      fun d _ => by simp [mul_comm]
    rw [Finset.sum_congr rfl this]
    refine Finset.sum_comm' fun d m => ?_
    simp only [Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have hd : 0 < d := h1
      have hm : m * d ≤ n := (Nat.le_div_iff_mul_le hd).1 h4
      exact ⟨⟨h1, (Nat.le_div_iff_mul_le h3).2 (by rw [mul_comm]; exact hm)⟩, h3,
        le_trans (Nat.le_mul_of_pos_right m hd) hm⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have hm : d * m ≤ n := (Nat.le_div_iff_mul_le (by omega)).1 h2
      exact ⟨⟨h1, le_trans (Nat.le_mul_of_pos_right d (by omega)) hm⟩, h3,
        (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hm)⟩
  rw [h1, h2]
  refine Finset.sum_congr rfl fun m _ => ?_
  -- Gauss's sum
  have hg : ∀ x : ℕ, ∑ d ∈ Finset.Icc 1 x, (d : ℝ) = (x : ℝ) * (x + 1) / 2 := fun x => by
    induction x with
    | zero => simp
    | succ x ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  exact hg _

open scoped ArithmeticFunction.sigma in
open Finset ArithmeticFunction in
/-- **The mean of the divisor sum**: `∑_{k ≤ n} σ(k) ~ π² n²/12`, by dominated convergence with the
bound `1/m²` and `∑ 1/m² = π²/6`. -/
theorem tendsto_sum_sigma_one_div_sq :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (σ 1 k : ℝ)) / (n : ℝ) ^ 2) atTop
      (𝓝 (π ^ 2 / 12)) := by
  set F : ℕ → ℕ → ℝ := fun n m => ((n / m : ℕ) : ℝ) / n * ((((n / m : ℕ) : ℝ) + 1) / n) / 2
  have hF : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (σ 1 k : ℝ)) / (n : ℝ) ^ 2 = ∑' m, F n m := fun n => by
    rw [sum_sigma_one_eq, Finset.sum_div, tsum_eq_sum (s := Finset.Icc 1 n)]
    · refine Finset.sum_congr rfl fun m _ => ?_
      simp only [F]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : (n : ℝ) ≠ 0 := by positivity
        field_simp
    · intro m hm
      simp only [F]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
      rcases hm with h | h
      · have : m = 0 := by omega
        simp [this]
      · simp [Nat.div_eq_of_lt h]
  simp_rw [hF]
  have hz : ∑' m : ℕ, (1 / (m : ℝ)) * (1 / (m : ℝ)) / 2 = π ^ 2 / 12 := by
    have h := (hasSum_zeta_two.div_const 2).tsum_eq
    rw [show π ^ 2 / 6 / 2 = π ^ 2 / 12 by ring] at h
    rw [← h]
    exact tsum_congr fun m => by ring
  rw [← hz]
  refine tendsto_tsum_of_dominated_convergence (bound := fun m : ℕ => 1 / (m : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.2 one_lt_two) (fun m => ?_) ?_
  · have h1 := tendsto_natDiv_div_self m
    have h2 : Tendsto (fun n : ℕ => (((n / m : ℕ) : ℝ) + 1) / n) atTop (𝓝 (1 / m)) := by
      have := h1.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [add_div]
    exact ((h1.mul h2).div_const 2)
  · filter_upwards [eventually_ge_atTop 1] with n hn m
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hq0 : 0 ≤ ((n / m : ℕ) : ℝ) / n := by positivity
    simp only [F, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rcases lt_or_ge n m with hnm | hnm
    · simp [Nat.div_eq_of_lt hnm]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hq : ((n / m : ℕ) : ℝ) / n ≤ 1 / m := by
      rw [div_le_div_iff₀ hn' hm', one_mul]
      exact_mod_cast Nat.div_mul_le_self n m
    have hq' : (((n / m : ℕ) : ℝ) + 1) / n ≤ 2 / m := by
      rw [add_div]
      have : 1 / (n : ℝ) ≤ 1 / m := one_div_le_one_div_of_le hm' (by exact_mod_cast hnm)
      have h2m : (2 : ℝ) / m = 1 / m + 1 / m := by ring
      linarith
    calc ((n / m : ℕ) : ℝ) / n * ((((n / m : ℕ) : ℝ) + 1) / n) / 2 ≤ (1 / m) * (2 / m) / 2 := by
          gcongr
      _ = 1 / (m : ℝ) ^ 2 := by field_simp

open scoped ArithmeticFunction.sigma in
open Finset ArithmeticFunction in
/-- `σ(k)/k = ∑_{d ∣ k} 1/d`, pairing `d` with `k/d`. -/
theorem sigma_one_div_eq_sum_divisors {k : ℕ} (hk : 0 < k) :
    (σ 1 k : ℝ) / k = ∑ d ∈ k.divisors, 1 / (d : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [sigma_one_apply, Nat.cast_sum, Finset.sum_div, ← Nat.sum_div_divisors k (fun d => (d : ℝ) / k)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdk := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  rw [Nat.cast_div hdk hdR.ne']
  field_simp

open scoped ArithmeticFunction.sigma in
open Finset ArithmeticFunction in
/-- `∑_{k ≤ n} σ(k)/k = ∑_{d ≤ n} ⌊n/d⌋/d`, each `d` dividing `⌊n/d⌋` of the `k ≤ n`. -/
theorem sum_sigma_one_div_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (σ 1 k : ℝ) / k = ∑ d ∈ Finset.Icc 1 n, ((n / d : ℕ) : ℝ) / d := by
  have hk : ∀ k ∈ Finset.Icc 1 n, (σ 1 k : ℝ) / k =
      ∑ d ∈ Finset.Icc 1 n, if d ∣ k then 1 / (d : ℝ) else 0 := fun k hk => by
    rw [Finset.mem_Icc] at hk
    rw [sigma_one_div_eq_sum_divisors (by omega), ← Finset.sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hk.2⟩, h⟩
    · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
  rw [Finset.sum_congr rfl hk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  congr 2
  have : (Finset.Icc 1 n).filter (fun k => d ∣ k) = (Finset.Ioc 0 n).filter (fun k => d ∣ k) := by
    congr 1
  rw [this, Nat.Ioc_filter_dvd_card_eq_div]

open scoped ArithmeticFunction.sigma in
open Finset ArithmeticFunction in
/-- **The mean of `σ(k)/k` is `π²/6`**: `(1/n) ∑_{k ≤ n} σ(k)/k → ζ(2)`, as
`(1/n) ∑_{d ≤ n} ⌊n/d⌋/d` lies within `Hₙ/n` of `∑_{d ≤ n} 1/d²`. -/
theorem tendsto_sum_sigma_one_div_div :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (σ 1 k : ℝ) / k) / n) atTop (𝓝 (π ^ 2 / 6)) := by
  -- `∑_{d ≤ n} 1/d² → π²/6`
  have hz : Tendsto (fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, 1 / (d : ℝ) ^ 2) atTop (𝓝 (π ^ 2 / 6)) := by
    have h := hasSum_zeta_two.tendsto_sum_nat
    refine (h.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      zero_add]
    rfl
  -- `Hₙ/n → 0`
  have hH : Tendsto (fun n : ℕ => (1 + Real.log n) / n) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have h' : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
      refine (h.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
      simp
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [add_div] using h1.add h'
  have hlow : Tendsto (fun n : ℕ => ∑ d ∈ Finset.Icc 1 n, 1 / (d : ℝ) ^ 2 - (1 + Real.log n) / n)
      atTop (𝓝 (π ^ 2 / 6)) := by simpa using hz.sub hH
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hz ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [sum_sigma_one_div_eq, le_div_iff₀ hn0, sub_mul, div_mul_cancel₀ _ hn0.ne', Finset.sum_mul]
    have hhar : ∑ d ∈ Finset.Icc 1 n, 1 / (d : ℝ) ≤ 1 + Real.log n := by
      have := harmonic_le_one_add_log n
      rw [harmonic_eq_sum_Icc] at this
      push_cast at this
      simpa [one_div] using this
    have : ∑ d ∈ Finset.Icc 1 n, 1 / (d : ℝ) ^ 2 * n - ∑ d ∈ Finset.Icc 1 n, 1 / (d : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 n, ((n / d : ℕ) : ℝ) / d := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd0 : 0 < d := (Finset.mem_Icc.1 hd).1
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
      have h := Nat.lt_div_mul_add (a := n) hd0
      have h' : (n : ℝ) < ((n / d : ℕ) : ℝ) * d + d := by exact_mod_cast h
      have e : 1 / (d : ℝ) ^ 2 * n - 1 / d = (n - d) / (d : ℝ) ^ 2 := by field_simp
      rw [e, div_le_div_iff₀ (by positivity) hdR]
      nlinarith
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [sum_sigma_one_div_eq, div_le_iff₀ hn0, Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdR : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Icc.1 hd).1
    have h : ((n / d : ℕ) : ℝ) ≤ n / d := Nat.cast_div_le
    rw [div_le_iff₀ hdR]
    calc ((n / d : ℕ) : ℝ) ≤ n / d := h
      _ = 1 / (d : ℝ) ^ 2 * n * d := by field_simp


/-- **The coupon collector's mean, to second order**: `E T/n − log n = Hₙ − log n → γ`, i.e.
`E T = n log n + γ n + o(n)`. -/
theorem tendsto_integral_coupon_collector_div_sub_log :
    Tendsto (fun n : ℕ => (∫ x, ∑ i, (1 + (x i : ℝ))
        ∂(Measure.pi fun i : Fin n => geometricMeasure (couponProb n i))) / n - Real.log n) atTop
      (𝓝 eulerMascheroniConstant) := by
  refine Real.tendsto_harmonic_sub_log.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by have : 0 < n := hn; positivity
  rw [integral_coupon_collector, mul_div_cancel_left₀ _ hn', harmonic]
  push_cast
  simp_rw [one_div]


/-- For `n = b² a` with `a` squarefree, `d² ∣ n` iff `d ∣ b`. -/
theorem sq_dvd_sq_mul_iff_dvd {a b d : ℕ} (hb : 0 < b) (ha : Squarefree a) :
    d ^ 2 ∣ b ^ 2 * a ↔ d ∣ b := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exfalso
      simp [ha.ne_zero, hb.ne'] at h
    obtain ⟨g, d', b', hg, hcop, rfl, rfl⟩ := Nat.exists_coprime' (m := d) (n := b) (Nat.gcd_pos_of_pos_left _ hd)
    have h' : d' ^ 2 ∣ b' ^ 2 * a := by
      have hg2 : 0 < g ^ 2 := by positivity
      have h2 : g ^ 2 * d' ^ 2 ∣ g ^ 2 * (b' ^ 2 * a) := by
        convert h using 1 <;> ring
      exact Nat.dvd_of_mul_dvd_mul_left hg2 h2
    have hc2 : Nat.Coprime (d' ^ 2) (b' ^ 2) := Nat.Coprime.pow 2 2 hcop
    have hda : d' ^ 2 ∣ a := hc2.dvd_of_dvd_mul_left h'
    have hu : IsUnit d' := ha d' (by rw [← sq]; exact hda)
    rw [Nat.isUnit_iff] at hu
    subst hu
    simp
  · rintro ⟨c, rfl⟩
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (dvd_mul_right d c) 2) a

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- **The squarefree indicator as a Möbius sum**: `∑_{d² ∣ n} μ(d) = [n squarefree]`, `n ≥ 1`. -/
theorem sum_moebius_sq_dvd {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors with d ^ 2 ∣ n, (μ d : ℝ) = if Squarefree n then 1 else 0 := by
  obtain ⟨a, b, ha, hb, rfl, hsq⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hset : (b ^ 2 * a).divisors.filter (fun d => d ^ 2 ∣ b ^ 2 * a) = b.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    rw [sq_dvd_sq_mul_iff_dvd hb hsq]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, hb.ne'⟩
    · rintro ⟨h, -⟩
      exact ⟨⟨h.trans ((dvd_pow_self b two_ne_zero).mul_right a), by positivity⟩, h⟩
  rw [hset]
  have hdiv : ∀ m : ℕ, (∑ d ∈ m.divisors, (μ d : ℝ)) = if m = 1 then 1 else 0 := fun m => by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f m) (coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [coe_mul_zeta_apply, one_apply] at h
    rw [← h]
    simp
  rw [hdiv]
  have hiff : b = 1 ↔ Squarefree (b ^ 2 * a) := by
    constructor
    · rintro rfl; simpa using hsq
    · intro h
      have := h b (by rw [← sq]; exact dvd_mul_right _ _)
      exact Nat.isUnit_iff.1 this
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · rfl

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- **The squarefree integers by Möbius inversion**: `#{k ≤ n squarefree} = ∑_{d ≤ n} μ(d) ⌊n/d²⌋`. -/
theorem card_squarefree_eq_sum_moebius (n : ℕ) :
    (#{k ∈ Finset.Icc 1 n | Squarefree k} : ℝ) = ∑ d ∈ Finset.Icc 1 n, (μ d : ℝ) * ((n / d ^ 2 : ℕ) : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  have hterm : ∀ k ∈ Finset.Icc 1 n, (if Squarefree k then (1 : ℝ) else 0) =
      ∑ d ∈ Finset.Icc 1 n, if d ^ 2 ∣ k then (μ d : ℝ) else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [← sum_moebius_sq_dvd (by omega : 0 < k), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h, -⟩, h2⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hk.2⟩, h2⟩
    · rintro ⟨-, h2⟩
      exact ⟨⟨(dvd_pow_self d two_ne_zero).trans h2, by omega⟩, h2⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hI : (Finset.Icc 1 n).filter (fun k => d ^ 2 ∣ k) =
      (Finset.Ioc 0 n).filter (fun k => d ^ 2 ∣ k) := by
    congr 1
  rw [hI, Nat.Ioc_filter_dvd_card_eq_div]

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- **A random integer is squarefree with probability `→ 6/π²`**: the proportion of the squarefree
integers in `[1, n]` tends to `∑_d μ(d)/d² = 1/ζ(2)`, by dominated convergence with the bound
`1/d²`. -/
theorem tendsto_card_squarefree_div :
    Tendsto (fun n : ℕ => (#{k ∈ Finset.Icc 1 n | Squarefree k} : ℝ) / n) atTop
      (𝓝 (6 / π ^ 2)) := by
  rw [← tsum_moebius_div_sq]
  set F : ℕ → ℕ → ℝ := fun n d => (μ d : ℝ) * (((n / d ^ 2 : ℕ) : ℝ) / n)
  have hF : ∀ n : ℕ, (#{k ∈ Finset.Icc 1 n | Squarefree k} : ℝ) / n = ∑' d, F n d := fun n => by
    rw [card_squarefree_eq_sum_moebius, Finset.sum_div, tsum_eq_sum (s := Finset.Icc 1 n)]
    · refine Finset.sum_congr rfl fun d _ => ?_
      simp only [F]; ring
    · intro d hd
      simp only [F]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hd
      rcases hd with h | h
      · have : d = 0 := by omega
        simp [this]
      · have : n < d ^ 2 := lt_of_lt_of_le h (by nlinarith)
        simp [Nat.div_eq_of_lt this]
  simp_rw [hF]
  have hg : ∀ d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2 = (μ d : ℝ) * (1 / ((d ^ 2 : ℕ) : ℝ)) := fun d => by
    push_cast; ring
  simp_rw [hg]
  refine tendsto_tsum_of_dominated_convergence (bound := fun d : ℕ => 1 / (d : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.2 one_lt_two)
    (fun d => (tendsto_natDiv_div_self (d ^ 2)).const_mul _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn d
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have hq0 : 0 ≤ ((n / d ^ 2 : ℕ) : ℝ) / n := by positivity
  have hq : ((n / d ^ 2 : ℕ) : ℝ) / n ≤ 1 / (d : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd' : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hn' hd', one_mul]
    exact_mod_cast Nat.div_mul_le_self n (d ^ 2)
  simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
  calc |(μ d : ℝ)| * (((n / d ^ 2 : ℕ) : ℝ) / n) ≤ 1 * (1 / (d : ℝ) ^ 2) := by gcongr
    _ = 1 / (d : ℝ) ^ 2 := one_mul _


open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- **The coprime `k`-tuples by Möbius inversion**: the `x ∈ [1, n]ᵏ` with `gcd(x₁, …, xₖ) = 1`
number `∑_{d ≤ n} μ(d) ⌊n/d⌋ᵏ`, `k ≥ 1`. -/
theorem card_gcd_eq_one_pi_eq_sum_moebius {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (#{x ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n) | Finset.univ.gcd x = 1} : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, (μ d : ℝ) * ((n / d : ℕ) : ℝ) ^ k := by
  have hdiv : ∀ m : ℕ, (∑ d ∈ m.divisors, (μ d : ℝ)) = if m = 1 then 1 else 0 := fun m => by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f m) (coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [coe_mul_zeta_apply, one_apply] at h
    rw [← h]
    simp
  rw [Finset.card_filter]
  push_cast
  set i0 : Fin k := ⟨0, hk⟩
  have hterm : ∀ x ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n),
      (if Finset.univ.gcd x = 1 then (1 : ℝ) else 0) =
        ∑ d ∈ Finset.Icc 1 n, if ∀ i, d ∣ x i then (μ d : ℝ) else 0 := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx
    have hx0 := Finset.mem_Icc.1 (hx i0)
    have hg : 0 < Finset.univ.gcd x := by
      rw [Nat.pos_iff_ne_zero, Ne, Finset.gcd_eq_zero_iff]
      intro h
      have := h i0 (Finset.mem_univ _)
      omega
    rw [← hdiv, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Finset.dvd_gcd_iff,
      Finset.mem_univ, true_imp_iff]
    constructor
    · rintro ⟨h, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos (h i0) (by omega),
        (Nat.le_of_dvd (by omega) (h i0)).trans hx0.2⟩, h⟩
    · rintro ⟨-, h⟩; exact ⟨h, hg.ne'⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hset : (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n)).filter (fun x => ∀ i, d ∣ x i) =
      Fintype.piFinset (fun _ : Fin k => (Finset.Ioc 0 n).filter (fun a => d ∣ a)) := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩ i; exact ⟨⟨by have := (h1 i).1; omega, (h1 i).2⟩, h2 i⟩
    · intro h; exact ⟨fun i => ⟨by have := (h i).1.1; omega, (h i).1.2⟩, fun i => (h i).2⟩
  rw [hset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.Ioc_filter_dvd_card_eq_div]
  push_cast
  rfl

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta in
open ArithmeticFunction LSeries in
/-- `∑_d μ(d)/dᵏ = (∑_d 1/dᵏ)⁻¹ = 1/ζ(k)` for `k ≥ 2`. -/
theorem tsum_moebius_div_pow {k : ℕ} (hk : 2 ≤ k) :
    ∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ k = (∑' d : ℕ, 1 / (d : ℝ) ^ k)⁻¹ := by
  have hk' : 1 < ((k : ℂ)).re := by simp; exact_mod_cast hk
  have h := LSeries_zeta_mul_Lseries_moebius hk'
  have hterm : ∀ (f : ℕ → ℝ), f 0 = 0 → LSeries (fun n => (f n : ℂ)) k =
      ((∑' d : ℕ, f d / (d : ℝ) ^ k : ℝ) : ℂ) := fun f hf0 => by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [term_def]
    split_ifs with hn
    · simp [hn, hf0]
    · rw [Complex.cpow_natCast]
      push_cast
      ring
  have hz : LSeries (fun n => ((ζ n : ℕ) : ℂ)) k = ((∑' d : ℕ, 1 / (d : ℝ) ^ k : ℝ) : ℂ) := by
    have := hterm (fun n => (ζ n : ℝ)) (by simp)
    rw [show (fun n => ((ζ n : ℕ) : ℂ)) = fun n => (((ζ n : ℝ)) : ℂ) by funext n; push_cast; rfl,
      this]
    congr 1
    refine tsum_congr fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [zero_pow (by omega : k ≠ 0)]
    · rw [ArithmeticFunction.zeta_apply_ne hd.ne']
      simp
  have hm : LSeries (fun n => ((μ n : ℤ) : ℂ)) k = ((∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ k : ℝ) : ℂ) := by
    have := hterm (fun n => (μ n : ℝ)) (by simp)
    rw [show (fun n => ((μ n : ℤ) : ℂ)) = fun n => (((μ n : ℝ)) : ℂ) by funext n; push_cast; rfl,
      this]
  rw [hz, hm] at h
  have h' : (∑' d : ℕ, 1 / (d : ℝ) ^ k) * (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ k) = 1 := by
    exact_mod_cast h
  exact (inv_eq_of_mul_eq_one_right h').symm

open scoped ArithmeticFunction.zeta LSeries.notation in
open ArithmeticFunction LSeries in
/-- **`∑_d τ(d)/dᵏ = (∑_d 1/dᵏ)²`**, `k ≥ 2`: `τ = ζ ⍟ ζ`, and the L-series of a convolution is the
product; `k = 2` gives `(π²/6)²`. -/
theorem tsum_card_divisors_div_pow {k : ℕ} (hk : 2 ≤ k) :
    ∑' d : ℕ, (d.divisors.card : ℝ) / (d : ℝ) ^ k = (∑' d : ℕ, 1 / (d : ℝ) ^ k) ^ 2 := by
  have hk' : 1 < ((k : ℂ)).re := by simp; exact_mod_cast hk
  have hs := LSeriesSummable_zeta_iff.mpr hk'
  have h := LSeries_convolution' hs hs
  have hconv : (fun n => ((ζ n : ℕ) : ℂ)) ⍟ (fun n => ((ζ n : ℕ) : ℂ)) =
      fun n => ((n.divisors.card : ℕ) : ℂ) := by
    rw [LSeries.convolution_def]
    funext n
    rw [← Nat.map_div_right_divisors, Finset.sum_map, Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_congr rfl fun d hd => ?_
    have hn : n ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd |>.trans_le
      (Nat.divisor_le hd))
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
    show ((ζ d : ℕ) : ℂ) * ((ζ (n / d) : ℕ) : ℂ) = 1
    rw [ArithmeticFunction.zeta_apply_ne hd0, ArithmeticFunction.zeta_apply_ne hq0]
    simp
  rw [hconv] at h
  have hterm : ∀ (f : ℕ → ℝ), f 0 = 0 → LSeries (fun n => (f n : ℂ)) k =
      ((∑' d : ℕ, f d / (d : ℝ) ^ k : ℝ) : ℂ) := fun f hf0 => by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [term_def]
    split_ifs with hn
    · simp [hn, hf0]
    · rw [Complex.cpow_natCast]
      push_cast
      ring
  have hz : LSeries (fun n => ((ζ n : ℕ) : ℂ)) k = ((∑' d : ℕ, 1 / (d : ℝ) ^ k : ℝ) : ℂ) := by
    have := hterm (fun n => (ζ n : ℝ)) (by simp)
    rw [show (fun n => ((ζ n : ℕ) : ℂ)) = fun n => (((ζ n : ℝ)) : ℂ) by funext n; push_cast; rfl,
      this]
    congr 1
    refine tsum_congr fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [zero_pow (by omega : k ≠ 0)]
    · rw [ArithmeticFunction.zeta_apply_ne hd.ne']
      simp
  have htau : LSeries (fun n => ((n.divisors.card : ℕ) : ℂ)) k =
      ((∑' d : ℕ, (d.divisors.card : ℝ) / (d : ℝ) ^ k : ℝ) : ℂ) := by
    have := hterm (fun n : ℕ => (n.divisors.card : ℝ)) (by simp)
    convert this using 2
  rw [htau, hz] at h
  have h' : (∑' d : ℕ, (d.divisors.card : ℝ) / (d : ℝ) ^ k) =
      (∑' d : ℕ, 1 / (d : ℝ) ^ k) * (∑' d : ℕ, 1 / (d : ℝ) ^ k) := by exact_mod_cast h
  rw [h', sq]

/-- `∑_d τ(d)/d² = π⁴/36`. -/
theorem tsum_card_divisors_div_sq :
    ∑' d : ℕ, (d.divisors.card : ℝ) / (d : ℝ) ^ 2 = π ^ 4 / 36 := by
  rw [tsum_card_divisors_div_pow le_rfl, hasSum_zeta_two.tsum_eq]
  ring

open LSeries in
/-- The L-series at an integer `k ≥ 1` of a real sequence vanishing at `0` is its real sum. -/
theorem LSeries_ofReal_natCast {f : ℕ → ℝ} (hf0 : f 0 = 0) (k : ℕ) :
    LSeries (fun n => (f n : ℂ)) k = ((∑' d : ℕ, f d / (d : ℝ) ^ k : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [term_def]
  split_ifs with hn
  · simp [hn, hf0]
  · rw [Complex.cpow_natCast]
    push_cast
    ring

/-- `∑_d 1/dᵏ > 0`, `k ≥ 2`. -/
theorem tsum_one_div_pow_pos {k : ℕ} (hk : 2 ≤ k) : 0 < ∑' d : ℕ, 1 / (d : ℝ) ^ k := by
  have hs : Summable (fun d : ℕ => 1 / (d : ℝ) ^ k) := Real.summable_one_div_nat_pow.2 (by omega)
  have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ k ≤ ∑' d : ℕ, 1 / (d : ℝ) ^ k :=
    hs.le_tsum 1 fun d _ => by positivity
  simp only [Nat.cast_one, one_pow, div_one] at h1
  linarith

/-- `∑_d d/dᵏ = ∑_d 1/d^{k−1}`, `k ≥ 2`. -/
theorem tsum_natCast_div_pow {k : ℕ} (hk : 2 ≤ k) :
    ∑' d : ℕ, (d : ℝ) / (d : ℝ) ^ k = ∑' d : ℕ, 1 / (d : ℝ) ^ (k - 1) := by
  refine tsum_congr fun d => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [zero_pow (by omega : k ≠ 0), zero_pow (by omega : k - 1 ≠ 0)]
  · have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp

open scoped ArithmeticFunction.zeta LSeries.notation in
open ArithmeticFunction LSeries in
/-- **`∑_d φ(d)/dᵏ = (∑_d 1/d^{k−1})/(∑_d 1/dᵏ)`**, `k ≥ 3`, i.e. `ζ(k − 1)/ζ(k)`: `φ ⍟ ζ = id`. -/
theorem tsum_totient_div_pow {k : ℕ} (hk : 3 ≤ k) :
    ∑' d : ℕ, (Nat.totient d : ℝ) / (d : ℝ) ^ k =
      (∑' d : ℕ, 1 / (d : ℝ) ^ (k - 1)) / ∑' d : ℕ, 1 / (d : ℝ) ^ k := by
  have hk' : 1 < ((k : ℂ)).re := by simp; exact_mod_cast (show 1 < k by omega)
  have hx : (2 : ℝ) < ((k : ℂ)).re := by simp; exact_mod_cast (show 2 < k by omega)
  have hsz := LSeriesSummable_zeta_iff.mpr hk'
  have hsφ : LSeriesSummable (fun n => ((Nat.totient n : ℕ) : ℂ)) k :=
    LSeriesSummable_of_le_const_mul_rpow hx ⟨1, fun n _ => by
      simp only [Complex.norm_natCast, one_mul]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      exact_mod_cast Nat.totient_le n⟩
  have h := LSeries_convolution' hsφ hsz
  have hconv : (fun n => ((Nat.totient n : ℕ) : ℂ)) ⍟ (fun n => ((ζ n : ℕ) : ℂ)) =
      fun n => ((n : ℕ) : ℂ) := by
    rw [LSeries.convolution_def]
    funext n
    rw [← Nat.map_div_right_divisors, Finset.sum_map]
    have hsum : ∑ d ∈ n.divisors, ((Nat.totient d : ℕ) : ℂ) = (n : ℂ) := by
      exact_mod_cast Nat.sum_totient n
    rw [← hsum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
    show ((Nat.totient d : ℕ) : ℂ) * ((ζ (n / d) : ℕ) : ℂ) = _
    rw [ArithmeticFunction.zeta_apply_ne hq0]
    simp
  rw [hconv] at h
  have hz : LSeries (fun n => ((ζ n : ℕ) : ℂ)) k = ((∑' d : ℕ, 1 / (d : ℝ) ^ k : ℝ) : ℂ) := by
    have := LSeries_ofReal_natCast (f := fun n => (ζ n : ℝ)) (by simp) k
    rw [show (fun n => ((ζ n : ℕ) : ℂ)) = fun n => (((ζ n : ℝ)) : ℂ) by funext n; push_cast; rfl,
      this]
    congr 1
    refine tsum_congr fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [zero_pow (by omega : k ≠ 0)]
    · rw [ArithmeticFunction.zeta_apply_ne hd.ne']
      simp
  have hφ : LSeries (fun n => ((Nat.totient n : ℕ) : ℂ)) k =
      ((∑' d : ℕ, (Nat.totient d : ℝ) / (d : ℝ) ^ k : ℝ) : ℂ) := by
    have := LSeries_ofReal_natCast (f := fun n : ℕ => (Nat.totient n : ℝ)) (by simp) k
    convert this using 2
  have hid : LSeries (fun n => ((n : ℕ) : ℂ)) k =
      ((∑' d : ℕ, (d : ℝ) / (d : ℝ) ^ k : ℝ) : ℂ) := by
    have := LSeries_ofReal_natCast (f := fun n : ℕ => (n : ℝ)) (by simp) k
    convert this using 2
  rw [hid, hφ, hz] at h
  have h' : (∑' d : ℕ, (d : ℝ) / (d : ℝ) ^ k) =
      (∑' d : ℕ, (Nat.totient d : ℝ) / (d : ℝ) ^ k) * (∑' d : ℕ, 1 / (d : ℝ) ^ k) := by
    exact_mod_cast h
  rw [tsum_natCast_div_pow (by omega)] at h'
  rw [h', mul_div_assoc, div_self (tsum_one_div_pow_pos (by omega)).ne', mul_one]

open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma LSeries.notation in
open ArithmeticFunction LSeries in
/-- **`∑_d σ(d)/dᵏ = (∑_d 1/dᵏ)(∑_d 1/d^{k−1})`**, `k ≥ 3`, i.e. `ζ(k) ζ(k − 1)`: `σ = ζ ⍟ id`. -/
theorem tsum_sigma_one_div_pow {k : ℕ} (hk : 3 ≤ k) :
    ∑' d : ℕ, (σ 1 d : ℝ) / (d : ℝ) ^ k =
      (∑' d : ℕ, 1 / (d : ℝ) ^ k) * ∑' d : ℕ, 1 / (d : ℝ) ^ (k - 1) := by
  have hk' : 1 < ((k : ℂ)).re := by simp; exact_mod_cast (show 1 < k by omega)
  have hx : (2 : ℝ) < ((k : ℂ)).re := by simp; exact_mod_cast (show 2 < k by omega)
  have hsz := LSeriesSummable_zeta_iff.mpr hk'
  have hsid : LSeriesSummable (fun n => ((n : ℕ) : ℂ)) k :=
    LSeriesSummable_of_le_const_mul_rpow hx ⟨1, fun n _ => by
      simp only [Complex.norm_natCast, one_mul]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]⟩
  have h := LSeries_convolution' hsz hsid
  have hconv : (fun n => ((ζ n : ℕ) : ℂ)) ⍟ (fun n => ((n : ℕ) : ℂ)) =
      fun n => ((σ 1 n : ℕ) : ℂ) := by
    rw [LSeries.convolution_def]
    funext n
    rw [← Nat.map_div_right_divisors, Finset.sum_map, sigma_one_apply,
      ← Nat.sum_div_divisors n (fun d => d)]
    push_cast
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    show ((ζ d : ℕ) : ℂ) * (((n / d : ℕ) : ℕ) : ℂ) = _
    rw [ArithmeticFunction.zeta_apply_ne hd0]
    simp
  rw [hconv] at h
  have hz : LSeries (fun n => ((ζ n : ℕ) : ℂ)) k = ((∑' d : ℕ, 1 / (d : ℝ) ^ k : ℝ) : ℂ) := by
    have := LSeries_ofReal_natCast (f := fun n => (ζ n : ℝ)) (by simp) k
    rw [show (fun n => ((ζ n : ℕ) : ℂ)) = fun n => (((ζ n : ℝ)) : ℂ) by funext n; push_cast; rfl,
      this]
    congr 1
    refine tsum_congr fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [zero_pow (by omega : k ≠ 0)]
    · rw [ArithmeticFunction.zeta_apply_ne hd.ne']
      simp
  have hσ : LSeries (fun n => ((σ 1 n : ℕ) : ℂ)) k =
      ((∑' d : ℕ, (σ 1 d : ℝ) / (d : ℝ) ^ k : ℝ) : ℂ) := by
    have := LSeries_ofReal_natCast (f := fun n : ℕ => (σ 1 n : ℝ)) (by simp) k
    convert this using 2
  have hid : LSeries (fun n => ((n : ℕ) : ℂ)) k =
      ((∑' d : ℕ, (d : ℝ) / (d : ℝ) ^ k : ℝ) : ℂ) := by
    have := LSeries_ofReal_natCast (f := fun n : ℕ => (n : ℝ)) (by simp) k
    convert this using 2
  rw [hσ, hz, hid] at h
  have h' : (∑' d : ℕ, (σ 1 d : ℝ) / (d : ℝ) ^ k) =
      (∑' d : ℕ, 1 / (d : ℝ) ^ k) * (∑' d : ℕ, (d : ℝ) / (d : ℝ) ^ k) := by
    exact_mod_cast h
  rw [h', tsum_natCast_div_pow (by omega)]

open scoped ArithmeticFunction.Moebius in
/-- `μ(e)` at `m = e²`, `0` off the squares. -/
def moebiusSq (m : ℕ) : ℝ := if IsSquare m then (μ (Nat.sqrt m) : ℝ) else 0

open scoped ArithmeticFunction.Moebius in
theorem moebiusSq_sq (e : ℕ) : moebiusSq (e ^ 2) = μ e := by
  rw [moebiusSq, ite_eq_left_of_eq_true _ _ (eq_true ⟨e, sq e⟩), sq, Nat.sqrt_eq]


open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta LSeries.notation in
open ArithmeticFunction LSeries in
/-- **`∑_d μ²(d)/dᵏ = ζ(k)/ζ(2k)`**, `k ≥ 2`: the squarefree indicator is `moebiusSq ⍟ ζ`, by
`∑_{e² ∣ n} μ(e) = [n squarefree]`, and the L-series of `moebiusSq` at `k` is
`∑_e μ(e)/e^{2k} = 1/ζ(2k)`. -/
theorem tsum_squarefree_div_pow {k : ℕ} (hk : 2 ≤ k) :
    ∑' d : ℕ, (if Squarefree d then (1 : ℝ) else 0) / (d : ℝ) ^ k =
      (∑' d : ℕ, 1 / (d : ℝ) ^ k) / ∑' d : ℕ, 1 / (d : ℝ) ^ (2 * k) := by
  classical
  have hk' : 1 < ((k : ℂ)).re := by simp; exact_mod_cast (show 1 < k by omega)
  have hsz := LSeriesSummable_zeta_iff.mpr hk'
  have hsq : LSeriesSummable (fun n => ((moebiusSq n : ℝ) : ℂ)) k :=
    LSeriesSummable_of_le_const_mul_rpow (x := 1) hk' ⟨1, fun n _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, sub_self, Real.rpow_zero, mul_one, moebiusSq]
      split_ifs
      · exact_mod_cast abs_moebius_le_one
      · simp⟩
  have h := LSeries_convolution' hsq hsz
  have hconv : (fun n => ((moebiusSq n : ℝ) : ℂ)) ⍟ (fun n => ((ζ n : ℕ) : ℂ)) =
      fun n => (((if Squarefree n then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    rw [LSeries.convolution_def]
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [← Nat.map_div_right_divisors, Finset.sum_map, ← sum_moebius_sq_dvd hn]
    have h1 : ∑ d ∈ n.divisors, ((moebiusSq d : ℝ) : ℂ) * ((ζ (n / d) : ℕ) : ℂ) =
        ∑ d ∈ n.divisors, ((moebiusSq d : ℝ) : ℂ) := Finset.sum_congr rfl fun d hd => by
      have hq0 : n / d ≠ 0 :=
        (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
      rw [ArithmeticFunction.zeta_apply_ne hq0]; simp
    show ∑ d ∈ n.divisors, ((moebiusSq d : ℝ) : ℂ) * ((ζ (n / d) : ℕ) : ℂ) = _
    rw [h1]
    have h2 : ∑ d ∈ n.divisors, moebiusSq d = ∑ e ∈ n.divisors with e ^ 2 ∣ n, (μ e : ℝ) := by
      symm
      refine Finset.sum_bij_ne_zero (fun e _ _ => e ^ 2) ?_ ?_ ?_ ?_
      · intro e he _
        simp only [Finset.mem_filter, Nat.mem_divisors] at he
        exact Nat.mem_divisors.2 ⟨he.2, hn.ne'⟩
      · intro e₁ _ _ e₂ _ _ h
        exact Nat.pow_left_injective two_ne_zero h
      · intro m hm hm0
        have hsq : IsSquare m := by
          by_contra hns
          exact hm0 (by simp [moebiusSq, hns])
        obtain ⟨r, rfl⟩ := hsq
        refine ⟨r, ?_, ?_, ?_⟩
        · simp only [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨(dvd_mul_left r r).trans (Nat.mem_divisors.1 hm).1, hn.ne'⟩,
            by rw [sq]; exact (Nat.mem_divisors.1 hm).1⟩
        · rw [← sq, moebiusSq_sq] at hm0; exact hm0
        · exact sq r
      · intro e _ _; exact (moebiusSq_sq e).symm
    rw [← Complex.ofReal_sum, h2]
  rw [hconv] at h
  have hmq0 : moebiusSq 0 = 0 := by
    rw [show (0 : ℕ) = 0 ^ 2 from rfl, moebiusSq_sq]; simp
  have hmq : LSeries (fun n => ((moebiusSq n : ℝ) : ℂ)) k =
      ((∑' e : ℕ, (μ e : ℝ) / (e : ℝ) ^ (2 * k) : ℝ) : ℂ) := by
    rw [LSeries_ofReal_natCast hmq0 k]
    congr 1
    rw [← (Nat.pow_left_injective two_ne_zero).tsum_eq
      (f := fun m : ℕ => moebiusSq m / (m : ℝ) ^ k)]
    · refine tsum_congr fun e => ?_
      simp only [moebiusSq_sq]
      push_cast
      rw [← pow_mul]
    · intro m hm
      by_contra hns
      apply hm
      have : ¬ IsSquare m := fun ⟨r, hr⟩ => hns ⟨r, by rw [hr]; exact sq r⟩
      simp [moebiusSq, this]
  have hz : LSeries (fun n => ((ζ n : ℕ) : ℂ)) k = ((∑' d : ℕ, 1 / (d : ℝ) ^ k : ℝ) : ℂ) := by
    have := LSeries_ofReal_natCast (f := fun n => (ζ n : ℝ)) (by simp) k
    rw [show (fun n => ((ζ n : ℕ) : ℂ)) = fun n => (((ζ n : ℝ)) : ℂ) by funext n; push_cast; rfl,
      this]
    congr 1
    refine tsum_congr fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [zero_pow (by omega : k ≠ 0)]
    · rw [ArithmeticFunction.zeta_apply_ne hd.ne']
      simp
  have hsf := LSeries_ofReal_natCast (f := fun n : ℕ => if Squarefree n then (1 : ℝ) else 0)
    (by simp) k
  rw [hsf, hmq, hz] at h
  have h' : (∑' d : ℕ, (if Squarefree d then (1 : ℝ) else 0) / (d : ℝ) ^ k) =
      (∑' e : ℕ, (μ e : ℝ) / (e : ℝ) ^ (2 * k)) * (∑' d : ℕ, 1 / (d : ℝ) ^ k) := by
    exact_mod_cast h
  rw [h', tsum_moebius_div_pow (by omega), div_eq_inv_mul]

/-- `∑_d μ²(d)/d² = ζ(2)/ζ(4) = 15/π²`. -/
theorem tsum_squarefree_div_sq :
    ∑' d : ℕ, (if Squarefree d then (1 : ℝ) else 0) / (d : ℝ) ^ 2 = 15 / π ^ 2 := by
  rw [tsum_squarefree_div_pow le_rfl, show 2 * 2 = 4 from rfl, hasSum_zeta_two.tsum_eq,
    hasSum_zeta_four.tsum_eq]
  have : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- **`k` random integers are coprime with probability `→ 1/ζ(k)`**, `k ≥ 2`: the proportion of
the `x ∈ [1, n]ᵏ` with `gcd(x₁, …, xₖ) = 1` tends to `(∑_d 1/dᵏ)⁻¹`; `k = 2` is Cesàro's `6/π²`. -/
theorem tendsto_card_gcd_eq_one_pi_div_pow {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ =>
        (#{x ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n) | Finset.univ.gcd x = 1} : ℝ) /
          (n : ℝ) ^ k) atTop (𝓝 (∑' d : ℕ, 1 / (d : ℝ) ^ k)⁻¹) := by
  rw [← tsum_moebius_div_pow hk]
  set F : ℕ → ℕ → ℝ := fun n d => (μ d : ℝ) * (((n / d : ℕ) : ℝ) / n) ^ k
  have hF : ∀ n : ℕ, (#{x ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n) |
      Finset.univ.gcd x = 1} : ℝ) / (n : ℝ) ^ k = ∑' d, F n d := fun n => by
    rw [card_gcd_eq_one_pi_eq_sum_moebius (by omega), Finset.sum_div,
      tsum_eq_sum (s := Finset.Icc 1 n)]
    · refine Finset.sum_congr rfl fun d _ => ?_
      simp only [F]; rw [div_pow]; ring
    · intro d hd
      simp only [F]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hd
      rcases hd with h | h
      · have : d = 0 := by omega
        simp [this]
      · simp [Nat.div_eq_of_lt h, zero_pow (by omega : k ≠ 0)]
  simp_rw [hF]
  have hg : ∀ d : ℕ, (μ d : ℝ) / (d : ℝ) ^ k = (μ d : ℝ) * (1 / (d : ℝ)) ^ k := fun d => by
    rw [div_pow, one_pow]; ring
  simp_rw [hg]
  refine tendsto_tsum_of_dominated_convergence (bound := fun d : ℕ => 1 / (d : ℝ) ^ k)
    (Real.summable_one_div_nat_pow.2 (by omega))
    (fun d => ((tendsto_natDiv_div_self d).pow k).const_mul _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn d
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have hq0 : 0 ≤ ((n / d : ℕ) : ℝ) / n := by positivity
  have hq : ((n / d : ℕ) : ℝ) / n ≤ 1 / d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [div_le_div_iff₀ hn' hd', one_mul]
    exact_mod_cast Nat.div_mul_le_self n d
  simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hq0]
  calc |(μ d : ℝ)| * (((n / d : ℕ) : ℝ) / n) ^ k ≤ 1 * (1 / (d : ℝ)) ^ k := by gcongr
    _ = 1 / (d : ℝ) ^ k := by rw [one_mul, div_pow, one_pow]

/-- `m` is `r`-th-power-free: only `d = 1` has `dʳ ∣ m`. -/
def IsPowerFree (r m : ℕ) : Prop := ∀ d : ℕ, d ^ r ∣ m → d = 1

instance IsPowerFree.instDecidable (r m : ℕ) : Decidable (IsPowerFree r m) := by
  classical exact inferInstanceAs (Decidable (∀ d : ℕ, d ^ r ∣ m → d = 1))

/-- `aʳ ∣ m`, `bʳ ∣ m` give `lcm(a, b)ʳ ∣ m`, `m ≠ 0`. -/
theorem lcm_pow_dvd {a b m r : ℕ} (hm : m ≠ 0) (ha : a ^ r ∣ m) (hb : b ^ r ∣ m) :
    (Nat.lcm a b) ^ r ∣ m := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have ha0 : a ≠ 0 := fun h => hm (by
    rw [h, zero_pow hr.ne'] at ha; exact Nat.eq_zero_of_zero_dvd ha)
  have hb0 : b ≠ 0 := fun h => hm (by
    rw [h, zero_pow hr.ne'] at hb; exact Nat.eq_zero_of_zero_dvd hb)
  have hA := (Nat.factorization_le_iff_dvd (pow_ne_zero r ha0) hm).2 ha
  have hB := (Nat.factorization_le_iff_dvd (pow_ne_zero r hb0) hm).2 hb
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero r (Nat.lcm_ne_zero ha0 hb0)) hm,
    Nat.factorization_pow, Nat.factorization_lcm ha0 hb0]
  rw [Nat.factorization_pow] at hA hB
  intro p
  have h1 := hA p
  have h2 := hB p
  simp only [Finsupp.smul_apply, Finsupp.sup_apply, smul_eq_mul] at h1 h2 ⊢
  rcases le_total (a.factorization p) (b.factorization p) with h | h
  · rw [max_eq_right h]; exact h2
  · rw [max_eq_left h]; exact h1


/-- `IsPowerFree 2` is `Squarefree`. -/
theorem isPowerFree_two_iff (m : ℕ) : IsPowerFree 2 m ↔ Squarefree m := by
  constructor
  · intro h x hx
    rw [Nat.isUnit_iff]
    exact h x (by rw [sq]; exact hx)
  · intro h d hd
    exact Nat.isUnit_iff.1 (h d (by rw [← sq]; exact hd))

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- **The `r`-th-power-free indicator as a Möbius sum**: `∑_{dʳ ∣ m} μ(d) = [m r-th-power-free]`,
`m, r ≥ 1`. The `d` with `dʳ ∣ m` are the divisors of their least common multiple `R`, and
`Rʳ ∣ m`. -/
theorem sum_moebius_pow_dvd {r m : ℕ} (hr : 1 ≤ r) (hm : 0 < m) :
    ∑ d ∈ m.divisors with d ^ r ∣ m, (μ d : ℝ) = if IsPowerFree r m then 1 else 0 := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = m.divisors.filter (fun d => d ^ r ∣ m) := ⟨_, rfl⟩
  have hDmem : ∀ d, d ∈ D ↔ d ^ r ∣ m := fun d => by
    rw [hD, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨⟨(dvd_pow_self d (by omega)).trans h, hm.ne'⟩, h⟩
  have hRpow : ∀ s ⊆ D, (s.lcm id) ^ r ∣ m := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.lcm_insert]
      exact lcm_pow_dvd hm.ne' ((hDmem a).1 (hs (Finset.mem_insert_self _ _)))
        (ih ((Finset.subset_insert _ _).trans hs))
  obtain ⟨R, hR⟩ : ∃ R, R = D.lcm id := ⟨_, rfl⟩
  have hRm : R ^ r ∣ m := hR ▸ hRpow D subset_rfl
  have hR0 : R ≠ 0 := fun h => hm.ne' (by
    rw [h, zero_pow (by omega)] at hRm; exact Nat.eq_zero_of_zero_dvd hRm)
  have hset : m.divisors.filter (fun d => d ^ r ∣ m) = R.divisors := by
    rw [← hD]
    ext d
    rw [Nat.mem_divisors]
    constructor
    · intro hd
      exact ⟨hR ▸ Finset.dvd_lcm hd, hR0⟩
    · rintro ⟨hdR, -⟩
      exact (hDmem d).2 ((pow_dvd_pow_of_dvd hdR r).trans hRm)
  rw [hset]
  have hdiv : ∀ m : ℕ, (∑ d ∈ m.divisors, (μ d : ℝ)) = if m = 1 then 1 else 0 := fun m => by
    have h := congrArg (fun f : ArithmeticFunction ℝ => f m) (coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [coe_mul_zeta_apply, one_apply] at h
    rw [← h]
    simp
  rw [hdiv]
  have hiff : R = 1 ↔ IsPowerFree r m := by
    constructor
    · intro h1 d hd
      have : d ∣ R := hR ▸ Finset.dvd_lcm ((hDmem d).2 hd)
      rw [h1] at this
      exact Nat.dvd_one.1 this
    · intro h
      exact h R hRm
  by_cases h1 : R = 1
  · simp [h1, hiff.1 h1]
  · have h2 : ¬ IsPowerFree r m := fun h => h1 (hiff.2 h)
    simp [h1, h2]

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- **The `r`-th-power-free integers by Möbius inversion**:
`#{k ≤ n r-th-power-free} = ∑_{d ≤ n} μ(d) ⌊n/dʳ⌋`, `r ≥ 1`. -/
theorem card_powerFree_eq_sum_moebius {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (#{k ∈ Finset.Icc 1 n | IsPowerFree r k} : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, (μ d : ℝ) * ((n / d ^ r : ℕ) : ℝ) := by
  classical
  rw [Finset.card_filter]
  push_cast
  have hterm : ∀ k ∈ Finset.Icc 1 n, (if IsPowerFree r k then (1 : ℝ) else 0) =
      ∑ d ∈ Finset.Icc 1 n, if d ^ r ∣ k then (μ d : ℝ) else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [← sum_moebius_pow_dvd hr (by omega : 0 < k), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h, -⟩, h2⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hk.2⟩, h2⟩
    · rintro ⟨-, h2⟩
      exact ⟨⟨(dvd_pow_self d (by omega)).trans h2, by omega⟩, h2⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hI : (Finset.Icc 1 n).filter (fun k => d ^ r ∣ k) =
      (Finset.Ioc 0 n).filter (fun k => d ^ r ∣ k) := by
    congr 1
  rw [hI, Nat.Ioc_filter_dvd_card_eq_div]

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- **A random integer is `r`-th-power-free with probability `→ 1/ζ(r)`**, `r ≥ 2`: the proportion
of the `r`-th-power-free integers in `[1, n]` tends to `∑_d μ(d)/dʳ = (∑_d 1/dʳ)⁻¹`, by dominated
convergence with the bound `1/dʳ`; `r = 2` is `tendsto_card_squarefree_div`. -/
theorem tendsto_card_powerFree_div {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ => (#{k ∈ Finset.Icc 1 n | IsPowerFree r k} : ℝ) / n) atTop
      (𝓝 (∑' d : ℕ, 1 / (d : ℝ) ^ r)⁻¹) := by
  classical
  rw [← tsum_moebius_div_pow hr]
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℕ → ℝ, F = fun n d => (μ d : ℝ) * (((n / d ^ r : ℕ) : ℝ) / n) :=
    ⟨_, rfl⟩
  have hF : ∀ n : ℕ, (#{k ∈ Finset.Icc 1 n | IsPowerFree r k} : ℝ) / n = ∑' d, F n d := fun n => by
    rw [card_powerFree_eq_sum_moebius (by omega), Finset.sum_div, tsum_eq_sum (s := Finset.Icc 1 n)]
    · refine Finset.sum_congr rfl fun d _ => ?_
      simp only [hFdef]; ring
    · intro d hd
      simp only [hFdef]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hd
      rcases hd with h | h
      · have : d = 0 := by omega
        simp [this, zero_pow (by omega : r ≠ 0)]
      · have : n < d ^ r := lt_of_lt_of_le h (Nat.le_self_pow (by omega) d)
        simp [Nat.div_eq_of_lt this]
  simp_rw [hF]
  have hg : ∀ d : ℕ, (μ d : ℝ) / (d : ℝ) ^ r = (μ d : ℝ) * (1 / ((d ^ r : ℕ) : ℝ)) := fun d => by
    push_cast; ring
  simp_rw [hg]
  refine tendsto_tsum_of_dominated_convergence (bound := fun d : ℕ => 1 / (d : ℝ) ^ r)
    (Real.summable_one_div_nat_pow.2 (by omega))
    (fun d => by rw [hFdef]; exact (tendsto_natDiv_div_self (d ^ r)).const_mul _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn d
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have hq0 : 0 ≤ ((n / d ^ r : ℕ) : ℝ) / n := by positivity
  have hq : ((n / d ^ r : ℕ) : ℝ) / n ≤ 1 / (d : ℝ) ^ r := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [zero_pow (by omega : r ≠ 0)]
    have hd' : (0 : ℝ) < (d : ℝ) ^ r := by positivity
    rw [div_le_div_iff₀ hn' hd', one_mul]
    exact_mod_cast Nat.div_mul_le_self n (d ^ r)
  simp only [hFdef, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq0]
  calc |(μ d : ℝ)| * (((n / d ^ r : ℕ) : ℝ) / n) ≤ 1 * (1 / (d : ℝ) ^ r) := by gcongr
    _ = 1 / (d : ℝ) ^ r := one_mul _

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- **The `k`-tuples with `r`-th-power-free gcd by Möbius inversion**: the `x ∈ [1, n]ᵏ` with
`gcd(x₁, …, xₖ)` `r`-th-power-free number `∑_{d ≤ n} μ(d) ⌊n/dʳ⌋ᵏ`, `k, r ≥ 1`. -/
theorem card_gcd_powerFree_pi_eq_sum_moebius {k r : ℕ} (hk : 0 < k) (hr : 1 ≤ r) (n : ℕ) :
    (#{x ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n) |
        IsPowerFree r (Finset.univ.gcd x)} : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, (μ d : ℝ) * ((n / d ^ r : ℕ) : ℝ) ^ k := by
  classical
  rw [Finset.card_filter]
  push_cast
  obtain ⟨i0, -⟩ : ∃ i0 : Fin k, i0 = ⟨0, hk⟩ := ⟨_, rfl⟩
  have hterm : ∀ x ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n),
      (if IsPowerFree r (Finset.univ.gcd x) then (1 : ℝ) else 0) =
        ∑ d ∈ Finset.Icc 1 n, if ∀ i, d ^ r ∣ x i then (μ d : ℝ) else 0 := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx
    have hx0 := Finset.mem_Icc.1 (hx i0)
    have hg : 0 < Finset.univ.gcd x := by
      rw [Nat.pos_iff_ne_zero, Ne, Finset.gcd_eq_zero_iff]
      intro h
      have := h i0 (Finset.mem_univ _)
      omega
    rw [← sum_moebius_pow_dvd hr hg, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Finset.dvd_gcd_iff,
      Finset.mem_univ, true_imp_iff]
    constructor
    · rintro ⟨⟨-, -⟩, h⟩
      have hd : d ∣ x i0 := (dvd_pow_self d (by omega)).trans (h i0)
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hx0.2⟩, h⟩
    · rintro ⟨-, h⟩
      exact ⟨⟨fun i => (dvd_pow_self d (by omega)).trans (h i), hg.ne'⟩, h⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hset : (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n)).filter
      (fun x => ∀ i, d ^ r ∣ x i) =
      Fintype.piFinset (fun _ : Fin k => (Finset.Ioc 0 n).filter (fun a => d ^ r ∣ a)) := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩ i; exact ⟨⟨by have := (h1 i).1; omega, (h1 i).2⟩, h2 i⟩
    · intro h; exact ⟨fun i => ⟨by have := (h i).1.1; omega, (h i).1.2⟩, fun i => (h i).2⟩
  rw [hset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.Ioc_filter_dvd_card_eq_div]
  push_cast
  rfl

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- **`k` random integers have an `r`-th-power-free gcd with probability `→ 1/ζ(rk)`**,
`k, r ≥ 1`, `rk ≥ 2`: the proportion of the `x ∈ [1, n]ᵏ` with `gcd(x)` `r`-th-power-free tends to
`(∑_d 1/d^{rk})⁻¹`; `r = 1` is `tendsto_card_gcd_eq_one_pi_div_pow` (coprime tuples), `k = 1` is
`tendsto_card_powerFree_div`. -/
theorem tendsto_card_gcd_powerFree_pi_div_pow {k r : ℕ} (hk : 0 < k) (hr : 1 ≤ r)
    (hrk : 2 ≤ r * k) :
    Tendsto (fun n : ℕ =>
        (#{x ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n) |
          IsPowerFree r (Finset.univ.gcd x)} : ℝ) / (n : ℝ) ^ k) atTop
      (𝓝 (∑' d : ℕ, 1 / (d : ℝ) ^ (r * k))⁻¹) := by
  classical
  rw [← tsum_moebius_div_pow hrk]
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℕ → ℝ,
      F = fun n d => (μ d : ℝ) * (((n / d ^ r : ℕ) : ℝ) / n) ^ k := ⟨_, rfl⟩
  have hF : ∀ n : ℕ, (#{x ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n) |
      IsPowerFree r (Finset.univ.gcd x)} : ℝ) / (n : ℝ) ^ k = ∑' d, F n d := fun n => by
    rw [card_gcd_powerFree_pi_eq_sum_moebius hk hr, Finset.sum_div,
      tsum_eq_sum (s := Finset.Icc 1 n)]
    · refine Finset.sum_congr rfl fun d _ => ?_
      simp only [hFdef]; rw [div_pow]; ring
    · intro d hd
      simp only [hFdef]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hd
      rcases hd with h | h
      · have : d = 0 := by omega
        simp [this, zero_pow (by omega : r ≠ 0), zero_pow (by omega : k ≠ 0)]
      · have : n < d ^ r := lt_of_lt_of_le h (Nat.le_self_pow (by omega) d)
        simp [Nat.div_eq_of_lt this, zero_pow (by omega : k ≠ 0)]
  simp_rw [hF]
  have hg : ∀ d : ℕ, (μ d : ℝ) / (d : ℝ) ^ (r * k) =
      (μ d : ℝ) * (1 / ((d ^ r : ℕ) : ℝ)) ^ k := fun d => by
    push_cast; rw [div_pow, one_pow, ← pow_mul]; ring
  simp_rw [hg]
  refine tendsto_tsum_of_dominated_convergence (bound := fun d : ℕ => 1 / (d : ℝ) ^ (r * k))
    (Real.summable_one_div_nat_pow.2 (by omega))
    (fun d => by rw [hFdef]; exact ((tendsto_natDiv_div_self (d ^ r)).pow k).const_mul _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn d
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have hq0 : 0 ≤ ((n / d ^ r : ℕ) : ℝ) / n := by positivity
  have hq : ((n / d ^ r : ℕ) : ℝ) / n ≤ 1 / (d : ℝ) ^ r := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [zero_pow (by omega : r ≠ 0)]
    have hd' : (0 : ℝ) < (d : ℝ) ^ r := by positivity
    rw [div_le_div_iff₀ hn' hd', one_mul]
    exact_mod_cast Nat.div_mul_le_self n (d ^ r)
  simp only [hFdef, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hq0]
  calc |(μ d : ℝ)| * (((n / d ^ r : ℕ) : ℝ) / n) ^ k ≤ 1 * (1 / (d : ℝ) ^ r) ^ k := by gcongr
    _ = 1 / (d : ℝ) ^ (r * k) := by rw [one_mul, div_pow, one_pow, ← pow_mul]

open Finset in
/-- The `m ≤ n` with `dʳ ∣ m` and `m/dʳ` `r`-th-power-free are the `dʳ s`, `s ≤ ⌊n/dʳ⌋`
`r`-th-power-free, `d ≥ 1`. -/
theorem card_powerPart_eq {r d : ℕ} (hd : 0 < d) (n : ℕ) :
    #{m ∈ Finset.Icc 1 n | d ^ r ∣ m ∧ IsPowerFree r (m / d ^ r)} =
      #{s ∈ Finset.Icc 1 (n / d ^ r) | IsPowerFree r s} := by
  classical
  have hdr : 0 < d ^ r := pow_pos hd r
  symm
  refine Finset.card_bij' (fun s _ => d ^ r * s) (fun m _ => m / d ^ r) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢
    refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _, ?_⟩
    · nlinarith [hs.1.1]
    · calc d ^ r * s ≤ d ^ r * (n / d ^ r) := Nat.mul_le_mul_left _ hs.1.2
        _ ≤ n := Nat.mul_div_le n (d ^ r)
    · rw [Nat.mul_div_cancel_left _ hdr]; exact hs.2
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    obtain ⟨⟨h1, h2⟩, ⟨c, rfl⟩, h3⟩ := hm
    rw [Nat.mul_div_cancel_left _ hdr] at h3 ⊢
    refine ⟨⟨?_, ?_⟩, h3⟩
    · rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp at h1
      · exact hc
    · exact (Nat.le_div_iff_mul_le hdr).2 (by rw [mul_comm]; exact h2)
  · intro s _
    exact Nat.mul_div_cancel_left _ hdr
  · intro m hm
    simp only [Finset.mem_filter] at hm
    exact Nat.mul_div_cancel' hm.2.1

open Finset in
/-- **A random integer is `dʳ` times an `r`-th-power-free integer with probability
`1/(ζ(r) dʳ)`**, `r ≥ 2`, `d ≥ 1`: the proportion of the `m ≤ n` with `m = dʳ s`, `s`
`r`-th-power-free, tends to `1/(ζ(r) dʳ)`; for `r = 2`, `d²` times a squarefree integer with
probability `6/(π² d²)`. -/
theorem tendsto_card_powerPart_div {r d : ℕ} (hr : 2 ≤ r) (hd : 0 < d) :
    Tendsto (fun n : ℕ =>
        (#{m ∈ Finset.Icc 1 n | d ^ r ∣ m ∧ IsPowerFree r (m / d ^ r)} : ℝ) / n) atTop
      (𝓝 ((∑' e : ℕ, 1 / (e : ℝ) ^ r)⁻¹ * (1 / ((d ^ r : ℕ) : ℝ)))) := by
  have hdr : 0 < d ^ r := pow_pos hd r
  have hN : Tendsto (fun n : ℕ => n / d ^ r) atTop atTop := Nat.tendsto_div_const_atTop hdr.ne'
  have h1 := (tendsto_card_powerFree_div hr).comp hN
  have h2 := tendsto_natDiv_div_self (d ^ r)
  refine (h1.mul h2).congr fun n => ?_
  simp only [Function.comp_apply]
  rw [card_powerPart_eq hd]
  rcases Nat.eq_zero_or_pos (n / d ^ r) with h0 | hpos
  · rw [h0]; simp
  · have : ((n / d ^ r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp

/-- An `r`-th-power-free integer is nonzero. -/
theorem IsPowerFree.ne_zero {r s : ℕ} (hs : IsPowerFree r s) : s ≠ 0 := by
  rintro rfl
  have := hs 2 (dvd_zero _)
  omega

/-- The exponents of an `r`-th-power-free integer are below `r`. -/
theorem IsPowerFree.factorization_lt {r s : ℕ} (hr : 1 ≤ r) (hs : IsPowerFree r s) (p : ℕ) :
    s.factorization p < r := by
  by_cases hp : p.Prime
  · by_contra h
    replace h := not_lt.1 h
    have hdvd : p ^ r ∣ s :=
      (hp.pow_dvd_iff_le_factorization (hs.ne_zero)).2 h
    exact hp.one_lt.ne' (hs p hdvd)
  · rw [Nat.factorization_eq_zero_of_not_prime s hp]; omega

/-- **The decomposition `m = dʳ s`, `s` `r`-th-power-free, is unique**, `r ≥ 1`: `dʳ s = eʳ t` with
`s`, `t` `r`-th-power-free forces `d = e` (and `s = t`), the exponent of `p` in `d` being
`⌊v_p(m)/r⌋`. -/
theorem eq_of_pow_mul_eq_pow_mul {r d e s t : ℕ} (hr : 1 ≤ r) (hs : IsPowerFree r s)
    (ht : IsPowerFree r t) (h : d ^ r * s = e ^ r * t) : d = e := by
  have hs0 := hs.ne_zero
  have ht0 := ht.ne_zero
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [zero_pow (by omega), zero_mul, eq_comm, mul_eq_zero] at h
    rcases h with h | h
    · exact (pow_eq_zero_iff (by omega)).1 h |>.symm
    · exact absurd h ht0
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [zero_pow (by omega), zero_mul, mul_eq_zero] at h
    rcases h with h | h
    · exact (pow_eq_zero_iff (by omega)).1 h
    · exact absurd h hs0
  apply Nat.eq_of_factorization_eq hd.ne' he.ne'
  intro p
  have hf := congrArg (fun m => m.factorization p) h
  simp only [Nat.factorization_mul (pow_ne_zero r hd.ne') hs0,
    Nat.factorization_mul (pow_ne_zero r he.ne') ht0, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul] at hf
  have h1 := hs.factorization_lt hr p
  have h2 := ht.factorization_lt hr p
  have key : ∀ a b : ℕ, b < r → (r * a + b) / r = a := fun a b hb => by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]
  have := congrArg (· / r) hf
  rw [key _ _ h1, key _ _ h2] at this
  exact this

/-- **Every `m ≥ 1` is `dʳ` times an `r`-th-power-free integer**, `r ≥ 1`: `d = ∏_p p^{⌊v_p(m)/r⌋}`,
and `m/dʳ` has the exponents `v_p(m) mod r`. -/
theorem exists_pow_mul_isPowerFree {r m : ℕ} (hr : 1 ≤ r) (hm : m ≠ 0) :
    ∃ d s : ℕ, m = d ^ r * s ∧ IsPowerFree r s := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ →₀ ℕ, f = m.factorization.mapRange (· / r) (Nat.zero_div r) :=
    ⟨_, rfl⟩
  have hfp : ∀ p ∈ f.support, p.Prime := fun p hp => by
    rw [hf, Finsupp.mem_support_iff, Finsupp.mapRange_apply] at hp
    by_contra h
    exact hp (by rw [Nat.factorization_eq_zero_of_not_prime m h, Nat.zero_div])
  obtain ⟨d, hd⟩ : ∃ d, d = f.prod (· ^ ·) := ⟨_, rfl⟩
  have hdf : d.factorization = f := hd ▸ Nat.factorization_prod_pow_eq_self hfp
  have hd0 : d ≠ 0 := by
    rw [hd, Finsupp.prod]
    exact Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hfp p hp).ne_zero
  have hle : ∀ p, r * f p ≤ m.factorization p := fun p => by
    rw [hf, Finsupp.mapRange_apply]
    exact Nat.mul_div_le _ _
  have hdvd : d ^ r ∣ m := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero r hd0) hm, Nat.factorization_pow, hdf]
    intro p
    simpa [smul_eq_mul] using hle p
  refine ⟨d, m / d ^ r, (Nat.mul_div_cancel' hdvd).symm, fun e he => ?_⟩
  have hs0 : m / d ^ r ≠ 0 := by
    intro h
    rw [Nat.div_eq_zero_iff_lt (pow_pos (Nat.pos_of_ne_zero hd0) r)] at h
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd) (not_le.2 h)
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at he
    exact hs0 (Nat.eq_zero_of_zero_dvd he)
  apply Nat.eq_of_factorization_eq he0 one_ne_zero
  intro p
  have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero r he0) hs0).2 he p
  rw [Nat.factorization_div hdvd, Nat.factorization_pow, Nat.factorization_pow, hdf] at h1
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.tsub_apply] at h1
  have h2 : m.factorization p - r * f p < r := by
    rw [hf, Finsupp.mapRange_apply]
    have := Nat.mod_add_div (m.factorization p) r
    have := Nat.mod_lt (m.factorization p) (by omega : 0 < r)
    omega
  rw [Nat.factorization_one, Finsupp.zero_apply]
  have : r * e.factorization p < r * 1 := by omega
  have := Nat.lt_of_mul_lt_mul_left this
  omega


/-- **The expected number of returns of the simple random walk**: the visits to `0` at the times
`0, 2, …, 2n` number on average `∑_{k ≤ n} C(2k, k)/4ᵏ = (2n + 1) C(2n, n)/4ⁿ`. -/
theorem sum_choose_div_four_pow (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((2 * k).choose k : ℝ) / 4 ^ k =
      (2 * n + 1) * ((2 * n).choose n : ℝ) / 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.succ_mul_centralBinom_succ n
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    have h' : ((n : ℝ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℝ) =
        2 * (2 * n + 1) * ((2 * n).choose n : ℝ) := by exact_mod_cast h
    have h4 : (4 : ℝ) ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ]; ring
    rw [h4]
    have hp : (0 : ℝ) < 4 ^ n := by positivity
    field_simp
    push_cast
    nlinarith [h']

/-- **The returns grow like `2√(n/π)`**: `(1/√n) ∑_{k ≤ n} C(2k, k)/4ᵏ → 2/√π`, from the closed
form and `C(2n, n)/4ⁿ ~ 1/√(πn)`. -/
theorem tendsto_sum_choose_div_four_pow_div_sqrt :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), ((2 * k).choose k : ℝ) / 4 ^ k) / √(n : ℝ))
      atTop (𝓝 (2 / √π)) := by
  have h := tendsto_sqrt_mul_binomial_half_central
  have hr : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) / n) atTop (𝓝 2) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat).const_add (2 : ℝ)
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by have : 0 < n := hn; positivity
    field_simp
  have := hr.mul h
  rw [show (2 : ℝ) * (1 / √π) = 2 / √π by ring] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 hn'
  rw [sum_choose_div_four_pow, binomial_real_singleton, show 2 * n - n = n by omega]
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc ((2 * n).choose n : ℝ), ← mul_pow,
    show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, one_div_pow]
  field_simp
  nlinarith [hss]


/-- The mean of Banach's matchbox law, by the simple random walk: one less than the mean number
`∑_{k ≤ N} C(2k, k)/4ᵏ` of its returns to `0` by time `2N`, so `~ 2√(N/π)`. -/
theorem tendsto_sum_mul_banach_matchbox_div_sqrt :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.range (N + 1),
      (k : ℝ) * (2 * N - k).choose N / 2 ^ (2 * N - k)) / √(N : ℝ)) atTop (𝓝 (2 / √π)) := by
  have h := tendsto_sum_choose_div_four_pow_div_sqrt
  have h1 : Tendsto (fun N : ℕ => 1 / √(N : ℝ)) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have := h.sub h1
  rw [sub_zero] at this
  refine this.congr fun N => ?_
  rw [sum_mul_banach_matchbox, sum_choose_div_four_pow, Nat.centralBinom_eq_two_mul_choose, sub_div]

/-- The simple random walk strays `~ √(2/π) · √(2n)` from the origin: `E|S₂ₙ|/√(2n) → √(2/π)`,
from `E|S₂ₙ| = 2n C(2n, n)/4ⁿ` and `C(2n, n)/4ⁿ ~ 1/√(πn)`, as the central limit theorem predicts. -/
theorem tendsto_integral_abs_sub_binomial_half_div_sqrt :
    Tendsto (fun n : ℕ => (∫ j, |2 * (j : ℝ) - 2 * n|
      ∂(binomial (2 * n) ⟨1 / 2, by norm_num, by norm_num⟩)) / √(2 * n : ℝ)) atTop
        (𝓝 √(2 / π)) := by
  have h := (tendsto_sqrt_mul_binomial_half_central).const_mul √2
  rw [show √2 * (1 / √π) = √(2 / π) by rw [Real.sqrt_div' _ (le_of_lt Real.pi_pos)]; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [integral_abs_sub_binomial_half, binomial_real_singleton, show 2 * n - n = n by omega,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc ((2 * n).choose n : ℝ), ← mul_pow,
    show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, one_div_pow]
  field_simp
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hn'.le]
  ring

open Finset in
/-- **The Catalan numbers count the Dyck paths**: of the orders of `n` votes for each of two
candidates, `Cₙ` keep the first never behind, the weak ballot theorem at `a = b = n`. -/
theorem card_ballotLead_nonneg_eq_catalan (n : ℕ) :
    #{f : Fin (n + n) → Bool | #{i | f i = true} = n ∧
      ∀ k : Fin (n + n), 0 ≤ ballotLead f (k + 1)} = catalan n := by
  have h := card_ballotLead_nonneg_mul (le_refl n)
  have hc := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul] at hc
  have hn : ((n : ℤ) + 1) ≠ 0 := by positivity
  have : ((#{f : Fin (n + n) → Bool | #{i | f i = true} = n ∧
      ∀ k : Fin (n + n), 0 ≤ ballotLead f (k + 1)} : ℕ) : ℤ) = catalan n := by
    apply mul_right_cancel₀ hn
    rw [h]
    have hc' : ((n : ℤ) + 1) * catalan n = (n + n).choose n := by exact_mod_cast hc
    linear_combination -hc'
  exact_mod_cast this

/-- **The Catalan numbers are asymptotically `4ⁿ/(√π n^{3/2})`**: `n √n · Cₙ/4ⁿ → 1/√π`, from
`(n + 1) Cₙ = C(2n, n)` and `C(2n, n)/4ⁿ ~ 1/√(πn)`; `Cₙ/4ⁿ` is the chance that `2n` fair `±1` steps
form a Dyck path. -/
theorem tendsto_mul_sqrt_mul_catalan_div_four_pow :
    Tendsto (fun n : ℕ => n * √(n : ℝ) * (catalan n : ℝ) / 4 ^ n) atTop (𝓝 (1 / √π)) := by
  have h := tendsto_sqrt_mul_binomial_half_central
  have hr : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
  have := hr.mul h
  rw [one_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hc : ((n : ℝ) + 1) * catalan n = (2 * n).choose n := by
    exact_mod_cast (succ_mul_catalan_eq_centralBinom n).trans (Nat.centralBinom_eq_two_mul_choose n)
  rw [binomial_real_singleton, show 2 * n - n = n by omega, ← hc]
  simp only
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc _ ((1 / 2 : ℝ) ^ n), ← mul_pow,
    show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, one_div_pow]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **The Dyck paths among the fair walks**: the proportion `#{Dyck words of semilength n}/4ⁿ` of the
`±1` walks of `2n` steps that stay `≥ 0` and end at `0` is `~ 1/(√π n^{3/2})`. -/
theorem tendsto_mul_sqrt_mul_card_dyckWord_div_four_pow :
    Tendsto (fun n : ℕ =>
        n * √(n : ℝ) * (Fintype.card {p : DyckWord // p.semilength = n} : ℝ) / 4 ^ n) atTop
      (𝓝 (1 / √π)) := by
  simp_rw [DyckWord.card_dyckWord_semilength_eq_catalan]
  exact tendsto_mul_sqrt_mul_catalan_div_four_pow


/-- **The remainders `n mod k`**: `∑_{k ≤ n} (n mod k) ~ (1 − π²/12) n²`, as
`n mod k = n − k ⌊n/k⌋` and `∑_{k ≤ n} k ⌊n/k⌋ = ∑_{k ≤ n} σ(k) ~ π² n²/12`. -/
theorem tendsto_sum_mod_div_sq :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, ((n % k : ℕ) : ℝ)) / (n : ℝ) ^ 2) atTop
      (𝓝 (1 - π ^ 2 / 12)) := by
  have h := tendsto_sum_sigma_one_div_sq
  refine (tendsto_const_nhds.sub h).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := by have : 0 < n := hn; positivity
  rw [sum_sigma_one_eq_sum_mul_div]
  have hmod : ∀ k : ℕ, ((n % k : ℕ) : ℝ) = n - k * (n / k : ℕ) := fun k => by
    have := Nat.mod_add_div n k
    have h' : ((n % k : ℕ) : ℝ) + k * (n / k : ℕ) = n := by exact_mod_cast this
    linarith
  simp_rw [hmod]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  field_simp
  push_cast
  ring


open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- `φ(k)/k = ∑_{d ∣ k} μ(d)/d`, `k ≥ 1`, by Möbius inversion of `∑_{d ∣ k} φ(d) = k`. -/
theorem totient_div_eq_sum_moebius {k : ℕ} (hk : 0 < k) :
    (Nat.totient k : ℝ) / k = ∑ d ∈ k.divisors, (μ d : ℝ) / d := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (R := ℝ) (f := fun n => (Nat.totient n : ℝ))
    (g := fun n => (n : ℝ))).1 (fun n _ => by exact_mod_cast Nat.sum_totient n) k hk
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b => (μ a : ℝ) * (b : ℝ))] at h
  rw [← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd; positivity
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_div hdk hd0]
  field_simp

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- `∑_{k ≤ n} φ(k)/k = ∑_{d ≤ n} (μ(d)/d) ⌊n/d⌋`. -/
theorem sum_totient_div_eq_sum_moebius (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (Nat.totient k : ℝ) / k =
      ∑ d ∈ Finset.Icc 1 n, (μ d : ℝ) / d * ((n / d : ℕ) : ℝ) := by
  have hk : ∀ k ∈ Finset.Icc 1 n, (Nat.totient k : ℝ) / k =
      ∑ d ∈ Finset.Icc 1 n, if d ∣ k then (μ d : ℝ) / d else 0 := fun k hk => by
    rw [Finset.mem_Icc] at hk
    rw [totient_div_eq_sum_moebius (by omega), ← Finset.sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hk.2⟩, h⟩
    · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
  rw [Finset.sum_congr rfl hk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have : (Finset.Icc 1 n).filter (fun k => d ∣ k) = (Finset.Ioc 0 n).filter (fun k => d ∣ k) := by
    congr 1
  rw [this, Nat.Ioc_filter_dvd_card_eq_div]

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- **The mean of `φ(k)/k` is `6/π²`**: `(1/n) ∑_{k ≤ n} φ(k)/k → ∑_d μ(d)/d² = 6/π²` — the
mean over `k ≤ n` of the chance `φ(k)/k` that a random `a ∈ [1, k]` is coprime to `k`. -/
theorem tendsto_sum_totient_div_div :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (Nat.totient k : ℝ) / k) / n) atTop
      (𝓝 (6 / π ^ 2)) := by
  rw [← tsum_moebius_div_sq]
  set F : ℕ → ℕ → ℝ := fun n d => (μ d : ℝ) / d * (((n / d : ℕ) : ℝ) / n)
  have hF : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (Nat.totient k : ℝ) / k) / n = ∑' d, F n d := fun n => by
    rw [sum_totient_div_eq_sum_moebius, Finset.sum_div, tsum_eq_sum (s := Finset.Icc 1 n)]
    · refine Finset.sum_congr rfl fun d _ => ?_
      simp only [F]; ring
    · intro d hd
      simp only [F]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hd
      rcases hd with h | h
      · have : d = 0 := by omega
        simp [this]
      · simp [Nat.div_eq_of_lt h]
  simp_rw [hF]
  have hg : ∀ d : ℕ, (μ d : ℝ) / (d : ℝ) ^ 2 = (μ d : ℝ) / d * (1 / (d : ℝ)) := fun d => by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have : (d : ℝ) ≠ 0 := by positivity
      field_simp
  simp_rw [hg]
  refine tendsto_tsum_of_dominated_convergence (bound := fun d : ℕ => 1 / (d : ℝ) ^ 2)
    (Real.summable_one_div_nat_pow.2 one_lt_two)
    (fun d => (tendsto_natDiv_div_self d).const_mul _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn d
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have hq0 : 0 ≤ ((n / d : ℕ) : ℝ) / n := by positivity
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [F]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : ((n / d : ℕ) : ℝ) / n ≤ 1 / d := by
    rw [div_le_div_iff₀ hn' hd', one_mul]
    exact_mod_cast Nat.div_mul_le_self n d
  simp only [F, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hd', abs_of_nonneg hq0]
  calc |(μ d : ℝ)| / d * (((n / d : ℕ) : ℝ) / n) ≤ 1 / d * (1 / d) := by gcongr
    _ = 1 / (d : ℝ) ^ 2 := by ring


open Finset in
/-- `∑_{d ≤ n, e ∣ d} 1/d = Hₘ/e`, `m = ⌊n/e⌋`, `e ≥ 1`. -/
theorem sum_dvd_one_div_eq_harmonic {e : ℕ} (he : 0 < e) (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n with e ∣ d, (1 : ℝ) / d = (harmonic (n / e) : ℝ) / e := by
  classical
  have hH : (harmonic (n / e) : ℝ) = ∑ j ∈ Finset.Icc 1 (n / e), 1 / (j : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp_rw [one_div]
  rw [hH, Finset.sum_div]
  refine Finset.sum_nbij' (fun d => d / e) (fun j => e * j) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    obtain ⟨⟨h1, h2⟩, ⟨c, rfl⟩⟩ := hd
    rw [Nat.mul_div_cancel_left _ he]
    refine ⟨?_, (Nat.le_div_iff_mul_le he).2 (by rw [mul_comm]; exact h2)⟩
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp at h1
    · exact hc
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right _ _⟩
    calc e * j ≤ e * (n / e) := Nat.mul_le_mul_left _ hj.2
      _ ≤ n := Nat.mul_div_le n e
  · intro d hd
    simp only [Finset.mem_filter] at hd
    exact Nat.mul_div_cancel' hd.2
  · intro j _
    exact Nat.mul_div_cancel_left _ he
  · intro d hd
    simp only [Finset.mem_filter] at hd
    obtain ⟨c, rfl⟩ := hd.2
    rw [Nat.mul_div_cancel_left _ he]
    have hc : (c : ℝ) ≠ 0 := by
      have := hd.1; rw [Finset.mem_Icc] at this
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp at this
      · exact_mod_cast hc.ne'
    have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
    push_cast
    field_simp

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- `∑_{d ≤ n} φ(d)/d² = ∑_{e ≤ n} (μ(e)/e²) H_{⌊n/e⌋}`. -/
theorem sum_totient_div_sq_eq_sum_moebius (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, (Nat.totient d : ℝ) / (d : ℝ) ^ 2 =
      ∑ e ∈ Finset.Icc 1 n, (μ e : ℝ) / (e : ℝ) ^ 2 * (harmonic (n / e) : ℝ) := by
  classical
  have hk : ∀ d ∈ Finset.Icc 1 n, (Nat.totient d : ℝ) / (d : ℝ) ^ 2 =
      ∑ e ∈ Finset.Icc 1 n, if e ∣ d then (μ e : ℝ) / e * (1 / d) else 0 := fun d hd => by
    rw [Finset.mem_Icc] at hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rw [show (Nat.totient d : ℝ) / (d : ℝ) ^ 2 = (Nat.totient d : ℝ) / d * (1 / d) by
      field_simp, totient_div_eq_sum_moebius (by omega), Finset.sum_mul, ← Finset.sum_filter]
    congr 1
    ext e
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hd.2⟩, h⟩
    · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
  rw [Finset.sum_congr rfl hk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mem_Icc] at he
  rw [← Finset.sum_filter, ← Finset.mul_sum, sum_dvd_one_div_eq_harmonic (by omega)]
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  field_simp


/-- `H_{⌊n/e⌋}/log n → 1` for every `e ≥ 1`. -/
theorem tendsto_harmonic_div_div_log {e : ℕ} (he : 0 < e) :
    Tendsto (fun n : ℕ => (harmonic (n / e) : ℝ) / Real.log n) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => 1 / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hlow : Tendsto (fun n : ℕ => 1 - Real.log e * (1 / Real.log n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul (Real.log e))
  have hup : Tendsto (fun n : ℕ => 1 + 1 / Real.log n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log n := hlog.eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hpos, eventually_ge_atTop 1] with n hn hn1
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 : Real.log n - Real.log e ≤ (harmonic (n / e) : ℝ) := by
      rw [← Real.log_div hn'.ne' he'.ne']
      refine le_trans ?_ (log_add_one_le_harmonic (n / e))
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ he']
      have := Nat.lt_mul_div_succ n he
      push_cast
      nlinarith [show ((n : ℕ) : ℝ) < (e : ℝ) * ((n / e : ℕ) + 1 : ℝ) by exact_mod_cast this]
    rw [le_div_iff₀ hn]
    calc (1 - Real.log e * (1 / Real.log n)) * Real.log n = Real.log n - Real.log e := by
          field_simp
      _ ≤ _ := h1
  · filter_upwards [hpos, eventually_ge_atTop 1] with n hn hn1
    have h2 : Real.log (n / e : ℕ) ≤ Real.log n := by
      rcases Nat.eq_zero_or_pos (n / e) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg n
      · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Nat.div_le_self n e)
    have h1 : (harmonic (n / e) : ℝ) ≤ 1 + Real.log n := by
      have := harmonic_le_one_add_log (n / e)
      linarith
    rw [div_le_iff₀ hn]
    calc (harmonic (n / e) : ℝ) ≤ 1 + Real.log n := h1
      _ = (1 + 1 / Real.log n) * Real.log n := by field_simp; ring

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- **`∑_{d ≤ n} φ(d)/d² ~ (6/π²) log n`**: by `∑ φ(d)/d² = ∑ (μ(e)/e²) H_{⌊n/e⌋}` and dominated
convergence, `H_{⌊n/e⌋}/log n → 1` with the bound `2/e²`. -/
theorem tendsto_sum_totient_div_sq_div_log :
    Tendsto (fun n : ℕ => (∑ d ∈ Finset.Icc 1 n, (Nat.totient d : ℝ) / (d : ℝ) ^ 2) /
      Real.log n) atTop (𝓝 (6 / π ^ 2)) := by
  rw [← tsum_moebius_div_sq]
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℕ → ℝ,
      F = fun n e => (μ e : ℝ) / (e : ℝ) ^ 2 * ((harmonic (n / e) : ℝ) / Real.log n) :=
    ⟨_, rfl⟩
  have hF : ∀ n : ℕ, (∑ d ∈ Finset.Icc 1 n, (Nat.totient d : ℝ) / (d : ℝ) ^ 2) /
      Real.log n = ∑' e, F n e := fun n => by
    rw [sum_totient_div_sq_eq_sum_moebius, Finset.sum_div, tsum_eq_sum (s := Finset.Icc 1 n)]
    · refine Finset.sum_congr rfl fun e _ => ?_
      simp only [hFdef]; ring
    · intro e he
      simp only [hFdef]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at he
      rcases he with h | h
      · have : e = 0 := by omega
        simp [this]
      · simp [Nat.div_eq_of_lt h]
  simp_rw [hF]
  have hg : (∑' e : ℕ, (μ e : ℝ) / (e : ℝ) ^ 2) = ∑' e : ℕ, (μ e : ℝ) / (e : ℝ) ^ 2 * 1 := by
    simp only [mul_one]
  rw [hg]
  refine tendsto_tsum_of_dominated_convergence (bound := fun e : ℕ => 2 * (1 / (e : ℝ) ^ 2))
    ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left 2) (fun e => ?_) ?_
  · rcases Nat.eq_zero_or_pos e with rfl | he
    · simp [hFdef]
    · rw [hFdef]; exact (tendsto_harmonic_div_div_log he).const_mul _
  · have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlog.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn hn1 e
    have hμ : |(μ e : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    have hH0 : 0 ≤ (harmonic (n / e) : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; positivity
    have hlpos : 0 < Real.log n := by linarith
    have hq : (harmonic (n / e) : ℝ) / Real.log n ≤ 2 := by
      rw [div_le_iff₀ hlpos]
      have h1 := harmonic_le_one_add_log (n / e)
      have h2 : Real.log (n / e : ℕ) ≤ Real.log n := by
        rcases Nat.eq_zero_or_pos (n / e) with h0 | h0
        · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg n
        · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Nat.div_le_self n e)
      linarith
    rw [hFdef]
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (e : ℝ)),
      abs_of_nonneg (div_nonneg hH0 hlpos.le)]
    calc |(μ e : ℝ)| / (e : ℝ) ^ 2 * ((harmonic (n / e) : ℝ) / Real.log n)
        ≤ 1 / (e : ℝ) ^ 2 * 2 := by gcongr
      _ = 2 * (1 / (e : ℝ) ^ 2) := by ring


open Finset in
/-- **The gcd sum by the totients**: `∑_{a, b ≤ n} gcd(a, b) = ∑_{d ≤ n} φ(d) ⌊n/d⌋²`, from
`gcd(a, b) = ∑_{d ∣ gcd(a, b)} φ(d)`. -/
theorem sum_gcd_eq_sum_totient (n : ℕ) :
    ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n, (Nat.gcd a b : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, (Nat.totient d : ℝ) * ((n / d : ℕ) : ℝ) ^ 2 := by
  classical
  have hterm : ∀ a ∈ Finset.Icc 1 n, ∀ b ∈ Finset.Icc 1 n, (Nat.gcd a b : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, (if d ∣ a then (1 : ℝ) else 0) * (if d ∣ b then (1 : ℝ) else 0) *
        (Nat.totient d : ℝ) := by
    intro a ha b hb
    rw [Finset.mem_Icc] at ha hb
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ (by omega)
    have h := Nat.sum_totient (Nat.gcd a b)
    have h' : (Nat.gcd a b : ℝ) = ∑ d ∈ (Nat.gcd a b).divisors, (Nat.totient d : ℝ) := by
      exact_mod_cast h.symm
    rw [h']
    have hset : (Nat.gcd a b).divisors = (Finset.Icc 1 n).filter (fun d => d ∣ a ∧ d ∣ b) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega), (Nat.le_of_dvd (by omega) h1).trans ha.2⟩,
          h1, h2⟩
      · rintro ⟨-, h1, h2⟩; exact ⟨⟨h1, h2⟩, hg.ne'⟩
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h1 : d ∣ a <;> by_cases h2 : d ∣ b <;> simp [h1, h2]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl (hterm a ha)]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hprod : ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n,
      (if d ∣ a then (1 : ℝ) else 0) * (if d ∣ b then (1 : ℝ) else 0) * (Nat.totient d : ℝ) =
      (∑ a ∈ Finset.Icc 1 n, (if d ∣ a then (1 : ℝ) else 0)) *
        (∑ b ∈ Finset.Icc 1 n, (if d ∣ b then (1 : ℝ) else 0)) * (Nat.totient d : ℝ) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
  rw [hprod]
  have hc : ∑ a ∈ Finset.Icc 1 n, (if d ∣ a then (1 : ℝ) else 0) = ((n / d : ℕ) : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.Icc 1 n).filter (fun k => d ∣ k) = (Finset.Ioc 0 n).filter (fun k => d ∣ k) := by
      congr 1
    rw [this, Nat.Ioc_filter_dvd_card_eq_div]
  rw [hc, sq]
  ring


/-- **The mean of the gcd** (Cesàro): `(1/n²) ∑_{a, b ≤ n} gcd(a, b) ~ (6/π²) log n`. The sum is
`∑_{d ≤ n} φ(d) ⌊n/d⌋²`, within `2n²` of `n² ∑_{d ≤ n} φ(d)/d²`, and
`∑_{d ≤ n} φ(d)/d² ~ (6/π²) log n`. -/
theorem tendsto_sum_gcd_div_sq_mul_log :
    Tendsto (fun n : ℕ => (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n, (Nat.gcd a b : ℝ)) /
      ((n : ℝ) ^ 2 * Real.log n)) atTop (𝓝 (6 / π ^ 2)) := by
  have hS := tendsto_sum_totient_div_sq_div_log
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => 2 * (1 / Real.log n)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog
    simpa using h.const_mul (2 : ℝ)
  have hlow := hS.sub hinv
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hS ?_ ?_
  all_goals
    filter_upwards [hlog.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hn hn1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have hden : (0 : ℝ) < (n : ℝ) ^ 2 * Real.log n := by positivity
    rw [sum_gcd_eq_sum_totient]
  · -- lower bound
    have hterm : ∀ d ∈ Finset.Icc 1 n, (n : ℝ) ^ 2 * ((Nat.totient d : ℝ) / (d : ℝ) ^ 2) - 2 * n ≤
        (Nat.totient d : ℝ) * ((n / d : ℕ) : ℝ) ^ 2 := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      set x : ℝ := (n : ℝ) / d with hx
      have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hd', one_mul]; exact_mod_cast hd.2
      have hq : x - 1 ≤ ((n / d : ℕ) : ℝ) := by
        have h := Nat.lt_mul_div_succ n (show 0 < d by omega)
        have h' : (n : ℝ) < d * (((n / d : ℕ) : ℝ) + 1) := by exact_mod_cast h
        rw [hx, sub_le_iff_le_add, div_le_iff₀ hd']
        nlinarith
      have hφ : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
      have hφ0 : (0 : ℝ) ≤ Nat.totient d := Nat.cast_nonneg _
      have hsq : x ^ 2 - 2 * x ≤ ((n / d : ℕ) : ℝ) ^ 2 := by nlinarith
      have e1 : (n : ℝ) ^ 2 * ((Nat.totient d : ℝ) / (d : ℝ) ^ 2) =
          (Nat.totient d : ℝ) * x ^ 2 := by
        rw [hx]; field_simp
      have e2 : (Nat.totient d : ℝ) * (2 * x) ≤ 2 * n := by
        rw [hx]
        calc (Nat.totient d : ℝ) * (2 * (n / d)) = 2 * n * ((Nat.totient d : ℝ) / d) := by ring
          _ ≤ 2 * n * 1 := by
            gcongr
            rw [div_le_one hd']; exact hφ
          _ = 2 * n := mul_one _
      rw [e1]
      nlinarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    rw [le_div_iff₀ hden]
    calc ((∑ d ∈ Finset.Icc 1 n, (Nat.totient d : ℝ) / (d : ℝ) ^ 2) / Real.log n -
          2 * (1 / Real.log n)) * ((n : ℝ) ^ 2 * Real.log n)
        = (n : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 1 n, (Nat.totient d : ℝ) / (d : ℝ) ^ 2 -
            n * (2 * n) := by field_simp
      _ ≤ _ := hsum
  · -- upper bound
    have hterm : ∀ d ∈ Finset.Icc 1 n, (Nat.totient d : ℝ) * ((n / d : ℕ) : ℝ) ^ 2 ≤
        (n : ℝ) ^ 2 * ((Nat.totient d : ℝ) / (d : ℝ) ^ 2) := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hq : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
      have hq0 : (0 : ℝ) ≤ ((n / d : ℕ) : ℝ) := Nat.cast_nonneg _
      have e1 : (n : ℝ) ^ 2 * ((Nat.totient d : ℝ) / (d : ℝ) ^ 2) =
          (Nat.totient d : ℝ) * ((n : ℝ) / d) ^ 2 := by field_simp
      rw [e1]
      gcongr
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum
    rw [div_le_iff₀ hden]
    calc _ ≤ (n : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 1 n, (Nat.totient d : ℝ) / (d : ℝ) ^ 2 := hsum
      _ = _ := by field_simp

/-- **`k` has `2^{ω(k)}` squarefree divisors**, `k ≥ 1`: they are the products of the subsets of
its prime factors. -/
theorem card_divisors_filter_squarefree {k : ℕ} (hk : k ≠ 0) :
    (k.divisors.filter Squarefree).card = 2 ^ k.primeFactors.card := by
  have h := Nat.sum_divisors_filter_squarefree hk (f := fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powerset] at h
  rw [h]
  congr 2
  rw [Nat.primeFactors, Nat.factors_eq]
  rfl

open Finset in
/-- `∑_{k ≤ n} 2^{ω(k)} = ∑_{d ≤ n} [d squarefree] ⌊n/d⌋`. -/
theorem sum_two_pow_card_primeFactors_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k.primeFactors.card) =
      ∑ d ∈ Finset.Icc 1 n, (if Squarefree d then (1 : ℝ) else 0) * ((n / d : ℕ) : ℝ) := by
  classical
  have hk : ∀ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k.primeFactors.card) =
      ∑ d ∈ Finset.Icc 1 n, if d ∣ k then (if Squarefree d then (1 : ℝ) else 0) else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have h := card_divisors_filter_squarefree (show k ≠ 0 by omega)
    have h' : ((2 : ℝ) ^ k.primeFactors.card) = ((k.divisors.filter Squarefree).card : ℝ) := by
      rw [h]; push_cast; rfl
    have hset : (Finset.Icc 1 n).filter (· ∣ k) = k.divisors := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hk.2⟩, h⟩
    calc ((2 : ℝ) ^ k.primeFactors.card)
        = ∑ d ∈ k.divisors, (if Squarefree d then (1 : ℝ) else 0) := by
          rw [h', Finset.card_filter]; push_cast; rfl
      _ = ∑ d ∈ (Finset.Icc 1 n).filter (· ∣ k), (if Squarefree d then (1 : ℝ) else 0) := by
          rw [hset]
      _ = _ := Finset.sum_filter _ _
  rw [Finset.sum_congr rfl hk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have : (Finset.Icc 1 n).filter (fun k => d ∣ k) = (Finset.Ioc 0 n).filter (fun k => d ∣ k) := by
    congr 1
  rw [this, Nat.Ioc_filter_dvd_card_eq_div]


open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- `∑_{d ≤ n} [d squarefree]/d = ∑_{e ≤ n} (μ(e)/e²) H_{⌊n/e²⌋}`. -/
theorem sum_squarefree_div_eq_sum_moebius (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, (if Squarefree d then (1 : ℝ) else 0) / d =
      ∑ e ∈ Finset.Icc 1 n, (μ e : ℝ) / (e : ℝ) ^ 2 * (harmonic (n / e ^ 2) : ℝ) := by
  classical
  have hk : ∀ d ∈ Finset.Icc 1 n, (if Squarefree d then (1 : ℝ) else 0) / d =
      ∑ e ∈ Finset.Icc 1 n, if e ^ 2 ∣ d then (μ e : ℝ) * (1 / d) else 0 := fun d hd => by
    rw [Finset.mem_Icc] at hd
    rw [← sum_moebius_sq_dvd (by omega : 0 < d), Finset.sum_div, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun e _ => by ring
    ext e
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨-, -⟩, h⟩
      have he : e ∣ d := (dvd_pow_self e two_ne_zero).trans h
      exact ⟨⟨Nat.pos_of_dvd_of_pos he (by omega), (Nat.le_of_dvd (by omega) he).trans hd.2⟩, h⟩
    · rintro ⟨-, h⟩
      exact ⟨⟨(dvd_pow_self e two_ne_zero).trans h, by omega⟩, h⟩
  rw [Finset.sum_congr rfl hk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.mem_Icc] at he
  rw [← Finset.sum_filter, ← Finset.mul_sum, sum_dvd_one_div_eq_harmonic (pow_pos (by omega) 2)]
  push_cast
  ring

open scoped ArithmeticFunction.Moebius in
open Finset ArithmeticFunction in
/-- **`∑_{d ≤ n} [d squarefree]/d ~ (6/π²) log n`**, by dominated convergence as for
`tendsto_sum_totient_div_sq_div_log`. -/
theorem tendsto_sum_squarefree_div_div_log :
    Tendsto (fun n : ℕ => (∑ d ∈ Finset.Icc 1 n, (if Squarefree d then (1 : ℝ) else 0) / d) /
      Real.log n) atTop (𝓝 (6 / π ^ 2)) := by
  rw [← tsum_moebius_div_sq]
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℕ → ℝ,
      F = fun n e => (μ e : ℝ) / (e : ℝ) ^ 2 * ((harmonic (n / e ^ 2) : ℝ) / Real.log n) :=
    ⟨_, rfl⟩
  have hF : ∀ n : ℕ, (∑ d ∈ Finset.Icc 1 n, (if Squarefree d then (1 : ℝ) else 0) / d) /
      Real.log n = ∑' e, F n e := fun n => by
    rw [sum_squarefree_div_eq_sum_moebius, Finset.sum_div, tsum_eq_sum (s := Finset.Icc 1 n)]
    · refine Finset.sum_congr rfl fun e _ => ?_
      simp only [hFdef]; ring
    · intro e he
      simp only [hFdef]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at he
      rcases he with h | h
      · have : e = 0 := by omega
        simp [this]
      · have : n < e ^ 2 := lt_of_lt_of_le h (Nat.le_self_pow two_ne_zero e)
        simp [Nat.div_eq_of_lt this]
  simp_rw [hF]
  have hg : (∑' e : ℕ, (μ e : ℝ) / (e : ℝ) ^ 2) = ∑' e : ℕ, (μ e : ℝ) / (e : ℝ) ^ 2 * 1 := by
    simp only [mul_one]
  rw [hg]
  refine tendsto_tsum_of_dominated_convergence (bound := fun e : ℕ => 2 * (1 / (e : ℝ) ^ 2))
    ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left 2) (fun e => ?_) ?_
  · rcases Nat.eq_zero_or_pos e with rfl | he
    · simp [hFdef]
    · rw [hFdef]; exact (tendsto_harmonic_div_div_log (pow_pos he 2)).const_mul _
  · have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlog.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn hn1 e
    have hμ : |(μ e : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    have hH0 : 0 ≤ (harmonic (n / e ^ 2) : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; positivity
    have hlpos : 0 < Real.log n := by linarith
    have hq : (harmonic (n / e ^ 2) : ℝ) / Real.log n ≤ 2 := by
      rw [div_le_iff₀ hlpos]
      have h1 := harmonic_le_one_add_log (n / e ^ 2)
      have h2 : Real.log (n / e ^ 2 : ℕ) ≤ Real.log n := by
        rcases Nat.eq_zero_or_pos (n / e ^ 2) with h0 | h0
        · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg n
        · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Nat.div_le_self n _)
      linarith
    rw [hFdef]
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (e : ℝ)),
      abs_of_nonneg (div_nonneg hH0 hlpos.le)]
    calc |(μ e : ℝ)| / (e : ℝ) ^ 2 * ((harmonic (n / e ^ 2) : ℝ) / Real.log n)
        ≤ 1 / (e : ℝ) ^ 2 * 2 := by gcongr
      _ = 2 * (1 / (e : ℝ) ^ 2) := by ring

/-- **The mean number of squarefree divisors**: `(1/n) ∑_{k ≤ n} 2^{ω(k)} ~ (6/π²) log n`, the sum
being `∑_{d ≤ n} [d squarefree] ⌊n/d⌋`, within `n` of `n ∑_{d ≤ n} [d squarefree]/d`. -/
theorem tendsto_sum_two_pow_card_primeFactors_div_mul_log :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k.primeFactors.card)) /
      ((n : ℝ) * Real.log n)) atTop (𝓝 (6 / π ^ 2)) := by
  have hS := tendsto_sum_squarefree_div_div_log
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => 1 / Real.log n) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog
    simpa using h
  have hlow := hS.sub hinv
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hS ?_ ?_
  all_goals
    filter_upwards [hlog.eventually_gt_atTop 0, eventually_ge_atTop 1] with n hn hn1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have hden : (0 : ℝ) < (n : ℝ) * Real.log n := by positivity
    rw [sum_two_pow_card_primeFactors_eq]
  · have hterm : ∀ d ∈ Finset.Icc 1 n,
        (n : ℝ) * ((if Squarefree d then (1 : ℝ) else 0) / d) - 1 ≤
          (if Squarefree d then (1 : ℝ) else 0) * ((n / d : ℕ) : ℝ) := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hq : (n : ℝ) / d - 1 ≤ ((n / d : ℕ) : ℝ) := by
        have h := Nat.lt_mul_div_succ n (show 0 < d by omega)
        have h' : (n : ℝ) < d * (((n / d : ℕ) : ℝ) + 1) := by exact_mod_cast h
        rw [sub_le_iff_le_add, div_le_iff₀ hd']
        nlinarith
      split_ifs
      · rw [mul_div_assoc', mul_one, one_mul]; exact hq
      · simp
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at hsum
    rw [le_div_iff₀ hden]
    calc ((∑ d ∈ Finset.Icc 1 n, (if Squarefree d then (1 : ℝ) else 0) / d) / Real.log n -
          1 / Real.log n) * ((n : ℝ) * Real.log n)
        = (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, (if Squarefree d then (1 : ℝ) else 0) / d - n := by
          field_simp
      _ ≤ _ := hsum
  · have hterm : ∀ d ∈ Finset.Icc 1 n,
        (if Squarefree d then (1 : ℝ) else 0) * ((n / d : ℕ) : ℝ) ≤
          (n : ℝ) * ((if Squarefree d then (1 : ℝ) else 0) / d) := by
      intro d hd
      have hq : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
      split_ifs
      · rw [one_mul, mul_div_assoc', mul_one]; exact hq
      · simp
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum
    rw [div_le_iff₀ hden]
    calc _ ≤ (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, (if Squarefree d then (1 : ℝ) else 0) / d := hsum
      _ = _ := by field_simp

/-- `∫_a^b log x/x dx = (log² b − log² a)/2`, `0 < a ≤ b`. -/
theorem integral_log_div_self {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, Real.log x / x = (Real.log b ^ 2 - Real.log a ^ 2) / 2 := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x => Real.log x ^ 2 / 2) (Real.log x / x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have h := ((Real.hasDerivAt_log hx0.ne').pow 2).div_const 2
    convert h using 1
    field_simp
    push_cast
    ring
  have hcont : ContinuousOn (fun x => Real.log x / x) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact ContinuousOn.div (Real.continuousOn_log.mono fun x hx => (lt_of_lt_of_le ha hx.1).ne')
      continuousOn_id fun x hx => (lt_of_lt_of_le ha hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  ring

/-- **`∑_{d ≤ n} log d/d = log² n/2 + O(1)`**: `log x/x` decreases on `[e, ∞)`, so for `n ≥ 3` the
sum is within `log² 3/2 + log 2/2 + log 3/3` of `∫_3^n log x/x dx`. -/
theorem abs_sum_log_div_sub_le (n : ℕ) (hn : 3 ≤ n) :
    |∑ d ∈ Finset.Icc 1 n, Real.log d / d - Real.log n ^ 2 / 2| ≤
      Real.log 3 ^ 2 / 2 + Real.log 2 / 2 + Real.log 3 / 3 := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 3 := ⟨n - 3, by omega⟩
  set f : ℝ → ℝ := fun x => Real.log x / x with hf
  have hanti : AntitoneOn f (Set.Icc (3 : ℝ) (3 + a)) := by
    refine Real.log_div_self_antitoneOn.mono fun x hx => ?_
    have : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    exact le_trans this hx.1
  have hsplit : ∑ d ∈ Finset.Icc 1 (a + 3), Real.log d / d =
      f 1 + f 2 + ∑ i ∈ Finset.range (a + 1), f (3 + i) := by
    have h1 : Finset.Icc 1 (a + 3) = {1, 2} ∪ Finset.Ico 3 (a + 4) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Ico]; omega
    rw [h1, Finset.sum_union (by
      simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico]
      omega), Finset.sum_pair (by norm_num), Finset.sum_Ico_eq_sum_range,
      show a + 4 - 3 = a + 1 by omega]
    simp only [hf]; push_cast; ring_nf
  have hint := integral_log_div_self (a := 3) (b := 3 + a) (by norm_num) (by linarith)
  have hlow := hanti.integral_le_sum
  have hup := hanti.sum_le_integral
  have hf0 : ∀ x : ℝ, 1 ≤ x → 0 ≤ f x := fun x hx => by
    simp only [hf]; exact div_nonneg (Real.log_nonneg hx) (by linarith)
  have hsum1 : ∑ i ∈ Finset.range (a + 1), f (3 + i) =
      ∑ i ∈ Finset.range a, f (3 + i) + f (3 + a) := Finset.sum_range_succ _ _
  have hsum2 : ∑ i ∈ Finset.range (a + 1), f (3 + i) =
      f 3 + ∑ i ∈ Finset.range a, f (3 + ↑(i + 1)) := by
    rw [Finset.sum_range_succ']; push_cast; simp only [add_zero]; ring
  have hfa : 0 ≤ f (3 + a) := hf0 _ (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)])
  have hf1 : f 1 = 0 := by simp [hf]
  have hf2 : f 2 = Real.log 2 / 2 := rfl
  have hf3 : f 3 = Real.log 3 / 3 := rfl
  have hn : ((a + 3 : ℕ) : ℝ) = 3 + a := by push_cast; ring
  rw [hsplit, hn, hf1, hf2]
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith


open Finset in
/-- `∑_{k ≤ n} τ(k)/k = ∑_{d ≤ n} H_{⌊n/d⌋}/d`. -/
theorem sum_card_divisors_div_eq_sum_harmonic (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k.divisors.card : ℝ) / k =
      ∑ d ∈ Finset.Icc 1 n, (harmonic (n / d) : ℝ) / d := by
  classical
  have hk : ∀ k ∈ Finset.Icc 1 n, (k.divisors.card : ℝ) / k =
      ∑ d ∈ Finset.Icc 1 n, if d ∣ k then (1 : ℝ) / k else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hset : (Finset.Icc 1 n).filter (· ∣ k) = k.divisors := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hk.2⟩, h⟩
    rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [Finset.sum_congr rfl hk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Icc] at hd
  rw [← Finset.sum_filter, sum_dvd_one_div_eq_harmonic (by omega)]

/-- **The mean of `τ(k)/k`** (Dirichlet): `∑_{k ≤ n} τ(k)/k ~ log² n/2`. The sum is
`∑_{d ≤ n} H_{⌊n/d⌋}/d`, between `log n · Hₙ − L(n)` and `(1 + log n) Hₙ − L(n)`,
`L(n) = ∑_{d ≤ n} log d/d = log² n/2 + O(1)`. -/
theorem tendsto_sum_card_divisors_div_div_log_sq :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (k.divisors.card : ℝ) / k) /
      Real.log n ^ 2) atTop (𝓝 (1 / 2)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => 1 / Real.log n) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlog
    simpa using h
  have hH : Tendsto (fun n : ℕ => (harmonic n : ℝ) / Real.log n) atTop (𝓝 1) := by
    simpa using tendsto_harmonic_div_div_log (e := 1) one_pos
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Real.log 3 ^ 2 / 2 + Real.log 2 / 2 + Real.log 3 / 3 := ⟨_, rfl⟩
  have hinv2 : Tendsto (fun n : ℕ => C * (1 / Real.log n) ^ 2) atTop (𝓝 0) := by
    simpa using (hinv.pow 2).const_mul C
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log n := hlog.eventually_gt_atTop 0
  -- `L(n)/log² n → 1/2`
  have hE : Tendsto (fun n : ℕ => (∑ d ∈ Finset.Icc 1 n, Real.log d / d - Real.log n ^ 2 / 2) /
      Real.log n ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hinv2
    filter_upwards [hpos, eventually_ge_atTop 3] with n hn hn3
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < Real.log n ^ 2),
      div_le_iff₀ (by positivity : (0 : ℝ) < Real.log n ^ 2)]
    have := abs_sum_log_div_sub_le n hn3
    rw [← hC] at this
    calc _ ≤ C := this
      _ = C * (1 / Real.log n) ^ 2 * Real.log n ^ 2 := by field_simp
  have hL : Tendsto (fun n : ℕ => (∑ d ∈ Finset.Icc 1 n, Real.log d / d) / Real.log n ^ 2)
      atTop (𝓝 (1 / 2)) := by
    have := hE.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [hpos] with n hn
    field_simp
    ring
  have hlowT := hH.sub hL
  have hupT := (hH.add (hH.mul hinv)).sub hL
  norm_num at hlowT hupT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowT hupT ?_ ?_
  all_goals
    filter_upwards [hpos, eventually_ge_atTop 1] with n hn hn1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have hHn : (harmonic n : ℝ) = ∑ d ∈ Finset.Icc 1 n, 1 / (d : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; simp_rw [one_div]
    rw [sum_card_divisors_div_eq_sum_harmonic]
  · have hterm : ∀ d ∈ Finset.Icc 1 n, Real.log n * (1 / (d : ℝ)) - Real.log d / d ≤
        (harmonic (n / d) : ℝ) / d := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have h1 : Real.log n - Real.log d ≤ (harmonic (n / d) : ℝ) := by
        rw [← Real.log_div hn'.ne' hd'.ne']
        refine le_trans ?_ (log_add_one_le_harmonic (n / d))
        apply Real.log_le_log (by positivity)
        rw [div_le_iff₀ hd']
        have := Nat.lt_mul_div_succ n (show 0 < d by omega)
        push_cast
        nlinarith [show ((n : ℕ) : ℝ) < (d : ℝ) * ((n / d : ℕ) + 1 : ℝ) by exact_mod_cast this]
      calc Real.log n * (1 / (d : ℝ)) - Real.log d / d = (Real.log n - Real.log d) / d := by ring
        _ ≤ _ := div_le_div_of_nonneg_right h1 hd'.le
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hHn] at hsum
    rw [le_div_iff₀ (by positivity)]
    calc ((harmonic n : ℝ) / Real.log n -
          (∑ d ∈ Finset.Icc 1 n, Real.log d / d) / Real.log n ^ 2) * Real.log n ^ 2
        = Real.log n * (harmonic n : ℝ) - ∑ d ∈ Finset.Icc 1 n, Real.log d / d := by
          field_simp
      _ ≤ _ := hsum
  · have hterm : ∀ d ∈ Finset.Icc 1 n, (harmonic (n / d) : ℝ) / d ≤
        (1 + Real.log n) * (1 / (d : ℝ)) - Real.log d / d := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hq : (1 : ℝ) ≤ ((n / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_div_iff_mul_le (show 0 < d by omega)).2 (by omega)
      have h1 : (harmonic (n / d) : ℝ) ≤ 1 + (Real.log n - Real.log d) := by
        refine (harmonic_le_one_add_log (n / d)).trans ?_
        rw [← Real.log_div hn'.ne' hd'.ne']
        gcongr
        exact Nat.cast_div_le
      calc (harmonic (n / d) : ℝ) / d ≤ (1 + (Real.log n - Real.log d)) / d :=
            div_le_div_of_nonneg_right h1 hd'.le
        _ = _ := by ring
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hHn] at hsum
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ (1 + Real.log n) * (harmonic n : ℝ) - ∑ d ∈ Finset.Icc 1 n, Real.log d / d := hsum
      _ = _ := by field_simp; ring

open scoped ArithmeticFunction.sigma in
open Finset ArithmeticFunction in
/-- `∑_{k ≤ n} σ(k)/k² = ∑_{d ≤ n} H_{⌊n/d⌋}/d²`. -/
theorem sum_sigma_one_div_sq_eq_sum_harmonic (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (σ 1 k : ℝ) / (k : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 n, (harmonic (n / d) : ℝ) / (d : ℝ) ^ 2 := by
  classical
  have hk : ∀ k ∈ Finset.Icc 1 n, (σ 1 k : ℝ) / (k : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 n, if d ∣ k then 1 / (d : ℝ) * (1 / k) else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hset : (Finset.Icc 1 n).filter (· ∣ k) = k.divisors := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hk.2⟩, h⟩
    rw [← Finset.sum_filter, hset, ← Finset.sum_mul, ← sigma_one_div_eq_sum_divisors (by omega)]
    field_simp
  rw [Finset.sum_congr rfl hk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Icc] at hd
  rw [← Finset.sum_filter, ← Finset.mul_sum, sum_dvd_one_div_eq_harmonic (by omega)]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  field_simp

open scoped ArithmeticFunction.sigma in
open Finset ArithmeticFunction in
/-- **`∑_{k ≤ n} σ(k)/k² ~ (π²/6) log n`**: by `∑_{d ≤ n} H_{⌊n/d⌋}/d²` and dominated
convergence, `H_{⌊n/d⌋}/log n → 1` with the bound `2/d²`. -/
theorem tendsto_sum_sigma_one_div_sq_div_log :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (σ 1 k : ℝ) / (k : ℝ) ^ 2) / Real.log n)
      atTop (𝓝 (π ^ 2 / 6)) := by
  rw [← hasSum_zeta_two.tsum_eq]
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℕ → ℝ,
      F = fun (n d : ℕ) => 1 / (d : ℝ) ^ 2 * ((harmonic (n / d) : ℝ) / Real.log n) :=
    ⟨_, rfl⟩
  have hF : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (σ 1 k : ℝ) / (k : ℝ) ^ 2) / Real.log n =
      ∑' d, F n d := fun n => by
    rw [sum_sigma_one_div_sq_eq_sum_harmonic, Finset.sum_div, tsum_eq_sum (s := Finset.Icc 1 n)]
    · refine Finset.sum_congr rfl fun d _ => ?_
      simp only [hFdef]; ring
    · intro d hd
      simp only [hFdef]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hd
      rcases hd with h | h
      · have : d = 0 := by omega
        simp [this]
      · simp [Nat.div_eq_of_lt h]
  simp_rw [hF]
  have hg : (∑' d : ℕ, 1 / (d : ℝ) ^ 2) = ∑' d : ℕ, 1 / (d : ℝ) ^ 2 * 1 := by simp only [mul_one]
  rw [hg]
  refine tendsto_tsum_of_dominated_convergence (bound := fun d : ℕ => 2 * (1 / (d : ℝ) ^ 2))
    ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left 2) (fun d => ?_) ?_
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [hFdef]
    · rw [hFdef]; exact (tendsto_harmonic_div_div_log hd).const_mul _
  · have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlog.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hn hn1 d
    have hH0 : 0 ≤ (harmonic (n / d) : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; positivity
    have hlpos : 0 < Real.log n := by linarith
    have hq : (harmonic (n / d) : ℝ) / Real.log n ≤ 2 := by
      rw [div_le_iff₀ hlpos]
      have h1 := harmonic_le_one_add_log (n / d)
      have h2 : Real.log (n / d : ℕ) ≤ Real.log n := by
        rcases Nat.eq_zero_or_pos (n / d) with h0 | h0
        · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg n
        · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Nat.div_le_self n _)
      linarith
    rw [hFdef]
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc 1 / (d : ℝ) ^ 2 * ((harmonic (n / d) : ℝ) / Real.log n)
        ≤ 1 / (d : ℝ) ^ 2 * 2 := by gcongr
      _ = 2 * (1 / (d : ℝ) ^ 2) := by ring

open scoped ArithmeticFunction.zeta LSeries.notation in
open ArithmeticFunction LSeries in
/-- **`∑_d 2^{ω(d)}/dᵏ = ζ(k)²/ζ(2k)`**, `k ≥ 2`: `2^{ω}` counts the squarefree divisors, so it is
`μ² ⍟ ζ`. -/
theorem tsum_two_pow_card_primeFactors_div_pow {k : ℕ} (hk : 2 ≤ k) :
    ∑' d : ℕ, (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ k =
      (∑' d : ℕ, 1 / (d : ℝ) ^ k) ^ 2 / ∑' d : ℕ, 1 / (d : ℝ) ^ (2 * k) := by
  classical
  have hk' : 1 < ((k : ℂ)).re := by simp; exact_mod_cast (show 1 < k by omega)
  have hsz := LSeriesSummable_zeta_iff.mpr hk'
  have hsq : LSeriesSummable (fun n => (((if Squarefree n then (1 : ℝ) else 0) : ℝ) : ℂ)) k :=
    LSeriesSummable_of_le_const_mul_rpow (x := 1) hk' ⟨1, fun n _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, sub_self, Real.rpow_zero, mul_one]
      split_ifs <;> simp⟩
  have h := LSeries_convolution' hsq hsz
  -- the convolution off `0`; at `0` both sides vanish in the L-series
  have hconv : ∀ n ≠ 0, ((fun n => (((if Squarefree n then (1 : ℝ) else 0) : ℝ) : ℂ)) ⍟
      (fun n => ((ζ n : ℕ) : ℂ))) n = (((2 : ℝ) ^ n.primeFactors.card : ℝ) : ℂ) := by
    intro n hn
    rw [LSeries.convolution_def]
    show ∑ p ∈ n.divisorsAntidiagonal, _ = _
    rw [← Nat.map_div_right_divisors, Finset.sum_map]
    have h1 : ∑ d ∈ n.divisors, (((if Squarefree d then (1 : ℝ) else 0) : ℝ) : ℂ) *
        ((ζ (n / d) : ℕ) : ℂ) =
          ∑ d ∈ n.divisors, (((if Squarefree d then (1 : ℝ) else 0) : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun d hd => by
        have hq0 : n / d ≠ 0 :=
          (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
        rw [ArithmeticFunction.zeta_apply_ne hq0]; simp
    show ∑ d ∈ n.divisors, (((if Squarefree d then (1 : ℝ) else 0) : ℝ) : ℂ) *
        ((ζ (n / d) : ℕ) : ℂ) = _
    rw [h1, ← Complex.ofReal_sum]
    congr 1
    have hc := card_divisors_filter_squarefree hn
    rw [Finset.card_filter] at hc
    exact_mod_cast hc
  have hL : LSeries ((fun n => (((if Squarefree n then (1 : ℝ) else 0) : ℝ) : ℂ)) ⍟
      (fun n => ((ζ n : ℕ) : ℂ))) k =
      LSeries (fun n => (((if n = 0 then 0 else (2 : ℝ) ^ n.primeFactors.card) : ℝ) : ℂ)) k :=
    LSeries_congr (fun {n} hn => by rw [hconv n hn]; simp [hn]) k
  rw [hL] at h
  have hz : LSeries (fun n => ((ζ n : ℕ) : ℂ)) k = ((∑' d : ℕ, 1 / (d : ℝ) ^ k : ℝ) : ℂ) := by
    have := LSeries_ofReal_natCast (f := fun n => (ζ n : ℝ)) (by simp) k
    rw [show (fun n => ((ζ n : ℕ) : ℂ)) = fun n => (((ζ n : ℝ)) : ℂ) by funext n; push_cast; rfl,
      this]
    congr 1
    refine tsum_congr fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [zero_pow (by omega : k ≠ 0)]
    · rw [ArithmeticFunction.zeta_apply_ne hd.ne']
      simp
  have hsf := LSeries_ofReal_natCast (f := fun n : ℕ => if Squarefree n then (1 : ℝ) else 0)
    (by simp) k
  have hw := LSeries_ofReal_natCast
    (f := fun n : ℕ => if n = 0 then 0 else (2 : ℝ) ^ n.primeFactors.card) (by simp) k
  rw [hw, hsf, hz, tsum_squarefree_div_pow hk] at h
  have h' : (∑' d : ℕ, (if d = 0 then 0 else (2 : ℝ) ^ d.primeFactors.card) / (d : ℝ) ^ k) =
      (∑' d : ℕ, 1 / (d : ℝ) ^ k) / (∑' d : ℕ, 1 / (d : ℝ) ^ (2 * k)) *
        (∑' d : ℕ, 1 / (d : ℝ) ^ k) := by exact_mod_cast h
  have he : (∑' d : ℕ, (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ k) =
      ∑' d : ℕ, (if d = 0 then 0 else (2 : ℝ) ^ d.primeFactors.card) / (d : ℝ) ^ k :=
    tsum_congr fun d => by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp [zero_pow (by omega : k ≠ 0)]
      · simp [hd.ne']
  rw [he, h']
  ring

/-- `∑_d 2^{ω(d)}/d² = ζ(2)²/ζ(4) = 5/2`. -/
theorem tsum_two_pow_card_primeFactors_div_sq :
    ∑' d : ℕ, (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ 2 = 5 / 2 := by
  rw [tsum_two_pow_card_primeFactors_div_pow le_rfl, show 2 * 2 = 4 from rfl,
    hasSum_zeta_two.tsum_eq, hasSum_zeta_four.tsum_eq]
  have : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring


/-- **Cantelli's inequality**, the one-sided Chebyshev inequality: `P(X ≥ m + t) ≤ σ²/(σ² + t²)`
for `X ∈ L²` of mean `m` and variance `σ²`, `t > 0`. Markov's inequality for `(X − m + u)²`,
`u = σ²/t`, as `X − m ≥ t` forces `(X − m + u)² ≥ (t + u)²` and `E(X − m + u)² = σ² + u²`. -/
theorem measureReal_mean_add_le_cantelli {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | (∫ x, X x ∂μ) + t ≤ X ω} ≤
      (∫ ω, (X ω - ∫ x, X x ∂μ) ^ 2 ∂μ) / ((∫ ω, (X ω - ∫ x, X x ∂μ) ^ 2 ∂μ) + t ^ 2) := by
  set m := ∫ x, X x ∂μ
  set v := ∫ ω, (X ω - m) ^ 2 ∂μ
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hd : MemLp (fun ω => X ω - m) 2 μ := hX.sub (memLp_const m)
  have hv : 0 ≤ v := integral_nonneg fun ω => sq_nonneg _
  set u := v / t
  have hu : 0 ≤ u := div_nonneg hv ht.le
  have hdu : MemLp (fun ω => X ω - m + u) 2 μ := hd.add (memLp_const u)
  have hint : Integrable (fun ω => (X ω - m + u) ^ 2) μ := hdu.integrable_sq
  -- the second moment of the shifted variable
  have hE : ∫ ω, (X ω - m + u) ^ 2 ∂μ = v + u ^ 2 := by
    have hc : ∫ ω, (X ω - m) ∂μ = 0 := by
      rw [integral_sub hX1 (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
    have e : ∀ ω, (X ω - m + u) ^ 2 = (X ω - m) ^ 2 + 2 * u * (X ω - m) + u ^ 2 := fun ω => by ring
    simp_rw [e]
    have I1 : Integrable (fun ω => (X ω - m) ^ 2) μ := hd.integrable_sq
    have I2 : Integrable (fun ω => 2 * u * (X ω - m)) μ := (hd.integrable one_le_two).const_mul _
    rw [integral_add (f := fun ω => (X ω - m) ^ 2 + 2 * u * (X ω - m)) (I1.add I2)
      (integrable_const _), integral_add I1 I2, integral_const_mul, hc,
      integral_const, probReal_univ, one_smul]
    ring
  -- the event inside the Markov event
  have hsub : {ω | m + t ≤ X ω} ⊆ {ω | (t + u) ^ 2 ≤ (X ω - m + u) ^ 2} := fun ω hω => by
    simp only [mem_ofPred_eq] at hω ⊢
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) hint
    ((t + u) ^ 2)
  rw [hE] at hM
  have htu : 0 < (t + u) ^ 2 := by positivity
  have hP : μ.real {ω | m + t ≤ X ω} ≤ (v + u ^ 2) / (t + u) ^ 2 := by
    rw [le_div_iff₀ htu]
    calc μ.real {ω | m + t ≤ X ω} * (t + u) ^ 2
        ≤ μ.real {ω | (t + u) ^ 2 ≤ (X ω - m + u) ^ 2} * (t + u) ^ 2 := by
          exact mul_le_mul_of_nonneg_right (measureReal_mono hsub (measure_ne_top _ _)) htu.le
      _ ≤ v + u ^ 2 := by linarith
  refine hP.trans (le_of_eq ?_)
  have hvt : v + t ^ 2 ≠ 0 := by positivity
  simp only [u]
  field_simp
  ring

/-- **The Paley–Zygmund inequality**: `(1 − θ)² (E Z)² ≤ E[Z²] · P(Z > θ E Z)` for a nonnegative
measurable `Z ∈ L²` and `0 ≤ θ ≤ 1`. On `A = {Z > θ E Z}`, `E[Z 1_A] ≥ (1 − θ) E Z`, and
`E[Z 1_A]² ≤ E[Z²] P(A)` from `0 ≤ ∫_A (Z − s)²`, `s = E[Z 1_A]/P(A)`. -/
theorem sq_mul_sq_integral_le_paley_zygmund {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZm : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hZ : MemLp Z 2 μ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) ^ 2 * (∫ ω, Z ω ∂μ) ^ 2 ≤
      (∫ ω, Z ω ^ 2 ∂μ) * μ.real {ω | θ * ∫ x, Z x ∂μ < Z ω} := by
  set m := ∫ ω, Z ω ∂μ
  set A := {ω | θ * m < Z ω}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hZm
  have hZ1 : Integrable Z μ := hZ.integrable one_le_two
  have hZ2 : Integrable (fun ω => Z ω ^ 2) μ := hZ.integrable_sq
  have hm : 0 ≤ m := integral_nonneg hZ0
  -- the part off `A`
  have hoff : ∫ ω in Aᶜ, Z ω ∂μ ≤ θ * m := by
    calc ∫ ω in Aᶜ, Z ω ∂μ ≤ ∫ ω in Aᶜ, θ * m ∂μ := by
          refine setIntegral_mono_on hZ1.integrableOn (integrable_const _).integrableOn
            hA.compl fun ω hω => ?_
          simp only [A, mem_compl_iff, mem_ofPred_eq, not_lt] at hω
          exact hω
      _ = θ * m * μ.real Aᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ θ * m := by
          have := measureReal_le_one (μ := μ) (s := Aᶜ)
          nlinarith [mul_nonneg hθ0 hm, measureReal_nonneg (μ := μ) (s := Aᶜ)]
  have hon : (1 - θ) * m ≤ ∫ ω in A, Z ω ∂μ := by
    have := integral_add_compl hA hZ1
    linarith
  -- Cauchy–Schwarz on `A`
  have hcs : (∫ ω in A, Z ω ∂μ) ^ 2 ≤ μ.real A * ∫ ω in A, Z ω ^ 2 ∂μ := by
    set p := μ.real A
    set a := ∫ ω in A, Z ω ∂μ
    rcases (measureReal_nonneg (μ := μ) (s := A)).eq_or_lt with hp | hp
    · have h0 : μ A = 0 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
        simp [← measureReal_def, ← hp]
      have : a = 0 := by simp only [a]; rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure]
      rw [this, show p = 0 from hp.symm]; simp
    · set s := a / p
      have hq : 0 ≤ ∫ ω in A, (Z ω - s) ^ 2 ∂μ := setIntegral_nonneg hA fun ω _ => sq_nonneg _
      have e : ∀ ω, (Z ω - s) ^ 2 = Z ω ^ 2 - 2 * s * Z ω + s ^ 2 := fun ω => by ring
      simp_rw [e] at hq
      have I : Integrable (fun ω => Z ω ^ 2 - 2 * s * Z ω) μ := hZ2.sub (hZ1.const_mul _)
      have I' : Integrable (fun ω => 2 * s * Z ω) μ := hZ1.const_mul _
      rw [integral_add I.integrableOn (integrable_const _).integrableOn,
        integral_sub hZ2.integrableOn I'.integrableOn, integral_const_mul,
        setIntegral_const, smul_eq_mul] at hq
      have hs : s * p = a := div_mul_cancel₀ a hp.ne'
      have : a ^ 2 = s * a * p := by rw [← hs]; ring
      nlinarith
  have hA2 : ∫ ω in A, Z ω ^ 2 ∂μ ≤ ∫ ω, Z ω ^ 2 ∂μ :=
    setIntegral_le_integral hZ2 (Eventually.of_forall fun ω => sq_nonneg _)
  have hpos : 0 ≤ (1 - θ) * m := mul_nonneg (by linarith) hm
  calc (1 - θ) ^ 2 * m ^ 2 = ((1 - θ) * m) ^ 2 := by ring
    _ ≤ (∫ ω in A, Z ω ∂μ) ^ 2 := pow_le_pow_left₀ hpos hon 2
    _ ≤ μ.real A * ∫ ω in A, Z ω ^ 2 ∂μ := hcs
    _ ≤ μ.real A * ∫ ω, Z ω ^ 2 ∂μ := mul_le_mul_of_nonneg_left hA2 measureReal_nonneg
    _ = (∫ ω, Z ω ^ 2 ∂μ) * μ.real A := mul_comm _ _


/-- **The primes have density zero**: `π(n)/n → 0` — a random integer in `[1, n]` is prime with
probability tending to `0` — from Chebyshev's `π(n) ≤ log 4 · n/log √n + √n` (mathlib). -/
theorem tendsto_primeCounting_div :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log √(n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((Real.tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ => Real.log 4 / Real.log √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have h2 : Tendsto (fun n : ℕ => 1 / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((Real.tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop)
  have hU := h1.add h2
  rw [add_zero] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have h := Chebyshev.pi_le_log4_mul_div hn'
    rw [Nat.floor_natCast] at h
    have hnpos : (0 : ℝ) < n := by linarith
    rw [div_le_iff₀ hnpos]
    calc (Nat.primeCounting n : ℝ) ≤ Real.log 4 * n / Real.log √(n : ℝ) + √(n : ℝ) := h
      _ = (Real.log 4 / Real.log √(n : ℝ) + 1 / √(n : ℝ)) * n := by
          rw [add_mul, one_div_mul_eq_div, Real.div_sqrt]
          ring

/-- `C(−1/2, k) = (−1/4)ᵏ C(2k, k)`. -/
theorem ringChoose_neg_half (k : ℕ) :
    Ring.choose (-(1 / 2) : ℝ) k = (-(1 / 4)) ^ k * (k.centralBinom : ℝ) := by
  -- `C(a, m) m! = (a)_m`, the falling factorial
  have hP : ∀ m : ℕ, Ring.choose (-(1 / 2) : ℝ) m * m ! =
      (descPochhammer ℤ m).smeval (-(1 / 2) : ℝ) := fun m => by
    rw [Ring.choose_eq_smul, smul_eq_mul, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := hP (k + 1)
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, npow_one, npow_zero, nsmul_one, ← hP k,
      ih, Nat.factorial_succ, Nat.cast_mul] at hrec
    have hc' : ((k + 1 : ℕ) : ℝ) * ((k + 1).centralBinom : ℝ) =
        2 * (2 * k + 1) * k.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hk : (k ! : ℝ) ≠ 0 := by positivity
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have : Ring.choose (-(1 / 2) : ℝ) (k + 1) * ((k + 1 : ℕ) : ℝ) =
        (-(1 / 4)) ^ k * k.centralBinom * (-(1 / 2) - k) := by
      apply mul_right_cancel₀ hk
      linear_combination hrec
    apply mul_right_cancel₀ hk1
    rw [this, mul_assoc _ _ ((k + 1 : ℕ) : ℝ), mul_comm _ ((k + 1 : ℕ) : ℝ), hc', pow_succ]
    ring

/-- **The convolution of the central binomial coefficients**:
`∑_{k ≤ n} C(2k, k) C(2n − 2k, n − k) = 4ⁿ`, the Chu–Vandermonde identity at `−1/2 + −1/2 = −1`,
since `C(−1/2, k) = (−1/4)ᵏ C(2k, k)` and `C(−1, n) = (−1)ⁿ`. -/
theorem sum_centralBinom_mul_centralBinom (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), k.centralBinom * (n - k).centralBinom = 4 ^ n := by
  have h := Ring.add_choose_eq (r := (-(1 / 2) : ℝ)) (s := -(1 / 2)) n (Commute.refl _)
  rw [show (-(1 / 2) : ℝ) + -(1 / 2) = -1 by norm_num, Ring.choose_neg, add_sub_cancel_left,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => Ring.choose (-(1 / 2) : ℝ) i * Ring.choose (-(1 / 2) : ℝ) j)] at h
  simp only [ringChoose_neg_half] at h
  have hsum : ∑ k ∈ Finset.range (n + 1), (-(1 / 4) : ℝ) ^ k * (k.centralBinom : ℝ) *
      ((-(1 / 4)) ^ (n - k) * ((n - k).centralBinom : ℝ)) =
      (-(1 / 4)) ^ n * ∑ k ∈ Finset.range (n + 1), (k.centralBinom : ℝ) * (n - k).centralBinom := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [show (-(1 / 4) : ℝ) ^ n = (-(1 / 4)) ^ k * (-(1 / 4)) ^ (n - k) by
      rw [← pow_add, Nat.add_sub_cancel' hkn]]
    ring
  rw [hsum, Int.negOnePow_def, Units.smul_def, zsmul_eq_mul, mul_one] at h
  have h4 : ((4 ^ n : ℕ) : ℝ) * (-(1 / 4)) ^ n = (-1) ^ n := by
    rw [Nat.cast_pow, ← mul_pow]
    norm_num
  have : ((∑ k ∈ Finset.range (n + 1), k.centralBinom * (n - k).centralBinom : ℕ) : ℝ) =
      ((4 ^ n : ℕ) : ℝ) := by
    push_cast
    apply mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-(1 / 4) : ℝ) ≠ 0))
    have e : ((((-1 : ℤˣ) ^ (n : ℤ) : ℤˣ) : ℤ) : ℝ) = (-1) ^ n := by simp
    rw [← h, e]
    push_cast at h4
    linear_combination (-1 : ℝ) * h4
  exact_mod_cast this

/-- **The discrete arcsine law is a law**: with `u₂ₖ = C(2k, k)/4ᵏ` the probability that a simple
random walk is at `0` at time `2k`, `∑_{k ≤ n} u₂ₖ u₂ₙ₋₂ₖ = 1`. -/
theorem sum_centralBinom_div_mul_centralBinom_div (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (k.centralBinom : ℝ) / 4 ^ k * ((n - k).centralBinom / 4 ^ (n - k)) = 1 := by
  have h : ((∑ k ∈ Finset.range (n + 1), k.centralBinom * (n - k).centralBinom : ℕ) : ℝ) =
      ((4 ^ n : ℕ) : ℝ) := by
    rw [sum_centralBinom_mul_centralBinom]
  push_cast at h
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  rw [← div_self h4]
  nth_rewrite 1 [← h]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [show (4 : ℝ) ^ n = 4 ^ k * 4 ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hkn]]
  field_simp

/-- Independence survives a measure-preserving change of variables: if `f, g` are independent
under `μ` and `S` preserves `μ`, so are `f ∘ S, g ∘ S`. -/
theorem indepFun_comp_measurePreserving {Ω β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} {f : Ω → β} {g : Ω → γ} {S : Ω → Ω}
    (h : IndepFun f g μ) (hS : MeasurePreserving S μ μ) (hf : Measurable f) (hg : Measurable g) :
    IndepFun (f ∘ S) (g ∘ S) μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  rw [preimage_comp, preimage_comp, ← preimage_inter,
    hS.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet,
    hS.measure_preimage (hf hs).nullMeasurableSet, hS.measure_preimage (hg ht).nullMeasurableSet]
  exact h s t hs ht

/-- The map `x ↦ fract(bx)` on the `j`-th of the `b` pieces of `[0, 1)`:
`{x ∈ [j/b, (j + 1)/b) | fract(bx) ∈ B}` has length `|B ∩ [0, 1)|/b`. -/
theorem volume_Ico_inter_preimage_fract_mul {b j : ℕ} (hb : 0 < b) (B : Set ℝ) :
    volume (Ico ((j : ℝ) / b) ((j + 1) / b) ∩ (fun x : ℝ => Int.fract (b * x)) ⁻¹' B) =
      volume (B ∩ Ico 0 1) / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have e : Ico ((j : ℝ) / b) ((j + 1) / b) ∩ (fun x : ℝ => Int.fract (b * x)) ⁻¹' B =
      (fun x : ℝ => (b : ℝ) * x) ⁻¹' ((fun y : ℝ => y + -(j : ℝ)) ⁻¹' (B ∩ Ico 0 1)) := by
    ext x
    simp only [mem_inter_iff, mem_Ico, mem_preimage]
    have hiff : (j : ℝ) / b ≤ x ∧ x < (j + 1) / b ↔ 0 ≤ b * x + -j ∧ b * x + -j < 1 := by
      rw [div_le_iff₀ hb', lt_div_iff₀ hb']
      constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith
    have hf : ∀ x : ℝ, 0 ≤ b * x + -j → b * x + -j < 1 → Int.fract (b * x) = b * x + -j :=
      fun x h0 h1 => by
        rw [Int.fract_eq_iff]
        exact ⟨h0, h1, j, by push_cast; ring⟩
    rw [hiff]
    constructor
    · rintro ⟨⟨h0, h1⟩, hB⟩
      rw [hf x h0 h1] at hB
      exact ⟨hB, h0, h1⟩
    · rintro ⟨hB, h0, h1⟩
      rw [hf x h0 h1]
      exact ⟨⟨h0, h1⟩, hB⟩
  rw [e, Real.volume_preimage_mul_left hb'.ne', MeasureTheory.measure_preimage_add_right, abs_inv,
    abs_of_pos hb', ENNReal.ofReal_inv_of_pos hb', ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]

/-- `{x ∈ [0, k/b) | fract(bx) ∈ B}` has length `k |B ∩ [0, 1)|/b`, `k ≤ b`. -/
theorem volume_Ico_zero_inter_preimage_fract_mul {b : ℕ} (hb : 0 < b) (B : Set ℝ)
    (hB : MeasurableSet B) (k : ℕ) :
    volume (Ico 0 ((k : ℝ) / b) ∩ (fun x : ℝ => Int.fract (b * x)) ⁻¹' B) =
      k * (volume (B ∩ Ico 0 1) / b) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hT : Measurable fun x : ℝ => Int.fract (b * x) :=
    measurable_fract.comp (measurable_const_mul _)
  induction k with
  | zero => simp
  | succ k ih =>
    have hU : Ico 0 (((k + 1 : ℕ) : ℝ) / b) ∩ (fun x : ℝ => Int.fract (b * x)) ⁻¹' B =
        (Ico 0 ((k : ℝ) / b) ∩ (fun x : ℝ => Int.fract (b * x)) ⁻¹' B) ∪
          (Ico ((k : ℝ) / b) ((k + 1) / b) ∩ (fun x : ℝ => Int.fract (b * x)) ⁻¹' B) := by
      rw [← union_inter_distrib_right, Ico_union_Ico_eq_Ico (by positivity)
        (div_le_div_of_nonneg_right (by linarith) hb'.le)]
      push_cast
      rfl
    rw [hU, measure_union (disjoint_left.2 fun x h1 h2 => by linarith [h1.1.2, h2.1.1])
        (measurableSet_Ico.inter (hT hB)), ih, volume_Ico_inter_preimage_fract_mul hb]
    push_cast
    ring

/-- **The map `x ↦ fract(bx)` preserves the length**: it preserves the uniform law on `[0, 1)`,
`b ≥ 1`. -/
theorem measurePreserving_fract_mul {b : ℕ} (hb : 0 < b) :
    MeasurePreserving (fun x : ℝ => Int.fract (b * x)) ((volume : Measure ℝ).restrict (Ico 0 1))
      ((volume : Measure ℝ).restrict (Ico 0 1)) := by
  have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb.ne'
  have hT : Measurable fun x : ℝ => Int.fract (b * x) :=
    measurable_fract.comp (measurable_const_mul _)
  refine ⟨hT, ?_⟩
  ext B hB
  rw [Measure.map_apply hT hB, Measure.restrict_apply (hT hB), Measure.restrict_apply hB,
    inter_comm]
  have h := volume_Ico_zero_inter_preimage_fract_mul hb B hB b
  rw [div_self (by exact_mod_cast hb.ne' : (b : ℝ) ≠ 0)] at h
  rw [h, ENNReal.mul_div_cancel hb' (ENNReal.natCast_ne_top b)]

/-- **A base-`b` digit is independent of the shifted expansion**: under the uniform law on
`[0, 1)`, the indicator that the first digit is `d < b`, `x ∈ [d/b, (d + 1)/b)`, and `fract(bx)`
are independent. -/
theorem indepFun_indicator_fract_mul {b d : ℕ} (hd : d < b) :
    IndepFun ((Ico ((d : ℝ) / b) ((d + 1) / b)).indicator fun _ => (1 : ℝ))
      (fun x : ℝ => Int.fract (b * x)) ((volume : Measure ℝ).restrict (Ico 0 1)) := by
  have hb : 0 < b := by omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set μ := (volume : Measure ℝ).restrict (Ico 0 1)
  set P := Ico ((d : ℝ) / b) ((d + 1) / b)
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico]; norm_num⟩
  have hPsub : P ⊆ Ico 0 1 := fun x hx => ⟨le_trans (by positivity) hx.1, lt_of_lt_of_le hx.2
    (by rw [div_le_one hb']; exact_mod_cast hd)⟩
  have hT := measurePreserving_fract_mul hb
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [hT.measure_preimage ht.nullMeasurableSet]
  have hTt := hT.measurable ht
  have hP : μ (P ∩ (fun x : ℝ => Int.fract (b * x)) ⁻¹' t) = μ t / b := by
    rw [Measure.restrict_apply (measurableSet_Ico.inter hTt), Measure.restrict_apply ht,
      inter_right_comm, inter_eq_left.2 hPsub, volume_Ico_inter_preimage_fract_mul hb]
  have hPμ : μ P = 1 / b := by
    rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.2 hPsub, Real.volume_Ico,
      show ((d : ℝ) + 1) / b - d / b = (b : ℝ)⁻¹ by field_simp; ring,
      ENNReal.ofReal_inv_of_pos hb', ENNReal.ofReal_natCast, one_div]
  have hμt : μ t ≠ ∞ := measure_ne_top μ t
  set D := P.indicator fun _ => (1 : ℝ)
  have hD1 : ∀ x ∈ P, D x = 1 := fun x hx => indicator_of_mem hx _
  have hD0 : ∀ x ∉ P, D x = 0 := fun x hx => indicator_of_notMem hx _
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s
  · have e : D ⁻¹' s = univ := by
      ext x
      by_cases hx : x ∈ P
      · simp [hD1 x hx, h1]
      · simp [hD0 x hx, h0]
    rw [e, univ_inter, measure_univ, one_mul, hT.measure_preimage ht.nullMeasurableSet]
  · have e : D ⁻¹' s = P := by
      ext x
      by_cases hx : x ∈ P
      · simpa [hD1 x hx, h1] using hx
      · simp only [mem_preimage, hD0 x hx, h0, hx]
    rw [e, hP, hPμ, ENNReal.div_eq_inv_mul, one_div]
  · have e : D ⁻¹' s = Pᶜ := by
      ext x
      by_cases hx : x ∈ P
      · simp only [mem_preimage, hD1 x hx, h1, mem_compl_iff, hx, not_true_eq_false]
      · simp only [mem_preimage, hD0 x hx, h0, mem_compl_iff, hx, not_false_eq_true]
    have hc : Pᶜ ∩ (fun x : ℝ => Int.fract (b * x)) ⁻¹' t =
        (fun x : ℝ => Int.fract (b * x)) ⁻¹' t \ (P ∩ (fun x : ℝ => Int.fract (b * x)) ⁻¹' t) := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
      tauto
    rw [e, hc, measure_sdiff inter_subset_right (measurableSet_Ico.inter hTt).nullMeasurableSet
        (measure_ne_top _ _), hP, hT.measure_preimage ht.nullMeasurableSet, measure_compl
        measurableSet_Ico (measure_ne_top _ _), measure_univ, hPμ,
      ENNReal.sub_mul fun _ _ => hμt, one_mul, ENNReal.div_eq_inv_mul, one_div]
  · have e : D ⁻¹' s = ∅ := by
      ext x
      by_cases hx : x ∈ P
      · simp [hD1 x hx, h1]
      · simp [hD0 x hx, h0]
    rw [e, empty_inter, measure_empty, zero_mul]

/-- The iterates of `x ↦ fract(bx)` on `[0, 1)` are `x ↦ fract(bⁱ x)`, as
`fract(b fract(y)) = fract(by)`. -/
theorem iterate_fract_mul {b : ℕ} {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (i : ℕ) :
    (fun y : ℝ => Int.fract (b * y))^[i] x = Int.fract ((b : ℝ) ^ i * x) := by
  induction i with
  | zero => simp [Int.fract_eq_self.2 hx]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    have h : (b : ℝ) * (b ^ i * x) = b * Int.fract (b ^ i * x) + ((b * ⌊(b : ℝ) ^ i * x⌋ : ℤ) : ℝ) := by
      have := Int.fract_add_floor ((b : ℝ) ^ i * x)
      push_cast
      linear_combination (b : ℝ) * this.symm
    rw [pow_succ, mul_comm ((b : ℝ) ^ i) b, mul_assoc, h, Int.fract_add_intCast]

/-- **Borel's normal number theorem, simple normality in base `b`**: for almost every
`x ∈ [0, 1)`, the proportion of the digits `d < b` among the first `n` base-`b` digits of `x` tends
to `1/b`; the `(i + 1)`-th digit is `d` exactly when `fract(bⁱ x) ∈ [d/b, (d + 1)/b)`. The digits
are independent and uniform, the first independent of the shifted expansion `fract(bx)`, which is
again uniform, and the strong law of large numbers applies. -/
theorem ae_tendsto_card_digits_div {b d : ℕ} (hd : d < b) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico 0 1)), Tendsto (fun n : ℕ =>
      ((Finset.range n).filter fun i =>
        Int.fract ((b : ℝ) ^ i * x) ∈ Ico ((d : ℝ) / b) ((d + 1) / b)).card / (n : ℝ)) atTop
        (𝓝 (1 / b)) := by
  have hb : 0 < b := by omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  set μ := (volume : Measure ℝ).restrict (Ico 0 1)
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico]; norm_num⟩
  set T : ℝ → ℝ := fun y => Int.fract (b * y)
  set P := Ico ((d : ℝ) / b) ((d + 1) / b)
  set D := P.indicator fun _ => (1 : ℝ)
  have hT : MeasurePreserving T μ μ := measurePreserving_fract_mul hb
  have hD : Measurable D := measurable_const.indicator measurableSet_Ico
  have hDT : IndepFun D T μ := indepFun_indicator_fract_mul hd
  set X : ℕ → ℝ → ℝ := fun i => D ∘ T^[i]
  have hX : ∀ i, Measurable (X i) := fun i => hD.comp (hT.measurable.iterate i)
  -- the digits are pairwise independent
  have hlt : ∀ i j, i < j → IndepFun (X i) (X j) μ := fun i j hij => by
    obtain ⟨k, rfl⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
    have h1 : IndepFun D ((D ∘ T^[k]) ∘ T) μ :=
      hDT.comp measurable_id (hD.comp (hT.measurable.iterate k))
    have h2 := indepFun_comp_measurePreserving h1 (hT.iterate i) hD
      ((hD.comp (hT.measurable.iterate k)).comp hT.measurable)
    have e : X (i + k + 1) = ((D ∘ T^[k]) ∘ T) ∘ T^[i] := by
      funext x
      simp only [X, Function.comp_apply]
      rw [show i + k + 1 = k + 1 + i by ring, Function.iterate_add_apply, Function.iterate_succ_apply]
    rw [e]
    exact h2
  have hindep : Pairwise fun i j => IndepFun (X i) (X j) μ := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i => by
    refine ⟨(hX i).aemeasurable, (hX 0).aemeasurable, ?_⟩
    simp only [X, Function.iterate_zero, Function.comp_id]
    rw [← Measure.map_map hD (hT.measurable.iterate i), (hT.iterate i).map_eq]
  have hint : Integrable (X 0) μ := by
    simp only [X, Function.iterate_zero, Function.comp_id]
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Ico
  have hPsub : P ⊆ Ico 0 1 := fun x hx => ⟨le_trans (by positivity) hx.1, lt_of_lt_of_le hx.2
    (by rw [div_le_one hb']; exact_mod_cast hd)⟩
  have hmean : μ[X 0] = (1 : ℝ) / b := by
    simp only [X, Function.iterate_zero, Function.comp_id, D]
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply measurableSet_Ico, inter_eq_left.2 hPsub,
      Real.volume_Ico, ENNReal.toReal_ofReal (by
        rw [sub_nonneg]; exact div_le_div_of_nonneg_right (by linarith) hb'.le)]
    field_simp
    ring
  have h := strong_law_ae_real X hint hindep hident
  rw [hmean] at h
  filter_upwards [h, ae_restrict_mem measurableSet_Ico] with x hx hx01
  refine hx.congr fun n => ?_
  congr 1
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [X, D, Function.comp_apply, indicator]
  rw [show T^[i] x = Int.fract ((b : ℝ) ^ i * x) from iterate_fract_mul hx01 i]

/-- **Borel's normal number theorem, simple normality in every base**: almost every `x ∈ [0, 1)`
has, in every base `b`, each digit `d < b` with frequency `1/b`. -/
theorem ae_forall_tendsto_card_digits_div :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico 0 1)), ∀ b d : ℕ, d < b → Tendsto (fun n : ℕ =>
      ((Finset.range n).filter fun i =>
        Int.fract ((b : ℝ) ^ i * x) ∈ Ico ((d : ℝ) / b) ((d + 1) / b)).card / (n : ℝ)) atTop
        (𝓝 (1 / b)) := by
  rw [ae_all_iff]
  intro b
  rw [ae_all_iff]
  intro d
  by_cases hd : d < b
  · filter_upwards [ae_tendsto_card_digits_div hd] with x hx _ using hx
  · exact Eventually.of_forall fun x h => absurd h hd

/-- **Borel's normal number theorem in base 2**: for almost every `x ∈ [0, 1)`, the proportion of
the digits `1` among the first `n` binary digits of `x` tends to `1/2`; the `(i + 1)`-th digit is
`1` exactly when `fract(2ⁱ x) ≥ 1/2`. -/
theorem ae_tendsto_card_binary_digits_div :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico 0 1)), Tendsto (fun n : ℕ =>
      ((Finset.range n).filter fun i => 1 / 2 ≤ Int.fract (2 ^ i * x)).card / (n : ℝ)) atTop
        (𝓝 (1 / 2)) := by
  filter_upwards [ae_tendsto_card_digits_div (b := 2) (d := 1) one_lt_two] with x hx
  push_cast at hx
  refine hx.congr fun n => ?_
  congr 3
  ext i
  simp only [mem_Ico, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Int.fract_lt_one, and_true]

/-- `fract(n fract(y)) = fract(ny)` for natural `n`. -/
theorem fract_natCast_mul_fract (n : ℕ) (y : ℝ) :
    Int.fract ((n : ℝ) * Int.fract y) = Int.fract (n * y) := by
  have h : (n : ℝ) * y = n * Int.fract y + ((n * ⌊y⌋ : ℤ) : ℝ) := by
    have := Int.fract_add_floor y
    push_cast
    linear_combination (n : ℝ) * this.symm
  rw [h, Int.fract_add_intCast]

/-- **Borel's normal number theorem**: for almost every `x ∈ [0, 1)`, every block of `k ≥ 1`
base-`b` digits occurs with frequency `b^{−k}`; the digits `i + 1, …, i + k` of `x` spell the
`k`-digit expansion of `m < bᵏ` exactly when `fract(bⁱ x) ∈ [m/bᵏ, (m + 1)/bᵏ)`. Along each residue
`i = kq + r` the blocks are the base-`bᵏ` digits of `fract(bʳ x)`, which is again uniform, so simple
normality in base `bᵏ` applies to each residue class. -/
theorem ae_tendsto_card_blocks_div {b k m : ℕ} (hb : 0 < b) (hk : 0 < k) (hm : m < b ^ k) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico 0 1)), Tendsto (fun n : ℕ =>
      ((Finset.range n).filter fun i =>
        Int.fract ((b : ℝ) ^ i * x) ∈ Ico ((m : ℝ) / (b ^ k : ℕ)) ((m + 1) / (b ^ k : ℕ))).card /
          (n : ℝ)) atTop (𝓝 (1 / (b ^ k : ℕ))) := by
  set μ := (volume : Measure ℝ).restrict (Ico 0 1)
  set B : ℕ := b ^ k
  set P := Ico ((m : ℝ) / B) ((m + 1) / B)
  have hT := measurePreserving_fract_mul hb
  -- each residue class `i = kq + r` is a sequence of base-`B` digits of `fract(bʳ x)`
  have hres : ∀ r : ℕ, ∀ᵐ x ∂μ, Tendsto (fun Q : ℕ =>
      (∑ q ∈ Finset.range Q, if Int.fract ((b : ℝ) ^ (k * q + r) * x) ∈ P then (1 : ℝ) else 0) /
        (Q : ℝ)) atTop (𝓝 (1 / B)) := fun r => by
    have h := ae_tendsto_card_digits_div (b := B) (d := m) hm
    have hS := hT.iterate r
    have h' := ae_of_ae_map hS.measurable.aemeasurable (by rwa [hS.map_eq])
    filter_upwards [h', ae_restrict_mem measurableSet_Ico] with x hx hx01
    refine hx.congr fun Q => ?_
    congr 1
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun q _ => ?_
    have key : Int.fract ((B : ℝ) ^ q * (fun y : ℝ => Int.fract (b * y))^[r] x) =
        Int.fract ((b : ℝ) ^ (k * q + r) * x) := by
      rw [iterate_fract_mul hx01 r, show (B : ℝ) ^ q = ((B ^ q : ℕ) : ℝ) by push_cast; ring,
        fract_natCast_mul_fract]
      congr 1
      simp only [B]
      push_cast
      ring
    rw [key]
  filter_upwards [ae_all_iff.2 hres] with x hx
  set c : ℕ → ℝ := fun i => if Int.fract ((b : ℝ) ^ i * x) ∈ P then 1 else 0 with hc
  set cnt : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, c i with hcnt
  have hc01 : ∀ i, 0 ≤ c i ∧ c i ≤ 1 := fun i => by
    simp only [hc]
    split_ifs <;> norm_num
  have hcard : ∀ n : ℕ, (((Finset.range n).filter fun i =>
      Int.fract ((b : ℝ) ^ i * x) ∈ Ico ((m : ℝ) / B) ((m + 1) / B)).card : ℝ) = cnt n := fun n => by
    rw [Finset.card_filter]
    push_cast
    rfl
  simp_rw [hcard]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  -- along multiples of `k`, the average of the `k` residue classes
  have hsum : ∀ Q, cnt (k * Q) = ∑ r ∈ Finset.range k, ∑ q ∈ Finset.range Q, c (k * q + r) :=
    fun Q => by
      induction Q with
      | zero => simp [hcnt]
      | succ Q ih =>
        simp only [hcnt] at ih ⊢
        rw [mul_add, mul_one, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => (Finset.sum_range_succ _ _).symm
  have hF : Tendsto (fun Q : ℕ => cnt (k * Q) / (k * Q : ℕ)) atTop (𝓝 (1 / B)) := by
    have h := (tendsto_finsetSum (Finset.range k) fun r _ => hx r).const_mul (1 / (k : ℝ))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show 1 / (k : ℝ) * (k * (1 / B)) = 1 / B by field_simp] at h
    refine h.congr fun Q => ?_
    rw [hsum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    push_cast
    rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · simp
    · have : (Q : ℝ) ≠ 0 := by positivity
      field_simp
      rfl
  have hQ : Tendsto (fun n : ℕ => n / k) atTop atTop := Nat.tendsto_div_const_atTop hk.ne'
  have hlow := (hF.comp hQ).mul ((tendsto_natCast_div_add_atTop (1 : ℝ)).comp hQ)
  have hup := (hF.comp hQ).add (tendsto_one_div_atTop_nhds_zero_nat.comp hQ)
  rw [mul_one] at hlow
  rw [add_zero] at hup
  -- `cnt(kQ) ≤ cnt(n) ≤ cnt(kQ) + k` for `Q = ⌊n/k⌋`
  have hbounds : ∀ n : ℕ, cnt (k * (n / k)) ≤ cnt n ∧ cnt n ≤ cnt (k * (n / k)) + k := fun n => by
    have hkQ : k * (n / k) ≤ n := Nat.mul_div_le n k
    have hsplit : cnt n = cnt (k * (n / k)) + ∑ i ∈ Finset.Ico (k * (n / k)) n, c i :=
      (Finset.sum_range_add_sum_Ico c hkQ).symm
    have hnn : 0 ≤ ∑ i ∈ Finset.Ico (k * (n / k)) n, c i :=
      Finset.sum_nonneg fun i _ => (hc01 i).1
    have hle : ∑ i ∈ Finset.Ico (k * (n / k)) n, c i ≤ k := by
      refine (Finset.sum_le_sum fun i _ => (hc01 i).2).trans ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have : n - k * (n / k) ≤ k := by
        have := Nat.lt_mul_div_succ n hk
        rw [mul_add, mul_one] at this
        omega
      exact_mod_cast this
    exact ⟨by linarith, by linarith⟩
  have hcnt0 : ∀ n, 0 ≤ cnt n := fun n => Finset.sum_nonneg fun i _ => (hc01 i).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop k] with n hn
    have hQ1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).2 (by omega)
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlt : (n : ℝ) ≤ k * ((n / k : ℕ) + 1) := by
      have := Nat.lt_mul_div_succ n hk
      exact_mod_cast this.le
    have hQ' : (0 : ℝ) < (n / k : ℕ) := by exact_mod_cast hQ1
    simp only [Function.comp_apply]
    rw [show cnt (k * (n / k)) / ((k * (n / k) : ℕ) : ℝ) * (((n / k : ℕ) : ℝ) / ((n / k : ℕ) + 1)) =
        cnt (k * (n / k)) / (k * ((n / k : ℕ) + 1)) by push_cast; field_simp]
    calc cnt (k * (n / k)) / (k * ((n / k : ℕ) + 1)) ≤ cnt (k * (n / k)) / n :=
          div_le_div_of_nonneg_left (hcnt0 _) hn' hlt
      _ ≤ cnt n / n := div_le_div_of_nonneg_right (hbounds n).1 hn'.le
  · filter_upwards [eventually_ge_atTop k] with n hn
    have hQ1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).2 (by omega)
    have hQ' : (0 : ℝ) < (n / k : ℕ) := by exact_mod_cast hQ1
    have hkQ : ((k * (n / k) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n k
    have hkQ0 : (0 : ℝ) < ((k * (n / k) : ℕ) : ℝ) := by push_cast; positivity
    simp only [Function.comp_apply]
    calc cnt n / n ≤ (cnt (k * (n / k)) + k) / n := div_le_div_of_nonneg_right (hbounds n).2
          (Nat.cast_nonneg n)
      _ ≤ (cnt (k * (n / k)) + k) / ((k * (n / k) : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by linarith [hcnt0 (k * (n / k))]) hkQ0 hkQ
      _ = cnt (k * (n / k)) / ((k * (n / k) : ℕ) : ℝ) + 1 / ((n / k : ℕ) : ℝ) := by
          push_cast
          field_simp

/-- **Borel's normal number theorem, absolute normality**: almost every `x ∈ [0, 1)` is normal in
every base `b ≥ 1`, each block of `k ≥ 1` digits occurring with frequency `b^{−k}`. -/
theorem ae_forall_tendsto_card_blocks_div :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ico 0 1)), ∀ b k m : ℕ, 0 < b → 0 < k → m < b ^ k →
      Tendsto (fun n : ℕ => ((Finset.range n).filter fun i =>
        Int.fract ((b : ℝ) ^ i * x) ∈ Ico ((m : ℝ) / (b ^ k : ℕ)) ((m + 1) / (b ^ k : ℕ))).card /
          (n : ℝ)) atTop (𝓝 (1 / (b ^ k : ℕ))) := by
  refine ae_all_iff.2 fun b => ae_all_iff.2 fun k => ae_all_iff.2 fun m => ?_
  by_cases h : 0 < b ∧ 0 < k ∧ m < b ^ k
  · filter_upwards [ae_tendsto_card_blocks_div h.1 h.2.1 h.2.2] with x hx _ _ _ using hx
  · exact Eventually.of_forall fun x hb hk hm => absurd ⟨hb, hk, hm⟩ h

/-- **Weyl's sums**: for irrational `α` and an integer `k ≠ 0`,
`(1/n) ∑_{j < n} e^{2πi k j α} → 0`, the geometric sums being bounded by `2/|e^{2πikα} − 1|`. -/
theorem tendsto_sum_fourier_mul_irrational_div {α : ℝ} (hα : Irrational α) {k : ℤ} (hk : k ≠ 0) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n,
      fourier (T := 1) k ((j * α : ℝ) : AddCircle (1 : ℝ))) / (n : ℂ)) atTop (𝓝 0) := by
  set z : ℂ := Complex.exp (2 * π * Complex.I * k * α) with hz
  have hz1 : z ≠ 1 := by
    rw [hz, Ne, Complex.exp_eq_one_iff]
    rintro ⟨m, hm⟩
    have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((k * α : ℝ) : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2
      push_cast
      linear_combination hm
    exact (hα.intCast_mul hk).ne_int m (by exact_mod_cast this)
  have hterm : ∀ j : ℕ, fourier (T := 1) k ((j * α : ℝ) : AddCircle (1 : ℝ)) = z ^ j := fun j => by
    rw [fourier_coe_apply, hz, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  simp_rw [hterm, geom_sum_eq hz1]
  have hnorm : ∀ n : ℕ, ‖z ^ n‖ = 1 := fun n => by
    rw [norm_pow, hz, Complex.norm_exp]
    simp
  -- `|(zⁿ − 1)/(z − 1)| ≤ 2/|z − 1|`
  have hbound : ∀ n : ℕ, ‖(z ^ n - 1) / (z - 1)‖ ≤ 2 / ‖z - 1‖ := fun n => by
    rw [norm_div]
    gcongr
    calc ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hnorm, norm_one]; norm_num
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => 2 / ‖z - 1‖ * (1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 / ‖z - 1‖)
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
  rw [norm_div, Complex.norm_natCast, div_eq_mul_one_div]
  gcongr
  exact hbound n

/-- **Weyl's equidistribution theorem**: for irrational `α`, the points `jα mod 1` are
equidistributed: `(1/n) ∑_{j < n} f(jα) → ∫ f` for every continuous `f` on the circle `ℝ/ℤ`. The
functions with this property form a closed subspace of `C(ℝ/ℤ, ℂ)` containing the characters
`e^{2πikx}` by Weyl's sums, so everything, the trigonometric polynomials being dense. -/
theorem tendsto_sum_irrational_div (α : ℝ) (hα : Irrational α) (f : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f ((j * α : ℝ) : AddCircle (1 : ℝ))) / (n : ℂ))
      atTop (𝓝 (∫ x, f x ∂AddCircle.haarAddCircle)) := by
  have hint : ∀ g : C(AddCircle (1 : ℝ), ℂ), Integrable g AddCircle.haarAddCircle := fun g =>
    (map_continuous g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the continuous functions whose averages along the orbit converge to their integral
  let W : Submodule ℂ C(AddCircle (1 : ℝ), ℂ) :=
    { carrier := {g | Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n,
        g ((j * α : ℝ) : AddCircle (1 : ℝ))) / (n : ℂ)) atTop
          (𝓝 (∫ x, g x ∂AddCircle.haarAddCircle))}
      add_mem' := fun {g h} hg hh => by
        simp only [mem_ofPred_eq, ContinuousMap.add_apply, Finset.sum_add_distrib, add_div] at hg hh ⊢
        rw [integral_add (hint g) (hint h)]
        exact hg.add hh
      zero_mem' := by
        simp only [mem_ofPred_eq, ContinuousMap.zero_apply, Finset.sum_const_zero, zero_div,
          integral_zero]
        exact tendsto_const_nhds
      smul_mem' := fun c g hg => by
        simp only [mem_ofPred_eq, ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          mul_div_assoc] at hg ⊢
        rw [integral_const_mul]
        exact hg.const_mul c }
  have hfour : ∀ k : ℤ, fourier k ∈ W := fun k => by
    show Tendsto _ _ _
    have hI : ∫ x, fourier (T := 1) k x ∂AddCircle.haarAddCircle = if k = 0 then 1 else 0 := by
      have h := congrFun (fourierCoeff_fourier (T := 1) k) 0
      simp only [fourierCoeff, neg_zero, fourier_zero, smul_eq_mul, one_mul] at h
      rw [h, Pi.single_apply]
      simp [eq_comm]
    rw [hI]
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [fourier_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [div_self this]
    · simp only [hk, ↓reduceIte]
      exact tendsto_sum_fourier_mul_irrational_div hα hk
  -- `W` is closed for uniform convergence
  have hclosed : IsClosed (W : Set C(AddCircle (1 : ℝ), ℂ)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro g g0 hg hlim
    show Tendsto _ _ _
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hlim (ε / 3) (by positivity)
    have hm := hM M le_rfl
    rw [dist_eq_norm] at hm
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hg M) (ε / 3) (by positivity)
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 : dist ((∑ j ∈ Finset.range n, g0 ((j * α : ℝ) : AddCircle (1 : ℝ))) / (n : ℂ))
        ((∑ j ∈ Finset.range n, g M ((j * α : ℝ) : AddCircle (1 : ℝ))) / (n : ℂ)) ≤
          ‖g M - g0‖ := by
      rw [dist_eq_norm, ← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast,
        div_le_iff₀ hnR]
      calc ‖∑ j ∈ Finset.range n, (g0 ((j * α : ℝ) : AddCircle (1 : ℝ)) -
            g M ((j * α : ℝ) : AddCircle (1 : ℝ)))‖
          ≤ ∑ j ∈ Finset.range n, ‖g M - g0‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_sub_rev]
            exact ContinuousMap.norm_coe_le_norm (g M - g0) _
        _ = ‖g M - g0‖ * n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    have h3 : dist (∫ x, g M x ∂AddCircle.haarAddCircle) (∫ x, g0 x ∂AddCircle.haarAddCircle) ≤
        ‖g M - g0‖ := by
      rw [dist_eq_norm, ← integral_sub (hint _) (hint _)]
      have := norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle)
        (f := fun x => g M x - g0 x) (C := ‖g M - g0‖)
        (Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm (g M - g0) x)
      rwa [probReal_univ, mul_one] at this
    calc dist ((∑ j ∈ Finset.range n, g0 ((j * α : ℝ) : AddCircle (1 : ℝ))) / (n : ℂ))
          (∫ x, g0 x ∂AddCircle.haarAddCircle)
        ≤ dist ((∑ j ∈ Finset.range n, g0 ((j * α : ℝ) : AddCircle (1 : ℝ))) / (n : ℂ))
            ((∑ j ∈ Finset.range n, g M ((j * α : ℝ) : AddCircle (1 : ℝ))) / (n : ℂ)) +
          dist ((∑ j ∈ Finset.range n, g M ((j * α : ℝ) : AddCircle (1 : ℝ))) / (n : ℂ))
            (∫ x, g M x ∂AddCircle.haarAddCircle) +
          dist (∫ x, g M x ∂AddCircle.haarAddCircle) (∫ x, g0 x ∂AddCircle.haarAddCircle) :=
          dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          gcongr
          · exact h1.trans_lt hm
          · exact hN n (le_of_max_le_left hn)
          · exact h3.trans_lt hm
      _ = ε := by ring
  have hspan : Submodule.span ℂ (range (fourier (T := 1))) ≤ W :=
    Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hfour k)
  have htop := Submodule.topologicalClosure_minimal _ hspan hclosed
  rw [span_fourier_closure_eq_top] at htop
  exact htop (Submodule.mem_top (x := f))

/-- The points of the circle `ℝ/ℤ` are null for its length. -/
theorem volume_singleton_addCircle (x : AddCircle (1 : ℝ)) :
    volume ({x} : Set (AddCircle (1 : ℝ))) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  calc volume ({x} : Set (AddCircle (1 : ℝ))) ≤ volume (Metric.closedBall x (ε / 2 : ℝ)) :=
        measure_mono (singleton_subset_iff.2 (Metric.mem_closedBall_self (by positivity)))
    _ = ENNReal.ofReal (min 1 (2 * (ε / 2 : ℝ))) := by rw [AddCircle.volume_closedBall]
    _ ≤ ENNReal.ofReal (2 * (ε / 2 : ℝ)) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
    _ = ε := by
        rw [show (2 : ℝ) * (ε / 2) = ε by ring]
        exact ENNReal.ofReal_coe_nnreal

/-- `x mod 1 = fract(x) mod 1` on the circle `ℝ/ℤ`. -/
theorem coe_fract_addCircle (x : ℝ) :
    ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨⌊x⌋, by have := Int.fract_add_floor x; simp only [zsmul_eq_mul, mul_one]; linarith⟩

/-- The arc `[a, b)` of `ℝ/ℤ`, `0 ≤ a ≤ b ≤ 1`, is the set of points whose representative in
`[0, 1)` lies in `[a, b)`. -/
theorem image_coe_Ico_addCircle {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Ico a b =
      (fun x : AddCircle (1 : ℝ) => ((AddCircle.equivIco 1 0 x : Ico (0 : ℝ) (0 + 1)) : ℝ)) ⁻¹'
        Ico a b := by
  ext x
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [AddCircle.equivIco_coe_of_mem (by constructor <;> linarith [hy.1, hy.2] : y ∈ Ico (0 : ℝ) (0 + 1))]
    exact hy
  · intro h
    exact ⟨_, h, AddCircle.coe_equivIco⟩

/-- The arc `[a, b)` of the circle `ℝ/ℤ`, `0 ≤ a`, `b ≤ 1`, `b − 1 < a`, has length `b − a`. -/
theorem volume_image_coe_Ico_addCircle {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hba : b - 1 < a) :
    volume ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Ico a b) = ENNReal.ofReal (b - a) := by
  have hm := AddCircle.measurePreserving_mk (T := 1) (b - 1)
  have hmeas : MeasurableSet ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Ico a b) := by
    rw [image_coe_Ico_addCircle ha hb]
    exact (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (T := 1) 0).measurable)
      measurableSet_Ico
  rw [← hm.measure_preimage hmeas.nullMeasurableSet, Measure.restrict_apply (hm.measurable hmeas)]
  have e : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ⁻¹'
      ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Ico a b) ∩ Ioc (b - 1) (b - 1 + 1) =
        Ico a b := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_image, mem_Ioc, mem_Ico]
    constructor
    · rintro ⟨⟨y', hy', hyy'⟩, hy1, hy2⟩
      have := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1 : ℝ)) (a := b - 1)
        (⟨by linarith [hy'.1], by linarith [hy'.2]⟩ : y' ∈ Ioc (b - 1) (b - 1 + 1))
        ⟨hy1, hy2⟩).1 hyy'
      rw [← this]
      exact hy'
    · rintro ⟨h1, h2⟩
      exact ⟨⟨y, ⟨h1, h2⟩, rfl⟩, by linarith, by linarith⟩
  rw [e, Real.volume_Ico]

/-- The frontier of an arc of `ℝ/ℤ` is null: it lies in the images of the two endpoints. -/
theorem volume_frontier_image_coe_Ico_addCircle (a b : ℝ) :
    volume (frontier ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Ico a b)) = 0 := by
  have hcl : closure ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Ico a b) ⊆
      (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Icc a b :=
    closure_minimal (image_mono Ico_subset_Icc_self)
      (IsCompact.isClosed (X := AddCircle (1 : ℝ)) (isCompact_Icc.image continuous_quotient_mk'))
  have hint : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Ioo a b ⊆
      interior ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Ico a b) :=
    interior_maximal (image_mono Ioo_subset_Ico_self)
      (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)
  have hfr : frontier ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Ico a b) ⊆
      {(a : AddCircle (1 : ℝ)), (b : AddCircle (1 : ℝ))} := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hcl hx.1
    have : y ∉ Ioo a b := fun h => hx.2 (hint ⟨y, h, rfl⟩)
    rcases eq_or_lt_of_le hy.1 with h | h
    · rw [← h]
      exact mem_insert _ _
    rcases eq_or_lt_of_le hy.2 with h' | h'
    · rw [h']
      exact mem_insert_of_mem _ (mem_singleton _)
    exact absurd ⟨h, h'⟩ this
  refine measure_mono_null hfr ?_
  rw [← union_singleton]
  exact measure_union_null (volume_singleton_addCircle _) (volume_singleton_addCircle _)

/-- **Weyl's equidistribution theorem for intervals**: for irrational `α` and `0 ≤ a ≤ b ≤ 1`, the
proportion of `j < n` with `fract(jα) ∈ [a, b)` tends to `b − a`. The empirical measures of the
orbit converge weakly to the length, and arcs have null frontiers (the portmanteau theorem). -/
theorem tendsto_card_fract_mul_irrational_mem_Ico_div {α : ℝ} (hα : Irrational α) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun n : ℕ => ((Finset.range n).filter fun j : ℕ =>
      Int.fract ((j : ℝ) * α) ∈ Ico a b).card / (n : ℝ)) atTop (𝓝 (b - a)) := by
  -- the whole circle
  by_cases hfull : a = 0 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := hfull
    have h : ∀ n : ℕ, ((Finset.range n).filter fun j : ℕ => Int.fract ((j : ℝ) * α) ∈ Ico (0 : ℝ) 1) =
        Finset.range n := fun n => Finset.filter_true_of_mem fun j _ =>
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    simp_rw [h, Finset.card_range, sub_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [div_self this]
  have hba : b - 1 < a := by
    by_contra h
    push Not at h
    exact hfull ⟨by linarith, by linarith⟩
  set x : ℕ → AddCircle (1 : ℝ) := fun j => ((j * α : ℝ) : AddCircle (1 : ℝ))
  set E := (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Ico a b
  have hE : MeasurableSet E := by
    simp only [E]
    rw [image_coe_Ico_addCircle ha hb]
    exact (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (T := 1) 0).measurable)
      measurableSet_Ico
  have hxE : ∀ j : ℕ, x j ∈ E ↔ Int.fract ((j : ℝ) * α) ∈ Ico a b := fun j => by
    simp only [x, E]
    rw [← coe_fract_addCircle]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have h0 : y ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [← (AddCircle.coe_eq_coe_iff_of_mem_Ico h0 ⟨Int.fract_nonneg _, by
        rw [zero_add]; exact Int.fract_lt_one _⟩).1 hyx]
      exact hy
    · intro h
      exact ⟨_, h, rfl⟩
  have hhaar : (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  -- the empirical measures of the orbit
  set m : ℕ → Measure (AddCircle (1 : ℝ)) := fun n =>
    ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range (n + 1), Measure.dirac (x j) with hm
  have hmE : ∀ n, m n E = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
      ((Finset.range (n + 1)).filter fun j : ℕ => Int.fract ((j : ℝ) * α) ∈ Ico a b).card :=
    fun n => by
      simp only [hm, Measure.smul_apply, Measure.finsetSum_apply, Measure.dirac_apply' _ hE,
        smul_eq_mul]
      congr 1
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : x j ∈ E
      · rw [indicator_of_mem h]
        simp only [(hxE j).1 h, ↓reduceIte, Pi.one_apply]
      · rw [indicator_of_notMem h]
        simp only [show Int.fract ((j : ℝ) * α) ∉ Ico a b from fun h' => h ((hxE j).2 h'),
          ↓reduceIte]
  have hprob : ∀ n, IsProbabilityMeasure (m n) := fun n => ⟨by
    simp only [hm, Measure.smul_apply, Measure.finsetSum_apply, measure_univ, smul_eq_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩
  let ν : ℕ → ProbabilityMeasure (AddCircle (1 : ℝ)) := fun n => ⟨m n, hprob n⟩
  let μ : ProbabilityMeasure (AddCircle (1 : ℝ)) := ⟨AddCircle.haarAddCircle, inferInstance⟩
  have hweak : Tendsto ν atTop (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hW := tendsto_sum_irrational_div α hα ⟨fun y => (f y : ℂ), by fun_prop⟩
    have hW' := (Complex.continuous_re.tendsto _).comp (hW.comp (tendsto_add_atTop_nat 1))
    rw [show (∫ y, (⟨fun y => (f y : ℂ), by fun_prop⟩ : C(AddCircle (1 : ℝ), ℂ)) y
        ∂AddCircle.haarAddCircle) = ((∫ y, f y ∂AddCircle.haarAddCircle : ℝ) : ℂ) from
      integral_ofReal, Complex.ofReal_re] at hW'
    refine hW'.congr fun n => ?_
    simp only [Function.comp_apply, ContinuousMap.coe_mk, ν, hm, ProbabilityMeasure.coe_mk]
    rw [integral_smul_measure, integral_finsetSum_measure fun j _ =>
      (integrable_dirac enorm_lt_top)]
    simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sum, ← Complex.ofReal_div, Complex.ofReal_re]
    push_cast
    ring
  -- the portmanteau theorem for the arc `E`, whose frontier is null
  have hnull : (μ : Measure (AddCircle (1 : ℝ))) (frontier E) = 0 := by
    simp only [μ, ProbabilityMeasure.coe_mk, hhaar]
    exact volume_frontier_image_coe_Ico_addCircle a b
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hnull
  have hμE : (μ : Measure (AddCircle (1 : ℝ))) E = ENNReal.ofReal (b - a) := by
    simp only [μ, ProbabilityMeasure.coe_mk, hhaar]
    exact volume_image_coe_Ico_addCircle ha hb hba
  rw [hμE] at hlim
  have hlim' := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hlim
  rw [ENNReal.toReal_ofReal (by linarith)] at hlim'
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hlim'.congr fun n => ?_
  simp only [Function.comp_apply, ν, ProbabilityMeasure.coe_mk, hmE n, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast
  ring

/-- **Kronecker's theorem**: for irrational `α`, every interval `[a, b) ⊆ [0, 1)` of positive
length contains `fract(nα)` for infinitely many `n`, their proportion tending to `b − a > 0`. -/
theorem frequently_fract_mul_irrational_mem_Ico {α : ℝ} (hα : Irrational α) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ᶠ n : ℕ in atTop, Int.fract ((n : ℝ) * α) ∈ Ico a b := by
  have h := tendsto_card_fract_mul_irrational_mem_Ico_div hα ha hab.le hb
  rw [Nat.frequently_atTop_iff_infinite]
  intro hfin
  -- finitely many `n` give a bounded count, whose proportion tends to `0`
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have hbound : ∀ N : ℕ, ((Finset.range N).filter fun j : ℕ =>
      Int.fract ((j : ℝ) * α) ∈ Ico a b).card ≤ M + 1 := fun N => by
    calc ((Finset.range N).filter fun j : ℕ => Int.fract ((j : ℝ) * α) ∈ Ico a b).card
        ≤ (Finset.range (M + 1)).card := Finset.card_le_card fun j hj => by
          rw [Finset.mem_filter] at hj
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (hM hj.2))
      _ = M + 1 := Finset.card_range _
  have h0 : Tendsto (fun N : ℕ => ((Finset.range N).filter fun j : ℕ =>
      Int.fract ((j : ℝ) * α) ∈ Ico a b).card / (N : ℝ)) atTop (𝓝 0) := by
    have hz := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((M : ℝ) + 1)
    rw [mul_zero] at hz
    refine squeeze_zero (fun N => by positivity) (fun N => ?_) hz
    rw [mul_one_div]
    gcongr
    exact_mod_cast hbound N
  have := tendsto_nhds_unique h h0
  linarith

/-- `log₁₀ a` is irrational for `a ≥ 2` prime to `2` or to `5`: `a^q = 10^p` with `q ≠ 0` would put
that prime in `a`. -/
theorem irrational_logb_ten {a : ℕ} (ha : 2 ≤ a) (h25 : ¬2 ∣ a ∨ ¬5 ∣ a) :
    Irrational (Real.logb 10 a) := by
  rw [irrational_iff_ne_rational]
  intro p q hq0 h
  have ha' : (1 : ℝ) < a := by exact_mod_cast (by omega : 1 < a)
  have hla : 0 < Real.log a := Real.log_pos ha'
  have hl10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  rw [show Real.logb 10 a = Real.log a / Real.log 10 from rfl, div_eq_div_iff hl10.ne' hq] at h
  -- `|q| log a = |p| log 10`, so `a^|q| = 10^|p|`
  have habs : (q.natAbs : ℝ) * Real.log a = (p.natAbs : ℝ) * Real.log 10 := by
    have := congrArg abs h
    rw [abs_mul, abs_mul, abs_of_pos hla, abs_of_pos hl10] at this
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
    linarith
  rw [← Real.log_pow, ← Real.log_pow] at habs
  have hpow : (a : ℝ) ^ q.natAbs = 10 ^ p.natAbs :=
    Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) habs
  have hpow' : a ^ q.natAbs = 10 ^ p.natAbs := by exact_mod_cast hpow
  have hqa : 0 < q.natAbs := Int.natAbs_pos.2 (by exact_mod_cast hq)
  have hpa : 0 < p.natAbs := by
    rcases Nat.eq_zero_or_pos p.natAbs with h0 | h0
    · rw [h0, pow_zero] at hpow'
      have : a ≤ a ^ q.natAbs := Nat.le_self_pow hqa.ne' a
      omega
    · exact h0
  have hr : ∀ r : ℕ, r.Prime → r ∣ 10 → r ∣ a := fun r hr hr10 => by
    have : r ∣ a ^ q.natAbs := by
      rw [hpow']
      exact dvd_pow hr10 hpa.ne'
    exact hr.dvd_of_dvd_pow this
  rcases h25 with h2 | h5
  · exact h2 (hr 2 Nat.prime_two (by norm_num))
  · exact h5 (hr 5 Nat.prime_five (by norm_num))

/-- The leading decimal digit of `aⁿ`, `aⁿ / 10^⌊log₁₀ aⁿ⌋`, is `d` exactly when
`fract(n log₁₀ a) ∈ [log₁₀ d, log₁₀(d + 1))`, `a ≥ 1`. -/
theorem pow_div_ten_pow_log_eq_iff {a : ℕ} (ha : 1 ≤ a) (n d : ℕ) :
    a ^ n / 10 ^ Nat.log 10 (a ^ n) = d ↔
      Int.fract (n * Real.logb 10 a) ∈ Ico (Real.logb 10 d) (Real.logb 10 (d + 1)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  set k := Nat.log 10 (a ^ n)
  have h1 : 10 ^ k ≤ a ^ n := Nat.pow_log_le_self 10 (by positivity)
  have h2 : a ^ n < 10 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hlog : Real.logb 10 ((a : ℝ) ^ n) = n * Real.logb 10 a := by
    rw [Real.logb_pow]
  have hlogk : Real.logb 10 ((10 : ℝ) ^ k) = k := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  -- `k = ⌊n log₁₀ a⌋`
  have hk : ⌊n * Real.logb 10 a⌋ = k := by
    rw [Int.floor_eq_iff, ← hlog]
    have h1' : ((10 : ℝ) ^ k) ≤ (a : ℝ) ^ n := by exact_mod_cast h1
    have h2' : (a : ℝ) ^ n < (10 : ℝ) ^ (k + 1) := by exact_mod_cast h2
    push_cast
    constructor
    · rw [← hlogk]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h1'
    · rw [show (k : ℝ) + 1 = Real.logb 10 ((10 : ℝ) ^ (k + 1)) by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring]
      exact Real.logb_lt_logb (by norm_num) (by positivity) h2'
  have hfr : Int.fract (n * Real.logb 10 a) = n * Real.logb 10 a - k := by
    rw [Int.fract, hk]
    push_cast
    ring
  have hpos : 0 < 10 ^ k := by positivity
  rw [hfr]
  -- `aⁿ / 10ᵏ = d ↔ d 10ᵏ ≤ aⁿ < (d + 1) 10ᵏ`
  have hdiv : a ^ n / 10 ^ k = d ↔ d * 10 ^ k ≤ a ^ n ∧ a ^ n < (d + 1) * 10 ^ k := by
    rw [le_antisymm_iff, Nat.le_div_iff_mul_le hpos, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hpos]
    tauto
  rw [hdiv]
  have hR : ∀ c : ℕ, 0 < c → (c * 10 ^ k ≤ a ^ n ↔ Real.logb 10 c ≤ n * Real.logb 10 a - k) := by
    intro c hc
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    rw [← Nat.cast_le (α := ℝ), ← hlog, ← hlogk, le_sub_iff_add_le, ← Real.logb_mul hc'.ne'
      (by positivity), Real.logb_le_logb (by norm_num) (by positivity) (by positivity)]
    push_cast
    rfl
  have hR' : ∀ c : ℕ, 0 < c → (a ^ n < c * 10 ^ k ↔ n * Real.logb 10 a - k < Real.logb 10 c) := by
    intro c hc
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    rw [← Nat.cast_lt (α := ℝ), ← hlog, ← hlogk, sub_lt_iff_lt_add, ← Real.logb_mul hc'.ne'
      (by positivity), Real.logb_lt_logb_iff (by norm_num) (by positivity) (by positivity)]
    push_cast
    rfl
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- neither side holds for `d = 0`
    simp only [Nat.cast_zero, Real.logb_zero, zero_add, Real.logb_one, Ico_self, mem_empty_iff_false,
      iff_false, not_and, not_lt]
    intro _
    exact (Nat.one_mul _).symm ▸ h1
  rw [hR d hd, hR' (d + 1) (by omega)]
  push_cast
  rfl

/-- **Benford's law for the powers of `a`**: for `a ≥ 2` prime to `2` or to `5`, the leading decimal
digit of `aⁿ` is `d ∈ {1, …, 9}` for a proportion of the `n < N` tending to `log₁₀(1 + 1/d)`, since
`log₁₀ a` is irrational and the fractional parts of `n log₁₀ a` are equidistributed. -/
theorem tendsto_card_leading_digit_pow_div {a d : ℕ} (ha : 2 ≤ a) (h25 : ¬2 ∣ a ∨ ¬5 ∣ a)
    (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    Tendsto (fun N : ℕ => ((Finset.range N).filter fun n =>
      a ^ n / 10 ^ Nat.log 10 (a ^ n) = d).card / (N : ℝ)) atTop
        (𝓝 (Real.logb 10 (1 + 1 / d))) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd' : (d : ℝ) + 1 ≤ 10 := by exact_mod_cast (by omega : d + 1 ≤ 10)
  have h := tendsto_card_fract_mul_irrational_mem_Ico_div (irrational_logb_ten ha h25)
    (a := Real.logb 10 d) (b := Real.logb 10 (d + 1))
    (Real.logb_nonneg (by norm_num) hd)
    (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith))
    ((Real.logb_le_logb_of_le (by norm_num) (by positivity) hd').trans_eq
      (Real.logb_self_eq_one (by norm_num)))
  rw [← Real.logb_div (by positivity) (by positivity), show ((d : ℝ) + 1) / d = 1 + 1 / d by
    field_simp] at h
  refine h.congr fun N => ?_
  congr 3
  ext n
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => (pow_div_ten_pow_log_eq_iff (by omega) n d).symm

/-- **Benford's law for the powers of `2`**: the leading decimal digit of `2ⁿ` is `d ∈ {1, …, 9}`
with frequency `log₁₀(1 + 1/d)`. -/
theorem tendsto_card_leading_digit_pow_two_div {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    Tendsto (fun N : ℕ => ((Finset.range N).filter fun n =>
      2 ^ n / 10 ^ Nat.log 10 (2 ^ n) = d).card / (N : ℝ)) atTop
        (𝓝 (Real.logb 10 (1 + 1 / d))) :=
  tendsto_card_leading_digit_pow_div le_rfl (Or.inr (by norm_num)) hd1 hd9

/-- The terms `pₖ sᵏ` of a probability generating function are summable on `[0, 1]`. -/
theorem summable_mul_pow_of_hasSum {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : Summable fun k => p k * s ^ k :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (hp k) (pow_nonneg hs.1 k))
    (fun k => mul_le_of_le_one_right (hp k) (pow_le_one₀ hs.1 hs.2)) hsum.summable

/-- A probability generating function is continuous on `[0, 1]`. -/
theorem continuousOn_tsum_mul_pow {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) :
    ContinuousOn (fun s : ℝ => ∑' k, p k * s ^ k) (Icc 0 1) := by
  refine continuousOn_tsum (fun k => (continuous_const.mul (continuous_pow k)).continuousOn)
    hsum.summable fun k s hs => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp k) (pow_nonneg hs.1 k))]
  exact mul_le_of_le_one_right (hp k) (pow_le_one₀ hs.1 hs.2)

/-- A probability generating function is monotone on `[0, 1]`. -/
theorem tsum_mul_pow_le_of_le {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ∑' k, p k * s ^ k ≤ ∑' k, p k * t ^ k :=
  Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst k) (hp k))
    (summable_mul_pow_of_hasSum hp hsum ⟨hs, hst.trans ht⟩)
    (summable_mul_pow_of_hasSum hp hsum ⟨hs.trans hst, ht⟩)

/-- **The extinction probability of a Galton–Watson process**: for the offspring generating
function `G(s) = ∑ pₖ sᵏ`, the probabilities `Gⁿ(0)` of extinction by the `n`-th generation
increase to the smallest fixed point `q` of `G` in `[0, 1]`. -/
theorem exists_tendsto_iterate_tsum_mul_pow {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) :
    ∃ q ∈ Icc (0 : ℝ) 1, ∑' k, p k * q ^ k = q ∧
      (∀ r ∈ Icc (0 : ℝ) 1, ∑' k, p k * r ^ k = r → q ≤ r) ∧
      Tendsto (fun n => (fun s : ℝ => ∑' k, p k * s ^ k)^[n] 0) atTop (𝓝 q) := by
  set G : ℝ → ℝ := fun s => ∑' k, p k * s ^ k with hG
  have hG1 : G 1 = 1 := by simp only [hG, one_pow, mul_one]; exact hsum.tsum_eq
  have hGmaps : ∀ s ∈ Icc (0 : ℝ) 1, G s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨tsum_nonneg fun k => mul_nonneg (hp k) (pow_nonneg hs.1 k),
      hG1 ▸ tsum_mul_pow_le_of_le hp hsum hs.1 hs.2 le_rfl⟩
  set x : ℕ → ℝ := fun n => G^[n] 0 with hx
  have hx01 : ∀ n, x n ∈ Icc (0 : ℝ) 1 := fun n => by
    induction n with
    | zero => exact ⟨le_rfl, zero_le_one⟩
    | succ n ih =>
      simp only [hx, Function.iterate_succ_apply'] at ih ⊢
      exact hGmaps _ ih
  have hstep : ∀ n, x (n + 1) = G (x n) := fun n => by
    simp only [hx, Function.iterate_succ_apply']
  have hmono : Monotone x := by
    refine monotone_nat_of_le_succ fun n => ?_
    induction n with
    | zero => rw [hstep]; exact (hGmaps 0 ⟨le_rfl, zero_le_one⟩).1
    | succ n ih =>
      rw [hstep (n + 1)]
      conv_lhs => rw [hstep n]
      exact tsum_mul_pow_le_of_le hp hsum (hx01 n).1 ih (hx01 (n + 1)).2
  have hbound : ∀ r ∈ Icc (0 : ℝ) 1, G r = r → ∀ n, x n ≤ r := fun r hr hGr n => by
    induction n with
    | zero => exact hr.1
    | succ n ih =>
      rw [hstep, ← hGr]
      exact tsum_mul_pow_le_of_le hp hsum (hx01 n).1 ih hr.2
  have hbdd : BddAbove (range x) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (hx01 n).2⟩
  have hlim : Tendsto x atTop (𝓝 (⨆ n, x n)) := tendsto_atTop_ciSup hmono hbdd
  set q := ⨆ n, x n
  have hq01 : q ∈ Icc (0 : ℝ) 1 :=
    ⟨(hx01 0).1.trans (le_ciSup hbdd 0), ciSup_le fun n => (hx01 n).2⟩
  -- `q` is a fixed point, by continuity
  have hGq : G q = q := by
    have h1 : Tendsto (fun n => x (n + 1)) atTop (𝓝 q) := hlim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => G (x n)) atTop (𝓝 (G q)) :=
      ((continuousOn_tsum_mul_pow hp hsum) q hq01).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hx01⟩)
    simp only [hstep] at h1
    exact tendsto_nhds_unique h2 h1
  exact ⟨q, hq01, hGq, fun r hr hGr => ciSup_le (hbound r hr hGr), hlim⟩

/-- `1 − G(s) = ∑ pₖ (1 − sᵏ)` and `1 − sᵏ = (1 − s)(1 + s + ⋯ + s^{k−1})`. -/
theorem one_sub_tsum_mul_pow {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    1 - ∑' k, p k * s ^ k = ∑' k, p k * ((1 - s) * ∑ i ∈ Finset.range k, s ^ i) := by
  have hgeom : ∀ k, (1 - s) * ∑ i ∈ Finset.range k, s ^ i = 1 - s ^ k := fun k => by
    have := geom_sum_mul s k
    linear_combination -this
  simp_rw [hgeom, mul_sub, mul_one]
  rw [Summable.tsum_sub hsum.summable (summable_mul_pow_of_hasSum hp hsum hs), hsum.tsum_eq]

/-- **The subcritical and critical Galton–Watson processes die out**: for offspring mean
`m = ∑ k pₖ ≤ 1` and `p₁ < 1`, `G(s) > s` on `[0, 1)`, so `1` is the only fixed point of `G` in
`[0, 1]` and the extinction probability is `1`. -/
theorem lt_tsum_mul_pow_of_le_one {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) {m : ℝ}
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : m ≤ 1) (hp1 : p 1 < 1) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : s < ∑' k, p k * s ^ k := by
  have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
  have h1s : 0 < 1 - s := by linarith [hs.2]
  have hle : ∀ k, ∑ i ∈ Finset.range k, s ^ i ≤ k := fun k => by
    calc ∑ i ∈ Finset.range k, s ^ i ≤ ∑ i ∈ Finset.range k, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => pow_le_one₀ hs.1 hs'.2
      _ = k := by simp
  have hterm : ∀ k, p k * ((1 - s) * ∑ i ∈ Finset.range k, s ^ i) ≤ (k * p k) * (1 - s) :=
    fun k => by
      have := mul_le_mul_of_nonneg_left (hle k) (mul_nonneg (hp k) h1s.le)
      linarith
  have hkey : ∑' k, p k * ((1 - s) * ∑ i ∈ Finset.range k, s ^ i) < 1 - s := by
    by_cases hA : ∃ k, 2 ≤ k ∧ 0 < p k
    · obtain ⟨k0, hk0, hpk0⟩ := hA
      have hlt : ∑ i ∈ Finset.range k0, s ^ i < k0 := by
        obtain ⟨j, rfl⟩ : ∃ j, k0 = j + 2 := ⟨k0 - 2, by omega⟩
        rw [Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, pow_one]
        have : ∑ i ∈ Finset.range j, s ^ (i + 1 + 1) ≤ j := by
          calc ∑ i ∈ Finset.range j, s ^ (i + 1 + 1) ≤ ∑ i ∈ Finset.range j, (1 : ℝ) :=
                Finset.sum_le_sum fun i _ => pow_le_one₀ hs.1 hs'.2
            _ = j := by simp
        push_cast
        linarith [hs.2]
      calc ∑' k, p k * ((1 - s) * ∑ i ∈ Finset.range k, s ^ i)
          < ∑' k, (k * p k) * (1 - s) := by
            refine Summable.tsum_lt_tsum (i := k0) hterm ?_ ?_ (hm.summable.mul_right _)
            · have := mul_lt_mul_of_pos_left hlt (mul_pos hpk0 h1s)
              linarith
            · refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hp k)
                (mul_nonneg h1s.le (Finset.sum_nonneg fun i _ => pow_nonneg hs.1 i))) hterm
                (hm.summable.mul_right _)
        _ = m * (1 - s) := (hm.mul_right _).tsum_eq
        _ ≤ 1 - s := mul_le_of_le_one_left h1s.le hm1
    · push Not at hA
      rw [tsum_eq_single 1 fun k hk => by
        rcases Nat.lt_or_ge k 2 with h | h
        · obtain rfl : k = 0 := by omega
          simp
        · rw [le_antisymm (hA k h) (hp k), zero_mul]]
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
      nlinarith
  have := one_sub_tsum_mul_pow hp hsum hs'
  linarith

/-- **The supercritical Galton–Watson processes survive**: for offspring mean `m = ∑ k pₖ > 1`,
`G` has a fixed point in `[0, 1)`, so the extinction probability is `< 1`. -/
theorem exists_tsum_mul_pow_eq_of_one_lt {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1) {m : ℝ}
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m) :
    ∃ r ∈ Ico (0 : ℝ) 1, ∑' k, p k * r ^ k = r := by
  -- a partial sum of the mean exceeds `1`
  obtain ⟨K, hK⟩ := (hm.tendsto_sum_nat.eventually (lt_mem_nhds hm1)).exists
  set F : ℝ → ℝ := fun s => ∑ k ∈ Finset.range K, p k * ∑ i ∈ Finset.range k, s ^ i
  have hF1 : F 1 = ∑ k ∈ Finset.range K, (k : ℝ) * p k := by
    simp only [F, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mul_comm]
  have hFc : Continuous F := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hFc.continuousAt.eventually (lt_mem_nhds (hF1 ▸ hK : 1 < F 1)))
  set s0 := max 0 (1 - ε / 2)
  have hs0 : s0 ∈ Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt one_pos (by linarith)⟩
  have hs0' : s0 ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs0
  have hFs0 : 1 < F s0 := hball (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> [skip; linarith [hs0.2]]
    have : 1 - ε / 2 ≤ s0 := le_max_right _ _
    linarith)
  -- `G(s₀) < s₀`
  have hG : ∑' k, p k * s0 ^ k < s0 := by
    have h := one_sub_tsum_mul_pow hp hsum hs0'
    have hnn : ∀ k, 0 ≤ p k * ((1 - s0) * ∑ i ∈ Finset.range k, s0 ^ i) := fun k =>
      mul_nonneg (hp k) (mul_nonneg (by linarith [hs0.2])
        (Finset.sum_nonneg fun i _ => pow_nonneg hs0.1 i))
    have hsumm : Summable fun k => p k * ((1 - s0) * ∑ i ∈ Finset.range k, s0 ^ i) := by
      refine Summable.of_nonneg_of_le hnn (fun k => ?_) (hsum.summable.sub
        (summable_mul_pow_of_hasSum hp hsum hs0'))
      have hgeom : (1 - s0) * ∑ i ∈ Finset.range k, s0 ^ i = 1 - s0 ^ k := by
        have := geom_sum_mul s0 k
        linear_combination -this
      rw [hgeom]
      linarith
    have hpart := hsumm.sum_le_tsum (Finset.range K) (fun k _ => hnn k)
    have : ∑ k ∈ Finset.range K, p k * ((1 - s0) * ∑ i ∈ Finset.range k, s0 ^ i) =
        (1 - s0) * F s0 := by
      simp only [F]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h1s : 0 < 1 - s0 := by linarith [hs0.2]
    nlinarith
  -- the intermediate value theorem on `[0, s₀]`
  have hcont : ContinuousOn (fun s => ∑' k, p k * s ^ k - s) (Icc 0 s0) :=
    ((continuousOn_tsum_mul_pow hp hsum).mono (Icc_subset_Icc le_rfl hs0'.2)).sub
      continuousOn_id
  have h0mem : (0 : ℝ) ∈ Icc ((fun s => ∑' k, p k * s ^ k - s) s0)
      ((fun s => ∑' k, p k * s ^ k - s) 0) :=
    ⟨by simp only; linarith, by
      simp only [sub_zero]
      exact tsum_nonneg fun k => mul_nonneg (hp k) (pow_nonneg (le_refl (0 : ℝ)) k)⟩
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs0.1 hcont h0mem
  exact ⟨r, ⟨hr.1, lt_of_le_of_lt hr.2 hs0.2⟩, sub_eq_zero.1 hr0⟩

/-- **Extinction is certain for `m ≤ 1`**: the probabilities of extinction by the `n`-th generation
tend to `1` for offspring mean `m ≤ 1` and `p₁ < 1`. -/
theorem tendsto_iterate_tsum_mul_pow_of_le_one {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hsum : HasSum p 1)
    {m : ℝ}
    (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : m ≤ 1) (hp1 : p 1 < 1) :
    Tendsto (fun n => (fun s : ℝ => ∑' k, p k * s ^ k)^[n] 0) atTop (𝓝 1) := by
  obtain ⟨q, hq, hGq, -, hlim⟩ := exists_tendsto_iterate_tsum_mul_pow hp hsum
  rcases eq_or_lt_of_le hq.2 with h | h
  · rwa [h] at hlim
  · have := lt_tsum_mul_pow_of_le_one hp hsum hm hm1 hp1 ⟨hq.1, h⟩
    linarith

/-- **Survival is possible for `m > 1`**: the probabilities of extinction by the `n`-th generation
tend to a limit `q < 1` for offspring mean `m > 1`. -/
theorem exists_tendsto_iterate_tsum_mul_pow_lt_one {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hsum : HasSum p 1)
    {m : ℝ} (hm : HasSum (fun k : ℕ => (k : ℝ) * p k) m) (hm1 : 1 < m) :
    ∃ q < 1, Tendsto (fun n => (fun s : ℝ => ∑' k, p k * s ^ k)^[n] 0) atTop (𝓝 q) := by
  obtain ⟨q, -, -, hmin, hlim⟩ := exists_tendsto_iterate_tsum_mul_pow hp hsum
  obtain ⟨r, hr, hGr⟩ := exists_tsum_mul_pow_eq_of_one_lt hp hsum hm hm1
  exact ⟨q, (hmin r (Ico_subset_Icc_self hr) hGr).trans_lt hr.2, hlim⟩

/-- `K^{(j)}/N^j → p^j` for `N → ∞` and `K/N → p`, the falling factorial `K(K − 1)⋯(K − j + 1)`. -/
theorem tendsto_descFactorial_div_pow {N K : ℕ → ℕ} {p : ℝ} (hN : Tendsto N atTop atTop)
    (hK : Tendsto (fun m => (K m : ℝ) / N m) atTop (𝓝 p)) (j : ℕ) :
    Tendsto (fun m => ((K m).descFactorial j : ℝ) / (N m : ℝ) ^ j) atTop (𝓝 (p ^ j)) := by
  have hinv : Tendsto (fun m => 1 / (N m : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hN
  have h := tendsto_finsetProd (Finset.range j) fun i _ =>
    hK.sub (hinv.const_mul (i : ℝ))
  simp only [mul_zero, sub_zero, Finset.prod_const, Finset.card_range] at h
  refine h.congr' ?_
  filter_upwards [hN.eventually_ge_atTop 1] with m hm
  have hN0 : (N m : ℝ) ≠ 0 := by exact_mod_cast (by omega : N m ≠ 0)
  rw [cast_descFactorial_eq_prod, show (N m : ℝ) ^ j = ∏ _i ∈ Finset.range j, (N m : ℝ) by
    rw [Finset.prod_const, Finset.card_range], ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  field_simp

/-- **Sampling without replacement approaches sampling with replacement**: the hypergeometric
probabilities `C(K, k) C(N − K, n − k)/C(N, n)` of `k` marked items in a sample of `n` from `N`, `K`
of them marked, tend to the binomial `C(n, k) pᵏ (1 − p)^{n−k}` as `N → ∞` with `K/N → p`. -/
theorem tendsto_choose_mul_choose_div_choose {N K : ℕ → ℕ} {p : ℝ} (hN : Tendsto N atTop atTop)
    (hKN : ∀ m, K m ≤ N m) (hK : Tendsto (fun m => (K m : ℝ) / N m) atTop (𝓝 p)) {n k : ℕ}
    (hk : k ≤ n) :
    Tendsto (fun m => ((K m).choose k * (N m - K m).choose (n - k) : ℝ) / (N m).choose n) atTop
      (𝓝 (n.choose k * p ^ k * (1 - p) ^ (n - k))) := by
  have hK' : Tendsto (fun m => ((N m - K m : ℕ) : ℝ) / N m) atTop (𝓝 (1 - p)) := by
    refine (tendsto_const_nhds.sub hK).congr' ?_
    filter_upwards [hN.eventually_ge_atTop 1] with m hm
    have hN0 : (N m : ℝ) ≠ 0 := by exact_mod_cast (by omega : N m ≠ 0)
    rw [Nat.cast_sub (hKN m)]
    field_simp
  have hNN : Tendsto (fun m => (N m : ℝ) / N m) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [hN.eventually_ge_atTop 1] with m hm
      have hN0 : (N m : ℝ) ≠ 0 := by exact_mod_cast (by omega : N m ≠ 0)
      rw [div_self hN0])
  have h1 := tendsto_descFactorial_div_pow hN hK k
  have h2 := tendsto_descFactorial_div_pow hN hK' (n - k)
  have h3 := tendsto_descFactorial_div_pow hN hNN n
  rw [one_pow] at h3
  have h := ((h1.mul h2).div h3 one_ne_zero).const_mul (n.choose k : ℝ)
  rw [div_one, ← mul_assoc] at h
  refine h.congr' ?_
  filter_upwards [hN.eventually_ge_atTop (n + 1)] with m hm
  have hN0 : (N m : ℝ) ≠ 0 := by exact_mod_cast (by omega : N m ≠ 0)
  -- `C(a, b) = a^{(b)}/b!`
  have hc : ∀ a b : ℕ, (a.choose b : ℝ) = a.descFactorial b / b ! := fun a b => by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp
  have hnk := Nat.choose_mul_factorial_mul_factorial hk
  have hnk' : (n.choose k : ℝ) * k ! * (n - k)! = n ! := by exact_mod_cast hnk
  simp only [Pi.div_apply]
  rw [hc (K m) k, hc (N m - K m) (n - k), hc (N m) n]
  have hd : ((N m).descFactorial n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 (by omega : n ≤ N m)).ne'
  rw [show (N m : ℝ) ^ n = (N m : ℝ) ^ k * (N m : ℝ) ^ (n - k) by
    rw [← pow_add, Nat.add_sub_cancel' hk]]
  field_simp
  linear_combination ((K m).descFactorial k * (N m - K m).descFactorial (n - k) : ℝ) * hnk'

/-- **The terms of the coupon collector's limit**: with `m = ⌊n log n + cn⌋`,
`n^k (1 − k/n)^m → e^{−ck}` for each `k`, through `−x/(1 − x) ≤ log(1 − x) ≤ −x`. -/
theorem tendsto_pow_mul_one_sub_div_pow_floor (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ k * (1 - k / n) ^ ⌊n * Real.log n + c * n⌋₊) atTop
      (𝓝 (rexp (-(c * k)))) := by
  set m : ℕ → ℕ := fun n => ⌊(n : ℝ) * Real.log n + c * n⌋₊ with hm
  set L : ℕ → ℝ := fun n => k * Real.log n + m n * Real.log (1 - k / n) with hL
  -- `L n → −ck`
  have hlow : Tendsto (fun n : ℕ => -(k * (k * Real.log n / (n - k) + c * (n / (n - k)))))
      atTop (𝓝 (-(c * k))) := by
    have h1 : Tendsto (fun n : ℕ => Real.log n / (1 * (n : ℝ) + -k)) atTop (𝓝 0) := by
      have := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-(k : ℝ)) 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      simp only [pow_one, Function.comp_def] at this
      exact this
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) / (n - k)) atTop (𝓝 1) := by
      have := tendsto_natCast_div_add_atTop (𝕜 := ℝ) (-(k : ℝ))
      simpa [sub_eq_add_neg] using this
    have := ((h1.const_mul (k : ℝ)).add (h2.const_mul c)).const_mul (k : ℝ)
    simp only [one_mul, ← sub_eq_add_neg, mul_zero, zero_add, mul_one] at this
    simpa [mul_div_assoc, mul_comm] using this.neg
  have hup : Tendsto (fun n : ℕ => -(c * k) + k / n) atTop (𝓝 (-(c * k))) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := -(c * k))).add
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (k : ℝ))
  -- eventually `n > 2k` and `n log n + cn ≥ 0`
  have hev : ∀ᶠ n : ℕ in atTop, 2 * k < n ∧ 0 ≤ (n : ℝ) * Real.log n + c * n := by
    have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (-c)
    filter_upwards [eventually_gt_atTop (2 * k), hlog] with n hn hl
    refine ⟨hn, ?_⟩
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [Function.comp_apply] at hl
    nlinarith
  have hLlim : Tendsto L atTop (𝓝 (-(c * k))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [hev] with n hn'
      obtain ⟨hn, hpos⟩ := hn'
      have hnk : (k : ℝ) < n := by exact_mod_cast (by omega : k < n)
      have hn0 : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hx : 0 < 1 - (k : ℝ) / n := by rw [sub_pos, div_lt_one hn0]; exact hnk
      have hlog := Real.one_sub_inv_le_log_of_pos hx
      rw [show 1 - (1 - (k : ℝ) / n)⁻¹ = -(k / (n - k)) by field_simp; ring] at hlog
      have hm : (m n : ℝ) ≤ n * Real.log n + c * n := Nat.floor_le hpos
      have hkn : 0 ≤ (k : ℝ) / (n - k) := div_nonneg (Nat.cast_nonneg k) (by linarith)
      have h1 : -((n * Real.log n + c * n) * (k / (n - k))) ≤ m n * Real.log (1 - k / n) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (m n)]
      simp only [hL]
      have e : -(k * (k * Real.log n / (n - k) + c * (n / (n - k)))) =
          k * Real.log n - (n * Real.log n + c * n) * (k / (n - k)) := by
        field_simp
        ring
      rw [e]
      linarith
    · filter_upwards [hev] with n hn'
      obtain ⟨hn, hpos⟩ := hn'
      have hnk : (k : ℝ) < n := by exact_mod_cast (by omega : k < n)
      have hn0 : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hx : 0 < 1 - (k : ℝ) / n := by rw [sub_pos, div_lt_one hn0]; exact hnk
      have hlog := Real.log_le_sub_one_of_pos hx
      have hm : n * Real.log n + c * n - 1 < (m n : ℝ) := by
        have := Nat.lt_floor_add_one ((n : ℝ) * Real.log n + c * n)
        simp only [hm] at this ⊢
        linarith
      have hkn : 0 ≤ (k : ℝ) / n := div_nonneg (Nat.cast_nonneg k) hn0.le
      have h1 : (m n : ℝ) * Real.log (1 - k / n) ≤ -((n * Real.log n + c * n - 1) * (k / n)) := by
        nlinarith
      simp only [hL]
      have e : -(c * k) + k / n = k * Real.log n - (n * Real.log n + c * n - 1) * (k / n) := by
        field_simp
        ring
      rw [e]
      linarith
  refine ((Real.continuous_exp.tendsto _).comp hLlim).congr' ?_
  filter_upwards [hev] with n hn'
  have hn := hn'.1
  have hnk : (k : ℝ) < n := by exact_mod_cast (by omega : k < n)
  have hn0 : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hx : 0 < 1 - (k : ℝ) / n := by rw [sub_pos, div_lt_one hn0]; exact hnk
  simp only [Function.comp_apply, hL, Real.exp_add]
  rw [← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity), Real.exp_log (by positivity)]

/-- `C(n, k)(1 − k/n)^m → e^{−ck}/k!` for `m = ⌊n log n + cn⌋`: the expected number of `k`-sets of
coupons missed by `m` draws. -/
theorem tendsto_choose_mul_one_sub_div_pow_floor (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) * (1 - k / n) ^ ⌊n * Real.log n + c * n⌋₊) atTop
      (𝓝 (rexp (-(c * k)) / k !)) := by
  have hd := tendsto_descFactorial_div_pow (N := id) (K := id) (p := 1) tendsto_id
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      simp [div_self this])) k
  simp only [id, one_pow] at hd
  have h := (hd.mul (tendsto_pow_mul_one_sub_div_pow_floor c k)).div_const (k ! : ℝ)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

/-- The domination `C(n, k)(1 − k/n)^m ≤ e^{k(1−c)}/k!`, `k ≤ n`, eventually, for
`m = ⌊n log n + cn⌋`. -/
theorem choose_mul_one_sub_div_pow_floor_le (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n,
      (n.choose k : ℝ) * (1 - k / n) ^ ⌊n * Real.log n + c * n⌋₊ ≤ rexp (1 - c) ^ k / k ! := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (-c)
  filter_upwards [eventually_ge_atTop 1, hlog] with n hn hl
  intro k hk
  simp only [Function.comp_apply] at hl
  set m := ⌊(n : ℝ) * Real.log n + c * n⌋₊ with hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 : 0 ≤ 1 - (k : ℝ) / n := by
    rw [sub_nonneg, div_le_one hn0]; exact_mod_cast hk
  have hc : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k ! := Nat.choose_le_pow_div k n
  have hexp : (1 - (k : ℝ) / n) ^ m ≤ rexp (-(k / n * m)) := by
    rw [show -(k / n * (m : ℝ)) = (m : ℝ) * (-(k / n)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hx0 (Real.one_sub_le_exp_neg _) _
  have hmlt : (n : ℝ) * Real.log n + c * n - 1 < m := by
    have := Nat.lt_floor_add_one ((n : ℝ) * Real.log n + c * n)
    rw [← hm] at this
    linarith
  have hkm : rexp (-(k / n * m)) * (n : ℝ) ^ k ≤ rexp (1 - c) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_log hn0, ← Real.exp_nat_mul, Real.exp_log hn0,
      ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hkn : (k : ℝ) / n * (n * Real.log n + c * n - 1) ≤ k / n * m :=
      mul_le_mul_of_nonneg_left hmlt.le (div_nonneg (Nat.cast_nonneg k) hn0.le)
    have e : (k : ℝ) / n * (n * Real.log n + c * n - 1) = k * Real.log n + c * k - k / n := by
      field_simp
    have hkn' : (k : ℝ) / n ≤ k := div_le_self (Nat.cast_nonneg k) (by exact_mod_cast hn)
    nlinarith
  calc (n.choose k : ℝ) * (1 - k / n) ^ m ≤ (n : ℝ) ^ k / k ! * rexp (-(k / n * m)) :=
        mul_le_mul hc hexp (pow_nonneg hx0 _) (by positivity)
    _ = rexp (-(k / n * m)) * (n : ℝ) ^ k / k ! := by ring
    _ ≤ rexp (1 - c) ^ k / k ! := by gcongr

open Finset in
/-- **The number of missing coupons is asymptotically Poisson**: after `⌊n log n + cn⌋` draws the
number of coupons never drawn is `j` with probability tending to `e^{−λ} λʲ/j!`, `λ = e^{−c}`; the
`k`-th inclusion–exclusion term `(−1)ᵏ C(n, j) C(n − j, k)(1 − (j + k)/n)^m` tends to
`(e^{−cj}/j!)(−e^{−c})ᵏ/k!`. -/
theorem tendsto_card_card_sdiff_image_div (c : ℝ) (j : ℕ) :
    Tendsto (fun n : ℕ => (#{f : Fin ⌊n * Real.log n + c * n⌋₊ → Fin n |
      #(Finset.univ \ Finset.univ.image f) = j} : ℝ) / (n : ℝ) ^ ⌊n * Real.log n + c * n⌋₊)
        atTop (𝓝 (rexp (-rexp (-c)) * rexp (-c) ^ j / j !)) := by
  set m : ℕ → ℕ := fun n => ⌊(n : ℝ) * Real.log n + c * n⌋₊ with hm
  set G : ℕ → ℕ → ℝ := fun n k => if j + k ≤ n then
    (-1) ^ k * ((j + k).choose j : ℝ) * ((n.choose (j + k) : ℝ) * (1 - (j + k : ℕ) / n) ^ m n)
      else 0 with hG
  -- the probability as a series
  have hser : ∀ n : ℕ, j ≤ n → 0 < n → (#{f : Fin (m n) → Fin n |
      #(Finset.univ \ Finset.univ.image f) = j} : ℝ) / (n : ℝ) ^ m n = ∑' k, G n k :=
    fun n hjn hn => by
    have h := card_surjective_eq_sum (m n) (n - j)
    have h' : (#{g : Fin (m n) → Fin (n - j) | Function.Surjective g} : ℝ) =
        ∑ k ∈ Finset.range (n - j + 1), (-1) ^ k * ((n - j).choose k : ℝ) *
          ((n - j - k : ℕ) : ℝ) ^ m n := by exact_mod_cast h
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [card_card_sdiff_image_eq (m n) hjn, Nat.cast_mul, h', Finset.mul_sum, Finset.sum_div,
      tsum_eq_sum (s := Finset.range (n - j + 1)) fun k hk => by
        simp only [hG, Finset.mem_range, not_lt] at hk ⊢
        simp only [show ¬j + k ≤ n by omega, ↓reduceIte]]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    simp only [hG, show j + k ≤ n by omega, ↓reduceIte]
    have hch := Nat.choose_mul (n := n) (k := j + k) (s := j) (by omega)
    rw [show j + k - j = k by omega] at hch
    have hch' : (n.choose (j + k) : ℝ) * ((j + k).choose j) = n.choose j * (n - j).choose k := by
      exact_mod_cast hch
    rw [show n - j - k = n - (j + k) by omega, Nat.cast_sub (by omega : j + k ≤ n),
      show (1 - ((j + k : ℕ) : ℝ) / n) ^ m n = ((n : ℝ) - (j + k : ℕ)) ^ m n / (n : ℝ) ^ m n by
        rw [← div_pow, sub_div, div_self hn0]]
    linear_combination (-((-1) ^ k * ((n : ℝ) - (j + k : ℕ)) ^ m n / (n : ℝ) ^ m n)) * hch'
  -- `C(j + k, j)/(j + k)! = 1/(j! k!)`
  have hfac : ∀ k : ℕ, ((j + k).choose j : ℝ) / (j + k)! = 1 / (j ! * k !) := fun k => by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ j + k)
    rw [show j + k - j = k by omega] at h
    have h' : ((j + k).choose j : ℝ) * j ! * k ! = (j + k)! := by exact_mod_cast h
    have : ((j + k)! : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  have hlimk : ∀ k : ℕ, Tendsto (fun n => G n k) atTop
      (𝓝 (rexp (-c) ^ j / j ! * ((-rexp (-c)) ^ k / k !))) := fun k => by
    have h := (tendsto_choose_mul_one_sub_div_pow_floor c (j + k)).const_mul
      ((-1) ^ k * ((j + k).choose j : ℝ))
    have e : (-1) ^ k * ((j + k).choose j : ℝ) * (rexp (-(c * (j + k : ℕ))) / (j + k)!) =
        rexp (-c) ^ j / j ! * ((-rexp (-c)) ^ k / k !) := by
      rw [mul_assoc, mul_div_assoc', mul_comm ((j + k).choose j : ℝ), mul_div_assoc, hfac,
        neg_pow (rexp (-c)), ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      rw [show -(c * ((j + k : ℕ) : ℝ)) = (j : ℝ) * -c + k * -c by push_cast; ring, Real.exp_add]
      ring
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (j + k)] with n hn
    simp only [hG, hm, hn, ↓reduceIte]
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ k, ‖G n k‖ ≤
      rexp (1 - c) ^ j / j ! * (rexp (1 - c) ^ k / k !) := by
    filter_upwards [choose_mul_one_sub_div_pow_floor_le c] with n hn
    intro k
    by_cases hk : j + k ≤ n
    · simp only [hG, hk, ↓reduceIte]
      have h := hn (j + k) hk
      have hnn : 0 ≤ (n.choose (j + k) : ℝ) * (1 - (j + k : ℕ) / n) ^ m n := by
        have : (0 : ℝ) ≤ 1 - (j + k : ℕ) / n := by
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · simp [h0]
          · rw [sub_nonneg, div_le_one (by exact_mod_cast h0)]; exact_mod_cast hk
        positivity
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast,
        Real.norm_of_nonneg hnn]
      calc ((j + k).choose j : ℝ) * ((n.choose (j + k) : ℝ) * (1 - (j + k : ℕ) / n) ^ m n)
          ≤ ((j + k).choose j : ℝ) * (rexp (1 - c) ^ (j + k) / (j + k)!) := by gcongr
        _ = rexp (1 - c) ^ j / j ! * (rexp (1 - c) ^ k / k !) := by
          rw [mul_div_assoc', mul_comm ((j + k).choose j : ℝ), mul_div_assoc, hfac, pow_add]
          ring
    · simp only [hG, hk, ↓reduceIte, norm_zero]
      positivity
  have hsum := tendsto_tsum_of_dominated_convergence
    ((Real.summable_pow_div_factorial _).mul_left _) hlimk hbound
  rw [tsum_mul_left, show (∑' k, (-rexp (-c)) ^ k / (k ! : ℝ)) = rexp (-rexp (-c)) by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]] at hsum
  rw [show rexp (-rexp (-c)) * rexp (-c) ^ j / j ! = rexp (-c) ^ j / j ! * rexp (-rexp (-c)) by
    ring]
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (j + 1)] with n hn
  exact (hser n (by omega) (by omega)).symm

open Finset in
/-- **The coupon collector's limit law**: `m = ⌊n log n + cn⌋` draws find all `n` coupons with
probability tending to `e^{−e^{−c}}`, so `(T − n log n)/n` tends in law to the Gumbel law; the case
`j = 0` of the Poisson law of the missing coupons. -/
theorem tendsto_card_surjective_div (c : ℝ) :
    Tendsto (fun n : ℕ =>
      (#{f : Fin ⌊n * Real.log n + c * n⌋₊ → Fin n | Function.Surjective f} : ℝ) /
        (n : ℝ) ^ ⌊n * Real.log n + c * n⌋₊) atTop (𝓝 (rexp (-rexp (-c)))) := by
  have h := tendsto_card_card_sdiff_image_div c 0
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at h
  refine h.congr fun n => ?_
  congr 3
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
    Finset.sdiff_eq_empty_iff_subset, Finset.univ_subset_iff]
  constructor
  · intro hf y
    have : y ∈ Finset.univ.image f := hf ▸ Finset.mem_univ y
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
    exact ⟨i, hi⟩
  · intro hf
    exact Finset.eq_univ_of_forall fun y => by
      obtain ⟨i, hi⟩ := hf y
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩

/-- `C(2n, n)/4ⁿ → 0`, as `C(2n, n)/4ⁿ ~ 1/√(πn)`. -/
theorem tendsto_choose_div_four_pow : Tendsto (fun n : ℕ => ((2 * n).choose n : ℝ) / 4 ^ n) atTop
    (𝓝 0) := by
  have h := tendsto_sqrt_mul_binomial_half_central
  have hinv : Tendsto (fun n : ℕ => 1 / √(n : ℝ)) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have := h.mul hinv
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 hn'
  rw [binomial_real_singleton, show 2 * n - n = n by omega,
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc ((2 * n).choose n : ℝ), ← mul_pow,
    show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, one_div_pow]
  field_simp

open Finset in
/-- **The simple random walk is recurrent**: the probability `C(2n, n)/4ⁿ` that it avoids `0` up to
time `2n` tends to `0`. -/
theorem tendsto_card_ballotLead_ne_zero_div :
    Tendsto (fun n : ℕ => (#{f : Fin (2 * n) → Bool | ∀ k : Fin (2 * n),
      ballotLead f (k + 1) ≠ 0} : ℝ) / 4 ^ n) atTop (𝓝 0) := by
  refine tendsto_choose_div_four_pow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [card_ballotLead_ne_zero hn]

open Finset in
/-- Each value of the walk at time `n` is taken by at most `C(n, ⌊n/2⌋)` paths. -/
theorem card_ballotLead_eq_le (n : ℕ) (k : ℤ) :
    #{f : Fin n → Bool | ballotLead f n = k} ≤ n.choose (n / 2) := by
  by_cases h : ∃ c : ℕ, 2 * (c : ℤ) - n = k
  · obtain ⟨c, hc⟩ := h
    have e : (univ.filter fun f : Fin n → Bool => ballotLead f n = k) =
        univ.filter fun f => #{i | f i = true} = c := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ballotLead_self]
      omega
    rw [e, card_filter_card_eq_true]
    exact Nat.choose_le_middle c n
  · push Not at h
    have e : (univ.filter fun f : Fin n → Bool => ballotLead f n = k) = ∅ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ballotLead_self,
        Finset.notMem_empty, iff_false]
      exact h _
    rw [e, Finset.card_empty]
    exact Nat.zero_le _

/-- `C(n, ⌊n/2⌋)/2ⁿ → 0`, being at most `C(2m, m)/4ᵐ`, `m = ⌊n/2⌋`. -/
theorem tendsto_choose_half_div_two_pow :
    Tendsto (fun n : ℕ => (n.choose (n / 2) : ℝ) / 2 ^ n) atTop (𝓝 0) := by
  have hle : ∀ n : ℕ, (n.choose (n / 2) : ℝ) / 2 ^ n ≤ ((2 * (n / 2)).choose (n / 2) : ℝ) /
      4 ^ (n / 2) := fun n => by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [show 2 * m / 2 = m by omega, pow_mul]
      norm_num
    · rw [show (2 * m + 1) / 2 = m by omega]
      have h1 : (2 * m + 1).choose m ≤ 2 * (2 * m).choose m := by
        rw [← Nat.choose_symm_half, Nat.choose_succ_succ]
        have := Nat.choose_le_middle (m + 1) (2 * m)
        rw [show 2 * m / 2 = m by omega] at this
        simp only [Nat.succ_eq_add_one] at *
        omega
      have h1' : ((2 * m + 1).choose m : ℝ) ≤ 2 * (2 * m).choose m := by exact_mod_cast h1
      rw [pow_succ, pow_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) m]
  have h := tendsto_choose_div_four_pow.comp (Nat.tendsto_div_const_atTop (by norm_num : 2 ≠ 0))
  exact squeeze_zero (fun n => by positivity) hle h

open Finset in
/-- **The walk reaches every level**: for `a ≥ 1`, `P(max_{k ≤ n} S_k ≥ a) → 1`; by the reflection
principle and symmetry the complement is `P(−a ≤ S_n < a) ≤ 2a C(n, ⌊n/2⌋)/2ⁿ`. -/
theorem tendsto_card_exists_ballotLead_ge_div {a : ℕ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (#{f : Fin n → Bool | ∃ k, k ≤ n ∧ (a : ℤ) ≤ ballotLead f k} : ℝ) /
      2 ^ n) atTop (𝓝 1) := by
  have key : ∀ n : ℕ, (2 : ℝ) ^ n - 2 * a * n.choose (n / 2) ≤
      #{f : Fin n → Bool | ∃ k, k ≤ n ∧ (a : ℤ) ≤ ballotLead f k} := fun n => by
    rw [card_exists_ballotLead_ge ha]
    -- the paths ending above `a` against those ending below `−a`
    have hneg : #{f : Fin n → Bool | (a : ℤ) < ballotLead f n} =
        #{f : Fin n → Bool | ballotLead f n < -a} := by
      refine Finset.card_bij (fun f _ => fun i => !f i) (fun f hf => ?_) (fun f _ g _ h => ?_)
        (fun g hg => ⟨fun i => !g i, ?_, by funext i; simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        rw [ballotLead_not]
        linarith
      · funext i
        have := congrFun h i
        simpa using this
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        rw [ballotLead_not]
        linarith
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n → Bool)))
      (fun f => (a : ℤ) ≤ ballotLead f n)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n → Bool)).filter fun f => ¬(a : ℤ) ≤ ballotLead f n)
      (fun f => ballotLead f n < -a)
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    have e1 : (univ.filter fun f : Fin n → Bool => ¬(a : ℤ) ≤ ballotLead f n ∧
        ballotLead f n < -a) = univ.filter fun f => ballotLead f n < -a := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by omega, h⟩
    rw [e1] at h2
    -- the paths ending in `[−a, a)`
    have hmid : #{f : Fin n → Bool | ¬(a : ℤ) ≤ ballotLead f n ∧ ¬ballotLead f n < -a} ≤
        2 * a * n.choose (n / 2) := by
      calc #{f : Fin n → Bool | ¬(a : ℤ) ≤ ballotLead f n ∧ ¬ballotLead f n < -a}
          ≤ #((Finset.Ico (-(a : ℤ)) a).biUnion fun k =>
              univ.filter fun f : Fin n → Bool => ballotLead f n = k) := by
            refine Finset.card_le_card fun f hf => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
            simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ,
              true_and]
            exact ⟨ballotLead f n, ⟨by omega, by omega⟩, rfl⟩
        _ ≤ ∑ k ∈ Finset.Ico (-(a : ℤ)) a,
              #(univ.filter fun f : Fin n → Bool => ballotLead f n = k) :=
            Finset.card_biUnion_le
        _ ≤ ∑ k ∈ Finset.Ico (-(a : ℤ)) a, n.choose (n / 2) :=
            Finset.sum_le_sum fun k _ => card_ballotLead_eq_le n k
        _ = 2 * a * n.choose (n / 2) := by
            rw [Finset.sum_const, Int.card_Ico, smul_eq_mul]
            congr 1
            omega
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    rw [hneg]
    have h1' : ((#{f : Fin n → Bool | (a : ℤ) ≤ ballotLead f n} : ℕ) : ℝ) +
        #{f : Fin n → Bool | ¬(a : ℤ) ≤ ballotLead f n} = 2 ^ n := by exact_mod_cast h1
    have h2' : ((#{f : Fin n → Bool | ballotLead f n < -a} : ℕ) : ℝ) +
        #{f : Fin n → Bool | ¬(a : ℤ) ≤ ballotLead f n ∧ ¬ballotLead f n < -a} =
          #{f : Fin n → Bool | ¬(a : ℤ) ≤ ballotLead f n} := by exact_mod_cast h2
    have hmid' : ((#{f : Fin n → Bool | ¬(a : ℤ) ≤ ballotLead f n ∧ ¬ballotLead f n < -a} : ℕ) :
        ℝ) ≤ 2 * a * n.choose (n / 2) := by exact_mod_cast hmid
    push_cast
    linarith
  have hupper : ∀ n : ℕ, (#{f : Fin n → Bool | ∃ k, k ≤ n ∧ (a : ℤ) ≤ ballotLead f k} : ℝ) /
      2 ^ n ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    have := Finset.card_le_univ (univ.filter fun f : Fin n → Bool =>
      ∃ k, k ≤ n ∧ (a : ℤ) ≤ ballotLead f k)
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact_mod_cast this
  have hlow := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_choose_half_div_two_pow.const_mul (2 * (a : ℝ)))
  rw [mul_zero, sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_) hupper
  have := key n
  rw [le_div_iff₀ (by positivity)]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  calc (1 - 2 * a * ((n.choose (n / 2) : ℝ) / 2 ^ n)) * 2 ^ n =
      2 ^ n - 2 * a * n.choose (n / 2) := by field_simp
    _ ≤ _ := this

/-- `log n! = ∑_{p ≤ n} v_p(n!) log p`, the factorization of `n!` over the primes up to `n`. -/
theorem log_factorial_eq_sum_primesLE (n : ℕ) :
    Real.log (n ! : ℝ) = ∑ p ∈ Nat.primesLE n, ((n !).factorization p : ℝ) * Real.log p := by
  have hfac := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
  have hsupp : (n !).factorization.support ⊆ Nat.primesLE n := fun p hp => by
    have hp' := Nat.prime_of_mem_primeFactors hp
    rw [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hp'⟩
    by_contra h
    push Not at h
    rw [Finsupp.mem_support_iff, Nat.factorization_factorial_eq_zero_of_lt (by omega)] at hp
    exact hp rfl
  conv_lhs => rw [← hfac]
  rw [Finsupp.prod, Finset.prod_subset hsupp fun p _ hp => by
    rw [Finsupp.notMem_support_iff.1 hp, pow_zero]]
  push_cast
  rw [Real.log_prod fun p hp => by
    have := (Nat.prime_of_mem_primesLE hp).pos
    positivity]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.log_pow]

/-- The upper bound of the prime harmonic sums: `∑_{p ≤ n} log p/p ≤ log n + log 4`, as
`n/p ≤ ⌊n/p⌋ + 1 ≤ v_p(n!) + 1`, `log n! ≤ n log n` and `∑_{p ≤ n} log p ≤ n log 4`. -/
theorem sum_primesLE_log_div_le {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ p ∈ Nat.primesLE n, (n : ℝ) * (Real.log p / p) ≤
      ((n !).factorization p + 1 : ℝ) * Real.log p := fun p hp => by
    have hpp := Nat.prime_of_mem_primesLE hp
    have hpn : p ≤ n := Nat.le_of_mem_primesLE hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    -- `v_p(n!) ≥ ⌊n/p⌋`, the first term of Legendre's formula
    have hv : n / p ≤ (n !).factorization p := by
      rw [Nat.factorization_factorial hpp (Nat.lt_add_one (Nat.log p n))]
      have h1 : 1 ∈ Finset.Ico 1 (Nat.log p n + 1) := by
        simp only [Finset.mem_Ico, le_refl, true_and]
        exact Nat.succ_le_succ (Nat.log_pos hpp.one_lt hpn)
      have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) h1
      simpa using this
    have hdiv : (n : ℝ) / p ≤ (n / p : ℕ) + 1 := by
      rw [div_le_iff₀ hp0]
      have := Nat.lt_div_mul_add (a := n) hpp.pos
      have : (n : ℝ) < (n / p : ℕ) * p + p := by exact_mod_cast this
      linarith
    have hv' : ((n / p : ℕ) : ℝ) ≤ (n !).factorization p := by exact_mod_cast hv
    calc (n : ℝ) * (Real.log p / p) = n / p * Real.log p := by ring
      _ ≤ ((n !).factorization p + 1) * Real.log p := by gcongr; linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  simp only [add_mul, one_mul, Finset.sum_add_distrib] at hsum
  rw [← log_factorial_eq_sum_primesLE, ← Chebyshev.theta_eq_sum_primesLE_log] at hsum
  have hfac : Real.log (n ! : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
  have htheta := Chebyshev.theta_le_log4_mul_x hn'.le
  have : (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ n * (Real.log n + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hn'

/-- `log p/(p(p − 1)) ≤ 4/p^{3/2}` for `p ≥ 2`, from `log p ≤ 2√p`. -/
theorem log_div_mul_sub_one_le {p : ℕ} (hp : 2 ≤ p) :
    Real.log p / (p * (p - 1)) ≤ 4 / (p : ℝ) ^ (3 / 2 : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (p : ℝ) / 2 ≤ p - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hlog : Real.log p ≤ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div hp0.le (by norm_num : (0 : ℝ) < 1 / 2)
    linarith [show (p : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (p : ℝ) ^ (1 / 2 : ℝ) by ring]
  have hsplit : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) * p := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hp0, Real.rpow_one]
  have hsq : 0 < (p : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hp0 _
  rw [hsplit, div_le_div_iff₀ (by nlinarith) (by positivity)]
  have hss : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ) = p := by
    rw [← Real.rpow_add hp0]; norm_num
  have h1 : Real.log p * ((p : ℝ) ^ (1 / 2 : ℝ) * p) ≤
      2 * (p : ℝ) ^ (1 / 2 : ℝ) * ((p : ℝ) ^ (1 / 2 : ℝ) * p) :=
    mul_le_mul_of_nonneg_right hlog (by positivity)
  have h2 : 2 * (p : ℝ) ^ (1 / 2 : ℝ) * ((p : ℝ) ^ (1 / 2 : ℝ) * p) = 2 * p * p := by
    rw [show 2 * (p : ℝ) ^ (1 / 2 : ℝ) * ((p : ℝ) ^ (1 / 2 : ℝ) * p) =
      2 * ((p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 2 : ℝ)) * p by ring, hss]
  nlinarith

/-- **The prime harmonic sums**: `∑_{p ≤ n} log p/p = log n + O(1)`, the lower bound from
`v_p(n!) ≤ n/(p − 1)`, `log n! ≥ n log n − n` and `∑_p log p/(p(p − 1)) < ∞`, the upper from
`sum_primesLE_log_div_le`. -/
theorem exists_abs_sum_primesLE_log_div_sub_log_le :
    ∃ C, ∀ n : ℕ, 0 < n → |∑ p ∈ Nat.primesLE n, Real.log p / p - Real.log n| ≤ C := by
  have hsum : Summable fun k : ℕ => 4 / (k : ℝ) ^ (3 / 2 : ℝ) := by
    simpa [div_eq_mul_inv] using
      (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 4
  set K := ∑' k : ℕ, 4 / (k : ℝ) ^ (3 / 2 : ℝ)
  refine ⟨max (Real.log 4) (1 + K), fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_le]
  refine ⟨?_, by linarith [sum_primesLE_log_div_le hn, le_max_left (Real.log 4) (1 + K)]⟩
  -- the lower bound
  have hfac : (n : ℝ) * Real.log n - n ≤ Real.log (n ! : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (n : ℝ) hn'.le n
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [div_le_iff₀ hf] at h
    have := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at this
    linarith
  have hterm : ∀ p ∈ Nat.primesLE n, ((n !).factorization p : ℝ) * Real.log p ≤
      n * (Real.log p / p) + n * (Real.log p / (p * (p - 1))) := fun p hp => by
    have hpp := Nat.prime_of_mem_primesLE hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hp1 : (0 : ℝ) < p - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      linarith
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hv := Nat.factorization_factorial_le_div_pred hpp n
    have hv' : ((n !).factorization p : ℝ) ≤ n / (p - 1) := by
      calc ((n !).factorization p : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by exact_mod_cast hv
        _ ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
        _ = n / (p - 1) := by rw [Nat.cast_sub hpp.one_le, Nat.cast_one]
    calc ((n !).factorization p : ℝ) * Real.log p ≤ n / (p - 1) * Real.log p := by gcongr
      _ = n * (Real.log p / p) + n * (Real.log p / (p * (p - 1))) := by field_simp; ring
  have hsum2 := Finset.sum_le_sum hterm
  rw [← log_factorial_eq_sum_primesLE, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum2
  have hK : ∑ p ∈ Nat.primesLE n, Real.log p / (p * (p - 1)) ≤ K := by
    calc ∑ p ∈ Nat.primesLE n, Real.log p / (p * (p - 1))
        ≤ ∑ p ∈ Nat.primesLE n, 4 / (p : ℝ) ^ (3 / 2 : ℝ) :=
          Finset.sum_le_sum fun p hp => log_div_mul_sub_one_le (Nat.prime_of_mem_primesLE hp).two_le
      _ ≤ K := hsum.sum_le_tsum _ fun k _ => by positivity
  have : (n : ℝ) * (Real.log n - (1 + K)) ≤ n * ∑ p ∈ Nat.primesLE n, Real.log p / p := by
    nlinarith
  have := le_of_mul_le_mul_left this hn'
  linarith [le_max_right (Real.log 4) (1 + K)]

/-- `∑_{p ≤ n} log p/p ~ log n`. -/
theorem tendsto_sum_primesLE_log_div_div_log :
    Tendsto (fun n : ℕ => (∑ p ∈ Nat.primesLE n, Real.log p / p) / Real.log n) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := exists_abs_sum_primesLE_log_div_sub_log_le
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => (∑ p ∈ Nat.primesLE n, Real.log p / p - Real.log n) /
      Real.log n) atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => C / Real.log n) atTop (𝓝 0) := hlog.const_div_atTop C
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 1, hlog.eventually_gt_atTop 0] with n hn hl
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (hC n hn) hl.le
  have := h0.const_add 1
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0] with n hl
  field_simp
  ring

open Finset in
/-- A sum over the primes up to `n + 1`, from the one up to `n`. -/
theorem sum_primesLE_succ (g : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ Nat.primesLE (n + 1), g p =
      ∑ p ∈ Nat.primesLE n, g p + if (n + 1).Prime then g (n + 1) else 0 := by
  rw [Nat.primesLE_eq_filter_range, Nat.primesLE_eq_filter_range, Finset.sum_filter,
    Finset.sum_filter, Finset.sum_range_succ]

open Finset in
/-- **Summation by parts for the prime reciprocals**: with `A(m) = ∑_{p ≤ m} log p/p`,
`∑_{p ≤ n} 1/p = A(n)/log n + ∑_{2 ≤ k < n} A(k) (1/log k − 1/log(k + 1))`, `n ≥ 2`. -/
theorem sum_primesLE_one_div_eq {n : ℕ} (hn : 2 ≤ n) :
    ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p =
      (∑ p ∈ Nat.primesLE n, Real.log p / p) / Real.log n +
        ∑ k ∈ Finset.Ico 2 n, (∑ p ∈ Nat.primesLE k, Real.log p / p) *
          (1 / Real.log k - 1 / Real.log (k + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : Nat.primesLE 2 = {2} := by decide
    have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp only [h2, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
    push_cast
    field_simp
  | succ n hn ih =>
    have hl : Real.log (n + 1 : ℕ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
    have hl' : Real.log (n : ℕ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    rw [sum_primesLE_succ, sum_primesLE_succ, ih, Finset.sum_Ico_succ_top hn]
    push_cast at hl ⊢
    split_ifs with hp
    · field_simp
      ring
    · field_simp
      ring

open Finset in
/-- A telescoping sum over `[a, n)`. -/
theorem sum_Ico_sub_eq_sub (f : ℕ → ℝ) {a n : ℕ} (h : a ≤ n) :
    ∑ k ∈ Finset.Ico a n, (f (k + 1) - f k) = f n - f a := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih]; ring

/-- The step of `log log` against `1 − log k/log(k + 1)`: `0 ≤ log log(k + 1) − log log k −
(1 − log k/log(k + 1)) ≤ 1/(k log 2)²`, `k ≥ 2`. -/
theorem log_log_succ_sub_bound {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ Real.log (Real.log (k + 1)) - Real.log (Real.log k) -
        (1 - Real.log k / Real.log (k + 1)) ∧
      Real.log (Real.log (k + 1)) - Real.log (Real.log k) -
        (1 - Real.log k / Real.log (k + 1)) ≤ 1 / ((k : ℝ) ^ 2 * Real.log 2 ^ 2) := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy2 : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hk2
  have hy : 0 < Real.log k := hl2.trans_le hy2
  have hxy : Real.log k < Real.log (k + 1) := Real.log_lt_log hk0 (by linarith)
  have hx : 0 < Real.log (k + 1) := hy.trans hxy
  set x := Real.log (k + 1) with hxdef
  set y := Real.log k with hydef
  have hlog : Real.log x - Real.log y = Real.log (x / y) := (Real.log_div hx.ne' hy.ne').symm
  have hxy' : x - y ≤ 1 / k := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < ((k : ℝ) + 1) / k)
    rw [Real.log_div (by positivity) hk0.ne'] at h
    have : ((k : ℝ) + 1) / k - 1 = 1 / k := by field_simp; ring
    linarith
  rw [hlog]
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < x / y)
    rw [inv_div] at h
    linarith
  · have h := Real.log_le_sub_one_of_pos (by positivity : 0 < x / y)
    have hq : x / y - 1 - (1 - y / x) = (x - y) ^ 2 / (x * y) := by field_simp
    have h1 : (x - y) ^ 2 / (x * y) ≤ (x - y) ^ 2 / (Real.log 2) ^ 2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      nlinarith
    have h2 : (x - y) ^ 2 ≤ (1 / k) ^ 2 := pow_le_pow_left₀ (by linarith) hxy' 2
    have h3 : (x - y) ^ 2 / (Real.log 2) ^ 2 ≤ (1 / k) ^ 2 / (Real.log 2) ^ 2 :=
      div_le_div_of_nonneg_right h2 (by positivity)
    have h4 : (1 / (k : ℝ)) ^ 2 / (Real.log 2) ^ 2 = 1 / ((k : ℝ) ^ 2 * Real.log 2 ^ 2) := by
      field_simp
    linarith

open Finset in
/-- **The sum of the prime reciprocals**: `∑_{p ≤ n} 1/p = log log n + O(1)`, by summation by parts
from `∑_{p ≤ n} log p/p = log n + O(1)`. -/
theorem exists_abs_sum_primesLE_one_div_sub_log_log_le :
    ∃ C, ∀ n : ℕ, 2 ≤ n →
      |∑ p ∈ Nat.primesLE n, (1 : ℝ) / p - Real.log (Real.log n)| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_sum_primesLE_log_div_sub_log_le
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 1 one_pos)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + 2 * C / Real.log 2 + 2 / Real.log 2 ^ 2 + |Real.log (Real.log 2)|, fun n hn => ?_⟩
  set A : ℕ → ℝ := fun m => ∑ p ∈ Nat.primesLE m, Real.log p / p with hA
  set d : ℕ → ℝ := fun k => 1 / Real.log k - 1 / Real.log (k + 1) with hd
  have hlog : ∀ k : ℕ, 2 ≤ k → Real.log 2 ≤ Real.log k := fun k hk =>
    Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have hd0 : ∀ k ∈ Finset.Ico 2 n, 0 ≤ d k := fun k hk => by
    have hk := (Finset.mem_Ico.1 hk).1
    have h1 := hl2.trans_le (hlog k hk)
    have h2 : Real.log k ≤ Real.log (k + 1) := Real.log_le_log (by positivity) (by linarith)
    simp only [hd, sub_nonneg]
    exact one_div_le_one_div_of_le h1 h2
  -- the telescoping sums
  have hdsum : ∑ k ∈ Finset.Ico 2 n, d k = 1 / Real.log 2 - 1 / Real.log n := by
    have := sum_Ico_sub_eq_sub (fun k => -(1 / Real.log k)) hn
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at this
    rw [show 1 / Real.log 2 - 1 / Real.log n = -(1 / Real.log n) - -(1 / Real.log 2) by ring,
      ← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hd]
    ring
  have hlsum : ∑ k ∈ Finset.Ico 2 n, (Real.log (Real.log (k + 1)) - Real.log (Real.log k)) =
      Real.log (Real.log n) - Real.log (Real.log 2) := by
    have := sum_Ico_sub_eq_sub (fun k => Real.log (Real.log k)) hn
    simpa using this
  -- the main term
  have hM : |∑ k ∈ Finset.Ico 2 n, Real.log k * d k - (Real.log (Real.log n) -
      Real.log (Real.log 2))| ≤ 2 / Real.log 2 ^ 2 := by
    rw [← hlsum, ← Finset.sum_sub_distrib, ← abs_neg, ← Finset.sum_neg_distrib]
    have hterm : ∀ k ∈ Finset.Ico 2 n, -(Real.log k * d k - (Real.log (Real.log (k + 1)) -
        Real.log (Real.log k))) = Real.log (Real.log (k + 1)) - Real.log (Real.log k) -
          (1 - Real.log k / Real.log (k + 1)) := fun k hk => by
      have := hl2.trans_le (hlog k (Finset.mem_Ico.1 hk).1)
      have h1 : Real.log k * d k = 1 - Real.log k / Real.log (k + 1) := by
        simp only [hd]
        field_simp
      rw [h1]
      ring
    rw [Finset.sum_congr rfl hterm, abs_of_nonneg (Finset.sum_nonneg fun k hk =>
      (log_log_succ_sub_bound (Finset.mem_Ico.1 hk).1).1)]
    calc _ ≤ ∑ k ∈ Finset.Ico 2 n, 1 / ((k : ℝ) ^ 2 * Real.log 2 ^ 2) :=
          Finset.sum_le_sum fun k hk => (log_log_succ_sub_bound (Finset.mem_Ico.1 hk).1).2
      _ = (∑ k ∈ Finset.Ico 2 n, 1 / (k : ℝ) ^ 2) / Real.log 2 ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [div_div]
      _ ≤ 2 / Real.log 2 ^ 2 := by
          gcongr
          calc ∑ k ∈ Finset.Ico 2 n, 1 / (k : ℝ) ^ 2 ≤ ∑ k ∈ Finset.range (n + 1), 1 / (k : ℝ) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun k hk => Finset.mem_range.2 (by have := (Finset.mem_Ico.1 hk).2; omega))
                  fun _ _ _ => by positivity
            _ = ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2 := by
                rw [Finset.sum_range_succ']
                simp
            _ ≤ 2 := sum_range_one_div_succ_sq_le_two n
  -- the remainders
  have hR : |∑ k ∈ Finset.Ico 2 n, (A k - Real.log k) * d k| ≤ C / Real.log 2 := by
    calc _ ≤ ∑ k ∈ Finset.Ico 2 n, |(A k - Real.log k) * d k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico 2 n, C * d k := Finset.sum_le_sum fun k hk => by
          rw [abs_mul, abs_of_nonneg (hd0 k hk)]
          exact mul_le_mul_of_nonneg_right (hC k (by have := (Finset.mem_Ico.1 hk).1; omega))
            (hd0 k hk)
      _ = C * (1 / Real.log 2 - 1 / Real.log n) := by rw [← Finset.mul_sum, hdsum]
      _ ≤ C / Real.log 2 := by
          have : 0 ≤ 1 / Real.log n := by
            have := hl2.trans_le (hlog n hn); positivity
          rw [div_eq_mul_one_div C]
          nlinarith
  have hAn : |A n / Real.log n| ≤ 1 + C / Real.log 2 := by
    have hln := hl2.trans_le (hlog n hn)
    have h := hC n (by omega)
    rw [abs_div, abs_of_pos hln, div_le_iff₀ hln]
    have : |A n| ≤ Real.log n + C := by
      have := abs_sub_abs_le_abs_sub (A n) (Real.log n)
      rw [abs_of_pos hln] at this
      linarith
    have : C ≤ C / Real.log 2 * Real.log n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left (hlog n hn) hC0
    nlinarith
  have hsplit : ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p - Real.log (Real.log n) =
      A n / Real.log n + (∑ k ∈ Finset.Ico 2 n, Real.log k * d k - (Real.log (Real.log n) -
        Real.log (Real.log 2))) + ∑ k ∈ Finset.Ico 2 n, (A k - Real.log k) * d k -
          Real.log (Real.log 2) := by
    rw [sum_primesLE_one_div_eq hn]
    have : ∑ k ∈ Finset.Ico 2 n, A k * d k = ∑ k ∈ Finset.Ico 2 n, Real.log k * d k +
        ∑ k ∈ Finset.Ico 2 n, (A k - Real.log k) * d k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [hA, hd] at this ⊢
    rw [this]
    ring
  rw [hsplit]
  calc _ ≤ |A n / Real.log n + (∑ k ∈ Finset.Ico 2 n, Real.log k * d k -
        (Real.log (Real.log n) - Real.log (Real.log 2))) +
          ∑ k ∈ Finset.Ico 2 n, (A k - Real.log k) * d k| + |Real.log (Real.log 2)| := abs_sub _ _
    _ ≤ |A n / Real.log n| + |∑ k ∈ Finset.Ico 2 n, Real.log k * d k -
        (Real.log (Real.log n) - Real.log (Real.log 2))| +
          |∑ k ∈ Finset.Ico 2 n, (A k - Real.log k) * d k| + |Real.log (Real.log 2)| := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _) |>.trans_eq
          (by ring)
    _ ≤ _ := by
        have : 2 * C / Real.log 2 = C / Real.log 2 + C / Real.log 2 := by ring
        linarith

/-- **`∑_{p ≤ n} 1/p ~ log log n`**. -/
theorem tendsto_sum_primesLE_one_div_div_log_log :
    Tendsto (fun n : ℕ => (∑ p ∈ Nat.primesLE n, (1 : ℝ) / p) / Real.log (Real.log n)) atTop
      (𝓝 1) := by
  obtain ⟨C, hC⟩ := exists_abs_sum_primesLE_one_div_sub_log_log_le
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h0 : Tendsto (fun n : ℕ => (∑ p ∈ Nat.primesLE n, (1 : ℝ) / p -
      Real.log (Real.log n)) / Real.log (Real.log n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop hll)
    filter_upwards [eventually_ge_atTop 2, hll.eventually_gt_atTop 0] with n hn hpos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (hC n hn) hpos.le
  have := h0.const_add 1
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [hll.eventually_gt_atTop 0] with n hpos
  field_simp
  ring

/-- `0 ≤ −log(1 − x) − x ≤ x²/(1 − x)` for `x < 1`. -/
theorem neg_log_one_sub_sub_bound {x : ℝ} (hx1 : x < 1) :
    0 ≤ -Real.log (1 - x) - x ∧ -Real.log (1 - x) - x ≤ x ^ 2 / (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  constructor
  · have := Real.log_le_sub_one_of_pos hpos
    linarith
  · have h := Real.one_sub_inv_le_log_of_pos hpos
    have : x ^ 2 / (1 - x) = x / (1 - x) - x := by field_simp; ring
    rw [this]
    have : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by field_simp; ring
    linarith

open Finset in
/-- **The product over the primes**: `∏_{p ≤ n} (1 − 1/p)` lies between `c/log n` and `C/log n`,
`0 < c ≤ C`, `n ≥ 2`, as `−log(1 − 1/p) = 1/p + O(1/p²)` and `∑_{p ≤ n} 1/p = log log n + O(1)`. -/
theorem exists_prod_primesLE_one_sub_inv_mem_Icc :
    ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      c / Real.log n ≤ ∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ)) ∧
        ∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ)) ≤ C / Real.log n := by
  obtain ⟨C, hC⟩ := exists_abs_sum_primesLE_one_div_sub_log_log_le
  refine ⟨Real.exp (-(C + 4)), Real.exp (C + 4), Real.exp_pos _, fun n hn => ?_⟩
  have hp1 : ∀ p ∈ Nat.primesLE n, (0 : ℝ) < 1 - 1 / p ∧ 1 / (p : ℝ) < 1 := fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    constructor <;> linarith
  -- the logarithm of the product
  have hlogprod : Real.log (∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ))) =
      ∑ p ∈ Nat.primesLE n, Real.log (1 - 1 / (p : ℝ)) :=
    Real.log_prod fun p hp => (hp1 p hp).1.ne'
  -- its distance from `−∑ 1/p`
  have hsq : ∑ p ∈ Nat.primesLE n, (1 / (p : ℝ)) ^ 2 / (1 - 1 / p) ≤ 4 := by
    calc _ ≤ ∑ p ∈ Nat.primesLE n, 2 * (1 / (p : ℝ) ^ 2) := Finset.sum_le_sum fun p hp => by
          have h2 : (2 : ℝ) ≤ p := by exact_mod_cast Nat.two_le_of_mem_primesLE hp
          have hp0 : (0 : ℝ) < p := by linarith
          rw [div_le_iff₀ (hp1 p hp).1]
          have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
          have : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
          rw [div_pow, one_pow]
          nlinarith
      _ ≤ ∑ k ∈ Finset.range (n + 1), 2 * (1 / (k : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
            rw [Nat.primesLE_eq_filter_range] at hp
            exact (Finset.mem_filter.1 hp).1) fun _ _ _ => by positivity
      _ = 2 * ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_range_succ']
          simp
      _ ≤ 4 := by linarith [sum_range_one_div_succ_sq_le_two n]
  have hdist : |Real.log (∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ))) +
      ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p| ≤ 4 := by
    rw [hlogprod, ← Finset.sum_add_distrib, abs_le]
    have hb := fun p hp => neg_log_one_sub_sub_bound (hp1 p hp).2
    constructor
    · have := Finset.sum_le_sum fun p hp => (hb p hp).2
      have h' : ∀ p ∈ Nat.primesLE n, -(Real.log (1 - 1 / (p : ℝ)) + 1 / p) =
          -Real.log (1 - 1 / (p : ℝ)) - 1 / p := fun _ _ => by ring
      have := Finset.sum_congr rfl h'
      rw [Finset.sum_neg_distrib] at this
      linarith
    · have := Finset.sum_nonneg fun p hp => (hb p hp).1
      have h' : ∀ p ∈ Nat.primesLE n, -Real.log (1 - 1 / (p : ℝ)) - 1 / p =
          -(Real.log (1 - 1 / (p : ℝ)) + 1 / p) := fun _ _ => by ring
      rw [Finset.sum_congr rfl h', Finset.sum_neg_distrib] at this
      linarith
  have h := hC n hn
  have hprod : 0 < ∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ)) :=
    Finset.prod_pos fun p hp => (hp1 p hp).1
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog : |Real.log (∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ))) + Real.log (Real.log n)| ≤
      C + 4 := by
    have := abs_add_le (Real.log (∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ))) +
      ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p) (-(∑ p ∈ Nat.primesLE n, (1 : ℝ) / p -
        Real.log (Real.log n)))
    rw [abs_neg] at this
    calc _ = |Real.log (∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ))) +
          ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p + -(∑ p ∈ Nat.primesLE n, (1 : ℝ) / p -
            Real.log (Real.log n))| := by ring_nf
      _ ≤ _ := by linarith
  rw [abs_le, ← Real.log_mul hprod.ne' hln.ne'] at hlog
  have heq : ∀ y : ℝ, 0 < y → Real.log y ≤ C + 4 → -(C + 4) ≤ Real.log y →
      Real.exp (-(C + 4)) ≤ y ∧ y ≤ Real.exp (C + 4) := fun y hy h1 h2 =>
    ⟨(Real.le_log_iff_exp_le hy).1 h2, (Real.log_le_iff_le_exp hy).1 h1⟩
  obtain ⟨h1, h2⟩ := heq _ (mul_pos hprod hln) hlog.2 hlog.1
  constructor
  · rw [div_le_iff₀ hln]; exact h1
  · rw [le_div_iff₀ hln]; exact h2

open Finset in
/-- The prime factors of `k ∈ [1, n]` are the primes `p ≤ n` dividing it. -/
theorem primeFactors_eq_filter_primesLE {n k : ℕ} (hk : k ∈ Finset.Ioc 0 n) :
    k.primeFactors = (Nat.primesLE n).filter (· ∣ k) := by
  obtain ⟨hk0, hkn⟩ := Finset.mem_Ioc.1 hk
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hpk, -⟩
    exact ⟨⟨(Nat.le_of_dvd hk0 hpk).trans hkn, hp⟩, hpk⟩
  · rintro ⟨⟨-, hp⟩, hpk⟩
    exact ⟨hp, hpk, hk0.ne'⟩

open Finset in
/-- **The number of prime factors, summed**: `∑_{k ≤ n} ω(k) = ∑_{p ≤ n} ⌊n/p⌋`, `ω(k)` the number
of distinct prime factors of `k`, each prime `p` dividing `⌊n/p⌋` of the `k ∈ [1, n]`. -/
theorem sum_card_primeFactors_eq (n : ℕ) :
    ∑ k ∈ Finset.Ioc 0 n, #k.primeFactors = ∑ p ∈ Nat.primesLE n, n / p := by
  rw [Finset.sum_congr rfl fun k hk => by rw [primeFactors_eq_filter_primesLE hk]]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Nat.Ioc_filter_dvd_card_eq_div, Finset.card_filter]

open Finset in
/-- `n L − n ≤ ∑_{k ≤ n} ω(k) ≤ n L`, `L = ∑_{p ≤ n} 1/p`, from `n/p − 1 < ⌊n/p⌋ ≤ n/p` and
`π(n) ≤ n`. -/
theorem sum_card_primeFactors_mem_Icc (n : ℕ) :
    n * ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p - n ≤ ∑ k ∈ Finset.Ioc 0 n, (#k.primeFactors : ℝ) ∧
      ∑ k ∈ Finset.Ioc 0 n, (#k.primeFactors : ℝ) ≤ n * ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p := by
  have hsum : (∑ k ∈ Finset.Ioc 0 n, (#k.primeFactors : ℝ)) =
      ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) := by
    exact_mod_cast sum_card_primeFactors_eq n
  rw [hsum]
  constructor
  · have hcard : (#(Nat.primesLE n) : ℝ) ≤ n := by
      have := Finset.card_le_card (show Nat.primesLE n ⊆ Finset.Ioc 0 n from fun p hp =>
        Finset.mem_Ioc.2 ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩)
      rw [Nat.card_Ioc, Nat.sub_zero] at this
      exact_mod_cast this
    have : n * ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p - #(Nat.primesLE n) ≤
        ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) := by
      rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
      have h := Nat.lt_div_mul_add (a := n) (Nat.prime_of_mem_primesLE hp).pos
      have h' : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
      rw [mul_one_div, Nat.cast_one, sub_le_iff_le_add, div_le_iff₀ hp0]
      nlinarith
    linarith
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [mul_one_div]
    exact Nat.cast_div_le

open Finset in
/-- **A random integer has `log log n + O(1)` prime factors on average**:
`(1/n) ∑_{k ≤ n} ω(k) = log log n + O(1)`, from `∑_{k ≤ n} ω(k) = ∑_{p ≤ n} ⌊n/p⌋` and
`∑_{p ≤ n} 1/p = log log n + O(1)`. -/
theorem exists_abs_sum_card_primeFactors_div_sub_log_log_le :
    ∃ C, ∀ n : ℕ, 2 ≤ n →
      |(∑ k ∈ Finset.Ioc 0 n, (#k.primeFactors : ℝ)) / n - Real.log (Real.log n)| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_sum_primesLE_one_div_sub_log_log_le
  refine ⟨C + 1, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by positivity
  obtain ⟨hlow, hup⟩ := sum_card_primeFactors_mem_Icc n
  have h := hC n hn
  rw [abs_le] at h ⊢
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hn0]
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hn0]
    nlinarith

open Finset in
/-- **`(1/n) ∑_{k ≤ n} ω(k) ~ log log n`**. -/
theorem tendsto_sum_card_primeFactors_div_div_log_log :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Ioc 0 n, (#k.primeFactors : ℝ)) / n /
      Real.log (Real.log n)) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := exists_abs_sum_card_primeFactors_div_sub_log_log_le
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h0 : Tendsto (fun n : ℕ => ((∑ k ∈ Finset.Ioc 0 n, (#k.primeFactors : ℝ)) / n -
      Real.log (Real.log n)) / Real.log (Real.log n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop hll)
    filter_upwards [eventually_ge_atTop 2, hll.eventually_gt_atTop 0] with n hn hpos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (hC n hn) hpos.le
  have := h0.const_add 1
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [hll.eventually_gt_atTop 0] with n hpos
  field_simp
  ring

open Finset in
/-- **The second moment of the number of prime factors**: `∑_{k ≤ n} ω(k)² ≤ n L + n L²`,
`L = ∑_{p ≤ n} 1/p`, two distinct primes dividing `k` exactly when their product does. -/
theorem sum_card_primeFactors_sq_le (n : ℕ) :
    ∑ k ∈ Finset.Ioc 0 n, (#k.primeFactors : ℝ) ^ 2 ≤
      n * ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p + n * (∑ p ∈ Nat.primesLE n, (1 : ℝ) / p) ^ 2 := by
  set P := Nat.primesLE n
  have hsq : ∀ k ∈ Finset.Ioc 0 n, (#k.primeFactors : ℝ) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, if p ∣ k ∧ q ∣ k then (1 : ℝ) else 0 := fun k hk => by
    rw [primeFactors_eq_filter_primesLE hk, Finset.card_filter, Nat.cast_sum, sq,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hp : p ∣ k <;> by_cases hq : q ∣ k <;> simp [hp, hq]
  rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.Ioc 0 n) (t := P)]
  -- each pair `(p, q)` contributes at most `n/p` if `p = q` and `n/(pq)` otherwise
  have hpair : ∀ p ∈ P, ∀ q ∈ P, ∑ k ∈ Finset.Ioc 0 n, (if p ∣ k ∧ q ∣ k then (1 : ℝ) else 0) ≤
      (if p = q then (n : ℝ) / p else 0) + n * ((1 : ℝ) / p * (1 / q)) := fun p hp q hq => by
    have hpp := Nat.prime_of_mem_primesLE hp
    have hqp := Nat.prime_of_mem_primesLE hq
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hpq : p = q
    · subst hpq
      simp only [and_self, ite_true]
      rw [Nat.Ioc_filter_dvd_card_eq_div]
      have : (0 : ℝ) ≤ n * (1 / p * (1 / p)) := by positivity
      have := (Nat.cast_div_le (m := n) (n := p) : ((n / p : ℕ) : ℝ) ≤ n / p)
      linarith
    · simp only [hpq, ite_false, zero_add]
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqp).2 hpq
      have hfilt : (Finset.Ioc 0 n).filter (fun k => p ∣ k ∧ q ∣ k) =
          (Finset.Ioc 0 n).filter (fun k => p * q ∣ k) :=
        Finset.filter_congr fun k _ => ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2,
          fun h => ⟨(Nat.dvd_mul_right p q).trans h, (Nat.dvd_mul_left q p).trans h⟩⟩
      rw [hfilt, Nat.Ioc_filter_dvd_card_eq_div]
      have := (Nat.cast_div_le (m := n) (n := p * q) : ((n / (p * q) : ℕ) : ℝ) ≤ n / (p * q : ℕ))
      calc _ ≤ (n : ℝ) / (p * q : ℕ) := this
        _ = _ := by push_cast; field_simp
  calc _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((if p = q then (n : ℝ) / p else 0) + n * ((1 : ℝ) / p * (1 / q))) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair p hp q hq
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum, sq,
          Finset.sum_mul_sum]
        have h1 : (∑ x ∈ P, if x ∈ P then (n : ℝ) / x else 0) = n * ∑ i ∈ P, (1 : ℝ) / i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p hp => by
            simp only [hp, ite_true]
            ring
        rw [h1]

open Finset in
/-- **The variance of the number of prime factors**: `∑_{k ≤ n} (ω(k) − L)² ≤ 3 n L`,
`L = ∑_{p ≤ n} 1/p`. -/
theorem sum_sq_card_primeFactors_sub_le (n : ℕ) :
    ∑ k ∈ Finset.Ioc 0 n, ((#k.primeFactors : ℝ) - ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p) ^ 2 ≤
      3 * n * ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p := by
  set L := ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun p _ => by positivity
  have hQ := sum_card_primeFactors_sq_le n
  obtain ⟨hlow, -⟩ := sum_card_primeFactors_mem_Icc n
  have hexp : ∑ k ∈ Finset.Ioc 0 n, ((#k.primeFactors : ℝ) - L) ^ 2 =
      ∑ k ∈ Finset.Ioc 0 n, (#k.primeFactors : ℝ) ^ 2 -
        2 * L * ∑ k ∈ Finset.Ioc 0 n, (#k.primeFactors : ℝ) + n * L ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hexp]
  nlinarith

open Finset in
/-- **The normal number of prime factors**: for `ε > 0` the proportion of `k ≤ n` with
`|ω(k) − L| ≥ ε L`, `L = ∑_{p ≤ n} 1/p`, tends to `0`, being at most `3/(ε² L)` by Chebyshev's
inequality; so (`tendsto_card_abs_card_primeFactors_sub_log_log_ge_div`) almost all `k ≤ n` have
`(1 ± ε) log log n` prime factors. -/
theorem card_abs_card_primeFactors_sub_ge_le {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hL : 0 < ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p) :
    (#{k ∈ Finset.Ioc 0 n | ε * ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p ≤
      |(#k.primeFactors : ℝ) - ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p|} : ℝ) ≤
        3 * n / (ε ^ 2 * ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p) := by
  set L := ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p with hLdef
  rw [le_div_iff₀ (by positivity)]
  have hV := sum_sq_card_primeFactors_sub_le n
  rw [← hLdef] at hV
  have hcheb : (#{k ∈ Finset.Ioc 0 n | ε * L ≤ |(#k.primeFactors : ℝ) - L|} : ℝ) * (ε * L) ^ 2 ≤
      ∑ k ∈ Finset.Ioc 0 n, ((#k.primeFactors : ℝ) - L) ^ 2 := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with h
    · rw [Nat.cast_one, one_mul, ← sq_abs ((#k.primeFactors : ℝ) - L)]
      exact pow_le_pow_left₀ (by positivity) h 2
    · rw [Nat.cast_zero, zero_mul]
      positivity
  have : (#{k ∈ Finset.Ioc 0 n | ε * L ≤ |(#k.primeFactors : ℝ) - L|} : ℝ) * (ε ^ 2 * L) * L ≤
      3 * n * L := by
    calc _ = (#{k ∈ Finset.Ioc 0 n | ε * L ≤ |(#k.primeFactors : ℝ) - L|} : ℝ) * (ε * L) ^ 2 := by
          ring
      _ ≤ _ := hcheb.trans hV
  nlinarith

open Finset in
/-- **Almost all integers have `(1 ± ε) log log n` prime factors**: the proportion of `k ≤ n` with
`|ω(k) − log log n| ≥ ε log log n` tends to `0`, `ε > 0`. -/
theorem tendsto_card_abs_card_primeFactors_sub_log_log_ge_div {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (#{k ∈ Finset.Ioc 0 n | ε * Real.log (Real.log n) ≤
      |(#k.primeFactors : ℝ) - Real.log (Real.log n)|} : ℝ) / n) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_abs_sum_primesLE_one_div_sub_log_log_le
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 2 le_rfl)
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  set L : ℕ → ℝ := fun n => ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p with hLdef
  have hLt : Tendsto L atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right _ (-C) hll)
    filter_upwards [eventually_ge_atTop 2] with n hn
    have := (abs_le.1 (hC n hn)).1
    simp only [hLdef]
    linarith
  have hlim : Tendsto (fun n => 3 / ((ε / 2) ^ 2 * L n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hLt.const_mul_atTop (by positivity))
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  -- eventually `ε log log n − C ≥ (ε/2) L(n)`
  have hev : ∀ᶠ n : ℕ in atTop, 2 * C + ε * C ≤ ε * Real.log (Real.log n) :=
    (hll.const_mul_atTop hε).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 2, hev, hLt.eventually_gt_atTop 0] with n hn hn' hLpos
  have hn0 : (0 : ℝ) < n := by positivity
  have hCn := abs_le.1 (hC n hn)
  have hsub : (Finset.Ioc 0 n).filter (fun k => ε * Real.log (Real.log n) ≤
      |(#k.primeFactors : ℝ) - Real.log (Real.log n)|) ⊆
        (Finset.Ioc 0 n).filter (fun k => ε / 2 * L n ≤ |(#k.primeFactors : ℝ) - L n|) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have h1 := abs_sub_abs_le_abs_sub ((#k.primeFactors : ℝ) - Real.log (Real.log n))
      ((L n) - Real.log (Real.log n))
    have h2 : |L n - Real.log (Real.log n)| ≤ C := hC n hn
    have h3 : (#k.primeFactors : ℝ) - Real.log (Real.log n) - (L n - Real.log (Real.log n)) =
      (#k.primeFactors : ℝ) - L n := by ring
    rw [h3] at h1
    have h4 : L n ≤ Real.log (Real.log n) + C := by simp only [hLdef]; linarith
    nlinarith
  have := card_abs_card_primeFactors_sub_ge_le (n := n) (half_pos hε) hLpos
  rw [div_le_iff₀ hn0]
  calc _ ≤ (#((Finset.Ioc 0 n).filter (fun k => ε / 2 * L n ≤
        |(#k.primeFactors : ℝ) - L n|)) : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ 3 * n / ((ε / 2) ^ 2 * L n) := this
    _ = _ := by ring

open scoped ArithmeticFunction.Omega in
open Finset ArithmeticFunction in
/-- `∑_{k ≤ n} Ω(k) = Ω(n!)`, `Ω` counting prime factors with multiplicity. -/
theorem sum_cardFactors_eq_cardFactors_factorial (n : ℕ) :
    ∑ k ∈ Finset.Ioc 0 n, Ω k = Ω n ! := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ,
      cardFactors_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n), add_comm]

open scoped ArithmeticFunction.Omega in
open Finset ArithmeticFunction in
/-- `Ω(n!) = ∑_{p ≤ n} v_p(n!)`. -/
theorem cardFactors_factorial_eq_sum (n : ℕ) :
    Ω n ! = ∑ p ∈ Nat.primesLE n, (n !).factorization p := by
  have hsupp : (n !).factorization.support ⊆ Nat.primesLE n := fun p hp => by
    have hp' := Nat.prime_of_mem_primeFactors hp
    rw [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hp'⟩
    by_contra h
    push Not at h
    rw [Finsupp.mem_support_iff, Nat.factorization_factorial_eq_zero_of_lt (by omega)] at hp
    exact hp rfl
  rw [cardFactors_eq_sum_factorization, Finsupp.sum]
  exact Finset.sum_subset hsupp fun p _ hp => Finsupp.notMem_support_iff.1 hp

open scoped ArithmeticFunction.Omega in
open Finset ArithmeticFunction in
/-- The upper bound `∑_{k ≤ n} Ω(k) ≤ n L + 4n`, `L = ∑_{p ≤ n} 1/p`, from
`v_p(n!) ≤ n/(p − 1) ≤ n/p + 2n/p²`. -/
theorem sum_cardFactors_le (n : ℕ) :
    ∑ k ∈ Finset.Ioc 0 n, (Ω k : ℝ) ≤ n * ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p + 4 * n := by
  set L := ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p with hL
  have hsum : (∑ k ∈ Finset.Ioc 0 n, (Ω k : ℝ)) =
      ∑ p ∈ Nat.primesLE n, ((n !).factorization p : ℝ) := by
    rw [← Nat.cast_sum, sum_cardFactors_eq_cardFactors_factorial, cardFactors_factorial_eq_sum,
      Nat.cast_sum]
  rw [hsum]
  have hterm : ∀ p ∈ Nat.primesLE n, ((n !).factorization p : ℝ) ≤
      n * (1 / p) + n * (2 * (1 / (p : ℝ) ^ 2)) := fun p hp => by
    have hpp := Nat.prime_of_mem_primesLE hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hv := Nat.factorization_factorial_le_div_pred hpp n
    have hv' : ((n !).factorization p : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by exact_mod_cast hv
    have hd : ((n / (p - 1) : ℕ) : ℝ) ≤ n / ((p : ℝ) - 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := n) (n := p - 1)
      rwa [Nat.cast_sub hpp.one_lt.le, Nat.cast_one] at this
    have hq : (n : ℝ) / ((p : ℝ) - 1) ≤ n * (1 / p) + n * (2 * (1 / (p : ℝ) ^ 2)) := by
      have hp1 : (0 : ℝ) < p - 1 := by linarith
      rw [div_le_iff₀ hp1]
      have : (n : ℝ) * (1 / p) + n * (2 * (1 / (p : ℝ) ^ 2)) = n * (p + 2) / p ^ 2 := by
        field_simp
      rw [this, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hsq : ∑ p ∈ Nat.primesLE n, 2 * (1 / (p : ℝ) ^ 2) ≤ 4 := by
    calc _ ≤ ∑ k ∈ Finset.range (n + 1), 2 * (1 / (k : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
            rw [Nat.primesLE_eq_filter_range] at hp
            exact (Finset.mem_filter.1 hp).1) fun _ _ _ => by positivity
      _ = 2 * ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_range_succ']
          simp
      _ ≤ 4 := by linarith [sum_range_one_div_succ_sq_le_two n]
  calc _ ≤ ∑ p ∈ Nat.primesLE n, (n * (1 / p) + n * (2 * (1 / (p : ℝ) ^ 2))) :=
        Finset.sum_le_sum hterm
    _ = n * L + n * ∑ p ∈ Nat.primesLE n, 2 * (1 / (p : ℝ) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ n * L + 4 * n := by nlinarith

open scoped ArithmeticFunction.Omega in
open Finset ArithmeticFunction in
/-- **Prime factors with multiplicity**: `(1/n) ∑_{k ≤ n} Ω(k) = log log n + O(1)`, as
`∑_{k ≤ n} Ω(k) = ∑_{p ≤ n} v_p(n!)` with `⌊n/p⌋ ≤ v_p(n!) ≤ n/(p − 1)` and
`∑_p 1/(p(p − 1)) < ∞`; so `Ω` and `ω` have the same mean up to `O(1)`. -/
theorem exists_abs_sum_cardFactors_div_sub_log_log_le :
    ∃ C, ∀ n : ℕ, 2 ≤ n →
      |(∑ k ∈ Finset.Ioc 0 n, (Ω k : ℝ)) / n - Real.log (Real.log n)| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_sum_primesLE_one_div_sub_log_log_le
  refine ⟨C + 4, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by positivity
  set L := ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p with hL
  have hsum : (∑ k ∈ Finset.Ioc 0 n, (Ω k : ℝ)) =
      ∑ p ∈ Nat.primesLE n, ((n !).factorization p : ℝ) := by
    rw [← Nat.cast_sum, sum_cardFactors_eq_cardFactors_factorial, cardFactors_factorial_eq_sum,
      Nat.cast_sum]
  -- the lower bound, through `ω`
  have hlow : n * L - n ≤ ∑ p ∈ Nat.primesLE n, ((n !).factorization p : ℝ) := by
    refine (sum_card_primeFactors_mem_Icc n).1.trans ?_
    have := sum_card_primeFactors_eq n
    have hle : ∑ p ∈ Nat.primesLE n, n / p ≤ ∑ p ∈ Nat.primesLE n, (n !).factorization p :=
      Finset.sum_le_sum fun p hp => by
        have hpp := Nat.prime_of_mem_primesLE hp
        rw [Nat.factorization_factorial hpp (Nat.lt_add_one (Nat.log p n))]
        have h1 : 1 ∈ Finset.Ico 1 (Nat.log p n + 1) := by
          simp only [Finset.mem_Ico, le_refl, true_and]
          exact Nat.succ_le_succ (Nat.log_pos hpp.one_lt (Nat.le_of_mem_primesLE hp))
        have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) h1
        simpa using this
    rw [← this] at hle
    exact_mod_cast hle
  have hup := sum_cardFactors_le n
  rw [hsum] at hup
  have h := hC n hn
  rw [← hL] at h
  rw [abs_le] at h ⊢
  rw [hsum]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hn0]
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hn0]
    nlinarith

open scoped ArithmeticFunction.Omega in
open Finset ArithmeticFunction in
/-- `ω(k) ≤ Ω(k)`. -/
theorem card_primeFactors_le_cardFactors (k : ℕ) : #k.primeFactors ≤ Ω k := by
  rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun p hp =>
    Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization]))

open scoped ArithmeticFunction.Omega in
open Finset ArithmeticFunction in
/-- **Almost all integers have `(1 ± ε) log log n` prime factors counted with multiplicity**: the
proportion of `k ≤ n` with `|Ω(k) − log log n| ≥ ε log log n` tends to `0`, as
`∑_{k ≤ n} (Ω(k) − ω(k)) ≤ 5n`. -/
theorem tendsto_card_abs_cardFactors_sub_log_log_ge_div {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (#{k ∈ Finset.Ioc 0 n | ε * Real.log (Real.log n) ≤
      |(Ω k : ℝ) - Real.log (Real.log n)|} : ℝ) / n) atTop (𝓝 0) := by
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hω := tendsto_card_abs_card_primeFactors_sub_log_log_ge_div (half_pos hε)
  have hlim : Tendsto (fun n : ℕ => 10 / (ε * Real.log (Real.log n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hll.const_mul_atTop hε)
  have hsum := hω.add hlim
  rw [add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hsum
  filter_upwards [eventually_ge_atTop 2, hll.eventually_gt_atTop 0] with n hn hpos
  have hn0 : (0 : ℝ) < n := by positivity
  set ll := Real.log (Real.log n) with hll_def
  -- the excess `Ω − ω` sums to at most `5n`
  have hex : ∑ k ∈ Finset.Ioc 0 n, ((Ω k : ℝ) - #k.primeFactors) ≤ 5 * n := by
    rw [Finset.sum_sub_distrib]
    have := sum_cardFactors_le n
    have := (sum_card_primeFactors_mem_Icc n).1
    linarith
  have hmarkov : (#{k ∈ Finset.Ioc 0 n | ε / 2 * ll ≤ (Ω k : ℝ) - #k.primeFactors} : ℝ) *
      (ε / 2 * ll) ≤ 5 * n := by
    refine le_trans ?_ hex
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h0 : (0 : ℝ) ≤ (Ω k : ℝ) - #k.primeFactors := by
      have := card_primeFactors_le_cardFactors k
      rw [sub_nonneg]; exact_mod_cast this
    split_ifs with h
    · rw [Nat.cast_one, one_mul]; exact h
    · rw [Nat.cast_zero, zero_mul]; exact h0
  have hsub : (Finset.Ioc 0 n).filter (fun k => ε * ll ≤ |(Ω k : ℝ) - ll|) ⊆
      (Finset.Ioc 0 n).filter (fun k => ε / 2 * ll ≤ |(#k.primeFactors : ℝ) - ll|) ∪
        (Finset.Ioc 0 n).filter (fun k => ε / 2 * ll ≤ (Ω k : ℝ) - #k.primeFactors) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hcon
    push Not at hcon
    have h1 := hcon.1 hk.1
    have h2 := hcon.2 hk.1
    have h3 : |(Ω k : ℝ) - ll| ≤ |(#k.primeFactors : ℝ) - ll| +
        |(Ω k : ℝ) - #k.primeFactors| :=
      calc |(Ω k : ℝ) - ll| = |((#k.primeFactors : ℝ) - ll) + ((Ω k : ℝ) - #k.primeFactors)| := by
            ring_nf
        _ ≤ _ := abs_add_le _ _
    have h0 : (0 : ℝ) ≤ (Ω k : ℝ) - #k.primeFactors := by
      have := card_primeFactors_le_cardFactors k
      rw [sub_nonneg]; exact_mod_cast this
    rw [abs_of_nonneg h0] at h3
    linarith [hk.2]
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcard' : (#{k ∈ Finset.Ioc 0 n | ε * ll ≤ |(Ω k : ℝ) - ll|} : ℝ) ≤
      #{k ∈ Finset.Ioc 0 n | ε / 2 * ll ≤ |(#k.primeFactors : ℝ) - ll|} +
        #{k ∈ Finset.Ioc 0 n | ε / 2 * ll ≤ (Ω k : ℝ) - #k.primeFactors} := by
    exact_mod_cast hcard
  have hB : (#{k ∈ Finset.Ioc 0 n | ε / 2 * ll ≤ (Ω k : ℝ) - #k.primeFactors} : ℝ) / n ≤
      10 / (ε * ll) := by
    rw [div_le_div_iff₀ hn0 (by positivity)]
    nlinarith
  calc _ ≤ ((#{k ∈ Finset.Ioc 0 n | ε / 2 * ll ≤ |(#k.primeFactors : ℝ) - ll|} : ℝ) +
        #{k ∈ Finset.Ioc 0 n | ε / 2 * ll ≤ (Ω k : ℝ) - #k.primeFactors}) / n :=
        div_le_div_of_nonneg_right hcard' hn0.le
    _ = _ / n + _ / n := add_div _ _ _
    _ ≤ _ := by linarith

open Finset in
/-- The integers in `[0, mq)` coprime to `m` number `q φ(m)`, one totient per period. -/
theorem card_filter_coprime_range_mul (m q : ℕ) :
    #{k ∈ Finset.range (m * q) | m.Coprime k} = q * m.totient := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.range_eq_Ico, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (m * q))
      (Nat.le_add_right _ _), Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
      ← Finset.range_eq_Ico, ih, Nat.filter_coprime_Ico_eq_totient, Nat.succ_mul]

open Finset in
/-- **The integers coprime to `m` have density `φ(m)/m`**: `|#{k < n | (m, k) = 1} − n φ(m)/m| ≤ m`,
so the proportion tends to `φ(m)/m`. -/
theorem tendsto_card_filter_coprime_range_div {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => (#{k ∈ Finset.range n | m.Coprime k} : ℝ) / n) atTop
      (𝓝 ((m.totient : ℝ) / m)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hφ : (m.totient : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
  -- `|count(n) − n φ(m)/m| ≤ m`
  have hbound : ∀ n : ℕ, |(#{k ∈ Finset.range n | m.Coprime k} : ℝ) - n * (m.totient / m)| ≤ m := by
    intro n
    set q := n / m with hq
    have hlo : m * q ≤ n := Nat.mul_div_le n m
    have hhi : n ≤ m * (q + 1) := by
      have := Nat.lt_mul_div_succ n hm
      rw [hq]; exact this.le
    have hmono : ∀ a b, a ≤ b → #{k ∈ Finset.range a | m.Coprime k} ≤
        #{k ∈ Finset.range b | m.Coprime k} := fun a b hab =>
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 hab))
    have h1 : ((q * m.totient : ℕ) : ℝ) ≤ #{k ∈ Finset.range n | m.Coprime k} := by
      rw [← card_filter_coprime_range_mul]; exact_mod_cast hmono _ _ hlo
    have h2 : (#{k ∈ Finset.range n | m.Coprime k} : ℝ) ≤ (((q + 1) * m.totient : ℕ) : ℝ) := by
      rw [← card_filter_coprime_range_mul]; exact_mod_cast hmono _ _ hhi
    have hlo' : (m : ℝ) * q ≤ n := by exact_mod_cast hlo
    have hhi' : (n : ℝ) ≤ m * (q + 1) := by exact_mod_cast hhi
    push_cast at h1 h2
    have h3 : (q : ℝ) * m.totient ≤ n * (m.totient / m) := by
      rw [mul_div_assoc', le_div_iff₀ hmR]; nlinarith [Nat.cast_nonneg (α := ℝ) m.totient]
    have h4 : (n : ℝ) * (m.totient / m) ≤ (q + 1) * m.totient := by
      rw [mul_div_assoc', div_le_iff₀ hmR]; nlinarith [Nat.cast_nonneg (α := ℝ) m.totient]
    rw [abs_le]
    constructor <;> nlinarith
  have hlim : Tendsto (fun n : ℕ => (m : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => (#{k ∈ Finset.range n | m.Coprime k} : ℝ) / n -
      m.totient / m) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, show (#{k ∈ Finset.range n | m.Coprime k} : ℝ) / n - m.totient / m =
      ((#{k ∈ Finset.range n | m.Coprime k} : ℝ) - n * (m.totient / m)) / n by field_simp,
      abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right (hbound n) hn'.le
  simpa using h0.add_const ((m.totient : ℝ) / m)

open Finset in
/-- **The integers free of the primes up to `y`** have density `∏_{p ≤ y} (1 − 1/p)`, the
integers coprime to the primorial `y#`, with `φ(y#)/y# = ∏_{p ≤ y} (1 − 1/p)`; so by
`exists_prod_primesLE_one_sub_inv_mem_Icc` a density between `c/log y` and `C/log y`. -/
theorem tendsto_card_filter_forall_not_dvd_div (y : ℕ) :
    Tendsto (fun n : ℕ => (#{k ∈ Finset.range n | ∀ p ∈ Nat.primesLE y, ¬p ∣ k} : ℝ) / n) atTop
      (𝓝 (∏ p ∈ Nat.primesLE y, (1 - 1 / (p : ℝ)))) := by
  have hpos : 0 < primorial y := primorial_pos y
  have hcop : ∀ k, (primorial y).Coprime k ↔ ∀ p ∈ Nat.primesLE y, ¬p ∣ k := fun k => by
    rw [primorial, Nat.coprime_prod_left_iff]
    refine forall₂_congr fun p hp => ?_
    exact (Nat.prime_of_mem_primesLE hp).coprime_iff_not_dvd
  have hφ : ((primorial y).totient : ℝ) / primorial y = ∏ p ∈ Nat.primesLE y, (1 - 1 / (p : ℝ)) := by
    have h := Nat.totient_eq_mul_prod_factors (primorial y)
    rw [primeFactors_primorial] at h
    have h' : ((primorial y).totient : ℝ) = primorial y * ∏ p ∈ Nat.primesLE y, (1 - (p : ℝ)⁻¹) := by
      have := congrArg (Rat.cast : ℚ → ℝ) h
      push_cast at this
      exact this
    rw [h', mul_div_cancel_left₀ _ (by exact_mod_cast hpos.ne')]
    simp [one_div]
  have := tendsto_card_filter_coprime_range_div hpos
  rw [hφ] at this
  refine this.congr fun n => ?_
  congr 3
  exact Finset.filter_congr fun k _ => hcop k

open Finset in
/-- **The mean return time is infinite**: the partial sums `∑_{n < N} (2n + 2) P(τ = 2n + 2)` of
the mean of the first return time `τ` to `0` tend to `∞`, each term being at least
`u₂ₙ₊₂ = P(S₂ₙ₊₂ = 0)`, whose sums grow like `2√(N/π)`. -/
theorem tendsto_sum_mul_first_return_div :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (2 * n + 2 : ℝ) *
      (#{f : Fin (2 * n + 2) → Bool | (∀ k : Fin (2 * n), ballotLead f (k + 1) ≠ 0) ∧
        ballotLead f (2 * n + 2) = 0} / 4 ^ (n + 1))) atTop atTop := by
  -- each term is at least `C(2n + 2, n + 1)/4^{n+1}`
  have hterm : ∀ n : ℕ, ((2 * (n + 1)).choose (n + 1) : ℝ) / 4 ^ (n + 1) ≤ (2 * n + 2 : ℝ) *
      (#{f : Fin (2 * n + 2) → Bool | (∀ k : Fin (2 * n), ballotLead f (k + 1) ≠ 0) ∧
        ballotLead f (2 * n + 2) = 0} / 4 ^ (n + 1)) := fun n => by
    have h := card_first_return_mul n
    have h' : (#{f : Fin (2 * n + 2) → Bool | (∀ k : Fin (2 * n), ballotLead f (k + 1) ≠ 0) ∧
        ballotLead f (2 * n + 2) = 0} : ℝ) * (2 * n + 1) = (2 * n + 2).choose (n + 1) := by
      exact_mod_cast h
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, ← h']
    have h4 : (0 : ℝ) < 4 ^ (n + 1) := by positivity
    rw [div_le_iff₀ h4, mul_div_assoc', div_mul_cancel₀ _ h4.ne']
    have : (0 : ℝ) ≤ #{f : Fin (2 * n + 2) → Bool | (∀ k : Fin (2 * n),
        ballotLead f (k + 1) ≠ 0) ∧ ballotLead f (2 * n + 2) = 0} := Nat.cast_nonneg _
    nlinarith
  -- the sums of the return probabilities grow like `2√(N/π)`
  have hret : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), ((2 * k).choose k : ℝ) / 4 ^ k)
      atTop atTop := by
    have h := tendsto_sum_choose_div_four_pow_div_sqrt
    have hs : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have := h.pos_mul_atTop (by positivity : (0 : ℝ) < 2 / √π) hs
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (0 : ℝ) < √(N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
    field_simp
  have hlow : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      ((2 * (n + 1)).choose (n + 1) : ℝ) / 4 ^ (n + 1)) atTop atTop := by
    refine (tendsto_atTop_add_const_right _ (-1) hret).congr fun N => ?_
    rw [Finset.sum_range_succ' (fun k => ((2 * k).choose k : ℝ) / 4 ^ k)]
    simp
  exact tendsto_atTop_mono (fun N => Finset.sum_le_sum fun n _ => hterm n) hlow

open Equiv Finset in
/-- **A random permutation is increasing on `k` given positions with probability `1/k!`**: for an
embedding `ι : Fin k ↪ Fin n`, `σ ∘ ι` is strictly increasing for `n!/k!` permutations `σ`, the
`k!` classes `{σ | σ ∘ ι ∘ τ` increasing`}`, `τ ∈ Perm (Fin k)`, partitioning the permutations
(`Tuple.sort`) and having equal sizes. -/
theorem card_perm_strictMono_comp_mul {n k : ℕ} (ι : Fin k ↪ Fin n) :
    #{σ : Perm (Fin n) | StrictMono (σ ∘ ι)} * k ! = n ! := by
  classical
  set E : Perm (Fin k) → Finset (Perm (Fin n)) := fun τ =>
    univ.filter fun σ => StrictMono (σ ∘ ι ∘ τ) with hE
  -- the classes have equal sizes
  have hsize : ∀ τ : Perm (Fin k), #(E τ) = #{σ : Perm (Fin n) | StrictMono (σ ∘ ι)} := fun τ => by
    set ρ := τ.viaFintypeEmbedding ι
    have hρ : ∀ a, ρ (ι a) = ι (τ a) := fun a => Perm.viaFintypeEmbedding_apply_image τ ι a
    refine Finset.card_bij (fun σ _ => σ * ρ) (fun σ hσ => ?_) (fun σ _ σ' _ h => mul_right_cancel h)
      (fun σ' hσ' => ⟨σ' * ρ⁻¹, ?_, by simp [mul_assoc]⟩)
    · simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      convert hσ using 1
      funext a
      simp [hρ]
    · simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at hσ' ⊢
      convert hσ' using 1
      funext a
      simp only [Function.comp_apply, Perm.mul_apply]
      rw [← hρ]
      simp
  -- they partition the permutations
  have hU : (univ : Finset (Perm (Fin n))) = (univ : Finset (Perm (Fin k))).biUnion E := by
    ext σ
    simp only [Finset.mem_univ, true_iff, Finset.mem_biUnion, hE, Finset.mem_filter, true_and]
    refine ⟨Tuple.sort (σ ∘ ι), ?_⟩
    exact (Tuple.monotone_sort (σ ∘ ι)).strictMono_of_injective
      ((σ.injective.comp ι.injective).comp (Tuple.sort (σ ∘ ι)).injective)
  have hD : (↑(univ : Finset (Perm (Fin k))) : Set (Perm (Fin k))).PairwiseDisjoint E := by
    intro τ _ τ' _ hττ'
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    simp only [hE, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have h := Tuple.unique_monotone (f := ⇑σ ∘ ⇑ι) h1.monotone h2.monotone
    apply hττ'
    ext a
    have := congrFun h a
    simp only [Function.comp_apply] at this
    exact congrArg Fin.val (ι.injective (σ.injective this))
  have := congrArg Finset.card hU
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Finset.card_biUnion hD,
    Finset.sum_congr rfl fun τ _ => hsize τ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, smul_eq_mul] at this
  rw [this, mul_comm]

open Equiv Finset in
/-- **The increasing subsequences of a random permutation**, the union bound: the permutations of
`Fin n` increasing on some `k` positions number at most `C(n, k) n!/k!`, the expected number of
increasing subsequences of length `k`. -/
theorem card_perm_exists_strictMonoOn_mul_le (n k : ℕ) :
    #{σ : Perm (Fin n) | ∃ S : Finset (Fin n), #S = k ∧ StrictMonoOn σ S} * k ! ≤
      n.choose k * n ! := by
  classical
  have hsub : (univ.filter fun σ : Perm (Fin n) => ∃ S : Finset (Fin n), #S = k ∧
      StrictMonoOn σ S) ⊆ (powersetCard k (univ : Finset (Fin n))).biUnion fun S =>
        univ.filter fun σ : Perm (Fin n) => StrictMonoOn σ S := fun σ hσ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨S, hS, hmono⟩ := hσ
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_filter, Finset.mem_univ]
    exact ⟨S, hS, hmono⟩
  have hS : ∀ S ∈ powersetCard k (univ : Finset (Fin n)),
      #(univ.filter fun σ : Perm (Fin n) => StrictMonoOn σ S) * k ! = n ! := fun S hS => by
    have hk : #S = k := (Finset.mem_powersetCard.1 hS).2
    rw [← card_perm_strictMono_comp_mul (S.orderEmbOfFin hk).toEmbedding]
    congr 2
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · intro h a b hab
      exact h (Finset.orderEmbOfFin_mem S hk a) (Finset.orderEmbOfFin_mem S hk b)
        ((S.orderEmbOfFin hk).strictMono hab)
    · intro h x hx y hy hxy
      obtain ⟨a, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin hk) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨b, rfl⟩ : y ∈ Set.range (S.orderEmbOfFin hk) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      exact h ((S.orderEmbOfFin hk).lt_iff_lt.1 hxy)
  calc #{σ : Perm (Fin n) | ∃ S : Finset (Fin n), #S = k ∧ StrictMonoOn σ S} * k !
      ≤ (∑ S ∈ powersetCard k (univ : Finset (Fin n)),
          #(univ.filter fun σ : Perm (Fin n) => StrictMonoOn σ S)) * k ! :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = ∑ S ∈ powersetCard k (univ : Finset (Fin n)), n ! := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl hS
    _ = n.choose k * n ! := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]

open Equiv Finset in
/-- **The longest increasing subsequence of a random permutation is at most `c√n`**, `c > e`, with
probability tending to `1`: its probability of reaching `k = ⌈c√n⌉` is at most
`C(n, k)/k! ≤ (e² n/k²)ᵏ ≤ (e/c)^{2k} → 0`. -/
theorem tendsto_card_perm_exists_strictMonoOn_div {c : ℝ} (hc : rexp 1 < c) :
    Tendsto (fun n : ℕ => (#{σ : Perm (Fin n) | ∃ S : Finset (Fin n),
      #S = ⌈c * √(n : ℝ)⌉₊ ∧ StrictMonoOn σ S} : ℝ) / n !) atTop (𝓝 0) := by
  have he : 0 < rexp 1 := Real.exp_pos 1
  have hc0 : 0 < c := he.trans hc
  set r := (rexp 1 / c) ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr]
    exact pow_lt_one₀ (by positivity) ((div_lt_one hc0).2 hc) two_ne_zero
  set k : ℕ → ℕ := fun n => ⌈c * √(n : ℝ)⌉₊ with hk
  have hkt : Tendsto k atTop atTop := by
    refine tendsto_nat_ceil_atTop.comp ?_
    exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc0
  have hlim : Tendsto (fun n => r ^ k n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp hkt
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hlim
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: `k = 0`
    simp only [hk, Nat.cast_zero, Real.sqrt_zero, mul_zero, Nat.ceil_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkpos : 0 < k n := Nat.ceil_pos.2 (by positivity)
  have hkR : (0 : ℝ) < k n := by exact_mod_cast hkpos
  -- the union bound
  have h1 := card_perm_exists_strictMonoOn_mul_le n (k n)
  have h1' : (#{σ : Perm (Fin n) | ∃ S : Finset (Fin n), #S = k n ∧ StrictMonoOn σ S} : ℝ) / n ! ≤
      n.choose (k n) / (k n)! := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by linarith [h1] : _ ≤ _)
  -- `C(n, k)/k! ≤ nᵏ/k!² ≤ (e² n/k²)ᵏ`
  have hc1 : (n.choose (k n) : ℝ) ≤ (n : ℝ) ^ (k n) / (k n)! := Nat.choose_le_pow_div _ _
  have hfac : (k n : ℝ) ^ (k n) / rexp (k n) ≤ (k n)! := by
    have := Real.pow_div_factorial_le_exp (k n : ℝ) hkR.le (k n)
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [mul_comm (rexp (k n : ℝ)) ((k n)! : ℝ)]
  have hksq : c ^ 2 * n ≤ (k n : ℝ) ^ 2 := by
    have h := Nat.le_ceil (c * √(n : ℝ))
    have hs : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
    calc c ^ 2 * n = (c * √(n : ℝ)) ^ 2 := by rw [mul_pow, hs]
      _ ≤ (k n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  have hbase : rexp 1 ^ 2 * n / (k n : ℝ) ^ 2 ≤ r := by
    rw [hr, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hksq, sq_nonneg (rexp 1)]
  calc (#{σ : Perm (Fin n) | ∃ S : Finset (Fin n), #S = k n ∧ StrictMonoOn σ S} : ℝ) / n !
      ≤ n.choose (k n) / (k n)! := h1'
    _ ≤ (n : ℝ) ^ (k n) / (k n)! / (k n)! := by gcongr
    _ ≤ (n : ℝ) ^ (k n) / ((k n : ℝ) ^ (k n) / rexp (k n)) / ((k n : ℝ) ^ (k n) / rexp (k n)) := by
        gcongr
    _ = (rexp 1 ^ 2 * n / (k n : ℝ) ^ 2) ^ (k n) := by
        have he' : rexp (k n : ℝ) = rexp 1 ^ (k n) := by rw [← Real.exp_nat_mul, mul_one]
        rw [he']
        have hk0 : (k n : ℝ) ≠ 0 := hkR.ne'
        rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, pow_mul', pow_mul' (k n : ℝ)]
        field_simp
    _ ≤ r ^ k n := pow_le_pow_left₀ (by positivity) hbase _

open Finset in
/-- The longest strictly monotone (for `r`) run of `f` ending at `i`. -/
def runEndingAt {n : ℕ} {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (f : Fin n → α) (i : Fin n) : ℕ :=
  ((univ : Finset (Fin n)).powerset.filter fun S =>
    i ∈ S ∧ (∀ j ∈ S, j ≤ i) ∧ ∀ j ∈ S, ∀ k ∈ S, j < k → r (f j) (f k)).sup card

open Finset in
/-- The one-point run. -/
theorem singleton_mem_runs {n : ℕ} {α : Type*} (r : α → α → Prop)
    [DecidableRel r] (f : Fin n → α) (i : Fin n) :
    {i} ∈ ((univ : Finset (Fin n)).powerset.filter fun S =>
      i ∈ S ∧ (∀ j ∈ S, j ≤ i) ∧ ∀ j ∈ S, ∀ k ∈ S, j < k → r (f j) (f k)) := by
  refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _),
    Finset.mem_singleton_self _, fun j hj => (Finset.mem_singleton.1 hj) ▸ le_rfl,
    fun j hj k hk hjk => ?_⟩
  rw [Finset.mem_singleton] at hj hk
  subst hj hk
  exact absurd hjk (lt_irrefl _)

open Finset in
/-- Every position ends a run of length `1`. -/
theorem one_le_runEndingAt {n : ℕ} {α : Type*} (r : α → α → Prop)
    [DecidableRel r] (f : Fin n → α) (i : Fin n) : 1 ≤ runEndingAt r f i := by
  classical
  unfold runEndingAt
  exact le_trans (by simp) (Finset.le_sup (f := card) (singleton_mem_runs r f i))

open Finset in
/-- A run ending at `i` extends to `j > i` when `r (f i) (f j)`, `r` transitive. -/
theorem runEndingAt_lt {n : ℕ} {α : Type*} (r : α → α → Prop)
    [DecidableRel r] (f : Fin n → α) {i j : Fin n} (hij : i < j) (hr : ∀ a b c, r a b → r b c → r a c)
    (h : r (f i) (f j)) : runEndingAt r f i < runEndingAt r f j := by
  classical
  unfold runEndingAt
  obtain ⟨S, hS, hcard⟩ := Finset.exists_mem_eq_sup _
    ⟨{i}, singleton_mem_runs r f i⟩ (card : Finset (Fin n) → ℕ)
  rw [hcard]
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
  obtain ⟨hiS, hle, hmono⟩ := hS
  have hjS : j ∉ S := fun hj => absurd (hle j hj) (not_le.2 hij)
  refine Nat.lt_of_lt_of_le (by rw [Finset.card_insert_of_notMem hjS]; omega)
    (Finset.le_sup (f := card) (b := insert j S) ?_)
  refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _),
    Finset.mem_insert_self _ _, fun k hk => ?_, fun a ha b hb hab => ?_⟩
  all_goals simp only [Finset.mem_insert] at *
  · rcases hk with rfl | hk
    · exact le_rfl
    · exact (hle k hk).trans hij.le
  · rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact absurd hab (lt_irrefl _)
      · exact absurd ((hle b hb).trans hij.le) (not_le.2 hab)
    · rcases hb with rfl | hb
      · rcases (hle a ha).lt_or_eq with hai | rfl
        · exact hr _ _ _ (hmono a ha i hiS hai) h
        · exact h
      · exact hmono a ha b hb hab

open Finset in
/-- **Monotone subsequences**: `n > r s` distinct values `f 0, …, f (n − 1)` contain a strictly
increasing subsequence of length `r + 1` or a strictly decreasing one of length `s + 1`, the pairs
of the lengths of the longest such runs ending at each position being distinct. -/
theorem exists_strictMonoOn_or_strictAntiOn {n : ℕ} {α : Type*} [LinearOrder α]
    {f : Fin n → α} (hf : Function.Injective f) {r s : ℕ} (hn : r * s < n) :
    (∃ S : Finset (Fin n), #S = r + 1 ∧ StrictMonoOn f S) ∨
      ∃ S : Finset (Fin n), #S = s + 1 ∧ StrictAntiOn f S := by
  classical
  -- a run of length at least `m` gives a subsequence of length exactly `m`
  have hrun : ∀ (R : α → α → Prop) [DecidableRel R] (i : Fin n) (m : ℕ), m ≤ runEndingAt R f i →
      ∃ S : Finset (Fin n), #S = m ∧ ∀ j ∈ S, ∀ k ∈ S, j < k → R (f j) (f k) := by
    intro R _ i m hm
    obtain ⟨S, hS, hcard⟩ := Finset.exists_mem_eq_sup
      ((univ : Finset (Fin n)).powerset.filter fun S =>
        i ∈ S ∧ (∀ j ∈ S, j ≤ i) ∧ ∀ j ∈ S, ∀ k ∈ S, j < k → R (f j) (f k))
      ⟨{i}, singleton_mem_runs R f i⟩ card
    unfold runEndingAt at hm
    rw [hcard] at hm
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hm
    exact ⟨T, hT, fun j hj k hk hjk => hS.2.2 j (hTS hj) k (hTS hk) hjk⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hA, hB⟩ := hcon
  have ha' : ∀ i, runEndingAt (· < ·) f i ≤ r := fun i => by
    by_contra h
    obtain ⟨S, hS, hm⟩ := hrun (· < ·) i (r + 1) (by omega)
    exact hA S hS fun x hx y hy hxy => hm x hx y hy hxy
  have hb' : ∀ i, runEndingAt (· > ·) f i ≤ s := fun i => by
    by_contra h
    obtain ⟨S, hS, hm⟩ := hrun (· > ·) i (s + 1) (by omega)
    exact hB S hS fun x hx y hy hxy => hm x hx y hy hxy
  have hinj : Function.Injective fun i => (runEndingAt (· < ·) f i, runEndingAt (· > ·) f i) := by
    intro i j hij
    simp only [Prod.mk.injEq] at hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this ⟨hij.1.symm, hij.2.symm⟩ (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    rcases lt_or_gt_of_ne (hf.ne hne) with h | h
    · exact absurd hij.1 (runEndingAt_lt (· < ·) f hlt (fun _ _ _ => lt_trans) h).ne
    · exact absurd hij.2 (runEndingAt_lt (· > ·) f hlt (fun _ _ _ h1 h2 => lt_trans h2 h1) h).ne
  have hmaps : ∀ i ∈ (univ : Finset (Fin n)), (runEndingAt (· < ·) f i, runEndingAt (· > ·) f i) ∈ Finset.Icc 1 r ×ˢ Finset.Icc 1 s := fun i _ => by
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨one_le_runEndingAt _ f i, ha' i⟩, one_le_runEndingAt _ f i, hb' i⟩
  have := Finset.card_le_card_of_injOn _ hmaps (hinj.injOn)
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_product, Nat.card_Icc,
    Nat.add_sub_cancel] at this
  omega

open Equiv Finset in
/-- **A random permutation has an increasing subsequence of length `k` with probability at least
`1/2`** when `(k − 1)² < n`: every permutation has an increasing or a decreasing one, and
`σ ↦ rev ∘ σ` exchanges the two. -/
theorem card_perm_exists_strictMonoOn_mul_two_ge {n k : ℕ} (hk : (k - 1) * (k - 1) < n) :
    n ! ≤ 2 * #{σ : Perm (Fin n) | ∃ S : Finset (Fin n), #S = k ∧ StrictMonoOn σ S} := by
  classical
  set A := (univ : Finset (Perm (Fin n))).filter fun σ : Perm (Fin n) => ∃ S : Finset (Fin n), #S = k ∧
    StrictMonoOn σ S with hA
  set B := (univ : Finset (Perm (Fin n))).filter fun σ : Perm (Fin n) => ∃ S : Finset (Fin n), #S = k ∧
    StrictAntiOn σ S with hB
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have : A = Finset.univ := Finset.eq_univ_of_forall fun σ => by
      rw [hA, Finset.mem_filter]
      exact ⟨mem_univ _, ∅, by simp, by simp [StrictMonoOn]⟩
    rw [this, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    omega
  have hk1 : k - 1 + 1 = k := by omega
  have hU : (univ : Finset (Perm (Fin n))) ⊆ A ∪ B := fun σ _ => by
    rcases exists_strictMonoOn_or_strictAntiOn σ.injective hk with ⟨S, hS, h⟩ | ⟨S, hS, h⟩
    · exact Finset.mem_union_left _ (by rw [hA, Finset.mem_filter]; exact ⟨mem_univ _, S, hk1 ▸ hS, h⟩)
    · exact Finset.mem_union_right _ (by rw [hB, Finset.mem_filter]; exact ⟨mem_univ _, S, hk1 ▸ hS, h⟩)
  have hAB : #B = #A := by
    refine Finset.card_bij (fun σ _ => Fin.revPerm * σ) (fun σ hσ => ?_)
      (fun σ _ σ' _ h => mul_left_cancel h) (fun σ hσ => ⟨Fin.revPerm * σ, ?_, ?_⟩)
    · rw [hB, Finset.mem_filter] at hσ
      obtain ⟨-, S, hS, h⟩ := hσ
      rw [hA, Finset.mem_filter]
      refine ⟨mem_univ _, S, hS, fun x hx y hy hxy => ?_⟩
      simpa [Fin.rev_lt_rev] using h hx hy hxy
    · rw [hA, Finset.mem_filter] at hσ
      obtain ⟨-, S, hS, h⟩ := hσ
      rw [hB, Finset.mem_filter]
      refine ⟨mem_univ _, S, hS, fun x hx y hy hxy => ?_⟩
      simpa [Fin.rev_lt_rev] using h hx hy hxy
    · rw [← mul_assoc]
      ext x
      simp
  have := (Finset.card_le_card hU).trans (Finset.card_union_le A B)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, hAB] at this
  omega

open Finset in
/-- The tosses `f : Fin n → Bool` showing heads on a given set `S` of `k` positions number
`2^{n − k}`. -/
theorem card_forall_mem_eq_true {n : ℕ} (S : Finset (Fin n)) :
    #{f : Fin n → Bool | ∀ x ∈ S, f x = true} = 2 ^ (n - #S) := by
  classical
  have h : (univ.filter fun f : Fin n → Bool => ∀ x ∈ S, f x = true) =
      Fintype.piFinset fun x => if x ∈ S then {true} else univ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf x
      split_ifs with hx
      · simp [hf x hx]
      · exact Finset.mem_univ _
    · intro hf x hx
      have := hf x
      simpa [hx] using this
  rw [h, Fintype.card_piFinset]
  simp_rw [apply_ite Finset.card]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.card_singleton, one_pow,
    one_mul, Finset.card_univ, Fintype.card_bool, Finset.filter_not, Finset.card_sdiff,
    Finset.card_univ, Fintype.card_fin]
  congr 2
  rw [Finset.inter_comm, Finset.univ_inter, Finset.filter_mem_eq_inter, Finset.univ_inter]

open Finset in
/-- **The longest run of heads**, the union bound: the tosses `f : Fin n → Bool` with `k ≥ 1`
consecutive heads number at most `n 2^{n − k}`. -/
theorem card_exists_run_le {n k : ℕ} :
    #{f : Fin n → Bool | ∃ i ∈ Finset.range n, i + k ≤ n ∧
      ∀ x : Fin n, i ≤ x.val → x.val < i + k → f x = true} ≤ n * 2 ^ (n - k) := by
  classical
  set S : ℕ → Finset (Fin n) := fun i => univ.filter fun x : Fin n => i ≤ x.val ∧ x.val < i + k
    with hS
  have hcard : ∀ i, i + k ≤ n → #(S i) = k := fun i hi => by
    have : S i = (Finset.Ico i (i + k)).attachFin (fun m hm => by
        have := (Finset.mem_Ico.1 hm).2; omega) := by
      ext x
      simp [hS, Finset.mem_attachFin]
    rw [this, Finset.card_attachFin, Nat.card_Ico, Nat.add_sub_cancel_left]
  have hsub : (univ.filter fun f : Fin n → Bool => ∃ i ∈ Finset.range n, i + k ≤ n ∧
      ∀ x : Fin n, i ≤ x.val → x.val < i + k → f x = true) ⊆
        ((Finset.range n).filter fun i => i + k ≤ n).biUnion fun i =>
          univ.filter fun f : Fin n → Bool => ∀ x ∈ S i, f x = true := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨i, hi, hik, hf⟩ := hf
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hS]
    exact ⟨i, ⟨hi, hik⟩, fun x hx => hf x hx.1 hx.2⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ (Finset.range n).filter (fun i => i + k ≤ n),
        #(univ.filter fun f : Fin n → Bool => ∀ x ∈ S i, f x = true) := Finset.card_biUnion_le
    _ = ∑ i ∈ (Finset.range n).filter (fun i => i + k ≤ n), 2 ^ (n - k) :=
        Finset.sum_congr rfl fun i hi => by
          rw [card_forall_mem_eq_true, hcard i (Finset.mem_filter.1 hi).2]
    _ ≤ ∑ i ∈ Finset.range n, 2 ^ (n - k) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = n * 2 ^ (n - k) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

open Finset in
/-- **The longest run of heads is at most `c log₂ n`**, `c > 1`, with probability tending to `1`:
`k = ⌈c log₂ n⌉` consecutive heads occur with probability at most `n/2ᵏ ≤ n^{1 − c}`. -/
theorem tendsto_card_exists_run_div {c : ℝ} (hc : 1 < c) :
    Tendsto (fun n : ℕ => (#{f : Fin n → Bool | ∃ i ∈ Finset.range n,
      i + ⌈c * Real.logb 2 n⌉₊ ≤ n ∧ ∀ x : Fin n, i ≤ x.val → x.val < i + ⌈c * Real.logb 2 n⌉₊ →
        f x = true} : ℝ) / 2 ^ n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(c - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  set k := ⌈c * Real.logb 2 n⌉₊ with hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- `2ᵏ ≥ n^c`
  have h2k : (n : ℝ) ^ c ≤ 2 ^ k := by
    have hlog : c * Real.logb 2 n ≤ k := Nat.le_ceil _
    calc (n : ℝ) ^ c = ((2 : ℝ) ^ Real.logb 2 n) ^ c := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hn0]
      _ = (2 : ℝ) ^ (c * Real.logb 2 n) := by
          rw [← Real.rpow_mul (by norm_num), mul_comm]
      _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
      _ = 2 ^ k := Real.rpow_natCast _ _
  have hbound : (#{f : Fin n → Bool | ∃ i ∈ Finset.range n, i + k ≤ n ∧
      ∀ x : Fin n, i ≤ x.val → x.val < i + k → f x = true} : ℝ) / 2 ^ n ≤ n / 2 ^ k := by
    rcases le_or_gt k n with hkn | hkn
    · have h := card_exists_run_le (n := n) (k := k)
      have h' : (#{f : Fin n → Bool | ∃ i ∈ Finset.range n, i + k ≤ n ∧
          ∀ x : Fin n, i ≤ x.val → x.val < i + k → f x = true} : ℝ) ≤ n * 2 ^ (n - k) := by
        exact_mod_cast h
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ (n : ℝ) * 2 ^ (n - k) * 2 ^ k := by gcongr
        _ = n * 2 ^ n := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkn]
    · have : (univ.filter fun f : Fin n → Bool => ∃ i ∈ Finset.range n, i + k ≤ n ∧
          ∀ x : Fin n, i ≤ x.val → x.val < i + k → f x = true) = ∅ :=
        Finset.filter_false_of_mem fun f _ ⟨i, _, hi, _⟩ => by omega
      rw [this, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  refine hbound.trans ?_
  calc (n : ℝ) / 2 ^ k ≤ n / n ^ c := div_le_div_of_nonneg_left hn0.le (by positivity) h2k
    _ = (n : ℝ) ^ (-(c - 1)) := by
        rw [div_eq_iff (by positivity), ← Real.rpow_add hn0]
        ring_nf
        exact (Real.rpow_one _).symm

open Finset in
/-- The tosses of `k ≥ 0` coins not all heads number `2ᵏ − 1`. -/
theorem card_exists_eq_false (k : ℕ) :
    #{h : Fin k → Bool | ∃ j, h j = false} = 2 ^ k - 1 := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k → Bool)))
    (p := fun h => ∃ j, h j = false)
  have h2 : #{h : Fin k → Bool | ¬∃ j, h j = false} = 1 := by
    have := card_forall_mem_eq_true (n := k) univ
    rw [Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero] at this
    rw [← this]
    congr 1
    ext h
    simp
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, h2] at h1
  omega

open Finset in
/-- **No block of heads**: the tosses `f : Fin (kM) → Bool` with a tail in each of the `M` blocks
`[km, km + k)` number `(2ᵏ − 1)^M`. -/
theorem card_forall_block_exists_eq_false (k M : ℕ) :
    #{f : Fin (k * M) → Bool | ∀ m ∈ Finset.range M,
      ∃ x : Fin (k * M), k * m ≤ x.val ∧ x.val < k * m + k ∧ f x = false} = (2 ^ k - 1) ^ M := by
  classical
  induction M with
  | zero => simp
  | succ M ih =>
    have key : ∀ (g : Fin (k * M) → Bool) (h : Fin k → Bool),
        (∀ m ∈ Finset.range (M + 1), ∃ x : Fin (k * M + k), k * m ≤ x.val ∧ x.val < k * m + k ∧
          Fin.append g h x = false) ↔
        (∀ m ∈ Finset.range M, ∃ x : Fin (k * M), k * m ≤ x.val ∧ x.val < k * m + k ∧
          g x = false) ∧ ∃ j, h j = false := by
      intro g h
      constructor
      · intro H
        refine ⟨fun m hm => ?_, ?_⟩
        · obtain ⟨x, h1, h2, h3⟩ := H m (Finset.mem_range.2 (by
            have := Finset.mem_range.1 hm; omega))
          have hmM := Finset.mem_range.1 hm
          have hx : x.val < k * M := by nlinarith
          refine ⟨⟨x.val, hx⟩, h1, h2, ?_⟩
          have : x = Fin.castAdd k ⟨x.val, hx⟩ := Fin.ext rfl
          rw [this, Fin.append_left] at h3
          exact h3
        · obtain ⟨x, h1, h2, h3⟩ := H M (Finset.mem_range.2 (Nat.lt_succ_self M))
          refine ⟨⟨x.val - k * M, by omega⟩, ?_⟩
          have : x = Fin.natAdd (k * M) ⟨x.val - k * M, by omega⟩ := Fin.ext (by simp; omega)
          rw [this, Fin.append_right] at h3
          exact h3
      · rintro ⟨Hg, j, hj⟩ m hm
        have hm' := Finset.mem_range.1 hm
        rcases Nat.lt_or_ge m M with hmM | hmM
        · obtain ⟨x, h1, h2, h3⟩ := Hg m (Finset.mem_range.2 hmM)
          refine ⟨Fin.castAdd k x, h1, h2, ?_⟩
          rw [Fin.append_left]
          exact h3
        · have hmeq : m = M := by omega
          subst hmeq
          refine ⟨Fin.natAdd (k * m) j, by simp, by simp, ?_⟩
          rw [Fin.append_right]
          exact hj
    have hcount : #{f : Fin (k * M + k) → Bool | ∀ m ∈ Finset.range (M + 1),
        ∃ x : Fin (k * M + k), k * m ≤ x.val ∧ x.val < k * m + k ∧ f x = false} =
          (2 ^ k - 1) ^ M * (2 ^ k - 1) := by
      rw [Finset.card_filter, ← (Fin.appendEquiv (α := Bool) (k * M) k).sum_comp,
        Fintype.sum_prod_type]
      simp only [Fin.appendEquiv_apply, key]
      rw [← ih, ← card_exists_eq_false k, Finset.card_filter, Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [ite_zero_mul_ite_zero, mul_one]
    rw [pow_succ]
    exact hcount

open Finset in
/-- **Long runs of heads are likely**: the tosses `f : Fin (kM + l) → Bool` without `k ≥ 1`
consecutive heads number at most `(2ᵏ − 1)^M 2^l`, each of the `M` blocks `[km, km + k)` showing a
tail. -/
theorem card_not_exists_run_le {k : ℕ} (hk : 1 ≤ k) (M l : ℕ) :
    #{f : Fin (k * M + l) → Bool | ¬∃ i ∈ Finset.range (k * M + l), i + k ≤ k * M + l ∧
      ∀ x : Fin (k * M + l), i ≤ x.val → x.val < i + k → f x = true} ≤ (2 ^ k - 1) ^ M * 2 ^ l := by
  classical
  rw [← card_forall_block_exists_eq_false k M, ← card_filter_append_eq]
  refine Finset.card_le_card fun f hf => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
  intro m hm
  have hmM := Finset.mem_range.1 hm
  have hle : k * m + k ≤ k * M := by nlinarith
  by_contra hcon
  push Not at hcon
  apply hf
  refine ⟨k * m, Finset.mem_range.2 (by omega), by omega, fun x h1 h2 => ?_⟩
  have hx : x.val < k * M := by omega
  have := hcon ⟨x.val, hx⟩ h1 h2
  have hx' : Fin.castAdd l (⟨x.val, hx⟩ : Fin (k * M)) = x := Fin.ext rfl
  rw [hx'] at this
  simpa using this

open Finset in
/-- **The longest run of heads is at least `c log₂ n`**, `0 < c < 1`, with probability tending to
`1`: with `k = ⌊c log₂ n⌋`, the `⌊n/k⌋` blocks of length `k` all show a tail with probability
`(1 − 2^{−k})^{⌊n/k⌋} ≤ e^{−⌊n/k⌋/2ᵏ}`, and `⌊n/k⌋/2ᵏ ≳ n^{1 − c}/log n → ∞`. -/
theorem tendsto_card_not_exists_run_div {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Tendsto (fun n : ℕ => (#{f : Fin n → Bool | ¬∃ i ∈ Finset.range n,
      i + ⌊c * Real.logb 2 n⌋₊ ≤ n ∧ ∀ x : Fin n, i ≤ x.val → x.val < i + ⌊c * Real.logb 2 n⌋₊ →
        f x = true} : ℝ) / 2 ^ n) atTop (𝓝 0) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `n^{1 − c}/log n → ∞`
  have hratio : Tendsto (fun x : ℝ => x ^ (1 - c) / Real.log x) atTop atTop := by
    have h := (isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < 1 - c)).tendsto_div_nhds_zero
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x ^ (1 - c) := by
      filter_upwards [eventually_gt_atTop 1] with x hx
      have := Real.log_pos hx
      positivity
    have h' : Tendsto (fun x : ℝ => Real.log x / x ^ (1 - c)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h, hpos⟩
    refine (tendsto_inv_nhdsGT_zero.comp h').congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    simp [inv_div]
  set F : ℕ → ℝ := fun n => Real.log 2 / c * ((n : ℝ) ^ (1 - c) / Real.log n) - 1 with hF
  have hFt : Tendsto F atTop atTop :=
    tendsto_atTop_add_const_right _ (-1)
      (((hratio.comp tendsto_natCast_atTop_atTop)).const_mul_atTop (by positivity))
  have hlim : Tendsto (fun n => Real.exp (-F n)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hFt
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  -- eventually `k ≥ 1`
  have hk1 : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊c * Real.logb 2 n⌋₊ := by
    have : Tendsto (fun n : ℕ => c * Real.logb 2 n) atTop atTop :=
      ((Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        hc0
    filter_upwards [this.eventually_ge_atTop 1] with n hn
    exact Nat.le_floor (by simpa using hn)
  filter_upwards [hk1, eventually_ge_atTop 2] with n hk hn2
  set k := ⌊c * Real.logb 2 n⌋₊ with hkdef
  have hn0 : (0 : ℝ) < n := by positivity
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkle : (k : ℝ) ≤ c * Real.logb 2 n := Nat.floor_le (by
    have : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    positivity)
  set M := n / k with hM
  -- the count
  have hcount := card_not_exists_run_le hk M (n % k)
  rw [hM, Nat.div_add_mod] at hcount
  have hcount' : (#{f : Fin n → Bool | ¬∃ i ∈ Finset.range n, i + k ≤ n ∧
      ∀ x : Fin n, i ≤ x.val → x.val < i + k → f x = true} : ℝ) / 2 ^ n ≤
        (1 - 1 / 2 ^ k) ^ M := by
    have h1 : (#{f : Fin n → Bool | ¬∃ i ∈ Finset.range n, i + k ≤ n ∧
        ∀ x : Fin n, i ≤ x.val → x.val < i + k → f x = true} : ℝ) ≤
          ((2 : ℝ) ^ k - 1) ^ M * 2 ^ (n % k) := by
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have := (Nat.cast_le (α := ℝ)).2 hcount
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub h2k, Nat.cast_pow] at this
      push_cast at this
      exact this
    have hn : n = k * M + n % k := (Nat.div_add_mod n k).symm
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans_eq ?_
    conv_rhs => rw [hn]
    rw [pow_add, pow_mul]
    have : (0 : ℝ) < 2 ^ k := by positivity
    have e : (1 - 1 / (2 : ℝ) ^ k) * 2 ^ k = 2 ^ k - 1 := by field_simp
    rw [← e, mul_pow]
    ring
  refine hcount'.trans ?_
  -- `(1 − x)^M ≤ e^{−Mx}`
  have hx : (0 : ℝ) ≤ 1 / 2 ^ k := by positivity
  have hx1 : 1 / (2 : ℝ) ^ k ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  calc (1 - 1 / (2 : ℝ) ^ k) ^ M ≤ Real.exp (-(1 / 2 ^ k)) ^ M :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(1 / (2 : ℝ) ^ k))]) M
    _ = Real.exp (-(M / 2 ^ k)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-F n) := by
        rw [Real.exp_le_exp, neg_le_neg_iff]
        -- `2ᵏ ≤ n^c`
        have h2k : (2 : ℝ) ^ k ≤ (n : ℝ) ^ c := by
          calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
            _ ≤ (2 : ℝ) ^ (c * Real.logb 2 n) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hkle
            _ = (n : ℝ) ^ c := by
                rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num)
                  (by norm_num) hn0]
        -- `M ≥ n/k − 1`
        have hMge : (n : ℝ) / k - 1 ≤ M := by
          have h := Nat.lt_div_mul_add (a := n) hk
          have h' : (n : ℝ) < (M : ℝ) * k + k := by exact_mod_cast h
          rw [div_sub_one hkR.ne', div_le_iff₀ hkR]
          linarith
        have hnk : (n : ℝ) / (c * Real.logb 2 n) ≤ n / k :=
          div_le_div_of_nonneg_left hn0.le hkR hkle
        have hnc : (0 : ℝ) < (n : ℝ) ^ c := by positivity
        have hlb : Real.logb 2 n = Real.log n / Real.log 2 := rfl
        have hF' : F n = (n : ℝ) / (c * Real.logb 2 n) / n ^ c - 1 := by
          simp only [hF, hlb]
          rw [Real.rpow_sub hn0, Real.rpow_one]
          field_simp
        have h1 : (n : ℝ) ^ c ≥ 1 := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hc0.le
        rw [hF']
        calc (n : ℝ) / (c * Real.logb 2 n) / n ^ c - 1 ≤ ((n : ℝ) / k - 1 + 1) / n ^ c - 1 := by
              gcongr; linarith
          _ ≤ (M + 1) / n ^ c - 1 := by gcongr
          _ ≤ M / n ^ c := by
              rw [add_div]
              have : 1 / (n : ℝ) ^ c ≤ 1 := by rw [div_le_one hnc]; exact h1
              linarith
          _ ≤ M / 2 ^ k := div_le_div_of_nonneg_left (by positivity) (by positivity) h2k

end CliffordAnalysis
