/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Classical.AsymptoticLaws
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Elementary number theory

Elementary number theory beyond the densities and mean values of `Analysis/Classical/AsymptoticLaws.lean`
(classical): Dirichlet series of arithmetic functions, divisor-sum identities, Ramanujan's sums,
binomial congruences, perfect numbers, primitive roots and quadratic residues, and integer
sequences:

* `isSquare_iff_forall_even_factorization`, `sum_range_neg_one_pow`, `sum_divisors_liouville`,
  `tsum_liouville_div_pow`, `tsum_liouville_div_sq` — **`∑_{d ∣ n} λ(d) = [n square]`** for the
  Liouville function `λ`, so **`∑_d λ(d)/dᵏ = ζ(2k)/ζ(k)`**, `k ≥ 2`; `∑_d λ(d)/d² = π²/15`.
* `twoPowOmega`, `isMultiplicative_twoPowOmega`, `card_divisors_sq_eq_sum`,
  `convolution_zeta_apply`, `tsum_card_divisors_sq_div_pow`, `tsum_card_divisors_sq_div_sq` —
  **`τ(n²) = ∑_{d ∣ n} 2^{ω(d)}`**, both sides multiplicative and `2a + 1` at `pᵃ`, so **`∑_d τ(d²)/dᵏ = ζ(k)³/ζ(2k)`**, `k ≥ 2`;
  `∑_d τ(d²)/d² = 5π²/12`.
* `squarefree_convolution_zeta_zeta_apply`, `cardDivisorsSq`, `isMultiplicative_cardDivisorsSq`,
  `sq_card_divisors_eq_sum`, `tsum_sq_card_divisors_div_pow`, `tsum_sq_card_divisors_div_sq` —
  **`τ(n)² = ∑_{d ∣ n} τ(d²)`**, both sides `(a + 1)²` at `pᵃ`, and `τ(·²) = μ² ⍟ ζ ⍟ ζ` off `0`,
  so **Ramanujan's `∑_d τ(d)²/dᵏ = ζ(k)⁴/ζ(2k)`**, `k ≥ 2`; `∑_d τ(d)²/d² = 5π⁴/72`.
* `card_filter_isSquare_Ioc`, `sum_liouville_mul_div`, `sum_moebius_mul_div`,
  `abs_sum_moebius_div_le` — **`∑_{k ≤ n} λ(k) ⌊n/k⌋ = ⌊√n⌋`** and **`∑_{k ≤ n} μ(k) ⌊n/k⌋ = 1`**,
  `n ≥ 1`, both `∑_{m ≤ n} ∑_{d ∣ m}`, so **`|∑_{k ≤ n} μ(k)/k| ≤ 1`**, the fractional parts
  `{n/k}`, `k < n`, adding at most `n − 1`.
* `sum_Ioc_sum_divisors`, `sum_totient_mul_div`, `sum_vonMangoldt_mul_div` —
  `∑_{m ≤ n} ∑_{d ∣ m} f(d) = ∑_{d ≤ n} ⌊n/d⌋ f(d)`, so **`∑_{k ≤ n} φ(k) ⌊n/k⌋ = n(n + 1)/2`** and
  **`∑_{k ≤ n} Λ(k) ⌊n/k⌋ = log n!`**.
* `sum_gcd_eq_sum_divisors_totient`, `tsum_sum_gcd_div_pow` — **Pillai's function**
  `P(n) = ∑_{k ≤ n} gcd(k, n) = ∑_{d ∣ n} φ(d) (n/d)`, so `P = φ ⍟ id` and
  **`∑_n P(n)/nᵏ = ζ(k − 1)²/ζ(k)`**, `k ≥ 3`.
* `sum_gcd_eq_two_mul_sum_pillai`, `tendsto_sum_pillai_div_sq_mul_log` — **the mean of Pillai's
  function**, `∑_{m ≤ n} P(m) ~ (3/π²) n² log n`, as `∑_{a, b ≤ n} gcd(a, b) = 2 ∑_{m ≤ n} P(m) −
  n(n + 1)/2`.
* `pillai_div_eq_sum`, `tendsto_sum_pillai_div_div_mul_log` — `P(m)/m = ∑_{d ∣ m} φ(d)/d`, so
  **`∑_{m ≤ n} P(m)/m ~ (6/π²) n log n`**.
* `four_mul_sum_range_succ_pow_three`, `sum_divisors_card_divisors_pow_three` — **Liouville's
  identity** `∑_{d ∣ n} τ(d)³ = (∑_{d ∣ n} τ(d))²`, both sides multiplicative and equal at `pᵃ` by
  Nicomachus' `∑_{i ≤ a} (i + 1)³ = ((a + 1)(a + 2)/2)²`.
* `gcd_eq_sum_divisors_totient_ite`, `card_units_dvd_sub_one_mul_totient`, `sum_units_gcd_sub_one` —
  **Menon's identity** `∑_{u ∈ (ℤ/n)ˣ} gcd(u − 1, n) = φ(n) τ(n)`, the units `u ≡ 1 (mod d)`,
  `d ∣ n`, being the kernel of the surjection `(ℤ/n)ˣ → (ℤ/d)ˣ`, of order `φ(n)/φ(d)`.
* `dvd_totient_pow_sub_one` — **`n ∣ φ(aⁿ − 1)`** for `a ≥ 2`, `a` having order exactly `n` modulo
  `aⁿ − 1`.
* `sylvester`, `two_le_sylvester`, `sylvester_eq_one_add_prod`, `coprime_sylvester`,
  `sum_one_div_sylvester`, `hasSum_one_div_sylvester` — **Sylvester's sequence** `2, 3, 7, 43, …`,
  `s_{n+1} = sₙ² − sₙ + 1`: `sₙ = 1 + s₀ ⋯ s_{n−1}`, so its terms are pairwise coprime, and
  `∑ 1/sₙ = 1`, telescoping by `1/sₙ = 1/(sₙ − 1) − 1/(s_{n+1} − 1)`.
* `hasSum_fib_mul_pow`, `tsum_fib_div_two_pow`, `hasSum_one_div_fib_mul_fib_add_two` — **the
  Fibonacci generating function** `∑ Fₙ xⁿ = x/(1 − x − x²)`, `|x| φ < 1`, by Binet's formula, so
  `∑ Fₙ/2ⁿ = 2`; and `∑_{n ≥ 1} 1/(Fₙ F_{n+2}) = 1`, telescoping.
* `totient_dvd_self_iff` — **`φ(n) ∣ n` iff `n = 1` or `n = 2ᵃ 3ᵇ`, `a ≥ 1`**.
* `not_rep_and_rep_sub`, `rep_or_rep_sub`, `two_mul_card_not_rep` — **Sylvester's count**: for
  coprime `a, b > 1` exactly `(a − 1)(b − 1)/2` naturals are not `ax + by`, `x, y ≥ 0`, as
  `n ↦ ab − a − b − n` swaps the representable and the non-representable ones below the Frobenius
  number.
* `divisibilityMatrix`, `det_divisibilityMatrix`, `gcd_eq_sum_range_totient`, `det_gcd_matrix` —
  **Smith's determinant** `det (gcd(i, j))_{1 ≤ i, j ≤ n} = φ(1) ⋯ φ(n)`, the gcd matrix being
  `A diag(φ) Aᵀ` for the unitriangular `A = ([k ∣ i])`.
* `two_mul_sum_coprime` — **the residues prime to `n` add up to `n φ(n)/2`**, `n ≥ 2`, pairing `k`
  with `n − k`.
* `sum_range_eq_sum_divisors_coprime`, `sum_range_exp_two_pi_mul`, `ramanujanSum`,
  `sum_divisors_ramanujanSum`, `ramanujanSum_eq`, `ramanujanSum_one` — **Ramanujan's sums**
  `cₙ(m) = ∑_{j < n, gcd(j, n) = 1} e^{2πi jm/n} = ∑_{d ∣ gcd(m, n)} μ(n/d) d`, by Möbius inversion
  of `∑_{d ∣ n} c_d(m) = ∑_{k < n} e^{2πi km/n} = n [n ∣ m]`, the residues grouped by the reduced
  denominator of `k/n`; so the primitive `n`-th roots of unity add up to `cₙ(1) = μ(n)`.
* `ramanujanSum_mul`, `ramanujanSum_self`, `ramanujanSum_of_coprime` — `cₙ(m)` is multiplicative
  in `n`, being `μ ⍟ (d [d ∣ m])`, with `cₙ(n) = φ(n)` and `cₙ(m) = μ(n)` for `gcd(m, n) = 1`.
* `sum_units_pow_eq_one`, `sum_primitive_roots` — the `d`-th roots of unity mod `p` add up to
  `[d = 1]`, `d ∣ p − 1`, so **the primitive roots modulo `p` add up to `μ(p − 1)`** (Gauss), by
  Möbius inversion over the orders.
* `prod_orderOf_eq`, `prod_primitive_roots` — the elements of order `d ≠ 2` of a finite
  commutative group multiply to `1`, so **the primitive roots modulo `p > 3` multiply to `1`**.
* `two_mul_card_quadratic_residues`, `four_mul_sum_quadratic_residues` — an odd prime `p` has
  `(p − 1)/2` quadratic residues in `[1, p − 1]`, and **for `p ≡ 1 (mod 4)` they add up to
  `p(p − 1)/4`**, `r ↦ p − r` permuting them.
* `card_divisors_le_two_mul_sqrt`, `sigma_one_le_mul_one_add_log` — **`τ(n) ≤ 2√n`**, pairing
  `d` with `n/d`, and **`σ(n) ≤ n (1 + log n)`**, as `σ(n)/n = ∑_{d ∣ n} 1/d ≤ Hₙ`.
* `le_totient_sq_of_odd`, `le_two_mul_totient_sq`, `sqrt_div_two_le_totient` — **`φ(n) ≥ √(n/2)`**,
  from `n ≤ φ(n)²` for odd `n` (`p ≤ (p − 1)²` for odd primes) and `2ᵃ ≤ 2 φ(2ᵃ)²`.
* `div_totient_eq_sum_divisors`, `squarefree_div_mul_totient_le`, `tendsto_sum_div_totient_div` —
  **`n/φ(n) = ∑_{d ∣ n} μ²(d)/φ(d)`**, both sides multiplicative and `p/(p − 1)` at `pᵃ`, so
  **the mean of `n/φ(n)`** is `∑_d μ²(d)/(d φ(d))`, by dominated convergence with `√2/d^{3/2}`.
* `two_mul_sum_lcm` — **the lcm sum** `∑_{k ≤ n} lcm(k, n) = (n/2)(1 + ∑_{d ∣ n} d φ(d))`, the
  `k = j n/d`, `gcd(j, d) = 1`, having `lcm(k, n) = j n`.
* `sum_divisors_moebius_mul`, `sum_divisors_moebius_mul_card_divisors`,
  `sum_divisors_moebius_mul_self` — **`∑_{d ∣ n} μ(d) f(d) = ∏_{p ∣ n} (1 − f(p))`** for
  multiplicative `f` and every `n ≠ 0`, through the radical; so `∑_{d ∣ n} μ(d) τ(d) = (−1)^{ω(n)}`
  and `∑_{d ∣ n} μ(d) d = ∏_{p ∣ n} (1 − p)`.
* `sum_divisors_moebius_mul_liouville`, `sum_divisors_moebius_mul_totient` —
  `∑_{d ∣ n} μ(d) λ(d) = 2^{ω(n)}` and `∑_{d ∣ n} μ(d) φ(d) = ∏_{p ∣ n} (2 − p)`.
* `jordanTotient`, `jordanTotient_eq_sum_moebius`, `sum_divisors_jordanTotient`,
  `jordanTotient_one` — **Jordan's totient** `J_k(n) = #{x ∈ [1, n]ᵏ : gcd(n, x₁, …, x_k) = 1}`
  is `∑_{d ∣ n} μ(d) (n/d)ᵏ`, so `∑_{d ∣ n} J_k(d) = nᵏ`, and `J₁ = φ`.
* `tsum_jordanTotient_div_pow` — **`∑_n J_k(n)/nˢ = ζ(s − k)/ζ(s)`**, `s ≥ k + 2`, as
  `J_k = μ ⍟ (·)ᵏ`.
* `sq_dvd_choose_two_mul_sub_two`, `sq_dvd_choose_two_mul_sub_one_sub_one` — `C(2p, p) ≡ 2
  (mod p²)` for primes `p`, by Vandermonde's `C(2p, p) = ∑ C(p, i)²`, so **Babbage's congruence**
  `C(2p − 1, p − 1) ≡ 1 (mod p²)` for odd primes.
* `choose_pred_prime_zmod`, `choose_two_mul_sub_two_eq`, `cube_dvd_choose_two_mul_sub_two`,
  `cube_dvd_choose_two_mul_sub_one_sub_one` — **Wolstenholme's theorem**
  `C(2p − 1, p − 1) ≡ 1 (mod p³)` for primes `p ≥ 5`: `C(p, i) = p bᵢ` with
  `i bᵢ = C(p − 1, i − 1) ≡ ±1 (mod p)`, so `∑ bᵢ² ≡ ∑_{x ∈ 𝔽ₚ} x² = 0`.
* `choose_mod_two`, `filter_odd_choose_two_mul`, `card_filter_odd_choose_two_mul_add_one`,
  `card_filter_odd_choose` — **the odd entries of Pascal's triangle**: row `n` has `2^s` odd
  binomial coefficients, `s` the number of binary digits `1` of `n`, by Lucas' theorem at `p = 2`.
* `not_dvd_choose_iff_le`, `filter_not_dvd_choose_eq`, `card_filter_not_dvd_choose` — **Fine's
  theorem**: row `n` has `∏ᵢ (nᵢ + 1)` entries prime to a prime `p`, `nᵢ` the base-`p` digits of
  `n`, by Lucas' theorem.
* `digits_sum_two_mul`, `padicValNat_two_centralBinom`, `padicValNat_two_add_digits_sum`,
  `digits_sum_two_eq_one_iff`, `odd_catalan_iff` — `ν₂(C(2n, n)) = s₂(n)` by Kummer's theorem and
  `ν₂(m) + s₂(m) = s₂(m − 1) + 1`, so **the Catalan number `Cₙ` is odd iff `n + 1` is a power of
  `2`**.
* `sum_divisors_two_pow`, `even_perfect_iff` — **the Euclid–Euler theorem**: an even `n` is perfect
  iff `n = 2^{k−1}(2ᵏ − 1)` with `2ᵏ − 1` prime.
* `odd_prod_iff`, `odd_card_divisors_iff`, `odd_sum_divisors_prime_pow_iff`, `odd_sum_divisors_iff`
  — **`τ(n)` is odd iff `n` is a square**, and **`σ(n)` is odd iff `n` is a square or twice a
  square**, `σ(pᵃ)` being odd iff `p = 2` or `a` is even.
* `padicValNat_finset_prod`, `sum_divisors_prime_pow_zmod_four`, `odd_perfect_eq` — **Euler's form
  of an odd perfect number**, `n = pᵃ m²` with `p ≡ a ≡ 1 (mod 4)` and `p ∤ m`: exactly one factor
  `σ(pᵃ)` of `σ(n) = 2n` is even, and it is `≡ 2 (mod 4)`.
* `abs_sum_vonMangoldt_div_sub_log_le`, `tendsto_sum_vonMangoldt_div_div_log` — **Mertens' first
  theorem** `|∑_{k ≤ n} Λ(k)/k − log n| ≤ log 4 + 4`, from `∑_{k ≤ n} Λ(k)⌊n/k⌋ = log n!` and
  Chebyshev's `ψ(n) ≤ (log 4 + 4) n`, so `∑_{k ≤ n} Λ(k)/k ~ log n`.
* `tsum_pow_div_pow`, `tsum_sigma_div_pow`, `tsum_sigma_two_div_pow_four` —
  **`∑_d σₐ(d)/dᵏ = ζ(k) ζ(k − a)`**, `k ≥ a + 2`, as `σₐ = ζ ⍟ (·)ᵃ`; `∑_d σ₂(d)/d⁴ = π⁶/540`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real ProbabilityTheory Filter Topology Set Complex
open scoped NNReal Nat ENNReal

namespace CliffordAnalysis

/-- `n ≠ 0` is a square iff every exponent in its factorization is even. -/
theorem isSquare_iff_forall_even_factorization {n : ℕ} (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p, Even (n.factorization p) := by
  constructor
  · rintro ⟨r, rfl⟩ p
    have hr : r ≠ 0 := by rintro rfl; exact hn rfl
    rw [Nat.factorization_mul hr hr, Finsupp.add_apply]
    exact ⟨_, rfl⟩
  · intro h
    obtain ⟨f, hf⟩ : ∃ f : ℕ →₀ ℕ, f = n.factorization.mapRange (· / 2) (Nat.zero_div 2) :=
      ⟨_, rfl⟩
    have hfp : ∀ p ∈ f.support, p.Prime := fun p hp => by
      rw [hf] at hp
      exact Nat.prime_of_mem_primeFactors
        (Finsupp.support_mapRange hp)
    obtain ⟨r, hr⟩ : ∃ r, r = f.prod (· ^ ·) := ⟨_, rfl⟩
    have hrf : r.factorization = f := hr ▸ Nat.factorization_prod_pow_eq_self hfp
    have hr0 : r ≠ 0 := by
      rw [hr]
      exact (Finsupp.prod_ne_zero_iff).2 fun p hp => pow_ne_zero _ (hfp p hp).ne_zero
    refine ⟨r, Nat.eq_of_factorization_eq hn (mul_ne_zero hr0 hr0) fun p => ?_⟩
    rw [Nat.factorization_mul hr0 hr0, Finsupp.add_apply, hrf, hf, Finsupp.mapRange_apply]
    obtain ⟨a, ha⟩ := h p
    omega

/-- `∑_{i ≤ a} (−1)ⁱ = [a even]`. -/
theorem sum_range_neg_one_pow (a : ℕ) :
    ∑ i ∈ Finset.range (a + 1), (-1 : ℤ) ^ i = if Even a then 1 else 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd a with h | h
    · have h' : ¬ Even (a + 1) := Nat.not_even_iff_odd.2 h.add_one
      simp [h, h', h.add_one.neg_one_pow]
    · have h' : Even (a + 1) := h.add_one
      simp [Nat.not_even_iff_odd.2 h, h', h'.neg_one_pow]

open scoped ArithmeticFunction.zeta in
open ArithmeticFunction in
/-- **`∑_{d ∣ n} λ(d) = [n square]`**, `n ≠ 0`: both sides are multiplicative, and at `pᵃ` the
left side is `∑_{i ≤ a} (−1)ⁱ = [a even]`. -/
theorem sum_divisors_liouville {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, liouville d = if IsSquare n then 1 else 0 := by
  classical
  have hg : IsMultiplicative (liouville * (ζ : ArithmeticFunction ℤ)) :=
    isMultiplicative_liouville.mul isMultiplicative_zeta.natCast
  rw [← coe_mul_zeta_apply, hg.multiplicative_factorization _ hn]
  have hpp : ∀ p ∈ n.factorization.support, (liouville * (ζ : ArithmeticFunction ℤ))
      (p ^ n.factorization p) = if Even (n.factorization p) then 1 else 0 := fun p hp => by
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp', ← sum_range_neg_one_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [liouville_apply (pow_ne_zero _ hp'.ne_zero), cardFactors_apply_prime_pow hp']
  rw [Finsupp.prod, Finset.prod_congr rfl hpp, Finset.prod_boole]
  refine if_congr ?_ rfl rfl
  rw [isSquare_iff_forall_even_factorization hn]
  refine ⟨fun h p => ?_, fun h p _ => h p⟩
  by_cases hp : p ∈ n.factorization.support
  · exact h p hp
  · rw [Finsupp.notMem_support_iff.1 hp]; exact ⟨0, rfl⟩

open scoped ArithmeticFunction.zeta LSeries.notation in
open ArithmeticFunction LSeries in
/-- **`∑_d λ(d)/dᵏ = ζ(2k)/ζ(k)`**, `k ≥ 2`, `λ` the Liouville function: `λ ⍟ ζ` is the indicator
of the squares, whose L-series at `k` is `∑_e 1/e^{2k}`. -/
theorem tsum_liouville_div_pow {k : ℕ} (hk : 2 ≤ k) :
    ∑' d : ℕ, (liouville d : ℝ) / (d : ℝ) ^ k =
      (∑' d : ℕ, 1 / (d : ℝ) ^ (2 * k)) / ∑' d : ℕ, 1 / (d : ℝ) ^ k := by
  classical
  have hk' : 1 < ((k : ℂ)).re := by simp; exact_mod_cast (show 1 < k by omega)
  have hsz := LSeriesSummable_zeta_iff.mpr hk'
  have hsl : LSeriesSummable (fun n => (((liouville n : ℝ)) : ℂ)) k :=
    LSeriesSummable_of_le_const_mul_rpow (x := 1) hk' ⟨1, fun n _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, sub_self, Real.rpow_zero, mul_one]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [liouville_apply hn]; push_cast; simp⟩
  have h := LSeries_convolution' hsl hsz
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℝ, q = fun n => if IsSquare n ∧ n ≠ 0 then 1 else 0 := ⟨_, rfl⟩
  have hconv : ∀ n ≠ 0, ((fun n => (((liouville n : ℝ)) : ℂ)) ⍟
      (fun n => ((ζ n : ℕ) : ℂ))) n = ((q n : ℝ) : ℂ) := by
    intro n hn
    rw [LSeries.convolution_def]
    show ∑ p ∈ n.divisorsAntidiagonal, _ = _
    rw [← Nat.map_div_right_divisors, Finset.sum_map]
    have h1 : ∑ d ∈ n.divisors, (((liouville d : ℝ)) : ℂ) * ((ζ (n / d) : ℕ) : ℂ) =
        ∑ d ∈ n.divisors, (((liouville d : ℝ)) : ℂ) :=
      Finset.sum_congr rfl fun d hd => by
        have hq0 : n / d ≠ 0 :=
          (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
        rw [ArithmeticFunction.zeta_apply_ne hq0]; simp
    show ∑ d ∈ n.divisors, (((liouville d : ℝ)) : ℂ) * ((ζ (n / d) : ℕ) : ℂ) = _
    rw [h1, ← Complex.ofReal_sum]
    congr 1
    have hs := congrArg (fun z : ℤ => (z : ℝ)) (sum_divisors_liouville hn)
    push_cast at hs
    rw [hs, hq]
    simp [hn]
  rw [LSeries_congr (fun {n} hn => hconv n hn) k] at h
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
  have hq0 : q 0 = 0 := by simp [hq]
  have hqL : LSeries (fun n => ((q n : ℝ) : ℂ)) k =
      ((∑' e : ℕ, 1 / (e : ℝ) ^ (2 * k) : ℝ) : ℂ) := by
    rw [LSeries_ofReal_natCast hq0 k]
    congr 1
    rw [← (Nat.pow_left_injective two_ne_zero).tsum_eq (f := fun m : ℕ => q m / (m : ℝ) ^ k)]
    · refine tsum_congr fun e => ?_
      rcases eq_or_ne e 0 with rfl | he
      · simp [hq0, zero_pow (by omega : 2 * k ≠ 0)]
      · have hsq : IsSquare (e ^ 2) ∧ e ^ 2 ≠ 0 := ⟨⟨e, sq e⟩, pow_ne_zero 2 he⟩
        rw [hq]
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true hsq)]
        push_cast
        rw [← pow_mul]
    · intro m hm
      by_contra hns
      apply hm
      have : ¬ (IsSquare m ∧ m ≠ 0) := fun ⟨⟨r, hr⟩, _⟩ => hns ⟨r, by rw [hr]; exact sq r⟩
      simp [hq, this]
  have hl := LSeries_ofReal_natCast (f := fun n : ℕ => (liouville n : ℝ)) (by simp) k
  rw [hqL, hl, hz] at h
  have h' : (∑' e : ℕ, 1 / (e : ℝ) ^ (2 * k)) =
      (∑' d : ℕ, (liouville d : ℝ) / (d : ℝ) ^ k) * (∑' d : ℕ, 1 / (d : ℝ) ^ k) := by
    exact_mod_cast h
  rw [h', mul_div_assoc, div_self (tsum_one_div_pow_pos hk).ne', mul_one]

/-- `∑_d λ(d)/d² = ζ(4)/ζ(2) = π²/15`. -/
theorem tsum_liouville_div_sq :
    ∑' d : ℕ, (ArithmeticFunction.liouville d : ℝ) / (d : ℝ) ^ 2 = π ^ 2 / 15 := by
  rw [tsum_liouville_div_pow le_rfl, show 2 * 2 = 4 from rfl, hasSum_zeta_two.tsum_eq,
    hasSum_zeta_four.tsum_eq]
  have : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

open ArithmeticFunction in
/-- `2^{ω(n)}` off `0`, as a multiplicative arithmetic function. -/
def twoPowOmega : ArithmeticFunction ℕ :=
  ⟨fun n => if n = 0 then 0 else 2 ^ n.primeFactors.card, by simp⟩

theorem twoPowOmega_apply {n : ℕ} (hn : n ≠ 0) : twoPowOmega n = 2 ^ n.primeFactors.card := by
  simp [twoPowOmega, hn]

open ArithmeticFunction in
theorem isMultiplicative_twoPowOmega : IsMultiplicative twoPowOmega := by
  refine ⟨by simp [twoPowOmega], fun {m n} hmn => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp [twoPowOmega]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [twoPowOmega]
  rw [twoPowOmega_apply (mul_ne_zero hm hn), twoPowOmega_apply hm, twoPowOmega_apply hn,
    hmn.primeFactors_mul, Finset.card_union_of_disjoint hmn.disjoint_primeFactors, pow_add]

open scoped ArithmeticFunction.zeta in
open ArithmeticFunction in
/-- **`τ(n²) = ∑_{d ∣ n} 2^{ω(d)}`**, `n ≠ 0`: both sides are multiplicative, and at `pᵃ` both
are `2a + 1`. -/
theorem card_divisors_sq_eq_sum {n : ℕ} (hn : n ≠ 0) :
    (n ^ 2).divisors.card = ∑ d ∈ n.divisors, 2 ^ d.primeFactors.card := by
  classical
  have hG : ∀ x y : ℕ, x.Coprime y → ((x * y) ^ 2).divisors.card =
      (x ^ 2).divisors.card * (y ^ 2).divisors.card := fun x y h => by
    rw [mul_pow]; exact Nat.Coprime.card_divisors_mul (h.pow 2 2)
  have hF : IsMultiplicative (twoPowOmega * (ζ : ArithmeticFunction ℕ)) :=
    isMultiplicative_twoPowOmega.mul isMultiplicative_zeta
  have hsum : ∀ m ≠ 0, ∑ d ∈ m.divisors, 2 ^ d.primeFactors.card =
      (twoPowOmega * (ζ : ArithmeticFunction ℕ)) m := fun m _ => by
    rw [mul_zeta_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [twoPowOmega_apply (Nat.pos_of_mem_divisors hd).ne']
  rw [hsum n hn, hF.multiplicative_factorization _ hn,
    Nat.multiplicative_factorization (fun x => (x ^ 2).divisors.card) hG (by simp) hn]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  dsimp only
  rw [← hsum _ (pow_ne_zero _ hp'.ne_zero), ← pow_mul, Nat.divisors_prime_pow hp',
    Finset.card_map, Finset.card_range, Nat.sum_divisors_prime_pow hp',
    Finset.sum_range_succ']
  have : ∀ i ∈ Finset.range (n.factorization p), 2 ^ (p ^ (i + 1)).primeFactors.card = 2 :=
    fun i _ => by rw [Nat.primeFactors_prime_pow (by omega) hp', Finset.card_singleton, pow_one]
  rw [Finset.sum_congr rfl this]
  simp

open scoped ArithmeticFunction.zeta LSeries.notation in
/-- `(f ⍟ ζ)(n) = ∑_{d ∣ n} f(d)`. -/
theorem convolution_zeta_apply (f : ℕ → ℂ) (n : ℕ) :
    (f ⍟ (fun n => ((ζ n : ℕ) : ℂ))) n = ∑ d ∈ n.divisors, f d := by
  rw [LSeries.convolution_def]
  show ∑ p ∈ n.divisorsAntidiagonal, _ = _
  rw [← Nat.map_div_right_divisors, Finset.sum_map]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)).ne'
  show f d * ((ζ (n / d) : ℕ) : ℂ) = _
  rw [ArithmeticFunction.zeta_apply_ne hq0]
  simp

open scoped ArithmeticFunction.zeta LSeries.notation in
/-- `μ² ⍟ ζ ⍟ ζ = τ(·²)` off `0`, by `τ(n²) = ∑_{d ∣ n} 2^{ω(d)}`. -/
theorem squarefree_convolution_zeta_zeta_apply {n : ℕ} (hn : n ≠ 0) :
    (((fun n => (((if Squarefree n then (1 : ℝ) else 0) : ℝ) : ℂ)) ⍟
      (fun n => ((ζ n : ℕ) : ℂ))) ⍟ (fun n => ((ζ n : ℕ) : ℂ))) n =
        (((n ^ 2).divisors.card : ℝ) : ℂ) := by
  classical
  rw [convolution_zeta_apply, card_divisors_sq_eq_sum hn]
  push_cast
  refine Finset.sum_congr rfl fun d hd => ?_
  have hc := card_divisors_filter_squarefree (Nat.pos_of_mem_divisors hd).ne'
  rw [Finset.card_filter] at hc
  have hc' : (((2 ^ d.primeFactors.card : ℕ) : ℂ)) =
      ∑ e ∈ d.divisors, (((if Squarefree e then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    rw [← hc]
    push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  rw [convolution_zeta_apply, ← hc']
  push_cast
  rfl

open scoped ArithmeticFunction.zeta LSeries.notation in
open ArithmeticFunction LSeries in
/-- **`∑_d τ(d²)/dᵏ = ζ(k)³/ζ(2k)`**, `k ≥ 2`: `τ(n²) = ∑_{d ∣ n} 2^{ω(d)}` makes `τ(·²)` the
convolution `μ² ⍟ ζ ⍟ ζ`. -/
theorem tsum_card_divisors_sq_div_pow {k : ℕ} (hk : 2 ≤ k) :
    ∑' d : ℕ, ((d ^ 2).divisors.card : ℝ) / (d : ℝ) ^ k =
      (∑' d : ℕ, 1 / (d : ℝ) ^ k) ^ 3 / ∑' d : ℕ, 1 / (d : ℝ) ^ (2 * k) := by
  classical
  have hk' : 1 < ((k : ℂ)).re := by simp; exact_mod_cast (show 1 < k by omega)
  have hsz := LSeriesSummable_zeta_iff.mpr hk'
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℂ, s = fun n => (((if Squarefree n then (1 : ℝ) else 0) : ℝ) : ℂ) :=
    ⟨_, rfl⟩
  have hss : LSeriesSummable s k := hs ▸
    LSeriesSummable_of_le_const_mul_rpow (x := 1) hk' ⟨1, fun n _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, sub_self, Real.rpow_zero, mul_one]
      split_ifs <;> simp⟩
  have h := LSeries_convolution' (hss.convolution hsz) hsz
  rw [LSeries_convolution' hss hsz] at h
  have hL : LSeries ((s ⍟ (fun n => ((ζ n : ℕ) : ℂ))) ⍟ (fun n => ((ζ n : ℕ) : ℂ))) k =
      LSeries (fun n => (((n ^ 2).divisors.card : ℝ) : ℂ)) k := by
    refine LSeries_congr (fun {n} hn => ?_) k
    rw [hs]
    exact squarefree_convolution_zeta_zeta_apply hn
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
  have htau := LSeries_ofReal_natCast (f := fun n : ℕ => ((n ^ 2).divisors.card : ℝ)) (by simp) k
  rw [htau, hs, hsf, hz, tsum_squarefree_div_pow hk] at h
  have h' : (∑' d : ℕ, ((d ^ 2).divisors.card : ℝ) / (d : ℝ) ^ k) =
      (∑' d : ℕ, 1 / (d : ℝ) ^ k) / (∑' d : ℕ, 1 / (d : ℝ) ^ (2 * k)) *
        (∑' d : ℕ, 1 / (d : ℝ) ^ k) * (∑' d : ℕ, 1 / (d : ℝ) ^ k) := by exact_mod_cast h
  rw [h']
  ring

/-- `∑_d τ(d²)/d² = ζ(2)³/ζ(4) = 5π²/12`. -/
theorem tsum_card_divisors_sq_div_sq :
    ∑' d : ℕ, ((d ^ 2).divisors.card : ℝ) / (d : ℝ) ^ 2 = 5 * π ^ 2 / 12 := by
  rw [tsum_card_divisors_sq_div_pow le_rfl, show 2 * 2 = 4 from rfl, hasSum_zeta_two.tsum_eq,
    hasSum_zeta_four.tsum_eq]
  have : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

open ArithmeticFunction in
/-- `τ(n²)`, as a multiplicative arithmetic function. -/
def cardDivisorsSq : ArithmeticFunction ℕ :=
  ⟨fun n => (n ^ 2).divisors.card, by simp⟩

open ArithmeticFunction in
theorem isMultiplicative_cardDivisorsSq : IsMultiplicative cardDivisorsSq := by
  refine ⟨by simp [cardDivisorsSq], fun {m n} hmn => ?_⟩
  show ((m * n) ^ 2).divisors.card = (m ^ 2).divisors.card * (n ^ 2).divisors.card
  rw [mul_pow]; exact Nat.Coprime.card_divisors_mul (hmn.pow 2 2)

open scoped ArithmeticFunction.zeta in
open ArithmeticFunction in
/-- **`τ(n)² = ∑_{d ∣ n} τ(d²)`**: both sides are multiplicative, and at `pᵃ` both are
`(a + 1)² = ∑_{i ≤ a} (2i + 1)`. -/
theorem sq_card_divisors_eq_sum {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ^ 2 = ∑ d ∈ n.divisors, (d ^ 2).divisors.card := by
  have hF : IsMultiplicative (cardDivisorsSq * (ζ : ArithmeticFunction ℕ)) :=
    isMultiplicative_cardDivisorsSq.mul isMultiplicative_zeta
  have hsum : ∀ m, ∑ d ∈ m.divisors, (d ^ 2).divisors.card =
      (cardDivisorsSq * (ζ : ArithmeticFunction ℕ)) m := fun m => by
    rw [mul_zeta_apply]; rfl
  have hG : ∀ x y : ℕ, x.Coprime y → (x * y).divisors.card ^ 2 =
      x.divisors.card ^ 2 * y.divisors.card ^ 2 := fun x y h => by
    rw [Nat.Coprime.card_divisors_mul h, mul_pow]
  rw [hsum n, hF.multiplicative_factorization _ hn,
    Nat.multiplicative_factorization (fun x => x.divisors.card ^ 2) hG (by simp) hn]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  dsimp only
  rw [← hsum, Nat.sum_divisors_prime_pow hp', Nat.divisors_prime_pow hp', Finset.card_map,
    Finset.card_range]
  have : ∀ i ∈ Finset.range (n.factorization p + 1), ((p ^ i) ^ 2).divisors.card = 2 * i + 1 :=
    fun i _ => by
      rw [← pow_mul, Nat.divisors_prime_pow hp', Finset.card_map, Finset.card_range]; ring
  rw [Finset.sum_congr rfl this]
  induction n.factorization p with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, ← ih]; ring

open scoped ArithmeticFunction.zeta LSeries.notation in
open ArithmeticFunction LSeries in
/-- **Ramanujan's `∑_d τ(d)²/dᵏ = ζ(k)⁴/ζ(2k)`**, `k ≥ 2`: `τ² = τ(·²) ⍟ ζ` and
`τ(·²) = μ² ⍟ ζ ⍟ ζ`. -/
theorem tsum_sq_card_divisors_div_pow {k : ℕ} (hk : 2 ≤ k) :
    ∑' d : ℕ, (d.divisors.card : ℝ) ^ 2 / (d : ℝ) ^ k =
      (∑' d : ℕ, 1 / (d : ℝ) ^ k) ^ 4 / ∑' d : ℕ, 1 / (d : ℝ) ^ (2 * k) := by
  classical
  have hk' : 1 < ((k : ℂ)).re := by simp; exact_mod_cast (show 1 < k by omega)
  have hsz := LSeriesSummable_zeta_iff.mpr hk'
  have hss : LSeriesSummable (fun n => (((if Squarefree n then (1 : ℝ) else 0) : ℝ) : ℂ)) k :=
    LSeriesSummable_of_le_const_mul_rpow (x := 1) hk' ⟨1, fun n _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, sub_self, Real.rpow_zero, mul_one]
      split_ifs <;> simp⟩
  have hT := (hss.convolution hsz).convolution hsz
  have hT' : LSeriesSummable (fun n => (((n ^ 2).divisors.card : ℝ) : ℂ)) k :=
    (LSeriesSummable_congr k fun {n} hn => squarefree_convolution_zeta_zeta_apply hn).1 hT
  have h := LSeries_convolution' hT' hsz
  have hL : LSeries ((fun n => (((n ^ 2).divisors.card : ℝ) : ℂ)) ⍟
      (fun n => ((ζ n : ℕ) : ℂ))) k =
      LSeries (fun n => (((n.divisors.card : ℝ) ^ 2 : ℝ) : ℂ)) k := by
    refine LSeries_congr (fun {n} hn => ?_) k
    rw [convolution_zeta_apply]
    have h2 := sq_card_divisors_eq_sum hn
    have h2' : ((n.divisors.card : ℝ) ^ 2 : ℝ) = ∑ d ∈ n.divisors, ((d ^ 2).divisors.card : ℝ) := by
      exact_mod_cast h2
    rw [h2']
    push_cast
    rfl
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
  have htau := LSeries_ofReal_natCast (f := fun n : ℕ => ((n ^ 2).divisors.card : ℝ)) (by simp) k
  have htau2 := LSeries_ofReal_natCast (f := fun n : ℕ => (n.divisors.card : ℝ) ^ 2) (by simp) k
  rw [htau2, htau, hz, tsum_card_divisors_sq_div_pow hk] at h
  have h' : (∑' d : ℕ, (d.divisors.card : ℝ) ^ 2 / (d : ℝ) ^ k) =
      (∑' d : ℕ, 1 / (d : ℝ) ^ k) ^ 3 / (∑' d : ℕ, 1 / (d : ℝ) ^ (2 * k)) *
        (∑' d : ℕ, 1 / (d : ℝ) ^ k) := by exact_mod_cast h
  rw [h']
  ring

/-- `∑_d τ(d)²/d² = ζ(2)⁴/ζ(4) = 5π⁴/72`. -/
theorem tsum_sq_card_divisors_div_sq :
    ∑' d : ℕ, (d.divisors.card : ℝ) ^ 2 / (d : ℝ) ^ 2 = 5 * π ^ 4 / 72 := by
  rw [tsum_sq_card_divisors_div_pow le_rfl, show 2 * 2 = 4 from rfl, hasSum_zeta_two.tsum_eq,
    hasSum_zeta_four.tsum_eq]
  have : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

open Finset in
/-- `⌊√n⌋` squares in `[1, n]`. -/
theorem card_filter_isSquare_Ioc (n : ℕ) : #{m ∈ Finset.Ioc 0 n | IsSquare m} = Nat.sqrt n := by
  classical
  have h : (Finset.Ioc 0 n).filter IsSquare =
      (Finset.Ioc 0 (Nat.sqrt n)).map ⟨fun e => e * e, fun a b h => Nat.mul_self_inj.1 h⟩ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_map]
    constructor
    · rintro ⟨⟨hm0, hmn⟩, r, rfl⟩
      exact ⟨r, ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hm0), Nat.le_sqrt.2 hmn⟩, rfl⟩
    · rintro ⟨e, ⟨he0, hen⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos he0 he0, Nat.le_sqrt.1 hen⟩, e, rfl⟩
  rw [h, Finset.card_map, Nat.card_Ioc, Nat.sub_zero]

open ArithmeticFunction Finset in
/-- **`∑_{k ≤ n} λ(k) ⌊n/k⌋ = ⌊√n⌋`**: the left side is `∑_{m ≤ n} ∑_{d ∣ m} λ(d)`, the number of
squares in `[1, n]`. -/
theorem sum_liouville_mul_div (n : ℕ) :
    ∑ k ∈ Finset.Ioc 0 n, liouville k * (n / k : ℕ) = Nat.sqrt n := by
  classical
  rw [← sum_Ioc_mul_zeta_eq_sum, ← card_filter_isSquare_Ioc, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [coe_mul_zeta_apply, sum_divisors_liouville (by simp at hm; omega)]
  split_ifs <;> simp

open scoped ArithmeticFunction.Moebius in
open ArithmeticFunction Finset in
/-- **`∑_{k ≤ n} μ(k) ⌊n/k⌋ = 1`**, `n ≥ 1`: the left side is `∑_{m ≤ n} ∑_{d ∣ m} μ(d)`, and only
`m = 1` contributes. -/
theorem sum_moebius_mul_div {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Ioc 0 n, (μ k : ℤ) * (n / k : ℕ) = 1 := by
  have h := sum_Ioc_mul_zeta_eq_sum (μ : ArithmeticFunction ℤ) n
  rw [← h, moebius_mul_coe_zeta]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro m _ hm; simp [hm]
  · intro h1; simp at h1; omega

open scoped ArithmeticFunction.Moebius in
open ArithmeticFunction Finset in
/-- **`|∑_{k ≤ n} μ(k)/k| ≤ 1`**: `n ∑_{k ≤ n} μ(k)/k = ∑ μ(k) ⌊n/k⌋ + ∑ μ(k) {n/k}`, the first
sum `1` and the second at most `n − 1` in absolute value, `{n/n} = 0`. -/
theorem abs_sum_moebius_div_le (n : ℕ) : |∑ k ∈ Finset.Ioc 0 n, (μ k : ℝ) / k| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hsplit : ∀ k ∈ Finset.Ioc 0 n, (μ k : ℝ) / k * n =
      (μ k : ℝ) * ((n / k : ℕ) : ℝ) + (μ k : ℝ) * (((n % k : ℕ) : ℝ) / k) := fun k hk => by
    have hk : (k : ℝ) ≠ 0 := by simp at hk; exact_mod_cast hk.1.ne'
    have hdm : ((k * (n / k) + n % k : ℕ) : ℝ) = n := by exact_mod_cast Nat.div_add_mod n k
    push_cast at hdm
    rw [← hdm]
    field_simp
  have hμ : ∑ k ∈ Finset.Ioc 0 n, (μ k : ℝ) * ((n / k : ℕ) : ℝ) = 1 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_moebius_mul_div hn)
    push_cast at this
    exact this
  have hkey : (∑ k ∈ Finset.Ioc 0 n, (μ k : ℝ) / k) * n =
      1 + ∑ k ∈ Finset.Ioc 0 n, (μ k : ℝ) * (((n % k : ℕ) : ℝ) / k) := by
    rw [Finset.sum_mul, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hμ]
  have hfr : ∀ k ∈ Finset.Ioc 0 n, |(μ k : ℝ) * (((n % k : ℕ) : ℝ) / k)| ≤ if k = n then 0 else 1 :=
    fun k hk => by
      simp only [Finset.mem_Ioc] at hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk.1
      have hμ1 : |(μ k : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have hq0 : 0 ≤ ((n % k : ℕ) : ℝ) / k := by positivity
      have hq1 : ((n % k : ℕ) : ℝ) / k < 1 := by
        rw [div_lt_one hk']; exact_mod_cast Nat.mod_lt n hk.1
      rw [abs_mul, abs_of_nonneg hq0]
      split_ifs with he
      · subst he; simp
      · nlinarith [abs_nonneg (μ k : ℝ)]
  have hcount : ∑ k ∈ Finset.Ioc 0 n, (if k = n then (0 : ℝ) else 1) = n - 1 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_ne', Finset.card_erase_of_mem (by simp; omega), Nat.card_Ioc, Nat.sub_zero, Nat.cast_sub hn]
    simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : |(∑ k ∈ Finset.Ioc 0 n, (μ k : ℝ) / k) * n| ≤ n := by
    rw [hkey]
    calc |1 + ∑ k ∈ Finset.Ioc 0 n, (μ k : ℝ) * (((n % k : ℕ) : ℝ) / k)|
        ≤ |(1 : ℝ)| + |∑ k ∈ Finset.Ioc 0 n, (μ k : ℝ) * (((n % k : ℕ) : ℝ) / k)| := abs_add_le _ _
      _ ≤ 1 + ∑ k ∈ Finset.Ioc 0 n, |(μ k : ℝ) * (((n % k : ℕ) : ℝ) / k)| := by
        rw [abs_one]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ 1 + ∑ k ∈ Finset.Ioc 0 n, (if k = n then (0 : ℝ) else 1) := by
        gcongr with k hk; exact hfr k hk
      _ = n := by rw [hcount]; ring
  rw [abs_mul, abs_of_pos hn'] at hb
  exact (mul_le_iff_le_one_left hn').1 hb

/-- `∑_{m ≤ n} ∑_{d ∣ m} f(d) = ∑_{d ≤ n} ⌊n/d⌋ f(d)`. -/
theorem sum_Ioc_sum_divisors {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ m ∈ Finset.Ioc 0 n, ∑ d ∈ m.divisors, f d = ∑ d ∈ Finset.Ioc 0 n, (n / d) • f d := by
  classical
  rw [Finset.sum_comm' (s' := fun d => (Finset.Ioc 0 n).filter (d ∣ ·)) (t' := Finset.Ioc 0 n)]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div]
  · intro m d
    simp only [Finset.mem_Ioc, Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm0, hmn⟩, hdm, -⟩
      have := Nat.le_of_dvd hm0 hdm
      exact ⟨⟨⟨hm0, hmn⟩, hdm⟩, Nat.pos_of_dvd_of_pos hdm hm0, by omega⟩
    · rintro ⟨⟨⟨hm0, hmn⟩, hdm⟩, -⟩
      exact ⟨⟨hm0, hmn⟩, hdm, by omega⟩

/-- **`∑_{k ≤ n} φ(k) ⌊n/k⌋ = n(n + 1)/2`**: the left side is
`∑_{m ≤ n} ∑_{d ∣ m} φ(d) = ∑_{m ≤ n} m`. -/
theorem sum_totient_mul_div (n : ℕ) :
    ∑ k ∈ Finset.Ioc 0 n, Nat.totient k * (n / k) = n * (n + 1) / 2 := by
  have h := sum_Ioc_sum_divisors Nat.totient n
  simp only [smul_eq_mul, mul_comm (n / _)] at h
  rw [← h, Finset.sum_congr rfl fun m _ => Nat.sum_totient m]
  have hg : ∀ n : ℕ, (∑ m ∈ Finset.Ioc 0 n, m) * 2 = n * (n + 1) := fun n => by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_Ioc_succ_top (by omega), add_mul, ih]; ring
  have := hg n
  omega

open ArithmeticFunction in
/-- **`∑_{k ≤ n} Λ(k) ⌊n/k⌋ = log n!`**: the left side is `∑_{m ≤ n} ∑_{d ∣ m} Λ(d) = ∑_{m ≤ n} log m`. -/
theorem sum_vonMangoldt_mul_div (n : ℕ) :
    ∑ k ∈ Finset.Ioc 0 n, vonMangoldt k * (n / k : ℕ) = Real.log n.factorial := by
  have h := sum_Ioc_sum_divisors vonMangoldt n
  simp only [nsmul_eq_mul, mul_comm ((n / _ : ℕ) : ℝ)] at h
  rw [← h]
  clear h
  simp only [vonMangoldt_sum]
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_Ioc_succ_top (by omega), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), add_comm]

/-- **Pillai's function**: `∑_{k ≤ n} gcd(k, n) = ∑_{d ∣ n} φ(d) (n/d)`, from
`gcd(k, n) = ∑_{d ∣ gcd(k, n)} φ(d)` and the `n/d` multiples of `d ∣ n` in `[1, n]`. -/
theorem sum_gcd_eq_sum_divisors_totient (n : ℕ) :
    ∑ k ∈ Finset.Ioc 0 n, Nat.gcd k n = ∑ d ∈ n.divisors, Nat.totient d * (n / d) := by
  classical
  rw [Finset.sum_congr rfl fun k _ => (Nat.sum_totient (Nat.gcd k n)).symm,
    Finset.sum_comm' (s' := fun d => (Finset.Ioc 0 n).filter (d ∣ ·)) (t' := n.divisors)]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, smul_eq_mul, mul_comm]
  · intro k d
    simp only [Finset.mem_Ioc, Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hk0, hkn⟩, ⟨hdk, hdn⟩, hg⟩
      exact ⟨⟨⟨hk0, hkn⟩, hdk⟩, hdn, by rintro rfl; omega⟩
    · rintro ⟨⟨⟨hk0, hkn⟩, hdk⟩, hdn, hn⟩
      exact ⟨⟨hk0, hkn⟩, ⟨hdk, hdn⟩, (Nat.gcd_pos_of_pos_left n hk0).ne'⟩

open scoped ArithmeticFunction.zeta LSeries.notation in
open ArithmeticFunction LSeries in
/-- **`∑_n P(n)/nᵏ = ζ(k − 1)²/ζ(k)`**, `k ≥ 3`, for Pillai's `P(n) = ∑_{j ≤ n} gcd(j, n)`:
`P = φ ⍟ id`. -/
theorem tsum_sum_gcd_div_pow {k : ℕ} (hk : 3 ≤ k) :
    ∑' n : ℕ, (∑ j ∈ Finset.Ioc 0 n, Nat.gcd j n : ℕ) / (n : ℝ) ^ k =
      (∑' d : ℕ, 1 / (d : ℝ) ^ (k - 1)) ^ 2 / ∑' d : ℕ, 1 / (d : ℝ) ^ k := by
  have hx : (2 : ℝ) < ((k : ℂ)).re := by simp; exact_mod_cast (show 2 < k by omega)
  have hsφ : LSeriesSummable (fun n => ((Nat.totient n : ℕ) : ℂ)) k :=
    LSeriesSummable_of_le_const_mul_rpow hx ⟨1, fun n _ => by
      simp only [Complex.norm_natCast, one_mul]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      exact_mod_cast Nat.totient_le n⟩
  have hsid : LSeriesSummable (fun n => ((n : ℕ) : ℂ)) k :=
    LSeriesSummable_of_le_const_mul_rpow hx ⟨1, fun n _ => by
      simp only [Complex.norm_natCast, one_mul]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]⟩
  have h := LSeries_convolution' hsφ hsid
  have hconv : (fun n => ((Nat.totient n : ℕ) : ℂ)) ⍟ (fun n => ((n : ℕ) : ℂ)) =
      fun n => (((∑ j ∈ Finset.Ioc 0 n, Nat.gcd j n : ℕ) : ℝ) : ℂ) := by
    rw [LSeries.convolution_def]
    funext n
    rw [sum_gcd_eq_sum_divisors_totient, ← Nat.map_div_right_divisors, Finset.sum_map]
    push_cast
    rfl
  rw [hconv] at h
  have hP := LSeries_ofReal_natCast
    (f := fun n : ℕ => ((∑ j ∈ Finset.Ioc 0 n, Nat.gcd j n : ℕ) : ℝ)) (by simp) k
  have hφ : LSeries (fun n => ((Nat.totient n : ℕ) : ℂ)) k =
      ((∑' d : ℕ, (Nat.totient d : ℝ) / (d : ℝ) ^ k : ℝ) : ℂ) := by
    have := LSeries_ofReal_natCast (f := fun n : ℕ => (Nat.totient n : ℝ)) (by simp) k
    convert this using 2
  have hid : LSeries (fun n => ((n : ℕ) : ℂ)) k =
      ((∑' d : ℕ, (d : ℝ) / (d : ℝ) ^ k : ℝ) : ℂ) := by
    have := LSeries_ofReal_natCast (f := fun n : ℕ => (n : ℝ)) (by simp) k
    convert this using 2
  rw [hP, hφ, hid] at h
  have h' : (∑' n : ℕ, ((∑ j ∈ Finset.Ioc 0 n, Nat.gcd j n : ℕ) : ℝ) / (n : ℝ) ^ k) =
      (∑' d : ℕ, (Nat.totient d : ℝ) / (d : ℝ) ^ k) * (∑' d : ℕ, (d : ℝ) / (d : ℝ) ^ k) := by
    exact_mod_cast h
  rw [h', tsum_totient_div_pow hk, tsum_natCast_div_pow (by omega)]
  ring

open ArithmeticFunction Nat in
/-- **Mertens' first theorem**, `∑_{k ≤ n} Λ(k)/k = log n + O(1)`:
`|∑_{k ≤ n} Λ(k)/k − log n| ≤ log 4 + 4`, `n ≥ 1`, as `n ∑_{k ≤ n} Λ(k)/k = log n! + ∑ Λ(k){n/k}`,
`n log n − n ≤ log n! ≤ n log n` and `0 ≤ ∑ Λ(k){n/k} ≤ ψ(n) ≤ (log 4 + 4) n`. -/
theorem abs_sum_vonMangoldt_div_sub_log_le {n : ℕ} (hn : 0 < n) :
    |∑ k ∈ Finset.Ioc 0 n, vonMangoldt k / k - Real.log n| ≤ Real.log 4 + 4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsplit : ∀ k ∈ Finset.Ioc 0 n, vonMangoldt k / k * n =
      vonMangoldt k * ((n / k : ℕ) : ℝ) + vonMangoldt k * (((n % k : ℕ) : ℝ) / k) := fun k hk => by
    have hk : (k : ℝ) ≠ 0 := by simp at hk; exact_mod_cast hk.1.ne'
    have hdm : ((k * (n / k) + n % k : ℕ) : ℝ) = n := by exact_mod_cast Nat.div_add_mod n k
    push_cast at hdm
    rw [← hdm]
    field_simp
  have hkey : (∑ k ∈ Finset.Ioc 0 n, vonMangoldt k / k) * n =
      Real.log n ! + ∑ k ∈ Finset.Ioc 0 n, vonMangoldt k * (((n % k : ℕ) : ℝ) / k) := by
    rw [Finset.sum_mul, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      sum_vonMangoldt_mul_div]
  have hfr0 : 0 ≤ ∑ k ∈ Finset.Ioc 0 n, vonMangoldt k * (((n % k : ℕ) : ℝ) / k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg vonMangoldt_nonneg (by positivity)
  have hfr1 : ∑ k ∈ Finset.Ioc 0 n, vonMangoldt k * (((n % k : ℕ) : ℝ) / k) ≤
      (Real.log 4 + 4) * n := by
    have hψ := Chebyshev.psi_le_const_mul_self hn'.le
    rw [Chebyshev.psi, Nat.floor_natCast] at hψ
    refine le_trans (Finset.sum_le_sum fun k hk => ?_) hψ
    simp only [Finset.mem_Ioc] at hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk.1
    have hq1 : ((n % k : ℕ) : ℝ) / k ≤ 1 := by
      rw [div_le_one hk']; exact_mod_cast (Nat.mod_lt n hk.1).le
    calc vonMangoldt k * (((n % k : ℕ) : ℝ) / k) ≤ vonMangoldt k * 1 :=
          mul_le_mul_of_nonneg_left hq1 vonMangoldt_nonneg
      _ = vonMangoldt k := mul_one _
  have hfac1 : (n : ℝ) * Real.log n - n ≤ Real.log (n ! : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (n : ℝ) hn'.le n
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [div_le_iff₀ hf] at h
    have := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at this
    linarith
  have hfac2 : Real.log (n ! : ℝ) ≤ n * Real.log n := by
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [← Real.log_pow]
    exact Real.log_le_log hf (by exact_mod_cast Nat.factorial_le_pow n)
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  rw [abs_le]
  constructor
  · have : (Real.log n - 1) * n ≤ (∑ k ∈ Finset.Ioc 0 n, vonMangoldt k / k) * n := by
      rw [hkey]; nlinarith
    have := le_of_mul_le_mul_right this hn'
    linarith
  · have : (∑ k ∈ Finset.Ioc 0 n, vonMangoldt k / k) * n ≤
        (Real.log n + (Real.log 4 + 4)) * n := by
      rw [hkey]; nlinarith
    have := le_of_mul_le_mul_right this hn'
    linarith

open ArithmeticFunction in
/-- `∑_{k ≤ n} Λ(k)/k ~ log n`. -/
theorem tendsto_sum_vonMangoldt_div_div_log :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Ioc 0 n, vonMangoldt k / k) / Real.log n) atTop
      (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Ioc 0 n, vonMangoldt k / k - Real.log n) /
      Real.log n) atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => (Real.log 4 + 4) / Real.log n) atTop (𝓝 0) :=
      hlog.const_div_atTop _
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop 1, hlog.eventually_gt_atTop 0] with n hn hl
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl]
    exact div_le_div_of_nonneg_right (abs_sum_vonMangoldt_div_sub_log_le hn) hl.le
  have := h0.const_add 1
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0] with n hl
  field_simp
  ring

/-- `∑_d dᵃ/dᵏ = ∑_d 1/d^{k−a}`, `a < k`. -/
theorem tsum_pow_div_pow {a k : ℕ} (hak : a < k) :
    ∑' d : ℕ, (d : ℝ) ^ a / (d : ℝ) ^ k = ∑' d : ℕ, 1 / (d : ℝ) ^ (k - a) := by
  refine tsum_congr fun d => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [zero_pow (by omega : k ≠ 0), zero_pow (by omega : k - a ≠ 0)]
  · have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    obtain ⟨j, rfl⟩ : ∃ j, k = a + j := ⟨k - a, by omega⟩
    rw [Nat.add_sub_cancel_left, pow_add]
    field_simp

open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma LSeries.notation in
open ArithmeticFunction LSeries in
/-- **`∑_d σₐ(d)/dᵏ = ζ(k) ζ(k − a)`**, `k ≥ a + 2`: `σₐ = ζ ⍟ (·)ᵃ`. -/
theorem tsum_sigma_div_pow {a k : ℕ} (hk : a + 2 ≤ k) :
    ∑' d : ℕ, (σ a d : ℝ) / (d : ℝ) ^ k =
      (∑' d : ℕ, 1 / (d : ℝ) ^ k) * ∑' d : ℕ, 1 / (d : ℝ) ^ (k - a) := by
  have hk' : 1 < ((k : ℂ)).re := by simp; exact_mod_cast (show 1 < k by omega)
  have hx : ((a + 1 : ℕ) : ℝ) < ((k : ℂ)).re := by simp; exact_mod_cast (show a + 1 < k by omega)
  have hsz := LSeriesSummable_zeta_iff.mpr hk'
  have hsp : LSeriesSummable (fun n => ((n ^ a : ℕ) : ℂ)) k :=
    LSeriesSummable_of_le_const_mul_rpow hx ⟨1, fun n _ => by
      simp only [Complex.norm_natCast, one_mul]
      rw [show ((a + 1 : ℕ) : ℝ) - 1 = a by push_cast; ring, Real.rpow_natCast]
      push_cast; rfl⟩
  have h := LSeries_convolution' hsz hsp
  have hconv : (fun n => ((ζ n : ℕ) : ℂ)) ⍟ (fun n => ((n ^ a : ℕ) : ℂ)) =
      fun n => ((σ a n : ℕ) : ℂ) := by
    rw [LSeries.convolution_def]
    funext n
    rw [← Nat.map_div_right_divisors, Finset.sum_map, sigma_apply,
      ← Nat.sum_div_divisors n (fun d => d ^ a)]
    push_cast
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    show ((ζ d : ℕ) : ℂ) * ((n / d : ℕ) : ℂ) ^ a = _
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
  have hσ : LSeries (fun n => ((σ a n : ℕ) : ℂ)) k =
      ((∑' d : ℕ, (σ a d : ℝ) / (d : ℝ) ^ k : ℝ) : ℂ) := by
    have := LSeries_ofReal_natCast (f := fun n : ℕ => (σ a n : ℝ)) (by simp) k
    convert this using 2
  have hp : LSeries (fun n => ((n ^ a : ℕ) : ℂ)) k =
      ((∑' d : ℕ, (d : ℝ) ^ a / (d : ℝ) ^ k : ℝ) : ℂ) := by
    rw [LSeries_congr (g := fun n => (((if n = 0 then 0 else (n : ℝ) ^ a) : ℝ) : ℂ))
      (fun {n} hn => by simp [hn]) k,
      LSeries_ofReal_natCast (f := fun n : ℕ => if n = 0 then 0 else (n : ℝ) ^ a) (by simp) k]
    congr 1
    refine tsum_congr fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [zero_pow (by omega : k ≠ 0)]
    · simp [hd.ne']
  rw [hσ, hz, hp] at h
  have h' : (∑' d : ℕ, (σ a d : ℝ) / (d : ℝ) ^ k) =
      (∑' d : ℕ, 1 / (d : ℝ) ^ k) * (∑' d : ℕ, (d : ℝ) ^ a / (d : ℝ) ^ k) := by
    exact_mod_cast h
  rw [h', tsum_pow_div_pow (by omega)]

open scoped ArithmeticFunction.sigma in
/-- `∑_d σ₂(d)/d⁴ = ζ(4) ζ(2) = π⁶/540`. -/
theorem tsum_sigma_two_div_pow_four :
    ∑' d : ℕ, (σ 2 d : ℝ) / (d : ℝ) ^ 4 = π ^ 6 / 540 := by
  rw [tsum_sigma_div_pow le_rfl, show 4 - 2 = 2 from rfl, hasSum_zeta_two.tsum_eq,
    hasSum_zeta_four.tsum_eq]
  ring

/-- The gcd sum over the square by Pillai's function:
`∑_{a, b ≤ n} gcd(a, b) = 2 ∑_{m ≤ n} P(m) − n(n + 1)/2`, `P(m) = ∑_{k ≤ m} gcd(k, m)`, splitting
the square along its diagonal. -/
theorem sum_gcd_eq_two_mul_sum_pillai (n : ℕ) :
    ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 n, (Nat.gcd a b : ℝ) =
      2 * ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 m, (Nat.gcd k m : ℝ) - n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow : ∑ b ∈ Finset.Icc 1 n, (Nat.gcd (n + 1) b : ℝ) =
        ∑ k ∈ Finset.Icc 1 n, (Nat.gcd k (n + 1) : ℝ) :=
      Finset.sum_congr rfl fun b _ => by rw [Nat.gcd_comm]
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega)]
    simp only [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]
    rw [Finset.sum_add_distrib, ih, hrow, Nat.gcd_self]
    push_cast
    ring

/-- **The mean of Pillai's function**: `∑_{m ≤ n} P(m) ~ (3/π²) n² log n`,
`P(m) = ∑_{k ≤ m} gcd(k, m)`, from Cesàro's `∑_{a, b ≤ n} gcd(a, b) ~ (6/π²) n² log n`. -/
theorem tendsto_sum_pillai_div_sq_mul_log :
    Tendsto (fun n : ℕ => (∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 m, (Nat.gcd k m : ℝ)) /
      ((n : ℝ) ^ 2 * Real.log n)) atTop (𝓝 (3 / π ^ 2)) := by
  have hG := tendsto_sum_gcd_div_sq_mul_log
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => (n : ℝ) * (n + 1) / 2 / ((n : ℝ) ^ 2 * Real.log n)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) / 2) atTop (𝓝 ((1 + 0) / 2)) :=
      ((tendsto_one_div_atTop_nhds_zero_nat).const_add 1).div_const 2
    have h2 : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) := hlog.inv_tendsto_atTop
    have := h1.mul h2
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have := (hG.add hsmall).div_const 2
  rw [add_zero, show 6 / π ^ 2 / 2 = 3 / π ^ 2 by ring] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  rw [sum_gcd_eq_two_mul_sum_pillai]
  ring

/-- `P(m)/m = ∑_{d ∣ m} φ(d)/d` for Pillai's `P`, `m ≠ 0`. -/
theorem pillai_div_eq_sum {m : ℕ} (hm : m ≠ 0) :
    ((∑ k ∈ Finset.Ioc 0 m, Nat.gcd k m : ℕ) : ℝ) / m =
      ∑ d ∈ m.divisors, (Nat.totient d : ℝ) / d := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [sum_gcd_eq_sum_divisors_totient, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_mul, Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]
  field_simp

/-- **`∑_{m ≤ n} P(m)/m ~ (6/π²) n log n`** for Pillai's `P`: the sum is
`∑_{d ≤ n} (φ(d)/d) ⌊n/d⌋`, within `∑_{d ≤ n} φ(d)/d ≤ n` of `n ∑_{d ≤ n} φ(d)/d²`. -/
theorem tendsto_sum_pillai_div_div_mul_log :
    Tendsto (fun n : ℕ => (∑ m ∈ Finset.Ioc 0 n,
      ((∑ k ∈ Finset.Ioc 0 m, Nat.gcd k m : ℕ) : ℝ) / m) / (n * Real.log n)) atTop
        (𝓝 (6 / π ^ 2)) := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, T = fun n => ∑ d ∈ Finset.Ioc 0 n, (Nat.totient d : ℝ) / d ^ 2 :=
    ⟨_, rfl⟩
  have hTl : Tendsto (fun n : ℕ => T n / Real.log n) atTop (𝓝 (6 / π ^ 2)) := by
    have := tendsto_sum_totient_div_sq_div_log
    refine this.congr fun n => ?_
    rw [hT]
    rfl
  have hS : ∀ n : ℕ, ∑ m ∈ Finset.Ioc 0 n, ((∑ k ∈ Finset.Ioc 0 m, Nat.gcd k m : ℕ) : ℝ) / m =
      ∑ d ∈ Finset.Ioc 0 n, (Nat.totient d : ℝ) / d * ((n / d : ℕ) : ℝ) := fun n => by
    rw [Finset.sum_congr rfl fun m hm => pillai_div_eq_sum (by simp at hm; omega),
      sum_Ioc_sum_divisors]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [nsmul_eq_mul, mul_comm]
  have hup : ∀ n : ℕ, ∑ d ∈ Finset.Ioc 0 n, (Nat.totient d : ℝ) / d * ((n / d : ℕ) : ℝ) ≤
      n * T n := fun n => by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd' : (0 : ℝ) < d := by simp at hd; exact_mod_cast hd.1
    have h1 : ((n / d : ℕ) : ℝ) ≤ n / d := Nat.cast_div_le
    calc (Nat.totient d : ℝ) / d * ((n / d : ℕ) : ℝ) ≤ (Nat.totient d : ℝ) / d * (n / d) := by
          gcongr
      _ = n * ((Nat.totient d : ℝ) / d ^ 2) := by field_simp
  have hlo : ∀ n : ℕ, n * T n - n ≤
      ∑ d ∈ Finset.Ioc 0 n, (Nat.totient d : ℝ) / d * ((n / d : ℕ) : ℝ) := fun n => by
    have hφ : ∑ d ∈ Finset.Ioc 0 n, (Nat.totient d : ℝ) / d ≤ n := by
      calc ∑ d ∈ Finset.Ioc 0 n, (Nat.totient d : ℝ) / d ≤ ∑ d ∈ Finset.Ioc 0 n, (1 : ℝ) :=
            Finset.sum_le_sum fun d hd => by
              have hd' : (0 : ℝ) < d := by simp at hd; exact_mod_cast hd.1
              rw [div_le_one hd']; exact_mod_cast Nat.totient_le d
        _ = n := by simp
    have hterm : ∀ d ∈ Finset.Ioc 0 n, n * ((Nat.totient d : ℝ) / d ^ 2) - (Nat.totient d : ℝ) / d ≤
        (Nat.totient d : ℝ) / d * ((n / d : ℕ) : ℝ) := fun d hd => by
      have hd0 : 0 < d := by simp at hd; exact hd.1
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
      have h1 : (n : ℝ) / d - 1 ≤ ((n / d : ℕ) : ℝ) := by
        have hlt := Nat.lt_div_mul_add (a := n) hd0
        have : (n : ℝ) < ((n / d : ℕ) : ℝ) * d + d := by exact_mod_cast hlt
        rw [div_sub_one hd'.ne', div_le_iff₀ hd']
        linarith
      calc n * ((Nat.totient d : ℝ) / d ^ 2) - (Nat.totient d : ℝ) / d =
          (Nat.totient d : ℝ) / d * (n / d - 1) := by field_simp
        _ ≤ _ := by gcongr
    have := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    rw [hT]
    linarith
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun n : ℕ => T n / Real.log n - 1 / Real.log n) atTop (𝓝 (6 / π ^ 2)) := by
    have := hTl.sub hlog.inv_tendsto_atTop
    rw [sub_zero] at this
    simpa [one_div] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hTl ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, hlog.eventually_gt_atTop 0] with n hn hl
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hS, le_div_iff₀ (by positivity)]
    have := hlo n
    calc (T n / Real.log n - 1 / Real.log n) * (n * Real.log n) = n * T n - n := by
          field_simp
      _ ≤ _ := this
  · filter_upwards [eventually_gt_atTop 0, hlog.eventually_gt_atTop 0] with n hn hl
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [hS, div_le_iff₀ (by positivity)]
    calc _ ≤ n * T n := hup n
      _ = T n / Real.log n * (n * Real.log n) := by field_simp

/-- **Nicomachus**: `∑_{i ≤ a} (i + 1)³ = ((a + 1)(a + 2)/2)²`, here as
`4 ∑_{i ≤ a} (i + 1)³ = ((a + 1)(a + 2))²`. -/
theorem four_mul_sum_range_succ_pow_three (a : ℕ) :
    4 * ∑ i ∈ Finset.range (a + 1), (i + 1) ^ 3 = ((a + 1) * (a + 2)) ^ 2 := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma in
open ArithmeticFunction in
/-- **Liouville's identity** `∑_{d ∣ n} τ(d)³ = (∑_{d ∣ n} τ(d))²`: both sides are
multiplicative, and at `pᵃ` they are `∑_{i ≤ a} (i + 1)³` and `((a + 1)(a + 2)/2)²`, equal by
Nicomachus. -/
theorem sum_divisors_card_divisors_pow_three (n : ℕ) :
    ∑ d ∈ n.divisors, d.divisors.card ^ 3 = (∑ d ∈ n.divisors, d.divisors.card) ^ 2 := by
  have hf : IsMultiplicative ((σ 0).ppow 3 * ζ) :=
    (isMultiplicative_sigma.ppow).mul isMultiplicative_zeta
  have hg : IsMultiplicative ((σ 0 * ζ).ppow 2) :=
    (isMultiplicative_sigma.mul isMultiplicative_zeta).ppow
  have hfa : ∀ m, ((σ 0).ppow 3 * ζ) m = ∑ d ∈ m.divisors, d.divisors.card ^ 3 := fun m => by
    rw [mul_zeta_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ppow_apply (by norm_num), sigma_zero_apply]
  have hga : ∀ m, ((σ 0 * ζ).ppow 2) m = (∑ d ∈ m.divisors, d.divisors.card) ^ 2 := fun m => by
    rw [ppow_apply (by norm_num), mul_zeta_apply]
    simp only [sigma_zero_apply]
  have h : (σ 0).ppow 3 * ζ = (σ 0 * ζ).ppow 2 := by
    refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ hf _ hg).2 fun p i hp => ?_
    rw [hfa, hga, Nat.sum_divisors_prime_pow hp, Nat.sum_divisors_prime_pow hp]
    simp only [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    have h4 := four_mul_sum_range_succ_pow_three i
    have hs : 2 * ∑ j ∈ Finset.range (i + 1), (j + 1) = (i + 1) * (i + 2) := by
      clear h4
      induction i with
      | zero => simp
      | succ a ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    have : 4 * (∑ j ∈ Finset.range (i + 1), (j + 1)) ^ 2 = ((i + 1) * (i + 2)) ^ 2 := by
      rw [← hs]; ring
    omega
  rw [← hfa, ← hga, h]

/-- `gcd(a, n) = ∑_{d ∣ n, d ∣ a} φ(d)`, `n ≠ 0`. -/
theorem gcd_eq_sum_divisors_totient_ite {n : ℕ} (hn : n ≠ 0) (a : ℕ) :
    Nat.gcd a n = ∑ d ∈ n.divisors, if d ∣ a then Nat.totient d else 0 := by
  classical
  rw [← Finset.sum_filter, ← Nat.sum_totient (Nat.gcd a n)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨hda, hdn⟩, -⟩; exact ⟨⟨hdn, hn⟩, hda⟩
  · rintro ⟨⟨hdn, -⟩, hda⟩
    exact ⟨⟨hda, hdn⟩, (Nat.gcd_pos_of_pos_right a (Nat.pos_of_ne_zero hn)).ne'⟩

/-- The units `u ≡ 1 (mod d)` of `ℤ/n`, `d ∣ n`, are `φ(n)/φ(d)` in number: they are the kernel
of the surjection `(ℤ/n)ˣ → (ℤ/d)ˣ`. -/
theorem card_units_dvd_sub_one_mul_totient {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    (Finset.univ.filter fun u : (ZMod n)ˣ => d ∣ ((u : ZMod n) - 1).val).card * Nat.totient d =
      Nat.totient n := by
  classical
  have : NeZero d := ⟨fun h => NeZero.ne n (Nat.eq_zero_of_zero_dvd (h ▸ hd))⟩
  have hker : ∀ u : (ZMod n)ˣ, d ∣ ((u : ZMod n) - 1).val ↔ u ∈ (ZMod.unitsMap hd).ker := by
    intro u
    rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val, Units.val_one,
      ← ZMod.natCast_eq_zero_iff, ZMod.natCast_val, ← ZMod.castHom_apply (h := hd),
      ← ZMod.castHom_apply (h := hd), map_sub, map_one, sub_eq_zero]
  have hcard : (Finset.univ.filter fun u : (ZMod n)ˣ => d ∣ ((u : ZMod n) - 1).val).card =
      Nat.card (ZMod.unitsMap hd).ker := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight hker)
  have h := Subgroup.card_mul_index (ZMod.unitsMap hd).ker
  have e1 : Nat.card (ZMod d)ˣ = Nat.totient d := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have e2 : Nat.card (ZMod n)ˣ = Nat.totient n := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 (ZMod.unitsMap_surjective hd),
    Subgroup.card_top, e1, e2] at h
  rw [hcard, h]

/-- **Menon's identity** `∑_{u ∈ (ℤ/n)ˣ} gcd(u − 1, n) = φ(n) τ(n)`: by
`gcd(a, n) = ∑_{d ∣ n, d ∣ a} φ(d)` the sum is `∑_{d ∣ n} φ(d) #{u ≡ 1 (mod d)}`, that is
`∑_{d ∣ n} φ(n)`. -/
theorem sum_units_gcd_sub_one {n : ℕ} [NeZero n] :
    ∑ u : (ZMod n)ˣ, Nat.gcd ((u : ZMod n) - 1).val n = Nat.totient n * n.divisors.card := by
  classical
  simp_rw [gcd_eq_sum_divisors_totient_ite (NeZero.ne n)]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
    card_units_dvd_sub_one_mul_totient (Nat.dvd_of_mem_divisors hd)]

/-- The divisibility matrix `[k ∣ i]` on `{1, …, n}`. -/
def divisibilityMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => if (k : ℕ) + 1 ∣ (i : ℕ) + 1 then 1 else 0

theorem det_divisibilityMatrix (n : ℕ) : (divisibilityMatrix n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [divisibilityMatrix]
  · intro i k hik
    simp only [OrderDual.toDual_lt_toDual] at hik
    have : ¬ ((k : ℕ) + 1 ∣ (i : ℕ) + 1) := fun h => by
      have := Nat.le_of_dvd (by omega) h
      have : (i : ℕ) < k := hik
      omega
    simp [divisibilityMatrix, this]

/-- `gcd(a, b) = ∑_{k < n} [k + 1 ∣ a][k + 1 ∣ b] φ(k + 1)` for `1 ≤ a ≤ n`. -/
theorem gcd_eq_sum_range_totient {n a : ℕ} (b : ℕ) (ha : 0 < a) (han : a ≤ n) :
    (Nat.gcd a b : ℤ) = ∑ k ∈ Finset.range n,
      if k + 1 ∣ a ∧ k + 1 ∣ b then (Nat.totient (k + 1) : ℤ) else 0 := by
  classical
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  rw [← Nat.sum_totient (Nat.gcd a b), Nat.cast_sum, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun d => d - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Nat.mem_divisors, Nat.dvd_gcd_iff] at hd
    have hd0 := Nat.pos_of_dvd_of_pos hd.1.1 ha
    have := Nat.le_of_dvd ha hd.1.1
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel hd0]; exact hd.1
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨hk.2, hg.ne'⟩
  · intro d hd
    simp only [Nat.mem_divisors] at hd
    have := Nat.pos_of_dvd_of_pos hd.1 hg
    omega
  · intro k _; simp
  · intro d hd
    simp only [Nat.mem_divisors] at hd
    have := Nat.pos_of_dvd_of_pos hd.1 hg
    rw [Nat.sub_add_cancel this]

/-- **Smith's determinant** `det (gcd(i, j))_{1 ≤ i, j ≤ n} = φ(1) φ(2) ⋯ φ(n)`: the gcd matrix is
`A diag(φ) Aᵀ` for the unitriangular divisibility matrix `A = ([k ∣ i])`, by
`gcd(i, j) = ∑_{k ∣ i, k ∣ j} φ(k)`. -/
theorem det_gcd_matrix (n : ℕ) :
    (Matrix.of fun i j : Fin n => (Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) : ℤ)).det =
      ∏ k : Fin n, (Nat.totient ((k : ℕ) + 1) : ℤ) := by
  classical
  have h : (Matrix.of fun i j : Fin n => (Nat.gcd ((i : ℕ) + 1) ((j : ℕ) + 1) : ℤ)) =
      divisibilityMatrix n * Matrix.diagonal (fun k : Fin n => (Nat.totient ((k : ℕ) + 1) : ℤ)) *
        (divisibilityMatrix n).transpose := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply, gcd_eq_sum_range_totient _ (by omega) i.isLt,
      ← Fin.sum_univ_eq_sum_range (fun k => if k + 1 ∣ (i : ℕ) + 1 ∧ k + 1 ∣ (j : ℕ) + 1 then
        (Nat.totient (k + 1) : ℤ) else 0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    simp only [divisibilityMatrix, Matrix.of_apply]
    split_ifs <;> simp_all
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_divisibilityMatrix,
    Matrix.det_diagonal]
  ring

/-- **The sum of the residues prime to `n`**: `2 ∑_{k < n, gcd(k, n) = 1} k = n φ(n)`, `n ≥ 2`,
pairing `k` with `n − k`. -/
theorem two_mul_sum_coprime (n : ℕ) (hn : 2 ≤ n) :
    2 * ∑ k ∈ Finset.range n with n.Coprime k, k = n * Nat.totient n := by
  classical
  have hpos : ∀ k ∈ (Finset.range n).filter (n.Coprime ·), 0 < k := fun k hk => by
    simp only [Finset.mem_filter] at hk
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, Nat.coprime_zero_right] at hk
    omega
  have hrefl : ∑ k ∈ Finset.range n with n.Coprime k, k =
      ∑ k ∈ Finset.range n with n.Coprime k, (n - k) := by
    refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have h0 := hpos k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      refine ⟨by omega, ?_⟩
      rw [Nat.coprime_comm, Nat.coprime_self_sub_left hk.1.le, Nat.coprime_comm]
      exact hk.2
    · intro k hk
      have h0 := hpos k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      refine ⟨by omega, ?_⟩
      rw [Nat.coprime_comm, Nat.coprime_self_sub_left hk.1.le, Nat.coprime_comm]
      exact hk.2
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      omega
  have hsum : ∑ k ∈ Finset.range n with n.Coprime k, k +
      ∑ k ∈ Finset.range n with n.Coprime k, (n - k) = n * Nat.totient n := by
    rw [← Finset.sum_add_distrib, Nat.totient, Finset.sum_congr rfl fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact Nat.add_sub_cancel' hk.1.le, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- The residues `k < n` grouped by the reduced denominator `d = n/gcd(k, n)` of `k/n`:
`∑_{k < n} f(k) = ∑_{d ∣ n} ∑_{j < d, gcd(j, d) = 1} f(j n/d)`, `n ≠ 0`. -/
theorem sum_range_eq_sum_divisors_coprime {M : Type*} [AddCommMonoid M] (f : ℕ → M) {n : ℕ}
    (hn : n ≠ 0) :
    ∑ k ∈ Finset.range n, f k =
      ∑ d ∈ n.divisors, ∑ j ∈ Finset.range d with d.Coprime j, f (j * (n / d)) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => n / Nat.gcd k n) (t := n.divisors)]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hdn := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    obtain ⟨e, he⟩ := hdn
    have he0 : 0 < e := Nat.pos_of_ne_zero fun h => hn (by rw [he, h, mul_zero])
    have hne : n / d = e := by rw [he, Nat.mul_div_cancel_left _ hd0]
    have hgcd : ∀ k, n / Nat.gcd k n = d → Nat.gcd k n = e := fun k hk => by
      have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_right k n)
      rw [hk] at h1
      exact Nat.eq_of_mul_eq_mul_left hd0 (h1.trans he)
    rw [hne]
    refine Finset.sum_nbij' (fun k => k / e) (fun j => j * e) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      have hg := hgcd k hk.2
      have hek : e ∣ k := hg ▸ Nat.gcd_dvd_left k n
      obtain ⟨j, rfl⟩ := hek
      rw [Nat.mul_div_cancel_left _ he0]
      refine ⟨by nlinarith [hk.1], ?_⟩
      rw [he, mul_comm d e, Nat.gcd_mul_left] at hg
      have : Nat.gcd j d = 1 := by nlinarith [Nat.gcd_pos_of_pos_right j hd0]
      rw [Nat.coprime_comm]; exact this
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨by rw [he]; nlinarith [hj.1], ?_⟩
      rw [he, mul_comm d e, mul_comm j e, Nat.gcd_mul_left, Nat.coprime_comm.1 hj.2, mul_one,
        Nat.mul_div_cancel_left _ he0]
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hg := hgcd k hk.2
      exact Nat.div_mul_cancel (hg ▸ Nat.gcd_dvd_left k n)
    · intro j _
      exact Nat.mul_div_cancel j he0
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hg := hgcd k hk.2
      rw [Nat.div_mul_cancel (hg ▸ Nat.gcd_dvd_left k n)]
  · intro k _
    exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k n), hn⟩

/-- **The sum of the `n`-th roots of unity, raised to the `m`-th power**:
`∑_{k < n} e^{2πi km/n} = n [n ∣ m]`, `n ≠ 0`. -/
theorem sum_range_exp_two_pi_mul (n m : ℕ) (hn : n ≠ 0) :
    ∑ k ∈ Finset.range n, exp (2 * π * I * (k * m / n)) = if n ∣ m then (n : ℂ) else 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  obtain ⟨z, hz⟩ : ∃ z, z = exp (2 * π * I * (m / n)) := ⟨_, rfl⟩
  have hk : ∀ k : ℕ, exp (2 * π * I * (k * m / n)) = z ^ k := fun k => by
    rw [hz, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hk]
  split_ifs with hdvd
  · obtain ⟨t, rfl⟩ := hdvd
    have : z = 1 := by
      rw [hz, Complex.exp_eq_one_iff]
      exact ⟨t, by push_cast; field_simp⟩
    simp [this]
  · have hz1 : z ≠ 1 := fun h => by
      rw [hz, Complex.exp_eq_one_iff] at h
      obtain ⟨t, ht⟩ := h
      have h2 : (m : ℂ) = t * n := by
        have hpi : (2 * π * I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        field_simp at ht
        linear_combination ht
      have h3 : (m : ℤ) = t * n := by exact_mod_cast h2
      apply hdvd
      have : (n : ℤ) ∣ m := ⟨t, by rw [h3]; ring⟩
      exact_mod_cast this
    have hzn : z ^ n = 1 := by
      rw [hz, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨m, by push_cast; field_simp⟩
    rw [geom_sum_eq hz1, hzn, sub_self, zero_div]

/-- The **Ramanujan sum** `cₙ(m) = ∑_{j < n, gcd(j, n) = 1} e^{2πi jm/n}`. -/
def ramanujanSum (n m : ℕ) : ℂ :=
  ∑ j ∈ Finset.range n with n.Coprime j, exp (2 * π * I * (j * m / n))

/-- `∑_{d ∣ n} c_d(m) = n [n ∣ m]`, `n ≠ 0`. -/
theorem sum_divisors_ramanujanSum (n m : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, ramanujanSum d m = if n ∣ m then (n : ℂ) else 0 := by
  rw [← sum_range_exp_two_pi_mul n m hn,
    sum_range_eq_sum_divisors_coprime (fun k => exp (2 * π * I * (k * m / n))) hn]
  refine Finset.sum_congr rfl fun d hd => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdn := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  congr 1
  rw [Nat.cast_mul, Nat.cast_div hdn hd0]
  field_simp

open scoped ArithmeticFunction.Moebius in
/-- **Ramanujan's sums**: `cₙ(m) = ∑_{d ∣ gcd(m, n)} μ(n/d) d`, `n ≠ 0`, by Möbius inversion of
`∑_{d ∣ n} c_d(m) = n [n ∣ m]`. -/
theorem ramanujanSum_eq (n m : ℕ) (hn : n ≠ 0) :
    ramanujanSum n m = ∑ d ∈ n.divisors with d ∣ m, (μ (n / d) : ℂ) * d := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => ramanujanSum n m) (g := fun n => if n ∣ m then (n : ℂ) else 0)).1
    (fun n hn => sum_divisors_ramanujanSum n m hn.ne') n (Nat.pos_of_ne_zero hn)
  rw [← h, Nat.sum_divisorsAntidiagonal' (fun a b => (μ a : ℂ) * if b ∣ m then (b : ℂ) else 0),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

open scoped ArithmeticFunction.Moebius in
/-- **The sum of the primitive `n`-th roots of unity is `μ(n)`**: `cₙ(1) = μ(n)`, `n ≠ 0`. -/
theorem ramanujanSum_one (n : ℕ) (hn : n ≠ 0) : ramanujanSum n 1 = μ n := by
  rw [ramanujanSum_eq n 1 hn]
  have : n.divisors.filter (· ∣ 1) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_one, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨⟨one_dvd n, hn⟩, rfl⟩
  rw [this, Finset.sum_singleton, Nat.div_one, Nat.cast_one, mul_one]

/-- **`τ(n) ≤ 2√n`**: the divisors `d` with `d² > n` are the `n/e` for the divisors `e` with
`e² ≤ n`, and these are at most `⌊√n⌋`. -/
theorem card_divisors_le_two_mul_sqrt (n : ℕ) : n.divisors.card ≤ 2 * Nat.sqrt n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hsplit := Finset.card_filter_add_card_filter_not (s := n.divisors) (fun d => d * d ≤ n)
  have hA : (n.divisors.filter fun d => d * d ≤ n).card ≤ Nat.sqrt n := by
    calc (n.divisors.filter fun d => d * d ≤ n).card ≤ (Finset.Ioc 0 (Nat.sqrt n)).card := by
          refine Finset.card_le_card fun d hd => ?_
          simp only [Finset.mem_filter, Nat.mem_divisors] at hd
          simp only [Finset.mem_Ioc]
          exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 hn, Nat.le_sqrt.2 hd.2⟩
      _ = Nat.sqrt n := by simp
  have hB : (n.divisors.filter fun d => ¬ d * d ≤ n).card ≤
      (n.divisors.filter fun d => d * d ≤ n).card := by
    refine Finset.card_le_card_of_injOn (fun d => n / d) ?_ ?_
    · intro d hd
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors]
      obtain ⟨⟨⟨e, he⟩, -⟩, hlt⟩ := hd
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
      rw [he, Nat.mul_div_cancel_left _ hd0]
      refine ⟨⟨Dvd.intro_left d rfl, by rw [← he]; omega⟩, ?_⟩
      rw [he] at hlt
      have : e < d := by
        by_contra h
        exact hlt (Nat.mul_le_mul_left d (not_lt.1 h))
      exact Nat.mul_le_mul_right e this.le
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at ha hb
      exact (Nat.div_eq_iff_eq_of_dvd_dvd hn.ne' ha.1.1 hb.1.1).1 hab
  omega

open ArithmeticFunction in
open scoped ArithmeticFunction.sigma in
/-- **`σ(n) ≤ n (1 + log n)`**: `σ(n)/n = ∑_{d ∣ n} 1/d ≤ Hₙ ≤ 1 + log n`. -/
theorem sigma_one_le_mul_one_add_log {n : ℕ} (hn : 0 < n) :
    (σ 1 n : ℝ) ≤ n * (1 + Real.log n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := sigma_one_div_eq_sum_divisors hn
  have hH : ∑ d ∈ n.divisors, 1 / (d : ℝ) ≤ harmonic n := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp only [one_div]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun _ _ _ => by positivity
    simp only [Nat.mem_divisors] at hd
    simp only [Finset.mem_Icc]
    exact ⟨Nat.pos_of_dvd_of_pos hd.1 hn, Nat.le_of_dvd hn hd.1⟩
  have h2 := harmonic_le_one_add_log n
  rw [← div_le_iff₀' hn', h]
  linarith

/-- `n ≤ φ(n)²` for odd `n`: `pᵏ ≤ (p^{k−1}(p − 1))²` for odd primes `p`, as `p ≤ (p − 1)²`. -/
theorem le_totient_sq_of_odd {n : ℕ} (hn : Odd n) : n ≤ Nat.totient n ^ 2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact absurd hn (by decide)
  | prime_pow p k hp =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.2 hn ((Nat.even_pow' hk.ne').2 even_two)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp, mul_pow, ← pow_mul, pow_succ]
    have h1 : p ≤ (p - 1) ^ 2 := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
      rw [show q + 3 - 1 = q + 2 by omega]; nlinarith
    have h2 : p ^ j ≤ p ^ (j * 2) := Nat.pow_le_pow_right hp.pos (by omega)
    exact Nat.mul_le_mul h2 h1
  | coprime a b ha hb hab iha ihb =>
    have hodd := Nat.odd_mul.1 hn
    rw [Nat.totient_mul hab, mul_pow]
    exact Nat.mul_le_mul (iha hodd.1) (ihb hodd.2)

/-- **`φ(n) ≥ √(n/2)`**, here as `n ≤ 2 φ(n)²`: for `n = 2ᵃ m`, `m` odd, `m ≤ φ(m)²` and
`2ᵃ ≤ 2 (2^{a−1})²`. -/
theorem le_two_mul_totient_sq (n : ℕ) : n ≤ 2 * Nat.totient n ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hcop : Nat.Coprime (2 ^ a) m :=
    Nat.Coprime.pow_left a ((Nat.coprime_two_left).2 hm)
  rw [Nat.totient_mul hcop, mul_pow]
  have h2 : 2 ^ a ≤ 2 * Nat.totient (2 ^ a) ^ 2 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ Nat.prime_two, show 2 - 1 = 1 from rfl, mul_one, ← pow_mul,
      pow_succ]
    have : 2 ^ j ≤ 2 ^ (j * 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hm' := le_totient_sq_of_odd hm
  calc 2 ^ a * m ≤ (2 * Nat.totient (2 ^ a) ^ 2) * Nat.totient m ^ 2 := Nat.mul_le_mul h2 hm'
    _ = _ := by ring

/-- `√(n/2) ≤ φ(n)`. -/
theorem sqrt_div_two_le_totient (n : ℕ) : Real.sqrt (n / 2) ≤ Nat.totient n := by
  rw [Real.sqrt_le_left (by positivity)]
  have : (n : ℝ) ≤ 2 * (Nat.totient n : ℝ) ^ 2 := by exact_mod_cast le_two_mul_totient_sq n
  linarith

/-- **`n/φ(n) = ∑_{d ∣ n} μ²(d)/φ(d)`**: both sides are multiplicative, and at `pᵃ`,
`a ≥ 1`, both are `p/(p − 1) = 1 + 1/(p − 1)`. -/
theorem div_totient_eq_sum_divisors (n : ℕ) :
    (n : ℝ) / Nat.totient n =
      ∑ d ∈ n.divisors, (if Squarefree d then (1 : ℝ) else 0) / Nat.totient d := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : ArithmeticFunction ℝ,
      F = ⟨fun n => (n : ℝ) / Nat.totient n, by simp⟩ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ArithmeticFunction ℝ,
      G = ⟨fun n => (if Squarefree n then (1 : ℝ) else 0) / Nat.totient n, by simp⟩ := ⟨_, rfl⟩
  have hFa : ∀ n, F n = (n : ℝ) / Nat.totient n := fun n => by rw [hF]; rfl
  have hGa : ∀ n, G n = (if Squarefree n then (1 : ℝ) else 0) / Nat.totient n := fun n => by
    rw [hG]; rfl
  have hFm : F.IsMultiplicative := by
    refine ⟨by rw [hFa]; simp, fun {m n} hmn => ?_⟩
    rw [hFa, hFa, hFa, Nat.totient_mul hmn]
    push_cast
    rw [mul_div_mul_comm]
  have hGm : G.IsMultiplicative := by
    refine ⟨by rw [hGa]; simp, fun {m n} hmn => ?_⟩
    rw [hGa, hGa, hGa, Nat.totient_mul hmn]
    simp only [Nat.squarefree_mul hmn]
    push_cast
    rw [div_mul_div_comm]
    congr 1
    by_cases h1 : Squarefree m <;> by_cases h2 : Squarefree n <;> simp [h1, h2]
  have hGz := hGm.mul (ArithmeticFunction.isMultiplicative_zeta.natCast (R := ℝ))
  have heq : F = G * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
    refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hFm _ hGz).2
      fun p i hp => ?_
    rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, hFa]
    simp_rw [hGa]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hterm : ∀ j ∈ Finset.range (i + 1), (if Squarefree (p ^ j) then (1 : ℝ) else 0) /
        Nat.totient (p ^ j) =
          if j = 0 then (1 : ℝ) else if j = 1 then 1 / ((p : ℝ) - 1) else 0 := by
      intro j _
      rcases Nat.lt_trichotomy j 1 with hj | rfl | hj
      · obtain rfl : j = 0 := by omega
        simp
      · simp [hp.squarefree, Nat.totient_prime hp, Nat.cast_sub hp.one_le]
      · have : ¬ Squarefree (p ^ j) := by
          rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]; omega
        simp [this, show j ≠ 0 by omega, show j ≠ 1 by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_ite]
    have h0 : (Finset.range (i + 1)).filter (· = 0) = {0} := by
      ext j; simp
    have h1 : ((Finset.range (i + 1)).filter (¬ · = 0)).filter (· = 1) = {1} := by
      ext j; simp; omega
    simp only [h0, h1, Finset.sum_const_zero, Finset.sum_singleton]
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp]
    push_cast
    rw [Nat.cast_sub hp.one_le, pow_succ]
    have h3 : (p : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by linarith)
    have h4 : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [div_eq_iff (mul_ne_zero h3 (by push_cast; exact h4))]
    push_cast
    field_simp
    ring
  have := congrArg (fun f : ArithmeticFunction ℝ => f n) heq
  simp only [hFa, ArithmeticFunction.coe_mul_zeta_apply, hGa] at this
  exact this

/-- `μ²(d)/(d φ(d)) ≤ √2/d^{3/2}`, by `φ(d) ≥ √(d/2)`. -/
theorem squarefree_div_mul_totient_le (d : ℕ) :
    (if Squarefree d then (1 : ℝ) else 0) / Nat.totient d / d ≤
      Real.sqrt 2 / (d : ℝ) ^ (3 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hφ : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.2 hd
  have hs : Real.sqrt d ≤ Real.sqrt 2 * Nat.totient d := by
    have h := sqrt_div_two_le_totient d
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ (by positivity)] at h
    linarith
  have h32 : (d : ℝ) ^ (3 / 2 : ℝ) = d * Real.sqrt d := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd', Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h1 : (if Squarefree d then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have h0 : 0 ≤ (if Squarefree d then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  rw [h32, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (if Squarefree d then (1 : ℝ) else 0) * (d * Real.sqrt d) ≤ 1 * (d * Real.sqrt d) := by
        gcongr
    _ = d * Real.sqrt d := one_mul _
    _ ≤ d * (Real.sqrt 2 * Nat.totient d) := by gcongr
    _ = Real.sqrt 2 * (Nat.totient d * d) := by ring

/-- **The mean of `n/φ(n)`**: `(1/n) ∑_{k ≤ n} k/φ(k) → ∑_d μ²(d)/(d φ(d))`, the sum being
`∑_{d ≤ n} (μ²(d)/φ(d)) ⌊n/d⌋`, by dominated convergence with the bound `√2/d^{3/2}`. -/
theorem tendsto_sum_div_totient_div :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Ioc 0 n, (k : ℝ) / Nat.totient k) / n) atTop
      (𝓝 (∑' d : ℕ, (if Squarefree d then (1 : ℝ) else 0) / Nat.totient d / d)) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun d => (if Squarefree d then (1 : ℝ) else 0) /
      Nat.totient d := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℕ → ℝ, F = fun n d => g d * (((n / d : ℕ) : ℝ) / n) :=
    ⟨_, rfl⟩
  have hF : ∀ n : ℕ, (∑ k ∈ Finset.Ioc 0 n, (k : ℝ) / Nat.totient k) / n = ∑' d, F n d :=
    fun n => by
      rw [Finset.sum_congr rfl fun k _ => div_totient_eq_sum_divisors k]
      rw [show (∑ k ∈ Finset.Ioc 0 n, ∑ d ∈ k.divisors,
        (if Squarefree d then (1 : ℝ) else 0) / Nat.totient d) =
          ∑ k ∈ Finset.Ioc 0 n, ∑ d ∈ k.divisors, g d by rw [hg]]
      rw [sum_Ioc_sum_divisors, Finset.sum_div, tsum_eq_sum (s := Finset.Ioc 0 n)]
      · refine Finset.sum_congr rfl fun d _ => ?_
        rw [hFdef, nsmul_eq_mul]; ring
      · intro d hd
        rw [hFdef]
        rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hd
        rcases hd with h | h
        · have : d = 0 := by omega
          simp [this, hg]
        · simp [Nat.div_eq_of_lt h]
  simp_rw [hF]
  have hlim : ∀ d : ℕ, (if Squarefree d then (1 : ℝ) else 0) / Nat.totient d / d =
      g d * (1 / d) := fun d => by rw [hg]; ring
  simp_rw [hlim]
  have hsum : Summable fun d : ℕ => Real.sqrt 2 / (d : ℝ) ^ (3 / 2 : ℝ) := by
    simpa [div_eq_mul_inv] using
      (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2)).mul_left (Real.sqrt 2)
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun d : ℕ => Real.sqrt 2 / (d : ℝ) ^ (3 / 2 : ℝ)) hsum
    (fun d => by rw [hFdef]; exact (tendsto_natDiv_div_self d).const_mul _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn d
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hg0 : 0 ≤ g d := by rw [hg]; dsimp only; split_ifs <;> positivity
  have hq0 : 0 ≤ ((n / d : ℕ) : ℝ) / n := by positivity
  have hq : ((n / d : ℕ) : ℝ) / n ≤ 1 / d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [div_le_div_iff₀ hn' hd', one_mul]
    exact_mod_cast Nat.div_mul_le_self n d
  rw [hFdef, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg0 hq0)]
  calc g d * (((n / d : ℕ) : ℝ) / n) ≤ g d * (1 / d) := by gcongr
    _ = (if Squarefree d then (1 : ℝ) else 0) / Nat.totient d / d := by rw [hg]; ring
    _ ≤ _ := squarefree_div_mul_totient_le d

/-- **The lcm sum**: `2 ∑_{k ≤ n} lcm(k, n) = n (1 + ∑_{d ∣ n} d φ(d))`, `n ≥ 1`: grouping the
`k < n` by the reduced denominator `d` of `k/n`, `k = j n/d` with `gcd(j, d) = 1` has
`lcm(k, n) = j n`, and the `j < d` prime to `d` add up to `d φ(d)/2` for `d ≥ 2`. -/
theorem two_mul_sum_lcm {n : ℕ} (hn : 0 < n) :
    2 * ∑ k ∈ Finset.Ioc 0 n, Nat.lcm k n = n * (1 + ∑ d ∈ n.divisors, d * Nat.totient d) := by
  have hrange : ∑ k ∈ Finset.Ioc 0 n, Nat.lcm k n = ∑ k ∈ Finset.range n, Nat.lcm k n + n := by
    have h : ∀ m, ∑ k ∈ Finset.Ioc 0 m, Nat.lcm k n = ∑ k ∈ Finset.range (m + 1), Nat.lcm k n :=
      fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_range_succ _ (m + 1)]
    rw [h, Finset.sum_range_succ, Nat.lcm_self]
  have hgroup := sum_range_eq_sum_divisors_coprime (fun k => Nat.lcm k n) hn.ne'
  have hterm : ∀ d ∈ n.divisors, ∑ j ∈ Finset.range d with d.Coprime j, Nat.lcm (j * (n / d)) n =
      n * ∑ j ∈ Finset.range d with d.Coprime j, j := fun d hd => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter] at hj
    obtain ⟨e, he⟩ := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hne : n / d = e := by rw [he, Nat.mul_div_cancel_left _ hd0]
    rw [hne, he, mul_comm d e, mul_comm j e, Nat.lcm_mul_left,
      Nat.Coprime.lcm_eq_mul (Nat.coprime_comm.1 hj.2)]
    ring
  have hS : ∀ d ∈ n.divisors, 2 * (n * ∑ j ∈ Finset.range d with d.Coprime j, j) +
      (if d = 1 then n else 0) = n * (d * Nat.totient d) := fun d hd => by
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rcases Nat.lt_or_ge d 2 with h | h
    · obtain rfl : d = 1 := by omega
      simp
    · rw [mul_left_comm, two_mul_sum_coprime d h]
      simp [show d ≠ 1 by omega]
  have H1 : ∑ d ∈ n.divisors, ∑ j ∈ Finset.range d with d.Coprime j, Nat.lcm (j * (n / d)) n =
      n * ∑ d ∈ n.divisors, ∑ j ∈ Finset.range d with d.Coprime j, j := by
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have H2 : 2 * (n * ∑ d ∈ n.divisors, ∑ j ∈ Finset.range d with d.Coprime j, j) + n =
      n * ∑ d ∈ n.divisors, d * Nat.totient d := by
    calc 2 * (n * ∑ d ∈ n.divisors, ∑ j ∈ Finset.range d with d.Coprime j, j) + n =
        ∑ d ∈ n.divisors, (2 * (n * ∑ j ∈ Finset.range d with d.Coprime j, j) +
          (if d = 1 then n else 0)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
            Finset.sum_ite_eq' n.divisors 1 (fun _ => n)]
          simp [Nat.one_mem_divisors.2 hn.ne']
      _ = ∑ d ∈ n.divisors, n * (d * Nat.totient d) := Finset.sum_congr rfl hS
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [hrange, hgroup, H1]
  linarith

open scoped ArithmeticFunction.Moebius in
open ArithmeticFunction in
/-- **Möbius-weighted divisor sums**: `∑_{d ∣ n} μ(d) f(d) = ∏_{p ∣ n} (1 − f(p))` for
multiplicative `f`, `n ≠ 0`: only the squarefree divisors count, and they are the divisors of the
radical `∏_{p ∣ n} p`, where this is `IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree`. -/
theorem sum_divisors_moebius_mul {R : Type*} [CommRing R] (f : ArithmeticFunction R)
    (hf : f.IsMultiplicative) {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (μ d : R) * f d = ∏ p ∈ n.primeFactors, (1 - f p) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r, r = ∏ p ∈ n.primeFactors, p := ⟨_, rfl⟩
  have hrsq : Squarefree r := by
    rw [hr]
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      fun p hp => (Nat.prime_of_mem_primeFactors hp).squarefree
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).2 hpq)
  have hrpf : r.primeFactors = n.primeFactors := hr ▸ Nat.primeFactors_prod_primeFactors n
  rw [← hrpf, hf.prodPrimeFactors_one_sub_of_squarefree f hrsq]
  have hzero : ∀ m : ℕ, ∀ d ∈ m.divisors, (μ d : R) * f d ≠ 0 → Squarefree d := fun m d _ h => by
    by_contra hs
    exact h (by rw [moebius_eq_zero_of_not_squarefree hs]; simp)
  rw [← Finset.sum_filter_of_ne (hzero n), ← Finset.sum_filter_of_ne (hzero r)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdn, -⟩, hd⟩
    refine ⟨⟨?_, hrsq.ne_zero⟩, hd⟩
    rw [← Nat.prod_primeFactors_of_squarefree hd, hr]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hdn hn)
  · rintro ⟨⟨hdr, -⟩, hd⟩
    exact ⟨⟨hdr.trans (hr ▸ Nat.prod_primeFactors_dvd n), hn⟩, hd⟩

open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma in
open ArithmeticFunction in
/-- **`∑_{d ∣ n} μ(d) τ(d) = (−1)^{ω(n)}`**, `n ≠ 0`. -/
theorem sum_divisors_moebius_mul_card_divisors {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (μ d : ℤ) * d.divisors.card = (-1) ^ n.primeFactors.card := by
  have h := sum_divisors_moebius_mul ((σ 0 : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)
    isMultiplicative_sigma.natCast hn
  simp only [natCoe_apply, sigma_zero_apply, Int.cast_id] at h
  rw [h, Finset.prod_congr rfl fun p hp => by
    rw [Nat.Prime.divisors (Nat.prime_of_mem_primeFactors hp),
      Finset.card_pair (Nat.prime_of_mem_primeFactors hp).one_lt.ne]]
  rw [Finset.prod_const]
  norm_num

open scoped ArithmeticFunction.Moebius in
open ArithmeticFunction in
/-- **`∑_{d ∣ n} μ(d) d = ∏_{p ∣ n} (1 − p)`**, `n ≠ 0`. -/
theorem sum_divisors_moebius_mul_self {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (μ d : ℤ) * d = ∏ p ∈ n.primeFactors, (1 - (p : ℤ)) := by
  have h := sum_divisors_moebius_mul ((ArithmeticFunction.id : ArithmeticFunction ℕ) :
    ArithmeticFunction ℤ) isMultiplicative_id.natCast hn
  simpa only [natCoe_apply, id_apply, Int.cast_id] using h

open Finset in
/-- **Jordan's totient** `J_k(n)`: the `x ∈ [1, n]ᵏ` with `gcd(n, x₁, …, x_k) = 1`. -/
def jordanTotient (k n : ℕ) : ℕ :=
  #{x ∈ Fintype.piFinset (fun _ : Fin k => Finset.Ioc 0 n) | Nat.gcd n (Finset.univ.gcd x) = 1}

open scoped ArithmeticFunction.Moebius in
open ArithmeticFunction in
/-- **`J_k(n) = ∑_{d ∣ n} μ(d) (n/d)ᵏ`**, `n ≠ 0`: `[gcd(n, x) = 1] = ∑_{d ∣ n, d ∣ x} μ(d)`, and
`[1, n]` holds `n/d` multiples of `d ∣ n`. -/
theorem jordanTotient_eq_sum_moebius (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (jordanTotient k n : ℤ) = ∑ d ∈ n.divisors, μ d * ((n / d : ℕ) : ℤ) ^ k := by
  classical
  have hdiv : ∀ m : ℕ, (∑ d ∈ m.divisors, μ d) = if m = 1 then 1 else 0 := fun m => by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f m) moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply, one_apply] at h
    exact h
  rw [jordanTotient, Finset.card_filter]
  push_cast
  have hterm : ∀ x ∈ Fintype.piFinset (fun _ : Fin k => Finset.Ioc 0 n),
      (if Nat.gcd n (Finset.univ.gcd x) = 1 then (1 : ℤ) else 0) =
        ∑ d ∈ n.divisors, if ∀ i, d ∣ x i then μ d else 0 := by
    intro x _
    rw [← hdiv, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, Finset.dvd_gcd_iff,
      Finset.mem_univ, true_imp_iff]
    constructor
    · rintro ⟨⟨hdn, h⟩, -⟩; exact ⟨⟨hdn, hn⟩, h⟩
    · rintro ⟨⟨hdn, -⟩, h⟩
      exact ⟨⟨hdn, h⟩, Nat.gcd_ne_zero_left hn⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hset : (Fintype.piFinset (fun _ : Fin k => Finset.Ioc 0 n)).filter (fun x => ∀ i, d ∣ x i) =
      Fintype.piFinset (fun _ : Fin k => (Finset.Ioc 0 n).filter (fun a => d ∣ a)) := by
    ext x
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i; exact ⟨h1 i, h2 i⟩
    · intro h; exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  rw [hset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.Ioc_filter_dvd_card_eq_div]
  push_cast
  ring

open scoped ArithmeticFunction.Moebius in
/-- **`∑_{d ∣ n} J_k(d) = nᵏ`**, `n ≠ 0`, by Möbius inversion of `J_k = μ ⍟ (·)ᵏ`. -/
theorem sum_divisors_jordanTotient (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, jordanTotient k d = n ^ k := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => (jordanTotient k n : ℤ)) (g := fun n => ((n : ℤ)) ^ k)).2
    (fun m hm => by
      simp only [Int.cast_id]
      rw [jordanTotient_eq_sum_moebius k hm.ne',
        Nat.sum_divisorsAntidiagonal (fun a b => (μ a : ℤ) * ((b : ℤ)) ^ k)])
    n (Nat.pos_of_ne_zero hn)
  exact_mod_cast h

/-- `J₁ = φ`: both have divisor sums `n`. -/
theorem jordanTotient_one {n : ℕ} (hn : n ≠ 0) : jordanTotient 1 n = Nat.totient n := by
  have h1 := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => (Nat.totient n : ℤ)) (g := fun n => (n : ℤ))).1
    (fun m _ => by exact_mod_cast Nat.sum_totient m) n (Nat.pos_of_ne_zero hn)
  have h2 := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => (jordanTotient 1 n : ℤ)) (g := fun n => (n : ℤ))).1
    (fun m hm => by
      have := sum_divisors_jordanTotient 1 hm.ne'
      rw [pow_one] at this
      exact_mod_cast this) n (Nat.pos_of_ne_zero hn)
  exact_mod_cast h2.symm.trans h1

open scoped ArithmeticFunction.Moebius LSeries.notation in
open ArithmeticFunction LSeries in
/-- **`∑_n J_k(n)/nˢ = ζ(s − k)/ζ(s)`**, `s ≥ k + 2`: `J_k = μ ⍟ (·)ᵏ`. -/
theorem tsum_jordanTotient_div_pow {k s : ℕ} (hs : k + 2 ≤ s) :
    ∑' n : ℕ, (jordanTotient k n : ℝ) / (n : ℝ) ^ s =
      (∑' d : ℕ, 1 / (d : ℝ) ^ (s - k)) / ∑' d : ℕ, 1 / (d : ℝ) ^ s := by
  have hs' : 1 < ((s : ℂ)).re := by simp; exact_mod_cast (show 1 < s by omega)
  have hx : ((k + 1 : ℕ) : ℝ) < ((s : ℂ)).re := by simp; exact_mod_cast (show k + 1 < s by omega)
  have hsμ : LSeriesSummable (fun n => ((μ n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_le_const_mul_rpow (x := 1) hs' ⟨1, fun n _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, sub_self, Real.rpow_zero, mul_one]
      exact_mod_cast abs_moebius_le_one⟩
  have hsp : LSeriesSummable (fun n => ((n ^ k : ℕ) : ℂ)) s :=
    LSeriesSummable_of_le_const_mul_rpow hx ⟨1, fun n _ => by
      simp only [Complex.norm_natCast, one_mul]
      rw [show ((k + 1 : ℕ) : ℝ) - 1 = k by push_cast; ring, Real.rpow_natCast]
      push_cast; rfl⟩
  have h := LSeries_convolution' hsμ hsp
  have hL : LSeries ((fun n => ((μ n : ℝ) : ℂ)) ⍟ (fun n => ((n ^ k : ℕ) : ℂ))) s =
      LSeries (fun n => (((jordanTotient k n : ℝ)) : ℂ)) s := by
    refine LSeries_congr (fun {n} hn => ?_) s
    rw [LSeries.convolution_def]
    show ∑ p ∈ n.divisorsAntidiagonal, _ = _
    rw [Nat.sum_divisorsAntidiagonal (fun a b => ((μ a : ℝ) : ℂ) * ((b ^ k : ℕ) : ℂ))]
    have hJ := jordanTotient_eq_sum_moebius k hn
    have hJ' : ((jordanTotient k n : ℤ) : ℂ) =
        ∑ d ∈ n.divisors, ((μ d : ℤ) : ℂ) * (((n / d : ℕ) : ℤ) : ℂ) ^ k := by
      rw [hJ]; push_cast; rfl
    simp only [Int.cast_natCast] at hJ'
    rw [show (((jordanTotient k n : ℝ)) : ℂ) = ((jordanTotient k n : ℕ) : ℂ) by push_cast; rfl, hJ']
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast
    rfl
  rw [hL] at h
  have hJ0 : jordanTotient k 0 = 0 := by
    rw [jordanTotient, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rw [Fintype.mem_piFinset] at hx
    rcases k with _ | k
    · simp
    · exact absurd (hx 0) (by simp)
  have hJ := LSeries_ofReal_natCast (f := fun n : ℕ => (jordanTotient k n : ℝ))
    (by simp [hJ0]) s
  have hμ := LSeries_ofReal_natCast (f := fun n : ℕ => (μ n : ℝ)) (by simp) s
  have hp : LSeries (fun n => ((n ^ k : ℕ) : ℂ)) s =
      ((∑' d : ℕ, (d : ℝ) ^ k / (d : ℝ) ^ s : ℝ) : ℂ) := by
    rw [LSeries_congr (g := fun n => (((if n = 0 then 0 else (n : ℝ) ^ k) : ℝ) : ℂ))
      (fun {n} hn => by simp [hn]) s,
      LSeries_ofReal_natCast (f := fun n : ℕ => if n = 0 then 0 else (n : ℝ) ^ k) (by simp) s]
    congr 1
    refine tsum_congr fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [zero_pow (by omega : s ≠ 0)]
    · simp [hd.ne']
  rw [hJ, hμ, hp] at h
  have h' : (∑' n : ℕ, (jordanTotient k n : ℝ) / (n : ℝ) ^ s) =
      (∑' d : ℕ, (μ d : ℝ) / (d : ℝ) ^ s) * (∑' d : ℕ, (d : ℝ) ^ k / (d : ℝ) ^ s) := by
    exact_mod_cast h
  rw [h', tsum_moebius_div_pow (by omega), tsum_pow_div_pow (by omega)]
  ring

/-- `C(2p, p) ≡ 2 (mod p²)` for primes `p`: `C(2p, p) = ∑_{i ≤ p} C(p, i)²`, and `p ∣ C(p, i)` for
`0 < i < p`. -/
theorem sq_dvd_choose_two_mul_sub_two {p : ℕ} (hp : p.Prime) :
    ((p : ℤ) ^ 2) ∣ ((2 * p).choose p : ℤ) - 2 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 + 1 := ⟨p - 2, by have := hp.two_le; omega⟩
  rw [← Nat.sum_range_choose_sq, Finset.sum_range_succ, Finset.sum_range_succ',
    Nat.choose_self, Nat.choose_zero_right]
  push_cast
  rw [show ∀ x : ℤ, x + 1 + 1 - 2 = x by intro x; ring]
  refine Finset.dvd_sum fun i hi => ?_
  simp only [Finset.mem_range] at hi
  have h := Nat.Prime.dvd_choose_self hp (k := i + 1) (by omega) (by omega)
  exact_mod_cast pow_dvd_pow_of_dvd h 2

/-- **Babbage's congruence** `C(2p − 1, p − 1) ≡ 1 (mod p²)` for odd primes `p`, as
`C(2p, p) = 2 C(2p − 1, p − 1)`. -/
theorem sq_dvd_choose_two_mul_sub_one_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((p : ℤ) ^ 2) ∣ ((2 * p - 1).choose (p - 1) : ℤ) - 1 := by
  have h := sq_dvd_choose_two_mul_sub_two hp
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  rw [show 2 * (q + 1) - 1 = 2 * q + 1 by omega, Nat.add_sub_cancel]
  have hc : (2 * (q + 1)).choose (q + 1) = 2 * (2 * q + 1).choose q := by
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by ring, Nat.choose_succ_succ, Nat.choose_symm_half]
    ring
  rw [hc] at h
  push_cast at h
  rw [show (2 : ℤ) * ((2 * q + 1).choose q : ℕ) - 2 =
    2 * (((2 * q + 1).choose q : ℕ) - 1) by ring] at h
  have hcop : IsCoprime ((((q + 1 : ℕ) : ℤ)) ^ 2) 2 := by
    refine IsCoprime.pow_left ?_
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime (q + 1) 2 := (Nat.coprime_primes hp Nat.prime_two).2 hp2
    exact_mod_cast this
  exact hcop.dvd_of_dvd_mul_left h

/-- `C(p − 1, k) ≡ (−1)ᵏ (mod p)` for `k < p`, by Pascal's rule and `p ∣ C(p, k + 1)`. -/
theorem choose_pred_prime_zmod {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k < p) :
    (((p - 1).choose k : ℕ) : ZMod p) = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.choose_succ_succ' (p - 1) k
    rw [Nat.sub_add_cancel hp.one_le] at h
    have h0 : ((p.choose (k + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (Nat.Prime.dvd_choose_self hp (by omega) hk)
    rw [h] at h0
    push_cast at h0
    rw [ih (by omega)] at h0
    rw [pow_succ]
    linear_combination h0

/-- `∑_{1 ≤ i < p} C(p, i)² = C(2p, p) − 2`, `p ≥ 2`. -/
theorem choose_two_mul_sub_two_eq {p : ℕ} (hp : 2 ≤ p) :
    ((2 * p).choose p : ℤ) - 2 = ∑ i ∈ Finset.range (p - 1), ((p.choose (i + 1) : ℕ) : ℤ) ^ 2 := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 + 1 := ⟨p - 2, by omega⟩
  rw [← Nat.sum_range_choose_sq, Finset.sum_range_succ, Finset.sum_range_succ',
    Nat.choose_self, Nat.choose_zero_right, show q + 1 + 1 - 1 = q + 1 by omega]
  push_cast
  ring

/-- **Wolstenholme's theorem** in the form `C(2p, p) ≡ 2 (mod p³)`, `p ≥ 5` prime: `C(p, i) = p bᵢ`
with `i bᵢ = C(p − 1, i − 1) ≡ ±1 (mod p)`, so `∑ bᵢ² ≡ ∑_{x ∈ 𝔽ₚ} (x⁻¹)² = ∑_{x ∈ 𝔽ₚ} x² = 0`. -/
theorem cube_dvd_choose_two_mul_sub_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((p : ℤ) ^ 3) ∣ ((2 * p).choose p : ℤ) - 2 := by
  have := Fact.mk hp
  have hb : ∀ i ∈ Finset.range (p - 1), p ∣ p.choose (i + 1) := fun i hi => by
    simp only [Finset.mem_range] at hi
    exact Nat.Prime.dvd_choose_self hp (by omega) (by omega)
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → ℕ, b = fun i => p.choose (i + 1) / p := ⟨_, rfl⟩
  have hpb : ∀ i ∈ Finset.range (p - 1), p.choose (i + 1) = p * b i := fun i hi => by
    rw [hbdef]; exact (Nat.mul_div_cancel' (hb i hi)).symm
  have hbi : ∀ i ∈ Finset.range (p - 1), b i * (i + 1) = (p - 1).choose i := fun i hi => by
    have h := Nat.add_one_mul_choose_eq (p - 1) i
    rw [Nat.sub_add_cancel hp.one_le, hpb i hi, mul_assoc] at h
    exact (Nat.eq_of_mul_eq_mul_left hp.pos h).symm
  rw [choose_two_mul_sub_two_eq (by omega), Finset.sum_congr rfl fun i hi => by rw [hpb i hi]]
  push_cast
  simp_rw [mul_pow]
  rw [← Finset.mul_sum, pow_succ', mul_comm ((p : ℤ)) _]
  refine mul_dvd_mul_left _ ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hsq : ∀ i ∈ Finset.range (p - 1),
      ((b i : ℕ) : ZMod p) ^ 2 = (((i + 1 : ℕ) : ZMod p)⁻¹) ^ 2 :=
    fun i hi => by
      simp only [Finset.mem_range] at hi
      have hne : ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun h => by have := Nat.le_of_dvd (by omega) h; omega
      have h := congrArg (fun m : ℕ => ((m : ℕ) : ZMod p) ^ 2) (hbi i (Finset.mem_range.2 hi))
      simp only [Nat.cast_mul] at h
      rw [choose_pred_prime_zmod hp (by omega), ← pow_mul, mul_comm i 2, pow_mul, neg_one_sq,
        one_pow] at h
      rw [inv_pow]
      exact eq_inv_of_mul_eq_one_left (by rw [← mul_pow]; exact h)
  rw [Finset.sum_congr rfl hsq]
  -- the sum over the nonzero residues
  have hfull : ∑ i ∈ Finset.range p, (((i : ℕ) : ZMod p)⁻¹) ^ 2 = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    subst hq
    rw [← Fin.sum_univ_eq_sum_range (fun i => (((i : ℕ) : ZMod (q + 1))⁻¹) ^ 2)]
    refine Fintype.sum_equiv (Equiv.refl _) _ _ fun i => ?_
    simp only [Equiv.refl_apply]
    congr 2
    exact Fin.cast_val_eq_self i
  have hshift : ∑ i ∈ Finset.range p, (((i : ℕ) : ZMod p)⁻¹) ^ 2 =
      ∑ i ∈ Finset.range (p - 1), (((i + 1 : ℕ) : ZMod p)⁻¹) ^ 2 := by
    have hr : Finset.range p = Finset.range (p - 1 + 1) := by rw [Nat.sub_add_cancel hp.one_le]
    rw [hr, Finset.sum_range_succ']
    simp
  rw [← hshift, hfull]
  have hinv : ∑ x : ZMod p, (x⁻¹) ^ 2 = ∑ x : ZMod p, x ^ 2 :=
    Fintype.sum_equiv (Equiv.mk (fun x : ZMod p => x⁻¹) (fun x => x⁻¹) inv_inv inv_inv) _ _
      fun x => rfl
  rw [hinv, FiniteField.sum_pow_lt_card_sub_one (ZMod p) 2 (by rw [ZMod.card]; omega)]

/-- **Wolstenholme's theorem** `C(2p − 1, p − 1) ≡ 1 (mod p³)` for primes `p ≥ 5`. -/
theorem cube_dvd_choose_two_mul_sub_one_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((p : ℤ) ^ 3) ∣ ((2 * p - 1).choose (p - 1) : ℤ) - 1 := by
  have h := cube_dvd_choose_two_mul_sub_two hp hp5
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [show 2 * (q + 1) - 1 = 2 * q + 1 by omega, Nat.add_sub_cancel]
  have hc : (2 * (q + 1)).choose (q + 1) = 2 * (2 * q + 1).choose q := by
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by ring, Nat.choose_succ_succ, Nat.choose_symm_half]
    ring
  rw [hc] at h
  push_cast at h
  rw [show (2 : ℤ) * ((2 * q + 1).choose q : ℕ) - 2 =
    2 * (((2 * q + 1).choose q : ℕ) - 1) by ring] at h
  have hcop : IsCoprime ((((q + 1 : ℕ) : ℤ)) ^ 3) 2 := by
    refine IsCoprime.pow_left ?_
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime (q + 1) 2 := (Nat.coprime_primes hp Nat.prime_two).2 (by omega)
    exact_mod_cast this
  exact hcop.dvd_of_dvd_mul_left h

/-- Parity of `C(n, k)` by Lucas' theorem at `p = 2`:
`C(n, k)` is odd iff `C(n mod 2, k mod 2)` and `C(⌊n/2⌋, ⌊k/2⌋)` are. -/
theorem choose_mod_two (n k : ℕ) :
    n.choose k % 2 = (n % 2).choose (k % 2) * (n / 2).choose (k / 2) % 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

/-- The `k ≤ 2m` with `C(2m, k)` odd are the doubles of the `j ≤ m` with `C(m, j)` odd. -/
theorem filter_odd_choose_two_mul (m : ℕ) :
    (Finset.range (2 * m + 1)).filter (fun k => (2 * m).choose k % 2 = 1) =
      ((Finset.range (m + 1)).filter (fun j => m.choose j % 2 = 1)).image (2 * ·) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  rw [choose_mod_two, Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos]
  constructor
  · rintro ⟨hk, h⟩
    rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
    · refine ⟨k / 2, ⟨by omega, ?_⟩, by omega⟩
      rw [hk2, Nat.choose_zero_right, one_mul] at h
      exact h
    · rw [hk2] at h; simp at h
  · rintro ⟨j, ⟨hj, h⟩, rfl⟩
    refine ⟨by omega, ?_⟩
    rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos, Nat.choose_zero_right, one_mul]
    exact h

/-- The `k ≤ 2m + 1` with `C(2m + 1, k)` odd are the `2j` and `2j + 1` for the `j ≤ m` with
`C(m, j)` odd. -/
theorem card_filter_odd_choose_two_mul_add_one (m : ℕ) :
    ((Finset.range (2 * m + 2)).filter (fun k => (2 * m + 1).choose k % 2 = 1)).card =
      2 * ((Finset.range (m + 1)).filter (fun j => m.choose j % 2 = 1)).card := by
  obtain ⟨S, hS⟩ : ∃ S, S = (Finset.range (m + 1)).filter (fun j => m.choose j % 2 = 1) :=
    ⟨_, rfl⟩
  have h : (Finset.range (2 * m + 2)).filter (fun k => (2 * m + 1).choose k % 2 = 1) =
      S.image (2 * ·) ∪ S.image (2 * · + 1) := by
    ext k
    simp only [hS, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [choose_mod_two, hmod, hdiv]
    have h1 : ∀ r, r < 2 → (1 : ℕ).choose r = 1 := fun r hr => by
      interval_cases r <;> simp
    rw [h1 _ (Nat.mod_lt _ two_pos), one_mul]
    constructor
    · rintro ⟨hk, h⟩
      rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
      · exact Or.inl ⟨k / 2, ⟨by omega, h⟩, by omega⟩
      · exact Or.inr ⟨k / 2, ⟨by omega, h⟩, by omega⟩
    · rintro (⟨j, ⟨hj, h⟩, rfl⟩ | ⟨j, ⟨hj, h⟩, rfl⟩)
      · exact ⟨by omega, by rw [Nat.mul_div_cancel_left _ two_pos]; exact h⟩
      · exact ⟨by omega, by rw [show (2 * j + 1) / 2 = j by omega]; exact h⟩
  rw [h, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (fun a b h => by simpa using h),
    Finset.card_image_of_injective _ (fun a b h => by simpa using h), two_mul, hS]
  rw [Finset.disjoint_left]
  rintro k hk1 hk2
  simp only [Finset.mem_image] at hk1 hk2
  obtain ⟨a, -, rfl⟩ := hk1
  obtain ⟨b, -, hb⟩ := hk2
  omega

/-- **The odd entries of Pascal's triangle**: row `n` has `2^s` odd binomial coefficients, `s` the
number of binary digits `1` of `n` (Glaisher). -/
theorem card_filter_odd_choose (n : ℕ) :
    ((Finset.range (n + 1)).filter (fun k => n.choose k % 2 = 1)).card =
      2 ^ n.bitIndices.length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · decide
      rw [filter_odd_choose_two_mul,
        Finset.card_image_of_injective _ (fun a b h => by simpa using h), ih m (by omega),
        Nat.bitIndices_two_mul,
        List.length_map]
    · rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, card_filter_odd_choose_two_mul_add_one,
        ih m (by omega), Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map,
        pow_succ]
      ring

/-- For `r, s < p`, `p ∤ C(r, s)` iff `s ≤ r`: `C(r, s)` divides `r!`, prime to `p`. -/
theorem not_dvd_choose_iff_le {p r s : ℕ} (hp : p.Prime) (hr : r < p) :
    ¬ p ∣ r.choose s ↔ s ≤ r := by
  constructor
  · intro h
    by_contra hsr
    exact h (by rw [Nat.choose_eq_zero_of_lt (not_le.1 hsr)]; exact dvd_zero p)
  · intro hsr h
    have h1 : r.choose s ∣ r.factorial :=
      ⟨s.factorial * (r - s).factorial, by
        rw [← mul_assoc]; exact (Nat.choose_mul_factorial_mul_factorial hsr).symm⟩
    exact absurd ((hp.dvd_factorial).1 (h.trans h1)) (not_le.2 hr)

/-- The `k ≤ pm + r`, `r < p`, with `p ∤ C(pm + r, k)` are the `pj + s` with `s ≤ r` and
`p ∤ C(m, j)`, by Lucas' theorem. -/
theorem filter_not_dvd_choose_eq {p m r : ℕ} (hp : p.Prime) (hr : r < p) :
    (Finset.range (p * m + r + 1)).filter (fun k => ¬ p ∣ (p * m + r).choose k) =
      ((Finset.range (r + 1)) ×ˢ
        (Finset.range (m + 1)).filter (fun j => ¬ p ∣ m.choose j)).image
          (fun x => p * x.2 + x.1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  have hmod : (p * m + r) % p = r := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr
  have hdiv : (p * m + r) / p = m := by
    rw [Nat.mul_add_div hp0, Nat.div_eq_of_lt hr, add_zero]
  have hlucas : ∀ k, p ∣ (p * m + r).choose k ↔
      p ∣ r.choose (k % p) * m.choose (k / p) := fun k => by
    have h := (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p * m + r) (k := k))
    rw [hmod, hdiv] at h
    exact (Nat.ModEq.dvd_iff h dvd_rfl)
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product,
    Prod.exists]
  rw [hlucas, hp.prime.dvd_mul, not_or, not_dvd_choose_iff_le hp hr]
  constructor
  · rintro ⟨-, hs, hj⟩
    have hjm : k / p ≤ m := by
      by_contra h
      exact hj (by rw [Nat.choose_eq_zero_of_lt (not_le.1 h)]; exact dvd_zero p)
    exact ⟨k % p, k / p, ⟨by omega, by omega, hj⟩, by rw [Nat.div_add_mod]⟩
  · rintro ⟨s, j, ⟨hs, hj, hjc⟩, rfl⟩
    have hsp : s < p := by omega
    have h1 : (p * j + s) % p = s := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hsp
    have h2 : (p * j + s) / p = j := by rw [Nat.mul_add_div hp0, Nat.div_eq_of_lt hsp, add_zero]
    rw [h1, h2]
    refine ⟨?_, by omega, hjc⟩
    have : p * j ≤ p * m := Nat.mul_le_mul_left p (by omega)
    omega

/-- **Fine's theorem**: row `n` of Pascal's triangle has `∏ᵢ (nᵢ + 1)` entries prime to `p`, for
the base-`p` digits `nᵢ` of `n`. -/
theorem card_filter_not_dvd_choose {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ((Finset.range (n + 1)).filter (fun k => ¬ p ∣ n.choose k)).card =
      ((Nat.digits p n).map (· + 1)).prod := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Finset.filter_singleton, Nat.Prime.not_dvd_one hp]
    have hdecomp : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
    have hr : n % p < p := Nat.mod_lt n hp.pos
    rw [Nat.digits_def' hp.one_lt hn, List.map_cons, List.prod_cons,
      ← ih (n / p) (Nat.div_lt_self hn hp.one_lt)]
    conv_lhs => rw [hdecomp]
    rw [filter_not_dvd_choose_eq hp hr, Finset.card_image_of_injOn, Finset.card_product,
      Finset.card_range]
    rintro ⟨s, j⟩ hsj ⟨s', j'⟩ hsj' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio,
      Finset.coe_filter, Set.mem_ofPred_eq] at hsj hsj'
    simp only at h
    have hs : s < p := by omega
    have hs' : s' < p := by omega
    have e1 := congrArg (· % p) h
    have e2 := congrArg (· / p) h
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs'] at e1
    simp only [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hs, Nat.div_eq_of_lt hs', add_zero] at e2
    rw [e1, e2]

/-- `s₂(2n) = s₂(n)` for the binary digit sum. -/
theorem digits_sum_two_mul (n : ℕ) : (Nat.digits 2 (2 * n)).sum = (Nat.digits 2 n).sum := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [Nat.digits_def' one_lt_two (by omega), List.sum_cons, Nat.mul_mod_right,
    Nat.mul_div_cancel_left _ two_pos, zero_add]

/-- **`ν₂(C(2n, n)) = s₂(n)`**, the number of binary digits `1` of `n`, by Kummer's theorem. -/
theorem padicValNat_two_centralBinom (n : ℕ) :
    padicValNat 2 n.centralBinom = (Nat.digits 2 n).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) (k := n) (n := 2 * n)
    (by omega)
  rw [show 2 * n - n = n by omega, digits_sum_two_mul, Nat.add_sub_cancel, show 2 - 1 = 1 from rfl,
    one_mul] at h
  rw [Nat.centralBinom_eq_two_mul_choose, h]

/-- **`ν₂(m) + s₂(m) = s₂(m − 1) + 1`**, `m ≥ 1`: adding `1` to `m − 1` clears its trailing `1`s;
by Legendre's `ν₂(m!) = m − s₂(m)` and `m! = m (m − 1)!`. -/
theorem padicValNat_two_add_digits_sum {m : ℕ} (hm : 1 ≤ m) :
    padicValNat 2 m + (Nat.digits 2 m).sum = (Nat.digits 2 (m - 1)).sum + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := sub_one_mul_padicValNat_factorial (p := 2) m
  have h2 := sub_one_mul_padicValNat_factorial (p := 2) (m - 1)
  rw [show 2 - 1 = 1 from rfl, one_mul] at h1 h2
  have hf : m.factorial = m * (m - 1).factorial := by
    rw [← Nat.mul_factorial_pred (by omega)]
  rw [hf, padicValNat.mul (by omega) (Nat.factorial_ne_zero _)] at h1
  have := Nat.digit_sum_le 2 m
  have := Nat.digit_sum_le 2 (m - 1)
  omega

/-- `s₂(m) = 1` iff `m` is a power of `2`. -/
theorem digits_sum_two_eq_one_iff (m : ℕ) : (Nat.digits 2 m).sum = 1 ↔ ∃ k, m = 2 ^ k := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.digits_zero, List.sum_nil, zero_ne_one, false_iff, not_exists]
      exact fun k hk => (pow_pos two_pos k).ne' hk.symm
    rw [Nat.digits_def' one_lt_two hm, List.sum_cons]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [h, zero_add, ih (m / 2) (Nat.div_lt_self hm one_lt_two)]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [pow_succ]; omega⟩
      · rintro ⟨k, rfl⟩
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at h
        · exact ⟨k - 1, by rw [← Nat.pow_div hk two_pos, pow_one]⟩
    · rw [h]
      constructor
      · intro h1
        have h0 : (Nat.digits 2 (m / 2)).sum = 0 := by omega
        have : m / 2 = 0 := by
          by_contra hne
          have h3 := (Nat.digits_ne_nil_iff_ne_zero (b := 2)).2 hne
          have hl := Nat.getLast_digit_ne_zero 2 hne
          have := List.le_sum_of_mem (List.getLast_mem h3)
          omega
        exact ⟨0, by omega⟩
      · rintro ⟨k, rfl⟩
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have : 2 ^ k % 2 = 0 := by
            obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            rw [pow_succ, Nat.mul_mod_left]
          omega

/-- **The odd Catalan numbers**: `Cₙ` is odd iff `n + 1` is a power of `2`, as
`ν₂(Cₙ) = s₂(n) − ν₂(n + 1) = s₂(n + 1) − 1` by `(n + 1) Cₙ = C(2n, n)`. -/
theorem odd_catalan_iff (n : ℕ) : Odd (catalan n) ↔ ∃ k, n + 1 = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc0 : catalan n ≠ 0 := by
    intro h
    have := succ_mul_catalan_eq_centralBinom n
    rw [h, mul_zero] at this
    exact (Nat.centralBinom_pos n).ne' this.symm
  have h := congrArg (padicValNat 2) (succ_mul_catalan_eq_centralBinom n)
  rw [padicValNat.mul (by omega) hc0, padicValNat_two_centralBinom] at h
  have h2 := padicValNat_two_add_digits_sum (m := n + 1) (by omega)
  rw [Nat.add_sub_cancel] at h2
  have hv : padicValNat 2 (catalan n) + 1 = (Nat.digits 2 (n + 1)).sum := by omega
  rw [← digits_sum_two_eq_one_iff, ← hv, Nat.odd_iff, ← Nat.two_dvd_ne_zero]
  constructor
  · intro hnd
    have := padicValNat.eq_zero_iff.2 (Or.inr (Or.inr hnd))
    omega
  · intro h1 hd
    have : padicValNat 2 (catalan n) = 0 := by omega
    rcases padicValNat.eq_zero_iff.1 this with h | h | h
    · omega
    · exact hc0 h
    · exact h hd

/-- `σ(2ᵃ) = 2^{a+1} − 1`. -/
theorem sum_divisors_two_pow (a : ℕ) : ∑ d ∈ (2 ^ a).divisors, d = 2 ^ (a + 1) - 1 := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl]
  simp

/-- **The Euclid–Euler theorem**: an even `n` is perfect iff `n = 2^{k−1}(2ᵏ − 1)` with `2ᵏ − 1`
prime. For `n = 2ᵃ m`, `m` odd, `σ(n) = 2n` reads `(2^{a+1} − 1) σ(m) = 2^{a+1} m`, so
`m = (2^{a+1} − 1) t` and `σ(m) = m + t`, which forces `t = 1` and `m` prime. -/
theorem even_perfect_iff {n : ℕ} (hn : Even n) :
    Nat.Perfect n ↔ ∃ k, (2 ^ k - 1).Prime ∧ n = 2 ^ (k - 1) * (2 ^ k - 1) := by
  constructor
  · intro hp
    have hn0 : 0 < n := hp.2
    rw [Nat.perfect_iff_sum_divisors_eq_two_mul hn0] at hp
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0.ne'
    have ha : 1 ≤ a := by
      by_contra h
      obtain rfl : a = 0 := by omega
      rw [pow_zero, one_mul] at hn
      exact (Nat.not_even_iff_odd.2 hm) hn
    have hcop : Nat.Coprime (2 ^ a) m := Nat.Coprime.pow_left a ((Nat.coprime_two_left).2 hm)
    rw [Nat.Coprime.sum_divisors_mul hcop, sum_divisors_two_pow] at hp
    obtain ⟨q, hq⟩ : ∃ q, q = 2 ^ (a + 1) - 1 := ⟨_, rfl⟩
    have hq2 : q + 1 = 2 ^ (a + 1) := by rw [hq]; have := Nat.one_le_two_pow (n := a + 1); omega
    have hq3 : 3 ≤ q := by
      have : 4 ≤ 2 ^ (a + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [← hq] at hp
    -- `q σ(m) = (q + 1) m`, `gcd(q, q + 1) = 1`
    have hp' : q * ∑ d ∈ m.divisors, d = (q + 1) * m := by
      rw [hp, hq2, pow_succ]; ring
    have hqm : q ∣ m := by
      have : q ∣ (q + 1) * m := ⟨_, hp'.symm⟩
      exact (Nat.Coprime.dvd_of_dvd_mul_left (by simp) this)
    obtain ⟨t, rfl⟩ := hqm
    have ht0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | h
      · simp at hm
      · exact h
    have hσ : ∑ d ∈ (q * t).divisors, d = q * t + t := by
      have := hp'
      rw [show (q + 1) * (q * t) = q * (q * t + t) by ring] at this
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have ht1 : t = 1 := by
      by_contra ht1
      have hsub : ({1, t, q * t} : Finset ℕ) ⊆ (q * t).divisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rw [Nat.mem_divisors]
        refine ⟨?_, by positivity⟩
        rcases hd with rfl | rfl | rfl
        · exact one_dvd _
        · exact dvd_mul_left _ _
        · exact dvd_rfl
      have hle := Finset.sum_le_sum_of_subset hsub (f := id)
      simp only [id] at hle
      rw [Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Ne.symm ht1, by nlinarith⟩),
        Finset.sum_pair (by nlinarith)] at hle
      omega
    subst ht1
    rw [mul_one] at hσ hm ⊢
    have hqp : q.Prime := by
      rw [← Nat.sum_properDivisors_eq_one_iff_prime]
      have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := q)
      omega
    refine ⟨a + 1, by rw [← hq]; exact hqp, ?_⟩
    rw [Nat.add_sub_cancel, ← hq]
  · rintro ⟨k, hk, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra h
      interval_cases k <;> simp_all [Nat.not_prime_zero, Nat.not_prime_one]
    have hodd : Odd (2 ^ k - 1) := hk.odd_of_ne_two (by
      intro h
      have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
      omega)
    have hcop : Nat.Coprime (2 ^ (k - 1)) (2 ^ k - 1) :=
      Nat.Coprime.pow_left _ ((Nat.coprime_two_left).2 hodd)
    have hpos : 0 < 2 ^ (k - 1) * (2 ^ k - 1) := Nat.mul_pos (by positivity) hk.pos
    rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, Nat.Coprime.sum_divisors_mul hcop,
      sum_divisors_two_pow, Nat.Prime.sum_divisors hk, Nat.sub_add_cancel (by omega : 1 ≤ k),
      Nat.sub_add_cancel Nat.one_le_two_pow]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring

/-- A product of naturals is odd iff every factor is. -/
theorem odd_prod_iff {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    Odd (∏ i ∈ s, f i) ↔ ∀ i ∈ s, Odd (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Nat.odd_mul, ih, Finset.forall_mem_insert]

open scoped ArithmeticFunction.sigma in
open ArithmeticFunction in
/-- **`τ(n)` is odd iff `n` is a square**, `n ≠ 0`: `τ(n) = ∏ₚ (vₚ(n) + 1)`. -/
theorem odd_card_divisors_iff {n : ℕ} (hn : n ≠ 0) : Odd n.divisors.card ↔ IsSquare n := by
  classical
  rw [← sigma_zero_apply, isMultiplicative_sigma.multiplicative_factorization _ hn,
    isSquare_iff_forall_even_factorization hn, Finsupp.prod, odd_prod_iff]
  have hpp : ∀ p ∈ n.factorization.support,
      Odd ((σ 0) (p ^ n.factorization p)) ↔ Even (n.factorization p) := fun p hp => by
    rw [sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors hp), Nat.odd_add_one,
      Nat.not_odd_iff_even]
  constructor
  · intro h p
    by_cases hp : p ∈ n.factorization.support
    · exact (hpp p hp).1 (h p hp)
    · rw [Finsupp.notMem_support_iff.1 hp]; exact ⟨0, rfl⟩
  · intro h p hp
    exact (hpp p hp).2 (h p)

/-- `σ(pᵃ)` is odd iff `p = 2` or `a` is even, for primes `p`. -/
theorem odd_sum_divisors_prime_pow_iff {p a : ℕ} (hp : p.Prime) :
    Odd (∑ d ∈ (p ^ a).divisors, d) ↔ p = 2 ∨ Even a := by
  rw [Nat.sum_divisors_prime_pow hp]
  rcases hp.eq_two_or_odd' with rfl | hodd
  · simp only [true_or, iff_true]
    rw [Finset.sum_range_succ']
    simp only [pow_succ, pow_zero]
    refine Even.add_one ?_
    exact ⟨∑ i ∈ Finset.range a, 2 ^ i, by rw [← Finset.sum_add_distrib]; congr 1; ext i; ring⟩
  · have hp2 : p ≠ 2 := fun h => by subst h; exact (Nat.not_even_iff_odd.2 hodd) even_two
    simp only [hp2, false_or]
    induction a with
    | zero => simp
    | succ a ih =>
      have : Odd (p ^ (a + 1)) := hodd.pow
      rw [Finset.sum_range_succ, Nat.odd_add]
      simp [ih, Nat.even_add_one, Nat.not_even_iff_odd.2 this]

/-- **`σ(n)` is odd iff `n` is a square or twice a square**, `n ≠ 0`: `σ(pᵃ)` is odd iff `p = 2`
or `a` is even. -/
theorem odd_sum_divisors_iff {n : ℕ} (hn : n ≠ 0) :
    Odd (∑ d ∈ n.divisors, d) ↔ IsSquare n ∨ ∃ r, n = 2 * r ^ 2 := by
  classical
  -- the parity condition on the exponents
  have hσ : Odd (∑ d ∈ n.divisors, d) ↔ ∀ p, p ≠ 2 → Even (n.factorization p) := by
    rw [← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hn,
      Finsupp.prod, odd_prod_iff]
    simp only [ArithmeticFunction.sigma_one_apply]
    constructor
    · intro h p hp2
      by_cases hp : p ∈ n.factorization.support
      · exact ((odd_sum_divisors_prime_pow_iff (Nat.prime_of_mem_primeFactors hp)).1
          (h p hp)).resolve_left hp2
      · rw [Finsupp.notMem_support_iff.1 hp]; exact ⟨0, rfl⟩
    · intro h p hp
      rw [odd_sum_divisors_prime_pow_iff (Nat.prime_of_mem_primeFactors hp)]
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · exact Or.inr (h p hp2)
  rw [hσ]
  obtain ⟨b, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hfac : ∀ p, p ≠ 2 → (2 ^ b * m).factorization p = m.factorization p := fun p hp => by
    rw [Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply, Nat.factorization_pow,
      Nat.Prime.factorization Nat.prime_two]
    simp [Ne.symm hp]
  have hm2 : m.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 h)
  constructor
  · intro h
    have hsq : IsSquare m := by
      rw [isSquare_iff_forall_even_factorization hm0]
      intro p
      by_cases hp : p = 2
      · rw [hp, hm2]; exact ⟨0, rfl⟩
      · rw [← hfac p hp]; exact h p hp
    obtain ⟨r, rfl⟩ := hsq
    rcases Nat.even_or_odd b with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact Or.inl ⟨2 ^ c * r, by ring⟩
    · exact Or.inr ⟨2 ^ c * r, by ring⟩
  · rintro (⟨r, hr⟩ | ⟨r, hr⟩) p hp
    · have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
      rw [hr, Nat.factorization_mul hr0 hr0, Finsupp.add_apply]
      exact ⟨_, rfl⟩
    · have hr0 : r ≠ 0 := by rintro rfl; simp at hr; omega
      rw [hr, Nat.factorization_mul two_ne_zero (pow_ne_zero 2 hr0), Finsupp.add_apply,
        Nat.factorization_pow, Nat.Prime.factorization Nat.prime_two]
      simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Ne.symm hp, ite_false,
        zero_add]
      exact ⟨r.factorization p, by ring⟩

/-- `vₚ(∏ f) = ∑ vₚ(f)` for nonzero factors. -/
theorem padicValNat_finset_prod {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- `σ(pᵃ) mod 4` for odd `p` and odd `a`: `≡ a + 1` if `p ≡ 1`, `≡ 0` if `p ≡ 3 (mod 4)`. -/
theorem sum_divisors_prime_pow_zmod_four {p a : ℕ} (hp : p.Prime) (hodd : Odd p) (ha : Odd a) :
    ((∑ d ∈ (p ^ a).divisors, d : ℕ) : ZMod 4) = if p % 4 = 1 then (a + 1 : ℕ) else 0 := by
  rw [Nat.sum_divisors_prime_pow hp]
  push_cast
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨k, rfl⟩ := hodd; omega
  rcases hp4 with h | h
  · have : (p : ZMod 4) = 1 := by
      rw [← Nat.mod_add_div p 4, h]; push_cast
      rw [show (4 : ZMod 4) = 0 from rfl, zero_mul, add_zero]
    simp [this, h]
  · have : (p : ZMod 4) = -1 := by
      rw [← Nat.mod_add_div p 4, h]; push_cast
      rw [show (4 : ZMod 4) = 0 from rfl, zero_mul, add_zero]; decide
    rw [this]
    simp only [show ¬ (p % 4 = 1) by omega, ite_false]
    have hs := sum_range_neg_one_pow a
    simp only [Nat.not_even_iff_odd.2 ha, ite_false] at hs
    have := congrArg (fun z : ℤ => (z : ZMod 4)) hs
    push_cast at this
    exact this

/-- **Euler's form of an odd perfect number**: `n = pᵃ m²` with `p` prime, `p ≡ a ≡ 1 (mod 4)` and
`p ∤ m`. In `σ(n) = ∏_q σ(q^{a_q}) = 2n`, `2n ≡ 2 (mod 4)`: exactly one factor `σ(pᵃ)` is even,
and it is `≡ 2 (mod 4)`, so `a` is odd, `p ≡ 1` and `a ≡ 1 (mod 4)`; the other exponents are
even. -/
theorem odd_perfect_eq {n : ℕ} (hodd : Odd n) (hperf : n.Perfect) :
    ∃ p a m : ℕ, p.Prime ∧ p % 4 = 1 ∧ a % 4 = 1 ∧ ¬ p ∣ m ∧ n = p ^ a * m ^ 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn0 : 0 < n := hperf.2
  have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul hn0).1 hperf
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ, F = fun q => ∑ d ∈ (q ^ n.factorization q).divisors, d :=
    ⟨_, rfl⟩
  have hprod : ∏ q ∈ n.primeFactors, F q = 2 * n := by
    rw [← hσ, ← ArithmeticFunction.sigma_one_apply,
      ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hn0.ne', hF]
    simp only [ArithmeticFunction.sigma_one_apply]
    rfl
  have hF0 : ∀ q ∈ n.primeFactors, F q ≠ 0 := fun q hq => by
    rw [hF]; exact (Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.2 (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)⟩).ne'
  have hn2 : ¬ 2 ∣ n := fun h => (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h)
  have hv : ∑ q ∈ n.primeFactors, padicValNat 2 (F q) = 1 := by
    rw [← padicValNat_finset_prod _ _ hF0, hprod, padicValNat.mul two_ne_zero hn0.ne',
      padicValNat_self, padicValNat.eq_zero_of_not_dvd hn2]
  obtain ⟨p, hp, hvp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hv]; exact one_ne_zero)
  have hsplit := Finset.add_sum_erase _ (fun q => padicValNat 2 (F q)) hp
  rw [hv] at hsplit
  have hvp1 : padicValNat 2 (F p) = 1 := by omega
  have hrest : ∀ q ∈ n.primeFactors, q ≠ p → padicValNat 2 (F q) = 0 := fun q hq hqp => by
    have h0 : ∑ q ∈ n.primeFactors.erase p, padicValNat 2 (F q) = 0 := by omega
    exact (Finset.sum_eq_zero_iff.1 h0) q (Finset.mem_erase.2 ⟨hqp, hq⟩)
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hq2 : ∀ q ∈ n.primeFactors, q ≠ 2 := fun q hq h =>
    hn2 (h ▸ Nat.dvd_of_mem_primeFactors hq)
  have hpodd : Odd p := hpp.odd_of_ne_two (hq2 p hp)
  -- the exponents away from `p` are even
  have heven : ∀ q, q ≠ p → Even (n.factorization q) := fun q hqp => by
    by_cases hq : q ∈ n.primeFactors
    · have h0 := hrest q hq hqp
      rcases padicValNat.eq_zero_iff.1 h0 with h | h | h
      · omega
      · exact absurd h (hF0 q hq)
      · have hodd' : Odd (F q) := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 h)
        rw [hF] at hodd'
        exact ((odd_sum_divisors_prime_pow_iff (Nat.prime_of_mem_primeFactors hq)).1
          hodd').resolve_left (hq2 q hq)
    · rw [Finsupp.notMem_support_iff.1 (by simpa using hq)]; exact ⟨0, rfl⟩
  -- the exponent at `p`
  obtain ⟨a, ha⟩ : ∃ a, a = n.factorization p := ⟨_, rfl⟩
  have h2F : 2 ∣ F p := by
    have := one_le_padicValNat_of_dvd (p := 2) (hF0 p hp)
    by_contra h
    rw [padicValNat.eq_zero_of_not_dvd h] at hvp1
    omega
  have h4F : ¬ 4 ∣ F p := fun h => by
    have := (padicValNat_dvd_iff_le (p := 2) (n := 2) (hF0 p hp)).1
      (by rw [show 2 ^ 2 = 4 from rfl]; exact h)
    omega
  have haodd : Odd a := by
    rw [ha]
    have hno : ¬ Odd (F p) := Nat.not_odd_iff_even.2 (even_iff_two_dvd.2 h2F)
    rw [hF] at hno
    rw [odd_sum_divisors_prime_pow_iff hpp, not_or] at hno
    exact Nat.not_even_iff_odd.1 hno.2
  have hz := sum_divisors_prime_pow_zmod_four hpp hpodd haodd
  have hFz : ((F p : ℕ) : ZMod 4) = ((∑ d ∈ (p ^ a).divisors, d : ℕ) : ZMod 4) := by
    rw [hF, ha]
  have hF4 : F p % 4 = 2 := by
    obtain ⟨c, hc⟩ := h2F
    have : ¬ 4 ∣ 2 * c := hc ▸ h4F
    omega
  have hp1 : p % 4 = 1 := by
    by_contra h
    simp only [h, ite_false] at hz
    rw [hz, Nat.cast_zero, ZMod.natCast_eq_zero_iff] at hFz
    exact h4F hFz
  simp only [hp1, ite_true] at hz
  rw [hz, ZMod.natCast_eq_natCast_iff', hF4] at hFz
  have ha1 : a % 4 = 1 := by omega
  -- the cofactor is a square prime to `p`
  have hdvd : p ^ a ∣ n := ha ▸ Nat.ordProj_dvd n p
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  have hkfac : ∀ q, k.factorization q = if q = p then 0 else n.factorization q := fun q => by
    have h : n.factorization q = (p ^ a * k).factorization q := by rw [← hk]
    rw [Nat.factorization_mul (pow_ne_zero _ hpp.ne_zero) hk0, Finsupp.add_apply,
      hpp.factorization_pow, Finsupp.single_apply] at h
    split_ifs with hq
    · subst hq; simp only [ite_true] at h; omega
    · simp only [Ne.symm hq, ite_false] at h; omega
  have hksq : IsSquare k := by
    rw [isSquare_iff_forall_even_factorization hk0]
    intro q
    rw [hkfac]
    split_ifs with hq
    · exact ⟨0, rfl⟩
    · exact heven q hq
  obtain ⟨m, rfl⟩ := hksq
  refine ⟨p, a, m, hpp, hp1, ha1, fun hpm => ?_, by rw [hk, sq]⟩
  have h1 := hkfac p
  simp only [ite_true] at h1
  have hm0 : m ≠ 0 := by rintro rfl; simp at hk0
  have := (hpp.dvd_iff_one_le_factorization (mul_ne_zero hm0 hm0)).1 (dvd_mul_of_dvd_left hpm m)
  omega

/-- **`n ∣ φ(aⁿ − 1)`** for `a ≥ 2`: `a` has order exactly `n` in `(ℤ/(aⁿ − 1))ˣ`, as
`0 < aᵏ − 1 < aⁿ − 1` for `0 < k < n`. -/
theorem dvd_totient_pow_sub_one {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    n ∣ Nat.totient (a ^ n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨m, hm⟩ : ∃ m, m = a ^ n - 1 := ⟨_, rfl⟩
  have han : a ≤ a ^ n := Nat.le_self_pow hn.ne' a
  have hm0 : m ≠ 0 := by rw [hm]; omega
  have : NeZero m := ⟨hm0⟩
  have hcop : Nat.Coprime a m := by
    have h1 : Nat.Coprime (a ^ n) (a ^ n - 1) :=
      (Nat.coprime_self_sub_right (by omega)).2 (Nat.coprime_one_right _)
    rw [hm]; exact h1.coprime_dvd_left (dvd_pow_self a hn.ne')
  obtain ⟨u, hu⟩ : ∃ u, u = ZMod.unitOfCoprime a hcop := ⟨_, rfl⟩
  have hpow : ∀ k, ((u ^ k : (ZMod m)ˣ) : ZMod m) = ((a ^ k - 1 : ℕ) : ZMod m) + 1 := fun k => by
    rw [Units.val_pow_eq_pow_val, hu, ZMod.coe_unitOfCoprime,
      Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow]
    ring
  have hord : orderOf u = n := by
    rw [orderOf_eq_iff hn]
    constructor
    · rw [Units.ext_iff, hpow, Units.val_one, ← hm, ZMod.natCast_self, zero_add]
    · intro k hk hk0 h
      rw [Units.ext_iff, hpow, Units.val_one, add_eq_right, ZMod.natCast_eq_zero_iff] at h
      have h1 : a ^ k < a ^ n := Nat.pow_lt_pow_right (by omega) hk
      have h2 : 2 ≤ a ^ k := le_trans ha (Nat.le_self_pow hk0.ne' a)
      have := Nat.le_of_dvd (by omega) h
      omega
  rw [← hm, ← ZMod.card_units_eq_totient, ← hord]
  exact orderOf_dvd_card

/-- **Sylvester's sequence** `2, 3, 7, 43, 1807, …`: `s₀ = 2`, `s_{n+1} = sₙ² − sₙ + 1`. -/
def sylvester : ℕ → ℕ
  | 0 => 2
  | n + 1 => sylvester n * (sylvester n - 1) + 1

theorem two_le_sylvester (n : ℕ) : 2 ≤ sylvester n := by
  induction n with
  | zero => simp [sylvester]
  | succ n ih =>
    simp only [sylvester]
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ sylvester n)]

/-- `sₙ = 1 + s₀ s₁ ⋯ s_{n−1}`. -/
theorem sylvester_eq_one_add_prod (n : ℕ) :
    sylvester n = 1 + ∏ k ∈ Finset.range n, sylvester k := by
  induction n with
  | zero => simp [sylvester]
  | succ n ih =>
    rw [Finset.prod_range_succ, sylvester, show sylvester n - 1 = ∏ k ∈ Finset.range n, sylvester k
      by omega]
    ring

/-- The terms of Sylvester's sequence are pairwise coprime: `sₙ ≡ 1 (mod s_m)` for `m < n`. -/
theorem coprime_sylvester {m n : ℕ} (h : m < n) : Nat.Coprime (sylvester m) (sylvester n) := by
  have hd : sylvester m ∣ sylvester n - 1 := by
    rw [sylvester_eq_one_add_prod n, Nat.add_sub_cancel_left]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.2 h)
  have h2 := two_le_sylvester n
  obtain ⟨q, hq⟩ := hd
  have heq : sylvester n = q * sylvester m + 1 := by rw [mul_comm]; omega
  rw [heq]
  simp

/-- **`∑_{k < n} 1/s_k = 1 − 1/(sₙ − 1)`**, as `1/sₙ = 1/(sₙ − 1) − 1/(s_{n+1} − 1)`; so
`∑ 1/sₙ = 1`. -/
theorem sum_one_div_sylvester (n : ℕ) :
    ∑ k ∈ Finset.range n, 1 / (sylvester k : ℝ) = 1 - 1 / ((sylvester n : ℝ) - 1) := by
  induction n with
  | zero => simp [sylvester]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : (2 : ℝ) ≤ sylvester n := by exact_mod_cast two_le_sylvester n
    have hs : (sylvester (n + 1) : ℝ) - 1 = sylvester n * (sylvester n - 1) := by
      have h1 : 1 ≤ sylvester n := by have := two_le_sylvester n; omega
      rw [sylvester, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1]
      push_cast
      ring
    rw [hs]
    have : (sylvester n : ℝ) - 1 ≠ 0 := by linarith
    have : (sylvester n : ℝ) ≠ 0 := by linarith
    field_simp
    ring

/-- **`∑ 1/sₙ = 1`** for Sylvester's sequence, as `sₙ ≥ n + 2`. -/
theorem hasSum_one_div_sylvester : HasSum (fun n => 1 / (sylvester n : ℝ)) 1 := by
  have hge : ∀ n, n + 2 ≤ sylvester n := fun n => by
    induction n with
    | zero => simp [sylvester]
    | succ n ih =>
      simp only [sylvester]
      have h2 := two_le_sylvester n
      nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ sylvester n)]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  simp_rw [sum_one_div_sylvester]
  have ht : Tendsto (fun n => (sylvester n : ℝ) - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    have : ((n + 2 : ℕ) : ℝ) ≤ sylvester n := by exact_mod_cast hge n
    push_cast at this
    linarith
  have := (ht.inv_tendsto_atTop).const_sub (1 : ℝ)
  rw [sub_zero] at this
  simpa [one_div] using this

/-- **`φ(n) ∣ n` iff `n = 1` or `n = 2ᵃ 3ᵇ`, `a ≥ 1`**, `n ≥ 1`: for `n = 2ᵃ m`, `m > 1` odd,
`φ(m) ∣ 2m`; two odd primes `p ≠ q` of `m` would give `4 ∣ (p − 1)(q − 1) ∣ φ(m)`, so `m = pᵉ`
and `p − 1 ∣ 2`. -/
theorem totient_dvd_self_iff {n : ℕ} (hn : 0 < n) :
    Nat.totient n ∣ n ↔ n = 1 ∨ ∃ a b, 1 ≤ a ∧ n = 2 ^ a * 3 ^ b := by
  constructor
  · intro h
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    have hcop : Nat.Coprime (2 ^ a) m := Nat.Coprime.pow_left a ((Nat.coprime_two_left).2 hm)
    rw [Nat.totient_mul hcop] at h
    rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hm) : 1 ≤ m)
      with hm1 | hm1
    · subst hm1
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact Or.inl rfl
      · exact Or.inr ⟨a, 0, ha, by simp⟩
    have hm3 : 3 ≤ m := by obtain ⟨k, rfl⟩ := hm; omega
    have hm2 : ¬ 2 ∣ m := fun h2 => (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 h2)
    have hφm : Even (Nat.totient m) := Nat.totient_even (by omega)
    -- `a ≥ 1`
    have ha : 1 ≤ a := by
      by_contra ha
      obtain rfl : a = 0 := by omega
      simp only [pow_zero, Nat.totient_one, one_mul] at h
      exact hm2 ((even_iff_two_dvd.1 hφm).trans h)
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ Nat.prime_two, show 2 - 1 = 1 from rfl, mul_one,
      pow_succ, mul_assoc] at h
    have h2m : Nat.totient m ∣ 2 * m := Nat.dvd_of_mul_dvd_mul_left (by positivity) h
    -- `m` is a prime power
    obtain ⟨p, hp⟩ : ∃ p, p = m.minFac := ⟨_, rfl⟩
    have hpp : p.Prime := hp ▸ Nat.minFac_prime (by omega)
    have hpm : p ∣ m := hp ▸ Nat.minFac_dvd m
    have hodd : ∀ q, q.Prime → q ∣ m → Odd q := fun q hq hqm =>
      hq.odd_of_ne_two (by rintro rfl; exact hm2 hqm)
    have huniq : ∀ {q : ℕ}, q.Prime → q ∣ m → q = p := fun {q} hq hqm => by
      by_contra hqp
      have hpq : Nat.Coprime p q := (Nat.coprime_primes hpp hq).2 (Ne.symm hqp)
      have hdvd : p * q ∣ m := hpq.mul_dvd_of_dvd_of_dvd hpm hqm
      have h1 := Nat.totient_dvd_of_dvd hdvd
      rw [Nat.totient_mul hpq, Nat.totient_prime hpp, Nat.totient_prime hq] at h1
      obtain ⟨k, hk⟩ := hodd p hpp hpm
      obtain ⟨l, hl⟩ := hodd q hq hqm
      have h4 : 4 ∣ (p - 1) * (q - 1) := ⟨k * l, by rw [hk, hl]; simp; ring⟩
      have : 4 ∣ 2 * m := (h4.trans h1).trans h2m
      omega
    have hme := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
    obtain ⟨e, he⟩ : ∃ e, e = m.primeFactorsList.length := ⟨_, rfl⟩
    rw [← he] at hme
    have he0 : e ≠ 0 := by rintro rfl; simp at hme; omega
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    rw [hme, Nat.totient_prime_pow_succ hpp] at h2m
    have hp1 : p - 1 ∣ 2 * p ^ (f + 1) := (Dvd.intro_left _ rfl).trans h2m
    have hcop' : Nat.Coprime (p - 1) (p ^ (f + 1)) := by
      refine Nat.Coprime.pow_right _ ?_
      have := (Nat.coprime_self_sub_left (m := 1) hpp.one_le).2 (Nat.coprime_one_left p)
      exact this
    have hp12 : p - 1 ∣ 2 := hcop'.dvd_of_dvd_mul_right hp1
    have hp3 : p = 3 := by
      have := Nat.le_of_dvd two_pos hp12
      have := hpp.two_le
      obtain ⟨k, hk⟩ := hodd p hpp hpm
      omega
    exact Or.inr ⟨c + 1, f + 1, by omega, by rw [hme, hp3]⟩
  · rintro (rfl | ⟨a, b, ha, rfl⟩)
    · simp
    · have hcop : Nat.Coprime (2 ^ a) (3 ^ b) := Nat.Coprime.pow _ _ (by norm_num)
      rw [Nat.totient_mul hcop]
      obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
      rw [Nat.totient_prime_pow_succ Nat.prime_two]
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp [pow_succ]
      · obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
        rw [Nat.totient_prime_pow_succ Nat.prime_three]
        exact ⟨3, by ring⟩

open scoped ArithmeticFunction.Moebius in
open ArithmeticFunction in
/-- **`∑_{d ∣ n} μ(d) λ(d) = 2^{ω(n)}`**, `n ≠ 0`. -/
theorem sum_divisors_moebius_mul_liouville {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, μ d * liouville d = 2 ^ n.primeFactors.card := by
  have h := sum_divisors_moebius_mul liouville isMultiplicative_liouville hn
  simp only [Int.cast_id] at h
  rw [h, Finset.prod_congr rfl fun p hp => by
    rw [liouville_apply (Nat.prime_of_mem_primeFactors hp).ne_zero,
      cardFactors_apply_prime (Nat.prime_of_mem_primeFactors hp)]]
  rw [Finset.prod_const]
  norm_num

open scoped ArithmeticFunction.Moebius in
open ArithmeticFunction in
/-- **`∑_{d ∣ n} μ(d) φ(d) = ∏_{p ∣ n} (2 − p)`**, `n ≠ 0`. -/
theorem sum_divisors_moebius_mul_totient {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (μ d : ℤ) * Nat.totient d = ∏ p ∈ n.primeFactors, (2 - (p : ℤ)) := by
  obtain ⟨F, hF⟩ : ∃ F : ArithmeticFunction ℤ, F = ⟨fun n => (Nat.totient n : ℤ), by simp⟩ :=
    ⟨_, rfl⟩
  have hFa : ∀ m, F m = Nat.totient m := fun m => by rw [hF]; rfl
  have hFm : F.IsMultiplicative := by
    refine ⟨by rw [hFa]; simp, fun {m n} hmn => ?_⟩
    rw [hFa, hFa, hFa, Nat.totient_mul hmn]; push_cast; rfl
  have h := sum_divisors_moebius_mul F hFm hn
  simp only [Int.cast_id, hFa] at h
  rw [h]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hp),
    Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]
  push_cast
  ring

open scoped ArithmeticFunction.Moebius in
open ArithmeticFunction in
/-- `cₙ(m) = (μ ⍟ g_m)(n)` for the multiplicative `g_m(d) = d [d ∣ m]`; so **`cₙ(m)` is
multiplicative in `n`**: `c_{ab}(m) = c_a(m) c_b(m)` for coprime `a, b`. -/
theorem ramanujanSum_mul {a b : ℕ} (hab : a.Coprime b) (m : ℕ) :
    ramanujanSum (a * b) m = ramanujanSum a m * ramanujanSum b m := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ArithmeticFunction ℂ,
      g = ⟨fun d => if d ∣ m then (d : ℂ) else 0, by simp⟩ := ⟨_, rfl⟩
  have hga : ∀ d, g d = if d ∣ m then (d : ℂ) else 0 := fun d => by rw [hg]; rfl
  have hgm : g.IsMultiplicative := by
    refine ⟨by rw [hga]; simp, fun {x y} hxy => ?_⟩
    rw [hga, hga, hga]
    by_cases hx : x ∣ m <;> by_cases hy : y ∣ m
    · simp only [hxy.mul_dvd_of_dvd_of_dvd hx hy, hx, hy, ite_true]; push_cast; ring
    · have : ¬ x * y ∣ m := fun h => hy ((Dvd.intro_left _ rfl).trans h)
      simp only [this, hy, ite_false, mul_zero]
    · have : ¬ x * y ∣ m := fun h => hx ((Dvd.intro _ rfl).trans h)
      simp only [this, hx, ite_false, zero_mul]
    · have : ¬ x * y ∣ m := fun h => hx ((Dvd.intro _ rfl).trans h)
      simp only [this, hx, ite_false, zero_mul]
  have hF := (isMultiplicative_moebius.intCast (R := ℂ)).mul hgm
  have hc : ∀ n, n ≠ 0 → ramanujanSum n m = ((μ : ArithmeticFunction ℂ) * g) n := fun n hn => by
    rw [ramanujanSum_eq n m hn, mul_apply, Nat.sum_divisorsAntidiagonal' (fun x y =>
      ((μ : ArithmeticFunction ℂ) x) * g y), Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hga, intCoe_apply]
    split_ifs <;> simp
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [ramanujanSum]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [ramanujanSum]
  rw [hc _ (by positivity), hc _ ha.ne', hc _ hb.ne', hF.map_mul_of_coprime hab]

open scoped ArithmeticFunction.Moebius in
/-- **`cₙ(n) = φ(n)`**: `∑_{d ∣ n} μ(n/d) d = φ(n)` by Möbius inversion of `∑_{d ∣ n} φ(d) = n`. -/
theorem ramanujanSum_self {n : ℕ} (hn : n ≠ 0) : ramanujanSum n n = Nat.totient n := by
  rw [ramanujanSum_eq n n hn, Finset.filter_true_of_mem fun d hd => Nat.dvd_of_mem_divisors hd]
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => (Nat.totient n : ℂ)) (g := fun n => (n : ℂ))).1
    (fun m _ => by exact_mod_cast Nat.sum_totient m) n (Nat.pos_of_ne_zero hn)
  rw [← h, Nat.sum_divisorsAntidiagonal' (fun x y => (μ x : ℂ) * (y : ℂ))]

open scoped ArithmeticFunction.Moebius in
/-- **`cₙ(m) = μ(n)` for `gcd(m, n) = 1`**. -/
theorem ramanujanSum_of_coprime {n m : ℕ} (hn : n ≠ 0) (h : Nat.Coprime n m) :
    ramanujanSum n m = μ n := by
  rw [ramanujanSum_eq n m hn]
  have : n.divisors.filter (· ∣ m) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdn, -⟩, hdm⟩
      exact Nat.Coprime.eq_one_of_dvd (h.coprime_dvd_left hdn) hdm
    · rintro rfl; exact ⟨⟨one_dvd n, hn⟩, one_dvd m⟩
  rw [this, Finset.sum_singleton, Nat.div_one, Nat.cast_one, mul_one]

/-- The `d`-th roots of unity of `ℤ/p` add up to `[d = 1]`, `d ∣ p − 1`: for `d > 1` there is a
root `a ≠ 1` (Cauchy's theorem), and multiplication by `a` permutes the roots. -/
theorem sum_units_pow_eq_one {p : ℕ} [Fact p.Prime] {d : ℕ} (hd : d ∣ p - 1) (hd0 : d ≠ 0) :
    ∑ u ∈ (Finset.univ : Finset (ZMod p)ˣ).filter (fun u => u ^ d = 1), (u : ZMod p) =
      if d = 1 then 1 else 0 := by
  classical
  split_ifs with h1
  · subst h1
    simp only [pow_one]
    rw [Finset.filter_eq' Finset.univ 1]
    simp
  · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd h1
    have : Fact q.Prime := ⟨hq⟩
    have hcard : q ∣ Fintype.card (ZMod p)ˣ := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out)]
      exact hqd.trans hd
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card q hcard
    have had : a ^ d = 1 := orderOf_dvd_iff_pow_eq_one.1 (ha ▸ hqd)
    have ha1 : (a : ZMod p) ≠ 1 := fun h => by
      have : a = 1 := Units.ext h
      rw [this, orderOf_one] at ha
      exact hq.one_lt.ne ha
    obtain ⟨S, hS⟩ : ∃ S, S = (Finset.univ : Finset (ZMod p)ˣ).filter (fun u => u ^ d = 1) :=
      ⟨_, rfl⟩
    rw [← hS]
    have hperm : ∑ u ∈ S, (u : ZMod p) = ∑ u ∈ S, ((a * u : (ZMod p)ˣ) : ZMod p) := by
      refine Finset.sum_nbij' (fun u => a⁻¹ * u) (fun u => a * u) ?_ ?_ ?_ ?_ ?_
      · intro u hu
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [mul_pow, inv_pow, had, inv_one, one_mul, hu]
      · intro u hu
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [mul_pow, had, one_mul, hu]
      · intro u _; simp
      · intro u _; simp
      · intro u _; simp
    have h2 : ∑ u ∈ S, ((a * u : (ZMod p)ˣ) : ZMod p) = (a : ZMod p) * ∑ u ∈ S, (u : ZMod p) := by
      rw [Finset.mul_sum]; simp
    rw [h2] at hperm
    have : ((a : ZMod p) - 1) * ∑ u ∈ S, (u : ZMod p) = 0 := by rw [sub_mul, ← hperm]; ring
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ha1)

open scoped ArithmeticFunction.Moebius in
/-- **The primitive roots modulo `p` add up to `μ(p − 1)` (mod `p`)** (Gauss): grouping the
`d`-th roots of unity by their order, `∑_{e ∣ d} F(e) = [d = 1]` for the sums `F(e)` of the
units of order `e`, and Möbius inversion gives `F(p − 1) = μ(p − 1)`. -/
theorem sum_primitive_roots {p : ℕ} [Fact p.Prime] :
    ∑ u ∈ (Finset.univ : Finset (ZMod p)ˣ).filter (fun u => orderOf u = p - 1), (u : ZMod p) =
      μ (p - 1) := by
  classical
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ZMod p, F = fun e =>
      ∑ u ∈ (Finset.univ : Finset (ZMod p)ˣ).filter (fun u => orderOf u = e), (u : ZMod p) :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ZMod p, G = fun d =>
      ∑ u ∈ (Finset.univ : Finset (ZMod p)ˣ).filter (fun u => u ^ d = 1), (u : ZMod p) :=
    ⟨_, rfl⟩
  have hgroup : ∀ n > 0, ∑ e ∈ n.divisors, F e = G n := fun n hn => by
    have hmaps : ∀ u ∈ (Finset.univ : Finset (ZMod p)ˣ).filter (fun u => u ^ n = 1),
        orderOf u ∈ n.divisors := fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact Nat.mem_divisors.2 ⟨orderOf_dvd_of_pow_eq_one hu, hn.ne'⟩
    have key := Finset.sum_fiberwise_of_maps_to hmaps (fun u => (u : ZMod p))
    rw [hF, hG]
    dsimp only
    rw [← key]
    refine Finset.sum_congr rfl fun e he => ?_
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨orderOf_dvd_iff_pow_eq_one.1 (h ▸ Nat.dvd_of_mem_divisors he), h⟩
    · rintro ⟨-, h⟩; exact h
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ZMod p) (f := F)
    (g := G)).1 hgroup (p - 1) hp1
  rw [hF] at h
  dsimp only at h
  rw [← h, Nat.sum_divisorsAntidiagonal (fun a b => ((μ a : ℤ) : ZMod p) * G b)]
  rw [Finset.sum_eq_single (p - 1)]
  · rw [Nat.div_self hp1, hG]
    simp only
    rw [sum_units_pow_eq_one (one_dvd _) one_ne_zero]
    simp
  · intro d hd hne
    have hdd := Nat.dvd_of_mem_divisors hd
    rw [hG]
    simp only
    have hq : (p - 1) / d ∣ p - 1 := Nat.div_dvd_of_dvd hdd
    have hq0 : (p - 1) / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hp1 hdd)
      (Nat.pos_of_mem_divisors hd)).ne'
    have hq1 : (p - 1) / d ≠ 1 := by
      intro h1
      exact hne (Nat.eq_of_dvd_of_div_eq_one hdd h1)
    rw [sum_units_pow_eq_one hq hq0]
    simp only [hq1, ite_false, mul_zero]
  · intro h; exact absurd (Nat.mem_divisors.2 ⟨dvd_rfl, hp1.ne'⟩) h

/-- In a finite commutative group the elements of order `d ≠ 2` multiply to `1`: `g ↦ g⁻¹`
pairs them, and `g⁻¹ = g` would force `g² = 1`. -/
theorem prod_orderOf_eq {G : Type*} [CommGroup G] [Fintype G] {d : ℕ}
    (hd : d ≠ 2) : ∏ g ∈ (Finset.univ : Finset G).filter (fun g => orderOf g = d), g = 1 := by
  refine Finset.prod_involution (fun g _ => g⁻¹) (fun g _ => mul_inv_cancel g) ?_ ?_
    (fun g _ => inv_inv g)
  · intro g hg hg1 h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have h2 : g ^ 2 = 1 := by rw [sq]; nth_rewrite 1 [← h]; exact inv_mul_cancel g
    have hdvd := orderOf_dvd_of_pow_eq_one h2
    rw [hg] at hdvd
    have : d = 1 ∨ d = 2 := by
      have := Nat.le_of_dvd two_pos hdvd
      interval_cases d <;> simp_all
    rcases this with rfl | rfl
    · exact hg1 (orderOf_eq_one_iff.1 hg)
    · exact hd rfl
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [orderOf_inv, hg]

/-- **The primitive roots modulo a prime `p > 3` multiply to `1`.** -/
theorem prod_primitive_roots {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ∏ u ∈ (Finset.univ : Finset (ZMod p)ˣ).filter (fun u => orderOf u = p - 1), u = 1 :=
  prod_orderOf_eq (by omega)

/-- **The generating function of the Fibonacci numbers**: `∑ Fₙ xⁿ = x/(1 − x − x²)` for
`|x| φ < 1`, by Binet's formula `Fₙ = (φⁿ − ψⁿ)/√5` and two geometric series. -/
theorem hasSum_fib_mul_pow {x : ℝ} (hx : |x| * goldenRatio < 1) :
    HasSum (fun n => (Nat.fib n : ℝ) * x ^ n) (x / (1 - x - x ^ 2)) := by
  have hφ : ‖goldenRatio * x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos goldenRatio_pos, mul_comm]; exact hx
  have hψ : ‖goldenConj * x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    have h1 : |goldenConj| < goldenRatio := by
      rw [abs_of_neg goldenConj_neg]
      have := goldenRatio_add_goldenConj; linarith [one_lt_goldenRatio]
    calc |x| * |goldenConj| ≤ |x| * goldenRatio := mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
      _ < 1 := hx
  have h := ((hasSum_geometric_of_norm_lt_one hφ).sub
    (hasSum_geometric_of_norm_lt_one hψ)).div_const (√5)
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have hd1 : 1 - goldenRatio * x ≠ 0 := by
    intro h0; rw [Real.norm_eq_abs] at hφ
    have : goldenRatio * x = 1 := by linarith
    rw [this, abs_one] at hφ; exact lt_irrefl _ hφ
  have hd2 : 1 - goldenConj * x ≠ 0 := by
    intro h0; rw [Real.norm_eq_abs] at hψ
    have : goldenConj * x = 1 := by linarith
    rw [this, abs_one] at hψ; exact lt_irrefl _ hψ
  convert h using 1
  · funext n; rw [coe_fib_eq, mul_pow, mul_pow]; ring
  · have hprod : (1 - goldenRatio * x) * (1 - goldenConj * x) = 1 - x - x ^ 2 := by
      have h1 := goldenRatio_add_goldenConj
      have h2 := goldenRatio_mul_goldenConj
      linear_combination (-x) * h1 + x ^ 2 * h2
    have hsub := goldenRatio_sub_goldenConj
    rw [← hprod, inv_sub_inv hd1 hd2,
      show (1 - goldenConj * x) - (1 - goldenRatio * x) = √5 * x by rw [← hsub]; ring,
      mul_div_assoc, mul_div_cancel_left₀ _ h5]

/-- `∑ Fₙ/2ⁿ = 2`. -/
theorem tsum_fib_div_two_pow : ∑' n, (Nat.fib n : ℝ) / 2 ^ n = 2 := by
  have h := hasSum_fib_mul_pow (x := 1 / 2) (by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [goldenRatio_lt_two])
  have : (fun n => (Nat.fib n : ℝ) * (1 / 2) ^ n) = fun n => (Nat.fib n : ℝ) / 2 ^ n := by
    funext n; rw [one_div_pow, mul_one_div]
  rw [this] at h
  rw [h.tsum_eq]; norm_num

/-- **`∑_{n ≥ 1} 1/(Fₙ F_{n+2}) = 1`**:
`1/(Fₙ F_{n+2}) = 1/(Fₙ F_{n+1}) − 1/(F_{n+1} F_{n+2})`, as `F_{n+2} − Fₙ = F_{n+1}`. -/
theorem hasSum_one_div_fib_mul_fib_add_two :
    HasSum (fun n => 1 / ((Nat.fib (n + 1) : ℝ) * Nat.fib (n + 3))) 1 := by
  have hpos : ∀ n, (0 : ℝ) < Nat.fib (n + 1) := fun n => by
    exact_mod_cast Nat.fib_pos.2 (Nat.succ_pos n)
  have hpart : ∀ n, ∑ k ∈ Finset.range n, 1 / ((Nat.fib (k + 1) : ℝ) * Nat.fib (k + 3)) =
      1 - 1 / ((Nat.fib (n + 1) : ℝ) * Nat.fib (n + 2)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h3 : (Nat.fib (n + 3) : ℝ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
        exact_mod_cast Nat.fib_add_two
      have h1 := hpos n
      have h2 := hpos (n + 1)
      have h4 := hpos (n + 2)
      rw [show n + 1 + 1 = n + 2 by ring, show n + 1 + 2 = n + 3 by ring]
      field_simp
      rw [h3]; ring
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n => by
    have := hpos n; have := hpos (n + 2); positivity]
  simp_rw [hpart]
  have ht : Filter.Tendsto (fun n => (Nat.fib (n + 1) : ℝ) * Nat.fib (n + 2)) Filter.atTop
      Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    have h1 : (1 : ℝ) ≤ Nat.fib (n + 1) := by exact_mod_cast Nat.fib_pos.2 (Nat.succ_pos n)
    have h2 : (n : ℝ) ≤ Nat.fib (n + 2) := by
      have := Nat.le_fib_add_one (n + 2)
      have h3 : Nat.fib (n + 1) ≤ Nat.fib (n + 2) := Nat.fib_mono (by omega)
      have h4 := Nat.le_fib_add_one (n + 1)
      exact_mod_cast (by omega : n ≤ Nat.fib (n + 2))
    nlinarith
  have := (ht.inv_tendsto_atTop).const_sub (1 : ℝ)
  rw [sub_zero] at this
  simpa [one_div] using this

/-- `n` and `ab − a − b − n` are not both of the form `ax + by`, `x, y ≥ 0`, for coprime `a, b`:
otherwise `ab = a(x + x' + 1) + b(y + y' + 1)` with `a ∣ y + y' + 1`. -/
theorem not_rep_and_rep_sub {a b : ℕ} (hab : Nat.Coprime a b) (ha : 1 < a) (hb : 1 < b) {n : ℕ}
    (hn : n ≤ a * b - a - b) :
    ¬ ((∃ x y : ℕ, a * x + b * y = n) ∧ ∃ x y : ℕ, a * x + b * y = a * b - a - b - n) := by
  rintro ⟨⟨x, y, hxy⟩, ⟨x', y', hxy'⟩⟩
  have hab' : a + b ≤ a * b := Nat.add_le_mul ha hb
  have e1 : (a * x + b * y) + (a * x' + b * y') + a + b = a * b := by
    rw [hxy, hxy']
    generalize a * b = P at hn hab' ⊢
    omega
  have hsum : a * (x + x' + 1) + b * (y + y' + 1) = a * b := by rw [← e1]; ring
  have hdvd : a ∣ b * (y + y' + 1) :=
    (Nat.dvd_add_right (dvd_mul_right a _)).1 (by rw [hsum]; exact dvd_mul_right a b)
  have ha' : a ∣ y + y' + 1 := hab.dvd_of_dvd_mul_left hdvd
  have hle := Nat.le_of_dvd (by omega) ha'
  have : a * b ≤ b * (y + y' + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left b hle
  have : 0 < a * (x + x' + 1) := Nat.mul_pos (by omega) (by omega)
  omega

/-- One of `n` and `ab − a − b − n` is of the form `ax + by`, `x, y ≥ 0`, for coprime `a, b`:
take `x < b` with `ax ≡ n (mod b)`. -/
theorem rep_or_rep_sub {a b : ℕ} (hab : Nat.Coprime a b) (ha : 1 < a) (hb : 1 < b) (n : ℕ) :
    (∃ x y : ℕ, a * x + b * y = n) ∨ ∃ x y : ℕ, a * x + b * y = a * b - a - b - n := by
  have : NeZero b := ⟨by omega⟩
  obtain ⟨u, hu⟩ : ∃ u : (ZMod b)ˣ, (u : ZMod b) = a := ⟨ZMod.unitOfCoprime a hab, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = ((n : ZMod b) * (u⁻¹ : (ZMod b)ˣ)).val := ⟨_, rfl⟩
  have hxb : x < b := hx ▸ ZMod.val_lt _
  have hmod : ((a * x : ℕ) : ZMod b) = n := by
    rw [Nat.cast_mul, ← hu, hx, ZMod.natCast_zmod_val, mul_comm (n : ZMod b), ← mul_assoc,
      Units.mul_inv, one_mul]
  have hab' : a + b ≤ a * b := Nat.add_le_mul ha hb
  rcases le_or_gt (a * x) n with h | h
  · left
    have hd : b ∣ n - a * x := (ZMod.natCast_eq_zero_iff _ _).1 (by
      rw [Nat.cast_sub h, hmod, sub_self])
    obtain ⟨y, hy⟩ := hd
    exact ⟨x, y, by omega⟩
  · right
    have hd : b ∣ a * x - n := (ZMod.natCast_eq_zero_iff _ _).1 (by
      rw [Nat.cast_sub h.le, hmod, sub_self])
    obtain ⟨k, hk⟩ := hd
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · omega
      · exact hk0
    refine ⟨b - 1 - x, k - 1, ?_⟩
    have h1 : a * (b - 1 - x) = a * b - a - a * x := by
      rw [Nat.mul_sub, Nat.mul_sub, mul_one]
    have h2 : b * (k - 1) = b * k - b := by rw [Nat.mul_sub, mul_one]
    have h3 : a * x ≤ a * (b - 1) := Nat.mul_le_mul_left a (by omega)
    have h4 : b ≤ b * k := Nat.le_mul_of_pos_right b hk1
    rw [Nat.mul_sub, mul_one] at h3
    omega

open Classical in
/-- **Sylvester's count**: for coprime `a, b > 1`, exactly `(a − 1)(b − 1)/2` naturals are not of
the form `ax + by`, `x, y ≥ 0`: they all lie below the Frobenius number `ab − a − b`, and
`n ↦ ab − a − b − n` swaps the representable and the non-representable ones there. -/
theorem two_mul_card_not_rep {a b : ℕ} (hab : Nat.Coprime a b) (ha : 1 < a) (hb : 1 < b) :
    2 * ((Finset.range (a * b)).filter fun n => ¬ ∃ x y : ℕ, a * x + b * y = n).card =
      (a - 1) * (b - 1) := by
  classical
  have hab' : a + b ≤ a * b := Nat.add_le_mul ha hb
  obtain ⟨N, hN⟩ : ∃ N, N = a * b - a - b := ⟨_, rfl⟩
  -- the non-representable naturals are at most `N`
  have hfrob := (frobeniusNumber_iff.1 (frobeniusNumber_pair hab ha hb)).2
  have hbig : ∀ k, N < k → ∃ x y : ℕ, a * x + b * y = k := fun k hk => by
    have := hfrob k (hN ▸ hk)
    rw [AddSubmonoid.mem_closure_pair] at this
    obtain ⟨x, y, hxy⟩ := this
    exact ⟨x, y, by rw [← hxy]; simp [smul_eq_mul, mul_comm]⟩
  have hset : (Finset.range (a * b)).filter (fun n => ¬ ∃ x y : ℕ, a * x + b * y = n) =
      (Finset.range (N + 1)).filter (fun n => ¬ ∃ x y : ℕ, a * x + b * y = n) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, h⟩
      refine ⟨?_, h⟩
      by_contra hn
      exact h (hbig n (by omega))
    · rintro ⟨hn, h⟩; exact ⟨by omega, h⟩
  rw [hset]
  -- the involution `n ↦ N − n`
  have hinv : ((Finset.range (N + 1)).filter fun n => ¬ ∃ x y : ℕ, a * x + b * y = n).card =
      ((Finset.range (N + 1)).filter fun n => ∃ x y : ℕ, a * x + b * y = n).card := by
    refine Finset.card_bij' (fun n _ => N - n) (fun n _ => N - n) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      refine ⟨by omega, ?_⟩
      rcases rep_or_rep_sub hab ha hb n with h | h
      · exact absurd h hn.2
      · rw [← hN] at h; exact h
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      refine ⟨by omega, fun h => ?_⟩
      exact not_rep_and_rep_sub hab ha hb (hN ▸ (by omega : N - n ≤ N))
        ⟨h, by rw [← hN, show N - (N - n) = n by omega]; exact hn.2⟩
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn; omega
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn; omega
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
    (fun n => ∃ x y : ℕ, a * x + b * y = n)
  rw [Finset.card_range] at htot
  have : (a - 1) * (b - 1) = N + 1 := by
    rw [hN]
    have h1 : (a - 1) * (b - 1) = a * b - a - b + 1 := by
      obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
      have : (c + 1) * (d + 1) = c * d + c + d + 1 := by ring
      simp only [Nat.add_sub_cancel]
      omega
    exact h1
  omega

/-- The quadratic residues `r ∈ [1, p − 1]` of an odd prime `p` are `(p − 1)/2` in number, as the
quadratic character sums to `0`. -/
theorem two_mul_card_quadratic_residues {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    2 * ((Finset.Ioo 0 p).filter fun r : ℕ => IsSquare (r : ZMod p)).card = p - 1 := by
  classical
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  have hsum := quadraticChar_sum_zero hchar
  have hval : ∀ r ∈ Finset.Ioo 0 p, quadraticChar (ZMod p) (r : ZMod p) =
      if IsSquare (r : ZMod p) then 1 else -1 := fun r hr => by
    simp only [Finset.mem_Ioo] at hr
    have hr0 : (r : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => by have := Nat.le_of_dvd hr.1 h; omega
    split_ifs with h
    · exact (quadraticChar_one_iff_isSquare hr0).2 h
    · exact quadraticChar_neg_one_iff_not_isSquare.2 h
  -- the sum over `ZMod p` as a sum over `0, 1, …, p − 1`
  have hrange : ∑ a : ZMod p, quadraticChar (ZMod p) a =
      ∑ r ∈ Finset.range p, quadraticChar (ZMod p) (r : ZMod p) := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).two_le; omega⟩
    subst hq
    rw [← Fin.sum_univ_eq_sum_range (fun r => quadraticChar (ZMod (q + 1)) (r : ZMod (q + 1)))]
    refine Fintype.sum_equiv (Equiv.refl _) _ _ fun i => ?_
    simp only [Equiv.refl_apply]
    congr 1
    exact (Fin.cast_val_eq_self i).symm
  have hsplit : ∑ r ∈ Finset.range p, quadraticChar (ZMod p) (r : ZMod p) =
      ∑ r ∈ Finset.Ioo 0 p, quadraticChar (ZMod p) (r : ZMod p) := by
    have hr : Finset.range p = insert 0 (Finset.Ioo 0 p) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
      constructor
      · intro h; rcases Nat.eq_zero_or_pos r with h0 | h0
        · exact Or.inl h0
        · exact Or.inr ⟨h0, h⟩
      · rintro (h | h)
        · rw [h]; exact (Fact.out : p.Prime).pos
        · exact h.2
    rw [hr, Finset.sum_insert (by simp), Nat.cast_zero, quadraticChar_zero, zero_add]
  rw [hrange, hsplit, Finset.sum_congr rfl hval, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const] at hsum
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.Ioo 0 p)
    (fun r : ℕ => IsSquare (r : ZMod p))
  rw [Nat.card_Ioo] at htot
  simp only [nsmul_eq_mul, mul_one, mul_neg] at hsum
  omega

/-- **The quadratic residues of a prime `p ≡ 1 (mod 4)` add up to `p(p − 1)/4`**: `−1` is a square,
so `r ↦ p − r` permutes the residues in `[1, p − 1]`, and they are `(p − 1)/2` in number. -/
theorem four_mul_sum_quadratic_residues {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    4 * ∑ r ∈ (Finset.Ioo 0 p).filter (fun r : ℕ => IsSquare (r : ZMod p)), r = p * (p - 1) := by
  classical
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp
  have hneg : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
  have hcard := two_mul_card_quadratic_residues hp2
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (Finset.Ioo 0 p).filter (fun r : ℕ => IsSquare (r : ZMod p)) :=
    ⟨_, rfl⟩
  rw [← hQ] at hcard ⊢
  have hrefl : ∑ r ∈ Q, r = ∑ r ∈ Q, (p - r) := by
    refine Finset.sum_nbij' (fun r => p - r) (fun r => p - r) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [hQ, Finset.mem_filter, Finset.mem_Ioo] at hr ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.cast_sub hr.1.2.le, ZMod.natCast_self, zero_sub, neg_eq_neg_one_mul]
      exact hneg.mul hr.2
    · intro r hr
      simp only [hQ, Finset.mem_filter, Finset.mem_Ioo] at hr ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.cast_sub hr.1.2.le, ZMod.natCast_self, zero_sub, neg_eq_neg_one_mul]
      exact hneg.mul hr.2
    · intro r hr; simp only [hQ, Finset.mem_filter, Finset.mem_Ioo] at hr; omega
    · intro r hr; simp only [hQ, Finset.mem_filter, Finset.mem_Ioo] at hr; omega
    · intro r hr; simp only [hQ, Finset.mem_filter, Finset.mem_Ioo] at hr; omega
  have htwo : 2 * ∑ r ∈ Q, r = p * Q.card := by
    rw [two_mul]
    nth_rewrite 2 [hrefl]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun r hr => by
      simp only [hQ, Finset.mem_filter, Finset.mem_Ioo] at hr
      exact Nat.add_sub_cancel' hr.1.2.le, Finset.sum_const, smul_eq_mul, mul_comm]
  have : 4 * ∑ r ∈ Q, r = p * (2 * Q.card) := by rw [show 4 = 2 * 2 by rfl, mul_assoc, htwo]; ring
  rw [this, hcard]

end CliffordAnalysis
