/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Gegenbauer.Completeness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Order.Interval.Set.Infinite

/-!
# Rodrigues' formulas for the Gegenbauer polynomials

`Gegenbauer/Basic.lean` defines `C_k^μ ∈ ℝ[X]` by the three-term recurrence and proves the
derivative `d/dt C_{k+1}^μ = 2μ C_k^{μ+1}` and the differential equation.  This file proves
Rodrigues' formula [DLMF, (18.5.5) and Table 18.5.1], its Legendre and Chebyshev cases, and the
Rodrigues and derivative formulas of [BDS82, 11.1.2, p. 66].

## Main results

* `iterate_derivative_gegenbauerPolynomial` — `d^j/dt^j C_{k+j}^μ = 2^j (μ)_j C_k^{μ+j}`, every
  real `μ`, the iterate of [DLMF, (18.9.19)].
* `iteratedDeriv_one_sub_sq_rpow` — for every real `b`, on `(−1, 1)`,
  `d^j/dt^j (1 − t²)^b = (1 − t²)^{b−j} R_j^b(t)` with the polynomial `R_j^b`
  (`rodriguesPolynomial`) of `R_0^b = 1`, `R_{j+1}^b = (1 − X²) (R_j^b)' − 2(b − j) X R_j^b`;
  in `ℝ[X]`, `d^j/dt^j (1 − t²)^{m+j} = (1 − t²)^m R_j^{m+j}`
  (`iterate_derivative_one_sub_X_sq_pow`).
* `rodriguesPolynomial_gegenbauer` — for every real `μ`,
  `(2μ)_k R_k^{k+μ−1/2} = (−2)^k (μ + 1/2)_k k! C_k^μ` in `ℝ[X]`.
* `gegenbauerPolynomial_rodrigues_mul` — **Rodrigues' formula**, every real `μ`, on `(−1, 1)`:
  `(−2)^k (μ + 1/2)_k k! (1 − t²)^{μ−1/2} C_k^μ(t) = (2μ)_k d^k/dt^k (1 − t²)^{k+μ−1/2}`;
  `gegenbauerPolynomial_eq_rodrigues` divides it out whenever `(μ + 1/2)_k ≠ 0`:
  `C_k^μ(t) = (−1)^k (2μ)_k / (2^k k! (μ + 1/2)_k) (1 − t²)^{1/2−μ} d^k/dt^k (1 − t²)^{k+μ−1/2}`,
  the constant `1/κ_k` of [DLMF, Table 18.5.1]; `gegenbauerPolynomial_eq_rodrigues_of_lt` for
  `μ > −1/2`.
* `gegenbauerPolynomial_rodrigues_nat` — `μ = m + 1/2` in `ℝ[X]`:
  `(2m + 1)_k d^k/dt^k (1 − t²)^{m+k} = (−2)^k (m + 1)_k k! (1 − t²)^m C_k^{m+1/2}`.
* `gegenbauerPolynomial_half_eq_rodrigues` — **Legendre**:
  `C_k^{1/2} = (2^k k!)⁻¹ d^k/dt^k (t² − 1)^k` in `ℝ[X]`; `shiftedLegendre_comp_eq_rodrigues`
  for mathlib's `Polynomial.shiftedLegendre`, through
  `gegenbauerPolynomial_half_eq_shiftedLegendre`.
* `rodriguesPolynomial_chebyshev_T` — **Chebyshev**, the limit `μ → 0` that the normalization
  `C_k^0 = 0` loses: `R_k^{k−1/2} = (−2)^k (1/2)_k T_k`, through `C_n^1 = U_n`
  (`gegenbauerPolynomial_one_eq_chebyshev_U`).
* [BDS82, 11.1.2, p. 66], with `L_{k,n} = C_k^{(n−2)/2}/C_k^{(n−2)/2}(1)` for `n = m + 1 ≥ 3` and
  `L_{k,2} = T_k`: Rodrigues' formula
  `L_{k,m+1}(t) = (−1/2)^k Γ(m/2)/Γ(k + m/2) (1 − t²)^{(2−m)/2} d^k/dt^k (1 − t²)^{k+(m−2)/2}`
  (`gegenbauerPolynomial_div_eval_one_eq_rodrigues`, `m ≥ 2`; `chebyshev_T_eq_rodrigues`, `m = 1`)
  and the derivative formula
  `L_{k−j,2j+m+1}(t) = N(m+1, k)/N(2j+m+1, k−j) · Γ((m+1)/2)/Γ(j + (m+1)/2) ·
  2^{−j} L_{k,m+1}^{(j)}(t)`
  (`gegenbauerPolynomial_div_eval_one_eq_iterate_derivative`, `m ≥ 2`, `j ≤ k`;
  `gegenbauerPolynomial_div_eval_one_eq_iterate_derivative_chebyshev_T`, `m = 1`, `1 ≤ j ≤ k`),
  `N` the closed form printed on the same page (`harmonicDimensionFormula`), with
  `(n − 2) N(n, k) = (2k + n − 2) C_k^{(n−2)/2}(1)` (`sub_two_mul_harmonicDimensionFormula`).

## The route

`R_{j+1}^b` is read off from `d/dt [(1 − t²)^{b−j} R_j^b] = (1 − t²)^{b−j−1} R_{j+1}^b`.  With
`b = n + 1 + ν − 1/2`, one step is the operator `(1 − X²) y' − (2ν + 1) X y`, and on
`2ν C_n^{ν+1} = C_{n+1}^ν'` it is the Gegenbauer operator of `C_{n+1}^ν`, which gives
`−(n + 1)(n + 1 + 2ν) C_{n+1}^ν` [DLMF, (18.9.20)]; the induction divides by `2ν + n + 1`.  The
identity `(2μ)_k R_k = (−2)^k (μ + 1/2)_k k! C_k^μ` so holds for `μ > 0`; its coefficients are
polynomials in `μ` (`R_j^b` is defined over any commutative ring, `map_rodriguesPolynomial`), so it
holds for every `μ`.

## Hypotheses

The cleared forms hold for every real `μ`.  The divided form needs `(μ + 1/2)_k ≠ 0`, exactly
where its constant is defined; DLMF's `λ > −1/2`, `λ ≠ 0` is not needed.  At `μ = 0` the cleared
form reads `0 = 0` for `k ≥ 1` (`(0)_k = 0`, and `C_k^0 = 0` in this normalization); the limit is
the Chebyshev case.  Both [BDS82] rows need `C_k(1) ≠ 0`, true for `m ≥ 2`; `m = 1` is
Chebyshev, where [BDS82]'s `L_{k,2}` is `T_k`.  At the source's `m = 0` (`S⁰`), `Γ(m/2) = Γ(0)`
is undefined.

## Sources

[DLMF, (18.5.5), Table 18.5.1] (the `C_n^{(λ)}`, `P_n` and `T_n` rows; `λ > −1/2`, `λ ≠ 0` there),
(18.9.19), (18.9.20), checked online.  [BDS82, 11.1.2, p. 66], checked on the page image: in the
Rodrigues formula the normalizing factor is printed `Γ(n/2)` with `n` undefined, for `Γ(m/2)`, and
the exponent `k + (m − 2)/2` is typeset as the single fraction `(k + (m − 2))/2`; the statements
here are the corrected forms, and read as typeset the exponent fails already at `m = 2`, `k = 1`
(`gegenbauerPolynomial_div_eval_one_ne_printedRodrigues`).  The derivative formula is right as
printed.

See the reference key in the repository README.
-/

noncomputable section

open scoped BigOperators Topology

namespace CliffordAnalysis

open Polynomial Set

/-! ### Iterated derivatives -/

/-- **The iterated derivative**: `d^j/dt^j C_{k+j}^μ = 2^j (μ)_j C_k^{μ+j}`, the iterate of
[DLMF, (18.9.19)]. -/
theorem iterate_derivative_gegenbauerPolynomial (k : ℕ) :
    ∀ (j : ℕ) (μ : ℝ), derivative^[j] (gegenbauerPolynomial μ (k + j)) =
      C (2 ^ j * (ascPochhammer ℝ j).eval μ) * gegenbauerPolynomial (μ + j) k
  | 0, μ => by simp
  | j + 1, μ => by
      rw [Function.iterate_succ_apply, show k + (j + 1) = (k + j) + 1 by ring,
        derivative_gegenbauerPolynomial, iterate_derivative_C_mul,
        iterate_derivative_gegenbauerPolynomial k j (μ + 1), ← mul_assoc, ← C_mul,
        show μ + 1 + (j : ℝ) = μ + ((j + 1 : ℕ) : ℝ) by push_cast; ring,
        eval_ascPochhammer_succ_eq_mul_eval_add_one]
      congr 2
      ring

/-- `d^j/dt^j C_k^μ = 0` for `k < j`. -/
theorem iterate_derivative_gegenbauerPolynomial_of_lt (μ : ℝ) {j k : ℕ} (h : k < j) :
    derivative^[j] (gegenbauerPolynomial μ k) = 0 :=
  iterate_derivative_eq_zero ((natDegree_gegenbauerPolynomial_le μ k).trans_lt h)

/-! ### The Rodrigues polynomials -/

/-- The polynomial `R_j^b` with `d^j/dt^j (1 − t²)^b = (1 − t²)^{b − j} R_j^b(t)`:
`R_0^b = 1`, `R_{j+1}^b = (1 − X²) (R_j^b)' − 2(b − j) X R_j^b`.  Over any commutative ring,
so that its coefficients are polynomials in `b`. -/
def rodriguesPolynomial {R : Type*} [CommRing R] (b : R) : ℕ → R[X]
  | 0 => 1
  | j + 1 => (1 - X ^ 2) * derivative (rodriguesPolynomial b j) -
      C (2 * (b - j)) * X * rodriguesPolynomial b j

/-- `R_0^b = 1`. -/
@[simp]
theorem rodriguesPolynomial_zero {R : Type*} [CommRing R] (b : R) :
    rodriguesPolynomial b 0 = 1 := rfl

/-- The defining step `R_{j+1}^b = (1 − X²) (R_j^b)' − 2(b − j) X R_j^b`. -/
theorem rodriguesPolynomial_succ {R : Type*} [CommRing R] (b : R) (j : ℕ) :
    rodriguesPolynomial b (j + 1) = (1 - X ^ 2) * derivative (rodriguesPolynomial b j) -
      C (2 * (b - j)) * X * rodriguesPolynomial b j := rfl

/-- `R_j^b` commutes with ring homomorphisms. -/
theorem map_rodriguesPolynomial {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (b : R) :
    ∀ j, (rodriguesPolynomial b j).map f = rodriguesPolynomial (f b) j
  | 0 => by simp
  | j + 1 => by
      rw [rodriguesPolynomial_succ, rodriguesPolynomial_succ, ← map_rodriguesPolynomial f b j]
      simp [Polynomial.derivative_map, map_ofNat f 2]

/-- **The polynomial case**: `d^j/dt^j (1 − t²)^{m+j} = (1 − t²)^m R_j^{m+j}(t)`. -/
theorem iterate_derivative_one_sub_X_sq_pow (j : ℕ) : ∀ m : ℕ,
    derivative^[j] ((1 - X ^ 2 : ℝ[X]) ^ (m + j)) =
      (1 - X ^ 2) ^ m * rodriguesPolynomial ((m + j : ℕ) : ℝ) j := by
  induction j with
  | zero => intro m; simp
  | succ j ih =>
      intro m
      rw [Function.iterate_succ_apply', show m + (j + 1) = (m + 1) + j by ring, ih (m + 1),
        rodriguesPolynomial_succ,
        show (((m + 1 + j : ℕ) : ℝ) - j) = (m : ℝ) + 1 by push_cast; ring]
      simp only [derivative_mul, derivative_pow_succ, derivative_sub, derivative_one,
        derivative_X, map_mul, map_add, map_ofNat, map_natCast, map_one]
      push_cast
      ring

/-! ### The smooth identity on `(−1, 1)` -/

/-- **`d^j/dt^j (1 − t²)^b = (1 − t²)^{b − j} R_j^b(t)` on `(−1, 1)`**, for every real `b`. -/
theorem iteratedDeriv_one_sub_sq_rpow (b : ℝ) (j : ℕ) :
    EqOn (iteratedDeriv j fun s : ℝ => (1 - s ^ 2) ^ b)
      (fun t => (1 - t ^ 2) ^ (b - j) * (rodriguesPolynomial b j).eval t) (Ioo (-1) 1) := by
  induction j with
  | zero => intro t _; simp
  | succ j ih =>
      intro t ht
      have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hev : (iteratedDeriv j fun s : ℝ => (1 - s ^ 2) ^ b) =ᶠ[𝓝 t]
          fun s => (1 - s ^ 2) ^ (b - j) * (rodriguesPolynomial b j).eval s :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) ih
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_sub 1
      have h2 : HasDerivAt (fun s => (1 - s ^ 2) ^ (b - j) * (rodriguesPolynomial b j).eval s)
          _ t := (h1.rpow_const (p := b - j) (Or.inl hpos.ne')).mul
        (Polynomial.hasDerivAt (rodriguesPolynomial b j) t)
      rw [h2.deriv, rodriguesPolynomial_succ]
      simp only [eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C]
      rw [show b - ((j + 1 : ℕ) : ℝ) = (b - j) - 1 by push_cast; ring,
        Real.rpow_sub_one hpos.ne' (b - j)]
      field_simp
      ring

/-! ### Rodrigues' formula as a polynomial identity -/

/-- The induction behind Rodrigues' formula, away from `2ν ∈ {−1, −2, …}`: by the derivative
`C_{n+1}^ν' = 2ν C_n^{ν+1}` and the Gegenbauer equation for `C_{n+1}^ν`. -/
private theorem rodriguesPolynomial_gegenbauer_aux : ∀ (n : ℕ) (ν : ℝ),
    (∀ i : ℕ, 2 * ν + i + 1 ≠ 0) →
    C ((ascPochhammer ℝ n).eval (2 * ν)) * rodriguesPolynomial ((n : ℝ) + ν - 1 / 2) n =
      C ((-2) ^ n * (ascPochhammer ℝ n).eval (ν + 1 / 2) * n.factorial) *
        gegenbauerPolynomial ν n
  | 0, ν, _ => by simp
  | n + 1, ν, hν => by
      have ih := rodriguesPolynomial_gegenbauer_aux n (ν + 1) fun i => by
        have := hν (i + 2)
        push_cast at this ⊢
        contrapose! this
        linarith
      rw [show (n : ℝ) + (ν + 1) - 1 / 2 = ((n + 1 : ℕ) : ℝ) + ν - 1 / 2 by push_cast; ring] at ih
      set b : ℝ := ((n + 1 : ℕ) : ℝ) + ν - 1 / 2 with hb
      set Q := rodriguesPolynomial b n
      have hc := hν n
      refine Polynomial.funext fun t => ?_
      have E1 := congrArg (eval t) ih
      have E1' := congrArg (fun p => (derivative p).eval t) ih
      have H2 := congrArg (eval t) (derivative_gegenbauerPolynomial ν n)
      have H2' := congrArg (fun p => (derivative p).eval t) (derivative_gegenbauerPolynomial ν n)
      have H3 := gegenbauerPolynomial_differentialEquation_eval ν (n + 1) t
      simp only [derivative_C_mul, eval_mul, eval_C] at E1 E1' H2 H2'
      have HP : (ascPochhammer ℝ (n + 1)).eval (2 * ν) * (2 * ν + ((n + 1 : ℕ) : ℝ)) =
          2 * ν * ((2 * ν + 1) * (ascPochhammer ℝ n).eval (2 * (ν + 1))) := by
        rw [← ascPochhammer_succ_eval, eval_ascPochhammer_succ_eq_mul_eval_add_one,
          eval_ascPochhammer_succ_eq_mul_eval_add_one, show 2 * ν + 1 + 1 = 2 * (ν + 1) by ring]
      have HR : (ascPochhammer ℝ (n + 1)).eval (ν + 1 / 2) =
          (ν + 1 / 2) * (ascPochhammer ℝ n).eval (ν + 1 + 1 / 2) := by
        rw [eval_ascPochhammer_succ_eq_mul_eval_add_one, show ν + 1 / 2 + 1 = ν + 1 + 1 / 2 by ring]
      rw [rodriguesPolynomial_succ]
      simp only [eval_mul, eval_sub, eval_C, eval_one, eval_pow, eval_X]
      rw [HR, Nat.factorial_succ, show b - (n : ℝ) = ν + 1 / 2 by rw [hb]; push_cast; ring]
      push_cast at HP hc H3 ⊢
      have key : (2 * ν + n + 1) * ((ascPochhammer ℝ (n + 1)).eval (2 * ν) *
          ((1 - t ^ 2) * (derivative Q).eval t - 2 * (ν + 1 / 2) * t * Q.eval t) -
          (-2) ^ (n + 1) * ((ν + 1 / 2) * (ascPochhammer ℝ n).eval (ν + 1 + 1 / 2)) *
            (((n : ℝ) + 1) * n.factorial) * (gegenbauerPolynomial ν (n + 1)).eval t) = 0 := by
        linear_combination ((1 - t ^ 2) * (derivative Q).eval t - (2 * ν + 1) * t * Q.eval t) * HP
          + 2 * ν * (2 * ν + 1) * (1 - t ^ 2) * E1' - 2 * ν * (2 * ν + 1) ^ 2 * t * E1
          + (2 * ν + 1) * ((-2) ^ n * (ascPochhammer ℝ n).eval (ν + 1 + 1 / 2) * n.factorial) *
            (-(1 - t ^ 2) * H2' + (2 * ν + 1) * t * H2 + H3)
      rcases mul_eq_zero.mp key with h | h
      · exact absurd (by linarith) hc
      · linear_combination h

/-- **Rodrigues' formula, polynomial form**, for every real `μ`:
`(2μ)_k R_k^{k+μ−1/2} = (−2)^k (μ + 1/2)_k k! C_k^μ`.  Both sides have coefficients polynomial
in `μ`; the identity is `rodriguesPolynomial_gegenbauer_aux` for `μ > 0`, hence everywhere. -/
theorem rodriguesPolynomial_gegenbauer (μ : ℝ) (k : ℕ) :
    C ((ascPochhammer ℝ k).eval (2 * μ)) * rodriguesPolynomial ((k : ℝ) + μ - 1 / 2) k =
      C ((-2) ^ k * (ascPochhammer ℝ k).eval (μ + 1 / 2) * k.factorial) *
        gegenbauerPolynomial μ k := by
  ext i
  -- the `i`-th coefficient of the difference, as a polynomial in `μ`
  set Rg : ℝ[X][X] := rodriguesPolynomial (C (k : ℝ) + X - C (1 / 2)) k
  set G : ℝ[X] := if i ≤ k ∧ Even (k - i) then
    C ((-1) ^ ((k - i) / 2) * 2 ^ i / ((((k - i) / 2).factorial : ℝ) * (i.factorial : ℝ))) *
      ascPochhammer ℝ (i + (k - i) / 2) else 0
  set Φ : ℝ[X] := (ascPochhammer ℝ k).comp (C 2 * X) * Rg.coeff i -
    C ((-2) ^ k * (k.factorial : ℝ)) * (ascPochhammer ℝ k).comp (X + C (1 / 2)) * G
  have hΦ : ∀ ν : ℝ, Φ.eval ν =
      (C ((ascPochhammer ℝ k).eval (2 * ν)) *
          rodriguesPolynomial ((k : ℝ) + ν - 1 / 2) k).coeff i -
        (C ((-2) ^ k * (ascPochhammer ℝ k).eval (ν + 1 / 2) * k.factorial) *
          gegenbauerPolynomial ν k).coeff i := by
    intro ν
    have hR : rodriguesPolynomial ((k : ℝ) + ν - 1 / 2) k = Rg.map (evalRingHom ν) := by
      rw [map_rodriguesPolynomial]
      simp
    rw [coeff_C_mul, coeff_C_mul, hR, coeff_map, coeff_gegenbauerPolynomial]
    simp only [Φ, G, eval_sub, eval_mul, eval_comp, eval_C, eval_X, eval_add, coe_evalRingHom]
    split_ifs
    · simp only [gegenbauerPolynomialCoeff, eval_mul, eval_C]
      ring
    · simp
  have hzero : Φ = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Φ ((Set.Ioi_infinite (0 : ℝ)).mono ?_)
    intro ν (hν : 0 < ν)
    change Φ.eval ν = 0
    rw [hΦ, rodriguesPolynomial_gegenbauer_aux k ν fun i => by positivity, sub_self]
  have h := hΦ μ
  rw [hzero, eval_zero] at h
  linarith

/-! ### Rodrigues' formula on `(−1, 1)` -/

/-- **Rodrigues' formula, cleared of denominators**, for every real `μ`: on `(−1, 1)`,
`(−2)^k (μ + 1/2)_k k! (1 − t²)^{μ−1/2} C_k^μ(t) = (2μ)_k d^k/dt^k (1 − t²)^{k+μ−1/2}`. -/
theorem gegenbauerPolynomial_rodrigues_mul (μ : ℝ) (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    (-2) ^ k * (ascPochhammer ℝ k).eval (μ + 1 / 2) * k.factorial * (1 - t ^ 2) ^ (μ - 1 / 2) *
        (gegenbauerPolynomial μ k).eval t =
      (ascPochhammer ℝ k).eval (2 * μ) *
        iteratedDeriv k (fun s : ℝ => (1 - s ^ 2) ^ ((k : ℝ) + μ - 1 / 2)) t := by
  rw [iteratedDeriv_one_sub_sq_rpow _ k ht, show (k : ℝ) + μ - 1 / 2 - k = μ - 1 / 2 by ring]
  have h := congrArg (eval t) (rodriguesPolynomial_gegenbauer μ k)
  simp only [eval_mul, eval_C] at h
  linear_combination (-(1 - t ^ 2) ^ (μ - 1 / 2)) * h

/-- **Rodrigues' formula** [DLMF, (18.5.5) and Table 18.5.1]: on `(−1, 1)`, whenever
`(μ + 1/2)_k ≠ 0`,
`C_k^μ(t) = (−1)^k (2μ)_k / (2^k k! (μ + 1/2)_k) (1 − t²)^{1/2−μ} d^k/dt^k (1 − t²)^{k+μ−1/2}`,
i.e. `C_k^μ = (κ_k w)⁻¹ d^k/dt^k (w F^k)` with `w = (1 − t²)^{μ−1/2}`, `F = 1 − t²`,
`κ_k = (−2)^k (μ + 1/2)_k k! / (2μ)_k`. -/
theorem gegenbauerPolynomial_eq_rodrigues {μ : ℝ} {k : ℕ}
    (hμ : (ascPochhammer ℝ k).eval (μ + 1 / 2) ≠ 0) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    (gegenbauerPolynomial μ k).eval t =
      (-1) ^ k * (ascPochhammer ℝ k).eval (2 * μ) /
          (2 ^ k * k.factorial * (ascPochhammer ℝ k).eval (μ + 1 / 2)) *
        (1 - t ^ 2) ^ (1 / 2 - μ) *
        iteratedDeriv k (fun s : ℝ => (1 - s ^ 2) ^ ((k : ℝ) + μ - 1 / 2)) t := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hw : (1 - t ^ 2) ^ (1 / 2 - μ) * (1 - t ^ 2) ^ (μ - 1 / 2) = 1 := by
    rw [← Real.rpow_add hpos, show 1 / 2 - μ + (μ - 1 / 2) = 0 by ring, Real.rpow_zero]
  have h := gegenbauerPolynomial_rodrigues_mul μ k ht
  rw [show ∀ a b c d e : ℝ, a * b / c * d * e = a / c * d * (b * e) by intros; ring, ← h]
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hc : (-1) ^ k / (2 ^ k * k.factorial * (ascPochhammer ℝ k).eval (μ + 1 / 2)) *
      ((-2) ^ k * (ascPochhammer ℝ k).eval (μ + 1 / 2) * k.factorial) = 1 := by
    rw [show (-2 : ℝ) ^ k = (-1) ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
    generalize (ascPochhammer ℝ k).eval (μ + 1 / 2) = A at hμ ⊢
    have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    field_simp
    linear_combination hsq
  linear_combination (-(gegenbauerPolynomial μ k).eval t) * hc -
    ((-1) ^ k / (2 ^ k * k.factorial * (ascPochhammer ℝ k).eval (μ + 1 / 2)) *
      ((-2) ^ k * (ascPochhammer ℝ k).eval (μ + 1 / 2) * k.factorial) *
        (gegenbauerPolynomial μ k).eval t) * hw

/-- Rodrigues' formula for `μ > −1/2` [DLMF, Table 18.5.1], where `(μ + 1/2)_k > 0`. -/
theorem gegenbauerPolynomial_eq_rodrigues_of_lt {μ : ℝ} (hμ : -1 / 2 < μ) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-1) 1) :
    (gegenbauerPolynomial μ k).eval t =
      (-1) ^ k * (ascPochhammer ℝ k).eval (2 * μ) /
          (2 ^ k * k.factorial * (ascPochhammer ℝ k).eval (μ + 1 / 2)) *
        (1 - t ^ 2) ^ (1 / 2 - μ) *
        iteratedDeriv k (fun s : ℝ => (1 - s ^ 2) ^ ((k : ℝ) + μ - 1 / 2)) t :=
  gegenbauerPolynomial_eq_rodrigues (ascPochhammer_pos k _ (by linarith)).ne' ht

/-! ### Half-integer `μ`: Rodrigues' formula in `ℝ[X]`, and Legendre -/

/-- **Rodrigues' formula for `μ = m + 1/2`**, where `(1 − t²)^{k+μ−1/2}` is a polynomial:
`(2m + 1)_k d^k/dt^k (1 − t²)^{m+k} = (−2)^k (m + 1)_k k! (1 − t²)^m C_k^{m+1/2}` in `ℝ[X]`. -/
theorem gegenbauerPolynomial_rodrigues_nat (m k : ℕ) :
    C ((ascPochhammer ℝ k).eval (2 * (m : ℝ) + 1)) * derivative^[k] ((1 - X ^ 2 : ℝ[X]) ^ (m + k)) =
      C ((-2) ^ k * (ascPochhammer ℝ k).eval ((m : ℝ) + 1) * k.factorial) * (1 - X ^ 2) ^ m *
        gegenbauerPolynomial ((m : ℝ) + 1 / 2) k := by
  have h := rodriguesPolynomial_gegenbauer ((m : ℝ) + 1 / 2) k
  rw [show (k : ℝ) + ((m : ℝ) + 1 / 2) - 1 / 2 = ((m + k : ℕ) : ℝ) by push_cast; ring,
    show 2 * ((m : ℝ) + 1 / 2) = 2 * m + 1 by ring,
    show (m : ℝ) + 1 / 2 + 1 / 2 = m + 1 by ring] at h
  rw [iterate_derivative_one_sub_X_sq_pow, mul_left_comm, h]
  ring

/-- **Rodrigues' formula for the Legendre polynomials** [DLMF, (18.5.5) and Table 18.5.1]:
`P_k = C_k^{1/2} = (2^k k!)⁻¹ d^k/dt^k (t² − 1)^k`, in `ℝ[X]`. -/
theorem gegenbauerPolynomial_half_eq_rodrigues (k : ℕ) :
    gegenbauerPolynomial (1 / 2) k =
      C ((2 ^ k * (k.factorial : ℝ))⁻¹) * derivative^[k] ((X ^ 2 - 1 : ℝ[X]) ^ k) := by
  have h := gegenbauerPolynomial_rodrigues_nat 0 k
  simp only [Nat.cast_zero, zero_add, mul_zero, pow_zero, mul_one, ascPochhammer_eval_one] at h
  have hX : (X ^ 2 - 1 : ℝ[X]) ^ k = C ((-1) ^ k) * (1 - X ^ 2) ^ k := by
    rw [← neg_sub, neg_pow, map_pow, map_neg, map_one]
  rw [hX, iterate_derivative_C_mul]
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  refine Polynomial.funext fun t => ?_
  have h' := congrArg (eval t) h
  simp only [eval_mul, eval_C] at h' ⊢
  rw [show (-2 : ℝ) ^ k = (-1) ^ k * 2 ^ k by rw [← mul_pow]; norm_num] at h'
  have h'' : (derivative^[k] ((1 - X ^ 2 : ℝ[X]) ^ k)).eval t =
      (-1) ^ k * 2 ^ k * k.factorial * (gegenbauerPolynomial (1 / 2) k).eval t := by
    apply mul_left_cancel₀ hf
    linear_combination h'
  have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  field_simp
  linear_combination (-(-1 : ℝ) ^ k) * h'' - 2 ^ k * k.factorial *
    (gegenbauerPolynomial (1 / 2) k).eval t * hsq

/-- Rodrigues' formula for mathlib's shifted Legendre polynomial `P̃_k`
(`Polynomial.shiftedLegendre`, whose own Rodrigues formula is
`Polynomial.factorial_mul_shiftedLegendre_eq`):
`P̃_k((1 − t)/2) = (2^k k!)⁻¹ d^k/dt^k (t² − 1)^k`. -/
theorem shiftedLegendre_comp_eq_rodrigues (k : ℕ) :
    ((shiftedLegendre k).map (Int.castRingHom ℝ)).comp (C (-1 / 2) * X + C (1 / 2)) =
      C ((2 ^ k * (k.factorial : ℝ))⁻¹) * derivative^[k] ((X ^ 2 - 1 : ℝ[X]) ^ k) := by
  rw [← gegenbauerPolynomial_half_eq_shiftedLegendre, gegenbauerPolynomial_half_eq_rodrigues]

/-! ### Chebyshev: the limit `μ = 0` -/

/-- `C_n^1 = U_n`, the Chebyshev polynomial of the second kind [DLMF, (18.7.4)]. -/
theorem gegenbauerPolynomial_one_eq_chebyshev_U : ∀ n : ℕ,
    gegenbauerPolynomial 1 n = Chebyshev.U ℝ n
  | 0 => by simp
  | 1 => by simp [C_ofNat]
  | n + 2 => by
      rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Chebyshev.U_add_two,
        show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        ← gegenbauerPolynomial_one_eq_chebyshev_U (n + 1),
        ← gegenbauerPolynomial_one_eq_chebyshev_U n, gegenbauerPolynomial_add_two]
      refine Polynomial.funext fun t => ?_
      simp only [eval_mul, eval_sub, eval_C, eval_X, eval_ofNat]
      have : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring

/-- `(2)_n = (n + 1)!`. -/
theorem ascPochhammer_eval_two (n : ℕ) :
    (ascPochhammer ℝ n).eval 2 = ((n + 1).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (n + 1)]
      push_cast
      ring

/-- **The Chebyshev case of the Rodrigues polynomials**:
`R_k^{k−1/2} = (−2)^k (1/2)_k T_k`, i.e. `d^k/dt^k (1 − t²)^{k−1/2} = (−2)^k (1/2)_k
(1 − t²)^{−1/2} T_k(t)` [DLMF, Table 18.5.1].  At `μ = 0` `rodriguesPolynomial_gegenbauer` is
`0 = 0`; this is the limit it loses. -/
theorem rodriguesPolynomial_chebyshev_T (k : ℕ) :
    rodriguesPolynomial ((k : ℝ) - 1 / 2) k =
      C ((-2) ^ k * (ascPochhammer ℝ k).eval (1 / 2)) * Chebyshev.T ℝ k := by
  rcases k with _ | n
  · simp
  have h := rodriguesPolynomial_gegenbauer 1 n
  rw [show (n : ℝ) + 1 - 1 / 2 = ((n + 1 : ℕ) : ℝ) - 1 / 2 by push_cast; ring,
    show (2 : ℝ) * 1 = 2 by norm_num, ascPochhammer_eval_two,
    gegenbauerPolynomial_one_eq_chebyshev_U] at h
  have hT := Chebyshev.add_one_mul_T_eq_poly_in_U (R := ℝ) n
  rw [rodriguesPolynomial_succ, show ((n + 1 : ℕ) : ℝ) - 1 / 2 - n = 1 / 2 by push_cast; ring,
    show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring]
  set Q := rodriguesPolynomial (((n + 1 : ℕ) : ℝ) - 1 / 2) n
  refine Polynomial.funext fun t => ?_
  have E1 := congrArg (eval t) h
  have E1' := congrArg (fun p => (derivative p).eval t) h
  have HT := congrArg (eval t) hT
  simp only [derivative_C_mul, eval_mul, eval_C, eval_sub, eval_add, eval_X, eval_one, eval_pow,
    eval_intCast] at E1 E1' HT
  have HR : (ascPochhammer ℝ (n + 1)).eval (1 / 2) =
      1 / 2 * (ascPochhammer ℝ n).eval (1 + 1 / 2) := by
    rw [eval_ascPochhammer_succ_eq_mul_eval_add_one, show (1 / 2 : ℝ) + 1 = 1 + 1 / 2 by ring]
  simp only [eval_mul, eval_sub, eval_C, eval_one, eval_pow, eval_X]
  rw [HR]
  push_cast at E1 E1' HT
  have hf : (((n + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hf
  rw [Nat.factorial_succ] at E1 E1' ⊢
  push_cast at E1 E1' ⊢
  linear_combination (1 - t ^ 2) * E1' - t * E1 +
    (-2) ^ n * (ascPochhammer ℝ n).eval (1 + 1 / 2) * n.factorial * HT

/-! ### The formulas of [BDS82, 11.1.2] -/

/-- `C_k^μ(1) = (2μ)_k/k!` [DLMF, Table 18.6.1] (also `gegenbauerPolynomial_eval_one` of
`Spherical/Zonal.lean`, which this file does not import). -/
private theorem gegenbauerPolynomial_eval_one_aux (μ : ℝ) :
    ∀ k : ℕ, (gegenbauerPolynomial μ k).eval 1 =
      (ascPochhammer ℝ k).eval (2 * μ) / (k.factorial : ℝ)
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
      have h1 : (ascPochhammer ℝ (k + 1)).eval (2 * μ) =
          (ascPochhammer ℝ k).eval (2 * μ) * (2 * μ + k) := ascPochhammer_succ_eval _ _
      have h2 : (ascPochhammer ℝ (k + 2)).eval (2 * μ) =
          (ascPochhammer ℝ k).eval (2 * μ) * (2 * μ + k) * (2 * μ + (k + 1 : ℕ)) := by
        rw [ascPochhammer_succ_eval, h1]
      rw [gegenbauerPolynomial_add_two, eval_mul, eval_sub, eval_mul, eval_mul, eval_mul, eval_C,
        eval_C, eval_C, eval_X, gegenbauerPolynomial_eval_one_aux μ (k + 1),
        gegenbauerPolynomial_eval_one_aux μ k, h1, h2]
      have f1 : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
        push_cast [Nat.factorial_succ]; ring
      have f2 : ((k + 2).factorial : ℝ) = (k + 2) * (k + 1) * k.factorial := by
        push_cast [Nat.factorial_succ]; ring
      rw [f1, f2]
      push_cast
      have : (0 : ℝ) < k.factorial := by positivity
      field_simp
      ring

/-- `Γ(x + n) = (x)_n Γ(x)` for `x > 0`. -/
theorem Gamma_add_nat_eq_ascPochhammer_mul {x : ℝ} (hx : 0 < x) :
    ∀ n : ℕ, Real.Gamma (x + n) = (ascPochhammer ℝ n).eval x * Real.Gamma x
  | 0 => by simp
  | n + 1 => by
      rw [ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc,
        Real.Gamma_add_one (by positivity : x + n ≠ 0), Gamma_add_nat_eq_ascPochhammer_mul hx n]
      ring

/-- The closed form of the dimension `N(n, k)` of the spherical harmonics of degree `k` on
`S^{n−1}` printed in [BDS82, 11.1.1, p. 66], with `n = m + 1`:
`N(m + 1, k) = (2k + m − 1) Γ(k + m − 1) / (Γ(k + 1) Γ(m))` for `k ≥ 1`, and `1` for `k = 0`. -/
def harmonicDimensionFormula (n k : ℕ) : ℝ :=
  if k = 0 then 1 else
    (2 * k + n - 2) * Real.Gamma (k + n - 2) / (Real.Gamma (k + 1) * Real.Gamma (n - 1))

/-- **`N(n, k)` against `C_k^{(n−2)/2}(1)`**: for `n ≥ 3`,
`(n − 2) N(n, k) = (2k + n − 2) C_k^{(n−2)/2}(1)` (the same product as `dim H_k` in
`finrank_scalarHarmonic_mul_eq`, `Spherical/Zonal.lean`). -/
theorem sub_two_mul_harmonicDimensionFormula {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    ((n : ℝ) - 2) * harmonicDimensionFormula n k =
      (2 * k + n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 := by
  rw [gegenbauerPolynomial_eval_one_aux, show 2 * (((n : ℝ) - 2) / 2) = (n : ℝ) - 2 by ring,
    harmonicDimensionFormula]
  have hx : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  split_ifs with hk
  · subst hk
    simp
  · rw [show (k : ℝ) + n - 2 = ((n : ℝ) - 2) + k by ring, Gamma_add_nat_eq_ascPochhammer_mul hx,
      show (n : ℝ) - 1 = ((n : ℝ) - 2) + 1 by ring, Real.Gamma_add_one hx.ne',
      Real.Gamma_nat_eq_factorial]
    have hG : 0 < Real.Gamma ((n : ℝ) - 2) := Real.Gamma_pos_of_pos hx
    have : (0 : ℝ) < k.factorial := by positivity
    field_simp

/-- **Rodrigues' formula of [BDS82, 11.1.2, p. 66]**, `m ≥ 2`: with `n = m + 1` and
`L_{k,m+1} = C_k^{(n−2)/2}/C_k^{(n−2)/2}(1)`, on `(−1, 1)`,
`L_{k,m+1}(t) = (−1/2)^k Γ(m/2)/Γ(k + m/2) (1 − t²)^{(2−m)/2} d^k/dt^k (1 − t²)^{k+(m−2)/2}`.
The source prints `Γ(n/2)` for `Γ(m/2)` and typesets the last exponent as `(k + (m − 2))/2`. -/
theorem gegenbauerPolynomial_div_eval_one_eq_rodrigues {m : ℕ} (hm : 2 ≤ m) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-1) 1) :
    (gegenbauerPolynomial ((((m + 1 : ℕ) : ℝ) - 2) / 2) k).eval t /
        (gegenbauerPolynomial ((((m + 1 : ℕ) : ℝ) - 2) / 2) k).eval 1 =
      (-1 / 2) ^ k * (Real.Gamma ((m : ℝ) / 2) / Real.Gamma (k + (m : ℝ) / 2)) *
        (1 - t ^ 2) ^ ((2 - (m : ℝ)) / 2) *
        iteratedDeriv k (fun s : ℝ => (1 - s ^ 2) ^ ((k : ℝ) + ((m : ℝ) - 2) / 2)) t := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set μ : ℝ := (((m + 1 : ℕ) : ℝ) - 2) / 2 with hμ
  have hμm : μ = ((m : ℝ) - 1) / 2 := by rw [hμ]; push_cast; ring
  have hA : 0 < (ascPochhammer ℝ k).eval (μ + 1 / 2) := ascPochhammer_pos k _ (by linarith)
  have hB : 0 < (ascPochhammer ℝ k).eval (2 * μ) := ascPochhammer_pos k _ (by linarith)
  rw [gegenbauerPolynomial_eq_rodrigues hA.ne' ht, gegenbauerPolynomial_eval_one_aux,
    show (k : ℝ) + ((m : ℝ) - 2) / 2 = (k : ℝ) + μ - 1 / 2 by rw [hμm]; ring,
    show (2 - (m : ℝ)) / 2 = 1 / 2 - μ by rw [hμm]; ring,
    show (k : ℝ) + (m : ℝ) / 2 = (m : ℝ) / 2 + k by ring,
    Gamma_add_nat_eq_ascPochhammer_mul (by linarith : (0 : ℝ) < (m : ℝ) / 2),
    show (m : ℝ) / 2 = μ + 1 / 2 by rw [hμm]; ring]
  have hG : 0 < Real.Gamma (μ + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hf : (0 : ℝ) < k.factorial := by positivity
  rw [div_pow]
  generalize Real.Gamma (μ + 1 / 2) = G at hG ⊢
  generalize (ascPochhammer ℝ k).eval (μ + 1 / 2) = A at hA ⊢
  field_simp

/-- **The exponent of [BDS82, 11.1.2, p. 66] as typeset is wrong**: read as `(k + (m − 2))/2`,
the formula fails at `m = 2`, `k = 1`, `t = 1/2`, where `L_{1,3}(t) = t` (and the prefactor
`Γ(m/2)/Γ(k + m/2)` is `1`), while `−(1/2) d/dt (1 − t²)^{1/2}` at `1/2` is `1/(2√3)`. -/
theorem gegenbauerPolynomial_div_eval_one_ne_printedRodrigues :
    (gegenbauerPolynomial ((((2 + 1 : ℕ) : ℝ) - 2) / 2) 1).eval (1 / 2) /
        (gegenbauerPolynomial ((((2 + 1 : ℕ) : ℝ) - 2) / 2) 1).eval 1 ≠
      (-1 / 2) ^ 1 * (Real.Gamma ((2 : ℝ) / 2) / Real.Gamma (1 + (2 : ℝ) / 2)) *
        (1 - (1 / 2 : ℝ) ^ 2) ^ ((2 - (2 : ℝ)) / 2) *
        iteratedDeriv 1 (fun s : ℝ => (1 - s ^ 2) ^ (((1 : ℝ) + ((2 : ℝ) - 2)) / 2)) (1 / 2) := by
  have ht : (1 / 2 : ℝ) ∈ Ioo (-1) 1 := ⟨by norm_num, by norm_num⟩
  rw [iteratedDeriv_one_sub_sq_rpow _ 1 ht]
  simp only [gegenbauerPolynomial_one, rodriguesPolynomial_succ, rodriguesPolynomial_zero,
    derivative_one, mul_zero, zero_sub, mul_one, eval_neg, eval_mul, eval_C, eval_X]
  norm_num [Real.Gamma_one, Real.Gamma_two]
  intro h
  have hx : ((3 / 4 : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = 4 / 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (3 / 4 : ℝ) ^ (-(1 / 2) : ℝ) = 2 := by linarith
  rw [h2] at hx
  norm_num at hx

/-- **Rodrigues' formula of [BDS82, 11.1.2, p. 66] at `m = 1`**, where `L_{k,2} = T_k`: on
`(−1, 1)`, `T_k(t) = (−1/2)^k Γ(1/2)/Γ(k + 1/2) (1 − t²)^{1/2} d^k/dt^k (1 − t²)^{k−1/2}`
[DLMF, Table 18.5.1]. -/
theorem chebyshev_T_eq_rodrigues (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    (Chebyshev.T ℝ k).eval t =
      (-1 / 2) ^ k * (Real.Gamma (1 / 2) / Real.Gamma (k + 1 / 2)) * (1 - t ^ 2) ^ (1 / 2 : ℝ) *
        iteratedDeriv k (fun s : ℝ => (1 - s ^ 2) ^ ((k : ℝ) - 1 / 2)) t := by
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [iteratedDeriv_one_sub_sq_rpow _ k ht, rodriguesPolynomial_chebyshev_T,
    show (k : ℝ) + 1 / 2 = 1 / 2 + k by ring,
    Gamma_add_nat_eq_ascPochhammer_mul (by norm_num : (0 : ℝ) < 1 / 2),
    show (k : ℝ) - 1 / 2 - k = -(1 / 2) by ring]
  simp only [eval_mul, eval_C]
  rw [Real.rpow_neg hpos.le]
  have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hA : 0 < (ascPochhammer ℝ k).eval (1 / 2 : ℝ) := ascPochhammer_pos k _ (by norm_num)
  have hw : 0 < (1 - t ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hpos _
  have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [div_pow, show (-2 : ℝ) ^ k = (-1) ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
  field_simp
  linear_combination (-(Chebyshev.T ℝ k).eval t) * hsq

/-- **The derivative formula of [BDS82, 11.1.2, p. 66]**, `m ≥ 2`: with
`L_{k,n} = C_k^{(n−2)/2}/C_k^{(n−2)/2}(1)`, for `j ≤ k`,
`L_{k−j,2j+m+1}(t) = N(m+1, k)/N(2j+m+1, k−j) · Γ((m+1)/2)/Γ(j + (m+1)/2) ·
2^{−j} L_{k,m+1}^{(j)}(t)`,
`N` the closed form `harmonicDimensionFormula` printed on the same page. -/
theorem gegenbauerPolynomial_div_eval_one_eq_iterate_derivative {m j k : ℕ} (hm : 2 ≤ m)
    (hjk : j ≤ k) (t : ℝ) :
    (gegenbauerPolynomial ((((2 * j + m + 1 : ℕ) : ℝ) - 2) / 2) (k - j)).eval t /
        (gegenbauerPolynomial ((((2 * j + m + 1 : ℕ) : ℝ) - 2) / 2) (k - j)).eval 1 =
      harmonicDimensionFormula (m + 1) k / harmonicDimensionFormula (2 * j + m + 1) (k - j) *
        (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma (j + ((m : ℝ) + 1) / 2)) * (2 ^ j)⁻¹ *
        ((derivative^[j] (gegenbauerPolynomial ((((m + 1 : ℕ) : ℝ) - 2) / 2) k)).eval t /
          (gegenbauerPolynomial ((((m + 1 : ℕ) : ℝ) - 2) / 2) k).eval 1) := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + j := ⟨k - j, by omega⟩
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hN1 := sub_two_mul_harmonicDimensionFormula (n := m + 1) (by omega) (l + j)
  have hN2 := sub_two_mul_harmonicDimensionFormula (n := 2 * j + m + 1) (by omega) l
  rw [Nat.add_sub_cancel]
  set μ : ℝ := (((m + 1 : ℕ) : ℝ) - 2) / 2 with hμ
  have hμm : μ = ((m : ℝ) - 1) / 2 := by rw [hμ]; push_cast; ring
  have hμ' : (((2 * j + m + 1 : ℕ) : ℝ) - 2) / 2 = μ + j := by rw [hμm]; push_cast; ring
  rw [hμ'] at hN2 ⊢
  rw [iterate_derivative_gegenbauerPolynomial l j μ,
    show (j : ℝ) + ((m : ℝ) + 1) / 2 = (μ + 1) + j by rw [hμm]; ring,
    show ((m : ℝ) + 1) / 2 = μ + 1 by rw [hμm]; ring,
    Gamma_add_nat_eq_ascPochhammer_mul (by linarith : (0 : ℝ) < μ + 1)]
  have hP : (ascPochhammer ℝ j).eval μ * (μ + j) = μ * (ascPochhammer ℝ j).eval (μ + 1) := by
    rw [← ascPochhammer_succ_eval, eval_ascPochhammer_succ_eq_mul_eval_add_one]
  have hA : 0 < (gegenbauerPolynomial μ (l + j)).eval 1 := by
    rw [gegenbauerPolynomial_eval_one_aux]
    exact div_pos (ascPochhammer_pos _ _ (by linarith)) (by positivity)
  have hB : 0 < (gegenbauerPolynomial (μ + j) l).eval 1 := by
    rw [gegenbauerPolynomial_eval_one_aux]
    exact div_pos (ascPochhammer_pos _ _
      (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith)) (by positivity)
  have hQ : 0 < (ascPochhammer ℝ j).eval (μ + 1) := ascPochhammer_pos _ _ (by linarith)
  have hG : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
  simp only [eval_mul, eval_C]
  push_cast at hN1 hN2
  have hN1' : harmonicDimensionFormula (m + 1) (l + j) =
      (2 * ((l : ℝ) + j) + (m + 1) - 2) * (gegenbauerPolynomial μ (l + j)).eval 1 /
        ((m : ℝ) + 1 - 2) := by
    rw [eq_div_iff (by linarith)]
    linear_combination hN1
  have hN2' : harmonicDimensionFormula (2 * j + m + 1) l =
      (2 * (l : ℝ) + (2 * j + m + 1) - 2) * (gegenbauerPolynomial (μ + j) l).eval 1 /
        (2 * (j : ℝ) + m + 1 - 2) := by
    rw [eq_div_iff (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith)]
    linear_combination hN2
  have hmμ : (m : ℝ) = 2 * μ + 1 := by rw [hμm]; ring
  clear_value μ
  rw [hN1', hN2', hmμ]
  generalize (gegenbauerPolynomial μ (l + j)).eval 1 = A at hA ⊢
  generalize (gegenbauerPolynomial (μ + j) l).eval 1 = B at hB ⊢
  generalize Real.Gamma (μ + 1) = G at hG ⊢
  generalize (ascPochhammer ℝ j).eval (μ + 1) = Q at hQ hP ⊢
  generalize (ascPochhammer ℝ j).eval μ = P at hP ⊢
  have hμ0 : 0 < μ := by linarith
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have h1 : μ + (j : ℝ) ≠ 0 := by linarith
  have h3 : (l : ℝ) + j + μ ≠ 0 := by linarith
  have h4 : (l : ℝ) + μ + j ≠ 0 := by linarith
  have h5 : (2 : ℝ) ^ j ≠ 0 := by positivity
  generalize (gegenbauerPolynomial (μ + j) l).eval t = c
  rw [show 2 * ((l : ℝ) + j) + (2 * μ + 1 + 1) - 2 = 2 * (l + j + μ) by ring,
    show 2 * μ + 1 + 1 - 2 = 2 * μ by ring,
    show 2 * (l : ℝ) + (2 * j + (2 * μ + 1) + 1) - 2 = 2 * (l + j + μ) by ring,
    show 2 * (j : ℝ) + (2 * μ + 1) + 1 - 2 = 2 * (μ + j) by ring]
  have e : 2 * ((l : ℝ) + j + μ) * A / (2 * μ) / (2 * ((l : ℝ) + j + μ) * B / (2 * (μ + j))) *
      (G / (Q * G)) * (2 ^ j)⁻¹ * (2 ^ j * P * c / A) = P * (μ + j) / (μ * Q) * c / B := by
    field_simp
  rw [e, hP]
  field_simp

/-- **The derivative formula of [BDS82, 11.1.2, p. 66] at `m = 1`**, where `L_{k,2} = T_k`
(`T_k(1) = 1`) and `Γ((m + 1)/2) = Γ(1)`: for `1 ≤ j ≤ k`,
`L_{k−j,2j+2}(t) = N(2, k)/N(2j+2, k−j) · Γ(1)/Γ(j + 1) · 2^{−j} T_k^{(j)}(t)`. -/
theorem gegenbauerPolynomial_div_eval_one_eq_iterate_derivative_chebyshev_T {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (t : ℝ) :
    (gegenbauerPolynomial ((((2 * j + 1 + 1 : ℕ) : ℝ) - 2) / 2) (k - j)).eval t /
        (gegenbauerPolynomial ((((2 * j + 1 + 1 : ℕ) : ℝ) - 2) / 2) (k - j)).eval 1 =
      harmonicDimensionFormula (1 + 1) k / harmonicDimensionFormula (2 * j + 1 + 1) (k - j) *
        (Real.Gamma 1 / Real.Gamma (j + 1)) * (2 ^ j)⁻¹ *
        (derivative^[j] (Chebyshev.T ℝ k)).eval t := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + j := ⟨k - j, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hN2 := sub_two_mul_harmonicDimensionFormula (n := 2 * (i + 1) + 1 + 1) (by omega) l
  rw [Nat.add_sub_cancel, show (((2 * (i + 1) + 1 + 1 : ℕ) : ℝ) - 2) / 2 = 1 + (i : ℝ) by
    push_cast; ring] at *
  rw [Function.iterate_succ_apply, Chebyshev.T_derivative_eq_U,
    show ((l + (i + 1) : ℕ) : ℤ) - 1 = ((l + i : ℕ) : ℤ) by push_cast; ring,
    ← gegenbauerPolynomial_one_eq_chebyshev_U, Int.cast_natCast,
    ← map_natCast (C : ℝ →+* ℝ[X]), iterate_derivative_C_mul,
    iterate_derivative_gegenbauerPolynomial l i 1,
    ascPochhammer_eval_one, Real.Gamma_one, Real.Gamma_nat_eq_factorial]
  have hN1 : harmonicDimensionFormula (1 + 1) (l + (i + 1)) = 2 := by
    have hk : l + (i + 1) ≠ 0 := by omega
    simp only [harmonicDimensionFormula, hk, ↓reduceIte]
    push_cast
    rw [show (l : ℝ) + (i + 1) + 2 - 2 = l + i + 1 by ring,
      show (l : ℝ) + (i + 1) + 1 = (l + i + 1) + 1 by ring,
      Real.Gamma_add_one (ne_of_gt (by positivity) : (l : ℝ) + i + 1 ≠ 0),
      show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_one]
    have : 0 < Real.Gamma ((l : ℝ) + i + 1) := Real.Gamma_pos_of_pos (by positivity)
    field_simp
    ring
  have hB : 0 < (gegenbauerPolynomial (1 + (i : ℝ)) l).eval 1 := by
    rw [gegenbauerPolynomial_eval_one_aux]
    exact div_pos (ascPochhammer_pos _ _ (by positivity)) (by positivity)
  push_cast at hN2
  have hN2' : harmonicDimensionFormula (2 * (i + 1) + 1 + 1) l =
      (2 * (l : ℝ) + (2 * (i + 1) + 1 + 1) - 2) * (gegenbauerPolynomial (1 + (i : ℝ)) l).eval 1 /
        (2 * ((i : ℝ) + 1) + 1 + 1 - 2) := by
    rw [eq_div_iff (ne_of_gt (by have : (0 : ℝ) ≤ i := i.cast_nonneg; linarith))]
    linear_combination hN2
  rw [hN1, hN2', show 2 * (l : ℝ) + (2 * ((i : ℝ) + 1) + 1 + 1) - 2 = 2 * (l + i + 1) by ring,
    show 2 * ((i : ℝ) + 1) + 1 + 1 - 2 = 2 * (i + 1) by ring]
  simp only [eval_mul, eval_C]
  generalize (gegenbauerPolynomial (1 + (i : ℝ)) l).eval 1 = B at hB ⊢
  generalize (gegenbauerPolynomial (1 + (i : ℝ)) l).eval t = c
  rw [Nat.factorial_succ]
  push_cast
  have : (0 : ℝ) < i.factorial := by positivity
  have : (0 : ℝ) < l + i + 1 := by positivity
  field_simp
  ring

end CliffordAnalysis
