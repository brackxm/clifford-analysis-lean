/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gegenbauer.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Weighted homogenization of polynomials, and Gegenbauer identities

The zonal monogenics of [BDeSS03, §5] are written with `(|u||x|)^k C_k^λ(t)`,
`t = ⟨u, x⟩/(|u||x|)`, a polynomial in `q = ⟨u, x⟩` and `P = |u|²|x|²`. This file supplies the
one-variable side of that rewriting.

* `weightedHomogenization k f q P = ∑_{j ≤ k/2} f_{k−2j} q^{k−2j} P^j`, the homogenization of
  `f ∈ ℝ[X]` of weight `k` (`q` of weight `1`, `P` of weight `2`), with
  `weightedHomogenization_mul_sq`: `H_k f(ρt, ρ²) = ρ^k f(t)` when `f` has degree at most `k`
  and the parity of `k`;
* its calculus: `weightedHomogenization_X_mul`, `weightedHomogenization_add_two`, the formal
  partial derivatives `weightedHomogenizationDerivQ`, `weightedHomogenizationDerivP` with the
  chain rule `hasDerivAt_weightedHomogenization`, their expressions
  `weightedHomogenizationDerivQ_succ`, `two_mul_weightedHomogenizationDerivP_add_two` and
  Euler's identity `weightedHomogenization_euler`;
* `weightedHomogenization_gegenbauerPolynomial`: the homogenized Gegenbauer polynomial
  `∑_j (−1)^j (μ)_{k−j}/(j! (k−2j)!) (2q)^{k−2j} P^j`;
* the Gegenbauer identities `derivative_gegenbauerPolynomial_succ_eq`
  (`C_{n+1}' = (n + 2μ) C_n + t C_n'`), `gegenbauerPolynomial_succ_mul_eq`
  (`(n + 1) C_{n+1} = (n + 2μ) t C_n − (1 − t²) C_n'`) and the expansion of the powers
  `X_pow_div_factorial_eq_sum_gegenbauerPolynomial`:
  `t^k/k! = ∑_{r ≤ k/2} (k − 2r + μ)/(2^k r! (μ)_{k−r+1}) C_{k−2r}^μ(t)`, by induction on `k`
  from the three-term recurrence.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ClassicalAnalysis

open Polynomial Finset

/-! ## Weighted homogenization -/

/-- The **weighted homogenization of weight `k`** of `f ∈ ℝ[X]`:
`H_k f(q, P) = ∑_{j ≤ k/2} f_{k−2j} q^{k−2j} P^j`. For `f` of degree at most `k` with the parity
of `k`, `H_k f(ρt, ρ²) = ρ^k f(t)` (`weightedHomogenization_mul_sq`). -/
def weightedHomogenization (k : ℕ) (f : ℝ[X]) (q P : ℝ) : ℝ :=
  ∑ j ∈ range (k / 2 + 1), f.coeff (k - 2 * j) * q ^ (k - 2 * j) * P ^ j

/-- `H_k(f + g) = H_k f + H_k g`. -/
theorem weightedHomogenization_add (k : ℕ) (f g : ℝ[X]) (q P : ℝ) :
    weightedHomogenization k (f + g) q P =
      weightedHomogenization k f q P + weightedHomogenization k g q P := by
  simp only [weightedHomogenization, coeff_add, add_mul, sum_add_distrib]

/-- `H_k(f − g) = H_k f − H_k g`. -/
theorem weightedHomogenization_sub (k : ℕ) (f g : ℝ[X]) (q P : ℝ) :
    weightedHomogenization k (f - g) q P =
      weightedHomogenization k f q P - weightedHomogenization k g q P := by
  simp only [weightedHomogenization, coeff_sub, sub_mul, sum_sub_distrib]

/-- `H_k(c f) = c H_k f`. -/
theorem weightedHomogenization_C_mul (k : ℕ) (c : ℝ) (f : ℝ[X]) (q P : ℝ) :
    weightedHomogenization k (C c * f) q P = c * weightedHomogenization k f q P := by
  simp only [weightedHomogenization, coeff_C_mul, mul_sum, mul_assoc]

/-- `H_k 0 = 0`. -/
theorem weightedHomogenization_zero (k : ℕ) (q P : ℝ) : weightedHomogenization k 0 q P = 0 := by
  simp [weightedHomogenization]

/-- `H_{k+1}(X f) = q H_k f`. -/
theorem weightedHomogenization_X_mul (k : ℕ) (f : ℝ[X]) (q P : ℝ) :
    weightedHomogenization (k + 1) (X * f) q P = q * weightedHomogenization k f q P := by
  have hterm : ∀ j ∈ range (k / 2 + 1),
      (X * f).coeff (k + 1 - 2 * j) * q ^ (k + 1 - 2 * j) * P ^ j =
      q * (f.coeff (k - 2 * j) * q ^ (k - 2 * j) * P ^ j) := by
    intro j hj
    rw [mem_range] at hj
    rw [show k + 1 - 2 * j = (k - 2 * j) + 1 by omega, coeff_X_mul, pow_succ]
    ring
  rw [weightedHomogenization, weightedHomogenization, mul_sum]
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [show (2 * n + 1) / 2 = (2 * n) / 2 by omega]
    exact sum_congr rfl hterm
  · rw [show (2 * n + 1 + 1) / 2 + 1 = (2 * n + 1) / 2 + 1 + 1 by omega, sum_range_succ,
      show 2 * n + 1 + 1 - 2 * ((2 * n + 1) / 2 + 1) = 0 by omega, coeff_X_mul_zero, zero_mul,
      zero_mul, add_zero]
    exact sum_congr rfl hterm

/-- `H_{k+2} f = P H_k f + f_{k+2} q^{k+2}`. -/
theorem weightedHomogenization_add_two (k : ℕ) (f : ℝ[X]) (q P : ℝ) :
    weightedHomogenization (k + 2) f q P =
      P * weightedHomogenization k f q P + f.coeff (k + 2) * q ^ (k + 2) := by
  rw [weightedHomogenization, show (k + 2) / 2 + 1 = k / 2 + 1 + 1 by omega, sum_range_succ',
    weightedHomogenization, mul_sum]
  simp only [mul_zero, Nat.sub_zero, pow_zero, mul_one]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [show k + 2 - 2 * (j + 1) = k - 2 * j by omega, pow_succ]
  ring

/-- `H_{k+2r} f = P^r H_k f` for `f` of degree at most `k`. -/
theorem weightedHomogenization_add_two_mul {k : ℕ} {f : ℝ[X]} (hf : f.natDegree ≤ k) (r : ℕ)
    (q P : ℝ) :
    weightedHomogenization (k + 2 * r) f q P = P ^ r * weightedHomogenization k f q P := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [show k + 2 * (r + 1) = k + 2 * r + 2 by ring, weightedHomogenization_add_two, ih,
        coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, add_zero, pow_succ]
      ring

/-! ## Evaluation on `(ρt, ρ²)` -/

/-- **`H_k f(ρt, ρ²) = ρ^k f(t)`** when the coefficients of `f` vanish off the degrees
`k, k − 2, k − 4, …`. -/
theorem weightedHomogenization_mul_sq {k : ℕ} {f : ℝ[X]}
    (hf : ∀ i, f.coeff i ≠ 0 → i ≤ k ∧ Even (k - i)) (ρ t : ℝ) :
    weightedHomogenization k f (ρ * t) (ρ ^ 2) = ρ ^ k * f.eval t := by
  have hdeg : f.natDegree < k + 1 := by
    rw [Nat.lt_succ_iff]
    exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      by_contra h
      have := (hf i h).1
      exact absurd hi (not_lt.mpr (by exact_mod_cast this))
  rw [eval_eq_sum_range' hdeg, mul_sum]
  have himage : ∑ i ∈ (range (k / 2 + 1)).image (fun j => k - 2 * j), ρ ^ k * (f.coeff i * t ^ i) =
      ∑ i ∈ range (k + 1), ρ ^ k * (f.coeff i * t ^ i) := by
    refine sum_subset (fun i hi => ?_) fun i hi hni => ?_
    · obtain ⟨j, -, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (by omega)
    · by_contra h
      have hc : f.coeff i ≠ 0 := fun h0 => h (by rw [h0, zero_mul, mul_zero])
      obtain ⟨hik, l, hl⟩ := hf i hc
      exact hni (mem_image.mpr ⟨l, mem_range.mpr (by omega), by omega⟩)
  rw [← himage, sum_image fun a ha b hb hab => by
    rw [coe_range, Set.mem_Iio] at ha hb
    omega]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [mul_pow, ← pow_mul, show ρ ^ k = ρ ^ (k - 2 * j) * ρ ^ (2 * j) by
    rw [← pow_add]; congr 1; omega]
  ring

/-! ## Formal partial derivatives -/

/-- The formal `q`-derivative of `H_k f`: `∑_j (k − 2j) f_{k−2j} q^{k−2j−1} P^j`. -/
def weightedHomogenizationDerivQ (k : ℕ) (f : ℝ[X]) (q P : ℝ) : ℝ :=
  ∑ j ∈ range (k / 2 + 1), f.coeff (k - 2 * j) * ((k - 2 * j : ℕ) : ℝ) * q ^ (k - 2 * j - 1) * P ^ j

/-- The formal `P`-derivative of `H_k f`: `∑_j j f_{k−2j} q^{k−2j} P^{j−1}`. -/
def weightedHomogenizationDerivP (k : ℕ) (f : ℝ[X]) (q P : ℝ) : ℝ :=
  ∑ j ∈ range (k / 2 + 1), f.coeff (k - 2 * j) * q ^ (k - 2 * j) * ((j : ℝ) * P ^ (j - 1))

/-- **The chain rule** for `H_k f` along a curve `s ↦ (q(s), P(s))`. -/
theorem hasDerivAt_weightedHomogenization (k : ℕ) (f : ℝ[X]) {q P : ℝ → ℝ} {q' P' t : ℝ}
    (hq : HasDerivAt q q' t) (hP : HasDerivAt P P' t) :
    HasDerivAt (fun s => weightedHomogenization k f (q s) (P s))
      (weightedHomogenizationDerivQ k f (q t) (P t) * q' +
        weightedHomogenizationDerivP k f (q t) (P t) * P') t := by
  unfold weightedHomogenization weightedHomogenizationDerivQ weightedHomogenizationDerivP
  refine (HasDerivAt.fun_sum fun j _ =>
    (((hq.pow (k - 2 * j)).const_mul (f.coeff (k - 2 * j))).mul (hP.pow j))).congr_deriv ?_
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.pow_apply]
  ring

/-- `∂_q H_0 f = 0`. -/
theorem weightedHomogenizationDerivQ_zero (f : ℝ[X]) (q P : ℝ) :
    weightedHomogenizationDerivQ 0 f q P = 0 := by
  simp [weightedHomogenizationDerivQ]

/-- `∂_q H_{k+1} f = H_k f'`. -/
theorem weightedHomogenizationDerivQ_succ (k : ℕ) (f : ℝ[X]) (q P : ℝ) :
    weightedHomogenizationDerivQ (k + 1) f q P = weightedHomogenization k (derivative f) q P := by
  have hterm : ∀ j ∈ range (k / 2 + 1),
      f.coeff (k + 1 - 2 * j) * ((k + 1 - 2 * j : ℕ) : ℝ) * q ^ (k + 1 - 2 * j - 1) * P ^ j =
        (derivative f).coeff (k - 2 * j) * q ^ (k - 2 * j) * P ^ j := by
    intro j hj
    rw [mem_range] at hj
    rw [coeff_derivative, show k + 1 - 2 * j = (k - 2 * j) + 1 by omega,
      show k - 2 * j + 1 - 1 = k - 2 * j by omega]
    push_cast
    ring
  rw [weightedHomogenizationDerivQ, weightedHomogenization]
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [show (2 * n + 1) / 2 = (2 * n) / 2 by omega]
    exact sum_congr rfl hterm
  · rw [show (2 * n + 1 + 1) / 2 + 1 = (2 * n + 1) / 2 + 1 + 1 by omega, sum_range_succ,
      show 2 * n + 1 + 1 - 2 * ((2 * n + 1) / 2 + 1) = 0 by omega]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    exact sum_congr rfl hterm

/-- `∂_P H_0 f = 0`. -/
theorem weightedHomogenizationDerivP_zero (f : ℝ[X]) (q P : ℝ) :
    weightedHomogenizationDerivP 0 f q P = 0 := by
  simp [weightedHomogenizationDerivP]

/-- `∂_P H_1 f = 0`. -/
theorem weightedHomogenizationDerivP_one (f : ℝ[X]) (q P : ℝ) :
    weightedHomogenizationDerivP 1 f q P = 0 := by
  simp [weightedHomogenizationDerivP]

/-- `2 ∂_P H_{k+2} f = H_k((k + 2) f − t f')`. -/
theorem two_mul_weightedHomogenizationDerivP_add_two (k : ℕ) (f : ℝ[X]) (q P : ℝ) :
    2 * weightedHomogenizationDerivP (k + 2) f q P =
      weightedHomogenization k (C ((k : ℝ) + 2) * f - X * derivative f) q P := by
  have hXd : ∀ (f : ℝ[X]) (i : ℕ), (X * derivative f).coeff i = (i : ℝ) * f.coeff i := by
    intro f i
    rcases i with _ | i
    · simp
    · rw [coeff_X_mul, coeff_derivative]
      push_cast
      ring
  rw [weightedHomogenizationDerivP, show (k + 2) / 2 + 1 = k / 2 + 1 + 1 by omega, sum_range_succ',
    weightedHomogenization, mul_add, mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [show k + 2 - 2 * (j + 1) = k - 2 * j by omega, coeff_sub, coeff_C_mul,
    hXd, Nat.add_sub_cancel, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **Euler's identity** for the weight: `q ∂_q H_k f + 2P ∂_P H_k f = k H_k f`. -/
theorem weightedHomogenization_euler (k : ℕ) (f : ℝ[X]) (q P : ℝ) :
    q * weightedHomogenizationDerivQ k f q P + 2 * P * weightedHomogenizationDerivP k f q P =
      k * weightedHomogenization k f q P := by
  have hpow : ∀ (a : ℕ) (y : ℝ), (a : ℝ) * (y * y ^ (a - 1)) = a * y ^ a := by
    intro a y
    rcases a with _ | a
    · simp
    · rw [Nat.add_sub_cancel, ← pow_succ']
  rw [weightedHomogenizationDerivQ, weightedHomogenizationDerivP, weightedHomogenization, mul_sum,
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have h1 := hpow (k - 2 * j) q
  have h2 := hpow j P
  have hk : ((k - 2 * j : ℕ) : ℝ) + 2 * j = k := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  linear_combination (f.coeff (k - 2 * j) * P ^ j) * h1 +
    (2 * f.coeff (k - 2 * j) * q ^ (k - 2 * j)) * h2 +
    (f.coeff (k - 2 * j) * q ^ (k - 2 * j) * P ^ j) * hk

/-- Linearity of `H_k` over finite sums. -/
theorem weightedHomogenization_sum {ι : Type*} (t : Finset ι) (k : ℕ) (f : ι → ℝ[X]) (q P : ℝ) :
    weightedHomogenization k (∑ i ∈ t, f i) q P = ∑ i ∈ t, weightedHomogenization k (f i) q P := by
  simp only [weightedHomogenization, finsetSum_coeff, sum_mul]
  exact sum_comm

/-- `H_k (t^k) = q^k`. -/
theorem weightedHomogenization_X_pow (k : ℕ) (q P : ℝ) :
    weightedHomogenization k (X ^ k) q P = q ^ k := by
  rw [weightedHomogenization, sum_eq_single 0]
  · simp
  · intro j hj hj0
    rw [mem_range] at hj
    rw [coeff_X_pow, ite_eq_right (by omega), zero_mul, zero_mul]
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

/-- `H_k` is homogeneous: `H_k f(cq, c²P) = c^k H_k f(q, P)`. -/
theorem weightedHomogenization_mul_mul_sq (k : ℕ) (f : ℝ[X]) (c q P : ℝ) :
    weightedHomogenization k f (c * q) (c ^ 2 * P) = c ^ k * weightedHomogenization k f q P := by
  rw [weightedHomogenization, weightedHomogenization, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [mul_pow, mul_pow, ← pow_mul, show c ^ k = c ^ (k - 2 * j) * c ^ (2 * j) by
    rw [← pow_add]; congr 1; omega]
  ring

/-- `2q ∂_P H_{n+1} g = H_n(t((n + 1) g − t g'))`. -/
theorem two_mul_mul_weightedHomogenizationDerivP_succ (n : ℕ) (g : ℝ[X]) (q P : ℝ) :
    2 * q * weightedHomogenizationDerivP (n + 1) g q P =
      weightedHomogenization n (X * (C ((n : ℝ) + 1) * g - X * derivative g)) q P := by
  rcases n with _ | n
  · rw [weightedHomogenizationDerivP_one, mul_zero, weightedHomogenization]
    simp
  · rw [mul_comm 2 q, mul_assoc, two_mul_weightedHomogenizationDerivP_add_two,
      weightedHomogenization_X_mul]
    push_cast
    ring_nf

/-- Pairing the terms of a sum over `0, …, k` as `(2r, 2r + 1)`. -/
theorem sum_range_succ_eq_sum_two_mul {M : Type*} [AddCommMonoid M] (F : ℕ → M) (k : ℕ) :
    ∑ s ∈ range (k + 1), F s =
      ∑ r ∈ range (k / 2 + 1), (F (2 * r) + if 2 * r + 1 ≤ k then F (2 * r + 1) else 0) := by
  have h2 : ∀ n, ∑ s ∈ range (2 * n), F s = ∑ r ∈ range n, (F (2 * r) + F (2 * r + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
          sum_range_succ, add_assoc]
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [sum_range_succ, h2, show 2 * n / 2 + 1 = n + 1 by omega, sum_range_succ,
      ite_eq_right (by omega), add_zero]
    congr 1
    exact sum_congr rfl fun r hr => by rw [mem_range] at hr; rw [ite_eq_left (by omega)]
  · rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, h2, show (2 * n + 1) / 2 + 1 = n + 1 by omega]
    exact sum_congr rfl fun r hr => by rw [mem_range] at hr; rw [ite_eq_left (by omega)]

/-! ## The homogenized Gegenbauer polynomials -/

/-- **The homogenized Gegenbauer polynomial**:
`H_k C_k^μ (q, P) = ∑_{j ≤ k/2} (−1)^j (μ)_{k−j}/(j! (k−2j)!) (2q)^{k−2j} P^j`, so that
`(|u||x|)^k C_k^μ(⟨u, x⟩/(|u||x|))` is this sum at `q = ⟨u, x⟩`, `P = |u|²|x|²`. -/
theorem weightedHomogenization_gegenbauerPolynomial (μ : ℝ) (k : ℕ) (q P : ℝ) :
    weightedHomogenization k (gegenbauerPolynomial μ k) q P =
      ∑ j ∈ range (k / 2 + 1), (-1) ^ j * (ascPochhammer ℝ (k - j)).eval μ /
        ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ)) * (2 * q) ^ (k - 2 * j) * P ^ j := by
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [coeff_gegenbauerPolynomial, ite_eq_left ⟨by omega, ⟨j, by omega⟩⟩, gegenbauerPolynomialCoeff,
    show (k - (k - 2 * j)) / 2 = j by omega, show k - 2 * j + j = k - j by omega, mul_pow]
  ring

/-- The coefficients of `C_k^μ` vanish off the degrees `k, k − 2, …`. -/
theorem coeff_gegenbauerPolynomial_ne_zero {μ : ℝ} {k i : ℕ}
    (h : (gegenbauerPolynomial μ k).coeff i ≠ 0) : i ≤ k ∧ Even (k - i) := by
  rw [coeff_gegenbauerPolynomial] at h
  by_contra h'
  exact h (ite_eq_right h')

/-- The coefficients of `(C_k^μ)'` vanish off the degrees `k − 1, k − 3, …`. -/
theorem coeff_derivative_gegenbauerPolynomial_ne_zero {μ : ℝ} {k i : ℕ}
    (h : (derivative (gegenbauerPolynomial μ k)).coeff i ≠ 0) : i ≤ k - 1 ∧ Even (k - 1 - i) := by
  rw [coeff_derivative] at h
  have h' := coeff_gegenbauerPolynomial_ne_zero (left_ne_zero_of_mul h)
  exact ⟨by omega, by rw [Nat.sub_sub, Nat.add_comm 1 i]; exact h'.2⟩

/-! ## Two Gegenbauer identities -/

/-- **`C_{n+1}' = (n + 2μ) C_n + t C_n'`**, from the coefficients of `gegenbauerPolynomial_eq_sum`. -/
theorem derivative_gegenbauerPolynomial_succ_eq (μ : ℝ) (n : ℕ) :
    derivative (gegenbauerPolynomial μ (n + 1)) =
      C ((n : ℝ) + 2 * μ) * gegenbauerPolynomial μ n +
        X * derivative (gegenbauerPolynomial μ n) := by
  have hXd : ∀ (f : ℝ[X]) (i : ℕ), (X * derivative f).coeff i = (i : ℝ) * f.coeff i := by
    intro f i
    rcases i with _ | i
    · simp
    · rw [coeff_X_mul, coeff_derivative]
      push_cast
      ring
  ext i
  rw [coeff_derivative, coeff_add, coeff_C_mul, hXd]
  rcases lt_or_ge n i with h | h
  · rw [coeff_gegenbauerPolynomial_of_lt μ h,
      coeff_gegenbauerPolynomial_of_lt μ (by omega : n + 1 < i + 1)]
    ring
  obtain ⟨d, rfl⟩ : ∃ d, n = i + d := ⟨n - i, by omega⟩
  rcases Nat.even_or_odd d with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show i + (j + j) + 1 = (i + 1) + 2 * j by ring, coeff_gegenbauerPolynomial_add_two_mul,
      show i + (j + j) = i + 2 * j by ring, coeff_gegenbauerPolynomial_add_two_mul]
    simp only [gegenbauerPolynomialCoeff]
    rw [show i + 1 + j = (i + j) + 1 by ring, ascPochhammer_succ_eval, Nat.factorial_succ,
      pow_succ]
    push_cast
    have : (0 : ℝ) < i.factorial := by positivity
    have : (0 : ℝ) < j.factorial := by positivity
    field_simp
    ring
  · rw [show i + (2 * j + 1) + 1 = (i + 1) + 2 * j + 1 by ring,
      coeff_gegenbauerPolynomial_add_two_mul_add_one,
      show i + (2 * j + 1) = i + 2 * j + 1 by ring, coeff_gegenbauerPolynomial_add_two_mul_add_one]
    ring

/-- The coefficient of `t^{i+1}` in `t² f'` is `i f_i`. -/
theorem coeff_X_sq_mul_derivative_succ (f : ℝ[X]) (i : ℕ) :
    (X ^ 2 * derivative f).coeff (i + 1) = (i : ℝ) * f.coeff i := by
  rw [coeff_X_pow_mul']
  rcases i with _ | i
  · simp
  · rw [ite_eq_left (by omega), show i + 1 + 1 - 2 = i by omega, coeff_derivative]
    push_cast
    ring

/-- **`(n + 1) C_{n+1} = (n + 2μ) t C_n − (1 − t²) C_n'`**, from the coefficients. -/
theorem gegenbauerPolynomial_succ_mul_eq (μ : ℝ) (n : ℕ) :
    C ((n : ℝ) + 1) * gegenbauerPolynomial μ (n + 1) =
      C ((n : ℝ) + 2 * μ) * X * gegenbauerPolynomial μ n -
        (1 - X ^ 2) * derivative (gegenbauerPolynomial μ n) := by
  ext i
  rw [coeff_C_mul, coeff_sub, mul_assoc, coeff_C_mul, sub_mul, one_mul, coeff_sub]
  rcases i with _ | i
  · rw [coeff_X_mul_zero, coeff_X_pow_mul', ite_eq_right (by omega), coeff_derivative]
    simp only [mul_zero, zero_add, Nat.cast_zero, mul_one, sub_zero, zero_sub]
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show j + j + 1 = 0 + 2 * j + 1 by ring, coeff_gegenbauerPolynomial_add_two_mul_add_one]
      rcases j with _ | j
      · rw [coeff_gegenbauerPolynomial_of_lt μ (by omega)]
        ring
      · rw [show j + 1 + (j + 1) = 1 + 2 * j + 1 by ring,
          coeff_gegenbauerPolynomial_add_two_mul_add_one]
        ring
    · rw [show 2 * j + 1 + 1 = 0 + 2 * (j + 1) by ring, coeff_gegenbauerPolynomial_add_two_mul,
        show 2 * j + 1 = 1 + 2 * j by ring, coeff_gegenbauerPolynomial_add_two_mul]
      simp only [gegenbauerPolynomialCoeff]
      rw [show 0 + (j + 1) = j + 1 by ring, show 1 + j = j + 1 by ring, Nat.factorial_succ]
      simp only [Nat.factorial_zero, Nat.factorial_one]
      push_cast
      have : (0 : ℝ) < j.factorial := by positivity
      field_simp
      ring
  · rw [coeff_X_mul, coeff_X_sq_mul_derivative_succ, coeff_derivative]
    rcases lt_or_ge n i with h | h
    · rw [coeff_gegenbauerPolynomial_of_lt μ h,
        coeff_gegenbauerPolynomial_of_lt μ (by omega : n + 1 < i + 1),
        coeff_gegenbauerPolynomial_of_lt μ (by omega : n < i + 1 + 1)]
      ring
    obtain ⟨d, rfl⟩ : ∃ d, n = i + d := ⟨n - i, by omega⟩
    rcases Nat.even_or_odd d with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rcases j with _ | j
      · rw [coeff_gegenbauerPolynomial_of_lt μ (by omega : i + (0 + 0) < i + 1 + 1),
          show i + (0 + 0) + 1 = (i + 1) + 2 * 0 by ring, coeff_gegenbauerPolynomial_add_two_mul,
          show i + (0 + 0) = i + 2 * 0 by ring, coeff_gegenbauerPolynomial_add_two_mul]
        simp only [gegenbauerPolynomialCoeff]
        rw [ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
        push_cast
        have : (0 : ℝ) < i.factorial := by positivity
        field_simp
        ring_nf
      · rw [show i + (j + 1 + (j + 1)) + 1 = (i + 1) + 2 * (j + 1) by ring,
          coeff_gegenbauerPolynomial_add_two_mul,
          show i + (j + 1 + (j + 1)) = (i + 2) + 2 * j by ring,
          coeff_gegenbauerPolynomial_add_two_mul,
          show (i + 2) + 2 * j = i + 2 * (j + 1) by ring,
          coeff_gegenbauerPolynomial_add_two_mul]
        simp only [gegenbauerPolynomialCoeff]
        rw [show i + 1 + (j + 1) = (i + j + 1) + 1 by ring,
          show i + 2 + j = (i + j + 1) + 1 by ring,
          show i + (j + 1) = i + j + 1 by ring, ascPochhammer_succ_eval (i + j + 1),
          Nat.factorial_succ (i + 1), Nat.factorial_succ i, Nat.factorial_succ j, pow_succ,
          pow_succ]
        push_cast
        have : (0 : ℝ) < i.factorial := by positivity
        have : (0 : ℝ) < j.factorial := by positivity
        field_simp
        ring
    · rw [show i + (2 * j + 1) + 1 = (i + 1) + 2 * j + 1 by ring,
        coeff_gegenbauerPolynomial_add_two_mul_add_one,
        show i + (2 * j + 1) = i + 2 * j + 1 by ring,
        coeff_gegenbauerPolynomial_add_two_mul_add_one]
      rcases j with _ | j
      · rw [coeff_gegenbauerPolynomial_of_lt μ (by omega)]
        ring
      · rw [show i + 2 * (j + 1) + 1 = (i + 1 + 1) + 2 * j + 1 by ring,
          coeff_gegenbauerPolynomial_add_two_mul_add_one]
        ring

/-! ## The powers in the Gegenbauer basis -/

/-- The coefficient `(k − 2r + μ)/(2^k r! (μ)_{k−r+1})` of `C_{k−2r}^μ` in `t^k/k!`. -/
def gegenbauerPowerCoeff (μ : ℝ) (k r : ℕ) : ℝ :=
  ((k : ℝ) - 2 * r + μ) / (2 ^ k * (r.factorial : ℝ) * (ascPochhammer ℝ (k - r + 1)).eval μ)

/-- The sum `∑_{r ≤ k/2} (k − 2r + μ)/(2^k r! (μ)_{k−r+1}) C_{k−2r}^μ`. -/
def gegenbauerPowerSum (μ : ℝ) (k : ℕ) : ℝ[X] :=
  ∑ r ∈ range (k / 2 + 1), C (gegenbauerPowerCoeff μ k r) * gegenbauerPolynomial μ (k - 2 * r)

/-- The three-term recurrence solved for `t C_n`: `2(n + μ) t C_n = (n + 1) C_{n+1} + (n + 2μ − 1)
C_{n−1}`, with `C_{−1} = 0`. -/
theorem two_mul_X_mul_gegenbauerPolynomial_succ (μ : ℝ) (n : ℕ) :
    C (2 * ((n : ℝ) + 1 + μ)) * X * gegenbauerPolynomial μ (n + 1) =
      C ((n : ℝ) + 2) * gegenbauerPolynomial μ (n + 2) +
        C ((n : ℝ) + 2 * μ) * gegenbauerPolynomial μ n := by
  rw [gegenbauerPolynomial_recurrence]
  ring

/-- The step of the expansion of the powers: with `δ_{k,r} = 1/(2^k r! (μ)_{k−r+1})`, the
coefficient identity behind `t · T_k = (k + 1) T_{k+1}`. -/
theorem gegenbauerPowerCoeff_step {μ : ℝ} (hμ : 0 < μ) (k r : ℕ) (hr : r < k) :
    2 * ((k : ℝ) + 1) * gegenbauerPowerCoeff μ (k + 1) (r + 1) =
      ((k : ℝ) - 2 * (r + 1) + 1) / (2 ^ k * ((r + 1).factorial : ℝ) *
          (ascPochhammer ℝ (k - (r + 1) + 1)).eval μ) +
        ((k : ℝ) - 2 * r - 1 + 2 * μ) / (2 ^ k * (r.factorial : ℝ) *
          (ascPochhammer ℝ (k - r + 1)).eval μ) := by
  obtain ⟨a, rfl⟩ : ∃ a, k = r + (a + 1) := ⟨k - r - 1, by omega⟩
  · simp only [gegenbauerPowerCoeff,
      show r + (a + 1) + 1 - (r + 1) + 1 = a + 1 + 1 by omega,
      show r + (a + 1) - (r + 1) + 1 = a + 1 by omega,
      show r + (a + 1) - r + 1 = a + 1 + 1 by omega]
    have hp : 0 < (ascPochhammer ℝ (a + 1)).eval μ := ascPochhammer_pos _ μ hμ
    rw [ascPochhammer_succ_eval (a + 1), Nat.factorial_succ, pow_succ]
    have hf : (0 : ℝ) < r.factorial := by positivity
    have hμa : 0 < μ + ((a + 1 : ℕ) : ℝ) := by positivity
    push_cast at hμa ⊢
    field_simp
    ring

/-- One term of `2t T_k`: `2t (k − 2r + μ) δ C_{k−2r} = (k − 2r + 1) δ C_{k+1−2r} +
(k − 2r − 1 + 2μ) δ C_{k−1−2r}`, `δ = 1/(2^k r! (μ)_{k−r+1})`, the last term absent for
`2r = k`. -/
theorem two_mul_X_mul_gegenbauerPowerTerm (μ : ℝ) {k r : ℕ} (hr : 2 * r ≤ k) :
    C 2 * X * (C (gegenbauerPowerCoeff μ k r) * gegenbauerPolynomial μ (k - 2 * r)) =
      C (((k : ℝ) - 2 * r + 1) /
          (2 ^ k * (r.factorial : ℝ) * (ascPochhammer ℝ (k - r + 1)).eval μ)) *
          gegenbauerPolynomial μ (k + 1 - 2 * r) +
        if 2 * r < k then
          C (((k : ℝ) - 2 * r - 1 + 2 * μ) /
            (2 ^ k * (r.factorial : ℝ) * (ascPochhammer ℝ (k - r + 1)).eval μ)) *
            gegenbauerPolynomial μ (k + 1 - 2 * (r + 1))
        else 0 := by
  unfold gegenbauerPowerCoeff
  generalize 2 ^ k * (r.factorial : ℝ) * (ascPochhammer ℝ (k - r + 1)).eval μ = D
  simp only [div_eq_mul_inv]
  rcases hr.lt_or_eq with h | h
  · obtain ⟨n, hn⟩ : ∃ n, k - 2 * r = n + 1 := ⟨k - 2 * r - 1, by omega⟩
    have hk : (k : ℝ) = n + 1 + 2 * r := by exact_mod_cast (by omega : k = n + 1 + 2 * r)
    rw [ite_eq_left h, hn, show k + 1 - 2 * r = n + 2 by omega,
      show k + 1 - 2 * (r + 1) = n by omega, hk]
    have key := two_mul_X_mul_gegenbauerPolynomial_succ μ n
    simp only [map_add, map_mul, map_sub, map_natCast, map_ofNat, map_one] at key ⊢
    linear_combination C D⁻¹ * key
  · rw [ite_eq_right (by omega), add_zero, show k - 2 * r = 0 by omega,
      show k + 1 - 2 * r = 1 by omega, gegenbauerPolynomial_zero, gegenbauerPolynomial_one]
    have hk : (k : ℝ) = 2 * r := by exact_mod_cast h.symm
    rw [hk]
    simp only [map_add, map_mul, map_sub, map_natCast, map_ofNat, map_one]
    ring

/-- `t · T_k = (k + 1) T_{k+1}` for the sums `T_k = gegenbauerPowerSum μ k`. -/
theorem X_mul_gegenbauerPowerSum {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    X * gegenbauerPowerSum μ k = C ((k : ℝ) + 1) * gegenbauerPowerSum μ (k + 1) := by
  suffices h : C 2 * (X * gegenbauerPowerSum μ k) =
      C 2 * (C ((k : ℝ) + 1) * gegenbauerPowerSum μ (k + 1)) from
    mul_left_cancel₀ (by simp : (C (2 : ℝ) : ℝ[X]) ≠ 0) h
  set A : ℕ → ℝ := fun r => ((k : ℝ) - 2 * r + 1) /
    (2 ^ k * (r.factorial : ℝ) * (ascPochhammer ℝ (k - r + 1)).eval μ) with hA
  set B : ℕ → ℝ := fun r => ((k : ℝ) - 2 * r - 1 + 2 * μ) /
    (2 ^ k * (r.factorial : ℝ) * (ascPochhammer ℝ (k - r + 1)).eval μ) with hB
  have hsum : C 2 * (X * gegenbauerPowerSum μ k) =
      ∑ r ∈ range (k / 2 + 1), (C (A r) * gegenbauerPolynomial μ (k + 1 - 2 * r) +
        if 2 * r < k then C (B r) * gegenbauerPolynomial μ (k + 1 - 2 * (r + 1)) else 0) := by
    rw [← mul_assoc, gegenbauerPowerSum, mul_sum]
    exact sum_congr rfl fun r hr =>
      two_mul_X_mul_gegenbauerPowerTerm μ (by rw [mem_range] at hr; omega)
  have h1 : ∑ r ∈ range (k / 2 + 1), C (A r) * gegenbauerPolynomial μ (k + 1 - 2 * r) =
      ∑ r ∈ range ((k + 1) / 2 + 1), C (A r) * gegenbauerPolynomial μ (k + 1 - 2 * r) := by
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [show (2 * n + 1) / 2 = 2 * n / 2 by omega]
    · rw [show (2 * n + 1 + 1) / 2 + 1 = (2 * n + 1) / 2 + 1 + 1 by omega, sum_range_succ _ (_ + 1)]
      have h0 : A ((2 * n + 1) / 2 + 1) = 0 := by
        rw [hA, show (2 * n + 1) / 2 + 1 = n + 1 by omega]
        simp only
        rw [div_eq_zero_iff]
        left
        push_cast
        ring
      rw [h0, C_0, zero_mul, add_zero]
  have h2 : ∑ r ∈ range (k / 2 + 1),
      (if 2 * r < k then C (B r) * gegenbauerPolynomial μ (k + 1 - 2 * (r + 1)) else 0) =
      ∑ r ∈ range ((k + 1) / 2), C (B r) * gegenbauerPolynomial μ (k + 1 - 2 * (r + 1)) := by
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [show 2 * n / 2 + 1 = (2 * n + 1) / 2 + 1 by omega, sum_range_succ,
        ite_eq_right (by omega),
        add_zero]
      exact sum_congr rfl fun r hr => ite_eq_left (by rw [mem_range] at hr; omega)
    · rw [show (2 * n + 1 + 1) / 2 = (2 * n + 1) / 2 + 1 by omega]
      exact sum_congr rfl fun r hr => ite_eq_left (by rw [mem_range] at hr; omega)
  rw [hsum, sum_add_distrib, h1, h2, sum_range_succ', gegenbauerPowerSum, mul_sum, mul_sum,
    sum_range_succ', add_right_comm, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    have hstep := gegenbauerPowerCoeff_step hμ k r (by omega)
    rw [← add_mul, ← C_add, hA, hB]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← hstep, C_mul, C_mul]
    ring
  · have hp : 0 < (ascPochhammer ℝ (k + 1)).eval μ := ascPochhammer_pos _ μ hμ
    have hμk : 0 < μ + ((k + 1 : ℕ) : ℝ) := by positivity
    have h0 : A 0 = 2 * ((k : ℝ) + 1) * gegenbauerPowerCoeff μ (k + 1) 0 := by
      rw [hA, gegenbauerPowerCoeff]
      simp only [Nat.factorial_zero, Nat.sub_zero, Nat.cast_one, mul_one]
      rw [ascPochhammer_succ_eval (k + 1), pow_succ]
      push_cast at hμk ⊢
      field_simp
      ring
    rw [h0, C_mul, C_mul]
    simp only [mul_zero, Nat.sub_zero]
    ring

/-- **The powers in the Gegenbauer basis**:
`t^k/k! = ∑_{r ≤ k/2} (k − 2r + μ)/(2^k r! (μ)_{k−r+1}) C_{k−2r}^μ(t)` for `μ > 0`. -/
theorem X_pow_div_factorial_eq_sum_gegenbauerPolynomial {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    C ((k.factorial : ℝ)⁻¹) * X ^ k = gegenbauerPowerSum μ k := by
  induction k with
  | zero =>
      simp [gegenbauerPowerSum, gegenbauerPowerCoeff, hμ.ne']
  | succ k ih =>
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      have h := X_mul_gegenbauerPowerSum hμ k
      rw [← ih] at h
      have : gegenbauerPowerSum μ (k + 1) =
          C (((k : ℝ) + 1)⁻¹) * (X * (C ((k.factorial : ℝ)⁻¹) * X ^ k)) := by
        rw [h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hk, C_1, one_mul]
      rw [this, Nat.factorial_succ, pow_succ]
      simp only [Nat.cast_mul, Nat.cast_succ, mul_inv, C_mul]
      ring

end ClassicalAnalysis
