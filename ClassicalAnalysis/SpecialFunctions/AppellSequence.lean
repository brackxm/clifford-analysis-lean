/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.HermiteFunctions
public import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# Appell sequences of polynomials in one variable

A sequence `(pₙ)` of polynomials is an **Appell sequence** (Appell 1880, as recalled in
[Pen13, p. 2]) when `pₙ` has degree `n` and `pₙ′ = n pₙ₋₁` for `n ≥ 1` (`IsAppellSequence`). Over
a domain of characteristic zero the degree condition follows from `p₀` being a nonzero constant
(`isAppellSequence_of_derivative`). The examples of [Pen13, p. 2]:

* the powers `tⁿ` (`isAppellSequence_X_pow`);
* the Bernoulli polynomials `Bₙ` (`isAppellSequence_bernoulli`, mathlib's `Polynomial.bernoulli`);
* the (probabilists') Hermite polynomials `Heₙ` (`isAppellSequence_hermite`, mathlib's
  `Polynomial.hermite`);
* the Euler polynomials `Eₙ` (`isAppellSequence_eulerPolynomial`), defined by the recursion
  `Eₙ = tⁿ − ½ ∑_{k<n} C(n, k) E_k` (`eulerPolynomial`), which is `Eₙ(t + 1) + Eₙ(t) = 2tⁿ` read
  through Taylor's formula `Eₙ(t + 1) = ∑_k C(n, k) E_k(t)`; `E₁ = t − ½`, `E₂ = t² − t`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace ClassicalAnalysis

variable {R : Type*} [CommRing R]

/-- **An Appell sequence** [Pen13, p. 2]: `pₙ` has degree `n`, and `pₙ′ = n pₙ₋₁` for `n ≥ 1`. -/
def IsAppellSequence (p : ℕ → R[X]) : Prop :=
  (∀ n, p n ≠ 0 ∧ (p n).natDegree = n) ∧ ∀ n, 1 ≤ n → derivative (p n) = (n : R[X]) * p (n - 1)

/-- **The degree condition is automatic**: over a domain of characteristic zero, a sequence with
`p₀` a nonzero constant and `pₙ₊₁′ = (n + 1) pₙ` is an Appell sequence. -/
theorem isAppellSequence_of_derivative [IsDomain R] [CharZero R] {p : ℕ → R[X]} {c : R}
    (h0 : p 0 = C c) (hc : c ≠ 0) (hd : ∀ n, derivative (p (n + 1)) = ((n + 1 : ℕ) : R[X]) * p n) :
    IsAppellSequence p := by
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · induction n with
    | zero => exact ⟨by rw [h0]; exact C_ne_zero.mpr hc, by rw [h0, natDegree_C]⟩
    | succ n ih =>
        have hn1 : ((n + 1 : ℕ) : R[X]) ≠ 0 := by
          rw [← C_eq_natCast]; exact C_ne_zero.mpr (Nat.cast_ne_zero.mpr n.succ_ne_zero)
        have hD : derivative (p (n + 1)) ≠ 0 := by rw [hd]; exact mul_ne_zero hn1 ih.1
        have hdeg := natDegree_derivative (p (n + 1))
        rw [hd, natDegree_mul hn1 ih.1, ← C_eq_natCast, natDegree_C, zero_add, ih.2] at hdeg
        have hpos : (p (n + 1)).natDegree ≠ 0 := fun h =>
          hD (derivative_of_natDegree_zero h)
        exact ⟨fun h => hD (by rw [h, derivative_zero]), by omega⟩
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hd, Nat.add_sub_cancel]

/-- **The powers `tⁿ` form an Appell sequence.** -/
theorem isAppellSequence_X_pow [IsDomain R] [CharZero R] :
    IsAppellSequence fun n => (X : R[X]) ^ n :=
  isAppellSequence_of_derivative (c := 1) (by simp) one_ne_zero fun n => by
    rw [derivative_X_pow, ← C_eq_natCast, Nat.add_sub_cancel, map_natCast]

/-- **The Bernoulli polynomials form an Appell sequence.** -/
theorem isAppellSequence_bernoulli : IsAppellSequence (bernoulli : ℕ → ℚ[X]) :=
  isAppellSequence_of_derivative (c := 1) (by rw [Polynomial.bernoulli_zero, C_1]) one_ne_zero
    fun n => by
    rw [derivative_bernoulli_add_one]; push_cast; rfl

/-- **The (probabilists') Hermite polynomials form an Appell sequence.** -/
theorem isAppellSequence_hermite : IsAppellSequence (hermite : ℕ → ℤ[X]) :=
  isAppellSequence_of_derivative (c := 1) hermite_zero one_ne_zero derivative_hermite_succ

/-- **The Euler polynomials**, by the recursion `Eₙ = tⁿ − ½ ∑_{k<n} C(n, k) E_k`. -/
def eulerPolynomial (n : ℕ) : ℚ[X] :=
  X ^ n - C (1 / 2) * ∑ k : Fin n, (n.choose k : ℚ[X]) * eulerPolynomial k
termination_by n
decreasing_by exact k.2

/-- The defining recursion, with the sum over `range n`. -/
theorem eulerPolynomial_eq (n : ℕ) :
    eulerPolynomial n =
      X ^ n - C (1 / 2) * ∑ k ∈ Finset.range n, (n.choose k : ℚ[X]) * eulerPolynomial k := by
  rw [eulerPolynomial, Fin.sum_univ_eq_sum_range (fun k => (n.choose k : ℚ[X]) * eulerPolynomial k)]

@[simp]
theorem eulerPolynomial_zero : eulerPolynomial 0 = 1 := by
  rw [eulerPolynomial_eq]; simp

theorem eulerPolynomial_one : eulerPolynomial 1 = X - C (1 / 2) := by
  rw [eulerPolynomial_eq]; simp

theorem eulerPolynomial_two : eulerPolynomial 2 = X ^ 2 - X := by
  rw [eulerPolynomial_eq, Finset.sum_range_succ, Finset.sum_range_one, eulerPolynomial_zero,
    eulerPolynomial_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.choose_one_right, Nat.cast_ofNat]
  have h : C (1 / 2 : ℚ) * (2 : ℚ[X]) = 1 := by
    rw [← map_ofNat C 2, ← C_mul]; norm_num
  linear_combination (C (1 / 2 : ℚ) - X) * h

/-- `Eₙ₊₁′ = (n + 1) Eₙ`. -/
theorem derivative_eulerPolynomial_succ (n : ℕ) :
    derivative (eulerPolynomial (n + 1)) = ((n + 1 : ℕ) : ℚ[X]) * eulerPolynomial n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [eulerPolynomial_eq (n + 1), eulerPolynomial_eq n, derivative_sub, derivative_X_pow,
      derivative_mul, derivative_C, zero_mul, zero_add, derivative_sum, Finset.sum_range_succ',
      Nat.add_sub_cancel, mul_sub, ← C_eq_natCast, map_natCast]
    simp only [derivative_mul, derivative_natCast, derivative_C, zero_mul, zero_add,
      eulerPolynomial_zero,
      derivative_one, mul_zero, add_zero]
    have hs : ∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℚ[X]) *
        derivative (eulerPolynomial (k + 1)) =
        ((n + 1 : ℕ) : ℚ[X]) * ∑ k ∈ Finset.range n, (n.choose k : ℚ[X]) * eulerPolynomial k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ih k (Finset.mem_range.mp hk), ← mul_assoc, ← Nat.cast_mul, ← Nat.add_one_mul_choose_eq,
        Nat.cast_mul, mul_assoc]
    rw [hs]
    ring

/-- **The Euler polynomials form an Appell sequence.** -/
theorem isAppellSequence_eulerPolynomial : IsAppellSequence eulerPolynomial :=
  isAppellSequence_of_derivative (c := 1) (by rw [eulerPolynomial_zero, C_1]) one_ne_zero
    derivative_eulerPolynomial_succ

end ClassicalAnalysis
