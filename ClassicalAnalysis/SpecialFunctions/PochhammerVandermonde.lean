/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The Chu–Vandermonde identity for rising factorials, and `Γ(y + n) = (y)_n Γ(y)`

Clifford-free.

* `ascPochhammer_eval_add` — `(a)_{j+n} = (a)_j (a + j)_n`.
* `sum_antidiagonal_choose_mul_ascPochhammer` — **Chu–Vandermonde**:
  `∑_{i + j = n} C(n, i) (−1)^i (a)_i (c + i)_j = (c − a)_n`, i.e. `₂F₁(−n, a; c; 1)
  = (c − a)_n/(c)_n`, by induction on `n` with Pascal's rule.
* `Gamma_add_nat_eq_mul_ascPochhammer` — `Γ(y + n) = (y)_n Γ(y)` unless `y + i = 0` for an
  `i < n`.
* `Gamma_div_Gamma_sub_nat` — `Γ(x)/Γ(x − n) = (x − n)_n` for `x > 0`, with `Γ` at its poles read
  as `0` and `x/0 = 0`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace ClassicalAnalysis

/-- `(a)_{j+n} = (a)_j (a + j)_n`: mathlib's `ascPochhammer_mul`, evaluated. -/
theorem ascPochhammer_eval_add {R : Type*} [CommSemiring R] (a : R) (j n : ℕ) :
    (ascPochhammer R (j + n)).eval a =
      (ascPochhammer R j).eval a * (ascPochhammer R n).eval (a + j) := by
  rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]

/-- **The Chu–Vandermonde identity**: `∑_{i + j = n} C(n, i) (−1)^i (a)_i (c + i)_j = (c − a)_n`
in any commutative ring. -/
theorem sum_antidiagonal_choose_mul_ascPochhammer {R : Type*} [CommRing R] (n : ℕ) (a c : R) :
    ∑ ij ∈ antidiagonal n, (n.choose ij.1 : R) * ((-1) ^ ij.1 * (ascPochhammer R ij.1).eval a *
      (ascPochhammer R ij.2).eval (c + ij.1)) = (ascPochhammer R n).eval (c - a) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_mul (fun i j => (-1) ^ i * (ascPochhammer R i).eval a *
      (ascPochhammer R j).eval (c + i)) n]
    have h2 : ∀ ij ∈ antidiagonal n, (n.choose ij.2 : R) * ((-1) ^ (ij.1 + 1) *
        (ascPochhammer R (ij.1 + 1)).eval a * (ascPochhammer R ij.2).eval (c + (ij.1 + 1 : ℕ))) =
        (n.choose ij.1 : R) * ((-1) ^ ij.1 * (ascPochhammer R ij.1).eval a *
          (ascPochhammer R ij.2).eval (c + 1 + ij.1)) * (-(a + ij.1)) := by
      intro ij hij
      rw [mem_antidiagonal] at hij
      rw [Nat.choose_symm_of_eq_add hij.symm, ascPochhammer_succ_eval]
      push_cast
      rw [show c + (ij.1 + 1) = c + 1 + ij.1 by ring]
      ring
    have h1 : ∀ ij ∈ antidiagonal n, (n.choose ij.1 : R) * ((-1) ^ ij.1 *
        (ascPochhammer R ij.1).eval a * (ascPochhammer R (ij.2 + 1)).eval (c + ij.1)) =
        (n.choose ij.1 : R) * ((-1) ^ ij.1 * (ascPochhammer R ij.1).eval a *
          (ascPochhammer R ij.2).eval (c + 1 + ij.1)) * (c + ij.1) := by
      intro ij _
      rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
        show c + ij.1 + 1 = c + 1 + ij.1 by ring]
      ring
    rw [sum_congr rfl h1, sum_congr rfl h2, ← sum_add_distrib]
    have h3 : ∀ ij ∈ antidiagonal n, (n.choose ij.1 : R) * ((-1) ^ ij.1 *
        (ascPochhammer R ij.1).eval a * (ascPochhammer R ij.2).eval (c + 1 + ij.1)) *
          (c + ij.1) + (n.choose ij.1 : R) * ((-1) ^ ij.1 * (ascPochhammer R ij.1).eval a *
          (ascPochhammer R ij.2).eval (c + 1 + ij.1)) * (-(a + ij.1)) =
        (c - a) * ((n.choose ij.1 : R) * ((-1) ^ ij.1 * (ascPochhammer R ij.1).eval a *
          (ascPochhammer R ij.2).eval (c + 1 + ij.1))) := fun ij _ => by ring
    rw [sum_congr rfl h3, ← mul_sum, ih (c + 1), ascPochhammer_succ_left, eval_mul, eval_X,
      eval_comp, eval_add, eval_X, eval_one, show c + 1 - a = c - a + 1 by ring]

/-- `Γ(y + n) = (y)_n Γ(y)` for real `y` with `y + i ≠ 0` for every `i < n`. -/
theorem Gamma_add_nat_eq_mul_ascPochhammer {y : ℝ} {n : ℕ} (hy : ∀ i < n, y + i ≠ 0) :
    Real.Gamma (y + n) = (ascPochhammer ℝ n).eval y * Real.Gamma y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (hy n (by omega)),
      ih fun i hi => hy i (by omega), ascPochhammer_succ_eval]
    ring

/-- `Γ(x)/Γ(x − n) = (x − n)_n` for `x > 0`; when `x − n` is a pole of `Γ` both sides are `0`. -/
theorem Gamma_div_Gamma_sub_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma x / Real.Gamma (x - n) = (ascPochhammer ℝ n).eval (x - n) := by
  by_cases h : ∀ i < n, x - n + i ≠ 0
  · have hΓ : Real.Gamma (x - n) ≠ 0 := by
      refine Real.Gamma_ne_zero fun m hm => ?_
      rcases lt_or_ge m n with hmn | hmn
      · exact h m hmn (by rw [hm]; ring)
      · have : (n : ℝ) ≤ m := by exact_mod_cast hmn
        linarith
    have e := Gamma_add_nat_eq_mul_ascPochhammer h
    rw [sub_add_cancel] at e
    rw [e, mul_div_cancel_right₀ _ hΓ]
  · push Not at h
    obtain ⟨i, hi, hi0⟩ := h
    have hx' : x - n = -(i : ℝ) := by linarith
    rw [hx', Real.Gamma_neg_nat_eq_zero, div_zero, eq_comm, ascPochhammer_eval_eq_zero_iff]
    exact ⟨i, hi, by simp⟩

end ClassicalAnalysis
