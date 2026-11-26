/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# The Chu–Vandermonde identity for rising factorials, and `Γ(y + n) = (y)_n Γ(y)`

Clifford-free.

* `ascPochhammer_eval_add` — `(a)_{j+n} = (a)_j (a + j)_n`.
* `sum_antidiagonal_choose_mul_ascPochhammer` — **Chu–Vandermonde**:
  `∑_{i + j = n} C(n, i) (−1)^i (a)_i (c + i)_j = (c − a)_n`, i.e. `₂F₁(−n, a; c; 1)
  = (c − a)_n/(c)_n`, by induction on `n` with Pascal's rule.
* `ascPochhammer_eval_two_mul` — the duplication `(2y)_{2j} = 4^j (y)_j (y + 1/2)_j`.
* `Gamma_add_nat_eq_mul_ascPochhammer` — `Γ(y + n) = (y)_n Γ(y)` unless `y + i = 0` for an
  `i < n`.
* `Gamma_div_Gamma_sub_nat` — `Γ(x)/Γ(x − n) = (x − n)_n` for `x > 0`, with `Γ` at its poles read
  as `0` and `x/0 = 0`.
* `tendsto_Gamma_add_nat_div_Gamma` — `Γ(a + ε)/Γ(b + ε) → (b)_n` for `a = b + n` as `ε → 0`,
  `ε ≠ 0`, for every real `b`, poles included (the ratio of the residues);
  `tendsto_Gamma_div_Gamma_add_nat`, its inverse when `(b)_n ≠ 0`;
  `ascPochhammer_eval_ne_zero_of_add_lt` — `(x)_n ≠ 0` when `x + n < 1`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter Topology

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

/-- `(2y)_{2j} = 4^j (y)_j (y + 1/2)_j`. -/
theorem ascPochhammer_eval_two_mul (y : ℝ) (j : ℕ) :
    (ascPochhammer ℝ (2 * j)).eval (2 * y) =
      4 ^ j * (ascPochhammer ℝ j).eval y * (ascPochhammer ℝ j).eval (y + 1 / 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    ring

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

/-- `(x)_n ≠ 0` when `x + n − 1 < 0`. -/
theorem ascPochhammer_eval_ne_zero_of_add_lt {x : ℝ} {n : ℕ} (h : x + n < 1) :
    (ascPochhammer ℝ n).eval x ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, hj, hjx⟩
  have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  linarith

/-- Off the poles of `Γ` near `b`: `Γ(b + ε) ≠ 0` for small `ε ≠ 0`. -/
theorem eventually_Gamma_add_ne_zero (b : ℝ) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), Real.Gamma (b + ε) ≠ 0 := by
  by_cases hb : ∃ j : ℕ, b = -j
  · obtain ⟨j, rfl⟩ := hb
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos)] with ε hε hε1
    refine Real.Gamma_ne_zero fun i hi => hε ?_
    have he : ε = ((j - i : ℤ) : ℝ) := by push_cast; linarith
    have h1 : |((j - i : ℤ) : ℝ)| < 1 := by rw [← he, abs_lt]; exact ⟨hε1.1, hε1.2⟩
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1
    rw [Set.mem_singleton_iff, he, h1, Int.cast_zero]
  · push Not at hb
    have hΓ : ContinuousAt Real.Gamma (b + 0) := by
      simpa using (Real.differentiableAt_Gamma hb).continuousAt
    have hc : ContinuousAt (fun ε => Real.Gamma (b + ε)) 0 :=
      hΓ.comp (f := fun ε : ℝ => b + ε) (continuous_const.add continuous_id).continuousAt
    exact nhdsWithin_le_nhds (hc.eventually_ne (by simpa using Real.Gamma_ne_zero hb))

/-- **`Γ(a + ε)/Γ(b + ε) → (b)_n`** for `a = b + n`, as `ε → 0`, `ε ≠ 0`, for every real `b`: at
the poles the ratio of residues. -/
theorem tendsto_Gamma_add_nat_div_Gamma {a b : ℝ} {n : ℕ} (hab : a = b + n) :
    Tendsto (fun ε => Real.Gamma (a + ε) / Real.Gamma (b + ε)) (𝓝[≠] 0)
      (𝓝 ((ascPochhammer ℝ n).eval b)) := by
  subst hab
  have hc : Tendsto (fun ε : ℝ => (ascPochhammer ℝ n).eval (b + ε)) (𝓝[≠] 0)
      (𝓝 ((ascPochhammer ℝ n).eval b)) := by
    have h := Continuous.tendsto' (f := fun ε : ℝ => (ascPochhammer ℝ n).eval (b + ε))
      ((ascPochhammer ℝ n).continuous.comp (continuous_const.add continuous_id)) 0
      ((ascPochhammer ℝ n).eval b) (by simp)
    exact h.mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [eventually_Gamma_add_ne_zero b] with ε hε
  have hy : ∀ i < n, b + ε + i ≠ 0 := fun i _ h =>
    hε ((Real.Gamma_eq_zero_iff _).2 ⟨i, by linarith⟩)
  rw [show b + n + ε = (b + ε) + n by ring, Gamma_add_nat_eq_mul_ascPochhammer hy,
    mul_div_cancel_right₀ _ hε]

/-- **`Γ(b + ε)/Γ(a + ε) → 1/(b)_n`** for `a = b + n` when `(b)_n ≠ 0`. -/
theorem tendsto_Gamma_div_Gamma_add_nat {a b : ℝ} {n : ℕ} (hab : a = b + n)
    (h : (ascPochhammer ℝ n).eval b ≠ 0) :
    Tendsto (fun ε => Real.Gamma (b + ε) / Real.Gamma (a + ε)) (𝓝[≠] 0)
      (𝓝 ((ascPochhammer ℝ n).eval b)⁻¹) := by
  simpa only [inv_div] using (tendsto_Gamma_add_nat_div_Gamma hab).inv₀ h

/-! ## Pochhammer symbols at negative integers and half-integers -/

/-- `(−n)_k = (−1)^k n(n − 1)⋯(n − k + 1)`. -/
theorem ascPochhammer_eval_neg_natCast (n k : ℕ) :
    (ascPochhammer ℝ k).eval (-(n : ℝ)) = (-1) ^ k * (n.descFactorial k : ℝ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]

open scoped Nat in
/-- `(3/2)_n = 3·5⋯(2n + 1)/2ⁿ`. -/
theorem ascPochhammer_eval_three_div_two (n : ℕ) :
    (ascPochhammer ℝ n).eval (3 / 2) = ((2 * n + 1)‼ : ℝ) / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring,
      Nat.doubleFactorial_add_two]
    push_cast
    field_simp
    ring

open scoped Nat in
/-- `(1/2)_k = 1·3⋯(2k − 1)/2^k`. -/
theorem ascPochhammer_eval_one_div_two (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 / 2) = ((2 * k - 1)‼ : ℝ) / 2 ^ k := by
  rcases k with _ | n
  · simp
  · rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, ascPochhammer_eval_three_div_two,
      show 2 * (n + 1) - 1 = 2 * n + 1 by omega, pow_succ]
    field_simp

/-- `(1/2 − k)_n = (−1)ⁿ(k − 1/2)(k − 3/2)⋯(k − n + 1/2)`, read at `n = k` and `n = k − 1`. -/
theorem ascPochhammer_eval_one_div_two_sub (k n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2 - (k : ℝ)) =
      (-1) ^ n * (ascPochhammer ℝ n).eval ((k : ℝ) - n + 1 / 2) := by
  rw [show (1 / 2 : ℝ) - k = -((k : ℝ) - 1 / 2) by ring, ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_ascPochhammer]
  ring_nf

end ClassicalAnalysis
