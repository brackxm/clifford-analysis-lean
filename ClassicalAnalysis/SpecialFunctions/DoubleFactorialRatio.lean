/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ratios of double factorials

Clifford-free.  [DBDS11, proof of Theorem 6.4, p. 28].  The double factorial is monotone,
`a‼ ≤ b‼` for `a ≤ b`, so that `a‼/b‼ ≤ 1`; and `b‼/a‼` is unbounded along `a → ∞` as soon as
`b > a`: `x_a = (a + 1)‼/a‼` satisfies `x_a x_{a−1} = a + 1`.  These give the bounds of the
eigenvalues of the class of Clifford–Fourier transforms in `k`.

## Main results

* `doubleFactorial_mono` — `a ≤ b → a‼ ≤ b‼`.
* `doubleFactorial_div_le_one` — `a‼/b‼ ≤ 1` for `a ≤ b`.
* `exists_lt_doubleFactorial_div` — for `d ≥ 1` and every `C`, some `a ≥ a₀` has
  `C < (a + d)‼/a‼`.

See the reference key in `references.md`.
-/

@[expose] public section

open scoped Nat

namespace ClassicalAnalysis

theorem doubleFactorial_pos (n : ℕ) : 0 < n‼ := Nat.pos_of_ne_zero (by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · decide
    · decide
    · rw [Nat.doubleFactorial_add_two]; exact mul_ne_zero (by omega) (ih n (by omega)))

/-- `n‼ ≤ (n + 1)‼`. -/
theorem doubleFactorial_le_succ : ∀ n : ℕ, n‼ ≤ (n + 1)‼
  | 0 => le_rfl
  | 1 => by decide
  | n + 2 => by
    rw [Nat.doubleFactorial_add_two, show n + 2 + 1 = (n + 1) + 2 by ring,
      Nat.doubleFactorial_add_two]
    exact Nat.mul_le_mul (by omega) (doubleFactorial_le_succ n)

/-- **`a ≤ b → a‼ ≤ b‼`**. -/
theorem doubleFactorial_mono {a b : ℕ} (h : a ≤ b) : a‼ ≤ b‼ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (doubleFactorial_le_succ _)

/-- **`a‼/b‼ ≤ 1`** for `a ≤ b`. -/
theorem doubleFactorial_div_le_one {a b : ℕ} (h : a ≤ b) :
    ((a‼ : ℕ) : ℝ) / ((b‼ : ℕ) : ℝ) ≤ 1 := by
  have hb : (0 : ℝ) < (b‼ : ℕ) := by exact_mod_cast doubleFactorial_pos b
  rw [div_le_one hb]
  exact_mod_cast doubleFactorial_mono h

/-- **Polynomial growth**: `b‼ ≤ (b + 1)^(b − a) a‼` for `a ≤ b`. -/
theorem doubleFactorial_le_pow_mul {a b : ℕ} (h : a ≤ b) : b‼ ≤ (b + 1) ^ (b - a) * a‼ := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 : (b + 1)‼ ≤ (b + 1) * b‼ := by
      rw [Nat.doubleFactorial_add_one]
      exact Nat.mul_le_mul_left _ (doubleFactorial_mono (by omega))
    calc (b + 1)‼ ≤ (b + 1) * b‼ := h1
      _ ≤ (b + 1) * ((b + 1) ^ (b - a) * a‼) := Nat.mul_le_mul_left _ ih
      _ ≤ (b + 1 + 1) * ((b + 1 + 1) ^ (b - a) * a‼) := by
          exact Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
      _ = (b + 1 + 1) ^ (b + 1 - a) * a‼ := by
          rw [show b + 1 - a = (b - a) + 1 by omega, pow_succ]; ring

/-- `(a + 1)‼/a‼ · a‼/(a − 1)‼ = a + 1`, i.e. `(a + 2)‼ = (a + 2) a‼`. -/
private theorem ratio_mul_ratio (a : ℕ) :
    (((a + 2)‼ : ℕ) : ℝ) / (((a + 1)‼ : ℕ) : ℝ) * ((((a + 1)‼ : ℕ) : ℝ) / ((a‼ : ℕ) : ℝ)) =
      a + 2 := by
  have h1 : (0 : ℝ) < ((a + 1)‼ : ℕ) := by exact_mod_cast doubleFactorial_pos _
  have h0 : (0 : ℝ) < (a‼ : ℕ) := by exact_mod_cast doubleFactorial_pos _
  rw [Nat.doubleFactorial_add_two]
  push_cast
  have h0' := h0.ne'
  have h1' := h1.ne'
  field_simp

/-- **Unboundedness**: for `d ≥ 1`, every `C` and every `a₀`, some `a ≥ a₀` has
`C < (a + d)‼/a‼`. -/
theorem exists_lt_doubleFactorial_div {d : ℕ} (hd : 1 ≤ d) (C : ℝ) (a₀ : ℕ) :
    ∃ a, a₀ ≤ a ∧ C < (((a + d)‼ : ℕ) : ℝ) / ((a‼ : ℕ) : ℝ) := by
  -- `x_a = (a + 1)‼/a‼ ≤ (a + d)‼/a‼`, and `x_{a+1} x_a = a + 2` makes `x` unbounded
  have hx : ∀ a, (((a + 1)‼ : ℕ) : ℝ) / ((a‼ : ℕ) : ℝ) ≤ (((a + d)‼ : ℕ) : ℝ) / ((a‼ : ℕ) : ℝ) :=
    fun a => by
      have h0 : (0 : ℝ) < (a‼ : ℕ) := by exact_mod_cast doubleFactorial_pos _
      gcongr
      exact_mod_cast doubleFactorial_mono (by omega)
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  set x : ℕ → ℝ := fun a => (((a + 1)‼ : ℕ) : ℝ) / ((a‼ : ℕ) : ℝ)
  have hxle : ∀ a, a₀ ≤ a → x a ≤ C := fun a ha => (hx a).trans (hcon a ha)
  have hxpos : ∀ a, 0 < x a := fun a => by
    have h1 : (0 : ℝ) < ((a + 1)‼ : ℕ) := by exact_mod_cast doubleFactorial_pos _
    have h0 : (0 : ℝ) < (a‼ : ℕ) := by exact_mod_cast doubleFactorial_pos _
    exact div_pos h1 h0
  -- choose `a ≥ a₀` with `a + 2 > C²`
  obtain ⟨a, ha⟩ := exists_nat_gt (C ^ 2 + a₀)
  have hC : 0 < C := (hxpos a₀).trans_le (hxle a₀ le_rfl)
  have h2 := ratio_mul_ratio a
  have hle1 := hxle (a + 1) (by
    have : (a₀ : ℝ) < a := by nlinarith [sq_nonneg C]
    exact_mod_cast (show a₀ ≤ a + 1 by exact_mod_cast (by
      have : (a₀ : ℝ) ≤ a + 1 := by linarith
      exact_mod_cast this)))
  have hle0 := hxle a (by
    have : (a₀ : ℝ) ≤ a := by nlinarith [sq_nonneg C]
    exact_mod_cast this)
  have hprod : x (a + 1) * x a ≤ C * C :=
    mul_le_mul hle1 hle0 (hxpos a).le hC.le
  simp only [x] at hprod
  rw [h2] at hprod
  nlinarith

end ClassicalAnalysis
