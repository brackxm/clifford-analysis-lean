/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# The Gegenbauer polynomials `C_k^μ` on the real line

[DSS92, III.1.1, p. 282] starts from the Gegenbauer polynomials on the real line, which it does
not define, and [DSS92, III.2.2, p. 312] writes the CK extension of `x^s P_k` through them.
Mathlib has no Gegenbauer polynomials.  This file defines `C_k^μ ∈ ℝ[X]`, for every real `μ`,
by the three-term recurrence [DLMF, (18.9.1) and Table 18.9.1]

`k C_k^μ = 2(k + μ − 1) X C_{k−1}^μ − (k + 2μ − 2) C_{k−2}^μ`,  `C_0^μ = 1`,  `C_1^μ = 2μ X`

(`gegenbauerPolynomial`, `gegenbauerPolynomial_recurrence`), and proves:

* the coefficients: the coefficient of `t^i` in `C_{i+2j}^μ` is
  `(−1)^j (μ)_{i+j} 2^i / (j! i!)` and all others vanish (`coeff_gegenbauerPolynomial`), hence
  the explicit sum [DLMF, (18.5.10)]
  `C_k^μ(t) = ∑_{j ≤ k/2} (−1)^j (μ)_{k−j} / (j! (k−2j)!) (2t)^{k−2j}`
  (`gegenbauerPolynomial_eq_sum`), `(μ)_n` being mathlib's `ascPochhammer`; with the one
  coefficient `gegenbauerCoeff μ s l`, the coefficient of `t^{s−2l}` in `C_s^μ`,
  `C_s^μ = ∑_l gegenbauerCoeff μ s l X^{s−2l}` (`gegenbauerPolynomial_eq_sum_gegenbauerCoeff`;
  evaluated, `gegenbauerPolynomial_eval_eq_sum`), and the step `gegenbauerCoeff_succ` behind
  the `x₀`-derivative of the homogenized polynomial in `CK/Gegenbauer.lean`;
* degree at most `k`, leading coefficient `2^k (μ)_k / k!` [DLMF, Table 18.3.1], and degree
  exactly `k` when `(μ)_k ≠ 0`, e.g. for `μ > 0` (`natDegree_gegenbauerPolynomial`);
* the parity `C_k^μ(−t) = (−1)^k C_k^μ(t)` [DLMF, Table 18.6.1];
* the value `C_{2p}^μ(0) = (−1)^p (μ)_p / p!` (`gegenbauerPolynomial_eval_zero_even`);
* the value at `1`, `C_k^μ(1) = (2μ)_k / k!` [DLMF, Table 18.6.1]
  (`gegenbauerPolynomial_eval_one`);
* the derivative `d/dt C_{k+1}^μ = 2μ C_k^{μ+1}` [DLMF, (18.9.19)];
* the Gegenbauer differential equation `(1 − t²) y'' − (2μ + 1) t y' + k(k + 2μ) y = 0`
  [DLMF, Table 18.8.1];
* lowering the parameter, `2(μ − 1)((1 − t²)C_k^μ′ + (1 − 2μ)t C_k^μ)
  = −(k + 1)(k + 2μ − 1)C_{k+1}^{μ−1}` (`gegenbauerPolynomial_sub_one_succ`), and at the imaginary
  point, for `f_k(w) = i^k C_k^μ(iw)`: `2(μ − 1)((1 + w²)f_k′ − (1 − 2μ)w f_k)
  = −(k + 1)(k + 2μ − 1)i^{k+1}C_{k+1}^{μ−1}(iw)` (`gegenbauerPolynomial_sub_one_succ_I`), the
  recurrence of the downstream potentials of [BDeBDeS14, §4.3]
  (`ClassicalAnalysis/HalfSpace/PotentialGegenbauer.lean`).

Everything is proved on coefficients, with no hypothesis on `μ`.  The generating function
is in `Gegenbauer/GeneratingFunction.lean`; orthogonality on `(−1, 1)` is in
`Gegenbauer/Orthogonality.lean`.

**The equation in [DSS92, III.2.2, proof of Theorem 2.2.1, p. 313] has a sign error.**  With
`μ = (m − 1)/2 + k`, so that `2μ + 1 = 2k + m`, the source eliminates to
`(1 − t²)A'' − (2k + m)tA' − s(2k + s + m − 1)A = 0` and concludes `A = λ C_s^μ`.  The last term
must be `+ s(s + 2μ) A`: `C_1^μ` does not satisfy the printed equation unless `μ = 0` or
`μ = −1/2` (`gegenbauerPolynomial_one_not_printedEquation`).  The source's conclusion is
nevertheless right; it is `ckExtension_polynomialPositionPower_eq_ckGegenbauerExtension`
(`CK/Gegenbauer.lean`), proved there without the equation.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ClassicalAnalysis

open Polynomial

/-- **The Gegenbauer polynomial** `C_k^μ ∈ ℝ[X]`, by the three-term recurrence
`(k + 2) C_{k+2}^μ = 2(k + 1 + μ) X C_{k+1}^μ − (k + 2μ) C_k^μ`, `C_0^μ = 1`, `C_1^μ = 2μ X`
[DLMF, (18.9.1) and Table 18.9.1]. -/
def gegenbauerPolynomial (μ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => C (2 * μ) * X
  | k + 2 => C (((k : ℝ) + 2)⁻¹) *
      (C (2 * ((k : ℝ) + 1 + μ)) * X * gegenbauerPolynomial μ (k + 1) -
        C ((k : ℝ) + 2 * μ) * gegenbauerPolynomial μ k)

/-- `C_0^μ = 1`. -/
@[simp]
theorem gegenbauerPolynomial_zero (μ : ℝ) : gegenbauerPolynomial μ 0 = 1 := rfl

/-- `C_1^μ = 2μ X`. -/
@[simp]
theorem gegenbauerPolynomial_one (μ : ℝ) : gegenbauerPolynomial μ 1 = C (2 * μ) * X := rfl

/-- The defining step of the recurrence. -/
theorem gegenbauerPolynomial_add_two (μ : ℝ) (k : ℕ) :
    gegenbauerPolynomial μ (k + 2) = C (((k : ℝ) + 2)⁻¹) *
      (C (2 * ((k : ℝ) + 1 + μ)) * X * gegenbauerPolynomial μ (k + 1) -
        C ((k : ℝ) + 2 * μ) * gegenbauerPolynomial μ k) := rfl

/-- **The three-term recurrence** [DLMF, (18.9.1) and Table 18.9.1], with `k + 2` for `k`:
`k C_k^μ = 2(k + μ − 1) X C_{k−1}^μ − (k + 2μ − 2) C_{k−2}^μ`. -/
theorem gegenbauerPolynomial_recurrence (μ : ℝ) (k : ℕ) :
    C ((k : ℝ) + 2) * gegenbauerPolynomial μ (k + 2) =
      C (2 * ((k : ℝ) + 1 + μ)) * X * gegenbauerPolynomial μ (k + 1) -
        C ((k : ℝ) + 2 * μ) * gegenbauerPolynomial μ k := by
  rw [gegenbauerPolynomial_add_two, ← mul_assoc, ← C_mul,
    mul_inv_cancel₀ (by positivity : (k : ℝ) + 2 ≠ 0), C_1, one_mul]

/-! ### Coefficients -/

/-- The recurrence at the constant coefficient. -/
theorem coeff_gegenbauerPolynomial_add_two_zero (μ : ℝ) (k : ℕ) :
    (gegenbauerPolynomial μ (k + 2)).coeff 0 =
      ((k : ℝ) + 2)⁻¹ * (-((k : ℝ) + 2 * μ) * (gegenbauerPolynomial μ k).coeff 0) := by
  simp only [gegenbauerPolynomial_add_two, coeff_C_mul, coeff_sub, mul_assoc, coeff_X_mul_zero]
  ring

/-- The recurrence at the coefficient of `t^{i+1}`. -/
theorem coeff_gegenbauerPolynomial_add_two_succ (μ : ℝ) (k i : ℕ) :
    (gegenbauerPolynomial μ (k + 2)).coeff (i + 1) =
      ((k : ℝ) + 2)⁻¹ * (2 * ((k : ℝ) + 1 + μ) * (gegenbauerPolynomial μ (k + 1)).coeff i -
        ((k : ℝ) + 2 * μ) * (gegenbauerPolynomial μ k).coeff (i + 1)) := by
  simp only [gegenbauerPolynomial_add_two, coeff_C_mul, coeff_sub, mul_assoc, coeff_X_mul]

/-- **Degree at most `k`**: the coefficients of `C_k^μ` past `t^k` vanish. -/
theorem coeff_gegenbauerPolynomial_of_lt (μ : ℝ) :
    ∀ {k i : ℕ}, k < i → (gegenbauerPolynomial μ k).coeff i = 0
  | 0, i, h => by
      obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp [coeff_one]
  | 1, i, h => by
      obtain ⟨i, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      simp
  | k + 2, i, h => by
      obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [coeff_gegenbauerPolynomial_add_two_succ,
        coeff_gegenbauerPolynomial_of_lt μ (k := k + 1) (by omega),
        coeff_gegenbauerPolynomial_of_lt μ (k := k) (by omega)]
      ring

/-- `C_k^μ` has degree at most `k`. -/
theorem natDegree_gegenbauerPolynomial_le (μ : ℝ) (k : ℕ) :
    (gegenbauerPolynomial μ k).natDegree ≤ k :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ h => coeff_gegenbauerPolynomial_of_lt μ h

/-- **The coefficient of `t^{s−2l}` in `C_s^μ`**:
`(−1)^l (μ)_{s−l} 2^{s−2l} / (l! (s−2l)!)`, and `0` when `2l > s`
(`gegenbauerPolynomial_eq_sum_gegenbauerCoeff`). -/
def gegenbauerCoeff (μ : ℝ) (s l : ℕ) : ℝ :=
  if 2 * l ≤ s then
    (-1) ^ l * (ascPochhammer ℝ (s - l)).eval μ * 2 ^ (s - 2 * l) /
      ((l.factorial : ℝ) * ((s - 2 * l).factorial : ℝ))
  else 0

/-- Coefficients past the degree vanish. -/
theorem gegenbauerCoeff_of_lt {μ : ℝ} {s l : ℕ} (h : s < 2 * l) : gegenbauerCoeff μ s l = 0 := by
  simp [gegenbauerCoeff, not_le.mpr h]

/-- The coefficient for `2l ≤ s`. -/
theorem gegenbauerCoeff_of_le {μ : ℝ} {s l : ℕ} (h : 2 * l ≤ s) :
    gegenbauerCoeff μ s l = (-1) ^ l * (ascPochhammer ℝ (s - l)).eval μ * 2 ^ (s - 2 * l) /
      ((l.factorial : ℝ) * ((s - 2 * l).factorial : ℝ)) :=
  ite_eq_left h

/-- The one coefficient identity behind `∂₀ G_{s+1} = (s + 2μ) G_s` (`CK/Gegenbauer.lean`). -/
theorem gegenbauerCoeff_succ (μ : ℝ) (s l : ℕ) :
    gegenbauerCoeff μ (s + 1) l * ((s + 1 : ℕ) - 2 * l : ℝ) +
        2 * (l + 1) * gegenbauerCoeff μ (s + 1) (l + 1) =
      (s + 2 * μ) * gegenbauerCoeff μ s l := by
  rcases le_or_gt (2 * l) s with h | h
  · obtain ⟨a, rfl⟩ : ∃ a, s = 2 * l + a := ⟨s - 2 * l, by omega⟩
    have e1 : 2 * l + a + 1 - l = (l + a) + 1 := by omega
    have e2 : 2 * l + a + 1 - 2 * l = a + 1 := by omega
    have e3 : 2 * l + a - l = l + a := by omega
    have e4 : 2 * l + a - 2 * l = a := by omega
    have hsl : 2 * l ≤ 2 * l + a + 1 := by omega
    simp only [gegenbauerCoeff, hsl, h, ↓reduceIte, e1, e2, e3, e4]
    rw [ascPochhammer_succ_eval, Nat.factorial_succ]
    rcases a with _ | a
    · have hno : ¬ 2 * (l + 1) ≤ 2 * l + 0 + 1 := by omega
      simp only [hno, ↓reduceIte]
      push_cast
      field_simp
      ring
    · have hyes : 2 * (l + 1) ≤ 2 * l + (a + 1) + 1 := by omega
      have e5 : 2 * l + (a + 1) + 1 - (l + 1) = l + (a + 1) := by omega
      have e6 : 2 * l + (a + 1) + 1 - 2 * (l + 1) = a := by omega
      simp only [hyes, ↓reduceIte, e5, e6]
      rw [Nat.factorial_succ l, Nat.factorial_succ a]
      push_cast
      field_simp
      ring
  · rw [gegenbauerCoeff_of_lt h, gegenbauerCoeff_of_lt (by omega : s + 1 < 2 * (l + 1))]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
    · have hc : ((s + 1 : ℕ) : ℝ) = 2 * l := by exact_mod_cast h'
      rw [hc]; ring
    · rw [gegenbauerCoeff_of_lt h']; ring

/-- `(μ)_{n+1} = μ (μ + 1)_n`. -/
theorem eval_ascPochhammer_succ_eq_mul_eval_add_one (n : ℕ) (μ : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval μ = μ * (ascPochhammer ℝ n).eval (μ + 1) := by
  rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]

/-- **The coefficient of `t^i` in `C_{i+2j}^μ`** is `(−1)^j (μ)_{i+j} 2^i / (j! i!)`. -/
theorem coeff_gegenbauerPolynomial_add_two_mul (μ : ℝ) (i j : ℕ) :
    (gegenbauerPolynomial μ (i + 2 * j)).coeff i =
      (-1) ^ j * (ascPochhammer ℝ (i + j)).eval μ * 2 ^ i /
        ((j.factorial : ℝ) * (i.factorial : ℝ)) := by
  suffices h : ∀ k, ∀ i j, i + 2 * j = k →
      (gegenbauerPolynomial μ k).coeff i = (-1) ^ j * (ascPochhammer ℝ (i + j)).eval μ * 2 ^ i /
        ((j.factorial : ℝ) * (i.factorial : ℝ)) from h _ i j rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i j hk
  subst hk
  rcases i with _ | i
  · rcases j with _ | j
    · simp
    · rw [show 0 + 2 * (j + 1) = 2 * j + 2 by ring, coeff_gegenbauerPolynomial_add_two_zero,
        ih (2 * j) (by omega) 0 j (by ring)]
      simp only [zero_add, Nat.factorial_zero, Nat.cast_one, mul_one,
        pow_zero, pow_succ, ascPochhammer_succ_eval, Nat.factorial_succ]
      push_cast
      have : (0 : ℝ) < j.factorial := by positivity
      field_simp
      ring
  · rcases j with _ | j
    · rcases i with _ | i
      · simp [mul_comm]
      · rw [show i + 1 + 1 + 2 * 0 = i + 2 by ring, coeff_gegenbauerPolynomial_add_two_succ,
          ih (i + 1) (by omega) (i + 1) 0 (by ring),
          coeff_gegenbauerPolynomial_of_lt μ (k := i) (by omega)]
        simp only [add_zero, pow_zero, Nat.factorial_zero,
          Nat.cast_one, one_mul, pow_succ, ascPochhammer_succ_eval, Nat.factorial_succ]
        push_cast
        have : (0 : ℝ) < i.factorial := by positivity
        field_simp
        ring
    · rw [show i + 1 + 2 * (j + 1) = (i + 1 + 2 * j) + 2 by ring,
        coeff_gegenbauerPolynomial_add_two_succ,
        ih (i + 1 + 2 * j + 1) (by omega) i (j + 1) (by ring),
        ih (i + 1 + 2 * j) (by omega) (i + 1) j (by ring)]
      rw [show i + 1 + (j + 1) = (i + j + 1) + 1 by ring, show i + (j + 1) = i + j + 1 by ring,
        show i + 1 + j = i + j + 1 by ring, ascPochhammer_succ_eval (i + j + 1),
        Nat.factorial_succ i, Nat.factorial_succ j, pow_succ, pow_succ]
      push_cast
      have : (0 : ℝ) < i.factorial := by positivity
      have : (0 : ℝ) < j.factorial := by positivity
      field_simp
      ring

/-- The coefficients of `C_{i+2j+1}^μ` at `t^i` vanish: `C_k^μ` has the parity of `k`. -/
theorem coeff_gegenbauerPolynomial_add_two_mul_add_one (μ : ℝ) (i j : ℕ) :
    (gegenbauerPolynomial μ (i + 2 * j + 1)).coeff i = 0 := by
  suffices h : ∀ k, ∀ i j, i + 2 * j + 1 = k → (gegenbauerPolynomial μ k).coeff i = 0 from
    h _ i j rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i j hk
  subst hk
  rcases i with _ | i
  · rcases j with _ | j
    · simp
    · rw [show 0 + 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring,
        coeff_gegenbauerPolynomial_add_two_zero, ih (2 * j + 1) (by omega) 0 j (by ring)]
      ring
  · rw [show i + 1 + 2 * j + 1 = (i + 2 * j) + 2 by ring, coeff_gegenbauerPolynomial_add_two_succ,
      ih (i + 2 * j + 1) (by omega) i j rfl]
    rcases j with _ | j
    · rw [coeff_gegenbauerPolynomial_of_lt μ (k := i + 2 * 0) (by omega)]
      ring
    · rw [ih (i + 2 * (j + 1)) (by omega) (i + 1) j (by ring)]
      ring

/-- **The coefficients of `C_k^μ`**: the coefficient of `t^i` is
`(−1)^j (μ)_{i+j} 2^i / (j! i!)` when `k = i + 2j`, and `0` otherwise. -/
theorem coeff_gegenbauerPolynomial (μ : ℝ) (k i : ℕ) :
    (gegenbauerPolynomial μ k).coeff i =
      if i ≤ k ∧ Even (k - i) then
        (-1) ^ ((k - i) / 2) * (ascPochhammer ℝ (i + (k - i) / 2)).eval μ * 2 ^ i /
          ((((k - i) / 2).factorial : ℝ) * (i.factorial : ℝ))
      else 0 := by
  rcases lt_or_ge k i with h | h
  · rw [coeff_gegenbauerPolynomial_of_lt μ h, ite_eq_right (by omega)]
  obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
  rcases Nat.even_or_odd d with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show i + (j + j) = i + 2 * j by ring, coeff_gegenbauerPolynomial_add_two_mul,
      ite_eq_left ⟨by omega, ⟨j, by omega⟩⟩, show (i + 2 * j - i) / 2 = j by omega]
  · rw [← add_assoc, coeff_gegenbauerPolynomial_add_two_mul_add_one, ite_eq_right]
    rintro ⟨-, he⟩
    rw [show i + 2 * j + 1 - i = 2 * j + 1 by omega] at he
    exact Nat.not_even_iff_odd.mpr (odd_two_mul_add_one j) he

/-- **The explicit sum** [DLMF, (18.5.10)]:
`C_k^μ(t) = ∑_{j ≤ k/2} (−1)^j (μ)_{k−j} / (j! (k−2j)!) (2t)^{k−2j}`. -/
theorem gegenbauerPolynomial_eq_sum (μ : ℝ) (k : ℕ) :
    gegenbauerPolynomial μ k =
      ∑ j ∈ Finset.range (k / 2 + 1),
        C ((-1) ^ j * (ascPochhammer ℝ (k - j)).eval μ /
            ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ))) * (C 2 * X) ^ (k - 2 * j) := by
  ext i
  have hterm : ∀ j, (C ((-1) ^ j * (ascPochhammer ℝ (k - j)).eval μ /
      ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ))) * (C 2 * X) ^ (k - 2 * j)).coeff i =
      if i = k - 2 * j then (-1) ^ j * (ascPochhammer ℝ (k - j)).eval μ /
        ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ)) * 2 ^ (k - 2 * j) else 0 := by
    intro j
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [finsetSum_coeff, coeff_gegenbauerPolynomial]
  simp_rw [hterm]
  split_ifs with h
  · obtain ⟨hi, j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left (by omega), show (k - i) / 2 = j by omega,
        show k - j = i + j by omega, show k - 2 * j = i by omega]
      ring
    · intro l hl hlj
      rw [Finset.mem_range] at hl
      rw [ite_eq_right (by omega)]
    · intro hj'
      exact absurd (Finset.mem_range.mpr (by omega)) hj'
  · refine (Finset.sum_eq_zero fun l hl => ?_).symm
    rw [Finset.mem_range] at hl
    rw [ite_eq_right]
    intro hil
    exact h ⟨by omega, ⟨l, by omega⟩⟩

/-- **The explicit sum through `gegenbauerCoeff`**:
`C_s^μ = ∑_{l ≤ s} c_{s,l} X^{s−2l}`, the terms with `2l > s` being `0`. -/
theorem gegenbauerPolynomial_eq_sum_gegenbauerCoeff (μ : ℝ) (s : ℕ) :
    gegenbauerPolynomial μ s =
      ∑ l ∈ Finset.range (s + 1), C (gegenbauerCoeff μ s l) * X ^ (s - 2 * l) := by
  ext i
  rw [finsetSum_coeff, coeff_gegenbauerPolynomial]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · obtain ⟨hi, j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left (by omega), gegenbauerCoeff_of_le (by omega), show (s - i) / 2 = j by omega,
        show s - j = i + j by omega, show s - 2 * j = i by omega]
    · intro l _ hlj
      split_ifs with hl
      · exact gegenbauerCoeff_of_lt (by omega)
      · rfl
    · intro hj'
      exact absurd (Finset.mem_range.mpr (by omega)) hj'
  · refine (Finset.sum_eq_zero fun l _ => ?_).symm
    split_ifs with hl
    · by_cases h2 : 2 * l ≤ s
      · exact absurd ⟨by omega, ⟨l, by omega⟩⟩ h
      · exact gegenbauerCoeff_of_lt (by omega)
    · rfl

/-- `C_n^μ(t) = ∑_{i ≤ n/2} c_{n,i} t^{n−2i}` [DLMF, (18.5.10)]. -/
theorem gegenbauerPolynomial_eval_eq_sum (μ t : ℝ) (n : ℕ) :
    (gegenbauerPolynomial μ n).eval t =
      ∑ i ∈ Finset.range (n / 2 + 1), gegenbauerCoeff μ n i * t ^ (n - 2 * i) := by
  rw [gegenbauerPolynomial_eq_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    gegenbauerCoeff_of_le (by omega : 2 * i ≤ n)]
  rw [mul_pow]
  ring

/-- `C_{2p}^μ(0) = (−1)^p (μ)_p / p!`, the value [DSS92, III.2.2, Remark 2.2.2 (1), p. 314]
inverts to get `A_k^{2p}`. -/
theorem gegenbauerPolynomial_eval_zero_even (μ : ℝ) (p : ℕ) :
    (gegenbauerPolynomial μ (2 * p)).eval 0 =
      (-1) ^ p * (ascPochhammer ℝ p).eval μ / (p.factorial : ℝ) := by
  rw [gegenbauerPolynomial_eq_sum_gegenbauerCoeff, Polynomial.eval_finsetSum,
    Finset.sum_eq_single p]
  · have h : 2 * p - p = p := by omega
    simp [gegenbauerCoeff, h]
  · intro l _ hlp
    rcases le_or_gt (2 * l) (2 * p) with h | h
    · simp [zero_pow (by omega : 2 * p - 2 * l ≠ 0)]
    · simp [gegenbauerCoeff_of_lt h]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- **The leading coefficient** [DLMF, Table 18.3.1]: the coefficient of `t^k` in `C_k^μ` is
`2^k (μ)_k / k!`. -/
theorem coeff_gegenbauerPolynomial_self (μ : ℝ) (k : ℕ) :
    (gegenbauerPolynomial μ k).coeff k =
      2 ^ k * (ascPochhammer ℝ k).eval μ / (k.factorial : ℝ) := by
  have h := coeff_gegenbauerPolynomial_add_two_mul μ k 0
  rw [mul_zero, add_zero] at h
  rw [h]
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one]
  ring

/-- **`C_k^μ` has degree exactly `k`** when `(μ)_k ≠ 0`. -/
theorem natDegree_gegenbauerPolynomial {μ : ℝ} {k : ℕ} (h : (ascPochhammer ℝ k).eval μ ≠ 0) :
    (gegenbauerPolynomial μ k).natDegree = k := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_gegenbauerPolynomial_le μ k) ?_
  rw [coeff_gegenbauerPolynomial_self]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) h) this

/-- The leading coefficient of `C_k^μ` is `2^k (μ)_k / k!` when `(μ)_k ≠ 0`. -/
theorem leadingCoeff_gegenbauerPolynomial {μ : ℝ} {k : ℕ} (h : (ascPochhammer ℝ k).eval μ ≠ 0) :
    (gegenbauerPolynomial μ k).leadingCoeff =
      2 ^ k * (ascPochhammer ℝ k).eval μ / (k.factorial : ℝ) := by
  rw [leadingCoeff, natDegree_gegenbauerPolynomial h, coeff_gegenbauerPolynomial_self]

/-- For `μ > 0`, `C_k^μ` has degree exactly `k`. -/
theorem natDegree_gegenbauerPolynomial_of_pos {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    (gegenbauerPolynomial μ k).natDegree = k :=
  natDegree_gegenbauerPolynomial (ascPochhammer_pos k μ hμ).ne'

/-! ### Parity -/

/-- **Parity** [DLMF, Table 18.6.1]: `C_k^μ(−t) = (−1)^k C_k^μ(t)`. -/
theorem gegenbauerPolynomial_eval_neg (μ : ℝ) : ∀ (k : ℕ) (t : ℝ),
    (gegenbauerPolynomial μ k).eval (-t) = (-1) ^ k * (gegenbauerPolynomial μ k).eval t
  | 0, t => by simp
  | 1, t => by simp
  | k + 2, t => by
      simp only [gegenbauerPolynomial_add_two, eval_mul, eval_sub, eval_C, eval_X]
      rw [gegenbauerPolynomial_eval_neg μ (k + 1) t, gegenbauerPolynomial_eval_neg μ k t]
      ring

/-- Parity as a polynomial identity: `C_k^μ(−X) = (−1)^k C_k^μ(X)`. -/
theorem gegenbauerPolynomial_comp_neg_X (μ : ℝ) (k : ℕ) :
    (gegenbauerPolynomial μ k).comp (-X) = C ((-1) ^ k) * gegenbauerPolynomial μ k := by
  refine Polynomial.funext fun t => ?_
  rw [eval_comp, eval_neg, eval_X, gegenbauerPolynomial_eval_neg, eval_mul, eval_C]

/-! ### The derivative and the differential equation -/

/-- **The derivative** [DLMF, (18.9.19)]: `d/dt C_{k+1}^μ = 2μ C_k^{μ+1}`. -/
theorem derivative_gegenbauerPolynomial (μ : ℝ) (k : ℕ) :
    derivative (gegenbauerPolynomial μ (k + 1)) = C (2 * μ) * gegenbauerPolynomial (μ + 1) k := by
  ext i
  rw [coeff_derivative, coeff_C_mul, coeff_gegenbauerPolynomial, coeff_gegenbauerPolynomial,
    show k + 1 - (i + 1) = k - i by omega]
  by_cases h : i ≤ k ∧ Even (k - i)
  · rw [ite_eq_left ⟨by omega, h.2⟩, ite_eq_left h]
    rw [show i + 1 + (k - i) / 2 = (i + (k - i) / 2) + 1 by ring,
      eval_ascPochhammer_succ_eq_mul_eval_add_one, Nat.factorial_succ i, pow_succ]
    push_cast
    have : (0 : ℝ) < i.factorial := by positivity
    have : (0 : ℝ) < ((k - i) / 2).factorial := by positivity
    field_simp
  · rw [ite_eq_right (fun h' => h ⟨by omega, h'.2⟩), ite_eq_right h]
    simp

/-- The coefficient of `t^i` in `(1 − t²) p'' − a t p' + c p` is
`(i + 2)(i + 1) p_{i+2} + (c − i(i − 1) − a i) p_i`. -/
theorem coeff_gegenbauerOperator (p : ℝ[X]) (a c : ℝ) (i : ℕ) :
    ((1 - X ^ 2) * derivative (derivative p) - C a * X * derivative p + C c * p).coeff i =
      ((i : ℝ) + 2) * ((i : ℝ) + 1) * p.coeff (i + 2) +
        (c - (i : ℝ) * ((i : ℝ) - 1) - a * i) * p.coeff i := by
  rw [sub_mul, one_mul, coeff_add, coeff_sub, coeff_sub, mul_assoc, coeff_C_mul, coeff_C_mul,
    coeff_derivative, coeff_derivative]
  rcases i with _ | _ | i
  · simp
    ring
  · simp [coeff_X_pow_mul', coeff_derivative]
    ring
  · rw [coeff_X_pow_mul', ite_eq_left (by omega), coeff_X_mul, coeff_derivative, coeff_derivative,
      coeff_derivative, show i + 2 - 2 = i by omega]
    push_cast
    ring

/-- **The Gegenbauer differential equation** [DLMF, Table 18.8.1]:
`(1 − t²) y'' − (2μ + 1) t y' + k(k + 2μ) y = 0` for `y = C_k^μ`. -/
theorem gegenbauerPolynomial_differentialEquation (μ : ℝ) (k : ℕ) :
    (1 - X ^ 2) * derivative (derivative (gegenbauerPolynomial μ k)) -
        C (2 * μ + 1) * X * derivative (gegenbauerPolynomial μ k) +
        C ((k : ℝ) * (k + 2 * μ)) * gegenbauerPolynomial μ k = 0 := by
  ext i
  rw [coeff_gegenbauerOperator, coeff_zero]
  rcases lt_or_ge k i with h | h
  · rw [coeff_gegenbauerPolynomial_of_lt μ h, coeff_gegenbauerPolynomial_of_lt μ (by omega)]
    ring
  obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
  rcases Nat.even_or_odd d with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show i + (j + j) = i + 2 * j by ring, coeff_gegenbauerPolynomial_add_two_mul]
    rcases j with _ | j
    · rw [coeff_gegenbauerPolynomial_of_lt μ (by omega)]
      push_cast
      ring
    · rw [show i + 2 * (j + 1) = (i + 2) + 2 * j by ring, coeff_gegenbauerPolynomial_add_two_mul]
      rw [show i + 2 + j = (i + j + 1) + 1 by ring, show i + (j + 1) = i + j + 1 by ring,
        ascPochhammer_succ_eval (i + j + 1), Nat.factorial_succ (i + 1), Nat.factorial_succ i,
        Nat.factorial_succ j, pow_succ, pow_succ]
      push_cast
      have : (0 : ℝ) < i.factorial := by positivity
      have : (0 : ℝ) < j.factorial := by positivity
      field_simp
      ring
  · rw [← add_assoc, coeff_gegenbauerPolynomial_add_two_mul_add_one]
    rcases j with _ | j
    · rw [coeff_gegenbauerPolynomial_of_lt μ (by omega)]
      ring
    · rw [show i + 2 * (j + 1) + 1 = (i + 2) + 2 * j + 1 by ring,
        coeff_gegenbauerPolynomial_add_two_mul_add_one]
      ring

/-- The differential equation at a point: `(1 − t²) y''(t) − (2μ + 1) t y'(t) + k(k + 2μ) y(t) = 0`
for `y = C_k^μ`. -/
theorem gegenbauerPolynomial_differentialEquation_eval (μ : ℝ) (k : ℕ) (t : ℝ) :
    (1 - t ^ 2) * (derivative (derivative (gegenbauerPolynomial μ k))).eval t -
        (2 * μ + 1) * t * (derivative (gegenbauerPolynomial μ k)).eval t +
        (k : ℝ) * (k + 2 * μ) * (gegenbauerPolynomial μ k).eval t = 0 := by
  have h := congrArg (eval t) (gegenbauerPolynomial_differentialEquation μ k)
  simpa only [eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C, eval_zero] using h

/-- **The sign in [DSS92, III.2.2, proof of Theorem 2.2.1, p. 313].**  The source's equation
`(1 − t²)A'' − (2k + m)tA' − s(2k + s + m − 1)A = 0`, in terms of `μ = (m − 1)/2 + k`, is
`(1 − t²)A'' − (2μ + 1)tA' − s(s + 2μ)A = 0`; for `s = 1` it is not satisfied by `A = C_1^μ`
unless `μ = 0` or `2μ + 1 = 0`. -/
theorem gegenbauerPolynomial_one_not_printedEquation {μ : ℝ} (hμ : μ ≠ 0)
    (hμ' : 2 * μ + 1 ≠ 0) :
    (1 - X ^ 2) * derivative (derivative (gegenbauerPolynomial μ 1)) -
        C (2 * μ + 1) * X * derivative (gegenbauerPolynomial μ 1) -
        C ((1 : ℝ) * (1 + 2 * μ)) * gegenbauerPolynomial μ 1 ≠ 0 := by
  intro h
  have h1 := congrArg (fun p => p.coeff 1) h
  simp only [gegenbauerPolynomial_one, derivative_C_mul_X, derivative_C, mul_zero,
    coeff_sub, coeff_zero] at h1
  rw [mul_assoc, coeff_C_mul, coeff_X_mul, coeff_C_zero, ← mul_assoc, coeff_C_mul,
    coeff_C_mul_X] at h1
  simp only [↓reduceIte] at h1
  have : μ * (2 * μ + 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact hμ h0
  · exact hμ' h0

/-- **The value at `1`** [DLMF, Table 18.6.1]: `C_k^μ(1) = (2μ)_k / k!`. -/
theorem gegenbauerPolynomial_eval_one (μ : ℝ) :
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
        eval_C, eval_C, eval_X, gegenbauerPolynomial_eval_one μ (k + 1),
        gegenbauerPolynomial_eval_one μ k, h1, h2]
      have f1 : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
        push_cast [Nat.factorial_succ]; ring
      have f2 : ((k + 2).factorial : ℝ) = (k + 2) * (k + 1) * k.factorial := by
        push_cast [Nat.factorial_succ]; ring
      rw [f1, f2]
      push_cast
      have : (0 : ℝ) < k.factorial := by positivity
      field_simp
      ring

/-! ### Lowering the parameter -/

/-- The coefficients of `(1 − t²)p′ + a t p`: `p₁` at `t⁰`, `(i + 2)p_{i+2} + (a − i)p_i` at
`t^{i+1}`. -/
theorem coeff_one_sub_X_sq_mul_derivative_add (p : ℝ[X]) (a : ℝ) (i : ℕ) :
    ((1 - X ^ 2) * derivative p + C a * X * p).coeff (i + 1) =
      ((i : ℝ) + 2) * p.coeff (i + 2) + (a - i) * p.coeff i := by
  rw [sub_mul, one_mul, coeff_add, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul,
    coeff_derivative, coeff_X_pow_mul']
  rcases i with _ | i
  · simp
    ring
  · rw [ite_eq_left (by omega), show i + 1 + 1 - 2 = i by omega, coeff_derivative]
    push_cast
    ring

/-- The constant coefficient of `(1 − t²)p′ + a t p` is `p₁`. -/
theorem coeff_zero_one_sub_X_sq_mul_derivative_add (p : ℝ[X]) (a : ℝ) :
    ((1 - X ^ 2) * derivative p + C a * X * p).coeff 0 = p.coeff 1 := by
  simp [coeff_derivative]

/-- **Lowering the parameter**: `2(μ − 1)((1 − t²)C_k^μ′ + (1 − 2μ)t C_k^μ)
= −(k + 1)(k + 2μ − 1) C_{k+1}^{μ−1}`. -/
theorem gegenbauerPolynomial_sub_one_succ (μ : ℝ) (k : ℕ) :
    C (2 * (μ - 1)) * ((1 - X ^ 2) * derivative (gegenbauerPolynomial μ k) +
        C (1 - 2 * μ) * X * gegenbauerPolynomial μ k) =
      C (-(((k : ℝ) + 1) * (k + 2 * μ - 1))) * gegenbauerPolynomial (μ - 1) (k + 1) := by
  have hP : ∀ n : ℕ, (ascPochhammer ℝ (n + 1)).eval (μ - 1) =
      (μ - 1) * (ascPochhammer ℝ n).eval μ := fun n => by
    rw [eval_ascPochhammer_succ_eq_mul_eval_add_one, sub_add_cancel]
  ext n
  rw [coeff_C_mul, coeff_C_mul]
  rcases n with _ | i
  · rw [coeff_zero_one_sub_X_sq_mul_derivative_add]
    rcases Nat.even_or_odd (k + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain rfl : k = 1 + 2 * j := by omega
      rw [coeff_gegenbauerPolynomial_add_two_mul,
        show 1 + 2 * j + 1 = 0 + 2 * (j + 1) by ring, coeff_gegenbauerPolynomial_add_two_mul,
        show 0 + (j + 1) = j + 1 by ring, hP, show 1 + j = j + 1 by ring,
        ascPochhammer_succ_eval]
      simp only [Nat.factorial_succ, pow_succ, Nat.factorial_zero]
      push_cast
      have : (0 : ℝ) < j.factorial := by positivity
      field_simp
      ring
    · obtain rfl : k = 2 * j := by omega
      rw [show 2 * j + 1 = 0 + 2 * j + 1 by ring, coeff_gegenbauerPolynomial_add_two_mul_add_one]
      rcases j with _ | j
      · rw [coeff_gegenbauerPolynomial_of_lt μ (by omega)]; ring
      · rw [show 2 * (j + 1) = 1 + 2 * j + 1 by ring,
          coeff_gegenbauerPolynomial_add_two_mul_add_one]; ring
  · rw [coeff_one_sub_X_sq_mul_derivative_add]
    rcases lt_or_ge k i with h | h
    · rw [coeff_gegenbauerPolynomial_of_lt μ (by omega), coeff_gegenbauerPolynomial_of_lt μ h,
        coeff_gegenbauerPolynomial_of_lt _ (by omega)]
      ring
    obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
    rcases Nat.even_or_odd d with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show i + (j + j) = i + 2 * j by ring, coeff_gegenbauerPolynomial_add_two_mul,
        show i + 2 * j + 1 = (i + 1) + 2 * j by ring, coeff_gegenbauerPolynomial_add_two_mul,
        show i + 1 + j = (i + j) + 1 by ring, hP]
      rcases j with _ | j
      · rw [coeff_gegenbauerPolynomial_of_lt μ (by omega)]
        simp only [Nat.factorial_succ, pow_succ, Nat.factorial_zero]
        push_cast
        have : (0 : ℝ) < i.factorial := by positivity
        field_simp
        ring
      · rw [show i + 2 * (j + 1) = (i + 2) + 2 * j by ring, coeff_gegenbauerPolynomial_add_two_mul,
          show i + 2 + j = (i + (j + 1)) + 1 by ring, ascPochhammer_succ_eval]
        simp only [Nat.factorial_succ, pow_succ]
        push_cast
        have : (0 : ℝ) < i.factorial := by positivity
        have : (0 : ℝ) < j.factorial := by positivity
        field_simp
        ring
    · rw [show i + (2 * j + 1) = i + 2 * j + 1 by ring,
        coeff_gegenbauerPolynomial_add_two_mul_add_one,
        show i + 2 * j + 1 + 1 = (i + 1) + 2 * j + 1 by ring,
        coeff_gegenbauerPolynomial_add_two_mul_add_one]
      rcases j with _ | j
      · rw [coeff_gegenbauerPolynomial_of_lt μ (by omega)]; ring
      · rw [show i + 2 * (j + 1) + 1 = (i + 2) + 2 * j + 1 by ring,
          coeff_gegenbauerPolynomial_add_two_mul_add_one]; ring


open Complex in
/-- **At the imaginary point**: `f_k(w) = i^k C_k^μ(iw)` satisfies
`2(μ − 1)((1 + w²)f_k′ − (1 − 2μ)w f_k) = −(k + 1)(k + 2μ − 1) i^{k+1}C_{k+1}^{μ−1}(iw)`. -/
theorem gegenbauerPolynomial_sub_one_succ_I (μ : ℝ) (k : ℕ) :
    C ((2 * (μ - 1) : ℝ) : ℂ) * ((1 + X ^ 2) * derivative (C (I ^ k) *
        ((gegenbauerPolynomial μ k).map (algebraMap ℝ ℂ)).comp (C I * X)) -
      C ((1 - 2 * μ : ℝ) : ℂ) * X * (C (I ^ k) *
        ((gegenbauerPolynomial μ k).map (algebraMap ℝ ℂ)).comp (C I * X))) =
      C ((-(((k : ℝ) + 1) * (k + 2 * μ - 1)) : ℝ) : ℂ) * (C (I ^ (k + 1)) *
        ((gegenbauerPolynomial (μ - 1) (k + 1)).map (algebraMap ℝ ℂ)).comp (C I * X)) := by
  have h := congrArg (fun p : ℝ[X] => ((p.map (algebraMap ℝ ℂ)).comp (C I * X)).eval)
    (gegenbauerPolynomial_sub_one_succ μ k)
  refine Polynomial.funext fun z => ?_
  have hz := congrFun h z
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_pow, Polynomial.map_one, mul_comp, add_comp,
    sub_comp, C_comp, X_comp, pow_comp, one_comp, eval_mul, eval_add, eval_sub, eval_C, eval_X,
    eval_pow, eval_one, eval_comp, coe_algebraMap] at hz
  simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp, derivative_X,
    mul_one, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_pow, eval_one, eval_comp,
    derivative_map]
  rw [pow_succ I k]
  push_cast at hz ⊢
  generalize eval (I * z) (map (algebraMap ℝ ℂ) (derivative (gegenbauerPolynomial μ k))) = a at hz ⊢
  generalize eval (I * z) (map (algebraMap ℝ ℂ) (gegenbauerPolynomial μ k)) = b at hz ⊢
  generalize eval (I * z) (map (algebraMap ℝ ℂ) (gegenbauerPolynomial (μ - 1) (k + 1))) = c at hz ⊢
  generalize I ^ k = p
  linear_combination (p * I) * hz +
    (2 * (μ - 1) * p * I * a * z ^ 2 - 2 * (μ - 1) * (1 - 2 * μ) * z * p * b) * I_sq

/-! ### Deprecated coefficients -/

/-- The coefficient of `t^i` in `C_{i+2j}^μ`, now `gegenbauerCoeff μ (i + 2j) j`. -/
@[deprecated "use `gegenbauerCoeff μ (i + 2 * j) j`" (since := "2026-11-18")]
def gegenbauerPolynomialCoeff (μ : ℝ) (i j : ℕ) : ℝ :=
  (-1) ^ j * (ascPochhammer ℝ (i + j)).eval μ * 2 ^ i / ((j.factorial : ℝ) * (i.factorial : ℝ))

/-- The coefficient of `t^{n−2i}` in `C_n^μ(t)`, now `gegenbauerCoeff μ n i`. -/
@[deprecated gegenbauerCoeff (since := "2026-11-18")]
def gegenbauerTermCoeff (μ : ℝ) (n i : ℕ) : ℝ :=
  (-1) ^ i * (ascPochhammer ℝ (n - i)).eval μ /
    ((i.factorial : ℝ) * ((n - 2 * i).factorial : ℝ)) * 2 ^ (n - 2 * i)

end ClassicalAnalysis
