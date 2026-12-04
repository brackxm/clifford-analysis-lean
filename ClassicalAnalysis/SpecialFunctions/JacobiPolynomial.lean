/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.SpecialFunctions.LaguerreOrthogonality

/-!
# The Jacobi polynomials, by the explicit sum

Clifford-free.

* `jacobiP n a b` — **the Jacobi polynomial** by the classical explicit sum
  `P_n^{(a,b)}(t) = ∑_{i+j=n} C(n + a, i) C(n + b, j) ((t + 1)/2)^i ((t − 1)/2)^j`, for every real
  `a`, `b`, with mathlib's binomial coefficient `Ring.choose` of real upper argument.
* The recursion of the coefficients, `C(x, r + 1) = C(x, r)(x − r)/(r + 1)` (`ringChoose_succ_real`),
  `(r + 1) C(x, r + 1) = (x − r) C(x, r)` (`succ_mul_ringChoose_succ`),
  `C(x, r) r! = x(x − 1)⋯(x − r + 1)` (`ringChoose_mul_factorial`), and `C(x, r) > 0` for
  `x > r − 1` (`ringChoose_pos`).

`CliffordAnalysis/Polynomial/SeparatelyMonogenicJacobi.lean` (released in 0.3.0) has its own
`CliffordAnalysis.jacobiPolynomial`, by the same sum with a recursively defined binomial
coefficient; `CliffordAnalysis.jacobiPolynomial_eq_jacobiP` identifies the two.  Rodrigues'
formula, the orthogonality, the completeness, the recurrence, the symmetry and the special cases of
[BDeSS06d, §3] (preprint, p. 14) are `JacobiPolynomialLine.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace ClassicalAnalysis

/-! ### The binomial coefficients of real upper argument -/

/-- `C(x, r) r! = x (x − 1) ⋯ (x − r + 1)`. -/
theorem ringChoose_mul_factorial (x : ℝ) (r : ℕ) :
    Ring.choose x r * r.factorial = (descPochhammer ℝ r).eval x := by
  rw [ringChoose_eq_prod, descPochhammer_eval_eq_prod_range]
  field_simp

/-- `C(x, r + 1) = C(x, r) (x − r)/(r + 1)`. -/
theorem ringChoose_succ_real (x : ℝ) (r : ℕ) :
    Ring.choose x (r + 1) = Ring.choose x r * (x - r) / (r + 1) := by
  rw [ringChoose_eq_prod, ringChoose_eq_prod, prod_range_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-- `(r + 1) C(x, r + 1) = (x − r) C(x, r)`. -/
theorem succ_mul_ringChoose_succ (x : ℝ) (r : ℕ) :
    ((r : ℝ) + 1) * Ring.choose x (r + 1) = (x - r) * Ring.choose x r := by
  rw [ringChoose_succ_real]
  field_simp

/-- `C(x, r) > 0` for `x > r − 1`. -/
theorem ringChoose_pos {x : ℝ} : ∀ {r : ℕ}, (r : ℝ) - 1 < x → 0 < Ring.choose x r
  | 0, _ => by simp
  | r + 1, h => by
      push_cast at h
      rw [ringChoose_succ_real]
      exact div_pos (mul_pos (ringChoose_pos (by linarith)) (by linarith)) (by positivity)

/-! ### The Jacobi polynomials -/

/-- **The Jacobi polynomial** `P_n^{(a,b)}(t) = ∑_{i+j=n} C(n + a, i) C(n + b, j)
((t + 1)/2)^i ((t − 1)/2)^j`, the classical explicit sum, for every real `a`, `b`. -/
def jacobiP (n : ℕ) (a b : ℝ) : ℝ[X] :=
  ∑ q ∈ antidiagonal n, C (Ring.choose (n + a) q.1 * Ring.choose (n + b) q.2) *
    (C (1 / 2) * (X + 1)) ^ q.1 * (C (1 / 2) * (X - 1)) ^ q.2

/-- The values of `P_n^{(a,b)}`. -/
theorem jacobiP_eval (n : ℕ) (a b t : ℝ) :
    (jacobiP n a b).eval t = ∑ q ∈ antidiagonal n,
      Ring.choose (n + a) q.1 * Ring.choose (n + b) q.2 * ((t + 1) / 2) ^ q.1 *
        ((t - 1) / 2) ^ q.2 := by
  simp only [jacobiP, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_add, eval_sub, eval_X,
    eval_one]
  refine sum_congr rfl fun q _ => ?_
  ring

end ClassicalAnalysis
