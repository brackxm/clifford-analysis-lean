/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gegenbauer.UniformBound

/-!
# The sup norm of `C_k^λ` for half-integer `λ`

Clifford-free.  [DBDS11, §3, p. 8], quoting Ben Saïd–Kobayashi–Ørsted (its reference [1]), Lemma
4.9: there is `B(λ)` with
`sup_{−1≤w≤1} |C_k^λ(w)|/λ ≤ B(λ) k^{2λ−1}`.  For `2λ = N ∈ ℕ`, `N ≥ 1` (the `λ = (m − 2)/2` of the
paper), `B(λ) = 2`: `|C_k^λ(w)| ≤ C_k^λ(1) = (N)_k/k! ≤ N k^{N−1}`, `k ≥ 1`, by
`(N + k)/(k + 1) ≤ (1 + 1/k)^{N−1}` (Bernoulli).

## Main results

* `ascPochhammer_div_factorial_le` — `(N)_k/k! ≤ N k^{N−1}` for `k ≥ 1`.
* `abs_gegenbauerPolynomial_div_le` — **the bound** `|C_k^λ(w)|/λ ≤ 2 k^{2λ−1}`, `2λ = N`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Nat

namespace ClassicalAnalysis

/-- `(N)_k/k! ≤ N k^{N−1}` for `N ≥ 1`, `k ≥ 1`. -/
theorem ascPochhammer_div_factorial_le {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) :
    (ascPochhammer ℝ k).eval (N : ℝ) / (k ! : ℝ) ≤ N * (k : ℝ) ^ (N - 1) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hstep : (ascPochhammer ℝ (k + 1)).eval (N : ℝ) / ((k + 1) ! : ℝ) =
        (ascPochhammer ℝ k).eval (N : ℝ) / (k ! : ℝ) * (((N : ℝ) + k) / ((k : ℝ) + 1)) := by
      rw [ascPochhammer_succ_eval, Nat.factorial_succ]
      push_cast
      field_simp
    have hbern : ((N : ℝ) + k) / ((k : ℝ) + 1) * (k : ℝ) ^ (N - 1) ≤ ((k : ℝ) + 1) ^ (N - 1) := by
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / k by
        have : 0 ≤ 1 / (k : ℝ) := by positivity
        linarith) (N - 1)
      have hkk : ((k : ℝ) + 1) ^ (N - 1) = (k : ℝ) ^ (N - 1) * (1 + 1 / k) ^ (N - 1) := by
        rw [← mul_pow]; congr 1; field_simp
      rw [hkk]
      have hNc : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub hN]; simp
      have hq : ((N : ℝ) + k) / ((k : ℝ) + 1) ≤ 1 + (N - 1 : ℕ) * (1 / k) := by
        rw [hNc, div_le_iff₀ (by positivity)]
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        field_simp
        nlinarith
      have hpow : 0 ≤ (k : ℝ) ^ (N - 1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (hq.trans hb) hpow]
    have h0 : 0 ≤ ((N : ℝ) + k) / ((k : ℝ) + 1) := by positivity
    rw [hstep]
    calc (ascPochhammer ℝ k).eval (N : ℝ) / (k ! : ℝ) * (((N : ℝ) + k) / ((k : ℝ) + 1))
        ≤ N * (k : ℝ) ^ (N - 1) * (((N : ℝ) + k) / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right ih h0
      _ = N * (((N : ℝ) + k) / ((k : ℝ) + 1) * (k : ℝ) ^ (N - 1)) := by ring
      _ ≤ N * ((k : ℝ) + 1) ^ (N - 1) := by gcongr
      _ = N * (((k + 1 : ℕ) : ℝ)) ^ (N - 1) := by push_cast; ring

/-- **[DBDS11, p. 8]** (Ben Saïd–Kobayashi–Ørsted, Lemma 4.9): for `λ = N/2`, `N ≥ 1`, and `k ≥ 1`,
`sup_{−1≤w≤1} |C_k^λ(w)|/λ ≤ B(λ) k^{2λ−1}` with `B(λ) = 2`. -/
theorem abs_gegenbauerPolynomial_div_le {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : 1 ≤ k) {w : ℝ}
    (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    |(gegenbauerPolynomial ((N : ℝ) / 2) k).eval w| / ((N : ℝ) / 2) ≤ 2 * (k : ℝ) ^ (N - 1) := by
  have hN0 : (0 : ℝ) < (N : ℝ) / 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 := abs_gegenbauerPolynomial_eval_le_eval_one hN0 k hw
  rw [gegenbauerPolynomial_eval_one, show 2 * ((N : ℝ) / 2) = N by ring] at h1
  have h2 := ascPochhammer_div_factorial_le hN hk
  rw [div_le_iff₀ hN0]
  calc |(gegenbauerPolynomial ((N : ℝ) / 2) k).eval w| ≤ N * (k : ℝ) ^ (N - 1) := h1.trans h2
    _ = 2 * (k : ℝ) ^ (N - 1) * ((N : ℝ) / 2) := by ring

end ClassicalAnalysis
