/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.NormalizedRadial.Fourier

/-!
# Tools for the upstream potentials in low dimension

[BDeBDeS14b] computes the upstream potentials of [BDeBDeS14] in `ℝ³₊` and `ℝ⁴₊` directly
(`ClassicalAnalysis/HalfSpace/PotentialDimThree.lean`, `PotentialDimFour.lean`): each `A_{j+1}` is
the `x₀`-primitive of `A_j` with boundary value `a_{j+1}`, written by Taylor's formula, and its
boundary values are taken by dominated convergence. The dimension-free tools:

* `sum_range_eq_even_add_odd`, `sum_antidiagonal_eq_sum_range_snd` — splitting finite sums;
* `sum_antidiagonal_neg_one_pow_div_factorial` — `∑_{p+q=N} (−1)^q/(p! q!) = 0` for `N ≥ 1`;
  `hasDerivAt_sum_antidiagonal` — **the derivative of a Taylor sum**
  `∑_{p+q=n+1} (t^p/p!) F_q(t)`;
* `rpow_le_rpow_neg_two_add` — `r^e ≤ r^{−2} + r^N` for `−2 ≤ e ≤ N`;
* `fderiv_apply_eq_of_hasDerivAt_line` — `DF(q)v` read off the derivative along `s ↦ q + sv`;
  `hasDerivAt_norm_add_smul`, `hasDerivAt_norm_add_smul_sq` and the derivatives of
  `x₀² + |x̲|²`, `√(x₀² + |x̲|²)`, `ln(x₀ + √(x₀² + |x̲|²))` along lines in `E × ℝ`, with their
  smoothness on `x₀ > 0`;
* dominated convergence against Schwartz functions with a bound `∑ Cᵢ|x|^{σᵢ}`, `σᵢ > −d`, is
  `integrable_mul_schwartz_of_norm_le_sum`, `tendsto_integral_of_le_sum_rpow`
  (`ClassicalAnalysis/NormalizedRadial/Fourier.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Finset
open scoped SchwartzMap InnerProductSpace Nat

namespace ClassicalAnalysis

/-! ## Finite sums and Taylor sums -/

/-- `∑_{p+q=N} (−1)^q/(p! q!) = 0` for `N ≥ 1`. -/
theorem sum_antidiagonal_neg_one_pow_div_factorial {N : ℕ} (hN : 1 ≤ N) :
    ∑ x ∈ antidiagonal N, (-1 : ℝ) ^ x.2 / (x.1 ! * x.2 !) = 0 := by
  have h := add_pow (1 : ℝ) (-1) N
  rw [show (1 : ℝ) + -1 = 0 by ring, zero_pow (by omega)] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (-1 : ℝ) ^ j / (i ! * j !))]
  have hN' : (N ! : ℝ) ≠ 0 := by positivity
  have : ∑ k ∈ range N.succ, (-1 : ℝ) ^ (N - k) / (k ! * (N - k)!) =
      (∑ m ∈ range (N + 1), (1 : ℝ) ^ m * (-1) ^ (N - m) * (N.choose m : ℝ)) / N ! := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.cast_choose ℝ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), one_pow, one_mul]
    field_simp
  rw [this, ← h, zero_div]

/-- **The derivative of a Taylor sum** `∑_{p+q=n+1} (t^p/p!) F_q(t)`. -/
theorem hasDerivAt_sum_antidiagonal (n : ℕ) {F F' : ℕ → ℝ → ℝ} {t : ℝ}
    (hF : ∀ q, HasDerivAt (F q) (F' q t) t) :
    HasDerivAt (fun t => ∑ x ∈ antidiagonal (n + 1), t ^ x.1 / x.1 ! * F x.2 t)
      (∑ x ∈ antidiagonal n, t ^ x.1 / x.1 ! * F x.2 t +
        ∑ x ∈ antidiagonal (n + 1), t ^ x.1 / x.1 ! * F' x.2 t) t := by
  have hw : ∀ p : ℕ, HasDerivAt (fun t : ℝ => t ^ (p + 1) / (p + 1)!) (t ^ p / p !) t := by
    intro p
    convert (hasDerivAt_pow (p + 1) t).div_const ((p + 1)! : ℝ) using 1
    rw [Nat.factorial_succ]; push_cast; field_simp
  have h := HasDerivAt.sum (u := antidiagonal (n + 1))
    (A := fun x t => t ^ x.1 / x.1 ! * F x.2 t)
    (A' := fun x => (if x.1 = 0 then 0 else t ^ (x.1 - 1) / (x.1 - 1)!) * F x.2 t +
      t ^ x.1 / x.1 ! * F' x.2 t) (x := t) fun x _ => by
    rcases x with ⟨_ | p, q⟩
    · simp only [ite_true, zero_mul, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_mul]
      exact hF q
    · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      exact (hw p).mul (hF q)
  have e : ∑ x ∈ antidiagonal (n + 1),
      (if x.1 = 0 then 0 else t ^ (x.1 - 1) / (x.1 - 1)!) * F x.2 t =
      ∑ x ∈ antidiagonal n, t ^ x.1 / x.1 ! * F x.2 t := by
    rw [Finset.Nat.sum_antidiagonal_succ]; simp
  convert h using 1
  · funext s; simp
  · rw [Finset.sum_add_distrib, e]

/-- `r^e ≤ r^{−2} + r^N` for `r > 0`, `−2 ≤ e ≤ N`. -/
theorem rpow_le_rpow_neg_two_add {r e N : ℝ} (hr : 0 < r) (h1 : -2 ≤ e) (h2 : e ≤ N) :
    r ^ e ≤ r ^ (-2 : ℝ) + r ^ N := by
  rcases le_total r 1 with h | h
  · exact (rpow_le_rpow_of_exponent_ge hr h h1).trans (le_add_of_nonneg_right (by positivity))
  · exact (rpow_le_rpow_of_exponent_le h h2).trans (le_add_of_nonneg_left (by positivity))

/-! ## Derivatives along lines in `E × ℝ` -/

/-- The value of `fderiv` in a direction, read off the derivative along the line. -/
theorem fderiv_apply_eq_of_hasDerivAt_line {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace ℝ F'] {F : F' → ℝ} {q v : F'} {c : ℝ} (hF : DifferentiableAt ℝ F q)
    (h : HasDerivAt (fun s : ℝ => F (q + s • v)) c 0) : fderiv ℝ F q v = c :=
  (hF.hasFDerivAt.hasLineDerivAt v).unique h

section Lines

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `d/ds |x + sv|²` at `s = 0` is `2⟨x, v⟩`. -/
theorem hasDerivAt_norm_add_smul_sq (x v : E) :
    HasDerivAt (fun s : ℝ => ‖x + s • v‖ ^ 2) (2 * ⟪x, v⟫_ℝ) 0 := by
  have h : (fun s : ℝ => ‖x + s • v‖ ^ 2) =
      fun s => ‖x‖ ^ 2 + 2 * (s * ⟪x, v⟫_ℝ) + s ^ 2 * ‖v‖ ^ 2 := by
    funext s
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [h]
  have h1 := ((((hasDerivAt_id (0 : ℝ)).mul_const ⟪x, v⟫_ℝ).const_mul 2).const_add
    (‖x‖ ^ 2)).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2))
  convert h1 using 1
  · funext s; simp only [Pi.add_apply, id]
  · simp

/-- `d/ds |x + sv| = ⟨x, v⟩/|x|` at `s = 0`, `x ≠ 0`. -/
theorem hasDerivAt_norm_add_smul {x : E} (hx : x ≠ 0) (v : E) :
    HasDerivAt (fun s : ℝ => ‖x + s • v‖) (⟪x, v⟫_ℝ / ‖x‖) 0 := by
  have h3 := (hasDerivAt_norm_add_smul_sq x v).sqrt (by simpa using hx)
  convert h3 using 1
  · funext s; rw [Real.sqrt_sq (norm_nonneg _)]
  · simp only [zero_smul, add_zero]
    rw [Real.sqrt_sq (norm_nonneg _)]
    have := norm_ne_zero_iff.2 hx
    field_simp

theorem hasDerivAt_line_snd (q w : E × ℝ) : HasDerivAt (fun s : ℝ => (q + s • w).2) w.2 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2).const_add q.2

/-- Along the line `s ↦ q + s w`, `x₀² + |x̲|²` has derivative `2(x₀w₀ + ⟨x̲, w̲⟩)` at `0`. -/
theorem hasDerivAt_line_sq_add_norm_sq (q w : E × ℝ) :
    HasDerivAt (fun s : ℝ => (q + s • w).2 ^ 2 + ‖(q + s • w).1‖ ^ 2)
      (2 * (q.2 * w.2 + ⟪q.1, w.1⟫_ℝ)) 0 := by
  have h1 := (hasDerivAt_line_snd q w).pow 2
  have h2 := hasDerivAt_norm_add_smul_sq q.1 w.1
  convert h1.add h2 using 1
  simp
  ring

/-- Along the line `s ↦ q + s w`, `R = √(x₀² + |x̲|²)` has derivative `(x₀w₀ + ⟨x̲, w̲⟩)/R`. -/
theorem hasDerivAt_line_sqrt {q : E × ℝ} (hq : 0 < q.2) (w : E × ℝ) :
    HasDerivAt (fun s : ℝ => √((q + s • w).2 ^ 2 + ‖(q + s • w).1‖ ^ 2))
      ((q.2 * w.2 + ⟪q.1, w.1⟫_ℝ) / √(q.2 ^ 2 + ‖q.1‖ ^ 2)) 0 := by
  have h := (hasDerivAt_line_sq_add_norm_sq q w).sqrt (by simp; positivity)
  convert h using 1
  simp only [zero_smul, add_zero]
  field_simp

/-- Along the line `s ↦ q + s w`, `L = ln(x₀ + R)` has derivative
`(w₀ + (x₀w₀ + ⟨x̲, w̲⟩)/R)/(x₀ + R)`. -/
theorem hasDerivAt_line_log {q : E × ℝ} (hq : 0 < q.2) (w : E × ℝ) :
    HasDerivAt
      (fun s : ℝ => Real.log ((q + s • w).2 + √((q + s • w).2 ^ 2 + ‖(q + s • w).1‖ ^ 2)))
      ((w.2 + (q.2 * w.2 + ⟪q.1, w.1⟫_ℝ) / √(q.2 ^ 2 + ‖q.1‖ ^ 2)) /
        (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2))) 0 := by
  have hR : 0 < √(q.2 ^ 2 + ‖q.1‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h := ((hasDerivAt_line_snd q w).add (hasDerivAt_line_sqrt hq w)).log (by simp; positivity)
  simpa using h

/-- `√(x₀² + |x̲|²)` is smooth on `x₀ > 0`. -/
theorem contDiffAt_sqrt_sq_add_norm_sq {n : WithTop ℕ∞} {q : E × ℝ} (hq : 0 < q.2) :
    ContDiffAt ℝ n (fun q : E × ℝ => √(q.2 ^ 2 + ‖q.1‖ ^ 2)) q :=
  ((contDiff_snd.pow 2).add ((contDiff_norm_sq ℝ).comp contDiff_fst)).contDiffAt.sqrt
    (by dsimp; positivity)

/-- `ln(x₀ + √(x₀² + |x̲|²))` is smooth on `x₀ > 0`. -/
theorem contDiffAt_log_add_sqrt {n : WithTop ℕ∞} {q : E × ℝ} (hq : 0 < q.2) :
    ContDiffAt ℝ n (fun q : E × ℝ => Real.log (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2))) q :=
  (contDiff_snd.contDiffAt.add (contDiffAt_sqrt_sq_add_norm_sq hq)).log
    (by have : 0 < √(q.2 ^ 2 + ‖q.1‖ ^ 2) := Real.sqrt_pos.2 (by positivity); positivity)

end Lines

end ClassicalAnalysis
