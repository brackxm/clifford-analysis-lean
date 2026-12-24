/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Entire power series are differentiated termwise

For `H(z) = ∑ₙ cₙ zⁿ` converging on all of `ℂ`:

* `summable_norm_mul_pow_mul_pow` — `∑ₙ |cₙ| nʲ ρⁿ < ∞` for every `ρ ≥ 0` and `j`;
* `differentiable_of_forall_hasSum_pow` — `H` is entire;
* `hasSum_iteratedDeriv_of_forall_hasSum_pow` — `H⁽ʲ⁾(z) = ∑ₙ cₙ (zⁿ)⁽ʲ⁾`.

The derivatives are differentiated termwise on balls (`Complex.hasSum_deriv_of_summable_norm`),
the bound being the first item.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace ClassicalAnalysis

variable {c : ℕ → ℂ} {H : ℂ → ℂ}

/-- **The coefficients of an entire series decay faster than every geometric sequence**:
`∑ₙ |cₙ| nʲ ρⁿ < ∞`. -/
theorem summable_norm_mul_pow_mul_pow (hH : ∀ z, HasSum (fun n => c n * z ^ n) (H z)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (j : ℕ) : Summable fun n => ‖c n‖ * (n : ℝ) ^ j * ρ ^ n := by
  set s : ℝ := 2 * ρ + 2 with hs
  have hs0 : 0 < s := by positivity
  have ht := ((hH (s : ℂ)).summable.tendsto_atTop_zero).norm
  rw [norm_zero] at ht
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  have hB' : ∀ n, ‖c n‖ * s ^ n ≤ B := fun n => by
    have := hB ⟨n, rfl⟩
    simpa [norm_mul, norm_pow, Complex.norm_real, abs_of_pos hs0] using this
  have hq : ‖(ρ / s : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_one hs0]; linarith
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_pow_mul_geometric_of_norm_lt_one j hq).mul_left B)
  have hsn : 0 < s ^ n := pow_pos hs0 n
  calc ‖c n‖ * (n : ℝ) ^ j * ρ ^ n = (‖c n‖ * s ^ n) * ((n : ℝ) ^ j * (ρ / s) ^ n) := by
        rw [div_pow]; field_simp
    _ ≤ B * ((n : ℝ) ^ j * (ρ / s) ^ n) :=
        mul_le_mul_of_nonneg_right (hB' n) (by positivity)

private theorem iteratedDeriv_pow_fun (j n : ℕ) :
    iteratedDeriv j (fun w : ℂ => w ^ n) = fun w => (n.descFactorial j : ℂ) * w ^ (n - j) := by
  funext w; exact iteratedDeriv_pow n j

private theorem norm_iteratedDeriv_pow_le {R : ℝ} (hR : 1 ≤ R) (j n : ℕ) {w : ℂ} (hw : ‖w‖ < R) :
    ‖iteratedDeriv j (fun w : ℂ => w ^ n) w‖ ≤ (n : ℝ) ^ j * R ^ n := by
  rw [iteratedDeriv_pow_fun, norm_mul, norm_pow, Complex.norm_natCast]
  refine mul_le_mul (by exact_mod_cast Nat.descFactorial_le_pow n j) ?_ (by positivity) (by positivity)
  calc ‖w‖ ^ (n - j) ≤ R ^ (n - j) := pow_le_pow_left₀ (norm_nonneg _) hw.le _
    _ ≤ R ^ n := pow_le_pow_right₀ hR (Nat.sub_le n j)

private theorem summable_bound (hH : ∀ z, HasSum (fun n => c n * z ^ n) (H z)) {R : ℝ}
    (hR : 1 ≤ R) (j : ℕ) {w : ℂ} (hw : ‖w‖ < R) :
    ‖∑' n, c n * iteratedDeriv j (fun w : ℂ => w ^ n) w - 0‖ ≤
      ∑' n, ‖c n‖ * (n : ℝ) ^ j * R ^ n := by
  rw [sub_zero]
  have hs := summable_norm_mul_pow_mul_pow hH (by linarith : (0 : ℝ) ≤ R) j
  refine (norm_tsum_le_tsum_norm ?_).trans (Summable.tsum_le_tsum (fun n => ?_) ?_ hs)
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hs
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_iteratedDeriv_pow_le hR j n hw) (norm_nonneg _)
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_iteratedDeriv_pow_le hR j n hw) (norm_nonneg _)
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hs
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_iteratedDeriv_pow_le hR j n hw) (norm_nonneg _)

/-- **Termwise derivatives**: `∑ₙ cₙ (zⁿ)⁽ʲ⁾` converges, on every ball, uniformly enough to be
differentiated: its derivative is `∑ₙ cₙ (zⁿ)⁽ʲ⁺¹⁾`. -/
private theorem hasSum_deriv_step (hH : ∀ z, HasSum (fun n => c n * z ^ n) (H z)) (j : ℕ)
    (z : ℂ) :
    HasSum (fun n => c n * iteratedDeriv (j + 1) (fun w : ℂ => w ^ n) z)
      (deriv (fun w => ∑' n, c n * iteratedDeriv j (fun w : ℂ => w ^ n) w) z) := by
  set R := ‖z‖ + 1
  have hR : 1 ≤ R := by have := norm_nonneg z; simp only [R]; linarith
  have hs := summable_norm_mul_pow_mul_pow hH (by linarith : (0 : ℝ) ≤ R) j
  have hd : ∀ n, Differentiable ℂ fun w => c n * iteratedDeriv j (fun w : ℂ => w ^ n) w := fun n => by
    rw [iteratedDeriv_pow_fun]; fun_prop
  have h := Complex.hasSum_deriv_of_summable_norm (U := Metric.ball (0 : ℂ) R) hs
    (fun n => (hd n).differentiableOn) Metric.isOpen_ball (fun n w hw => by
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (norm_iteratedDeriv_pow_le hR j n (by simpa using hw)) (norm_nonneg _))
    (show z ∈ Metric.ball (0 : ℂ) R by simp [R])
  refine h.congr_fun fun n => ?_
  have hdn : DifferentiableAt ℂ (iteratedDeriv j (fun w : ℂ => w ^ n)) z := by
    rw [iteratedDeriv_pow_fun]; fun_prop
  rw [deriv_const_mul _ hdn, iteratedDeriv_succ]

/-- **[termwise differentiation]** `H⁽ʲ⁾(z) = ∑ₙ cₙ (zⁿ)⁽ʲ⁾` for an entire series. -/
theorem hasSum_iteratedDeriv_of_forall_hasSum_pow (hH : ∀ z, HasSum (fun n => c n * z ^ n) (H z))
    (j : ℕ) (z : ℂ) :
    HasSum (fun n => c n * iteratedDeriv j (fun w : ℂ => w ^ n) z) (iteratedDeriv j H z) := by
  induction j generalizing z with
  | zero => simpa using hH z
  | succ j ih =>
    have he : iteratedDeriv j H = fun w => ∑' n, c n * iteratedDeriv j (fun w : ℂ => w ^ n) w :=
      funext fun w => (ih w).tsum_eq.symm
    rw [iteratedDeriv_succ, he]
    exact hasSum_deriv_step hH j z

/-- An entire series is entire. -/
theorem differentiable_of_forall_hasSum_pow (hH : ∀ z, HasSum (fun n => c n * z ^ n) (H z)) :
    Differentiable ℂ H := by
  intro z
  set R := ‖z‖ + 1
  have hR : 1 ≤ R := by have := norm_nonneg z; simp only [R]; linarith
  have hs := summable_norm_mul_pow_mul_pow hH (by linarith : (0 : ℝ) ≤ R) 0
  have hH' : H = fun w => ∑' n, c n * w ^ n := funext fun w => (hH w).tsum_eq.symm
  have h := Complex.differentiableOn_tsum_of_summable_norm (U := Metric.ball (0 : ℂ) R) hs
    (fun n => (by fun_prop : Differentiable ℂ fun w : ℂ => c n * w ^ n).differentiableOn)
    Metric.isOpen_ball (fun n w hw => by
      have hw' : ‖w‖ < R := by simpa using hw
      rw [norm_mul, norm_pow, pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw'.le n) (norm_nonneg _))
  rw [hH']
  exact h.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))

end ClassicalAnalysis
