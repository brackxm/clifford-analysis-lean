/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The Gaussian `e^{−|x|²/2}` as a Schwartz function

On a real inner product space `V`:

* `one_add_pow_mul_exp_neg_sq_div_two_le` — `(1 + t)^N e^{−t²/2} ≤ e² N!` for `t ≥ 0`;
* `gaussianSchwartz` — **`e^{−|x|²/2} ∈ 𝓢(V, ℝ)`**, by Faà di Bruno's bound
  `‖Dⁿ(exp ∘ q)‖ ≤ n! e^{q} Dⁿ` (`norm_iteratedFDeriv_comp_le`) with `q = −|x|²/2` of temperate
  growth; `lineDerivOp_gaussianSchwartz_apply` — `∂_v e^{−|x|²/2} = −⟨x, v⟩ e^{−|x|²/2}`;
* `hasTemperateGrowth_eval_comp_real`, `hasTemperateGrowth_eval_comp` — a real polynomial in
  continuous linear coordinates has temperate growth (real or complex valued), so that it
  multiplies Schwartz functions.

Classical. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff SchwartzMap Nat
open Real LineDeriv

namespace ClassicalAnalysis

/-- `(1 + t)^N e^{−t²/2} ≤ e² N!` for `t ≥ 0`: `t²/2 ≥ (1 + t) − 2` and `u^N/N! ≤ e^u`. -/
theorem one_add_pow_mul_exp_neg_sq_div_two_le {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    (1 + t) ^ N * Real.exp (-(t ^ 2) / 2) ≤ Real.exp 2 * N ! := by
  have h1 : Real.exp (-(t ^ 2) / 2) ≤ Real.exp 2 * Real.exp (-(1 + t)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (t - 1)])
  have h2 : (1 + t) ^ N ≤ N ! * Real.exp (1 + t) := by
    have := Real.pow_div_factorial_le_exp (x := 1 + t) (by linarith) N
    rwa [div_le_iff₀ (by exact_mod_cast N.factorial_pos), mul_comm] at this
  calc (1 + t) ^ N * Real.exp (-(t ^ 2) / 2)
      ≤ (N ! * Real.exp (1 + t)) * (Real.exp 2 * Real.exp (-(1 + t))) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = Real.exp 2 * N ! := by
        rw [show (N ! : ℝ) * Real.exp (1 + t) * (Real.exp 2 * Real.exp (-(1 + t))) =
          Real.exp 2 * N ! * (Real.exp (1 + t) * Real.exp (-(1 + t))) by ring, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, mul_one]

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem contDiff_exp_neg_normSq_div_two :
    ContDiff ℝ ∞ (fun x : V => Real.exp (-(‖x‖ ^ 2) / 2)) :=
  Real.contDiff_exp.comp (((contDiff_norm_sq ℝ).neg).div_const 2)

theorem decay_exp_neg_normSq_div_two (k n : ℕ) :
    ∃ C, ∀ x : V, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : V => Real.exp (-(‖x‖ ^ 2) / 2)) x‖ ≤ C := by
  have hq : (fun x : V => -(‖x‖ ^ 2) / 2).HasTemperateGrowth := by
    convert (Function.HasTemperateGrowth.const (-(1 / 2) : ℝ)).mul (Function.hasTemperateGrowth_norm_sq V)
      using 1
    funext x; simp only [Pi.mul_apply]; ring
  obtain ⟨l, C, hC, hb⟩ := hq.norm_iteratedFDeriv_le_uniform n
  refine ⟨n ! * max C 1 ^ n * (Real.exp 2 * (k + l * n) !), fun x => ?_⟩
  set D := max C 1 * (1 + ‖x‖) ^ l
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_right _ _)
    (one_le_pow₀ (by linarith [norm_nonneg x]))
  have hcomp : ‖iteratedFDeriv ℝ n (Real.exp ∘ fun x : V => -(‖x‖ ^ 2) / 2) x‖ ≤
      n ! * Real.exp (-(‖x‖ ^ 2) / 2) * D ^ n := by
    refine norm_iteratedFDeriv_comp_le Real.contDiff_exp hq.1 (by exact_mod_cast le_top) x
      (fun i _ => ?_) (fun i hi hin => ?_)
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    · calc ‖iteratedFDeriv ℝ i (fun x : V => -(‖x‖ ^ 2) / 2) x‖ ≤ C * (1 + ‖x‖) ^ l := hb i hin x
        _ ≤ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ D ^ i := by simpa using pow_le_pow_right₀ hD1 hi
  have hx : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := by gcongr; linarith
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : V => Real.exp (-(‖x‖ ^ 2) / 2)) x‖
      ≤ (1 + ‖x‖) ^ k * (n ! * Real.exp (-(‖x‖ ^ 2) / 2) * D ^ n) :=
        mul_le_mul hx hcomp (norm_nonneg _) (by positivity)
    _ = n ! * max C 1 ^ n * ((1 + ‖x‖) ^ (k + l * n) * Real.exp (-(‖x‖ ^ 2) / 2)) := by
        rw [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ n ! * max C 1 ^ n * (Real.exp 2 * (k + l * n) !) := by
        exact mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_neg_sq_div_two_le (norm_nonneg x) _)
          (by positivity)

/-- **The Gaussian `e^{−|x|²/2}`** as a Schwartz function on `V`. -/
def gaussianSchwartz : 𝓢(V, ℝ) where
  toFun x := Real.exp (-(‖x‖ ^ 2) / 2)
  smooth' := contDiff_exp_neg_normSq_div_two V
  decay' := decay_exp_neg_normSq_div_two V

@[simp]
theorem gaussianSchwartz_apply (x : V) : gaussianSchwartz V x = Real.exp (-(‖x‖ ^ 2) / 2) := rfl

/-- `∂_v e^{−|x|²/2} = −⟨x, v⟩ e^{−|x|²/2}`. -/
theorem lineDerivOp_gaussianSchwartz_apply (v x : V) :
    ∂_{v} (gaussianSchwartz V) x = -(inner ℝ x v * gaussianSchwartz V x) := by
  have h : HasFDerivAt (fun y : V => -(‖y‖ ^ 2) / 2) (-(innerSL ℝ x)) x := by
    have := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1 / 2) : ℝ)
    convert this using 1
    · funext y; ring
    · ext w; simp [two_smul]; ring
  have he := h.exp
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (fun y : V => Real.exp (-(‖y‖ ^ 2) / 2)) x v = _
  rw [he.fderiv]
  simp [mul_comm]

/-- **A real polynomial in continuous linear coordinates `ℓᵢ` has temperate growth**. -/
theorem hasTemperateGrowth_eval_comp_real {ι : Type*} (ℓ : ι → V →L[ℝ] ℝ)
    (p : MvPolynomial ι ℝ) :
    (fun x : V => MvPolynomial.eval (fun i => ℓ i x) p).HasTemperateGrowth := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Function.HasTemperateGrowth.const]
  | add p q hp hq =>
    convert hp.add hq using 1
    funext x; simp
  | mul_X p i hp =>
    convert hp.mul (ℓ i).hasTemperateGrowth using 1
    funext x; simp

/-- **A real polynomial in continuous linear coordinates `ℓᵢ` has temperate growth**, as a
complex-valued function. -/
theorem hasTemperateGrowth_eval_comp {ι : Type*} (ℓ : ι → V →L[ℝ] ℝ) (p : MvPolynomial ι ℝ) :
    (fun x : V => ((MvPolynomial.eval (fun i => ℓ i x) p : ℝ) : ℂ)).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp (hasTemperateGrowth_eval_comp_real V ℓ p)

end ClassicalAnalysis
