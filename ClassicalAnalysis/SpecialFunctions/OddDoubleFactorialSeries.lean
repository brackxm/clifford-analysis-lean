/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.ElementaryAnalysis
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The series `∑ₙ m(m + 2)⋯(m + 2n − 2) x^{2n}/(2n)!` for odd `m`

[PS09, p. 9]: for odd `m = 2M + 1`,

`∑ₙ cₙ(n) x^{2n}/(2n)! = exp(x²/2) (1 + ∑_{n=1}^{M} ∏_{ν=1}^n (m − (2ν − 1)) x^{2n}/(2n)!)`,

`cₙ(n) = ∏_{l=1}^n (m + 2(n − l))` (`hasSum_oddDoubleFactorialSeries`).

## The argument

In `ℝ⟦X⟧` both sides solve `F'' = XF' + mF`: the left side by `c_{n+1}(n+1) = (m + 2n) cₙ(n)`, the
right side `E P`, `E' = XE`, because the polynomial `P` solves `P'' + XP' = 2M P`. A power series
solving the equation is fixed by its first two coefficients, and those agree. The real series of
`E P` is the Cauchy product of those of `E` and `P`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset PowerSeries Filter

namespace ClassicalAnalysis

/-- `m(m + 2)⋯(m + 2n − 2)`. -/
def oddRisingCoeff (m : ℝ) (n : ℕ) : ℝ := ∏ j ∈ range n, (m + 2 * j)

/-- `(m − 1)(m − 3)⋯(m − 2n + 1)`. -/
def oddFallingCoeff (m : ℝ) (n : ℕ) : ℝ := ∏ j ∈ range n, (m - (2 * j + 1))

private theorem prod_Icc_one (F : ℕ → ℝ) (n : ℕ) :
    ∏ l ∈ Icc 1 n, F l = ∏ j ∈ range n, F (j + 1) := by
  rw [Finset.range_eq_Ico, Finset.prod_Ico_add' F 0 n 1]
  rfl

/-- [PS09]'s `cₙ(n) = ∏_{l=1}^n (m + 2(n − l))` is `m(m + 2)⋯(m + 2n − 2)`. -/
theorem prod_Icc_eq_oddRisingCoeff (m : ℝ) (n : ℕ) :
    ∏ l ∈ Icc 1 n, (m + 2 * ((n - l : ℕ) : ℝ)) = oddRisingCoeff m n := by
  rw [oddRisingCoeff, ← Finset.prod_range_reflect, prod_Icc_one]
  refine Finset.prod_congr rfl fun j hj => ?_
  have := Finset.mem_range.1 hj
  congr 2
  rw [show n - (j + 1) = n - 1 - j by omega]

/-- [PS09]'s `∏_{ν=1}^n (m − (2ν − 1))` is `(m − 1)(m − 3)⋯(m − 2n + 1)`. -/
theorem prod_Icc_eq_oddFallingCoeff (m : ℝ) (n : ℕ) :
    ∏ ν ∈ Icc 1 n, (m - (2 * (ν : ℝ) - 1)) = oddFallingCoeff m n := by
  rw [oddFallingCoeff, prod_Icc_one]
  refine Finset.prod_congr rfl fun j _ => ?_
  push_cast
  ring

theorem oddFallingCoeff_eq_zero {M n : ℕ} (h : M < n) : oddFallingCoeff (2 * M + 1) n = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 h) (by ring)

/-! ## Power series -/

/-- The coefficients of `exp(X²/2)`. -/
private def eCoeff (k : ℕ) : ℝ := if Even k then 1 / (2 ^ (k / 2) * (k / 2).factorial) else 0

/-- The coefficients of `1 + ∑_{n ≤ M} qₙ X^{2n}/(2n)!`. -/
private def pCoeff (m : ℝ) (k : ℕ) : ℝ := if Even k then oddFallingCoeff m (k / 2) / k.factorial else 0

/-- The coefficients of `∑ cₙ X^{2n}/(2n)!`. -/
private def gCoeff (m : ℝ) (k : ℕ) : ℝ := if Even k then oddRisingCoeff m (k / 2) / k.factorial else 0

private theorem even_iff_add_two (k : ℕ) : Even (k + 2) ↔ Even k := by
  simp [Nat.even_add]

private theorem eCoeff_rec (k : ℕ) : ((k : ℝ) + 2) * eCoeff (k + 2) = eCoeff k := by
  unfold eCoeff
  rw [if_congr (even_iff_add_two k) rfl rfl]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [show (j + j + 2) / 2 = j + 1 by omega, show (j + j) / 2 = j by omega, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · ring

private theorem derivative_E : d⁄dX (PowerSeries.mk eCoeff) = X * PowerSeries.mk eCoeff := by
  ext k
  rw [coeff_derivative, PowerSeries.coeff_mk]
  rcases k with _ | k
  · simp [eCoeff]
  · rw [coeff_succ_X_mul, PowerSeries.coeff_mk]
    have := eCoeff_rec k
    push_cast
    linear_combination this

private theorem pCoeff_rec (M k : ℕ) :
    ((k : ℝ) + 2) * ((k : ℝ) + 1) * pCoeff (2 * M + 1) (k + 2) + k * pCoeff (2 * M + 1) k =
      2 * M * pCoeff (2 * M + 1) k := by
  unfold pCoeff
  rw [if_congr (even_iff_add_two k) rfl rfl]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [show (j + j + 2) / 2 = j + 1 by omega, show (j + j) / 2 = j by omega, oddFallingCoeff,
      oddFallingCoeff, Finset.prod_range_succ, show j + j + 2 = (j + j + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · ring

private theorem derivative_P (M : ℕ) :
    d⁄dX (d⁄dX (PowerSeries.mk (pCoeff (2 * M + 1)))) =
      C (2 * M : ℝ) * PowerSeries.mk (pCoeff (2 * M + 1)) - X * d⁄dX (PowerSeries.mk (pCoeff (2 * M + 1))) := by
  ext k
  rw [coeff_derivative, coeff_derivative, PowerSeries.coeff_mk, map_sub, coeff_C_mul, PowerSeries.coeff_mk]
  have h := pCoeff_rec M k
  rcases k with _ | k
  · simp only [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul, sub_zero]
    push_cast at h ⊢
    linear_combination h
  · rw [coeff_succ_X_mul, coeff_derivative, PowerSeries.coeff_mk]
    push_cast at h ⊢
    linear_combination h

private theorem ode_EP (M : ℕ) :
    d⁄dX (d⁄dX (PowerSeries.mk eCoeff * PowerSeries.mk (pCoeff (2 * M + 1)))) =
      X * d⁄dX (PowerSeries.mk eCoeff * PowerSeries.mk (pCoeff (2 * M + 1))) +
        C (2 * (M : ℝ) + 1) * (PowerSeries.mk eCoeff * PowerSeries.mk (pCoeff (2 * M + 1))) := by
  have hP := derivative_P M
  set E := PowerSeries.mk eCoeff
  set P := PowerSeries.mk (pCoeff (2 * M + 1))
  have hE : d⁄dX E = X * E := derivative_E
  have hC : C (1 : ℝ) = 1 := map_one _
  have h1 : d⁄dX (E * P) = X * E * P + E * d⁄dX P := by
    rw [Derivation.leibniz, hE, smul_eq_mul, smul_eq_mul]; ring
  rw [h1]
  simp only [map_add, Derivation.leibniz, smul_eq_mul, hE, derivative_X, mul_one]
  rw [hP]
  linear_combination (-(E * P)) * hC

/-- A power series with `F'' = XF' + mF` is fixed by its first two coefficients. -/
private theorem eq_of_ode (m : ℝ) {F G : ℝ⟦X⟧}
    (hF : d⁄dX (d⁄dX F) = X * d⁄dX F + C m * F)
    (hG : d⁄dX (d⁄dX G) = X * d⁄dX G + C m * G)
    (h0 : coeff 0 F = coeff 0 G) (h1 : coeff 1 F = coeff 1 G) : F = G := by
  have hrec : ∀ {H : ℝ⟦X⟧}, d⁄dX (d⁄dX H) = X * d⁄dX H + C m * H → ∀ k : ℕ,
      ((k : ℝ) + 2) * ((k : ℝ) + 1) * coeff (k + 2) H = ((k : ℝ) + m) * coeff k H := by
    intro H hH k
    have e := congrArg (coeff k) hH
    rw [coeff_derivative, coeff_derivative, map_add, coeff_C_mul] at e
    rcases k with _ | k
    · simp only [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul, zero_add] at e ⊢
      push_cast at e ⊢
      linear_combination e
    · rw [coeff_succ_X_mul, coeff_derivative] at e
      push_cast at e ⊢
      linear_combination e
  ext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | k + 2 =>
      have eF := hrec hF k
      have eG := hrec hG k
      rw [ih k (by omega)] at eF
      have hne : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≠ 0 := by positivity
      exact mul_left_cancel₀ hne (eF.trans eG.symm)

private theorem ode_G (m : ℝ) :
    d⁄dX (d⁄dX (PowerSeries.mk (gCoeff m))) = X * d⁄dX (PowerSeries.mk (gCoeff m)) + C m * PowerSeries.mk (gCoeff m) := by
  ext k
  rw [coeff_derivative, coeff_derivative, PowerSeries.coeff_mk, map_add, coeff_C_mul, PowerSeries.coeff_mk]
  have hrec : ((k : ℝ) + 2) * ((k : ℝ) + 1) * gCoeff m (k + 2) = ((k : ℝ) + m) * gCoeff m k := by
    unfold gCoeff
    rw [if_congr (even_iff_add_two k) rfl rfl]
    split_ifs with h
    · obtain ⟨j, rfl⟩ := h
      rw [show (j + j + 2) / 2 = j + 1 by omega, show (j + j) / 2 = j by omega, oddRisingCoeff,
        oddRisingCoeff, Finset.prod_range_succ, show j + j + 2 = (j + j + 1) + 1 by omega, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast
      field_simp
      ring
    · ring
  rcases k with _ | k
  · simp only [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul, zero_add]
    push_cast at hrec ⊢
    linear_combination hrec
  · rw [coeff_succ_X_mul, coeff_derivative, PowerSeries.coeff_mk]
    push_cast at hrec ⊢
    linear_combination hrec

private theorem EP_eq_G (M : ℕ) :
    PowerSeries.mk eCoeff * PowerSeries.mk (pCoeff (2 * M + 1)) =
      PowerSeries.mk (gCoeff (2 * M + 1)) := by
  refine eq_of_ode _ (ode_EP M) (ode_G _) ?_ ?_
  · simp [coeff_mul, eCoeff, pCoeff, gCoeff, oddFallingCoeff, oddRisingCoeff]
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, eCoeff, pCoeff, gCoeff]

/-! ## The real series -/

private theorem hasSum_eCoeff (t : ℝ) : HasSum (fun k => eCoeff k * t ^ k) (Real.exp (t ^ 2 / 2)) := by
  have h := hasSum_pow_div_factorial_exp (t ^ 2 / 2)
  rw [← (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0) : Function.Injective (2 * ·)).hasSum_iff]
  · refine h.congr_fun fun j => ?_
    simp only [Function.comp, eCoeff, even_two_mul, ite_true,
      show 2 * j / 2 = j by omega]
    rw [pow_mul, div_pow]
    field_simp
  · intro k hk
    have : ¬Even k := fun ⟨j, hj⟩ => hk ⟨j, by simp; omega⟩
    simp [eCoeff, this]

private theorem pCoeff_eq_zero {M k : ℕ} (hk : 2 * M + 1 ≤ k) : pCoeff (2 * M + 1) k = 0 := by
  unfold pCoeff
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [show (j + j) / 2 = j by omega, oddFallingCoeff_eq_zero (by omega)]
    simp
  · rfl

private theorem sum_range_odd_zero (f : ℕ → ℝ) (hf : ∀ n, f (2 * n + 1) = 0) (N : ℕ) :
    ∑ k ∈ range (2 * N + 1), f k = ∑ n ∈ range (N + 1), f (2 * n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, hf, Finset.sum_range_succ _ (N + 1)]
    ring_nf

private theorem sum_pCoeff (M : ℕ) (t : ℝ) :
    ∑ k ∈ range (2 * M + 1), pCoeff (2 * M + 1) k * t ^ k =
      1 + ∑ n ∈ Icc 1 M, oddFallingCoeff (2 * M + 1) n * t ^ (2 * n) / (2 * n).factorial := by
  rw [sum_range_odd_zero _ (fun n => by simp [pCoeff, Nat.not_even_bit1]) M, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [pCoeff, even_two_mul, ite_true, show ∀ n : ℕ, 2 * n / 2 = n from fun n => by omega]
  congr 1
  · simp [oddFallingCoeff]
  · refine Finset.sum_congr rfl fun n _ => ?_
    ring

/-- **[PS09, p. 9]**: for odd `m = 2M + 1`,
`∑ₙ cₙ(n) x^{2n}/(2n)! = exp(x²/2) (1 + ∑_{n=1}^M ∏_{ν=1}^n (m − (2ν − 1)) x^{2n}/(2n)!)`. -/
theorem hasSum_oddDoubleFactorialSeries (M : ℕ) (x : ℝ) :
    HasSum (fun n => x ^ (2 * n) / (2 * n).factorial * oddRisingCoeff (2 * M + 1) n)
      (Real.exp (x ^ 2 / 2) *
        (1 + ∑ n ∈ Icc 1 M, oddFallingCoeff (2 * M + 1) n * x ^ (2 * n) / (2 * n).factorial)) := by
  have he0 : ∀ k, 0 ≤ eCoeff k := fun k => by unfold eCoeff; split_ifs <;> positivity
  have hf : Summable fun k => ‖eCoeff k * x ^ k‖ := by
    refine (hasSum_eCoeff |x|).summable.congr fun k => ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (he0 k)]
  have hg : Summable fun k => ‖pCoeff (2 * M + 1) k * x ^ k‖ :=
    summable_of_ne_finset_zero (s := range (2 * M + 1)) fun k hk => by
      rw [pCoeff_eq_zero (by simpa using hk), zero_mul, norm_zero]
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  have hsum := (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm
  rw [(hasSum_eCoeff x).tsum_eq, tsum_eq_sum (s := range (2 * M + 1)) (fun k hk => by
    rw [pCoeff_eq_zero (by simpa using hk), zero_mul]), sum_pCoeff] at hprod
  have hG : HasSum (fun k => gCoeff (2 * M + 1) k * x ^ k)
      (Real.exp (x ^ 2 / 2) *
        (1 + ∑ n ∈ Icc 1 M, oddFallingCoeff (2 * M + 1) n * x ^ (2 * n) / (2 * n).factorial)) := by
    rw [hprod]
    refine hsum.hasSum.congr_fun fun k => ?_
    rw [show gCoeff (2 * M + 1) k = coeff k (PowerSeries.mk (gCoeff (2 * M + 1))) from
      (PowerSeries.coeff_mk _ _).symm, ← EP_eq_G, coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← (Finset.mem_antidiagonal.1 hij), pow_add]
    ring
  rw [← (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0) : Function.Injective (2 * ·)).hasSum_iff] at hG
  · refine hG.congr_fun fun n => ?_
    simp only [Function.comp, gCoeff, even_two_mul, ite_true, show 2 * n / 2 = n by omega]
    ring
  · intro k hk
    have : ¬Even k := fun ⟨j, hj⟩ => hk ⟨j, by simp; omega⟩
    simp [gCoeff, this]

end ClassicalAnalysis
