/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.InverseCoordinateClosedForm

/-!
# `D_r(n)` and `D^r(n)` on `exp(x₀² − r²)`, `cos(2x₀r)` and `sin(2x₀r)`

[DBPS14, pp. 7–8]: the computations behind the Fueter transform of `exp(z²)`,
`Re exp(z²) = exp(x₀² − r²) cos(2x₀r)`, `Im exp(z²) = exp(x₀² − r²) sin(2x₀r)`. They are the
analogues for `exp(z²)` of [PS09]'s (7)–(10) for `exp(z²/2)` (`InverseCoordinateExamples.lean`),
with the closed forms of the coefficients (`InverseCoordinateClosedForm.lean`):

* `invCoordDeriv_iterate_gaussianSq` — `D_r(n){exp(x₀² − r²)} = (−2)ⁿ exp(x₀² − r²)`;
* `invCoordDeriv_iterate_cos_two_mul` — `D_r(n){cos(2x₀r)} = ∑_{j=1}^n (−1)^{n+j}
  (2n − j − 1)!/(2^{n−2j} (n − j)! (j − 1)!) x₀ʲ/r^{2n−j} cos(2x₀r + jπ/2)`;
* `derivInvCoord_iterate_sin_two_mul` — `D^r(n){sin(2x₀r)} = ∑_{j=0}^n (−1)^{n+j}
  (2n − j)!/(2^{n−2j} (n − j)! j!) x₀ʲ/r^{2n−j} sin(2x₀r + jπ/2)`;
* `invCoordDeriv_iterate_gaussianSq_mul_cos`, `derivInvCoord_iterate_gaussianSq_mul_sin` — the
  Leibniz rules (9)–(10) with the first: `D_r(n){exp(x₀² − r²) cos(2x₀r)} = exp(x₀² − r²)
  ∑_j C(n, j) (−2)^{n−j} D_r(j){cos(2x₀r)}`, and the same for `D^r` and `sin`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset
open scoped ContDiff Nat Real

namespace ClassicalAnalysis

variable {t : Fin 2 → ℝ}

/-- **[DBPS14, p. 7]**: `D_r(n){exp(x₀² − r²)} = (−2)ⁿ exp(x₀² − r²)`, `r ≠ 0`. -/
theorem invCoordDeriv_iterate_gaussianSq (n : ℕ) :
    EqOn ((invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => Real.exp (s 0 ^ 2 - s 1 ^ 2)))
      (fun s => (-2) ^ n * Real.exp (s 0 ^ 2 - s 1 ^ 2)) {s | s 1 ≠ 0} := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    rw [Function.iterate_succ_apply', invCoordDeriv,
      coordDeriv_congr isOpen_coord_one_ne_zero 1 ih hs]
    have hd : DifferentiableAt ℝ
        (fun s : Fin 2 → ℝ => (-2) ^ n * Real.exp (s 0 ^ 2 - s 1 ^ 2)) s := by fun_prop
    have hl : HasDerivAt (fun τ => (-2) ^ n * Real.exp (s 0 ^ 2 - τ ^ 2))
        ((-2) ^ n * (Real.exp (s 0 ^ 2 - s 1 ^ 2) * (-(2 * s 1)))) (s 1) := by
      have := (((hasDerivAt_id (s 1)).pow 2).const_sub (s 0 ^ 2)).exp.const_mul ((-2 : ℝ) ^ n)
      convert this using 1
      simp only [Pi.pow_apply, id_eq]; norm_num
    rw [coordDeriv_one_of_line hd _ (fun τ => by simp) hl]
    field_simp [show s 1 ≠ 0 from hs]
    ring

/-- `∂ᵣᵛ ((2x₀)ᵃ cos(2x₀r + c)) = (2x₀)^{a+ν} cos(2x₀r + c + νπ/2)`. -/
private theorem coordDeriv_one_iterate_pow_mul_cos_two_mul (a : ℕ) (c : ℝ) (ν : ℕ) :
    (coordDeriv 1)^[ν] (fun t : Fin 2 → ℝ => (2 * t 0) ^ a * Real.cos (2 * t 0 * t 1 + c)) =
      fun t => (2 * t 0) ^ (a + ν) * Real.cos (2 * t 0 * t 1 + (c + ν * (π / 2))) := by
  induction ν generalizing a c with
  | zero => simp
  | succ ν ih =>
    rw [Function.iterate_succ_apply]
    have h1 : coordDeriv 1 (fun t : Fin 2 → ℝ => (2 * t 0) ^ a * Real.cos (2 * t 0 * t 1 + c)) =
        fun t => (2 * t 0) ^ (a + 1) * Real.cos (2 * t 0 * t 1 + (c + π / 2)) := by
      funext t
      refine coordDeriv_one_of_line (by fun_prop)
        (fun τ => (2 * t 0) ^ a * Real.cos (2 * t 0 * τ + c)) (fun τ => by simp) ?_
      have := (((hasDerivAt_id (t 1)).const_mul (2 * t 0)).add_const c).cos.const_mul
        ((2 * t 0) ^ a)
      convert this using 1
      · funext τ; simp
      · rw [← add_assoc, Real.cos_add_pi_div_two]
        simp only [id]
        ring
    rw [h1, ih]
    funext t
    congr 2
    · ring
    · push_cast; ring

/-- `∂ᵣᵛ ((2x₀)ᵃ sin(2x₀r + c)) = (2x₀)^{a+ν} sin(2x₀r + c + νπ/2)`. -/
private theorem coordDeriv_one_iterate_pow_mul_sin_two_mul (a : ℕ) (c : ℝ) (ν : ℕ) :
    (coordDeriv 1)^[ν] (fun t : Fin 2 → ℝ => (2 * t 0) ^ a * Real.sin (2 * t 0 * t 1 + c)) =
      fun t => (2 * t 0) ^ (a + ν) * Real.sin (2 * t 0 * t 1 + (c + ν * (π / 2))) := by
  induction ν generalizing a c with
  | zero => simp
  | succ ν ih =>
    rw [Function.iterate_succ_apply]
    have h1 : coordDeriv 1 (fun t : Fin 2 → ℝ => (2 * t 0) ^ a * Real.sin (2 * t 0 * t 1 + c)) =
        fun t => (2 * t 0) ^ (a + 1) * Real.sin (2 * t 0 * t 1 + (c + π / 2)) := by
      funext t
      refine coordDeriv_one_of_line (by fun_prop)
        (fun τ => (2 * t 0) ^ a * Real.sin (2 * t 0 * τ + c)) (fun τ => by simp) ?_
      have := (((hasDerivAt_id (t 1)).const_mul (2 * t 0)).add_const c).sin.const_mul
        ((2 * t 0) ^ a)
      convert this using 1
      · funext τ; simp
      · rw [← add_assoc, Real.sin_add_pi_div_two]
        simp only [id]
        ring
    rw [h1, ih]
    funext t
    congr 2
    · ring
    · push_cast; ring

private theorem coordDeriv_one_iterate_cos_two_mul (ν : ℕ) :
    (coordDeriv 1)^[ν] (fun t : Fin 2 → ℝ => Real.cos (2 * t 0 * t 1)) =
      fun t => (2 * t 0) ^ ν * Real.cos (2 * t 0 * t 1 + ν * (π / 2)) := by
  have h := coordDeriv_one_iterate_pow_mul_cos_two_mul 0 0 ν
  simp only [pow_zero, one_mul, add_zero, zero_add] at h
  exact h

private theorem coordDeriv_one_iterate_sin_two_mul (ν : ℕ) :
    (coordDeriv 1)^[ν] (fun t : Fin 2 → ℝ => Real.sin (2 * t 0 * t 1)) =
      fun t => (2 * t 0) ^ ν * Real.sin (2 * t 0 * t 1 + ν * (π / 2)) := by
  have h := coordDeriv_one_iterate_pow_mul_sin_two_mul 0 0 ν
  simp only [pow_zero, one_mul, add_zero, zero_add] at h
  exact h

private theorem two_zpow_sub {n j : ℕ} (h : j ≤ n) :
    (2 : ℝ) ^ ((n : ℤ) - 2 * j) = 2 ^ (n - j) / 2 ^ j := by
  rw [show (n : ℤ) - 2 * j = ((n - j : ℕ) : ℤ) - (j : ℤ) by push_cast [h]; ring,
    zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]

/-- **[DBPS14, p. 8]**: `D_r(n){cos(2x₀r)} = ∑_{j=1}^n (−1)^{n+j} (2n − j − 1)!/(2^{n−2j} (n − j)!
(j − 1)!) x₀ʲ/r^{2n−j} cos(2x₀r + jπ/2)`, `n ≥ 1`, `r ≠ 0`. -/
theorem invCoordDeriv_iterate_cos_two_mul {n : ℕ} (hn : 1 ≤ n) (ht : t 1 ≠ 0) :
    (invCoordDeriv 1)^[n] (fun s : Fin 2 → ℝ => Real.cos (2 * s 0 * s 1)) t =
      ∑ j ∈ Finset.Icc 1 n, (-1) ^ (n + j) * ((2 * n - j - 1)! : ℝ) /
        ((2 : ℝ) ^ ((n : ℤ) - 2 * j) * ((n - j)! : ℝ) * ((j - 1)! : ℝ)) *
          t 0 ^ j / t 1 ^ (2 * n - j) * Real.cos (2 * t 0 * t 1 + j * π / 2) := by
  rw [invCoordDeriv_iterate_eqOn_sum isOpen_coord_one_ne_zero (fun s hs => hs)
    (by fun_prop : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => Real.cos (2 * s 0 * s 1)).contDiffOn n ht]
  beta_reduce
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  rw [show n = n - 1 + 1 by omega, invCoordDerivCoeff_succ_zero, ← show n = n - 1 + 1 by omega,
    zero_mul, zero_div, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hj1, hjn⟩ : 1 ≤ j ∧ j ≤ n := by
    have := Finset.mem_Ico.1 hj; constructor <;> omega
  rw [coordDeriv_one_iterate_cos_two_mul, invCoordDerivCoeff_eq_closed hj1 hjn, two_zpow_sub hjn]
  simp only
  rw [mul_pow, show (j : ℝ) * (π / 2) = j * π / 2 by ring]
  field_simp

/-- **[DBPS14, p. 8]**: `D^r(n){sin(2x₀r)} = ∑_{j=0}^n (−1)^{n+j} (2n − j)!/(2^{n−2j} (n − j)! j!)
x₀ʲ/r^{2n−j} sin(2x₀r + jπ/2)`, `r ≠ 0`. -/
theorem derivInvCoord_iterate_sin_two_mul (n : ℕ) (ht : t 1 ≠ 0) :
    (derivInvCoord 1)^[n] (fun s : Fin 2 → ℝ => Real.sin (2 * s 0 * s 1)) t =
      ∑ j ∈ range (n + 1), (-1) ^ (n + j) * ((2 * n - j)! : ℝ) /
        ((2 : ℝ) ^ ((n : ℤ) - 2 * j) * ((n - j)! : ℝ) * (j ! : ℝ)) *
          t 0 ^ j / t 1 ^ (2 * n - j) * Real.sin (2 * t 0 * t 1 + j * π / 2) := by
  rw [derivInvCoord_iterate_eqOn_sum isOpen_coord_one_ne_zero (fun s hs => hs)
    (by fun_prop : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => Real.sin (2 * s 0 * s 1)).contDiffOn n ht]
  beta_reduce
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [coordDeriv_one_iterate_sin_two_mul, invCoordDerivCoeff_succ_succ_eq_closed hjn,
    two_zpow_sub hjn]
  simp only
  rw [mul_pow, show (j : ℝ) * (π / 2) = j * π / 2 by ring]
  field_simp

/-- **[DBPS14, p. 7]**: `D_r(n){exp(x₀² − r²) cos(2x₀r)}
= exp(x₀² − r²) ∑_j C(n, j) (−2)^{n−j} D_r(j){cos(2x₀r)}`, `r ≠ 0`. -/
theorem invCoordDeriv_iterate_gaussianSq_mul_cos (n : ℕ) :
    EqOn ((invCoordDeriv 1)^[n]
        (fun s : Fin 2 → ℝ => Real.exp (s 0 ^ 2 - s 1 ^ 2) * Real.cos (2 * s 0 * s 1)))
      (fun s => Real.exp (s 0 ^ 2 - s 1 ^ 2) * ∑ j ∈ range (n + 1),
        (n.choose j : ℝ) * (-2) ^ (n - j) *
          (invCoordDeriv 1)^[j] (fun s : Fin 2 → ℝ => Real.cos (2 * s 0 * s 1)) s)
      {s | s 1 ≠ 0} := by
  intro s hs
  rw [invCoordDeriv_iterate_mul_eqOn isOpen_coord_one_ne_zero (fun s hs => hs)
    (by fun_prop : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => Real.exp (s 0 ^ 2 - s 1 ^ 2)).contDiffOn
    (by fun_prop : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => Real.cos (2 * s 0 * s 1)).contDiffOn n hs]
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [invCoordDeriv_iterate_gaussianSq (n - j) hs]
  ring

/-- **[DBPS14, p. 7]**: `D^r(n){exp(x₀² − r²) sin(2x₀r)}
= exp(x₀² − r²) ∑_j C(n, j) (−2)^{n−j} D^r(j){sin(2x₀r)}`, `r ≠ 0`. -/
theorem derivInvCoord_iterate_gaussianSq_mul_sin (n : ℕ) :
    EqOn ((derivInvCoord 1)^[n]
        (fun s : Fin 2 → ℝ => Real.exp (s 0 ^ 2 - s 1 ^ 2) * Real.sin (2 * s 0 * s 1)))
      (fun s => Real.exp (s 0 ^ 2 - s 1 ^ 2) * ∑ j ∈ range (n + 1),
        (n.choose j : ℝ) * (-2) ^ (n - j) *
          (derivInvCoord 1)^[j] (fun s : Fin 2 → ℝ => Real.sin (2 * s 0 * s 1)) s)
      {s | s 1 ≠ 0} := by
  intro s hs
  rw [derivInvCoord_iterate_mul_eqOn isOpen_coord_one_ne_zero (fun s hs => hs)
    (by fun_prop : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => Real.exp (s 0 ^ 2 - s 1 ^ 2)).contDiffOn
    (by fun_prop : ContDiff ℝ ∞ fun s : Fin 2 → ℝ => Real.sin (2 * s 0 * s 1)).contDiffOn n hs]
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [invCoordDeriv_iterate_gaussianSq (n - j) hs]
  ring

end ClassicalAnalysis
