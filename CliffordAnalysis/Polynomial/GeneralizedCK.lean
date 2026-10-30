/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.PolyaxialFischer
public import CliffordAnalysis.Polynomial.SeparatelyMonogenic

/-!
# The generalized Cauchy–Kovalevskaya extension for polynomials, axis of any dimension

[DSS92, II.5.1, pp. 265–268] splits `ℝ^m = ℝ^p × ℝ^q` and extends `P_k(x) A₀(y)`, `P_k ∈ M⁺(p; k)`,
to the monogenic `∑_l x^l P_k(x) A_l(y)` (Theorem 5.1.1), determined by `A₀` (Theorem 5.1.3).
This file proves both for polynomials, with complementary blocks `S` (the variable `x`) and `T` (the
axis `y`) of any sizes, `S` nonempty, and in place of `P_k(x) A₀(y)` any Clifford polynomial `g` with
`∂_{x_S} g = 0` and `E_S g = k g`.

* `generalizedCKExtension`, `polynomialDirac_generalizedCKExtension` — **Theorem 5.1.1**: if
  `∂_{x_T}^{N+1} g = 0`, `∑_{l ≤ N} c_l x_S^l ∂_{x_T}^l g` is monogenic, `c₀ = 1`,
  `c_{l+1} = (−1)^{l+1} c_l / c(l + 1)` with `c(b)` the block Fischer constant:
  `∂_{x_S}(x_S^{l+1} G) = c(l + 1) x_S^l G` lowers the power,
  `∂_{x_T}(x_S^l G) = (−1)^l x_S^l ∂_{x_T} G` raises the order of the coefficient, and the two
  cancel.
* `eq_generalizedCKCoeff_smul_of_polynomialDirac_eq_zero`, `sum_eq_generalizedCKExtension` —
  **Theorem 5.1.3 (ii)**, uniqueness: a monogenic `∑_{l ≤ N} x_S^l F_l` with `∂_{x_S} F_l = 0`,
  `E_S F_l = k F_l` has `F_l = c_l ∂_{x_T}^l F₀` and `∂_{x_T}^{N+1} F₀ = 0`: it is the extension of
  `F₀`. The terms `x_S^l(…)` of `∂ₓ` of the sum are eigenvectors of `E_S` for the distinct
  eigenvalues `k + l` (`eq_zero_of_sum_blockEuler_eq_zero`).

## Deviations from the source

Polynomials, so the series is a finite sum and convergence does not arise; a power series `A₀` in
the variables of `T` is `Harmonic/GeneralizedCKPowerSeries.lean` (for `q = 1`,
`CKSmooth/GeneralizedTaylorFunction.lean`). The source's coefficients `A_{2l} ∝ Δ_y^l A₀`, `A_{2l+1}
∝ ∂_y Δ_y^l A₀` are here `c_l ∂_{x_T}^l g`, `∂_{x_T}² = −Δ_T`; the closed form through Bessel
functions is not restated.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

variable {n : ℕ} {S T : Finset (Fin n)}

/-! ### The operators on `x_S^l ∂_T^l g` -/

theorem blockDirac_blockDirac_iterate_eq_zero (hST : Disjoint S T) {g : CliffordPolynomial n}
    (hD : blockDirac S g = 0) (l : ℕ) : blockDirac S ((blockDirac T)^[l] g) = 0 := by
  induction l with
  | zero => exact hD
  | succ l ih =>
      rw [Function.iterate_succ_apply', eq_neg_of_add_eq_zero_left (blockDirac_anticomm hST _), ih,
        map_zero, neg_zero]

theorem blockEuler_blockDirac_iterate (hST : Disjoint S T) {g : CliffordPolynomial n} {c : ℝ}
    (hE : blockEuler S g = c • g) (l : ℕ) :
    blockEuler S ((blockDirac T)^[l] g) = c • (blockDirac T)^[l] g := by
  induction l with
  | zero => exact hE
  | succ l ih => rw [Function.iterate_succ_apply', blockEuler_blockDirac_comm hST, ih, map_smul]

/-- `∂_{x_T}(x_S^l F) = (−1)^l x_S^l ∂_{x_T} F` for disjoint blocks. -/
theorem blockDirac_blockPosition_iterate_of_disjoint (hST : Disjoint S T) (l : ℕ)
    (F : CliffordPolynomial n) :
    blockDirac T ((blockPosition S)^[l] F) = (-1 : ℝ) ^ l • (blockPosition S)^[l] (blockDirac T F) := by
  induction l with
  | zero => simp
  | succ l ih =>
      rw [Function.iterate_succ_apply', blockDirac_blockPosition_of_disjoint hST.symm, ih, map_smul,
        Function.iterate_succ_apply', pow_succ, mul_neg_one]
      module

/-! ### The generalized Cauchy–Kovalevskaya extension -/

/-- The coefficients `c₀ = 1`, `c_{l+1} = (−1)^{l+1} c_l / c(l + 1)` of the generalized CK
extension, `c(b)` the block Fischer constant (`blockFischerConst`). -/
def generalizedCKCoeff (m k : ℕ) : ℕ → ℝ
  | 0 => 1
  | l + 1 => (-1) ^ (l + 1) / blockFischerConst m k (l + 1) * generalizedCKCoeff m k l

/-- **The generalized CK extension** `∑_{l ≤ N} c_l x_S^l ∂_{x_T}^l g` of `g`, `x_S` the vector
variable of the block `S` and `∂_{x_T}` the Dirac operator of the block `T`. -/
def generalizedCKExtension (S T : Finset (Fin n)) (k N : ℕ) (g : CliffordPolynomial n) : CliffordPolynomial n :=
  ∑ l ∈ range (N + 1), generalizedCKCoeff S.card k l • (blockPosition S)^[l] ((blockDirac T)^[l] g)

theorem blockDirac_left_generalizedCKExtension (hST : Disjoint S T) {k N : ℕ}
    {g : CliffordPolynomial n}
    (hD : blockDirac S g = 0) (hE : blockEuler S g = (k : ℝ) • g) :
    blockDirac S (generalizedCKExtension S T k N g) = ∑ l ∈ range N,
      (generalizedCKCoeff S.card k (l + 1) * blockFischerConst S.card k (l + 1)) •
        (blockPosition S)^[l] ((blockDirac T)^[l + 1] g) := by
  rw [generalizedCKExtension, map_sum, Finset.sum_range_succ', map_smul, Function.iterate_zero, id,
    Function.iterate_zero, id, hD, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, blockDirac_blockPosition_iterate_succ S
    (blockDirac_blockDirac_iterate_eq_zero hST hD (l + 1)) (blockEuler_blockDirac_iterate hST hE (l + 1)) l,
    smul_smul]

theorem blockDirac_right_generalizedCKExtension (hST : Disjoint S T) {k N : ℕ}
    {g : CliffordPolynomial n}
    (hN : (blockDirac T)^[N + 1] g = 0) :
    blockDirac T (generalizedCKExtension S T k N g) = ∑ l ∈ range N,
      (generalizedCKCoeff S.card k l * (-1) ^ l) •
          (blockPosition S)^[l] ((blockDirac T)^[l + 1] g) := by
  rw [generalizedCKExtension, map_sum, Finset.sum_range_succ, map_smul, blockDirac_blockPosition_iterate_of_disjoint hST,
    ← Function.iterate_succ_apply' (blockDirac T), hN, iterate_map_zero, smul_zero, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, blockDirac_blockPosition_iterate_of_disjoint hST, ← Function.iterate_succ_apply' (blockDirac T),
    smul_smul]

/-- **Theorem 5.1.1 for polynomials** ([DSS92, II.5.1, Theorem 5.1.1, pp. 265–267]): for
complementary blocks `S`, `T`, `S` nonempty, and `g` with `∂_{x_S} g = 0`, `E_S g = k g` and
`∂_{x_T}^{N+1} g = 0`, the generalized CK extension `∑_{l ≤ N} c_l x_S^l ∂_{x_T}^l g` is monogenic. -/
theorem polynomialDirac_generalizedCKExtension (hST : Disjoint S T) (hcov : S ∪ T = univ)
    (hS : S.Nonempty)
    {k N : ℕ} {g : CliffordPolynomial n} (hD : blockDirac S g = 0) (hE : blockEuler S g = (k : ℝ) • g)
    (hN : (blockDirac T)^[N + 1] g = 0) : polynomialDirac
        (generalizedCKExtension S T k N g) = 0 := by
  rw [polynomialDirac_eq_blockDirac_add hST hcov, blockDirac_left_generalizedCKExtension hST hD hE,
    blockDirac_right_generalizedCKExtension hST hN, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← add_smul]
  have hc := blockFischerConst_ne_zero (k := k) (Finset.card_pos.2 hS) (Nat.le_add_left 1 l)
  have h : generalizedCKCoeff S.card k (l + 1) * blockFischerConst S.card k (l + 1) +
      generalizedCKCoeff S.card k l * (-1) ^ l = 0 := by
    rw [generalizedCKCoeff]
    field_simp
    ring
  rw [h, zero_smul]

/-! ### Uniqueness -/

/-- Eigenvectors of `E_S` for the eigenvalues `k, k + 1, …, k + N` summing to `0` vanish. -/
theorem eq_zero_of_sum_blockEuler_eq_zero {k : ℕ} (N : ℕ) (v : ℕ → CliffordPolynomial n)
    (hv : ∀ l, blockEuler S (v l) = ((k + l : ℕ) : ℝ) • v l) (h : ∑ l ∈ range (N + 1), v l = 0) :
    ∀ l ≤ N, v l = 0 := by
  induction N generalizing v with
  | zero =>
      intro l hl
      rw [Nat.le_zero.1 hl]
      simpa using h
  | succ N ih =>
      have hw : ∑ l ∈ range (N + 1), ((l : ℝ) - (N + 1 : ℕ)) • v l = 0 := by
        have h1 := congrArg (fun F => blockEuler S F - ((k + (N + 1) : ℕ) : ℝ) • F) h
        simp only [map_sum, hv, map_zero, smul_zero, sub_zero, Finset.smul_sum,
          ← Finset.sum_sub_distrib] at h1
        rw [Finset.sum_range_succ] at h1
        simp only [sub_self, add_zero] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun l _ => ?_
        push_cast
        module
      have hlow := ih (fun l => ((l : ℝ) - (N + 1 : ℕ)) • v l) (fun l => by
        rw [map_smul, hv, smul_comm]) hw
      have hv' : ∀ l ≤ N, v l = 0 := fun l hl => (smul_eq_zero.1 (hlow l hl)).resolve_left
        (sub_ne_zero.2 (by exact_mod_cast (show l ≠ N + 1 by omega)))
      intro l hl
      obtain rfl | hl' : l = N + 1 ∨ l ≤ N := by omega
      · rwa [Finset.sum_range_succ, Finset.sum_eq_zero fun l hl => hv' l (by simp at hl; omega),
          zero_add] at h
      · exact hv' l hl'

theorem generalizedCKCoeff_ne_zero {m k : ℕ} (hm : 1 ≤ m) : ∀ l, generalizedCKCoeff m k l ≠ 0
  | 0 => one_ne_zero
  | l + 1 => by
      rw [generalizedCKCoeff]
      exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num))
        (blockFischerConst_ne_zero hm (Nat.le_add_left 1 l))) (generalizedCKCoeff_ne_zero hm l)

/-- **Theorem 5.1.3 (ii) for polynomials** ([DSS92, II.5.1, Theorem 5.1.3, p. 268]): a monogenic
`f = ∑_{l ≤ N} x_S^l F_l` with `∂_{x_S} F_l = 0`, `E_S F_l = k F_l` is determined by `F₀`:
`F_l = c_l ∂_{x_T}^l F₀` and `∂_{x_T}^{N+1} F₀ = 0`, so `f` is the generalized CK extension of `F₀`. -/
theorem eq_generalizedCKCoeff_smul_of_polynomialDirac_eq_zero (hST : Disjoint S T)
    (hcov : S ∪ T = univ)
    (hS : S.Nonempty) {k N : ℕ} (F : ℕ → CliffordPolynomial n) (hFD : ∀ l, blockDirac S (F l) = 0)
    (hFE : ∀ l, blockEuler S (F l) = (k : ℝ) • F l) (hFN : F (N + 1) = 0)
    (h : polynomialDirac (∑ l ∈ range (N + 1), (blockPosition S)^[l] (F l)) = 0) :
    (∀ l ≤ N + 1, F l = generalizedCKCoeff S.card k l • (blockDirac T)^[l] (F 0)) ∧
      (blockDirac T)^[N + 1] (F 0) = 0 := by
  have hm : 1 ≤ S.card := Finset.card_pos.2 hS
  set H : ℕ → CliffordPolynomial n := fun l =>
    blockFischerConst S.card k (l + 1) • F (l + 1) + (-1 : ℝ) ^ l • blockDirac T (F l) with hH
  have hA : ∑ l ∈ range (N + 1), blockDirac S ((blockPosition S)^[l] (F l)) =
      ∑ l ∈ range (N + 1), blockFischerConst S.card k (l + 1) • (blockPosition S)^[l] (F (l + 1)) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ
      (fun l => blockFischerConst S.card k (l + 1) • (blockPosition S)^[l] (F (l + 1))), hFN,
      iterate_map_zero, smul_zero, add_zero, Function.iterate_zero, id, hFD, add_zero]
    exact Finset.sum_congr rfl fun l _ => blockDirac_blockPosition_iterate_succ S (hFD _) (hFE _) l
  have hB : ∑ l ∈ range (N + 1), blockDirac T ((blockPosition S)^[l] (F l)) =
      ∑ l ∈ range (N + 1), (-1 : ℝ) ^ l • (blockPosition S)^[l] (blockDirac T (F l)) :=
    Finset.sum_congr rfl fun l _ => blockDirac_blockPosition_iterate_of_disjoint hST l (F l)
  have hsum : ∑ l ∈ range (N + 1), (blockPosition S)^[l] (H l) = 0 := by
    rw [← h, polynomialDirac_eq_blockDirac_add hST hcov, map_sum, map_sum, hA, hB,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hH]
    simp only [← Module.End.pow_apply, map_add, map_smul]
  have hH0 : ∀ l ≤ N, H l = 0 := by
    have hv := eq_zero_of_sum_blockEuler_eq_zero (S := S) (k := k) N
      (fun l => (blockPosition S)^[l] (H l)) (fun l => by
        rw [blockEuler_blockPosition_iterate_self S (c := (k : ℝ))]
        · push_cast; rfl
        · simp only [hH, map_add, map_smul, hFE, blockEuler_blockDirac_comm hST]
          module)
      hsum
    exact fun l hl => (blockPosition_injective hS).iterate l (by rw [hv l hl, iterate_map_zero])
  have hrec : ∀ l ≤ N, F (l + 1) = (generalizedCKCoeff S.card k (l + 1) /
      generalizedCKCoeff S.card k l) •
      blockDirac T (F l) := fun l hl => by
    have h0 := hH0 l hl
    have hc := blockFischerConst_ne_zero (k := k) hm (Nat.le_add_left 1 l)
    rw [hH] at h0
    rw [generalizedCKCoeff, mul_div_assoc, div_self (generalizedCKCoeff_ne_zero hm l), mul_one]
    have h1 := congrArg (fun x => (blockFischerConst S.card k (l + 1))⁻¹ • x) (eq_neg_of_add_eq_zero_left h0)
    simp only [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_neg] at h1
    rw [h1, div_eq_inv_mul, pow_succ, ← smul_smul, ← smul_smul]
    module
  have hall : ∀ l ≤ N + 1, F l = generalizedCKCoeff S.card k l • (blockDirac T)^[l] (F 0) := by
    intro l hl
    induction l with
    | zero => simp [generalizedCKCoeff]
    | succ l ih =>
        rw [hrec l (by omega), ih (by omega), map_smul, smul_smul, div_mul_cancel₀ _ (generalizedCKCoeff_ne_zero hm l),
          Function.iterate_succ_apply']
  exact ⟨hall, (smul_eq_zero.1 (hFN.symm.trans (hall (N + 1) le_rfl)).symm).resolve_left
    (generalizedCKCoeff_ne_zero hm _)⟩

/-- The monogenic `∑_{l ≤ N} x_S^l F_l` of `eq_generalizedCKCoeff_smul_of_polynomialDirac_eq_zero`
is the generalized CK extension of `F₀`. -/
theorem sum_eq_generalizedCKExtension (hST : Disjoint S T) (hcov : S ∪ T = univ) (hS : S.Nonempty)
    {k N : ℕ}
    (F : ℕ → CliffordPolynomial n) (hFD : ∀ l, blockDirac S (F l) = 0)
    (hFE : ∀ l, blockEuler S (F l) = (k : ℝ) • F l) (hFN : F (N + 1) = 0)
    (h : polynomialDirac (∑ l ∈ range (N + 1), (blockPosition S)^[l] (F l)) = 0) :
    ∑ l ∈ range (N + 1), (blockPosition S)^[l] (F l) = generalizedCKExtension S T k N (F 0) := by
  have h' := (eq_generalizedCKCoeff_smul_of_polynomialDirac_eq_zero hST hcov hS F hFD hFE hFN h).1
  rw [generalizedCKExtension]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [h' l (by simp at hl; omega), ← Module.End.pow_apply, map_smul, Module.End.pow_apply]


end CliffordAnalysis
