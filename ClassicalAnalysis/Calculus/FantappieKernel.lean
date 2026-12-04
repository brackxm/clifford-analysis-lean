/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.AnalyticFunctional
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The powers `(⟨u, ζ⟩ − u₀ ζ)ᵏ` of the kernel of [BDS84, §8]

[BDS84, §8, p. 67]: the kernel of the generalized Radon transform is
`P(u, ζ) = ∑ₖ (⟨u, ζ⟩ − u₀ ζ)ᵏ`, `u = (u₀, u) ∈ ℝ^{n+1}`, `ζ ∈ ℂⁿ`, `ζ = ∑ⱼ eⱼ ζⱼ` in the
complexified Clifford algebra. As `ζ² = −∑ⱼ ζⱼ²` is a scalar,

`(⟨u, ζ⟩ − u₀ ζ)ᵏ = Sₖ(u, ζ) + Vₖ(u, ζ) ζ`,

with the scalar recursion `S₀ = 1`, `V₀ = 0`,
`S_{k+1} = ⟨u, ζ⟩ Sₖ + u₀ (∑ⱼ ζⱼ²) Vₖ`, `V_{k+1} = ⟨u, ζ⟩ Vₖ − u₀ Sₖ`. This module is the
Clifford-free part: `Sₖ`, `Vₖ` as polynomials in `u` over the real polynomials in `ζ`
(`kernelScalar`, `kernelVector`, homogeneous of degree `k` in `u`), and

* `norm_kernelEval_le` — `|Sₖ| ≤ ρᵏ`, `|ζ| |Vₖ| ≤ ρᵏ`, `|Vₖ| ≤ k |u₀| ρ^{k−1}`,
  `ρ = ∑ⱼ |uⱼ| |ζⱼ| + |u₀| |ζ|`;
* `hasSum_kernelEval` — for `ρ < 1`, `∑ₖ Sₖ = (1 − ⟨u, ζ⟩)/d` and `∑ₖ Vₖ = −u₀/d`,
  `d = (1 − ⟨u, ζ⟩)² + u₀² ∑ⱼ ζⱼ² ≠ 0`: the printed `P(u, ζ)`;
* `polyMajorizes_kernel` — for fixed `ζ`, the coefficients of `Sₖ` and `ζⱼ Vₖ` in `u` are bounded
  by those of `(W X₀ + ∑ⱼ wⱼ Xⱼ)ᵏ`, `wⱼ ≥ |ζⱼ|`, `W ≥ |ζ|` (`PolyMajorizes`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Finset MvPolynomial Filter Topology
open scoped Nat

namespace ClassicalAnalysis

/-! ### Coefficientwise majorants -/

section Majorizes

variable {σ : Type*} {𝕜 : Type*} [NormedField 𝕜]

/-- `M` **majorizes** `P` coefficientwise: `|P_d| ≤ M_d` for every exponent `d`. -/
def PolyMajorizes (P : MvPolynomial σ 𝕜) (M : MvPolynomial σ ℝ) : Prop :=
  ∀ d, ‖P.coeff d‖ ≤ M.coeff d

namespace PolyMajorizes

variable {P Q : MvPolynomial σ 𝕜} {M M' : MvPolynomial σ ℝ}

theorem coeff_nonneg (h : PolyMajorizes P M) (d : σ →₀ ℕ) : 0 ≤ M.coeff d :=
  (norm_nonneg _).trans (h d)

theorem add (h : PolyMajorizes P M) (h' : PolyMajorizes Q M') :
    PolyMajorizes (P + Q) (M + M') := fun d => by
  have e1 : (P + Q).coeff d = P.coeff d + Q.coeff d := by simp
  have e2 : (M + M').coeff d = M.coeff d + M'.coeff d := by simp
  rw [e1, e2]; exact (norm_add_le _ _).trans (add_le_add (h d) (h' d))

theorem sub (h : PolyMajorizes P M) (h' : PolyMajorizes Q M') :
    PolyMajorizes (P - Q) (M + M') := fun d => by
  have e2 : (M + M').coeff d = M.coeff d + M'.coeff d := by simp
  rw [MvPolynomial.coeff_sub, e2]; exact (norm_sub_le _ _).trans (add_le_add (h d) (h' d))

theorem mul (h : PolyMajorizes P M) (h' : PolyMajorizes Q M') :
    PolyMajorizes (P * Q) (M * M') := fun d => by
  classical
  rw [coeff_mul, coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (h x.1) (h' x.2) (norm_nonneg _) (h.coeff_nonneg x.1)

theorem const {c : 𝕜} {r : ℝ} (hc : ‖c‖ ≤ r) :
    PolyMajorizes (C c : MvPolynomial σ 𝕜) (C r) := fun d => by
  classical
  rw [coeff_C, coeff_C]
  split_ifs
  · exact hc
  · simp

theorem var (i : σ) : PolyMajorizes (X i : MvPolynomial σ 𝕜) (X i) := fun d => by
  classical
  rw [coeff_X, coeff_X]
  split_ifs <;> simp

theorem one : PolyMajorizes (1 : MvPolynomial σ 𝕜) 1 := by
  simpa using const (σ := σ) (c := (1 : 𝕜)) (r := 1) (by simp)

theorem pow (h : PolyMajorizes P M) : ∀ k : ℕ, PolyMajorizes (P ^ k) (M ^ k)
  | 0 => by simpa using one
  | k + 1 => by simpa [pow_succ] using (pow h k).mul h

theorem sum {ι : Type*} (s : Finset ι) {P : ι → MvPolynomial σ 𝕜} {M : ι → MvPolynomial σ ℝ}
    (h : ∀ i ∈ s, PolyMajorizes (P i) (M i)) :
    PolyMajorizes (∑ i ∈ s, P i) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod {ι : Type*} (s : Finset ι) {P : ι → MvPolynomial σ 𝕜} {M : ι → MvPolynomial σ ℝ}
    (h : ∀ i ∈ s, PolyMajorizes (P i) (M i)) :
    PolyMajorizes (∏ i ∈ s, P i) (∏ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem trans {P : MvPolynomial σ 𝕜} {M M' : MvPolynomial σ ℝ} (h : PolyMajorizes P M)
    (h' : PolyMajorizes M M') : PolyMajorizes P M' := fun d =>
  (h d).trans ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h' d))

theorem self {M : MvPolynomial σ ℝ} (hM : ∀ d, 0 ≤ M.coeff d) : PolyMajorizes M M := fun d => by
  rw [Real.norm_eq_abs, abs_of_nonneg (hM d)]

/-- **A majorant bounds the values**: `|P(u)| ≤ M(U)` for `|uᵢ| ≤ Uᵢ`. -/
theorem norm_eval_le [Fintype σ] (h : PolyMajorizes P M) {u : σ → 𝕜} {U : σ → ℝ}
    (hu : ∀ i, ‖u i‖ ≤ U i) : ‖eval u P‖ ≤ eval U M := by
  classical
  have hU : ∀ i, 0 ≤ U i := fun i => (norm_nonneg _).trans (hu i)
  rw [eval_eq', eval_eq']
  calc ‖∑ d ∈ P.support, P.coeff d * ∏ i, u i ^ d i‖
      ≤ ∑ d ∈ P.support, M.coeff d * ∏ i, U i ^ d i := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        rw [norm_mul, norm_prod]
        refine mul_le_mul (h d) (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_)
          ?_ (h.coeff_nonneg d)
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hu i) _
        exact Finset.prod_nonneg fun i _ => norm_nonneg _
    _ ≤ ∑ d ∈ M.support, M.coeff d * ∏ i, U i ^ d i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun d _ _ =>
          mul_nonneg (h.coeff_nonneg d) (Finset.prod_nonneg fun i _ => pow_nonneg (hU i) _)
        rw [mem_support_iff] at hd ⊢
        exact (lt_of_lt_of_le (norm_pos_iff.2 hd) (h d)).ne'

end PolyMajorizes

/-- **A partial sum of the values of a nonnegative polynomial**: `∑_{d ∈ s} M_d U^d ≤ M(U)` for
`M_d ≥ 0`, `U ≥ 0`. -/
theorem sum_coeff_mul_prod_le_eval [Fintype σ] {M : MvPolynomial σ ℝ} (hM : ∀ d, 0 ≤ M.coeff d)
    {U : σ → ℝ} (hU : ∀ i, 0 ≤ U i) (s : Finset (σ →₀ ℕ)) :
    ∑ d ∈ s, M.coeff d * ∏ i, U i ^ d i ≤ eval U M := by
  classical
  rw [eval_eq']
  calc ∑ d ∈ s, M.coeff d * ∏ i, U i ^ d i
      = ∑ d ∈ s.filter (· ∈ M.support), M.coeff d * ∏ i, U i ^ d i := by
        rw [Finset.sum_filter_of_ne fun d _ hd => ?_]
        rw [mem_support_iff]; intro h0; rw [h0, zero_mul] at hd; exact hd rfl
    _ ≤ ∑ d ∈ M.support, M.coeff d * ∏ i, U i ^ d i :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => (Finset.mem_filter.1 hd).2)
          fun d _ _ => mul_nonneg (hM d) (Finset.prod_nonneg fun i _ => pow_nonneg (hU i) _)

end Majorizes

/-! ### The kernel polynomials -/

variable (n : ℕ)

/-- Polynomials in `u = (u₀, u₁, …, uₙ)` over the real polynomials in `ζ = (ζ₁, …, ζₙ)`. -/
abbrev KernelRing := MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin n) ℝ)

/-- `⟨u, ζ⟩ = ∑ⱼ uⱼ ζⱼ`. -/
def kernelInner : KernelRing n := ∑ j : Fin n, X j.succ * C (X j)

/-- `∑ⱼ ζⱼ²`. -/
def kernelSq : KernelRing n := C (∑ j : Fin n, X j ^ 2)

/-- The scalar and vector parts `(Sₖ, Vₖ)` of `(⟨u, ζ⟩ − u₀ ζ)ᵏ = Sₖ + Vₖ ζ`. -/
def kernelPair : ℕ → KernelRing n × KernelRing n
  | 0 => (1, 0)
  | k + 1 => (kernelInner n * (kernelPair k).1 + X 0 * kernelSq n * (kernelPair k).2,
      kernelInner n * (kernelPair k).2 - X 0 * (kernelPair k).1)

/-- The scalar part `Sₖ` of `(⟨u, ζ⟩ − u₀ ζ)ᵏ`. -/
def kernelScalar (k : ℕ) : KernelRing n := (kernelPair n k).1

/-- The vector part `Vₖ` of `(⟨u, ζ⟩ − u₀ ζ)ᵏ = Sₖ + Vₖ ζ`. -/
def kernelVector (k : ℕ) : KernelRing n := (kernelPair n k).2

theorem kernelScalar_zero : kernelScalar n 0 = 1 := rfl

theorem kernelVector_zero : kernelVector n 0 = 0 := rfl

theorem kernelScalar_succ (k : ℕ) : kernelScalar n (k + 1) =
    kernelInner n * kernelScalar n k + X 0 * kernelSq n * kernelVector n k := rfl

theorem kernelVector_succ (k : ℕ) : kernelVector n (k + 1) =
    kernelInner n * kernelVector n k - X 0 * kernelScalar n k := rfl

/-- `Sₖ` and `Vₖ` are homogeneous of degree `k` in `u`. -/
theorem isHomogeneous_kernel (k : ℕ) :
    (kernelScalar n k).IsHomogeneous k ∧ (kernelVector n k).IsHomogeneous k := by
  have hI : (kernelInner n).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ => by
      simpa using (isHomogeneous_X _ j.succ).mul (isHomogeneous_C _ (X j))
  have hQ : (X 0 * kernelSq n : KernelRing n).IsHomogeneous 1 := by
    have h := (isHomogeneous_X (MvPolynomial (Fin n) ℝ) (0 : Fin (n + 1))).mul
      (isHomogeneous_C (Fin (n + 1)) (∑ j : Fin n, (X j : MvPolynomial (Fin n) ℝ) ^ 2))
    rw [add_zero] at h
    rw [kernelSq]; exact h
  have hX : (X 0 : KernelRing n).IsHomogeneous 1 := isHomogeneous_X _ _
  induction k with
  | zero => exact ⟨isHomogeneous_one _ _, isHomogeneous_zero _ _ _⟩
  | succ k ih =>
    rw [kernelScalar_succ, kernelVector_succ]
    have h1 := hI.mul ih.1
    have h2 := hQ.mul ih.2
    have h3 := hI.mul ih.2
    have h4 := hX.mul ih.1
    rw [add_comm 1 k] at h1 h2 h3 h4
    exact ⟨h1.add h2, h3.sub h4⟩

variable {n}

/-- `ζ` substituted in the coefficients: a polynomial in `u` with complex coefficients. -/
def kernelMapAt (ζ : Fin n → ℂ) : KernelRing n →+* MvPolynomial (Fin (n + 1)) ℂ :=
  MvPolynomial.map (aeval ζ).toRingHom

/-- The value at `(u, ζ)`, `u ∈ ℝ^{n+1}`, `ζ ∈ ℂⁿ`. -/
def kernelEval (u : Fin (n + 1) → ℝ) (ζ : Fin n → ℂ) (P : KernelRing n) : ℂ :=
  eval (fun i => (u i : ℂ)) (kernelMapAt ζ P)

theorem kernelMapAt_kernelInner (ζ : Fin n → ℂ) :
    kernelMapAt ζ (kernelInner n) = ∑ j : Fin n, C (ζ j) * X j.succ := by
  simp [kernelMapAt, kernelInner, map_sum, mul_comm]

theorem kernelMapAt_kernelSq (ζ : Fin n → ℂ) :
    kernelMapAt ζ (kernelSq n) = C (∑ j : Fin n, ζ j ^ 2) := by
  simp [kernelMapAt, kernelSq]

theorem coeff_kernelMapAt (ζ : Fin n → ℂ) (P : KernelRing n) (d : Fin (n + 1) →₀ ℕ) :
    (kernelMapAt ζ P).coeff d = aeval ζ (P.coeff d) := by
  simp [kernelMapAt, coeff_map]

/-- `⟨u, ζ⟩` at `(u, ζ)`. -/
def kernelInnerVal (u : Fin (n + 1) → ℝ) (ζ : Fin n → ℂ) : ℂ := ∑ j : Fin n, (u j.succ : ℂ) * ζ j

theorem kernelEval_kernelScalar_succ (u : Fin (n + 1) → ℝ) (ζ : Fin n → ℂ) (k : ℕ) :
    kernelEval u ζ (kernelScalar n (k + 1)) =
      kernelInnerVal u ζ * kernelEval u ζ (kernelScalar n k) +
        u 0 * (∑ j, ζ j ^ 2) * kernelEval u ζ (kernelVector n k) := by
  simp only [kernelEval, kernelScalar_succ, map_add, map_mul, kernelMapAt_kernelInner,
    kernelMapAt_kernelSq, eval_X, eval_C, map_sum, kernelInnerVal]
  simp [kernelMapAt, mul_comm]

theorem kernelEval_kernelVector_succ (u : Fin (n + 1) → ℝ) (ζ : Fin n → ℂ) (k : ℕ) :
    kernelEval u ζ (kernelVector n (k + 1)) =
      kernelInnerVal u ζ * kernelEval u ζ (kernelVector n k) -
        u 0 * kernelEval u ζ (kernelScalar n k) := by
  simp only [kernelEval, kernelVector_succ, map_sub, map_mul, kernelMapAt_kernelInner,
    eval_X, map_sum, kernelInnerVal]
  simp [kernelMapAt, mul_comm]

theorem kernelEval_kernelScalar_zero (u : Fin (n + 1) → ℝ) (ζ : Fin n → ℂ) :
    kernelEval u ζ (kernelScalar n 0) = 1 := by
  simp [kernelEval, kernelScalar_zero]

theorem kernelEval_kernelVector_zero (u : Fin (n + 1) → ℝ) (ζ : Fin n → ℂ) :
    kernelEval u ζ (kernelVector n 0) = 0 := by
  simp [kernelEval, kernelVector_zero]

/-- `|ζ| = (∑ⱼ |ζⱼ|²)^{1/2}`. -/
def cNormTwo (ζ : Fin n → ℂ) : ℝ := √(∑ j, ‖ζ j‖ ^ 2)

theorem cNormTwo_nonneg (ζ : Fin n → ℂ) : 0 ≤ cNormTwo ζ := Real.sqrt_nonneg _

theorem norm_le_cNormTwo (ζ : Fin n → ℂ) (j : Fin n) : ‖ζ j‖ ≤ cNormTwo ζ := by
  refine Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun i => ‖ζ i‖ ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ j)

theorem norm_sum_sq_le (ζ : Fin n → ℂ) : ‖∑ j, ζ j ^ 2‖ ≤ cNormTwo ζ ^ 2 := by
  rw [cNormTwo, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  refine (norm_sum_le _ _).trans_eq ?_
  simp [norm_pow]

/-- `ρ = ∑ⱼ |uⱼ| |ζⱼ| + |u₀| |ζ|`. -/
def kernelRadius (u : Fin (n + 1) → ℝ) (ζ : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, |u j.succ| * ‖ζ j‖ + |u 0| * cNormTwo ζ

theorem norm_kernelInnerVal_le (u : Fin (n + 1) → ℝ) (ζ : Fin n → ℂ) :
    ‖kernelInnerVal u ζ‖ ≤ ∑ j : Fin n, |u j.succ| * ‖ζ j‖ := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp

theorem kernelRadius_nonneg (u : Fin (n + 1) → ℝ) (ζ : Fin n → ℂ) : 0 ≤ kernelRadius u ζ :=
  add_nonneg (Finset.sum_nonneg fun j _ => by positivity)
    (mul_nonneg (abs_nonneg _) (cNormTwo_nonneg ζ))

/-- **The bounds** `|Sₖ| ≤ ρᵏ`, `|ζ| |Vₖ| ≤ ρᵏ`, `|Vₖ| ≤ k |u₀| ρ^{k−1}`. -/
theorem norm_kernelEval_le (u : Fin (n + 1) → ℝ) (ζ : Fin n → ℂ) (k : ℕ) :
    ‖kernelEval u ζ (kernelScalar n k)‖ ≤ kernelRadius u ζ ^ k ∧
      cNormTwo ζ * ‖kernelEval u ζ (kernelVector n k)‖ ≤ kernelRadius u ζ ^ k ∧
      ‖kernelEval u ζ (kernelVector n k)‖ ≤ k * |u 0| * kernelRadius u ζ ^ (k - 1) := by
  set A := ∑ j : Fin n, |u j.succ| * ‖ζ j‖
  set N := cNormTwo ζ
  set ρ := kernelRadius u ζ
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => by positivity
  have hN : 0 ≤ N := cNormTwo_nonneg ζ
  have hρ : ρ = A + |u 0| * N := rfl
  have hρ0 : 0 ≤ ρ := kernelRadius_nonneg u ζ
  have ha := norm_kernelInnerVal_le u ζ
  have hq := norm_sum_sq_le ζ
  induction k with
  | zero => simp [kernelEval_kernelScalar_zero, kernelEval_kernelVector_zero]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [kernelEval_kernelScalar_succ, kernelEval_kernelVector_succ]
    set S := kernelEval u ζ (kernelScalar n k)
    set V := kernelEval u ζ (kernelVector n k)
    refine ⟨?_, ?_, ?_⟩
    · calc ‖kernelInnerVal u ζ * S + u 0 * (∑ j, ζ j ^ 2) * V‖
          ≤ A * ρ ^ k + |u 0| * N * (N * ‖V‖) := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul]; exact mul_le_mul ha h1 (norm_nonneg _) hA
            · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              calc |u 0| * ‖∑ j, ζ j ^ 2‖ * ‖V‖ ≤ |u 0| * N ^ 2 * ‖V‖ := by gcongr
                _ = |u 0| * N * (N * ‖V‖) := by ring
        _ ≤ A * ρ ^ k + |u 0| * N * ρ ^ k := by gcongr
        _ = ρ ^ (k + 1) := by rw [hρ, pow_succ]; ring
    · calc N * ‖kernelInnerVal u ζ * V - u 0 * S‖
          ≤ N * (A * ‖V‖ + |u 0| * ρ ^ k) := by
            refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) hN
            · rw [norm_mul]; exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = A * (N * ‖V‖) + |u 0| * N * ρ ^ k := by ring
        _ ≤ A * ρ ^ k + |u 0| * N * ρ ^ k := by gcongr
        _ = ρ ^ (k + 1) := by rw [hρ, pow_succ]; ring
    · have hAρ : A ≤ ρ := by rw [hρ]; exact le_add_of_nonneg_right (by positivity)
      calc ‖kernelInnerVal u ζ * V - u 0 * S‖ ≤ A * ‖V‖ + |u 0| * ρ ^ k := by
            refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul]; exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
            · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ ρ * (k * |u 0| * ρ ^ (k - 1)) + |u 0| * ρ ^ k := by gcongr
        _ = ((k + 1 : ℕ) : ℝ) * |u 0| * ρ ^ (k + 1 - 1) := by
            rcases k with _ | k
            · simp
            · push_cast; ring

/-- The denominator `d = (1 − ⟨u, ζ⟩)² + u₀² ∑ⱼ ζⱼ²` of the kernel. -/
def kernelDen (u : Fin (n + 1) → ℝ) (ζ : Fin n → ℂ) : ℂ :=
  (1 - kernelInnerVal u ζ) ^ 2 + (u 0 : ℂ) ^ 2 * ∑ j, ζ j ^ 2

/-- **The kernel as a series**: for `ρ < 1`, `∑ₖ Sₖ = (1 − ⟨u, ζ⟩)/d` and `∑ₖ Vₖ = −u₀/d`, with
`d ≠ 0`. -/
theorem hasSum_kernelEval {u : Fin (n + 1) → ℝ} {ζ : Fin n → ℂ} (hρ : kernelRadius u ζ < 1) :
    kernelDen u ζ ≠ 0 ∧
      HasSum (fun k => kernelEval u ζ (kernelScalar n k))
        ((1 - kernelInnerVal u ζ) / kernelDen u ζ) ∧
      HasSum (fun k => kernelEval u ζ (kernelVector n k)) (-(u 0 : ℂ) / kernelDen u ζ) := by
  set ρ := kernelRadius u ζ
  have hρ0 : 0 ≤ ρ := kernelRadius_nonneg u ζ
  set a := kernelInnerVal u ζ with hadef
  set q := ∑ j, ζ j ^ 2 with hqdef
  have ha : ‖a‖ < 1 := (norm_kernelInnerVal_le u ζ).trans_lt (lt_of_le_of_lt
    (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (cNormTwo_nonneg ζ))) hρ)
  have hS : Summable fun k => kernelEval u ζ (kernelScalar n k) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one hρ0 hρ)
      fun k => (norm_kernelEval_le u ζ k).1
  have hV : Summable fun k => kernelEval u ζ (kernelVector n k) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => |u 0| * ((k : ℝ) * ρ ^ (k - 1))) ?_
      fun k => by have := (norm_kernelEval_le u ζ k).2.2; linarith [this]
    refine Summable.mul_left _ ?_
    have h := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := ρ)
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])).mul_left ρ⁻¹
    rcases hρ0.eq_or_lt with h0 | hpos
    · refine summable_of_ne_finset_zero (s := {1}) fun k hk => ?_
      rw [Finset.mem_singleton] at hk
      rcases k with _ | _ | k
      · simp
      · exact absurd rfl hk
      · simp [← h0]
    · refine h.congr fun k => ?_
      rcases k with _ | k
      · simp
      · simp only [pow_one, Nat.add_sub_cancel]
        field_simp
        ring
  set S := ∑' k, kernelEval u ζ (kernelScalar n k) with hSdef
  set V := ∑' k, kernelEval u ζ (kernelVector n k) with hVdef
  -- the recursion, summed
  have hS' : S = 1 + a * S + u 0 * q * V := by
    have h := hS.tsum_eq_zero_add
    rw [kernelEval_kernelScalar_zero] at h
    simp_rw [kernelEval_kernelScalar_succ] at h
    conv_lhs => rw [hSdef, h]
    rw [Summable.tsum_add (hS.mul_left _) (hV.mul_left _), hS.tsum_mul_left, hV.tsum_mul_left]
    simp only [hSdef, hVdef, hadef, hqdef]
    ring
  have hV' : V = a * V - u 0 * S := by
    have h := hV.tsum_eq_zero_add
    rw [kernelEval_kernelVector_zero] at h
    simp_rw [kernelEval_kernelVector_succ] at h
    conv_lhs => rw [hVdef, h]
    rw [zero_add, Summable.tsum_sub (hV.mul_left _) (hS.mul_left _), hV.tsum_mul_left,
      hS.tsum_mul_left]
  have hden : kernelDen u ζ = (1 - a) ^ 2 + (u 0 : ℂ) ^ 2 * q := rfl
  have hdS : S * kernelDen u ζ = 1 - a := by
    rw [hden]; linear_combination (1 - a) * hS' + (u 0 : ℂ) * q * hV'
  have hdV : V * kernelDen u ζ = -(u 0 : ℂ) := by
    rw [hden]; linear_combination (1 - a) * hV' - (u 0 : ℂ) * hS'
  have hd : kernelDen u ζ ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hdS
    have : a = 1 := by linear_combination hdS
    rw [this, norm_one] at ha; exact lt_irrefl _ ha
  refine ⟨hd, ?_, ?_⟩
  · rw [← hdS, mul_div_cancel_right₀ _ hd]; exact hS.hasSum
  · rw [← hdV, mul_div_cancel_right₀ _ hd]; exact hV.hasSum

/-- **The coefficients in `u` are majorized**: for `wⱼ ≥ |ζⱼ|` and `W ≥ |ζ|`, the coefficients
of `Sₖ(·, ζ)` and `W Vₖ(·, ζ)` are bounded by those of `(W X₀ + ∑ⱼ wⱼ Xⱼ)ᵏ`. -/
theorem polyMajorizes_kernel {ζ : Fin n → ℂ} {W : ℝ} {w : Fin n → ℝ}
    (hW : cNormTwo ζ ≤ W) (hw : ∀ j, ‖ζ j‖ ≤ w j) (k : ℕ) :
    PolyMajorizes (kernelMapAt ζ (kernelScalar n k))
        ((C W * X 0 + ∑ j : Fin n, C (w j) * X j.succ) ^ k) ∧
      PolyMajorizes (C (W : ℂ) * kernelMapAt ζ (kernelVector n k))
        ((C W * X 0 + ∑ j : Fin n, C (w j) * X j.succ) ^ k) := by
  set L : MvPolynomial (Fin (n + 1)) ℝ := C W * X 0 + ∑ j : Fin n, C (w j) * X j.succ
  have hW0 : 0 ≤ W := (cNormTwo_nonneg ζ).trans hW
  have hA : PolyMajorizes (∑ j : Fin n, C (ζ j) * X j.succ : MvPolynomial (Fin (n + 1)) ℂ)
      (∑ j : Fin n, C (w j) * X j.succ) :=
    PolyMajorizes.sum _ fun j _ => (PolyMajorizes.const (hw j)).mul (PolyMajorizes.var _)
  -- `∑ⱼ ζⱼ² = q' W` with `|q'| ≤ W`
  obtain ⟨q', hq', hq'W⟩ : ∃ q' : ℂ, (∑ j, ζ j ^ 2) = q' * W ∧ ‖q'‖ ≤ W := by
    rcases hW0.eq_or_lt with h0 | hpos
    · refine ⟨0, ?_, by simp [← h0]⟩
      have hN : cNormTwo ζ = 0 := le_antisymm (h0 ▸ hW) (cNormTwo_nonneg ζ)
      have hz : ∀ j, ζ j = 0 := fun j => norm_eq_zero.1 (le_antisymm
        ((norm_le_cNormTwo ζ j).trans hN.le) (norm_nonneg _))
      simp [hz]
    · have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      refine ⟨(∑ j, ζ j ^ 2) / W, (div_mul_cancel₀ _ hWc).symm, ?_⟩
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_le_iff₀ hpos]
      calc ‖∑ j, ζ j ^ 2‖ ≤ cNormTwo ζ ^ 2 := norm_sum_sq_le ζ
        _ ≤ W * W := by nlinarith [cNormTwo_nonneg ζ]
  induction k with
  | zero =>
    have h1 : ∀ d, (0 : ℝ) ≤ (1 : MvPolynomial (Fin (n + 1)) ℝ).coeff d := fun d => by
      classical
      rw [coeff_one]; split_ifs <;> norm_num
    refine ⟨by simpa [kernelScalar_zero] using PolyMajorizes.one, fun d => ?_⟩
    simpa [kernelVector_zero] using h1 d
  | succ k ih =>
    obtain ⟨hS, hV⟩ := ih
    have hSucc : kernelMapAt ζ (kernelScalar n (k + 1)) =
        (∑ j : Fin n, C (ζ j) * X j.succ) * kernelMapAt ζ (kernelScalar n k) +
          (C q' * X 0) * (C (W : ℂ) * kernelMapAt ζ (kernelVector n k)) := by
      rw [kernelScalar_succ, map_add, map_mul, map_mul, map_mul, kernelMapAt_kernelInner,
        kernelMapAt_kernelSq, hq']
      simp only [kernelMapAt, map_X, C_mul]
      ring
    have hVucc : C (W : ℂ) * kernelMapAt ζ (kernelVector n (k + 1)) =
        (∑ j : Fin n, C (ζ j) * X j.succ) * (C (W : ℂ) * kernelMapAt ζ (kernelVector n k)) -
          (C (W : ℂ) * X 0) * kernelMapAt ζ (kernelScalar n k) := by
      rw [kernelVector_succ, map_sub, map_mul, map_mul, kernelMapAt_kernelInner]
      simp only [kernelMapAt, map_X]
      ring
    have hq0 : PolyMajorizes (C q' * X 0 : MvPolynomial (Fin (n + 1)) ℂ) (C W * X 0) :=
      (PolyMajorizes.const hq'W).mul (PolyMajorizes.var _)
    have hW0' : PolyMajorizes (C (W : ℂ) * X 0 : MvPolynomial (Fin (n + 1)) ℂ) (C W * X 0) :=
      (PolyMajorizes.const (by simp [abs_of_nonneg hW0])).mul (PolyMajorizes.var _)
    have hL : L ^ (k + 1) = (∑ j : Fin n, C (w j) * X j.succ) * L ^ k + C W * X 0 * L ^ k := by
      rw [pow_succ]; simp only [L]; ring
    refine ⟨?_, ?_⟩
    · rw [hSucc, hL]; exact (hA.mul hS).add (hq0.mul hV)
    · rw [hVucc, hL]; exact (hA.mul hV).sub (hW0'.mul hS)

/-- **The vector coefficients**: `ζⱼ Vₖ(·, ζ)` is majorized by `(W X₀ + ∑ⱼ wⱼ Xⱼ)ᵏ` too. -/
theorem polyMajorizes_kernelVector_mul {ζ : Fin n → ℂ} {W : ℝ} {w : Fin n → ℝ}
    (hW : cNormTwo ζ ≤ W) (hw : ∀ j, ‖ζ j‖ ≤ w j) (k : ℕ) (j : Fin n) :
    PolyMajorizes (C (ζ j) * kernelMapAt ζ (kernelVector n k))
      ((C W * X 0 + ∑ j : Fin n, C (w j) * X j.succ) ^ k) := by
  have hV := (polyMajorizes_kernel hW hw k).2
  have hW0 : 0 ≤ W := (cNormTwo_nonneg ζ).trans hW
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℂ, ζ j = c * W ∧ ‖c‖ ≤ 1 := by
    rcases hW0.eq_or_lt with h0 | hpos
    · refine ⟨0, ?_, by simp⟩
      have := (norm_le_cNormTwo ζ j).trans hW
      rw [← h0] at this
      simpa using norm_eq_zero.1 (le_antisymm this (norm_nonneg _))
    · have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      refine ⟨ζ j / W, (div_mul_cancel₀ _ hWc).symm, ?_⟩
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_le_one hpos]
      exact (norm_le_cNormTwo ζ j).trans hW
  have h := (PolyMajorizes.const (σ := Fin (n + 1)) hc1).mul hV
  rw [C_1, one_mul, ← mul_assoc, ← C_mul, ← hc] at h
  exact h

end ClassicalAnalysis
