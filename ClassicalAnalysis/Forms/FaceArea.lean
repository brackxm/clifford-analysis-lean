/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.CubeDivergence

/-!
# The area element of a face

Plan item 7, stage 1: the normal
`Nⱼ = (−1)ʲ det (Dτ without row j)` of a singular `n`-cube `τ` of `ℝ^{n+1}` (`faceNormal`,
`ClassicalAnalysis/Forms/CubeDivergence.lean`) is orthogonal to the face and its length is the area
element `√det(DτᵀDτ)`, so the flux `∫_{Iⁿ} ∑ⱼ Nⱼ Vⱼ(τ u) du` through a face is `∫ ⟨V, ν⟩ dσ`.

* `crossNormal A`, the generalized cross product of the `n` columns of an `(n + 1) × n` matrix;
  `det_cons_eq_sum_crossNormal` — `det [w | A] = ⟨w, N⟩` (Laplace along the first column);
* `sum_mul_crossNormal_eq_zero` — `N` is orthogonal to every column of `A`;
* `sum_crossNormal_sq` — **`|N|² = det(AᵀA)`**, the case of Cauchy–Binet needed here, from
  `det(MᵀM) = det(M)²` for `M = [w | A]`, `w` orthogonal to the columns (`w = N`, or a nonzero
  vector of `ker Aᵀ` when `N = 0`);
* `faceNormal_eq_crossNormal`, `sum_faceNormal_mul_fderiv_eq_zero`, `sum_faceNormal_sq` — for a
  face: `N ⊥ ∂ₖτ` and `|N|² = det (⟨∂ₖτ, ∂ₗτ⟩)ₖₗ`, so `faceArea τ u = √det(DτᵀDτ) = |N(u)|`
  (`faceArea_eq_sqrt_sum_faceNormal_sq`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace ClassicalAnalysis

variable {n : ℕ}

/-- **The generalized cross product** of the `n` columns of an `(n + 1) × n` matrix `A`:
`Nⱼ = (−1)ʲ det (A without row j)`. -/
def crossNormal (A : Matrix (Fin (n + 1)) (Fin n) ℝ) (j : Fin (n + 1)) : ℝ :=
  (-1) ^ (j : ℕ) * (A.submatrix j.succAbove id).det

/-- `det [w | A] = ⟨w, N⟩`, Laplace's expansion along the first column. -/
theorem det_cons_eq_sum_crossNormal (A : Matrix (Fin (n + 1)) (Fin n) ℝ) (w : Fin (n + 1) → ℝ) :
    (Matrix.of fun r => (Fin.cons (w r) (A r) : Fin (n + 1) → ℝ)).det =
      ∑ r, w r * crossNormal A r := by
  rw [det_succ_column_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h : (Matrix.of fun r => (Fin.cons (w r) (A r) : Fin (n + 1) → ℝ)).submatrix r.succAbove
      Fin.succ = A.submatrix r.succAbove id := by
    ext k l; simp
  rw [h, crossNormal]
  simp only [of_apply, Fin.cons_zero]
  ring

/-- **The cross product is orthogonal to every column**: `∑ᵣ A_{rk} Nᵣ = 0`. -/
theorem sum_mul_crossNormal_eq_zero (A : Matrix (Fin (n + 1)) (Fin n) ℝ) (k : Fin n) :
    ∑ r, A r k * crossNormal A r = 0 := by
  rw [← det_cons_eq_sum_crossNormal A fun r => A r k]
  exact det_zero_of_column_eq (Fin.succ_ne_zero k).symm fun r => by simp

/-- For `w` orthogonal to the columns of `A`, `⟨w, N⟩² = |w|² det(AᵀA)`. -/
theorem sum_mul_crossNormal_sq {A : Matrix (Fin (n + 1)) (Fin n) ℝ} {w : Fin (n + 1) → ℝ}
    (hw : ∀ l, ∑ r, w r * A r l = 0) :
    (∑ r, w r * crossNormal A r) ^ 2 = (∑ r, w r ^ 2) * (Aᵀ * A).det := by
  set M := Matrix.of fun r => (Fin.cons (w r) (A r) : Fin (n + 1) → ℝ)
  have hM : (Mᵀ * M).det = M.det ^ 2 := by rw [det_mul, det_transpose, sq]
  rw [← det_cons_eq_sum_crossNormal, ← hM, det_succ_row_zero, Fin.sum_univ_succ]
  have h0 : ∀ d : Fin n, (Mᵀ * M) 0 d.succ = 0 := fun d => by
    show ∑ r, M r 0 * M r d.succ = 0
    simpa [M] using hw d
  simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have h1 : (Mᵀ * M) 0 0 = ∑ r, w r ^ 2 := by
    show ∑ r, M r 0 * M r 0 = _
    simp [M, sq]
  have h2 : (Mᵀ * M).submatrix Fin.succ (Fin.succAbove 0) = Aᵀ * A := by
    ext c d
    rw [submatrix_apply]
    show ∑ r, M r c.succ * M r (Fin.succAbove 0 d) = ∑ r, A r c * A r d
    simp [M]
  rw [h1, h2]
  simp

/-- **The length of the cross product**: `|N|² = det(AᵀA)`, the Gram determinant of the
columns. -/
theorem sum_crossNormal_sq (A : Matrix (Fin (n + 1)) (Fin n) ℝ) :
    ∑ r, crossNormal A r ^ 2 = (Aᵀ * A).det := by
  set S := ∑ r, crossNormal A r ^ 2
  have hN : ∀ l, ∑ r, crossNormal A r * A r l = 0 := fun l => by
    simp_rw [mul_comm (crossNormal A _)]
    exact sum_mul_crossNormal_eq_zero A l
  have h := sum_mul_crossNormal_sq hN
  simp only [← sq] at h
  by_cases hS : S = 0
  · rw [hS]
    have hz : ∀ r, crossNormal A r = 0 := fun r => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg (crossNormal A r)).1 hS r
        (mem_univ r)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hlt : Module.finrank ℝ (Fin n → ℝ) < Module.finrank ℝ (Fin (n + 1) → ℝ) := by simp
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.toLin' Aᵀ) hlt)
    have hwA : ∀ l, ∑ r, w r * A r l = 0 := fun l => by
      have := congrFun (LinearMap.mem_ker.1 hw) l
      simpa [Matrix.toLin'_apply, mulVec, dotProduct, mul_comm] using this
    have h' := sum_mul_crossNormal_sq hwA
    simp only [hz, mul_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h'
    have hw2 : ∑ r, w r ^ 2 ≠ 0 := fun h0 => hw0 <| funext fun r => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg (w r)).1 h0 r (mem_univ r)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have := mul_eq_zero.1 h'.symm
    rcases this with h1 | h1
    · exact absurd h1 hw2
    · exact h1.symm
  · have h' : S * S = S * (Aᵀ * A).det := by rw [← sq, h]
    exact mul_left_cancel₀ hS h'

/-! ## Faces -/

/-- The Jacobian matrix `(∂ₖτ)_r` of a singular `n`-cube of `ℝ^{n+1}`. -/
def faceJacobian (τ : (Fin n → ℝ) → Fin (n + 1) → ℝ) (u : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun r k => fderiv ℝ τ u (Pi.single k 1) r

theorem faceNormal_eq_crossNormal (τ : (Fin n → ℝ) → Fin (n + 1) → ℝ) (u : Fin n → ℝ)
    (j : Fin (n + 1)) : faceNormal τ u j = crossNormal (faceJacobian τ u) j := by
  rw [faceNormal, crossNormal, ← det_transpose]
  rfl

/-- **The normal is orthogonal to the face**: `⟨N, ∂ₖτ⟩ = 0`. -/
theorem sum_faceNormal_mul_fderiv_eq_zero (τ : (Fin n → ℝ) → Fin (n + 1) → ℝ) (u : Fin n → ℝ)
    (k : Fin n) : ∑ j, faceNormal τ u j * fderiv ℝ τ u (Pi.single k 1) j = 0 := by
  simp_rw [faceNormal_eq_crossNormal, mul_comm (crossNormal _ _)]
  exact sum_mul_crossNormal_eq_zero (faceJacobian τ u) k

/-- **The area element of a face**: `|N|² = det(⟨∂ₖτ, ∂ₗτ⟩)ₖₗ = det(DτᵀDτ)`. -/
theorem sum_faceNormal_sq (τ : (Fin n → ℝ) → Fin (n + 1) → ℝ) (u : Fin n → ℝ) :
    ∑ j, faceNormal τ u j ^ 2 =
      (Matrix.of fun k l => ∑ r, fderiv ℝ τ u (Pi.single k 1) r *
        fderiv ℝ τ u (Pi.single l 1) r).det := by
  simp_rw [faceNormal_eq_crossNormal]
  rw [sum_crossNormal_sq]
  rfl

/-- **The area element** `√det(DτᵀDτ)` of a singular `n`-cube of `ℝ^{n+1}`. -/
def faceArea (τ : (Fin n → ℝ) → Fin (n + 1) → ℝ) (u : Fin n → ℝ) : ℝ :=
  √(Matrix.of fun k l => ∑ r, fderiv ℝ τ u (Pi.single k 1) r *
    fderiv ℝ τ u (Pi.single l 1) r).det

/-- The area element is the Euclidean length of the normal, `faceArea = |N|`. -/
theorem faceArea_eq_sqrt_sum_faceNormal_sq (τ : (Fin n → ℝ) → Fin (n + 1) → ℝ)
    (u : Fin n → ℝ) : faceArea τ u = √(∑ j, faceNormal τ u j ^ 2) := by
  rw [faceArea, sum_faceNormal_sq]

end ClassicalAnalysis
