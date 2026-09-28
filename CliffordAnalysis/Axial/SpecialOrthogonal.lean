/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Axial.Domain

/-!
# Invariance under `SO(n)` already gives axial symmetry, for `n ≠ 1`

`Axial/Domain.lean` proves that the sets invariant under `O(n)` acting on `x` are the
axially symmetric ones.  This file shows that the rotations suffice.

## Main results

* `specialOrthogonalInvariant_iff_axiallySymmetric` — for `n ≠ 1`, a set `Ω ⊆ ℝ × ℝⁿ` invariant
  under `(x₀, x) ↦ (x₀, A x)` for every `A ∈ SO(n)` (`SpecialOrthogonalInvariant`) is axially
  symmetric: `SO(n)` is transitive on each sphere `|x| = r`
  (`exists_specialOrthogonal_linearSubstMap_eq`).  The reflection of
  `exists_orthogonal_linearSubstMap_eq` is followed by a second reflection, in a hyperplane
  through the target, when its determinant is `−1`; for `n ≥ 2` that hyperplane exists, for
  `n = 0` every `A` has determinant `1`.
* `exists_isOpen_axialDomain_eq_iff_specialOrthogonal` — hence, for `n ≠ 1`, the open sets
  `axialDomain n U`, `U` open, are exactly the open `SO(n)`-invariant sets.
* `exists_specialOrthogonalInvariant_not_axiallySymmetric` — **for `n = 1` this fails**:
  `SO(1) = {1}`, so the open half-space `{(x₀, x) : x > 0}` is `SO(1)`-invariant but not axially
  symmetric.

See the reference key in the repository README.
-/

open scoped BigOperators

namespace CliffordAnalysis

variable {n : ℕ}

/-- **Invariance under the special orthogonal group of `x`**: `(x₀, x) ∈ Ω` implies
`(x₀, A x) ∈ Ω` for every `A ∈ O(n)` with `det A = 1`. -/
def SpecialOrthogonalInvariant (Ω : Set (ℝ × EuclideanPoint n)) : Prop :=
  ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 → ∀ p ∈ Ω,
    (p.1, linearSubstMap (orthogonalMatrix A) p.2) ∈ Ω

/-- `O(n)`-invariance implies `SO(n)`-invariance. -/
theorem OrthogonalInvariant.specialOrthogonalInvariant {Ω : Set (ℝ × EuclideanPoint n)}
    (h : OrthogonalInvariant Ω) : SpecialOrthogonalInvariant Ω :=
  fun A _ => h A

/-- An orthogonal matrix has determinant `±1`. -/
theorem det_orthogonalGroup_eq_one_or (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (A : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨ (A : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 A.2)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact mul_self_eq_one_iff.1 h

/-- **A reflection has determinant `−1`**: `det (1 − 2 w wᵀ) = 1 − 2 |w|²`. -/
theorem det_reflectionOrthogonal {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) :
    ((reflectionOrthogonal hw : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h : ((reflectionOrthogonal hw : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) =
        1 + Matrix.replicateCol Unit ((-2 : ℝ) • w) * Matrix.replicateRow Unit w := by
    ext j k
    simp [reflectionOrthogonal, reflectionMatrix, Matrix.one_apply, Matrix.mul_apply]
    ring
  rw [h, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, ← sq, hw]
  norm_num

/-- For `n ≥ 2` every `y ∈ ℝⁿ` lies in a hyperplane `w^⊥`, `w` a unit vector. -/
theorem exists_unit_orthogonal (hn : 2 ≤ n) (y : EuclideanPoint n) :
    ∃ w : Fin n → ℝ, ∑ k, w k ^ 2 = 1 ∧ ∑ k, w k * y k = 0 := by
  classical
  set i : Fin n := ⟨0, by omega⟩
  set j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  by_cases hy : y i = 0 ∧ y j = 0
  · refine ⟨Pi.single i 1, by simp [Pi.single_apply, ite_pow], ?_⟩
    simp [Pi.single_apply, hy.1]
  set N : ℝ := y i ^ 2 + y j ^ 2
  have hN : 0 < N := by
    rcases not_and_or.1 hy with h | h
    · exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  set c : ℝ := (Real.sqrt N)⁻¹
  refine ⟨c • (y j • Pi.single i 1 - y i • Pi.single j 1), ?_, ?_⟩
  · have hc : c ^ 2 * N = 1 := by
      rw [inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
    simp [mul_pow, sub_sq, ite_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', hij.symm, ← Finset.mul_sum]
    linear_combination hc
  · simp [Pi.single_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring

/-- A reflection in `w^⊥` fixes the points of `w^⊥`. -/
theorem linearSubstMap_reflectionMatrix_of_orthogonal {w y : EuclideanPoint n}
    (hwy : ∑ k, w k * y k = 0) : linearSubstMap (reflectionMatrix w) y = y := by
  funext j
  rw [linearSubstMap_apply]
  simp only [reflectionMatrix, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum, hwy, mul_zero,
    sub_zero]

/-- **`SO(n)` is transitive on the spheres `|x| = r`**, `n ≠ 1`: for `|x|² = |y|²` some
`A ∈ O(n)` with `det A = 1` maps `x` to `y`. -/
theorem exists_specialOrthogonal_linearSubstMap_eq (hn : n ≠ 1) {x y : EuclideanPoint n}
    (hxy : euclideanSqNorm x = euclideanSqNorm y) :
    ∃ A : Matrix.orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 ∧
      linearSubstMap (orthogonalMatrix A) x = y := by
  obtain ⟨A, hA⟩ := exists_orthogonal_linearSubstMap_eq hxy
  rcases det_orthogonalGroup_eq_one_or A with hdet | hdet
  · exact ⟨A, hdet, hA⟩
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : n = 0 := by omega
    exact absurd (hdet.symm.trans (Matrix.det_isEmpty)) (by norm_num)
  obtain ⟨w, hw, hwy⟩ := exists_unit_orthogonal hn2 y
  refine ⟨reflectionOrthogonal hw * A, ?_, ?_⟩
  · rw [Submonoid.coe_mul, Matrix.det_mul, det_reflectionOrthogonal, hdet]
    norm_num
  · rw [orthogonalMatrix_mul, linearSubstMap_matrixMul, hA, orthogonalMatrix_reflectionOrthogonal,
      linearSubstMap_reflectionMatrix_of_orthogonal hwy]

/-- **Invariance under `SO(n)` is axial symmetry**, for `n ≠ 1`. -/
theorem specialOrthogonalInvariant_iff_axiallySymmetric (hn : n ≠ 1)
    {Ω : Set (ℝ × EuclideanPoint n)} : SpecialOrthogonalInvariant Ω ↔ AxiallySymmetric Ω := by
  refine ⟨fun h u x y hxy hx => ?_, fun h =>
    (orthogonalInvariant_iff_axiallySymmetric.2 h).specialOrthogonalInvariant⟩
  obtain ⟨A, hdet, hA⟩ := exists_specialOrthogonal_linearSubstMap_eq hn hxy
  simpa [hA] using h A hdet (u, x) hx

/-- **The open sets `axialDomain n U`, `U` open, are exactly the open `SO(n)`-invariant sets of
`ℝ × ℝⁿ`**, for `n ≠ 1`. -/
theorem exists_isOpen_axialDomain_eq_iff_specialOrthogonal (hn : n ≠ 1)
    {Ω : Set (ℝ × EuclideanPoint n)} :
    (∃ U : Set (ℝ × ℝ), IsOpen U ∧ axialDomain n U = Ω) ↔
      IsOpen Ω ∧ SpecialOrthogonalInvariant Ω := by
  rw [exists_isOpen_axialDomain_eq_iff, specialOrthogonalInvariant_iff_axiallySymmetric hn,
    orthogonalInvariant_iff_axiallySymmetric]

/-- **For `n = 1`, `SO(n)`-invariance does not give axial symmetry**: `SO(1) = {1}`, and the
open half-space `{(x₀, x) : x > 0}` is invariant but contains `(0, 1)` and not `(0, −1)`. -/
theorem exists_specialOrthogonalInvariant_not_axiallySymmetric :
    ∃ Ω : Set (ℝ × EuclideanPoint 1), IsOpen Ω ∧ SpecialOrthogonalInvariant Ω ∧
      ¬ AxiallySymmetric Ω := by
  refine ⟨{p | 0 < p.2 0}, isOpen_lt continuous_const ((continuous_apply 0).comp continuous_snd),
    fun A hA p hp => ?_, fun h => ?_⟩
  · have hA0 : (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by rwa [Matrix.det_unique] at hA
    change 0 < linearSubstMap (orthogonalMatrix A) p.2 0
    rw [linearSubstMap_apply, Fin.sum_univ_one]
    simpa [orthogonalMatrix, hA0] using hp
  · have := h 0 (fun _ => 1) (fun _ => -1) (by simp [euclideanNormSq]) (by simp)
    norm_num at this

end CliffordAnalysis
