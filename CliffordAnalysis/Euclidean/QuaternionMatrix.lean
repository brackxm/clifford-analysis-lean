/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.Ideals
public import CliffordAnalysis.Euclidean.Basis
public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.CliffordAlgebra.Star
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# `Cl_{0,4} ≅ ℍ(2)`

[DSS92, 0.5.2, p. 40]: the Clifford algebra of `ℝ⁴` is the algebra of `2 × 2` matrices over the
quaternions (`cliffordQuaternionMatrixEquiv`), and its conjugation is the conjugate transpose
`[[q₁, q₂], [q₃, q₄]] ↦ [[q̄₁, q̄₃], [q̄₂, q̄₄]]` (`cliffordQuaternionMatrixEquiv_star`).

The real algebra map `ℍ → ℂ(2)`, `a + bi + cj + dk ↦ [[a + bi, c + di], [−c + di, a − bi]]`
(`quaternionToComplexMatrix`) [DSS92, 0.4.4, p. 34], is injective and carries the conjugation to the
conjugate transpose (`quaternionToComplexMatrix_injective`, `quaternionToComplexMatrix_star`).

The generators go to the skew-Hermitian matrices `diag(i, −i)`, `diag(j, −j)`, `diag(k, −k)` and
`[[0, 1], [−1, 0]]`, which anticommute and square to `−1` (`quaternionMatrixVector_mul_self`), so
the universal property gives an algebra map; it is injective because `Cl_{0,4}` is simple
(`isSimpleRing_of_even`), hence bijective, both sides having dimension `16`. The source instead
writes `R_{0,4} ≅ ℍ ⊗ span{1, e₁₂₃, e₄, e₄e₁₂₃} ≅ ℍ ⊗ ℝ(2)`; the isomorphism is not unique, and this
one is chosen for its generators.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

namespace CliffordAnalysis

/-- The four anticommuting skew-Hermitian quaternionic `2 × 2` matrices of square `−1`:
`diag(i, −i)`, `diag(j, −j)`, `diag(k, −k)` and `[[0, 1], [−1, 0]]`. -/
def quaternionMatrixGen : Fin 4 → Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
  ![!![⟨0, 1, 0, 0⟩, 0; 0, ⟨0, -1, 0, 0⟩], !![⟨0, 0, 1, 0⟩, 0; 0, ⟨0, 0, -1, 0⟩],
    !![⟨0, 0, 0, 1⟩, 0; 0, ⟨0, 0, 0, -1⟩], !![0, 1; -1, 0]]

/-- `v ↦ ∑ vᵢ gᵢ`. -/
def quaternionMatrixVector : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
  Fintype.linearCombination ℝ quaternionMatrixGen

theorem quaternionMatrixVector_mul_self (v : Fin 4 → ℝ) :
    quaternionMatrixVector v * quaternionMatrixVector v =
      algebraMap ℝ _ (euclideanQuadraticForm 4 v) := by
  rw [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply]
  simp only [quaternionMatrixVector, Fintype.linearCombination_apply, Fin.sum_univ_four,
    quaternionMatrixGen]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply] <;> ring

/-- `Cl_{0,4} → ℍ(2)`, `eᵢ ↦ gᵢ`. -/
def cliffordQuaternionMatrixHom :
    EuclideanCliffordAlgebra 4 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
  CliffordAlgebra.lift (euclideanQuadraticForm 4) ⟨quaternionMatrixVector, quaternionMatrixVector_mul_self⟩

theorem cliffordQuaternionMatrixHom_ι (v : Fin 4 → ℝ) :
    cliffordQuaternionMatrixHom (ι (euclideanQuadraticForm 4) v) = quaternionMatrixVector v :=
  CliffordAlgebra.lift_ι_apply _ _ _

/-- `dim ℍ(2) = 16 = dim Cl_{0,4}`. -/
theorem finrank_quaternionMatrix :
    Module.finrank ℝ (Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) = 16 := by
  rw [Module.finrank_matrix, Quaternion.finrank_eq_four]
  simp

/-- The map is injective, `Cl_{0,4}` being simple (`isSimpleRing_of_even`), hence bijective. -/
theorem cliffordQuaternionMatrixHom_bijective : Function.Bijective cliffordQuaternionMatrixHom := by
  have := isSimpleRing_of_even (n := 4) (by decide)
  have hinj : Function.Injective cliffordQuaternionMatrixHom :=
    RingHom.injective cliffordQuaternionMatrixHom.toRingHom
  refine ⟨hinj, ?_⟩
  have hd : Module.finrank ℝ (EuclideanCliffordAlgebra 4) =
      Module.finrank ℝ (Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) := by
    rw [finrank_euclideanCliffordAlgebra, finrank_quaternionMatrix]
    norm_num
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := cliffordQuaternionMatrixHom.toLinearMap)).mp hinj

/-- **`Cl_{0,4} ≅ ℍ(2)`** [DSS92, 0.5.2, p. 40]: the real Clifford algebra of `ℝ⁴` is the algebra of
`2 × 2` quaternionic matrices. -/
def cliffordQuaternionMatrixEquiv :
    EuclideanCliffordAlgebra 4 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
  AlgEquiv.ofBijective cliffordQuaternionMatrixHom cliffordQuaternionMatrixHom_bijective

/-- **The conjugation of `Cl_{0,4}` is the conjugate transpose** [DSS92, 0.5.2, p. 40]: both are
anti-involutions, and they agree on the generators, whose images are skew-Hermitian. -/
theorem cliffordQuaternionMatrixEquiv_star (a : EuclideanCliffordAlgebra 4) :
    cliffordQuaternionMatrixEquiv (star a) = star (cliffordQuaternionMatrixEquiv a) := by
  change cliffordQuaternionMatrixHom (star a) = star (cliffordQuaternionMatrixHom a)
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [CliffordAlgebra.star_algebraMap, AlgHom.commutes]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> ext <;> simp [Matrix.star_apply, Matrix.algebraMap_matrix_apply]
  | ι v =>
    rw [CliffordAlgebra.star_def, involute_ι, reverse.map_neg, reverse_ι, map_neg,
      cliffordQuaternionMatrixHom_ι]
    simp only [quaternionMatrixVector, Fintype.linearCombination_apply, Fin.sum_univ_four,
      quaternionMatrixGen]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> ext <;> simp [Matrix.star_apply]
  | mul a b ha hb =>
    rw [star_mul, map_mul, map_mul, ha, hb, star_mul]
  | add a b ha hb =>
    rw [star_add, map_add, map_add, ha, hb, star_add]

section ComplexMatrix

open Quaternion Matrix

/-- `ℍ → ℂ(2)`, `a + bi + cj + dk ↦ [[a + bi, c + di], [−c + di, a − bi]]`. -/
def quaternionToComplexMatrix : Quaternion ℝ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
  map_mul' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
  map_add' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring
  commutes' r := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.algebraMap_matrix_apply]

theorem quaternionToComplexMatrix_apply (q : Quaternion ℝ) :
    quaternionToComplexMatrix q =
      !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩] :=
  rfl

theorem quaternionToComplexMatrix_injective : Function.Injective quaternionToComplexMatrix := by
  intro p q h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp only [quaternionToComplexMatrix_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, Complex.mk.injEq] at h00 h01
  ext
  · exact h00.1
  · exact h00.2
  · exact h01.1
  · exact h01.2

/-- **The conjugation is the conjugate transpose.** -/
theorem quaternionToComplexMatrix_star (q : Quaternion ℝ) :
    quaternionToComplexMatrix (star q) = (quaternionToComplexMatrix q)ᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quaternionToComplexMatrix_apply, conjTranspose_apply]

end ComplexMatrix

end CliffordAnalysis
