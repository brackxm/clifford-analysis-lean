/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Spin.SpinFour
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# `Sp(1) ≅ SU(2)`: `Spin(3) ≅ SU(2)` and `Spin(4) ≅ SU(2) × SU(2)`

[DSS92, 0.4.4, p. 34]: `Spin(3) ≅ S³ ≅ {[[z, w], [−w̄, z̄]] : |z|² + |w|² = 1}`. The real algebra
map `ℍ → ℂ(2)`, `a + bi + cj + dk ↦ [[a + bi, c + di], [−c + di, a − bi]]`
(`quaternionToComplexMatrix`, `Euclidean/QuaternionMatrix.lean`), is injective
(`quaternionToComplexMatrix_injective`), carries conjugation to the conjugate transpose
(`quaternionToComplexMatrix_star`) and the squared norm to
the determinant (`det_quaternionToComplexMatrix`), and maps the unit quaternions onto `SU(2)`
(`unitaryQuaternionEquiv`): a unitary matrix of determinant `1` has `A⁻¹ = adj A`, so it is
`[[z, w], [−w̄, z̄]]`. With `Spherical/Spin/SpinThree.lean` and `Spherical/Spin/SpinFour.lean`,
`Spin(3) ≅ SU(2)` (`spinThreeSUEquiv`) and `Spin(4) ≅ SU(2) × SU(2)` (`spinFourSUEquiv`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Quaternion Matrix

namespace CliffordAnalysis

/-- **The determinant is the squared norm.** -/
theorem det_quaternionToComplexMatrix (q : Quaternion ℝ) :
    (quaternionToComplexMatrix q).det = ((Quaternion.normSq q : ℝ) : ℂ) := by
  rw [quaternionToComplexMatrix_apply, det_fin_two_of]
  apply Complex.ext <;> simp [Quaternion.normSq_def', sq] <;> ring

theorem quaternionToComplexMatrix_mem_specialUnitaryGroup {q : Quaternion ℝ}
    (hq : q ∈ unitary (Quaternion ℝ)) :
    quaternionToComplexMatrix q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨?_, ?_⟩
  · show quaternionToComplexMatrix q ∈ Matrix.unitaryGroup (Fin 2) ℂ
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, ← quaternionToComplexMatrix_star,
      ← map_mul, (Unitary.mem_iff.mp hq).2, map_one]
  · change (quaternionToComplexMatrix q).det = 1
    have h := congrArg (fun a : Quaternion ℝ => a.re) (Unitary.mem_iff.mp hq).1
    rw [Quaternion.star_mul_self] at h
    have h1 : Quaternion.normSq q = 1 := by simpa using h
    rw [det_quaternionToComplexMatrix, h1, Complex.ofReal_one]

/-- **`SU(2)` consists of the images of the unit quaternions**: a unitary `A` of determinant `1` has
`Aᴴ = A⁻¹ = adj A`, so it is `[[z, w], [−w̄, z̄]]`. -/
theorem exists_quaternionToComplexMatrix_eq {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ q ∈ unitary (Quaternion ℝ), quaternionToComplexMatrix q = A := by
  obtain ⟨hU, hdet⟩ := hA
  have hdet' : A.det = 1 := hdet
  have hAA : A * Aᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hU)
  have hadj : Aᴴ = adjugate A := by
    rw [← Matrix.inv_eq_right_inv hAA, Matrix.inv_def, hdet', Ring.inverse_one, one_smul]
  have h00 := congrFun (congrFun hadj 0) 0
  have h10 := congrFun (congrFun hadj 1) 0
  rw [adjugate_fin_two] at h00 h10
  simp only [conjTranspose_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one] at h00 h10
  set q : Quaternion ℝ := ⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩
  have hq : quaternionToComplexMatrix q = A := by
    have h10' : A 1 0 = -star (A 0 1) := by rw [h10, neg_neg]
    rw [Matrix.eta_fin_two A, quaternionToComplexMatrix_apply, ← h00, h10']
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [q]
  refine ⟨q, Unitary.mem_iff.mpr ⟨quaternionToComplexMatrix_injective ?_,
    quaternionToComplexMatrix_injective ?_⟩, hq⟩
  · rw [map_mul, quaternionToComplexMatrix_star, hq, map_one, ← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  · rw [map_mul, quaternionToComplexMatrix_star, hq, map_one, ← star_eq_conjTranspose]
    exact hAA

/-- The unit quaternions into `SU(2)`. -/
def unitaryQuaternionHom : unitary (Quaternion ℝ) →* Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ((quaternionToComplexMatrix.toMonoidHom).comp (unitary (Quaternion ℝ)).subtype).codRestrict _
    fun q => quaternionToComplexMatrix_mem_specialUnitaryGroup q.2

theorem unitaryQuaternionHom_bijective : Function.Bijective unitaryQuaternionHom := by
  refine ⟨fun p q h => Subtype.ext (quaternionToComplexMatrix_injective
    (congrArg Subtype.val h)), fun A => ?_⟩
  obtain ⟨q, hq, hqA⟩ := exists_quaternionToComplexMatrix_eq A.2
  exact ⟨⟨q, hq⟩, Subtype.ext hqA⟩

/-- **`Sp(1) ≅ SU(2)`** [DSS92, 0.4.4, p. 34]: the unit quaternions are the matrices
`[[z, w], [−w̄, z̄]]`, `|z|² + |w|² = 1`. -/
def unitaryQuaternionEquiv : unitary (Quaternion ℝ) ≃* Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  MulEquiv.ofBijective unitaryQuaternionHom unitaryQuaternionHom_bijective

/-- **`Spin(3) ≅ SU(2)`** [DSS92, 0.4.4, p. 34]. -/
def spinThreeSUEquiv :
    spinGroup (euclideanQuadraticForm 3) ≃* Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  spinThreeEquiv.trans unitaryQuaternionEquiv

/-- **`Spin(4) ≅ SU(2) × SU(2)`** [DSS92, 0.5.3, p. 41]. -/
def spinFourSUEquiv : spinGroup (euclideanQuadraticForm 4) ≃*
    Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  spinFourEquiv.trans (MulEquiv.prodCongr unitaryQuaternionEquiv unitaryQuaternionEquiv)

end CliffordAnalysis
