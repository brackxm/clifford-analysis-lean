/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.Harmonic
public import CliffordAnalysis.Euclidean.Quaternion
public import Mathlib.Analysis.Quaternion

/-!
# The quaternionic Fueter operator as the case `n = 2`

[Del07, Remark 4]: in `ℝ³` the Riesz system is the equation `∂F = 0` for the Fueter
operator `∂ = ∂_{x₀} + i ∂_{x₁} + j ∂_{x₂}` on `ℍ`-valued functions. Here it is the case `n = 2` of
the smooth CK operator `∂₀ + e₁ ∂₁ + e₂ ∂₂`: through `Cl_{0,2} ≅ ℍ`, `e₁ ↦ i`, `e₂ ↦ j`
(`cliffordQuaternionEquiv`), `(∂₀ + D) F` goes to `∂ G` for `G` the `ℍ`-valued image of `F`
(`cliffordQuaternionEquiv_smoothCKDirac`), so `F` is monogenic exactly where `G` is Fueter-regular
(`smoothCKDirac_eq_zero_iff_quaternionFueter_eq_zero`).
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

/-- **The Fueter operator** `∂₀ + i ∂₁ + j ∂₂` on `ℍ`-valued functions of `(x₀, x₁, x₂)`
[Del07, Remark 4]. -/
def quaternionFueter (G : ℝ × EuclideanPoint 2 → Quaternion ℝ) (p : ℝ × EuclideanPoint 2) :
    Quaternion ℝ :=
  fderiv ℝ G p ((1 : ℝ), (0 : EuclideanPoint 2)) +
    (⟨0, 1, 0, 0⟩ : Quaternion ℝ) * fderiv ℝ G p ((0 : ℝ), standardBasisVector 0) +
    (⟨0, 0, 1, 0⟩ : Quaternion ℝ) * fderiv ℝ G p ((0 : ℝ), standardBasisVector 1)

/-- **`Cl_{0,2} ≅ ℍ` carries the CK operator to the Fueter operator** [Del07, Remark 4]:
`(∂₀ + e₁ ∂₁ + e₂ ∂₂) F ↦ (∂₀ + i ∂₁ + j ∂₂) G`, `G` the image of `F`. -/
theorem cliffordQuaternionEquiv_smoothCKDirac
    {F : ℝ × EuclideanPoint 2 → EuclideanCliffordAlgebra 2} {p : ℝ × EuclideanPoint 2}
    (hF : DifferentiableAt ℝ (ckCoordinates F) p) :
    cliffordQuaternionEquiv (smoothCKDirac F p) =
      quaternionFueter (fun q => cliffordQuaternionEquiv (F q)) p := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : EuclideanCliffordCoordinates 2 →L[ℝ] Quaternion ℝ,
      Φ = LinearMap.toContinuousLinearMap (cliffordQuaternionEquiv.toLinearMap ∘ₗ
        (euclideanCliffordCoordinateEquiv 2).symm.toLinearMap) := ⟨_, rfl⟩
  have hΦa : ∀ a, Φ (euclideanCliffordCoordinateEquiv 2 a) = cliffordQuaternionEquiv a :=
    fun a => by simp [hΦ]
  have hG : (fun q => cliffordQuaternionEquiv (F q)) = Φ ∘ ckCoordinates F := by
    funext q
    simp [hΦa, ckCoordinates]
  have hmul : ∀ (j : Fin 2) (c : EuclideanCliffordCoordinates 2),
      Φ (cliffordCoordinateMulι j c) = cliffordQuaternionEquiv
        (CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector j)) * Φ c :=
      fun j c => by
    obtain ⟨a, rfl⟩ := (euclideanCliffordCoordinateEquiv 2).surjective c
    simp [cliffordCoordinateMulι, hΦa, map_mul]
  have h0 : cliffordQuaternionEquiv
      (CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 0)) = ⟨0, 1, 0, 0⟩ := by
    rw [cliffordQuaternionEquiv_ι]
    simp [standardBasisVector]
  have h1 : cliffordQuaternionEquiv
      (CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector 1)) = ⟨0, 0, 1, 0⟩ := by
    rw [cliffordQuaternionEquiv_ι]
    simp [standardBasisVector]
  rw [← hΦa, euclideanCliffordCoordinateEquiv_smoothCKDirac hF, quaternionFueter, hG,
    fderiv_comp p Φ.differentiableAt hF, ContinuousLinearMap.fderiv, map_add, map_sum,
    Fin.sum_univ_two, hmul, hmul, h0, h1, add_assoc]
  rfl

/-- **Monogenic exactly where Fueter-regular**: `(∂₀ + D) F = 0` iff `∂ G = 0`. -/
theorem smoothCKDirac_eq_zero_iff_quaternionFueter_eq_zero
    {F : ℝ × EuclideanPoint 2 → EuclideanCliffordAlgebra 2} {p : ℝ × EuclideanPoint 2}
    (hF : DifferentiableAt ℝ (ckCoordinates F) p) :
    smoothCKDirac F p = 0 ↔ quaternionFueter (fun q => cliffordQuaternionEquiv (F q)) p = 0 := by
  rw [← cliffordQuaternionEquiv_smoothCKDirac hF,
    map_eq_zero_iff _ cliffordQuaternionEquiv.injective]

end CliffordAnalysis
