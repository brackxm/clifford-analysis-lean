/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.Basic
public import CliffordAnalysis.Euclidean.QuaternionCorner
public import Mathlib.Analysis.Quaternion

/-!
# The corner `ℍ ⊂ Cl_{0,3}` in coordinates

The corner `σ : ℍ → Cl_{0,3}` and the algebra map `ρ : Cl_{0,3} → ℍ` of
`Euclidean/QuaternionCorner.lean`, read in the coordinates `ℝ^{2³}` of `Cl_{0,3}`, as continuous
linear maps (`quaternionCornerCoord`, `quaternionCornerCoordInv`), so that derivatives, integrals
and continuity pass through them: `ρ(c) = ρ_{coord}(𝔈 c)` (`quaternionCornerHom_eq_coordInv`) and
`ρ_{coord} ∘ σ_{coord} = id` (`quaternionCornerCoordInv_apply`).
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- `σ` in coordinates, `ℍ → ℝ^{2³}`. -/
def quaternionCornerCoord : ℍ →L[ℝ] EuclideanCliffordCoordinates 3 :=
  LinearMap.toContinuousLinearMap ((𝔈 3).toLinearMap ∘ₗ quaternionCorner)

theorem quaternionCornerCoord_apply (q : ℍ) : quaternionCornerCoord q = 𝔈 3 (quaternionCorner q) :=
  rfl

/-- `ρ` in coordinates, a left inverse of `quaternionCornerCoord`. -/
def quaternionCornerCoordInv : EuclideanCliffordCoordinates 3 →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap (quaternionCornerHom.toLinearMap ∘ₗ (𝔈 3).symm.toLinearMap)

theorem quaternionCornerCoordInv_apply (q : ℍ) :
    quaternionCornerCoordInv (quaternionCornerCoord q) = q := by
  change quaternionCornerHom ((𝔈 3).symm (𝔈 3 (quaternionCorner q))) = q
  rw [LinearEquiv.symm_apply_apply, quaternionCornerHom_quaternionCorner]

theorem quaternionCornerCoord_injective : Function.Injective quaternionCornerCoord :=
  Function.LeftInverse.injective quaternionCornerCoordInv_apply

/-- `ρ(c) = ρ_{coord}(𝔈 c)`. -/
theorem quaternionCornerHom_eq_coordInv (c : EuclideanCliffordAlgebra 3) :
    quaternionCornerHom c = quaternionCornerCoordInv (𝔈 3 c) := by
  change _ = quaternionCornerHom ((𝔈 3).symm (𝔈 3 c))
  rw [LinearEquiv.symm_apply_apply]

end CliffordAnalysis
