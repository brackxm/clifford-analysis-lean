/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicNewtonianPotentialHolder
public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionVolumePotential

/-!
# The volume potential of a Hölder density in `ℍ`

**[BraMor, Proposition 2.4], second part**
(`contDiffOn_and_quaternionDirac_eqOn_volumePotential_of_holder`): for `ξ` α-Hölder on `B̄(c, R)`,
`0 < α ≤ 1`, the volume potential `P(x) = −∫_{B(c,R)} g₁(u − x) ξ(u) du` is of class `C¹` in
`B(c, R)` and `DP = ξ` there.

## The argument

Transported from `Cl_{0,3}` through the corner `σ : ℍ → Cl_{0,3}` (`Euclidean/QuaternionCorner.lean`):
`g₁(u − x) = ρ(E₁(u − x)) = −ρ(E₁(x − u))` and `ρ(G)q ↦ Gσ(q)`, so `σ ∘ P` is the Newtonian
potential `E₁ ∗ σ(1_{B̄} ξ)`, the sphere being a null set (`volume_euclideanSphere`); its density
is Hölder on `B̄(c, R)` and vanishes off it, so [BP82, Property 4] at `k = 0`, `n = 3`
(`contDiffOn_and_ckPointDirac_iterate_ckNewtonianPotential_of_holder`) makes it of class `C¹` in the
ball with `D(σ ∘ P) = σ ∘ ξ`, and `D(σ ∘ P) = σ ∘ DP` with `σ` one-to-one.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-- A Euclidean sphere is a null set. -/
theorem volume_euclideanSphere {m : ℕ} (hm : 0 < m) (c : EuclideanPoint m) (R : ℝ) :
    volume {y : EuclideanPoint m | euclideanNorm (y - c) = R} = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    infer_instance
  have he : {y : EuclideanPoint m | euclideanNorm (y - c) = R} =
      (euclideanSpaceEquiv m).symm ⁻¹' Metric.sphere ((euclideanSpaceEquiv m).symm c) R := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_sphere_iff_norm, ← map_sub,
      norm_euclideanSpaceEquiv_symm]
  rw [he, (measurePreserving_euclideanSpaceEquiv_symm (n := m)).measure_preimage
    Metric.isClosed_sphere.measurableSet.nullMeasurableSet]
  exact Measure.addHaar_sphere volume _ _

/-- An open and the closed Euclidean ball agree a.e. -/
theorem euclideanBall_ae_eq_euclideanClosedBall {m : ℕ} (hm : 0 < m) (c : EuclideanPoint m)
    (R : ℝ) : euclideanBall c R =ᵐ[volume] euclideanClosedBall c R := by
  refine (ae_eq_set.2 ⟨?_, ?_⟩)
  · rw [sdiff_eq_empty.2 (euclideanBall_subset_euclideanClosedBall c R), measure_empty]
  · refine measure_mono_null (fun y hy => ?_) (volume_euclideanSphere hm c R)
    have h1 : euclideanNorm (y - c) ≤ R := hy.1
    have h2 : ¬ euclideanNorm (y - c) < R := hy.2
    exact le_antisymm h1 (not_lt.1 h2)

/-- `ρ`'s coordinates have a continuous left inverse, so they are antilipschitz. -/
theorem antilipschitz_quaternionCornerCoord :
    AntilipschitzWith ‖quaternionCornerCoordInv‖₊ quaternionCornerCoord :=
  ContinuousLinearMap.antilipschitz_of_bound quaternionCornerCoord fun q => by
    calc ‖q‖ = ‖quaternionCornerCoordInv (quaternionCornerCoord q)‖ := by
          rw [quaternionCornerCoordInv_apply]
      _ ≤ ‖quaternionCornerCoordInv‖ * ‖quaternionCornerCoord q‖ :=
          quaternionCornerCoordInv.le_opNorm _

/-- **[BraMor, Proposition 2.4], second part**: for `ξ` α-Hölder on `B̄(c, R)`, `0 < α ≤ 1`, the
volume potential `P(x) = −∫_{B(c,R)} g₁(u − x) ξ(u) du` is of class `C¹` in `B(c, R)` with
`DP = ξ` there. -/
theorem contDiffOn_and_quaternionDirac_eqOn_volumePotential_of_holder {c : EuclideanPoint 4}
    {R : ℝ} {ξ : EuclideanPoint 4 → ℍ} {A α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hξ : ∀ x₁ ∈ euclideanClosedBall c R, ∀ x₂ ∈ euclideanClosedBall c R,
      ‖ξ x₁ - ξ x₂‖ ≤ A * euclideanNorm (x₁ - x₂) ^ α) :
    ContDiffOn ℝ 1 (fun x => -∫ u in euclideanBall c R, quaternionKernel 1 (u - x) * ξ u)
        (euclideanBall c R) ∧
      EqOn (quaternionDirac fun x => -∫ u in euclideanBall c R, quaternionKernel 1 (u - x) * ξ u) ξ
        (euclideanBall c R) := by
  set S := euclideanClosedBall c R
  set P : EuclideanPoint 4 → ℍ := fun x => -∫ u in euclideanBall c R, quaternionKernel 1 (u - x) * ξ u
  set ρ : EuclideanPoint 4 → EuclideanCliffordAlgebra 3 := fun u => quaternionCorner (S.indicator ξ u)
  have hρS : ∀ y ∉ S, ρ y = 0 := fun y hy => by simp [ρ, indicator_of_notMem hy]
  have hρ : ∀ x ∈ S, ∀ y ∈ S,
      ‖𝔈 3 (ρ x) - 𝔈 3 (ρ y)‖ ≤ (‖quaternionCornerCoord‖ * A) * euclideanNorm (x - y) ^ α :=
    fun x hx y hy => by
      simp only [ρ, indicator_of_mem hx, indicator_of_mem hy, ← quaternionCornerCoord_apply, ← map_sub]
      calc _ ≤ ‖quaternionCornerCoord‖ * ‖ξ x - ξ y‖ := quaternionCornerCoord.le_opNorm _
        _ ≤ ‖quaternionCornerCoord‖ * (A * euclideanNorm (x - y) ^ α) :=
            mul_le_mul_of_nonneg_left (hξ x hx y hy) (norm_nonneg quaternionCornerCoord)
        _ = _ := by ring
  obtain ⟨h1, h2⟩ := contDiffOn_and_ckPointDirac_iterate_ckNewtonianPotential_of_holder (n := 3)
    (by norm_num) 0 (isCompact_euclideanClosedBall c R) hρS hα hα1 hρ
  have hBint : euclideanBall c R ⊆ interior S :=
    interior_maximal (euclideanBall_subset_euclideanClosedBall c R) (isOpen_euclideanBall c R)
  -- `σ ∘ P` is the Newtonian potential of `ρ`
  have hσP : ∀ x, quaternionCornerCoord (P x) = 𝔈 3 (ckNewtonianPotential 0 ρ x) := fun x => by
    rw [coords_ckNewtonianPotential]
    simp only [P]
    rw [map_neg, ← quaternionCornerCoord.integral_comp_comm' antilipschitz_quaternionCornerCoord,
      ← integral_neg, setIntegral_congr_set (euclideanBall_ae_eq_euclideanClosedBall (by norm_num) c R),
      ← integral_indicator (isCompact_euclideanClosedBall c R).measurableSet]
    congr 1
    funext u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu]
      simp only [ρ, indicator_of_mem hu, quaternionCornerCoord_apply]
      rw [← quaternionCornerHom_ckPolyFundamentalSolution, ← mul_quaternionCorner,
        show u - x = -(x - u) by abel, ckPolyFundamentalSolution_neg]
      simp
    · rw [indicator_of_notMem hu]
      simp [ρ, indicator_of_notMem hu]
  have hP : P = fun x => quaternionCornerCoordInv (𝔈 3 (ckNewtonianPotential 0 ρ x)) :=
    funext fun x => by rw [← hσP, quaternionCornerCoordInv_apply]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [hP]
    exact quaternionCornerCoordInv.contDiff.comp_contDiffOn ((h1.mono hBint).of_le (by simp))
  · apply quaternionCorner_injective
    rw [← ckPointDirac_quaternionCorner]
    have he : (fun y => quaternionCorner (P y)) = ckNewtonianPotential 0 ρ := funext fun y =>
      (𝔈 3).injective (by rw [← quaternionCornerCoord_apply, hσP])
    rw [he]
    have := h2 (hBint hx)
    rw [show ckPointDirac (ckNewtonianPotential 0 ρ) x = ρ x from this]
    simp only [ρ]
    rw [indicator_of_mem (show x ∈ S from euclideanBall_subset_euclideanClosedBall c R hx)]

end CliffordAnalysis
