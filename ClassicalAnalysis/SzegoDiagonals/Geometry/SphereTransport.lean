/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.ShapeBridge
public import ClassicalAnalysis.DistributionTheory.MeasureTestFunction
public import ClassicalAnalysis.SmoothDomain.DomainDivergence

@[expose] public section

/-!
# The surface measure of the unit ball is the sphere measure

The interior of `unitBallDomain m` is the open unit ball, the two definitions of the surface
measure of the unit sphere (from the defining function, and by polar coordinates) give the same
integrals of smooth tests, and so the same measure; the measurable retraction of the ambient
space onto the sphere.  The transport of the Clifford Hardy spaces is
`CliffordAnalysis/Hardy/SzegoDiagonals/Geometry/SphereTransport.lean`.
-/

noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff

namespace ClassicalAnalysis.SzegoDiagonals.ExistingSphereTransport

open ExistingShapeBridge

theorem unitBall_inner_eq (m : ℕ) :
    (unitBallDomain m).inner = ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
  ext x
  change (‖x‖ ^ 2 - 1 < 0) ↔ dist x 0 < 1
  rw [dist_zero_right]
  constructor <;> intro hx <;> nlinarith [norm_nonneg x]

/-- Smooth scalar tests have the same integral for the two definitions of
surface measure on the unit sphere. -/
theorem integral_unitBall_surfaceMeasure_eq_of_contDiff {m : ℕ} (hm : 0 < m)
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫ x, f x ∂(unitBallDomain m).surfaceMeasure =
      ∫ θ : unitSphere m, f θ ∂sphereMeasure m := by
  let F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    fun x => f x • innerSL ℝ x
  have hF : ContDiff ℝ 1 F := by
    exact hf.smul (innerSL ℝ).contDiff
  have hd := integral_inner_ballDiv (unitBallDomain m)
    (F := F) isOpen_univ (subset_univ _) hF.contDiffOn
  have hb := integral_ball_ballDiv hm isOpen_univ hF.contDiffOn
    (R := 1) (by norm_num) (subset_univ _)
  rw [unitBall_inner_eq] at hd
  rw [hd] at hb
  calc
    (∫ x, f x ∂(unitBallDomain m).surfaceMeasure) =
        ∫ x, F x ((unitBallDomain m).normal x) ∂(unitBallDomain m).surfaceMeasure := by
      apply integral_congr_ae
      filter_upwards [(unitBallDomain m).ae_mem_boundary] with x hx
      rw [unitBall_normal_eq hx]
      simp [F, norm_eq_one_of_mem_unitBall_boundary hx]
    _ = sphereFlux F 1 := hb
    _ = ∫ θ : unitSphere m, f θ ∂sphereMeasure m := by
      apply integral_congr_ae
      filter_upwards [] with θ
      simp [F]

/-- The two independently constructed surface measures agree exactly, after
the inclusion of the sphere into Euclidean space. -/
theorem unitBall_surfaceMeasure_eq_map (m : ℕ) (hm : 0 < m) :
    (unitBallDomain m).surfaceMeasure =
      (sphereMeasure m).map (Subtype.val : unitSphere m → EuclideanSpace ℝ (Fin m)) := by
  apply ext_of_forall_integral_contDiff_eq
    (unitBallDomain m).isCompact_boundary
    (unitBallDomain m).surfaceMeasure_compl_boundary
  · rw [Measure.map_apply measurable_subtype_coe
      (unitBallDomain m).isClosed_boundary.measurableSet.compl]
    have he : (Subtype.val : unitSphere m → EuclideanSpace ℝ (Fin m)) ⁻¹'
        (unitBallDomain m).boundaryᶜ = ∅ := by
      ext θ
      simp [SmoothDomain.boundary, unitBallDomain, unitBallDefining]
    rw [he, measure_empty]
  · intro φ hφ _
    rw [integral_unitBall_surfaceMeasure_eq_of_contDiff hm
      (hφ.of_le (by simp)), integral_map measurable_subtype_coe.aemeasurable
      hφ.continuous.aestronglyMeasurable]

/-- The first standard basis vector `e₁` as a point of the unit sphere. -/
def sphereBasePoint (m : ℕ) (hm : 0 < m) : unitSphere m :=
  ⟨EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ), by simp [unitSphere]⟩

/-- A measurable retraction used only to exhibit the inverse on `L²`.
Its off-sphere value is irrelevant to the boundary measure. -/
def sphereRetraction (m : ℕ) (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin m)) : unitSphere m := by
  classical
  exact if hx : x ∈ unitSphere m then ⟨x, hx⟩ else sphereBasePoint m hm

theorem sphereRetraction_coe (m : ℕ) (hm : 0 < m) (θ : unitSphere m) :
    sphereRetraction m hm θ = θ := by
  simp [sphereRetraction]

theorem measurable_sphereRetraction (m : ℕ) (hm : 0 < m) :
    Measurable (sphereRetraction m hm) := by
  classical
  exact Measurable.dite measurable_id measurable_const isClosed_sphere.measurableSet

end ClassicalAnalysis.SzegoDiagonals.ExistingSphereTransport
