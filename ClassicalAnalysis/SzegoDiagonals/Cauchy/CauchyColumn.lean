/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialNormal
public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialSurfaceMeasure

@[expose] public section

/-!
# The joint radius, slope and conormal of the Cauchy column

The radius `1 + ∑ tᵢ φᵢ`, the slope `∑ tᵢ ∇φᵢ` and the conormal `ρθ − ∑ tᵢ ∇φᵢ` of the
perturbed boundary as smooth functions of the amplitudes and the surface data, the open region
where the radius is positive and the conormal nonzero, and their values on the surface data of a
radial family.  The Clifford Cauchy column built on them is
`CliffordAnalysis/Hardy/SzegoDiagonals/Cauchy/CauchyColumn.lean`.
-/

noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace ClassicalAnalysis.SzegoDiagonals.ExistingCauchyColumn

open ExistingRadialFamily ExistingLocalizedFamilies ExistingShapeBridge
open ExistingRadialJacobian ExistingRadialNormal ExistingRadialWeight
open ExistingRadialPairing ExistingSmoothSurfaceVariation
open ExistingRadialSurfaceMeasure RadialGramDensity

/-- The radius `1 + ∑ tᵢ φᵢ` of the perturbed boundary, from the amplitudes `t` and the profile
values `φᵢ` in the surface data. -/
def jointRadius (m : ℕ) (q : Parameters × SurfaceData m) : ℝ :=
  radius q.2.1.1 q.1

/-- The slope `∑ tᵢ ∇φᵢ` of the perturbation, from the amplitudes and the profile gradients in the
surface data. -/
def jointSlope (m : ℕ) (q : Parameters × SurfaceData m) : Ambient m :=
  slopeLinear q.2.1.2 q.1

/-- The conormal `ρ θ - ∑ tᵢ ∇φᵢ` of the perturbed boundary, `ρ` the radius and `θ` the sphere
point. -/
def jointConormal (m : ℕ) (q : Parameters × SurfaceData m) : Ambient m :=
  jointRadius m q • q.2.2 - jointSlope m q

theorem smooth_jointRadius (m : ℕ) : ContDiff ℝ ∞ (jointRadius m) := by
  have hp : ContDiff ℝ ∞ (fun q : Parameters × SurfaceData m => (q.1, q.2.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst
  exact (smooth_joint_radius m).comp hp

theorem smooth_jointSlope (m : ℕ) : ContDiff ℝ ∞ (jointSlope m) := by
  have hp : ContDiff ℝ ∞ (fun q : Parameters × SurfaceData m => (q.1, q.2.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst
  exact (smooth_joint_slope m).comp hp

theorem smooth_jointConormal (m : ℕ) : ContDiff ℝ ∞ (jointConormal m) :=
  ((smooth_jointRadius m).smul contDiff_snd.snd).sub (smooth_jointSlope m)

/-- The open set of data with positive radius and nonzero conormal. -/
def cauchyRegion (m : ℕ) : Set (Parameters × SurfaceData m) :=
  {q | 0 < jointRadius m q ∧ jointConormal m q ≠ 0}

theorem cauchyRegion_isOpen (m : ℕ) : IsOpen (cauchyRegion m) :=
  (isOpen_lt continuous_const (smooth_jointRadius m).continuous).inter
    (isOpen_ne_fun (smooth_jointConormal m).continuous continuous_const)

end ClassicalAnalysis.SzegoDiagonals.ExistingCauchyColumn

namespace ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingRadialWeight ExistingRadialPairing
open ExistingRadialJacobian ExistingRadialNormal ExistingSmoothSurfaceVariation
open ExistingShapeBridge ExistingCauchyColumn
open RadialGramDensity

theorem jointRadius_surfaceData (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (θ : unitSphere m) :
    jointRadius m (t, surfaceData m hm P θ) = 1 + (P).radialIncrement t θ :=
  ExistingGeneralRadial.profile_radius_eq m hm P θ t

theorem jointConormal_surfaceData (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (θ : unitSphere m) :
    jointConormal m (t, surfaceData m hm P θ) = radialConormal (P) t θ := by
  change jointRadius m (t, surfaceData m hm P θ) • θ.1 -
    slopeLinear (fun i => tangentialGradient ((P).bump i) θ) t = _
  rw [jointRadius_surfaceData, slopeLinear_tangentialGradient_eq]
  rfl

theorem surfaceData_mem_cauchyRegion (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1) (θ : unitSphere m) :
    (t, surfaceData m hm P θ) ∈ cauchyRegion m := by
  have hθ : (θ : Ambient m) ∈ (unitBallDomain m).boundary := by
    simp [SmoothDomain.boundary, unitBallDomain, unitBallDefining]
  change 0 < jointRadius m (t, surfaceData m hm P θ) ∧
    jointConormal m (t, surfaceData m hm P θ) ≠ 0
  rw [jointRadius_surfaceData, jointConormal_surfaceData]
  exact ⟨radialRadius_pos _ t ht hθ, radialConormal_ne_zero _ t ht hθ⟩

end ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial
