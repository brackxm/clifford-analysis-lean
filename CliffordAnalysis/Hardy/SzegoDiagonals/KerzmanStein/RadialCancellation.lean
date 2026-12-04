/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.KerzmanStein.KernelCancellation
public import ClassicalAnalysis.SzegoDiagonals.KerzmanStein.RadialCancellation
public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.RadialSurfaceMeasure

@[expose] public section

/-!
# Exact radial cancellation in the actual Kerzman--Stein numerator

At a sphere point, the adjoint of the radial derivative sends the actual
unit normal to a scalar multiple of that sphere point.  Combining this
identity with the sphere chord identity separates the Kerzman--Stein
numerator into terms with explicit quadratic spatial cancellation.

These are exact identities.  Uniform estimates for their parameter jets
are not asserted in this file.

Clifford-free, the radial normal extension:
`ClassicalAnalysis/SzegoDiagonals/KerzmanStein/RadialCancellation.lean`.
-/

noncomputable section

open Set InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingRadialCancellation

open ClassicalAnalysis.SzegoDiagonals.ExistingRadialCancellation

open ExistingRadialFamily ExistingShapeBridge ExistingRadialJacobian ExistingRadialNormal

theorem hasFDerivAt_radialPosition {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) (x : Ambient m) :
    HasFDerivAt (radialPosition P t) (radialDerivative P t x) x := by
  have hf := (((P.smooth_field t).differentiable (by simp)) x).hasFDerivAt
  have h := (hasFDerivAt_id x).add hf
  have he : radialPosition P t = id + P.field t := by
    ext y
    rw [Pi.add_apply, P.field_eq_radialIncrement]
    simp only [radialPosition, add_smul, one_smul, id_eq]
  rw [he, radialDerivative, ← fderiv_field]
  exact h

/-- The ambient extension agrees with the actual outward normal at each
parametrized boundary point. -/
theorem radialNormalExtension_eq_actual {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) (ht : (P.lipSum t : ℝ) < 1)
    {x : Ambient m} (hx : x ∈ (unitBallDomain m).boundary) :
    radialNormalExtension P t x =
      (P.domain (unitBallDomain m) t).normal (radialPosition P t x) :=
  (normal_radialDomain P t ht hx).symm

/-- The adjoint of the actual radial derivative, in explicit rank-one
form.  This identity holds at every ambient point. -/
theorem adjoint_radialDerivative_apply {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) (x z : Ambient m) :
    (radialDerivative P t x).adjoint z =
      (1 + P.radialIncrement t x) • z + inner ℝ x z • radialSlope P t x := by
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, radialDerivative_apply]
  simp only [inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left]
  rw [real_inner_comm z x]
  ring

theorem adjoint_radialDerivative_conormal {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) {x : Ambient m} (hx : x ∈ (unitBallDomain m).boundary) :
    (radialDerivative P t x).adjoint (radialConormal P t x) =
      ((1 + P.radialIncrement t x) *
        (1 + P.radialIncrement t x + inner ℝ (radialSlope P t x) x)) • x := by
  have hinner : inner ℝ x (radialConormal P t x) = 1 + P.radialIncrement t x := by
    rw [real_inner_comm]
    exact inner_radialConormal P t hx
  rw [adjoint_radialDerivative_apply, hinner, radialConormal, radialTangent]
  module

/-- The crucial scalar adjoint identity on the sphere. -/
theorem adjoint_radialDerivative_normalExtension {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) {x : Ambient m} (hx : x ∈ (unitBallDomain m).boundary) :
    (radialDerivative P t x).adjoint (radialNormalExtension P t x) =
      radialNormalFactor P t x • x := by
  rw [radialNormalExtension, map_smul, adjoint_radialDerivative_conormal P t hx,
    smul_smul, radialNormalFactor, div_eq_mul_inv]
  congr 1
  ring

/-- The same identity for the actual outward unit normal, without an
additional normal-identification hypothesis. -/
theorem adjoint_radialDerivative_actualNormal {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) (ht : (P.lipSum t : ℝ) < 1)
    {x : Ambient m} (hx : x ∈ (unitBallDomain m).boundary) :
    (radialDerivative P t x).adjoint
      ((P.domain (unitBallDomain m) t).normal (radialPosition P t x)) =
      radialNormalFactor P t x • x := by
  rw [← radialNormalExtension_eq_actual P t ht hx]
  exact adjoint_radialDerivative_normalExtension P t hx

theorem adjoint_diffeo_actualNormal {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) (ht : (P.lipSum t : ℝ) < 1)
    {x : Ambient m} (hx : x ∈ (unitBallDomain m).boundary) :
    ((P.diffeo t ht).deriv x : Ambient m →L[ℝ] Ambient m).adjoint
      ((P.domain (unitBallDomain m) t).normal ((P.diffeo t ht).toHomeomorph x)) =
      radialNormalFactor P t x • x := by
  rw [diffeo_deriv_eq_radialDerivative, ← radialPosition_eq_diffeo]
  exact adjoint_radialDerivative_actualNormal P t ht hx

theorem inner_sphereChord {m : ℕ} {u v : Ambient m}
    (hu : u ∈ (unitBallDomain m).boundary) (hv : v ∈ (unitBallDomain m).boundary) :
    inner ℝ (u - v) v = -(‖u - v‖ ^ 2) / 2 := by
  have h := norm_sub_sq_real u v
  rw [norm_eq_one_of_mem_unitBall_boundary hu, norm_eq_one_of_mem_unitBall_boundary hv] at h
  rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_eq_one_of_mem_unitBall_boundary hv]
  nlinarith

/-- The normal component of the deformed chord is a quadratic sphere
chord term plus the ordinary ambient Taylor remainder. -/
theorem inner_radialChord_normalExtension {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) {u v : Ambient m}
    (hu : u ∈ (unitBallDomain m).boundary) (hv : v ∈ (unitBallDomain m).boundary) :
    inner ℝ (radialPosition P t u - radialPosition P t v) (radialNormalExtension P t v) =
      -(radialNormalFactor P t v * ‖u - v‖ ^ 2) / 2 +
        inner ℝ (radialTaylorRemainder P t u v) (radialNormalExtension P t v) := by
  have hd : radialPosition P t u - radialPosition P t v =
      radialDerivative P t v (u - v) + radialTaylorRemainder P t u v := by
    unfold radialTaylorRemainder
    abel
  rw [hd, inner_add_left, ← ContinuousLinearMap.adjoint_inner_right,
    adjoint_radialDerivative_normalExtension P t hv, real_inner_smul_right,
    inner_sphereChord hu hv]
  ring

section Clifford

variable {n : ℕ}

local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- Exact cancellation decomposition with the explicit normal extension.
The first scalar term has positive sign; the last product is the normal
difference followed by the chord. -/
theorem radial_numerator_decomposition (P : RadialProfiles (n + 1)) (t : Parameters)
    {u v : Ambient (n + 1)}
    (hu : u ∈ (unitBallDomain (n + 1)).boundary)
    (hv : v ∈ (unitBallDomain (n + 1)).boundary) :
    ι (𝔢 (radialPosition P t u - radialPosition P t v)) *
        ι (𝔢 (radialNormalExtension P t v)) +
      ι (𝔢 (radialNormalExtension P t u)) *
        ι (𝔢 (radialPosition P t u - radialPosition P t v)) =
      (radialNormalFactor P t v * ‖u - v‖ ^ 2) • (1 : EuclideanCliffordAlgebra (n + 1)) -
        (2 * inner ℝ (radialTaylorRemainder P t u v) (radialNormalExtension P t v)) • 1 +
        ι (𝔢 (radialNormalExtension P t u - radialNormalExtension P t v)) *
          ι (𝔢 (radialPosition P t u - radialPosition P t v)) := by
  calc
    _ = (ι (𝔢 (radialPosition P t u - radialPosition P t v)) *
          ι (𝔢 (radialNormalExtension P t v)) +
        ι (𝔢 (radialNormalExtension P t v)) *
          ι (𝔢 (radialPosition P t u - radialPosition P t v))) +
        ι (𝔢 (radialNormalExtension P t u - radialNormalExtension P t v)) *
          ι (𝔢 (radialPosition P t u - radialPosition P t v)) := by
      simp only [map_sub, sub_mul, mul_sub]
      abel
    _ = _ := by
      rw [ι_mul_ι_add_ι_mul_ι_euclideanSpace, inner_radialChord_normalExtension P t hu hv]
      congr 1
      module

/-- The decomposition for the actual Clifford normals on the actual
deformed boundary. -/
theorem actual_radial_numerator_decomposition (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : (P.lipSum t : ℝ) < 1) {u v : Ambient (n + 1)}
    (hu : u ∈ (unitBallDomain (n + 1)).boundary)
    (hv : v ∈ (unitBallDomain (n + 1)).boundary) :
    ι (𝔢 (radialPosition P t u - radialPosition P t v)) *
        cliffordNormal (P.domain (unitBallDomain (n + 1)) t) (radialPosition P t v) +
      cliffordNormal (P.domain (unitBallDomain (n + 1)) t) (radialPosition P t u) *
        ι (𝔢 (radialPosition P t u - radialPosition P t v)) =
      (radialNormalFactor P t v * ‖u - v‖ ^ 2) • (1 : EuclideanCliffordAlgebra (n + 1)) -
        (2 * inner ℝ (radialTaylorRemainder P t u v) (radialNormalExtension P t v)) • 1 +
        ι (𝔢 (radialNormalExtension P t u - radialNormalExtension P t v)) *
          ι (𝔢 (radialPosition P t u - radialPosition P t v)) := by
  rw [cliffordNormal, cliffordNormal,
    ← radialNormalExtension_eq_actual P t ht hv, ← radialNormalExtension_eq_actual P t ht hu]
  exact radial_numerator_decomposition P t hu hv

/-- Exact identification of the actual Kerzman--Stein kernel with the
cancellation decomposition, including its original scalar prefactor. -/
theorem kerzmanSteinKernel_radial_decomposition (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : (P.lipSum t : ℝ) < 1) {u v : Ambient (n + 1)}
    (hu : u ∈ (unitBallDomain (n + 1)).boundary)
    (hv : v ∈ (unitBallDomain (n + 1)).boundary) :
    kerzmanSteinKernel (P.domain (unitBallDomain (n + 1)) t)
      (radialPosition P t u) (radialPosition P t v) =
      (((sphereMeasure (n + 1)).real univ)⁻¹ *
        ‖radialPosition P t u - radialPosition P t v‖ ^ (-((n + 1 : ℕ) : ℝ))) •
        ((radialNormalFactor P t v * ‖u - v‖ ^ 2) • (1 : EuclideanCliffordAlgebra (n + 1)) -
          (2 * inner ℝ (radialTaylorRemainder P t u v) (radialNormalExtension P t v)) • 1 +
          ι (𝔢 (radialNormalExtension P t u - radialNormalExtension P t v)) *
            ι (𝔢 (radialPosition P t u - radialPosition P t v))) := by
  rw [kerzmanSteinKernel_eq, actual_radial_numerator_decomposition P t ht hu hv]

end Clifford

end CliffordAnalysis.SzegoDiagonals.ExistingRadialCancellation
