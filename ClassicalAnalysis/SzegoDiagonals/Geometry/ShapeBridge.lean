/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialFamily

@[expose] public section

/-!
# The unit sphere as the boundary of the unit ball

On the boundary of `unitBallDomain m`, `|ζ| = 1` and the outward unit normal is `ζ`.  The
Szegő data of the unit ball built on them are
`CliffordAnalysis/Hardy/SzegoDiagonals/Geometry/ShapeBridge.lean`.
-/

noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff

namespace ClassicalAnalysis.SzegoDiagonals.ExistingShapeBridge

theorem norm_eq_one_of_mem_unitBall_boundary {m : ℕ}
    {ζ : EuclideanSpace ℝ (Fin m)} (hζ : ζ ∈ (unitBallDomain m).boundary) :
    ‖ζ‖ = 1 := by
  change ‖ζ‖ ^ 2 - 1 = 0 at hζ
  nlinarith [norm_nonneg ζ]

theorem unitBall_normal_eq {m : ℕ} {ζ : EuclideanSpace ℝ (Fin m)}
    (hζ : ζ ∈ (unitBallDomain m).boundary) :
    (unitBallDomain m).normal ζ = ζ := by
  have hnorm := norm_eq_one_of_mem_unitBall_boundary hζ
  change ‖gradient (unitBallDefining m) ζ‖⁻¹ • gradient (unitBallDefining m) ζ = ζ
  rw [gradient_unitBallDefining, norm_smul, hnorm]
  norm_num [smul_smul]

end ClassicalAnalysis.SzegoDiagonals.ExistingShapeBridge
