/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Cauchy.CauchyColumn

@[expose] public section

/-!
# The surface position, unit normal and square-root Jacobian of the joint data

As smooth functions of the amplitudes and the surface data on the Cauchy region.  The smoothness
of the Clifford Kerzman–Stein kernel built on them is
`CliffordAnalysis/Hardy/SzegoDiagonals/KerzmanStein/KernelSmoothness.lean`.
-/

noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff

set_option maxRecDepth 4096

namespace ClassicalAnalysis.SzegoDiagonals.ExistingKernelSmoothness

open ExistingRadialFamily ExistingLocalizedFamilies ExistingShapeBridge
open ExistingRadialJacobian ExistingRadialNormal ExistingRadialWeight
open ExistingRadialPairing ExistingSmoothSurfaceVariation
open ExistingRadialSurfaceMeasure ExistingCauchyColumn RadialGramDensity

/-- The point `ρ θ` of the perturbed boundary over the sphere point `θ`, with radius `ρ` read off
the surface data. -/
def surfacePosition (m : ℕ) (q : Parameters × SurfaceData m) : Ambient m :=
  jointRadius m q • q.2.2

/-- The outward unit normal of the perturbed boundary, the normalized conormal. -/
def surfaceUnitNormal (m : ℕ) (q : Parameters × SurfaceData m) : Ambient m :=
  ‖jointConormal m q‖⁻¹ • jointConormal m q

/-- The square root of the surface Jacobian density of the perturbed boundary over the sphere. -/
def sqrtJacobian (n : ℕ) (q : Parameters × SurfaceData (n + 1)) : ℝ :=
  Real.sqrt (density n q.2.1.1 q.2.1.2 q.1)

theorem smooth_sqrtJacobian (n : ℕ) :
    ContDiffOn ℝ ∞ (sqrtJacobian n) (cauchyRegion (n + 1)) := by
  intro q hq
  have hR := (smooth_jointRadius (n + 1)).contDiffAt (x := q)
  have hS := (smooth_jointSlope (n + 1)).contDiffAt (x := q)
  have hQ := (hS.norm_sq (𝕜 := ℝ)).div (hR.pow 2) (pow_ne_zero 2 hq.1.ne')
  have hpos : 0 < 1 + ‖jointSlope (n + 1) q‖ ^ 2 / jointRadius (n + 1) q ^ 2 := by
    positivity
  have hD : ContDiffAt ℝ ∞
      (fun q : Parameters × SurfaceData (n + 1) => density n q.2.1.1 q.2.1.2 q.1) q :=
    (hR.pow n).mul ((contDiffAt_const.add hQ).sqrt hpos.ne')
  exact (hD.sqrt (mul_pos (pow_pos hq.1 n) (Real.sqrt_pos.2 hpos)).ne').contDiffWithinAt

end ClassicalAnalysis.SzegoDiagonals.ExistingKernelSmoothness
