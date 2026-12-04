/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialFamily

@[expose] public section

/-!
# The real Schur weight of the sphere

The weight `|η − θ|^{2−m}` on `S^{m−1}` whose `ofReal` is the Schur weight of the local Schur
estimates of `CliffordAnalysis/Hardy/SzegoDiagonals/KerzmanStein/LocalSchur.lean`.
-/

noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff

namespace ClassicalAnalysis.SzegoDiagonals.ExistingLocalSchur


/-- The real-valued majorant whose `ofReal` is the actual Schur weight. -/
def radialSchurWeightReal (n : ℕ) (θ η : unitSphere (n + 1)) : ℝ :=
  ‖(η : EuclideanSpace ℝ (Fin (n + 1))) - θ‖ ^
    (-(((n + 1 : ℕ) : ℝ) - 2))

end ClassicalAnalysis.SzegoDiagonals.ExistingLocalSchur
