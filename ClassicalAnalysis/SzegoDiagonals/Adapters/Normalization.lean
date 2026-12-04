/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Coefficient.GeneralDimension
public import ClassicalAnalysis.Sphere.Polar

@[expose] public section

/-!
# The actual sphere-area normalization in dimension four

This separate extension uses the proved total-mass formula for the existing
library's `sphereMeasure`.  It imports no `Open` module and contains no admitted
proofs.  The resulting constant is the proposed shrinking-cap limit, not the
coefficient at a specified positive cap width.
-/

noncomputable section

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingNormalization

/-- The existing sphere measure of `S³` has total real mass `2π²`. -/
theorem realSphereArea_four :
    (sphereMeasure 4).real Set.univ = 2 * Real.pi ^ 2 := by
  rw [sphereMeasure_real_univ_eq_two_mul]
  have hpow : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
    calc
      Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
      _ = Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
  norm_num [hpow]

/-- The exact four-dimensional coefficient with the actual library's sphere
measure, in the normalization displayed in the manuscript. -/
theorem normalizedCenterCoefficient_actualSphere_four :
    GeneralDimension.normalizedCenterCoefficient 4 ((sphereMeasure 4).real Set.univ) =
      27 * Real.sqrt 22 / (500 * (2 * Real.pi ^ 2) ^ 5) := by
  rw [GeneralDimension.normalizedCenterCoefficient_four, realSphereArea_four]

end ClassicalAnalysis.SzegoDiagonals.ExistingNormalization
