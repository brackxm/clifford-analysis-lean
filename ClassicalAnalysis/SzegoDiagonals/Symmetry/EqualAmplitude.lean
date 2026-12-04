/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Adapters.Normalization
public import ClassicalAnalysis.SzegoDiagonals.Variation.CounterexampleCore

@[expose] public section

/-!
# The equal amplitudes

The amplitudes `(s, s, s, s)`, continuous in `s` and tending to `0` with `s`.  The Clifford
equal-amplitude asymptotic is `CliffordAnalysis/Hardy/SzegoDiagonals/Symmetry/EqualAmplitude.lean`.
-/

noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff

set_option maxRecDepth 4096

namespace ClassicalAnalysis.SzegoDiagonals.ExistingPaperEqualAmplitude

open ExistingNormalization

/-- The equal amplitudes `(s, s, s, s)`. -/
def equalAmplitude (s : ℝ) : Parameters := fun _ => s

end ClassicalAnalysis.SzegoDiagonals.ExistingPaperEqualAmplitude

namespace ClassicalAnalysis.SzegoDiagonals.ExistingPaperSymmetryConclusion

open ExistingPaperEqualAmplitude

theorem continuous_equalAmplitude : Continuous equalAmplitude := by
  apply continuous_pi
  intro i
  exact continuous_id

theorem tendsto_equalAmplitude_zero :
    Tendsto equalAmplitude (𝓝 0) (𝓝 (0 : Parameters)) := by
  have hz : equalAmplitude (0 : ℝ) = (0 : Parameters) := by
    funext i
    rfl
  rw [← hz]
  exact continuous_equalAmplitude.tendsto (0 : ℝ)

end ClassicalAnalysis.SzegoDiagonals.ExistingPaperSymmetryConclusion
