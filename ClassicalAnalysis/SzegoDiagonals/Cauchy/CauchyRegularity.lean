/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Cauchy.CauchyColumn
public import ClassicalAnalysis.SzegoDiagonals.Analysis.ParametricL2

@[expose] public section

/-!
# The admissible amplitudes

The open set of amplitudes `t` with `∑ |tᵢ| Lip(φᵢ) < 1`, for a general radial family and for
the localized families.  The regularity of the Clifford Cauchy column on it is
`CliffordAnalysis/Hardy/SzegoDiagonals/Cauchy/CauchyRegularity.lean`.
-/

noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff

set_option maxRecDepth 4096

namespace ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open Metric ExistingRadialFamily ExistingRadialWeight ExistingRadialPairing
open ExistingRadialJacobian ExistingRadialNormal ExistingSmoothSurfaceVariation
open ExistingShapeBridge ExistingCauchyColumn
open ExistingParametricL2
open RadialGramDensity

/-- The open set of amplitudes `t` with `∑ |tᵢ| Lip(φᵢ) < 1`, for which the radial perturbation is a
diffeomorphism. -/
def admissibleParameters (m : ℕ) (_hm : 4 ≤ m) (P : RadialProfiles m) : Set Parameters :=
  {t | ((P).lipSum t : ℝ) < 1}

theorem admissibleParameters_isOpen (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) :
    IsOpen (admissibleParameters m hm P) :=
  isOpen_lt (P).continuous_lipSum continuous_const

end ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace ClassicalAnalysis.SzegoDiagonals.ExistingCauchyRegularity

open ExistingRadialFamily ExistingLocalizedFamilies ExistingRadialSurfaceMeasure
open ExistingCauchyColumn ExistingSmoothSurfaceVariation
open ExistingParametricL2

/-- The open set of amplitudes `t` with `∑ |tᵢ| Lip(φᵢ) < 1` for the plateau profiles of width
index `k`. -/
def admissibleParameters (m : ℕ) (hm : 4 ≤ m) (k : ℕ) : Set Parameters :=
  {t | ((profiles m hm k).lipSum t : ℝ) < 1}

end ClassicalAnalysis.SzegoDiagonals.ExistingCauchyRegularity
