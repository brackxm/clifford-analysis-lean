/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialNormal

@[expose] public section

/-!
# The radial position and its first-order Taylor remainder

The radial position `(1 + ∑ᵢ tᵢ bᵢ(x)) x` of the radial perturbations and its ambient
first-order Taylor remainder. The radial cancellation in the Kerzman–Stein numerator is
in `CliffordAnalysis.Hardy.SzegoDiagonals.KerzmanStein.RadialCancellation`.
-/

noncomputable section

open Set InnerProductSpace
open scoped Topology ContDiff

namespace ClassicalAnalysis.SzegoDiagonals.ExistingRadialCancellation

open ExistingRadialFamily ExistingRadialJacobian

/-- The radial position `(1 + ∑ᵢ tᵢ φᵢ(x)) x`. -/
def radialPosition {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    (x : Ambient m) : Ambient m :=
  (1 + P.radialIncrement t x) • x

/-- The ordinary ambient first-order Taylor remainder of the actual
radial parametrization. -/
def radialTaylorRemainder {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    (u v : Ambient m) : Ambient m :=
  radialPosition P t u - radialPosition P t v - radialDerivative P t v (u - v)

end ClassicalAnalysis.SzegoDiagonals.ExistingRadialCancellation

namespace ClassicalAnalysis.SzegoDiagonals.ExistingRadialCancellation
open ExistingRadialFamily ExistingShapeBridge ExistingRadialJacobian ExistingRadialNormal

/-- The normalized conormal is an explicit ambient extension of the
actual normal.  Its use away from the sphere does not assert tangency. -/
def radialNormalExtension {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    (x : Ambient m) : Ambient m :=
  ‖radialConormal P t x‖⁻¹ • radialConormal P t x

/-- The scalar factor `ρ (ρ + ⟨∇ρ, x⟩) / |N|`, with `ρ = 1 + ∑ᵢ tᵢ φᵢ(x)` and `N` the radial
conormal. -/
def radialNormalFactor {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    (x : Ambient m) : ℝ :=
  ((1 + P.radialIncrement t x) *
    (1 + P.radialIncrement t x + inner ℝ (radialSlope P t x) x)) /
      ‖radialConormal P t x‖

theorem radialPosition_eq_diffeo {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) (ht : (P.lipSum t : ℝ) < 1) (x : Ambient m) :
    radialPosition P t x = (P.diffeo t ht).toHomeomorph x :=
  (P.diffeo_apply t ht x).symm

end ClassicalAnalysis.SzegoDiagonals.ExistingRadialCancellation
