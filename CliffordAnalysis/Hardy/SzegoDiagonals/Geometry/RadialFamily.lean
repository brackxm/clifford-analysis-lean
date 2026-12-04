/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.HypersurfaceNormalExtension
public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialFamily
public import CliffordAnalysis.Hardy.SzegoDiagonals.Adapters.LibraryAdapter

/-!
# Genuine localized radial perturbations of the existing smooth unit ball

The radial perturbations `Φ_t(x) = x + (Σ i, t_i b_i(x)) • x` of a smooth domain are
`ClassicalAnalysis.SzegoDiagonals.ExistingRadialFamily`. Applied to the unit ball, `Φ_t`
has exactly the required radial boundary trace `Φ_t(θ) = (1 + Σ i, t_i b_i(θ)) • θ`. The
profiles below are actual smooth, compactly supported radial bumps, normalized with the
existing surface measure. No constant-family substitute is used.

The cap profiles, the radial domains and the normalized profiles are
`ClassicalAnalysis/SzegoDiagonals/Geometry/RadialFamily.lean` (moved 2026-12-02, decision D26); only
the Szegő interface `localizedFamilies` stays here.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology InnerProductSpace MeasureTheory
open scoped ContDiff NNReal
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingRadialFamily

open ClassicalAnalysis.SzegoDiagonals.ExistingRadialFamily

section NormalizedCaps

variable {m : ℕ}

/-- This fills the existing counterexample interface using actual domains and
actual normalized radial bumps. The explicit centers are supplied separately. -/
def localizedFamilies {n : ℕ} (hm : 4 ≤ n + 1)
    (v : Fin 4 → unitSphere (n + 1)) :
    LocalizedFamilies (ExistingLibrary.successorKernelAPI n hm) where
  domain k t := radialDomain v k t
  radius k := (profilesAt v k).amplitudeRadius
  radius_pos k := (profilesAt v k).amplitudeRadius_pos
  admissible_family k t _ := by
    change (euclideanSpaceEquiv (n + 1)).symm 0 ∈ (radialDomain v k t).inner
    simpa only [map_zero] using zero_mem_radialDomain v k t

end NormalizedCaps

end CliffordAnalysis.SzegoDiagonals.ExistingRadialFamily
