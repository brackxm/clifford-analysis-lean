/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.LocalizedFamilies
public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.RadialFamily

@[expose] public section

/-!
# The concrete manuscript family and its independent cap-integral limit

This module fixes the four explicit centers in every ambient dimension at
least four. It constructs actual smooth, bounded radial perturbations of the
unit ball using normalized disjoint caps. The origin belongs to every domain
in the designated open amplitude neighborhood.

The scalar localization limit below concerns the explicitly defined cap
integral. Identifying this integral with the fourth derivative of the actual
Szegő kernel is a separate assertion, not assumed in this module.

The normalized cap profiles and the concrete cap-integral limit are
`ClassicalAnalysis/SzegoDiagonals/Geometry/LocalizedFamilies.lean` (2026-12-02, decision D26).
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingLocalizedFamilies

open ClassicalAnalysis.SzegoDiagonals.ExistingLocalizedFamilies

open ExistingCenters ExistingRadialFamily ExistingCapIntegral

/-- The former family-construction placeholder, now supplied by proved
normalized bumps and genuine smooth diffeomorphisms. -/
def localizedBumpFamilies (n : ℕ) (hm : 4 ≤ n + 1) :
    LocalizedFamilies (ExistingLibrary.successorKernelAPI n hm) :=
  localizedFamilies hm (sphereInDimension (n + 1) hm)

theorem family_domain (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (t : Parameters) :
    (localizedBumpFamilies n hm).domain k t =
      radialDomain (sphereInDimension (n + 1) hm) k t := rfl

theorem family_radius_pos (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) :
    0 < (localizedBumpFamilies n hm).radius k :=
  (localizedBumpFamilies n hm).radius_pos k

/-- Exact analytic identification required of the moving-domain kernel. This
is a proposition naming a visible hypothesis, not an axiom or a proof. -/
def HasFourthVariationIntegralIdentity (n : ℕ) (hm : 4 ≤ n + 1) : Prop :=
  ∀ k : ℕ,
    mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
      (localizedBumpFamilies n hm) k =
    localizedCapIntegral hm ((sphereMeasure (n + 1)).real Set.univ)
      (sphereInDimension (n + 1) hm) k

theorem fourthVariation_capLimit_of_identity (n : ℕ) (hm : 4 ≤ n + 1)
    (hidentity : HasFourthVariationIntegralIdentity n hm) :
    Tendsto
      (mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
        (localizedBumpFamilies n hm)) atTop
      (𝓝 (GeneralDimension.normalizedCenterCoefficient (n + 1)
        ((sphereMeasure (n + 1)).real Set.univ))) := by
  have heq : mixedCoefficient (ExistingLibrary.successorKernelAPI n hm)
      (localizedBumpFamilies n hm) =
      fun k => localizedCapIntegral hm ((sphereMeasure (n + 1)).real Set.univ)
        (sphereInDimension (n + 1) hm) k := funext hidentity
  rw [heq]
  exact concrete_cap_limit (n + 1) hm

/-- The family and cap limit are proved; the exact kernel-variation identity
is the sole displayed hypothesis. This conditional theorem has no `sorry`. -/
theorem actual_counterexample_of_integral_identity (n : ℕ) (hm : 4 ≤ n + 1)
    (hidentity : HasFourthVariationIntegralIdentity n hm) :
    ∃ D : SmoothDomain (n + 1),
      (0 : EuclideanPoint (n + 1)) ∈ domainInner D ∧
      ∀ r : ℝ,
        hypersurfaceSzegoKernel D (ExistingLibrary.kernel_dimension_bound hm) 0 0 ≠
          algebraMap ℝ (EuclideanCliffordAlgebra (n + 1)) r :=
  ExistingLibrary.actual_counterexample_of_variation_limit hm
    (ExistingLibrary.kernel_dimension_bound hm) (localizedBumpFamilies n hm)
    (fourthVariation_capLimit_of_identity n hm hidentity)

end CliffordAnalysis.SzegoDiagonals.ExistingLocalizedFamilies
