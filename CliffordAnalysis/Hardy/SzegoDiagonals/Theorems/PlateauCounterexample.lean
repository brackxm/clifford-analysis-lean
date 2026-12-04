/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Abel.AbelOrderedMeasure

@[expose] public section

/-!
# Final fourth-variation identity and domain counterexample

The fourth-variation identity is proved by Eulerian reconstruction and Abel kernel
convergence. Its positive cap limit gives a smooth bounded domain with a non-scalar
Szegő diagonal in every ambient dimension at least four. The construction uses the
library's actual `hypersurfaceSzegoKernel`, without importing the false assertion
formerly recorded in `Open/`.

Imported from Michael Brackx, *Non-scalar diagonals of Clifford Szegő kernels*,
verification supplement, DOI 10.5281/zenodo.24529480. Only the dependency closure of
the plateau-profile counterexample is included; see the integration record in
`docs/audit-0.3.1.md` for provenance and verification scope.
-/

noncomputable section

open Filter Set
open scoped Topology

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingDependencies

open CliffordAnalysis ClassicalAnalysis
open CliffordAnalysis.SzegoDiagonals.ExistingLibrary

/-- The former construction placeholder is now an abbreviation for the
fully proved normalized radial family at the four explicit centers. -/
abbrev localizedBumpFamilies (n : ℕ) (hm : 4 ≤ n + 1) :
    LocalizedFamilies (successorKernelAPI n hm) :=
  ExistingLocalizedFamilies.localizedBumpFamilies n hm

/-- The verified cap limit follows from the exact identity and the proved
cap-localization theorem. Included in the successful final axiom audit. -/
theorem fourthVariation_capLimit (n : ℕ) (hm : 4 ≤ n + 1) :
    Tendsto (mixedCoefficient (successorKernelAPI n hm) (localizedBumpFamilies n hm))
      atTop (𝓝 (GeneralDimension.normalizedCenterCoefficient (n + 1)
        ((sphereMeasure (n + 1)).real Set.univ))) := by
  exact ExistingLocalizedFamilies.fourthVariation_capLimit_of_identity n hm
    (CliffordAnalysis.SzegoDiagonals.ExistingAbelOrderedMeasure.fourthVariation_integral_identity n hm)

/-- The verified unconditional domain counterexample in every ambient
dimension at least four, obtained from the exact variation identity and
its positive cap limit. Included in the successful final axiom audit. -/
theorem actual_counterexample (n : ℕ) (hm : 4 ≤ n + 1) :
    ∃ D : SmoothDomain (n + 1),
      (0 : EuclideanPoint (n + 1)) ∈ domainInner D ∧
      ∀ r : ℝ, hypersurfaceSzegoKernel D (kernel_dimension_bound hm) 0 0 ≠
        algebraMap ℝ (EuclideanCliffordAlgebra (n + 1)) r := by
  exact actual_counterexample_of_variation_limit hm (kernel_dimension_bound hm)
    (localizedBumpFamilies n hm) (fourthVariation_capLimit n hm)

theorem actual_counterexample_dimension_four :
    ∃ D : SmoothDomain 4,
      (0 : EuclideanPoint 4) ∈ domainInner D ∧
      ∀ r : ℝ, hypersurfaceSzegoKernel D (by decide) 0 0 ≠
        algebraMap ℝ (EuclideanCliffordAlgebra 4) r := by
  exact actual_counterexample 3 (by decide)

end CliffordAnalysis.SzegoDiagonals.ExistingDependencies
