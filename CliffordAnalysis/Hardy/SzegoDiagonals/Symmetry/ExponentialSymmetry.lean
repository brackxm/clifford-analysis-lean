/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Paravector.HardySpace

public import CliffordAnalysis.Hardy.SzegoDiagonals.Symmetry.ExponentialSymmetryCore

@[expose] public section

/-!
# Exponential symmetry and its paravector consequence

The common vector symmetry and normalization theory is in
`ExponentialSymmetryCore`. This historical entry also exports the
full paravector Hardy-space corollary.
-/

noncomputable section

open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperExponentialSymmetry

open ExistingPaperExponentialCaps ExistingPaperParavectorHardy
open ExistingPaperParavectorAlgebra ReproducingDifferentiation

/-- The independently constructed full-algebra paravector kernel has
exactly the same two coefficients, for all exponential parameters. -/
theorem exponential_paravector_twoComponent (δ : ℝ) (hδ : 0 < δ) (t : Parameters) :
    paravectorSzegoKernel (exponentialDomain 4 (by decide) δ hδ t) 0 0 =
      euclideanCliffordCoordinateEquiv 4 (exponentialDiagonal 3 (by decide) δ hδ t) ∅ •
        (1 : Cl3) + exponentialGradeFour 3 (by decide) δ hδ t • paravectorVolume := by
  let D := exponentialDomain 4 (by decide) δ hδ t
  have h0 := exponentialDomain_zero_inner 4 (by decide) δ hδ t
  apply paravectorEmbed_injective
  rw [paravectorSzegoKernel_embed D h0 h0,paravectorEmbed_twoComponent]
  exact exponential_diagonal_twoComponent 3 (by decide) δ hδ t

end CliffordAnalysis.SzegoDiagonals.ExistingPaperExponentialSymmetry
