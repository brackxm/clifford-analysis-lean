/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Variation.CounterexampleCore
public import CliffordAnalysis.Hardy.SzegoDiagonals.Adapters.CliffordAdapter
public import CliffordAnalysis.Hardy.HypersurfaceSzego

@[expose] public section

/-!
# Concrete adapter to the user's existing Clifford/Szegő library

Reference source: `brackxm/clifford-analysis-lean`, commit
`b8821803fae474bd8c3a867d72232c25fc237843`.

This adapter uses
the existing `SmoothDomain`, `EuclideanCliffordAlgebra`, canonical coefficients,
`hypersurfaceSzegoKernel`, and sphere measure directly.  It has no `sorry`.

The admissibility condition here is that the origin lies inside the domain.
Smoothness, boundedness, a nonvanishing boundary gradient, and a nonempty
interior are already supplied by `ClassicalAnalysis.SmoothDomain`.  This is
sufficient for a counterexample to the library's formulation of the printed
scalar assertion.  Strict convexity is an additional geometric property to
prove for the chosen family; it is not asserted by this interface.

The bridge theorems in this adapter are conditional on a fourth-variation
limit. The unconditional theorem and the proof of that limit are in
`CliffordAnalysis.Hardy.SzegoDiagonals.Theorems.PlateauCounterexample`.

The false positive-real assertion formerly in `Open/` is never used.
-/

noncomputable section

open Filter Set
open scoped Topology

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingLibrary

open CliffordAnalysis ClassicalAnalysis
open CliffordAnalysis.SzegoDiagonals.ExistingClifford

/-- The dimension hypothesis expected by the existing Szegő kernel. -/
theorem kernel_dimension_bound {m : ℕ} (hm : 4 ≤ m) : 2 ≤ m :=
  le_trans (by decide : 2 ≤ 4) hm

/-- Concrete kernel API in the existing project's successor-dimension notation.
Every operation and every fact in this record comes from the actual library or
from the proved Clifford coefficient adapter. -/
def successorKernelAPI (n : ℕ) (hm : 4 ≤ n + 1) : KernelAPI (n + 1) where
  Domain := ClassicalAnalysis.SmoothDomain (n + 1)
  Value := CliffordAnalysis.EuclideanCliffordAlgebra (n + 1)
  admissible := fun D => (0 : EuclideanPoint (n + 1)) ∈ domainInner D
  diagonalAtOrigin := fun D =>
    hypersurfaceSzegoKernel D (kernel_dimension_bound hm) 0 0
  scalar := algebraMap ℝ (EuclideanCliffordAlgebra (n + 1))
  grade4 := gradeFourCoefficient (n + 1) hm
  grade4_scalar := gradeFourCoefficient_scalar (n + 1) hm
  sphereArea := (sphereMeasure (n + 1)).real Set.univ
  sphereArea_pos := sphereMeasure_real_univ_pos (Nat.succ_pos n)

/-- The same concrete API indexed by ambient dimension `m ≥ 4`. -/
def kernelAPI : (m : ℕ) → 4 ≤ m → KernelAPI m
  | 0, hm => False.elim ((by decide : ¬ (4 ≤ (0 : ℕ))) hm)
  | n + 1, hm => successorKernelAPI n hm

@[simp]
theorem kernelAPI_succ (n : ℕ) (hm : 4 ≤ n + 1) :
    kernelAPI (n + 1) hm = successorKernelAPI n hm := rfl

/-- Conditional counterexample stated entirely with the genuine library's
domains, kernel, and scalar embedding.  The displayed limit is the remaining
analytic hypothesis, not a fact assumed implicitly by `kernelAPI`. -/
theorem actual_counterexample_of_variation_limit
    {n : ℕ} (hm : 4 ≤ n + 1) (hn : 2 ≤ n + 1)
    (F : LocalizedFamilies (successorKernelAPI n hm))
    (hlimit : Tendsto (mixedCoefficient (successorKernelAPI n hm) F) atTop
      (𝓝 (GeneralDimension.normalizedCenterCoefficient (n + 1)
        ((sphereMeasure (n + 1)).real Set.univ)))) :
    ∃ D : SmoothDomain (n + 1),
      (0 : EuclideanPoint (n + 1)) ∈ domainInner D ∧
      ∀ r : ℝ, hypersurfaceSzegoKernel D hn 0 0 ≠
        algebraMap ℝ (EuclideanCliffordAlgebra (n + 1)) r := by
  set_option maxRecDepth 4096 in
    exact counterexample_of_variation_limit hm (successorKernelAPI n hm) F hlimit

/-- Negation of the printed positive-real assertion, under the same explicit
analytic hypothesis.  This theorem does not import or use the admitted claim
from the reference project's `Open` directory. -/
theorem not_printed_positive_real_of_variation_limit
    {n : ℕ} (hm : 4 ≤ n + 1) (hn : 2 ≤ n + 1)
    (F : LocalizedFamilies (successorKernelAPI n hm))
    (hlimit : Tendsto (mixedCoefficient (successorKernelAPI n hm) F) atTop
      (𝓝 (GeneralDimension.normalizedCenterCoefficient (n + 1)
        ((sphereMeasure (n + 1)).real Set.univ)))) :
    ¬ (∀ D : SmoothDomain (n + 1), ∀ x : EuclideanPoint (n + 1),
      x ∈ domainInner D → ∃ r : ℝ, 0 < r ∧
        hypersurfaceSzegoKernel D hn x x =
          algebraMap ℝ (EuclideanCliffordAlgebra (n + 1)) r) := by
  obtain ⟨D, hD, hnonscalar⟩ := actual_counterexample_of_variation_limit hm hn F hlimit
  intro hscalar
  obtain ⟨r, _, hr⟩ := hscalar D 0 hD
  exact hnonscalar r hr

end CliffordAnalysis.SzegoDiagonals.ExistingLibrary
