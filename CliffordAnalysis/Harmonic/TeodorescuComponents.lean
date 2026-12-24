/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyTransform
public import ClassicalAnalysis.PotentialTheory.TeodorescuComponents

/-!
# The fundamental solution as the sum of its components

[BDeSLES12b, §1]: the fundamental solution `E = ∑_α E_α e_α` of the Dirac operator on `ℝ^m`, with
the scalar components `E_α(z) = −(1/a_m) z_α/|z|^m` (`fundamentalSolutionComp`,
`fundamentalSolution_eq_sum`).  The components and the Teodorescu transform they define, its
derivatives, principal values and finite parts, are
`ClassicalAnalysis/PotentialTheory/TeodorescuComponents.lean`, split from this file on 2026-12-02
(to the Clifford-free library).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-- `E = ∑_α E_α e_α`. -/
theorem fundamentalSolution_eq_sum (z : EuclideanPoint m) :
    fundamentalSolution m z = ∑ α, fundamentalSolutionComp m α z •
      CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector α) := by
  rw [fundamentalSolution, cauchyKernel, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [smul_smul, fundamentalSolutionComp]

end CliffordAnalysis
