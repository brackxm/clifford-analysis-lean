/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Algebra.Frame

/-!
# The algebraic Dirac operator

This file deliberately separates the Clifford-algebra calculation from analysis.
The operators `d i` stand for commuting coordinate derivatives. Later they can be
instantiated by derivatives on smooth Clifford-valued functions or by polynomial
partial derivatives.

## References

For the Euclidean Dirac operator and monogenic function theory, see [BDS82] and [DSS92]
in the repository README.
-/

open scoped BigOperators

namespace CliffordAnalysis

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
variable {ι : Type*} [Fintype ι]
variable {Q : QuadraticForm ℝ M}
variable {X : Type*} [AddCommGroup X] [Module (CliffordAlgebra Q) X]

/-- The Dirac operator `D = ∑ i, eᵢ ∂ᵢ`. -/
def dirac
    (F : CliffordFrame Q ι)
    (d : ι → X →ₗ[CliffordAlgebra Q] X)
    (f : X) : X :=
  ∑ i, CliffordAlgebra.ι Q (F.vec i) • d i f

/-- The coordinate Laplacian `Δ = ∑ i, ∂ᵢ²`. -/
def coordinateLaplacian
    (d : ι → X →ₗ[CliffordAlgebra Q] X)
    (f : X) : X :=
  ∑ i, d i (d i f)

end CliffordAnalysis
