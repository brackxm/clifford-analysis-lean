/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Euclidean.Frame
import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.StdBasis

/-!
# The canonical real basis of the Euclidean Clifford algebra

This file fixes the canonical finite real basis of `Cl_{0,n}`, indexed by finite
subsets of the standard coordinate basis, by transporting the standard
exterior-algebra basis through `CliffordAlgebra.equivExterior`.

The basis is used by two otherwise independent layers: the explicit polynomial
monomial bases in `CliffordAnalysis.Polynomial.MonomialBasis`, and the
basis-coordinate smoothness model in `CliffordAnalysis.Smooth.Basic`.  Keeping
it here lets the smooth layer avoid depending on the Cauchy–Kovalevskaya
development.
-/

noncomputable section

namespace CliffordAnalysis

/-- The standard Euclidean vector-space basis used to coordinatize the
Clifford algebra. -/
def euclideanVectorBasis (n : ℕ) :
    Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  Pi.basisFun ℝ (Fin n)

@[simp]
theorem euclideanVectorBasis_apply
    {n : ℕ} (i : Fin n) :
    euclideanVectorBasis n i = standardBasisVector i := by
  classical
  simp [euclideanVectorBasis, standardBasisVector]

/-- A canonical real basis of the Euclidean Clifford algebra, indexed by finite
subsets of the standard coordinate basis.  It is obtained by transporting the
standard exterior-algebra basis through the Clifford/exterior linear equivalence.

**It is not identified with the Clifford monomials.**  The index set
`Finset (Fin n)` invites reading `euclideanCliffordBasis n s` as the ordered
product `e_{i₁} ⋯ e_{i_k}` over `s`.  That identification is nowhere proved in
this library, and it is not free: `CliffordAlgebra.equivExterior` is a *linear*
equivalence, not an algebra map, so the transported basis carries no product
formula here.  The only structural fact available is
`euclideanCliffordBasis_empty`, that `basis ∅ = 1`.

The consequences are recorded here rather than only downstream, where they are
easy to miss.  Every "explicit" basis written `e_S ⊗ x^α` —
`Polynomial/MonomialBasis.lean`, `Polynomial/DegreeOneBasis.lean`,
`Polynomial/HomogeneousBasis.lean`, `CK/Basis.lean`, `CK/FueterBasis.lean` — is
explicit only up to this unidentified transport, and `cliffordScalarCoord`
(`Scalar/Fischer.lean`) is "the grade-zero coordinate" in the same qualified
sense.  Nothing proved about those objects is wrong; what a reader may not
assume is the monomial formula. -/
def euclideanCliffordBasis (n : ℕ) :
    Module.Basis (Finset (Fin n)) ℝ (EuclideanCliffordAlgebra n) :=
  ((euclideanVectorBasis n).ExteriorAlgebra).map
    (CliffordAlgebra.equivExterior (euclideanQuadraticForm n)).symm

/-- The empty Clifford-basis coordinate is the scalar unit. -/
@[simp]
theorem euclideanCliffordBasis_empty (n : ℕ) :
    euclideanCliffordBasis n ∅ = 1 := by
  classical
  simp [euclideanCliffordBasis, ExteriorAlgebra.basis_apply]

/-- The Euclidean Clifford algebra is finite-dimensional over `ℝ`, by its canonical basis. -/
instance euclideanCliffordAlgebraModuleFinite (n : ℕ) :
    Module.Finite ℝ (EuclideanCliffordAlgebra n) :=
  Module.Finite.of_basis (euclideanCliffordBasis n)

/-- `dim_ℝ Cl_{0,n} = 2 ^ n`: the canonical basis is indexed by the subsets of `Fin n`. -/
theorem finrank_euclideanCliffordAlgebra (n : ℕ) :
    Module.finrank ℝ (EuclideanCliffordAlgebra n) = 2 ^ n := by
  rw [Module.finrank_eq_card_basis (euclideanCliffordBasis n), Fintype.card_finset,
    Fintype.card_fin]

/-- The Euclidean Clifford generators are nonzero.  If `eᵢ` vanished then
`eᵢ² = -1` would force `1 = 0`. -/
theorem generator_ne_zero {n : ℕ} (i : Fin n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) ≠ 0 := by
  intro hzero
  have hsq : CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) =
      -1 := (standardCliffordFrame n).gen_sq i
  rw [hzero, mul_zero] at hsq
  exact one_ne_zero (neg_eq_zero.mp hsq.symm)

end CliffordAnalysis
