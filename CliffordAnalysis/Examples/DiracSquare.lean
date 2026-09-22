/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Smooth.Laplacian

/-!
# Worked example: a concrete monogenic polynomial is harmonic

In two spatial variables the Clifford-valued polynomial

`P = e₁ x₀ + e₀ x₁`

is monogenic: `D P = e₀ e₁ + e₁ e₀ = 0` by the anticommutation of distinct
Euclidean Clifford generators.  It is the smallest example whose monogenicity is
not a triviality — it uses a Clifford relation rather than the vanishing of a
derivative.

From there the whole vertical stack of the library is exercised on one object:

* `PolynomialHarmonic P`, via the polynomial Dirac square;
* `SmoothMonogenic` of its realization, via `Smooth.Dirac`;
* `InnerProductSpace.HarmonicAt` of its coordinate representation, i.e.
  harmonicity in *mathlib's* sense, via `polynomialMonogenic_harmonicAt`;
* `smoothLaplacian (realize P) = 0`.

The last two are the payoff of the smooth layer, since they are statements about
mathlib objects that never mention this library's own Laplacian.
-/

noncomputable section

namespace CliffordAnalysis

namespace Examples

/-- The `i`th Euclidean Clifford generator `eᵢ` in `n` spatial variables. -/
abbrev gen' (n : ℕ) (i : Fin n) : EuclideanCliffordAlgebra n :=
  CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)

/-- The degree-one Clifford polynomial `e₁ x₀ + e₀ x₁` in two spatial
variables. -/
def mixedDegreeOne : CliffordPolynomial 2 :=
  CliffordPolynomial.tmul (gen' 2 1) (MvPolynomial.X 0) +
    CliffordPolynomial.tmul (gen' 2 0) (MvPolynomial.X 1)

/-- **`e₁ x₀ + e₀ x₁` is monogenic.**  The Dirac derivative is
`e₀ e₁ + e₁ e₀`, which vanishes because distinct Euclidean Clifford generators
anticommute.  Unlike the constant monogenics this is not a `rfl` fact: the
proof consumes `CliffordFrame.gen_anticommute`. -/
theorem polynomialMonogenic_mixedDegreeOne :
    PolynomialMonogenic mixedDegreeOne := by
  rw [PolynomialMonogenic, mixedDegreeOne, polynomialDirac_add,
    polynomialDirac_tmul_X, polynomialDirac_tmul_X,
    show CliffordPolynomial.ofClifford (gen' 2 0 * gen' 2 1) +
        CliffordPolynomial.ofClifford (gen' 2 1 * gen' 2 0) =
        CliffordPolynomial.ofClifford
          (gen' 2 0 * gen' 2 1 + gen' 2 1 * gen' 2 0) from
      (TensorProduct.add_tmul _ _ _).symm,
    show gen' 2 0 * gen' 2 1 + gen' 2 1 * gen' 2 0 = 0 from
      (standardCliffordFrame 2).gen_anticommute (by decide)]
  exact CliffordPolynomial.ofClifford_zero

/-- Monogenic implies harmonic, in the polynomial layer. -/
theorem polynomialHarmonic_mixedDegreeOne :
    PolynomialHarmonic mixedDegreeOne :=
  PolynomialMonogenic.polynomialHarmonic _ polynomialMonogenic_mixedDegreeOne

/-- The realization of `e₁ x₀ + e₀ x₁` is a smooth monogenic function on
`EuclideanPoint 2`. -/
theorem smoothMonogenic_realize_mixedDegreeOne :
    SmoothMonogenic (cliffordPolynomialRealize 2 mixedDegreeOne) :=
  polynomialMonogenic_realize_smoothMonogenic polynomialMonogenic_mixedDegreeOne

/-- The realization is annihilated by the smooth Laplacian. -/
theorem smoothLaplacian_realize_mixedDegreeOne :
    smoothLaplacian (cliffordPolynomialRealize 2 mixedDegreeOne) = 0 :=
  smoothMonogenic_realize_mixedDegreeOne.smoothLaplacian_eq_zero

/-- **Harmonic in mathlib's sense.**  The finite real coordinate
representation of the realization of `e₁ x₀ + e₀ x₁` is
`InnerProductSpace.HarmonicAt` at every point of `EuclideanSpace ℝ (Fin 2)`.

This is the statement the smooth layer exists to make: nothing in it refers to
the polynomial Laplacian of this library. -/
theorem harmonicAt_realize_mixedDegreeOne (y : EuclideanSpace ℝ (Fin 2)) :
    InnerProductSpace.HarmonicAt
      (cliffordCoordinatesL2 (cliffordPolynomialRealize 2 mixedDegreeOne)) y :=
  polynomialMonogenic_harmonicAt polynomialMonogenic_mixedDegreeOne y

/-! ### The degree-one Fueter variable, through the same stack

The boundary datum of the Fueter variable `CK(x₀) = x₀ - t e₀` is the
coordinate polynomial `x₀`, which is *not* monogenic; this is why the CK
extension has a genuine `t e₀` correction.  What is monogenic in the boundary
layer is any constant. -/

/-- Constants are monogenic: the smallest monogenic polynomials.  Recorded so
that the contrast with `mixedDegreeOne` is explicit — this one *is* true by
the way `polynomialDirac` is defined. -/
theorem polynomialMonogenic_ofClifford
    (a : EuclideanCliffordAlgebra 2) :
    PolynomialMonogenic (CliffordPolynomial.ofClifford a) :=
  polynomialDirac_ofClifford a

/-- A constant Clifford polynomial realizes to a mathlib-harmonic function. -/
theorem harmonicAt_realize_ofClifford
    (a : EuclideanCliffordAlgebra 2) (y : EuclideanSpace ℝ (Fin 2)) :
    InnerProductSpace.HarmonicAt
      (cliffordCoordinatesL2
        (cliffordPolynomialRealize 2 (CliffordPolynomial.ofClifford a))) y :=
  polynomialMonogenic_harmonicAt (polynomialMonogenic_ofClifford a) y

end Examples

end CliffordAnalysis
