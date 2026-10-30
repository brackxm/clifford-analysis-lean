/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Coordinate derivatives of Euclidean Clifford-valued functions

Coordinate differentiation is defined along the affine coordinate line through a point.
For Clifford-valued functions the operation is performed in the canonical finite real
coordinate space and then transported back through `euclideanCliffordCoordinateEquiv`.

For a smooth map this is the usual coordinate partial derivative.  Defining it this way
keeps all analytic differentiation in real normed spaces and introduces no norm on the
Clifford algebra itself.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- The `i`th coordinate derivative of a scalar-valued Euclidean function. -/
def smoothScalarPartial {n : ℕ} (i : Fin n)
    (f : EuclideanPoint n → ℝ) : EuclideanPoint n → ℝ :=
  fun x => deriv (fun t : ℝ => f (Function.update x i t)) (x i)

/-- The `i`th coordinate derivative of a Clifford-valued Euclidean function,
computed coordinatewise in the canonical finite Clifford basis. -/
def smoothPartial {n : ℕ} (i : Fin n)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x =>
    (euclideanCliffordCoordinateEquiv n).symm
      (fun s =>
        deriv
          (fun t : ℝ =>
            euclideanCliffordCoordinateEquiv n (f (Function.update x i t)) s)
          (x i))

end CliffordAnalysis
