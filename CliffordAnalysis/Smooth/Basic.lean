/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Euclidean.Basis
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Smooth Euclidean Clifford-valued functions

The Clifford algebra used by this project is deliberately algebraic and carries no
chosen analytic norm.  For smooth analysis we therefore transport through the finite
real basis `euclideanCliffordBasis` to the finite Pi-space
`Finset (Fin n) → ℝ`, which has its canonical normed-space structure.

Thus a Clifford-valued map is called smooth precisely when its coordinate map in this
basis is `C^∞`.  No arbitrary norm is introduced on the Clifford algebra itself.
-/

open scoped ContDiff

noncomputable section

namespace CliffordAnalysis

/-- Euclidean points in dimension `n`, written in coordinates. -/
abbrev EuclideanPoint (n : ℕ) := Fin n → ℝ

/-- Finite real coordinate space of the canonical Euclidean Clifford basis. -/
abbrev EuclideanCliffordCoordinates (n : ℕ) := Finset (Fin n) → ℝ

/-- The canonical real-linear coordinate equivalence for the Euclidean Clifford algebra. -/
def euclideanCliffordCoordinateEquiv (n : ℕ) :
    EuclideanCliffordAlgebra n ≃ₗ[ℝ] EuclideanCliffordCoordinates n :=
  (euclideanCliffordBasis n).repr ≪≫ₗ
    Finsupp.linearEquivFunOnFinite ℝ ℝ (Finset (Fin n))

/-- A Clifford-valued Euclidean function is smooth when its canonical finite coordinate
representation is smooth. -/
def CliffordSmooth {n : ℕ}
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ContDiff ℝ ∞ (fun x => euclideanCliffordCoordinateEquiv n (f x))

/-- The type of smooth Euclidean Clifford-valued functions, with smoothness understood
through the canonical finite Clifford basis. -/
def SmoothCliffordFunction (n : ℕ) :=
  {f : EuclideanPoint n → EuclideanCliffordAlgebra n // CliffordSmooth f}

end CliffordAnalysis
