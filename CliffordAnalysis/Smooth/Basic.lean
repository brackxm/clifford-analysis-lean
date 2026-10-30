/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Euclidean.Basis
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Smooth Euclidean Clifford-valued functions

The Clifford algebra used by this project is deliberately algebraic and carries no
chosen analytic norm.  For smooth analysis we therefore transport through the finite
real basis `euclideanCliffordBasis` to the finite Pi-space
`Finset (Fin n) → ℝ`, which has its canonical normed-space structure.

Thus a Clifford-valued map is called smooth precisely when its coordinate map in this
basis is `C^∞`, and `C^k` precisely when that coordinate map is `C^k`.  No arbitrary norm is
introduced on the Clifford algebra itself.
-/

@[expose] public section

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

/-- The vector `y ∈ ℝⁿ` as an element of the Clifford algebra, in coordinates, as a continuous
linear map. -/
def ckVectorCoordCLM (n : ℕ) : EuclideanPoint n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
      CliffordAlgebra.ι (euclideanQuadraticForm n))

theorem ckVectorCoordCLM_apply {n : ℕ} (y : EuclideanPoint n) :
    ckVectorCoordCLM n y =
      euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) y) := rfl

/-- A Clifford-valued Euclidean function is smooth when its canonical finite coordinate
representation is smooth. -/
def CliffordSmooth {n : ℕ}
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ContDiff ℝ ∞ (fun x => euclideanCliffordCoordinateEquiv n (f x))

/-- A Clifford-valued Euclidean function is `C^k` when its canonical finite coordinate
representation is `C^k`.  This is `CliffordSmooth` at finite regularity: the classical
statements of Clairaut's theorem and of `D² = -Δ` are `C²` statements, and they are proved at
that regularity (`smoothPartial_comm_of_cliffordContDiff`, `smoothDirac_sq_of_cliffordContDiff`). -/
def CliffordContDiff {n : ℕ} (k : ℕ)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ContDiff ℝ k (fun x => euclideanCliffordCoordinateEquiv n (f x))

/-- The type of smooth Euclidean Clifford-valued functions, with smoothness understood
through the canonical finite Clifford basis. -/
def SmoothCliffordFunction (n : ℕ) :=
  {f : EuclideanPoint n → EuclideanCliffordAlgebra n // CliffordSmooth f}

/-- `∑ᵢ xᵢ²`, the squared Euclidean norm in coordinates.  `EuclideanPoint n` carries the sup norm,
so this is not `‖x‖ ^ 2`.  The one definition of `|x|²` on `EuclideanPoint n`: the smooth layer,
the axial calculus (`euclideanSqNorm`, an alias) and the sphere all use it. -/
def euclideanNormSq {n : ℕ} (x : EuclideanPoint n) : ℝ :=
  ∑ i, x i ^ 2

/-- `|x|²` is smooth. -/
theorem contDiff_euclideanNormSq {n : ℕ} : ContDiff ℝ ∞ (euclideanNormSq (n := n)) :=
  ContDiff.sum fun k _ => (contDiff_apply ℝ (fun _ => ℝ) k).pow 2

/-- The Gaussian `γ(x) = e^{−|x|²/2}`; with `x² = −|x|²` this is the source's `e^{x²/2}`.
Defined here, with `|x|²`, so that integration on `ℝⁿ` does not depend on the Clifford–Hermite
layer that introduced it (`Smooth/Rodrigues.lean`). -/
def gaussian {n : ℕ} (x : EuclideanPoint n) : ℝ :=
  Real.exp (-euclideanNormSq x / 2)

/-- The Gaussian is positive. -/
theorem gaussian_pos {n : ℕ} (x : EuclideanPoint n) : 0 < gaussian x := Real.exp_pos _

open Filter Topology Set in
theorem nhdsWithin_fst_pos_neBot {n : ℕ} (x : EuclideanPoint n) :
    (𝓝[{p : ℝ × EuclideanPoint n | 0 < p.1}] (0, x)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have : {p : ℝ × EuclideanPoint n | 0 < p.1} = Ioi 0 ×ˢ univ := by ext; simp
  rw [this, closure_prod_eq, closure_Ioi, closure_univ]
  exact ⟨Set.mem_Ici.2 le_rfl, mem_univ _⟩

open Filter Topology Set in
theorem nhdsWithin_fst_neg_neBot {n : ℕ} (x : EuclideanPoint n) :
    (𝓝[{p : ℝ × EuclideanPoint n | p.1 < 0}] (0, x)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have : {p : ℝ × EuclideanPoint n | p.1 < 0} = Iio 0 ×ˢ univ := by ext; simp
  rw [this, closure_prod_eq, closure_Iio, closure_univ]
  exact ⟨Set.mem_Iic.2 le_rfl, mem_univ _⟩

end CliffordAnalysis
