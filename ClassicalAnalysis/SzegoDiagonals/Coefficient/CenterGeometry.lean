/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Coefficient.FiniteCoefficient
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

/-!
# Geometry of the four explicit centers

This module identifies the squared-distance table used by `FiniteCoefficient`
with four explicit vectors in `ℝ⁴`. The geometry is finite coordinate algebra:
all vectors are unit vectors, are distinct, and have positive oriented
determinant `sqrt 22 / 6`. No domain, bump, integration, or shape-variation
result is assumed here, and there are no `sorry` declarations.
-/

noncomputable section

namespace ClassicalAnalysis.SzegoDiagonals.CenterGeometry

/-- Rows are the four center vectors; indices start at zero. -/
def centers : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     1 / 2, 1 / 3, 1 / 6, Real.sqrt 22 / 6]

/-- The ordinary Euclidean squared distance, expressed in coordinates. -/
def squaredDistance (i j : Fin 4) : ℝ :=
  ∑ k : Fin 4, (centers i k - centers j k) ^ 2

theorem centers_unit (i : Fin 4) : ∑ k : Fin 4, (centers i k) ^ 2 = 1 := by
  have hs : (Real.sqrt (22 : ℝ)) ^ 2 = 22 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> norm_num [centers, Fin.sum_univ_four, div_pow, hs]

/-- Every entry of the rational table is the actual squared distance of the
corresponding explicit center vectors. -/
theorem squaredDistance_eq (i j : Fin 4) :
    squaredDistance i j = (FiniteCoefficient.sqDistance i j : ℝ) := by
  have hs : (Real.sqrt (22 : ℝ)) ^ 2 = 22 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    norm_num [squaredDistance, centers, Fin.sum_univ_four,
      FiniteCoefficient.sqDistance, div_pow, hs]

theorem squaredDistance_pos {i j : Fin 4} (hij : i ≠ j) :
    0 < squaredDistance i j := by
  rw [squaredDistance_eq]
  fin_cases i <;> fin_cases j <;> norm_num at hij <;>
    norm_num [FiniteCoefficient.sqDistance]

theorem centers_injective : Function.Injective centers := by
  intro i j h
  by_contra hij
  have hz : squaredDistance i j = 0 := by simp [squaredDistance, h]
  exact (ne_of_gt (squaredDistance_pos hij)) hz

theorem centers_lowerTriangular : centers.IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [centers]

/-- The orientation factor used in the finite chain calculation is the
determinant of the actual center vectors. -/
theorem centers_det : Matrix.det centers = Real.sqrt 22 / 6 := by
  rw [Matrix.det_of_isLowerTriangular centers centers_lowerTriangular]
  norm_num [Fin.prod_univ_four, centers]

theorem centers_det_pos : 0 < Matrix.det centers := by
  rw [centers_det]
  positivity

/-- Combining the verified center geometry with the verified 24-term sum. -/
theorem geometricCoefficient_eq :
    Matrix.det centers * (FiniteCoefficient.signedSum4 : ℝ) =
      27 * Real.sqrt 22 / 500 := by
  rw [centers_det, FiniteCoefficient.signedSum4_real]
  ring

theorem geometricCoefficient_pos :
    0 < Matrix.det centers * (FiniteCoefficient.signedSum4 : ℝ) := by
  rw [geometricCoefficient_eq]
  positivity


end ClassicalAnalysis.SzegoDiagonals.CenterGeometry
