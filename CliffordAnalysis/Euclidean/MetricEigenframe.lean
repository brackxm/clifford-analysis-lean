/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.MetricClifford

/-!
# The eigenframe of a metric tensor

[BDeSS06f, §2.3]: for a symmetric positive definite `G = (g_{jk})` on `ℝᵐ` there is an orthogonal
matrix `A` with `AᵀGA = diag(λ₁, …, λₘ)`, `λⱼ > 0` the eigenvalues of `G`. In the model of
`CliffordAnalysis/Euclidean/MetricClifford.lean`:

* `metricEigenvalue hG j = λⱼ` (`metricEigenvalue_pos`), `metricEigenMatrix hG = A`
  (`metricEigenMatrix_transpose_mul_self`, `metricEigenMatrix_mul_transpose`),
  `transpose_mul_mul_metricEigenMatrix` — **`AᵀGA = diag(λ)`**;
* `metricEigenScale hG = P = diag(√λ₁, …, √λₘ)`, `metricEigenFactor hG = PAᵀ`, with
  `(PAᵀ)ᵀ(PAᵀ) = G` (`metricEigenFactor_transpose_mul_self`);
* `metricEigenBasis hG j = Eⱼ = ∑ₖ Aₖⱼ eₖ`, `metricOrthoFrame hG j = ηⱼ = Eⱼ/√λⱼ`,
  `metricPrimeCoord hG x = x' = PAᵀx`;
* `det_eq_prod_metricEigenvalue` — **`det G = λ₁ ⋯ λₘ`**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}

/-- **The eigenvalues** `λⱼ` of the metric tensor. -/
def metricEigenvalue (hG : G.PosDef) (j : Fin m) : ℝ := hG.isHermitian.eigenvalues j

theorem metricEigenvalue_pos (hG : G.PosDef) (j : Fin m) : 0 < metricEigenvalue hG j :=
  hG.eigenvalues_pos j

/-- **The orthogonal matrix `A`** whose columns are eigenvectors of `G`. -/
def metricEigenMatrix (hG : G.PosDef) : Matrix (Fin m) (Fin m) ℝ :=
  (hG.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)

theorem metricEigenMatrix_transpose_mul_self (hG : G.PosDef) :
    (metricEigenMatrix hG)ᵀ * metricEigenMatrix hG = 1 := by
  have := Unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary
  simpa [metricEigenMatrix, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

theorem metricEigenMatrix_mul_transpose (hG : G.PosDef) :
    metricEigenMatrix hG * (metricEigenMatrix hG)ᵀ = 1 := by
  have := Unitary.coe_mul_star_self hG.isHermitian.eigenvectorUnitary
  simpa [metricEigenMatrix, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

/-- **`AᵀGA = diag(λ₁, …, λₘ)`**. -/
theorem transpose_mul_mul_metricEigenMatrix (hG : G.PosDef) :
    (metricEigenMatrix hG)ᵀ * G * metricEigenMatrix hG = diagonal (metricEigenvalue hG) := by
  have h := hG.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  rw [show metricEigenvalue hG = hG.isHermitian.eigenvalues from rfl]
  simpa [metricEigenMatrix, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h

/-- **`G = A diag(λ) Aᵀ`**. -/
theorem eq_metricEigenMatrix_mul_diagonal (hG : G.PosDef) :
    G = metricEigenMatrix hG * diagonal (metricEigenvalue hG) * (metricEigenMatrix hG)ᵀ := by
  rw [← transpose_mul_mul_metricEigenMatrix hG]
  simp only [← Matrix.mul_assoc, metricEigenMatrix_mul_transpose, Matrix.one_mul]
  rw [Matrix.mul_assoc, metricEigenMatrix_mul_transpose, Matrix.mul_one]

/-- **`det G = λ₁ ⋯ λₘ`**. -/
theorem det_eq_prod_metricEigenvalue (hG : G.PosDef) : G.det = ∏ j, metricEigenvalue hG j := by
  simpa [metricEigenvalue] using hG.isHermitian.det_eq_prod_eigenvalues

theorem det_pos_of_posDef (hG : G.PosDef) : 0 < G.det := by
  rw [det_eq_prod_metricEigenvalue hG]
  exact Finset.prod_pos fun j _ => metricEigenvalue_pos hG j

/-- **`P = diag(√λ₁, …, √λₘ)`**. -/
def metricEigenScale (hG : G.PosDef) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal fun j => √(metricEigenvalue hG j)

/-- **The factor `PAᵀ`**: `x' = PAᵀx`. -/
def metricEigenFactor (hG : G.PosDef) : Matrix (Fin m) (Fin m) ℝ :=
  metricEigenScale hG * (metricEigenMatrix hG)ᵀ

theorem metricEigenScale_mul_self (hG : G.PosDef) :
    metricEigenScale hG * metricEigenScale hG = diagonal (metricEigenvalue hG) := by
  rw [metricEigenScale, diagonal_mul_diagonal]
  congr 1
  funext j
  exact Real.mul_self_sqrt (metricEigenvalue_pos hG j).le

/-- **`(PAᵀ)ᵀ(PAᵀ) = G`**. -/
theorem metricEigenFactor_transpose_mul_self (hG : G.PosDef) :
    (metricEigenFactor hG)ᵀ * metricEigenFactor hG = G := by
  rw [metricEigenFactor, transpose_mul, transpose_transpose,
    show (metricEigenScale hG)ᵀ = metricEigenScale hG from diagonal_transpose _,
    Matrix.mul_assoc, ← Matrix.mul_assoc (metricEigenScale hG), metricEigenScale_mul_self,
    ← Matrix.mul_assoc, ← eq_metricEigenMatrix_mul_diagonal hG]

/-- **The eigenbasis** `Eⱼ = ∑ₖ Aₖⱼ eₖ`, i.e. `(E_j) = (e_j)A`. -/
def metricEigenBasis (hG : G.PosDef) (j : Fin m) : EuclideanCliffordAlgebra m :=
  ∑ k, metricEigenMatrix hG k j • metricBasis G k

/-- **The orthonormal frame** `ηⱼ = Eⱼ/√λⱼ`. -/
def metricOrthoFrame (hG : G.PosDef) (j : Fin m) : EuclideanCliffordAlgebra m :=
  (√(metricEigenvalue hG j))⁻¹ • metricEigenBasis hG j

/-- **The co-ordinates `x' = PAᵀx`** with respect to the orthonormal frame. -/
def metricPrimeCoord (hG : G.PosDef) (x : Fin m → ℝ) : Fin m → ℝ :=
  metricEigenFactor hG *ᵥ x

theorem metricEigenBasis_eq_metricVector (hG : G.PosDef) (j : Fin m) :
    metricEigenBasis hG j = metricVector G (metricEigenMatrix hG *ᵥ Pi.single j 1) := by
  rw [metricVector_eq_sum, metricEigenBasis]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp [mulVec, dotProduct, Pi.single_apply]

end CliffordAnalysis
