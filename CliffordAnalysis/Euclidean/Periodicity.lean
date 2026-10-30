/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.MatrixTable
public import Mathlib.Data.Matrix.Composition
public import Mathlib.RingTheory.MatrixAlgebra

/-!
# `Cl_{0,8k+r} ≅ Cl_{0,r}(16ᵏ)`

[DSS92, I.2.4, p. 80]: by the periodicity theorem all `R_{p,q}` may be constructed from those with
`p + q ≤ 8`. Here, for `p = 0`: `Cl_{0,8+n}` is the algebra of `16 × 16` matrices over
`Cl_{0,n}` (`cliffordPeriodicityMatrixAlgEquiv`), and iterating, `Cl_{0,8k+r}` is the algebra of
`16ᵏ × 16ᵏ` matrices over `Cl_{0,r}` (`cliffordPeriodicityPowEquiv`), so every `Cl_{0,n}` is the
matrix algebra of size `16^⌊n/8⌋` over `Cl_{0,n mod 8}` (`cliffordMatrixEquiv`), the latter, for
`n mod 8 ≥ 1`, in the table of `Euclidean/MatrixTable.lean`. For example `Cl_{0,8k+6} ≅ ℝ(8 · 16ᵏ)`
(`cliffordSixMod8Equiv`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra TensorProduct Matrix

namespace CliffordAnalysis

/-- The index type of `ℝ(16)`. -/
abbrev SixteenIndex := Fin 2 × Fin 2 × Fin 2 × Fin 2

/-- **`Cl_{0,8+n} ≅ Cl_{0,n}(16)`**: periodicity, the tensor factor `ℝ(16)` absorbed into
matrices. -/
def cliffordPeriodicityMatrixAlgEquiv (n : ℕ) :
    EuclideanCliffordAlgebra (8 + n) ≃ₐ[ℝ]
      Matrix SixteenIndex SixteenIndex (EuclideanCliffordAlgebra n) :=
  (cliffordPeriodicityMatrixEquiv n).trans (matrixEquivTensor SixteenIndex ℝ _).symm

theorem card_sixteenIndex_mul (k : ℕ) :
    Fintype.card (SixteenIndex × Fin (16 ^ k)) = Fintype.card (Fin (16 ^ (k + 1))) := by
  simp [pow_succ]
  ring

/-- `A(1) ≅ A`, with the `Fintype` instance of `Fin 1`. -/
def matrixFinOneAlgEquiv (A : Type*) [Ring A] [Algebra ℝ A] : Matrix (Fin 1) (Fin 1) A ≃ₐ[ℝ] A where
  toFun M := M 0 0
  invFun a := Matrix.of fun _ _ => a
  left_inv M := by ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := rfl
  map_mul' M N := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  commutes' r := by simp [Matrix.algebraMap_matrix_apply]

/-- **`Cl_{0,8k+r} ≅ Cl_{0,r}(16ᵏ)`** [DSS92, I.2.4, p. 80]. -/
def cliffordPeriodicityPowEquiv : (k r : ℕ) →
    EuclideanCliffordAlgebra (8 * k + r) ≃ₐ[ℝ]
      Matrix (Fin (16 ^ k)) (Fin (16 ^ k)) (EuclideanCliffordAlgebra r)
  | 0, r => (euclideanCliffordCongr (by omega : 8 * 0 + r = r)).trans (matrixFinOneAlgEquiv _).symm
  | k + 1, r =>
    (euclideanCliffordCongr (by omega : 8 * (k + 1) + r = 8 + (8 * k + r))).trans <|
      (cliffordPeriodicityMatrixAlgEquiv (8 * k + r)).trans <|
        (AlgEquiv.mapMatrix (cliffordPeriodicityPowEquiv k r)).trans <|
          (compAlgEquiv SixteenIndex (Fin (16 ^ k)) _ ℝ).trans <|
            reindexAlgEquiv ℝ _ (Fintype.equivOfCardEq (card_sixteenIndex_mul k))

/-- **Every `Cl_{0,n}` is a matrix algebra over `Cl_{0,n mod 8}`**, of size `16^⌊n/8⌋`. -/
def cliffordMatrixEquiv (n : ℕ) :
    EuclideanCliffordAlgebra n ≃ₐ[ℝ]
      Matrix (Fin (16 ^ (n / 8))) (Fin (16 ^ (n / 8))) (EuclideanCliffordAlgebra (n % 8)) :=
  (euclideanCliffordCongr (Nat.div_add_mod n 8).symm).trans (cliffordPeriodicityPowEquiv _ _)

/-- `Cl_{0,8k+6} ≅ ℝ(8 · 16ᵏ)`. -/
def cliffordSixMod8Equiv (k : ℕ) :
    EuclideanCliffordAlgebra (8 * k + 6) ≃ₐ[ℝ]
      Matrix (Fin (16 ^ k) × (Fin 2 × Fin 2 × Fin 2)) (Fin (16 ^ k) × (Fin 2 × Fin 2 × Fin 2)) ℝ :=
  (cliffordPeriodicityPowEquiv k 6).trans <|
    (AlgEquiv.mapMatrix cliffordSixEquiv).trans (compAlgEquiv _ _ _ ℝ)

end CliffordAnalysis
