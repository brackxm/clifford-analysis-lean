/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SignatureMatrix
public import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# The table of the `ℝ_{p,q}`: reduction to `ℝ_{0,k}` and `ℝ_{k,0}`

[DSS92, I.2.4, table, p. 81] lists `ℝ_{p,q}` as a matrix algebra depending on `p + q` and `q − p`.
Iterating `ℝ_{p+1,q+1} ≅ ℝ_{p,q}(2)` (`sigOneOneMatrixTensorEquiv`):

* `sigDiagonalEquiv` — **`ℝ_{p,p+k} ≅ ℝ_{0,k}(2^p)`**;
* `sigDiagonalLeftEquiv` — **`ℝ_{p+k,p} ≅ ℝ_{k,0}(2^p)`**;

so each row of the table along a fixed `q − p` is the matrix algebras of size `2^{min(p,q)}` over
the entry `ℝ_{0,q−p}` (`Cl_{0,q−p}`, whose matrix models are the library's) or `ℝ_{p−q,0}`.  With
the matrix models `ℝ_{1,0} ≅ ℝ ⊕ ℝ`, `ℝ_{2,0} ≅ ℝ(2)` and `ℝ_{2+k,0} ≅ ℝ_{0,k}(2)`
(`Euclidean/SignatureMatrix.lean`, `Euclidean/SignatureSimpleOdd.lean`) and the periodicity theorem
this covers the whole table; `sigThreeZeroMatrixEquiv` is the entry `ℝ_{3,0} ≅ ℂ(2)`.

## Deviations from the source

The table is given entry by entry in the source; here as the two reductions, the matrix indices
being `Fin (2^p)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace CliffordAnalysis

/-- `A(2)(2^p) ≅ A(2^{p+1})`. -/
def matrixTwoPowEquiv (A : Type*) [Ring A] [Algebra ℝ A] (p : ℕ) :
    Matrix (Fin 2) (Fin 2) (Matrix (Fin (2 ^ p)) (Fin (2 ^ p)) A) ≃ₐ[ℝ]
      Matrix (Fin (2 ^ (p + 1))) (Fin (2 ^ (p + 1))) A :=
  (Matrix.compAlgEquiv (Fin 2) (Fin (2 ^ p)) A ℝ).trans
    (reindexAlgEquiv ℝ A (Fintype.equivOfCardEq (by simp [pow_succ, mul_comm])))

/-- **`ℝ_{p,p+k} ≅ ℝ_{0,k}(2^p)`** [DSS92, I.2.4, table, p. 81]. -/
def sigDiagonalEquiv (k : ℕ) : ∀ p : ℕ,
    SigCliffordAlgebra p (p + k) ≃ₐ[ℝ] Matrix (Fin (2 ^ p)) (Fin (2 ^ p)) (SigCliffordAlgebra 0 k)
  | 0 => (sigCliffordCongr rfl (zero_add k)).trans (matrixFinOneAlgEquiv _).symm
  | p + 1 =>
      (sigCliffordCongr (add_comm p 1) (by ring : p + 1 + k = 1 + (p + k))).trans
        ((sigOneOneMatrixTensorEquiv p (p + k)).trans
          ((AlgEquiv.mapMatrix (sigDiagonalEquiv k p)).trans (matrixTwoPowEquiv _ p)))

/-- **`ℝ_{p+k,p} ≅ ℝ_{k,0}(2^p)`** [DSS92, I.2.4, table, p. 81]. -/
def sigDiagonalLeftEquiv (k : ℕ) : ∀ p : ℕ,
    SigCliffordAlgebra (p + k) p ≃ₐ[ℝ] Matrix (Fin (2 ^ p)) (Fin (2 ^ p)) (SigCliffordAlgebra k 0)
  | 0 => (sigCliffordCongr (zero_add k) rfl).trans (matrixFinOneAlgEquiv _).symm
  | p + 1 =>
      (sigCliffordCongr (by ring : p + 1 + k = 1 + (p + k)) (add_comm p 1)).trans
        ((sigOneOneMatrixTensorEquiv (p + k) p).trans
          ((AlgEquiv.mapMatrix (sigDiagonalLeftEquiv k p)).trans (matrixTwoPowEquiv _ p)))

/-- **`ℝ_{3,0} ≅ ℂ(2)`** [DSS92, I.2.4, table, p. 81]: `ℝ_{3,0} ≅ ℝ_{0,1}(2)`, `ℝ_{0,1} ≅ ℂ`. -/
def sigThreeZeroMatrixEquiv : SigCliffordAlgebra 3 0 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (sigCliffordCongr (by norm_num : 3 = 2 + 1) rfl).trans
    ((sigTwoZeroTensorEquiv 0 1).trans
      ((Algebra.TensorProduct.congr sigTwoZeroMatrixEquiv sigZeroOneComplexEquiv).trans
        (matrixTwoTensorLeftEquiv ℂ)))

end CliffordAnalysis
