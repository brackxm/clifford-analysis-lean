/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.CK.Symmetrized

/-!
# General Fueter pair-obstruction prelude

This file keeps the arbitrary-degree pair-expansion infrastructure separate
from the stable classical `CK.Symmetrized` API.  In particular it avoids
putting experimental permutation-recursion code in the core symmetrized file.

-/

noncomputable section

namespace CliffordAnalysis

/-- Local instance-pinned restatement of `mul_neg` for CK polynomials. -/
private theorem ckGeneralMulNeg
    {n : ℕ} (F G : CKPolynomial n) : F * (-G) = -(F * G) :=
  mul_neg F G

/-- Local instance-pinned restatement of `neg_mul` for CK polynomials. -/
private theorem ckGeneralNegMul
    {n : ℕ} (F G : CKPolynomial n) : (-F) * G = -(F * G) :=
  neg_mul F G

/-- Recursive expansion of a generator commutator through a Fueter word. -/
def ckFueterWordCommutatorExpansion
    {n : ℕ} (i : Fin n) : List (Fin n) → CKPolynomial n
  | [] => 0
  | j :: l =>
      ckGeneratorCommutator i (ckFueterVariable j) * ckFueterWordProduct l +
        ckFueterVariable j * ckFueterWordCommutatorExpansion i l

@[simp]
theorem ckFueterWordCommutatorExpansion_nil
    {n : ℕ} (i : Fin n) :
    ckFueterWordCommutatorExpansion i ([] : List (Fin n)) = 0 := rfl

@[simp]
theorem ckFueterWordCommutatorExpansion_cons
    {n : ℕ} (i j : Fin n) (l : List (Fin n)) :
    ckFueterWordCommutatorExpansion i (j :: l) =
      ckGeneratorCommutator i (ckFueterVariable j) * ckFueterWordProduct l +
        ckFueterVariable j * ckFueterWordCommutatorExpansion i l := rfl

/-- Arbitrary-degree commutator formula for an ordered Fueter word. -/
theorem ckGeneratorCommutator_ckFueterWordProduct
    {n : ℕ} (i : Fin n) (l : List (Fin n)) :
    ckGeneratorCommutator i (ckFueterWordProduct l) =
      ckFueterWordCommutatorExpansion i l := by
  induction l with
  | nil =>
      rw [ckFueterWordProduct_nil, ckGeneratorCommutator_one]
      rfl
  | cons j l ih =>
      rw [ckGeneratorCommutator_ckFueterWordProduct_cons, ih]
      rfl

/-- The contribution of one selected ordered pair of letters. -/
def ckFueterPairObstruction
    {n : ℕ} (u : List (Fin n)) (a : Fin n) (v : List (Fin n))
    (b : Fin n) (w : List (Fin n)) : CKPolynomial n :=
  ckFueterWordProduct u *
    ckGeneratorCommutator b (ckFueterVariable a) *
      ckFueterWordProduct v * ckFueterWordProduct w

/-- Swapping the two selected letters negates a pair obstruction. -/
theorem ckFueterPairObstruction_swap
    {n : ℕ} (u : List (Fin n)) (a : Fin n) (v : List (Fin n))
    (b : Fin n) (w : List (Fin n)) :
    ckFueterPairObstruction u a v b w =
      -ckFueterPairObstruction u b v a w := by
  rw [ckFueterPairObstruction, ckFueterPairObstruction,
    ckGeneratorCommutator_ckFueterVariable_swap b a]
  simp only [ckGeneralMulNeg, ckGeneralNegMul, mul_assoc]

end CliffordAnalysis
