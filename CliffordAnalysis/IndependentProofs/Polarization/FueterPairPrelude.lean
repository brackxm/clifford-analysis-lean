/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Symmetrized

/-!
# The Fueter pair obstruction

`ckFueterPairObstruction u a v b w` is the ordered product `W(u) [e_b, z_a] W(v) W(w)`: the term
that marking an earlier letter `a` and a later letter `b` contributes to `ckDirac` of the word
`u ++ a :: v ++ b :: w`.  That reading is a theorem rather than a convention —
`ckDirac_ckFueterWordProduct` in `IndependentProofs/Polarization/DiracExpansion.lean` proves that `ckDirac` of an
ordered word is the sum of these obstructions over its pair contexts.  The one fact proved here
is antisymmetry under exchanging the two marked letters, which is what the context-swap
cancellation runs on.
-/

@[expose] public section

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
