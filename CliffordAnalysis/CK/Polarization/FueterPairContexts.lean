/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.CK.Polarization.FueterPairPrelude

/-!
# Pair contexts for general Fueter words

This module contains the explicit finite list on which the sign-reversing
pair-context swap acts.  It also keeps the analytic obstruction
`ckFueterPermutationPairSum` available, but deliberately does **not** identify
that analytic obstruction with the context sum here.

An earlier version tried to prove a left-recursive formula

`D (z_i W) = z_i D W + [e_i, W]`.

That formula has the commutator orientation wrong already in degree two: the
proved right-product rule gives

`D (z_i z_j) = [e_j, z_i] = -[e_i, z_j]`.

The context tuples below use the correct orientation `C_b(z_a)` for positions
`a` before `b`.  The purely combinatorial context-swap invariance therefore
remains meaningful and can be verified independently.  Reconnecting the
context sum to the analytic Dirac obstruction requires a correctly oriented
positional expansion and is intentionally left as a separate proof obligation.
-/

noncomputable section

namespace CliffordAnalysis

/-- The analytic obstruction to monogenicity of the unnormalised symmetrized
Fueter sum.  Keeping this definition directly analytic avoids baking an
incorrect ordered-word recursion into the API. -/
def ckFueterPermutationPairSum
    {n : ℕ} (l : List (Fin n)) : CKPolynomial n :=
  ckDirac (ckFueterSymmetrizedSum l)

/-- The analytic obstruction depends only on the multiset of letters. -/
theorem ckFueterPermutationPairSum_of_perm
    {n : ℕ} {l m : List (Fin n)} (h : l.Perm m) :
    ckFueterPermutationPairSum l = ckFueterPermutationPairSum m := by
  apply congrArg ckDirac
  unfold ckFueterSymmetrizedSum
  exact (h.permutations.map ckFueterWordProduct).sum_eq

/-- The Dirac image of the unnormalised symmetrization is exactly the analytic
permutation obstruction, by definition. -/
theorem ckDirac_ckFueterSymmetrizedSum_eq_permutationPairSum
    {n : ℕ} (l : List (Fin n)) :
    ckDirac (ckFueterSymmetrizedSum l) = ckFueterPermutationPairSum l := by
  rfl

/-- Vanishing of the analytic permutation obstruction is equivalent to
monogenicity of the unnormalised symmetrization. -/
theorem ckFueterPermutationPairSum_eq_zero_iff
    {n : ℕ} (l : List (Fin n)) :
    ckFueterPermutationPairSum l = 0 ↔
      ckDirac (ckFueterSymmetrizedSum l) = 0 := by
  rfl

/-- A concrete recursive enumeration of all ordered pair contexts of a word.
A tuple `(u,a,v,b,w)` represents the two selected positions in
`u ++ a :: v ++ b :: w`. -/
def ckFueterPairContexts {n : ℕ} :
    List (Fin n) → List (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n))
  | [] => []
  | a :: l =>
      (l.inits.zip l.tails).filterMap (fun p =>
        match p.2 with
        | [] => none
        | b :: w => some ([], a, p.1, b, w)) ++
      (ckFueterPairContexts l).map
        (fun q => (a :: q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2))

/-- Evaluate one pair context as its correctly oriented pair obstruction. -/
def ckFueterPairContextObstruction
    {n : ℕ}
    (q : List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)) :
    CKPolynomial n :=
  ckFueterPairObstruction q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

/-- Evaluate a list of pair contexts as the sum of their pair obstructions. -/
def ckFueterPairContextsSum
    {n : ℕ}
    (L : List (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n))) :
    CKPolynomial n :=
  (L.map ckFueterPairContextObstruction).sum

/-- Swap the two selected letters of a pair context. -/
def ckFueterPairContextSwap {n : ℕ} :
    (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)) →
      (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n))
  | (u, a, v, b, w) => (u, b, v, a, w)

@[simp]
theorem ckFueterPairContextSwap_involutive
    {n : ℕ}
    (q : List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)) :
    ckFueterPairContextSwap (ckFueterPairContextSwap q) = q := by
  rcases q with ⟨u, a, v, b, w⟩
  rfl

/-- The context swap is injective, being an involution.

Stated here rather than inlined at the two `List.Nodup.map` and
`List.count_map_of_injective` call sites that need it: both had reproduced the
same four-line `congrArg` argument, which audit part 8 recorded as `P18`. -/
theorem ckFueterPairContextSwap_injective {n : ℕ} :
    Function.Injective (@ckFueterPairContextSwap n) := by
  intro q r hqr
  have h := congrArg (@ckFueterPairContextSwap n) hqr
  simpa using h

/-- Evaluating a swapped context negates its pair obstruction. -/
@[simp]
theorem ckFueterPairContextObstruction_swap
    {n : ℕ}
    (q : List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)) :
    ckFueterPairContextObstruction (ckFueterPairContextSwap q) =
      -ckFueterPairContextObstruction q := by
  rcases q with ⟨u, a, v, b, w⟩
  simpa [ckFueterPairContextObstruction, ckFueterPairContextSwap] using
    (ckFueterPairObstruction_swap u b v a w)

/-- Compatibility form of the preceding swap identity. -/
theorem ckFueterPairObstruction_contextSwap
    {n : ℕ}
    (q : List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)) :
    (let r := ckFueterPairContextSwap q
     ckFueterPairObstruction r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2) =
      -ckFueterPairObstruction q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  simpa [ckFueterPairContextObstruction] using
    (ckFueterPairContextObstruction_swap q)

/-- Pair-context evaluation changes sign under mapping the context-swap
involution over a list. -/
theorem ckFueterPairContextsSum_map_swap
    {n : ℕ}
    (L : List (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n))) :
    ckFueterPairContextsSum (L.map ckFueterPairContextSwap) =
      -ckFueterPairContextsSum L := by
  induction L with
  | nil =>
      simp [ckFueterPairContextsSum]
  | cons q L ih =>
      change ckFueterPairContextObstruction (ckFueterPairContextSwap q) +
          ckFueterPairContextsSum (L.map ckFueterPairContextSwap) =
        -(ckFueterPairContextObstruction q + ckFueterPairContextsSum L)
      rw [ckFueterPairContextObstruction_swap, ih]
      abel

/-- Any context list invariant under the pair-swap involution has zero total
obstruction. -/
theorem ckFueterPairContextsSum_eq_zero_of_swap_invariant
    {n : ℕ}
    (L : List (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)))
    (h : List.Perm (L.map ckFueterPairContextSwap) L) :
    ckFueterPairContextsSum L = 0 := by
  have hs : ckFueterPairContextsSum (L.map ckFueterPairContextSwap) =
      ckFueterPairContextsSum L := by
    unfold ckFueterPairContextsSum
    exact (h.map ckFueterPairContextObstruction).sum_eq
  rw [ckFueterPairContextsSum_map_swap] at hs
  have hadd : ckFueterPairContextsSum L + ckFueterPairContextsSum L = 0 := by
    have h' := congrArg
      (fun x : CKPolynomial n => x + ckFueterPairContextsSum L) hs
    simpa using h'.symm
  apply smul_right_injective (CKPolynomial n) (by norm_num : (2 : ℝ) ≠ 0)
  simpa only [two_smul, smul_zero] using hadd

/-- Flatten the explicit pair contexts over all permutations of a word. -/
def ckFueterPermutationPairContexts {n : ℕ} (l : List (Fin n)) :
    List (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)) :=
  l.permutations.flatMap ckFueterPairContexts

/-- The flattened context list depends only on the multiset of letters. -/
theorem ckFueterPermutationPairContexts_of_perm
    {n : ℕ} {l m : List (Fin n)} (h : l.Perm m) :
    List.Perm (ckFueterPermutationPairContexts l)
      (ckFueterPermutationPairContexts m) := by
  unfold ckFueterPermutationPairContexts
  exact h.permutations.flatMap_right ckFueterPairContexts

/-- If the flattened context list is invariant under swapping the selected
letters, then its correctly oriented context-obstruction sum vanishes.  This is
a purely combinatorial cancellation statement; no analytic Dirac expansion is
assumed here. -/
theorem ckFueterPermutationPairContextsSum_eq_zero_of_context_swap
    {n : ℕ} (l : List (Fin n))
    (h : List.Perm
      ((ckFueterPermutationPairContexts l).map ckFueterPairContextSwap)
      (ckFueterPermutationPairContexts l)) :
    ckFueterPairContextsSum (ckFueterPermutationPairContexts l) = 0 :=
  ckFueterPairContextsSum_eq_zero_of_swap_invariant _ h

end CliffordAnalysis
