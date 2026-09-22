/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.CK.Polarization.FueterPairContexts
import Mathlib.Data.List.Zip

/-!
# Membership invariance for Fueter pair-context swapping

The direct sign-reversing involution in `CK.Symmetrized` reduces the full
permutation-pair cancellation to a list permutation statement for
`ckFueterPermutationPairContexts`.  The remaining subtlety is multiplicity:
when the coordinate word has repeated letters, `List.permutations` itself has
repeated entries.

This file proves the multiplicity-free part of that argument.  Every explicit
pair context remembers the word from which it came, swapping the two selected
letters produces a context belonging to another permutation of the same word,
and therefore the flattened permutation-context list is closed under
`ckFueterPairContextSwap` for every input word.  Consequently the desired
`List.Perm` statement follows as soon as the flattened context list is known to
be duplicate-free.  For repeated letters, the remaining task is now precisely
to compare multiplicities rather than membership.
-/

noncomputable section

namespace CliffordAnalysis

/-- Reconstruct the ordered word represented by a pair context. -/
def ckFueterPairContextWord {n : ℕ} :
    (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)) →
      List (Fin n)
  | (u, a, v, b, w) => u ++ a :: v ++ b :: w

/-- A context enumerated by `ckFueterPairContexts m` reconstructs exactly `m`. -/
theorem ckFueterPairContextWord_eq_of_mem
    {n : ℕ} {m : List (Fin n)}
    {q : List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)}
    (hq : q ∈ ckFueterPairContexts m) :
    ckFueterPairContextWord q = m := by
  revert q
  induction m with
  | nil =>
      intro q hq
      simp [ckFueterPairContexts.eq_def] at hq
  | cons a l ih =>
      intro q hq
      rw [ckFueterPairContexts.eq_def, List.mem_append] at hq
      rcases hq with hq | hq
      · rw [List.mem_filterMap] at hq
        rcases hq with ⟨p, hp, hfp⟩
        rcases p with ⟨v, t⟩
        rw [List.mem_zip_inits_tails] at hp
        cases t with
        | nil =>
            change (none : Option
              (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n))) =
                some q at hfp
            cases hfp
        | cons b w =>
            change some ([], a, v, b, w) = some q at hfp
            have hqeq : ([], a, v, b, w) = q := Option.some.inj hfp
            subst q
            simp [ckFueterPairContextWord, hp]
      · rcases List.mem_map.mp hq with ⟨r, hr, hrq⟩
        rcases r with ⟨u, b, v, c, w⟩
        subst q
        simpa [ckFueterPairContextWord] using congrArg (fun t => a :: t) (ih hr)

/-- Every formal decomposition `u ++ a :: v ++ b :: w` occurs in the explicit
pair-context enumeration of that word. -/
theorem ckFueterPairContext_mem_pairContexts
    {n : ℕ} (u : List (Fin n)) (a : Fin n) (v : List (Fin n))
    (b : Fin n) (w : List (Fin n)) :
    (u, a, v, b, w) ∈
      ckFueterPairContexts (u ++ a :: v ++ b :: w) := by
  induction u with
  | nil =>
      change ([], a, v, b, w) ∈ _ ++ _
      rw [List.mem_append]
      left
      rw [List.mem_filterMap]
      refine ⟨(v, b :: w), ?_, ?_⟩
      · exact List.mem_zip_inits_tails.mpr rfl
      · rfl
  | cons c u ih =>
      change (c :: u, a, v, b, w) ∈ _ ++ _
      rw [List.mem_append]
      right
      apply List.mem_map.mpr
      exact ⟨(u, a, v, b, w), ih, rfl⟩

/-- Exact support characterization of the local context enumeration: a context
occurs in `ckFueterPairContexts m` precisely when its reconstructed word is
`m`.  This packages both directions needed for subsequent multiplicity
arguments. -/
theorem ckFueterPairContext_mem_pairContexts_iff
    {n : ℕ} (m : List (Fin n))
    (q : List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)) :
    q ∈ ckFueterPairContexts m ↔ ckFueterPairContextWord q = m := by
  constructor
  · exact ckFueterPairContextWord_eq_of_mem
  · intro h
    rcases q with ⟨u, a, v, b, w⟩
    change u ++ a :: v ++ b :: w = m at h
    subst m
    exact ckFueterPairContext_mem_pairContexts u a v b w

/-- Context blocks belonging to distinct source words are disjoint.  Thus any
multiplicity in the flattened permutation-context list can only come from the
multiplicity with which the same source word occurs in `List.permutations`, not
from overlap between genuinely different permutation words. -/
theorem ckFueterPairContexts_disjoint_of_ne
    {n : ℕ} {l m : List (Fin n)} (h : l ≠ m) :
    List.Disjoint (ckFueterPairContexts l) (ckFueterPairContexts m) := by
  rw [List.disjoint_left]
  intro q hql hqm
  apply h
  exact (ckFueterPairContextWord_eq_of_mem hql).symm.trans
    (ckFueterPairContextWord_eq_of_mem hqm)

/-- Swapping a context swaps two letters in its reconstructed source word and
therefore preserves that word up to permutation. -/
theorem ckFueterPairContextWord_swap_perm
    {n : ℕ}
    (q : List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)) :
    (ckFueterPairContextWord (ckFueterPairContextSwap q)).Perm
      (ckFueterPairContextWord q) := by
  rcases q with ⟨u, a, v, b, w⟩
  change (u ++ b :: v ++ a :: w).Perm (u ++ a :: v ++ b :: w)
  have hswap : (b :: v ++ a :: w).Perm (a :: v ++ b :: w) :=
    List.cons_append_cons_perm.symm
  simpa only [List.append_assoc] using List.Perm.append_left u hswap

/-- The flattened permutation-context list is closed under swapping the two
selected letters.  This is the set-level sign-reversing involution; no
assumption on repeated coordinates is needed. -/
theorem ckFueterPermutationPairContexts_swap_mem
    {n : ℕ} (l : List (Fin n))
    {q : List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)}
    (hq : q ∈ ckFueterPermutationPairContexts l) :
    ckFueterPairContextSwap q ∈ ckFueterPermutationPairContexts l := by
  rcases q with ⟨u, a, v, b, w⟩
  change (u, a, v, b, w) ∈
    l.permutations.flatMap ckFueterPairContexts at hq
  change (u, b, v, a, w) ∈
    l.permutations.flatMap ckFueterPairContexts
  rw [List.mem_flatMap] at hq ⊢
  rcases hq with ⟨m, hm, hctx⟩
  have hmperm : m.Perm l := List.mem_permutations.mp hm
  have hword := ckFueterPairContextWord_eq_of_mem hctx
  rw [← hword] at hmperm
  have horig : (u ++ a :: v ++ b :: w).Perm l := by
    simpa [ckFueterPairContextWord] using hmperm
  have hswap :
      (u ++ b :: v ++ a :: w).Perm (u ++ a :: v ++ b :: w) := by
    have hmiddle : (b :: v ++ a :: w).Perm (a :: v ++ b :: w) :=
      List.cons_append_cons_perm.symm
    simpa only [List.append_assoc] using List.Perm.append_left u hmiddle
  refine ⟨u ++ b :: v ++ a :: w, ?_, ?_⟩
  · exact List.mem_permutations.mpr (hswap.trans horig)
  · exact ckFueterPairContext_mem_pairContexts u b v a w

/-- Membership in the flattened permutation-context list is invariant under
context swap.  Thus the only missing ingredient for the stronger `List.Perm`
statement is multiplicity control. -/
theorem ckFueterPermutationPairContexts_swap_mem_iff
    {n : ℕ} (l : List (Fin n))
    (q : List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)) :
    ckFueterPairContextSwap q ∈ ckFueterPermutationPairContexts l ↔
      q ∈ ckFueterPermutationPairContexts l := by
  constructor
  · intro h
    have hh := ckFueterPermutationPairContexts_swap_mem l h
    simpa using hh
  · exact ckFueterPermutationPairContexts_swap_mem l

/-- If the flattened context enumeration is duplicate-free, the set-level
swap invariance upgrades to the exact list-permutation invariant required by
the direct cancellation proof.  The repeated-letter case is therefore purely
a multiplicity question. -/
theorem ckFueterPermutationPairContexts_map_swap_perm_of_nodup
    {n : ℕ} (l : List (Fin n))
    (hnd : (ckFueterPermutationPairContexts l).Nodup) :
    List.Perm
      ((ckFueterPermutationPairContexts l).map ckFueterPairContextSwap)
      (ckFueterPermutationPairContexts l) := by
  let L := ckFueterPermutationPairContexts l
  have hmap : (L.map (@ckFueterPairContextSwap n)).Nodup :=
    List.Nodup.map ckFueterPairContextSwap_injective hnd
  rw [List.perm_ext_iff_of_nodup hmap hnd]
  intro q
  constructor
  · intro hq
    rcases List.mem_map.mp hq with ⟨r, hr, hrq⟩
    have hs := ckFueterPermutationPairContexts_swap_mem l hr
    simpa [hrq] using hs
  · intro hq
    have hs := ckFueterPermutationPairContexts_swap_mem l hq
    refine List.mem_map.mpr ⟨ckFueterPairContextSwap q, hs, ?_⟩
    simp

end CliffordAnalysis
