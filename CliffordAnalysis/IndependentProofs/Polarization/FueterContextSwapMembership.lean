/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.IndependentProofs.Polarization.FueterPairContexts
public import Mathlib.Data.List.Zip

/-!
# Swap closure of the permutation-context list

Every explicit pair context remembers the word it came from
(`ckFueterPairContextWord`), and swapping its two marked letters yields a context
of another permutation of the same word.  So the flattened permutation-context
list is closed under `ckFueterPairContextSwap`, for every word.  When that list
is duplicate-free, closure upgrades to the `List.Perm` invariant
`ckFueterPermutationPairContexts_map_swap_perm_of_nodup`.
`IndependentProofs/Polarization/FueterContextMultiplicity.lean` supplies duplicate-freeness for
position-labelled words, and `IndependentProofs/Polarization/FueterContextRelabel.lean` descends
the result to arbitrary words, repeated letters included.
-/

@[expose] public section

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

/-- Context blocks belonging to distinct source words are disjoint.  Together
with duplicate-freeness of each block (`ckFueterPairContexts_nodup`, in
`IndependentProofs/Polarization/FueterContextMultiplicity.lean`), any repetition in the
flattened permutation-context list can then only come from repetition of the
same source word in `List.permutations`; disjointness alone does not give that. -/
theorem ckFueterPairContexts_disjoint_of_ne
    {n : ℕ} {l m : List (Fin n)} (h : l ≠ m) :
    List.Disjoint (ckFueterPairContexts l) (ckFueterPairContexts m) := by
  rw [List.disjoint_left]
  intro q hql hqm
  apply h
  exact (ckFueterPairContextWord_eq_of_mem hql).symm.trans
    (ckFueterPairContextWord_eq_of_mem hqm)

/-- The flattened permutation-context list is closed under swapping the two
selected letters, with no assumption on repeated coordinates.  This is a
one-directional membership statement: it carries no sign and asserts no
involutivity.  The sign enters in `ckFueterPairContextObstruction_swap`, and
involutivity is `ckFueterPairContextSwap_involutive`. -/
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
