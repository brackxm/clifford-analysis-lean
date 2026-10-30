/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.IndependentProofs.Polarization.FueterContextSwapMembership
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Permutation

/-!
# Duplicate-freeness of position-labelled pair contexts

Every local pair-context block `ckFueterPairContexts m` is duplicate-free, and
distinct words have disjoint blocks, so the flattened context list is
duplicate-free whenever the source word is.  Applied to `List.finRange d`, which
is duplicate-free by construction, this gives the exact context-swap `List.Perm`
invariant on position-labelled words,
`ckFueterPositionPermutationPairContexts_map_swap_perm`.

That is the multiplicity-free case only.  For a word with a repeated letter
`l.permutations` itself repeats entries, so the `Nodup` hypothesis is necessary,
not an artefact of the proof.  `IndependentProofs/Polarization/FueterContextRelabel.lean` removes
it by forgetting positions along a relabelling map.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-! ### Position-labelled context blocks -/

/-- Prefixes of a list have pairwise different lengths, hence the standard
`List.inits` enumeration never contains duplicates. -/
private theorem ckFueter_inits_nodup {α : Type*} (l : List α) :
    l.inits.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.inits_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp
      · exact ih.map (by
          intro u v h
          simpa using h)

/-- The synchronized prefix/suffix split enumeration is duplicate-free.  It is
enough to project to the prefix component, because the prefix list itself is
already duplicate-free. -/
private theorem ckFueter_inits_zip_tails_nodup {α : Type*} (l : List α) :
    (l.inits.zip l.tails).Nodup := by
  apply List.Nodup.of_map Prod.fst
  rw [List.map_fst_zip (by simp)]
  exact ckFueter_inits_nodup l

/-- The block of pair contexts that selects the head of a word together with a
later letter is duplicate-free. -/
private theorem ckFueter_headPairContexts_nodup
    {n : ℕ} (a : Fin n) (l : List (Fin n)) :
    ((l.inits.zip l.tails).filterMap (fun p =>
      match p.2 with
      | [] => none
      | b :: w => some (([] : List (Fin n)), a, p.1, b, w))).Nodup := by
  refine List.Nodup.filterMap ?_ (ckFueter_inits_zip_tails_nodup l)
  intro p p' q hp hp'
  rcases p with ⟨v, t⟩
  rcases p' with ⟨v', t'⟩
  cases t with
  | nil =>
      simp [Option.mem_def] at hp
  | cons b w =>
      cases t' with
      | nil =>
          simp [Option.mem_def] at hp'
      | cons b' w' =>
          rw [Option.mem_def] at hp hp'
          simpa using hp.trans hp'.symm

/-- Every local explicit pair-context enumeration is duplicate-free.  This is
independent of whether the letters of the underlying word repeat: distinct
selected positions have distinct prefix/middle/suffix lengths. -/
theorem ckFueterPairContexts_nodup
    {n : ℕ} (m : List (Fin n)) :
    (ckFueterPairContexts m).Nodup := by
  induction m with
  | nil =>
      simp [ckFueterPairContexts.eq_def]
  | cons a l ih =>
      rw [ckFueterPairContexts.eq_def, List.nodup_append']
      refine ⟨ckFueter_headPairContexts_nodup a l, ?_, ?_⟩
      · exact ih.map (by
          intro q r h
          rcases q with ⟨u, b, v, c, w⟩
          rcases r with ⟨u', b', v', c', w'⟩
          simpa using h)
      · rw [List.disjoint_left]
        intro q hhead htail
        rw [List.mem_filterMap] at hhead
        rcases hhead with ⟨p, hp, hfp⟩
        rcases p with ⟨v, t⟩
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
            rcases List.mem_map.mp htail with ⟨r, hr, hrq⟩
            rcases r with ⟨u, c, v', d, w'⟩
            change (a :: u, c, v', d, w') = ([], a, v, b, w) at hrq
            simp at hrq

/-- If the source word has no repeated letters, then its full flattened
permutation-context enumeration is duplicate-free.  Local blocks are Nodup by
`ckFueterPairContexts_nodup`, and blocks belonging to distinct permutation
words are disjoint. -/
theorem ckFueterPermutationPairContexts_nodup_of_word_nodup
    {n : ℕ} {l : List (Fin n)} (hl : l.Nodup) :
    (ckFueterPermutationPairContexts l).Nodup := by
  change (l.permutations.flatMap ckFueterPairContexts).Nodup
  rw [List.nodup_flatMap]
  constructor
  · intro m hm
    exact ckFueterPairContexts_nodup m
  · have hperms : l.permutations.Nodup :=
      List.nodup_permutations l hl
    exact hperms.imp (fun {m₁ m₂} hne =>
      ckFueterPairContexts_disjoint_of_ne hne)

/-- In particular, after labelling the positions of a degree-`d` word by
`Fin d`, the flattened context list has no duplicates. -/
theorem ckFueterPermutationPairContexts_finRange_nodup (d : ℕ) :
    (ckFueterPermutationPairContexts (List.finRange d)).Nodup :=
  ckFueterPermutationPairContexts_nodup_of_word_nodup
    (List.nodup_finRange d)

/-- The desired sign-reversing context-swap `List.Perm` invariant therefore
holds exactly on the position-labelled permutation enumeration.  Its descent to
words with repeated coordinates, along the forgetful map from positions to labels,
is `ckFueterPermutationPairContexts_map_swap_perm` (`FueterContextRelabel.lean`). -/
theorem ckFueterPositionPermutationPairContexts_map_swap_perm (d : ℕ) :
    List.Perm
      ((ckFueterPermutationPairContexts (List.finRange d)).map
        ckFueterPairContextSwap)
      (ckFueterPermutationPairContexts (List.finRange d)) :=
  ckFueterPermutationPairContexts_map_swap_perm_of_nodup (List.finRange d)
    (ckFueterPermutationPairContexts_finRange_nodup d)

end CliffordAnalysis
