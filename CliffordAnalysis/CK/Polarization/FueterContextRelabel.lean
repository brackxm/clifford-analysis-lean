/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.CK.Polarization.FueterContextMultiplicity
import Mathlib.Data.List.OfFn

/-!
# Relabelling Fueter pair contexts

The position-labelled context-swap involution is already an exact `List.Perm`.
To descend it to a coordinate word with repeated letters, positions must be
forgotten by a generally non-injective relabelling map.  This file records the
functorial pieces of that descent and closes the resulting naturality bridge.

Context relabelling commutes with context swap, local pair-context enumeration
commutes exactly with relabelling, and `List.permutations` is natural under
relabelling with multiplicities intact.  Consequently the complete flattened
position-context enumeration, after forgetting positions by `p ↦ l.get p`, is
exactly `ckFueterPermutationPairContexts l`.  The position-labelled swap
invariant therefore descends to the desired coordinate-level `List.Perm` for
arbitrary words, including repeated coordinates.

The conclusion of this file is deliberately combinatorial: the context list is
swap-invariant and its signed context-obstruction sum vanishes.  Turning that
context sum into the analytic Dirac image needs a separately verified ordered
pair expansion; it is not assumed here.
-/

noncomputable section

namespace CliffordAnalysis

/-- Apply a letter map to every word component and selected letter of a Fueter
pair context.  This is the forgetful map used to turn position-labelled
contexts into coordinate-labelled contexts. -/
def ckFueterPairContextMap {m n : ℕ} (f : Fin m → Fin n) :
    (List (Fin m) × Fin m × List (Fin m) × Fin m × List (Fin m)) →
      (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n))
  | (u, a, v, b, w) => (u.map f, f a, v.map f, f b, w.map f)

/-- Relabelling a pair context commutes exactly with swapping its two selected
letters. -/
@[simp]
theorem ckFueterPairContextMap_swap
    {m n : ℕ} (f : Fin m → Fin n)
    (q : List (Fin m) × Fin m × List (Fin m) × Fin m × List (Fin m)) :
    ckFueterPairContextMap f (ckFueterPairContextSwap q) =
      ckFueterPairContextSwap (ckFueterPairContextMap f q) := by
  rcases q with ⟨u, a, v, b, w⟩
  rfl

/-- Reconstructing the source word after relabelling a context is the same as
relabelling its reconstructed source word. -/
@[simp]
theorem ckFueterPairContextWord_map
    {m n : ℕ} (f : Fin m → Fin n)
    (q : List (Fin m) × Fin m × List (Fin m) × Fin m × List (Fin m)) :
    ckFueterPairContextWord (ckFueterPairContextMap f q) =
      (ckFueterPairContextWord q).map f := by
  rcases q with ⟨u, a, v, b, w⟩
  simp [ckFueterPairContextMap, ckFueterPairContextWord]

/-- `List.permutations` is exactly natural under relabelling.  This equality,
rather than merely equality of memberships, is what retains the correct
multiplicity when `f` identifies several position labels. -/
theorem ckFueterPermutationWords_map
    {m n : ℕ} (f : Fin m → Fin n) (l : List (Fin m)) :
    l.permutations.map (List.map f) = (l.map f).permutations := by
  simpa using (List.map_permutations f l)

/-- The block of pair contexts selecting the head and one later letter is
exactly natural under relabelling.  Prefix/suffix lengths retain the selected
positions even when `f` identifies their coordinate labels. -/
private theorem ckFueterHeadPairContexts_map
    {m n : ℕ} (f : Fin m → Fin n) (a : Fin m) (l : List (Fin m)) :
    ((l.inits.zip l.tails).filterMap (fun p =>
      match p.2 with
      | [] => none
      | b :: w => some ([], a, p.1, b, w))).map
        (ckFueterPairContextMap f) =
      (((l.map f).inits.zip (l.map f).tails).filterMap (fun p =>
        match p.2 with
        | [] => none
        | b :: w => some ([], f a, p.1, b, w))) := by
  rw [List.map_filterMap, List.map_inits, List.map_tails, List.zip_map,
    List.filterMap_map]
  apply congrArg (fun g => (l.inits.zip l.tails).filterMap g)
  funext p
  rcases p with ⟨u, t⟩
  cases t with
  | nil => rfl
  | cons b w => rfl

/-- Local pair-context enumeration commutes exactly with relabelling, without
any injectivity assumption on the relabelling map. -/
theorem ckFueterPairContexts_map
    {m n : ℕ} (f : Fin m → Fin n) (l : List (Fin m)) :
    (ckFueterPairContexts l).map (ckFueterPairContextMap f) =
      ckFueterPairContexts (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      change
        (((l.inits.zip l.tails).filterMap
            (fun p : List (Fin m) × List (Fin m) =>
              match p.2 with
              | [] => none
              | b :: w => some ([], a, p.1, b, w)) ++
          (ckFueterPairContexts l).map
            (fun q : List (Fin m) × Fin m × List (Fin m) × Fin m × List (Fin m) =>
              (a :: q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2))).map
            (ckFueterPairContextMap f)) =
          (((l.map f).inits.zip (l.map f).tails).filterMap
            (fun p : List (Fin n) × List (Fin n) =>
              match p.2 with
              | [] => none
              | b :: w => some ([], f a, p.1, b, w)) ++
          (ckFueterPairContexts (l.map f)).map
            (fun q : List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n) =>
              (f a :: q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2)))
      rw [List.map_append, ckFueterHeadPairContexts_map f a l]
      congr 1
      rw [← ih, List.map_map, List.map_map]
      apply congrArg (fun g => (ckFueterPairContexts l).map g)
      funext q
      rcases q with ⟨u, b, v, c, w⟩
      rfl

/-- The complete flattened permutation-context enumeration is exactly natural
under relabelling.  In particular, this equality preserves the multiplicity of
contexts when several source positions acquire the same coordinate label. -/
theorem ckFueterPermutationPairContexts_map
    {m n : ℕ} (f : Fin m → Fin n) (l : List (Fin m)) :
    (ckFueterPermutationPairContexts l).map (ckFueterPairContextMap f) =
      ckFueterPermutationPairContexts (l.map f) := by
  unfold ckFueterPermutationPairContexts
  rw [List.map_flatMap]
  simp_rw [ckFueterPairContexts_map]
  rw [← ckFueterPermutationWords_map f l, List.flatMap_map]

/-- Any relabelling of the position-labelled permutation-context enumeration
inherits the exact context-swap `List.Perm` invariant.  No injectivity of `f`
is required, so this already handles the multiplicity collapse caused by
repeated coordinate labels. -/
theorem ckFueterRelabeledPositionPairContexts_map_swap_perm
    {m n : ℕ} (f : Fin m → Fin n) :
    List.Perm
      (((ckFueterPermutationPairContexts (List.finRange m)).map
        (ckFueterPairContextMap f)).map ckFueterPairContextSwap)
      ((ckFueterPermutationPairContexts (List.finRange m)).map
        (ckFueterPairContextMap f)) := by
  have h :=
    (ckFueterPositionPermutationPairContexts_map_swap_perm m).map
      (ckFueterPairContextMap f)
  simpa [List.map_map, Function.comp_def] using h

/-- Specialize the relabelled position invariant to the actual forgetful map
`p ↦ l.get p` associated to an arbitrary coordinate word `l`.  Thus the
position enumeration remains swap-invariant after repeated positions have
been identified with the same coordinate. -/
theorem ckFueterForgottenPositionPairContexts_map_swap_perm
    {n : ℕ} (l : List (Fin n)) :
    List.Perm
      (((ckFueterPermutationPairContexts (List.finRange l.length)).map
        (ckFueterPairContextMap l.get)).map ckFueterPairContextSwap)
      ((ckFueterPermutationPairContexts (List.finRange l.length)).map
        (ckFueterPairContextMap l.get)) :=
  ckFueterRelabeledPositionPairContexts_map_swap_perm l.get

/-- Forgetting the position labels in the complete position-context
enumeration gives exactly the original coordinate-context enumeration.  This
is the multiplicity-sensitive bridge needed for words with repeated letters. -/
theorem ckFueterForgottenPositionPairContexts_eq
    {n : ℕ} (l : List (Fin n)) :
    (ckFueterPermutationPairContexts (List.finRange l.length)).map
        (ckFueterPairContextMap l.get) =
      ckFueterPermutationPairContexts l := by
  rw [ckFueterPermutationPairContexts_map, List.map_get_finRange]

/-- **General context-list permutation invariance.**  Mapping the sign-reversing
context swap over the flattened permutation-context list merely permutes that
list, for every coordinate word, including words with repeated letters. -/
theorem ckFueterPermutationPairContexts_map_swap_perm
    {n : ℕ} (l : List (Fin n)) :
    List.Perm
      ((ckFueterPermutationPairContexts l).map ckFueterPairContextSwap)
      (ckFueterPermutationPairContexts l) := by
  have h := ckFueterForgottenPositionPairContexts_map_swap_perm l
  rw [ckFueterForgottenPositionPairContexts_eq l] at h
  exact h

/-- The general list-permutation invariant preserves the multiplicity of every
individual context under swap.  This is the pointwise count form of the
repeated-coordinate argument: even when several position-labelled contexts
collapse to the same coordinate-labelled tuple, the swapped tuple occurs the
same number of times. -/
theorem ckFueterPermutationPairContexts_count_swap
    {n : ℕ} (l : List (Fin n))
    (q : List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)) :
    (ckFueterPermutationPairContexts l).count (ckFueterPairContextSwap q) =
      (ckFueterPermutationPairContexts l).count q := by
  let L := ckFueterPermutationPairContexts l
  have hperm : List.Perm (L.map (@ckFueterPairContextSwap n)) L := by
    simpa [L] using ckFueterPermutationPairContexts_map_swap_perm l
  calc
    L.count (ckFueterPairContextSwap q) =
        (L.map (@ckFueterPairContextSwap n)).count
          (ckFueterPairContextSwap q) :=
      (hperm.count_eq (ckFueterPairContextSwap q)).symm
    _ = L.count q :=
      List.count_map_of_injective L (@ckFueterPairContextSwap n)
        ckFueterPairContextSwap_injective q

/-- The exact context-list involution cancels the correctly oriented explicit
context-obstruction sum for every word.  This is the verified combinatorial
endpoint of the direct route; an analytic identification with the Dirac image
is a separate theorem still to be supplied. -/
theorem ckFueterPermutationPairContextsSum_eq_zero_context_general
    {n : ℕ} (l : List (Fin n)) :
    ckFueterPairContextsSum (ckFueterPermutationPairContexts l) = 0 :=
  ckFueterPermutationPairContextsSum_eq_zero_of_context_swap l
    (ckFueterPermutationPairContexts_map_swap_perm l)

end CliffordAnalysis
