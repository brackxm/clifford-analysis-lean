/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.IndependentProofs.Polarization.FueterPairPrelude
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Permutation

/-!
# Reindexing the symmetrized sum over finite permutations

"Multiplicity" below means only that nothing is deduplicated: the sums keep all
`d!` terms, repeated words included, which is exactly what the unnormalised
`ckFueterSymmetrizedSum` is.  No multinomial coefficient appears — the count
`d! / ∏ αᵢ!` of *distinct* orderings is neither computed nor related to anything
here.

The general Fueter polarization argument naturally produces permutations of
*positions*.  When the coordinate word contains repeated values, converting
those positional permutations to coordinate words must preserve multiplicity.

Rather than prove a custom insertion recursion for repeated coordinate values,
we first use mathlib's `List.map_permutations`.  Start from the duplicate-free
canonical position list `List.finRange d`, enumerate its list permutations, and
then map positions through `l.get`.  Mathlib proves that mapping commutes with
`List.permutations`, so the resulting list is exactly `l.permutations`, including
all multiplicities caused by repeated coordinate values.

The second half of this file connects the finite-type enumeration
`Equiv.Perm (Fin d)` used by polarization to the duplicate-free list
`(List.finRange d).permutations`.  The key observation is that the image of all
finite permutations under `σ ↦ (List.finRange d).map σ` is contained in that
list and has the same factorial cardinality; hence the two finite sets are
identical.  This avoids constructing a bespoke equivalence between permutation
functions and permutation lists.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- **Multiplicity bridge.** Enumerating all permutations of the positions of
`l` and then forgetting the position labels gives exactly `l.permutations`.
This is an equality of lists, not merely equality of membership predicates, so
it retains the correct multiplicity when entries of `l` repeat. -/
theorem ckFueter_positionPermutations_map_get
    {n : ℕ} (l : List (Fin n)) :
    (List.finRange l.length).permutations.map (List.map l.get) =
      l.permutations := by
  rw [List.map_permutations, List.map_get_finRange]

/-- Consequently, any function of the coordinate word has the same
multiplicity-sensitive sum over positional permutations and over the existing
`List.permutations` enumeration. -/
theorem ckFueter_positionPermutation_sum_eq_permutations
    {n : ℕ} (l : List (Fin n)) (F : List (Fin n) → CKPolynomial n) :
    (((List.finRange l.length).permutations.map
        (fun ps => F (ps.map l.get))).sum) =
      (l.permutations.map F).sum := by
  have h := congrArg (fun L : List (List (Fin n)) => (L.map F).sum)
    (ckFueter_positionPermutations_map_get l)
  simpa [List.map_map, Function.comp_def] using h

/-- The preceding bridge specialized to ordered Fueter word products. -/
theorem ckFueter_positionPermutation_wordProduct_sum
    {n : ℕ} (l : List (Fin n)) :
    (((List.finRange l.length).permutations.map
        (fun ps => ckFueterWordProduct (ps.map l.get))).sum) =
      (l.permutations.map ckFueterWordProduct).sum :=
  ckFueter_positionPermutation_sum_eq_permutations l ckFueterWordProduct

/-! ### From finite permutations to permutation lists -/

/-- A finite permutation written as the corresponding permutation of the
canonical position list. -/
def ckFueterPositionPermList (d : ℕ) (σ : Equiv.Perm (Fin d)) : List (Fin d) :=
  (List.finRange d).map σ

/-- Every finite permutation gives a member of the standard list-permutation
enumeration of the canonical position list. -/
theorem ckFueterPositionPermList_mem_permutations
    (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    ckFueterPositionPermList d σ ∈ (List.finRange d).permutations := by
  exact List.mem_permutations.mpr (Equiv.Perm.map_finRange_perm σ)

/-- The list representation remembers the finite permutation injectively. -/
theorem ckFueterPositionPermList_injective (d : ℕ) :
    Function.Injective (ckFueterPositionPermList d) := by
  intro σ τ h
  change (List.finRange d).map σ = (List.finRange d).map τ at h
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map] at h
  have hfun : (fun i : Fin d => σ i) = fun i : Fin d => τ i :=
    List.ofFn_injective h
  apply Equiv.ext
  intro i
  exact congrFun hfun i

/-- The image of all `Equiv.Perm (Fin d)` is exactly the duplicate-free
`List.permutations` enumeration of `List.finRange d`.  Cardinality closes the
surjectivity argument without an explicit inverse construction. -/
theorem ckFueterPositionPermList_image_eq_permutationsToFinset (d : ℕ) :
    Finset.univ.image (ckFueterPositionPermList d) =
      (List.finRange d).permutations.toFinset := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro ps hps
    rcases Finset.mem_image.1 hps with ⟨σ, -, rfl⟩
    exact List.mem_toFinset.mpr
      (ckFueterPositionPermList_mem_permutations d σ)
  · have hnodup : (List.finRange d).permutations.Nodup :=
      List.nodup_permutations _ (List.nodup_finRange d)
    rw [Finset.card_image_of_injective _
      (ckFueterPositionPermList_injective d)]
    rw [Finset.card_univ, Fintype.card_perm]
    rw [List.card_toFinset, hnodup.dedup, List.length_permutations]
    simp

/-- Summation over `Equiv.Perm (Fin d)` is the same as summation over the
standard duplicate-free list of permutations of `List.finRange d`. -/
theorem ckFueter_equivPerm_sum_eq_positionPermutations
    {M : Type*} [AddCommMonoid M] (d : ℕ) (F : List (Fin d) → M) :
    (∑ σ : Equiv.Perm (Fin d), F (ckFueterPositionPermList d σ)) =
      (((List.finRange d).permutations.map F).sum) := by
  classical
  calc
    (∑ σ : Equiv.Perm (Fin d), F (ckFueterPositionPermList d σ)) =
        ∑ ps ∈ Finset.univ.image (ckFueterPositionPermList d), F ps := by
      symm
      exact Finset.sum_image
        (fun _ _ _ _ h => ckFueterPositionPermList_injective d h)
    _ = ∑ ps ∈ (List.finRange d).permutations.toFinset, F ps := by
      rw [ckFueterPositionPermList_image_eq_permutationsToFinset]
    _ = (((List.finRange d).permutations.map F).sum) := by
      exact List.sum_toFinset F
        (List.nodup_permutations _ (List.nodup_finRange d))

/-- The exact bridge needed by the polarization proof: summing the ordered
coordinate words indexed by finite position permutations gives the existing
multiplicity-sensitive `List.permutations` Fueter sum. -/
theorem ckFueter_equivPerm_wordProduct_sum
    {n : ℕ} (l : List (Fin n)) :
    (∑ σ : Equiv.Perm (Fin l.length),
        ckFueterWordProduct
          ((ckFueterPositionPermList l.length σ).map l.get)) =
      (l.permutations.map ckFueterWordProduct).sum := by
  calc
    (∑ σ : Equiv.Perm (Fin l.length),
        ckFueterWordProduct
          ((ckFueterPositionPermList l.length σ).map l.get)) =
        (((List.finRange l.length).permutations.map
          (fun ps => ckFueterWordProduct (ps.map l.get))).sum) :=
      ckFueter_equivPerm_sum_eq_positionPermutations l.length
        (fun ps => ckFueterWordProduct (ps.map l.get))
    _ = (l.permutations.map ckFueterWordProduct).sum :=
      ckFueter_positionPermutation_wordProduct_sum l

/-- `List.ofFn` is the ordered-word presentation used by the polarization
file, so this form plugs into that development directly. -/
theorem ckFueter_equivPerm_wordProduct_ofFn_sum
    {n : ℕ} (l : List (Fin n)) :
    (∑ σ : Equiv.Perm (Fin l.length),
        ckFueterWordProduct (List.ofFn (fun p => l.get (σ p)))) =
      (l.permutations.map ckFueterWordProduct).sum := by
  simpa [ckFueterPositionPermList, List.ofFn_eq_map, List.map_map,
    Function.comp_def] using ckFueter_equivPerm_wordProduct_sum l

/-- The permutation-indexed ordered-word sum is exactly the library's
unnormalised symmetrized Fueter sum.  This is the final multiplicity bridge
needed after polarization has eliminated the non-surjective position words. -/
theorem ckFueter_equivPerm_wordProduct_ofFn_sum_eq_symmetrizedSum
    {n : ℕ} (l : List (Fin n)) :
    (∑ σ : Equiv.Perm (Fin l.length),
        ckFueterWordProduct (List.ofFn (fun p => l.get (σ p)))) =
      ckFueterSymmetrizedSum l := by
  rw [ckFueterSymmetrizedSum]
  exact ckFueter_equivPerm_wordProduct_ofFn_sum l

end CliffordAnalysis
