/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.CK.Polarization.NoncommutativePowerSum
import CliffordAnalysis.CK.Polarization.FueterPermutationMultiplicity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

/-!
# Inclusion-exclusion for positional Fueter polarization

This file isolates the finite combinatorial cancellation needed after the
ordered noncommutative expansion of the positional polarization sum.  For a
fixed ordered position word, only selected position sets containing its support
contribute.  Their alternating coefficient is `1` when the support is all
positions and `0` otherwise.

Keeping this lemma independent of Fueter products makes the remaining
polarization proof a reindexing problem rather than another algebraic one.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- Alternating inclusion-exclusion over all supersets of `u`.  The sum is the
indicator that `u` already is the whole finite type. -/
theorem alternating_superset_sum_eq_ite_univ
    {α : Type*} [Fintype α] [DecidableEq α] (u : Finset α) :
    (∑ s : Finset α,
      if u ⊆ s then (-1 : ℝ) ^ (Fintype.card α - s.card) else 0) =
      if u = Finset.univ then 1 else 0 := by
  classical
  by_cases hu : u = Finset.univ
  · subst u
    simp
  · simp only [hu, ite_false]
    obtain ⟨a, ha⟩ : ∃ a : α, a ∉ u := by
      by_contra h
      push Not at h
      exact hu (Finset.eq_univ_of_forall h)
    let T : Finset (Finset α) :=
      Finset.univ.filter fun s => u ⊆ s ∧ a ∉ s
    have hdisj : Disjoint T (T.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro s hs hs'
      rcases Finset.mem_image.1 hs' with ⟨t, ht, rfl⟩
      exact (Finset.mem_filter.1 hs).2.2 (Finset.mem_insert_self a t)
    have hinj : Set.InjOn (insert a) (↑T : Set (Finset α)) := by
      intro s hs t ht hst
      apply Finset.ext
      intro x
      by_cases hxa : x = a
      · subst x
        simp [(Finset.mem_filter.1 hs).2.2, (Finset.mem_filter.1 ht).2.2]
      · have hx := congrArg (fun r : Finset α => x ∈ r) hst
        simpa [hxa] using hx
    rw [← Finset.sum_filter]
    have hcover :
        Finset.univ.filter (fun s : Finset α => u ⊆ s) =
          T ∪ T.image (insert a) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image, T]
      constructor
      · intro hs
        by_cases has : a ∈ s
        · right
          refine ⟨s.erase a, ?_, Finset.insert_erase has⟩
          constructor
          · intro x hx
            exact Finset.mem_erase.2
              ⟨fun hxa => ha (hxa ▸ hx), hs hx⟩
          · exact Finset.notMem_erase a s
        · exact Or.inl ⟨hs, has⟩
      · rintro (hs | ⟨t, ht, rfl⟩)
        · exact hs.1
        · exact ht.1.trans (Finset.subset_insert a t)
    rw [hcover, Finset.sum_union hdisj, Finset.sum_image hinj]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro s hs
    have hsa : a ∉ s := (Finset.mem_filter.1 hs).2.2
    have hcard : (insert a s).card = s.card + 1 :=
      Finset.card_insert_of_notMem hsa
    have hlt : s.card < Fintype.card α := by
      have hle : s.card ≤ Fintype.card α := by
        simpa only [Finset.card_univ] using
          Finset.card_le_card (Finset.subset_univ s)
      exact lt_of_le_of_ne hle (fun heq => by
        have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s heq
        apply hsa
        rw [hs_univ]
        exact Finset.mem_univ a)
    rw [hcard]
    have hsub :
        Fintype.card α - (s.card + 1) + 1 =
          Fintype.card α - s.card := by
      omega
    calc
      (-1 : ℝ) ^ (Fintype.card α - s.card) +
          (-1 : ℝ) ^ (Fintype.card α - (s.card + 1)) =
          (-1 : ℝ) ^ (Fintype.card α - (s.card + 1)) * (-1) +
            (-1 : ℝ) ^ (Fintype.card α - (s.card + 1)) := by
              rw [← pow_succ, hsub]
      _ = 0 := by ring

/-- The same coefficient written for the support of a finite endofunction.
This is the exact coefficient that appears after expanding positional Fueter
polarization into ordered words. -/
theorem alternating_position_word_coefficient
    {d : ℕ} (w : Fin d → Fin d) :
    (∑ s : Finset (Fin d),
      if Finset.univ.image w ⊆ s then
        (-1 : ℝ) ^ (d - s.card)
      else 0) =
      if Function.Surjective w then 1 else 0 := by
  classical
  calc
    (∑ s : Finset (Fin d),
      if Finset.univ.image w ⊆ s then
        (-1 : ℝ) ^ (d - s.card)
      else 0) =
        if Finset.univ.image w = Finset.univ then 1 else 0 := by
          simpa using
            (alternating_superset_sum_eq_ite_univ
              (u := Finset.univ.image w))
    _ = if Function.Surjective w then 1 else 0 := by
      have himage_iff :
          Finset.univ.image w = Finset.univ ↔ Function.Surjective w := by
        constructor
        · intro h y
          have hy : y ∈ Finset.univ.image w := by
            rw [h]
            exact Finset.mem_univ y
          rcases Finset.mem_image.1 hy with ⟨x, -, hx⟩
          exact ⟨x, hx⟩
        · intro hw
          apply Finset.eq_univ_of_forall
          intro y
          rcases hw y with ⟨x, rfl⟩
          exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
      by_cases hw : Function.Surjective w
      · have hi : Finset.univ.image w = Finset.univ := himage_iff.2 hw
        simp [hw, hi]
      · have hi : Finset.univ.image w ≠ Finset.univ :=
          fun h => hw (himage_iff.1 h)
        simp [hw, hi]

/-- The scalar inclusion-exclusion coefficient may be pulled in front of a
fixed CK polynomial.  This is the exact inner sum produced after interchanging
the selected-position and ordered-word sums. -/
theorem ckFueter_alternating_position_word_smul_sum
    {n d : ℕ} (w : Fin d → Fin d) (F : CKPolynomial n) :
    (∑ s : Finset (Fin d),
      ((-1 : ℝ) ^ (d - s.card)) •
        (if (∀ k, w k ∈ s) then F else 0)) =
      if Function.Surjective w then F else 0 := by
  classical
  calc
    _ = (∑ s : Finset (Fin d),
          if Finset.univ.image w ⊆ s then
            (-1 : ℝ) ^ (d - s.card)
          else 0) • F := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro s hs
      by_cases hall : ∀ k, w k ∈ s
      · have himage : Finset.univ.image w ⊆ s := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
          exact hall k
        simp [hall, himage]
      · have himage : ¬ Finset.univ.image w ⊆ s := by
          intro hsub
          apply hall
          intro k
          exact hsub (Finset.mem_image.mpr
            ⟨k, Finset.mem_univ k, rfl⟩)
        simp [hall, himage]
    _ = (if Function.Surjective w then 1 else 0) • F :=
      congrArg (fun c : ℝ => c • F)
        (alternating_position_word_coefficient w)
    _ = if Function.Surjective w then F else 0 := by
      by_cases hw : Function.Surjective w <;> simp [hw]

/-- Surjective endofunctions of `Fin d` are canonically permutations. -/
noncomputable def ckFueterSurjectiveEndEquivPerm {d : ℕ} :
    {w : Fin d → Fin d // Function.Surjective w} ≃ Equiv.Perm (Fin d) where
  toFun w := Equiv.ofBijective w.1
    ((Fintype.bijective_iff_surjective_and_card w.1).2 ⟨w.2, rfl⟩)
  invFun σ := ⟨σ, σ.surjective⟩
  left_inv w := by
    apply Subtype.ext
    rfl
  right_inv σ := by
    ext p
    rfl

/-- **Positional polarization identity for ordered Fueter products.**
Alternating the `d`th powers of all selected position sums leaves exactly the
bijective position words, hence exactly the unnormalised symmetrized Fueter
sum.  Because the construction polarizes positions rather than values, this is
multiplicity-correct when `l` contains repeated coordinates. -/
theorem ckFueter_positionalPolarization_eq_symmetrizedSum
    {n : ℕ} (l : List (Fin n)) :
    (∑ s : Finset (Fin l.length),
      ((-1 : ℝ) ^ (l.length - s.card)) •
        ((∑ p ∈ s, ckFueterVariable (l.get p)) ^ l.length)) =
      ckFueterSymmetrizedSum l := by
  classical
  simp_rw [ckFueterPositionSetSum_pow_eq_orderedFunctionSum]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ w : Fin l.length → Fin l.length,
      ∑ s : Finset (Fin l.length),
        ((-1 : ℝ) ^ (l.length - s.card)) •
          (if (∀ k, w k ∈ s) then
            ckFueterWordProduct (List.ofFn (fun k => l.get (w k)))
          else 0)) =
        ∑ w : Fin l.length → Fin l.length,
          if Function.Surjective w then
            ckFueterWordProduct (List.ofFn (fun k => l.get (w k)))
          else 0 := by
      apply Finset.sum_congr rfl
      intro w hw
      exact ckFueter_alternating_position_word_smul_sum w
        (ckFueterWordProduct (List.ofFn (fun k => l.get (w k))))
    _ = ∑ w : {w : Fin l.length → Fin l.length // Function.Surjective w},
          ckFueterWordProduct (List.ofFn (fun k => l.get (w.1 k))) := by
      symm
      calc
        (∑ w : {w : Fin l.length → Fin l.length // Function.Surjective w},
            ckFueterWordProduct (List.ofFn (fun k => l.get (w.1 k)))) =
          Finset.sum
            (Finset.univ.filter
              (fun w : Fin l.length → Fin l.length => Function.Surjective w))
            (fun w => ckFueterWordProduct
              (List.ofFn (fun k => l.get (w k)))) := by
          simpa using
            (Finset.sum_subtype_eq_sum_filter
              (s := (Finset.univ : Finset (Fin l.length → Fin l.length)))
              (p := fun w : Fin l.length → Fin l.length => Function.Surjective w)
              (fun w => ckFueterWordProduct
                (List.ofFn (fun k => l.get (w k)))))
        _ = ∑ w : Fin l.length → Fin l.length,
              if Function.Surjective w then
                ckFueterWordProduct (List.ofFn (fun k => l.get (w k)))
              else 0 := by
          rw [Finset.sum_filter]
    _ = ∑ σ : Equiv.Perm (Fin l.length),
          ckFueterWordProduct (List.ofFn (fun k => l.get (σ k))) := by
      exact Fintype.sum_equiv (ckFueterSurjectiveEndEquivPerm
          (d := l.length))
        (fun w => ckFueterWordProduct
          (List.ofFn (fun k => l.get (w.1 k))))
        (fun σ => ckFueterWordProduct
          (List.ofFn (fun k => l.get (σ k))))
        (fun w => by rfl)
    _ = ckFueterSymmetrizedSum l :=
      ckFueter_equivPerm_wordProduct_ofFn_sum_eq_symmetrizedSum l

end CliffordAnalysis
