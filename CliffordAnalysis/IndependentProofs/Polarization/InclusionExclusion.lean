/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.IndependentProofs.Polarization.FueterPowerSum
public import CliffordAnalysis.IndependentProofs.Polarization.FueterPermutationReindex
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators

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

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- Alternating inclusion-exclusion over all supersets of `u`.  The sum is the
indicator that `u` already is the whole finite type.

This is mathlib's `Finset.sum_powerset_neg_one_pow_card` reindexed by `s ↦ sᶜ`, which turns
"supersets of `u`" into "subsets of `uᶜ`" and the exponent `card α - s.card` into `s.card`.

Stated over an arbitrary `Ring` rather than over `ℝ`: the cancellation driving it is
`x * (-1) + x = 0`, which needs no order, no characteristic assumption and no commutativity. -/
theorem alternating_superset_sum_eq_ite_univ
    {α : Type*} [Fintype α] [DecidableEq α] {R : Type*} [Ring R] (u : Finset α) :
    (∑ s : Finset α,
      if u ⊆ s then (-1 : R) ^ (Fintype.card α - s.card) else 0) =
      if u = Finset.univ then 1 else 0 := by
  classical
  have hterm : ∀ s : Finset α,
      (if u ⊆ sᶜ then (-1 : R) ^ (Fintype.card α - sᶜ.card) else 0) =
        if s ⊆ uᶜ then (-1 : R) ^ s.card else 0 := by
    intro s
    rw [Finset.card_compl, Nat.sub_sub_self (by simpa using Finset.card_le_univ s)]
    exact if_congr Finset.subset_compl_comm rfl rfl
  rw [← Equiv.sum_comp (Equiv.mk compl compl compl_compl compl_compl)
      fun s : Finset α => if u ⊆ s then (-1 : R) ^ (Fintype.card α - s.card) else 0]
  simp only [Equiv.coe_fn_mk, hterm]
  rw [← Finset.sum_filter,
    show Finset.univ.filter (fun s : Finset α => s ⊆ uᶜ) = uᶜ.powerset by
      ext s; simp [Finset.mem_powerset]]
  have hcast := congrArg (fun z : ℤ => (z : R))
    (Finset.sum_powerset_neg_one_pow_card (x := uᶜ))
  push_cast at hcast
  rw [hcast]
  exact if_congr (Finset.compl_eq_empty_iff u) rfl rfl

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
