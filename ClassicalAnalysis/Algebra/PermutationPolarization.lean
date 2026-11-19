/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.NoncommutativePowerSum
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Module.BigOperators

/-!
# Polarization of ordered products

In any ring, the sum of the ordered products of `a₁, …, aₙ` over all orderings is an alternating
sum of `n`-th powers of partial sums:

`∑_{σ ∈ Sₙ} a_{σ1} ⋯ a_{σn} = ∑_{ε ⊆ {1,…,n}} (−1)^{n−|ε|} (∑_{i∈ε} aᵢ)ⁿ`

(`sum_perm_ofFn_prod_eq`). Commutativity is not needed: `(∑_{i∈ε} aᵢ)ⁿ` is the sum of the ordered
products over all words `w : [n] → ε` (`pow_fintype_sum_eq_orderedFunctionSum`), and inclusion and
exclusion over `ε` keeps exactly the words onto `[n]`, the permutations.

Clifford-free; used for Fueter's symmetrized polynomials
(`FunctionTheory/Quaternion/QuaternionFueterMonogenic.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

namespace ClassicalAnalysis

variable {R : Type*} [Ring R]

/-- A product with a factor `0` unless every factor is kept. -/
theorem ofFn_prod_ite_eq {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (b : Fin n → R) :
    (List.ofFn fun k => if p k then b k else 0).prod =
      if ∀ k, p k then (List.ofFn b).prod else 0 := by
  split_ifs with h
  · congr 1
    exact List.ofFn_inj.2 (funext fun k => by simp [h k])
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact List.prod_eq_zero (List.mem_ofFn.2 ⟨k, by simp [hk]⟩)

/-- **Inclusion and exclusion**: `∑_{ε ⊇ S} (−1)^{n−|ε|}` is `1` if `S` is everything, else `0`. -/
theorem sum_superset_neg_one_pow {n : ℕ} (S : Finset (Fin n)) :
    ∑ ε : Finset (Fin n), (if S ⊆ ε then (-1 : ℤ) ^ (n - ε.card) else 0) =
      if S = univ then 1 else 0 := by
  classical
  rw [← Fintype.sum_equiv (compl_involutive (α := Finset (Fin n))).toPerm
    (fun T => if T ⊆ Sᶜ then (-1 : ℤ) ^ T.card else 0)]
  · rw [← Finset.sum_filter,
      show (univ.filter fun T : Finset (Fin n) => T ⊆ Sᶜ) = Sᶜ.powerset by ext T; simp,
      Finset.sum_powerset_neg_one_pow_card]
    simp [compl_eq_empty_iff]
  · intro T
    simp only [Function.Involutive.coe_toPerm]
    have hc : n - Tᶜ.card = T.card := by
      rw [card_compl, Fintype.card_fin]
      have := T.card_le_univ
      rw [Fintype.card_fin] at this
      omega
    rw [hc]
    congr 1
    exact propext Finset.subset_compl_comm

/-- **The polarization of ordered products**: `∑_σ a_{σ1} ⋯ a_{σn} = ∑_ε (−1)^{n−|ε|} (∑_{i∈ε} aᵢ)ⁿ`. -/
theorem sum_perm_ofFn_prod_eq {n : ℕ} (a : Fin n → R) :
    ∑ σ : Equiv.Perm (Fin n), (List.ofFn fun i => a (σ i)).prod =
      ∑ ε : Finset (Fin n), ((-1 : ℤ) ^ (n - ε.card)) • (∑ i ∈ ε, a i) ^ n := by
  classical
  -- expand the powers into words
  have hA : ∀ ε : Finset (Fin n), (∑ i ∈ ε, a i) ^ n = ∑ w : Fin n → Fin n,
      if ∀ k, w k ∈ ε then (List.ofFn fun k => a (w k)).prod else 0 := by
    intro ε
    rw [show (∑ i ∈ ε, a i) = ∑ i : Fin n, if i ∈ ε then a i else 0 by
      rw [Finset.sum_ite_mem, Finset.univ_inter], pow_fintype_sum_eq_orderedFunctionSum]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact ofFn_prod_ite_eq (fun k => w k ∈ ε) (fun k => a (w k))
  simp_rw [hA, Finset.smul_sum]
  rw [Finset.sum_comm]
  -- inclusion and exclusion over `ε`
  have hB : ∀ w : Fin n → Fin n, ∑ ε : Finset (Fin n), ((-1 : ℤ) ^ (n - ε.card)) •
      (if ∀ k, w k ∈ ε then (List.ofFn fun k => a (w k)).prod else 0) =
      if Function.Surjective w then (List.ofFn fun k => a (w k)).prod else 0 := by
    intro w
    have h1 : ∀ ε : Finset (Fin n), ((-1 : ℤ) ^ (n - ε.card)) •
        (if ∀ k, w k ∈ ε then (List.ofFn fun k => a (w k)).prod else 0) =
        (if univ.image w ⊆ ε then (-1 : ℤ) ^ (n - ε.card) else 0) •
          (List.ofFn fun k => a (w k)).prod := fun ε => by
      have : (univ.image w ⊆ ε) ↔ ∀ k, w k ∈ ε := by simp [Finset.image_subset_iff]
      by_cases hε : ∀ k, w k ∈ ε
      · simp [hε, this.2 hε]
      · have h2 : ¬ univ.image w ⊆ ε := fun h => hε (this.1 h)
        simp [hε, h2]
    simp_rw [h1, ← Finset.sum_smul, sum_superset_neg_one_pow]
    have : (univ.image w = univ) ↔ Function.Surjective w := by
      rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_eq_univ]
    by_cases hw : Function.Surjective w
    · simp [this.2 hw, hw]
    · have h2 : ¬ univ.image w = univ := fun h => hw (this.1 h)
      simp [h2, hw]
  simp_rw [hB]
  rw [← Finset.sum_filter]
  -- the surjective words are the permutations
  refine (Finset.sum_bij' (fun σ _ => ⇑σ)
    (fun w hw => Equiv.ofBijective w ⟨Finite.injective_iff_surjective.2 (Finset.mem_filter.1 hw).2,
      (Finset.mem_filter.1 hw).2⟩)
    (fun σ _ => by simpa using σ.surjective) (fun w _ => by simp)
    (fun σ _ => Equiv.ext fun _ => rfl) (fun w _ => rfl) (fun σ _ => rfl))

end ClassicalAnalysis
