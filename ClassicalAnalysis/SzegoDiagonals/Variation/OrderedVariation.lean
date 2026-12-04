/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Coefficient.FiniteCoefficient

@[expose] public section

/-!
# Fourfold finite variation recurrence

This file proves the finite combinatorial step turning the differentiated
reproducing identity into the sum of 24 ordered operator chains. The operators
are arbitrary additive endomorphisms and need not commute. No continuity,
boundedness, or analytic kernel identity is assumed or asserted here.

The recurrence itself is a visible hypothesis. Establishing that recurrence
for Eulerian derivatives of the actual moving-domain kernel is separate
analytic work.
-/

namespace ClassicalAnalysis.SzegoDiagonals.OrderedVariation

open FiniteCoefficient

variable {E : Type*} [AddCommGroup E]

/-- One ordered chain, with the first label the outermost operator. -/
def orderedChain (L : Fin 4 → E →+ E) (v : E) (o : Order4) : E :=
  L o.1 (L o.2.1 (L o.2.2.1 (L o.2.2.2 v)))

/-- The finite recurrence obtained by differentiating the reproducing identity
in distinct parameter slots. Each slot is removed exactly once. -/
def Recurrence (L : Fin 4 → E →+ E) (k : Finset (Fin 4) → E) : Prop :=
  ∀ J : Finset (Fin 4), J.Nonempty →
    k J = -∑ i ∈ J, L i (k (J.erase i))

theorem recurrence_singleton (L : Fin 4 → E →+ E) (k : Finset (Fin 4) → E)
    (hrec : Recurrence L k) (i : Fin 4) :
    k {i} = -L i (k ∅) := by
  simpa using hrec {i} (by simp)

theorem recurrence_pair (L : Fin 4 → E →+ E) (k : Finset (Fin 4) → E)
    (hrec : Recurrence L k) {i j : Fin 4} (hij : i ≠ j) :
    k {i, j} = L i (L j (k ∅)) + L j (L i (k ∅)) := by
  rw [hrec {i, j} (by simp)]
  simp [Finset.erase_insert_of_ne, hij, recurrence_singleton L k hrec]
  abel

theorem recurrence_triple (L : Fin 4 → E →+ E) (k : Finset (Fin 4) → E)
    (hrec : Recurrence L k) {i j l : Fin 4}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    k {i, j, l} =
      -(L i (L j (L l (k ∅)) + L l (L j (k ∅))) +
        L j (L i (L l (k ∅)) + L l (L i (k ∅))) +
        L l (L i (L j (k ∅)) + L j (L i (k ∅)))) := by
  rw [hrec {i, j, l} (by simp)]
  simp [Finset.erase_insert_of_ne, hij, hil, hjl,
    recurrence_pair L k hrec hij, recurrence_pair L k hrec hil,
    recurrence_pair L k hrec hjl]
  abel

theorem univ_fin_four : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by
  decide

/-- Four applications of the negative recurrence give the positive sum of all
24 ordered chains. No commutation of the endomorphisms is used. -/
theorem fourfold_recurrence_eq_ordered_sum
    (L : Fin 4 → E →+ E) (k : Finset (Fin 4) → E)
    (hrec : Recurrence L k) :
    k Finset.univ = (orders.map (orderedChain L (k ∅))).sum := by
  have h012 := recurrence_triple L k hrec
    (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
  have h013 := recurrence_triple L k hrec
    (i := 0) (j := 1) (l := 3) (by decide) (by decide) (by decide)
  have h023 := recurrence_triple L k hrec
    (i := 0) (j := 2) (l := 3) (by decide) (by decide) (by decide)
  have h123 := recurrence_triple L k hrec
    (i := 1) (j := 2) (l := 3) (by decide) (by decide) (by decide)
  rw [univ_fin_four, hrec {0, 1, 2, 3} (by simp)]
  simp [Finset.erase_insert_of_ne, h012, h013, h023, h123,
    orders, orderedChain, map_add, map_neg]
  abel

/-- The operator labels may come from any type. The four parameter slots stay
distinct; their associated operators are allowed to coincide. -/
theorem fourfold_recurrence_eq_labeled_sum {ι : Type*}
    (L : ι → E →+ E) (label : Fin 4 → ι) (k : Finset (Fin 4) → E)
    (hrec : Recurrence (fun i => L (label i)) k) :
    k Finset.univ =
      (orders.map (orderedChain (fun i => L (label i)) (k ∅))).sum :=
  fourfold_recurrence_eq_ordered_sum _ _ hrec

end ClassicalAnalysis.SzegoDiagonals.OrderedVariation
