/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.CK.Symmetrized
import Mathlib.Data.Fintype.BigOperators

/-!
# Ordered expansion of powers of finite sums

The polarization proof for arbitrary symmetrized Fueter products needs the
noncommutative expansion of a power of a finite sum.  A `Finset.prod` cannot
encode the words because the ambient CK product is noncommutative.  The right
indexing object is a function `Fin d → α`, evaluated in the canonical order by
`List.ofFn` and `List.prod`.

`pow_fintype_sum_eq_orderedFunctionSum` isolates that algebraic fact
independently of Clifford analysis, as do the two results derived from it below.
The file as a whole is *not* Clifford-free: its first import is
`CliffordAnalysis.CK.Symmetrized`, and the last three theorems are Fueter
specializations.
The induction deliberately uses `pow_succ'`, not `pow_succ`: separating the
first letter of a word gives `f a * tail`, so the new finite-sum factor must be
on the left.  This fixes the orientation issue in the earlier experimental
polarization expansion.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- **Ordered noncommutative multinomial expansion.**  No commutativity of
multiplication is assumed.  Every function `w : Fin d → α` contributes the
word `f (w 0) * ... * f (w (d-1))` exactly once. -/
theorem pow_fintype_sum_eq_orderedFunctionSum
    {R α : Type*} [Semiring R] [Fintype α]
    (f : α → R) (d : ℕ) :
    (∑ a : α, f a) ^ d =
      ∑ w : Fin d → α, (List.ofFn (fun k => f (w k))).prod := by
  classical
  induction d with
  | zero =>
      simp
  | succ d ih =>
      rw [pow_succ', ih, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) => α))
        (fun q : α × (Fin d → α) =>
          f q.1 * (List.ofFn (fun k => f (q.2 k))).prod)
        (fun w : Fin (d + 1) → α =>
          (List.ofFn (fun k => f (w k))).prod) ?_
      intro q
      rcases q with ⟨a, w⟩
      simp [Fin.consEquiv, List.ofFn_succ]

/-- Functions with values in a subtype are the same as ambient functions that
satisfy the subtype predicate pointwise.  This equivalence is the clean
reindexing step from selected position words to global position functions. -/
def piSubtypeEquivSubtypeForall {ι α : Type*} (p : α → Prop) :
    (ι → {a // p a}) ≃ {f : ι → α // ∀ i, p (f i)} where
  toFun w := ⟨fun i => (w i).1, fun i => (w i).2⟩
  invFun w := fun i => ⟨w.1 i, w.2 i⟩
  left_inv w := by
    funext i
    apply Subtype.ext
    rfl
  right_inv w := by
    apply Subtype.ext
    rfl

/-- Reindex a sum over functions into a subtype as a sum over all ambient
functions with an indicator for satisfying the subtype predicate pointwise.
The explicit `Fintype` argument for the subtype is intentional: finite-set
membership subtypes carry a specialized enumeration in Lean 4.34, and keeping
that instance as a parameter makes this equality usable without changing the
concrete `Finset.univ` appearing in the caller's sum. -/
theorem sum_piSubtype_eq_sum_ite
    {ι α M : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [AddCommMonoid M]
    (p : α → Prop) [DecidablePred p] [Fintype {a // p a}]
    (F : (ι → α) → M) :
    (∑ w : ι → {a // p a}, F (fun i => (w i).1)) =
      ∑ w : ι → α, if (∀ i, p (w i)) then F w else 0 := by
  classical
  calc
    _ = ∑ w : {f : ι → α // ∀ i, p (f i)}, F w.1 := by
      exact Fintype.sum_equiv (piSubtypeEquivSubtypeForall p)
        (fun w : ι → {a // p a} => F (fun i => (w i).1))
        (fun w : {f : ι → α // ∀ i, p (f i)} => F w.1)
        (fun _ => rfl)
    _ = Finset.sum (Finset.univ.filter fun w : ι → α => ∀ i, p (w i)) F := by
      simpa using
        (Finset.sum_subtype_eq_sum_filter
          (s := (Finset.univ : Finset (ι → α)))
          (p := fun w : ι → α => ∀ i, p (w i))
          F)
    _ = ∑ w : ι → α, if (∀ i, p (w i)) then F w else 0 := by
      rw [Finset.sum_filter]

/-- **Ordered expansion for a selected finite set.**  A power of a finset sum
is indexed by words whose letters carry proofs that they lie in that finset.
This avoids the commutativity bug of finset products and also avoids a later
indicator-function reindexing step. -/
theorem pow_finset_sum_eq_orderedSubtypeFunctionSum
    {R α : Type*} [Semiring R]
    (s : Finset α) (f : α → R) (d : ℕ) :
    (∑ a ∈ s, f a) ^ d =
      ∑ w : Fin d → {a // a ∈ s},
        (List.ofFn (fun k => f (w k).1)).prod := by
  rw [← Finset.sum_coe_sort s f]
  exact pow_fintype_sum_eq_orderedFunctionSum
    (R := R) (α := {a // a ∈ s}) (fun a => f a.1) d

/-- Specialization of the ordered expansion to the Fueter variables attached
to all positions of a coordinate word.  The word on the right is the honest
ambient product in the canonical `Fin d` order. -/
theorem ckFueterPositionSum_pow_eq_orderedFunctionSum
    {n : ℕ} (l : List (Fin n)) (d : ℕ) :
    (∑ p : Fin l.length, ckFueterVariable (l.get p)) ^ d =
      ∑ w : Fin d → Fin l.length,
        ckFueterWordProduct (List.ofFn (fun k => l.get (w k))) := by
  simpa [ckFueterWordProduct, List.map_ofFn, Function.comp_def] using
    (pow_fintype_sum_eq_orderedFunctionSum
      (R := CKPolynomial n) (α := Fin l.length)
      (fun p => ckFueterVariable (l.get p)) d)

/-- Polarization-ready specialization: a power of the sum over a selected set
of positions expands into ordered words entirely contained in that selected
set. -/
theorem ckFueterPositionSetSum_pow_eq_orderedSubtypeFunctionSum
    {n : ℕ} (l : List (Fin n)) (s : Finset (Fin l.length)) (d : ℕ) :
    (∑ p ∈ s, ckFueterVariable (l.get p)) ^ d =
      ∑ w : Fin d → {p : Fin l.length // p ∈ s},
        ckFueterWordProduct (List.ofFn (fun k => l.get (w k).1)) := by
  simpa [ckFueterWordProduct, List.map_ofFn, Function.comp_def] using
    (pow_finset_sum_eq_orderedSubtypeFunctionSum
      (R := CKPolynomial n) s
      (fun p : Fin l.length => ckFueterVariable (l.get p)) d)

/-- The selected-position expansion in the global indexing form used by
inclusion-exclusion.  A global ordered word contributes exactly when every one
of its positions lies in the selected finset. -/
theorem ckFueterPositionSetSum_pow_eq_orderedFunctionSum
    {n : ℕ} (l : List (Fin n)) (s : Finset (Fin l.length)) (d : ℕ) :
    (∑ p ∈ s, ckFueterVariable (l.get p)) ^ d =
      ∑ w : Fin d → Fin l.length,
        if (∀ k, w k ∈ s) then
          ckFueterWordProduct (List.ofFn (fun k => l.get (w k)))
        else 0 := by
  rw [ckFueterPositionSetSum_pow_eq_orderedSubtypeFunctionSum]
  simpa using
    (sum_piSubtype_eq_sum_ite
      (ι := Fin d) (α := Fin l.length) (M := CKPolynomial n)
      (p := fun p : Fin l.length => p ∈ s)
      (F := fun w =>
        ckFueterWordProduct (List.ofFn (fun k => l.get (w k)))))

end CliffordAnalysis
