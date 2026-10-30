/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Ordered expansion of powers of finite sums

The noncommutative expansion of a power of a finite sum.  A `Finset.prod` cannot encode the words
because the ring is not assumed commutative.  The right indexing object is a function
`Fin d → α`, evaluated in the canonical order by `List.ofFn` and `List.prod`.

The file is Clifford-free and imports only mathlib: `Finset.sum_pow'` needs `CommSemiring` and
`Finset.sum_pow_of_commute` a pairwise-`Commute` hypothesis, so
`pow_fintype_sum_eq_orderedFunctionSum` is a candidate for mathlib as it stands.  Its consumer is
the polarization proof of `V_α = CK(x^α)`
(`IndependentProofs/Polarization/FueterPowerSum.lean`).

The induction deliberately uses `pow_succ'`, not `pow_succ`: separating the first letter of a
word gives `f a * tail`, so the new finite-sum factor must be on the left.
-/

@[expose] public section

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
      exact Fintype.sum_equiv (Equiv.subtypePiEquivPi (p := fun _ (a : α) => p a)).symm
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
Indexing by a subtype keeps the product ordered, which `Finset.prod` would not,
since it needs commutativity.  It does not remove the indicator form:
the polarization argument needs a sum over *all* words with
`if ∀ k, w k ∈ s then … else 0`, and
`ckFueterPositionSetSum_pow_eq_orderedFunctionSum` converts to it through
`sum_piSubtype_eq_sum_ite`.  That reindexing is deferred to there, not avoided. -/
theorem pow_finset_sum_eq_orderedSubtypeFunctionSum
    {R α : Type*} [Semiring R]
    (s : Finset α) (f : α → R) (d : ℕ) :
    (∑ a ∈ s, f a) ^ d =
      ∑ w : Fin d → {a // a ∈ s},
        (List.ofFn (fun k => f (w k).1)).prod := by
  rw [← Finset.sum_coe_sort s f]
  exact pow_fintype_sum_eq_orderedFunctionSum
    (R := R) (α := {a // a ∈ s}) (fun a => f a.1) d

end CliffordAnalysis
