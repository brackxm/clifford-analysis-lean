/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic.FieldSimp

/-!
# Partial derivatives of polynomials are onto

Over a field of characteristic zero, every polynomial is a partial derivative in each variable:
`a xˢ = ∂ᵢ (a/(sᵢ + 1) xˢ⁺ᵉⁱ)`. The file is Clifford-free and imports only mathlib, which has
`MvPolynomial.pderiv` but no antiderivative; `pderiv_surjective` is a candidate for mathlib as it
stands. Its consumer is the construction of monogenic primitives (`CK/Primitive.lean`).
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open MvPolynomial

/-- **`∂ᵢ` is onto the polynomials** over a field of characteristic zero:
`a xˢ = ∂ᵢ (a/(sᵢ + 1) xˢ⁺ᵉⁱ)`. -/
theorem pderiv_surjective {σ K : Type*} [Field K] [CharZero K] (i : σ) :
    Function.Surjective (pderiv i : MvPolynomial σ K → MvPolynomial σ K) := by
  classical
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
      refine ⟨monomial (s + Finsupp.single i 1) (a / ((s i : K) + 1)), ?_⟩
      rw [pderiv_monomial, add_tsub_cancel_right]
      congr 1
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
      field_simp
  | add p q hp hq =>
      obtain ⟨p', rfl⟩ := hp
      obtain ⟨q', rfl⟩ := hq
      exact ⟨p' + q', map_add _ _ _⟩

end ClassicalAnalysis
