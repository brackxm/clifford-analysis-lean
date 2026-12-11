/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.WittIdempotent

/-!
# The vacuum: what all `𝔣ₖ` kill

For anticommuting square roots of `−1` (`CliffordGens`), an element `y` killed by every `𝔣ₖ` is fixed
by `I`: `Iₖ y = 𝔣ₖ𝔣ₖ† y = (1 − 𝔣ₖ†𝔣ₖ) y = y` (`hermIdem_mul_of_forall_witt_mul`); in particular
`I² = I` (`hermIdem_mul_hermIdem`). `𝔣ₖ` anticommutes with the `eₐ`, `a ≠ k, n + k`
(`witt_mul_G_of_ne`), so it kills `e_{a₁} ⋯ e_{aᵣ} y` with all `aᵢ` such
(`witt_mul_list_prod_mul_eq_zero`), and `I eₖ = I 𝔣ₖ` (`hermIdem_mul_G_castAdd`). These are the
steps by which [BBDeSESS07, Proposition 2.4] finds `s̄ I ∈ ℂ I`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace CliffordGens

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : CliffordGens R (n + n))

omit [Algebra ℂ R] in
private theorem list_prod_mul_eq_of_forall {l : List R} {y : R} (h : ∀ x ∈ l, x * y = y) :
    l.prod * y = y := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons, mul_assoc, ih fun z hz => h z (List.mem_cons_of_mem x hz),
      h x List.mem_cons_self]

/-- **An element killed by every `𝔣ₖ` is fixed by `I`.** -/
theorem hermIdem_mul_of_forall_witt_mul {y : R} (h : ∀ k, S.witt k * y = 0) :
    S.hermIdem * y = y := by
  refine list_prod_mul_eq_of_forall fun x hx => ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  have hk := S.witt_mul_wittDagger_add k k
  rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)] at hk
  have hk' : S.witt k * S.wittDagger k = 1 - S.wittDagger k * S.witt k := eq_sub_of_add_eq hk
  rw [wittIdem, hk', sub_mul, one_mul, mul_assoc, h k, mul_zero, sub_zero]

/-- **`I² = I`.** -/
theorem hermIdem_mul_hermIdem : S.hermIdem * S.hermIdem = S.hermIdem :=
  S.hermIdem_mul_of_forall_witt_mul S.witt_mul_hermIdem

/-- `𝔣ₖ eₐ = −eₐ 𝔣ₖ` for `a ≠ k, n + k`. -/
private theorem witt_mul_G_of_ne (k : Fin n) {a : Fin (n + n)} (h₁ : a ≠ Fin.castAdd n k)
    (h₂ : a ≠ Fin.natAdd n k) : S.witt k * S.G a = -(S.G a * S.witt k) := by
  have e₁ := S.G_anticomm (Fin.castAdd n k) a (Ne.symm h₁)
  have e₂ := S.G_anticomm (Fin.natAdd n k) a (Ne.symm h₂)
  simp only [S.witt_eq, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, e₁, e₂, smul_neg,
    smul_sub]
  module

/-- `𝔣ₖ` kills `e_{a₁} ⋯ e_{aᵣ} y` if it kills `y` and all `aᵢ ≠ k, n + k`. -/
theorem witt_mul_list_prod_mul_eq_zero (k : Fin n) {l : List (Fin (n + n))}
    (hl : ∀ a ∈ l, a ≠ Fin.castAdd n k ∧ a ≠ Fin.natAdd n k) {y : R} (hy : S.witt k * y = 0) :
    S.witt k * ((l.map S.G).prod * y) = 0 := by
  induction l with
  | nil => simpa using hy
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    rw [List.map_cons, List.prod_cons, mul_assoc, ← mul_assoc, S.witt_mul_G_of_ne k ha.1 ha.2,
      neg_mul, mul_assoc, ih fun b hb => hl b (List.mem_cons_of_mem a hb), mul_zero, neg_zero]

/-- `I eₖ = I 𝔣ₖ`. -/
theorem hermIdem_mul_G_castAdd (k : Fin n) :
    S.hermIdem * S.G (Fin.castAdd n k) = S.hermIdem * S.witt k := by
  rw [S.G_castAdd_eq, mul_sub, S.hermIdem_mul_wittDagger, sub_zero]

end CliffordGens

end ClassicalAnalysis
