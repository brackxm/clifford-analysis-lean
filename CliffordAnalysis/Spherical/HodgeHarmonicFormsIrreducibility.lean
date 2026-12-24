/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeDeRhamIrreducibilityLowDimension

/-!
# The pieces `U`, `V`, `W` of the harmonic forms are irreducible `O(m)`-modules

[DLS11, Lemma 3, p. 7]: `U^s_k`, `V^s_k`, `W^s_k` are irreducible `O(m)`-modules, isomorphic to
`H^{s−1}_{k−1}`, `H^{s+1}_{k−1}`, `H^s_{k−2}`.  The isomorphisms `x ∧`, `x ·`, `w` of
`Spherical/HodgeHarmonicForms.lean` commute with the action `formOrthogonalAction`
(`Spherical/HodgeDeRhamAction.lean`), and `H^s_k` is irreducible
(`hodgeDeRham_eq_bot_or_eq_of_invariant'`, every `m ≥ 1`), so:

* `map_eq_bot_or_eq_of_invariant` — the image of `H^s_k` under an equivariant map is irreducible;
* `hodgeUSubmodule_eq_bot_or_eq_of_invariant`, `hodgeVSubmodule_eq_bot_or_eq_of_invariant`,
  `hodgeWSubmodule_eq_bot_or_eq_of_invariant` — the three pieces are irreducible, `m ≥ 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

variable {m : ℕ}

/-- **The image of `H^s_k` under an `O(m)`-equivariant map is irreducible**, `m ≥ 1`. -/
theorem map_eq_bot_or_eq_of_invariant (hm : 1 ≤ m) {s k : ℕ}
    (f : Module.End ℝ (CliffordPolynomial m))
    (hf : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) P,
      f (formOrthogonalAction A P) = formOrthogonalAction A (f P))
    {V : Submodule ℝ (CliffordPolynomial m)} (hV : V ≤ (hodgeDeRhamSubmodule m s k).map f)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    V = ⊥ ∨ V = (hodgeDeRhamSubmodule m s k).map f := by
  rcases hodgeDeRham_eq_bot_or_eq_of_invariant' hm (V := hodgeDeRhamSubmodule m s k ⊓ V.comap f)
      inf_le_left (fun A P hP => ⟨formOrthogonalAction_mem_hodgeDeRham A hP.1, by
        change f _ ∈ V
        rw [hf]
        exact hinv A _ hP.2⟩) with h | h
  · left
    rw [Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨P, hP, rfl⟩ := hV hv
    have : P ∈ hodgeDeRhamSubmodule m s k ⊓ V.comap f := ⟨hP, hv⟩
    rw [h, Submodule.mem_bot] at this
    rw [this, map_zero]
  · right
    refine le_antisymm hV ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [← h] at hP
    exact hP.2

/-- **[DLS11, Lemma 3]**: `U^s_k` is an irreducible `O(m)`-module, `m ≥ 1`. -/
theorem hodgeUSubmodule_eq_bot_or_eq_of_invariant (hm : 1 ≤ m) {s k : ℕ}
    {V : Submodule ℝ (CliffordPolynomial m)} (hV : V ≤ hodgeUSubmodule m s k)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    V = ⊥ ∨ V = hodgeUSubmodule m s k := by
  by_cases h : 1 ≤ s ∧ 1 ≤ k
  · rw [hodgeUSubmodule_eq_map h.1 h.2] at hV ⊢
    exact map_eq_bot_or_eq_of_invariant hm _ (fun A P => positionOuterOn_formOrthogonalAction A P)
      hV hinv
  · rw [hodgeUSubmodule, ite_eq_right h] at hV ⊢
    exact Or.inl (le_bot_iff.1 hV)

/-- **[DLS11, Lemma 3]**: `V^s_k` is an irreducible `O(m)`-module, `m ≥ 1`. -/
theorem hodgeVSubmodule_eq_bot_or_eq_of_invariant (hm : 1 ≤ m) {s k : ℕ}
    {V : Submodule ℝ (CliffordPolynomial m)} (hV : V ≤ hodgeVSubmodule m s k)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    V = ⊥ ∨ V = hodgeVSubmodule m s k := by
  by_cases h : 1 ≤ k
  · rw [hodgeVSubmodule_eq_map h] at hV ⊢
    exact map_eq_bot_or_eq_of_invariant hm _ (fun A P => positionInnerOn_formOrthogonalAction A P)
      hV hinv
  · rw [hodgeVSubmodule, ite_eq_right h] at hV ⊢
    exact Or.inl (le_bot_iff.1 hV)

/-- **[DLS11, Lemma 3]**: `W^s_k` is an irreducible `O(m)`-module, `m ≥ 1`. -/
theorem hodgeWSubmodule_eq_bot_or_eq_of_invariant (hm : 1 ≤ m) {s k : ℕ}
    {V : Submodule ℝ (CliffordPolynomial m)} (hV : V ≤ hodgeWSubmodule m s k)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    V = ⊥ ∨ V = hodgeWSubmodule m s k := by
  by_cases h : 2 ≤ k
  · rw [hodgeWSubmodule_eq_map h] at hV ⊢
    exact map_eq_bot_or_eq_of_invariant hm _ (fun A P => hodgeWMap_formOrthogonalAction s _ A P)
      hV hinv
  · rw [hodgeWSubmodule, ite_eq_right h] at hV ⊢
    exact Or.inl (le_bot_iff.1 hV)

end CliffordAnalysis
