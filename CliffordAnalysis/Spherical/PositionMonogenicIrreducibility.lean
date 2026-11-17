/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.MonogenicInvariantClassification

/-!
# The pieces `xʲ M_k` of the Fischer decomposition as `Spin(n)`-modules

[BDeSES08, p. 2] states that each space `xʲ M_k` of the Fischer decomposition is an irreducible
`Spin(m)`-module, for spinor values.  For the library's `Cl_{0,n}`-valued polynomials the faithful
statement concerns the `Spin(n)`-invariant right `Cl_{0,n}`-submodules
(`Spherical/MonogenicIrreducibility.lean`).  Since `xʲ` commutes with the action
`L(s) f(x) = s f(s̄ x s)` (`polynomialPosition_spinActionLinear`) and with right multiplication,
and is injective on `M_k`, the classification of `Spherical/MonogenicInvariantClassification.lean`
transfers from `M_k` to `xʲ M_k`:

* `eq_bot_or_eq_top_of_spin_invariant_positionMonogenic` — **`xʲ M_k` is irreducible** for
  `n ≥ 3` and `e_N² = −1` (`n ≡ 1, 2 (mod 4)`): an invariant right submodule of `xʲ M_k` is `0`
  or all of it.

For `n ≡ 0, 3 (mod 4)` the pieces `p± M_k` of `Spherical/MonogenicInvariantSubmodule.lean`
already split `M_k = x⁰ M_k`, so the irreducibility of the source belongs to spinor values.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-- Right multiplication commutes with `xʲ`. -/
theorem polynomialRightMul_polynomialPositionPower (a : EuclideanCliffordAlgebra n) (j : ℕ)
    (f : CliffordPolynomial n) :
    polynomialRightMul a (polynomialPositionPower j f) =
      polynomialPositionPower j (polynomialRightMul a f) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [polynomialPositionPower_succ, polynomialPositionPower_succ,
      polynomialRightMul_polynomialPosition, ih]

/-- `L(s)` commutes with `xʲ`. -/
theorem polynomialPositionPower_spinActionLinear (s : spinGroup (euclideanQuadraticForm n))
    (j : ℕ) (f : CliffordPolynomial n) :
    polynomialPositionPower j (spinActionLinear s f) =
      spinActionLinear s (polynomialPositionPower j f) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [polynomialPositionPower_succ, polynomialPositionPower_succ, ih,
      polynomialPosition_spinActionLinear]

/-- **The piece `xʲ M_k`** of the Fischer decomposition, as a right `Cl_{0,n}`-module. -/
def positionMonogenicRightSubmodule (n k j : ℕ) :
    Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n) where
  carrier := {g | ∃ f ∈ homogeneousMonogenicSubmodule n k, polynomialPositionPower j f = g}
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    refine ⟨f + g, add_mem hf hg, ?_⟩
    simp only [← polynomialPositionPowerLinearMap_apply, map_add]
  zero_mem' := ⟨0, zero_mem _, by rw [← polynomialPositionPowerLinearMap_apply, map_zero]⟩
  smul_mem' := by
    rintro a _ ⟨f, hf, rfl⟩
    refine ⟨polynomialRightMul a.unop f,
      (homogeneousMonogenicRightSubmodule n k).smul_mem a hf, ?_⟩
    rw [← polynomialRightMul_polynomialPositionPower]
    rfl

/-- **[BDeSES08, p. 2], in the right-module form**: for `n ≥ 3` with `e_N² = −1`
(`n ≡ 1, 2 (mod 4)`), every `Spin(n)`-invariant right submodule of `xʲ M_k` is `0` or `xʲ M_k`. -/
theorem eq_bot_or_eq_top_of_spin_invariant_positionMonogenic (hn : 3 ≤ n)
    (hE : euclideanPseudoscalar n * euclideanPseudoscalar n = -1) {k j : ℕ}
    {V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)}
    (hVM : V ≤ positionMonogenicRightSubmodule n k j)
    (hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V) :
    V = ⊥ ∨ V = positionMonogenicRightSubmodule n k j := by
  let W : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n) :=
    { carrier := {f | f ∈ homogeneousMonogenicSubmodule n k ∧ polynomialPositionPower j f ∈ V}
      add_mem' := fun {f g} hf hg => ⟨add_mem hf.1 hg.1, by
        have := add_mem hf.2 hg.2
        rwa [← polynomialPositionPowerLinearMap_apply, ← polynomialPositionPowerLinearMap_apply,
          ← map_add, polynomialPositionPowerLinearMap_apply] at this⟩
      zero_mem' := ⟨zero_mem _, by
        rw [← polynomialPositionPowerLinearMap_apply, map_zero]; exact zero_mem _⟩
      smul_mem' := fun a f hf => ⟨(homogeneousMonogenicRightSubmodule n k).smul_mem a hf.1, by
        change polynomialPositionPower j (polynomialRightMul a.unop f) ∈ V
        rw [← polynomialRightMul_polynomialPositionPower]
        exact V.smul_mem a hf.2⟩ }
  have hWM : W ≤ homogeneousMonogenicRightSubmodule n k := fun f hf => hf.1
  have hWL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ W, spinActionLinear s f ∈ W :=
    fun s f hf => ⟨spinActionLinear_mem_homogeneousMonogenicSubmodule s hf.1, by
      rw [polynomialPositionPower_spinActionLinear]; exact hL s _ hf.2⟩
  rcases eq_bot_or_eq_top_of_spin_invariant hn hE hWM hWL with hW | hW
  · left
    refine (Submodule.eq_bot_iff V).2 fun v hv => ?_
    obtain ⟨f, hf, rfl⟩ := hVM hv
    have hfW : f ∈ W := ⟨hf, hv⟩
    rw [hW, Submodule.mem_bot] at hfW
    rw [hfW, ← polynomialPositionPowerLinearMap_apply, map_zero]
  · right
    refine le_antisymm hVM ?_
    rintro _ ⟨f, hf, rfl⟩
    have hfW : f ∈ W := by rw [hW]; exact hf
    exact hfW.2

end CliffordAnalysis
