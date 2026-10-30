/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SignatureSimple

/-!
# When `ℝ_{p,q}` is simple for `p + q` odd

[DSS92, I.1.9.2 (2), p. 68]: for `n = p + q` odd, `ℝ_{p,q}` is simple exactly when
`p − q ≡ 3 (mod 4)` (`e_N² = −1`), and otherwise the sum of two simple ideals.  The library has
`p = 0` (`isSimpleRing_of_mod_four_eq_one`, `euclideanSplitEquiv`); here:

* `isSimpleRing_matrix_iff` — `A(m)` is simple iff `A` is (`TwoSidedIdeal.orderIsoMatrix`);
  `not_isSimpleRing_prod` — a product of two nontrivial rings is not simple.
* `isSimpleRing_sigCliffordAlgebra_iff_of_odd` — **for `p + q` odd, `ℝ_{p,q}` is simple iff
  `p + 3q ≡ 3 (mod 4)`**, i.e. `p − q ≡ 3 (mod 4)`, by induction along `ℝ_{p+1,q+1} ≅ ℝ_{p,q}(2)`
  and `ℝ_{p+8,0} ≅ ℝ_{p,0}(16)` from `Cl_{0,q}`, `ℝ_{1,0} ≅ ℝ ⊕ ℝ` and
  `ℝ_{3,0}, ℝ_{5,0}, ℝ_{7,0} ≅ ℝ(2) ⊗ ℝ_{0,1}, ℝ(2) ⊗ ℝ_{0,3}, ℝ(2) ⊗ ℝ_{0,5}`.

## Deviations from the source

The source reads both cases off the centre `ℝ ⊕ ℝ e_N` (a field `ℂ` or `ℝ ⊕ ℝ`); here simplicity
is transported from `Cl_{0,q}` along the classification isomorphisms, and the decomposition into
two simple ideals for `p − q ≡ 1 (mod 4)` is `Euclidean/SignatureSplit.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- `A(m)` is simple iff `A` is. -/
theorem isSimpleRing_matrix_iff {ι A : Type*} [Ring A] [Fintype ι] [Nonempty ι] :
    IsSimpleRing (Matrix ι ι A) ↔ IsSimpleRing A := by
  classical
  refine ⟨fun h => ⟨?_⟩, fun h => inferInstance⟩
  have := h.simple
  exact (TwoSidedIdeal.orderIsoMatrix (n := ι) (R := A)).isSimpleOrder

/-- A product of two nontrivial rings is not simple. -/
theorem not_isSimpleRing_prod {A B : Type*} [Ring A] [Ring B] [Nontrivial A] [Nontrivial B] :
    ¬ IsSimpleRing (A × B) := fun h => by
  have hinj := (RingHom.fst A B).injective
  have : ((0 : A), (1 : B)) = (0, 0) := hinj (by simp)
  exact one_ne_zero (congrArg Prod.snd this)

theorem isSimpleRing_congr {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) :
    IsSimpleRing A ↔ IsSimpleRing B :=
  ⟨fun h => IsSimpleRing.of_ringEquiv e h, fun h => IsSimpleRing.of_ringEquiv e.symm h⟩

/-- `ℝ_{0,q}`, `q` odd: simple iff `q ≡ 1 (mod 4)`. -/
theorem isSimpleRing_sigCliffordAlgebra_zero_left_iff {q : ℕ} (hq : Odd q) :
    IsSimpleRing (SigCliffordAlgebra 0 q) ↔ q % 4 = 1 := by
  rw [isSimpleRing_congr (sigZeroEquivEuclidean q).toRingEquiv]
  have h4 : q % 4 = 1 ∨ q % 4 = 3 := by obtain ⟨m, rfl⟩ := hq; omega
  rcases h4 with h | h
  · exact ⟨fun _ => h, fun _ => isSimpleRing_of_mod_four_eq_one h⟩
  · refine ⟨fun hs => ?_, fun h' => by omega⟩
    exact absurd ((isSimpleRing_congr (euclideanSplitEquiv h).toRingEquiv).2 hs)
      not_isSimpleRing_prod

/-- `ℝ_{2+k,0} ≅ ℝ_{0,k}(2)`. -/
def sigTwoZeroMatrixTensorEquiv (k : ℕ) :
    SigCliffordAlgebra (2 + k) 0 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) (SigCliffordAlgebra 0 k) :=
  (sigTwoZeroTensorEquiv 0 k).trans
    ((Algebra.TensorProduct.congr sigTwoZeroMatrixEquiv AlgEquiv.refl).trans
      (matrixTwoTensorLeftEquiv _))

/-- `ℝ_{p,0}`, `p` odd: simple iff `p ≡ 3 (mod 4)`. -/
theorem isSimpleRing_sigCliffordAlgebra_zero_right_iff :
    ∀ p : ℕ, Odd p → (IsSimpleRing (SigCliffordAlgebra p 0) ↔ p % 4 = 3)
  | 0, h => absurd h (by decide)
  | 1, _ => by
      rw [isSimpleRing_congr sigOneZeroEquiv.toRingEquiv]
      exact ⟨fun h => absurd h not_isSimpleRing_prod, fun h => absurd h (by decide)⟩
  | 2, h => absurd h (by decide)
  | 3, _ => by
      rw [isSimpleRing_congr (sigTwoZeroMatrixTensorEquiv 1).toRingEquiv, isSimpleRing_matrix_iff,
        isSimpleRing_sigCliffordAlgebra_zero_left_iff (by decide)]
      decide
  | 4, h => absurd h (by decide)
  | 5, _ => by
      rw [isSimpleRing_congr (sigTwoZeroMatrixTensorEquiv 3).toRingEquiv, isSimpleRing_matrix_iff,
        isSimpleRing_sigCliffordAlgebra_zero_left_iff (by decide)]
      decide
  | 6, h => absurd h (by decide)
  | 7, _ => by
      rw [isSimpleRing_congr (sigTwoZeroMatrixTensorEquiv 5).toRingEquiv, isSimpleRing_matrix_iff,
        isSimpleRing_sigCliffordAlgebra_zero_left_iff (by decide)]
      decide
  | p + 8, h => by
      rw [isSimpleRing_congr ((sigCliffordCongr (add_comm p 8) rfl).trans
          (sigPeriodicityEquivLeft p 0)).toRingEquiv, isSimpleRing_matrix_iff,
        isSimpleRing_sigCliffordAlgebra_zero_right_iff p (by
          rw [Nat.odd_add] at h; exact h.2 (by decide))]
      omega

/-- **For `p + q` odd, `ℝ_{p,q}` is simple iff `p − q ≡ 3 (mod 4)`** [DSS92, I.1.9.2 (2), p. 68],
written `p + 3q ≡ 3 (mod 4)`. -/
theorem isSimpleRing_sigCliffordAlgebra_iff_of_odd :
    ∀ p q : ℕ, Odd (p + q) → (IsSimpleRing (SigCliffordAlgebra p q) ↔ (p + 3 * q) % 4 = 3)
  | 0, q, h => by
      rw [isSimpleRing_sigCliffordAlgebra_zero_left_iff (by simpa using h)]
      omega
  | p + 1, 0, h => by
      rw [isSimpleRing_sigCliffordAlgebra_zero_right_iff (p + 1) h]
  | p + 1, q + 1, h => by
      rw [isSimpleRing_congr ((sigCliffordCongr (add_comm p 1) (add_comm q 1)).trans
          (sigOneOneMatrixTensorEquiv p q)).toRingEquiv, isSimpleRing_matrix_iff,
        isSimpleRing_sigCliffordAlgebra_iff_of_odd p q (by
          rw [show p + 1 + (q + 1) = p + q + 2 by ring, Nat.odd_add] at h
          exact h.2 (by decide))]
      omega

end CliffordAnalysis
