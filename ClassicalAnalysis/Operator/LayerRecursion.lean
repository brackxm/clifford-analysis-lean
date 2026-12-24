/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.IsotypicComponent

/-!
# Complete Fischer decompositions from one-step splittings

The recursion behind every complete Fischer decomposition `X_k = ⨁_{2p ≤ k} R^p B_{k−2p}`: if
`X_{n+2} = B_{n+2} ⊕ R X_n` for every `n`, `X_n = B_n` for `n < 2`, and `R` is injective, then the
layers `R^p B_{k−2p}` are independent and span `X_k` (`layerRecursionPiece_spec`). The independence
is the head-and-tail criterion for `ℕ`-indexed families (`iSupIndep_nat_of_succ`).

Used for [Lav10, (13)] (`Spherical/HodgeInframonogenic.lean`) and [MPS10, Corollary 1]
(`Spherical/InframonogenicFischer.lean`).
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- An `ℕ`-indexed family is independent when its head is disjoint from the sum of its tail and
the tail is independent. -/
theorem iSupIndep_nat_of_succ {N : ℕ → Submodule R M}
    (h0 : Disjoint (N 0) (⨆ p, N (p + 1))) (hs : iSupIndep fun p => N (p + 1)) : iSupIndep N := by
  intro i
  rcases i with _ | q
  · refine h0.mono_right (iSup₂_le fun j hj => ?_)
    obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
    exact le_iSup (fun p => N (p + 1)) p
  · have hq := hs q
    have hle : (⨆ (j) (_ : j ≠ q + 1), N j) ≤ (⨆ (p) (_ : p ≠ q), N (p + 1)) ⊔ N 0 := by
      refine iSup₂_le fun j hj => ?_
      rcases j with _ | p
      · exact le_sup_right
      · exact le_sup_of_le_left (le_iSup₂_of_le (f := fun p (_ : p ≠ q) => N (p + 1)) p
          (fun h => hj (by rw [h])) le_rfl)
    refine Disjoint.mono_right hle (Disjoint.disjoint_sup_right_of_disjoint_sup_left hq ?_)
    refine h0.symm.mono_left (sup_le (le_iSup (fun p => N (p + 1)) q) (iSup₂_le fun p _ => ?_))
    exact le_iSup (fun p => N (p + 1)) p

/-- The layer `R^p B_{k−2p}` of `X_k`, `0` for `2p > k`. -/
def layerRecursionPiece (T : M →ₗ[R] M) (B : ℕ → Submodule R M) (k p : ℕ) : Submodule R M :=
  if 2 * p ≤ k then (B (k - 2 * p)).map (T ^ p) else ⊥

theorem layerRecursionPiece_zero (T : M →ₗ[R] M) (B : ℕ → Submodule R M) (k : ℕ) :
    layerRecursionPiece T B k 0 = B k := by
  simp [layerRecursionPiece, Module.End.one_eq_id]

theorem layerRecursionPiece_succ (T : M →ₗ[R] M) (B : ℕ → Submodule R M) (n p : ℕ) :
    layerRecursionPiece T B (n + 2) (p + 1) = (layerRecursionPiece T B n p).map T := by
  unfold layerRecursionPiece
  by_cases h : 2 * p ≤ n
  · rw [ite_eq_left (by omega), ite_eq_left h, ← Submodule.map_comp, ← Module.End.mul_eq_comp,
      ← pow_succ', show n + 2 - 2 * (p + 1) = n - 2 * p by omega]
  · rw [ite_eq_right (by omega), ite_eq_right h, Submodule.map_bot]

/-- **The complete decomposition from the one-step splittings**: if `X_n = B_n` for `n < 2`,
`X_{n+2} = B_{n+2} ⊕ T X_n`, and `T` is injective, then `X_k = ⨁_{2p ≤ k} T^p B_{k−2p}`. -/
theorem layerRecursionPiece_spec (T : M →ₗ[R] M) (hT : Function.Injective T)
    (B X : ℕ → Submodule R M) (hsmall : ∀ n < 2, B n = X n)
    (hstep : ∀ n, B (n + 2) ⊔ (X n).map T = X (n + 2) ∧ Disjoint (B (n + 2)) ((X n).map T))
    (k : ℕ) :
    ⨆ p, layerRecursionPiece T B k p = X k ∧ iSupIndep (layerRecursionPiece T B k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · have hzero : ∀ p, layerRecursionPiece T B k (p + 1) = ⊥ := fun p => by
        unfold layerRecursionPiece; rw [ite_eq_right (by omega)]
      refine ⟨le_antisymm (iSup_le fun p => ?_) ?_, ?_⟩
      · rcases p with _ | p
        · rw [layerRecursionPiece_zero, hsmall k hk]
        · rw [hzero]; exact bot_le
      · rw [← hsmall k hk, ← layerRecursionPiece_zero T B k]
        exact le_iSup (layerRecursionPiece T B k) 0
      · exact iSupIndep_nat_of_succ (by simp [hzero])
          (by simp only [hzero]; exact fun _ => disjoint_bot_left)
    obtain ⟨n, rfl⟩ : ∃ n', k = n' + 2 := ⟨k - 2, by omega⟩
    obtain ⟨hsup, hind⟩ := ih n (by omega)
    have htail : ⨆ p, layerRecursionPiece T B (n + 2) (p + 1) = (X n).map T := by
      simp only [layerRecursionPiece_succ, ← Submodule.map_iSup, hsup]
    obtain ⟨h1, h2⟩ := hstep n
    refine ⟨?_, iSupIndep_nat_of_succ ?_ ?_⟩
    · rw [← h1, ← htail, ← layerRecursionPiece_zero T B (n + 2), iSup_split_single _ 0]
      congr 1
      refine le_antisymm (iSup₂_le fun j hj => ?_) (iSup_le fun p => ?_)
      · obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
        exact le_iSup (fun p => layerRecursionPiece T B (n + 2) (p + 1)) p
      · exact le_iSup₂_of_le (f := fun j (_ : j ≠ 0) => layerRecursionPiece T B (n + 2) j)
          (p + 1) (by omega) le_rfl
    · rw [htail, layerRecursionPiece_zero]; exact h2
    · simp only [layerRecursionPiece_succ]
      exact iSupIndep.map_of_injective hind _ hT

end ClassicalAnalysis
