/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Curves in a finite-dimensional subspace, differentiated through separating functionals

Clifford-free.  A curve `γ` in a finite-dimensional subspace `W` of a real vector space `E` without
a topology, whose values are tested by a family of linear functionals `ev i` separating `W`, each
`t ↦ ev i (γ t)` differentiable at `t₀`: then `γ` has a derivative `w ∈ W` in the sense that every
linear functional `φ` on `E` has `t ↦ φ (γ t)` differentiable at `t₀` with derivative `φ w`
(`exists_hasDerivAt_of_finiteDimensional`).  The functionals `ev i` restricted to `W` span its
dual (`span_range_domRestrict_eq_top`), so the coordinates of `γ t` in a basis of `W` are finite
combinations of the `ev i (γ t)`.

This differentiates group actions on spaces of polynomials pointwise, through point evaluations,
without a topology on the polynomials (`CliffordAnalysis/Spherical/SpinorMonogenicInequivalence.lean`).
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Separating functionals span the dual** of a finite-dimensional subspace. -/
theorem span_range_domRestrict_eq_top (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (ev : ι → E →ₗ[ℝ] ℝ) (hsep : ∀ w ∈ W, (∀ i, ev i w = 0) → w = 0) :
    Submodule.span ℝ (Set.range fun i => (ev i).domRestrict W) = ⊤ :=
  Submodule.span_eq_top_of_ne_zero fun w hw => by
    by_contra! h
    exact hw (Subtype.ext (hsep w w.2 fun i => h _ ⟨i, rfl⟩))

/-- **A curve in a finite-dimensional subspace, differentiable through separating functionals,
is differentiable**: there is `w ∈ W` with `(φ ∘ γ)'(t₀) = φ w` for every linear `φ`. -/
theorem exists_hasDerivAt_of_finiteDimensional (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (ev : ι → E →ₗ[ℝ] ℝ) (hsep : ∀ w ∈ W, (∀ i, ev i w = 0) → w = 0) {γ : ℝ → E}
    (hγ : ∀ t, γ t ∈ W) {D : ι → ℝ} {t₀ : ℝ}
    (hd : ∀ i, HasDerivAt (fun t => ev i (γ t)) (D i) t₀) :
    ∃ w ∈ W, ∀ φ : E →ₗ[ℝ] ℝ, HasDerivAt (fun t => φ (γ t)) (φ w) t₀ := by
  classical
  set b := Module.finBasis ℝ W
  have hspan := span_range_domRestrict_eq_top W ev hsep
  have hc : ∀ r, ∃ c : ι →₀ ℝ, (c.sum fun i a => a • (ev i).domRestrict W) = b.coord r :=
    fun r => Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan ▸ Submodule.mem_top)
  choose c hc using hc
  -- the coordinates of `w ∈ W` through the `ev i`
  have hcoord : ∀ (r : Fin (Module.finrank ℝ W)) (w : W),
      b.repr w r = (c r).sum fun i a => a * ev i w := fun r w => by
    rw [← b.coord_apply, ← hc r, Finsupp.sum, LinearMap.sum_apply, Finsupp.sum]
    rfl
  have hexp : ∀ (φ : E →ₗ[ℝ] ℝ) (w : W),
      φ w = ∑ r, ((c r).sum fun i a => a * ev i w) * φ (b r) := fun φ w => by
    conv_lhs => rw [← b.sum_repr w]
    rw [Submodule.coe_sum, map_sum]
    exact Finset.sum_congr rfl fun r _ => by
      rw [Submodule.coe_smul, map_smul, smul_eq_mul, hcoord]
  refine ⟨∑ r, ((c r).sum fun i a => a * D i) • (b r : E),
    Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (b r).2, fun φ => ?_⟩
  have key : (fun t => φ (γ t)) =
      fun t => ∑ r, ((c r).sum fun i a => a * ev i (γ t)) * φ (b r) :=
    funext fun t => hexp φ ⟨γ t, hγ t⟩
  rw [key, map_sum]
  simp only [map_smul, smul_eq_mul]
  refine HasDerivAt.fun_sum fun r _ => HasDerivAt.mul_const ?_ _
  simp only [Finsupp.sum]
  exact HasDerivAt.fun_sum fun i _ => (hd i).const_mul _

end ClassicalAnalysis
