/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.LocalizedFamilies

@[expose] public section

/-!
# Symmetry of the genuine localized radial domains

An ambient linear isometry fixing every active cap centre preserves the
actual normalized bump sum. The global radial diffeomorphism commutes
with the isometry, as does its inverse. Consequently the defining function
itself, not just the radial boundary as a set, is invariant.

These geometric results are independent of any covariance assumption
about the Szego kernel.
-/

noncomputable section

open Set
open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingPaperGeometry

open ExistingRadialFamily ExistingLocalizedFamilies ExistingCenters

theorem capProfile_isometry_fix {m : ℕ} (e : Ambient m ≃ₗᵢ[ℝ] Ambient m)
    (v : unitSphere m) (hfix : e (v : Ambient m) = v) (r : ℝ) (x : Ambient m) :
    capProfile v r (e x) = capProfile v r x := by
  have hn : ‖e x - (v : Ambient m)‖ = ‖x - (v : Ambient m)‖ := calc
    ‖e x - (v : Ambient m)‖ = ‖e (x - (v : Ambient m))‖ := by rw [map_sub,hfix]
    _ = ‖x - (v : Ambient m)‖ := e.norm_map _
  unfold capProfile radialBump
  rw [hn]

/-- Vanishing amplitudes contribute nothing, even when their centres move. -/
theorem radialIncrement_isometry_fix_active {m : ℕ} (v : Fin 4 → unitSphere m)
    (k : ℕ) (t : Parameters) (e : Ambient m ≃ₗᵢ[ℝ] Ambient m)
    (hfix : ∀ i, t i ≠ 0 → e (v i : Ambient m) = v i) (x : Ambient m) :
    (profilesAt v k).radialIncrement t (e x) =
      (profilesAt v k).radialIncrement t x := by
  apply (profilesAt v k).radialIncrement_isometry_of_bump t e
  intro i hi y
  exact capProfile_isometry_fix e (v i) (hfix i hi) (capWidth k) y

/-- The actual diffeomorphism commutes with each isometry fixing the
active centres. -/
theorem radialDiffeo_isometry_comm {m : ℕ} (v : Fin 4 → unitSphere m)
    (k : ℕ) (t : Parameters) (e : Ambient m ≃ₗᵢ[ℝ] Ambient m)
    (hfix : ∀ i, t i ≠ 0 → e (v i : Ambient m) = v i)
    (ht : ((profilesAt v k).lipSum t : ℝ) < 1) (x : Ambient m) :
    ((profilesAt v k).diffeo t ht).toHomeomorph (e x) =
      e (((profilesAt v k).diffeo t ht).toHomeomorph x) := by
  exact (profilesAt v k).diffeo_isometry_comm t e
    (radialIncrement_isometry_fix_active v k t e hfix) ht x

theorem radialDiffeo_symm_isometry_comm {m : ℕ} (v : Fin 4 → unitSphere m)
    (k : ℕ) (t : Parameters) (e : Ambient m ≃ₗᵢ[ℝ] Ambient m)
    (hfix : ∀ i, t i ≠ 0 → e (v i : Ambient m) = v i)
    (ht : ((profilesAt v k).lipSum t : ℝ) < 1) (x : Ambient m) :
    ((profilesAt v k).diffeo t ht).toHomeomorph.symm (e x) =
      e (((profilesAt v k).diffeo t ht).toHomeomorph.symm x) := by
  exact (profilesAt v k).diffeo_symm_isometry_comm t e
    (radialIncrement_isometry_fix_active v k t e hfix) ht x

/-- Invariance of the defining function used by the actual domain library.
The total-definition fallback outside the admissible region is the ball
and has the same invariance. -/
theorem radialDomain_rho_isometry_fix_active {m : ℕ} (v : Fin 4 → unitSphere m)
    (k : ℕ) (t : Parameters) (e : Ambient m ≃ₗᵢ[ℝ] Ambient m)
    (hfix : ∀ i, t i ≠ 0 → e (v i : Ambient m) = v i) (x : Ambient m) :
    (radialDomain v k t).ρ (e x) = (radialDomain v k t).ρ x := by
  unfold radialDomain
  apply (profilesAt v k).domain_rho_isometry (unitBallDomain m) t e
    (radialIncrement_isometry_fix_active v k t e hfix)
  intro y
  change ‖e y‖ ^ 2 - 1 = ‖y‖ ^ 2 - 1
  rw [e.norm_map]

theorem radialDomain_inner_isometry_fix_active {m : ℕ} (v : Fin 4 → unitSphere m)
    (k : ℕ) (t : Parameters) (e : Ambient m ≃ₗᵢ[ℝ] Ambient m)
    (hfix : ∀ i, t i ≠ 0 → e (v i : Ambient m) = v i) (x : Ambient m) :
    e x ∈ (radialDomain v k t).inner ↔ x ∈ (radialDomain v k t).inner := by
  change (radialDomain v k t).ρ (e x) < 0 ↔ (radialDomain v k t).ρ x < 0
  rw [radialDomain_rho_isometry_fix_active v k t e hfix]

theorem radialDomain_boundary_isometry_fix_active {m : ℕ} (v : Fin 4 → unitSphere m)
    (k : ℕ) (t : Parameters) (e : Ambient m ≃ₗᵢ[ℝ] Ambient m)
    (hfix : ∀ i, t i ≠ 0 → e (v i : Ambient m) = v i) (x : Ambient m) :
    e x ∈ (radialDomain v k t).boundary ↔ x ∈ (radialDomain v k t).boundary := by
  change (radialDomain v k t).ρ (e x) = 0 ↔ (radialDomain v k t).ρ x = 0
  rw [radialDomain_rho_isometry_fix_active v k t e hfix]

/-- Reflection in the span of the active centres. For exactly three
independent active centres its restriction to the manuscript four-plane
has the required reflection sign; identifying that Clifford action is a
separate step. -/
def activeCenterSpan {m : ℕ} (v : Fin 4 → unitSphere m) (t : Parameters) :
    Submodule ℝ (Ambient m) :=
  Submodule.span ℝ {x | ∃ i : Fin 4, t i ≠ 0 ∧ x = (v i : Ambient m)}

/-- The orthogonal reflection in the span of the active cap centres, those with `tᵢ ≠ 0`. -/
def activeCenterReflection {m : ℕ} (v : Fin 4 → unitSphere m) (t : Parameters) :
    Ambient m ≃ₗᵢ[ℝ] Ambient m :=
  (activeCenterSpan v t).reflection

theorem activeCenterReflection_fixes {m : ℕ} (v : Fin 4 → unitSphere m)
    (t : Parameters) (i : Fin 4) (hi : t i ≠ 0) :
    activeCenterReflection v t (v i : Ambient m) = v i := by
  unfold activeCenterReflection
  apply Submodule.reflection_mem_subspace_eq_self
  exact Submodule.subset_span ⟨i,hi,rfl⟩

/-- The concrete manuscript family has an actual orthogonal symmetry
fixing all active centres, without a kernel covariance hypothesis. -/
theorem concrete_activeReflection_rho (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t : Parameters) (x : Ambient m) :
    (radialDomain (sphereInDimension m hm) k t).ρ
        (activeCenterReflection (sphereInDimension m hm) t x) =
      (radialDomain (sphereInDimension m hm) k t).ρ x :=
  radialDomain_rho_isometry_fix_active _ _ _ _
    (fun i hi => activeCenterReflection_fixes _ _ i hi) x

end ClassicalAnalysis.SzegoDiagonals.ExistingPaperGeometry
