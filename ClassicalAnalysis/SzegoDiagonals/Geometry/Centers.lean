/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Coefficient.CapCoefficient
public import ClassicalAnalysis.Sphere.Polar

@[expose] public section

/-!
# The manuscript centers on the actual Euclidean unit sphere

The repository uses both a coordinate space with its supremum norm and a
Euclidean inner-product space. This file transports the explicit coordinates
to the latter before making sphere or cap assertions. All metric distances
below are Euclidean distances.
-/

noncomputable section

open scoped BigOperators

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingCenters

open CapCoefficient

/-- The `i`-th center as a point of the Euclidean space `ℝ^(4+d)`. -/
def ambient (d : ℕ) (i : Fin 4) : EuclideanSpace ℝ (Fin (4 + d)) :=
  (euclideanSpaceEquiv (4 + d)).symm (extendedCenters d i)

@[simp]
theorem coordinates_ambient (d : ℕ) (i : Fin 4) :
    euclideanSpaceEquiv (4 + d) (ambient d i) = extendedCenters d i := by
  simp [ambient]

theorem ambient_norm_sq (d : ℕ) (i : Fin 4) : ‖ambient d i‖ ^ 2 = 1 := by
  rw [ambient, norm_sq_euclideanSpaceEquiv_symm]
  exact extendedCenters_unit d i

theorem ambient_norm (d : ℕ) (i : Fin 4) : ‖ambient d i‖ = 1 := by
  have h := ambient_norm_sq d i
  nlinarith [norm_nonneg (ambient d i)]

/-- The `i`-th center as a point of the unit sphere of `ℝ^(4+d)`. -/
def sphere (d : ℕ) (i : Fin 4) : unitSphere (4 + d) :=
  ⟨ambient d i, mem_unitSphere_iff.mpr (ambient_norm d i)⟩

theorem ambient_dist_sq (d : ℕ) (i j : Fin 4) :
    dist (ambient d i) (ambient d j) ^ 2 = CenterGeometry.squaredDistance i j := by
  rw [dist_eq_norm, ambient, ambient, ← map_sub, norm_sq_euclideanSpaceEquiv_symm]
  exact extendedCenters_distance d i j

theorem ambient_separation (d : ℕ) {i j : Fin 4} (hij : i ≠ j) :
    1 ≤ dist (ambient d i) (ambient d j) := by
  have hdist := ambient_dist_sq d i j
  have hsq : 1 ≤ CenterGeometry.squaredDistance i j := by
    rw [CenterGeometry.squaredDistance_eq]
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | norm_num [FiniteCoefficient.sqDistance]
  nlinarith [dist_nonneg (x := ambient d i) (y := ambient d j)]

theorem sphere_separation (d : ℕ) {i j : Fin 4} (hij : i ≠ j) :
    1 ≤ dist (sphere d i) (sphere d j) := ambient_separation d hij

theorem sphere_injective (d : ℕ) : Function.Injective (sphere d) := by
  intro i j h
  apply extendedCenters_injective d
  have hv := congrArg (fun x : unitSphere (4 + d) =>
    euclideanSpaceEquiv (4 + d) x.1) h
  simpa only [sphere, coordinates_ambient] using hv

/-- Reading the coordinates of four actual sphere points. -/
def configuration {m : ℕ} (u : Fin 4 → unitSphere m) : Configuration m :=
  fun i => euclideanSpaceEquiv m (u i).1

/-- Coordinate reading preserves separation of actual sphere points. -/
theorem configuration_injective_of_injective {m : ℕ} {u : Fin 4 → unitSphere m}
    (hu : Function.Injective u) : Function.Injective (configuration u) := by
  intro i j hij
  apply hu
  apply Subtype.ext
  exact (euclideanSpaceEquiv m).injective hij

theorem continuous_configuration (m : ℕ) :
    Continuous (configuration (m := m)) := by
  apply continuous_pi
  intro i
  exact (euclideanSpaceEquiv m).continuous.comp
    (continuous_subtype_val.comp (continuous_apply i))

@[simp]
theorem configuration_sphere (d : ℕ) :
    configuration (sphere d) = extendedCenters d := by
  funext i
  exact coordinates_ambient d i

theorem continuousAt_integrand_on_sphere (d : ℕ) (hm : 4 ≤ 4 + d) (σ : ℝ) :
    ContinuousAt (fun u : Fin 4 → unitSphere (4 + d) =>
      integrand hm σ (configuration u)) (sphere d) := by
  have h := continuousAt_integrand hm σ (extendedCenters_injective d)
  rw [← configuration_sphere d] at h
  exact h.comp (continuous_configuration _).continuousAt

theorem integrand_sphere (d : ℕ) (hm : 4 ≤ 4 + d) (σ : ℝ) :
    integrand hm σ (configuration (sphere d)) =
      GeneralDimension.normalizedCenterCoefficient (4 + d) σ := by
  rw [configuration_sphere, extendedCenters_integrand]

/-- The same fixed centers in ambient-dimension notation. -/
def sphereInDimension (m : ℕ) (hm : 4 ≤ m) : Fin 4 → unitSphere m := by
  have h : 4 + (m - 4) = m := by omega
  exact h ▸ sphere (m - 4)

@[simp]
theorem sphereInDimension_four_add (d : ℕ) (hm : 4 ≤ 4 + d) :
    sphereInDimension (4 + d) hm = sphere d := by
  unfold sphereInDimension
  apply eq_of_heq
  have hn : 4 + d - 4 = d := by omega
  have hc : HEq (sphere (4 + d - 4)) (sphere d) := by rw [hn]
  exact (eqRec_heq (φ := fun m => Fin 4 → unitSphere m) _
    (sphere (4 + d - 4))).trans hc

theorem sphereInDimension_separation (m : ℕ) (hm : 4 ≤ m)
    {i j : Fin 4} (hij : i ≠ j) :
    1 ≤ dist (sphereInDimension m hm i) (sphereInDimension m hm j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa only [sphereInDimension_four_add] using sphere_separation d hij

theorem sphereInDimension_injective (m : ℕ) (hm : 4 ≤ m) :
    Function.Injective (sphereInDimension m hm) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa only [sphereInDimension_four_add] using sphere_injective d

end ClassicalAnalysis.SzegoDiagonals.ExistingCenters
