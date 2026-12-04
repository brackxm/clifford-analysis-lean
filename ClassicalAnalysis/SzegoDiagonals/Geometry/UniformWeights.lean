/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.KerzmanStein.KernelSmoothness
public import ClassicalAnalysis.SzegoDiagonals.Cauchy.CauchyRegularity

@[expose] public section

/-!
# Uniform parameter derivatives of the actual radial surface weights

Every finite parameter derivative of the square-root surface Jacobian is
uniformly bounded over the sphere on one common compact parameter ball near
each admissible parameter. The radius is chosen before the derivative word;
only the bounds depend on that word. The proof uses the actual finite-data
formula and compactness of the actual surface-data image.
-/

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff
open ClassicalAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingUniformWeights

open ExistingRadialFamily ExistingLocalizedFamilies ExistingSmoothSurfaceVariation
open ExistingCauchyColumn ExistingCauchyRegularity ExistingKernelSmoothness
open ExistingRadialSurfaceMeasure ReproducingDifferentiation

/-- The direction of the `i`-th amplitude in the space of amplitudes and surface data. -/
def surfaceParameterDirection (m : ℕ) (i : Fin 4) : Parameters × SurfaceData m :=
  (coordinateDirection i, 0)

/-- The iterated amplitude derivative along the word `w` of the square root of the surface Jacobian.
-/
def sqrtJacobianJet (n : ℕ) (w : List (Fin 4)) :=
  iterDirection (surfaceParameterDirection (n + 1)) w (sqrtJacobian n)

theorem smooth_sqrtJacobianJet (n : ℕ) (w : List (Fin 4)) :
    ContDiffOn ℝ ∞ (sqrtJacobianJet n w) (cauchyRegion (n + 1)) :=
  contDiffOn_iterDirection (cauchyRegion_isOpen (n + 1)) (smooth_sqrtJacobian n)
    (surfaceParameterDirection (n + 1)) w

end ClassicalAnalysis.SzegoDiagonals.ExistingUniformWeights

namespace ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingRadialWeight ExistingRadialPairing
open ExistingRadialJacobian ExistingRadialNormal ExistingSmoothSurfaceVariation
open ExistingCauchyColumn ExistingKernelSmoothness
open ExistingUniformWeights ReproducingDifferentiation

theorem sqrtJacobianJet_surfaceData (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (w : List (Fin 4)) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm P) (θ : unitSphere (n + 1)) :
    sqrtJacobianJet n w (t, surfaceData (n + 1) hm P θ) =
      iterDirection coordinateDirection w
        (fun s => sqrtJacobian n (s, surfaceData (n + 1) hm P θ)) t := by
  have h := iterDirection_prodMk (cauchyRegion_isOpen (n + 1))
    (smooth_sqrtJacobian n) (admissibleParameters_isOpen (n + 1) hm P)
    (surfaceData (n + 1) hm P θ)
    (fun s hs => surfaceData_mem_cauchyRegion (n + 1) hm P s hs θ)
    coordinateDirection w ht
  unfold sqrtJacobianJet
  have hd : surfaceParameterDirection (n + 1) =
      (fun i => (coordinateDirection i, (0 : SurfaceData (n + 1)))) := rfl
  rw [hd]
  exact h.symm

theorem smoothOn_sqrtJacobian_surfaceData (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (θ : unitSphere (n + 1)) :
    ContDiffOn ℝ ∞ (fun t => sqrtJacobian n (t, surfaceData (n + 1) hm P θ))
      (admissibleParameters (n + 1) hm P) := by
  exact (smooth_sqrtJacobian n).comp
    ((contDiff_id.prodMk contDiff_const).contDiffOn
      (s := admissibleParameters (n + 1) hm P))
    (fun t ht => surfaceData_mem_cauchyRegion (n + 1) hm P t ht θ)

theorem exists_admissible_closedBall (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t₀ : Parameters) (ht₀ : t₀ ∈ admissibleParameters m hm P) :
    ∃ ε : ℝ, 0 < ε ∧ closedBall t₀ ε ⊆ admissibleParameters m hm P := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (admissibleParameters_isOpen m hm P) t₀ ht₀
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro t ht
  apply hball
  have hdist : dist t t₀ ≤ r / 2 := ht
  change dist t t₀ < r
  linarith

/-- One compact parameter ball controls every finite parameter derivative
of the actual square-root Jacobian, uniformly over the whole sphere. -/
theorem local_uniform_sqrtJacobian_jets (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t₀ : Parameters) (ht₀ : t₀ ∈ admissibleParameters (n + 1) hm P) :
    ∃ ε : ℝ, 0 < ε ∧ closedBall t₀ ε ⊆ admissibleParameters (n + 1) hm P ∧
      ∀ w : List (Fin 4), ∃ C : ℝ, 0 ≤ C ∧
        ∀ t ∈ closedBall t₀ ε, ∀ θ : unitSphere (n + 1),
          ‖iterDirection coordinateDirection w
            (fun s => sqrtJacobian n (s, surfaceData (n + 1) hm P θ)) t‖ ≤ C := by
  obtain ⟨ε, hε, hsub⟩ := exists_admissible_closedBall (n + 1) hm P t₀ ht₀
  let K : Set (Parameters × SurfaceData (n + 1)) :=
    closedBall t₀ ε ×ˢ range (surfaceData (n + 1) hm P)
  have hK : IsCompact K := (isCompact_closedBall t₀ ε).prod
    (isCompact_range (continuous_surfaceData (n + 1) hm P))
  have hKU : K ⊆ cauchyRegion (n + 1) := by
    rintro ⟨t, d⟩ ⟨ht, ⟨θ, rfl⟩⟩
    exact surfaceData_mem_cauchyRegion (n + 1) hm P t (hsub ht) θ
  refine ⟨ε, hε, hsub, ?_⟩
  intro w
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((smooth_sqrtJacobianJet n w).continuousOn.mono hKU)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht θ
  rw [← sqrtJacobianJet_surfaceData n hm P w t (hsub ht) θ]
  exact (hC _ ⟨ht, mem_range_self θ⟩).trans (le_max_left _ _)

theorem smoothOn_radialSqrtJacobian (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (θ : unitSphere (n + 1)) :
    ContDiffOn ℝ ∞ (fun t => Real.sqrt (jacobianWeight (n + 1) hm P t θ))
      (admissibleParameters (n + 1) hm P) :=
  smoothOn_sqrtJacobian_surfaceData n hm P θ

/-- The same estimate stated directly for the weight in the actual
boundary-to-sphere isometry. -/
theorem local_uniform_radialSqrtJacobian_jets (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t₀ : Parameters) (ht₀ : t₀ ∈ admissibleParameters (n + 1) hm P) :
    ∃ ε : ℝ, 0 < ε ∧ closedBall t₀ ε ⊆ admissibleParameters (n + 1) hm P ∧
      ∀ w : List (Fin 4), ∃ C : ℝ, 0 ≤ C ∧
        ∀ t ∈ closedBall t₀ ε, ∀ θ : unitSphere (n + 1),
          ‖iterDirection coordinateDirection w
            (fun s => Real.sqrt (jacobianWeight (n + 1) hm P s θ)) t‖ ≤ C :=
  local_uniform_sqrtJacobian_jets n hm P t₀ ht₀

end ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace ClassicalAnalysis.SzegoDiagonals.ExistingUniformWeights

open ExistingRadialFamily ExistingLocalizedFamilies ExistingSmoothSurfaceVariation
open ExistingCauchyColumn ExistingCauchyRegularity ExistingKernelSmoothness
open ExistingRadialSurfaceMeasure ReproducingDifferentiation

/-- The finite-data jets are the actual parameter derivatives after
freezing an arbitrary point of the sphere. -/
theorem sqrtJacobianJet_surfaceData (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm k) (θ : unitSphere (n + 1)) :
    sqrtJacobianJet n w (t, surfaceData (n + 1) hm k θ) =
      iterDirection coordinateDirection w
        (fun s => sqrtJacobian n (s, surfaceData (n + 1) hm k θ)) t :=
  ExistingGeneralRadial.sqrtJacobianJet_surfaceData n hm (profiles (n+1) hm k) w t ht θ

theorem smoothOn_sqrtJacobian_surfaceData (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (θ : unitSphere (n + 1)) :
    ContDiffOn ℝ ∞ (fun t => sqrtJacobian n (t, surfaceData (n + 1) hm k θ))
      (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.smoothOn_sqrtJacobian_surfaceData n hm (profiles (n+1) hm k) θ

theorem exists_admissible_closedBall (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (t₀ : Parameters) (ht₀ : t₀ ∈ admissibleParameters m hm k) :
    ∃ ε : ℝ, 0 < ε ∧ closedBall t₀ ε ⊆ admissibleParameters m hm k :=
  ExistingGeneralRadial.exists_admissible_closedBall m hm (profiles m hm k) t₀ ht₀

/-- One compact parameter ball controls every finite parameter derivative
of the actual square-root Jacobian, uniformly over the whole sphere. -/
theorem local_uniform_sqrtJacobian_jets (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t₀ : Parameters) (ht₀ : t₀ ∈ admissibleParameters (n + 1) hm k) :
    ∃ ε : ℝ, 0 < ε ∧ closedBall t₀ ε ⊆ admissibleParameters (n + 1) hm k ∧
      ∀ w : List (Fin 4), ∃ C : ℝ, 0 ≤ C ∧
        ∀ t ∈ closedBall t₀ ε, ∀ θ : unitSphere (n + 1),
          ‖iterDirection coordinateDirection w
            (fun s => sqrtJacobian n (s, surfaceData (n + 1) hm k θ)) t‖ ≤ C :=
  ExistingGeneralRadial.local_uniform_sqrtJacobian_jets n hm (profiles (n+1) hm k) t₀ ht₀

theorem smoothOn_radialSqrtJacobian (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (θ : unitSphere (n + 1)) :
    ContDiffOn ℝ ∞ (fun t => Real.sqrt (jacobianWeight (n + 1) hm k t θ))
      (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.smoothOn_radialSqrtJacobian n hm (profiles (n+1) hm k) θ

/-- The same estimate stated directly for the weight in the actual
boundary-to-sphere isometry. -/
theorem local_uniform_radialSqrtJacobian_jets (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t₀ : Parameters) (ht₀ : t₀ ∈ admissibleParameters (n + 1) hm k) :
    ∃ ε : ℝ, 0 < ε ∧ closedBall t₀ ε ⊆ admissibleParameters (n + 1) hm k ∧
      ∀ w : List (Fin 4), ∃ C : ℝ, 0 ≤ C ∧
        ∀ t ∈ closedBall t₀ ε, ∀ θ : unitSphere (n + 1),
          ‖iterDirection coordinateDirection w
            (fun s => Real.sqrt (jacobianWeight (n + 1) hm k s θ)) t‖ ≤ C :=
  ExistingGeneralRadial.local_uniform_radialSqrtJacobian_jets n hm (profiles (n+1) hm k) t₀ ht₀

end ClassicalAnalysis.SzegoDiagonals.ExistingUniformWeights
