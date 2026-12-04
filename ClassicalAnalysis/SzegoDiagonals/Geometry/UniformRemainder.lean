/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.KerzmanStein.RadialCancellation
public import ClassicalAnalysis.SzegoDiagonals.KerzmanStein.KernelCancellation

@[expose] public section

/-!
# Uniform quadratic remainders for the actual radial profiles

The actual profile vector fields are smooth with compact support. Their first
spatial derivatives therefore have global Lipschitz constants. This gives a
quadratic bound for the actual radial Taylor remainder, with constants uniform
in both spatial endpoints. The dependence on the four shape parameters is
exactly linear, so the first parameter jets satisfy the same quadratic bound
and every parameter jet of order at least two vanishes.
-/

noncomputable section

open Set
open scoped Topology ContDiff NNReal

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingUniformRemainder

open ExistingRadialFamily ExistingRadialJacobian
open ExistingRadialCancellation ExistingKernelCancellation
open ReproducingDifferentiation

variable {m : ℕ}

/-- Every actual profile vector field has a globally Lipschitz first derivative.
The constant is supplied by the existing smooth compactly supported profile,
not assumed as an extra estimate. -/
theorem exists_vectorField_fderiv_lipschitz (P : RadialProfiles m) (i : Fin 4) :
    ∃ H : ℝ≥0, LipschitzWith H (fderiv ℝ (P.vectorField i)) := by
  exact ContDiff.lipschitzWith_of_hasCompactSupport
    ((P.compact_vectorField i).fderiv (𝕜 := ℝ))
    ((P.smooth_vectorField i).fderiv_right (m := ∞) (by simp)) (by simp)

/-- A Lipschitz constant for the derivative of the `i`-th profile vector field. -/
def derivativeLip (P : RadialProfiles m) (i : Fin 4) : ℝ≥0 :=
  (exists_vectorField_fderiv_lipschitz P i).choose

theorem vectorField_fderiv_lipschitz (P : RadialProfiles m) (i : Fin 4) :
    LipschitzWith (derivativeLip P i) (fderiv ℝ (P.vectorField i)) :=
  (exists_vectorField_fderiv_lipschitz P i).choose_spec

/-- The spatial Taylor remainder of one of the four actual profile fields. -/
def profileTaylorRemainder (P : RadialProfiles m) (i : Fin 4)
    (u v : Ambient m) : Ambient m :=
  P.vectorField i u - P.vectorField i v - fderiv ℝ (P.vectorField i) v (u - v)

theorem norm_profileTaylorRemainder_le (P : RadialProfiles m) (i : Fin 4)
    (u v : Ambient m) :
    ‖profileTaylorRemainder P i u v‖ ≤ (derivativeLip P i : ℝ) * ‖u - v‖ ^ 2 := by
  apply norm_firstOrder_remainder_le (NNReal.coe_nonneg _)
    (convex_univ : Convex ℝ (univ : Set (Ambient m))) (mem_univ u) (mem_univ v)
  · intro x _
    exact (((P.smooth_vectorField i).differentiable (by simp)) x).hasFDerivAt.hasFDerivWithinAt
  · intro x _ y _
    exact (vectorField_fderiv_lipschitz P i).norm_sub_le x y

/-- The identity part cancels exactly from the Taylor remainder. -/
theorem radialPosition_eq_add_field (P : RadialProfiles m) (t : Parameters)
    (x : Ambient m) : radialPosition P t x = x + P.field t x := by
  rw [radialPosition, P.field_eq_radialIncrement, add_smul, one_smul]

/-- The actual radial remainder is linear in the four shape parameters. -/
theorem radialTaylorRemainder_eq_sum (P : RadialProfiles m) (t : Parameters)
    (u v : Ambient m) :
    radialTaylorRemainder P t u v =
      ∑ i : Fin 4, t i • profileTaylorRemainder P i u v := by
  simp only [radialTaylorRemainder, radialPosition_eq_add_field, radialDerivative,
    RadialProfiles.field, profileTaylorRemainder, smul_sub, Finset.sum_sub_distrib,
    add_apply, ContinuousLinearMap.id_apply, sum_apply, smul_apply]
  abel

/-- A spatially uniform bound for every parameter, with the dependence on
the parameter size made explicit. -/
theorem norm_radialTaylorRemainder_le (P : RadialProfiles m) (t : Parameters)
    (u v : Ambient m) :
    ‖radialTaylorRemainder P t u v‖ ≤
      (∑ i : Fin 4, |t i| * (derivativeLip P i : ℝ)) * ‖u - v‖ ^ 2 := by
  rw [radialTaylorRemainder_eq_sum]
  calc
    ‖∑ i : Fin 4, t i • profileTaylorRemainder P i u v‖ ≤
        ∑ i : Fin 4, ‖t i • profileTaylorRemainder P i u v‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, |t i| * ((derivativeLip P i : ℝ) * ‖u - v‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_profileTaylorRemainder_le P i u v) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring

/-- The actual parameter derivative is a concrete continuous linear map. -/
def remainderLinear (P : RadialProfiles m) (u v : Ambient m) : Parameters →L[ℝ] Ambient m :=
  RadialGramDensity.slopeLinear (fun i => profileTaylorRemainder P i u v)

theorem remainderLinear_apply (P : RadialProfiles m) (u v : Ambient m) (t : Parameters) :
    remainderLinear P u v t = radialTaylorRemainder P t u v := by
  rw [radialTaylorRemainder_eq_sum]
  simp [remainderLinear, RadialGramDensity.slopeLinear]

theorem hasFDerivAt_radialTaylorRemainder (P : RadialProfiles m) (u v : Ambient m)
    (t : Parameters) :
    HasFDerivAt (fun s => radialTaylorRemainder P s u v) (remainderLinear P u v) t := by
  have he : (fun s => radialTaylorRemainder P s u v) = remainderLinear P u v :=
    funext fun s => (remainderLinear_apply P u v s).symm
  rw [he]
  exact (remainderLinear P u v).hasFDerivAt

theorem remainderLinear_coordinate (P : RadialProfiles m) (u v : Ambient m) (i : Fin 4) :
    remainderLinear P u v (coordinateDirection i) = profileTaylorRemainder P i u v := by
  simp [remainderLinear, RadialGramDensity.slopeLinear, coordinateDirection]

theorem direction_radialTaylorRemainder (P : RadialProfiles m) (u v : Ambient m)
    (i : Fin 4) (t : Parameters) :
    direction (coordinateDirection i) (fun s => radialTaylorRemainder P s u v) t =
      profileTaylorRemainder P i u v := by
  rw [direction, (hasFDerivAt_radialTaylorRemainder P u v t).fderiv,
    remainderLinear_coordinate]

/-- First actual parameter jets obey a uniform quadratic spatial bound. -/
theorem norm_direction_radialTaylorRemainder_le (P : RadialProfiles m)
    (u v : Ambient m) (i : Fin 4) (t : Parameters) :
    ‖direction (coordinateDirection i) (fun s => radialTaylorRemainder P s u v) t‖ ≤
      (derivativeLip P i : ℝ) * ‖u - v‖ ^ 2 := by
  rw [direction_radialTaylorRemainder]
  exact norm_profileTaylorRemainder_le P i u v

/-- No higher parameter remainder terms have to be estimated: they vanish
identically, as actual iterated Fréchet directional derivatives. -/
theorem iterDirection_radialTaylorRemainder_eq_zero (P : RadialProfiles m)
    (u v : Ambient m) (w : List (Fin 4)) (hw : 2 ≤ w.length) :
    iterDirection coordinateDirection w (fun s => radialTaylorRemainder P s u v) = 0 := by
  induction w with
  | nil => simp at hw
  | cons i w ih =>
      cases w with
      | nil => simp at hw
      | cons j w =>
          cases w with
          | nil =>
              change direction (coordinateDirection i)
                (direction (coordinateDirection j) (fun s => radialTaylorRemainder P s u v)) = 0
              have he : direction (coordinateDirection j)
                  (fun s => radialTaylorRemainder P s u v) =
                  fun _ => profileTaylorRemainder P j u v :=
                funext fun t => direction_radialTaylorRemainder P u v j t
              rw [he]
              funext t
              simp [direction]
          | cons l w =>
              change direction (coordinateDirection i)
                (iterDirection coordinateDirection (j :: l :: w)
                  (fun s => radialTaylorRemainder P s u v)) = 0
              rw [ih (by simp)]
              funext t
              simp [direction]

/-- A single coefficient controls all profile directions. -/
def remainderBound (P : RadialProfiles m) : ℝ :=
  ∑ i : Fin 4, (derivativeLip P i : ℝ)

theorem remainderBound_nonneg (P : RadialProfiles m) : 0 ≤ remainderBound P := by
  exact Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _

theorem derivativeLip_le_remainderBound (P : RadialProfiles m) (i : Fin 4) :
    (derivativeLip P i : ℝ) ≤ remainderBound P := by
  exact Finset.single_le_sum (fun j _ => NNReal.coe_nonneg _) (Finset.mem_univ i)

/-- The zeroth remainder bound is uniform on every bounded parameter set,
and on all ambient spatial pairs, not just pairs on the sphere. -/
theorem norm_radialTaylorRemainder_le_of_norm_le (P : RadialProfiles m)
    (t : Parameters) (u v : Ambient m) {T : ℝ} (ht : ‖t‖ ≤ T) :
    ‖radialTaylorRemainder P t u v‖ ≤ (T * remainderBound P) * ‖u - v‖ ^ 2 := by
  apply (norm_radialTaylorRemainder_le P t u v).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [remainderBound, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (NNReal.coe_nonneg _)
  exact (show |t i| ≤ ‖t‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm t i).trans ht

/-- One constant controls every actual parameter jet on each bounded parameter
set. The higher orders contribute zero by exact linearity. -/
theorem norm_iterDirection_radialTaylorRemainder_le (P : RadialProfiles m)
    (w : List (Fin 4)) (t : Parameters) (u v : Ambient m) {T : ℝ} (ht : ‖t‖ ≤ T) :
    ‖iterDirection coordinateDirection w (fun s => radialTaylorRemainder P s u v) t‖ ≤
      (max T 1 * remainderBound P) * ‖u - v‖ ^ 2 := by
  have hmax : 0 ≤ max T 1 := le_trans (by norm_num) (le_max_right T 1)
  cases w with
  | nil =>
      exact (norm_radialTaylorRemainder_le_of_norm_le P t u v ht).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left T 1) (remainderBound_nonneg P))
          (sq_nonneg _))
  | cons i w =>
      cases w with
      | nil =>
          change ‖direction (coordinateDirection i)
            (fun s => radialTaylorRemainder P s u v) t‖ ≤ _
          apply (norm_direction_radialTaylorRemainder_le P u v i t).trans
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact (derivativeLip_le_remainderBound P i).trans
            (by simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (le_max_right T 1) (remainderBound_nonneg P))
      | cons j w =>
          rw [iterDirection_radialTaylorRemainder_eq_zero P u v (i :: j :: w) (by simp)]
          simp only [Pi.zero_apply, norm_zero]
          exact mul_nonneg (mul_nonneg hmax (remainderBound_nonneg P)) (sq_nonneg _)

end ClassicalAnalysis.SzegoDiagonals.ExistingUniformRemainder
