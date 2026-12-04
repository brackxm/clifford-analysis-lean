/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.KerzmanStein.KernelSmoothness
public import CliffordAnalysis.Hardy.SzegoDiagonals.Cauchy.CauchyRegularity

@[expose] public section

/-!
# Explicit measurable parameter jets of the actual radial kernel

Finite-data differentiation constructs every kernel jet.  Sampling the
result on the sphere is continuous off the diagonal; assigning zero on
the diagonal gives a measurable kernel.  On the admissible parameter
region these are the actual successive parameter derivatives of the
transported Kerzman--Stein kernel.  No uniform singular bound is assumed
or claimed here.
-/

noncomputable section

set_option maxRecDepth 2000

open Set Filter MeasureTheory
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingKernelJets

open ExistingRadialFamily ExistingLocalizedFamilies ExistingSmoothSurfaceVariation
open ExistingKernelSmoothness ExistingRadialSurfaceMeasure ReproducingDifferentiation
open ExistingCauchyRegularity ExistingTransportedKernel ExistingMovingKernel

/-- The direction of the `i`-th amplitude parameter in the finite kernel data. -/
def parameterDirection (m : ℕ) (i : Fin 4) : KernelData m :=
  (coordinateDirection i, 0)

/-- The finite-data Kerzman–Stein kernel differentiated along the parameter word `w`. -/
def finiteKernelJet (n : ℕ) (w : List (Fin 4)) :=
  iterDirection (parameterDirection (n + 1)) w (weightedKSKernelCLM n)

theorem smooth_finiteKernelJet (n : ℕ) (w : List (Fin 4)) :
    ContDiffOn ℝ ∞ (finiteKernelJet n w) (kernelRegion (n + 1)) :=
  contDiffOn_iterDirection (kernelRegion_isOpen (n + 1)) (smooth_weightedKSKernelCLM n)
    (parameterDirection (n + 1)) w

end CliffordAnalysis.SzegoDiagonals.ExistingKernelJets

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open Metric InnerProductSpace ExistingRadialFamily ExistingRadialWeight ExistingRadialPairing
open ExistingRadialJacobian ExistingRadialNormal ExistingSmoothSurfaceVariation
open ExistingCauchyColumn ExistingKernelSmoothness ExistingMovingKernel
open ExistingKernelJets ReproducingDifferentiation


/-- The `w`-th parameter jet of the transported Kerzman–Stein kernel of the radial profiles `P`
at the sphere points `θ`, `η`, set to zero on the diagonal. -/
def radialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (w : List (Fin 4))
    (t : Parameters) (θ η : unitSphere (n + 1)) :
    EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
  if θ = η then 0 else finiteKernelJet n w
    (t, (surfaceData (n + 1) hm P θ, surfaceData (n + 1) hm P η))

theorem radialKSJet_diag (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (w : List (Fin 4))
    (t : Parameters) (θ : unitSphere (n + 1)) :
    radialKSJet n hm P w t θ θ = 0 := by simp [radialKSJet]

theorem continuousOn_sampled_finiteKernelJet (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (w : List (Fin 4)) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    ContinuousOn (fun p : unitSphere (n + 1) × unitSphere (n + 1) =>
      finiteKernelJet n w
        (t, (surfaceData (n + 1) hm P p.1, surfaceData (n + 1) hm P p.2)))
      {p | p.1 ≠ p.2} := by
  apply (smooth_finiteKernelJet n w).continuousOn.comp
    (continuous_const.prodMk
      (((continuous_surfaceData (n + 1) hm P).comp continuous_fst).prodMk
        ((continuous_surfaceData (n + 1) hm P).comp continuous_snd))).continuousOn
  intro p hp
  exact surfaceData_mem_kernelRegion (n + 1) hm P t ht hp

/-- Product measurability comes from continuity off the closed diagonal. -/
theorem measurable_radialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (w : List (Fin 4)) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    Measurable (Function.uncurry (radialKSJet n hm P w t)) := by
  classical
  have hc := continuousOn_sampled_finiteKernelJet n hm P w t ht
  have hz : ContinuousOn (fun _ : unitSphere (n + 1) × unitSphere (n + 1) =>
      (0 : EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
        EuclideanSpace ℝ (Finset (Fin (n + 1))))) {p | p.1 = p.2} := continuousOn_const
  exact hz.measurable_piecewise hc (isClosed_eq continuous_fst continuous_snd).measurableSet

theorem aestronglyMeasurable_radialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (w : List (Fin 4)) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    AEStronglyMeasurable (Function.uncurry (radialKSJet n hm P w t))
      ((sphereMeasure (n + 1)).prod (sphereMeasure (n + 1))) :=
  (measurable_radialKSJet n hm P w t ht).aestronglyMeasurable

theorem radialKSKernel_diag (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (θ : unitSphere (n + 1)) :
    radialKSKernel n hm P t θ θ = 0 := by
  have hdiag (D : SmoothDomain (n + 1)) (x : Ambient (n + 1)) :
      kerzmanSteinKernelCLM D x x = 0 := by
    rw [kerzmanSteinKernelCLM]
    by_cases hx : x ∈ D.boundary
    · rw [indicator_of_mem (mk_mem_prod hx hx)]
      simp [kerzmanSteinKernel_eq]
    · rw [indicator_of_notMem (by simpa using hx)]
  rw [radialKSKernel, hdiag]
  exact smul_zero (M := ℝ) (A := EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
    EuclideanSpace ℝ (Finset (Fin (n + 1)))) _

/-- The zeroth jet equals the actual kernel, including its diagonal. -/
theorem radialKSJet_nil (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (θ η : unitSphere (n + 1)) :
    radialKSJet n hm P [] t θ η = radialKSKernel n hm P t θ η := by
  classical
  by_cases h : θ = η
  · subst η
    rw [radialKSJet_diag, radialKSKernel_diag]
  · rw [radialKSJet, ite_eq_right h]
    exact weightedKSKernelCLM_eq n hm P t ht θ η

/-- The total jet family used in the Schur criterion.  Outside the
admissible region the actual domain is the unit ball and its operator is
zero, so the same zero extension is used for every positive-order jet. -/
def guardedRadialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (w : List (Fin 4))
    (t : Parameters) (θ η : unitSphere (n + 1)) :
    EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
  by
    classical
    exact if t ∈ admissibleParameters (n + 1) hm P then radialKSJet n hm P w t θ η else 0

theorem guardedRadialKSJet_eq (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (w : List (Fin 4)) (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm P) :
    guardedRadialKSJet n hm P w t = radialKSJet n hm P w t := by
  funext θ η
  simp only [guardedRadialKSJet, ite_eq_left ht]

theorem guardedRadialKSJet_eq_zero (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (w : List (Fin 4)) (t : Parameters) (ht : t ∉ admissibleParameters (n + 1) hm P) :
    guardedRadialKSJet n hm P w t = 0 := by
  funext θ η
  simp only [guardedRadialKSJet, ite_eq_right ht, Pi.zero_apply]

theorem measurable_guardedRadialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (w : List (Fin 4)) (t : Parameters) :
    Measurable (Function.uncurry (guardedRadialKSJet n hm P w t)) := by
  by_cases ht : t ∈ admissibleParameters (n + 1) hm P
  · rw [guardedRadialKSJet_eq n hm P w t ht]
    exact measurable_radialKSJet n hm P w t ht
  · rw [guardedRadialKSJet_eq_zero n hm P w t ht]
    exact measurable_const

theorem aestronglyMeasurable_guardedRadialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (w : List (Fin 4)) (t : Parameters) :
    AEStronglyMeasurable (Function.uncurry (guardedRadialKSJet n hm P w t))
      ((sphereMeasure (n + 1)).prod (sphereMeasure (n + 1))) :=
  (measurable_guardedRadialKSJet n hm P w t).aestronglyMeasurable

/-- The zeroth guarded jet agrees with the total actual transported
kernel, including the fallback unit-ball domain outside the open region. -/
theorem guardedRadialKSJet_nil (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (t : Parameters) :
    guardedRadialKSJet n hm P [] t = radialKerzmanSteinKernelCLM n hm P t := by
  by_cases ht : t ∈ admissibleParameters (n + 1) hm P
  · rw [guardedRadialKSJet_eq n hm P [] t ht]
    funext θ η
    exact radialKSJet_nil n hm P t ht θ η
  · rw [guardedRadialKSJet_eq_zero n hm P [] t ht]
    have ht' : ¬ ((P).lipSum t : ℝ) < 1 := ht
    have hD : (P).domain (unitBallDomain (n + 1)) t =
        unitBallDomain (n + 1) := by
      simp only [RadialProfiles.domain, dite_eq_right ht']
    funext θ η
    rw [radialKerzmanSteinKernelCLM, hD, kerzmanSteinKernelCLM_unitBall_eq_zero]
    exact (smul_zero (M := ℝ) (A := EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Finset (Fin (n + 1)))) _).symm

/-- Every explicit jet is an actual successive derivative of the
transported kernel, including the identically zero diagonal. -/
theorem radialKSJet_eq_iterDirection (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (w : List (Fin 4)) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm P) (θ η : unitSphere (n + 1)) :
    radialKSJet n hm P w t θ η =
      iterDirection coordinateDirection w
        (fun s => radialKerzmanSteinKernelCLM n hm P s θ η) t := by
  classical
  by_cases he : θ = η
  · subst η
    have hz : (fun s => radialKerzmanSteinKernelCLM n hm P s θ θ) =
        (fun _ : Parameters => (0 : EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
          EuclideanSpace ℝ (Finset (Fin (n + 1))))) := by
      funext s
      exact radialKSKernel_diag n hm P s θ
    rw [radialKSJet_diag, hz]
    cases w with
    | nil => rfl
    | cons i w => rw [iterDirection_const coordinateDirection (i :: w) (by simp) 0]; rfl
  · have hU := admissibleParameters_isOpen (n + 1) hm P
    have hcomp := iterDirection_prodMk (kernelRegion_isOpen (n + 1))
      (smooth_weightedKSKernelCLM n) hU
      (surfaceData (n + 1) hm P θ, surfaceData (n + 1) hm P η)
      (fun s hs => surfaceData_mem_kernelRegion (n + 1) hm P s hs he)
      coordinateDirection w ht
    have heq : EqOn (fun s => weightedKSKernelCLM n
        (s, (surfaceData (n + 1) hm P θ, surfaceData (n + 1) hm P η)))
        (fun s => radialKerzmanSteinKernelCLM n hm P s θ η)
        (admissibleParameters (n + 1) hm P) :=
      fun s hs => weightedKSKernelCLM_eq n hm P s hs θ η
    rw [radialKSJet, ite_eq_right he]
    exact hcomp.symm.trans (iterDirection_congr_on hU heq coordinateDirection w ht)

theorem smoothOn_radialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (w : List (Fin 4)) (θ η : unitSphere (n + 1)) :
    ContDiffOn ℝ ∞ (fun t => radialKSJet n hm P w t θ η)
      (admissibleParameters (n + 1) hm P) := by
  by_cases he : θ = η
  · subst η
    have hz : (fun t => radialKSJet n hm P w t θ θ) = (fun _ => 0) := by
      funext t
      exact radialKSJet_diag n hm P w t θ
    rw [hz]
    exact contDiffOn_const
  · have hs := contDiffOn_iterDirection (admissibleParameters_isOpen (n + 1) hm P)
      (smoothOn_radialKSKernel n hm P he) coordinateDirection w
    exact hs.congr fun t ht => radialKSJet_eq_iterDirection n hm P w t ht θ η

/-- The head of the word is the outermost coordinate derivative. -/
theorem direction_radialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (w : List (Fin 4)) (i : Fin 4) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm P) (θ η : unitSphere (n + 1)) :
    direction (coordinateDirection i) (fun s => radialKSJet n hm P w s θ η) t =
      radialKSJet n hm P (i :: w) t θ η := by
  have heq : EqOn (fun s => radialKSJet n hm P w s θ η)
      (iterDirection coordinateDirection w (fun s => radialKerzmanSteinKernelCLM n hm P s θ η))
      (admissibleParameters (n + 1) hm P) :=
    fun s hs => radialKSJet_eq_iterDirection n hm P w s hs θ η
  rw [direction_congr_on (admissibleParameters_isOpen (n + 1) hm P) heq
    (coordinateDirection i) ht]
  exact (radialKSJet_eq_iterDirection n hm P (i :: w) t ht θ η).symm

theorem guardedRadialKSJet_eq_iterDirection (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (w : List (Fin 4)) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm P) (θ η : unitSphere (n + 1)) :
    guardedRadialKSJet n hm P w t θ η =
      iterDirection coordinateDirection w
        (fun s => radialKerzmanSteinKernelCLM n hm P s θ η) t := by
  rw [guardedRadialKSJet_eq n hm P w t ht]
  exact radialKSJet_eq_iterDirection n hm P w t ht θ η

theorem smoothOn_guardedRadialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (w : List (Fin 4)) (θ η : unitSphere (n + 1)) :
    ContDiffOn ℝ ∞ (fun t => guardedRadialKSJet n hm P w t θ η)
      (admissibleParameters (n + 1) hm P) := by
  apply (smoothOn_radialKSJet n hm P w θ η).congr
  intro t ht
  rw [guardedRadialKSJet_eq n hm P w t ht]

theorem direction_guardedRadialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (w : List (Fin 4)) (i : Fin 4) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm P) (θ η : unitSphere (n + 1)) :
    direction (coordinateDirection i) (fun s => guardedRadialKSJet n hm P w s θ η) t =
      guardedRadialKSJet n hm P (i :: w) t θ η := by
  have heq : EqOn (fun s => guardedRadialKSJet n hm P w s θ η)
      (fun s => radialKSJet n hm P w s θ η) (admissibleParameters (n + 1) hm P) := by
    intro s hs
    change guardedRadialKSJet n hm P w s θ η = radialKSJet n hm P w s θ η
    rw [guardedRadialKSJet_eq n hm P w s hs]
  rw [direction_congr_on (admissibleParameters_isOpen (n + 1) hm P) heq
    (coordinateDirection i) ht, direction_radialKSJet n hm P w i t ht θ η,
    guardedRadialKSJet_eq n hm P (i :: w) t ht]

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial


namespace CliffordAnalysis.SzegoDiagonals.ExistingKernelJets

open ExistingRadialFamily ExistingLocalizedFamilies ExistingSmoothSurfaceVariation
open ExistingKernelSmoothness ExistingRadialSurfaceMeasure ReproducingDifferentiation
open ExistingCauchyRegularity ExistingTransportedKernel ExistingMovingKernel

/-- Explicit parameter jet, with the same zero diagonal as the actual
kernel.  Its definition uses derivatives of the finite-data formula. -/
def radialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (w : List (Fin 4))
    (t : Parameters) (θ η : unitSphere (n + 1)) :
    EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
  if θ = η then 0 else finiteKernelJet n w
    (t, (surfaceData (n + 1) hm k θ, surfaceData (n + 1) hm k η))

theorem radialKSJet_diag (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (w : List (Fin 4))
    (t : Parameters) (θ : unitSphere (n + 1)) :
    radialKSJet n hm k w t θ θ = 0 := by simp [radialKSJet]

theorem continuousOn_sampled_finiteKernelJet (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (t : Parameters)
    (ht : ((profiles (n + 1) hm k).lipSum t : ℝ) < 1) :
    ContinuousOn (fun p : unitSphere (n + 1) × unitSphere (n + 1) =>
      finiteKernelJet n w
        (t, (surfaceData (n + 1) hm k p.1, surfaceData (n + 1) hm k p.2)))
      {p | p.1 ≠ p.2} :=
  ExistingGeneralRadial.continuousOn_sampled_finiteKernelJet n hm (profiles (n+1) hm k) w t ht

/-- Product measurability comes from continuity off the closed diagonal. -/
theorem measurable_radialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (t : Parameters)
    (ht : ((profiles (n + 1) hm k).lipSum t : ℝ) < 1) :
    Measurable (Function.uncurry (radialKSJet n hm k w t)) :=
  ExistingGeneralRadial.measurable_radialKSJet n hm (profiles (n+1) hm k) w t ht

theorem aestronglyMeasurable_radialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (t : Parameters)
    (ht : ((profiles (n + 1) hm k).lipSum t : ℝ) < 1) :
    AEStronglyMeasurable (Function.uncurry (radialKSJet n hm k w t))
      ((sphereMeasure (n + 1)).prod (sphereMeasure (n + 1))) :=
  ExistingGeneralRadial.aestronglyMeasurable_radialKSJet n hm (profiles (n+1) hm k) w t ht

theorem radialKSKernel_diag (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) (θ : unitSphere (n + 1)) :
    radialKSKernel n hm k t θ θ = 0 :=
  ExistingGeneralRadial.radialKSKernel_diag n hm (profiles (n+1) hm k) t θ

/-- The zeroth jet equals the actual kernel, including its diagonal. -/
theorem radialKSJet_nil (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (t : Parameters) (ht : ((profiles (n + 1) hm k).lipSum t : ℝ) < 1)
    (θ η : unitSphere (n + 1)) :
    radialKSJet n hm k [] t θ η = radialKSKernel n hm k t θ η :=
  ExistingGeneralRadial.radialKSJet_nil n hm (profiles (n+1) hm k) t ht θ η

/-- The total jet family used in the Schur criterion.  Outside the
admissible region the actual domain is the unit ball and its operator is
zero, so the same zero extension is used for every positive-order jet. -/
def guardedRadialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (w : List (Fin 4))
    (t : Parameters) (θ η : unitSphere (n + 1)) :
    EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
  by
    classical
    exact if t ∈ admissibleParameters (n + 1) hm k then radialKSJet n hm k w t θ η else 0

theorem guardedRadialKSJet_eq (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm k) :
    guardedRadialKSJet n hm k w t = radialKSJet n hm k w t :=
  ExistingGeneralRadial.guardedRadialKSJet_eq n hm (profiles (n+1) hm k) w t ht

theorem guardedRadialKSJet_eq_zero (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (t : Parameters) (ht : t ∉ admissibleParameters (n + 1) hm k) :
    guardedRadialKSJet n hm k w t = 0 :=
  ExistingGeneralRadial.guardedRadialKSJet_eq_zero n hm (profiles (n+1) hm k) w t ht

theorem measurable_guardedRadialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (t : Parameters) :
    Measurable (Function.uncurry (guardedRadialKSJet n hm k w t)) :=
  ExistingGeneralRadial.measurable_guardedRadialKSJet n hm (profiles (n+1) hm k) w t

theorem aestronglyMeasurable_guardedRadialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (t : Parameters) :
    AEStronglyMeasurable (Function.uncurry (guardedRadialKSJet n hm k w t))
      ((sphereMeasure (n + 1)).prod (sphereMeasure (n + 1))) :=
  ExistingGeneralRadial.aestronglyMeasurable_guardedRadialKSJet n hm (profiles (n+1) hm k) w t

/-- The zeroth guarded jet agrees with the total actual transported
kernel, including the fallback unit-ball domain outside the open region. -/
theorem guardedRadialKSJet_nil (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (t : Parameters) :
    guardedRadialKSJet n hm k [] t = radialKerzmanSteinKernelCLM n hm k t :=
  ExistingGeneralRadial.guardedRadialKSJet_nil n hm (profiles (n+1) hm k) t

/-- Every explicit jet is an actual successive derivative of the
transported kernel, including the identically zero diagonal. -/
theorem radialKSJet_eq_iterDirection (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm k) (θ η : unitSphere (n + 1)) :
    radialKSJet n hm k w t θ η =
      iterDirection coordinateDirection w
        (fun s => radialKerzmanSteinKernelCLM n hm k s θ η) t :=
  ExistingGeneralRadial.radialKSJet_eq_iterDirection n hm (profiles (n+1) hm k) w t ht θ η

theorem smoothOn_radialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (θ η : unitSphere (n + 1)) :
    ContDiffOn ℝ ∞ (fun t => radialKSJet n hm k w t θ η)
      (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.smoothOn_radialKSJet n hm (profiles (n+1) hm k) w θ η

/-- The head of the word is the outermost coordinate derivative. -/
theorem direction_radialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (i : Fin 4) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm k) (θ η : unitSphere (n + 1)) :
    direction (coordinateDirection i) (fun s => radialKSJet n hm k w s θ η) t =
      radialKSJet n hm k (i :: w) t θ η :=
  ExistingGeneralRadial.direction_radialKSJet n hm (profiles (n+1) hm k) w i t ht θ η

theorem guardedRadialKSJet_eq_iterDirection (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm k) (θ η : unitSphere (n + 1)) :
    guardedRadialKSJet n hm k w t θ η =
      iterDirection coordinateDirection w
        (fun s => radialKerzmanSteinKernelCLM n hm k s θ η) t :=
  ExistingGeneralRadial.guardedRadialKSJet_eq_iterDirection n hm (profiles (n+1) hm k) w t ht θ η

theorem smoothOn_guardedRadialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (θ η : unitSphere (n + 1)) :
    ContDiffOn ℝ ∞ (fun t => guardedRadialKSJet n hm k w t θ η)
      (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.smoothOn_guardedRadialKSJet n hm (profiles (n+1) hm k) w θ η

theorem direction_guardedRadialKSJet (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (i : Fin 4) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm k) (θ η : unitSphere (n + 1)) :
    direction (coordinateDirection i) (fun s => guardedRadialKSJet n hm k w s θ η) t =
      guardedRadialKSJet n hm k (i :: w) t θ η :=
  ExistingGeneralRadial.direction_guardedRadialKSJet n hm (profiles (n+1) hm k) w i t ht θ η

end CliffordAnalysis.SzegoDiagonals.ExistingKernelJets
