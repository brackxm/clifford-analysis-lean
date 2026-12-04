/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.KerzmanStein.UniformKernelGeometry
public import ClassicalAnalysis.SzegoDiagonals.Geometry.UniformWeights
public import CliffordAnalysis.Hardy.SzegoDiagonals.KerzmanStein.UniformNumerator
public import CliffordAnalysis.Hardy.SzegoDiagonals.KerzmanStein.LocalSchur

@[expose] public section

/-!
# Uniform operator-norm smoothness and all actual operator derivatives

Combine the previously proved arbitrary-profile numerator cancellation
and normalized chord estimates with the generalized square-root Jacobian
jets. Their product has the spatial Schur majorant of order 2-m. The
finite-order Schur estimates therefore hold for the supplied profiles.
The resulting actual transported Kerzman--Stein family and Szego
diagonal are smooth, and all actual operator derivatives have their
differentiated integral kernels. Profile-specific applications are kept
separate from this analytic layer.

The fourth-variation identification with the separated Abel integrals
is still distinct and is not asserted here.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal NNReal
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingRadialCancellation ExistingUniformChord
open ExistingUniformWeights ExistingLocalSchur ExistingKernelJets
open ExistingKernelSmoothness ExistingSmoothSurfaceVariation
open ExistingActualSchurCriterion ExistingJetBounds ExistingUniformNumerator
open ExistingUniformKernel ExistingMovingKernel ExistingCauchyColumn
open ExistingParametricSchur ReproducingDifferentiation
open ExistingCenters
open ExistingClifford CapCoefficient

theorem surfacePosition_eq_radialPosition (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (θ : unitSphere m) :
    surfacePosition m (t, surfaceData m hm P θ) =
      radialPosition (P) t θ := by
  rw [surfacePosition_surfaceData m hm P t θ]
  rfl

theorem surfaceUnitNormal_eq_radialNormalExtension (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    (t : Parameters) (θ : unitSphere m) :
    surfaceUnitNormal m (t, surfaceData m hm P θ) =
      radialNormalExtension (P) t θ := by
  rw [surfaceUnitNormal, jointConormal_surfaceData m hm P t θ]
  rfl

/-- The exact scalar prefactor of the transported kernel. -/
def radialKernelScalarFactor (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (θ η : unitSphere (n + 1)) : ℝ :=
  (Real.sqrt (jacobianWeight (n + 1) hm P t θ) *
    Real.sqrt (jacobianWeight (n + 1) hm P t η)) *
    (((sphereMeasure (n + 1)).real univ)⁻¹ *
      ‖radialPosition (P) t θ -
        radialPosition (P) t η‖ ^ (-((n + 1 : ℕ) : ℝ)))

/-- The factorization expressed as an operator on Clifford coordinates. -/
def factoredRadialKernel (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (θ η : unitSphere (n + 1)) :
    EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
  radialKernelScalarFactor n hm P t θ η •
    cliffordMulE2 (n + 1) (radialNumerator n (P) t θ η)

/-- The explicit finite-data expression has this factorization even before
restricting to admissible parameters. -/
theorem weightedKSKernel_eq_factorization (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (θ η : unitSphere (n + 1)) :
    weightedKSKernel n
      (t, (surfaceData (n + 1) hm P θ, surfaceData (n + 1) hm P η)) =
      radialKernelScalarFactor n hm P t θ η •
        radialNumerator n (P) t θ η := by
  simp only [weightedKSKernel, leftData, rightData, sqrtJacobian_surfaceData n hm P t,
    surfacePosition_eq_radialPosition (n + 1) hm P t,
    surfaceUnitNormal_eq_radialNormalExtension (n + 1) hm P t]
  rfl

theorem weightedKSKernelCLM_eq_factorization (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (θ η : unitSphere (n + 1)) :
    weightedKSKernelCLM n
      (t, (surfaceData (n + 1) hm P θ, surfaceData (n + 1) hm P η)) =
      factoredRadialKernel n hm P t θ η := by
  rw [weightedKSKernelCLM, weightedKSKernel_eq_factorization n hm P t θ η, map_smul]
  rfl

/-- Exact factorization of the actual transported radial kernel on the
admissible parameter region, including identical endpoints. -/
theorem radialKSKernel_eq_factorization (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (θ η : unitSphere (n + 1)) :
    radialKSKernel n hm P t θ η = factoredRadialKernel n hm P t θ η := by
  rw [← weightedKSKernelCLM_eq n hm P t ht]
  exact weightedKSKernelCLM_eq_factorization n hm P t θ η

theorem radialKerzmanSteinKernelCLM_eq_factorization
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1)
    (θ η : unitSphere (n + 1)) :
    radialKerzmanSteinKernelCLM n hm P t θ η = factoredRadialKernel n hm P t θ η :=
  radialKSKernel_eq_factorization n hm P t ht θ η

theorem radialKerzmanSteinKernelCLM_eqOn_factorization
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (θ η : unitSphere (n + 1)) :
    EqOn (fun t => radialKerzmanSteinKernelCLM n hm P t θ η)
      (fun t => factoredRadialKernel n hm P t θ η)
      (admissibleParameters (n + 1) hm P) :=
  fun t ht => radialKerzmanSteinKernelCLM_eq_factorization n hm P t ht θ η

theorem iterDirection_radialKernel_eq_factorization
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (w : List (Fin 4))
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm P)
    (θ η : unitSphere (n + 1)) :
    iterDirection coordinateDirection w
      (fun s => radialKerzmanSteinKernelCLM n hm P s θ η) t =
      iterDirection coordinateDirection w (fun s => factoredRadialKernel n hm P s θ η) t :=
  iterDirection_congr_on (admissibleParameters_isOpen (n + 1) hm P)
    (radialKerzmanSteinKernelCLM_eqOn_factorization n hm P θ η) coordinateDirection w ht

/-- Every explicit actual kernel jet agrees with the derivative of the
factorized numerator expression. -/
theorem radialKSJet_eq_iterDirection_factorization
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (w : List (Fin 4))
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm P)
    (θ η : unitSphere (n + 1)) :
    radialKSJet n hm P w t θ η =
      iterDirection coordinateDirection w (fun s => factoredRadialKernel n hm P s θ η) t := by
  rw [radialKSJet_eq_iterDirection n hm P w t ht]
  exact iterDirection_radialKernel_eq_factorization n hm P w t ht θ η

theorem guardedRadialKSJet_eq_iterDirection_factorization
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (w : List (Fin 4))
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm P)
    (θ η : unitSphere (n + 1)) :
    guardedRadialKSJet n hm P w t θ η =
      iterDirection coordinateDirection w (fun s => factoredRadialKernel n hm P s θ η) t := by
  rw [guardedRadialKSJet_eq n hm P w t ht]
  exact radialKSJet_eq_iterDirection_factorization n hm P w t ht θ η

theorem factoredRadialKernel_diag (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (t : Parameters) (θ : unitSphere (n + 1)) :
    factoredRadialKernel n hm P t θ θ = 0 := by
  simp only [factoredRadialKernel, radialNumerator, sub_self, map_zero,
    zero_apply, add_zero]
  exact smul_zero (M := ℝ) (A := EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ]
    EuclideanSpace ℝ (Finset (Fin (n + 1)))) _

theorem iterDirection_factoredRadialKernel_diag
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (w : List (Fin 4))
    (t : Parameters) (θ : unitSphere (n + 1)) :
    iterDirection coordinateDirection w (fun s => factoredRadialKernel n hm P s θ θ) t = 0 := by
  have he : (fun s => factoredRadialKernel n hm P s θ θ) = fun _ : Parameters => 0 := by
    funext s
    exact factoredRadialKernel_diag n hm P s θ
  rw [he]
  cases w with
  | nil => rfl
  | cons i w => exact congrFun (iterDirection_const coordinateDirection (i :: w) (by simp) 0) t

/-- The actual transported kernel has one spatial majorant for all parameter
jets through any prescribed finite order, on a common parameter neighborhood.
Every quantitative input comes from the actual smooth radial profiles. -/
theorem locallyUniformRadialJetBound (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ) :
    LocallyUniformRadialJetBound n hm P q := by
  intro t₀ ht₀
  obtain ⟨rN, hrN, hadmN, hN⟩ := local_uniform_radialNumerator_jets n P t₀ ht₀
  obtain ⟨rJ, hrJ, hadmJ, hJ⟩ := local_uniform_radialSqrtJacobian_jets n hm P t₀ ht₀
  obtain ⟨rD, R, ρ, hrD, hρ, hD⟩ := exists_local_parameter_bounds P t₀ ht₀
  let r := min rN (min rJ rD)
  have hr : 0 < r := lt_min hrN (lt_min hrJ hrD)
  let U : Set Parameters := ball t₀ r
  have hUN : U ⊆ ball t₀ rN := ball_subset_ball (min_le_left _ _)
  have hUJ : U ⊆ closedBall t₀ rJ :=
    (ball_subset_ball ((min_le_right rN _).trans (min_le_left rJ rD))).trans
      ball_subset_closedBall
  have hUD : U ⊆ ball t₀ rD :=
    ball_subset_ball ((min_le_right rN _).trans (min_le_right rJ rD))
  have hUadm : U ⊆ admissibleParameters (n + 1) hm P :=
    fun t ht => hadmN t (hUN ht)
  have hU : IsOpen U := isOpen_ball
  let Y := SeparatedSpherePair (n + 1)
  let Wd : Y → ℝ := fun p => pairDistance p ^ (-((n + 1 : ℕ) : ℝ))
  let Wn : Y → ℝ := fun p => pairDistance p ^ 2
  let D : Y → Parameters → ℝ := fun p t =>
    ‖radialPosition P t p.1.1 - radialPosition P t p.1.2‖ ^ (-((n + 1 : ℕ) : ℝ))
  let N : Y → Parameters → EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
    fun p t => radialNumerator n P t p.1.1 p.1.2
  let J₁ : Y → Parameters → ℝ := fun p t =>
    Real.sqrt (jacobianWeight (n + 1) hm P t p.1.1)
  let J₂ : Y → Parameters → ℝ := fun p t =>
    Real.sqrt (jacobianWeight (n + 1) hm P t p.1.2)
  let a : ℝ := ((sphereMeasure (n + 1)).real univ)⁻¹
  have hsD : ∀ p : Y, ContDiffOn ℝ ∞ (D p) U :=
    fun p => (smoothOn_radialChord_power P (-((n + 1 : ℕ) : ℝ)) (pair_ne p)).mono hUadm
  have hsN : ∀ p : Y, ContDiffOn ℝ ∞ (N p) U := by
    intro p
    apply (smoothOn_radialNumerator n P ?_ ?_).mono hUadm
    · simp [SmoothDomain.boundary, unitBallDomain, unitBallDefining]
    · simp [SmoothDomain.boundary, unitBallDomain, unitBallDefining]
  have hsJ₁ : ∀ p : Y, ContDiffOn ℝ ∞ (J₁ p) U :=
    fun p => (smoothOn_radialSqrtJacobian n hm P p.1.1).mono hUadm
  have hsJ₂ : ∀ p : Y, ContDiffOn ℝ ∞ (J₂ p) U :=
    fun p => (smoothOn_radialSqrtJacobian n hm P p.1.2).mono hUadm
  have HD : HasWeightedJetBounds U D Wd := by
    intro w
    obtain ⟨C, hC, hb⟩ := radialChord_power_jet_bound P (-((n + 1 : ℕ) : ℝ)) w R hρ
    refine ⟨C, hC, ?_⟩
    intro t ht p
    obtain ⟨htR, htρ⟩ := hD t (hUD ht)
    exact hb t htR htρ p.1.1 p.1.2 (pair_ne p)
  have HN : HasWeightedJetBounds U N Wn := by
    intro w
    obtain ⟨C, hC, hb⟩ := hN w
    exact ⟨C, hC, fun t ht p => hb t (hUN ht) p.1.1 p.1.2⟩
  have HJ₁ : HasWeightedJetBounds U J₁ (fun _ => 1) := by
    intro w
    obtain ⟨C, hC, hb⟩ := hJ w
    exact ⟨C, hC, fun t ht p => by simpa only [mul_one] using hb t (hUJ ht) p.1.1⟩
  have HJ₂ : HasWeightedJetBounds U J₂ (fun _ => 1) := by
    intro w
    obtain ⟨C, hC, hb⟩ := hJ w
    exact ⟨C, hC, fun t ht p => by simpa only [mul_one] using hb t (hUJ ht) p.1.2⟩
  have HA : HasWeightedJetBounds U (fun _ : Y => fun _ : Parameters => a) (fun _ => 1) :=
    hasWeightedJetBounds_parameter_const (fun _ : Y => a) (norm_nonneg a)
      (fun _ => by simp only [mul_one, le_refl])
  have HAD : HasWeightedJetBounds U (fun p t => a * D p t) Wd := by
    simpa only [one_mul] using
      HA.mul HD hU (fun _ => contDiffOn_const) hsD (fun _ => zero_le_one)
  have HJJ : HasWeightedJetBounds U (fun p t => J₁ p t * J₂ p t) (fun _ => 1) := by
    simpa only [one_mul] using HJ₁.mul HJ₂ hU hsJ₁ hsJ₂ (fun _ => zero_le_one)
  have HS : HasWeightedJetBounds U
      (fun p t => (J₁ p t * J₂ p t) * (a * D p t)) Wd := by
    simpa only [one_mul] using HJJ.mul HAD hU
      (fun p => (hsJ₁ p).mul (hsJ₂ p))
      (fun p => contDiffOn_const.mul (hsD p)) (fun _ => zero_le_one)
  have HNC := HN.clm hU hsN (cliffordMulE2 (n + 1))
  have HF : HasWeightedJetBounds U
      (fun p t => factoredRadialKernel n hm P t p.1.1 p.1.2)
      (fun p => Wd p * Wn p) := by
    exact HS.smul HNC hU
      (fun p => ((hsJ₁ p).mul (hsJ₂ p)).mul (contDiffOn_const.mul (hsD p)))
      (fun p => (cliffordMulE2 (n + 1)).contDiff.comp_contDiffOn (hsN p))
      (fun p => Real.rpow_nonneg (pairDistance_pos p).le _)
  have HF' : HasWeightedJetBounds U
      (fun p : Y => fun t => factoredRadialKernel n hm P t p.1.1 p.1.2)
      (fun p => radialSchurWeightReal n p.1.1 p.1.2) := by
    simpa only [Wd, Wn, pairDistance_power_product] using HF
  obtain ⟨C, hC⟩ := HF'.finite_order_nnreal
    (fun p => radialSchurWeightReal_nonneg n p.1.1 p.1.2) q
  refine ⟨r, hr, hUadm, C, ?_⟩
  intro w hw t ht θ η
  by_cases he : θ = η
  · subst η
    rw [radialKSJet_diag, norm_zero]
    exact mul_nonneg C.coe_nonneg (radialSchurWeightReal_nonneg n θ θ)
  · let p : Y := ⟨(θ, η), he⟩
    rw [radialKSJet_eq_iterDirection_factorization n hm P w t (hUadm ht)]
    exact hC w hw t ht p

/-- The three quantitative Schur hypotheses now hold for the actual profiles,
without an assumed kernel bound or assumed operator regularity. -/
theorem radialSchurJetEstimates (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ) :
    RadialSchurJetEstimates n hm P q :=
  radialSchurJetEstimates_of_locallyUniformBounds n hm P q
    (locallyUniformRadialJetBound n hm P (q + 1))

theorem contDiffOn_radialKerzmanSteinFamily (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ) :
    ContDiffOn ℝ q (radialKerzmanSteinFamily n hm P)
      (admissibleParameters (n + 1) hm P) :=
  contDiffOn_radialKerzmanSteinFamily_of_estimates n hm P q
    (radialSchurJetEstimates n hm P q)

theorem contDiffOn_radialSzegoColumn (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ) :
    ContDiffOn ℝ q (fun t => radialBoundaryTransport (n + 1) hm P t
      (szegoKernelL2 ((P).domain (unitBallDomain (n + 1)) t)
        (by omega) 0)) (admissibleParameters (n + 1) hm P) :=
  contDiffOn_radialSzegoColumn_of_estimates n hm P q (radialSchurJetEstimates n hm P q)

theorem contDiffOn_radialDiagonal (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ)
    (T : Finset (Fin (n + 1))) :
    ContDiffOn ℝ q (fun t => euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceSzegoKernel
        ((P).domain (unitBallDomain (n + 1)) t) (by omega) 0 0) T)
      (admissibleParameters (n + 1) hm P) :=
  contDiffOn_radialDiagonal_of_estimates n hm P q T (radialSchurJetEstimates n hm P q)

theorem contDiffOn_radialDiagonal_four (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (T : Finset (Fin (n + 1))) :
    ContDiffOn ℝ 4 (fun t => euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceSzegoKernel
        ((P).domain (unitBallDomain (n + 1)) t) (by omega) 0 0) T)
      (admissibleParameters (n + 1) hm P) :=
  contDiffOn_radialDiagonal n hm P 4 T

/-- The actual transported operator is smooth in operator norm on the entire
admissible parameter set. -/
theorem smoothOn_radialKerzmanSteinFamily (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) :
    ContDiffOn ℝ ∞ (radialKerzmanSteinFamily n hm P)
      (admissibleParameters (n + 1) hm P) :=
  contDiffOn_infty.mpr fun q => contDiffOn_radialKerzmanSteinFamily n hm P q

/-- Smoothness of the actual moving Szegő column after the proved isometric
transport to the fixed sphere Hilbert space. -/
theorem smoothOn_radialSzegoColumn (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) :
    ContDiffOn ℝ ∞ (fun t => radialBoundaryTransport (n + 1) hm P t
      (szegoKernelL2 ((P).domain (unitBallDomain (n + 1)) t)
        (by omega) 0)) (admissibleParameters (n + 1) hm P) :=
  contDiffOn_infty.mpr fun q => contDiffOn_radialSzegoColumn n hm P q

/-- Every actual Clifford coordinate of the Szegő diagonal is smooth. This
establishes parameter regularity, while the exact fourth-variation coefficient
identity remains a separate theorem to prove. -/
theorem smoothOn_radialDiagonal (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (T : Finset (Fin (n + 1))) :
    ContDiffOn ℝ ∞ (fun t => euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceSzegoKernel
        ((P).domain (unitBallDomain (n + 1)) t) (by omega) 0 0) T)
      (admissibleParameters (n + 1) hm P) :=
  contDiffOn_infty.mpr fun q => contDiffOn_radialDiagonal n hm P q T

/-- At the round sphere, each actual first parameter derivative of the
transported Kerzman–Stein operator is represented by the first parameter
derivative of its concrete fixed-sphere kernel. -/
theorem first_operatorJet_integralRepresentation
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (i : Fin 4) :
    IntegralRepresentation
      (direction (coordinateDirection i)
        (radialKerzmanSteinFamily n hm P) 0)
      (radialKSJet n hm P [i] 0) := by
  let q : ℕ := 1
  let K := finiteRadialKSJet n hm P q
  let H := radialSchurJetEstimates n hm P q
  obtain ⟨M, hM⟩ := exists_kerzmanSteinSphereMajorant (n + 1) (by omega)
  have hk (w : List (Fin 4)) (t : Parameters) :
      AEStronglyMeasurable (Function.uncurry (K w t))
        ((sphereMeasure (n + 1)).prod (sphereMeasure (n + 1))) :=
    aestronglyMeasurable_finiteRadialKSJet n hm P q w t
  have hb (w : List (Fin 4)) (t : Parameters) :
      ∃ C : ℝ≥0, ∀ θ η, ‖K w t θ η‖ₑ ≤
        (C : ℝ≥0∞) * M.weight θ η := by
    simpa only [hM] using H.finite_domination w t
  let J (i : Fin 4) :=
    M.operator (K [i] 0) (hk [i] 0) (hb [i] 0)
  have hJ (i : Fin 4) :
      IntegralRepresentation (J i) (K [i] 0) :=
    M.operator_representation (K [i] 0) (hk [i] 0) (hb [i] 0)
  have hA (t : Parameters) :
      IntegralRepresentation (radialKerzmanSteinFamily n hm P t) (K [] t) := by
    change IntegralRepresentation (radialKerzmanSteinFamily n hm P t)
      (finiteRadialKSJet n hm P q [] t)
    rw [finiteRadialKSJet_nil]
    exact radialKerzmanSteinFamily_representation n hm P t
  have ht : (0 : Parameters) ∈ admissibleParameters (n + 1) hm P :=
    zero_mem_admissibleParameters (n + 1) hm P
  obtain ⟨C, hC⟩ := H.finite_quadratic [] (by decide) 0 ht
  have hTaylor : KernelDifferentiates M (K []) (fun i => K [i] 0) 0 :=
    kernelDifferentiates_of_quadraticBound M (K []) (fun i => K [i] 0)
      0 C (by simpa only [hM] using hC)
  have hd : HasFDerivAt (radialKerzmanSteinFamily n hm P)
      (coordinateDerivative J) 0 :=
    hasFDerivAt_of_kernelDifferentiates
      (radialKerzmanSteinFamily n hm P) (K [])
      J (fun i => K [i] 0) hA hJ (hk []) (fun i => hk [i] 0)
      M 0 hTaylor
  have he : direction (coordinateDirection i)
      (radialKerzmanSteinFamily n hm P) 0 = J i := by
    change fderiv ℝ (radialKerzmanSteinFamily n hm P) 0
      (coordinateDirection i) = J i
    rw [hd.fderiv, coordinateDerivative_apply]
    calc
      (∑ j : Fin 4, (coordinateDirection i) j • J j) =
          (coordinateDirection i) i • J i := by
        apply Finset.sum_eq_single i
        · intro j hj hji
          have hz : (coordinateDirection i) j = 0 := by
            simp only [coordinateDirection, ite_eq_right hji]
          rw [hz]
          exact zero_smul ℝ (J j)
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      _ = J i := by simp [coordinateDirection]
  rw [he]
  have hw : ([i] : List (Fin 4)).length ≤ 1 := by simp
  have hkernel : K [i] 0 = radialKSJet n hm P [i] 0 := by
    exact finiteRadialKSJet_eq n hm P 1 [i] hw 0 ht
  rw [← hkernel]
  exact hJ i

/-- The first differentiated actual operator applied to any sphere L² input
agrees almost everywhere with integration against the differentiated
Kerzman–Stein kernel. This is a direct application of the full Schur
representation, which includes integrability for every L² input. -/
theorem first_operatorJet_ae_eq_integral
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (i : Fin 4)
    (f : CliffordSphereL2 (n + 1)) :
    direction (coordinateDirection i)
      (radialKerzmanSteinFamily n hm P) 0 f
      =ᵐ[sphereMeasure (n + 1)]
        fun θ => ∫ η, radialKSJet n hm P [i] 0 θ η (f η)
          ∂sphereMeasure (n + 1) :=
  (first_operatorJet_integralRepresentation n hm P i).ae_eq f

/-- Every row of the first actual differentiated operator kernel is
integrable against an arbitrary L² input almost everywhere. -/
theorem first_operatorJet_integrable
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (i : Fin 4)
    (f : CliffordSphereL2 (n + 1)) :
    ∀ᵐ θ ∂sphereMeasure (n + 1),
      Integrable (fun η => radialKSJet n hm P [i] 0 θ η (f η))
        (sphereMeasure (n + 1)) :=
  (first_operatorJet_integralRepresentation n hm P i).integrable f

/-- Every actual mixed parameter derivative of the transported
Kerzman–Stein operator has the corresponding explicit differentiated
singular kernel as an integral representation. The proof only uses
radialSchurJetEstimates, which is already unconditional. -/
theorem iterDirection_operator_integralRepresentation
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ)
    (w : List (Fin 4)) (hw : w.length ≤ q)
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm P) :
    IntegralRepresentation
      (iterDirection coordinateDirection w (radialKerzmanSteinFamily n hm P) t)
      (radialKSJet n hm P w t) := by
  let U := admissibleParameters (n + 1) hm P
  let K := finiteRadialKSJet n hm P q
  let H := radialSchurJetEstimates n hm P q
  obtain ⟨M, hM⟩ := exists_kerzmanSteinSphereMajorant (n + 1) (by omega)
  have hk (v : List (Fin 4)) (s : Parameters) :
      AEStronglyMeasurable (Function.uncurry (K v s))
        ((sphereMeasure (n + 1)).prod (sphereMeasure (n + 1))) :=
    aestronglyMeasurable_finiteRadialKSJet n hm P q v s
  have hb (v : List (Fin 4)) (s : Parameters) :
      ∃ C : ℝ≥0, ∀ θ η, ‖K v s θ η‖ₑ ≤
        (C : ℝ≥0∞) * M.weight θ η := by
    simpa only [hM] using H.finite_domination v s
  let J (v : List (Fin 4)) (s : Parameters) :=
    M.operator (K v s) (hk v s) (hb v s)
  have hJ (v : List (Fin 4)) (s : Parameters) :
      IntegralRepresentation (J v s) (K v s) :=
    M.operator_representation (K v s) (hk v s) (hb v s)
  have hbase : EqOn (radialKerzmanSteinFamily n hm P) (J []) U := by
    intro s hs
    apply IntegralRepresentation.eq_of_same_kernel (k := K [] s)
    · change IntegralRepresentation (radialKerzmanSteinFamily n hm P s)
        (finiteRadialKSJet n hm P q [] s)
      rw [finiteRadialKSJet_nil]
      exact radialKerzmanSteinFamily_representation n hm P s
    · exact hJ [] s
  have hEq : ∀ v : List (Fin 4), v.length ≤ q →
      EqOn (fun s => iterDirection coordinateDirection v
        (radialKerzmanSteinFamily n hm P) s) (J v) U := by
    intro v
    induction v with
    | nil =>
        intro hv
        simpa only [iterDirection] using hbase
    | cons i v ih =>
        intro hv s hs
        have hshort : v.length < q := by
          simp only [List.length_cons] at hv
          omega
        have hprev := ih (Nat.le_of_lt hshort)
        have hdirection := direction_congr_on
          (admissibleParameters_isOpen (n + 1) hm P)
          hprev (coordinateDirection i) hs
        obtain ⟨C, hC⟩ := H.finite_quadratic v hshort s hs
        have hTaylor : KernelDifferentiates M (K v)
            (fun j => K (j :: v) s) s :=
          kernelDifferentiates_of_quadraticBound M (K v)
            (fun j => K (j :: v) s) s C
            (by simpa only [hM] using hC)
        have hd : HasFDerivAt (J v)
            (coordinateDerivative (fun j => J (j :: v) s)) s :=
          hasFDerivAt_of_kernelDifferentiates
            (J v) (K v) (fun j => J (j :: v) s)
            (fun j => K (j :: v) s)
            (hJ v) (fun j => hJ (j :: v) s)
            (hk v) (fun j => hk (j :: v) s) M s hTaylor
        change direction (coordinateDirection i)
          (iterDirection coordinateDirection v
            (radialKerzmanSteinFamily n hm P)) s = J (i :: v) s
        rw [hdirection]
        change fderiv ℝ (J v) s (coordinateDirection i) = J (i :: v) s
        rw [hd.fderiv, coordinateDerivative_apply]
        calc
          (∑ j : Fin 4, (coordinateDirection i) j • J (j :: v) s) =
              (coordinateDirection i) i • J (i :: v) s := by
            apply Finset.sum_eq_single i
            · intro j hj hji
              have hz : (coordinateDirection i) j = 0 := by
                simp only [coordinateDirection, ite_eq_right hji]
              rw [hz]
              exact zero_smul ℝ (J (j :: v) s)
            · intro hi
              exact (hi (Finset.mem_univ i)).elim
          _ = J (i :: v) s := by simp [coordinateDirection]
  have he : iterDirection coordinateDirection w
      (radialKerzmanSteinFamily n hm P) t = J w t :=
    hEq w hw ht
  have hkernel : K w t = radialKSJet n hm P w t := by
    exact finiteRadialKSJet_eq n hm P q w hw t ht
  rw [he, ← hkernel]
  exact hJ w t
end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial
