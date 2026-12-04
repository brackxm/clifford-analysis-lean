/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.KerzmanStein.ActualSchurCriterion
public import ClassicalAnalysis.SzegoDiagonals.KerzmanStein.LocalSchur

@[expose] public section

/-!
# Local domination suffices for the actual Schur-jet estimates

The actual kernel jets already satisfy the coordinate derivative recursion.
Local spatial domination of the jets through order `q + 1` therefore gives
the weighted Lipschitz and quadratic estimates required for operator `C^q`
regularity. Only that spatial domination remains a hypothesis here; neither
the domination nor the fourth-variation identity is asserted without proof.

Clifford-free, the real Schur weight:
`ClassicalAnalysis/SzegoDiagonals/KerzmanStein/LocalSchur.lean`.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingLocalSchur

open ClassicalAnalysis.SzegoDiagonals.ExistingLocalSchur

open ExistingCauchyRegularity ExistingKernelJets ExistingActualSchurCriterion
open ExistingParametricSchur ReproducingDifferentiation

section CoordinateBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sum_coordinateDirections (v : Parameters) :
    (∑ i : Fin 4, v i • coordinateDirection i) = v := by
  ext j
  simp [coordinateDirection, Finset.sum_apply, Pi.smul_apply]

theorem linearMap_apply_eq_coordinates (L : Parameters →L[ℝ] E) (v : Parameters) :
    L v = ∑ i : Fin 4, v i • L (coordinateDirection i) := by
  conv_lhs => rw [← sum_coordinateDirections v]
  simp only [map_sum, map_smul]

/-- For the sup norm on four parameters, four coordinate bounds control
the full operator norm. -/
theorem norm_linearMap_le_of_coordinates (L : Parameters →L[ℝ] E)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, ‖L (coordinateDirection i)‖ ≤ B) :
    ‖L‖ ≤ 4 * B := by
  apply L.opNorm_le_bound (by positivity)
  intro v
  rw [linearMap_apply_eq_coordinates]
  calc
    ‖∑ i : Fin 4, v i • L (coordinateDirection i)‖ ≤
        ∑ i : Fin 4, ‖v i • L (coordinateDirection i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖v‖ * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm v i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = (4 * B) * ‖v‖ := by simp; ring

end CoordinateBounds

section JetBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : List (Fin 4) → Parameters → E} {U : Set Parameters}
variable (hU : IsOpen U)
variable (hK : ∀ w, ContDiffOn ℝ ∞ (K w) U)
variable (hder : ∀ w i t, t ∈ U →
  fderiv ℝ (K w) t (coordinateDirection i) = K (i :: w) t)

include hU hK hder

/-- A next-jet bound on a convex parameter ball controls the difference
of a jet at any two parameters in that ball. -/
theorem norm_jet_sub_le (w : List (Fin 4)) {t : Parameters} {r B : ℝ}
    (hball : ball t r ⊆ U) (hB : 0 ≤ B)
    (hbound : ∀ i, ∀ s ∈ ball t r, ‖K (i :: w) s‖ ≤ B)
    {x y : Parameters} (hx : x ∈ ball t r) (hy : y ∈ ball t r) :
    ‖K w y - K w x‖ ≤ (4 * B) * ‖y - x‖ := by
  apply Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun s hs => ((hK w).contDiffAt (hU.mem_nhds (hball hs))).differentiableAt
      (by simp)) _ (convex_ball t r) hx hy
  intro s hs
  apply norm_linearMap_le_of_coordinates _ hB
  intro i
  rw [hder w i s (hball hs)]
  exact hbound i s hs

/-- Two further coordinate jets bounded on the same parameter ball give
a uniform first-order Taylor remainder, with a non-sharp constant. -/
theorem norm_jet_taylor_le (w : List (Fin 4)) {t h : Parameters} {r B : ℝ}
    (hr : 0 < r) (hball : ball t r ⊆ U) (hB : 0 ≤ B)
    (hbound : ∀ i j, ∀ s ∈ ball t r, ‖K (j :: i :: w) s‖ ≤ B)
    (hh : ‖h‖ < r) :
    ‖K w (t + h) - K w t - fderiv ℝ (K w) t h‖ ≤
      (16 * B) * ‖h‖ ^ 2 := by
  have ht : t ∈ ball t r := mem_ball_self hr
  have hsmall : closedBall t ‖h‖ ⊆ ball t r := by
    intro z hz
    exact lt_of_le_of_lt hz hh
  have hd : ∀ z ∈ closedBall t ‖h‖,
      DifferentiableAt ℝ (K w) z := by
    intro z hz
    exact ((hK w).contDiffAt (hU.mem_nhds (hball (hsmall hz)))).differentiableAt
      (by simp)
  have hb : ∀ z ∈ closedBall t ‖h‖,
      ‖fderiv ℝ (K w) z - fderiv ℝ (K w) t‖ ≤ 16 * B * ‖h‖ := by
    intro z hz
    have hcoord : ∀ i,
        ‖(fderiv ℝ (K w) z - fderiv ℝ (K w) t) (coordinateDirection i)‖ ≤
          (4 * B) * ‖h‖ := by
      intro i
      rw [sub_apply, hder w i z (hball (hsmall hz)),
        hder w i t (hball ht)]
      calc
        ‖K (i :: w) z - K (i :: w) t‖ ≤ (4 * B) * ‖z - t‖ :=
          norm_jet_sub_le hU hK hder (i :: w) hball hB (hbound i) ht (hsmall hz)
        _ ≤ (4 * B) * ‖h‖ := mul_le_mul_of_nonneg_left
          (by simpa only [mem_closedBall, dist_eq_norm] using hz) (by positivity)
    have hn := norm_linearMap_le_of_coordinates
      (fderiv ℝ (K w) z - fderiv ℝ (K w) t) (by positivity) hcoord
    nlinarith
  have hresult := Convex.norm_image_sub_le_of_norm_fderiv_le' hd hb
    (convex_closedBall t ‖h‖) (mem_closedBall_self (norm_nonneg h))
    (show t + h ∈ closedBall t ‖h‖ by simp [mem_closedBall, dist_eq_norm])
  simpa only [add_sub_cancel_left, pow_two, mul_assoc] using hresult

end JetBounds

section ActualRadialJets

theorem radialSchurWeightReal_nonneg (n : ℕ) (θ η : unitSphere (n + 1)) :
    0 ≤ radialSchurWeightReal n θ η :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem radialSchurWeight_eq_ofReal (n : ℕ) (θ η : unitSphere (n + 1)) :
    radialSchurWeight n θ η = ENNReal.ofReal (radialSchurWeightReal n θ η) := rfl

theorem eNorm_le_radialSchurWeight {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (θ η : unitSphere (n + 1)) (C : ℝ≥0) {z : E}
    (hz : ‖z‖ ≤ (C : ℝ) * radialSchurWeightReal n θ η) :
    ‖z‖ₑ ≤ (C : ℝ≥0∞) * radialSchurWeight n θ η := by
  have h := ENNReal.ofReal_le_ofReal hz
  simpa only [ofReal_norm, ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ← radialSchurWeight_eq_ofReal] using h

end ActualRadialJets

end CliffordAnalysis.SzegoDiagonals.ExistingLocalSchur

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open InnerProductSpace ExistingRadialFamily ExistingRadialWeight ExistingRadialPairing
open ExistingRadialJacobian ExistingRadialNormal ExistingSmoothSurfaceVariation
open ExistingCauchyColumn ExistingKernelSmoothness ExistingMovingKernel
open ExistingKernelJets ExistingParametricSchur ExistingActualSchurCriterion
open ExistingLocalSchur ReproducingDifferentiation

/-- Locally uniform Schur bound for the parameter jets of order at most `q`: near each
admissible parameter they are bounded by a constant times the radial Schur weight. -/
def LocallyUniformRadialJetBound (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ) : Prop :=
  ∀ t ∈ admissibleParameters (n + 1) hm P, ∃ r : ℝ, 0 < r ∧
    ball t r ⊆ admissibleParameters (n + 1) hm P ∧
    ∃ C : ℝ≥0, ∀ w : List (Fin 4), w.length ≤ q →
      ∀ s ∈ ball t r, ∀ θ η,
        ‖radialKSJet n hm P w s θ η‖ ≤ (C : ℝ) * radialSchurWeightReal n θ η

/-- The full parameter derivative of each actual jet is its finite
coordinate sum; this identifies the exact linear term in the Schur
Taylor criterion. -/
theorem fderiv_radialKSJet_apply (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1))
    (w : List (Fin 4)) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm P)
    (θ η : unitSphere (n + 1)) (h : Parameters) :
    fderiv ℝ (fun s => radialKSJet n hm P w s θ η) t h =
      linearKernel (fun i => radialKSJet n hm P (i :: w) t) h θ η := by
  rw [linearMap_apply_eq_coordinates]
  simp only [linearKernel, Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [show fderiv ℝ (fun s => radialKSJet n hm P w s θ η) t (coordinateDirection i) =
      radialKSJet n hm P (i :: w) t θ η from direction_radialKSJet n hm P w i t ht θ η]

/-- Local domination through order `q + 1` supplies all three actual
Schur estimates through order `q`. Weighted parameter continuity and
the Taylor estimate are conclusions, not extra hypotheses. -/
theorem radialSchurJetEstimates_of_locallyUniformBounds
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ)
    (H : LocallyUniformRadialJetBound n hm P (q + 1)) :
    RadialSchurJetEstimates n hm P q := by
  constructor
  · intro w hw t ht
    obtain ⟨r, hr, hball, C, hC⟩ := H t ht
    refine ⟨C, fun θ η => eNorm_le_radialSchurWeight n θ η C ?_⟩
    exact hC w (by omega) t (mem_ball_self hr) θ η
  · intro w hw t ht
    obtain ⟨r, hr, hball, C, hC⟩ := H t ht
    refine ⟨4 * C, ?_⟩
    filter_upwards [ball_mem_nhds t hr] with s hs
    intro θ η
    have hb : ∀ i, ∀ x ∈ ball t r,
        ‖radialKSJet n hm P (i :: w) x θ η‖ ≤
          (C : ℝ) * radialSchurWeightReal n θ η := by
      intro i x hx
      exact hC (i :: w) (by simp only [List.length_cons]; omega) x hx θ η
    have hnorm := norm_jet_sub_le
      (admissibleParameters_isOpen (n + 1) hm P)
      (fun w => smoothOn_radialKSJet n hm P w θ η)
      (fun w i x hx => direction_radialKSJet n hm P w i x hx θ η)
      w hball (mul_nonneg C.coe_nonneg (radialSchurWeightReal_nonneg n θ η))
      hb (mem_ball_self hr) hs
    have hbound : ‖radialKSJet n hm P w s θ η - radialKSJet n hm P w t θ η‖ ≤
        ((4 * C * ‖s - t‖₊ : ℝ≥0) : ℝ) * radialSchurWeightReal n θ η := by
      convert hnorm using 1
      simp only [NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm]
      ring
    simpa only [Pi.sub_apply, ENNReal.coe_mul, mul_assoc] using
      eNorm_le_radialSchurWeight n θ η (4 * C * ‖s - t‖₊) hbound
  · intro w hw t ht
    obtain ⟨r, hr, hball, C, hC⟩ := H t ht
    refine ⟨16 * C, ?_⟩
    filter_upwards [ball_mem_nhds (0 : Parameters) hr] with h hh
    intro θ η
    have hb : ∀ i j, ∀ x ∈ ball t r,
        ‖radialKSJet n hm P (j :: i :: w) x θ η‖ ≤
          (C : ℝ) * radialSchurWeightReal n θ η := by
      intro i j x hx
      exact hC (j :: i :: w) (by simp only [List.length_cons]; omega) x hx θ η
    have hnorm := norm_jet_taylor_le
      (admissibleParameters_isOpen (n + 1) hm P)
      (fun w => smoothOn_radialKSJet n hm P w θ η)
      (fun w i x hx => direction_radialKSJet n hm P w i x hx θ η)
      w hr hball (mul_nonneg C.coe_nonneg (radialSchurWeightReal_nonneg n θ η))
      hb (show ‖h‖ < r by simpa only [mem_ball, dist_zero_right] using hh)
    rw [fderiv_radialKSJet_apply n hm P w t ht θ η h] at hnorm
    have hbound :
        ‖(radialKSJet n hm P w (t + h) - radialKSJet n hm P w t -
          linearKernel (fun i => radialKSJet n hm P (i :: w) t) h) θ η‖ ≤
        ((16 * C * ‖h‖₊ ^ 2 : ℝ≥0) : ℝ) * radialSchurWeightReal n θ η := by
      convert hnorm using 1
      simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, coe_nnNorm]
      ring
    simpa only [ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc] using
      eNorm_le_radialSchurWeight n θ η (16 * C * ‖h‖₊ ^ 2) hbound

/-- The actual bounded operator is `C^q` once its actual jets have the
single local spatial bound through order `q + 1`. -/
theorem contDiffOn_radialKerzmanSteinFamily_of_locallyUniformBounds
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (q : ℕ)
    (H : LocallyUniformRadialJetBound n hm P (q + 1)) :
    ContDiffOn ℝ q (radialKerzmanSteinFamily n hm P)
      (admissibleParameters (n + 1) hm P) :=
  contDiffOn_radialKerzmanSteinFamily_of_estimates n hm P q
    (radialSchurJetEstimates_of_locallyUniformBounds n hm P q H)

/-- For the fourth-variation problem, a local spatial bound on the
actual jets through order five suffices for actual diagonal `C^4`
regularity. The spatial bound itself is still a hypothesis. -/
theorem contDiffOn_radialDiagonal_four_of_locallyUniformBounds
    (n : ℕ) (hm : 4 ≤ n + 1) (P : RadialProfiles (n + 1)) (T : Finset (Fin (n + 1)))
    (H : LocallyUniformRadialJetBound n hm P 5) :
    ContDiffOn ℝ 4 (fun t => euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceSzegoKernel
        ((P).domain
          (unitBallDomain (n + 1)) t) (by omega) 0 0) T)
      (admissibleParameters (n + 1) hm P) :=
  contDiffOn_radialDiagonal_four_of_estimates n hm P T
    (radialSchurJetEstimates_of_locallyUniformBounds n hm P 4 H)

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingLocalSchur

open ClassicalAnalysis.SzegoDiagonals.ExistingLocalSchur

open ExistingCauchyRegularity ExistingKernelJets ExistingActualSchurCriterion
open ExistingParametricSchur ReproducingDifferentiation

section ActualRadialJets

/-- The single remaining quantitative condition: finitely many actual
jets have one spatial domination constant on a parameter neighborhood.
The constant and the neighborhood may depend on the base parameter and
the cap-profile index. No uniformity toward the admissibility boundary
or as the caps shrink is required. -/
def LocallyUniformRadialJetBound (n : ℕ) (hm : 4 ≤ n + 1) (k q : ℕ) : Prop :=
  ∀ t ∈ admissibleParameters (n + 1) hm k, ∃ r : ℝ, 0 < r ∧
    ball t r ⊆ admissibleParameters (n + 1) hm k ∧
    ∃ C : ℝ≥0, ∀ w : List (Fin 4), w.length ≤ q →
      ∀ s ∈ ball t r, ∀ θ η,
        ‖radialKSJet n hm k w s θ η‖ ≤ (C : ℝ) * radialSchurWeightReal n θ η

/-- The full parameter derivative of each actual jet is its finite
coordinate sum; this identifies the exact linear term in the Schur
Taylor criterion. -/
theorem fderiv_radialKSJet_apply (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (w : List (Fin 4)) (t : Parameters)
    (ht : t ∈ admissibleParameters (n + 1) hm k)
    (θ η : unitSphere (n + 1)) (h : Parameters) :
    fderiv ℝ (fun s => radialKSJet n hm k w s θ η) t h =
      linearKernel (fun i => radialKSJet n hm k (i :: w) t) h θ η :=
  ExistingGeneralRadial.fderiv_radialKSJet_apply n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) w t ht θ η h

/-- Local domination through order `q + 1` supplies all three actual
Schur estimates through order `q`. Weighted parameter continuity and
the Taylor estimate are conclusions, not extra hypotheses. -/
theorem radialSchurJetEstimates_of_locallyUniformBounds
    (n : ℕ) (hm : 4 ≤ n + 1) (k q : ℕ)
    (H : LocallyUniformRadialJetBound n hm k (q + 1)) :
    RadialSchurJetEstimates n hm k q := by
  have h := ExistingGeneralRadial.radialSchurJetEstimates_of_locallyUniformBounds n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) q H
  exact ⟨h.domination, h.lipschitz, h.quadratic⟩

/-- The actual bounded operator is `C^q` once its actual jets have the
single local spatial bound through order `q + 1`. -/
theorem contDiffOn_radialKerzmanSteinFamily_of_locallyUniformBounds
    (n : ℕ) (hm : 4 ≤ n + 1) (k q : ℕ)
    (H : LocallyUniformRadialJetBound n hm k (q + 1)) :
    ContDiffOn ℝ q (radialKerzmanSteinFamily n hm k)
      (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.contDiffOn_radialKerzmanSteinFamily_of_locallyUniformBounds n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) q H

/-- For the fourth-variation problem, a local spatial bound on the
actual jets through order five suffices for actual diagonal `C^4`
regularity. The spatial bound itself is still a hypothesis. -/
theorem contDiffOn_radialDiagonal_four_of_locallyUniformBounds
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ) (T : Finset (Fin (n + 1)))
    (H : LocallyUniformRadialJetBound n hm k 5) :
    ContDiffOn ℝ 4 (fun t => euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceSzegoKernel
        ((ExistingLocalizedFamilies.profiles (n + 1) hm k).domain
          (unitBallDomain (n + 1)) t) (by omega) 0 0) T)
      (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.contDiffOn_radialDiagonal_four_of_locallyUniformBounds n hm (ExistingLocalizedFamilies.profiles (n+1) hm k) T H

end ActualRadialJets

end CliffordAnalysis.SzegoDiagonals.ExistingLocalSchur
