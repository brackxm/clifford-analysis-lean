/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialJacobian
public import ClassicalAnalysis.SzegoDiagonals.Geometry.SphereTransport
public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialPairing

@[expose] public section

/-!
# Actual surface-integral variations for the constructed domains

For a continuous homogeneous ambient test of degree d, its integral over
the actual perturbed boundary equals the proved spherical pairing with
exponent d + m - 1.  Consequently the first variation and the vanishing
distinct higher mixed variations below concern the actual surface measure,
not merely an explicit candidate density.
-/

noncomputable section

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingSurfaceVariation

open ExistingRadialFamily ExistingLocalizedFamilies ExistingRadialWeight
open ExistingRadialPairing ExistingRadialJacobian ReproducingDifferentiation

theorem mixedDirectional_congr_on {U : Set Parameters} (hU : IsOpen U)
    {f g : Parameters → ℝ} (hfg : EqOn f g U) (vs : List Parameters) :
    EqOn (mixedDirectional vs f) (mixedDirectional vs g) U := by
  induction vs with
  | nil => exact hfg
  | cons v vs ih => exact directionalDerivative_congr_on hU ih v

end ClassicalAnalysis.SzegoDiagonals.ExistingSurfaceVariation

namespace ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingRadialWeight ExistingRadialPairing ExistingRadialJacobian
open ExistingSurfaceVariation ReproducingDifferentiation

/-- The integral of `f` over the boundary of the domain perturbed with amplitudes `t`. -/
def surfaceIntegral (m : ℕ) (_hm : 4 ≤ m) (P : RadialProfiles m) (f : Ambient m → ℝ)
    (t : Parameters) : ℝ :=
  ∫ x, f x ∂((P).domain (unitBallDomain m) t).surfaceMeasure

theorem profile_radius_eq (m : ℕ) (_hm : 4 ≤ m) (P : RadialProfiles m) (θ : unitSphere m)
    (t : Parameters) :
    RadialGramDensity.radius (fun i => (P).bump i θ) t =
      1 + (P).radialIncrement t θ := by
  simp only [RadialGramDensity.radius, RadialGramDensity.radiusLinear, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, RadialProfiles.radialIncrement]

/-- The transport formula for an actual homogeneous scalar surface test. -/
theorem surfaceIntegral_eq_radialPairing (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (d : ℕ)
    {f : Ambient m → ℝ} (hf : Continuous f)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : Ambient m, f (r • x) = r ^ d * f x)
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1) :
    surfaceIntegral m hm P f t =
      radialPairing m hm P (d + m - 1) (fun θ => f θ) t := by
  unfold surfaceIntegral
  rw [(P).domain_eq_map (unitBallDomain m) ht,
    (unitBallDomain m).integral_map_surfaceMeasure_real
      ((P).diffeo t ht) isOpen_univ (subset_univ _) hf.continuousOn,
    ExistingSphereTransport.unitBall_surfaceMeasure_eq_map m (by omega),
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map]
  unfold radialPairing
  apply integral_congr_ae
  filter_upwards [] with θ
  have hθ : (θ : Ambient m) ∈ (unitBallDomain m).boundary := by
    simp [SmoothDomain.boundary, unitBallDomain, unitBallDefining]
  rw [(P).diffeo_apply,
    actual_mapJacobian_eq_profileDensity m hm P θ t ht,
    hhom _ (radialRadius_pos (P) t ht hθ),
    ← profile_radius_eq m hm P θ t]
  have hd : d + m - 1 = d + (m - 1) := by omega
  rw [hd]
  simp only [profileDensity, RadialGramDensity.density, pow_add]
  ring

theorem surfaceIntegral_eqOn_radialPairing (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (d : ℕ)
    {f : Ambient m → ℝ} (hf : Continuous f)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : Ambient m, f (r • x) = r ^ d * f x) :
    EqOn (surfaceIntegral m hm P f)
      (radialPairing m hm P (d + m - 1) (fun θ => f θ))
      (ball 0 (P).amplitudeRadius) := by
  intro t ht
  exact surfaceIntegral_eq_radialPairing m hm P d hf hhom t
    ((P).lipSum_lt_one ht)

/-- First variation with respect to a cap amplitude of the actual boundary
integral.  The coefficient d + m - 1 includes the surface measure variation. -/
theorem surfaceIntegral_first_variation (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (d : ℕ)
    {f : Ambient m → ℝ} (hf : Continuous f)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : Ambient m, f (r • x) = r ^ d * f x)
    (i : Fin 4) :
    directionalDerivative (coordinateDirection i) (surfaceIntegral m hm P f) 0 =
      ((d + m - 1 : ℕ) : ℝ) *
        ∫ θ : unitSphere m, f θ * (P).bump i θ ∂sphereMeasure m := by
  have h0 : (0 : Parameters) ∈ ball 0 (P).amplitudeRadius := by
    simpa using (P).amplitudeRadius_pos
  rw [directionalDerivative_congr_on isOpen_ball
    (surfaceIntegral_eqOn_radialPairing m hm P d hf hhom) (coordinateDirection i) h0]
  exact radialPairing_first_variation m hm P (d + m - 1)
    (hf.comp continuous_subtype_val) i

/-- The actual boundary integral has zero mixed variations in two or more
distinct cap parameters. -/
theorem surfaceIntegral_distinct_mixed_variations_vanish (m : ℕ) (hm : 4 ≤ m)
    (P : RadialProfiles m) [SeparatedProfileAssumptions P] (d : ℕ) {f : Ambient m → ℝ} (hf : Continuous f)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : Ambient m, f (r • x) = r ^ d * f x)
    (is : List (Fin 4)) (hnd : is.Nodup) (hlen : 2 ≤ is.length) :
    mixedDirectional (is.map coordinateDirection) (surfaceIntegral m hm P f) 0 = 0 := by
  have h0 : (0 : Parameters) ∈ ball 0 (P).amplitudeRadius := by
    simpa using (P).amplitudeRadius_pos
  rw [mixedDirectional_congr_on isOpen_ball
    (surfaceIntegral_eqOn_radialPairing m hm P d hf hhom) _ h0]
  exact radialPairing_distinct_mixed_variations_vanish m hm P (d + m - 1)
    (hf.comp continuous_subtype_val) is hnd hlen (zero_mem_pairingNeighborhood m hm P)

end ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace ClassicalAnalysis.SzegoDiagonals.ExistingSurfaceVariation

open ExistingRadialFamily ExistingLocalizedFamilies ExistingRadialWeight
open ExistingRadialPairing ExistingRadialJacobian ReproducingDifferentiation

/-- The integral of `f` over the boundary of the domain perturbed with amplitudes `t` by the
plateau profiles of width index `k`. -/
def surfaceIntegral (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (f : Ambient m → ℝ)
    (t : Parameters) : ℝ :=
  ∫ x, f x ∂((profiles m hm k).domain (unitBallDomain m) t).surfaceMeasure

theorem profile_radius_eq (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (θ : unitSphere m)
    (t : Parameters) :
    RadialGramDensity.radius (fun i => (profiles m hm k).bump i θ) t =
      1 + (profiles m hm k).radialIncrement t θ :=
  ExistingGeneralRadial.profile_radius_eq m hm (ExistingLocalizedFamilies.profiles m hm k) θ t

/-- The transport formula for an actual homogeneous scalar surface test. -/
theorem surfaceIntegral_eq_radialPairing (m : ℕ) (hm : 4 ≤ m) (k d : ℕ)
    {f : Ambient m → ℝ} (hf : Continuous f)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : Ambient m, f (r • x) = r ^ d * f x)
    (t : Parameters) (ht : ((profiles m hm k).lipSum t : ℝ) < 1) :
    surfaceIntegral m hm k f t =
      radialPairing m hm k (d + m - 1) (fun θ => f θ) t :=
  ExistingGeneralRadial.surfaceIntegral_eq_radialPairing m hm (ExistingLocalizedFamilies.profiles m hm k) d hf hhom t ht

theorem surfaceIntegral_eqOn_radialPairing (m : ℕ) (hm : 4 ≤ m) (k d : ℕ)
    {f : Ambient m → ℝ} (hf : Continuous f)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : Ambient m, f (r • x) = r ^ d * f x) :
    EqOn (surfaceIntegral m hm k f)
      (radialPairing m hm k (d + m - 1) (fun θ => f θ))
      (ball 0 (profiles m hm k).amplitudeRadius) :=
  ExistingGeneralRadial.surfaceIntegral_eqOn_radialPairing m hm (ExistingLocalizedFamilies.profiles m hm k) d hf hhom

/-- First variation with respect to a cap amplitude of the actual boundary
integral.  The coefficient d + m - 1 includes the surface measure variation. -/
theorem surfaceIntegral_first_variation (m : ℕ) (hm : 4 ≤ m) (k d : ℕ)
    {f : Ambient m → ℝ} (hf : Continuous f)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : Ambient m, f (r • x) = r ^ d * f x)
    (i : Fin 4) :
    directionalDerivative (coordinateDirection i) (surfaceIntegral m hm k f) 0 =
      ((d + m - 1 : ℕ) : ℝ) *
        ∫ θ : unitSphere m, f θ * (profiles m hm k).bump i θ ∂sphereMeasure m :=
  ExistingGeneralRadial.surfaceIntegral_first_variation m hm (ExistingLocalizedFamilies.profiles m hm k) d hf hhom i

/-- The actual boundary integral has zero mixed variations in two or more
distinct cap parameters. -/
theorem surfaceIntegral_distinct_mixed_variations_vanish (m : ℕ) (hm : 4 ≤ m)
    (k d : ℕ) {f : Ambient m → ℝ} (hf : Continuous f)
    (hhom : ∀ r : ℝ, 0 < r → ∀ x : Ambient m, f (r • x) = r ^ d * f x)
    (is : List (Fin 4)) (hnd : is.Nodup) (hlen : 2 ≤ is.length) :
    mixedDirectional (is.map coordinateDirection) (surfaceIntegral m hm k f) 0 = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (ExistingLocalizedFamilies.profiles m hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated m hm k
  exact ExistingGeneralRadial.surfaceIntegral_distinct_mixed_variations_vanish m hm (ExistingLocalizedFamilies.profiles m hm k) d hf hhom is hnd hlen

end ClassicalAnalysis.SzegoDiagonals.ExistingSurfaceVariation
