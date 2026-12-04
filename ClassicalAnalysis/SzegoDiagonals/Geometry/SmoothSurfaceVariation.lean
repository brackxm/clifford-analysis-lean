/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.SurfaceVariation

@[expose] public section

/-!
# Actual radial surface variations for arbitrary smooth tests

The homogeneous-test formula is extended to every smooth real-valued ambient
test.  The first variation contains its actual radial derivative.  All mixed
variations in distinct cap parameters still vanish, because the pulled-back
integrand at each sphere point depends on at most one amplitude.

These are statements about the actual surface measure of the constructed
domains.  They do not assume or establish parameter regularity of the Szegő
kernel.  In particular this file introduces no additional admitted identity.
-/

noncomputable section

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingSmoothSurfaceVariation

open ExistingRadialFamily ExistingLocalizedFamilies ExistingRadialWeight
open ExistingRadialPairing ExistingRadialJacobian ExistingSurfaceVariation
open RadialGramDensity ReproducingDifferentiation

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The pulled-back integrand `f(ρ(t) u) J_a(t)` of a test `f` at the radial point `u`, with
radius `ρ(t)` and density `J_a(t)` determined by the amplitudes `h` and slopes `G`. -/
def radialTest (a : ℕ) (f : E → ℝ) (u : E)
    (h : Fin 4 → ℝ) (G : Fin 4 → E) (t : Parameters) : ℝ :=
  f (radius h t • u) * density a h G t

/-- The radial derivative and the area derivative both occur in the actual
first variation of a general test. -/
theorem hasFDerivAt_radialTest_zero (a : ℕ) {f : E → ℝ} (u : E)
    (hf : DifferentiableAt ℝ f u) (h : Fin 4 → ℝ) (G : Fin 4 → E) :
    HasFDerivAt (radialTest a f u h G)
      ((fderiv ℝ f u u + (a : ℝ) * f u) • radiusLinear h) 0 := by
  have harg := (hasFDerivAt_radius h (0 : Parameters)).smul_const u
  have hfu : HasFDerivAt f (fderiv ℝ f u) (radius h 0 • u) := by
    simpa using hf.hasFDerivAt
  have hd := (hfu.comp 0 harg).fun_mul (hasFDerivAt_density_zero a h G)
  change HasFDerivAt (radialTest a f u h G) _ _ at hd
  convert! hd using 1
  ext v
  simp only [add_apply, smul_apply, Function.comp_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    density_zero, radius_zero, one_smul, map_smul, smul_eq_mul]
  ring

theorem directionalDerivative_radialTest_zero (a : ℕ) {f : E → ℝ} (u : E)
    (hf : DifferentiableAt ℝ f u) (h : Fin 4 → ℝ) (G : Fin 4 → E) (i : Fin 4) :
    directionalDerivative (coordinateDirection i) (radialTest a f u h G) 0 =
      h i * (fderiv ℝ f u u + (a : ℝ) * f u) := by
  have hd := hasFDerivAt_radialTest_zero a u hf h G
  rw [directionalDerivative_eq_direction hd.differentiableAt, direction,
    hd.fderiv, smul_apply, radiusLinear_coordinate,
    smul_eq_mul, mul_comm]

theorem radialTest_dependsOn_of_single (a : ℕ) (f : E → ℝ) (u : E)
    (h : Fin 4 → ℝ) (G : Fin 4 → E) (i : Fin 4)
    (hh : ∀ j, j ≠ i → h j = 0) (hG : ∀ j, j ≠ i → G j = 0) :
    DependsOn i (radialTest a f u h G) := by
  intro t s hts
  simp only [radialTest, radius, radiusLinear_eq_of_single h i hh,
    density, slopeLinear_eq_of_single G i hG, hts]

end Pointwise

/-- Finite data of a sphere point: its radial density data and the point itself. -/
abbrev SurfaceData (m : ℕ) := DensityData m × Ambient m

/-- The pulled-back surface integrand of a test `f` as a function of the parameters and the
finite surface data of a sphere point. -/
def surfaceKernel (m : ℕ) (f : Ambient m → ℝ)
    (q : Parameters × SurfaceData m) : ℝ :=
  radialTest (m - 1) f q.2.2 q.2.1.1 q.2.1.2 q.1

/-- The open set of parameters and surface data on which the radial density is nondegenerate. -/
def surfaceRegion (m : ℕ) : Set (Parameters × SurfaceData m) :=
  {q | (q.1, q.2.1) ∈ densityRegion m}

theorem surfaceRegion_isOpen (m : ℕ) : IsOpen (surfaceRegion m) :=
  (densityRegion_isOpen m).preimage (continuous_fst.prodMk continuous_snd.fst)

theorem smooth_surfaceKernel (m : ℕ) {f : Ambient m → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (surfaceKernel m f) (surfaceRegion m) := by
  have hp : ContDiff ℝ ∞ (fun q : Parameters × SurfaceData m => (q.1, q.2.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst
  have hr := (smooth_joint_radius m).comp hp
  have htest := hf.comp (hr.smul contDiff_snd.snd)
  have hd : ContDiffOn ℝ ∞
      (fun q : Parameters × SurfaceData m => densityKernel m (m - 1) (q.1, q.2.1))
      (surfaceRegion m) :=
    (smooth_densityKernel m (m - 1)).comp hp.contDiffOn (fun _ hq => hq)
  exact htest.contDiffOn.mul hd

end ClassicalAnalysis.SzegoDiagonals.ExistingSmoothSurfaceVariation

namespace ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingRadialWeight ExistingRadialPairing ExistingRadialJacobian
open ExistingSurfaceVariation ExistingSmoothSurfaceVariation
open RadialGramDensity ReproducingDifferentiation

/-- The surface data of the sphere point `θ` for the radial profiles `P`. -/
def surfaceData (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (θ : unitSphere m) : SurfaceData m :=
  (profileData m hm P θ, θ.1)

theorem continuous_surfaceData (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) :
    Continuous (surfaceData m hm P) :=
  (continuous_profileData m hm P).prodMk continuous_subtype_val

/-- The integral of a test `f` over the perturbed boundary at parameters `t`, pulled back to
the unit sphere, for the radial profiles `P`. -/
def smoothTestPairing (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (f : Ambient m → ℝ)
    (t : Parameters) : ℝ :=
  ∫ θ, surfaceKernel m f (t, surfaceData m hm P θ) ∂sphereMeasure m

theorem smooth_smoothTestPairing (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    {f : Ambient m → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (smoothTestPairing m hm P f) (pairingNeighborhood m hm P) := by
  simpa only [smoothTestPairing, one_mul] using!
    contDiffOn_integral_of_contDiffOn (μ := sphereMeasure m)
      (surfaceRegion_isOpen m) (smooth_surfaceKernel m hf)
      (continuous_surfaceData m hm P) (continuous_const (y := (1 : ℝ)))
      (pairingNeighborhood_isOpen m hm P)
      (fun _ ht θ => pairingNeighborhood_region m hm P ht θ)

theorem smoothTestPairing_first_variation (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    {f : Ambient m → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    directionalDerivative (coordinateDirection i) (smoothTestPairing m hm P f) 0 =
      ∫ θ : unitSphere m, (P).bump i θ *
        (fderiv ℝ f θ.1 θ.1 + ((m - 1 : ℕ) : ℝ) * f θ) ∂sphereMeasure m := by
  have h := mixedDirectional_integral (μ := sphereMeasure m)
    (surfaceRegion_isOpen m) (smooth_surfaceKernel m hf)
    (continuous_surfaceData m hm P) (continuous_const (y := (1 : ℝ)))
    (pairingNeighborhood_isOpen m hm P)
    (fun _ ht θ => pairingNeighborhood_region m hm P ht θ)
    coordinateDirection [i] (zero_mem_pairingNeighborhood m hm P)
  simp only [one_mul, List.map_cons, List.map_nil, mixedDirectional] at h
  change directionalDerivative (coordinateDirection i) (smoothTestPairing m hm P f) 0 = _ at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [] with θ
  exact directionalDerivative_radialTest_zero (m - 1) θ.1
    ((hf.differentiable (by simp)) θ.1) _ _ i

theorem surfaceKernel_single_coordinate (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) [SeparatedProfileAssumptions P]
    (f : Ambient m → ℝ) (θ : unitSphere m) :
    ∃ i : Fin 4, DependsOn i (fun t => surfaceKernel m f (t, surfaceData m hm P θ)) := by
  obtain ⟨i, hi⟩ := exists_single_active_profile
    (P).bump (SeparatedProfileAssumptions.nonneg (P := P))
    (SeparatedProfileAssumptions.disjoint (P := P)) θ.1
  exact ⟨i, radialTest_dependsOn_of_single (m - 1) f θ.1 _ _ i
    (fun j hji => (hi j hji).1)
    (fun j hji => tangentialGradient_eq_zero_of_fderiv_eq_zero θ (hi j hji).2)⟩

theorem smoothTestPairing_distinct_mixed_variations_vanish (m : ℕ) (hm : 4 ≤ m)
    (P : RadialProfiles m) [SeparatedProfileAssumptions P] {f : Ambient m → ℝ} (hf : ContDiff ℝ ∞ f)
    (is : List (Fin 4)) (hnd : is.Nodup) (hlen : 2 ≤ is.length)
    {t : Parameters} (ht : t ∈ pairingNeighborhood m hm P) :
    mixedDirectional (is.map coordinateDirection) (smoothTestPairing m hm P f) t = 0 := by
  have h := mixedDirectional_integral (μ := sphereMeasure m)
    (surfaceRegion_isOpen m) (smooth_surfaceKernel m hf)
    (continuous_surfaceData m hm P) (continuous_const (y := (1 : ℝ)))
    (pairingNeighborhood_isOpen m hm P)
    (fun _ hu θ => pairingNeighborhood_region m hm P hu θ) coordinateDirection is ht
  simp only [one_mul] at h
  change mixedDirectional (is.map coordinateDirection) (smoothTestPairing m hm P f) t = _ at h
  rw [h]
  have hz (θ : unitSphere m) :
      mixedDirectional (is.map coordinateDirection)
        (fun s => surfaceKernel m f (s, surfaceData m hm P θ)) t = 0 := by
    obtain ⟨i, hi⟩ := surfaceKernel_single_coordinate m hm P f θ
    exact congrFun (hi.mixedDirectional_nodup_eq_zero is hnd hlen) t
  simp only [hz, integral_zero]

/-- The explicit smooth-test pairing is the actual moving surface integral
throughout the admissible amplitude neighborhood. -/
theorem surfaceIntegral_eq_smoothTestPairing (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    {f : Ambient m → ℝ} (hf : Continuous f)
    (t : Parameters) (ht : ((P).lipSum t : ℝ) < 1) :
    surfaceIntegral m hm P f t = smoothTestPairing m hm P f t := by
  unfold surfaceIntegral
  rw [(P).domain_eq_map (unitBallDomain m) ht,
    (unitBallDomain m).integral_map_surfaceMeasure_real
      ((P).diffeo t ht) isOpen_univ (subset_univ _) hf.continuousOn,
    ExistingSphereTransport.unitBall_surfaceMeasure_eq_map m (by omega),
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map]
  unfold smoothTestPairing
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [(P).diffeo_apply,
    actual_mapJacobian_eq_profileDensity m hm P θ t ht,
    ← profile_radius_eq m hm P θ t]
  change density (m - 1) _ _ t * f (radius _ t • θ.1) =
    f (radius _ t • θ.1) * density (m - 1) _ _ t
  exact mul_comm _ _

theorem surfaceIntegral_eqOn_smoothTestPairing (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    {f : Ambient m → ℝ} (hf : Continuous f) :
    EqOn (surfaceIntegral m hm P f) (smoothTestPairing m hm P f)
      (ball 0 (P).amplitudeRadius) := by
  intro t ht
  exact surfaceIntegral_eq_smoothTestPairing m hm P hf t
    ((P).lipSum_lt_one ht)

/-- A neighborhood of zero in parameter space on which the surface-integral pairing of the radial
profiles `P` is smooth and given by `smoothTestPairing`. -/
def surfaceNeighborhood (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) : Set Parameters :=
  ball 0 (P).amplitudeRadius ∩ pairingNeighborhood m hm P

theorem surfaceNeighborhood_isOpen (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) :
    IsOpen (surfaceNeighborhood m hm P) :=
  isOpen_ball.inter (pairingNeighborhood_isOpen m hm P)

theorem zero_mem_surfaceNeighborhood (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) :
    (0 : Parameters) ∈ surfaceNeighborhood m hm P := by
  exact ⟨by simpa using (P).amplitudeRadius_pos,
    zero_mem_pairingNeighborhood m hm P⟩

/-- The actual moving surface integral is smooth on one common open
amplitude neighborhood; this is not merely pointwise differentiability of
the explicit density. -/
theorem smooth_surfaceIntegral (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    {f : Ambient m → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (surfaceIntegral m hm P f) (surfaceNeighborhood m hm P) := by
  apply ((smooth_smoothTestPairing m hm P hf).mono inter_subset_right).congr
  intro t ht
  exact surfaceIntegral_eqOn_smoothTestPairing m hm P hf.continuous ht.1

/-- First variation for an arbitrary smooth ambient test, using actual
surface measure and the actual Fréchet radial derivative. -/
theorem surfaceIntegral_first_variation_smooth (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    {f : Ambient m → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    directionalDerivative (coordinateDirection i) (surfaceIntegral m hm P f) 0 =
      ∫ θ : unitSphere m, (P).bump i θ *
        (fderiv ℝ f θ.1 θ.1 + ((m - 1 : ℕ) : ℝ) * f θ) ∂sphereMeasure m := by
  have h0 : (0 : Parameters) ∈ ball 0 (P).amplitudeRadius := by
    simpa using (P).amplitudeRadius_pos
  rw [directionalDerivative_congr_on isOpen_ball
    (surfaceIntegral_eqOn_smoothTestPairing m hm P hf.continuous)
    (coordinateDirection i) h0]
  exact smoothTestPairing_first_variation m hm P hf i

/-- No polynomial expansion or homogeneity hypothesis is needed for the
disappearance of distinct higher surface variations. -/
theorem surfaceIntegral_distinct_mixed_variations_vanish_smooth (m : ℕ) (hm : 4 ≤ m)
    (P : RadialProfiles m) [SeparatedProfileAssumptions P] {f : Ambient m → ℝ} (hf : ContDiff ℝ ∞ f)
    (is : List (Fin 4)) (hnd : is.Nodup) (hlen : 2 ≤ is.length) :
    mixedDirectional (is.map coordinateDirection) (surfaceIntegral m hm P f) 0 = 0 := by
  have h0 : (0 : Parameters) ∈ ball 0 (P).amplitudeRadius := by
    simpa using (P).amplitudeRadius_pos
  rw [mixedDirectional_congr_on isOpen_ball
    (surfaceIntegral_eqOn_smoothTestPairing m hm P hf.continuous) _ h0]
  exact smoothTestPairing_distinct_mixed_variations_vanish m hm P hf is hnd hlen
    (zero_mem_pairingNeighborhood m hm P)

section RealPairing

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The first-variation pairing formula for arbitrary smooth Hilbert-valued
tests.  Applying it to Clifford Euclidean coordinates supplies the scalar
pairings used to separate the Hardy-trace recurrence. -/
theorem surfaceIntegral_inner_first_variation (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    {u v : Ambient m → F} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i : Fin 4) :
    directionalDerivative (coordinateDirection i)
      (surfaceIntegral m hm P (fun x => ⟪u x, v x⟫_ℝ)) 0 =
      ∫ θ : unitSphere m, (P).bump i θ *
        (⟪fderiv ℝ u θ.1 θ.1, v θ.1⟫_ℝ +
          ⟪u θ.1, fderiv ℝ v θ.1 θ.1⟫_ℝ +
          ((m - 1 : ℕ) : ℝ) * ⟪u θ.1, v θ.1⟫_ℝ) ∂sphereMeasure m := by
  rw [surfaceIntegral_first_variation_smooth m hm P (hu.inner ℝ hv) i]
  apply integral_congr_ae
  filter_upwards [] with θ
  rw [fderiv_inner_apply ℝ ((hu.differentiable (by simp)) θ.1)
    ((hv.differentiable (by simp)) θ.1) θ.1]
  ring

theorem surfaceIntegral_inner_distinct_mixed_variations_vanish
    (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) [SeparatedProfileAssumptions P]
    {u v : Ambient m → F} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (is : List (Fin 4)) (hnd : is.Nodup) (hlen : 2 ≤ is.length) :
    mixedDirectional (is.map coordinateDirection)
      (surfaceIntegral m hm P (fun x => ⟪u x, v x⟫_ℝ)) 0 = 0 :=
  surfaceIntegral_distinct_mixed_variations_vanish_smooth m hm P (hu.inner ℝ hv) is hnd hlen

end RealPairing

end ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace ClassicalAnalysis.SzegoDiagonals.ExistingSmoothSurfaceVariation

open ExistingRadialFamily ExistingLocalizedFamilies ExistingRadialWeight
open ExistingRadialPairing ExistingRadialJacobian ExistingSurfaceVariation
open RadialGramDensity ReproducingDifferentiation

/-- The surface data of the sphere point `θ` for the localized profile family of index `k`. -/
def surfaceData (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (θ : unitSphere m) : SurfaceData m :=
  (profileData m hm k θ, θ.1)

theorem continuous_surfaceData (m : ℕ) (hm : 4 ≤ m) (k : ℕ) :
    Continuous (surfaceData m hm k) :=
  ExistingGeneralRadial.continuous_surfaceData m hm (ExistingLocalizedFamilies.profiles m hm k)

/-- The integral of a test `f` over the perturbed boundary at parameters `t`, pulled back to
the unit sphere, for the localized profile family of index `k`. -/
def smoothTestPairing (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (f : Ambient m → ℝ)
    (t : Parameters) : ℝ :=
  ∫ θ, surfaceKernel m f (t, surfaceData m hm k θ) ∂sphereMeasure m

theorem smooth_smoothTestPairing (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    {f : Ambient m → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (smoothTestPairing m hm k f) (pairingNeighborhood m hm k) :=
  ExistingGeneralRadial.smooth_smoothTestPairing m hm (ExistingLocalizedFamilies.profiles m hm k) hf

theorem smoothTestPairing_first_variation (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    {f : Ambient m → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    directionalDerivative (coordinateDirection i) (smoothTestPairing m hm k f) 0 =
      ∫ θ : unitSphere m, (profiles m hm k).bump i θ *
        (fderiv ℝ f θ.1 θ.1 + ((m - 1 : ℕ) : ℝ) * f θ) ∂sphereMeasure m :=
  ExistingGeneralRadial.smoothTestPairing_first_variation m hm (ExistingLocalizedFamilies.profiles m hm k) hf i

theorem surfaceKernel_single_coordinate (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    (f : Ambient m → ℝ) (θ : unitSphere m) :
    ∃ i : Fin 4, DependsOn i (fun t => surfaceKernel m f (t, surfaceData m hm k θ)) := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (ExistingLocalizedFamilies.profiles m hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated m hm k
  exact ExistingGeneralRadial.surfaceKernel_single_coordinate m hm (ExistingLocalizedFamilies.profiles m hm k) f θ

theorem smoothTestPairing_distinct_mixed_variations_vanish (m : ℕ) (hm : 4 ≤ m)
    (k : ℕ) {f : Ambient m → ℝ} (hf : ContDiff ℝ ∞ f)
    (is : List (Fin 4)) (hnd : is.Nodup) (hlen : 2 ≤ is.length)
    {t : Parameters} (ht : t ∈ pairingNeighborhood m hm k) :
    mixedDirectional (is.map coordinateDirection) (smoothTestPairing m hm k f) t = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (ExistingLocalizedFamilies.profiles m hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated m hm k
  exact ExistingGeneralRadial.smoothTestPairing_distinct_mixed_variations_vanish m hm (ExistingLocalizedFamilies.profiles m hm k) hf is hnd hlen ht

/-- The explicit smooth-test pairing is the actual moving surface integral
throughout the admissible amplitude neighborhood. -/
theorem surfaceIntegral_eq_smoothTestPairing (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    {f : Ambient m → ℝ} (hf : Continuous f)
    (t : Parameters) (ht : ((profiles m hm k).lipSum t : ℝ) < 1) :
    surfaceIntegral m hm k f t = smoothTestPairing m hm k f t :=
  ExistingGeneralRadial.surfaceIntegral_eq_smoothTestPairing m hm (ExistingLocalizedFamilies.profiles m hm k) hf t ht

theorem surfaceIntegral_eqOn_smoothTestPairing (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    {f : Ambient m → ℝ} (hf : Continuous f) :
    EqOn (surfaceIntegral m hm k f) (smoothTestPairing m hm k f)
      (ball 0 (profiles m hm k).amplitudeRadius) :=
  ExistingGeneralRadial.surfaceIntegral_eqOn_smoothTestPairing m hm (ExistingLocalizedFamilies.profiles m hm k) hf

/-- A neighborhood of zero in parameter space on which the surface-integral pairing of the
localized profile family of index `k` is smooth. -/
def surfaceNeighborhood (m : ℕ) (hm : 4 ≤ m) (k : ℕ) : Set Parameters :=
  ball 0 (profiles m hm k).amplitudeRadius ∩ pairingNeighborhood m hm k

theorem surfaceNeighborhood_isOpen (m : ℕ) (hm : 4 ≤ m) (k : ℕ) :
    IsOpen (surfaceNeighborhood m hm k) :=
  ExistingGeneralRadial.surfaceNeighborhood_isOpen m hm (ExistingLocalizedFamilies.profiles m hm k)

theorem zero_mem_surfaceNeighborhood (m : ℕ) (hm : 4 ≤ m) (k : ℕ) :
    (0 : Parameters) ∈ surfaceNeighborhood m hm k :=
  ExistingGeneralRadial.zero_mem_surfaceNeighborhood m hm (ExistingLocalizedFamilies.profiles m hm k)

/-- The actual moving surface integral is smooth on one common open
amplitude neighborhood; this is not merely pointwise differentiability of
the explicit density. -/
theorem smooth_surfaceIntegral (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    {f : Ambient m → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞ (surfaceIntegral m hm k f) (surfaceNeighborhood m hm k) :=
  ExistingGeneralRadial.smooth_surfaceIntegral m hm (ExistingLocalizedFamilies.profiles m hm k) hf

/-- First variation for an arbitrary smooth ambient test, using actual
surface measure and the actual Fréchet radial derivative. -/
theorem surfaceIntegral_first_variation_smooth (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    {f : Ambient m → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    directionalDerivative (coordinateDirection i) (surfaceIntegral m hm k f) 0 =
      ∫ θ : unitSphere m, (profiles m hm k).bump i θ *
        (fderiv ℝ f θ.1 θ.1 + ((m - 1 : ℕ) : ℝ) * f θ) ∂sphereMeasure m :=
  ExistingGeneralRadial.surfaceIntegral_first_variation_smooth m hm (ExistingLocalizedFamilies.profiles m hm k) hf i

/-- No polynomial expansion or homogeneity hypothesis is needed for the
disappearance of distinct higher surface variations. -/
theorem surfaceIntegral_distinct_mixed_variations_vanish_smooth (m : ℕ) (hm : 4 ≤ m)
    (k : ℕ) {f : Ambient m → ℝ} (hf : ContDiff ℝ ∞ f)
    (is : List (Fin 4)) (hnd : is.Nodup) (hlen : 2 ≤ is.length) :
    mixedDirectional (is.map coordinateDirection) (surfaceIntegral m hm k f) 0 = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (ExistingLocalizedFamilies.profiles m hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated m hm k
  exact ExistingGeneralRadial.surfaceIntegral_distinct_mixed_variations_vanish_smooth m hm (ExistingLocalizedFamilies.profiles m hm k) hf is hnd hlen

section RealPairing

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The first-variation pairing formula for arbitrary smooth Hilbert-valued
tests.  Applying it to Clifford Euclidean coordinates supplies the scalar
pairings used to separate the Hardy-trace recurrence. -/
theorem surfaceIntegral_inner_first_variation (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    {u v : Ambient m → F} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i : Fin 4) :
    directionalDerivative (coordinateDirection i)
      (surfaceIntegral m hm k (fun x => ⟪u x, v x⟫_ℝ)) 0 =
      ∫ θ : unitSphere m, (profiles m hm k).bump i θ *
        (⟪fderiv ℝ u θ.1 θ.1, v θ.1⟫_ℝ +
          ⟪u θ.1, fderiv ℝ v θ.1 θ.1⟫_ℝ +
          ((m - 1 : ℕ) : ℝ) * ⟪u θ.1, v θ.1⟫_ℝ) ∂sphereMeasure m :=
  ExistingGeneralRadial.surfaceIntegral_inner_first_variation m hm (ExistingLocalizedFamilies.profiles m hm k) hu hv i

theorem surfaceIntegral_inner_distinct_mixed_variations_vanish
    (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    {u v : Ambient m → F} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (is : List (Fin 4)) (hnd : is.Nodup) (hlen : 2 ≤ is.length) :
    mixedDirectional (is.map coordinateDirection)
      (surfaceIntegral m hm k (fun x => ⟪u x, v x⟫_ℝ)) 0 = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (ExistingLocalizedFamilies.profiles m hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated m hm k
  exact ExistingGeneralRadial.surfaceIntegral_inner_distinct_mixed_variations_vanish m hm (ExistingLocalizedFamilies.profiles m hm k) hu hv is hnd hlen

end RealPairing

end ClassicalAnalysis.SzegoDiagonals.ExistingSmoothSurfaceVariation
