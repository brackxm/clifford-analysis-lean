/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialWeight
public import ClassicalAnalysis.Calculus.ParametricSmooth

@[expose] public section

/-!
# Differentiating the concrete radial sphere pairing

The density is the explicit `profileDensity` of the actual normalized cap
profiles.  Its sphere integral is differentiated using the released
parametric-integral theorem.  The weight may be any continuous real function
on the sphere, hence includes every real coordinate of a fixed polynomial
pairing.  No shape regularity of the Szegő projection is assumed here.

Identifying this explicit integral with the surface measure of the mapped
domain remains a separate geometric transport statement.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff
open ClassicalAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingRadialPairing

open ExistingRadialFamily ExistingRadialWeight RadialGramDensity
open ReproducingDifferentiation

/-- Pointwise profile data: four profile values `hᵢ` and four tangential gradients `Gᵢ`. -/
abbrev DensityData (m : ℕ) := (Fin 4 → ℝ) × (Fin 4 → Ambient m)

/-- The radial surface density `rᵃ √(1 + |∑ᵢ tᵢ Gᵢ|² / r²)`, `r = 1 + ∑ᵢ tᵢ hᵢ`, as a joint function
of amplitudes and profile data. -/
def densityKernel (m a : ℕ) (q : Parameters × DensityData m) : ℝ :=
  density a q.2.1 q.2.2 q.1

/-- The open region of amplitudes and profile data on which the radius `1 + ∑ᵢ tᵢ hᵢ` does not
vanish. -/
def densityRegion (m : ℕ) : Set (Parameters × DensityData m) :=
  {q | radius q.2.1 q.1 ≠ 0}

theorem smooth_joint_radius (m : ℕ) :
    ContDiff ℝ ∞ (fun q : Parameters × DensityData m => radius q.2.1 q.1) := by
  have h : ContDiff ℝ ∞ (fun q : Parameters × DensityData m =>
      1 + ∑ i : Fin 4, q.1 i * q.2.1 i) :=
    contDiff_const.add (ContDiff.sum fun i _ =>
      ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i).comp contDiff_fst).mul
        ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i).comp contDiff_snd.fst))
  simpa [radius, radiusLinear, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul] using h

theorem smooth_joint_slope (m : ℕ) :
    ContDiff ℝ ∞ (fun q : Parameters × DensityData m => slopeLinear q.2.2 q.1) := by
  have h : ContDiff ℝ ∞ (fun q : Parameters × DensityData m =>
      ∑ i : Fin 4, q.1 i • q.2.2 i) :=
    ContDiff.sum fun i _ => ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i).comp contDiff_fst).smul
      ((contDiff_apply ℝ (fun _ : Fin 4 => Ambient m) i).comp contDiff_snd.snd)
  simpa [slopeLinear, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply] using h

theorem densityRegion_isOpen (m : ℕ) : IsOpen (densityRegion m) :=
  isOpen_ne_fun (smooth_joint_radius m).continuous continuous_const

theorem smooth_densityKernel (m a : ℕ) :
    ContDiffOn ℝ ∞ (densityKernel m a) (densityRegion m) := by
  have hr := (smooth_joint_radius m).contDiffOn (s := densityRegion m)
  have hs := (smooth_joint_slope m).contDiffOn (s := densityRegion m)
  have hq := (hs.norm_sq (𝕜 := ℝ)).div (hr.pow 2) (fun q hq => pow_ne_zero 2 hq)
  have hp (q : Parameters × DensityData m) :
      0 < 1 + ‖slopeLinear q.2.2 q.1‖ ^ 2 / radius q.2.1 q.1 ^ 2 := by
    exact lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  exact (hr.pow a).mul ((contDiffOn_const.add hq).sqrt fun q _ => ne_of_gt (hp q))

section IntegralDifferentiation

variable {α H Q : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] [SecondCountableTopology α]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  {μ : Measure α} [IsFiniteMeasure μ]

omit [FiniteDimensional ℝ H] in
/-- Affine-line mixed derivatives commute with taking a fixed second-parameter
slice.  This identity needs no differentiability assumptions. -/
theorem mixedDirectional_slice {ι : Type*} (v : ι → H) (is : List ι)
    (K : H × Q → ℝ) (x : H) (q : Q) :
    mixedDirectional (is.map (fun i => (v i, (0 : Q)))) K (x, q) =
      mixedDirectional (is.map v) (fun t => K (t, q)) x := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
      simp only [List.map_cons, mixedDirectional, directionalDerivative]
      congr 1
      funext r
      simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero] using ih (x + r • v i)

theorem iterDirection_integral {ι : Type*} {K : H × Q → ℝ} {W : Set (H × Q)}
    (hW : IsOpen W) (hK : ContDiffOn ℝ ∞ K W) {j : α → Q} (hj : Continuous j)
    {c : α → ℝ} (hc : Continuous c) {U : Set H} (hU : IsOpen U)
    (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) (v : ι → H) (is : List ι)
    {x : H} (hx : x ∈ U) :
    iterDirection v is (fun t => ∫ a, c a * K (t, j a) ∂μ) x =
      ∫ a, c a * iterDirection (fun i => (v i, (0 : Q))) is K (x, j a) ∂μ := by
  induction is generalizing x with
  | nil => rfl
  | cons i is ih =>
      have heq : EqOn (iterDirection v is (fun t => ∫ a, c a * K (t, j a) ∂μ))
          (fun t => ∫ a, c a * iterDirection (fun i => (v i, (0 : Q))) is K (t, j a) ∂μ) U :=
        fun t ht => ih ht
      change direction (v i) (iterDirection v is (fun t => ∫ a, c a * K (t, j a) ∂μ)) x = _
      rw [direction_congr_on hU heq (v i) hx]
      exact fderiv_integral_apply_of_contDiffOn hW
        (contDiffOn_iterDirection hW hK (fun i => (v i, (0 : Q))) is)
        hj hc hU hUW hx (v i)

/-- The actual scalar mixed derivative may be taken under the compact
integral, to every finite order, for the smooth joint kernel. -/
theorem mixedDirectional_integral {ι : Type*} {K : H × Q → ℝ} {W : Set (H × Q)}
    (hW : IsOpen W) (hK : ContDiffOn ℝ ∞ K W) {j : α → Q} (hj : Continuous j)
    {c : α → ℝ} (hc : Continuous c) {U : Set H} (hU : IsOpen U)
    (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) (v : ι → H) (is : List ι)
    {x : H} (hx : x ∈ U) :
    mixedDirectional (is.map v) (fun t => ∫ a, c a * K (t, j a) ∂μ) x =
      ∫ a, c a * mixedDirectional (is.map v) (fun t => K (t, j a)) x ∂μ := by
  have hI := contDiffOn_integral_of_contDiffOn hW hK hj hc hU hUW (μ := μ)
  rw [mixedDirectional_eq_iterDirection hU hI v is hx,
    iterDirection_integral hW hK hj hc hU hUW v is hx]
  apply integral_congr_ae
  filter_upwards [] with a
  rw [← mixedDirectional_eq_iterDirection hW hK (fun i => (v i, (0 : Q))) is (hUW x hx a)]
  rw [mixedDirectional_slice]

end IntegralDifferentiation

end ClassicalAnalysis.SzegoDiagonals.ExistingRadialPairing

namespace ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open InnerProductSpace ExistingRadialFamily ExistingRadialWeight ExistingRadialPairing
open RadialGramDensity ReproducingDifferentiation

/-- The profile data of `P` at `θ` on the sphere: the values `bᵢ(θ)` and the tangential gradients
`∇_T bᵢ(θ)`. -/
def profileData (m : ℕ) (_hm : 4 ≤ m) (P : RadialProfiles m) (θ : unitSphere m) : DensityData m :=
  ((fun i => (P).bump i θ),
    fun i => tangentialGradient ((P).bump i) θ)

theorem continuous_profileData (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) :
    Continuous (profileData m hm P) := by
  apply Continuous.prodMk
  · exact continuous_pi fun i =>
      ((P).smooth i).continuous.comp continuous_subtype_val
  · apply continuous_pi
    intro i
    have hg : Continuous (gradient ((P).bump i)) :=
      (InnerProductSpace.toDual ℝ (Ambient m)).symm.continuous.comp
        (((P).smooth i).continuous_fderiv (by simp))
    have hgs : Continuous (fun θ : unitSphere m =>
        gradient ((P).bump i) θ.1) :=
      hg.comp continuous_subtype_val
    simpa only [Pi.sub_def, Pi.smul_def', tangentialGradient] using
      hgs.sub ((hgs.inner (𝕜 := ℝ) continuous_subtype_val).smul continuous_subtype_val)

@[simp] theorem densityKernel_profileData (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (a : ℕ)
    (t : Parameters) (θ : unitSphere m) :
    densityKernel m a (t, profileData m hm P θ) = profileDensity m hm P a θ t := rfl

/-- Compactness supplies one open amplitude neighborhood valid at every sphere
point, rather than separate neighborhoods depending on the integration point. -/
theorem exists_pairing_neighborhood (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) :
    ∃ U : Set Parameters, IsOpen U ∧ 0 ∈ U ∧
      ∀ t ∈ U, ∀ θ : unitSphere m, (t, profileData m hm P θ) ∈ densityRegion m := by
  have hsub : ({(0 : Parameters)} : Set Parameters) ×ˢ
      Set.range (profileData m hm P) ⊆ densityRegion m := by
    rintro ⟨t, d⟩ ⟨ht, hd⟩
    simp only [Set.mem_singleton_iff] at ht
    subst t
    simp [densityRegion]
  obtain ⟨U, V, hU, _, h0, hV, hUV⟩ := generalized_tube_lemma
    isCompact_singleton (isCompact_range (continuous_profileData m hm P))
    (densityRegion_isOpen m) hsub
  exact ⟨U, hU, h0 (by simp), fun t ht θ => hUV ⟨ht, hV (Set.mem_range_self θ)⟩⟩

/-- An open neighborhood of the zero amplitude on which the profile data of `P` stay in the density
region at every point of the sphere. -/
def pairingNeighborhood (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) : Set Parameters :=
  (exists_pairing_neighborhood m hm P).choose

theorem pairingNeighborhood_isOpen (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) :
    IsOpen (pairingNeighborhood m hm P) :=
  (exists_pairing_neighborhood m hm P).choose_spec.1

theorem zero_mem_pairingNeighborhood (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) :
    (0 : Parameters) ∈ pairingNeighborhood m hm P :=
  (exists_pairing_neighborhood m hm P).choose_spec.2.1

theorem pairingNeighborhood_region (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m)
    {t : Parameters} (ht : t ∈ pairingNeighborhood m hm P) (θ : unitSphere m) :
    (t, profileData m hm P θ) ∈ densityRegion m :=
  (exists_pairing_neighborhood m hm P).choose_spec.2.2 t ht θ

/-- The pairing `∫ c(θ) ρ_{a,t}(θ) dσ(θ)` over the sphere of a function `c` with the radial surface
density of exponent `a` of `P` at amplitudes `t`. -/
def radialPairing (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (a : ℕ) (c : unitSphere m → ℝ)
    (t : Parameters) : ℝ :=
  ∫ θ, c θ * profileDensity m hm P a θ t ∂sphereMeasure m

theorem smooth_radialPairing (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (a : ℕ)
    {c : unitSphere m → ℝ} (hc : Continuous c) :
    ContDiffOn ℝ ∞ (radialPairing m hm P a c) (pairingNeighborhood m hm P) :=
  contDiffOn_integral_of_contDiffOn (densityRegion_isOpen m) (smooth_densityKernel m a)
    (continuous_profileData m hm P) hc (pairingNeighborhood_isOpen m hm P)
    (fun _ ht θ => pairingNeighborhood_region m hm P ht θ)

/-- The first variation of the actual scalar sphere integral. -/
theorem radialPairing_first_variation (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) (a : ℕ)
    {c : unitSphere m → ℝ} (hc : Continuous c) (i : Fin 4) :
    directionalDerivative (coordinateDirection i) (radialPairing m hm P a c) 0 =
      (a : ℝ) * ∫ θ, c θ * (P).bump i θ
        ∂sphereMeasure m := by
  have h := mixedDirectional_integral (μ := sphereMeasure m)
    (densityRegion_isOpen m) (smooth_densityKernel m a) (continuous_profileData m hm P) hc
    (pairingNeighborhood_isOpen m hm P)
    (fun _ ht θ => pairingNeighborhood_region m hm P ht θ)
    coordinateDirection [i] (zero_mem_pairingNeighborhood m hm P)
  simp only [List.map_cons, List.map_nil, mixedDirectional, densityKernel_profileData] at h
  change directionalDerivative (coordinateDirection i) (radialPairing m hm P a c) 0 = _ at h
  rw [h]
  simp_rw [first_variation, ← mul_assoc, mul_comm _ (a : ℝ), mul_assoc]
  exact integral_const_mul (a : ℝ) _

/-- Every distinct mixed variation of order at least two vanishes after
integration as well, throughout one common open amplitude neighborhood. -/
theorem radialPairing_distinct_mixed_variations_vanish (m : ℕ) (hm : 4 ≤ m) (P : RadialProfiles m) [SeparatedProfileAssumptions P] (a : ℕ)
    {c : unitSphere m → ℝ} (hc : Continuous c) (is : List (Fin 4))
    (hnd : is.Nodup) (hlen : 2 ≤ is.length) {t : Parameters}
    (ht : t ∈ pairingNeighborhood m hm P) :
    mixedDirectional (is.map coordinateDirection) (radialPairing m hm P a c) t = 0 := by
  have h := mixedDirectional_integral (μ := sphereMeasure m)
    (densityRegion_isOpen m) (smooth_densityKernel m a) (continuous_profileData m hm P) hc
    (pairingNeighborhood_isOpen m hm P)
    (fun _ hu θ => pairingNeighborhood_region m hm P hu θ) coordinateDirection is ht
  change mixedDirectional (is.map coordinateDirection) (radialPairing m hm P a c) t = _ at h
  rw [h]
  have hz (θ : unitSphere m) :=
    congrFun (distinct_mixed_variations_vanish m hm P a θ is hnd hlen) t
  simp only [densityKernel_profileData, hz, Pi.zero_apply, mul_zero, integral_zero]

end ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace ClassicalAnalysis.SzegoDiagonals.ExistingRadialPairing

open ExistingRadialFamily ExistingRadialWeight RadialGramDensity
open ReproducingDifferentiation

/-- The profile data of the localized profiles of cap index `k` at `θ` on the sphere: the values
`bᵢ(θ)` and the tangential gradients `∇_T bᵢ(θ)`. -/
def profileData (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (θ : unitSphere m) : DensityData m :=
  ((fun i => (ExistingLocalizedFamilies.profiles m hm k).bump i θ),
    fun i => tangentialGradient ((ExistingLocalizedFamilies.profiles m hm k).bump i) θ)

theorem continuous_profileData (m : ℕ) (hm : 4 ≤ m) (k : ℕ) :
    Continuous (profileData m hm k) :=
  ExistingGeneralRadial.continuous_profileData m hm (ExistingLocalizedFamilies.profiles m hm k)

@[simp] theorem densityKernel_profileData (m : ℕ) (hm : 4 ≤ m) (k a : ℕ)
    (t : Parameters) (θ : unitSphere m) :
    densityKernel m a (t, profileData m hm k θ) = profileDensity m hm k a θ t := rfl

/-- Compactness supplies one open amplitude neighborhood valid at every sphere
point, rather than separate neighborhoods depending on the integration point. -/
theorem exists_pairing_neighborhood (m : ℕ) (hm : 4 ≤ m) (k : ℕ) :
    ∃ U : Set Parameters, IsOpen U ∧ 0 ∈ U ∧
      ∀ t ∈ U, ∀ θ : unitSphere m, (t, profileData m hm k θ) ∈ densityRegion m :=
  ExistingGeneralRadial.exists_pairing_neighborhood m hm (ExistingLocalizedFamilies.profiles m hm k)

/-- An open neighborhood of the zero amplitude on which the profile data of the localized profiles
of cap index `k` stay in the density region. -/
def pairingNeighborhood (m : ℕ) (hm : 4 ≤ m) (k : ℕ) : Set Parameters :=
  (exists_pairing_neighborhood m hm k).choose

theorem pairingNeighborhood_isOpen (m : ℕ) (hm : 4 ≤ m) (k : ℕ) :
    IsOpen (pairingNeighborhood m hm k) :=
  ExistingGeneralRadial.pairingNeighborhood_isOpen m hm (ExistingLocalizedFamilies.profiles m hm k)

theorem zero_mem_pairingNeighborhood (m : ℕ) (hm : 4 ≤ m) (k : ℕ) :
    (0 : Parameters) ∈ pairingNeighborhood m hm k :=
  ExistingGeneralRadial.zero_mem_pairingNeighborhood m hm (ExistingLocalizedFamilies.profiles m hm k)

theorem pairingNeighborhood_region (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    {t : Parameters} (ht : t ∈ pairingNeighborhood m hm k) (θ : unitSphere m) :
    (t, profileData m hm k θ) ∈ densityRegion m :=
  ExistingGeneralRadial.pairingNeighborhood_region m hm (ExistingLocalizedFamilies.profiles m hm k) ht θ

/-- The pairing `∫ c(θ) ρ_{a,t}(θ) dσ(θ)` over the sphere of a function `c` with the radial surface
density of exponent `a` of the localized profiles of cap index `k`. -/
def radialPairing (m : ℕ) (hm : 4 ≤ m) (k a : ℕ) (c : unitSphere m → ℝ)
    (t : Parameters) : ℝ :=
  ∫ θ, c θ * profileDensity m hm k a θ t ∂sphereMeasure m

theorem smooth_radialPairing (m : ℕ) (hm : 4 ≤ m) (k a : ℕ)
    {c : unitSphere m → ℝ} (hc : Continuous c) :
    ContDiffOn ℝ ∞ (radialPairing m hm k a c) (pairingNeighborhood m hm k) :=
  ExistingGeneralRadial.smooth_radialPairing m hm (ExistingLocalizedFamilies.profiles m hm k) a hc

/-- The first variation of the actual scalar sphere integral. -/
theorem radialPairing_first_variation (m : ℕ) (hm : 4 ≤ m) (k a : ℕ)
    {c : unitSphere m → ℝ} (hc : Continuous c) (i : Fin 4) :
    directionalDerivative (coordinateDirection i) (radialPairing m hm k a c) 0 =
      (a : ℝ) * ∫ θ, c θ * (ExistingLocalizedFamilies.profiles m hm k).bump i θ
        ∂sphereMeasure m :=
  ExistingGeneralRadial.radialPairing_first_variation m hm (ExistingLocalizedFamilies.profiles m hm k) a hc i

/-- Every distinct mixed variation of order at least two vanishes after
integration as well, throughout one common open amplitude neighborhood. -/
theorem radialPairing_distinct_mixed_variations_vanish (m : ℕ) (hm : 4 ≤ m) (k a : ℕ)
    {c : unitSphere m → ℝ} (hc : Continuous c) (is : List (Fin 4))
    (hnd : is.Nodup) (hlen : 2 ≤ is.length) {t : Parameters}
    (ht : t ∈ pairingNeighborhood m hm k) :
    mixedDirectional (is.map coordinateDirection) (radialPairing m hm k a c) t = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (ExistingLocalizedFamilies.profiles m hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated m hm k
  exact ExistingGeneralRadial.radialPairing_distinct_mixed_variations_vanish m hm (ExistingLocalizedFamilies.profiles m hm k) a hc is hnd hlen ht

end ClassicalAnalysis.SzegoDiagonals.ExistingRadialPairing
