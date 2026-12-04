/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.StrictConvexity
public import ClassicalAnalysis.SzegoDiagonals.Geometry.PlateauReflections

@[expose] public section

/-!
# Exponential caps at continuous positive widths

Use Mathlib's flat exponential glue to realize the manuscript's cutoff
exactly. Normalize each cap using the actual surface measure, prove
concentration and the continuous-width limit of the explicit coefficient
integral, and construct genuine smooth radial domains. The geometric
and reflection conclusions apply to this new family without a kernel
variation hypothesis.

The integral limit is deliberately not identified with a mixed derivative
of the new moving-domain kernel here: the existing identification was
proved for the discrete plateau family.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingPaperExponentialCaps

open ExistingRadialFamily ExistingCenters ExistingCapIntegral
open CapCoefficient
open ExistingPaperConvexity ExistingPaperSymmetryConclusion ExistingPaperEqualAmplitude
open ExistingPaperGeometry
open ExistingUniformRemainder ExistingRadialCancellation

variable {m : ℕ}

/-- Exactly the cutoff in the manuscript, using the pinned smooth glue. -/
def exponentialCutoff (s : ℝ) : ℝ := expNegInvGlue (1-s)

theorem exponentialCutoff_formula (s : ℝ) :
    exponentialCutoff s = if s < 1 then Real.exp (-(1-s)⁻¹) else 0 := by
  by_cases h : s < 1
  · rw [ite_eq_left h, exponentialCutoff, expNegInvGlue, ite_eq_right (by linarith : ¬ 1-s ≤ 0)]
  · rw [ite_eq_right h, exponentialCutoff, expNegInvGlue.zero_of_nonpos (by linarith)]

theorem smooth_exponentialCutoff : ContDiff ℝ ∞ exponentialCutoff :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The exponential bump `ψ(|x − v|² / δ²)` of width `δ` at `v`, with `ψ(s) = exp(−1/(1 − s))` for
`s < 1` and `ψ(s) = 0` otherwise. -/
def exponentialBump (v : unitSphere m) (δ : ℝ) (x : Ambient m) : ℝ :=
  exponentialCutoff (‖x-(v : Ambient m)‖^2 / δ^2)

theorem smooth_exponentialBump (v : unitSphere m) (δ : ℝ) :
    ContDiff ℝ ∞ (exponentialBump v δ) := by
  have h : ContDiff ℝ ∞ (fun x : Ambient m => x-(v : Ambient m)) :=
    contDiff_id.sub contDiff_const
  unfold exponentialBump
  exact smooth_exponentialCutoff.comp (by
    simpa only [div_eq_mul_inv] using (h.norm_sq ℝ).mul
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Ambient m => (δ^2)⁻¹)))

theorem exponentialBump_nonneg (v : unitSphere m) (δ : ℝ) (x : Ambient m) :
    0 ≤ exponentialBump v δ x := expNegInvGlue.nonneg _

theorem exponentialBump_self_pos (v : unitSphere m) (δ : ℝ) :
    0 < exponentialBump v δ (v : Ambient m) := by
  apply expNegInvGlue.pos_of_pos
  simp

/-- For all real widths the spherical mass is positive. At nonpositive
widths these total definitions are only used to make the filter index
unrestricted; all physical cap statements below use positive widths. -/
def exponentialMass (v : unitSphere m) (δ : ℝ) : ℝ :=
  ∫ θ : unitSphere m, exponentialBump v δ θ.1 ∂sphereMeasure m

theorem exponentialMass_pos (v : unitSphere m) (δ : ℝ) :
    0 < exponentialMass v δ := by
  have hc : Continuous (fun θ : unitSphere m => exponentialBump v δ θ.1) :=
    (smooth_exponentialBump v δ).continuous.comp continuous_subtype_val
  apply integral_pos_of_integrable_nonneg_ne_zero hc
    (integrable_sphereMeasure_of_continuous hc)
    (fun θ => exponentialBump_nonneg v δ θ.1) (x := v)
  exact (exponentialBump_self_pos v δ).ne'

/-- The exponential bump at `v` of width `δ`, normalized to unit mass on the sphere. -/
def exponentialProfile (v : unitSphere m) (δ : ℝ) (x : Ambient m) : ℝ :=
  (exponentialMass v δ)⁻¹ * exponentialBump v δ x

theorem smooth_exponentialProfile (v : unitSphere m) (δ : ℝ) :
    ContDiff ℝ ∞ (exponentialProfile v δ) :=
  contDiff_const.mul (smooth_exponentialBump v δ)

theorem exponentialProfile_nonneg (v : unitSphere m) (δ : ℝ) (x : Ambient m) :
    0 ≤ exponentialProfile v δ x :=
  mul_nonneg (inv_nonneg.mpr (exponentialMass_pos v δ).le) (exponentialBump_nonneg v δ x)

theorem exponentialProfile_self_pos (v : unitSphere m) (δ : ℝ) :
    0 < exponentialProfile v δ v.1 :=
  mul_pos (inv_pos.mpr (exponentialMass_pos v δ)) (exponentialBump_self_pos v δ)

theorem integral_exponentialProfile (v : unitSphere m) (δ : ℝ) :
    (∫ θ : unitSphere m, exponentialProfile v δ θ.1 ∂sphereMeasure m) = 1 := by
  change (∫ θ : unitSphere m, (exponentialMass v δ)⁻¹ *
    exponentialBump v δ θ.1 ∂sphereMeasure m) = 1
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (exponentialMass_pos v δ).ne'

/-- The support radius is the manuscript's width itself (not twice the
width as for the previous plateau profile). -/
theorem support_exponentialProfile_subset (v : unitSphere m) {δ : ℝ} (hδ : 0 < δ) :
    Function.support (exponentialProfile v δ) ⊆ ball (v : Ambient m) δ := by
  intro x hx
  by_contra hball
  have hd : δ ≤ ‖x-(v : Ambient m)‖ := by
    simpa only [mem_ball, dist_eq_norm, not_lt] using hball
  have hsq : δ^2 ≤ ‖x-(v : Ambient m)‖^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd)
      (add_nonneg (norm_nonneg (x-(v : Ambient m))) hδ.le)]
  have hdiv : 1 ≤ ‖x-(v : Ambient m)‖^2 / δ^2 := by
    apply (le_div_iff₀ (by positivity : 0 < δ^2)).2
    simpa only [one_mul] using hsq
  apply hx
  unfold exponentialProfile exponentialBump exponentialCutoff
  rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hdiv), mul_zero]

theorem compact_exponentialProfile (v : unitSphere m) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (exponentialProfile v δ) := by
  change IsCompact (closure (Function.support (exponentialProfile v δ)))
  exact (isCompact_closedBall (v : Ambient m) δ).of_isClosed_subset isClosed_closure
    (closure_minimal ((support_exponentialProfile_subset v hδ).trans ball_subset_closedBall)
      isClosed_closedBall)

/-- Actual compactly supported smooth ambient extensions of the four
normalized exponential bumps. -/
def exponentialProfiles (v : Fin 4 → unitSphere m) (δ : ℝ) (hδ : 0 < δ) :
    RadialProfiles m where
  bump i := exponentialProfile (v i) δ
  smooth i := smooth_exponentialProfile (v i) δ
  compact i := compact_exponentialProfile (v i) hδ

theorem exponentialProfiles_disjoint (m : ℕ) (hm : 4 ≤ m) {δ : ℝ}
    (hδ : 0 < δ) (hsmall : δ ≤ 1/2) {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (Function.support ((exponentialProfiles (sphereInDimension m hm) δ hδ).bump i))
      (Function.support ((exponentialProfiles (sphereInDimension m hm) δ hδ).bump j)) := by
  let v := sphereInDimension m hm
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hi := support_exponentialProfile_subset (v i) hδ hxi
  have hj := support_exponentialProfile_subset (v j) hδ hxj
  rw [mem_ball] at hi hj
  have htriangle := dist_triangle (v i : Ambient m) x (v j : Ambient m)
  rw [dist_comm (v i : Ambient m) x] at htriangle
  have hsep : 1 ≤ dist (v i : Ambient m) (v j : Ambient m) :=
    sphereInDimension_separation m hm hij
  linarith

/-- Genuine probability marginals for the exponential profiles. -/
def exponentialMeasure (v : unitSphere m) (δ : ℝ) : Measure (unitSphere m) :=
  (sphereMeasure m).withDensity (fun θ => ENNReal.ofReal (exponentialProfile v δ θ.1))

theorem continuous_exponentialProfile_on_sphere (v : unitSphere m) (δ : ℝ) :
    Continuous (fun θ : unitSphere m => exponentialProfile v δ θ.1) :=
  (smooth_exponentialProfile v δ).continuous.comp continuous_subtype_val

theorem exponentialMeasure_isProbabilityMeasure (v : unitSphere m) (δ : ℝ) :
    IsProbabilityMeasure (exponentialMeasure v δ) := by
  refine ⟨?_⟩
  have hi := integrable_sphereMeasure_of_continuous
    (continuous_exponentialProfile_on_sphere v δ)
  have hn : ∀ᵐ θ : unitSphere m ∂sphereMeasure m, 0 ≤ exponentialProfile v δ θ.1 :=
    Filter.Eventually.of_forall fun θ => exponentialProfile_nonneg v δ θ.1
  rw [exponentialMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, integral_exponentialProfile v δ]
  norm_num

theorem ae_exponentialMeasure_dist_le (v : unitSphere m) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ θ ∂exponentialMeasure v δ, dist θ v ≤ δ := by
  rw [exponentialMeasure,
    ae_withDensity_iff (continuous_exponentialProfile_on_sphere v δ).measurable.ennreal_ofReal]
  apply Filter.Eventually.of_forall
  intro θ hθ
  have hp : exponentialProfile v δ θ.1 ≠ 0 := by
    intro hz
    apply hθ
    simp only [hz, ENNReal.ofReal_zero]
  exact (show dist (θ : Ambient m) (v : Ambient m) < δ from
    support_exponentialProfile_subset v hδ hp).le

/-- The coefficient integral against the four exponential cap marginals of width `δ` at the four
centers. -/
def exponentialCapIntegral (m : ℕ) (hm : 4 ≤ m) (σ δ : ℝ) : ℝ :=
  capIntegral m hm σ (fun j => exponentialMeasure (sphereInDimension m hm j) δ)

/-- The continuous right-hand limit of the explicit coefficient integral.
This is an integral statement, not yet a variation statement. -/
theorem tendsto_exponentialCapIntegral (m : ℕ) (hm : 4 ≤ m) (σ : ℝ) :
    Tendsto (exponentialCapIntegral m hm σ) (𝓝[>] 0)
      (𝓝 (GeneralDimension.normalizedCenterCoefficient m σ)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hlim : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  unfold exponentialCapIntegral
  simp only [sphereInDimension_four_add]
  exact tendsto_capIntegral d hm σ
    (fun δ j => exponentialMeasure_isProbabilityMeasure (sphere d j) δ)
    hlim (fun j => hpos.mono fun _ hδ => ae_exponentialMeasure_dist_le (sphere d j) hδ)

theorem eventually_pos_exponentialCapIntegral (m : ℕ) (hm : 4 ≤ m) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      0 < exponentialCapIntegral m hm ((sphereMeasure m).real univ) δ :=
  (tendsto_exponentialCapIntegral m hm _)
    (Ioi_mem_nhds (GeneralDimension.normalizedCenterCoefficient_pos hm
      (sphereMeasure_real_univ_pos (lt_of_lt_of_le (by decide : 0 < 4) hm))))

/-- The actual smooth domain for the continuous-width exponential family.
As with the original library, it uses the ball fallback outside the
small-amplitude region. -/
def exponentialDomain (m : ℕ) (hm : 4 ≤ m) (δ : ℝ) (hδ : 0 < δ)
    (t : Parameters) : SmoothDomain m :=
  (exponentialProfiles (sphereInDimension m hm) δ hδ).domain (unitBallDomain m) t

theorem exponentialDomain_boundary (m : ℕ) (hm : 4 ≤ m) (δ : ℝ) (hδ : 0 < δ)
    (t : Parameters)
    (ht : ((exponentialProfiles (sphereInDimension m hm) δ hδ).lipSum t : ℝ) < 1) :
    (exponentialDomain m hm δ hδ t).boundary =
      (fun θ => (1 + ∑ i : Fin 4, t i * exponentialProfile
        (sphereInDimension m hm i) δ θ) • θ) '' (unitBallDomain m).boundary :=
  (exponentialProfiles (sphereInDimension m hm) δ hδ).domain_boundary _ ht

theorem exponentialDomain_zero_inner (m : ℕ) (hm : 4 ≤ m) (δ : ℝ) (hδ : 0 < δ)
    (t : Parameters) :
    (0 : EuclideanPoint m) ∈ domainInner (exponentialDomain m hm δ hδ t) := by
  change (euclideanSpaceEquiv m).symm 0 ∈ (exponentialDomain m hm δ hδ t).inner
  rw [map_zero]
  apply (exponentialProfiles (sphereInDimension m hm) δ hδ).zero_mem_domain
  change ‖(0 : Ambient m)‖^2-1 < 0
  norm_num

/-- Every fixed positive width has arbitrarily small admissible strictly
convex equal-amplitude perturbations. -/
theorem eventually_strictConvex_exponential (m : ℕ) (hm : 4 ≤ m) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      ((exponentialProfiles (sphereInDimension m hm) δ hδ).lipSum (equalAmplitude s) : ℝ) < 1 ∧
      StrictConvex ℝ (closure (exponentialDomain m hm δ hδ (equalAmplitude s)).inner) := by
  let P := exponentialProfiles (sphereInDimension m hm) δ hδ
  have hs0 : ∀ᶠ s : ℝ in 𝓝 0,
      (P.lipSum (equalAmplitude s) : ℝ) ≤ 1/2 ∧
        ‖equalAmplitude s‖ * remainderBound P ≤ 1/8 :=
    tendsto_equalAmplitude_zero (eventually_small_profiles P)
  filter_upwards [hs0.filter_mono nhdsWithin_le_nhds] with s hs
  exact ⟨lt_of_le_of_lt hs.1 (by norm_num),
    radialDomain_strictConvex_closure P _ hs.1 hs.2⟩

/-- The exact zonal symmetry of each new bump. -/
theorem exponentialProfile_isometry_fix (e : Ambient m ≃ₗᵢ[ℝ] Ambient m)
    (v : unitSphere m) (hfix : e v.1 = v.1) (δ : ℝ) (x : Ambient m) :
    exponentialProfile v δ (e x) = exponentialProfile v δ x := by
  have hn : ‖e x-v.1‖ = ‖x-v.1‖ := calc
    ‖e x-v.1‖ = ‖e (x-v.1)‖ := by rw [map_sub,hfix]
    _ = ‖x-v.1‖ := e.norm_map _
  unfold exponentialProfile exponentialBump
  rw [hn]

theorem exponentialDomain_rho_isometry_fix_active (m : ℕ) (hm : 4 ≤ m)
    (δ : ℝ) (hδ : 0 < δ) (t : Parameters) (e : Ambient m ≃ₗᵢ[ℝ] Ambient m)
    (hfix : ∀ i, t i ≠ 0 → e (sphereInDimension m hm i).1 = (sphereInDimension m hm i).1)
    (x : Ambient m) :
    (exponentialDomain m hm δ hδ t).ρ (e x) =
      (exponentialDomain m hm δ hδ t).ρ x := by
  let P := exponentialProfiles (sphereInDimension m hm) δ hδ
  have hinc (y : Ambient m) : P.radialIncrement t (e y) = P.radialIncrement t y := by
    apply P.radialIncrement_isometry_of_bump t e
    intro i hi z
    exact exponentialProfile_isometry_fix e _ (hfix i hi) δ z
  change (P.domain (unitBallDomain m) t).ρ (e x) = (P.domain (unitBallDomain m) t).ρ x
  apply P.domain_rho_isometry (unitBallDomain m) t e hinc
  intro y
  change ‖e y‖ ^ 2 - 1 = ‖y‖ ^ 2 - 1
  rw [e.norm_map]

end ClassicalAnalysis.SzegoDiagonals.ExistingPaperExponentialCaps
