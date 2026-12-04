/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Eulerian.RadialDiagonal
public import CliffordAnalysis.Hardy.SzegoDiagonals.Coefficient.SeparatedMarginals

@[expose] public section

/-!
# Continuous-width exponential counterexample

The actual operator and explicit separated-marginal Abel limits
coincide. This identifies the genuine fourth mixed derivative with
the manuscript's coefficient and discharges the last analytic
hypothesis of the strictly convex exponential counterexample.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingPaperExponentialCaps ExistingPaperExponentialSymmetry
open ExistingPaperEqualAmplitude ExistingPaperSeparatedMarginals
open ExistingCenters ExistingClifford ExistingEulerianSubsetRecurrence
open ExistingEulerianAbelConvergence ExistingAbelSeparatedLimit
open RadialGramDensity ReproducingDifferentiation FiniteCoefficient OrderedVariation

/-- At each positive exponential width, the general physical cap marginal
is exactly the normalized probability measure of the manuscript. -/
theorem exponential_capMarginal_eq (n : ℕ) (hm : 4 ≤ n+1) (δ : ℝ) (hδ : 0 < δ) (i : Fin 4) :
    capMarginal n hm (exponentialProfiles (sphereInDimension (n+1) hm) δ hδ) i =
      exponentialMarginals n hm δ i := rfl

theorem exponential_orderedQuadMeasure_eq (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ) (o : Order4) :
    orderedQuadMeasure n hm (exponentialProfiles (sphereInDimension (n+1) hm) δ hδ) o =
      orderedMarginalMeasure (exponentialMarginals n hm δ) o := rfl

/-- At a fixed sufficiently small positive exponential width, the
regularized actual operator pairing converges to the explicit separated
marginal integral. The three Abel radii approach one independently. -/
theorem exponential_orderedPairing_eq_boundaryIntegral (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : δ ≤ 1/8) (o : Order4) (ho : o ∈ orders) :
    let Pprof := exponentialProfiles (sphereInDimension (n+1) hm) δ hδ
    cauchyEvaluation n hm Pprof (firstFourBlade (n+1) hm) 0
      (orderedChain (rapidEulerianL n hm Pprof) (ballRapid n) o).1 =
      marginalBoundaryIntegral n hm (exponentialMarginals n hm δ) o := by
  let Pprof := exponentialProfiles (sphereInDimension (n+1) hm) δ hδ
  let : SeparatedProfileAssumptions Pprof :=
    exponentialProfiles_separated (n+1) hm hδ (by linarith)
  let := insideRadii_nhdsWithin_neBot
  let T := firstFourBlade (n+1) hm
  have h1 := (tendsto_regularizedEulerianPairing n hm Pprof T o).mono_left
    (nhdsWithin_le_nhds (s := insideRadii))
  have h2 := tendsto_regularizedMarginalIntegral hm (exponentialMarginals n hm δ)
    (exponentialMarginals_support n hm hδ hsmall) o ho
  have h3 : Tendsto (regularizedEulerianPairing n hm Pprof T o)
      (𝓝[insideRadii] ((1,1,1) : Radii))
      (𝓝 (marginalBoundaryIntegral n hm (exponentialMarginals n hm δ) o)) := by
    apply h2.congr'
    filter_upwards [self_mem_nhdsWithin (s := insideRadii) (a := ((1,1,1) : Radii))] with r hr
    exact (regularizedEulerianPairing_eq_quadIntegral n hm Pprof T o r
      hr.1 hr.2.1 hr.2.2).symm
  exact tendsto_nhds_unique h1 h3

/-- The exact mixed fourth variation of the genuine exponential-profile
Szego diagonal, in every dimension at least four. This is the required
continuous-width identity, with no shape or integral hypothesis. -/
theorem exponential_fourthVariation_integral_identity (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : δ ≤ 1/8) :
    mixedDirectional fourDirections (exponentialGradeFour n hm δ hδ) 0 =
      exponentialCapIntegral (n+1) hm ((sphereMeasure (n+1)).real univ) δ := by
  rw [exponential_mixedDerivative_eq_orderedPairings n hm δ hδ (by linarith),
    exponentialCapIntegral_eq_boundary_sum n hm hδ hsmall]
  congr 1
  apply List.map_congr_left
  intro o ho
  exact exponential_orderedPairing_eq_boundaryIntegral n hm δ hδ hsmall o ho

/-- The actual continuous-width exponential family: for every sufficiently
small positive width and then every sufficiently small positive equal
amplitude, the domain is strictly convex, contains the origin, and its
actual Szego diagonal has strictly positive nonscalar grade-four part,
with the quantitative reciprocal-area gap. -/
theorem exponential_paper_counterexample (n : ℕ) (hm : 4 ≤ n+1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ hδ : 0 < δ,
      ∀ᶠ s : ℝ in 𝓝[>] 0,
        let t := equalAmplitude s
        let D := exponentialDomain (n+1) hm δ hδ t
        ((exponentialProfiles (sphereInDimension (n+1) hm) δ hδ).lipSum t : ℝ) < 1 ∧
        StrictConvex ℝ (closure D.inner) ∧
        (0 : EuclideanPoint (n+1)) ∈ domainInner D ∧
        ∃ a b : ℝ, 0 < b ∧ b < a ∧ b = exponentialGradeFour n hm δ hδ t ∧
          1 / D.surfaceMeasure.real D.boundary ≤ a-b ∧
          exponentialDiagonal n hm δ hδ t =
            a • (1 : EuclideanCliffordAlgebra (n+1)) + b • ExistingPaperDiagonalForm.bladeFour (n+1) hm := by
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1/8 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1/8))
  filter_upwards [eventually_pos_exponentialCapIntegral (n+1) hm, hsmall] with δ hc hd
  intro hδ
  exact exponential_counterexample_of_mixed_identity n hm δ hδ
    (exponential_fourthVariation_integral_identity n hm δ hδ hd) hc

/-- Exact fixed-width leading coefficient of the actual equal-amplitude
diagonal. In the manuscript this is the little-o fourth-order asymptotic. -/
theorem exponential_equalAmplitude_ratio_capIntegral (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : δ ≤ 1/8) :
    Tendsto (fun s : ℝ => exponentialGradeFour n hm δ hδ (equalAmplitude s) / s^4)
      (𝓝[>] 0)
      (𝓝 (exponentialCapIntegral (n+1) hm ((sphereMeasure (n+1)).real univ) δ)) := by
  rw [← exponential_fourthVariation_integral_identity n hm δ hδ hsmall]
  exact exponential_equalAmplitude_ratio_limit n hm δ hδ

/-- The exact coefficient in the positive-width range, its positivity,
and the fixed-width fourth-order asymptotic, with the order of the
two small-parameter quantifiers kept explicit. -/
theorem eventually_exponential_positive_ratio (n : ℕ) (hm : 4 ≤ n+1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ hδ : 0 < δ,
      0 < exponentialCapIntegral (n+1) hm ((sphereMeasure (n+1)).real univ) δ ∧
      Tendsto (fun s : ℝ => exponentialGradeFour n hm δ hδ (equalAmplitude s) / s^4)
        (𝓝[>] 0)
        (𝓝 (exponentialCapIntegral (n+1) hm ((sphereMeasure (n+1)).real univ) δ)) := by
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1/8 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1/8))
  filter_upwards [eventually_pos_exponentialCapIntegral (n+1) hm, hsmall] with δ hc hd
  intro hδ
  exact ⟨hc, exponential_equalAmplitude_ratio_capIntegral n hm δ hδ hd⟩

/-- Convergence of the actual ambient radial deformation to the identity
in every spatial derivative order, uniformly on every compact set.
Restricting the maps to the unit sphere gives the smooth boundary
convergence for each fixed positive exponential width. -/
theorem exponential_equalAmplitude_small_all_spatial_derivatives
    (m : ℕ) (hm : 4 ≤ m) (δ : ℝ) (hδ : 0 < δ)
    (q : ℕ) (K : Set (Ambient m)) (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    let Pprof := exponentialProfiles (sphereInDimension m hm) δ hδ
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ q
        (fun y => ExistingRadialCancellation.radialPosition Pprof (equalAmplitude s) y - y) x‖ < ε := by
  let Pprof := exponentialProfiles (sphereInDimension m hm) δ hδ
  have hs : ∀ᶠ s : ℝ in 𝓝 0, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ q
        (fun y => ExistingRadialCancellation.radialPosition Pprof (equalAmplitude s) y - y) x‖ < ε :=
    ExistingPaperSymmetryConclusion.tendsto_equalAmplitude_zero
      (ExistingPaperConvexity.eventually_small_all_spatial_derivatives Pprof q K hK hε)
  exact hs.filter_mono nhdsWithin_le_nhds

/-- At every sufficiently small positive width the actual grade-four
coordinate has a positive signed factor for all sufficiently small
amplitude vectors, including negative and zero coordinates. -/
theorem exponential_local_positive_factor (n : ℕ) (hm : 4 ≤ n+1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ hδ : 0 < δ,
      ∃ r : ℝ, 0 < r ∧ ∀ t ∈ ball (0 : Parameters) r,
        ∃ c : ℝ, 0 < c ∧
          exponentialGradeFour n hm δ hδ t = (t 0 * t 1 * t 2 * t 3) * c := by
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1/8 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1/8))
  filter_upwards [eventually_pos_exponentialCapIntegral (n+1) hm, hsmall] with δ hc hd
  intro hδ
  obtain ⟨R,hR,hf⟩ := exists_exponentialGradeFour_smooth_ball n hm δ hδ
  have hpos : 0 < mixedDirectional fourDirections (exponentialGradeFour n hm δ hδ) 0 := by
    rw [exponential_fourthVariation_integral_identity n hm δ hδ hd]
    exact hc
  obtain ⟨r,hr,_,hfactor⟩ := local_positive_fourth_factor hR hf
    (fun i t _ hi => exponential_coordinate_hyperplane_zero n hm δ hδ t i hi) hpos
  exact ⟨r,hr,hfactor⟩

/-- The actual vector Szego diagonal is scalar exactly when at least
one of the four amplitudes vanishes, throughout a neighborhood of the
round ball at every sufficiently small positive exponential width. -/
theorem exponential_local_scalar_locus (n : ℕ) (hm : 4 ≤ n+1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ hδ : 0 < δ,
      ∃ r : ℝ, 0 < r ∧ ∀ t ∈ ball (0 : Parameters) r,
        (∃ a : ℝ, exponentialDiagonal n hm δ hδ t =
          algebraMap ℝ (EuclideanCliffordAlgebra (n+1)) a) ↔
          ∃ i : Fin 4, t i = 0 := by
  filter_upwards [exponential_local_positive_factor n hm] with δ hδall
  intro hδ
  obtain ⟨r,hr,hfactor⟩ := hδall hδ
  refine ⟨r,hr,?_⟩
  intro t ht
  have hs : (∃ a : ℝ, exponentialDiagonal n hm δ hδ t =
      algebraMap ℝ (EuclideanCliffordAlgebra (n+1)) a) ↔
      exponentialGradeFour n hm δ hδ t = 0 :=
    ExistingPaperDiagonalForm.scalar_iff_gradeFour_zero_of_twoComponent
      (n+1) hm _ (exponential_diagonal_twoComponent n hm δ hδ t)
  rw [hs]
  constructor
  · intro hb
    obtain ⟨c,hc,he⟩ := hfactor t ht
    rw [hb] at he
    have hp : t 0 * t 1 * t 2 * t 3 = 0 :=
      (mul_eq_zero.mp he.symm).resolve_right (ne_of_gt hc)
    simp only [mul_eq_zero] at hp
    rcases hp with ((h|h)|h)|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨i,hi⟩
    exact exponential_coordinate_hyperplane_zero n hm δ hδ t i hi

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial
