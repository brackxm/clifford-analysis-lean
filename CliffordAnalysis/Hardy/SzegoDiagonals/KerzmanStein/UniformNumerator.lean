/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.NormalAnnulus
public import ClassicalAnalysis.SzegoDiagonals.Geometry.UniformChord
public import ClassicalAnalysis.SzegoDiagonals.Geometry.UniformRemainder
public import ClassicalAnalysis.SzegoDiagonals.KerzmanStein.JetBounds
public import CliffordAnalysis.Hardy.SzegoDiagonals.KerzmanStein.RadialCancellation
public import CliffordAnalysis.Hardy.SzegoDiagonals.KerzmanStein.KernelJets

@[expose] public section

/-!
# Uniform quadratic bounds for the actual radial Clifford numerator

The exact radial cancellation identity separates the numerator into a scalar
quadratic chord term, a quadratic Taylor remainder, and a product of two
first-order spatial differences. Uniform parameter-word estimates preserve
these spatial powers under differentiation.
-/

noncomputable section

set_option maxRecDepth 2000

open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingUniformNumerator

open ExistingRadialFamily ExistingRadialCancellation ExistingRadialNormal
open ExistingNormalAnnulus ExistingUniformChord ExistingUniformRemainder
open ExistingCauchyColumn ReproducingDifferentiation
open ExistingJetBounds

/-- The Clifford numerator `(Φ_t u − Φ_t v) ν_t(v) + ν_t(u) (Φ_t u − Φ_t v)` of the radially
perturbed domain, `ν_t` the normalized conormal, in Euclidean coefficient coordinates. -/
def radialNumerator (n : ℕ) (P : RadialProfiles (n + 1)) (t : Parameters)
    (u v : Ambient (n + 1)) : EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
  cliffordMulE2 (n + 1)
    (vectorCoordinates (n + 1) (radialPosition P t u - radialPosition P t v))
    (vectorCoordinates (n + 1) (radialNormalExtension P t v)) +
  cliffordMulE2 (n + 1)
    (vectorCoordinates (n + 1) (radialNormalExtension P t u))
    (vectorCoordinates (n + 1) (radialPosition P t u - radialPosition P t v))

theorem radialNumerator_eq_coordinates (n : ℕ) (P : RadialProfiles (n + 1))
    (t : Parameters) (u v : Ambient (n + 1)) :
    radialNumerator n P t u v = cliffordEuclideanCoord (n + 1)
      (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
          (euclideanSpaceEquiv (n + 1) (radialPosition P t u - radialPosition P t v)) *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
          (euclideanSpaceEquiv (n + 1) (radialNormalExtension P t v)) +
       CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
          (euclideanSpaceEquiv (n + 1) (radialNormalExtension P t u)) *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
          (euclideanSpaceEquiv (n + 1) (radialPosition P t u - radialPosition P t v))) := by
  simp only [radialNumerator, vectorCoordinates_apply, cliffordMulE2_apply, map_add]

theorem radialNumerator_decomposition (n : ℕ) (P : RadialProfiles (n + 1))
    (t : Parameters) {u v : Ambient (n + 1)}
    (hu : u ∈ (unitBallDomain (n + 1)).boundary)
    (hv : v ∈ (unitBallDomain (n + 1)).boundary) :
    radialNumerator n P t u v =
      (radialNormalFactor P t v * ‖u - v‖ ^ 2) • cliffordEuclideanCoord (n + 1) 1 -
        (2 * inner ℝ (radialTaylorRemainder P t u v) (radialNormalExtension P t v)) •
          cliffordEuclideanCoord (n + 1) 1 +
        cliffordMulE2 (n + 1)
          (vectorCoordinates (n + 1) (radialNormalExtension P t u - radialNormalExtension P t v))
          (vectorCoordinates (n + 1) (radialPosition P t u - radialPosition P t v)) := by
  rw [radialNumerator_eq_coordinates, radial_numerator_decomposition P t hu hv]
  simp only [vectorCoordinates_apply, cliffordMulE2_apply]
  simp only [map_add, map_sub, map_smul]

theorem smoothOn_radialNormalExtension_parameter {m : ℕ} (P : RadialProfiles m)
    {x : Ambient m} (hx : x ∈ (unitBallDomain m).boundary) :
    ContDiffOn ℝ ∞ (fun t => radialNormalExtension P t x)
      {t : Parameters | (P.lipSum t : ℝ) < 1} := by
  intro t ht
  have hmem : (t, x) ∈ normalRegion P := radialConormal_ne_zero P t ht hx
  have hj := (contDiffOn_radialNormalExtension P).contDiffAt
    ((isOpen_normalRegion P).mem_nhds hmem)
  have hs : ContDiffAt ℝ ∞ (fun s : Parameters => (s, x)) t :=
    contDiffAt_id.prodMk contDiffAt_const
  exact (hj.comp t hs).contDiffWithinAt

theorem smoothOn_radialNormalFactor_parameter {m : ℕ} (P : RadialProfiles m)
    {x : Ambient m} (hx : x ∈ (unitBallDomain m).boundary) :
    ContDiffOn ℝ ∞ (fun t => radialNormalFactor P t x)
      {t : Parameters | (P.lipSum t : ℝ) < 1} := by
  intro t ht
  have hmem : (t, x) ∈ normalRegion P := radialConormal_ne_zero P t ht hx
  have hj := (contDiffOn_radialNormalFactor P).contDiffAt
    ((isOpen_normalRegion P).mem_nhds hmem)
  have hs : ContDiffAt ℝ ∞ (fun s : Parameters => (s, x)) t :=
    contDiffAt_id.prodMk contDiffAt_const
  exact (hj.comp t hs).contDiffWithinAt

theorem smoothOn_radialNumerator (n : ℕ) (P : RadialProfiles (n + 1))
    {u v : Ambient (n + 1)}
    (hu : u ∈ (unitBallDomain (n + 1)).boundary)
    (hv : v ∈ (unitBallDomain (n + 1)).boundary) :
    ContDiffOn ℝ ∞ (fun t => radialNumerator n P t u v)
      {t : Parameters | (P.lipSum t : ℝ) < 1} := by
  have hD := (vectorCoordinates (n + 1)).contDiff.comp_contDiffOn
    ((smooth_radialChord P u v).contDiffOn
      (s := {t : Parameters | (P.lipSum t : ℝ) < 1}))
  have hNu := (vectorCoordinates (n + 1)).contDiff.comp_contDiffOn
    (smoothOn_radialNormalExtension_parameter P hu)
  have hNv := (vectorCoordinates (n + 1)).contDiff.comp_contDiffOn
    (smoothOn_radialNormalExtension_parameter P hv)
  exact (((cliffordMulE2 (n + 1)).contDiff.comp_contDiffOn hD).clm_apply hNv).add
    (((cliffordMulE2 (n + 1)).contDiff.comp_contDiffOn hNu).clm_apply hD)

/-- All actual parameter jets of the numerator keep the quadratic
spatial cancellation, on one parameter ball common to every word. -/
theorem local_uniform_radialNumerator_jets (n : ℕ) (P : RadialProfiles (n + 1))
    (t₀ : Parameters) (ht₀ : (P.lipSum t₀ : ℝ) < 1) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ t ∈ ball t₀ ε, (P.lipSum t : ℝ) < 1) ∧
      ∀ w : List (Fin 4), ∃ C : ℝ, 0 ≤ C ∧
        ∀ t ∈ ball t₀ ε, ∀ θ η : unitSphere (n + 1),
          ‖iterDirection coordinateDirection w
            (fun s => radialNumerator n P s θ η) t‖ ≤
              C * ‖(θ : Ambient (n + 1)) - η‖ ^ 2 := by
  obtain ⟨ε, hε, hadm, hest⟩ := exists_uniform_normal_word_estimates P t₀ ht₀
  let Y := unitSphere (n + 1) × unitSphere (n + 1)
  let U : Set Parameters := ball t₀ ε
  let δ : Y → ℝ := fun y => ‖(y.1 : Ambient (n + 1)) - y.2‖
  let N₁ : Y → Parameters → Ambient (n + 1) :=
    fun y t => radialNormalExtension P t y.1
  let N₂ : Y → Parameters → Ambient (n + 1) :=
    fun y t => radialNormalExtension P t y.2
  let c : Y → Parameters → ℝ := fun y t => radialNormalFactor P t y.2
  let D : Y → Parameters → Ambient (n + 1) :=
    fun y t => radialPosition P t y.1 - radialPosition P t y.2
  let R : Y → Parameters → Ambient (n + 1) :=
    fun y t => radialTaylorRemainder P t y.1 y.2
  have hU : IsOpen U := isOpen_ball
  have hclosed : U ⊆ closedBall t₀ ε := ball_subset_closedBall
  have hsub : U ⊆ {t : Parameters | (P.lipSum t : ℝ) < 1} :=
    fun t ht => hadm t (hclosed ht)
  have hθ (θ : unitSphere (n + 1)) :
      (θ : Ambient (n + 1)) ∈ (unitBallDomain (n + 1)).boundary := by
    simp [SmoothDomain.boundary, unitBallDomain, unitBallDefining]
  have hsN₁ : ∀ y, ContDiffOn ℝ ∞ (N₁ y) U :=
    fun y => (smoothOn_radialNormalExtension_parameter P (hθ y.1)).mono hsub
  have hsN₂ : ∀ y, ContDiffOn ℝ ∞ (N₂ y) U :=
    fun y => (smoothOn_radialNormalExtension_parameter P (hθ y.2)).mono hsub
  have hsc : ∀ y, ContDiffOn ℝ ∞ (c y) U :=
    fun y => (smoothOn_radialNormalFactor_parameter P (hθ y.2)).mono hsub
  have hsD : ∀ y, ContDiffOn ℝ ∞ (D y) U :=
    fun y => (smooth_radialChord P y.1 y.2).contDiffOn
  have hsR : ∀ y, ContDiffOn ℝ ∞ (R y) U := by
    intro y
    have he : R y = remainderLinear P y.1 y.2 :=
      funext fun t => (remainderLinear_apply P y.1 y.2 t).symm
    rw [he]
    exact (remainderLinear P y.1 y.2).contDiff.contDiffOn
  have hN₂ : HasWeightedJetBounds U N₂ (fun _ => 1) := by
    intro w
    obtain ⟨B, L, hB, hL, hb, hdiff⟩ := hest w
    refine ⟨B, hB, ?_⟩
    intro t ht y
    simpa only [N₂, normalParameterJet, mul_one] using
      (hb t (hclosed ht) y.2 (hθ y.2)).1
  have hc : HasWeightedJetBounds U c (fun _ => 1) := by
    intro w
    obtain ⟨B, L, hB, hL, hb, hdiff⟩ := hest w
    refine ⟨B, hB, ?_⟩
    intro t ht y
    simpa only [c, normalFactorParameterJet, mul_one] using
      (hb t (hclosed ht) y.2 (hθ y.2)).2
  have hND : HasWeightedJetBounds U (fun y t => N₁ y t - N₂ y t) δ := by
    intro w
    obtain ⟨B, L, hB, hL, hb, hdiff⟩ := hest w
    refine ⟨L, hL, ?_⟩
    intro t ht y
    rw [iterDirection_sub hU (hsN₁ y) (hsN₂ y) w ht]
    exact hdiff t (hclosed ht) y.1 (hθ y.1) y.2 (hθ y.2)
  have hD : HasWeightedJetBounds U D δ := by
    intro w
    refine ⟨max 2 (chordCoefficientBound P),
      (le_trans (by norm_num) (le_max_left _ _)), ?_⟩
    intro t ht y
    exact norm_iterDirection_radialChord_le P w t (hsub ht) y.1 y.2
  let T : ℝ := ‖t₀‖ + ε
  have htT : ∀ t ∈ U, ‖t‖ ≤ T := by
    intro t ht
    have hd : ‖t - t₀‖ ≤ ε := by
      simpa only [mem_closedBall, dist_eq_norm] using hclosed ht
    have htriangle : ‖t‖ ≤ ‖t - t₀‖ + ‖t₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (t - t₀) t₀
    dsimp [T]
    linarith
  have hR : HasWeightedJetBounds U R (fun y => δ y ^ 2) := by
    intro w
    refine ⟨max T 1 * remainderBound P,
      mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (remainderBound_nonneg P), ?_⟩
    intro t ht y
    exact norm_iterDirection_radialTaylorRemainder_le P w t y.1 y.2 (htT t ht)
  have hδ : HasWeightedJetBounds U (fun (y : Y) (_ : Parameters) => δ y ^ 2)
      (fun y => δ y ^ 2) := by
    apply hasWeightedJetBounds_parameter_const _ zero_le_one
    intro y
    rw [Real.norm_of_nonneg (sq_nonneg _), one_mul]
  have hδs : ∀ y : Y, ContDiffOn ℝ ∞ (fun _ : Parameters => δ y ^ 2) U :=
    fun _ => contDiffOn_const
  have hcδ : HasWeightedJetBounds U (fun y t => c y t * δ y ^ 2)
      (fun y => δ y ^ 2) := by
    simpa only [one_mul] using hc.mul hδ hU hsc hδs (fun _ => zero_le_one)
  let e : EuclideanSpace ℝ (Finset (Fin (n + 1))) := cliffordEuclideanCoord (n + 1) 1
  let F₁ : Y → Parameters → EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
    fun y t => (c y t * δ y ^ 2) • e
  let F₂ : Y → Parameters → EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
    fun y t => (2 * inner ℝ (R y t) (N₂ y t)) • e
  let F₃ : Y → Parameters → EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
    fun y t => cliffordMulE2 (n + 1)
      (vectorCoordinates (n + 1) (N₁ y t - N₂ y t)) (vectorCoordinates (n + 1) (D y t))
  have hsF₁ : ∀ y, ContDiffOn ℝ ∞ (F₁ y) U :=
    fun y => ((hsc y).mul contDiffOn_const).smul contDiffOn_const
  have hsF₂ : ∀ y, ContDiffOn ℝ ∞ (F₂ y) U :=
    fun y => (contDiffOn_const.mul ((hsR y).inner ℝ (hsN₂ y))).smul contDiffOn_const
  have hF₁ : HasWeightedJetBounds U F₁ (fun y => δ y ^ 2) := by
    simpa only [F₁, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] using
      hcδ.clm hU (fun y => (hsc y).mul contDiffOn_const)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight e)
  have hInner : HasWeightedJetBounds U (fun y t => inner ℝ (R y t) (N₂ y t))
      (fun y => δ y ^ 2) := by
    have h := hR.bilinear hN₂ hU hsR hsN₂ (fun y => sq_nonneg (δ y)) (innerSL ℝ)
    simp only [mul_one] at h
    apply h.congr hU
    intro y t ht
    rfl
  have hF₂ : HasWeightedJetBounds U F₂ (fun y => δ y ^ 2) := by
    simpa only [F₂, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul] using
      hInner.clm hU (fun y => (hsR y).inner ℝ (hsN₂ y))
        (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).smulRight e)
  have hsND : ∀ y, ContDiffOn ℝ ∞ (fun t => N₁ y t - N₂ y t) U :=
    fun y => (hsN₁ y).sub (hsN₂ y)
  have hsNDc : ∀ y, ContDiffOn ℝ ∞
      (fun t => vectorCoordinates (n + 1) (N₁ y t - N₂ y t)) U :=
    fun y => (vectorCoordinates (n + 1)).contDiff.comp_contDiffOn (hsND y)
  have hsDc : ∀ y, ContDiffOn ℝ ∞
      (fun t => vectorCoordinates (n + 1) (D y t)) U :=
    fun y => (vectorCoordinates (n + 1)).contDiff.comp_contDiffOn (hsD y)
  have hsF₃ : ∀ y, ContDiffOn ℝ ∞ (F₃ y) U :=
    fun y => ((cliffordMulE2 (n + 1)).contDiff.comp_contDiffOn (hsNDc y)).clm_apply (hsDc y)
  have hF₃ : HasWeightedJetBounds U F₃ (fun y => δ y ^ 2) := by
    have h := (hND.clm hU hsND (vectorCoordinates (n + 1))).bilinear
      (hD.clm hU hsD (vectorCoordinates (n + 1))) hU hsNDc hsDc
      (fun y => norm_nonneg ((y.1 : Ambient (n + 1)) - y.2)) (cliffordMulE2 (n + 1))
    simpa only [F₃, pow_two] using h
  have hsum := (hF₁.sub hF₂ hU hsF₁ hsF₂).add hF₃ hU
    (fun y => (hsF₁ y).sub (hsF₂ y)) hsF₃
  have hnum : HasWeightedJetBounds U
      (fun (y : Y) t => radialNumerator n P t y.1 y.2) (fun y => δ y ^ 2) := by
    apply hsum.congr hU
    intro y t ht
    exact (radialNumerator_decomposition n P t (hθ y.1) (hθ y.2)).symm
  refine ⟨ε, hε, fun t ht => hsub ht, ?_⟩
  intro w
  obtain ⟨C, hC, hb⟩ := hnum w
  exact ⟨C, hC, fun t ht θ η => hb t ht (θ, η)⟩

end CliffordAnalysis.SzegoDiagonals.ExistingUniformNumerator
