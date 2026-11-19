/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Polar
public import ClassicalAnalysis.PotentialTheory.BallAverage

/-!
# Lebesgue points on the sphere

[BVA89, Theorem 2.7, p. 181]: for `F` integrable on `S^{m−1}`, almost every point `ξ` is a
Lebesgue point: the averages of `|F(η) − F(ξ)|` over the caps `|η − ξ| < δ` tend to `0` as
`δ → 0` (`ae_tendsto_sphere_ball_average`).

## The argument

* On closed caps: `σ`, pushed to `ℝᵐ` by the inclusion, is a finite measure on a space with the
  Besicovitch covering property, so Lebesgue's differentiation theorem holds along closed balls
  (`Besicovitch.vitaliFamily`); the closed balls of `ℝᵐ` cut the sphere in its closed caps
  (`ae_tendsto_sphere_closedBall_average`).
* On open caps: an open ball is the increasing union of closed balls of smaller radii
  (`ClassicalAnalysis.tendsto_ball_average_of_closedBall`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-- **Lebesgue's differentiation theorem on the sphere, along closed caps**: for `F` integrable on
`S^{m−1}`, for `σ`-a.e. `ξ` the averages of `|F(η) − F(ξ)|` over the closed caps `|η − ξ| ≤ r`
tend to `0` as `r → 0⁺`. -/
theorem ae_tendsto_sphere_closedBall_average {E : Type*} [NormedAddCommGroup E]
    {F : unitSphere m → E} (hF : Integrable F (sphereMeasure m)) :
    ∀ᵐ ξ ∂sphereMeasure m, Tendsto (fun r => ((sphereMeasure m).real (closedBall ξ r))⁻¹ *
      ∫ η in closedBall ξ r, ‖F η - F ξ‖ ∂sphereMeasure m) (𝓝[>] 0) (𝓝 0) := by
  set σ := sphereMeasure m
  have he : MeasurableEmbedding ((↑) : unitSphere m → 𝔼) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  set μ : Measure 𝔼 := σ.map (↑)
  set G : 𝔼 → E := Function.extend ((↑) : unitSphere m → 𝔼) F 0
  have hG : ∀ η : unitSphere m, G η = F η := fun η =>
    Subtype.val_injective.extend_apply F 0 η
  have hGi : Integrable G μ := by
    rw [he.integrable_map_iff]
    exact hF.congr (ae_of_all _ fun η => (hG η).symm)
  have hleb := (Besicovitch.vitaliFamily μ).ae_tendsto_average_norm_sub hGi.locallyIntegrable
  have hpull := ae_of_ae_map he.measurable.aemeasurable hleb
  filter_upwards [hpull] with ξ hξ
  have h := hξ.comp (Besicovitch.tendsto_filterAt μ (ξ : 𝔼))
  refine h.congr fun r => ?_
  have hpre : ((↑) : unitSphere m → 𝔼) ⁻¹' closedBall (ξ : 𝔼) r = closedBall ξ r := by
    ext η
    simp [Subtype.dist_eq]
  simp only [Function.comp_apply, setAverage_eq, smul_eq_mul]
  rw [measureReal_def, Measure.map_apply he.measurable isClosed_closedBall.measurableSet, hpre,
    ← measureReal_def, he.setIntegral_map, hpre]
  simp only [hG]

/-- **[BVA89, Theorem 2.7], p. 181**: for `F` integrable on `S^{m−1}`, almost every point of
`S^{m−1}` is a Lebesgue point: the averages of `|F(η) − F(ξ)|` over the caps `|η − ξ| < δ` tend to
`0` as `δ → 0⁺`. -/
theorem ae_tendsto_sphere_ball_average {E : Type*} [NormedAddCommGroup E]
    {F : unitSphere m → E} (hF : Integrable F (sphereMeasure m)) :
    ∀ᵐ ξ ∂sphereMeasure m, Tendsto (fun r => ((sphereMeasure m).real (ball ξ r))⁻¹ *
      ∫ η in ball ξ r, ‖F η - F ξ‖ ∂sphereMeasure m) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_sphere_closedBall_average hF] with ξ hξ
  exact tendsto_ball_average_of_closedBall (fun _ => norm_nonneg _)
    ((hF.sub (integrable_const _)).norm) hξ

local notation "𝔢" => euclideanSpaceEquiv

/-- **[BVA89, Theorem 2.7], p. 181**, in coordinates: for `F` with integrable coordinates on
`S^{m−1}`, almost every `ξ` is a Lebesgue point for the caps `|η − ξ| < δ` read in
`EuclideanPoint m`. -/
theorem ae_tendsto_sphere_euclideanNorm_average {E : Type*} [NormedAddCommGroup E]
    {F : unitSphere m → E} (hF : Integrable F (sphereMeasure m)) :
    ∀ᵐ ξ : unitSphere m ∂sphereMeasure m, Tendsto (fun δ : ℝ =>
      ((sphereMeasure m).real {η : unitSphere m | euclideanNorm (𝔢 m η - 𝔢 m ξ) < δ})⁻¹ *
        ∫ η in {η : unitSphere m | euclideanNorm (𝔢 m η - 𝔢 m ξ) < δ}, ‖F η - F ξ‖
          ∂sphereMeasure m) (𝓝[>] 0) (𝓝 0) := by
  have hset : ∀ (ξ : unitSphere m) (δ : ℝ),
      {η : unitSphere m | euclideanNorm (𝔢 m η - 𝔢 m ξ) < δ} = ball ξ δ := fun ξ δ => by
    ext η
    simp only [mem_ofPred_eq, mem_ball, Subtype.dist_eq, dist_eq_norm, ← map_sub,
      euclideanNorm_euclideanSpaceEquiv]
  simp only [hset]
  exact ae_tendsto_sphere_ball_average hF

end CliffordAnalysis
