/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Spherical.MonogenicFunkHecke
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import CliffordAnalysis.Hardy.GenPowerPlaneWaveConstants

/-!
# The Funk–Hecke formula for integrable profiles

[DSS92, III.4.3, (4.8)–(4.9), p. 341] defines the plane-wave integrals `C_α(Pₖ)`, `S_α(Pₖ)` for
`Re α > −1` and evaluates them on `x₀ = 0` by the Funk–Hecke theorem; for `−1 < α ≤ 0` the profile
`t ↦ t^α` is integrable against the image measure but not continuous, while the library's
Funk–Hecke formula (`Spherical/FunkHecke.lean`, `Spherical/FunkHeckeContinuous.lean`) is for
continuous profiles. Here:

* `integral_comp_inner_mul_sphericalHarmonic_of_integrable` — **Funk–Hecke for `F` measurable with
  `F(⟨·, η⟩)` integrable**: `∫ F(⟨ω, η⟩) Y(ω) dσ(ω) = λ_k(F) Y(η)`, `Y ∈ H_k`, by approximating
  `F` in `L¹` of the image measure by bounded continuous functions
  (`Integrable.exists_boundedContinuous_integral_sub_le`), both sides being `L¹`-continuous, the
  constant through `λ_k(F) = ∫ F(⟨ω, η⟩) Z_k(ω, η) dσ(ω)/Z_k(η, η)` (`funkHeckeCoefficient_eq`);
  its Clifford-valued forms for harmonics, spherical monogenics and their position images;
* `integrable_abs_inner_rpow` — `|⟨·, η⟩|^α` is integrable on the sphere for `α > −1`, `n ≥ 2`,
  its integral being a positive Beta value through the image measure;
* `sphereIntegral_planeWave_cpow_mul_sphereRestrict_of_neg_one_lt` — **(4.9) for `α > −1`**:
  `∫ ψ_ω(⟨x, ω⟩^α) P_k(ω) dσ(ω) = r^α (λ_k(Re t^α) P_k(ξ) − λ_{k+1}(Im t^α) ξ P_k(ξ))`, `x = r ξ`,
  the source's range; `Hardy/GenPowerPlaneWave.lean` has `α > 0`.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Set

namespace CliffordAnalysis

variable {n : ℕ}

/-- A continuous real function on the sphere is bounded. -/
theorem exists_abs_le_of_continuous_unitSphere {Y : unitSphere n → ℝ} (hY : Continuous Y) :
    ∃ M, ∀ ω, |Y ω| ≤ M := by
  have : CompactSpace (unitSphere n) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hY.continuousOn
  exact ⟨M, fun ω => by simpa [Real.norm_eq_abs] using hM ω (mem_univ ω)⟩

/-- **The Funk–Hecke formula for integrable `F`**: for `F` measurable with `F(⟨·, η⟩)` integrable on
the sphere and `Y ∈ H_k`, `∫ F(⟨ω, η⟩) Y(ω) dσ(ω) = λ_k(F) Y(η)`; by approximation in `L¹` of the
image measure from the continuous case. No hypothesis on `n`. -/
theorem integral_comp_inner_mul_sphericalHarmonic_of_integrable {F : ℝ → ℝ} (hFm : Measurable F)
    {η : unitSphere n}
    (hFi : Integrable (fun ω : unitSphere n => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η))
      (sphereMeasure n))
    {k : ℕ} {Y : unitSphere n → ℝ} (hY : Y ∈ sphericalHarmonicSubmodule n k) :
    ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) * Y ω ∂sphereMeasure n =
      funkHeckeCoefficient n k F * Y η := by
  set φ : unitSphere n → ℝ := fun ω => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η with hφdef
  have hφc : Continuous φ := continuous_subtype_val.inner continuous_const
  have hFμ : Integrable F ((sphereMeasure n).map φ) :=
    (integrable_map_measure hFm.aestronglyMeasurable hφc.measurable.aemeasurable).2 hFi
  obtain ⟨MY, hMY⟩ := exists_abs_le_of_continuous_unitSphere
    (continuous_of_mem_sphericalHarmonicSubmodule hY)
  obtain ⟨MZ, hMZ⟩ := exists_abs_le_of_continuous_unitSphere (continuous_zonalKernel_left k η)
  set Zη := zonalKernel n k η η
  set C : ℝ := |MY| + |MZ| * |Y η| * |Zη⁻¹| + 1 with hC
  have hCpos : 0 < C := by positivity
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨g, hg, -⟩ := hFμ.exists_boundedContinuous_integral_sub_le (div_pos hε hCpos)
  have : CompactSpace (unitSphere n) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hgc : Continuous fun ω => (g : ℝ → ℝ) (φ ω) := g.continuous.comp hφc
  have hgm : Integrable (fun ω => (g : ℝ → ℝ) (φ ω)) (sphereMeasure n) :=
    hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the `L¹` distance on the sphere
  have hd : ∫ ω, |F (φ ω) - (g : ℝ → ℝ) (φ ω)| ∂sphereMeasure n ≤ ε / C := by
    have hm := integral_map (μ := sphereMeasure n) hφc.measurable.aemeasurable
      (f := fun x => ‖F x - (g : ℝ → ℝ) x‖)
      (hFm.sub g.continuous.measurable).norm.aestronglyMeasurable
    rw [hm] at hg
    simpa [Real.norm_eq_abs] using hg
  have hdi : Integrable (fun ω => F (φ ω) - (g : ℝ → ℝ) (φ ω)) (sphereMeasure n) := hFi.sub hgm
  -- the continuous case
  have hG := integral_comp_inner_mul_sphericalHarmonic g.continuous hY η
  -- the two errors
  have hYm : Integrable (fun ω => (F (φ ω) - (g : ℝ → ℝ) (φ ω)) * Y ω) (sphereMeasure n) :=
    hdi.mul_bdd (continuous_of_mem_sphericalHarmonicSubmodule hY).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hMY ω)
  have hZm : Integrable (fun ω => (F (φ ω) - (g : ℝ → ℝ) (φ ω)) * zonalKernel n k ω η)
      (sphereMeasure n) :=
    hdi.mul_bdd (continuous_zonalKernel_left k η).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hMZ ω)
  have he1 : |∫ ω, (F (φ ω) - (g : ℝ → ℝ) (φ ω)) * Y ω ∂sphereMeasure n| ≤ |MY| * (ε / C) := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω, |(F (φ ω) - (g : ℝ → ℝ) (φ ω)) * Y ω| ∂sphereMeasure n
        ≤ ∫ ω, |MY| * |F (φ ω) - (g : ℝ → ℝ) (φ ω)| ∂sphereMeasure n := by
          refine integral_mono hYm.abs (hdi.abs.const_mul _) fun ω => ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hMY ω).trans (le_abs_self _)) (abs_nonneg _)
      _ = |MY| * ∫ ω, |F (φ ω) - (g : ℝ → ℝ) (φ ω)| ∂sphereMeasure n := integral_const_mul _ _
      _ ≤ |MY| * (ε / C) := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  have he2 : |∫ ω, (F (φ ω) - (g : ℝ → ℝ) (φ ω)) * zonalKernel n k ω η ∂sphereMeasure n| ≤
      |MZ| * (ε / C) := by
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω, |(F (φ ω) - (g : ℝ → ℝ) (φ ω)) * zonalKernel n k ω η| ∂sphereMeasure n
        ≤ ∫ ω, |MZ| * |F (φ ω) - (g : ℝ → ℝ) (φ ω)| ∂sphereMeasure n := by
          refine integral_mono hZm.abs (hdi.abs.const_mul _) fun ω => ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hMZ ω).trans (le_abs_self _)) (abs_nonneg _)
      _ = |MZ| * ∫ ω, |F (φ ω) - (g : ℝ → ℝ) (φ ω)| ∂sphereMeasure n := integral_const_mul _ _
      _ ≤ |MZ| * (ε / C) := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  -- the Funk–Hecke constants through one integral
  have hlam : funkHeckeCoefficient n k F - funkHeckeCoefficient n k g =
      (∫ ω, (F (φ ω) - (g : ℝ → ℝ) (φ ω)) * zonalKernel n k ω η ∂sphereMeasure n) * Zη⁻¹ := by
    rw [funkHeckeCoefficient_eq k F η, funkHeckeCoefficient_eq k g η, div_eq_mul_inv,
      div_eq_mul_inv, ← sub_mul]
    congr 1
    rw [← integral_sub]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only [φ]; ring)
    · exact hFi.mul_bdd (continuous_zonalKernel_left k η).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hMZ ω)
    · exact hgm.mul_bdd (continuous_zonalKernel_left k η).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hMZ ω)
  have hL : ∫ ω, F (φ ω) * Y ω ∂sphereMeasure n - ∫ ω, (g : ℝ → ℝ) (φ ω) * Y ω ∂sphereMeasure n =
      ∫ ω, (F (φ ω) - (g : ℝ → ℝ) (φ ω)) * Y ω ∂sphereMeasure n := by
    rw [← integral_sub]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by ring)
    · exact hFi.mul_bdd (continuous_of_mem_sphericalHarmonicSubmodule hY).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hMY ω)
    · exact hgm.mul_bdd (continuous_of_mem_sphericalHarmonicSubmodule hY).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hMY ω)
  rw [Real.dist_eq]
  have hsplit : ∫ ω, F (φ ω) * Y ω ∂sphereMeasure n - funkHeckeCoefficient n k F * Y η =
      (∫ ω, (F (φ ω) - (g : ℝ → ℝ) (φ ω)) * Y ω ∂sphereMeasure n) -
        (funkHeckeCoefficient n k F - funkHeckeCoefficient n k g) * Y η := by
    rw [← hL]
    simp only [φ] at hG ⊢
    rw [hG]
    ring
  rw [hsplit, hlam]
  calc |(∫ ω, (F (φ ω) - (g : ℝ → ℝ) (φ ω)) * Y ω ∂sphereMeasure n) -
        (∫ ω, (F (φ ω) - (g : ℝ → ℝ) (φ ω)) * zonalKernel n k ω η ∂sphereMeasure n) * Zη⁻¹ * Y η|
      ≤ |MY| * (ε / C) + |MZ| * (ε / C) * |Zη⁻¹| * |Y η| := by
        refine (abs_sub _ _).trans (add_le_add he1 ?_)
        rw [abs_mul, abs_mul]
        gcongr
    _ = (|MY| + |MZ| * |Y η| * |Zη⁻¹|) * (ε / C) := by ring
    _ ≤ C * (ε / C) := by
        gcongr
        rw [hC]; linarith
    _ = ε := by field_simp

/-- **Funk–Hecke for Clifford-valued harmonics, `F` integrable**: for `H` homogeneous harmonic of
degree `k`, `∫ F(⟨ω, η⟩) H(ω) dσ(ω) = λ_k(F) H(η)`, coordinatewise. -/
theorem sphereIntegral_comp_inner_smul_sphereRestrict_of_integrable {F : ℝ → ℝ}
    (hFm : Measurable F) {η : unitSphere n}
    (hFi : Integrable (fun ω : unitSphere n => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η))
      (sphereMeasure n))
    {k : ℕ} {H : CliffordPolynomial n} (hH : H ∈ homogeneousHarmonicSubmodule n k) :
    sphereIntegral (fun ω => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • sphereRestrict n H ω) =
      funkHeckeCoefficient n k F • sphereRestrict n H η := by
  obtain ⟨hHh, hHΔ⟩ := (mem_homogeneousHarmonicSubmodule H).1 hH
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral, map_smul]
  funext s
  have hmem : scalarSphereRestrict n (cliffordPolynomialCoordinate n H s) ∈
      sphericalHarmonicSubmodule n k :=
    ⟨_, (mem_scalarHarmonicSubmodule _).2 ⟨isHomogeneous_cliffordPolynomialCoordinate hHh s,
      PolynomialHarmonic.scalarHarmonic_cliffordPolynomialCoordinate hHΔ s⟩, rfl⟩
  have hc := continuous_sphereCoordinates_sphereRestrict H
  obtain ⟨M, hM⟩ : ∃ M, ∀ ω, ‖sphereCoordinates (sphereRestrict n H) ω‖ ≤ M := by
    have : CompactSpace (unitSphere n) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨M, fun ω => hM ω (mem_univ ω)⟩
  have hint : Integrable (sphereCoordinates
      (fun ω => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • sphereRestrict n H ω))
      (sphereMeasure n) := by
    have h : sphereCoordinates (fun ω => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
        sphereRestrict n H ω) = fun ω : unitSphere n =>
          F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
          sphereCoordinates (sphereRestrict n H) ω := by
      funext ω; simp [sphereCoordinates_apply]
    rw [h]
    exact hFi.smul_bdd M hc.aestronglyMeasurable (Filter.Eventually.of_forall hM)
  have hs :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s).integral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply] at hs
  rw [← hs]
  simp only [sphereCoordinates_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    euclideanCliffordCoordinateEquiv_sphereRestrict]
  exact integral_comp_inner_mul_sphericalHarmonic_of_integrable hFm hFi hmem

/-- **Funk–Hecke for spherical monogenics, `F` integrable** [DSS92, III.4, (4.4), p. 338]. -/
theorem sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic_of_integrable {F : ℝ → ℝ}
    (hFm : Measurable F) {η : unitSphere n}
    (hFi : Integrable (fun ω : unitSphere n => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η))
      (sphereMeasure n))
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    sphereIntegral (fun ω => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • sphereRestrict n M ω) =
      funkHeckeCoefficient n k F • sphereRestrict n M η :=
  sphereIntegral_comp_inner_smul_sphereRestrict_of_integrable hFm hFi
    ((mem_homogeneousHarmonicSubmodule M).2
      ⟨((mem_homogeneousMonogenicSubmodule M).1 hM).1, homogeneousMonogenic_harmonic ⟨M, hM⟩⟩)

/-- **Funk–Hecke for the position images of spherical monogenics, `F` integrable** [DSS92, III.4,
(4.4), p. 338]: `∫ F(⟨ω, η⟩) ω M(ω) dσ(ω) = λ_{k+1}(F) η M(η)`. -/
theorem sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic_of_integrable
    {F : ℝ → ℝ} (hFm : Measurable F) {η : unitSphere n}
    (hFi : Integrable (fun ω : unitSphere n => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η))
      (sphereMeasure n))
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    sphereIntegral (fun ω : unitSphere n => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
          sphereRestrict n M ω)) =
      funkHeckeCoefficient n (k + 1) F •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) *
          sphereRestrict n M η) := by
  have hpos : ∀ ω : unitSphere n, sphereRestrict n (polynomialPosition M) ω =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
        sphereRestrict n M ω := fun ω => by
    simp only [sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition, smoothPosition]
  have hH : polynomialPosition M ∈ homogeneousHarmonicSubmodule n (k + 1) :=
    (mem_homogeneousHarmonicSubmodule _).2
      ⟨polynomialPosition_mem_homogeneous ((mem_homogeneousMonogenicSubmodule M).1 hM).1,
        polynomialPosition_of_homogeneous_monogenic_harmonic hM⟩
  simp_rw [← hpos]
  exact sphereIntegral_comp_inner_smul_sphereRestrict_of_integrable hFm hFi hH

/-! ## `|⟨·, η⟩|^α` is integrable for `α > −1` -/

/-- `u ↦ u^β (1 − u²)^γ` is integrable on `[0, 1]` for `β, γ > −1`: its integral is a positive
Beta value. -/
theorem intervalIntegrable_rpow_mul_one_sub_sq_rpow {β γ : ℝ} (hβ : -1 < β) (hγ : -1 < γ) :
    IntervalIntegrable (fun u : ℝ => u ^ β * (1 - u ^ 2) ^ γ) volume 0 1 := by
  refine intervalIntegral.intervalIntegrable_of_integral_ne_zero ?_
  rw [integral_rpow_mul_one_sub_sq_rpow hβ hγ]
  have h1 : 0 < (β + 1) / 2 := by linarith
  have h2 : 0 < γ + 1 := by linarith
  have := Real.Gamma_pos_of_pos h1
  have := Real.Gamma_pos_of_pos h2
  have := Real.Gamma_pos_of_pos (by linarith : 0 < (β + 1) / 2 + γ + 1)
  positivity

/-- **`ω ↦ |⟨ω, η⟩|^α` is integrable on the sphere** for `α > −1`, `n ≥ 2`. -/
theorem integrable_abs_inner_rpow (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) (η : unitSphere n) :
    Integrable (fun ω : unitSphere n => |inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η| ^ α)
      (sphereMeasure n) := by
  set γ : ℝ := ((n : ℝ) - 3) / 2
  have hγ : -1 < γ := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [γ]; linarith
  set f : ℝ → ℝ := fun t => |t| ^ α * (1 - t ^ 2) ^ γ
  have h01 : IntervalIntegrable f volume 0 1 := by
    refine (intervalIntegrable_congr fun u hu => ?_).1
      (intervalIntegrable_rpow_mul_one_sub_sq_rpow hα hγ)
    rw [uIoc_of_le zero_le_one] at hu
    simp only [f, abs_of_pos hu.1]
  have hm10 : IntervalIntegrable f volume (-1) 0 := by
    have := (IntervalIntegrable.iff_comp_neg).1 h01
    simp only [neg_zero] at this
    refine (intervalIntegrable_congr fun u _ => ?_).1 this.symm
    simp [f, abs_neg]
  have hpos01 : 0 < ∫ u in (0 : ℝ)..1, f u := by
    rw [intervalIntegral.integral_congr (g := fun u => u ^ α * (1 - u ^ 2) ^ γ) fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      simp only [f, abs_of_nonneg hu.1], integral_rpow_mul_one_sub_sq_rpow hα hγ]
    have := Real.Gamma_pos_of_pos (by linarith : 0 < (α + 1) / 2)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < γ + 1)
    have := Real.Gamma_pos_of_pos (by linarith : 0 < (α + 1) / 2 + γ + 1)
    positivity
  have hnn : 0 ≤ ∫ u in (-1 : ℝ)..0, f u :=
    intervalIntegral.integral_nonneg (by norm_num) fun u hu => by
      have : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      positivity
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_comp_inner_eq_intervalIntegral_of_aestronglyMeasurable hn
    (continuous_abs.measurable.pow_const α).aestronglyMeasurable η,
    ← intervalIntegral.integral_add_adjacent_intervals hm10 h01]
  have hσ := sphereMeasure_real_univ_pos (n := n - 1) (by omega)
  exact (mul_pos hσ (by linarith)).ne'

/-! ## Plane waves -/

/-- **Plane-wave integrals against spherical monogenics, the profile integrable**: the Funk–Hecke
reduction `∫ ψ_ω(f(r ⟨ξ, ω⟩ + i x₀)) P_k(ω) dσ(ω) = λ_k(f₁) P_k(ξ) − λ_{k+1}(f₂) ξ P_k(ξ)` of
`CKSmooth/PlaneWaveFunkHecke.lean` for `f₁ + i f₂ = f(r · + i x₀)` measurable with `f₁(⟨·, ξ⟩)`,
`f₂(⟨·, ξ⟩)` integrable. -/
theorem sphereIntegral_planeWave_mul_sphereRestrict_of_integrable {f : ℂ → ℂ} {x₀ r : ℝ}
    {η : unitSphere n}
    (hm₁ : Measurable fun t : ℝ => (f ((r * t : ℝ) + x₀ * Complex.I)).re)
    (hm₂ : Measurable fun t : ℝ => (f ((r * t : ℝ) + x₀ * Complex.I)).im)
    (hi₁ : Integrable (fun ω : unitSphere n =>
      (f ((r * inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η : ℝ) + x₀ * Complex.I)).re)
      (sphereMeasure n))
    (hi₂ : Integrable (fun ω : unitSphere n =>
      (f ((r * inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η : ℝ) + x₀ * Complex.I)).im)
      (sphereMeasure n))
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    sphereIntegral (fun ω =>
        planeWaveHom ω (f (planeWaveCoord ω (x₀, r • euclideanSpaceEquiv n η))) *
          sphereRestrict n M ω) =
      funkHeckeCoefficient n k (fun t => (f ((r * t : ℝ) + x₀ * Complex.I)).re) •
          sphereRestrict n M η -
        funkHeckeCoefficient n (k + 1) (fun t => (f ((r * t : ℝ) + x₀ * Complex.I)).im) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) *
            sphereRestrict n M η) := by
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : ℝ → ℝ, F₁ = fun t => (f ((r * t : ℝ) + x₀ * Complex.I)).re := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F₂ : ℝ → ℝ, F₂ = fun t => (f ((r * t : ℝ) + x₀ * Complex.I)).im := ⟨_, rfl⟩
  have hsplit : ∀ ω : unitSphere n,
      planeWaveHom ω (f (planeWaveCoord ω (x₀, r • euclideanSpaceEquiv n η))) *
          sphereRestrict n M ω =
        F₁ (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • sphereRestrict n M ω -
          F₂ (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
              sphereRestrict n M ω) := fun ω => by
    rw [planeWaveCoord_smul, planeWaveHom_apply, hF₁, hF₂, sub_mul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc]
  have hpos : ∀ ω : unitSphere n,
      CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
        sphereRestrict n M ω = sphereRestrict n (polynomialPosition M) ω := fun ω => by
    simp only [sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition, smoothPosition]
  have hbdd : ∀ P : CliffordPolynomial n,
      ∃ C, ∀ ω, ‖sphereCoordinates (sphereRestrict n P) ω‖ ≤ C :=
    fun P => by
      have : CompactSpace (unitSphere n) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
        (continuous_sphereCoordinates_sphereRestrict P).continuousOn
      exact ⟨C, fun ω => hC ω (mem_univ ω)⟩
  have hint : ∀ (F : ℝ → ℝ) (P : CliffordPolynomial n),
      Integrable (fun ω : unitSphere n => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η))
        (sphereMeasure n) →
      Integrable (sphereCoordinates fun ω =>
        F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • sphereRestrict n P ω) (sphereMeasure n) :=
    fun F P hF => by
      obtain ⟨C, hC⟩ := hbdd P
      have h : sphereCoordinates (fun ω => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
          sphereRestrict n P ω) = fun ω : unitSphere n =>
            F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
              sphereCoordinates (sphereRestrict n P) ω := by
        funext ω; simp [sphereCoordinates_apply]
      rw [h]
      exact hF.smul_bdd C (continuous_sphereCoordinates_sphereRestrict P).aestronglyMeasurable
        (Filter.Eventually.of_forall hC)
  have hi₁' : Integrable (fun ω : unitSphere n => F₁ (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η))
      (sphereMeasure n) := by rw [hF₁]; exact hi₁
  have hi₂' : Integrable (fun ω : unitSphere n => F₂ (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η))
      (sphereMeasure n) := by rw [hF₂]; exact hi₂
  have hm₁' : Measurable F₁ := by rw [hF₁]; exact hm₁
  have hm₂' : Measurable F₂ := by rw [hF₂]; exact hm₂
  simp_rw [hsplit]
  rw [sphereIntegral_sub,
    sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic_of_integrable hm₁' hi₁' hM,
    sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic_of_integrable hm₂' hi₂' hM,
    hF₁, hF₂]
  · exact hint F₁ M hi₁'
  · simp_rw [hpos]
    exact hint F₂ _ hi₂'

/-- **The generalized power plane-wave integrals on `x₀ = 0`, `α > −1`** [DSS92, III.4.3,
(4.8)–(4.9), p. 341], `n ≥ 2`: for `P_k ∈ M_k` and `x = r ξ`, `r > 0`,
`∫ ψ_ω(⟨x, ω⟩^α) P_k(ω) dσ(ω) = r^α (λ_k(Re t^α) P_k(ξ) − λ_{k+1}(Im t^α) ξ P_k(ξ))`,
the source's range `Re α > −1`; the profile `t^α` is integrable but, for `α ≤ 0`, not continuous. -/
theorem sphereIntegral_planeWave_cpow_mul_sphereRestrict_of_neg_one_lt (hn : 2 ≤ n) {α : ℝ}
    (hα : -1 < α) {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k)
    {r : ℝ} (hr : 0 < r) (η : unitSphere n) :
    sphereIntegral (fun ω =>
        planeWaveHom ω (planeWaveCoord ω (0, r • euclideanSpaceEquiv n η) ^ (α : ℂ)) *
          sphereRestrict n M ω) =
      r ^ α • (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) • sphereRestrict n M η -
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) *
            sphereRestrict n M η)) := by
  have hpow : ∀ t : ℝ, ((r * t : ℝ) + (0 : ℝ) * Complex.I : ℂ) ^ (α : ℂ) =
      ((r ^ α : ℝ) : ℂ) * (t : ℂ) ^ (α : ℂ) := fun t => by
    rw [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_mul, ofReal_mul_cpow hr,
      Complex.ofReal_cpow hr.le]
  have hmeas : Measurable fun t : ℝ => ((r * t : ℝ) + (0 : ℝ) * Complex.I : ℂ) ^ (α : ℂ) := by
    simp only [hpow]
    exact measurable_const.mul (Complex.measurable_ofReal.pow_const _)
  have hbound : ∀ t : ℝ, ‖((r * t : ℝ) + (0 : ℝ) * Complex.I : ℂ) ^ (α : ℂ)‖ ≤ r ^ α * |t| ^ α :=
    fun t => by
      rw [hpow, norm_mul, Complex.norm_cpow_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hr.le α), Real.norm_eq_abs]
  have hdom := (integrable_abs_inner_rpow hn hα η).const_mul (r ^ α)
  have hcm : Continuous fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :=
    continuous_subtype_val.inner continuous_const
  have hi : ∀ g : ℂ → ℝ, Measurable g → (∀ z, |g z| ≤ ‖z‖) →
      Integrable (fun ω : unitSphere n => g (((r * inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η : ℝ) +
        (0 : ℝ) * Complex.I : ℂ) ^ (α : ℂ))) (sphereMeasure n) := fun g hg hgz =>
    hdom.mono' ((hg.comp (hmeas.comp hcm.measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact (hgz _).trans (hbound _))
  rw [sphereIntegral_planeWave_mul_sphereRestrict_of_integrable (f := fun z => z ^ (α : ℂ))
    (Complex.measurable_re.comp hmeas) (Complex.measurable_im.comp hmeas)
    (hi _ Complex.measurable_re fun z => Complex.abs_re_le_norm z)
    (hi _ Complex.measurable_im fun z => Complex.abs_im_le_norm z) hM]
  simp only [hpow, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  rw [funkHeckeCoefficient_const_mul, funkHeckeCoefficient_const_mul, smul_sub, smul_smul,
    smul_smul]

end CliffordAnalysis
