/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.ExponentialCaps
public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.StrictConvexity

@[expose] public section

/-!
# Actual kernel symmetry and common normalization for exponential caps

The common normalizing mass follows from the already proved surface
measure invariance of the round ball and an isometric reflection taking
one unit vector to another. The genuine Hardy-kernel reflection argument
applies to the exponential family. These conclusions require no
assumption about its amplitude derivatives or their signs.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperExponentialSymmetry

open ExistingRadialFamily ExistingCenters ExistingSphereTransport ExistingPaperExponentialCaps
open ExistingLibrary ExistingClifford CapCoefficient
open ExistingPaperSurfaceSymmetry ExistingPaperReflectionNormals ExistingPaperHardyReflection
open ExistingPaperReflectionSigns ExistingPaperSymmetryConclusion ExistingPaperDiagonalForm
open ExistingPaperQuantitative ExistingLowerBound ExistingPaperEqualAmplitude
open ExistingPaperConvexity ExistingRadialJacobian ExistingNormalization
open ReproducingDifferentiation

variable {m : ℕ}

/-- The actual spherical normalization is independent of the unit centre.
The reflection in the orthogonal complement of the difference sends
one centre to the other, even when they coincide. -/
theorem exponentialMass_eq (hm : 0 < m) (v w : unitSphere m) (δ : ℝ) :
    exponentialMass v δ = exponentialMass w δ := by
  let e : Ambient m ≃ₗᵢ[ℝ] Ambient m :=
    (Submodule.span ℝ {(v : Ambient m)-(w : Ambient m)})ᗮ.reflection
  have hv : ‖(v : Ambient m)‖ = 1 := mem_unitSphere_iff.mp v.property
  have hw : ‖(w : Ambient m)‖ = 1 := mem_unitSphere_iff.mp w.property
  have he : e v.1 = w.1 := Submodule.reflection_sub (hv.trans hw.symm)
  have hsym : DomainSymmetry (unitBallDomain m) e := by
    intro x
    change ‖e x‖^2-1 = ‖x‖^2-1
    rw [e.norm_map]
  have hfun (x : Ambient m) : exponentialBump w δ (e x) = exponentialBump v δ x := by
    have hn : ‖e x-w.1‖ = ‖x-v.1‖ := calc
      ‖e x-w.1‖ = ‖e (x-v.1)‖ := by rw [map_sub,he]
      _ = ‖x-v.1‖ := e.norm_map _
    unfold exponentialBump
    rw [hn]
  have hv' : ContDiff ℝ 1 (exponentialBump v δ) :=
    (smooth_exponentialBump v δ).of_le (by simp)
  have hw' : ContDiff ℝ 1 (exponentialBump w δ) :=
    (smooth_exponentialBump w δ).of_le (by simp)
  calc
    exponentialMass v δ =
        ∫ x, exponentialBump v δ x ∂(unitBallDomain m).surfaceMeasure :=
      (integral_unitBall_surfaceMeasure_eq_of_contDiff hm hv').symm
    _ = ∫ x, exponentialBump w δ (e x) ∂(unitBallDomain m).surfaceMeasure := by
      simp_rw [hfun]
    _ = ∫ x, exponentialBump w δ x ∂(unitBallDomain m).surfaceMeasure :=
      integral_surfaceMeasure_comp_symmetry _ e hsym hw'.continuous
    _ = exponentialMass w δ := integral_unitBall_surfaceMeasure_eq_of_contDiff hm hw'

/-- The manuscript's common normalizer may be taken at the first centre. -/
def exponentialNormalizer (m : ℕ) (hm : 4 ≤ m) (δ : ℝ) : ℝ :=
  exponentialMass (sphereInDimension m hm 0) δ

theorem exponentialProfile_eq_common (m : ℕ) (hm : 4 ≤ m) (δ : ℝ)
    (i : Fin 4) (x : Ambient m) :
    exponentialProfile (sphereInDimension m hm i) δ x =
      exponentialCutoff (‖x-(sphereInDimension m hm i).1‖^2/δ^2) /
        exponentialNormalizer m hm δ := by
  unfold exponentialProfile exponentialNormalizer exponentialBump
  rw [exponentialMass_eq (lt_of_lt_of_le (by decide : 0 < 4) hm)
    (sphereInDimension m hm i) (sphereInDimension m hm 0) δ]
  simp only [div_eq_mul_inv]
  exact mul_comm _ _

/-- This limit is the explicit coefficient integral, not yet the
actual moving-kernel mixed derivative for exponential profiles. -/
theorem exponentialCapIntegral_limit_four :
    Tendsto (exponentialCapIntegral 4 (by decide) ((sphereMeasure 4).real univ))
      (𝓝[>] 0) (𝓝 (27 * Real.sqrt 22 / (500 * (2 * Real.pi^2)^5))) := by
  rw [← normalizedCenterCoefficient_actualSphere_four]
  exact tendsto_exponentialCapIntegral 4 (by decide) _

/-- Reflection fixing every other centre when one amplitude is zero. -/
theorem exponential_exists_missing_normal (m : ℕ) (hm : 4 ≤ m)
    (δ : ℝ) (hδ : 0 < δ) (t : Parameters) (i : Fin 4) (hi : t i = 0) :
    ∃ w : EuclideanPoint m, ∃ hw : ∑ j, w j ^ 2 = 1,
      (∀ j : Fin m, j ∉ firstFourBlade m hm → w j = 0) ∧
      DomainSymmetry (exponentialDomain m hm δ hδ t) (ambientReflection w hw) := by
  exact exists_missing_normal_of_fix_active m hm _ t i hi
    (exponentialDomain_rho_isometry_fix_active m hm δ hδ t)

theorem exponential_outsideReflection_rho (m : ℕ) (hm : 4 ≤ m)
    (δ : ℝ) (hδ : 0 < δ) (t : Parameters) (j : Fin m) (hj : j ∉ firstFourBlade m hm) :
    DomainSymmetry (exponentialDomain m hm δ hδ t)
      (ambientReflection (standardBasisVector j) (CliffordAnalysis.sum_standardBasisVector_sq j)) := by
  intro x
  apply exponentialDomain_rho_isometry_fix_active
  intro i _
  exact outsideReflection_fixes_center m hm j hj i

/-- The Szegő diagonal `S(0, 0)` of the exponential-cap domain of width `δ` at parameter `t`. -/
abbrev exponentialDiagonal (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ) (t : Parameters) : EuclideanCliffordAlgebra (n+1) :=
  hypersurfaceSzegoKernel (exponentialDomain (n+1) hm δ hδ t) (kernel_dimension_bound hm) 0 0

/-- The `e₁e₂e₃e₄` coefficient of the Szegő diagonal of the exponential-cap domain. -/
def exponentialGradeFour (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ) (t : Parameters) : ℝ :=
  gradeFourCoefficient (n+1) hm (exponentialDiagonal n hm δ hδ t)

/-- Unconditional vanishing of the ACTUAL Szego coordinate on each
coordinate hyperplane for every positive continuous width. -/
theorem exponential_coordinate_hyperplane_zero (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ) (t : Parameters) (i : Fin 4) (hi : t i = 0) :
    exponentialGradeFour n hm δ hδ t = 0 := by
  obtain ⟨w,hw,hsupp,he⟩ := exponential_exists_missing_normal (n+1) hm δ hδ t i hi
  have h := actual_diagonal_reflection (exponentialDomain (n+1) hm δ hδ t) w hw he
    (kernel_dimension_bound hm) (exponentialDomain_zero_inner (n+1) hm δ hδ t)
  exact gradeFour_zero_of_normal_invariance hm w hw hsupp _ h

theorem exponential_diagonal_support_firstFour (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ) (t : Parameters) (T : Finset (Fin (n+1)))
    (hT : ¬ T ⊆ firstFourBlade (n+1) hm) :
    euclideanCliffordCoordinateEquiv (n+1) (exponentialDiagonal n hm δ hδ t) T = 0 := by
  exact diagonal_support_firstFour_of_reflections hm (exponentialDomain (n+1) hm δ hδ t)
    (exponentialDomain_zero_inner (n+1) hm δ hδ t)
    (fun j hj => exponential_outsideReflection_rho (n+1) hm δ hδ t j hj) T hT

theorem exponential_diagonal_twoComponent (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ) (t : Parameters) :
    exponentialDiagonal n hm δ hδ t =
      euclideanCliffordCoordinateEquiv (n+1) (exponentialDiagonal n hm δ hδ t) ∅ •
        (1 : EuclideanCliffordAlgebra (n+1)) +
      exponentialGradeFour n hm δ hδ t • bladeFour (n+1) hm :=
  diagonal_eq_twoComponent_of_support hm (exponentialDomain (n+1) hm δ hδ t)
    (exponentialDomain_zero_inner (n+1) hm δ hδ t)
    (fun T hT => exponential_diagonal_support_firstFour n hm δ hδ t T hT)

/-- The smaller of the two genuine eigenvalues has the exact reciprocal
area lower bound, with no sign assumption on the grade-four coefficient. -/
theorem exponential_diagonal_quantitative (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ) (t : Parameters) :
    let D := exponentialDomain (n+1) hm δ hδ t
    1 / D.surfaceMeasure.real D.boundary ≤
      euclideanCliffordCoordinateEquiv (n+1) (exponentialDiagonal n hm δ hδ t) ∅ -
        |exponentialGradeFour n hm δ hδ t| := by
  dsimp only
  rw [← surface_area_eq_boundary]
  exact twoComponent_quantitative_lower_bound hm (exponentialDomain (n+1) hm δ hδ t)
    (exponentialDomain_zero_inner (n+1) hm δ hδ t)
    (exponential_diagonal_twoComponent n hm δ hδ t)

/-- Isolate the precise remaining shape-regularity premise. The
reflection vanishing is no longer a hypothesis of the ratio theorem. -/
theorem exponential_equalAmplitude_ratio_of_smooth (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ) {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ (exponentialGradeFour n hm δ hδ) (ball 0 R)) :
    Tendsto (fun s : ℝ => exponentialGradeFour n hm δ hδ (equalAmplitude s) / s^4)
      (𝓝[>] 0) (𝓝 (mixedDirectional fourDirections (exponentialGradeFour n hm δ hδ) 0)) :=
  equalAmplitude_fourth_ratio_limit hR hf
    (fun i t _ hi => exponential_coordinate_hyperplane_zero n hm δ hδ t i hi)

/-- The analytic obligations are the smoothness and identification of
the mixed derivative, not convexity, symmetry or algebra. This theorem
keeps both premises explicit and proves the fixed-width conclusion. -/
theorem exponential_counterexample_of_variation (n : ℕ) (hm : 4 ≤ n+1)
    (δ : ℝ) (hδ : 0 < δ) {R : ℝ} (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ (exponentialGradeFour n hm δ hδ) (ball 0 R))
    (hid : mixedDirectional fourDirections (exponentialGradeFour n hm δ hδ) 0 =
      exponentialCapIntegral (n+1) hm ((sphereMeasure (n+1)).real univ) δ)
    (hc : 0 < exponentialCapIntegral (n+1) hm ((sphereMeasure (n+1)).real univ) δ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      let t := equalAmplitude s
      let D := exponentialDomain (n+1) hm δ hδ t
      ((exponentialProfiles (sphereInDimension (n+1) hm) δ hδ).lipSum t : ℝ) < 1 ∧
      StrictConvex ℝ (closure D.inner) ∧
      (0 : EuclideanPoint (n+1)) ∈ domainInner D ∧
      ∃ a b : ℝ, 0 < b ∧ b < a ∧ b = exponentialGradeFour n hm δ hδ t ∧
        1 / D.surfaceMeasure.real D.boundary ≤ a-b ∧
        exponentialDiagonal n hm δ hδ t =
          a • (1 : EuclideanCliffordAlgebra (n+1)) + b • bladeFour (n+1) hm := by
  have h := exponential_equalAmplitude_ratio_of_smooth n hm δ hδ hR hf
  rw [hid] at h
  have hp := h (Ioi_mem_nhds hc)
  filter_upwards [hp, self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ)),
    eventually_strictConvex_exponential (n+1) hm δ hδ] with s hs hpos hconv
  let t := equalAmplitude s
  let D := exponentialDomain (n+1) hm δ hδ t
  let a := euclideanCliffordCoordinateEquiv (n+1) (exponentialDiagonal n hm δ hδ t) ∅
  let b := exponentialGradeFour n hm δ hδ t
  have hb : 0 < b := (div_pos_iff_of_pos_right (pow_pos hpos 4)).mp hs
  have h0 := exponentialDomain_zero_inner (n+1) hm δ hδ t
  have hform := exponential_diagonal_twoComponent n hm δ hδ t
  have hlt := twoComponent_abs_lt_scalar hm D h0 hform
  have harea := exponential_diagonal_quantitative n hm δ hδ t
  dsimp only at harea
  change |b| < a at hlt
  change 1 / D.surfaceMeasure.real D.boundary ≤ a - |b| at harea
  refine ⟨hconv.1,hconv.2,h0,a,b,hb,?_,rfl,?_,hform⟩
  · simpa only [abs_of_pos hb] using hlt
  · simpa only [abs_of_pos hb] using harea

end CliffordAnalysis.SzegoDiagonals.ExistingPaperExponentialSymmetry
