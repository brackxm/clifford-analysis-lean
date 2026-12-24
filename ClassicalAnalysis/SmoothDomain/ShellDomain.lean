/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SmoothDomain.DomainDivergence
public import ClassicalAnalysis.DistributionTheory.MeasureTestFunction

/-!
# The ball of radius `R` and the shell between a smooth domain and a large sphere

For a smooth domain `Ω⁺ = {ρ < 0}` of `ℝᵐ` and `R` with `{ρ ≤ 1}` inside the ball `B(0, R)`:

* **the ball** `B(0, R)` as a smooth domain (`ballDomain`, `ρ(x) = |x|² − R²`), its surface
  measure `R^{m−1}` times the image of the measure of the unit sphere under `ω ↦ Rω`
  (`surfaceMeasure_ballDomain`) and its normal `x/R` on the sphere;
* **the shell** `Ω⁻ ∩ B(0, R)` as a smooth domain (`shellDomain`, `ρ(x)(|x|² − R²)`): its interior
  (`shellDomain_inner`), its normal `−ν` on `∂Ω` and `x/R` on the sphere
  (`normal_shellDomain_of_boundary`, `normal_shellDomain_of_norm_eq`), and **its surface measure
  the sum of those of `∂Ω` and of the sphere** (`surfaceMeasure_shellDomain`): integrals over the
  shell's boundary split into an integral over `∂Ω` against the reversed normal and one over the
  sphere.

The measures are identified on smooth test functions by the divergence theorem
(`integral_inner_ballDiv`, `integral_shell_ballDiv`, `integral_ball_ballDiv_center`) for the field
`φ ⟨ψν, ·⟩`, `ψν` the collar field.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set InnerProductSpace
open scoped ContDiff

namespace ClassicalAnalysis

namespace SmoothDomain

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

private theorem hasFDerivAt_norm_sq_sub (R : ℝ) (x : E) :
    HasFDerivAt (fun y : E => ‖y‖ ^ 2 - R ^ 2) (2 • innerSL ℝ x) x :=
  (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const _

private theorem gradient_norm_sq_sub (R : ℝ) (x : E) :
    gradient (fun y : E => ‖y‖ ^ 2 - R ^ 2) x = (2 : ℝ) • x := by
  have h := hasFDerivAt_norm_sq_sub R x
  rw [hasFDerivAt_iff_hasGradientAt] at h
  rw [h.gradient]
  apply (toDual ℝ E).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext y
  simp [toDual_apply_apply, two_mul]

/-- The normal of a domain at a point where the gradient is a positive multiple of a unit vector. -/
private theorem normal_eq_of_gradient (D : SmoothDomain m) {x v : E} {c : ℝ} (hc : 0 < c)
    (hv : ‖v‖ = 1) (h : gradient D.ρ x = c • v) : D.normal x = v := by
  rw [normal, h, norm_smul, hv, mul_one, Real.norm_of_nonneg hc.le, smul_smul,
    inv_mul_cancel₀ hc.ne', one_smul]

/-! ## The ball of radius `R` -/

variable (m) in
/-- **The ball `B(0, R)`** as a smooth domain, `ρ(x) = |x|² − R²`, `R > 0`. -/
def ballDomain {R : ℝ} (hR : 0 < R) : SmoothDomain m where
  ρ x := ‖x‖ ^ 2 - R ^ 2
  contDiff := (contDiff_norm_sq ℝ).sub contDiff_const
  isCompact_le_one := by
    refine (isCompact_closedBall (0 : E) (R + 1)).of_isClosed_subset
      (isClosed_le (by fun_prop : Continuous fun x : E => ‖x‖ ^ 2 - R ^ 2) continuous_const)
      fun x hx => ?_
    replace hx : ‖x‖ ^ 2 - R ^ 2 ≤ 1 := hx
    rw [mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg x]
  gradient_ne_zero x hx := by
    rw [gradient_norm_sq_sub]
    intro h
    have hx0 : x = 0 := (smul_eq_zero.1 h).resolve_left two_ne_zero
    simp only [hx0, norm_zero] at hx
    nlinarith
  exists_neg := ⟨0, by simp only [norm_zero]; nlinarith⟩

variable {R : ℝ}

private theorem ballDomain_ρ (hR : 0 < R) (x : E) : (ballDomain m hR).ρ x = ‖x‖ ^ 2 - R ^ 2 := rfl

private theorem ballDomain_inner (hR : 0 < R) : (ballDomain m hR).inner = ball (0 : E) R := by
  ext x
  change ‖x‖ ^ 2 - R ^ 2 < 0 ↔ x ∈ ball (0 : E) R
  rw [mem_ball, dist_zero_right, sub_neg]
  exact ⟨fun h => lt_of_pow_lt_pow_left₀ 2 hR.le h, fun h => pow_lt_pow_left₀ h (norm_nonneg _)
    two_ne_zero⟩

theorem mem_ballDomain_boundary (hR : 0 < R) {x : E} :
    x ∈ (ballDomain m hR).boundary ↔ ‖x‖ = R := by
  change ‖x‖ ^ 2 - R ^ 2 = 0 ↔ _
  rw [sub_eq_zero]
  exact pow_left_inj₀ (norm_nonneg x) hR.le two_ne_zero

/-- The normal of the ball at a point `x` with `|x| = R` is `x/R`. -/
theorem normal_ballDomain (hR : 0 < R) {x : E} (hx : ‖x‖ = R) :
    (ballDomain m hR).normal x = R⁻¹ • x := by
  refine normal_eq_of_gradient _ (c := 2 * R) (by positivity) ?_ ?_
  · rw [norm_smul, hx, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_cancel₀ hR.ne']
  · show gradient (fun y : E => ‖y‖ ^ 2 - R ^ 2) x = _
    rw [gradient_norm_sq_sub, smul_smul, mul_assoc, mul_inv_cancel₀ hR.ne', mul_one]

/-- The collar field equals the normal on the boundary. -/
private theorem collarField_of_mem_boundary (D : SmoothDomain m) {x : E} (hx : x ∈ D.boundary) :
    D.collarField x = D.normal x := by
  have h0 : D.ρ x = 0 := hx
  rw [collarField, D.collarCutoff_eq_one (by rw [h0, abs_zero]; exact (half_pos
    D.collarRadius_pos).le), one_smul]

/-- **The surface integral as a volume integral**: `∫ φ dσ = ∫_{Ω⁺} div(φ ψν)` for `φ` of class
`C¹`, `ψν` the collar field. -/
theorem integral_surfaceMeasure_eq_ballDiv (D : SmoothDomain m) {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    ∫ x, φ x ∂D.surfaceMeasure =
      ∫ x in D.inner, ballDiv (fun y => φ y • innerSL ℝ (D.collarField y)) x := by
  have hF : ContDiffOn ℝ 1 (fun y => φ y • innerSL ℝ (D.collarField y)) univ :=
    (hφ.smul ((innerSL ℝ).contDiff.comp (D.contDiff_collarField.of_le (by simp)))).contDiffOn
  rw [integral_inner_ballDiv D isOpen_univ (subset_univ _) hF]
  refine integral_congr_ae ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  have hν : ‖D.normal ζ‖ = 1 := D.norm_normal (D.gradient_ne_zero ζ hζ)
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
    collarField_of_mem_boundary D hζ, real_inner_self_eq_norm_sq, hν]
  ring

variable (m) in
/-- The sphere part of the surface measures: `R^{m−1}` times the image of the measure of the unit
sphere under `ω ↦ Rω`. -/
def sphereSurfaceMeasure (R : ℝ) : Measure E :=
  Real.toNNReal (R ^ (m - 1)) • (sphereMeasure m).map fun u : unitSphere m => R • (u : E)

instance : IsFiniteMeasure (sphereSurfaceMeasure m R) := by
  unfold sphereSurfaceMeasure; infer_instance

/-- The total mass of the sphere part: `R^{m−1}σ(S^{m−1})`. -/
theorem sphereSurfaceMeasure_real_univ (hR : 0 < R) :
    (sphereSurfaceMeasure m R).real univ = R ^ (m - 1) * (sphereMeasure m).real univ := by
  have hmeas : Measurable fun u : unitSphere m => R • (u : E) :=
    (by fun_prop : Continuous fun u : unitSphere m => R • (u : E)).measurable
  rw [sphereSurfaceMeasure, measureReal_nnreal_smul_apply, measureReal_def, measureReal_def,
    Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, Real.coe_toNNReal _ (by positivity)]

private theorem integral_sphereSurfaceMeasure (hR : 0 < R) {φ : E → ℝ} (hφ : Continuous φ) :
    ∫ x, φ x ∂sphereSurfaceMeasure m R = ∫ u, R ^ (m - 1) * φ (R • (u : E)) ∂sphereMeasure m := by
  have hmeas : Measurable fun u : unitSphere m => R • (u : E) :=
    (by fun_prop : Continuous fun u : unitSphere m => R • (u : E)).measurable
  rw [sphereSurfaceMeasure, integral_smul_nnreal_measure, integral_map hmeas.aemeasurable
    hφ.aestronglyMeasurable, NNReal.smul_def, Real.coe_toNNReal _ (by positivity), smul_eq_mul,
    ← integral_const_mul]

private theorem sphereSurfaceMeasure_compl (hR : 0 < R) :
    sphereSurfaceMeasure m R (closedBall (0 : E) R)ᶜ = 0 := by
  have hmeas : Measurable fun u : unitSphere m => R • (u : E) :=
    (by fun_prop : Continuous fun u : unitSphere m => R • (u : E)).measurable
  rw [sphereSurfaceMeasure, smul_apply, Measure.map_apply hmeas
    isClosed_closedBall.measurableSet.compl]
  have : (fun u : unitSphere m => R • (u : E)) ⁻¹' (closedBall (0 : E) R)ᶜ = ∅ := by
    ext u
    simp only [mem_preimage, mem_compl_iff, mem_closedBall, dist_zero_right, not_le,
      mem_empty_iff_false, iff_false, not_lt]
    rw [norm_smul_coe_unitSphere hR.le]
  rw [this, measure_empty, smul_zero]

/-- The flux of `φ ⟨N, ·⟩` through the sphere of radius `R`, for `N(Rω) = ω`. -/
private theorem sphereFlux_eq (hR : 0 < R) {φ : E → ℝ} (hφ : Continuous φ) {N : E → E}
    (hN : ∀ u : unitSphere m, N (R • (u : E)) = u) :
    sphereFlux (fun y => (fun y => φ y • innerSL ℝ (N y)) (0 + y)) R =
      ∫ x, φ x ∂sphereSurfaceMeasure m R := by
  rw [integral_sphereSurfaceMeasure hR hφ, sphereFlux]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [zero_add, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul, hN u,
    real_inner_self_eq_norm_sq, norm_coe_unitSphere]
  ring

/-- **The surface measure of the ball `B(0, R)`** is `R^{m−1}` times the image of the measure of
the unit sphere under `ω ↦ Rω`. -/
theorem surfaceMeasure_ballDomain (hm : 0 < m) (hR : 0 < R) :
    (ballDomain m hR).surfaceMeasure = sphereSurfaceMeasure m R := by
  set B := ballDomain m hR
  have hbd : B.boundary ⊆ closedBall 0 R := fun x hx => by
    rw [mem_closedBall, dist_zero_right, (mem_ballDomain_boundary hR).1 hx]
  refine ext_of_forall_integral_contDiff_eq (isCompact_closedBall (0 : E) R)
    (measure_mono_null (compl_subset_compl.2 hbd) B.surfaceMeasure_compl_boundary)
    (sphereSurfaceMeasure_compl hR) fun φ hφ _ => ?_
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hF : ContDiffOn ℝ 1 (fun y => φ y • innerSL ℝ (B.collarField y)) univ :=
    (hφ1.smul ((innerSL ℝ).contDiff.comp (B.contDiff_collarField.of_le (by simp)))).contDiffOn
  rw [integral_surfaceMeasure_eq_ballDiv B hφ1, ballDomain_inner,
    integral_ball_ballDiv_center hm isOpen_univ hF 0 hR (subset_univ _)]
  refine sphereFlux_eq hR hφ.continuous fun u => ?_
  have hω : ‖R • (u : E)‖ = R := norm_smul_coe_unitSphere hR.le u
  rw [collarField_of_mem_boundary B ((mem_ballDomain_boundary hR).2 hω), normal_ballDomain hR hω,
    smul_smul, inv_mul_cancel₀ hR.ne', one_smul]

/-! ## The shell between `∂Ω` and a sphere -/

variable (D : SmoothDomain m)

/-- `R > 0` when `{ρ ≤ 1} ⊆ B(0, R)`. -/
theorem pos_of_subset_ball (hR : {x | D.ρ x ≤ 1} ⊆ ball 0 R) : 0 < R := by
  obtain ⟨x, hx⟩ := D.exists_neg
  exact (norm_nonneg x).trans_lt (by simpa using hR (show D.ρ x ≤ 1 by linarith))

private theorem one_lt_of_norm (hR : {x | D.ρ x ≤ 1} ⊆ ball 0 R) {x : E} (hx : R ≤ ‖x‖) :
    1 < D.ρ x := by
  by_contra h
  have := hR (show D.ρ x ≤ 1 from not_lt.1 h)
  rw [mem_ball, dist_zero_right] at this
  linarith

private theorem gradient_shell (R : ℝ) (x : E) :
    gradient (fun y => D.ρ y * (‖y‖ ^ 2 - R ^ 2)) x =
      (‖x‖ ^ 2 - R ^ 2) • gradient D.ρ x + (2 * D.ρ x) • x := by
  have h : HasFDerivAt (fun y => D.ρ y * (‖y‖ ^ 2 - R ^ 2))
      (D.ρ x • (2 • innerSL ℝ x) + (‖x‖ ^ 2 - R ^ 2) • toDual ℝ E (gradient D.ρ x)) x :=
    ((D.hasGradientAt x).hasFDerivAt).mul (hasFDerivAt_norm_sq_sub R x)
  rw [hasFDerivAt_iff_hasGradientAt] at h
  rw [h.gradient]
  apply (toDual ℝ E).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext y
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    toDual_apply_apply, map_add, map_smul, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    Pi.mul_apply, Pi.ofNat_apply]
  rw [real_inner_comm y x]
  ring

/-- **The shell `Ω⁻ ∩ B(0, R)`** as a smooth domain, `ρ_shell(x) = ρ(x)(|x|² − R²)`, for
`{ρ ≤ 1}` inside `B(0, R)`, `m > 0`. -/
def shellDomain (hm : 0 < m) (hR : {x | D.ρ x ≤ 1} ⊆ ball 0 R) : SmoothDomain m where
  ρ x := D.ρ x * (‖x‖ ^ 2 - R ^ 2)
  contDiff := D.contDiff.mul ((contDiff_norm_sq ℝ).sub contDiff_const)
  isCompact_le_one := by
    have hR0 := pos_of_subset_ball D hR
    refine (isCompact_closedBall (0 : E) (R + 1)).of_isClosed_subset
      (isClosed_le (D.continuous.mul (by fun_prop : Continuous fun x : E => ‖x‖ ^ 2 - R ^ 2))
        continuous_const) fun x hx => ?_
    replace hx : D.ρ x * (‖x‖ ^ 2 - R ^ 2) ≤ 1 := hx
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    push Not at h
    have h1 := one_lt_of_norm D hR (show R ≤ ‖x‖ by linarith)
    have h2 : 1 ≤ ‖x‖ ^ 2 - R ^ 2 := by nlinarith
    nlinarith
  gradient_ne_zero x hx := by
    have hR0 := pos_of_subset_ball D hR
    rw [gradient_shell]
    rcases mul_eq_zero.1 hx with h | h
    · have hxR : ‖x‖ < R := by simpa using hR (show D.ρ x ≤ 1 by rw [h]; exact zero_le_one)
      have hc : ‖x‖ ^ 2 - R ^ 2 ≠ 0 := by nlinarith [norm_nonneg x]
      rw [h, mul_zero, zero_smul, add_zero]
      exact smul_ne_zero hc (D.gradient_ne_zero x h)
    · have hxR : ‖x‖ = R := by
        have : ‖x‖ ^ 2 = R ^ 2 := by linarith
        exact (pow_left_inj₀ (norm_nonneg x) hR0.le two_ne_zero).1 this
      have h1 := one_lt_of_norm D hR hxR.ge
      rw [h, zero_smul, zero_add]
      refine smul_ne_zero (by linarith) fun hx0 => ?_
      rw [hx0, norm_zero] at hxR
      linarith
  exists_neg := by
    obtain ⟨M, hM0, hMR, hM⟩ := exists_lt_subset_ball_zero (D.isCompact_le le_rfl)
      ⟨_, show D.ρ D.exists_neg.choose ≤ 1 by linarith [D.exists_neg.choose_spec]⟩ hR
    obtain ⟨v, hv⟩ : ∃ v : E, ‖v‖ = 1 := by
      have : Nontrivial E := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        infer_instance
      exact exists_norm_eq E zero_le_one
    refine ⟨((M + R) / 2) • v, ?_⟩
    have hn : ‖((M + R) / 2) • v‖ = (M + R) / 2 := by
      rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by linarith)]
    have h1 : 1 < D.ρ (((M + R) / 2) • v) := by
      by_contra h
      have := hM _ (not_lt.1 h)
      rw [hn] at this; linarith
    have h2 : ‖((M + R) / 2) • v‖ ^ 2 - R ^ 2 < 0 := by rw [hn]; nlinarith
    nlinarith

variable {D}

private theorem shellDomain_ρ (hm : 0 < m) (hR : {x | D.ρ x ≤ 1} ⊆ ball 0 R) (x : E) :
    (shellDomain D hm hR).ρ x = D.ρ x * (‖x‖ ^ 2 - R ^ 2) := rfl

private theorem lt_of_le_zero (hR : {x | D.ρ x ≤ 1} ⊆ ball 0 R) {x : E} (hx : D.ρ x ≤ 1) :
    ‖x‖ < R := by simpa using hR hx

/-- **The interior of the shell** is `Ω⁻ ∩ B(0, R)`. -/
theorem shellDomain_inner (hm : 0 < m) (hR : {x | D.ρ x ≤ 1} ⊆ ball 0 R) :
    (shellDomain D hm hR).inner = D.outer ∩ ball 0 R := by
  ext x
  simp only [inner, outer, mem_ofPred_eq, shellDomain_ρ, mem_inter_iff, mem_ball, dist_zero_right]
  constructor
  · intro h
    rcases lt_or_ge (D.ρ x) 0 with h1 | h1
    · have := lt_of_le_zero hR (show D.ρ x ≤ 1 by linarith)
      have h2 : ‖x‖ ^ 2 - R ^ 2 < 0 := by nlinarith [norm_nonneg x]
      nlinarith [mul_pos_of_neg_of_neg h1 h2]
    · rcases h1.lt_or_eq with h1 | h1
      · refine ⟨h1, ?_⟩
        by_contra h2
        push Not at h2
        have hR0 := pos_of_subset_ball D hR
        have h3 : 0 ≤ ‖x‖ ^ 2 - R ^ 2 := by nlinarith [norm_nonneg x]
        nlinarith [mul_nonneg h1.le h3]
      · rw [← h1, zero_mul] at h; exact absurd h (lt_irrefl 0)
  · rintro ⟨h1, h2⟩
    have : ‖x‖ ^ 2 - R ^ 2 < 0 := by nlinarith [norm_nonneg x]
    nlinarith

/-- Points of `Ω⁺` are exterior to the shell. -/
theorem mem_shellDomain_outer_of_inner (hm : 0 < m) (hR : {x | D.ρ x ≤ 1} ⊆ ball 0 R) {x : E}
    (hx : x ∈ D.inner) : x ∈ (shellDomain D hm hR).outer := by
  have h1 : D.ρ x < 0 := hx
  have h2 := lt_of_le_zero hR (show D.ρ x ≤ 1 by linarith)
  show 0 < D.ρ x * (‖x‖ ^ 2 - R ^ 2)
  have h3 : ‖x‖ ^ 2 - R ^ 2 < 0 := by nlinarith [norm_nonneg x]
  exact mul_pos_of_neg_of_neg h1 h3

/-- **The normal of the shell on `∂Ω`** is `−ν`. -/
theorem normal_shellDomain_of_boundary (hm : 0 < m) (hR : {x | D.ρ x ≤ 1} ⊆ ball 0 R) {x : E}
    (hx : x ∈ D.boundary) : (shellDomain D hm hR).normal x = -D.normal x := by
  have h0 : D.ρ x = 0 := hx
  have hxR := lt_of_le_zero hR (show D.ρ x ≤ 1 by rw [h0]; exact zero_le_one)
  have hg := D.gradient_ne_zero x h0
  have hc : 0 < (R ^ 2 - ‖x‖ ^ 2) * ‖gradient D.ρ x‖ :=
    mul_pos (by nlinarith [norm_nonneg x]) (norm_pos_iff.2 hg)
  refine normal_eq_of_gradient _ hc (by rw [norm_neg]; exact D.norm_normal hg) ?_
  show gradient (fun y => D.ρ y * (‖y‖ ^ 2 - R ^ 2)) x = _
  rw [gradient_shell, h0, mul_zero, zero_smul, add_zero, normal, smul_neg, smul_smul, mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hg), mul_one, ← neg_smul, neg_sub]

/-- **The normal of the shell on the sphere `|x| = R`** is `x/R`. -/
theorem normal_shellDomain_of_norm_eq (hm : 0 < m) (hR : {x | D.ρ x ≤ 1} ⊆ ball 0 R) {x : E}
    (hx : ‖x‖ = R) : (shellDomain D hm hR).normal x = R⁻¹ • x := by
  have hR0 := pos_of_subset_ball D hR
  have h1 := one_lt_of_norm D hR hx.ge
  refine normal_eq_of_gradient _ (c := 2 * D.ρ x * R) (by positivity) ?_ ?_
  · rw [norm_smul, hx, Real.norm_of_nonneg (inv_nonneg.2 hR0.le), inv_mul_cancel₀ hR0.ne']
  · show gradient (fun y => D.ρ y * (‖y‖ ^ 2 - R ^ 2)) x = _
    rw [gradient_shell, hx, sub_self, zero_smul, zero_add, smul_smul, mul_assoc,
      mul_inv_cancel₀ hR0.ne', mul_one]

theorem mem_shellDomain_boundary (hm : 0 < m) (hR : {x | D.ρ x ≤ 1} ⊆ ball 0 R) {x : E} :
    x ∈ (shellDomain D hm hR).boundary ↔ x ∈ D.boundary ∨ ‖x‖ = R := by
  have hR0 := pos_of_subset_ball D hR
  simp only [boundary, mem_ofPred_eq, shellDomain_ρ, mul_eq_zero, sub_eq_zero]
  exact or_congr Iff.rfl (pow_left_inj₀ (norm_nonneg x) hR0.le two_ne_zero)

/-- **The surface measure of the shell** is the sum of those of `∂Ω` and of the sphere of radius
`R`. -/
theorem surfaceMeasure_shellDomain (hm : 0 < m) (hR : {x | D.ρ x ≤ 1} ⊆ ball 0 R) :
    (shellDomain D hm hR).surfaceMeasure =
      D.surfaceMeasure + (ballDomain m (pos_of_subset_ball D hR)).surfaceMeasure := by
  have hR0 := pos_of_subset_ball D hR
  set S := shellDomain D hm hR
  rw [surfaceMeasure_ballDomain hm hR0]
  have hbd : S.boundary ⊆ closedBall 0 R := fun x hx => by
    rw [mem_closedBall, dist_zero_right]
    rcases (mem_shellDomain_boundary hm hR).1 hx with h | h
    · exact (lt_of_le_zero hR (le_trans (le_of_eq h) zero_le_one)).le
    · exact h.le
  have hDbd : D.boundary ⊆ closedBall 0 R := fun x hx => by
    rw [mem_closedBall, dist_zero_right]
    exact (lt_of_le_zero hR (le_trans (le_of_eq hx) zero_le_one)).le
  refine ext_of_forall_integral_contDiff_eq (isCompact_closedBall (0 : E) R)
    (measure_mono_null (compl_subset_compl.2 hbd) S.surfaceMeasure_compl_boundary)
    (by rw [add_apply, measure_mono_null (compl_subset_compl.2 hDbd)
      D.surfaceMeasure_compl_boundary, sphereSurfaceMeasure_compl hR0, add_zero])
    fun φ hφ hcs => ?_
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hF : ContDiffOn ℝ 1 (fun y => φ y • innerSL ℝ (S.collarField y)) univ :=
    (hφ1.smul ((innerSL ℝ).contDiff.comp (S.contDiff_collarField.of_le (by simp)))).contDiffOn
  have hR' : {x | D.ρ x ≤ 0} ⊆ ball 0 R := fun x hx =>
    hR (show D.ρ x ≤ 1 by linarith [show D.ρ x ≤ 0 from hx])
  rw [integral_surfaceMeasure_eq_ballDiv S hφ1, shellDomain_inner,
    integral_shell_ballDiv D hm isOpen_univ hR' (subset_univ _) hF,
    integral_add_measure (D.integrable_of_continuousOn hφ.continuous.continuousOn)
      (hφ.continuous.integrable_of_hasCompactSupport hcs)]
  have hsph := sphereFlux_eq hR0 hφ.continuous (N := S.collarField) fun u => by
    have hω : ‖R • (u : E)‖ = R := norm_smul_coe_unitSphere hR0.le u
    rw [collarField_of_mem_boundary S ((mem_shellDomain_boundary hm hR).2 (Or.inr hω)),
      normal_shellDomain_of_norm_eq hm hR hω, smul_smul, inv_mul_cancel₀ hR0.ne', one_smul]
  have hD : ∫ ζ, (φ ζ • innerSL ℝ (S.collarField ζ)) (D.normal ζ) ∂D.surfaceMeasure =
      -∫ ζ, φ ζ ∂D.surfaceMeasure := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    have hν : ‖D.normal ζ‖ = 1 := D.norm_normal (D.gradient_ne_zero ζ hζ)
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
      collarField_of_mem_boundary S ((mem_shellDomain_boundary hm hR).2 (Or.inl hζ))]
    rw [show S.normal ζ = -D.normal ζ from normal_shellDomain_of_boundary hm hR hζ,
      inner_neg_left, real_inner_self_eq_norm_sq, hν]
    ring
  rw [hsph, hD]
  ring

end SmoothDomain

end ClassicalAnalysis
