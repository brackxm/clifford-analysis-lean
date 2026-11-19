/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical coordinates in `ℝ³`

Clifford-free.  The map `(r, θ, φ) ↦ (r sin θ cos φ, r sin θ sin φ, r cos θ)` (`sphericalCoord`)
is injective on `(0, ∞) × (0, π) × (−π, π)` (`injOn_sphericalCoord`), its image there has a
null complement (`sphericalCoord_image_ae_eq_univ`, the complement lies in the plane
`x₂ = 0`), and its Jacobian determinant is `r² sin θ` (`det_fderivSphericalCoord`).  Hence the
change of variables

`∫_{ℝ³} f(x) dx = ∫_{(0,∞)×(0,π)×(−π,π)} r² sin θ f(r sin θ cos φ, r sin θ sin φ, r cos θ)`

(`integral_comp_sphericalCoord`, on `Fin 3 → ℝ`; `integral_comp_sphericalCoord_prod` on the
product `ℝ × ℝ × ℝ`).  No integrability hypothesis: both sides are the same Bochner integral.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set

namespace ClassicalAnalysis

/-- **Spherical coordinates** `(r, θ, φ) ↦ (r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
def sphericalCoord (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0 * sin (p 1) * cos (p 2), p 0 * sin (p 1) * sin (p 2), p 0 * cos (p 1)]

/-- The domain `(0, ∞) × (0, π) × (−π, π)` of the spherical coordinates. -/
def sphericalCoordDomain : Set (Fin 3 → ℝ) :=
  {p | 0 < p 0 ∧ p 1 ∈ Ioo 0 π ∧ p 2 ∈ Ioo (-π) π}

/-- The domain of the spherical coordinates is measurable. -/
theorem measurableSet_sphericalCoordDomain : MeasurableSet sphericalCoordDomain :=
  ((measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
    ((measurableSet_Ioo.preimage (measurable_pi_apply 1)).inter
      (measurableSet_Ioo.preimage (measurable_pi_apply 2))))

/-- The Jacobian matrix of `sphericalCoord`. -/
def sphericalCoordJacobian (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![sin (p 1) * cos (p 2), p 0 * cos (p 1) * cos (p 2), -(p 0 * sin (p 1) * sin (p 2));
    sin (p 1) * sin (p 2), p 0 * cos (p 1) * sin (p 2), p 0 * sin (p 1) * cos (p 2);
    cos (p 1), -(p 0 * sin (p 1)), 0]

/-- The derivative of `sphericalCoord`, see `hasFDerivAt_sphericalCoord`. -/
def fderivSphericalCoord (p : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (Matrix.toLin' (sphericalCoordJacobian p)).toContinuousLinearMap

/-- **The derivative of spherical coordinates** is the Jacobian matrix. -/
theorem hasFDerivAt_sphericalCoord (p : Fin 3 → ℝ) :
    HasFDerivAt sphericalCoord (fderivSphericalCoord p) p := by
  rw [hasFDerivAt_pi']
  have h0 : HasFDerivAt (fun x : Fin 3 → ℝ => x 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) p :=
    hasFDerivAt_apply 0 p
  have h1 : HasFDerivAt (fun x : Fin 3 → ℝ => x 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) p :=
    hasFDerivAt_apply 1 p
  have h2 : HasFDerivAt (fun x : Fin 3 → ℝ => x 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) p :=
    hasFDerivAt_apply 2 p
  intro i
  fin_cases i
  · convert (h0.mul ((hasDerivAt_sin _).comp_hasFDerivAt p h1)).mul
      ((hasDerivAt_cos _).comp_hasFDerivAt p h2) using 1
    · funext x; simp [sphericalCoord]
    · ext v
      simp [fderivSphericalCoord, sphericalCoordJacobian, dotProduct,
        Fin.sum_univ_three]
      ring
  · convert (h0.mul ((hasDerivAt_sin _).comp_hasFDerivAt p h1)).mul
      ((hasDerivAt_sin _).comp_hasFDerivAt p h2) using 1
    · funext x; simp [sphericalCoord]
    · ext v
      simp [fderivSphericalCoord, sphericalCoordJacobian, dotProduct,
        Fin.sum_univ_three]
      ring
  · convert h0.mul ((hasDerivAt_cos _).comp_hasFDerivAt p h1) using 1
    · funext x; simp [sphericalCoord]
    · ext v
      simp [fderivSphericalCoord, sphericalCoordJacobian, dotProduct,
        Fin.sum_univ_three]
      ring

/-- **The Jacobian of spherical coordinates** is `r² sin θ`. -/
theorem det_fderivSphericalCoord (p : Fin 3 → ℝ) :
    (fderivSphericalCoord p).det = p 0 ^ 2 * sin (p 1) := by
  rw [fderivSphericalCoord, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin',
    Matrix.det_fin_three]
  simp only [sphericalCoordJacobian, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
  linear_combination (p 0 ^ 2 * sin (p 1) * (cos (p 2) ^ 2 + sin (p 2) ^ 2)) *
    sin_sq_add_cos_sq (p 1) + p 0 ^ 2 * sin (p 1) * cos_sq_add_sin_sq (p 2)

/-- `x₁ = r sin θ cos φ`. -/
theorem sphericalCoord_apply_zero (p : Fin 3 → ℝ) :
    sphericalCoord p 0 = p 0 * sin (p 1) * cos (p 2) := rfl

/-- `x₂ = r sin θ sin φ`. -/
theorem sphericalCoord_apply_one (p : Fin 3 → ℝ) :
    sphericalCoord p 1 = p 0 * sin (p 1) * sin (p 2) := rfl

/-- `x₃ = r cos θ`. -/
theorem sphericalCoord_apply_two (p : Fin 3 → ℝ) :
    sphericalCoord p 2 = p 0 * cos (p 1) := rfl

/-- `|sphericalCoord p|² = r²`. -/
theorem sum_sq_sphericalCoord (p : Fin 3 → ℝ) :
    sphericalCoord p 0 ^ 2 + sphericalCoord p 1 ^ 2 + sphericalCoord p 2 ^ 2 = p 0 ^ 2 := by
  rw [sphericalCoord_apply_zero, sphericalCoord_apply_one, sphericalCoord_apply_two]
  linear_combination (p 0 ^ 2 * sin (p 1) ^ 2) * cos_sq_add_sin_sq (p 2) +
    p 0 ^ 2 * sin_sq_add_cos_sq (p 1)

/-- **Spherical coordinates are injective** on `(0, ∞) × (0, π) × (−π, π)`. -/
theorem injOn_sphericalCoord : InjOn sphericalCoord sphericalCoordDomain := by
  intro p hp q hq hpq
  obtain ⟨hp0, hp1, hp2⟩ := hp
  obtain ⟨hq0, hq1, hq2⟩ := hq
  have hr : p 0 = q 0 := by
    have h := sum_sq_sphericalCoord p
    rw [hpq, sum_sq_sphericalCoord q] at h
    nlinarith
  have hc : cos (p 1) = cos (q 1) := by
    have h := congrFun hpq 2
    rw [sphericalCoord_apply_two, sphericalCoord_apply_two, hr] at h
    exact mul_left_cancel₀ hq0.ne' h
  have hθ : p 1 = q 1 :=
    injOn_cos ⟨hp1.1.le, hp1.2.le⟩ ⟨hq1.1.le, hq1.2.le⟩ hc
  have hs : 0 < q 0 * sin (q 1) := mul_pos hq0 (sin_pos_of_pos_of_lt_pi hq1.1 hq1.2)
  have hcφ : cos (p 2) = cos (q 2) := by
    have h := congrFun hpq 0
    rw [sphericalCoord_apply_zero, sphericalCoord_apply_zero, hr, hθ] at h
    exact mul_left_cancel₀ hs.ne' h
  have hsφ : sin (p 2) = sin (q 2) := by
    have h := congrFun hpq 1
    rw [sphericalCoord_apply_one, sphericalCoord_apply_one, hr, hθ] at h
    exact mul_left_cancel₀ hs.ne' h
  have hφ : p 2 = q 2 := by
    have h := polarCoord.symm.injOn (x₁ := (1, p 2)) (x₂ := (1, q 2))
      (by simp [polarCoord_target, hp2.1, hp2.2]) (by simp [polarCoord_target, hq2.1, hq2.2])
      (by simp [polarCoord_symm_apply, hcφ, hsφ])
    exact (Prod.ext_iff.1 h).2
  funext i
  fin_cases i
  · exact hr
  · exact hθ
  · exact hφ

/-- Off the plane `x₂ = 0`, every point is in the image of spherical coordinates. -/
theorem mem_sphericalCoord_image {x : Fin 3 → ℝ} (hx : x 1 ≠ 0) :
    x ∈ sphericalCoord '' sphericalCoordDomain := by
  have h1 : (x 0, x 1) ∈ polarCoord.source := Or.inr hx
  set a := polarCoord (x 0, x 1) with ha
  have ha1 : a ∈ polarCoord.target := polarCoord.map_source h1
  have ha2 : polarCoord.symm a = (x 0, x 1) := polarCoord.left_inv h1
  rw [polarCoord_target] at ha1
  obtain ⟨hρ, hφ⟩ := ha1
  have hρ0 : (0 : ℝ) < a.1 := hρ
  have h2 : (a.1, x 2) ∈ polarCoord.source := Or.inl hρ0
  set b := polarCoord (a.1, x 2) with hb
  have hb1 : b ∈ polarCoord.target := polarCoord.map_source h2
  have hb2 : polarCoord.symm b = (a.1, x 2) := polarCoord.left_inv h2
  rw [polarCoord_target] at hb1
  obtain ⟨hr, hα⟩ := hb1
  have hr0 : (0 : ℝ) < b.1 := hr
  simp only [polarCoord_symm_apply, Prod.ext_iff] at ha2 hb2
  have hcα : 0 < cos b.2 := by
    by_contra h
    push Not at h
    nlinarith [hb2.1]
  have hα1 : -(π / 2) < b.2 := by
    by_contra h
    push Not at h
    have : cos b.2 ≤ 0 := by
      rw [← cos_neg]
      exact cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hα.1])
    linarith
  have hα2 : b.2 < π / 2 := by
    by_contra h
    push Not at h
    have : cos b.2 ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hα.2])
    linarith
  refine ⟨![b.1, π / 2 - b.2, a.2], ⟨hr0, ⟨by simp; linarith, by simp; linarith⟩, hφ⟩, ?_⟩
  funext i
  fin_cases i
  · simp [sphericalCoord, sin_pi_div_two_sub]
    rw [← ha2.1, ← hb2.1]
  · simp [sphericalCoord, sin_pi_div_two_sub]
    rw [← ha2.2, ← hb2.1]
  · simp [sphericalCoord, cos_pi_div_two_sub]
    exact hb2.2

/-- The image of spherical coordinates is almost all of `ℝ³`. -/
theorem sphericalCoord_image_ae_eq_univ :
    sphericalCoord '' sphericalCoordDomain =ᵐ[volume] (univ : Set (Fin 3 → ℝ)) := by
  have A : (sphericalCoord '' sphericalCoordDomain)ᶜ ⊆
      (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) : Set _) := by
    intro x hx
    by_contra h
    exact hx (mem_sphericalCoord_image h)
  have B : volume (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) :
      Set (Fin 3 → ℝ)) = 0 := by
    apply Measure.addHaar_submodule
    intro h
    have : (Pi.single 1 1 : Fin 3 → ℝ) ∈
        LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1) := by
      rw [h]; exact Submodule.mem_top
    simp at this
  simp only [ae_eq_univ]
  exact le_antisymm ((measure_mono A).trans (le_of_eq B)) bot_le

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The change of variables to spherical coordinates** on `ℝ³ = Fin 3 → ℝ`:
`∫ f = ∫_{(0,∞)×(0,π)×(−π,π)} r² sin θ f(r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
theorem integral_comp_sphericalCoord (f : (Fin 3 → ℝ) → F) :
    ∫ x, f x = ∫ p in sphericalCoordDomain, (p 0 ^ 2 * sin (p 1)) • f (sphericalCoord p) := by
  calc ∫ x, f x = ∫ x in sphericalCoord '' sphericalCoordDomain, f x := by
        rw [← setIntegral_univ]
        exact setIntegral_congr_set sphericalCoord_image_ae_eq_univ.symm
    _ = ∫ p in sphericalCoordDomain, |(fderivSphericalCoord p).det| • f (sphericalCoord p) :=
        integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_sphericalCoordDomain
          (fun p _ => (hasFDerivAt_sphericalCoord p).hasFDerivWithinAt)
          injOn_sphericalCoord f
    _ = _ := by
        refine setIntegral_congr_fun measurableSet_sphericalCoordDomain fun p hp => ?_
        rw [det_fderivSphericalCoord, abs_of_nonneg]
        exact mul_nonneg (sq_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hp.2.1.1.le hp.2.1.2.le)

/-- The measurable equivalence `(Fin 3 → ℝ) ≃ ℝ × ℝ × ℝ`, `p ↦ (p 0, p 1, p 2)`. -/
def finThreeArrowProd : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

/-- `finThreeArrowProd p = (p 0, p 1, p 2)`. -/
theorem finThreeArrowProd_apply (p : Fin 3 → ℝ) : finThreeArrowProd p = (p 0, p 1, p 2) := rfl

/-- The inverse `(a, b, c) ↦ ![a, b, c]`. -/
theorem finThreeArrowProd_symm_apply (q : ℝ × ℝ × ℝ) :
    finThreeArrowProd.symm q = ![q.1, q.2.1, q.2.2] := by
  apply finThreeArrowProd.injective
  rw [MeasurableEquiv.apply_symm_apply, finThreeArrowProd_apply]
  rfl

/-- `finThreeArrowProd` preserves the volume. -/
theorem measurePreserving_finThreeArrowProd :
    MeasurePreserving finThreeArrowProd volume volume :=
  (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).trans
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))

/-- **The change of variables to spherical coordinates**, on the product `ℝ × ℝ × ℝ`:
`∫_{ℝ³} f = ∫_{(0,∞)×(0,π)×(−π,π)} r² sin θ f(r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
theorem integral_comp_sphericalCoord_prod (f : (Fin 3 → ℝ) → F) :
    ∫ x, f x = ∫ q in Ioi (0 : ℝ) ×ˢ (Ioo 0 π ×ˢ Ioo (-π) π),
      (q.1 ^ 2 * sin q.2.1) • f (sphericalCoord ![q.1, q.2.1, q.2.2]) := by
  rw [integral_comp_sphericalCoord]
  have hpre : sphericalCoordDomain =
      finThreeArrowProd ⁻¹' (Ioi (0 : ℝ) ×ˢ (Ioo 0 π ×ˢ Ioo (-π) π)) := by
    ext p
    simp [sphericalCoordDomain, finThreeArrowProd_apply]
  rw [hpre, ← measurePreserving_finThreeArrowProd.setIntegral_preimage_emb
    finThreeArrowProd.measurableEmbedding]
  refine setIntegral_congr_fun (measurableSet_preimage finThreeArrowProd.measurable
    (measurableSet_Ioi.prod (measurableSet_Ioo.prod measurableSet_Ioo))) fun p _ => ?_
  have hp : ![(finThreeArrowProd p).1, (finThreeArrowProd p).2.1, (finThreeArrowProd p).2.2] =
      p := by
    rw [← finThreeArrowProd_symm_apply, MeasurableEquiv.symm_apply_apply]
  simp only [hp]
  rfl

end ClassicalAnalysis
