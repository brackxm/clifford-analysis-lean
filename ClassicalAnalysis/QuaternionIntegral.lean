/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Quaternion
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrals of quaternion-valued functions

Bochner integrals with values in the real quaternions `ℍ`: left and right multiplication by a
constant, real-valued integrands, the real part and the conjugation commute with the integral.

## Main results

* `integral_quaternion_mul_left`, `integral_quaternion_mul_right` — `∫ q f = q ∫ f` and
  `∫ f q = (∫ f) q` for integrable `f`;
* `integral_re_quaternion` — `∫ Re F = Re ∫ F` for integrable `F`;
* `quaternionCoeLinearIsometry`, `integral_coe_quaternion` — `∫ (f : ℍ) = (∫ f : ℍ)` for real `f`;
* `re_integral_quaternion_eq_zero` — the integral of a pure-quaternion-valued function is pure;
* `quaternionStarLinearIsometryEquiv`, `integral_star_quaternion` — `∫ F̄ = \overline{∫ F}`;
* `quaternion_star_mul_self_eq_norm_sq_smul_one` — `q̄ q = |q|²`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ClassicalAnalysis

/-- `∫ q φ = q ∫ φ` for an integrable `ℍ`-valued `φ`. -/
theorem integral_quaternion_mul_left {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (q : Quaternion ℝ) {φ : α → Quaternion ℝ} (hφ : Integrable φ μ) :
    ∫ y, q * φ y ∂μ = q * ∫ y, φ y ∂μ :=
  (ContinuousLinearMap.mul ℝ (Quaternion ℝ) q).integral_comp_comm hφ

/-- `∫ φ q = (∫ φ) q` for an integrable `ℍ`-valued `φ`. -/
theorem integral_quaternion_mul_right {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (q : Quaternion ℝ) {φ : α → Quaternion ℝ} (hφ : Integrable φ μ) :
    ∫ y, φ y * q ∂μ = (∫ y, φ y ∂μ) * q :=
  ((ContinuousLinearMap.mul ℝ (Quaternion ℝ)).flip q).integral_comp_comm hφ

/-- `∫ Re F = Re ∫ F` for an integrable `ℍ`-valued `F`. -/
theorem integral_re_quaternion {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → Quaternion ℝ} (hF : Integrable F μ) : ∫ a, (F a).re ∂μ = (∫ a, F a ∂μ).re :=
  ((QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)).toContinuousLinearMap).integral_comp_comm hF

/-- The real numbers in `ℍ`, as a linear isometry. -/
def quaternionCoeLinearIsometry : ℝ →ₗᵢ[ℝ] Quaternion ℝ where
  toLinearMap := Algebra.linearMap ℝ (Quaternion ℝ)
  norm_map' r := Quaternion.norm_coe r

/-- `∫ (f : ℍ) = (∫ f : ℍ)` for a real function, with no integrability hypothesis. -/
theorem integral_coe_quaternion {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → ℝ) :
    ∫ x, (f x : Quaternion ℝ) ∂μ = ((∫ x, f x ∂μ : ℝ) : Quaternion ℝ) :=
  quaternionCoeLinearIsometry.integral_comp_comm f

/-- The integral of a pure-quaternion-valued function is a pure quaternion. -/
theorem re_integral_quaternion_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → Quaternion ℝ}
    (h : ∀ x, (f x).re = 0) : (∫ x, f x ∂μ).re = 0 := by
  by_cases hf : Integrable f μ
  · have := (LinearMap.toContinuousLinearMap
      (QuaternionAlgebra.reₗ (-1 : ℝ) (0 : ℝ) (-1 : ℝ))).integral_comp_comm hf
    simp only [LinearMap.coe_toContinuousLinearMap', QuaternionAlgebra.reₗ_apply, h,
      integral_zero] at this
    exact this.symm
  · rw [integral_undef hf]; rfl

/-- The quaternion conjugation as a linear isometry equivalence. -/
def quaternionStarLinearIsometryEquiv : Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ where
  toFun := star
  invFun := star
  map_add' := star_add
  map_smul' c q := Quaternion.star_smul c q
  left_inv := star_star
  right_inv := star_star
  norm_map' q := Quaternion.norm_star q

/-- `∫ F̄ = \overline{∫ F}`, with no integrability hypothesis. -/
theorem integral_star_quaternion {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : X → Quaternion ℝ) :
    ∫ x, star (f x) ∂μ = star (∫ x, f x ∂μ) :=
  quaternionStarLinearIsometryEquiv.toLinearIsometry.integral_comp_comm f

/-- `q̄ q = |q|²`. -/
theorem quaternion_star_mul_self_eq_norm_sq_smul_one (q : Quaternion ℝ) :
    star q * q = (‖q‖ ^ 2) • (1 : Quaternion ℝ) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
  ext <;> simp

end ClassicalAnalysis
