/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic

@[expose] public section

/-!
# Determinant and normal factor for a radial boundary map

The derivative of x ↦ R(x)x has the rank-one form R I + x ⊗ ∇R.
These finite-dimensional identities are independent of Szegő kernels.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace ClassicalAnalysis.SzegoDiagonals.RadialJacobianFormula

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem det_id_add_smulRight (f : V →ₗ[ℝ] ℝ) (x : V) :
    LinearMap.det (LinearMap.id + f.smulRight x) = 1 + f x := by
  classical
  let b := Module.finBasis ℝ V
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_smulRight, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  change (∑ i, f (b i) * b.repr x i) = f x
  conv_rhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The linear map `z ↦ R z + ⟨v, z⟩ x`, the differential of a radial boundary map. -/
def radialLinear (R : ℝ) (x v : V) : V →L[ℝ] V :=
  R • ContinuousLinearMap.id ℝ V + (innerSL ℝ v).smulRight x

omit [FiniteDimensional ℝ V] in
theorem radialLinear_apply (R : ℝ) (x v z : V) :
    radialLinear R x v z = R • z + (inner ℝ v z) • x := rfl

theorem det_radialLinear {R : ℝ} (hR : R ≠ 0) (x v : V) :
    (radialLinear R x v).det =
      R ^ Module.finrank ℝ V * (1 + (inner ℝ v x) / R) := by
  have heq : (radialLinear R x v : V →ₗ[ℝ] V) =
      R • (LinearMap.id + R⁻¹ • (innerSL ℝ v).toLinearMap.smulRight x) := by
    ext z
    simp [radialLinear, smul_add, smul_smul, hR]
  rw [ContinuousLinearMap.det, heq, LinearMap.det_smul]
  congr 1
  have hs : R⁻¹ • (innerSL ℝ v).toLinearMap.smulRight x =
      (R⁻¹ • (innerSL ℝ v).toLinearMap).smulRight x := by
    ext z
    simp [smul_smul]
  rw [hs, det_id_add_smulRight]
  simp [div_eq_mul_inv, mul_comm]

omit [FiniteDimensional ℝ V] in
theorem radial_factor_ne_zero (e : V ≃L[ℝ] V) {R : ℝ} (x v : V)
    (he : (e : V →L[ℝ] V) = radialLinear R x v) (hx : ‖x‖ = 1) :
    R + inner ℝ v x ≠ 0 := by
  intro hz
  have hex : e x = 0 := by
    rw [← ContinuousLinearEquiv.coe_coe, he, radialLinear_apply, ← add_smul, hz, zero_smul]
  have hxz := e.injective (hex.trans e.map_zero.symm)
  simp [hxz] at hx

theorem inverse_adjoint_radialLinear (e : V ≃L[ℝ] V) {R : ℝ} (hR : R ≠ 0)
    (x v : V) (he : (e : V →L[ℝ] V) = radialLinear R x v) (hx : ‖x‖ = 1) :
    (e.symm : V →L[ℝ] V).adjoint x =
      R⁻¹ • (x - (R + inner ℝ v x)⁻¹ • v) := by
  have hb := radial_factor_ne_zero e x v he hx
  apply ext_inner_right ℝ
  intro z
  obtain ⟨y, rfl⟩ := e.surjective z
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  have hey : e y = R • y + (inner ℝ v y) • x := congrArg (fun A : V →L[ℝ] V => A y) he
  rw [hey]
  simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, real_inner_self_eq_norm_sq, hx, one_pow]
  have hb' : R + inner ℝ x v ≠ 0 := by simpa [real_inner_comm] using hb
  field_simp [hR, hb, hb']
  ring

theorem det_radialLinear_factor {R : ℝ} (hR : R ≠ 0)
    (hd : 0 < Module.finrank ℝ V) (x v : V) :
    (radialLinear R x v).det =
      R ^ (Module.finrank ℝ V - 1) * (R + inner ℝ v x) := by
  rw [det_radialLinear hR]
  have hd' : Module.finrank ℝ V = (Module.finrank ℝ V - 1) + 1 := by omega
  conv_lhs => rw [hd', pow_succ]
  field_simp

omit [FiniteDimensional ℝ V] in
theorem norm_tangential_sq (x v : V) (hx : ‖x‖ = 1) :
    ‖v - (inner ℝ v x) • x‖ ^ 2 = ‖v‖ ^ 2 - (inner ℝ v x) ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, hx]
  ring

theorem inverse_adjoint_norm_sq (e : V ≃L[ℝ] V) {R : ℝ} (hR : R ≠ 0)
    (x v : V) (he : (e : V →L[ℝ] V) = radialLinear R x v) (hx : ‖x‖ = 1) :
    ‖(e.symm : V →L[ℝ] V).adjoint x‖ ^ 2 =
      R⁻¹ ^ 2 * (1 + (R + inner ℝ v x)⁻¹ ^ 2 * ‖v‖ ^ 2 -
        2 * (R + inner ℝ v x)⁻¹ * (inner ℝ v x)) := by
  rw [inverse_adjoint_radialLinear e hR x v he hx, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, norm_sub_sq_real, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, real_inner_smul_right, hx, real_inner_comm x v]
  ring

/-- The complete surface-Jacobian factor for an invertible radial first jet. -/
theorem radial_surfaceJacobian (e : V ≃L[ℝ] V) {R : ℝ} (hR : 0 < R)
    (hd : 0 < Module.finrank ℝ V) (x v : V)
    (he : (e : V →L[ℝ] V) = radialLinear R x v) (hx : ‖x‖ = 1) :
    ‖(e.symm : V →L[ℝ] V).adjoint x‖ * |(e : V →L[ℝ] V).det| =
      R ^ (Module.finrank ℝ V - 1) *
        Real.sqrt (1 + ‖v - (inner ℝ v x) • x‖ ^ 2 / R ^ 2) := by
  have hb := radial_factor_ne_zero e x v he hx
  have hdet : (e : V →L[ℝ] V).det =
      R ^ (Module.finrank ℝ V - 1) * (R + inner ℝ v x) := by
    rw [he, det_radialLinear_factor hR.ne' hd]
  have hs :
      (‖(e.symm : V →L[ℝ] V).adjoint x‖ * |(e : V →L[ℝ] V).det|) ^ 2 =
        (R ^ (Module.finrank ℝ V - 1)) ^ 2 *
          (1 + ‖v - (inner ℝ v x) • x‖ ^ 2 / R ^ 2) := by
    rw [mul_pow, sq_abs, inverse_adjoint_norm_sq e hR.ne' x v he hx,
      hdet, mul_pow, norm_tangential_sq x v hx]
    field_simp
    ring
  have hroot :
      (R ^ (Module.finrank ℝ V - 1) *
        Real.sqrt (1 + ‖v - (inner ℝ v x) • x‖ ^ 2 / R ^ 2)) ^ 2 =
        (R ^ (Module.finrank ℝ V - 1)) ^ 2 *
          (1 + ‖v - (inner ℝ v x) • x‖ ^ 2 / R ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hl : 0 ≤ ‖(e.symm : V →L[ℝ] V).adjoint x‖ *
      |(e : V →L[ℝ] V).det| := by positivity
  have hr : 0 ≤ R ^ (Module.finrank ℝ V - 1) *
      Real.sqrt (1 + ‖v - (inner ℝ v x) • x‖ ^ 2 / R ^ 2) := by positivity
  nlinarith

end ClassicalAnalysis.SzegoDiagonals.RadialJacobianFormula
