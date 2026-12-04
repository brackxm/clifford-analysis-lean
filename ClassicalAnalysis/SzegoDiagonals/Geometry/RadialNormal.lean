/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialJacobian

@[expose] public section

/-!
# The actual outward normal of a radial perturbation

The sign of the normal is fixed by the derivative of the actual global
diffeomorphism.  In particular, the formulas below identify the outward
normal, not merely one of the two unit vectors perpendicular to the surface.
-/

noncomputable section

open Set InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingRadialNormal

open ExistingRadialFamily ExistingRadialJacobian ExistingShapeBridge

theorem fderiv_field {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    (x : Ambient m) :
    fderiv ℝ (P.field t) x = ∑ i : Fin 4, t i • fderiv ℝ (P.vectorField i) x := by
  have he : P.field t = ∑ i : Fin 4, t i • P.vectorField i := by
    ext y
    simp only [RadialProfiles.field, Finset.sum_apply, Pi.smul_apply]
  rw [he]
  exact (HasFDerivAt.sum (u := Finset.univ) (fun i _ =>
    (((P.smooth_vectorField i).differentiable (by simp)) x).hasFDerivAt.const_smul (t i))).fderiv

theorem fderiv_field_radial {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    (x : Ambient m) :
    fderiv ℝ (P.field t) x x =
      (P.radialIncrement t x + inner ℝ (radialSlope P t x) x) • x := by
  have h := radialDerivative_apply P t x x
  rw [radialDerivative, add_apply, ContinuousLinearMap.id_apply, ← fderiv_field] at h
  have hs : (1 + P.radialIncrement t x) • x +
      inner ℝ (radialSlope P t x) x • x =
      x + (P.radialIncrement t x + inner ℝ (radialSlope P t x) x) • x := by module
  exact add_left_cancel (h.trans hs)

/-- The radial factor in the determinant has positive sign for the actual
small perturbation of the identity. -/
theorem radial_factor_pos {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    (ht : (P.lipSum t : ℝ) < 1) {x : Ambient m}
    (hx : x ∈ (unitBallDomain m).boundary) :
    0 < 1 + P.radialIncrement t x + inner ℝ (radialSlope P t x) x := by
  have hnorm := norm_eq_one_of_mem_unitBall_boundary hx
  have hb := (fderiv ℝ (P.field t) x).le_opNorm x
  rw [fderiv_field_radial, norm_smul, hnorm, mul_one, mul_one,
    Real.norm_eq_abs] at hb
  have hop := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (P.field_lipschitz t)
  have hlow := neg_abs_le (P.radialIncrement t x + inner ℝ (radialSlope P t x) x)
  linarith

/-- The tangential part `∇ρ − ⟨∇ρ, x⟩ x` of the slope `∇ρ = ∑ᵢ tᵢ ∇bᵢ`. -/
def radialTangent {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    (x : Ambient m) : Ambient m :=
  radialSlope P t x - inner ℝ (radialSlope P t x) x • x

/-- The conormal `(1 + ρ(x)) x − (∇ρ − ⟨∇ρ, x⟩ x)` of the radially perturbed sphere, with `ρ = ∑ᵢ tᵢ
bᵢ`. -/
def radialConormal {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    (x : Ambient m) : Ambient m :=
  (1 + P.radialIncrement t x) • x - radialTangent P t x

theorem inner_radialConormal {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    {x : Ambient m} (hx : x ∈ (unitBallDomain m).boundary) :
    inner ℝ (radialConormal P t x) x = 1 + P.radialIncrement t x := by
  simp only [radialConormal, radialTangent, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_eq_one_of_mem_unitBall_boundary hx]
  ring

theorem radialConormal_ne_zero {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    (ht : (P.lipSum t : ℝ) < 1) {x : Ambient m}
    (hx : x ∈ (unitBallDomain m).boundary) : radialConormal P t x ≠ 0 := by
  intro hzero
  have h := inner_radialConormal P t hx
  rw [hzero, inner_zero_left] at h
  exact (radialRadius_pos P t ht hx).ne' h.symm

theorem inverse_adjoint_eq_radialConormal {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) (ht : (P.lipSum t : ℝ) < 1)
    {x : Ambient m} (hx : x ∈ (unitBallDomain m).boundary) :
    (((P.diffeo t ht).deriv x).symm : Ambient m →L[ℝ] Ambient m).adjoint x =
      ((1 + P.radialIncrement t x) *
        (1 + P.radialIncrement t x + inner ℝ (radialSlope P t x) x))⁻¹ •
          radialConormal P t x := by
  have hR := radialRadius_pos P t ht hx
  have hS := radial_factor_pos P t ht hx
  have he : ((P.diffeo t ht).deriv x : Ambient m →L[ℝ] Ambient m) =
      RadialJacobianFormula.radialLinear (1 + P.radialIncrement t x) x
        (radialSlope P t x) := by
    rw [diffeo_deriv_eq_radialDerivative, radialDerivative_eq]
    rfl
  rw [RadialJacobianFormula.inverse_adjoint_radialLinear _ hR.ne' _ _ he
    (norm_eq_one_of_mem_unitBall_boundary hx), radialConormal, radialTangent]
  have hs : (1 + P.radialIncrement t x) • x -
      (radialSlope P t x - inner ℝ (radialSlope P t x) x • x) =
      (1 + P.radialIncrement t x + inner ℝ (radialSlope P t x) x) • x -
        radialSlope P t x := by module
  rw [hs, smul_sub, smul_sub, smul_smul, smul_smul, mul_inv,
    mul_assoc, inv_mul_cancel₀ hS.ne', mul_one]

theorem normalized_pos_smul {m : ℕ} {a : ℝ} (ha : 0 < a) (v : Ambient m) :
    ‖a • v‖⁻¹ • (a • v) = ‖v‖⁻¹ • v := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_inv, smul_smul]
  congr 1
  field_simp

/-- The actual outward unit normal is the normalization of
`R * θ - ∇ₛR`. -/
theorem normal_radialDomain {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) (ht : (P.lipSum t : ℝ) < 1)
    {x : Ambient m} (hx : x ∈ (unitBallDomain m).boundary) :
    (P.domain (unitBallDomain m) t).normal ((1 + P.radialIncrement t x) • x) =
      ‖radialConormal P t x‖⁻¹ • radialConormal P t x := by
  rw [P.domain_eq_map _ ht, ← P.diffeo_apply t ht x, SmoothDomain.normal,
    gradient_map_eq_adjoint_symm]
  change ‖(((P.diffeo t ht).deriv x).symm : Ambient m →L[ℝ] Ambient m).adjoint
      (gradient (unitBallDefining m) x)‖⁻¹ •
    (((P.diffeo t ht).deriv x).symm : Ambient m →L[ℝ] Ambient m).adjoint
      (gradient (unitBallDefining m) x) = _
  rw [gradient_unitBallDefining, map_smul, inverse_adjoint_eq_radialConormal P t ht hx]
  simpa only [smul_smul, mul_assoc] using
    normalized_pos_smul (mul_pos (show (0 : ℝ) < 2 by norm_num)
      (inv_pos.mpr (mul_pos (radialRadius_pos P t ht hx) (radial_factor_pos P t ht hx))))
        (radialConormal P t x)

end ClassicalAnalysis.SzegoDiagonals.ExistingRadialNormal
