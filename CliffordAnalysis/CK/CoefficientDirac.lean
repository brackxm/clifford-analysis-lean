/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.TimeCoefficient

/-!
# CK Dirac operator on distinguished-variable coefficients

This file relates the coefficient representation of CK polynomials to the CK
Dirac operator.  Time differentiation shifts distinguished-variable
coefficients by one with the expected scalar factor, while spatial
partial differentiation and the spatial Dirac operator act coefficientwise.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- The `j`th spatial scalar coefficient of the `x₀` derivative is
`(j+1)` times the `(j+1)`st coefficient. -/
theorem ckTimeScalarCoefficient_pderiv_none
    {n : ℕ} (j : ℕ) (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckTimeScalarCoefficient n j (MvPolynomial.pderiv none p) =
      (j + 1 : ℝ) • ckTimeScalarCoefficient n (j + 1) p := by
  ext d
  rw [ckTimeScalarCoefficient_apply, ckTimeScalarCoefficient_apply,
    MvPolynomial.optionEquivLeft_coeff_coeff,
    MvPolynomial.coeff_pderiv, MvPolynomial.coeff_smul,
    MvPolynomial.optionEquivLeft_coeff_coeff]
  have hindex :
      d.optionElim j + Finsupp.single none 1 = d.optionElim (j + 1) := by
    ext o
    cases o with
    | none => simp
    | some i => simp
  rw [hindex]
  simp [mul_comm]

/-- Spatial scalar differentiation acts coefficientwise in `x₀`. -/
theorem ckTimeScalarCoefficient_pderiv_some
    {n : ℕ} (j : ℕ) (i : Fin n)
    (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckTimeScalarCoefficient n j (MvPolynomial.pderiv (some i) p) =
      MvPolynomial.pderiv i (ckTimeScalarCoefficient n j p) := by
  ext d
  rw [ckTimeScalarCoefficient_apply, ckTimeScalarCoefficient_apply,
    MvPolynomial.optionEquivLeft_coeff_coeff,
    MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    MvPolynomial.optionEquivLeft_coeff_coeff]
  have hindex :
      d.optionElim j + Finsupp.single (some i) 1 =
        (d + Finsupp.single i 1).optionElim j := by
    ext o
    cases o with
    | none => simp
    | some k => simp [Finsupp.single_apply]
  rw [hindex]
  simp

/-- Time differentiation shifts Clifford-valued time coefficients. -/
theorem ckTimeCoefficient_timeDerivative
    {n : ℕ} (j : ℕ) (f : CKPolynomial n) :
    ckTimeCoefficient j (ckTimeDerivative f) =
      (j + 1 : ℝ) • ckTimeCoefficient (j + 1) f := by
  rcases f with f
  induction f using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, hx, hy, smul_add]
  | tmul a p =>
      change CliffordPolynomial.tmul a
          (ckTimeScalarCoefficient n j (MvPolynomial.pderiv none p)) =
        (j + 1 : ℝ) •
          CliffordPolynomial.tmul a (ckTimeScalarCoefficient n (j + 1) p)
      rw [ckTimeScalarCoefficient_pderiv_none]
      simp [CliffordPolynomial.tmul]

/-- Spatial partial differentiation acts coefficientwise on CK polynomials. -/
theorem ckTimeCoefficient_spatialPartialDerivative
    {n : ℕ} (j : ℕ) (i : Fin n) (f : CKPolynomial n) :
    ckTimeCoefficient j (ckSpatialPartialDerivative i f) =
      polynomialPartialDerivative i (ckTimeCoefficient j f) := by
  rcases f with f
  induction f using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, hx, hy]
  | tmul a p =>
      change CliffordPolynomial.tmul a
          (ckTimeScalarCoefficient n j (MvPolynomial.pderiv (some i) p)) =
        CliffordPolynomial.tmul a
          (MvPolynomial.pderiv i (ckTimeScalarCoefficient n j p))
      rw [ckTimeScalarCoefficient_pderiv_some]

/-- The spatial CK Dirac operator acts coefficientwise. -/
theorem ckTimeCoefficient_spatialDirac
    {n : ℕ} (j : ℕ) (f : CKPolynomial n) :
    ckTimeCoefficient j (ckSpatialDirac f) =
      polynomialDirac (ckTimeCoefficient j f) := by
  rw [ckSpatialDirac_eq_sum, polynomialDirac_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, ckTimeCoefficient_spatialPartialDerivative]

/-- Coefficient formula for the full CK Dirac operator. -/
theorem ckTimeCoefficient_ckDirac
    {n : ℕ} (j : ℕ) (f : CKPolynomial n) :
    ckTimeCoefficient j (ckDirac f) =
      (j + 1 : ℝ) • ckTimeCoefficient (j + 1) f +
        polynomialDirac (ckTimeCoefficient j f) := by
  rw [ckDirac, map_add, ckTimeCoefficient_timeDerivative,
    ckTimeCoefficient_spatialDirac]

/-- A CK-monogenic polynomial satisfies the expected coefficient recurrence. -/
theorem ckTimeCoefficient_recurrence
    {n : ℕ} (f : CKPolynomial n) (hf : ckDirac f = 0) (j : ℕ) :
    (j + 1 : ℝ) • ckTimeCoefficient (j + 1) f +
        polynomialDirac (ckTimeCoefficient j f) = 0 := by
  have h := congrArg (fun g : CKPolynomial n => ckTimeCoefficient j g) hf
  simpa only [ckTimeCoefficient_ckDirac, map_zero] using h

end CliffordAnalysis
