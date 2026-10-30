/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.CoefficientDirac
public import CliffordAnalysis.CK.Extension

/-!
# Uniqueness of polynomial Cauchy–Kovalevskaya extension

The CK equation determines all distinguished-variable coefficients recursively
from the boundary coefficient.  Since the coefficient representation is
injective, two CK-monogenic polynomials with the same boundary value are equal.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- Two polynomial solutions of the CK equation with the same boundary value
are equal. -/
theorem eq_of_ckDirac_eq_zero_of_ckBoundaryEval_eq
    {n : ℕ} {f g : CKPolynomial n}
    (hf : ckDirac f = 0) (hg : ckDirac g = 0)
    (hboundary : ckBoundaryEval f = ckBoundaryEval g) :
    f = g := by
  apply ckTimeCoefficient_ext
  intro j
  induction j with
  | zero =>
      simpa only [ckTimeCoefficient_zero_eq_ckBoundaryEval] using hboundary
  | succ j ih =>
      have hfrec := ckTimeCoefficient_recurrence f hf j
      have hgrec := ckTimeCoefficient_recurrence g hg j
      have hdirac :
          polynomialDirac (ckTimeCoefficient j f) =
            polynomialDirac (ckTimeCoefficient j g) :=
        congrArg polynomialDirac ih
      rw [hdirac] at hfrec
      have hsmul :
          (j + 1 : ℝ) • ckTimeCoefficient (j + 1) f =
            (j + 1 : ℝ) • ckTimeCoefficient (j + 1) g :=
        (eq_neg_of_add_eq_zero_left hfrec).trans
          (eq_neg_of_add_eq_zero_left hgrec).symm
      have hj : (j + 1 : ℝ) ≠ 0 := by
        positivity
      have hinv := congrArg
        (fun h : CliffordPolynomial n => ((j + 1 : ℝ)⁻¹) • h) hsmul
      simpa only [smul_smul, inv_mul_cancel₀ hj, one_smul,
        Nat.succ_eq_add_one] using hinv

/-- Every polynomial CK-monogenic polynomial is the canonical CK extension of
its boundary value. -/
theorem eq_ckExtension_ckBoundaryEval_of_ckDirac_eq_zero
    {n : ℕ} (f : CKPolynomial n) (hf : ckDirac f = 0) :
    f = ckExtension (ckBoundaryEval f) := by
  apply eq_of_ckDirac_eq_zero_of_ckBoundaryEval_eq
  · exact hf
  · exact ckDirac_ckExtension (ckBoundaryEval f)
  · simp

/-- The finite polynomial CK extension is the unique CK-monogenic polynomial
with the prescribed boundary datum. -/
theorem ckExtension_unique
    {n : ℕ} (f : CliffordPolynomial n) (F : CKPolynomial n)
    (hF : ckDirac F = 0) (hboundary : ckBoundaryEval F = f) :
    F = ckExtension f := by
  calc
    F = ckExtension (ckBoundaryEval F) :=
      eq_ckExtension_ckBoundaryEval_of_ckDirac_eq_zero F hF
    _ = ckExtension f := by rw [hboundary]

end CliffordAnalysis
