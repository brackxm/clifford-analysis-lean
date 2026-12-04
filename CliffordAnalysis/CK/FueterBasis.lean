/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Fueter
public import CliffordAnalysis.CK.HomogeneousEquivalence
public import CliffordAnalysis.Polynomial.DegreeOneBasis

/-!
# Explicit degree-one Fueter basis

Transporting the degree-one Clifford-coordinate boundary basis `e_S xᵢ` of
`CliffordAnalysis.Polynomial.DegreeOneBasis` through the degree-wise CK
equivalence gives a concrete basis of degree-one CK-monogenic polynomials. Its
vectors are the Clifford-coefficient Fueter polynomials

`e_S xᵢ - x₀ eᵢ e_S`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

/-- The explicit degree-one Fueter basis of CK-monogenic polynomials. -/
noncomputable def degreeOneCKFueterBasis (n : ℕ) :
    Module.Basis (Finset (Fin n) × Fin n) ℝ
      ↥(homogeneousCKMonogenicSubmodule n 1) :=
  (degreeOneCliffordBasis n).map
    (homogeneousCKExtensionLinearEquiv n 1)

/-- Each degree-one CK basis vector is the expected Clifford-coefficient
Fueter polynomial `e_S xᵢ - x₀ eᵢ e_S`. -/
@[simp]
theorem degreeOneCKFueterBasis_apply
    {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    (degreeOneCKFueterBasis n (s, i)).1 =
      CKPolynomial.tmul
          (euclideanCliffordBasis n s) (MvPolynomial.X (some i)) -
        CKPolynomial.tmul
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
            euclideanCliffordBasis n s)
          (MvPolynomial.X none) := by
  rw [degreeOneCKFueterBasis, Module.Basis.map_apply,
    homogeneousCKExtensionLinearEquiv_apply,
    degreeOneCliffordBasis_apply,
    ckExtension_tmul_X]

end CliffordAnalysis
