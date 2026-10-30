/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.FueterMonomial
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# CK/Fueter product

Polynomial CK-monogenic functions are not closed under the ambient pointwise
product.  The natural product transported through the Cauchy--Kovalevskaya
bijection is obtained by multiplying boundary data and applying CK extension
again.  This product is associative and gives the expected constructive rule
on Fueter monomials:

`F_{a,α} ⋆ F_{b,β} = F_{ab,α+β}`.

This is the Cauchy–Kowalewski product of [BDS82, 14.11]; [BDS82, 14.12] lists associativity
(`ckProduct_assoc`), the unit (`ckProductOne_ckProduct_of_monogenic`) and the algebra structure
(`ckMonogenicAlgebra` in `CliffordAnalysis/CK/Algebra.lean`). It is not commutative
([BDS82, 14.12 (ii)] needs commuting restrictions). The monomial rule is [BDS82, 14.13.3–14.13.4]
in the book's normalization `V_α = CK(x^α/α!)` with right coefficients
(`CliffordAnalysis/CK/ProductExpansion.lean`); in the form above and the algebra isomorphism
`ckExtensionAlgEquiv` it is not in [BDS82].
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- The CK/Fueter product: multiply boundary values and take the canonical CK
extension of the result.

This is **not** the ambient pointwise product of the ring `CKPolynomial n`, and
the two genuinely differ (`CliffordAnalysis.Examples.ckProduct_ne_ambient_mul` in
`CliffordAnalysis/Examples/AmbientProduct.lean`).  It is installed as `*` on
`ckMonogenicSubmodule n` in `CliffordAnalysis/CK/Algebra.lean`, which makes the
coercion out of that submodule non-multiplicative; see the
docstring of `CliffordAnalysis.ckMonogenicMul` for the full warning.

Note also that `ckProduct` is *total*: it is defined on all of `CKPolynomial n`,
not just on monogenics, and it factors through `ckBoundaryEval`.  For an
arbitrary `F` it therefore discards everything about the `x₀`-dependence of its
arguments — `ckProduct F G = ckProduct (ckExtension (ckBoundaryEval F)) …` — so
the algebraic laws below (`ckProduct_assoc`, `ckProduct_add_left`, …) are only
informative when both arguments are CK-monogenic. -/
def ckProduct {n : ℕ} (F G : CKPolynomial n) : CKPolynomial n :=
  ckExtension (ckBoundaryEval F * ckBoundaryEval G)

/-- The CK product is always CK-monogenic. -/
@[simp]
theorem ckDirac_ckProduct
    {n : ℕ} (F G : CKPolynomial n) :
    ckDirac (ckProduct F G) = 0 := by
  exact ckDirac_ckExtension _

/-- Boundary evaluation turns the CK product into the ordinary boundary
product. -/
@[simp]
theorem ckBoundaryEval_ckProduct
    {n : ℕ} (F G : CKPolynomial n) :
    ckBoundaryEval (ckProduct F G) =
      ckBoundaryEval F * ckBoundaryEval G := by
  simp [ckProduct]

/-- On canonical CK extensions, the CK product is exactly transported boundary
multiplication. -/
@[simp]
theorem ckProduct_ckExtension
    {n : ℕ} (f g : CliffordPolynomial n) :
    ckProduct (ckExtension f) (ckExtension g) = ckExtension (f * g) := by
  simp [ckProduct]

/-- The CK product is associative. -/
theorem ckProduct_assoc
    {n : ℕ} (F G H : CKPolynomial n) :
    ckProduct (ckProduct F G) H =
      ckProduct F (ckProduct G H) := by
  simp [ckProduct, mul_assoc]

/-- The CK product is additive in its left argument. -/
theorem ckProduct_add_left
    {n : ℕ} (F G H : CKPolynomial n) :
    ckProduct (F + G) H = ckProduct F H + ckProduct G H := by
  simp [ckProduct, add_mul, ckExtension_add]

/-- The CK product is additive in its right argument. -/
theorem ckProduct_add_right
    {n : ℕ} (F G H : CKPolynomial n) :
    ckProduct F (G + H) = ckProduct F G + ckProduct F H := by
  simp [ckProduct, mul_add, ckExtension_add]

/-- The CK product annihilates a zero left argument. -/
@[simp]
theorem ckProduct_zero_left
    {n : ℕ} (F : CKPolynomial n) :
    ckProduct 0 F = 0 := by
  simp [ckProduct, ckExtension_zero]

/-- The CK product annihilates a zero right argument. -/
@[simp]
theorem ckProduct_zero_right
    {n : ℕ} (F : CKPolynomial n) :
    ckProduct F 0 = 0 := by
  simp [ckProduct, ckExtension_zero]

/-- The CK product commutes with real scalar multiplication in its left
argument. -/
theorem ckProduct_real_smul_left
    {n : ℕ} (c : ℝ) (F G : CKPolynomial n) :
    ckProduct (c • F) G = c • ckProduct F G := by
  rw [ckProduct, ckProduct, ckBoundaryEval_real_smul, smul_mul_assoc,
    ckExtension_real_smul]

/-- The CK product commutes with real scalar multiplication in its right
argument. -/
theorem ckProduct_real_smul_right
    {n : ℕ} (c : ℝ) (F G : CKPolynomial n) :
    ckProduct F (c • G) = c • ckProduct F G := by
  rw [ckProduct, ckProduct, ckBoundaryEval_real_smul, mul_smul_comm,
    ckExtension_real_smul]

/-- The CK extension of the boundary unit. -/
def ckProductOne (n : ℕ) : CKPolynomial n :=
  ckExtension (1 : CliffordPolynomial n)

/-- Boundary evaluation sends the ambient unit to the boundary unit. -/
@[simp]
theorem ckBoundaryEval_one {n : ℕ} :
    ckBoundaryEval (1 : CKPolynomial n) = 1 := by
  change ckBoundaryEval (CKPolynomial.tmul 1 1) = 1
  rw [ckBoundaryEval_tmul]
  simp [ckBoundaryScalarEval, CliffordPolynomial.tmul,
    Algebra.TensorProduct.one_def]

/-- The ambient unit is CK-monogenic. -/
@[simp]
theorem ckDirac_one {n : ℕ} : ckDirac (1 : CKPolynomial n) = 0 := by
  have h : (1 : CKPolynomial n) = CKPolynomial.tmul 1 1 :=
    Algebra.TensorProduct.one_def
  rw [ckDirac, h, ckSpatialDirac_eq_sum, ckTimeDerivative_tmul,
    MvPolynomial.pderiv_one]
  simp [CKPolynomial.tmul, ckSpatialPartialDerivative]

/-- **The transported unit is the ambient unit**: `CK(1) = 1`.  The constant `1` is
CK-monogenic with boundary value `1`, so CK uniqueness identifies it with `ckExtension 1`; the
CK series of `1` stops at order zero because `D̲ 1 = 0`.  So the unit of the CK/Fueter algebra
(`ckMonogenicOne`) is not a second semantic trap beside its product. -/
theorem ckProductOne_eq_one (n : ℕ) : ckProductOne n = (1 : CKPolynomial n) :=
  (ckExtension_unique 1 1 ckDirac_one ckBoundaryEval_one).symm

/-- The transported unit is a left identity on CK-monogenic polynomials. -/
theorem ckProductOne_ckProduct_of_monogenic
    {n : ℕ} (F : CKPolynomial n) (hF : ckDirac F = 0) :
    ckProduct (ckProductOne n) F = F := by
  simpa [ckProduct, ckProductOne] using
    (eq_ckExtension_ckBoundaryEval_of_ckDirac_eq_zero F hF).symm

/-- The transported unit is a right identity on CK-monogenic polynomials. -/
theorem ckProduct_ckProductOne_of_monogenic
    {n : ℕ} (F : CKPolynomial n) (hF : ckDirac F = 0) :
    ckProduct F (ckProductOne n) = F := by
  simpa [ckProduct, ckProductOne] using
    (eq_ckExtension_ckBoundaryEval_of_ckDirac_eq_zero F hF).symm

/-- Multiplication rule for CK/Fueter monomials:

`F_{a,α} ⋆ F_{b,β} = F_{ab,α+β}`.
-/
@[simp]
theorem ckProduct_ckFueterMonomial
    {n : ℕ}
    (a b : EuclideanCliffordAlgebra n)
    (α β : Fin n →₀ ℕ) :
    ckProduct (ckFueterMonomial a α) (ckFueterMonomial b β) =
      ckFueterMonomial (a * b) (α + β) := by
  simp [ckProduct, ckFueterMonomial, CliffordPolynomial.tmul,
    Algebra.TensorProduct.tmul_mul_tmul]

/-- Higher Fueter monomials are generated recursively by CK product with the
unit-coefficient degree-one monomials. -/
theorem ckProduct_ckFueterMonomial_single_right
    {n : ℕ}
    (a : EuclideanCliffordAlgebra n)
    (α : Fin n →₀ ℕ) (i : Fin n) :
    ckProduct (ckFueterMonomial a α)
        (ckFueterMonomial 1 (Finsupp.single i 1)) =
      ckFueterMonomial a (α + Finsupp.single i 1) := by
  simp

end CliffordAnalysis
