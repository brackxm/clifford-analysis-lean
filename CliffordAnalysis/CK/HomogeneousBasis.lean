/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.HomogeneousEquivalence
public import CliffordAnalysis.Polynomial.HomogeneousBasis

/-!
# Explicit fixed-degree CK-monogenic bases

The degree-wise CK linear equivalence transports the explicit homogeneous
Clifford-monomial boundary basis of
`CliffordAnalysis.Polynomial.HomogeneousBasis` to homogeneous CK-monogenic
polynomials, so each fixed-degree CK-monogenic space is finite-dimensional with
the same real dimension as its boundary-data space.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- Explicit degree-`d` CK-monogenic basis, obtained by finite CK extension of
the homogeneous Clifford-monomial boundary basis. -/
noncomputable def homogeneousCKMonogenicMonomialBasis (n d : ℕ) :
    Module.Basis (Finset (Fin n) × HomogeneousExponent n d) ℝ
      ↥(homogeneousCKMonogenicSubmodule n d) :=
  (homogeneousCliffordMonomialBasis n d).map
    (homogeneousCKExtensionLinearEquiv n d)

/-- A fixed-degree CK basis vector is exactly the finite CK extension of the
corresponding Clifford-monomial boundary vector. -/
@[simp]
theorem homogeneousCKMonogenicMonomialBasis_apply
    {n d : ℕ} (s : Finset (Fin n)) (a : HomogeneousExponent n d) :
    (homogeneousCKMonogenicMonomialBasis n d (s, a)).1 =
      ckExtension
        (CliffordPolynomial.tmul
          (euclideanCliffordBasis n s)
          (MvPolynomial.monomial a.1 1)) := by
  rw [homogeneousCKMonogenicMonomialBasis, Module.Basis.map_apply,
    homogeneousCKExtensionLinearEquiv_apply,
    homogeneousCliffordMonomialBasis_apply]

/-- Each fixed-degree CK-monogenic space is finite-dimensional. -/
noncomputable instance homogeneousCKMonogenicModuleFinite (n d : ℕ) :
    Module.Finite ℝ ↥(homogeneousCKMonogenicSubmodule n d) :=
  Module.Finite.of_basis (homogeneousCKMonogenicMonomialBasis n d)

/-- The real dimension of the degree-`d` CK-monogenic space is the cardinality
of the same explicit index set. -/
@[simp]
theorem finrank_homogeneousCKMonogenic (n d : ℕ) :
    Module.finrank ℝ ↥(homogeneousCKMonogenicSubmodule n d) =
      Nat.card (Finset (Fin n) × HomogeneousExponent n d) := by
  rw [Module.finrank_eq_nat_card_basis (homogeneousCKMonogenicMonomialBasis n d)]

/-- Degree-wise CK extension preserves real dimension. -/
theorem finrank_homogeneousCKMonogenic_eq_boundary (n d : ℕ) :
    Module.finrank ℝ ↥(homogeneousCKMonogenicSubmodule n d) =
      Module.finrank ℝ (HomogeneousCliffordPolynomial n d) := by
  rw [finrank_homogeneousCKMonogenic, finrank_homogeneousCliffordPolynomial]

/-- Splitting the explicit index set shows the Clifford factor contributes
`2^n` basis vectors. -/
theorem finrank_homogeneousCKMonogenic_eq_pow_mul_natCard (n d : ℕ) :
    Module.finrank ℝ ↥(homogeneousCKMonogenicSubmodule n d) =
      2 ^ n * Nat.card (HomogeneousExponent n d) := by
  rw [finrank_homogeneousCKMonogenic, Nat.card_prod]
  have hcliff : Nat.card (Finset (Fin n)) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
  rw [hcliff]

end CliffordAnalysis
