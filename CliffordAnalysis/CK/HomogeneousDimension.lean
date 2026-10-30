/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.HomogeneousBasis
public import CliffordAnalysis.Polynomial.HomogeneousDimension

/-!
# Dimension of homogeneous CK-monogenic polynomials

The explicit degree-`d` CK basis is indexed by a Clifford basis coordinate and
a spatial exponent vector of total degree `d`.  Counting that index set is a
boundary-data question, settled in
`CliffordAnalysis.Polynomial.HomogeneousDimension`; transporting the count
across the CK equivalence gives the classical closed dimension formula.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- Closed real-dimension formula for degree-`d` homogeneous CK-monogenic
polynomials. -/
theorem finrank_homogeneousCKMonogenic_closedForm (n d : ℕ) :
    Module.finrank ℝ ↥(homogeneousCKMonogenicSubmodule n d) =
      2 ^ n * (n + d - 1).choose d := by
  rw [finrank_homogeneousCKMonogenic_eq_pow_mul_natCard,
    natCard_homogeneousExponent]

end CliffordAnalysis
