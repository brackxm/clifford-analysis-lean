/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.CliffordHermite
public import CliffordAnalysis.Examples.Angular

/-!
# `H₂(1) = x² + n`: the sign of the Clifford–Hermite closed form

The smallest even Clifford–Hermite polynomial, computed from the closed form
`cliffordHermite_eq_hermiteSum` at `p = 1`, `k = 0`, `M = 1`:
`H₂(1) = (x − D)² 1 = x² + n`, with leading coefficient `1` and constant term `+n`.

[DSS92, III.1.2.4, Theorem 2 (i), p. 309] gives `H_{2p,m,k} = (−2)^p (m/2 + k)_p ₁F₁(−p; m/2 + k;
−x²/2)`, which at `p = 1`, `k = 0` is `−x² − m`: the negative of the value here.  The source's own
definition `H_n = (x − ∂)^n P_k` (Theorem 2 (ii), p. 305) and its statement that the leading
coefficient is `1` (p. 305) both agree with this file, so the factor should read `2^p`
(`hermiteCoeff_eq_ascPochhammer`).
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

namespace Examples

open ClassicalAnalysis

/-- **`H₂(1) = x² + n`**. -/
theorem cliffordHermite_two_polynomialOne (n : ℕ) :
    cliffordHermite 2 (polynomialOne n) =
      polynomialPositionPower 2 (polynomialOne n) + (n : ℝ) • polynomialOne n := by
  have h := (cliffordHermite_eq_hermiteSum (polynomialOne_mem_degree_zero n)
    (polynomialMonogenic_one n) 1).1
  rw [show 2 * 1 = 2 from rfl] at h
  rw [h, hermiteEvenSum, Finset.sum_range_succ, Finset.sum_range_one, hermiteCoeff_self]
  simp [hermiteCoeff, hermiteFactor, add_comm]

end Examples

end CliffordAnalysis
