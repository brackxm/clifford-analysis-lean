/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.HermiteNorm
public import CliffordAnalysis.Examples.Angular

/-!
# The Clifford–Hermite norms in the smallest cases

`hermiteInner_cliffordHermite_one_self` evaluated where the integrals can be done by hand, so the
`Γ` bookkeeping of the closed form is checked against numbers.

* `n = 1`, `s = 1`: `H₁(1) = x = x₁e₁`, `x̄ x = x₁²`, and `∫ t² e^{−t²/2} dt = √(2π)`.
* `n = 1`, `s = 2`: `H₂(1) = x² + 1 = 1 − x₁²` (`Examples.cliffordHermite_two_polynomialOne`), and
  `∫ (1 − t²)² e^{−t²/2} dt = (1 − 2 + 3) √(2π) = 2√(2π)`.
* `n = 2`, `s = 2`: `H₂(1) = 2 − |x|²`, and in polar coordinates
  `2π ∫₀^∞ (2 − r²)² r e^{−r²/2} dr = 2π (4 − 8 + 8) = 8π`.

These are also the values of [DSS92, III.1.2.3, Theorem 6, p. 306] at `k = 0`, `m = n`:
`γ_{2,1,0} = 2^{5/2} π^{1/2} Γ(3/2)/Γ(1/2) = 2√(2π)` and `γ_{2,2,0} = 2³ π Γ(2)/Γ(1) = 8π`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

namespace Examples

/-- `Γ(3/2) = Γ(1/2)/2`. -/
theorem gamma_three_halves : Real.Gamma (3 / 2) = Real.Gamma (1 / 2) / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  ring

/-- `⟨H₁(1), H₁(1)⟩ = √(2π)` on `ℝ¹`. -/
theorem hermiteInner_cliffordHermite_one_polynomialOne_one :
    hermiteInner (cliffordHermite 1 (polynomialOne 1)) (cliffordHermite 1 (polynomialOne 1)) =
      Real.sqrt (2 * Real.pi) • (1 : EuclideanCliffordAlgebra 1) := by
  rw [hermiteInner_cliffordHermite_one_self (by norm_num) 1]
  congr 1
  have hΓ : Real.Gamma (1 / 2) ≠ 0 := by
    rw [Real.Gamma_one_half_eq]; positivity
  norm_num
  rw [gamma_three_halves]
  field_simp

/-- `⟨H₂(1), H₂(1)⟩ = 2√(2π)` on `ℝ¹`. -/
theorem hermiteInner_cliffordHermite_two_polynomialOne_one :
    hermiteInner (cliffordHermite 2 (polynomialOne 1)) (cliffordHermite 2 (polynomialOne 1)) =
      (2 * Real.sqrt (2 * Real.pi)) • (1 : EuclideanCliffordAlgebra 1) := by
  rw [hermiteInner_cliffordHermite_one_self (by norm_num) 2]
  congr 1
  have hΓ : Real.Gamma (1 / 2) ≠ 0 := by
    rw [Real.Gamma_one_half_eq]; positivity
  norm_num
  rw [gamma_three_halves]
  field_simp
  norm_num

/-- `⟨H₂(1), H₂(1)⟩ = 8π` on `ℝ²`. -/
theorem hermiteInner_cliffordHermite_two_polynomialOne_two :
    hermiteInner (cliffordHermite 2 (polynomialOne 2)) (cliffordHermite 2 (polynomialOne 2)) =
      (8 * Real.pi) • (1 : EuclideanCliffordAlgebra 2) := by
  rw [hermiteInner_cliffordHermite_one_self (by norm_num) 2]
  congr 1
  norm_num
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]
  ring

end Examples

end CliffordAnalysis
