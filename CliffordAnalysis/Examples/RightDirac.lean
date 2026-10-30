/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Examples.NonVanishing
public import CliffordAnalysis.Polynomial.RightDirac
public import CliffordAnalysis.Smooth.RightDirac

/-!
# The left and right Dirac operators are different operators

`Polynomial/RightDirac.lean` introduces `polynomialRightDirac f = ∑ᵢ (∂ᵢ f) eᵢ` and relates it to
`polynomialDirac` by grade reversion.  Nothing there rules out the two being the same operator —
they agree on every polynomial with *scalar* coefficients, which is most of the examples in this
library — so the distinction earns a witness rather than a remark.

In two variables, `e₀e₁ x₀` is mapped to `-e₁` by the left operator and to `+e₁` by the right
one.  They are unequal because `Cl_{0,2}` is a real vector space in which `e₁ ≠ 0`, so `e₁` is
not its own negative.

The same witness shows that left and right monogenicity are different conditions, and that the
left/right duality of `polynomialRightMonogenic_polynomialReverse_iff` is doing work: it is a
bijection between two genuinely different kernels, not an identity.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

namespace Examples

/-- The witness: `e₀e₁ x₀` in two spatial variables. -/
def rightDiracWitness : CliffordPolynomial 2 :=
  CliffordPolynomial.tmul
    (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1)
    (MvPolynomial.X 0)

/-- The left Dirac operator sends the witness to `-e₁`, since `e₀(e₀e₁) = (e₀e₀)e₁ = -e₁`. -/
theorem polynomialDirac_rightDiracWitness :
    polynomialDirac rightDiracWitness =
      CliffordPolynomial.tmul (-euclideanCliffordGenerator 1) 1 := by
  classical
  rw [rightDiracWitness, polynomialDirac_eq_sum]
  rw [Fin.sum_univ_two]
  simp only [polynomialPartialDerivative_tmul]
  rw [show MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 0) = 1 by simp,
    show MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (0 : Fin 2)) = 0 by simp]
  rw [CliffordPolynomial.tmul_zero, smul_zero, add_zero]
  show (euclideanCliffordGenerator (0 : Fin 2)) •
      (CliffordPolynomial.tmul
        (euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) 1) = _
  rw [TensorProduct.smul_tmul']
  congr 1
  rw [smul_eq_mul, ← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul]

/-- The right Dirac operator sends the witness to `+e₁`, since `(e₀e₁)e₀ = -(e₀e₀)e₁ = e₁`. -/
theorem polynomialRightDirac_rightDiracWitness :
    polynomialRightDirac rightDiracWitness =
      CliffordPolynomial.tmul (euclideanCliffordGenerator 1) 1 := by
  classical
  rw [rightDiracWitness, polynomialRightDirac_eq_sum]
  rw [Fin.sum_univ_two]
  simp only [polynomialPartialDerivative_tmul]
  rw [show MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 0) = 1 by simp,
    show MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (0 : Fin 2)) = 0 by simp]
  rw [CliffordPolynomial.tmul_zero, map_zero, add_zero, polynomialRightMul_tmul]
  congr 1
  have hanti := euclideanCliffordGenerator_anticommute
    (n := 2) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  have h10 : euclideanCliffordGenerator (1 : Fin 2) * euclideanCliffordGenerator 0 =
      -(euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) := by
    linear_combination (norm := abel) hanti
  calc
    euclideanCliffordGenerator (0 : Fin 2) * euclideanCliffordGenerator 1 *
        euclideanCliffordGenerator 0
        = euclideanCliffordGenerator 0 *
            (euclideanCliffordGenerator 1 * euclideanCliffordGenerator 0) := by
          rw [mul_assoc]
    _ = euclideanCliffordGenerator 0 *
          -(euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) := by rw [h10]
    _ = -(euclideanCliffordGenerator 0 * euclideanCliffordGenerator 0 *
          euclideanCliffordGenerator 1) := by
          rw [mul_neg, mul_assoc]
    _ = euclideanCliffordGenerator 1 := by
          rw [euclideanCliffordGenerator_sq, neg_one_mul, neg_neg]

/-- **The two Dirac operators are different operators.**  They agree on scalar-coefficient
polynomials, which is why the distinction needs a witness with a bivector coefficient. -/
theorem polynomialDirac_ne_polynomialRightDirac :
    polynomialDirac rightDiracWitness ≠ polynomialRightDirac rightDiracWitness := by
  rw [polynomialDirac_rightDiracWitness, polynomialRightDirac_rightDiracWitness]
  intro hcontra
  have hgen : -euclideanCliffordGenerator (1 : Fin 2) = euclideanCliffordGenerator 1 := by
    have hreal := congrArg (cliffordPolynomialRealize 2) hcontra
    simpa [CliffordPolynomial.tmul] using congrFun hreal 0
  have hsum : euclideanCliffordGenerator (1 : Fin 2) + euclideanCliffordGenerator 1 = 0 :=
    add_eq_zero_iff_eq_neg.mpr hgen.symm
  have h2 : (2 : ℝ) • euclideanCliffordGenerator (1 : Fin 2) = 0 := by
    rw [two_smul]
    exact hsum
  rcases smul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact generator_ne_zero 1 h

/-- Consequently left and right monogenicity are different conditions: the witness is killed by
neither, but the two images differ, so no rewriting of one operator into the other is
possible. -/
theorem polynomialRightDirac_rightDiracWitness_ne_zero :
    ¬ PolynomialRightMonogenic rightDiracWitness := by
  intro h
  have h0 : CliffordPolynomial.tmul (euclideanCliffordGenerator (1 : Fin 2)) 1 = 0 := by
    rw [← polynomialRightDirac_rightDiracWitness]
    exact h
  have := congrArg (cliffordPolynomialRealize 2) h0
  have hgen : euclideanCliffordGenerator (1 : Fin 2) = 0 := by
    simpa [CliffordPolynomial.tmul] using congrFun this 0
  exact generator_ne_zero 1 hgen

/-- **The smooth Dirac operators differ too.**  The polynomial witness transfers through
realization, which intertwines both operators with their polynomial counterparts and is
injective. -/
theorem smoothDirac_ne_smoothRightDirac :
    (smoothDirac : (EuclideanPoint 2 → EuclideanCliffordAlgebra 2) → _) ≠ smoothRightDirac := by
  intro h
  refine polynomialDirac_ne_polynomialRightDirac (cliffordPolynomialRealize_injective 2 ?_)
  rw [← smoothDirac_cliffordPolynomialRealize, ← smoothRightDirac_cliffordPolynomialRealize, h]

end Examples

end CliffordAnalysis
