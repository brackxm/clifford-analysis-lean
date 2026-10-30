/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Examples.RightDirac
public import CliffordAnalysis.Polynomial.RightFischerDirectSum
public import CliffordAnalysis.Polynomial.TwoSided
public import CliffordAnalysis.Smooth.TwoSided

/-!
# Two-sided monogenicity is strictly stronger than left monogenicity

`Polynomial/TwoSided.lean` defines the two-sided monogenics as the intersection of the left and
right monogenics.  Nothing there shows the intersection is proper; `Examples/RightDirac.lean`
separates the two *operators*, on a polynomial killed by neither.  This file separates the two
*kernels*: in two variables, `x₀ + x₁ e₁e₀` is left monogenic, since
`D(x₀ + x₁e₁e₀) = e₀ + e₁e₁e₀ = e₀ - e₀ = 0`, but not right monogenic, since
`D_r(x₀ + x₁e₁e₀) = e₀ + e₁e₀e₁ = e₀ + e₀ = 2e₀ ≠ 0`.  Hence in degree one the two-sided space is
a proper subspace of the left monogenic space (`homogeneousTwoSidedMonogenic_lt_left`).
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

namespace Examples

/-- The witness `x₀ + x₁ e₁e₀` in two spatial variables. -/
def twoSidedWitness : CliffordPolynomial 2 :=
  CliffordPolynomial.tmul 1 (MvPolynomial.X 0) +
    CliffordPolynomial.tmul (euclideanCliffordGenerator 1 * euclideanCliffordGenerator 0)
      (MvPolynomial.X 1)

/-- The witness is homogeneous of degree one. -/
theorem twoSidedWitness_mem_homogeneous :
    twoSidedWitness ∈ homogeneousCliffordSubmodule 2 1 :=
  Submodule.add_mem _
    (CliffordPolynomial.tmul_mem_homogeneous _ (MvPolynomial.isHomogeneous_X _ _))
    (CliffordPolynomial.tmul_mem_homogeneous _ (MvPolynomial.isHomogeneous_X _ _))

/-- The two coordinate derivatives of the witness. -/
theorem polynomialPartialDerivative_twoSidedWitness :
    polynomialPartialDerivative 0 twoSidedWitness = CliffordPolynomial.tmul 1 1 ∧
      polynomialPartialDerivative 1 twoSidedWitness =
        CliffordPolynomial.tmul (euclideanCliffordGenerator 1 * euclideanCliffordGenerator 0) 1 := by
  classical
  constructor
  · rw [twoSidedWitness, map_add, polynomialPartialDerivative_tmul, polynomialPartialDerivative_tmul,
      show MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X 0) = 1 by simp,
      show MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (1 : Fin 2)) = 0 by simp,
      CliffordPolynomial.tmul_zero, add_zero]
  · rw [twoSidedWitness, map_add, polynomialPartialDerivative_tmul, polynomialPartialDerivative_tmul,
      show MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (0 : Fin 2)) = 0 by simp,
      show MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X 1) = 1 by simp,
      CliffordPolynomial.tmul_zero, zero_add]

/-- **The witness is left monogenic**: `e₀ + e₁e₁e₀ = e₀ - e₀`. -/
theorem polynomialMonogenic_twoSidedWitness : PolynomialMonogenic twoSidedWitness := by
  classical
  obtain ⟨h0, h1⟩ := polynomialPartialDerivative_twoSidedWitness
  show polynomialDirac twoSidedWitness = 0
  rw [polynomialDirac_eq_sum, Fin.sum_univ_two, h0, h1, TensorProduct.smul_tmul',
    TensorProduct.smul_tmul']
  show CliffordPolynomial.tmul (euclideanCliffordGenerator 0 • (1 : EuclideanCliffordAlgebra 2)) 1 +
    CliffordPolynomial.tmul (euclideanCliffordGenerator 1 •
      (euclideanCliffordGenerator 1 * euclideanCliffordGenerator 0)) 1 = 0
  rw [smul_eq_mul, smul_eq_mul, mul_one, ← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul]
  show euclideanCliffordGenerator 0 ⊗ₜ[ℝ] (1 : MvPolynomial (Fin 2) ℝ) +
    (-euclideanCliffordGenerator 0) ⊗ₜ[ℝ] (1 : MvPolynomial (Fin 2) ℝ) = 0
  rw [TensorProduct.neg_tmul, add_neg_cancel]

/-- **The witness is not right monogenic**: `e₀ + e₁e₀e₁ = e₀ + e₀`. -/
theorem polynomialRightDirac_twoSidedWitness :
    polynomialRightDirac twoSidedWitness =
      CliffordPolynomial.tmul (euclideanCliffordGenerator 0 + euclideanCliffordGenerator 0) 1 := by
  classical
  obtain ⟨h0, h1⟩ := polynomialPartialDerivative_twoSidedWitness
  rw [polynomialRightDirac_eq_sum, Fin.sum_univ_two, h0, h1, polynomialRightMul_tmul,
    polynomialRightMul_tmul, one_mul, ← TensorProduct.add_tmul]
  congr 2
  have hanti := euclideanCliffordGenerator_anticommute
    (n := 2) (i := (1 : Fin 2)) (j := (0 : Fin 2)) (by decide)
  have h10 : euclideanCliffordGenerator (1 : Fin 2) * euclideanCliffordGenerator 0 =
      -(euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) := by
    linear_combination (norm := abel) hanti
  calc
    euclideanCliffordGenerator (1 : Fin 2) * euclideanCliffordGenerator 0 *
        euclideanCliffordGenerator 1
        = -(euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1) *
            euclideanCliffordGenerator 1 := by rw [h10]
    _ = -(euclideanCliffordGenerator 0 *
          (euclideanCliffordGenerator 1 * euclideanCliffordGenerator 1)) := by
          rw [neg_mul, mul_assoc]
    _ = euclideanCliffordGenerator 0 := by
          rw [euclideanCliffordGenerator_sq, mul_neg_one, neg_neg]

/-- The witness is not right monogenic, because `2e₀ ≠ 0` in `Cl_{0,2}`. -/
theorem not_polynomialRightMonogenic_twoSidedWitness :
    ¬ PolynomialRightMonogenic twoSidedWitness := by
  intro h
  have h0 : CliffordPolynomial.tmul
      (euclideanCliffordGenerator (0 : Fin 2) + euclideanCliffordGenerator 0) 1 = 0 := by
    rw [← polynomialRightDirac_twoSidedWitness]
    exact h
  have := congrArg (cliffordPolynomialRealize 2) h0
  have hsum : euclideanCliffordGenerator (0 : Fin 2) + euclideanCliffordGenerator 0 = 0 := by
    simpa [CliffordPolynomial.tmul] using congrFun this 0
  have h2 : (2 : ℝ) • euclideanCliffordGenerator (0 : Fin 2) = 0 := by
    rw [two_smul]
    exact hsum
  rcases smul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact generator_ne_zero 0 h

/-- The witness is left but not two-sided monogenic. -/
theorem not_polynomialTwoSidedMonogenic_twoSidedWitness :
    ¬ PolynomialTwoSidedMonogenic twoSidedWitness :=
  fun h => not_polynomialRightMonogenic_twoSidedWitness h.2

/-- **In two variables and degree one, the two-sided monogenics are a proper subspace of the
left monogenics.** -/
theorem homogeneousTwoSidedMonogenic_lt_left :
    homogeneousTwoSidedMonogenicSubmodule 2 1 < homogeneousMonogenicSubmodule 2 1 := by
  refine IsConcreteLE.lt_iff_le_and_exists.mpr
    ⟨homogeneousTwoSidedMonogenicSubmodule_le_left 2 1, twoSidedWitness, ?_, ?_⟩
  · exact (mem_homogeneousMonogenicSubmodule _).mpr
      ⟨twoSidedWitness_mem_homogeneous, polynomialMonogenic_twoSidedWitness⟩
  · intro h
    exact not_polynomialTwoSidedMonogenic_twoSidedWitness
      ((mem_homogeneousTwoSidedMonogenicSubmodule _).mp h).2

/-- **The same on the right**, by reversion: the two-sided monogenics are a proper subspace of
the right monogenics too.  Reversion fixes the two-sided space and carries the left monogenics
onto the right ones, and it induces an order isomorphism of submodule lattices. -/
theorem homogeneousTwoSidedMonogenic_lt_right :
    homogeneousTwoSidedMonogenicSubmodule 2 1 < homogeneousRightMonogenicSubmodule 2 1 := by
  have h := (Submodule.orderIsoMapComap (polynomialReverseEquiv 2)).lt_iff_lt.mpr
    homogeneousTwoSidedMonogenic_lt_left
  have hiso : ∀ p : Submodule ℝ (CliffordPolynomial 2),
      Submodule.orderIsoMapComap (polynomialReverseEquiv 2) p = p.map polynomialReverse :=
    fun _ => rfl
  simp only [hiso, map_polynomialReverse_homogeneousTwoSidedMonogenicSubmodule,
    map_polynomialReverse_homogeneousMonogenicSubmodule] at h
  exact h

/-- **The same at the smooth level**: the realization of the witness is monogenic everywhere but
not right monogenic at `0`, so it is not two-sided monogenic there.  The polynomial witness
transports through realization, which intertwines both Dirac operators. -/
theorem not_smoothTwoSidedMonogenicAt_realize_twoSidedWitness :
    ¬ SmoothTwoSidedMonogenicAt (cliffordPolynomialRealize 2 twoSidedWitness) 0 := by
  rintro ⟨-, hright⟩
  rw [smoothRightDirac_cliffordPolynomialRealize, polynomialRightDirac_twoSidedWitness] at hright
  have hsum : euclideanCliffordGenerator (0 : Fin 2) + euclideanCliffordGenerator 0 = 0 := by
    simpa [CliffordPolynomial.tmul] using hright
  have h2 : (2 : ℝ) • euclideanCliffordGenerator (0 : Fin 2) = 0 := by
    rw [two_smul]; exact hsum
  rcases smul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact generator_ne_zero 0 h

/-- …while it *is* monogenic at every point, so the smooth two-sided condition is strictly
stronger than the smooth one-sided one. -/
theorem smoothMonogenicAt_realize_twoSidedWitness (x : EuclideanPoint 2) :
    SmoothMonogenicAt (cliffordPolynomialRealize 2 twoSidedWitness) x :=
  (polynomialMonogenic_realize_smoothMonogenic
    polynomialMonogenic_twoSidedWitness).smoothMonogenicAt x

end Examples

end CliffordAnalysis
