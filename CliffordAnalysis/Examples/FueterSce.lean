/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.CK.FueterSce
import CliffordAnalysis.Examples.NonVanishing

/-!
# A nonzero Fueter–Sce polynomial

`CK/FueterSce.lean` proves that `Δ^m (x₀ + x)ᵏ` is monogenic for `n = 2m + 1`.  That statement
would hold vacuously if the polynomial were always zero.  Here, for `n = 3` and `k = 3`, it is
not: `Δ(x₀ + x)³ = −12 x₀ − 4 x`, whose `x₀`-derivative is the constant `−12`.
-/

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

namespace Examples

/-- An axial sum with a single nonzero coefficient is that one term. -/
theorem ckAxialSum_eq_single {n N : ℕ} {c : ℕ → ℕ → ℝ} {a₀ b₀ : ℕ} (ha : a₀ < N) (hb : b₀ < N)
    (hc : ∀ a b, ¬(a = a₀ ∧ b = b₀) → c a b = 0) :
    ckAxialSum n N c = c a₀ b₀ • ckAxialMonomial n a₀ b₀ := by
  rw [ckAxialSum, Finset.sum_eq_single a₀, Finset.sum_eq_single b₀]
  · intro b _ hb'
    rw [hc a₀ b fun h => hb' h.2, zero_smul]
  · intro h
    exact absurd (Finset.mem_range.mpr hb) h
  · intro a _ ha'
    exact Finset.sum_eq_zero fun b _ => by rw [hc a b fun h => ha' h.1, zero_smul]
  · intro h
    exact absurd (Finset.mem_range.mpr ha) h

/-- `x₀⁰ x⁰ = 1`. -/
theorem ckAxialMonomial_zero_zero {n : ℕ} : ckAxialMonomial n 0 0 = 1 := by
  rw [ckAxialMonomial, pow_zero, pow_zero, mul_one, CKPolynomial.tmul,
    Algebra.TensorProduct.one_def]

/-- The constant `1` is a nonzero CK polynomial: its boundary value is the constant `1`. -/
theorem ckPolynomial_one_ne_zero : (1 : CKPolynomial 3) ≠ 0 := by
  intro h
  have hb := congrArg ckBoundaryEval h
  rw [Algebra.TensorProduct.one_def, map_zero] at hb
  change ckBoundaryEval (CKPolynomial.tmul 1 1) = 0 at hb
  have h1 : ckBoundaryScalarEval 3 1 = 1 := by
    change MvPolynomial.aeval (ckBoundaryScalarAssignment 3) 1 = 1
    exact map_one _
  rw [ckBoundaryEval_tmul, h1] at hb
  exact CliffordPolynomial.ofClifford_ne_zero one_ne_zero hb

/-- **`∂₀ Δ(x₀ + x)³ = −12` in `n = 3`.** -/
theorem ckTimeDerivative_ckLaplacian_ckPosition_pow_three :
    ckTimeDerivative (ckLaplacian (ckPosition 3 ^ 3)) = (-12 : ℝ) • (1 : CKPolynomial 3) := by
  have hp := axialSupported_paravectorCoeff 3
  rw [ckPosition_pow_eq_ckAxialSum, ckLaplacian_ckAxialSum hp,
    ckTimeDerivative_ckAxialSum (hp.axialTimeShift.axialTimeShift.add
      (hp.axialDiracShift.axialDiracShift.smul (-1))),
    ckAxialSum_eq_single (a₀ := 0) (b₀ := 0) (by norm_num) (by norm_num), ckAxialMonomial_zero_zero]
  · congr 1
    norm_num [axialTimeShift, axialDiracShift, paravectorCoeff, positionPowerDiracConstant,
      Nat.choose]
  · intro a b hab
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, axialTimeShift, axialDiracShift,
      paravectorCoeff]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    ring

/-- **`Δ(x₀ + x)³` is a nonzero monogenic polynomial in `n = 3`**: the Fueter–Sce theorem at
`m = 1`, `k = 3` is not vacuous. -/
theorem ckLaplacian_ckPosition_pow_three :
    ckDirac (ckLaplacian (ckPosition 3 ^ 3)) = 0 ∧ ckLaplacian (ckPosition 3 ^ 3) ≠ 0 := by
  refine ⟨ckDirac_ckLaplacian_iterate_ckPosition_pow 1 3, fun h => ckPolynomial_one_ne_zero ?_⟩
  have h12 := ckTimeDerivative_ckLaplacian_ckPosition_pow_three
  rw [h, map_zero] at h12
  exact (smul_eq_zero.mp h12.symm).resolve_left (by norm_num)

/-- The closed form at `n = 3`, `k = 3`: `Δ(x₀ + x)³ = −4 · CK(x)`, consistent with the value
`∂₀ Δ(x₀ + x)³ = −12` above, since `∂₀ CK(x) = −CK(D x) = 3`. -/
theorem ckLaplacian_ckPosition_pow_three_eq :
    ckLaplacian (ckPosition 3 ^ 3) =
      (-4 : ℝ) • ckExtension (polynomialPositionPower 1 (CliffordPolynomial.ofClifford 1)) := by
  have h := ckLaplacian_iterate_ckPosition_pow_eq_smul_ckExtension 0 1
  norm_num [fueterSceConstant] at h
  exact h

end Examples

end CliffordAnalysis
