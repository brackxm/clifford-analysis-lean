/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CK.Algebra
public import CliffordAnalysis.FunctionTheory.CliffordOrthogonalPolynomials

/-!
# Powers of `x` and `x₀ + x`, and products of monogenic functions, are not monogenic

[BDeSS09b, §2.2] (p. 9): "the product of two monogenic functions is, in general, no longer
monogenic. The natural powers of the vector variable `x` or the paravector variable `x₀ + x` are
not monogenic, neither."  The counterexamples:

* `polynomialDirac_polynomialPosition_one`, `polynomialDirac_polynomialPosition_one_ne_zero` —
  `∂ₓ[x] = −m ≠ 0` (`m ≥ 1`); `polynomialDirac_polynomialPositionPower_two_one`,
  `polynomialDirac_polynomialPositionPower_two_one_ne_zero` — `∂ₓ[x²] = −2x ≠ 0`;
* `ckDirac_ckParavectorField_X_ne_zero` — `(∂_{x₀} + ∂ₓ)(x₀ + x) = 1 − m ≠ 0` for `m ≥ 2`, through
  Riesz's system: the divergence of `(x₀, −x₁, …, −xₘ)` is `1 − m`;
* `ckDirac_ckFueterVariable_mul_ne_zero` — the monogenic `z₁ = x₁ − x₀e₁`, `z₂ = x₂ − x₀e₂` of
  `ℝ³` have the non-monogenic product `z₁ z₂`, `(∂_{x₀} + ∂ₓ)(z₁z₂) = 2x₀ e₁e₂` (the computation of
  `Examples/AmbientProduct.lean`, made available to the library).
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis MvPolynomial

namespace CliffordAnalysis

variable {m : ℕ}

/-- **`∂ₓ[x] = −m`**. -/
theorem polynomialDirac_polynomialPosition_one :
    polynomialDirac (polynomialPosition (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m))) =
      -((m : ℝ) • CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) := by
  have h := polynomialDirac_polynomialPositionPower_succ
    ((mem_homogeneousMonogenicSubmodule _).1 (ofClifford_one_mem_homogeneousMonogenicSubmodule (m := m))).1
    ((mem_homogeneousMonogenicSubmodule _).1 (ofClifford_one_mem_homogeneousMonogenicSubmodule (m := m))).2 0
  rw [polynomialPositionPower_succ, polynomialPositionPower_zero] at h
  rw [h, positionPowerDiracConstant]
  norm_num

/-- **`∂ₓ[x²] = −2x`**. -/
theorem polynomialDirac_polynomialPositionPower_two_one :
    polynomialDirac (polynomialPositionPower 2 (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m))) =
      -((2 : ℝ) • polynomialPosition (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m))) := by
  have h := polynomialDirac_polynomialPositionPower_succ
    ((mem_homogeneousMonogenicSubmodule _).1 (ofClifford_one_mem_homogeneousMonogenicSubmodule (m := m))).1
    ((mem_homogeneousMonogenicSubmodule _).1 (ofClifford_one_mem_homogeneousMonogenicSubmodule (m := m))).2 1
  rw [h, positionPowerDiracConstant, polynomialPositionPower_succ, polynomialPositionPower_zero]
  norm_num

/-- **`x` is not monogenic**, `m ≥ 1`: `∂ₓ[x] = −m ≠ 0`. -/
theorem polynomialDirac_polynomialPosition_one_ne_zero (hm : 0 < m) :
    polynomialDirac (polynomialPosition (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m))) ≠ 0 := by
  rw [polynomialDirac_polynomialPosition_one]
  intro h
  have h0 := congrArg (fun P => cliffordPolynomialRealize m P 0) h
  simp only [map_neg, map_smul, Pi.neg_apply, Pi.smul_apply, cliffordPolynomialRealize_ofClifford_one,
    map_zero, Pi.zero_apply] at h0
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  exact euclideanClifford_one_ne_zero ((smul_eq_zero.1 (neg_eq_zero.1 h0)).resolve_left hm')

/-- **`x²` is not monogenic**, `m ≥ 1`: `∂ₓ[x²] = −2x ≠ 0`. -/
theorem polynomialDirac_polynomialPositionPower_two_one_ne_zero (hm : 0 < m) :
    polynomialDirac (polynomialPositionPower 2 (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m))) ≠
      0 := by
  rw [polynomialDirac_polynomialPositionPower_two_one]
  intro h
  have h0 := congrArg (fun P => cliffordPolynomialRealize m P (standardBasisVector ⟨0, hm⟩)) h
  simp only [map_neg, map_smul, Pi.neg_apply, Pi.smul_apply, cliffordPolynomialRealize_polynomialPosition,
    smoothPosition, cliffordPolynomialRealize_ofClifford_one, mul_one, map_zero, Pi.zero_apply] at h0
  have hsq := ι_mul_ι_self (n := m) (standardBasisVector ⟨0, hm⟩)
  rw [(smul_eq_zero.1 (neg_eq_zero.1 h0)).resolve_left two_ne_zero, zero_mul] at hsq
  have h1 : euclideanNormSq (standardBasisVector (⟨0, hm⟩ : Fin m)) = 1 := by
    simp [euclideanNormSq, standardBasisVector, Pi.single_apply]
  rw [h1, neg_smul, one_smul, eq_comm, neg_eq_zero] at hsq
  exact euclideanClifford_one_ne_zero hsq

/-- **`x₀ + x` is not monogenic**, `m ≥ 2`: `(∂_{x₀} + ∂ₓ)(x₀ + ∑ eⱼxⱼ) ≠ 0`, the paravector field
`x₀ + ∑ eⱼxⱼ` being `ckParavectorField X`. -/
theorem ckDirac_ckParavectorField_X_ne_zero (hm : 2 ≤ m) :
    ckDirac (ckParavectorField (fun v : Option (Fin m) => (X v : MvPolynomial (Option (Fin m)) ℝ))) ≠ 0 := by
  intro h
  have hdiv := ((ckDirac_ckParavectorField_eq_zero_iff _).1 h).1
  simp only [Fintype.sum_option, rieszField_none, rieszField_some, pderiv_X_self, map_neg,
    Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hdiv
  have h0 := congrArg constantCoeff hdiv
  simp only [map_add, map_neg, map_one, nsmul_eq_mul, mul_one] at h0
  rw [map_natCast, map_zero] at h0
  have : (m : ℝ) = 1 := by linarith
  have : m = 1 := by exact_mod_cast this
  omega

/-! ### The ambient product of two monogenic variables -/

/-- The `i`-th Euclidean Clifford generator of `Cl_{0,2}`. -/
abbrev nonMonogenicGen (i : Fin 2) : EuclideanCliffordAlgebra 2 :=
  CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector i)

/-- `e₁e₂ ≠ 0` in `Cl_{0,2}`. -/
theorem nonMonogenicGen_mul_ne_zero : nonMonogenicGen 0 * nonMonogenicGen 1 ≠ 0 := by
  intro h
  have h1 : nonMonogenicGen 0 * (nonMonogenicGen 0 * nonMonogenicGen 1) = 0 := by rw [h, mul_zero]
  rw [← mul_assoc,
    show nonMonogenicGen 0 * nonMonogenicGen 0 = -1 from (standardCliffordFrame 2).gen_sq 0,
    neg_one_mul, neg_eq_zero] at h1
  have h2 : nonMonogenicGen 1 * nonMonogenicGen 1 = -1 := (standardCliffordFrame 2).gen_sq 1
  rw [h1, mul_zero] at h2
  exact euclideanClifford_one_ne_zero (neg_eq_zero.mp h2.symm)

/-- Evaluation of a CK polynomial of `ℝ³` at a point, as an `ℝ`-linear map. -/
def nonMonogenicEval (v : Option (Fin 2) → ℝ) : CKPolynomial 2 →ₗ[ℝ] EuclideanCliffordAlgebra 2 :=
  (TensorProduct.rid ℝ (EuclideanCliffordAlgebra 2)).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (MvPolynomial.aeval v).toLinearMap

/-- `nonMonogenicEval` on a pure tensor; true by `rfl`. -/
@[simp]
theorem nonMonogenicEval_tmul (v : Option (Fin 2) → ℝ) (a : EuclideanCliffordAlgebra 2)
    (p : MvPolynomial (Option (Fin 2)) ℝ) :
    nonMonogenicEval v (CKPolynomial.tmul a p) = MvPolynomial.eval v p • a :=
  rfl

/-- The ambient product `z₁ z₂`, expanded. -/
theorem ckFueterVariable_mul_expand :
    ckFueterVariable (0 : Fin 2) * ckFueterVariable 1 =
      CKPolynomial.tmul 1 (X (some (0 : Fin 2)) * X (some 1)) -
        CKPolynomial.tmul (nonMonogenicGen 1) (X (some (0 : Fin 2)) * X none) -
        CKPolynomial.tmul (nonMonogenicGen 0) (X (none : Option (Fin 2)) * X (some 1)) +
        CKPolynomial.tmul (nonMonogenicGen 0 * nonMonogenicGen 1) (X (none : Option (Fin 2)) * X none) := by
  rw [ckFueterVariable_eq_spatial_sub_time_generator, ckFueterVariable_eq_spatial_sub_time_generator]
  show (CKPolynomial.tmul 1 (X (some (0 : Fin 2))) - CKPolynomial.tmul (nonMonogenicGen 0) (X none)) *
    (CKPolynomial.tmul 1 (X (some (1 : Fin 2))) - CKPolynomial.tmul (nonMonogenicGen 1) (X none)) = _
  rw [sub_mul, mul_sub, mul_sub]
  simp only [CKPolynomial.tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  abel

/-- At `x₀ = x₁ = x₂ = 1`, `(∂_{x₀} + ∂ₓ)(z₁z₂) = 2 e₁e₂`. -/
theorem nonMonogenicEval_ckDirac_ckFueterVariable_mul :
    nonMonogenicEval (fun _ => (1 : ℝ)) (ckDirac (ckFueterVariable (0 : Fin 2) * ckFueterVariable 1)) =
      nonMonogenicGen 0 * nonMonogenicGen 1 + nonMonogenicGen 0 * nonMonogenicGen 1 := by
  rw [ckFueterVariable_mul_expand, ckDirac, ckSpatialDirac_eq_sum, Fin.sum_univ_two]
  simp only [map_add, map_sub, ckTimeDerivative_tmul, ckSpatialPartialDerivative_tmul, smul_add, smul_sub]
  simp only [Derivation.leibniz, pderiv_X_self,
    pderiv_X_of_ne (show (some (0 : Fin 2)) ≠ none by decide),
    pderiv_X_of_ne (show (some (1 : Fin 2)) ≠ none by decide),
    pderiv_X_of_ne (show (none : Option (Fin 2)) ≠ some (0 : Fin 2) by decide),
    pderiv_X_of_ne (show (none : Option (Fin 2)) ≠ some (1 : Fin 2) by decide),
    pderiv_X_of_ne (show (some (0 : Fin 2)) ≠ some (1 : Fin 2) by decide),
    pderiv_X_of_ne (show (some (1 : Fin 2)) ≠ some (0 : Fin 2) by decide),
    smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
  simp only [TensorProduct.smul_tmul', smul_eq_mul, nonMonogenicEval_tmul, map_add,
    MvPolynomial.eval_X, map_zero, zero_smul, sub_zero, zero_sub, add_smul, one_smul, add_zero, mul_one]
  rw [show nonMonogenicGen 1 * nonMonogenicGen 0 = -(nonMonogenicGen 0 * nonMonogenicGen 1) from
    eq_neg_of_add_eq_zero_left ((standardCliffordFrame 2).gen_anticommute (by decide : (1 : Fin 2) ≠ 0))]
  abel

/-- **The product of two monogenic functions is in general not monogenic**: `z₁ = x₁ − x₀e₁` and
`z₂ = x₂ − x₀e₂` are monogenic in `ℝ³`, their product `z₁ z₂` is not. -/
theorem ckDirac_ckFueterVariable_mul_ne_zero :
    ckDirac (ckFueterVariable (0 : Fin 2)) = 0 ∧ ckDirac (ckFueterVariable (1 : Fin 2)) = 0 ∧
      ckDirac (ckFueterVariable (0 : Fin 2) * ckFueterVariable 1) ≠ 0 := by
  refine ⟨ckDirac_ckFueterVariable _, ckDirac_ckFueterVariable _, fun h => ?_⟩
  have hsum : nonMonogenicGen 0 * nonMonogenicGen 1 + nonMonogenicGen 0 * nonMonogenicGen 1 = 0 := by
    rw [← nonMonogenicEval_ckDirac_ckFueterVariable_mul, h, map_zero]
  have hsmul : (2 : ℝ) • (nonMonogenicGen 0 * nonMonogenicGen 1) = 0 := by rw [two_smul]; exact hsum
  rcases smul_eq_zero.mp hsmul with h2 | hz
  · exact absurd h2 (by norm_num)
  · exact nonMonogenicGen_mul_ne_zero hz

end CliffordAnalysis
