/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.FueterClassical
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The generating function of the Fueter polynomials

`CK/Symmetrized.lean` proves that for every real direction `t` and every degree `d` the ambient
power `z_t^d = (⟨t,x⟩ - x₀ e_t)^d` is CK-monogenic and equals `CK(⟨t,x⟩^d)`
(`ckDirectionalFueterVariable_pow_eq_ckExtension`), and audit finding `N1`/`W20` records that
the multinomial expansion

`z_t^d = ∑_{|α| = d} (d!/α!) t^α V_α`

linking it to the Fueter polynomials was not formalized.  This file proves it
(`ckDirectionalFueterVariable_pow_expansion`).

## Why it is cheap now

Both sides are CK extensions: the left of `⟨t,x⟩^d`, the right of `∑ (d!/α!) t^α x^α`, since
`V_α = CK(x^α)` (`ckFueterPolynomial_eq_ckFueterMonomial`) and `CK` is real-linear.  So the
identity reduces to the multinomial theorem for the **commutative** boundary polynomial
`⟨t,x⟩^d ∈ MvPolynomial (Fin n) ℝ` (`Finset.sum_pow_eq_sum_piAntidiag`), and the noncommutative
expansion of `(∑ tᵢ zᵢ)^d` into words — the route the docstring of `CK/Symmetrized.lean` once
sketched — is never needed.  The multinomial coefficient is `Nat.multinomial Finset.univ k`
for `k : Fin n → ℕ` with `∑ k = d`, i.e. `d!/∏ kᵢ!`.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

/-- The boundary datum of `z_t^d` is the scalar polynomial `⟨t,x⟩^d`. -/
theorem sum_smul_coordinate_pow_eq_ofMvPolynomial {n : ℕ} (t : Fin n → ℝ) (d : ℕ) :
    (∑ i, t i • CliffordPolynomial.coordinate i : CliffordPolynomial n) ^ d =
      CliffordPolynomial.ofMvPolynomial ((∑ i, t i • MvPolynomial.X i) ^ d) := by
  have h1 : (∑ i, t i • CliffordPolynomial.coordinate i : CliffordPolynomial n) =
      CliffordPolynomial.ofMvPolynomial (∑ i, t i • MvPolynomial.X i) := by
    simp only [CliffordPolynomial.coordinate, CliffordPolynomial.ofMvPolynomial,
      CliffordPolynomial.tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
  rw [h1, CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.ofMvPolynomial,
    CliffordPolynomial.tmul, CliffordPolynomial.tmul, Algebra.TensorProduct.tmul_pow, one_pow]

/-- A product of powers of the variables is a monomial. -/
theorem prod_X_pow_eq_monomial_equivFunOnFinite {n : ℕ} (k : Fin n → ℕ) :
    (∏ i, MvPolynomial.X i ^ k i : MvPolynomial (Fin n) ℝ) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp

/-- **The multinomial theorem on the boundary**: `⟨t,x⟩^d = ∑_{|k|=d} (d!/k!) t^k x^k`. -/
theorem sum_smul_X_pow_eq_sum_monomial {n : ℕ} (t : Fin n → ℝ) (d : ℕ) :
    (∑ i, t i • MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ d =
      ∑ k ∈ Finset.piAntidiag Finset.univ d,
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, t i ^ k i) •
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hprod : (∏ i, (t i • MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ k i) =
      MvPolynomial.C (∏ i, t i ^ k i) *
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
    rw [← prod_X_pow_eq_monomial_equivFunOnFinite, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, mul_pow, map_pow]
  rw [hprod, ← MvPolynomial.C_eq_coe_nat, ← mul_assoc, ← map_mul, ← MvPolynomial.smul_eq_C_mul]

/-- **The generating function of the Fueter polynomials**:
`(⟨t,x⟩ - x₀e_t)^d = ∑_{|k| = d} (d!/k!) t^k V_k`, for every real direction `t` and every
degree `d`.  This is the classical statement, with `V_k = ckFueterPolynomial k` the symmetrized
ambient product. -/
theorem ckDirectionalFueterVariable_pow_expansion {n : ℕ} (t : Fin n → ℝ) (d : ℕ) :
    ckDirectionalFueterVariable t ^ d =
      ∑ k ∈ Finset.piAntidiag Finset.univ d,
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, t i ^ k i) •
          ckFueterPolynomial (Finsupp.equivFunOnFinite.symm k) := by
  rw [ckDirectionalFueterVariable_pow_eq_ckExtension, sum_smul_coordinate_pow_eq_ofMvPolynomial,
    sum_smul_X_pow_eq_sum_monomial, CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.tmul,
    TensorProduct.tmul_sum, ← ckExtensionRealLinearMap_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [TensorProduct.tmul_smul, map_smul, ckExtensionRealLinearMap_apply,
    ckFueterPolynomial_eq_ckFueterMonomial]
  rfl

end CliffordAnalysis
