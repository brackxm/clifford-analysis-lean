/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.FueterClassical
public import ClassicalAnalysis.PolynomialFischer.PlaneWaveSpan

/-!
# The generating function of the Fueter polynomials

`CK/Symmetrized.lean` proves that for every real direction `t` and every degree `d` the ambient
power `z_t^d = (⟨t,x⟩ - x₀ e_t)^d` is CK-monogenic and equals `CK(⟨t,x⟩^d)`
(`ckDirectionalFueterVariable_pow_eq_ckExtension`), and the review records that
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

The multinomial theorem for `⟨t,x⟩^d` itself (`sum_smul_X_pow_eq_sum_monomial`) is
`ClassicalAnalysis/PolynomialFischer/PlaneWaveSpan.lean`, split from this file on 2026-12-02
(to the Clifford-free library).
-/

@[expose] public section

open scoped BigOperators

noncomputable section

open ClassicalAnalysis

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
