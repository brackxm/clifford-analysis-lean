/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.FischerScalarPart

/-!
# Witnesses for the monomial multiplication table

`Euclidean/MonomialProduct.lean` proves `e_S e_T = ± e_{S ∆ T}` with an explicit sign.  These
examples check, in `Cl_{0,2}`, that the sign is not vacuous: `e₀ e₁ = e_{01}` but
`e₁ e₀ = -e_{01}`, and `e_{01}² = -1`.  They are computed from the general theorem, not by
hand, so they also test that the sign formula evaluates on concrete sets.
-/

@[expose] public section

noncomputable section

open scoped symmDiff

namespace CliffordAnalysis.Examples

open CliffordAnalysis

/-- `e₀ e₁ = e_{01}`: no index has to move, no sign. -/
theorem monomial_zero_mul_one :
    euclideanCliffordMonomial 2 {0} * euclideanCliffordMonomial 2 {1} =
      euclideanCliffordMonomial 2 {0, 1} := by
  rw [euclideanCliffordMonomial_mul]
  have hsign : euclideanMonomialSign ({0} : Finset (Fin 2)) {1} = 1 := by
    have h : (({0} : Finset (Fin 2)) ∩ {1}).card +
        ∑ x ∈ ({0} : Finset (Fin 2)), (({1} : Finset (Fin 2)).filter (· < x)).card = 0 := by decide
    unfold euclideanMonomialSign; rw [h, pow_zero]
  have hsd : ({0} : Finset (Fin 2)) ∆ {1} = {0, 1} := by decide
  rw [hsign, hsd, one_smul]

/-- `e₁ e₀ = -e_{01}`: one anticommutation, one sign. -/
theorem monomial_one_mul_zero :
    euclideanCliffordMonomial 2 {1} * euclideanCliffordMonomial 2 {0} =
      -euclideanCliffordMonomial 2 {0, 1} := by
  rw [euclideanCliffordMonomial_mul]
  have hsign : euclideanMonomialSign ({1} : Finset (Fin 2)) {0} = -1 := by
    have h : (({1} : Finset (Fin 2)) ∩ {0}).card +
        ∑ x ∈ ({1} : Finset (Fin 2)), (({0} : Finset (Fin 2)).filter (· < x)).card = 1 := by decide
    unfold euclideanMonomialSign; rw [h, pow_one]
  have hsd : ({1} : Finset (Fin 2)) ∆ {0} = {0, 1} := by decide
  rw [hsign, hsd, neg_one_smul]

/-- `e_{01}² = -1`: the sign `(-1)^{2 + C(2,2)} = -1`. -/
theorem monomial_pair_mul_self :
    euclideanCliffordMonomial 2 {0, 1} * euclideanCliffordMonomial 2 {0, 1} = -1 := by
  rw [euclideanCliffordMonomial_mul_self]
  have hcard : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
  rw [hcard, show (2 : ℕ) + Nat.choose 2 2 = 3 by decide, show ((-1 : ℝ) ^ 3) = -1 by norm_num,
    neg_one_smul]

/-- The two orders really differ: `e₀ e₁ ≠ e₁ e₀`, because `e_{01} ≠ 0`. -/
theorem monomial_mul_ne_comm :
    euclideanCliffordMonomial 2 {0} * euclideanCliffordMonomial 2 {1} ≠
      euclideanCliffordMonomial 2 {1} * euclideanCliffordMonomial 2 {0} := by
  rw [monomial_zero_mul_one, monomial_one_mul_zero]
  intro h
  have h2 : (2 : ℝ) • euclideanCliffordMonomial 2 {0, 1} = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h
  exact euclideanCliffordMonomial_ne_zero _ ((smul_eq_zero.1 h2).resolve_left (by norm_num))

end CliffordAnalysis.Examples
