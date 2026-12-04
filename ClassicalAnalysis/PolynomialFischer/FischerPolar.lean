/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PolynomialFischer.FischerTheorem

/-!
# Fischer's Satz 23: transposed polar processes are adjoint

[Fis18, §7, eq. (58), p. 47]: a *polar process* is a differential operator with polynomial
coefficients, `f(x; ∂) = ∑ c_{αβ} x^α ∂^β` for a polynomial `f(x; ξ)` in two sets of letters
(`polarOperator`, normally ordered: differentiate, then multiply); its *transpose* exchanges the
letters. Satz 23 says that transposed processes are adjoint for the Fischer form `⟨F, G⟩ = [G(∂) F]₀`:

`⟨f(x; ∂) F, G⟩ = ⟨F, f^T(x; ∂) G⟩`   (`fischerInner_polarOperator`).

For a monomial this is `⟨x^α ∂^β F, G⟩ = ⟨∂^β F, ∂^α G⟩ = ⟨F, x^β ∂^α G⟩`, multiplication by `x^α`
being adjoint to `∂^α` (`fischerInner_mul_left_eq_fischerOperator`), and the general case is
linearity in `f`. The case `f = x_i ξ_j` (`fischerInner_X_mul_pderiv`) contains the self-adjointness
of the Euler operator and the skew-adjointness of `L_{ij}` (`PolynomialFischer/FischerTheorem.lean`). Fischer's
coefficients are complex, with `f̄` in place of `f`; here they are real.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open MvPolynomial

variable {n : ℕ}

/-- The `x`-exponent of a monomial in the letters `x₁, …, xₙ, ξ₁, …, ξₙ`. -/
def polarLeft (d : Fin n ⊕ Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => d (Sum.inl i)

/-- The `ξ`-exponent of a monomial in the letters `x₁, …, xₙ, ξ₁, …, ξₙ`. -/
def polarRight (d : Fin n ⊕ Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => d (Sum.inr i)

/-- The normally ordered operator `x^α ∂^β` of the monomial `x^α ξ^β`. -/
def polarMonomialOperator (d : Fin n ⊕ Fin n →₀ ℕ) : Module.End ℝ (MvPolynomial (Fin n) ℝ) :=
  LinearMap.mulLeft ℝ (monomial (polarLeft d) 1) ∘ₗ fischerOperator n (monomial (polarRight d) 1)

/-- **Fischer's polar processes** `f(x; ∂)` [Fis18, §7 I, (52), pp. 43–44], in normal order:
`∑ c_{αβ} x^α ξ^β ↦ ∑ c_{αβ} x^α ∂^β`; examples in (54)–(57), pp. 46–47. -/
def polarOperator (f : MvPolynomial (Fin n ⊕ Fin n) ℝ) : Module.End ℝ (MvPolynomial (Fin n) ℝ) :=
  ∑ d ∈ f.support, f.coeff d • polarMonomialOperator d

theorem polarOperator_eq_sum {f : MvPolynomial (Fin n ⊕ Fin n) ℝ} {s : Finset (Fin n ⊕ Fin n →₀ ℕ)}
    (hs : f.support ⊆ s) : polarOperator f = ∑ d ∈ s, f.coeff d • polarMonomialOperator d := by
  rw [polarOperator]
  exact Finset.sum_subset hs fun d _ hd => by rw [notMem_support_iff.mp hd, zero_smul]

theorem polarOperator_add (f g : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    polarOperator (f + g) = polarOperator f + polarOperator g := by
  classical
  rw [polarOperator_eq_sum (s := f.support ∪ g.support) support_add,
    polarOperator_eq_sum (s := f.support ∪ g.support) Finset.subset_union_left,
    polarOperator_eq_sum (s := f.support ∪ g.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => by
    rw [show (f + g).coeff d = f.coeff d + g.coeff d by simp, add_smul]

theorem polarOperator_monomial (d : Fin n ⊕ Fin n →₀ ℕ) (c : ℝ) :
    polarOperator (monomial d c) = c • polarMonomialOperator d := by
  classical
  rw [polarOperator_eq_sum (s := {d}) support_monomial_subset, Finset.sum_singleton, coeff_monomial,
    ite_eq_left rfl]

/-- Swapping the two sets of letters exchanges the exponents. -/
theorem polarLeft_swap (d : Fin n ⊕ Fin n →₀ ℕ) :
    polarLeft (Finsupp.equivMapDomain (Equiv.sumComm _ _) d) = polarRight d := by
  ext i
  simp [polarLeft, polarRight]

theorem polarRight_swap (d : Fin n ⊕ Fin n →₀ ℕ) :
    polarRight (Finsupp.equivMapDomain (Equiv.sumComm _ _) d) = polarLeft d := by
  ext i
  simp [polarLeft, polarRight]

/-- `x^α ∂^β` and `x^β ∂^α` are Fischer adjoints: `⟨x^α ∂^β F, G⟩ = ⟨∂^β F, ∂^α G⟩ = ⟨F, x^β ∂^α G⟩`. -/
theorem fischerInner_polarMonomialOperator (d : Fin n ⊕ Fin n →₀ ℕ) (F G : MvPolynomial (Fin n) ℝ) :
    fischerInner (polarMonomialOperator d F) G =
      fischerInner F (polarMonomialOperator (Finsupp.equivMapDomain (Equiv.sumComm _ _) d) G) := by
  rw [polarMonomialOperator, polarMonomialOperator, polarLeft_swap, polarRight_swap,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
    fischerInner_mul_left_eq_fischerOperator, fischerInner_comm, fischerInner_comm F,
    fischerInner_mul_left_eq_fischerOperator]

/-- **Satz 23 of Fischer** [Fis18, §7, eq. (58), p. 47], with real coefficients and in normal
order: the polar processes `f(x; ∂)` and its transpose, the letters `x` and `ξ` exchanged, are
adjoint for the Fischer form, `⟨f(x; ∂) F, G⟩ = ⟨F, f^T(x; ∂) G⟩`. -/
theorem fischerInner_polarOperator (f : MvPolynomial (Fin n ⊕ Fin n) ℝ) (F G : MvPolynomial (Fin n) ℝ) :
    fischerInner (polarOperator f F) G =
      fischerInner F (polarOperator (rename (Equiv.sumComm _ _) f) G) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [rename_monomial, polarOperator_monomial, polarOperator_monomial, LinearMap.smul_apply,
      LinearMap.smul_apply, fischerInner_smul_left, fischerInner_smul_right,
      ← Finsupp.equivMapDomain_eq_mapDomain, fischerInner_polarMonomialOperator]
  | add f g hf hg =>
    rw [polarOperator_add, LinearMap.add_apply, fischerInner_add_left, hf, hg, map_add,
      polarOperator_add, LinearMap.add_apply, fischerInner_add_right]

/-- `x_i ξ_j ↦ x_i ∂_j`. -/
theorem polarOperator_X_mul_X (i j : Fin n) (h : MvPolynomial (Fin n) ℝ) :
    polarOperator (X (Sum.inl i) * X (Sum.inr j)) h = X i * pderiv j h := by
  classical
  rw [X, X, monomial_mul_monomial, one_mul, polarOperator_monomial, one_smul, polarMonomialOperator,
    LinearMap.comp_apply, LinearMap.mulLeft_apply]
  have hl : polarLeft (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 :
      Fin n ⊕ Fin n →₀ ℕ) = Finsupp.single i 1 := by
    ext k
    simp [polarLeft, Finsupp.single_apply]
  have hr : polarRight (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr j) 1 :
      Fin n ⊕ Fin n →₀ ℕ) = Finsupp.single j 1 := by
    ext k
    simp [polarRight, Finsupp.single_apply]
  rw [hl, hr, ← X, ← X, fischerOperator_X]

/-- The case `f = x_i ξ_j`: `⟨x_i ∂_j F, G⟩ = ⟨F, x_j ∂_i G⟩`, of which the self-adjointness of the
Euler operator and the skew-adjointness of `L_{ij}` (`fischerInner_euler_left`,
`fischerInner_angular_left`) are sums. -/
theorem fischerInner_X_mul_pderiv (i j : Fin n) (F G : MvPolynomial (Fin n) ℝ) :
    fischerInner (X i * pderiv j F) G = fischerInner F (X j * pderiv i G) := by
  rw [← polarOperator_X_mul_X, fischerInner_polarOperator, map_mul, rename_X, rename_X]
  simp only [Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]
  rw [mul_comm, polarOperator_X_mul_X]

end ClassicalAnalysis
