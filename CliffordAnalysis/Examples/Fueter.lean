/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Algebra

/-!
# Worked examples: Fueter variables and the CK/Fueter product

Low-dimension, low-degree instances of the CK layer:

* the degree-one Fueter variable is the CK/Fueter monomial with unit Clifford
  coefficient and a single exponent;
* the explicit formula `CK(xᵢ) = xᵢ - x₀ eᵢ` in three spatial variables;
* concrete instances of the multiplication rule
  `F_{a,α} ⋆ F_{b,β} = F_{ab,α+β}`, including a square `F₀ ⋆ F₀ = F_{1, 2ε₀}`
  and a mixed product `F₀ ⋆ F₁ = F_{1, ε₀+ε₁}`;
* that the CK/Fueter product is *not* commutative, witnessed by two constant
  CK-monogenic polynomials with anticommuting Clifford coefficients.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

namespace Examples

/-- The `i`th Euclidean Clifford generator `eᵢ`, abbreviated for readability.
Reducible, so that the library's `simp` set still applies. -/
abbrev gen (n : ℕ) (i : Fin n) : EuclideanCliffordAlgebra n :=
  CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)

/-! ### Fueter variables are the degree-one Fueter monomials -/

/-- The degree-one Fueter variable of `CK.Fueter` is exactly the CK/Fueter
monomial of `CK.FueterMonomial` with unit Clifford coefficient and exponent
`εᵢ`.  The two files construct it by different routes — a truncated CK series
and the canonical CK extension of `x^{εᵢ}` — so this is a genuine coherence
check on the CK layer, not a definitional unfolding. -/
theorem ckFueterVariable_eq_ckFueterMonomial_single
    {n : ℕ} (i : Fin n) :
    ckFueterVariable i = ckFueterMonomial 1 (Finsupp.single i 1) := by
  rw [ckFueterVariable_eq_spatial_sub_time_generator, ckFueterMonomial_single]
  simp [CKPolynomial.spatialCoordinate, CKPolynomial.ofMvPolynomial]

/-! ### The explicit degree-one formula in three spatial variables -/

/-- `CK(x₁) = x₁ - x₀ e₁` in three spatial variables, written out at the first
coordinate.  This is the classical Fueter variable.

This example is a *specialization* of
`ckFueterVariable_eq_spatial_sub_time_generator`; its value is as a regression
on the shape of the public statement at a concrete `n`, not as new content. -/
theorem ckFueterVariable_three_zero :
    ckFueterVariable (0 : Fin 3) =
      CKPolynomial.spatialCoordinate 0 -
        CKPolynomial.tmul (gen 3 0) (MvPolynomial.X none) :=
  ckFueterVariable_eq_spatial_sub_time_generator 0

/-- A Fueter variable in three spatial variables is CK-monogenic. -/
theorem ckDirac_ckFueterVariable_three_two :
    ckDirac (ckFueterVariable (2 : Fin 3)) = 0 :=
  ckDirac_ckFueterVariable 2

/-- Its boundary value is the spatial coordinate it was built from. -/
theorem ckBoundaryEval_ckFueterVariable_three_two :
    ckBoundaryEval (ckFueterVariable (2 : Fin 3)) =
      CliffordPolynomial.coordinate 2 :=
  ckBoundaryEval_ckFueterVariable 2

/-! ### Concrete instances of `F_{a,α} ⋆ F_{b,β} = F_{ab,α+β}` -/

/-- The CK/Fueter square of a Fueter variable is the degree-two Fueter monomial
with the doubled exponent: `F₀ ⋆ F₀ = F_{1, 2ε₀}` in two spatial variables. -/
theorem ckProduct_ckFueterVariable_self_two :
    ckProduct (ckFueterVariable (0 : Fin 2)) (ckFueterVariable (0 : Fin 2)) =
      ckFueterMonomial 1 (Finsupp.single (0 : Fin 2) 2) := by
  rw [ckFueterVariable_eq_ckFueterMonomial_single, ckProduct_ckFueterMonomial,
    one_mul]
  congr 1
  rw [← Finsupp.single_add]

/-- A mixed CK/Fueter product of two distinct Fueter variables in two spatial
variables: `F₀ ⋆ F₁ = F_{1, ε₀+ε₁}`. -/
theorem ckProduct_ckFueterVariable_mixed_two :
    ckProduct (ckFueterVariable (0 : Fin 2)) (ckFueterVariable (1 : Fin 2)) =
      ckFueterMonomial 1
        (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) := by
  rw [ckFueterVariable_eq_ckFueterMonomial_single,
    ckFueterVariable_eq_ckFueterMonomial_single, ckProduct_ckFueterMonomial,
    one_mul]

/-- The Clifford coefficients multiply in the algebra: `F_{e₀,ε₁} ⋆ F_{e₁,ε₀} =
F_{e₀e₁, ε₀+ε₁}`.  Because `e₀` and `e₁` anticommute, this records that the
CK/Fueter product genuinely sees the Clifford order. -/
theorem ckProduct_ckFueterMonomial_gen_two :
    ckProduct
        (ckFueterMonomial (gen 2 0) (Finsupp.single (1 : Fin 2) 1))
        (ckFueterMonomial (gen 2 1) (Finsupp.single (0 : Fin 2) 1)) =
      ckFueterMonomial (gen 2 0 * gen 2 1)
        (Finsupp.single (1 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1) :=
  ckProduct_ckFueterMonomial _ _ _ _

/-! ### The CK/Fueter product is not commutative -/

/-- `ckFueterMonomial` is additive in its Clifford coefficient. -/
theorem ckFueterMonomial_add_coeff
    {n : ℕ} (a b : EuclideanCliffordAlgebra n) (α : Fin n →₀ ℕ) :
    ckFueterMonomial (a + b) α =
      ckFueterMonomial a α + ckFueterMonomial b α := by
  rw [ckFueterMonomial, ckFueterMonomial, ckFueterMonomial,
    show CliffordPolynomial.tmul (a + b) (MvPolynomial.monomial α 1) =
        CliffordPolynomial.tmul a (MvPolynomial.monomial α 1) +
          CliffordPolynomial.tmul b (MvPolynomial.monomial α 1) from
      TensorProduct.add_tmul a b _,
    ckExtension_add]

/-- `ckFueterMonomial` vanishes at a zero Clifford coefficient. -/
theorem ckFueterMonomial_zero_coeff
    {n : ℕ} (α : Fin n →₀ ℕ) :
    ckFueterMonomial (0 : EuclideanCliffordAlgebra n) α = 0 := by
  rw [ckFueterMonomial,
    show CliffordPolynomial.tmul (0 : EuclideanCliffordAlgebra n)
        (MvPolynomial.monomial α 1) = 0 from TensorProduct.zero_tmul _ _,
    ckExtension_zero]

/-- The bivector `e₀e₁` of `Cl_{0,2}` is nonzero.  If it vanished, multiplying
by `e₀` would force `e₁ = 0`, and then `e₁² = -1` would collapse the algebra. -/
theorem gen_mul_gen_ne_zero : gen 2 0 * gen 2 1 ≠ 0 := by
  intro h
  have h1 : gen 2 0 * (gen 2 0 * gen 2 1) = 0 := by rw [h, mul_zero]
  rw [← mul_assoc,
    show gen 2 0 * gen 2 0 = -1 from (standardCliffordFrame 2).gen_sq 0,
    neg_one_mul, neg_eq_zero] at h1
  have h2 : gen 2 1 * gen 2 1 = -1 := (standardCliffordFrame 2).gen_sq 1
  rw [h1, mul_zero] at h2
  exact one_ne_zero (neg_eq_zero.mp h2.symm)

/-- The two constant CK-monogenic polynomials `F_{e₀,0}` and `F_{e₁,0}`
**anticommute**: their two CK products sum to zero.

On its own this does *not* witness noncommutativity — `F ⋆ G + G ⋆ F = 0` is
also satisfied when both products vanish, which is what happens in a collapsed
algebra.  `ckProduct_ne_comm_gen_two` below supplies the missing half. -/
theorem ckProduct_anticomm_gen_two :
    ckProduct (ckFueterMonomial (gen 2 0) 0) (ckFueterMonomial (gen 2 1) 0) +
        ckProduct (ckFueterMonomial (gen 2 1) 0)
          (ckFueterMonomial (gen 2 0) 0) = 0 := by
  rw [ckProduct_ckFueterMonomial, ckProduct_ckFueterMonomial, add_zero,
    ← ckFueterMonomial_add_coeff]
  rw [show gen 2 0 * gen 2 1 + gen 2 1 * gen 2 0 = 0 from
    (standardCliffordFrame 2).gen_anticommute (by decide)]
  exact ckFueterMonomial_zero_coeff 0

/-- **The CK/Fueter product is not commutative.**  The two constant
CK-monogenic polynomials `F_{e₀,0}` and `F_{e₁,0}` have *distinct* products in
the two orders.

This is what the anticommutation lemma above is usually quoted for, and it
needs strictly more than that lemma supplies: from `F ⋆ G + G ⋆ F = 0` one gets
`F ⋆ G ≠ G ⋆ F` only after knowing `F ⋆ G ≠ 0`, since `0 + 0 = 0` too.  The
extra input is `ckFueterMonomial_ne_zero` applied to the bivector `e₀e₁`, which
is nonzero by `gen_mul_gen_ne_zero`.  Together these show the algebra structure
of `CK.Algebra` is genuinely noncommutative, transported from `Cl_{0,2}`. -/
theorem ckProduct_ne_comm_gen_two :
    ckProduct (ckFueterMonomial (gen 2 0) 0) (ckFueterMonomial (gen 2 1) 0) ≠
      ckProduct (ckFueterMonomial (gen 2 1) 0)
        (ckFueterMonomial (gen 2 0) 0) := by
  rw [ckProduct_ckFueterMonomial, ckProduct_ckFueterMonomial, add_zero]
  intro h
  -- injectivity turns the equality of monomials into one of Clifford coefficients
  have hcoeff : gen 2 0 * gen 2 1 = gen 2 1 * gen 2 0 :=
    ckFueterMonomial_left_injective 0 h
  -- with anticommutation that forces the bivector to vanish
  have hzero : gen 2 0 * gen 2 1 = 0 := by
    have hanti : gen 2 0 * gen 2 1 + gen 2 1 * gen 2 0 = 0 :=
      (standardCliffordFrame 2).gen_anticommute (show (0 : Fin 2) ≠ 1 by decide)
    rw [← hcoeff, ← two_smul ℝ] at hanti
    rcases smul_eq_zero.mp hanti with h2 | h2
    · exact absurd h2 two_ne_zero
    · exact h2
  exact gen_mul_gen_ne_zero hzero

end Examples

end CliffordAnalysis
