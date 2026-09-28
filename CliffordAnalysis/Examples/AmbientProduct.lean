/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.CK.Algebra

/-!
# Worked example: the ambient product does not preserve CK-monogenicity

The CK/Fueter product of `CK.Product` exists because the *pointwise* product of
two CK-monogenic polynomials is in general not CK-monogenic.  That claim is
asserted in the module docstrings of `CK.Product` and `CK.Algebra`, and in the
repository README, but the library contains no counterexample.  This file
supplies the smallest one.

In two spatial variables, let

`F₀ = x₁ - t e₀`,  `F₁ = x₂ - t e₁`

be the two degree-one Fueter variables (written with `t` for the distinguished
variable `x₀`).  Then

`D (F₀ F₁) = 2 e₀ e₁ t ≠ 0`,

so `F₀ F₁` is not CK-monogenic, while `F₀ ⋆ F₁` is by construction.  Three
consequences are recorded:

* `ckDirac_ambient_mul_ne_zero` — the ambient product leaves the monogenic
  subspace;
* `ckProduct_ne_ambient_mul` — the CK/Fueter product is genuinely different from
  the ambient one, so `CK.Product` is not redundant;
* `coe_mul_ne_mul_coe` — the coercion `↥(ckMonogenicSubmodule n) → CKPolynomial n`
  is *not* multiplicative, which is finding `R3` of `docs/audit.md` exhibited
  concretely.  A consumer who writes `↑(F * G)` expecting `↑F * ↑G` is wrong,
  and no elaboration error warns them.

At `n = 1` no such counterexample exists: `Cl_{0,1} ≅ ℂ`, the CK equation is the
Cauchy–Riemann system, and products of monogenics are monogenic.  Two spatial
variables is the minimum.

The nonvanishing is proved by evaluating at the point `t = x₁ = x₂ = 1`, which
turns the CK polynomial into the Clifford number `2 e₀ e₁`; `e₀ e₁ ≠ 0` then
follows from `Cl_{0,2}` being nontrivial, which the canonical basis of
`Euclidean.Basis` supplies.
-/

noncomputable section

namespace CliffordAnalysis

namespace Examples

open MvPolynomial

/-- The `i`th Euclidean Clifford generator in two spatial variables. -/
abbrev gen₂ (i : Fin 2) : EuclideanCliffordAlgebra 2 :=
  CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector i)

/-! ### Nontriviality of `Cl_{0,2}` and of `e₀ e₁` -/

/-- The Euclidean Clifford algebra is nontrivial: its canonical basis has an
`∅` vector, equal to `1`. -/
theorem euclideanCliffordAlgebra_one_ne_zero (n : ℕ) :
    (1 : EuclideanCliffordAlgebra n) ≠ 0 := by
  rw [← euclideanCliffordBasis_empty n]
  exact (euclideanCliffordBasis n).ne_zero ∅

/-- The bivector `e₀ e₁` is nonzero.  If it vanished then multiplying by `e₀`
would force `e₁ = 0`, and then `e₁² = -1` would collapse the algebra. -/
theorem gen₂_mul_gen₂_ne_zero : gen₂ 0 * gen₂ 1 ≠ 0 := by
  intro h
  have h1 : gen₂ 0 * (gen₂ 0 * gen₂ 1) = 0 := by rw [h, mul_zero]
  rw [← mul_assoc,
    show gen₂ 0 * gen₂ 0 = -1 from (standardCliffordFrame 2).gen_sq 0,
    neg_one_mul, neg_eq_zero] at h1
  have h2 : gen₂ 1 * gen₂ 1 = -1 := (standardCliffordFrame 2).gen_sq 1
  rw [h1, mul_zero] at h2
  exact euclideanCliffordAlgebra_one_ne_zero 2 (neg_eq_zero.mp h2.symm)

/-! ### Evaluation of CK polynomials at a point -/

/-- Evaluate a CK polynomial at a point of `ℝ^{1+n}`, producing a Clifford
number.  This is only a device for exhibiting a nonzero CK polynomial; it is
`ℝ`-linear, not an algebra map over the Clifford coefficients. -/
def ckEval₂ (v : Option (Fin 2) → ℝ) :
    CKPolynomial 2 →ₗ[ℝ] EuclideanCliffordAlgebra 2 :=
  (TensorProduct.rid ℝ (EuclideanCliffordAlgebra 2)).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (MvPolynomial.aeval v).toLinearMap

/-- Value of `ckEval₂` on a pure tensor; true by `rfl`, since the map is *defined* as
`TensorProduct.map` followed by the right unitor. -/
@[simp]
theorem ckEval₂_tmul (v : Option (Fin 2) → ℝ) (a : EuclideanCliffordAlgebra 2)
    (p : MvPolynomial (Option (Fin 2)) ℝ) :
    ckEval₂ v (CKPolynomial.tmul a p) = MvPolynomial.eval v p • a :=
  rfl

/-! ### The two Fueter variables, written out -/

/-- The degree-one Fueter variable in explicit pure-tensor form. -/
def fueterVar (i : Fin 2) : CKPolynomial 2 :=
  CKPolynomial.tmul 1 (X (some i)) - CKPolynomial.tmul (gen₂ i) (X none)

/-- `fueterVar` is the library's `ckFueterVariable`. -/
theorem fueterVar_eq_ckFueterVariable (i : Fin 2) :
    fueterVar i = ckFueterVariable i :=
  (ckFueterVariable_eq_spatial_sub_time_generator i).symm

/-- Both Fueter variables are CK-monogenic. -/
theorem ckDirac_fueterVar (i : Fin 2) : ckDirac (fueterVar i) = 0 := by
  rw [fueterVar_eq_ckFueterVariable]
  exact ckDirac_ckFueterVariable i

/-! ### The ambient product and its Dirac derivative -/

/-- The pointwise product of the two Fueter variables, expanded. -/
theorem fueterVar_mul_expand :
    fueterVar 0 * fueterVar 1 =
      CKPolynomial.tmul 1 (X (some (0 : Fin 2)) * X (some 1)) -
        CKPolynomial.tmul (gen₂ 1) (X (some (0 : Fin 2)) * X none) -
        CKPolynomial.tmul (gen₂ 0) (X (none : Option (Fin 2)) * X (some 1)) +
        CKPolynomial.tmul (gen₂ 0 * gen₂ 1)
          (X (none : Option (Fin 2)) * X none) := by
  rw [fueterVar, fueterVar, sub_mul, mul_sub, mul_sub]
  simp only [CKPolynomial.tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one]
  abel

/-- **The computation.**  Evaluated at `t = x₁ = x₂ = 1`, the CK Dirac
derivative of the ambient product is the nonzero bivector `2 e₀ e₁`.  The three
`e₀`- and `e₁`-terms cancel; the bivector terms do not. -/
theorem ckEval₂_ckDirac_fueterVar_mul :
    ckEval₂ (fun _ => (1 : ℝ)) (ckDirac (fueterVar 0 * fueterVar 1)) =
      gen₂ 0 * gen₂ 1 + gen₂ 0 * gen₂ 1 := by
  rw [fueterVar_mul_expand, ckDirac, ckSpatialDirac_eq_sum, Fin.sum_univ_two]
  simp only [map_add, map_sub, ckTimeDerivative_tmul,
    ckSpatialPartialDerivative_tmul, smul_add, smul_sub]
  simp only [Derivation.leibniz, pderiv_X_self,
    pderiv_X_of_ne (show (some (0 : Fin 2)) ≠ none by decide),
    pderiv_X_of_ne (show (some (1 : Fin 2)) ≠ none by decide),
    pderiv_X_of_ne (show (none : Option (Fin 2)) ≠ some (0 : Fin 2) by decide),
    pderiv_X_of_ne (show (none : Option (Fin 2)) ≠ some (1 : Fin 2) by decide),
    pderiv_X_of_ne (show (some (0 : Fin 2)) ≠ some (1 : Fin 2) by decide),
    pderiv_X_of_ne (show (some (1 : Fin 2)) ≠ some (0 : Fin 2) by decide),
    smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
  simp only [TensorProduct.smul_tmul', smul_eq_mul, ckEval₂_tmul, map_add,
    MvPolynomial.eval_X, map_zero, zero_smul, sub_zero, zero_sub, add_smul,
    one_smul, add_zero, mul_one]
  rw [show gen₂ 1 * gen₂ 0 = -(gen₂ 0 * gen₂ 1) from
    eq_neg_of_add_eq_zero_left ((standardCliffordFrame 2).gen_anticommute
      (by decide : (1 : Fin 2) ≠ 0))]
  abel

/-- **The ambient product is not CK-monogenic.** -/
theorem ckDirac_ambient_mul_ne_zero :
    ckDirac (fueterVar 0 * fueterVar 1) ≠ 0 := by
  intro h
  have hsum : (gen₂ 0 * gen₂ 1 + gen₂ 0 * gen₂ 1) = 0 := by
    rw [← ckEval₂_ckDirac_fueterVar_mul, h, map_zero]
  have hsmul : (2 : ℝ) • (gen₂ 0 * gen₂ 1) = 0 := by
    rw [two_smul]
    exact hsum
  rcases smul_eq_zero.mp hsmul with h2 | hz
  · exact absurd h2 (by norm_num)
  · exact gen₂_mul_gen₂_ne_zero hz

/-- **The CK/Fueter product is not the ambient product.**  Hence the transported
multiplication of `CK.Product` is not a redundant repackaging. -/
theorem ckProduct_ne_ambient_mul :
    ckProduct (fueterVar 0) (fueterVar 1) ≠ fueterVar 0 * fueterVar 1 := by
  intro h
  refine ckDirac_ambient_mul_ne_zero ?_
  rw [← h]
  exact ckDirac_ckProduct _ _

/-! ### The coercion out of `ckMonogenicSubmodule` is not multiplicative

Finding `R3` of `docs/audit.md`, from the consumer's side. -/

/-- The first Fueter variable as an element of the CK/Fueter algebra. -/
def fueterElt (i : Fin 2) : ckMonogenicSubmodule 2 :=
  ⟨fueterVar i, mem_ckMonogenicSubmodule.mpr (ckDirac_fueterVar i)⟩

/-- **The coercion is not a ring homomorphism.**  `↑(F * G)` is the CK/Fueter
product, which is monogenic; `↑F * ↑G` is the ambient product, which is not.
Both sides typecheck, and nothing in the `Mul` instance signals the difference. -/
theorem coe_mul_ne_mul_coe :
    ((fueterElt 0 * fueterElt 1 : ckMonogenicSubmodule 2) : CKPolynomial 2) ≠
      (fueterElt 0 : CKPolynomial 2) * (fueterElt 1 : CKPolynomial 2) := by
  rw [ckMonogenic_coe_mul]
  exact ckProduct_ne_ambient_mul

end Examples

end CliffordAnalysis
