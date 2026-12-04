/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.FunctionTheory.NonMonogenicExamples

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

The nonvanishing is `ckDirac_ckFueterVariable_mul_ne_zero` of `FunctionTheory/NonMonogenicExamples.lean`
(evaluation at the point `t = x₁ = x₂ = 1`, which turns the CK polynomial into the Clifford number
`2 e₀ e₁ ≠ 0`).
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

namespace Examples

open MvPolynomial

/-! ### The two Fueter variables, written out -/

/-- The degree-one Fueter variable in explicit pure-tensor form. -/
def fueterVar (i : Fin 2) : CKPolynomial 2 :=
  CKPolynomial.tmul 1 (X (some i)) - CKPolynomial.tmul (nonMonogenicGen i) (X none)

/-- `fueterVar` is the library's `ckFueterVariable`. -/
theorem fueterVar_eq_ckFueterVariable (i : Fin 2) :
    fueterVar i = ckFueterVariable i :=
  (ckFueterVariable_eq_spatial_sub_time_generator i).symm

/-- Both Fueter variables are CK-monogenic. -/
theorem ckDirac_fueterVar (i : Fin 2) : ckDirac (fueterVar i) = 0 := by
  rw [fueterVar_eq_ckFueterVariable]
  exact ckDirac_ckFueterVariable i

/-! ### The ambient product -/

/-- **The ambient product is not CK-monogenic**: `ckDirac_ckFueterVariable_mul_ne_zero` of
`FunctionTheory/NonMonogenicExamples.lean`, which evaluates `D(F₀F₁)` at `t = x₁ = x₂ = 1` to `2 e₀ e₁ ≠ 0`. -/
theorem ckDirac_ambient_mul_ne_zero :
    ckDirac (fueterVar 0 * fueterVar 1) ≠ 0 := by
  rw [fueterVar_eq_ckFueterVariable, fueterVar_eq_ckFueterVariable]
  exact ckDirac_ckFueterVariable_mul_ne_zero.2.2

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
