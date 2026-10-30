/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.CliffordL2Module

/-!
# `Cl_{0,n}` as a Hilbert module over itself

The hypotheses of `Polynomial/CliffordHilbertModule.lean` are met by the simplest example:
`Cl_{0,n}` (`CliffordSelf`, a copy carrying the real inner product `(a, b)₀ = 2ⁿ [a b̄]₀` of
[BDS82, 1.11], `Polynomial/CliffordL2Module.lean`) and the `Cl_{0,n}`-valued product
`(a, b) = a b̄` (`cliffordSelfProduct`). It is left-linear with trace `(a, b)₀`
(`isCliffordInner_cliffordSelfProduct`), conjugate-symmetric (`cliffordSelfProduct_comm`), and
`‖c a‖² ≤ |c|₀² ‖a‖²` is the `H*`-algebra inequality [BDS82, 1.13] (`inner_smul_self_le`); so the
Cauchy–Schwarz inequality (`cliffordInnerZero_cliffordSelfProduct_le`) and the Riesz theorem
(`exists_eq_cliffordSelfProduct`, every left-linear functional being `a ↦ a ḡ`) apply, and the
hypotheses there are not vacuous.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

namespace Examples

variable (n : ℕ)

/-- The `Cl_{0,n}`-valued product `(a, b) = a b̄`. -/
def cliffordSelfProduct (a b : CliffordSelf n) : EuclideanCliffordAlgebra n :=
  a.toCl * cliffordConj b.toCl

/-- **`Cl_{0,n}` is a Hilbert module over itself** [BDS82, 7.1]: `(a, b) = a b̄` is left-linear with
trace `(a, b)₀`. -/
theorem isCliffordInner_cliffordSelfProduct : IsCliffordInner (cliffordSelfProduct n) where
  add_left a a' b := by
    change (a.toCl + a'.toCl) * cliffordConj b.toCl = _
    exact add_mul _ _ _
  smul_left c a b := by
    change (c * a.toCl) * cliffordConj b.toCl = _
    exact mul_assoc _ _ _
  trace_eq_inner a b := by
    rw [cliffordTrace_apply, inner_cliffordSelf]
    rfl

/-- The product is conjugate-symmetric [BDS82, 7.1 (iii)]. -/
theorem cliffordSelfProduct_comm (a b : CliffordSelf n) :
    cliffordSelfProduct n b a = cliffordConj (cliffordSelfProduct n a b) := by
  rw [cliffordSelfProduct, cliffordSelfProduct, cliffordConj_mul, cliffordConj_cliffordConj]

/-- `‖c a‖² ≤ |c|₀² ‖a‖²` [BDS82, 7.1 (v)], the `H*`-algebra inequality [BDS82, 1.13]. -/
theorem inner_smul_self_le (c : EuclideanCliffordAlgebra n) (a : CliffordSelf n) :
    inner ℝ (c • a) (c • a) ≤ cliffordInnerZero n c c * inner ℝ a a :=
  cliffordInnerZero_mul_self_le c a.toCl

/-- **Cauchy–Schwarz in `Cl_{0,n}`** from [BDS82, 7.5]: `|a b̄|₀ ≤ ‖a‖ ‖b‖`. -/
theorem cliffordInnerZero_cliffordSelfProduct_le (a b : CliffordSelf n) :
    cliffordInnerZero n (cliffordSelfProduct n a b) (cliffordSelfProduct n a b) ≤
      (‖a‖ * ‖b‖) ^ 2 :=
  cliffordInnerZero_cliffordInner_le (isCliffordInner_cliffordSelfProduct n)
    (cliffordSelfProduct_comm n) (inner_smul_self_le n) a b

/-- **Riesz in `Cl_{0,n}`** from [BDS82, 7.6]: a left `Cl_{0,n}`-linear functional is `a ↦ a ḡ`. -/
theorem exists_eq_cliffordSelfProduct
    (T : CliffordSelf n →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    ∃ g, ∀ a, T a = cliffordSelfProduct n a g :=
  exists_eq_cliffordInner (isCliffordInner_cliffordSelfProduct n) T
    (LinearMap.continuous_of_finiteDimensional (traceFunctional ∅ T))

end Examples

end CliffordAnalysis
