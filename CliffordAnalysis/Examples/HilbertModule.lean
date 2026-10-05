/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Polynomial.CliffordHilbertModule

/-!
# `Cl_{0,n}` as a Hilbert module over itself

The hypotheses of `Polynomial/CliffordHilbertModule.lean` are met by the simplest example:
`Cl_{0,n}` (`CliffordSelf`, a copy carrying the inner product) with the real inner product
`(a, b)₀ = 2ⁿ [a b̄]₀` of [BDS82, 1.11] (`cliffordSelfCore`) and the `Cl_{0,n}`-valued product
`(a, b) = a b̄` (`cliffordSelfProduct`). It is left-linear with trace `(a, b)₀`
(`isCliffordInner_cliffordSelfProduct`), conjugate-symmetric (`cliffordSelfProduct_comm`), and
`‖c a‖² ≤ |c|₀² ‖a‖²` is the `H*`-algebra inequality [BDS82, 1.13] (`inner_smul_self_le`); so the
Cauchy–Schwarz inequality (`cliffordInnerZero_cliffordSelfProduct_le`) and the Riesz theorem
(`exists_eq_cliffordSelfProduct`, every left-linear functional being `a ↦ a ḡ`) apply, and the
hypotheses there are not vacuous.

See the reference key in `references.md`.
-/

noncomputable section

namespace CliffordAnalysis

namespace Examples

variable (n : ℕ)

/-- `Cl_{0,n}` as a left module over itself, to carry the inner product `(a, b)₀`. -/
def CliffordSelf : Type := EuclideanCliffordAlgebra n

instance : AddCommGroup (CliffordSelf n) :=
  inferInstanceAs (AddCommGroup (EuclideanCliffordAlgebra n))

instance : Module ℝ (CliffordSelf n) := inferInstanceAs (Module ℝ (EuclideanCliffordAlgebra n))

instance : Module (EuclideanCliffordAlgebra n) (CliffordSelf n) :=
  inferInstanceAs (Module (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n))

instance : IsScalarTower ℝ (EuclideanCliffordAlgebra n) (CliffordSelf n) :=
  inferInstanceAs (IsScalarTower ℝ (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n))

instance : FiniteDimensional ℝ (CliffordSelf n) :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanCliffordAlgebra n))

variable {n} in
/-- The underlying Clifford number. -/
def CliffordSelf.toCl (a : CliffordSelf n) : EuclideanCliffordAlgebra n := a

theorem cliffordInnerZero_self_eq_zero {a : EuclideanCliffordAlgebra n}
    (h : cliffordInnerZero n a a = 0) : a = 0 := by
  rw [cliffordInnerZero, cliffordScalarCoord_mul_comm] at h
  exact (cliffordScalarCoord_cliffordConj_mul_self_eq_zero_iff a).mp
    ((mul_eq_zero.mp h).resolve_left (by positivity))

theorem cliffordInnerZero_self_nonneg (a : EuclideanCliffordAlgebra n) :
    0 ≤ cliffordInnerZero n a a := by
  rw [cliffordInnerZero, cliffordScalarCoord_mul_comm]
  exact mul_nonneg (by positivity) (cliffordScalarCoord_cliffordConj_mul_self_nonneg _)

theorem cliffordInnerZero_add_left (a b c : EuclideanCliffordAlgebra n) :
    cliffordInnerZero n (a + b) c = cliffordInnerZero n a c + cliffordInnerZero n b c := by
  rw [cliffordInnerZero, cliffordInnerZero, cliffordInnerZero, add_mul, map_add, mul_add]

theorem cliffordInnerZero_smul_left (r : ℝ) (a b : EuclideanCliffordAlgebra n) :
    cliffordInnerZero n (r • a) b = r * cliffordInnerZero n a b := by
  rw [cliffordInnerZero, cliffordInnerZero, smul_mul_assoc, map_smul, smul_eq_mul]
  ring

/-- `(a, b)₀ = 2ⁿ [a b̄]₀` as an inner product [BDS82, 1.11]. -/
@[instance_reducible]
def cliffordSelfCore : InnerProductSpace.Core ℝ (CliffordSelf n) where
  inner a b := cliffordInnerZero n a.toCl b.toCl
  conj_inner_symm a b := by
    rw [conj_trivial]
    exact cliffordInnerZero_comm _ _
  re_inner_nonneg a := cliffordInnerZero_self_nonneg n _
  add_left a b c := cliffordInnerZero_add_left n a.toCl b.toCl c.toCl
  smul_left a b r := by
    rw [conj_trivial]
    exact cliffordInnerZero_smul_left n r a.toCl b.toCl
  definite a h := cliffordInnerZero_self_eq_zero n h

instance : NormedAddCommGroup (CliffordSelf n) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ (cliffordSelfCore n)

instance : InnerProductSpace ℝ (CliffordSelf n) :=
  InnerProductSpace.ofCore (cliffordSelfCore n).toCore

instance : CompleteSpace (CliffordSelf n) := FiniteDimensional.complete ℝ _

theorem inner_cliffordSelf (a b : CliffordSelf n) :
    inner ℝ a b = cliffordInnerZero n a.toCl b.toCl := rfl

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
