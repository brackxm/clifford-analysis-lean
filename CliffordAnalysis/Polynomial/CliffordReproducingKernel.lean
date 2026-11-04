/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.CliffordHilbertModule

/-!
# Hilbert `Cl_{0,n}`-modules with reproducing kernel

[DB78, §1.2.3]: a Hilbert `Cl_{0,n}`-module `X` carrying evaluations `T_t`, `t ∈ E`, left
`Cl_{0,n}`-linear, has a reproducing kernel, `T_t f = (f, k_t)` for some `k_t ∈ X`, iff each
evaluation is bounded, `|T_t f|₀ ≤ C(t) ‖f‖` (`exists_reproducing_iff`, the Aronszajn–Bergman
theorem [DB78, Theorem 1.3]), and then the kernel is unique (`reproducing_unique`,
[DB78, Proposition 1.6]).  As in `Polynomial/CliffordHilbertModule.lean` this is the mirror image of
the source: left modules, products left-linear in the first argument; the bound is squared.

The paper's own statements: `Literature/DelangheBrackx1978HilbertModules.lean`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [Module (EuclideanCliffordAlgebra n) X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]
  {c : X → X → EuclideanCliffordAlgebra n}

/-- **The Aronszajn–Bergman theorem** [DB78, Theorem 1.3]: the evaluations `T_t` are represented,
`T_t f = (f, k_t)`, iff each is bounded, `|T_t f|₀² ≤ (C(t) ‖f‖)²`. -/
theorem exists_reproducing_iff (hc : IsCliffordInner c) (hs : ∀ f g, c g f = cliffordConj (c f g))
    (hv : ∀ (a : EuclideanCliffordAlgebra n) (f : X),
      inner ℝ (a • f) (a • f) ≤ cliffordInnerZero n a a * inner ℝ f f)
    {E : Type*} (T : E → X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    (∃ k : E → X, ∀ t f, T t f = c f (k t)) ↔
      ∀ t, ∃ C : ℝ, ∀ f, cliffordInnerZero n (T t f) (T t f) ≤ (C * ‖f‖) ^ 2 := by
  constructor
  · rintro ⟨k, hk⟩ t
    refine ⟨‖k t‖, fun f => ?_⟩
    rw [hk t f, mul_comm]
    exact cliffordInnerZero_cliffordInner_le hc hs hv f (k t)
  · intro h
    choose C hC using h
    have hk : ∀ t, ∃ g, ∀ f, T t f = c f g := fun t => by
      refine exists_eq_cliffordInner hc (T t) ?_
      refine AddMonoidHomClass.continuous_of_bound (traceFunctional ∅ (T t)) (√(2 ^ n) * |C t|)
        fun f => ?_
      rw [Real.norm_eq_abs]
      exact abs_traceFunctional_le_of_bounded (normSeminorm ℝ X) (hC t) ∅ f
    choose k hk using hk
    exact ⟨k, hk⟩

omit [CompleteSpace X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
/-- **The reproducing kernel is unique** [DB78, Proposition 1.6]. -/
theorem reproducing_unique (hc : IsCliffordInner c) {E : Type*}
    (T : E → X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) {k k' : E → X}
    (hk : ∀ t f, T t f = c f (k t)) (hk' : ∀ t f, T t f = c f (k' t)) : k = k' :=
  funext fun t => cliffordInner_right_injective hc fun f => by rw [← hk, hk']

end CliffordAnalysis
