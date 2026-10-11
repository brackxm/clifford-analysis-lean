/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Polynomial.CliffordHStar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Proper systems of seminorms and the dual of a `Cl_{0,n}`-module

[BDS82, 2.2–2.7, pp. 13–16], for left modules over `A = Cl_{0,n}` (the source's `C(V_{n,0})`).

* **The algebraic dual** [BDS82, 2.3, p. 14]: the left `A`-linear functionals `X*alg` form a right
  `A`-module through `⟨Tμ, f⟩ = ⟨T, f⟩ μ` — mathlib's module structure over `Aᵐᵒᵖ`
  (`op_smul_cliffordFunctional_apply`); on a bi-module, `⟨μT, f⟩ = ⟨T, fμ⟩` is left `A`-linear
  (`cliffordFunctionalLeftAct`) and makes `X*alg` a bi-module; for right functionals,
  `⟨μS, f⟩ = μ⟨S, f⟩` and `⟨Sμ, f⟩ = ⟨S, μf⟩` (`cliffordRightFunctionalAct`).
* **The norm** `|λ|₀ = √(λ, λ)₀` [BDS82, 1.11, p. 9] (`cliffordNormZero`): a norm,
  `|λ μ|₀ ≤ |λ|₀ |μ|₀` (`cliffordNormZero_add_le`, `cliffordNormZero_smul`,
  `cliffordNormZero_eq_zero_iff`, `cliffordNormZero_mul_le`).
* **Proper systems of seminorms** [BDS82, 2.4, pp. 14–15]: `IsProperSeminormSystem`, the
  conditions [P₁]–[P₃], stated for an action `act` of `A` so that they cover left modules
  (`act = (· • ·)`) and the right module `X*` alike; with the topology they generate, `X` is a
  locally convex Hausdorff space (`IsProperSeminormSystem.t2Space_and_locallyConvexSpace`).
* **Weaker and equivalent systems** [BDS82, 2.5, p. 15]: `SeminormSystemWeaker` is a preorder and
  `SeminormSystemEquiv` an equivalence relation (`seminormSystemWeaker_trans`,
  `seminormSystemEquiv_symm`); a weaker system has a coarser topology, equivalent systems the same
  one (`seminormSystemTopology_le_of_weaker`, `seminormSystemTopology_eq_of_equiv`), and
  boundedness only depends on the systems up to equivalence (`IsBoundedOperator.mono`,
  `IsBoundedFunctional.mono`).
* **Bounded operators and the dual** [BDS82, 2.6, p. 15]: the bounded left-linear operators form a
  real subspace `𝓛(X, Y)` of `L(X, Y)` (`boundedOperators`), [P₂] bounding a sum, and the bounded
  functionals a right `A`-submodule `X*` of `X*alg` (`cliffordDual`), by `|λμ|₀ ≤ |λ|₀ |μ|₀`.
* **The seminorms of `𝓛(X, Y)` and of the dual** [BDS82, 2.7, pp. 15–16]: for a bounded set `B`,
  `p_{q,B}(T) = sup_{f ∈ B} q(T f)` is a seminorm on `𝓛(X, Y)` (`operatorSeminorm`), and for a
  family `F` of bounded sets with (i) `⋃ F = X`, (ii) `B₁ ∪ B₂ ⊆ C B` for some `B ∈ F`, the
  `p_{q,B}`, `q ∈ Q`, `B ∈ F`, satisfy [P₂] and [P₃]
  (`operatorSeminormSystem_directed_separating`). For `Y = A`,
  `p_B(T) = sup_{f ∈ B} |⟨T, f⟩|₀` (`dualSeminorm`), and the `p_B`, `B ∈ F`, form a proper system
  on the right module `X*` with `C₀ = 1` (`isProperSeminormSystem_dualSeminormSystem`). The finite
  sets and the bounded sets are such families (`isAdmissibleFamily_finite`,
  `isAdmissibleFamily_bounded`): the weak and the strong topology of `X*`
  (`weakDualSeminorms`, `strongDualSeminorms`, `seminormSystemWeaker_weak_strong`).

Deviations. [P₂] is stated for every finite subfamily, the empty one included, so a proper system
is nonempty, as the source's systems are and as the boundedness of the zero operator needs. The
source's right-module structure `(Tμ)(f) = T(f)μ` on `L(X, Y)` in 2.3 needs a right
multiplication on `Y`; it is formalized for `Y = A`, the case the source then uses (`X*alg`). For
the same reason [P₁] (ii) for `P_{Q,F}` on `𝓛(X, Y)` is stated only for `Y = A`, `Q = {|·|₀}`.
The real dual `X'` of 2.6 is the bounded real functionals, related to `X*` in
`CliffordAnalysis.Polynomial.CliffordFunctionals` (2.9) and `Polynomial/QuadraticSpaceRealDual.lean`.
-/

open Finset MulOpposite
open scoped Pointwise

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### The norm `|λ|₀` [BDS82, 1.11] -/

/-- The norm `|λ|₀ = √(λ, λ)₀ = 2^{n/2} (∑_A λ_A²)^{1/2}` of [BDS82, 1.11, p. 9]. -/
def cliffordNormZero (n : ℕ) (a : EuclideanCliffordAlgebra n) : ℝ :=
  Real.sqrt (cliffordInnerZero n a a)

/-- The coefficient vector of `a`, in Euclidean space. -/
def cliffordCoeffVector (a : EuclideanCliffordAlgebra n) : EuclideanSpace ℝ (Finset (Fin n)) :=
  WithLp.toLp 2 ⇑((euclideanCliffordBasis n).repr a)

theorem cliffordCoeffVector_add (a b : EuclideanCliffordAlgebra n) :
    cliffordCoeffVector (a + b) = cliffordCoeffVector a + cliffordCoeffVector b := by
  rw [cliffordCoeffVector, cliffordCoeffVector, cliffordCoeffVector, map_add, Finsupp.coe_add,
    WithLp.toLp_add]

theorem cliffordCoeffVector_smul (r : ℝ) (a : EuclideanCliffordAlgebra n) :
    cliffordCoeffVector (r • a) = r • cliffordCoeffVector a := by
  rw [cliffordCoeffVector, cliffordCoeffVector, map_smul, Finsupp.coe_smul, WithLp.toLp_smul]

/-- `|a|₀ = 2^{n/2} ‖(a_A)_A‖`. -/
theorem cliffordNormZero_eq (a : EuclideanCliffordAlgebra n) :
    cliffordNormZero n a = Real.sqrt (2 ^ n) * ‖cliffordCoeffVector a‖ := by
  rw [cliffordNormZero, cliffordInnerZero_self, Real.sqrt_mul (by positivity),
    EuclideanSpace.norm_eq]
  simp [cliffordCoeffVector, Real.norm_eq_abs, sq_abs]

theorem cliffordNormZero_nonneg (a : EuclideanCliffordAlgebra n) : 0 ≤ cliffordNormZero n a :=
  Real.sqrt_nonneg _

theorem cliffordInnerZero_self_nonneg (a : EuclideanCliffordAlgebra n) :
    0 ≤ cliffordInnerZero n a a := by
  rw [cliffordInnerZero_self]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

theorem cliffordNormZero_sq (a : EuclideanCliffordAlgebra n) :
    cliffordNormZero n a ^ 2 = cliffordInnerZero n a a :=
  Real.sq_sqrt (cliffordInnerZero_self_nonneg a)

/-- The triangle inequality for `|·|₀`. -/
theorem cliffordNormZero_add_le (a b : EuclideanCliffordAlgebra n) :
    cliffordNormZero n (a + b) ≤ cliffordNormZero n a + cliffordNormZero n b := by
  rw [cliffordNormZero_eq, cliffordNormZero_eq, cliffordNormZero_eq, cliffordCoeffVector_add,
    ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

/-- `|r a|₀ = |r| |a|₀` for real `r`. -/
theorem cliffordNormZero_smul (r : ℝ) (a : EuclideanCliffordAlgebra n) :
    cliffordNormZero n (r • a) = |r| * cliffordNormZero n a := by
  rw [cliffordNormZero_eq, cliffordNormZero_eq, cliffordCoeffVector_smul, norm_smul,
    Real.norm_eq_abs]
  ring

theorem cliffordNormZero_eq_zero_iff (a : EuclideanCliffordAlgebra n) :
    cliffordNormZero n a = 0 ↔ a = 0 := by
  constructor
  · intro h
    rw [cliffordNormZero_eq, mul_eq_zero, norm_eq_zero] at h
    rcases h with h | h
    · exact absurd h (Real.sqrt_ne_zero'.mpr (by positivity))
    · refine (euclideanCliffordBasis n).repr.injective ?_
      rw [map_zero]
      ext s
      exact congrFun (congrArg WithLp.ofLp h) s
  · rintro rfl
    simp [cliffordNormZero, cliffordInnerZero]

/-- **`|λ μ|₀ ≤ |λ|₀ |μ|₀`** [BDS82, 1.11, p. 9]. -/
theorem cliffordNormZero_mul_le (a b : EuclideanCliffordAlgebra n) :
    cliffordNormZero n (a * b) ≤ cliffordNormZero n a * cliffordNormZero n b := by
  rw [cliffordNormZero, cliffordNormZero, cliffordNormZero,
    ← Real.sqrt_mul (cliffordInnerZero_self_nonneg a)]
  exact Real.sqrt_le_sqrt (cliffordInnerZero_mul_self_le a b)

/-! ### The algebraic dual as a right module [BDS82, 2.3] -/

section AlgebraicDual

variable {X : Type*} [AddCommGroup X] [Module (EuclideanCliffordAlgebra n) X]

/-- **The algebraic dual is a right `A`-module** [BDS82, 2.3, p. 14]: `⟨Tμ, f⟩ = ⟨T, f⟩ μ`, the
right action being mathlib's module structure of `X →ₗ[A] A` over `Aᵐᵒᵖ`. -/
theorem op_smul_cliffordFunctional_apply
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n)
    (μ : EuclideanCliffordAlgebra n) (f : X) : (op μ • T) f = T f * μ := rfl

/-- `(Tμ)ν = T(μν)` [BDS82, 2.3, p. 14]. -/
theorem op_smul_op_smul_cliffordFunctional
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n)
    (μ ν : EuclideanCliffordAlgebra n) : op ν • op μ • T = op (μ * ν) • T := by
  rw [smul_smul, op_mul]

variable [Module (EuclideanCliffordAlgebra n)ᵐᵒᵖ X]
  [SMulCommClass (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n)ᵐᵒᵖ X]

/-- The left action on the dual of a bi-module, `⟨μT, f⟩ = ⟨T, fμ⟩` [BDS82, 2.3, p. 14]. -/
def cliffordFunctionalLeftAct (μ : EuclideanCliffordAlgebra n)
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n where
  toFun f := T (op μ • f)
  map_add' f g := by rw [smul_add, map_add]
  map_smul' a f := by rw [RingHom.id_apply, ← smul_comm a (op μ) f, map_smul]

theorem cliffordFunctionalLeftAct_apply (μ : EuclideanCliffordAlgebra n)
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) (f : X) :
    cliffordFunctionalLeftAct μ T f = T (op μ • f) := rfl

/-- `μ(νT) = (μν)T`: a left action [BDS82, 2.3, p. 14]. -/
theorem cliffordFunctionalLeftAct_mul (μ ν : EuclideanCliffordAlgebra n)
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    cliffordFunctionalLeftAct μ (cliffordFunctionalLeftAct ν T) =
      cliffordFunctionalLeftAct (μ * ν) T := by
  ext f
  simp only [cliffordFunctionalLeftAct_apply, smul_smul, op_mul]

theorem cliffordFunctionalLeftAct_one
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    cliffordFunctionalLeftAct 1 T = T := by
  ext f
  rw [cliffordFunctionalLeftAct_apply, op_one, one_smul]

theorem cliffordFunctionalLeftAct_add_left (μ ν : EuclideanCliffordAlgebra n)
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    cliffordFunctionalLeftAct (μ + ν) T =
      cliffordFunctionalLeftAct μ T + cliffordFunctionalLeftAct ν T := by
  ext f
  simp only [cliffordFunctionalLeftAct_apply, op_add, add_smul, map_add, LinearMap.add_apply]

theorem cliffordFunctionalLeftAct_add_right (μ : EuclideanCliffordAlgebra n)
    (T S : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    cliffordFunctionalLeftAct μ (T + S) =
      cliffordFunctionalLeftAct μ T + cliffordFunctionalLeftAct μ S := rfl

/-- **`X*alg` of a bi-module is a bi-module**: `(μT)ν = μ(Tν)` [BDS82, 2.3, p. 14]. -/
theorem cliffordFunctionalLeftAct_op_smul (μ ν : EuclideanCliffordAlgebra n)
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    op ν • cliffordFunctionalLeftAct μ T = cliffordFunctionalLeftAct μ (op ν • T) := rfl

/-- The right action on the right functionals of a bi-module, `⟨Sμ, f⟩ = ⟨S, μf⟩`
[BDS82, 2.3, p. 14]; the left one, `⟨μS, f⟩ = μ⟨S, f⟩`, is mathlib's module structure
(`smul_cliffordRightFunctional_apply`). -/
def cliffordRightFunctionalAct
    (S : X →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ] EuclideanCliffordAlgebra n)
    (μ : EuclideanCliffordAlgebra n) :
    X →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ] EuclideanCliffordAlgebra n :=
  S ∘ₗ DistribSMul.toLinearMap (EuclideanCliffordAlgebra n)ᵐᵒᵖ X μ

theorem cliffordRightFunctionalAct_apply
    (S : X →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ] EuclideanCliffordAlgebra n)
    (μ : EuclideanCliffordAlgebra n) (f : X) :
    cliffordRightFunctionalAct S μ f = S (μ • f) := rfl

omit [Module (EuclideanCliffordAlgebra n) X]
  [SMulCommClass (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n)ᵐᵒᵖ X] in
/-- `⟨μS, f⟩ = μ⟨S, f⟩` [BDS82, 2.3, p. 14]. -/
theorem smul_cliffordRightFunctional_apply
    (S : X →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ] EuclideanCliffordAlgebra n)
    (μ : EuclideanCliffordAlgebra n) (f : X) : (μ • S) f = μ * S f := rfl

/-- `(Sμ)ν = S(μν)`: a right action [BDS82, 2.3, p. 14]. -/
theorem cliffordRightFunctionalAct_mul
    (S : X →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ] EuclideanCliffordAlgebra n)
    (μ ν : EuclideanCliffordAlgebra n) :
    cliffordRightFunctionalAct (cliffordRightFunctionalAct S μ) ν =
      cliffordRightFunctionalAct S (μ * ν) := by
  ext f
  simp only [cliffordRightFunctionalAct_apply, smul_smul]

end AlgebraicDual

/-! ### Proper systems of seminorms [BDS82, 2.4] -/

section Systems

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- **A proper system of seminorms** [BDS82, 2.4, pp. 14–15], for an action `act` of
`A = Cl_{0,n}` on `X`: real seminorms (so [P₁] (i) and `p(λ f) = |λ| p(f)` for real `λ`) with
[P₁] (ii) `p(λ f) ≤ C₀ |λ|₀ p(f)` for one `C₀ ≥ 1`; [P₂] every finite subfamily is dominated by
`C p` for one `p ∈ P`; [P₃] `p(f) = 0` for all `p ∈ P` forces `f = 0`. -/
structure IsProperSeminormSystem (act : EuclideanCliffordAlgebra n → X → X)
    (P : Set (Seminorm ℝ X)) : Prop where
  /-- [P₁] (ii). -/
  bound : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ p ∈ P, ∀ a f, p (act a f) ≤ C₀ * cliffordNormZero n a * p f
  /-- [P₂]. -/
  directed : ∀ s : Finset (Seminorm ℝ X), ↑s ⊆ P →
    ∃ p ∈ P, ∃ C : ℝ, 0 < C ∧ ∀ q ∈ s, ∀ f, q f ≤ C * p f
  /-- [P₃]. -/
  separating : ∀ f, (∀ p ∈ P, p f = 0) → f = 0

theorem IsProperSeminormSystem.nonempty {act : EuclideanCliffordAlgebra n → X → X}
    {P : Set (Seminorm ℝ X)} (hP : IsProperSeminormSystem act P) : P.Nonempty := by
  obtain ⟨p, hp, -⟩ := hP.directed ∅ (by simp)
  exact ⟨p, hp⟩

/-- Two members of a proper system are dominated by one, [P₂] for `k = 2`. -/
theorem IsProperSeminormSystem.exists_le_two {act : EuclideanCliffordAlgebra n → X → X}
    {P : Set (Seminorm ℝ X)} (hP : IsProperSeminormSystem act P) {p₁ p₂ : Seminorm ℝ X}
    (h₁ : p₁ ∈ P) (h₂ : p₂ ∈ P) :
    ∃ p ∈ P, ∃ C : ℝ, 0 < C ∧ ∀ f, p₁ f ≤ C * p f ∧ p₂ f ≤ C * p f := by
  classical
  obtain ⟨p, hp, C, hC, h⟩ := hP.directed {p₁, p₂} (by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact h₁
    · rw [Finset.mem_singleton.mp hq]; exact h₂)
  exact ⟨p, hp, C, hC, fun f => ⟨h p₁ (by simp) f, h p₂ (by simp) f⟩⟩

/-- `P` is weaker than `Q`, `P < Q` [BDS82, 2.5, p. 15]: every `p ∈ P` is bounded by some
`C q`, `q ∈ Q`. -/
def SeminormSystemWeaker (P Q : Set (Seminorm ℝ X)) : Prop :=
  ∀ p ∈ P, ∃ q ∈ Q, ∃ C : ℝ, 0 < C ∧ ∀ f, p f ≤ C * q f

/-- `P` and `Q` are equivalent, `P ≃ Q` [BDS82, 2.5, p. 15]: `P < Q` and `Q < P`. -/
def SeminormSystemEquiv (P Q : Set (Seminorm ℝ X)) : Prop :=
  SeminormSystemWeaker P Q ∧ SeminormSystemWeaker Q P

theorem seminormSystemWeaker_refl (P : Set (Seminorm ℝ X)) : SeminormSystemWeaker P P :=
  fun p hp => ⟨p, hp, 1, one_pos, fun f => by rw [one_mul]⟩

theorem seminormSystemWeaker_trans {P Q R : Set (Seminorm ℝ X)} (hPQ : SeminormSystemWeaker P Q)
    (hQR : SeminormSystemWeaker Q R) : SeminormSystemWeaker P R := by
  intro p hp
  obtain ⟨q, hq, C, hC, h⟩ := hPQ p hp
  obtain ⟨r, hr, C', hC', h'⟩ := hQR q hq
  refine ⟨r, hr, C * C', mul_pos hC hC', fun f => ?_⟩
  calc p f ≤ C * q f := h f
    _ ≤ C * (C' * r f) := mul_le_mul_of_nonneg_left (h' f) hC.le
    _ = C * C' * r f := by ring

theorem seminormSystemEquiv_refl (P : Set (Seminorm ℝ X)) : SeminormSystemEquiv P P :=
  ⟨seminormSystemWeaker_refl P, seminormSystemWeaker_refl P⟩

theorem seminormSystemEquiv_symm {P Q : Set (Seminorm ℝ X)} (h : SeminormSystemEquiv P Q) :
    SeminormSystemEquiv Q P :=
  ⟨h.2, h.1⟩

theorem seminormSystemEquiv_trans {P Q R : Set (Seminorm ℝ X)} (hPQ : SeminormSystemEquiv P Q)
    (hQR : SeminormSystemEquiv Q R) : SeminormSystemEquiv P R :=
  ⟨seminormSystemWeaker_trans hPQ.1 hQR.1, seminormSystemWeaker_trans hQR.2 hPQ.2⟩

/-- The topology of a system of seminorms `P`, the one mathlib generates from the family
`(p)_{p ∈ P}`. -/
@[instance_reducible]
def seminormSystemTopology (P : Set (Seminorm ℝ X)) : TopologicalSpace X :=
  (SeminormFamily.moduleFilterBasis (fun p : P => p.1)).topology

theorem withSeminorms_seminormSystemTopology (P : Set (Seminorm ℝ X)) :
    @WithSeminorms ℝ X P _ _ _ (fun p : P => p.1) (seminormSystemTopology P) :=
  @WithSeminorms.mk ℝ X P _ _ _ _ (seminormSystemTopology P) rfl

/-- **A proper system makes `X` a locally convex Hausdorff space** [BDS82, 2.4, p. 15]; [P₃] gives
the separation. -/
theorem IsProperSeminormSystem.t2Space_and_locallyConvexSpace
    {act : EuclideanCliffordAlgebra n → X → X} {P : Set (Seminorm ℝ X)}
    (hP : IsProperSeminormSystem act P) :
    @T2Space X (seminormSystemTopology P) ∧
      @LocallyConvexSpace ℝ X _ _ _ _ (seminormSystemTopology P) := by
  let := seminormSystemTopology P
  have hw := withSeminorms_seminormSystemTopology P
  have : IsTopologicalAddGroup X := hw.isTopologicalAddGroup
  have : T1Space X := hw.T1_of_separating fun f hf => by
    by_contra h
    push Not at h
    exact hf (hP.separating f fun p hp => h ⟨p, hp⟩)
  exact ⟨(IsTopologicalAddGroup.t2Space_iff_zero_closed).mpr isClosed_singleton,
    hw.toLocallyConvexSpace⟩

/-- **A weaker system gives a coarser topology** [BDS82, 2.5, p. 15]: if `P < Q`, the topology
of `Q` is finer than that of `P`. -/
theorem seminormSystemTopology_le_of_weaker {P Q : Set (Seminorm ℝ X)}
    (h : SeminormSystemWeaker P Q) : seminormSystemTopology Q ≤ seminormSystemTopology P := by
  rw [← continuous_id_iff_le]
  refine WithSeminorms.continuous_of_isBounded (withSeminorms_seminormSystemTopology Q)
    (withSeminorms_seminormSystemTopology P) (LinearMap.id : X →ₗ[ℝ] X)
    (Seminorm.IsBounded.of_real fun p => ?_)
  obtain ⟨q, hq, C, -, hpq⟩ := h p.1 p.2
  refine ⟨{⟨q, hq⟩}, C, fun f => ?_⟩
  rw [Finset.sup_singleton]
  exact hpq f

/-- **Equivalent systems give the same topology** [BDS82, 2.5, p. 15]. -/
theorem seminormSystemTopology_eq_of_equiv {P Q : Set (Seminorm ℝ X)}
    (h : SeminormSystemEquiv P Q) : seminormSystemTopology P = seminormSystemTopology Q :=
  le_antisymm (seminormSystemTopology_le_of_weaker h.2) (seminormSystemTopology_le_of_weaker h.1)

end Systems

/-! ### Bounded operators and the dual [BDS82, 2.6] -/

section Bounded

variable {X : Type*} [AddCommGroup X] [Module (EuclideanCliffordAlgebra n) X] [Module ℝ X]
  [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]
variable {Y : Type*} [AddCommGroup Y] [Module (EuclideanCliffordAlgebra n) Y] [Module ℝ Y]
  [IsScalarTower ℝ (EuclideanCliffordAlgebra n) Y]

/-- A left `A`-linear `T : X → Y` is **bounded** for the systems `P` on `X` and `Q` on `Y`
[BDS82, 2.6, p. 15]: for each `q ∈ Q` there are `p ∈ P` and `C > 0` with `q(T f) ≤ C p(f)`. -/
def IsBoundedOperator (P : Set (Seminorm ℝ X)) (Q : Set (Seminorm ℝ Y))
    (T : X →ₗ[EuclideanCliffordAlgebra n] Y) : Prop :=
  ∀ q ∈ Q, ∃ p ∈ P, ∃ C : ℝ, 0 < C ∧ ∀ f, q (T f) ≤ C * p f

omit [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]
  [IsScalarTower ℝ (EuclideanCliffordAlgebra n) Y] in
/-- Boundedness passes to a stronger system on `X` and a weaker one on `Y`; so it only depends on
the systems up to equivalence [BDS82, 2.5–2.6, p. 15]. -/
theorem IsBoundedOperator.mono {P P' : Set (Seminorm ℝ X)} {Q Q' : Set (Seminorm ℝ Y)}
    {T : X →ₗ[EuclideanCliffordAlgebra n] Y} (hT : IsBoundedOperator P Q T)
    (hP : SeminormSystemWeaker P P') (hQ : SeminormSystemWeaker Q' Q) :
    IsBoundedOperator P' Q' T := by
  intro q' hq'
  obtain ⟨q, hq, C₁, hC₁, h₁⟩ := hQ q' hq'
  obtain ⟨p, hp, C₂, hC₂, h₂⟩ := hT q hq
  obtain ⟨p', hp', C₃, hC₃, h₃⟩ := hP p hp
  refine ⟨p', hp', C₁ * C₂ * C₃, by positivity, fun f => ?_⟩
  calc q' (T f) ≤ C₁ * q (T f) := h₁ _
    _ ≤ C₁ * (C₂ * p f) := mul_le_mul_of_nonneg_left (h₂ f) hC₁.le
    _ ≤ C₁ * (C₂ * (C₃ * p' f)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₃ f) hC₂.le) hC₁.le
    _ = C₁ * C₂ * C₃ * p' f := by ring

/-- **The bounded operators `𝓛(X, Y)` form a subspace of `L(X, Y)`** [BDS82, 2.6, p. 15]; a sum
is bounded through [P₂]. -/
def boundedOperators {act : EuclideanCliffordAlgebra n → X → X} {P : Set (Seminorm ℝ X)}
    (hP : IsProperSeminormSystem act P) (Q : Set (Seminorm ℝ Y)) :
    Submodule ℝ (X →ₗ[EuclideanCliffordAlgebra n] Y) where
  carrier := {T | IsBoundedOperator P Q T}
  zero_mem' := fun q _ => by
    obtain ⟨p, hp⟩ := hP.nonempty
    exact ⟨p, hp, 1, one_pos, fun f => by simp⟩
  add_mem' := by
    intro T S hT hS q hq
    obtain ⟨p₁, hp₁, C₁, hC₁, h₁⟩ := hT q hq
    obtain ⟨p₂, hp₂, C₂, hC₂, h₂⟩ := hS q hq
    obtain ⟨p, hp, C, hC, h⟩ := hP.exists_le_two hp₁ hp₂
    refine ⟨p, hp, (C₁ + C₂) * C, by positivity, fun f => ?_⟩
    calc q ((T + S) f) ≤ q (T f) + q (S f) := map_add_le_add q _ _
      _ ≤ C₁ * (C * p f) + C₂ * (C * p f) := add_le_add
          ((h₁ f).trans (mul_le_mul_of_nonneg_left (h f).1 hC₁.le))
          ((h₂ f).trans (mul_le_mul_of_nonneg_left (h f).2 hC₂.le))
      _ = (C₁ + C₂) * C * p f := by ring
  smul_mem' := by
    intro r T hT q hq
    obtain ⟨p, hp, C, hC, h⟩ := hT q hq
    refine ⟨p, hp, (|r| + 1) * C, by positivity, fun f => ?_⟩
    rw [LinearMap.smul_apply, map_smul_eq_mul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (by linarith) (h f) (apply_nonneg _ _) (by positivity)

/-- A left `A`-linear functional is **bounded** [BDS82, 2.6, p. 15]: `|⟨T, f⟩|₀ ≤ C p(f)` for some
`p ∈ P` and `C > 0`. -/
def IsBoundedFunctional (P : Set (Seminorm ℝ X))
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) : Prop :=
  ∃ p ∈ P, ∃ C : ℝ, 0 < C ∧ ∀ f, cliffordNormZero n (T f) ≤ C * p f

/-- **The dual `X*`** [BDS82, 2.6, p. 15]: the bounded left-linear functionals, a right
`A`-submodule of the algebraic dual `X*alg`. -/
def cliffordDual {act : EuclideanCliffordAlgebra n → X → X} {P : Set (Seminorm ℝ X)}
    (hP : IsProperSeminormSystem act P) :
    Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ
      (X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) where
  carrier := {T | IsBoundedFunctional P T}
  zero_mem' := by
    obtain ⟨p, hp⟩ := hP.nonempty
    refine ⟨p, hp, 1, one_pos, fun f => ?_⟩
    rw [LinearMap.zero_apply, (cliffordNormZero_eq_zero_iff 0).mpr rfl, one_mul]
    exact apply_nonneg _ _
  add_mem' := by
    rintro T S ⟨p₁, hp₁, C₁, hC₁, h₁⟩ ⟨p₂, hp₂, C₂, hC₂, h₂⟩
    obtain ⟨p, hp, C, hC, h⟩ := hP.exists_le_two hp₁ hp₂
    refine ⟨p, hp, (C₁ + C₂) * C, by positivity, fun f => ?_⟩
    calc cliffordNormZero n ((T + S) f) ≤ cliffordNormZero n (T f) + cliffordNormZero n (S f) :=
          cliffordNormZero_add_le _ _
      _ ≤ C₁ * (C * p f) + C₂ * (C * p f) := add_le_add
          ((h₁ f).trans (mul_le_mul_of_nonneg_left (h f).1 hC₁.le))
          ((h₂ f).trans (mul_le_mul_of_nonneg_left (h f).2 hC₂.le))
      _ = (C₁ + C₂) * C * p f := by ring
  smul_mem' := by
    rintro μ T ⟨p, hp, C, hC, h⟩
    refine ⟨p, hp, (cliffordNormZero n μ.unop + 1) * C, by
      have := cliffordNormZero_nonneg μ.unop; positivity, fun f => ?_⟩
    have e : (μ • T) f = T f * μ.unop := rfl
    rw [e]
    calc cliffordNormZero n (T f * μ.unop)
        ≤ cliffordNormZero n (T f) * cliffordNormZero n μ.unop := cliffordNormZero_mul_le _ _
      _ ≤ (C * p f) * (cliffordNormZero n μ.unop + 1) :=
          mul_le_mul (h f) (by linarith) (cliffordNormZero_nonneg _)
            (mul_nonneg hC.le (apply_nonneg _ _))
      _ = (cliffordNormZero n μ.unop + 1) * C * p f := by ring

omit [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
theorem mem_cliffordDual {act : EuclideanCliffordAlgebra n → X → X} {P : Set (Seminorm ℝ X)}
    (hP : IsProperSeminormSystem act P)
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    T ∈ cliffordDual hP ↔ IsBoundedFunctional P T := Iff.rfl

omit [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
/-- The dual depends on the system only up to equivalence [BDS82, 2.5–2.6, p. 15]. -/
theorem IsBoundedFunctional.mono {P P' : Set (Seminorm ℝ X)}
    {T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n}
    (hT : IsBoundedFunctional P T) (hP : SeminormSystemWeaker P P') :
    IsBoundedFunctional P' T := by
  obtain ⟨p, hp, C, hC, h⟩ := hT
  obtain ⟨p', hp', C', hC', h'⟩ := hP p hp
  refine ⟨p', hp', C * C', mul_pos hC hC', fun f => ?_⟩
  calc cliffordNormZero n (T f) ≤ C * p f := h f
    _ ≤ C * (C' * p' f) := mul_le_mul_of_nonneg_left (h' f) hC.le
    _ = C * C' * p' f := by ring

end Bounded

/-! ### The seminorms of the dual [BDS82, 2.7] -/

section DualSeminorms

variable {X : Type*} [AddCommGroup X] [Module (EuclideanCliffordAlgebra n) X] [Module ℝ X]
  [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]

/-- A set `B ⊆ X` is **bounded** [BDS82, 2.7, p. 16]: `sup_{f ∈ B} p(f) ≤ C_p` for each `p ∈ P`. -/
def IsBoundedSet (P : Set (Seminorm ℝ X)) (B : Set X) : Prop :=
  ∀ p ∈ P, ∃ C : ℝ, 0 < C ∧ ∀ f ∈ B, p f ≤ C

variable {act : EuclideanCliffordAlgebra n → X → X} {P : Set (Seminorm ℝ X)}

omit [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
/-- `|⟨T, f⟩|₀` is bounded on a bounded set, for `T ∈ X*`. -/
theorem bddAbove_cliffordNormZero (hP : IsProperSeminormSystem act P)
    (T : (cliffordDual hP).restrictScalars ℝ) {B : Set X} (hB : IsBoundedSet P B) :
    BddAbove (Set.range fun f : B => cliffordNormZero n (T.1 f)) := by
  obtain ⟨p, hp, C, hC, h⟩ := (Submodule.restrictScalars_mem _ _ _).mp T.2
  obtain ⟨Cp, hCp, hB⟩ := hB p hp
  refine ⟨C * Cp, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact (h f).trans (mul_le_mul_of_nonneg_left (hB f f.2) hC.le)

/-- **The seminorm `p_B(T) = sup_{f ∈ B} |⟨T, f⟩|₀` on `X*`** [BDS82, 2.7, p. 16], for a bounded
set `B`; `X*` as a real space. -/
def dualSeminorm (hP : IsProperSeminormSystem act P) {B : Set X} (hB : IsBoundedSet P B) :
    Seminorm ℝ ((cliffordDual hP).restrictScalars ℝ) :=
  Seminorm.of (fun T => ⨆ f : B, cliffordNormZero n (T.1 f))
    (fun T S => by
      refine Real.iSup_le (fun f => ?_) (add_nonneg
        (Real.iSup_nonneg fun _ => cliffordNormZero_nonneg _)
        (Real.iSup_nonneg fun _ => cliffordNormZero_nonneg _))
      calc cliffordNormZero n ((T + S).1 f)
          ≤ cliffordNormZero n (T.1 f) + cliffordNormZero n (S.1 f) :=
            cliffordNormZero_add_le _ _
        _ ≤ _ := add_le_add (le_ciSup (bddAbove_cliffordNormZero hP T hB) f)
            (le_ciSup (bddAbove_cliffordNormZero hP S hB) f))
    (fun r T => by
      rw [Real.norm_eq_abs, Real.mul_iSup_of_nonneg (abs_nonneg r)]
      refine iSup_congr fun f => ?_
      rw [← cliffordNormZero_smul]
      rfl)

omit [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
theorem dualSeminorm_apply (hP : IsProperSeminormSystem act P) {B : Set X}
    (hB : IsBoundedSet P B) (T : (cliffordDual hP).restrictScalars ℝ) :
    dualSeminorm hP hB T = ⨆ f : B, cliffordNormZero n (T.1 f) := rfl

omit [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
theorem cliffordNormZero_le_dualSeminorm (hP : IsProperSeminormSystem act P) {B : Set X}
    (hB : IsBoundedSet P B) (T : (cliffordDual hP).restrictScalars ℝ) {f : X} (hf : f ∈ B) :
    cliffordNormZero n (T.1 f) ≤ dualSeminorm hP hB T :=
  le_ciSup (bddAbove_cliffordNormZero hP T hB) ⟨f, hf⟩

/-- The right action on the real space `X*`, `T ↦ Tμ`. -/
def dualRightAct (hP : IsProperSeminormSystem act P) (μ : EuclideanCliffordAlgebra n)
    (T : (cliffordDual hP).restrictScalars ℝ) : (cliffordDual hP).restrictScalars ℝ :=
  ⟨op μ • T.1, (Submodule.restrictScalars_mem _ _ _).mpr
    ((cliffordDual hP).smul_mem _ ((Submodule.restrictScalars_mem _ _ _).mp T.2))⟩

omit [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
theorem dualRightAct_apply (hP : IsProperSeminormSystem act P) (μ : EuclideanCliffordAlgebra n)
    (T : (cliffordDual hP).restrictScalars ℝ) (f : X) :
    (dualRightAct hP μ T).1 f =
      T.1 f * μ := rfl

omit [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
/-- `p_B(Tμ) ≤ |μ|₀ p_B(T)`: [P₁] (ii) for the dual seminorms, with `C₀ = 1`. -/
theorem dualSeminorm_dualRightAct_le (hP : IsProperSeminormSystem act P) {B : Set X}
    (hB : IsBoundedSet P B) (μ : EuclideanCliffordAlgebra n)
    (T : (cliffordDual hP).restrictScalars ℝ) :
    dualSeminorm hP hB (dualRightAct hP μ T) ≤ cliffordNormZero n μ * dualSeminorm hP hB T := by
  refine Real.iSup_le (fun f => ?_) (mul_nonneg (cliffordNormZero_nonneg _) (apply_nonneg _ _))
  rw [dualRightAct_apply, mul_comm (cliffordNormZero n μ)]
  exact (cliffordNormZero_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (cliffordNormZero_le_dualSeminorm hP hB T f.2) (cliffordNormZero_nonneg _))

/-- The conditions of [BDS82, 2.7, p. 16] on a family `F` of subsets of `X`: its members are
bounded, (i) they cover `X`, (ii) for `B₁, B₂ ∈ F` there are `C > 0` and `B ∈ F` with
`B₁ ∪ B₂ ⊆ C B`. -/
structure IsAdmissibleFamily (P : Set (Seminorm ℝ X)) (F : Set (Set X)) : Prop where
  bounded : ∀ B ∈ F, IsBoundedSet P B
  cover : ⋃₀ F = Set.univ
  union : ∀ B₁ ∈ F, ∀ B₂ ∈ F, ∃ C : ℝ, 0 < C ∧ ∃ B ∈ F, B₁ ∪ B₂ ⊆ C • B

/-- The system `P_F = {p_B : B ∈ F}` on `X*` [BDS82, 2.7, p. 16]. -/
def dualSeminormSystem (hP : IsProperSeminormSystem act P) {F : Set (Set X)}
    (hF : IsAdmissibleFamily P F) : Set (Seminorm ℝ ((cliffordDual hP).restrictScalars ℝ)) :=
  {q | ∃ (B : Set X) (hB : B ∈ F), q = dualSeminorm hP (hF.bounded B hB)}

/-- `p_{B₁} ≤ C p_B` when `B₁ ⊆ C B`. -/
theorem dualSeminorm_le_of_subset_smul (hP : IsProperSeminormSystem act P) {B₁ B : Set X}
    (hB₁ : IsBoundedSet P B₁) (hB : IsBoundedSet P B) {C : ℝ} (hC : 0 < C) (h : B₁ ⊆ C • B)
    (T : (cliffordDual hP).restrictScalars ℝ) :
    dualSeminorm hP hB₁ T ≤ C * dualSeminorm hP hB T := by
  refine Real.iSup_le (fun f => ?_) (mul_nonneg hC.le (apply_nonneg _ _))
  obtain ⟨g, hg, hfg⟩ := Set.mem_smul_set.mp (h f.2)
  have e : (T.1 (f : X)) = C • T.1 g := by
    rw [← hfg, ← algebraMap_smul (EuclideanCliffordAlgebra n) C g, map_smul,
      algebraMap_smul]
  rw [e, cliffordNormZero_smul, abs_of_pos hC]
  exact mul_le_mul_of_nonneg_left (cliffordNormZero_le_dualSeminorm hP hB T hg) hC.le

/-- **`P_F` is a proper system of seminorms on the right module `X*`** [BDS82, 2.7, p. 16]:
[P₁] with `C₀ = 1`, [P₂] from (ii), [P₃] from (i). -/
theorem isProperSeminormSystem_dualSeminormSystem (hP : IsProperSeminormSystem act P)
    {F : Set (Set X)} (hF : IsAdmissibleFamily P F) :
    IsProperSeminormSystem (dualRightAct hP) (dualSeminormSystem hP hF) where
  bound := ⟨1, le_rfl, by
    rintro _ ⟨B, hB, rfl⟩ μ T
    rw [one_mul]
    exact dualSeminorm_dualRightAct_le hP _ μ T⟩
  directed := by
    classical
    -- `F` is nonempty, as it covers `X`
    have hne : F.Nonempty := by
      have h0 : (0 : X) ∈ ⋃₀ F := hF.cover ▸ Set.mem_univ _
      obtain ⟨B, hB, -⟩ := Set.mem_sUnion.mp h0
      exact ⟨B, hB⟩
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨B, hB⟩ := hne
      exact ⟨_, ⟨B, hB, rfl⟩, 1, one_pos, by simp⟩
    | insert q s hq ih =>
      intro hs
      rw [Finset.coe_insert, Set.insert_subset_iff] at hs
      obtain ⟨_, ⟨B₀, hB₀, rfl⟩, C₀, hC₀, h₀⟩ := ih hs.2
      obtain ⟨B₁, hB₁, rfl⟩ := hs.1
      obtain ⟨C, hC, B, hB, hsub⟩ := hF.union B₀ hB₀ B₁ hB₁
      refine ⟨_, ⟨B, hB, rfl⟩, (C₀ + 1) * C, by positivity, fun q' hq' T => ?_⟩
      have hB₀le := dualSeminorm_le_of_subset_smul hP (hF.bounded B₀ hB₀) (hF.bounded B hB) hC
        (Set.subset_union_left.trans hsub) T
      have hB₁le := dualSeminorm_le_of_subset_smul hP (hF.bounded B₁ hB₁) (hF.bounded B hB) hC
        (Set.subset_union_right.trans hsub) T
      have hpos : 0 ≤ C * dualSeminorm hP (hF.bounded B hB) T :=
        mul_nonneg hC.le (apply_nonneg _ _)
      rcases Finset.mem_insert.mp hq' with rfl | hq'
      · calc dualSeminorm hP (hF.bounded B₁ hB₁) T ≤ C * dualSeminorm hP (hF.bounded B hB) T :=
              hB₁le
          _ ≤ (C₀ + 1) * C * dualSeminorm hP (hF.bounded B hB) T := by
              rw [mul_assoc]
              exact le_mul_of_one_le_left hpos (by linarith)
      · calc q' T ≤ C₀ * dualSeminorm hP (hF.bounded B₀ hB₀) T := h₀ q' hq' T
          _ ≤ C₀ * (C * dualSeminorm hP (hF.bounded B hB) T) :=
              mul_le_mul_of_nonneg_left hB₀le hC₀.le
          _ ≤ (C₀ + 1) * C * dualSeminorm hP (hF.bounded B hB) T := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right (by linarith) hpos
  separating := by
    intro T hT
    refine Subtype.ext (LinearMap.ext fun f => ?_)
    have hf : f ∈ ⋃₀ F := hF.cover ▸ Set.mem_univ f
    obtain ⟨B, hB, hfB⟩ := Set.mem_sUnion.mp hf
    have h := cliffordNormZero_le_dualSeminorm hP (hF.bounded B hB) T hfB
    rw [hT _ ⟨B, hB, rfl⟩] at h
    exact (cliffordNormZero_eq_zero_iff _).mp (le_antisymm h (cliffordNormZero_nonneg _))

/-- Finite sets are bounded. -/
theorem IsBoundedSet.of_finite {B : Set X} (hB : B.Finite) : IsBoundedSet P B := by
  intro p _
  obtain ⟨M, hM⟩ := (hB.image p).bddAbove
  exact ⟨max M 1, by positivity, fun f hf =>
    (hM (Set.mem_image_of_mem p hf)).trans (le_max_left _ _)⟩

theorem IsBoundedSet.union {B₁ B₂ : Set X} (h₁ : IsBoundedSet P B₁) (h₂ : IsBoundedSet P B₂) :
    IsBoundedSet P (B₁ ∪ B₂) := by
  intro p hp
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ p hp
  obtain ⟨C₂, hC₂, h₂⟩ := h₂ p hp
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun f hf => ?_⟩
  rcases hf with hf | hf
  · exact (h₁ f hf).trans (le_max_left _ _)
  · exact (h₂ f hf).trans (le_max_right _ _)

/-- **The finite sets `F_s` satisfy (i)–(ii)** [BDS82, 2.7, p. 16]. -/
theorem isAdmissibleFamily_finite (P : Set (Seminorm ℝ X)) :
    IsAdmissibleFamily P {B | B.Finite} where
  bounded := fun _ hB => IsBoundedSet.of_finite hB
  cover := Set.eq_univ_of_forall fun f =>
    Set.mem_sUnion.mpr ⟨{f}, Set.finite_singleton f, rfl⟩
  union := fun B₁ h₁ B₂ h₂ => ⟨1, one_pos, B₁ ∪ B₂, Set.Finite.union h₁ h₂, by rw [one_smul]⟩

/-- **The bounded sets `F_b` satisfy (i)–(ii)** [BDS82, 2.7, p. 16]. -/
theorem isAdmissibleFamily_bounded (P : Set (Seminorm ℝ X)) :
    IsAdmissibleFamily P {B | IsBoundedSet P B} where
  bounded := fun _ hB => hB
  cover := Set.eq_univ_of_forall fun f =>
    Set.mem_sUnion.mpr ⟨{f}, IsBoundedSet.of_finite (Set.finite_singleton f), rfl⟩
  union := fun B₁ h₁ B₂ h₂ => ⟨1, one_pos, B₁ ∪ B₂, h₁.union h₂, by rw [one_smul]⟩

/-- The system of the **weak topology** on `X*`, `X*_s` [BDS82, 2.7, p. 16]: `p_B`, `B` finite. -/
def weakDualSeminorms (hP : IsProperSeminormSystem act P) :
    Set (Seminorm ℝ ((cliffordDual hP).restrictScalars ℝ)) :=
  dualSeminormSystem hP (isAdmissibleFamily_finite P)

/-- The system of the **strong topology** on `X*`, `X*_b` [BDS82, 2.7, p. 16]: `p_B`, `B`
bounded. -/
def strongDualSeminorms (hP : IsProperSeminormSystem act P) :
    Set (Seminorm ℝ ((cliffordDual hP).restrictScalars ℝ)) :=
  dualSeminormSystem hP (isAdmissibleFamily_bounded P)

omit [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
/-- The strong topology is stronger than the weak one: `X*_s < X*_b`. -/
theorem seminormSystemWeaker_weak_strong (hP : IsProperSeminormSystem act P) :
    SeminormSystemWeaker (weakDualSeminorms hP) (strongDualSeminorms hP) := by
  rintro _ ⟨B, hB, rfl⟩
  exact ⟨_, ⟨B, IsBoundedSet.of_finite hB, rfl⟩, 1, one_pos, fun T => by rw [one_mul]⟩

end DualSeminorms

/-! ### The seminorms `p_{q,B}` of the bounded operators [BDS82, 2.7] -/

section OperatorSeminorms

variable {X : Type*} [AddCommGroup X] [Module (EuclideanCliffordAlgebra n) X] [Module ℝ X]
  [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]
variable {Y : Type*} [AddCommGroup Y] [Module (EuclideanCliffordAlgebra n) Y] [Module ℝ Y]
  [IsScalarTower ℝ (EuclideanCliffordAlgebra n) Y]
variable {act : EuclideanCliffordAlgebra n → X → X} {P : Set (Seminorm ℝ X)}
  {Q : Set (Seminorm ℝ Y)}

omit [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
/-- `q(T f)` is bounded on a bounded set, for `T ∈ 𝓛(X, Y)` and `q ∈ Q`. -/
theorem bddAbove_operator (hP : IsProperSeminormSystem act P) (T : boundedOperators hP Q)
    {q : Seminorm ℝ Y} (hq : q ∈ Q) {B : Set X} (hB : IsBoundedSet P B) :
    BddAbove (Set.range fun f : B => q (T.1 f)) := by
  obtain ⟨p, hp, C, hC, h⟩ := T.2 q hq
  obtain ⟨Cp, hCp, hB⟩ := hB p hp
  refine ⟨C * Cp, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact (h f).trans (mul_le_mul_of_nonneg_left (hB f f.2) hC.le)

omit [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
/-- **The seminorm `p_{q,B}(T) = sup_{f ∈ B} q(T f)` on `𝓛(X, Y)`** [BDS82, 2.7, p. 16], for
`q ∈ Q` and a bounded set `B`. -/
def operatorSeminorm (hP : IsProperSeminormSystem act P) {q : Seminorm ℝ Y} (hq : q ∈ Q)
    {B : Set X} (hB : IsBoundedSet P B) : Seminorm ℝ (boundedOperators hP Q) :=
  Seminorm.of (fun T => ⨆ f : B, q (T.1 f))
    (fun T S => by
      refine Real.iSup_le (fun f => ?_) (add_nonneg
        (Real.iSup_nonneg fun _ => apply_nonneg _ _) (Real.iSup_nonneg fun _ => apply_nonneg _ _))
      calc q ((T + S).1 f) ≤ q (T.1 f) + q (S.1 f) := map_add_le_add q _ _
        _ ≤ _ := add_le_add (le_ciSup (bddAbove_operator hP T hq hB) f)
            (le_ciSup (bddAbove_operator hP S hq hB) f))
    (fun r T => by
      rw [Real.mul_iSup_of_nonneg (norm_nonneg r)]
      refine iSup_congr fun f => ?_
      rw [← map_smul_eq_mul]
      rfl)

omit [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X] in
theorem le_operatorSeminorm (hP : IsProperSeminormSystem act P) {q : Seminorm ℝ Y} (hq : q ∈ Q)
    {B : Set X} (hB : IsBoundedSet P B) (T : boundedOperators hP Q) {f : X} (hf : f ∈ B) :
    q (T.1 f) ≤ operatorSeminorm hP hq hB T :=
  le_ciSup (bddAbove_operator hP T hq hB) ⟨f, hf⟩

/-- The system `P_{Q,F} = {p_{q,B} : q ∈ Q, B ∈ F}` on `𝓛(X, Y)` [BDS82, 2.7, p. 16]. -/
def operatorSeminormSystem (hP : IsProperSeminormSystem act P) (Q : Set (Seminorm ℝ Y))
    {F : Set (Set X)} (hF : IsAdmissibleFamily P F) :
    Set (Seminorm ℝ (boundedOperators hP Q)) :=
  {r | ∃ (q : Seminorm ℝ Y) (hq : q ∈ Q) (B : Set X) (hB : B ∈ F),
    r = operatorSeminorm hP hq (hF.bounded B hB)}

/-- `p_{q₁,B₁} ≤ C C' p_{q,B}` when `q₁ ≤ C q` and `B₁ ⊆ C' B`. -/
theorem operatorSeminorm_le (hP : IsProperSeminormSystem act P) {q₁ q : Seminorm ℝ Y}
    (hq₁ : q₁ ∈ Q) (hq : q ∈ Q) {C : ℝ} (hC : 0 ≤ C) (hqq : ∀ y, q₁ y ≤ C * q y)
    {B₁ B : Set X} (hB₁ : IsBoundedSet P B₁) (hB : IsBoundedSet P B) {C' : ℝ} (hC' : 0 < C')
    (h : B₁ ⊆ C' • B) (T : boundedOperators hP Q) :
    operatorSeminorm hP hq₁ hB₁ T ≤ C * C' * operatorSeminorm hP hq hB T := by
  refine Real.iSup_le (fun f => ?_) (mul_nonneg (mul_nonneg hC hC'.le) (apply_nonneg _ _))
  obtain ⟨g, hg, hfg⟩ := Set.mem_smul_set.mp (h f.2)
  have e : T.1 (f : X) = C' • T.1 g := by
    rw [← hfg, ← algebraMap_smul (EuclideanCliffordAlgebra n) C' g, map_smul, algebraMap_smul]
  calc q₁ (T.1 f) ≤ C * q (T.1 f) := hqq _
    _ = C * C' * q (T.1 g) := by
        rw [e, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hC']; ring
    _ ≤ C * C' * operatorSeminorm hP hq hB T :=
        mul_le_mul_of_nonneg_left (le_operatorSeminorm hP hq hB T hg)
          (mul_nonneg hC hC'.le)

/-- **`P_{Q,F}` determines a proper system on `𝓛(X, Y)`** [BDS82, 2.7, p. 16]: [P₂], from [P₂]
for `Q` and (ii) for `F`, and [P₃], from [P₃] for `Q` and (i). The source gives no `A`-action on
`𝓛(X, Y)` for [P₁] (ii) to refer to; for `Y = A` it is `isProperSeminormSystem_dualSeminormSystem`.
-/
theorem operatorSeminormSystem_directed_separating (hP : IsProperSeminormSystem act P)
    {actY : EuclideanCliffordAlgebra n → Y → Y} (hQ : IsProperSeminormSystem actY Q)
    {F : Set (Set X)} (hF : IsAdmissibleFamily P F) :
    (∀ s : Finset (Seminorm ℝ (boundedOperators hP Q)), ↑s ⊆ operatorSeminormSystem hP Q hF →
      ∃ r ∈ operatorSeminormSystem hP Q hF, ∃ C : ℝ, 0 < C ∧ ∀ r' ∈ s, ∀ T, r' T ≤ C * r T) ∧
    (∀ T, (∀ r ∈ operatorSeminormSystem hP Q hF, r T = 0) → T = 0) := by
  have hne : F.Nonempty := by
    have h0 : (0 : X) ∈ ⋃₀ F := hF.cover ▸ Set.mem_univ _
    obtain ⟨B, hB, -⟩ := Set.mem_sUnion.mp h0
    exact ⟨B, hB⟩
  refine ⟨fun s => ?_, fun T hT => ?_⟩
  · classical
    induction s using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨B, hB⟩ := hne
      obtain ⟨q, hq⟩ := hQ.nonempty
      exact ⟨_, ⟨q, hq, B, hB, rfl⟩, 1, one_pos, by simp⟩
    | insert r s hr ih =>
      intro hs
      rw [Finset.coe_insert, Set.insert_subset_iff] at hs
      obtain ⟨_, ⟨q₀, hq₀, B₀, hB₀, rfl⟩, C₀, hC₀, h₀⟩ := ih hs.2
      obtain ⟨q₁, hq₁, B₁, hB₁, rfl⟩ := hs.1
      obtain ⟨q, hq, D, hD, hqD⟩ := hQ.exists_le_two hq₀ hq₁
      obtain ⟨C, hC, B, hB, hsub⟩ := hF.union B₀ hB₀ B₁ hB₁
      refine ⟨_, ⟨q, hq, B, hB, rfl⟩, (C₀ + 1) * (D * C), by positivity, fun r' hr' T => ?_⟩
      have hle₀ := operatorSeminorm_le hP hq₀ hq hD.le (fun y => (hqD y).1)
        (hF.bounded B₀ hB₀) (hF.bounded B hB) hC (Set.subset_union_left.trans hsub) T
      have hle₁ := operatorSeminorm_le hP hq₁ hq hD.le (fun y => (hqD y).2)
        (hF.bounded B₁ hB₁) (hF.bounded B hB) hC (Set.subset_union_right.trans hsub) T
      have hpos : 0 ≤ D * C * operatorSeminorm hP hq (hF.bounded B hB) T :=
        mul_nonneg (mul_nonneg hD.le hC.le) (apply_nonneg _ _)
      rcases Finset.mem_insert.mp hr' with rfl | hr'
      · calc _ ≤ D * C * operatorSeminorm hP hq (hF.bounded B hB) T := hle₁
          _ ≤ (C₀ + 1) * (D * C * operatorSeminorm hP hq (hF.bounded B hB) T) :=
              le_mul_of_one_le_left hpos (by linarith)
          _ = _ := by ring
      · calc r' T ≤ C₀ * operatorSeminorm hP hq₀ (hF.bounded B₀ hB₀) T := h₀ r' hr' T
          _ ≤ C₀ * (D * C * operatorSeminorm hP hq (hF.bounded B hB) T) :=
              mul_le_mul_of_nonneg_left hle₀ hC₀.le
          _ ≤ (C₀ + 1) * (D * C * operatorSeminorm hP hq (hF.bounded B hB) T) :=
              mul_le_mul_of_nonneg_right (by linarith) hpos
          _ = _ := by ring
  · refine Subtype.ext (LinearMap.ext fun f => hQ.separating _ fun q hq => ?_)
    have hf : f ∈ ⋃₀ F := hF.cover ▸ Set.mem_univ f
    obtain ⟨B, hB, hfB⟩ := Set.mem_sUnion.mp hf
    have h := le_operatorSeminorm hP hq (hF.bounded B hB) T hfB
    rw [hT _ ⟨q, hq, B, hB, rfl⟩] at h
    exact le_antisymm h (apply_nonneg _ _)

end OperatorSeminorms

end CliffordAnalysis
