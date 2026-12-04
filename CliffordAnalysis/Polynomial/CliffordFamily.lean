/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.CliffordFunctionals

/-!
# The product modules `∏_{A ∈ PN} Y` and their duals

[DB79, §2, pp. 16–17], for `A = Cl_{0,n}`: a real space `Y` (of real functions, in the source
`C₀(K;ℝ)`, `𝓓(K;ℝ)` or `𝓓(Ω;ℝ)`) gives the space `X = ∏_{A ∈ PN} Y` of families `ψ = (ψ_A)_A`,
read as the `A`-valued `∑_A e_A ψ_A` (`CliffordFamily`), with the product topology.

* `CliffordFamily.act` — a real-linear map `f` of `A` acting on families,
  `(f · ψ)_C = ∑_A f(e_A)_C ψ_A`, with `act id = id` and `act (f ∘ g) = act f ∘ act g`; left
  multiplication makes `X` a unitary left `A`-module and right multiplication a right one
  (mathlib's `Module Aᵐᵒᵖ`), commuting (a bi-`A`-module);
* `CliffordFamily.scalar` — `y ↦ y e_∅`, and `ψ = ∑_A e_A (ψ_A e_∅)`
  (`CliffordFamily.eq_sum_smul_scalar`);
* `CliffordFamily.leftLift`, `CliffordFamily.rightLift` — from a real-linear `τ : Y → A`, the
  left `A`-linear `ψ ↦ ∑_A e_A τ(ψ_A)` and the right `A`-linear `ψ ↦ ∑_A τ(ψ_A) e_A`;
* **[DB79, Proposition 2.1]**: a bounded left `A`-linear functional on `X` is
  `T(ψ) = ∑_{A,B} e_A e_B T_B(ψ_A)` for exactly one family `(T_B)_B` of bounded real functionals on
  `Y`, and conversely every such family defines one (`existsUnique_eq_sum_of_leftLinear`,
  `exists_leftLinear_eq_sum`); on the right, `T(ψ) = ∑_{A,B} T_B(ψ_A) e_B e_A`
  (`existsUnique_eq_sum_of_rightLinear`, `exists_rightLinear_eq_sum`). "Bounded" is read as the
  continuity of every coordinate of `T`, for the product topology.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset MulOpposite

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔢" => euclideanCliffordBasis

/-- **`∏_{A ∈ PN} Y`** [DB79, §2, p. 16]: the families `ψ = (ψ_A)_A`, read as `∑_A e_A ψ_A`. -/
def CliffordFamily (n : ℕ) (Y : Type*) : Type _ := Finset (Fin n) → Y

namespace CliffordFamily

variable {Y : Type*}

/-- The family with components `ψ`. -/
def mk (ψ : Finset (Fin n) → Y) : CliffordFamily n Y := ψ

/-- The component `ψ_A`. -/
def comp (ψ : CliffordFamily n Y) (A : Finset (Fin n)) : Y := ψ A

@[simp] theorem comp_mk (ψ : Finset (Fin n) → Y) (A : Finset (Fin n)) : comp (mk ψ) A = ψ A :=
  rfl

@[ext] theorem ext {ψ χ : CliffordFamily n Y} (h : ∀ A, comp ψ A = comp χ A) : ψ = χ :=
  funext h

instance [TopologicalSpace Y] : TopologicalSpace (CliffordFamily n Y) := Pi.topologicalSpace

theorem continuous_comp [TopologicalSpace Y] (A : Finset (Fin n)) :
    Continuous fun ψ : CliffordFamily n Y => comp ψ A :=
  continuous_apply A

section Group

variable [AddCommGroup Y]

instance : AddCommGroup (CliffordFamily n Y) := Pi.addCommGroup

instance [TopologicalSpace Y] [IsTopologicalAddGroup Y] :
    IsTopologicalAddGroup (CliffordFamily n Y) :=
  inferInstanceAs (IsTopologicalAddGroup (Finset (Fin n) → Y))

@[simp] theorem comp_add (ψ χ : CliffordFamily n Y) (A : Finset (Fin n)) :
    comp (ψ + χ) A = comp ψ A + comp χ A := rfl

@[simp] theorem comp_zero (A : Finset (Fin n)) : comp (0 : CliffordFamily n Y) A = 0 := rfl

@[simp] theorem comp_sub (ψ χ : CliffordFamily n Y) (A : Finset (Fin n)) :
    comp (ψ - χ) A = comp ψ A - comp χ A := rfl

@[simp] theorem comp_neg (ψ : CliffordFamily n Y) (A : Finset (Fin n)) :
    comp (-ψ) A = -comp ψ A := rfl

@[simp] theorem comp_sum {ι : Type*} (s : Finset ι) (ψ : ι → CliffordFamily n Y)
    (A : Finset (Fin n)) : comp (∑ i ∈ s, ψ i) A = ∑ i ∈ s, comp (ψ i) A :=
  Finset.sum_apply (M := fun _ : Finset (Fin n) => Y) A s ψ

end Group

variable [AddCommGroup Y] [Module ℝ Y]

instance : Module ℝ (CliffordFamily n Y) := Pi.module _ _ _

instance [TopologicalSpace Y] [ContinuousSMul ℝ Y] : ContinuousSMul ℝ (CliffordFamily n Y) :=
  inferInstanceAs (ContinuousSMul ℝ (Finset (Fin n) → Y))

@[simp] theorem comp_smul (c : ℝ) (ψ : CliffordFamily n Y) (A : Finset (Fin n)) :
    comp (c • ψ) A = c • comp ψ A := rfl

/-- **A real-linear map of `A` acting on families**: `(f · ψ)_C = ∑_A f(e_A)_C ψ_A`. -/
def act (f : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    (ψ : CliffordFamily n Y) : CliffordFamily n Y :=
  fun C => ∑ A, (𝔢 n).repr (f (𝔢 n A)) C • comp ψ A

theorem comp_act (f : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    (ψ : CliffordFamily n Y) (C : Finset (Fin n)) :
    comp (act f ψ) C = ∑ A, (𝔢 n).repr (f (𝔢 n A)) C • comp ψ A := rfl

theorem act_id (ψ : CliffordFamily n Y) : act LinearMap.id ψ = ψ := by
  ext C
  rw [comp_act, Finset.sum_eq_single C]
  · simp
  · intro A _ hA
    simp [hA]
  · simp

theorem act_comp (f g : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    (ψ : CliffordFamily n Y) : act f (act g ψ) = act (f ∘ₗ g) ψ := by
  ext C
  simp only [comp_act, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have h : f (g (𝔢 n A)) = ∑ i, (𝔢 n).repr (g (𝔢 n A)) i • f (𝔢 n i) := by
    conv_lhs => rw [← (𝔢 n).sum_repr (g (𝔢 n A)), map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul f _ _
  rw [LinearMap.comp_apply, h, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem act_add_left (f g : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    (ψ : CliffordFamily n Y) : act (f + g) ψ = act f ψ + act g ψ := by
  ext C
  simp [comp_act, add_smul, Finset.sum_add_distrib]

theorem act_zero_left (ψ : CliffordFamily n Y) : act 0 ψ = 0 := by
  ext C; simp [comp_act]

theorem act_add_right (f : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    (ψ χ : CliffordFamily n Y) : act f (ψ + χ) = act f ψ + act f χ := by
  ext C; simp [comp_act, smul_add, Finset.sum_add_distrib]

theorem act_zero_right (f : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n) :
    act f (0 : CliffordFamily n Y) = 0 := by
  ext C; simp [comp_act]

theorem act_smul_right (f : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n) (c : ℝ)
    (ψ : CliffordFamily n Y) : act f (c • ψ) = c • act f ψ := by
  ext C; simp [comp_act, Finset.smul_sum, smul_comm c]

theorem act_smul_left (f : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n) (c : ℝ)
    (ψ : CliffordFamily n Y) : act (c • f) ψ = c • act f ψ := by
  ext C; simp [comp_act, Finset.smul_sum, smul_smul]

/-- **The left `A`-module** `(λ ψ)_C = ∑_A (λ e_A)_C ψ_A`, that is `λ ∑_A e_A ψ_A`. -/
instance : SMul (EuclideanCliffordAlgebra n) (CliffordFamily n Y) :=
  ⟨fun a ψ => act (LinearMap.mulLeft ℝ a) ψ⟩

theorem smul_def (a : EuclideanCliffordAlgebra n) (ψ : CliffordFamily n Y) :
    a • ψ = act (LinearMap.mulLeft ℝ a) ψ := rfl

theorem comp_clifford_smul (a : EuclideanCliffordAlgebra n) (ψ : CliffordFamily n Y)
    (C : Finset (Fin n)) : comp (a • ψ) C = ∑ A, (𝔢 n).repr (a * 𝔢 n A) C • comp ψ A := rfl

instance : Module (EuclideanCliffordAlgebra n) (CliffordFamily n Y) where
  one_smul ψ := by
    rw [smul_def, show LinearMap.mulLeft ℝ (1 : EuclideanCliffordAlgebra n) = LinearMap.id by
      ext; simp, act_id]
  mul_smul a b ψ := by
    rw [smul_def, smul_def, smul_def, act_comp]
    congr 1
    ext x; simp []
  smul_zero a := act_zero_right _
  smul_add a ψ χ := act_add_right _ ψ χ
  add_smul a b ψ := by
    rw [smul_def, smul_def, smul_def, ← act_add_left]
    congr 1
    ext x; simp [add_mul]
  zero_smul ψ := by
    rw [smul_def, show LinearMap.mulLeft ℝ (0 : EuclideanCliffordAlgebra n) = 0 by ext; simp,
      act_zero_left]

instance : IsScalarTower ℝ (EuclideanCliffordAlgebra n) (CliffordFamily n Y) where
  smul_assoc c a ψ := by
    rw [smul_def, smul_def, ← act_smul_left]
    congr 1
    ext x; simp

/-- **The right `A`-module** `(ψ λ)_C = ∑_A (e_A λ)_C ψ_A`, that is `(∑_A e_A ψ_A) λ`. -/
instance : SMul (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordFamily n Y) :=
  ⟨fun a ψ => act (LinearMap.mulRight ℝ a.unop) ψ⟩

theorem op_smul_def (a : EuclideanCliffordAlgebra n) (ψ : CliffordFamily n Y) :
    op a • ψ = act (LinearMap.mulRight ℝ a) ψ := rfl

theorem comp_op_smul (a : EuclideanCliffordAlgebra n) (ψ : CliffordFamily n Y)
    (C : Finset (Fin n)) : comp (op a • ψ) C = ∑ A, (𝔢 n).repr (𝔢 n A * a) C • comp ψ A := rfl

instance : Module (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordFamily n Y) where
  one_smul ψ := by
    show act (LinearMap.mulRight ℝ (1 : EuclideanCliffordAlgebra n)) ψ = ψ
    rw [show LinearMap.mulRight ℝ (1 : EuclideanCliffordAlgebra n) = LinearMap.id by
      ext; simp, act_id]
  mul_smul a b ψ := by
    show act (LinearMap.mulRight ℝ (b.unop * a.unop)) ψ =
      act (LinearMap.mulRight ℝ a.unop) (act (LinearMap.mulRight ℝ b.unop) ψ)
    rw [act_comp]
    congr 1
    ext x; simp [mul_assoc]
  smul_zero a := act_zero_right _
  smul_add a ψ χ := act_add_right _ ψ χ
  add_smul a b ψ := by
    show act (LinearMap.mulRight ℝ (a.unop + b.unop)) ψ =
      act (LinearMap.mulRight ℝ a.unop) ψ + act (LinearMap.mulRight ℝ b.unop) ψ
    rw [← act_add_left]
    congr 1
    ext x; simp [mul_add]
  zero_smul ψ := by
    show act (LinearMap.mulRight ℝ (0 : EuclideanCliffordAlgebra n)) ψ = 0
    rw [show LinearMap.mulRight ℝ (0 : EuclideanCliffordAlgebra n) = 0 by ext; simp,
      act_zero_left]

/-- `(ψ c e_∅) = c ψ` for `c` real. -/
theorem op_algebraMap_smul (c : ℝ) (ψ : CliffordFamily n Y) :
    op (algebraMap ℝ (EuclideanCliffordAlgebra n) c) • ψ = c • ψ := by
  rw [op_smul_def, show LinearMap.mulRight ℝ (algebraMap ℝ (EuclideanCliffordAlgebra n) c) =
    c • LinearMap.id by ext x; simp [Algebra.commutes, Algebra.smul_def], act_smul_left, act_id]

instance : SMulCommClass (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n)ᵐᵒᵖ
    (CliffordFamily n Y) where
  smul_comm a b ψ := by
    change act (LinearMap.mulLeft ℝ a) (act (LinearMap.mulRight ℝ b.unop) ψ) =
      act (LinearMap.mulRight ℝ b.unop) (act (LinearMap.mulLeft ℝ a) ψ)
    rw [act_comp, act_comp]
    congr 1
    ext x; simp [mul_assoc]

/-- `y ↦ y e_∅`: a real element as a family. -/
def scalar (y : Y) : CliffordFamily n Y := Pi.single ∅ y

omit [Module ℝ Y] in
theorem comp_scalar (y : Y) (A : Finset (Fin n)) :
    comp (scalar y : CliffordFamily n Y) A = if A = ∅ then y else 0 := by
  simp [comp, scalar, Pi.single_apply]

/-- `y ↦ y e_∅` is real-linear. -/
def scalarLinear : Y →ₗ[ℝ] CliffordFamily n Y where
  toFun := scalar
  map_add' y z := by ext A; simp [comp_scalar]; split_ifs <;> simp
  map_smul' c y := by ext A; simp [comp_scalar]

omit [Module ℝ Y] in
theorem continuous_scalar [TopologicalSpace Y] : Continuous (scalar : Y → CliffordFamily n Y) :=
  show Continuous fun y : Y => (Pi.single ∅ y : Finset (Fin n) → Y) from
    continuous_pi fun j => by
      by_cases hj : j = ∅
      · subst hj; simpa using continuous_id'
      · simpa [Pi.single_apply, hj] using continuous_const

/-- `(e_A (y e_∅))_C = δ_{AC} y`. -/
theorem comp_basis_smul_scalar (A C : Finset (Fin n)) (y : Y) :
    comp ((𝔢 n A) • (scalar y : CliffordFamily n Y)) C = if A = C then y else 0 := by
  rw [comp_clifford_smul, Finset.sum_eq_single ∅]
  · simp [comp_scalar, euclideanCliffordBasis_empty, Finsupp.single_apply]
  · intro B _ hB
    simp [comp_scalar, hB]
  · simp

/-- **`ψ = ∑_A e_A (ψ_A e_∅)`**. -/
theorem eq_sum_smul_scalar (ψ : CliffordFamily n Y) :
    ψ = ∑ A, (𝔢 n A) • (scalar (comp ψ A) : CliffordFamily n Y) := by
  ext C
  rw [comp_sum, Finset.sum_eq_single C]
  · simp [comp_basis_smul_scalar]
  · intro A _ hA
    simp [comp_basis_smul_scalar, hA]
  · simp

/-- **The left lift** `ψ ↦ ∑_A e_A τ(ψ_A)` of a real-linear `τ : Y → A`, left `A`-linear. -/
def leftLift (τ : Y →ₗ[ℝ] EuclideanCliffordAlgebra n) :
    CliffordFamily n Y →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n where
  toFun ψ := ∑ A, 𝔢 n A * τ (comp ψ A)
  map_add' ψ χ := by simp [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' a ψ := by
    simp only [comp_clifford_smul, map_sum, map_smul, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp_rw [mul_smul_comm, ← smul_mul_assoc, ← Finset.sum_mul, (𝔢 n).sum_repr, mul_assoc]

theorem leftLift_apply (τ : Y →ₗ[ℝ] EuclideanCliffordAlgebra n) (ψ : CliffordFamily n Y) :
    leftLift τ ψ = ∑ A, 𝔢 n A * τ (comp ψ A) := rfl

/-- **The right lift** `ψ ↦ ∑_A τ(ψ_A) e_A`, right `A`-linear. -/
def rightLift (τ : Y →ₗ[ℝ] EuclideanCliffordAlgebra n) :
    CliffordFamily n Y →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ] EuclideanCliffordAlgebra n where
  toFun ψ := ∑ A, τ (comp ψ A) * 𝔢 n A
  map_add' ψ χ := by simp [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a ψ := by
    obtain ⟨a, rfl⟩ := MulOpposite.op_surjective a
    rw [RingHom.id_apply, op_smul_eq_mul, Finset.sum_mul]
    have h : ∀ C, τ (comp (op a • ψ) C) =
        ∑ A, (𝔢 n).repr (𝔢 n A * a) C • τ (comp ψ A) := fun C => by
      rw [comp_op_smul, map_sum]
      exact Finset.sum_congr rfl fun A _ => map_smul τ _ _
    simp_rw [h, Finset.sum_mul, smul_mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp_rw [← mul_smul_comm]
    rw [← Finset.mul_sum, (𝔢 n).sum_repr, mul_assoc]

theorem rightLift_apply (τ : Y →ₗ[ℝ] EuclideanCliffordAlgebra n) (ψ : CliffordFamily n Y) :
    rightLift τ ψ = ∑ A, τ (comp ψ A) * 𝔢 n A := rfl

end CliffordFamily

open CliffordFamily

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- The real-linear `y ↦ ∑_B T_B(y) e_B`. -/
def sumBasisLinear (Tb : Finset (Fin n) → Y →L[ℝ] ℝ) : Y →ₗ[ℝ] EuclideanCliffordAlgebra n where
  toFun y := ∑ B, Tb B y • 𝔢 n B
  map_add' y z := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.smul_sum, smul_smul]

/-- **[DB79, Proposition 2.1], p. 17**, converse: a family `(T_B)_B` of bounded real functionals on
`Y` defines the bounded left `A`-linear `T(ψ) = ∑_{A,B} e_A e_B T_B(ψ_A)`. -/
theorem exists_leftLinear_eq_sum (Tb : Finset (Fin n) → Y →L[ℝ] ℝ) :
    ∃ T : CliffordFamily n Y →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n,
      (∀ C, Continuous fun ψ => (𝔢 n).repr (T ψ) C) ∧
      ∀ ψ, T ψ = ∑ A, ∑ B, Tb B (comp ψ A) • (𝔢 n A * 𝔢 n B) := by
  refine ⟨leftLift (sumBasisLinear Tb), fun C => ?_, fun ψ => ?_⟩
  · have h : (fun ψ => (𝔢 n).repr (leftLift (sumBasisLinear Tb) ψ) C) = fun ψ =>
        ∑ A, ∑ B, Tb B (comp ψ A) * (𝔢 n).repr (𝔢 n A * 𝔢 n B) C := by
      funext ψ
      simp [leftLift_apply, sumBasisLinear, Finset.mul_sum, map_sum,
        Finsupp.finsetSum_apply]
    rw [h]
    exact continuous_finsetSum _ fun A _ => continuous_finsetSum _ fun B _ =>
      ((Tb B).continuous.comp (continuous_comp A)).mul continuous_const
  · simp [leftLift_apply, sumBasisLinear, Finset.mul_sum]

/-- **[DB79, Proposition 2.1], p. 17**: a bounded left `A`-linear functional `T` on
`X = ∏_{A ∈ PN} Y` is `T(ψ) = ∑_{A,B} e_A e_B T_B(ψ_A)` for exactly one family `(T_B)_B` of bounded
real functionals on `Y`. -/
theorem existsUnique_eq_sum_of_leftLinear
    (T : CliffordFamily n Y →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n)
    (hT : ∀ C, Continuous fun ψ => (𝔢 n).repr (T ψ) C) :
    ∃! Tb : Finset (Fin n) → Y →L[ℝ] ℝ,
      ∀ ψ, T ψ = ∑ A, ∑ B, Tb B (comp ψ A) • (𝔢 n A * 𝔢 n B) := by
  let Tb : Finset (Fin n) → Y →L[ℝ] ℝ := fun B =>
    { toFun := fun y => (𝔢 n).repr (T (scalar y)) B
      map_add' := fun y z => by
        rw [show (scalar (y + z) : CliffordFamily n Y) = scalar y + scalar z from
          (scalarLinear (n := n)).map_add y z, map_add, map_add, Finsupp.add_apply]
      map_smul' := fun c y => by
        rw [show (scalar (c • y) : CliffordFamily n Y) = c • scalar y from
          (scalarLinear (n := n)).map_smul c y, LinearMap.map_smul_of_tower, map_smul,
          Finsupp.smul_apply, RingHom.id_apply]
      cont := (hT B).comp continuous_scalar }
  have hscalar : ∀ y, T (scalar y) = ∑ B, Tb B y • 𝔢 n B := fun y =>
    ((𝔢 n).sum_repr (T (scalar y))).symm
  refine ⟨Tb, fun ψ => ?_, fun Tb' hTb' => ?_⟩
  · conv_lhs => rw [eq_sum_smul_scalar ψ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [map_smul, hscalar, smul_eq_mul, Finset.mul_sum]
    simp []
  · funext B
    ext y
    have h1 := hTb' (scalar y)
    simp only [comp_scalar] at h1
    rw [Finset.sum_eq_single ∅ (fun A _ hA => by simp [hA]) (by simp)] at h1
    simp only [↓reduceIte, euclideanCliffordBasis_empty, one_mul] at h1
    have h2 := congrArg (fun a => (𝔢 n).repr a B) (h1.symm.trans (hscalar y))
    simpa [Finsupp.single_apply] using h2

/-- **[DB79, Proposition 2.1], p. 17**, on the right, converse: `T(ψ) = ∑_{A,B} T_B(ψ_A) e_B e_A`
is a bounded right `A`-linear functional. -/
theorem exists_rightLinear_eq_sum (Tb : Finset (Fin n) → Y →L[ℝ] ℝ) :
    ∃ T : CliffordFamily n Y →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ] EuclideanCliffordAlgebra n,
      (∀ C, Continuous fun ψ => (𝔢 n).repr (T ψ) C) ∧
      ∀ ψ, T ψ = ∑ A, ∑ B, Tb B (comp ψ A) • (𝔢 n B * 𝔢 n A) := by
  refine ⟨rightLift (sumBasisLinear Tb), fun C => ?_, fun ψ => ?_⟩
  · have h : (fun ψ => (𝔢 n).repr (rightLift (sumBasisLinear Tb) ψ) C) = fun ψ =>
        ∑ A, ∑ B, Tb B (comp ψ A) * (𝔢 n).repr (𝔢 n B * 𝔢 n A) C := by
      funext ψ
      simp [rightLift_apply, sumBasisLinear, Finset.sum_mul, map_sum,
        Finsupp.finsetSum_apply]
    rw [h]
    exact continuous_finsetSum _ fun A _ => continuous_finsetSum _ fun B _ =>
      ((Tb B).continuous.comp (continuous_comp A)).mul continuous_const
  · simp [rightLift_apply, sumBasisLinear, Finset.sum_mul]

/-- **[DB79, Proposition 2.1], p. 17**, on the right: a bounded right `A`-linear functional is
`T(ψ) = ∑_{A,B} T_B(ψ_A) e_B e_A` for exactly one family `(T_B)_B`. -/
theorem existsUnique_eq_sum_of_rightLinear
    (T : CliffordFamily n Y →ₗ[(EuclideanCliffordAlgebra n)ᵐᵒᵖ] EuclideanCliffordAlgebra n)
    (hT : ∀ C, Continuous fun ψ => (𝔢 n).repr (T ψ) C) :
    ∃! Tb : Finset (Fin n) → Y →L[ℝ] ℝ,
      ∀ ψ, T ψ = ∑ A, ∑ B, Tb B (comp ψ A) • (𝔢 n B * 𝔢 n A) := by
  let Tb : Finset (Fin n) → Y →L[ℝ] ℝ := fun B =>
    { toFun := fun y => (𝔢 n).repr (T (scalar y)) B
      map_add' := fun y z => by
        rw [show (scalar (y + z) : CliffordFamily n Y) = scalar y + scalar z from
          (scalarLinear (n := n)).map_add y z, map_add, map_add, Finsupp.add_apply]
      map_smul' := fun c y => by
        rw [show (scalar (c • y) : CliffordFamily n Y) = c • scalar y from
          (scalarLinear (n := n)).map_smul c y, ← op_algebraMap_smul, map_smul,
          op_smul_eq_mul, ← Algebra.commutes, ← Algebra.smul_def, map_smul,
          Finsupp.smul_apply, RingHom.id_apply]
      cont := (hT B).comp continuous_scalar }
  have hscalar : ∀ y, T (scalar y) = ∑ B, Tb B y • 𝔢 n B := fun y =>
    ((𝔢 n).sum_repr (T (scalar y))).symm
  -- `ψ = ∑_A (ψ_A e_∅) e_A`
  have hdecomp : ∀ ψ : CliffordFamily n Y,
      ψ = ∑ A, op (𝔢 n A) • (scalar (comp ψ A) : CliffordFamily n Y) := by
    intro ψ
    ext C
    rw [comp_sum, Finset.sum_eq_single C]
    · rw [comp_op_smul, Finset.sum_eq_single ∅]
      · simp [comp_scalar]
      · intro B _ hB; simp [comp_scalar, hB]
      · simp
    · intro A _ hA
      rw [comp_op_smul, Finset.sum_eq_single ∅]
      · simp [comp_scalar, hA]
      · intro B _ hB; simp [comp_scalar, hB]
      · simp
    · simp
  refine ⟨Tb, fun ψ => ?_, fun Tb' hTb' => ?_⟩
  · conv_lhs => rw [hdecomp ψ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [map_smul, hscalar, op_smul_eq_mul, Finset.sum_mul]
    simp []
  · funext B
    ext y
    have h1 := hTb' (scalar y)
    simp only [comp_scalar] at h1
    rw [Finset.sum_eq_single ∅ (fun A _ hA => by simp [hA]) (by simp)] at h1
    simp only [↓reduceIte, euclideanCliffordBasis_empty, mul_one] at h1
    have h2 := congrArg (fun a => (𝔢 n).repr a B) (h1.symm.trans (hscalar y))
    simpa [Finsupp.single_apply] using h2

end CliffordAnalysis
