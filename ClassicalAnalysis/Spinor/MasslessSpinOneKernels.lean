/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Spinor.MasslessSpinOne

/-!
# Kernels, layers and adjoint splittings for massless fields of spin 1

[BDeSKS18, §§4–5].  The spaces and kernels of the Fischer decomposition of
`ClassicalAnalysis/Spinor/MasslessSpinOneFischer.lean`: the layers `|x|^{2j}H_n ⊗ S` (`fieldRadiusPow`,
`fieldHarm`), orthogonal for the Hermitian Fischer form (`fieldForm_fieldRadiusPow_eq_zero`); the
symmetric fields `symHom k` and the kernels `kerDPlus k`, `kerDMinus k`, `kerEEF k` with their
adjoint splittings `Ker T ⊕ T*(…)` (`kerDPlus_sup_map_dualDPlus`, `kerDMinus_sup_map_dualDMinus`,
`kerEEF_sup_map_tripleDual`); the composition rules for the duals (`dualDPlus_dualEPlus`, …); the
harmonicity of the kernels (`kerDPlus_le_fieldHarm`, `kerEEF_le_fieldHarm`, …); and the layer
machinery the decompositions are assembled with.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Module

namespace ClassicalAnalysis

local notation "Pk" k => homogeneousSubmodule (Fin 4) ℂ k

/-! ### Layers `|x|^{2j}H_n ⊗ S` -/

/-- Multiplication by `|x|^{2j}` componentwise. -/
def fieldRadiusPow (j : ℕ) : SpinField →ₗ[ℂ] SpinField :=
  LinearMap.pi fun A => LinearMap.pi fun B =>
    LinearMap.mulLeft ℂ (polyRadiusSq ℂ 4 ^ j) ∘ₗ fieldComp A B

@[simp] theorem fieldRadiusPow_apply (j : ℕ) (φ : SpinField) (A B : Fin 2) :
    fieldRadiusPow j φ A B = polyRadiusSq ℂ 4 ^ j * φ A B := by
  simp [fieldRadiusPow]

theorem fieldRadiusPow_succ (j : ℕ) (φ : SpinField) :
    fieldRadiusPow (j + 1) φ = fieldRadiusPow j (fieldRadiusSq φ) := by
  funext A B
  simp [pow_succ, mul_assoc]

theorem fieldRadiusPow_zero (φ : SpinField) : fieldRadiusPow 0 φ = φ := by
  funext A B
  simp

theorem fieldRadiusPow_injective (j : ℕ) : Function.Injective (fieldRadiusPow j) := by
  intro φ ψ h
  funext A B
  have := congrFun (congrFun h A) B
  simp only [fieldRadiusPow_apply] at this
  exact mul_left_cancel₀ (pow_ne_zero j (polyRadiusSq_ne_zero (by norm_num))) this

theorem fieldRadiusSq_injective : Function.Injective fieldRadiusSq := by
  intro φ ψ h
  have : fieldRadiusPow 1 φ = fieldRadiusPow 1 ψ := by
    rw [fieldRadiusPow_succ, fieldRadiusPow_succ, h]
  exact fieldRadiusPow_injective 1 this

theorem fieldRadiusPow_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom k) (j : ℕ) :
    fieldRadiusPow j φ ∈ fieldHom (k + 2 * j) := by
  rw [mem_fieldHom] at hφ ⊢
  intro A B
  simpa using polyRadiusSq_pow_mul_isHomogeneous (n := 4) j (hφ A B)

theorem fieldRadiusPow_mem_symField {φ : SpinField} (hφ : φ ∈ symField) (j : ℕ) :
    fieldRadiusPow j φ ∈ symField := fun A B => by simp [hφ A B]

/-- The harmonic fields of degree `k`, `H_k ⊗ S`. -/
def fieldHarm (k : ℕ) : Submodule ℂ SpinField := fieldHom k ⊓ LinearMap.ker fieldLap

theorem mem_fieldHarm {k : ℕ} {φ : SpinField} :
    φ ∈ fieldHarm k ↔ ∀ A B, φ A B ∈ harmonicSubmodule ℂ 4 k := by
  simp only [fieldHarm, Submodule.mem_inf, mem_fieldHom, LinearMap.mem_ker, mem_harmonicSubmodule]
  constructor
  · rintro ⟨h1, h2⟩ A B
    exact ⟨h1 A B, by simpa using congrFun (congrFun h2 A) B⟩
  · intro h
    exact ⟨fun A B => (h A B).1, funext fun A => funext fun B => by simpa using (h A B).2⟩

/-- `Δ` and `|x|²` are adjoint for the Hermitian Fischer form on fields. -/
theorem fieldForm_fieldLap (φ ψ : SpinField) :
    fieldForm (fieldLap φ) ψ = fieldForm φ (fieldRadiusSq ψ) := by
  simp [fieldForm_apply, hermFischer_polyLaplacian]

theorem fieldForm_fieldRadiusSq (φ ψ : SpinField) :
    fieldForm (fieldRadiusSq φ) ψ = fieldForm φ (fieldLap ψ) := by
  simp [fieldForm_apply, hermFischer_polyRadiusSq_mul]

/-- **Layers are orthogonal**: `|x|^{2j}(H_n ⊗ S) ⊥ |x|^{2i}(H_l ⊗ S)` for `i ≠ j`. -/
theorem fieldForm_fieldRadiusPow_eq_zero {n l : ℕ} {a b : SpinField} (ha : a ∈ fieldHarm n)
    (hb : b ∈ fieldHarm l) {i j : ℕ} (hij : i ≠ j) :
    fieldForm (fieldRadiusPow j a) (fieldRadiusPow i b) = 0 := by
  rw [mem_fieldHarm] at ha hb
  simp only [fieldForm_apply, fieldRadiusPow_apply]
  exact Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ =>
    hermFischer_polyRadiusSq_pow_mul_eq_zero (ha A B) (hb A B) hij

/-- On one layer the form is a positive multiple of the form on `H_l ⊗ S`. -/
theorem fieldForm_fieldRadiusPow_self {l : ℕ} (a : SpinField) {b : SpinField}
    (hb : b ∈ fieldHarm l) (j : ℕ) :
    fieldForm (fieldRadiusPow j a) (fieldRadiusPow j b) = (layerConstant 4 l j : ℂ) * fieldForm a b := by
  rw [mem_fieldHarm] at hb
  simp only [fieldForm_apply, fieldRadiusPow_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ =>
    hermFischer_polyRadiusSq_pow_mul_self (hb A B) _ j

/-- Euler's identity on homogeneous fields. -/
theorem fieldEuler_of_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom k) :
    fieldEuler φ = (k : ℂ) • φ := by
  rw [mem_fieldHom] at hφ
  funext A B
  simp only [fieldEuler, (hφ A B).sum_X_mul_pderiv, Pi.smul_apply, nsmul_eq_mul,
    Nat.cast_smul_eq_nsmul]

theorem spinNabla_eq_zero_of_mem_zero {p : MvPolynomial (Fin 4) ℂ} (hp : p ∈ Pk 0)
    (A A' : Fin 2) : spinNabla A A' p = 0 := by
  rw [mem_homogeneousSubmodule] at hp
  simp [spinNabla, linNabla_apply, pderiv_eq_zero_of_isHomogeneous_zero hp]

theorem spinNablaUp_eq_zero_of_mem_zero {p : MvPolynomial (Fin 4) ℂ} (hp : p ∈ Pk 0)
    (A A' : Fin 2) : spinNablaUp A A' p = 0 := by
  rw [mem_homogeneousSubmodule] at hp
  simp [spinNablaUp, linNabla_apply, pderiv_eq_zero_of_isHomogeneous_zero hp]

theorem fieldComp_mem_zero {φ : SpinField} (hφ : φ ∈ fieldHom 0) (A B : Fin 2) :
    φ A B ∈ Pk 0 := (mem_homogeneousSubmodule _ _).mpr (mem_fieldHom.mp hφ A B)

theorem massDPlus_eq_zero_of_mem_zero {φ : SpinField} (hφ : φ ∈ fieldHom 0) :
    massDPlus φ = 0 := by
  funext A A'
  simp [spinNablaL_apply, spinNabla_eq_zero_of_mem_zero (fieldComp_mem_zero hφ _ _)]

theorem massDMinus_eq_zero_of_mem_zero {φ : SpinField} (hφ : φ ∈ fieldHom 0) :
    massDMinus φ = 0 := by
  funext A A'
  simp [spinNablaR_apply, spinNabla_eq_zero_of_mem_zero (fieldComp_mem_zero hφ _ _)]

theorem massEPlus_eq_zero_of_mem_zero {φ : SpinField} (hφ : φ ∈ fieldHom 0) :
    massEPlus φ = 0 := by
  funext A B
  simp [massEPlus, spinNablaR_apply, spinNabla_eq_zero_of_mem_zero (fieldComp_mem_zero hφ _ _)]

theorem massEMinus_eq_zero_of_mem_zero {φ : SpinField} (hφ : φ ∈ fieldHom 0) :
    massEMinus φ = 0 := by
  funext A B
  simp [massEMinus, spinNablaL_apply, spinNabla_eq_zero_of_mem_zero (fieldComp_mem_zero hφ _ _)]

theorem massF_eq_zero_of_mem_zero {φ : SpinField} (hφ : φ ∈ fieldHom 0) : massF φ = 0 := by
  simp [spinNablaUp_eq_zero_of_mem_zero (fieldComp_mem_zero hφ _ _)]


/-! ### Symmetric fields, kernels and the adjoint splittings -/

/-- `P_k ⊗ S_{(AB)}` (equally `P_k ⊗ S_{(A'B')}`). -/
def symHom (k : ℕ) : Submodule ℂ SpinField := symField ⊓ fieldHom k

instance finiteDimensional_symHom (k : ℕ) : FiniteDimensional ℂ (symHom k) :=
  Submodule.finiteDimensional_of_le inf_le_right

/-- `Ker D⁺_k`. -/
def kerDPlus (k : ℕ) : Submodule ℂ SpinField := symHom k ⊓ LinearMap.ker massDPlus

/-- `Ker D⁻_k`. -/
def kerDMinus (k : ℕ) : Submodule ℂ SpinField := symHom k ⊓ LinearMap.ker massDMinus

/-- `Ker E⁺_k ∩ Ker E⁻_k ∩ Ker F_k`. -/
def kerEEF (k : ℕ) : Submodule ℂ SpinField :=
  fieldHom k ⊓ LinearMap.ker massEPlus ⊓ LinearMap.ker massEMinus ⊓ LinearMap.ker massF

theorem mem_kerEEF {k : ℕ} {ψ : SpinField} :
    ψ ∈ kerEEF k ↔ ψ ∈ fieldHom k ∧ massEPlus ψ = 0 ∧ massEMinus ψ = 0 ∧ massF ψ = 0 := by
  simp [kerEEF, and_assoc]

theorem massEPlusRaw_eq_zero {ψ : SpinField} (h : massEPlus ψ = 0) : massEPlusRaw ψ = 0 := by
  have := congrArg ((2 : ℂ) • ·) h
  simp only [massEPlus, LinearMap.smul_apply, smul_smul, smul_zero] at this
  simpa using this

theorem massEMinusRaw_eq_zero {ψ : SpinField} (h : massEMinus ψ = 0) :
    massEMinusRaw ψ = 0 := by
  have := congrArg ((2 : ℂ) • ·) h
  simp only [massEMinus, LinearMap.smul_apply, smul_smul, smul_zero] at this
  simpa using this

theorem fieldForm_dualDPlus {φ : SpinField} (hφ : φ ∈ symField) (ψ : SpinField) :
    fieldForm (dualDPlus ψ) φ = fieldForm ψ (massDPlus φ) := by
  rw [← fieldForm_conj, ← fieldForm_massDPlus hφ, fieldForm_conj]

theorem fieldForm_dualDMinus {φ : SpinField} (hφ : φ ∈ symField) (ψ : SpinField) :
    fieldForm (dualDMinus ψ) φ = fieldForm ψ (massDMinus φ) := by
  rw [← fieldForm_conj, ← fieldForm_massDMinus hφ, fieldForm_conj]

theorem dualDPlus_mem {k : ℕ} {ψ : SpinField} (hψ : ψ ∈ fieldHom k) :
    dualDPlus ψ ∈ symHom (k + 1) :=
  ⟨dualDPlus_mem_symField ψ, (fieldHom _).smul_mem _ (massDPlusMulRaw_mem hψ)⟩

theorem dualDMinus_mem {k : ℕ} {ψ : SpinField} (hψ : ψ ∈ fieldHom k) :
    dualDMinus ψ ∈ symHom (k + 1) :=
  ⟨dualDMinus_mem_symField ψ, (fieldHom _).smul_mem _ (massDMinusMulRaw_mem hψ)⟩

theorem dualEPlus_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom k) :
    dualEPlus φ ∈ fieldHom (k + 1) := (fieldHom _).neg_mem (massEPlusMul_mem hφ)

theorem dualEMinus_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom k) :
    dualEMinus φ ∈ fieldHom (k + 1) := (fieldHom _).neg_mem (massEMinusMul_mem hφ)

/-- `P_{k+1} ⊗ S_{(AB)} = Ker D⁺_{k+1} + (D⁺)*(P_k ⊗ S_{AA'})`. -/
theorem kerDPlus_sup_map_dualDPlus (k : ℕ) :
    kerDPlus (k + 1) ⊔ (fieldHom k).map dualDPlus = symHom (k + 1) :=
  sup_ker_map_adjoint_eq fieldForm fieldForm massDPlus dualDPlus _ _
    (fun _ _ h => fieldForm_self_eq_zero h) (fun _ _ h => fieldForm_self_eq_zero h)
    (fun _ hv w _ => fieldForm_massDPlus hv.1 w) (fun _ hv w _ => fieldForm_dualDPlus hv.1 w)
    (fun _ hv => massDPlus_mem hv.2) (fun _ hw => dualDPlus_mem hw)

/-- `P_{k+1} ⊗ S_{(A'B')} = Ker D⁻_{k+1} + (D⁻)*(P_k ⊗ S_{AA'})`. -/
theorem kerDMinus_sup_map_dualDMinus (k : ℕ) :
    kerDMinus (k + 1) ⊔ (fieldHom k).map dualDMinus = symHom (k + 1) :=
  sup_ker_map_adjoint_eq fieldForm fieldForm massDMinus dualDMinus _ _
    (fun _ _ h => fieldForm_self_eq_zero h) (fun _ _ h => fieldForm_self_eq_zero h)
    (fun _ hv w _ => fieldForm_massDMinus hv.1 w) (fun _ hv w _ => fieldForm_dualDMinus hv.1 w)
    (fun _ hv => massDMinus_mem hv.2) (fun _ hw => dualDMinus_mem hw)

theorem kerDPlus_zero : kerDPlus 0 = symHom 0 :=
  le_antisymm inf_le_left fun _ hφ => ⟨hφ, massDPlus_eq_zero_of_mem_zero hφ.2⟩

theorem kerDMinus_zero : kerDMinus 0 = symHom 0 :=
  le_antisymm inf_le_left fun _ hφ => ⟨hφ, massDMinus_eq_zero_of_mem_zero hφ.2⟩

theorem kerEEF_zero : kerEEF 0 = fieldHom 0 :=
  le_antisymm (fun _ h => (mem_kerEEF.mp h).1) fun _ hψ => mem_kerEEF.mpr
    ⟨hψ, massEPlus_eq_zero_of_mem_zero hψ, massEMinus_eq_zero_of_mem_zero hψ,
      massF_eq_zero_of_mem_zero hψ⟩

/-- The operator `(E⁺, E⁻, F)`. -/
def tripleOp : SpinField →ₗ[ℂ] SpinField × SpinField × MvPolynomial (Fin 4) ℂ :=
  massEPlus.prod (massEMinus.prod massF)

/-- Its dual `(a, b, c) ↦ (E⁺)*a + (E⁻)*b + F*c`. -/
def tripleDual : SpinField × SpinField × MvPolynomial (Fin 4) ℂ →ₗ[ℂ] SpinField :=
  dualEPlus.coprod (dualEMinus.coprod dualF)

/-- `(P_k ⊗ S_{(AB)}) × (P_k ⊗ S_{(A'B')}) × P_k`. -/
def tripleHom (k : ℕ) : Submodule ℂ (SpinField × SpinField × MvPolynomial (Fin 4) ℂ) :=
  (symHom k).prod ((symHom k).prod (Pk k))

instance finiteDimensional_tripleHom (k : ℕ) : FiniteDimensional ℂ (tripleHom k) := by
  let f : tripleHom k →ₗ[ℂ] symHom k × symHom k × (Pk k) :=
    { toFun := fun w => (⟨w.1.1, w.2.1⟩, ⟨w.1.2.1, w.2.2.1⟩, ⟨w.1.2.2, w.2.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective f fun w w' h => Subtype.ext ?_
  simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

theorem tripleForm_tripleOp (v : SpinField) {w : SpinField × SpinField × MvPolynomial (Fin 4) ℂ}
    (hw : w ∈ tripleHom k) : tripleForm (tripleOp v) w = fieldForm v (tripleDual w) := by
  obtain ⟨a, b, c⟩ := w
  obtain ⟨ha, hb, -⟩ := hw
  show fieldForm (massEPlus v) a + fieldForm (massEMinus v) b + hermFischer (massF v) c = _
  simp only [tripleDual, LinearMap.coprod_apply, map_add, fieldForm_massEPlus v ha.1,
    fieldForm_massEMinus v hb.1, hermFischer_massF, add_assoc]

theorem tripleForm_tripleDual (v : SpinField) {w : SpinField × SpinField × MvPolynomial (Fin 4) ℂ}
    (hw : w ∈ tripleHom k) : fieldForm (tripleDual w) v = tripleForm w (tripleOp v) := by
  rw [← fieldForm_conj, ← tripleForm_tripleOp v hw]
  obtain ⟨a, b, c⟩ := w
  simp only [tripleForm_apply, map_add, fieldForm_conj, hermFischer_conj]

/-- `P_{k+1} ⊗ S_{AA'} = (Ker E⁺ ∩ Ker E⁻ ∩ Ker F)_{k+1} + (E⁺)*(…) + (E⁻)*(…) + F*(P_k)`. -/
theorem kerEEF_sup_map_tripleDual (k : ℕ) :
    kerEEF (k + 1) ⊔ (tripleHom k).map tripleDual = fieldHom (k + 1) := by
  have h := sup_ker_map_adjoint_eq fieldForm tripleForm tripleOp tripleDual (fieldHom (k + 1))
    (tripleHom k) (fun _ _ h => fieldForm_self_eq_zero h) (fun _ _ h => tripleForm_self_eq_zero h)
    (fun v _ w hw => tripleForm_tripleOp v hw) (fun v _ w hw => tripleForm_tripleDual v hw)
    (fun v hv => ⟨⟨massEPlus_mem_symField v, massEPlus_mem hv⟩,
      ⟨massEMinus_mem_symField v, massEMinus_mem hv⟩, massF_mem hv⟩)
    (fun w hw => by
      simp only [tripleDual, LinearMap.coprod_apply]
      exact (fieldHom _).add_mem (dualEPlus_mem hw.1.2)
        ((fieldHom _).add_mem (dualEMinus_mem hw.2.1.2) (massFMul_mem hw.2.2)))
  convert h using 2
  ext ψ
  simp [kerEEF, tripleOp, LinearMap.ker_prod, and_assoc]

theorem map_tripleDual_le (k : ℕ) :
    (tripleHom k).map tripleDual ≤
      (symHom k).map dualEPlus ⊔ (symHom k).map dualEMinus ⊔ (Pk k).map dualF := by
  rintro ψ ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, rfl⟩
  simp only [tripleDual, LinearMap.coprod_apply]
  rw [← add_assoc]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩) ⟨c, hc, rfl⟩


/-! ### The composition rules for the duals -/

theorem fieldRadiusSq_pow_eq (j : ℕ) : fieldRadiusSq ^ j = fieldRadiusPow j := by
  induction j with
  | zero => exact LinearMap.ext fun φ => by rw [pow_zero, Module.End.one_apply, fieldRadiusPow_zero]
  | succ j ih =>
    refine LinearMap.ext fun φ => ?_
    rw [pow_succ, Module.End.mul_apply, ih, fieldRadiusPow_succ]

theorem dualDPlus_dualEPlus {φ : SpinField} (hφ : φ ∈ symField) :
    dualDPlus (dualEPlus φ) = (-(1 / 2) : ℂ) • fieldRadiusSq φ := by
  simp only [dualDPlus, dualEPlus, LinearMap.smul_apply, LinearMap.neg_apply, map_neg,
    massDPlusMulRaw_massEPlusMul hφ, smul_neg, neg_smul, neg_neg]

theorem dualDMinus_dualEMinus {φ : SpinField} (hφ : φ ∈ symField) :
    dualDMinus (dualEMinus φ) = (-(1 / 2) : ℂ) • fieldRadiusSq φ := by
  simp only [dualDMinus, dualEMinus, LinearMap.smul_apply, LinearMap.neg_apply, map_neg,
    massDMinusMulRaw_massEMinusMul hφ, smul_neg, neg_smul, neg_neg]

theorem dualDPlus_dualF (f : MvPolynomial (Fin 4) ℂ) : dualDPlus (dualF f) = 0 := by
  simp [dualDPlus, dualF, massDPlusMulRaw_massFMul]

theorem dualDMinus_dualF (f : MvPolynomial (Fin 4) ℂ) : dualDMinus (dualF f) = 0 := by
  simp [dualDMinus, dualF, massDMinusMulRaw_massFMul]

theorem dualDPlus_fieldRadiusSq (ψ : SpinField) :
    dualDPlus (fieldRadiusSq ψ) = fieldRadiusSq (dualDPlus ψ) := by
  funext A B
  simp only [dualDPlus, LinearMap.smul_apply, Pi.smul_apply, massDPlusMulRaw_apply,
    fieldRadiusSq_apply, mul_left_comm _ (polyRadiusSq ℂ 4), ← mul_add, ← Finset.mul_sum,
    mul_smul_comm]

theorem dualDMinus_fieldRadiusSq (ψ : SpinField) :
    dualDMinus (fieldRadiusSq ψ) = fieldRadiusSq (dualDMinus ψ) := by
  funext A B
  simp only [dualDMinus, LinearMap.smul_apply, Pi.smul_apply, massDMinusMulRaw_apply,
    fieldRadiusSq_apply, mul_left_comm _ (polyRadiusSq ℂ 4), ← mul_add, ← Finset.mul_sum,
    mul_smul_comm]

theorem dualDPlus_dualEMinus_dualDMinus (ψ : SpinField) :
    dualDPlus (dualEMinus (dualDMinus ψ)) = (-(1 / 2) : ℂ) • fieldRadiusSq (dualDPlus ψ) := by
  have h : dualEMinus (dualDMinus ψ) = (1 / 2 : ℂ) • (dualF (dualG ψ) - fieldRadiusSq ψ) := by
    simp only [dualEMinus, dualDMinus, dualF, dualG, LinearMap.neg_apply, LinearMap.smul_apply,
      map_smul, massEMinusMul_massDMinusMulRaw]
    module
  rw [h, map_smul, map_sub, dualDPlus_dualF, dualDPlus_fieldRadiusSq]
  module

theorem dualDMinus_dualEPlus_dualDPlus (ψ : SpinField) :
    dualDMinus (dualEPlus (dualDPlus ψ)) = (-(1 / 2) : ℂ) • fieldRadiusSq (dualDMinus ψ) := by
  have h : dualEPlus (dualDPlus ψ) = (1 / 2 : ℂ) • (dualF (dualG ψ) - fieldRadiusSq ψ) := by
    simp only [dualEPlus, dualDPlus, dualF, dualG, LinearMap.neg_apply, LinearMap.smul_apply,
      map_smul, massEPlusMul_massDPlusMulRaw]
    module
  rw [h, map_smul, map_sub, dualDMinus_dualF, dualDMinus_fieldRadiusSq]
  module

/-! ### Harmonicity -/

theorem kerDPlus_le_fieldHarm (n : ℕ) : kerDPlus n ≤ fieldHarm n := by
  rintro φ ⟨⟨hs, hh⟩, hD⟩
  have hD : massDPlus φ = 0 := hD
  refine ⟨hh, show fieldLap φ = 0 from ?_⟩
  rw [← neg_eq_zero, ← massEPlusRaw_massDPlus hs, hD, map_zero]

theorem kerDMinus_le_fieldHarm (n : ℕ) : kerDMinus n ≤ fieldHarm n := by
  rintro φ ⟨⟨hs, hh⟩, hD⟩
  have hD : massDMinus φ = 0 := hD
  refine ⟨hh, show fieldLap φ = 0 from ?_⟩
  rw [← neg_eq_zero, ← massEMinusRaw_massDMinus hs, hD, map_zero]

theorem fieldLap_eq_zero_of_kerEEF {n : ℕ} {ψ : SpinField} (hψ : ψ ∈ kerEEF n) :
    fieldLap ψ = 0 := by
  obtain ⟨-, hE, -, hF⟩ := mem_kerEEF.mp hψ
  rw [fieldLap_eq, massEPlusRaw_eq_zero hE, hF]
  simp

theorem kerEEF_le_fieldHarm (n : ℕ) : kerEEF n ≤ fieldHarm n := fun _ hψ =>
  ⟨(mem_kerEEF.mp hψ).1, fieldLap_eq_zero_of_kerEEF hψ⟩

theorem map_dualDPlus_kerEEF_le (n : ℕ) : (kerEEF n).map dualDPlus ≤ fieldHarm (n + 1) := by
  rintro _ ⟨ψ, hψ, rfl⟩
  refine ⟨(dualDPlus_mem (mem_kerEEF.mp hψ).1).2, ?_⟩
  show fieldLap _ = 0
  simp only [dualDPlus, LinearMap.smul_apply, map_smul, fieldLap_massDPlusMulRaw,
    fieldLap_eq_zero_of_kerEEF hψ, massEPlusRaw_eq_zero (mem_kerEEF.mp hψ).2.1]
  simp

theorem map_dualDMinus_kerEEF_le (n : ℕ) : (kerEEF n).map dualDMinus ≤ fieldHarm (n + 1) := by
  rintro _ ⟨ψ, hψ, rfl⟩
  refine ⟨(dualDMinus_mem (mem_kerEEF.mp hψ).1).2, ?_⟩
  show fieldLap _ = 0
  simp only [dualDMinus, LinearMap.smul_apply, map_smul, fieldLap_massDMinusMulRaw,
    fieldLap_eq_zero_of_kerEEF hψ, massEMinusRaw_eq_zero (mem_kerEEF.mp hψ).2.2.1]
  simp

theorem map_dualDPlus_dualEMinus_kerDMinus_le (n : ℕ) :
    (kerDMinus n).map (dualDPlus ∘ₗ dualEMinus) ≤ fieldHarm (n + 2) := by
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨⟨hs, hh⟩, hD⟩ := hφ
  have hD : massDMinus φ = 0 := hD
  refine ⟨(dualDPlus_mem (dualEMinus_mem hh)).2, ?_⟩
  have hL : fieldLap φ = 0 := by rw [← neg_eq_zero, ← massEMinusRaw_massDMinus hs, hD, map_zero]
  show fieldLap _ = 0
  simp only [LinearMap.comp_apply, dualDPlus, dualEMinus, LinearMap.smul_apply,
    LinearMap.neg_apply, map_smul, map_neg, fieldLap_massDPlusMulRaw, fieldLap_massEMinusMul, hL,
    hD, massEPlusRaw_massEMinusMul hs]
  simp

theorem map_dualDMinus_dualEPlus_kerDPlus_le (n : ℕ) :
    (kerDPlus n).map (dualDMinus ∘ₗ dualEPlus) ≤ fieldHarm (n + 2) := by
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨⟨hs, hh⟩, hD⟩ := hφ
  have hD : massDPlus φ = 0 := hD
  refine ⟨(dualDMinus_mem (dualEPlus_mem hh)).2, ?_⟩
  have hL : fieldLap φ = 0 := by rw [← neg_eq_zero, ← massEPlusRaw_massDPlus hs, hD, map_zero]
  show fieldLap _ = 0
  simp only [LinearMap.comp_apply, dualDMinus, dualEPlus, LinearMap.smul_apply,
    LinearMap.neg_apply, map_smul, map_neg, fieldLap_massDMinusMulRaw, fieldLap_massEPlusMul, hL,
    hD, massEMinusRaw_massEPlusMul hs]
  simp

/-- On `Ker E⁺ ∩ Ker E⁻ ∩ Ker F` of degree `n`, `D⁺(D⁺)* = (n + 3)/2`. -/
theorem massDPlus_dualDPlus_of_kerEEF {n : ℕ} {ψ : SpinField} (hψ : ψ ∈ kerEEF n) :
    massDPlus (dualDPlus ψ) = ((n + 3 : ℂ) / 2) • ψ := by
  obtain ⟨hh, hE, hE', hF⟩ := mem_kerEEF.mp hψ
  have h := massDPlus_massDPlusMulRaw ψ
  rw [massEPlusRaw_eq_zero hE, massEMinusRaw_eq_zero hE', hF, fieldEuler_of_mem hh] at h
  simp only [map_zero, smul_zero] at h
  simp only [dualDPlus, LinearMap.smul_apply, map_smul]
  linear_combination (norm := module) (-(1 / 4) : ℂ) • h

/-- On `Ker E⁺ ∩ Ker E⁻ ∩ Ker F` of degree `n`, `D⁻(D⁻)* = (n + 3)/2`. -/
theorem massDMinus_dualDMinus_of_kerEEF {n : ℕ} {ψ : SpinField} (hψ : ψ ∈ kerEEF n) :
    massDMinus (dualDMinus ψ) = ((n + 3 : ℂ) / 2) • ψ := by
  obtain ⟨hh, hE, hE', hF⟩ := mem_kerEEF.mp hψ
  have h := massDMinus_massDMinusMulRaw ψ
  rw [massEPlusRaw_eq_zero hE, massEMinusRaw_eq_zero hE', hF, fieldEuler_of_mem hh] at h
  simp only [map_zero, smul_zero] at h
  simp only [dualDMinus, LinearMap.smul_apply, map_smul]
  linear_combination (norm := module) (-(1 / 4) : ℂ) • h


/-! ### The layer machinery for fields -/

theorem fieldForm_horth (n l i j : ℕ) (hij : i ≠ j) (a : SpinField) (ha : a ∈ fieldHarm n)
    (b : SpinField) (hb : b ∈ fieldHarm l) :
    fieldForm ((fieldRadiusSq ^ j) a) ((fieldRadiusSq ^ i) b) = 0 := by
  rw [fieldRadiusSq_pow_eq, fieldRadiusSq_pow_eq]
  exact fieldForm_fieldRadiusPow_eq_zero ha hb hij

theorem fieldForm_hself (l j : ℕ) (a b : SpinField) (hb : b ∈ fieldHarm l)
    (h : fieldForm a b = 0) : fieldForm ((fieldRadiusSq ^ j) a) ((fieldRadiusSq ^ j) b) = 0 := by
  rw [fieldRadiusSq_pow_eq, fieldForm_fieldRadiusPow_self a hb, h, mul_zero]

theorem fieldForm_eq_zero_symm {a b : SpinField} (h : fieldForm a b = 0) : fieldForm b a = 0 := by
  rw [← fieldForm_conj, h, map_zero]

theorem map_fieldRadiusSq_symHom_le (n : ℕ) : (symHom n).map fieldRadiusSq ≤ symHom (n + 2) := by
  rintro _ ⟨φ, ⟨hs, hh⟩, rfl⟩
  exact ⟨fieldRadiusSq_mem_symField hs, fieldRadiusSq_mem hh⟩

theorem map_fieldRadiusSq_fieldHom_le (n : ℕ) :
    (fieldHom n).map fieldRadiusSq ≤ fieldHom (n + 2) := by
  rintro _ ⟨φ, hh, rfl⟩
  exact fieldRadiusSq_mem hh

end ClassicalAnalysis
