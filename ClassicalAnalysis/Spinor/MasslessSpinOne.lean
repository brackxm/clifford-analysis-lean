/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Spinor.TwoComponentPolynomial

/-!
# The massless field operators of spin 1 in dimension 4

[BDeSKS18, §3, pp. 4–6].  A spin-1 field is a two-index spinor field with polynomial coefficients,
`SpinField = Fin 2 → Fin 2 → ℂ[v₀, …, v₃]`: a field `φ_{AA'}` with values in `S_{AA'}` (the
complexified 1-forms), a field `φ_{AB}` with values in `S_{(AB)}` (symmetric, `symField`), or a
field `φ_{A'B'}` with values in `S_{(A'B')}`; the scalar fields are `ℂ[v₀, …, v₃]`.  With
`∇^B{}_{A'} = ε^{BC}∇_{CA'}` (`spinNablaL`), `∇_A{}^{B'} = ε^{B'C'}∇_{AC'}` (`spinNablaR`) and the
same for `x` (`spinXL`, `spinXR`), the six operators of §3.1 are

* `massDPlus`: `(D⁺φ)_{AA'} = ∇^B{}_{A'}φ_{BA}`, `S_{(AB)} → S_{AA'}`, the massless field operator;
* `massDMinus`: `(D⁻φ)_{AA'} = ∇_A{}^{B'}φ_{B'A'}`, `S_{(A'B')} → S_{AA'}`;
* `massEPlus`: `(E⁺φ)_{AB} = ∇^{A'}{}_{(B}φ_{A)A'}`, `S_{AA'} → S_{(AB)}`;
* `massEMinus`: `(E⁻φ)_{A'B'} = ∇^A{}_{(B'}φ_{A')A}`, `S_{AA'} → S_{(A'B')}`;
* `massF`: `Fφ = ∇^{AA'}φ_{AA'}`, `S_{AA'} → ℂ`, and `massG`: `(Gf)_{AA'} = ∇_{AA'}f`;

the symmetrizations of `E^±` are `massEPlusRaw`, `massEMinusRaw` (without the `½`).  Their duals
for the Fischer product (§3.4) are multiplications: `dualDPlus = −x^{A'}{}_{(B}φ_{A)A'}`,
`dualDMinus`, `dualEPlus = −x^B{}_{A'}φ_{BA}`, `dualEMinus`, `dualF = x_{AA'}f` and
`dualG = x^{AA'}φ_{AA'}`.

## Main results

* `bilinField_massEPlusMul` … `bilinFischer_massGMul`: Lemma 3.3, the six duality identities
  for the paper's bilinear Fischer product (Definition 3.2, `bilinField`).
* `fieldForm_massDPlus` …: the same operators are adjoint for the Hermitian Fischer form
  `fieldForm`, which is positive definite (`fieldForm_self_eq_zero`).
* The composition rules, all checked componentwise: `massDPlusMulRaw_massEPlusMul`
  (`(D⁺)*(E⁺)* = ½|x|²`), `massEPlusRaw_massDPlus` (`E⁺D⁺ = −½Δ` on `S_{(AB)}`, so the kernel of
  `D⁺` is harmonic), `fieldLap_eq` (the Hodge identity `Δ = −2D⁺E⁺ + GF`), the commutators of `Δ`
  with the duals, and the "Casimir" rules `massDPlus_massDPlusMulRaw`, `massEPlusRaw_massEPlusMul`,
  `massG_massGMul`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace ClassicalAnalysis

/-- A two-index spinor field with polynomial coefficients. -/
abbrev SpinField := Fin 2 → Fin 2 → MvPolynomial (Fin 4) ℂ

/-- `x^B{}_{A'} = ε^{BC}x_{CA'}`. -/
def spinXL (B A' : Fin 2) : MvPolynomial (Fin 4) ℂ := ∑ C, spinEps B C • spinX C A'

/-- `x_A{}^{B'} = ε^{B'C'}x_{AC'}`. -/
def spinXR (A B' : Fin 2) : MvPolynomial (Fin 4) ℂ := ∑ C', spinEps B' C' • spinX A C'

/-- `∇^B{}_{A'} = ε^{BC}∇_{CA'}`. -/
def spinNablaL (B A' : Fin 2) : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ :=
  ∑ C, spinEps B C • spinNabla C A'

/-- `∇_A{}^{B'} = ε^{B'C'}∇_{AC'}`. -/
def spinNablaR (A B' : Fin 2) : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] MvPolynomial (Fin 4) ℂ :=
  ∑ C', spinEps B' C' • spinNabla A C'

theorem spinNablaL_apply (B A' : Fin 2) (p : MvPolynomial (Fin 4) ℂ) :
    spinNablaL B A' p = ∑ C, spinEps B C • spinNabla C A' p := by
  simp [spinNablaL]

theorem spinNablaR_apply (A B' : Fin 2) (p : MvPolynomial (Fin 4) ℂ) :
    spinNablaR A B' p = ∑ C', spinEps B' C' • spinNabla A C' p := by
  simp [spinNablaR]

/-- The component `φ_{AB}` as a linear map. -/
def fieldComp (A B : Fin 2) : SpinField →ₗ[ℂ] MvPolynomial (Fin 4) ℂ :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => MvPolynomial (Fin 4) ℂ) B) ∘ₗ
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → MvPolynomial (Fin 4) ℂ) A)

@[simp] theorem fieldComp_apply (A B : Fin 2) (φ : SpinField) : fieldComp A B φ = φ A B := rfl

/-! ### The operators -/

/-- `(D⁺φ)_{AA'} = ∇^B{}_{A'}φ_{BA}`. -/
def massDPlus : SpinField →ₗ[ℂ] SpinField :=
  LinearMap.pi fun A => LinearMap.pi fun A' => ∑ B, spinNablaL B A' ∘ₗ fieldComp B A

/-- `(D⁻φ)_{AA'} = ∇_A{}^{B'}φ_{B'A'}`. -/
def massDMinus : SpinField →ₗ[ℂ] SpinField :=
  LinearMap.pi fun A => LinearMap.pi fun A' => ∑ B', spinNablaR A B' ∘ₗ fieldComp B' A'

/-- `2(E⁺φ)_{AB} = ∇_B{}^{A'}φ_{AA'} + ∇_A{}^{A'}φ_{BA'}`. -/
def massEPlusRaw : SpinField →ₗ[ℂ] SpinField :=
  LinearMap.pi fun A => LinearMap.pi fun B =>
    ∑ A', (spinNablaR B A' ∘ₗ fieldComp A A' + spinNablaR A A' ∘ₗ fieldComp B A')

/-- `2(E⁻φ)_{A'B'} = ∇^A{}_{B'}φ_{AA'} + ∇^A{}_{A'}φ_{AB'}`. -/
def massEMinusRaw : SpinField →ₗ[ℂ] SpinField :=
  LinearMap.pi fun A' => LinearMap.pi fun B' =>
    ∑ A, (spinNablaL A B' ∘ₗ fieldComp A A' + spinNablaL A A' ∘ₗ fieldComp A B')

/-- `(E⁺φ)_{AB} = ∇^{A'}{}_{(B}φ_{A)A'}`. -/
def massEPlus : SpinField →ₗ[ℂ] SpinField := (1 / 2 : ℂ) • massEPlusRaw

/-- `(E⁻φ)_{A'B'} = ∇^A{}_{(B'}φ_{A')A}`. -/
def massEMinus : SpinField →ₗ[ℂ] SpinField := (1 / 2 : ℂ) • massEMinusRaw

/-- `Fφ = ∇^{AA'}φ_{AA'}`. -/
def massF : SpinField →ₗ[ℂ] MvPolynomial (Fin 4) ℂ :=
  ∑ A, ∑ A', spinNablaUp A A' ∘ₗ fieldComp A A'

/-- `(Gf)_{AA'} = ∇_{AA'}f`. -/
def massG : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] SpinField :=
  LinearMap.pi fun A => LinearMap.pi fun A' => spinNabla A A'

/-- `x^B{}_{A'}φ_{BA}`. -/
def massEPlusMul : SpinField →ₗ[ℂ] SpinField :=
  LinearMap.pi fun A => LinearMap.pi fun A' =>
    ∑ B, LinearMap.mulLeft ℂ (spinXL B A') ∘ₗ fieldComp B A

/-- `x_A{}^{B'}φ_{B'A'}`. -/
def massEMinusMul : SpinField →ₗ[ℂ] SpinField :=
  LinearMap.pi fun A => LinearMap.pi fun A' =>
    ∑ B', LinearMap.mulLeft ℂ (spinXR A B') ∘ₗ fieldComp B' A'

/-- `x_B{}^{A'}φ_{AA'} + x_A{}^{A'}φ_{BA'} = 2x^{A'}{}_{(B}φ_{A)A'}`. -/
def massDPlusMulRaw : SpinField →ₗ[ℂ] SpinField :=
  LinearMap.pi fun A => LinearMap.pi fun B => ∑ A',
    (LinearMap.mulLeft ℂ (spinXR B A') ∘ₗ fieldComp A A' +
      LinearMap.mulLeft ℂ (spinXR A A') ∘ₗ fieldComp B A')

/-- `x^A{}_{B'}φ_{AA'} + x^A{}_{A'}φ_{AB'} = 2x^A{}_{(B'}φ_{A')A}`. -/
def massDMinusMulRaw : SpinField →ₗ[ℂ] SpinField :=
  LinearMap.pi fun A' => LinearMap.pi fun B' => ∑ A,
    (LinearMap.mulLeft ℂ (spinXL A B') ∘ₗ fieldComp A A' +
      LinearMap.mulLeft ℂ (spinXL A A') ∘ₗ fieldComp A B')

/-- `x_{AA'}f`. -/
def massFMul : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] SpinField :=
  LinearMap.pi fun A => LinearMap.pi fun A' => LinearMap.mulLeft ℂ (spinX A A')

/-- `x^{AA'}φ_{AA'}`. -/
def massGMul : SpinField →ₗ[ℂ] MvPolynomial (Fin 4) ℂ :=
  ∑ A, ∑ A', LinearMap.mulLeft ℂ (spinXUp A A') ∘ₗ fieldComp A A'

/-- The dual `(D⁺)* φ = −x^{A'}{}_{(B}φ_{A)A'}`. -/
def dualDPlus : SpinField →ₗ[ℂ] SpinField := (-(1 / 2) : ℂ) • massDPlusMulRaw

/-- The dual `(D⁻)* φ = −x^A{}_{(B'}φ_{A')A}`. -/
def dualDMinus : SpinField →ₗ[ℂ] SpinField := (-(1 / 2) : ℂ) • massDMinusMulRaw

/-- The dual `(E⁺)* φ = −x^B{}_{A'}φ_{BA}`. -/
def dualEPlus : SpinField →ₗ[ℂ] SpinField := -massEPlusMul

/-- The dual `(E⁻)* φ = −x_A{}^{B'}φ_{B'A'}`. -/
def dualEMinus : SpinField →ₗ[ℂ] SpinField := -massEMinusMul

/-- The dual `F* f = x_{AA'}f`. -/
def dualF : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] SpinField := massFMul

/-- The dual `G* φ = x^{AA'}φ_{AA'}`. -/
def dualG : SpinField →ₗ[ℂ] MvPolynomial (Fin 4) ℂ := massGMul

@[simp] theorem massDPlus_apply (φ : SpinField) (A A' : Fin 2) :
    massDPlus φ A A' = ∑ B, spinNablaL B A' (φ B A) := by
  simp [massDPlus]

@[simp] theorem massDMinus_apply (φ : SpinField) (A A' : Fin 2) :
    massDMinus φ A A' = ∑ B', spinNablaR A B' (φ B' A') := by
  simp [massDMinus]

@[simp] theorem massEPlusRaw_apply (φ : SpinField) (A B : Fin 2) :
    massEPlusRaw φ A B = ∑ A', (spinNablaR B A' (φ A A') + spinNablaR A A' (φ B A')) := by
  simp [massEPlusRaw]

@[simp] theorem massEMinusRaw_apply (φ : SpinField) (A' B' : Fin 2) :
    massEMinusRaw φ A' B' = ∑ A, (spinNablaL A B' (φ A A') + spinNablaL A A' (φ A B')) := by
  simp [massEMinusRaw]

@[simp] theorem massF_apply (φ : SpinField) :
    massF φ = ∑ A, ∑ A', spinNablaUp A A' (φ A A') := by
  simp [massF]

@[simp] theorem massG_apply (f : MvPolynomial (Fin 4) ℂ) (A A' : Fin 2) :
    massG f A A' = spinNabla A A' f := by
  simp [massG]

@[simp] theorem massEPlusMul_apply (φ : SpinField) (A A' : Fin 2) :
    massEPlusMul φ A A' = ∑ B, spinXL B A' * φ B A := by
  simp [massEPlusMul]

@[simp] theorem massEMinusMul_apply (φ : SpinField) (A A' : Fin 2) :
    massEMinusMul φ A A' = ∑ B', spinXR A B' * φ B' A' := by
  simp [massEMinusMul]

@[simp] theorem massDPlusMulRaw_apply (φ : SpinField) (A B : Fin 2) :
    massDPlusMulRaw φ A B = ∑ A', (spinXR B A' * φ A A' + spinXR A A' * φ B A') := by
  simp [massDPlusMulRaw]

@[simp] theorem massDMinusMulRaw_apply (φ : SpinField) (A' B' : Fin 2) :
    massDMinusMulRaw φ A' B' = ∑ A, (spinXL A B' * φ A A' + spinXL A A' * φ A B') := by
  simp [massDMinusMulRaw]

@[simp] theorem massFMul_apply (f : MvPolynomial (Fin 4) ℂ) (A A' : Fin 2) :
    massFMul f A A' = spinX A A' * f := by
  simp [massFMul]

@[simp] theorem massGMul_apply (φ : SpinField) :
    massGMul φ = ∑ A, ∑ A', spinXUp A A' * φ A A' := by
  simp [massGMul]

/-! ### Laplacian, `|x|²` and the Euler operator on fields -/

/-- `Δ` componentwise. -/
def fieldLap : SpinField →ₗ[ℂ] SpinField :=
  LinearMap.pi fun A => LinearMap.pi fun B => polyLaplacian ℂ 4 ∘ₗ fieldComp A B

/-- Multiplication by `|x|²` componentwise. -/
def fieldRadiusSq : SpinField →ₗ[ℂ] SpinField :=
  LinearMap.pi fun A => LinearMap.pi fun B =>
    LinearMap.mulLeft ℂ (polyRadiusSq ℂ 4) ∘ₗ fieldComp A B

/-- The Euler operator `∑ₐ vₐ∂ₐ` componentwise. -/
def fieldEuler (φ : SpinField) : SpinField := fun A B => ∑ a, X a * pderiv a (φ A B)

@[simp] theorem fieldLap_apply (φ : SpinField) (A B : Fin 2) :
    fieldLap φ A B = polyLaplacian ℂ 4 (φ A B) := by
  simp [fieldLap]

@[simp] theorem fieldRadiusSq_apply (φ : SpinField) (A B : Fin 2) :
    fieldRadiusSq φ A B = polyRadiusSq ℂ 4 * φ A B := by
  simp [fieldRadiusSq]

/-! ### Symmetric and homogeneous fields -/

/-- The fields with values in `S_{(AB)}` (or `S_{(A'B')}`): `φ_{AB} = φ_{BA}`. -/
def symField : Submodule ℂ SpinField where
  carrier := {φ | ∀ A B, φ A B = φ B A}
  add_mem' ha hb A B := by simp [ha A B, hb A B]
  zero_mem' _ _ := rfl
  smul_mem' c φ hφ A B := by simp [hφ A B]

/-- The fields homogeneous of degree `k`, `P_k ⊗ S`. -/
def fieldHom (k : ℕ) : Submodule ℂ SpinField :=
  Submodule.pi Set.univ fun _ => Submodule.pi Set.univ fun _ => homogeneousSubmodule (Fin 4) ℂ k

theorem mem_fieldHom {k : ℕ} {φ : SpinField} :
    φ ∈ fieldHom k ↔ ∀ A B, (φ A B).IsHomogeneous k := by
  simp [fieldHom, Submodule.mem_pi, mem_homogeneousSubmodule]

instance finiteDimensional_fieldHom (k : ℕ) : FiniteDimensional ℂ (fieldHom k) := by
  let f : fieldHom k →ₗ[ℂ] (Fin 2 → Fin 2 → homogeneousSubmodule (Fin 4) ℂ k) :=
    { toFun := fun φ A B => ⟨φ.1 A B, (mem_fieldHom.mp φ.2 A B)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective f fun φ ψ h => Subtype.ext ?_
  funext A B
  exact congrArg Subtype.val (congrFun (congrFun h A) B)


/-! ### The composition rules -/

/-- The normalization used by the componentwise checks below. -/
syntax (name := spinNormTac) "spin_norm" : tactic
macro_rules
  | `(tactic| spin_norm) => `(tactic| simp only [map_sum, map_smul, map_add, map_sub, map_neg,
    Fin.sum_univ_two, Fin.isValue, spinEps_zero_zero, spinEps_zero_one,
    spinEps_one_zero, spinEps_one_one, zero_smul, one_smul, neg_smul, smul_zero, smul_neg,
    smul_add, add_zero, zero_add, neg_neg, neg_zero, mul_zero, zero_mul, mul_one, one_mul,
    neg_mul, mul_neg, map_one, map_zero, spinNabla_comm 0 1 0 0, spinNabla_comm 1 0 0 0,
    spinNabla_comm 1 1 0 0, spinNabla_comm 1 0 0 1, spinNabla_comm 1 1 0 1,
    spinNabla_comm 1 1 1 0, spinNabla_mul, spinNabla_spinX, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, neg_add, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    Pi.zero_apply, sub_eq_add_neg, smul_eq_mul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply])

/-- `(D⁺)*(E⁺)* = ½|x|²` on `S_{(AB)}`: `x_B{}^{A'}x^C{}_{A'}φ_{CA} + … = −|x|²φ_{AB}`. -/
theorem massDPlusMulRaw_massEPlusMul {φ : SpinField} (hφ : φ ∈ symField) :
    massDPlusMulRaw (massEPlusMul φ) = -fieldRadiusSq φ := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  funext A B
  fin_cases A <;> fin_cases B <;>
    simp only [massDPlusMulRaw_apply, massEPlusMul_apply, Pi.neg_apply, fieldRadiusSq_apply, spinXL, spinXR,
      ← sum_spinX_mul_spinXUp, spinXUp_eq, Fin.zero_eta, Fin.mk_one] <;> spin_norm <;>
    (try simp only [h10]) <;> ring

/-- Unfolding every operator to components of `x_{AA'}` and `∇_{AA'}`. -/
syntax (name := spinUnfoldTac) "spin_unfold" : tactic
macro_rules
  | `(tactic| spin_unfold) => `(tactic| simp only [massDPlus_apply, massDMinus_apply,
    massEPlusRaw_apply, massEMinusRaw_apply, massF_apply, massG_apply, massEPlusMul_apply,
    massEMinusMul_apply, massDPlusMulRaw_apply, massDMinusMulRaw_apply, massFMul_apply,
    massGMul_apply, fieldLap_apply, fieldRadiusSq_apply, fieldEuler, Pi.neg_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, spinXL, spinXR, spinNablaL_apply,
    spinNablaR_apply, polyLaplacian_eq_sum_spinNabla, ← sum_spinX_mul_spinXUp,
    ← sum_spinXUp_mul_spinNabla, spinXUp_eq, spinNablaUp_eq, Fin.zero_eta, Fin.mk_one,
    spinNabla_polyLaplacian])

/-- The closing step: scalars to constants, then `ring`. -/
syntax (name := spinCloseTac) "spin_close" : tactic
macro_rules
  | `(tactic| spin_close) => `(tactic| (try simp only [smul_eq_C_mul, map_ofNat, map_neg,
    map_one, map_zero, map_mul]) <;> ring)

/-- `(D⁻)*(E⁻)* = ½|x|²` on `S_{(A'B')}`. -/
theorem massDMinusMulRaw_massEMinusMul {φ : SpinField} (hφ : φ ∈ symField) :
    massDMinusMulRaw (massEMinusMul φ) = -fieldRadiusSq φ := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> (try simp only [h10]) <;>
    spin_close

/-- `(D⁺)*F* = 0`. -/
theorem massDPlusMulRaw_massFMul (f : MvPolynomial (Fin 4) ℂ) :
    massDPlusMulRaw (massFMul f) = 0 := by
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> spin_close

/-- `(D⁻)*F* = 0`. -/
theorem massDMinusMulRaw_massFMul (f : MvPolynomial (Fin 4) ℂ) :
    massDMinusMulRaw (massFMul f) = 0 := by
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> spin_close

/-- `(E⁺)*(D⁺)* = ½(F*G* − |x|²)`. -/
theorem massEPlusMul_massDPlusMulRaw (ψ : SpinField) :
    massEPlusMul (massDPlusMulRaw ψ) = -fieldRadiusSq ψ + massFMul (massGMul ψ) := by
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> spin_close

/-- `(E⁻)*(D⁻)* = ½(F*G* − |x|²)`. -/
theorem massEMinusMul_massDMinusMulRaw (ψ : SpinField) :
    massEMinusMul (massDMinusMulRaw ψ) = -fieldRadiusSq ψ + massFMul (massGMul ψ) := by
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> spin_close

/-- `E⁺D⁺ = −½Δ` on `S_{(AB)}`. -/
theorem massEPlusRaw_massDPlus {φ : SpinField} (hφ : φ ∈ symField) :
    massEPlusRaw (massDPlus φ) = -fieldLap φ := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> (try simp only [h10]) <;>
    spin_close

/-- `E⁻D⁻ = −½Δ` on `S_{(A'B')}`. -/
theorem massEMinusRaw_massDMinus {φ : SpinField} (hφ : φ ∈ symField) :
    massEMinusRaw (massDMinus φ) = -fieldLap φ := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> (try simp only [h10]) <;>
    spin_close

/-- The Hodge identity `Δ = −2D⁺E⁺ + GF` on `S_{AA'}`. -/
theorem fieldLap_eq (ψ : SpinField) :
    fieldLap ψ = -massDPlus (massEPlusRaw ψ) + massG (massF ψ) := by
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> spin_close

/-- The Hodge identity `Δ = −2D⁻E⁻ + GF` on `S_{AA'}`. -/
theorem fieldLap_eq' (ψ : SpinField) :
    fieldLap ψ = -massDMinus (massEMinusRaw ψ) + massG (massF ψ) := by
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> spin_close

theorem fieldLap_massDPlusMulRaw (ψ : SpinField) :
    fieldLap (massDPlusMulRaw ψ) = massDPlusMulRaw (fieldLap ψ) + (2 : ℂ) • massEPlusRaw ψ := by
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> spin_close

theorem fieldLap_massDMinusMulRaw (ψ : SpinField) :
    fieldLap (massDMinusMulRaw ψ) = massDMinusMulRaw (fieldLap ψ) + (2 : ℂ) • massEMinusRaw ψ := by
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> spin_close

theorem fieldLap_massEPlusMul (φ : SpinField) :
    fieldLap (massEPlusMul φ) = massEPlusMul (fieldLap φ) + (2 : ℂ) • massDPlus φ := by
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> spin_close

theorem fieldLap_massEMinusMul (φ : SpinField) :
    fieldLap (massEMinusMul φ) = massEMinusMul (fieldLap φ) + (2 : ℂ) • massDMinus φ := by
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> spin_close

theorem fieldLap_massFMul (f : MvPolynomial (Fin 4) ℂ) :
    fieldLap (massFMul f) = massFMul (polyLaplacian ℂ 4 f) + (2 : ℂ) • massG f := by
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> spin_close

theorem fieldLap_massG (f : MvPolynomial (Fin 4) ℂ) :
    fieldLap (massG f) = massG (polyLaplacian ℂ 4 f) := by
  funext A B
  simp [spinNabla_polyLaplacian]

theorem polyLaplacian_massGMul (ψ : SpinField) :
    polyLaplacian ℂ 4 (massGMul ψ) = massGMul (fieldLap ψ) + (2 : ℂ) • massF ψ := by
  spin_unfold
  spin_norm
  spin_close

/-- The "Casimir" rule for `D⁺(D⁺)*` on `S_{AA'}`. -/
theorem massDPlus_massDPlusMulRaw (ψ : SpinField) :
    (2 : ℂ) • massDPlus (massDPlusMulRaw ψ) = -massEPlusMul (massEPlusRaw ψ) +
      massEMinusMul (massEMinusRaw ψ) + (2 : ℂ) • massFMul (massF ψ) - (2 : ℂ) • fieldEuler ψ -
        (6 : ℂ) • ψ := by
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> spin_close

/-- The "Casimir" rule for `D⁻(D⁻)*` on `S_{AA'}`. -/
theorem massDMinus_massDMinusMulRaw (ψ : SpinField) :
    (2 : ℂ) • massDMinus (massDMinusMulRaw ψ) = massEPlusMul (massEPlusRaw ψ) -
      massEMinusMul (massEMinusRaw ψ) + (2 : ℂ) • massFMul (massF ψ) - (2 : ℂ) • fieldEuler ψ -
        (6 : ℂ) • ψ := by
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> spin_close

theorem massEPlusRaw_massEMinusMul {φ : SpinField} (hφ : φ ∈ symField) :
    massEPlusRaw (massEMinusMul φ) = massDPlusMulRaw (massDMinus φ) := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> (try simp only [h10]) <;>
    spin_close

theorem massEMinusRaw_massEPlusMul {φ : SpinField} (hφ : φ ∈ symField) :
    massEMinusRaw (massEPlusMul φ) = massDMinusMulRaw (massDPlus φ) := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> (try simp only [h10]) <;>
    spin_close

theorem massF_massEMinusMul {φ : SpinField} (hφ : φ ∈ symField) :
    massF (massEMinusMul φ) = -massGMul (massDMinus φ) := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  spin_unfold
  spin_norm
  simp only [h10]
  spin_close

theorem massF_massEPlusMul {φ : SpinField} (hφ : φ ∈ symField) :
    massF (massEPlusMul φ) = -massGMul (massDPlus φ) := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  spin_unfold
  spin_norm
  simp only [h10]
  spin_close

/-- The "Casimir" rule for `E⁺(E⁺)*` on `S_{(AB)}`. -/
theorem massEPlusRaw_massEPlusMul {φ : SpinField} (hφ : φ ∈ symField) :
    massEPlusRaw (massEPlusMul φ) =
      -massDPlusMulRaw (massDPlus φ) - (2 : ℂ) • fieldEuler φ - (4 : ℂ) • φ := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> (try simp only [h10]) <;>
    spin_close

/-- The "Casimir" rule for `E⁻(E⁻)*` on `S_{(A'B')}`. -/
theorem massEMinusRaw_massEMinusMul {φ : SpinField} (hφ : φ ∈ symField) :
    massEMinusRaw (massEMinusMul φ) =
      -massDMinusMulRaw (massDMinus φ) - (2 : ℂ) • fieldEuler φ - (4 : ℂ) • φ := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> (try simp only [h10]) <;>
    spin_close

/-- The "Casimir" rule for `GG*` on `S_{AA'}`. -/
theorem massG_massGMul (ψ : SpinField) :
    (2 : ℂ) • massG (massGMul ψ) = massEPlusMul (massEPlusRaw ψ) +
      massEMinusMul (massEMinusRaw ψ) + (2 : ℂ) • fieldEuler ψ + (2 : ℂ) • ψ := by
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> spin_close

theorem massGMul_massFMul (f : MvPolynomial (Fin 4) ℂ) :
    massGMul (massFMul f) = polyRadiusSq ℂ 4 * f := by
  spin_unfold
  spin_norm
  spin_close

theorem massGMul_massG (f : MvPolynomial (Fin 4) ℂ) :
    massGMul (massG f) = ∑ a, X a * pderiv a f := by
  spin_unfold

theorem massF_massG (f : MvPolynomial (Fin 4) ℂ) : massF (massG f) = polyLaplacian ℂ 4 f := by
  spin_unfold
  spin_norm

theorem massEPlusRaw_massG (f : MvPolynomial (Fin 4) ℂ) : massEPlusRaw (massG f) = 0 := by
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> spin_close

theorem massEMinusRaw_massG (f : MvPolynomial (Fin 4) ℂ) : massEMinusRaw (massG f) = 0 := by
  funext A B
  fin_cases A <;> fin_cases B <;> spin_unfold <;> spin_norm <;> spin_close


/-! ### The Fischer forms on fields -/

/-- The Hermitian Fischer form on fields, `⟨φ, ψ⟩ = ∑_{A,B} ⟨φ_{AB}, ψ_{AB}⟩`. -/
def fieldForm : SpinField →ₗ⋆[ℂ] SpinField →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun φ ψ => ∑ A, ∑ B, hermFischer (φ A B) (ψ A B))
    (fun _ _ _ => by simp [Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [Pi.smul_apply, hermFischer_smul_left, smul_eq_mul,
      Finset.mul_sum])
    (fun _ _ _ => by simp [Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [Pi.smul_apply, hermFischer_smul_right, smul_eq_mul,
      Finset.mul_sum, RingHom.id_apply])

theorem fieldForm_apply (φ ψ : SpinField) :
    fieldForm φ ψ = ∑ A, ∑ B, hermFischer (φ A B) (ψ A B) := rfl

theorem fieldForm_conj (φ ψ : SpinField) : starRingEnd ℂ (fieldForm φ ψ) = fieldForm ψ φ := by
  simp only [fieldForm_apply, map_sum, hermFischer_conj]

/-- The Hermitian Fischer form on fields is positive definite. -/
theorem fieldForm_self_eq_zero {φ : SpinField} (h : fieldForm φ φ = 0) : φ = 0 := by
  rw [fieldForm_apply, ← Fintype.sum_prod_type'] at h
  have := eq_zero_of_sum_hermFischer_self Finset.univ (fun AB : Fin 2 × Fin 2 => φ AB.1 AB.2) h
  funext A B
  exact this (A, B) (Finset.mem_univ _)

/-- The Hermitian Fischer form on scalar and field pairs, for the operator `(E⁺, E⁻, F)`. -/
def tripleForm :
    (SpinField × SpinField × MvPolynomial (Fin 4) ℂ) →ₗ⋆[ℂ]
      (SpinField × SpinField × MvPolynomial (Fin 4) ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun (u w : SpinField × SpinField × MvPolynomial (Fin 4) ℂ) =>
      fieldForm u.1 w.1 + fieldForm u.2.1 w.2.1 + hermFischer u.2.2 w.2.2)
    (fun u u' w => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, hermFischer_add_left]
      ring)
    (fun c u w => by
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
        hermFischer_smul_left, smul_eq_mul]
      ring)
    (fun u w w' => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, hermFischer_add_right]
      ring)
    (fun c u w => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, hermFischer_smul_right, smul_eq_mul,
        RingHom.id_apply]
      ring)

theorem tripleForm_apply (u w : SpinField × SpinField × MvPolynomial (Fin 4) ℂ) :
    tripleForm u w = fieldForm u.1 w.1 + fieldForm u.2.1 w.2.1 + hermFischer u.2.2 w.2.2 := rfl

theorem tripleForm_self_eq_zero {u : SpinField × SpinField × MvPolynomial (Fin 4) ℂ}
    (h : tripleForm u u = 0) : u = 0 := by
  rw [tripleForm_apply, fieldForm_apply, fieldForm_apply, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type'] at h
  have h' : ∑ i : Option (Option (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)),
      hermFischer (Option.elim i u.2.2 (Sum.elim (fun j => Option.elim j 0 fun AB => u.1 AB.1 AB.2)
        fun AB => u.2.1 AB.1 AB.2))
      (Option.elim i u.2.2 (Sum.elim (fun j => Option.elim j 0 fun AB => u.1 AB.1 AB.2)
        fun AB => u.2.1 AB.1 AB.2)) = 0 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_option]
    simpa [add_comm, add_left_comm, add_assoc] using h
  have hz := eq_zero_of_sum_hermFischer_self Finset.univ _ h'
  obtain ⟨a, b, c⟩ := u
  have hc := hz none (Finset.mem_univ _)
  simp only [Option.elim_none] at hc
  have ha : a = 0 := funext fun A => funext fun B => by
    simpa using hz (some (Sum.inl (some (A, B)))) (Finset.mem_univ _)
  have hb : b = 0 := funext fun A => funext fun B => by
    simpa using hz (some (Sum.inr (A, B))) (Finset.mem_univ _)
  simp [ha, hb, hc]

/-- Unfolding a Hermitian pairing of fields to pairings of components. -/
syntax (name := spinFormTac) "spin_form" : tactic
macro_rules
  | `(tactic| spin_form) => `(tactic| simp only [fieldForm_apply, hermFischer_add_left,
    hermFischer_add_right, hermFischer_smul_left, hermFischer_smul_right, hermFischer_neg_left,
    hermFischer_neg_right, hermFischer_zero_left, hermFischer_zero_right, hermFischer_spinNabla,
    spinXUp_eq, map_one, map_neg, map_zero, map_ofNat, map_div₀, Complex.conj_ofReal,
    Finset.sum_add_distrib, Fin.sum_univ_two, Fin.isValue, spinEps_zero_zero, spinEps_zero_one,
    spinEps_one_zero, spinEps_one_one, zero_smul, one_smul, neg_smul, smul_zero, smul_neg,
    smul_add, add_zero, zero_add, neg_neg, neg_zero, mul_zero, zero_mul, mul_one, one_mul,
    neg_mul, mul_neg, add_mul, mul_add, smul_mul_assoc, neg_add, smul_eq_mul])

/-- `D⁺` and `(D⁺)*` are adjoint for the Hermitian Fischer form (on `S_{(AB)}`). -/
theorem fieldForm_massDPlus {φ : SpinField} (hφ : φ ∈ symField) (ψ : SpinField) :
    fieldForm (massDPlus φ) ψ = fieldForm φ (dualDPlus ψ) := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  simp only [dualDPlus, LinearMap.smul_apply, fieldForm_apply]
  spin_unfold
  spin_norm
  spin_form
  simp only [h10]
  ring

/-- `D⁻` and `(D⁻)*` are adjoint for the Hermitian Fischer form (on `S_{(A'B')}`). -/
theorem fieldForm_massDMinus {φ : SpinField} (hφ : φ ∈ symField) (ψ : SpinField) :
    fieldForm (massDMinus φ) ψ = fieldForm φ (dualDMinus ψ) := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  simp only [dualDMinus, LinearMap.smul_apply, fieldForm_apply]
  spin_unfold
  spin_norm
  spin_form
  simp only [h10]
  ring

/-- `E⁺` and `(E⁺)*` are adjoint for the Hermitian Fischer form (against `S_{(AB)}`). -/
theorem fieldForm_massEPlus (ψ : SpinField) {φ : SpinField} (hφ : φ ∈ symField) :
    fieldForm (massEPlus ψ) φ = fieldForm ψ (dualEPlus φ) := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  simp only [massEPlus, dualEPlus, LinearMap.smul_apply, LinearMap.neg_apply, fieldForm_apply]
  spin_unfold
  spin_norm
  spin_form
  simp only [h10]
  ring

/-- `E⁻` and `(E⁻)*` are adjoint for the Hermitian Fischer form (against `S_{(A'B')}`). -/
theorem fieldForm_massEMinus (ψ : SpinField) {φ : SpinField} (hφ : φ ∈ symField) :
    fieldForm (massEMinus ψ) φ = fieldForm ψ (dualEMinus φ) := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  simp only [massEMinus, dualEMinus, LinearMap.smul_apply, LinearMap.neg_apply, fieldForm_apply]
  spin_unfold
  spin_norm
  spin_form
  simp only [h10]
  ring

/-- `F` and `F*` are adjoint for the Hermitian Fischer form. -/
theorem hermFischer_massF (ψ : SpinField) (f : MvPolynomial (Fin 4) ℂ) :
    hermFischer (massF ψ) f = fieldForm ψ (dualF f) := by
  simp only [dualF, fieldForm_apply]
  spin_unfold
  spin_norm
  spin_form

/-- `G` and `G*` are adjoint for the Hermitian Fischer form. -/
theorem fieldForm_massG (f : MvPolynomial (Fin 4) ℂ) (ψ : SpinField) :
    fieldForm (massG f) ψ = hermFischer f (dualG ψ) := by
  simp only [dualG, fieldForm_apply]
  spin_unfold
  spin_norm
  spin_form

/-! ### Lemma 3.3: the duals for the paper's bilinear product -/

/-- Raising both indices: `φ^{AB} = ε^{AC}ε^{BD}φ_{CD}`. -/
def spinRaise2 (φ : SpinField) : SpinField :=
  fun A B => ∑ C, ∑ D, (spinEps A C * spinEps B D) • φ C D

/-- The paper's bilinear Fischer product of fields (Definition 3.2):
`(φ_{AB}p, ψ_{AB}q) = φ^{AB}ψ_{AB}(p, q)`, extended bilinearly. -/
def bilinField (φ ψ : SpinField) : ℂ := ∑ A, ∑ B, bilinFischer (spinRaise2 φ A B) (ψ A B)

/-- Unfolding a bilinear pairing of fields to pairings of components. -/
syntax (name := spinBformTac) "spin_bform" : tactic
macro_rules
  | `(tactic| spin_bform) => `(tactic| simp only [bilinField, spinRaise2, bilinFischer_add_left,
    bilinFischer_add_right, bilinFischer_smul_left, bilinFischer_smul_right, bilinFischer_neg_left,
    bilinFischer_neg_right, bilinFischer_zero_left, bilinFischer_zero_right,
    bilinFischer_spinX_mul, map_add, map_neg, map_smul, map_zero,
    Finset.sum_add_distrib, Fin.sum_univ_two, Fin.isValue, spinEps_zero_zero, spinEps_zero_one,
    spinEps_one_zero, spinEps_one_one, zero_smul, one_smul, neg_smul, smul_zero, smul_neg,
    smul_add, add_zero, zero_add, neg_neg, neg_zero, mul_zero, zero_mul, mul_one, one_mul,
    neg_mul, mul_neg, add_mul, mul_add, smul_mul_assoc, neg_add, smul_eq_mul])

/-- **Lemma 3.3**, first identity: `(x^B{}_{A'}φ_{BA}, ψ_{AA'}) = (φ_{AB}, −[E⁺ψ]_{AB})`. -/
theorem bilinField_massEPlusMul {φ : SpinField} (hφ : φ ∈ symField) (ψ : SpinField) :
    bilinField (massEPlusMul φ) ψ = bilinField φ (-massEPlus ψ) := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  simp only [massEPlus, LinearMap.smul_apply, bilinField, spinRaise2]
  spin_unfold
  spin_norm
  spin_bform
  simp only [h10]
  ring

/-- **Lemma 3.3**, second identity: `(x_A{}^{B'}φ_{B'A'}, ψ_{AA'}) = (φ_{A'B'}, −[E⁻ψ]_{A'B'})`. -/
theorem bilinField_massEMinusMul {φ : SpinField} (hφ : φ ∈ symField) (ψ : SpinField) :
    bilinField (massEMinusMul φ) ψ = bilinField φ (-massEMinus ψ) := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  simp only [massEMinus, LinearMap.smul_apply, bilinField, spinRaise2]
  spin_unfold
  spin_norm
  spin_bform
  simp only [h10]
  ring

/-- **Lemma 3.3**, third identity: `(x^{A'}{}_{(B}φ_{A)A'}, ψ_{AB}) = (φ_{AA'}, −[D⁺ψ]_{AA'})`. -/
theorem bilinField_massDPlusMul (φ : SpinField) {ψ : SpinField} (hψ : ψ ∈ symField) :
    bilinField ((1 / 2 : ℂ) • massDPlusMulRaw φ) ψ = bilinField φ (-massDPlus ψ) := by
  have h10 : ψ 1 0 = ψ 0 1 := hψ 1 0
  simp only [bilinField, spinRaise2]
  spin_unfold
  spin_norm
  spin_bform
  simp only [h10]
  ring

/-- **Lemma 3.3**, fourth identity: `(x^A{}_{(B'}φ_{A')A}, ψ_{A'B'}) = (φ_{AA'}, −[D⁻ψ]_{AA'})`. -/
theorem bilinField_massDMinusMul (φ : SpinField) {ψ : SpinField} (hψ : ψ ∈ symField) :
    bilinField ((1 / 2 : ℂ) • massDMinusMulRaw φ) ψ = bilinField φ (-massDMinus ψ) := by
  have h10 : ψ 1 0 = ψ 0 1 := hψ 1 0
  simp only [bilinField, spinRaise2]
  spin_unfold
  spin_norm
  spin_bform
  simp only [h10]
  ring

/-- **Lemma 3.3**, fifth identity: `(x_{AA'}φ, ψ_{AA'}) = (φ, Fψ)`. -/
theorem bilinField_massFMul (f : MvPolynomial (Fin 4) ℂ) (ψ : SpinField) :
    bilinField (massFMul f) ψ = bilinFischer f (massF ψ) := by
  simp only [bilinField, spinRaise2]
  spin_unfold
  spin_norm
  spin_bform

/-- **Lemma 3.3**, sixth identity: `(x^{AA'}φ_{AA'}, ψ) = (φ_{AA'}, [Gψ]_{AA'})`. -/
theorem bilinFischer_massGMul (φ : SpinField) (g : MvPolynomial (Fin 4) ℂ) :
    bilinFischer (massGMul φ) g = bilinField φ (massG g) := by
  simp only [bilinField, spinRaise2]
  spin_unfold
  spin_norm
  spin_bform
  ring


/-! ### Degrees and symmetry -/

section Degree

local notation "Pk" k => homogeneousSubmodule (Fin 4) ℂ k

theorem spinNabla_mem {k : ℕ} {p : MvPolynomial (Fin 4) ℂ} (hp : p ∈ Pk (k + 1)) (A A' : Fin 2) :
    spinNabla A A' p ∈ Pk k := by
  rw [mem_homogeneousSubmodule] at hp ⊢
  simpa [spinNabla] using isHomogeneous_linNabla (spinCoord A A') hp

theorem spinNablaUp_mem {k : ℕ} {p : MvPolynomial (Fin 4) ℂ} (hp : p ∈ Pk (k + 1)) (A A' : Fin 2) :
    spinNablaUp A A' p ∈ Pk k := by
  rw [mem_homogeneousSubmodule] at hp ⊢
  simpa [spinNablaUp] using isHomogeneous_linNabla (fun a => starRingEnd ℂ (spinCoord A A' a)) hp

theorem spinNablaL_mem {k : ℕ} {p : MvPolynomial (Fin 4) ℂ} (hp : p ∈ Pk (k + 1)) (B A' : Fin 2) :
    spinNablaL B A' p ∈ Pk k := by
  rw [spinNablaL_apply]
  exact Submodule.sum_mem _ fun C _ => Submodule.smul_mem _ _ (spinNabla_mem hp C A')

theorem spinNablaR_mem {k : ℕ} {p : MvPolynomial (Fin 4) ℂ} (hp : p ∈ Pk (k + 1)) (A B' : Fin 2) :
    spinNablaR A B' p ∈ Pk k := by
  rw [spinNablaR_apply]
  exact Submodule.sum_mem _ fun C _ => Submodule.smul_mem _ _ (spinNabla_mem hp A C)

theorem linX_mul_mem {k : ℕ} {p : MvPolynomial (Fin 4) ℂ} (hp : p ∈ Pk k) (c : Fin 4 → ℂ) :
    linX c * p ∈ Pk (k + 1) := by
  rw [mem_homogeneousSubmodule] at hp ⊢
  simpa [add_comm] using (isHomogeneous_linX c).mul hp

theorem spinX_mul_mem {k : ℕ} {p : MvPolynomial (Fin 4) ℂ} (hp : p ∈ Pk k) (A A' : Fin 2) :
    spinX A A' * p ∈ Pk (k + 1) := linX_mul_mem hp _

theorem spinXUp_mul_mem {k : ℕ} {p : MvPolynomial (Fin 4) ℂ} (hp : p ∈ Pk k) (A A' : Fin 2) :
    spinXUp A A' * p ∈ Pk (k + 1) := linX_mul_mem hp _

theorem spinXL_mul_mem {k : ℕ} {p : MvPolynomial (Fin 4) ℂ} (hp : p ∈ Pk k) (B A' : Fin 2) :
    spinXL B A' * p ∈ Pk (k + 1) := by
  rw [spinXL, Finset.sum_mul]
  exact Submodule.sum_mem _ fun C _ => by
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (spinX_mul_mem hp C A')

theorem spinXR_mul_mem {k : ℕ} {p : MvPolynomial (Fin 4) ℂ} (hp : p ∈ Pk k) (A B' : Fin 2) :
    spinXR A B' * p ∈ Pk (k + 1) := by
  rw [spinXR, Finset.sum_mul]
  exact Submodule.sum_mem _ fun C _ => by
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (spinX_mul_mem hp A C)

theorem massDPlus_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom (k + 1)) :
    massDPlus φ ∈ fieldHom k := by
  rw [mem_fieldHom] at hφ ⊢
  intro A A'
  rw [massDPlus_apply, ← mem_homogeneousSubmodule]
  exact Submodule.sum_mem _ fun B _ =>
    spinNablaL_mem ((mem_homogeneousSubmodule _ _).mpr (hφ B A)) B A'

theorem massDMinus_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom (k + 1)) :
    massDMinus φ ∈ fieldHom k := by
  rw [mem_fieldHom] at hφ ⊢
  intro A A'
  rw [massDMinus_apply, ← mem_homogeneousSubmodule]
  exact Submodule.sum_mem _ fun B _ =>
    spinNablaR_mem ((mem_homogeneousSubmodule _ _).mpr (hφ B A')) A B

theorem massEPlusRaw_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom (k + 1)) :
    massEPlusRaw φ ∈ fieldHom k := by
  rw [mem_fieldHom] at hφ ⊢
  intro A B
  rw [massEPlusRaw_apply, ← mem_homogeneousSubmodule]
  exact Submodule.sum_mem _ fun A' _ => Submodule.add_mem _
    (spinNablaR_mem ((mem_homogeneousSubmodule _ _).mpr (hφ A A')) B A')
    (spinNablaR_mem ((mem_homogeneousSubmodule _ _).mpr (hφ B A')) A A')

theorem massEMinusRaw_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom (k + 1)) :
    massEMinusRaw φ ∈ fieldHom k := by
  rw [mem_fieldHom] at hφ ⊢
  intro A' B'
  rw [massEMinusRaw_apply, ← mem_homogeneousSubmodule]
  exact Submodule.sum_mem _ fun A _ => Submodule.add_mem _
    (spinNablaL_mem ((mem_homogeneousSubmodule _ _).mpr (hφ A A')) A B')
    (spinNablaL_mem ((mem_homogeneousSubmodule _ _).mpr (hφ A B')) A A')

theorem massEPlus_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom (k + 1)) :
    massEPlus φ ∈ fieldHom k :=
  (fieldHom k).smul_mem _ (massEPlusRaw_mem hφ)

theorem massEMinus_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom (k + 1)) :
    massEMinus φ ∈ fieldHom k :=
  (fieldHom k).smul_mem _ (massEMinusRaw_mem hφ)

theorem massF_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom (k + 1)) : massF φ ∈ Pk k := by
  rw [mem_fieldHom] at hφ
  rw [massF_apply]
  exact Submodule.sum_mem _ fun A _ => Submodule.sum_mem _ fun A' _ =>
    spinNablaUp_mem ((mem_homogeneousSubmodule _ _).mpr (hφ A A')) A A'

theorem massG_mem {k : ℕ} {f : MvPolynomial (Fin 4) ℂ} (hf : f ∈ Pk (k + 1)) :
    massG f ∈ fieldHom k := by
  rw [mem_fieldHom]
  intro A A'
  rw [massG_apply, ← mem_homogeneousSubmodule]
  exact spinNabla_mem hf A A'

theorem massEPlusMul_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom k) :
    massEPlusMul φ ∈ fieldHom (k + 1) := by
  rw [mem_fieldHom] at hφ ⊢
  intro A A'
  rw [massEPlusMul_apply, ← mem_homogeneousSubmodule]
  exact Submodule.sum_mem _ fun B _ =>
    spinXL_mul_mem ((mem_homogeneousSubmodule _ _).mpr (hφ B A)) B A'

theorem massEMinusMul_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom k) :
    massEMinusMul φ ∈ fieldHom (k + 1) := by
  rw [mem_fieldHom] at hφ ⊢
  intro A A'
  rw [massEMinusMul_apply, ← mem_homogeneousSubmodule]
  exact Submodule.sum_mem _ fun B _ =>
    spinXR_mul_mem ((mem_homogeneousSubmodule _ _).mpr (hφ B A')) A B

theorem massDPlusMulRaw_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom k) :
    massDPlusMulRaw φ ∈ fieldHom (k + 1) := by
  rw [mem_fieldHom] at hφ ⊢
  intro A B
  rw [massDPlusMulRaw_apply, ← mem_homogeneousSubmodule]
  exact Submodule.sum_mem _ fun A' _ => Submodule.add_mem _
    (spinXR_mul_mem ((mem_homogeneousSubmodule _ _).mpr (hφ A A')) B A')
    (spinXR_mul_mem ((mem_homogeneousSubmodule _ _).mpr (hφ B A')) A A')

theorem massDMinusMulRaw_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom k) :
    massDMinusMulRaw φ ∈ fieldHom (k + 1) := by
  rw [mem_fieldHom] at hφ ⊢
  intro A' B'
  rw [massDMinusMulRaw_apply, ← mem_homogeneousSubmodule]
  exact Submodule.sum_mem _ fun A _ => Submodule.add_mem _
    (spinXL_mul_mem ((mem_homogeneousSubmodule _ _).mpr (hφ A A')) A B')
    (spinXL_mul_mem ((mem_homogeneousSubmodule _ _).mpr (hφ A B')) A A')

theorem massFMul_mem {k : ℕ} {f : MvPolynomial (Fin 4) ℂ} (hf : f ∈ Pk k) :
    massFMul f ∈ fieldHom (k + 1) := by
  rw [mem_fieldHom]
  intro A A'
  rw [massFMul_apply, ← mem_homogeneousSubmodule]
  exact spinX_mul_mem hf A A'

theorem massGMul_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom k) :
    massGMul φ ∈ Pk (k + 1) := by
  rw [mem_fieldHom] at hφ
  rw [massGMul_apply]
  exact Submodule.sum_mem _ fun A _ => Submodule.sum_mem _ fun A' _ =>
    spinXUp_mul_mem ((mem_homogeneousSubmodule _ _).mpr (hφ A A')) A A'

theorem fieldRadiusSq_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom k) :
    fieldRadiusSq φ ∈ fieldHom (k + 2) := by
  rw [mem_fieldHom] at hφ ⊢
  intro A B
  rw [fieldRadiusSq_apply, ← mem_homogeneousSubmodule]
  exact polyRadiusSq_mul_mem ((mem_homogeneousSubmodule _ _).mpr (hφ A B))

theorem fieldLap_mem {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom (k + 2)) :
    fieldLap φ ∈ fieldHom k := by
  rw [mem_fieldHom] at hφ ⊢
  intro A B
  rw [fieldLap_apply, ← mem_homogeneousSubmodule]
  exact polyLaplacian_mem ((mem_homogeneousSubmodule _ _).mpr (hφ A B))

end Degree

theorem massEPlusRaw_mem_symField (φ : SpinField) : massEPlusRaw φ ∈ symField := fun A B => by
  simp only [massEPlusRaw_apply]
  exact Finset.sum_congr rfl fun _ _ => add_comm _ _

theorem massEMinusRaw_mem_symField (φ : SpinField) : massEMinusRaw φ ∈ symField := fun A B => by
  simp only [massEMinusRaw_apply]
  exact Finset.sum_congr rfl fun _ _ => add_comm _ _

theorem massEPlus_mem_symField (φ : SpinField) : massEPlus φ ∈ symField :=
  symField.smul_mem _ (massEPlusRaw_mem_symField φ)

theorem massEMinus_mem_symField (φ : SpinField) : massEMinus φ ∈ symField :=
  symField.smul_mem _ (massEMinusRaw_mem_symField φ)

theorem massDPlusMulRaw_mem_symField (φ : SpinField) : massDPlusMulRaw φ ∈ symField :=
  fun A B => by
    simp only [massDPlusMulRaw_apply]
    exact Finset.sum_congr rfl fun _ _ => add_comm _ _

theorem massDMinusMulRaw_mem_symField (φ : SpinField) : massDMinusMulRaw φ ∈ symField :=
  fun A B => by
    simp only [massDMinusMulRaw_apply]
    exact Finset.sum_congr rfl fun _ _ => add_comm _ _

theorem dualDPlus_mem_symField (φ : SpinField) : dualDPlus φ ∈ symField :=
  symField.smul_mem _ (massDPlusMulRaw_mem_symField φ)

theorem dualDMinus_mem_symField (φ : SpinField) : dualDMinus φ ∈ symField :=
  symField.smul_mem _ (massDMinusMulRaw_mem_symField φ)

theorem fieldRadiusSq_mem_symField {φ : SpinField} (hφ : φ ∈ symField) :
    fieldRadiusSq φ ∈ symField := fun A B => by simp [hφ A B]

theorem fieldLap_mem_symField {φ : SpinField} (hφ : φ ∈ symField) :
    fieldLap φ ∈ symField := fun A B => by simp [hφ A B]

end ClassicalAnalysis
