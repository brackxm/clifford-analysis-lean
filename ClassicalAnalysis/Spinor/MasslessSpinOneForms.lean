/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Spinor.MasslessSpinOne

/-!
# Spin-1 fields as differential forms

[BDeSKS18, §2.2, p. 4, and §3.2, Lemma 3.1, p. 5].  A 1-form on `ℝ⁴` (with complex values) is
`α : Fin 4 → ℂ`, a 2-form an antisymmetric `ω : Fin 4 → Fin 4 → ℂ` (`twoForm`), the Hodge star
`(*ω)_{ab} = ½ε_{abcd}ω_{cd}` for the orientation `ε_{0123} = 1` (`hodgeStar`), and
`Λ²₊`, `Λ²₋` the selfdual and anti-selfdual forms (`selfDualForm`, `antiSelfDualForm`).  The
identifications of the paper are

* `S_{AA'} ≅ Λ¹`: `ψ_{AA'} ↦ α_a = σ^{AA'}_aψ_{AA'}` (`spinToOneForm`), `σ^{AA'}_a` the coefficient
  of `vₐ` in `x^{AA'}`;
* `S_{(AB)} ≅ Λ²₊`: `φ_{AB} ↦ ω_{ab} = σ^{AA'}_aσ^{BB'}_bφ_{AB}ε_{A'B'}` (`spinToTwoFormPlus`),
  the 2-form of `φ_{AB}ε_{A'B'}`;
* `S_{(A'B')} ≅ Λ²₋`: `φ_{A'B'} ↦ σ^{AA'}_aσ^{BB'}_bφ_{A'B'}ε_{AB}` (`spinToTwoFormMinus`).

## Main results

* `bijective_spinToOneForm`, `spinToTwoFormPlus_mem_selfDualForm`,
  `spinToTwoFormPlus_bijOn`, `spinToTwoFormMinus_bijOn`: Lemma 3.1 on values, so that
  `C^∞(ℝ⁴, S_{(AB)}) ≅ E²₊`, `C^∞(ℝ⁴, S_{(A'B')}) ≅ E²₋`, `C^∞(ℝ⁴, S_{AA'}) ≅ E¹`;
* `isCompl_selfDualForm`: `Λ²(E_c) = Λ²₊ ⊕ Λ²₋` (§2.2);
* the operators as differentials, on polynomial fields: `oneFormField_massG` (`G = d`),
  `massF_eq_div` (`F = −d*`, `d*α = −∑ₐ∂ₐαₐ`), `oneFormField_massDPlus`,
  `oneFormField_massDMinus` (`D^± = −d*` on `Λ²_±`, `(d*ω)_b = −∑ₐ∂ₐω_{ab}`) and
  `exteriorDerivative_oneFormField` (`dα = −(E⁺ψ + E⁻ψ)` as a 2-form: `E^±` is minus the
  projection of `d` onto `Λ²_±`).
-/

@[expose] public section

noncomputable section

open MvPolynomial Complex

namespace ClassicalAnalysis

theorem spinCoordScale_pow_four : spinCoordScale ^ 4 = 1 / 4 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, spinCoordScale_sq]; norm_num

theorem spinCoordScale_pow_three : spinCoordScale ^ 3 = spinCoordScale / 2 := by
  rw [pow_succ, spinCoordScale_sq]; ring

/-- The scalar checks: `σ` to numbers, then `ring` with `(1/√2)² = ½`. -/
syntax (name := spinScalarTac) "spin_scalar" : tactic
macro_rules
  | `(tactic| spin_scalar) => `(tactic| (simp [spinCoord, conj_spinCoordScale] <;> (try ring_nf) <;>
    (try simp [spinCoordScale_sq, spinCoordScale_pow_four, spinCoordScale_pow_three]) <;> (try ring_nf)))

/-! ### Forms on values -/

/-- The Hodge star `(*ω)_{ab} = ½ε_{abcd}ω_{cd}` on antisymmetric `ω`, `ε_{0123} = 1`. -/
def hodgeStar (ω : Fin 4 → Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![0, ω 2 3, ω 3 1, ω 1 2], ![-ω 2 3, 0, ω 0 3, ω 2 0], ![-ω 3 1, -ω 0 3, 0, ω 0 1],
    ![-ω 1 2, -ω 2 0, -ω 0 1, 0]]

/-- The 2-forms: antisymmetric `ω_{ab}`. -/
def twoForm : Submodule ℂ (Fin 4 → Fin 4 → ℂ) where
  carrier := {ω | ∀ a b, ω b a = -ω a b}
  add_mem' ha hb a b := by simp only [Pi.add_apply, ha a b, hb a b]; ring
  zero_mem' _ _ := by simp
  smul_mem' c ω hω a b := by simp [hω a b]

/-- The Hodge star as a linear map. -/
def hodgeStarL : (Fin 4 → Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → Fin 4 → ℂ) where
  toFun := hodgeStar
  map_add' ω χ := by funext a b; fin_cases a <;> fin_cases b <;> simp [hodgeStar] <;> ring
  map_smul' c ω := by funext a b; fin_cases a <;> fin_cases b <;> simp [hodgeStar]

/-- `Λ²₊`: the selfdual 2-forms. -/
def selfDualForm : Submodule ℂ (Fin 4 → Fin 4 → ℂ) :=
  twoForm ⊓ LinearMap.ker (hodgeStarL - LinearMap.id)

/-- `Λ²₋`: the anti-selfdual 2-forms. -/
def antiSelfDualForm : Submodule ℂ (Fin 4 → Fin 4 → ℂ) :=
  twoForm ⊓ LinearMap.ker (hodgeStarL + LinearMap.id)

theorem mem_selfDualForm {ω : Fin 4 → Fin 4 → ℂ} :
    ω ∈ selfDualForm ↔ ω ∈ twoForm ∧ hodgeStar ω = ω := by
  simp [selfDualForm, hodgeStarL, sub_eq_zero]

theorem mem_antiSelfDualForm {ω : Fin 4 → Fin 4 → ℂ} :
    ω ∈ antiSelfDualForm ↔ ω ∈ twoForm ∧ hodgeStar ω = -ω := by
  simp [antiSelfDualForm, hodgeStarL, add_eq_zero_iff_eq_neg]

/-- `S_{AA'} → Λ¹`: `α_a = σ^{AA'}_aψ_{AA'}`. -/
def spinToOneForm : (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun ψ a := ∑ A, ∑ A', starRingEnd ℂ (spinCoord A A' a) * ψ A A'
  map_add' ψ χ := by funext a; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by funext a; simp [Fin.sum_univ_two]; ring

/-- `Λ¹ → S_{AA'}`: `ψ_{AA'} = σ_{AA'}^aα_a`. -/
def oneFormToSpin : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → Fin 2 → ℂ) where
  toFun α A A' := ∑ a, spinCoord A A' a * α a
  map_add' α β := by funext A A'; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c α := by funext A A'; simp [Fin.sum_univ_four]; ring

theorem oneFormToSpin_spinToOneForm (ψ : Fin 2 → Fin 2 → ℂ) :
    oneFormToSpin (spinToOneForm ψ) = ψ := by
  funext A A'
  fin_cases A <;> fin_cases A' <;>
    simp [oneFormToSpin, spinToOneForm, Fin.sum_univ_four, Fin.sum_univ_two] <;> spin_scalar

theorem spinToOneForm_oneFormToSpin (α : Fin 4 → ℂ) :
    spinToOneForm (oneFormToSpin α) = α := by
  funext a
  fin_cases a <;>
    simp [oneFormToSpin, spinToOneForm, Fin.sum_univ_four, Fin.sum_univ_two] <;> spin_scalar

/-- **Lemma 3.1**, `S_{AA'} ≅ Λ¹`: the identification is bijective. -/
theorem bijective_spinToOneForm : Function.Bijective spinToOneForm :=
  ⟨Function.LeftInverse.injective oneFormToSpin_spinToOneForm,
    Function.RightInverse.surjective spinToOneForm_oneFormToSpin⟩

/-- `S_{(AB)} → Λ²₊`: `ω_{ab} = σ^{AA'}_aσ^{BB'}_bφ_{AB}ε_{A'B'}`. -/
def spinToTwoFormPlus : (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 → Fin 4 → ℂ) where
  toFun φ a b := ∑ A, ∑ A', ∑ B, ∑ B', starRingEnd ℂ (spinCoord A A' a) *
    starRingEnd ℂ (spinCoord B B' b) * spinEps A' B' * φ A B
  map_add' φ χ := by funext a b; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by funext a b; simp [Fin.sum_univ_two]; ring

/-- `S_{(A'B')} → Λ²₋`: `ω_{ab} = σ^{AA'}_aσ^{BB'}_bφ_{A'B'}ε_{AB}`. -/
def spinToTwoFormMinus : (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 → Fin 4 → ℂ) where
  toFun φ a b := ∑ A, ∑ A', ∑ B, ∑ B', starRingEnd ℂ (spinCoord A A' a) *
    starRingEnd ℂ (spinCoord B B' b) * spinEps A B * φ A' B'
  map_add' φ χ := by funext a b; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by funext a b; simp [Fin.sum_univ_two]; ring

/-- The inverse: `φ_{AB} = ½σ_{AA'}^aσ_{BB'}^bω_{ab}ε^{A'B'}`. -/
def twoFormToSpinPlus : (Fin 4 → Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → Fin 2 → ℂ) where
  toFun ω A B := (1 / 2 : ℂ) * ∑ a, ∑ b, ∑ A', ∑ B',
    spinCoord A A' a * spinCoord B B' b * spinEps A' B' * ω a b
  map_add' ω χ := by funext A B; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ω := by funext A B; simp [Fin.sum_univ_two, Fin.sum_univ_four]; ring

/-- The inverse: `φ_{A'B'} = ½σ_{AA'}^aσ_{BB'}^bω_{ab}ε^{AB}`. -/
def twoFormToSpinMinus : (Fin 4 → Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → Fin 2 → ℂ) where
  toFun ω A' B' := (1 / 2 : ℂ) * ∑ a, ∑ b, ∑ A, ∑ B,
    spinCoord A A' a * spinCoord B B' b * spinEps A B * ω a b
  map_add' ω χ := by funext A B; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ω := by funext A B; simp [Fin.sum_univ_two, Fin.sum_univ_four]; ring

/-- §2.2: for symmetric `s_{AB}`, `s_{AB}ε_{A'B'}` is a selfdual 2-form. -/
theorem spinToTwoFormPlus_mem_selfDualForm {φ : Fin 2 → Fin 2 → ℂ} (hφ : φ ∈ spinSym) :
    spinToTwoFormPlus φ ∈ selfDualForm := by
  have h10 := hφ 1 0
  refine mem_selfDualForm.mpr ⟨fun a b => ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;>
      simp [spinToTwoFormPlus, Fin.sum_univ_two, h10] <;> spin_scalar
  · funext a b
    fin_cases a <;> fin_cases b <;>
      simp [hodgeStar, spinToTwoFormPlus, Fin.sum_univ_two, h10] <;> spin_scalar

/-- The primed version: for symmetric `s_{A'B'}`, `s_{A'B'}ε_{AB}` is anti-selfdual. -/
theorem spinToTwoFormMinus_mem_antiSelfDualForm {φ : Fin 2 → Fin 2 → ℂ} (hφ : φ ∈ spinSym) :
    spinToTwoFormMinus φ ∈ antiSelfDualForm := by
  have h10 := hφ 1 0
  refine mem_antiSelfDualForm.mpr ⟨fun a b => ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;>
      simp [spinToTwoFormMinus, Fin.sum_univ_two, h10] <;> spin_scalar
  · funext a b
    fin_cases a <;> fin_cases b <;>
      simp [hodgeStar, spinToTwoFormMinus, Fin.sum_univ_two, h10] <;> spin_scalar


theorem selfDual_entries {ω : Fin 4 → Fin 4 → ℂ} (hω : ω ∈ selfDualForm) :
    ω 0 0 = 0 ∧ ω 1 1 = 0 ∧ ω 2 2 = 0 ∧ ω 3 3 = 0 ∧ ω 1 0 = -ω 0 1 ∧ ω 2 0 = -ω 0 2 ∧
      ω 3 0 = -ω 0 3 ∧ ω 2 3 = ω 0 1 ∧ ω 3 2 = -ω 0 1 ∧ ω 3 1 = ω 0 2 ∧ ω 1 3 = -ω 0 2 ∧
      ω 1 2 = ω 0 3 ∧ ω 2 1 = -ω 0 3 := by
  obtain ⟨ha, hs⟩ := mem_selfDualForm.mp hω
  have d : ∀ a, ω a a = 0 := fun a => by have := ha a a; linear_combination this / 2
  have s1 := congrFun (congrFun hs 0) 1
  have s2 := congrFun (congrFun hs 0) 2
  have s3 := congrFun (congrFun hs 0) 3
  simp [hodgeStar] at s1 s2 s3
  exact ⟨d 0, d 1, d 2, d 3, ha 0 1, ha 0 2, ha 0 3, s1, by rw [ha 2 3, s1], s2,
    by rw [ha 3 1, s2], s3, by rw [ha 1 2, s3]⟩

theorem antiSelfDual_entries {ω : Fin 4 → Fin 4 → ℂ} (hω : ω ∈ antiSelfDualForm) :
    ω 0 0 = 0 ∧ ω 1 1 = 0 ∧ ω 2 2 = 0 ∧ ω 3 3 = 0 ∧ ω 1 0 = -ω 0 1 ∧ ω 2 0 = -ω 0 2 ∧
      ω 3 0 = -ω 0 3 ∧ ω 2 3 = -ω 0 1 ∧ ω 3 2 = ω 0 1 ∧ ω 3 1 = -ω 0 2 ∧ ω 1 3 = ω 0 2 ∧
      ω 1 2 = -ω 0 3 ∧ ω 2 1 = ω 0 3 := by
  obtain ⟨ha, hs⟩ := mem_antiSelfDualForm.mp hω
  have d : ∀ a, ω a a = 0 := fun a => by have := ha a a; linear_combination this / 2
  have s1 := congrFun (congrFun hs 0) 1
  have s2 := congrFun (congrFun hs 0) 2
  have s3 := congrFun (congrFun hs 0) 3
  simp [hodgeStar] at s1 s2 s3
  exact ⟨d 0, d 1, d 2, d 3, ha 0 1, ha 0 2, ha 0 3, s1, by rw [ha 2 3, s1, neg_neg], s2,
    by rw [ha 3 1, s2, neg_neg], s3, by rw [ha 1 2, s3, neg_neg]⟩

theorem twoFormToSpinPlus_spinToTwoFormPlus {φ : Fin 2 → Fin 2 → ℂ} (hφ : φ ∈ spinSym) :
    twoFormToSpinPlus (spinToTwoFormPlus φ) = φ := by
  have h10 := hφ 1 0
  funext A B
  fin_cases A <;> fin_cases B <;>
    simp [twoFormToSpinPlus, spinToTwoFormPlus, Fin.sum_univ_two, Fin.sum_univ_four, h10] <;>
    spin_scalar

theorem twoFormToSpinMinus_spinToTwoFormMinus {φ : Fin 2 → Fin 2 → ℂ} (hφ : φ ∈ spinSym) :
    twoFormToSpinMinus (spinToTwoFormMinus φ) = φ := by
  have h10 := hφ 1 0
  funext A B
  fin_cases A <;> fin_cases B <;>
    simp [twoFormToSpinMinus, spinToTwoFormMinus, Fin.sum_univ_two, Fin.sum_univ_four, h10] <;>
    spin_scalar

theorem twoFormToSpinPlus_mem_spinSym {ω : Fin 4 → Fin 4 → ℂ} (hω : ω ∈ selfDualForm) :
    twoFormToSpinPlus ω ∈ spinSym := by
  obtain ⟨e00, e11, e22, e33, e10, e20, e30, e23, e32, e31, e13, e12, e21⟩ := selfDual_entries hω
  intro A B
  fin_cases A <;> fin_cases B <;>
    simp [twoFormToSpinPlus, Fin.sum_univ_two, Fin.sum_univ_four, e00, e11, e22, e33, e10, e20,
      e30, e23, e32, e31, e13, e12, e21] <;> spin_scalar

theorem twoFormToSpinMinus_mem_spinSym {ω : Fin 4 → Fin 4 → ℂ} (hω : ω ∈ antiSelfDualForm) :
    twoFormToSpinMinus ω ∈ spinSym := by
  obtain ⟨e00, e11, e22, e33, e10, e20, e30, e23, e32, e31, e13, e12, e21⟩ :=
    antiSelfDual_entries hω
  intro A B
  fin_cases A <;> fin_cases B <;>
    simp [twoFormToSpinMinus, Fin.sum_univ_two, Fin.sum_univ_four, e00, e11, e22, e33, e10, e20,
      e30, e23, e32, e31, e13, e12, e21] <;> spin_scalar

theorem spinToTwoFormPlus_twoFormToSpinPlus {ω : Fin 4 → Fin 4 → ℂ} (hω : ω ∈ selfDualForm) :
    spinToTwoFormPlus (twoFormToSpinPlus ω) = ω := by
  obtain ⟨e00, e11, e22, e33, e10, e20, e30, e23, e32, e31, e13, e12, e21⟩ := selfDual_entries hω
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [twoFormToSpinPlus, spinToTwoFormPlus, Fin.sum_univ_two, Fin.sum_univ_four, e00, e11,
      e22, e33, e10, e20, e30, e23, e32, e31, e13, e12, e21] <;> spin_scalar

theorem spinToTwoFormMinus_twoFormToSpinMinus {ω : Fin 4 → Fin 4 → ℂ}
    (hω : ω ∈ antiSelfDualForm) : spinToTwoFormMinus (twoFormToSpinMinus ω) = ω := by
  obtain ⟨e00, e11, e22, e33, e10, e20, e30, e23, e32, e31, e13, e12, e21⟩ :=
    antiSelfDual_entries hω
  funext a b
  fin_cases a <;> fin_cases b <;>
    simp [twoFormToSpinMinus, spinToTwoFormMinus, Fin.sum_univ_two, Fin.sum_univ_four, e00, e11,
      e22, e33, e10, e20, e30, e23, e32, e31, e13, e12, e21] <;> spin_scalar

/-- **Lemma 3.1**, `S_{(AB)} ≅ Λ²₊`: the identification maps the symmetric spinors bijectively
onto the selfdual 2-forms. -/
theorem spinToTwoFormPlus_bijOn :
    Set.BijOn spinToTwoFormPlus (spinSym : Set (Fin 2 → Fin 2 → ℂ)) selfDualForm :=
  ⟨fun _ hφ => spinToTwoFormPlus_mem_selfDualForm hφ,
    fun φ hφ χ hχ h => by
      rw [← twoFormToSpinPlus_spinToTwoFormPlus hφ, ← twoFormToSpinPlus_spinToTwoFormPlus hχ, h],
    fun ω hω => ⟨_, twoFormToSpinPlus_mem_spinSym hω, spinToTwoFormPlus_twoFormToSpinPlus hω⟩⟩

/-- **Lemma 3.1**, `S_{(A'B')} ≅ Λ²₋`. -/
theorem spinToTwoFormMinus_bijOn :
    Set.BijOn spinToTwoFormMinus (spinSym : Set (Fin 2 → Fin 2 → ℂ)) antiSelfDualForm :=
  ⟨fun _ hφ => spinToTwoFormMinus_mem_antiSelfDualForm hφ,
    fun φ hφ χ hχ h => by
      rw [← twoFormToSpinMinus_spinToTwoFormMinus hφ, ← twoFormToSpinMinus_spinToTwoFormMinus hχ,
        h],
    fun ω hω => ⟨_, twoFormToSpinMinus_mem_spinSym hω, spinToTwoFormMinus_twoFormToSpinMinus hω⟩⟩

theorem hodgeStar_mem_twoForm (ω : Fin 4 → Fin 4 → ℂ) : hodgeStar ω ∈ twoForm := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp only [hodgeStar, Matrix.cons_val, Fin.isValue,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, neg_neg, neg_zero]

theorem hodgeStar_hodgeStar {ω : Fin 4 → Fin 4 → ℂ} (hω : ω ∈ twoForm) :
    hodgeStar (hodgeStar ω) = ω := by
  have d : ∀ a, ω a a = 0 := fun a => by have := hω a a; linear_combination this / 2
  funext a b
  fin_cases a <;> fin_cases b <;> simp only [hodgeStar, Matrix.cons_val, Fin.isValue,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hω 0 1, hω 0 2, hω 0 3, hω 1 2, hω 1 3, hω 2 3,
    d 0, d 1, d 2, d 3] <;> ring

/-- §2.2: `Λ²(E_c) = Λ²₊(E_c) ⊕ Λ²₋(E_c)`. -/
theorem selfDualForm_sup_antiSelfDualForm :
    selfDualForm ⊔ antiSelfDualForm = twoForm ∧ selfDualForm ⊓ antiSelfDualForm = ⊥ := by
  constructor
  · apply le_antisymm (sup_le inf_le_left inf_le_left)
    intro ω hω
    have hs : (1 / 2 : ℂ) • (ω + hodgeStar ω) ∈ selfDualForm := by
      refine mem_selfDualForm.mpr ⟨twoForm.smul_mem _ (twoForm.add_mem hω
        (hodgeStar_mem_twoForm ω)), ?_⟩
      have := hodgeStarL.map_smul (1 / 2 : ℂ) (ω + hodgeStar ω)
      rw [hodgeStarL.map_add] at this
      simp only [hodgeStarL, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [this, hodgeStar_hodgeStar hω, add_comm]
    have ha : (1 / 2 : ℂ) • (ω - hodgeStar ω) ∈ antiSelfDualForm := by
      refine mem_antiSelfDualForm.mpr ⟨twoForm.smul_mem _ (twoForm.sub_mem hω
        (hodgeStar_mem_twoForm ω)), ?_⟩
      have := hodgeStarL.map_smul (1 / 2 : ℂ) (ω - hodgeStar ω)
      rw [hodgeStarL.map_sub] at this
      simp only [hodgeStarL, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [this, hodgeStar_hodgeStar hω, ← smul_neg, neg_sub]
    have : ω = (1 / 2 : ℂ) • (ω + hodgeStar ω) + (1 / 2 : ℂ) • (ω - hodgeStar ω) := by
      rw [← smul_add]; funext a b; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
        smul_eq_mul]; ring
    rw [this]
    exact Submodule.add_mem_sup hs ha
  · rw [eq_bot_iff]
    rintro ω ⟨h1, h2⟩
    obtain ⟨-, hs⟩ := mem_selfDualForm.mp h1
    obtain ⟨-, ha⟩ := mem_antiSelfDualForm.mp h2
    rw [Submodule.mem_bot]
    have : ω = -ω := hs.symm.trans ha
    funext a b
    have := congrFun (congrFun this a) b
    simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
    linear_combination this / 2

/-! ### The operators as differentials -/

/-- The 1-form of a field `ψ_{AA'}`: `αₐ = σ^{AA'}_aψ_{AA'}`. -/
def oneFormField (ψ : SpinField) : Fin 4 → MvPolynomial (Fin 4) ℂ :=
  fun a => ∑ A, ∑ A', starRingEnd ℂ (spinCoord A A' a) • ψ A A'

/-- The selfdual 2-form of a field `φ_{AB}`: `σ^{AA'}_aσ^{BB'}_bφ_{AB}ε_{A'B'}`. -/
def twoFormFieldPlus (φ : SpinField) : Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ :=
  fun a b => ∑ A, ∑ A', ∑ B, ∑ B',
    (starRingEnd ℂ (spinCoord A A' a) * starRingEnd ℂ (spinCoord B B' b) * spinEps A' B') • φ A B

/-- The anti-selfdual 2-form of a field `φ_{A'B'}`: `σ^{AA'}_aσ^{BB'}_bφ_{A'B'}ε_{AB}`. -/
def twoFormFieldMinus (φ : SpinField) : Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℂ :=
  fun a b => ∑ A, ∑ A', ∑ B, ∑ B',
    (starRingEnd ℂ (spinCoord A A' a) * starRingEnd ℂ (spinCoord B B' b) * spinEps A B) • φ A' B'

/-- Expanding the operators to partial derivatives of components. -/
syntax (name := spinPderivTac) "spin_pderiv" : tactic
macro_rules
  | `(tactic| spin_pderiv) => `(tactic| simp only [oneFormField, twoFormFieldPlus,
    twoFormFieldMinus, massDPlus_apply, massDMinus_apply, massEPlusRaw_apply, massEMinusRaw_apply,
    massG_apply, massF_apply, massEPlus, massEMinus, LinearMap.smul_apply, Pi.smul_apply,
    spinNablaL_apply, spinNablaR_apply, spinNabla, spinNablaUp, linNabla_apply, map_sum,
    map_smul, Derivation.map_smul, map_add, smul_add, Finset.smul_sum, smul_smul,
    Fin.sum_univ_two, Fin.sum_univ_four, Fin.isValue, neg_add, map_neg, smul_neg, neg_smul,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk])

/-- `G` is the de Rham differential: `(Gf)_{AA'}` is the 1-form `df`. -/
theorem oneFormField_massG (f : MvPolynomial (Fin 4) ℂ) :
    oneFormField (massG f) = fun a => pderiv a f := by
  funext a
  fin_cases a <;> spin_pderiv <;> match_scalars <;> spin_scalar

/-- `F` is the divergence, `Fψ = ∑ₐ∂ₐαₐ = −d*α` for the 1-form `α` of `ψ`. -/
theorem massF_eq_div (ψ : SpinField) : massF ψ = ∑ a, pderiv a (oneFormField ψ a) := by
  spin_pderiv
  match_scalars <;> spin_scalar

/-- `D⁺` is the codifferential on selfdual 2-forms: the 1-form of `D⁺φ` is
`∑ₐ∂ₐω_{ab} = −(d*ω)_b`, `ω` the selfdual 2-form of `φ`. -/
theorem oneFormField_massDPlus {φ : SpinField} (hφ : φ ∈ symField) (b : Fin 4) :
    oneFormField (massDPlus φ) b = ∑ a, pderiv a (twoFormFieldPlus φ a b) := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  fin_cases b <;> spin_pderiv <;> simp only [h10] <;> match_scalars <;> spin_scalar

/-- `D⁻` is the codifferential on anti-selfdual 2-forms. -/
theorem oneFormField_massDMinus {φ : SpinField} (hφ : φ ∈ symField) (b : Fin 4) :
    oneFormField (massDMinus φ) b = ∑ a, pderiv a (twoFormFieldMinus φ a b) := by
  have h10 : φ 1 0 = φ 0 1 := hφ 1 0
  fin_cases b <;> spin_pderiv <;> simp only [h10] <;> match_scalars <;> spin_scalar

/-- The spinor form of `d`, unnormalized: `2(∇_{AA'}ψ_{BB'} − ∇_{BB'}ψ_{AA'}) =
−(2E⁺ψ)_{AB}ε_{A'B'} − (2E⁻ψ)_{A'B'}ε_{AB}`. -/
theorem spinNabla_antisymm_raw (ψ : SpinField) (A A' B B' : Fin 2) :
    (2 : ℂ) • (spinNabla A A' (ψ B B') - spinNabla B B' (ψ A A')) =
      -(spinEps A' B' • massEPlusRaw ψ A B + spinEps A B • massEMinusRaw ψ A' B') := by
  fin_cases A <;> fin_cases A' <;> fin_cases B <;> fin_cases B' <;> spin_unfold <;> spin_norm <;>
    spin_close

/-- The spinor form of `d`: `∇_{AA'}ψ_{BB'} − ∇_{BB'}ψ_{AA'} = −(E⁺ψ)_{AB}ε_{A'B'} −
(E⁻ψ)_{A'B'}ε_{AB}`. -/
theorem spinNabla_antisymm (ψ : SpinField) (A A' B B' : Fin 2) :
    spinNabla A A' (ψ B B') - spinNabla B B' (ψ A A') =
      -(spinEps A' B' • massEPlus ψ A B + spinEps A B • massEMinus ψ A' B') := by
  have h := spinNabla_antisymm_raw ψ A A' B B'
  simp only [massEPlus, massEMinus, LinearMap.smul_apply, Pi.smul_apply]
  linear_combination (norm := module) (1 / 2 : ℂ) • h

/-- `∂ₐ = σ^{AA'}_a∇_{AA'}`. -/
theorem pderiv_eq_sum_spinNabla (a : Fin 4) (p : MvPolynomial (Fin 4) ℂ) :
    pderiv a p = ∑ A, ∑ A', starRingEnd ℂ (spinCoord A A' a) • spinNabla A A' p := by
  simp only [spinNabla, linNabla_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_congr rfl fun A _ => Finset.sum_comm, Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_conj_mul_spinCoord, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem pderiv_oneFormField (ψ : SpinField) (a b : Fin 4) :
    pderiv a (oneFormField ψ b) = ∑ A, ∑ A', ∑ B, ∑ B',
      (starRingEnd ℂ (spinCoord A A' a) * starRingEnd ℂ (spinCoord B B' b)) •
        spinNabla A A' (ψ B B') := by
  simp only [oneFormField, map_sum, Derivation.map_smul]
  simp only [pderiv_eq_sum_spinNabla a, Finset.smul_sum, smul_smul]
  rw [Finset.sum_congr rfl fun B _ => Finset.sum_comm, Finset.sum_comm,
    Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => Finset.sum_comm,
    Finset.sum_congr rfl fun A _ => Finset.sum_comm]
  simp only [mul_comm]

/-- `E^±` are minus the selfdual and anti-selfdual parts of `d`: for the 1-form `α` of `ψ`,
`∂ₐα_b − ∂_bαₐ = −(ω⁺_{ab} + ω⁻_{ab})`, `ω^±` the 2-forms of `E^±ψ`. -/
theorem exteriorDerivative_oneFormField (ψ : SpinField) (a b : Fin 4) :
    pderiv a (oneFormField ψ b) - pderiv b (oneFormField ψ a) =
      -(twoFormFieldPlus (massEPlus ψ) a b + twoFormFieldMinus (massEMinus ψ) a b) := by
  have e2 : pderiv b (oneFormField ψ a) = ∑ A, ∑ A', ∑ B, ∑ B',
      (starRingEnd ℂ (spinCoord A A' a) * starRingEnd ℂ (spinCoord B B' b)) •
        spinNabla B B' (ψ A A') := by
    rw [pderiv_oneFormField, sum_sum_sum_sum_comm]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun A' _ =>
      Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun B' _ => by rw [mul_comm]
  rw [pderiv_oneFormField, e2]
  simp only [← Finset.sum_sub_distrib, ← smul_sub, spinNabla_antisymm, twoFormFieldPlus,
    twoFormFieldMinus, smul_neg, smul_add, smul_smul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, neg_add]

end ClassicalAnalysis
