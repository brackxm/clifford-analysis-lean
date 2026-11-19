/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsComponents
public import CliffordAnalysis.Smooth.Position

/-!
# Smooth `Cl_{0,m}`-valued differential forms on `ℝ^m`

[DSS92, IV.2, Definition 2.2 and Lemma 2.3, p. 369]: the forms of `SpinorFormsDifferential.lean`
with smooth `Cl_{0,m}`-valued coefficient functions, `w : Finset (Fin m) → C^∞(ℝ^m; Cl_{0,m})`,
the coordinate derivatives being `smoothPartialLinear` on the Clifford module of smooth functions
(`smoothCliffordSubmodule`). The de Rham differential and the Dirac operator on these forms are
the classical ones, and the identities of §2 hold unconditionally.

* `coe_formDeriv_smoothPartialLinear` — `(d w)_B = ∑_{i ∈ B} ε(i, B ∖ {i}) ∂_i w_{B∖{i}}`, with the
  library's `smoothPartial`.
* `coe_formDirac_smoothPartialLinear` — `(∂_x w)_A = smoothDirac w_A`.
* `formDeriv_formDeriv_smoothPartialLinear` — **`d² = 0`** for smooth forms (Clairaut).
* `coe_diracContract_formDeriv_zeroForm` — `∂_x ⌟ d f = smoothDirac f` for a smooth function.
* `smoothMonogenic_iff_diracContract_formDeriv_zeroForm` — a smooth `f` is monogenic exactly when
  `∂_x ⌟ d f = 0`.
* `exists_formDiracComp_dxWedge_ne_printed` — **the printed `∂_x^{(j−1)}` of Lemma 2.6 fails**
  [DSS92, IV.2, Lemma 2.6, p. 371]: on `ℝ³`, for `p = y₁ e₁ dx₀ + y₁ e₀ dx₁`, `(∂_x ⌟)² d p = −2e₀`.

## Deviations from the source

The forms are defined on all of `ℝ^m`; the source's forms live on an open set `Ω`, which is
`SpinorFormsLocal.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

namespace CliffordAnalysis

variable {m : ℕ}

/-- The de Rham differential of a smooth form, coefficientwise through `smoothPartial`. -/
theorem coe_formDeriv_smoothPartialLinear (w : Finset (Fin m) → smoothCliffordSubmodule m)
    (B : Finset (Fin m)) :
    ((formDeriv (smoothPartialLinear m) w B : smoothCliffordSubmodule m) :
      EuclideanPoint m → EuclideanCliffordAlgebra m) =
      ∑ i ∈ B, formSign i (B.erase i) • smoothPartial i (w (B.erase i) : _ → _) := by
  simp only [formDeriv, Submodule.coe_sum, SetLike.val_smul, smoothPartialLinear_coe]

/-- **The Dirac operator on a smooth form** is `smoothDirac` on each coefficient. -/
theorem coe_formDirac_smoothPartialLinear (w : Finset (Fin m) → smoothCliffordSubmodule m)
    (A : Finset (Fin m)) :
    ((formDirac (smoothPartialLinear m) w A : smoothCliffordSubmodule m) :
      EuclideanPoint m → EuclideanCliffordAlgebra m) =
      smoothDirac (w A : EuclideanPoint m → EuclideanCliffordAlgebra m) :=
  coe_dirac_smoothPartialLinear (w A)

/-- **`d² = 0`** for smooth forms: the coordinate derivatives of smooth functions commute. -/
theorem formDeriv_formDeriv_smoothPartialLinear (w : Finset (Fin m) → smoothCliffordSubmodule m) :
    formDeriv (smoothPartialLinear m) (formDeriv (smoothPartialLinear m) w) =
      (0 : Finset (Fin m) → smoothCliffordSubmodule m) :=
  formDeriv_formDeriv _ (smoothPartialLinear_comm (n := m)) w

/-- `∂_x ⌟ d f = ∂_x f` for a smooth function `f`. -/
theorem coe_diracContract_formDeriv_zeroForm (f : smoothCliffordSubmodule m) :
    ((diracContract (formDeriv (smoothPartialLinear m) (zeroForm f)) ∅ :
        smoothCliffordSubmodule m) : EuclideanPoint m → EuclideanCliffordAlgebra m) =
      smoothDirac (f : EuclideanPoint m → EuclideanCliffordAlgebra m) := by
  rw [diracContract_formDeriv_zeroForm]
  exact coe_dirac_smoothPartialLinear f

/-- A smooth function is monogenic exactly when `∂_x ⌟ d f = 0`. -/
theorem smoothMonogenic_iff_diracContract_formDeriv_zeroForm (f : smoothCliffordSubmodule m) :
    SmoothMonogenic (f : EuclideanPoint m → EuclideanCliffordAlgebra m) ↔
      diracContract (formDeriv (smoothPartialLinear m) (zeroForm f)) ∅ = 0 := by
  rw [← Subtype.coe_inj, coe_diracContract_formDeriv_zeroForm]
  exact ⟨fun h => h.2, fun h => ⟨f.2, h⟩⟩

/-! ### The printed coefficient of Lemma 2.6 -/

section Lemma26

local notation "𝔢₃" i:max => CliffordAlgebra.ι (euclideanQuadraticForm 3) (standardBasisVector i)

/-- The linear coefficients of the witness `p = y₁ e₁ dx₀ + y₁ e₀ dx₁` on `ℝ³`. -/
def primitiveFormWitnessLinear (A : Finset (Fin 3)) : EuclideanPoint 3 →ₗ[ℝ]
    EuclideanCliffordAlgebra 3 :=
  if A = {0} then (LinearMap.proj 1).smulRight (𝔢₃ 1)
  else if A = {1} then (LinearMap.proj 1).smulRight (𝔢₃ 0) else 0

@[deprecated (since := "2026-11-18")] alias lemma26WitnessLinear := primitiveFormWitnessLinear

/-- **The witness** `p = y₁ e₁ dx₀ + y₁ e₀ dx₁`, a primitive `1`-form on `ℝ³` with
`d p = −e₁ dx₀ ∧ dx₁` (coordinates indexed from `0`). -/
def primitiveFormWitness (A : Finset (Fin 3)) : smoothCliffordSubmodule 3 :=
  ⟨fun y => primitiveFormWitnessLinear A y, contDiff_cliffordCoordinates_linearMap _⟩

@[deprecated (since := "2026-11-18")] alias lemma26Witness := primitiveFormWitness

theorem isPrimitiveForm_primitiveFormWitness : IsPrimitiveForm 1 primitiveFormWitness := by
  refine ⟨fun A hA => ?_, ?_⟩
  · have h0 : A ≠ {0} := by rintro rfl; simp at hA
    have h1 : A ≠ {1} := by rintro rfl; simp at hA
    refine Subtype.ext (funext fun y => ?_)
    simp [primitiveFormWitness, primitiveFormWitnessLinear, h0, h1]
  · funext A
    refine Subtype.ext (funext fun y => ?_)
    have hanti := ι_standardBasisVector_mul_comm (n := 3) (k := 0) (l := 1) (by decide)
    simp only [diracContract, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, primitiveFormWitness, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
    fin_cases A <;> simp (config := {decide := true}) [primitiveFormWitnessLinear, formSign,
      Fin.sum_univ_three, hanti]

@[deprecated (since := "2026-11-18")] alias isPrimitiveForm_lemma26Witness :=
  isPrimitiveForm_primitiveFormWitness

theorem diracContract_diracContract_formDeriv_primitiveFormWitness_ne_zero :
    diracContract (diracContract (formDeriv (smoothPartialLinear 3) primitiveFormWitness)) ≠ 0 := by
  intro hz
  have h := congrArg (fun w => ((w ∅ : smoothCliffordSubmodule 3) :
    EuclideanPoint 3 → EuclideanCliffordAlgebra 3) 0) hz
  simp only [diracContract, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply,
    coe_formDeriv_smoothPartialLinear, primitiveFormWitness, smoothPartial_linearMap] at h
  have s0 : standardBasisVector (0 : Fin 3) 1 = 0 := by simp [standardBasisVector]
  have s1 : standardBasisVector (1 : Fin 3) 1 = 1 := by simp [standardBasisVector]
  have s2 : standardBasisVector (2 : Fin 3) 1 = 0 := by simp [standardBasisVector]
  have key : 𝔢₃ 1 * (𝔢₃ 0 * 𝔢₃ 1) = 𝔢₃ 0 := by
    rw [← mul_assoc, ι_standardBasisVector_mul_comm (by decide), neg_mul, mul_assoc,
      gen_mul_gen_self, mul_neg_one, neg_neg]
  simp (config := {decide := true}) [primitiveFormWitnessLinear, formSign, Fin.sum_univ_three,
    s0, s1, s2, key] at h
  have h2 : (1 : EuclideanCliffordAlgebra 3) + 1 = 0 := by
    have := congrArg (𝔢₃ 0 * ·) h
    simpa [mul_add, gen_mul_gen_self] using this
  apply euclideanClifford_one_ne_zero (n := 3)
  calc (1 : EuclideanCliffordAlgebra 3) =
        ((1 / 2 : ℝ) + 1 / 2) • (1 : EuclideanCliffordAlgebra 3) := by norm_num
    _ = (1 / 2 : ℝ) • ((1 : EuclideanCliffordAlgebra 3) + 1) := by rw [add_smul, smul_add]
    _ = 0 := by rw [h2, smul_zero]

@[deprecated (since := "2026-11-18")]
alias diracContract_diracContract_formDeriv_lemma26Witness_ne_zero :=
  diracContract_diracContract_formDeriv_primitiveFormWitness_ne_zero

/-- **The printed `∂_x^{(j−1)}` of Lemma 2.6 fails** [DSS92, IV.2, Lemma 2.6, p. 371]: for smooth
forms on `ℝ³`, `j = 1`, `k = 2`, `w = dx ∧ p` with the primitive `p = y₁ e₁ dx₀ + y₁ e₀ dx₁`,
`∂_x^{(0)} w ≠ (−1)^{k−j}(j − 1 + k − m)(dx)^{k−j−1} ∧ d^{(0)} p`; the coefficient is
`2(j − 1 + k − m)` (`formDiracComp_dxWedge_iterate`). -/
theorem exists_formDiracComp_dxWedge_ne_printed :
    ∃ p : Finset (Fin 3) → smoothCliffordSubmodule 3, IsPrimitiveForm 1 p ∧
      formDiracComp (smoothPartialLinear 3) 2 (1 - 1) (dxWedge^[2 - 1] p) ≠
        ((-1 : ℤ) ^ (2 - 1) * ((1 : ℤ) - 1 + 2 - 3)) •
          dxWedge^[2 - 1 - 1] (formDerivComp (smoothPartialLinear 3) 1 (1 - 1) p) :=
  ⟨primitiveFormWitness, isPrimitiveForm_primitiveFormWitness, by
    simpa using formDiracComp_dxWedge_ne_printed (smoothPartialLinear 3) le_rfl
      isPrimitiveForm_primitiveFormWitness (by norm_num)
      diracContract_diracContract_formDeriv_primitiveFormWitness_ne_zero⟩

end Lemma26

end CliffordAnalysis
