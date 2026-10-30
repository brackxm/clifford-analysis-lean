/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.SpinorForms.SpinorFormsResidue
public import CliffordAnalysis.Spherical.SpinorFormsCauchySmooth
public import CliffordAnalysis.Smooth.Position

/-!
# In the middle degree the Cauchy theorem needs `M̃`

[DSS92, IV.5, Theorem 5.1 (ii), p. 380] pairs, for `m` even, `M^k_r` with `M̃^{m−k−1}_l` (or
`M̃` with `M`); [DSS92, IV.6.2, Theorem 6.2.3, p. 385] prints `ν ∈ M^{m−k−1}_l` with `μ ∈ M^k_r`,
both with the forms `M`. In the middle degree that pairing fails. For `m = 2`, `k = 0`:

* `μ = y₀ + y₁ e₀e₁` is right monogenic, `μ ∂_x = e₀ + e₀e₁e₁ = 0`, so `μ ∈ M⁰_r`
  (`isRightMonogenicForm_middleWitnessRight`);
* `ν = dx₀ + e₁e₀ dx₁` is primitive, `∂_x ⌟ ν = e₀ + e₁e₁e₀ = 0`, and closed, so `ν ∈ M¹_l` for the
  splitting (3.3) of the middle degree, the forms `M` (`isMonogenicForm_middleWitnessLeft`);
* but `d(μ ∧ ν) = (∂₀(μ e₁e₀) − ∂₁ μ) dx₀ ∧ dx₁ = (e₁e₀ − e₀e₁) dx₀ ∧ dx₁ = 2e₁e₀ dx₀ ∧ dx₁ ≠ 0`
  (`formDeriv_smoothFormWedge_middleWitness_ne_zero`).

So `μ ∧ ν` is not closed, and Theorem 6.2.3 as printed fails for `m = 2`, `k = 0` with no singular
set; with `ν ∈ M̃¹_l` it is `formSphereIntegral_formWedgeFun_eq_sum`. Coordinates are indexed from
`0`.

The same `μ` refutes the opening sentence of [DSS92, IV.5, p. 380], which makes `f dσ g` closed
for `f` left and `g` right monogenic: with `f = 1`, `d(dσ μ) = (∂_x μ) dx₀ ∧ dx₁ = 2e₀ dx₀ ∧ dx₁`
(`exists_formDerivTop_mul_dsigmaForm_ne_zero`); [DSS92, II.0.2.1, Corollary 1, p. 145] has `g dσ f`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CliffordAnalysis

namespace Examples

local notation "e₀" => CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector (0 : Fin 2))
local notation "e₁" => CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector (1 : Fin 2))

/-- The linear map `y ↦ y₀ + y₁ e₀e₁`. -/
def middleWitnessLinear : EuclideanPoint 2 →ₗ[ℝ] EuclideanCliffordAlgebra 2 :=
  (LinearMap.proj 0).smulRight 1 + (LinearMap.proj 1).smulRight (e₀ * e₁)

theorem middleWitnessLinear_apply (y : EuclideanPoint 2) :
    middleWitnessLinear y = y 0 • (1 : EuclideanCliffordAlgebra 2) + y 1 • (e₀ * e₁) := by
  simp [middleWitnessLinear]

/-- **The right monogenic `0`-form** `μ = y₀ + y₁ e₀e₁`. -/
def middleWitnessRight : smoothCliffordSubmodule 2 :=
  ⟨fun y => middleWitnessLinear y, contDiff_cliffordCoordinates_linearMap _⟩

theorem smoothRightDirac_middleWitnessRight :
    smoothRightDirac (middleWitnessRight : EuclideanPoint 2 → EuclideanCliffordAlgebra 2) = 0 := by
  funext x
  simp only [smoothRightDirac, middleWitnessRight, Fin.sum_univ_two, Pi.zero_apply]
  rw [smoothPartial_linearMap, smoothPartial_linearMap, middleWitnessLinear_apply,
    middleWitnessLinear_apply]
  have h := gen_mul_gen_self (n := 2) 1
  simp only [standardBasisVector] at h
  simp only [standardBasisVector, Pi.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
    Pi.single_eq_of_ne, one_ne_zero, one_smul, zero_smul, add_zero, zero_add, one_mul]
  rw [mul_assoc, h, mul_neg_one, add_neg_cancel]

/-- The coefficients of `ν = dx₀ + e₁e₀ dx₁`. -/
def middleWitnessCoeff (A : Finset (Fin 2)) : EuclideanCliffordAlgebra 2 :=
  if A = {0} then 1 else if A = {1} then e₁ * e₀ else 0

/-- **The left monogenic `1`-form** `ν = dx₀ + e₁e₀ dx₁`, with constant coefficients. -/
def middleWitnessLeft (A : Finset (Fin 2)) : smoothCliffordSubmodule 2 :=
  ⟨fun _ => middleWitnessCoeff A, cliffordSmooth_const _⟩

theorem coe_middleWitnessLeft (A : Finset (Fin 2)) :
    (middleWitnessLeft A : EuclideanPoint 2 → EuclideanCliffordAlgebra 2) =
      fun _ => middleWitnessCoeff A :=
  rfl

theorem formDeriv_middleWitnessLeft :
    formDeriv (smoothPartialLinear 2) middleWitnessLeft = 0 := by
  funext B
  refine Subtype.ext ?_
  rw [coe_formDeriv_smoothPartialLinear]
  simp only [coe_middleWitnessLeft, smoothPartial_const, ZeroMemClass.coe_zero, Pi.zero_apply]
  exact Finset.sum_eq_zero fun i _ => by funext x; simp

/-- **`ν ∈ M¹`**, the forms `M` of Definition 3.3 (i): `ν` is a primitive `1`-form, `∂_x ⌟ ν = 0`,
and closed. -/
theorem isMonogenicForm_middleWitnessLeft :
    IsMonogenicForm (smoothPartialLinear 2) false 1 middleWitnessLeft := by
  refine ⟨?_, ?_⟩
  · rw [primePieces_one (Or.inr ⟨rfl, rfl⟩), isPieceSum_singleton_iff]
    refine ⟨le_rfl, middleWitnessLeft, ⟨?_, ?_⟩, rfl⟩
    · intro A hA
      refine Subtype.ext ?_
      rw [coe_middleWitnessLeft]
      funext x
      have h0 : A ≠ {0} := by rintro rfl; simp at hA
      have h1 : A ≠ {1} := by rintro rfl; simp at hA
      simp [middleWitnessCoeff, h0, h1]
    · funext A
      refine Subtype.ext ?_
      funext x
      have h := gen_mul_gen_self (n := 2) 1
      simp only [diracContract, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, coe_middleWitnessLeft, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply]
      fin_cases A <;> simp (config := {decide := true}) [middleWitnessCoeff, formSign,
        Fin.sum_univ_two, ← mul_assoc, h]
  · rw [formDerivDoublePrime, formDeriv_middleWitnessLeft, formDoublePrimeProj]
    exact Finset.sum_eq_zero fun j _ => formPieceProj_zero _ _

/-- **`μ ∈ M⁰_r`**: `μ = y₀ + y₁ e₀e₁` is right monogenic. -/
theorem isRightMonogenicForm_middleWitnessRight :
    IsRightMonogenicForm false 0 (zeroForm (m := 2) middleWitnessRight) :=
  (isRightMonogenicForm_zeroForm_iff (Or.inr ⟨rfl, rfl⟩) _).2 smoothRightDirac_middleWitnessRight

theorem coe_smoothFormWedge_middleWitness (C : Finset (Fin 2)) :
    (smoothFormWedge (zeroForm middleWitnessRight) middleWitnessLeft C :
        EuclideanPoint 2 → EuclideanCliffordAlgebra 2) =
      fun y => middleWitnessLinear y * middleWitnessCoeff C := by
  rw [coe_smoothFormWedge]
  funext y
  rw [Finset.sum_apply, Finset.sum_eq_single ∅]
  · simp [zeroForm, wedgeSignZ, wedgeExp, middleWitnessRight, coe_middleWitnessLeft]
  · intro A _ hA
    simp [zeroForm, hA]
  · intro h
    simp at h

/-- **`d(μ ∧ ν) ≠ 0`**: `(d(μ ∧ ν))_{01} = ∂₀(μ e₁e₀) − ∂₁ μ = e₁e₀ − e₀e₁ = 2e₁e₀`, so the
Cauchy theorem fails for `μ ∈ M⁰_r` against `ν ∈ M¹_l`, both with the forms `M`. -/
theorem formDeriv_smoothFormWedge_middleWitness_ne_zero :
    formDeriv (smoothPartialLinear 2)
      (smoothFormWedge (zeroForm middleWitnessRight) middleWitnessLeft) ≠ 0 := by
  intro hzero
  have h := congrArg (fun w => ((w Finset.univ : smoothCliffordSubmodule 2) :
    EuclideanPoint 2 → EuclideanCliffordAlgebra 2) 0) hzero
  simp only [coe_formDeriv_smoothPartialLinear, coe_smoothFormWedge_middleWitness, Pi.zero_apply,
    ZeroMemClass.coe_zero, Finset.sum_apply, Pi.smul_apply] at h
  have hc : ∀ (c : EuclideanCliffordAlgebra 2) (x : EuclideanPoint 2),
      DifferentiableAt ℝ (cliffordCoordinates fun _ : EuclideanPoint 2 => c) x := fun c x =>
    (cliffordSmooth_const c).differentiable_cliffordCoordinates x
  have hT0 : middleWitnessLinear (standardBasisVector 0) = 1 := by
    simp [middleWitnessLinear_apply, standardBasisVector]
  have hT1 : middleWitnessLinear (standardBasisVector 1) = e₀ * e₁ := by
    simp [middleWitnessLinear_apply, standardBasisVector]
  have hs0 : formSign (0 : Fin 2) {1} = 1 := by simp [formSign]
  have hs1 : formSign (1 : Fin 2) {0} = -1 := by
    rw [formSign, show ({0} : Finset (Fin 2)).filter (· < 1) = {0} by decide]
    simp
  have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he' : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [Fin.sum_univ_two, smoothPartial_linearMul_apply _ _ (hc _ _),
    smoothPartial_linearMul_apply _ _ (hc _ _), smoothPartial_const, smoothPartial_const,
    map_zero, he, he', hs0, hs1, hT0, hT1] at h
  have h10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  simp only [middleWitnessCoeff, h10, zero_mul, add_zero, one_mul, smul_eq_mul,
    neg_one_mul, mul_one, ite_true, ite_false] at h
  have h11 := gen_mul_gen_self (n := 2) 1
  have h00 := gen_mul_gen_self (n := 2) 0
  have hanti := ι_standardBasisVector_mul_comm (n := 2) (k := 0) (l := 1) (by decide)
  rw [hanti, neg_neg] at h
  have key : (e₁ * e₀) * (e₀ * e₁) = 1 := by
    rw [mul_assoc, ← mul_assoc e₀, h00, neg_one_mul, mul_neg, h11, neg_neg]
  have h2 : (1 : EuclideanCliffordAlgebra 2) + 1 = 0 := by
    simpa [add_mul, key] using congrArg (· * (e₀ * e₁)) h
  apply euclideanClifford_one_ne_zero (n := 2)
  calc (1 : EuclideanCliffordAlgebra 2) = ((1 / 2 : ℝ) + 1 / 2) • (1 : EuclideanCliffordAlgebra 2) := by
        norm_num
    _ = (1 / 2 : ℝ) • ((1 : EuclideanCliffordAlgebra 2) + 1) := by rw [add_smul, smul_add]
    _ = 0 := by rw [h2, smul_zero]

/-- **Theorem 6.2.3 as printed pairs forms whose wedge is not closed** [DSS92, IV.6.2, Theorem 6.2.3,
p. 385]: for `m = 2`, `k = 0` there are `μ ∈ M⁰_r` and `ν ∈ M¹_l`, both with the forms `M`, with
`d(μ ∧ ν) ≠ 0`. -/
theorem exists_isRightMonogenicForm_isMonogenicForm_formDeriv_ne_zero :
    ∃ (μ : smoothCliffordSubmodule 2) (ν : Finset (Fin 2) → smoothCliffordSubmodule 2),
      IsRightMonogenicForm false 0 (zeroForm μ) ∧
        IsMonogenicForm (smoothPartialLinear 2) false 1 ν ∧
        formDeriv (smoothPartialLinear 2) (smoothFormWedge (zeroForm μ) ν) ≠ 0 :=
  ⟨_, _, isRightMonogenicForm_middleWitnessRight, isMonogenicForm_middleWitnessLeft,
    formDeriv_smoothFormWedge_middleWitness_ne_zero⟩

/-- **The opening sentence of §5 fails as printed** [DSS92, IV.5, p. 380]: `f = 1` is left
monogenic and `μ = y₀ + y₁ e₀e₁` right monogenic, yet
`d(f dσ μ) = (∂_x μ) dx₀ ∧ dx₁ = (e₀ + e₁e₀e₁) dx₀ ∧ dx₁ = 2e₀ dx₀ ∧ dx₁ ≠ 0`
(`formDerivTop_dsigmaForm`). -/
theorem exists_formDerivTop_mul_dsigmaForm_ne_zero :
    ∃ f g : EuclideanPoint 2 → EuclideanCliffordAlgebra 2,
      smoothDirac f = 0 ∧ smoothRightDirac g = 0 ∧
        formDerivTop (fun A x => f x * dsigmaForm g A x) 0 ≠ 0 := by
  refine ⟨fun _ => 1, middleWitnessRight, ?_, smoothRightDirac_middleWitnessRight, ?_⟩
  · funext x
    simp [smoothDirac, smoothPartial_const]
  · simp only [one_mul]
    rw [formDerivTop_dsigmaForm (middleWitnessRight.2.differentiable_cliffordCoordinates 0)]
    change (∑ i : Fin 2, CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector i) •
      smoothPartial i (fun y => middleWitnessLinear y) 0) ≠ 0
    rw [Fin.sum_univ_two, smoothPartial_linearMap, smoothPartial_linearMap, middleWitnessLinear_apply,
      middleWitnessLinear_apply]
    simp only [standardBasisVector, Pi.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
      Pi.single_eq_of_ne, one_ne_zero, one_smul, zero_smul, add_zero, zero_add, smul_eq_mul,
      mul_one]
    have h11 := gen_mul_gen_self (n := 2) 1
    have h00 := gen_mul_gen_self (n := 2) 0
    have hanti := ι_standardBasisVector_mul_comm (n := 2) (k := 1) (l := 0) (by decide)
    simp only [standardBasisVector] at h11 h00 hanti
    rw [← mul_assoc, hanti, neg_mul, mul_assoc, h11, mul_neg_one, neg_neg]
    intro h
    have h2 : (1 : EuclideanCliffordAlgebra 2) + 1 = 0 := by
      have := congrArg (e₀ * ·) h
      simp only [standardBasisVector, mul_add, mul_zero] at this
      rw [h00] at this
      rwa [← neg_add, neg_eq_zero] at this
    apply euclideanClifford_one_ne_zero (n := 2)
    calc (1 : EuclideanCliffordAlgebra 2) =
          ((1 / 2 : ℝ) + 1 / 2) • (1 : EuclideanCliffordAlgebra 2) := by norm_num
      _ = (1 / 2 : ℝ) • ((1 : EuclideanCliffordAlgebra 2) + 1) := by rw [add_smul, smul_add]
      _ = 0 := by rw [h2, smul_zero]

end Examples

end CliffordAnalysis
