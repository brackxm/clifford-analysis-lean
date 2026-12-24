/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeHActionPieces
public import CliffordAnalysis.Polynomial.RightFischerDirectSum

/-!
# Two-sided and special monogenic polynomials for the `H`-action

[Lav10, §3, pp. 5–7] in the notation of `Spherical/HodgeDeRhamFischer.lean`: `∂^+ = d = diracOuterOn
univ`, `∂^− = d* = diracInnerOn univ`, `x ∧ = positionOuterOn univ`, `x · = positionInnerOn univ`.

* `polyInvolute m` — the main involution `P ↦ P̂` on the coefficients, `(−1)^s` on `Cl^s`
  (`polyInvolute_of_mem_grade`), anticommuting with `∂^±`, `x ∧`, `x ·`;
* `modifiedDirac m = ∂̃ = ∂^+ − ∂^−`, `modifiedLaplacian m = Δ̃ = −(∂^+∂^− − ∂^−∂^+)`;
  `polynomialRightDirac_eq_modifiedDirac` (`P∂ = ∂̃P̂`), `polynomialRightPosition_eq`
  (`Px = (x ∧ − x ·)P̂`); **p. 6**: `polynomialRightDirac_of_mem_grade` (`P∂ = (−1)^s ∂̃P`),
  `polynomialRightDirac_eq_zero_iff` (`M̃ = {∂̃P = 0}`), `diracOuterOn_eq_zero_and_iff`
  (`H = M ∩ M̃`), `hodgeTwoSidedSubmodule_eq_iSup`, `iSupIndep_hodgeDeRham_grade`
  (`H_k = ⨁_s H^s_k`);
* **Remark 2**: `skewEulerDual m = ∂^−⌉`, `skewEulerDual_of_mem_form` (`∂^−⌉ = m − s` on `P^s`),
  `hodgeLavX m = X = x ∧ A − x · B`, `hodgeLavXTilde m = X̃ = x ∧ A + x · B`;
  `homogeneousMonogenic_eq_hodgeTwoSided_sup` — **(11)** `M_k = H_k ⊕ XH_{k−1}`;
  `map_hodgeLavX_hodgeDeRham_zero_top` — `XH^0_{k−1} = XH^m_{k−1} = 0`;
  `homogeneousRightMonogenic_eq_hodgeTwoSided_sup` — **(12)** `M̃_k = H_k ⊕ X̃H_{k−1}`;
* **Theorem 3**: `homogeneousMonogenic_eq_lav` (the paper's signs `(k − 1 + m − s)x · −
  (k − 1 + s)x ∧`), `isFormIrreducible_hodgeMonogenicPiece`,
  `formPairwiseInequivalent_hodgeMonogenicPiece`;
* **Examples 1–3, Corollary 1**: `monogenicGradeSet_singleton` (`M^{{s}}_k = M̃^{{s}}_k = H^s_k`),
  `monogenicGradeSet_range`, `gmtMonogenicSubmodule_eq_monogenicGradeSet`, `monogenicGradeSet_eq`,
  `iSupIndep_monogenicGradeSet`, `monogenicGradeSet_eq_sup_hodgeLavX` — for `S ⊆ {0, …, m}`,
  `M^S_k = (⨁_{s∈S} H^s_k) ⊕ (⨁_{s∈S'} M_{s,k}) = H^S_k ⊕ XH^{S'}_{k−1}`, `S' = {s : s ± 1 ∈ S}`.

## The argument

`a u = u ∧ â − u · â` turns the right operators into the left ones applied to `P̂`. (11) is
[DLS12, Theorem 2 (a)] with `X` the map of `M_{s,k}` on `H^s_{k−1}`; (12) is its image under the
reversion, which maps `M_k` onto `M̃_k`, fixes each `H^s_k` up to sign, and sends `X P` to `±X̃ P`
(`(x ∧ P)~ = x ∧ (P̂)~`, `(x · P)~ = −x · (P̂)~`). Corollary 1: the grade-`t` part of an element
`∑ h_s + ∑ μ_s` of `M_k` is `h_t + u + v` with `u ∈ x ∧ H^{t−1}`, `v ∈ x · H^{t+1}`, independent by
[DLS11, Lemma 3]; for `t ∉ S` all three vanish, and `x ∧`, `x ·` are injective on `H`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔡⁺" => diracOuterOn (univ : Finset (Fin m))
local notation "𝔡⁻" => diracInnerOn (univ : Finset (Fin m))
local notation "𝔵⁺" => positionOuterOn (univ : Finset (Fin m))
local notation "𝔵⁻" => positionInnerOn (univ : Finset (Fin m))

/-! ### The main involution on the coefficients -/

/-- The grade involution `P ↦ P̂` on the Clifford coefficients of a polynomial. -/
def polyInvolute (m : ℕ) : CliffordPolynomial m →ₗ[ℝ] CliffordPolynomial m :=
  TensorProduct.map (CliffordAlgebra.involute : EuclideanCliffordAlgebra m →ₐ[ℝ] _).toLinearMap
    LinearMap.id

private theorem polyInvolute_eq : polyInvolute m =
    polyCoeffMap (CliffordAlgebra.involute : EuclideanCliffordAlgebra m →ₐ[ℝ] _).toLinearMap :=
  rfl

/-- `P̂̂ = P`. -/
theorem polyInvolute_polyInvolute (P : CliffordPolynomial m) :
    polyInvolute m (polyInvolute m P) = P := by
  rw [polyInvolute_eq, ← mul_apply_eq_comp, polyCoeffMap_mul]
  have h : (CliffordAlgebra.involute : EuclideanCliffordAlgebra m →ₐ[ℝ] _).toLinearMap *
      (CliffordAlgebra.involute : EuclideanCliffordAlgebra m →ₐ[ℝ] _).toLinearMap = 1 :=
    LinearMap.ext fun a => CliffordAlgebra.involute_involute a
  rw [h, polyCoeffMap_one]
  rfl

theorem polyInvolute_injective : Function.Injective (polyInvolute m) :=
  Function.LeftInverse.injective polyInvolute_polyInvolute

/-- `P̂ = (−1)^s P` on `Cl^s_m`-valued polynomials. -/
theorem polyInvolute_of_mem_grade {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) : polyInvolute m P = ((-1 : ℝ) ^ s) • P := by
  rw [← polyGradeProj_of_mem hP, polyInvolute_eq, polyGradeProj, ← mul_apply_eq_comp,
    polyCoeffMap_mul, ← LinearMap.smul_apply, ← polyCoeffMap_smul]
  congr 2
  exact LinearMap.ext fun a => involute_eq_neg_one_pow_smul (gradeProj_mem s a)

private theorem involute_vectorOuter (u : Fin m → ℝ) (a : EuclideanCliffordAlgebra m) :
    CliffordAlgebra.involute (vectorOuter u a) = -vectorOuter u (CliffordAlgebra.involute a) := by
  simp only [vectorOuter, map_smul, map_add, map_mul, CliffordAlgebra.involute_ι,
    CliffordAlgebra.involute_involute, neg_mul, mul_neg, ← smul_neg]
  congr 1
  abel

private theorem involute_vectorInner (u : Fin m → ℝ) (a : EuclideanCliffordAlgebra m) :
    CliffordAlgebra.involute (vectorInner u a) = -vectorInner u (CliffordAlgebra.involute a) := by
  simp only [vectorInner, map_smul, map_sub, map_mul, CliffordAlgebra.involute_ι,
    CliffordAlgebra.involute_involute, neg_mul, mul_neg, ← smul_neg]
  congr 1
  abel

/-- `a u = u ∧ â − u · â`. -/
private theorem mul_ι_eq (u : Fin m → ℝ) (a : EuclideanCliffordAlgebra m) :
    a * CliffordAlgebra.ι (euclideanQuadraticForm m) u =
      vectorOuter u (CliffordAlgebra.involute a) - vectorInner u (CliffordAlgebra.involute a) := by
  simp only [vectorOuter, vectorInner, CliffordAlgebra.involute_involute, ← smul_sub]
  rw [show CliffordAlgebra.ι (euclideanQuadraticForm m) u * CliffordAlgebra.involute a +
      a * CliffordAlgebra.ι (euclideanQuadraticForm m) u -
      (CliffordAlgebra.ι (euclideanQuadraticForm m) u * CliffordAlgebra.involute a -
      a * CliffordAlgebra.ι (euclideanQuadraticForm m) u) =
      (2 : ℝ) • (a * CliffordAlgebra.ι (euclideanQuadraticForm m) u) by rw [two_smul]; abel,
    smul_smul]
  norm_num

/-- `P eᵢ = (eᵢ ∧ − eᵢ ·) P̂`. -/
private theorem polynomialRightMul_gen (i : Fin m) (P : CliffordPolynomial m) :
    polynomialRightMul (CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i)) P =
      coeffOuter i (polyInvolute m P) - coeffInner i (polyInvolute m P) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    change (a * _) ⊗ₜ p = vectorOuter _ (CliffordAlgebra.involute a) ⊗ₜ p -
      vectorInner _ (CliffordAlgebra.involute a) ⊗ₜ p
    rw [← TensorProduct.sub_tmul, mul_ι_eq]
  | add P Q hP hQ => rw [map_add, hP, hQ, map_add, map_add, map_add]; abel

private theorem polyInvolute_coeffOuter (i : Fin m) (P : CliffordPolynomial m) :
    polyInvolute m (coeffOuter i P) = -coeffOuter i (polyInvolute m P) := by
  have h : polyInvolute m * coeffOuter i = -(coeffOuter i * polyInvolute m) := by
    rw [polyInvolute_eq, coeffOuter, polyCoeffMap_mul, polyCoeffMap_mul, ← polyCoeffMap_neg]
    congr 1
    exact LinearMap.ext fun a => involute_vectorOuter _ a
  simpa only [mul_apply_eq_comp, LinearMap.neg_apply] using LinearMap.congr_fun h P

private theorem polyInvolute_coeffInner (i : Fin m) (P : CliffordPolynomial m) :
    polyInvolute m (coeffInner i P) = -coeffInner i (polyInvolute m P) := by
  have h : polyInvolute m * coeffInner i = -(coeffInner i * polyInvolute m) := by
    rw [polyInvolute_eq, coeffInner, polyCoeffMap_mul, polyCoeffMap_mul, ← polyCoeffMap_neg]
    congr 1
    exact LinearMap.ext fun a => involute_vectorInner _ a
  simpa only [mul_apply_eq_comp, LinearMap.neg_apply] using LinearMap.congr_fun h P

private theorem polyInvolute_polyPartial (i : Fin m) (P : CliffordPolynomial m) :
    polyInvolute m (polyPartial i P) = polyPartial i (polyInvolute m P) := by
  have h := LinearMap.congr_fun (polyCoeffMap_mul_polyPartial (CliffordAlgebra.involute :
      EuclideanCliffordAlgebra m →ₐ[ℝ] _).toLinearMap i) P
  simp only [mul_apply_eq_comp] at h
  exact h

private theorem polyInvolute_polyCoordMul (i : Fin m) (P : CliffordPolynomial m) :
    polyInvolute m (polyCoordMul i P) = polyCoordMul i (polyInvolute m P) := by
  have h := LinearMap.congr_fun (polyCoeffMap_mul_polyCoordMul (CliffordAlgebra.involute :
      EuclideanCliffordAlgebra m →ₐ[ℝ] _).toLinearMap i) P
  simp only [mul_apply_eq_comp] at h
  exact h

private theorem coeffOuter_polyCoordMul (i : Fin m) (P : CliffordPolynomial m) :
    coeffOuter i (polyCoordMul i P) = polyCoordMul i (coeffOuter i P) := by
  have h := LinearMap.congr_fun
    (polyCoeffMap_mul_polyCoordMul (vectorOuterL (standardBasisVector i)) i) P
  simp only [mul_apply_eq_comp] at h
  exact h

private theorem coeffInner_polyCoordMul (i : Fin m) (P : CliffordPolynomial m) :
    coeffInner i (polyCoordMul i P) = polyCoordMul i (coeffInner i P) := by
  have h := LinearMap.congr_fun
    (polyCoeffMap_mul_polyCoordMul (vectorInnerL (standardBasisVector i)) i) P
  simp only [mul_apply_eq_comp] at h
  exact h

/-- `(dP)^ = −d P̂`. -/
theorem polyInvolute_diracOuterOn (P : CliffordPolynomial m) :
    polyInvolute m (𝔡⁺ P) = -𝔡⁺ (polyInvolute m P) := by
  simp only [diracOuterOn, LinearMap.sum_apply, map_sum, ← sum_neg_distrib, mul_apply_eq_comp,
    polyInvolute_coeffOuter, polyInvolute_polyPartial]

/-- `(d*P)^ = −d* P̂`. -/
theorem polyInvolute_diracInnerOn (P : CliffordPolynomial m) :
    polyInvolute m (𝔡⁻ P) = -𝔡⁻ (polyInvolute m P) := by
  simp only [diracInnerOn, LinearMap.sum_apply, map_sum, ← sum_neg_distrib, mul_apply_eq_comp,
    polyInvolute_coeffInner, polyInvolute_polyPartial]

/-- `(x ∧ P)^ = −x ∧ P̂`. -/
theorem polyInvolute_positionOuterOn (P : CliffordPolynomial m) :
    polyInvolute m (𝔵⁺ P) = -𝔵⁺ (polyInvolute m P) := by
  simp only [positionOuterOn, LinearMap.sum_apply, map_sum, ← sum_neg_distrib, mul_apply_eq_comp,
    polyInvolute_coeffOuter, polyInvolute_polyCoordMul, map_neg]

/-- `(x · P)^ = −x · P̂`. -/
theorem polyInvolute_positionInnerOn (P : CliffordPolynomial m) :
    polyInvolute m (𝔵⁻ P) = -𝔵⁻ (polyInvolute m P) := by
  simp only [positionInnerOn, LinearMap.sum_apply, map_sum, ← sum_neg_distrib, mul_apply_eq_comp,
    polyInvolute_coeffInner, polyInvolute_polyCoordMul, map_neg]

/-! ### The right operators through `∂^±`, `x ∧`, `x ·` -/

/-- **The modified Dirac operator** `∂̃ = ∂^+ − ∂^−` [Lav10, p. 6]. -/
def modifiedDirac (m : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  diracOuterOn univ - diracInnerOn univ

/-- **The modified Laplace operator** `Δ̃ = −(∂^+∂^− − ∂^−∂^+)` [Lav10, p. 7]. -/
def modifiedLaplacian (m : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  -(diracOuterOn univ * diracInnerOn univ - diracInnerOn univ * diracOuterOn univ)

/-- **The right Dirac operator**: `P∂ = ∂̃ P̂`. -/
theorem polynomialRightDirac_eq_modifiedDirac (P : CliffordPolynomial m) :
    polynomialRightDirac P = modifiedDirac m (polyInvolute m P) := by
  rw [polynomialRightDirac_eq_sum, modifiedDirac, LinearMap.sub_apply, diracOuterOn, diracInnerOn,
    LinearMap.sum_apply, LinearMap.sum_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← polyInvolute_polyPartial]
  exact polynomialRightMul_gen i (polyPartial i P)

/-- **The right position operator**: `P x = (x ∧ − x ·) P̂`. -/
theorem polynomialRightPosition_eq (P : CliffordPolynomial m) :
    polynomialRightPosition P = 𝔵⁺ (polyInvolute m P) - 𝔵⁻ (polyInvolute m P) := by
  rw [polynomialRightPosition_eq_sum, positionOuterOn, positionInnerOn,
    LinearMap.sum_apply, LinearMap.sum_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← coeffOuter_polyCoordMul, ← coeffInner_polyCoordMul,
    ← polyInvolute_polyCoordMul]
  exact polynomialRightMul_gen i (polyCoordMul i P)

/-- `(∂̃P)^ = −∂̃P̂`. -/
private theorem polyInvolute_modifiedDirac (P : CliffordPolynomial m) :
    polyInvolute m (modifiedDirac m P) = -modifiedDirac m (polyInvolute m P) := by
  simp only [modifiedDirac, LinearMap.sub_apply, map_sub, polyInvolute_diracOuterOn,
    polyInvolute_diracInnerOn]
  abel

/-- **[Lav10, p. 6]**: `M̃ = {P : ∂̃P = 0}`, `P∂ = −(∂̃P)^`. -/
theorem polynomialRightDirac_eq_zero_iff (P : CliffordPolynomial m) :
    polynomialRightDirac P = 0 ↔ modifiedDirac m P = 0 := by
  rw [polynomialRightDirac_eq_modifiedDirac, ← neg_eq_zero, ← polyInvolute_modifiedDirac,
    ← map_zero (polyInvolute m)]
  exact polyInvolute_injective.eq_iff

/-- **[Lav10, p. 6]**: `P∂ = (−1)^s ∂̃P` for `Cl^s_m`-valued `P`. -/
theorem polynomialRightDirac_of_mem_grade {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) :
    polynomialRightDirac P = ((-1 : ℝ) ^ s) • modifiedDirac m P := by
  rw [polynomialRightDirac_eq_modifiedDirac, polyInvolute_of_mem_grade hP, map_smul]

/-- **[Lav10, p. 6]**: `H = M ∩ M̃`: `∂^+P = 0 = ∂^−P` exactly when `∂P = 0 = P∂`. -/
theorem diracOuterOn_eq_zero_and_iff (P : CliffordPolynomial m) :
    𝔡⁺ P = 0 ∧ 𝔡⁻ P = 0 ↔ polynomialDirac P = 0 ∧ polynomialRightDirac P = 0 := by
  rw [polynomialRightDirac_eq_zero_iff, polynomialDirac_eq_diracOuterOn_add_diracInnerOn,
    modifiedDirac, LinearMap.sub_apply]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2, add_zero, sub_zero]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have e1 : (2 : ℝ) • 𝔡⁺ P = 0 := by linear_combination (norm := module) h1 + h2
    have e2 : (2 : ℝ) • 𝔡⁻ P = 0 := by linear_combination (norm := module) h1 - h2
    exact ⟨(smul_eq_zero.1 e1).resolve_left two_ne_zero,
      (smul_eq_zero.1 e2).resolve_left two_ne_zero⟩

/-! ### `H_k` -/

/-- **`H_k`** [Lav10, p. 6]: the `k`-homogeneous solutions of the Hodge–de Rham system
`∂^+P = 0`, `∂^−P = 0`, of any grades. -/
def hodgeTwoSidedSubmodule (m k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  (homogeneousCliffordSubmodule m k).restrictScalars ℝ ⊓ LinearMap.ker (diracOuterOn univ) ⊓
    LinearMap.ker (diracInnerOn univ)

theorem mem_hodgeTwoSidedSubmodule {k : ℕ} {P : CliffordPolynomial m} :
    P ∈ hodgeTwoSidedSubmodule m k ↔
      P ∈ homogeneousCliffordSubmodule m k ∧ 𝔡⁺ P = 0 ∧ 𝔡⁻ P = 0 := by
  simp only [hodgeTwoSidedSubmodule, Submodule.mem_inf, Submodule.restrictScalars_mem,
    LinearMap.mem_ker, and_assoc]

private theorem polyGradeProj_mem_hodgeDeRham {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ hodgeTwoSidedSubmodule m k) : polyGradeProj m s P ∈ hodgeDeRhamSubmodule m s k := by
  obtain ⟨hk, hd, hδ⟩ := mem_hodgeTwoSidedSubmodule.1 hP
  refine mem_hodgeDeRham_iff_form.2 ⟨⟨polyGradeProj_mem s P, polyGradeProj_mem_homogeneous s hk⟩,
    by rw [← polyGradeProj_diracOuterOn, hd, map_zero], ?_⟩
  rcases s with _ | s
  · exact diracInnerOn_of_mem_grade_zero _ (polyGradeProj_mem 0 P)
  · rw [← polyGradeProj_diracInnerOn, hδ, map_zero]

/-- The `H^s_k`, `0 ≤ s ≤ m`, are independent. -/
theorem iSupIndep_hodgeDeRham_grade (k : ℕ) : iSupIndep fun s : ℕ => hodgeDeRhamSubmodule m s k :=
  ClassicalAnalysis.iSupIndep_of_proj (fun t => polyGradeProj m t)
    (fun _ _ hP => polyGradeProj_of_mem (hodgeDeRham_le_formPolynomials _ _ hP).1)
    (fun _ _ hne _ hP => polyGradeProj_of_mem_of_ne (hodgeDeRham_le_formPolynomials _ _ hP).1 hne)

/-- **[Lav10, p. 6]**: `H_k = ⨁_{s=0}^m H^s_k`. -/
theorem hodgeTwoSidedSubmodule_eq_iSup (k : ℕ) :
    hodgeTwoSidedSubmodule m k = ⨆ s ∈ range (m + 1), hodgeDeRhamSubmodule m s k := by
  refine le_antisymm (fun P hP => ?_) (iSup₂_le fun s _ P hP => ?_)
  · rw [← sum_polyGradeProj P]
    exact Submodule.sum_mem _ fun s hs => (le_iSup₂_of_le (f := fun s (_ : s ∈ range (m + 1)) =>
      hodgeDeRhamSubmodule m s k) s hs le_rfl) (polyGradeProj_mem_hodgeDeRham hP)
  · obtain ⟨hP', hd, hδ⟩ := mem_hodgeDeRham_iff_form.1 hP
    exact mem_hodgeTwoSidedSubmodule.2 ⟨hP'.2, hd, hδ⟩

/-! ### The operators `X`, `X̃` of Remark 2 -/

/-- **`∂^−⌉ = −∑ⱼ eⱼ · eⱼ ∧`** [Lav10, (10)]. -/
def skewEulerDual (m : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  -∑ i, coeffInner i * coeffOuter i

/-- `∂^−⌉ = m − ∂^+⌋`. -/
theorem skewEulerDual_eq : skewEulerDual m = (m : ℝ) • 1 - skewEuler m := by
  refine LinearMap.ext fun P => ?_
  have hi : ∀ i, (coeffInner i * coeffOuter i) P = -(coeffOuter i * coeffInner i) P - P := by
    intro i
    rw [coeffInner_mul_coeffOuter]
    simp only [ite_true, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      one_apply_eq_self]
    module
  rw [skewEulerDual, skewEuler, LinearMap.neg_apply, LinearMap.sum_apply,
    sum_congr rfl fun i _ => hi i, sum_sub_distrib, sum_neg_distrib, sum_const, card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.neg_apply, LinearMap.sum_apply, one_apply_eq_self]
  abel

/-- **[Lav10, p. 7]**: `∂^−⌉ P = (m − s)P` on `P^s_k`. -/
theorem skewEulerDual_of_mem_form {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) : skewEulerDual m P = ((m : ℝ) - s) • P := by
  rw [skewEulerDual_eq, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    skewEuler_of_mem_form hP]
  module

/-- **`X = x ∧ A − x · B`** [Lav10, (11)], `A = E + ∂^+⌋`, `B = E + ∂^−⌉`. -/
def hodgeLavX (m : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  positionOuterOn univ * (eulerOn univ + skewEuler m) -
    positionInnerOn univ * (eulerOn univ + skewEulerDual m)

/-- **`X̃ = x ∧ A + x · B`** [Lav10, (12)]. -/
def hodgeLavXTilde (m : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  positionOuterOn univ * (eulerOn univ + skewEuler m) +
    positionInnerOn univ * (eulerOn univ + skewEulerDual m)

/-- On `P^s_K`, `X = (K + s) x ∧ − (K + m − s) x ·`, the map `(K + m − s)x* − (K + s)x` of
`M_{s,K+1}` (`x = −(x ∧)`, `x* = −(x ·)`). -/
private theorem hodgeLavX_of_mem_form {s K : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s K) : hodgeLavX m P = hodgeMMap m s K P := by
  rw [hodgeLavX, hodgeMMap, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.add_apply, eulerOn_univ_of_mem_form hP, skewEuler_of_mem_form hP,
    skewEulerDual_of_mem_form hP, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    hodgeX_apply, hodgeXStar_apply]
  simp only [map_add, map_smul]
  module

/-- On `P^s_K`, `X̃ = (K + s) x ∧ + (K + m − s) x ·`. -/
private theorem hodgeLavXTilde_of_mem_form {s K : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s K) :
    hodgeLavXTilde m P = ((K : ℝ) + s) • 𝔵⁺ P + ((K : ℝ) + m - s) • 𝔵⁻ P := by
  rw [hodgeLavXTilde, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.add_apply, eulerOn_univ_of_mem_form hP, skewEuler_of_mem_form hP,
    skewEulerDual_of_mem_form hP]
  simp only [map_add, map_smul]
  module

/-- `X H^s_K = M_{s,K+1}`. -/
private theorem map_hodgeLavX_hodgeDeRham (s K : ℕ) :
    (hodgeDeRhamSubmodule m s K).map (hodgeLavX m) = hodgeMSubmodule m s (K + 1) := by
  rw [hodgeMSubmodule_succ]
  exact SetLike.coe_injective (by
    simp only [Submodule.map_coe]
    exact Set.image_congr fun P hP =>
      hodgeLavX_of_mem_form (hodgeDeRham_le_formPolynomials _ _ hP))

/-- **[Lav10, p. 7]**: `X H^0_{k−1} = 0` and `X H^m_{k−1} = 0`. -/
theorem map_hodgeLavX_hodgeDeRham_zero_top (K : ℕ) :
    (hodgeDeRhamSubmodule m 0 K).map (hodgeLavX m) = ⊥ ∧
      (hodgeDeRhamSubmodule m m K).map (hodgeLavX m) = ⊥ := by
  rw [map_hodgeLavX_hodgeDeRham, map_hodgeLavX_hodgeDeRham]
  exact ⟨hodgeMSubmodule_eq_bot (Or.inl rfl), hodgeMSubmodule_eq_bot (Or.inr le_rfl)⟩

private theorem map_hodgeLavX_hodgeTwoSided (K : ℕ) :
    (hodgeTwoSidedSubmodule m K).map (hodgeLavX m) =
      ⨆ s ∈ Icc 1 (m - 1), hodgeMSubmodule m s (K + 1) := by
  rw [hodgeTwoSidedSubmodule_eq_iSup]
  simp only [Submodule.map_iSup, map_hodgeLavX_hodgeDeRham]
  refine le_antisymm (iSup₂_le fun s _ => ?_) (iSup₂_le fun s hs => ?_)
  · by_cases h : 1 ≤ s ∧ s ≤ m - 1
    · exact le_iSup₂_of_le (f := fun s (_ : s ∈ Icc 1 (m - 1)) => hodgeMSubmodule m s (K + 1)) s
        (mem_Icc.2 h) le_rfl
    · rw [hodgeMSubmodule_eq_bot (by omega)]; exact bot_le
  · rw [mem_Icc] at hs
    exact le_iSup₂_of_le (f := fun s (_ : s ∈ range (m + 1)) => hodgeMSubmodule m s (K + 1)) s
      (mem_range.2 (by omega)) le_rfl

/-- **[Lav10, (11)]**: `M_k = H_k ⊕ X H_{k−1}`, `k ≥ 1`, `m ≥ 1`. -/
theorem homogeneousMonogenic_eq_hodgeTwoSided_sup (hm : 0 < m) (K : ℕ) :
    homogeneousMonogenicSubmodule m (K + 1) =
        hodgeTwoSidedSubmodule m (K + 1) ⊔ (hodgeTwoSidedSubmodule m K).map (hodgeLavX m) ∧
      Disjoint (hodgeTwoSidedSubmodule m (K + 1))
        ((hodgeTwoSidedSubmodule m K).map (hodgeLavX m)) := by
  rw [map_hodgeLavX_hodgeTwoSided, hodgeTwoSidedSubmodule_eq_iSup]
  refine ⟨homogeneousMonogenic_eq_tilde hm (K + 1), ?_⟩
  have h := (iSupIndep_hodgeMonogenicPiece (m := m) (K + 1)).disjoint_biSup_biSup
    (s := Sum.inl '' (range (m + 1) : Set ℕ)) (t := Sum.inr '' (Icc 1 (m - 1) : Set ℕ))
    (by rw [Set.disjoint_left]; rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩; cases h)
  rw [iSup_image, iSup_image] at h
  simpa only [Finset.mem_coe, hodgeMonogenicPiece, Sum.elim_inl, Sum.elim_inr] using h

/-! ### Right monogenic polynomials: (12) -/

private theorem reverse_vectorOuter (u : Fin m → ℝ) (a : EuclideanCliffordAlgebra m) :
    CliffordAlgebra.reverse (vectorOuter u a) =
      vectorOuter u (CliffordAlgebra.reverse (CliffordAlgebra.involute a)) := by
  simp only [vectorOuter, map_smul, map_add, CliffordAlgebra.reverse.map_mul,
    CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse_involute,
    CliffordAlgebra.involute_involute]
  rw [add_comm]

private theorem reverse_vectorInner (u : Fin m → ℝ) (a : EuclideanCliffordAlgebra m) :
    CliffordAlgebra.reverse (vectorInner u a) =
      -vectorInner u (CliffordAlgebra.reverse (CliffordAlgebra.involute a)) := by
  simp only [vectorInner, map_smul, map_sub, CliffordAlgebra.reverse.map_mul,
    CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse_involute,
    CliffordAlgebra.involute_involute, ← smul_neg, neg_sub]

private theorem polynomialReverse_coeffOuter (i : Fin m) (P : CliffordPolynomial m) :
    polynomialReverse (coeffOuter i P) = coeffOuter i (polynomialReverse (polyInvolute m P)) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p => exact congrArg (· ⊗ₜ p) (reverse_vectorOuter _ a)
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add, map_add]

private theorem polynomialReverse_coeffInner (i : Fin m) (P : CliffordPolynomial m) :
    polynomialReverse (coeffInner i P) = -coeffInner i (polynomialReverse (polyInvolute m P)) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    change CliffordAlgebra.reverse (vectorInner _ a) ⊗ₜ p = -(vectorInner _ _ ⊗ₜ p)
    rw [reverse_vectorInner, TensorProduct.neg_tmul]
    rfl
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add, map_add, neg_add]

private theorem polynomialReverse_polyCoordMul (i : Fin m) (P : CliffordPolynomial m) :
    polynomialReverse (polyCoordMul i P) = polyCoordMul i (polynomialReverse P) :=
  polynomialReverse_polynomialCoordinateMultiplication i P

/-- `(x ∧ P)~ = x ∧ (P̂)~`. -/
private theorem polynomialReverse_positionOuterOn (P : CliffordPolynomial m) :
    polynomialReverse (𝔵⁺ P) = 𝔵⁺ (polynomialReverse (polyInvolute m P)) := by
  simp only [positionOuterOn, LinearMap.sum_apply, map_sum, mul_apply_eq_comp,
    polynomialReverse_polyCoordMul, polynomialReverse_coeffOuter]

/-- `(x · P)~ = −x · (P̂)~`. -/
private theorem polynomialReverse_positionInnerOn (P : CliffordPolynomial m) :
    polynomialReverse (𝔵⁻ P) = -𝔵⁻ (polynomialReverse (polyInvolute m P)) := by
  simp only [positionInnerOn, LinearMap.sum_apply, map_sum, mul_apply_eq_comp, ← sum_neg_distrib,
    polynomialReverse_polyCoordMul, polynomialReverse_coeffInner, map_neg]

/-- `P~ = (−1)^{s(s−1)/2} P` on `Cl^s_m`-valued polynomials. -/
private theorem polynomialReverse_of_mem_grade {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) :
    polynomialReverse P = ((-1 : ℝ) ^ (s * (s - 1) / 2)) • P := by
  rw [← polyGradeProj_of_mem hP]
  change polyCoeffMap (CliffordAlgebra.reverse (Q := euclideanQuadraticForm m)) _ = _
  rw [polyGradeProj, ← mul_apply_eq_comp, polyCoeffMap_mul, ← LinearMap.smul_apply,
    ← polyCoeffMap_smul]
  congr 2
  exact LinearMap.ext fun a => reverse_eq_neg_one_pow_smul_of_mem_euclideanGrade (gradeProj_mem s a)

private theorem map_smul_eq {S : Submodule ℝ (CliffordPolynomial m)} {c : ℝ} (hc : c ≠ 0)
    (f : Module.End ℝ (CliffordPolynomial m)) : S.map (c • f) = S.map f :=
  Submodule.map_smul f S c hc

private theorem map_polynomialReverse_hodgeDeRham (s k : ℕ) :
    (hodgeDeRhamSubmodule m s k).map polynomialReverse = hodgeDeRhamSubmodule m s k := by
  have h : (hodgeDeRhamSubmodule m s k).map polynomialReverse =
      (hodgeDeRhamSubmodule m s k).map (((-1 : ℝ) ^ (s * (s - 1) / 2)) • LinearMap.id) :=
    SetLike.coe_injective (by
      simp only [Submodule.map_coe]
      exact Set.image_congr fun P hP =>
        polynomialReverse_of_mem_grade (hodgeDeRham_le_formPolynomials _ _ hP).1)
  rw [h, map_smul_eq (pow_ne_zero _ (by norm_num)), Submodule.map_id]

/-- `(X P)~ = ± X̃ P` on `H^s_K`. -/
private theorem map_polynomialReverse_hodgeLavX (s K : ℕ) :
    ((hodgeDeRhamSubmodule m s K).map (hodgeLavX m)).map polynomialReverse =
      (hodgeDeRhamSubmodule m s K).map (hodgeLavXTilde m) := by
  rw [← Submodule.map_comp]
  have h : (hodgeDeRhamSubmodule m s K).map (polynomialReverse ∘ₗ hodgeLavX m) =
      (hodgeDeRhamSubmodule m s K).map
        ((((-1 : ℝ) ^ (s * (s - 1) / 2)) * (-1) ^ s) • hodgeLavXTilde m) := by
    refine SetLike.coe_injective ?_
    simp only [Submodule.map_coe]
    refine Set.image_congr fun P hP => ?_
    have hF := hodgeDeRham_le_formPolynomials _ _ hP
    have hrev : polynomialReverse (polyInvolute m P) =
        (((-1 : ℝ) ^ (s * (s - 1) / 2)) * (-1) ^ s) • P := by
      rw [polyInvolute_of_mem_grade hF.1, map_smul, polynomialReverse_of_mem_grade hF.1, smul_smul,
        mul_comm]
    rw [LinearMap.comp_apply, hodgeLavX_of_mem_form hF, hodgeMMap, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, hodgeX_apply,
      hodgeXStar_apply, hodgeLavXTilde_of_mem_form hF]
    simp only [map_sub, map_smul, map_neg, polynomialReverse_positionOuterOn,
      polynomialReverse_positionInnerOn, hrev]
    module
  rw [h, map_smul_eq (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))]

/-- **[Lav10, (12)]**: `M̃_k = H_k ⊕ X̃ H_{k−1}`, `k ≥ 1`, `m ≥ 1`. -/
theorem homogeneousRightMonogenic_eq_hodgeTwoSided_sup (hm : 0 < m) (K : ℕ) :
    homogeneousRightMonogenicSubmodule m (K + 1) =
        hodgeTwoSidedSubmodule m (K + 1) ⊔ (hodgeTwoSidedSubmodule m K).map (hodgeLavXTilde m) ∧
      Disjoint (hodgeTwoSidedSubmodule m (K + 1))
        ((hodgeTwoSidedSubmodule m K).map (hodgeLavXTilde m)) := by
  have hH : ∀ k, (hodgeTwoSidedSubmodule m k).map polynomialReverse = hodgeTwoSidedSubmodule m k :=
    fun k => by
      simp only [hodgeTwoSidedSubmodule_eq_iSup, Submodule.map_iSup,
        map_polynomialReverse_hodgeDeRham]
  have hX : ((hodgeTwoSidedSubmodule m K).map (hodgeLavX m)).map polynomialReverse =
      (hodgeTwoSidedSubmodule m K).map (hodgeLavXTilde m) := by
    simp only [hodgeTwoSidedSubmodule_eq_iSup, Submodule.map_iSup,
      map_polynomialReverse_hodgeLavX]
  obtain ⟨h1, h2⟩ := homogeneousMonogenic_eq_hodgeTwoSided_sup hm K
  have hinj : Function.Injective (polynomialReverse (n := m)) :=
    Function.LeftInverse.injective polynomialReverse_polynomialReverse
  refine ⟨?_, ?_⟩
  · rw [← map_polynomialReverse_homogeneousMonogenicSubmodule, h1, Submodule.map_sup, hH, hX]
  · rw [← hH (K + 1), ← hX]
    exact Submodule.disjoint_map hinj h2

/-! ### Theorem 3 in the paper's signs, its pieces -/

/-- **`(K + m − s) x · − (K + s) x ∧`** [Lav10, Theorem 3], on `H^s_K`. -/
def lavMMap (m s K : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  ((K : ℝ) + m - s) • positionInnerOn univ - ((K : ℝ) + s) • positionOuterOn univ

/-- `[(K + m − s) x · − (K + s) x ∧] H^s_K = M_{s,K+1}`: the map is
`−((K + m − s)x* − (K + s)x)`. -/
theorem map_lavMMap_hodgeDeRham (s K : ℕ) :
    (hodgeDeRhamSubmodule m s K).map (lavMMap m s K) = hodgeMSubmodule m s (K + 1) := by
  have h : lavMMap m s K = -hodgeMMap m s K := LinearMap.ext fun P => by
    simp only [lavMMap, hodgeMMap, LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      hodgeX_apply, hodgeXStar_apply]
    module
  rw [hodgeMSubmodule_succ, h, Submodule.map_neg]

/-- **[Lav10, Theorem 3]**: `M_k = (⨁_{s=0}^m H^s_k) ⊕ (⨁_{s=1}^{m−1}
[(k − 1 + m − s) x · − (k − 1 + s) x ∧] H^s_{k−1})`, `k ≥ 1`, `m ≥ 1`. -/
theorem homogeneousMonogenic_eq_lav (hm : 0 < m) (K : ℕ) :
    homogeneousMonogenicSubmodule m (K + 1) =
        (⨆ s ∈ range (m + 1), hodgeDeRhamSubmodule m s (K + 1)) ⊔
          ⨆ s ∈ Icc 1 (m - 1), (hodgeDeRhamSubmodule m s K).map (lavMMap m s K) ∧
      iSupIndep (Sum.elim (fun s : range (m + 1) => hodgeDeRhamSubmodule m s (K + 1))
        fun s : Icc 1 (m - 1) => (hodgeDeRhamSubmodule m s K).map (lavMMap m s K)) := by
  simp only [map_lavMMap_hodgeDeRham]
  exact ⟨homogeneousMonogenic_eq_tilde hm (K + 1), iSupIndep_hodgeMonogenic_sum (K + 1)⟩

private theorem indices_of_hodgeMSubmodule_ne_bot {s k : ℕ} (h : hodgeMSubmodule m s k ≠ ⊥) :
    1 ≤ s ∧ s + 1 ≤ m ∧ 1 ≤ k := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc; exact h (hodgeMSubmodule_eq_bot (Or.inl (by omega)))
  · by_contra hc; exact h (hodgeMSubmodule_eq_bot (Or.inr (by omega)))
  · by_contra hc; exact h (by rw [show k = 0 by omega]; exact hodgeMSubmodule_zero s)

/-- The labels of the pieces of Theorem 3: `H^s_k ↦ (s, k)`, `M_{s,k} ↦ (s, k − 1)`. -/
def hodgeMonogenicPieceIndex (k : ℕ) : ℕ ⊕ ℕ → ℕ × ℕ :=
  Sum.elim (fun s => (s, k)) fun s => (s, k - 1)

/-- **[Lav10, Theorem 3]**: each nonzero piece is a copy of `H^s_k`, resp. `H^s_{k−1}`. -/
theorem isHodgeDeRhamCopy_hodgeMonogenicPiece {k : ℕ} (i : ℕ ⊕ ℕ)
    (h : hodgeMonogenicPiece m k i ≠ ⊥) :
    IsHodgeDeRhamCopy m (hodgeMonogenicPieceIndex k i).1 (hodgeMonogenicPieceIndex k i).2
      (hodgeMonogenicPiece m k i) := by
  rcases i with s | s
  · exact isHodgeDeRhamCopy_self s k
  · obtain ⟨hs, hsm, hk⟩ := indices_of_hodgeMSubmodule_ne_bot h
    exact isHodgeDeRhamCopy_of_equiv (hodgeMEquiv hs hsm hk)
      (hodgeMEquiv_formOrthogonalAction hs hsm hk)

/-- **[Lav10, Theorem 3]**: the pieces are irreducible, `m ≥ 1`. -/
theorem isFormIrreducible_hodgeMonogenicPiece (hm : 1 ≤ m) {k : ℕ} (i : ℕ ⊕ ℕ) :
    IsFormIrreducible (hodgeMonogenicPiece m k i) := by
  by_cases h : hodgeMonogenicPiece m k i = ⊥
  · intro U hU _
    exact Or.inl (le_bot_iff.1 (h ▸ hU))
  · exact (isHodgeDeRhamCopy_hodgeMonogenicPiece i h).isFormIrreducible hm

/-- **[Lav10, Theorem 3]**: the pieces are pairwise inequivalent, `m ≥ 1`. -/
theorem formPairwiseInequivalent_hodgeMonogenicPiece (hm : 1 ≤ m) (k : ℕ) :
    FormPairwiseInequivalent (hodgeMonogenicPiece m k) := by
  refine formPairwiseInequivalent_of_isHodgeDeRhamCopy hm (hodgeMonogenicPieceIndex k)
    isHodgeDeRhamCopy_hodgeMonogenicPiece fun i j hij hi hj => ?_
  rcases i with s | s <;> rcases j with t | t <;>
    simp only [hodgeMonogenicPieceIndex, Sum.elim_inl, Sum.elim_inr, ne_eq, Prod.mk.injEq,
      Sum.inl.injEq, Sum.inr.injEq] at hij ⊢
  · exact fun h => hij h.1
  · have := (indices_of_hodgeMSubmodule_ne_bot hj).2.2; omega
  · have := (indices_of_hodgeMSubmodule_ne_bot hi).2.2; omega
  · exact fun h => hij h.1

/-! ### Example 1 and Corollary 1 -/

/-- **`P^S`, the `Cl^S_{0,m}`-valued polynomials**, `Cl^S = ⨁_{s ∈ S} Cl^s` [Lav10, p. 5]. -/
def gradeSetPolynomials (m : ℕ) (S : Finset ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  coordFilterPolynomials fun A : Finset (Fin m) => A.card ∈ S

/-- **`M^S_k`** [Lav10, p. 6]: the `Cl^S`-valued `k`-homogeneous left monogenic polynomials. -/
def monogenicGradeSet (m : ℕ) (S : Finset ℕ) (k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  homogeneousMonogenicSubmodule m k ⊓ gradeSetPolynomials m S

/-- **`M̃^S_k`**: the `Cl^S`-valued `k`-homogeneous right monogenic polynomials. -/
def rightMonogenicGradeSet (m : ℕ) (S : Finset ℕ) (k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  homogeneousRightMonogenicSubmodule m k ⊓ gradeSetPolynomials m S

/-- **`S' = {s : s ± 1 ∈ S}`** [Lav10, Corollary 1]. -/
def gradeSetInterior (S : Finset ℕ) : Finset ℕ :=
  (S.image (· + 1)).filter fun s => s + 1 ∈ S

private theorem mem_gradeSetInterior {S : Finset ℕ} {s : ℕ} :
    s ∈ gradeSetInterior S ↔ 1 ≤ s ∧ s - 1 ∈ S ∧ s + 1 ∈ S := by
  simp only [gradeSetInterior, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    exact ⟨by omega, by simpa using ht, h⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨s - 1, h2, by omega⟩, h3⟩

private theorem gradeSetPolynomials_singleton (s : ℕ) :
    gradeSetPolynomials m {s} = gradePolynomials m s := by
  simp only [gradeSetPolynomials, gradePolynomials, coordFilterPolynomials]
  rw [cliffordCoordFilter_congr (q := fun A : Finset (Fin m) => A.card = s) fun A => mem_singleton]

private theorem gradePolynomials_le_gradeSet {S : Finset ℕ} {s : ℕ} (hs : s ∈ S) :
    gradePolynomials m s ≤ gradeSetPolynomials m S :=
  coordFilterPolynomials_mono fun _ h => h ▸ hs

/-- **[Lav10, Example 2]**: `M^{{0,…,m}}_k = M_k`. -/
theorem monogenicGradeSet_range (k : ℕ) :
    monogenicGradeSet m (range (m + 1)) k = homogeneousMonogenicSubmodule m k := by
  refine inf_eq_left.2 fun P _ => ?_
  have h : cliffordCoordFilter (fun A : Finset (Fin m) => A.card ∈ range (m + 1)) = 1 := by
    refine (euclideanCliffordBasis m).ext fun B => ?_
    rw [euclideanCliffordBasis_eq_monomial, cliffordCoordFilter_monomial, ite_eq_left ?_]
    · rfl
    · have := B.card_le_univ
      rw [Fintype.card_fin] at this
      exact mem_range.2 (by omega)
  rw [gradeSetPolynomials, mem_coordFilterPolynomials, h, polyCoeffMap_one]
  rfl

/-- On `Cl^s_m`-valued polynomials, `∂^+P − ∂^−P = 0` iff `∂^+P = 0` and `∂^−P = 0`. -/
private theorem diracOuterOn_sub_diracInnerOn_eq_zero_iff {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) : 𝔡⁺ P - 𝔡⁻ P = 0 ↔ 𝔡⁺ P = 0 ∧ 𝔡⁻ P = 0 := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2, sub_zero]⟩
  have e := congrArg (polyGradeProj m (s + 1)) h
  rw [map_sub, map_zero, polyGradeProj_of_mem (diracOuterOn_mem_gradePolynomials _ hP),
    polyGradeProj_of_mem_of_ne (diracInnerOn_mem_gradePolynomials _ hP) (by omega), sub_zero] at e
  rw [e, zero_sub, neg_eq_zero] at h
  exact ⟨e, h⟩

/-- **[Lav10, Example 1]**: `M^{{s}}_k = M̃^{{s}}_k = H^s_k`. -/
theorem monogenicGradeSet_singleton (s k : ℕ) :
    monogenicGradeSet m {s} k = hodgeDeRhamSubmodule m s k ∧
      rightMonogenicGradeSet m {s} k = hodgeDeRhamSubmodule m s k := by
  refine ⟨by rw [monogenicGradeSet, gradeSetPolynomials_singleton]; rfl, ?_⟩
  ext P
  rw [rightMonogenicGradeSet, gradeSetPolynomials_singleton, Submodule.mem_inf,
    mem_homogeneousRightMonogenicSubmodule, PolynomialRightMonogenic, mem_hodgeDeRhamSubmodule_iff]
  constructor
  · rintro ⟨⟨hk, hr⟩, hs⟩
    rw [polynomialRightDirac_eq_zero_iff, modifiedDirac, LinearMap.sub_apply,
      diracOuterOn_sub_diracInnerOn_eq_zero_iff hs] at hr
    exact ⟨hk, hs, hr⟩
  · rintro ⟨hk, hs, hr⟩
    refine ⟨⟨hk, ?_⟩, hs⟩
    rw [polynomialRightDirac_eq_zero_iff, modifiedDirac, LinearMap.sub_apply,
      diracOuterOn_sub_diracInnerOn_eq_zero_iff hs]
    exact hr

/-- **[Lav10, Example 3]**: the homogeneous solutions of the generalized Moisil–Théodoresco system
of type `(r, p, q)` are `M^S_k`, `S = {r + 2p, r + 2p + 2, …, r + 2q}`. -/
theorem gmtMonogenicSubmodule_eq_monogenicGradeSet (r p q k : ℕ) :
    gmtMonogenicSubmodule m r p q k =
      monogenicGradeSet m ((Icc p q).image fun j => r + 2 * j) k := by
  rw [gmtMonogenicSubmodule, monogenicGradeSet, gmtPolynomials, gradeSetPolynomials,
    coordFilterPolynomials, coordFilterPolynomials,
    cliffordCoordFilter_congr (q := fun A : Finset (Fin m) =>
      A.card ∈ (Icc p q).image fun j => r + 2 * j) fun A => ?_]
  simp only [isGMTGrade_iff, mem_image, mem_Icc]
  constructor
  · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, ⟨h1, h2⟩, by omega⟩
  · rintro ⟨j, ⟨h1, h2⟩, h3⟩; exact ⟨j, h1, h2, by omega⟩

/-- The grade parts of an element of `M_{s,k}`: `[μ]_{s+1} ∈ U^{s+1}_k`, `[μ]_{s−1} ∈ V^{s−1}_k`,
the others vanish, and either of the two determines `μ`, `1 ≤ s ≤ m − 1`. -/
private theorem polyGradeProj_of_mem_hodgeM {s k : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m)
    {μ : CliffordPolynomial m} (hμ : μ ∈ hodgeMSubmodule m s k) :
    polyGradeProj m (s + 1) μ ∈ hodgeUSubmodule m (s + 1) k ∧
      polyGradeProj m (s - 1) μ ∈ hodgeVSubmodule m (s - 1) k ∧
      (∀ t, t ≠ s + 1 → t ≠ s - 1 → polyGradeProj m t μ = 0) ∧
      (polyGradeProj m (s + 1) μ = 0 → μ = 0) ∧ (polyGradeProj m (s - 1) μ = 0 → μ = 0) := by
  rcases k with _ | K
  · rw [hodgeMSubmodule_zero, Submodule.mem_bot] at hμ
    subst hμ
    simp only [map_zero, zero_mem, implies_true, and_self]
  rw [hodgeMSubmodule_succ] at hμ
  obtain ⟨q, hq, rfl⟩ := hμ
  have hF := hodgeDeRham_le_formPolynomials _ _ hq
  have hout := (positionOuterOn_mem_form hF).1
  have hin := (positionInnerOn_mem_form hF).1
  have e : hodgeMMap m s K q = ((K : ℝ) + s) • 𝔵⁺ q - ((K : ℝ) + m - s) • 𝔵⁻ q := by
    rw [hodgeMMap_apply, hodgeX_apply, hodgeXStar_apply, map_smul, map_smul]
    module
  have p1 : polyGradeProj m (s + 1) (hodgeMMap m s K q) = ((K : ℝ) + s) • 𝔵⁺ q := by
    rw [e, map_sub, map_smul, map_smul, polyGradeProj_of_mem hout,
      polyGradeProj_of_mem_of_ne hin (by omega), smul_zero, sub_zero]
  have p2 : polyGradeProj m (s - 1) (hodgeMMap m s K q) = (-((K : ℝ) + m - s)) • 𝔵⁻ q := by
    rw [e, map_sub, map_smul, map_smul, polyGradeProj_of_mem_of_ne hout (by omega),
      polyGradeProj_of_mem hin, smul_zero, zero_sub]
    exact (neg_smul _ _).symm
  have c1 : ((K : ℝ) + s) ≠ 0 := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
  have c2 : (-((K : ℝ) + m - s)) ≠ 0 := by
    have : (s : ℝ) + 1 ≤ m := by exact_mod_cast hsm
    linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
  refine ⟨?_, ?_, fun t h1 h2 => ?_, fun h => ?_, fun h => ?_⟩
  · rw [p1, hodgeUSubmodule_succ]
    exact Submodule.smul_mem _ _ ⟨q, hq, rfl⟩
  · rw [p2, show s - 1 = (s - 1 : ℕ) from rfl]
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel, hodgeVSubmodule_succ]
    exact Submodule.smul_mem _ _ ⟨q, hq, rfl⟩
  · rw [e, map_sub, map_smul, map_smul, polyGradeProj_of_mem_of_ne hout (Ne.symm h1),
      polyGradeProj_of_mem_of_ne hin (Ne.symm h2), smul_zero, smul_zero, sub_zero]
  · rw [p1] at h
    have h' := (smul_eq_zero.1 h).resolve_left c1
    rw [injOn_positionOuterOn (Or.inl (by omega)) hq (zero_mem _) (h'.trans (map_zero _).symm),
      map_zero]
  · rw [p2] at h
    have h' := (smul_eq_zero.1 h).resolve_left c2
    rw [injOn_positionInnerOn (Or.inl hs) hq (zero_mem _) (h'.trans (map_zero _).symm), map_zero]

/-- **[Lav10, Corollary 1]**: for `S ⊆ {0, …, m}`,
`M^S_k = (⨁_{s ∈ S} H^s_k) ⊕ (⨁_{s ∈ S'} M_{s,k})`, `m ≥ 1`. -/
theorem monogenicGradeSet_eq (hm : 0 < m) {S : Finset ℕ} (hS : S ⊆ range (m + 1)) (k : ℕ) :
    monogenicGradeSet m S k = (⨆ s ∈ S, hodgeDeRhamSubmodule m s k) ⊔
      ⨆ s ∈ gradeSetInterior S, hodgeMSubmodule m s k := by
  classical
  have hSI : ∀ s ∈ gradeSetInterior S, 1 ≤ s ∧ s + 1 ≤ m := fun s hs => by
    obtain ⟨h1, -, h3⟩ := mem_gradeSetInterior.1 hs
    have := mem_range.1 (hS h3)
    omega
  refine le_antisymm (fun P hP => ?_) (sup_le (iSup₂_le fun s hs => ?_) (iSup₂_le fun s hs => ?_))
  rotate_left
  · exact le_inf (hodgeDeRham_le_homogeneousMonogenic s k)
      ((inf_le_right : hodgeDeRhamSubmodule m s k ≤ gradePolynomials m s).trans
        (gradePolynomials_le_gradeSet hs))
  · refine le_inf (hodgeMSubmodule_le s k) fun μ hμ => ?_
    obtain ⟨h1, h2⟩ := hSI s hs
    obtain ⟨hU, hV, h0, -, -⟩ := polyGradeProj_of_mem_hodgeM h1 h2 hμ
    obtain ⟨-, hm1, hp1⟩ := mem_gradeSetInterior.1 hs
    rw [← sum_polyGradeProj μ]
    refine Submodule.sum_mem _ fun t _ => ?_
    by_cases ht1 : t = s + 1
    · subst ht1
      exact gradePolynomials_le_gradeSet hp1 (polyGradeProj_mem _ μ)
    by_cases ht2 : t = s - 1
    · subst ht2
      exact gradePolynomials_le_gradeSet hm1 (polyGradeProj_mem _ μ)
    rw [h0 t ht1 ht2]
    exact zero_mem _
  obtain ⟨hPM, hPS⟩ := Submodule.mem_inf.1 hP
  rw [homogeneousMonogenic_eq_tilde hm, hodgeMonogenicTilde] at hPM
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hPM
  obtain ⟨h, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 ha
  obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hb
  have hμ0 : ∀ s, s ∉ Icc 1 (m - 1) → (μ s : CliffordPolynomial m) = 0 := fun s hs =>
    (Submodule.eq_bot_iff _).1 (hodgeMSubmodule_eq_bot (by simp only [mem_Icc] at hs; omega)) _
      (μ s).2
  -- the grades outside `S`
  have key : ∀ t ∉ S, t ≤ m → (h t : CliffordPolynomial m) = 0 ∧
      (1 ≤ t - 1 → t - 1 + 1 ≤ m → (μ (t - 1) : CliffordPolynomial m) = 0) ∧
      (1 ≤ t + 1 → t + 1 + 1 ≤ m → (μ (t + 1) : CliffordPolynomial m) = 0) := by
    intro t htS htm
    have hz := polyGradeProj_eq_zero_of_mem_coordFilter_card hPS (s := t) htS
    rw [map_add, map_sum, map_sum,
      sum_eq_single t (fun s _ hst => polyGradeProj_of_mem_of_ne
        (hodgeDeRham_le_formPolynomials _ _ (h s).2).1 hst)
        (fun h' => absurd (mem_range.2 (by omega)) h'),
      polyGradeProj_of_mem (hodgeDeRham_le_formPolynomials _ _ (h t).2).1,
      sum_eq_add (t - 1) (t + 1) (by omega) (fun c hc hne => ?_) (fun hc => ?_) (fun hc => ?_)]
      at hz
    rotate_left
    · rw [mem_Icc] at hc
      exact (polyGradeProj_of_mem_hodgeM hc.1 (by omega) (μ c).2).2.2.1 t (by omega) (by omega)
    · rw [hμ0 _ hc, map_zero]
    · rw [hμ0 _ hc, map_zero]
    have hu : polyGradeProj m t (μ (t - 1)) ∈ hodgeUSubmodule m t k := by
      by_cases hc : t - 1 ∈ Icc 1 (m - 1)
      · rw [mem_Icc] at hc
        have := (polyGradeProj_of_mem_hodgeM hc.1 (by omega) (μ (t - 1)).2).1
        rwa [show t - 1 + 1 = t by omega] at this
      · rw [hμ0 _ hc, map_zero]; exact zero_mem _
    have hv : polyGradeProj m t (μ (t + 1)) ∈ hodgeVSubmodule m t k := by
      by_cases hc : t + 1 ∈ Icc 1 (m - 1)
      · rw [mem_Icc] at hc
        have := (polyGradeProj_of_mem_hodgeM hc.1 (by omega) (μ (t + 1)).2).2.1
        rwa [Nat.add_sub_cancel] at this
      · rw [hμ0 _ hc, map_zero]; exact zero_mem _
    obtain ⟨e1, e2, e3, -⟩ := hodge_decomposition_unique (h t).2 hu hv (zero_mem _)
      (by rw [add_zero, add_assoc]; exact hz)
    refine ⟨e1, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · have := (polyGradeProj_of_mem_hodgeM h1 h2 (μ (t - 1)).2).2.2.2.1
      rw [show t - 1 + 1 = t by omega] at this
      exact this e2
    · have := (polyGradeProj_of_mem_hodgeM h1 h2 (μ (t + 1)).2).2.2.2.2
      rw [Nat.add_sub_cancel] at this
      exact this e3
  refine Submodule.add_mem_sup ?_ ?_
  · rw [← sum_subset (fun s hs => mem_range.2 (Nat.lt_succ_of_le (mem_range_succ_iff.1 (hS hs))))
      fun s hs hsS => (key s hsS (mem_range_succ_iff.1 hs)).1]
    exact Submodule.sum_mem _ fun s hs => (le_iSup₂_of_le (f := fun s (_ : s ∈ S) =>
      hodgeDeRhamSubmodule m s k) s hs le_rfl) (h s).2
  · rw [← sum_subset (s₁ := gradeSetInterior S) (fun s hs => by
      obtain ⟨h1, h2⟩ := hSI s hs; exact mem_Icc.2 ⟨h1, by omega⟩) fun s hs hsS => ?_]
    · exact Submodule.sum_mem _ fun s hs => (le_iSup₂_of_le
        (f := fun s (_ : s ∈ gradeSetInterior S) => hodgeMSubmodule m s k) s hs le_rfl) (μ s).2
    rw [mem_Icc] at hs
    rw [mem_gradeSetInterior] at hsS
    by_cases h1 : s - 1 ∈ S
    · have h2 : s + 1 ∉ S := fun h2 => hsS ⟨hs.1, h1, h2⟩
      have := (key (s + 1) h2 (by omega)).2.1 (by omega) (by omega)
      rwa [Nat.add_sub_cancel] at this
    · have := (key (s - 1) h1 (by omega)).2.2 (by omega) (by omega)
      rwa [show s - 1 + 1 = s by omega] at this

/-- **[Lav10, Corollary 1]**, directness: the `H^s_k`, `s ∈ S`, and `M_{s,k}`, `s ∈ S'`, are
independent. -/
theorem iSupIndep_monogenicGradeSet (S : Finset ℕ) (k : ℕ) :
    iSupIndep (Sum.elim (fun s : S => hodgeDeRhamSubmodule m s k)
      fun s : gradeSetInterior S => hodgeMSubmodule m s k) :=
  ((iSupIndep_hodgeMonogenicPiece k).comp
    (Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩)).mono fun i => by
    rcases i with s | s <;> exact le_rfl

/-- **[Lav10, Corollary 1]**: the pieces of `M^S_k` are irreducible and pairwise inequivalent,
`m ≥ 1`. -/
theorem monogenicGradeSet_pieces (hm : 1 ≤ m) (S : Finset ℕ) (k : ℕ) :
    (∀ i, IsFormIrreducible (Sum.elim (fun s : S => hodgeDeRhamSubmodule m s k)
      (fun s : gradeSetInterior S => hodgeMSubmodule m s k) i)) ∧
    FormPairwiseInequivalent (Sum.elim (fun s : S => hodgeDeRhamSubmodule m s k)
      fun s : gradeSetInterior S => hodgeMSubmodule m s k) := by
  have e : (Sum.elim (fun s : S => hodgeDeRhamSubmodule m s k)
      fun s : gradeSetInterior S => hodgeMSubmodule m s k) =
      hodgeMonogenicPiece m k ∘ Sum.map Subtype.val Subtype.val := by
    funext i
    rcases i with s | s <;> rfl
  rw [e]
  exact ⟨fun i => isFormIrreducible_hodgeMonogenicPiece hm _,
    (formPairwiseInequivalent_hodgeMonogenicPiece hm k).comp
      (Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩)⟩

/-- **[Lav10, Corollary 1]**: `M^S_k = H^S_k ⊕ X H^{S'}_{k−1}`, `k ≥ 1`, `m ≥ 1`. -/
theorem monogenicGradeSet_eq_sup_hodgeLavX (hm : 0 < m) {S : Finset ℕ} (hS : S ⊆ range (m + 1))
    (K : ℕ) :
    monogenicGradeSet m S (K + 1) = (⨆ s ∈ S, hodgeDeRhamSubmodule m s (K + 1)) ⊔
        (⨆ s ∈ gradeSetInterior S, hodgeDeRhamSubmodule m s K).map (hodgeLavX m) ∧
      Disjoint (⨆ s ∈ S, hodgeDeRhamSubmodule m s (K + 1))
        ((⨆ s ∈ gradeSetInterior S, hodgeDeRhamSubmodule m s K).map (hodgeLavX m)) := by
  simp only [Submodule.map_iSup, map_hodgeLavX_hodgeDeRham]
  refine ⟨monogenicGradeSet_eq hm hS (K + 1), ?_⟩
  have h := (iSupIndep_hodgeMonogenicPiece (m := m) (K + 1)).disjoint_biSup_biSup
    (s := Sum.inl '' (S : Set ℕ)) (t := Sum.inr '' (gradeSetInterior S : Set ℕ))
    (by rw [Set.disjoint_left]; rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩; cases h)
  rw [iSup_image, iSup_image] at h
  simpa only [Finset.mem_coe, hodgeMonogenicPiece, Sum.elim_inl, Sum.elim_inr] using h

end CliffordAnalysis
