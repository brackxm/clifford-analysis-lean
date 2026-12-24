/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeTwoSided
public import ClassicalAnalysis.Operator.LayerRecursion

/-!
# Inframonogenic polynomials and the `H`-action

[Lav10, §4, pp. 7–9]: the `Cl_{0,m}`-valued polynomials `P` with `∂P∂ = 0`, in the notation of
`Spherical/HodgeTwoSided.lean`.

* `hodgeSandwichOp m = S = x · x ∧ − x ∧ x ·`, `positionSandwich m : P ↦ xPx`;
  `polynomialDirac_polynomialRightDirac` (`∂P∂ = (Δ̃P)^`), `inframonogenic_iff`
  (`∂P∂ = 0 ⟺ Δ̃P = 0`), `polynomialDirac_polynomialRightDirac_of_mem_grade`
  (`∂P∂ = (−1)^s Δ̃P`), `modifiedLaplacian_mem_gradePolynomials` (`Δ̃` keeps the grade),
  `positionSandwich_of_mem_grade` (`xPx = (−1)^s (x · x ∧ − x ∧ x ·)P`), p. 8;
* **Lemma 1**: `lav_lemma_1`, the anticommutators of `x ∧`, `x ·`, `∂^+`, `∂^−`;
* `realFischerForm m` — the scalar part `[⟨P, Q⟩]₀` of the Clifford Fischer form, symmetric and
  positive definite; `realFischerForm_modifiedLaplacian` — **`S` is the adjoint of `Δ̃`**;
  `inframonogenic_sup_hodgeSandwichOp` — `P^s_{k+2} = Ker^s_{k+2} Δ̃ ⊕ S P^s_k`;
* **(13)**: `iSupIndep_inframonogenicFischerPiece`, `iSup_inframonogenicFischerPiece` —
  `P* = ⨁_{s,k,p} x^p (Ker^s_k Δ̃) x^p`;
* **Theorem 4 (i)**: `inframonogenicWSubmodule` (`W̃^s_k`), `iSupIndep_inframonogenicPieces`,
  `iSup_inframonogenicPieces` —
  `Ker^s_k Δ̃ = H^s_k ⊕ x ∧ H^{s−1}_{k−1} ⊕ x · H^{s+1}_{k−1} ⊕ W̃^s_k`;
  `isFormIrreducible_inframonogenicPieces`, `formPairwiseInequivalent_inframonogenicPieces`;
  **(ii)**: `harmonicForm_inf_inframonogenic`;
* the displays of the proof: `modifiedLaplacian_positionOuterInner`,
  `inframonogenicWSubmodule_eq_inf` (b); `map_positionSandwich_pow_positionOuterOn`,
  `map_positionSandwich_pow_positionInnerOn`, `positionSandwich_pow_sup_inframonogenicW`,
  `formPolynomials_eq_hodgeOmega`, `lav_equation_14` — (14) (c).

## The argument

The paper takes (13) from [MPS] and gets Theorem 4 (i) from (13) and Theorem 1. Here (13) is the
Fischer decomposition of the adjoint pair `Δ̃`, `S`: `[⟨∂^+P, Q⟩]₀ = −[⟨P, x · Q⟩]₀` and
`[⟨∂^−P, Q⟩]₀ = −[⟨P, x ∧ Q⟩]₀` give `[⟨Δ̃P, Q⟩]₀ = [⟨P, SQ⟩]₀`, so `P^s_{k+2} = Ker Δ̃ ⊕ S P^s_k`
(`ClassicalAnalysis.sup_ker_map_adjoint_eq`), and `xPx = ±SP` on `P^s`. Theorem 4 (i): the pieces
lie in `Ker Δ̃` (`Δ̃ x ∧ x · P₁ = −2c₁(c₂ + 1)P₁`, `Δ̃ x · x ∧ P₂ = 2(c₁ + 1)c₂P₂`); `S` lengthens
the words of `Ω`, so by [DLS11, (7)] every word piece of `P^s_{k+2}` other than `H, x ∧ H, x · H` and
`xx*H, x*xH` lies in `S P^s_k`, and `xx*H, x*xH` lie in `W̃ + S P^s_k`; the splitting then forces
`Ker^s_{k+2} Δ̃` into the four pieces.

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
local notation "𝔯" => (polynomialRadiusSqLinearMap (n := m) : Module.End ℝ (CliffordPolynomial m))

/-! ### `∂P∂`, `xPx` and `Δ̃` -/

/-- **`S = x · x ∧ − x ∧ x ·`**, so that `xPx = (−1)^s S P` on `P^s` [Lav10, p. 8]. -/
def hodgeSandwichOp (m : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  positionInnerOn univ * positionOuterOn univ - positionOuterOn univ * positionInnerOn univ

/-- **`P ↦ xPx`**, the left and the right multiplication by the vector variable. -/
def positionSandwich (m : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  polynomialPositionLinearMap * polynomialRightPositionLinearMap

theorem positionSandwich_apply (P : CliffordPolynomial m) :
    positionSandwich m P = polynomialPosition (polynomialRightPosition P) :=
  rfl

private theorem modifiedLaplacian_apply (P : CliffordPolynomial m) :
    modifiedLaplacian m P = 𝔡⁻ (𝔡⁺ P) - 𝔡⁺ (𝔡⁻ P) := by
  rw [modifiedLaplacian, LinearMap.neg_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, neg_sub]

private theorem hodgeSandwichOp_apply (P : CliffordPolynomial m) :
    hodgeSandwichOp m P = 𝔵⁻ (𝔵⁺ P) - 𝔵⁺ (𝔵⁻ P) := by
  rw [hodgeSandwichOp, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]

/-- `(Δ̃P)^ = Δ̃P̂`. -/
theorem polyInvolute_modifiedLaplacian (P : CliffordPolynomial m) :
    polyInvolute m (modifiedLaplacian m P) = modifiedLaplacian m (polyInvolute m P) := by
  simp only [modifiedLaplacian_apply, map_sub, polyInvolute_diracOuterOn,
    polyInvolute_diracInnerOn, map_neg, neg_neg]

/-- `(SP)^ = SP̂`. -/
theorem polyInvolute_hodgeSandwichOp (P : CliffordPolynomial m) :
    polyInvolute m (hodgeSandwichOp m P) = hodgeSandwichOp m (polyInvolute m P) := by
  simp only [hodgeSandwichOp_apply, map_sub, polyInvolute_positionOuterOn,
    polyInvolute_positionInnerOn, map_neg, neg_neg]

/-- **`∂P∂ = (Δ̃P)^`** [Lav10, p. 8]. -/
theorem polynomialDirac_polynomialRightDirac (P : CliffordPolynomial m) :
    polynomialDirac (polynomialRightDirac P) = polyInvolute m (modifiedLaplacian m P) := by
  rw [polynomialRightDirac_eq_modifiedDirac, polynomialDirac_eq_diracOuterOn_add_diracInnerOn,
    polyInvolute_modifiedLaplacian, modifiedLaplacian_apply, modifiedDirac, LinearMap.sub_apply,
    map_sub, map_sub]
  have h1 := LinearMap.congr_fun (diracOuterOn_mul_self (univ : Finset (Fin m)))
    (polyInvolute m P)
  have h2 := LinearMap.congr_fun (diracInnerOn_mul_self (univ : Finset (Fin m)))
    (polyInvolute m P)
  simp only [mul_apply_eq_comp, LinearMap.zero_apply] at h1 h2
  rw [h1, h2]
  abel

/-- **[Lav10, p. 8]**: `P` is inframonogenic, `∂P∂ = 0`, exactly when `Δ̃P = 0`. -/
theorem inframonogenic_iff (P : CliffordPolynomial m) :
    polynomialDirac (polynomialRightDirac P) = 0 ↔ modifiedLaplacian m P = 0 := by
  rw [polynomialDirac_polynomialRightDirac, ← map_zero (polyInvolute m)]
  exact polyInvolute_injective.eq_iff

/-- `Δ̃` keeps the grade (`Δ̃` is "scalar"). -/
theorem modifiedLaplacian_mem_gradePolynomials {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) : modifiedLaplacian m P ∈ gradePolynomials m s := by
  rw [modifiedLaplacian_apply]
  refine sub_mem ?_ ?_
  · have := diracInnerOn_mem_gradePolynomials univ (diracOuterOn_mem_gradePolynomials univ hP)
    rwa [Nat.add_sub_cancel] at this
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [diracInnerOn_of_mem_grade_zero _ hP, map_zero]
      exact zero_mem _
    · have := diracOuterOn_mem_gradePolynomials univ (diracInnerOn_mem_gradePolynomials univ hP)
      rwa [Nat.sub_add_cancel hs] at this

/-- `Δ̃` maps `P^s_k` to `P^s_{k−2}`. -/
private theorem modifiedLaplacian_mem_form {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) : modifiedLaplacian m P ∈ formPolynomials m s (k - 2) := by
  refine ⟨modifiedLaplacian_mem_gradePolynomials hP.1, ?_⟩
  rw [modifiedLaplacian_apply, show k - 2 = k - 1 - 1 by omega]
  exact sub_mem (diracInnerOn_mem_homogeneous _ (diracOuterOn_mem_homogeneous _ hP.2))
    (diracOuterOn_mem_homogeneous _ (diracInnerOn_mem_homogeneous _ hP.2))

/-- **[Lav10, p. 8]**: `∂P∂ = (−1)^s Δ̃P` for `Cl^s_m`-valued `P`. -/
theorem polynomialDirac_polynomialRightDirac_of_mem_grade {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) :
    polynomialDirac (polynomialRightDirac P) = ((-1 : ℝ) ^ s) • modifiedLaplacian m P := by
  rw [polynomialDirac_polynomialRightDirac,
    polyInvolute_of_mem_grade (modifiedLaplacian_mem_gradePolynomials hP)]

/-- **`xPx = (SP)^`**. -/
theorem positionSandwich_eq (P : CliffordPolynomial m) :
    positionSandwich m P = polyInvolute m (hodgeSandwichOp m P) := by
  rw [positionSandwich_apply, polynomialRightPosition_eq, ← positionOuterOn_add_positionInnerOn,
    polyInvolute_hodgeSandwichOp, hodgeSandwichOp_apply, map_sub, map_sub,
    positionOuterOn_positionOuterOn_apply, positionInnerOn_positionInnerOn_apply]
  abel

/-- `S` keeps `Cl^s`-valued polynomials. -/
theorem hodgeSandwichOp_mem_gradePolynomials {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) : hodgeSandwichOp m P ∈ gradePolynomials m s := by
  rw [hodgeSandwichOp_apply]
  refine sub_mem ?_ ?_
  · have := positionInnerOn_mem_gradePolynomials univ (positionOuterOn_mem_gradePolynomials univ hP)
    rwa [Nat.add_sub_cancel] at this
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [positionInnerOn_of_mem_grade_zero hP, map_zero]
      exact zero_mem _
    · have := positionOuterOn_mem_gradePolynomials univ
        (positionInnerOn_mem_gradePolynomials univ hP)
      rwa [Nat.sub_add_cancel hs] at this

/-- `S` maps `P^s_k` to `P^s_{k+2}`. -/
private theorem hodgeSandwichOp_mem_form {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) : hodgeSandwichOp m P ∈ formPolynomials m s (k + 2) := by
  refine ⟨hodgeSandwichOp_mem_gradePolynomials hP.1, ?_⟩
  rw [hodgeSandwichOp_apply]
  exact sub_mem (positionInnerOn_mem_homogeneous _ (positionOuterOn_mem_homogeneous _ hP.2))
    (positionOuterOn_mem_homogeneous _ (positionInnerOn_mem_homogeneous _ hP.2))

/-- **[Lav10, p. 8]**: `xPx = (−1)^s (x · x ∧ − x ∧ x ·) P` for `Cl^s_m`-valued `P`. -/
theorem positionSandwich_of_mem_grade {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) :
    positionSandwich m P = ((-1 : ℝ) ^ s) • hodgeSandwichOp m P := by
  rw [positionSandwich_eq, polyInvolute_of_mem_grade (hodgeSandwichOp_mem_gradePolynomials hP)]

/-- `xPx` maps `P^s_k` to `P^s_{k+2}`. -/
private theorem positionSandwich_mem_form {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) : positionSandwich m P ∈ formPolynomials m s (k + 2) := by
  rw [positionSandwich_of_mem_grade hP.1]
  exact Submodule.smul_mem _ _ (hodgeSandwichOp_mem_form hP)

/-- `P ↦ xPx` is injective, `m ≥ 1`. -/
theorem positionSandwich_injective (hm : 0 < m) :
    Function.Injective (positionSandwich m) := by
  have hR : Function.Injective (polynomialRightPositionLinearMap (n := m)) := by
    intro P Q h
    have e : ∀ f : CliffordPolynomial m, polynomialRightPositionLinearMap f =
        polynomialReverse (polynomialPosition (polynomialReverse f)) := fun f => by
      rw [polynomialReverse_polynomialPosition, polynomialReverse_polynomialReverse]; rfl
    rw [e, e] at h
    have h' := congrArg polynomialReverse h
    rw [polynomialReverse_polynomialReverse, polynomialReverse_polynomialReverse] at h'
    have := polynomialPositionLinearMap_injective hm h'
    have := congrArg polynomialReverse this
    rwa [polynomialReverse_polynomialReverse, polynomialReverse_polynomialReverse] at this
  exact (polynomialPositionLinearMap_injective hm).comp hR

/-! ### Lemma 1 -/

/-- **[Lav10, Lemma 1]**: `{x ∧, x ∧} = 0`, `{x ·, x ·} = 0`, `{x ∧, x ·} = −|x|²`,
`{∂^+, ∂^+} = 0`, `{∂^−, ∂^−} = 0`, `{∂^+, ∂^−} = −Δ`, `{x ·, ∂^+} = −A`, `{x ∧, ∂^−} = −B`,
`{x ·, ∂^−} = 0 = {x ∧, ∂^+}`, `A = E + ∂^+⌋`, `B = E + ∂^−⌉`. -/
theorem lav_lemma_1 :
    𝔵⁺ * 𝔵⁺ + 𝔵⁺ * 𝔵⁺ = 0 ∧ 𝔵⁻ * 𝔵⁻ + 𝔵⁻ * 𝔵⁻ = 0 ∧ 𝔵⁺ * 𝔵⁻ + 𝔵⁻ * 𝔵⁺ = -𝔯 ∧
    𝔡⁺ * 𝔡⁺ + 𝔡⁺ * 𝔡⁺ = 0 ∧ 𝔡⁻ * 𝔡⁻ + 𝔡⁻ * 𝔡⁻ = 0 ∧
    𝔡⁺ * 𝔡⁻ + 𝔡⁻ * 𝔡⁺ =
      -((polynomialLaplacianLinearMap (n := m)).restrictScalars ℝ : Module.End ℝ _) ∧
    𝔵⁻ * 𝔡⁺ + 𝔡⁺ * 𝔵⁻ = -(eulerOn univ + skewEuler m) ∧
    𝔵⁺ * 𝔡⁻ + 𝔡⁻ * 𝔵⁺ = -(eulerOn univ + skewEulerDual m) ∧
    𝔵⁻ * 𝔡⁻ + 𝔡⁻ * 𝔵⁻ = 0 ∧ 𝔵⁺ * 𝔡⁺ + 𝔡⁺ * 𝔵⁺ = 0 := by
  obtain ⟨-, -, -, h4, h5, h6, h7, h8, h9, h10⟩ := hodge_lemma_2 (m := m)
  have e : ∀ {T T' : Module.End ℝ (CliffordPolynomial m)},
      (∀ P, T P = T' P) → T = T' := fun h => LinearMap.ext h
  have c7 := LinearMap.congr_fun h7
  have c8 := LinearMap.congr_fun h8
  have c9 := LinearMap.congr_fun h9
  have c10 := LinearMap.congr_fun h10
  simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, hodgeX_apply,
    hodgeXStar_apply, map_neg, LinearMap.zero_apply, LinearMap.smul_apply,
    one_apply_eq_self] at c7 c8 c9 c10
  refine ⟨e fun P => ?_, e fun P => ?_, e fun P => ?_, h4, h5, h6, e fun P => ?_,
    e fun P => ?_, e fun P => ?_, e fun P => ?_⟩
  · simp [positionOuterOn_positionOuterOn_apply]
  · simp [positionInnerOn_positionInnerOn_apply]
  · simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.neg_apply]
    change _ = -polynomialRadiusSq P
    rw [polynomialRadiusSq_eq_neg_outer_inner, neg_neg]
  · have := c7 P
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.neg_apply]
    rw [← this]
    abel
  · have := c8 P
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.neg_apply, skewEulerDual_eq,
      LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    linear_combination (norm := module) -this
  · have := c9 P
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply]
    linear_combination (norm := module) -this
  · have := c10 P
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply]
    linear_combination (norm := module) -this

/-! ### The real Fischer form and the adjoint of `Δ̃` -/

/-- **`eᵢ ∧` and `−eᵢ •` are adjoint for the real pairing**: `[(eᵢ ∧ a)‾ b]₀ = −[ā (eᵢ • b)]₀`. -/
theorem cliffordScalarCoord_cliffordConj_vectorOuter_mul (i : Fin m)
    (a b : EuclideanCliffordAlgebra m) :
    cliffordScalarCoord m (cliffordConj (vectorOuter (standardBasisVector i) a) * b) =
      -cliffordScalarCoord m (cliffordConj a * vectorInner (standardBasisVector i) b) := by
  rw [cliffordScalarCoord_cliffordConj_mul, cliffordScalarCoord_cliffordConj_mul]
  change ∑ S, euclideanCliffordCoordinateEquiv m (vectorOuter (standardBasisVector i) a) S *
      euclideanCliffordCoordinateEquiv m b S =
    -∑ S, euclideanCliffordCoordinateEquiv m a S *
      euclideanCliffordCoordinateEquiv m (vectorInner (standardBasisVector i) b) S
  simp only [coord_vectorOuter_gen, coord_vectorInner_gen]
  have hL : ∑ S, (if i ∈ S then wedgeSign i (S.erase i) *
        euclideanCliffordCoordinateEquiv m a (S.erase i) else 0) *
        euclideanCliffordCoordinateEquiv m b S =
      ∑ S ∈ univ.filter (fun S => i ∈ S), wedgeSign i (S.erase i) *
        euclideanCliffordCoordinateEquiv m a (S.erase i) * euclideanCliffordCoordinateEquiv m b S := by
    rw [sum_filter]
    exact sum_congr rfl fun S _ => by split_ifs <;> simp
  have hR : -∑ S, euclideanCliffordCoordinateEquiv m a S *
        (if i ∈ S then 0 else -(wedgeSign i S * euclideanCliffordCoordinateEquiv m b (insert i S))) =
      ∑ S ∈ univ.filter (fun S => i ∉ S), wedgeSign i S *
        euclideanCliffordCoordinateEquiv m a S * euclideanCliffordCoordinateEquiv m b (insert i S) := by
    rw [sum_filter, ← sum_neg_distrib]
    exact sum_congr rfl fun S _ => by split_ifs <;> ring
  rw [hL, hR]
  refine sum_nbij' (fun S => S.erase i) (fun S => insert i S) ?_ ?_ ?_ ?_ ?_
  · intro S _
    simp
  · intro S _
    simp
  · intro S hS
    exact insert_erase (by simpa using hS)
  · intro S hS
    exact erase_insert (by simpa using hS)
  · intro S hS
    rw [insert_erase (by simpa using hS)]

/-- **The real Fischer form** `[⟨P, Q⟩]₀`, the scalar part of the Clifford Fischer form:
symmetric and positive definite. -/
def realFischerForm (m : ℕ) :
    CliffordPolynomial m →ₗ⋆[ℝ] CliffordPolynomial m →ₗ[ℝ] ℝ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℝ) (RingHom.id ℝ)
    (fun f g => cliffordScalarCoord m (cliffordFischerInner f g))
    (fun f₁ f₂ g => by rw [cliffordFischerInner_add_left, map_add])
    (fun c f g => by
      rw [cliffordFischerInner_real_smul_left, map_smul, smul_eq_mul, smul_eq_mul,
        starRingEnd_apply, star_trivial])
    (fun f g₁ g₂ => by rw [cliffordFischerInner_add_right, map_add])
    (fun c f g => by rw [cliffordFischerInner_real_smul_right, map_smul]; rfl)

theorem realFischerForm_apply (f g : CliffordPolynomial m) :
    realFischerForm m f g = cliffordScalarCoord m (cliffordFischerInner f g) :=
  rfl

theorem realFischerForm_comm (f g : CliffordPolynomial m) :
    realFischerForm m f g = realFischerForm m g f := by
  rw [realFischerForm_apply, realFischerForm_apply, ← cliffordFischerInner_conj,
    cliffordScalarCoord_cliffordConj]

theorem realFischerForm_self_eq_zero {f : CliffordPolynomial m} (h : realFischerForm m f f = 0) :
    f = 0 :=
  (cliffordScalarCoord_cliffordFischerInner_self_eq_zero_iff f).1 h

/-- A coefficient map with a pointwise adjoint is adjoint for the real Fischer form. -/
private theorem realFischerForm_polyCoeffMap
    {L L' : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m}
    (h : ∀ a b, cliffordScalarCoord m (cliffordConj (L a) * b) =
      cliffordScalarCoord m (cliffordConj a * L' b)) (f g : CliffordPolynomial m) :
    realFischerForm m (polyCoeffMap L f) g = realFischerForm m f (polyCoeffMap L' g) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
    induction g using TensorProduct.inductionOn with
    | tmul b q =>
      rw [polyCoeffMap_tmul, polyCoeffMap_tmul]
      simp only [realFischerForm_apply]
      change cliffordScalarCoord m (cliffordFischerInner (CliffordPolynomial.tmul _ p)
        (CliffordPolynomial.tmul b q)) = cliffordScalarCoord m (cliffordFischerInner
          (CliffordPolynomial.tmul a p) (CliffordPolynomial.tmul _ q))
      rw [cliffordFischerInner_tmul, cliffordFischerInner_tmul, map_smul, map_smul, h]
    | add g₁ g₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add f₁ f₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

private theorem realFischerForm_coeffOuter (i : Fin m) (f g : CliffordPolynomial m) :
    realFischerForm m (coeffOuter i f) g = -realFischerForm m f (coeffInner i g) := by
  have := realFischerForm_polyCoeffMap (L := vectorOuterL (standardBasisVector i))
    (L' := -vectorInnerL (standardBasisVector i)) (fun a b => by
      rw [LinearMap.neg_apply, mul_neg, map_neg]
      exact cliffordScalarCoord_cliffordConj_vectorOuter_mul i a b) f g
  rw [polyCoeffMap_neg, LinearMap.neg_apply, map_neg] at this
  exact this

private theorem realFischerForm_coeffInner (i : Fin m) (f g : CliffordPolynomial m) :
    realFischerForm m (coeffInner i f) g = -realFischerForm m f (coeffOuter i g) := by
  rw [realFischerForm_comm, ← neg_neg (realFischerForm m g (coeffInner i f)),
    ← realFischerForm_coeffOuter, realFischerForm_comm]

private theorem realFischerForm_polyCoordMul (i : Fin m) (f g : CliffordPolynomial m) :
    realFischerForm m (polyCoordMul i f) g = realFischerForm m f (polyPartial i g) := by
  rw [realFischerForm_apply, realFischerForm_apply]
  exact congrArg _ (cliffordFischerInner_polynomialCoordinateMultiplication i f g)

private theorem realFischerForm_polyPartial (i : Fin m) (f g : CliffordPolynomial m) :
    realFischerForm m (polyPartial i f) g = realFischerForm m f (polyCoordMul i g) := by
  rw [realFischerForm_comm, ← realFischerForm_polyCoordMul, realFischerForm_comm]

/-- `[⟨dP, Q⟩]₀ = −[⟨P, x · Q⟩]₀`. -/
theorem realFischerForm_diracOuterOn (f g : CliffordPolynomial m) :
    realFischerForm m (𝔡⁺ f) g = -realFischerForm m f (𝔵⁻ g) := by
  simp only [diracOuterOn, positionInnerOn, LinearMap.sum_apply, map_sum, LinearMap.sum_apply,
    mul_apply_eq_comp, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [realFischerForm_coeffOuter, realFischerForm_polyPartial]

/-- `[⟨d*P, Q⟩]₀ = −[⟨P, x ∧ Q⟩]₀`. -/
theorem realFischerForm_diracInnerOn (f g : CliffordPolynomial m) :
    realFischerForm m (𝔡⁻ f) g = -realFischerForm m f (𝔵⁺ g) := by
  simp only [diracInnerOn, positionOuterOn, LinearMap.sum_apply, map_sum, LinearMap.sum_apply,
    mul_apply_eq_comp, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [realFischerForm_coeffInner, realFischerForm_polyPartial]

/-- **`S` is the adjoint of `Δ̃`**: `[⟨Δ̃P, Q⟩]₀ = [⟨P, SQ⟩]₀`. -/
theorem realFischerForm_modifiedLaplacian (f g : CliffordPolynomial m) :
    realFischerForm m (modifiedLaplacian m f) g = realFischerForm m f (hodgeSandwichOp m g) := by
  rw [modifiedLaplacian_apply, hodgeSandwichOp_apply, map_sub, map_sub, LinearMap.sub_apply,
    realFischerForm_diracInnerOn, realFischerForm_diracOuterOn, realFischerForm_diracOuterOn,
    realFischerForm_diracInnerOn, neg_neg, neg_neg]

/-! ### (13) -/

/-- **`Ker^s_k Δ̃`** [Lav10, p. 8]. -/
abbrev inframonogenicFormSubmodule (m s k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  formKernel m s k (modifiedLaplacian m)

/-- `P^s_k` is finite-dimensional, `m ≥ 1`. -/
theorem finiteDimensional_formPolynomials (hm : 0 < m) (s k : ℕ) :
    FiniteDimensional ℝ (formPolynomials m s k) := by
  have hle : formPolynomials m s k ≤ ⨆ j : Fin (k / 2 + 1),
      (harmonicFormSubmodule m s (k - 2 * j)).map (polynomialRadiusPowerLinearMap j) := by
    intro P hP
    obtain ⟨g, hg, rfl⟩ := exists_formFischer hm hP
    rw [← Fin.sum_univ_eq_sum_range (fun j => polynomialRadiusPower j (g j))]
    exact Submodule.sum_mem _ fun j _ => (le_iSup (fun j : Fin (k / 2 + 1) =>
      (harmonicFormSubmodule m s (k - 2 * j)).map (polynomialRadiusPowerLinearMap j)) j)
      ⟨g j, hg j (mem_range.2 j.2), polynomialRadiusPowerLinearMap_apply _ _⟩
  exact Submodule.finiteDimensional_of_le hle

/-- `dd*P = 0 = d*dP` in degrees `0` and `1`. -/
private theorem dirac_dirac_of_lt_two {k : ℕ} (hk : k < 2) {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) : 𝔡⁺ (𝔡⁻ P) = 0 ∧ 𝔡⁻ (𝔡⁺ P) = 0 := by
  have h0 : ∀ Q ∈ homogeneousCliffordSubmodule m 0, 𝔡⁺ Q = 0 ∧ 𝔡⁻ Q = 0 := fun Q hQ => by
    simp only [diracOuterOn, diracInnerOn, LinearMap.sum_apply, mul_apply_eq_comp]
    exact ⟨sum_eq_zero fun i _ => by rw [polyPartial_eq_zero_of_mem_homogeneous_zero i hQ,
      map_zero], sum_eq_zero fun i _ => by rw [polyPartial_eq_zero_of_mem_homogeneous_zero i hQ,
      map_zero]⟩
  have h1 : 𝔡⁺ P ∈ homogeneousCliffordSubmodule m 0 := by
    have := diracOuterOn_mem_homogeneous univ hP
    rwa [show k - 1 = 0 by omega] at this
  have h2 : 𝔡⁻ P ∈ homogeneousCliffordSubmodule m 0 := by
    have := diracInnerOn_mem_homogeneous univ hP
    rwa [show k - 1 = 0 by omega] at this
  exact ⟨(h0 _ h2).1, (h0 _ h1).2⟩

/-- `Δ̃ = 0` in degrees `0` and `1`. -/
private theorem modifiedLaplacian_of_lt_two {s k : ℕ} (hk : k < 2) {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) : modifiedLaplacian m P = 0 := by
  rw [modifiedLaplacian_apply, (dirac_dirac_of_lt_two hk hP.2).1,
    (dirac_dirac_of_lt_two hk hP.2).2, sub_zero]

/-- **The Fischer splitting for `Δ̃`**: `P^s_{k+2} = Ker^s_{k+2} Δ̃ ⊕ S P^s_k`, `m ≥ 1`; the
two are orthogonal for the real Fischer form, `S` being the adjoint of `Δ̃`. -/
theorem inframonogenic_sup_hodgeSandwichOp (hm : 0 < m) (s k : ℕ) :
    inframonogenicFormSubmodule m s (k + 2) ⊔ (formPolynomials m s k).map (hodgeSandwichOp m) =
        formPolynomials m s (k + 2) ∧
      Disjoint (inframonogenicFormSubmodule m s (k + 2))
        ((formPolynomials m s k).map (hodgeSandwichOp m)) := by
  have := finiteDimensional_formPolynomials hm s (k + 2)
  have := finiteDimensional_formPolynomials hm s k
  have hpos : ∀ v, realFischerForm m v v = 0 → v = 0 := fun v h => realFischerForm_self_eq_zero h
  refine ⟨sup_ker_map_adjoint_eq (realFischerForm m) (realFischerForm m) (modifiedLaplacian m)
    (hodgeSandwichOp m) (formPolynomials m s (k + 2)) (formPolynomials m s k)
    (fun v _ => hpos v) (fun w _ => hpos w)
    (fun v _ w _ => realFischerForm_modifiedLaplacian v w)
    (fun v _ w _ => by rw [realFischerForm_comm, ← realFischerForm_modifiedLaplacian,
      realFischerForm_comm])
    (fun v hv => by have := modifiedLaplacian_mem_form hv; rwa [Nat.add_sub_cancel] at this)
    (fun w hw => hodgeSandwichOp_mem_form hw), ?_⟩
  exact disjoint_ker_map_adjoint (realFischerForm m) (realFischerForm m) (modifiedLaplacian m)
    (hodgeSandwichOp m) (formPolynomials m s (k + 2)) (formPolynomials m s k) (fun v _ => hpos v)
    fun v _ w _ => by rw [realFischerForm_comm, ← realFischerForm_modifiedLaplacian,
      realFischerForm_comm]

/-- `x P^s_k x = S P^s_k`. -/
private theorem map_positionSandwich_formPolynomials (s k : ℕ) :
    (formPolynomials m s k).map (positionSandwich m) =
      (formPolynomials m s k).map (hodgeSandwichOp m) := by
  have h : (formPolynomials m s k).map (positionSandwich m) =
      (formPolynomials m s k).map (((-1 : ℝ) ^ s) • hodgeSandwichOp m) := by
    ext Q
    simp only [Submodule.mem_map, LinearMap.smul_apply]
    exact ⟨fun ⟨P, hP, e⟩ => ⟨P, hP, (positionSandwich_of_mem_grade hP.1).symm.trans e⟩,
      fun ⟨P, hP, e⟩ => ⟨P, hP, (positionSandwich_of_mem_grade hP.1).trans e⟩⟩
  rw [h, Submodule.map_smul _ _ _ (pow_ne_zero _ (by norm_num))]

/-- The pieces `x^p (Ker^t_{n−2p} Δ̃) x^p`, `2p ≤ n`, of `P^t_n`. -/
private abbrev inframonogenicFiber (m t n : ℕ) (p : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  layerRecursionPiece (positionSandwich m) (inframonogenicFormSubmodule m t) n p

/-- **[Lav10, (13)] in `P^t_n`**: `P^t_n = ⨁_{2p ≤ n} x^p (Ker^t_{n−2p} Δ̃) x^p`, `m ≥ 1`. -/
private theorem inframonogenicFiber_spec (hm : 0 < m) (t n : ℕ) :
    ⨆ p, inframonogenicFiber m t n p = formPolynomials m t n ∧
      iSupIndep (inframonogenicFiber m t n) :=
  layerRecursionPiece_spec _ (positionSandwich_injective hm) _ _
    (fun _ hn => le_antisymm inf_le_left fun P hP => ⟨hP, modifiedLaplacian_of_lt_two hn hP⟩)
    (fun n => by
      rw [map_positionSandwich_formPolynomials]; exact inframonogenic_sup_hodgeSandwichOp hm t n) n

/-- **The pieces `x^p (Ker^s_k Δ̃) x^p` of (13)**, for `c = ((s, k), p)`. -/
abbrev inframonogenicFischerPiece (m : ℕ) (c : (ℕ × ℕ) × ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  (inframonogenicFormSubmodule m c.1.1 c.1.2).map (positionSandwich m ^ c.2)

private theorem inframonogenicFischerPiece_le (c : (ℕ × ℕ) × ℕ) :
    inframonogenicFischerPiece m c ≤ formPolynomials m c.1.1 (c.1.2 + 2 * c.2) := by
  rintro _ ⟨P, hP, rfl⟩
  have key : ∀ p, ∀ Q ∈ formPolynomials m c.1.1 c.1.2,
      (positionSandwich m ^ p) Q ∈ formPolynomials m c.1.1 (c.1.2 + 2 * p) := by
    intro p
    induction p with
    | zero => intro Q hQ; simpa using hQ
    | succ p ih =>
      intro Q hQ
      rw [pow_succ', mul_apply_eq_comp]
      exact positionSandwich_mem_form (ih Q hQ)
  exact key c.2 P hP.1

/-- **[Lav10, (13)]**, directness: `P* = ⨁_{s,k,p} x^p (Ker^s_k Δ̃) x^p`, `m ≥ 1`. -/
theorem iSupIndep_inframonogenicFischerPiece (hm : 0 < m) :
    iSupIndep (inframonogenicFischerPiece m) := by
  refine ClassicalAnalysis.iSupIndep_of_fiber (fun c => (c.1.1, c.1.2 + 2 * c.2))
    iSupIndep_formPolynomials inframonogenicFischerPiece_le fun c => ?_
  have := (inframonogenicFiber_spec hm c.1 c.2).2.comp
    (f := fun i : {i : (ℕ × ℕ) × ℕ // (i.1.1, i.1.2 + 2 * i.2) = c} => i.1.2) fun a b hab => by
      have h := a.2.trans b.2.symm
      simp only [Prod.mk.injEq] at h
      have hab' : a.1.2 = b.1.2 := hab
      exact Subtype.ext (Prod.ext (Prod.ext h.1 (by omega)) hab')
  refine this.mono fun i => ?_
  obtain ⟨⟨⟨s, k⟩, p⟩, hi⟩ := i
  subst hi
  change _ ≤ layerRecursionPiece _ _ (k + 2 * p) p
  rw [layerRecursionPiece, ite_eq_left (by omega), Nat.add_sub_cancel]

/-- **[Lav10, (13)]**, spanning, `m ≥ 1`. -/
theorem iSup_inframonogenicFischerPiece (hm : 0 < m) :
    ⨆ c, inframonogenicFischerPiece m c = ⊤ := by
  rw [eq_top_iff, ← iSup_formPolynomials]
  refine iSup_le fun c => ?_
  rw [← (inframonogenicFiber_spec hm c.1 c.2).1]
  refine iSup_le fun p => ?_
  unfold inframonogenicFiber layerRecursionPiece
  split_ifs with h
  · exact le_iSup (inframonogenicFischerPiece m) ((c.1, c.2 - 2 * p), p)
  · exact bot_le

/-! ### Theorem 4 -/

section Theorem4

variable {s n : ℕ}

/-- **[Lav10, proof of Theorem 4 (b)]**: `Δ̃ (x ∧ x · P) = −2c₁(c₂ + 1)P` and
`Δ̃ (x · x ∧ P) = 2(c₁ + 1)c₂ P` for `P ∈ H^s_n`, `c₁ = n + s`, `c₂ = n + m − s`. -/
theorem modifiedLaplacian_positionOuterInner {P : CliffordPolynomial m}
    (hP : P ∈ hodgeDeRhamSubmodule m s n) :
    modifiedLaplacian m (𝔵⁺ (𝔵⁻ P)) = (-2 * ((n : ℝ) + s) * ((n : ℝ) + m - s + 1)) • P ∧
      modifiedLaplacian m (𝔵⁻ (𝔵⁺ P)) = (2 * ((n : ℝ) + s + 1) * ((n : ℝ) + m - s)) • P := by
  have hF := hodgeDeRham_le_formPolynomials _ _ hP
  obtain ⟨-, hd, hδ⟩ := mem_hodgeDeRham_iff_form.1 hP
  constructor
  · rw [modifiedLaplacian_apply, diracOuterOn_positionOuterOn,
      diracOuterOn_positionInnerOn_of_mem hP,
      diracInnerOn_positionOuterOn_positionInnerOn hF, hδ, map_zero, map_zero, add_zero]
    simp only [map_neg, map_smul, diracInnerOn_positionOuterOn_of_mem hP,
      diracOuterOn_positionInnerOn_of_mem hP]
    module
  · rw [modifiedLaplacian_apply, diracOuterOn_positionInnerOn_positionOuterOn hF, hd, map_zero,
      map_zero, add_zero, diracInnerOn_positionInnerOn, diracInnerOn_positionOuterOn_of_mem hP]
    simp only [map_neg, map_smul, diracInnerOn_positionOuterOn_of_mem hP,
      diracOuterOn_positionInnerOn_of_mem hP]
    module

/-- **`(c₁ + 1)c₂ x ∧ x · + (c₂ + 1)c₁ x · x ∧`** on `H^s_n`, `c₁ = n + s`, `c₂ = n + m − s`
[Lav10, Theorem 4]. -/
def inframonogenicWMap (m s n : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  ((((n : ℝ) + s) + 1) * ((n : ℝ) + m - s)) • (positionOuterOn univ * positionInnerOn univ) +
    ((((n : ℝ) + m - s) + 1) * ((n : ℝ) + s)) • (positionInnerOn univ * positionOuterOn univ)

private theorem inframonogenicWMap_apply (s n : ℕ) (P : CliffordPolynomial m) :
    inframonogenicWMap m s n P = ((((n : ℝ) + s) + 1) * ((n : ℝ) + m - s)) • 𝔵⁺ (𝔵⁻ P) +
      ((((n : ℝ) + m - s) + 1) * ((n : ℝ) + s)) • 𝔵⁻ (𝔵⁺ P) :=
  rfl

/-- **`W̃^s_k = ((c₁ + 1)c₂ x ∧ x · + (c₂ + 1)c₁ x · x ∧) H^s_{k−2}`** for `1 ≤ s ≤ m − 1`,
`k ≥ 2`, and `0` otherwise [Lav10, Theorem 4]. -/
def inframonogenicWSubmodule (m s k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  if 1 ≤ s ∧ s + 1 ≤ m ∧ 2 ≤ k then
    (hodgeDeRhamSubmodule m s (k - 2)).map (inframonogenicWMap m s (k - 2)) else ⊥

/-- The pieces of [Lav10, Theorem 4 (i)]: `H^s_k`, `x ∧ H^{s−1}_{k−1}`, `x · H^{s+1}_{k−1}`,
`W̃^s_k`. -/
abbrev inframonogenicPieces (m s k : ℕ) : Fin 4 → Submodule ℝ (CliffordPolynomial m) :=
  ![hodgeDeRhamSubmodule m s k, hodgeUSubmodule m s k, hodgeVSubmodule m s k,
    inframonogenicWSubmodule m s k]

private theorem modifiedLaplacian_inframonogenicWMap {P : CliffordPolynomial m}
    (hP : P ∈ hodgeDeRhamSubmodule m s n) :
    modifiedLaplacian m (inframonogenicWMap m s n P) = 0 := by
  obtain ⟨h1, h2⟩ := modifiedLaplacian_positionOuterInner hP
  rw [inframonogenicWMap_apply, map_add, map_smul, map_smul, h1, h2, smul_smul, smul_smul,
    ← add_smul]
  convert zero_smul ℝ P using 2
  ring

private theorem positionOuterInner_mem_form {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s n) : 𝔵⁺ (𝔵⁻ P) ∈ formPolynomials m s (n + 2) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [positionInnerOn_of_mem_grade_zero hP.1, map_zero]; exact zero_mem _
  have := positionOuterOn_mem_form (positionInnerOn_mem_form hP)
  rwa [Nat.sub_add_cancel hs] at this

private theorem positionInnerOuter_mem_form {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s n) : 𝔵⁻ (𝔵⁺ P) ∈ formPolynomials m s (n + 2) := by
  have := positionInnerOn_mem_form (positionOuterOn_mem_form hP)
  rwa [Nat.add_sub_cancel] at this

private theorem inframonogenicWMap_mem_form {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s n) : inframonogenicWMap m s n P ∈ formPolynomials m s (n + 2) :=
  add_mem (Submodule.smul_mem _ _ (positionOuterInner_mem_form hP))
    (Submodule.smul_mem _ _ (positionInnerOuter_mem_form hP))

private theorem modifiedLaplacian_eq_zero_of_hodgeDeRham {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ hodgeDeRhamSubmodule m s k) : modifiedLaplacian m P = 0 := by
  obtain ⟨-, hd, hδ⟩ := mem_hodgeDeRham_iff_form.1 hP
  rw [modifiedLaplacian_apply, hd, hδ, map_zero, map_zero, sub_zero]

/-- **[Lav10, Theorem 4]**: the four pieces lie in `Ker^s_k Δ̃`. -/
theorem inframonogenicPieces_le (i : Fin 4) {k : ℕ} :
    inframonogenicPieces m s k i ≤ inframonogenicFormSubmodule m s k := by
  fin_cases i
  · exact fun P hP => ⟨hodgeDeRham_le_formPolynomials _ _ hP,
      modifiedLaplacian_eq_zero_of_hodgeDeRham hP⟩
  · change hodgeUSubmodule m s k ≤ _
    unfold hodgeUSubmodule
    split_ifs with h
    · rintro _ ⟨Q, hQ, rfl⟩
      refine ⟨(mem_harmonicFormSubmodule.1 (hodgeUSubmodule_le s k
        (by rw [hodgeUSubmodule, ite_eq_left h]; exact ⟨Q, hQ, rfl⟩))).1, ?_⟩
      change modifiedLaplacian m (𝔵⁺ Q) = 0
      rw [modifiedLaplacian_apply, diracOuterOn_positionOuterOn_of_mem hQ,
        diracInnerOn_positionOuterOn_of_mem hQ, map_zero, map_smul,
        (mem_hodgeDeRham_iff_form.1 hQ).2.1, smul_zero, sub_zero]
    · exact bot_le
  · change hodgeVSubmodule m s k ≤ _
    unfold hodgeVSubmodule
    split_ifs with h
    · rintro _ ⟨Q, hQ, rfl⟩
      refine ⟨(mem_harmonicFormSubmodule.1 (hodgeVSubmodule_le s k
        (by rw [hodgeVSubmodule, ite_eq_left h]; exact ⟨Q, hQ, rfl⟩))).1, ?_⟩
      change modifiedLaplacian m (𝔵⁻ Q) = 0
      rw [modifiedLaplacian_apply, diracInnerOn_positionInnerOn_of_mem hQ,
        diracOuterOn_positionInnerOn_of_mem hQ, map_zero, map_smul,
        (mem_hodgeDeRham_iff_form.1 hQ).2.2, smul_zero, sub_zero]
    · exact bot_le
  · change inframonogenicWSubmodule m s k ≤ _
    unfold inframonogenicWSubmodule
    split_ifs with h
    · rintro _ ⟨Q, hQ, rfl⟩
      refine ⟨?_, modifiedLaplacian_inframonogenicWMap hQ⟩
      have := inframonogenicWMap_mem_form (hodgeDeRham_le_formPolynomials _ _ hQ)
      rwa [Nat.sub_add_cancel h.2.2] at this
    · exact bot_le

private theorem inframonogenicWMap_formOrthogonalAction (s n : ℕ)
    (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) :
    inframonogenicWMap m s n (formOrthogonalAction A P) =
      formOrthogonalAction A (inframonogenicWMap m s n P) := by
  simp only [inframonogenicWMap_apply, map_add, map_smul, positionOuterOn_formOrthogonalAction,
    positionInnerOn_formOrthogonalAction]

private theorem hodgeX_mul_hodgeXStar_apply (P : CliffordPolynomial m) :
    (hodgeX m * hodgeXStar m) P = 𝔵⁺ (𝔵⁻ P) := by
  simp [hodgeX, hodgeXStar]

private theorem hodgeXStar_mul_hodgeX_apply (P : CliffordPolynomial m) :
    (hodgeXStar m * hodgeX m) P = 𝔵⁻ (𝔵⁺ P) := by
  simp [hodgeX, hodgeXStar]

/-- `W̃` is injective on `H^s_n` for `1 ≤ s ≤ m − 1`, `m ≥ 1`. -/
private theorem injOn_inframonogenicWMap (hm : 0 < m) (hs : 1 ≤ s) (hsm : s + 1 ≤ m) :
    Set.InjOn (inframonogenicWMap m s n) (hodgeDeRhamSubmodule m s n) := by
  intro a ha b hb hab
  rw [← sub_eq_zero]
  have hc := sub_mem ha hb
  have h0 : inframonogenicWMap m s n (a - b) = 0 := by rw [map_sub, hab, sub_self]
  set α : ℝ := (((n : ℝ) + s) + 1) * ((n : ℝ) + m - s)
  set β : ℝ := (((n : ℝ) + m - s) + 1) * ((n : ℝ) + s)
  have hα : α ≠ 0 := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have : (s : ℝ) + 1 ≤ m := by exact_mod_cast hsm
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    exact mul_ne_zero (by linarith) (by linarith)
  rw [inframonogenicWMap_apply] at h0
  have he : 𝔵⁺ (𝔵⁻ (α • (a - b))) = 𝔵⁻ (𝔵⁺ ((-β) • (a - b))) := by
    simp only [map_smul]
    linear_combination (norm := module) h0
  have h1 := positionOuterOn_positionInnerOn_eq_zero_of_eq (Submodule.smul_mem _ _ hc)
    (Submodule.smul_mem _ _ hc) he
  rw [map_smul, map_smul] at h1
  have h2 : (hodgeOmega m (.xxStar 0)) (a - b) = 0 := by
    rw [hodgeOmega, pow_one, hodgeX_mul_hodgeXStar_apply]
    exact (smul_eq_zero.1 h1).resolve_left hα
  exact injOn_hodgeOmega hm (fun h => by omega) (fun h => by omega) hc (zero_mem _)
    (h2.trans (map_zero _).symm)

private theorem indices_of_inframonogenicWSubmodule_ne_bot {k : ℕ}
    (h : inframonogenicWSubmodule m s k ≠ ⊥) :
    1 ≤ s ∧ s + 1 ≤ m ∧ 2 ≤ k := by
  by_contra hc
  exact h (by rw [inframonogenicWSubmodule, ite_eq_right hc])

/-- **[Lav10, Theorem 4]**: the nonzero pieces of `Ker^s_k Δ̃` are copies of `H^s_k`,
`H^{s−1}_{k−1}`, `H^{s+1}_{k−1}`, `H^s_{k−2}`, `m ≥ 1`. -/
theorem isHodgeDeRhamCopy_inframonogenicPieces (hm : 0 < m) {k : ℕ} (i : Fin 4)
    (h : inframonogenicPieces m s k i ≠ ⊥) :
    IsHodgeDeRhamCopy m (hodgePieceIndex s k i).1 (hodgePieceIndex s k i).2
      (inframonogenicPieces m s k i) := by
  fin_cases i <;> simp only [hodgePieceIndex, inframonogenicPieces, Fin.zero_eta, Fin.isValue,
    Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢
  · exact isHodgeDeRhamCopy_self s k
  · obtain ⟨hs, hk, hsm⟩ := indices_of_hodgeUSubmodule_ne_bot h
    exact isHodgeDeRhamCopy_of_equiv (hodgeUEquiv hs hsm hk)
      (hodgeUEquiv_formOrthogonalAction hs hsm hk)
  · have hk := indices_of_hodgeVSubmodule_ne_bot h
    exact isHodgeDeRhamCopy_of_equiv (hodgeVEquiv hk) (hodgeVEquiv_formOrthogonalAction hk)
  · obtain ⟨hs, hsm, hk⟩ := indices_of_inframonogenicWSubmodule_ne_bot h
    rw [inframonogenicWSubmodule, ite_eq_left ⟨hs, hsm, hk⟩]
    exact isHodgeDeRhamCopy_map _ (inframonogenicWMap_formOrthogonalAction s (k - 2))
      (injOn_inframonogenicWMap hm hs hsm)

/-- **[Lav10, Theorem 4 (i)]**: the pieces of `Ker^s_k Δ̃` are irreducible, `m ≥ 1`. -/
theorem isFormIrreducible_inframonogenicPieces (hm : 0 < m) {k : ℕ} (i : Fin 4) :
    IsFormIrreducible (inframonogenicPieces m s k i) := by
  by_cases h : inframonogenicPieces m s k i = ⊥
  · intro U hU _
    exact Or.inl (le_bot_iff.1 (h ▸ hU))
  · exact (isHodgeDeRhamCopy_inframonogenicPieces hm i h).isFormIrreducible hm

/-- **[Lav10, Theorem 4 (i)]**: the pieces of `Ker^s_k Δ̃` are pairwise inequivalent, `m ≥ 1`. -/
theorem formPairwiseInequivalent_inframonogenicPieces (hm : 0 < m) (s k : ℕ) :
    FormPairwiseInequivalent (inframonogenicPieces m s k) := by
  refine formPairwiseInequivalent_of_isHodgeDeRhamCopy hm (hodgePieceIndex s k)
    (isHodgeDeRhamCopy_inframonogenicPieces hm) fun i j hij hi hj => ?_
  have hU := fun h => indices_of_hodgeUSubmodule_ne_bot (m := m) (s := s) (k := k) h
  have hV := fun h => indices_of_hodgeVSubmodule_ne_bot (m := m) (s := s) (k := k) h
  have hW := fun h => indices_of_inframonogenicWSubmodule_ne_bot (m := m) (s := s) (k := k) h
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (simp only [hodgePieceIndex, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, Prod.mk.injEq, not_and]
       first
       | (have := hU hi; omega) | (have := hU hj; omega) | (have := hV hi; omega)
       | (have := hV hj; omega) | (have := hW hi; omega) | (have := hW hj; omega))

/-- **[Lav10, Theorem 4 (i)]**, directness: `H^s_k`, `x ∧ H^{s−1}_{k−1}`, `x · H^{s+1}_{k−1}`,
`W̃^s_k` are independent, `m ≥ 1`. -/
theorem iSupIndep_inframonogenicPieces (hm : 0 < m) (s k : ℕ) :
    iSupIndep (inframonogenicPieces m s k) := by
  classical
  refine ClassicalAnalysis.iSupIndep_of_le_finset_sup (iSupIndep_hodgeOmegaPiece hm)
    (![{((s, k), .one)}, {((s - 1, k - 1), .x 0)}, {((s + 1, k - 1), .xStar 0)},
      {((s, k - 2), .xxStar 0), ((s, k - 2), .xStarX 0)}])
    (fun i j hij => ?_) fun i => ?_
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, sup_singleton]
      change hodgeDeRhamSubmodule m s k ≤ (hodgeDeRhamSubmodule m s k).map (1 : Module.End ℝ _)
      rw [Module.End.one_eq_id, Submodule.map_id]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, sup_singleton]
      change hodgeUSubmodule m s k ≤ (hodgeDeRhamSubmodule m (s - 1) (k - 1)).map
        (hodgeX m * (hodgeXStar m * hodgeX m) ^ 0)
      rw [pow_zero, mul_one, hodgeX, Submodule.map_neg]
      unfold hodgeUSubmodule
      split_ifs <;> simp
    · simp only [Fin.reduceFinMk, Matrix.cons_val, sup_singleton]
      change hodgeVSubmodule m s k ≤ (hodgeDeRhamSubmodule m (s + 1) (k - 1)).map
        (hodgeXStar m * (hodgeX m * hodgeXStar m) ^ 0)
      rw [pow_zero, mul_one, hodgeXStar, Submodule.map_neg]
      unfold hodgeVSubmodule
      split_ifs <;> simp
    · simp only [Fin.reduceFinMk, Matrix.cons_val, sup_insert, sup_singleton]
      change inframonogenicWSubmodule m s k ≤ _
      unfold inframonogenicWSubmodule
      split_ifs
      · rintro _ ⟨Q, hQ, rfl⟩
        rw [inframonogenicWMap_apply]
        refine Submodule.add_mem_sup (Submodule.smul_mem _ _ ⟨Q, hQ, ?_⟩)
          (Submodule.smul_mem _ _ ⟨Q, hQ, ?_⟩)
        · change ((hodgeX m * hodgeXStar m) ^ (0 + 1)) Q = _
          rw [zero_add, pow_one, hodgeX_mul_hodgeXStar_apply]
        · change ((hodgeXStar m * hodgeX m) ^ (0 + 1)) Q = _
          rw [zero_add, pow_one, hodgeXStar_mul_hodgeX_apply]
      · exact bot_le

end Theorem4

/-! ### Theorem 4: spanning -/

section Spanning

private theorem hodgeSandwichOp_eq :
    hodgeSandwichOp m = hodgeXStar m * hodgeX m - hodgeX m * hodgeXStar m :=
  LinearMap.ext fun P => by
    simp [hodgeSandwichOp_apply, hodgeX, hodgeXStar]

private theorem ring_words {R : Type*} [Ring R] {X Y : R} (hXX : X * X = 0) (hYY : Y * Y = 0)
    (p : ℕ) :
    (Y * X - X * Y) * (X * (Y * X) ^ p) = -(X * (Y * X) ^ (p + 1)) ∧
      (Y * X - X * Y) * (Y * (X * Y) ^ p) = Y * (X * Y) ^ (p + 1) ∧
      (Y * X - X * Y) * (X * Y) ^ (p + 1) = -(X * Y) ^ (p + 1 + 1) ∧
      (Y * X - X * Y) * (Y * X) ^ (p + 1) = (Y * X) ^ (p + 1 + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_mul, pow_succ', show Y * X * (X * (Y * X) ^ p) = 0 by
      rw [mul_assoc, ← mul_assoc X X, hXX, zero_mul, mul_zero], zero_sub]
    simp only [mul_assoc]
  · rw [sub_mul, pow_succ', show X * Y * (Y * (X * Y) ^ p) = 0 by
      rw [mul_assoc, ← mul_assoc Y Y, hYY, zero_mul, mul_zero], sub_zero]
    simp only [mul_assoc]
  · have e : Y * X * (X * Y) ^ (p + 1) = Y * (X * X) * Y * (X * Y) ^ p := by
      rw [pow_succ']; noncomm_ring
    rw [sub_mul, e, hXX, mul_zero, zero_mul, zero_mul, zero_sub, ← pow_succ' (X * Y) (p + 1)]
  · have e : X * Y * (Y * X) ^ (p + 1) = X * (Y * Y) * X * (Y * X) ^ p := by
      rw [pow_succ']; noncomm_ring
    rw [sub_mul, e, hYY, mul_zero, zero_mul, zero_mul, sub_zero, ← pow_succ' (Y * X) (p + 1)]

/-- `S` lengthens the words of `Ω`: `S x(x*x)^p = −x(x*x)^{p+1}`, `S x*(xx*)^p = x*(xx*)^{p+1}`,
`S (xx*)^{p+1} = −(xx*)^{p+2}`, `S (x*x)^{p+1} = (x*x)^{p+2}`. -/
theorem hodgeSandwichOp_mul_hodgeOmega (p : ℕ) :
    hodgeSandwichOp m * hodgeOmega m (.x p) = -hodgeOmega m (.x (p + 1)) ∧
      hodgeSandwichOp m * hodgeOmega m (.xStar p) = hodgeOmega m (.xStar (p + 1)) ∧
      hodgeSandwichOp m * hodgeOmega m (.xxStar p) = -hodgeOmega m (.xxStar (p + 1)) ∧
      hodgeSandwichOp m * hodgeOmega m (.xStarX p) = hodgeOmega m (.xStarX (p + 1)) := by
  rw [hodgeSandwichOp_eq]
  exact ring_words (R := Module.End ℝ (CliffordPolynomial m)) hodgeX_mul_self hodgeXStar_mul_self p

private theorem hodgeOmega_x_mem_form {t d : ℕ} (p : ℕ) {Q : CliffordPolynomial m}
    (hQ : Q ∈ hodgeDeRhamSubmodule m t d) :
    hodgeOmega m (.x p) Q ∈ formPolynomials m (t + 1) (d + 2 * p + 1) := by
  rw [hodgeOmega_x_apply, polynomialRadiusPowerLinearMap_apply]
  have := polynomialRadiusPower_mem_form p (neg_mem
    (positionOuterOn_mem_form (hodgeDeRham_le_formPolynomials _ _ hQ)))
  rw [show d + 1 + 2 * p = d + 2 * p + 1 by omega] at this
  exact Submodule.smul_mem _ _ this

private theorem hodgeOmega_xStar_mem_form {t d : ℕ} (p : ℕ) {Q : CliffordPolynomial m}
    (hQ : Q ∈ hodgeDeRhamSubmodule m t d) :
    hodgeOmega m (.xStar p) Q ∈ formPolynomials m (t - 1) (d + 2 * p + 1) := by
  rw [hodgeOmega_xStar_apply, polynomialRadiusPowerLinearMap_apply]
  have := polynomialRadiusPower_mem_form p (neg_mem
    (positionInnerOn_mem_form (hodgeDeRham_le_formPolynomials _ _ hQ)))
  rw [show d + 1 + 2 * p = d + 2 * p + 1 by omega] at this
  exact Submodule.smul_mem _ _ this

private theorem hodgeOmega_xxStar_mem_form {t d : ℕ} (p : ℕ) {Q : CliffordPolynomial m}
    (hQ : Q ∈ hodgeDeRhamSubmodule m t d) :
    hodgeOmega m (.xxStar p) Q ∈ formPolynomials m t (d + 2 * p + 2) := by
  rw [hodgeOmega_xxStar_apply, polynomialRadiusPowerLinearMap_apply]
  have := polynomialRadiusPower_mem_form p
    (positionOuterInner_mem_form (hodgeDeRham_le_formPolynomials _ _ hQ))
  rw [show d + 2 + 2 * p = d + 2 * p + 2 by omega] at this
  exact Submodule.smul_mem _ _ this

private theorem hodgeOmega_xStarX_mem_form {t d : ℕ} (p : ℕ) {Q : CliffordPolynomial m}
    (hQ : Q ∈ hodgeDeRhamSubmodule m t d) :
    hodgeOmega m (.xStarX p) Q ∈ formPolynomials m t (d + 2 * p + 2) := by
  rw [hodgeOmega_xStarX_apply, polynomialRadiusPowerLinearMap_apply]
  have := polynomialRadiusPower_mem_form p
    (positionInnerOuter_mem_form (hodgeDeRham_le_formPolynomials _ _ hQ))
  rw [show d + 2 + 2 * p = d + 2 * p + 2 by omega] at this
  exact Submodule.smul_mem _ _ this

private theorem radialFormPiece_zero' (S : Submodule ℝ (CliffordPolynomial m)) :
    radialFormPiece S 0 = S := by
  have : polynomialRadiusPowerLinearMap (n := m) 0 = LinearMap.id :=
    LinearMap.ext fun P => by
      rw [polynomialRadiusPowerLinearMap_apply, polynomialRadiusPower_zero]; rfl
  rw [radialFormPiece, this, Submodule.map_id]

/-- **[Lav10, proof of Theorem 4 (c)]**: `P^s_{k+2} = (H ⊕ x ∧ H ⊕ x · H ⊕ W̃) + S P^s_k`, `m ≥ 1`,
from Theorem 1. -/
theorem formPolynomials_le_inframonogenicPieces_sup (hm : 0 < m) (s n : ℕ) :
    formPolynomials m s (n + 2) ≤
      (⨆ i, inframonogenicPieces m s (n + 2) i) ⊔
        (formPolynomials m s n).map (hodgeSandwichOp m) := by
  set Qs := (⨆ i, inframonogenicPieces m s (n + 2) i) ⊔
    (formPolynomials m s n).map (hodgeSandwichOp m)
  have hpiece : ∀ i, inframonogenicPieces m s (n + 2) i ≤ Qs := fun i =>
    le_sup_of_le_left (le_iSup (inframonogenicPieces m s (n + 2)) i)
  have hS : ∀ R ∈ formPolynomials m s n, hodgeSandwichOp m R ∈ Qs := fun R hR =>
    Submodule.mem_sup_right ⟨R, hR, rfl⟩
  have hX := fun p => (hodgeSandwichOp_mul_hodgeOmega (m := m) p).1
  have hXs := fun p => (hodgeSandwichOp_mul_hodgeOmega (m := m) p).2.1
  have hXX := fun p => (hodgeSandwichOp_mul_hodgeOmega (m := m) p).2.2.1
  have hXsX := fun p => (hodgeSandwichOp_mul_hodgeOmega (m := m) p).2.2.2
  have hSw : ∀ (w w' : HodgeWord) (c : ℝ),
      (∀ Q, hodgeSandwichOp m (hodgeOmega m w Q) = c • hodgeOmega m w' Q) →
      c ≠ 0 → ∀ Q, hodgeOmega m w Q ∈ formPolynomials m s n → hodgeOmega m w' Q ∈ Qs := by
    intro w w' c h hc Q hQ
    have e := h Q
    have : hodgeOmega m w' Q = c⁻¹ • hodgeSandwichOp m (hodgeOmega m w Q) := by
      rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (hS _ hQ)
  -- the two halves of `Z^s_{n+2}`
  have hw : ∀ Q ∈ hodgeDeRhamSubmodule m s n, 𝔵⁺ (𝔵⁻ Q) ∈ Qs ∧ 𝔵⁻ (𝔵⁺ Q) ∈ Qs := by
    intro Q hQ
    have hF := hodgeDeRham_le_formPolynomials _ _ hQ
    have hSQ := hS Q hF
    rw [hodgeSandwichOp_apply] at hSQ
    rcases Nat.lt_or_ge m s with hms | hsm
    · rw [eq_zero_of_mem_gradePolynomials_of_lt hms hF.1]
      simp only [map_zero, zero_mem, and_self]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have h0 : 𝔵⁺ (𝔵⁻ Q) = 0 := by rw [positionInnerOn_of_mem_grade_zero hF.1, map_zero]
      rw [h0, sub_zero] at hSQ
      exact ⟨h0 ▸ zero_mem _, hSQ⟩
    rcases hsm.lt_or_eq with hsm | heq
    · set α : ℝ := (((n : ℝ) + s) + 1) * ((n : ℝ) + m - s)
      set β : ℝ := (((n : ℝ) + m - s) + 1) * ((n : ℝ) + s)
      have hαβ : α + β ≠ 0 := by
        have : (1 : ℝ) ≤ s := by exact_mod_cast hs
        have : (s : ℝ) + 1 ≤ m := by exact_mod_cast hsm
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        have : 0 < α := mul_pos (by linarith) (by linarith)
        have : 0 < β := mul_pos (by linarith) (by linarith)
        linarith
      have hW : inframonogenicWMap m s n Q ∈ Qs := hpiece 3 (by
        change _ ∈ inframonogenicWSubmodule m s (n + 2)
        rw [inframonogenicWSubmodule, ite_eq_left ⟨hs, hsm, by omega⟩, Nat.add_sub_cancel]
        exact ⟨Q, hQ, rfl⟩)
      rw [inframonogenicWMap_apply] at hW
      have h1 : 𝔵⁺ (𝔵⁻ Q) = (α + β)⁻¹ • (α • 𝔵⁺ (𝔵⁻ Q) + β • 𝔵⁻ (𝔵⁺ Q) -
          β • (𝔵⁻ (𝔵⁺ Q) - 𝔵⁺ (𝔵⁻ Q))) := by
        rw [show α • 𝔵⁺ (𝔵⁻ Q) + β • 𝔵⁻ (𝔵⁺ Q) - β • (𝔵⁻ (𝔵⁺ Q) - 𝔵⁺ (𝔵⁻ Q)) =
          (α + β) • 𝔵⁺ (𝔵⁻ Q) by module, smul_smul, inv_mul_cancel₀ hαβ, one_smul]
      have hm1 : 𝔵⁺ (𝔵⁻ Q) ∈ Qs := by
        rw [h1]; exact Submodule.smul_mem _ _ (sub_mem hW (Submodule.smul_mem _ _ hSQ))
      refine ⟨hm1, ?_⟩
      rw [show 𝔵⁻ (𝔵⁺ Q) = (𝔵⁻ (𝔵⁺ Q) - 𝔵⁺ (𝔵⁻ Q)) + 𝔵⁺ (𝔵⁻ Q) by abel]
      exact add_mem hSQ hm1
    · have h0 : 𝔵⁻ (𝔵⁺ Q) = 0 := by
        rw [positionOuterOn_of_mem_grade_top (heq ▸ hF.1), map_zero]
      rw [h0, zero_sub] at hSQ
      exact ⟨by simpa using neg_mem hSQ, h0 ▸ zero_mem _⟩
  intro P hP
  obtain ⟨h, hh, u, v, z, hu, hv, hz, rfl⟩ := exists_hodgeFischer hm hP
  refine add_mem (hpiece 0 hh) (Submodule.sum_mem _ fun j _ => add_mem (add_mem ?_ ?_) ?_)
  · have h' := hu j
    rcases j with _ | p
    · rw [radialFormPiece_zero'] at h'; exact hpiece 1 h'
    by_cases hc : 1 ≤ s ∧ 1 ≤ n + 2 - 2 * (p + 1)
    · rw [radialFormPiece_hodgeU_eq hc.1 hc.2] at h'
      obtain ⟨Q, hQ, hQu⟩ := h'
      rw [← hQu]
      refine hSw (.x p) (.x (p + 1)) (-1) (fun Q => by
        have := LinearMap.congr_fun (hX p) Q
        rw [mul_apply_eq_comp, LinearMap.neg_apply] at this
        rw [this]
        exact (neg_one_smul ℝ _).symm) (by norm_num) Q ?_
      have := hodgeOmega_x_mem_form p hQ
      rwa [Nat.sub_add_cancel hc.1, show n + 2 - 2 * (p + 1) - 1 + 2 * p + 1 = n by omega] at this
    · rw [hodgeUSubmodule, ite_eq_right hc] at h'
      simp only [radialFormPiece, Submodule.map_bot, Submodule.mem_bot] at h'
      rw [h']; exact zero_mem _
  · have h' := hv j
    rcases j with _ | p
    · rw [radialFormPiece_zero'] at h'; exact hpiece 2 h'
    by_cases hc : 1 ≤ n + 2 - 2 * (p + 1)
    · rw [radialFormPiece_hodgeV_eq hc] at h'
      obtain ⟨Q, hQ, hQu⟩ := h'
      rw [← hQu]
      refine hSw (.xStar p) (.xStar (p + 1)) 1 (fun Q => by
        have := LinearMap.congr_fun (hXs p) Q
        rw [mul_apply_eq_comp] at this
        rw [this, one_smul]) one_ne_zero Q ?_
      have := hodgeOmega_xStar_mem_form p hQ
      rwa [Nat.add_sub_cancel, show n + 2 - 2 * (p + 1) - 1 + 2 * p + 1 = n by omega] at this
    · rw [hodgeVSubmodule, ite_eq_right hc] at h'
      simp only [radialFormPiece, Submodule.map_bot, Submodule.mem_bot] at h'
      rw [h']; exact zero_mem _
  · have h' := hz j
    by_cases hc : 2 ≤ n + 2 - 2 * j
    swap
    · rw [hodgeZSubmodule, ite_eq_right hc] at h'
      simp only [radialFormPiece, Submodule.map_bot, Submodule.mem_bot] at h'
      rw [h']; exact zero_mem _
    rcases j with _ | p
    · rw [radialFormPiece_zero', (hodgeZSubmodule_eq_sup hm hc).1, Submodule.mem_sup] at h'
      obtain ⟨_, ⟨Q₁, hQ₁, rfl⟩, _, ⟨Q₂, hQ₂, rfl⟩, hz0⟩ := h'
      rw [← hz0, hodgeX_mul_hodgeXStar_apply, hodgeXStar_mul_hodgeX_apply]
      simp only [mul_zero, Nat.sub_zero, Nat.add_sub_cancel] at hQ₁ hQ₂
      exact add_mem (hw Q₁ hQ₁).1 (hw Q₂ hQ₂).2
    · rw [(radialFormPiece_hodgeZ_eq hm hc (p + 1)).1, Submodule.mem_sup] at h'
      obtain ⟨_, ⟨Q₁, hQ₁, rfl⟩, _, ⟨Q₂, hQ₂, rfl⟩, hz0⟩ := h'
      rw [← hz0]
      refine add_mem (hSw (.xxStar p) (.xxStar (p + 1)) (-1) (fun Q => by
        have := LinearMap.congr_fun (hXX p) Q
        rw [mul_apply_eq_comp, LinearMap.neg_apply] at this
        rw [this]
        exact (neg_one_smul ℝ _).symm)
        (by norm_num) Q₁ ?_) (hSw (.xStarX p) (.xStarX (p + 1)) 1 (fun Q => by
        have := LinearMap.congr_fun (hXsX p) Q
        rw [mul_apply_eq_comp] at this
        rw [this, one_smul])
        one_ne_zero Q₂ ?_)
      · have := hodgeOmega_xxStar_mem_form p hQ₁
        rwa [show n + 2 - 2 * (p + 1) - 2 + 2 * p + 2 = n by omega] at this
      · have := hodgeOmega_xStarX_mem_form p hQ₂
        rwa [show n + 2 - 2 * (p + 1) - 2 + 2 * p + 2 = n by omega] at this

private theorem inframonogenic_le_iSup_of_lt_two {s k : ℕ} (hk : k < 2) :
    inframonogenicFormSubmodule m s k ≤ ⨆ i, inframonogenicPieces m s k i := by
  intro P hP
  obtain ⟨hF, -⟩ := hP
  have hH : P ∈ harmonicFormSubmodule m s k := by
    refine mem_harmonicFormSubmodule.2 ⟨hF, ?_⟩
    obtain ⟨e1, e2⟩ := dirac_dirac_of_lt_two hk hF.2
    have := diracOuter_diracInner_add P
    rw [e1, e2, add_zero, eq_comm, neg_eq_zero] at this
    exact this
  rw [← (hodge_decomposition s k).2] at hH
  have hle : ∀ (j : Fin 4) (V : Submodule ℝ (CliffordPolynomial m)),
      inframonogenicPieces m s k j = V → V ≤ ⨆ i, inframonogenicPieces m s k i :=
    fun j V h => h ▸ le_iSup (inframonogenicPieces m s k) j
  refine (iSup_le fun i => ?_ : ⨆ i, hodgePieces m s k i ≤ _) hH
  fin_cases i <;> simp only [hodgePieces, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact hle 0 _ (by simp [inframonogenicPieces])
  · exact hle 1 _ (by simp [inframonogenicPieces])
  · exact hle 2 _ (by simp [inframonogenicPieces])
  · rw [hodgeWSubmodule_of_lt hk]; exact bot_le

private theorem inframonogenic_le_iSup_add_two (hm : 0 < m) (s n : ℕ) :
    inframonogenicFormSubmodule m s (n + 2) ≤ ⨆ i, inframonogenicPieces m s (n + 2) i := by
  intro P hP
  obtain ⟨hF, hΔ⟩ := hP
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    Submodule.mem_sup.1 (formPolynomials_le_inframonogenicPieces_sup hm s n hF)
  have ha' : a ∈ inframonogenicFormSubmodule m s (n + 2) :=
    (iSup_le fun i => inframonogenicPieces_le i : ⨆ i, inframonogenicPieces m s (n + 2) i ≤ _) ha
  have hb' : b ∈ inframonogenicFormSubmodule m s (n + 2) := by
    have : b = (a + b) - a := by abel
    rw [this]
    exact sub_mem ⟨hF, hΔ⟩ ha'
  rw [Submodule.disjoint_def.1 (inframonogenic_sup_hodgeSandwichOp hm s n).2 b hb' hb, add_zero]
  exact ha

/-- **[Lav10, Theorem 4 (i)]**:
`Ker^s_k Δ̃ = H^s_k ⊕ x ∧ H^{s−1}_{k−1} ⊕ x · H^{s+1}_{k−1} ⊕ W̃^s_k`, `m ≥ 1`. -/
theorem iSup_inframonogenicPieces (hm : 0 < m) (s k : ℕ) :
    ⨆ i, inframonogenicPieces m s k i = inframonogenicFormSubmodule m s k := by
  refine le_antisymm (iSup_le fun i => inframonogenicPieces_le i) ?_
  rcases Nat.lt_or_ge k 2 with hk | hk
  · exact inframonogenic_le_iSup_of_lt_two hk
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    exact inframonogenic_le_iSup_add_two hm s n

/-- **[Lav10, Theorem 4 (ii)]**:
`Ker^s_k Δ ∩ Ker^s_k Δ̃ = H^s_k ⊕ x ∧ H^{s−1}_{k−1} ⊕ x · H^{s+1}_{k−1}`. -/
theorem harmonicForm_inf_inframonogenic (s k : ℕ) :
    harmonicFormSubmodule m s k ⊓ inframonogenicFormSubmodule m s k =
        ⨆ i : Fin 3, ![hodgeDeRhamSubmodule m s k, hodgeUSubmodule m s k, hodgeVSubmodule m s k] i ∧
      iSupIndep ![hodgeDeRhamSubmodule m s k, hodgeUSubmodule m s k, hodgeVSubmodule m s k] := by
  refine ⟨le_antisymm (fun P hP => ?_) (iSup_le fun i => le_inf ?_ ?_), ?_⟩
  rotate_left
  · fin_cases i
    · exact hodgeDeRham_le_harmonicForm s k
    · exact hodgeUSubmodule_le s k
    · exact hodgeVSubmodule_le s k
  · fin_cases i
    · exact inframonogenicPieces_le (m := m) (s := s) (k := k) 0
    · exact inframonogenicPieces_le (m := m) (s := s) (k := k) 1
    · exact inframonogenicPieces_le (m := m) (s := s) (k := k) 2
  · refine ((hodge_decomposition (m := m) s k).1.comp (Fin.castSucc_injective 3)).mono fun i => ?_
    fin_cases i <;> exact le_rfl
  obtain ⟨hP, hK⟩ := hP
  obtain ⟨h, hh, u, hu, v, hv, w, hw, rfl⟩ := exists_hodge_decomposition hP
  have hw0 : w = 0 := by
    by_cases hW : hodgeWSubmodule m s k = ⊥
    · rw [hW, Submodule.mem_bot] at hw; exact hw
    obtain ⟨hs, hsm, hk⟩ := indices_of_hodgeWSubmodule_ne_bot hW
    rw [hodgeWSubmodule_eq_map hk] at hw
    obtain ⟨b, hb, rfl⟩ := hw
    have e : modifiedLaplacian m (h + u + v + hodgeWMap m s (k - 2) b) = 0 := hK.2
    rw [map_add, map_add, map_add, (inframonogenicPieces_le (m := m) (s := s) (k := k) 0 hh).2,
      (inframonogenicPieces_le (m := m) (s := s) (k := k) 1 hu).2,
      (inframonogenicPieces_le (m := m) (s := s) (k := k) 2 hv).2, zero_add, zero_add, zero_add,
      modifiedLaplacian_apply, diracInnerOn_diracOuterOn_hodgeWMap hb,
      diracOuterOn_diracInnerOn_hodgeWMap hb] at e
    have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have h2 : (s : ℝ) + 1 ≤ m := by exact_mod_cast hsm
    have h3 : (0 : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hpos : 0 < (((k - 2 : ℕ) : ℝ) + s) * (((k - 2 : ℕ) : ℝ) + m - s) *
        (2 * ((k - 2 : ℕ) : ℝ) + m + 2) := by
      apply mul_pos (mul_pos _ _) _ <;> linarith
    have e' : (-((((k - 2 : ℕ) : ℝ) + s) * (((k - 2 : ℕ) : ℝ) + m - s) *
        (2 * ((k - 2 : ℕ) : ℝ) + m + 2)) - ((((k - 2 : ℕ) : ℝ) + s) * (((k - 2 : ℕ) : ℝ) + m - s) *
        (2 * ((k - 2 : ℕ) : ℝ) + m + 2))) • b = 0 := by rw [← e]; module
    have hκ := (smul_eq_zero.1 e').resolve_left (by linarith)
    rw [hκ, map_zero]
  rw [hw0, add_zero]
  exact add_mem (add_mem (le_iSup (fun i : Fin 3 => ![hodgeDeRhamSubmodule m s k,
    hodgeUSubmodule m s k, hodgeVSubmodule m s k] i) 0 hh) (le_iSup (fun i : Fin 3 =>
    ![hodgeDeRhamSubmodule m s k, hodgeUSubmodule m s k, hodgeVSubmodule m s k] i) 1 hu))
    (le_iSup (fun i : Fin 3 => ![hodgeDeRhamSubmodule m s k, hodgeUSubmodule m s k,
      hodgeVSubmodule m s k] i) 2 hv)

end Spanning

/-! ### The displays of the proof of Theorem 4 -/

section ProofDisplays

private theorem neg_one_pow_mul_self (a : ℕ) : ((-1 : ℝ) ^ a) * (-1) ^ a = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- `x^p R x^p = (−1)^{tp} S^p R` for `Cl^t`-valued `R`. -/
private theorem positionSandwich_pow_of_mem_grade {t : ℕ} (p : ℕ) {R : CliffordPolynomial m}
    (hR : R ∈ gradePolynomials m t) :
    (positionSandwich m ^ p) R = ((-1 : ℝ) ^ (t * p)) • (hodgeSandwichOp m ^ p) R := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hSp : (hodgeSandwichOp m ^ p) R ∈ gradePolynomials m t := by
      clear ih
      induction p with
      | zero => simpa using hR
      | succ p ih' =>
        rw [pow_succ', mul_apply_eq_comp]
        exact hodgeSandwichOp_mem_gradePolynomials ih'
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, positionSandwich_of_mem_grade hSp, smul_smul,
      pow_succ' (hodgeSandwichOp m), mul_apply_eq_comp, Nat.mul_succ, pow_add, mul_comm]

/-- `S^p ω(x) = (−1)^p ω(x(x*x)^p)` and the like. -/
private theorem hodgeSandwichOp_pow_hodgeOmega (p : ℕ) (Q : CliffordPolynomial m) :
    (hodgeSandwichOp m ^ p) (hodgeOmega m (.x 0) Q) = ((-1 : ℝ) ^ p) • hodgeOmega m (.x p) Q ∧
      (hodgeSandwichOp m ^ p) (hodgeOmega m (.xStar 0) Q) = hodgeOmega m (.xStar p) Q ∧
      (hodgeSandwichOp m ^ p) (hodgeOmega m (.xxStar 0) Q) =
        ((-1 : ℝ) ^ p) • hodgeOmega m (.xxStar p) Q ∧
      (hodgeSandwichOp m ^ p) (hodgeOmega m (.xStarX 0) Q) = hodgeOmega m (.xStarX p) Q := by
  induction p with
  | zero => simp
  | succ p ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨e1, e2, e3, e4⟩ := hodgeSandwichOp_mul_hodgeOmega (m := m) p
    simp only [pow_succ', mul_apply_eq_comp, h1, h2, h3, h4, map_smul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := LinearMap.congr_fun e1 Q
      rw [mul_apply_eq_comp, LinearMap.neg_apply] at this
      rw [this, smul_neg, ← neg_smul, neg_one_mul]
    · have := LinearMap.congr_fun e2 Q
      rwa [mul_apply_eq_comp] at this
    · have := LinearMap.congr_fun e3 Q
      rw [mul_apply_eq_comp, LinearMap.neg_apply] at this
      rw [this, smul_neg, ← neg_smul, neg_one_mul]
    · have := LinearMap.congr_fun e4 Q
      rwa [mul_apply_eq_comp] at this

/-- **[Lav10, proof of Theorem 4 (c)]**: `x^p (x ∧ H^t_d) x^p = (xx*)^p x H^t_d`, the word
`x(x*x)^p = (xx*)^p x = −(x ∧ x ·)^p x ∧`. -/
theorem map_positionSandwich_pow_positionOuterOn (t d p : ℕ) :
    ((hodgeDeRhamSubmodule m t d).map 𝔵⁺).map (positionSandwich m ^ p) =
      (hodgeDeRhamSubmodule m t d).map (hodgeOmega m (.x p)) := by
  rw [← Submodule.map_comp]
  have : (hodgeDeRhamSubmodule m t d).map ((positionSandwich m ^ p).comp 𝔵⁺) =
      (hodgeDeRhamSubmodule m t d).map ((-((-1 : ℝ) ^ ((t + 1) * p) * (-1) ^ p)) •
        hodgeOmega m (.x p)) := by
    refine SetLike.coe_injective ?_
    simp only [Submodule.map_coe]
    refine Set.image_congr fun Q hQ => ?_
    have hg := (positionOuterOn_mem_form (hodgeDeRham_le_formPolynomials _ _ hQ)).1
    rw [LinearMap.comp_apply, positionSandwich_pow_of_mem_grade p hg,
      show 𝔵⁺ Q = -hodgeOmega m (.x 0) Q by simp [hodgeOmega, hodgeX], map_neg,
      (hodgeSandwichOp_pow_hodgeOmega p Q).1, LinearMap.smul_apply]
    module
  rw [this, Submodule.map_smul _ _ _ (neg_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (by norm_num))))]

/-- **[Lav10, proof of Theorem 4 (c)]**: `x^p (x · H^t_d) x^p = (x*x)^p x* H^t_d`. -/
theorem map_positionSandwich_pow_positionInnerOn (t d p : ℕ) :
    ((hodgeDeRhamSubmodule m t d).map 𝔵⁻).map (positionSandwich m ^ p) =
      (hodgeDeRhamSubmodule m t d).map (hodgeOmega m (.xStar p)) := by
  rw [← Submodule.map_comp]
  have : (hodgeDeRhamSubmodule m t d).map ((positionSandwich m ^ p).comp 𝔵⁻) =
      (hodgeDeRhamSubmodule m t d).map ((-((-1 : ℝ) ^ ((t - 1) * p))) •
        hodgeOmega m (.xStar p)) := by
    refine SetLike.coe_injective ?_
    simp only [Submodule.map_coe]
    refine Set.image_congr fun Q hQ => ?_
    have hg := (positionInnerOn_mem_form (hodgeDeRham_le_formPolynomials _ _ hQ)).1
    rw [LinearMap.comp_apply, positionSandwich_pow_of_mem_grade p hg,
      show 𝔵⁻ Q = -hodgeOmega m (.xStar 0) Q by simp [hodgeOmega, hodgeXStar], map_neg,
      (hodgeSandwichOp_pow_hodgeOmega p Q).2.1, LinearMap.smul_apply]
    module
  rw [this, Submodule.map_smul _ _ _ (neg_ne_zero.2 (pow_ne_zero _ (by norm_num)))]

/-- **[Lav10, proof of Theorem 4 (c)]**: for `1 ≤ s ≤ m − 1`,
`x^{p+1} H^s_n x^{p+1} ⊕ x^p W̃^s_{n+2} x^p = (xx*)^{p+1} H^s_n ⊕ (x*x)^{p+1} H^s_n`
(`p = 0`: `x H x ⊕ W̃ = w₁H ⊕ w₂H`), `m ≥ 1`. -/
theorem positionSandwich_pow_sup_inframonogenicW (hm : 0 < m) {s : ℕ} (hs : 1 ≤ s)
    (hsm : s + 1 ≤ m) (n p : ℕ) :
    (hodgeDeRhamSubmodule m s n).map (positionSandwich m ^ (p + 1)) ⊔
        (inframonogenicWSubmodule m s (n + 2)).map (positionSandwich m ^ p) =
      (hodgeDeRhamSubmodule m s n).map (hodgeOmega m (.xxStar p)) ⊔
        (hodgeDeRhamSubmodule m s n).map (hodgeOmega m (.xStarX p)) ∧
    Disjoint ((hodgeDeRhamSubmodule m s n).map (hodgeOmega m (.xxStar p)))
      ((hodgeDeRhamSubmodule m s n).map (hodgeOmega m (.xStarX p))) := by
  refine ⟨?_, disjoint_hodgeOmega_xxStar_xStarX hm s n p⟩
  rw [inframonogenicWSubmodule, ite_eq_left ⟨hs, hsm, by omega⟩, Nat.add_sub_cancel]
  set α : ℝ := (((n : ℝ) + s) + 1) * ((n : ℝ) + m - s)
  set β : ℝ := (((n : ℝ) + m - s) + 1) * ((n : ℝ) + s)
  have hαβ : α + β ≠ 0 := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have : (s : ℝ) + 1 ≤ m := by exact_mod_cast hsm
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    have : 0 < α := mul_pos (by linarith) (by linarith)
    have : 0 < β := mul_pos (by linarith) (by linarith)
    linarith
  -- the two images, through `A = (xx*)^{p+1}Q`, `B = (x*x)^{p+1}Q`
  have hX1 : ∀ Q ∈ hodgeDeRhamSubmodule m s n, ((-1 : ℝ) ^ (s * (p + 1))) •
      (positionSandwich m ^ (p + 1)) Q =
        hodgeOmega m (.xStarX p) Q - ((-1 : ℝ) ^ p) • hodgeOmega m (.xxStar p) Q := by
    intro Q hQ
    have hg := (hodgeDeRham_le_formPolynomials _ _ hQ).1
    have hSQ : hodgeSandwichOp m Q = hodgeOmega m (.xStarX 0) Q - hodgeOmega m (.xxStar 0) Q := by
      rw [hodgeSandwichOp_apply]
      simp [hodgeOmega, hodgeX, hodgeXStar]
    rw [positionSandwich_pow_of_mem_grade (p + 1) hg, smul_smul, neg_one_pow_mul_self, one_smul,
      pow_succ, mul_apply_eq_comp, hSQ, map_sub, (hodgeSandwichOp_pow_hodgeOmega p Q).2.2.2,
      (hodgeSandwichOp_pow_hodgeOmega p Q).2.2.1]
  have hX2 : ∀ Q ∈ hodgeDeRhamSubmodule m s n, ((-1 : ℝ) ^ (s * p)) •
      (positionSandwich m ^ p) (inframonogenicWMap m s n Q) =
        (α * (-1) ^ p) • hodgeOmega m (.xxStar p) Q + β • hodgeOmega m (.xStarX p) Q := by
    intro Q hQ
    have hg := inframonogenicWMap_mem_form (hodgeDeRham_le_formPolynomials _ _ hQ)
    have hW : inframonogenicWMap m s n Q =
        α • hodgeOmega m (.xxStar 0) Q + β • hodgeOmega m (.xStarX 0) Q := by
      rw [inframonogenicWMap_apply]
      simp [hodgeOmega, hodgeX, hodgeXStar, α, β]
    rw [positionSandwich_pow_of_mem_grade p hg.1, smul_smul, neg_one_pow_mul_self, one_smul, hW,
      map_add, map_smul, map_smul, (hodgeSandwichOp_pow_hodgeOmega p Q).2.2.1,
      (hodgeSandwichOp_pow_hodgeOmega p Q).2.2.2, smul_smul]
  refine le_antisymm (sup_le ?_ ?_) (sup_le ?_ ?_)
  · rintro _ ⟨Q, hQ, rfl⟩
    have e := hX1 Q hQ
    have : (positionSandwich m ^ (p + 1)) Q = ((-1 : ℝ) ^ (s * (p + 1))) •
        (hodgeOmega m (.xStarX p) Q - ((-1 : ℝ) ^ p) • hodgeOmega m (.xxStar p) Q) := by
      rw [← e, smul_smul, neg_one_pow_mul_self, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.mem_sup_right ⟨Q, hQ, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left ⟨Q, hQ, rfl⟩)))
  · rintro _ ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
    have e := hX2 Q hQ
    have : (positionSandwich m ^ p) (inframonogenicWMap m s n Q) = ((-1 : ℝ) ^ (s * p)) •
        ((α * (-1) ^ p) • hodgeOmega m (.xxStar p) Q + β • hodgeOmega m (.xStarX p) Q) := by
      rw [← e, smul_smul, neg_one_pow_mul_self, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ (Submodule.mem_sup_left
      ⟨Q, hQ, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.mem_sup_right ⟨Q, hQ, rfl⟩)))
  all_goals
    rintro _ ⟨Q, hQ, rfl⟩
    have m1 : hodgeOmega m (.xStarX p) Q - ((-1 : ℝ) ^ p) • hodgeOmega m (.xxStar p) Q ∈
        (hodgeDeRhamSubmodule m s n).map (positionSandwich m ^ (p + 1)) ⊔
          ((hodgeDeRhamSubmodule m s n).map (inframonogenicWMap m s n)).map
            (positionSandwich m ^ p) := by
      rw [← hX1 Q hQ]
      exact Submodule.smul_mem _ _ (Submodule.mem_sup_left ⟨Q, hQ, rfl⟩)
    have m2 : (α * (-1) ^ p) • hodgeOmega m (.xxStar p) Q + β • hodgeOmega m (.xStarX p) Q ∈
        (hodgeDeRhamSubmodule m s n).map (positionSandwich m ^ (p + 1)) ⊔
          ((hodgeDeRhamSubmodule m s n).map (inframonogenicWMap m s n)).map
            (positionSandwich m ^ p) := by
      rw [← hX2 Q hQ]
      exact Submodule.smul_mem _ _ (Submodule.mem_sup_right ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩)
    have hA : hodgeOmega m (.xxStar p) Q = (((-1 : ℝ) ^ p) * (α + β))⁻¹ •
        ((α * (-1) ^ p) • hodgeOmega m (.xxStar p) Q + β • hodgeOmega m (.xStarX p) Q -
          β • (hodgeOmega m (.xStarX p) Q - ((-1 : ℝ) ^ p) • hodgeOmega m (.xxStar p) Q)) := by
      rw [show (α * (-1) ^ p) • hodgeOmega m (.xxStar p) Q + β • hodgeOmega m (.xStarX p) Q -
          β • (hodgeOmega m (.xStarX p) Q - ((-1 : ℝ) ^ p) • hodgeOmega m (.xxStar p) Q) =
          (((-1 : ℝ) ^ p) * (α + β)) • hodgeOmega m (.xxStar p) Q by module, smul_smul,
        inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ (by norm_num)) hαβ), one_smul]
    have mA : hodgeOmega m (.xxStar p) Q ∈
        (hodgeDeRhamSubmodule m s n).map (positionSandwich m ^ (p + 1)) ⊔
          ((hodgeDeRhamSubmodule m s n).map (inframonogenicWMap m s n)).map
            (positionSandwich m ^ p) := by
      rw [hA]; exact Submodule.smul_mem _ _ (sub_mem m2 (Submodule.smul_mem _ _ m1))
    first
    | exact mA
    | rw [show hodgeOmega m (.xStarX p) Q = (hodgeOmega m (.xStarX p) Q -
          ((-1 : ℝ) ^ p) • hodgeOmega m (.xxStar p) Q) + ((-1 : ℝ) ^ p) • hodgeOmega m (.xxStar p) Q
          by abel]
      exact add_mem m1 (Submodule.smul_mem _ _ mA)

/-- **[Lav10, (14)]**: `P^s_k = ⨁_{p ≤ [k/2]} x^p N^s_{k−2p} x^p`,
`N^s_k = H^s_k ⊕ x ∧ H^{s−1}_{k−1} ⊕ x · H^{s+1}_{k−1} ⊕ W̃^s_k`, `m ≥ 1`. -/
theorem lav_equation_14 (hm : 0 < m) (s k : ℕ) :
    iSupIndep (fun p : Fin (k / 2 + 1) =>
        (⨆ i, inframonogenicPieces m s (k - 2 * p) i).map (positionSandwich m ^ (p : ℕ))) ∧
      ⨆ p : Fin (k / 2 + 1),
        (⨆ i, inframonogenicPieces m s (k - 2 * p) i).map (positionSandwich m ^ (p : ℕ)) =
        formPolynomials m s k := by
  obtain ⟨hsup, hind⟩ := inframonogenicFiber_spec hm s k
  have hF : ∀ p : Fin (k / 2 + 1), (⨆ i, inframonogenicPieces m s (k - 2 * p) i).map
      (positionSandwich m ^ (p : ℕ)) = inframonogenicFiber m s k p := fun p => by
    rw [iSup_inframonogenicPieces hm, inframonogenicFiber, layerRecursionPiece,
      ite_eq_left (by omega)]
  simp only [hF]
  refine ⟨hind.comp Fin.val_injective, ?_⟩
  rw [← hsup]
  refine le_antisymm (iSup_le fun p => le_iSup (inframonogenicFiber m s k) p) (iSup_le fun p => ?_)
  by_cases h : 2 * p ≤ k
  · exact le_iSup_of_le (⟨p, by omega⟩ : Fin (k / 2 + 1)) le_rfl
  · rw [inframonogenicFiber, layerRecursionPiece, ite_eq_right h]; exact bot_le

/-- **[Lav10, proof of Theorem 4 (b)]**: for `1 ≤ s ≤ m − 1` and `k ≥ 2`,
`W̃^s_k = Ker^s_k Δ̃ ∩ (x ∧ x · H^s_{k−2} ⊕ x · x ∧ H^s_{k−2})`. -/
theorem inframonogenicWSubmodule_eq_inf {s k : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (hk : 2 ≤ k) :
    inframonogenicWSubmodule m s k = inframonogenicFormSubmodule m s k ⊓
      ((hodgeDeRhamSubmodule m s (k - 2)).map (positionOuterOn univ * positionInnerOn univ) ⊔
        (hodgeDeRhamSubmodule m s (k - 2)).map (positionInnerOn univ * positionOuterOn univ)) := by
  have hW := inframonogenicPieces_le (m := m) (s := s) (k := k) 3
  change inframonogenicWSubmodule m s k ≤ _ at hW
  rw [inframonogenicWSubmodule, ite_eq_left ⟨hs, hsm, hk⟩] at hW ⊢
  set n := k - 2
  set α : ℝ := (((n : ℝ) + s) + 1) * ((n : ℝ) + m - s)
  set β : ℝ := (((n : ℝ) + m - s) + 1) * ((n : ℝ) + s)
  have hα : α ≠ 0 := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have : (s : ℝ) + 1 ≤ m := by exact_mod_cast hsm
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    exact mul_ne_zero (by linarith) (by linarith)
  refine le_antisymm (le_inf hW ?_) ?_
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [inframonogenicWMap_apply]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ ⟨Q, hQ, rfl⟩)
      (Submodule.smul_mem _ _ ⟨Q, hQ, rfl⟩)
  rintro P ⟨hK, hP⟩
  obtain ⟨_, ⟨Q₁, hQ₁, rfl⟩, _, ⟨Q₂, hQ₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hP
  have e : modifiedLaplacian m ((𝔵⁺ * 𝔵⁻ : Module.End ℝ (CliffordPolynomial m)) Q₁ +
      (𝔵⁻ * 𝔵⁺ : Module.End ℝ (CliffordPolynomial m)) Q₂) = 0 := hK.2
  rw [map_add, mul_apply_eq_comp, mul_apply_eq_comp, (modifiedLaplacian_positionOuterInner hQ₁).1,
    (modifiedLaplacian_positionOuterInner hQ₂).2] at e
  have hQ : Q₂ = (β / α) • Q₁ := by
    have e' : (2 * α) • Q₂ = (2 * β) • Q₁ := by
      linear_combination (norm := module) e
    have h2α : (2 * α) ≠ 0 := mul_ne_zero two_ne_zero hα
    rw [← one_smul ℝ Q₂, ← inv_mul_cancel₀ h2α, ← smul_smul, e', smul_smul]
    congr 1
    field_simp
  refine ⟨α⁻¹ • Q₁, Submodule.smul_mem _ _ hQ₁, ?_⟩
  rw [map_smul, inframonogenicWMap_apply, hQ, mul_apply_eq_comp, mul_apply_eq_comp, map_smul,
    map_smul, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul, div_eq_inv_mul]

end ProofDisplays

/-- **[Lav10, proof of Theorem 4 (c)]**, the last display, Theorem 1 read in `P^s_k`:
`P^s_k = H^s_k ⊕ ⨁_{p=1}^{[k/2]} ((xx*)^p H^s_{k−2p} ⊕ (x*x)^p H^s_{k−2p}) ⊕
⨁_{p=0}^{[(k−1)/2]} ((xx*)^p x H^{s−1}_{k−2p−1} ⊕ (x*x)^p x* H^{s+1}_{k−2p−1})`, `m ≥ 1`
(`H^{−1} = 0`; the sum is direct by Theorem 1, `iSupIndep_hodgeOmegaPieceFin`). -/
theorem formPolynomials_eq_hodgeOmega (hm : 0 < m) (s k : ℕ) :
    formPolynomials m s k = hodgeDeRhamSubmodule m s k ⊔
      (⨆ p : Fin (k / 2), ((hodgeDeRhamSubmodule m s (k - 2 * p - 2)).map
          (hodgeOmega m (.xxStar p)) ⊔
        (hodgeDeRhamSubmodule m s (k - 2 * p - 2)).map (hodgeOmega m (.xStarX p)))) ⊔
      (⨆ p : Fin ((k + 1) / 2), ((if 1 ≤ s then (hodgeDeRhamSubmodule m (s - 1) (k - 2 * p - 1)).map
          (hodgeOmega m (.x p)) else ⊥) ⊔
        (hodgeDeRhamSubmodule m (s + 1) (k - 2 * p - 1)).map (hodgeOmega m (.xStar p)))) := by
  set R := hodgeDeRhamSubmodule m s k ⊔
      (⨆ p : Fin (k / 2), ((hodgeDeRhamSubmodule m s (k - 2 * p - 2)).map
          (hodgeOmega m (.xxStar p)) ⊔
        (hodgeDeRhamSubmodule m s (k - 2 * p - 2)).map (hodgeOmega m (.xStarX p)))) ⊔
      (⨆ p : Fin ((k + 1) / 2), ((if 1 ≤ s then (hodgeDeRhamSubmodule m (s - 1) (k - 2 * p - 1)).map
          (hodgeOmega m (.x p)) else ⊥) ⊔
        (hodgeDeRhamSubmodule m (s + 1) (k - 2 * p - 1)).map (hodgeOmega m (.xStar p))))
  have hZ : ∀ p : Fin (k / 2), (hodgeDeRhamSubmodule m s (k - 2 * p - 2)).map
      (hodgeOmega m (.xxStar p)) ⊔ (hodgeDeRhamSubmodule m s (k - 2 * p - 2)).map
        (hodgeOmega m (.xStarX p)) ≤ R := fun p =>
    le_sup_of_le_left (le_sup_of_le_right (le_iSup (fun p : Fin (k / 2) =>
      (hodgeDeRhamSubmodule m s (k - 2 * p - 2)).map (hodgeOmega m (.xxStar p)) ⊔
        (hodgeDeRhamSubmodule m s (k - 2 * p - 2)).map (hodgeOmega m (.xStarX p))) p))
  have hUV : ∀ p : Fin ((k + 1) / 2), (if 1 ≤ s then (hodgeDeRhamSubmodule m (s - 1)
      (k - 2 * p - 1)).map (hodgeOmega m (.x p)) else ⊥) ⊔
      (hodgeDeRhamSubmodule m (s + 1) (k - 2 * p - 1)).map (hodgeOmega m (.xStar p)) ≤ R :=
    fun p => le_sup_of_le_right (le_iSup (fun p : Fin ((k + 1) / 2) =>
      (if 1 ≤ s then (hodgeDeRhamSubmodule m (s - 1) (k - 2 * p - 1)).map
        (hodgeOmega m (.x p)) else ⊥) ⊔
      (hodgeDeRhamSubmodule m (s + 1) (k - 2 * p - 1)).map (hodgeOmega m (.xStar p))) p)
  refine le_antisymm (fun P hP => ?_) (sup_le (sup_le (hodgeDeRham_le_formPolynomials s k)
    (iSup_le fun p => sup_le ?_ ?_)) (iSup_le fun p => sup_le ?_ ?_))
  rotate_left
  · rintro _ ⟨Q, hQ, rfl⟩
    have := hodgeOmega_xxStar_mem_form p hQ
    rwa [show k - 2 * p - 2 + 2 * p + 2 = k by omega] at this
  · rintro _ ⟨Q, hQ, rfl⟩
    have := hodgeOmega_xStarX_mem_form p hQ
    rwa [show k - 2 * p - 2 + 2 * p + 2 = k by omega] at this
  · split_ifs with hs
    · rintro _ ⟨Q, hQ, rfl⟩
      have := hodgeOmega_x_mem_form p hQ
      rwa [Nat.sub_add_cancel hs, show k - 2 * p - 1 + 2 * p + 1 = k by omega] at this
    · exact bot_le
  · rintro _ ⟨Q, hQ, rfl⟩
    have := hodgeOmega_xStar_mem_form p hQ
    rwa [Nat.add_sub_cancel, show k - 2 * p - 1 + 2 * p + 1 = k by omega] at this
  obtain ⟨h, hh, u, v, z, hu, hv, hz, rfl⟩ := exists_hodgeFischer hm hP
  refine add_mem ((le_sup_left.trans le_sup_left : hodgeDeRhamSubmodule m s k ≤ R) hh)
    (Submodule.sum_mem _ fun j _ =>
    add_mem (add_mem ?_ ?_) ?_)
  · have h' := hu j
    by_cases hc : 1 ≤ s ∧ 1 ≤ k - 2 * j
    · rw [radialFormPiece_hodgeU_eq hc.1 hc.2] at h'
      refine hUV ⟨j, by omega⟩ (Submodule.mem_sup_left ?_)
      rw [ite_eq_left hc.1]
      simpa [show k - 2 * j - 1 = k - 2 * j - 1 from rfl] using h'
    · rw [hodgeUSubmodule, ite_eq_right hc] at h'
      simp only [radialFormPiece, Submodule.map_bot, Submodule.mem_bot] at h'
      rw [h']; exact zero_mem _
  · have h' := hv j
    by_cases hc : 1 ≤ k - 2 * j
    · rw [radialFormPiece_hodgeV_eq hc] at h'
      exact hUV ⟨j, by omega⟩ (Submodule.mem_sup_right h')
    · rw [hodgeVSubmodule, ite_eq_right hc] at h'
      simp only [radialFormPiece, Submodule.map_bot, Submodule.mem_bot] at h'
      rw [h']; exact zero_mem _
  · have h' := hz j
    by_cases hc : 2 ≤ k - 2 * j
    · rw [(radialFormPiece_hodgeZ_eq hm hc j).1] at h'
      exact hZ ⟨j, by omega⟩ (by simpa [show k - 2 * j - 2 = k - 2 * j - 2 from rfl] using h')
    · rw [hodgeZSubmodule, ite_eq_right hc] at h'
      simp only [radialFormPiece, Submodule.map_bot, Submodule.mem_bot] at h'
      rw [h']; exact zero_mem _

end CliffordAnalysis
