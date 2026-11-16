/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.Calculus
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Differential forms in coordinates

A differential form `ω = ∑_A ω_A dx^A` on `ℝⁿ` with coefficients in a real vector space `S` (the
smooth functions on an open set, or the polynomials) is the family `A ↦ ω_A` of its coefficients,
`A ⊆ {0, …, n − 1}` (`Finset (Fin n) → S`), the degree of `dx^A` being `#A`.  With the sign
`ε(i, A) = (−1)^{#{a ∈ A : a < i}}` (`wedgeSign`) of `dxⁱ ∧ dx^A = ε(i, A) dx^{A ∪ {i}}` (`i ∉ A`),

* `formWedge i` — `dxⁱ ∧`: `(dxⁱ ∧ ω)_B = ε(i, B ∖ {i}) ω_{B∖{i}}` for `i ∈ B`, else `0`;
* `formContract i` — the contraction `∂_{xᵢ} ⌋`: `(∂_{xᵢ} ⌋ ω)_A = ε(i, A) ω_{A∪{i}}` for `i ∉ A`,
  else `0`, i.e. `∂_{xᵢ} ⌋ dx^{i₁} ∧ ⋯ ∧ dx^{iᵣ} = ∑ₖ (−1)^{k−1} δ_{i iₖ} dx^{A∖{iₖ}}`;
* `formCoeff f` — an operator `f` of `S` acting on the coefficients.

These satisfy the relations of `FormCalculus` (`formWedge_mul_self`, `formContract_mul_self`,
`formWedge_anticomm`, `formContract_anticomm`, `formContract_mul_formWedge_add`), so with
coordinate operators `Dᵢ`, `Xᵢ` on `S` obeying `[Dᵢ, Dⱼ] = [Xᵢ, Xⱼ] = 0`, `[Dᵢ, Xⱼ] = δᵢⱼ`
(`CoordinateWeyl`) the forms carry the calculus of `d`, `d*`, `E⌋`, `E⌉`, `𝓛_E`
(`CoordinateWeyl.formCalculus`).  On forms of degree `r` (`IsFormDegree r`): `d⌋ ω = r ω` and
`d*⌉ ω = (n − r) ω` (`degreeOp_apply_of_isFormDegree`, `codegreeOp_apply_of_isFormDegree`); and
`d` raises, `d*`, `E⌋` lower the degree by one.  The Hodge star `*dx^A = σ(A) dx^{Aᶜ}`, `σ(A)` the
signature of the permutation `(Aᶜ, A)`, is `formHodgeStar` with `σ(A) = (−1)^{#{(a, b) ∈ A × Aᶜ :
a < b}}` (`complementSign`).  On basis forms: `formWedge_single`, `formContract_single`.

Realizations of `CoordinateWeyl`:
* `smoothOnZero Ω` — the smooth functions on an open `Ω ⊆ ℝⁿ`, each represented by the function
  equal to it on `Ω` and to `0` off `Ω`; `∂ᵢ` is `fderiv · (eᵢ)` on `Ω` (`smoothWeyl`);
* `MvPolynomial (Fin n) ℝ` — the polynomials, with `pderiv` (`polynomialWeyl`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

variable {n : ℕ} {S : Type*} [AddCommGroup S] [Module ℝ S]

/-! ### The sign `ε(i, A)` -/

/-- The sign `ε(i, A) = (−1)^{#{a ∈ A : a < i}}` of `dxⁱ ∧ dx^A = ε(i, A) dx^{A ∪ {i}}`. -/
def wedgeSign (i : Fin n) (A : Finset (Fin n)) : ℝ := (-1) ^ (A.filter (· < i)).card

theorem wedgeSign_mul_self (i : Fin n) (A : Finset (Fin n)) : wedgeSign i A * wedgeSign i A = 1 := by
  rw [wedgeSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- `ε(i, A ∪ {j}) = (−1)^{[j < i]} ε(i, A)` for `j ∉ A`. -/
theorem wedgeSign_insert {i j : Fin n} {A : Finset (Fin n)} (hj : j ∉ A) :
    wedgeSign i (insert j A) = (if j < i then -1 else 1) * wedgeSign i A := by
  rw [wedgeSign, wedgeSign, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem fun h' => hj (mem_filter.1 h').1, pow_succ, mul_comm]
  · rw [one_mul]

/-- **The exchange of two signs**: `ε(i, C ∪ {j}) ε(j, C ∪ {i}) = −ε(i, C) ε(j, C)` for `i ≠ j`
not in `C`. -/
theorem wedgeSign_insert_mul_wedgeSign_insert {i j : Fin n} {C : Finset (Fin n)} (hij : i ≠ j)
    (hi : i ∉ C) (hj : j ∉ C) :
    wedgeSign i (insert j C) * wedgeSign j (insert i C) = -(wedgeSign i C * wedgeSign j C) := by
  rw [wedgeSign_insert hj, wedgeSign_insert hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ↓reduceIte]; ring
  · simp only [h, not_lt_of_gt h, ↓reduceIte]; ring

/-- `ε(i, C ∪ {j}) ε(j, C) = −ε(j, C ∪ {i}) ε(i, C)` for `i ≠ j` not in `C`. -/
theorem wedgeSign_insert_mul_wedgeSign {i j : Fin n} {C : Finset (Fin n)} (hij : i ≠ j)
    (hi : i ∉ C) (hj : j ∉ C) :
    wedgeSign i (insert j C) * wedgeSign j C = -(wedgeSign j (insert i C) * wedgeSign i C) := by
  rw [wedgeSign_insert hj, wedgeSign_insert hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ↓reduceIte]; ring
  · simp only [h, not_lt_of_gt h, ↓reduceIte]; ring

/-! ### `dxⁱ ∧`, `∂_{xᵢ} ⌋` and the coefficient operators -/

/-- **`dxⁱ ∧`**: `(dxⁱ ∧ ω)_B = ε(i, B ∖ {i}) ω_{B∖{i}}` for `i ∈ B`, else `0`. -/
def formWedge (i : Fin n) : Module.End ℝ (Finset (Fin n) → S) where
  toFun ω B := if i ∈ B then wedgeSign i (B.erase i) • ω (B.erase i) else 0
  map_add' ω η := by funext B; by_cases h : i ∈ B <;> simp [h]
  map_smul' c ω := by funext B; by_cases h : i ∈ B <;> simp [h, smul_comm c]

/-- **The contraction `∂_{xᵢ} ⌋`**: `(∂_{xᵢ} ⌋ ω)_A = ε(i, A) ω_{A∪{i}}` for `i ∉ A`, else `0`. -/
def formContract (i : Fin n) : Module.End ℝ (Finset (Fin n) → S) where
  toFun ω A := if i ∈ A then 0 else wedgeSign i A • ω (insert i A)
  map_add' ω η := by funext B; by_cases h : i ∈ B <;> simp [h]
  map_smul' c ω := by funext B; by_cases h : i ∈ B <;> simp [h, smul_comm c]

/-- An operator `f` of `S` acting on the coefficients. -/
def formCoeff (f : S →ₗ[ℝ] S) : Module.End ℝ (Finset (Fin n) → S) :=
  LinearMap.compLeft f (Finset (Fin n))

theorem formWedge_apply (i : Fin n) (ω : Finset (Fin n) → S) (B : Finset (Fin n)) :
    formWedge i ω B = if i ∈ B then wedgeSign i (B.erase i) • ω (B.erase i) else 0 := rfl

theorem formContract_apply (i : Fin n) (ω : Finset (Fin n) → S) (A : Finset (Fin n)) :
    formContract i ω A = if i ∈ A then 0 else wedgeSign i A • ω (insert i A) := rfl

theorem formCoeff_apply (f : S →ₗ[ℝ] S) (ω : Finset (Fin n) → S) (A : Finset (Fin n)) :
    formCoeff f ω A = f (ω A) := rfl

theorem formWedge_mul_self (i : Fin n) :
    (formWedge i : Module.End ℝ (Finset (Fin n) → S)) * formWedge i = 0 := by
  refine LinearMap.ext fun ω => funext fun B => ?_
  simp [Module.End.mul_apply, formWedge_apply]

theorem formContract_mul_self (i : Fin n) :
    (formContract i : Module.End ℝ (Finset (Fin n) → S)) * formContract i = 0 := by
  refine LinearMap.ext fun ω => funext fun A => ?_
  simp [Module.End.mul_apply, formContract_apply]

theorem formWedge_anticomm {i j : Fin n} (hij : i ≠ j) :
    (formWedge i : Module.End ℝ (Finset (Fin n) → S)) * formWedge j =
      -(formWedge j * formWedge i) := by
  refine LinearMap.ext fun ω => funext fun B => ?_
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, formWedge_apply,
    mem_erase]
  by_cases hi : i ∈ B
  · by_cases hj : j ∈ B
    · set C := (B.erase i).erase j with hC
      have hC' : (B.erase j).erase i = C := erase_right_comm
      have hBi : B.erase i = insert j C := by rw [hC, insert_erase (mem_erase.2 ⟨Ne.symm hij, hj⟩)]
      have hBj : B.erase j = insert i C := by rw [← hC', insert_erase (mem_erase.2 ⟨hij, hi⟩)]
      have hiC : i ∉ C := fun h => by simp [hC] at h
      have hjC : j ∉ C := fun h => by simp [hC] at h
      simp only [hi, hj, Ne.symm hij, hij, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
        smul_smul, hC']
      rw [hBi, hBj, ← neg_smul]
      congr 1
      exact wedgeSign_insert_mul_wedgeSign hij hiC hjC
    · simp [hi, hj]
  · simp [hi]

theorem formContract_anticomm {i j : Fin n} (hij : i ≠ j) :
    (formContract i : Module.End ℝ (Finset (Fin n) → S)) * formContract j =
      -(formContract j * formContract i) := by
  refine LinearMap.ext fun ω => funext fun A => ?_
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, formContract_apply,
    mem_insert]
  by_cases hi : i ∈ A
  · simp [hi]
  · by_cases hj : j ∈ A
    · simp [hj]
    · simp only [hi, hj, Ne.symm hij, hij, or_self, ↓reduceIte, smul_smul, insert_comm j i]
      rw [← neg_smul]
      congr 1
      rw [mul_comm, mul_comm (wedgeSign j A)]
      exact wedgeSign_insert_mul_wedgeSign (Ne.symm hij) hj hi

theorem formContract_mul_formWedge_add (i j : Fin n) :
    (formContract i : Module.End ℝ (Finset (Fin n) → S)) * formWedge j +
        formWedge j * formContract i = if i = j then 1 else 0 := by
  refine LinearMap.ext fun ω => funext fun A => ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply, Pi.add_apply, formContract_apply,
    formWedge_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte, notMem_erase, smul_smul, wedgeSign_mul_self, one_smul,
        insert_erase hi, zero_add, Module.End.one_apply]
    · simp only [hi, ↓reduceIte, mem_insert_self, erase_insert hi, smul_smul,
        wedgeSign_mul_self, one_smul, add_zero, Module.End.one_apply]
  · simp only [hij, ↓reduceIte, LinearMap.zero_apply, Pi.zero_apply]
    by_cases hj : j ∈ A
    · by_cases hi : i ∈ A
      · simp [hi, hj, hij]
      · obtain ⟨C, hjC, rfl⟩ : ∃ C, j ∉ C ∧ A = insert j C :=
          ⟨A.erase j, notMem_erase j A, (insert_erase hj).symm⟩
        have hiC : i ∉ C := fun h => hi (mem_insert_of_mem h)
        have h1 : (insert i (insert j C)).erase j = insert i C := by
          rw [insert_comm, erase_insert (by simp [Ne.symm hij, hjC])]
        simp only [hi, ↓reduceIte, mem_insert_self, mem_insert, Ne.symm hij,
          or_true, h1, erase_insert hjC, hiC, smul_smul, ← add_smul]
        rw [wedgeSign_insert_mul_wedgeSign_insert hij hiC hjC, mul_comm (wedgeSign j C),
          neg_add_cancel, zero_smul]
    · have hi' : j ∉ insert i A := by simp [Ne.symm hij, hj]
      simp [hj, hi']

/-! ### On basis forms -/

/-- **`∂_{xⱼ} ⌋ (f dx^A) = ε(j, A∖{j}) f dx^{A∖{j}}`** for `j ∈ A` (the paper's
`∑ₖ (−1)^{k−1} δ_{j iₖ} dx^{A∖{iₖ}}`), and `0` for `j ∉ A`. -/
theorem formContract_single (j : Fin n) (A : Finset (Fin n)) (f : S) :
    formContract j (Pi.single A f) =
      if j ∈ A then Pi.single (A.erase j) (wedgeSign j (A.erase j) • f) else 0 := by
  funext B
  rw [formContract_apply]
  by_cases hjA : j ∈ A
  · simp only [hjA, ↓reduceIte, Pi.single_apply]
    by_cases hjB : j ∈ B
    · have : B ≠ A.erase j := fun h => Finset.notMem_erase j A (h ▸ hjB)
      simp [hjB, this]
    · by_cases hB : B = A.erase j
      · subst hB; simp [hjB, Finset.insert_erase hjA]
      · have : insert j B ≠ A := fun h => hB (by rw [← h, Finset.erase_insert hjB])
        simp [hjB, hB, this]
  · simp only [hjA, ↓reduceIte, Pi.zero_apply, Pi.single_apply]
    split_ifs with hjB h
    · rfl
    · exact absurd (h ▸ Finset.mem_insert_self j B) hjA
    · simp

/-- **`dxʲ ∧ (f dx^A) = ε(j, A) f dx^{A∪{j}}`** for `j ∉ A`, and `0` for `j ∈ A`. -/
theorem formWedge_single (j : Fin n) (A : Finset (Fin n)) (f : S) :
    formWedge j (Pi.single A f) =
      if j ∈ A then 0 else Pi.single (insert j A) (wedgeSign j A • f) := by
  funext B
  rw [formWedge_apply]
  by_cases hjA : j ∈ A
  · simp only [hjA, ↓reduceIte, Pi.zero_apply, Pi.single_apply]
    split_ifs with hjB h
    · exact absurd (h ▸ Finset.notMem_erase j B) (by simpa using hjA)
    · simp
    · rfl
  · simp only [hjA, ↓reduceIte, Pi.single_apply]
    by_cases hjB : j ∈ B
    · by_cases hB : B = insert j A
      · subst hB; simp [Finset.erase_insert hjA]
      · have : B.erase j ≠ A := fun h => hB (by rw [← h, Finset.insert_erase hjB])
        simp [hjB, hB, this]
    · have : B ≠ insert j A := fun h => hjB (h ▸ Finset.mem_insert_self j A)
      simp [hjB, this]

/-! ### The coefficient operators -/

theorem formCoeff_mul (f g : Module.End ℝ S) :
    (formCoeff (f * g) : Module.End ℝ (Finset (Fin n) → S)) = formCoeff f * formCoeff g := rfl

theorem formCoeff_add (f g : Module.End ℝ S) :
    (formCoeff (f + g) : Module.End ℝ (Finset (Fin n) → S)) = formCoeff f + formCoeff g := rfl

theorem formCoeff_one : (formCoeff (1 : Module.End ℝ S) : Module.End ℝ (Finset (Fin n) → S)) = 1 :=
  rfl

theorem formCoeff_zero : (formCoeff (0 : Module.End ℝ S) : Module.End ℝ (Finset (Fin n) → S)) = 0 :=
  rfl

theorem formWedge_mul_formCoeff (i : Fin n) (f : Module.End ℝ S) :
    (formWedge i : Module.End ℝ (Finset (Fin n) → S)) * formCoeff f = formCoeff f * formWedge i := by
  refine LinearMap.ext fun ω => funext fun B => ?_
  simp only [Module.End.mul_apply, formWedge_apply, formCoeff_apply]
  split_ifs <;> simp

theorem formContract_mul_formCoeff (i : Fin n) (f : Module.End ℝ S) :
    (formContract i : Module.End ℝ (Finset (Fin n) → S)) * formCoeff f =
      formCoeff f * formContract i := by
  refine LinearMap.ext fun ω => funext fun B => ?_
  simp only [Module.End.mul_apply, formContract_apply, formCoeff_apply]
  split_ifs <;> simp

/-- **The forms of degree `r`**: `ω_A = 0` unless `#A = r`. -/
def IsFormDegree (r : ℕ) (ω : Finset (Fin n) → S) : Prop :=
  ∀ A : Finset (Fin n), A.card ≠ r → ω A = 0

/-! ### Coordinate operators on the coefficients -/

/-- **Partial derivatives and coordinates on a space of coefficients**: the Weyl relations
(`WeylSystem`) on the endomorphisms of `S`, commuting `Dᵢ`, commuting `Xᵢ`, `[Dᵢ, Xⱼ] = δᵢⱼ`. -/
abbrev CoordinateWeyl (S : Type*) [AddCommGroup S] [Module ℝ S] (n : ℕ) :=
  WeylSystem (Module.End ℝ S) n

namespace CoordinateWeyl

variable (T : CoordinateWeyl S n)

/-- **The calculus of the forms with coefficients in `S`**: `Dᵢ`, `Xᵢ` on the coefficients,
`dxⁱ ∧` and `∂_{xᵢ} ⌋` on the basis. -/
def formCalculus : FormCalculus (Module.End ℝ (Finset (Fin n) → S)) n where
  D i := formCoeff (T.D i)
  X i := formCoeff (T.X i)
  W i := formWedge i
  C i := formContract i
  D_comm i j := by rw [← formCoeff_mul, T.D_comm, formCoeff_mul]
  X_comm i j := by rw [← formCoeff_mul, T.X_comm, formCoeff_mul]
  D_X i j := by
    rw [← formCoeff_mul, T.D_X, formCoeff_add, formCoeff_mul]
    split_ifs
    · rw [formCoeff_one]
    · rw [formCoeff_zero]
  W_sq i := formWedge_mul_self i
  C_sq i := formContract_mul_self i
  W_anticomm _ _ h := formWedge_anticomm h
  C_anticomm _ _ h := formContract_anticomm h
  C_W i j := formContract_mul_formWedge_add i j
  W_D i j := formWedge_mul_formCoeff i _
  W_X i j := formWedge_mul_formCoeff i _
  C_D i j := formContract_mul_formCoeff i _
  C_X i j := formContract_mul_formCoeff i _

/-- The coefficients of `d ω`: `(d ω)_B = ∑_{i ∈ B} ε(i, B ∖ {i}) ∂ᵢ ω_{B∖{i}}`, i.e.
`d (ω_A dx^A) = ∑ⱼ ∂ⱼ ω_A dxʲ ∧ dx^A`. -/
theorem d_apply (ω : Finset (Fin n) → S) (B : Finset (Fin n)) :
    T.formCalculus.d ω B = ∑ i, if i ∈ B then wedgeSign i (B.erase i) • T.D i (ω (B.erase i))
      else 0 := by
  simp only [FormCalculus.d, formCalculus, LinearMap.sum_apply, Finset.sum_apply,
    Module.End.mul_apply, formWedge_apply, formCoeff_apply]

/-- The coefficients of `d* ω`: `(d* ω)_A = −∑_{i ∉ A} ε(i, A) ∂ᵢ ω_{A∪{i}}`, i.e.
`d*(ω_A dx^A) = ∑ₖ (−1)ᵏ ∂_{x_{iₖ}} ω_A dx^{A∖{iₖ}}`. -/
theorem dStar_apply (ω : Finset (Fin n) → S) (A : Finset (Fin n)) :
    T.formCalculus.dStar ω A = -∑ i, if i ∈ A then 0 else wedgeSign i A • T.D i (ω (insert i A)) := by
  simp only [FormCalculus.dStar, formCalculus, LinearMap.neg_apply, LinearMap.sum_apply,
    Finset.sum_apply, Pi.neg_apply, Module.End.mul_apply, formContract_apply, formCoeff_apply]

/-- The Euler operator acts on the coefficients: `E ω = ∑_A (∑ⱼ xⱼ ∂ⱼ ω_A) dx^A`. -/
theorem euler_apply (ω : Finset (Fin n) → S) (A : Finset (Fin n)) :
    T.formCalculus.euler ω A = ∑ j, T.X j (T.D j (ω A)) := by
  simp only [WeylSystem.euler, formCalculus, LinearMap.sum_apply, Finset.sum_apply,
    Module.End.mul_apply, formCoeff_apply]

/-- The Laplacian acts on the coefficients. -/
theorem laplacian_apply (ω : Finset (Fin n) → S) (A : Finset (Fin n)) :
    T.formCalculus.laplacian ω A = ∑ j, T.D j (T.D j (ω A)) := by
  simp only [WeylSystem.laplacian, formCalculus, LinearMap.sum_apply, Finset.sum_apply,
    Module.End.mul_apply, formCoeff_apply]

/-- **The fermionic Euler operator `d⌋` counts the degree**: `(d⌋ ω)_A = #A ω_A`. -/
theorem degreeOp_apply (ω : Finset (Fin n) → S) (A : Finset (Fin n)) :
    T.formCalculus.degreeOp ω A = (A.card : ℝ) • ω A := by
  simp only [FormCalculus.degreeOp, formCalculus, LinearMap.sum_apply, Finset.sum_apply,
    Module.End.mul_apply, formWedge_apply, formContract_apply, notMem_erase, ↓reduceIte,
    smul_smul, wedgeSign_mul_self, one_smul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_congr rfl fun j hj => by rw [insert_erase hj], sum_const, Nat.cast_smul_eq_nsmul]

/-- **`d*⌉` counts the codegree**: `(d*⌉ ω)_A = (n − #A) ω_A`. -/
theorem codegreeOp_apply (ω : Finset (Fin n) → S) (A : Finset (Fin n)) :
    T.formCalculus.codegreeOp ω A = ((n : ℝ) - A.card) • ω A := by
  have h := congrArg (fun F : Module.End ℝ (Finset (Fin n) → S) => F ω A)
    T.formCalculus.degreeOp_add_codegreeOp
  simp only [LinearMap.add_apply, Pi.add_apply, degreeOp_apply, Module.End.natCast_apply,
    Pi.smul_apply] at h
  rw [sub_smul, Nat.cast_smul_eq_nsmul ℝ n, ← h]
  abel

/-- `d⌋ ω^r = r ω^r` for a form of degree `r`. -/
theorem degreeOp_apply_of_isFormDegree {r : ℕ} {ω : Finset (Fin n) → S}
    (hω : IsFormDegree r ω) : T.formCalculus.degreeOp ω = (r : ℝ) • ω := by
  funext A
  rw [degreeOp_apply, Pi.smul_apply]
  by_cases hA : A.card = r
  · rw [hA]
  · rw [hω A hA, smul_zero, smul_zero]

/-- `d*⌉ ω^r = (n − r) ω^r` for a form of degree `r`. -/
theorem codegreeOp_apply_of_isFormDegree {r : ℕ} {ω : Finset (Fin n) → S}
    (hω : IsFormDegree r ω) : T.formCalculus.codegreeOp ω = ((n : ℝ) - r) • ω := by
  funext A
  rw [codegreeOp_apply, Pi.smul_apply]
  by_cases hA : A.card = r
  · rw [hA]
  · rw [hω A hA, smul_zero, smul_zero]

theorem isFormDegree_formCoeff {r : ℕ} {ω : Finset (Fin n) → S} (hω : IsFormDegree r ω)
    (f : Module.End ℝ S) : IsFormDegree r (formCoeff f ω) := fun A hA => by
  rw [formCoeff_apply, hω A hA, map_zero]

/-- `d` raises the degree by one. -/
theorem isFormDegree_d {r : ℕ} {ω : Finset (Fin n) → S} (hω : IsFormDegree r ω) :
    IsFormDegree (r + 1) (T.formCalculus.d ω) := fun B hB => by
  rw [d_apply]
  refine sum_eq_zero fun i _ => ?_
  split_ifs with hi
  · have := card_pos.2 ⟨i, hi⟩
    rw [hω _ (by rw [card_erase_of_mem hi]; omega), map_zero, smul_zero]
  · rfl

/-- `d*` lowers the degree by one. -/
theorem isFormDegree_dStar {r : ℕ} {ω : Finset (Fin n) → S} (hω : IsFormDegree r ω) :
    IsFormDegree (r - 1) (T.formCalculus.dStar ω) := fun A hA => by
  rw [dStar_apply, neg_eq_zero]
  refine sum_eq_zero fun i _ => ?_
  split_ifs with hi
  · rfl
  · rw [hω _ (by rw [card_insert_of_notMem hi]; omega), map_zero, smul_zero]

/-- A harmonic form, `Dω = 0`, satisfies `Δω = 0` (from `D² = −Δ`). -/
theorem laplacian_eq_zero_of_hodgeDirac {ω : Finset (Fin n) → S}
    (h : T.formCalculus.hodgeDirac ω = 0) : T.formCalculus.laplacian ω = 0 := by
  have h2 := LinearMap.congr_fun T.formCalculus.hodgeDirac_mul_self.2 ω
  rw [Module.End.mul_apply, h, map_zero, LinearMap.neg_apply, eq_comm, neg_eq_zero] at h2
  exact h2

end CoordinateWeyl

theorem isFormDegree_formWedge {r : ℕ} {ω : Finset (Fin n) → S} (hω : IsFormDegree r ω)
    (i : Fin n) : IsFormDegree (r + 1) (formWedge i ω) := fun B hB => by
  rw [formWedge_apply]
  split_ifs with hi
  · have := card_pos.2 ⟨i, hi⟩
    rw [hω _ (by rw [card_erase_of_mem hi]; omega), smul_zero]
  · rfl

theorem isFormDegree_formContract {r : ℕ} {ω : Finset (Fin n) → S} (hω : IsFormDegree r ω)
    (i : Fin n) : IsFormDegree (r - 1) (formContract i ω) := fun A hA => by
  rw [formContract_apply]
  split_ifs with hi
  · rfl
  · rw [hω _ (by rw [card_insert_of_notMem hi]; omega), smul_zero]

/-! ### The Hodge star -/

/-- The signature `σ(A)` of the permutation `(j_{r+1}, …, jₙ, j₁, …, jᵣ)` listing `Aᶜ` and then
`A = {j₁ < ⋯ < jᵣ}`, each in increasing order: `(−1)` to the number of its inversions, the pairs
`(a, b) ∈ A × Aᶜ` with `a < b`. -/
def complementSign (A : Finset (Fin n)) : ℝ :=
  (-1) ^ ((A ×ˢ Aᶜ).filter fun p => p.1 < p.2).card

/-- **The Hodge star** `*dx^A = σ(A) dx^{Aᶜ}`: `(*ω)_B = σ(Bᶜ) ω_{Bᶜ}`. -/
def formHodgeStar : Module.End ℝ (Finset (Fin n) → S) where
  toFun ω B := complementSign Bᶜ • ω Bᶜ
  map_add' ω η := by funext B; simp
  map_smul' c ω := by funext B; simp [smul_comm c]

/-- `*(f dx^A) = σ(A) f dx^{Aᶜ}`. -/
theorem formHodgeStar_single (A : Finset (Fin n)) (f : S) :
    formHodgeStar (Pi.single A f) = Pi.single Aᶜ (complementSign A • f) := by
  funext B
  simp only [formHodgeStar, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hB : B = Aᶜ
  · subst hB; simp
  · have : Bᶜ ≠ A := fun h => hB (by rw [← h, compl_compl])
    simp [hB, this]

/-! ### Polynomial forms -/

/-- **The polynomial coefficients**: `pderiv` and the multiplications by `Xᵢ`. -/
def polynomialWeyl (n : ℕ) : CoordinateWeyl (MvPolynomial (Fin n) ℝ) n where
  D i := (MvPolynomial.pderiv i).toLinearMap
  X i := LinearMap.mulLeft ℝ (MvPolynomial.X i)
  D_comm i j := LinearMap.ext fun p => MvPolynomial.pderiv_comm i j p
  X_comm i j := LinearMap.ext fun p => by
    simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, ← mul_assoc, mul_comm (MvPolynomial.X i)]
  D_X i j := LinearMap.ext fun p => by
    simp only [Module.End.mul_apply, LinearMap.add_apply, Derivation.coeFn_coe,
      LinearMap.mulLeft_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
    split_ifs with h
    · subst h; simp [add_comm]
    · simp [Ne.symm h]

/-- **Euler's identity on polynomial forms**: `E φ = k φ` when every coefficient is homogeneous of
degree `k`. -/
theorem euler_polynomialWeyl_of_isHomogeneous {k : ℕ}
    {φ : Finset (Fin n) → MvPolynomial (Fin n) ℝ} (hφ : ∀ A, (φ A).IsHomogeneous k) :
    (polynomialWeyl n).formCalculus.euler φ = (k : ℝ) • φ := by
  funext A
  rw [CoordinateWeyl.euler_apply, Pi.smul_apply]
  simp only [polynomialWeyl, Derivation.coeFn_coe, LinearMap.mulLeft_apply]
  rw [(hφ A).sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]

end ClassicalAnalysis
