/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Operator.AdjointSplitting
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Two-component spinors

The spinor calculus of dimension 4 [BDeSKS18, §2.1, pp. 2–3]: the half-spinor spaces `S_A` and
`S_{A'}` are `ℂ²` (`Fin 2 → ℂ`), on which `SL(2, ℂ)` acts by matrix multiplication, and indices are
raised and lowered with
`ε_{AB} = ε^{AB} = ε_{A'B'} = ε^{A'B'} = [[0, 1], [−1, 0]]` (`spinEps`):
`s^A = ε^{AB}s_B` (`spinRaise`) and `s_B = s^Aε_{AB}` (`spinLower`).

## Main results

* `spinRaise_apply_zero`, `spinRaise_apply_one`, `spinLower_spinRaise`, `spinRaise_spinLower`:
  `s^A = (s₁, −s₀)`, and lowering inverts raising.
* `sum_spinEps_mul_spinEps_right`, `sum_spinEps_mul_spinEps`: `ε_{AB}ε^{CB} = δ_A^C` and
  `ε_{AB}ε^{BC} = −δ_A^C`.
* `antisymm_eq_half_trace_smul_spinEps`: an antisymmetric `φ_{AB}` is `½φ_C{}^Cε_{AB}`;
  `sum_mul_spinRaise_eq_neg`: `φ_Aψ^A = −φ^Aψ_A`.
* `spinEps_invariant`, `spinRaise_mulVec`: `ε` is `SL(2, ℂ)`-invariant, so raising is an
  isomorphism `S_A ≅ S^A` of `SL(2, ℂ)`-modules (`S^A` as row vectors, acted on by `g⁻¹` on the
  right).
* `isCompl_spinSym_spinAntisym`, `spinAntisym_eq_span`: `S_A ⊗ S_B = S_{(AB)} ⊕ S_{[AB]}` with
  `S_{[AB]} = ℂε`; both kept by `SL(2, ℂ)` (`spinPair_mem_spinSym`).
* `spinorSquareBlock_iSupIndep`, `spinorSquareBlock_iSup_eq_top`: the six-term decomposition of
  `S ⊗ S`, `S = S_A ⊕ S^{A'}`.
* `exists_spinLower_ne_printed`, `not_sum_spinEps_mul_spinEps_printed`: the printed
  `s_B = −s^Aε_{AB}` of (1) and `ε_{AB}ε^{BC} = δ_A^C` of (3) fail.
-/

@[expose] public section

noncomputable section

open Matrix

namespace ClassicalAnalysis

/-- The spinor `ε_{AB} = ε^{AB} = [[0, 1], [−1, 0]]`. -/
def spinEps : Fin 2 → Fin 2 → ℂ := ![![0, 1], ![-1, 0]]

@[simp] theorem spinEps_zero_zero : spinEps 0 0 = 0 := rfl
@[simp] theorem spinEps_zero_one : spinEps 0 1 = 1 := rfl
@[simp] theorem spinEps_one_zero : spinEps 1 0 = -1 := rfl
@[simp] theorem spinEps_one_one : spinEps 1 1 = 0 := rfl

theorem spinEps_antisymm (A B : Fin 2) : spinEps B A = -spinEps A B := by
  fin_cases A <;> fin_cases B <;> simp

/-- Raising an index: `s^A = ε^{AB}s_B`. -/
def spinRaise (s : Fin 2 → ℂ) : Fin 2 → ℂ := fun A => ∑ B, spinEps A B * s B

/-- Lowering an index: `s_B = s^Aε_{AB}`. -/
def spinLower (s : Fin 2 → ℂ) : Fin 2 → ℂ := fun B => ∑ A, s A * spinEps A B

@[simp] theorem spinRaise_apply_zero (s : Fin 2 → ℂ) : spinRaise s 0 = s 1 := by
  simp [spinRaise, Fin.sum_univ_two]

@[simp] theorem spinRaise_apply_one (s : Fin 2 → ℂ) : spinRaise s 1 = -s 0 := by
  simp [spinRaise, Fin.sum_univ_two]

/-- (1), the example: `s^A = (s₁, −s₀)`. -/
theorem spinRaise_eq (s : Fin 2 → ℂ) : spinRaise s = ![s 1, -s 0] := by
  funext A
  fin_cases A <;> simp

theorem spinLower_spinRaise (s : Fin 2 → ℂ) : spinLower (spinRaise s) = s := by
  funext B
  fin_cases B <;> simp [spinLower, Fin.sum_univ_two]

theorem spinRaise_spinLower (s : Fin 2 → ℂ) : spinRaise (spinLower s) = s := by
  funext B
  fin_cases B <;> simp [spinLower, spinRaise, Fin.sum_univ_two]

/-- `ε_{AB}ε^{CB} = ε_A{}^C = δ_A^C`. -/
theorem sum_spinEps_mul_spinEps_right (A C : Fin 2) :
    ∑ B, spinEps A B * spinEps C B = if A = C then 1 else 0 := by
  fin_cases A <;> fin_cases C <;> simp [Fin.sum_univ_two]

/-- The printed `s_B = −s^Aε_{AB}` of (1) fails: for `s = (1, 0)`, `−s^Aε_{AB} = −s`. -/
theorem exists_spinLower_ne_printed :
    ∃ s : Fin 2 → ℂ, s ≠ fun B => -∑ A, spinRaise s A * spinEps A B := by
  refine ⟨![1, 0], fun h => ?_⟩
  have := congrFun h 0
  simp [Fin.sum_univ_two] at this
  norm_num at this

/-- The printed `ε_{AB}ε^{BC} = δ_A^C` of (3) fails: at `A = C = 0` the left side is `−1`. -/
theorem not_sum_spinEps_mul_spinEps_printed :
    ¬ ∀ A C : Fin 2, ∑ B, spinEps A B * spinEps B C = if A = C then 1 else 0 := by
  intro h
  have := h 0 0
  simp [Fin.sum_univ_two] at this
  norm_num at this

/-- `ε_{AB}ε^{BC} = −δ_A^C`, equivalently `ε^C{}_A = ε^{CB}ε_{BA} = −δ_A^C`. -/
theorem sum_spinEps_mul_spinEps (A C : Fin 2) :
    ∑ B, spinEps A B * spinEps B C = -(if A = C then 1 else 0) := by
  fin_cases A <;> fin_cases C <;> simp [Fin.sum_univ_two]

/-- (4): an antisymmetric `φ_{AB}` is `½φ_C{}^Cε_{AB}`, `φ_C{}^C = ε^{CD}φ_{CD}`. -/
theorem antisymm_eq_half_trace_smul_spinEps {φ : Fin 2 → Fin 2 → ℂ}
    (hφ : ∀ A B, φ B A = -φ A B) (A B : Fin 2) :
    φ A B = (1 / 2 : ℂ) * (∑ C, ∑ D, spinEps C D * φ C D) * spinEps A B := by
  have h00 : φ 0 0 = 0 := by have := hφ 0 0; linear_combination this / 2
  have h11 : φ 1 1 = 0 := by have := hφ 1 1; linear_combination this / 2
  have h10 := hφ 0 1
  fin_cases A <;> fin_cases B <;> simp [Fin.sum_univ_two, h00, h11, h10] <;> ring

/-- `φ_Aψ^A = −φ^Aψ_A`. -/
theorem sum_mul_spinRaise_eq_neg (φ ψ : Fin 2 → ℂ) :
    ∑ A, φ A * spinRaise ψ A = -∑ A, spinRaise φ A * ψ A := by
  simp [Fin.sum_univ_two]

/-- `ε` is `SL(2, ℂ)`-invariant: `g_A{}^C g_B{}^D ε_{CD} = ε_{AB}` for `det g = 1`, i.e.
`ε_{AB}` spans the trivial representation `Λ²(S_A)`. -/
theorem spinEps_invariant (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g.det = 1) (A B : Fin 2) :
    ∑ C, ∑ D, g A C * g B D * spinEps C D = spinEps A B := by
  rw [Matrix.det_fin_two] at hg
  fin_cases A <;> fin_cases B <;> simp [Fin.sum_univ_two] <;>
    first | ring1 | linear_combination hg | linear_combination -hg

/-- Raising intertwines the action on `S_A` with the contragredient action on `S^A` (row
vectors, `g⁻¹` on the right): `(gs)^B g_B{}^A = s^A`, i.e. `(gs)^A = s^B(g⁻¹)_B{}^A`, for
`det g = 1`. -/
theorem spinRaise_mulVec (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g.det = 1) (s : Fin 2 → ℂ) :
    Matrix.vecMul (spinRaise (g *ᵥ s)) g = spinRaise s := by
  rw [Matrix.det_fin_two] at hg
  funext A
  fin_cases A <;> simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
    first | linear_combination (s 1) * hg | linear_combination -(s 0) * hg

/-- The symmetric two-spinors `S_{(AB)}`. -/
def spinSym : Submodule ℂ (Fin 2 → Fin 2 → ℂ) where
  carrier := {φ | ∀ A B, φ A B = φ B A}
  add_mem' ha hb A B := by simp [ha A B, hb A B]
  zero_mem' _ _ := rfl
  smul_mem' c φ hφ A B := by simp [hφ A B]

/-- The antisymmetric two-spinors `S_{[AB]}`. -/
def spinAntisym : Submodule ℂ (Fin 2 → Fin 2 → ℂ) where
  carrier := {φ | ∀ A B, φ B A = -φ A B}
  add_mem' ha hb A B := by simp only [Pi.add_apply, ha A B, hb A B]; ring
  zero_mem' _ _ := by simp
  smul_mem' c φ hφ A B := by simp [hφ A B]

/-- `S_{[AB]} ≃ ℂ`: the antisymmetric two-spinors are the multiples of `ε`. -/
theorem spinAntisym_eq_span : spinAntisym = Submodule.span ℂ {spinEps} := by
  apply le_antisymm
  · intro φ hφ
    rw [Submodule.mem_span_singleton]
    refine ⟨φ 0 1, ?_⟩
    have h00 : φ 0 0 = 0 := by have := hφ 0 0; linear_combination this / 2
    have h11 : φ 1 1 = 0 := by have := hφ 1 1; linear_combination this / 2
    have h10 := hφ 0 1
    funext A B
    fin_cases A <;> fin_cases B <;> simp [h00, h11, h10]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact fun A B => spinEps_antisymm A B

/-- (5): `S_A ⊗ S_B = S_{(AB)} ⊕ S_{[AB]}`. -/
theorem isCompl_spinSym_spinAntisym : IsCompl spinSym spinAntisym := by
  constructor
  · rw [Submodule.disjoint_def]
    intro φ h1 h2
    funext A B
    have := h1 A B
    have := h2 A B
    simp only [Pi.zero_apply]
    linear_combination (h1 A B + h2 A B) / 2 - this / 2 + this / 2
  · rw [codisjoint_iff, eq_top_iff]
    intro φ _
    have hs : (fun A B => (φ A B + φ B A) / 2) ∈ spinSym := fun A B => by ring
    have ha : (fun A B => (φ A B - φ B A) / 2) ∈ spinAntisym := fun A B => by ring
    have : φ = (fun A B => (φ A B + φ B A) / 2) + (fun A B => (φ A B - φ B A) / 2) := by
      funext A B
      simp only [Pi.add_apply]
      ring
    rw [this]
    exact Submodule.add_mem_sup hs ha

/-- `SL(2, ℂ)` keeps `S_{(AB)}`: `g_A{}^C g_B{}^D φ_{CD}` is symmetric when `φ` is. -/
theorem spinPair_mem_spinSym (g : Matrix (Fin 2) (Fin 2) ℂ) {φ : Fin 2 → Fin 2 → ℂ}
    (hφ : φ ∈ spinSym) : (fun A B => ∑ C, ∑ D, g A C * g B D * φ C D) ∈ spinSym := by
  intro A B
  simp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun D _ => ?_
  rw [hφ D C]
  ring

/-! ### (6): `S ⊗ S`, `S = S_A ⊕ S^{A'}` -/

/-- The standard Hermitian form on `S ⊗ S`. -/
def spinorSquareForm :
    (Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → ℂ) →ₗ⋆[ℂ] (Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun M N => ∑ a, ∑ b, starRingEnd ℂ (M a b) * N a b)
    (fun M M' N => by
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib])
    (fun c M N => by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc])
    (fun M N N' => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c M N => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm])

theorem spinorSquareForm_self_eq_zero (M : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → ℂ)
    (h : spinorSquareForm M M = 0) : M = 0 := by
  have hnn : ∀ a b, 0 ≤ Complex.normSq (M a b) := fun a b => Complex.normSq_nonneg _
  have hsum : ∑ a, ∑ b, (Complex.normSq (M a b) : ℂ) = 0 := by
    rw [← h]
    simp only [spinorSquareForm, LinearMap.mk₂'ₛₗ_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm, Complex.mul_conj]
  have hsum' : ∑ a, ∑ b, Complex.normSq (M a b) = 0 := by exact_mod_cast hsum
  funext a b
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => hnn a b).mp hsum' a (Finset.mem_univ a)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn a b).mp h1 b (Finset.mem_univ b)
  exact Complex.normSq_eq_zero.mp h2

/-- The block `(l, r)` of `S ⊗ S` (`true` for `S_A`, `false` for `S^{A'}`): a two-index array
placed in that block. -/
def spinorBlockEmbed (l r : Bool) :
    (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → ℂ) where
  toFun M a b :=
    if a.isLeft = l ∧ b.isLeft = r then M (Sum.elim id id a) (Sum.elim id id b) else 0
  map_add' M N := by
    funext a b
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c M := by
    funext a b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- The six summands of (6): `S ⊗ S = S_{(AB)} ⊕ S_{[AB]} ⊕ S_A{}^{B'} ⊕ S^{A'}{}_B ⊕
S^{(A'B')} ⊕ S^{[A'B']}`. -/
def spinorSquareBlock : Fin 6 → Submodule ℂ (Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → ℂ) :=
  ![spinSym.map (spinorBlockEmbed true true), spinAntisym.map (spinorBlockEmbed true true),
    (⊤ : Submodule ℂ (Fin 2 → Fin 2 → ℂ)).map (spinorBlockEmbed true false),
    (⊤ : Submodule ℂ (Fin 2 → Fin 2 → ℂ)).map (spinorBlockEmbed false true),
    spinSym.map (spinorBlockEmbed false false), spinAntisym.map (spinorBlockEmbed false false)]

theorem spinorSquareForm_blockEmbed (l r l' r' : Bool) (M N : Fin 2 → Fin 2 → ℂ) :
    spinorSquareForm (spinorBlockEmbed l r M) (spinorBlockEmbed l' r' N) =
      if l = l' ∧ r = r' then ∑ A, ∑ B, starRingEnd ℂ (M A B) * N A B else 0 := by
  simp only [spinorSquareForm, LinearMap.mk₂'ₛₗ_apply, spinorBlockEmbed, LinearMap.coe_mk,
    AddHom.coe_mk, Fintype.sum_sum_type, Sum.isLeft_inl, Sum.isLeft_inr, Sum.elim_inl,
    Sum.elim_inr, id]
  cases l <;> cases r <;> cases l' <;> cases r' <;> simp

theorem sum_conj_mul_eq_zero_of_sym_antisym {M N : Fin 2 → Fin 2 → ℂ} (hM : M ∈ spinSym)
    (hN : N ∈ spinAntisym) : ∑ A, ∑ B, starRingEnd ℂ (M A B) * N A B = 0 := by
  have h00 : N 0 0 = 0 := by have := hN 0 0; linear_combination this / 2
  have h11 : N 1 1 = 0 := by have := hN 1 1; linear_combination this / 2
  have h10 := hN 0 1
  have hM10 := hM 1 0
  simp [Fin.sum_univ_two, h00, h11, h10, hM10]

theorem sum_conj_mul_eq_zero_of_antisym_sym {M N : Fin 2 → Fin 2 → ℂ} (hM : M ∈ spinAntisym)
    (hN : N ∈ spinSym) : ∑ A, ∑ B, starRingEnd ℂ (M A B) * N A B = 0 := by
  have h00 : M 0 0 = 0 := by have := hM 0 0; linear_combination this / 2
  have h11 : M 1 1 = 0 := by have := hM 1 1; linear_combination this / 2
  have h10 := hM 0 1
  have hN10 := hN 1 0
  simp [Fin.sum_univ_two, h00, h11, h10, hN10]

/-- (6), the independence. -/
theorem spinorSquareBlock_iSupIndep : iSupIndep spinorSquareBlock := by
  refine iSupIndep_of_orthogonal spinorSquareForm spinorSquareForm_self_eq_zero _ ?_
  intro i j hij u hu w hw
  fin_cases i <;> fin_cases j <;> simp only [spinorSquareBlock, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val, Submodule.mem_map] at hu hw <;>
    obtain ⟨M, hM, rfl⟩ := hu <;> obtain ⟨N, hN, rfl⟩ := hw <;>
    simp [spinorSquareForm_blockEmbed] at hij ⊢
  all_goals first
    | simpa [Fin.sum_univ_two] using sum_conj_mul_eq_zero_of_sym_antisym hM hN
    | simpa [Fin.sum_univ_two] using sum_conj_mul_eq_zero_of_antisym_sym hM hN

/-- (6), the spanning. -/
theorem spinorSquareBlock_iSup_eq_top : ⨆ i, spinorSquareBlock i = ⊤ := by
  rw [eq_top_iff]
  intro M _
  set L : Bool → Bool → Fin 2 → Fin 2 → ℂ := fun l r A B =>
    M (if l then .inl A else .inr A) (if r then .inl B else .inr B) with hL
  have hdecomp : M = spinorBlockEmbed true true (fun A B => (L true true A B + L true true B A) / 2)
      + spinorBlockEmbed true true (fun A B => (L true true A B - L true true B A) / 2)
      + spinorBlockEmbed true false (L true false) + spinorBlockEmbed false true (L false true)
      + spinorBlockEmbed false false (fun A B => (L false false A B + L false false B A) / 2)
      + spinorBlockEmbed false false
        (fun A B => (L false false A B - L false false B A) / 2) := by
    funext a b
    rcases a with A | A <;> rcases b with B | B <;>
      simp [spinorBlockEmbed, L] <;> ring
  rw [hdecomp]
  have hmem : ∀ i, ∀ x ∈ spinorSquareBlock i, x ∈ ⨆ i, spinorSquareBlock i :=
    fun i x hx => Submodule.mem_iSup_of_mem i hx
  refine add_mem (add_mem (add_mem (add_mem (add_mem (hmem 0 _ ?_) (hmem 1 _ ?_))
    (hmem 2 _ ?_)) (hmem 3 _ ?_)) (hmem 4 _ ?_)) (hmem 5 _ ?_)
  · exact ⟨_, fun A B => by ring, rfl⟩
  · exact ⟨_, fun A B => by ring, rfl⟩
  · exact ⟨_, trivial, rfl⟩
  · exact ⟨_, trivial, rfl⟩
  · exact ⟨_, fun A B => by ring, rfl⟩
  · exact ⟨_, fun A B => by ring, rfl⟩

/-- (6): the six summands are independent and span `S ⊗ S`. -/
theorem spinorSquareBlock_decomposition :
    iSupIndep spinorSquareBlock ∧ ⨆ i, spinorSquareBlock i = ⊤ :=
  ⟨spinorSquareBlock_iSupIndep, spinorSquareBlock_iSup_eq_top⟩

end ClassicalAnalysis
