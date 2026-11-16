/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Spinor.MasslessSpinOneKernels

/-!
# The Fischer decomposition for massless fields of spin 1

[BDeSKS18, §§4–6, pp. 6–14].  `P_k ⊗ S_{AA'}` is `fieldHom k`, `P_k ⊗ S_{(AB)}` (equally
`P_k ⊗ S_{(A'B')}`) is `symHom k`, their harmonic parts `fieldHarm k`, `symHarm k`; the kernels are
`kerDPlus k`, `kerDMinus k` and `kerEEF k` (`Ker E⁺ ∩ Ker E⁻ ∩ Ker F`), all with their adjoint
splittings in `ClassicalAnalysis/Spinor/MasslessSpinOneKernels.lean`.

## The method

No representation theory is used.  The Hermitian Fischer form on fields (`fieldForm`) is positive
definite and makes each dual operator the adjoint of its operator, so every operator `T` splits
the space it acts on as `Ker T ⊕ T*(…)` (`sup_ker_map_adjoint_eq`: `kerDPlus_sup_map_dualDPlus`,
`kerDMinus_sup_map_dualDMinus`, `kerEEF_sup_map_tripleDual`, `symHarm_sup_map`,
`fieldHarm_sup_map`).  The composition rules of `ClassicalAnalysis/Spinor/MasslessSpinOne.lean` bring the
images back to the pieces of one degree less and to `|x|²` times the space two degrees down
(`symHom_le_fischerBasePlus`, `symHom_le_fischerBaseMinus`, `fieldHom_le_fischerBaseVector`); the
pieces are harmonic (`fischerBasePlus_le_fieldHarm`, …) and pairwise orthogonal
(`fischerBasePlus_orth`, …), harmonic layers `|x|^{2j}H_n` being orthogonal
(`fieldForm_fieldRadiusPow_eq_zero`); `layerPiece_iSupIndep` and `layerPiece_iSup` assemble the
decompositions.  The dimensions follow from injectivity on the kernels (`D⁺(D⁺)* = (n + 3)/2` on
`Ker E⁺ ∩ Ker E⁻ ∩ Ker F`, `E⁺(E⁺)* = n + 2` on `Ker D⁺`, …) and the count
`dim H_n ⊗ S_{(AB)} = 3(n + 1)²`.

## Main results

* `fischerPlus_decomposition`, `fischerMinus_decomposition` (`…_fin`): Theorems 6.1 and 6.2;
* `fischerVector_decomposition`: Theorem 6.3 corrected, all summands orthogonal, with the harmonic
  part `harmonicDualF` of `F*(H)`; `fischerVectorF_decomposition`: the same with `F*(H)`;
  `fischerVectorPrinted_iSup_ne`: the printed Theorem 6.3 fails at `k = 0`, and
  `dualEPlus_dualDPlus_eq_dualEMinus_dualDMinus`: its two composites, read with matching signs,
  coincide;
* `symHom_harmonic_decomposition`, `fieldHom_harmonic_decomposition` and
  `symHarm_decomposition_plus`, `symHarm_decomposition_minus`, `fieldHarm_decomposition`:
  Lemmas 4.1–4.3;
* `finrank_kerDPlus_and_kerDMinus` (`(k + 3)(k + 1)`), `finrank_kerEEF` (`(k + 2)²`),
  `kerEEF_eq_map_massG` (`Ker E⁺ ∩ Ker E⁻ ∩ Ker F = ∇(H_{k+1})`): Lemmas 5.1–5.3;
* `kerDPlus_decomposition`: `Ker D⁺ = ⨁_j Ker D⁺_j`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Module

namespace ClassicalAnalysis

local notation "Pk" k => homogeneousSubmodule (Fin 4) ℂ k

/-! ### Theorem 6.1: the selfdual case -/

/-- The three harmonic pieces of degree `n` in Theorem 6.1: `Ker D⁺_n`, `(D⁺)*(Ker E⁺ ∩ Ker E⁻ ∩
Ker F)_{n−1}` and `(D⁺)*(E⁻)*(Ker D⁻_{n−2})`. -/
def fischerBasePlus (n : ℕ) : Fin 3 → Submodule ℂ SpinField :=
  ![kerDPlus n, if 1 ≤ n then (kerEEF (n - 1)).map dualDPlus else ⊥,
    if 2 ≤ n then (kerDMinus (n - 2)).map (dualDPlus ∘ₗ dualEMinus) else ⊥]

/-- The three harmonic pieces of degree `n` in Theorem 6.2. -/
def fischerBaseMinus (n : ℕ) : Fin 3 → Submodule ℂ SpinField :=
  ![kerDMinus n, if 1 ≤ n then (kerEEF (n - 1)).map dualDMinus else ⊥,
    if 2 ≤ n then (kerDPlus (n - 2)).map (dualDMinus ∘ₗ dualEPlus) else ⊥]

theorem fischerBasePlus_le_fieldHarm (n : ℕ) (t : Fin 3) : fischerBasePlus n t ≤ fieldHarm n := by
  fin_cases t <;> simp only [fischerBasePlus, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val]
  · exact kerDPlus_le_fieldHarm n
  · split_ifs with h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      simpa using map_dualDPlus_kerEEF_le m
    · exact bot_le
  · split_ifs with h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      simpa using map_dualDPlus_dualEMinus_kerDMinus_le m
    · exact bot_le

theorem fischerBaseMinus_le_fieldHarm (n : ℕ) (t : Fin 3) :
    fischerBaseMinus n t ≤ fieldHarm n := by
  fin_cases t <;> simp only [fischerBaseMinus, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val]
  · exact kerDMinus_le_fieldHarm n
  · split_ifs with h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      simpa using map_dualDMinus_kerEEF_le m
    · exact bot_le
  · split_ifs with h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      simpa using map_dualDMinus_dualEPlus_kerDPlus_le m
    · exact bot_le

theorem fischerBasePlus_le_symHom (n : ℕ) (t : Fin 3) : fischerBasePlus n t ≤ symHom n := by
  intro φ hφ
  refine ⟨?_, (fischerBasePlus_le_fieldHarm n t hφ).1⟩
  fin_cases t <;> simp only [fischerBasePlus, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] at hφ
  · exact hφ.1.1
  · split_ifs at hφ
    · obtain ⟨ψ, -, rfl⟩ := hφ
      exact dualDPlus_mem_symField ψ
    · rw [(Submodule.mem_bot ℂ).mp hφ]; exact symField.zero_mem
  · split_ifs at hφ
    · obtain ⟨ψ, -, rfl⟩ := hφ
      exact dualDPlus_mem_symField _
    · rw [(Submodule.mem_bot ℂ).mp hφ]; exact symField.zero_mem

theorem fischerBaseMinus_le_symHom (n : ℕ) (t : Fin 3) : fischerBaseMinus n t ≤ symHom n := by
  intro φ hφ
  refine ⟨?_, (fischerBaseMinus_le_fieldHarm n t hφ).1⟩
  fin_cases t <;> simp only [fischerBaseMinus, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] at hφ
  · exact hφ.1.1
  · split_ifs at hφ
    · obtain ⟨ψ, -, rfl⟩ := hφ
      exact dualDMinus_mem_symField ψ
    · rw [(Submodule.mem_bot ℂ).mp hφ]; exact symField.zero_mem
  · split_ifs at hφ
    · obtain ⟨ψ, -, rfl⟩ := hφ
      exact dualDMinus_mem_symField _
    · rw [(Submodule.mem_bot ℂ).mp hφ]; exact symField.zero_mem

theorem fieldForm_kerDPlus_dualDPlus {a : SpinField} (ha : a ∈ kerDPlus n) (ψ : SpinField) :
    fieldForm a (dualDPlus ψ) = 0 := by
  rw [← fieldForm_massDPlus ha.1.1, show massDPlus a = 0 from ha.2, map_zero,
    LinearMap.zero_apply]

theorem fieldForm_kerDMinus_dualDMinus {a : SpinField} (ha : a ∈ kerDMinus n) (ψ : SpinField) :
    fieldForm a (dualDMinus ψ) = 0 := by
  rw [← fieldForm_massDMinus ha.1.1, show massDMinus a = 0 from ha.2, map_zero,
    LinearMap.zero_apply]

theorem fieldForm_dualDPlus_kerEEF_dualEMinus {ψ φ : SpinField} (hψ : ψ ∈ kerEEF n)
    (hφ : φ ∈ symField) : fieldForm (dualDPlus ψ) (dualDPlus (dualEMinus φ)) = 0 := by
  apply fieldForm_eq_zero_symm
  rw [fieldForm_dualDPlus (dualDPlus_mem_symField ψ), massDPlus_dualDPlus_of_kerEEF hψ, map_smul,
    smul_eq_mul, ← fieldForm_conj, ← fieldForm_massEMinus ψ hφ, (mem_kerEEF.mp hψ).2.2.1]
  simp

theorem fieldForm_dualDMinus_kerEEF_dualEPlus {ψ φ : SpinField} (hψ : ψ ∈ kerEEF n)
    (hφ : φ ∈ symField) : fieldForm (dualDMinus ψ) (dualDMinus (dualEPlus φ)) = 0 := by
  apply fieldForm_eq_zero_symm
  rw [fieldForm_dualDMinus (dualDMinus_mem_symField ψ), massDMinus_dualDMinus_of_kerEEF hψ,
    map_smul, smul_eq_mul, ← fieldForm_conj, ← fieldForm_massEPlus ψ hφ, (mem_kerEEF.mp hψ).2.1]
  simp

theorem fischerBasePlus_orth (n : ℕ) (t t' : Fin 3) (htt : t ≠ t') (a : SpinField)
    (ha : a ∈ fischerBasePlus n t) (b : SpinField) (hb : b ∈ fischerBasePlus n t') :
    fieldForm a b = 0 := by
  have key : ∀ t t' : Fin 3, t < t' → ∀ a ∈ fischerBasePlus n t, ∀ b ∈ fischerBasePlus n t',
      fieldForm a b = 0 := by
    intro t t' hlt a ha b hb
    fin_cases t <;> fin_cases t' <;> (try simp at hlt) <;>
      simp only [fischerBasePlus, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val] at ha hb <;> split_ifs at ha hb <;>
      try (first
        | (rw [(Submodule.mem_bot ℂ).mp hb]; simp)
        | (rw [(Submodule.mem_bot ℂ).mp ha]; simp))
    · obtain ⟨ψ, -, rfl⟩ := hb; exact fieldForm_kerDPlus_dualDPlus ha ψ
    · obtain ⟨ψ, -, rfl⟩ := hb; exact fieldForm_kerDPlus_dualDPlus ha _
    · obtain ⟨ψ, hψ, rfl⟩ := ha
      obtain ⟨φ, hφ, rfl⟩ := hb
      exact fieldForm_dualDPlus_kerEEF_dualEMinus hψ hφ.1.1
  rcases lt_or_gt_of_ne htt with h | h
  · exact key t t' h a ha b hb
  · exact fieldForm_eq_zero_symm (key t' t h b hb a ha)

theorem fischerBaseMinus_orth (n : ℕ) (t t' : Fin 3) (htt : t ≠ t') (a : SpinField)
    (ha : a ∈ fischerBaseMinus n t) (b : SpinField) (hb : b ∈ fischerBaseMinus n t') :
    fieldForm a b = 0 := by
  have key : ∀ t t' : Fin 3, t < t' → ∀ a ∈ fischerBaseMinus n t, ∀ b ∈ fischerBaseMinus n t',
      fieldForm a b = 0 := by
    intro t t' hlt a ha b hb
    fin_cases t <;> fin_cases t' <;> (try simp at hlt) <;>
      simp only [fischerBaseMinus, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val] at ha hb <;> split_ifs at ha hb <;>
      try (first
        | (rw [(Submodule.mem_bot ℂ).mp hb]; simp)
        | (rw [(Submodule.mem_bot ℂ).mp ha]; simp))
    · obtain ⟨ψ, -, rfl⟩ := hb; exact fieldForm_kerDMinus_dualDMinus ha ψ
    · obtain ⟨ψ, -, rfl⟩ := hb; exact fieldForm_kerDMinus_dualDMinus ha _
    · obtain ⟨ψ, hψ, rfl⟩ := ha
      obtain ⟨φ, hφ, rfl⟩ := hb
      exact fieldForm_dualDMinus_kerEEF_dualEPlus hψ hφ.1.1
  rcases lt_or_gt_of_ne htt with h | h
  · exact key t t' h a ha b hb
  · exact fieldForm_eq_zero_symm (key t' t h b hb a ha)


theorem fischerBasePlus_one (m : ℕ) :
    fischerBasePlus (m + 1) 1 = (kerEEF m).map dualDPlus := by
  simp [fischerBasePlus]

theorem fischerBasePlus_two (m : ℕ) :
    fischerBasePlus (m + 2) 2 = (kerDMinus m).map (dualDPlus ∘ₗ dualEMinus) := by
  simp [fischerBasePlus]

theorem fischerBaseMinus_one (m : ℕ) :
    fischerBaseMinus (m + 1) 1 = (kerEEF m).map dualDMinus := by
  simp [fischerBaseMinus]

theorem fischerBaseMinus_two (m : ℕ) :
    fischerBaseMinus (m + 2) 2 = (kerDPlus m).map (dualDMinus ∘ₗ dualEPlus) := by
  simp [fischerBaseMinus]

/-- The spanning step of Theorem 6.1. -/
theorem symHom_le_fischerBasePlus (n : ℕ) :
    symHom n ≤ (⨆ t, fischerBasePlus n t) ⊔
      (if 2 ≤ n then (symHom (n - 2)).map fieldRadiusSq else ⊥) := by
  match n with
  | 0 =>
    intro φ hφ
    refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem 0 ?_)
    simpa [fischerBasePlus, kerDPlus_zero] using hφ
  | 1 =>
    rw [← kerDPlus_sup_map_dualDPlus 0, ← kerEEF_zero]
    refine sup_le (le_sup_of_le_left (le_iSup_of_le 0 (by simp [fischerBasePlus])))
      (le_sup_of_le_left (le_iSup_of_le 1 (by simp [fischerBasePlus])))
  | m + 2 =>
    simp only [show 2 ≤ m + 2 from by omega, ite_true, show m + 2 - 2 = m from by omega]
    rw [← kerDPlus_sup_map_dualDPlus (m + 1), ← kerEEF_sup_map_tripleDual m, Submodule.map_sup]
    refine sup_le (le_sup_of_le_left (le_iSup_of_le 0 (by simp [fischerBasePlus]))) (sup_le
      (le_sup_of_le_left (le_iSup_of_le 1 (by rw [fischerBasePlus_one]))) ?_)
    refine (Submodule.map_mono (map_tripleDual_le m)).trans ?_
    rw [Submodule.map_sup, Submodule.map_sup]
    refine sup_le (sup_le ?_ ?_) ?_
    · rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      refine Submodule.mem_sup_right ⟨(-(1 / 2) : ℂ) • φ, (symHom m).smul_mem _ hφ, ?_⟩
      rw [dualDPlus_dualEPlus hφ.1, map_smul]
    · rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      match m, hφ with
      | 0, hφ =>
        refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem 2 ?_)
        rw [fischerBasePlus_two]
        exact ⟨φ, kerDMinus_zero.symm.le hφ, rfl⟩
      | m' + 1, hφ =>
        rw [← kerDMinus_sup_map_dualDMinus m'] at hφ
        obtain ⟨a, ha, b, ⟨ψ, hψ, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hφ
        rw [map_add, map_add]
        refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem 2 ?_))
          (Submodule.mem_sup_right ?_)
        · rw [fischerBasePlus_two]
          exact ⟨a, ha, rfl⟩
        · refine ⟨(-(1 / 2) : ℂ) • dualDPlus ψ, (symHom _).smul_mem _ (dualDPlus_mem hψ), ?_⟩
          rw [dualDPlus_dualEMinus_dualDMinus, map_smul]
    · rintro _ ⟨_, ⟨f, -, rfl⟩, rfl⟩
      rw [dualDPlus_dualF]
      exact Submodule.zero_mem _

/-- The spanning step of Theorem 6.2. -/
theorem symHom_le_fischerBaseMinus (n : ℕ) :
    symHom n ≤ (⨆ t, fischerBaseMinus n t) ⊔
      (if 2 ≤ n then (symHom (n - 2)).map fieldRadiusSq else ⊥) := by
  match n with
  | 0 =>
    intro φ hφ
    refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem 0 ?_)
    simpa [fischerBaseMinus, kerDMinus_zero] using hφ
  | 1 =>
    rw [← kerDMinus_sup_map_dualDMinus 0, ← kerEEF_zero]
    refine sup_le (le_sup_of_le_left (le_iSup_of_le 0 (by simp [fischerBaseMinus])))
      (le_sup_of_le_left (le_iSup_of_le 1 (by simp [fischerBaseMinus])))
  | m + 2 =>
    simp only [show 2 ≤ m + 2 from by omega, ite_true, show m + 2 - 2 = m from by omega]
    rw [← kerDMinus_sup_map_dualDMinus (m + 1), ← kerEEF_sup_map_tripleDual m, Submodule.map_sup]
    refine sup_le (le_sup_of_le_left (le_iSup_of_le 0 (by simp [fischerBaseMinus]))) (sup_le
      (le_sup_of_le_left (le_iSup_of_le 1 (by rw [fischerBaseMinus_one]))) ?_)
    refine (Submodule.map_mono (map_tripleDual_le m)).trans ?_
    rw [Submodule.map_sup, Submodule.map_sup]
    refine sup_le (sup_le ?_ ?_) ?_
    · rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      match m, hφ with
      | 0, hφ =>
        refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem 2 ?_)
        rw [fischerBaseMinus_two]
        exact ⟨φ, kerDPlus_zero.symm.le hφ, rfl⟩
      | m' + 1, hφ =>
        rw [← kerDPlus_sup_map_dualDPlus m'] at hφ
        obtain ⟨a, ha, b, ⟨ψ, hψ, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hφ
        rw [map_add, map_add]
        refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem 2 ?_))
          (Submodule.mem_sup_right ?_)
        · rw [fischerBaseMinus_two]
          exact ⟨a, ha, rfl⟩
        · refine ⟨(-(1 / 2) : ℂ) • dualDMinus ψ, (symHom _).smul_mem _ (dualDMinus_mem hψ), ?_⟩
          rw [dualDMinus_dualEPlus_dualDPlus, map_smul]
    · rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      refine Submodule.mem_sup_right ⟨(-(1 / 2) : ℂ) • φ, (symHom m).smul_mem _ hφ, ?_⟩
      rw [dualDMinus_dualEMinus hφ.1, map_smul]
    · rintro _ ⟨_, ⟨f, -, rfl⟩, rfl⟩
      rw [dualDMinus_dualF]
      exact Submodule.zero_mem _

/-- **Theorem 6.1**, the Fischer decomposition for selfdual massless fields of spin 1:
`P_k ⊗ S_{(AB)} = ⨁_j |x|^{2j}Ker D⁺_{k−2j} ⊕ ⨁_j |x|^{2j}(D⁺)*(Ker E⁺ ∩ Ker E⁻ ∩ Ker F)_{k−2j−1}
⊕ ⨁_j |x|^{2j}(D⁺)*(E⁻)*(Ker D⁻_{k−2j−2})`, as an independent spanning family of subspaces. -/
theorem fischerPlus_decomposition (k : ℕ) :
    iSupIndep (layerPiece fieldRadiusSq fischerBasePlus k) ∧
      ⨆ i, layerPiece fieldRadiusSq fischerBasePlus k i = symHom k :=
  ⟨layerPiece_iSupIndep fieldForm (fun _ h => fieldForm_self_eq_zero h) fieldRadiusSq fieldHarm
      fieldForm_horth fieldForm_hself fischerBasePlus fischerBasePlus_le_fieldHarm
      fischerBasePlus_orth k,
    layerPiece_iSup fieldRadiusSq fischerBasePlus symHom symHom_le_fischerBasePlus
      fischerBasePlus_le_symHom map_fieldRadiusSq_symHom_le k⟩

/-- **Theorem 6.2**, the Fischer decomposition for anti-selfdual massless fields of spin 1. -/
theorem fischerMinus_decomposition (k : ℕ) :
    iSupIndep (layerPiece fieldRadiusSq fischerBaseMinus k) ∧
      ⨆ i, layerPiece fieldRadiusSq fischerBaseMinus k i = symHom k :=
  ⟨layerPiece_iSupIndep fieldForm (fun _ h => fieldForm_self_eq_zero h) fieldRadiusSq fieldHarm
      fieldForm_horth fieldForm_hself fischerBaseMinus fischerBaseMinus_le_fieldHarm
      fischerBaseMinus_orth k,
    layerPiece_iSup fieldRadiusSq fischerBaseMinus symHom symHom_le_fischerBaseMinus
      fischerBaseMinus_le_symHom map_fieldRadiusSq_symHom_le k⟩


/-! ### Theorem 6.3: fields with values in `S_{AA'}` -/

theorem fieldLap_fieldRadiusSq {k : ℕ} {φ : SpinField} (hφ : φ ∈ fieldHom k) :
    fieldLap (fieldRadiusSq φ) = fieldRadiusSq (fieldLap φ) + ((8 + 4 * k : ℕ) : ℂ) • φ := by
  rw [mem_fieldHom] at hφ
  funext A B
  simp only [fieldLap_apply, fieldRadiusSq_apply, Pi.add_apply, Pi.smul_apply,
    polyLaplacian_polyRadiusSq_mul (hφ A B)]

theorem dualF_fieldRadiusSq (f : MvPolynomial (Fin 4) ℂ) :
    dualF (polyRadiusSq ℂ 4 * f) = fieldRadiusSq (dualF f) := by
  funext A B
  simp only [dualF, massFMul_apply, fieldRadiusSq_apply]
  ring

theorem dualEPlus_dualDPlus (ψ : SpinField) :
    dualEPlus (dualDPlus ψ) = (1 / 2 : ℂ) • (dualF (dualG ψ) - fieldRadiusSq ψ) := by
  simp only [dualEPlus, dualDPlus, dualF, dualG, LinearMap.neg_apply, LinearMap.smul_apply,
    map_smul, massEPlusMul_massDPlusMulRaw]
  module

theorem dualEMinus_dualDMinus (ψ : SpinField) :
    dualEMinus (dualDMinus ψ) = (1 / 2 : ℂ) • (dualF (dualG ψ) - fieldRadiusSq ψ) := by
  simp only [dualEMinus, dualDMinus, dualF, dualG, LinearMap.neg_apply, LinearMap.smul_apply,
    map_smul, massEMinusMul_massDMinusMulRaw]
  module

theorem dualG_mem {k : ℕ} {ψ : SpinField} (hψ : ψ ∈ fieldHom k) : dualG ψ ∈ Pk (k + 1) :=
  massGMul_mem hψ

theorem dualF_mem {k : ℕ} {f : MvPolynomial (Fin 4) ℂ} (hf : f ∈ Pk k) :
    dualF f ∈ fieldHom (k + 1) := massFMul_mem hf

theorem massG_eq_zero_of_mem_zero {f : MvPolynomial (Fin 4) ℂ} (hf : f ∈ Pk 0) : massG f = 0 := by
  funext A A'
  simp [spinNabla_eq_zero_of_mem_zero hf]

/-- The harmonic part of `F*h`: `Y(h) = x_{AA'}h − |x|²∇_{AA'}h/(2n)` for `h ∈ H_{n−1}`. -/
def harmonicDualF (n : ℕ) : MvPolynomial (Fin 4) ℂ →ₗ[ℂ] SpinField :=
  dualF - ((1 : ℂ) / (2 * n)) • (fieldRadiusSq ∘ₗ massG)

theorem harmonicDualF_apply (n : ℕ) (f : MvPolynomial (Fin 4) ℂ) :
    harmonicDualF n f = dualF f - ((1 : ℂ) / (2 * n)) • fieldRadiusSq (massG f) := rfl

theorem harmonicDualF_mem {m : ℕ} {h : MvPolynomial (Fin 4) ℂ} (hh : h ∈ harmonicSubmodule ℂ 4 m) :
    harmonicDualF (m + 1) h ∈ fieldHarm (m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : massG h = 0 := massG_eq_zero_of_mem_zero hh.1
    refine ⟨?_, ?_⟩
    · rw [harmonicDualF_apply, h0, map_zero, smul_zero, sub_zero]
      exact dualF_mem hh.1
    · show fieldLap _ = 0
      rw [harmonicDualF_apply, h0, map_zero, smul_zero, sub_zero, dualF, fieldLap_massFMul,
        show polyLaplacian ℂ 4 h = 0 from hh.2, h0]
      simp
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hG : massG h ∈ fieldHom m' := massG_mem hh.1
    have hΔ : polyLaplacian ℂ 4 h = 0 := hh.2
    refine ⟨?_, ?_⟩
    · rw [harmonicDualF_apply]
      exact (fieldHom _).sub_mem (dualF_mem hh.1) ((fieldHom _).smul_mem _ (fieldRadiusSq_mem hG))
    · show fieldLap _ = 0
      rw [harmonicDualF_apply, map_sub, map_smul, fieldLap_fieldRadiusSq hG, fieldLap_massG, hΔ,
        dualF, fieldLap_massFMul, hΔ]
      simp only [map_zero, zero_add]
      rw [smul_smul]
      have : (1 : ℂ) / (2 * ((m' + 1 + 1 : ℕ) : ℂ)) * ((8 + 4 * m' : ℕ) : ℂ) = 2 := by
        have hne : ((m' + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [div_mul_eq_mul_div, one_mul, div_eq_iff (mul_ne_zero two_ne_zero hne)]
        push_cast
        ring
      rw [this, sub_self]

/-- The four harmonic pieces of degree `n` in Theorem 6.3 (corrected): `(Ker E⁺ ∩ Ker E⁻ ∩ Ker
F)_n`, `(E⁺)*(Ker D⁺_{n−1})`, `(E⁻)*(Ker D⁻_{n−1})` and the harmonic part of `F*(H_{n−1})`. -/
def fischerBaseVector (n : ℕ) : Fin 4 → Submodule ℂ SpinField :=
  ![kerEEF n, if 1 ≤ n then (kerDPlus (n - 1)).map dualEPlus else ⊥,
    if 1 ≤ n then (kerDMinus (n - 1)).map dualEMinus else ⊥,
    if 1 ≤ n then (harmonicSubmodule ℂ 4 (n - 1)).map (harmonicDualF n) else ⊥]

theorem map_dualEPlus_kerDPlus_le (m : ℕ) : (kerDPlus m).map dualEPlus ≤ fieldHarm (m + 1) := by
  rintro _ ⟨φ, ⟨⟨hs, hh⟩, hD⟩, rfl⟩
  have hD : massDPlus φ = 0 := hD
  refine ⟨dualEPlus_mem hh, show fieldLap _ = 0 from ?_⟩
  have hL : fieldLap φ = 0 := by rw [← neg_eq_zero, ← massEPlusRaw_massDPlus hs, hD, map_zero]
  simp only [dualEPlus, LinearMap.neg_apply, map_neg, fieldLap_massEPlusMul, hL, hD]
  simp

theorem map_dualEMinus_kerDMinus_le (m : ℕ) :
    (kerDMinus m).map dualEMinus ≤ fieldHarm (m + 1) := by
  rintro _ ⟨φ, ⟨⟨hs, hh⟩, hD⟩, rfl⟩
  have hD : massDMinus φ = 0 := hD
  refine ⟨dualEMinus_mem hh, show fieldLap _ = 0 from ?_⟩
  have hL : fieldLap φ = 0 := by rw [← neg_eq_zero, ← massEMinusRaw_massDMinus hs, hD, map_zero]
  simp only [dualEMinus, LinearMap.neg_apply, map_neg, fieldLap_massEMinusMul, hL, hD]
  simp

theorem fischerBaseVector_le_fieldHarm (n : ℕ) (t : Fin 4) :
    fischerBaseVector n t ≤ fieldHarm n := by
  fin_cases t <;> simp only [fischerBaseVector, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val]
  · exact kerEEF_le_fieldHarm n
  all_goals
    split_ifs with h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      first
        | simpa using map_dualEPlus_kerDPlus_le m
        | simpa using map_dualEMinus_kerDMinus_le m
        | (simp only [add_tsub_cancel_right]
           rintro _ ⟨f, hf, rfl⟩
           exact harmonicDualF_mem hf)
    · exact bot_le

theorem fieldForm_harmonic_fieldRadiusSq {a : SpinField} (ha : a ∈ fieldHarm n) (u : SpinField) :
    fieldForm a (fieldRadiusSq u) = 0 := by
  rw [← fieldForm_conj, fieldForm_fieldRadiusSq, show fieldLap a = 0 from ha.2]
  simp

theorem fieldForm_harmonicDualF {a : SpinField} (ha : a ∈ fieldHarm n) (m : ℕ)
    (f : MvPolynomial (Fin 4) ℂ) :
    fieldForm a (harmonicDualF m f) = hermFischer (massF a) f := by
  rw [harmonicDualF_apply, map_sub, map_smul, fieldForm_harmonic_fieldRadiusSq ha,
    ← hermFischer_massF]
  simp

theorem fischerBaseVector_orth (n : ℕ) (t t' : Fin 4) (htt : t ≠ t') (a : SpinField)
    (ha : a ∈ fischerBaseVector n t) (b : SpinField) (hb : b ∈ fischerBaseVector n t') :
    fieldForm a b = 0 := by
  have key : ∀ t t' : Fin 4, t < t' → ∀ a ∈ fischerBaseVector n t,
      ∀ b ∈ fischerBaseVector n t', fieldForm a b = 0 := by
    intro t t' hlt a ha b hb
    have haH := fischerBaseVector_le_fieldHarm n t ha
    fin_cases t <;> fin_cases t' <;> (try simp at hlt) <;>
      simp only [fischerBaseVector, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val] at ha hb <;> (try split_ifs at ha hb) <;>
      try (rw [(Submodule.mem_bot ℂ).mp hb]; simp)
    · obtain ⟨φ, hφ, rfl⟩ := hb
      rw [← fieldForm_massEPlus a hφ.1.1, (mem_kerEEF.mp ha).2.1]
      simp
    · obtain ⟨φ, hφ, rfl⟩ := hb
      rw [← fieldForm_massEMinus a hφ.1.1, (mem_kerEEF.mp ha).2.2.1]
      simp
    · obtain ⟨f, -, rfl⟩ := hb
      rw [fieldForm_harmonicDualF haH, (mem_kerEEF.mp ha).2.2.2]
      simp
    · obtain ⟨φ, hφ, rfl⟩ := ha
      obtain ⟨ψ, hψ, rfl⟩ := hb
      apply fieldForm_eq_zero_symm
      rw [← fieldForm_massEPlus _ hφ.1.1, massEPlus, LinearMap.smul_apply, dualEMinus,
        LinearMap.neg_apply, map_neg, massEPlusRaw_massEMinusMul hψ.1.1,
        show massDMinus ψ = 0 from hψ.2]
      simp
    · obtain ⟨φ, hφ, rfl⟩ := ha
      obtain ⟨f, -, rfl⟩ := hb
      rw [fieldForm_harmonicDualF haH, dualEPlus, LinearMap.neg_apply, map_neg,
        massF_massEPlusMul hφ.1.1, show massDPlus φ = 0 from hφ.2]
      simp
    · obtain ⟨φ, hφ, rfl⟩ := ha
      obtain ⟨f, -, rfl⟩ := hb
      rw [fieldForm_harmonicDualF haH, dualEMinus, LinearMap.neg_apply, map_neg,
        massF_massEMinusMul hφ.1.1, show massDMinus φ = 0 from hφ.2]
      simp
  rcases lt_or_gt_of_ne htt with h | h
  · exact key t t' h a ha b hb
  · exact fieldForm_eq_zero_symm (key t' t h b hb a ha)


theorem smul_fieldRadiusSq_mem_map {n : ℕ} {x : SpinField} (hx : x ∈ fieldHom n) (c : ℂ) :
    c • fieldRadiusSq x ∈ (fieldHom n).map fieldRadiusSq :=
  ⟨c • x, (fieldHom n).smul_mem c hx, map_smul _ _ _⟩

theorem fischerBaseVector_three (m : ℕ) :
    fischerBaseVector (m + 1) 3 = (harmonicSubmodule ℂ 4 m).map (harmonicDualF (m + 1)) := by
  simp [fischerBaseVector]

theorem fischerBaseVector_one (m : ℕ) :
    fischerBaseVector (m + 1) 1 = (kerDPlus m).map dualEPlus := by
  simp [fischerBaseVector]

theorem fischerBaseVector_two (m : ℕ) :
    fischerBaseVector (m + 1) 2 = (kerDMinus m).map dualEMinus := by
  simp [fischerBaseVector]

/-- `F*(P_m)` in the decomposition of `P_{m+1} ⊗ S_{AA'}`. -/
theorem dualF_mem_fischerBaseVector {m : ℕ} {f : MvPolynomial (Fin 4) ℂ} (hf : f ∈ Pk m) :
    dualF f ∈ (⨆ t, fischerBaseVector (m + 1) t) ⊔
      (if 2 ≤ m + 1 then (fieldHom (m + 1 - 2)).map fieldRadiusSq else ⊥) := by
  have hY : ∀ h ∈ harmonicSubmodule ℂ 4 m, dualF h ∈ (⨆ t, fischerBaseVector (m + 1) t) ⊔
      (if 2 ≤ m + 1 then (fieldHom (m + 1 - 2)).map fieldRadiusSq else ⊥) := by
    intro h hh
    have e : dualF h = harmonicDualF (m + 1) h +
        ((1 : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))) • fieldRadiusSq (massG h) := by
      rw [harmonicDualF_apply]
      simp
    rw [e]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (3 : Fin 4) ?_)) ?_
    · rw [fischerBaseVector_three]
      exact ⟨h, hh, rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [massG_eq_zero_of_mem_zero hh.1]
        simp
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
        refine Submodule.mem_sup_right ?_
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show m' + 1 + 1 - 2 = m' by omega]
        exact smul_fieldRadiusSq_mem_map (massG_mem hh.1) _
  rcases Nat.lt_or_ge m 2 with hm | hm
  · exact hY f (by rw [harmonicSubmodule_eq_of_lt_two hm]; exact hf)
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [← harmonicSubmodule_sup_polyRadiusSq_map m'] at hf
    obtain ⟨h, hh, _, ⟨q, hq, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hf
    rw [map_add]
    refine Submodule.add_mem _ (hY h hh) (Submodule.mem_sup_right ?_)
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show m' + 2 + 1 - 2 = m' + 1 by omega]
    refine ⟨dualF q, dualF_mem hq, ?_⟩
    simp [dualF_fieldRadiusSq]

/-- The spanning step of Theorem 6.3. -/
theorem fieldHom_le_fischerBaseVector (n : ℕ) :
    fieldHom n ≤ (⨆ t, fischerBaseVector n t) ⊔
      (if 2 ≤ n then (fieldHom (n - 2)).map fieldRadiusSq else ⊥) := by
  match n with
  | 0 =>
    intro φ hφ
    refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (0 : Fin 4) ?_)
    simpa [fischerBaseVector, kerEEF_zero] using hφ
  | m + 1 =>
    rw [← kerEEF_sup_map_tripleDual m]
    refine sup_le (le_sup_of_le_left (le_iSup_of_le 0 (by simp [fischerBaseVector])))
      ((map_tripleDual_le m).trans (sup_le (sup_le ?_ ?_) ?_))
    · rintro _ ⟨φ, hφ, rfl⟩
      match m, hφ with
      | 0, hφ =>
        refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (1 : Fin 4) ?_)
        rw [fischerBaseVector_one]
        exact ⟨φ, kerDPlus_zero.symm.le hφ, rfl⟩
      | m' + 1, hφ =>
        rw [← kerDPlus_sup_map_dualDPlus m'] at hφ
        obtain ⟨a, ha, b, ⟨ψ, hψ, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hφ
        rw [map_add, dualEPlus_dualDPlus, smul_sub]
        refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (1 : Fin 4) ?_))
          (Submodule.sub_mem _ ?_ ?_)
        · rw [fischerBaseVector_one]
          exact ⟨a, ha, rfl⟩
        · rw [← map_smul]
          exact dualF_mem_fischerBaseVector ((Pk _).smul_mem _ (dualG_mem hψ))
        · refine Submodule.mem_sup_right ?_
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show m' + 1 + 1 - 2 = m' by omega]
          exact smul_fieldRadiusSq_mem_map hψ _
    · rintro _ ⟨φ, hφ, rfl⟩
      match m, hφ with
      | 0, hφ =>
        refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (2 : Fin 4) ?_)
        rw [fischerBaseVector_two]
        exact ⟨φ, kerDMinus_zero.symm.le hφ, rfl⟩
      | m' + 1, hφ =>
        rw [← kerDMinus_sup_map_dualDMinus m'] at hφ
        obtain ⟨a, ha, b, ⟨ψ, hψ, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hφ
        rw [map_add, dualEMinus_dualDMinus, smul_sub]
        refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (2 : Fin 4) ?_))
          (Submodule.sub_mem _ ?_ ?_)
        · rw [fischerBaseVector_two]
          exact ⟨a, ha, rfl⟩
        · rw [← map_smul]
          exact dualF_mem_fischerBaseVector ((Pk _).smul_mem _ (dualG_mem hψ))
        · refine Submodule.mem_sup_right ?_
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show m' + 1 + 1 - 2 = m' by omega]
          exact smul_fieldRadiusSq_mem_map hψ _
    · rintro _ ⟨f, hf, rfl⟩
      exact dualF_mem_fischerBaseVector hf

theorem fischerBaseVector_le_fieldHom (n : ℕ) (t : Fin 4) :
    fischerBaseVector n t ≤ fieldHom n := fun _ h => (fischerBaseVector_le_fieldHarm n t h).1

/-- **Theorem 6.3**, corrected and in orthogonal form: `P_k ⊗ S_{AA'} = ⨁_j |x|^{2j}(Ker E⁺ ∩
Ker E⁻ ∩ Ker F)_{k−2j} ⊕ ⨁_j |x|^{2j}(E⁺)*(Ker D⁺_{k−2j−1}) ⊕ ⨁_j |x|^{2j}(E⁻)*(Ker D⁻_{k−2j−1})
⊕ ⨁_j |x|^{2j}Y(H_{k−2j−1})`, `Y(h)` the harmonic part of `F*h = x_{AA'}h`. -/
theorem fischerVector_decomposition (k : ℕ) :
    iSupIndep (layerPiece fieldRadiusSq fischerBaseVector k) ∧
      ⨆ i, layerPiece fieldRadiusSq fischerBaseVector k i = fieldHom k :=
  ⟨layerPiece_iSupIndep fieldForm (fun _ h => fieldForm_self_eq_zero h) fieldRadiusSq fieldHarm
      fieldForm_horth fieldForm_hself fischerBaseVector fischerBaseVector_le_fieldHarm
      fischerBaseVector_orth k,
    layerPiece_iSup fieldRadiusSq fischerBaseVector fieldHom fieldHom_le_fischerBaseVector
      fischerBaseVector_le_fieldHom map_fieldRadiusSq_fieldHom_le k⟩


/-! ### Dimensions -/

theorem finrank_fieldHom (n : ℕ) : finrank ℂ (fieldHom n) = 4 * finrank ℂ (Pk n) := by
  let f : fieldHom n →ₗ[ℂ] (Fin 2 → Fin 2 → Pk n) :=
    { toFun := fun φ A B => ⟨φ.1 A B, (mem_homogeneousSubmodule _ _).mpr (mem_fieldHom.mp φ.2 A B)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro φ ψ h
      refine Subtype.ext (funext fun A => funext fun B => ?_)
      exact congrArg Subtype.val (congrFun (congrFun h A) B)
    · intro v
      refine ⟨⟨fun A B => (v A B).1, mem_fieldHom.mpr fun A B =>
        (mem_homogeneousSubmodule _ _).mp (v A B).2⟩, rfl⟩
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_pi_fintype]
  simp [Module.finrank_pi_fintype]
  ring

theorem finrank_symHom (n : ℕ) : finrank ℂ (symHom n) = 3 * finrank ℂ (Pk n) := by
  have hc : ∀ φ : symHom n, ∀ A B, φ.1 A B ∈ Pk n := fun φ A B =>
    (mem_homogeneousSubmodule _ _).mpr (mem_fieldHom.mp φ.2.2 A B)
  let f : symHom n →ₗ[ℂ] (Fin 3 → Pk n) :=
    { toFun := fun φ => ![⟨φ.1 0 0, hc φ 0 0⟩, ⟨φ.1 0 1, hc φ 0 1⟩, ⟨φ.1 1 1, hc φ 1 1⟩]
      map_add' := fun φ ψ => by funext i; fin_cases i <;> rfl
      map_smul' := fun c φ => by funext i; fin_cases i <;> rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro φ ψ h
      have h0 := congrArg Subtype.val (congrFun h 0)
      have h1 := congrArg Subtype.val (congrFun h 1)
      have h2 := congrArg Subtype.val (congrFun h 2)
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
      refine Subtype.ext (funext fun A => funext fun B => ?_)
      fin_cases A <;> fin_cases B
      · exact h0
      · exact h1
      · simp only [Fin.mk_one, Fin.zero_eta]
        rw [φ.2.1 1 0, ψ.2.1 1 0]
        exact h1
      · exact h2
    · intro v
      refine ⟨⟨![![(v 0).1, (v 1).1], ![(v 1).1, (v 2).1]], ?_, ?_⟩, ?_⟩
      · intro A B
        fin_cases A <;> fin_cases B <;> rfl
      · refine mem_fieldHom.mpr fun A B => ?_
        fin_cases A <;> fin_cases B <;>
          exact (mem_homogeneousSubmodule _ _).mp (v _).2
      · funext i
        fin_cases i <;> rfl
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_pi_fintype]
  simp

/-- `P_k ⊗ S_{(AB)}` harmonic: `H_k ⊗ S_{(AB)}`. -/
def symHarm (n : ℕ) : Submodule ℂ SpinField := symHom n ⊓ LinearMap.ker fieldLap

instance finiteDimensional_fieldHarm (n : ℕ) : FiniteDimensional ℂ (fieldHarm n) :=
  Submodule.finiteDimensional_of_le inf_le_left

instance finiteDimensional_symHarm (n : ℕ) : FiniteDimensional ℂ (symHarm n) :=
  Submodule.finiteDimensional_of_le inf_le_left

theorem fieldLap_eq_zero_of_lt_two {n : ℕ} (hn : n < 2) {φ : SpinField} (hφ : φ ∈ fieldHom n) :
    fieldLap φ = 0 := by
  rw [mem_fieldHom] at hφ
  funext A B
  simpa using polyLaplacian_eq_zero_of_lt_two hn (hφ A B)

/-- `P_{k+2} ⊗ S_{(AB)} = H_{k+2} ⊗ S_{(AB)} ⊕ |x|²(P_k ⊗ S_{(AB)})`. -/
theorem symHarm_sup_map (k : ℕ) :
    symHarm (k + 2) ⊔ (symHom k).map fieldRadiusSq = symHom (k + 2) :=
  sup_ker_map_adjoint_eq fieldForm fieldForm fieldLap fieldRadiusSq _ _
    (fun _ _ h => fieldForm_self_eq_zero h) (fun _ _ h => fieldForm_self_eq_zero h)
    (fun v _ w _ => fieldForm_fieldLap v w) (fun v _ w _ => fieldForm_fieldRadiusSq w v)
    (fun _ hv => ⟨fieldLap_mem_symField hv.1, fieldLap_mem hv.2⟩)
    (fun _ hw => ⟨fieldRadiusSq_mem_symField hw.1, fieldRadiusSq_mem hw.2⟩)

/-- `P_{k+2} ⊗ S_{AA'} = H_{k+2} ⊗ S_{AA'} ⊕ |x|²(P_k ⊗ S_{AA'})`. -/
theorem fieldHarm_sup_map (k : ℕ) :
    fieldHarm (k + 2) ⊔ (fieldHom k).map fieldRadiusSq = fieldHom (k + 2) :=
  sup_ker_map_adjoint_eq fieldForm fieldForm fieldLap fieldRadiusSq _ _
    (fun _ _ h => fieldForm_self_eq_zero h) (fun _ _ h => fieldForm_self_eq_zero h)
    (fun v _ w _ => fieldForm_fieldLap v w) (fun v _ w _ => fieldForm_fieldRadiusSq w v)
    (fun _ hv => fieldLap_mem hv) (fun _ hw => fieldRadiusSq_mem hw)

theorem finrank_symHarm (n : ℕ) : finrank ℂ (symHarm n) = 3 * (n + 1) ^ 2 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : symHarm n = symHom n :=
      le_antisymm inf_le_left fun φ hφ => ⟨hφ, fieldLap_eq_zero_of_lt_two hn hφ.2⟩
    rw [this, finrank_symHom, finrank_homogeneousSubmodule]
    interval_cases n <;> rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hd := disjoint_ker_map_adjoint fieldForm fieldForm fieldLap fieldRadiusSq
      (symHom (k + 2)) (symHom k) (fun _ _ h => fieldForm_self_eq_zero h)
      (fun v _ w _ => fieldForm_fieldRadiusSq w v)
    rw [show symHom (k + 2) ⊓ LinearMap.ker fieldLap = symHarm (k + 2) from rfl] at hd
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (symHarm (k + 2))
      ((symHom k).map fieldRadiusSq)
    rw [disjoint_iff.mp hd, finrank_bot, add_zero, symHarm_sup_map,
      finrank_map_of_injOn _ _ fun x _ hx => fieldRadiusSq_injective (hx.trans (map_zero _).symm),
      finrank_symHom, finrank_symHom] at h1
    have e1 := finrank_homogeneousSubmodule_four (𝕜 := ℂ) k
    have e2 := finrank_homogeneousSubmodule_four (𝕜 := ℂ) (k + 2)
    nlinarith

theorem finrank_fieldHarm (n : ℕ) : finrank ℂ (fieldHarm n) = 4 * (n + 1) ^ 2 := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : fieldHarm n = fieldHom n :=
      le_antisymm inf_le_left fun φ hφ => ⟨hφ, fieldLap_eq_zero_of_lt_two hn hφ⟩
    rw [this, finrank_fieldHom, finrank_homogeneousSubmodule]
    interval_cases n <;> rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hd := disjoint_ker_map_adjoint fieldForm fieldForm fieldLap fieldRadiusSq
      (fieldHom (k + 2)) (fieldHom k) (fun _ _ h => fieldForm_self_eq_zero h)
      (fun v _ w _ => fieldForm_fieldRadiusSq w v)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (fieldHarm (k + 2))
      ((fieldHom k).map fieldRadiusSq)
    rw [show fieldHom (k + 2) ⊓ LinearMap.ker fieldLap = fieldHarm (k + 2) from rfl] at hd
    rw [disjoint_iff.mp hd, finrank_bot, add_zero, fieldHarm_sup_map,
      finrank_map_of_injOn _ _ fun x _ hx => fieldRadiusSq_injective (hx.trans (map_zero _).symm),
      finrank_fieldHom, finrank_fieldHom] at h1
    have e1 := finrank_homogeneousSubmodule_four (𝕜 := ℂ) k
    have e2 := finrank_homogeneousSubmodule_four (𝕜 := ℂ) (k + 2)
    nlinarith

/-- The harmonic part of the target is the sum of the base pieces. -/
theorem harmonic_eq_iSup_base {ι : Type*} (base : ι → Submodule ℂ SpinField)
    (X Y : Submodule ℂ SpinField) (hX : X ≤ (⨆ t, base t) ⊔ Y.map fieldRadiusSq)
    (hbase : ∀ t, base t ≤ X ⊓ LinearMap.ker fieldLap) :
    X ⊓ LinearMap.ker fieldLap = ⨆ t, base t := by
  apply le_antisymm
  · rintro h ⟨hX', hΔ⟩
    obtain ⟨b, hb, w, ⟨u, -, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (hX hX')
    have hbΔ : fieldLap b = 0 := (iSup_le fun t => (hbase t).trans inf_le_right) hb
    have hwΔ : fieldLap (fieldRadiusSq u) = 0 := by
      have : fieldLap (b + fieldRadiusSq u) = 0 := hΔ
      rwa [map_add, hbΔ, zero_add] at this
    have : fieldForm (fieldRadiusSq u) (fieldRadiusSq u) = 0 := by
      rw [fieldForm_fieldRadiusSq, hwΔ, map_zero]
    rw [fieldForm_self_eq_zero this, add_zero]
    exact hb
  · exact iSup_le hbase

theorem symHarm_eq_iSup_fischerBasePlus (n : ℕ) :
    symHarm n = ⨆ t, fischerBasePlus n t := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · refine harmonic_eq_iSup_base _ _ ⊥ ?_ fun t φ hφ =>
      ⟨fischerBasePlus_le_symHom n t hφ, (fischerBasePlus_le_fieldHarm n t hφ).2⟩
    have := symHom_le_fischerBasePlus n
    rw [Submodule.map_bot]
    split_ifs at this
    all_goals first | exact this | omega
  · refine harmonic_eq_iSup_base _ _ (symHom (n - 2)) ?_ fun t φ hφ =>
      ⟨fischerBasePlus_le_symHom n t hφ, (fischerBasePlus_le_fieldHarm n t hφ).2⟩
    have := symHom_le_fischerBasePlus n
    split_ifs at this
    all_goals exact this


theorem symHarm_eq_iSup_fischerBaseMinus (n : ℕ) :
    symHarm n = ⨆ t, fischerBaseMinus n t := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · refine harmonic_eq_iSup_base _ _ ⊥ ?_ fun t φ hφ =>
      ⟨fischerBaseMinus_le_symHom n t hφ, (fischerBaseMinus_le_fieldHarm n t hφ).2⟩
    have := symHom_le_fischerBaseMinus n
    rw [Submodule.map_bot]
    split_ifs at this
    all_goals first | exact this | omega
  · refine harmonic_eq_iSup_base _ _ (symHom (n - 2)) ?_ fun t φ hφ =>
      ⟨fischerBaseMinus_le_symHom n t hφ, (fischerBaseMinus_le_fieldHarm n t hφ).2⟩
    have := symHom_le_fischerBaseMinus n
    split_ifs at this
    all_goals exact this

theorem fieldHarm_eq_iSup_fischerBaseVector (n : ℕ) :
    fieldHarm n = ⨆ t, fischerBaseVector n t := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · refine harmonic_eq_iSup_base _ _ ⊥ ?_ fun t φ hφ =>
      ⟨(fischerBaseVector_le_fieldHarm n t hφ).1, (fischerBaseVector_le_fieldHarm n t hφ).2⟩
    have := fieldHom_le_fischerBaseVector n
    rw [Submodule.map_bot]
    split_ifs at this
    all_goals first | exact this | omega
  · refine harmonic_eq_iSup_base _ _ (fieldHom (n - 2)) ?_ fun t φ hφ =>
      ⟨(fischerBaseVector_le_fieldHarm n t hφ).1, (fischerBaseVector_le_fieldHarm n t hφ).2⟩
    have := fieldHom_le_fischerBaseVector n
    split_ifs at this
    all_goals exact this

theorem fischerBasePlus_iSupIndep (n : ℕ) : iSupIndep (fischerBasePlus n) :=
  iSupIndep_of_orthogonal fieldForm (fun _ h => fieldForm_self_eq_zero h) _
    fun t t' htt a ha b hb => fischerBasePlus_orth n t t' htt a ha b hb

theorem fischerBaseMinus_iSupIndep (n : ℕ) : iSupIndep (fischerBaseMinus n) :=
  iSupIndep_of_orthogonal fieldForm (fun _ h => fieldForm_self_eq_zero h) _
    fun t t' htt a ha b hb => fischerBaseMinus_orth n t t' htt a ha b hb

theorem fischerBaseVector_iSupIndep (n : ℕ) : iSupIndep (fischerBaseVector n) :=
  iSupIndep_of_orthogonal fieldForm (fun _ h => fieldForm_self_eq_zero h) _
    fun t t' htt a ha b hb => fischerBaseVector_orth n t t' htt a ha b hb

/-! ### Injectivity of the duals on the kernels -/

theorem massEPlus_dualEPlus_of_kerDPlus {m : ℕ} {φ : SpinField} (hφ : φ ∈ kerDPlus m) :
    massEPlus (dualEPlus φ) = ((m + 2 : ℂ)) • φ := by
  obtain ⟨⟨hs, hh⟩, hD⟩ := hφ
  have hD : massDPlus φ = 0 := hD
  simp only [massEPlus, dualEPlus, LinearMap.smul_apply, LinearMap.neg_apply, map_neg,
    massEPlusRaw_massEPlusMul hs, hD, fieldEuler_of_mem hh, map_zero]
  module

theorem massEMinus_dualEMinus_of_kerDMinus {m : ℕ} {φ : SpinField} (hφ : φ ∈ kerDMinus m) :
    massEMinus (dualEMinus φ) = ((m + 2 : ℂ)) • φ := by
  obtain ⟨⟨hs, hh⟩, hD⟩ := hφ
  have hD : massDMinus φ = 0 := hD
  simp only [massEMinus, dualEMinus, LinearMap.smul_apply, LinearMap.neg_apply, map_neg,
    massEMinusRaw_massEMinusMul hs, hD, fieldEuler_of_mem hh, map_zero]
  module

theorem massDPlus_dualDPlus_dualEMinus {m : ℕ} {φ : SpinField} (hφ : φ ∈ kerDMinus m) :
    massDPlus (dualDPlus (dualEMinus φ)) = ((m + 3 : ℂ)) • dualEMinus φ := by
  obtain ⟨⟨hs, hh⟩, hD⟩ := hφ
  have hD : massDMinus φ = 0 := hD
  have h := massDPlus_massDPlusMulRaw (dualEMinus φ)
  have e1 : massEPlusRaw (dualEMinus φ) = 0 := by
    rw [dualEMinus, LinearMap.neg_apply, map_neg, massEPlusRaw_massEMinusMul hs, hD]; simp
  have e2 : massEMinusRaw (dualEMinus φ) = ((2 * m + 4 : ℂ)) • φ := by
    rw [dualEMinus, LinearMap.neg_apply, map_neg, massEMinusRaw_massEMinusMul hs, hD,
      fieldEuler_of_mem hh]
    simp only [map_zero]
    module
  have e3 : massF (dualEMinus φ) = 0 := by
    rw [dualEMinus, LinearMap.neg_apply, map_neg, massF_massEMinusMul hs, hD]; simp
  have e4 : fieldEuler (dualEMinus φ) = ((m + 1 : ℕ) : ℂ) • dualEMinus φ :=
    fieldEuler_of_mem (dualEMinus_mem hh)
  rw [e1, e2, e3, e4] at h
  simp only [map_zero, smul_zero, map_smul] at h
  simp only [dualDPlus, LinearMap.smul_apply, map_smul]
  have e5 : massEMinusMul φ = -dualEMinus φ := by simp [dualEMinus]
  rw [e5] at h
  push_cast at h
  linear_combination (norm := module) (-(1 / 4) : ℂ) • h

theorem massDMinus_dualDMinus_dualEPlus {m : ℕ} {φ : SpinField} (hφ : φ ∈ kerDPlus m) :
    massDMinus (dualDMinus (dualEPlus φ)) = ((m + 3 : ℂ)) • dualEPlus φ := by
  obtain ⟨⟨hs, hh⟩, hD⟩ := hφ
  have hD : massDPlus φ = 0 := hD
  have h := massDMinus_massDMinusMulRaw (dualEPlus φ)
  have e1 : massEMinusRaw (dualEPlus φ) = 0 := by
    rw [dualEPlus, LinearMap.neg_apply, map_neg, massEMinusRaw_massEPlusMul hs, hD]; simp
  have e2 : massEPlusRaw (dualEPlus φ) = ((2 * m + 4 : ℂ)) • φ := by
    rw [dualEPlus, LinearMap.neg_apply, map_neg, massEPlusRaw_massEPlusMul hs, hD,
      fieldEuler_of_mem hh]
    simp only [map_zero]
    module
  have e3 : massF (dualEPlus φ) = 0 := by
    rw [dualEPlus, LinearMap.neg_apply, map_neg, massF_massEPlusMul hs, hD]; simp
  have e4 : fieldEuler (dualEPlus φ) = ((m + 1 : ℕ) : ℂ) • dualEPlus φ :=
    fieldEuler_of_mem (dualEPlus_mem hh)
  rw [e1, e2, e3, e4] at h
  simp only [map_zero, smul_zero, map_smul] at h
  simp only [dualDMinus, LinearMap.smul_apply, map_smul]
  have e5 : massEPlusMul φ = -dualEPlus φ := by simp [dualEPlus]
  rw [e5] at h
  push_cast at h
  linear_combination (norm := module) (-(1 / 4) : ℂ) • h

private theorem natCast_add_ne_zero (m k : ℕ) (hk : 0 < k) : ((m : ℂ) + k) ≠ 0 := by
  exact_mod_cast (show m + k ≠ 0 by omega)

/-! ### `Ker E⁺ ∩ Ker E⁻ ∩ Ker F = G(H_{k+1})` -/

theorem massG_mem_kerEEF {n : ℕ} {f : MvPolynomial (Fin 4) ℂ}
    (hf : f ∈ harmonicSubmodule ℂ 4 (n + 1)) :
    massG f ∈ kerEEF n := by
  refine mem_kerEEF.mpr ⟨massG_mem hf.1, ?_, ?_, ?_⟩
  · simp [massEPlus, massEPlusRaw_massG]
  · simp [massEMinus, massEMinusRaw_massG]
  · rw [massF_massG]; exact hf.2

theorem kerEEF_eq_map_massG (n : ℕ) : kerEEF n = (harmonicSubmodule ℂ 4 (n + 1)).map massG := by
  apply le_antisymm
  · intro ψ hψ
    obtain ⟨hh, hE, hE', hF⟩ := mem_kerEEF.mp hψ
    have h := massG_massGMul ψ
    rw [massEPlusRaw_eq_zero hE, massEMinusRaw_eq_zero hE', fieldEuler_of_mem hh] at h
    simp only [map_zero, zero_add] at h
    refine ⟨((1 : ℂ) / (n + 1)) • dualG ψ, ⟨(Pk _).smul_mem _ (dualG_mem hh), ?_⟩, ?_⟩
    · show polyLaplacian ℂ 4 _ = 0
      rw [map_smul, dualG, polyLaplacian_massGMul, fieldLap_eq_zero_of_kerEEF hψ, hF]
      simp
    · have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [map_smul]
      have h2 : (2 : ℂ) • massG (dualG ψ) = (2 * ((n : ℂ) + 1)) • ψ := by
        rw [dualG, h]; module
      calc ((1 : ℂ) / (n + 1)) • massG (dualG ψ)
          = ((1 : ℂ) / (2 * (n + 1))) • ((2 : ℂ) • massG (dualG ψ)) := by
            rw [smul_smul]; congr 1; field_simp
        _ = ψ := by rw [h2, smul_smul, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hne), one_smul]
  · rintro _ ⟨f, hf, rfl⟩
    exact massG_mem_kerEEF hf

/-! ### Dimensions of the kernels -/

/-- **`dim(Ker E⁺ ∩ Ker E⁻ ∩ Ker F)_k = (k + 2)²`**, the dimension of `(k + 1, k + 1)`. -/
theorem finrank_kerEEF (n : ℕ) : finrank ℂ (kerEEF n) = (n + 2) ^ 2 := by
  rw [kerEEF_eq_map_massG, finrank_map_of_injOn, finrank_harmonicSubmodule_four]
  intro f hf hG
  have := massGMul_massG f
  rw [hG, map_zero, (hf.1 : f.IsHomogeneous (n + 1)).sum_X_mul_pderiv] at this
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h' : ((n + 1 : ℕ) : ℂ) • f = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact this.symm
  exact (smul_eq_zero.mp h').resolve_left hne


theorem finrank_symHarm_eq_sum_plus (n : ℕ) :
    finrank ℂ (symHarm n) = ∑ t, finrank ℂ (fischerBasePlus n t) := by
  have : ∀ t, FiniteDimensional ℂ (fischerBasePlus n t) := fun t =>
    Submodule.finiteDimensional_of_le (fischerBasePlus_le_symHom n t)
  rw [symHarm_eq_iSup_fischerBasePlus, finrank_iSup_of_iSupIndep _ (fischerBasePlus_iSupIndep n)]

theorem finrank_symHarm_eq_sum_minus (n : ℕ) :
    finrank ℂ (symHarm n) = ∑ t, finrank ℂ (fischerBaseMinus n t) := by
  have : ∀ t, FiniteDimensional ℂ (fischerBaseMinus n t) := fun t =>
    Submodule.finiteDimensional_of_le (fischerBaseMinus_le_symHom n t)
  rw [symHarm_eq_iSup_fischerBaseMinus, finrank_iSup_of_iSupIndep _ (fischerBaseMinus_iSupIndep n)]

theorem finrank_fieldHarm_eq_sum_vector (n : ℕ) :
    finrank ℂ (fieldHarm n) = ∑ t, finrank ℂ (fischerBaseVector n t) := by
  have : ∀ t, FiniteDimensional ℂ (fischerBaseVector n t) := fun t =>
    Submodule.finiteDimensional_of_le (fischerBaseVector_le_fieldHom n t)
  rw [fieldHarm_eq_iSup_fischerBaseVector,
    finrank_iSup_of_iSupIndep _ (fischerBaseVector_iSupIndep n)]

instance finiteDimensional_kerDPlus (n : ℕ) : FiniteDimensional ℂ (kerDPlus n) :=
  Submodule.finiteDimensional_of_le inf_le_left

instance finiteDimensional_kerDMinus (n : ℕ) : FiniteDimensional ℂ (kerDMinus n) :=
  Submodule.finiteDimensional_of_le inf_le_left

instance finiteDimensional_kerEEF (n : ℕ) : FiniteDimensional ℂ (kerEEF n) :=
  Submodule.finiteDimensional_of_le fun _ h => (mem_kerEEF.mp h).1

theorem finrank_map_dualDPlus_kerEEF (m : ℕ) :
    finrank ℂ ((kerEEF m).map dualDPlus) = (m + 2) ^ 2 := by
  rw [finrank_map_of_injOn, finrank_kerEEF]
  intro ψ hψ h0
  have := massDPlus_dualDPlus_of_kerEEF hψ
  rw [h0, map_zero] at this
  exact (smul_eq_zero_iff_right (div_ne_zero (natCast_add_ne_zero m 3 (by norm_num))
    two_ne_zero)).mp this.symm

theorem finrank_map_dualDMinus_kerEEF (m : ℕ) :
    finrank ℂ ((kerEEF m).map dualDMinus) = (m + 2) ^ 2 := by
  rw [finrank_map_of_injOn, finrank_kerEEF]
  intro ψ hψ h0
  have := massDMinus_dualDMinus_of_kerEEF hψ
  rw [h0, map_zero] at this
  exact (smul_eq_zero_iff_right (div_ne_zero (natCast_add_ne_zero m 3 (by norm_num))
    two_ne_zero)).mp this.symm

theorem dualEPlus_injOn {m : ℕ} {φ : SpinField} (hφ : φ ∈ kerDPlus m) (h0 : dualEPlus φ = 0) :
    φ = 0 := by
  have := massEPlus_dualEPlus_of_kerDPlus hφ
  rw [h0, map_zero] at this
  exact (smul_eq_zero_iff_right (natCast_add_ne_zero m 2 (by norm_num))).mp this.symm

theorem dualEMinus_injOn {m : ℕ} {φ : SpinField} (hφ : φ ∈ kerDMinus m)
    (h0 : dualEMinus φ = 0) : φ = 0 := by
  have := massEMinus_dualEMinus_of_kerDMinus hφ
  rw [h0, map_zero] at this
  exact (smul_eq_zero_iff_right (natCast_add_ne_zero m 2 (by norm_num))).mp this.symm

theorem finrank_map_dualDPlus_dualEMinus (m : ℕ) :
    finrank ℂ ((kerDMinus m).map (dualDPlus ∘ₗ dualEMinus)) = finrank ℂ (kerDMinus m) := by
  refine finrank_map_of_injOn _ _ fun φ hφ h0 => dualEMinus_injOn hφ ?_
  have := massDPlus_dualDPlus_dualEMinus hφ
  rw [show dualDPlus (dualEMinus φ) = 0 from h0, map_zero] at this
  exact (smul_eq_zero_iff_right (natCast_add_ne_zero m 3 (by norm_num))).mp this.symm

theorem finrank_map_dualDMinus_dualEPlus (m : ℕ) :
    finrank ℂ ((kerDPlus m).map (dualDMinus ∘ₗ dualEPlus)) = finrank ℂ (kerDPlus m) := by
  refine finrank_map_of_injOn _ _ fun φ hφ h0 => dualEPlus_injOn hφ ?_
  have := massDMinus_dualDMinus_dualEPlus hφ
  rw [show dualDMinus (dualEPlus φ) = 0 from h0, map_zero] at this
  exact (smul_eq_zero_iff_right (natCast_add_ne_zero m 3 (by norm_num))).mp this.symm

theorem fischerBasePlus_zero' (n : ℕ) : fischerBasePlus n 0 = kerDPlus n := rfl
theorem fischerBaseMinus_zero' (n : ℕ) : fischerBaseMinus n 0 = kerDMinus n := rfl
theorem fischerBasePlus_zero_one : fischerBasePlus 0 1 = ⊥ := by simp [fischerBasePlus]
theorem fischerBaseMinus_zero_one : fischerBaseMinus 0 1 = ⊥ := by simp [fischerBaseMinus]
theorem fischerBasePlus_two_of_lt {n : ℕ} (hn : n < 2) : fischerBasePlus n 2 = ⊥ := by
  simp [fischerBasePlus]; omega
theorem fischerBaseMinus_two_of_lt {n : ℕ} (hn : n < 2) : fischerBaseMinus n 2 = ⊥ := by
  simp [fischerBaseMinus]; omega

/-- **`dim Ker D⁺_k = dim Ker D⁻_k = (k + 3)(k + 1)`**, the dimension of `(k + 2, k)` and of
`(k, k + 2)`. -/
theorem finrank_kerDPlus_and_kerDMinus (n : ℕ) :
    finrank ℂ (kerDPlus n) = (n + 3) * (n + 1) ∧ finrank ℂ (kerDMinus n) = (n + 3) * (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hp := finrank_symHarm_eq_sum_plus n
    have hm := finrank_symHarm_eq_sum_minus n
    rw [finrank_symHarm, Fin.sum_univ_three, fischerBasePlus_zero'] at hp
    rw [finrank_symHarm, Fin.sum_univ_three, fischerBaseMinus_zero'] at hm
    match n, ih with
    | 0, _ =>
      rw [fischerBasePlus_zero_one, fischerBasePlus_two_of_lt (by norm_num), finrank_bot] at hp
      rw [fischerBaseMinus_zero_one, fischerBaseMinus_two_of_lt (by norm_num), finrank_bot] at hm
      omega
    | 1, _ =>
      rw [fischerBasePlus_one, fischerBasePlus_two_of_lt (by norm_num), finrank_bot,
        finrank_map_dualDPlus_kerEEF] at hp
      rw [fischerBaseMinus_one, fischerBaseMinus_two_of_lt (by norm_num), finrank_bot,
        finrank_map_dualDMinus_kerEEF] at hm
      omega
    | m + 2, ih =>
      rw [fischerBasePlus_one, fischerBasePlus_two, finrank_map_dualDPlus_kerEEF,
        finrank_map_dualDPlus_dualEMinus, (ih m (by omega)).2] at hp
      rw [fischerBaseMinus_one, fischerBaseMinus_two, finrank_map_dualDMinus_kerEEF,
        finrank_map_dualDMinus_dualEPlus, (ih m (by omega)).1] at hm
      constructor <;> nlinarith


/-! ### The pieces of `H_n ⊗ S_{AA'}` -/

theorem dualG_fieldRadiusSq (ψ : SpinField) :
    dualG (fieldRadiusSq ψ) = polyRadiusSq ℂ 4 * dualG ψ := by
  simp only [dualG, massGMul_apply, fieldRadiusSq_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem harmonicDualF_injOn {m : ℕ} {h : MvPolynomial (Fin 4) ℂ} (hh : h ∈ harmonicSubmodule ℂ 4 m)
    (h0 : harmonicDualF (m + 1) h = 0) : h = 0 := by
  have e := congrArg dualG h0
  rw [harmonicDualF_apply, map_sub, map_smul, dualG_fieldRadiusSq, dualG, massGMul_massG,
    (hh.1 : h.IsHomogeneous m).sum_X_mul_pderiv, dualF, massGMul_massFMul, map_zero] at e
  have hmh : polyRadiusSq ℂ 4 * (m • h) = (m : ℂ) • (polyRadiusSq ℂ 4 * h) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, mul_smul_comm]
  rw [hmh, smul_smul] at e
  have hne : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  have hc : (1 : ℂ) - 1 / (2 * ((m + 1 : ℕ) : ℂ)) * m ≠ 0 := by
    rw [show (1 : ℂ) - 1 / (2 * ((m + 1 : ℕ) : ℂ)) * m = (m + 2) / (2 * (m + 1)) by
      push_cast; field_simp; ring]
    exact div_ne_zero (natCast_add_ne_zero m 2 two_pos) (mul_ne_zero two_ne_zero hne)
  have e2 : ((1 : ℂ) - 1 / (2 * ((m + 1 : ℕ) : ℂ)) * m) • (polyRadiusSq ℂ 4 * h) = 0 := by
    rw [sub_smul, one_smul]; exact e
  have hX := (smul_eq_zero.mp e2).resolve_left hc
  exact (mul_eq_zero.mp hX).resolve_left (polyRadiusSq_ne_zero (by norm_num))

theorem finrank_fischerBaseVector_three (m : ℕ) :
    finrank ℂ (fischerBaseVector (m + 1) 3) = (m + 1) ^ 2 := by
  rw [fischerBaseVector_three, finrank_map_of_injOn _ _ fun h hh h0 => harmonicDualF_injOn hh h0,
    finrank_harmonicSubmodule_four]

theorem finrank_fischerBaseVector_one (m : ℕ) :
    finrank ℂ (fischerBaseVector (m + 1) 1) = (m + 3) * (m + 1) := by
  rw [fischerBaseVector_one, finrank_map_of_injOn _ _ fun φ hφ h0 => dualEPlus_injOn hφ h0,
    (finrank_kerDPlus_and_kerDMinus m).1]

theorem finrank_fischerBaseVector_two (m : ℕ) :
    finrank ℂ (fischerBaseVector (m + 1) 2) = (m + 3) * (m + 1) := by
  rw [fischerBaseVector_two, finrank_map_of_injOn _ _ fun φ hφ h0 => dualEMinus_injOn hφ h0,
    (finrank_kerDPlus_and_kerDMinus m).2]

theorem finrank_fischerBaseVector_zero (n : ℕ) :
    finrank ℂ (fischerBaseVector n 0) = (n + 2) ^ 2 := finrank_kerEEF n

/-! ### Theorem 6.3 with `F*(H_{k−2j−1})` -/

/-- The four pieces of degree `n` of the corrected Theorem 6.3 with the paper's operators:
`(Ker E⁺ ∩ Ker E⁻ ∩ Ker F)_n`, `(E⁺)*(Ker D⁺_{n−1})`, `(E⁻)*(Ker D⁻_{n−1})`, `F*(H_{n−1})`. -/
def fischerBaseVectorF (n : ℕ) : Fin 4 → Submodule ℂ SpinField :=
  ![kerEEF n, if 1 ≤ n then (kerDPlus (n - 1)).map dualEPlus else ⊥,
    if 1 ≤ n then (kerDMinus (n - 1)).map dualEMinus else ⊥,
    if 1 ≤ n then (harmonicSubmodule ℂ 4 (n - 1)).map dualF else ⊥]

theorem fischerBaseVectorF_of_ne (n : ℕ) (t : Fin 4) (ht : t ≠ 3) :
    fischerBaseVectorF n t = fischerBaseVector n t := by
  fin_cases t <;> first | rfl | exact absurd rfl ht

theorem fischerBaseVectorF_three (m : ℕ) :
    fischerBaseVectorF (m + 1) 3 = (harmonicSubmodule ℂ 4 m).map dualF := by
  simp [fischerBaseVectorF]

theorem fischerBaseVectorF_zero_three : fischerBaseVectorF 0 3 = ⊥ := by
  simp [fischerBaseVectorF]

theorem fischerBaseVector_zero_three : fischerBaseVector 0 3 = ⊥ := by
  simp [fischerBaseVector]

theorem fischerBaseVectorF_le_fieldHom (n : ℕ) (t : Fin 4) :
    fischerBaseVectorF n t ≤ fieldHom n := by
  by_cases ht : t = 3
  · subst ht
    rcases n with _ | m
    · rw [fischerBaseVectorF_zero_three]; exact bot_le
    · rw [fischerBaseVectorF_three]
      rintro _ ⟨f, hf, rfl⟩
      exact dualF_mem hf.1
  · rw [fischerBaseVectorF_of_ne n t ht]; exact fischerBaseVector_le_fieldHom n t

theorem layerPiece_le_fieldHom {ι : Type*} {base : ℕ → ι → Submodule ℂ SpinField}
    (hb : ∀ n t, base n t ≤ fieldHom n) (k : ℕ) (i : ι × ℕ) :
    layerPiece fieldRadiusSq base k i ≤ fieldHom k := by
  unfold layerPiece
  split_ifs with h
  · refine (Submodule.map_mono (hb _ _)).trans ((map_pow_le fieldRadiusSq
      map_fieldRadiusSq_fieldHom_le _ _).trans (le_of_eq ?_))
    rw [show k - 2 * i.2 + 2 * i.2 = k by omega]
  · exact bot_le

theorem fieldRadiusSq_pow_injective (j : ℕ) : Function.Injective (fieldRadiusSq ^ j) := by
  rw [fieldRadiusSq_pow_eq]; exact fieldRadiusPow_injective j

/-- The spanning of Theorem 6.3 with `F*(H)`. -/
theorem iSup_layerPieceFin_vectorF (k : ℕ) :
    ⨆ i, layerPieceFin fieldRadiusSq fischerBaseVectorF k i = fieldHom k := by
  apply le_antisymm
  · exact iSup_le fun i => layerPiece_le_fieldHom fischerBaseVectorF_le_fieldHom k _
  · rw [← (fischerVector_decomposition k).2, ← layerPieceFin_iSup]
    refine iSup_le fun ⟨t, j⟩ => ?_
    by_cases ht : t = 3
    · subst ht
      simp only [layerPieceFin, layerPiece]
      split_ifs with hj
      · obtain ⟨n, hn⟩ : ∃ n, k - 2 * (j : ℕ) = n := ⟨_, rfl⟩
        rw [hn]
        rcases n with _ | m
        · rw [fischerBaseVector_zero_three, Submodule.map_bot]; exact bot_le
        · rw [fischerBaseVector_three]
          rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
          have e : harmonicDualF (m + 1) h = dualF h -
              ((1 : ℂ) / (2 * ((m + 1 : ℕ) : ℂ))) • fieldRadiusSq (massG h) := rfl
          rw [e, map_sub, map_smul]
          refine Submodule.sub_mem _ (Submodule.mem_iSup_of_mem (3, j) ?_)
            (Submodule.smul_mem _ _ ?_)
          · simp only [hj, ite_true, hn, fischerBaseVectorF_three]
            exact ⟨dualF h, ⟨h, hh, rfl⟩, rfl⟩
          · rcases m with _ | m'
            · rw [massG_eq_zero_of_mem_zero hh.1, map_zero, map_zero]
              exact Submodule.zero_mem _
            · have hj' : (j : ℕ) + 1 < k / 2 + 1 := by omega
              refine Submodule.mem_iSup_of_mem ((0 : Fin 4), ⟨(j : ℕ) + 1, hj'⟩) ?_
              simp only [show 2 * ((j : ℕ) + 1) ≤ k by omega,
                ite_true, show k - 2 * ((j : ℕ) + 1) = m' by omega]
              refine ⟨massG h, ?_, ?_⟩
              · rw [fischerBaseVectorF_of_ne _ _ (by decide)]
                exact massG_mem_kerEEF hh
              · rw [pow_succ, Module.End.mul_apply]
      · exact bot_le
    · refine le_iSup_of_le (t, j) (le_of_eq ?_)
      simp only [layerPieceFin, layerPiece]
      split_ifs
      · rw [fischerBaseVectorF_of_ne _ _ ht]
      · rfl


theorem finrank_map_fieldRadiusSq_pow (j : ℕ) (S : Submodule ℂ SpinField) :
    finrank ℂ (S.map (fieldRadiusSq ^ j)) = finrank ℂ S :=
  finrank_map_of_injOn _ _ fun _ _ hx =>
    fieldRadiusSq_pow_injective j (hx.trans (map_zero _).symm)

instance finiteDimensional_fischerBaseVectorF (n : ℕ) (t : Fin 4) :
    FiniteDimensional ℂ (fischerBaseVectorF n t) :=
  Submodule.finiteDimensional_of_le (fischerBaseVectorF_le_fieldHom n t)

instance finiteDimensional_fischerBaseVector (n : ℕ) (t : Fin 4) :
    FiniteDimensional ℂ (fischerBaseVector n t) :=
  Submodule.finiteDimensional_of_le (fischerBaseVector_le_fieldHom n t)

theorem finrank_fischerBaseVectorF_le (n : ℕ) (t : Fin 4) :
    finrank ℂ (fischerBaseVectorF n t) ≤ finrank ℂ (fischerBaseVector n t) := by
  by_cases ht : t = 3
  · subst ht
    rcases n with _ | m
    · rw [fischerBaseVectorF_zero_three, fischerBaseVector_zero_three]
    · rw [fischerBaseVectorF_three, fischerBaseVector_three,
        finrank_map_of_injOn _ _ fun h hh h0 => harmonicDualF_injOn hh h0]
      exact Submodule.finrank_map_le _ _
  · rw [fischerBaseVectorF_of_ne _ _ ht]

theorem finrank_layerPieceFin_vectorF_le (k : ℕ) (i : Fin 4 × Fin (k / 2 + 1)) :
    finrank ℂ (layerPieceFin fieldRadiusSq fischerBaseVectorF k i) ≤
      finrank ℂ (layerPieceFin fieldRadiusSq fischerBaseVector k i) := by
  obtain ⟨t, j⟩ := i
  by_cases hj : 2 * (j : ℕ) ≤ k
  · have e1 : layerPieceFin fieldRadiusSq fischerBaseVectorF k (t, j) =
        (fischerBaseVectorF (k - 2 * j) t).map (fieldRadiusSq ^ (j : ℕ)) := by
      simp [layerPieceFin, layerPiece, hj]
    have e2 : layerPieceFin fieldRadiusSq fischerBaseVector k (t, j) =
        (fischerBaseVector (k - 2 * j) t).map (fieldRadiusSq ^ (j : ℕ)) := by
      simp [layerPieceFin, layerPiece, hj]
    rw [e1, e2, finrank_map_fieldRadiusSq_pow, finrank_map_fieldRadiusSq_pow]
    exact finrank_fischerBaseVectorF_le _ t
  · have e1 : layerPieceFin fieldRadiusSq fischerBaseVectorF k (t, j) = ⊥ := by
      simp [layerPieceFin, layerPiece, hj]
    rw [e1, finrank_bot]
    exact Nat.zero_le _

/-- **Theorem 6.3**, corrected, with the paper's operators: `P_k ⊗ S_{AA'} =
⨁_j |x|^{2j}(Ker E⁺ ∩ Ker E⁻ ∩ Ker F)_{k−2j} ⊕ ⨁_j |x|^{2j}(E⁺)*(Ker D⁺_{k−2j−1}) ⊕
⨁_j |x|^{2j}(E⁻)*(Ker D⁻_{k−2j−1}) ⊕ ⨁_j |x|^{2j}F*(H_{k−2j−1})`, `j = 0, …, ⌊k/2⌋`. -/
theorem fischerVectorF_decomposition (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq fischerBaseVectorF k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq fischerBaseVectorF k i = fieldHom k := by
  have hF : ∀ i, FiniteDimensional ℂ (layerPieceFin fieldRadiusSq fischerBaseVectorF k i) :=
    fun i => Submodule.finiteDimensional_of_le
      (layerPiece_le_fieldHom fischerBaseVectorF_le_fieldHom k _)
  have hY : ∀ i, FiniteDimensional ℂ (layerPieceFin fieldRadiusSq fischerBaseVector k i) :=
    fun i => Submodule.finiteDimensional_of_le
      (layerPiece_le_fieldHom fischerBaseVector_le_fieldHom k _)
  refine ⟨iSupIndep_of_sum_finrank_le _ ?_, iSup_layerPieceFin_vectorF k⟩
  have hdec := fischerVector_decomposition k
  rw [iSup_layerPieceFin_vectorF, ← hdec.2, ← layerPieceFin_iSup,
    finrank_iSup_of_iSupIndep _ (layerPieceFin_iSupIndep hdec.1)]
  exact Finset.sum_le_sum fun i _ => finrank_layerPieceFin_vectorF_le k i

/-- The two composites of the printed Theorem 6.3, read with matching superscripts, coincide:
`(E⁺)*(D⁺)* = (E⁻)*(D⁻)* = ½(F*G* − |x|²)`. -/
theorem dualEPlus_dualDPlus_eq_dualEMinus_dualDMinus (ψ : SpinField) :
    dualEPlus (dualDPlus ψ) = dualEMinus (dualDMinus ψ) := by
  rw [dualEPlus_dualDPlus, dualEMinus_dualDMinus]

/-- The four pieces of degree `n` of Theorem 6.3 as printed: `(E⁺)*(Ker D⁺_{n−1})`,
`(E⁻)*(Ker D⁻_{n−1})`, `(E⁻)*(D⁺)*(Ker E⁺ ∩ Ker E⁻ ∩ Ker F)_{n−2}` and
`(E⁺)*(D⁻)*(Ker E⁺ ∩ Ker E⁻ ∩ Ker F)_{n−2}`. -/
def fischerBaseVectorPrinted (n : ℕ) : Fin 4 → Submodule ℂ SpinField :=
  ![if 1 ≤ n then (kerDPlus (n - 1)).map dualEPlus else ⊥,
    if 1 ≤ n then (kerDMinus (n - 1)).map dualEMinus else ⊥,
    if 2 ≤ n then (kerEEF (n - 2)).map (dualEMinus ∘ₗ dualDPlus) else ⊥,
    if 2 ≤ n then (kerEEF (n - 2)).map (dualEPlus ∘ₗ dualDMinus) else ⊥]

/-- Theorem 6.3 as printed fails: in degree `0` every summand is `0`, while
`P_0 ⊗ S_{AA'}` contains the constant field `1`. -/
theorem fischerVectorPrinted_iSup_ne :
    ⨆ i, layerPieceFin fieldRadiusSq fischerBaseVectorPrinted 0 i ≠ fieldHom 0 := by
  intro h
  have h1 : (fun _ _ => (1 : MvPolynomial (Fin 4) ℂ)) ∈ fieldHom 0 :=
    mem_fieldHom.mpr fun _ _ => isHomogeneous_one _ _
  rw [← h] at h1
  have hbot : ⨆ i, layerPieceFin fieldRadiusSq fischerBaseVectorPrinted 0 i = ⊥ := by
    refine eq_bot_iff.mpr (iSup_le fun ⟨t, j⟩ => ?_)
    have hj : (j : ℕ) = 0 := by omega
    simp only [layerPieceFin, layerPiece, hj]
    fin_cases t <;> simp [fischerBaseVectorPrinted]
  rw [hbot] at h1
  have := congrFun (congrFun ((Submodule.mem_bot ℂ).mp h1) 0) 0
  simp at this

/-! ### Lemmas 4.1–4.3: `P_k ⊗ S = ⨁_j |x|^{2j}H_{k−2j} ⊗ S` -/

theorem symHarm_le_fieldHarm (n : ℕ) : symHarm n ≤ fieldHarm n := fun _ hφ =>
  ⟨hφ.1.2, hφ.2⟩

/-- **Lemma 4.1** (first part): `P_k ⊗ S_{(AB)} = ⨁_j |x|^{2j}H_{k−2j} ⊗ S_{(AB)}`. -/
theorem symHom_harmonic_decomposition (k : ℕ) :
    iSupIndep (layerPiece fieldRadiusSq (fun n (_ : Fin 1) => symHarm n) k) ∧
      ⨆ i, layerPiece fieldRadiusSq (fun n (_ : Fin 1) => symHarm n) k i = symHom k := by
  refine ⟨layerPiece_iSupIndep fieldForm (fun _ h => fieldForm_self_eq_zero h) fieldRadiusSq
      fieldHarm fieldForm_horth fieldForm_hself _ (fun n _ => symHarm_le_fieldHarm n)
      (fun n t t' h => absurd (Subsingleton.elim t t') h) k,
    layerPiece_iSup fieldRadiusSq _ symHom (fun n => ?_) (fun n _ => inf_le_left)
      map_fieldRadiusSq_symHom_le k⟩
  rw [iSup_const]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exact le_sup_of_le_left fun φ hφ => ⟨hφ, fieldLap_eq_zero_of_lt_two hn hφ.2⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [show 2 ≤ m + 2 by omega, ite_true, show m + 2 - 2 = m by omega]
    exact (symHarm_sup_map m).ge

/-- **Lemma 4.3** (first part): `P_k ⊗ S_{AA'} = ⨁_j |x|^{2j}H_{k−2j} ⊗ S_{AA'}`. -/
theorem fieldHom_harmonic_decomposition (k : ℕ) :
    iSupIndep (layerPiece fieldRadiusSq (fun n (_ : Fin 1) => fieldHarm n) k) ∧
      ⨆ i, layerPiece fieldRadiusSq (fun n (_ : Fin 1) => fieldHarm n) k i = fieldHom k := by
  refine ⟨layerPiece_iSupIndep fieldForm (fun _ h => fieldForm_self_eq_zero h) fieldRadiusSq
      fieldHarm fieldForm_horth fieldForm_hself _ (fun _ _ => le_rfl)
      (fun n t t' h => absurd (Subsingleton.elim t t') h) k,
    layerPiece_iSup fieldRadiusSq _ fieldHom (fun n => ?_) (fun n _ => inf_le_left)
      map_fieldRadiusSq_fieldHom_le k⟩
  rw [iSup_const]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exact le_sup_of_le_left fun φ hφ => ⟨hφ, fieldLap_eq_zero_of_lt_two hn hφ⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [show 2 ≤ m + 2 by omega, ite_true, show m + 2 - 2 = m by omega]
    exact (fieldHarm_sup_map m).ge


/-! ### `Ker D⁺ = ⨁_j Ker D⁺_j` -/

theorem pderiv_homogeneousComponent (i : Fin 4) (j : ℕ) (p : MvPolynomial (Fin 4) ℂ) :
    homogeneousComponent j (pderiv i p) = pderiv i (homogeneousComponent (j + 1) p) := by
  ext α
  rw [coeff_homogeneousComponent, coeff_pderiv, coeff_pderiv, coeff_homogeneousComponent]
  have : (α + Finsupp.single i 1).degree = α.degree + 1 := by
    rw [map_add, Finsupp.degree_single]
  rw [this]
  by_cases h : α.degree = j
  · simp [h]
  · simp [h]

theorem spinNabla_homogeneousComponent (A A' : Fin 2) (j : ℕ) (p : MvPolynomial (Fin 4) ℂ) :
    homogeneousComponent j (spinNabla A A' p) =
      spinNabla A A' (homogeneousComponent (j + 1) p) := by
  simp only [spinNabla, linNabla_apply, map_sum, map_smul, pderiv_homogeneousComponent]

/-- The degree-`j` part of a field, componentwise. -/
def fieldHomComp (j : ℕ) (φ : SpinField) : SpinField :=
  fun A B => homogeneousComponent j (φ A B)

theorem massDPlus_fieldHomComp (j : ℕ) (φ : SpinField) :
    massDPlus (fieldHomComp (j + 1) φ) = fieldHomComp j (massDPlus φ) := by
  funext A A'
  simp only [fieldHomComp, massDPlus_apply, spinNablaL_apply, map_sum, map_smul,
    spinNabla_homogeneousComponent]

theorem fieldHomComp_mem (j : ℕ) (φ : SpinField) : fieldHomComp j φ ∈ fieldHom j :=
  mem_fieldHom.mpr fun _ _ => homogeneousComponent_isHomogeneous _ _

theorem fieldHomComp_mem_symField {φ : SpinField} (hφ : φ ∈ symField) (j : ℕ) :
    fieldHomComp j φ ∈ symField := fun A B => by simp [fieldHomComp, hφ A B]

theorem sum_fieldHomComp (φ : SpinField) : ∃ N, ∑ j ∈ Finset.range N, fieldHomComp j φ = φ := by
  refine ⟨(Finset.univ.sup fun AB : Fin 2 × Fin 2 => (φ AB.1 AB.2).totalDegree) + 1, ?_⟩
  funext A B
  simp only [Finset.sum_apply, fieldHomComp]
  have hle : (φ A B).totalDegree ≤ Finset.univ.sup fun AB : Fin 2 × Fin 2 => (φ AB.1 AB.2).totalDegree :=
    Finset.le_sup (f := fun AB : Fin 2 × Fin 2 => (φ AB.1 AB.2).totalDegree) (Finset.mem_univ (A, B))
  conv_rhs => rw [← sum_homogeneousComponent (φ A B)]
  symm
  have hsub : Finset.range ((φ A B).totalDegree + 1) ⊆
      Finset.range ((Finset.univ.sup fun AB : Fin 2 × Fin 2 => (φ AB.1 AB.2).totalDegree) + 1) :=
    Finset.range_subset_range.mpr (by omega)
  refine Finset.sum_subset hsub fun j _ hj => ?_
  have hj' : (φ A B).totalDegree < j := by
    simp only [Finset.mem_range, not_lt] at hj
    omega
  exact homogeneousComponent_eq_zero _ _ hj'

theorem kerDPlus_iSupIndep : iSupIndep kerDPlus :=
  iSupIndep_of_orthogonal fieldForm (fun _ h => fieldForm_self_eq_zero h) _
    fun i j hij u hu w hw => by
      rw [fieldForm_apply]
      exact Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ =>
        weightedFischer_eq_zero_of_isHomogeneous _ (mem_fieldHom.mp hu.1.2 A B)
          (mem_fieldHom.mp hw.1.2 A B) hij

/-- §3.1: the kernel of `D⁺` on polynomial fields is `⨁_j Ker D⁺_j`. -/
theorem kerDPlus_decomposition :
    iSupIndep kerDPlus ∧ ⨆ j, kerDPlus j = symField ⊓ LinearMap.ker massDPlus := by
  refine ⟨kerDPlus_iSupIndep, le_antisymm (iSup_le fun j => fun φ hφ => ⟨hφ.1.1, hφ.2⟩) ?_⟩
  rintro φ ⟨hs, hD⟩
  have hD : massDPlus φ = 0 := hD
  obtain ⟨N, hN⟩ := sum_fieldHomComp φ
  rw [← hN]
  refine Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ⟨⟨fieldHomComp_mem_symField hs j,
    fieldHomComp_mem j φ⟩, ?_⟩
  show massDPlus _ = 0
  rcases j with _ | j
  · exact massDPlus_eq_zero_of_mem_zero (fieldHomComp_mem 0 φ)
  · rw [massDPlus_fieldHomComp, hD]
    funext A B
    simp [fieldHomComp]

/-! ### The statements of §§4–6 in the paper's ranges -/

/-- **Theorem 6.1** with `j = 0, …, ⌊k/2⌋`. -/
theorem fischerPlus_decomposition_fin (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq fischerBasePlus k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq fischerBasePlus k i = symHom k :=
  ⟨layerPieceFin_iSupIndep (fischerPlus_decomposition k).1,
    (layerPieceFin_iSup _ _ k).trans (fischerPlus_decomposition k).2⟩

/-- **Theorem 6.2** with `j = 0, …, ⌊k/2⌋`. -/
theorem fischerMinus_decomposition_fin (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq fischerBaseMinus k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq fischerBaseMinus k i = symHom k :=
  ⟨layerPieceFin_iSupIndep (fischerMinus_decomposition k).1,
    (layerPieceFin_iSup _ _ k).trans (fischerMinus_decomposition k).2⟩

/-- **Lemma 4.1** (first part) with `j = 0, …, ⌊k/2⌋`. -/
theorem symHom_harmonic_decomposition_fin (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq (fun n (_ : Fin 1) => symHarm n) k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq (fun n (_ : Fin 1) => symHarm n) k i = symHom k :=
  ⟨layerPieceFin_iSupIndep (symHom_harmonic_decomposition k).1,
    (layerPieceFin_iSup _ _ k).trans (symHom_harmonic_decomposition k).2⟩

/-- **Lemma 4.3** (first part) with `j = 0, …, ⌊k/2⌋`. -/
theorem fieldHom_harmonic_decomposition_fin (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq (fun n (_ : Fin 1) => fieldHarm n) k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq (fun n (_ : Fin 1) => fieldHarm n) k i = fieldHom k :=
  ⟨layerPieceFin_iSupIndep (fieldHom_harmonic_decomposition k).1,
    (layerPieceFin_iSup _ _ k).trans (fieldHom_harmonic_decomposition k).2⟩

theorem finrank_fischerBasePlus_one (m : ℕ) :
    finrank ℂ (fischerBasePlus (m + 1) 1) = (m + 2) ^ 2 := by
  rw [fischerBasePlus_one, finrank_map_dualDPlus_kerEEF]

theorem finrank_fischerBasePlus_two (m : ℕ) :
    finrank ℂ (fischerBasePlus (m + 2) 2) = (m + 3) * (m + 1) := by
  rw [fischerBasePlus_two, finrank_map_dualDPlus_dualEMinus, (finrank_kerDPlus_and_kerDMinus m).2]

theorem finrank_fischerBaseMinus_one (m : ℕ) :
    finrank ℂ (fischerBaseMinus (m + 1) 1) = (m + 2) ^ 2 := by
  rw [fischerBaseMinus_one, finrank_map_dualDMinus_kerEEF]

theorem finrank_fischerBaseMinus_two (m : ℕ) :
    finrank ℂ (fischerBaseMinus (m + 2) 2) = (m + 3) * (m + 1) := by
  rw [fischerBaseMinus_two, finrank_map_dualDMinus_dualEPlus, (finrank_kerDPlus_and_kerDMinus m).1]

/-- **Lemma 4.1** (second part): `H_j ⊗ S_{(AB)} = (j + 2, j) ⊕ (j, j) ⊕ (j − 2, j)`, the pieces
`Ker D⁺_j`, `(D⁺)*(Ker E⁺ ∩ Ker E⁻ ∩ Ker F)_{j−1}`, `(D⁺)*(E⁻)*(Ker D⁻_{j−2})` of dimensions
`(j + 3)(j + 1)`, `(j + 1)²` (`j ≥ 1`) and `(j − 1)(j + 1)` (`j ≥ 2`), the last two `0` below. -/
theorem symHarm_decomposition_plus (j : ℕ) :
    iSupIndep (fischerBasePlus j) ∧ ⨆ t, fischerBasePlus j t = symHarm j ∧
      finrank ℂ (fischerBasePlus j 0) = (j + 3) * (j + 1) ∧
      finrank ℂ (fischerBasePlus j 1) = (if 1 ≤ j then (j + 1) ^ 2 else 0) ∧
      finrank ℂ (fischerBasePlus j 2) = (if 2 ≤ j then (j - 1) * (j + 1) else 0) := by
  refine ⟨fischerBasePlus_iSupIndep j, (symHarm_eq_iSup_fischerBasePlus j).symm,
    (finrank_kerDPlus_and_kerDMinus j).1, ?_, ?_⟩
  · rcases j with _ | m
    · rw [fischerBasePlus_zero_one, finrank_bot]; rfl
    · rw [finrank_fischerBasePlus_one]
      split_ifs with h
      · rfl
      · omega
  · rcases Nat.lt_or_ge j 2 with hj | hj
    · rw [fischerBasePlus_two_of_lt hj, finrank_bot]
      split_ifs with h
      · omega
      · rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [finrank_fischerBasePlus_two]
      split_ifs with h
      · rw [show m + 2 - 1 = m + 1 by omega]; ring
      · omega

/-- **Lemma 4.2** (second part): `H_j ⊗ S_{(A'B')} = (j, j + 2) ⊕ (j, j) ⊕ (j, j − 2)`. -/
theorem symHarm_decomposition_minus (j : ℕ) :
    iSupIndep (fischerBaseMinus j) ∧ ⨆ t, fischerBaseMinus j t = symHarm j ∧
      finrank ℂ (fischerBaseMinus j 0) = (j + 3) * (j + 1) ∧
      finrank ℂ (fischerBaseMinus j 1) = (if 1 ≤ j then (j + 1) ^ 2 else 0) ∧
      finrank ℂ (fischerBaseMinus j 2) = (if 2 ≤ j then (j - 1) * (j + 1) else 0) := by
  refine ⟨fischerBaseMinus_iSupIndep j, (symHarm_eq_iSup_fischerBaseMinus j).symm,
    (finrank_kerDPlus_and_kerDMinus j).2, ?_, ?_⟩
  · rcases j with _ | m
    · rw [fischerBaseMinus_zero_one, finrank_bot]; rfl
    · rw [finrank_fischerBaseMinus_one]
      split_ifs with h
      · rfl
      · omega
  · rcases Nat.lt_or_ge j 2 with hj | hj
    · rw [fischerBaseMinus_two_of_lt hj, finrank_bot]
      split_ifs with h
      · omega
      · rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [finrank_fischerBaseMinus_two]
      split_ifs with h
      · rw [show m + 2 - 1 = m + 1 by omega]; ring
      · omega

/-- **Lemma 4.3** (second part): `H_0 ⊗ S_{AB'} = (1, 1)` and `H_j ⊗ S_{AB'} = (j + 1, j + 1) ⊕
(j + 1, j − 1) ⊕ (j − 1, j + 1) ⊕ (j − 1, j − 1)`, the pieces `(Ker E⁺ ∩ Ker E⁻ ∩ Ker F)_j`,
`(E⁺)*(Ker D⁺_{j−1})`, `(E⁻)*(Ker D⁻_{j−1})` and the harmonic part of `F*(H_{j−1})`, of dimensions
`(j + 2)²`, `j(j + 2)`, `j(j + 2)`, `j²`. -/
theorem fieldHarm_decomposition (j : ℕ) :
    iSupIndep (fischerBaseVector j) ∧ ⨆ t, fischerBaseVector j t = fieldHarm j ∧
      finrank ℂ (fischerBaseVector j 0) = (j + 2) ^ 2 ∧
      finrank ℂ (fischerBaseVector j 1) = j * (j + 2) ∧
      finrank ℂ (fischerBaseVector j 2) = j * (j + 2) ∧
      finrank ℂ (fischerBaseVector j 3) = j ^ 2 := by
  refine ⟨fischerBaseVector_iSupIndep j, (fieldHarm_eq_iSup_fischerBaseVector j).symm,
    finrank_fischerBaseVector_zero j, ?_, ?_, ?_⟩ <;> rcases j with _ | m
  · simp [fischerBaseVector]; exact finrank_bot _ _
  · rw [finrank_fischerBaseVector_one]; ring
  · simp [fischerBaseVector]; exact finrank_bot _ _
  · rw [finrank_fischerBaseVector_two]; ring
  · rw [fischerBaseVector_zero_three, finrank_bot]; rfl
  · rw [finrank_fischerBaseVector_three]

/-- The example after Lemma 4.1: `H_2 ⊗ S_{(AB)} = (4, 2) ⊕ (2, 2) ⊕ (0, 2)`, of dimensions `15`,
`9`, `3`, and `H_0 ⊗ S_{(AB)} = (2, 0)`, of dimension `3`. -/
theorem fischerBasePlus_example :
    finrank ℂ (fischerBasePlus 2 0) = 15 ∧ finrank ℂ (fischerBasePlus 2 1) = 9 ∧
      finrank ℂ (fischerBasePlus 2 2) = 3 ∧ finrank ℂ (symHarm 0) = 3 := by
  obtain ⟨-, -, h0, h1, h2⟩ := symHarm_decomposition_plus 2
  exact ⟨h0, by simpa using h1, by simpa using h2, by rw [finrank_symHarm]; norm_num⟩

/-- **Lemma 5.1**, with the facts of its proof: `dim Ker D⁺_k = (k + 3)(k + 1)`, the dimension of
`(k + 2, k)`; `Ker D⁺_k ⊆ H_k ⊗ S_{(AB)}`. -/
theorem kerDPlus_finrank_harmonic (k : ℕ) :
    finrank ℂ (kerDPlus k) = (k + 3) * (k + 1) ∧ kerDPlus k ≤ symHarm k :=
  ⟨(finrank_kerDPlus_and_kerDMinus k).1, fun _ hφ =>
    ⟨hφ.1, (kerDPlus_le_fieldHarm k hφ).2⟩⟩

/-- **Lemma 5.2**: `dim Ker D⁻_k = (k + 3)(k + 1)`, the dimension of `(k, k + 2)`;
`Ker D⁻_k ⊆ H_k ⊗ S_{(A'B')}`. -/
theorem kerDMinus_finrank_harmonic (k : ℕ) :
    finrank ℂ (kerDMinus k) = (k + 3) * (k + 1) ∧ kerDMinus k ≤ symHarm k :=
  ⟨(finrank_kerDPlus_and_kerDMinus k).2, fun _ hφ =>
    ⟨hφ.1, (kerDMinus_le_fieldHarm k hφ).2⟩⟩

/-- **Lemma 5.3**: `dim (Ker E⁺ ∩ Ker E⁻ ∩ Ker F)_k = (k + 2)²`, the dimension of
`(k + 1, k + 1)`; it lies in `H_k ⊗ S_{AA'}`, and it is `∇(H_{k+1})`. -/
theorem kerEEF_finrank_harmonic (k : ℕ) :
    finrank ℂ (kerEEF k) = (k + 2) ^ 2 ∧ kerEEF k ≤ fieldHarm k ∧
      kerEEF k = (harmonicSubmodule ℂ 4 (k + 1)).map massG :=
  ⟨finrank_kerEEF k, kerEEF_le_fieldHarm k, kerEEF_eq_map_massG k⟩

/-- The proof of Lemma 5.1, step (iii): the kernel of `D⁺` is orthogonal, for the paper's
bilinear product, to the image of `(D⁺)*`: `(x^{A'}{}_{(B}ψ_{A)A'}, φ_{AB}) = 0`. -/
theorem bilinField_massDPlusMul_kerDPlus {k : ℕ} {φ : SpinField} (hφ : φ ∈ kerDPlus k)
    (ψ : SpinField) : bilinField ((1 / 2 : ℂ) • massDPlusMulRaw ψ) φ = 0 := by
  rw [bilinField_massDPlusMul ψ hφ.1.1, show massDPlus φ = 0 from hφ.2, neg_zero]
  simp [bilinField]

/-- The proof of Lemma 5.3, step (ii), as printed: `Ker Δ ≃ (k + 2, k) ⊕ (k, k + 2) ⊕ (k, k) ⊕
(k + 1, k + 1)` in `P_k ⊗ S_{AA'}`; it fails already in dimension, at `k = 1`
(`16 ≠ 16 + 4 + 9`). -/
theorem finrank_fieldHarm_ne_printed :
    finrank ℂ (fieldHarm 1) ≠ (1 + 3) * (1 + 1) + (1 + 1) * (1 + 3) + (1 + 1) ^ 2 + (1 + 2) ^ 2 := by
  rw [finrank_fieldHarm]
  norm_num

end ClassicalAnalysis
