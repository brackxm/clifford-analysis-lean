/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Determinants and ranks of the metric matrices of discrete Clifford analysis

The metric tensors of [BDeSSV09b, §§2, 7] are built from `cI + dJ`, `J` the matrix of ones
(`onesMatrix`). Here:

* `det_smul_one_add_smul_onesMatrix` — `det(cI + dJ) = cᵐ + m d cᵐ⁻¹`;
* `det_fromBlocks_self` — `det [[A, C], [C, A]] = det(A + C) det(A − C)`;
* `rank_fromBlocks_neg_one` — `rank [[−I, 0], [0, G]] = m + rank G`;
  `rank_onesMatrix` — `rank J = 1`; `rank_smul_one_add_smul_onesMatrix` — `rank(cI + dJ) = m − 1`
  when `c ≠ 0 = c + md`;
* `complexStructure` — the matrix `[[0, I], [−I, 0]]` of the complex structure `J[eⱼ] = −e_{m+j}`,
  `J[e_{m+j}] = eⱼ` of [BDeSSV09b, §3]: `J² = −1`, `JJᵀ = 1`, `det J = 1`, so `J ∈ SO(2m)`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace ClassicalAnalysis

variable {F : Type*} [Field F] {m : ℕ}

/-- The `m × m` matrix of ones. -/
def onesMatrix (m : ℕ) : Matrix (Fin m) (Fin m) F := Matrix.of fun _ _ => 1

theorem onesMatrix_eq : (onesMatrix m : Matrix (Fin m) (Fin m) F) =
    replicateCol (Fin 1) (fun _ : Fin m => (1 : F)) *
      replicateRow (Fin 1) (fun _ : Fin m => (1 : F)) := by
  ext i j; simp [onesMatrix, Matrix.mul_apply]

/-- **`det(cI + dJ) = cᵐ + m d cᵐ⁻¹`**. -/
theorem det_smul_one_add_smul_onesMatrix (c d : F) :
    (c • (1 : Matrix (Fin m) (Fin m) F) + d • onesMatrix m).det =
      c ^ m + m * d * c ^ (m - 1) := by
  by_cases hc : c = 0
  · subst hc
    rcases m with _ | _ | m
    · simp
    · simp [onesMatrix, Matrix.det_unique]
    · rw [zero_smul, zero_add, det_smul, show onesMatrix (m + 2) = (onesMatrix (m + 2) :
          Matrix (Fin (m + 2)) (Fin (m + 2)) F) from rfl]
      rw [det_zero_of_row_eq (i := 0) (j := 1) (by simp) (by ext; simp [onesMatrix])]
      simp
  · have h : c • (1 : Matrix (Fin m) (Fin m) F) + d • onesMatrix m =
        c • ((1 : Matrix (Fin m) (Fin m) F) + replicateCol (Fin 1) (fun _ : Fin m => c⁻¹ * d) *
          replicateRow (Fin 1) (fun _ : Fin m => (1 : F))) := by
      ext i j
      by_cases hij : i = j <;> simp [onesMatrix, Matrix.mul_apply, hij] <;> field_simp
    rw [h, det_smul]
    erw [det_one_add_replicateCol_mul_replicateRow]
    simp only [dotProduct, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rcases m with _ | m
    · simp
    · rw [pow_succ, Nat.add_sub_cancel]
      field_simp

theorem det_smul_one_add_smul_onesMatrix_ne_zero {c d : F} (hc : c ≠ 0) (h : c + m * d ≠ 0) :
    (c • (1 : Matrix (Fin m) (Fin m) F) + d • onesMatrix m).det ≠ 0 := by
  rw [det_smul_one_add_smul_onesMatrix]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel, pow_succ, show c ^ m * c + ((m + 1 : ℕ) : F) * d * c ^ m =
      c ^ m * (c + ((m + 1 : ℕ) : F) * d) by ring]
    exact mul_ne_zero (pow_ne_zero _ hc) h

/-- **`det [[A, C], [C, A]] = det(A + C) det(A − C)`**. -/
theorem det_fromBlocks_self (A C : Matrix (Fin m) (Fin m) F) :
    (fromBlocks A C C A).det = (A + C).det * (A - C).det := by
  have h : fromBlocks (1 : Matrix (Fin m) (Fin m) F) (0 : Matrix (Fin m) (Fin m) F) (-1) 1 *
      fromBlocks A C C A * fromBlocks (1 : Matrix (Fin m) (Fin m) F)
        (0 : Matrix (Fin m) (Fin m) F) 1 1 = fromBlocks (A + C) C 0 (A - C) := by
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul]
    congr 1 <;> abel
  have h1 : (fromBlocks (1 : Matrix (Fin m) (Fin m) F) (0 : Matrix (Fin m) (Fin m) F) (-1)
      1).det = 1 := by
    rw [det_fromBlocks_zero₁₂, det_one, one_mul]
  have h2 : (fromBlocks (1 : Matrix (Fin m) (Fin m) F) (0 : Matrix (Fin m) (Fin m) F) 1
      1).det = 1 := by
    rw [det_fromBlocks_zero₁₂, det_one, one_mul]
  have := congrArg det h
  rwa [det_mul, det_mul, h1, h2, one_mul, mul_one, det_fromBlocks_zero₂₁] at this

/-! ## Ranks -/

theorem rank_add_finrank_ker {n : Type*} [Fintype n] (M : Matrix n n F) :
    M.rank + Module.finrank F (LinearMap.ker M.mulVecLin) = Fintype.card n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

/-- The embedding `v ↦ (0, v)`. -/
def inrVec : (Fin m → F) →ₗ[F] (Fin m ⊕ Fin m → F) where
  toFun v := Sum.elim 0 v
  map_add' v w := by ext (i | i) <;> simp
  map_smul' c v := by ext (i | i) <;> simp

theorem inrVec_injective : Function.Injective (inrVec (F := F) (m := m)) := fun v w h => by
  funext i; simpa [inrVec] using congrFun h (Sum.inr i)

/-- **`rank [[−I, 0], [0, G]] = m + rank G`**. -/
theorem rank_fromBlocks_neg_one (G : Matrix (Fin m) (Fin m) F) :
    (fromBlocks (-1 : Matrix (Fin m) (Fin m) F) 0 0 G).rank = m + G.rank := by
  have hker : LinearMap.ker (fromBlocks (-1 : Matrix (Fin m) (Fin m) F) 0 0 G).mulVecLin =
      (LinearMap.ker G.mulVecLin).map inrVec := by
    ext w
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map]
    constructor
    · intro hw
      have h1 := congrFun hw
      rw [fromBlocks_mulVec] at h1
      refine ⟨w ∘ Sum.inr, ?_, ?_⟩
      · funext i; simpa using h1 (Sum.inr i)
      · funext i
        rcases i with i | i
        · have := h1 (Sum.inl i)
          have h0 : w (Sum.inl i) = 0 := by simpa [Matrix.neg_mulVec] using this
          simp [inrVec, h0]
        · simp [inrVec]
    · rintro ⟨v, hv, rfl⟩
      funext i
      rcases i with i | i <;> simp [fromBlocks_mulVec, inrVec, hv]
  have h1 := rank_add_finrank_ker (fromBlocks (-1 : Matrix (Fin m) (Fin m) F) 0 0 G)
  have h2 := rank_add_finrank_ker G
  rw [hker, ← (Submodule.equivMapOfInjective _ inrVec_injective _).finrank_eq] at h1
  simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2
  omega

theorem onesMatrix_mulVec (v : Fin m → F) : (onesMatrix m : Matrix (Fin m) (Fin m) F) *ᵥ v =
    fun _ => ∑ i, v i := by
  funext i; simp [onesMatrix, mulVec, dotProduct]

theorem smul_one_add_smul_onesMatrix_mulVec (c d : F) (v : Fin m → F) :
    (c • (1 : Matrix (Fin m) (Fin m) F) + d • onesMatrix m) *ᵥ v =
      c • v + d • fun _ => ∑ i, v i := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, onesMatrix_mulVec]

/-- **`rank J = 1`** (`m ≥ 1`). -/
theorem rank_onesMatrix (hm : 0 < m) : (onesMatrix m : Matrix (Fin m) (Fin m) F).rank = 1 := by
  apply le_antisymm
  · rw [onesMatrix_eq]
    exact (rank_mul_le_left _ _).trans (rank_le_card_width _ |>.trans (by simp))
  · rw [Matrix.rank, Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro h
    have : (onesMatrix m : Matrix (Fin m) (Fin m) F).mulVecLin (Pi.single ⟨0, hm⟩ 1) ∈
        LinearMap.range (onesMatrix m : Matrix (Fin m) (Fin m) F).mulVecLin :=
      LinearMap.mem_range_self _ _
    rw [h, Submodule.mem_bot, mulVecLin_apply, onesMatrix_mulVec] at this
    have := congrFun this ⟨0, hm⟩
    simp at this

/-- **`rank(cI + dJ) = m − 1`** when `c ≠ 0` and `c + md = 0`. -/
theorem rank_smul_one_add_smul_onesMatrix {c d : F} (hc : c ≠ 0) (h : c + m * d = 0) :
    (c • (1 : Matrix (Fin m) (Fin m) F) + d • onesMatrix m).rank = m - 1 := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at h; exact absurd h hc
    · exact h0
  have hker : LinearMap.ker (c • (1 : Matrix (Fin m) (Fin m) F) + d • onesMatrix m).mulVecLin =
      Submodule.span F {fun _ => (1 : F)} := by
    ext v
    rw [LinearMap.mem_ker, mulVecLin_apply, smul_one_add_smul_onesMatrix_mulVec,
      Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨-(c⁻¹ * d * ∑ i, v i), funext fun i => ?_⟩
      have := congrFun hv i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      field_simp
      linear_combination -this
    · rintro ⟨a, rfl⟩
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
      linear_combination a * h
  have h1 := rank_add_finrank_ker (c • (1 : Matrix (Fin m) (Fin m) F) + d • onesMatrix m)
  rw [hker, finrank_span_singleton (by
    intro h0; have := congrFun h0 ⟨0, hm⟩; simp at this), Fintype.card_fin] at h1
  omega

/-! ## The complex structure -/

/-- **The complex structure** `J[eⱼ] = −e_{m+j}`, `J[e_{m+j}] = eⱼ` [BDeSSV09b, §3, p. 62], with
`eⱼ`, `e_{m+j}` indexed by `inl j`, `inr j`. -/
def complexStructure (m : ℕ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  fromBlocks 0 1 (-1) 0

theorem complexStructure_mulVec_inl (j : Fin m) :
    complexStructure m *ᵥ Pi.single (Sum.inl j) 1 = -Pi.single (Sum.inr j) 1 := by
  funext i
  rcases i with i | i <;> by_cases h : i = j <;>
    simp [complexStructure, Pi.single_apply, h, mulVec, dotProduct]

theorem complexStructure_mulVec_inr (j : Fin m) :
    complexStructure m *ᵥ Pi.single (Sum.inr j) 1 = Pi.single (Sum.inl j) 1 := by
  funext i
  rcases i with i | i <;> by_cases h : i = j <;>
    simp [complexStructure, Pi.single_apply, h, mulVec, dotProduct]

/-- **`J² = −1`**. -/
theorem complexStructure_mul_self : complexStructure m * complexStructure m = -1 := by
  rw [complexStructure, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp

/-- **`J` is orthogonal**: `JJᵀ = 1`. -/
theorem complexStructure_mul_transpose :
    complexStructure m * (complexStructure m)ᵀ = 1 := by
  rw [complexStructure, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one]
  simp

/-- **`det J = 1`**: `J = [[I, I], [0, I]] [[I, 0], [−I, I]] [[I, I], [0, I]]`. -/
theorem det_complexStructure : (complexStructure m).det = 1 := by
  have h : complexStructure m = fromBlocks 1 1 0 1 * fromBlocks 1 0 (-1) 1 *
      fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 1 0 1 := by
    rw [complexStructure, fromBlocks_multiply, fromBlocks_multiply]
    simp
  rw [h, det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
  simp only [det_one, mul_one]

/-- **`J ∈ SO(2m)`**. -/
theorem complexStructure_mem_specialOrthogonalGroup :
    complexStructure m ∈ Matrix.specialOrthogonalGroup (Fin m ⊕ Fin m) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, det_complexStructure⟩
  rw [Matrix.mem_orthogonalGroup_iff]
  exact complexStructure_mul_transpose

end ClassicalAnalysis
