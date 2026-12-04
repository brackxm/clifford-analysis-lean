/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SphericalHarmonics.InvariantPolynomial

/-!
# The `U(n)`-invariant real polynomials are the polynomials in `|x|²`

[BDS10, §3, p. 7]: on `ℝ^{2n}` with the complex structure `J = [[0, 1ₙ], [−1ₙ, 0]]`, the group
`O_J(2n) = {G ∈ O(2n) : GJ = JG} ≅ U(n)` has the same invariant polynomials as `O(2n)`, those with
basis `1, r², r⁴, …` (`unitaryInvariant_iff`).

## The argument

`O_J(2n)` is transitive on each sphere (`exists_unitary_linearSubstMap_eq_single`): writing
`x = (u, w)`, `uⱼ + i wⱼ = ρⱼ e^{iθⱼ}`, the phase rotations in the planes `(xⱼ, x_{j+n})` send `x` to
`(ρ, 0)`, and `diag(Q, Q)` with `Q ∈ O(n)`, `Qρ = |ρ|e₁`, sends that to `|x|e₁`. Both are block
matrices over `Fin n ⊕ Fin n` that commute with `J`, reindexed to `Fin (2n)`. So an invariant
polynomial takes equal values at points of equal norm, and is a polynomial in `|x|²`
(`exists_eq_sum_scalarRadiusSq_pow_of_eval_eq`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Matrix

namespace ClassicalAnalysis

variable {n : ℕ}

/-- The splitting `Fin n ⊕ Fin n ≃ Fin (2n)`, the first copy `0, …, n − 1`, the second `n, …, 2n − 1`. -/
def finSumFinTwoMul (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

theorem val_finSumFinTwoMul_inl (j : Fin n) : (finSumFinTwoMul n (Sum.inl j) : ℕ) = j := by
  simp [finSumFinTwoMul]

theorem val_finSumFinTwoMul_inr (j : Fin n) : (finSumFinTwoMul n (Sum.inr j) : ℕ) = n + j := by
  simp [finSumFinTwoMul, add_comm]

/-- The complex structure `J = [[0, 1ₙ], [−1ₙ, 0]]` on `ℝ^{2n}`, as [BDS10, §3] writes it. -/
def complexStructureMatrix (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j : Fin (2 * n) =>
    if (j : ℕ) = i + n then (1 : ℝ) else if (i : ℕ) = j + n then -1 else 0

/-- `J` is the block matrix `[[0, 1], [−1, 0]]`, reindexed. -/
theorem complexStructureMatrix_eq_reindex :
    complexStructureMatrix n = reindex (finSumFinTwoMul n) (finSumFinTwoMul n)
      (fromBlocks 0 1 (-1) 0) := by
  ext i j
  obtain ⟨a, rfl⟩ := (finSumFinTwoMul n).surjective i
  obtain ⟨b, rfl⟩ := (finSumFinTwoMul n).surjective j
  rcases a with a | a <;> rcases b with b | b <;>
    have := a.isLt <;> have := b.isLt <;>
    simp only [complexStructureMatrix, of_apply, reindex_apply, submatrix_apply,
      Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, val_finSumFinTwoMul_inl, val_finSumFinTwoMul_inr, Matrix.zero_apply,
      Matrix.neg_apply, Matrix.one_apply, Fin.ext_iff] <;>
    split_ifs <;> first | rfl | (exfalso; omega) | norm_num

/-- A block matrix orthogonal and commuting with `[[0, 1], [−1, 0]]` gives an element of
`O(2n)` commuting with `J`. -/
theorem reindex_mem_orthogonalGroup {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M * Mᵀ = 1) :
    reindex (finSumFinTwoMul n) (finSumFinTwoMul n) M ∈ Matrix.orthogonalGroup (Fin (2 * n)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff,
    transpose_reindex, reindex_apply, reindex_apply, submatrix_mul_equiv, hM, submatrix_one_equiv]

theorem reindex_mul_complexStructureMatrix {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M * fromBlocks 0 1 (-1) 0 = fromBlocks 0 1 (-1) 0 * M) :
    reindex (finSumFinTwoMul n) (finSumFinTwoMul n) M * complexStructureMatrix n =
      complexStructureMatrix n * reindex (finSumFinTwoMul n) (finSumFinTwoMul n) M := by
  rw [complexStructureMatrix_eq_reindex]
  simp only [reindex_apply]
  rw [submatrix_mul_equiv, submatrix_mul_equiv, hM]

/-- **`O_J(2n)` is transitive on spheres**: every `x ∈ ℝ^{2n}` is sent to `|x| e₁` by some
`A ∈ O(2n)` with `AJ = JA`, `n ≥ 1`. -/
theorem exists_unitary_linearSubstMap_eq_single (hn : 1 ≤ n) (x : Fin (2 * n) → ℝ) :
    ∃ A : Matrix.orthogonalGroup (Fin (2 * n)) ℝ,
      (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) * complexStructureMatrix n =
          complexStructureMatrix n * (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) ∧
        linearSubstMap (orthogonalMatrix A) x =
          Pi.single (⟨0, by omega⟩ : Fin (2 * n)) (Real.sqrt (∑ k, x k ^ 2)) := by
  set e := finSumFinTwoMul n with he
  set u : Fin n → ℝ := fun j => x (e (Sum.inl j)) with hu
  set w : Fin n → ℝ := fun j => x (e (Sum.inr j)) with hw
  obtain ⟨ρ, hρsq⟩ : ∃ ρ : Fin n → ℝ, ∀ j, ρ j ^ 2 = u j ^ 2 + w j ^ 2 :=
    ⟨fun j => Real.sqrt (u j ^ 2 + w j ^ 2), fun j => Real.sq_sqrt (by positivity)⟩
  obtain ⟨c, s, hcs, hcu, hsu⟩ : ∃ c s : Fin n → ℝ, (∀ j, c j * c j + s j * s j = 1) ∧
      (∀ j, c j * u j + s j * w j = ρ j) ∧ (∀ j, -s j * u j + c j * w j = 0) := by
    refine ⟨fun j => if ρ j = 0 then 1 else u j / ρ j, fun j => if ρ j = 0 then 0 else w j / ρ j,
      fun j => ?_, fun j => ?_, fun j => ?_⟩ <;>
    · have h2 := hρsq j
      simp only [sq] at h2
      by_cases h0 : ρ j = 0
      · have hu0 : u j = 0 := by rw [h0] at h2; nlinarith [mul_self_nonneg (u j), mul_self_nonneg (w j)]
        have hw0 : w j = 0 := by rw [h0] at h2; nlinarith [mul_self_nonneg (u j), mul_self_nonneg (w j)]
        simp only [h0, ↓reduceIte, hu0, hw0]
        norm_num
      · simp only [h0, ↓reduceIte]
        field_simp
        linarith
  have hcs' : ∀ j, s j * s j + c j * c j = 1 := fun j => by linarith [hcs j]
  -- the phase rotation and the diagonal `O(n)`
  set D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    fromBlocks (diagonal c) (diagonal s) (-diagonal s) (diagonal c) with hD
  have hDo : D * Dᵀ = 1 := by
    rw [hD, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one]
    simp only [diagonal_transpose, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      diagonal_mul_diagonal]
    congr 1 <;> ext i j <;> by_cases h : i = j <;>
      simp [Matrix.add_apply, Matrix.one_apply, h, hcs, hcs', mul_comm]
  have hDJ : D * fromBlocks 0 1 (-1) 0 = fromBlocks 0 1 (-1) 0 * D := by
    rw [hD, fromBlocks_multiply, fromBlocks_multiply]
    simp
  have hρnorm : ∑ j, ρ j ^ 2 = ∑ k, x k ^ 2 := by
    rw [← (finSumFinTwoMul n).sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hρsq j
  obtain ⟨Q, hQ, -⟩ := exists_reflection_linearSubstMap_eq (x := ρ)
    (y := Pi.single (⟨0, by omega⟩ : Fin n) (Real.sqrt (∑ k, x k ^ 2))) (by
      rw [hρnorm, Fintype.sum_eq_single (⟨0, by omega⟩ : Fin n)
        fun k hk => by rw [Pi.single_eq_of_ne hk]; ring]
      simp only [Pi.single_eq_same]
      rw [Real.sq_sqrt (by positivity)])
  set QQ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    fromBlocks (Q : Matrix (Fin n) (Fin n) ℝ) 0 0 Q with hQQ
  have hQo : (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 Q.2
  have hQQo : QQ * QQᵀ = 1 := by
    rw [hQQ, fromBlocks_transpose, fromBlocks_multiply, hQo, ← fromBlocks_one]
    simp
  have hQQJ : QQ * fromBlocks 0 1 (-1) 0 = fromBlocks 0 1 (-1) 0 * QQ := by
    rw [hQQ, fromBlocks_multiply, fromBlocks_multiply]
    simp
  set M := QQ * D with hM
  have hMo : M * Mᵀ = 1 := by
    rw [hM, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D, hDo, Matrix.one_mul, hQQo]
  have hMJ : M * fromBlocks 0 1 (-1) 0 = fromBlocks 0 1 (-1) 0 * M := by
    rw [hM, Matrix.mul_assoc, hDJ, ← Matrix.mul_assoc, hQQJ, Matrix.mul_assoc]
  refine ⟨⟨reindex e e M, reindex_mem_orthogonalGroup hMo⟩,
    reindex_mul_complexStructureMatrix hMJ, ?_⟩
  -- the image of `x`
  have hDv : D *ᵥ (x ∘ e) = Sum.elim ρ 0 := by
    simp only [hu, hw] at hcu hsu
    rw [hD, fromBlocks_mulVec]
    ext (j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mulVec_diagonal,
      Function.comp_apply, Matrix.neg_mulVec, Pi.neg_apply, Pi.zero_apply]
    · linarith [hcu j]
    · linarith [hsu j]
  have hQv : (Q : Matrix (Fin n) (Fin n) ℝ) *ᵥ ρ =
      Pi.single (⟨0, by omega⟩ : Fin n) (Real.sqrt (∑ k, x k ^ 2)) := by
    rw [← hQ]
    ext j
    rw [linearSubstMap_apply]
    rfl
  have hMv : M *ᵥ (x ∘ e) = Sum.elim
      (Pi.single (⟨0, by omega⟩ : Fin n) (Real.sqrt (∑ k, x k ^ 2))) 0 := by
    rw [hM, ← mulVec_mulVec, hDv, hQQ, fromBlocks_mulVec]
    ext (j | j) <;> simp [Function.comp_def, ← hQv, mulVec, dotProduct]
  ext i
  obtain ⟨a, rfl⟩ := e.surjective i
  rw [linearSubstMap_apply, ← e.sum_comp]
  have hsum : ∑ b, orthogonalMatrix ⟨reindex e e M, reindex_mem_orthogonalGroup hMo⟩ (e a) (e b) *
      x (e b) = (M *ᵥ (x ∘ e)) a := by
    simp [orthogonalMatrix, mulVec, dotProduct]
  rw [hsum, hMv]
  rcases a with a | a
  · simp only [Sum.elim_inl]
    by_cases ha : a = ⟨0, by omega⟩
    · subst ha
      have : e (Sum.inl ⟨0, by omega⟩) = (⟨0, by omega⟩ : Fin (2 * n)) :=
        Fin.ext (val_finSumFinTwoMul_inl _)
      rw [this, Pi.single_eq_same, Pi.single_eq_same]
    · have : e (Sum.inl a) ≠ (⟨0, by omega⟩ : Fin (2 * n)) := fun h =>
        ha (Fin.ext (by have := congrArg Fin.val h; rwa [val_finSumFinTwoMul_inl] at this))
      rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne this]
  · have : e (Sum.inr a) ≠ (⟨0, by omega⟩ : Fin (2 * n)) := fun h => by
      have := congrArg Fin.val h
      rw [val_finSumFinTwoMul_inr] at this
      simp at this
      omega
    simp only [Sum.elim_inr, Pi.zero_apply]
    rw [Pi.single_eq_of_ne this]

/-- **The `U(n)`-invariant real polynomials** [BDS10, §3, p. 7], `n ≥ 1`: `p(Ax) = p(x)` for every
`A ∈ O(2n)` with `AJ = JA` iff `p` is a polynomial in `|x|²`. -/
theorem unitaryInvariant_iff (hn : 1 ≤ n) (p : MvPolynomial (Fin (2 * n)) ℝ) :
    (∀ A : Matrix.orthogonalGroup (Fin (2 * n)) ℝ,
        (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) * complexStructureMatrix n =
          complexStructureMatrix n * (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) →
        scalarLinearSubst (orthogonalMatrix A) p = p) ↔
      ∃ (N : ℕ) (c : ℕ → ℝ), p = ∑ j ∈ Finset.range N, C (c j) * scalarRadiusSq (2 * n) ^ j := by
  constructor
  · intro hp
    have hrad : ∀ x : Fin (2 * n) → ℝ,
        eval x p = eval (Pi.single (⟨0, by omega⟩ : Fin (2 * n)) (Real.sqrt (∑ k, x k ^ 2))) p :=
      fun x => by
        obtain ⟨A, hAJ, hAx⟩ := exists_unitary_linearSubstMap_eq_single hn x
        rw [← hAx, ← eval_scalarLinearSubst, hp A hAJ]
    exact exists_eq_sum_scalarRadiusSq_pow_of_eval_eq (by omega) fun {x y} hxy => by
      rw [hrad x, hrad y, hxy]
  · intro h A _
    exact (orthogonalInvariantPolynomial_iff (by omega) p).2 h A

end ClassicalAnalysis
