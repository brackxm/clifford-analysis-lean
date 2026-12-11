/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.DeltaMultiplication

/-!
# The components `−xⱼ/r²` of `x⁻¹` on the derivatives of `δ`

[Bra18, §9, pp. 37–38]: `x⁻¹ = −x/r²` has the components `(−xⱼ/r²)`, read as in the operator `dⱼ`
(`dCoordD`): `(−xⱼ/r²)T` is the class of `−xⱼB` over `r²B = T`. On `∂^{2ℓ}δ`, `∂^{2ℓ+1}δ` and
`∂ₖ∂^{2ℓ}δ` a member is written out, `x⁻¹∂ₖ∂^{2ℓ}δ` is given a member, and the operators `dⱼ` of
[Bra18, Definition 16] act on `∂ₖΔˡδ` as [Bra18, Example 25] states.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions ContDiff

namespace CliffordAnalysis

variable {m : ℕ}

private theorem two_mul_add_two_ne_zero (l : ℕ) : (2 * (l : ℂ) + 2) ≠ 0 := by
  have : (2 * (l : ℂ) + 2) = ((2 * l + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [this]; exact_mod_cast (by omega : 2 * l + 2 ≠ 0)

private theorem natCast_add_two_mul_add_two_ne_zero (l : ℕ) : ((m : ℂ) + 2 * l + 2) ≠ 0 := by
  have : ((m : ℂ) + 2 * l + 2) = ((m + 2 * l + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [this]; exact_mod_cast (by omega : m + 2 * l + 2 ≠ 0)

private theorem natCast_add_two_mul_ne_zero (hm : 0 < m) (l : ℕ) : ((m : ℂ) + 2 * l) ≠ 0 := by
  have : ((m : ℂ) + 2 * l) = ((m + 2 * l : ℕ) : ℂ) := by push_cast; ring
  rw [this]; exact_mod_cast (by omega : m + 2 * l ≠ 0)

/-- **`(−xⱼ/r²)∂^{2ℓ}δ ∋ (1/(2ℓ + m))∂ⱼ∂^{2ℓ}δ`** [Bra18, §9, p. 37], through
`r⁻²∂^{2ℓ}δ ∋ −∂^{2ℓ+2}δ/((2ℓ + 2)(2ℓ + m))`. -/
theorem neg_coordMulD_divNormSq_diracDeltaPow_even (hm : 0 < m) (j : Fin m) (l : ℕ) :
    ∃ B ∈ divNormSq (diracDeltaPow m (2 * l)),
      -coordMulD j B = (1 / ((m : ℂ) + 2 * l)) • coordDerivD j (diracDeltaPow m (2 * l)) := by
  have h1 := two_mul_add_two_ne_zero l
  have h2 := natCast_add_two_mul_ne_zero hm l
  refine ⟨-(1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l))) • diracDeltaPow m (2 * l + 2), ?_, ?_⟩
  · rw [mem_divNormSq, map_smul, normSqMulD_diracDeltaPow_even, smul_smul]
    rw [show -(1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l))) *
        -((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l)) = 1 by field_simp, one_smul]
  · rw [map_smul, show 2 * l + 2 = 2 * (l + 1) by ring, coordMulD_diracDeltaPow_two_mul,
      show 2 * (l + 1) - 2 = 2 * l by omega, smul_smul, ← neg_smul]
    congr 1; scalar_close

/-- **`xⱼ∂^{2ℓ+3}δ = −∂^{2ℓ+2}δeⱼ + (2ℓ + 2)∂ⱼ∂^{2ℓ+1}δ`** [Bra18, §9, p. 38]. -/
theorem coordMulD_diracDeltaPow_two_mul_add_three (j : Fin m) (l : ℕ) :
    coordMulD j (diracDeltaPow m (2 * l + 3)) =
      -rmulD (cliffordE j) (diracDeltaPow m (2 * l + 2)) +
        (2 * (l : ℂ) + 2) • coordDerivD j (diracDeltaPow m (2 * l + 1)) := by
  have h := coordMulD_diracDeltaPow_two_mul_add_one (m := m) j (l + 1)
  rw [show 2 * (l + 1) + 1 = 2 * l + 3 by ring, show 2 * (l + 1) = 2 * l + 2 by ring,
    show 2 * l + 2 - 1 = 2 * l + 1 by omega,
    (isScalarD_diracDeltaPow_two_mul_add_two l).lmulD_eq] at h
  rw [h]; push_cast; ring_nf

/-- **`(−xⱼ/r²)∂^{2ℓ+1}δ ∋ (1/(m + 2ℓ + 2))∂ⱼ∂^{2ℓ+1}δ − 1/((2ℓ + 2)(m + 2ℓ + 2)) ∂^{2ℓ+2}δeⱼ`**
[Bra18, §9, p. 38], through `−r⁻²∂^{2ℓ+1}δ ∋ ∂^{2ℓ+3}δ/((2ℓ + 2)(m + 2ℓ + 2))`. -/
theorem neg_coordMulD_divNormSq_diracDeltaPow_odd (j : Fin m) (l : ℕ) :
    ∃ B ∈ divNormSq (diracDeltaPow m (2 * l + 1)),
      -B = (1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) • diracDeltaPow m (2 * l + 3) ∧
      -coordMulD j B =
        (1 / ((m : ℂ) + 2 * l + 2)) • coordDerivD j (diracDeltaPow m (2 * l + 1)) -
          (1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) •
            rmulD (cliffordE j) (diracDeltaPow m (2 * l + 2)) := by
  have h1 := two_mul_add_two_ne_zero l
  have h2 := natCast_add_two_mul_add_two_ne_zero (m := m) l
  refine ⟨-(1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) • diracDeltaPow m (2 * l + 3), ?_,
    by rw [neg_smul, neg_neg], ?_⟩
  · rw [mem_divNormSq, map_smul, normSqMulD_diracDeltaPow_odd, smul_smul]
    rw [show -(1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) *
        -(((m : ℂ) + 2 * l + 2) * (2 * l + 2)) = 1 by field_simp, one_smul]
  · rw [map_smul, coordMulD_diracDeltaPow_two_mul_add_three, smul_add, smul_neg, smul_smul]
    match_scalars <;> scalar_close

/-- **`(−xⱼ/r²)∂ₖ∂^{2ℓ}δ ∋ (1/(m + 2ℓ + 2))∂ⱼ∂ₖ∂^{2ℓ}δ − δⱼₖ/((2ℓ + 2)(m + 2ℓ + 2)) ∂^{2ℓ+2}δ`**
[Bra18, §9, p. 38], through `r⁻²∂ₖ∂^{2ℓ}δ ∋ −∂ₖ∂^{2ℓ+2}δ/((2ℓ + 2)(m + 2ℓ + 2))`. -/
theorem neg_coordMulD_divNormSq_coordDerivD_diracDeltaPow (j k : Fin m) (l : ℕ) :
    -(1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) •
        coordDerivD k (diracDeltaPow m (2 * l + 2)) ∈
      divNormSq (coordDerivD k (diracDeltaPow m (2 * l))) ∧
      -coordMulD j (-(1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) •
        coordDerivD k (diracDeltaPow m (2 * l + 2))) =
        (1 / ((m : ℂ) + 2 * l + 2)) • coordDerivD j (coordDerivD k (diracDeltaPow m (2 * l))) -
          if j = k then (1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) •
            diracDeltaPow m (2 * l + 2) else 0 := by
  have h1 := two_mul_add_two_ne_zero l
  have h2 := natCast_add_two_mul_add_two_ne_zero (m := m) l
  refine ⟨?_, ?_⟩
  · rw [mem_divNormSq, map_smul, normSqMulD_coordDerivD_diracDeltaPow_even, smul_smul]
    rw [show -(1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) *
        -((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2)) = 1 by field_simp, one_smul]
  · have h := coordMulD_coordDerivD_diracDeltaPow_two_mul (m := m) j k (l + 1)
    rw [show 2 * (l + 1) = 2 * l + 2 by ring, show 2 * l + 2 - 2 = 2 * l by omega] at h
    rw [map_smul, h]
    split_ifs <;> simp only [smul_sub, sub_zero, smul_smul] <;>
      match_scalars <;> scalar_close

/-- **`x⁻¹∂ₖ∂^{2ℓ}δ ∋ (1/(m + 2ℓ + 2))∂ₖ∂^{2ℓ+1}δ − 1/((2ℓ + 2)(m + 2ℓ + 2)) ∂^{2ℓ+2}δeₖ`**
[Bra18, §9, p. 38]. -/
theorem quot_coordDerivD_diracDeltaPow_mem_divX (k : Fin m) (l : ℕ) :
    (1 / ((m : ℂ) + 2 * l + 2)) • coordDerivD k (diracDeltaPow m (2 * l + 1)) -
        (1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) •
          rmulD (cliffordE k) (diracDeltaPow m (2 * l + 2)) ∈
      divX (coordDerivD k (diracDeltaPow m (2 * l))) := by
  have hl := two_mul_add_two_ne_zero l
  have hm2 := natCast_add_two_mul_add_two_ne_zero (m := m) l
  have hS : IsScalarD (diracDeltaPow m (2 * l)) := isScalarD_diracDeltaPow_even l
  have h1 := lmulD_add_rmulD_diracD hS k
  rw [← diracDeltaPow_succ] at h1
  rw [mem_divX, map_sub, map_smul, map_smul, vecMulD_rmulD,
    vecMulD_coordDerivD_diracDeltaPow_odd, vecMulD_diracDeltaPow_even, map_smul,
    eq_sub_of_add_eq h1]
  match_scalars <;> scalar_close

/-- **`dⱼ∂ₖΔˡδ`** [Bra18, Example 25], `j ≠ k`: the class contains
`(−1)ˡ(1/(m + 2ℓ + 2))∂ₖ∂^{2ℓ+1}δeⱼ + (−1)^{ℓ+1}1/((2ℓ + 2)(m + 2ℓ + 2)) ∂^{2ℓ+2}δeₖeⱼ +
(−1)ˡ((m + 2ℓ + 3)/(m + 2ℓ + 2))∂ⱼ∂ₖ∂^{2ℓ}δ`; for `j = k` the middle term is replaced by
nothing and `∂ⱼ∂ₖ` by `∂ⱼ²`. -/
theorem mem_dCoordD_coordDerivD_lapD_iterate_deltaD (j k : Fin m) (l : ℕ) :
    ((-1 : ℂ) ^ l * (1 / ((m : ℂ) + 2 * l + 2))) •
          rmulD (cliffordE j) (coordDerivD k (diracDeltaPow m (2 * l + 1))) +
        (if j = k then 0 else ((-1 : ℂ) ^ (l + 1) *
          (1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2)))) •
            rmulD (cliffordE k * cliffordE j) (diracDeltaPow m (2 * l + 2))) +
        ((-1 : ℂ) ^ l * (((m : ℂ) + 2 * l + 3) / ((m : ℂ) + 2 * l + 2))) •
          coordDerivD j (coordDerivD k (diracDeltaPow m (2 * l))) ∈
      dCoordD j (coordDerivD k (lapD^[l] (deltaD m))) := by
  have hl := two_mul_add_two_ne_zero l
  have hm2 := natCast_add_two_mul_add_two_ne_zero (m := m) l
  have hD : lapD^[l] (deltaD m) = ((-1 : ℂ) ^ l) • diracDeltaPow m (2 * l) := by
    rw [diracDeltaPow_two_mul, smul_smul, ← mul_pow]; simp
  have hA := vecMulD_quot_coordDerivD_diracDeltaPow (m := m) k j l
  have hB := (neg_coordMulD_divNormSq_coordDerivD_diracDeltaPow (m := m) j k l)
  have hsc : IsScalarD (coordDerivD k (diracDeltaPow m (2 * l))) :=
    (isScalarD_diracDeltaPow_even l).coordDerivD k
  rw [← hsc.lmulD_eq] at hA
  have hA' : vecMulD (((-1 : ℂ) ^ l) • ((1 / ((m : ℂ) + 2 * l + 2)) • rmulD (cliffordE j)
        (coordDerivD k (diracDeltaPow m (2 * l + 1))) -
      (1 / ((2 * (l : ℂ) + 2) * (m + 2 * l + 2))) •
        rmulD (cliffordE k * cliffordE j) (diracDeltaPow m (2 * l + 2)))) =
      lmulD (cliffordE j) (coordDerivD k (lapD^[l] (deltaD m))) := by
    rw [map_smul, hA, hD, map_smul, map_smul]
  have hB' : normSqMulD (((-1 : ℂ) ^ l) • (-(1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) •
        coordDerivD k (diracDeltaPow m (2 * l + 2)))) = coordDerivD k (lapD^[l] (deltaD m)) := by
    rw [map_smul, hB.1, hD, map_smul]
  have h := mem_dCoordD hA' hB'
  convert h using 1
  have hx : coordMulD j (-(1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) •
      coordDerivD k (diracDeltaPow m (2 * l + 2))) =
      -((1 / ((m : ℂ) + 2 * l + 2)) • coordDerivD j (coordDerivD k (diracDeltaPow m (2 * l))) -
        if j = k then (1 / ((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2))) •
          diracDeltaPow m (2 * l + 2) else 0) := by
    rw [← hB.2, neg_neg]
  rw [map_smul, hx, hD, map_smul, map_smul]
  split_ifs with hjk
  · subst hjk
    simp only [cliffordE_mul_self, rmulD_neg, rmulD_one, add_zero]
    match_scalars <;> scalar_close
  · simp only [sub_zero]
    match_scalars <;> scalar_close

/-- **`dⱼ∂ₖδ`** [Bra18, Example 25], `ℓ = 0`: the class contains
`(1/(m + 2))∂ₖ∂δeⱼ − ½(1/(m + 2))∂²δeₖeⱼ + ((m + 3)/(m + 2))∂ⱼ∂ₖδ` (`j ≠ k`; for `j = k` without
the middle term), which equals `−(1/(m + 2))eⱼ∂ₖ∂δ + ½(1/(m + 2))∂²δeⱼeₖ +
((m + 1)/(m + 2))∂ⱼ∂ₖδ`. -/
theorem mem_dCoordD_coordDerivD_deltaD (j k : Fin m) :
    (1 / ((m : ℂ) + 2)) • rmulD (cliffordE j) (coordDerivD k (diracDeltaPow m 1)) -
        (if j = k then 0 else (1 / 2 * (1 / ((m : ℂ) + 2))) •
          rmulD (cliffordE k * cliffordE j) (diracDeltaPow m 2)) +
        (((m : ℂ) + 3) / ((m : ℂ) + 2)) • coordDerivD j (coordDerivD k (deltaD m)) ∈
      dCoordD j (coordDerivD k (deltaD m)) ∧
    (1 / ((m : ℂ) + 2)) • rmulD (cliffordE j) (coordDerivD k (diracDeltaPow m 1)) -
        (if j = k then 0 else (1 / 2 * (1 / ((m : ℂ) + 2))) •
          rmulD (cliffordE k * cliffordE j) (diracDeltaPow m 2)) +
        (((m : ℂ) + 3) / ((m : ℂ) + 2)) • coordDerivD j (coordDerivD k (deltaD m)) =
      -(1 / ((m : ℂ) + 2)) • lmulD (cliffordE j) (coordDerivD k (diracDeltaPow m 1)) +
        (if j = k then 0 else (1 / 2 * (1 / ((m : ℂ) + 2))) •
          rmulD (cliffordE j * cliffordE k) (diracDeltaPow m 2)) +
        (((m : ℂ) + 1) / ((m : ℂ) + 2)) • coordDerivD j (coordDerivD k (deltaD m)) := by
  have hm2 : ((m : ℂ) + 2) ≠ 0 := by
    have := natCast_add_two_mul_add_two_ne_zero (m := m) 0; simpa using this
  refine ⟨?_, ?_⟩
  · have h := mem_dCoordD_coordDerivD_lapD_iterate_deltaD (m := m) j k 0
    simp only [zero_add, pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero,
      diracDeltaPow_zero, pow_one, Function.iterate_zero, id] at h
    convert h using 1
    split_ifs <;> match_scalars <;> scalar_close
  · have hS : IsScalarD (coordDerivD k (deltaD m)) :=
      (isScalarD_diracDeltaPow_even (m := m) 0).coordDerivD k
    have h1 := lmulD_add_rmulD_diracD hS j
    rw [diracD_coordDerivD, ← diracDeltaPow_zero, ← diracDeltaPow_succ] at h1
    simp only [zero_add, diracDeltaPow_zero] at h1
    rw [eq_sub_of_add_eq h1]
    split_ifs with hjk
    · simp only [sub_zero, add_zero]
      match_scalars <;> scalar_close
    · have hkj : cliffordE k * cliffordE j = -(cliffordE j * cliffordE k) := by
        have := cliffordE_anticomm (m := m) k j
        simp only [Ne.symm hjk, ↓reduceIte] at this
        exact eq_neg_of_add_eq_zero_left this
      simp only [hkj, rmulD_neg]
      match_scalars <;> scalar_close

end CliffordAnalysis
