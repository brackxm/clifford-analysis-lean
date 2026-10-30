/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.DimensionalReduction
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# `Cl_{0,6} ≅ ℝ(8)`, `Cl_{0,8} ≅ ℝ(16)` and `Cl_{0,8+n} ≅ Cl_{0,n} ⊗ ℝ(16)`

[DSS92, I.2.4, p. 81]: in the table of the real Clifford algebras, `R_{0,6} ≅ ℝ(8)` and
`R_{0,8} ≅ ℝ(16)` (`cliffordSixEquiv`, `cliffordEightMatrixEquiv`), and the periodicity theorem in
the source's form `R_{0,q+8} ≅ R_{0,q} ⊗ ℝ(16)` (`cliffordPeriodicityMatrixEquiv`).

The generators are Kronecker products of the real `2 × 2` matrices `X = [[0, 1], [1, 0]]`,
`Z = [[1, 0], [0, −1]]` and `J = [[0, 1], [−1, 0]]`, which pairwise anticommute, `X² = Z² = 1`,
`J² = −1`: a Kronecker word squares to `−1` when it has an odd number of `J`s, and two words
anticommute when they differ, both non-trivially, in an odd number of places. For `ℝ(8)` the six
words `11J`, `1JX`, `XJZ`, `ZJZ`, `J1Z`, `JXX`, for `ℝ(16)` the eight words `111J`, `11JX`, `1XJZ`,
`1ZJZ`, `1J1Z`, `1JXX`, `XJZX`, `ZJZX`. Anticommuting generators of square `−1` define an algebra
map (`linearCombination_mul_self_of_anticommute`), injective since `Cl_{0,6}` and `Cl_{0,8}` are
simple (`isSimpleRing_of_even`), hence bijective by dimension. The source reads the table off the
reduction theorem and the tensor identities `ℝ(2) ⊗ ℍ ≅ ℍ(2)`, `ℍ ⊗ ℍ ≅ ℝ(4)`; the matrices here
are a direct substitute, not that derivation.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra TensorProduct Matrix Kronecker

namespace CliffordAnalysis

/-- **Anticommuting generators of square `−1`.** If `gᵢ² = −1` and `gᵢ gⱼ = −gⱼ gᵢ` for `i ≠ j`,
then `(∑ vᵢ gᵢ)² = −|v|²`, so `eᵢ ↦ gᵢ` extends to `Cl_{0,m}`. -/
theorem linearCombination_mul_self_of_anticommute {A : Type*} [Ring A] [Algebra ℝ A] {m : ℕ}
    (g : Fin m → A) (hsq : ∀ i, g i * g i = -1) (hanti : ∀ i j, i ≠ j → g i * g j = -(g j * g i))
    (v : Fin m → ℝ) :
    Fintype.linearCombination ℝ g v * Fintype.linearCombination ℝ g v =
      algebraMap ℝ A (euclideanQuadraticForm m v) := by
  classical
  have hpair : ∀ i j, g i * g j + g j * g i = if i = j then (-2 : A) else 0 := by
    intro i j
    split_ifs with h
    · subst h; rw [hsq]; norm_num
    · rw [hanti i j h, neg_add_cancel]
  have e1 : Fintype.linearCombination ℝ g v * Fintype.linearCombination ℝ g v =
      ∑ i, ∑ j, (v i * v j) • (g i * g j) := by
    simp only [Fintype.linearCombination_apply, Finset.sum_mul_sum, smul_mul_smul_comm]
  have e2 : (∑ i, ∑ j, (v i * v j) • (g i * g j)) = ∑ i, ∑ j, (v i * v j) • (g j * g i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (v j)]
  have e3 : (∑ i, ∑ j, (v i * v j) • (g i * g j)) + ∑ i, ∑ j, (v i * v j) • (g j * g i) =
      ∑ i, (v i * v i) • (-2 : A) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← smul_add, hpair, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have e4 : (2 : ℝ) • algebraMap ℝ A (euclideanQuadraticForm m v) =
      ∑ i, (v i * v i) • (-2 : A) := by
    rw [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.algebraMap_eq_smul_one, smul_smul, smul_eq_mul,
      show (-2 : A) = (-2 : ℝ) • (1 : A) by
        rw [← Algebra.algebraMap_eq_smul_one, map_neg, map_ofNat], smul_smul]
    congr 1
    ring
  refine smul_right_injective A (two_ne_zero : (2 : ℝ) ≠ 0) ?_
  simp only
  rw [e4, ← e3, ← e2, two_smul, e1]

section Table

variable {R : Type*} [CommRing R]

/-- `X = [[0, 1], [1, 0]]`. -/
def pauliX : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, 0]

/-- `Z = [[1, 0], [0, −1]]`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, -1]

/-- `J = [[0, 1], [−1, 0]]`. -/
def pauliJ : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]

private theorem fin_two_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α} (h00 : A 0 0 = B 0 0)
    (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

theorem pauliX_mul_self : pauliX * pauliX = (1 : Matrix (Fin 2) (Fin 2) R) := by
  apply fin_two_ext <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_mul_self : pauliZ * pauliZ = (1 : Matrix (Fin 2) (Fin 2) R) := by
  apply fin_two_ext <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliJ_mul_self : pauliJ * pauliJ = (-1 : Matrix (Fin 2) (Fin 2) R) := by
  apply fin_two_ext <;> simp [pauliJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliX_mul_pauliZ : pauliX * pauliZ = (-pauliJ : Matrix (Fin 2) (Fin 2) R) := by
  apply fin_two_ext <;> simp [pauliX, pauliZ, pauliJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_mul_pauliX : pauliZ * pauliX = (pauliJ : Matrix (Fin 2) (Fin 2) R) := by
  apply fin_two_ext <;> simp [pauliX, pauliZ, pauliJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliX_mul_pauliJ : pauliX * pauliJ = (-pauliZ : Matrix (Fin 2) (Fin 2) R) := by
  apply fin_two_ext <;> simp [pauliX, pauliZ, pauliJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliJ_mul_pauliX : pauliJ * pauliX = (pauliZ : Matrix (Fin 2) (Fin 2) R) := by
  apply fin_two_ext <;> simp [pauliX, pauliZ, pauliJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_mul_pauliJ : pauliZ * pauliJ = (pauliX : Matrix (Fin 2) (Fin 2) R) := by
  apply fin_two_ext <;> simp [pauliX, pauliZ, pauliJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliJ_mul_pauliZ : pauliJ * pauliZ = (-pauliX : Matrix (Fin 2) (Fin 2) R) := by
  apply fin_two_ext <;> simp [pauliX, pauliZ, pauliJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem neg_kronecker {l m l' m' : Type*} (A : Matrix l m R) (B : Matrix l' m' R) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [kroneckerMap_apply]

theorem kronecker_neg {l m l' m' : Type*} (A : Matrix l m R) (B : Matrix l' m' R) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [kroneckerMap_apply]

end Table

/-- The six generators of `ℝ(8)`: `11J`, `1JX`, `XJZ`, `ZJZ`, `J1Z`, `JXX`. -/
def realEightGen : Fin 6 → Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ :=
  ![1 ⊗ₖ (1 ⊗ₖ pauliJ), 1 ⊗ₖ (pauliJ ⊗ₖ pauliX), pauliX ⊗ₖ (pauliJ ⊗ₖ pauliZ),
    pauliZ ⊗ₖ (pauliJ ⊗ₖ pauliZ), pauliJ ⊗ₖ (1 ⊗ₖ pauliZ), pauliJ ⊗ₖ (pauliX ⊗ₖ pauliX)]

/-- The eight generators of `ℝ(16)`: `111J`, `11JX`, `1XJZ`, `1ZJZ`, `1J1Z`, `1JXX`, `XJZX`,
`ZJZX`. -/
def realSixteenGen :
    Fin 8 → Matrix (Fin 2 × Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℝ :=
  ![1 ⊗ₖ (1 ⊗ₖ (1 ⊗ₖ pauliJ)), 1 ⊗ₖ (1 ⊗ₖ (pauliJ ⊗ₖ pauliX)),
    1 ⊗ₖ (pauliX ⊗ₖ (pauliJ ⊗ₖ pauliZ)), 1 ⊗ₖ (pauliZ ⊗ₖ (pauliJ ⊗ₖ pauliZ)),
    1 ⊗ₖ (pauliJ ⊗ₖ (1 ⊗ₖ pauliZ)), 1 ⊗ₖ (pauliJ ⊗ₖ (pauliX ⊗ₖ pauliX)),
    pauliX ⊗ₖ (pauliJ ⊗ₖ (pauliZ ⊗ₖ pauliX)), pauliZ ⊗ₖ (pauliJ ⊗ₖ (pauliZ ⊗ₖ pauliX))]

theorem realEightGen_mul_self (i : Fin 6) : realEightGen i * realEightGen i = -1 := by
  fin_cases i <;>
    simp [realEightGen, ← mul_kronecker_mul, pauliX_mul_self, pauliZ_mul_self, pauliJ_mul_self,
      neg_kronecker, kronecker_neg]

theorem realEightGen_anticommute (i j : Fin 6) (h : i ≠ j) :
    realEightGen i * realEightGen j = -(realEightGen j * realEightGen i) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
    simp [realEightGen, ← mul_kronecker_mul, pauliX_mul_self, pauliZ_mul_self, pauliJ_mul_self,
      pauliX_mul_pauliZ, pauliZ_mul_pauliX, pauliX_mul_pauliJ, pauliJ_mul_pauliX, pauliZ_mul_pauliJ,
      pauliJ_mul_pauliZ, neg_kronecker, kronecker_neg]

theorem realSixteenGen_mul_self (i : Fin 8) : realSixteenGen i * realSixteenGen i = -1 := by
  fin_cases i <;>
    simp [realSixteenGen, ← mul_kronecker_mul, pauliX_mul_self, pauliZ_mul_self, pauliJ_mul_self,
      neg_kronecker, kronecker_neg]

theorem realSixteenGen_anticommute (i j : Fin 8) (h : i ≠ j) :
    realSixteenGen i * realSixteenGen j = -(realSixteenGen j * realSixteenGen i) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
    simp [realSixteenGen, ← mul_kronecker_mul, pauliX_mul_self, pauliZ_mul_self, pauliJ_mul_self,
      pauliX_mul_pauliZ, pauliZ_mul_pauliX, pauliX_mul_pauliJ, pauliJ_mul_pauliX, pauliZ_mul_pauliJ,
      pauliJ_mul_pauliZ, neg_kronecker, kronecker_neg]

/-- `Cl_{0,6} → ℝ(8)`, `eᵢ ↦` the `i`th word of `realEightGen`. -/
def cliffordSixHom :
    EuclideanCliffordAlgebra 6 →ₐ[ℝ] Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ :=
  CliffordAlgebra.lift _ ⟨Fintype.linearCombination ℝ realEightGen,
    linearCombination_mul_self_of_anticommute _ realEightGen_mul_self realEightGen_anticommute⟩

theorem cliffordSixHom_ι (v : Fin 6 → ℝ) :
    cliffordSixHom (ι (euclideanQuadraticForm 6) v) = ∑ i, v i • realEightGen i := by
  rw [cliffordSixHom, CliffordAlgebra.lift_ι_apply]
  exact Fintype.linearCombination_apply ℝ _ _

/-- The map is injective, `Cl_{0,6}` being simple, hence bijective, both sides of dimension `64`. -/
theorem cliffordSixHom_bijective : Function.Bijective cliffordSixHom := by
  have := isSimpleRing_of_even (n := 6) (by decide)
  have hinj : Function.Injective cliffordSixHom := RingHom.injective cliffordSixHom.toRingHom
  refine ⟨hinj, ?_⟩
  have hd : Module.finrank ℝ (EuclideanCliffordAlgebra 6) =
      Module.finrank ℝ (Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ) := by
    rw [finrank_euclideanCliffordAlgebra, Module.finrank_matrix]
    simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := cliffordSixHom.toLinearMap)).mp hinj

/-- **`Cl_{0,6} ≅ ℝ(8)`** [DSS92, I.2.4, p. 81]. -/
def cliffordSixEquiv :
    EuclideanCliffordAlgebra 6 ≃ₐ[ℝ] Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ :=
  AlgEquiv.ofBijective cliffordSixHom cliffordSixHom_bijective

/-- `Cl_{0,8} → ℝ(16)`, `eᵢ ↦` the `i`th word of `realSixteenGen`. -/
def cliffordEightHom : EuclideanCliffordAlgebra 8 →ₐ[ℝ]
    Matrix (Fin 2 × Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℝ :=
  CliffordAlgebra.lift _ ⟨Fintype.linearCombination ℝ realSixteenGen,
    linearCombination_mul_self_of_anticommute _ realSixteenGen_mul_self realSixteenGen_anticommute⟩

theorem cliffordEightHom_ι (v : Fin 8 → ℝ) :
    cliffordEightHom (ι (euclideanQuadraticForm 8) v) = ∑ i, v i • realSixteenGen i := by
  rw [cliffordEightHom, CliffordAlgebra.lift_ι_apply]
  exact Fintype.linearCombination_apply ℝ _ _

/-- The map is injective, `Cl_{0,8}` being simple, hence bijective, both sides of dimension
`256`. -/
theorem cliffordEightHom_bijective : Function.Bijective cliffordEightHom := by
  have := isSimpleRing_of_even (n := 8) (by decide)
  have hinj : Function.Injective cliffordEightHom := RingHom.injective cliffordEightHom.toRingHom
  refine ⟨hinj, ?_⟩
  have hd : Module.finrank ℝ (EuclideanCliffordAlgebra 8) =
      Module.finrank ℝ
        (Matrix (Fin 2 × Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℝ) := by
    rw [finrank_euclideanCliffordAlgebra, Module.finrank_matrix]
    simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := cliffordEightHom.toLinearMap)).mp hinj

/-- **`Cl_{0,8} ≅ ℝ(16)`** [DSS92, I.2.4, p. 81]. -/
def cliffordEightMatrixEquiv : EuclideanCliffordAlgebra 8 ≃ₐ[ℝ]
    Matrix (Fin 2 × Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℝ :=
  AlgEquiv.ofBijective cliffordEightHom cliffordEightHom_bijective

/-- **The periodicity theorem** [DSS92, I.2.4.1, p. 80], `Cl_{0,8+n} ≅ Cl_{0,n} ⊗ ℝ(16)`. -/
def cliffordPeriodicityMatrixEquiv (n : ℕ) : EuclideanCliffordAlgebra (8 + n) ≃ₐ[ℝ]
    EuclideanCliffordAlgebra n ⊗[ℝ]
      Matrix (Fin 2 × Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℝ :=
  (cliffordPeriodicityEquiv n).trans <|
    (Algebra.TensorProduct.congr cliffordEightMatrixEquiv AlgEquiv.refl).trans <|
      Algebra.TensorProduct.comm ℝ _ _

end CliffordAnalysis
