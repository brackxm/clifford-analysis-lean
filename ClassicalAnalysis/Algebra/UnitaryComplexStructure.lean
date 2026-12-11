/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.ComplexStructure

/-!
# The rotations commuting with a complex structure

[BBDeSESS07, §1]: for a real `J` with `J² = −1` on `ℝ^{2m} = ℝ^m × ℝ^m`, the eigenspaces
`W⁺ = ker (J_ℂ + i)` and `W⁻ = ker (J_ℂ − i)` of `ℂ^{2m}` (`complexStructureSpace J (∓i)`) are
kept by a real `G` exactly when `GJ = JG` (`mulVec_mem_complexStructureSpace_iff`): the two
eigenspaces span `ℂ^{2m}` (`complexStructureSpace_sup`), so `G_ℂ J_ℂ = J_ℂ G_ℂ` on each gives it
everywhere. The rotations commuting with `J` form a subgroup `SO_J(2m)` of `SO(2m)`
(`specialOrthogonalJ`), which keeps the Hermitean product `(Z, U) = B_ℂ(Z̄, U)`, `B = −∑ vₚ wₚ`
(`hermForm`, `hermForm_mulVec`).

For the standard structure `J₀ (x, y) = (y, −x)` a matrix commutes with `J₀` exactly when it has the
block form `[[B, C], [−C, B]]` (`commute_standardComplexStructure_iff`), and `A ↦ B + iC`
(`realBlockToComplex`) is multiplicative on these, with inverse the realification `U ↦ [[Re U,
Im U], [−Im U, Re U]]` (`complexToRealBlock`). Conjugating by `Q ⊗ 1`, `Q = [[1, i], [1, −i]]`,
diagonalizes `A_ℂ` into `B − iC` and `B + iC` (`kron_mul_complexify_eq`), so
`det A = |det(B + iC)|²` (`det_eq_normSq`); hence the realification of a unitary matrix has
determinant `1`, and `A ↦ B + iC` is an isomorphism `SO_J(2m) ≅ U(m)`
(`specialOrthogonalJEquivUnitary`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace ClassicalAnalysis

variable {m : ℕ}

local notation "𝕍" => Fin 2 × Fin m → ℂ

/-! ### `W^±` and the maps that keep them -/

/-- **The isotropic subspaces are kept exactly by the maps commuting with `J`**: a real `G` maps
`W⁺ = ker (J_ℂ + i)` and `W⁻ = ker (J_ℂ − i)` into themselves iff `GJ = JG`. -/
theorem mulVec_mem_complexStructureSpace_iff {J G : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hJ : J * J = -1) :
    ((∀ v ∈ complexStructureSpace J (-Complex.I),
        complexify G *ᵥ v ∈ complexStructureSpace J (-Complex.I)) ∧
      ∀ v ∈ complexStructureSpace J Complex.I,
        complexify G *ᵥ v ∈ complexStructureSpace J Complex.I) ↔ G * J = J * G := by
  constructor
  · rintro ⟨hp, hm⟩
    apply complexify_injective
    have key : ∀ v : 𝕍, complexify (G * J) *ᵥ v = complexify (J * G) *ᵥ v := by
      intro v
      have hv : v ∈ complexStructureSpace J Complex.I ⊔ complexStructureSpace J (-Complex.I) := by
        rw [complexStructureSpace_sup hJ]; trivial
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
      have ha' := mem_complexStructureSpace.mp (hm a ha)
      have hb' := mem_complexStructureSpace.mp (hp b hb)
      rw [mem_complexStructureSpace] at ha hb
      simp only [complexify_mul, ← mulVec_mulVec, mulVec_add, ha, hb, ha', hb', mulVec_smul]
    exact Matrix.toLin'.injective (LinearMap.ext key)
  · intro h
    have hc : complexify G * complexify J = complexify J * complexify G := by
      rw [← complexify_mul, h, complexify_mul]
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩ <;>
    · rw [mem_complexStructureSpace] at hv ⊢
      rw [mulVec_mulVec, ← hc, ← mulVec_mulVec, hv, mulVec_smul]

/-! ### `SO_J(2m)` -/

/-- **`SO_J(2m)`**: the rotations commuting with `J`. -/
def specialOrthogonalJ (J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) :
    Subgroup (specialOrthogonalGroup (Fin 2 × Fin m) ℝ) where
  carrier := {A | A.1 * J = J * A.1}
  mul_mem' {A B} hA hB := by
    change A.1 * B.1 * J = J * (A.1 * B.1)
    rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  one_mem' := by
    change (1 : Matrix _ _ ℝ) * J = J * 1
    rw [Matrix.one_mul, Matrix.mul_one]
  inv_mem' {A} hA := by
    change (A⁻¹ : specialOrthogonalGroup _ ℝ).1 * J = J * (A⁻¹ : specialOrthogonalGroup _ ℝ).1
    change star A.1 * J = J * star A.1
    have h1 : star A.1 * A = 1 := (mem_unitaryGroup_iff'.mp A.2.1)
    have h2 : A.1 * star A.1 = 1 := (mem_unitaryGroup_iff.mp A.2.1)
    calc star A.1 * J = star A.1 * (J * (A.1 * star A.1)) := by rw [h2, Matrix.mul_one]
      _ = star A.1 * (A.1 * J) * star A.1 := by
          rw [show A.1 * J = J * A.1 from hA]; simp only [Matrix.mul_assoc]
      _ = J * star A.1 := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem mem_specialOrthogonalJ {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    {A : specialOrthogonalGroup (Fin 2 × Fin m) ℝ} :
    A ∈ specialOrthogonalJ J ↔ A.1 * J = J * A.1 := Iff.rfl

/-- An orthogonal complex structure is a rotation. -/
theorem mem_specialOrthogonalGroup_of_complexStructure {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hJ : J * J = -1) (hJo : Jᵀ * J = 1) : J ∈ specialOrthogonalGroup (Fin 2 × Fin m) ℝ :=
  mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' _ _).mpr hJo,
    det_eq_one_of_complexStructure hJ hJo⟩

/-- `J ∈ SO_J(2m)`. -/
theorem complexStructure_mem_specialOrthogonalJ {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hJ : J * J = -1) (hJo : Jᵀ * J = 1) :
    (⟨J, mem_specialOrthogonalGroup_of_complexStructure hJ hJo⟩ :
      specialOrthogonalGroup (Fin 2 × Fin m) ℝ) ∈ specialOrthogonalJ J :=
  (mem_specialOrthogonalJ (J := J)).mpr rfl

/-! ### The Hermitean product -/

/-- **The Hermitean product** `(Z, U) = B_ℂ(Z̄, U)` with `B(v, w) = −∑ vₚ wₚ`, the bilinear form for
which the basis is orthonormal with `B(eₐ, eₐ) = −1`. -/
def hermForm (Z U : 𝕍) : ℂ := -∑ p, star (Z p) * U p

/-- **Real orthogonal maps keep the Hermitean product**, in particular those of `SO_J(2m)`. -/
theorem hermForm_mulVec {A : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hA : A ∈ orthogonalGroup (Fin 2 × Fin m) ℝ) (Z U : 𝕍) :
    hermForm (complexify A *ᵥ Z) (complexify A *ᵥ U) = hermForm Z U := by
  have h := dotProduct_complexify_mulVec ((mem_orthogonalGroup_iff' _ _).mp hA) (star Z) U
  rw [complexify_mulVec_star] at h
  simp only [hermForm, dotProduct, Pi.star_apply] at h ⊢
  rw [h]

/-! ### `SO_J(2m) ≅ U(m)` for the standard structure -/

/-- **The matrices commuting with `J₀`** are the block matrices `[[B, C], [−C, B]]`. -/
theorem commute_standardComplexStructure_iff (A : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) :
    A * standardComplexStructure m = standardComplexStructure m * A ↔
      ∀ j k, A (1, j) (1, k) = A (0, j) (0, k) ∧ A (1, j) (0, k) = -A (0, j) (1, k) := by
  have hR : ∀ (a : Fin 2) (j : Fin m) (k : Fin m),
      (A * standardComplexStructure m) (a, j) (0, k) = -A (a, j) (1, k) ∧
        (A * standardComplexStructure m) (a, j) (1, k) = A (a, j) (0, k) := by
    intro a j k
    constructor <;>
      simp [Matrix.mul_apply, standardComplexStructure, Fintype.sum_prod_type]
  have hL : ∀ (j : Fin m) (b : Fin 2) (k : Fin m),
      (standardComplexStructure m * A) (0, j) (b, k) = A (1, j) (b, k) ∧
        (standardComplexStructure m * A) (1, j) (b, k) = -A (0, j) (b, k) := by
    intro j b k
    constructor <;>
      simp [Matrix.mul_apply, standardComplexStructure, Fintype.sum_prod_type]
  constructor
  · intro h j k
    have h1 := congrFun (congrFun h (0, j)) (1, k)
    have h2 := congrFun (congrFun h (0, j)) (0, k)
    rw [(hR 0 j k).2, (hL j 1 k).1] at h1
    rw [(hR 0 j k).1, (hL j 0 k).1] at h2
    exact ⟨h1.symm, by linarith⟩
  · intro h
    ext ⟨a, j⟩ ⟨b, k⟩
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
    · rw [(hR 0 j k).1, (hL j 0 k).1, (h j k).2]
    · rw [(hR 0 j k).2, (hL j 1 k).1, (h j k).1]
    · rw [(hR 1 j k).1, (hL j 0 k).2, (h j k).1]
    · rw [(hR 1 j k).2, (hL j 1 k).2, (h j k).2]

/-- `A ↦ B + iC` for `A = [[B, C], [−C, B]]`. -/
def realBlockToComplex (A : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j k => (A (0, j) (0, k) : ℂ) + Complex.I * A (0, j) (1, k)

/-- The realification `U ↦ [[Re U, Im U], [−Im U, Re U]]`. -/
def complexToRealBlock (U : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ :=
  fun p q => if p.1 = q.1 then (U p.2 q.2).re else if p.1 = 0 then (U p.2 q.2).im
    else -(U p.2 q.2).im

private theorem complexToRealBlock_apply (U : Matrix (Fin m) (Fin m) ℂ) (j k : Fin m) :
    complexToRealBlock U (0, j) (0, k) = (U j k).re ∧ complexToRealBlock U (0, j) (1, k) = (U j k).im ∧
      complexToRealBlock U (1, j) (0, k) = -(U j k).im ∧
        complexToRealBlock U (1, j) (1, k) = (U j k).re := by
  simp [complexToRealBlock]

theorem complexToRealBlock_commute (U : Matrix (Fin m) (Fin m) ℂ) :
    complexToRealBlock U * standardComplexStructure m =
      standardComplexStructure m * complexToRealBlock U := by
  rw [commute_standardComplexStructure_iff]
  intro j k
  simp [complexToRealBlock]

theorem realBlockToComplex_complexToRealBlock (U : Matrix (Fin m) (Fin m) ℂ) :
    realBlockToComplex (complexToRealBlock U) = U := by
  ext j k
  simp [realBlockToComplex, complexToRealBlock, Complex.ext_iff]

theorem complexToRealBlock_realBlockToComplex {A : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hA : A * standardComplexStructure m = standardComplexStructure m * A) :
    complexToRealBlock (realBlockToComplex A) = A := by
  rw [commute_standardComplexStructure_iff] at hA
  ext ⟨a, j⟩ ⟨b, k⟩
  rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
    simp [complexToRealBlock, realBlockToComplex, (hA j k).1, (hA j k).2]

theorem realBlockToComplex_mul {A A' : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hA' : A' * standardComplexStructure m = standardComplexStructure m * A') :
    realBlockToComplex (A * A') = realBlockToComplex A * realBlockToComplex A' := by
  rw [commute_standardComplexStructure_iff] at hA'
  ext j k
  simp only [realBlockToComplex, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, (hA' _ k).1, (hA' _ k).2, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_neg, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  linear_combination (-(A (0, j) (1, l) * A' (0, l) (1, k)) : ℂ) * Complex.I_mul_I

private theorem realBlockToComplex_one :
    realBlockToComplex (1 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) = 1 := by
  ext j k
  by_cases h : j = k <;> simp [realBlockToComplex, Matrix.one_apply, h]

private theorem realBlockToComplex_transpose {A : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hA : A * standardComplexStructure m = standardComplexStructure m * A) :
    realBlockToComplex Aᵀ = star (realBlockToComplex A) := by
  rw [commute_standardComplexStructure_iff] at hA
  ext j k
  simp [realBlockToComplex, (hA k j).2]

/-- `Q ⊗ 1` with `Q = [[1, i], [1, −i]]`, whose rows are eigenvectors of `[[0, 1], [−1, 0]]`. -/
private def wittChange (m : ℕ) : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ :=
  Matrix.kroneckerMap (· * ·) !![1, Complex.I; 1, -Complex.I] (1 : Matrix (Fin m) (Fin m) ℂ)

/-- The block diagonal matrix with blocks `B − iC`, `B + iC`. -/
private def wittDiag (A : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ :=
  fun p q => if p.1 = q.1 then
    (if p.1 = 0 then starRingEnd ℂ (realBlockToComplex A p.2 q.2) else realBlockToComplex A p.2 q.2)
    else 0

/-- **`Q ⊗ 1` diagonalizes `A_ℂ`** for `A` commuting with `J₀`. -/
private theorem kron_mul_complexify_eq {A : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hA : A * standardComplexStructure m = standardComplexStructure m * A) :
    wittChange m * complexify A = wittDiag A * wittChange m := by
  rw [commute_standardComplexStructure_iff] at hA
  ext ⟨a, j⟩ ⟨b, k⟩
  rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
    simp [wittChange, wittDiag, realBlockToComplex, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.kroneckerMap_apply, Matrix.one_apply, (hA j k).1, (hA j k).2] <;>
    ring_nf <;> simp [Complex.I_sq]

private theorem det_wittChange : (wittChange m).det = (-2 * Complex.I) ^ m := by
  rw [wittChange, Matrix.det_kronecker, Matrix.det_fin_two_of, Matrix.det_one, one_pow, mul_one,
    Fintype.card_fin]
  ring

private theorem det_wittDiag (A : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) :
    (wittDiag A).det = starRingEnd ℂ (realBlockToComplex A).det * (realBlockToComplex A).det := by
  have h : wittDiag A = Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)
      (Matrix.blockDiagonal fun a : Fin 2 =>
        if a = 0 then (starRingEnd ℂ).mapMatrix (realBlockToComplex A) else realBlockToComplex A) := by
    ext ⟨a, j⟩ ⟨b, k⟩
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
      simp [wittDiag, Matrix.blockDiagonal_apply]
  rw [h, Matrix.det_reindex_self, Matrix.det_blockDiagonal, Fin.prod_univ_two]
  simp [RingHom.map_det]

/-- **`det A = |det(B + iC)|²`** for `A = [[B, C], [−C, B]]`. -/
theorem det_eq_normSq {A : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hA : A * standardComplexStructure m = standardComplexStructure m * A) :
    A.det = Complex.normSq (realBlockToComplex A).det := by
  have h := congrArg Matrix.det (kron_mul_complexify_eq hA)
  rw [Matrix.det_mul, Matrix.det_mul, det_wittDiag, mul_comm (wittChange m).det] at h
  have hne : (wittChange m).det ≠ 0 := by
    rw [det_wittChange]; exact pow_ne_zero _ (by simp [Complex.I_ne_zero])
  have h2 := mul_right_cancel₀ hne h
  have h3 : (complexify A).det = (A.det : ℂ) := (RingHom.map_det Complex.ofRealHom A).symm
  have h4 : ((A.det : ℝ) : ℂ) = ((Complex.normSq (realBlockToComplex A).det : ℝ) : ℂ) := by
    rw [← h3, h2, Complex.normSq_eq_conj_mul_self]
  exact_mod_cast h4

theorem complexToRealBlock_mem_specialOrthogonalGroup {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ unitaryGroup (Fin m) ℂ) :
    complexToRealBlock U ∈ specialOrthogonalGroup (Fin 2 × Fin m) ℝ := by
  have hc := complexToRealBlock_commute U
  have hT : (complexToRealBlock U)ᵀ = complexToRealBlock (star U) := by
    have hcT : (complexToRealBlock U)ᵀ * standardComplexStructure m =
        standardComplexStructure m * (complexToRealBlock U)ᵀ := by
      rw [commute_standardComplexStructure_iff]
      intro j k; simp [complexToRealBlock]
    rw [← complexToRealBlock_realBlockToComplex hcT, realBlockToComplex_transpose hc,
      realBlockToComplex_complexToRealBlock]
  refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' _ _).mpr ?_, ?_⟩
  · have := complexToRealBlock_realBlockToComplex
      (Commute.mul_left (a := (complexToRealBlock U)ᵀ) (b := complexToRealBlock U)
        (c := standardComplexStructure m) ?_ hc).eq
    · rw [← this, realBlockToComplex_mul hc, hT, realBlockToComplex_complexToRealBlock,
        realBlockToComplex_complexToRealBlock, mem_unitaryGroup_iff'.mp hU]
      ext ⟨a, j⟩ ⟨b, k⟩
      rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
        simp [complexToRealBlock, Matrix.one_apply, apply_ite]
    · rw [hT]; exact (complexToRealBlock_commute (star U))
  · rw [det_eq_normSq hc, realBlockToComplex_complexToRealBlock]
    have h := det_of_mem_unitary hU
    rw [Unitary.mem_iff] at h
    have := congrArg Complex.re h.1
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.one_re] at this
    rw [Complex.normSq_apply]; linarith

theorem realBlockToComplex_mem_unitaryGroup {A : specialOrthogonalGroup (Fin 2 × Fin m) ℝ}
    (hA : A ∈ specialOrthogonalJ (standardComplexStructure m)) :
    realBlockToComplex A.1 ∈ unitaryGroup (Fin m) ℂ := by
  have hT : A.1ᵀ * standardComplexStructure m =
      standardComplexStructure m * A.1ᵀ := by
    have hinv := (specialOrthogonalJ (standardComplexStructure m)).inv_mem hA
    exact hinv
  rw [mem_unitaryGroup_iff, ← realBlockToComplex_transpose hA, ← realBlockToComplex_mul hT]
  rw [show A.1 * A.1ᵀ = 1 from mem_unitaryGroup_iff.mp A.2.1,
    realBlockToComplex_one]

/-- **`SO_J(2m) ≅ U(m)`** for the standard structure, `A = [[B, C], [−C, B]] ↦ B + iC`. -/
def specialOrthogonalJEquivUnitary :
    specialOrthogonalJ (standardComplexStructure m) ≃* unitaryGroup (Fin m) ℂ where
  toFun A := ⟨realBlockToComplex A.1, realBlockToComplex_mem_unitaryGroup A.2⟩
  invFun U := ⟨⟨complexToRealBlock U.1, complexToRealBlock_mem_specialOrthogonalGroup U.2⟩,
    mem_specialOrthogonalJ.mpr (complexToRealBlock_commute U.1)⟩
  left_inv A := Subtype.ext (Subtype.ext (complexToRealBlock_realBlockToComplex A.2))
  right_inv U := Subtype.ext (realBlockToComplex_complexToRealBlock U.1)
  map_mul' _ B := Subtype.ext (realBlockToComplex_mul (mem_specialOrthogonalJ.mp B.2))

theorem specialOrthogonalJEquivUnitary_apply (A : specialOrthogonalJ (standardComplexStructure m))
    (j k : Fin m) :
    (specialOrthogonalJEquivUnitary A : Matrix (Fin m) (Fin m) ℂ) j k =
      (A.1.1 (0, j) (0, k) : ℂ) + Complex.I * A.1.1 (0, j) (1, k) := rfl

/-! ### The dimension, the projections `½(1 ± iJ)` and the blocks of `SO_J(2m)` -/

/-- **A complex structure needs an even dimension** [BBDeSESS07c, §2]: `J² = −1` gives
`(det J)² = det(−1) = (−1)^m`, which is not negative, so `m` is even. -/
theorem det_sq_eq_and_even_of_mul_self_eq_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Matrix ι ι ℝ} (hJ : J * J = -1) :
    J.det ^ 2 = (-1) ^ Fintype.card ι ∧ Even (Fintype.card ι) := by
  have h : J.det ^ 2 = (-1) ^ Fintype.card ι := by
    rw [sq, ← Matrix.det_mul, hJ, Matrix.det_neg, Matrix.det_one, mul_one]
  refine ⟨h, ?_⟩
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at h
  nlinarith [sq_nonneg J.det]

/-- **`½(1 + cJ)` is a projection** for `c² = −1`: `(1 + cJ)² = 1 + 2cJ + c²J² = 2(1 + cJ)`. -/
theorem half_one_add_smul_mul_self {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ} (hJ : J * J = -1)
    {c : ℂ} (hc : c * c = -1) :
    ((1 / 2 : ℂ) • (1 + c • complexify J)) * ((1 / 2 : ℂ) • (1 + c • complexify J)) =
      (1 / 2 : ℂ) • (1 + c • complexify J) := by
  have hJJ := complexify_mul_self hJ
  simp only [smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, hJJ]
  rw [show c * c = -1 from hc]
  module

/-- **The image of `½(1 + cJ)` is the eigenspace `−c` of `J_ℂ`**, on which it is the identity
(`c² = −1`). -/
theorem half_one_add_smul_mulVec_mem {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hJ : J * J = -1) {c : ℂ} (hc : c * c = -1) (v : 𝕍) :
    ((1 / 2 : ℂ) • (1 + c • complexify J)) *ᵥ v ∈ complexStructureSpace J (-c) ∧
      (v ∈ complexStructureSpace J (-c) → ((1 / 2 : ℂ) • (1 + c • complexify J)) *ᵥ v = v) := by
  have hJv : complexify J *ᵥ (complexify J *ᵥ v) = -v := by
    rw [mulVec_mulVec, complexify_mul_self hJ, neg_mulVec, one_mulVec]
  refine ⟨?_, fun hv => ?_⟩
  · rw [mem_complexStructureSpace, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, mulVec_smul,
      mulVec_add, mulVec_smul, hJv]
    linear_combination (norm := module) (1 / 2 : ℂ) • hc • (complexify J *ᵥ v)
  · rw [mem_complexStructureSpace] at hv
    rw [smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, hv, smul_smul]
    linear_combination (norm := module) (-(1 / 2 : ℂ)) • hc • v

/-- **`½(1 + J)` is not a projection** (`m ≠ 0`): `(½(1 + J))² = ½J`. -/
theorem half_one_add_mul_self_ne {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ} (hJ : J * J = -1)
    (hm : m ≠ 0) :
    ((1 / 2 : ℝ) • (1 + J)) * ((1 / 2 : ℝ) • (1 + J)) ≠ (1 / 2 : ℝ) • (1 + J) := by
  intro h
  have h2 : ((1 / 2 : ℝ) • (1 + J)) * ((1 / 2 : ℝ) • (1 + J)) = (1 / 2 : ℝ) • J := by
    simp only [smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hJ]
    module
  rw [h2] at h
  have h3 := congrFun (congrFun h ((0 : Fin 2), (⟨0, Nat.pos_of_ne_zero hm⟩ : Fin m)))
    ((0 : Fin 2), (⟨0, Nat.pos_of_ne_zero hm⟩ : Fin m))
  simp at h3

/-- **The blocks of `A ∈ SO_J(2m)`** [BBDeSESS07c, §2]: `A = [[B, C], [−C, B]]` with
`BBᵀ + CCᵀ = 1`, `BCᵀ − CBᵀ = 0`, and `B ± iC` unitary. -/
theorem blocks_of_mem_specialOrthogonalJ {A : specialOrthogonalGroup (Fin 2 × Fin m) ℝ}
    (hA : A ∈ specialOrthogonalJ (standardComplexStructure m)) :
    (∀ j k, A.1 (1, j) (1, k) = A.1 (0, j) (0, k) ∧ A.1 (1, j) (0, k) = -A.1 (0, j) (1, k)) ∧
      (∀ j l, ∑ k, (A.1 (0, j) (0, k) * A.1 (0, l) (0, k) + A.1 (0, j) (1, k) * A.1 (0, l) (1, k)) =
        if j = l then 1 else 0) ∧
      (∀ j l, ∑ k, (A.1 (0, j) (0, k) * A.1 (0, l) (1, k) - A.1 (0, j) (1, k) * A.1 (0, l) (0, k)) =
        0) ∧
      realBlockToComplex A.1 ∈ unitaryGroup (Fin m) ℂ ∧
      (realBlockToComplex A.1).map (starRingEnd ℂ) ∈ unitaryGroup (Fin m) ℂ := by
  have hU := realBlockToComplex_mem_unitaryGroup hA
  have hUU : realBlockToComplex A.1 * star (realBlockToComplex A.1) = 1 :=
    mem_unitaryGroup_iff.mp hU
  refine ⟨(commute_standardComplexStructure_iff A.1).mp hA, fun j l => ?_, fun j l => ?_, hU, ?_⟩
  · have h := congrArg Complex.re (congrFun (congrFun hUU j) l)
    have e : (if j = l then (1 : ℂ) else 0).re = if j = l then 1 else 0 := by
      split_ifs <;> simp
    simp only [Matrix.mul_apply, Matrix.star_apply, realBlockToComplex, Matrix.of_apply,
      Complex.re_sum, Matrix.one_apply, e] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Complex.mul_re]
  · have h := congrArg Complex.im (congrFun (congrFun hUU j) l)
    simp only [Matrix.mul_apply, Matrix.star_apply, realBlockToComplex, Matrix.of_apply,
      Complex.im_sum, Matrix.one_apply] at h
    have e : (if j = l then (1 : ℂ) else 0).im = 0 := by
      split_ifs <;> simp
    rw [e] at h
    have h' : ∑ k, (A.1 (0, j) (1, k) * A.1 (0, l) (0, k) - A.1 (0, j) (0, k) * A.1 (0, l) (1, k)) =
        0 := by
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Complex.mul_im]
      ring
    rw [← neg_eq_zero, ← h', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · rw [mem_unitaryGroup_iff]
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M.map (starRingEnd ℂ)) hUU
    simp only [Matrix.map_mul, Matrix.map_one, map_zero, map_one] at h
    rw [← h]
    congr 1

end ClassicalAnalysis
