/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.ComplexStructureSpin
public import CliffordAnalysis.Spherical.Spin.PinQuotient
public import ClassicalAnalysis.Algebra.UnitaryComplexStructure

/-!
# `Spin_J(2n)` doubly covers `SO_J(2n)`

[BBDeSESS07c, §2]: "as `SO(2n)` is doubly covered by `Spin(2n)`, the subgroup `SO_J(2n)` will be
doubly covered by `Spin_J(2n) = {s ∈ Spin(2n) : s s_J = s_J s}`". In the coordinates
`(x₁, …, xₙ, y₁, …, yₙ)` (`hermIdx`, `(0, j) ↦ j`, `(1, j) ↦ n + j`) the covering
`Spin(2n) → SO(2n)`, `s ↦ (X ↦ s X s̄)` (`spinHom`, [DSS92, I.1.10.2]) is `hermRotation`, a
homomorphism (`hermRotation_mul`) into `SO(2n)` (`hermRotation_mem_specialOrthogonalGroup`) with
kernel `{±1}` (`hermRotation_eq_one_iff`), which sends `s_J` to `J` (`hermRotation_sJ`).

The theorem (`mem_spinJ_iff_commute`): `s ∈ Spin_J(2n)` iff its rotation commutes with `J`. One way
is `s s_J = s_J s`. Conversely, if the rotations of `s s_J` and `s_J s` agree, `s s_J = ±s_J s`, and
the sign `−` would give `𝒥[s] = s_J s s̄_J = −s`, which no spin element satisfies
(`cliffordJ_ne_neg`: `s̄ I = c I` with `c ≠ 0`, `𝒥` fixes `I`). Hence `Spin_J(2n)` is the full
preimage of `SO_J(2n)`, mapped onto it (`exists_hermRotation_eq`) with kernel `{±1} ⊂ Spin_J(2n)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis Matrix

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔢" => euclideanCliffordGenerator (n := n + n)

variable (n) in
/-- The coordinates `(x₁, …, xₙ, y₁, …, yₙ)`: `(0, j) ↦ j`, `(1, j) ↦ n + j`. -/
def hermIdx : Fin 2 × Fin n ≃ Fin (n + n) :=
  finProdFinEquiv.trans (finCongr (two_mul n))

private theorem hermIdx_zero (j : Fin n) : hermIdx n (0, j) = Fin.castAdd n j :=
  Fin.ext (by simp [hermIdx, finProdFinEquiv])

private theorem hermIdx_one (j : Fin n) : hermIdx n (1, j) = Fin.natAdd n j :=
  Fin.ext (by simp [hermIdx, finProdFinEquiv])

/-- **The rotation `X ↦ s X s̄` of `s ∈ Spin(2n)`**, in the coordinates `(x, y)`. -/
def hermRotation (s : spinGroup (euclideanQuadraticForm (n + n))) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ :=
  (spinHom s : Matrix (Fin (n + n)) (Fin (n + n)) ℝ).submatrix (hermIdx n) (hermIdx n)

private theorem hermRotation_mul (s t : spinGroup (euclideanQuadraticForm (n + n))) :
    hermRotation (s * t) = hermRotation s * hermRotation t := by
  rw [hermRotation, hermRotation, hermRotation, map_mul, Submonoid.coe_mul, submatrix_mul_equiv]

private theorem hermRotation_injective_iff (s t : spinGroup (euclideanQuadraticForm (n + n))) :
    hermRotation s = hermRotation t ↔ spinHom s = spinHom t := by
  refine ⟨fun h => ?_, fun h => by rw [hermRotation, hermRotation, h]⟩
  apply Subtype.ext
  have := congrArg (fun M => M.submatrix (hermIdx n).symm (hermIdx n).symm) h
  simpa [hermRotation] using this

/-- **The kernel of `Spin(2n) → SO(2n)` is `{±1}`.** -/
theorem hermRotation_eq_one_iff (s : spinGroup (euclideanQuadraticForm (n + n))) :
    hermRotation s = 1 ↔
      (s : EuclideanCliffordAlgebra (n + n)) = 1 ∨ (s : EuclideanCliffordAlgebra (n + n)) = -1 := by
  rw [← mem_ker_spinHom, MonoidHom.mem_ker, show (1 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ) =
    hermRotation 1 by simp [hermRotation], hermRotation_injective_iff, map_one]

/-- **The rotation of `s ∈ Spin(2n)` lies in `SO(2n)`.** -/
theorem hermRotation_mem_specialOrthogonalGroup (s : spinGroup (euclideanQuadraticForm (n + n))) :
    hermRotation s ∈ specialOrthogonalGroup (Fin 2 × Fin n) ℝ := by
  have hdet := (mem_range_spinHom (spinHom s)).1 ⟨s, rfl⟩
  have horth := (spinHom s).2
  rw [mem_specialOrthogonalGroup_iff, hermRotation, det_submatrix_equiv_self, hdet]
  refine ⟨?_, rfl⟩
  rw [mem_orthogonalGroup_iff] at horth ⊢
  rw [transpose_submatrix, submatrix_mul_equiv, horth, submatrix_one_equiv]

/-- The conjugation matrix of `s_J`: row `b` of `s_J e_b s̄_J = J e_b`. -/
private theorem spinMatrix_sJ (b i : Fin (n + n)) :
    spinMatrix (⟨sJ n, sJ_mem_spinGroup⟩ : spinGroup (euclideanQuadraticForm (n + n))) b i =
      standardComplexStructure n ((hermIdx n).symm i) ((hermIdx n).symm b) := by
  have hrow := row_eq_of_sum_eq (n := n + n)
    (A := spinMatrix (⟨sJ n, sJ_mem_spinGroup⟩ : spinGroup (euclideanQuadraticForm (n + n))))
    (B := fun b i => standardComplexStructure n ((hermIdx n).symm i) ((hermIdx n).symm b)) (j := b) ?_
  · exact congrFun hrow i
  rw [spinMatrix_spec, ← (hermIdx n).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  obtain ⟨p, rfl⟩ := (hermIdx n).surjective b
  rw [Equiv.symm_apply_apply]
  obtain ⟨a, k⟩ := p
  rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
  · rw [hermIdx_zero]
    change sJ n * 𝔢 (Fin.castAdd n k) * star (sJ n) = _
    rw [sJ_conj_castAdd]
    simp [standardComplexStructure, hermIdx_one, euclideanCliffordGenerator]
  · rw [hermIdx_one]
    change sJ n * 𝔢 (Fin.natAdd n k) * star (sJ n) = _
    rw [sJ_conj_natAdd]
    simp [standardComplexStructure, hermIdx_zero, euclideanCliffordGenerator]

/-- **`s_J` covers `J`.** -/
theorem hermRotation_sJ :
    hermRotation (⟨sJ n, sJ_mem_spinGroup⟩ : spinGroup (euclideanQuadraticForm (n + n))) =
      standardComplexStructure n := by
  ext p q
  rw [hermRotation, submatrix_apply, spinHom_apply]
  rw [Matrix.UnitaryGroup.inv_val]
  simp only [star_apply, star_trivial]
  change spinMatrix _ _ _ = _
  rw [spinMatrix_sJ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- **`Spin_J(2n)` is the preimage of `SO_J(2n)`**: `s ∈ Spin(2n)` commutes with `s_J` iff its
rotation commutes with `J`. -/
theorem mem_spinJ_iff_commute (s : spinGroup (euclideanQuadraticForm (n + n))) :
    (s : EuclideanCliffordAlgebra (n + n)) ∈ spinJ n ↔
      hermRotation s * standardComplexStructure n = standardComplexStructure n * hermRotation s := by
  set t : spinGroup (euclideanQuadraticForm (n + n)) := ⟨sJ n, sJ_mem_spinGroup⟩
  rw [← hermRotation_sJ, ← hermRotation_mul, ← hermRotation_mul, hermRotation_injective_iff]
  constructor
  · intro h
    have : s * t = t * s := Subtype.ext h.2
    rw [this]
  · intro h
    have hk : s * t * (t * s)⁻¹ ∈ (spinHom (n := n + n)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    have hts : star ((t * s : spinGroup (euclideanQuadraticForm (n + n))) :
        EuclideanCliffordAlgebra (n + n)) * ((t * s : spinGroup _) : EuclideanCliffordAlgebra _) =
        1 := spinGroup.star_mul_self_of_mem (t * s).2
    have hsplit : ∀ ε : EuclideanCliffordAlgebra (n + n),
        ((s * t * (t * s)⁻¹ : spinGroup (euclideanQuadraticForm (n + n))) :
          EuclideanCliffordAlgebra (n + n)) = ε →
        (s : EuclideanCliffordAlgebra (n + n)) * sJ n = ε * (sJ n * s) := fun ε hε => by
      have e : ((s * t * (t * s)⁻¹ : spinGroup _) : EuclideanCliffordAlgebra (n + n)) *
          ((t * s : spinGroup _) : EuclideanCliffordAlgebra _) =
          (s : EuclideanCliffordAlgebra (n + n)) * sJ n := by
        change (s : EuclideanCliffordAlgebra (n + n)) * sJ n *
          star ((t * s : spinGroup _) : EuclideanCliffordAlgebra _) *
          ((t * s : spinGroup _) : EuclideanCliffordAlgebra _) = _
        rw [mul_assoc, hts, mul_one]
      rw [← e, hε]
      rfl
    rcases (mem_ker_spinHom _).1 hk with h1 | h1
    · exact ⟨s.2, by rw [hsplit 1 h1, one_mul]⟩
    · exfalso
      refine cliffordJ_ne_neg s.2 ?_
      have hst := hsplit (-1) h1
      rw [cliffordJ_eq_conj, ← neg_one_mul (s : EuclideanCliffordAlgebra (n + n)),
        show sJ n * (s : EuclideanCliffordAlgebra (n + n)) = -(s * sJ n) by
          rw [hst, neg_one_mul, neg_neg]]
      rw [neg_mul, mul_assoc, spinGroup.mul_star_self_of_mem sJ_mem_spinGroup, mul_one,
        neg_one_mul]

/-- `Spin_J(2n) ⊆ Ũ(n)`, the half of [BBDeSESS07, Proposition 2.4] in the form of `unitarySpin`. -/
theorem mem_unitarySpin_of_mem_spinJ {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ spinJ n) :
    s ∈ unitarySpin n := by
  obtain ⟨hs', θ, hθ, h⟩ := mem_spinJ_iff.1 hs
  exact ⟨hs', θ, hθ.le, h⟩

/-- **`Spin_J(2n)` is mapped onto `SO_J(2n)`.** -/
theorem exists_hermRotation_eq (A : specialOrthogonalGroup (Fin 2 × Fin n) ℝ)
    (hA : A ∈ specialOrthogonalJ (standardComplexStructure n)) :
    ∃ s : spinGroup (euclideanQuadraticForm (n + n)),
      (s : EuclideanCliffordAlgebra (n + n)) ∈ spinJ n ∧ hermRotation s = A.1 := by
  set B := A.1.submatrix (hermIdx n).symm (hermIdx n).symm
  have hBo : B ∈ orthogonalGroup (Fin (n + n)) ℝ := by
    have h := (mem_specialOrthogonalGroup_iff.mp A.2).1
    rw [mem_orthogonalGroup_iff] at h ⊢
    rw [transpose_submatrix, submatrix_mul_equiv, h, submatrix_one_equiv]
  have hBd : (B : Matrix (Fin (n + n)) (Fin (n + n)) ℝ).det = 1 := by
    rw [det_submatrix_equiv_self]
    exact (mem_specialOrthogonalGroup_iff.mp A.2).2
  obtain ⟨s, hs⟩ := (mem_range_spinHom ⟨B, hBo⟩).2 hBd
  have hrot : hermRotation s = A.1 := by
    rw [hermRotation, hs]
    simp [B]
  refine ⟨s, (mem_spinJ_iff_commute s).2 ?_, hrot⟩
  rw [hrot]
  exact hA

end CliffordAnalysis
