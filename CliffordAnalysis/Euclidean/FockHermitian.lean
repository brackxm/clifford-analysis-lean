/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.MatrixSkolemNoether
public import CliffordAnalysis.Euclidean.FockSpace
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# A Hermitian structure on the Fock space

[DSS92, I.4.8, pp. 120–125]: the Fock space `Λ ℂ^m` carries a Hermitian product for which the
creation and annihilation operators are adjoint and `Pin(2m)` acts unitarily. Here the product is
`⟨ξ, η⟩ = ∑_A \overline{ξ_A} η_A` (`fockInner`) in the basis `w_A = w_{a₁} ∧ ⋯ ∧ w_{a_k}`,
`a₁ < ⋯ < a_k` (`fockBasis`, mathlib's `Basis.ExteriorAlgebra`), so orthonormal.

On the basis `a†ⱼ w_A = ±w_{A ∪ {j}}` for `j ∉ A` and `0` for `j ∈ A`
(`fockCreate_fockBasis_of_not_mem`, `fockCreate_fockBasis_of_mem`), and `aⱼ w_A = 0` for `j ∉ A`
(`fockAnnihilate_fockBasis_of_not_mem`); the canonical anticommutation relation then gives
`aⱼ w_{A ∪ {j}} = ±w_A` with the same sign (`fockAnnihilate_fockBasis_insert`), so no sign is
computed. Hence the matrix of `aⱼ` is the conjugate transpose of that of `a†ⱼ`
(`fockMatrix_annihilate`), `⟨a†ⱼ ξ, η⟩ = ⟨ξ, aⱼ η⟩` (`fockInner_create_left`), the generators
`a†ⱼ − aⱼ`, `i (a†ⱼ + aⱼ)` are skew-Hermitian (`fockMatrix_fockGen`), the conjugation becomes the
conjugate transpose (`fockMatrix_cliffordFockHom_star`), and `Pin(2m)` acts by unitary matrices
(`fockMatrix_mem_unitaryGroup`), preserving the product (`fockInner_cliffordFockHom`)
[DSS92, I.4.8.3, Theorem 1, pp. 123–124]. The vacuum is the only state killed by every `aⱼ`
(`eq_smul_one_of_fockAnnihilate_eq_zero`). More generally `⟨γ(a) ξ, γ(a) η⟩ = N(a) ⟨ξ, η⟩` whenever
`N(a) = ā a` is a real scalar (`fockInner_cliffordFockHom_of_star_mul_self`), the Wall group of
[DSS92, I.4.8.3, Remark (3), p. 125].

The `aⱼ a†ⱼ`, images of the `Iⱼ = f̄ⱼ fⱼ`, are commuting idempotents
(`isIdempotentElem_fockAnnihilate_mul_create`, `commute_fockAnnihilate_mul_create`) [DSS92, I.4.7.2,
p. 115]; the vacuum projector `P₀ = ∏ⱼ aⱼ a†ⱼ` (`fockVacuumProjector`), the image of the primitive
idempotent `I = ∏ⱼ Iⱼ`, is `ξ ↦ ξ_∅ · 1` (`fockVacuumProjector_apply`), and
`P₀ T P₀ = ⟨T⟩ P₀` for the vacuum expectation value `⟨T⟩ = ⟨1, T 1⟩`
(`fockVacuumProjector_mul_mul`, `fockVacuumExpectation_eq_fockInner`), with
`⟨γ(ā)⟩ = \overline{⟨γ(a)⟩}` (`fockVacuumExpectation_star`) [DSS92, I.4.8.1, Theorems 1–2, p. 121].

The source realizes `Λ ℂ^m` inside `ℂ_{2m}` as `(Λ W) I` and defines the product through the
vacuum expectation value; here it is the coordinate product of the exterior algebra basis.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra Matrix Set.powersetCard

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

variable (m) in
/-- The basis `w_A = w_{a₁} ∧ ⋯ ∧ w_{a_k}`, `a₁ < ⋯ < a_k`, of the Fock space. -/
def fockBasis : Module.Basis (Finset (Fin m)) ℂ (FockSpace m) :=
  (Pi.basisFun ℂ (Fin m)).ExteriorAlgebra

theorem fockBasis_singleton (j : Fin m) :
    fockBasis m {j} = ExteriorAlgebra.ι ℂ (Pi.single j 1) := by
  rw [fockBasis, ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_singleton j)]
  have h := (mem_range_ofFinEmbEquiv_symm_iff_mem (ofCard (Finset.card_singleton j))
    ((ofFinEmbEquiv.symm (ofCard (Finset.card_singleton j))) 0)).mp ⟨0, rfl⟩
  have h' : (ofFinEmbEquiv.symm (ofCard (Finset.card_singleton j))) 0 = j :=
    Finset.mem_singleton.mp h
  simp [ExteriorAlgebra.ιMulti_apply, h']

theorem fockCreate_fockBasis_of_not_mem {j : Fin m} {s : Finset (Fin m)} (hj : j ∉ s) :
    ∃ σ : ℤˣ, fockCreate j (fockBasis m s) = σ • fockBasis m (insert j s) := by
  set S : Set.powersetCard (Fin m) 1 := ofCard (Finset.card_singleton j)
  set T : Set.powersetCard (Fin m) s.card := ofCard rfl
  have hd : Disjoint S.val T.val := Finset.disjoint_singleton_left.mpr hj
  refine ⟨(permOfDisjoint hd).sign, ?_⟩
  rw [fockCreate, LinearMap.mulLeft_apply, ← fockBasis_singleton]
  have h := ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun ℂ (Fin m)) S T hd
  have hu : ((disjUnion hd : Set.powersetCard (Fin m) (1 + s.card)) : Finset (Fin m)) =
      insert j s := by
    rw [coe_disjUnion, Finset.disjUnion_eq_union, Finset.insert_eq]
    rfl
  rw [hu] at h
  exact h

theorem fockCreate_fockBasis_of_mem {j : Fin m} {s : Finset (Fin m)} (hj : j ∈ s) :
    fockCreate j (fockBasis m s) = 0 := by
  set S : Set.powersetCard (Fin m) 1 := ofCard (Finset.card_singleton j)
  set T : Set.powersetCard (Fin m) s.card := ofCard rfl
  have hd : ¬Disjoint S.val T.val := fun h => Finset.disjoint_singleton_left.mp h hj
  rw [fockCreate, LinearMap.mulLeft_apply, ← fockBasis_singleton]
  exact ExteriorAlgebra.basis_mul_of_not_disjoint (Pi.basisFun ℂ (Fin m)) S T hd

theorem fockAnnihilate_ofFn_prod (j : Fin m) :
    ∀ (k : ℕ) (v : Fin k → Fin m → ℂ), (∀ i, v i j = 0) →
      fockAnnihilate j (List.ofFn fun i => ExteriorAlgebra.ι ℂ (v i)).prod = 0
  | 0, _, _ => by
    rw [List.ofFn_zero, List.prod_nil, fockAnnihilate, contractLeft_one]
  | k + 1, v, hv => by
    rw [List.ofFn_succ, List.prod_cons]
    have ih := fockAnnihilate_ofFn_prod j k (fun i => v i.succ) fun i => hv i.succ
    rw [fockAnnihilate] at ih ⊢
    rw [ExteriorAlgebra.ι, contractLeft_ι_mul, ih, LinearMap.proj_apply, hv 0, zero_smul,
      mul_zero, sub_zero]

theorem fockAnnihilate_fockBasis_of_not_mem {j : Fin m} {s : Finset (Fin m)} (hj : j ∉ s) :
    fockAnnihilate j (fockBasis m s) = 0 := by
  rw [fockBasis, ExteriorAlgebra.basis_apply_ofCard _ (rfl : s.card = s.card),
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply]
  refine fockAnnihilate_ofFn_prod j _ _ fun i => ?_
  have h := (mem_range_ofFinEmbEquiv_symm_iff_mem (ofCard (rfl : s.card = s.card))
    ((ofFinEmbEquiv.symm (ofCard (rfl : s.card = s.card))) i)).mp ⟨i, rfl⟩
  simp only [Function.comp_apply, Pi.basisFun_apply]
  exact Pi.single_eq_of_ne (fun h' : j = _ => hj (h' ▸ h)) 1

theorem fockAnnihilate_fockBasis_insert {j : Fin m} {s : Finset (Fin m)} (hj : j ∉ s) {σ : ℤˣ}
    (h : fockCreate j (fockBasis m s) = σ • fockBasis m (insert j s)) :
    fockAnnihilate j (fockBasis m (insert j s)) = σ • fockBasis m s := by
  have hca := LinearMap.congr_fun (fockAnnihilate_create_add j j) (fockBasis m s)
  rw [ite_eq_left (rfl : j = j), LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
    fockAnnihilate_fockBasis_of_not_mem hj, map_zero, add_zero, h, map_zsmul_unit,
    Module.End.one_apply] at hca
  rw [← hca, smul_smul, Int.units_mul_self, one_smul]

theorem fockAnnihilate_fockBasis_of_mem {j : Fin m} {s : Finset (Fin m)} (hj : j ∈ s) :
    ∃ σ : ℤˣ, fockAnnihilate j (fockBasis m s) = σ • fockBasis m (s.erase j) := by
  obtain ⟨σ, hσ⟩ := fockCreate_fockBasis_of_not_mem (Finset.notMem_erase j s)
  have h := fockAnnihilate_fockBasis_insert (Finset.notMem_erase j s) hσ
  rw [Finset.insert_erase hj] at h
  exact ⟨σ, h⟩

variable (m) in
/-- Matrices in the basis `(w_A)`. -/
def fockMatrix : Module.End ℂ (FockSpace m) ≃ₐ[ℂ] Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ :=
  LinearMap.toMatrixAlgEquiv (fockBasis m)

/-- **The annihilation operator is the adjoint of the creation operator** [DSS92, I.4.8]: in the
basis `(w_A)`, the matrix of `aⱼ` is the conjugate transpose of that of `a†ⱼ`. -/
theorem fockMatrix_annihilate (j : Fin m) :
    fockMatrix m (fockAnnihilate j) = (fockMatrix m (fockCreate j))ᴴ := by
  ext A B
  rw [Matrix.conjTranspose_apply, fockMatrix, LinearMap.toMatrixAlgEquiv_apply,
    LinearMap.toMatrixAlgEquiv_apply]
  by_cases hA : j ∈ A
  · rw [fockCreate_fockBasis_of_mem hA, map_zero, Finsupp.zero_apply, star_zero]
    by_cases hB : j ∈ B
    · obtain ⟨σ, hσ⟩ := fockAnnihilate_fockBasis_of_mem hB
      have hne : B.erase j ≠ A := fun h => Finset.notMem_erase j B (h ▸ hA)
      rw [hσ, map_zsmul_unit, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hne.symm, smul_zero]
    · rw [fockAnnihilate_fockBasis_of_not_mem hB, map_zero, Finsupp.zero_apply]
  · obtain ⟨σ, hσ⟩ := fockCreate_fockBasis_of_not_mem hA
    rw [hσ, map_zsmul_unit, Module.Basis.repr_self, Finsupp.smul_apply]
    by_cases hB : B = insert j A
    · subst hB
      rw [fockAnnihilate_fockBasis_insert hA hσ, map_zsmul_unit, Module.Basis.repr_self,
        Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_same]
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    · rw [Finsupp.single_eq_of_ne hB, smul_zero, star_zero]
      by_cases hjB : j ∈ B
      · obtain ⟨σ', hσ'⟩ := fockAnnihilate_fockBasis_of_mem hjB
        have hne : B.erase j ≠ A := fun h => hB (by rw [← h, Finset.insert_erase hjB])
        rw [hσ', map_zsmul_unit, Module.Basis.repr_self, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne hne.symm, smul_zero]
      · rw [fockAnnihilate_fockBasis_of_not_mem hjB, map_zero, Finsupp.zero_apply]

theorem fockMatrix_create (j : Fin m) :
    fockMatrix m (fockCreate j) = (fockMatrix m (fockAnnihilate j))ᴴ := by
  rw [fockMatrix_annihilate, conjTranspose_conjTranspose]

/-- **The generators act by skew-Hermitian matrices.** -/
theorem fockMatrix_fockGen (i : Fin (2 * m)) :
    (fockMatrix m (fockGen m i))ᴴ = -fockMatrix m (fockGen m i) := by
  rw [fockGen, fockPairGen]
  split_ifs <;>
  · simp only [map_add, map_smul, conjTranspose_add, conjTranspose_smul,
      ← fockMatrix_annihilate, ← fockMatrix_create, Complex.star_def, map_one, map_neg,
      Complex.conj_I]
    module

/-- **Conjugation is the conjugate transpose** in the basis `(w_A)`. -/
theorem fockMatrix_cliffordFockHom_star (x : EuclideanCliffordAlgebra (2 * m)) :
    fockMatrix m (cliffordFockHom m (star x)) = (fockMatrix m (cliffordFockHom m x))ᴴ := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [star_algebraMap, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
      map_smul, map_one, conjTranspose_smul, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal]
  | ι v =>
    rw [star_ι, map_neg, map_neg, cliffordFockHom, CliffordAlgebra.lift_ι_apply]
    change -fockMatrix m (Fintype.linearCombination ℝ (fockGen m) v) =
      (fockMatrix m (Fintype.linearCombination ℝ (fockGen m) v))ᴴ
    simp only [Fintype.linearCombination_apply, ← Complex.coe_smul, map_sum, map_smul,
      conjTranspose_sum, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      fockMatrix_fockGen, smul_neg, Finset.sum_neg_distrib]
  | mul x y hx hy => rw [star_mul, map_mul, map_mul, map_mul, map_mul, hx, hy, conjTranspose_mul]
  | add x y hx hy => rw [star_add, map_add, map_add, map_add, map_add, hx, hy, conjTranspose_add]

/-- **`Pin(2m)` acts unitarily on the Fock space** [DSS92, I.4.8.3, p. 123], for the Hermitian
product in which `(w_A)` is orthonormal. -/
theorem fockMatrix_mem_unitaryGroup {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m))) :
    fockMatrix m (cliffordFockHom m s) ∈ Matrix.unitaryGroup (Finset (Fin m)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    ← fockMatrix_cliffordFockHom_star, ← map_mul, ← map_mul, pinGroup.mul_star_self_of_mem hs,
    map_one, map_one]

/-- The Hermitian product `⟨ξ, η⟩ = ∑_A \overline{ξ_A} η_A` in which `(w_A)` is orthonormal. -/
def fockInner (ξ η : FockSpace m) : ℂ :=
  ∑ A, star ((fockBasis m).repr ξ A) * (fockBasis m).repr η A

theorem fockBasis_repr_apply (T : Module.End ℂ (FockSpace m)) (ξ : FockSpace m)
    (A : Finset (Fin m)) :
    (fockBasis m).repr (T ξ) A = ∑ B, fockMatrix m T A B * (fockBasis m).repr ξ B := by
  conv_lhs => rw [← (fockBasis m).sum_repr ξ]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, fockMatrix, LinearMap.toMatrixAlgEquiv_apply, mul_comm]

/-- An operator whose matrix is the conjugate transpose of that of `T` is the adjoint of `T`. -/
theorem fockInner_apply_left {T S : Module.End ℂ (FockSpace m)}
    (h : fockMatrix m S = (fockMatrix m T)ᴴ) (ξ η : FockSpace m) :
    fockInner (T ξ) η = fockInner ξ (S η) := by
  simp only [fockInner, fockBasis_repr_apply, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum, h, conjTranspose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **`⟨a†ⱼ ξ, η⟩ = ⟨ξ, aⱼ η⟩`** [DSS92, I.4.8]. -/
theorem fockInner_create_left (j : Fin m) (ξ η : FockSpace m) :
    fockInner (fockCreate j ξ) η = fockInner ξ (fockAnnihilate j η) :=
  fockInner_apply_left (fockMatrix_annihilate j) ξ η

/-- **The Hermitian product is `Pin(2m)`-invariant** [DSS92, I.4.8.3, p. 123]. -/
theorem fockInner_cliffordFockHom {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m))) (ξ η : FockSpace m) :
    fockInner (cliffordFockHom m s ξ) (cliffordFockHom m s η) = fockInner ξ η := by
  rw [fockInner_apply_left (fockMatrix_cliffordFockHom_star s), ← Module.End.mul_apply,
    ← map_mul, pinGroup.star_mul_self_of_mem hs, map_one, Module.End.one_apply]

/-- **The Wall group** [DSS92, I.4.8.3, Remark (3), p. 125]: if `N(a) = ā a` is a real scalar `r`,
then `⟨γ(a) ξ, γ(a) η⟩ = r ⟨ξ, η⟩`. -/
theorem fockInner_cliffordFockHom_of_star_mul_self {a : EuclideanCliffordAlgebra (2 * m)} {r : ℝ}
    (h : star a * a = algebraMap ℝ _ r) (ξ η : FockSpace m) :
    fockInner (cliffordFockHom m a ξ) (cliffordFockHom m a η) = r * fockInner ξ η := by
  rw [fockInner_apply_left (fockMatrix_cliffordFockHom_star a), ← Module.End.mul_apply, ← map_mul,
    h, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
    ← Complex.coe_smul, fockInner, fockInner,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  ring

theorem fockBasis_empty : fockBasis m ∅ = 1 := by
  rw [fockBasis,
    ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_empty : (∅ : Finset (Fin m)).card = 0)]
  simp [ExteriorAlgebra.ιMulti_apply]

/-- **The vacuum is the only state killed by every annihilation operator**: `aⱼ ξ = 0` for all `j`
forces `ξ ∈ ℂ · 1`. -/
theorem eq_smul_one_of_fockAnnihilate_eq_zero {ξ : FockSpace m}
    (h : ∀ j, fockAnnihilate j ξ = 0) : ξ = (fockBasis m).repr ξ ∅ • 1 := by
  refine (fockBasis m).ext_elem fun A => ?_
  rw [← fockBasis_empty, map_smul, Module.Basis.repr_self, Finsupp.smul_apply]
  by_cases hA : A = ∅
  · subst hA
    rw [Finsupp.single_eq_same, smul_eq_mul, mul_one]
  rw [Finsupp.single_eq_of_ne hA, smul_zero]
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  obtain ⟨σ, hσ⟩ := fockCreate_fockBasis_of_not_mem (Finset.notMem_erase j A)
  rw [Finset.insert_erase hj] at hσ
  have h0 := congrArg (fun x => (fockBasis m).repr x (A.erase j)) (h j)
  simp only [fockBasis_repr_apply, fockMatrix_annihilate, conjTranspose_apply, map_zero,
    Finsupp.zero_apply] at h0
  rw [Finset.sum_eq_single A] at h0
  · rw [fockMatrix, LinearMap.toMatrixAlgEquiv_apply, hσ, map_zsmul_unit,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same] at h0
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using h0
  · intro B _ hB
    rw [fockMatrix, LinearMap.toMatrixAlgEquiv_apply, hσ, map_zsmul_unit,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hB, smul_zero,
      star_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ A) h

/-! ### The vacuum projector and the vacuum expectation value [DSS92, I.4.8.1] -/

theorem fockAnnihilate_mul_create_fockBasis (j : Fin m) (A : Finset (Fin m)) :
    (fockAnnihilate j * fockCreate j) (fockBasis m A) = if j ∈ A then 0 else fockBasis m A := by
  rw [Module.End.mul_apply]
  split_ifs with hj
  · rw [fockCreate_fockBasis_of_mem hj, map_zero]
  · obtain ⟨σ, hσ⟩ := fockCreate_fockBasis_of_not_mem hj
    rw [hσ, map_zsmul_unit, fockAnnihilate_fockBasis_insert hj hσ, smul_smul,
      Int.units_mul_self, one_smul]

theorem list_prod_fockAnnihilate_mul_create_fockBasis (l : List (Fin m)) (A : Finset (Fin m)) :
    (l.map fun j => fockAnnihilate j * fockCreate j).prod (fockBasis m A) =
      if ∀ j ∈ l, j ∉ A then fockBasis m A else 0 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
    by_cases hl : ∀ k ∈ l, k ∉ A
    · rw [ite_eq_left hl, fockAnnihilate_mul_create_fockBasis]
      by_cases hj : j ∈ A
      · rw [ite_eq_left hj, ite_eq_right]
        exact fun h => h j List.mem_cons_self hj
      · rw [ite_eq_right hj, ite_eq_left]
        exact fun k hk => (List.mem_cons.mp hk).elim (fun h => h ▸ hj) (hl k)
    · rw [ite_eq_right hl, map_zero, ite_eq_right]
      exact fun h => hl fun k hk => h k (List.mem_cons_of_mem _ hk)

/-- The `aⱼ a†ⱼ` are idempotents, the images of the `Iⱼ = f̄ⱼ fⱼ` [DSS92, I.4.7.2]. -/
theorem isIdempotentElem_fockAnnihilate_mul_create (j : Fin m) :
    IsIdempotentElem (fockAnnihilate j * fockCreate j) := by
  refine (fockBasis m).ext fun A => ?_
  rw [Module.End.mul_apply, fockAnnihilate_mul_create_fockBasis]
  split_ifs with h
  · rw [map_zero]
  · rw [fockAnnihilate_mul_create_fockBasis, ite_eq_right h]

/-- The `aⱼ a†ⱼ` commute [DSS92, I.4.7.2]. -/
theorem commute_fockAnnihilate_mul_create (j k : Fin m) :
    Commute (fockAnnihilate j * fockCreate j) (fockAnnihilate k * fockCreate k) := by
  set Pj := fockAnnihilate j * fockCreate j
  set Pk := fockAnnihilate k * fockCreate k
  have hj : ∀ A, Pj (fockBasis m A) = if j ∈ A then 0 else fockBasis m A :=
    fockAnnihilate_mul_create_fockBasis j
  have hk : ∀ A, Pk (fockBasis m A) = if k ∈ A then 0 else fockBasis m A :=
    fockAnnihilate_mul_create_fockBasis k
  refine (fockBasis m).ext fun A => ?_
  change Pj (Pk (fockBasis m A)) = Pk (Pj (fockBasis m A))
  rw [hk, hj]
  by_cases hkA : k ∈ A <;> by_cases hjA : j ∈ A <;> simp [hkA, hjA, hj, hk]

variable (m) in
/-- **The vacuum projector** `P₀ = ∏ⱼ aⱼ a†ⱼ`, the image of the primitive idempotent
`I = ∏ⱼ f̄ⱼ fⱼ` of [DSS92, I.4.7]. -/
def fockVacuumProjector : Module.End ℂ (FockSpace m) :=
  ((List.finRange m).map fun j => fockAnnihilate j * fockCreate j).prod

/-- `P₀ w_A` is `w_∅ = 1` for `A = ∅` and `0` otherwise. -/
theorem fockVacuumProjector_fockBasis (A : Finset (Fin m)) :
    fockVacuumProjector m (fockBasis m A) = if A = ∅ then 1 else 0 := by
  rw [fockVacuumProjector, list_prod_fockAnnihilate_mul_create_fockBasis]
  by_cases hA : A = ∅
  · subst hA
    simp [fockBasis_empty]
  · rw [ite_eq_right hA, ite_eq_right]
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    exact fun h => h j (List.mem_finRange j) hj

/-- **`P₀ ξ = ξ_∅ · 1`**: the vacuum projector is the projection onto `ℂ · 1` along the forms of
positive degree. -/
theorem fockVacuumProjector_apply (ξ : FockSpace m) :
    fockVacuumProjector m ξ = (fockBasis m).repr ξ ∅ • 1 := by
  conv_lhs => rw [← (fockBasis m).sum_repr ξ]
  rw [map_sum, Finset.sum_eq_single ∅]
  · rw [map_smul, fockVacuumProjector_fockBasis, ite_eq_left rfl]
  · intro A _ hA
    rw [map_smul, fockVacuumProjector_fockBasis, ite_eq_right hA, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The vacuum expectation value `⟨T⟩ = ⟨1, T 1⟩` [DSS92, I.4.8.1, p. 121]. -/
def fockVacuumExpectation (T : Module.End ℂ (FockSpace m)) : ℂ :=
  (fockBasis m).repr (T 1) ∅

/-- **`P₀ T P₀ = ⟨T⟩ P₀`** [DSS92, I.4.8.1, Theorem 1 and Corollary, p. 121]: `I a I = ⟨a⟩ I`. -/
theorem fockVacuumProjector_mul_mul (T : Module.End ℂ (FockSpace m)) :
    fockVacuumProjector m * T * fockVacuumProjector m =
      fockVacuumExpectation T • fockVacuumProjector m := by
  refine LinearMap.ext fun ξ => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply,
    fockVacuumProjector_apply ξ, map_smul, map_smul, fockVacuumProjector_apply, smul_smul,
    smul_smul, fockVacuumExpectation, mul_comm]

/-- **`⟨T⟩ = ⟨1, T 1⟩`**, the vacuum being a unit vector. -/
theorem fockVacuumExpectation_eq_fockInner (T : Module.End ℂ (FockSpace m)) :
    fockVacuumExpectation T = fockInner 1 (T 1) := by
  rw [fockInner, Finset.sum_eq_single ∅]
  · rw [← fockBasis_empty, Module.Basis.repr_self, Finsupp.single_eq_same, star_one, one_mul,
      fockVacuumExpectation, fockBasis_empty]
  · intro A _ hA
    rw [← fockBasis_empty, Module.Basis.repr_self, Finsupp.single_eq_of_ne hA, star_zero,
      zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **`⟨γ(ā)⟩ = \overline{⟨γ(a)⟩}`** [DSS92, I.4.8.1, Theorem 2, p. 121], the conjugation being
the adjoint. -/
theorem fockVacuumExpectation_star (x : EuclideanCliffordAlgebra (2 * m)) :
    fockVacuumExpectation (cliffordFockHom m (star x)) =
      star (fockVacuumExpectation (cliffordFockHom m x)) := by
  rw [fockVacuumExpectation_eq_fockInner, fockVacuumExpectation_eq_fockInner,
    ← fockInner_apply_left (fockMatrix_cliffordFockHom_star x)]
  simp only [fockInner, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-! ### The Fock space realizes the Dirac spinors -/

/-- **The Fock representation is the spinor representation** [DSS92, I.4.7, pp. 110–120]: an
invertible `P : ℂ^{2^m} → Λ ℂ^m` with `γ_F(x) P = P γ(x)` for every `x ∈ Cl_{0,2m}`, `γ_F` the
Fock representation in the basis `(w_A)` and `γ` that of `Euclidean/ComplexClifford.lean`: both
are isomorphisms `ℂ_{2m} ≅ ℂ(2^m)`, so they differ by an inner automorphism. -/
theorem exists_bijective_fockMatrix_intertwine :
    ∃ P : Matrix (Finset (Fin m)) (Fin (2 ^ m)) ℂ, Function.Bijective P.mulVec ∧
      ∀ x : EuclideanCliffordAlgebra (2 * m),
        fockMatrix m (cliffordFockHom m x) * P = P * cliffordComplexGenHom m x := by
  have hcard : Fintype.card (Fin (2 ^ m)) = Fintype.card (Finset (Fin m)) := by
    rw [Fintype.card_fin, Fintype.card_finset, Fintype.card_fin]
  obtain ⟨P, hP, h⟩ := exists_bijective_mul_eq hcard
    ((fockMatrix m).toAlgHom.comp ((complexFockHom m).comp (complexCliffordEquiv m).symm.toAlgHom))
    ((fockMatrix m).injective.comp ((complexFockHom_bijective m).1.comp
      (complexCliffordEquiv m).symm.injective))
  refine ⟨P, hP, fun x => ?_⟩
  have hx := complexCliffordEquiv_symm_cliffordComplexGenHom m x
  have := h (cliffordComplexGenHom m x)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at this
  rwa [hx, complexFockHom_tmul, map_one, one_mul] at this

end CliffordAnalysis
