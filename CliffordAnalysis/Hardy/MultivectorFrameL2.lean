/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.MultivectorDirac
public import CliffordAnalysis.Hardy.MetricHilbertL2

/-!
# Multi-vector operators of `ℝ_{0,m+1}` and their action on `L²(ℝᵐ; ℂ_{m+1})`

The operators of [BDS05] on `ℝ_{0,m+1}` = `EuclideanCliffordAlgebra (m + 1)`, generators
`e₀, …, eₘ` (`Fin (m + 1)`, `e₀` the index `0`), and the algebra they generate:

* `wedgeOp i = eᵢ ∧`, `dotOp i = eᵢ ·` (`vectorOuterL`, `vectorInnerL`), with
  `eᵢ a = eᵢ · a + eᵢ ∧ a` (`mulLeft_gen_eq`), `(eᵢ∧)(eₖ∧) + (eₖ∧)(eᵢ∧) = 0`,
  `(eᵢ·)(eₖ·) + (eₖ·)(eᵢ·) = 0` and `(eᵢ·)(eₖ∧) + (eₖ∧)(eᵢ·) = −δᵢₖ`;
* `gradeOp r = [·]_r` (`gradeProj`): `gradeOp r gradeOp s = δᵣₛ gradeOp r`, `eᵢ∧` raises the grade
  by one and `eᵢ·` lowers it by one (`vectorOuterL_mul_gradeOp`, `vectorInnerL_mul_gradeOp_succ`);
* `cliffordSpatial m` — **`ℝ_{0,m}` inside `ℝ_{0,m+1}`**, the multi-vectors without `e₀`, the kernel of
  `e₀ ·`; `reOp = 1 + (e₀∧)(e₀·)` and `imOp = e₀ ·` — **the splitting `a = Re a + ē₀ Im a`** with
  `Re a, Im a ∈ ℝ_{0,m}`, unique (`reOp_add_conj_gen_zero_mul_imOp`, `mem_cliffordSpatial_reOp`,
  `eq_reOp_of_eq_add`); `reOp`, `imOp` commute with `eⱼ∧`, `eⱼ·` up to sign for `j ≥ 1`.

These act on the complexified coordinates `CliffordC m = ℂ^{2^{m+1}}` of `ℂ ⊗ ℝ_{0,m+1}` through
their matrices in the basis `e_A` (`cliffordLift`, a ring homomorphism, `ℝ`-linear), and on
`L²(ℝᵐ; CliffordC m)` pointwise (`cliffordL2`, `Hardy/MultivectorHilbertL2.lean`). Left multiplication by a unit vector is an isometry
of `CliffordC m` (`norm_cliffordLift_mulLeft_ι`): its matrix is orthogonal, the transpose being
the matrix of left multiplication by the conjugate (`cliffordMulCoeff_cliffordConj`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis
open scoped ComplexInnerProductSpace

namespace CliffordAnalysis

variable {m : ℕ}

local notation "Cl" => EuclideanCliffordAlgebra (m + 1)

local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))

/-! ## The operators on `ℝ_{0,m+1}` -/

/-- `eᵢ ∧` on `ℝ_{0,m+1}`. -/
abbrev wedgeOp (i : Fin (m + 1)) : Module.End ℝ (EuclideanCliffordAlgebra (m + 1)) :=
  vectorOuterL (standardBasisVector i)

/-- `eᵢ ·` on `ℝ_{0,m+1}`. -/
abbrev dotOp (i : Fin (m + 1)) : Module.End ℝ (EuclideanCliffordAlgebra (m + 1)) :=
  vectorInnerL (standardBasisVector i)

/-- `[·]_r` on `ℝ_{0,m+1}`. -/
abbrev gradeOp (m r : ℕ) : Module.End ℝ (EuclideanCliffordAlgebra (m + 1)) :=
  gradeProj (m + 1) r

/-- **`eᵢ a = eᵢ · a + eᵢ ∧ a`**. -/
theorem mulLeft_gen_eq (i : Fin (m + 1)) :
    LinearMap.mulLeft ℝ (ι (standardBasisVector i)) = wedgeOp i + dotOp i := by
  ext a
  simp only [LinearMap.mulLeft_apply, LinearMap.add_apply]
  rw [← vectorInner_add_vectorOuter]
  exact add_comm _ _

theorem wedgeOp_mul_add (i k : Fin (m + 1)) : wedgeOp i * wedgeOp k + wedgeOp k * wedgeOp i = 0 := by
  ext a
  exact vectorOuter_vectorOuter_add _ _ a

theorem dotOp_mul_add (i k : Fin (m + 1)) : dotOp i * dotOp k + dotOp k * dotOp i = 0 := by
  ext a
  exact vectorInner_vectorInner_add _ _ a

theorem dotOp_mul_wedgeOp_add (i k : Fin (m + 1)) :
    dotOp i * wedgeOp k + wedgeOp k * dotOp i = if i = k then -1 else 0 := by
  ext a
  have h := vectorInner_vectorOuter_add (standardBasisVector i) (standardBasisVector k) a
  have hd : dotProduct (standardBasisVector i) (standardBasisVector (n := m + 1) k) =
      if i = k then 1 else 0 := by
    simp [standardBasisVector, dotProduct, Pi.single_apply, eq_comm]
  rw [hd] at h
  change vectorInner _ (vectorOuter _ a) + vectorOuter _ (vectorInner _ a) = _
  rw [h]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

theorem wedgeOp_mul_self (i : Fin (m + 1)) : wedgeOp i * wedgeOp i = 0 := by
  ext a
  exact vectorOuter_vectorOuter _ a

theorem dotOp_mul_self (i : Fin (m + 1)) : dotOp i * dotOp i = 0 := by
  ext a
  exact vectorInner_vectorInner _ a

theorem gradeOp_mul_gradeOp (r s : ℕ) :
    gradeOp m r * gradeOp m s = if r = s then gradeOp m r else 0 := by
  ext a : 1
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply]
  split_ifs with h
  · subst h; exact gradeProj_of_mem (gradeProj_mem r a)
  · exact gradeProj_of_mem_of_ne (gradeProj_mem s a) (Ne.symm h)

theorem sum_gradeOp : ∑ r ∈ Finset.range (m + 2), gradeOp m r = 1 := by
  ext a : 1
  rw [LinearMap.sum_apply]
  exact sum_gradeProj a

/-- `u ∧` raises the grade: `(u∧)[·]_r = [·]_{r+1}(u∧)`. -/
theorem vectorOuterL_mul_gradeOp (u : Fin (m + 1) → ℝ) (r : ℕ) :
    vectorOuterL u * gradeOp m r = gradeOp m (r + 1) * vectorOuterL u := by
  ext a : 1
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply]
  conv_rhs => rw [← sum_gradeProj a]
  rw [map_sum, map_sum, Finset.sum_eq_single r]
  · exact (gradeProj_of_mem (vectorOuter_mem_euclideanGrade _ (gradeProj_mem r a))).symm
  · intro s _ hs
    exact gradeProj_of_mem_of_ne (vectorOuter_mem_euclideanGrade _ (gradeProj_mem s a))
      (by omega)
  · intro hr
    have h0 : gradeProj (m + 1) r a = 0 := by
      apply (euclideanCliffordCoordinateEquiv (m + 1)).injective
      funext A
      rw [coord_gradeProj, map_zero]
      split_ifs with hA
      · have := A.card_le_univ
        simp only [Fintype.card_fin] at this
        simp only [Finset.mem_range] at hr
        omega
      · rfl
    simp [h0]

/-- `u ·` lowers the grade: `(u·)[·]_{r+1} = [·]_r(u·)`. -/
theorem vectorInnerL_mul_gradeOp_succ (u : Fin (m + 1) → ℝ) (r : ℕ) :
    vectorInnerL u * gradeOp m (r + 1) = gradeOp m r * vectorInnerL u := by
  ext a : 1
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply]
  conv_rhs => rw [← sum_gradeProj a]
  rw [map_sum, map_sum, Finset.sum_eq_single (r + 1)]
  · exact (gradeProj_of_mem (vectorInner_mem_euclideanGrade _ (gradeProj_mem (r + 1) a))).symm
  · intro s _ hs
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · have h0 : vectorInner u (gradeProj (m + 1) 0 a) = 0 :=
        vectorInner_of_mem_grade_zero _ (gradeProj_mem 0 a)
      change gradeProj (m + 1) r (vectorInner u (gradeProj (m + 1) 0 a)) = 0
      rw [h0, map_zero]
    · exact gradeProj_of_mem_of_ne (vectorInner_mem_euclideanGrade _ (gradeProj_mem s a))
        (by omega)
  · intro hr
    have h0 : gradeProj (m + 1) (r + 1) a = 0 := by
      apply (euclideanCliffordCoordinateEquiv (m + 1)).injective
      funext A
      rw [coord_gradeProj, map_zero]
      split_ifs with hA
      · have := A.card_le_univ
        simp only [Fintype.card_fin] at this
        simp only [Finset.mem_range] at hr
        omega
      · rfl
    simp [h0]

theorem vectorInnerL_mul_gradeOp_zero (u : Fin (m + 1) → ℝ) : vectorInnerL u * gradeOp m 0 = 0 := by
  ext a : 1
  exact vectorInner_of_mem_grade_zero _ (gradeProj_mem 0 a)

theorem gradeOp_zero_mul_vectorOuterL (u : Fin (m + 1) → ℝ) :
    gradeOp m 0 * vectorOuterL u = 0 := by
  ext a : 1
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.zero_apply]
  conv_lhs => rw [← sum_gradeProj a]
  rw [map_sum, map_sum]
  exact Finset.sum_eq_zero fun s _ =>
    gradeProj_of_mem_of_ne (vectorOuter_mem_euclideanGrade _ (gradeProj_mem s a)) (by omega)

/-! ## `ℝ_{0,m}` and the splitting `a = Re a + ē₀ Im a` -/

/-- **`ℝ_{0,m}` inside `ℝ_{0,m+1}`**: the multi-vectors without `e₀`, i.e. with `e₀ · a = 0`. -/
def cliffordSpatial (m : ℕ) : Submodule ℝ (EuclideanCliffordAlgebra (m + 1)) :=
  LinearMap.ker (dotOp (m := m) 0)

/-- **`Re`**: the `ℝ_{0,m}`-part `1 + (e₀∧)(e₀·)`. -/
def reOp (m : ℕ) : Module.End ℝ (EuclideanCliffordAlgebra (m + 1)) :=
  1 + wedgeOp 0 * dotOp 0

/-- **`Im`**: `a ↦ e₀ · a`, the `v` of `a = u + ē₀v`. -/
def imOp (m : ℕ) : Module.End ℝ (EuclideanCliffordAlgebra (m + 1)) :=
  dotOp 0

/-- `ē₀ = −e₀`. -/
abbrev conjGenZero (m : ℕ) : EuclideanCliffordAlgebra (m + 1) :=
  cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (standardBasisVector 0))

/-- Left multiplication by `ē₀ = −e₀`. -/
def conjGenZeroOp (m : ℕ) : Module.End ℝ (EuclideanCliffordAlgebra (m + 1)) :=
  LinearMap.mulLeft ℝ (cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
    (standardBasisVector 0)))

/-- `conjGenZeroOp` is left multiplication by `conjGenZero`. -/
theorem conjGenZeroOp_eq_mulLeft : conjGenZeroOp m = LinearMap.mulLeft ℝ (conjGenZero m) := rfl

theorem conjGenZeroOp_apply (a : Cl) :
    conjGenZeroOp m a = -(wedgeOp 0 a + dotOp 0 a) := by
  change cliffordConj (ι (standardBasisVector 0)) * a =
    -(vectorOuter (standardBasisVector 0) a + vectorInner (standardBasisVector 0) a)
  rw [cliffordConj_ι, neg_mul, ← vectorInner_add_vectorOuter]
  exact congrArg _ (add_comm _ _)

theorem dotOp_wedgeOp_apply (i k : Fin (m + 1)) (a : Cl) :
    dotOp i (wedgeOp k a) = -wedgeOp k (dotOp i a) + if i = k then -a else 0 := by
  have h := LinearMap.congr_fun (dotOp_mul_wedgeOp_add (m := m) i k) a
  change dotOp i (wedgeOp k a) + wedgeOp k (dotOp i a) = _ at h
  by_cases hik : i = k
  · have h1 : (-1 : Module.End ℝ Cl) a = -a := rfl
    simp only [hik, ↓reduceIte] at h ⊢
    rw [h1] at h
    rw [← h]; abel
  · simp only [hik, ↓reduceIte, LinearMap.zero_apply, add_zero] at h ⊢
    exact eq_neg_of_add_eq_zero_left h

theorem dotOp_dotOp_apply (i : Fin (m + 1)) (a : Cl) : dotOp i (dotOp i a) = 0 :=
  vectorInner_vectorInner _ a

theorem wedgeOp_wedgeOp_apply (i : Fin (m + 1)) (a : Cl) : wedgeOp i (wedgeOp i a) = 0 :=
  vectorOuter_vectorOuter _ a

theorem reOp_apply (a : Cl) : reOp m a = a + wedgeOp 0 (dotOp 0 a) := rfl

theorem imOp_apply (a : Cl) : imOp m a = dotOp 0 a := rfl

theorem reOp_mul_reOp : reOp m * reOp m = reOp m := by
  ext a : 1
  change reOp m (reOp m a) = reOp m a
  simp only [reOp_apply, map_add, dotOp_wedgeOp_apply, dotOp_dotOp_apply, map_zero, neg_zero,
    zero_add, ↓reduceIte, map_neg]
  abel

theorem dotOp_zero_reOp (a : Cl) : dotOp 0 (reOp m a) = 0 := by
  simp only [reOp_apply, map_add, dotOp_wedgeOp_apply, dotOp_dotOp_apply, map_zero, neg_zero,
    zero_add, ↓reduceIte]
  abel

theorem mem_cliffordSpatial_reOp (a : Cl) : reOp m a ∈ cliffordSpatial m :=
  dotOp_zero_reOp a

theorem mem_cliffordSpatial_imOp (a : Cl) : imOp m a ∈ cliffordSpatial m :=
  dotOp_dotOp_apply 0 a

/-- **The splitting** `a = Re a + ē₀ Im a`, `Re a, Im a ∈ ℝ_{0,m}`. -/
theorem reOp_add_conj_gen_zero_mul_imOp (a : Cl) :
    reOp m a + cliffordConj (ι (standardBasisVector 0)) * imOp m a = a := by
  rw [show cliffordConj (ι (standardBasisVector 0)) * imOp m a = conjGenZeroOp m (imOp m a) from
    rfl, conjGenZeroOp_apply, reOp_apply, imOp_apply, dotOp_dotOp_apply, add_zero]
  abel

/-- `Im(ē₀ v) = v` for `v ∈ ℝ_{0,m}`. -/
theorem imOp_conjGenZeroOp_of_mem {v : Cl} (hv : v ∈ cliffordSpatial m) :
    imOp m (conjGenZeroOp m v) = v := by
  have hv' : dotOp 0 v = 0 := hv
  rw [conjGenZeroOp_apply, imOp_apply, hv', add_zero, map_neg, dotOp_wedgeOp_apply, hv']
  simp

/-- `Re(ē₀ v) = 0` for `v ∈ ℝ_{0,m}`. -/
theorem reOp_conjGenZeroOp_of_mem {v : Cl} (hv : v ∈ cliffordSpatial m) :
    reOp m (conjGenZeroOp m v) = 0 := by
  have hv' : dotOp 0 v = 0 := hv
  rw [conjGenZeroOp_apply, hv', add_zero, reOp_apply, map_neg, map_neg, dotOp_wedgeOp_apply, hv']
  simp

/-- `Re v = v` for `v ∈ ℝ_{0,m}`. -/
theorem reOp_of_mem {v : Cl} (hv : v ∈ cliffordSpatial m) : reOp m v = v := by
  have hv' : dotOp 0 v = 0 := hv
  rw [reOp_apply, hv', map_zero, add_zero]

/-- **The splitting is unique**: `a = u + ē₀v` with `u, v ∈ ℝ_{0,m}` forces `u = Re a`,
`v = Im a`. -/
theorem eq_reOp_of_eq_add {a u v : Cl} (hu : u ∈ cliffordSpatial m) (hv : v ∈ cliffordSpatial m)
    (h : a = u + cliffordConj (ι (standardBasisVector 0)) * v) :
    u = reOp m a ∧ v = imOp m a := by
  have hv2 : cliffordConj (ι (standardBasisVector 0)) * v = conjGenZeroOp m v := rfl
  have hu' : dotOp 0 u = 0 := hu
  refine ⟨?_, ?_⟩
  · rw [h, map_add, hv2, reOp_conjGenZeroOp_of_mem hv, reOp_of_mem hu, add_zero]
  · rw [h, map_add, hv2, imOp_conjGenZeroOp_of_mem hv, imOp_apply, hu', zero_add]

/-! ## Vectors without `e₀` -/

section SpatialVector

variable {u : Fin (m + 1) → ℝ}

theorem vectorOuter_neg_right (u : Fin (m + 1) → ℝ) (a : Cl) :
    vectorOuter u (-a) = -vectorOuter u a :=
  map_neg (vectorOuterL u) a

theorem vectorInner_neg_right (u : Fin (m + 1) → ℝ) (a : Cl) :
    vectorInner u (-a) = -vectorInner u a :=
  map_neg (vectorInnerL u) a

theorem vectorOuter_anticomm (u v : Fin (m + 1) → ℝ) (a : Cl) :
    vectorOuter u (vectorOuter v a) = -vectorOuter v (vectorOuter u a) :=
  eq_neg_of_add_eq_zero_left (vectorOuter_vectorOuter_add u v a)

theorem vectorInner_anticomm (u v : Fin (m + 1) → ℝ) (a : Cl) :
    vectorInner u (vectorInner v a) = -vectorInner v (vectorInner u a) :=
  eq_neg_of_add_eq_zero_left (vectorInner_vectorInner_add u v a)

theorem dotProduct_standardBasisVector_zero (hu : u 0 = 0) :
    dotProduct u (standardBasisVector 0) = 0 := by
  simp [dotProduct, standardBasisVector, Pi.single_apply, hu]

theorem vectorInner_vectorOuter_anticomm {v : Fin (m + 1) → ℝ} (h : dotProduct u v = 0) (a : Cl) :
    vectorInner u (vectorOuter v a) = -vectorOuter v (vectorInner u a) := by
  have h1 := vectorInner_vectorOuter_add u v a
  rw [h, neg_zero, zero_smul] at h1
  exact eq_neg_of_add_eq_zero_left h1

theorem dotOp_zero_vectorOuter (hu : u 0 = 0) (a : Cl) :
    dotOp 0 (vectorOuter u a) = -vectorOuter u (dotOp 0 a) :=
  vectorInner_vectorOuter_anticomm (by rw [dotProduct_comm]; exact
    dotProduct_standardBasisVector_zero hu) a

theorem vectorInner_wedgeOp_zero (hu : u 0 = 0) (a : Cl) :
    vectorInner u (wedgeOp 0 a) = -wedgeOp 0 (vectorInner u a) :=
  vectorInner_vectorOuter_anticomm (dotProduct_standardBasisVector_zero hu) a

theorem reOp_vectorOuter (hu : u 0 = 0) (a : Cl) :
    reOp m (vectorOuter u a) = vectorOuter u (reOp m a) := by
  rw [reOp_apply, reOp_apply, dotOp_zero_vectorOuter hu, map_neg]
  change vectorOuter u a + -vectorOuter (standardBasisVector 0) (vectorOuter u (dotOp 0 a)) = _
  rw [vectorOuter_anticomm, neg_neg, vectorOuter_add]
  rfl

theorem reOp_vectorInner (hu : u 0 = 0) (a : Cl) :
    reOp m (vectorInner u a) = vectorInner u (reOp m a) := by
  rw [reOp_apply, reOp_apply]
  change vectorInner u a + vectorOuter (standardBasisVector 0)
    (vectorInner (standardBasisVector 0) (vectorInner u a)) =
      vectorInner u (a + vectorOuter (standardBasisVector 0) (vectorInner (standardBasisVector 0) a))
  have h := vectorInner_wedgeOp_zero (m := m) hu (vectorInner (standardBasisVector 0) a)
  change vectorInner u (vectorOuter (standardBasisVector 0) _) =
    -vectorOuter (standardBasisVector 0) (vectorInner u _) at h
  rw [vectorInner_anticomm (standardBasisVector 0) u, vectorOuter_neg_right, vectorInner_add, h]

theorem imOp_vectorOuter (hu : u 0 = 0) (a : Cl) :
    imOp m (vectorOuter u a) = -vectorOuter u (imOp m a) :=
  dotOp_zero_vectorOuter hu a

theorem imOp_vectorInner (a : Cl) :
    imOp m (vectorInner u a) = -vectorInner u (imOp m a) :=
  vectorInner_anticomm _ _ a

theorem conjGenZeroOp_vectorOuter (hu : u 0 = 0) (a : Cl) :
    conjGenZeroOp m (vectorOuter u a) = -vectorOuter u (conjGenZeroOp m a) := by
  rw [conjGenZeroOp_apply, conjGenZeroOp_apply, dotOp_zero_vectorOuter hu]
  change -(vectorOuter (standardBasisVector 0) (vectorOuter u a) + -vectorOuter u (dotOp 0 a)) = _
  rw [vectorOuter_anticomm, vectorOuter_neg_right, vectorOuter_add]
  change _ = -(-(vectorOuter u (vectorOuter (standardBasisVector 0) a) +
    vectorOuter u (dotOp 0 a)))
  abel

theorem conjGenZeroOp_vectorInner (hu : u 0 = 0) (a : Cl) :
    conjGenZeroOp m (vectorInner u a) = -vectorInner u (conjGenZeroOp m a) := by
  rw [conjGenZeroOp_apply, conjGenZeroOp_apply]
  change -(vectorOuter (standardBasisVector 0) (vectorInner u a) +
    vectorInner (standardBasisVector 0) (vectorInner u a)) =
      -vectorInner u (-(vectorOuter (standardBasisVector 0) a +
        vectorInner (standardBasisVector 0) a))
  have h := vectorInner_wedgeOp_zero (m := m) hu a
  change vectorInner u (vectorOuter (standardBasisVector 0) a) =
    -vectorOuter (standardBasisVector 0) (vectorInner u a) at h
  rw [vectorInner_neg_right, neg_neg, vectorInner_add, h,
    vectorInner_anticomm (standardBasisVector 0) u]
  abel

theorem lmul_ι_eq (u : Fin (m + 1) → ℝ) :
    Algebra.lmul ℝ Cl (ι u) = vectorOuterL u + vectorInnerL u := by
  ext a
  change ι u * a = vectorOuter u a + vectorInner u a
  rw [← vectorInner_add_vectorOuter]
  exact add_comm _ _

theorem vectorOuterL_mul_self (u : Fin (m + 1) → ℝ) : vectorOuterL u * vectorOuterL u = 0 := by
  ext a
  exact vectorOuter_vectorOuter u a

theorem vectorInnerL_mul_self (u : Fin (m + 1) → ℝ) : vectorInnerL u * vectorInnerL u = 0 := by
  ext a
  exact vectorInner_vectorInner u a

theorem vectorInnerL_mul_vectorOuterL_add (u : Fin (m + 1) → ℝ) :
    vectorInnerL u * vectorOuterL u + vectorOuterL u * vectorInnerL u =
      (-∑ i, u i ^ 2) • (1 : Module.End ℝ Cl) := by
  ext a
  have h := vectorInner_vectorOuter_add u u a
  change vectorInner u (vectorOuter u a) + vectorOuter u (vectorInner u a) = (-∑ i, u i ^ 2) • a
  rw [h]
  simp [dotProduct, sq]

theorem lmul_ι_mul_self (u : Fin (m + 1) → ℝ) :
    Algebra.lmul ℝ Cl (ι u) * Algebra.lmul ℝ Cl (ι u) = (-∑ i, u i ^ 2) • (1 : Module.End ℝ Cl) := by
  rw [← map_mul, CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one]

theorem reOp_mul_vectorOuterL (hu : u 0 = 0) : reOp m * vectorOuterL u = vectorOuterL u * reOp m :=
  LinearMap.ext fun a => reOp_vectorOuter hu a

theorem reOp_mul_vectorInnerL (hu : u 0 = 0) : reOp m * vectorInnerL u = vectorInnerL u * reOp m :=
  LinearMap.ext fun a => reOp_vectorInner hu a

theorem imOp_mul_vectorOuterL (hu : u 0 = 0) : imOp m * vectorOuterL u = -(vectorOuterL u * imOp m) :=
  LinearMap.ext fun a => imOp_vectorOuter hu a

theorem imOp_mul_vectorInnerL : imOp m * vectorInnerL u = -(vectorInnerL u * imOp m) :=
  LinearMap.ext fun a => imOp_vectorInner a

theorem conjGenZeroOp_mul_vectorOuterL (hu : u 0 = 0) :
    conjGenZeroOp m * vectorOuterL u = -(vectorOuterL u * conjGenZeroOp m) :=
  LinearMap.ext fun a => conjGenZeroOp_vectorOuter hu a

theorem conjGenZeroOp_mul_vectorInnerL (hu : u 0 = 0) :
    conjGenZeroOp m * vectorInnerL u = -(vectorInnerL u * conjGenZeroOp m) :=
  LinearMap.ext fun a => conjGenZeroOp_vectorInner hu a

end SpatialVector

/-! ## Products of `Re`, `Im`, `ē₀` and the grades -/

theorem imOp_conjGenZeroOp (a : Cl) : imOp m (conjGenZeroOp m a) = reOp m a := by
  rw [conjGenZeroOp_apply, imOp_apply, map_neg, map_add, dotOp_wedgeOp_apply, dotOp_dotOp_apply,
    reOp_apply]
  simp only [↓reduceIte, add_zero]
  abel

theorem reOp_conjGenZeroOp (a : Cl) : reOp m (conjGenZeroOp m a) = -imOp m a := by
  rw [conjGenZeroOp_apply, reOp_apply, imOp_apply, map_neg, map_neg, map_add, map_add,
    dotOp_wedgeOp_apply, dotOp_dotOp_apply]
  simp only [↓reduceIte, add_zero, map_add, map_neg, wedgeOp_wedgeOp_apply, neg_zero, zero_add,
    map_zero]
  abel

theorem conjGenZeroOp_conjGenZeroOp (a : Cl) : conjGenZeroOp m (conjGenZeroOp m a) = -a := by
  change cliffordConj (ι (standardBasisVector 0)) * (cliffordConj (ι (standardBasisVector 0)) * a) = -a
  rw [← mul_assoc, cliffordConj_ι, neg_mul_neg, CliffordAlgebra.ι_sq_scalar,
    euclideanQuadraticForm_standardBasisVector, map_neg, map_one, neg_one_mul]

theorem imOp_reOp (a : Cl) : imOp m (reOp m a) = 0 := dotOp_zero_reOp a

theorem reOp_reOp (a : Cl) : reOp m (reOp m a) = reOp m a :=
  LinearMap.congr_fun (reOp_mul_reOp (m := m)) a

theorem gradeProj_vectorOuter (u : Fin (m + 1) → ℝ) (r : ℕ) (a : Cl) :
    gradeProj (m + 1) (r + 1) (vectorOuter u a) = vectorOuter u (gradeProj (m + 1) r a) :=
  (LinearMap.congr_fun (vectorOuterL_mul_gradeOp (m := m) u r) a).symm

theorem gradeProj_zero_vectorOuter (u : Fin (m + 1) → ℝ) (a : Cl) :
    gradeProj (m + 1) 0 (vectorOuter u a) = 0 :=
  LinearMap.congr_fun (gradeOp_zero_mul_vectorOuterL (m := m) u) a

theorem gradeProj_vectorInner (u : Fin (m + 1) → ℝ) (r : ℕ) (a : Cl) :
    gradeProj (m + 1) r (vectorInner u a) = vectorInner u (gradeProj (m + 1) (r + 1) a) :=
  (LinearMap.congr_fun (vectorInnerL_mul_gradeOp_succ (m := m) u r) a).symm

theorem vectorInner_gradeProj_zero (u : Fin (m + 1) → ℝ) (a : Cl) :
    vectorInner u (gradeProj (m + 1) 0 a) = 0 :=
  LinearMap.congr_fun (vectorInnerL_mul_gradeOp_zero (m := m) u) a

theorem gradeProj_reOp (r : ℕ) (a : Cl) :
    gradeProj (m + 1) r (reOp m a) = reOp m (gradeProj (m + 1) r a) := by
  rw [reOp_apply, reOp_apply, map_add]
  congr 1
  change gradeProj (m + 1) r (vectorOuter (standardBasisVector 0) (vectorInner _ a)) =
    vectorOuter (standardBasisVector 0) (vectorInner _ (gradeProj (m + 1) r a))
  rcases r with _ | r
  · rw [gradeProj_zero_vectorOuter, vectorInner_gradeProj_zero]
    exact (map_zero (vectorOuterL (standardBasisVector (0 : Fin (m + 1))))).symm
  · rw [gradeProj_vectorOuter, gradeProj_vectorInner]

theorem imOp_gradeProj_succ (r : ℕ) (a : Cl) :
    imOp m (gradeProj (m + 1) (r + 1) a) = gradeProj (m + 1) r (imOp m a) :=
  (gradeProj_vectorInner _ r a).symm

theorem imOp_gradeProj_zero (a : Cl) : imOp m (gradeProj (m + 1) 0 a) = 0 :=
  vectorInner_gradeProj_zero _ a

theorem conjGenZeroOp_reOp (a : Cl) :
    conjGenZeroOp m (reOp m a) = -vectorOuter (standardBasisVector 0) (reOp m a) := by
  rw [conjGenZeroOp_apply, dotOp_zero_reOp, add_zero]
  rfl

theorem gradeProj_conjGenZeroOp_reOp (r : ℕ) (a : Cl) :
    gradeProj (m + 1) (r + 1) (conjGenZeroOp m (reOp m a)) =
      conjGenZeroOp m (reOp m (gradeProj (m + 1) r a)) := by
  rw [conjGenZeroOp_reOp, conjGenZeroOp_reOp, map_neg, gradeProj_vectorOuter, gradeProj_reOp]

theorem gradeProj_zero_conjGenZeroOp_reOp (a : Cl) :
    gradeProj (m + 1) 0 (conjGenZeroOp m (reOp m a)) = 0 := by
  rw [conjGenZeroOp_reOp, map_neg, gradeProj_zero_vectorOuter, neg_zero]


/-! ## The lift to the complexified coordinates -/

/-- The complexified coordinates `ℂ^{2^{m+1}}` of `ℂ ⊗ ℝ_{0,m+1}`, in the basis `e_A`. -/
abbrev CliffordC (m : ℕ) := EuclideanSpace ℂ (Finset (Fin (m + 1)))

/-- **A real operator on `ℝ_{0,m+1}` acting on `ℂ ⊗ ℝ_{0,m+1}`**, through its matrix in the basis
`e_A`: a ring homomorphism. -/
def cliffordLift (m : ℕ) :
    Module.End ℝ (EuclideanCliffordAlgebra (m + 1)) →+* (CliffordC m →L[ℂ] CliffordC m) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Finset (Fin (m + 1)))).toRingHom.comp
    ((algebraMap ℝ ℂ).mapMatrix.comp
      (LinearMap.toMatrixAlgEquiv (euclideanCliffordBasis (m + 1))).toRingHom)

theorem cliffordLift_apply (L : Module.End ℝ Cl) :
    cliffordLift m L = Matrix.toEuclideanCLM (𝕜 := ℂ) ((algebraMap ℝ ℂ).mapMatrix
      (LinearMap.toMatrixAlgEquiv (euclideanCliffordBasis (m + 1)) L)) := rfl

theorem cliffordLift_smul (r : ℝ) (L : Module.End ℝ Cl) :
    cliffordLift m (r • L) = (r : ℂ) • cliffordLift m L := by
  have h1 : LinearMap.toMatrixAlgEquiv (euclideanCliffordBasis (m + 1)) (r • L) =
      r • LinearMap.toMatrixAlgEquiv (euclideanCliffordBasis (m + 1)) L := by
    ext A B
    simp [LinearMap.toMatrixAlgEquiv_apply]
  have h2 : (algebraMap ℝ ℂ).mapMatrix
      (r • LinearMap.toMatrixAlgEquiv (euclideanCliffordBasis (m + 1)) L) =
      (r : ℂ) • (algebraMap ℝ ℂ).mapMatrix
        (LinearMap.toMatrixAlgEquiv (euclideanCliffordBasis (m + 1)) L) := by
    ext A B
    simp [Complex.ofReal_mul]
  rw [cliffordLift_apply, cliffordLift_apply, h1, h2, map_smul]

theorem cliffordLift_neg (L : Module.End ℝ Cl) : cliffordLift m (-L) = -cliffordLift m L :=
  map_neg _ _

theorem toMatrixAlgEquiv_mulLeft (a : Cl) (A B : Finset (Fin (m + 1))) :
    LinearMap.toMatrixAlgEquiv (euclideanCliffordBasis (m + 1)) (LinearMap.mulLeft ℝ a) A B =
      cliffordMulCoeff a A B := by
  rw [LinearMap.toMatrixAlgEquiv_apply, euclideanCliffordBasis_eq_monomial]
  rfl

/-- **The adjoint of left multiplication** by `a` is left multiplication by `ā`. -/
theorem star_cliffordLift_mulLeft (a : Cl) :
    star (cliffordLift m (LinearMap.mulLeft ℝ a)) =
      cliffordLift m (LinearMap.mulLeft ℝ (cliffordConj a)) := by
  rw [cliffordLift_apply, cliffordLift_apply, ← map_star]
  congr 1
  ext A B
  simp only [Matrix.star_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    toMatrixAlgEquiv_mulLeft, cliffordMulCoeff_cliffordConj]
  simp

theorem mulLeft_conj_ι_mul_mulLeft_ι (v : Fin (m + 1) → ℝ) :
    LinearMap.mulLeft ℝ (cliffordConj (ι v)) * LinearMap.mulLeft ℝ (ι v) =
      (∑ i, v i ^ 2) • (1 : Module.End ℝ Cl) := by
  ext a : 1
  change cliffordConj (ι v) * (ι v * a) = (∑ i, v i ^ 2) • a
  rw [cliffordConj_ι, neg_mul, ← mul_assoc, CliffordAlgebra.ι_sq_scalar,
    euclideanQuadraticForm_eq_neg_sum, map_neg, neg_mul, neg_neg, ← Algebra.smul_def]

/-- **Left multiplication by a vector `v` scales the norm by `|v|`** on `ℂ ⊗ ℝ_{0,m+1}`. -/
theorem norm_cliffordLift_mulLeft_ι (v : Fin (m + 1) → ℝ) (w : CliffordC m) :
    ‖cliffordLift m (LinearMap.mulLeft ℝ (ι v)) w‖ = √(∑ i, v i ^ 2) * ‖w‖ := by
  set T := cliffordLift m (LinearMap.mulLeft ℝ (ι v))
  have hTT : star T * T = ((∑ i, v i ^ 2 : ℝ) : ℂ) • 1 := by
    rw [star_cliffordLift_mulLeft, ← map_mul, mulLeft_conj_ι_mul_mulLeft_ι, cliffordLift_smul,
      map_one]
  have hin : inner ℂ (T w) (T w) = ((∑ i, v i ^ 2 : ℝ) : ℂ) * inner ℂ w w := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      show (star T) (T w) = (star T * T) w from rfl, hTT]
    simp [inner_smul_right]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hin
  have h2 : ‖T w‖ ^ 2 = (∑ i, v i ^ 2) * ‖w‖ ^ 2 := by
    have h3 := congrArg Complex.re hin
    norm_num at h3
    simpa [← Complex.ofReal_pow] using h3
  have hs : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← Real.sqrt_sq (norm_nonneg (T w)), h2, Real.sqrt_mul hs, Real.sqrt_sq (norm_nonneg w)]

end CliffordAnalysis
