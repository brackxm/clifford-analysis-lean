/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Symmetry.HardyReflection

@[expose] public section

/-!
# Clifford signs of the reflections used in the manuscript

Twisted conjugation by a coordinate generator negates that generator and
fixes all other generators. The monomial action follows by induction over
the actual ordered Clifford product. On an even Clifford value commuting
with the reflecting generator, the action is the identity, so every
coordinate containing that generator vanishes.

For a unit normal in the first four-plane, its Clifford image
anticommutes with the oriented four-blade. The cyclic scalar pairing
then annihilates the four-blade coefficient of every invariant value.
-/

noncomputable section

set_option maxRecDepth 4096

open Set
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperReflectionSigns

open ExistingClifford ExistingPaperDiagonalForm ExistingPaperHardyReflection

variable {m : ℕ}

/-- The Clifford generator `e_j` of the `j`-th coordinate direction. -/
def coordinateGenerator (j : Fin m) : EuclideanCliffordAlgebra m :=
  CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector j)

theorem coordinateGenerator_sq (j : Fin m) :
    coordinateGenerator j * coordinateGenerator j = -1 :=
  gen_mul_gen_self j

theorem coordinateGenerator_anticommute {i j : Fin m} (h : i ≠ j) :
    coordinateGenerator i * coordinateGenerator j =
      -(coordinateGenerator j * coordinateGenerator i) :=
  ι_standardBasisVector_mul_comm h

/-- The Clifford automorphism induced by a coordinate hyperplane
reflection, written as twisted conjugation. -/
def coordinateFlip (j : Fin m) :
    EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m where
  toFun a := coordinateGenerator j *
    CliffordAlgebra.involute (Q := euclideanQuadraticForm m) a * (-coordinateGenerator j)
  map_add' a b := by rw [map_add,mul_add,add_mul]
  map_smul' c a := by
    change coordinateGenerator j * CliffordAlgebra.involute (c • a) *
      (-coordinateGenerator j) = c • (coordinateGenerator j *
      CliffordAlgebra.involute a * (-coordinateGenerator j))
    rw [map_smul,mul_smul_comm,smul_mul_assoc]

theorem coordinateFlip_apply (j : Fin m) (a : EuclideanCliffordAlgebra m) :
    coordinateFlip j a = coordinateGenerator j *
      CliffordAlgebra.involute a * (-coordinateGenerator j) := rfl

theorem coordinateFlip_one (j : Fin m) :
    coordinateFlip j (1 : EuclideanCliffordAlgebra m) = 1 := by
  rw [coordinateFlip_apply,map_one,mul_one,mul_neg,coordinateGenerator_sq,neg_neg]

theorem coordinateFlip_mul (j : Fin m) (a b : EuclideanCliffordAlgebra m) :
    coordinateFlip j (a*b) = coordinateFlip j a * coordinateFlip j b := by
  let G := coordinateGenerator j
  have hG : (-G)*G = 1 := by
    rw [neg_mul,show G*G = -1 from coordinateGenerator_sq j,neg_neg]
  simp only [coordinateFlip_apply,map_mul]
  change G * (CliffordAlgebra.involute a * CliffordAlgebra.involute b) * (-G) =
    (G * CliffordAlgebra.involute a * (-G)) *
      (G * CliffordAlgebra.involute b * (-G))
  calc
    _ = G * CliffordAlgebra.involute a * ((-G)*G) *
        CliffordAlgebra.involute b * (-G) := by rw [hG,mul_one]; noncomm_ring
    _ = _ := by noncomm_ring

theorem coordinateFlip_generator (j i : Fin m) :
    coordinateFlip j (coordinateGenerator i) =
      (if j = i then (-1 : ℝ) else 1) • coordinateGenerator i := by
  have h : coordinateFlip j (coordinateGenerator i) =
      coordinateGenerator j * coordinateGenerator i * coordinateGenerator j := by
    rw [coordinateFlip_apply,show CliffordAlgebra.involute (coordinateGenerator i) =
      -coordinateGenerator i from CliffordAlgebra.involute_ι _]
    simp only [mul_neg,neg_mul,neg_neg]
  rw [h]
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl,coordinateGenerator_sq,neg_one_mul,neg_one_smul]
  · rw [ite_eq_right hji,one_smul,coordinateGenerator_anticommute hji,
      neg_mul,mul_assoc,coordinateGenerator_sq,mul_neg,mul_one,neg_neg]

/-- Exact sign of every actual Clifford monomial under the coordinate
reflection, without a grade-restriction assumption. -/
theorem coordinateFlip_monomial (j : Fin m) (T : Finset (Fin m)) :
    coordinateFlip j (euclideanCliffordMonomial m T) =
      (if j ∈ T then (-1 : ℝ) else 1) • euclideanCliffordMonomial m T := by
  classical
  induction T using Finset.induction_on_min with
  | empty => simp [euclideanCliffordMonomial_empty,coordinateFlip_one]
  | insert i T hi ih =>
    have hn : i ∉ T := fun h => (lt_irrefl i) (hi i h)
    rw [euclideanCliffordMonomial_insert_of_lt hi hn,coordinateFlip_mul]
    change coordinateFlip j (coordinateGenerator i) *
        coordinateFlip j (euclideanCliffordMonomial m T) =
      (if j ∈ insert i T then (-1 : ℝ) else 1) •
        (coordinateGenerator i * euclideanCliffordMonomial m T)
    rw [coordinateFlip_generator,ih,smul_mul_assoc,mul_smul_comm,smul_smul]
    by_cases hji : j = i
    · subst j
      simp [hn]
    · simp [Finset.mem_insert,hji]

/-- The coordinate action follows from the actual complete monomial basis. -/
theorem coordinateFlip_coordinate (j : Fin m) (a : EuclideanCliffordAlgebra m)
    (T : Finset (Fin m)) :
    euclideanCliffordCoordinateEquiv m (coordinateFlip j a) T =
      (if j ∈ T then (-1 : ℝ) else 1) * euclideanCliffordCoordinateEquiv m a T := by
  classical
  let c := euclideanCliffordCoordinateEquiv m a
  have ha : a = ∑ A : Finset (Fin m), c A • euclideanCliffordMonomial m A :=
    (sum_coord_smul_euclideanCliffordMonomial a).symm
  conv_lhs => rw [ha]
  -- Apply the reflection to the monomial before changing its representation
  -- to the basis vector: otherwise simp rewrites the argument of the flip first.
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [coordinateFlip_monomial]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,
    ← euclideanCliffordBasis_eq_monomial,euclideanCliffordCoordinateEquiv_basis_apply]
  rw [Finset.sum_eq_single T]
  · simp [c,mul_comm]
  · intro A _ hAT
    simp [hAT]
  · intro hT
    exact (hT (Finset.mem_univ T)).elim

/-- On an even value, commuting with a coordinate generator is exactly
the invariance needed to kill every monomial containing that generator. -/
theorem coordinate_zero_of_even_commutes (j : Fin m)
    {a : EuclideanCliffordAlgebra m}
    (heven : CliffordAlgebra.involute a = a)
    (hc : Commute (coordinateGenerator j) a)
    {T : Finset (Fin m)} (hj : j ∈ T) :
    euclideanCliffordCoordinateEquiv m a T = 0 := by
  have hfix : coordinateFlip j a = a := by
    rw [coordinateFlip_apply,heven,hc.eq,mul_assoc,mul_neg,coordinateGenerator_sq,
      neg_neg,mul_one]
  have h := coordinateFlip_coordinate j a T
  rw [hfix,ite_eq_left hj,neg_one_mul] at h
  linarith

theorem mem_firstFourBlade_iff (hm : 4 ≤ m) (j : Fin m) :
    j ∈ firstFourBlade m hm ↔ j.val < 4 := by
  classical
  rw [firstFourBlade,Finset.mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact i.isLt
  · intro hj
    exact ⟨⟨j.val,hj⟩,Finset.mem_univ _,Fin.ext rfl⟩

theorem involute_bladeFour (hm : 4 ≤ m) :
    CliffordAlgebra.involute (bladeFour m hm) = bladeFour m hm := by
  unfold bladeFour
  rw [involute_euclideanCliffordMonomial,firstFourBlade_card]
  norm_num

/-- Every generator in the first four-plane anticommutes with its
oriented four-blade. -/
theorem generator_anticommutes_bladeFour (hm : 4 ≤ m) (j : Fin m)
    (hj : j ∈ firstFourBlade m hm) :
    coordinateGenerator j * bladeFour m hm =
      -(bladeFour m hm * coordinateGenerator j) := by
  let G := coordinateGenerator j
  let J := bladeFour m hm
  have h := coordinateFlip_monomial j (firstFourBlade m hm)
  rw [ite_eq_left hj,neg_one_smul] at h
  change coordinateFlip j J = -J at h
  rw [coordinateFlip_apply,show CliffordAlgebra.involute J = J from involute_bladeFour hm] at h
  change G * J * (-G) = -J at h
  change G * J = -(J * G)
  calc
    G * J = (G * J * (-G)) * G := by
      rw [mul_assoc (G*J),neg_mul,show G*G = -1 from coordinateGenerator_sq j,neg_neg,mul_one]
    _ = -(J * G) := by rw [h,neg_mul]

/-- The same anticommutation for an arbitrary vector supported on the
first four coordinates, by linearity of the actual vector embedding. -/
theorem normal_anticommutes_bladeFour (hm : 4 ≤ m) (w : EuclideanPoint m)
    (hsupp : ∀ j : Fin m, j ∉ firstFourBlade m hm → w j = 0) :
    normalBlade w * bladeFour m hm = -(bladeFour m hm * normalBlade w) := by
  unfold normalBlade
  rw [ι_eq_sum_smul_generator]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change w j • (coordinateGenerator j * bladeFour m hm) =
    -(w j • (bladeFour m hm * coordinateGenerator j))
  by_cases hj : j ∈ firstFourBlade m hm
  · rw [generator_anticommutes_bladeFour hm j hj,smul_neg]
  · simp [hsupp j hj]

/-- The cyclic scalar pairing annihilates the selected coefficient if
the Clifford value is fixed by reflection in a unit normal in the plane.
The sign is a consequence of anticommutation, not a determinant axiom. -/
theorem gradeFour_zero_of_normal_invariance (hm : 4 ≤ m)
    (w : EuclideanPoint m) (hw : ∑ j, w j ^ 2 = 1)
    (hsupp : ∀ j : Fin m, j ∉ firstFourBlade m hm → w j = 0)
    (a : EuclideanCliffordAlgebra m)
    (hfix : a = cliffordConj (normalBlade w) * a * normalBlade w) :
    gradeFourCoefficient m hm a = 0 := by
  let J := bladeFour m hm
  let W := normalBlade w
  have hanti : W * J = -(J * W) := normal_anticommutes_bladeFour hm w hsupp
  have hflip : W * J * cliffordConj W = -J := by
    rw [hanti,neg_mul,mul_assoc,show W * cliffordConj W = 1 from normalBlade_mul_conj w hw,
      mul_one]
  have h : cliffordScalarCoord m (J*a) = -cliffordScalarCoord m (J*a) := calc
    _ = cliffordScalarCoord m (J * (cliffordConj W * a * W)) :=
      congrArg (fun x => cliffordScalarCoord m (J*x)) hfix
    _ = cliffordScalarCoord m ((J * cliffordConj W * a) * W) := by
      congr 1
      noncomm_ring
    _ = cliffordScalarCoord m (W * (J * cliffordConj W * a)) :=
      cliffordScalarCoord_mul_comm _ _
    _ = cliffordScalarCoord m ((W * J * cliffordConj W) * a) := by
      congr 1
      noncomm_ring
    _ = _ := by rw [hflip,neg_mul,map_neg]
  rw [gradeFourCoefficient_apply,euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord]
  change cliffordScalarCoord m (cliffordConj J * a) = 0
  rw [show cliffordConj J = J from cliffordConj_bladeFour m hm]
  linarith

end CliffordAnalysis.SzegoDiagonals.ExistingPaperReflectionSigns
