/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeHarmonicForms
public import CliffordAnalysis.Spherical.MonogenicCommutant

/-!
# The orthogonal group on polynomial forms

[DLS11, Theorem 2] lets `O(m)` act on the polynomial forms `P^s_k` (the `Cl^s_m`-valued homogeneous
polynomials of `Spherical/HodgeHarmonicForms.lean`) by `(A · P)(x) = Λ(A) P(A⁻¹ x)`, `Λ(A)` the
automorphism of `Cl_{0,m}` induced by `A`, and Theorem 2 of the source is about this action on the
spaces `H^s_k` of the Hodge–de Rham system. This file sets it up:

* `cliffordOrthogonalAut A = Λ(A)` (`CliffordAlgebra.map` of the isometry
  `orthogonalFormIsometry A`), multiplicative (`cliffordOrthogonalAut_mul`), commuting with the
  involution, the reversion and the conjugation, with `u ∧` and `u ·`
  (`cliffordOrthogonalAut_vectorOuter`, `cliffordOrthogonalAut_vectorInner`), preserving the grades
  (`cliffordOrthogonalAut_mem_euclideanGrade`) and the scalar product `[ā b]₀`
  (`cliffordScalarCoord_cliffordConj_cliffordOrthogonalAut_mul`); `Λ(A) e_N = det(A) e_N`
  (`cliffordOrthogonalAut_euclideanPseudoscalar`), and for `s ∈ Spin(m)`,
  `Λ(A_s⁻¹) a = s a s̄` (`cliffordOrthogonalAut_spinOrthogonal_inv`);
* `formOrthogonalAction A`, the action on Clifford polynomials, a monoid homomorphism
  (`formOrthogonalActionHom`), realized as `x ↦ Λ(A) P(A⁻¹ x)`
  (`cliffordPolynomialRealize_formOrthogonalAction`); the conjugation `spinConj s` of the library is
  the action of `(spinOrthogonal s)⁻¹` (`spinConj_eq_formOrthogonalAction`);
* **equivariance**: the action commutes with `d`, `d*`, `x ∧`, `x ·`, `|x|²`, `x`, `∂`, `Δ` and the
  map `w` of the Hodge decomposition (`diracOuterOn_formOrthogonalAction`,
  `diracInnerOn_formOrthogonalAction`, `positionOuterOn_formOrthogonalAction`,
  `positionInnerOn_formOrthogonalAction`, `polynomialRadiusSq_formOrthogonalAction`,
  `polynomialPosition_formOrthogonalAction`, `polynomialDirac_formOrthogonalAction`,
  `polynomialLaplacian_formOrthogonalAction`, `hodgeWMap_formOrthogonalAction`), and maps `P^s_k`
  and `H^s_k` onto themselves (`formOrthogonalAction_mem_formPolynomials`,
  `map_formOrthogonalAction_hodgeDeRham`);
* **the Hodge star** `⋆P = P e_N`: `⋆(A · P) = det(A) A · (⋆P)`
  (`formOrthogonalAction_polynomialRightMul_euclideanPseudoscalar`), `⋆⋆ = ±1`, and
  `hodgeStarEquiv : H^s_k ≃ H^{m−s}_k`, `s ≤ m`, intertwining `A ·` with `det(A) A ·`
  (`hodgeStarEquiv_formOrthogonalAction`);
* the extreme degrees: `H^0_k = H^m_k = 0` for `k ≥ 1` (`hodgeDeRhamSubmodule_zero_left_eq_bot`,
  `hodgeDeRhamSubmodule_self_eq_bot`), `H^0_0 = ℝ` with the trivial action and `H^m_0 = ℝ e_N` with
  the action `det A` (`mem_hodgeDeRham_zero_zero_iff`,
  `formOrthogonalAction_of_mem_hodgeDeRham_zero_zero`, `mem_hodgeDeRham_self_zero_iff`,
  `formOrthogonalAction_of_mem_hodgeDeRham_self_zero`).

## The argument

`Λ(A)` is an algebra map sending vectors to vectors, so it commutes with the involution and
`Λ(A)(u ∧ a) = A u ∧ Λ(A) a`; `e_S` is an iterated outer product, which gives the grades. An
operator `∑ᵢ ψ(eᵢ) ∂ᵢ` or `∑ᵢ xᵢ ψ(eᵢ)` with `Λ(A) ψ(u) = ψ(A u) Λ(A)` (`IsCovariantFamily`)
commutes with the action by the chain rule `∂ᵢ (P ∘ A⁻¹) = ∑ⱼ Aᵢⱼ (∂ⱼ P) ∘ A⁻¹` and the
orthonormality of the rows (`formOrthogonalAction_sum_polyPartial`,
`formOrthogonalAction_sum_polyCoordMul`); `ψ(u)` is `u ·`, `u ∧` or left multiplication by `u`.
 For `det A = 1`,
`A = A_s⁻¹` (`exists_spinOrthogonal_eq`) and `s e_N s̄ = e_N`; the reflection in `e₀^⊥` negates
`e_N`.

See the reference key in `references.md`.

-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## The automorphism `Λ(A)` of `Cl_{0,m}` -/

/-- `Q(A v) = Q(v)` for `A ∈ O(m)`. -/
theorem euclideanQuadraticForm_linearSubstMap (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (v : Fin m → ℝ) :
    euclideanQuadraticForm m (linearSubstMap (orthogonalMatrix A) v) =
      euclideanQuadraticForm m v := by
  rw [euclideanQuadraticForm_eq_neg_sum, euclideanQuadraticForm_eq_neg_sum]
  exact congrArg Neg.neg (euclideanNormSq_linearSubstMap A v)

/-- `A ∈ O(m)` as an isometry of the quadratic form, `v ↦ A v`. -/
def orthogonalFormIsometry (A : Matrix.orthogonalGroup (Fin m) ℝ) :
    (euclideanQuadraticForm m).Isometry (euclideanQuadraticForm m) where
  toLinearMap := (linearSubstMap (orthogonalMatrix A)).toLinearMap
  map_app' := euclideanQuadraticForm_linearSubstMap A

/-- **`Λ(A)`**: the algebra automorphism of `Cl_{0,m}` extending `v ↦ A v`, `A ∈ O(m)`. -/
def cliffordOrthogonalAut (A : Matrix.orthogonalGroup (Fin m) ℝ) :
    EuclideanCliffordAlgebra m →ₐ[ℝ] EuclideanCliffordAlgebra m :=
  CliffordAlgebra.map (orthogonalFormIsometry A)

/-- `Λ(A) v = A v` on vectors. -/
@[simp]
theorem cliffordOrthogonalAut_ι (A : Matrix.orthogonalGroup (Fin m) ℝ) (v : Fin m → ℝ) :
    cliffordOrthogonalAut A (ιₘ v) = ιₘ (linearSubstMap (orthogonalMatrix A) v) :=
  CliffordAlgebra.map_apply_ι _ v

/-- `Λ(A) eⱼ = ∑ᵢ Aᵢⱼ eᵢ`. -/
private theorem cliffordOrthogonalAut_generator (A : Matrix.orthogonalGroup (Fin m) ℝ) (j : Fin m) :
    cliffordOrthogonalAut A (euclideanCliffordGenerator j) =
      ∑ i, orthogonalMatrix A i j • euclideanCliffordGenerator i := by
  classical
  rw [euclideanCliffordGenerator, cliffordOrthogonalAut_ι, ι_eq_sum_smul_generator]
  refine sum_congr rfl fun i _ => ?_
  rw [linearSubstMap_apply, sum_eq_single j]
  · simp [standardBasisVector, euclideanCliffordGenerator]
  · intro k _ hk
    simp [standardBasisVector, hk]
  · simp

/-- `Λ(1) = id`. -/
private theorem cliffordOrthogonalAut_one (a : EuclideanCliffordAlgebra m) :
    cliffordOrthogonalAut 1 a = a := by
  have h : cliffordOrthogonalAut (1 : Matrix.orthogonalGroup (Fin m) ℝ) = AlgHom.id ℝ _ :=
    CliffordAlgebra.hom_ext (LinearMap.ext fun v => by
      simp [orthogonalMatrix_one, linearSubstMap_idMatrix])
  rw [h, AlgHom.id_apply]

/-- `Λ(A B) = Λ(A) Λ(B)`. -/
theorem cliffordOrthogonalAut_mul (A B : Matrix.orthogonalGroup (Fin m) ℝ)
    (a : EuclideanCliffordAlgebra m) :
    cliffordOrthogonalAut (A * B) a = cliffordOrthogonalAut A (cliffordOrthogonalAut B a) := by
  have h : cliffordOrthogonalAut (A * B) =
      (cliffordOrthogonalAut A).comp (cliffordOrthogonalAut B) :=
    CliffordAlgebra.hom_ext (LinearMap.ext fun v => by
      simp [orthogonalMatrix_mul, linearSubstMap_matrixMul])
  rw [h, AlgHom.comp_apply]

/-- `Λ(A⁻¹) Λ(A) = id`. -/
theorem cliffordOrthogonalAut_inv_apply (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (a : EuclideanCliffordAlgebra m) :
    cliffordOrthogonalAut A⁻¹ (cliffordOrthogonalAut A a) = a := by
  rw [← cliffordOrthogonalAut_mul, inv_mul_cancel, cliffordOrthogonalAut_one]

/-- `Λ(A) Λ(A⁻¹) = id`. -/
theorem cliffordOrthogonalAut_apply_inv (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (a : EuclideanCliffordAlgebra m) :
    cliffordOrthogonalAut A (cliffordOrthogonalAut A⁻¹ a) = a := by
  rw [← cliffordOrthogonalAut_mul, mul_inv_cancel, cliffordOrthogonalAut_one]

/-- `Λ(A)` commutes with the main involution. -/
private theorem cliffordOrthogonalAut_involute (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (a : EuclideanCliffordAlgebra m) :
    cliffordOrthogonalAut A (CliffordAlgebra.involute a) =
      CliffordAlgebra.involute (cliffordOrthogonalAut A a) := by
  have h : (cliffordOrthogonalAut A).comp CliffordAlgebra.involute =
      CliffordAlgebra.involute.comp (cliffordOrthogonalAut A) :=
    CliffordAlgebra.hom_ext (LinearMap.ext fun v => by simp)
  exact DFunLike.congr_fun h a

/-- `Λ(A)` commutes with the reversion. -/
private theorem cliffordOrthogonalAut_reverse (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (a : EuclideanCliffordAlgebra m) :
    cliffordOrthogonalAut A (CliffordAlgebra.reverse a) =
      CliffordAlgebra.reverse (cliffordOrthogonalAut A a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v => simp
  | mul a b ha hb =>
    rw [CliffordAlgebra.reverse.map_mul, map_mul, map_mul, ha, hb, CliffordAlgebra.reverse.map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- `Λ(A)` commutes with the Clifford conjugation. -/
private theorem cliffordOrthogonalAut_cliffordConj (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (a : EuclideanCliffordAlgebra m) :
    cliffordOrthogonalAut A (cliffordConj a) = cliffordConj (cliffordOrthogonalAut A a) := by
  rw [cliffordConj_apply, cliffordConj_apply, cliffordOrthogonalAut_reverse,
    cliffordOrthogonalAut_involute]

/-- **`Λ(A)(u ∧ a) = A u ∧ Λ(A) a`.** -/
theorem cliffordOrthogonalAut_vectorOuter (A : Matrix.orthogonalGroup (Fin m) ℝ) (u : Fin m → ℝ)
    (a : EuclideanCliffordAlgebra m) :
    cliffordOrthogonalAut A (vectorOuter u a) =
      vectorOuter (linearSubstMap (orthogonalMatrix A) u) (cliffordOrthogonalAut A a) := by
  rw [vectorOuter, vectorOuter, map_smul, map_add, map_mul, map_mul, cliffordOrthogonalAut_involute,
    cliffordOrthogonalAut_ι]

/-- **`Λ(A)(u · a) = A u · Λ(A) a`.** -/
theorem cliffordOrthogonalAut_vectorInner (A : Matrix.orthogonalGroup (Fin m) ℝ) (u : Fin m → ℝ)
    (a : EuclideanCliffordAlgebra m) :
    cliffordOrthogonalAut A (vectorInner u a) =
      vectorInner (linearSubstMap (orthogonalMatrix A) u) (cliffordOrthogonalAut A a) := by
  rw [vectorInner, vectorInner, map_smul, map_sub, map_mul, map_mul, cliffordOrthogonalAut_involute,
    cliffordOrthogonalAut_ι]

/-- `Λ(A)` maps the monomial `e_S` to an `#S`-vector. -/
private theorem cliffordOrthogonalAut_monomial_mem_euclideanGrade (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (S : Finset (Fin m)) :
    cliffordOrthogonalAut A (euclideanCliffordMonomial m S) ∈ euclideanGrade m S.card := by
  induction S using Finset.induction_on_min with
  | empty => simpa using euclideanCliffordMonomial_mem_euclideanGrade (n := m) ∅
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    have h := vectorOuter_gen_monomial (n := m) a S
    rw [ite_eq_right haS] at h
    rw [euclideanCliffordMonomial_insert_of_lt ha haS, ← h, cliffordOrthogonalAut_vectorOuter,
      card_insert_of_notMem haS]
    exact vectorOuter_mem_euclideanGrade _ ih

/-- **`Λ(A)` preserves the grades.** -/
theorem cliffordOrthogonalAut_mem_euclideanGrade (A : Matrix.orthogonalGroup (Fin m) ℝ) {r : ℕ}
    {a : EuclideanCliffordAlgebra m} (ha : a ∈ euclideanGrade m r) :
    cliffordOrthogonalAut A a ∈ euclideanGrade m r := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S, hS, rfl⟩ := hx
    rw [euclideanCliffordBasis_eq_monomial]
    exact (show S.card = r from hS) ▸ cliffordOrthogonalAut_monomial_mem_euclideanGrade A S
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- **`Λ(A)` keeps the scalar part**: `[Λ(A) a]₀ = [a]₀`. -/
theorem cliffordScalarCoord_cliffordOrthogonalAut (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (a : EuclideanCliffordAlgebra m) :
    cliffordScalarCoord m (cliffordOrthogonalAut A a) = cliffordScalarCoord m a := by
  classical
  conv_lhs => rw [← (euclideanCliffordBasis m).sum_repr a]
  conv_rhs => rw [← (euclideanCliffordBasis m).sum_repr a]
  simp only [map_sum, map_smul]
  refine sum_congr rfl fun S _ => ?_
  congr 1
  rw [euclideanCliffordBasis_eq_monomial, cliffordScalarCoord_euclideanCliffordMonomial]
  rcases eq_or_ne S ∅ with rfl | hS
  · simp
  · rw [ite_eq_right hS]
    exact repr_eq_zero_of_mem_euclideanGrade (cliffordOrthogonalAut_monomial_mem_euclideanGrade A S)
      (by rw [card_empty]; exact (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS)).ne)

/-- **`Λ(A)` is orthogonal for `[ā b]₀`.** -/
theorem cliffordScalarCoord_cliffordConj_cliffordOrthogonalAut_mul
    (A : Matrix.orthogonalGroup (Fin m) ℝ) (a b : EuclideanCliffordAlgebra m) :
    cliffordScalarCoord m (cliffordConj (cliffordOrthogonalAut A a) * cliffordOrthogonalAut A b) =
      cliffordScalarCoord m (cliffordConj a * b) := by
  rw [← cliffordOrthogonalAut_cliffordConj, ← map_mul, cliffordScalarCoord_cliffordOrthogonalAut]

/-- `∑ᵢ (A⁻¹)ⱼᵢ eᵢ = A eⱼ`. -/
private theorem sum_orthogonalMatrix_inv_smul (A : Matrix.orthogonalGroup (Fin m) ℝ) (j : Fin m) :
    ∑ i, orthogonalMatrix A⁻¹ j i • standardBasisVector i =
      linearSubstMap (orthogonalMatrix A) (standardBasisVector j) := by
  classical
  funext l
  rw [linearSubstMap_apply, Finset.sum_apply, sum_eq_single l, sum_eq_single j]
  · simp [standardBasisVector, orthogonalMatrix_inv_apply]
  · intro k _ hk
    simp [standardBasisVector, hk]
  · simp
  · intro k _ hk
    simp [standardBasisVector, Ne.symm hk]
  · simp

/-- `∑ᵢ (A⁻¹)ᵢₖ (A eᵢ) = eₖ`, the rows of `A` being orthonormal. -/
private theorem sum_orthogonalMatrix_inv_smul_linearSubstMap (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (k : Fin m) :
    ∑ i, orthogonalMatrix A⁻¹ i k • linearSubstMap (orthogonalMatrix A) (standardBasisVector i) =
      standardBasisVector k := by
  classical
  have hrow := of_mem_orthogonalGroup_iff.1 (show Matrix.of (orthogonalMatrix A) ∈ _ from A.2)
  funext l
  rw [Finset.sum_apply]
  have h : ∀ i, linearSubstMap (orthogonalMatrix A) (standardBasisVector i) l =
      orthogonalMatrix A l i := fun i => by
    rw [linearSubstMap_apply, sum_eq_single i]
    · simp [standardBasisVector]
    · intro j _ hj
      simp [standardBasisVector, hj]
    · simp
  simp only [Pi.smul_apply, h, orthogonalMatrix_inv_apply, smul_eq_mul]
  rw [hrow k l]
  simp [standardBasisVector, Pi.single_apply, eq_comm]

/-- **`Λ(A_s⁻¹)` is the conjugation by `s`**, `s ∈ Spin(m)`: `Λ((spinOrthogonal s)⁻¹) a = s a s̄`.
-/
theorem cliffordOrthogonalAut_spinOrthogonal_inv (s : spinGroup (euclideanQuadraticForm m))
    (a : EuclideanCliffordAlgebra m) :
    cliffordOrthogonalAut (spinOrthogonal s)⁻¹ a =
      (s : EuclideanCliffordAlgebra m) * a * star (s : EuclideanCliffordAlgebra m) := by
  have hss : (s : EuclideanCliffordAlgebra m) * star (s : EuclideanCliffordAlgebra m) = 1 :=
    spinGroup.mul_star_self_of_mem s.2
  have hs's : star (s : EuclideanCliffordAlgebra m) * s = 1 := spinGroup.coe_star_mul_self s
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
      hss]
  | ι v =>
    rw [cliffordOrthogonalAut_ι, ι_eq_sum_smul_generator, ι_eq_sum_smul_generator (n := m) v,
      Finset.mul_sum, Finset.sum_mul]
    have hrow : ∀ k, (s : EuclideanCliffordAlgebra m) * (v k • ιₘ (standardBasisVector k)) *
        star (s : EuclideanCliffordAlgebra m) =
          ∑ i, (v k * spinMatrix s k i) • ιₘ (standardBasisVector i) := fun k => by
      have h := spinMatrix_spec s k
      change _ = (s : EuclideanCliffordAlgebra m) * _ * star (s : EuclideanCliffordAlgebra m) at h
      rw [mul_smul_comm, smul_mul_assoc, ← h, Finset.smul_sum]
      simp only [smul_smul]
    rw [Finset.sum_congr rfl fun k _ => hrow k, Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, linearSubstMap_apply]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [orthogonalMatrix_inv_apply, orthogonalMatrix_spinOrthogonal, mul_comm]
  | mul a b ha hb =>
    rw [map_mul, ha, hb]
    calc (s : EuclideanCliffordAlgebra m) * a * star (s : EuclideanCliffordAlgebra m) *
          ((s : EuclideanCliffordAlgebra m) * b * star (s : EuclideanCliffordAlgebra m))
        = (s : EuclideanCliffordAlgebra m) * a * (star (s : EuclideanCliffordAlgebra m) * s) * b *
            star (s : EuclideanCliffordAlgebra m) := by noncomm_ring
      _ = _ := by rw [hs's, mul_one, mul_assoc (s : EuclideanCliffordAlgebra m)]
  | add a b ha hb => rw [map_add, ha, hb, mul_add, add_mul]

/-- `Λ(A)` on a monomial when it maps every generator to `±` itself. -/
private theorem cliffordOrthogonalAut_monomial_of_generator (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (ε : Fin m → ℝ)
    (h : ∀ i, cliffordOrthogonalAut A (euclideanCliffordGenerator i) =
      ε i • euclideanCliffordGenerator i)
    (S : Finset (Fin m)) :
    cliffordOrthogonalAut A (euclideanCliffordMonomial m S) =
      (∏ i ∈ S, ε i) • euclideanCliffordMonomial m S := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (ha a h)
    rw [euclideanCliffordMonomial_insert_of_lt ha haS, map_mul, ih, prod_insert haS]
    erw [h a]
    rw [smul_mul_smul_comm]
    rfl

/-- The reflection in `e_j^⊥`, `x ↦ x − 2 xⱼ eⱼ`, as an element of `O(m)`. -/
def coordinateReflection (j : Fin m) : Matrix.orthogonalGroup (Fin m) ℝ :=
  reflectionOrthogonal (sum_standardBasisVector_sq j)

/-- The reflection in `e_j^⊥` on the generators: `eⱼ ↦ −eⱼ`, `eᵢ ↦ eᵢ`. -/
theorem cliffordOrthogonalAut_coordinateReflection_generator (j i : Fin m) :
    cliffordOrthogonalAut (coordinateReflection j) (euclideanCliffordGenerator i) =
      (if i = j then -1 else 1 : ℝ) • euclideanCliffordGenerator i := by
  classical
  rw [euclideanCliffordGenerator, cliffordOrthogonalAut_ι, coordinateReflection,
    orthogonalMatrix_reflectionOrthogonal]
  have hv : linearSubstMap (reflectionMatrix (standardBasisVector j)) (standardBasisVector i) =
      (if i = j then -1 else 1 : ℝ) • standardBasisVector (n := m) i := by
    funext l
    rw [linearSubstMap_apply, sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        by_cases hl : l = i
        · subst hl; simp [reflectionMatrix, standardBasisVector]; norm_num
        · simp [reflectionMatrix, standardBasisVector, hl]
      · by_cases hl : l = i
        · subst hl; simp [reflectionMatrix, standardBasisVector, hij]
        · simp [reflectionMatrix, standardBasisVector, hl, hij]
    · intro k _ hk
      simp [standardBasisVector, hk]
    · simp
  rw [hv, map_smul]

/-- **`Λ` of the reflection in `e_j^⊥` on monomials**: `e_S ↦ (−1)^{[j ∈ S]} e_S`. -/
theorem cliffordOrthogonalAut_coordinateReflection_monomial (j : Fin m) (S : Finset (Fin m)) :
    cliffordOrthogonalAut (coordinateReflection j) (euclideanCliffordMonomial m S) =
      (if j ∈ S then -1 else 1 : ℝ) • euclideanCliffordMonomial m S := by
  classical
  rw [cliffordOrthogonalAut_monomial_of_generator _ _
    (cliffordOrthogonalAut_coordinateReflection_generator j) S]
  congr 1
  split_ifs with hj
  · rw [prod_ite_eq' S j (fun _ => (-1 : ℝ)), ite_eq_left_iff.2 (fun h => absurd hj h)]
  · rw [prod_ite_eq' S j (fun _ => (-1 : ℝ)), ite_eq_right hj]

/-- `det A⁻¹ = det A` on `O(m)`. -/
private theorem det_orthogonal_inv (A : Matrix.orthogonalGroup (Fin m) ℝ) :
    ((A⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).det =
      (A : Matrix (Fin m) (Fin m) ℝ).det := by
  have h := congrArg (fun B : Matrix.orthogonalGroup (Fin m) ℝ =>
    (B : Matrix (Fin m) (Fin m) ℝ).det) (mul_inv_cancel A)
  simp only [Submonoid.coe_mul, Matrix.det_mul, OneMemClass.coe_one, Matrix.det_one] at h
  rcases det_orthogonalGroup_eq_one_or A with h1 | h1 <;> rw [h1] at h ⊢ <;> linarith

/-- **`Λ(A) e_N = det(A) e_N`**: rotations fix the pseudoscalar, reflections negate it. -/
theorem cliffordOrthogonalAut_euclideanPseudoscalar (A : Matrix.orthogonalGroup (Fin m) ℝ) :
    cliffordOrthogonalAut A (euclideanPseudoscalar m) =
      (A : Matrix (Fin m) (Fin m) ℝ).det • euclideanPseudoscalar m := by
  have hrot : ∀ B : Matrix.orthogonalGroup (Fin m) ℝ, (B : Matrix (Fin m) (Fin m) ℝ).det = 1 →
      cliffordOrthogonalAut B (euclideanPseudoscalar m) = euclideanPseudoscalar m := by
    intro B hB
    obtain ⟨s, hs⟩ := exists_spinOrthogonal_eq B⁻¹ (by rw [det_orthogonal_inv, hB])
    rw [show B = (spinOrthogonal s)⁻¹ by rw [hs, inv_inv], cliffordOrthogonalAut_spinOrthogonal_inv,
      ← (commute_euclideanPseudoscalar_of_mem_even (spinGroup.mem_even s.2)).eq, mul_assoc,
      spinGroup.mul_star_self_of_mem s.2, mul_one]
  rcases det_orthogonalGroup_eq_one_or A with h1 | h1
  · rw [hrot A h1, h1, one_smul]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Matrix.det_isEmpty] at h1; norm_num at h1
    set R := coordinateReflection (⟨0, hm⟩ : Fin m)
    have hR : (R : Matrix (Fin m) (Fin m) ℝ).det = -1 :=
      det_reflectionMatrix (sum_standardBasisVector_sq _)
    have hRA : ((R⁻¹ * A : Matrix.orthogonalGroup (Fin m) ℝ) :
        Matrix (Fin m) (Fin m) ℝ).det = 1 := by
      rw [Submonoid.coe_mul, Matrix.det_mul, det_orthogonal_inv, hR, h1]; norm_num
    rw [h1, show cliffordOrthogonalAut A (euclideanPseudoscalar m) =
        cliffordOrthogonalAut R (cliffordOrthogonalAut (R⁻¹ * A) (euclideanPseudoscalar m)) by
          rw [← cliffordOrthogonalAut_mul, mul_inv_cancel_left], hrot _ hRA,
      cliffordOrthogonalAut_coordinateReflection_monomial,
      ite_eq_left_iff.2 (fun h => absurd (mem_univ _) h)]

/-! ## The action on polynomial forms -/

/-- The coefficient map commutes with a substitution. -/
private theorem polyCoeffMap_cliffordLinearSubst
    (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) (B : Fin m → Fin m → ℝ)
    (P : CliffordPolynomial m) :
    polyCoeffMap L (cliffordLinearSubst B P) = cliffordLinearSubst B (polyCoeffMap L P) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p => rfl
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]

/-- **The action of `O(m)` on forms**: `(A · P)(x) = Λ(A) P(A⁻¹ x)`, the automorphism `Λ(A)` on the
Clifford coefficients after the substitution `x ↦ A⁻¹ x` (`orthogonalAction`). -/
def formOrthogonalAction (A : Matrix.orthogonalGroup (Fin m) ℝ) :
    Module.End ℝ (CliffordPolynomial m) :=
  polyCoeffMap (cliffordOrthogonalAut A).toLinearMap * orthogonalAction A

/-- Unfolding the action; true by `rfl`. -/
theorem formOrthogonalAction_apply (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) :
    formOrthogonalAction A P =
      polyCoeffMap (cliffordOrthogonalAut A).toLinearMap
        (cliffordLinearSubst (orthogonalMatrix A⁻¹) P) :=
  rfl

/-- The action on a pure tensor. -/
private theorem formOrthogonalAction_tmul (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (a : EuclideanCliffordAlgebra m) (p : MvPolynomial (Fin m) ℝ) :
    formOrthogonalAction A (a ⊗ₜ p) = cliffordOrthogonalAut A a ⊗ₜ scalarOrthogonalAction A p :=
  rfl

/-- **`A ↦ A ·` is an action of `O(m)`**, a monoid homomorphism into the real-linear
endomorphisms of the Clifford polynomials. -/
def formOrthogonalActionHom (m : ℕ) :
    Matrix.orthogonalGroup (Fin m) ℝ →* Module.End ℝ (CliffordPolynomial m) where
  toFun := formOrthogonalAction
  map_one' := by
    refine LinearMap.ext fun P => ?_
    change formOrthogonalAction 1 P = P
    rw [formOrthogonalAction_apply, inv_one, orthogonalMatrix_one, cliffordLinearSubst_idMatrix,
      show (cliffordOrthogonalAut (1 : Matrix.orthogonalGroup (Fin m) ℝ)).toLinearMap = 1 from
        LinearMap.ext fun a => cliffordOrthogonalAut_one a, polyCoeffMap_one]
    rfl
  map_mul' A B := by
    refine LinearMap.ext fun P => ?_
    change formOrthogonalAction (A * B) P = formOrthogonalAction A (formOrthogonalAction B P)
    rw [formOrthogonalAction_apply, formOrthogonalAction_apply, formOrthogonalAction_apply,
      ← polyCoeffMap_cliffordLinearSubst, cliffordLinearSubst_comp, mul_inv_rev,
      orthogonalMatrix_mul, ← mul_apply_eq_comp (polyCoeffMap _) (polyCoeffMap _),
      polyCoeffMap_mul]
    congr 2
    exact LinearMap.ext fun a => cliffordOrthogonalAut_mul A B a

/-- `1 · P = P`. -/
private theorem formOrthogonalAction_one (P : CliffordPolynomial m) : formOrthogonalAction 1 P = P :=
  LinearMap.congr_fun (formOrthogonalActionHom m).map_one P

/-- `(A B) · P = A · (B · P)`. -/
theorem formOrthogonalAction_mul (A B : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) :
    formOrthogonalAction (A * B) P = formOrthogonalAction A (formOrthogonalAction B P) :=
  LinearMap.congr_fun ((formOrthogonalActionHom m).map_mul A B) P

/-- `A⁻¹ · (A · P) = P`. -/
theorem formOrthogonalAction_inv_apply (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) :
    formOrthogonalAction A⁻¹ (formOrthogonalAction A P) = P := by
  rw [← formOrthogonalAction_mul, inv_mul_cancel, formOrthogonalAction_one]

/-- `A · (A⁻¹ · P) = P`. -/
theorem formOrthogonalAction_apply_inv (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) :
    formOrthogonalAction A (formOrthogonalAction A⁻¹ P) = P := by
  rw [← formOrthogonalAction_mul, mul_inv_cancel, formOrthogonalAction_one]

/-- **The `Spin` conjugation is the action of the rotation**: `s P(s̄ x s) s̄ = (A_s⁻¹ · P)(x)`,
with
`A_s = spinOrthogonal s` the matrix of `x ↦ s̄ x s`. -/
theorem spinConj_eq_formOrthogonalAction (s : spinGroup (euclideanQuadraticForm m))
    (P : CliffordPolynomial m) :
    spinConj s P = formOrthogonalAction (spinOrthogonal s)⁻¹ P := by
  rw [formOrthogonalAction_apply, inv_inv, orthogonalMatrix_spinOrthogonal, spinConj_apply,
    spinActionLinear_apply]
  generalize cliffordLinearSubst (spinMatrix s) P = Q
  induction Q using TensorProduct.inductionOn with
  | tmul a p =>
    rw [TensorProduct.smul_tmul', polyCoeffMap_tmul, AlgHom.toLinearMap_apply,
      cliffordOrthogonalAut_spinOrthogonal_inv]
    rfl
  | add P Q hP hQ => rw [smul_add, map_add, map_add, hP, hQ]

/-! ## Equivariance of the operators -/

local notation "𝔡⁺" => diracOuterOn (univ : Finset (Fin m))
local notation "𝔡⁻" => diracInnerOn (univ : Finset (Fin m))
local notation "𝔵⁺" => positionOuterOn (univ : Finset (Fin m))
local notation "𝔵⁻" => positionInnerOn (univ : Finset (Fin m))

/-- The family `ψ(u)` of maps of `Cl_{0,m}`, linear in the vector `u`, is **covariant** when
`Λ(A) ψ(u) = ψ(A u) Λ(A)` for every `A ∈ O(m)`. -/
def IsCovariantFamily (ψ : (Fin m → ℝ) →ₗ[ℝ] Module.End ℝ (EuclideanCliffordAlgebra m)) : Prop :=
  ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) u a,
    cliffordOrthogonalAut A (ψ u a) =
      ψ (linearSubstMap (orthogonalMatrix A) u) (cliffordOrthogonalAut A a)

private theorem polyCoeffMap_cliffordOrthogonalAut_comp
    {ψ : (Fin m → ℝ) →ₗ[ℝ] Module.End ℝ (EuclideanCliffordAlgebra m)} (hψ : IsCovariantFamily ψ)
    (A : Matrix.orthogonalGroup (Fin m) ℝ) (u : Fin m → ℝ) (P : CliffordPolynomial m) :
    polyCoeffMap (cliffordOrthogonalAut A).toLinearMap (polyCoeffMap (ψ u) P) =
      polyCoeffMap (ψ (linearSubstMap (orthogonalMatrix A) u))
        (polyCoeffMap (cliffordOrthogonalAut A).toLinearMap P) := by
  rw [← mul_apply_eq_comp, polyCoeffMap_mul, ← mul_apply_eq_comp, polyCoeffMap_mul]
  congr 2
  exact LinearMap.ext fun a => hψ A u a

private theorem sum_polyCoeffMap_smul
    (ψ : (Fin m → ℝ) →ₗ[ℝ] Module.End ℝ (EuclideanCliffordAlgebra m)) {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (v : ι → Fin m → ℝ) (P : CliffordPolynomial m) :
    ∑ i, c i • polyCoeffMap (ψ (v i)) P = polyCoeffMap (ψ (∑ i, c i • v i)) P := by
  rw [map_sum, polyCoeffMap_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, polyCoeffMap_smul, LinearMap.smul_apply]

/-- **A Dirac-type operator `∑ᵢ ψ(eᵢ) ∂ᵢ` with a covariant `ψ` commutes with the action.** -/
theorem formOrthogonalAction_sum_polyPartial
    {ψ : (Fin m → ℝ) →ₗ[ℝ] Module.End ℝ (EuclideanCliffordAlgebra m)} (hψ : IsCovariantFamily ψ)
    (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : CliffordPolynomial m) :
    formOrthogonalAction A ((∑ i, polyCoeffMap (ψ (standardBasisVector i)) * polyPartial i) P) =
      (∑ i, polyCoeffMap (ψ (standardBasisVector i)) * polyPartial i)
        (formOrthogonalAction A P) := by
  set C := orthogonalMatrix A⁻¹
  set Λ := (cliffordOrthogonalAut A).toLinearMap
  have hY : ∀ i, polyPartial i (formOrthogonalAction A P) =
      ∑ j, C j i • polyCoeffMap Λ (cliffordLinearSubst C (polyPartial j P)) := fun i => by
    rw [formOrthogonalAction_apply, ← mul_apply_eq_comp, ← polyCoeffMap_mul_polyPartial,
      mul_apply_eq_comp]
    change polyCoeffMap Λ (polynomialPartialDerivative i (cliffordLinearSubst C P)) = _
    rw [polynomialPartialDerivative_cliffordLinearSubst, map_sum]
    exact sum_congr rfl fun j _ => map_smul _ _ _
  simp only [LinearMap.sum_apply, mul_apply_eq_comp, map_sum, hY, map_smul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_polyCoeffMap_smul, sum_orthogonalMatrix_inv_smul, formOrthogonalAction_apply,
    ← polyCoeffMap_cliffordLinearSubst, polyCoeffMap_cliffordOrthogonalAut_comp hψ]

/-- **A position-type operator `∑ᵢ xᵢ ψ(eᵢ)` with a covariant `ψ` commutes with the action.** -/
theorem formOrthogonalAction_sum_polyCoordMul
    {ψ : (Fin m → ℝ) →ₗ[ℝ] Module.End ℝ (EuclideanCliffordAlgebra m)} (hψ : IsCovariantFamily ψ)
    (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : CliffordPolynomial m) :
    formOrthogonalAction A ((∑ i, polyCoordMul i * polyCoeffMap (ψ (standardBasisVector i))) P) =
      (∑ i, polyCoordMul i * polyCoeffMap (ψ (standardBasisVector i)))
        (formOrthogonalAction A P) := by
  set C := orthogonalMatrix A⁻¹
  set Λ := (cliffordOrthogonalAut A).toLinearMap
  have hX : ∀ i, formOrthogonalAction A
      (polyCoordMul i (polyCoeffMap (ψ (standardBasisVector i)) P)) =
      ∑ k, C i k • polyCoordMul k (polyCoeffMap (ψ (linearSubstMap (orthogonalMatrix A)
        (standardBasisVector i))) (formOrthogonalAction A P)) := fun i => by
    rw [formOrthogonalAction_apply]
    change polyCoeffMap Λ (cliffordLinearSubst C (polynomialCoordinateMultiplication i _)) = _
    rw [cliffordLinearSubst_coordinateMultiplication, map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul]
    congr 1
    change polyCoeffMap Λ (polyCoordMul k _) = _
    rw [← mul_apply_eq_comp, polyCoeffMap_mul_polyCoordMul, mul_apply_eq_comp,
      ← polyCoeffMap_cliffordLinearSubst, polyCoeffMap_cliffordOrthogonalAut_comp hψ]
    rfl
  simp only [LinearMap.sum_apply, mul_apply_eq_comp, map_sum, hX]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_orthogonalMatrix_inv_smul_linearSubstMap A k, ← sum_polyCoeffMap_smul, map_sum]
  exact sum_congr rfl fun i _ => (map_smul _ _ _).symm

/-- `u ↦ (a ↦ u a)`, left multiplication by a vector. -/
def vectorMulFamily (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] Module.End ℝ (EuclideanCliffordAlgebra m) :=
  (LinearMap.mul ℝ (EuclideanCliffordAlgebra m)).comp (CliffordAlgebra.ι (euclideanQuadraticForm m))

/-- `u ↦ (a ↦ u ∧ a)`. -/
def vectorOuterFamily (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] Module.End ℝ (EuclideanCliffordAlgebra m) :=
  LinearMap.mk₂ ℝ vectorOuter vectorOuter_add_left
    (fun c u a => by simp only [vectorOuter, map_smul, smul_mul_assoc, mul_smul_comm]; module)
    vectorOuter_add (fun c u a => vectorOuter_smul u c a)

/-- `u ↦ (a ↦ u · a)`. -/
def vectorInnerFamily (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] Module.End ℝ (EuclideanCliffordAlgebra m) :=
  LinearMap.mk₂ ℝ vectorInner vectorInner_add_left
    (fun c u a => by simp only [vectorInner, map_smul, smul_mul_assoc, mul_smul_comm]; module)
    vectorInner_add (fun c u a => vectorInner_smul u c a)

/-- Left multiplication by vectors is covariant: `Λ(A)(u a) = (A u) Λ(A) a`. -/
private theorem isCovariantFamily_vectorMulFamily : IsCovariantFamily (vectorMulFamily m) :=
  fun A u a => by
    change cliffordOrthogonalAut A (ιₘ u * a) = ιₘ _ * cliffordOrthogonalAut A a
    rw [map_mul, cliffordOrthogonalAut_ι]

/-- `u ∧` is covariant. -/
private theorem isCovariantFamily_vectorOuterFamily : IsCovariantFamily (vectorOuterFamily m) :=
  fun A u a => cliffordOrthogonalAut_vectorOuter A u a

/-- `u ·` is covariant. -/
private theorem isCovariantFamily_vectorInnerFamily : IsCovariantFamily (vectorInnerFamily m) :=
  fun A u a => cliffordOrthogonalAut_vectorInner A u a

/-- **`d = ∂ ∧` commutes with the action**: `d(A · P) = A · dP`. -/
theorem diracOuterOn_formOrthogonalAction (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) :
    𝔡⁺ (formOrthogonalAction A P) = formOrthogonalAction A (𝔡⁺ P) :=
  (formOrthogonalAction_sum_polyPartial isCovariantFamily_vectorOuterFamily A P).symm

/-- **`d* = ∂ ·` commutes with the action.** -/
theorem diracInnerOn_formOrthogonalAction (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) :
    𝔡⁻ (formOrthogonalAction A P) = formOrthogonalAction A (𝔡⁻ P) :=
  (formOrthogonalAction_sum_polyPartial isCovariantFamily_vectorInnerFamily A P).symm

/-- **`x ∧` commutes with the action.** -/
theorem positionOuterOn_formOrthogonalAction (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) :
    𝔵⁺ (formOrthogonalAction A P) = formOrthogonalAction A (𝔵⁺ P) :=
  (formOrthogonalAction_sum_polyCoordMul isCovariantFamily_vectorOuterFamily A P).symm

/-- **`x ·` commutes with the action.** -/
theorem positionInnerOn_formOrthogonalAction (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) :
    𝔵⁻ (formOrthogonalAction A P) = formOrthogonalAction A (𝔵⁻ P) :=
  (formOrthogonalAction_sum_polyCoordMul isCovariantFamily_vectorInnerFamily A P).symm

/-- **The Dirac operator commutes with the action.** -/
theorem polynomialDirac_formOrthogonalAction (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) :
    polynomialDirac (formOrthogonalAction A P) = formOrthogonalAction A (polynomialDirac P) := by
  rw [← diracOn_univ, ← diracOn_univ]
  exact (formOrthogonalAction_sum_polyPartial isCovariantFamily_vectorMulFamily A P).symm

/-- **The vector variable commutes with the action**: `x (A · P) = A · (x P)`. -/
theorem polynomialPosition_formOrthogonalAction (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) :
    polynomialPosition (formOrthogonalAction A P) =
      formOrthogonalAction A (polynomialPosition P) := by
  rw [← positionOuterOn_add_positionInnerOn, ← positionOuterOn_add_positionInnerOn, map_add,
    positionOuterOn_formOrthogonalAction, positionInnerOn_formOrthogonalAction]

/-- **The Laplacian commutes with the action.** -/
theorem polynomialLaplacian_formOrthogonalAction (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) :
    polynomialLaplacian (formOrthogonalAction A P) =
      formOrthogonalAction A (polynomialLaplacian P) := by
  rw [formOrthogonalAction_apply, formOrthogonalAction_apply, ← polyCoeffMap_polynomialLaplacian,
    polynomialLaplacian_cliffordLinearSubst (A := orthogonalMatrix A⁻¹) (A⁻¹).2]

/-- **`|x|²` commutes with the action.** -/
theorem polynomialRadiusSq_formOrthogonalAction (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) :
    polynomialRadiusSq (formOrthogonalAction A P) =
      formOrthogonalAction A (polynomialRadiusSq P) := by
  rw [polynomialRadiusSq_eq_neg_outer_inner, polynomialRadiusSq_eq_neg_outer_inner, map_neg,
    map_add, positionInnerOn_formOrthogonalAction, positionOuterOn_formOrthogonalAction,
    positionOuterOn_formOrthogonalAction, positionInnerOn_formOrthogonalAction]

/-- **`w = (k + m − s) x ∧ x · − (k + s) x · x ∧` commutes with the action.** -/
theorem hodgeWMap_formOrthogonalAction (s k : ℕ) (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) :
    hodgeWMap m s k (formOrthogonalAction A P) = formOrthogonalAction A (hodgeWMap m s k P) := by
  rw [hodgeWMap_apply, hodgeWMap_apply, map_sub, map_smul, map_smul,
    positionInnerOn_formOrthogonalAction, positionOuterOn_formOrthogonalAction,
    positionOuterOn_formOrthogonalAction, positionInnerOn_formOrthogonalAction]

/-! ## The invariant spaces -/

/-- The action preserves homogeneity. -/
theorem formOrthogonalAction_mem_homogeneous (A : Matrix.orthogonalGroup (Fin m) ℝ) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k) :
    formOrthogonalAction A P ∈ homogeneousCliffordSubmodule m k :=
  polyCoeffMap_mem_homogeneous _ (cliffordLinearSubst_mem_homogeneous _ hP)

/-- The action preserves the `Cl^s_m`-valued polynomials. -/
theorem formOrthogonalAction_mem_gradePolynomials (A : Matrix.orthogonalGroup (Fin m) ℝ) {s : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ gradePolynomials m s) :
    formOrthogonalAction A P ∈ gradePolynomials m s := by
  refine polyCoeffMap_mem_gradePolynomials
    (fun a ha => cliffordOrthogonalAut_mem_euclideanGrade A ha) ?_

  rw [gradePolynomials, mem_coordFilterPolynomials] at hP ⊢
  rw [orthogonalAction_apply, polyCoeffMap_cliffordLinearSubst, hP]

/-- The action preserves `P^s_k`. -/
theorem formOrthogonalAction_mem_formPolynomials (A : Matrix.orthogonalGroup (Fin m) ℝ)
    {s k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ formPolynomials m s k) :
    formOrthogonalAction A P ∈ formPolynomials m s k :=
  ⟨formOrthogonalAction_mem_gradePolynomials A hP.1, formOrthogonalAction_mem_homogeneous A hP.2⟩

/-- **The action preserves `H^s_k`.** -/
theorem formOrthogonalAction_mem_hodgeDeRham (A : Matrix.orthogonalGroup (Fin m) ℝ) {s k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ hodgeDeRhamSubmodule m s k) :
    formOrthogonalAction A P ∈ hodgeDeRhamSubmodule m s k := by
  obtain ⟨hPf, hd, hδ⟩ := mem_hodgeDeRham_iff_form.1 hP
  exact mem_hodgeDeRham_iff_form.2 ⟨formOrthogonalAction_mem_formPolynomials A hPf,
    by rw [diracOuterOn_formOrthogonalAction, hd, map_zero],
    by rw [diracInnerOn_formOrthogonalAction, hδ, map_zero]⟩

/-- **`A ·` maps `H^s_k` onto itself.** -/
theorem map_formOrthogonalAction_hodgeDeRham (A : Matrix.orthogonalGroup (Fin m) ℝ) (s k : ℕ) :
    (hodgeDeRhamSubmodule m s k).map (formOrthogonalAction A) = hodgeDeRhamSubmodule m s k := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun P hP =>
    formOrthogonalAction_mem_hodgeDeRham A hP) fun P hP => ?_
  exact ⟨formOrthogonalAction A⁻¹ P, formOrthogonalAction_mem_hodgeDeRham A⁻¹ hP,
    formOrthogonalAction_apply_inv A P⟩

/-! ## The Hodge star -/

local notation "⋆" => polynomialRightMul (euclideanPseudoscalar m)

/-- **`⋆(A · P) = det(A) · A · (⋆P)`**, `⋆P = P e_N`. -/
theorem formOrthogonalAction_polynomialRightMul_euclideanPseudoscalar
    (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : CliffordPolynomial m) :
    formOrthogonalAction A (⋆ P) =
      (A : Matrix (Fin m) (Fin m) ℝ).det • ⋆ (formOrthogonalAction A P) := by
  rw [formOrthogonalAction_apply, formOrthogonalAction_apply]
  change polyCoeffMap _ (cliffordLinearSubst _ (polyCoeffMap _ P)) =
    _ • polyCoeffMap (LinearMap.mulRight ℝ (euclideanPseudoscalar m)) _
  rw [← polyCoeffMap_cliffordLinearSubst, ← mul_apply_eq_comp, polyCoeffMap_mul,
    ← mul_apply_eq_comp (polyCoeffMap _), polyCoeffMap_mul, ← LinearMap.smul_apply,
    ← polyCoeffMap_smul]
  congr 2
  refine LinearMap.ext fun a => ?_
  simp [cliffordOrthogonalAut_euclideanPseudoscalar]

/-- **`⋆` maps `H^s_k` into `H^{m−s}_k`**. -/
theorem polynomialRightMul_euclideanPseudoscalar_mem_hodgeDeRham {s k : ℕ}
    {P : CliffordPolynomial m}
 (hP : P ∈ hodgeDeRhamSubmodule m s k) :
    ⋆ P ∈ hodgeDeRhamSubmodule m (m - s) k := by
  refine ⟨(homogeneousMonogenicRightSubmodule m k).smul_mem (MulOpposite.op _) hP.1,
    polynomialRightMul_monomial_mem_coordFilter univ (fun B hB => ?_) hP.2⟩
  have h : symmDiff B univ = univ \ B := by
    ext x
    simp [mem_symmDiff]
  rw [h, card_univ_sdiff, Fintype.card_fin, show B.card = s from hB]


/-- `⋆⋆ = (−1)^{m(m+1)/2}`. -/
private theorem polynomialRightMul_euclideanPseudoscalar_twice (P : CliffordPolynomial m) :
    ⋆ (⋆ P) = ((-1 : ℝ) ^ (m * (m + 1) / 2)) • P := by
  rw [← polynomialRightMul_mul, euclideanPseudoscalar_mul_self, polynomialRightMul_smul_left,
    polynomialRightMul_one]

/-- **`⋆` maps `H^s_k` onto `H^{m−s}_k`**, `s ≤ m`. -/
theorem map_polynomialRightMul_euclideanPseudoscalar_hodgeDeRham {s : ℕ} (hs : s ≤ m) (k : ℕ) :
    (hodgeDeRhamSubmodule m s k).map ⋆ = hodgeDeRhamSubmodule m (m - s) k := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun P hP =>
    polynomialRightMul_euclideanPseudoscalar_mem_hodgeDeRham hP) fun Q hQ => ?_
  have hQ' := polynomialRightMul_euclideanPseudoscalar_mem_hodgeDeRham hQ
  rw [Nat.sub_sub_self hs] at hQ'
  refine ⟨((-1 : ℝ) ^ (m * (m + 1) / 2)) • ⋆ Q, Submodule.smul_mem _ _ hQ', ?_⟩
  rw [map_smul, polynomialRightMul_euclideanPseudoscalar_twice, smul_smul, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- `⋆` is injective. -/
theorem polynomialRightMul_euclideanPseudoscalar_injective :
    Function.Injective (⋆ : CliffordPolynomial m → CliffordPolynomial m) := fun P Q h => by
  have h2 := congrArg ⋆ h
  rw [polynomialRightMul_euclideanPseudoscalar_twice,
    polynomialRightMul_euclideanPseudoscalar_twice] at h2
  exact smul_right_injective _ (pow_ne_zero _ (by norm_num)) h2

/-- **The Hodge star `H^s_k ≅ H^{m−s}_k`**, `P ↦ P e_N`, `s ≤ m`; it intertwines `A ·` with
`det(A) A ·` (`formOrthogonalAction_polynomialRightMul_euclideanPseudoscalar`). -/
def hodgeStarEquiv {s : ℕ} (hs : s ≤ m) (k : ℕ) :
    hodgeDeRhamSubmodule m s k ≃ₗ[ℝ] hodgeDeRhamSubmodule m (m - s) k :=
  LinearEquiv.ofBijective
    ((⋆ : CliffordPolynomial m →ₗ[ℝ] CliffordPolynomial m).restrict fun _ hP =>
      polynomialRightMul_euclideanPseudoscalar_mem_hodgeDeRham hP)
    ⟨fun P Q h => Subtype.ext (polynomialRightMul_euclideanPseudoscalar_injective
      (congrArg Subtype.val h)), fun Q => by
      obtain ⟨P, hP, hPQ⟩ := (map_polynomialRightMul_euclideanPseudoscalar_hodgeDeRham hs k).ge Q.2
      exact ⟨⟨P, hP⟩, Subtype.ext hPQ⟩⟩

/-- Unfolding the Hodge star; true by `rfl`. -/
theorem hodgeStarEquiv_apply {s : ℕ} (hs : s ≤ m) (k : ℕ) (P : hodgeDeRhamSubmodule m s k) :
    (hodgeStarEquiv hs k P : CliffordPolynomial m) = ⋆ (P : CliffordPolynomial m) :=
  rfl

/-- **`⋆` intertwines the actions up to `det`**, on `H^s_k`. -/
theorem hodgeStarEquiv_formOrthogonalAction {s : ℕ} (hs : s ≤ m) (k : ℕ)
    (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m s k) :
    (hodgeStarEquiv hs k ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
        CliffordPolynomial m) =
      (A : Matrix (Fin m) (Fin m) ℝ).det • formOrthogonalAction A (hodgeStarEquiv hs k P) := by
  rw [hodgeStarEquiv_apply, hodgeStarEquiv_apply,
    formOrthogonalAction_polynomialRightMul_euclideanPseudoscalar, smul_smul]
  rcases det_orthogonalGroup_eq_one_or A with h | h <;> rw [h] <;> norm_num

/-! ## Values -/

/-- **The action on values**: `(A · P)(x) = Λ(A) P(A⁻¹ x)`. -/
theorem cliffordPolynomialRealize_formOrthogonalAction (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (formOrthogonalAction A P) x =
      cliffordOrthogonalAut A
        (cliffordPolynomialRealize m P (linearSubstMap (orthogonalMatrix A⁻¹) x)) := by
  rw [formOrthogonalAction_apply, cliffordPolynomialRealize_polyCoeffMap_apply,
    cliffordPolynomialRealize_cliffordLinearSubst]
  rfl

/-- A `Cl^s_m`-valued polynomial takes `s`-vector values. -/
theorem cliffordPolynomialRealize_mem_euclideanGrade {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m P x ∈ euclideanGrade m s := by
  rw [gradePolynomials, mem_coordFilterPolynomials] at hP
  rw [← hP, cliffordPolynomialRealize_polyCoeffMap_apply, ← gradeProj_eq_cliffordCoordFilter]
  exact gradeProj_mem s _

/-- A homogeneous polynomial of degree `0` is a constant. -/
private theorem eq_ofClifford_of_mem_homogeneous_zero {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m 0) :
    P = CliffordPolynomial.ofClifford (cliffordPolynomialRealize m P 0) := by
  apply cliffordPolynomialRealize_injective m
  funext x
  have h := cliffordPolynomialRealize_smul_of_mem_homogeneous hP 0 x
  rw [zero_smul, pow_zero, one_smul] at h
  rw [h, CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul, map_one, one_smul]

/-- A constant `s`-vector lies in `H^s_0`. -/
theorem ofClifford_mem_hodgeDeRham {s : ℕ} {c : EuclideanCliffordAlgebra m}
    (hc : c ∈ euclideanGrade m s) : CliffordPolynomial.ofClifford c ∈ hodgeDeRhamSubmodule m s 0 :=
  ⟨(mem_homogeneousMonogenicSubmodule _).2
    ⟨CliffordPolynomial.ofClifford_mem_degree_zero c, polynomialDirac_ofClifford c⟩, by
    show polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin m) => A.card = s)
      (c ⊗ₜ (1 : MvPolynomial (Fin m) ℝ)) = c ⊗ₜ 1
    rw [polyCoeffMap_tmul, ← gradeProj_eq_cliffordCoordFilter, gradeProj_of_mem hc]⟩

/-- **`H^0_k = 0` for `k ≥ 1`.** -/
theorem hodgeDeRhamSubmodule_zero_left_eq_bot {k : ℕ} (hk : k ≠ 0) :
    hodgeDeRhamSubmodule m 0 k = ⊥ := by
  refine eq_bot_iff.2 fun P hP => ?_
  obtain ⟨⟨hs, hd⟩, -, -⟩ := mem_hodgeDeRham_iff_form.1 hP
  exact (Submodule.mem_bot ℝ).2 (eq_zero_of_diracOuterOn_eq_zero_of_grade_zero hk hs hd
    (mem_hodgeDeRham_iff_form.1 hP).2.1)

/-- **`H^m_k = 0` for `k ≥ 1`.** -/
theorem hodgeDeRhamSubmodule_self_eq_bot {k : ℕ} (hk : k ≠ 0) :
    hodgeDeRhamSubmodule m m k = ⊥ := by
  refine eq_bot_iff.2 fun P hP => ?_
  obtain ⟨⟨hs, hd⟩, -, hδ⟩ := mem_hodgeDeRham_iff_form.1 hP
  exact (Submodule.mem_bot ℝ).2 (eq_zero_of_diracInnerOn_eq_zero_of_grade_top hk hs hd hδ)

/-- **`H^0_0` is the constants**, `ℝ ⊗ 1`. -/
theorem mem_hodgeDeRham_zero_zero_iff {P : CliffordPolynomial m} :
    P ∈ hodgeDeRhamSubmodule m 0 0 ↔ ∃ r : ℝ, P = r • CliffordPolynomial.ofClifford 1 := by
  constructor
  · intro hP
    obtain ⟨⟨hs, hk⟩, -, -⟩ := mem_hodgeDeRham_iff_form.1 hP
    have hc := cliffordPolynomialRealize_mem_euclideanGrade hs 0
    rw [euclideanGrade_zero, Submodule.mem_span_singleton] at hc
    obtain ⟨r, hr⟩ := hc
    refine ⟨r, ?_⟩
    rw [eq_ofClifford_of_mem_homogeneous_zero hk, ← hr, CliffordPolynomial.ofClifford,
      CliffordPolynomial.ofClifford, TensorProduct.smul_tmul']
  · rintro ⟨r, rfl⟩
    refine Submodule.smul_mem _ _ (ofClifford_mem_hodgeDeRham ?_)
    rw [← euclideanCliffordMonomial_empty]
    exact euclideanCliffordMonomial_mem_euclideanGrade ∅

/-- **`A ·` is trivial on `H^0_0`.** -/
theorem formOrthogonalAction_of_mem_hodgeDeRham_zero_zero (A : Matrix.orthogonalGroup (Fin m) ℝ)
    {P : CliffordPolynomial m} (hP : P ∈ hodgeDeRhamSubmodule m 0 0) :
    formOrthogonalAction A P = P := by
  obtain ⟨r, rfl⟩ := mem_hodgeDeRham_zero_zero_iff.1 hP
  rw [map_smul, CliffordPolynomial.ofClifford]
  change r • (cliffordOrthogonalAut A 1 ⊗ₜ scalarOrthogonalAction A 1) = _
  rw [map_one, scalarOrthogonalAction_apply, map_one]

/-- **`H^m_0 = ℝ e_N`.** -/
theorem mem_hodgeDeRham_self_zero_iff {P : CliffordPolynomial m} :
    P ∈ hodgeDeRhamSubmodule m m 0 ↔
      ∃ r : ℝ, P = r • CliffordPolynomial.ofClifford (euclideanPseudoscalar m) := by
  constructor
  · intro hP
    obtain ⟨⟨hs, hk⟩, -, -⟩ := mem_hodgeDeRham_iff_form.1 hP
    have hc := cliffordPolynomialRealize_mem_euclideanGrade hs 0
    rw [euclideanGrade_self, Submodule.mem_span_singleton] at hc
    obtain ⟨r, hr⟩ := hc
    refine ⟨r, ?_⟩
    rw [eq_ofClifford_of_mem_homogeneous_zero hk, ← hr, CliffordPolynomial.ofClifford,
      CliffordPolynomial.ofClifford, TensorProduct.smul_tmul']
  · rintro ⟨r, rfl⟩
    refine Submodule.smul_mem _ _ (ofClifford_mem_hodgeDeRham ?_)
    have h := euclideanCliffordMonomial_mem_euclideanGrade (n := m) univ
    rwa [card_univ, Fintype.card_fin] at h

/-- **`A ·` is `det A` on `H^m_0`.** -/
theorem formOrthogonalAction_of_mem_hodgeDeRham_self_zero (A : Matrix.orthogonalGroup (Fin m) ℝ)
    {P : CliffordPolynomial m} (hP : P ∈ hodgeDeRhamSubmodule m m 0) :
    formOrthogonalAction A P = (A : Matrix (Fin m) (Fin m) ℝ).det • P := by
  obtain ⟨r, rfl⟩ := mem_hodgeDeRham_self_zero_iff.1 hP
  rw [map_smul, smul_comm]
  congr 1
  change formOrthogonalAction A ((euclideanPseudoscalar m) ⊗ₜ (1 : MvPolynomial (Fin m) ℝ)) = _
  rw [formOrthogonalAction_tmul, cliffordOrthogonalAut_euclideanPseudoscalar,
    scalarOrthogonalAction_apply, map_one]
  exact (TensorProduct.smul_tmul' _ _ _).symm



end CliffordAnalysis
