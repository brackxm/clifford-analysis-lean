/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeDeRhamZonal
public import CliffordAnalysis.Spherical.SpinorMonogenicIrreducibility

/-!
# The `O(m)`-modules `H^s_k` are irreducible

[DLS11, Theorem 2]: the spaces `H^s_k` of `k`-homogeneous solutions of the Hodge–de Rham system
`d P = d* P = 0` with `Cl^s_m`-valued `P` are irreducible under the action
`(A · P)(x) = Λ(A) P(A⁻¹ x)` of `O(m)` (`formOrthogonalAction`, `Spherical/HodgeDeRhamAction.lean`).
Here, for `m ≥ 3`:

* `polynomialSphereForm_formOrthogonalAction` — the sphere pairing `∫ [P̄ Q]₀ dσ` is
  `O(m)`-invariant;
* `eq_zero_of_forall_repr_formOrthogonalAction` — an element of `H^s_k`, `s < m` or `k ≥ 1`, whose
  values at the pole `e_a`, in every rotated position, have no component along the `e_S`,
  `#S = s`, `a ∉ S`, vanishes: then `x ∧ P(x) = 0`;
* `exists_cliffordOrthogonalAut_monomial_eq`, `eq_of_forall_swap` — quarter turns fixing `e_a`
  permute the monomials `e_S`, `a ∉ S`, `#S = s`, transitively up to sign;
* `hodgeDeRham_eq_bot_or_eq_of_invariant_of_lt` (`s < m`), `hodgeDeRham_eq_bot_or_eq_of_invariant`
  (every `s`) — **an `O(m)`-invariant subspace of `H^s_k` is `0` or `H^s_k`**.

## The argument

The invariant positive pairing makes the projection `Q` onto an invariant `V ⊆ H^s_k` along its
orthogonal complement equivariant. Let `Z_c ∈ H^s_k` represent `P ↦ ⟨c, P(e_a)⟩`, and
`π_a = −(e_a ·)(e_a ∧)`, the projection onto `Λ^s(e_a^⊥)`. The coordinate reflections in `e_j^⊥`,
`j ≠ a`, fix `e_a` and force `⟨e_T, (Q Z_{e_S})(e_a)⟩ = 0` for `T ≠ S`; quarter turns make the
diagonal entries `⟨Z_{e_S}, Q Z_{e_S}⟩` independent of `S`. So `c ↦ Q Z_{π_a c} − μ Z_{π_a c}`
vanishes at `e_a` for one `μ`, and by `eq_zero_of_spinConj_equivariant_of_eval_eq_zero`
(`Spherical/HodgeDeRhamZonal.lean`) it vanishes: `Q Z_c = μ Z_c` on `Λ^s(e_a^⊥)`, `μ² = μ`. For
`μ = 0` the `Z_c` are orthogonal to `V`, for `μ = 1` to its complement, and
`eq_zero_of_forall_repr_formOrthogonalAction` kills it. The reflections (determinant `−1`) are
used: for `m = 2s`, `H^s_k` splits under `SO(m)`.

## What is not here

The mutual inequivalence of the `H^s_k` and `H^{m−s}_k ≃ H^s_k ⊗ det` as `O(m)`-modules (the
second half of [DLS11, Theorem 2]; the twist is `hodgeStarEquiv_formOrthogonalAction`), and
`m ≤ 2`.

See the reference key in `references.md`.

-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "⟪" a ", " b "⟫" => cliffordScalarPair m a b

/-! ## The invariant sphere pairing -/

/-- `(A · P)|_S (ω) = Λ(A) P|_S(A⁻¹ ω)`. -/
private theorem sphereRestrict_formOrthogonalAction (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) (ω : unitSphere m) :
    sphereRestrict m (formOrthogonalAction A P) ω =
      cliffordOrthogonalAut A (sphereRestrict m P (orthogonalSphereHomeomorph A⁻¹ ω)) := by
  rw [sphereRestrict_apply, sphereRestrict_apply, cliffordPolynomialRealize_formOrthogonalAction,
    euclideanSpaceEquiv_orthogonalSphereHomeomorph]

/-- **The sphere pairing `∫ [P̄ Q]₀ dσ` is `O(m)`-invariant.** -/
theorem polynomialSphereForm_formOrthogonalAction (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P Q : CliffordPolynomial m) :
    polynomialSphereForm m (formOrthogonalAction A P) (formOrthogonalAction A Q) =
      polynomialSphereForm m P Q := by
  rw [polynomialSphereForm_apply, polynomialSphereForm_apply, sphereScalarInner,
    sphereScalarInner]
  simp only [sphereRestrict_formOrthogonalAction,
    cliffordScalarCoord_cliffordConj_cliffordOrthogonalAut_mul]
  exact integral_comp_orthogonalSphereHomeomorph A⁻¹ fun ω =>
    cliffordScalarCoord m (cliffordConj (sphereRestrict m P ω) * sphereRestrict m Q ω)

/-! ## Auxiliary facts -/

/-- `⟨e_S, y⟩` is the `e_S`-coordinate of `y`. -/
theorem cliffordScalarPair_monomial (S : Finset (Fin m)) (y : EuclideanCliffordAlgebra m) :
    ⟪euclideanCliffordMonomial m S, y⟫ = (euclideanCliffordBasis m).repr y S := by
  classical
  rw [cliffordScalarPair_apply, cliffordScalarCoord_cliffordConj_mul,
    ← euclideanCliffordBasis_eq_monomial,
    Module.Basis.repr_self]
  simp [Finsupp.single_apply]

/-- `y = ∑_T ⟨e_T, y⟩ e_T`. -/
theorem eq_sum_cliffordScalarPair_monomial (y : EuclideanCliffordAlgebra m) :
    y = ∑ T : Finset (Fin m),
      ⟪euclideanCliffordMonomial m T, y⟫ • euclideanCliffordMonomial m T := by
  conv_lhs => rw [← (euclideanCliffordBasis m).sum_repr y]
  simp only [cliffordScalarPair_monomial, euclideanCliffordBasis_eq_monomial]

/-- A vector fixed by `A` and `Λ(A)`: the coordinate reflection in `e_j^⊥` fixes `e_a`, `a ≠ j`. -/
theorem linearSubstMap_coordinateReflection_of_ne {a j : Fin m} (h : a ≠ j) :
    linearSubstMap (orthogonalMatrix (coordinateReflection j)) (standardBasisVector a) =
      standardBasisVector a := by
  apply ι_euclidean_injective
  rw [← cliffordOrthogonalAut_ι]
  have := cliffordOrthogonalAut_coordinateReflection_generator j a
  rw [ite_eq_right h, one_smul] at this
  exact this

/-- `x ∧` realized: `(x ∧ P)(x) = x ∧ P(x)`. -/
private theorem cliffordPolynomialRealize_positionOuterOn (P : CliffordPolynomial m)
    (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (positionOuterOn univ P) x =
      vectorOuter x (cliffordPolynomialRealize m P x) := by
  rw [positionOuterOn, LinearMap.sum_apply, map_sum, Finset.sum_apply, vectorOuter_eq_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, coeffOuter]
  generalize P = Q
  induction Q using TensorProduct.inductionOn with
  | tmul c p =>
    rw [polyCoeffMap_tmul, polyCoordMul_tmul]
    change cliffordPolynomialRealize m (CliffordPolynomial.tmul _ _) x =
      x i • vectorOuter _ (cliffordPolynomialRealize m (CliffordPolynomial.tmul c p) x)
    rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, map_mul,
      MvPolynomial.eval_X, vectorOuter_smul, mul_smul]
    rfl
  | add Q Q' hQ hQ' =>
    rw [map_add, map_add, map_add, Pi.add_apply, hQ, hQ', map_add, Pi.add_apply, vectorOuter_add,
      smul_add]

/-- `B e_S = −e_S B` for `B = eᵢ eⱼ`, `i ∈ S`, `j ∉ S`. -/
theorem bivector_mul_monomial_anticomm {i j : Fin m} {S : Finset (Fin m)} (hi : i ∈ S)
    (hj : j ∉ S) :
    euclideanCliffordGenerator i * euclideanCliffordGenerator j * euclideanCliffordMonomial m S =
      -(euclideanCliffordMonomial m S *
        (euclideanCliffordGenerator i * euclideanCliffordGenerator j)) := by
  have h1 := involute_monomial_mul_gen_of_notMem (n := m) hj
  have h2 := involute_monomial_mul_gen_of_mem (n := m) hi
  rw [involute_euclideanCliffordMonomial, smul_mul_assoc] at h1 h2
  set σ : ℝ := (-1) ^ S.card
  have hσ : σ * σ = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  change euclideanCliffordGenerator i * euclideanCliffordGenerator j *
      euclideanCliffordMonomial m S = _
  change σ • (euclideanCliffordMonomial m S * euclideanCliffordGenerator j) =
    euclideanCliffordGenerator j * euclideanCliffordMonomial m S at h1
  change σ • (euclideanCliffordMonomial m S * euclideanCliffordGenerator i) =
    -(euclideanCliffordGenerator i * euclideanCliffordMonomial m S) at h2
  calc euclideanCliffordGenerator i * euclideanCliffordGenerator j * euclideanCliffordMonomial m S
      = euclideanCliffordGenerator i *
          (σ • (euclideanCliffordMonomial m S * euclideanCliffordGenerator j)) := by
        rw [h1, mul_assoc]
    _ = σ • ((euclideanCliffordGenerator i * euclideanCliffordMonomial m S) *
          euclideanCliffordGenerator j) := by rw [mul_smul_comm, mul_assoc]
    _ = σ • ((-(σ • (euclideanCliffordMonomial m S * euclideanCliffordGenerator i))) *
          euclideanCliffordGenerator j) := by rw [h2, neg_neg]
    _ = -((σ * σ) • (euclideanCliffordMonomial m S *
          (euclideanCliffordGenerator i * euclideanCliffordGenerator j))) := by
        rw [neg_mul, smul_neg, smul_mul_assoc, smul_smul, mul_assoc]
    _ = _ := by rw [hσ, one_smul]

/-- **A quarter turn exchanges two monomials**: for `i ∈ S`, `j ∉ S`, `i, j ≠ a`, an `R ∈ O(m)`
fixing `e_a` maps `e_S` to `±e_{S ∆ {i} ∆ {j}}`. -/
theorem exists_cliffordOrthogonalAut_monomial_eq {a i j : Fin m} {S : Finset (Fin m)} (hi : i ∈ S)
    (hj : j ∉ S) (hia : i ≠ a) (hja : j ≠ a) :
    ∃ R : Matrix.orthogonalGroup (Fin m) ℝ,
      linearSubstMap (orthogonalMatrix R) (standardBasisVector a) = standardBasisVector a ∧
      ∃ α : ℝ, α * α = 1 ∧ cliffordOrthogonalAut R (euclideanCliffordMonomial m S) =
        α • euclideanCliffordMonomial m (symmDiff (symmDiff S {i}) {j}) := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  set t := spinRotor hij (Real.pi / 2)
  have hfix : linearSubstMap (spinMatrix t) (standardBasisVector a) = standardBasisVector a := by
    rw [linearSubstMap_spinMatrix_spinRotor]
    simp [planeRotation, standardBasisVector, Ne.symm hia, Ne.symm hja]
  refine ⟨(spinOrthogonal t)⁻¹, linearSubstMap_inv_of_fix hfix, ?_⟩
  obtain ⟨α, hα, hL⟩ : ∃ α : ℝ, α * α = 1 ∧ euclideanCliffordGenerator i *
      euclideanCliffordGenerator j * euclideanCliffordMonomial m S =
        α • euclideanCliffordMonomial m (symmDiff (symmDiff S {i}) {j}) := by
    have hb : euclideanCliffordGenerator i = euclideanCliffordMonomial m {i} :=
      (euclideanCliffordMonomial_singleton i).symm
    have hj' : euclideanCliffordGenerator j = euclideanCliffordMonomial m {j} :=
      (euclideanCliffordMonomial_singleton j).symm
    have hset : symmDiff {i} (symmDiff {j} S) = symmDiff (symmDiff S {i}) {j} := by
      ext x
      simp only [mem_symmDiff, mem_singleton]
      tauto
    refine ⟨euclideanMonomialSign {j} S * euclideanMonomialSign {i} (symmDiff {j} S), ?_, ?_⟩
    · rw [show euclideanMonomialSign {j} S * euclideanMonomialSign {i} (symmDiff {j} S) *
        (euclideanMonomialSign {j} S * euclideanMonomialSign {i} (symmDiff {j} S)) =
        (euclideanMonomialSign {j} S * euclideanMonomialSign {j} S) *
        (euclideanMonomialSign {i} (symmDiff {j} S) * euclideanMonomialSign {i} (symmDiff {j} S))
        by ring, euclideanMonomialSign_mul_self, euclideanMonomialSign_mul_self, one_mul]
    · rw [mul_assoc, hb, hj', euclideanCliffordMonomial_mul, mul_smul_comm,
        euclideanCliffordMonomial_mul, smul_smul, hset, mul_comm]
  refine ⟨α, hα, ?_⟩
  rw [cliffordOrthogonalAut_spinOrthogonal_inv, spinRotor_mul_mul_star]
  have hBB := planeVar_bivector_sq hij
  have hanti := bivector_mul_monomial_anticomm (m := m) hi hj
  set B := euclideanCliffordGenerator i * euclideanCliffordGenerator j
  have hBe : B * euclideanCliffordMonomial m S * B = euclideanCliffordMonomial m S := by
    rw [hanti, neg_mul, mul_assoc, hBB, mul_neg_one, neg_neg]
  have hanti' : euclideanCliffordMonomial m S * B = -(B * euclideanCliffordMonomial m S) := by
    rw [hanti, neg_neg]
  have hcs : Real.cos (Real.pi / 2 / 2) ^ 2 = 1 / 2 ∧
      Real.sin (Real.pi / 2 / 2) * Real.cos (Real.pi / 2 / 2) = 1 / 2 ∧
      Real.sin (Real.pi / 2 / 2) ^ 2 = 1 / 2 := by
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  rw [hcs.1, hcs.2.1, hcs.2.2, hBe, hanti', hL]
  module


/-- **Constancy along quarter turns**: a function of the `s`-subsets `S ∌ a` that is unchanged
when one index `i ∈ S` is exchanged for one `j ∉ S`, `i, j ≠ a`, is constant. -/
theorem eq_of_forall_swap {a : Fin m} {f : Finset (Fin m) → ℝ}
    (hf : ∀ S i j, i ∈ S → j ∉ S → i ≠ a → j ≠ a → f (symmDiff (symmDiff S {i}) {j}) = f S)
    {S S' : Finset (Fin m)} (hS : a ∉ S) (hS' : a ∉ S') (hcard : S.card = S'.card) :
    f S = f S' := by
  classical
  induction h : (S \ S').card generalizing S with
  | zero =>
    have hsub : S ⊆ S' := by
      intro x hx
      by_contra hx'
      have : x ∈ S \ S' := mem_sdiff.2 ⟨hx, hx'⟩
      rw [card_eq_zero.1 h] at this
      exact absurd this (notMem_empty x)
    rw [eq_of_subset_of_card_le hsub hcard.ge]
  | succ n ih =>
    obtain ⟨i, hi⟩ : (S \ S').Nonempty := card_pos.1 (by omega)
    obtain ⟨j, hj⟩ : (S' \ S).Nonempty := by
      apply card_pos.1
      have h1 := card_sdiff_add_card_inter S S'
      have h2 := card_sdiff_add_card_inter S' S
      rw [inter_comm] at h2
      omega
    obtain ⟨hiS, hiS'⟩ := mem_sdiff.1 hi
    obtain ⟨hjS', hjS⟩ := mem_sdiff.1 hj
    have hia : i ≠ a := fun h => hS (h ▸ hiS)
    have hja : j ≠ a := fun h => hS' (h ▸ hjS')
    have hij : i ≠ j := fun h => hjS (h ▸ hiS)
    set T := symmDiff (symmDiff S {i}) {j}
    have hT : T = insert j (S.erase i) := by
      ext x
      simp only [T, mem_symmDiff, mem_singleton, mem_insert, mem_erase]
      by_cases hx : x = i <;> by_cases hx' : x = j <;> simp_all
    have haT : a ∉ T := by
      rw [hT, mem_insert, mem_erase]
      rintro (h | ⟨_, h⟩)
      · exact hja h.symm
      · exact hS h
    have hcardT : T.card = S'.card := by
      rw [hT, card_insert_of_notMem (fun h => hjS (mem_of_mem_erase h)), card_erase_of_mem hiS,
        ← hcard]
      have := card_pos.2 ⟨i, hiS⟩
      omega
    have hTS' : (T \ S').card = n := by
      have he : T \ S' = (S \ S').erase i := by
        rw [hT]
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase]
        by_cases hx : x = j
        · subst hx; simp [hjS', hij.symm]
        · simp [hx]; tauto
      rw [he, card_erase_of_mem hi, h]
      rfl
    rw [← hf S i j hiS hjS hia hja]
    exact ih haT hcardT hTS'


/-- **A form whose values at the pole, in every rotated position, have no `Λ^s(e_a^⊥)`-part
vanishes**: if `[(A · P)(e_a)]_S = 0` for every `A ∈ O(m)` and every `s`-subset `S ∌ a`, then
`x ∧ P(x) = 0`, so `P = 0` (`injOn_positionOuterOn`), for `s < m` or `k ≥ 1`. -/
theorem eq_zero_of_forall_repr_formOrthogonalAction {a : Fin m} {s k : ℕ} (hsk : s < m ∨ 1 ≤ k)
    {P : CliffordPolynomial m} (hP : P ∈ hodgeDeRhamSubmodule m s k)
    (h : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (S : Finset (Fin m)), S.card = s → a ∉ S →
      (euclideanCliffordBasis m).repr
        (cliffordPolynomialRealize m (formOrthogonalAction A P) (standardBasisVector a)) S = 0) :
    P = 0 := by
  classical
  apply injOn_positionOuterOn hsk hP (Submodule.zero_mem _)
  rw [map_zero]
  apply cliffordPolynomialRealize_injective m
  funext x
  rw [cliffordPolynomialRealize_positionOuterOn, map_zero, Pi.zero_apply]
  set ρ := Real.sqrt (∑ i, x i ^ 2)
  have hρ : ρ ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  obtain ⟨A, hA, -⟩ := exists_reflection_linearSubstMap_eq (x := x)
    (y := ρ • standardBasisVector a) (by
      rw [← hρ]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, sum_standardBasisVector_sq,
        mul_one])
  have hhom : formOrthogonalAction A P ∈ homogeneousCliffordSubmodule m k :=
    formOrthogonalAction_mem_homogeneous A ((mem_homogeneousMonogenicSubmodule _).1 hP.1).1
  set z := cliffordPolynomialRealize m (formOrthogonalAction A P) (standardBasisVector a)
  have hz : cliffordOrthogonalAut A (cliffordPolynomialRealize m P x) = ρ ^ k • z := by
    rw [← cliffordPolynomialRealize_smul_of_mem_homogeneous hhom,
      cliffordPolynomialRealize_formOrthogonalAction, ← hA, ← linearSubstMap_matrixMul,
      ← orthogonalMatrix_mul, inv_mul_cancel, orthogonalMatrix_one, linearSubstMap_idMatrix]
  have hzs : z ∈ euclideanGrade m s :=
    cliffordPolynomialRealize_mem_euclideanGrade
      (formOrthogonalAction_mem_gradePolynomials A hP.2) _
  have hwedge : vectorOuter (standardBasisVector a) z = 0 := by
    rw [eq_sum_cliffordScalarPair_monomial z]
    change vectorOuterFamily m _ _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [map_smul]
    change _ • vectorOuter _ _ = 0
    rw [vectorOuter_gen_monomial, cliffordScalarPair_monomial]
    split_ifs with haT
    · rw [smul_zero]
    · by_cases hT : T.card = s
      · rw [h A T hT haT, zero_smul]
      · rw [repr_eq_zero_of_mem_euclideanGrade hzs hT, zero_smul]
  have hΛ : cliffordOrthogonalAut A (vectorOuter x (cliffordPolynomialRealize m P x)) = 0 := by
    rw [cliffordOrthogonalAut_vectorOuter, hA, hz]
    change vectorOuterFamily m _ _ = 0
    rw [map_smul, map_smul, LinearMap.smul_apply]
    change ρ ^ k • ρ • vectorOuter _ z = 0
    rw [hwedge, smul_zero, smul_zero]
  have := congrArg (cliffordOrthogonalAut A⁻¹) hΛ
  rwa [cliffordOrthogonalAut_inv_apply, map_zero] at this

/-- `π_a = −(e_a ·)(e_a ∧)`: keeps the monomials `e_S`, `a ∉ S`, and kills the others. -/
def poleComplementProj (a : Fin m) : Module.End ℝ (EuclideanCliffordAlgebra m) :=
  -(vectorInnerFamily m (standardBasisVector a) * vectorOuterFamily m (standardBasisVector a))

/-- Unfolding `π_a`; true by `rfl`. -/
theorem poleComplementProj_apply (a : Fin m) (c : EuclideanCliffordAlgebra m) :
    poleComplementProj a c =
      -vectorInner (standardBasisVector a) (vectorOuter (standardBasisVector a) c) :=
  rfl

/-- `π_a e_S = e_S` for `a ∉ S` and `0` for `a ∈ S`. -/
theorem poleComplementProj_monomial (a : Fin m) (S : Finset (Fin m)) :
    poleComplementProj a (euclideanCliffordMonomial m S) =
      if a ∈ S then 0 else euclideanCliffordMonomial m S := by
  classical
  rw [poleComplementProj_apply, vectorOuter_gen_monomial]
  split_ifs with h
  · change -(vectorInnerFamily m _ 0) = 0
    rw [map_zero, neg_zero]
  · have h1 := gen_mul_euclideanCliffordMonomial a S
    have haS : a ∈ symmDiff S {a} := by simp [mem_symmDiff, h]
    rw [h1, vectorInner_smul, vectorInner_gen_monomial, ite_eq_left_iff.2 (fun hh => absurd haS hh),
      ← mul_smul_comm, ← h1, ← mul_assoc, ι_mul_ι_self_of_unit (sum_standardBasisVector_sq a),
      neg_one_mul, neg_neg]

/-- `π_a` commutes with `Λ(R)` for `R` fixing `e_a`. -/
theorem poleComplementProj_cliffordOrthogonalAut {a : Fin m} {R : Matrix.orthogonalGroup (Fin m) ℝ}
    (hR : linearSubstMap (orthogonalMatrix R) (standardBasisVector a) = standardBasisVector a)
    (c : EuclideanCliffordAlgebra m) :
    poleComplementProj a (cliffordOrthogonalAut R c) =
      cliffordOrthogonalAut R (poleComplementProj a c) := by
  rw [poleComplementProj_apply, poleComplementProj_apply, map_neg,
    cliffordOrthogonalAut_vectorInner,
    cliffordOrthogonalAut_vectorOuter, hR]

/-- `Λ(A)` is orthogonal for `⟨a, b⟩ = [ā b]₀`. -/
theorem cliffordScalarPair_cliffordOrthogonalAut (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (u v : EuclideanCliffordAlgebra m) :
    ⟪cliffordOrthogonalAut A u, cliffordOrthogonalAut A v⟫ = ⟪u, v⟫ :=
  cliffordScalarCoord_cliffordConj_cliffordOrthogonalAut_mul A u v

/-! ## Irreducibility -/


/-- **[DLS11, Theorem 2]: `H^s_k` is an irreducible `O(m)`-module**, `m ≥ 3`, `s < m`: a subspace
of `H^s_k` invariant under every `A ∈ O(m)` is `0` or `H^s_k`. -/
theorem hodgeDeRham_eq_bot_or_eq_of_invariant_of_lt (hm : 3 ≤ m) {s k : ℕ} (hs : s < m)
    {V : Submodule ℝ (CliffordPolynomial m)} (hV : V ≤ hodgeDeRhamSubmodule m s k)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    V = ⊥ ∨ V = hodgeDeRhamSubmodule m s k := by
  classical
  set a : Fin m := ⟨0, by omega⟩
  set H := hodgeDeRhamSubmodule m s k with hHdef
  have hm0 : 0 < m := by omega
  have : FiniteDimensional ℝ (homogeneousMonogenicSubmodule m k) := inferInstance
  have : FiniteDimensional ℝ H :=
    Submodule.finiteDimensional_of_le (inf_le_left : H ≤ homogeneousMonogenicSubmodule m k)
  set B : LinearMap.BilinForm ℝ H := (polynomialSphereForm m).restrict H
  have hBapp : ∀ x y : H, B x y = polynomialSphereForm m x y := fun _ _ => rfl
  have hsymm : ∀ x y : H, B x y = B y x := fun x y => by
    rw [hBapp, hBapp, polynomialSphereForm_apply, polynomialSphereForm_apply,
      sphereScalarInner_comm]
  have hdef : ∀ x : H, B x x = 0 → x = 0 := fun x hx => Subtype.ext (by
    rw [hBapp, polynomialSphereForm_apply,
      sphereScalarInner_self_eq_zero_iff (continuous_sphereCoordinates_sphereRestrict _)] at hx
    exact eq_zero_of_sphereRestrict_eq_zero hm0
      ((mem_homogeneousMonogenicSubmodule _).1 x.2.1).1 hx)
  have hrefl : B.IsRefl := fun x y h => by rw [hsymm]; exact h
  have hnd : B.Nondegenerate := ⟨fun x hx => hdef x (hx x), fun y hy => hdef y (hy y)⟩
  have hext : ∀ u v : H, (∀ x, B u x = B v x) → u = v := fun u v h =>
    sub_eq_zero.1 (hnd.1 _ fun x => by rw [map_sub, LinearMap.sub_apply, h, sub_self])
  -- the action on `H^s_k`
  set ρ : Matrix.orthogonalGroup (Fin m) ℝ → H →ₗ[ℝ] H := fun A =>
    (formOrthogonalAction A).restrict fun P hP => formOrthogonalAction_mem_hodgeDeRham A hP
  have hρ : ∀ A (x : H), ((ρ A x : H) : CliffordPolynomial m) = formOrthogonalAction A x :=
    fun _ _ => rfl
  have hρinv' : ∀ A (x : H), ρ A (ρ A⁻¹ x) = x := fun A x =>
    Subtype.ext (by rw [hρ, hρ, formOrthogonalAction_apply_inv])
  have hBρ : ∀ A (x y : H), B (ρ A x) (ρ A y) = B x y := fun A x y => by
    rw [hBapp, hBapp, hρ, hρ, polynomialSphereForm_formOrthogonalAction]
  -- the invariant subspace, its complement and the projection
  set V' : Submodule ℝ H := V.comap H.subtype
  set W' := B.orthogonal V'
  have hc : IsCompl V' W' := isCompl_orthogonal_of_definite B V' hrefl fun x _ hx => hdef x hx
  have hV'ρ : ∀ A, ∀ v ∈ V', ρ A v ∈ V' := fun A v hv => hinv A v hv
  have hW'ρ : ∀ A, ∀ w ∈ W', ρ A w ∈ W' := fun A w hw => by
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hw ⊢
    intro v hv
    rw [← hρinv' A v, hBρ]
    exact hw _ (hV'ρ A⁻¹ v hv)
  obtain ⟨Pr, hPr⟩ : ∃ Pr : H →ₗ[ℝ] H, Pr = Submodule.projection (E := H) V' W' hc := ⟨_, rfl⟩
  have hPv : ∀ v ∈ V', Pr v = v := fun v hv => by
    rw [hPr]; exact Submodule.projection_apply_of_mem_left hc hv
  have hPw : ∀ w, Pr w = 0 ↔ w ∈ W' := fun w => by
    rw [hPr]; exact Submodule.projection_apply_eq_zero_iff hc
  have hPmem : ∀ x, Pr x ∈ V' := fun x => by rw [hPr]; exact Submodule.projection_apply_mem hc x
  have hsplit : ∀ x, ∃ w ∈ W', Pr x + w = x := fun x =>
    ⟨_, Submodule.projection_apply_mem hc.symm x, by
      rw [hPr]; exact Submodule.projection_add_projection_eq_self hc x⟩
  have hPρ : ∀ A x, Pr (ρ A x) = ρ A (Pr x) := fun A x => by
    obtain ⟨w, hw, hx⟩ := hsplit x
    conv_lhs => rw [← hx]
    rw [map_add, map_add, hPv _ (hV'ρ A _ (hPmem x)), (hPw _).2 (hW'ρ A _ hw), add_zero]
  -- the reproducing kernel at the pole `e_a`
  set ev : H →ₗ[ℝ] EuclideanCliffordAlgebra m :=
    (LinearMap.proj (standardBasisVector a) ∘ₗ cliffordPolynomialRealize m) ∘ₗ H.subtype
  set Z : EuclideanCliffordAlgebra m →ₗ[ℝ] H :=
    { toFun := fun c => (B.toDual hnd).symm ((cliffordScalarPair m).compl₂ ev c)
      map_add' := fun c c' => by rw [map_add, map_add]
      map_smul' := fun r c => by rw [map_smul, map_smul]; rfl }

  have hZ : ∀ c (x : H), B (Z c) x =
      ⟪c, cliffordPolynomialRealize m (x : CliffordPolynomial m) (standardBasisVector a)⟫ := by
    intro c x
    change (B.toDual hnd) ((B.toDual hnd).symm ((cliffordScalarPair m).compl₂ ev c)) x = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  -- the kernel is equivariant under the stabilizer of `e_a`
  have hZρ : ∀ R : Matrix.orthogonalGroup (Fin m) ℝ,
      linearSubstMap (orthogonalMatrix R) (standardBasisVector a) = standardBasisVector a →
      ∀ c, ρ R (Z c) = Z (cliffordOrthogonalAut R c) := by
    intro R hR c
    apply hext
    intro x
    conv_lhs => rw [← hρinv' R x]
    rw [hBρ, hZ, hZ, hρ, cliffordPolynomialRealize_formOrthogonalAction, inv_inv, hR,
      ← cliffordScalarPair_cliffordOrthogonalAut R, cliffordOrthogonalAut_apply_inv]
  have hZgrade : ∀ T : Finset (Fin m), T.card ≠ s → Z (euclideanCliffordMonomial m T) = 0 :=
    fun T hT => hext _ 0 fun x => by
      rw [hZ, map_zero, LinearMap.zero_apply, cliffordScalarPair_monomial,
        repr_eq_zero_of_mem_euclideanGrade
          (cliffordPolynomialRealize_mem_euclideanGrade x.2.2 _) hT]

  -- the matrix of an equivariant `Q` at the pole is diagonal
  have hoff : ∀ Q : H →ₗ[ℝ] H, (∀ A x, Q (ρ A x) = ρ A (Q x)) →
      ∀ S T : Finset (Fin m), a ∉ S → T ≠ S →
        B (Z (euclideanCliffordMonomial m T)) (Q (Z (euclideanCliffordMonomial m S))) = 0 := by
    intro Q hQ S T haS hTS
    by_cases hT : T.card = s
    swap
    · rw [hZgrade T hT, map_zero, LinearMap.zero_apply]
    by_cases hSc : S.card = s
    swap
    · rw [hZgrade S hSc, map_zero, map_zero]
    obtain ⟨j, hja, hj⟩ : ∃ j, j ≠ a ∧ ¬(j ∈ T ↔ j ∈ S) := by
      by_contra hcon
      push Not at hcon
      apply hTS
      symm
      exact eq_of_subset_of_card_le (fun x hx => (hcon x (fun h => haS (h ▸ hx))).2 hx)
        (by rw [hT, hSc])
    have hD := linearSubstMap_coordinateReflection_of_ne (Ne.symm hja)
    have h1 := hBρ (coordinateReflection j) (Z (euclideanCliffordMonomial m T))
      (Q (Z (euclideanCliffordMonomial m S)))
    rw [← hQ, hZρ _ hD, hZρ _ hD, cliffordOrthogonalAut_coordinateReflection_monomial,
      cliffordOrthogonalAut_coordinateReflection_monomial] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    by_cases hjT : j ∈ T <;> by_cases hjS : j ∈ S <;> simp only [hjT, hjS] at hj h1 <;>
      simp at h1 hj <;> linarith
  -- and constant along the `s`-subsets avoiding `a`
  have hconst : ∀ Q : H →ₗ[ℝ] H, (∀ A x, Q (ρ A x) = ρ A (Q x)) →
      ∀ S S' : Finset (Fin m), S.card = S'.card → a ∉ S → a ∉ S' →
        B (Z (euclideanCliffordMonomial m S)) (Q (Z (euclideanCliffordMonomial m S))) =
          B (Z (euclideanCliffordMonomial m S')) (Q (Z (euclideanCliffordMonomial m S'))) := by
    intro Q hQ S S' hcard haS haS'
    refine eq_of_forall_swap (a := a)
      (f := fun S => B (Z (euclideanCliffordMonomial m S)) (Q (Z (euclideanCliffordMonomial m S))))
      ?_ haS haS' hcard
    intro S i j hi hj hia hja
    obtain ⟨R, hR, α, hα, hΛ⟩ := exists_cliffordOrthogonalAut_monomial_eq hi hj hia hja
    have he : euclideanCliffordMonomial m (symmDiff (symmDiff S {i}) {j}) =
        α • cliffordOrthogonalAut R (euclideanCliffordMonomial m S) := by
      rw [hΛ, smul_smul, hα, one_smul]
    simp only [he, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← hZρ R hR, hQ, hBρ, ← mul_assoc, hα, one_mul]
  -- the vanishing criterion
  have hvan : ∀ x : H, (∀ A, ∀ S : Finset (Fin m), S.card = s → a ∉ S →
      B (Z (euclideanCliffordMonomial m S)) (ρ A x) = 0) → x = 0 := fun x hx =>
    Subtype.ext (eq_zero_of_forall_repr_formOrthogonalAction (a := a) (Or.inl hs) x.2
      fun A S hS haS => by
        have := hx A S hS haS
        rwa [hZ, hρ, cliffordScalarPair_monomial] at this)
  obtain ⟨S₀, hS₀sub, hS₀card⟩ := exists_subset_card_eq (s := univ.erase a) (n := s)
    (by rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]; omega)
  have haS₀ : a ∉ S₀ := fun h => (mem_erase.1 (hS₀sub h)).1 rfl
  by_cases hZ0 : Z (euclideanCliffordMonomial m S₀) = 0
  · left
    have hall : ∀ S : Finset (Fin m), S.card = s → a ∉ S → Z (euclideanCliffordMonomial m S) = 0 :=
      fun S hS haS => hdef _ (by
        have := hconst LinearMap.id (fun _ _ => rfl) S₀ S (by rw [hS₀card, hS]) haS₀ haS
        simp only [LinearMap.id_apply, hZ0, map_zero] at this

        exact this.symm)
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_bot]
    have := hvan ⟨P, hV hP⟩ fun A S hS haS => by
      rw [hall S hS haS, map_zero, LinearMap.zero_apply]
    exact congrArg Subtype.val this
  -- the eigenvalue of the projection on the kernel
  set e₀ := Z (euclideanCliffordMonomial m S₀)
  have hα₀ : B e₀ e₀ ≠ 0 := fun h => hZ0 (hdef _ h)
  set μ := B e₀ (Pr e₀) / B e₀ e₀ with hμ
  have hPrρ : ∀ A x, Pr (ρ A x) = ρ A (Pr x) := hPρ
  set T' : EuclideanCliffordAlgebra m →ₗ[ℝ] CliffordPolynomial m :=
    (H.subtype ∘ₗ Pr ∘ₗ Z ∘ₗ poleComplementProj a) -
      μ • (H.subtype ∘ₗ Z ∘ₗ poleComplementProj a)
  have hT'apply : ∀ c, T' c = ((Pr (Z (poleComplementProj a c)) : H) : CliffordPolynomial m) -
      μ • ((Z (poleComplementProj a c) : H) : CliffordPolynomial m) := fun c => rfl
  have hT'mem : ∀ c, T' c ∈ H := fun c => by
    rw [hT'apply]
    exact sub_mem (Subtype.mem _) (Submodule.smul_mem _ _ (Subtype.mem _))
  have hT'K : ∀ t : spinGroup (euclideanQuadraticForm m),
      linearSubstMap (spinMatrix t) (standardBasisVector a) = standardBasisVector a →
        ∀ c, spinConj t (T' c) =
          T' ((t : EuclideanCliffordAlgebra m) * c * star (t : EuclideanCliffordAlgebra m)) := by
    intro t ht c
    have hR : linearSubstMap (orthogonalMatrix (spinOrthogonal t)⁻¹) (standardBasisVector a) =
        standardBasisVector a :=
      linearSubstMap_inv_of_fix (by rwa [orthogonalMatrix_spinOrthogonal])
    rw [spinConj_eq_formOrthogonalAction, ← cliffordOrthogonalAut_spinOrthogonal_inv, hT'apply,
      hT'apply, map_sub, map_smul, ← hρ, ← hρ, ← hPρ, hZρ _ hR,
      poleComplementProj_cliffordOrthogonalAut hR]
  have hT'0 : ∀ c, cliffordPolynomialRealize m (T' c) (standardBasisVector a) = 0 := by
    set L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m :=
      (LinearMap.proj (standardBasisVector a) ∘ₗ cliffordPolynomialRealize m) ∘ₗ T'
    have hL : L = 0 := (euclideanCliffordBasis m).ext fun S => by
      rw [euclideanCliffordBasis_eq_monomial, LinearMap.zero_apply]
      change cliffordPolynomialRealize m (T' (euclideanCliffordMonomial m S))
        (standardBasisVector a) = 0
      rw [hT'apply, poleComplementProj_monomial]
      split_ifs with haS
      · simp
      · set y := cliffordPolynomialRealize m
          (((Pr (Z (euclideanCliffordMonomial m S)) : H) : CliffordPolynomial m) -
            μ • ((Z (euclideanCliffordMonomial m S) : H) : CliffordPolynomial m))
          (standardBasisVector a)
        rw [eq_sum_cliffordScalarPair_monomial y]
        refine Finset.sum_eq_zero fun T _ => ?_
        have hc : ⟪euclideanCliffordMonomial m T, y⟫ =
            B (Z (euclideanCliffordMonomial m T)) (Pr (Z (euclideanCliffordMonomial m S))) -
              μ * B (Z (euclideanCliffordMonomial m T)) (Z (euclideanCliffordMonomial m S)) := by
          simp only [y, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [hZ, hZ]
        rw [hc]
        refine smul_eq_zero.2 (Or.inl ?_)
        by_cases hTS : T = S
        · subst hTS
          by_cases hTc : T.card = s
          · have h1 := hconst Pr hPrρ S₀ T (by rw [hS₀card, hTc]) haS₀ haS
            have h2 := hconst LinearMap.id (fun _ _ => rfl) S₀ T (by rw [hS₀card, hTc]) haS₀ haS
            simp only [LinearMap.id_apply] at h2
            rw [← h1, ← h2]
            change B e₀ (Pr e₀) - μ * B e₀ e₀ = 0
            rw [hμ, div_mul_cancel₀ _ hα₀, sub_self]
          · rw [hZgrade T hTc, map_zero, map_zero, LinearMap.zero_apply, mul_zero, sub_zero]
        · rw [hoff Pr hPrρ S T haS hTS,
            show B (Z (euclideanCliffordMonomial m T)) (Z (euclideanCliffordMonomial m S)) = 0 from
              hoff LinearMap.id (fun _ _ => rfl) S T haS hTS, mul_zero, sub_zero]
    intro c
    exact LinearMap.congr_fun hL c
  have hT'z := eq_zero_of_spinConj_equivariant_of_eval_eq_zero hm T' hT'mem hT'K hT'0
  have hPZ : ∀ S : Finset (Fin m), a ∉ S →
      Pr (Z (euclideanCliffordMonomial m S)) = μ • Z (euclideanCliffordMonomial m S) := by
    intro S haS
    have h := hT'z (euclideanCliffordMonomial m S)
    rw [hT'apply, poleComplementProj_monomial, ite_eq_right haS] at h
    exact Subtype.ext (sub_eq_zero.1 h)
  have hμμ : μ * μ = μ := by
    have h1 : Pr (Pr e₀) = Pr e₀ := hPv _ (hPmem _)
    rw [hPZ S₀ haS₀, map_smul, hPZ S₀ haS₀, smul_smul] at h1
    have h3 := congrArg (B e₀) h1
    simp only [map_smul, smul_eq_mul] at h3
    exact mul_right_cancel₀ hα₀ h3

  have hμ01 : μ = 0 ∨ μ = 1 := by
    have : μ * (μ - 1) = 0 := by rw [mul_sub, mul_one, hμμ, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  rcases hμ01 with h0 | h1
  · left
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_bot]
    have := hvan ⟨P, hV hP⟩ fun A S hS haS => by
      have hW : Z (euclideanCliffordMonomial m S) ∈ W' := by
        rw [← hPw, hPZ S haS, h0, zero_smul]
      rw [hsymm]
      exact (LinearMap.BilinForm.mem_orthogonal_iff.1 hW) _ (hV'ρ A _ hP)
    exact congrArg Subtype.val this
  · right
    refine le_antisymm hV fun P hP => ?_
    obtain ⟨w, hw, hxw⟩ := hsplit ⟨P, hP⟩
    have hw0 : w = 0 := hvan w fun A S hS haS => by
      have hV' : Z (euclideanCliffordMonomial m S) ∈ V' := by
        rw [← one_smul ℝ (Z (euclideanCliffordMonomial m S)), ← h1, ← hPZ S haS]
        exact hPmem _
      exact (LinearMap.BilinForm.mem_orthogonal_iff.1 (hW'ρ A w hw)) _ hV'
    rw [hw0, add_zero] at hxw
    have := hPmem ⟨P, hP⟩
    rw [hxw] at this
    exact this

/-- **[DLS11, Theorem 2]: the `O(m)`-modules `H^s_k` are irreducible**, `m ≥ 3`, every `s`, `k`:
a subspace of `H^s_k` invariant under every `A ∈ O(m)` (`formOrthogonalAction`) is `0` or `H^s_k`.
For `s < m` this is `hodgeDeRham_eq_bot_or_eq_of_invariant_of_lt`; `H^m_k` is `ℝ e_N` for `k = 0`
and `0` otherwise, and `H^s_k = 0` for `s > m`. -/
theorem hodgeDeRham_eq_bot_or_eq_of_invariant (hm : 3 ≤ m) {s k : ℕ}
    {V : Submodule ℝ (CliffordPolynomial m)} (hV : V ≤ hodgeDeRhamSubmodule m s k)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    V = ⊥ ∨ V = hodgeDeRhamSubmodule m s k := by
  rcases lt_trichotomy s m with hs | rfl | hs
  · exact hodgeDeRham_eq_bot_or_eq_of_invariant_of_lt hm hs hV hinv
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · by_cases hV0 : V = ⊥
      · exact Or.inl hV0
      · right
        obtain ⟨P, hP, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
        obtain ⟨r, rfl⟩ := mem_hodgeDeRham_self_zero_iff.1 (hV hP)
        have hr : r ≠ 0 := fun h => hP0 (by rw [h, zero_smul])
        refine le_antisymm hV fun Q hQ => ?_
        obtain ⟨r', rfl⟩ := mem_hodgeDeRham_self_zero_iff.1 hQ
        rw [show r' • CliffordPolynomial.ofClifford (euclideanPseudoscalar _) =
          (r' / r) • (r • CliffordPolynomial.ofClifford (euclideanPseudoscalar _)) by
            rw [smul_smul, div_mul_cancel₀ _ hr]]
        exact V.smul_mem _ hP
    · left
      exact eq_bot_iff.2 (hV.trans (hodgeDeRhamSubmodule_self_eq_bot (by omega)).le)
  · left
    exact eq_bot_iff.2 (hV.trans (hodgeDeRhamSubmodule_eq_bot_of_lt hs).le)

end CliffordAnalysis

