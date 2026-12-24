/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.SeparatelyMonogenicCauchy
public import CliffordAnalysis.Spherical.JacobiFactorOrthogonality
public import CliffordAnalysis.Spherical.HodgeTwoSided

/-!
# The products `P(x₁) Q(x₂)` of Theorem 4.5

Theorem 4.5 of [DSS92, II.4, pp. 262–263] builds its basis from the products
`P_k^{(i)}(x₁) P_ℓ^{(j)}(x₂)` of `Γ(0, m₁) ∪ {0}`- and `Γ(0, m₂) ∪ {0}`-valued bases of
`M⁺(m₁; k)` and `M⁺(m₂; ℓ)`; its proof (p. 263) observes that these products lie in `M⁺_{(k,ℓ)}`,
"as any two elements in `Γ(0, m₁)` and `Γ(0, m₂)` are commuting or anticommuting". This file
proves that, and the orthogonality of the resulting `M^{(i,j)}_{k,ℓ}` for the same `(k, ℓ)` with
the products themselves, for `ℝ^{a+b} = ℝ^a × ℝ^b`.

* `coordExtendIsometry`, `polyEmbed` (`Polynomial/CoordinateEmbedding.lean`) — for an embedding
  `e : Fin m ↪ Fin n` of coordinates, the algebra map `CliffordPolynomial m → CliffordPolynomial n`;
  the two blocks are `Fin.castAddEmb b` and `Fin.natAddEmb a`.
* `blockDirac_map_polyEmbed`, `blockEuler_map_polyEmbed`, `blockDirac_polyEmbed_of_disjoint`,
  `blockEuler_polyEmbed_of_disjoint` — the block operators of the image block act as the operators of
  `ℝ^m`, those of a disjoint block vanish.
* `generator_mul_cliffordMap`, `generator_smul_polyEmbed_mul` — a generator outside the block passes
  the embedded algebra through the grade involution: `e_j map(c) = map(ĉ) e_j`.
* `polyEmbed_mul_mem_separatelyMonogenicSubmodule` — **`P(x₁) Q(x₂) ∈ M⁺_{(k,ℓ)}`** for
  `P ∈ M⁺(a; k)` and `Q ∈ M⁺(b; ℓ)`: `∂_{x₂}(P(x₁) Q(x₂)) = P̂(x₁) ∂_{x₂} Q(x₂)`.
* `biSphereRestrict_polyEmbed_mul`, `integral_coord_conj_mul_cliffordMap` — on
  `S^{a−1} × S^{b−1}` the product restricts to `P(ω₁) Q(ω₂)`, and the pairing of embedded
  restrictions is the embedded pairing.
* `sphereInner_jacobiFactor_polyEmbed_mul_eq_zero` — **Theorem 4.5, orthogonality for the same
  `(k, ℓ)`**: `S_{s,k,ℓ} P(x₁)Q(x₂) ⊥ S_{s,k,ℓ} P'(x₁)Q'(x₂)` in `L₂(S^{a+b−1})` when `P ⊥ P'`, or
  when `(P, P)` is real, `P' = P` and `Q ⊥ Q'` (`Spherical/JacobiFactorOrthogonality.lean`).

## Deviations from the source

The source's `Γ(0, m_j) ∪ {0}`-valuedness, which it uses for the commutation of the factors, is not
needed for `P(x₁) Q(x₂) ∈ M⁺_{(k,ℓ)}`: a generator `e_j` of the second block passes `P(x₁)` as its
grade involute `P̂(x₁)`, whatever the parity. It enters only through the realness of `(P, P)`, which
the case `i = i'`, `j ≠ j'` needs. Values are in `Cl_{0,a+b}`, the factors embedded from `Cl_{0,a}` and
`Cl_{0,b}`. That the products of bases form a basis of `M⁺_{(k,ℓ)}` is
`Harmonic/Polyaxial/SeparatelyMonogenicProductBasis.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

section Operators

variable {m n : ℕ} (e : Fin m ↪ Fin n)

/-- **The block Dirac operator of the image block**: `∂_{e(·)} polyEmbed F = polyEmbed (∂ F)`. -/
theorem blockDirac_map_polyEmbed (F : CliffordPolynomial m) :
    blockDirac (univ.map e) (polyEmbed e F) = polyEmbed e (polynomialDirac F) := by
  rw [blockDirac_apply, Finset.sum_map, polynomialDirac_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polyEmbed_smul, polynomialPartialDerivative_polyEmbed]
  exact congrArg (· • _) (cliffordMap_coordExtend_generator e i).symm

/-- A block disjoint from the image does not see `polyEmbed F`. -/
theorem blockDirac_polyEmbed_of_disjoint {S : Finset (Fin n)} (hS : ∀ j ∈ S, j ∉ Set.range e)
    (F : CliffordPolynomial m) : blockDirac S (polyEmbed e F) = 0 := by
  rw [blockDirac_apply]
  exact Finset.sum_eq_zero fun j hj => by
    rw [polynomialPartialDerivative_polyEmbed_of_notMem e (hS j hj), smul_zero]

theorem blockEuler_map_polyEmbed (F : CliffordPolynomial m) :
    blockEuler (univ.map e) (polyEmbed e F) = polyEmbed e (polynomialEuler F) := by
  rw [blockEuler_apply, Finset.sum_map, polynomialEuler_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polynomialPartialDerivative_polyEmbed, polyEmbed_coordinateMultiplication]

theorem blockEuler_polyEmbed_of_disjoint {S : Finset (Fin n)} (hS : ∀ j ∈ S, j ∉ Set.range e)
    (F : CliffordPolynomial m) : blockEuler S (polyEmbed e F) = 0 := by
  rw [blockEuler_apply]
  exact Finset.sum_eq_zero fun j hj => by
    rw [polynomialPartialDerivative_polyEmbed_of_notMem e (hS j hj), map_zero]

/-- **A generator outside the block passes the embedded algebra through the grade involution**:
`e_j · map(c) = map(ĉ) · e_j` for `j` outside the range of `e`. -/
theorem generator_mul_cliffordMap {j : Fin n} (hj : j ∉ Set.range e) (c : EuclideanCliffordAlgebra m) :
    euclideanCliffordGenerator j * CliffordAlgebra.map (coordExtendIsometry e) c =
      CliffordAlgebra.map (coordExtendIsometry e) (CliffordAlgebra.involute c) *
        euclideanCliffordGenerator j := by
  induction c using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι v =>
      have hv : CliffordAlgebra.ι (euclideanQuadraticForm m) v =
          ∑ i, v i • euclideanCliffordGenerator i := by
        conv_lhs => rw [show v = ∑ i, v i • standardBasisVector i by
          funext k; simp [standardBasisVector, Pi.single_apply]]
        simp [map_sum, map_smul, euclideanCliffordGenerator]
      rw [CliffordAlgebra.involute_ι, map_neg, hv, map_sum, Finset.mul_sum, neg_mul,
        Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, cliffordMap_coordExtend_generator, mul_smul_comm, smul_mul_assoc,
        ← smul_neg, ← neg_mul]
      congr 1
      rw [neg_mul]
      exact eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute
        fun h => hj ⟨i, h.symm⟩)
  | mul x y hx hy =>
      rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc, ← map_mul, ← map_mul]
  | add x y hx hy => rw [map_add, mul_add, hx, hy, map_add, map_add, add_mul]

/-- `e_j · (polyEmbed F · H) = polyEmbed F̂ · (e_j · H)` for `j` outside the range of `e`. -/
theorem generator_smul_polyEmbed_mul {j : Fin n} (hj : j ∉ Set.range e) (F : CliffordPolynomial m)
    (H : CliffordPolynomial n) :
    euclideanCliffordGenerator j • (polyEmbed e F * H) =
      polyEmbed e (polyInvolute m F) * (euclideanCliffordGenerator j • H) := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      induction H using TensorProduct.inductionOn with
      | tmul c q =>
          simp only [polyEmbed_tmul, polyInvolute, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
            LinearMap.id_apply, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul',
            smul_eq_mul, ← mul_assoc, generator_mul_cliffordMap e hj]
      | add H₁ H₂ h₁ h₂ => rw [mul_add, smul_add, h₁, h₂, smul_add, mul_add]
  | add F G hF hG => rw [map_add, add_mul, smul_add, hF, hG, map_add, map_add, add_mul]

end Operators

section Products

variable {n : ℕ}

theorem cliffordSmul_mul (c : EuclideanCliffordAlgebra n) (F G : CliffordPolynomial n) :
    c • (F * G) = (c • F) * G := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      induction G using TensorProduct.inductionOn with
      | tmul b q => simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul', mul_assoc]
      | add G₁ G₂ h₁ h₂ => rw [mul_add, smul_add, h₁, h₂, mul_add]
  | add F₁ F₂ h₁ h₂ => rw [add_mul, smul_add, h₁, h₂, smul_add, add_mul]

theorem polynomialCoordinateMultiplication_mul_left (i : Fin n) (F G : CliffordPolynomial n) :
    polynomialCoordinateMultiplication i (F * G) = polynomialCoordinateMultiplication i F * G := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      induction G using TensorProduct.inductionOn with
      | tmul b q =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul]
          rw [show ((a * b) ⊗ₜ[ℝ] (p * q) : CliffordPolynomial n) = CliffordPolynomial.tmul _ _ from rfl,
            show (a ⊗ₜ[ℝ] p : CliffordPolynomial n) = CliffordPolynomial.tmul _ _ from rfl,
            polynomialCoordinateMultiplication_tmul, polynomialCoordinateMultiplication_tmul,
            CliffordPolynomial.tmul, CliffordPolynomial.tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_assoc]
      | add G₁ G₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, mul_add]
  | add F₁ F₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]

theorem polynomialCoordinateMultiplication_mul_right (i : Fin n) (F G : CliffordPolynomial n) :
    polynomialCoordinateMultiplication i (F * G) = F * polynomialCoordinateMultiplication i G := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      induction G using TensorProduct.inductionOn with
      | tmul b q =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul]
          rw [show ((a * b) ⊗ₜ[ℝ] (p * q) : CliffordPolynomial n) = CliffordPolynomial.tmul _ _ from rfl,
            show (b ⊗ₜ[ℝ] q : CliffordPolynomial n) = CliffordPolynomial.tmul _ _ from rfl,
            polynomialCoordinateMultiplication_tmul, polynomialCoordinateMultiplication_tmul,
            CliffordPolynomial.tmul, CliffordPolynomial.tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_left_comm]
      | add G₁ G₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
  | add F₁ F₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, add_mul]

end Products

section TwoBlocks

variable {a b : ℕ}

local notation "L" => polyEmbed (Fin.castAddEmb b)
local notation "R" => polyEmbed (Fin.natAddEmb a)

theorem firstBlock_eq_map : firstBlock a b = univ.map (Fin.castAddEmb b) := rfl

theorem secondBlock_eq_map : secondBlock a b = univ.map (Fin.natAddEmb a) := rfl

theorem notMem_range_natAddEmb_of_mem_firstBlock {i : Fin (a + b)} (hi : i ∈ firstBlock a b) :
    i ∉ Set.range (Fin.natAddEmb a : Fin b ↪ Fin (a + b)) := by
  rintro ⟨j, rfl⟩
  obtain ⟨k, -, hk⟩ := Finset.mem_map.1 hi
  have h := congrArg Fin.val hk
  simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.natAddEmb_apply, Fin.val_natAdd] at h
  omega

theorem notMem_range_castAddEmb_of_mem_secondBlock {i : Fin (a + b)} (hi : i ∈ secondBlock a b) :
    i ∉ Set.range (Fin.castAddEmb b : Fin a ↪ Fin (a + b)) := by
  rintro ⟨j, rfl⟩
  obtain ⟨k, -, hk⟩ := Finset.mem_map.1 hi
  have h := congrArg Fin.val hk
  simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.natAddEmb_apply, Fin.val_natAdd] at h
  omega

/-- **The products `P(x₁) Q(x₂)` lie in `M⁺_{(k,ℓ)}`** ([DSS92, II.4, proof of Theorem 4.5,
p. 263]): for `P ∈ M⁺(a; k)` and `Q ∈ M⁺(b; ℓ)`, embedded in `ℝ^{a+b}` along the two blocks,
`P(x₁) Q(x₂) ∈ M⁺_{(k,ℓ)}`: `∂_{x₁}` sees only `P`, and `∂_{x₂} = ∑ e_j ∂_j` passes `P(x₁)` as
`P̂(x₁)`, so `∂_{x₂}(P(x₁) Q(x₂)) = P̂(x₁) ∂_{x₂} Q(x₂) = 0`; no parity of `P` is needed. -/
theorem polyEmbed_mul_mem_separatelyMonogenicSubmodule {k l : ℕ} {P : CliffordPolynomial a}
    {Q : CliffordPolynomial b} (hP : P ∈ homogeneousMonogenicSubmodule a k)
    (hQ : Q ∈ homogeneousMonogenicSubmodule b l) :
    L P * R Q ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l := by
  obtain ⟨hPh, hPD⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  obtain ⟨hQh, hQD⟩ := (mem_homogeneousMonogenicSubmodule Q).1 hQ
  have hR0 : ∀ i ∈ firstBlock a b, polynomialPartialDerivative i (R Q) = 0 := fun i hi =>
    polynomialPartialDerivative_polyEmbed_of_notMem _ (notMem_range_natAddEmb_of_mem_firstBlock hi) Q
  have hL0 : ∀ j ∈ secondBlock a b, polynomialPartialDerivative j (L P) = 0 := fun j hj =>
    polynomialPartialDerivative_polyEmbed_of_notMem _ (notMem_range_castAddEmb_of_mem_secondBlock hj) P
  refine mem_separatelyMonogenicSubmodule.2 ⟨?_, ?_, ?_, ?_⟩
  · -- `∂_{x₁}`
    have h : blockDirac (firstBlock a b) (L P * R Q) = blockDirac (firstBlock a b) (L P) * R Q := by
      rw [blockDirac_apply, blockDirac_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [polynomialPartialDerivative_mul, hR0 i hi, mul_zero, add_zero, cliffordSmul_mul]
    rw [h, firstBlock_eq_map, blockDirac_map_polyEmbed, hPD, map_zero, zero_mul]
  · -- `∂_{x₂}`
    have h : blockDirac (secondBlock a b) (L P * R Q) =
        L (polyInvolute a P) * blockDirac (secondBlock a b) (R Q) := by
      rw [blockDirac_apply, blockDirac_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [polynomialPartialDerivative_mul, hL0 j hj, zero_mul, zero_add,
        generator_smul_polyEmbed_mul _ (notMem_range_castAddEmb_of_mem_secondBlock hj)]
    rw [h, secondBlock_eq_map, blockDirac_map_polyEmbed, hQD, map_zero, mul_zero]
  · -- `E₁`
    have h : blockEuler (firstBlock a b) (L P * R Q) = blockEuler (firstBlock a b) (L P) * R Q := by
      rw [blockEuler_apply, blockEuler_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [polynomialPartialDerivative_mul, hR0 i hi, mul_zero, add_zero,
        polynomialCoordinateMultiplication_mul_left]
    rw [h, firstBlock_eq_map, blockEuler_map_polyEmbed, polynomialEuler_eq_nsmul_of_mem_homogeneous hPh,
      map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_mul_assoc]
  · -- `E₂`
    have h : blockEuler (secondBlock a b) (L P * R Q) = L P * blockEuler (secondBlock a b) (R Q) := by
      rw [blockEuler_apply, blockEuler_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [polynomialPartialDerivative_mul, hL0 j hj, zero_mul, zero_add,
        polynomialCoordinateMultiplication_mul_right]
    rw [h, secondBlock_eq_map, blockEuler_map_polyEmbed, polynomialEuler_eq_nsmul_of_mem_homogeneous hQh,
      map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, mul_smul_comm]

end TwoBlocks

section Restriction

variable {m n : ℕ} (e : Fin m ↪ Fin n)

theorem cliffordPolynomialRealize_polyEmbed (F : CliffordPolynomial m) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polyEmbed e F) x =
      CliffordAlgebra.map (coordExtendIsometry e) (cliffordPolynomialRealize m F (x ∘ e)) := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      rw [polyEmbed_tmul]
      change cliffordPolynomialRealize n (CliffordPolynomial.tmul _ _) x =
        CliffordAlgebra.map _ (cliffordPolynomialRealize m (CliffordPolynomial.tmul _ _) _)
      rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, MvPolynomial.eval_rename,
        map_smul]
  | add F G hF hG => simp only [map_add, Pi.add_apply, hF, hG]

/-- The Clifford map of an isometry commutes with conjugation. -/
theorem cliffordConj_cliffordMap (c : EuclideanCliffordAlgebra m) :
    cliffordConj (CliffordAlgebra.map (coordExtendIsometry e) c) =
      CliffordAlgebra.map (coordExtendIsometry e) (cliffordConj c) := by
  induction c using CliffordAlgebra.induction with
  | algebraMap r => simp [cliffordConj_apply]
  | ι v => simp [cliffordConj_apply]
  | mul x y hx hy => rw [map_mul, cliffordConj_mul, hx, hy, cliffordConj_mul, map_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The Clifford map in coordinates, a continuous linear map. -/
def cliffordMapCoord : EuclideanCliffordCoordinates m →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
    (CliffordAlgebra.map (coordExtendIsometry e)).toLinearMap ∘ₗ
      (euclideanCliffordCoordinateEquiv m).symm.toLinearMap)

theorem cliffordMapCoord_apply (c : EuclideanCliffordAlgebra m) :
    cliffordMapCoord e (euclideanCliffordCoordinateEquiv m c) =
      euclideanCliffordCoordinateEquiv n (CliffordAlgebra.map (coordExtendIsometry e) c) := by
  simp [cliffordMapCoord]

/-- **The sphere pairing of embedded restrictions** is the embedded pairing:
`∫ (map P̃)‾ map P̃' = map (P̃, P̃')`, in coordinates. -/
theorem integral_coord_conj_mul_cliffordMap (P P' : CliffordPolynomial m) :
    (∫ ω, euclideanCliffordCoordinateEquiv n
        (cliffordConj (CliffordAlgebra.map (coordExtendIsometry e) (sphereRestrict m P ω)) *
          CliffordAlgebra.map (coordExtendIsometry e) (sphereRestrict m P' ω)) ∂sphereMeasure m) =
      euclideanCliffordCoordinateEquiv n (CliffordAlgebra.map (coordExtendIsometry e)
        (sphereInner (sphereRestrict m P) (sphereRestrict m P'))) := by
  have hint : MeasureTheory.Integrable (sphereCoordinates fun ω =>
      cliffordConj (sphereRestrict m P ω) * sphereRestrict m P' ω) (sphereMeasure m) :=
    integrable_sphereMeasure_of_continuous (continuous_sphereCoordinates_cliffordConj_mul
      (continuous_sphereCoordinates_sphereRestrict P) (continuous_sphereCoordinates_sphereRestrict P'))
  rw [sphereInner, sphereIntegral, ← cliffordMapCoord_apply, LinearEquiv.apply_symm_apply,
    ← (cliffordMapCoord e).integral_comp_comm hint]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [sphereCoordinates, cliffordMapCoord_apply, cliffordConj_cliffordMap, map_mul]

end Restriction

section TheoremFourFive

variable {a b : ℕ}

local notation "L" => polyEmbed (Fin.castAddEmb b)
local notation "R" => polyEmbed (Fin.natAddEmb a)

/-- **The restriction of `P(x₁) Q(x₂)` to `S^{a−1} × S^{b−1}` is `P(ω₁) Q(ω₂)`**, the factors
embedded in `Cl_{0,a+b}`. -/
theorem biSphereRestrict_polyEmbed_mul (P : CliffordPolynomial a) (Q : CliffordPolynomial b) :
    biSphereRestrict (L P * R Q) = fun p =>
      CliffordAlgebra.map (coordExtendIsometry (Fin.castAddEmb b)) (sphereRestrict a P p.1) *
        CliffordAlgebra.map (coordExtendIsometry (Fin.natAddEmb a)) (sphereRestrict b Q p.2) := by
  funext p
  rw [biSphereRestrict, cliffordPolynomialRealize_mul, cliffordPolynomialRealize_polyEmbed,
    cliffordPolynomialRealize_polyEmbed, sphereRestrict_apply, sphereRestrict_apply]
  congr 2 <;> exact congrArg _ (funext fun j => by simp [biSpherePoint])

/-- **Theorem 4.5, the orthogonality of the basis `M^{(i,j)}_{k,ℓ}` for the same `(k, ℓ)`, with the
source's products** ([DSS92, II.4, Theorem 4.5 and its proof, pp. 262–263]): for `P, P' ∈ M⁺(a; k)`
and `Q, Q' ∈ M⁺(b; ℓ)`, the elements
`S_{s,k,ℓ} P(x₁)Q(x₂)` and `S_{s,k,ℓ} P'(x₁)Q'(x₂)` are orthogonal in `L₂(S^{a+b−1})` when
`P ⊥ P'` in `L₂(S^{a−1})`, or when `(P, P)` is real (as for `Γ(0, a)`-valued `P`), `P' = P` and
`Q ⊥ Q'` in `L₂(S^{b−1})`. -/
theorem sphereInner_jacobiFactor_polyEmbed_mul_eq_zero (ha : 0 < a) (hb : 0 < b) {k l s : ℕ}
    (hkl : k + l ≤ s) {P P' : CliffordPolynomial a} {Q Q' : CliffordPolynomial b}
    (hP : P ∈ homogeneousMonogenicSubmodule a k) (hP' : P' ∈ homogeneousMonogenicSubmodule a k)
    (hQ : Q ∈ homogeneousMonogenicSubmodule b l) (hQ' : Q' ∈ homogeneousMonogenicSubmodule b l)
    (h : sphereInner (sphereRestrict a P) (sphereRestrict a P') = 0 ∨
      ((∃ c : ℝ, sphereInner (sphereRestrict a P) (sphereRestrict a P') =
          algebraMap ℝ _ c) ∧ sphereInner (sphereRestrict b Q) (sphereRestrict b Q') = 0)) :
    sphereInner
        (sphereRestrict (a + b) (jacobiFactor (firstBlock a b) (secondBlock a b) s k l (L P * R Q)))
        (sphereRestrict (a + b)
          (jacobiFactor (firstBlock a b) (secondBlock a b) s k l (L P' * R Q'))) = 0 := by
  have hcont : ∀ {m n : ℕ} (e : Fin m ↪ Fin n) (F : CliffordPolynomial m),
      Continuous fun ω => euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.map (coordExtendIsometry e) (sphereRestrict m F ω)) := fun e F =>
    ((cliffordMapCoord e).continuous.comp (continuous_sphereCoordinates_sphereRestrict F)).congr
      fun ω => cliffordMapCoord_apply e _
  refine sphereInner_jacobiFactor_eq_zero_of_mul ha hb
    (polyEmbed_mul_mem_separatelyMonogenicSubmodule hP hQ)
    (polyEmbed_mul_mem_separatelyMonogenicSubmodule hP' hQ') hkl
    (biSphereRestrict_polyEmbed_mul P Q) (biSphereRestrict_polyEmbed_mul P' Q')
    (hcont _ P) (hcont _ P') (hcont _ Q) (hcont _ Q') ?_
  rw [integral_coord_conj_mul_cliffordMap, integral_coord_conj_mul_cliffordMap]
  rcases h with h | ⟨⟨c, hc⟩, h⟩
  · left; rw [h, map_zero, map_zero]
  · right
    refine ⟨⟨c, ?_⟩, by rw [h, map_zero, map_zero]⟩
    rw [LinearEquiv.symm_apply_apply, hc, AlgHom.commutes]

end TheoremFourFive

end CliffordAnalysis
