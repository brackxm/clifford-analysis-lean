/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.Position
public import CliffordAnalysis.Euclidean.Grade
public import Mathlib.RingTheory.Flat.Basic

/-!
# Embedding the coordinates of `ℝ^m` into `ℝ^n`

For an embedding `e : Fin m ↪ Fin n` of coordinates:

* `coordExtendIsometry` — the isometry `ℝ^m → ℝ^n` extending by zero, and
  `CliffordAlgebra.map (coordExtendIsometry e) : Cl_{0,m} → Cl_{0,n}`, `eᵢ ↦ e_{e(i)}`
  (`cliffordMap_coordExtend_generator`);
* `polyEmbed` — the algebra map `CliffordPolynomial m → CliffordPolynomial n`, the Clifford
  coefficients through `eᵢ ↦ e_{e(i)}`, the variables through `xᵢ ↦ x_{e(i)}`;
  `∂_{e(i)} polyEmbed F = polyEmbed (∂ᵢ F)`, and `∂_j polyEmbed F = 0` off the range of `e`;
* for a strictly increasing `e`: `cliffordMap_coordExtend_monomial` — `e_B ↦ e_{e(B)}`, so the
  Clifford map is injective (`cliffordMap_coordExtend_injective`), keeps the grades
  (`cliffordMap_coordExtend_mem_euclideanGrade`), and so is `polyEmbed` (`polyEmbed_injective`).

The block embeddings `Fin.castAddEmb b`, `Fin.natAddEmb a` serve the polyaxial modules
(`Harmonic/Polyaxial/SeparatelyMonogenicProducts.lean`, where the first part was until
[Del10]); `Fin.succEmb m`, `ℝ^m` as the `x₀ = 0` hyperplane of `ℝ^{m+1}`, serves
`Spherical/MoisilTheodorescoPotentials.lean`.
-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m n : ℕ} (e : Fin m ↪ Fin n)

variable {m n : ℕ} (e : Fin m ↪ Fin n)

/-- Extension by zero along `e`, `v ↦ (v ∘ e⁻¹ on the range, 0 off it)`. -/
def coordExtend : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Function.ExtendByZero.linearMap ℝ ℝ e

theorem coordExtend_apply_self (v : Fin m → ℝ) (i : Fin m) : coordExtend e v (e i) = v i :=
  e.injective.extend_apply _ _ _

theorem coordExtend_apply_of_notMem (v : Fin m → ℝ) {j : Fin n} (hj : j ∉ Set.range e) :
    coordExtend e v j = 0 :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hj ⟨i, hi⟩

/-- The sum of a function vanishing off the range of `e` is its sum along `e`. -/
private theorem sum_eq_sum_embedding {f : Fin n → ℝ} (hf : ∀ j ∉ Set.range e, f j = 0) :
    ∑ j, f j = ∑ i, f (e i) := by
  classical
  rw [← Finset.sum_map Finset.univ e f]
  exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj =>
    hf j fun ⟨i, hi⟩ => hj (by simp [← hi])).symm

/-- Extension by zero is an isometry of the Euclidean quadratic forms. -/
def coordExtendIsometry :
    (euclideanQuadraticForm m).Isometry (euclideanQuadraticForm n) where
  toLinearMap := coordExtend e
  map_app' v := by
    simp only [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply]
    rw [sum_eq_sum_embedding e fun j hj => by simp [coordExtend_apply_of_notMem e v hj]]
    simp [coordExtend_apply_self]

private theorem coordExtend_standardBasisVector (i : Fin m) :
    coordExtend e (standardBasisVector i) = standardBasisVector (e i) := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i', rfl⟩ := hj
    rw [coordExtend_apply_self]
    simp [standardBasisVector, Pi.single_apply, e.injective.eq_iff]
  · rw [coordExtend_apply_of_notMem e _ hj]
    simp [standardBasisVector, show j ≠ e i from fun h => hj ⟨i, h.symm⟩]

/-- The embedding of the generators: `e_i ↦ e_{e(i)}`. -/
theorem cliffordMap_coordExtend_generator (i : Fin m) :
    CliffordAlgebra.map (coordExtendIsometry e) (euclideanCliffordGenerator i) =
      euclideanCliffordGenerator (e i) := by
  rw [euclideanCliffordGenerator, CliffordAlgebra.map_apply_ι]
  exact congrArg _ (coordExtend_standardBasisVector e i)

/-- **The polynomial embedding** `CliffordPolynomial m → CliffordPolynomial n` along `e`: the
Clifford coefficients through `e_i ↦ e_{e(i)}`, the variables through `xᵢ ↦ x_{e(i)}`. -/
def polyEmbed : CliffordPolynomial m →ₐ[ℝ] CliffordPolynomial n :=
  Algebra.TensorProduct.map (CliffordAlgebra.map (coordExtendIsometry e))
    (MvPolynomial.rename e)

theorem polyEmbed_tmul (c : EuclideanCliffordAlgebra m) (p : MvPolynomial (Fin m) ℝ) :
    polyEmbed e (c ⊗ₜ[ℝ] p) =
      CliffordAlgebra.map (coordExtendIsometry e) c ⊗ₜ[ℝ] MvPolynomial.rename e p :=
  rfl

/-- `polyEmbed` turns the Clifford action into the embedded one. -/
theorem polyEmbed_smul (c : EuclideanCliffordAlgebra m) (F : CliffordPolynomial m) :
    polyEmbed e (c • F) = CliffordAlgebra.map (coordExtendIsometry e) c • polyEmbed e F := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      rw [TensorProduct.smul_tmul', polyEmbed_tmul, polyEmbed_tmul, smul_eq_mul, map_mul,
        TensorProduct.smul_tmul', smul_eq_mul]
  | add F G hF hG => rw [smul_add, map_add, hF, hG, map_add, smul_add]

/-- `∂_{e(i)} (polyEmbed F) = polyEmbed (∂ᵢ F)`. -/
theorem polynomialPartialDerivative_polyEmbed (i : Fin m) (F : CliffordPolynomial m) :
    polynomialPartialDerivative (e i) (polyEmbed e F) =
      polyEmbed e (polynomialPartialDerivative i F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      rw [polyEmbed_tmul, show (CliffordAlgebra.map (coordExtendIsometry e) a ⊗ₜ[ℝ]
          MvPolynomial.rename e p : CliffordPolynomial n) = CliffordPolynomial.tmul _ _ from rfl,
        polynomialPartialDerivative_tmul,
        show (a ⊗ₜ[ℝ] p : CliffordPolynomial m) = CliffordPolynomial.tmul a p from rfl,
        polynomialPartialDerivative_tmul, MvPolynomial.pderiv_rename e.injective]
      rfl
  | add F G hF hG => rw [map_add, map_add, hF, hG, map_add, map_add]

/-- `∂_j (polyEmbed F) = 0` for `j` outside the range of `e`. -/
theorem polynomialPartialDerivative_polyEmbed_of_notMem {j : Fin n} (hj : j ∉ Set.range e)
    (F : CliffordPolynomial m) : polynomialPartialDerivative j (polyEmbed e F) = 0 := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      rw [polyEmbed_tmul, show (CliffordAlgebra.map (coordExtendIsometry e) a ⊗ₜ[ℝ]
          MvPolynomial.rename e p : CliffordPolynomial n) = CliffordPolynomial.tmul _ _ from rfl,
        polynomialPartialDerivative_tmul, MvPolynomial.pderiv_eq_zero_of_notMem_vars, CliffordPolynomial.tmul,
        TensorProduct.tmul_zero]
      intro hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename e p hv)
      exact hj ⟨i, rfl⟩
  | add F G hF hG => rw [map_add, map_add, hF, hG, add_zero]


/-- `polyEmbed (xᵢ F) = x_{e(i)} polyEmbed F`. -/
theorem polyEmbed_coordinateMultiplication (i : Fin m) (F : CliffordPolynomial m) :
    polyEmbed e (polynomialCoordinateMultiplication i F) =
      polynomialCoordinateMultiplication (e i) (polyEmbed e F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      rw [show (a ⊗ₜ[ℝ] p : CliffordPolynomial m) = CliffordPolynomial.tmul a p from rfl,
        polynomialCoordinateMultiplication_tmul, polyEmbed_tmul, polyEmbed_tmul,
        show (CliffordAlgebra.map (coordExtendIsometry e) a ⊗ₜ[ℝ]
          MvPolynomial.rename e p : CliffordPolynomial n) = CliffordPolynomial.tmul _ _ from rfl,
        polynomialCoordinateMultiplication_tmul, map_mul, MvPolynomial.rename_X]
  | add F G hF hG => simp only [map_add, hF, hG]

/-! ### Strictly increasing embeddings -/

variable {e}

/-- **`e_B ↦ e_{e(B)}`** for a strictly increasing `e`: the ordered product of the generators is
carried to the ordered product. -/
theorem cliffordMap_coordExtend_monomial (he : StrictMono e) (B : Finset (Fin m)) :
    CliffordAlgebra.map (coordExtendIsometry e) (euclideanCliffordMonomial m B) =
      euclideanCliffordMonomial n (B.map e) := by
  rw [euclideanCliffordMonomial, euclideanCliffordMonomial, map_list_prod, List.map_map,
    ← (he.strictMonoOn (B : Set (Fin m))).map_finsetSort, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply]
  exact cliffordMap_coordExtend_generator e i

theorem cliffordMap_coordExtend_injective (he : StrictMono e) :
    Function.Injective (CliffordAlgebra.map (coordExtendIsometry e)) := by
  have hc : (CliffordAlgebra.map (coordExtendIsometry e)).toLinearMap =
      (euclideanCliffordBasis m).constr ℝ fun B => euclideanCliffordBasis n (B.map e) :=
    (euclideanCliffordBasis m).ext fun B => by
      rw [Module.Basis.constr_basis]
      simp [euclideanCliffordBasis_eq_monomial, cliffordMap_coordExtend_monomial he]
  have hli : LinearIndependent ℝ fun B : Finset (Fin m) => euclideanCliffordBasis n (B.map e) :=
    (euclideanCliffordBasis n).linearIndependent.comp _ (Finset.map_injective e)
  intro a b h
  exact (euclideanCliffordBasis m).injective_constr_of_linearIndependent (R₂ := ℝ) hli
    (by simpa [← hc] using h)

/-- The Clifford map keeps the grades. -/
theorem cliffordMap_coordExtend_mem_euclideanGrade (he : StrictMono e) {s : ℕ}
    {a : EuclideanCliffordAlgebra m} (ha : a ∈ euclideanGrade m s) :
    CliffordAlgebra.map (coordExtendIsometry e) a ∈ euclideanGrade n s := by
  rw [euclideanGrade] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      rw [euclideanCliffordBasis_eq_monomial, cliffordMap_coordExtend_monomial he]
      have := euclideanCliffordMonomial_mem_euclideanGrade (n := n) (B.map e)
      rwa [card_map, show B.card = s from hB] at this
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem polyEmbed_injective (he : StrictMono e) : Function.Injective (polyEmbed e) := by
  have h : (polyEmbed e : CliffordPolynomial m →ₐ[ℝ] CliffordPolynomial n).toLinearMap =
      TensorProduct.map (CliffordAlgebra.map (coordExtendIsometry e)).toLinearMap
        (MvPolynomial.rename e).toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  have hinj := TensorProduct.map_injective_of_flat_flat'
    (CliffordAlgebra.map (coordExtendIsometry e)).toLinearMap
    (MvPolynomial.rename (R := ℝ) e).toLinearMap (cliffordMap_coordExtend_injective he)
    (MvPolynomial.rename_injective _ e.injective)
  intro P Q hPQ
  exact hinj (by simpa [← h] using hPQ)

end CliffordAnalysis
