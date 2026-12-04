/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.MetricCliffordToolbox
public import CliffordAnalysis.Polynomial.ComplexCliffordInner

/-!
# The complex Clifford algebra `ℂ_m` of a metric tensor

[BDeSS06f, §§2.2–2.3]: `ℂ_m = ℂ ⊗ ℝ_{0,m}`, here `ℂ ⊗[ℝ] Cl_{0,m}` (the model of [DSS92] in
`Polynomial/ComplexCliffordInner.lean`) with the covariant basis `eⱼ = 1 ⊗ ι(L std_j)`:

* `metricComplexBasis`, `metricComplexDualBasis` — **the bases `e_A` and `e^A` of `ℂ_m`** over
  `ℂ`, so `λ = ∑_A λ_A e_A = ∑_A λ'_A e^A`, `λ_A ∈ ℂ`;
* `complexCliffordConj` — **the Hermitian conjugation** `λ† = ∑_A λ_Aᶜ e_A†`, with
  `complexCliffordConj_tmul_metricBasis` (`eⱼ† = −eⱼ`), `complexCliffordConj_metricVector`
  (`α† = −α`), `complexCliffordConj_mul` (an anti-involution), `complexCliffordConj_sum_smul`;
* `metricHermitianInner` — **the Hermitian inner product** `(λ, μ) = [λ†μ]₀`, with
  `metricHermitianInner_self` (`|λ|₀² = ∑_A |λ_A|²`, the orthonormal components),
  `metricHermitianInner_self_eq_zero_iff` (positive definite) and
  `metricHermitianInner_metricVector` — **`|x|₀² = ‖x‖²`**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct Matrix ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}

/-! ## The bases -/

/-- **The covariant basis `e_A` of `ℂ_m`** over `ℂ`. -/
def metricComplexBasis (hG : G.PosDef) :
    Module.Basis (Finset (Fin m)) ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  Algebra.TensorProduct.basis ℂ (metricCliffordBasis hG)

/-- **The contravariant basis `e^A` of `ℂ_m`** over `ℂ`. -/
def metricComplexDualBasis (hG : G.PosDef) :
    Module.Basis (Finset (Fin m)) ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :=
  Algebra.TensorProduct.basis ℂ (metricDualCliffordBasis hG)

theorem metricComplexBasis_apply (hG : G.PosDef) (s : Finset (Fin m)) :
    metricComplexBasis hG s = 1 ⊗ₜ metricMonomial G s := by
  rw [metricComplexBasis, Algebra.TensorProduct.basis_apply, metricCliffordBasis_apply]

theorem metricComplexDualBasis_apply (hG : G.PosDef) (s : Finset (Fin m)) :
    metricComplexDualBasis hG s = 1 ⊗ₜ metricDualMonomial G s := by
  rw [metricComplexDualBasis, Algebra.TensorProduct.basis_apply, metricDualCliffordBasis_apply]

/-- **`λ = ∑_A λ_A e_A`, `λ_A ∈ ℂ`**, and likewise `λ = ∑_A λ'_A e^A`. -/
theorem eq_sum_metricComplexBasis (hG : G.PosDef) (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    x = ∑ s, (metricComplexBasis hG).repr x s • (1 ⊗ₜ metricMonomial G s) ∧
      x = ∑ s, (metricComplexDualBasis hG).repr x s • (1 ⊗ₜ metricDualMonomial G s) := by
  constructor
  · conv_lhs => rw [← (metricComplexBasis hG).sum_repr x]
    simp only [metricComplexBasis_apply]
  · conv_lhs => rw [← (metricComplexDualBasis hG).sum_repr x]
    simp only [metricComplexDualBasis_apply]

/-! ## The Hermitian conjugation -/

theorem complexCliffordConj_complex_smul (c : ℂ) (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    complexCliffordConj m (c • x) = starRingEnd ℂ c • complexCliffordConj m x := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
  | tmul d a =>
    rw [TensorProduct.smul_tmul', complexCliffordConj_tmul, complexCliffordConj_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]

/-- **`(λμ)† = μ†λ†`**: the Hermitian conjugation is an anti-automorphism. -/
theorem complexCliffordConj_mul (x y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    complexCliffordConj m (x * y) = complexCliffordConj m y * complexCliffordConj m x := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [add_mul, map_add, hu, hv, map_add, mul_add]
  | tmul c a =>
    induction y using TensorProduct.inductionOn with
    | add u v hu hv => rw [mul_add, map_add, hu, hv, map_add, add_mul]
    | tmul d b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, complexCliffordConj_tmul, complexCliffordConj_tmul,
        complexCliffordConj_tmul, Algebra.TensorProduct.tmul_mul_tmul, cliffordConj_mul, map_mul,
        mul_comm (starRingEnd ℂ c)]

/-- **`(λ†)† = λ`**. -/
theorem complexCliffordConj_complexCliffordConj (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    complexCliffordConj m (complexCliffordConj m x) = x := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | tmul c a =>
    rw [complexCliffordConj_tmul, complexCliffordConj_tmul, cliffordConj_cliffordConj,
      Complex.conj_conj]

/-- **`eⱼ† = −eⱼ`**, and `(c eⱼ)† = c̄ (−eⱼ)`. -/
theorem complexCliffordConj_tmul_metricBasis (c : ℂ) (j : Fin m) :
    complexCliffordConj m (c ⊗ₜ metricBasis G j) = starRingEnd ℂ c ⊗ₜ (-metricBasis G j) := by
  rw [complexCliffordConj_tmul, metricBasis, metricVector, cliffordConj_ι]

/-- **`α† = −α`** for a real Clifford vector `α = αʲeⱼ`. -/
theorem complexCliffordConj_metricVector (α : Fin m → ℝ) :
    complexCliffordConj m (1 ⊗ₜ metricVector G α) = -(1 ⊗ₜ metricVector G α) := by
  rw [complexCliffordConj_tmul, metricVector, cliffordConj_ι, map_one, TensorProduct.tmul_neg]

/-- **`λ† = (∑_A λ_A e_A)† = ∑_A λ_Aᶜ e_A†`**. -/
theorem complexCliffordConj_sum_smul (c : Finset (Fin m) → ℂ) :
    complexCliffordConj m (∑ s, c s • (1 ⊗ₜ metricMonomial G s)) =
      ∑ s, starRingEnd ℂ (c s) • (1 ⊗ₜ cliffordConj (metricMonomial G s)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [complexCliffordConj_complex_smul, complexCliffordConj_tmul, map_one]

/-! ## The Hermitian inner product -/

/-- **The Hermitian inner product** `(λ, μ) = [λ†μ]₀ ∈ ℂ`, `[·]₀` the scalar part. -/
def metricHermitianInner (x y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) : ℂ :=
  complexCliffordCoord m ∅ (complexCliffordConj m x * y)

theorem complexCliffordCoord_eq_repr (S : Finset (Fin m)) (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    complexCliffordCoord m S x =
      (Algebra.TensorProduct.basis ℂ (euclideanCliffordBasis m)).repr x S := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, hu, hv, map_add, Finsupp.add_apply]
  | tmul c a =>
    rw [complexCliffordCoord_tmul, Algebra.TensorProduct.basis_repr_tmul]
    simp

/-- **`|λ|₀² = (λ, λ) = [λ†λ]₀ = ∑_A |λ_A|²`**, in the orthonormal components. -/
theorem metricHermitianInner_self (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    metricHermitianInner x x =
      ((Finset.univ.sum fun S => Complex.normSq (complexCliffordCoord m S x) : ℝ) : ℂ) :=
  complexCliffordCoord_empty_conj_mul_self m x

/-- **The Clifford norm is positive definite**: `|λ|₀² ≥ 0`, `= 0` only for `λ = 0`. -/
theorem metricHermitianInner_self_eq_zero_iff (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    0 ≤ (Finset.univ.sum fun S => Complex.normSq (complexCliffordCoord m S x)) ∧
      (metricHermitianInner x x = 0 ↔ x = 0) := by
  refine ⟨Finset.sum_nonneg fun S _ => Complex.normSq_nonneg _, ?_⟩
  rw [metricHermitianInner_self, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun S _ => Complex.normSq_nonneg _]
  constructor
  · intro h
    apply (Algebra.TensorProduct.basis ℂ (euclideanCliffordBasis m)).repr.injective
    ext S
    rw [← complexCliffordCoord_eq_repr, map_zero, Finsupp.zero_apply]
    exact Complex.normSq_eq_zero.1 (h S (Finset.mem_univ _))
  · rintro rfl S _
    simp

/-- **`|x|₀² = ‖x‖² = gⱼₖxʲxᵏ`** for a real Clifford vector `x`. -/
theorem metricHermitianInner_metricVector (hG : G.PosDef) (x : Fin m → ℝ) :
    metricHermitianInner (1 ⊗ₜ metricVector G x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)
      (1 ⊗ₜ metricVector G x) = metricSq G x := by
  rw [metricHermitianInner, complexCliffordConj_metricVector, ← TensorProduct.neg_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, metricVector_mul_self hG, complexCliffordCoord_tmul]
  have h : (euclideanCliffordBasis m).repr (algebraMap ℝ _ (metricSq G x)) ∅ = metricSq G x := by
    have := cliffordScalarCoord_one m
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [cliffordScalarCoord, Module.Basis.coord_apply] at this
    rw [this, mul_one]
  rw [map_neg, map_neg, Finsupp.neg_apply, h]
  simp
