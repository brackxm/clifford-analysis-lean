/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.Basis
public import ClassicalAnalysis.Algebra.MetricTensor

/-!
# The Clifford algebra of a metric tensor

[BDKD07b, §2]: for a symmetric positive definite `G̃ = (g_{kl})` on `ℝⁿ` the universal Clifford
algebra over `(ℝⁿ, G̃)` is `CliffordAlgebra (metricQuadraticForm G̃)`, `Q(x) = −xᵀG̃x`. A factor
`L` with `LᵀL = G̃` (`ClassicalAnalysis.metricFactor`) is an isometry onto `(ℝⁿ, −|·|²)`, so the
algebra is `Cl_{0,n}` (`metricCliffordEquiv`), and the library works there:

* `metricVector G̃ x = ι(Lx)` — **the vector `x = ∑ₖ eₖxᵏ`**, with the covariant basis
  `eₖ = metricBasis G̃ k` and the contravariant basis `eᵏ = ∑ₗ gᵏˡ eₗ = metricDualBasis G̃ k`;
* `metricVector_mul_add` — **`xy + yx = −2⟨x, y⟩_g`**, so `eⱼeₖ + eₖeⱼ = −2gⱼₖ`,
  `eʲeᵏ + eᵏeʲ = −2gʲᵏ`, `eⱼeᵏ + eᵏeⱼ = −2δⱼᵏ`; `metricVector_mul_eq_wedge` — `xy = −⟨x, y⟩_g +
  x ∧ y`; `mixedRow_eq_zero_iff_metricBasis`, `mixedRow_eq_zero_iff_metricDualBasis` — `e₀` is
  orthogonal to `e₁, …, eₘ` (and `e⁰` to `e¹, …, eᵐ`) exactly when `u = 0` (the conference
  version's Remark 2.2);
* `metricMonomial G̃ A = e_{i₁} ⋯ e_{i_h}` and `metricCliffordBasis` — **the monomials `e_A` are a
  basis**, by spanning (`span_metricMonomial`, the reordering `eⱼe_A ∈ span{e_B : B ⊆ A ∪ {j}}`)
  and the dimension `2ⁿ`; this holds for any family of vectors whose anticommutators are scalars
  and which span the vectors (`top_le_span_orderedMonomial`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The quadratic form and the isometry -/

/-- **The metric quadratic form** `Q(x) = −xᵀG̃x` on `ℝⁿ`, whose Clifford algebra is the universal
Clifford algebra over `(ℝⁿ, G̃)`. -/
def metricQuadraticForm (Gt : Matrix (Fin n) (Fin n) ℝ) : QuadraticForm ℝ (Fin n → ℝ) :=
  -Matrix.toQuadraticForm' Gt

theorem metricQuadraticForm_apply (Gt : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    metricQuadraticForm Gt x = -metricSq Gt x := by
  simp [metricQuadraticForm, Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply', metricSq]

/-- **For `G̃ = 1` the metric form is the Euclidean one**: the traditional `Cl_{0,n}`. -/
theorem metricQuadraticForm_one : metricQuadraticForm (1 : Matrix (Fin n) (Fin n) ℝ) =
    euclideanQuadraticForm n := by
  ext x
  rw [metricQuadraticForm_apply, euclideanQuadraticForm_eq_neg_sum_mul]
  simp [metricSq, dotProduct]

/-- The factor as a linear equivalence, for `G̃` positive definite. -/
def metricFactorEquiv {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.equivOfDetNeZero (Matrix.toLin' (metricFactor Gt))
    (by rw [LinearMap.det_toLin']; exact det_metricFactor_ne_zero hG)

theorem metricFactorEquiv_apply {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (x : Fin n → ℝ) : metricFactorEquiv hG x = metricFactor Gt *ᵥ x := rfl

theorem euclideanQuadraticForm_metricFactor {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (x : Fin n → ℝ) :
    euclideanQuadraticForm n (metricFactor Gt *ᵥ x) = metricQuadraticForm Gt x := by
  rw [metricQuadraticForm_apply, euclideanQuadraticForm_eq_neg_sum_mul, metricSq_eq_dotProduct hG]
  rfl

/-- **The factor is an isometry** `(ℝⁿ, −xᵀG̃x) → (ℝⁿ, −|·|²)`. -/
def metricIsometry {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) :
    (metricQuadraticForm Gt).IsometryEquiv (euclideanQuadraticForm n) :=
  ⟨metricFactorEquiv hG, euclideanQuadraticForm_metricFactor hG⟩

/-- **The metric Clifford algebra is `Cl_{0,n}`**: `ι_g(x) ↦ ι(Lx)`. -/
def metricCliffordEquiv {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) :
    CliffordAlgebra (metricQuadraticForm Gt) ≃ₐ[ℝ] EuclideanCliffordAlgebra n :=
  CliffordAlgebra.equivOfIsometry (metricIsometry hG)

/-! ## Vectors and the two bases -/

/-- **The vector `x = ∑ₖ eₖ xᵏ`** of the metric setting, in `Cl_{0,n}`: `ι(Lx)`. -/
def metricVector (Gt : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : EuclideanCliffordAlgebra n :=
  CliffordAlgebra.ι (euclideanQuadraticForm n) (metricFactor Gt *ᵥ x)

theorem metricCliffordEquiv_ι {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (x : Fin n → ℝ) :
    metricCliffordEquiv hG (CliffordAlgebra.ι (metricQuadraticForm Gt) x) = metricVector Gt x := by
  rw [metricCliffordEquiv, CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι]
  rfl

/-- **The covariant basis** `eₖ`. -/
def metricBasis (Gt : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : EuclideanCliffordAlgebra n :=
  metricVector Gt (Pi.single k 1)

/-- **The contravariant basis** `eᵏ = ∑ₗ gᵏˡ eₗ`. -/
def metricDualBasis (Gt : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : EuclideanCliffordAlgebra n :=
  metricVector Gt (Gt⁻¹ *ᵥ Pi.single k 1)

theorem metricVector_add (Gt : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    metricVector Gt (x + y) = metricVector Gt x + metricVector Gt y := by
  simp [metricVector, mulVec_add]

theorem metricVector_smul (Gt : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (x : Fin n → ℝ) :
    metricVector Gt (a • x) = a • metricVector Gt x := by
  simp [metricVector, mulVec_smul]

theorem metricVector_neg (Gt : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    metricVector Gt (-x) = -metricVector Gt x := by
  simp [metricVector, mulVec_neg]

theorem metricVector_zero (Gt : Matrix (Fin n) (Fin n) ℝ) :
    metricVector Gt 0 = 0 := by
  simp [metricVector]

theorem metricVector_sum {ι : Type*} (Gt : Matrix (Fin n) (Fin n) ℝ) (s : Finset ι)
    (x : ι → Fin n → ℝ) : metricVector Gt (∑ i ∈ s, x i) = ∑ i ∈ s, metricVector Gt (x i) := by
  simp [metricVector, mulVec_sum]

/-- `x = ∑ₖ eₖ xᵏ`. -/
theorem metricVector_eq_sum (Gt : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    metricVector Gt x = ∑ k, x k • metricBasis Gt k := by
  conv_lhs => rw [show x = ∑ k, x k • (Pi.single k 1 : Fin n → ℝ) by
    ext i; simp [Pi.single_apply]]
  rw [metricVector_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [metricVector_smul, metricBasis]

/-- `eᵏ = ∑ₗ gᵏˡ eₗ`. -/
theorem metricDualBasis_eq_sum {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (k : Fin n) :
    metricDualBasis Gt k = ∑ l, Gt⁻¹ k l • metricBasis Gt l := by
  rw [metricDualBasis, metricVector_eq_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact hG.inv.isHermitian.isSymm.apply k l

/-- `eₗ = ∑ₖ gₗₖ eᵏ`. -/
theorem metricBasis_eq_sum {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (l : Fin n) :
    metricBasis Gt l = ∑ k, Gt l k • metricDualBasis Gt k := by
  simp only [metricDualBasis, ← metricVector_smul, ← metricVector_sum, metricBasis]
  congr 1
  have hU : IsUnit Gt.det := hG.isUnit.map Matrix.detMonoidHom
  have h1 : ∑ k, Gt l k • (Gt⁻¹ *ᵥ Pi.single k 1) = Gt⁻¹ *ᵥ (∑ k, Gt l k • Pi.single k 1) := by
    simp [mulVec_sum, mulVec_smul]
  have h2 : (∑ k, Gt l k • (Pi.single k 1 : Fin n → ℝ)) = Gt *ᵥ Pi.single l 1 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mulVec, dotProduct,
      Finset.sum_ite_eq']
    exact (hG.isHermitian.isSymm.apply l i).symm
  rw [h1, h2, mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]

/-- **The bilinear form** `⟨x, y⟩_g = ∑ₖₗ gₖₗ xᵏ yˡ`. -/
def metricInner (Gt : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) : ℝ := x ⬝ᵥ (Gt *ᵥ y)

/-- For `G̃ = 1`, `⟨x, y⟩_g` is the classical scalar product. -/
theorem metricInner_one (x y : Fin n → ℝ) :
    metricInner (1 : Matrix (Fin n) (Fin n) ℝ) x y = x ⬝ᵥ y := by
  rw [metricInner, one_mulVec]

/-- **`xy + yx = −2⟨x, y⟩_g`**. -/
theorem metricVector_mul_add {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (x y : Fin n → ℝ) :
    metricVector Gt x * metricVector Gt y + metricVector Gt y * metricVector Gt x =
      algebraMap ℝ _ (-2 * metricInner Gt x y) := by
  rw [metricVector, metricVector, ι_mul_ι_add_ι_mul_ι, dotProduct_mulVec_mulVec,
    metricFactor_transpose_mul_self hG]
  rfl

/-- `x² = −|x|²_g`. -/
theorem metricVector_mul_self {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (x : Fin n → ℝ) :
    metricVector Gt x * metricVector Gt x = algebraMap ℝ _ (-metricSq Gt x) := by
  rw [metricVector, CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_metricFactor hG,
    metricQuadraticForm_apply]

theorem metricInner_single_single (Gt : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) :
    metricInner Gt (Pi.single j 1) (Pi.single k 1) = Gt j k := by
  simp [metricInner, mulVec, dotProduct, Pi.single_apply]

theorem metricInner_dual_dual {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (j k : Fin n) :
    metricInner Gt (Gt⁻¹ *ᵥ Pi.single j 1) (Gt⁻¹ *ᵥ Pi.single k 1) = Gt⁻¹ j k := by
  have hU : IsUnit Gt.det := hG.isUnit.map Matrix.detMonoidHom
  rw [metricInner, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec, dotProduct_comm]
  simpa [mulVec, dotProduct, Pi.single_apply] using
    hG.inv.isHermitian.isSymm.apply j k

theorem metricInner_single_dual {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (j k : Fin n) :
    metricInner Gt (Pi.single j 1) (Gt⁻¹ *ᵥ Pi.single k 1) = if j = k then 1 else 0 := by
  have hU : IsUnit Gt.det := hG.isUnit.map Matrix.detMonoidHom
  rw [metricInner, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
  simp [dotProduct, Pi.single_apply, eq_comm]

/-- **`eⱼeₖ + eₖeⱼ = −2gⱼₖ`**. -/
theorem metricBasis_mul_add {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (j k : Fin n) :
    metricBasis Gt j * metricBasis Gt k + metricBasis Gt k * metricBasis Gt j =
      algebraMap ℝ _ (-2 * Gt j k) := by
  rw [metricBasis, metricBasis, metricVector_mul_add hG, metricInner_single_single]

/-- **`eʲeᵏ + eᵏeʲ = −2gʲᵏ`**. -/
theorem metricDualBasis_mul_add {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (j k : Fin n) :
    metricDualBasis Gt j * metricDualBasis Gt k + metricDualBasis Gt k * metricDualBasis Gt j =
      algebraMap ℝ _ (-2 * Gt⁻¹ j k) := by
  rw [metricDualBasis, metricDualBasis, metricVector_mul_add hG, metricInner_dual_dual hG]

/-- **`eⱼeᵏ + eᵏeⱼ = −2δⱼᵏ`**. -/
theorem metricBasis_mul_dualBasis_add {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (j k : Fin n) :
    metricBasis Gt j * metricDualBasis Gt k + metricDualBasis Gt k * metricBasis Gt j =
      algebraMap ℝ _ (-2 * if j = k then 1 else 0) := by
  rw [metricBasis, metricDualBasis, metricVector_mul_add hG, metricInner_single_dual hG]

/-- **`xy = −⟨x, y⟩_g + x ∧ y`** with `x ∧ y = ½ ∑ₖₗ xᵏyˡ(eₖeₗ − eₗeₖ)` [BDKD07b, conference
version, §2]. -/
theorem metricVector_mul_eq_wedge {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (x y : Fin n → ℝ) :
    metricVector Gt x * metricVector Gt y = algebraMap ℝ _ (-metricInner Gt x y) +
      (1 / 2 : ℝ) • ∑ k, ∑ l, (x k * y l) • (metricBasis Gt k * metricBasis Gt l -
        metricBasis Gt l * metricBasis Gt k) := by
  have h := metricVector_mul_add hG x y
  have hw : ∑ k, ∑ l, (x k * y l) • (metricBasis Gt k * metricBasis Gt l -
      metricBasis Gt l * metricBasis Gt k) =
        metricVector Gt x * metricVector Gt y - metricVector Gt y * metricVector Gt x := by
    rw [metricVector_eq_sum Gt x, metricVector_eq_sum Gt y, Finset.sum_mul_sum,
      Finset.sum_mul_sum, Finset.sum_comm (f := fun i j => y i • metricBasis Gt i *
        (x j • metricBasis Gt j)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [smul_mul_smul, smul_sub]
    rw [mul_comm (y l) (x k)]
  rw [hw, Algebra.algebraMap_eq_smul_one] at *
  rw [show -metricInner Gt x y = (1 / 2 : ℝ) * (-2 * metricInner Gt x y) by ring, mul_smul, ← h]
  module

/-- **`e₀` is orthogonal to `e₁, …, eₘ` exactly when `g₀₁ = ⋯ = g₀ₘ = 0`** [BDKD07b, conference
version, Remark 2.2]: `e₀eₖ + eₖe₀ = 0` for `k ≥ 1`. -/
theorem mixedRow_eq_zero_iff_metricBasis {m : ℕ} {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) :
    mixedRow Gt = 0 ↔ ∀ k : Fin m,
      metricBasis Gt 0 * metricBasis Gt k.succ + metricBasis Gt k.succ * metricBasis Gt 0 = 0 := by
  simp only [metricBasis_mul_add hG, Algebra.algebraMap_eq_smul_one, smul_eq_zero,
    euclideanClifford_one_ne_zero, or_false, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
    funext_iff, Pi.zero_apply, mixedRow, neg_eq_zero]

/-- **`e⁰` is orthogonal to `e¹, …, eᵐ` exactly when `g₀₁ = ⋯ = g₀ₘ = 0`** [BDKD07b, conference
version, Remark 2.2]: `e⁰eᵏ + eᵏe⁰ = 0` for `k ≥ 1`. -/
theorem mixedRow_eq_zero_iff_metricDualBasis {m : ℕ} {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) :
    mixedRow Gt = 0 ↔ ∀ k : Fin m, metricDualBasis Gt 0 * metricDualBasis Gt k.succ +
      metricDualBasis Gt k.succ * metricDualBasis Gt 0 = 0 := by
  have hGs := posDef_spatialBlock hG
  have hUs : IsUnit (spatialBlock Gt).det := hGs.isUnit.map Matrix.detMonoidHom
  have h00 : 0 < Gt⁻¹ 0 0 := hG.inv.diag_pos
  simp only [metricDualBasis_mul_add hG, Algebra.algebraMap_eq_smul_one, smul_eq_zero,
    euclideanClifford_one_ne_zero, or_false, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
    neg_eq_zero, inv_zero_succ hG, h00.ne']
  constructor
  · intro hu k
    simp [metricShift, hu]
  · intro hw
    have hw' : metricShift Gt = 0 := funext hw
    rw [← spatialBlock_mulVec_metricShift hGs, hw', mulVec_zero]

/-! ## The monomial basis `e_A` -/

/-- The ordered monomial `e_{i₁} ⋯ e_{i_h}` of a family `e`, over `A = {i₁ < ⋯ < i_h}`. -/
def orderedMonomial {A : Type*} [Monoid A] (e : Fin n → A) (s : Finset (Fin n)) : A :=
  ((s.sort (· ≤ ·)).map e).prod

theorem orderedMonomial_empty {A : Type*} [Monoid A] (e : Fin n → A) :
    orderedMonomial e ∅ = 1 := by
  simp [orderedMonomial]

theorem orderedMonomial_insert {A : Type*} [Monoid A] (e : Fin n → A) {a : Fin n}
    {s : Finset (Fin n)} (h : ∀ x ∈ s, a < x) :
    orderedMonomial e (insert a s) = e a * orderedMonomial e s := by
  have ha : a ∉ s := fun h' => lt_irrefl a (h a h')
  rw [orderedMonomial, Finset.sort_insert _ (fun b hb => (h b hb).le) ha]
  rfl

/-- **The reordering step**: `eⱼ e_A ∈ span{e_B : B ⊆ A ∪ {j}}`, when the anticommutators
`eⱼeₖ + eₖeⱼ` are scalars. -/
theorem mul_orderedMonomial_mem_span {A : Type*} [Ring A] [Algebra ℝ A] {e : Fin n → A}
    (he : ∀ j k, ∃ c : ℝ, e j * e k + e k * e j = algebraMap ℝ A c) (j : Fin n)
    (s : Finset (Fin n)) :
    e j * orderedMonomial e s ∈
      Submodule.span ℝ (orderedMonomial e '' {B | B ⊆ insert j s}) := by
  classical
  induction s using Finset.induction_on_min generalizing j with
  | empty =>
    refine Submodule.subset_span ⟨{j}, by simp, ?_⟩
    simp [orderedMonomial]
  | insert a s has ih =>
    rw [orderedMonomial_insert e has]
    rcases lt_trichotomy j a with hja | rfl | haj
    · refine Submodule.subset_span ⟨insert j (insert a s), Finset.Subset.refl _, ?_⟩
      rw [orderedMonomial_insert e, orderedMonomial_insert e has]
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hja
      · exact hja.trans (has x hx)
    · obtain ⟨c, hc⟩ := he j j
      have hsq : e j * e j = algebraMap ℝ A (c / 2) := by
        have h2 : (2 : ℝ) • (e j * e j) = algebraMap ℝ A c := by rw [two_smul]; exact hc
        rw [Algebra.algebraMap_eq_smul_one] at h2 ⊢
        rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      rw [← mul_assoc, hsq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, fun x hx => by simp [hx], rfl⟩)
    · obtain ⟨c, hc⟩ := he j a
      have hswap : e j * e a = algebraMap ℝ A c - e a * e j := by rw [← hc]; abel
      rw [← mul_assoc, hswap, sub_mul, mul_assoc]
      refine Submodule.sub_mem _ ?_ ?_
      · rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, fun x hx => by simp [hx], rfl⟩)
      · have h1 := ih j
        have hmap : e a * (e j * orderedMonomial e s) ∈
            (Submodule.span ℝ (orderedMonomial e '' {B | B ⊆ insert j s})).map
              (LinearMap.mulLeft ℝ (e a)) := Submodule.mem_map_of_mem h1
        rw [Submodule.map_span] at hmap
        refine Submodule.span_mono ?_ hmap
        rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
        refine ⟨insert a B, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · simp
          · have := hB hx
            rcases Finset.mem_insert.1 this with rfl | hx'
            · simp
            · simp [hx']
        · simp only [LinearMap.mulLeft_apply]
          rw [orderedMonomial_insert e]
          intro x hx
          rcases Finset.mem_insert.1 (hB hx) with rfl | hx'
          · exact haj
          · exact has x hx'

/-- **The ordered monomials span** an algebra generated by vectors that are combinations of the
`eₖ`, when the anticommutators `eⱼeₖ + eₖeⱼ` are scalars. -/
theorem top_le_span_orderedMonomial {M : Type*} [AddCommGroup M] [Module ℝ M]
    {Q : QuadraticForm ℝ M} {e : Fin n → CliffordAlgebra Q}
    (he : ∀ j k, ∃ c : ℝ, e j * e k + e k * e j = algebraMap ℝ _ c)
    (hι : ∀ v, CliffordAlgebra.ι Q v ∈ Submodule.span ℝ (Set.range e)) :
    ⊤ ≤ Submodule.span ℝ (Set.range (orderedMonomial e)) := by
  set S := Submodule.span ℝ (Set.range (orderedMonomial e))
  have hgen : ∀ j, ∀ y ∈ S, e j * y ∈ S := by
    intro j y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, rfl⟩ := hy
      exact Submodule.span_mono (Set.image_subset_range _ _) (mul_orderedMonomial_mem_span he j s)
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact S.add_mem hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact S.smul_mem r hy
  have hleft : ∀ x : CliffordAlgebra Q, ∀ y ∈ S, x * y ∈ S := by
    intro x
    induction x using CliffordAlgebra.induction with
    | algebraMap r =>
      intro y hy
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact S.smul_mem r hy
    | ι v =>
      intro y hy
      refine Submodule.span_induction (p := fun z _ => z * y ∈ S) ?_ ?_ ?_ ?_ (hι v)
      · rintro _ ⟨j, rfl⟩
        exact hgen j y hy
      · simp
      · intro a b _ _ ha hb
        rw [add_mul]
        exact S.add_mem ha hb
      · intro r a _ ha
        rw [smul_mul_assoc]
        exact S.smul_mem r ha
    | mul a b ha hb => intro y hy; rw [mul_assoc]; exact ha _ (hb y hy)
    | add a b ha hb => intro y hy; rw [add_mul]; exact S.add_mem (ha y hy) (hb y hy)
  intro x _
  have h1 : (1 : CliffordAlgebra Q) ∈ S :=
    Submodule.subset_span ⟨∅, orderedMonomial_empty e⟩
  simpa using hleft x 1 h1

/-- **The monomials** `e_A = e_{i₁} ⋯ e_{i_h}` of the covariant basis, `e_∅ = 1`. -/
def metricMonomial (Gt : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) :
    EuclideanCliffordAlgebra n :=
  orderedMonomial (metricBasis Gt) s

theorem top_le_span_metricMonomial {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) :
    ⊤ ≤ Submodule.span ℝ (Set.range (metricMonomial Gt)) := by
  refine top_le_span_orderedMonomial (fun j k => ⟨_, metricBasis_mul_add hG j k⟩) fun v => ?_
  have hv : CliffordAlgebra.ι (euclideanQuadraticForm n) v =
      metricVector Gt ((metricFactor Gt)⁻¹ *ᵥ v) := by
    have hU : IsUnit (metricFactor Gt).det := isUnit_iff_ne_zero.2 (det_metricFactor_ne_zero hG)
    rw [metricVector, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
  rw [hv, metricVector_eq_sum]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem linearIndependent_metricMonomial {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) :
    LinearIndependent ℝ (metricMonomial Gt) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank (top_le_span_metricMonomial hG)
    (by rw [finrank_euclideanCliffordAlgebra, Fintype.card_finset, Fintype.card_fin])

/-- **The basis `e_A`** of the metric Clifford algebra. -/
def metricCliffordBasis {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) :
    Module.Basis (Finset (Fin n)) ℝ (EuclideanCliffordAlgebra n) :=
  Module.Basis.mk (linearIndependent_metricMonomial hG) (top_le_span_metricMonomial hG)

theorem metricCliffordBasis_apply {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (s : Finset (Fin n)) : metricCliffordBasis hG s = metricMonomial Gt s :=
  Module.Basis.mk_apply _ _ _

/-- **The `k`-vector part** `[a]_k = ∑_{|A|=k} a_A e_A` in the basis `e_A`. -/
def metricGradePart {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef) (k : ℕ)
    (a : EuclideanCliffordAlgebra n) : EuclideanCliffordAlgebra n :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => s.card = k),
    (metricCliffordBasis hG).repr a s • metricMonomial Gt s

/-- **`a = ∑_A a_A e_A = ∑_{k=0}^{n} [a]_k`**. -/
theorem sum_metricGradePart {Gt : Matrix (Fin n) (Fin n) ℝ} (hG : Gt.PosDef)
    (a : EuclideanCliffordAlgebra n) :
    ∑ s, (metricCliffordBasis hG).repr a s • metricMonomial Gt s = a ∧
      ∑ k ∈ Finset.range (n + 1), metricGradePart hG k a = a := by
  have h1 : ∑ s, (metricCliffordBasis hG).repr a s • metricMonomial Gt s = a := by
    conv_rhs => rw [← (metricCliffordBasis hG).sum_repr a]
    simp only [metricCliffordBasis_apply]
  refine ⟨h1, ?_⟩
  simp only [metricGradePart]
  rw [Finset.sum_fiberwise_of_maps_to (g := fun s : Finset (Fin n) => s.card)
    (t := Finset.range (n + 1)) (fun s _ => by
      simpa [Nat.lt_succ_iff] using (Finset.card_le_univ s).trans_eq (Fintype.card_fin n))]
  exact h1

end CliffordAnalysis
