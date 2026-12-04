/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Ball.CliffordHermiteUncertainty


/-!
# The Gaussian Poincaré inequality on `ℝⁿ` for Clifford polynomials

On `L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n})`:

* `integral_gaussianTerm_partial_const` — Gaussian integration by parts in the `i`-th coordinate
  with any constant `c` between the factors, `∫ γ (∂ᵢP)‾ c Q = −∫ γ P̄ c (∂ᵢQ − xᵢ Q)`; the case
  `c = eᵢ` is `integral_gaussianTerm_partial` of `Smooth/HermiteOrthogonality.lean`;
* `hermiteInner_partial` — `⟨∂ᵢP, Q⟩ = ⟨P, xᵢ Q − ∂ᵢQ⟩` for the Clifford-valued Gaussian inner
  product;
* `sum_hermiteInner_partial_self` — `∑ᵢ ⟨∂ᵢP, ∂ᵢP⟩ = ⟨P, (E − Δ) P⟩`;
* `norm_sub_sq_le_sum_norm_partial_sq` — **the Gaussian Poincaré inequality**
  `‖P − P₀ P‖² ≤ ∑ᵢ ‖∂ᵢP‖²` for every Clifford polynomial, `n ≥ 1`, `P₀` the projection onto the
  constants: by `∂D₊ + D₊∂ = −2Δ + 2E + n` (`Ball/CliffordHermiteOscillator.lean`),
  `⟪N P, P⟫ = 2 ∑ᵢ ‖∂ᵢP‖² + n ‖P‖²`, and `⟪N f, f⟫ ≥ n ‖f‖² + 2 ‖f − P₀ f‖²`
  (`Ball/CliffordHermiteUncertainty.lean`).

Classical for scalar functions; here for Clifford-valued polynomials through the Clifford–Hermite
decomposition. The one-variable inequality for differentiable functions is
`ClassicalAnalysis/Gaussian/GaussianPoincare.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The bilinear form `(a, b) ↦ ā c b`, on coordinates. -/
def conjMulForm (c : EuclideanCliffordAlgebra n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n →L[ℝ]
      EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((cliffordCoordinateMul (n := n)).comp
    (cliffordCoordinateMap ((LinearMap.mulRight ℝ c).comp cliffordConj)).toLinearMap)

theorem conjMulForm_apply (c a b : EuclideanCliffordAlgebra n) :
    conjMulForm c (euclideanCliffordCoordinateEquiv n a) (euclideanCliffordCoordinateEquiv n b) =
      euclideanCliffordCoordinateEquiv n (cliffordConj a * c * b) := by
  simp [conjMulForm, cliffordCoordinateMap_apply]

/-- **Integration by parts against the Gaussian** with any constant `c` between the factors:
`∫ γ (∂ᵢP)‾ c Q = −∫ γ P̄ c (∂ᵢQ − xᵢ Q)`. -/
theorem integral_gaussianTerm_partial_const (i : Fin n) (c : EuclideanCliffordAlgebra n)
    (P Q : CliffordPolynomial n) :
    ∫ x, gaussianTerm 1 (polynomialPartialDerivative i P) c Q x =
      -((∫ x, gaussianTerm 1 P c (polynomialPartialDerivative i Q) x) -
        ∫ x, gaussianTerm (MvPolynomial.X i) P c Q x) := by
  set RP := cliffordPolynomialRealize n P
  set RQ := cliffordPolynomialRealize n Q
  set f : EuclideanPoint n → EuclideanCliffordCoordinates n := cliffordCoordinates RP
  set g : EuclideanPoint n → EuclideanCliffordCoordinates n :=
    cliffordCoordinates fun x => gaussian x • RQ x
  have hP := cliffordPolynomialRealize_smooth P
  have hQ := cliffordPolynomialRealize_smooth Q
  have hfd : Differentiable ℝ f := hP.differentiable_cliffordCoordinates
  have hgeq : g = fun x => gaussian x • cliffordCoordinates RQ x := by
    funext x
    simp [g, map_smul]
  have hgd : Differentiable ℝ g := by
    rw [hgeq]
    exact (contDiff_gaussian.differentiable (by simp)).smul hQ.differentiable_cliffordCoordinates
  have hf' : ∀ x, fderiv ℝ f x (standardBasisVector i) =
      euclideanCliffordCoordinateEquiv n
        (cliffordPolynomialRealize n (polynomialPartialDerivative i P) x) := by
    intro x
    rw [← cliffordCoordinates_smoothPartial_apply i RP x (hfd x),
      smoothPartial_cliffordPolynomialRealize]
    rfl
  have hg' : ∀ x, fderiv ℝ g x (standardBasisVector i) =
      euclideanCliffordCoordinateEquiv n ((-(x i) * gaussian x) • RQ x +
        gaussian x • cliffordPolynomialRealize n (polynomialPartialDerivative i Q) x) := by
    intro x
    rw [← cliffordCoordinates_smoothPartial_apply i _ x (hgd x),
      cliffordCoordinates_apply, smoothPartial_gaussian_smul i
        (hQ.differentiable_cliffordCoordinates x), smoothPartial_cliffordPolynomialRealize]
  have hBfg' : (fun x => conjMulForm c (f x) (fderiv ℝ g x (standardBasisVector i))) =
      fun x => gaussianTerm 1 P c (polynomialPartialDerivative i Q) x -
        gaussianTerm (MvPolynomial.X i) P c Q x := by
    funext x
    rw [hg']
    simp only [f, cliffordCoordinates_apply, conjMulForm_apply, gaussianTerm, RP, RQ,
      ← map_sub, map_one, MvPolynomial.eval_X, one_smul]
    congr 1
    rw [mul_add, mul_smul_comm, mul_smul_comm, smul_smul]
    rw [neg_mul, neg_smul, ← sub_eq_neg_add, mul_comm (x i)]
  have hBf'g : (fun x => conjMulForm c (fderiv ℝ f x (standardBasisVector i)) (g x)) =
      gaussianTerm 1 (polynomialPartialDerivative i P) c Q := by
    funext x
    rw [hf']
    simp only [g, cliffordCoordinates_apply, conjMulForm_apply, gaussianTerm, RQ, map_one,
      one_smul, mul_smul_comm]
  have hBfg : (fun x => conjMulForm c (f x) (g x)) = gaussianTerm 1 P c Q := by
    funext x
    simp only [f, g, cliffordCoordinates_apply, conjMulForm_apply, gaussianTerm, RP, RQ,
      map_one, one_smul, mul_smul_comm]
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
    (f := f) (g := g) (v := standardBasisVector i) (B := conjMulForm c)
    (by rw [hBf'g]; exact integrable_gaussianTerm _ _ _ _)
    (by rw [hBfg']; exact (integrable_gaussianTerm _ _ _ _).sub (integrable_gaussianTerm _ _ _ _))
    (by rw [hBfg]; exact integrable_gaussianTerm _ _ _ _)
    (fun x _ => hfd x) (fun x _ => hgd x)
  calc ∫ x, gaussianTerm 1 (polynomialPartialDerivative i P) c Q x
      = ∫ x, conjMulForm c (fderiv ℝ f x (standardBasisVector i)) (g x) := by
        simp only [hBf'g]
    _ = -∫ x, conjMulForm c (f x) (fderiv ℝ g x (standardBasisVector i)) := by
        rw [h, neg_neg]
    _ = _ := by
        simp only [hBfg']
        rw [integral_sub (integrable_gaussianTerm _ _ _ _) (integrable_gaussianTerm _ _ _ _)]

theorem gaussianTerm_X (i : Fin n) (P Q : CliffordPolynomial n) :
    gaussianTerm (MvPolynomial.X i) P 1 Q = gaussianTerm 1 P 1 (polynomialCoordinateMultiplication i Q) := by
  funext x
  simp only [gaussianTerm, MvPolynomial.eval_X, map_one, one_smul,
    cliffordPolynomialRealize_polynomialCoordinateMultiplication, mul_smul_comm]

/-- **Gaussian integration by parts for `∂ᵢ`**:
`⟨∂ᵢP, Q⟩ = ⟨P, xᵢ Q − ∂ᵢQ⟩` for the Gaussian inner product. -/
theorem hermiteInner_partial (i : Fin n) (P Q : CliffordPolynomial n) :
    hermiteInner (polynomialPartialDerivative i P) Q =
      hermiteInner P (polynomialCoordinateMultiplication i Q - polynomialPartialDerivative i Q) := by
  rw [hermiteInner_eq, integral_gaussianTerm_partial_const, gaussianTerm_X, hermiteInner_sub_right,
    hermiteInner_eq, hermiteInner_eq, neg_sub, map_sub]

theorem hermiteInner_sum_right {ι : Type*} (s : Finset ι) (P : CliffordPolynomial n)
    (Q : ι → CliffordPolynomial n) :
    hermiteInner P (∑ i ∈ s, Q i) = ∑ i ∈ s, hermiteInner P (Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermiteInner_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hermiteInner_add_right, ih]

/-- **`∑ᵢ ⟨∂ᵢP, ∂ᵢP⟩ = ⟨P, (E − Δ) P⟩`** for the Gaussian inner product. -/
theorem sum_hermiteInner_partial_self (P : CliffordPolynomial n) :
    ∑ i, hermiteInner (polynomialPartialDerivative i P) (polynomialPartialDerivative i P) =
      hermiteInner P (polynomialEuler P - polynomialLaplacian P) := by
  simp_rw [hermiteInner_partial, polynomialEuler_eq_sum, polynomialLaplacian_eq_sum,
    ← Finset.sum_sub_distrib, hermiteInner_sum_right]

/-- **The Gaussian Poincaré inequality on `ℝⁿ`** for Clifford polynomials, `n ≥ 1`:
`‖P − P₀ P‖² ≤ ∑ᵢ ‖∂ᵢP‖²` in `L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n})`, `P₀` the projection onto the
constants `H₀(M₀)`; from `∂D₊ + D₊∂ = −2Δ + 2E + n` and its ground-state gap. -/
theorem norm_sub_sq_le_sum_norm_partial_sq (hn : 0 < n) (P : CliffordPolynomial n) :
    ‖cliffordGaussianL2Realize n P -
        (cliffordHermiteL2 n (0, 0)).starProjection (cliffordGaussianL2Realize n P)‖ ^ 2 ≤
      ∑ i, ‖cliffordGaussianL2Realize n (polynomialPartialDerivative i P)‖ ^ 2 := by
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1
    (cliffordGaussianL2Realize_mem_graph_hermiteOscillatorL2 hn P)
  simp only at hy1 hy2
  have h := norm_sq_add_two_mul_norm_sub_sq_le_inner_hermiteOscillatorL2 hn y
  rw [hy1, hy2, hermiteOscillatorPolynomialOperator_apply, map_add, map_add, map_smul, map_smul,
    map_smul, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have hE : inner ℝ (cliffordGaussianL2Realize n (polynomialEuler P))
        (cliffordGaussianL2Realize n P) -
      inner ℝ (cliffordGaussianL2Realize n (polynomialLaplacian P)) (cliffordGaussianL2Realize n P) =
      ∑ i, ‖cliffordGaussianL2Realize n (polynomialPartialDerivative i P)‖ ^ 2 := by
    rw [real_inner_comm (cliffordGaussianL2Realize n P) (cliffordGaussianL2Realize n (polynomialEuler P)),
      real_inner_comm (cliffordGaussianL2Realize n P)
        (cliffordGaussianL2Realize n (polynomialLaplacian P))]
    simp_rw [← real_inner_self_eq_norm_sq, inner_cliffordGaussianL2Realize]
    rw [← map_sum, sum_hermiteInner_partial_self, hermiteInner_sub_right, map_sub]
  nlinarith [hE]

end CliffordAnalysis
