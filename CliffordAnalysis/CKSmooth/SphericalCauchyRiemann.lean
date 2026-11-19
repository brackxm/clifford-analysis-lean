/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.Identification
public import CliffordAnalysis.Spherical.Casimir

/-!
# The spherical Cauchy–Riemann operator

[DSS92, II.0.1.4, pp. 140–141] splits the Cauchy–Riemann operator `Dₓ = ∂_{x₀} + ∑ᵢ eᵢ ∂_{xᵢ}`
of `ℝ^{m+1}` in polar coordinates as `Dₓ = ω(∂_r + Γ*_ω / r)`, defines the *spherical
Cauchy–Riemann operator* `Γ*_ω` through `x̄ Dₓ = r∂_r + Γ*_ω`, its companion `Γ̃*_ω f = ∂̄_ω(ω f)`,
and derives `Γ*_ω + Γ̃*_ω = m`, the factorization (0.18) of the Laplace–Beltrami operator and the
coordinate form (0.19).

Here the source's `m` is the library's `n`: the CK model `CKPolynomial n` has the variables
`x₀, x₁, …, xₙ` and values in `Cl_{0,n}`, `e₀ = 1` as in [DSS92, II.0.1.2, (0.10), p. 135].
On polynomials `r∂_r` is the Euler operator `E = ∑_v x_v ∂_v`, so the definitions are

* `ckSphericalCauchyRiemann`: `Γ* F = x̄ (∂₀ + D) F − E F`, `x̄ = x₀ − ∑ᵢ xᵢ eᵢ`;
* `ckConjugateSphericalCauchyRiemann`: `Γ̃* F = D̄(x F) − F − E F`, `D̄ = ∂₀ − D`, which is
  `∂̄_ω(ω F)` once `D̄ = ω̄ ∂_r + ∂̄_ω / r` is applied to `x F = r ω F`;
* `ckLaplaceBeltrami`: `Δ_ω F = |x|² Δ F − E (E + n − 1) F`, (0.15) multiplied by `r²` with
  `r² ∂_r² = E(E − 1)`, as `polynomialLaplaceBeltrami` on `ℝⁿ` (`Spherical/LaplaceBeltrami.lean`).

## Main results

* `ckSphericalCauchyRiemann_eq_sum` — **(0.19)** [DSS92, II.0.1.4, (0.19), p. 141]:
  `Γ* = x₀ ∂ₓ − x ∂_{x₀} + ∑_{i<j} eᵢ eⱼ (xⱼ ∂ᵢ − xᵢ ∂ⱼ)`, vector and bivector coefficients, by
  expanding `x̄ (∂₀ + D)` and pairing `eᵢ eⱼ` with `eⱼ eᵢ = −eᵢ eⱼ`.
* `ckSphericalCauchyRiemann_one` — **the plane**, `n = 1`: `Γ* = e₁ ∂_θ` with
  `∂_θ = x₀ ∂₁ − x₁ ∂₀` [DSS92, II.0.1.4, Remark (3), pp. 142–143].
* `ckConjugateDirac_ckPositionMul_add`, `ckSphericalCauchyRiemann_add_conjugate` —
  `D̄ x + x̄ D = 2E + (n + 1)`, hence **`Γ* + Γ̃* = n`** [DSS92, II.0.1.4, p. 141].
* `ckIdentificationPolynomial_ckSphericalCauchyRiemann` — **the formal substitution of
  Remark (1)** [DSS92, II.0.1.4, Remark (1), p. 142]: under the `e₀` identification `Φ` of
  `CKSmooth/Identification.lean`, `Φ(Γ* F) = Γ Φ(F)` with `Γ = −X D − E` the spherical Dirac
  operator of `ℝ^{n+1}` (`polynomialAngular`); `Φ` intertwines `E`, `Δ` and `|x|²` as well, and
  `Φ(x̄ F) = −X e₀ Φ(F)`.
* `ckLaplaceBeltrami_eq` — **(0.18)** [DSS92, II.0.1.4, (0.18), p. 141]:
  `Δ_ω = ((n − 1) − Γ*) Γ*` on all CK polynomials, transported through `Φ` from (0.16) on
  `ℝ^{n+1}` (`polynomialLaplaceBeltrami_eq_angular`) and the injectivity of `Φ`; the source
  computes it from `Δ = D̄ D` in polar coordinates.

## What is not here

The operators on functions on the sphere `Sⁿ` itself: everything is stated for polynomials on
`ℝ^{n+1}`, the polar reading `r∂_r = E` replacing the restriction to `Sⁿ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### The CK coordinate operators -/

/-- Multiplication by the CK coordinate `x_v` (`v = none` for `x₀`). -/
def ckCoordinateMultiplication (v : Option (Fin n)) :
    CKPolynomial n →ₗ[EuclideanCliffordAlgebra n] CKPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n) (LinearMap.mulLeft ℝ (X v))

/-- `x_v (a ⊗ q) = a ⊗ x_v q`; true by `rfl`. -/
@[simp]
theorem ckCoordinateMultiplication_tmul (v : Option (Fin n)) (a : EuclideanCliffordAlgebra n)
    (q : MvPolynomial (Option (Fin n)) ℝ) :
    ckCoordinateMultiplication v (CKPolynomial.tmul a q) = CKPolynomial.tmul a (X v * q) :=
  rfl

/-- The Euler operator `E = ∑_v x_v ∂_v` in the `n + 1` CK variables, `r ∂_r` on polynomials. -/
def ckEuler (F : CKPolynomial n) : CKPolynomial n :=
  ∑ v, ckCoordinateMultiplication v (ckPartialDerivative v F)

/-- Multiplication by `|x|² = ∑_v x_v²`. -/
def ckRadiusSqMul (F : CKPolynomial n) : CKPolynomial n :=
  ∑ v, ckCoordinateMultiplication v (ckCoordinateMultiplication v F)

@[deprecated (since := "2026-11-18")] alias ckRadiusSquared := ckRadiusSqMul

/-- Left multiplication by the conjugate paravector `x̄ = x₀ − ∑ᵢ xᵢ eᵢ`. -/
def ckConjugatePosition (F : CKPolynomial n) : CKPolynomial n :=
  ckCoordinateMultiplication none F -
    ∑ i, euclideanCliffordGenerator i • ckCoordinateMultiplication (some i) F

/-- The **spherical Cauchy–Riemann operator** `Γ* = x̄ (∂₀ + D) − E` [DSS92, II.0.1.4, p. 141],
from `x̄ Dₓ = r∂_r + Γ*_ω` with `r∂_r = E` on polynomials. -/
def ckSphericalCauchyRiemann (F : CKPolynomial n) : CKPolynomial n :=
  ckConjugatePosition (ckDirac F) - ckEuler F

/-- The **Laplace–Beltrami operator** of `S^n` on CK polynomials, `Δ_ω = |x|² Δ − E(E + n − 1)`:
[DSS92, II.0.1.4, (0.15), p. 139] in the `n + 1` CK variables, multiplied by `r²`. -/
def ckLaplaceBeltrami (F : CKPolynomial n) : CKPolynomial n :=
  ckRadiusSqMul (ckLaplacian F) - ckEuler (ckEuler F + ((n : ℝ) - 1) • F)

/-! ### The coordinate form (0.19) -/

/-- `(∂₀ + D)(a ⊗ q) = a ⊗ ∂₀ q + ∑ⱼ eⱼ a ⊗ ∂ⱼ q`. -/
theorem ckDirac_tmul (a : EuclideanCliffordAlgebra n) (q : MvPolynomial (Option (Fin n)) ℝ) :
    ckDirac (CKPolynomial.tmul a q) =
      CKPolynomial.tmul a (pderiv none q) +
        ∑ j, CKPolynomial.tmul (euclideanCliffordGenerator j * a) (pderiv (some j) q) := by
  rw [ckDirac, ckSpatialDirac_eq_sum, ckTimeDerivative_tmul]
  congr 1

/-- `E (a ⊗ q) = a ⊗ x₀ ∂₀ q + ∑ᵢ a ⊗ xᵢ ∂ᵢ q`. -/
theorem ckEuler_tmul (a : EuclideanCliffordAlgebra n) (q : MvPolynomial (Option (Fin n)) ℝ) :
    ckEuler (CKPolynomial.tmul a q) =
      CKPolynomial.tmul a (X none * pderiv none q) +
        ∑ i, CKPolynomial.tmul a (X (some i) * pderiv (some i) q) := by
  rw [ckEuler, Fintype.sum_option]
  simp only [ckPartialDerivative_tmul, ckCoordinateMultiplication_tmul]

/-- `x̄ (a ⊗ q) = a ⊗ x₀ q − ∑ᵢ eᵢ a ⊗ xᵢ q`. -/
theorem ckConjugatePosition_tmul (a : EuclideanCliffordAlgebra n)
    (q : MvPolynomial (Option (Fin n)) ℝ) :
    ckConjugatePosition (CKPolynomial.tmul a q) =
      CKPolynomial.tmul a (X none * q) -
        ∑ i, CKPolynomial.tmul (euclideanCliffordGenerator i * a) (X (some i) * q) := by
  rw [ckConjugatePosition, ckCoordinateMultiplication_tmul]
  congr 1

/-- `x̄` is additive. -/
theorem ckConjugatePosition_add (F G : CKPolynomial n) :
    ckConjugatePosition (F + G) = ckConjugatePosition F + ckConjugatePosition G := by
  simp only [ckConjugatePosition, map_add, smul_add, Finset.sum_add_distrib]
  abel

/-- `x̄` commutes with finite sums. -/
theorem ckConjugatePosition_sum {ι : Type*} (s : Finset ι) (F : ι → CKPolynomial n) :
    ckConjugatePosition (∑ k ∈ s, F k) = ∑ k ∈ s, ckConjugatePosition (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ckConjugatePosition]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, ckConjugatePosition_add, ih]

/-- `E` is additive. -/
theorem ckEuler_add (F G : CKPolynomial n) : ckEuler (F + G) = ckEuler F + ckEuler G := by
  simp only [ckEuler, map_add, Finset.sum_add_distrib]

/-- `Γ*` is additive. -/
theorem ckSphericalCauchyRiemann_add (F G : CKPolynomial n) :
    ckSphericalCauchyRiemann (F + G) =
      ckSphericalCauchyRiemann F + ckSphericalCauchyRiemann G := by
  rw [ckSphericalCauchyRiemann, ckSphericalCauchyRiemann, ckSphericalCauchyRiemann, ckDirac_add,
    ckConjugatePosition_add, ckEuler_add]
  abel

/-- **The spherical Cauchy–Riemann operator in coordinates** [DSS92, II.0.1.4, (0.19), p. 141]:
`Γ* = x₀ ∂ₓ − x ∂_{x₀} + ∑_{i<j} eᵢ eⱼ (xⱼ ∂ᵢ − xᵢ ∂ⱼ)`, written as
`∑ᵢ eᵢ (x₀ ∂ᵢ − xᵢ ∂₀) + ∑_{i<j} eᵢ eⱼ (xⱼ ∂ᵢ − xᵢ ∂ⱼ)`: vector and bivector coefficients. -/
theorem ckSphericalCauchyRiemann_eq_sum (F : CKPolynomial n) :
    ckSphericalCauchyRiemann F =
      ∑ i, euclideanCliffordGenerator i •
          (ckCoordinateMultiplication none (ckPartialDerivative (some i) F) -
            ckCoordinateMultiplication (some i) (ckPartialDerivative none F)) +
        ∑ i, ∑ j ∈ Finset.Ioi i,
          (euclideanCliffordGenerator i * euclideanCliffordGenerator j) •
            (ckCoordinateMultiplication (some j) (ckPartialDerivative (some i) F) -
              ckCoordinateMultiplication (some i) (ckPartialDerivative (some j) F)) := by
  induction F using TensorProduct.inductionOn with
  | tmul a q =>
    change ckSphericalCauchyRiemann (CKPolynomial.tmul a q) = _
    set e : Fin n → EuclideanCliffordAlgebra n := euclideanCliffordGenerator
    have hdiag : ∀ i, CKPolynomial.tmul (e i * (e i * a)) (X (some i) * pderiv (some i) q) =
        -CKPolynomial.tmul a (X (some i) * pderiv (some i) q) := fun i => by
      rw [← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul]
      exact TensorProduct.neg_tmul _ _
    have hoff : ∀ i, ∀ j ∈ Finset.Ioi i,
        CKPolynomial.tmul (e i * (e j * a)) (X (some i) * pderiv (some j) q) +
          CKPolynomial.tmul (e j * (e i * a)) (X (some j) * pderiv (some i) q) =
        -((e i * e j) • (CKPolynomial.tmul a (X (some j) * pderiv (some i) q) -
          CKPolynomial.tmul a (X (some i) * pderiv (some j) q))) := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_Ioi.1 hj).ne
      have hanti : e j * (e i * a) = -(e i * (e j * a)) := by
        rw [← mul_assoc, ← mul_assoc, eq_neg_iff_add_eq_zero, ← add_mul, add_comm,
          euclideanCliffordGenerator_anticommute hij, zero_mul]
      rw [hanti, smul_sub]
      simp only [CKPolynomial.tmul, TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.neg_tmul,
        mul_assoc]
      abel
    have hX : ckConjugatePosition (CKPolynomial.tmul a (pderiv none q) +
        ∑ j, CKPolynomial.tmul (e j * a) (pderiv (some j) q)) =
        CKPolynomial.tmul a (X none * pderiv none q) -
          ∑ i, CKPolynomial.tmul (e i * a) (X (some i) * pderiv none q) +
          ∑ j, (CKPolynomial.tmul (e j * a) (X none * pderiv (some j) q) -
            ∑ i, CKPolynomial.tmul (e i * (e j * a)) (X (some i) * pderiv (some j) q)) := by
      rw [ckConjugatePosition_add, ckConjugatePosition_sum, ckConjugatePosition_tmul]
      simp only [ckConjugatePosition_tmul]
      rfl
    rw [ckSphericalCauchyRiemann, ckDirac_tmul, hX, ckEuler_tmul, Finset.sum_sub_distrib,
      Finset.sum_comm (f := fun j i => CKPolynomial.tmul (e i * (e j * a))
        (X (some i) * pderiv (some j) q)), ClassicalAnalysis.sum_sum_eq_sum_diag_add_sum_Ioi]
    simp only [hdiag, Finset.sum_neg_distrib]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hoff i)]
    simp only [ckPartialDerivative_tmul, ckCoordinateMultiplication_tmul, smul_sub,
      Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    simp only [CKPolynomial.tmul, TensorProduct.smul_tmul', smul_eq_mul]
    abel
  | add F G hF hG =>
    rw [ckSphericalCauchyRiemann_add, hF, hG]
    simp only [map_add, add_sub_add_comm, smul_add, Finset.sum_add_distrib]
    abel

/-- **The plane**, `n = 1` [DSS92, II.0.1.4, Remark (3), pp. 142–143]: `Γ* = e₁ ∂_θ`, the angular
derivative being `∂_θ = x₀ ∂₁ − x₁ ∂₀` in the coordinates `(x₀, x₁) = (r cos θ, r sin θ)`. -/
theorem ckSphericalCauchyRiemann_one (F : CKPolynomial 1) :
    ckSphericalCauchyRiemann F =
      euclideanCliffordGenerator (0 : Fin 1) •
        (ckCoordinateMultiplication none (ckPartialDerivative (some 0) F) -
          ckCoordinateMultiplication (some 0) (ckPartialDerivative none F)) := by
  rw [ckSphericalCauchyRiemann_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one]
  have h : Finset.Ioi (0 : Fin 1) = ∅ := by decide
  rw [h, Finset.sum_empty, add_zero]

/-! ### The `e₀` identification -/

/-- The CK variables cover the coordinates of `ℝ^{n+1}` once each. -/
theorem sum_ckVariableEmbedding {M : Type*} [AddCommMonoid M] (g : Fin (n + 1) → M) :
    ∑ v, g (ckVariableEmbedding n v) = ∑ i, g i := by
  rw [Fintype.sum_option, Fin.sum_univ_succ]
  rfl

/-- `Φ x_v = y_v Φ`, `y_v` the matching coordinate of `ℝ^{n+1}`. -/
theorem ckIdentificationPolynomial_ckCoordinateMultiplication (v : Option (Fin n))
    (F : CKPolynomial n) :
    ckIdentificationPolynomial n (ckCoordinateMultiplication v F) =
      polynomialCoordinateMultiplication (ckVariableEmbedding n v)
        (ckIdentificationPolynomial n F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a q =>
    change ckIdentificationPolynomial n (ckCoordinateMultiplication v (CKPolynomial.tmul a q)) = _
    rw [ckCoordinateMultiplication_tmul]
    simp only [CKPolynomial.tmul, ckIdentificationPolynomial_tmul, map_mul, rename_X]
    rfl
  | add F G hF hG => simp only [map_add, hF, hG]

/-- `Φ ∂_v = ∂_v Φ`. -/
theorem ckIdentificationPolynomial_ckPartialDerivative (v : Option (Fin n))
    (F : CKPolynomial n) :
    ckIdentificationPolynomial n (ckPartialDerivative v F) =
      polynomialPartialDerivative (ckVariableEmbedding n v) (ckIdentificationPolynomial n F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a q =>
    change ckIdentificationPolynomial n (ckPartialDerivative v (CKPolynomial.tmul a q)) = _
    rw [ckPartialDerivative_tmul]
    simp only [CKPolynomial.tmul, ckIdentificationPolynomial_tmul]
    rw [← pderiv_rename ckVariableEmbedding_injective]
    rfl
  | add F G hF hG => simp only [map_add, hF, hG]

/-- `Φ(a F) = ψ(a) Φ(F)`. -/
theorem ckIdentificationPolynomial_smul (a : EuclideanCliffordAlgebra n) (F : CKPolynomial n) :
    ckIdentificationPolynomial n (a • F) =
      ckIdentification n a • ckIdentificationPolynomial n F := by
  induction F using TensorProduct.inductionOn with
  | tmul b q =>
    rw [TensorProduct.smul_tmul', ckIdentificationPolynomial_tmul, ckIdentificationPolynomial_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
  | add F G hF hG => simp only [smul_add, map_add, hF, hG]

/-- `Φ E = E Φ`. -/
theorem ckIdentificationPolynomial_ckEuler (F : CKPolynomial n) :
    ckIdentificationPolynomial n (ckEuler F) =
      polynomialEuler (ckIdentificationPolynomial n F) := by
  rw [ckEuler, map_sum, polynomialEuler_eq_sum]
  simp only [ckIdentificationPolynomial_ckCoordinateMultiplication,
    ckIdentificationPolynomial_ckPartialDerivative]
  exact sum_ckVariableEmbedding fun i =>
    polynomialCoordinateMultiplication i
      (polynomialPartialDerivative i (ckIdentificationPolynomial n F))

/-- `Φ Δ = Δ Φ`. -/
theorem ckIdentificationPolynomial_ckLaplacian (F : CKPolynomial n) :
    ckIdentificationPolynomial n (ckLaplacian F) =
      polynomialLaplacian (ckIdentificationPolynomial n F) := by
  rw [ckLaplacian, map_sum, polynomialLaplacian_eq_sum]
  simp only [ckIdentificationPolynomial_ckPartialDerivative]
  exact sum_ckVariableEmbedding fun i =>
    polynomialPartialDerivative i (polynomialPartialDerivative i (ckIdentificationPolynomial n F))

/-- `Φ |x|² = |x|² Φ`. -/
theorem ckIdentificationPolynomial_ckRadiusSqMul (F : CKPolynomial n) :
    ckIdentificationPolynomial n (ckRadiusSqMul F) =
      polynomialRadiusSq (ckIdentificationPolynomial n F) := by
  rw [ckRadiusSqMul, map_sum, polynomialRadiusSq_eq_sum]
  simp only [ckIdentificationPolynomial_ckCoordinateMultiplication]
  exact sum_ckVariableEmbedding fun i =>
    polynomialCoordinateMultiplication i
      (polynomialCoordinateMultiplication i (ckIdentificationPolynomial n F))

@[deprecated (since := "2026-11-18")]
alias ckIdentificationPolynomial_ckRadiusSquared := ckIdentificationPolynomial_ckRadiusSqMul

/-- `eⱼ₊₁ e₀ = ψ(eⱼ)`. -/
theorem euclideanCliffordGenerator_succ_mul_ckE0 (j : Fin n) :
    euclideanCliffordGenerator j.succ * ckE0 n =
      ckIdentification n (euclideanCliffordGenerator j) := by
  have hanti : euclideanCliffordGenerator j.succ * ckE0 n +
      ckE0 n * euclideanCliffordGenerator j.succ = 0 :=
    euclideanCliffordGenerator_anticommute (Fin.succ_ne_zero j)
  have hsucc : euclideanCliffordGenerator j.succ =
      ckE0 n * ckIdentification n (euclideanCliffordGenerator j) :=
    ι_succ_eq_ckE0_mul_ckIdentification j
  rw [eq_neg_of_add_eq_zero_left hanti]
  rw [hsucc, ← mul_assoc, ckE0_mul_ckE0, neg_one_mul, neg_neg]

/-- `Φ(x̄ F) = −X (e₀ Φ(F))`: the conjugate paravector of the CK model is `−X e₀` on `ℝ^{n+1}`. -/
theorem ckIdentificationPolynomial_ckConjugatePosition (F : CKPolynomial n) :
    ckIdentificationPolynomial n (ckConjugatePosition F) =
      -polynomialPosition (ckE0 n • ckIdentificationPolynomial n F) := by
  rw [ckConjugatePosition, map_sub, map_sum, polynomialPosition_eq_sum, Fin.sum_univ_succ]
  simp only [ckIdentificationPolynomial_smul, ckIdentificationPolynomial_ckCoordinateMultiplication,
    map_smul, smul_smul]
  rw [show euclideanCliffordGenerator (0 : Fin (n + 1)) * ckE0 n = -1 from ckE0_mul_ckE0]
  simp only [euclideanCliffordGenerator_succ_mul_ckE0, neg_smul, one_smul, neg_add, neg_neg]
  rw [sub_eq_add_neg]
  rfl

/-- **The formal substitution of [DSS92, II.0.1.4, Remark (1), p. 142]**: under the `e₀`
identification `Φ`, the spherical Cauchy–Riemann operator of the CK model is the spherical Dirac
operator `Γ = −X D − E` of `ℝ^{n+1}`, `Φ(Γ* F) = Γ Φ(F)`. -/
theorem ckIdentificationPolynomial_ckSphericalCauchyRiemann (F : CKPolynomial n) :
    ckIdentificationPolynomial n (ckSphericalCauchyRiemann F) =
      polynomialAngular (ckIdentificationPolynomial n F) := by
  rw [ckSphericalCauchyRiemann, map_sub, ckIdentificationPolynomial_ckConjugatePosition,
    ckIdentificationPolynomial_ckEuler, ← polynomialDirac_ckIdentificationPolynomial,
    polynomialAngular]

/-- `Φ Δ_ω = Δ_S Φ`, `Δ_S` the Laplace–Beltrami operator of `S^n ⊂ ℝ^{n+1}`. -/
theorem ckIdentificationPolynomial_ckLaplaceBeltrami (F : CKPolynomial n) :
    ckIdentificationPolynomial n (ckLaplaceBeltrami F) =
      polynomialLaplaceBeltrami (ckIdentificationPolynomial n F) := by
  rw [ckLaplaceBeltrami, map_sub, ckIdentificationPolynomial_ckRadiusSqMul,
    ckIdentificationPolynomial_ckLaplacian, ckIdentificationPolynomial_ckEuler, map_add,
    ckIdentificationPolynomial_ckEuler, map_smul, polynomialLaplaceBeltrami]
  congr 3
  rw [show ((n : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) - 2 by push_cast; ring]

/-- **The factorization (0.18) of the Laplace–Beltrami operator** [DSS92, II.0.1.4, (0.18),
p. 141]: `Δ_ω = ((n − 1) − Γ*) Γ*` on all CK polynomials, the source's `m` being `n`. -/
theorem ckLaplaceBeltrami_eq (F : CKPolynomial n) :
    ckLaplaceBeltrami F =
      ((n : ℝ) - 1) • ckSphericalCauchyRiemann F -
        ckSphericalCauchyRiemann (ckSphericalCauchyRiemann F) := by
  apply ckIdentificationPolynomial_injective
  rw [ckIdentificationPolynomial_ckLaplaceBeltrami, polynomialLaplaceBeltrami_eq_angular, map_sub,
    map_smul, ckIdentificationPolynomial_ckSphericalCauchyRiemann,
    ckIdentificationPolynomial_ckSphericalCauchyRiemann,
    ckIdentificationPolynomial_ckSphericalCauchyRiemann]
  rw [show ((n + 1 : ℕ) : ℝ) - 2 = (n : ℝ) - 1 by push_cast; ring]

/-! ### The conjugate spherical operator and `Γ* + Γ̃* = n` -/

/-- Left multiplication by the paravector `x = x₀ + ∑ᵢ xᵢ eᵢ`. -/
def ckPositionMul (F : CKPolynomial n) : CKPolynomial n :=
  ckCoordinateMultiplication none F +
    ∑ i, euclideanCliffordGenerator i • ckCoordinateMultiplication (some i) F

/-- The operator `Γ̃*` of [DSS92, II.0.1.4, p. 141], `Γ̃* f = ∂̄_ω(ω f)`, read on polynomials
through `D̄ = ω̄ ∂_r + ∂̄_ω / r`: `D̄(x F) = D̄(r ω F) = F + r∂_r F + Γ̃* F`, so
`Γ̃* F = D̄(x F) − F − E F`. -/
def ckConjugateSphericalCauchyRiemann (F : CKPolynomial n) : CKPolynomial n :=
  ckConjugateDirac (ckPositionMul F) - F - ckEuler F

/-- `∂_v (x_w q) = x_w ∂_v q + δ_{vw} q`. -/
theorem pderiv_X_mul_option (v w : Option (Fin n)) (q : MvPolynomial (Option (Fin n)) ℝ) :
    pderiv v (X w * q) = X w * pderiv v q + if w = v then q else 0 := by
  classical
  rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
  by_cases h : w = v
  · subst h; simp
  · simp [h]

/-- `D̄ (a ⊗ q) = a ⊗ ∂₀ q − ∑ⱼ eⱼ a ⊗ ∂ⱼ q`. -/
theorem ckConjugateDirac_tmul (a : EuclideanCliffordAlgebra n)
    (q : MvPolynomial (Option (Fin n)) ℝ) :
    ckConjugateDirac (CKPolynomial.tmul a q) =
      CKPolynomial.tmul a (pderiv none q) -
        ∑ j, CKPolynomial.tmul (euclideanCliffordGenerator j * a) (pderiv (some j) q) := by
  rw [ckConjugateDirac, ckSpatialDirac_eq_sum, ckTimeDerivative_tmul]
  congr 1

/-- `D̄` is additive. -/
theorem ckConjugateDirac_add (F G : CKPolynomial n) :
    ckConjugateDirac (F + G) = ckConjugateDirac F + ckConjugateDirac G := by
  rw [ckConjugateDirac, ckConjugateDirac, ckConjugateDirac, map_add, ckSpatialDirac_add]
  abel

/-- `D̄` commutes with finite sums. -/
theorem ckConjugateDirac_sum {ι : Type*} (s : Finset ι) (F : ι → CKPolynomial n) :
    ckConjugateDirac (∑ k ∈ s, F k) = ∑ k ∈ s, ckConjugateDirac (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ckConjugateDirac, ckSpatialDirac_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, ckConjugateDirac_add, ih]

/-- `x (a ⊗ q) = a ⊗ x₀ q + ∑ᵢ eᵢ a ⊗ xᵢ q`. -/
theorem ckPositionMul_tmul (a : EuclideanCliffordAlgebra n)
    (q : MvPolynomial (Option (Fin n)) ℝ) :
    ckPositionMul (CKPolynomial.tmul a q) =
      CKPolynomial.tmul a (X none * q) +
        ∑ i, CKPolynomial.tmul (euclideanCliffordGenerator i * a) (X (some i) * q) := by
  rw [ckPositionMul, ckCoordinateMultiplication_tmul]
  congr 1

/-- `x` is additive. -/
theorem ckPositionMul_add (F G : CKPolynomial n) :
    ckPositionMul (F + G) = ckPositionMul F + ckPositionMul G := by
  simp only [ckPositionMul, map_add, smul_add, Finset.sum_add_distrib]
  abel

/-- **`D̄ x + x̄ D = 2E + (n + 1)`** on CK polynomials, the CK counterpart of
`D X + X D = −2E − n` on `ℝⁿ`. -/
theorem ckConjugateDirac_ckPositionMul_add (F : CKPolynomial n) :
    ckConjugateDirac (ckPositionMul F) + ckConjugatePosition (ckDirac F) =
      ((n : ℝ) + 1) • F + (2 : ℝ) • ckEuler F := by
  induction F using TensorProduct.inductionOn with
  | tmul a q =>
    change ckConjugateDirac (ckPositionMul (CKPolynomial.tmul a q)) +
      ckConjugatePosition (ckDirac (CKPolynomial.tmul a q)) = _
    have hpair : ∀ j, ∑ i,
        ((euclideanCliffordGenerator j * (euclideanCliffordGenerator i * a)) ⊗ₜ[ℝ]
            (X (some i) * pderiv (some j) q) +
          (euclideanCliffordGenerator i * (euclideanCliffordGenerator j * a)) ⊗ₜ[ℝ]
            (X (some i) * pderiv (some j) q)) =
        -(2 : ℝ) • (a ⊗ₜ[ℝ] (X (some j) * pderiv (some j) q)) := by
      intro j
      have h : ∀ i,
          (euclideanCliffordGenerator j * (euclideanCliffordGenerator i * a)) ⊗ₜ[ℝ]
              (X (some i) * pderiv (some j) q) +
            (euclideanCliffordGenerator i * (euclideanCliffordGenerator j * a)) ⊗ₜ[ℝ]
              (X (some i) * pderiv (some j) q) =
          if i = j then -(2 : ℝ) • (a ⊗ₜ[ℝ] (X (some j) * pderiv (some j) q)) else 0 := by
        intro i
        rw [← TensorProduct.add_tmul, ← mul_assoc, ← mul_assoc, ← add_mul, add_comm,
          euclideanCliffordGenerator_anticommutator]
        split_ifs with hij
        · subst hij
          rw [TensorProduct.smul_tmul', neg_smul, neg_mul, TensorProduct.neg_tmul]
          congr 2
        · rw [zero_mul, TensorProduct.zero_tmul]
      rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_eq']
      simp
    have hdelta : ∀ i, ∑ j,
        (euclideanCliffordGenerator j * (euclideanCliffordGenerator i * a)) ⊗ₜ[ℝ]
          (if i = j then q else 0) = -(a ⊗ₜ[ℝ] q) := by
      intro i
      rw [Finset.sum_eq_single i (fun j _ hij => by simp [Ne.symm hij]) (by simp)]
      simp only [← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul,
        TensorProduct.neg_tmul, ↓reduceIte]
    have hS : (∑ x, ∑ y, (euclideanCliffordGenerator y * (euclideanCliffordGenerator x * a)) ⊗ₜ[ℝ]
          (X (some x) * pderiv (some y) q)) +
        ∑ x, ∑ y, (euclideanCliffordGenerator y * (euclideanCliffordGenerator x * a)) ⊗ₜ[ℝ]
          (X (some y) * pderiv (some x) q) =
        -(2 : ℝ) • ∑ j, a ⊗ₜ[ℝ] (X (some j) * pderiv (some j) q) := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_add_distrib]; exact hpair j
    have hD : ∑ x, ∑ y, (euclideanCliffordGenerator y * (euclideanCliffordGenerator x * a)) ⊗ₜ[ℝ]
        (if x = y then q else 0) = -((n : ℝ) • (a ⊗ₜ[ℝ] q)) := by
      rw [Finset.sum_congr rfl fun i _ => hdelta i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_neg]
    rw [ckPositionMul_tmul, ckConjugateDirac_add, ckConjugateDirac_sum, ckConjugateDirac_tmul,
      ckDirac_tmul, ckConjugatePosition_add, ckConjugatePosition_sum, ckConjugatePosition_tmul,
      ckEuler_tmul]
    simp only [ckConjugateDirac_tmul, ckConjugatePosition_tmul, pderiv_X_mul_option,
      reduceCtorEq, ite_false, ite_true, Option.some.injEq, add_zero, CKPolynomial.tmul,
      TensorProduct.tmul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hD, eq_sub_of_add_eq hS]
    module
  | add F G hF hG =>
    rw [ckPositionMul_add, ckConjugateDirac_add, ckDirac_add, ckConjugatePosition_add, ckEuler_add,
      smul_add, smul_add]
    rw [add_add_add_comm (_ • F), ← hF, ← hG]
    abel

/-- **`Γ* + Γ̃* = n`** [DSS92, II.0.1.4, p. 141] (`Γ*_ω + Γ̃*_ω = m 1`, the source's `m` being
`n`). -/
theorem ckSphericalCauchyRiemann_add_conjugate (F : CKPolynomial n) :
    ckSphericalCauchyRiemann F + ckConjugateSphericalCauchyRiemann F = (n : ℝ) • F := by
  have h := ckConjugateDirac_ckPositionMul_add F
  rw [ckSphericalCauchyRiemann, ckConjugateSphericalCauchyRiemann]
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  module

/-! ### The printed form of [BDS82, 8.7, (8.2)] -/

/-- `Γ*` kills the constants: `Γ*(a ⊗ 1) = 0`. -/
theorem ckSphericalCauchyRiemann_tmul_one (a : EuclideanCliffordAlgebra n) :
    ckSphericalCauchyRiemann (CKPolynomial.tmul a 1) = 0 := by
  rw [ckSphericalCauchyRiemann, ckDirac_tmul, ckEuler_tmul]
  simp [ckConjugatePosition]

/-- **The printed first equality of [BDS82, 8.7, (8.2), p. 50] fails**, `n ≥ 2`:
`Δ*_{m+1} = Γ̃ − 1` fails on the constant `1`, where `Δ_ω 1 = 0` but `Γ̃* 1 − 1 = (n − 1) 1`, by
`Γ* + Γ̃* = n` and `Γ* 1 = 0`; the factor `Γ` is missing, `Δ_ω = (Γ̃* − 1) Γ*`. -/
theorem exists_ckLaplaceBeltrami_ne_printed (hn : 2 ≤ n) :
    ∃ F : CKPolynomial n, ckLaplaceBeltrami F ≠ ckConjugateSphericalCauchyRiemann F - F := by
  refine ⟨CKPolynomial.tmul 1 1, ?_⟩
  have h0 : ckSphericalCauchyRiemann (0 : CKPolynomial n) = 0 := by
    have := ckSphericalCauchyRiemann_add (0 : CKPolynomial n) 0
    rwa [add_zero, left_eq_add] at this
  have hΓ := ckSphericalCauchyRiemann_tmul_one (n := n) 1
  have hΓ' := ckSphericalCauchyRiemann_add_conjugate (CKPolynomial.tmul (n := n) 1 1)
  rw [hΓ, zero_add] at hΓ'
  rw [ckLaplaceBeltrami_eq, hΓ, h0, smul_zero, sub_zero, hΓ',
    show (n : ℝ) • CKPolynomial.tmul (n := n) 1 1 - CKPolynomial.tmul 1 1 =
      ((n : ℝ) - 1) • CKPolynomial.tmul 1 1 by module]
  refine (smul_ne_zero ?_ ?_).symm
  · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · intro h
    have := congrArg (fun F => TensorProduct.rid ℝ _
      (LinearMap.lTensor (EuclideanCliffordAlgebra n) (MvPolynomial.lcoeff ℝ 0) F)) h
    simp at this

end CliffordAnalysis
