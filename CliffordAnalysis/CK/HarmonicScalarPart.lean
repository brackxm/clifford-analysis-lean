/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Symmetrized
public import CliffordAnalysis.CK.ConjugateDirac
public import CliffordAnalysis.CK.LinearEquivalence
public import CliffordAnalysis.Polynomial.HarmonicScalarPart

/-!
# Every harmonic polynomial is the scalar part of a CK-monogenic one

[BDS82, 8.6, Proposition, p. 48]: if `u` is real-valued and harmonic on a star-shaped open set of
`ℝ^{m+1}`, then

`f(x) = u(x) + ∫₀¹ t^{m−1} D̄u(tx) x dt − [∫₀¹ t^{m−1} D̄u(tx) x dt]₀`

is left monogenic and `[f]₀ = u`.  Here `x = ∑_{i=0}^m eᵢxᵢ` with `e₀ = 1` [BDS82, 8.1,
pp. 44–45], `D̄ = ∂₀ − ∑ eᵢ∂ᵢ`, and `m ≥ 1`.  This file proves the statement for polynomials in
the library's CK setting (`m = n`, `D = ckDirac`).

On a homogeneous `u` of degree `k`, `D̄u(tx) = t^{k−1} D̄u(x)`, so the integral is the constant
`1/(k + n − 1)` times `V = D̄u · x`, and the lift is algebraic (`ckHarmonicLift`).  The proof of
monogenicity is the source's "straightforward manner", written out:

* `D(V) = (D D̄ u) x + D̄u + ∑ᵢ eᵢ (D̄u) eᵢ` by the Leibniz rule (`ckDirac_mul`), since
  `∂₀ x = 1` and `∂ᵢ x = eᵢ`;
* `D D̄ u = Δu = 0`, and `D̄u + ∑ᵢ eᵢ (D̄u) eᵢ = (1 − n) D u`
  (`ckConjugateDirac_add_sum_sandwich`), because `∑ᵢ eᵢ eᵢ = −n` and `∑ᵢ eᵢ e_j eᵢ = (n − 2) e_j`;
* `[V]₀ = ∑_v x_v ∂_v u = k u`, Euler's identity in all `n + 1` variables
  (`ckScalarPart_ckConjugateDirac_mul_ckPosition`).

So `D f = D u + ((1 − n) D u − k D u)/(k + n − 1) = 0`.  An arbitrary harmonic polynomial is the
sum of its homogeneous components, each harmonic (`sum_pderiv_pderiv_homogeneousComponent`),
and `ckHarmonicLiftAll` lifts them one degree at a time: this is the radial integral on
polynomials.  The only degree where `k + n − 1 = 0` for `n ≥ 1` is `k = 0`, `n = 1`, where `u` is
constant and already monogenic.

The hypothesis `m ≥ 1` is the source's and is needed: on `ℝ¹` the CK operator is `∂₀`, and `x₀`
is harmonic but is not the scalar part of any monogenic polynomial
(`not_exists_ckDirac_eq_zero_ckScalarPart_eq_X`).

The scalar part `ckScalarPart` is the grade-zero coordinate applied to the coefficient factor,
as `polynomialScalarPart` is on `CliffordPolynomial n`.  The analogue for `D = ∑ eᵢ∂ᵢ` on `ℝⁿ`,
which no source states, is `Polynomial/HarmonicScalarPart.lean`; the generator identities
`[eᵢ]₀ = 0`, `[eᵢ e_j]₀ = −δᵢⱼ` and the homogeneous-component lemmas used here live there.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open MvPolynomial

variable {n : ℕ}

/-! ### Generator identities -/

/-- The constant generator `eᵢ` is `eᵢ ⊗ 1`; true by `rfl`. -/
theorem ckGenerator_eq_tmul (i : Fin n) :
    ckGenerator i = CKPolynomial.tmul (euclideanCliffordGenerator i) 1 := rfl

/-- `∑ᵢ eᵢ eᵢ = −n`. -/
theorem sum_euclideanCliffordGenerator_mul_self :
    ∑ i : Fin n, euclideanCliffordGenerator i * euclideanCliffordGenerator i =
      -((n : ℝ) • (1 : EuclideanCliffordAlgebra n)) := by
  simp [euclideanCliffordGenerator_sq, Finset.sum_neg_distrib, Algebra.smul_def]

/-- `∑ᵢ eᵢ e_j eᵢ = (n − 2) e_j`: each of the `n − 1` generators other than `e_j` fixes `e_j`
under the sandwich, and `e_j` itself negates it. -/
theorem sum_euclideanCliffordGenerator_sandwich (j : Fin n) :
    ∑ i : Fin n, euclideanCliffordGenerator i * euclideanCliffordGenerator j *
        euclideanCliffordGenerator i =
      ((n : ℝ) - 2) • euclideanCliffordGenerator j := by
  have h : ∀ i, euclideanCliffordGenerator i * euclideanCliffordGenerator j *
      euclideanCliffordGenerator i =
        euclideanCliffordGenerator j -
          if i = j then (2 : ℝ) • euclideanCliffordGenerator j else 0 := fun i => by
    have hij : euclideanCliffordGenerator i * euclideanCliffordGenerator j =
        -(euclideanCliffordGenerator j * euclideanCliffordGenerator i) +
          (if i = j then -2 else 0) :=
      eq_neg_add_iff_add_eq.mpr
        ((add_comm _ _).trans (euclideanCliffordGenerator_anticommutator i j))
    rw [hij, add_mul, neg_mul, mul_assoc, euclideanCliffordGenerator_sq]
    split_ifs with h
    · subst h
      simp only [two_smul]
      noncomm_ring
    · simp
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [Finset.card_univ, Algebra.smul_def, sub_mul]

/-! ### The scalar part of a CK polynomial -/

/-- The scalar part `[F]₀` of a CK polynomial: the grade-zero Clifford coordinate applied to the
coefficient factor. -/
def ckScalarPart (n : ℕ) : CKPolynomial n →ₗ[ℝ] MvPolynomial (Option (Fin n)) ℝ :=
  TensorProduct.lift
    ((cliffordScalarCoord n).smulRight
      (LinearMap.id : MvPolynomial (Option (Fin n)) ℝ →ₗ[ℝ] MvPolynomial (Option (Fin n)) ℝ))

/-- Value of the scalar part on a pure tensor.  True by `rfl`: `ckScalarPart` is *defined* as the
`TensorProduct.lift` of this assignment. -/
@[simp]
theorem ckScalarPart_tmul (a : EuclideanCliffordAlgebra n) (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckScalarPart n (CKPolynomial.tmul a p) = cliffordScalarCoord n a • p :=
  rfl

/-- The scalar part retracts the scalar embedding. -/
@[simp]
theorem ckScalarPart_ofMvPolynomial (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckScalarPart n (CKPolynomial.ofMvPolynomial p) = p := by
  rw [CKPolynomial.ofMvPolynomial, ckScalarPart_tmul, cliffordScalarCoord_one, one_smul]

/-! ### Products with scalar polynomials -/

/-- Left multiplication by `eᵢ` acts on the coefficient factor. -/
theorem ckGenerator_mul_tmul (i : Fin n) (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckGenerator i * CKPolynomial.tmul a p =
      CKPolynomial.tmul (euclideanCliffordGenerator i * a) p := by
  rw [ckGenerator_eq_tmul, CKPolynomial.tmul, CKPolynomial.tmul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Right multiplication by `eᵢ` acts on the coefficient factor. -/
theorem tmul_mul_ckGenerator (i : Fin n) (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Option (Fin n)) ℝ) :
    CKPolynomial.tmul a p * ckGenerator i =
      CKPolynomial.tmul (a * euclideanCliffordGenerator i) p := by
  rw [ckGenerator_eq_tmul, CKPolynomial.tmul, CKPolynomial.tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The ambient product of pure tensors, stated for `CKPolynomial.tmul`. -/
theorem ckTmul_mul_ckTmul (a b : EuclideanCliffordAlgebra n)
    (p q : MvPolynomial (Option (Fin n)) ℝ) :
    CKPolynomial.tmul a p * CKPolynomial.tmul b q = CKPolynomial.tmul (a * b) (p * q) :=
  Algebra.TensorProduct.tmul_mul_tmul _ _ _ _

/-! ### The paravector variable -/

/-- The paravector variable `x = x₀ + ∑ᵢ eᵢ xᵢ` of `ℝ^{n+1}`, with `e₀ = 1` as in
[BDS82, 8.1, p. 44]. -/
def ckPosition (n : ℕ) : CKPolynomial n :=
  CKPolynomial.ofMvPolynomial (X none) +
    ∑ i, CKPolynomial.tmul (euclideanCliffordGenerator i) (X (some i))

/-- `∂₀ x = 1`. -/
@[simp]
theorem ckTimeDerivative_ckPosition : ckTimeDerivative (ckPosition n) = 1 := by
  classical
  simp [ckPosition, CKPolynomial.ofMvPolynomial, CKPolynomial.tmul, pderiv_X,
    Algebra.TensorProduct.one_def]

/-- `∂ᵢ x = eᵢ`. -/
@[simp]
theorem ckPartialDerivative_some_ckPosition (i : Fin n) :
    ckPartialDerivative (some i) (ckPosition n) = ckGenerator i := by
  classical
  simp only [ckPosition, CKPolynomial.ofMvPolynomial, map_add, map_sum, ckPartialDerivative_tmul,
    pderiv_X, Pi.single_apply, Option.some_inj]
  simp only [CKPolynomial.tmul, ckGenerator_eq_tmul, reduceCtorEq, ite_false,
    TensorProduct.tmul_zero, zero_add]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb])
    (by simp)]
  simp

/-! ### The conjugate operator on a scalar polynomial -/

/-- `D̲ u = ∑ⱼ eⱼ ∂ⱼ u` for a scalar `u`. -/
theorem ckSpatialDirac_ofMvPolynomial (u : MvPolynomial (Option (Fin n)) ℝ) :
    ckSpatialDirac (CKPolynomial.ofMvPolynomial u) =
      ∑ j, CKPolynomial.tmul (euclideanCliffordGenerator j) (pderiv (some j) u) := by
  rw [ckSpatialDirac_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ • CKPolynomial.tmul 1 (pderiv (some j) u) = _
  rw [CKPolynomial.tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

/-- `D u = ∂₀ u + ∑ⱼ eⱼ ∂ⱼ u` for a scalar `u`. -/
theorem ckDirac_ofMvPolynomial (u : MvPolynomial (Option (Fin n)) ℝ) :
    ckDirac (CKPolynomial.ofMvPolynomial u) =
      CKPolynomial.ofMvPolynomial (pderiv none u) +
        ∑ j, CKPolynomial.tmul (euclideanCliffordGenerator j) (pderiv (some j) u) := by
  rw [ckDirac, ckSpatialDirac_ofMvPolynomial]
  rfl

/-- `D̄ u = ∂₀ u − ∑ⱼ eⱼ ∂ⱼ u` for a scalar `u`. -/
theorem ckConjugateDirac_ofMvPolynomial (u : MvPolynomial (Option (Fin n)) ℝ) :
    ckConjugateDirac (CKPolynomial.ofMvPolynomial u) =
      CKPolynomial.ofMvPolynomial (pderiv none u) -
        ∑ j, CKPolynomial.tmul (euclideanCliffordGenerator j) (pderiv (some j) u) := by
  rw [ckConjugateDirac, ckSpatialDirac_ofMvPolynomial]
  rfl

/-- The CK Laplacian of a scalar polynomial is the scalar Laplacian in `n + 1` variables. -/
theorem ckLaplacian_ofMvPolynomial (u : MvPolynomial (Option (Fin n)) ℝ) :
    ckLaplacian (CKPolynomial.ofMvPolynomial u) =
      CKPolynomial.ofMvPolynomial (∑ v, pderiv v (pderiv v u)) := by
  simp only [ckLaplacian, CKPolynomial.ofMvPolynomial, ckPartialDerivative_tmul,
    CKPolynomial.tmul, TensorProduct.tmul_sum]

/-- `eᵢ (a ⊗ p) eᵢ = (eᵢ a eᵢ) ⊗ p`. -/
theorem ckGenerator_sandwich_tmul (i : Fin n) (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Option (Fin n)) ℝ) :
    ckGenerator i * CKPolynomial.tmul a p * ckGenerator i =
      CKPolynomial.tmul (euclideanCliffordGenerator i * a * euclideanCliffordGenerator i) p := by
  rw [ckGenerator_mul_tmul, tmul_mul_ckGenerator]

/-- **The sandwich identity**: `D̄u + ∑ᵢ eᵢ (D̄u) eᵢ = (1 − n) D u` for a scalar `u`. -/
theorem ckConjugateDirac_add_sum_sandwich (u : MvPolynomial (Option (Fin n)) ℝ) :
    ckConjugateDirac (CKPolynomial.ofMvPolynomial u) +
        ∑ i, ckGenerator i * ckConjugateDirac (CKPolynomial.ofMvPolynomial u) * ckGenerator i =
      (1 - (n : ℝ)) • ckDirac (CKPolynomial.ofMvPolynomial u) := by
  rw [ckConjugateDirac_ofMvPolynomial, ckDirac_ofMvPolynomial, CKPolynomial.ofMvPolynomial]
  simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, ckGenerator_sandwich_tmul,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp only [CKPolynomial.tmul, ← TensorProduct.sum_tmul, mul_one,
    sum_euclideanCliffordGenerator_mul_self, sum_euclideanCliffordGenerator_sandwich]
  simp only [TensorProduct.neg_tmul, ← TensorProduct.smul_tmul', ← Finset.smul_sum]
  module

/-- **`D (D̄u · x) = (Δu) x + (1 − n) D u`** for a scalar `u`: the Leibniz rule, `∂₀ x = 1`,
`∂ᵢ x = eᵢ`, `D D̄ = Δ` and the sandwich identity. -/
theorem ckDirac_ckConjugateDirac_mul_ckPosition (u : MvPolynomial (Option (Fin n)) ℝ) :
    ckDirac (ckConjugateDirac (CKPolynomial.ofMvPolynomial u) * ckPosition n) =
      ckLaplacian (CKPolynomial.ofMvPolynomial u) * ckPosition n +
        (1 - (n : ℝ)) • ckDirac (CKPolynomial.ofMvPolynomial u) := by
  rw [ckDirac_mul, ckDirac_ckConjugateDirac, ckTimeDerivative_ckPosition, mul_one,
    ← ckConjugateDirac_add_sum_sandwich]
  simp only [ckPartialDerivative_some_ckPosition]

/-- **`[D̄u · x]₀ = E u`**, the Euler operator in all `n + 1` variables, for a scalar `u`. -/
theorem ckScalarPart_ckConjugateDirac_mul_ckPosition (u : MvPolynomial (Option (Fin n)) ℝ) :
    ckScalarPart n (ckConjugateDirac (CKPolynomial.ofMvPolynomial u) * ckPosition n) =
      ∑ v, X v * pderiv v u := by
  classical
  rw [ckConjugateDirac_ofMvPolynomial, ckPosition, CKPolynomial.ofMvPolynomial,
    CKPolynomial.ofMvPolynomial]
  simp only [sub_mul, mul_add, Finset.mul_sum, Finset.sum_mul, ckTmul_mul_ckTmul, map_sub, map_add,
    map_sum, ckScalarPart_tmul, mul_one, one_mul, cliffordScalarCoord_one,
    cliffordScalarCoord_euclideanCliffordGenerator,
    cliffordScalarCoord_euclideanCliffordGenerator_mul,
    zero_smul, Finset.sum_const_zero, one_smul, ite_smul, neg_smul, sub_zero,
    Fintype.sum_option]
  simp [mul_comm]

/-! ### The monogenic function with prescribed scalar part -/

/-- The source's lift of a harmonic `u` homogeneous of degree `k` ([BDS82, 8.6, p. 48]):
`f = u + (V − [V]₀)/(k + n − 1)` with `V = D̄u · x`.  In the source
`f(x) = u(x) + ∫₀¹ t^{m−1} D̄u(tx) x dt − [∫₀¹ t^{m−1} D̄u(tx) x dt]₀` on `ℝ^{m+1}`; on a
homogeneous `u` of degree `k` the integrand is `t^{m+k−2} D̄u(x) x`, so the integral is
`V/(k + m − 1)`, with `m = n`. -/
def ckHarmonicLift (k : ℕ) (u : MvPolynomial (Option (Fin n)) ℝ) : CKPolynomial n :=
  CKPolynomial.ofMvPolynomial u +
    ((k : ℝ) + n - 1)⁻¹ •
      (ckConjugateDirac (CKPolynomial.ofMvPolynomial u) * ckPosition n -
        CKPolynomial.ofMvPolynomial
          (ckScalarPart n (ckConjugateDirac (CKPolynomial.ofMvPolynomial u) * ckPosition n)))

/-- **The scalar part of the lift is `u`**, for every `u` and `k`. -/
@[simp]
theorem ckScalarPart_ckHarmonicLift (k : ℕ) (u : MvPolynomial (Option (Fin n)) ℝ) :
    ckScalarPart n (ckHarmonicLift k u) = u := by
  rw [ckHarmonicLift, map_add, map_smul, map_sub, ckScalarPart_ofMvPolynomial,
    ckScalarPart_ofMvPolynomial, sub_self, smul_zero, add_zero]

/-- `D (r u) = r D u` for a scalar `u`. -/
theorem ckDirac_ofMvPolynomial_smul (r : ℝ) (u : MvPolynomial (Option (Fin n)) ℝ) :
    ckDirac (CKPolynomial.ofMvPolynomial (r • u)) =
      r • ckDirac (CKPolynomial.ofMvPolynomial u) := by
  rw [ckDirac_ofMvPolynomial, ckDirac_ofMvPolynomial]
  simp only [Derivation.map_smul, CKPolynomial.ofMvPolynomial, CKPolynomial.tmul,
    TensorProduct.tmul_smul, Finset.smul_sum, smul_add]

/-- The Dirac image of the lift, for a harmonic `u` homogeneous of degree `k`:
`D f = (1 − (k + n − 1)/(k + n − 1)) D u`. -/
theorem ckDirac_ckHarmonicLift {k : ℕ} {u : MvPolynomial (Option (Fin n)) ℝ}
    (hu : u.IsHomogeneous k) (hΔ : ∑ v, pderiv v (pderiv v u) = 0) :
    ckDirac (ckHarmonicLift k u) =
      (1 - ((k : ℝ) + n - 1)⁻¹ * ((k : ℝ) + n - 1)) •
        ckDirac (CKPolynomial.ofMvPolynomial u) := by
  have hE : ∑ v, X v * pderiv v u = (k : ℝ) • u := by
    rw [hu.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]
  have h1 := ckDirac_ckConjugateDirac_mul_ckPosition u
  have h0 : CKPolynomial.ofMvPolynomial (0 : MvPolynomial (Option (Fin n)) ℝ) = 0 :=
    TensorProduct.tmul_zero _ _
  rw [ckLaplacian_ofMvPolynomial, hΔ, h0, zero_mul, zero_add] at h1
  rw [ckHarmonicLift, ckScalarPart_ckConjugateDirac_mul_ckPosition, hE, ckDirac_add,
    ckDirac_real_smul, ← ckDiracRealLinearMap_apply (_ - _), map_sub, ckDiracRealLinearMap_apply,
    ckDiracRealLinearMap_apply, h1, ckDirac_ofMvPolynomial_smul]
  module

/-- **The lift is CK-monogenic** when `k + n − 1 ≠ 0`. -/
theorem ckDirac_ckHarmonicLift_eq_zero {k : ℕ} {u : MvPolynomial (Option (Fin n)) ℝ}
    (hu : u.IsHomogeneous k) (hΔ : ∑ v, pderiv v (pderiv v u) = 0)
    (hk : (k : ℝ) + n - 1 ≠ 0) :
    ckDirac (ckHarmonicLift k u) = 0 := by
  rw [ckDirac_ckHarmonicLift hu hΔ, inv_mul_cancel₀ hk, sub_self, zero_smul]

/-! ### Every harmonic polynomial -/

/-- The lift of an arbitrary polynomial, degree by degree: the source's radial integral
`∫₀¹ t^{m−1} D̄u(tx) x dt` acts on the component of degree `d` as `1/(d + m − 1)`. -/
def ckHarmonicLiftAll (u : MvPolynomial (Option (Fin n)) ℝ) : CKPolynomial n :=
  ∑ d ∈ Finset.range (u.totalDegree + 1), ckHarmonicLift d (homogeneousComponent d u)

/-- The scalar part of the degree-by-degree lift is `u`. -/
@[simp]
theorem ckScalarPart_ckHarmonicLiftAll (u : MvPolynomial (Option (Fin n)) ℝ) :
    ckScalarPart n (ckHarmonicLiftAll u) = u := by
  rw [ckHarmonicLiftAll, map_sum]
  simp only [ckScalarPart_ckHarmonicLift]
  exact sum_homogeneousComponent u

/-- **Every harmonic polynomial on `ℝ^{n+1}` is the scalar part of a CK-monogenic polynomial**
([BDS82, 8.6, Proposition, p. 48], on polynomials), for `n ≥ 1`: `ckHarmonicLiftAll u` is one.
For `n = 0` it fails (`not_exists_ckDirac_eq_zero_ckScalarPart_eq_X`). -/
theorem ckDirac_ckHarmonicLiftAll (hn : 1 ≤ n) {u : MvPolynomial (Option (Fin n)) ℝ}
    (hΔ : ∑ v, pderiv v (pderiv v u) = 0) :
    ckDirac (ckHarmonicLiftAll u) = 0 := by
  rw [ckHarmonicLiftAll, ← ckDiracRealLinearMap_apply, map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [ckDiracRealLinearMap_apply]
  have hd := sum_pderiv_pderiv_homogeneousComponent hΔ d
  by_cases hk : (d : ℝ) + n - 1 = 0
  · have hd0 : d = 0 := by
      have : (d : ℝ) + n = 1 := by linarith
      have h' : d + n = 1 := by exact_mod_cast this
      omega
    subst hd0
    rw [ckDirac_ckHarmonicLift (homogeneousComponent_isHomogeneous 0 u) hd,
      ckDirac_ofMvPolynomial]
    simp [CKPolynomial.ofMvPolynomial]
  · exact ckDirac_ckHarmonicLift_eq_zero (homogeneousComponent_isHomogeneous d u) hd hk

/-- The existence statement of [BDS82, 8.6] on polynomials. -/
theorem exists_ckDirac_eq_zero_ckScalarPart_eq (hn : 1 ≤ n) {u : MvPolynomial (Option (Fin n)) ℝ}
    (hΔ : ∑ v, pderiv v (pderiv v u) = 0) :
    ∃ f : CKPolynomial n, ckDirac f = 0 ∧ ckScalarPart n f = u :=
  ⟨ckHarmonicLiftAll u, ckDirac_ckHarmonicLiftAll hn hΔ, ckScalarPart_ckHarmonicLiftAll u⟩

/-! ### Sharpness: `n = 0` -/

/-- The scalar part commutes with differentiation. -/
theorem ckScalarPart_ckPartialDerivative (v : Option (Fin n)) (f : CKPolynomial n) :
    ckScalarPart n (ckPartialDerivative v f) = pderiv v (ckScalarPart n f) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change ckScalarPart n (ckPartialDerivative v (CKPolynomial.tmul a p)) =
        pderiv v (ckScalarPart n (CKPolynomial.tmul a p))
      rw [ckPartialDerivative_tmul, ckScalarPart_tmul, ckScalarPart_tmul, Derivation.map_smul]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]

/-- **For `n = 0` the proposition fails**: on `ℝ¹` the CK operator is `∂₀`, so a monogenic
polynomial is constant and so is its scalar part, while `x₀` is harmonic. -/
theorem not_exists_ckDirac_eq_zero_ckScalarPart_eq_X :
    ¬ ∃ f : CKPolynomial 0, ckDirac f = 0 ∧ ckScalarPart 0 f = X none := by
  rintro ⟨f, hf, hs⟩
  have hD : ckDirac f = ckTimeDerivative f := by
    rw [ckDirac, ckSpatialDirac_eq_sum, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have h := congrArg (ckScalarPart 0) (hD ▸ hf)
  rw [ckTimeDerivative, ckScalarPart_ckPartialDerivative, hs, pderiv_X_self, map_zero] at h
  exact one_ne_zero h

end CliffordAnalysis
