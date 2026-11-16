/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.FischerScalarPart
public import CliffordAnalysis.Polynomial.Angular
public import CliffordAnalysis.Polynomial.OperatorRelations

/-!
# Harmonic scalar parts for the Dirac operator on `ℝⁿ`

[BDS82, 8.6, Proposition, p. 48] shows that every real harmonic function on `ℝ^{m+1}` is the
scalar part of a left monogenic one, for the Cauchy–Riemann operator `∂₀ + ∑ eᵢ∂ᵢ`; its
polynomial form in the CK setting is `CK/HarmonicScalarPart.lean`.  No source states the analogue
for the library's main operator `D = ∑ eᵢ∂ᵢ` on `ℝⁿ`.  It is proved here.

For a real harmonic `u` homogeneous of degree `k`, with `U = 1 ⊗ u` and `V = x · DU`:

* `D V = −(2k + n − 2) DU` (`polynomialDirac_polynomialPosition_polynomialDirac_ofMvPolynomial`),
  from `DX + XD = −2E − n`, `D² = −Δ` and `[E, D] = −D` (`polynomialEuler_dirac`);
* `[V]₀ = −∑ⱼ xⱼ∂ⱼu = −k u` (`polynomialScalarPart_polynomialPosition_polynomialDirac`), because
  `[eⱼ eᵢ]₀ = −δᵢⱼ`.

So `f = U + (V − [V]₀)/(k + n − 2)` (`harmonicLift`) has `[f]₀ = u` and
`D f = (1 − (k + n − 2)/(k + n − 2)) DU`, the `ℝⁿ` counterpart of the source's
`f = u + (V − [V]₀)/(k + m − 1)`.  The denominator vanishes only for `(k, n) = (0, 2)`, where `u` is
constant, for `n = 0`, where there are no derivatives, and for `(k, n) = (1, 1)`.  Lifting one
homogeneous component at a time (`harmonicLiftAll`), **every harmonic polynomial on `ℝⁿ` is the
scalar part of a monogenic one for `n ≠ 1`**
(`exists_polynomialDirac_eq_zero_polynomialScalarPart_eq`).

The exception is genuine: on `ℝ¹`, `D = e₁∂₁`, a monogenic polynomial is constant, and `x₁` is
harmonic (`not_exists_polynomialDirac_eq_zero_polynomialScalarPart_eq_X`).  In both settings the
statement fails exactly in total dimension one: `ℝ^{n+1}` with `n = 0` for the CK operator, `ℝⁿ`
with `n = 1` here.

The generator identities `[eᵢ]₀ = 0`, `[eᵢ e_j]₀ = −δᵢⱼ` and the homogeneous-component lemmas
are stated here and used by the CK version too.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open MvPolynomial

variable {n : ℕ}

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

/-! ### Generator identities -/

/-- `[eᵢ]₀ = 0`. -/
@[simp]
theorem cliffordScalarCoord_euclideanCliffordGenerator (i : Fin n) :
    cliffordScalarCoord n (euclideanCliffordGenerator i) = 0 := by
  rw [euclideanCliffordGenerator, ← euclideanCliffordMonomial_singleton,
    cliffordScalarCoord_euclideanCliffordMonomial]
  simp

/-- `[eᵢ e_j]₀ = −δᵢⱼ`. -/
theorem cliffordScalarCoord_euclideanCliffordGenerator_mul (i j : Fin n) :
    cliffordScalarCoord n (euclideanCliffordGenerator i * euclideanCliffordGenerator j) =
      if i = j then -1 else 0 := by
  split_ifs with h
  · subst h
    rw [euclideanCliffordGenerator_sq, map_neg, cliffordScalarCoord_one]
  · rw [euclideanCliffordGenerator, euclideanCliffordGenerator,
      ← euclideanCliffordMonomial_singleton, ← euclideanCliffordMonomial_singleton,
      cliffordScalarCoord_euclideanCliffordMonomial_mul, ite_eq_right_iff.mpr]
    intro h'
    exact absurd (Finset.singleton_inj.mp h') h

/-! ### Homogeneous components -/

/-- Differentiation lowers the homogeneous components by one: `∂ᵢ (p_{d+1}) = (∂ᵢ p)_d`. -/
theorem pderiv_homogeneousComponent_succ {σ : Type*} (i : σ) (d : ℕ) (p : MvPolynomial σ ℝ) :
    pderiv i (homogeneousComponent (d + 1) p) = homogeneousComponent d (pderiv i p) := by
  classical
  ext m
  simp only [coeff_pderiv, coeff_homogeneousComponent, map_add, Finsupp.degree_single,
    add_left_inj]
  split_ifs <;> simp

/-- A constant has zero derivative. -/
theorem pderiv_homogeneousComponent_zero {σ : Type*} (i : σ) (p : MvPolynomial σ ℝ) :
    pderiv i (homogeneousComponent 0 p) = 0 := by
  rw [homogeneousComponent_zero, pderiv_C]

/-- **The homogeneous components of a harmonic polynomial are harmonic.** -/
theorem sum_pderiv_pderiv_homogeneousComponent {σ : Type*} [Fintype σ] {u : MvPolynomial σ ℝ}
    (hΔ : ∑ v, pderiv v (pderiv v u) = 0) (d : ℕ) :
    ∑ v, pderiv v (pderiv v (homogeneousComponent d u)) = 0 := by
  rcases d with _ | _ | d
  · simp
  · simp [pderiv_homogeneousComponent_succ]
  · simp only [pderiv_homogeneousComponent_succ, ← map_sum, hΔ, map_zero]

/-! ### The Dirac operator on a scalar polynomial -/

/-- The Dirac operator as `∑ᵢ eᵢ ∂ᵢ` with the named generators; true by `rfl`. -/
theorem polynomialDirac_eq_sum_generator (f : CliffordPolynomial n) :
    polynomialDirac f = ∑ i, euclideanCliffordGenerator i • polynomialPartialDerivative i f :=
  rfl

/-! ### The Dirac image and the scalar part of `x · Du` -/

/-- `D (1 ⊗ u) = ∑ᵢ eᵢ ⊗ ∂ᵢ u`. -/
theorem polynomialDirac_ofMvPolynomial (u : MvPolynomial (Fin n) ℝ) :
    polynomialDirac (CliffordPolynomial.ofMvPolynomial u) =
      ∑ i, CliffordPolynomial.tmul (euclideanCliffordGenerator i) (pderiv i u) := by
  rw [polynomialDirac_eq_sum_generator]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polynomialPartialDerivative_ofMvPolynomial]
  change _ • ((1 : EuclideanCliffordAlgebra n) ⊗ₜ[ℝ] pderiv i u) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **`[x · Du]₀ = −∑ⱼ xⱼ ∂ⱼ u`** for a scalar `u`. -/
theorem polynomialScalarPart_polynomialPosition_polynomialDirac (u : MvPolynomial (Fin n) ℝ) :
    polynomialScalarPart n
        (polynomialPosition (polynomialDirac (CliffordPolynomial.ofMvPolynomial u))) =
      -∑ j, X j * pderiv j u := by
  classical
  have hX : ∀ (a : EuclideanCliffordAlgebra n) (p : MvPolynomial (Fin n) ℝ),
      polynomialPositionLinearMap (CliffordPolynomial.tmul a p) =
        ∑ j, CliffordPolynomial.tmul (euclideanCliffordGenerator j * a) (X j * p) :=
    fun a p => polynomialPosition_tmul a p
  rw [polynomialDirac_ofMvPolynomial]
  change polynomialScalarPart n (polynomialPositionLinearMap _) = _
  simp only [map_sum, hX, polynomialScalarPart_tmul,
    cliffordScalarCoord_euclideanCliffordGenerator_mul, ite_smul, neg_smul, one_smul, zero_smul]
  simp [Finset.sum_ite_eq', Finset.sum_neg_distrib]

/-- **`D (x · Du) = −(2k + n − 2) Du`** for a harmonic `u` homogeneous of degree `k`. -/
theorem polynomialDirac_polynomialPosition_polynomialDirac_ofMvPolynomial {k : ℕ}
    {u : MvPolynomial (Fin n) ℝ} (hu : u.IsHomogeneous k) (hΔ : scalarLaplacian u = 0) :
    polynomialDirac
        (polynomialPosition (polynomialDirac (CliffordPolynomial.ofMvPolynomial u))) =
      -((2 * (k : ℝ) + n - 2) • polynomialDirac (CliffordPolynomial.ofMvPolynomial u)) := by
  set U := CliffordPolynomial.ofMvPolynomial u
  have hU : U ∈ homogeneousCliffordSubmodule n k :=
    CliffordPolynomial.ofMvPolynomial_mem_homogeneous hu
  have hDD : polynomialDirac (polynomialDirac U) = 0 := by
    rw [polynomialDirac_sq, polynomialLaplacian_ofMvPolynomial, hΔ]
    simp [CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.tmul]
  have hE : polynomialEuler (polynomialDirac U) = ((k : ℝ) - 1) • polynomialDirac U := by
    rw [polynomialEuler_dirac, polynomialEuler_eq_nsmul_of_mem_homogeneous hU,
      ← Nat.cast_smul_eq_nsmul ℝ, ← polynomialDiracLinearMap_apply, map_smul,
      polynomialDiracLinearMap_apply]
    module
  have h := polynomialDirac_polynomialPosition_anticomm (polynomialDirac U)
  rw [hDD, hE, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at h
  have h0 : polynomialPosition (0 : CliffordPolynomial n) = 0 :=
    map_zero polynomialPositionLinearMap
  rw [h0, add_zero] at h
  rw [h]
  push_cast
  module

/-! ### The lift -/

/-- The lift of a harmonic `u` homogeneous of degree `k`: `f = u + (V − [V]₀)/(k + n − 2)` with
`V = x · Du`, the `ℝⁿ` counterpart of [BDS82, 8.6]'s `u + (V − [V]₀)/(k + m − 1)`. -/
def harmonicLift (k : ℕ) (u : MvPolynomial (Fin n) ℝ) : CliffordPolynomial n :=
  CliffordPolynomial.ofMvPolynomial u +
    ((k : ℝ) + n - 2)⁻¹ •
      (polynomialPosition (polynomialDirac (CliffordPolynomial.ofMvPolynomial u)) -
        CliffordPolynomial.ofMvPolynomial (polynomialScalarPart n
          (polynomialPosition (polynomialDirac (CliffordPolynomial.ofMvPolynomial u)))))

/-- **The scalar part of the lift is `u`**, for every `u` and `k`. -/
@[simp]
theorem polynomialScalarPart_harmonicLift (k : ℕ) (u : MvPolynomial (Fin n) ℝ) :
    polynomialScalarPart n (harmonicLift k u) = u := by
  rw [harmonicLift, map_add, map_smul, map_sub, polynomialScalarPart_ofMvPolynomial,
    polynomialScalarPart_ofMvPolynomial, sub_self, smul_zero, add_zero]

/-- `D (1 ⊗ r u) = r D (1 ⊗ u)`. -/
theorem polynomialDirac_ofMvPolynomial_smul (r : ℝ) (u : MvPolynomial (Fin n) ℝ) :
    polynomialDirac (CliffordPolynomial.ofMvPolynomial (r • u)) =
      r • polynomialDirac (CliffordPolynomial.ofMvPolynomial u) := by
  rw [polynomialDirac_ofMvPolynomial, polynomialDirac_ofMvPolynomial]
  simp only [Derivation.map_smul, CliffordPolynomial.tmul, TensorProduct.tmul_smul,
    Finset.smul_sum]

/-- The Dirac image of the lift, for a harmonic `u` homogeneous of degree `k`:
`D f = (1 − (k + n − 2)/(k + n − 2)) D u`. -/
theorem polynomialDirac_harmonicLift {k : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hu : u.IsHomogeneous k) (hΔ : scalarLaplacian u = 0) :
    polynomialDirac (harmonicLift k u) =
      (1 - ((k : ℝ) + n - 2)⁻¹ * ((k : ℝ) + n - 2)) •
        polynomialDirac (CliffordPolynomial.ofMvPolynomial u) := by
  have hE : -∑ j, X j * pderiv j u = (-(k : ℝ)) • u := by
    rw [hu.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℝ, neg_smul]
  rw [harmonicLift, polynomialScalarPart_polynomialPosition_polynomialDirac, hE,
    ← polynomialDiracLinearMap_apply, map_add, map_smul, map_sub, polynomialDiracLinearMap_apply,
    polynomialDiracLinearMap_apply, polynomialDiracLinearMap_apply,
    polynomialDirac_polynomialPosition_polynomialDirac_ofMvPolynomial hu hΔ,
    polynomialDirac_ofMvPolynomial_smul]
  module

/-- **The lift is monogenic** when `k + n − 2 ≠ 0`. -/
theorem polynomialDirac_harmonicLift_eq_zero {k : ℕ} {u : MvPolynomial (Fin n) ℝ}
    (hu : u.IsHomogeneous k) (hΔ : scalarLaplacian u = 0) (hk : (k : ℝ) + n - 2 ≠ 0) :
    polynomialDirac (harmonicLift k u) = 0 := by
  rw [polynomialDirac_harmonicLift hu hΔ, inv_mul_cancel₀ hk, sub_self, zero_smul]

/-! ### Every harmonic polynomial, for `n ≠ 1` -/

/-- The lift of an arbitrary polynomial, one homogeneous component at a time. -/
def harmonicLiftAll (u : MvPolynomial (Fin n) ℝ) : CliffordPolynomial n :=
  ∑ d ∈ Finset.range (u.totalDegree + 1), harmonicLift d (homogeneousComponent d u)

/-- The scalar part of the degree-by-degree lift is `u`. -/
@[simp]
theorem polynomialScalarPart_harmonicLiftAll (u : MvPolynomial (Fin n) ℝ) :
    polynomialScalarPart n (harmonicLiftAll u) = u := by
  rw [harmonicLiftAll, map_sum]
  simp only [polynomialScalarPart_harmonicLift]
  exact sum_homogeneousComponent u

/-- **Every harmonic polynomial on `ℝⁿ` is the scalar part of a monogenic polynomial**, for
`n ≠ 1`: `harmonicLiftAll u` is one.  For `n = 1` it fails
(`not_exists_polynomialDirac_eq_zero_polynomialScalarPart_eq_X`). -/
theorem polynomialDirac_harmonicLiftAll (hn : n ≠ 1) {u : MvPolynomial (Fin n) ℝ}
    (hΔ : scalarLaplacian u = 0) :
    polynomialDirac (harmonicLiftAll u) = 0 := by
  rw [harmonicLiftAll, ← polynomialDiracLinearMap_apply, map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [polynomialDiracLinearMap_apply]
  have hd : scalarLaplacian (homogeneousComponent d u) = 0 := by
    rw [scalarLaplacian_apply] at hΔ ⊢
    exact sum_pderiv_pderiv_homogeneousComponent hΔ d
  by_cases hk : (d : ℝ) + n - 2 = 0
  · rw [polynomialDirac_harmonicLift (homogeneousComponent_isHomogeneous d u) hd,
      polynomialDirac_ofMvPolynomial]
    have hdn : d + n = 2 := by exact_mod_cast (by linarith : (d : ℝ) + n = 2)
    have hzero : ∀ i : Fin n, pderiv i (homogeneousComponent d u) = 0 := by
      intro i
      rcases Nat.eq_zero_or_pos n with h0 | _
      · exact (Fin.elim0 (h0 ▸ i))
      · have hd0 : d = 0 := by omega
        subst hd0
        exact pderiv_homogeneousComponent_zero i u
    simp [hzero, CliffordPolynomial.tmul]
  · exact polynomialDirac_harmonicLift_eq_zero (homogeneousComponent_isHomogeneous d u) hd hk

/-- The existence statement: the `ℝⁿ` analogue of [BDS82, 8.6], for `n ≠ 1`. -/
theorem exists_polynomialDirac_eq_zero_polynomialScalarPart_eq (hn : n ≠ 1)
    {u : MvPolynomial (Fin n) ℝ} (hΔ : scalarLaplacian u = 0) :
    ∃ f : CliffordPolynomial n, PolynomialMonogenic f ∧ polynomialScalarPart n f = u :=
  ⟨harmonicLiftAll u, polynomialDirac_harmonicLiftAll hn hΔ, polynomialScalarPart_harmonicLiftAll u⟩

/-! ### Sharpness: `n = 1` -/

/-- The scalar part commutes with differentiation. -/
theorem polynomialScalarPart_polynomialPartialDerivative (i : Fin n) (f : CliffordPolynomial n) :
    polynomialScalarPart n (polynomialPartialDerivative i f) =
      pderiv i (polynomialScalarPart n f) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change polynomialScalarPart n (polynomialPartialDerivative i (CliffordPolynomial.tmul a p)) =
        pderiv i (polynomialScalarPart n (CliffordPolynomial.tmul a p))
      rw [polynomialPartialDerivative_tmul, polynomialScalarPart_tmul, polynomialScalarPart_tmul,
        Derivation.map_smul]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]

/-- **For `n = 1` the statement fails**: on `ℝ¹`, `D = e₁∂₁`, so a monogenic polynomial is
constant and so is its scalar part, while `x₁` is harmonic. -/
theorem not_exists_polynomialDirac_eq_zero_polynomialScalarPart_eq_X :
    ¬ ∃ f : CliffordPolynomial 1,
      PolynomialMonogenic f ∧ polynomialScalarPart 1 f = (X 0 : MvPolynomial (Fin 1) ℝ) := by
  rintro ⟨f, hf, hs⟩
  have hD : polynomialDirac f =
      euclideanCliffordGenerator (0 : Fin 1) • polynomialPartialDerivative 0 f := by
    rw [polynomialDirac_eq_sum_generator, Fin.sum_univ_one]
  have h0 : polynomialPartialDerivative 0 f = 0 := by
    have hf' : euclideanCliffordGenerator (0 : Fin 1) • polynomialPartialDerivative 0 f = 0 :=
      hD ▸ hf
    have h := congrArg (euclideanCliffordGenerator (0 : Fin 1) • ·) hf'
    simpa [smul_smul, euclideanCliffordGenerator_sq] using h
  have h := congrArg (polynomialScalarPart 1) h0
  rw [polynomialScalarPart_polynomialPartialDerivative, hs, pderiv_X_self, map_zero] at h
  exact one_ne_zero h

/-- `x₁` is harmonic on `ℝ¹`. -/
theorem scalarLaplacian_X_zero : scalarLaplacian (X 0 : MvPolynomial (Fin 1) ℝ) = 0 := by
  rw [scalarLaplacian_apply]
  simp

end CliffordAnalysis
