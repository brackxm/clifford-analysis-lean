/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphericalDiracL2

/-!
# The Casimir operators

[DSS92, II.1.11] builds the Casimir operators of the representations `H f(x) = f(s̄ x s)` and
`L f(x) = s f(s̄ x s)` of `Spin(n)` from the orthonormal basis `½ eᵢ eⱼ` of the bivectors:
`dH(½ eᵢ eⱼ) = −L_{ij}` with `L_{ij} = xᵢ ∂ⱼ − xⱼ ∂ᵢ`, and `dL(½ eᵢ eⱼ) = −L_{ij} + ½ eᵢ eⱼ`. Here
`n` is the dimension of the source's `ℝ^{m+1}`, `n = m + 1`.

## Main results

* `sum_scalarAngularMomentum_sq`, `polynomialCasimirH_eq` — **`C_B(H) = ∑_{i<j} L_{ij}² = Δ_S`**
  [DSS92, II.1.11.3, Theorem 1 (i)], on real and on Clifford-valued polynomials, from the pairwise
  expansion of `L_{ij}²` and `E² = E + ∑ᵢⱼ xᵢ xⱼ ∂ᵢ ∂ⱼ`.
* `polynomialAngular_eq_sum` — **`Γ = −∑_{i<j} eᵢ eⱼ L_{ij}`**, from `x D = −E + ∑_{i<j} eᵢ eⱼ L_{ij}`.
* `polynomialCasimirL_eq` — **`C_B(L) = Δ_S + Γ − n(n − 1)/8`** [DSS92, II.1.11.3, Theorem 1 (ii)]:
  `dL(½ eᵢ eⱼ)² = L_{ij}² − eᵢ eⱼ L_{ij} − ¼` and there are `n(n − 1)/2` pairs.
* `polynomialCasimirH_polynomialPositionPower`, `polynomialCasimirL_polynomialPositionPower` — the
  eigenvalues on the monogenic Fischer pieces `xˢ M`: `C_B(L)` is `−k(k + n − 1) − n(n − 1)/8` on
  `M_k` and on `x M_k` alike.
* `sphereCasimirHL2`, `sphereCasimirLL2`, `isSelfAdjoint_sphereCasimirHL2`,
  `isSelfAdjoint_sphereCasimirLL2` — **both are self-adjoint on `L²(σ; Cl_{0,n})`**, diagonal along
  `⨁̂ M_k ⊕ ⨁̂ ω M_k`, and extend the polynomial operators (`sphereRestrictL2_mem_graph_sphereCasimirHL2`,
  `sphereRestrictL2_mem_graph_sphereCasimirLL2`, `n ≥ 1`); `M(k) = M_k ⊕ ω M_k` is an eigenspace of
  `C_B(L)` and `H(k)` one of `C_B(H)` [DSS92, II.1.11.3, Theorem 2 (i), (ii)].
* `mem_graph_sphereCasimirHL2_iff`, `mem_graph_sphereCasimirLL2_iff` — **the identities as unbounded
  operators** on `L²(σ; Cl_{0,n})`, `n ≥ 1`, domains included: `Δ_S = C_B(H) = ((n − 2) − Γ) Γ` and
  `C_B(L) = Δ_S + Γ − n(n − 1)/8`, through the eigenvalues, which bound one another
  (`mem_diagonalDomain_of_abs_le`).

## What is not here

The irreducibility of `Spin(n)` on `M_k` (its commutant is in `Spherical/MonogenicCommutant.lean`).
The generators `dH`, `dL` are derived as derivatives of
the actions, and the commutation of the Casimir operators with the actions is proved, in
`Spherical/Spin/SpinGenerator.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-! ## Sums over pairs `i < j` -/

/-- A double sum over `Fin n` split into the diagonal and the pairs `i < j`. -/
theorem sum_sum_eq_sum_diag_add_sum_Ioi {M : Type*} [AddCommMonoid M] (g : Fin n → Fin n → M) :
    ∑ i, ∑ j, g i j = ∑ i, g i i + ∑ i, ∑ j ∈ Finset.Ioi i, (g i j + g j i) := by
  have hsplit : ∀ i, ∑ j, g i j =
      g i i + (∑ j ∈ Finset.Ioi i, g i j + ∑ j ∈ Finset.Iio i, g i j) := by
    intro i
    rw [← Finset.sum_union (Finset.disjoint_left.2 fun j hj hj' =>
      absurd ((Finset.mem_Ioi.1 hj).trans (Finset.mem_Iio.1 hj')) (lt_irrefl _)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine congrArg _ (Finset.sum_congr (by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio]
      exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩) fun _ _ => rfl)
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 2
  rw [Finset.sum_comm' (s' := fun j => Finset.Ioi j) (t' := Finset.univ) (fun i j => by simp)]

/-- A double sum of a symmetric family vanishing on the diagonal is twice its sum over `i < j`. -/
theorem sum_sum_eq_two_smul_sum_Ioi {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → M)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 • ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  rw [sum_sum_eq_sum_diag_add_sum_Ioi]
  simp only [hdiag, Finset.sum_const_zero, zero_add, Finset.smul_sum, two_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm j i]

/-! ## The angular momentum operators on real polynomials -/

/-- The **angular momentum operator** `L_{ij} = xᵢ ∂ⱼ − xⱼ ∂ᵢ` on real polynomials
[DSS92, II.1.11.2, (1.36), p. 210]. -/
def scalarAngularMomentum (i j : Fin n) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  (LinearMap.mulLeft ℝ (X i)).comp (pderiv j).toLinearMap -
    (LinearMap.mulLeft ℝ (X j)).comp (pderiv i).toLinearMap

theorem scalarAngularMomentum_apply (i j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    scalarAngularMomentum i j p = X i * pderiv j p - X j * pderiv i p :=
  rfl

/-- `∂ⱼ (xᵢ q) = xᵢ ∂ⱼ q + δᵢⱼ q`. -/
theorem pderiv_X_mul (i j : Fin n) (q : MvPolynomial (Fin n) ℝ) :
    pderiv j (X i * q) = X i * pderiv j q + if i = j then q else 0 := by
  classical
  rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- `L_{ij}² p`, expanded. -/
theorem scalarAngularMomentum_sq (i j : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    scalarAngularMomentum i j (scalarAngularMomentum i j p) =
      X i ^ 2 * pderiv j (pderiv j p) + X j ^ 2 * pderiv i (pderiv i p) -
        2 * (X i * X j * pderiv i (pderiv j p)) - X i * pderiv i p - X j * pderiv j p +
        if i = j then 2 * (X i * pderiv i p) else 0 := by
  simp only [scalarAngularMomentum_apply, map_sub, pderiv_X_mul]
  rw [mvPolynomial_pderiv_comm j i p]
  by_cases h : i = j
  · subst h; simp only [ite_true]; ring
  · simp only [h, Ne.symm h, ite_false, ite_true]; ring

/-- `E² p = E p + ∑ᵢⱼ xᵢ xⱼ ∂ᵢ ∂ⱼ p`. -/
theorem scalarEuler_scalarEuler (p : MvPolynomial (Fin n) ℝ) :
    scalarEuler n (scalarEuler n p) =
      scalarEuler n p + ∑ i, ∑ j, X i * X j * pderiv i (pderiv j p) := by
  classical
  simp only [scalarEuler_apply, map_sum, pderiv_X_mul, mul_add]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by aesop) (by simp)]
    simp
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mvPolynomial_pderiv_comm i j]
    ring

/-- **`Δ_S = ∑_{i<j} L_{ij}²`** on real polynomials [DSS92, II.1.11.3, Theorem 1 (i), p. 211]:
the Casimir operator of the representation `H` of `Spin(n)` is the Laplace–Beltrami operator. -/
theorem sum_scalarAngularMomentum_sq (p : MvPolynomial (Fin n) ℝ) :
    ∑ i, ∑ j ∈ Finset.Ioi i, scalarAngularMomentum i j (scalarAngularMomentum i j p) =
      scalarLaplaceBeltrami n p := by
  classical
  have h2 : (2 : MvPolynomial (Fin n) ℝ) ≠ 0 := by
    rw [show (2 : MvPolynomial (Fin n) ℝ) = C 2 from rfl, Ne, C_eq_zero]; norm_num
  have hsum := sum_sum_eq_two_smul_sum_Ioi
    (fun i j => scalarAngularMomentum i j (scalarAngularMomentum i j p))
    (fun i j => by
      simp only [scalarAngularMomentum_apply, map_sub]
      ring)
    (fun i => by simp [scalarAngularMomentum_apply])
  rw [two_smul, ← two_mul] at hsum
  refine mul_left_cancel₀ h2 ?_
  rw [← hsum]
  simp only [scalarAngularMomentum_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [scalarLaplaceBeltrami, scalarRadiusSquared, scalarLaplacian_apply, map_add, map_smul,
    scalarEuler_scalarEuler, Finset.sum_mul_sum]
  simp only [← Finset.mul_sum, scalarEuler_apply]
  rw [Finset.sum_comm (f := fun i j => X j ^ 2 * pderiv i (pderiv i p))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hA : ∑ y, ∑ x, X y ^ 2 * pderiv x (pderiv x p) =
      ∑ x, X x ^ 2 * ∑ i, pderiv i (pderiv i p) := by
    simp only [Finset.mul_sum]
  have hC : ∑ x, X x * ((n : MvPolynomial (Fin n) ℝ) * pderiv x p) =
      (n : MvPolynomial (Fin n) ℝ) * ∑ x, X x * pderiv x p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hA, hC, smul_eq_C_mul, map_sub, map_natCast, map_ofNat]
  ring

/-! ## The angular momentum operators on Clifford polynomials -/

/-- `L_{ij}` on Clifford-valued polynomials, acting on the scalar factor. -/
def polynomialAngularMomentum (i j : Fin n) :
    CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n)
    (scalarAngularMomentum i j)

@[simp]
theorem polynomialAngularMomentum_tmul (i j : Fin n) (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    polynomialAngularMomentum i j (CliffordPolynomial.tmul a p) =
      CliffordPolynomial.tmul a (scalarAngularMomentum i j p) :=
  rfl

/-- **`Δ_S = ∑_{i<j} L_{ij}²`** on Clifford-valued polynomials, coefficientwise. -/
theorem sum_polynomialAngularMomentum_sq (f : CliffordPolynomial n) :
    ∑ i, ∑ j ∈ Finset.Ioi i, polynomialAngularMomentum i j (polynomialAngularMomentum i j f) =
      polynomialLaplaceBeltrami f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
    change _ = polynomialLaplaceBeltrami (CliffordPolynomial.tmul a p)
    simp only [polynomialAngularMomentum_tmul, CliffordPolynomial.tmul]
    rw [polynomialLaplaceBeltrami_tmul, ← sum_scalarAngularMomentum_sq, CliffordPolynomial.tmul,
      TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun i _ => (TensorProduct.tmul_sum _ _ _).symm
  | add f g hf hg =>
    rw [← polynomialLaplaceBeltramiLinearMap_apply, map_add, polynomialLaplaceBeltramiLinearMap_apply,
      polynomialLaplaceBeltramiLinearMap_apply, ← hf, ← hg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]; simp only [map_add]

/-- **`Γ = −∑_{i<j} eᵢ eⱼ L_{ij}`** on Clifford-valued polynomials [DSS92, II.1.11.3, p. 211],
from `x D = −E + ∑_{i<j} eᵢ eⱼ L_{ij}`. -/
theorem polynomialAngular_eq_sum (f : CliffordPolynomial n) :
    polynomialAngular f = -∑ i, ∑ j ∈ Finset.Ioi i,
      (euclideanCliffordGenerator i * euclideanCliffordGenerator j) •
        polynomialAngularMomentum i j f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
    change polynomialAngular (CliffordPolynomial.tmul a p) = _
    set e : Fin n → EuclideanCliffordAlgebra n := euclideanCliffordGenerator
    have hD : polynomialDirac (CliffordPolynomial.tmul a p) =
        ∑ j, CliffordPolynomial.tmul (e j * a) (pderiv j p) := by
      rw [polynomialDirac_eq_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [polynomialPartialDerivative_tmul]
      exact TensorProduct.smul_tmul' _ _ _
    have hE : polynomialEuler (CliffordPolynomial.tmul a p) =
        ∑ i, CliffordPolynomial.tmul a (X i * pderiv i p) := by
      rw [polynomialEuler_eq_sum]
      simp only [polynomialPartialDerivative_tmul, polynomialCoordinateMultiplication_tmul]
    have hX : polynomialPosition (∑ j, CliffordPolynomial.tmul (e j * a) (pderiv j p)) =
        ∑ j, ∑ i, CliffordPolynomial.tmul (e i * (e j * a)) (X i * pderiv j p) := by
      rw [show polynomialPosition (∑ j, CliffordPolynomial.tmul (e j * a) (pderiv j p)) =
        polynomialPositionLinearMap (∑ j, CliffordPolynomial.tmul (e j * a) (pderiv j p)) from rfl,
        map_sum]
      exact Finset.sum_congr rfl fun j _ => polynomialPosition_tmul _ _
    have hdiag : ∀ i, CliffordPolynomial.tmul (e i * (e i * a)) (X i * pderiv i p) =
        -CliffordPolynomial.tmul a (X i * pderiv i p) := fun i => by
      rw [← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul]
      exact TensorProduct.neg_tmul _ _
    have hoff : ∀ i, ∀ j ∈ Finset.Ioi i,
        CliffordPolynomial.tmul (e i * (e j * a)) (X i * pderiv j p) +
          CliffordPolynomial.tmul (e j * (e i * a)) (X j * pderiv i p) =
        (e i * e j) • polynomialAngularMomentum i j (CliffordPolynomial.tmul a p) := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_Ioi.1 hj).ne
      have hanti : e j * (e i * a) = -(e i * (e j * a)) := by
        rw [← mul_assoc, ← mul_assoc, eq_neg_iff_add_eq_zero, ← add_mul, add_comm,
          euclideanCliffordGenerator_anticommute hij, zero_mul]
      rw [polynomialAngularMomentum_tmul, scalarAngularMomentum_apply, hanti]
      simp only [CliffordPolynomial.tmul]
      rw [TensorProduct.neg_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_assoc,
        TensorProduct.tmul_sub, sub_eq_add_neg]
    rw [polynomialAngular, hD, hX, hE, Finset.sum_comm, sum_sum_eq_sum_diag_add_sum_Ioi]
    simp only [hdiag, Finset.sum_neg_distrib]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hoff i)]
    abel
  | add f g hf hg =>
    rw [← polynomialAngularLinearMap_apply, map_add, polynomialAngularLinearMap_apply,
      polynomialAngularLinearMap_apply, hf, hg, ← neg_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_add_distrib]; simp only [map_add, smul_add])

/-! ## The Casimir operators -/

/-- The **Casimir operator of `H`**, `C_B(H) = ∑_{i<j} L_{ij}²` [DSS92, II.1.11.2, (1.37),
p. 210], on Clifford-valued polynomials. -/
def polynomialCasimirH (f : CliffordPolynomial n) : CliffordPolynomial n :=
  ∑ i, ∑ j ∈ Finset.Ioi i, polynomialAngularMomentum i j (polynomialAngularMomentum i j f)

/-- The infinitesimal generator `dL(½ eᵢ eⱼ) = −L_{ij} + ½ eᵢ eⱼ` of the representation
`L(s) f = s f(s̄ x s)` [DSS92, II.1.11.2, p. 210]. -/
def polynomialSpinGenerator (i j : Fin n) (f : CliffordPolynomial n) : CliffordPolynomial n :=
  -polynomialAngularMomentum i j f +
    (1 / 2 : ℝ) • ((euclideanCliffordGenerator i * euclideanCliffordGenerator j) • f)

/-- The **Casimir operator of `L`**, `C_B(L) = ∑_{i<j} dL(½ eᵢ eⱼ)²` [DSS92, II.1.11.2, (1.38),
p. 211], on Clifford-valued polynomials. -/
def polynomialCasimirL (f : CliffordPolynomial n) : CliffordPolynomial n :=
  ∑ i, ∑ j ∈ Finset.Ioi i, polynomialSpinGenerator i j (polynomialSpinGenerator i j f)

/-- **`C_B(H) = Δ_S`** [DSS92, II.1.11.3, Theorem 1 (i), p. 211]. -/
theorem polynomialCasimirH_eq (f : CliffordPolynomial n) :
    polynomialCasimirH f = polynomialLaplaceBeltrami f :=
  sum_polynomialAngularMomentum_sq f

/-- The number of pairs `i < j` in `Fin n` is `n (n − 1) / 2`. -/
theorem sum_sum_Ioi_one : ∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, (1 : ℝ) = n * (n - 1) / 2 := by
  have h := sum_sum_eq_two_smul_sum_Ioi (fun i j : Fin n => if i = j then (0 : ℝ) else 1)
    (fun i j => by by_cases h : i = j <;> simp [h, eq_comm]) (fun i => by simp)
  have hIoi : ∀ i : Fin n, ∑ j ∈ Finset.Ioi i, (if i = j then (0 : ℝ) else 1) =
      ∑ _j ∈ Finset.Ioi i, (1 : ℝ) := fun i =>
    Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Ioi.1 hj).ne]
  have hrow : ∀ i : Fin n, ∑ j, (if i = j then (0 : ℝ) else 1) = n - 1 := fun i => by
    have hsub : ∀ j, (if i = j then (0 : ℝ) else 1) = 1 - if i = j then 1 else 0 := fun j => by
      split_ifs <;> ring
    simp only [hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, nsmul_eq_mul, mul_one]
  have htot : ∑ i : Fin n, ∑ j, (if i = j then (0 : ℝ) else 1) = n * (n - 1) := by
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [htot, two_smul] at h
  rw [← Finset.sum_congr rfl fun i _ => hIoi i]
  linarith

/-- `(eᵢ eⱼ)² = −1` for `i ≠ j`. -/
theorem euclideanCliffordGenerator_mul_sq {i j : Fin n} (hij : i ≠ j) :
    euclideanCliffordGenerator i * euclideanCliffordGenerator j *
      (euclideanCliffordGenerator i * euclideanCliffordGenerator j) = -1 := by
  have hanti : euclideanCliffordGenerator j * euclideanCliffordGenerator i =
      -(euclideanCliffordGenerator i * euclideanCliffordGenerator j) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact euclideanCliffordGenerator_anticommute hij)
  calc euclideanCliffordGenerator i * euclideanCliffordGenerator j *
        (euclideanCliffordGenerator i * euclideanCliffordGenerator j)
      = euclideanCliffordGenerator i * (euclideanCliffordGenerator j * euclideanCliffordGenerator i) *
          euclideanCliffordGenerator j := by noncomm_ring
    _ = -1 := by
      rw [hanti]
      simp only [mul_neg, neg_mul, ← mul_assoc, euclideanCliffordGenerator_sq, neg_neg]
      rw [mul_assoc, euclideanCliffordGenerator_sq, one_mul]

/-- **`C_B(L) = Δ_S + Γ − n(n − 1)/8`** [DSS92, II.1.11.3, Theorem 1 (ii), p. 211], with
`n = m + 1`: `dL(½ eᵢ eⱼ)² = L_{ij}² − eᵢ eⱼ L_{ij} − ¼`. -/
theorem polynomialCasimirL_eq (f : CliffordPolynomial n) :
    polynomialCasimirL f = polynomialLaplaceBeltrami f + polynomialAngular f -
      ((n : ℝ) * (n - 1) / 8) • f := by
  have hpair : ∀ i, ∀ j ∈ Finset.Ioi i,
      polynomialSpinGenerator i j (polynomialSpinGenerator i j f) =
        polynomialAngularMomentum i j (polynomialAngularMomentum i j f) -
          (euclideanCliffordGenerator i * euclideanCliffordGenerator j) •
            polynomialAngularMomentum i j f - (1 / 4 : ℝ) • f := by
    intro i j hj
    have hij : i ≠ j := (Finset.mem_Ioi.1 hj).ne
    set c := euclideanCliffordGenerator i * euclideanCliffordGenerator j
    set L := polynomialAngularMomentum i j
    have h1 : L (polynomialSpinGenerator i j f) = -L (L f) + (1 / 2 : ℝ) • (c • L f) := by
      simp only [polynomialSpinGenerator, map_add, map_neg, map_smul, LinearMap.map_smul_of_tower, L, c]
    have h2 : c • polynomialSpinGenerator i j f = -(c • L f) + (1 / 2 : ℝ) • (-f) := by
      simp only [polynomialSpinGenerator, smul_add, smul_neg, L, c]
      rw [smul_comm _ (1 / 2 : ℝ), smul_smul, euclideanCliffordGenerator_mul_sq hij, neg_smul,
        one_smul, smul_neg]
    rw [polynomialSpinGenerator, h1, h2]
    generalize L (L f) = u
    generalize c • L f = v
    module
  rw [polynomialCasimirL, polynomialAngular_eq_sum, ← polynomialCasimirH_eq, polynomialCasimirH]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl (hpair i)]
  simp only [Finset.sum_sub_distrib]
  have hc : ∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, (1 / 4 : ℝ) • f = ((n : ℝ) * (n - 1) / 8) • f := by
    rw [show ((n : ℝ) * (n - 1) / 8) = (1 / 4) * ∑ i : Fin n, ∑ _j ∈ Finset.Ioi i, (1 : ℝ) by
      rw [sum_sum_Ioi_one]; ring]
    simp only [Finset.mul_sum, mul_one, Finset.sum_smul]
  rw [hc]
  abel

/-- `Γ` on the monogenic Fischer piece `xˢ M`, `M ∈ M_k`, and its square. -/
theorem polynomialAngular_polynomialAngular_polynomialPositionPower {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (s : ℕ) :
    polynomialAngular (polynomialAngular (polynomialPositionPower s M)) =
      (if Even s then -(k : ℝ) else (k + n : ℝ) - 1) ^ 2 • polynomialPositionPower s M := by
  rw [polynomialAngular_polynomialPositionPower hM hmono s, ← polynomialAngularLinearMap_apply,
    map_smul, polynomialAngularLinearMap_apply, polynomialAngular_polynomialPositionPower hM hmono s,
    smul_smul, sq]

/-- **The eigenvalues of `C_B(H)`**: `−k(k + n − 2)` on `M_k` and `−(k + 1)(k + n − 1)` on `x M_k`
[DSS92, II.1.11.3, Theorem 2 (ii), p. 212], on every piece `xˢ M`. -/
theorem polynomialCasimirH_polynomialPositionPower {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (s : ℕ) :
    polynomialCasimirH (polynomialPositionPower s M) =
      (if Even s then -((k : ℝ) * (k + n - 2)) else -(((k : ℝ) + 1) * (k + n - 1))) •
        polynomialPositionPower s M := by
  rw [polynomialCasimirH_eq, polynomialLaplaceBeltrami_eq_angular,
    polynomialAngular_polynomialAngular_polynomialPositionPower hM hmono s,
    polynomialAngular_polynomialPositionPower hM hmono s, smul_smul, ← sub_smul]
  congr 1
  split_ifs <;> ring

/-- **The eigenvalue of `C_B(L)`**: `−k(k + n − 1) − n(n − 1)/8` on `M_k` and on `x M_k` alike
[DSS92, II.1.11.3, Theorem 2 (i), p. 212], with `n = m + 1`. -/
theorem polynomialCasimirL_polynomialPositionPower {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (s : ℕ) :
    polynomialCasimirL (polynomialPositionPower s M) =
      (-((k : ℝ) * (k + n - 1)) - (n : ℝ) * (n - 1) / 8) • polynomialPositionPower s M := by
  rw [polynomialCasimirL_eq, polynomialLaplaceBeltrami_eq_angular,
    polynomialAngular_polynomialAngular_polynomialPositionPower hM hmono s,
    polynomialAngular_polynomialPositionPower hM hmono s, smul_smul, ← sub_smul, ← add_smul,
    ← sub_smul]
  congr 1
  split_ifs <;> ring

/-! ## The Casimir operators on `L²(σ; Cl_{0,n})` -/

/-- The eigenvalues of `C_B(H) = Δ_S` on the pieces: `−k(k + n − 2)` on `M_k`,
`−(k + 1)(k + n − 1)` on `ω M_k`. -/
def casimirHEigenvalue (n : ℕ) : ℕ ⊕ ℕ → ℝ
  | .inl k => -((k : ℝ) * (k + n - 2))
  | .inr k => -(((k : ℝ) + 1) * (k + n - 1))

/-- The eigenvalue of `C_B(L)` on the pieces: `−k(k + n − 1) − n(n − 1)/8` on `M_k` and `ω M_k`. -/
def casimirLEigenvalue (n : ℕ) : ℕ ⊕ ℕ → ℝ
  | .inl k => -((k : ℝ) * (k + n - 1)) - (n : ℝ) * (n - 1) / 8
  | .inr k => -((k : ℝ) * (k + n - 1)) - (n : ℝ) * (n - 1) / 8

/-- **`C_B(H)` on `L²(σ; Cl_{0,n})`**, diagonal along `⨁̂ M_k ⊕ ⨁̂ ω M_k`. -/
def sphereCasimirHL2 (n : ℕ) : CliffordSphereL2 n →ₗ.[ℝ] CliffordSphereL2 n :=
  diagonalOperator (sphericalDiracPiece_isHilbertSum (n := n)).OrthogonalFamily (casimirHEigenvalue n)

/-- **`C_B(L)` on `L²(σ; Cl_{0,n})`**, diagonal along `⨁̂ M_k ⊕ ⨁̂ ω M_k`. -/
def sphereCasimirLL2 (n : ℕ) : CliffordSphereL2 n →ₗ.[ℝ] CliffordSphereL2 n :=
  diagonalOperator (sphericalDiracPiece_isHilbertSum (n := n)).OrthogonalFamily (casimirLEigenvalue n)

/-- **`C_B(H)` is self-adjoint** on `L²(σ; Cl_{0,n})` [DSS92, II.1.11.3, Theorem 2, p. 212]. -/
theorem isSelfAdjoint_sphereCasimirHL2 : IsSelfAdjoint (sphereCasimirHL2 n) :=
  isSelfAdjoint_diagonalOperator _ sphericalDiracPiece_isHilbertSum

/-- **`C_B(L)` is self-adjoint** on `L²(σ; Cl_{0,n})` [DSS92, II.1.11.3, Theorem 2, p. 212]. -/
theorem isSelfAdjoint_sphereCasimirLL2 : IsSelfAdjoint (sphereCasimirLL2 n) :=
  isSelfAdjoint_diagonalOperator _ sphericalDiracPiece_isHilbertSum

/-- `C_B(H)` as a linear map on polynomials. -/
def polynomialCasimirHLinearMap (n : ℕ) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  polynomialLaplaceBeltramiLinearMap n

theorem polynomialCasimirHLinearMap_apply (f : CliffordPolynomial n) :
    polynomialCasimirHLinearMap n f = polynomialCasimirH f := by
  rw [polynomialCasimirHLinearMap, polynomialLaplaceBeltramiLinearMap_apply, polynomialCasimirH_eq]

/-- `C_B(L)` as a linear map on polynomials. -/
def polynomialCasimirLLinearMap (n : ℕ) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  polynomialLaplaceBeltramiLinearMap n + polynomialAngularLinearMap -
    ((n : ℝ) * (n - 1) / 8) • LinearMap.id

theorem polynomialCasimirLLinearMap_apply (f : CliffordPolynomial n) :
    polynomialCasimirLLinearMap n f = polynomialCasimirL f := by
  rw [polynomialCasimirL_eq]
  simp [polynomialCasimirLLinearMap, polynomialLaplaceBeltramiLinearMap_apply,
    polynomialAngularLinearMap_apply]

/-- **`C_B(H)` on `L²` extends `C_B(H)` on polynomials**, `n ≥ 1`. -/
theorem sphereRestrictL2_mem_graph_sphereCasimirHL2 (hn : 0 < n) (P : CliffordPolynomial n) :
    (sphereRestrictL2 n P, sphereRestrictL2 n (polynomialCasimirH P)) ∈
      (sphereCasimirHL2 n).graph := by
  rw [← polynomialCasimirHLinearMap_apply]
  refine sphereRestrictL2_mem_graph_diagonalOperator hn _ (casimirHEigenvalue n)
    (fun k s M hM => ?_) P
  have hMs := (mem_homogeneousMonogenicSubmodule _).mp hM
  rw [polynomialCasimirHLinearMap_apply, polynomialCasimirH_polynomialPositionPower hMs.1 hMs.2 s]
  rfl

/-- **`C_B(L)` on `L²` extends `C_B(L)` on polynomials**, `n ≥ 1`. -/
theorem sphereRestrictL2_mem_graph_sphereCasimirLL2 (hn : 0 < n) (P : CliffordPolynomial n) :
    (sphereRestrictL2 n P, sphereRestrictL2 n (polynomialCasimirL P)) ∈
      (sphereCasimirLL2 n).graph := by
  rw [← polynomialCasimirLLinearMap_apply]
  refine sphereRestrictL2_mem_graph_diagonalOperator hn _ (casimirLEigenvalue n)
    (fun k s M hM => ?_) P
  have hMs := (mem_homogeneousMonogenicSubmodule _).mp hM
  rw [polynomialCasimirLLinearMap_apply, polynomialCasimirL_polynomialPositionPower hMs.1 hMs.2 s]
  split_ifs <;> rfl

/-- **`M(k) = M⁺(k) ⊕ M⁻(k)` is an eigenspace of `C_B(L)`** with eigenvalue
`−k(k + n − 1) − n(n − 1)/8` [DSS92, II.1.11.3, Theorem 2 (i), p. 212]. -/
theorem mem_graph_sphereCasimirLL2_of_mem_sphericalMonogenicPairL2 {k : ℕ} {f : CliffordSphereL2 n}
    (hf : f ∈ sphericalMonogenicPairL2 n k) :
    (f, (-((k : ℝ) * (k + n - 1)) - (n : ℝ) * (n - 1) / 8) • f) ∈ (sphereCasimirLL2 n).graph := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
  rw [smul_add, ← Prod.mk_add_mk]
  refine add_mem ?_ ?_
  · rw [LinearPMap.mem_graph_iff]
    exact ⟨⟨a, mem_diagonalDomain_of_mem sphericalDiracPiece_orthogonalFamily _ (j := Sum.inl k) ha⟩,
      rfl, diagonalOperator_of_mem _ _ (j := Sum.inl k) ha⟩
  · rw [LinearPMap.mem_graph_iff]
    exact ⟨⟨b, mem_diagonalDomain_of_mem sphericalDiracPiece_orthogonalFamily _ (j := Sum.inr k) hb⟩,
      rfl, diagonalOperator_of_mem _ _ (j := Sum.inr k) hb⟩

/-- **The Clifford-valued spherical harmonics `H(k)` form an eigenspace of `C_B(H)`** with
eigenvalue `−k(k + n − 2)`, `n ≥ 1` [DSS92, II.1.11.3, Theorem 2 (ii), p. 212]. -/
theorem mem_graph_sphereCasimirHL2_of_mem_cliffordSphericalHarmonicL2 (hn : 0 < n) {k : ℕ}
    {f : CliffordSphereL2 n} (hf : f ∈ cliffordSphericalHarmonicL2 n k) :
    (f, -((k : ℝ) * (k + n - 2)) • f) ∈ (sphereCasimirHL2 n).graph := by
  obtain ⟨P, hP, rfl⟩ := hf
  have h := sphereRestrictL2_mem_graph_sphereCasimirHL2 hn P
  rwa [polynomialCasimirH_eq, polynomialLaplaceBeltrami_of_mem_homogeneousHarmonicSubmodule hP,
    map_smul] at h

/-! ## The identities of unbounded operators -/

/-- `C_B(H) = ((n − 2) − Γ) Γ` on the eigenvalues. -/
theorem casimirHEigenvalue_eq (i : ℕ ⊕ ℕ) :
    casimirHEigenvalue n i =
      ((n : ℝ) - 2) * sphericalDiracEigenvalue n i - sphericalDiracEigenvalue n i ^ 2 := by
  cases i <;> simp only [casimirHEigenvalue, sphericalDiracEigenvalue] <;> ring

/-- `C_B(L) = C_B(H) + Γ − n(n − 1)/8` on the eigenvalues. -/
theorem casimirLEigenvalue_eq (i : ℕ ⊕ ℕ) :
    casimirLEigenvalue n i =
      casimirHEigenvalue n i + sphericalDiracEigenvalue n i - (n : ℝ) * (n - 1) / 8 := by
  cases i <;> simp only [casimirLEigenvalue, casimirHEigenvalue, sphericalDiracEigenvalue] <;> ring

/-- `|γ| ≤ |C_B(H)| + 1` on the eigenvalues, `n ≥ 1`. -/
theorem abs_sphericalDiracEigenvalue_le_casimirH (hn : 1 ≤ n) (i : ℕ ⊕ ℕ) :
    |sphericalDiracEigenvalue n i| ≤ 0 * |casimirHEigenvalue n i| + 1 * |casimirHEigenvalue n i| + 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  cases i with
  | inl k =>
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    simp only [sphericalDiracEigenvalue, casimirHEigenvalue, abs_neg, zero_mul, one_mul, zero_add,
      abs_of_nonneg hk]
    rcases le_or_gt ((k : ℝ) * (k + n - 2)) 0 with h | h
    · rw [abs_of_nonpos h]; nlinarith
    · rw [abs_of_pos h]; nlinarith
  | inr k =>
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    simp only [sphericalDiracEigenvalue, casimirHEigenvalue, abs_neg, zero_mul, one_mul, zero_add]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by nlinarith)]
    nlinarith

/-- `|γ| ≤ |C_B(L)| + n` on the eigenvalues, `n ≥ 1`. -/
theorem abs_sphericalDiracEigenvalue_le_casimirL (hn : 1 ≤ n) (i : ℕ ⊕ ℕ) :
    |sphericalDiracEigenvalue n i| ≤
      0 * |casimirLEigenvalue n i| + 1 * |casimirLEigenvalue n i| + n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : ∀ k : ℕ, |-((k : ℝ) * (k + n - 1)) - (n : ℝ) * (n - 1) / 8| =
      (k : ℝ) * (k + n - 1) + (n : ℝ) * (n - 1) / 8 := fun k => by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [abs_of_nonpos (by nlinarith)]
    ring
  cases i with
  | inl k =>
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    simp only [sphericalDiracEigenvalue, casimirLEigenvalue, abs_neg, zero_mul, one_mul, zero_add,
      abs_of_nonneg hk, hL]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp only [Nat.cast_zero]; nlinarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith
  | inr k =>
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    simp only [sphericalDiracEigenvalue, casimirLEigenvalue, zero_mul, one_mul, zero_add, hL]
    rw [abs_of_nonneg (by linarith)]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp only [Nat.cast_zero, zero_add]; nlinarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith

/-- **`Δ_S = ((n − 2) − Γ) Γ` as unbounded operators on `L²(σ; Cl_{0,n})`**, `n ≥ 1`: `(f, g)` is in
the graph of `C_B(H) = Δ_S` iff `f` is in the domain of `Γ`, `Γ f` is too, and
`g = (n − 2) Γ f − Γ Γ f`. The domains match because the eigenvalues bound each other
(`abs_sphericalDiracEigenvalue_le_casimirH`, `mem_diagonalDomain_of_abs_le`). -/
theorem mem_graph_sphereCasimirHL2_iff (hn : 1 ≤ n) {f g : CliffordSphereL2 n} :
    (f, g) ∈ (sphereCasimirHL2 n).graph ↔ ∃ h, (f, h) ∈ (sphereAngularL2 n).graph ∧
      (h, ((n : ℝ) - 2) • h - g) ∈ (sphereAngularL2 n).graph := by
  have hH := sphericalDiracPiece_isHilbertSum (n := n)
  have hsq : ∀ h : CliffordSphereL2 n, (∀ i, (sphericalDiracPiece n i).starProjection h =
      sphericalDiracEigenvalue n i • (sphericalDiracPiece n i).starProjection f) →
      (h ∈ diagonalDomain (sphericalDiracPiece n) (sphericalDiracEigenvalue n) ↔
        f ∈ diagonalDomain (sphericalDiracPiece n) (fun i => sphericalDiracEigenvalue n i ^ 2)) :=
    fun h hh => by
      simp only [mem_diagonalDomain, hh, smul_smul, sq]
  unfold sphereCasimirHL2 sphereAngularL2
  rw [mem_graph_diagonalOperator_iff _ hH]
  constructor
  · rintro ⟨hf, hg⟩
    have hfγ : f ∈ diagonalDomain (sphericalDiracPiece n) (sphericalDiracEigenvalue n) :=
      mem_diagonalDomain_of_abs_le _ hH le_rfl zero_le_one
        (abs_sphericalDiracEigenvalue_le_casimirH hn) hf hf
    set h := diagonalOperator hH.OrthogonalFamily (sphericalDiracEigenvalue n) ⟨f, hfγ⟩
    have hh : ∀ i, (sphericalDiracPiece n i).starProjection h =
        sphericalDiracEigenvalue n i • (sphericalDiracPiece n i).starProjection f :=
      starProjection_diagonalOperator _ _ ⟨f, hfγ⟩
    refine ⟨h, LinearPMap.mem_graph _ ⟨f, hfγ⟩, ?_⟩
    rw [mem_graph_diagonalOperator_iff _ hH, hsq h hh]
    refine ⟨mem_diagonalDomain_of_abs_le _ hH (abs_nonneg ((n : ℝ) - 2)) zero_le_one (c := 0)
      (fun i => ?_) hfγ hf, fun i => ?_⟩
    · rw [casimirHEigenvalue_eq]
      have h1 := abs_sub ((n - 2 : ℝ) * sphericalDiracEigenvalue n i)
        ((n - 2 : ℝ) * sphericalDiracEigenvalue n i - sphericalDiracEigenvalue n i ^ 2)
      rw [sub_sub_cancel, abs_mul] at h1
      linarith
    · rw [map_sub, map_smul, hh i, hg i, casimirHEigenvalue_eq]
      module
  · rintro ⟨h, h1, h2⟩
    rw [mem_graph_diagonalOperator_iff _ hH] at h1 h2
    obtain ⟨hfγ, hh⟩ := h1
    obtain ⟨hhγ, hh2⟩ := h2
    rw [hsq h hh] at hhγ
    refine ⟨mem_diagonalDomain_of_abs_le _ hH (abs_nonneg ((n : ℝ) - 2)) zero_le_one (c := 0)
      (fun i => ?_) hfγ hhγ, fun i => ?_⟩
    · rw [casimirHEigenvalue_eq]
      have h1 := abs_sub ((n - 2 : ℝ) * sphericalDiracEigenvalue n i) (sphericalDiracEigenvalue n i ^ 2)
      rw [abs_mul] at h1
      linarith
    · have h3 := hh2 i
      rw [map_sub, map_smul, hh i] at h3
      rw [casimirHEigenvalue_eq]
      linear_combination (norm := module) -h3

/-- **`C_B(L) = Δ_S + Γ − n(n − 1)/8` as unbounded operators on `L²(σ; Cl_{0,n})`**
[DSS92, II.1.11.3, Theorem 1 (ii)], `n ≥ 1`: `(f, g)` is in the graph of `C_B(L)` iff `f` is in
the domain of `Γ` and `(f, g − Γ f + n(n − 1)/8 f)` is in the graph of `C_B(H) = Δ_S`. -/
theorem mem_graph_sphereCasimirLL2_iff (hn : 1 ≤ n) {f g : CliffordSphereL2 n} :
    (f, g) ∈ (sphereCasimirLL2 n).graph ↔ ∃ h, (f, h) ∈ (sphereAngularL2 n).graph ∧
      (f, g - h + ((n : ℝ) * (n - 1) / 8) • f) ∈ (sphereCasimirHL2 n).graph := by
  have hH := sphericalDiracPiece_isHilbertSum (n := n)
  set γ := sphericalDiracEigenvalue n
  unfold sphereCasimirLL2 sphereCasimirHL2 sphereAngularL2
  rw [mem_graph_diagonalOperator_iff _ hH]
  constructor
  · rintro ⟨hf, hg⟩
    have hfγ : f ∈ diagonalDomain (sphericalDiracPiece n) γ :=
      mem_diagonalDomain_of_abs_le γ hH le_rfl zero_le_one
        (abs_sphericalDiracEigenvalue_le_casimirL hn) hf hf
    refine ⟨_, LinearPMap.mem_graph _ ⟨f, hfγ⟩, ?_⟩
    rw [mem_graph_diagonalOperator_iff _ hH]
    refine ⟨mem_diagonalDomain_of_abs_le _ hH zero_le_one zero_le_one (c := (n : ℝ) * (n - 1) / 8)
      (fun i => ?_) hf hfγ, fun i => ?_⟩
    · have e : casimirHEigenvalue n i =
          casimirLEigenvalue n i - γ i + (n : ℝ) * (n - 1) / 8 := by
        rw [casimirLEigenvalue_eq]; ring
      rw [e]
      have : 0 ≤ (n : ℝ) * (n - 1) / 8 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        positivity
      calc _ ≤ |casimirLEigenvalue n i - γ i| + |(n : ℝ) * (n - 1) / 8| := abs_add_le _ _
        _ ≤ |casimirLEigenvalue n i| + |γ i| + |(n : ℝ) * (n - 1) / 8| := by
            linarith [abs_sub (casimirLEigenvalue n i) (γ i)]
        _ = 1 * |casimirLEigenvalue n i| + 1 * |γ i| + (n : ℝ) * (n - 1) / 8 := by
            rw [abs_of_nonneg this]; ring
    · rw [map_add, map_sub, map_smul, hg, starProjection_diagonalOperator, casimirLEigenvalue_eq,
        casimirHEigenvalue_eq]
      module
  · rintro ⟨h, h1, h2⟩
    rw [mem_graph_diagonalOperator_iff _ hH] at h1 h2
    obtain ⟨hfγ, hh⟩ := h1
    obtain ⟨hfH, hH2⟩ := h2
    refine ⟨mem_diagonalDomain_of_abs_le _ hH zero_le_one zero_le_one (c := (n : ℝ) * (n - 1) / 8)
      (fun i => ?_) hfH hfγ, fun i => ?_⟩
    · have : 0 ≤ (n : ℝ) * (n - 1) / 8 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        positivity
      rw [casimirLEigenvalue_eq]
      calc _ ≤ |casimirHEigenvalue n i + γ i| + |(n : ℝ) * (n - 1) / 8| := abs_sub _ _
        _ ≤ |casimirHEigenvalue n i| + |γ i| + |(n : ℝ) * (n - 1) / 8| := by
            linarith [abs_add_le (casimirHEigenvalue n i) (γ i)]
        _ = 1 * |casimirHEigenvalue n i| + 1 * |γ i| + (n : ℝ) * (n - 1) / 8 := by
            rw [abs_of_nonneg this]; ring
    · have := hH2 i
      rw [map_add, map_sub, map_smul, hh i] at this
      rw [casimirLEigenvalue_eq, sub_smul, add_smul, ← this]
      abel

end CliffordAnalysis
