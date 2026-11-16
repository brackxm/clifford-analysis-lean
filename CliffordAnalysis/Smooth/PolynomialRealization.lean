/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Position
public import CliffordAnalysis.Smooth.Derivative
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smooth realization of Euclidean Clifford polynomials

This file first treats scalar multivariate polynomials as ordinary real-valued functions.
The key bridge theorem identifies the analytic coordinate derivative of evaluation with
formal `MvPolynomial.pderiv`.  The Clifford-valued tensor realization is then built by
tensor-product linearity from `(a ⊗ p)♯(x) = p(x) • a`.
-/

@[expose] public section

open scoped ContDiff

noncomputable section

namespace CliffordAnalysis

/-- Realize a real multivariate polynomial as its Euclidean evaluation function. -/
def scalarPolynomialRealize (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] (EuclideanPoint n → ℝ) where
  toFun p := fun x => MvPolynomial.eval x p
  map_add' p q := by
    funext x
    simp
  map_smul' c p := by
    funext x
    simp [MvPolynomial.smul_eq_C_mul]

/-- Value of scalar polynomial realization; true by `rfl`, since `scalarPolynomialRealize`
is *defined* by this formula. -/
@[simp]
theorem scalarPolynomialRealize_apply
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : EuclideanPoint n) :
    scalarPolynomialRealize n p x = MvPolynomial.eval x p :=
  rfl

/-- Along the `v`-th coordinate line, evaluation of a real polynomial in any set of variables has
the derivative obtained by evaluating the formal partial derivative. -/
theorem mvPolynomial_hasDerivAt_update {σ : Type*} [DecidableEq σ] (q : MvPolynomial σ ℝ)
    (v : σ) (y : σ → ℝ) :
    HasDerivAt (fun t : ℝ => MvPolynomial.eval (Function.update y v t) q)
      (MvPolynomial.eval y (MvPolynomial.pderiv v q)) (y v) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
      convert! (hasDerivAt_const (y v) a) using 1 <;> simp
  | add p q hp hq =>
      convert! hp.add hq using 1
      · funext t
        simp
      · simp
  | mul_X p w hp =>
      by_cases hwv : w = v
      · subst w
        convert! hp.mul (hasDerivAt_id (𝕜 := ℝ) (y v)) using 1
        · funext t
          simp
        · simp [add_comm, mul_comm]
      · convert! hp.mul (hasDerivAt_const (y v) (y w)) using 1
        · funext t
          simp [hwv]
        · simp [hwv, mul_comm]

/-- Coordinate differentiation commutes with scalar polynomial realization. -/
theorem smoothScalarPartial_scalarPolynomialRealize
    {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    smoothScalarPartial i (scalarPolynomialRealize n p) =
      scalarPolynomialRealize n (MvPolynomial.pderiv i p) := by
  funext x
  exact (mvPolynomial_hasDerivAt_update p i x).deriv

/-- Every scalar polynomial realization is smooth. -/
theorem scalarPolynomialRealize_contDiff
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ∞ (scalarPolynomialRealize n p) := by
  change ContDiff ℝ ∞ (fun x : EuclideanPoint n => MvPolynomial.eval x p)
  induction p using MvPolynomial.induction_on with
  | C a =>
      convert! (contDiff_const : ContDiff ℝ ∞ (fun _ : EuclideanPoint n => a)) using 1 ; simp
  | add p q hp hq =>
      convert! hp.add hq using 1 ; simp
  | mul_X p j hp =>
      convert! hp.mul (contDiff_apply ℝ (fun _ => ℝ) j) using 1 ; simp

/-- The bilinear map underlying realization of Clifford-valued polynomials. -/
def cliffordPolynomialRealizeBilinear (n : ℕ) :
    EuclideanCliffordAlgebra n →ₗ[ℝ]
      MvPolynomial (Fin n) ℝ →ₗ[ℝ]
        (EuclideanPoint n → EuclideanCliffordAlgebra n) where
  toFun a :=
    { toFun := fun p x => MvPolynomial.eval x p • a
      map_add' := by
        intro p q
        funext x
        simp [add_smul]
      map_smul' := by
        intro c p
        funext x
        simp [MvPolynomial.smul_eq_C_mul, smul_smul] }
  map_add' := by
    intro a b
    ext p x
    simp [smul_add]
  map_smul' := by
    intro c a
    ext p x
    simp [smul_smul, mul_comm]

/-- Realize a Clifford-valued polynomial as an ordinary Clifford-valued function. -/
def cliffordPolynomialRealize (n : ℕ) :
    CliffordPolynomial n →ₗ[ℝ]
      (EuclideanPoint n → EuclideanCliffordAlgebra n) :=
  TensorProduct.lift (cliffordPolynomialRealizeBilinear n)

/-- Value of Clifford polynomial realization on a pure tensor.  True by `rfl`: the
realization is *defined* as the `TensorProduct.lift` of this bilinear assignment.  The
analytic content of this file is `mvPolynomial_hasDerivAt_update` and what is built
on it, not this lemma. -/
@[simp]
theorem cliffordPolynomialRealize_tmul
    {n : ℕ} (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (CliffordPolynomial.tmul a p) x =
      MvPolynomial.eval x p • a := by
  rfl

/-- Realization is multiplicative: `(FG)(x) = F(x) G(x)`. -/
theorem cliffordPolynomialRealize_mul {n : ℕ} (F G : CliffordPolynomial n) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (F * G) x =
      cliffordPolynomialRealize n F x * cliffordPolynomialRealize n G x := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      induction G using TensorProduct.inductionOn with
      | tmul c q =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul]
          change cliffordPolynomialRealize n (CliffordPolynomial.tmul _ _) x =
            cliffordPolynomialRealize n (CliffordPolynomial.tmul _ _) x *
              cliffordPolynomialRealize n (CliffordPolynomial.tmul _ _) x
          rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul,
            cliffordPolynomialRealize_tmul, MvPolynomial.eval_mul, smul_mul_smul_comm, mul_smul]
      | add G₁ G₂ h₁ h₂ => simp only [mul_add, map_add, Pi.add_apply, h₁, h₂]
  | add F₁ F₂ h₁ h₂ => simp only [add_mul, map_add, Pi.add_apply, h₁, h₂]

/-- Realization turns coordinate multiplication into multiplication by the coordinate. -/
theorem cliffordPolynomialRealize_polynomialCoordinateMultiplication {n : ℕ} (i : Fin n)
    (P : CliffordPolynomial n) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polynomialCoordinateMultiplication i P) x =
      x i • cliffordPolynomialRealize n P x := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      rw [show (a ⊗ₜ[ℝ] p : CliffordPolynomial n) = CliffordPolynomial.tmul a p from rfl,
        polynomialCoordinateMultiplication_tmul, cliffordPolynomialRealize_tmul,
        cliffordPolynomialRealize_tmul, MvPolynomial.eval_mul, MvPolynomial.eval_X, mul_smul]
  | add P Q hP hQ => simp only [map_add, Pi.add_apply, hP, hQ, smul_add]

/-- Coordinate form of the realization formula for a pure tensor. -/
theorem euclideanCliffordCoordinateEquiv_realize_tmul
    {n : ℕ} (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) (x : EuclideanPoint n)
    (s : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n
        (cliffordPolynomialRealize n (CliffordPolynomial.tmul a p) x) s =
      MvPolynomial.eval x p * euclideanCliffordCoordinateEquiv n a s := by
  rw [cliffordPolynomialRealize_tmul]
  simp [smul_eq_mul]

/-- Realization respects the left Clifford action on the tensor coefficient factor. -/
@[simp]
theorem cliffordPolynomialRealize_clifford_smul
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (P : CliffordPolynomial n) :
    cliffordPolynomialRealize n (a • P) =
      a • cliffordPolynomialRealize n P := by
  induction P using TensorProduct.inductionOn with
  | tmul b p =>
      funext x
      rw [TensorProduct.smul_tmul']
      simp only [cliffordPolynomialRealize_tmul, Pi.smul_apply]
      exact (Algebra.mul_smul_comm (MvPolynomial.eval x p) a b).symm
  | add P Q hP hQ =>
      simp [smul_add, hP, hQ]

/-- Coordinate-line differentiation of a realized Clifford polynomial is computed by
realizing its formal polynomial partial derivative, before taking `deriv`. -/
theorem cliffordPolynomialRealize_hasDerivAt_coordinate
    {n : ℕ} (P : CliffordPolynomial n) (i : Fin n) (x : EuclideanPoint n)
    (s : Finset (Fin n)) :
    HasDerivAt
      (fun t : ℝ =>
        euclideanCliffordCoordinateEquiv n
          (cliffordPolynomialRealize n P (Function.update x i t)) s)
      (euclideanCliffordCoordinateEquiv n
        (cliffordPolynomialRealize n (polynomialPartialDerivative i P) x) s)
      (x i) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      have hp := mvPolynomial_hasDerivAt_update p i x
      have hfun :
          (fun t : ℝ =>
            euclideanCliffordCoordinateEquiv n
              (cliffordPolynomialRealize n
                (a ⊗ₜ[ℝ] p) (Function.update x i t)) s) =
          (fun t : ℝ =>
            MvPolynomial.eval (Function.update x i t) p *
              euclideanCliffordCoordinateEquiv n a s) := by
        funext t
        exact euclideanCliffordCoordinateEquiv_realize_tmul a p _ s
      have hpartial :
          polynomialPartialDerivative i (a ⊗ₜ[ℝ] p) =
            CliffordPolynomial.tmul a (MvPolynomial.pderiv i p) := by
        change polynomialPartialDerivative i (CliffordPolynomial.tmul a p) = _
        exact polynomialPartialDerivative_tmul i a p
      have hder :
          euclideanCliffordCoordinateEquiv n
            (cliffordPolynomialRealize n
              (polynomialPartialDerivative i (a ⊗ₜ[ℝ] p)) x) s =
          MvPolynomial.eval x (MvPolynomial.pderiv i p) *
            euclideanCliffordCoordinateEquiv n a s := by
        rw [hpartial]
        exact euclideanCliffordCoordinateEquiv_realize_tmul a (MvPolynomial.pderiv i p) x s
      rw [hfun, hder]
      exact hp.mul_const (euclideanCliffordCoordinateEquiv n a s)
  | add P Q hP hQ =>
      convert! hP.add hQ using 1
      · funext t
        simp
      · simp

/-- Coordinate differentiation commutes with Clifford-polynomial realization. -/
theorem smoothPartial_cliffordPolynomialRealize
    {n : ℕ} (i : Fin n) (P : CliffordPolynomial n) :
    smoothPartial i (cliffordPolynomialRealize n P) =
      cliffordPolynomialRealize n (polynomialPartialDerivative i P) := by
  funext x
  apply (euclideanCliffordCoordinateEquiv n).injective
  ext s
  simp only [smoothPartial, LinearEquiv.apply_symm_apply]
  exact (cliffordPolynomialRealize_hasDerivAt_coordinate P i x s).deriv

/-- Every realized Clifford polynomial is smooth in the canonical basis-coordinate sense. -/
theorem cliffordPolynomialRealize_smooth
    {n : ℕ} (P : CliffordPolynomial n) :
    CliffordSmooth (cliffordPolynomialRealize n P) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      rw [CliffordSmooth]
      apply contDiff_pi'
      intro s
      have hp := scalarPolynomialRealize_contDiff p
      have ha : ContDiff ℝ ∞
          (fun _ : EuclideanPoint n => euclideanCliffordCoordinateEquiv n a s) :=
        contDiff_const
      convert! hp.mul ha using 1
      funext x
      exact euclideanCliffordCoordinateEquiv_realize_tmul a p x s
  | add P Q hP hQ =>
      rw [CliffordSmooth] at hP hQ ⊢
      convert! hP.add hQ using 1 ; simp

/-- The canonical coordinate polynomials of a Clifford-valued polynomial, obtained by
expanding the Clifford tensor factor in `euclideanCliffordBasis`. -/
def cliffordPolynomialCoordinate (n : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] (Finset (Fin n) → MvPolynomial (Fin n) ℝ) :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun p s => euclideanCliffordCoordinateEquiv n a s • p
          map_add' := by
            intro p q
            funext s
            simp [smul_add]
          map_smul' := by
            intro c p
            funext s
            show euclideanCliffordCoordinateEquiv n a s • (c • p) =
              c • euclideanCliffordCoordinateEquiv n a s • p
            exact smul_comm _ _ _ }
      map_add' := by
        intro a b
        ext p s
        simp [add_smul]
      map_smul' := by
        intro c a
        ext p s
        simp }

/-- Value of the coordinate-polynomial map on a pure tensor; true by `rfl`, since the map
is *defined* as the `TensorProduct.lift` of this assignment. -/
@[simp]
theorem cliffordPolynomialCoordinate_tmul
    {n : ℕ} (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) (s : Finset (Fin n)) :
    cliffordPolynomialCoordinate n (a ⊗ₜ[ℝ] p) s =
      euclideanCliffordCoordinateEquiv n a s • p :=
  rfl

/-- A Clifford-valued polynomial is reconstructed from its coordinate polynomials. -/
theorem sum_tmul_cliffordPolynomialCoordinate
    {n : ℕ} (P : CliffordPolynomial n) :
    ∑ s : Finset (Fin n),
        euclideanCliffordBasis n s ⊗ₜ[ℝ] cliffordPolynomialCoordinate n P s = P := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      simp only [cliffordPolynomialCoordinate_tmul, ← TensorProduct.smul_tmul,
        ← TensorProduct.sum_tmul]
      congr 1
      simp [euclideanCliffordCoordinateEquiv]
  | add P Q hP hQ =>
      simp [Finset.sum_add_distrib, hP, hQ, TensorProduct.tmul_add]

/-- Passing to coordinate polynomials is injective. -/
theorem cliffordPolynomialCoordinate_injective (n : ℕ) :
    Function.Injective (cliffordPolynomialCoordinate n) := by
  intro P Q h
  rw [← sum_tmul_cliffordPolynomialCoordinate P,
    ← sum_tmul_cliffordPolynomialCoordinate Q, h]

/-- Realization is computed coordinate-wise by evaluating the coordinate polynomials. -/
theorem euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize
    {n : ℕ} (P : CliffordPolynomial n) (x : EuclideanPoint n) (s : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n P x) s =
      MvPolynomial.eval x (cliffordPolynomialCoordinate n P s) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      rw [cliffordPolynomialCoordinate_tmul,
        show (a ⊗ₜ[ℝ] p : CliffordPolynomial n) = CliffordPolynomial.tmul a p from rfl,
        euclideanCliffordCoordinateEquiv_realize_tmul]
      simp [mul_comm]
  | add P Q hP hQ =>
      simp [hP, hQ]

/-- Realization of Clifford-valued polynomials is injective: a Clifford polynomial is
determined by the function it realizes.  This makes the smooth realization bridge
faithful, so identities of realized functions transfer back to the polynomial theory. -/
theorem cliffordPolynomialRealize_injective (n : ℕ) :
    Function.Injective (cliffordPolynomialRealize n) := by
  intro P Q h
  apply cliffordPolynomialCoordinate_injective n
  funext s
  apply MvPolynomial.funext
  intro x
  rw [← euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize,
    ← euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize, h]

/-- **The two coordinate maps agree**: `cliffordPolynomialCoordinate` (the family) and
`cliffordCoordinate` (`Polynomial/Basic.lean`, one coordinate at a time) take the same
coefficient polynomial of `e_S`. -/
theorem cliffordPolynomialCoordinate_apply {n : ℕ} (P : CliffordPolynomial n)
    (S : Finset (Fin n)) :
    cliffordPolynomialCoordinate n P S = cliffordCoordinate n S P := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      rw [cliffordPolynomialCoordinate_tmul]
      exact (cliffordCoordinate_tmul S a p).symm
  | add P Q hP hQ => simp [hP, hQ]

end CliffordAnalysis
