/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Casimir
public import CliffordAnalysis.Spherical.HilbertSumActions
public import CliffordAnalysis.Spherical.LaplaceBeltramiSphere

/-!
# The generators of the `Spin(n)` actions

[DSS92, II.1.11.2, p. 210] obtains the operators `dH(½ eᵢ eⱼ) = −L_{ij}` and
`dL(½ eᵢ eⱼ) = −L_{ij} + ½ eᵢ eⱼ`, from which `Spherical/Casimir.lean` builds the Casimir operators,
as the derivatives at `t = 0` of the representations `H(s) f(x) = f(s̄ x s)` and
`L(s) f(x) = s f(s̄ x s)` along `s = exp(t eᵢ eⱼ/2) = cos(t/2) + sin(t/2) eᵢ eⱼ`, and notes that
the Casimir operators commute with the representations (II.1.11.1, p. 209). Here the
one-parameter family is `s(t) = eᵢ (−cos(t/2) eᵢ + sin(t/2) eⱼ)`, a product of two unit vectors,
hence in mathlib's `spinGroup`, and the derivatives are computed on Clifford polynomials,
pointwise in coordinates.

## Main results

* `spinRotor`, `coe_spinRotor` — the family `s(t) = cos(t/2) + sin(t/2) eᵢ eⱼ` in `Spin(n)`,
  `i ≠ j`.
* `linearSubstMap_spinMatrix_spinRotor` — its conjugation `x ↦ s̄ x s` is the rotation by `t` in the
  `(eᵢ, eⱼ)`-plane, `x + sin t (xⱼ eᵢ − xᵢ eⱼ) − (1 − cos t)(xᵢ eᵢ + xⱼ eⱼ)`.
* `hasDerivAt_spinSubst_spinRotor` — **`dH(½ eᵢ eⱼ) = −L_{ij}`**: `d/dt f(s̄(t) x s(t))` at `0` is
  `−(L_{ij} f)(x)`.
* `hasDerivAt_spinAction_spinRotor` — **`dL(½ eᵢ eⱼ) = −L_{ij} + ½ eᵢ eⱼ`**: `d/dt L(s(t)) f(x)` at
  `0` is `(polynomialSpinGenerator i j f)(x)`, the operator `Spherical/Casimir.lean` squares and
  sums into `C_B(L)`.
* `polynomialCasimirH_spinActionLinear`, `polynomialCasimirL_spinActionLinear`,
  `polynomialCasimirH_cliffordLinearSubst_spinMatrix` — **the Casimir operators commute with the
  actions** [DSS92, II.1.11.1, p. 209], on Clifford polynomials, and on `L²(σ; Cl_{0,n})`, with
  `Γ`, where `L(s)` maps each graph into itself (`sphereSpinL2_mem_graph_sphereAngularL2`,
  `sphereSpinL2_mem_graph_sphereCasimirHL2`, `sphereSpinL2_mem_graph_sphereCasimirLL2`).

## What is not here

The irreducibility of `Spin(n)` on `M_k` (the commutant is in `Spherical/MonogenicCommutant.lean`,
which uses the generators of the conjugation action); the commutation of `C_B(L)` with the
generators `dL(w)`, which the source deduces from that with the group.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ} {i j : Fin n}

local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- A standard basis vector is a unit vector. -/
theorem sum_standardBasisVector_sq (i : Fin n) : ∑ k, standardBasisVector i k ^ 2 = 1 := by
  rw [Fintype.sum_eq_single i fun k hk => by simp [standardBasisVector, hk]]
  simp [standardBasisVector]

/-- The unit vector `−cos(t/2) eᵢ + sin(t/2) eⱼ`. -/
def rotorVector (i j : Fin n) (t : ℝ) : Fin n → ℝ :=
  (-Real.cos (t / 2)) • standardBasisVector i + Real.sin (t / 2) • standardBasisVector j

theorem sum_rotorVector_sq (hij : i ≠ j) (t : ℝ) : ∑ k, rotorVector i j t k ^ 2 = 1 := by
  rw [Fintype.sum_eq_add i j hij fun k hk => by
    simp [rotorVector, standardBasisVector, hk.1, hk.2]]
  simp [rotorVector, standardBasisVector, hij, hij.symm, Real.cos_sq_add_sin_sq]

/-- **The rotor** `s(t) = eᵢ (−cos(t/2) eᵢ + sin(t/2) eⱼ)` in `Spin(n)`, `i ≠ j`. -/
def spinRotor (hij : i ≠ j) (t : ℝ) : spinGroup (euclideanQuadraticForm n) :=
  ⟨ι (standardBasisVector i) * ι (rotorVector i j t),
    ι_mul_ι_mem_spinGroup (sum_standardBasisVector_sq i) (sum_rotorVector_sq hij t)⟩

/-- `s(t) = cos(t/2) + sin(t/2) eᵢ eⱼ`. -/
theorem coe_spinRotor (hij : i ≠ j) (t : ℝ) :
    (spinRotor hij t : EuclideanCliffordAlgebra n) =
      Real.cos (t / 2) • 1 + Real.sin (t / 2) •
        (euclideanCliffordGenerator i * euclideanCliffordGenerator j) := by
  change ι (standardBasisVector i) * ι (rotorVector i j t) = _
  rw [rotorVector, map_add, map_smul, map_smul]
  change euclideanCliffordGenerator i * ((-Real.cos (t / 2)) • euclideanCliffordGenerator i +
    Real.sin (t / 2) • euclideanCliffordGenerator j) = _
  rw [mul_add, mul_smul_comm, mul_smul_comm, euclideanCliffordGenerator_sq]
  module

/-- `s̄(t) = cos(t/2) − sin(t/2) eᵢ eⱼ`. -/
theorem star_coe_spinRotor (hij : i ≠ j) (t : ℝ) :
    star (spinRotor hij t : EuclideanCliffordAlgebra n) =
      Real.cos (t / 2) • 1 - Real.sin (t / 2) •
        (euclideanCliffordGenerator i * euclideanCliffordGenerator j) := by
  have hstar : ∀ w : Fin n → ℝ, star (ι w) = -ι w := fun w => by
    rw [CliffordAlgebra.star_def, CliffordAlgebra.involute_ι, map_neg, CliffordAlgebra.reverse_ι]
  change star (ι (standardBasisVector i) * ι (rotorVector i j t)) = _
  rw [star_mul, hstar, hstar, neg_mul_neg, rotorVector, map_add, map_smul, map_smul]
  change ((-Real.cos (t / 2)) • euclideanCliffordGenerator i +
    Real.sin (t / 2) • euclideanCliffordGenerator j) * euclideanCliffordGenerator i = _
  have hji : euclideanCliffordGenerator j * euclideanCliffordGenerator i =
      -(euclideanCliffordGenerator i * euclideanCliffordGenerator j) :=
    eq_neg_of_add_eq_zero_right (euclideanCliffordGenerator_anticommute hij)
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, euclideanCliffordGenerator_sq, hji]
  module

/-- `x eₘ = −eₘ x − 2 xₘ`: the anticommutator of a vector with a generator is its polar form. -/
theorem ι_mul_generator (x : Fin n → ℝ) (m : Fin n) :
    ι x * euclideanCliffordGenerator m =
      -(euclideanCliffordGenerator m * ι x) - (2 * x m) • (1 : EuclideanCliffordAlgebra n) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanQuadraticForm n) x
    (standardBasisVector m)
  rw [polar_euclideanQuadraticForm_eq_sum, Fintype.sum_eq_single m fun k hk => by
    simp [standardBasisVector, hk], Algebra.algebraMap_eq_smul_one] at h
  change ι x * euclideanCliffordGenerator m + euclideanCliffordGenerator m * ι x = _ at h
  simp only [standardBasisVector, Pi.single_eq_same, mul_one] at h
  calc ι x * euclideanCliffordGenerator m =
      (ι x * euclideanCliffordGenerator m + euclideanCliffordGenerator m * ι x) -
        euclideanCliffordGenerator m * ι x := by abel
    _ = _ := by rw [h]; module

/-- **The commutator with the bivector**: `x (eᵢ eⱼ) − (eᵢ eⱼ) x = 2 (xⱼ eᵢ − xᵢ eⱼ)`. -/
theorem ι_mul_bivector_sub (x : Fin n → ℝ) :
    ι x * (euclideanCliffordGenerator i * euclideanCliffordGenerator j) -
        euclideanCliffordGenerator i * euclideanCliffordGenerator j * ι x =
      (2 : ℝ) • (x j • euclideanCliffordGenerator i - x i • euclideanCliffordGenerator j) := by
  rw [← mul_assoc, ι_mul_generator, sub_mul, neg_mul, mul_assoc, ι_mul_generator]
  simp only [mul_sub, mul_neg, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← mul_assoc]
  module

/-- **The sandwich with the bivector**: `(eᵢ eⱼ) x (eᵢ eⱼ) = −x + 2 (xᵢ eᵢ + xⱼ eⱼ)`, `i ≠ j`. -/
theorem bivector_mul_ι_mul_bivector (hij : i ≠ j) (x : Fin n → ℝ) :
    euclideanCliffordGenerator i * euclideanCliffordGenerator j * ι x *
        (euclideanCliffordGenerator i * euclideanCliffordGenerator j) =
      -ι x + (2 : ℝ) • (x i • euclideanCliffordGenerator i + x j • euclideanCliffordGenerator j) := by
  have hji : euclideanCliffordGenerator j * euclideanCliffordGenerator i =
      -(euclideanCliffordGenerator i * euclideanCliffordGenerator j) :=
    eq_neg_of_add_eq_zero_right (euclideanCliffordGenerator_anticommute hij)
  -- `b x a = a b x − 2 xᵢ b`
  have h1 : euclideanCliffordGenerator j * ι x * euclideanCliffordGenerator i =
      euclideanCliffordGenerator i * euclideanCliffordGenerator j * ι x -
        (2 * x i) • euclideanCliffordGenerator j := by
    rw [mul_assoc, ι_mul_generator, mul_sub, mul_neg, ← mul_assoc, hji, mul_smul_comm, mul_one]
    simp only [neg_mul, neg_neg]
  -- `b x b = x − 2 xⱼ b`
  have h2 : euclideanCliffordGenerator j * ι x * euclideanCliffordGenerator j =
      ι x - (2 * x j) • euclideanCliffordGenerator j := by
    rw [mul_assoc, ι_mul_generator, mul_sub, mul_neg, ← mul_assoc, euclideanCliffordGenerator_sq,
      mul_smul_comm, mul_one]
    simp only [neg_mul, one_mul, neg_neg]
  calc euclideanCliffordGenerator i * euclideanCliffordGenerator j * ι x *
        (euclideanCliffordGenerator i * euclideanCliffordGenerator j) =
      euclideanCliffordGenerator i * (euclideanCliffordGenerator j * ι x *
        euclideanCliffordGenerator i) * euclideanCliffordGenerator j := by
        simp only [mul_assoc]
    _ = _ := by
        have hbb : euclideanCliffordGenerator i * euclideanCliffordGenerator j *
            euclideanCliffordGenerator j = -euclideanCliffordGenerator i := by
          rw [mul_assoc, euclideanCliffordGenerator_sq, mul_neg, mul_one]
        rw [h1]
        simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
          euclideanCliffordGenerator_sq, neg_mul, one_mul, h2, hbb]
        module

/-- The rotation by `t` in the `(eᵢ, eⱼ)`-plane:
`x + sin t (xⱼ eᵢ − xᵢ eⱼ) − (1 − cos t)(xᵢ eᵢ + xⱼ eⱼ)`. -/
def planeRotation (i j : Fin n) (t : ℝ) (x : EuclideanPoint n) : EuclideanPoint n :=
  x + Real.sin t • (x j • standardBasisVector i - x i • standardBasisVector j) -
    (1 - Real.cos t) • (x i • standardBasisVector i + x j • standardBasisVector j)

/-- **The rotor conjugates by a plane rotation**: `s̄(t) x s(t)` is `x` rotated by `t` in the
`(eᵢ, eⱼ)`-plane. -/
theorem linearSubstMap_spinMatrix_spinRotor (hij : i ≠ j) (t : ℝ) (x : EuclideanPoint n) :
    linearSubstMap (spinMatrix (spinRotor hij t)) x = planeRotation i j t x := by
  apply ι_euclidean_injective
  set c := Real.cos (t / 2)
  set S := Real.sin (t / 2)
  set B := euclideanCliffordGenerator i * euclideanCliffordGenerator j
  have hc : Real.cos t = c * c - S * S := by
    rw [show t = 2 * (t / 2) by ring, Real.cos_two_mul, ← Real.cos_sq_add_sin_sq (t / 2)]
    ring
  have hs : Real.sin t = 2 * S * c := by
    rw [show t = 2 * (t / 2) by ring, Real.sin_two_mul]
  have hpy : c * c + S * S = 1 := by rw [← sq, ← sq]; exact Real.cos_sq_add_sin_sq _
  have e1 : (c • (1 : EuclideanCliffordAlgebra n) - S • B) * ι x * (c • 1 + S • B) =
      (c * c) • ι x + (c * S) • (ι x * B - B * ι x) - (S * S) • (B * ι x * B) := by
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [ι_linearSubstMap_spinMatrix, star_coe_spinRotor, coe_spinRotor, e1, ι_mul_bivector_sub,
    bivector_mul_ι_mul_bivector hij]
  simp only [planeRotation, map_add, map_sub, map_smul, hc, hs]
  change _ = ι x + (2 * S * c) • (x j • euclideanCliffordGenerator i -
    x i • euclideanCliffordGenerator j) - (1 - (c * c - S * S)) •
      (x i • euclideanCliffordGenerator i + x j • euclideanCliffordGenerator j)
  linear_combination (norm := module) hpy • ι x -
    hpy • (x i • euclideanCliffordGenerator i + x j • euclideanCliffordGenerator j)

/-- `R₀ x = x`. -/
@[simp]
theorem planeRotation_zero (x : EuclideanPoint n) : planeRotation i j 0 x = x := by
  simp [planeRotation]

/-- The velocity of the rotation at `t = 0`: `xⱼ eᵢ − xᵢ eⱼ`. -/
theorem hasDerivAt_planeRotation (x : EuclideanPoint n) :
    HasDerivAt (fun t => planeRotation i j t x)
      (x j • standardBasisVector i - x i • standardBasisVector j) 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) x).add ((Real.hasDerivAt_sin 0).smul_const
    (x j • standardBasisVector i - x i • standardBasisVector j))).sub
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (Real.hasDerivAt_cos 0)).smul_const
      (x i • standardBasisVector i + x j • standardBasisVector j))
  simp only [Real.cos_zero, Real.sin_zero, neg_zero, sub_zero, one_smul, zero_add, zero_smul]
    at h
  exact h

/-- `L_{ij}` realized: `(L_{ij} P)(x) = xᵢ (∂ⱼ P)(x) − xⱼ (∂ᵢ P)(x)`. -/
theorem cliffordPolynomialRealize_polynomialAngularMomentum (P : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polynomialAngularMomentum i j P) x =
      x i • cliffordPolynomialRealize n (polynomialPartialDerivative j P) x -
        x j • cliffordPolynomialRealize n (polynomialPartialDerivative i P) x := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    change cliffordPolynomialRealize n (polynomialAngularMomentum i j
      (CliffordPolynomial.tmul a p)) x = _
    rw [polynomialAngularMomentum_tmul, polynomialPartialDerivative_tmul,
      polynomialPartialDerivative_tmul, cliffordPolynomialRealize_tmul,
      cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, scalarAngularMomentum_apply]
    simp only [map_sub, map_mul, MvPolynomial.eval_X, smul_smul, ← sub_smul]
  | add P Q hP hQ =>
    simp only [map_add, Pi.add_apply, hP, hQ, smul_add]
    abel

/-- **`dH(½ eᵢ eⱼ) = −L_{ij}`** along the rotation, in coordinates: `d/dt P(Rₜ x)` at `0` is
`−(L_{ij} P)(x)`. -/
theorem hasDerivAt_cliffordPolynomialRealize_planeRotation (P : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    HasDerivAt (fun t => cliffordCoordinates (cliffordPolynomialRealize n P)
        (planeRotation i j t x))
      (-cliffordCoordinates (cliffordPolynomialRealize n (polynomialAngularMomentum i j P)) x) 0 := by
  have hsm := cliffordPolynomialRealize_smooth P
  have hF : HasFDerivAt (cliffordCoordinates (cliffordPolynomialRealize n P))
      (fderiv ℝ (cliffordCoordinates (cliffordPolynomialRealize n P)) x)
      (planeRotation i j 0 x) := by
    rw [planeRotation_zero]
    exact (hsm.differentiable_cliffordCoordinates x).hasFDerivAt
  have h := hF.comp_hasDerivAt (0 : ℝ) (hasDerivAt_planeRotation (i := i) (j := j) x)
  refine h.congr_deriv ?_
  have hpart : ∀ m, fderiv ℝ (cliffordCoordinates (cliffordPolynomialRealize n P)) x
      (standardBasisVector m) =
        cliffordCoordinates (cliffordPolynomialRealize n (polynomialPartialDerivative m P)) x :=
    fun m => by
      rw [← smoothPartial_cliffordPolynomialRealize,
        cliffordCoordinates_smoothPartial_apply m _ x (hsm.differentiable_cliffordCoordinates x)]
  rw [map_sub, map_smul, map_smul, hpart, hpart]
  simp only [cliffordCoordinates_apply, cliffordPolynomialRealize_polynomialAngularMomentum,
    map_sub, map_smul]
  abel

/-- **`dH(½ eᵢ eⱼ) = −L_{ij}`** [DSS92, II.1.11.2, p. 210], `i ≠ j`: for the representation
`H(s) P(x) = P(s̄ x s)` along the rotor, `d/dt H(s(t)) P(x)` at `0` is `−(L_{ij} P)(x)`, in
coordinates. -/
theorem hasDerivAt_spinSubst_spinRotor (hij : i ≠ j) (P : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    HasDerivAt (fun t => cliffordCoordinates (cliffordPolynomialRealize n
        (cliffordLinearSubst (spinMatrix (spinRotor hij t)) P)) x)
      (-cliffordCoordinates (cliffordPolynomialRealize n (polynomialAngularMomentum i j P)) x) 0 := by
  refine (hasDerivAt_cliffordPolynomialRealize_planeRotation P x).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_)
  simp only [cliffordPolynomialRealize_cliffordLinearSubst, linearSubstMap_spinMatrix_spinRotor]
  rfl

/-- **`dL(½ eᵢ eⱼ) = −L_{ij} + ½ eᵢ eⱼ`** [DSS92, II.1.11.2, p. 210], `i ≠ j`: for the
representation `L(s) P(x) = s P(s̄ x s)` along the rotor, `d/dt L(s(t)) P(x)` at `0` is
`(polynomialSpinGenerator i j P)(x)`, in coordinates — the operator whose squares
`Spherical/Casimir.lean` sums into `C_B(L)`. -/
theorem hasDerivAt_spinAction_spinRotor (hij : i ≠ j) (P : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    HasDerivAt (fun t => cliffordCoordinates (cliffordPolynomialRealize n
        (spinActionLinear (spinRotor hij t) P)) x)
      (cliffordCoordinates (cliffordPolynomialRealize n (polynomialSpinGenerator i j P)) x) 0 := by
  set B := euclideanCliffordGenerator i * euclideanCliffordGenerator j
  set M := cliffordCoordinateMap (LinearMap.mulLeft ℝ B)
  set E : ℝ → EuclideanCliffordCoordinates n := fun t =>
    cliffordCoordinates (cliffordPolynomialRealize n P) (planeRotation i j t x)
  have hE := hasDerivAt_cliffordPolynomialRealize_planeRotation (i := i) (j := j) P x
  have hc : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) 0 0 :=
    ((hasDerivAt_id' (0 : ℝ)).div_const 2).cos.congr_deriv (by simp)
  have hS : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (1 / 2) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).div_const 2).sin.congr_deriv (by simp)
  have h := (hc.smul hE).add (hS.smul (M.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hE))
  have hfun : (fun t => cliffordCoordinates (cliffordPolynomialRealize n
      (spinActionLinear (spinRotor hij t) P)) x) =
      fun t => Real.cos (t / 2) • E t + Real.sin (t / 2) • M (E t) := by
    funext t
    simp only [E, M, spinActionLinear_apply, cliffordPolynomialRealize_clifford_smul,
      cliffordPolynomialRealize_cliffordLinearSubst, linearSubstMap_spinMatrix_spinRotor,
      Pi.smul_apply, coe_spinRotor, cliffordCoordinates_apply, cliffordCoordinateMap_apply,
      LinearMap.mulLeft_apply, smul_eq_mul, add_mul, smul_mul_assoc, one_mul, map_add, map_smul]
    rfl
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [zero_div, Real.cos_zero, Real.sin_zero, planeRotation_zero, one_smul, zero_smul,
    add_zero, zero_add, map_neg, smul_neg, neg_zero]
  simp only [polynomialSpinGenerator, map_add, map_neg, map_smul, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply, cliffordPolynomialRealize_clifford_smul, cliffordCoordinates_apply, M,
    smul_eq_mul, B, Function.comp_apply, planeRotation_zero]
  rw [cliffordCoordinateMap_apply, LinearMap.mulLeft_apply]

/-! ## The Casimir operators commute with the actions -/

/-- **`C_B(H)` commutes with `L(s)`** on Clifford polynomials: `C_B(H) = Δ_S = (n − 2) Γ − Γ²` and
`Γ` commutes with `L(s)` (`polynomialAngular_spinActionLinear`). -/
theorem polynomialCasimirH_spinActionLinear (s : spinGroup (euclideanQuadraticForm n))
    (f : CliffordPolynomial n) :
    polynomialCasimirH (spinActionLinear s f) = spinActionLinear s (polynomialCasimirH f) := by
  rw [polynomialCasimirH_eq, polynomialCasimirH_eq, polynomialLaplaceBeltrami_eq_angular,
    polynomialLaplaceBeltrami_eq_angular, polynomialAngular_spinActionLinear,
    polynomialAngular_spinActionLinear, map_sub, map_smul]

/-- **`C_B(L)` commutes with `L(s)`** on Clifford polynomials [DSS92, II.1.11.1, p. 209]:
`C_B(L) = Δ_S + Γ − n(n − 1)/8`. -/
theorem polynomialCasimirL_spinActionLinear (s : spinGroup (euclideanQuadraticForm n))
    (f : CliffordPolynomial n) :
    polynomialCasimirL (spinActionLinear s f) = spinActionLinear s (polynomialCasimirL f) := by
  rw [polynomialCasimirL_eq, polynomialCasimirL_eq, ← polynomialCasimirH_eq,
    ← polynomialCasimirH_eq, polynomialCasimirH_spinActionLinear,
    polynomialAngular_spinActionLinear, map_sub, map_add, map_smul]

/-- **`C_B(H)` commutes with `H(s)`** on Clifford polynomials [DSS92, II.1.11.1, p. 209]:
`H(s) f = f ∘ A_s` with `A_s ∈ O(n)`, and `Δ_S` commutes with orthogonal substitutions
(`polynomialLaplaceBeltrami_cliffordLinearSubst`). -/
theorem polynomialCasimirH_cliffordLinearSubst_spinMatrix
    (s : spinGroup (euclideanQuadraticForm n)) (f : CliffordPolynomial n) :
    polynomialCasimirH (cliffordLinearSubst (spinMatrix s) f) =
      cliffordLinearSubst (spinMatrix s) (polynomialCasimirH f) := by
  rw [polynomialCasimirH_eq, polynomialCasimirH_eq, ← orthogonalMatrix_spinOrthogonal,
    polynomialLaplaceBeltrami_cliffordLinearSubst]

/-- `L(s)` commutes with the projections onto the pieces `M_k`, `ω M_k` of `L²(σ; Cl_{0,n})`. -/
theorem starProjection_sphericalDiracPiece_sphereSpinL2 (s : spinGroup (euclideanQuadraticForm n))
    (i : ℕ ⊕ ℕ) (f : CliffordSphereL2 n) :
    (sphericalDiracPiece n i).starProjection (sphereSpinL2 s f) =
      sphereSpinL2 s ((sphericalDiracPiece n i).starProjection f) := by
  cases i with
  | inl k =>
    exact starProjection_linearIsometryEquiv_apply _
      (map_sphereSpinL2_sphericalMonogenicL2 s k) f
  | inr k =>
    exact starProjection_linearIsometryEquiv_apply _
      (map_sphereSpinL2_sphericalMonogenicPositionL2 s k) f

/-- **`Γ` commutes with `L(s)` on `L²(σ; Cl_{0,n})`**, and so do `C_B(H) = Δ_S` and `C_B(L)`
[DSS92, II.1.11.1, p. 209]: `L(s)` maps each graph into itself. All three are diagonal along
`⨁̂ M_k ⊕ ⨁̂ ω M_k`, whose projections `L(s)` commutes with
(`starProjection_sphericalDiracPiece_sphereSpinL2`, `mem_graph_diagonalOperator_map`). -/
theorem sphereSpinL2_mem_graph_sphereAngularL2 (s : spinGroup (euclideanQuadraticForm n))
    {f g : CliffordSphereL2 n} (h : (f, g) ∈ (sphereAngularL2 n).graph) :
    (sphereSpinL2 s f, sphereSpinL2 s g) ∈ (sphereAngularL2 n).graph :=
  mem_graph_diagonalOperator_map _ sphericalDiracPiece_isHilbertSum _
    (starProjection_sphericalDiracPiece_sphereSpinL2 s) h

/-- `C_B(H) = Δ_S` commutes with `L(s)` on `L²(σ; Cl_{0,n})`. -/
theorem sphereSpinL2_mem_graph_sphereCasimirHL2 (s : spinGroup (euclideanQuadraticForm n))
    {f g : CliffordSphereL2 n} (h : (f, g) ∈ (sphereCasimirHL2 n).graph) :
    (sphereSpinL2 s f, sphereSpinL2 s g) ∈ (sphereCasimirHL2 n).graph :=
  mem_graph_diagonalOperator_map _ sphericalDiracPiece_isHilbertSum _
    (starProjection_sphericalDiracPiece_sphereSpinL2 s) h

/-- `C_B(L)` commutes with `L(s)` on `L²(σ; Cl_{0,n})`. -/
theorem sphereSpinL2_mem_graph_sphereCasimirLL2 (s : spinGroup (euclideanQuadraticForm n))
    {f g : CliffordSphereL2 n} (h : (f, g) ∈ (sphereCasimirLL2 n).graph) :
    (sphereSpinL2 s f, sphereSpinL2 s g) ∈ (sphereCasimirLL2 n).graph :=
  mem_graph_diagonalOperator_map _ sphericalDiracPiece_isHilbertSum _
    (starProjection_sphericalDiracPiece_sphereSpinL2 s) h

end CliffordAnalysis
