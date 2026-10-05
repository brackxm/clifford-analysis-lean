/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.CK.FueterSce
import CliffordAnalysis.Axial.Basic

/-!
# The axial monomials as smooth axial functions

`CK/FueterSce.lean` runs Sce's recursion on coefficient arrays of the axial monomials `x₀ᵃ xᵇ`,
with the index shifts `∂₀(x₀ᵃ xᵇ) = a x₀ᵃ⁻¹ xᵇ` and `D(x₀ᵃ xᵇ⁺¹) = −κ(b+1) x₀ᵃ xᵇ`.
`Axial/Basic.lean` computes the same operators analytically, on axial functions
`a(x₀, |x|²) + x b(x₀, |x|²)`.  This file connects the two.

* `ckRealize` realizes a CK polynomial as a function of `(x₀, x)`, an algebra homomorphism.
* Since `x² = −|x|²`, the monomial `x₀ᵃ x²ᵏ` realizes to the axial function with
  `a = x₀ᵃ (−s)ᵏ`, `b = 0`, and `x₀ᵃ x²ᵏ⁺¹` to the one with `a = 0`, `b = x₀ᵃ (−s)ᵏ`
  (`ckRealize_ckAxialMonomial_even`, `ckRealize_ckAxialMonomial_odd`).
* **The two computations agree**: the smooth operator `∂₀ + D` of the realized monomial, computed
  by the Vekua-type formula `smoothCKDirac_smoothAxial`, is the realization of the polynomial
  `ckDirac` of the monomial, computed by the index shifts with their constants `κ`
  (`smoothCKDirac_ckRealize_ckAxialMonomial`).  Neither side is used to prove the other.
* The same for the Laplacian: `smoothCKLaplacian_smoothAxial` on the realized monomial is the
  realization of `∂₀² − D²` computed by the index shifts
  (`smoothCKLaplacian_ckRealize_ckAxialMonomial`).

What is checked is the two operators on the axial monomials.  That the realization intertwines
`ckDirac` with `smoothCKDirac`, and `ckLaplacian` with `smoothCKLaplacian`, on every CK polynomial
is proved in `Axial/RealizationIntertwining.lean`.
-/

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

variable {n : ℕ}

/-- The CK variables at a point `(x₀, x)`: `none ↦ x₀`, `some i ↦ xᵢ`. -/
def ckEvalPoint (p : ℝ × EuclideanPoint n) : Option (Fin n) → ℝ :=
  fun o => o.elim p.1 p.2

/-- Realization of CK polynomials as Clifford-valued functions of `(x₀, x)`:
`(c ⊗ q)♯(x₀, x) = q(x₀, x) c`, as an algebra homomorphism. -/
def ckRealize (n : ℕ) :
    CKPolynomial n →ₐ[ℝ] (ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :=
  Algebra.TensorProduct.lift
    (Pi.constAlgHom ℝ (ℝ × EuclideanPoint n) (EuclideanCliffordAlgebra n))
    ((AlgHom.compLeft (Algebra.ofId ℝ (EuclideanCliffordAlgebra n)) (ℝ × EuclideanPoint n)).comp
      (MvPolynomial.aeval fun o (p : ℝ × EuclideanPoint n) => ckEvalPoint p o))
    (fun c q => by
      change _ * _ = _ * _
      funext p
      exact (Algebra.commutes (R := ℝ) _ c).symm)

theorem ckRealize_tmul (c : EuclideanCliffordAlgebra n) (q : MvPolynomial (Option (Fin n)) ℝ)
    (p : ℝ × EuclideanPoint n) :
    ckRealize n (CKPolynomial.tmul c q) p = MvPolynomial.eval (ckEvalPoint p) q • c := by
  have hq : MvPolynomial.aeval (fun o (p : ℝ × EuclideanPoint n) => ckEvalPoint p o) q p =
      MvPolynomial.eval (ckEvalPoint p) q := by
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add q r hq hr => simp [hq, hr]
    | mul_X q o hq => simp [hq]
  simp only [ckRealize, CKPolynomial.tmul, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
    Pi.constAlgHom_apply, Pi.mul_apply, AlgHom.compLeft_apply, Algebra.smul_def]
  rw [Function.const_apply, Function.comp_apply, hq, Algebra.ofId_apply]
  exact (Algebra.commutes (R := ℝ) _ c).symm

/-- The spatial position vector realizes to `x`. -/
theorem ckRealize_ckSpatialPosition (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckSpatialPosition n) p = CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 := by
  rw [ckSpatialPosition, map_sum, Finset.sum_apply, ι_eq_sum_smul_generator]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ckRealize_tmul, MvPolynomial.eval_X]
  rfl

/-- `x₀ᵃ` realizes to `x₀ᵃ`. -/
theorem ckRealize_timePow (a : ℕ) (p : ℝ × EuclideanPoint n) :
    ckRealize n (CKPolynomial.tmul 1 (X none ^ a)) p = p.1 ^ a • (1 : EuclideanCliffordAlgebra n) := by
  rw [ckRealize_tmul, map_pow, MvPolynomial.eval_X]
  rfl

/-- `x²ᵏ = (−|x|²)ᵏ`. -/
theorem ι_pow_even (x : EuclideanPoint n) (k : ℕ) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ (2 * k) =
      (-euclideanSqNorm x) ^ k • (1 : EuclideanCliffordAlgebra n) := by
  rw [pow_mul, sq, ι_mul_ι_self, smul_pow, one_pow]

/-- `x²ᵏ⁺¹ = (−|x|²)ᵏ x`. -/
theorem ι_pow_odd (x : EuclideanPoint n) (k : ℕ) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ (2 * k + 1) =
      (-euclideanSqNorm x) ^ k • CliffordAlgebra.ι (euclideanQuadraticForm n) x := by
  rw [pow_succ, ι_pow_even, smul_mul_assoc, one_mul]

/-- **`x₀ᵃ x²ᵏ` is the axial function with `a = x₀ᵃ (−s)ᵏ`, `b = 0`.** -/
theorem ckRealize_ckAxialMonomial_even (a k : ℕ) :
    ckRealize n (ckAxialMonomial n a (2 * k)) =
      smoothAxial n (fun q => q.1 ^ a * (-q.2) ^ k) (fun _ => 0) := by
  funext p
  rw [ckAxialMonomial, map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, ckRealize_timePow,
    ckRealize_ckSpatialPosition, ι_pow_even, smoothAxial, zero_smul, add_zero, smul_mul_smul_comm,
    one_mul]

/-- **`x₀ᵃ x²ᵏ⁺¹` is the axial function with `a = 0`, `b = x₀ᵃ (−s)ᵏ`.** -/
theorem ckRealize_ckAxialMonomial_odd (a k : ℕ) :
    ckRealize n (ckAxialMonomial n a (2 * k + 1)) =
      smoothAxial n (fun _ => 0) (fun q => q.1 ^ a * (-q.2) ^ k) := by
  funext p
  rw [ckAxialMonomial, map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, ckRealize_timePow,
    ckRealize_ckSpatialPosition, ι_pow_odd, smoothAxial, zero_smul, zero_add, smul_mul_smul_comm,
    one_mul]

/-! ### The coefficient derivatives of a monomial -/

theorem axialTimeDeriv_monomial (a k : ℕ) (q : ℝ × ℝ) :
    axialTimeDeriv (fun q : ℝ × ℝ => q.1 ^ a * (-q.2) ^ k) q =
      (a : ℝ) * q.1 ^ (a - 1) * (-q.2) ^ k := by
  obtain ⟨t, s⟩ := q
  exact axialTimeDeriv_eq_of_hasDerivAt (by fun_prop) ((hasDerivAt_pow a t).mul_const ((-s) ^ k))

theorem axialRadialDeriv_monomial (a k : ℕ) (q : ℝ × ℝ) :
    axialRadialDeriv (fun q : ℝ × ℝ => q.1 ^ a * (-q.2) ^ k) q =
      -((k : ℝ) * q.1 ^ a * (-q.2) ^ (k - 1)) := by
  obtain ⟨t, s⟩ := q
  refine axialRadialDeriv_eq_of_hasDerivAt (by fun_prop) ?_
  convert ((hasDerivAt_neg s).pow k).const_mul (t ^ a) using 1
  ring

theorem axialTimeDeriv_zero (q : ℝ × ℝ) : axialTimeDeriv (fun _ : ℝ × ℝ => (0 : ℝ)) q = 0 := by
  simp [axialTimeDeriv]

theorem axialRadialDeriv_zero (q : ℝ × ℝ) :
    axialRadialDeriv (fun _ : ℝ × ℝ => (0 : ℝ)) q = 0 := by
  simp [axialRadialDeriv]

/-- `∂₀ (c x₀ᵃ (−s)ᵏ) = c a x₀ᵃ⁻¹ (−s)ᵏ`, as functions. -/
theorem axialTimeDeriv_const_mul_monomial (c : ℝ) (a k : ℕ) :
    axialTimeDeriv (fun q : ℝ × ℝ => c * (q.1 ^ a * (-q.2) ^ k)) =
      fun q => c * ((a : ℝ) * (q.1 ^ (a - 1) * (-q.2) ^ k)) := by
  funext ⟨t, s⟩
  refine axialTimeDeriv_eq_of_hasDerivAt (by fun_prop) ?_
  convert ((hasDerivAt_pow a t).mul_const ((-s) ^ k)).const_mul c using 1
  ring

/-- `∂_s (c x₀ᵃ (−s)ᵏ) = −c k x₀ᵃ (−s)ᵏ⁻¹`, as functions. -/
theorem axialRadialDeriv_const_mul_monomial (c : ℝ) (a k : ℕ) :
    axialRadialDeriv (fun q : ℝ × ℝ => c * (q.1 ^ a * (-q.2) ^ k)) =
      fun q => c * (-(k : ℝ) * (q.1 ^ a * (-q.2) ^ (k - 1))) := by
  funext ⟨t, s⟩
  refine axialRadialDeriv_eq_of_hasDerivAt (by fun_prop) ?_
  convert (((hasDerivAt_neg s).pow k).const_mul (t ^ a)).const_mul c using 1
  ring

theorem axialTimeDeriv_monomial_eq (a k : ℕ) :
    axialTimeDeriv (fun q : ℝ × ℝ => q.1 ^ a * (-q.2) ^ k) =
      fun q => (a : ℝ) * (q.1 ^ (a - 1) * (-q.2) ^ k) := by
  simpa only [one_mul] using axialTimeDeriv_const_mul_monomial 1 a k

theorem axialRadialDeriv_monomial_eq (a k : ℕ) :
    axialRadialDeriv (fun q : ℝ × ℝ => q.1 ^ a * (-q.2) ^ k) =
      fun q => -(k : ℝ) * (q.1 ^ a * (-q.2) ^ (k - 1)) := by
  simpa only [one_mul] using axialRadialDeriv_const_mul_monomial 1 a k

theorem axialTimeDeriv_zero_eq : axialTimeDeriv (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 :=
  funext axialTimeDeriv_zero

theorem axialRadialDeriv_zero_eq : axialRadialDeriv (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 :=
  funext axialRadialDeriv_zero

/-! ### The two computations of `∂₀ + D` agree -/

/-- **The smooth and the polynomial `∂₀ + D` agree on the axial monomials**: the Vekua-type
formula of `Axial/Basic.lean`, applied to the realization of `x₀ᵃ xᵇ`, gives the realization of
the index-shift formula of `CK/FueterSce.lean`, `κ` constants included. -/
theorem smoothCKDirac_ckRealize_ckAxialMonomial (a b : ℕ) :
    smoothCKDirac (ckRealize n (ckAxialMonomial n a b)) =
      ckRealize n (ckDirac (ckAxialMonomial n a b)) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' b
  · have hd : Differentiable ℝ (fun q : ℝ × ℝ => q.1 ^ a * (-q.2) ^ k) := by fun_prop
    rw [ckRealize_ckAxialMonomial_even, smoothCKDirac_smoothAxial hd (differentiable_const 0),
      ckDirac, ckTimeDerivative_ckAxialMonomial, map_add, map_smul, ckRealize_ckAxialMonomial_even]
    funext p
    rcases k with _ | j
    · rw [show 2 * 0 = 0 from rfl, ckSpatialDirac_ckAxialMonomial_zero, map_zero, add_zero]
      simp only [smoothAxial, axialTimeDeriv_monomial, axialRadialDeriv_monomial,
        axialTimeDeriv_zero, axialRadialDeriv_zero, Pi.smul_apply, smul_add, smul_smul]
      push_cast
      module
    · rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, ckSpatialDirac_ckAxialMonomial_succ,
        map_smul, ckRealize_ckAxialMonomial_odd]
      have hκ : positionPowerDiracConstant n 0 (2 * j + 1 + 1) = 2 * j + 2 := by
        have he : Even (2 * j + 1 + 1) := ⟨j + 1, by ring⟩
        simp only [positionPowerDiracConstant, he, ite_true]
        push_cast
        ring
      simp only [smoothAxial, axialTimeDeriv_monomial, axialRadialDeriv_monomial,
        axialTimeDeriv_zero, axialRadialDeriv_zero, Pi.add_apply, Pi.smul_apply, smul_add,
        smul_smul, hκ, Nat.add_sub_cancel]
      push_cast
      module
  · have hd : Differentiable ℝ (fun q : ℝ × ℝ => q.1 ^ a * (-q.2) ^ k) := by fun_prop
    rw [ckRealize_ckAxialMonomial_odd, smoothCKDirac_smoothAxial (differentiable_const 0) hd,
      ckDirac, ckTimeDerivative_ckAxialMonomial, ckSpatialDirac_ckAxialMonomial_succ, map_add,
      map_smul, map_smul, ckRealize_ckAxialMonomial_odd, ckRealize_ckAxialMonomial_even]
    have hκ : positionPowerDiracConstant n 0 (2 * k + 1) = 2 * k + n := by
      have ho : ¬Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
      simp only [positionPowerDiracConstant, ho, ite_false]
      push_cast
      ring
    funext p
    simp only [smoothAxial, axialTimeDeriv_monomial, axialRadialDeriv_monomial,
      axialTimeDeriv_zero, axialRadialDeriv_zero, Pi.add_apply, Pi.smul_apply, smul_add,
      smul_smul, hκ]
    rcases k with _ | j
    · push_cast
      module
    · simp only [Nat.add_sub_cancel]
      push_cast
      module

/-! ### The two computations of `Δ_{n+1}` agree -/

/-- **The smooth and the polynomial `Δ_{n+1}` agree on the axial monomials**: the formula
`smoothCKLaplacian_smoothAxial`, applied to the realization of `x₀ᵃ xᵇ`, gives the realization of
`∂₀² − D²` computed by the index shifts of `CK/FueterSce.lean`. -/
theorem smoothCKLaplacian_ckRealize_ckAxialMonomial (a b : ℕ) :
    smoothCKLaplacian (ckRealize n (ckAxialMonomial n a b)) =
      ckRealize n (ckLaplacian (ckAxialMonomial n a b)) := by
  have hT : ∀ b, ckTimeDerivative (ckTimeDerivative (ckAxialMonomial n a b)) =
      (a : ℝ) • ((a - 1 : ℕ) : ℝ) • ckAxialMonomial n (a - 1 - 1) b := by
    intro b
    rw [ckTimeDerivative_ckAxialMonomial, LinearMap.map_smul_of_tower,
      ckTimeDerivative_ckAxialMonomial]
  have hc : ∀ k, ContDiff ℝ 2 (fun q : ℝ × ℝ => q.1 ^ a * (-q.2) ^ k) := fun k => by fun_prop
  rw [ckLaplacian_eq_time_add_neg_dirac, hT, map_add, map_smul, map_smul, map_smul]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' b
  · rw [ckRealize_ckAxialMonomial_even, smoothCKLaplacian_smoothAxial (hc k) contDiff_const,
      ckRealize_ckAxialMonomial_even]
    rcases k with _ | j
    · rw [show 2 * 0 = 0 from rfl, ckSpatialDirac_ckAxialMonomial_zero, ckSpatialDirac_zero,
        map_zero, smul_zero, add_zero]
      funext p
      simp only [smoothAxial, axialTimeDeriv_monomial_eq, axialRadialDeriv_monomial_eq,
        axialTimeDeriv_const_mul_monomial, axialRadialDeriv_const_mul_monomial,
        axialTimeDeriv_zero_eq, axialRadialDeriv_zero_eq, Pi.smul_apply, smul_add, smul_smul]
      push_cast
      module
    · have hκ₂ : positionPowerDiracConstant n 0 (2 * j + 1 + 1) = 2 * j + 2 := by
        have he : Even (2 * j + 1 + 1) := ⟨j + 1, by ring⟩
        simp only [positionPowerDiracConstant, he, ite_true]
        push_cast
        ring
      have hκ₁ : positionPowerDiracConstant n 0 (2 * j + 1) = 2 * j + n := by
        have ho : ¬Even (2 * j + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one j)
        simp only [positionPowerDiracConstant, ho, ite_false]
        push_cast
        ring
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, ckSpatialDirac_ckAxialMonomial_succ,
        ckSpatialDirac_real_smul, ckSpatialDirac_ckAxialMonomial_succ, map_smul, map_smul,
        ckRealize_ckAxialMonomial_even, hκ₂, hκ₁]
      funext p
      simp only [smoothAxial, axialTimeDeriv_monomial_eq, axialRadialDeriv_monomial_eq,
        axialTimeDeriv_const_mul_monomial, axialRadialDeriv_const_mul_monomial,
        axialTimeDeriv_zero_eq, axialRadialDeriv_zero_eq, Pi.add_apply, Pi.smul_apply, smul_add,
        smul_smul, Nat.add_sub_cancel]
      rcases j with _ | i
      · push_cast
        module
      · simp only [Nat.add_sub_cancel]
        push_cast
        module
  · rw [ckRealize_ckAxialMonomial_odd, smoothCKLaplacian_smoothAxial contDiff_const (hc k),
      ckRealize_ckAxialMonomial_odd, ckSpatialDirac_ckAxialMonomial_succ, ckSpatialDirac_real_smul]
    have hκ₁ : positionPowerDiracConstant n 0 (2 * k + 1) = 2 * k + n := by
      have ho : ¬Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
      simp only [positionPowerDiracConstant, ho, ite_false]
      push_cast
      ring
    rcases k with _ | j
    · rw [show 2 * 0 = 0 from rfl, ckSpatialDirac_ckAxialMonomial_zero, smul_zero, map_zero,
        smul_zero, add_zero]
      funext p
      simp only [smoothAxial, axialTimeDeriv_monomial_eq, axialRadialDeriv_monomial_eq,
        axialTimeDeriv_const_mul_monomial, axialRadialDeriv_const_mul_monomial,
        axialTimeDeriv_zero_eq, axialRadialDeriv_zero_eq, Pi.smul_apply, smul_add, smul_smul]
      push_cast
      module
    · have hκ₂ : positionPowerDiracConstant n 0 (2 * j + 1 + 1) = 2 * j + 2 := by
        have he : Even (2 * j + 1 + 1) := ⟨j + 1, by ring⟩
        simp only [positionPowerDiracConstant, he, ite_true]
        push_cast
        ring
      rw [hκ₁, show 2 * (j + 1) = (2 * j + 1) + 1 by ring, ckSpatialDirac_ckAxialMonomial_succ,
        map_smul, map_smul, ckRealize_ckAxialMonomial_odd, hκ₂]
      funext p
      simp only [smoothAxial, axialTimeDeriv_monomial_eq, axialRadialDeriv_monomial_eq,
        axialTimeDeriv_const_mul_monomial, axialRadialDeriv_const_mul_monomial,
        axialTimeDeriv_zero_eq, axialRadialDeriv_zero_eq, Pi.add_apply, Pi.smul_apply, smul_add,
        smul_smul, Nat.add_sub_cancel]
      rcases j with _ | i
      · push_cast
        module
      · simp only [Nat.add_sub_cancel]
        push_cast
        module

end CliffordAnalysis
