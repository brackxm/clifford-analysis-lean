/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.ConjugateDirac
public import CliffordAnalysis.CK.Boundary
public import CliffordAnalysis.Examples.NonVanishing

/-!
# `Δ_{n+1}` is not the zero map, and `D̄ ≠ D`

`CK/ConjugateDirac.lean` proves `D D̄ = D̄ D = Δ_{n+1}` and concludes that CK-monogenic
polynomials are harmonic.  Both statements would be empty if `ckLaplacian` were `0`, or if
`ckConjugateDirac` were `ckDirac` (then `D̄ D = D²`, and the theorem would say something else).
The witnesses:

* `Δ_{n+1}(x₀²) = 2 ≠ 0`, in every dimension (`ckLaplacian_timeCoordinate_sq`), so
  `ckLaplacian ≠ 0`;
* on the spatial coordinate `x_i`, `D x_i = eᵢ` and `D̄ x_i = −eᵢ`, which differ because
  `eᵢ ≠ 0` (`ckConjugateDirac_ne_ckDirac`).
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

namespace Examples

/-- A boundary lift vanishes only at `0`: `ckBoundaryEval` is a left inverse. -/
theorem ckBoundaryLift_ne_zero {n : ℕ} {f : CliffordPolynomial n} (hf : f ≠ 0) :
    ckBoundaryLift f ≠ 0 := by
  intro h
  exact hf (by simpa [h] using (ckBoundaryEval_boundaryLift f).symm)

/-- `Δ_{n+1}(x₀²) = 2`. -/
theorem ckLaplacian_timeCoordinate_sq (n : ℕ) :
    ckLaplacian (CKPolynomial.ofMvPolynomial (MvPolynomial.X none ^ 2) : CKPolynomial n) =
      (2 : ℝ) • ckBoundaryLift (CliffordPolynomial.ofClifford 1) := by
  rw [ckLaplacian, Fintype.sum_option]
  have h2 : (2 : MvPolynomial (Option (Fin n)) ℝ) = (2 : ℝ) • 1 := by
    rw [Algebra.smul_def, mul_one, map_ofNat]
  have hd : MvPolynomial.pderiv (none : Option (Fin n)) (2 : MvPolynomial (Option (Fin n)) ℝ) = 0 := by
    rw [h2, Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero]
  simp only [CKPolynomial.ofMvPolynomial, ckPartialDerivative_tmul, CliffordPolynomial.ofClifford,
    ckBoundaryLift_tmul]
  simp [MvPolynomial.pderiv_X, hd]
  rw [h2, CKPolynomial.tmul, TensorProduct.tmul_smul]

/-- **`Δ_{n+1}` is not the zero map.** -/
theorem ckLaplacian_ne_zero (n : ℕ) :
    (ckLaplacian : CKPolynomial n → CKPolynomial n) ≠ 0 := by
  intro h
  have := ckLaplacian_timeCoordinate_sq n
  rw [h] at this
  exact smul_ne_zero two_ne_zero
    (ckBoundaryLift_ne_zero (CliffordPolynomial.ofClifford_ne_zero one_ne_zero)) this.symm

/-- **`D̄ ≠ D`** in positive dimension: on the lifted coordinate `x_i` the two operators give
`∓` the nonzero constant `eᵢ`. -/
theorem ckConjugateDirac_ne_ckDirac {n : ℕ} (hn : 0 < n) :
    (ckConjugateDirac : CKPolynomial n → CKPolynomial n) ≠ ckDirac := by
  intro h
  set g := polynomialDirac (CliffordPolynomial.coordinate (⟨0, hn⟩ : Fin n))
  have hg : ckBoundaryLift g ≠ 0 :=
    ckBoundaryLift_ne_zero (polynomialDirac_coordinate_ne_zero _)
  have := congrFun h (ckBoundaryLift (CliffordPolynomial.coordinate (⟨0, hn⟩ : Fin n)))
  rw [ckConjugateDirac, ckDirac, ckTimeDerivative_boundaryLift, ckSpatialDirac_boundaryLift,
    zero_sub, zero_add, neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at this
  exact this.elim (fun h2 => two_ne_zero h2) hg

end Examples

end CliffordAnalysis
