/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.CK.Dirac

/-!
# The conjugate CK operator and `D D̄ = D̄ D = Δ_{n+1}`

[BDS82, 8.3–8.4, pp. 45–47] ([DSS92, II.0.1.4, p. 139] likewise): with the conjugate operator
`D̄ = ∂₀ − ∑ eᵢ∂ᵢ`, one has `D D̄ = D̄ D = Δ_{m+1}`, so every monogenic function is harmonic in
all `m + 1` variables.  In the library's CK setting `D = ∂₀ + D̲` is `ckDirac`, the spatial
operator `D̲` acts on `n` variables, and the Laplacian is on the `n + 1` variables
`Option (Fin n)`:

* `ckConjugateDirac f = ∂₀ f − D̲ f`;
* `ckLaplacian f = ∑_{v : Option (Fin n)} ∂_v ∂_v f`, which splits as `∂₀² f + ∑ᵢ ∂ᵢ² f`
  (`ckLaplacian_eq_time_add_spatial`).

The proof is the classical one.  `∂₀` commutes with `D̲` (`ckTimeDerivative_ckSpatialDirac`),
because it commutes with every `∂ᵢ` and with left multiplication by `eᵢ`, so the cross terms of
`(∂₀ ± D̲)(∂₀ ∓ D̲)` cancel; and `D̲² = −∑ᵢ ∂ᵢ²` (`ckSpatialDirac_sq`) is the abstract
`euclideanDirac_sq` applied to the spatial CK derivatives, exactly as `polynomialDirac_sq` is on
`CliffordPolynomial`.  The consequence is `ckLaplacian_eq_zero_of_ckDirac_eq_zero`:
CK-monogenic polynomials are harmonic in `n + 1` variables.

This does not identify `ckDirac` with the Dirac operator of `Cl_{0,n+1}` (`R9`/`F10`): `D̄` here
is defined in the CK coordinates, with coefficients in the spatial algebra `Cl_{0,n}`.

See the reference key in the repository README.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- CK coordinate derivatives commute. -/
theorem ckPartialDerivative_comm_apply
    {n : ℕ} (v w : Option (Fin n)) (f : CKPolynomial n) :
    ckPartialDerivative v (ckPartialDerivative w f) =
      ckPartialDerivative w (ckPartialDerivative v f) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change ckPartialDerivative v (ckPartialDerivative w (CKPolynomial.tmul a p)) =
        ckPartialDerivative w (ckPartialDerivative v (CKPolynomial.tmul a p))
      simp only [ckPartialDerivative_tmul, mvPolynomial_pderiv_comm v w p]
  | add f g hf hg => simp only [map_add, hf, hg]

/-- The Laplacian in all `n + 1` CK variables, `Δ_{n+1} = ∑_v ∂_v²`. -/
def ckLaplacian {n : ℕ} (f : CKPolynomial n) : CKPolynomial n :=
  ∑ v : Option (Fin n), ckPartialDerivative v (ckPartialDerivative v f)

/-- `Δ_{n+1} = ∂₀² + ∑ᵢ ∂ᵢ²`. -/
theorem ckLaplacian_eq_time_add_spatial {n : ℕ} (f : CKPolynomial n) :
    ckLaplacian f =
      ckTimeDerivative (ckTimeDerivative f) +
        ∑ i, ckSpatialPartialDerivative i (ckSpatialPartialDerivative i f) := by
  rw [ckLaplacian, Fintype.sum_option]
  rfl

/-- The conjugate CK operator `D̄ = ∂₀ − D̲` ([BDS82, 8.3, p. 46]). -/
def ckConjugateDirac {n : ℕ} (f : CKPolynomial n) : CKPolynomial n :=
  ckTimeDerivative f - ckSpatialDirac f

/-- The spatial CK Dirac operator kills `0`. -/
theorem ckSpatialDirac_zero {n : ℕ} : ckSpatialDirac (0 : CKPolynomial n) = 0 := by
  simp only [ckSpatialDirac_eq_sum, map_zero, smul_zero, Finset.sum_const_zero]

/-- The spatial CK Dirac operator is additive under subtraction. -/
theorem ckSpatialDirac_sub {n : ℕ} (f g : CKPolynomial n) :
    ckSpatialDirac (f - g) = ckSpatialDirac f - ckSpatialDirac g := by
  simp only [ckSpatialDirac_eq_sum, map_sub, smul_sub, Finset.sum_sub_distrib]

/-- The spatial CK Dirac operator is additive. -/
theorem ckSpatialDirac_add {n : ℕ} (f g : CKPolynomial n) :
    ckSpatialDirac (f + g) = ckSpatialDirac f + ckSpatialDirac g := by
  simp only [ckSpatialDirac_eq_sum, map_add, smul_add, Finset.sum_add_distrib]

/-- `D̲² = −∑ᵢ ∂ᵢ²` on CK polynomials: the abstract Dirac square on the spatial derivatives. -/
theorem ckSpatialDirac_sq {n : ℕ} (f : CKPolynomial n) :
    ckSpatialDirac (ckSpatialDirac f) =
      -∑ i, ckSpatialPartialDerivative i (ckSpatialPartialDerivative i f) := by
  simpa [ckSpatialDirac, euclideanLaplacian, coordinateLaplacian] using
    (euclideanDirac_sq
      (fun i => ckSpatialPartialDerivative (n := n) i)
      (fun i j g => ckPartialDerivative_comm_apply (some i) (some j) g)
      f)

/-- `∂₀` commutes with the spatial Dirac operator. -/
theorem ckTimeDerivative_ckSpatialDirac {n : ℕ} (f : CKPolynomial n) :
    ckTimeDerivative (ckSpatialDirac f) = ckSpatialDirac (ckTimeDerivative f) := by
  simp only [ckSpatialDirac_eq_sum, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg _ (ckPartialDerivative_comm_apply none (some i) f)

/-- **`D D̄ = Δ_{n+1}`** ([BDS82, 8.4, p. 47]). -/
theorem ckDirac_ckConjugateDirac {n : ℕ} (f : CKPolynomial n) :
    ckDirac (ckConjugateDirac f) = ckLaplacian f := by
  rw [ckDirac, ckConjugateDirac, map_sub, ckSpatialDirac_sub, ckSpatialDirac_sq,
    ckTimeDerivative_ckSpatialDirac, ckLaplacian_eq_time_add_spatial]
  abel

/-- **`D̄ D = Δ_{n+1}`** ([BDS82, 8.4, p. 47]). -/
theorem ckConjugateDirac_ckDirac {n : ℕ} (f : CKPolynomial n) :
    ckConjugateDirac (ckDirac f) = ckLaplacian f := by
  rw [ckConjugateDirac, ckDirac, map_add, ckSpatialDirac_add, ckSpatialDirac_sq,
    ckTimeDerivative_ckSpatialDirac, ckLaplacian_eq_time_add_spatial]
  abel

/-- **A CK-monogenic polynomial is harmonic in all `n + 1` variables**
([BDS82, 8.4, p. 47]). -/
theorem ckLaplacian_eq_zero_of_ckDirac_eq_zero {n : ℕ} {f : CKPolynomial n}
    (hf : ckDirac f = 0) : ckLaplacian f = 0 := by
  rw [← ckConjugateDirac_ckDirac, hf, ckConjugateDirac, map_zero, ckSpatialDirac_zero, sub_zero]

end CliffordAnalysis
