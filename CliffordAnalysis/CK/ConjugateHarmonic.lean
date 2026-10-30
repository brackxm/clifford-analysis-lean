/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Gegenbauer
public import CliffordAnalysis.CK.HarmonicScalarPart
public import CliffordAnalysis.Polynomial.Almansi

/-!
# Paravector-valued conjugate harmonics

For `1 ≤ n`, every harmonic polynomial `U` on `ℝ^{n+1}` is the scalar part of a monogenic
polynomial whose values are *paravectors*, `F = U − ∑ᵢ eᵢ uᵢ` (`exists_paravector_conjugate`,
`ckScalarPart_paravector`): the `uᵢ` are conjugate harmonics of `U` in the sense of the Riesz
system.  `CK/HarmonicScalarPart.lean` already lifts `U` to *some* monogenic polynomial
([BDS82, 8.6]); that lift takes values in all grades, and this file supplies the paravector one.
For `n = 0` it fails, as the scalar statement does (`not_exists_paravector_conjugate_X`).

## The argument

`F = D̄ h` for a harmonic `h` with `∂₀ h = U`: then `D F = D D̄ h = Δ h = 0`
(`ckDirac_ckConjugateDirac`) and `D̄ h = ∂₀ h − ∑ᵢ eᵢ ∂ᵢ h`.  The harmonic `x₀`-primitive `h`
(`exists_harmonic_pderiv_none_eq`) comes from three facts:

* `D` is onto the Clifford polynomials for `0 < n` (`polynomialDirac_surjective`): on
  `f = ∑ₛ xˢ Mₛ`, the Fischer decomposition, `φ = −∑ₛ κ(s+1)⁻¹ xˢ⁺¹ Mₛ` has `D φ = f`, the
  constants `κ` being positive (`positionPowerDiracConstant_succ_pos`);
* hence a monogenic `F` has a monogenic `x₀`-primitive `Φ = CK(φ)`, `D φ = −F|_{x₀=0}`, since
  `∂₀ CK(φ) = −CK(D φ)` (`ckTimeDerivative_ckExtension`) and CK is unique
  (`exists_ckDirac_eq_zero_ckTimeDerivative_eq`);
* applied to the [BDS82, 8.6] lift of `U`, the scalar part `h = [Φ]₀` is harmonic, since `Φ` is,
  and `∂₀ h = [F]₀ = U`.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

variable {n : ℕ}

/-! ### `D` is onto the Clifford polynomials -/

/-- **Every homogeneous Clifford polynomial is a Dirac derivative**, for `0 < n`: with
`f = ∑ₛ xˢ Mₛ`, the polynomial `φ = −∑ₛ κ(s+1)⁻¹ xˢ⁺¹ Mₛ` has `D φ = f`. -/
theorem exists_polynomialDirac_eq_of_mem_homogeneous (hn : 0 < n) {d : ℕ}
    {f : CliffordPolynomial n} (hf : f ∈ homogeneousCliffordSubmodule n d) :
    ∃ φ, polynomialDirac φ = f := by
  obtain ⟨M, hM, hsum⟩ := homogeneousCliffordFischer_classical_exists hn ⟨f, hf⟩
  change f = _ at hsum
  refine ⟨∑ s ∈ Finset.range (d + 1),
    (-(positionPowerDiracConstant n (d - s) (s + 1))⁻¹) •
      polynomialPositionPower (s + 1) (M s), ?_⟩
  rw [← polynomialDiracLinearMap_apply, map_sum, hsum]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨h1, h2⟩ := (mem_homogeneousMonogenicSubmodule _).mp (hM s hs)
  rw [LinearMap.map_smul_of_tower, polynomialDiracLinearMap_apply,
    polynomialDirac_polynomialPositionPower_succ h1 h2, smul_neg, smul_smul, ← neg_smul,
    neg_mul, neg_neg, inv_mul_cancel₀ (positionPowerDiracConstant_succ_pos hn _ s).ne', one_smul]

/-- **`D` is surjective on Clifford polynomials** for `0 < n`. -/
theorem polynomialDirac_surjective (hn : 0 < n) :
    Function.Surjective (polynomialDirac : CliffordPolynomial n → CliffordPolynomial n) := by
  intro f
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent f
  choose φ hφ using fun d =>
    exists_polynomialDirac_eq_of_mem_homogeneous hn (cliffordHomogeneousComponent_mem d f)
  refine ⟨∑ d ∈ Finset.range (N + 1), φ d, ?_⟩
  rw [← polynomialDiracLinearMap_apply, map_sum, ← hN N le_rfl]
  exact Finset.sum_congr rfl fun d _ => by rw [polynomialDiracLinearMap_apply, hφ d]

/-! ### Primitives in `x₀` -/

/-- **A monogenic polynomial has a monogenic `x₀`-primitive**, for `0 < n`: with `D φ = −F|_{x₀=0}`,
`∂₀ CK(φ) = −CK(D φ) = CK(F|_{x₀=0}) = F`. -/
theorem exists_ckDirac_eq_zero_ckTimeDerivative_eq (hn : 0 < n) {F : CKPolynomial n}
    (hF : ckDirac F = 0) :
    ∃ Φ, ckDirac Φ = 0 ∧ ckTimeDerivative Φ = F := by
  obtain ⟨φ, hφ⟩ := polynomialDirac_surjective hn (-ckBoundaryEval F)
  refine ⟨ckExtension φ, ckDirac_ckExtension φ, ?_⟩
  have hneg : ckExtension (-ckBoundaryEval F) = -ckExtension (ckBoundaryEval F) := by
    rw [← neg_one_smul ℝ (ckBoundaryEval F), ckExtension_real_smul]
    exact neg_one_smul ℝ (ckExtension (ckBoundaryEval F))
  rw [ckTimeDerivative_ckExtension, hφ, hneg]
  exact (neg_neg _).trans (ckExtension_unique _ F hF rfl).symm

/-- The scalar part of a CK Laplacian is the scalar Laplacian in `n + 1` variables of the scalar
part. -/
theorem ckScalarPart_ckLaplacian (f : CKPolynomial n) :
    ckScalarPart n (ckLaplacian f) = ∑ v, pderiv v (pderiv v (ckScalarPart n f)) := by
  simp only [ckLaplacian, map_sum, ckScalarPart_ckPartialDerivative]

/-- **Harmonic `x₀`-primitives**, for `1 ≤ n`: every harmonic polynomial `U` on `ℝ^{n+1}` is
`∂₀ h` for a harmonic `h`.  Lift `U` to a monogenic `F` with `[F]₀ = U` ([BDS82, 8.6]), take a
monogenic primitive `Φ` of `F`, and put `h = [Φ]₀`. -/
theorem exists_harmonic_pderiv_none_eq (hn : 1 ≤ n) {U : MvPolynomial (Option (Fin n)) ℝ}
    (hU : ∑ v, pderiv v (pderiv v U) = 0) :
    ∃ h : MvPolynomial (Option (Fin n)) ℝ,
      ∑ v, pderiv v (pderiv v h) = 0 ∧ pderiv none h = U := by
  obtain ⟨F, hF, hFU⟩ := exists_ckDirac_eq_zero_ckScalarPart_eq hn hU
  obtain ⟨Φ, hΦ, hΦF⟩ := exists_ckDirac_eq_zero_ckTimeDerivative_eq (by omega) hF
  refine ⟨ckScalarPart n Φ, ?_, ?_⟩
  · rw [← ckScalarPart_ckLaplacian, ckLaplacian_eq_zero_of_ckDirac_eq_zero hΦ, map_zero]
  · rw [← ckScalarPart_ckPartialDerivative]
    change ckScalarPart n (ckTimeDerivative Φ) = U
    rw [hΦF, hFU]

/-! ### The paravector-valued conjugate -/

/-- **Paravector-valued conjugate harmonics** (the Riesz system), for `1 ≤ n`: every harmonic
polynomial `U` on `ℝ^{n+1}` is the scalar part of a monogenic *paravector-valued* polynomial
`F = U − ∑ᵢ eᵢ uᵢ`, namely `F = D̄ h` with `h` a harmonic `x₀`-primitive of `U` and
`uᵢ = ∂ᵢ h`. -/
theorem exists_paravector_conjugate (hn : 1 ≤ n) {U : MvPolynomial (Option (Fin n)) ℝ}
    (hU : ∑ v, pderiv v (pderiv v U) = 0) :
    ∃ u : Fin n → MvPolynomial (Option (Fin n)) ℝ,
      ckDirac (CKPolynomial.ofMvPolynomial U -
        ∑ i, CKPolynomial.tmul (euclideanCliffordGenerator i) (u i)) = 0 := by
  obtain ⟨h, hh, hhU⟩ := exists_harmonic_pderiv_none_eq hn hU
  refine ⟨fun i => pderiv (some i) h, ?_⟩
  have hD := ckDirac_ckConjugateDirac (CKPolynomial.ofMvPolynomial h)
  rw [ckConjugateDirac_ofMvPolynomial, hhU, ckLaplacian_ofMvPolynomial, hh] at hD
  rw [hD]
  simp [CKPolynomial.ofMvPolynomial, CKPolynomial.tmul]

/-- The scalar part of `U − ∑ᵢ eᵢ uᵢ` is `U`. -/
theorem ckScalarPart_paravector (U : MvPolynomial (Option (Fin n)) ℝ)
    (u : Fin n → MvPolynomial (Option (Fin n)) ℝ) :
    ckScalarPart n (CKPolynomial.ofMvPolynomial U -
      ∑ i, CKPolynomial.tmul (euclideanCliffordGenerator i) (u i)) = U := by
  rw [map_sub, map_sum, ckScalarPart_ofMvPolynomial]
  simp [cliffordScalarCoord_euclideanCliffordGenerator]

/-- **For `n = 0` there is no conjugate**: on `ℝ¹` the paravector is `U` itself, and `x₀` is
harmonic but not monogenic. -/
theorem not_exists_paravector_conjugate_X :
    ¬ ∃ u : Fin 0 → MvPolynomial (Option (Fin 0)) ℝ,
      ckDirac (CKPolynomial.ofMvPolynomial (X none) -
        ∑ i, CKPolynomial.tmul (euclideanCliffordGenerator i) (u i)) = 0 := by
  rintro ⟨u, hu⟩
  exact not_exists_ckDirac_eq_zero_ckScalarPart_eq_X ⟨_, hu, ckScalarPart_paravector _ u⟩

end CliffordAnalysis
