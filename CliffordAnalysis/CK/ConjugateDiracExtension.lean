/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CK.Extension
public import CliffordAnalysis.CK.ConjugateDirac
public import CliffordAnalysis.CK.LinearEquivalence
public import CliffordAnalysis.Polynomial.PolymonogenicFischer

/-!
# The CK extension through the conjugate Dirac operator

[BDS82, 33.2, p. 285] writes the CK extension of `f` as
`f* = ∑_k (−1)ᵏ D̄[x₀^{2k+1}/(2k+1)! Δᵏ f]`, `D̄ = ∂₀ − D` the conjugate CK operator. For a
polynomial `f` this file proves it as a finite identity (`ckExtension_eq_sum_ckConjugateDirac`):
the summands `c_j x₀ʲ Dʲ f` of the CK series (`ckSeriesTerm`) pair up as
`c_{2k} x₀^{2k} D^{2k} f + c_{2k+1} x₀^{2k+1} D^{2k+1} f = D̄[−c_{2k+1} x₀^{2k+1} D^{2k} f]`
(`ckConjugateDirac_halfTerm`), and `D^{2k} = (−1)ᵏ Δᵏ` (`polynomialDiracIterate_two_mul`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

variable {n : ℕ}

/-- **Two consecutive CK summands are one conjugate Dirac derivative**:
`D̄[−c_{2k+1} x₀^{2k+1} D^{2k} f] = c_{2k} x₀^{2k} D^{2k} f + c_{2k+1} x₀^{2k+1} D^{2k+1} f`. -/
theorem ckConjugateDirac_halfTerm (k : ℕ) (f : CliffordPolynomial n) :
    ckConjugateDirac (-ckScalarPolynomialMul (ckSeriesScalar (n := n) (2 * k + 1))
        (ckBoundaryLift (polynomialDiracIterate (2 * k) f))) =
      ckSeriesTerm (2 * k) f + ckSeriesTerm (2 * k + 1) f := by
  have ht : ckTimeDerivative (ckScalarPolynomialMul (ckSeriesScalar (n := n) (2 * k + 1))
      (ckBoundaryLift (polynomialDiracIterate (2 * k) f))) = -ckSeriesTerm (2 * k) f := by
    rw [ckTimeDerivative_scalarPolynomialMul_boundaryLift, pderiv_none_ckSeriesScalar_succ,
      ckScalarPolynomialMul_neg, ckSeriesTerm]
  have hs : ckSpatialDirac (ckScalarPolynomialMul (ckSeriesScalar (n := n) (2 * k + 1))
      (ckBoundaryLift (polynomialDiracIterate (2 * k) f))) = ckSeriesTerm (2 * k + 1) f := by
    rw [ckSpatialDirac_scalarPolynomialMul_of_spatialConstant _ (fun i => by simp [ckSeriesScalar]),
      ckSpatialDirac_boundaryLift, ckSeriesTerm, polynomialDiracIterate]
  have hneg : ∀ F : CKPolynomial n, ckSpatialDirac (-F) = -ckSpatialDirac F := fun F => by
    rw [neg_eq_zero_sub, ckSpatialDirac_sub, ckSpatialDirac_zero, zero_sub]
  rw [ckConjugateDirac, map_neg, ht, hneg, hs]
  abel

/-- `x₀^{2k+1}/(2k+1)! = −c_{2k+1} x₀^{2k+1}`. -/
theorem ckSeriesScalar_two_mul_add_one (k : ℕ) :
    MvPolynomial.C (((2 * k + 1).factorial : ℝ))⁻¹ * MvPolynomial.X none ^ (2 * k + 1) =
      -ckSeriesScalar (n := n) (2 * k + 1) := by
  rw [ckSeriesScalar, ckSeriesCoefficient_eq, ← neg_mul, ← map_neg]
  congr 2
  rw [pow_succ, pow_mul]
  norm_num
  ring

/-- **The CK extension through the conjugate Dirac operator** ([BDS82, 33.2, p. 285]): for a
polynomial `f`, `f* = ∑_k (−1)ᵏ D̄[x₀^{2k+1}/(2k+1)! Δᵏ f]`, the sum over `k < K` for any `K` with
`2K` beyond the nilpotence index of `D` on `f`. -/
theorem ckExtension_eq_sum_ckConjugateDirac (f : CliffordPolynomial n) {K : ℕ}
    (hK : polynomialDiracNilpotenceIndex f < 2 * K) :
    ckExtension f = ∑ k ∈ range K, ((-1 : ℝ) ^ k) • ckConjugateDirac (ckScalarPolynomialMul
      (MvPolynomial.C (((2 * k + 1).factorial : ℝ))⁻¹ * MvPolynomial.X none ^ (2 * k + 1))
      (ckBoundaryLift (polynomialLaplacian^[k] f))) := by
  have hterm : ∀ k, ((-1 : ℝ) ^ k) • ckConjugateDirac (ckScalarPolynomialMul
      (MvPolynomial.C (((2 * k + 1).factorial : ℝ))⁻¹ * MvPolynomial.X none ^ (2 * k + 1))
      (ckBoundaryLift (polynomialLaplacian^[k] f))) =
      ckSeriesTerm (2 * k) f + ckSeriesTerm (2 * k + 1) f := fun k => by
    have hD : polynomialLaplacian^[k] f = ((-1 : ℝ) ^ k) • polynomialDiracIterate (2 * k) f := by
      rw [polynomialDiracIterate_two_mul, smul_smul, ← mul_pow]; norm_num
    have hlin : ∀ (c : ℝ) (F : CKPolynomial n), ckConjugateDirac (c • F) = c • ckConjugateDirac F :=
      fun c F => by
        rw [ckConjugateDirac, ckConjugateDirac, LinearMap.map_smul_of_tower, ckSpatialDirac_real_smul,
          smul_sub]
    rw [ckSeriesScalar_two_mul_add_one, ckScalarPolynomialMul_neg, hD, LinearMap.map_smul_of_tower,
      LinearMap.map_smul_of_tower]
    rw [show ∀ G : CKPolynomial n, -(((-1 : ℝ) ^ k) • G) = ((-1 : ℝ) ^ k) • -G from
      fun G => (smul_neg _ _).symm, hlin, smul_smul, ← mul_pow, ckConjugateDirac_halfTerm]
    norm_num
  have hpair : ∀ K, ∑ k ∈ range K, (ckSeriesTerm (2 * k) f + ckSeriesTerm (2 * k + 1) f) =
      ∑ j ∈ range (2 * K), ckSeriesTerm j f := fun K => by
    induction K with
    | zero => simp
    | succ K ih =>
        rw [sum_range_succ, ih, show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ,
          sum_range_succ, add_assoc]
  simp only [hterm]
  rw [hpair, ckExtension_eq_sum]
  refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
  simp only [mem_range, not_lt] at hj
  rw [ckSeriesTerm, polynomialDiracIterate_eq_zero_of_le (polynomialDiracNilpotenceIndex_spec f) hj,
    map_zero, map_zero]

end CliffordAnalysis
