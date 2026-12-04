/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.Realization
public import ClassicalAnalysis.SphericalHarmonics.PlaneWaveIntegral
public import CliffordAnalysis.CK.PlaneWave
public import CliffordAnalysis.Spherical.SphereIntegral

/-!
# The CK extension as an integral of monogenic plane waves

[DSS92, II.1.4, p. 172]: the CK extension of a homogeneous polynomial `R` of degree `d` on `ℝⁿ`
is the superposition over `S^{n−1}` of the monogenic plane waves
`z_ω(x₀, x)^d = (⟨x, ω⟩ − x₀ e_ω)^d`, with the density `Q` of the plane-wave integral formula
for `R` (`exists_eq_integral_planeWave`):
`CK(R)(x₀, x) = ∫_{S^{n−1}} (⟨x, ω⟩ − x₀ e_ω)^d Q(ω) dσ(ω)`. These are the inner spherical
monogenics of the CK model.

## Main results

* `ckRealize_ckExtension_planeWaveTransform` — `CK(T Q)(x₀, x) = ∫ z_ω(x₀, x)^d Q(ω) dσ(ω)`, in
  coordinates, for every polynomial `Q`: `CK ∘ realize` is linear and `z_ω^d = CK(⟨·, ω⟩^d)`
  (`ckExtension_ofMvPolynomial_sum_smul_X_pow`), so the multinomial expansion passes through the
  integral.
* `exists_ckRealize_ckExtension_eq_integral` — **the integral formula for inner spherical
  monogenics** [DSS92, II.1.4, p. 172], `n ≥ 1`, with `Q` homogeneous of degree `d`.

## What is not here

The source's closed form for `Q` through the Funk–Hecke constants; Clifford-valued boundary data
(each Clifford coordinate is a real polynomial, with the coefficient on the right).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory MvPolynomial

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- `r ↦ CK(r)(x₀, x)`, in coordinates, as a real-linear map of real polynomials. -/
def ckRealizeAt (n : ℕ) (p : ℝ × EuclideanPoint n) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] EuclideanCliffordCoordinates n :=
  (euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ LinearMap.proj p ∘ₗ
    (ckRealize n).toLinearMap ∘ₗ ckExtensionRealLinearMap ∘ₗ ofMvPolynomialLinearMap n

theorem ckRealizeAt_apply (p : ℝ × EuclideanPoint n) (r : MvPolynomial (Fin n) ℝ) :
    ckRealizeAt n p r = euclideanCliffordCoordinateEquiv n
      (ckRealize n (ckExtension (CliffordPolynomial.ofMvPolynomial r)) p) := by
  simp [ckRealizeAt, ofMvPolynomialLinearMap_apply]

/-- **`CK(T Q)` is the superposition of the monogenic plane waves**: for every real polynomial `Q`,
`CK(T Q)(x₀, x) = ∫ (⟨x, ω⟩ − x₀ e_ω)^d Q(ω) dσ(ω)`, in coordinates. -/
theorem ckRealize_ckExtension_planeWaveTransform (d : ℕ) (Q : MvPolynomial (Fin n) ℝ)
    (p : ℝ × EuclideanPoint n) :
    euclideanCliffordCoordinateEquiv n
        (ckRealize n (ckExtension (CliffordPolynomial.ofMvPolynomial
          (planeWaveTransform n d Q))) p) =
      ∫ ω, eval (spherePoint ω) Q • euclideanCliffordCoordinateEquiv n
        (ckRealize n (ckDirectionalFueterVariable (spherePoint ω) ^ d) p) ∂sphereMeasure n := by
  have hwave : ∀ ω : unitSphere n, euclideanCliffordCoordinateEquiv n
      (ckRealize n (ckDirectionalFueterVariable (spherePoint ω) ^ d) p) =
        ∑ k ∈ Finset.piAntidiag Finset.univ d,
          ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, spherePoint ω i ^ k i) •
            ckRealizeAt n p (monomial (Finsupp.equivFunOnFinite.symm k) 1) := fun ω => by
    rw [← ckExtension_ofMvPolynomial_sum_smul_X_pow, ← ckRealizeAt_apply,
      sum_smul_X_pow_eq_sum_monomial, map_sum]
    simp only [map_smul]
  simp_rw [hwave, Finset.smul_sum, smul_smul]
  have hint : ∀ k : Fin n → ℕ, Integrable (fun ω : unitSphere n =>
      (eval (spherePoint ω) Q * ((Nat.multinomial Finset.univ k : ℝ) *
        ∏ i, spherePoint ω i ^ k i)) •
          ckRealizeAt n p (monomial (Finsupp.equivFunOnFinite.symm k) 1)) (sphereMeasure n) :=
    fun k => (integrable_sphereMeasure_of_continuous ((continuous_eval_spherePoint Q).mul
      (continuous_const.mul (continuous_finsetProd _ fun i _ =>
        ((continuous_apply i).comp continuous_spherePoint).pow _)))).smul_const _
  rw [integral_finsetSum _ fun k _ => hint k]
  rw [← ckRealizeAt_apply]
  change ckRealizeAt n p (planeWaveTransformFun d Q) = _
  rw [planeWaveTransformFun, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, integral_smul_const]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [planeWaveCoeff]
  ring

/-- **The integral formula for inner spherical monogenics** [DSS92, II.1.4, p. 172], `n ≥ 1`: for
`R` real and homogeneous of degree `d` there is `Q` homogeneous of degree `d` with
`CK(R)(x₀, x) = ∫_{S^{n−1}} (⟨x, ω⟩ − x₀ e_ω)^d Q(ω) dσ(ω)` for all `(x₀, x)`, in coordinates —
and `R(x) = ∫ ⟨x, ω⟩^d Q(ω) dσ(ω)` on the boundary (`exists_eq_integral_planeWave`). -/
theorem exists_ckRealize_ckExtension_eq_integral (hn : 0 < n) {d : ℕ}
    {R : MvPolynomial (Fin n) ℝ} (hR : R.IsHomogeneous d) :
    ∃ Q : MvPolynomial (Fin n) ℝ, Q.IsHomogeneous d ∧ ∀ p : ℝ × EuclideanPoint n,
      euclideanCliffordCoordinateEquiv n
          (ckRealize n (ckExtension (CliffordPolynomial.ofMvPolynomial R)) p) =
        ∫ ω, eval (spherePoint ω) Q • euclideanCliffordCoordinateEquiv n
          (ckRealize n (ckDirectionalFueterVariable (spherePoint ω) ^ d) p) ∂sphereMeasure n := by
  obtain ⟨Q, hQ, hTQ, -⟩ := exists_eq_integral_planeWave hn hR
  exact ⟨Q, hQ, fun p => by rw [← hTQ, ckRealize_ckExtension_planeWaveTransform]⟩

end CliffordAnalysis
