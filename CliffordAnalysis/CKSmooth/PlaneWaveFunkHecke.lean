/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.PlaneWave
public import CliffordAnalysis.Spherical.MonogenicFunkHecke

/-!
# Plane-wave integrals against spherical monogenics are axial

[DSS92, III.4.1, p. 338, after (4.5)]: integrating the monogenic plane wave
`ψ_ω(f(⟨x, ω⟩ + i x₀)) = f₁ − ω f₂` against a spherical monogenic `P_k` gives, at `x = r ξ`,

`∫ ψ_ω(f(r ⟨ξ, ω⟩ + i x₀)) P_k(ω) dσ(ω) = λ_k(f₁(r ·, x₀)) P_k(ξ) − λ_{k+1}(f₂(r ·, x₀)) ξ P_k(ξ)`,

an axial function `(A + ξ B) P_k(ξ)` with the Funk–Hecke constants `A`, `B`
(`sphereIntegral_planeWave_mul_sphereRestrict`).  The two terms are the monogenic Funk–Hecke
formulas for `P_k` and `ω P_k` (`Spherical/MonogenicFunkHecke.lean`), applied to the real and
imaginary parts of `f`.
-/

@[expose] public section

noncomputable section

open Complex Set MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The plane-wave variable at `(x₀, r ξ)`: `r ⟨ξ, ω⟩ + i x₀`. -/
theorem planeWaveCoord_smul (ω η : unitSphere n) (x₀ r : ℝ) :
    planeWaveCoord ω (x₀, r • euclideanSpaceEquiv n η) =
      ((r * inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η : ℝ) : ℂ) + x₀ * I := by
  rw [planeWaveCoord_apply]
  congr 2
  simp only [Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [euclideanSpaceEquiv, PiLp.continuousLinearEquiv_apply]
  ring

/-- **Plane-wave integrals against spherical monogenics are axial** [DSS92, III.4.1, p. 338,
after (4.5)]: for `f` continuous along `r t + i x₀` and `P_k ∈ M_k`, at `x = r ξ`,
`∫ ψ_ω(f(r ⟨ξ, ω⟩ + i x₀)) P_k(ω) dσ(ω) = λ_k(f₁) P_k(ξ) − λ_{k+1}(f₂) ξ P_k(ξ)`,
`f₁ + i f₂ = f(r · + i x₀)`. -/
theorem sphereIntegral_planeWave_mul_sphereRestrict_of_continuous {f : ℂ → ℂ} {x₀ r : ℝ}
    (hc : Continuous fun t : ℝ => f ((r * t : ℝ) + x₀ * I)) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k)
    (η : unitSphere n) :
    sphereIntegral (fun ω =>
        planeWaveHom ω (f (planeWaveCoord ω (x₀, r • euclideanSpaceEquiv n η))) *
          sphereRestrict n M ω) =
      funkHeckeCoefficient n k (fun t => (f ((r * t : ℝ) + x₀ * I)).re) • sphereRestrict n M η -
        funkHeckeCoefficient n (k + 1) (fun t => (f ((r * t : ℝ) + x₀ * I)).im) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) *
            sphereRestrict n M η) := by
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : ℝ → ℝ, F₁ = fun t => (f ((r * t : ℝ) + x₀ * I)).re := ⟨_, rfl⟩
  obtain ⟨F₂, hF₂⟩ : ∃ F₂ : ℝ → ℝ, F₂ = fun t => (f ((r * t : ℝ) + x₀ * I)).im := ⟨_, rfl⟩
  have hF₁c : Continuous F₁ := hF₁ ▸ continuous_re.comp hc
  have hF₂c : Continuous F₂ := hF₂ ▸ continuous_im.comp hc
  have hinner : Continuous fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :=
    continuous_subtype_val.inner continuous_const
  have hsplit : ∀ ω : unitSphere n,
      planeWaveHom ω (f (planeWaveCoord ω (x₀, r • euclideanSpaceEquiv n η))) *
          sphereRestrict n M ω =
        F₁ (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • sphereRestrict n M ω -
          F₂ (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
              sphereRestrict n M ω) := fun ω => by
    rw [planeWaveCoord_smul, planeWaveHom_apply, hF₁, hF₂, sub_mul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc]
  have hpos : ∀ ω : unitSphere n,
      CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
        sphereRestrict n M ω = sphereRestrict n (polynomialPosition M) ω := fun ω => by
    simp only [sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition, smoothPosition]
  simp_rw [hsplit]
  rw [sphereIntegral_sub, sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic
      hF₁c.continuousOn hM η,
    sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic hF₂c.continuousOn hM η,
    hF₁, hF₂]
  · exact integrable_sphereCoordinates
      (continuous_sphereCoordinates_smul_sphereRestrict (hF₁c.comp hinner) M)
  · simp_rw [hpos]
    exact integrable_sphereCoordinates
      (continuous_sphereCoordinates_smul_sphereRestrict (hF₂c.comp hinner) _)

/-- **Plane-wave integrals against spherical monogenics are axial** [DSS92, III.4.1, p. 338,
after (4.5)]: for `f` continuous and `P_k ∈ M_k`, at `x = r ξ`,
`∫ ψ_ω(f(r ⟨ξ, ω⟩ + i x₀)) P_k(ω) dσ(ω) = λ_k(f₁) P_k(ξ) − λ_{k+1}(f₂) ξ P_k(ξ)`,
`f₁ + i f₂ = f(r · + i x₀)`. -/
theorem sphereIntegral_planeWave_mul_sphereRestrict {f : ℂ → ℂ} (hf : Continuous f) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) (x₀ r : ℝ)
    (η : unitSphere n) :
    sphereIntegral (fun ω =>
        planeWaveHom ω (f (planeWaveCoord ω (x₀, r • euclideanSpaceEquiv n η))) *
          sphereRestrict n M ω) =
      funkHeckeCoefficient n k (fun t => (f ((r * t : ℝ) + x₀ * I)).re) • sphereRestrict n M η -
        funkHeckeCoefficient n (k + 1) (fun t => (f ((r * t : ℝ) + x₀ * I)).im) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) *
            sphereRestrict n M η) :=
  sphereIntegral_planeWave_mul_sphereRestrict_of_continuous
    (hf.comp ((continuous_ofReal.comp (continuous_const.mul continuous_id)).add continuous_const))
    hM η

end CliffordAnalysis
