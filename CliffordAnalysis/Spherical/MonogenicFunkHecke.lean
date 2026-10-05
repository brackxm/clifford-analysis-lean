/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Spherical.MonogenicKernel
import CliffordAnalysis.Spherical.FunkHeckeContinuous

/-!
# The Funk–Hecke formula for spherical monogenics

[DSS92, III.4, (4.4), p. 338]: for `P_k` a spherical monogenic of degree `k` and `g` a function of
one variable, `∫_{S^{n−1}} g(⟨ω, η⟩) P_k(ω) dσ(ω) = λ_k(g) P_k(η)` and
`∫_{S^{n−1}} g(⟨ω, η⟩) ω P_k(ω) dσ(ω) = λ_{k+1}(g) η P_k(η)`, because `P_k` and `ω P_k` are
spherical harmonics of degrees `k` and `k + 1`. Here both follow from the Funk–Hecke formula for
Clifford-valued spherical harmonics, which is the real one coordinatewise.

## Main results

* `sphereIntegral_comp_inner_smul_sphereRestrict` — **Funk–Hecke for Clifford-valued spherical
  harmonics**: `∫ F(⟨ω, η⟩) H(ω) dσ(ω) = λ_k(F) H(η)` for `H` homogeneous harmonic of degree `k`
  and `F` continuous on `[−1, 1]`.
* `sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic`,
  `sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic` — **the monogenic
  Funk–Hecke formulas** [DSS92, III.4, (4.4), p. 338], for `M ∈ M_k`: `λ_k(F) M(η)` and
  `λ_{k+1}(F) η M(η)`.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Set

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The Funk–Hecke formula for Clifford-valued spherical harmonics**: for `H` homogeneous harmonic
of degree `k` and `F` continuous on `[−1, 1]`, `∫ F(⟨ω, η⟩) H(ω) dσ(ω) = λ_k(F) H(η)`,
coordinatewise from `integral_comp_inner_mul_sphericalHarmonic_of_continuousOn`. -/
theorem sphereIntegral_comp_inner_smul_sphereRestrict {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-1) 1))
    {k : ℕ} {H : CliffordPolynomial n} (hH : H ∈ homogeneousHarmonicSubmodule n k)
    (η : unitSphere n) :
    sphereIntegral (fun ω => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • sphereRestrict n H ω) =
      funkHeckeCoefficient n k F • sphereRestrict n H η := by
  obtain ⟨hHh, hHΔ⟩ := (mem_homogeneousHarmonicSubmodule H).1 hH
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral, map_smul]
  funext s
  have hmem : scalarSphereRestrict n (cliffordPolynomialCoordinate n H s) ∈
      sphericalHarmonicSubmodule n k :=
    ⟨_, (mem_scalarHarmonicSubmodule _).2 ⟨isHomogeneous_cliffordPolynomialCoordinate hHh s,
      PolynomialHarmonic.scalarHarmonic_cliffordPolynomialCoordinate hHΔ s⟩, rfl⟩
  have hFc : Continuous fun ω : unitSphere n => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) :=
    hF.comp_continuous ((continuous_subtype_val.inner continuous_const))
      fun ω => inner_unitSphere_mem_Icc ω η
  have hint : Integrable (sphereCoordinates
      (fun ω => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • sphereRestrict n H ω))
      (sphereMeasure n) := by
    refine integrable_sphereCoordinates ?_
    have h : sphereCoordinates (fun ω => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
        sphereRestrict n H ω) = fun ω : unitSphere n => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
          sphereCoordinates (sphereRestrict n H) ω := by
      funext ω; simp [sphereCoordinates_apply]
    rw [h]
    exact hFc.smul (continuous_sphereCoordinates_sphereRestrict H)
  have hs := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s).integral_comp_comm
    hint
  simp only [ContinuousLinearMap.proj_apply] at hs
  rw [← hs]
  simp only [sphereCoordinates_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    euclideanCliffordCoordinateEquiv_sphereRestrict]
  exact integral_comp_inner_mul_sphericalHarmonic_of_continuousOn hF hmem η

/-- **Funk–Hecke for spherical monogenics** [DSS92, III.4, (4.4), p. 338]: for `M ∈ M_k`,
`∫ F(⟨ω, η⟩) M(ω) dσ(ω) = λ_k(F) M(η)`; `M` is harmonic. -/
theorem sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (η : unitSphere n) :
    sphereIntegral (fun ω => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • sphereRestrict n M ω) =
      funkHeckeCoefficient n k F • sphereRestrict n M η :=
  sphereIntegral_comp_inner_smul_sphereRestrict hF ((mem_homogeneousHarmonicSubmodule M).2
    ⟨((mem_homogeneousMonogenicSubmodule M).1 hM).1, homogeneousMonogenic_harmonic ⟨M, hM⟩⟩) η

/-- **Funk–Hecke for the position images of spherical monogenics** [DSS92, III.4, (4.4), p. 338]:
for `M ∈ M_k`, `∫ F(⟨ω, η⟩) ω M(ω) dσ(ω) = λ_{k+1}(F) η M(η)`; `x M` is harmonic of degree
`k + 1` (`polynomialPosition_of_homogeneous_monogenic_harmonic`). -/
theorem sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (η : unitSphere n) :
    sphereIntegral (fun ω : unitSphere n => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
          sphereRestrict n M ω)) =
      funkHeckeCoefficient n (k + 1) F •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) *
          sphereRestrict n M η) := by
  have hpos : ∀ ω : unitSphere n, sphereRestrict n (polynomialPosition M) ω =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
        sphereRestrict n M ω := fun ω => by
    simp only [sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition, smoothPosition]
  have hH : polynomialPosition M ∈ homogeneousHarmonicSubmodule n (k + 1) :=
    (mem_homogeneousHarmonicSubmodule _).2
      ⟨polynomialPosition_mem_homogeneous ((mem_homogeneousMonogenicSubmodule M).1 hM).1,
        polynomialPosition_of_homogeneous_monogenic_harmonic hM⟩
  simp_rw [← hpos]
  exact sphereIntegral_comp_inner_smul_sphereRestrict hF hH η

end CliffordAnalysis
