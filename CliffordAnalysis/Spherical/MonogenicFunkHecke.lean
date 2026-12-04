/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.MonogenicKernel
public import CliffordAnalysis.Spherical.FunkHeckeContinuous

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
  and `F` continuous on `[−1, 1]`; for any `F` for which the real formula holds,
  `sphereIntegral_comp_inner_smul_sphereRestrict_of_scalar`, and likewise
  `sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic_of_scalar`.
* `sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic`,
  `sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic` — **the monogenic
  Funk–Hecke formulas** [DSS92, III.4, (4.4), p. 338], for `M ∈ M_k`: `λ_k(F) M(η)` and
  `λ_{k+1}(F) η M(η)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

open ClassicalAnalysis

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- **Funk–Hecke for Clifford-valued spherical harmonics, from the real formula**: for `H`
homogeneous harmonic of degree `k`, `F(⟨·, η⟩)` integrable, and the real Funk–Hecke formula at
`η` for every `Y ∈ H_k`, `∫ F(⟨ω, η⟩) H(ω) dσ(ω) = λ_k(F) H(η)`, coordinatewise. -/
theorem sphereIntegral_comp_inner_smul_sphereRestrict_of_scalar {F : ℝ → ℝ} {η : unitSphere n}
    (hFi : Integrable (fun ω : unitSphere n => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η))
      (sphereMeasure n)) {k : ℕ}
    (hFY : ∀ Y ∈ sphericalHarmonicSubmodule n k,
      ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) * Y ω ∂sphereMeasure n =
        funkHeckeCoefficient n k F * Y η)
    {H : CliffordPolynomial n} (hH : H ∈ homogeneousHarmonicSubmodule n k) :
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
  have hc := continuous_sphereCoordinates_sphereRestrict H
  obtain ⟨M, hM⟩ : ∃ M, ∀ ω, ‖sphereCoordinates (sphereRestrict n H) ω‖ ≤ M := by
    have : CompactSpace (unitSphere n) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨M, fun ω => hM ω (mem_univ ω)⟩
  have hint : Integrable (sphereCoordinates
      (fun ω => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • sphereRestrict n H ω))
      (sphereMeasure n) := by
    have h : sphereCoordinates (fun ω => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
        sphereRestrict n H ω) = fun ω : unitSphere n =>
          F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
          sphereCoordinates (sphereRestrict n H) ω := by
      funext ω; simp [sphereCoordinates_apply]
    rw [h]
    exact hFi.smul_bdd M hc.aestronglyMeasurable (Filter.Eventually.of_forall hM)
  have hs :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s).integral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply] at hs
  rw [← hs]
  simp only [sphereCoordinates_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    euclideanCliffordCoordinateEquiv_sphereRestrict]
  exact hFY _ hmem

/-- **Funk–Hecke for the position images of spherical monogenics, from the real formula**: for
`M ∈ M_k`, `F(⟨·, η⟩)` integrable, and the real Funk–Hecke formula at `η` on `H_{k+1}`,
`∫ F(⟨ω, η⟩) ω M(ω) dσ(ω) = λ_{k+1}(F) η M(η)`; `x M` is harmonic of degree `k + 1`
(`polynomialHarmonic_polynomialPosition`). -/
theorem sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic_of_scalar
    {F : ℝ → ℝ} {η : unitSphere n}
    (hFi : Integrable (fun ω : unitSphere n => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η))
      (sphereMeasure n)) {k : ℕ}
    (hFY : ∀ Y ∈ sphericalHarmonicSubmodule n (k + 1),
      ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) * Y ω ∂sphereMeasure n =
        funkHeckeCoefficient n (k + 1) F * Y η)
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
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
        polynomialHarmonic_polynomialPosition hM⟩
  simp_rw [← hpos]
  exact sphereIntegral_comp_inner_smul_sphereRestrict_of_scalar hFi hFY hH

/-- `F` continuous on `[−1, 1]` makes `F(⟨·, η⟩)` integrable on the sphere. -/
theorem integrable_comp_inner_of_continuousOn {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-1) 1))
    (η : unitSphere n) :
    Integrable (fun ω : unitSphere n => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η))
      (sphereMeasure n) :=
  integrable_sphereMeasure_of_continuous (hF.comp_continuous
    (continuous_subtype_val.inner continuous_const) fun ω => inner_unitSphere_mem_Icc ω η)

/-- **The Funk–Hecke formula for Clifford-valued spherical harmonics**: for `H` homogeneous harmonic
of degree `k` and `F` continuous on `[−1, 1]`, `∫ F(⟨ω, η⟩) H(ω) dσ(ω) = λ_k(F) H(η)`,
coordinatewise from `integral_comp_inner_mul_sphericalHarmonic_of_continuousOn`. -/
theorem sphereIntegral_comp_inner_smul_sphereRestrict {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-1) 1))
    {k : ℕ} {H : CliffordPolynomial n} (hH : H ∈ homogeneousHarmonicSubmodule n k)
    (η : unitSphere n) :
    sphereIntegral (fun ω => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • sphereRestrict n H ω) =
      funkHeckeCoefficient n k F • sphereRestrict n H η :=
  sphereIntegral_comp_inner_smul_sphereRestrict_of_scalar
    (integrable_comp_inner_of_continuousOn hF η) (fun _ hY => integral_comp_inner_mul_sphericalHarmonic_of_continuousOn hF hY η) hH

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
for `M ∈ M_k`, `∫ F(⟨ω, η⟩) ω M(ω) dσ(ω) = λ_{k+1}(F) η M(η)`. -/
theorem sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (η : unitSphere n) :
    sphereIntegral (fun ω : unitSphere n => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
          sphereRestrict n M ω)) =
      funkHeckeCoefficient n (k + 1) F •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) *
          sphereRestrict n M η) :=
  sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic_of_scalar
    (integrable_comp_inner_of_continuousOn hF η)
    (fun _ hY => integral_comp_inner_mul_sphericalHarmonic_of_continuousOn hF hY η) hM

end CliffordAnalysis
