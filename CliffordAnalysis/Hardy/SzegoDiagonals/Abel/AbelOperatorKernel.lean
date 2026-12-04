/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Abel.AbelRegularity
public import CliffordAnalysis.Hardy.SzegoDiagonals.Abel.AbelKernel

@[expose] public section

/-!
# The concrete Abel regularizer is the literal kernel operator

The radial trace of the actual released `cauchyTransform` is continuous for
`0 ≤ r < 1`. Its spherical monogenic projections are `r^k P_k f`, by the
released Taylor and boundary-limit theorems. This identifies its L² class with
the spectral Abel regularizer after the actual Hardy projection.

The final almost-everywhere identity uses the literal `abelKernel` from the
three-edge Clifford-chain computation. It applies to arbitrary L² inputs
after Hardy projection, and directly to Hardy inputs. It does not yet prove
the differentiated four-operator chain formula or its boundary limit.
-/

noncomputable section

open Filter Topology MeasureTheory Metric ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingAbelOperatorKernel

open ExistingAbelRegularity ExistingAbelKernel ExistingChainCoefficient

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝔢" => euclideanSpaceEquiv n

/-- The actual continuous radial Cauchy trace, including radius zero. -/
def radialCauchyTrace (hn : 3 ≤ n) (f : CliffordSphereL2 n)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    C(unitSphere n, EuclideanCliffordCoordinates n) :=
  ⟨fun ω => cliffordCoordinatesL2 (cauchyTransform n f) (r • (ω : 𝔼)), by
    apply (cauchyTransform_monogenic_ball hn f).1.continuousOn.comp_continuous
      ((𝔢).continuous.comp (continuous_subtype_val.const_smul r))
    intro ω
    change euclideanNorm (𝔢 (r • (ω : 𝔼))) < 1
    rw [euclideanNorm_euclideanSpaceEquiv, norm_smul, Real.norm_of_nonneg hr0,
      mem_unitSphere_iff.1 ω.2, mul_one]
    exact hr1⟩

theorem radialCauchyTrace_apply (hn : 3 ≤ n) (f : CliffordSphereL2 n)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (ω : unitSphere n) :
    radialCauchyTrace hn f r hr0 hr1 ω =
      𝔈 (cauchyTransform n f (𝔢 (r • (ω : 𝔼)))) := rfl

/-- Pointwise identification with exactly the literal kernel in the existing
Clifford-chain coefficient calculation. -/
theorem radialCauchyTrace_eq_abelIntegral (hn : 3 ≤ n) (f : CliffordSphereL2 n)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (ω : unitSphere n) :
    radialCauchyTrace hn f r hr0 hr1 ω =
      𝔈 (sphereIntegral fun η : unitSphere n =>
        abelKernel ((sphereMeasure n).real Set.univ) (𝔢 ω) (𝔢 η) r *
          sphereL2Clifford f η) := by
  rw [radialCauchyTrace_apply, cauchyTransform_smul]
  simp_rw [abelKernel_eq_norm_formula]

/-- The L² class of the actual radial Cauchy integral is the spectral Abel
operator applied to the actual Hardy projection. No series identity or
operator identification is assumed. -/
theorem sphereContinuousL2_radialCauchyTrace (hn : 3 ≤ n) (f : CliffordSphereL2 n)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    sphereContinuousL2 n (radialCauchyTrace hn f r hr0 hr1) =
      sphereAbelL2 n r (hardyProjection n f) := by
  have hn2 : 2 ≤ n := by omega
  let g := cauchyTransform n f
  let Ω := {y : EuclideanPoint n | euclideanNorm y < 1}
  have hΩ : IsOpen Ω := isOpen_lt continuous_euclideanNorm continuous_const
  have hg : CliffordContDiffOn 2 g Ω := (cauchyTransform_monogenic_ball hn f).1
  have hD : Set.EqOn (smoothDirac g) 0 Ω := (cauchyTransform_monogenic_ball hn f).2
  have hB : ball (0 : 𝔼) 1 ⊆ 𝔢 ⁻¹' Ω := fun x hx => by
    simpa [Ω, euclideanNorm_euclideanSpaceEquiv, mem_ball_zero_iff] using hx
  have h0 : 𝔢 (0 : 𝔼) ∈ Ω := hB (mem_ball_self one_pos)
  choose Q hQ hQT using fun k =>
    exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn2 hΩ hg hD h0 k
  obtain ⟨⟨F, hF, hlim⟩, -, -⟩ := exists_tendsto_cauchyTransform hn f
  have hF' : ∀ t, 0 < t → t < 1 → ∀ ω : unitSphere n,
      F t ω = cliffordCoordinatesL2 g (t • (ω : 𝔼)) := by
    intro t ht0 ht1 ω
    simpa only [g, cliffordCoordinatesL2, cliffordCoordinates_apply, cauchyTransform_smul]
      using hF t ht0 ht1 ω
  have hboundary := sphericalMonogenicProjection_eq_of_tendsto hn2 hΩ hg hD hB
    F hF' hlim hQ hQT
  have htrace : ∀ k,
      sphericalMonogenicProjection n k
        (sphereContinuousL2 n (radialCauchyTrace hn f r hr0 hr1)) =
      r ^ k • sphericalMonogenicProjection n k (hardyProjection n f) := by
    intro k
    rw [sphericalMonogenicProjection_sphereContinuousL2_trace hn2 hΩ hg hD hB hr0 hr1
      (radialCauchyTrace hn f r hr0 hr1) (fun _ => rfl) hQ hQT k,
      hboundary k, map_smul, smul_smul]
    congr 1
    ring
  have hHardyTrace : sphereContinuousL2 n (radialCauchyTrace hn f r hr0 hr1) ∈ hardyL2 n :=
    sphereContinuousL2_mem_hardyL2 hn2 hΩ hg hD hB hr0 hr1
      (radialCauchyTrace hn f r hr0 hr1) (fun _ => rfl)
  have hHardy : hardyProjection n f ∈ hardyL2 n := Submodule.starProjection_apply_mem _ _
  apply eq_of_starProjection_eq sphericalDiracPiece_isHilbertSum
  intro i
  cases i with
  | inl k =>
    rw [starProjection_sphereAbelL2]
    simpa only [abelCoeff, abelDegree, Sum.elim_inl, id_eq,
      abelRadius_eq ⟨hr0, hr1.le⟩, sphericalMonogenicProjection,
      sphericalDiracPiece] using htrace k
  | inr k =>
    rw [starProjection_inr_eq_zero_of_mem_hardyL2 hHardyTrace,
      starProjection_sphereAbelL2, starProjection_inr_eq_zero_of_mem_hardyL2 hHardy, smul_zero]

/-- The operator represented by the Cauchy/Abel kernel on arbitrary L² input. -/
def abelKernelOperator (n : ℕ) (r : ℝ) : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n :=
  (sphereAbelL2 n r).comp (hardyProjection n)

theorem abelKernelOperator_eq_sphereContinuousL2 (hn : 3 ≤ n) (f : CliffordSphereL2 n)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    abelKernelOperator n r f =
      sphereContinuousL2 n (radialCauchyTrace hn f r hr0 hr1) :=
  (sphereContinuousL2_radialCauchyTrace hn f r hr0 hr1).symm

/-- The actual L² kernel operator has the literal Abel integral as an
almost-everywhere Clifford-valued representative, with the released sphere
measure and its actual normalization constant. -/
theorem abelKernelOperator_ae_eq_integral (hn : 3 ≤ n) (f : CliffordSphereL2 n)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    sphereL2Clifford (abelKernelOperator n r f) =ᵐ[sphereMeasure n]
      fun ω : unitSphere n => sphereIntegral fun η : unitSphere n =>
        abelKernel ((sphereMeasure n).real Set.univ) (𝔢 ω) (𝔢 η) r *
          sphereL2Clifford f η := by
  rw [abelKernelOperator_eq_sphereContinuousL2 hn f r hr0 hr1]
  filter_upwards [sphereContinuousL2_ae_eq (radialCauchyTrace hn f r hr0 hr1)] with ω hω
  simp [sphereL2Clifford, hω, cliffordEuclideanCoord, radialCauchyTrace_eq_abelIntegral]

/-- On Hardy inputs this is precisely the concrete regularizer already
proved to converge in every finite degree graph norm. -/
theorem sphereAbelL2_ae_eq_integral_of_mem_hardyL2 (hn : 3 ≤ n)
    {f : CliffordSphereL2 n} (hf : f ∈ hardyL2 n)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    sphereL2Clifford (sphereAbelL2 n r f) =ᵐ[sphereMeasure n]
      fun ω : unitSphere n => sphereIntegral fun η : unitSphere n =>
        abelKernel ((sphereMeasure n).real Set.univ) (𝔢 ω) (𝔢 η) r *
          sphereL2Clifford f η := by
  have h := abelKernelOperator_ae_eq_integral hn f r hr0 hr1
  simpa only [abelKernelOperator, ContinuousLinearMap.comp_apply, hardyProjection_of_mem hf] using h

end CliffordAnalysis.SzegoDiagonals.ExistingAbelOperatorKernel
