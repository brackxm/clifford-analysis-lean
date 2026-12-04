/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.KerzmanStein.ResolventDiagonalPairing
public import CliffordAnalysis.Hardy.SzegoDiagonals.Eulerian.EulerianPairing

@[expose] public section

/-!
# Smooth transport of a fixed globally smooth boundary test

For a fixed smooth Clifford-valued function u on the ambient Euclidean
space, the actual radial boundary transport of its boundary L² class
is the sphere L² class of sqrt(J_t) times u(F_t(theta)).
The finite-dimensional Jacobian and position formulas prove this family
is C-infinity in the fixed sphere Hilbert norm.

This is the test-side regularity required to differentiate the actual
Szego reproducing identity; it does NOT assume any Eulerian regularity
of the moving Szego kernel.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingTransportedTests

open ExistingLocalizedFamilies ExistingCauchyRegularity
open ExistingCauchyColumn ExistingKernelSmoothness ExistingParametricL2
open ExistingRadialSurfaceMeasure ExistingWeightedL2
open ExistingBoundaryPairingVariation ExistingSmoothSurfaceVariation
open ExistingRadialWeight RadialGramDensity ReproducingDifferentiation
open ExistingRadialFamily ExistingRadialPairing

/-- The actual transported smooth test, written in finite-dimensional
surface data. -/
def smoothTestKernel (n : ℕ)
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (q : Parameters × SurfaceData (n + 1)) :
    EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
  sqrtJacobian n q •
    cliffordEuclideanCoord (n + 1)
      (u (surfacePosition (n + 1) q))

/-- Joint C-infinity regularity of the actual weighted pullback formula. -/
theorem smooth_smoothTestKernel (n : ℕ)
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x))) :
    ContDiffOn ℝ ∞ (smoothTestKernel n u) (cauchyRegion (n + 1)) := by
  have hpos : ContDiff ℝ ∞
      (fun q : Parameters × SurfaceData (n + 1) =>
        cliffordEuclideanCoord (n + 1)
          (u (surfacePosition (n + 1) q))) :=
    hu.comp (smooth_surfacePosition (n + 1))
  exact (smooth_sqrtJacobian n).smul hpos.contDiffOn

/-- First actual parameter derivative of the weighted pullback
of a smooth fixed test, evaluated at the sphere. The Jacobian contributes
one half of the hypersurface dimension; the spatial argument contributes
the radial derivative. This is the concrete first test-variation operator
appearing in the genuine Szegő reproducing recurrence. -/
theorem fderiv_smoothTestKernel_slice_zero
    (n : ℕ)
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (θ : Ambient (n + 1))
    (hu : DifferentiableAt ℝ
      (fun x => cliffordEuclideanCoord (n + 1) (u x)) θ)
    (h : Fin 4 → ℝ) (G : Fin 4 → Ambient (n + 1))
    (v : Parameters) :
    fderiv ℝ (fun t => smoothTestKernel n u (t, ((h, G), θ))) 0 v =
      (radiusLinear h v) •
        (fderiv ℝ (fun x => cliffordEuclideanCoord (n + 1) (u x)) θ θ +
          ((n : ℝ) / 2) • cliffordEuclideanCoord (n + 1) (u θ)) := by
  let U : Ambient (n + 1) → EuclideanSpace ℝ (Finset (Fin (n + 1))) :=
    fun x => cliffordEuclideanCoord (n + 1) (u x)
  have hdensity := (hasFDerivAt_density_zero n h G).sqrt (by simp)
  have hradius := (hasFDerivAt_radius h 0).smul_const θ
  have hu0 : HasFDerivAt U (fderiv ℝ U θ)
      (radius h 0 • θ) := by
    simpa [radius_zero] using hu.hasFDerivAt
  have hposition := hu0.comp (0 : Parameters) hradius
  have hder := hdensity.smul hposition
  change HasFDerivAt
    (fun t => smoothTestKernel n u (t, ((h, G), θ))) _ 0 at hder
  rw [hder.fderiv]
  -- Normalize the bounded-linear-map sum and composition before simplifying
  -- the scalar coefficients; otherwise the reductions remain hidden.
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    Function.comp_apply, density_zero, Real.sqrt_one,
    radius_zero, one_smul, mul_one, map_smul, smul_add, smul_smul,
    smul_eq_mul, U, div_eq_mul_inv, mul_assoc] ; module

end CliffordAnalysis.SzegoDiagonals.ExistingTransportedTests

namespace CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingCauchyColumn ExistingKernelSmoothness
open ExistingParametricL2 ExistingWeightedL2 ExistingBoundaryPairingVariation
open ExistingSmoothSurfaceVariation ExistingRadialWeight ExistingRadialPairing
open RadialGramDensity ReproducingDifferentiation ExistingTransportedTests

theorem smoothTestKernel_single_coordinate (n : ℕ)
    (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (θ : unitSphere (n + 1)) :
    ∃ i : Fin 4, ∀ t s : Parameters, t i = s i →
      smoothTestKernel n u (t, surfaceData (n + 1) hm Pprof θ) =
        smoothTestKernel n u (s, surfaceData (n + 1) hm Pprof θ) := by
  let h : Fin 4 → ℝ := fun j => (Pprof).bump j θ
  let G : Fin 4 → Ambient (n + 1) :=
    fun j => tangentialGradient ((Pprof).bump j) θ
  obtain ⟨i, hi⟩ := exists_single_active_profile
    (Pprof).bump (SeparatedProfileAssumptions.nonneg (P := Pprof))
    (SeparatedProfileAssumptions.disjoint (P := Pprof)) θ.1
  have hh : ∀ j, j ≠ i → h j = 0 :=
    fun j hji => (hi j hji).1
  have hG : ∀ j, j ≠ i → G j = 0 :=
    fun j hji => tangentialGradient_eq_zero_of_fderiv_eq_zero
      θ (hi j hji).2
  have hr : ∀ t s : Parameters, t i = s i →
      radius h t = radius h s := by
    intro t s hts
    simp only [radius, radiusLinear_eq_of_single h i hh, hts]
  have hd : ∀ t s : Parameters, t i = s i →
      density n h G t = density n h G s :=
    density_dependsOn_of_single n h G i hh hG
  refine ⟨i, ?_⟩
  intro t s hts
  change (Real.sqrt (density n h G t)) •
      cliffordEuclideanCoord (n + 1) (u (radius h t • θ.1)) =
    (Real.sqrt (density n h G s)) •
      cliffordEuclideanCoord (n + 1) (u (radius h s • θ.1))
  rw [hd t s hts, hr t s hts]

/-- Every pointwise mixed parameter jet of a smooth transported
fixed test, with two or more distinct cap labels, is zero. This
is proved in the genuine Fréchet iterDirection convention, using
single-cap dependence and the scalar coordinate projections.
It does not assert an interchange with an L² derivative yet. -/
theorem smoothTestKernel_distinct_mixed_zero
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x)))
    (θ : unitSphere (n + 1))
    (w : List (Fin 4)) (hnd : w.Nodup) (hlen : 2 ≤ w.length) :
    iterDirection coordinateDirection w
      (fun t => smoothTestKernel n u
        (t, surfaceData (n + 1) hm Pprof θ)) 0 = 0 := by
  let U := admissibleParameters (n + 1) hm Pprof
  have hU := admissibleParameters_isOpen (n + 1) hm Pprof
  have h0 := zero_mem_admissibleParameters (n + 1) hm Pprof
  have harg : ContDiff ℝ ∞
      (fun t : Parameters => (t, surfaceData (n + 1) hm Pprof θ)) :=
    contDiff_id.prodMk contDiff_const
  have hF : ContDiffOn ℝ ∞
      (fun t => smoothTestKernel n u
        (t, surfaceData (n + 1) hm Pprof θ)) U :=
    (smooth_smoothTestKernel n u hu).comp harg.contDiffOn
      (fun t ht => surfaceData_mem_cauchyRegion (n + 1) hm Pprof t ht θ)
  obtain ⟨i, hi⟩ := smoothTestKernel_single_coordinate n hm Pprof u θ
  ext A
  let ℓ : EuclideanSpace ℝ (Finset (Fin (n + 1))) →L[ℝ] ℝ :=
    EuclideanSpace.proj A
  have hdep : DependsOn i
      (fun t => ℓ (smoothTestKernel n u
        (t, surfaceData (n + 1) hm Pprof θ))) := by
    intro t s hts
    exact congrArg ℓ (hi t s hts)
  have hvanish : mixedDirectional (w.map coordinateDirection)
      (fun t => ℓ (smoothTestKernel n u
        (t, surfaceData (n + 1) hm Pprof θ))) 0 = 0 :=
    congrFun (hdep.mixedDirectional_nodup_eq_zero w hnd hlen) 0
  have hcompat := (mixedDirectional_comp_clm_of_contDiffOn hU
    coordinateDirection w (hF.of_le (by simp)) ℓ) h0
  have hcoord := hcompat.symm.trans hvanish
  simpa only [ℓ, EuclideanSpace.coe_proj, PiLp.zero_apply] using hcoord

/-- The boundary trace of `u` on the perturbed domain at parameter `t`, transported to
`L²(S^n)` by the radial boundary isometry. -/
def radialSmoothTest (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (t : Parameters) : CliffordSphereL2 (n + 1) :=
  radialBoundaryTransport (n + 1) hm Pprof t
    (boundaryL2
      ((Pprof).domain (unitBallDomain (n + 1)) t) u)

/-- On every admissible radial domain, the actual transported test is
the L² class of its explicit smooth finite-data kernel. -/
theorem radialSmoothTest_eq_kernelL2 (n : ℕ)
    (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x)))
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm Pprof) :
    radialSmoothTest n hm Pprof u t =
      kernelL2 (sphereMeasure (n + 1)) (smoothTestKernel n u)
        (surfaceData (n + 1) hm Pprof) t := by
  let D := (Pprof).domain (unitBallDomain (n + 1)) t
  have hmem := memLp_boundary_of_continuous_coordinates D hu.continuous
  have hc := boundaryL2_ae_eq hmem
  have hpull := (absolutelyContinuous_weighted
    (continuous_jacobianWeight (n + 1) hm Pprof t ht).measurable
    (jacobianWeight_pos (n + 1) hm Pprof t ht)).ae_eq
      ((sphereMap_measurePreserving (n + 1) hm Pprof t ht).quasiMeasurePreserving.ae_eq_comp hc)
  have hK := kernelL2_ae_eq (sphereMeasure (n + 1))
    (smooth_smoothTestKernel n u hu).continuousOn
    (continuous_surfaceData (n + 1) hm Pprof)
    (surfaceData_mem_cauchyRegion (n + 1) hm Pprof t ht)
  unfold radialSmoothTest
  rw [radialBoundaryTransport_eq (n + 1) hm Pprof t ht]
  apply Lp.ext
  filter_upwards [radialBoundarySphereL2Equiv_ae (n + 1) hm Pprof t ht
    (boundaryL2 D u), hpull, hK] with θ hθ hs hk
  simp only [Function.comp_apply] at hs
  rw [hθ, hs, hk]
  simp only [smoothTestKernel, sqrtJacobian_surfaceData,
    surfacePosition_surfaceData]

/-- True C-infinity parameter regularity of an actual fixed smooth
test after boundary transport into the sphere Hilbert space. -/
theorem smooth_radialSmoothTest (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x))) :
    ContDiffOn ℝ ∞ (radialSmoothTest n hm Pprof u)
      (admissibleParameters (n + 1) hm Pprof) := by
  have h := smoothOn_kernelL2 (sphereMeasure (n + 1))
    (cauchyRegion_isOpen (n + 1))
    (smooth_smoothTestKernel n u hu)
    (continuous_surfaceData (n + 1) hm Pprof)
    (admissibleParameters_isOpen (n + 1) hm Pprof)
    (fun t ht θ => surfaceData_mem_cauchyRegion (n + 1) hm Pprof t ht θ)
  exact h.congr fun t ht => radialSmoothTest_eq_kernelL2 n hm Pprof u hu t ht

/-- Differentiation of a genuine transported smooth fixed test commutes
with passage to the fixed sphere L² space. The derivative is the actual
Fréchet derivative of the explicit Jacobian-weighted radial evaluation,
not merely a formal boundary shape derivative. -/
theorem fderiv_radialSmoothTest_ae_eq
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x)))
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm Pprof)
    (v : Parameters) :
    fderiv ℝ (radialSmoothTest n hm Pprof u) t v
      =ᵐ[sphereMeasure (n + 1)] fun θ =>
        fderiv ℝ (smoothTestKernel n u)
          (t, surfaceData (n + 1) hm Pprof θ) (v, 0) := by
  have hmem : ∀ᶠ s in 𝓝 t,
      s ∈ admissibleParameters (n + 1) hm Pprof :=
    (admissibleParameters_isOpen (n + 1) hm Pprof).mem_nhds ht
  have heq : radialSmoothTest n hm Pprof u =ᶠ[𝓝 t]
      kernelL2 (sphereMeasure (n + 1)) (smoothTestKernel n u)
        (surfaceData (n + 1) hm Pprof) :=
    hmem.mono fun s hs => radialSmoothTest_eq_kernelL2 n hm Pprof u hu s hs
  rw [heq.fderiv_eq]
  exact fderiv_kernelL2_ae_eq (sphereMeasure (n + 1))
    (cauchyRegion_isOpen (n + 1))
    ((smooth_smoothTestKernel n u hu).of_le (by simp))
    (continuous_surfaceData (n + 1) hm Pprof)
    (admissibleParameters_isOpen (n + 1) hm Pprof)
    (fun s hs θ => surfaceData_mem_cauchyRegion (n + 1) hm Pprof s hs θ)
    ht v

/-- Every finite mixed Fréchet derivative of an actual smoothly
transported fixed test has an a.e. representative obtained by
differentiating its explicit finite-dimensional weighted kernel.
The proof uses the continuous linear evaluation and L² maps on
compact sphere functions, not an unjustified pointwise derivative
of an arbitrary L² class. -/
theorem iterDirection_radialSmoothTest_ae_eq
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x)))
    (w : List (Fin 4))
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm Pprof) :
    iterDirection coordinateDirection w (radialSmoothTest n hm Pprof u) t
      =ᵐ[sphereMeasure (n + 1)] fun θ =>
        iterDirection coordinateDirection w
          (fun s => smoothTestKernel n u
            (s, surfaceData (n + 1) hm Pprof θ)) t := by
  let μ := sphereMeasure (n + 1)
  let K := smoothTestKernel n u
  let j := surfaceData (n + 1) hm Pprof
  let U := admissibleParameters (n + 1) hm Pprof
  have hU := admissibleParameters_isOpen (n + 1) hm Pprof
  have hbase : EqOn (radialSmoothTest n hm Pprof u)
      (kernelL2 μ K j) U :=
    fun s hs => radialSmoothTest_eq_kernelL2 n hm Pprof u hu s hs
  have hCM : ContDiffOn ℝ ∞ (kernelCM K j) U :=
    smoothOn_kernelCM (cauchyRegion_isOpen (n + 1))
      (smooth_smoothTestKernel n u hu)
      (continuous_surfaceData (n + 1) hm Pprof) hU
      (fun s hs θ => surfaceData_mem_cauchyRegion (n + 1) hm Pprof s hs θ)
  have hcongr := iterDirection_congr_on hU hbase
    coordinateDirection w ht
  have hcomm := (iterDirection_comp_clm hU hCM coordinateDirection w
    (ContinuousMap.toLp
      (E := EuclideanSpace ℝ (Finset (Fin (n + 1))))
      2 μ ℝ)) ht
  have hrep : iterDirection coordinateDirection w
      (radialSmoothTest n hm Pprof u) t =
      (ContinuousMap.toLp
        (E := EuclideanSpace ℝ (Finset (Fin (n + 1))))
        2 μ ℝ)
        (iterDirection coordinateDirection w (kernelCM K j) t) := by
    change iterDirection coordinateDirection w (kernelL2 μ K j) t =
      (ContinuousMap.toLp
        (E := EuclideanSpace ℝ (Finset (Fin (n + 1))))
        2 μ ℝ)
        (iterDirection coordinateDirection w (kernelCM K j) t) at hcomm
    exact hcongr.trans hcomm
  rw [hrep]
  filter_upwards [ContinuousMap.coeFn_toLp
    (E := EuclideanSpace ℝ (Finset (Fin (n + 1))))
    (𝕜 := ℝ) (p := 2) μ
      (iterDirection coordinateDirection w (kernelCM K j) t)]
    with θ hθ
  rw [hθ]
  have heval := (iterDirection_comp_clm hU hCM coordinateDirection w
    (ContinuousMap.evalCLM ℝ θ)) ht
  have hpoint : EqOn (fun s => kernelCM K j s θ)
      (fun s => K (s, j θ)) U := by
    intro s hs
    exact kernelCM_apply (smooth_smoothTestKernel n u hu).continuousOn
      (continuous_surfaceData (n + 1) hm Pprof)
      (fun η => surfaceData_mem_cauchyRegion (n + 1) hm Pprof s hs η) θ
  have hcomp := iterDirection_congr_on hU hpoint
    coordinateDirection w ht
  exact heval.symm.trans hcomp

/-- The distinct mixed Hilbert-space jets of any genuinely transported
fixed smooth test vanish. This is stronger than pointwise
cancellation: it is equality in the actual fixed sphere L² space. -/
theorem radialSmoothTest_distinct_mixed_zero
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1)) [SeparatedProfileAssumptions Pprof]
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x)))
    (w : List (Fin 4)) (hnd : w.Nodup) (hlen : 2 ≤ w.length) :
    iterDirection coordinateDirection w
      (radialSmoothTest n hm Pprof u) 0 = 0 := by
  apply Lp.ext
  have hrep := iterDirection_radialSmoothTest_ae_eq
    n hm Pprof u hu w 0 (zero_mem_admissibleParameters (n + 1) hm Pprof)
  filter_upwards [hrep,
    (Lp.coeFn_zero (E := EuclideanSpace ℝ (Finset (Fin (n + 1))))
      (p := 2) (μ := sphereMeasure (n + 1)))]
    with θ hθ hz
  rw [smoothTestKernel_distinct_mixed_zero n hm Pprof u hu θ w hnd hlen] at hθ
  exact hθ.trans hz.symm

/-- At the round sphere, the actual Hilbert-space derivative of the
transported smooth test has the a.e. Eulerian form
h_i (radial derivative + (m-1)/2 times the value).
The half-area coefficient comes from the unitary square-root
Jacobian; it is not inserted as an axiom. -/
theorem direction_radialSmoothTest_zero_coordinate_ae_eq
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x)))
    (i : Fin 4) :
    direction (coordinateDirection i) (radialSmoothTest n hm Pprof u) 0
      =ᵐ[sphereMeasure (n + 1)] fun θ =>
        (Pprof).bump i θ •
          (fderiv ℝ (fun x => cliffordEuclideanCoord (n + 1) (u x))
              θ.1 θ.1 +
            ((n : ℝ) / 2) • cliffordEuclideanCoord (n + 1) (u θ.1)) := by
  have ht := zero_mem_admissibleParameters (n + 1) hm Pprof
  filter_upwards [fderiv_radialSmoothTest_ae_eq
    n hm Pprof u hu 0 ht (coordinateDirection i)] with θ hθ
  change fderiv ℝ (radialSmoothTest n hm Pprof u) 0
    (coordinateDirection i) θ = _ 
  rw [hθ]
  have hregion := surfaceData_mem_cauchyRegion (n + 1) hm Pprof 0 ht θ
  have hdiff := ((smooth_smoothTestKernel n u hu).contDiffAt
    ((cauchyRegion_isOpen (n + 1)).mem_nhds hregion)).differentiableAt (by simp)
  have hpair := (hasFDerivAt_id (𝕜 := ℝ) (0 : Parameters)).prodMk
    (hasFDerivAt_const (𝕜 := ℝ)
      (surfaceData (n + 1) hm Pprof θ) (0 : Parameters))
  have hc := hdiff.hasFDerivAt.comp (0 : Parameters) hpair
  change HasFDerivAt
    (fun t => smoothTestKernel n u
      (t, surfaceData (n + 1) hm Pprof θ)) _ 0 at hc
  have hslice : fderiv ℝ
      (fun t => smoothTestKernel n u
        (t, surfaceData (n + 1) hm Pprof θ)) 0
      (coordinateDirection i) =
      fderiv ℝ (smoothTestKernel n u)
        (0, surfaceData (n + 1) hm Pprof θ) (coordinateDirection i, 0) := by
    rw [hc.fderiv]
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply]
  rw [← hslice]
  have hcalc := fderiv_smoothTestKernel_slice_zero n u θ.1
    ((hu.differentiable (by simp)) θ.1)
    (fun j => (Pprof).bump j θ)
    (fun j => tangentialGradient ((Pprof).bump j) θ)
    (coordinateDirection i)
  simpa only [ExistingGeneralRadial.surfaceData, ExistingGeneralRadial.profileData,
    radiusLinear_coordinate] using hcalc

/-- The first variation of the genuinely transported smooth test,
paired with an arbitrary actual sphere L² vector, equals the
Eulerian radial-derivative plus half-area weighted integral.
This is a weak operator matrix-element identity, with no assumption
that the L² input is smooth or lies in the domain of an unbounded N. -/
theorem inner_direction_radialSmoothTest_zero
    (n : ℕ) (hm : 4 ≤ n + 1) (Pprof : RadialProfiles (n + 1))
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x)))
    (i : Fin 4) (z : CliffordSphereL2 (n + 1)) :
    inner ℝ (direction (coordinateDirection i)
      (radialSmoothTest n hm Pprof u) 0) z =
      ∫ θ : unitSphere (n + 1),
        (Pprof).bump i θ *
          ⟪(fderiv ℝ (fun x => cliffordEuclideanCoord (n + 1) (u x))
              θ.1 θ.1 +
            ((n : ℝ) / 2) • cliffordEuclideanCoord (n + 1) (u θ.1)),
            z θ⟫_ℝ ∂sphereMeasure (n + 1) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [direction_radialSmoothTest_zero_coordinate_ae_eq
    n hm Pprof u hu i] with θ hθ
  rw [hθ, real_inner_smul_left]

end CliffordAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace CliffordAnalysis.SzegoDiagonals.ExistingTransportedTests

open ExistingLocalizedFamilies ExistingCauchyRegularity
open ExistingCauchyColumn ExistingKernelSmoothness ExistingParametricL2
open ExistingRadialSurfaceMeasure ExistingWeightedL2
open ExistingBoundaryPairingVariation ExistingSmoothSurfaceVariation
open ExistingRadialWeight RadialGramDensity ReproducingDifferentiation
open ExistingRadialFamily ExistingRadialPairing

/-- At each fixed sphere point the actual weighted pullback of a
fixed test depends on *at most one* of the four deformation parameters.
This is an exact identity for all parameter values, not merely a
vanishing first variation. The same active cap governs both the radial
position and the square-root surface Jacobian. -/
theorem smoothTestKernel_single_coordinate (n : ℕ)
    (hm : 4 ≤ n + 1) (k : ℕ)
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (θ : unitSphere (n + 1)) :
    ∃ i : Fin 4, ∀ t s : Parameters, t i = s i →
      smoothTestKernel n u (t, surfaceData (n + 1) hm k θ) =
        smoothTestKernel n u (s, surfaceData (n + 1) hm k θ) := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.smoothTestKernel_single_coordinate n hm (profiles (n+1) hm k) u θ

/-- Every pointwise mixed parameter jet of a smooth transported
fixed test, with two or more distinct cap labels, is zero. This
is proved in the genuine Fréchet iterDirection convention, using
single-cap dependence and the scalar coordinate projections.
It does not assert an interchange with an L² derivative yet. -/
theorem smoothTestKernel_distinct_mixed_zero
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x)))
    (θ : unitSphere (n + 1))
    (w : List (Fin 4)) (hnd : w.Nodup) (hlen : 2 ≤ w.length) :
    iterDirection coordinateDirection w
      (fun t => smoothTestKernel n u
        (t, surfaceData (n + 1) hm k θ)) 0 = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.smoothTestKernel_distinct_mixed_zero n hm (profiles (n+1) hm k) u hu θ w hnd hlen

/-- Actual boundary L² pullback of a fixed globally smooth test. -/
def radialSmoothTest (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (t : Parameters) : CliffordSphereL2 (n + 1) :=
  radialBoundaryTransport (n + 1) hm k t
    (boundaryL2
      ((profiles (n + 1) hm k).domain (unitBallDomain (n + 1)) t) u)

/-- On every admissible radial domain, the actual transported test is
the L² class of its explicit smooth finite-data kernel. -/
theorem radialSmoothTest_eq_kernelL2 (n : ℕ)
    (hm : 4 ≤ n + 1) (k : ℕ)
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x)))
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm k) :
    radialSmoothTest n hm k u t =
      kernelL2 (sphereMeasure (n + 1)) (smoothTestKernel n u)
        (surfaceData (n + 1) hm k) t :=
  ExistingGeneralRadial.radialSmoothTest_eq_kernelL2 n hm (profiles (n+1) hm k) u hu t ht

/-- True C-infinity parameter regularity of an actual fixed smooth
test after boundary transport into the sphere Hilbert space. -/
theorem smooth_radialSmoothTest (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x))) :
    ContDiffOn ℝ ∞ (radialSmoothTest n hm k u)
      (admissibleParameters (n + 1) hm k) :=
  ExistingGeneralRadial.smooth_radialSmoothTest n hm (profiles (n+1) hm k) u hu

/-- Differentiation of a genuine transported smooth fixed test commutes
with passage to the fixed sphere L² space. The derivative is the actual
Fréchet derivative of the explicit Jacobian-weighted radial evaluation,
not merely a formal boundary shape derivative. -/
theorem fderiv_radialSmoothTest_ae_eq
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x)))
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm k)
    (v : Parameters) :
    fderiv ℝ (radialSmoothTest n hm k u) t v
      =ᵐ[sphereMeasure (n + 1)] fun θ =>
        fderiv ℝ (smoothTestKernel n u)
          (t, surfaceData (n + 1) hm k θ) (v, 0) :=
  ExistingGeneralRadial.fderiv_radialSmoothTest_ae_eq n hm (profiles (n+1) hm k) u hu t ht v

/-- Every finite mixed Fréchet derivative of an actual smoothly
transported fixed test has an a.e. representative obtained by
differentiating its explicit finite-dimensional weighted kernel.
The proof uses the continuous linear evaluation and L² maps on
compact sphere functions, not an unjustified pointwise derivative
of an arbitrary L² class. -/
theorem iterDirection_radialSmoothTest_ae_eq
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x)))
    (w : List (Fin 4))
    (t : Parameters) (ht : t ∈ admissibleParameters (n + 1) hm k) :
    iterDirection coordinateDirection w (radialSmoothTest n hm k u) t
      =ᵐ[sphereMeasure (n + 1)] fun θ =>
        iterDirection coordinateDirection w
          (fun s => smoothTestKernel n u
            (s, surfaceData (n + 1) hm k θ)) t :=
  ExistingGeneralRadial.iterDirection_radialSmoothTest_ae_eq n hm (profiles (n+1) hm k) u hu w t ht

/-- The distinct mixed Hilbert-space jets of any genuinely transported
fixed smooth test vanish. This is stronger than pointwise
cancellation: it is equality in the actual fixed sphere L² space. -/
theorem radialSmoothTest_distinct_mixed_zero
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x)))
    (w : List (Fin 4)) (hnd : w.Nodup) (hlen : 2 ≤ w.length) :
    iterDirection coordinateDirection w
      (radialSmoothTest n hm k u) 0 = 0 := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (profiles (n+1) hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated (n+1) hm k
  exact ExistingGeneralRadial.radialSmoothTest_distinct_mixed_zero n hm (profiles (n+1) hm k) u hu w hnd hlen

/-- At the round sphere, the actual Hilbert-space derivative of the
transported smooth test has the a.e. Eulerian form
h_i (radial derivative + (m-1)/2 times the value).
The half-area coefficient comes from the unitary square-root
Jacobian; it is not inserted as an axiom. -/
theorem direction_radialSmoothTest_zero_coordinate_ae_eq
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x)))
    (i : Fin 4) :
    direction (coordinateDirection i) (radialSmoothTest n hm k u) 0
      =ᵐ[sphereMeasure (n + 1)] fun θ =>
        (profiles (n + 1) hm k).bump i θ •
          (fderiv ℝ (fun x => cliffordEuclideanCoord (n + 1) (u x))
              θ.1 θ.1 +
            ((n : ℝ) / 2) • cliffordEuclideanCoord (n + 1) (u θ.1)) :=
  ExistingGeneralRadial.direction_radialSmoothTest_zero_coordinate_ae_eq n hm (profiles (n+1) hm k) u hu i

/-- The first variation of the genuinely transported smooth test,
paired with an arbitrary actual sphere L² vector, equals the
Eulerian radial-derivative plus half-area weighted integral.
This is a weak operator matrix-element identity, with no assumption
that the L² input is smooth or lies in the domain of an unbounded N. -/
theorem inner_direction_radialSmoothTest_zero
    (n : ℕ) (hm : 4 ≤ n + 1) (k : ℕ)
    (u : Ambient (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hu : ContDiff ℝ ∞
      (fun x => cliffordEuclideanCoord (n + 1) (u x)))
    (i : Fin 4) (z : CliffordSphereL2 (n + 1)) :
    inner ℝ (direction (coordinateDirection i)
      (radialSmoothTest n hm k u) 0) z =
      ∫ θ : unitSphere (n + 1),
        (profiles (n + 1) hm k).bump i θ *
          ⟪(fderiv ℝ (fun x => cliffordEuclideanCoord (n + 1) (u x))
              θ.1 θ.1 +
            ((n : ℝ) / 2) • cliffordEuclideanCoord (n + 1) (u θ.1)),
            z θ⟫_ℝ ∂sphereMeasure (n + 1) :=
  ExistingGeneralRadial.inner_direction_radialSmoothTest_zero n hm (profiles (n+1) hm k) u hu i z

end CliffordAnalysis.SzegoDiagonals.ExistingTransportedTests
