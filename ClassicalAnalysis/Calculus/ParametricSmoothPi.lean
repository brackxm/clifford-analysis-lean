/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.ParametricSmooth

/-!
# Smoothness of parametric integrals with values in `ℝ^ι`

The vector-valued forms of `contDiffOn_integral_of_contDiffOn` and
`fderiv_integral_apply_of_contDiffOn` (`Calculus/ParametricSmooth.lean`), for kernels with values
in a finite product `ι → ℝ`, read coordinatewise: `x ↦ ∫ K(x, j a) dμ(a)` is `C^∞` on `U`
(`contDiffOn_integral_pi_of_contDiffOn`) and its derivative is taken under the integral
(`fderiv_integral_pi_apply_of_contDiffOn`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace ClassicalAnalysis

variable {α H P ι : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] [SecondCountableTopology α] {μ : Measure α} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
  {K : H × P → ι → ℝ} {W : Set (H × P)} {j : α → P} {U : Set H}

omit [SecondCountableTopology α] [FiniteDimensional ℝ H] in
private theorem integrable_comp (hK : ContDiffOn ℝ ∞ K W) (hj : Continuous j)
    (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) {x : H} (hx : x ∈ U) :
    Integrable (fun a => K (x, j a)) μ :=
  (hK.continuousOn.comp_continuous (continuous_const.prodMk hj) fun a =>
      hUW x hx a).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [SecondCountableTopology α] [FiniteDimensional ℝ H] in
private theorem integral_apply_eq (hK : ContDiffOn ℝ ∞ K W) (hj : Continuous j)
    (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) {x : H} (hx : x ∈ U) (i : ι) :
    (∫ a, K (x, j a) ∂μ) i = ∫ a, 1 * K (x, j a) i ∂μ := by
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).integral_comp_comm
    (integrable_comp (μ := μ) hK hj hUW hx)
  simp only [ContinuousLinearMap.proj_apply] at this
  simp only [one_mul, this]

/-- **Smoothness under the integral**, with values in `ι → ℝ`. -/
theorem contDiffOn_integral_pi_of_contDiffOn (hW : IsOpen W) (hK : ContDiffOn ℝ ∞ K W)
    (hj : Continuous j) (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) :
    ContDiffOn ℝ ∞ (fun x => ∫ a, K (x, j a) ∂μ) U := by
  refine contDiffOn_pi.2 fun i => ?_
  have hKi : ContDiffOn ℝ ∞ (fun z => K z i) W :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff.comp_contDiffOn hK
  exact (contDiffOn_integral_of_contDiffOn (μ := μ) hW hKi hj continuous_const hU hUW).congr
    fun x hx => integral_apply_eq hK hj hUW hx i

/-- **Differentiation under the integral**, with values in `ι → ℝ`:
`D(∫ K(·, j a) dμ)(x) y = ∫ DK(x, j a)(y, 0) dμ`. -/
theorem fderiv_integral_pi_apply_of_contDiffOn (hW : IsOpen W) (hK : ContDiffOn ℝ ∞ K W)
    (hj : Continuous j) (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) {x : H} (hx : x ∈ U)
    (y : H) :
    fderiv ℝ (fun x => ∫ a, K (x, j a) ∂μ) x y = ∫ a, fderiv ℝ K (x, j a) (y, 0) ∂μ := by
  have hKi : ∀ i, ContDiffOn ℝ ∞ (fun z => K z i) W := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff.comp_contDiffOn hK
  have hdiff : DifferentiableAt ℝ (fun x => ∫ a, K (x, j a) ∂μ) x :=
    ((contDiffOn_integral_pi_of_contDiffOn (μ := μ) hW hK hj hU hUW).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  have hint : Integrable (fun a => fderiv ℝ K (x, j a) (y, 0)) μ :=
    (((hK.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const).comp_continuous
      (continuous_const.prodMk hj) fun a => hUW x hx a).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  funext i
  have h1 : fderiv ℝ (fun x => ∫ a, K (x, j a) ∂μ) x y i =
      fderiv ℝ (fun x => (∫ a, K (x, j a) ∂μ) i) x y := by
    have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
    rw [show (fun x => (∫ a, K (x, j a) ∂μ) i) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) ∘
        fun x => ∫ a, K (x, j a) ∂μ from rfl, this]
    rfl
  have h2 : (fun x => (∫ a, K (x, j a) ∂μ) i) =ᶠ[𝓝 x] fun x => ∫ a, 1 * K (x, j a) i ∂μ := by
    filter_upwards [hU.mem_nhds hx] with x' hx'
    exact integral_apply_eq hK hj hUW hx' i
  have h3 := fderiv_integral_apply_of_contDiffOn (μ := μ) hW (hKi i) hj
    (continuous_const (y := (1 : ℝ))) hU hUW hx y
  have h4 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).integral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply] at h4
  rw [h1, h2.fderiv_eq, h3, ← h4]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have hd : DifferentiableAt ℝ K (x, j a) :=
    ((hK.contDiffAt (hW.mem_nhds (hUW x hx a))).differentiableAt (by simp))
  have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt.comp (x, j a)
    hd.hasFDerivAt).fderiv
  simp only [one_mul]
  rw [show (fun z => K z i) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) ∘ K
    from rfl, this]
  rfl

end ClassicalAnalysis
