/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.Lp.TranslationContinuity
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Mollifications converge in `L¹`

For `g` integrable on a finite-dimensional real normed space with an additive Haar measure and
normed bumps `φᵢ` of radius tending to `0`, `∫ |φᵢ ⋆ g − g| → 0`
(`tendsto_integral_norm_convolution_sub`), as used for [BP82, Theorem 3.8].

## The argument

`(φ ⋆ g)(x) − g(x) = ∫ φ(t) (g(x − t) − g(x)) dt`, so by Fubini
`∫ |φ ⋆ g − g| ≤ ∫ φ(t) ∫ |g(x − t) − g(x)| dx dt`, at most `sup_{|t| < r} ∫ |g(x − t) − g(x)| dx`
for `φ` supported in `B(0, r)`, which tends to `0` by the continuity of translation in `L¹`
(`ClassicalAnalysis/Lp/TranslationContinuity.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped Convolution

namespace ClassicalAnalysis

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] [μ.IsNegInvariant]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Mollifications converge in `L¹`**: `∫ |φᵢ ⋆ g − g| → 0` for `g` integrable and bumps `φᵢ`
of radius tending to `0`. -/
theorem tendsto_integral_norm_convolution_sub {g : V → E} (hg : Integrable g μ) {ι : Type*}
    {l : Filter ι} {φ : ι → ContDiffBump (0 : V)} (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, ‖((φ i).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x - g x‖ ∂μ)
      l (𝓝 0) := by
  have hω := tendsto_integral_norm_comp_add_sub (μ := μ) hg
  rw [Metric.tendsto_nhds] at hω ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hω (ε / 2) (by positivity))
  filter_upwards [(Metric.tendsto_nhds.1 hφ) δ hδ] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (φ i).rOut_pos.le] at hi
  set ψ := (φ i).normed μ
  have hψi : Integrable ψ μ := (φ i).integrable_normed
  have hψ0 : ∀ t, 0 ≤ ψ t := (φ i).nonneg_normed
  -- the integrand on `V × V`
  set H : V × V → E := fun p => ψ p.2 • (g (p.1 - p.2) - g p.1)
  have hA : Integrable (fun p : V × V => ψ p.2 • g (p.1 - p.2)) (μ.prod μ) :=
    hψi.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hg
  have hB : Integrable (fun p : V × V => ψ p.2 • g p.1) (μ.prod μ) :=
    (hψi.smul_prod hg).swap
  have hH : Integrable H (μ.prod μ) := by
    refine (hA.sub hB).congr (.of_forall fun p => ?_)
    simp [H, smul_sub]
  -- the inner integral is the difference, its norm at most `∫ ψ(t) |g(x − t) − g(x)| dt`
  have hx : ∀ x, ‖(ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x - g x‖ ≤ ∫ t, ‖H (x, t)‖ ∂μ := by
    intro x
    have hA' : Integrable (fun t => ψ t • g (x - t)) μ :=
      ((φ i).hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ i).continuous_normed hg.locallyIntegrable x)
    have hB' : Integrable (fun t => ψ t • g x) μ := hψi.smul_const (g x)
    have he : (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x - g x = ∫ t, H (x, t) ∂μ := by
      rw [convolution_lsmul, show g x = ∫ t, ψ t • g x ∂μ by
        rw [integral_smul_const, (φ i).integral_normed, one_smul], ← integral_sub hA' hB']
      simp [H, smul_sub]
    rw [he]
    exact norm_integral_le_integral_norm _
  have hnorm : ∀ x t, ‖H (x, t)‖ = ψ t * ‖g (x - t) - g x‖ := fun x t => by
    simp [H, norm_smul, Real.norm_of_nonneg (hψ0 t)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc ∫ x, ‖(ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x - g x‖ ∂μ
      ≤ ∫ x, ∫ t, ‖H (x, t)‖ ∂μ ∂μ :=
        integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hH.norm.integral_prod_left
          (.of_forall hx)
    _ = ∫ t, ∫ x, ‖H (x, t)‖ ∂μ ∂μ := integral_integral_swap hH.norm
    _ = ∫ t, ψ t * ∫ x, ‖g (x + -t) - g x‖ ∂μ ∂μ := by
        congr 1; funext t; simp_rw [hnorm, integral_const_mul, sub_eq_add_neg]
    _ ≤ ∫ t, ψ t * (ε / 2) ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun t => mul_nonneg (hψ0 t)
          (integral_nonneg fun _ => norm_nonneg _)) (hψi.mul_const _) (.of_forall fun t => ?_)
        by_cases ht : ψ t = 0
        · simp [ht]
        refine mul_le_mul_of_nonneg_left ?_ (hψ0 t)
        have htb : t ∈ ball (0 : V) (φ i).rOut := by
          rw [← (φ i).support_normed_eq (μ := μ)]; exact ht
        have := hδ' (show dist (-t) 0 < δ by
          rw [dist_zero_right, norm_neg]; exact (mem_ball_zero_iff.1 htb).trans hi)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at this
        exact this.le
    _ = ε / 2 := by rw [integral_mul_const, (φ i).integral_normed, one_mul]
    _ < ε := half_lt_self hε

end ClassicalAnalysis
