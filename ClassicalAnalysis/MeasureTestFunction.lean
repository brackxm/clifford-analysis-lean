/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Finite measures are determined by smooth test functions

Two finite measures on a finite-dimensional real normed space, both carried by a compact set `K`,
that give the same integral to every smooth function with compact support are equal
(`ext_of_forall_integral_contDiff_eq`): a continuous `f` with compact support is uniformly within
`ε` of a smooth `g` (mathlib's `UniformContinuous.exists_contDiff_dist_le`), and `χ g`, `χ` a
smooth bump equal to `1` on `K`, has compact support; the measures are regular, and so determined by
their integrals of the continuous functions with compact support. Used for [DB79, Theorem 4.3].
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Finite measures carried by a compact set are determined by smooth test functions.** -/
theorem ext_of_forall_integral_contDiff_eq {μ ν : Measure E} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {K : Set E} (hK : IsCompact K) (hμ : μ Kᶜ = 0) (hν : ν Kᶜ = 0)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) :
    μ = ν := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set χ : ContDiffBump (0 : E) := ⟨max R 0 + 1, max R 0 + 2, by positivity, by linarith⟩
  have hχK : ∀ x ∈ K, χ x = 1 := fun x hx => χ.one_of_mem_closedBall
    (closedBall_subset_closedBall (by simp only [χ]; linarith [le_max_left R 0]) (hR hx))
  have hf : UniformContinuous f := f.hasCompactSupport.uniformContinuous_of_continuous f.continuous
  -- `|∫ f dμ − ∫ f dν| ≤ ε (μ(E) + ν(E))` for every `ε > 0`
  have key : ∀ ε > 0, |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ ε * (μ.real univ + ν.real univ) := by
    intro ε hε
    obtain ⟨g, hg, hgf⟩ := hf.exists_contDiff_dist_le hε
    set ψ : E → ℝ := fun x => χ x * g x
    have hψ : ContDiff ℝ ∞ ψ := χ.contDiff.mul hg
    have hψc : HasCompactSupport ψ := χ.hasCompactSupport.mul_right
    have hfi : ∀ ρ : Measure E, [IsFiniteMeasure ρ] → Integrable (fun x => f x) ρ := fun ρ _ =>
      f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    have hψi : ∀ ρ : Measure E, [IsFiniteMeasure ρ] → Integrable ψ ρ := fun ρ _ =>
      hψ.continuous.integrable_of_hasCompactSupport hψc
    have hbound : ∀ ρ : Measure E, [IsFiniteMeasure ρ] → ρ Kᶜ = 0 →
        |∫ x, f x ∂ρ - ∫ x, ψ x ∂ρ| ≤ ε * ρ.real univ := by
      intro ρ _ hρ
      rw [← integral_sub (hfi ρ) (hψi ρ)]
      have hae : ∀ᵐ x ∂ρ, ‖f x - ψ x‖ ≤ ε := by
        have : ∀ᵐ x ∂ρ, x ∈ K := measure_eq_zero_iff_ae_notMem.1 hρ |>.mono fun x hx => by
          simpa using hx
        filter_upwards [this] with x hx
        rw [show ψ x = g x by simp [ψ, hχK x hx], ← dist_eq_norm, dist_comm]
        exact (hgf x).le
      calc |∫ x, f x - ψ x ∂ρ| = ‖∫ x, f x - ψ x ∂ρ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ε * ρ.real univ := norm_integral_le_of_norm_le_const hae
    have h1 := hbound μ hμ
    have h2 := hbound ν hν
    rw [h ψ hψ hψc] at h1
    calc |∫ x, f x ∂μ - ∫ x, f x ∂ν|
        ≤ |∫ x, f x ∂μ - ∫ x, ψ x ∂ν| + |∫ x, f x ∂ν - ∫ x, ψ x ∂ν| := by
          rw [abs_sub_comm (∫ x, f x ∂ν)]
          exact abs_sub_le _ _ _
      _ ≤ ε * (μ.real univ + ν.real univ) := by rw [mul_add]; exact add_le_add h1 h2
  -- hence the integrals agree
  have hC : 0 ≤ μ.real univ + ν.real univ := add_nonneg measureReal_nonneg measureReal_nonneg
  refine eq_of_abs_sub_nonpos ?_
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have := key (δ / (μ.real univ + ν.real univ + 1)) (by positivity)
  calc |∫ x, f x ∂μ - ∫ x, f x ∂ν|
      ≤ δ / (μ.real univ + ν.real univ + 1) * (μ.real univ + ν.real univ) := this
    _ ≤ 0 + δ := by
        rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

end ClassicalAnalysis
