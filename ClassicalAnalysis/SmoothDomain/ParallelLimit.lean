/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SmoothDomain.ParallelDomain

/-!
# Integrals over the parallel surfaces of a smooth domain: the passage to the limit

For a smooth domain `Ω = {ρ < 0}` (`ClassicalAnalysis.SmoothDomain`) with the parallel domains `Ω_s`
of `SmoothDomain.parallelDomain` (`Φ_s = id − sN`): for `G(y, v)` continuous on `A × E` and bounded on
`A ×` the closed unit ball, with `∂Ω ⊆ A` and `Φ_s(∂Ω) ⊆ A` along a filter `l → 0`,
`∫_{∂Ω_s} G(y, ν_s(y)) dσ_s(y) → ∫_{∂Ω} G(ζ, ν(ζ)) dσ(ζ)` (`tendsto_integral_parallelDomain`):
the integrals are transported to `∂Ω` (`integral_parallelDomain_surfaceMeasure`) and the limit is
dominated convergence, the Jacobians bounded and tending to `1`, the normals tending to `ν`. The
integrand may depend on the point through a function continuous only up to `∂Ω` from one side,
which is what the Cauchy formula for functions continuous up to the boundary needs.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Metric

namespace ClassicalAnalysis.SmoothDomain

variable {m : ℕ} (D : SmoothDomain m)

/-- **Passage to the limit over the parallel surfaces**: for `G` continuous on `A ×ˢ univ` and
bounded by `C` on `A ×` the closed unit ball, `∂Ω ⊆ A`, `Φ_s(∂Ω) ⊆ A` eventually along `l → 0`, and
`y ↦ G(y, ν_s(y))` continuous on an open neighbourhood of `∂Ω_s`,
`∫_{∂Ω_s} G(y, ν_s(y)) dσ_s(y) → ∫_{∂Ω} G(ζ, ν(ζ)) dσ(ζ)`. -/
theorem tendsto_integral_parallelDomain {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → V}
    {A : Set (EuclideanSpace ℝ (Fin m))}
    (hG : ContinuousOn (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) => G p.1 p.2)
      (A ×ˢ univ))
    {C : ℝ} (hGb : ∀ y ∈ A, ∀ v : EuclideanSpace ℝ (Fin m), ‖v‖ ≤ 1 → ‖G y v‖ ≤ C)
    (hbA : D.boundary ⊆ A) {l : Filter ℝ} [l.IsCountablyGenerated] (hl : Tendsto id l (𝓝 0))
    (hA : ∀ᶠ s in l, ∀ ζ ∈ D.boundary, D.parallelMap s ζ ∈ A)
    (hU : ∀ᶠ s in l, ∃ U, IsOpen U ∧ (D.parallelDomain s).boundary ⊆ U ∧
      ContinuousOn (fun y => G y ((D.parallelDomain s).normal y)) U) :
    Tendsto (fun s => ∫ y, G y ((D.parallelDomain s).normal y) ∂(D.parallelDomain s).surfaceMeasure)
      l (𝓝 (∫ ζ, G ζ (D.normal ζ) ∂D.surfaceMeasure)) := by
  obtain ⟨CJ, hCJ0, hCJ⟩ := D.exists_abs_parallelJacobian_le
  have hsmall : ∀ᶠ s : ℝ in l, |s| ≤ 1 ∧ |s| * (D.collarLip : ℝ) ≤ 1 / 2 := by
    have h1 : ∀ᶠ s in l, |s| < min 1 (1 / (2 * ((D.collarLip : ℝ) + 1))) :=
      hl.abs.eventually (gt_mem_nhds (by rw [abs_zero]; positivity))
    filter_upwards [h1] with s hs
    have ha : |s| < 1 := hs.trans_le (min_le_left _ _)
    have hb : |s| < 1 / (2 * ((D.collarLip : ℝ) + 1)) := hs.trans_le (min_le_right _ _)
    refine ⟨ha.le, ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hb
    nlinarith [abs_nonneg s, D.collarLip.2]
  have hrep : ∀ᶠ s in l,
      ∫ y, G y ((D.parallelDomain s).normal y) ∂(D.parallelDomain s).surfaceMeasure =
        ∫ ζ, D.parallelJacobian s ζ •
          G (D.parallelMap s ζ) ((D.parallelDomain s).normal (D.parallelMap s ζ))
          ∂D.surfaceMeasure := by
    filter_upwards [hsmall, hU] with s hs hUs
    obtain ⟨U, hUo, hbU, hc⟩ := hUs
    exact D.integral_parallelDomain_surfaceMeasure (by linarith [hs.2]) hUo hbU hc
  refine Tendsto.congr' (EventuallyEq.symm hrep) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => CJ * C) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [hsmall, hU] with s hs hUs
    obtain ⟨U, hUo, hbU, hc⟩ := hUs
    have hs' : |s| * D.collarLip < 1 := by linarith [hs.2]
    refine D.aestronglyMeasurable_of_continuousOn ?_
    have hcont : Continuous (D.parallelMap s) := (D.contDiff_parallelMap _).continuous
    have h0 : ContinuousOn (D.parallelJacobian s) D.boundary :=
      (D.continuousOn_parallelJacobian hs').mono fun ζ hζ => D.gradient_ne_zero ζ hζ
    have h1 : ContinuousOn (fun ζ => G (D.parallelMap s ζ)
        ((D.parallelDomain s).normal (D.parallelMap s ζ))) D.boundary :=
      hc.comp hcont.continuousOn fun ζ hζ =>
        hbU (by rw [D.parallelDomain_boundary hs']; exact ⟨ζ, hζ, rfl⟩)
    exact h0.smul h1
  · filter_upwards [hsmall, hA] with s hs hAs
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hCJ s hs.1 hs.2 ζ)
      (hGb _ (hAs ζ hζ) _ ((D.parallelDomain s).norm_normal_le _)) (norm_nonneg _) hCJ0
  · filter_upwards [D.ae_mem_boundary] with ζ hζ
    have hgζ : gradient D.ρ ζ ≠ 0 := D.gradient_ne_zero ζ hζ
    have hΦ : Tendsto (fun s => D.parallelMap s ζ) l (𝓝 ζ) := by
      have hc : Continuous fun s : ℝ => ζ - s • D.collarField ζ := by fun_prop
      have := (hc.tendsto 0).comp hl
      simp only [zero_smul, sub_zero] at this
      exact this
    have hJ := (D.tendsto_parallelJacobian hgζ).comp hl
    have hw := (D.tendsto_gradient_parallelDomain ζ).comp hl
    have hν : Tendsto (fun s => (D.parallelDomain s).normal (D.parallelMap s ζ)) l
        (𝓝 (D.normal ζ)) :=
      (hw.norm.inv₀ (norm_ne_zero_iff.2 hgζ)).smul hw
    have hG' : Tendsto (fun s => G (D.parallelMap s ζ)
        ((D.parallelDomain s).normal (D.parallelMap s ζ))) l (𝓝 (G ζ (D.normal ζ))) := by
      have hcw := hG (ζ, D.normal ζ) ⟨hbA hζ, mem_univ _⟩
      refine hcw.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hΦ.prodMk_nhds hν, ?_⟩)
      filter_upwards [hA] with s hs using ⟨hs ζ hζ, mem_univ _⟩
    have := hJ.smul hG'
    rwa [one_smul] at this

end ClassicalAnalysis.SmoothDomain
