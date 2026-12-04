/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PlaneWaveNegativeLower

/-!
# The boundary values of the generalized power plane-wave integrals

[DSS92, III.4.3, p. 341]: `C^±_α(Pₖ)` and `S^±_α(Pₖ)` "admit distributional boundary values for
`x₀ → 0+` (resp. `x₀ → 0−`)", and they are determined by these limits. For `n ≥ 2`, real
`α > −1`, `Pₖ` homogeneous monogenic and `x ≠ 0`, pointwise:

* `tendsto_planeWaveIntegral_cpow_nhdsGT` — as `x₀ → 0+`, `∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ dσ` tends to
  its value at `(0, x)`, the integral of the upper boundary values `|s|^α e^{iπα}` (`s < 0`);
* `tendsto_planeWaveIntegral_cpow_nhdsLT` — as `x₀ → 0−`, to the integral of the lower boundary
  values `|s|^α e^{−iπα}` (`lowerPow`) at `(0, x)`.

For `α > 0` the clamped integrands are continuous (`continuous_cpow_upperClamp`,
`continuous_lowerPow`); for `−1 < α ≤ 0` the continuity up to `x₀ = 0` off the axis is dominated
convergence of the one-variable Funk–Hecke constants (`GeneralizedPower/PlaneWaveNegative.lean`,
`GeneralizedPower/PlaneWaveNegativeLower.lean`). The limits are pointwise, not distributional; the
weight `ω Pₖ` is not stated separately.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

theorem ckUpperClamp_of_nonneg {p : ℝ × EuclideanPoint n} (hp : 0 ≤ p.1) : ckUpperClamp p = p := by
  simp [ckUpperClamp, max_eq_left hp]

/-- **The plane-wave integrals of `z^α` take their values on `x₀ = 0` as boundary values from
above** [DSS92, III.4.3, p. 341], `n ≥ 2`, `α > −1`: off the axis,
`C_α(Pₖ)(x₀, x) → C_α(Pₖ)(0, x)` as `x₀ → 0+`. -/
theorem tendsto_planeWaveIntegral_cpow_nhdsGT (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {x : EuclideanPoint n}
    (hx : x ≠ 0) :
    Tendsto (fun t : ℝ => ckCoordinates
        (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M)) (t, x))
      (𝓝[>] 0)
      (𝓝 (ckCoordinates (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
        (0, x))) := by
  set F : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n := fun p => ckCoordinates
    (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M)) (ckUpperClamp p)
  have hF : ContinuousWithinAt F {p | p.2 ≠ 0} (0, x) := by
    rcases le_or_gt α 0 with hα0 | hα0
    · have h := continuousOn_planeWaveIntegral_cmul_cpow_upperClamp hn hα hα0 1 hM
      simp only [one_mul] at h
      exact h _ hx
    · have h := continuous_planeWaveIntegral (n := n) (continuous_cpow_upperClamp
        (α := (α : ℂ)) (by simpa using hα0)) (sphereRestrictCoord n M)
      have h' : F = fun p => ckCoordinates (planeWaveIntegral n (fun z => upperClamp z ^ (α : ℂ))
          (sphereRestrictCoord n M)) p := by
        funext p; simp only [F, ckCoordinates, planeWaveIntegral_cpow_upperClamp]
      rw [h']
      exact h.continuousWithinAt
  have hpath : Tendsto (fun t : ℝ => ((t, x) : ℝ × EuclideanPoint n)) (𝓝[>] 0)
      (𝓝[{p | p.2 ≠ 0}] ((0 : ℝ), x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.prodMk_left x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Eventually.of_forall fun _ => hx)
  have h := hF.tendsto.comp hpath
  have h0 : F ((0 : ℝ), x) = ckCoordinates
      (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M)) (0, x) := by
    simp only [F, ckUpperClamp_of_nonneg (p := ((0 : ℝ), x)) le_rfl]
  rw [h0] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp, F, ckUpperClamp_of_nonneg (p := (t, x)) (le_of_lt ht)]

theorem ckLowerClamp_of_nonpos {p : ℝ × EuclideanPoint n} (hp : p.1 ≤ 0) : ckLowerClamp p = p := by
  simp [ckLowerClamp, min_eq_left hp]

/-- **The plane-wave integrals of `z^α` from below** [DSS92, III.4.3, p. 341], `n ≥ 2`, `α > −1`:
off the axis, `C_α(Pₖ)(x₀, x)` tends as `x₀ → 0−` to the integral of the lower boundary values
`lowerPow α` of the principal power at `(0, x)`, `|s|^α e^{−iπα}` for `s < 0`. -/
theorem tendsto_planeWaveIntegral_cpow_nhdsLT (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {x : EuclideanPoint n}
    (hx : x ≠ 0) :
    Tendsto (fun t : ℝ => ckCoordinates
        (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M)) (t, x))
      (𝓝[<] 0)
      (𝓝 (ckCoordinates (planeWaveIntegral n (lowerPow α) (sphereRestrictCoord n M)) (0, x))) := by
  set F : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n := fun p => ckCoordinates
    (planeWaveIntegral n (lowerPow α) (sphereRestrictCoord n M)) (ckLowerClamp p)
  have hF : ContinuousWithinAt F {p | p.2 ≠ 0} (0, x) := by
    rcases le_or_gt α 0 with hα0 | hα0
    · have h := continuousOn_planeWaveIntegral_cmul_lowerPow_lowerClamp hn hα hα0 1 hM
      simp only [one_mul] at h
      exact h _ hx
    · exact ((continuous_planeWaveIntegral (n := n) (continuous_lowerPow
        (α := (α : ℂ)) (by simpa using hα0)) (sphereRestrictCoord n M)).comp
        continuous_ckLowerClamp).continuousWithinAt
  have hpath : Tendsto (fun t : ℝ => ((t, x) : ℝ × EuclideanPoint n)) (𝓝[<] 0)
      (𝓝[{p | p.2 ≠ 0}] ((0 : ℝ), x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.prodMk_left x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Eventually.of_forall fun _ => hx)
  have h := hF.tendsto.comp hpath
  have h0 : F ((0 : ℝ), x) = ckCoordinates
      (planeWaveIntegral n (lowerPow α) (sphereRestrictCoord n M)) (0, x) := by
    simp only [F, ckLowerClamp_of_nonpos (p := ((0 : ℝ), x)) le_rfl]
  rw [h0] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp, F, ckLowerClamp_of_nonpos (p := (t, x)) (le_of_lt ht), ckCoordinates,
    planeWaveIntegral_lowerPow_of_neg α _ (show (t, x).1 < 0 from ht)]

end CliffordAnalysis
