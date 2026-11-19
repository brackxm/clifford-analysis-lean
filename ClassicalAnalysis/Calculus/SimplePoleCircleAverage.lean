/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# The constant Laurent coefficient at a simple pole is a circle average

Clifford-free. [DSS92, III.5.2, (5.13), p. 353] gives `(−iy)^α` a value at its poles
`α₀ = −m − l` by the coefficient `c₀` of `(α − α₀)⁰` in its Laurent series, and computes it as
the circle average `(1/2π) ∫₀^{2π} (−iy)^{α₀ + εe^{iθ}} dθ`. For a function `g` holomorphic on a
punctured disc about `c` with `(z − c) g(z) → r`, the function `H(z) = (z − c) g(z)`, `H(c) = r`,
is holomorphic on the disc (removable singularity), `g(z) − r/(z − c)` is its difference quotient
at `c`, and Cauchy's formula for `H'(c)` is the circle average of `g`.

* `differentiableOn_update_sub_mul` — `H` is holomorphic on the disc.
* `tendsto_sub_div_sub_circleAverage` — **the constant term is the circle average**: for every
  radius `0 < ε < R`, `g(z) − r/(z − c) → (1/2π) ∫₀^{2π} g(c + εe^{iθ}) dθ` as `z → c`; in
  particular the average does not depend on `ε`.

## Deviations from the source

The source names the coefficient `c₀` of the Laurent series; here it is the limit of
`g(z) − r/(z − c)`, which is that coefficient for a simple pole, the only poles of (5.13).

See the reference key in `references.md`.
-/

@[expose] public section

open Set Filter Topology Metric Function Complex

namespace ClassicalAnalysis

variable {g : ℂ → ℂ} {c r : ℂ} {R : ℝ}

/-- `H(z) = (z − c) g(z)`, `H(c) = r`, is holomorphic on the disc when `g` is holomorphic on the
punctured disc and `(z − c) g(z) → r`. -/
theorem differentiableOn_update_sub_mul (hg : DifferentiableOn ℂ g (ball c R \ {c}))
    (hr : Tendsto (fun z => (z - c) * g z) (𝓝[≠] c) (𝓝 r)) (hR : 0 < R) :
    DifferentiableOn ℂ (update (fun z => (z - c) * g z) c r) (ball c R) := by
  rw [← differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds c hR)]
  refine ⟨?_, continuousAt_update_same.2 hr⟩
  refine ((differentiableOn_id.sub_const c).mul hg).congr fun z hz => ?_
  exact update_of_ne hz.2 _ _

/-- **The constant Laurent coefficient at a simple pole is the circle average**: if `g` is
holomorphic on the punctured disc `0 < |z − c| < R` and `(z − c) g(z) → r`, then for every
`0 < ε < R`, `g(z) − r/(z − c) → (1/2π) ∫₀^{2π} g(c + εe^{iθ}) dθ` as `z → c`. -/
theorem tendsto_sub_div_sub_circleAverage (hg : DifferentiableOn ℂ g (ball c R \ {c}))
    (hr : Tendsto (fun z => (z - c) * g z) (𝓝[≠] c) (𝓝 r)) {ε : ℝ} (hε : 0 < ε)
    (hεR : ε < R) :
    Tendsto (fun z => g z - r / (z - c)) (𝓝[≠] c) (𝓝 (Real.circleAverage g c ε)) := by
  set H := update (fun z => (z - c) * g z) c r with hHdef
  have hH := differentiableOn_update_sub_mul hg hr (hε.trans hεR)
  have hd : DifferentiableAt ℂ H c := hH.differentiableAt (ball_mem_nhds c (hε.trans hεR))
  have hslope := hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt
  have hcauchy := two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    isOpen_ball (closedBall_subset_ball hεR) hH (mem_ball_self hε)
  have heq : (∮ z in C(c, ε), ((z - c) ^ 2)⁻¹ • H z) = ∮ z in C(c, ε), (z - c)⁻¹ • g z := by
    refine circleIntegral.integral_congr hε.le fun z hz => ?_
    have hzc : z - c ≠ 0 := by
      intro h
      rw [mem_sphere, dist_eq, h, norm_zero] at hz
      exact hε.ne hz
    simp only [hHdef, update_of_ne (sub_ne_zero.1 hzc), smul_eq_mul]
    field_simp
  rw [Real.circleAverage_eq_circleIntegral hε.ne', ← heq, hcauchy]
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzc : z - c ≠ 0 := sub_ne_zero.2 hz
  simp only [slope_def_field, hHdef, update_self, update_of_ne hz]
  field_simp

end ClassicalAnalysis
