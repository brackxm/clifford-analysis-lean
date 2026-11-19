/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.SimplePoleCircleAverage
public import Mathlib.Analysis.Complex.MeanValue

/-!
# Iterated circle averages at a simple pole

Clifford-free. In proving the law `(−iy)^α (−iy)^β = (−iy)^{α+β}` through the singularities for
`m` even, [DSS92, III.5.2, pp. 354–355] meets, at `α = −m − l`, `β = −m − l'`, the iterated
average `(1/(2π)²) ∫₀^{2π} ∫₀^{2π} (−iy)^{α+β+εe^{iθ}+ηe^{iψ}} dθ dψ` with `ε ≠ η`, and shows it
equals the value of `(−iy)^{α+β}` at the pole, the constant Laurent coefficient (5.13), through
F. John's expression of iterated spherical means by spherical means. For a function with a simple
pole this is a residue computation: write `g(z) = K(z) + r/(z − c)` with `K` holomorphic.

* `circleAverage_sub_inv_of_mem_ball` — `(1/2π) ∫ (w + εe^{iθ} − c)⁻¹ dθ = 0` when `|c − w| < ε`.
* `circleAverage_dslope_add` — on a circle about `w` enclosing the pole, the average of `g` is
  `K(w)`: the polar part averages to `0`.
* `tendsto_sub_div_sub_iteratedCircleAverage` — **the iterated average is the constant Laurent
  coefficient**: for `0 < ε, η`, `ε ≠ η`, `ε + η < R`,
  `g(z) − r/(z − c) → (1/2π) ∫₀^{2π} (1/2π) ∫₀^{2π} g(c + ηe^{iψ} + εe^{iθ}) dθ dψ`.
  For `ε < η` the inner circles avoid the pole, and the inner average is `g` at the centre; for
  `ε > η` they enclose it, and the inner average is `K` at the centre; either way the outer average
  is the constant coefficient (`tendsto_sub_div_sub_circleAverage`, the mean value property).

## Deviations from the source

The source reduces the iterated average to single spherical means with a weight of total mass `1`
(F. John, [45]); here, the pole being simple, the residue computation above replaces it, and both
orders `ε < η`, `ε > η` are treated, which the source covers by its choice `η < ε`.

See the reference key in `references.md`.
-/

@[expose] public section

open Set Filter Topology Metric Function Complex Real

namespace ClassicalAnalysis

/-- **The polar part averages to `0`** on a circle enclosing the pole:
`(1/2π) ∫₀^{2π} (w + εe^{iθ} − c)⁻¹ dθ = 0` when `|c − w| < ε`. -/
theorem circleAverage_sub_inv_of_mem_ball {c w : ℂ} {ε : ℝ} (hc : c ∈ ball w ε) (hcw : c ≠ w) :
    circleAverage (fun z => (z - c)⁻¹) w ε = 0 := by
  have hε : 0 < ε := dist_nonneg.trans_lt hc
  rw [circleAverage_eq_circleIntegral hε.ne']
  have hcs : c ∉ sphere w ε := fun h => (ne_of_lt (mem_ball.1 hc)) (mem_sphere.1 h)
  have hws : w ∉ sphere w ε := by simp [hε.ne]
  have hcong : EqOn (fun z => (z - w)⁻¹ • (z - c)⁻¹)
      (fun z => (w - c)⁻¹ • ((z - w)⁻¹ - (z - c)⁻¹)) (sphere w ε) := fun z hz => by
    have h1 : z - w ≠ 0 := sub_ne_zero.2 fun h => hws (h ▸ hz)
    have h2 : z - c ≠ 0 := sub_ne_zero.2 fun h => hcs (h ▸ hz)
    have h3 : w - c ≠ 0 := sub_ne_zero.2 hcw.symm
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [circleIntegral.integral_congr hε.le hcong, circleIntegral.integral_smul,
    circleIntegral.integral_sub (circleIntegrable_sub_inv_iff.2 (Or.inr (by
      rwa [abs_of_pos hε]))) (circleIntegrable_sub_inv_iff.2 (Or.inr (by rwa [abs_of_pos hε]))),
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hε),
    circleIntegral.integral_sub_inv_of_mem_ball hc]
  simp

variable {g : ℂ → ℂ} {c r : ℂ} {R : ℝ}

/-- On a circle about `w` enclosing the pole `c`, inside the disc of holomorphy, the average of
`g = K + r/(z − c)` is `K(w)`, `K = dslope H c` with `H(z) = (z − c) g(z)`, `H(c) = r`. -/
theorem circleAverage_dslope_add (hg : DifferentiableOn ℂ g (ball c R \ {c}))
    (hr : Tendsto (fun z => (z - c) * g z) (𝓝[≠] c) (𝓝 r)) {w : ℂ} {ε : ℝ}
    (hc : c ∈ ball w ε) (hcw : c ≠ w) (hsub : closedBall w ε ⊆ ball c R) :
    circleAverage g w ε = dslope (update (fun z => (z - c) * g z) c r) c w := by
  have hε : 0 < ε := dist_nonneg.trans_lt hc
  have hR : 0 < R := dist_nonneg.trans_lt (hsub (mem_closedBall_self hε.le))
  set H := update (fun z => (z - c) * g z) c r
  have hK : DifferentiableOn ℂ (dslope H c) (ball c R) :=
    (differentiableOn_dslope (ball_mem_nhds c hR)).2 (differentiableOn_update_sub_mul hg hr hR)
  have hcs : c ∉ sphere w ε := fun h => (ne_of_lt (mem_ball.1 hc)) (mem_sphere.1 h)
  have hcong : EqOn g (fun z => dslope H c z + r • (z - c)⁻¹) (sphere w ε) := fun z hz => by
    have hzc : z ≠ c := fun h => hcs (h ▸ hz)
    have h1 : z - c ≠ 0 := sub_ne_zero.2 hzc
    simp only [dslope_of_ne _ hzc, slope_def_field, H, update_self, update_of_ne hzc,
      smul_eq_mul]
    field_simp
    ring
  have hKw : circleAverage (dslope H c) w ε = dslope H c w := by
    have h := (hK.mono hsub).diffContOnCl_ball (subset_refl _)
    rw [← abs_of_pos hε] at h
    exact h.circleAverage
  rw [← abs_of_pos hε] at hcong
  rw [circleAverage_congr_sphere hcong, circleAverage_fun_add, circleAverage_fun_smul,
    hKw, circleAverage_sub_inv_of_mem_ball hc hcw, smul_zero, add_zero]
  · exact ((hK.mono hsub).continuousOn.mono sphere_subset_closedBall).circleIntegrable hε.le
  · refine ContinuousOn.circleIntegrable hε.le (ContinuousOn.fun_smul continuousOn_const ?_)
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz h => hcs ?_
    have hzc : z = c := sub_eq_zero.1 h
    exact hzc ▸ hz

/-- **The iterated circle average at a simple pole is the constant Laurent coefficient**: if `g`
is holomorphic on `0 < |z − c| < R` and `(z − c) g(z) → r`, then for `0 < ε, η`, `ε ≠ η`,
`ε + η < R`, `g(z) − r/(z − c)` tends to the iterated average
`(1/2π) ∫₀^{2π} (1/2π) ∫₀^{2π} g(c + ηe^{iψ} + εe^{iθ}) dθ dψ`. -/
theorem tendsto_sub_div_sub_iteratedCircleAverage (hg : DifferentiableOn ℂ g (ball c R \ {c}))
    (hr : Tendsto (fun z => (z - c) * g z) (𝓝[≠] c) (𝓝 r)) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hne : ε ≠ η) (hR : ε + η < R) :
    Tendsto (fun z => g z - r / (z - c)) (𝓝[≠] c)
      (𝓝 (circleAverage (fun w => circleAverage g w ε) c η)) := by
  have hsub : ∀ w ∈ sphere c η, closedBall w ε ⊆ ball c R := fun w hw z hz => by
    rw [mem_ball]
    rw [mem_closedBall] at hz
    rw [mem_sphere] at hw
    linarith [dist_triangle z w c]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- the inner circles avoid the pole
    have hin : EqOn (fun w => circleAverage g w ε) g (sphere c |η|) := fun w hw => by
      rw [abs_of_pos hη] at hw
      have hcb : c ∉ closedBall w ε := fun h => by
        rw [mem_closedBall, dist_comm, mem_sphere.1 hw] at h
        linarith
      have hd : DifferentiableOn ℂ g (closedBall w ε) := hg.mono fun z hz =>
        ⟨hsub w hw hz, fun h => hcb ((mem_singleton_iff.1 h) ▸ hz)⟩
      have h := hd.diffContOnCl_ball (subset_refl _)
      rw [← abs_of_pos hε] at h
      exact h.circleAverage
    rw [circleAverage_congr_sphere hin]
    exact tendsto_sub_div_sub_circleAverage hg hr hη (by linarith)
  · -- the inner circles enclose the pole
    have hR0 : 0 < R := by linarith
    set H := update (fun z => (z - c) * g z) c r
    have hK : DifferentiableOn ℂ (dslope H c) (ball c R) :=
      (differentiableOn_dslope (ball_mem_nhds c hR0)).2 (differentiableOn_update_sub_mul hg hr hR0)
    have hin : EqOn (fun w => circleAverage g w ε) (dslope H c) (sphere c |η|) := fun w hw => by
      rw [abs_of_pos hη] at hw
      have hc : c ∈ ball w ε := by
        rw [mem_ball, dist_comm, mem_sphere.1 hw]
        exact hgt
      have hcw : c ≠ w := fun h => by
        rw [h, mem_sphere, dist_self] at hw
        exact hη.ne hw
      exact circleAverage_dslope_add hg hr hc hcw (hsub w hw)
    have hKc : circleAverage (dslope H c) c η = dslope H c c := by
      have h := (hK.mono (closedBall_subset_ball (by linarith : η < R))).diffContOnCl_ball
        (subset_refl _)
      rw [← abs_of_pos hη] at h
      exact h.circleAverage
    rw [circleAverage_congr_sphere hin, hKc]
    have hcont : ContinuousAt (dslope H c) c :=
      (hK.differentiableAt (ball_mem_nhds c hR0)).continuousAt
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h1 : z - c ≠ 0 := sub_ne_zero.2 hz
    simp only [dslope_of_ne _ hz, slope_def_field, H, update_self, update_of_ne hz]
    field_simp

end ClassicalAnalysis
