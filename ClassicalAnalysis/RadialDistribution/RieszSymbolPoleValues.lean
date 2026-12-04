/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.RieszSymbolPoles
public import ClassicalAnalysis.Calculus.SimplePoleCircleAverage

/-!
# The values of `(−iy)^α` at its poles

[DSS92, III.5.2, (5.13), p. 353]: at a pole `α₀ = −m − l` the source puts
`(−iy)^{α₀} = c₀`, the coefficient of `(α − α₀)⁰` in the Laurent series of `(−iy)^α`, and computes
it as the circle average `(1/2π) ∫₀^{2π} (−iy)^{α₀ + εe^{iθ}} dθ` for small `ε`. Here, paired with a
test function, every pole of `⟨ρ^α, φ⟩` is simple, so the constant Laurent coefficient is the limit
of `⟨ρ^α, φ⟩ − Res/(α − α₀)`, and it equals the circle average on every circle of radius
`0 < ε < 1` (`tendsto_sub_div_sub_circleAverage`); the same holds for both parts of
`(−iy)^α = F(α) ρ^α + G(α) (−iy) ρ^{α−1}`.

* `differentiableOn_radialPowerCont_ball` — `⟨ρ^α, φ⟩` is holomorphic on the punctured disc of
  radius `1` about each pole `−m − l`, `l < N`.
* `tendsto_sub_mul_rieszF_mul_radialPowerCont`,
  `tendsto_sub_mul_rieszG_mul_radialPowerCont_sub_one` — the residues of the two parts at their
  poles `−m − l` and `1 − m − l`.
* `tendsto_radialPowerCont_sub_div_circleAverage` — **(5.13) for `ρ^α`**:
  `⟨ρ^α, φ⟩ − Res/(α + m + l) → (1/2π) ∫₀^{2π} ⟨ρ^{α₀ + εe^{iθ}}, φ⟩ dθ`, `Res = M^{(l)}(0)/l!`.
* `tendsto_rieszF_mul_radialPowerCont_sub_div_circleAverage` — the same for the scalar part
  `F(α) ⟨ρ^α, φ⟩`, with residue `F(α₀) M^{(l)}(0)/l!`.
* `tendsto_rieszG_mul_radialPowerCont_sub_one_sub_div_circleAverage` — the same for the vector
  part `G(α) ⟨ρ^{α−1}, ψ⟩` at `α₀ = 1 − m − l`, with residue `G(α₀) M_ψ^{(l)}(0)/l!`, for every
  test function `ψ`, in particular the coefficients `y_k φ`.

## Deviations from the source

The source defines the value at the pole as a distribution; here it is the constant Laurent
coefficient of each part paired with one test function, and the circle average is shown to equal
it for every radius below `1`, the distance to the next pole. The source's further use of these
values, the law (5.5) through the singularities, is `ClassicalAnalysis/RadialDistribution/RieszSymbolCompositionPoles.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace ClassicalAnalysis

variable {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hφ hcs

/-- `⟨ρ^α, φ⟩` is holomorphic on the punctured disc of radius `1` about the pole `−m − l`. -/
theorem differentiableOn_radialPowerCont_ball {N l : ℕ} (hl : l < N) :
    DifferentiableOn ℂ (radialPowerCont m φ N)
      (ball (-((m : ℂ) + l)) 1 \ {-((m : ℂ) + l)}) := by
  rintro α ⟨hα, hne⟩
  rw [mem_ball, dist_eq_norm] at hα
  set d := α - -((m : ℂ) + l) with hd
  have hdα : α = -((m : ℂ) + l) + d := by rw [hd]; ring
  have hd0 : d ≠ 0 := fun h => hne (by rw [hdα, h, add_zero]; rfl)
  refine (differentiableAt_radialPowerCont hφ hcs N ?_ ?_).differentiableWithinAt
  · have hre : |d.re| < 1 := (Complex.abs_re_le_norm d).trans_lt hα
    rw [hdα]
    simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re]
    have : (l : ℝ) + 1 ≤ N := by exact_mod_cast hl
    linarith [(abs_lt.1 hre).1]
  · intro k _ h
    have hdk : d = ((l : ℤ) - k : ℤ) := by
      rw [hdα] at h
      push_cast
      linear_combination h
    by_cases hkl : (l : ℤ) - k = 0
    · exact hd0 (by rw [hdk, hkl]; simp)
    · have h1 : (1 : ℝ) ≤ ‖(((l : ℤ) - k : ℤ) : ℂ)‖ := by
        rw [Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs hkl
      rw [← hdk] at h1
      exact absurd hα (not_lt.2 h1)

omit hφ hcs in
/-- `α ↦ α − 1` maps a punctured neighbourhood of `1 − m − l` into one of `−m − l`. -/
theorem tendsto_sub_one_nhdsNE_one_sub (m l : ℕ) :
    Tendsto (fun α : ℂ => α - 1) (𝓝[≠] (1 - ((m : ℂ) + l))) (𝓝[≠] (-((m : ℂ) + l))) := by
  have hc : ContinuousWithinAt (fun α : ℂ => α - 1) {1 - ((m : ℂ) + l)}ᶜ
      (1 - ((m : ℂ) + l)) := (continuous_id.sub continuous_const).continuousWithinAt
  have h1 := hc.tendsto_nhdsWithin (t := {-((m : ℂ) + l)}ᶜ) fun α hα h' => hα (by
    rw [Set.mem_singleton_iff] at h' ⊢
    linear_combination h')
  rwa [show 1 - ((m : ℂ) + l) - 1 = -((m : ℂ) + l) by ring] at h1

/-- The residue of the scalar part at `α₀ = −m − l`:
`(α − α₀) F(α) ⟨ρ^α, φ⟩ → F(α₀) M^{(l)}(0)/l!`. -/
theorem tendsto_sub_mul_rieszF_mul_radialPowerCont (a b : ℤ) {N l : ℕ} (hl : l < N) :
    Tendsto (fun α => (α - -((m : ℂ) + l)) * (rieszF a b α * radialPowerCont m φ N α))
      (𝓝[≠] (-((m : ℂ) + l))) (𝓝 (rieszF a b (-((m : ℂ) + l)) *
        halfLineTaylorCoeff (fun r => (sphereIntegralRadial m φ r : ℂ)) l)) :=
  ((((differentiable_rieszF a b).continuous.tendsto _).mono_left nhdsWithin_le_nhds).mul
    (tendsto_mul_radialPowerCont hφ hcs hl)).congr fun α => by ring

/-- The residue of the vector part at `α₀ = 1 − m − l`:
`(α − α₀) G(α) ⟨ρ^{α−1}, φ⟩ → G(α₀) M^{(l)}(0)/l!`. -/
theorem tendsto_sub_mul_rieszG_mul_radialPowerCont_sub_one (a b : ℤ) {N l : ℕ} (hl : l < N) :
    Tendsto (fun α => (α - (1 - ((m : ℂ) + l))) *
      (rieszG a b α * radialPowerCont m φ N (α - 1))) (𝓝[≠] (1 - ((m : ℂ) + l)))
      (𝓝 (rieszG a b (1 - ((m : ℂ) + l)) *
        halfLineTaylorCoeff (fun r => (sphereIntegralRadial m φ r : ℂ)) l)) :=
  ((((differentiable_rieszG a b).continuous.tendsto _).mono_left nhdsWithin_le_nhds).mul
    ((tendsto_mul_radialPowerCont hφ hcs hl).comp (tendsto_sub_one_nhdsNE_one_sub m l))).congr
    fun α => by simp only [Function.comp_apply]; ring

/-- `⟨ρ^{α−1}, φ⟩` is holomorphic on the punctured disc of radius `1` about `1 − m − l`. -/
theorem differentiableOn_radialPowerCont_sub_one_ball {N l : ℕ} (hl : l < N) :
    DifferentiableOn ℂ (fun α : ℂ => radialPowerCont m φ N (α - 1))
      (ball (1 - ((m : ℂ) + l)) 1 \ {1 - ((m : ℂ) + l)}) := by
  refine (differentiableOn_radialPowerCont_ball hφ hcs hl).comp
    (differentiableOn_id.sub_const 1) fun α ⟨hα, hne⟩ => ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm] at hα ⊢
    convert hα using 2
    ring
  · intro h
    apply hne
    rw [Set.mem_singleton_iff] at h ⊢
    linear_combination h

/-- **(5.13) for `ρ^α`** ([DSS92, III.5.2, (5.13), p. 353]): at the pole `α₀ = −m − l`, `l < N`,
for every `0 < ε < 1`, `⟨ρ^α, φ⟩ − Res/(α + m + l) → (1/2π) ∫₀^{2π} ⟨ρ^{α₀ + εe^{iθ}}, φ⟩ dθ`:
the constant Laurent coefficient is the circle average. -/
theorem tendsto_radialPowerCont_sub_div_circleAverage {N l : ℕ} (hl : l < N) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun α : ℂ => radialPowerCont m φ N α -
        halfLineTaylorCoeff (fun r => (sphereIntegralRadial m φ r : ℂ)) l / (α + m + l))
      (𝓝[≠] (-((m : ℂ) + l)))
      (𝓝 (Real.circleAverage (radialPowerCont m φ N) (-((m : ℂ) + l)) ε)) := by
  have hr := (tendsto_mul_radialPowerCont hφ hcs hl).congr fun α => by
    rw [show α + m + l = α - -((m : ℂ) + l) by ring]
  refine (tendsto_sub_div_sub_circleAverage (differentiableOn_radialPowerCont_ball hφ hcs hl)
    hr hε hε1).congr fun α => ?_
  rw [show α - -((m : ℂ) + l) = α + m + l by ring]

/-- **(5.13) for the scalar part** ([DSS92, III.5.2, (5.13), p. 353]): at `α₀ = −m − l`,
`F(α) ⟨ρ^α, φ⟩ − F(α₀) Res/(α + m + l)` tends to the circle average of `F(α) ⟨ρ^α, φ⟩` on every
circle of radius `0 < ε < 1`. -/
theorem tendsto_rieszF_mul_radialPowerCont_sub_div_circleAverage (a b : ℤ) {N l : ℕ}
    (hl : l < N) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun α : ℂ => rieszF a b α * radialPowerCont m φ N α -
        rieszF a b (-((m : ℂ) + l)) *
          halfLineTaylorCoeff (fun r => (sphereIntegralRadial m φ r : ℂ)) l / (α + m + l))
      (𝓝[≠] (-((m : ℂ) + l)))
      (𝓝 (Real.circleAverage (fun α => rieszF a b α * radialPowerCont m φ N α)
        (-((m : ℂ) + l)) ε)) := by
  have hd : DifferentiableOn ℂ (fun α => rieszF a b α * radialPowerCont m φ N α) _ :=
    (differentiable_rieszF a b).differentiableOn.mul
      (differentiableOn_radialPowerCont_ball hφ hcs hl)
  have hr := tendsto_sub_mul_rieszF_mul_radialPowerCont hφ hcs a b hl
  refine (tendsto_sub_div_sub_circleAverage hd hr hε hε1).congr fun α => ?_
  rw [show α - -((m : ℂ) + l) = α + m + l by ring]

/-- **(5.13) for the vector part** ([DSS92, III.5.2, (5.13), p. 353]): at `α₀ = 1 − m − l`,
`G(α) ⟨ρ^{α−1}, φ⟩ − G(α₀) Res/(α + m + l − 1)` tends to the circle average of
`G(α) ⟨ρ^{α−1}, φ⟩` on every circle of radius `0 < ε < 1`; with `φ = y_k ψ`, the coefficients of
`(−iy) ρ^{α−1}`. -/
theorem tendsto_rieszG_mul_radialPowerCont_sub_one_sub_div_circleAverage (a b : ℤ) {N l : ℕ}
    (hl : l < N) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun α : ℂ => rieszG a b α * radialPowerCont m φ N (α - 1) -
        rieszG a b (1 - ((m : ℂ) + l)) *
          halfLineTaylorCoeff (fun r => (sphereIntegralRadial m φ r : ℂ)) l / (α + m + l - 1))
      (𝓝[≠] (1 - ((m : ℂ) + l)))
      (𝓝 (Real.circleAverage (fun α => rieszG a b α * radialPowerCont m φ N (α - 1))
        (1 - ((m : ℂ) + l)) ε)) := by
  have hP := differentiableOn_radialPowerCont_sub_one_ball hφ hcs hl
  have hr := tendsto_sub_mul_rieszG_mul_radialPowerCont_sub_one hφ hcs a b hl
  refine (tendsto_sub_div_sub_circleAverage
    ((differentiable_rieszG a b).differentiableOn.mul hP) hr hε hε1).congr fun α => ?_
  rw [show α - (1 - ((m : ℂ) + l)) = α + m + l - 1 by ring]
  rfl

end ClassicalAnalysis
