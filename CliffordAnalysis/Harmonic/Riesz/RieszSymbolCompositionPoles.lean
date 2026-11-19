/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Riesz.RieszSymbolPoleValues
public import ClassicalAnalysis.Calculus.SimplePoleIteratedCircleAverage

/-!
# The law `(−iy)^α (−iy)^β = (−iy)^{α+β}` through the poles, `m` even

[DSS92, III.5.2, pp. 353–355]: for `m` even the source extends `(−iy)^α (−iy)^β` to the points
where `α`, `β` or `α + β` lies in `−m − ℕ` by circle averages in the singular exponents,
`I(−m − l, β) = (1/2π) ∫₀^{2π} (−iy)^{−m−l+εe^{iθ}+β} dθ` and
`I(−m − l, −m − l') = (1/(2π)²) ∫∫ (−iy)^{α+β+εe^{iθ}+ηe^{iψ}} dθ dψ`, `ε ≠ η`, and shows that each
equals `(−iy)^{α+β}`, given at a pole by (5.13). Paired with a test function, each part of
`(−iy)^γ` is a function of `γ` alone, and the three cases read:

* `circleAverage_rieszF_mul_radialPowerCont_of_regular` — **`α + β` regular**: the circle average
  of `F(γ) ⟨ρ^γ, φ⟩` about a point `γ` whose closed disc avoids the poles is its value at `γ`;
* **`α + β` a pole, `β` regular**: the circle average is the value (5.13), the constant Laurent
  coefficient (`tendsto_rieszF_mul_radialPowerCont_sub_div_circleAverage`);
* `tendsto_rieszF_mul_radialPowerCont_sub_div_iteratedCircleAverage`,
  `tendsto_rieszG_mul_radialPowerCont_sub_one_sub_div_iteratedCircleAverage` — **`α`, `β` both
  poles**: the iterated average about the pole `α + β` is again the constant Laurent coefficient,
  for the scalar part `F(γ) ⟨ρ^γ, φ⟩` and the vector part `G(γ) ⟨ρ^{γ−1}, ψ⟩`;
* `iteratedCircleAverage_rieszF_mul_radialPowerCont_eq`,
  `iteratedCircleAverage_rieszG_mul_radialPowerCont_sub_one_eq` — hence
  `I(−m − l, −m − l') = (−iy)^{α+β}`: the iterated average equals the single circle average
  defining the value at the pole.

## Deviations from the source

The source works with the distributions and F. John's iterated spherical means; here each part of
`(−iy)^γ` is paired with one test function, the iterated average at a simple pole is computed by
residues (`tendsto_sub_div_sub_iteratedCircleAverage`), and the radii satisfy `ε + η < 1`, the
distance to the next pole. That the circle averages define the product of the distributions
`(−iy)^α (−iy)^β` is the source's definition, not a theorem here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Real
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hφ hcs

/-- **`α + β` regular**: if the closed disc of radius `ε` about `γ` avoids the poles of
`⟨ρ^α, φ⟩` (`Re α > −m − N`, `α + m + k ≠ 0` for `k ≤ N`), the circle average of
`F(α) ⟨ρ^α, φ⟩` about `γ` is `F(γ) ⟨ρ^γ, φ⟩`. -/
theorem circleAverage_rieszF_mul_radialPowerCont_of_regular (a b : ℤ) (N : ℕ) {γ : ℂ} {ε : ℝ}
    (hγ : ∀ α ∈ closedBall γ |ε|, -(m : ℝ) - N < α.re ∧
      ∀ k ∈ Finset.range (N + 1), α + m + k ≠ 0) :
    circleAverage (fun α => rieszF a b α * radialPowerCont m φ N α) γ ε =
      rieszF a b γ * radialPowerCont m φ N γ := by
  have hd : DifferentiableOn ℂ (fun α => rieszF a b α * radialPowerCont m φ N α)
      (closedBall γ |ε|) := fun α hα =>
    ((differentiable_rieszF a b α).mul (differentiableAt_radialPowerCont hφ hcs N (hγ α hα).1
      (hγ α hα).2)).differentiableWithinAt
  exact (hd.diffContOnCl_ball (subset_refl _)).circleAverage

/-- **`α`, `β` both poles, the scalar part**: at the pole `γ₀ = −m − l`, `l < N`, for `0 < ε, η`,
`ε ≠ η`, `ε + η < 1`, `F(γ) ⟨ρ^γ, φ⟩ − F(γ₀) Res/(γ + m + l)` tends to the iterated average
`(1/2π) ∫ (1/2π) ∫ F ⟨ρ^·, φ⟩ (γ₀ + ηe^{iψ} + εe^{iθ}) dθ dψ`. -/
theorem tendsto_rieszF_mul_radialPowerCont_sub_div_iteratedCircleAverage (a b : ℤ) {N l : ℕ}
    (hl : l < N) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hne : ε ≠ η) (h1 : ε + η < 1) :
    Tendsto (fun α : ℂ => rieszF a b α * radialPowerCont m φ N α -
        rieszF a b (-((m : ℂ) + l)) *
          halfLineTaylorCoeff (fun r => (sphereIntegralRadial m φ r : ℂ)) l / (α + m + l))
      (𝓝[≠] (-((m : ℂ) + l)))
      (𝓝 (circleAverage (fun w => circleAverage
        (fun α => rieszF a b α * radialPowerCont m φ N α) w ε) (-((m : ℂ) + l)) η)) := by
  have hd : DifferentiableOn ℂ (fun α => rieszF a b α * radialPowerCont m φ N α) _ :=
    (differentiable_rieszF a b).differentiableOn.mul
      (differentiableOn_radialPowerCont_ball hφ hcs hl)
  have hr := tendsto_sub_mul_rieszF_mul_radialPowerCont hφ hcs a b hl
  refine (tendsto_sub_div_sub_iteratedCircleAverage hd hr hε hη hne h1).congr fun α => ?_
  rw [show α - -((m : ℂ) + l) = α + m + l by ring]

/-- **`I(−m − l, −m − l') = (−iy)^{α+β}`, the scalar part**: at the pole `γ₀ = −m − l`, the
iterated average of `F(γ) ⟨ρ^γ, φ⟩` (`ε ≠ η`, `ε + η < 1`) equals its circle average of any radius
`0 < δ < 1`, the value (5.13) at the pole. -/
theorem iteratedCircleAverage_rieszF_mul_radialPowerCont_eq (a b : ℤ) {N l : ℕ} (hl : l < N)
    {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hne : ε ≠ η) (h1 : ε + η < 1) (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    circleAverage (fun w => circleAverage
        (fun α => rieszF a b α * radialPowerCont m φ N α) w ε) (-((m : ℂ) + l)) η =
      circleAverage (fun α => rieszF a b α * radialPowerCont m φ N α) (-((m : ℂ) + l)) δ :=
  tendsto_nhds_unique
    (tendsto_rieszF_mul_radialPowerCont_sub_div_iteratedCircleAverage hφ hcs a b hl hε hη hne h1)
    (tendsto_rieszF_mul_radialPowerCont_sub_div_circleAverage hφ hcs a b hl hδ hδ1)

/-- **`α`, `β` both poles, the vector part**: at the pole `γ₀ = 1 − m − l` of
`G(γ) ⟨ρ^{γ−1}, φ⟩`, for `0 < ε, η`, `ε ≠ η`, `ε + η < 1`,
`G(γ) ⟨ρ^{γ−1}, φ⟩ − G(γ₀) Res/(γ + m + l − 1)` tends to the iterated average. -/
theorem tendsto_rieszG_mul_radialPowerCont_sub_one_sub_div_iteratedCircleAverage (a b : ℤ)
    {N l : ℕ} (hl : l < N) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (hne : ε ≠ η)
    (h1 : ε + η < 1) :
    Tendsto (fun α : ℂ => rieszG a b α * radialPowerCont m φ N (α - 1) -
        rieszG a b (1 - ((m : ℂ) + l)) *
          halfLineTaylorCoeff (fun r => (sphereIntegralRadial m φ r : ℂ)) l / (α + m + l - 1))
      (𝓝[≠] (1 - ((m : ℂ) + l)))
      (𝓝 (circleAverage (fun w => circleAverage
        (fun α => rieszG a b α * radialPowerCont m φ N (α - 1)) w ε) (1 - ((m : ℂ) + l)) η)) := by
  have hP := differentiableOn_radialPowerCont_sub_one_ball hφ hcs hl
  have hr := tendsto_sub_mul_rieszG_mul_radialPowerCont_sub_one hφ hcs a b hl
  refine (tendsto_sub_div_sub_iteratedCircleAverage
    ((differentiable_rieszG a b).differentiableOn.mul hP) hr hε hη hne h1).congr fun α => ?_
  rw [show α - (1 - ((m : ℂ) + l)) = α + m + l - 1 by ring]
  rfl

/-- **`I(−m − l, −m − l') = (−iy)^{α+β}`, the vector part**: at the pole `γ₀ = 1 − m − l`, the
iterated average of `G(γ) ⟨ρ^{γ−1}, φ⟩` (`ε ≠ η`, `ε + η < 1`) equals its circle average of any
radius `0 < δ < 1`, the value (5.13) at the pole. -/
theorem iteratedCircleAverage_rieszG_mul_radialPowerCont_sub_one_eq (a b : ℤ) {N l : ℕ}
    (hl : l < N) {ε η δ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hne : ε ≠ η) (h1 : ε + η < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    circleAverage (fun w => circleAverage
        (fun α => rieszG a b α * radialPowerCont m φ N (α - 1)) w ε) (1 - ((m : ℂ) + l)) η =
      circleAverage (fun α => rieszG a b α * radialPowerCont m φ N (α - 1))
        (1 - ((m : ℂ) + l)) δ :=
  tendsto_nhds_unique
    (tendsto_rieszG_mul_radialPowerCont_sub_one_sub_div_iteratedCircleAverage hφ hcs a b hl hε hη
      hne h1)
    (tendsto_rieszG_mul_radialPowerCont_sub_one_sub_div_circleAverage hφ hcs a b hl hδ hδ1)

end CliffordAnalysis
