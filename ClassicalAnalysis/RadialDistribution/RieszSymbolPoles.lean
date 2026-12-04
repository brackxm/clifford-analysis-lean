/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.RadialPowerResidues
public import ClassicalAnalysis.SpecialFunctions.RieszBranches

/-!
# The poles of `(−iy)^α` in odd dimension are removable

[DSS92, III.5.2, (5.9), pp. 350–351]: `(−iy)^α = F(α) ρ^α + G(α) (−iy) ρ^{α−1}` with
`F(α) = ½(1^α + (−1)^α)`, `G(α) = ½(1^α − (−1)^α)`. The distribution `ρ^α` has simple poles at
`α = −m − 2j` and removable singularities at `−m − 2j − 1`
(`ClassicalAnalysis/RadialDistribution/RadialPowerResidues.lean`); `F` vanishes at the odd integers and `G` at the even
ones (`rieszF_eq_zero_iff`, `rieszG_eq_zero_iff`). So for `m` odd every pole of `ρ^α` is an odd
integer, cancelled by the zero of `F`, and every pole of `ρ^{α−1}` an even integer, cancelled by
the zero of `G`: "for `m` odd, all singularities of the expression … may be removed".

* `differentiable_rieszF`, `differentiable_rieszG` — `F` and `G` are entire.
* `tendsto_mul_of_tendsto_sub_mul` — a simple pole times a holomorphic function vanishing there
  has a limit: `(α − α₀) g(α) → c` and `h(α₀) = 0` give `h(α) g(α) → h'(α₀) c`.
* `tendsto_rieszF_mul_radialPowerCont` — **the scalar part**: for `m` odd and `j` even, at the
  pole `α₀ = −m − j` of `⟨ρ^α, φ⟩`, `F(α) ⟨ρ^α, φ⟩ → F'(α₀) M^{(j)}(0)/j!`.
* `tendsto_rieszG_mul_radialPowerCont` — **the vector part**: for `m` odd and `j` even, at the
  pole `α₀ = 1 − m − j` of `⟨ρ^{α−1}, ψ⟩`, `G(α) ⟨ρ^{α−1}, ψ⟩ → G'(α₀) M_ψ^{(j)}(0)/j!`, for every
  test function `ψ`, in particular `ψ = y_k φ`, the coefficients of `(−iy) ρ^{α−1}`.

## Deviations from the source

The branches are one integer `l` for both `1^α` and `(−1)^α`, as in `rieszF_eq_zero_iff`; the
distributions are paired with one test function at a time, and the removability is stated as the
existence of the limit at each pole of `ρ^α`, the remaining singularities of `ρ^α` being removable
already (`tendsto_mul_radialPowerCont_of_odd`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ContDiff

namespace ClassicalAnalysis

theorem differentiable_rieszF (a b : ℤ) : Differentiable ℂ (rieszF a b) := by
  unfold rieszF branchOnePow branchNegOnePow
  fun_prop

theorem differentiable_rieszG (a b : ℤ) : Differentiable ℂ (rieszG a b) := by
  unfold rieszG branchOnePow branchNegOnePow
  fun_prop

/-- **A simple pole times a zero**: if `(α − α₀) g(α) → c` as `α → α₀`, `α ≠ α₀`, and `h` is
differentiable at `α₀` with `h(α₀) = 0`, then `h(α) g(α) → h'(α₀) c`. -/
theorem tendsto_mul_of_tendsto_sub_mul {g h : ℂ → ℂ} {α₀ c : ℂ}
    (hg : Tendsto (fun α => (α - α₀) * g α) (𝓝[≠] α₀) (𝓝 c))
    (hh : DifferentiableAt ℂ h α₀) (h0 : h α₀ = 0) :
    Tendsto (fun α => h α * g α) (𝓝[≠] α₀) (𝓝 (deriv h α₀ * c)) := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hh.hasDerivAt
  refine (hs.mul hg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hne : α - α₀ ≠ 0 := sub_ne_zero.2 hα
  rw [slope_def_field, h0, sub_zero]
  field_simp

variable {m : ℕ} {φ : EuclideanPoint m → ℝ}

/-- For `m` odd and `j` even, `−m − j` is an odd integer. -/
theorem exists_eq_two_mul_add_one_of_odd {m j : ℕ} (hm : Odd m) (hj : Even j) :
    ∃ k : ℤ, -((m : ℂ) + j) = 2 * k + 1 := by
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hj
  exact ⟨-(a + b) - 1, by push_cast; ring⟩

/-- For `m` odd and `j` even, `1 − m − j` is an even integer. -/
theorem exists_eq_two_mul_of_odd {m j : ℕ} (hm : Odd m) (hj : Even j) :
    ∃ k : ℤ, 1 - ((m : ℂ) + j) = 2 * k := by
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hj
  exact ⟨-(a + b), by push_cast; ring⟩

variable (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hφ hcs

/-- **The scalar part of `(−iy)^α` at the poles of `ρ^α`, `m` odd** ([DSS92, III.5.2, (5.9),
p. 351]): for `j` even, `j < N`, `F(α) ⟨ρ^α, φ⟩ → F'(α₀) M^{(j)}(0)/j!` as `α → α₀ = −m − j`;
the zero of `F` at the odd integer `α₀` cancels the simple pole. -/
theorem tendsto_rieszF_mul_radialPowerCont (l : ℤ) (hm : Odd m) {N j : ℕ} (hjN : j < N)
    (hj : Even j) :
    Tendsto (fun α => rieszF l l α * radialPowerCont m φ N α) (𝓝[≠] (-((m : ℂ) + j)))
      (𝓝 (deriv (rieszF l l) (-((m : ℂ) + j)) *
        halfLineTaylorCoeff (fun r => (sphereIntegralRadial m φ r : ℂ)) j)) := by
  have hres := tendsto_mul_radialPowerCont hφ hcs hjN
  refine tendsto_mul_of_tendsto_sub_mul ?_ ((differentiable_rieszF l l) _)
    ((rieszF_eq_zero_iff l _).2 (exists_eq_two_mul_add_one_of_odd hm hj))
  refine hres.congr fun α => ?_
  ring_nf

/-- **The vector part of `(−iy)^α` at the poles of `ρ^{α−1}`, `m` odd** ([DSS92, III.5.2, (5.9),
p. 351]): for every test function `ψ` (in particular `ψ = y_k φ`) and `j` even, `j < N`,
`G(α) ⟨ρ^{α−1}, ψ⟩ → G'(α₀) M_ψ^{(j)}(0)/j!` as `α → α₀ = 1 − m − j`; the zero of `G` at the even
integer `α₀` cancels the simple pole. -/
theorem tendsto_rieszG_mul_radialPowerCont (l : ℤ) (hm : Odd m) {N j : ℕ} (hjN : j < N)
    (hj : Even j) :
    Tendsto (fun α => rieszG l l α * radialPowerCont m φ N (α - 1))
      (𝓝[≠] (1 - ((m : ℂ) + j)))
      (𝓝 (deriv (rieszG l l) (1 - ((m : ℂ) + j)) *
        halfLineTaylorCoeff (fun r => (sphereIntegralRadial m φ r : ℂ)) j)) := by
  have hres := tendsto_mul_radialPowerCont hφ hcs hjN
  have hshift : Tendsto (fun α : ℂ => α - 1) (𝓝[≠] (1 - ((m : ℂ) + j)))
      (𝓝[≠] (-((m : ℂ) + j))) := by
    have hc : ContinuousWithinAt (fun α : ℂ => α - 1) {1 - ((m : ℂ) + j)}ᶜ
        (1 - ((m : ℂ) + j)) := (continuous_id.sub continuous_const).continuousWithinAt
    have h1 := hc.tendsto_nhdsWithin (t := {-((m : ℂ) + j)}ᶜ) fun α hα h' => hα (by
      rw [Set.mem_singleton_iff] at h' ⊢
      linear_combination h')
    rwa [show 1 - ((m : ℂ) + j) - 1 = -((m : ℂ) + j) by ring] at h1
  refine tendsto_mul_of_tendsto_sub_mul ?_ ((differentiable_rieszG l l) _)
    ((rieszG_eq_zero_iff l _).2 (exists_eq_two_mul_of_odd hm hj))
  refine (hres.comp hshift).congr fun α => ?_
  simp only [Function.comp_apply]
  ring_nf

end ClassicalAnalysis
