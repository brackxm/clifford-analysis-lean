/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.RieszSymbolPoles
public import ClassicalAnalysis.RadialDistribution.RadialPowerResidueLaplacianIterate

/-!
# The residues of `(−iy)^α` in even dimension

[DSS92, III.5.2, (5.10), p. 351]: for `m` even, by (5.8),

`Res((−iy)^α, −m − 2j) = A_m Γ(m/2)/(2^{2j} j! Γ(m/2 + j)) Δ^jδ`,
`Res((−iy)^α, −m − 2j + 1) = A_m Γ(m/2)/(2^{2j} j! Γ(m/2 + j)) (−iy) Δ^jδ`,

with `(−iy)^α = F(α) ρ^α + G(α) (−iy) ρ^{α−1}` (5.9). Here the two parts are paired with test
functions one at a time, as in `ClassicalAnalysis/RadialDistribution/RieszSymbolPoles.lean`: the scalar part
`F(α) ⟨ρ^α, φ⟩`, and the vector part `G(α) ⟨ρ^{α−1}, ψ⟩`, whose coefficients are the
`ψ = y_k φ` (`⟨(−iy) ρ^{α−1}, φ⟩ = −i ∑_k e_k ⟨ρ^{α−1}, y_k φ⟩`).

* `rieszF_two_mul`, `rieszG_two_mul_add_one` — on every branch, `F = 1` at the even integers and
  `G = 1` at the odd ones.
* `tendsto_mul_rieszF_mul_radialPowerCont_even` — **(5.10), first formula, the scalar part**:
  `(α + m + 2j) F(α) ⟨ρ^α, φ⟩ → A_m Γ(m/2)/(4^j j! Γ(m/2 + j)) Δ^jφ(0)`, `F(−m − 2j) = 1`.
* `tendsto_mul_rieszG_mul_radialPowerCont_sub_one_even` — the vector part has no residue at
  `−m − 2j`: `ρ^{α−1}` is regular at `α − 1 = −m − 2j − 1`.
* `tendsto_mul_rieszG_mul_radialPowerCont_sub_one_odd` — **(5.10), second formula, the vector
  part**: `(α + m + 2j − 1) G(α) ⟨ρ^{α−1}, ψ⟩ → A_m Γ(m/2)/(4^j j! Γ(m/2 + j)) Δ^jψ(0)`,
  `G(−m − 2j + 1) = 1`.
* `tendsto_mul_rieszF_mul_radialPowerCont_odd` — the scalar part has no residue at `−m − 2j + 1`:
  `ρ^α` is regular there (removable for `j ≥ 1`, holomorphic for `j = 0`).
* `tendsto_mul_rieszG_mul_radialPowerCont_sub_one_coord_mul` — **`j = 0`**: for `ψ = y_k φ`,
  `Δ⁰ψ(0) = 0`, so `Res((−iy)^α, −m + 1) = 0` and the singularity at `−m + 1` is removable, as
  the source remarks.

## Deviations from the source

The residues are the limits of `(α − α₀)` times each part, paired with one test function at a
time; the vector part `(−iy) Δ^jδ` is read through its coefficients `Δ^j(y_k φ)(0)`, for every
test function `ψ` in place of `y_k φ`. The parity of `m` enters through `F(−m − 2j) = 1` and
`G(−m − 2j + 1) = 1`; the vanishing of the other part at each pole holds for every `m`. The
branches `1^α`, `(−1)^α` are arbitrary, `F` and `G` being `1` at the relevant integers on every
branch.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Real

namespace ClassicalAnalysis

/-- `F(2k) = 1` on every branch. -/
theorem rieszF_two_mul (a b k : ℤ) : rieszF a b (2 * k) = 1 := by
  rw [rieszF, branchOnePow, branchNegOnePow,
    show 2 * (a : ℂ) * π * Complex.I * (2 * k) = ((2 * a * k : ℤ) : ℂ) * (2 * π * Complex.I) by
      push_cast; ring,
    show (2 * (b : ℂ) + 1) * π * Complex.I * (2 * k) =
      (((2 * b + 1) * k : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
  norm_num

/-- `G(2k + 1) = 1` on every branch. -/
theorem rieszG_two_mul_add_one (a b k : ℤ) : rieszG a b (2 * k + 1) = 1 := by
  rw [rieszG, branchOnePow, branchNegOnePow,
    show 2 * (a : ℂ) * π * Complex.I * (2 * k + 1) =
      ((a * (2 * k + 1) : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
    show (2 * (b : ℂ) + 1) * π * Complex.I * (2 * k + 1) =
      (((2 * b + 1) * k + b : ℤ) : ℂ) * (2 * π * Complex.I) + π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_pi_mul_I]
  norm_num

variable {m : ℕ} {φ : EuclideanPoint m → ℝ}

/-- `α ↦ α − 1` maps a punctured neighbourhood of `α₀` into one of `α₀ − 1`. -/
theorem tendsto_sub_one_nhdsNE (α₀ : ℂ) :
    Tendsto (fun α : ℂ => α - 1) (𝓝[≠] α₀) (𝓝[≠] (α₀ - 1)) := by
  have hc : ContinuousWithinAt (fun α : ℂ => α - 1) {α₀}ᶜ α₀ :=
    (continuous_id.sub continuous_const).continuousWithinAt
  exact hc.tendsto_nhdsWithin fun α hα h' => hα (by
    rw [Set.mem_singleton_iff] at h' ⊢
    linear_combination h')

variable (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hφ hcs

/-- **(5.10), first formula, the scalar part** ([DSS92, III.5.2, (5.10), p. 351]): for `m` even
and `2j < N`, `(α + m + 2j) F(α) ⟨ρ^α, φ⟩ → A_m Γ(m/2)/(4^j j! Γ(m/2 + j)) Δ^jφ(0)` as
`α → −m − 2j`. -/
theorem tendsto_mul_rieszF_mul_radialPowerCont_even (a b : ℤ) (hm : 0 < m) (hme : Even m)
    {N j : ℕ} (hN : 2 * j < N) :
    Tendsto (fun α : ℂ => (α + m + 2 * j) * (rieszF a b α * radialPowerCont m φ N α))
      (𝓝[≠] (-((m : ℂ) + 2 * j)))
      (𝓝 (((sphereMeasure m).real univ * Real.Gamma (m / 2) /
        (4 ^ j * j.factorial * Real.Gamma (m / 2 + j)) * (hessianTrace^[j] φ) 0 : ℝ) : ℂ)) := by
  have hres := tendsto_mul_radialPowerCont_hessianTrace_iterate hm hφ hcs hN
  have hF := ((differentiable_rieszF a b).continuous.tendsto (-((m : ℂ) + 2 * j))).mono_left
    (nhdsWithin_le_nhds (s := {-((m : ℂ) + 2 * j)}ᶜ))
  obtain ⟨c, rfl⟩ := hme
  have h1 : rieszF a b (-(((c + c : ℕ) : ℂ) + 2 * j)) = 1 := by
    rw [show -(((c + c : ℕ) : ℂ) + 2 * j) = 2 * ((-(c + j : ℤ)) : ℤ) by push_cast; ring,
      rieszF_two_mul]
  rw [h1] at hF
  simpa only [one_mul, mul_left_comm] using hF.mul hres

/-- The vector part has no residue at `−m − 2j`: for `2j + 1 < N`,
`(α + m + 2j) G(α) ⟨ρ^{α−1}, φ⟩ → 0` as `α → −m − 2j`, `ρ^{α−1}` being regular at
`α − 1 = −m − 2j − 1`. -/
theorem tendsto_mul_rieszG_mul_radialPowerCont_sub_one_even (a b : ℤ) {N j : ℕ}
    (hN : 2 * j + 1 < N) :
    Tendsto (fun α : ℂ => (α + m + 2 * j) * (rieszG a b α * radialPowerCont m φ N (α - 1)))
      (𝓝[≠] (-((m : ℂ) + 2 * j))) (𝓝 0) := by
  have hodd := tendsto_mul_radialPowerCont_of_odd hφ hcs hN (odd_two_mul_add_one j)
  have hshift := tendsto_sub_one_nhdsNE (-((m : ℂ) + 2 * j))
  rw [show -((m : ℂ) + 2 * j) - 1 = -((m : ℂ) + ((2 * j + 1 : ℕ) : ℂ)) by push_cast; ring]
    at hshift
  have hG := ((differentiable_rieszG a b).continuous.tendsto (-((m : ℂ) + 2 * j))).mono_left
    (nhdsWithin_le_nhds (s := {-((m : ℂ) + 2 * j)}ᶜ))
  have h := hG.mul (hodd.comp hshift)
  rw [mul_zero] at h
  refine h.congr fun α => ?_
  simp only [Function.comp_apply]
  push_cast
  ring

/-- **(5.10), second formula, the vector part** ([DSS92, III.5.2, (5.10), p. 351]): for `m` even
and `2j < N`, `(α + m + 2j − 1) G(α) ⟨ρ^{α−1}, φ⟩ → A_m Γ(m/2)/(4^j j! Γ(m/2 + j)) Δ^jφ(0)` as
`α → −m − 2j + 1`; for the test functions `y_k φ` these are the coefficients of `(−iy) Δ^jδ`. -/
theorem tendsto_mul_rieszG_mul_radialPowerCont_sub_one_odd (a b : ℤ) (hm : 0 < m)
    (hme : Even m) {N j : ℕ} (hN : 2 * j < N) :
    Tendsto (fun α : ℂ => (α + m + 2 * j - 1) *
        (rieszG a b α * radialPowerCont m φ N (α - 1)))
      (𝓝[≠] (1 - ((m : ℂ) + 2 * j)))
      (𝓝 (((sphereMeasure m).real univ * Real.Gamma (m / 2) /
        (4 ^ j * j.factorial * Real.Gamma (m / 2 + j)) * (hessianTrace^[j] φ) 0 : ℝ) : ℂ)) := by
  have hres := tendsto_mul_radialPowerCont_hessianTrace_iterate hm hφ hcs hN
  have hshift := tendsto_sub_one_nhdsNE (1 - ((m : ℂ) + 2 * j))
  rw [show 1 - ((m : ℂ) + 2 * j) - 1 = -((m : ℂ) + 2 * j) by ring] at hshift
  have hG := ((differentiable_rieszG a b).continuous.tendsto (1 - ((m : ℂ) + 2 * j))).mono_left
    (nhdsWithin_le_nhds (s := {1 - ((m : ℂ) + 2 * j)}ᶜ))
  obtain ⟨c, rfl⟩ := hme
  have h1 : rieszG a b (1 - (((c + c : ℕ) : ℂ) + 2 * j)) = 1 := by
    rw [show 1 - (((c + c : ℕ) : ℂ) + 2 * j) = 2 * ((-(c + j : ℤ)) : ℤ) + 1 by push_cast; ring,
      rieszG_two_mul_add_one]
  rw [h1] at hG
  have h := hG.mul (hres.comp hshift)
  rw [one_mul] at h
  refine h.congr fun α => ?_
  simp only [Function.comp_apply]
  ring

/-- The scalar part has no residue at `−m − 2j + 1`: for `2j < N`,
`(α + m + 2j − 1) F(α) ⟨ρ^α, φ⟩ → 0` as `α → −m − 2j + 1`; for `j ≥ 1` the singularity of `ρ^α`
at the odd distance `2j − 1` below `−m` is removable, and for `j = 0` the point `−m + 1` is
regular. -/
theorem tendsto_mul_rieszF_mul_radialPowerCont_odd (a b : ℤ) {N j : ℕ} (hN : 2 * j < N) :
    Tendsto (fun α : ℂ => (α + m + 2 * j - 1) * (rieszF a b α * radialPowerCont m φ N α))
      (𝓝[≠] (1 - ((m : ℂ) + 2 * j))) (𝓝 0) := by
  have hF := ((differentiable_rieszF a b).continuous.tendsto (1 - ((m : ℂ) + 2 * j))).mono_left
    (nhdsWithin_le_nhds (s := {1 - ((m : ℂ) + 2 * j)}ᶜ))
  have hP : Tendsto (fun α : ℂ => (α + m + 2 * j - 1) * radialPowerCont m φ N α)
      (𝓝[≠] (1 - ((m : ℂ) + 2 * j))) (𝓝 0) := by
    cases j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hd := differentiableAt_radialPowerCont hφ hcs N (α := 1 - (m : ℂ))
        (by simp only [Complex.sub_re, Complex.one_re, Complex.natCast_re]; linarith)
        (fun k _ => by
          rw [show 1 - (m : ℂ) + m + k = ((k + 1 : ℕ) : ℂ) by push_cast; ring]
          exact_mod_cast Nat.succ_ne_zero k)
      have hlin : Tendsto (fun α : ℂ => α + m - 1) (𝓝 (1 - (m : ℂ))) (𝓝 0) := by
        have : Continuous fun α : ℂ => α + m - 1 := by fun_prop
        convert this.tendsto _ using 2
        ring
      have h := hlin.mul hd.continuousAt.tendsto
      rw [zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    | succ j =>
      have hodd := tendsto_mul_radialPowerCont_of_odd hφ hcs (N := N) (j := 2 * j + 1) (by omega)
        (odd_two_mul_add_one j)
      rw [show -((m : ℂ) + ((2 * j + 1 : ℕ) : ℂ)) = 1 - ((m : ℂ) + 2 * ((j + 1 : ℕ) : ℂ)) by
        push_cast; ring] at hodd
      refine hodd.congr fun α => ?_
      push_cast
      ring
  have h := hF.mul hP
  rw [mul_zero] at h
  refine h.congr fun α => ?_
  ring

omit hφ hcs in
/-- **`j = 0`: the residue of `(−iy)^α` at `−m + 1` vanishes** ([DSS92, III.5.2, p. 351]): for
`m` even, the coefficients `ψ = y_k φ` of the vector part have
`m G(α) ⟨ρ^{α−1}, y_k φ⟩ → A_m Γ(m/2)/Γ(m/2) (y_k φ)(0) = 0` as `α → −m + 1`, so the
singularity of `(−iy)^α` at `−m + 1` is removable. -/
theorem tendsto_mul_rieszG_mul_radialPowerCont_sub_one_coord_mul (a b : ℤ) (hm : 0 < m)
    (hme : Even m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (k : Fin m) {N : ℕ}
    (hN : 0 < N) :
    Tendsto (fun α : ℂ => (α + m - 1) *
        (rieszG a b α * radialPowerCont m (fun y => y k * φ y) N (α - 1)))
      (𝓝[≠] (1 - (m : ℂ))) (𝓝 0) := by
  have hψ : ContDiff ℝ ∞ fun y : EuclideanPoint m => y k * φ y :=
    (contDiff_apply ℝ (fun _ => ℝ) k).mul hφ
  have hψc : HasCompactSupport fun y : EuclideanPoint m => y k * φ y := hcs.mul_left
  have h := tendsto_mul_rieszG_mul_radialPowerCont_sub_one_odd hψ hψc a b hm hme (j := 0) hN
  simp only [Function.iterate_zero, id_eq, Pi.zero_apply, zero_mul, mul_zero,
    Complex.ofReal_zero, CharP.cast_eq_zero, add_zero] at h
  exact h

end ClassicalAnalysis
