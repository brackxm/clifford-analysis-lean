/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Averages over open and closed balls

For `g ≥ 0` integrable for a finite measure, averages over the closed balls `B̄(x, r)` tending to
`0` as `r → 0⁺` give the same for the open balls (`tendsto_ball_average_of_closedBall`): the open
ball `B(x, δ)` is the increasing union of the closed balls `B̄(x, δ − δ/(k + 2))`, so a bound
`∫_{B̄_r} g ≤ ε μ(B_δ)` for `r < δ` passes to `B(x, δ)`. Used for the Lebesgue points of
[BVA89, Theorem 2.7], which mathlib's differentiation theorem gives along closed balls.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace ClassicalAnalysis

/-- **From closed balls to open balls**: for `g ≥ 0` integrable for a finite measure, averages over
the closed balls `B̄(x, r)` tending to `0` as `r → 0⁺` give the same for the open balls. -/
theorem tendsto_ball_average_of_closedBall {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {g : X → ℝ} (hg0 : 0 ≤ g)
    (hgi : Integrable g μ) {x : X}
    (h : Tendsto (fun r => (μ.real (closedBall x r))⁻¹ * ∫ y in closedBall x r, g y ∂μ)
      (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r => (μ.real (ball x r))⁻¹ * ∫ y in ball x r, g y ∂μ) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  obtain ⟨η, hη, hηA⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (h (ε / 2) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ
  -- on each closed ball of radius `r < δ`, `∫ g ≤ (ε/2) μ(B_δ)`
  have hcl : ∀ r ∈ Ioo 0 δ, ∫ y in closedBall x r, g y ∂μ ≤ ε / 2 * μ.real (ball x δ) := by
    intro r hr
    have hA := hηA ⟨hr.1, hr.2.trans hδ.2⟩
    simp only [mem_ofPred_eq, Real.dist_eq, sub_zero] at hA
    have hint0 : 0 ≤ ∫ y in closedBall x r, g y ∂μ := integral_nonneg fun y => hg0 y
    have hmono : μ.real (closedBall x r) ≤ μ.real (ball x δ) :=
      measureReal_mono (closedBall_subset_ball hr.2)
    rcases (measureReal_nonneg (μ := μ) (s := closedBall x r)).eq_or_lt with h0 | hpos
    · have : μ (closedBall x r) = 0 := by
        rw [← ofReal_measureReal (measure_ne_top μ _), ← h0, ENNReal.ofReal_zero]
      rw [setIntegral_measure_zero _ this]
      exact mul_nonneg (by positivity) measureReal_nonneg
    · rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hpos.le) hint0), inv_mul_lt_iff₀ hpos] at hA
      nlinarith
  -- the open ball is the increasing union of the closed balls of radii `δ − δ/(k+2)`
  set s : ℕ → Set X := fun k => closedBall x (δ - δ / (k + 2))
  have hmono : Monotone s := fun i j hij => closedBall_subset_closedBall (by
    have : (i : ℝ) + 2 ≤ j + 2 := by exact_mod_cast Nat.add_le_add_right hij 2
    have h1 : δ / (j + 2) ≤ δ / (i + 2) := div_le_div_of_nonneg_left hδ.1.le (by positivity) this
    linarith)
  have hU : (⋃ k, s k) = ball x δ := by
    ext y
    simp only [mem_iUnion, mem_closedBall, mem_ball, s]
    constructor
    · rintro ⟨k, hk⟩
      exact hk.trans_lt (sub_lt_self _ (by have := hδ.1; positivity))
    · intro hy
      obtain ⟨k, hk⟩ := exists_nat_gt (δ / (δ - dist y x))
      refine ⟨k, ?_⟩
      have hpos : 0 < δ - dist y x := by linarith
      have hk2 : δ / (δ - dist y x) < k + 2 := by linarith
      rw [div_lt_iff₀ hpos] at hk2
      have : δ / (k + 2) ≤ δ - dist y x := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
  have hlim := tendsto_setIntegral_of_monotone (μ := μ) (f := g)
    (fun k => isClosed_closedBall.measurableSet) hmono hgi.integrableOn
  rw [hU] at hlim
  have hball : ∫ y in ball x δ, g y ∂μ ≤ ε / 2 * μ.real (ball x δ) :=
    le_of_tendsto' hlim fun k => hcl _ ⟨by
      have : δ / (k + 2) < δ := div_lt_self hδ.1 (by linarith)
      linarith, sub_lt_self _ (by have := hδ.1; positivity)⟩
  have hint0 : 0 ≤ ∫ y in ball x δ, g y ∂μ := integral_nonneg fun y => hg0 y
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.2 measureReal_nonneg) hint0)]
  rcases (measureReal_nonneg (μ := μ) (s := ball x δ)).eq_or_lt with h0 | hpos
  · rw [← h0, inv_zero, zero_mul]
    exact hε
  · rw [inv_mul_lt_iff₀ hpos]
    nlinarith

end ClassicalAnalysis
