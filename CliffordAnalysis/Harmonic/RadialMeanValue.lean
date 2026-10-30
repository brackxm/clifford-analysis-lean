/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.MonogenicMeanValue

/-!
# The mean value of a harmonic function against a radial weight

A harmonic testfield of [BDS82, 25.2, p. 199] is a family of radial test functions
`φₓ(y) = r(x)^{m+1} ψ(r(x)(y − x))`, `∫ ψ = 1`, and the source notes that every harmonic `f`
satisfies `f(x) = ∫ φₓ(y) f(y) dy`. This is the mean-value property against a radial weight,
proved here from the mean value over balls:

* `integral_radial_smul_eq_setIntegral_Ioc` — **the layer-cake formula**: for a `C¹` profile `Φ`
  vanishing on `[R, ∞)` and `u` integrable on `B̄(x, R)`,
  `∫ Φ(|y − x|) u(y) dy = ∫_{(0, R]} (−Φ'(r)) ∫_{B(x, r)} u dr`.
* `integral_radial_smul_eq_of_harmonicOnNhd` — **the mean value against a radial weight**: for
  `u` harmonic on `B(x, R)` and continuous on `B̄(x, R)`, `N ≥ 2`, with values in a real Banach
  space, `∫ Φ(|y − x|) u(y) dy = (∫ Φ(|y − x|) dy) u(x)` [BDS82, 25.2, p. 199].

## Deviations from the source

The source states the identity for its testfields, a fixed radial `ψ ∈ 𝒟` with `∫ ψ = 1`
scaled at each point, and gives no proof; here the weight is any `C¹` radial profile vanishing
outside a closed ball on which `u` is continuous and inside which it is harmonic, and the values
lie in any real Banach space rather than in `A`. The normalization `∫ ψ = 1` is not assumed: the
weight's integral appears as a factor. The proof writes the weight as a superposition of
indicators of balls (Fubini) and uses the mean value over balls,
`setIntegral_ball_eq_of_harmonicOnNhd`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set

namespace CliffordAnalysis

variable {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A `C¹` profile vanishing on `[R, ∞)` is, on `[0, ∞)`, the integral over `(0, R]` of `−Φ'`
cut at `s`. -/
private theorem profile_eq_setIntegral_Ioc {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {R : ℝ}
    (hΦR : ∀ s, R ≤ s → Φ s = 0) {s : ℝ} (hs : 0 ≤ s) :
    Φ s = ∫ r in Ioc 0 R, (if s < r then (Icc 0 R).indicator (fun r => -deriv Φ r) r else 0) := by
  have hind : ∀ r, (if s < r then (Icc 0 R).indicator (fun r => -deriv Φ r) r else 0) =
      (Ioi s).indicator ((Icc 0 R).indicator (fun r => -deriv Φ r)) r := by
    intro r; simp [Set.indicator_apply]
  simp_rw [hind]
  rw [setIntegral_indicator measurableSet_Ioi]
  rcases le_or_gt R s with hRs | hsR
  · rw [hΦR s hRs]
    have : Ioc 0 R ∩ Ioi s = ∅ := by
      ext r; simp only [mem_inter_iff, mem_Ioc, mem_Ioi, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1.2, h.2]
    simp [this]
  · have hset : Ioc 0 R ∩ Ioi s = Ioc s R := by
      ext r; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      constructor
      · intro h; exact ⟨h.2, h.1.2⟩
      · intro h; exact ⟨⟨lt_of_le_of_lt hs h.1, h.2⟩, h.1⟩
    rw [hset]
    have hcongr : ∫ r in Ioc s R, (Icc 0 R).indicator (fun r => -deriv Φ r) r =
        ∫ r in Ioc s R, -deriv Φ r := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      exact indicator_of_mem (show r ∈ Icc 0 R from ⟨le_trans hs hr.1.le, hr.2⟩) _
    rw [hcongr, ← intervalIntegral.integral_of_le hsR.le, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => (hΦ.differentiable one_ne_zero r).hasDerivAt)
        ((hΦ.continuous_deriv le_rfl).intervalIntegrable _ _), hΦR R le_rfl]
    ring

/-- **The layer-cake formula** for a radial weight: for a `C¹` profile `Φ` vanishing on `[R, ∞)`
and `u` integrable on `B̄(x, R)`,
`∫ Φ(|y − x|) u(y) dy = ∫_{(0, R]} (−Φ'(r)) ∫_{B(x, r)} u dr`. -/
theorem integral_radial_smul_eq_setIntegral_Ioc {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {R : ℝ}
    (hΦR : ∀ s, R ≤ s → Φ s = 0) {u : EuclideanSpace ℝ (Fin N) → F}
    {x : EuclideanSpace ℝ (Fin N)} (hu : IntegrableOn u (closedBall x R)) :
    ∫ y, Φ ‖y - x‖ • u y = ∫ r in Ioc 0 R, (-deriv Φ r) • ∫ y in ball x r, u y := by
  set w : ℝ → ℝ := (Icc 0 R).indicator (fun r => -deriv Φ r) with hw
  set v := (closedBall x R).indicator u with hv
  have hvint : Integrable v := (integrable_indicator_iff measurableSet_closedBall).2 hu
  -- replace `u` by `v` on both sides
  have hL : ∀ y, Φ ‖y - x‖ • u y = Φ ‖y - x‖ • v y := by
    intro y
    by_cases hy : y ∈ closedBall x R
    · rw [hv, indicator_of_mem hy]
    · have : R ≤ ‖y - x‖ := by
        rw [mem_closedBall, dist_eq_norm, not_le] at hy; exact hy.le
      simp [hΦR _ this]
  have hR' : ∫ r in Ioc 0 R, (-deriv Φ r) • ∫ y in ball x r, u y =
      ∫ r in Ioc 0 R, w r • ∫ y in ball x r, v y := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have h1 : w r = -deriv Φ r := indicator_of_mem (show r ∈ Icc 0 R from ⟨hr.1.le, hr.2⟩) _
    have h2 : ∫ y in ball x r, u y = ∫ y in ball x r, v y := by
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      exact (indicator_of_mem (ball_subset_closedBall.trans (closedBall_subset_closedBall hr.2)
        hy) _).symm
    rw [h1, h2]
  simp_rw [hL]
  rw [hR']
  -- the profile as an integral over `(0, R]`
  set S := {p : EuclideanSpace ℝ (Fin N) × ℝ | ‖p.1 - x‖ < p.2} with hSdef
  set G : EuclideanSpace ℝ (Fin N) × ℝ → F := S.indicator (fun p => w p.2 • v p.1) with hG
  have hprof : ∀ y, Φ ‖y - x‖ • v y = ∫ r in Ioc 0 R, G (y, r) := by
    intro y
    have : ∀ r, G (y, r) = (if ‖y - x‖ < r then w r else 0) • v y := by
      intro r
      simp only [hG, hSdef, Set.indicator_apply, mem_ofPred_eq]
      split_ifs <;> simp
    simp_rw [this]
    rw [integral_smul_const, ← profile_eq_setIntegral_Ioc hΦ hΦR (norm_nonneg _)]
  simp_rw [hprof]
  -- a bound for the cut derivative
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    ((hΦ.continuous_deriv le_rfl).neg.continuousOn)
  have hwM : ∀ r, ‖w r‖ ≤ max M 0 := by
    intro r
    by_cases hr : r ∈ Icc 0 R
    · rw [hw, indicator_of_mem hr]; exact (hM r hr).trans (le_max_left _ _)
    · rw [hw, indicator_of_notMem hr]; simp
  -- Fubini
  have hS : MeasurableSet S := (isOpen_lt (by fun_prop) continuous_snd).measurableSet
  have hwm : Measurable w :=
    ((hΦ.continuous_deriv le_rfl).neg.measurable).indicator measurableSet_Icc
  have hint : Integrable (Function.uncurry fun (y : EuclideanSpace ℝ (Fin N)) (r : ℝ) =>
      G (y, r)) (volume.prod (volume.restrict (Ioc 0 R))) := by
    have hmeas : AEStronglyMeasurable G (volume.prod (volume.restrict (Ioc 0 R))) := by
      refine AEStronglyMeasurable.indicator ?_ hS
      exact (hwm.comp measurable_snd).aestronglyMeasurable.smul
        hvint.aestronglyMeasurable.comp_fst
    refine Integrable.mono' ((hvint.norm.mul_prod (integrable_const (max M 0))))
      hmeas (Filter.Eventually.of_forall fun p => ?_)
    change ‖G p‖ ≤ _
    simp only [hG, Set.indicator_apply]
    split_ifs
    · rw [norm_smul, mul_comm]; gcongr; exact hwM _
    · simp only [norm_zero]; positivity
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  have : (fun y => G (y, r)) = (ball x r).indicator (fun y => w r • v y) := by
    funext y
    simp only [hG, hSdef, Set.indicator_apply, mem_ofPred_eq]
    by_cases h : ‖y - x‖ < r
    · simp only [h, ↓reduceIte]
      rw [indicator_of_mem (by rwa [mem_ball, dist_eq_norm])]
    · simp only [h, ↓reduceIte]
      rw [indicator_of_notMem (by rwa [mem_ball, dist_eq_norm])]
  rw [this, integral_indicator measurableSet_ball, integral_smul]

/-- **The mean value of a harmonic function against a radial weight** [BDS82, 25.2, p. 199]:
for `N ≥ 2`, a `C¹` profile `Φ` vanishing on `[R, ∞)`, and `u` harmonic on `B(x, R)` and
continuous on `B̄(x, R)`, with values in a real Banach space,
`∫ Φ(|y − x|) u(y) dy = (∫ Φ(|y − x|) dy) u(x)`. -/
theorem integral_radial_smul_eq_of_harmonicOnNhd (hN : 2 ≤ N) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) {R : ℝ} (hΦR : ∀ s, R ≤ s → Φ s = 0)
    {u : EuclideanSpace ℝ (Fin N) → F} {x : EuclideanSpace ℝ (Fin N)}
    (hc : ContinuousOn u (closedBall x R)) (hu : InnerProductSpace.HarmonicOnNhd u (ball x R)) :
    ∫ y, Φ ‖y - x‖ • u y = (∫ y, Φ ‖y - x‖) • u x := by
  have h1 := integral_radial_smul_eq_setIntegral_Ioc (F := ℝ) hΦ hΦR (u := fun _ => (1 : ℝ))
    (x := x) (integrableOn_const (measure_closedBall_lt_top (x := x) (r := R)).ne)
  have h2 := integral_radial_smul_eq_setIntegral_Ioc hΦ hΦR
    ((hc.integrableOn_compact (isCompact_closedBall x R)))
  simp only [smul_eq_mul, mul_one] at h1
  rw [h2, h1, ← integral_smul_const]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  simp only [setIntegral_const, smul_eq_mul, mul_one]
  rw [setIntegral_ball_eq_of_harmonicOnNhd hN hr.1
    (hc.mono (closedBall_subset_closedBall hr.2))
    (fun y hy => hu y (ball_subset_ball hr.2 hy)), smul_smul]

end CliffordAnalysis
