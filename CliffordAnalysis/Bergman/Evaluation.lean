/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Bergman.Space
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Point evaluation on the Bergman space

[BDS82, 24.6–24.7, pp. 186–187]: a monogenic function square integrable in the unit ball is bounded
at each point, and uniformly on each compact subset, by its `L²` norm. By the mean value over a ball
`B(t, r)` inside the unit ball and the Cauchy–Schwarz inequality,
`|g(t)| ≤ vol B(t, r)^{−1/2} ‖g‖_{L²(B(0,1))}`, the coordinates taken with the Euclidean norm. This
is what makes the Bergman space a Hilbert space with a reproducing kernel [BDS82, 24.3, 24.8, pp. 185–188].

## Main results

* `norm_le_of_harmonicOnNhd_of_ae_eq` — the bound for a class represented by a harmonic function on any
  set containing `B̄(t, r)`.
* `norm_ballCoordinates_le` — **the pointwise bound** at `t`, over any `B̄(t, r) ⊆ B(0,1)`.
* `exists_norm_ballCoordinates_le_of_isCompact` — **the uniform bound on a compact subset**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The pointwise bound by the `L²` norm**, `n ≥ 2`: for `F ∈ L²(V)` represented by `u`, harmonic on `V`,
and `B̄(t, r) ⊆ V`, `r > 0`, `‖u(t)‖ ≤ vol B(t, r)^{−1/2} ‖F‖`: the mean value
(`setIntegral_ball_eq_of_harmonicOnNhd`) and Cauchy–Schwarz. -/
theorem norm_le_of_harmonicOnNhd_of_ae_eq (hn : 2 ≤ n) {V : Set 𝔼}
    {F : Lp (EuclideanSpace ℝ (Finset (Fin n))) 2 (volume.restrict V)}
    {u : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))} (hH : InnerProductSpace.HarmonicOnNhd u V)
    (hFu : (F : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict V] u)
    {t : 𝔼} {r : ℝ} (hr : 0 < r) (htr : closedBall t r ⊆ V) :
    ‖u t‖ ≤ (volume.real (ball t r)) ^ (-(1 / 2 : ℝ)) * ‖F‖ := by
  have hV : 0 < volume.real (ball t r) :=
    ENNReal.toReal_pos (measure_ball_pos volume t hr).ne' measure_ball_lt_top.ne
  have hc : ContinuousOn u V := hH.continuousOn
  have hsub : ball t r ⊆ V := ball_subset_closedBall.trans htr
  -- the mean value
  have hmv := setIntegral_ball_eq_of_harmonicOnNhd hn hr (hc.mono htr) (hH.mono hsub)
  have hut : u t = (volume.real (ball t r))⁻¹ • ∫ x in ball t r, u x := by
    rw [hmv, smul_smul, inv_mul_cancel₀ hV.ne', one_smul]
  -- Cauchy–Schwarz on `B(t, r)`
  have hfin : IsFiniteMeasure (volume.restrict (ball t r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨C, hC⟩ := (isCompact_closedBall t r).exists_bound_of_continuousOn (hc.mono htr)
  have hmeas : AEStronglyMeasurable (fun x => ‖u x‖) (volume.restrict (ball t r)) :=
    ((hc.mono hsub).norm).aestronglyMeasurable measurableSet_ball
  have hmem2 : MemLp (fun x => ‖u x‖) (ENNReal.ofReal 2) (volume.restrict (ball t r)) :=
    MemLp.of_bound hmeas C ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall
      fun x hx => by rw [norm_norm]; exact hC x (ball_subset_closedBall hx)))
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (ball t r))
    Real.HolderConjugate.two_two (f := fun _ => (1 : ℝ)) (g := fun x => ‖u x‖)
    (Eventually.of_forall fun _ => zero_le_one) (Eventually.of_forall fun _ => norm_nonneg _)
    (memLp_const 1) hmem2
  simp only [one_mul, Real.one_rpow, integral_const, measureReal_restrict_apply_univ, smul_eq_mul,
    mul_one] at hHolder
  -- the square mean on `B(t, r)` is at most `‖F‖²`
  have hsqF : Integrable (fun y => ‖F y‖ ^ 2) (volume.restrict V) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
  have hsqu : IntegrableOn (fun x => ‖u x‖ ^ 2) V :=
    hsqF.congr (hFu.mono fun y hy => by simp only [hy])
  have hnormF : ‖F‖ ^ 2 = ∫ x in V, ‖u x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    exact integral_congr_ae (hFu.mono fun y hy => by simp only [hy])
  have hle : ∫ x in ball t r, ‖u x‖ ^ (2 : ℝ) ≤ ‖F‖ ^ 2 := by
    rw [hnormF]
    simp only [Real.rpow_two]
    exact setIntegral_mono_set hsqu (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hsub)
  -- assemble
  rw [hut, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hV.le)]
  calc (volume.real (ball t r))⁻¹ * ‖∫ x in ball t r, u x‖
      ≤ (volume.real (ball t r))⁻¹ * ∫ x in ball t r, ‖u x‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.2 hV.le)
    _ ≤ (volume.real (ball t r))⁻¹ * ((volume.real (ball t r)) ^ (1 / 2 : ℝ) *
          (∫ x in ball t r, ‖u x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hHolder (inv_nonneg.2 hV.le)
    _ ≤ (volume.real (ball t r))⁻¹ * ((volume.real (ball t r)) ^ (1 / 2 : ℝ) *
          (‖F‖ ^ 2) ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = (volume.real (ball t r)) ^ (-(1 / 2 : ℝ)) * ‖F‖ := by
        rw [show (‖F‖ ^ 2) ^ (1 / 2 : ℝ) = ‖F‖ by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)], ← mul_assoc]
        congr 1
        rw [← Real.rpow_neg_one, ← Real.rpow_add hV]
        norm_num

/-- **The pointwise bound on the Bergman space** [BDS82, 24.6, pp. 186–187], `n ≥ 2`: for `F ∈ L²(B(0,1))`
represented by `g`, monogenic in the ball, and `B̄(t, r) ⊆ B(0, 1)`, `r > 0`,
`‖g(t)‖ ≤ vol B(t, r)^{−1/2} ‖F‖`, coordinates with the Euclidean norm: the mean value
(`setIntegral_ball_eq_of_harmonicOnNhd`) and Cauchy–Schwarz. -/
theorem norm_ballCoordinates_le (hn : 2 ≤ n) {F : CliffordUnitBallL2 n}
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : CliffordContDiffOn 2 g (unitBallPoint n)) (hD : Set.EqOn (smoothDirac g) 0 (unitBallPoint n))
    (hFg : (F : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
      ballCoordinates g)
    {t : 𝔼} {r : ℝ} (hr : 0 < r) (htr : closedBall t r ⊆ ball (0 : 𝔼) 1) :
    ‖ballCoordinates g t‖ ≤ (volume.real (ball t r)) ^ (-(1 / 2 : ℝ)) * ‖F‖ := by
  have hH : InnerProductSpace.HarmonicOnNhd (ballCoordinates g) (ball (0 : 𝔼) 1) := by
    have h := (hg.harmonicOnNhd isOpen_unitBallPoint hD).comp_CLM
      (cliffordCoordinatesEuclideanEquiv n).toContinuousLinearMap
    rw [preimage_unitBallPoint] at h
    exact h
  exact norm_le_of_harmonicOnNhd_of_ae_eq hn hH hFg hr htr

/-- **The uniform bound on a compact subset of the ball** [BDS82, 24.7, p. 187], `n ≥ 2`: for `K`
compact in `B(0, 1)` there is `C` with `sup_K ‖g‖ ≤ C ‖F‖` for every `F` represented by a monogenic `g`:
the balls `B(t, r)`, `t ∈ K`, of one radius all fit in `B(0, 1)` and have the same volume. -/
theorem exists_norm_ballCoordinates_le_of_isCompact (hn : 2 ≤ n) {K : Set 𝔼} (hK : IsCompact K)
    (hKB : K ⊆ ball (0 : 𝔼) 1) :
    ∃ C, ∀ (F : CliffordUnitBallL2 n) (g : EuclideanPoint n → EuclideanCliffordAlgebra n),
      CliffordContDiffOn 2 g (unitBallPoint n) → Set.EqOn (smoothDirac g) 0 (unitBallPoint n) →
      (F : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
        ballCoordinates g →
      ∀ t ∈ K, ‖ballCoordinates g t‖ ≤ C * ‖F‖ := by
  obtain ⟨ρ, hρ1, hKρ⟩ := exists_lt_subset_ball hK.isClosed hKB
  set r := (1 - ρ) / 2
  have hr : 0 < r := by simp only [r]; linarith
  refine ⟨(volume.real (ball (0 : 𝔼) r)) ^ (-(1 / 2 : ℝ)), fun F g hg hD hFg t ht => ?_⟩
  have htr : closedBall t r ⊆ ball (0 : 𝔼) 1 := fun x hx => by
    have h1 : ‖t‖ < ρ := mem_ball_zero_iff.1 (hKρ ht)
    have h2 : dist x t ≤ r := hx
    rw [mem_ball_zero_iff]
    calc ‖x‖ ≤ ‖x - t‖ + ‖t‖ := norm_le_norm_sub_add x t
      _ < r + ρ := add_lt_add_of_le_of_lt (by rwa [← dist_eq_norm]) h1
      _ ≤ 1 := by simp only [r]; linarith
  have h := norm_ballCoordinates_le hn hg hD hFg hr htr
  rwa [measureReal_def, Measure.addHaar_ball_center, ← measureReal_def] at h

end CliffordAnalysis
