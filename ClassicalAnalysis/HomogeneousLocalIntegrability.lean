/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Homogeneous functions of degree `−d` are not locally integrable

On a finite-dimensional real normed space `V` of dimension `d` with an additive Haar measure, a
function homogeneous of degree `−d` (`g(tx) = t^{−d}g(x)` for `t > 0`, `x ≠ 0`) that is continuous
and nonzero at some point `x₀ ≠ 0` is not integrable on any ball about `0`: by the change of
variables `x ↦ tx`, `∫_{|x|<tr} |g| = ∫_{|x|<r} |g|`, so the shell `r/2 ≤ |x| < r` carries no mass,
while `g ≠ 0` on an open subset of it. This is the failure of [BDKD05bb, Proposition 5.1 (i)] for
`p ≥ 1`, where a coordinate of the generalized Cauchy kernel `C_p` is homogeneous of degree
`−(m + 1)` in `ℝ^{m+1}`.

* `not_integrableOn_ball_of_homogeneous` — the statement on a ball;
* `not_locallyIntegrable_of_homogeneous` — so `g` is not locally integrable.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Filter Topology Set Module

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- **A function homogeneous of degree `−d`, continuous and nonzero at a point `x₀ ≠ 0`, is not
integrable on any ball about `0`.** -/
theorem not_integrableOn_ball_of_homogeneous {g : V → ℝ}
    (hg : ∀ t : ℝ, 0 < t → ∀ x : V, x ≠ 0 → g (t • x) = (t ^ finrank ℝ V)⁻¹ * g x)
    {x₀ : V} (hx₀ : x₀ ≠ 0) (hc : ContinuousAt g x₀) (hne : g x₀ ≠ 0) {r : ℝ} (hr : 0 < r) :
    ¬ IntegrableOn g (ball (0 : V) r) μ := by
  intro hint
  have : Nontrivial V := ⟨⟨x₀, 0, hx₀⟩⟩
  have hae0 : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]; simp
  -- the integral of `|g|` over `ball 0 (t r)` does not depend on `t`
  have key : ∀ t : ℝ, 0 < t →
      ∫ x in ball (0 : V) (t * r), |g x| ∂μ = ∫ x in ball (0 : V) r, |g x| ∂μ := by
    intro t ht
    have h := Measure.setIntegral_comp_smul_of_pos μ (fun x => |g x|) (ball (0 : V) r) ht
    rw [smul_ball ht.ne', smul_zero, Real.norm_of_nonneg ht.le] at h
    have hl : ∫ x in ball (0 : V) r, |g (t • x)| ∂μ =
        ∫ x in ball (0 : V) r, (t ^ finrank ℝ V)⁻¹ * |g x| ∂μ := by
      refine setIntegral_congr_ae measurableSet_ball ?_
      filter_upwards [hae0] with x hx _
      rw [hg t ht x hx, abs_mul, abs_of_pos (inv_pos.2 (pow_pos ht _))]
    rw [hl, integral_const_mul, smul_eq_mul] at h
    exact (mul_left_cancel₀ (inv_ne_zero (pow_pos ht _).ne') h).symm
  -- the shell carries no mass
  set S := ball (0 : V) r \ ball (0 : V) (1 / 2 * r) with hS
  have hsub : ball (0 : V) (1 / 2 * r) ⊆ ball (0 : V) r := ball_subset_ball (by linarith)
  have habs : IntegrableOn (fun x => |g x|) (ball (0 : V) r) μ := hint.abs
  have hzero : ∫ x in S, |g x| ∂μ = 0 := by
    rw [hS, setIntegral_sdiff measurableSet_ball habs hsub, key _ (by norm_num), sub_self]
  have hSm : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => abs_nonneg (g x)) (habs.mono_set sdiff_subset)).1 hzero
  rw [EventuallyEq, ae_restrict_iff' hSm] at hae
  -- a point of the shell where `g` is continuous and nonzero
  have hx₀n : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  set c : ℝ := 3 / 4 * r / ‖x₀‖ with hcdef
  have hc0 : 0 < c := by positivity
  set y : V := c • x₀ with hy
  have hyn : ‖y‖ = 3 / 4 * r := by
    rw [hy, norm_smul, Real.norm_of_nonneg hc0.le, hcdef, div_mul_cancel₀ _ hx₀n.ne']
  have hgy : g y = (c ^ finrank ℝ V)⁻¹ * g x₀ := hg c hc0 x₀ hx₀
  have hgy0 : g y ≠ 0 := by
    rw [hgy]; exact mul_ne_zero (inv_ne_zero (pow_pos hc0 _).ne') hne
  have hcy : ContinuousAt g y := by
    have hcomp : ContinuousAt (fun z : V => (c ^ finrank ℝ V)⁻¹ * g (c⁻¹ • z)) y := by
      refine continuousAt_const.mul
        (ContinuousAt.comp_of_eq hc (continuous_const_smul _).continuousAt ?_)
      rw [hy, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
    refine hcomp.congr_of_eventuallyEq ?_
    have hy0 : y ≠ 0 := norm_pos_iff.1 (by rw [hyn]; positivity)
    filter_upwards [eventually_ne_nhds hy0] with z hz
    have hz' : c⁻¹ • z ≠ 0 := smul_ne_zero (inv_ne_zero hc0.ne') hz
    have := hg c hc0 _ hz'
    rwa [smul_smul, mul_inv_cancel₀ hc0.ne', one_smul] at this
  -- an open neighbourhood of `y` inside the shell where `g ≠ 0`
  set W : Set V := ball (0 : V) r ∩ {z | 1 / 2 * r < ‖z‖} with hW
  have hWo : IsOpen W := isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  have hyW : y ∈ W := ⟨by rw [mem_ball_zero_iff, hyn]; linarith, by
    show 1 / 2 * r < ‖y‖; rw [hyn]; linarith⟩
  have hWS : W ⊆ S := fun z hz => ⟨hz.1, fun h => by
    have := hz.2; rw [mem_ball_zero_iff] at h; simp only [mem_ofPred_eq] at this; linarith⟩
  have hev : ∀ᶠ z in 𝓝 y, z ∈ W ∧ g z ≠ 0 :=
    Filter.Eventually.and (hWo.mem_nhds hyW) (hcy.eventually_ne hgy0)
  obtain ⟨O, hO, hOo, hyO⟩ := _root_.mem_nhds_iff.1 hev
  have hpos : 0 < μ O := hOo.measure_pos μ ⟨y, hyO⟩
  have hnull : μ O = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with z hz hzO
    have h1 := hO hzO
    exact h1.2 (abs_eq_zero.1 (hz (hWS h1.1)))
  exact hpos.ne' hnull

/-- **A function homogeneous of degree `−d`, continuous and nonzero at a point `x₀ ≠ 0`, is not
locally integrable.** -/
theorem not_locallyIntegrable_of_homogeneous {g : V → ℝ}
    (hg : ∀ t : ℝ, 0 < t → ∀ x : V, x ≠ 0 → g (t • x) = (t ^ finrank ℝ V)⁻¹ * g x)
    {x₀ : V} (hx₀ : x₀ ≠ 0) (hc : ContinuousAt g x₀) (hne : g x₀ ≠ 0) :
    ¬ LocallyIntegrable g μ := fun h =>
  not_integrableOn_ball_of_homogeneous μ hg hx₀ hc hne one_pos
    ((h.integrableOn_isCompact (isCompact_closedBall (0 : V) 1)).mono_set ball_subset_closedBall)

end ClassicalAnalysis
