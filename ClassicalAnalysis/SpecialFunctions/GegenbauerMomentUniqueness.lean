/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gegenbauer.Completeness

/-!
# Uniqueness of weighted moments on `[−1, 1]`, and termwise integration

Clifford-free.  [DBDS11, §4.3].  A function continuous on `[−1, 1]` whose moments against every
polynomial vanish, for a weight `W` integrable on `[−1, 1]` and positive and continuous on
`(−1, 1)`, vanishes on `[−1, 1]` (`eq_zero_of_forall_integral_mul_eval_mul_eq_zero`): by
Weierstrass `∫ F² W = 0`, and `F² W ≥ 0` is positive near any point where `F ≠ 0`.  For the
Gegenbauer weight `(1 − t²)^{μ−1/2}`, `μ > −1/2`, `μ ≠ 0`, the moments against the `C_k^μ` suffice
(`eq_zero_of_forall_integral_mul_gegenbauer_eq_zero`), the `C_k^μ` spanning `ℝ[X]`.

The series of functions bounded on `[−1, 1]` by a summable sequence are integrated term by term
against an integrable weight (`hasSum_integral_mul_of_norm_le`).

## Main results

* `eq_zero_of_forall_integral_mul_eval_mul_eq_zero` — moment uniqueness.
* `eq_zero_of_forall_integral_mul_gegenbauer_eq_zero` — with Gegenbauer moments.
* `hasSum_integral_mul_of_norm_le` — termwise integration.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Polynomial Topology

namespace ClassicalAnalysis

private theorem intervalIntegrable_mul_of_continuousOn {F W : ℝ → ℝ}
    (hW : IntervalIntegrable W volume (-1) 1) (hF : ContinuousOn F (Icc (-1) 1)) :
    IntervalIntegrable (fun t => F t * W t) volume (-1) 1 := by
  have hF' : ContinuousOn F (uIcc (-1) 1) := by rwa [uIcc_of_le (by norm_num)]
  exact hW.continuousOn_mul hF'

/-- **Moment uniqueness**: a function continuous on `[−1, 1]` with `∫ F p W = 0` for every
polynomial `p`, `W` integrable on `[−1, 1]`, positive and continuous on `(−1, 1)`, vanishes on
`[−1, 1]`. -/
theorem eq_zero_of_forall_integral_mul_eval_mul_eq_zero {F W : ℝ → ℝ}
    (hW : IntervalIntegrable W volume (-1) 1) (hWpos : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < W t)
    (hWc : ContinuousOn W (Ioo (-1) 1)) (hF : ContinuousOn F (Icc (-1) 1))
    (h : ∀ p : ℝ[X], ∫ t in (-1 : ℝ)..1, F t * p.eval t * W t = 0) :
    ∀ t ∈ Icc (-1 : ℝ) 1, F t = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (-1) (by norm_num))
  have hWi : IntervalIntegrable (fun t => |W t|) volume (-1) 1 := hW.abs
  set I := ∫ t in (-1 : ℝ)..1, |W t|
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) fun t _ => abs_nonneg _
  have hFF : ∫ t in (-1 : ℝ)..1, F t * F t * W t = 0 := by
    have key : ∀ ε > 0, |∫ t in (-1 : ℝ)..1, F t * F t * W t| ≤ ε := by
      intro ε hε
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 F hF
        (ε / ((M + 1) * (I + 1))) (by positivity)
      have h1 : IntervalIntegrable (fun t => F t * p.eval t * W t) volume (-1) 1 :=
        intervalIntegrable_mul_of_continuousOn hW (hF.mul p.continuous.continuousOn)
      have h2 : IntervalIntegrable (fun t => F t * F t * W t) volume (-1) 1 :=
        intervalIntegrable_mul_of_continuousOn hW (hF.mul hF)
      have e : ∫ t in (-1 : ℝ)..1, F t * F t * W t =
          -∫ t in (-1 : ℝ)..1, (F t * p.eval t * W t - F t * F t * W t) := by
        rw [intervalIntegral.integral_sub h1 h2, h p]; ring
      rw [e, abs_neg]
      have hb : ∀ᵐ t ∂volume, t ∈ Ioc (-1 : ℝ) 1 →
          ‖F t * p.eval t * W t - F t * F t * W t‖ ≤
            M * (ε / ((M + 1) * (I + 1))) * |W t| := by
        refine Eventually.of_forall fun t ht => ?_
        have ht' : t ∈ Icc (-1 : ℝ) 1 := Ioc_subset_Icc_self ht
        have hFt : |F t| ≤ M := by simpa using hM t ht'
        rw [Real.norm_eq_abs, show F t * p.eval t * W t - F t * F t * W t =
          F t * (p.eval t - F t) * W t by ring, abs_mul, abs_mul]
        gcongr
        exact (hp t ht').le
      refine (intervalIntegral.norm_integral_le_of_norm_le (by norm_num) hb
        (hWi.const_mul _)).trans ?_
      rw [intervalIntegral.integral_const_mul]
      calc M * (ε / ((M + 1) * (I + 1))) * I = ε * (M / (M + 1)) * (I / (I + 1)) := by
            field_simp
        _ ≤ ε * 1 * 1 := by
            gcongr
            · exact (div_le_one (by linarith)).2 (by linarith)
            · exact (div_le_one (by linarith)).2 (by linarith)
        _ = ε := by ring
    by_contra hne
    have := key (|∫ t in (-1 : ℝ)..1, F t * F t * W t| / 2)
      (by have := abs_pos.2 hne; linarith)
    have := abs_pos.2 hne
    linarith
  have hIoo : ∀ t ∈ Ioo (-1 : ℝ) 1, F t = 0 := by
    intro t0 ht0
    by_contra hne
    set g : ℝ → ℝ := fun t => F t * F t * W t
    have hgc : ContinuousOn g (Ioo (-1) 1) :=
      ((hF.mono Ioo_subset_Icc_self).mul (hF.mono Ioo_subset_Icc_self)).mul hWc
    have hnn : 0 ≤ᵐ[volume.restrict (uIoc (-1 : ℝ) 1)] g := by
      rw [uIoc_of_le (by norm_num), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
      exact mul_nonneg (mul_self_nonneg _) (hWpos t ht).le
    have hgi : IntervalIntegrable g volume (-1) 1 :=
      intervalIntegrable_mul_of_continuousOn hW (hF.mul hF)
    have hpos := (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn hgi).2
      ⟨by norm_num, ?_⟩
    · simp only [g] at hpos; linarith
    have hO : IsOpen (Ioo (-1 : ℝ) 1 ∩ g ⁻¹' {0}ᶜ) :=
      hgc.isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton
    have hne' : (Ioo (-1 : ℝ) 1 ∩ g ⁻¹' {0}ᶜ).Nonempty :=
      ⟨t0, ht0, mul_ne_zero (mul_self_ne_zero.2 hne) (hWpos t0 ht0).ne'⟩
    refine (hO.measure_pos volume hne').trans_le (measure_mono fun t ht => ?_)
    exact ⟨ht.2, Ioo_subset_Ioc_self ht.1⟩
  have hEq : EqOn F (fun _ => (0 : ℝ)) (Icc (-1) 1) :=
    Set.EqOn.of_subset_closure (fun t ht => hIoo t ht) hF continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num)])
  exact fun t ht => hEq ht

/-- **Moment uniqueness with Gegenbauer moments**: for `μ > −1/2`, `μ ≠ 0`, a function continuous
on `[−1, 1]` with `∫ F C_k^μ (1 − t²)^{μ−1/2} = 0` for all `k` vanishes on `[−1, 1]`. -/
theorem eq_zero_of_forall_integral_mul_gegenbauer_eq_zero {μ : ℝ} (hμ : -1 / 2 < μ) (hμ0 : μ ≠ 0)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-1) 1))
    (h : ∀ k : ℕ, ∫ t in (-1 : ℝ)..1,
      F t * (gegenbauerPolynomial μ k).eval t * (1 - t ^ 2) ^ (μ - 1 / 2) = 0) :
    ∀ t ∈ Icc (-1 : ℝ) 1, F t = 0 := by
  have hW : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (μ - 1 / 2)) volume (-1) 1 :=
    intervalIntegrable_gegenbauerWeight (by linarith)
  have hint : ∀ p : ℝ[X], IntervalIntegrable
      (fun t => F t * p.eval t * (1 - t ^ 2) ^ (μ - 1 / 2)) volume (-1) 1 := fun p =>
    intervalIntegrable_mul_of_continuousOn hW (hF.mul p.continuous.continuousOn)
  refine eq_zero_of_forall_integral_mul_eval_mul_eq_zero hW (fun t ht => ?_) ?_ hF fun p => ?_
  · exact rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) _
  · intro t ht
    have h0 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    exact ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const
      (Or.inl h0.ne')).continuousWithinAt
  · have hp : p ∈ Submodule.span ℝ (Set.range (gegenbauerPolynomial μ)) := by
      rw [span_gegenbauerPolynomial_eq_top (eval_ascPochhammer_ne_zero hμ hμ0)]; trivial
    induction hp using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact h k
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [eval_add, mul_add, add_mul]
      rw [intervalIntegral.integral_add (hint x) (hint y), hx, hy, add_zero]
    | smul c x _ hx =>
      simp only [eval_smul, smul_eq_mul]
      have e : ∀ t, F t * (c * x.eval t) * (1 - t ^ 2) ^ (μ - 1 / 2) =
          c * (F t * x.eval t * (1 - t ^ 2) ^ (μ - 1 / 2)) := fun t => by ring
      simp_rw [e]
      rw [intervalIntegral.integral_const_mul, hx, mul_zero]

/-- **Termwise integration**: a series of functions continuous on `[−1, 1]`, bounded there by a
summable sequence, is integrated term by term against a weight `G` integrable on `[−1, 1]`. -/
theorem hasSum_integral_mul_of_norm_le {f : ℕ → ℝ → ℝ} {S G : ℝ → ℝ} {M : ℕ → ℝ}
    (hf : ∀ k, ContinuousOn (f k) (Icc (-1) 1)) (hM : ∀ k, ∀ t ∈ Icc (-1 : ℝ) 1, |f k t| ≤ M k)
    (hMs : Summable M) (hS : ∀ t ∈ Icc (-1 : ℝ) 1, HasSum (fun k => f k t) (S t))
    (hG : IntervalIntegrable G volume (-1) 1) :
    HasSum (fun k => ∫ t in (-1 : ℝ)..1, f k t * G t) (∫ t in (-1 : ℝ)..1, S t * G t) := by
  have hsub : uIoc (-1 : ℝ) 1 ⊆ Icc (-1) 1 := by
    rw [uIoc_of_le (by norm_num)]; exact Ioc_subset_Icc_self
  have hGm : AEStronglyMeasurable G (volume.restrict (uIoc (-1 : ℝ) 1)) := by
    rw [uIoc_of_le (by norm_num)]; exact hG.1.aestronglyMeasurable
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k t => M k * |G t|) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
  · exact (((hf k).aestronglyMeasurable measurableSet_Icc).mono_set hsub).mul hGm
  · refine Eventually.of_forall fun t ht => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM k t (hsub ht)) (abs_nonneg _)
  · exact Eventually.of_forall fun t _ => hMs.mul_right _
  · simp_rw [tsum_mul_right]
    exact hG.abs.const_mul _
  · exact Eventually.of_forall fun t ht => (hS t (hsub ht)).mul_right _

end ClassicalAnalysis
