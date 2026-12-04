/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.TestTranslates
public import ClassicalAnalysis.Sphere.EuclideanPoint

/-!
# A locally integrable function that is not the restriction of a distribution

Clifford-free, on `ℝᴺ`, `N ≥ 1`, with the sup norm: `g(x) = exp(1/(R − ‖x − c‖))` on the ball
`‖x − c‖ < R` is continuous there, hence locally integrable, but no distribution `T` on `ℝᴺ`
agrees with it on the test functions supported in the ball
(`not_exists_distribution_eq_expInvBoundaryDist`) [BP82, 5.3, p. 243: "in general, this function
cannot be extended to a distribution in `ℝ^{m+1}`"].

## The argument

`T` has finite order `M` on the closed ball (`exists_bound_of_continuous`). The bumps
`φ_t(x) = b((x − p_t)/t)` at `p_t = c + (R − 2t)e₀` are supported in the ball, `‖Dʲφ_t‖ ≤ A t^{−j}`,
so `|Tφ_t| ≤ C A t^{−M}`; but `φ_t = 1` on `B̄(p_t, t/2)`, where `g ≥ exp(1/(3t))`, so
`Tφ_t = ∫ φ_t g ≥ exp(1/(3t)) tᴺ`. Then `exp(s) ≤ C A 3^{M+N} s^{M+N}` for all large `s`, against
`exp(s)/s^{M+N} → ∞`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

namespace ClassicalAnalysis

variable {N : ℕ}

/-- `exp(1/(R − ‖x − c‖))` in `‖x − c‖ < R`, `0` outside. -/
def expInvBoundaryDist (c : EuclideanPoint N) (R : ℝ) (x : EuclideanPoint N) : ℝ :=
  if ‖x - c‖ < R then Real.exp (1 / (R - ‖x - c‖)) else 0

theorem expInvBoundaryDist_nonneg (c : EuclideanPoint N) (R : ℝ) (x : EuclideanPoint N) :
    0 ≤ expInvBoundaryDist c R x := by
  unfold expInvBoundaryDist; split_ifs <;> positivity

theorem continuousOn_expInvBoundaryDist (c : EuclideanPoint N) (R : ℝ) :
    ContinuousOn (expInvBoundaryDist c R) (ball c R) := by
  have h : ContinuousOn (fun x : EuclideanPoint N => Real.exp (1 / (R - ‖x - c‖))) (ball c R) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.div
      (continuousOn_const.sub (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn)
      fun x hx => by rw [mem_ball, dist_eq_norm] at hx; linarith)
  refine h.congr fun x hx => ?_
  rw [mem_ball, dist_eq_norm] at hx
  simp [expInvBoundaryDist, hx]

theorem locallyIntegrableOn_expInvBoundaryDist (c : EuclideanPoint N) (R : ℝ) :
    LocallyIntegrableOn (expInvBoundaryDist c R) (ball c R) :=
  (continuousOn_expInvBoundaryDist c R).locallyIntegrableOn measurableSet_ball

/-- **`exp(1/(R − ‖x − c‖))` is not the restriction of a distribution** [BP82, 5.3, p. 243]. -/
theorem not_exists_distribution_eq_expInvBoundaryDist (hN : 0 < N) (c : EuclideanPoint N)
    {R : ℝ} (hR : 0 < R) :
    ¬ ∃ T : 𝓓'((⊤ : Opens (EuclideanPoint N)), ℝ), ∀ φ : 𝓓((⊤ : Opens (EuclideanPoint N)), ℝ),
      tsupport φ ⊆ ball c R → T φ = ∫ x, φ x * expInvBoundaryDist c R x := by
  rintro ⟨T, hT⟩
  obtain ⟨M, C, hC0, hC⟩ := exists_bound_of_continuous
    (T : 𝓓((⊤ : Opens (EuclideanPoint N)), ℝ) →ₗ[ℝ] ℝ) T.continuous (isCompact_closedBall c R)
    (subset_univ _)
  set b : ContDiffBump (0 : EuclideanPoint N) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hbc : ContDiff ℝ ∞ (fun y => b y) := b.contDiff
  have hbA : ∀ j, ∃ A, ∀ y, ‖iteratedFDeriv ℝ j (fun y => b y) y‖ ≤ A := fun j =>
    (hbc.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (b.hasCompactSupport.iteratedFDeriv j)
  choose A hA using hbA
  set A' := ∑ j ∈ Finset.range (M + 1), |A j|
  have hA' : ∀ j ≤ M, A j ≤ A' := fun j hj => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |A j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
  have hA'0 : 0 ≤ A' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set e : EuclideanPoint N := Pi.single ⟨0, hN⟩ 1
  have he : ‖e‖ = 1 := by rw [Pi.norm_single, norm_one]
  -- the key estimate for `0 < t ≤ 1`, `4t ≤ R`
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 4 * t ≤ R →
      Real.exp (1 / (3 * t)) * t ^ N ≤ C * (A' * t⁻¹ ^ M) := by
    intro t ht ht1 htR
    set p := c + (R - 2 * t) • e
    have hpc : ‖p - c‖ = R - 2 * t := by
      rw [show p - c = (R - 2 * t) • e by simp [p], norm_smul, he, mul_one,
        Real.norm_of_nonneg (by linarith)]
    set L : EuclideanPoint N →L[ℝ] EuclideanPoint N := t⁻¹ • ContinuousLinearMap.id ℝ _
    have hL : ‖L‖ ≤ t⁻¹ := by
      show ‖t⁻¹ • ContinuousLinearMap.id ℝ (EuclideanPoint N)‖ ≤ t⁻¹
      refine (norm_smul_le (t⁻¹) (ContinuousLinearMap.id ℝ (EuclideanPoint N))).trans ?_
      rw [Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
      exact mul_le_of_le_one_right (inv_nonneg.2 ht.le) ContinuousLinearMap.norm_id_le
    set ψ : EuclideanPoint N → ℝ := fun x => b (L (x - p))
    have hψc : ContDiff ℝ ∞ ψ := hbc.comp (L.contDiff.comp (contDiff_id.sub contDiff_const))
    have hψs : tsupport ψ ⊆ closedBall p t := by
      refine closure_minimal (fun x hx => ?_) isClosed_closedBall
      have : L (x - p) ∈ ball (0 : EuclideanPoint N) 1 := by
        rw [← b.support_eq]; exact hx
      rw [mem_ball, dist_zero_right] at this
      simp only [L, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 ht.le)] at this
      rw [mem_closedBall, dist_eq_norm]
      rw [inv_mul_lt_iff₀ ht, mul_one] at this
      exact this.le
    have hball : closedBall p t ⊆ ball c R := fun x hx => by
      rw [mem_closedBall, dist_eq_norm] at hx
      rw [mem_ball, dist_eq_norm]
      calc ‖x - c‖ = ‖(x - p) + (p - c)‖ := by abel_nf
        _ ≤ ‖x - p‖ + ‖p - c‖ := norm_add_le _ _
        _ < R := by rw [hpc]; linarith
    have hψcs : HasCompactSupport ψ :=
      (isCompact_closedBall p t).of_isClosed_subset (isClosed_tsupport _) hψs
    set φ : 𝓓((⊤ : Opens (EuclideanPoint N)), ℝ) := ⟨ψ, hψc, hψcs, by simp⟩
    have hφ : ∀ x, φ x = ψ x := fun _ => rfl
    -- the upper bound
    have hup : ‖T φ‖ ≤ C * (A' * t⁻¹ ^ M) := by
      refine hC φ (hψs.trans (closedBall_subset_closedBall' ?_)) _ (by positivity) fun j hj x => ?_
      · rw [dist_eq_norm, hpc]; linarith
      have h1 : iteratedFDeriv ℝ j φ x = iteratedFDeriv ℝ j ((fun y => b y) ∘ L) (x - p) := by
        rw [← iteratedFDeriv_comp_sub]; rfl
      rw [h1, L.iteratedFDeriv_comp_right hbc _ (by exact_mod_cast le_top)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have ht1' : 1 ≤ t⁻¹ := one_le_inv₀ ht |>.2 ht1
      calc ‖iteratedFDeriv ℝ j (fun y => b y) (L (x - p))‖ * ‖L‖ ^ j ≤ A' * t⁻¹ ^ j :=
            mul_le_mul ((hA j _).trans (hA' j hj)) (pow_le_pow_left₀ (norm_nonneg _) hL j)
              (by positivity) hA'0
        _ ≤ A' * t⁻¹ ^ M := by gcongr
    -- the lower bound
    set S := closedBall p (t / 2)
    have hint : Integrable (fun x => φ x * expInvBoundaryDist c R x) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ hψcs.mul_right
      refine continuous_iff_continuousAt.2 fun x => ?_
      by_cases hx : x ∈ ball c R
      · exact hψc.continuous.continuousAt.mul
          ((continuousOn_expInvBoundaryDist c R).continuousAt (isOpen_ball.mem_nhds hx))
      · have hev : (fun x => φ x * expInvBoundaryDist c R x) =ᶠ[𝓝 x] fun _ => 0 := by
          have : x ∉ tsupport ψ := fun h => hx (hball (hψs h))
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with y hy
          simp [hφ, hy]
        exact continuousAt_const.congr hev.symm
    have hnn : ∀ x, 0 ≤ φ x * expInvBoundaryDist c R x := fun x =>
      mul_nonneg b.nonneg (expInvBoundaryDist_nonneg c R x)
    have hS : ∀ x ∈ S, Real.exp (1 / (3 * t)) ≤ φ x * expInvBoundaryDist c R x := by
      intro x hx
      rw [mem_closedBall, dist_eq_norm] at hx
      have hφ1 : φ x = 1 := by
        refine b.one_of_mem_closedBall ?_
        rw [mem_closedBall, dist_zero_right]
        simp only [L, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
        show t⁻¹ * ‖x - p‖ ≤ 1 / 2
        rw [inv_mul_le_iff₀ ht]; linarith
      have hlow : R - 2 * t - t / 2 ≤ ‖x - c‖ := by
        have := norm_sub_norm_le (p - c) (p - x)
        rw [hpc, show p - c - (p - x) = x - c by abel, norm_sub_rev] at this
        linarith
      have hxc : ‖x - c‖ < R := hball (closedBall_subset_closedBall (by linarith) hx)
        |> fun h => by rwa [mem_ball, dist_eq_norm] at h
      rw [hφ1, one_mul, expInvBoundaryDist]
      simp only [hxc, ↓reduceIte]
      refine Real.exp_le_exp.2 ?_
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      linarith
    have hlowb : Real.exp (1 / (3 * t)) * t ^ N ≤ T φ := by
      rw [hT φ (hψs.trans hball)]
      have hvol : (volume S).toReal = t ^ N := by
        rw [Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin,
          ENNReal.toReal_ofReal (by positivity)]
        ring
      calc Real.exp (1 / (3 * t)) * t ^ N = ∫ x in S, Real.exp (1 / (3 * t)) := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol, mul_comm]
        _ ≤ ∫ x in S, φ x * expInvBoundaryDist c R x :=
            setIntegral_mono_on (integrableOn_const (measure_closedBall_lt_top.ne))
              hint.integrableOn measurableSet_closedBall hS
        _ ≤ ∫ x, φ x * expInvBoundaryDist c R x :=
            setIntegral_le_integral hint (.of_forall hnn)
    exact hlowb.trans ((le_abs_self _).trans hup)
  -- the contradiction
  set m := M + N
  obtain ⟨s₀, hs₀⟩ := (Real.tendsto_exp_div_pow_atTop m).eventually_gt_atTop
    (C * A' * 3 ^ m) |>.exists_forall_of_atTop
  set s := max s₀ (max 1 (1 / (3 * min 1 (R / 4))))
  have hs1 : 1 ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hs0 : 0 < s := by linarith
  set t := 1 / (3 * s)
  have ht : 0 < t := by positivity
  have hmin : 0 < min 1 (R / 4) := lt_min one_pos (by linarith)
  have htle : t ≤ min 1 (R / 4) := by
    have h2 : 1 / (3 * min 1 (R / 4)) ≤ s := (le_max_right _ _).trans (le_max_right _ _)
    have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * min 1 (R / 4))).1 h2
    rw [div_le_iff₀ (by positivity)]
    linarith [show min 1 (R / 4) * (3 * s) = s * (3 * min 1 (R / 4)) by ring]
  have hk := key t ht (htle.trans (min_le_left _ _)) (by linarith [htle.trans (min_le_right _ _)])
  have htdef : t = 1 / (3 * s) := rfl
  have hts : 1 / (3 * t) = s := by rw [htdef]; field_simp
  have htinv : t⁻¹ = 3 * s := by rw [htdef]; field_simp
  rw [hts, htinv] at hk
  have hgt := hs₀ s (le_max_left _ _)
  rw [lt_div_iff₀ (by positivity)] at hgt
  have htN : t ^ N * (3 * s) ^ N = 1 := by
    rw [← mul_pow, show t * (3 * s) = 1 by rw [htdef]; field_simp]; simp
  have : Real.exp s ≤ C * A' * 3 ^ m * s ^ m := by
    have h1 : Real.exp s * t ^ N * (3 * s) ^ N ≤ C * (A' * (3 * s) ^ M) * (3 * s) ^ N :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    rw [mul_assoc, htN, mul_one] at h1
    calc Real.exp s ≤ C * (A' * (3 * s) ^ M) * (3 * s) ^ N := h1
      _ = C * A' * 3 ^ m * s ^ m := by rw [mul_pow, mul_pow, pow_add, pow_add]; ring
  linarith

end ClassicalAnalysis
