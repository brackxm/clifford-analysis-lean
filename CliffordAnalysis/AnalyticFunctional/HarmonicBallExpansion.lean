/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.RadialMeansHarmonic

/-!
# The expansion of a square integrable harmonic function in the ball converges in `L²`

For `u` real harmonic in the open unit ball `B` of `ℝⁿ`, `n ≥ 2`, the expansions in spherical
harmonics on the smaller balls `B(0, R)` (`exists_hasSum_homogeneousHarmonic_ball`) are one and the
same series `u = ∑ₖ pₖ`, `pₖ ∈ H_k`, on all of `B`; if `u ∈ L²(B)`, its partial sums converge to
`u` in `L²(B)`. This is the density of the harmonic polynomials in the harmonic Bergman space.

* `eq_of_hasSum_homogeneousHarmonic` — two expansions agree, comparing the power series in `t` of
  `u(t x)` (`eq_of_eventually_hasSum_pow_mul`);
* `exists_hasSum_homogeneousHarmonic_unitBall` — **the expansion on the whole ball**, with normal
  convergence on every `B̄(0, s)`, `s < 1`;
* `hasSum_integral_sq_sphere_of_hasSum` — on the sphere of radius `t`,
  `∫ v(tω)² dσ = ∑ₖ t^{2k} ∫ qₖ² dσ` for a normally convergent series of harmonics;
* `hasSum_setIntegral_ball_sq` — **`∫_B v² = ∑ₖ ‖qₖ‖²_{L²(σ)}/(n + 2k)`**, by polar coordinates
  and monotone convergence;
* `tendsto_setIntegral_ball_sub_sum_sq` — **`∫_B (u − ∑_{k<M} pₖ)² → 0`**: the tails of that series.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ## The expansion on the whole ball -/

/-- **Two expansions in spherical harmonics of the same function agree.** -/
theorem eq_of_hasSum_homogeneousHarmonic {u : 𝔼 → ℝ} {p q : ℕ → MvPolynomial (Fin n) ℝ}
    (hp : ∀ k, p k ∈ scalarHarmonicSubmodule n k) (hq : ∀ k, q k ∈ scalarHarmonicSubmodule n k)
    {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R')
    (hsp : ∀ x ∈ ball (0 : 𝔼) R, HasSum (fun k => MvPolynomial.eval (euclideanSpaceEquiv n x) (p k))
      (u x))
    (hsq : ∀ x ∈ ball (0 : 𝔼) R', HasSum (fun k => MvPolynomial.eval (euclideanSpaceEquiv n x) (q k))
      (u x)) :
    p = q := by
  funext k
  refine MvPolynomial.funext fun y => ?_
  set x : 𝔼 := (euclideanSpaceEquiv n).symm y
  have hy : euclideanSpaceEquiv n x = y := by simp [x]
  have hval : ∀ (r : ℕ → MvPolynomial (Fin n) ℝ), (∀ k, r k ∈ scalarHarmonicSubmodule n k) →
      ∀ (t : ℝ) (k : ℕ), MvPolynomial.eval (euclideanSpaceEquiv n (t • x)) (r k) =
        MvPolynomial.eval y (r k) * t ^ k := fun r hr t k => by
    rw [map_smul, mvPolynomial_eval_smul_of_isHomogeneous ((mem_scalarHarmonicSubmodule _).1 (hr k)).1,
      hy, mul_comm]
  have h := eq_of_eventually_hasSum_pow_mul (a := fun k => MvPolynomial.eval y (p k))
    (b := fun k => MvPolynomial.eval y (q k)) ?_
  · exact congrFun h k
  have hε : 0 < min R R' / (‖x‖ + 1) := div_pos (lt_min hR hR') (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  have hnorm : ‖t • x‖ < min R R' := by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, lt_div_iff₀ (by positivity)] at ht
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg x, abs_nonneg t]
  refine ⟨u (t • x), ?_, ?_⟩
  · have := hsp (t • x) (mem_ball_zero_iff.2 (hnorm.trans_le (min_le_left _ _)))
    simpa only [hval p hp] using this
  · have := hsq (t • x) (mem_ball_zero_iff.2 (hnorm.trans_le (min_le_right _ _)))
    simpa only [hval q hq] using this

/-- **The expansion in spherical harmonics on the whole unit ball**, `n ≥ 2`: `u = ∑ₖ pₖ` on `B`,
`pₖ ∈ H_k`, normally convergent on every `B̄(0, s)`, `s < 1`. -/
theorem exists_hasSum_homogeneousHarmonic_unitBall (hn : 2 ≤ n) {u : 𝔼 → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 1)) :
    ∃ p : ℕ → MvPolynomial (Fin n) ℝ, (∀ k, p k ∈ scalarHarmonicSubmodule n k) ∧
      (∀ x ∈ ball (0 : 𝔼) 1,
        HasSum (fun k => MvPolynomial.eval (euclideanSpaceEquiv n x) (p k)) (u x)) ∧
      ∀ s < 1, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ x ∈ closedBall (0 : 𝔼) s,
        |MvPolynomial.eval (euclideanSpaceEquiv n x) (p k)| ≤ C k := by
  have hexp : ∀ R : ℝ, 0 < R → R < 1 → ∃ p : ℕ → MvPolynomial (Fin n) ℝ,
      (∀ k, p k ∈ scalarHarmonicSubmodule n k) ∧
      (∀ x ∈ ball (0 : 𝔼) R,
        HasSum (fun k => MvPolynomial.eval (euclideanSpaceEquiv n x) (p k)) (u x)) ∧
      ∀ ρ < R, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ x ∈ closedBall (0 : 𝔼) ρ,
        |MvPolynomial.eval (euclideanSpaceEquiv n x) (p k)| ≤ C k := fun R hR0 hR1 => by
    obtain ⟨p, hp, hs, hb, -⟩ := exists_hasSum_homogeneousHarmonic_ball hn hR0
      (hu.continuousOn.mono (closedBall_subset_ball hR1)) (hu.mono (ball_subset_ball hR1.le))
    exact ⟨p, hp, fun x hx => by simpa using hs x hx, fun ρ hρ => by
      obtain ⟨C, hC, hCb⟩ := hb ρ hρ
      exact ⟨C, hC, fun k x hx => by simpa using hCb k x hx⟩⟩
  choose P hP hPs hPb using hexp
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) < 1 := by norm_num
  have heq : ∀ R (hR0 : 0 < R) (hR1 : R < 1), P R hR0 hR1 = P (1 / 2) hhalf hhalf1 := fun R hR0 hR1 =>
    eq_of_hasSum_homogeneousHarmonic (hP R hR0 hR1) (hP _ hhalf hhalf1) hR0 hhalf (hPs R hR0 hR1)
      (hPs _ hhalf hhalf1)
  refine ⟨P (1 / 2) hhalf hhalf1, hP _ _ _, fun x hx => ?_, fun s hs => ?_⟩
  · have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    have h0 : 0 < (‖x‖ + 1) / 2 := by positivity
    have h1 : (‖x‖ + 1) / 2 < 1 := by linarith
    rw [← heq _ h0 h1]
    exact hPs _ h0 h1 x (mem_ball_zero_iff.2 (by linarith))
  · have hm : max s 0 < 1 := max_lt hs one_pos
    have h0 : 0 < (max s 0 + 1) / 2 := by positivity
    have h1 : (max s 0 + 1) / 2 < 1 := by linarith
    rw [← heq _ h0 h1]
    exact hPb _ h0 h1 s (by linarith [le_max_left s 0])

/-! ## Sphere and ball integrals -/

/-- **On a sphere**: for a series of harmonics `qₖ ∈ H_k` converging to `v` on the sphere of
radius `t ≥ 0`, normally, `∫ v(tω)² dσ = ∑ₖ t^{2k} ∫ qₖ² dσ`. -/
theorem hasSum_integral_sq_sphere_of_hasSum {q : ℕ → MvPolynomial (Fin n) ℝ}
    (hq : ∀ k, q k ∈ scalarHarmonicSubmodule n k) {v : 𝔼 → ℝ} {t : ℝ}
    (hs : ∀ ω : unitSphere n,
      HasSum (fun k => MvPolynomial.eval (euclideanSpaceEquiv n (t • (ω : 𝔼))) (q k)) (v (t • ω)))
    {C : ℕ → ℝ} (hC : Summable C)
    (hCb : ∀ k (ω : unitSphere n),
      |MvPolynomial.eval (euclideanSpaceEquiv n (t • (ω : 𝔼))) (q k)| ≤ C k) :
    HasSum (fun k => (t ^ k) ^ 2 * ∫ ω, scalarSphereRestrict n (q k) ω ^ 2 ∂sphereMeasure n)
      (∫ ω, v (t • (ω : 𝔼)) ^ 2 ∂sphereMeasure n) := by
  have hval : ∀ (ω : unitSphere n) (k : ℕ),
      MvPolynomial.eval (euclideanSpaceEquiv n (t • (ω : 𝔼))) (q k) =
        t ^ k * scalarSphereRestrict n (q k) ω := fun ω k => by
    rw [map_smul,
      mvPolynomial_eval_smul_of_isHomogeneous ((mem_scalarHarmonicSubmodule _).1 (hq k)).1]
    rfl
  have hpt : ∀ ω : unitSphere n, Tendsto
      (fun N => ∑ k ∈ Finset.range N, t ^ k * scalarSphereRestrict n (q k) ω) atTop
        (𝓝 (v (t • (ω : 𝔼)))) := fun ω => by
    have h := hs ω
    simp only [hval] at h
    exact h.tendsto_sum_nat
  obtain ⟨M, hM⟩ : ∃ M, M = ∑' k, |C k| := ⟨_, rfl⟩
  have hbd : ∀ (N : ℕ) (ω : unitSphere n),
      |∑ k ∈ Finset.range N, t ^ k * scalarSphereRestrict n (q k) ω| ≤ M := fun N ω => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hM]
    refine le_trans ?_ (hC.abs.sum_le_tsum (Finset.range N) fun k _ => abs_nonneg _)
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← hval]
    exact (hCb k ω).trans (le_abs_self _)
  have hcont : ∀ N, Continuous fun ω : unitSphere n =>
      (∑ k ∈ Finset.range N, t ^ k * scalarSphereRestrict n (q k) ω) ^ 2 := fun N =>
    (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_scalarSphereRestrict (q k))).pow 2
  have hF : Tendsto (fun N => ∫ ω, (∑ k ∈ Finset.range N,
      t ^ k * scalarSphereRestrict n (q k) ω) ^ 2 ∂sphereMeasure n) atTop
        (𝓝 (∫ ω, v (t • (ω : 𝔼)) ^ 2 ∂sphereMeasure n)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M ^ 2)
      (fun N => (hcont N).aestronglyMeasurable) (integrable_const _)
      (fun N => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => (hpt ω).pow 2)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd N ω) 2
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun k => mul_nonneg (sq_nonneg _) (integral_nonneg fun ω => sq_nonneg _))]
  exact hF.congr fun N => integral_sq_sum_scalarSphereRestrict hq t N

/-- Integrability against `r^k dr` on `(0, ∞)`, as a set integral. -/
theorem integrableOn_Ioi_of_integrable_volumeIoiPow {k : ℕ} {g : ℝ → ℝ}
    (h : Integrable (fun r : Ioi (0 : ℝ) => g r) (Measure.volumeIoiPow k)) :
    IntegrableOn (fun r => r ^ k * g r) (Ioi 0) := by
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
  rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  refine h.congr (ae_of_all _ fun r => ?_)
  simp only [Function.comp_apply, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.2) _)]

/-- The pull-back of the indicator of the ball to the polar coordinates. -/
private theorem indicator_ball_smul (F : 𝔼 → ℝ) {r : ℝ} (hr0 : 0 < r) (ω : unitSphere n) :
    (ball (0 : 𝔼) 1).indicator F (r • (ω : 𝔼)) = if r < 1 then F (r • (ω : 𝔼)) else 0 := by
  have hnorm : ‖r • (ω : 𝔼)‖ = r := by
    rw [norm_smul, mem_unitSphere_iff.1 ω.2, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
  split_ifs with h1
  · exact indicator_of_mem (mem_ball_zero_iff.2 (hnorm.trans_lt h1)) _
  · exact indicator_of_notMem (fun h => h1 (hnorm ▸ mem_ball_zero_iff.1 h)) _

/-- **The ball integral in polar coordinates**: for `F` integrable on `B`, the profile
`r ↦ r^{n−1} 1_{r<1} ∫_{S^{n−1}} F(rω) dσ` is integrable on `(0, ∞)` and its integral is `∫_B F`. -/
theorem setIntegral_ball_eq_integral_Ioi (hn : 0 < n) {F : 𝔼 → ℝ}
    (hF : IntegrableOn F (ball (0 : 𝔼) 1)) :
    IntegrableOn (fun r => r ^ (n - 1) *
        (if r < 1 then ∫ ω, F (r • (ω : 𝔼)) ∂sphereMeasure n else 0)) (Ioi 0) ∧
      ∫ x in ball (0 : 𝔼) 1, F x = ∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
        (if r < 1 then ∫ ω, F (r • (ω : 𝔼)) ∂sphereMeasure n else 0) := by
  set G : 𝔼 → ℝ := (ball (0 : 𝔼) 1).indicator F
  have hG : Integrable G := (integrable_indicator_iff measurableSet_ball).2 hF
  have hG' : Integrable fun y : EuclideanPoint n => G ((euclideanSpaceEquiv n).symm y) := by
    refine (measurePreserving_euclideanSpaceEquiv.integrable_comp_emb
      (euclideanSpaceEquiv n).toHomeomorph.measurableEmbedding
      (g := fun y : EuclideanPoint n => G ((euclideanSpaceEquiv n).symm y))).1 ?_
    simpa [Function.comp_def] using hG
  have hprof : ∀ r : ℝ, 0 < r → ∫ ω, G ((euclideanSpaceEquiv n).symm
      (r • euclideanSpaceEquiv n ω)) ∂sphereMeasure n =
        if r < 1 then ∫ ω, F (r • (ω : 𝔼)) ∂sphereMeasure n else 0 := fun r hr0 => by
    simp only [← map_smul, ContinuousLinearEquiv.symm_apply_apply, G, indicator_ball_smul F hr0]
    split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · have h := ((integrable_iff_integrable_unitSphere_prod hn).1 hG').integral_prod_right
    refine (integrableOn_Ioi_of_integrable_volumeIoiPow (g := fun r => ∫ ω, G
      ((euclideanSpaceEquiv n).symm (r • euclideanSpaceEquiv n ω)) ∂sphereMeasure n)
        (by exact h)).congr_fun (fun r hr => ?_) measurableSet_Ioi
    simp only
    rw [hprof r hr]
  · rw [← integral_indicator measurableSet_ball]
    change ∫ x, G x = _
    have htr : ∫ y : 𝔼, G y = ∫ x, G ((euclideanSpaceEquiv n).symm x) := by
      rw [← integral_euclideanSpaceEquiv]; simp
    rw [htr, integral_eq_integral_Ioi_integral_unitSphere hn hG']
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [smul_eq_mul, hprof r hr]

/-- `∫₀¹ r^m dr = 1/(m + 1)`, as an integral over `(0, ∞)`, and the integrand is integrable. -/
theorem integral_Ioi_pow_ite_lt_one (m : ℕ) :
    IntegrableOn (fun r : ℝ => if r < 1 then r ^ m else 0) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), (if r < 1 then r ^ m else 0) = 1 / (m + 1) := by
  have he : (fun r : ℝ => if r < 1 then r ^ m else 0) = (Iio 1).indicator fun r => r ^ m := by
    funext r; simp [indicator, mem_Iio]
  have hset : Ioi (0 : ℝ) ∩ Iio 1 = Ioo 0 1 := Ioi_inter_Iio
  refine ⟨?_, ?_⟩
  · rw [he, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, inter_comm, hset]
    exact (continuous_pow m).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · rw [he, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm, hset, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    simp

/-- **The ball integral of the square through the components**: for a series of harmonics
`qₖ ∈ H_k` converging to `v` in `B`, normally on every `B̄(0, s)`, with `v² ` integrable on `B`,
`∫_B v² = ∑ₖ ‖qₖ‖²_{L²(σ)}/(n + 2k)`. -/
theorem hasSum_setIntegral_ball_sq (hn : 0 < n) {q : ℕ → MvPolynomial (Fin n) ℝ}
    (hq : ∀ k, q k ∈ scalarHarmonicSubmodule n k) {v : 𝔼 → ℝ}
    (hv : IntegrableOn (fun x => v x ^ 2) (ball (0 : 𝔼) 1))
    (hs : ∀ x ∈ ball (0 : 𝔼) 1,
      HasSum (fun k => MvPolynomial.eval (euclideanSpaceEquiv n x) (q k)) (v x))
    (hb : ∀ s < 1, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ x ∈ closedBall (0 : 𝔼) s,
      |MvPolynomial.eval (euclideanSpaceEquiv n x) (q k)| ≤ C k) :
    HasSum (fun k => (∫ ω, scalarSphereRestrict n (q k) ω ^ 2 ∂sphereMeasure n) / (n + 2 * k))
      (∫ x in ball (0 : 𝔼) 1, v x ^ 2) := by
  set c : ℕ → ℝ := fun k => ∫ ω, scalarSphereRestrict n (q k) ω ^ 2 ∂sphereMeasure n
  have hc0 : ∀ k, 0 ≤ c k := fun k => integral_nonneg fun ω => sq_nonneg _
  -- on each sphere of radius `r < 1`
  have hsph : ∀ r : ℝ, 0 < r → r < 1 → HasSum (fun k => (r ^ k) ^ 2 * c k)
      (∫ ω, v (r • (ω : 𝔼)) ^ 2 ∂sphereMeasure n) := fun r hr0 hr1 => by
    obtain ⟨C, hC, hCb⟩ := hb r hr1
    have hnorm : ∀ ω : unitSphere n, ‖r • (ω : 𝔼)‖ = r := fun ω => by
      rw [norm_smul, mem_unitSphere_iff.1 ω.2, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
    exact hasSum_integral_sq_sphere_of_hasSum hq
      (fun ω => hs _ (mem_ball_zero_iff.2 ((hnorm ω).trans_lt hr1))) hC
      (fun k ω => hCb k _ (mem_closedBall_zero_iff.2 (hnorm ω).le))
  obtain ⟨hΦ, hint⟩ := setIntegral_ball_eq_integral_Ioi (n := n) hn hv
  rw [hint]
  set f : ℕ → ℝ → ℝ := fun M r =>
    ∑ k ∈ Finset.range M, (if r < 1 then r ^ (n - 1 + 2 * k) else 0) * c k
  have hfi : ∀ M, IntegrableOn (f M) (Ioi 0) := fun M =>
    integrable_finsetSum _ fun k _ => (integral_Ioi_pow_ite_lt_one _).1.mul_const _
  have hfint : ∀ M, ∫ r in Ioi (0 : ℝ), f M r = ∑ k ∈ Finset.range M, c k / (n + 2 * k) := fun M => by
    rw [integral_finsetSum _ fun k _ => (integral_Ioi_pow_ite_lt_one _).1.mul_const _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_mul_const, (integral_Ioi_pow_ite_lt_one _).2]
    have : ((n - 1 + 2 * k : ℕ) : ℝ) + 1 = n + 2 * k := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; ring
  have hlim := integral_tendsto_of_tendsto_of_monotone hfi hΦ
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => monotone_nat_of_le_succ fun M => by
      have hr0 : (0 : ℝ) < r := hr
      simp only [f, Finset.sum_range_succ, le_add_iff_nonneg_right]
      exact mul_nonneg (by split_ifs <;> positivity) (hc0 M))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by
      have hr0 : (0 : ℝ) < r := hr
      by_cases h1 : r < 1
      · have h := ((hsph r hr0 h1).mul_left (r ^ (n - 1))).tendsto_sum_nat
        simp only [f, h1, ↓reduceIte]
        refine h.congr fun M => Finset.sum_congr rfl fun k _ => ?_
        rw [pow_add, ← pow_mul, mul_comm k 2]
        ring
      · simp only [f, h1, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
        exact tendsto_const_nhds)
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k => div_nonneg (hc0 k) (by positivity)]
  exact hlim.congr hfint

/-- **The expansion converges in `L²(B)`**, `n ≥ 2`: for `u` real harmonic in `B` with `u²`
integrable on `B`, the components `pₖ ∈ H_k` of `u` (`u = ∑ₖ pₖ` in `B`) satisfy
`∫_B (u − ∑_{k<M} pₖ)² → 0`. -/
theorem tendsto_setIntegral_ball_sub_sum_sq (hn : 2 ≤ n) {u : 𝔼 → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 1))
    (hv : IntegrableOn (fun x => u x ^ 2) (ball (0 : 𝔼) 1)) :
    ∃ p : ℕ → MvPolynomial (Fin n) ℝ, (∀ k, p k ∈ scalarHarmonicSubmodule n k) ∧
      (∀ x ∈ ball (0 : 𝔼) 1,
        HasSum (fun k => MvPolynomial.eval (euclideanSpaceEquiv n x) (p k)) (u x)) ∧
      Tendsto (fun M => ∫ x in ball (0 : 𝔼) 1, (u x - ∑ k ∈ Finset.range M,
        MvPolynomial.eval (euclideanSpaceEquiv n x) (p k)) ^ 2) atTop (𝓝 0) := by
  obtain ⟨p, hp, hs, hb⟩ := exists_hasSum_homogeneousHarmonic_unitBall hn hu
  refine ⟨p, hp, hs, ?_⟩
  set c : ℕ → ℝ := fun k =>
    (∫ ω, scalarSphereRestrict n (p k) ω ^ 2 ∂sphereMeasure n) / (n + 2 * k)
  have hc0 : ∀ k, 0 ≤ c k := fun k =>
    div_nonneg (integral_nonneg fun ω => sq_nonneg _) (by positivity)
  have hsum : Summable c := (hasSum_setIntegral_ball_sq (by omega) hp hv hs hb).summable
  set S : ℕ → 𝔼 → ℝ := fun M x => ∑ k ∈ Finset.range M,
    MvPolynomial.eval (euclideanSpaceEquiv n x) (p k)
  have hScont : ∀ M, Continuous (S M) := fun M =>
    continuous_finsetSum _ fun k _ =>
      (MvPolynomial.continuous_eval (p := p k)).comp (euclideanSpaceEquiv n).continuous
  have hN : ∀ M : ℕ, HasSum (fun k => if k < M then 0 else c k)
      (∫ x in ball (0 : 𝔼) 1, (u x - S M x) ^ 2) := fun M => by
    set q : ℕ → MvPolynomial (Fin n) ℝ := fun k => if k < M then 0 else p k
    have hq : ∀ k, q k ∈ scalarHarmonicSubmodule n k := fun k => by
      simp only [q]; split_ifs
      · exact zero_mem _
      · exact hp k
    have hqs : ∀ x ∈ ball (0 : 𝔼) 1, HasSum
        (fun k => MvPolynomial.eval (euclideanSpaceEquiv n x) (q k)) (u x - S M x) := fun x hx => by
      have h1 := hs x hx
      have h2 : HasSum (fun k => if k < M then MvPolynomial.eval (euclideanSpaceEquiv n x) (p k)
          else 0) (S M x) := by
        have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := Finset.range M)
          (f := fun k => if k < M then MvPolynomial.eval (euclideanSpaceEquiv n x) (p k) else 0)
          fun k hk => by simp only [Finset.mem_range] at hk; simp [hk]
        convert this using 1
        exact Finset.sum_congr rfl fun k hk => by simp [Finset.mem_range.1 hk]
      convert h1.sub h2 using 1
      funext k
      simp only [q]
      split_ifs <;> simp
    have hqb : ∀ s < 1, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ x ∈ closedBall (0 : 𝔼) s,
        |MvPolynomial.eval (euclideanSpaceEquiv n x) (q k)| ≤ C k := fun s hs1 => by
      obtain ⟨C, hC, hCb⟩ := hb s hs1
      refine ⟨C, hC, fun k x hx => ?_⟩
      simp only [q]
      split_ifs
      · simp only [map_zero, abs_zero]
        exact (abs_nonneg _).trans (hCb k x hx)
      · exact hCb k x hx
    have hint : IntegrableOn (fun x => (u x - S M x) ^ 2) (ball (0 : 𝔼) 1) := by
      obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : 𝔼) 1).exists_bound_of_continuousOn
        (hScont M).continuousOn
      have hmeas : AEStronglyMeasurable (fun x => (u x - S M x) ^ 2)
          (volume.restrict (ball (0 : 𝔼) 1)) :=
        ((hu.continuousOn.sub (hScont M).continuousOn).pow 2).aestronglyMeasurable
          measurableSet_ball
      refine Integrable.mono' ((hv.const_mul 2).add (integrableOn_const
        (measure_ball_lt_top).ne (C := 2 * K ^ 2))) hmeas
        (ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_)
      have hSx : |S M x| ≤ K := by
        have := hK x (ball_subset_closedBall hx)
        rwa [Real.norm_eq_abs] at this
      rw [Real.norm_eq_abs, abs_pow, sq_abs]
      have : (S M x) ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hSx 2
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (u x + S M x)]
    have h := hasSum_setIntegral_ball_sq (by omega) hq hint hqs hqb
    convert h using 1
    funext k
    simp only [c, q]
    split_ifs
    · simp [scalarSphereRestrict_apply]
    · rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_sum_nat_add c)
    (fun M => (hN M).nonneg fun k => by split_ifs <;> simp [hc0]) fun M => ?_
  refine le_of_eq ?_
  rw [← (hN M).tsum_eq, ← ((hN M).summable.sum_add_tsum_nat_add M)]
  have h0 : ∑ k ∈ Finset.range M, (if k < M then (0 : ℝ) else c k) = 0 :=
    Finset.sum_eq_zero fun k hk => by simp [Finset.mem_range.1 hk]
  rw [h0, zero_add]
  refine tsum_congr fun k => ?_
  simp

end CliffordAnalysis
