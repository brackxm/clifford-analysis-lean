/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Bergman.Density
import CliffordAnalysis.Bergman.Kernel

/-!
# The Bergman kernel reproduces the whole Bergman space

[BDS82, 29.7.3, p. 234]: for every `f ∈ ML²(B(0,1))`, represented by `g` monogenic in the open ball,
`g(t) = ∫_{B(0,1)} 𝔅_t(x) g(x) dx`. `cliffordCoordinatesL2_eq_setIntegral_bergmanKernel` proves this
for `g` monogenic beyond the closed ball; the Taylor partial sums `Sₙ` of `g` are entire, converge to
`g` at `t`, and converge to `g` in `L²(B(0,1))` (`tendsto_ballPolynomialL2_taylor`), hence in `L¹`
there, while the kernel `𝔅_t` is bounded on the ball.

## Main results

* `integral_norm_le_norm_mul_sqrt` — `∫_{B(0,1)} ‖F‖ ≤ ‖F‖ vol(B(0,1))^{1/2}` for `F ∈ L²`.
* `exists_bound_bergmanKernel` — `𝔅_t` is continuous and bounded on the closed ball.
* `cliffordCoordinatesL2_eq_setIntegral_bergmanKernel_of_mem_bergmanSpace` — **the reproducing formula
  on `ML²(B(0,1))`**, `n ≥ 3`.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Metric

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **`L²` controls `L¹` on the ball**: `∫_{B(0,1)} ‖F‖ ≤ ‖F‖ vol(B(0,1))^{1/2}`. -/
theorem integral_norm_le_norm_mul_sqrt (F : CliffordUnitBallL2 n) :
    ∫ y, ‖F y‖ ∂(volume.restrict (ball (0 : 𝔼) 1)) ≤
      ‖F‖ * (volume.real (ball (0 : 𝔼) 1)) ^ (1 / 2 : ℝ) := by
  set μ := volume.restrict (ball (0 : 𝔼) 1)
  have hμ : μ Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := 1) (q := 2) one_le_two
    (Lp.aestronglyMeasurable F)
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable F), ← eLpNorm_one_eq_lintegral_enorm,
    Lp.norm_def]
  have hne : eLpNorm (F : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) 2 μ * μ Set.univ ^
      (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_lt_top F).ne (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμ.ne)
  refine (ENNReal.toReal_mono hne h).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Measure.restrict_apply_univ, measureReal_def]
  norm_num
  all_goals first | exact Or.inl rfl | exact Lp.aestronglyMeasurable F

/-- The sup norm of Clifford coordinates is at most their Euclidean norm. -/
theorem norm_le_norm_cliffordCoordinatesEuclideanEquiv (v : EuclideanCliffordCoordinates n) :
    ‖v‖ ≤ ‖cliffordCoordinatesEuclideanEquiv n v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun S =>
    PiLp.norm_apply_le (cliffordCoordinatesEuclideanEquiv n v) S

/-- **The Bergman kernel is continuous and bounded on the closed ball**, `n ≥ 3`, `0 ≤ s < 1`. -/
theorem exists_bound_bergmanKernel (hn : 3 ≤ n) (ω₀ : unitSphere n)
    {M : ℕ → CliffordPolynomial n} (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1) :
    ∃ K, ContinuousOn (fun x => euclideanCliffordCoordinateEquiv n (bergmanKernel n M s x))
        {x | ‖(euclideanSpaceEquiv n).symm x‖ ≤ 1} ∧
      ∀ x, ‖(euclideanSpaceEquiv n).symm x‖ ≤ 1 →
        ‖euclideanCliffordCoordinateEquiv n (bergmanKernel n M s x)‖ ≤ K := by
  obtain ⟨Bk, hB0, hcB, hBk⟩ := exists_bergmanKernel_bound hn ω₀ hs0 hs
  set E := euclideanCliffordCoordinateEquiv n
  have hb : ∀ (k : ℕ) x, ‖(euclideanSpaceEquiv n).symm x‖ ≤ 1 →
      ‖((2 * k + n : ℝ) * s ^ k) • E (cliffordConj (cliffordPolynomialRealize n (M k) x))‖ ≤
        (2 * k + n : ℝ) * s ^ k * Bk k := fun k x hx => by
    have h := norm_cliffordConj_realize_le hn ω₀ hM hMK hBk k _ hx
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hE : (fun x => E (bergmanKernel n M s x)) = fun x => ∑' k : ℕ, ((2 * k + n : ℝ) * s ^ k) •
      E (cliffordConj (cliffordPolynomialRealize n (M k) x)) := by
    funext x
    rw [bergmanKernel, LinearEquiv.apply_symm_apply]
  refine ⟨∑' k : ℕ, (2 * k + n : ℝ) * s ^ k * Bk k, ?_, fun x hx => ?_⟩
  · rw [hE]
    refine continuousOn_tsum (fun k => ?_) hcB fun k x hx => hb k x hx
    have hc : Continuous (cliffordCoordinates (cliffordPolynomialRealize n (M k))) :=
      (cliffordSmooth_iff.1 (cliffordPolynomialRealize_smooth _)).continuous
    refine ((((cliffordConjCoord n).continuous.comp hc).const_smul
      ((2 * k + n : ℝ) * s ^ k)).continuousOn).congr fun x _ => ?_
    simp [E, cliffordCoordinates_apply, cliffordConjCoord_apply]
  · rw [congrFun hE x]
    exact tsum_of_norm_bounded hcB.hasSum fun k => hb k x hx

/-- The Taylor partial sums of a monogenic function are monogenic polynomials on all of `ℝⁿ`. -/
theorem cliffordContDiffOn_smoothDirac_realize_sum {Q : ℕ → CliffordPolynomial n}
    (hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule n k) (c : ℕ → ℝ) (N : ℕ) :
    CliffordContDiffOn 2 (cliffordPolynomialRealize n (∑ k ∈ Finset.range N, c k • Q k))
        Set.univ ∧
      Set.EqOn (smoothDirac (cliffordPolynomialRealize n (∑ k ∈ Finset.range N, c k • Q k))) 0
        Set.univ :=
  ⟨(cliffordSmooth_iff.1 (cliffordPolynomialRealize_smooth _)).contDiffOn.of_le (by simp),
    fun x _ => by
      have hz : ∀ k, polynomialDirac (Q k) = 0 := fun k =>
        ((mem_homogeneousMonogenicSubmodule _).1 (hQ k)).2
      rw [smoothDirac_cliffordPolynomialRealize, ← polynomialDiracLinearMap_apply, map_sum]
      simp [hz]⟩

/-- **The Bergman kernel reproduces every element of the Bergman space** [BDS82, 29.7.3, p. 234],
`n ≥ 3`: for `f ∈ ML²(B(0,1))` represented by `g`, monogenic in the open ball, `ω₀ ∈ S^{n−1}`,
`Mₖ ∈ M_k` restricting to `K_k(·, ω₀)` and `0 ≤ s < 1`, `g(sω₀) = ∫_{B(0,1)} 𝔅(x) g(x) dx`, in
coordinates. The Taylor partial sums `Sₙ` satisfy it (`cliffordCoordinatesL2_eq_setIntegral_bergmanKernel`
on `ℝⁿ`); `Sₙ(sω₀) → g(sω₀)`, and `‖∫ 𝔅 (Sₙ − g)‖ ≤ ‖·‖ K ∫_{B(0,1)} ‖Sₙ − g‖ → 0`, `K` a bound for `𝔅` on
the ball, since `Sₙ → g` in `L²` (`tendsto_ballPolynomialL2_taylor`, `integral_norm_le_norm_mul_sqrt`). -/
theorem cliffordCoordinatesL2_eq_setIntegral_bergmanKernel_of_mem_bergmanSpace (hn : 3 ≤ n)
    {f : CliffordUnitBallL2 n} {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : CliffordContDiffOn 2 g (unitBallPoint n)) (hD : Set.EqOn (smoothDirac g) 0 (unitBallPoint n))
    (hfg : (f : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
      ballCoordinates g)
    (ω₀ : unitSphere n) {M : ℕ → CliffordPolynomial n}
    (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1) :
    cliffordCoordinatesL2 g (s • (ω₀ : 𝔼)) = ∫ x in euclideanBall 0 1,
      euclideanCliffordCoordinateEquiv n (bergmanKernel n M s x * g x) := by
  have hn2 : 2 ≤ n := by omega
  set e := euclideanSpaceEquiv n
  set E := euclideanCliffordCoordinateEquiv n
  set E₂ := cliffordCoordinatesEuclideanEquiv n
  have hmp := measurePreserving_euclideanSpaceEquiv (n := n)
  have hme := e.toHomeomorph.measurableEmbedding
  have hB : ball (0 : 𝔼) 1 ⊆ e ⁻¹' unitBallPoint n := by rw [preimage_unitBallPoint]
  have h0 : e (0 : 𝔼) ∈ unitBallPoint n := hB (mem_ball_self one_pos)
  choose Q hQ hQT using fun k =>
    exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn2 isOpen_unitBallPoint hg hD h0 k
  set S : ℕ → CliffordPolynomial n := fun N => ∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ • Q k
  have ht : s • (ω₀ : 𝔼) ∈ ball (0 : 𝔼) 1 := by
    rw [mem_ball_zero_iff, norm_smul, mem_unitSphere_iff.1 ω₀.2, mul_one, Real.norm_of_nonneg hs0]
    exact hs
  -- the left side
  have hL : Tendsto (fun N => cliffordCoordinatesL2 (cliffordPolynomialRealize n (S N))
      (s • (ω₀ : 𝔼))) atTop (𝓝 (cliffordCoordinatesL2 g (s • (ω₀ : 𝔼)))) := by
    refine (hasSum_cliffordTaylorTerm_of_ball_subset hn2 isOpen_unitBallPoint hg hD hB
      ht).tendsto_sum_nat.congr fun N => ?_
    simp only [S, sub_zero, ← hQT, cliffordCoordinatesL2, cliffordCoordinates_apply, map_sum,
      map_smul, Finset.sum_apply, Pi.smul_apply]
  -- the right side
  obtain ⟨K, hKc, hKb⟩ := exists_bound_bergmanKernel hn ω₀ hM hMK hs0 hs
  have hsubT : euclideanBall (0 : EuclideanPoint n) 1 ⊆ {x | ‖e.symm x‖ ≤ 1} := fun x hx => by
    have : e.symm x ∈ ball (0 : 𝔼) 1 := by
      rw [← preimage_euclideanBall_zero_one]; simpa [e] using hx
    exact le_of_lt (mem_ball_zero_iff.1 this)
  have hΩball : euclideanBall (0 : EuclideanPoint n) 1 ⊆ unitBallPoint n := fun x hx => by
    simpa [unitBallPoint, euclideanBall] using hx
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hKb 0 (by simp))
  -- integrability of `𝔅 h` for `h` continuous on the ball with `‖h‖` integrable there
  have hint : ∀ h : EuclideanPoint n → EuclideanCliffordAlgebra n,
      ContinuousOn (cliffordCoordinates h) (unitBallPoint n) →
      IntegrableOn (fun x => ‖E (h x)‖) (euclideanBall 0 1) →
      IntegrableOn (fun x => E (bergmanKernel n M s x * h x)) (euclideanBall 0 1) := fun h hc hi => by
    have hcont : ContinuousOn (fun x => E (bergmanKernel n M s x * h x)) (euclideanBall 0 1) := by
      have h2 := (cliffordMulCoord n).isBoundedBilinearMap.continuous.comp_continuousOn
        ((hKc.mono hsubT).prodMk (hc.mono hΩball))
      refine h2.congr fun x _ => ?_
      simp [E, cliffordCoordinates_apply, cliffordMulCoord_apply]
    refine (hi.const_mul (‖cliffordMulCoord n‖ * K)).mono'
      (hcont.aestronglyMeasurable (measurableSet_euclideanBall _ _))
      ((ae_restrict_iff' (measurableSet_euclideanBall _ _)).2 (Eventually.of_forall fun x hx => ?_))
    rw [← cliffordMulCoord_apply]
    refine ((cliffordMulCoord n).le_opNorm₂ _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hKb x (hsubT hx))
      (cliffordMulCoord n).opNorm_nonneg) (norm_nonneg _)
  -- `‖F‖` integrable for a class, transported
  have hnormint : ∀ (F : CliffordUnitBallL2 n) (h : EuclideanPoint n → EuclideanCliffordAlgebra n),
      ContinuousOn (cliffordCoordinates h) (unitBallPoint n) →
      (F : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
        ballCoordinates h →
      IntegrableOn (fun x => ‖E₂ (E (h x))‖) (euclideanBall 0 1) ∧
        ∫ x in euclideanBall 0 1, ‖E₂ (E (h x))‖ = ∫ y, ‖F y‖ ∂(volume.restrict (ball (0 : 𝔼) 1)) :=
    fun F h _ hF => by
      have : IsFiniteMeasure (volume.restrict (ball (0 : 𝔼) 1)) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      have hFi : Integrable (fun y => ‖F y‖) (volume.restrict (ball (0 : 𝔼) 1)) :=
        ((Lp.memLp F).integrable one_le_two).norm
      have hae : (fun y => ‖F y‖) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
          fun y => ‖E₂ (E (h (e y)))‖ := by
        filter_upwards [hF] with y hy
        rw [hy]
        simp [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply, E, E₂, e]
      constructor
      · have h2 := hFi.congr hae
        rw [← preimage_euclideanBall_zero_one] at h2
        exact (hmp.integrableOn_comp_preimage hme).1 h2
      · rw [integral_congr_ae hae, ← preimage_euclideanBall_zero_one,
          ← hmp.setIntegral_preimage_emb hme]
  have hgc : ContinuousOn (cliffordCoordinates g) (unitBallPoint n) := hg.continuousOn
  have hSc : ∀ N, ContinuousOn (cliffordCoordinates (cliffordPolynomialRealize n (S N)))
      (unitBallPoint n) := fun N =>
    (cliffordSmooth_iff.1 (cliffordPolynomialRealize_smooth _)).continuous.continuousOn
  have hsup : ∀ v : EuclideanCliffordCoordinates n, ‖v‖ ≤ ‖E₂ v‖ :=
    norm_le_norm_cliffordCoordinatesEuclideanEquiv
  have hgi : IntegrableOn (fun x => ‖E (g x)‖) (euclideanBall 0 1) :=
    (hnormint f g hgc hfg).1.mono' (hgc.mono hΩball |>.norm.aestronglyMeasurable
      (measurableSet_euclideanBall _ _) |>.congr (Eventually.of_forall fun x => by
        simp [cliffordCoordinates_apply, E]))
      (Eventually.of_forall fun x => by rw [norm_norm]; exact hsup _)
  have hSi : ∀ N, IntegrableOn (fun x => ‖E (cliffordPolynomialRealize n (S N) x)‖)
      (euclideanBall 0 1) := fun N =>
    (hnormint _ _ (hSc N) (ballPolynomialL2_ae_eq (S N))).1.mono'
      ((hSc N).mono hΩball |>.norm.aestronglyMeasurable (measurableSet_euclideanBall _ _)
        |>.congr (Eventually.of_forall fun x => by simp [cliffordCoordinates_apply, E]))
      (Eventually.of_forall fun x => by rw [norm_norm]; exact hsup _)
  have hlim := tendsto_ballPolynomialL2_taylor hn2 hg hD hfg hQ hQT
  have hR : Tendsto (fun N => ∫ x in euclideanBall 0 1,
      E (bergmanKernel n M s x * cliffordPolynomialRealize n (S N) x)) atTop
      (𝓝 (∫ x in euclideanBall 0 1, E (bergmanKernel n M s x * g x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ N, ‖(∫ x in euclideanBall 0 1,
        E (bergmanKernel n M s x * cliffordPolynomialRealize n (S N) x)) -
        ∫ x in euclideanBall 0 1, E (bergmanKernel n M s x * g x)‖ ≤
        ‖cliffordMulCoord n‖ * K * (‖ballPolynomialL2 n (S N) - f‖ *
          (volume.real (ball (0 : 𝔼) 1)) ^ (1 / 2 : ℝ)) := fun N => by
      set h : EuclideanPoint n → EuclideanCliffordAlgebra n :=
        fun x => cliffordPolynomialRealize n (S N) x - g x
      have hhc : ContinuousOn (cliffordCoordinates h) (unitBallPoint n) := by
        refine ((hSc N).sub hgc).congr fun x _ => ?_
        simp [h, cliffordCoordinates_apply]
      have hrep : ((ballPolynomialL2 n (S N) - f : CliffordUnitBallL2 n) :
          𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
          ballCoordinates h := by
        filter_upwards [Lp.coeFn_sub (ballPolynomialL2 n (S N)) f, ballPolynomialL2_ae_eq (S N), hfg]
          with y h₁ h₂ h₃
        rw [h₁, Pi.sub_apply, h₂, h₃]
        simp [h, ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply]
      obtain ⟨hhi, hheq⟩ := hnormint _ h hhc hrep
      rw [← integral_sub (hint _ (hSc N) (hSi N)) (hint g hgc hgi)]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ x in euclideanBall 0 1, ‖E (bergmanKernel n M s x * cliffordPolynomialRealize n (S N) x) -
            E (bergmanKernel n M s x * g x)‖
          ≤ ∫ x in euclideanBall 0 1, ‖cliffordMulCoord n‖ * K * ‖E₂ (E (h x))‖ := by
            refine setIntegral_mono_on ((hint _ (hSc N) (hSi N)).sub (hint g hgc hgi)).norm
              (hhi.const_mul _) (measurableSet_euclideanBall _ _) fun x hx => ?_
            rw [← map_sub, ← mul_sub, ← cliffordMulCoord_apply]
            refine ((cliffordMulCoord n).le_opNorm₂ _ _).trans ?_
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hKb x (hsubT hx))
              (cliffordMulCoord n).opNorm_nonneg) (hsup _) (norm_nonneg _)
              (mul_nonneg (cliffordMulCoord n).opNorm_nonneg hK0)
        _ = ‖cliffordMulCoord n‖ * K * ∫ y, ‖(ballPolynomialL2 n (S N) - f : CliffordUnitBallL2 n) y‖
            ∂(volume.restrict (ball (0 : 𝔼) 1)) := by rw [integral_const_mul, hheq]
        _ ≤ _ := mul_le_mul_of_nonneg_left (integral_norm_le_norm_mul_sqrt _)
            (mul_nonneg (cliffordMulCoord n).opNorm_nonneg hK0)
    refine squeeze_zero (fun N => norm_nonneg _) hbound ?_
    have h1 := ((tendsto_iff_norm_sub_tendsto_zero.1 hlim).mul_const
      ((volume.real (ball (0 : 𝔼) 1)) ^ (1 / 2 : ℝ))).const_mul (‖cliffordMulCoord n‖ * K)
    rw [zero_mul, mul_zero] at h1
    exact h1
  -- conclude
  have hpoly : ∀ N, cliffordCoordinatesL2 (cliffordPolynomialRealize n (S N)) (s • (ω₀ : 𝔼)) =
      ∫ x in euclideanBall 0 1, E (bergmanKernel n M s x * cliffordPolynomialRealize n (S N) x) :=
    fun N => cliffordCoordinatesL2_eq_setIntegral_bergmanKernel hn isOpen_univ
      (cliffordContDiffOn_smoothDirac_realize_sum hQ _ N).1
      (cliffordContDiffOn_smoothDirac_realize_sum hQ _ N).2 (R := 2) one_lt_two
      (fun _ _ => Set.mem_univ _) ω₀ hM hMK hs0 hs
  exact tendsto_nhds_unique hL (hR.congr fun N => (hpoly N).symm)

end CliffordAnalysis
