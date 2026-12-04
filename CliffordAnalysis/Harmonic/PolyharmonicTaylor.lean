/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.PolymonogenicRegularity

/-!
# The Taylor series of a polyharmonic function converges on the whole ball

A smooth `f : ℝⁿ → Cl_{0,n}`, `n ≥ 2`, with `Δᵐf = 0` on the Euclidean ball `B(0, R)` is the sum of
its Taylor series `∑ₖ Dᵏf(0)(x, …, x)/k!` at every `x ∈ B(0, R)`, in coordinates
(`hasSum_iteratedFDeriv_of_smoothLaplacian_iterate`).

## The argument

By Almansi's theorem (`exists_eq_almansiSum`) `f = ∑_{i<m} (−|x|²)ⁱ uᵢ` with `uᵢ` harmonic; each
coordinate of `uᵢ` is on `B(0, ρ)`, `ρ < R`, the sum of homogeneous harmonic polynomials
(`exists_hasSum_homogeneousHarmonic_ball`), so each coordinate of `f` is there a sum `∑ₖ Hₖ` of
homogeneous functions of degree `k`. Along the ray through `x` both `∑ₖ Hₖ(tx) = ∑ₖ tᵏHₖ(x)` and
the local Taylor series are power series in `t`, agreeing near `0`; so their coefficients agree
(`hasSum_iteratedFDeriv_of_hasSum_homogeneous`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

open ClassicalAnalysis

/-- **Along a ray, a homogeneous expansion is the Taylor series**: if `F` is analytic at `0` and
`F(tx) = ∑ₖ Hₖ(tx)` for `|t| ≤ 1`, the `Hₖ` homogeneous of degree `k`, then
`F(x) = ∑ₖ DᵏF(0)(x, …, x)/k!`. -/
theorem hasSum_iteratedFDeriv_of_hasSum_homogeneous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} (hF : AnalyticAt ℝ F 0) {H : ℕ → E → ℝ}
    (hH : ∀ k (t : ℝ) z, H k (t • z) = t ^ k * H k z) {x : E}
    (hs : ∀ t : ℝ, |t| ≤ 1 → HasSum (fun k => H k (t • x)) (F (t • x))) :
    HasSum (fun k => (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k F 0 (fun _ => x)) (F x) := by
  obtain ⟨p, r, hp⟩ := hF
  set a : ℕ → ℝ := fun k => H k x
  set b : ℕ → ℝ := fun k => (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k F 0 (fun _ => x)
  have hab : a = b := by
    refine eq_of_eventually_hasSum_pow_mul ?_
    have hcont : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun t : ℝ => t • x := continuous_id.smul continuous_const
      simpa using h.tendsto 0
    filter_upwards [hcont.eventually (Metric.eball_mem_nhds _ hp.r_pos),
      Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht ht1
    have ht1' : |t| ≤ 1 := by
      rw [mem_ball, Real.dist_eq, sub_zero] at ht1; exact ht1.le
    refine ⟨F (t • x), (hs t ht1').congr_fun fun k => by simp [a, hH, mul_comm], ?_⟩
    have := hp.hasSum_iteratedFDeriv ht
    rw [zero_add] at this
    refine this.congr_fun fun k => ?_
    have h1 := (iteratedFDeriv ℝ k F 0).map_smul_univ (fun _ => t) (fun _ => x)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    simp only [b, h1, smul_eq_mul]
    ring
  have h1 := hs 1 (by simp)
  simp only [one_smul] at h1
  rw [← hab]
  exact h1

/-- Shifting a series by `j` places, zeros in front. -/
theorem hasSum_shift {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    {a : ℕ → G} {s : G} (h : HasSum a s) (j : ℕ) :
    HasSum (fun k => if j ≤ k then a (k - j) else 0) s := by
  rw [← hasSum_nat_add_iff' j]
  have h0 : ∑ i ∈ Finset.range j, (if j ≤ i then a (i - j) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.1 hi]
  rw [h0, sub_zero]
  exact h.congr_fun fun k => by simp

theorem starConvex_euclideanBall {n : ℕ} {R : ℝ} (hR : 0 < R) :
    StarConvex ℝ 0 (euclideanBall (0 : EuclideanPoint n) R) := by
  intro y hy a b ha hb hab
  change euclideanNorm (a • (0 : EuclideanPoint n) + b • y - 0) < R
  have hy' : euclideanNorm y < R := by simpa [euclideanBall] using hy
  rw [smul_zero, zero_add, sub_zero, euclideanNorm_smul, abs_of_nonneg hb]
  nlinarith [euclideanNorm_nonneg y]

variable {n : ℕ}

/-- **The Taylor series of a polyharmonic function converges on the whole ball**, `n ≥ 2`: for
`f` smooth with `Δᵐf = 0` on the Euclidean ball `B(0, R)` and `|x| < R`,
`f(x) = ∑ₖ Dᵏf(0)(x, …, x)/k!`, in coordinates. -/
theorem hasSum_iteratedFDeriv_of_smoothLaplacian_iterate (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {m : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f (euclideanBall 0 R))
    (hm : ∀ y ∈ euclideanBall 0 R, (smoothLaplacian^[m] f) y = 0) {x : EuclideanPoint n}
    (hx : euclideanNorm x < R) :
    HasSum (fun k => (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k (cliffordCoordinates f) 0 (fun _ => x))
      (cliffordCoordinates f x) := by
  set Ω := euclideanBall (0 : EuclideanPoint n) R
  set e := euclideanSpaceEquiv n
  have hΩo : IsOpen Ω := isOpen_euclideanBall 0 R
  have hΩs : StarConvex ℝ 0 Ω := starConvex_euclideanBall hR
  have hmemΩ : ∀ y : EuclideanPoint n, euclideanNorm y < R → y ∈ Ω := fun y hy => by
    simpa [Ω, euclideanBall] using hy
  have h0 : (0 : EuclideanPoint n) ∈ Ω := hmemΩ 0 (by
    rw [show (0 : EuclideanPoint n) = e 0 from (map_zero e).symm, euclideanNorm_euclideanSpaceEquiv,
      norm_zero]; exact hR)
  -- analyticity
  have hA : AnalyticOnNhd ℝ (cliffordCoordinates f) Ω :=
    analyticOnNhd_cliffordCoordinates_of_smoothDirac_iterate hn hΩo hf
      ((smoothLaplacian_iterate_eqOn_zero_iff hΩo hf m).1 hm)
  -- Almansi
  obtain ⟨u, hu, hfu⟩ := exists_eq_almansiSum (by omega) hΩo hΩs m hf hm
  -- a radius between `|x|` and `R`
  set ρ := (euclideanNorm x + R) / 2
  have hxρ : euclideanNorm x < ρ := by simp only [ρ]; linarith
  have hρR : ρ < R := by simp only [ρ]; linarith
  have hρ : 0 < ρ := lt_of_le_of_lt (euclideanNorm_nonneg x) hxρ
  have hBΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆ e ⁻¹' Ω := fun y hy => by
    refine hmemΩ _ ?_
    rw [euclideanNorm_euclideanSpaceEquiv]
    exact lt_of_le_of_lt (by simpa using hy) hρR
  refine Pi.hasSum.2 fun s => ?_
  -- the harmonic expansions of the coordinates of the `uᵢ`
  have hexp : ∀ i, ∃ p : ℕ → MvPolynomial (Fin n) ℝ, (∀ k, (p k).IsHomogeneous k) ∧
      ∀ i' , i' = i → i < m → ∀ y : EuclideanSpace ℝ (Fin n), y ∈ ball 0 ρ →
        HasSum (fun k => MvPolynomial.eval (e y) (p k)) (cliffordCoordinates (u i) (e y) s) := by
    intro i
    by_cases him : i < m
    · obtain ⟨hus, hul⟩ := hu i him
      have hH : InnerProductSpace.HarmonicOnNhd (fun y => cliffordCoordinatesL2 (u i) y s)
          (ball 0 ρ) := fun y hy =>
        (harmonicAt_of_smoothLaplacian_eqOn_zero (hus.of_le (by simp)) hΩo
          (fun z hz => hul z hz) (hBΩ (ball_subset_closedBall hy))).comp_CLM
          (ContinuousLinearMap.proj s)
      have hc : ContinuousOn (fun y => cliffordCoordinatesL2 (u i) y s) (closedBall 0 ρ) :=
        fun y hy => ((continuous_apply s).continuousAt.comp
          ((hus.continuousOn.continuousAt (hΩo.mem_nhds (hBΩ hy))).comp
            e.continuous.continuousAt)).continuousWithinAt
      obtain ⟨p, hp, hsum, -⟩ := exists_hasSum_homogeneousHarmonic_ball hn hρ hc hH
      refine ⟨p, fun k => ((mem_scalarHarmonicSubmodule _).1 (hp k)).1, fun _ _ _ y hy => ?_⟩
      have h := hsum y hy
      simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, sub_zero] at h
      simpa only [e, cliffordCoordinates_apply] using h
    · exact ⟨fun _ => 0, fun _ => MvPolynomial.isHomogeneous_zero _ _ _, fun _ _ h => absurd h him⟩
  choose p hp hpsum using hexp
  set H : ℕ → EuclideanPoint n → ℝ := fun k z => ∑ i ∈ Finset.range m,
    if 2 * i ≤ k then (-euclideanNormSq z) ^ i * MvPolynomial.eval z (p i (k - 2 * i)) else 0
  have hHhom : ∀ k (t : ℝ) z, H k (t • z) = t ^ k * H k z := fun k t z => by
    simp only [H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hik
    · rw [mvPolynomial_eval_smul_of_isHomogeneous (hp i _)]
      have hsq : euclideanNormSq (t • z) = t ^ 2 * euclideanNormSq z := by
        simp [euclideanNormSq, Finset.mul_sum, mul_pow]
      rw [hsq, show -(t ^ 2 * euclideanNormSq z) = t ^ 2 * -euclideanNormSq z by ring, mul_pow,
        ← pow_mul]
      rw [show t ^ k = t ^ (2 * i) * t ^ (k - 2 * i) by rw [← pow_add, Nat.add_sub_cancel' hik]]
      ring
    · simp
  have hFA : AnalyticAt ℝ (fun z => cliffordCoordinates f z s) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s).analyticAt _
      |>.comp (hA 0 h0)
  have hT := hasSum_iteratedFDeriv_of_hasSum_homogeneous hFA hHhom (x := x) fun t ht => by
    have htx : euclideanNorm (t • x) < ρ := by
      rw [euclideanNorm_smul]
      calc |t| * euclideanNorm x ≤ 1 * euclideanNorm x :=
            mul_le_mul_of_nonneg_right ht (euclideanNorm_nonneg x)
        _ < ρ := by rw [one_mul]; exact hxρ
    have hy : e.symm (t • x) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ := by
      rw [mem_ball_zero_iff, ← euclideanNorm_euclideanSpaceEquiv, ContinuousLinearEquiv.apply_symm_apply]
      exact htx
    have hfx : cliffordCoordinates f (t • x) s = ∑ i ∈ Finset.range m,
        (-euclideanNormSq (t • x)) ^ i * cliffordCoordinates (u i) (t • x) s := by
      rw [cliffordCoordinates_apply, hfu _ (hmemΩ _ (htx.trans hρR)), almansiSum, map_sum]
      simp [cliffordCoordinates_apply]
    rw [hfx]
    refine hasSum_sum fun i hi => ?_
    have h1 := (hpsum i i rfl (Finset.mem_range.1 hi) _ hy).mul_left ((-euclideanNormSq (t • x)) ^ i)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    have h2 := hasSum_shift h1 (2 * i)
    refine h2.congr_fun fun k => ?_
    split_ifs <;> rfl
  refine hT.congr_fun fun k => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s).iteratedFDeriv_comp_left
    ((hA 0 h0).contDiffAt (n := k)) (le_refl (k : WithTop ℕ∞))
  rw [show (fun z => cliffordCoordinates f z s) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s) ∘
        cliffordCoordinates f from rfl, this]
  rfl

end CliffordAnalysis
