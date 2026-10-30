/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Harmonic.PoissonRepresentation
public import CliffordAnalysis.Harmonic.MonogenicTaylor
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Expansion in spherical harmonics and monogenics on the whole ball

A function harmonic on the open unit ball and continuous on its closure is the sum of homogeneous
harmonic polynomials on the whole ball, the Poisson kernel being expanded in zonal harmonics
(`Spherical/Poisson.lean`). Applied to the coordinates of a monogenic function, and compared along
rays with the local Taylor expansion (`Harmonic/MonogenicTaylor.lean`), this makes the Taylor series
into spherical monogenics converge on every ball in the domain — [DSS92, II.1.6.3, Theorem 1, p. 187]
and [BDS82, 11.3, p. 71].

## Main results

* `exists_integral_zonalKernel_mul_eq` — the Poisson integral of a continuous `f` is
  `∑ₖ rᵏ ∫ Z_k(ω, η) f(ω) dσ(ω)` (`hasSum_integral_zonalKernel_mul`, `Spherical/Poisson.lean`), and
  the `k`-th term is the restriction of a homogeneous harmonic polynomial of degree `k`.
* `exists_hasSum_homogeneousHarmonic`, `exists_hasSum_homogeneousHarmonic_ball` — **expansion in
  spherical harmonics**: `u` harmonic in `B(c, R)` and continuous on its closure is `∑ₖ pₖ(x − c)`
  there, `pₖ ∈ H_k`, normally convergent on every smaller closed ball.
* `eq_of_eventually_hasSum_pow_mul` — the coefficients of a one-variable power series are determined
  by its sums near `0`.
* `exists_homogeneousHarmonic_eq_cliffordTaylorTerm` — in each coordinate of a monogenic `f`, the
  expansion in spherical harmonics is the Taylor series.
* `hasSum_cliffordTaylorTerm_of_closedBall_subset` — **expansion in spherical monogenics on the whole
  ball**: for `f` monogenic on a neighbourhood of `B̄(y₀, R)`,
  `f(x) = ∑ₖ D^k f(y₀)(x − y₀, …, x − y₀)/k!` for every `x ∈ B(y₀, R)`, each term in `M_k`.
* `hasSum_cliffordTaylorTerm_of_ball_subset` — the same on the largest ball: `B(y₀, R) ⊆ Ω`
  suffices.
* `exists_summable_norm_cliffordTaylorTerm_le` — **normal convergence**: on `B̄(y₀, ρ)`, `ρ < R`, the
  terms are bounded by a summable sequence.
* `tendstoLocallyUniformlyOn_cliffordTaylorTerm` — the partial sums converge locally uniformly on
  `B(y₀, R)`: monogenic polynomials are dense in the monogenic functions on a ball
  (`exists_polynomialMonogenic_norm_sub_lt_of_ball`, about the origin) [BDS82, 16.5].
* `tendstoLocallyUniformly_cliffordTaylorTerm_of_entire`, `exists_polynomialMonogenic_norm_sub_lt_of_entire`
  — **for an entire monogenic function, on all of `ℝⁿ`** [BDS82, 16.4–16.5]: the monogenic polynomials
  approximate it uniformly on every compact set.

## What is not here

The Laurent expansion outside a ball, in outer spherical monogenics, is `Harmonic/OuterExpansion.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The zonal projection `η ↦ ∫ Z_k(ω, η) f(ω) dσ(ω)` of a continuous `f` is the restriction of a
homogeneous harmonic polynomial of degree `k`. -/
theorem exists_integral_zonalKernel_mul_eq (k : ℕ) {f : unitSphere n → ℝ} (hf : Continuous f) :
    ∃ p ∈ scalarHarmonicSubmodule n k, ∀ η,
      ∫ ω, zonalKernel n k ω η * f ω ∂sphereMeasure n = scalarSphereRestrict n p η := by
  set fL : Lp ℝ 2 (sphereMeasure n) := ContinuousMap.toLp (E := ℝ) 2 (sphereMeasure n) ℝ ⟨f, hf⟩
  obtain ⟨p, hp, hpY⟩ := exists_sphericalHarmonicEval_eq k
    ⟨sphericalHarmonicProjection n k fL, sphericalHarmonicProjection_mem k fL⟩
  refine ⟨p, hp, fun η => ?_⟩
  rw [← hpY, ← integral_zonalKernel_mul]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (μ := sphereMeasure n) (𝕜 := ℝ)
    (⟨f, hf⟩ : C(unitSphere n, ℝ))] with ω hω
  rw [zonalKernel_comm, hω]
  rfl

/-- Every point is `‖x‖ η` with `η` on the sphere, `1 ≤ n`. -/
theorem exists_eq_norm_smul_unitSphere (hn : 1 ≤ n) (x : 𝔼) :
    ∃ η : unitSphere n, x = ‖x‖ • (η : 𝔼) := by
  by_cases hx0 : x = 0
  · refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩, ?_⟩
    simp [hx0]
  · have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
    refine ⟨⟨‖x‖⁻¹ • x, by simp [norm_smul, hnorm]⟩, ?_⟩
    simp [smul_smul, hnorm]

/-- **The expansion of a harmonic function in spherical harmonics on the whole ball**, `n ≥ 2`:
a function harmonic in `B(0, 1)` and continuous on the closed ball is `u = ∑ₖ pₖ` on `B(0, 1)`,
`pₖ` homogeneous harmonic polynomials of degree `k` — the Poisson kernel expanded in zonal
harmonics — and the series converges normally on every smaller closed ball:
`|pₖ(x)| ≤ ρᵏ Z_k(η, η) sup |u| σ(S^{n−1})` for `‖x‖ ≤ ρ`. -/
theorem exists_hasSum_homogeneousHarmonic (hn : 2 ≤ n) {u : 𝔼 → ℝ}
    (hc : ContinuousOn u (closedBall 0 1)) (hu : InnerProductSpace.HarmonicOnNhd u (ball 0 1)) :
    ∃ p : ℕ → MvPolynomial (Fin n) ℝ, (∀ k, p k ∈ scalarHarmonicSubmodule n k) ∧
      (∀ x ∈ ball (0 : 𝔼) 1,
        HasSum (fun k => MvPolynomial.eval (euclideanSpaceEquiv n x) (p k)) (u x)) ∧
      (∀ ρ < 1, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ x ∈ closedBall (0 : 𝔼) ρ,
        |MvPolynomial.eval (euclideanSpaceEquiv n x) (p k)| ≤ C k) ∧
      ∀ M, (∀ ω : unitSphere n, |u ω| ≤ M) → ∀ k (x : 𝔼),
        |MvPolynomial.eval (euclideanSpaceEquiv n x) (p k)| ≤
          ‖x‖ ^ k * (Module.finrank ℝ (sphericalHarmonicLp n k) * M) := by
  set f : unitSphere n → ℝ := fun ω => u ω
  have hf : Continuous f := hc.comp_continuous continuous_subtype_val fun ω => sphere_subset_closedBall ω.2
  choose p hp hpY using fun k => exists_integral_zonalKernel_mul_eq k hf
  have hpolar : ∀ (x : 𝔼) (η : unitSphere n), x = ‖x‖ • (η : 𝔼) → ∀ k,
      MvPolynomial.eval (euclideanSpaceEquiv n x) (p k) =
        ‖x‖ ^ k * ∫ ω, zonalKernel n k ω η * f ω ∂sphereMeasure n := fun x η hxη k => by
    have hex : euclideanSpaceEquiv n x = ‖x‖ • euclideanSpaceEquiv n η := by
      conv_lhs => rw [hxη]
      rw [map_smul]
    rw [hpY, scalarSphereRestrict_apply, hex,
      mvPolynomial_eval_smul_of_isHomogeneous ((mem_scalarHarmonicSubmodule _).1 (hp k)).1]
  refine ⟨p, hp, fun x hx => ?_, fun ρ hρ => ?_, fun M hM k x => ?_⟩
  · obtain ⟨η, hxη⟩ := exists_eq_norm_smul_unitSphere (by omega) x
    have hr : |‖x‖| < 1 := by rw [abs_norm]; simpa using hx
    have h := hasSum_integral_zonalKernel_mul hn hf η hr
    rw [← poissonIntegral_smul, ← hxη, ← eq_poissonIntegral_of_harmonicOnNhd hn hc hu hx] at h
    exact h.congr_fun fun k => hpolar x η hxη k
  · obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    obtain ⟨η₀, -⟩ := exists_eq_norm_smul_unitSphere (by omega) (0 : 𝔼)
    set ρ' := max ρ 0
    have hρ' : |ρ'| < 1 := by rw [abs_of_nonneg (le_max_right _ _)]; exact max_lt hρ one_pos
    refine ⟨fun k => ρ' ^ k * zonalKernel n k η₀ η₀ * (M * (sphereMeasure n).real Set.univ),
      ((hasSum_pow_mul_zonalKernel hn η₀ η₀ hρ').summable.mul_right _), fun k x hx => ?_⟩
    obtain ⟨η, hxη⟩ := exists_eq_norm_smul_unitSphere (by omega) x
    rw [hpolar x η hxη k, abs_mul, abs_pow, abs_norm]
    have hxρ : ‖x‖ ≤ ρ' := (mem_closedBall_zero_iff.1 hx).trans (le_max_left _ _)
    have hint : |∫ ω, zonalKernel n k ω η * f ω ∂sphereMeasure n| ≤
        zonalKernel n k η₀ η₀ * M * (sphereMeasure n).real Set.univ := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun ω => ?_)
      rw [norm_mul, Real.norm_eq_abs, zonalKernel_self_eq k η₀ η]
      have h2 := hM ω (Set.mem_univ _)
      have h0 : 0 ≤ zonalKernel n k η η := (abs_nonneg _).trans (abs_zonalKernel_le k ω η)
      exact mul_le_mul (abs_zonalKernel_le k ω η) h2 (norm_nonneg _) h0
    calc ‖x‖ ^ k * |∫ ω, zonalKernel n k ω η * f ω ∂sphereMeasure n|
        ≤ ρ' ^ k * (zonalKernel n k η₀ η₀ * M * (sphereMeasure n).real Set.univ) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxρ k) hint (abs_nonneg _)
            (pow_nonneg (le_max_right _ _) k)
      _ = ρ' ^ k * zonalKernel n k η₀ η₀ * (M * (sphereMeasure n).real Set.univ) := by ring
  · obtain ⟨η, hxη⟩ := exists_eq_norm_smul_unitSphere (by omega) x
    rw [hpolar x η hxη k, abs_mul, abs_pow, abs_norm]
    have h0 : 0 ≤ zonalKernel n k η η := (abs_nonneg _).trans (abs_zonalKernel_le k η η)
    have hint : |∫ ω, zonalKernel n k ω η * f ω ∂sphereMeasure n| ≤
        zonalKernel n k η η * M * (sphereMeasure n).real Set.univ := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun ω => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (abs_zonalKernel_le k ω η) (hM ω) (abs_nonneg _) h0
    have hσ : 0 < (sphereMeasure n).real Set.univ := by
      have : Nonempty (unitSphere n) := ⟨η⟩
      exact sphereMeasure_real_univ_pos (by omega)
    have hZ : zonalKernel n k η η * M * (sphereMeasure n).real Set.univ =
        Module.finrank ℝ (sphericalHarmonicLp n k) * M := by
      rw [zonalKernel_self]
      field_simp
    exact mul_le_mul_of_nonneg_left (hint.trans hZ.le) (pow_nonneg (norm_nonneg _) k)

/-- **Expansion in spherical harmonics on a ball**, `n ≥ 2`: a function harmonic in `B(c, R)` and
continuous on its closure is `∑ₖ pₖ(x − c)` there, `pₖ ∈ H_k`, normally convergent on every smaller
closed ball; rescaling `exists_hasSum_homogeneousHarmonic` by `z ↦ c + R z`. -/
theorem exists_hasSum_homogeneousHarmonic_ball (hn : 2 ≤ n) {c : 𝔼} {R : ℝ} (hR : 0 < R)
    {u : 𝔼 → ℝ} (hc : ContinuousOn u (closedBall c R))
    (hu : InnerProductSpace.HarmonicOnNhd u (ball c R)) :
    ∃ p : ℕ → MvPolynomial (Fin n) ℝ, (∀ k, p k ∈ scalarHarmonicSubmodule n k) ∧
      (∀ x ∈ ball c R,
        HasSum (fun k => MvPolynomial.eval (euclideanSpaceEquiv n (x - c)) (p k)) (u x)) ∧
      (∀ ρ < R, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ x ∈ closedBall c ρ,
        |MvPolynomial.eval (euclideanSpaceEquiv n (x - c)) (p k)| ≤ C k) ∧
      ∀ M, (∀ z ∈ Metric.sphere c R, |u z| ≤ M) → ∀ k (x : 𝔼),
        |MvPolynomial.eval (euclideanSpaceEquiv n (x - c)) (p k)| ≤
          (‖x - c‖ / R) ^ k * (Module.finrank ℝ (sphericalHarmonicLp n k) * M) := by
  have hdist : ∀ z : 𝔼, dist (c + R • z) c = R * ‖z‖ := fun z => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
  have hvc : ContinuousOn (fun z => u (c + R • z)) (closedBall 0 1) :=
    hc.comp (by fun_prop : Continuous fun z : 𝔼 => c + R • z).continuousOn fun z hz => by
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_closedBall, hdist]
      nlinarith
  have hvu : InnerProductSpace.HarmonicOnNhd (fun z => u (c + R • z)) (ball 0 1) := fun z hz =>
    harmonicAt_comp_add_smul (hu _ (by
      rw [mem_ball_zero_iff] at hz
      rw [mem_ball, hdist]
      nlinarith))
  obtain ⟨q, hq, hsum, hbound, hcauchy⟩ := exists_hasSum_homogeneousHarmonic hn hvc hvu
  have heval : ∀ k (y : 𝔼), MvPolynomial.eval (euclideanSpaceEquiv n y) ((R⁻¹) ^ k • q k) =
      MvPolynomial.eval (euclideanSpaceEquiv n (R⁻¹ • y)) (q k) := fun k y => by
    rw [MvPolynomial.smul_eval, map_smul,
      mvPolynomial_eval_smul_of_isHomogeneous ((mem_scalarHarmonicSubmodule _).1 (hq k)).1]
  have hnorm : ∀ y : 𝔼, ‖R⁻¹ • y‖ = ‖y‖ / R := fun y => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_eq_div]
  refine ⟨fun k => (R⁻¹) ^ k • q k, fun k => Submodule.smul_mem _ _ (hq k), fun x hx => ?_,
    fun ρ hρ => ?_, fun M hM k x => ?_⟩
  · have hz : R⁻¹ • (x - c) ∈ ball (0 : 𝔼) 1 := by
      rw [mem_ball, dist_eq_norm] at hx
      rw [mem_ball_zero_iff, hnorm, div_lt_one hR]
      exact hx
    have h := hsum _ hz
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel] at h
    exact h.congr_fun fun k => heval k (x - c)
  · obtain ⟨C, hC, hCb⟩ := hbound (ρ / R) ((div_lt_one hR).2 hρ)
    refine ⟨C, hC, fun k x hx => ?_⟩
    rw [heval]
    refine hCb k _ ?_
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_closedBall_zero_iff, hnorm]
    exact div_le_div_of_nonneg_right hx hR.le
  · have hv : ∀ ω : unitSphere n, |u (c + R • (ω : 𝔼))| ≤ M := fun ω => hM _ (by
      rw [mem_sphere, hdist, norm_eq_of_mem_sphere ω, mul_one])
    rw [heval, ← hnorm]
    exact hcauchy M hv k _

/-- **Coefficients of a convergent power series in one variable are unique**: if `∑ aₖ tᵏ` and
`∑ bₖ tᵏ` have the same sum for all `t` near `0`, then `a = b`. -/
theorem eq_of_eventually_hasSum_pow_mul {a b : ℕ → ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ s, HasSum (fun k => a k * t ^ k) s ∧ HasSum (fun k => b k * t ^ k) s) :
    a = b := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  have hρ : (0 : ℝ) < ε / 2 := by positivity
  set r₀ : NNReal := ⟨ε / 2, hρ.le⟩
  have hr₀ : dist ((r₀ : ℝ)) 0 < ε := by
    change dist (ε / 2) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ]; linarith
  obtain ⟨s₀, ha₀, hb₀⟩ := hball hr₀
  have hrad : ∀ c : ℕ → ℝ, HasSum (fun k => c k * (r₀ : ℝ) ^ k) s₀ →
      (r₀ : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius := fun c hc => by
    refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ?_
    have ht := hc.summable.tendsto_atTop_zero.norm
    rw [norm_zero] at ht
    refine ht.congr fun k => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      Real.norm_of_nonneg (NNReal.coe_nonneg r₀)]
  have hpos : (0 : ENNReal) < r₀ := ENNReal.coe_pos.2 (NNReal.coe_pos.1 hρ)
  have hpa := (FormalMultilinearSeries.ofScalars ℝ a).hasFPowerSeriesOnBall
    (hpos.trans_le (hrad a ha₀))
  have hpb := (FormalMultilinearSeries.ofScalars ℝ b).hasFPowerSeriesOnBall
    (hpos.trans_le (hrad b hb₀))
  have hsum : ∀ (c : ℕ → ℝ) (t : ℝ), (r₀ : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius →
      |t| < ε / 2 → HasSum (fun k => c k * t ^ k) ((FormalMultilinearSeries.ofScalars ℝ c).sum t) :=
    fun c t hc ht => by
      have hmem : t ∈ Metric.eball (0 : ℝ) (FormalMultilinearSeries.ofScalars ℝ c).radius := by
        refine lt_of_lt_of_le ?_ hc
        rw [edist_zero_right, ← ofReal_norm, Real.norm_eq_abs]
        exact (ENNReal.ofReal_lt_iff_lt_toReal (abs_nonneg t) ENNReal.coe_ne_top).2 ht
      have := ((FormalMultilinearSeries.ofScalars ℝ c).hasFPowerSeriesOnBall
        (hpos.trans_le hc)).hasSum hmem
      simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using this
  have heq : (FormalMultilinearSeries.ofScalars ℝ a).sum =ᶠ[𝓝 0]
      (FormalMultilinearSeries.ofScalars ℝ b).sum := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    obtain ⟨s, has, hbs⟩ := hball (show dist t 0 < ε by
      rw [Real.dist_eq, sub_zero]; linarith)
    rw [(hsum a t (hrad a ha₀) ht).unique has, (hsum b t (hrad b hb₀) ht).unique hbs]
  have := hpa.hasFPowerSeriesAt.eq_formalMultilinearSeries
    (hpb.hasFPowerSeriesAt.congr heq.symm)
  exact FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ this

/-- **The homogeneous harmonic expansion of a coordinate of a monogenic function is its Taylor
series**, `n ≥ 2`: for `f` `C²` monogenic on an open `Ω ⊇ B̄(y₀, R)` and each coordinate `s`, the
expansion `∑ₖ pₖ(x − y₀)` of `f_s` in spherical harmonics on `B(y₀, R)`
(`exists_hasSum_homogeneousHarmonic_ball`) has `pₖ(x − y₀) = D^k f_s(y₀)(x − y₀, …, x − y₀)/k!`.
Route: on each ray `t ↦ y₀ + t (x − y₀)` both expansions are power series in `t` agreeing near `0`,
so their coefficients coincide (`eq_of_eventually_hasSum_pow_mul`). -/
theorem exists_homogeneousHarmonic_eq_cliffordTaylorTerm (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {y₀ : 𝔼} {R : ℝ}
    (hR : 0 < R) (hB : closedBall y₀ R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) (s : Finset (Fin n)) :
    ∃ p : ℕ → MvPolynomial (Fin n) ℝ, (∀ k, p k ∈ scalarHarmonicSubmodule n k) ∧
      (∀ x ∈ ball y₀ R, HasSum (fun k => MvPolynomial.eval (euclideanSpaceEquiv n (x - y₀)) (p k))
        (cliffordCoordinatesL2 f x s)) ∧
      (∀ x ∈ ball y₀ R, ∀ k, MvPolynomial.eval (euclideanSpaceEquiv n (x - y₀)) (p k) =
        ((k.factorial : ℝ))⁻¹ * cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) (x - y₀) s) ∧
      (∀ ρ < R, ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ x ∈ closedBall y₀ ρ,
        |MvPolynomial.eval (euclideanSpaceEquiv n (x - y₀)) (p k)| ≤ C k) ∧
      ∀ M, (∀ z ∈ Metric.sphere y₀ R, |cliffordCoordinatesL2 f z s| ≤ M) → ∀ k (v : 𝔼),
        |((k.factorial : ℝ))⁻¹ * cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) v s| ≤
          (‖v‖ / R) ^ k * (Module.finrank ℝ (sphericalHarmonicLp n k) * M) := by
  set e := euclideanSpaceEquiv n
  have hH := hf.harmonicOnNhd hΩ hD
  have hT := eventually_hasSum_cliffordTaylorTerm hn hΩ hf hD (hB (mem_closedBall_self hR.le))
  set u : 𝔼 → ℝ := fun y => cliffordCoordinatesL2 f y s
  have hu : InnerProductSpace.HarmonicOnNhd u (ball y₀ R) := fun y hy =>
    (hH y (hB (ball_subset_closedBall hy))).comp_CLM (ContinuousLinearMap.proj s)
  have hc : ContinuousOn u (closedBall y₀ R) := fun y hy =>
    ((continuous_apply s).continuousAt.comp (hH y (hB hy)).1.continuousAt).continuousWithinAt
  obtain ⟨p, hp, hsum, hbound, hcauchy⟩ := exists_hasSum_homogeneousHarmonic_ball hn hR hc hu
  have hid : ∀ x ∈ ball y₀ R, ∀ k, MvPolynomial.eval (e (x - y₀)) (p k) =
      ((k.factorial : ℝ))⁻¹ * cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) (x - y₀) s := by
    intro x hx
    set a : ℕ → ℝ := fun k => MvPolynomial.eval (e (x - y₀)) (p k)
    set b : ℕ → ℝ := fun k =>
      ((k.factorial : ℝ))⁻¹ * cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) (x - y₀) s
    have hray : ∀ (t : ℝ) (k : ℕ), cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) (t • (x - y₀)) s =
        t ^ k * cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) (x - y₀) s := fun t k => by
      simp [cliffordCoordinatesL2, cliffordCoordinates_apply, cliffordTaylorTerm_smul]
    suffices hab : a = b from fun k => congrFun hab k
    refine eq_of_eventually_hasSum_pow_mul ?_
    have hcont : Tendsto (fun t : ℝ => t • (x - y₀)) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun t : ℝ => t • (x - y₀) := continuous_id.smul continuous_const
      simpa using h.tendsto 0
    filter_upwards [hcont.eventually hT, Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht ht1
    refine ⟨u (y₀ + t • (x - y₀)), ?_, ?_⟩
    · have htx : y₀ + t • (x - y₀) ∈ ball y₀ R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
        rw [mem_ball, Real.dist_eq, sub_zero] at ht1
        rw [mem_ball, dist_eq_norm] at hx
        calc ‖t‖ * ‖x - y₀‖ ≤ 1 * ‖x - y₀‖ := by
              gcongr; rw [Real.norm_eq_abs]; exact ht1.le
          _ < R := by rw [one_mul]; exact hx
      refine (hsum _ htx).congr_fun fun k => ?_
      simp only [a, add_sub_cancel_left, map_smul, mvPolynomial_eval_smul_of_isHomogeneous
        ((mem_scalarHarmonicSubmodule _).1 (hp k)).1]
      ring
    · refine (Pi.hasSum.1 ht s).congr_fun fun k => ?_
      simp only [b, Pi.smul_apply, smul_eq_mul, hray]
      ring
  refine ⟨p, hp, hsum, hid, hbound, fun M hM k v => ?_⟩
  -- the identity at `y₀ + t v` for small `t > 0`, then homogeneity
  set t : ℝ := R / (2 * (‖v‖ + 1))
  have ht : 0 < t := by positivity
  have htv : y₀ + t • v ∈ ball y₀ R := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have h1 : t * ‖v‖ ≤ t * (‖v‖ + 1) := by nlinarith [norm_nonneg v]
    have h2 : t * (‖v‖ + 1) = R / 2 := by simp only [t]; field_simp
    linarith
  have h := hid _ htv k
  rw [add_sub_cancel_left, map_smul, mvPolynomial_eval_smul_of_isHomogeneous
    ((mem_scalarHarmonicSubmodule _).1 (hp k)).1] at h
  have hray : cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) (t • v) s =
      t ^ k * cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) v s := by
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, cliffordTaylorTerm_smul]
  rw [hray, mul_left_comm] at h
  have hv := mul_left_cancel₀ (pow_ne_zero k ht.ne') h
  rw [← hv]
  simpa using hcauchy M hM k (y₀ + v)

/-- **The Taylor series of a monogenic function converges on every ball in its domain**, `n ≥ 2`:
if `f` is `C²` and monogenic on an open `Ω` containing `B̄(y₀, R)`, then
`f(x) = ∑ₖ D^k f(y₀)(x − y₀, …, x − y₀)/k!` for every `x ∈ B(y₀, R)`, in coordinates — each term an
inner spherical monogenic of degree `k` (`exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm`),
and in each coordinate the expansion in spherical harmonics
(`exists_homogeneousHarmonic_eq_cliffordTaylorTerm`). -/
theorem hasSum_cliffordTaylorTerm_of_closedBall_subset (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {y₀ : 𝔼} {R : ℝ}
    (hR : 0 < R) (hB : closedBall y₀ R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) {x : 𝔼}
    (hx : x ∈ ball y₀ R) :
    HasSum (fun k => ((k.factorial : ℝ))⁻¹ •
        cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) (x - y₀))
      (cliffordCoordinatesL2 f x) := by
  refine Pi.hasSum.2 fun s => ?_
  obtain ⟨p, -, hsum, heq, -⟩ := exists_homogeneousHarmonic_eq_cliffordTaylorTerm hn hΩ hf hD hR hB s
  refine (hsum x hx).congr_fun fun k => ?_
  rw [heq x hx k, Pi.smul_apply, smul_eq_mul]

/-- **The Taylor series of a monogenic function converges on the largest ball in its domain**,
`n ≥ 2` [DSS92, II.1.6.3, Theorem 1, p. 187]: if `f` is `C²` and monogenic on an open `Ω` containing
the open ball `B(y₀, R)`, then `f(x) = ∑ₖ D^k f(y₀)(x − y₀, …, x − y₀)/k!` for every
`x ∈ B(y₀, R)`, in coordinates. The terms do not depend on the radius, and `x` lies in a smaller
ball whose closure is in `Ω` (`hasSum_cliffordTaylorTerm_of_closedBall_subset`). -/
theorem hasSum_cliffordTaylorTerm_of_ball_subset (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {y₀ : 𝔼} {R : ℝ}
    (hB : ball y₀ R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) {x : 𝔼} (hx : x ∈ ball y₀ R) :
    HasSum (fun k => ((k.factorial : ℝ))⁻¹ •
        cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) (x - y₀))
      (cliffordCoordinatesL2 f x) := by
  have hx' : dist x y₀ < R := hx
  refine hasSum_cliffordTaylorTerm_of_closedBall_subset hn hΩ hf hD (R := (dist x y₀ + R) / 2)
    (by linarith [dist_nonneg (x := x) (y := y₀)])
    ((closedBall_subset_ball (by linarith)).trans hB) ?_
  rw [mem_ball]
  linarith

/-- **The Taylor series of a monogenic function converges normally on smaller balls**, `n ≥ 2`
[DSS92, II.1.6.3, Theorem 1, p. 187]: if `f` is `C²` and monogenic on an open `Ω ⊇ B(y₀, R)` and
`ρ < R`, the terms `D^k f(y₀)(x − y₀, …, x − y₀)/k!` are bounded on `B̄(y₀, ρ)` by a summable
sequence. -/
theorem exists_summable_norm_cliffordTaylorTerm_le (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {y₀ : 𝔼} {R : ℝ}
    (hB : ball y₀ R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) {ρ : ℝ} (hρ : ρ < R) :
    ∃ C : ℕ → ℝ, Summable C ∧ ∀ k, ∀ x ∈ closedBall y₀ ρ,
      ‖((k.factorial : ℝ))⁻¹ • cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) (x - y₀)‖ ≤ C k := by
  rcases lt_or_ge ρ 0 with hρ0 | hρ0
  · refine ⟨0, summable_zero, fun k x hx => ?_⟩
    exact absurd (dist_nonneg.trans (mem_closedBall.1 hx)) (not_le.2 hρ0)
  have hR' : 0 < (ρ + R) / 2 := by linarith
  have hB' : closedBall y₀ ((ρ + R) / 2) ⊆ euclideanSpaceEquiv n ⁻¹' Ω :=
    (closedBall_subset_ball (by linarith)).trans hB
  choose p hp hsum heq hbd using fun s =>
    exists_homogeneousHarmonic_eq_cliffordTaylorTerm hn hΩ hf hD hR' hB' s
  choose C hC hCb using fun s => (hbd s).1 ρ (by linarith)
  refine ⟨fun k => ∑ s, C s k, summable_sum fun s _ => hC s, fun k x hx => ?_⟩
  have hxR : x ∈ ball y₀ ((ρ + R) / 2) := closedBall_subset_ball (by linarith) hx
  have h0 : ∀ s, 0 ≤ C s k := fun s => (abs_nonneg _).trans (hCb s k x hx)
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun s _ => h0 s)).2 fun s => ?_
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, ← heq s x hxR k]
  exact (hCb s k x hx).trans (Finset.single_le_sum (fun s _ => h0 s) (Finset.mem_univ s))

/-- **The Taylor series of a monogenic function converges locally uniformly on every ball in its
domain**, `n ≥ 2`: its partial sums, sums of inner spherical monogenics, converge to `f` uniformly on
each compact subset of `B(y₀, R) ⊆ Ω`, in coordinates — so the monogenic polynomials are dense in
the monogenic functions on a ball. -/
theorem tendstoLocallyUniformlyOn_cliffordTaylorTerm (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {y₀ : 𝔼} {R : ℝ}
    (hB : ball y₀ R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) :
    TendstoLocallyUniformlyOn (fun N x => ∑ k ∈ Finset.range N,
        ((k.factorial : ℝ))⁻¹ • cliffordCoordinatesL2 (cliffordTaylorTerm f y₀ k) (x - y₀))
      (cliffordCoordinatesL2 f) atTop (ball y₀ R) := by
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2 fun K hK hKc => ?_
  obtain ⟨ρ, hρ, hKρ⟩ := exists_lt_subset_ball hKc.isClosed hK
  obtain ⟨C, hC, hCb⟩ := exists_summable_norm_cliffordTaylorTerm_le hn hΩ hf hD hB hρ
  refine ((tendstoUniformlyOn_tsum_nat hC fun k x hx => hCb k x (ball_subset_closedBall hx)).congr_right
    fun x hx => ?_).mono hKρ
  exact (hasSum_cliffordTaylorTerm_of_ball_subset hn hΩ hf hD hB (ball_subset_ball hρ.le hx)).tsum_eq

/-- **The Taylor series of an entire monogenic function converges locally uniformly on `ℝⁿ`**,
`n ≥ 2` [BDS82, 16.4, p. 143]: every ball about the origin is in the domain. -/
theorem tendstoLocallyUniformly_cliffordTaylorTerm_of_entire (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn 2 f Set.univ)
    (hD : Set.EqOn (smoothDirac f) 0 Set.univ) :
    TendstoLocallyUniformly (fun N (x : 𝔼) => ∑ k ∈ Finset.range N,
        ((k.factorial : ℝ))⁻¹ • cliffordCoordinatesL2 (cliffordTaylorTerm f 0 k) (x - 0))
      (cliffordCoordinatesL2 f) atTop := by
  rw [← tendstoLocallyUniformlyOn_univ]
  intro u hu x _
  have h := tendstoLocallyUniformlyOn_cliffordTaylorTerm hn isOpen_univ hf hD (y₀ := 0)
    (R := ‖x‖ + 1) (by simp)
  obtain ⟨t, ht, hev⟩ := h u hu x (mem_ball_zero_iff.2 (by linarith))
  rw [isOpen_ball.nhdsWithin_eq (mem_ball_zero_iff.2 (by linarith))] at ht
  exact ⟨t, by rw [nhdsWithin_univ]; exact ht, hev⟩

/-- **A function monogenic on a ball about the origin is a uniform limit of monogenic polynomials**
on each compact subset [BDS82, 16.5, p. 143], `n ≥ 2`: its Taylor partial sums, sums of inner
spherical monogenics (`exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm`), converge
uniformly there (`tendstoLocallyUniformlyOn_cliffordTaylorTerm`). -/
theorem exists_polynomialMonogenic_norm_sub_lt_of_ball (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ} (hR : 0 < R)
    (hB : ball (0 : 𝔼) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) {K : Set 𝔼} (hK : IsCompact K)
    (hKR : K ⊆ ball 0 R) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : CliffordPolynomial n, PolynomialMonogenic P ∧ ∀ x ∈ K,
      ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 (cliffordPolynomialRealize n P) x‖ < ε := by
  have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1
    (tendstoLocallyUniformlyOn_cliffordTaylorTerm hn hΩ hf hD hB) K hKR hK
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.1 hU ε hε).exists
  choose Q hQ hQf using fun k => exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn
    hΩ hf hD (y₀ := 0) (hB (mem_ball_self hR)) k
  refine ⟨∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ • Q k, ?_, fun x hx => ?_⟩
  · unfold PolynomialMonogenic
    rw [← polynomialDiracLinearMap_apply, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [LinearMap.map_smul_of_tower, polynomialDiracLinearMap_apply,
      ((mem_homogeneousMonogenicSubmodule _).1 (hQ k)).2, smul_zero]
  · have h := hN x hx
    rw [dist_eq_norm] at h
    convert h using 2
    simp only [cliffordCoordinatesL2, cliffordCoordinates, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, hQf, sub_zero]

/-- **The monogenic polynomials are dense in the entire monogenic functions** [BDS82, 16.5, p. 143],
`n ≥ 2`: on each compact set an entire monogenic function is a uniform limit of sums of inner
spherical monogenics, its Taylor partial sums (`exists_polynomialMonogenic_norm_sub_lt_of_ball` on
a ball containing the compact set). -/
theorem exists_polynomialMonogenic_norm_sub_lt_of_entire (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn 2 f Set.univ)
    (hD : Set.EqOn (smoothDirac f) 0 Set.univ) {K : Set 𝔼} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P : CliffordPolynomial n, PolynomialMonogenic P ∧ ∀ x ∈ K,
      ‖cliffordCoordinatesL2 f x - cliffordCoordinatesL2 (cliffordPolynomialRealize n P) x‖ < ε := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball 0
  exact exists_polynomialMonogenic_norm_sub_lt_of_ball hn isOpen_univ hf hD
    (lt_of_lt_of_le one_pos (le_max_right R 1)) (fun _ _ => Set.mem_univ _) hK
    (hKR.trans (ball_subset_ball (le_max_left R 1))) hε

end CliffordAnalysis
