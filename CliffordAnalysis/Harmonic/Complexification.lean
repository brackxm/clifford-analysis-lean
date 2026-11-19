/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Analyticity
public import ClassicalAnalysis.Calculus.Complexification

/-!
# Complexification of harmonic functions

For `N ≥ 2`, a function `u` harmonic on an open set containing `B̄(b, R) ⊆ ℝ^N` and bounded there
by `M` is the restriction to the real points of a holomorphic function `v` on the polydisc of
radius `ρ = R/(4eN²)` about `b`, with `|v| ≤ 2M` there (`exists_analyticOnNhd_complexify`).

`v` is the sum of the termwise complexification (`ClassicalAnalysis.complexifySeries`) of the Taylor
series `∑ₘ D^m u(b)/m!` of `hasFPowerSeriesOnBall_of_harmonicOnNhd`.  The interior estimate
`‖D^m u(b)‖ ≤ (N m/R)^m M` (`norm_iteratedFDeriv_le_of_harmonicOnNhd`), `m^m ≤ e^m m!` and the
coordinate bound `‖complexify q‖ ≤ N^m ‖q‖` bound the `m`-th complex term by
`M (e N² ρ/R)^m = M 4^{−m}` on the polydisc (`norm_complexifySeries_harmonic_le`), so the sum is at
most `4M/3 ≤ 2M`.  At a real point the complex terms are the real ones, and the real series sums
to `u` there: the Euclidean norm of a point of the real cube of radius `ρ` is at most
`N ρ < R/(2Ne)`, inside the real ball of convergence.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set InnerProductSpace ClassicalAnalysis
open scoped NNReal ENNReal

namespace CliffordAnalysis

variable {N : ℕ}

/-- The complexified Taylor series of a harmonic function: its `m`-th term is at most
`M (e N² / R)^m` in operator norm on `ℂ^N`. -/
theorem norm_complexifySeries_harmonic_le (hN : 2 ≤ N) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hu : HarmonicOnNhd u Ω)
    {b : EuclideanSpace ℝ (Fin N)} {R M : ℝ} (hR : 0 < R) (hB : closedBall b R ⊆ Ω)
    (hM : ∀ y ∈ closedBall b R, |u y| ≤ M) (m : ℕ) :
    ‖complexifySeries (fun m ↦ (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m u b :
        FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin N)) ℝ) m‖ ≤
      M * (Real.exp 1 * N ^ 2 / R) ^ m := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM b (mem_closedBall_self hR.le))
  have hjf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hf : (m : ℝ) ^ m / m.factorial ≤ Real.exp 1 ^ m := by
    rw [← Real.exp_nat_mul, mul_one]; exact Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m
  have hD := norm_iteratedFDeriv_le_of_harmonicOnNhd hN hΩ hu hR hB hM m
  refine (norm_complexifySeries_le _ m).trans ?_
  rw [norm_smul, norm_inv, Real.norm_natCast]
  calc (N : ℝ) ^ m * ((m.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ m u b‖)
      ≤ (N : ℝ) ^ m * ((m.factorial : ℝ)⁻¹ * (((N : ℝ) * m / R) ^ m * M)) := by gcongr
    _ = M * (N ^ 2 / R) ^ m * ((m : ℝ) ^ m / m.factorial) := by
        rw [div_pow, div_pow, mul_pow, ← pow_mul, mul_comm 2 m, pow_mul]
        field_simp
    _ ≤ M * (N ^ 2 / R) ^ m * Real.exp 1 ^ m := by gcongr
    _ = M * (Real.exp 1 * N ^ 2 / R) ^ m := by
        rw [mul_assoc, ← mul_pow]
        ring_nf

/-- **Complexification of a harmonic function**: a function harmonic on an open
`Ω ⊇ B̄(b, R)`, `B̄(b, R) ⊆ ℝ^N`, `N ≥ 2`, and bounded by `M` on the closed ball, is the restriction
to the real points of a holomorphic function on the polydisc of radius `ρ = R / (4 e N²)` about `b`,
bounded by `2M` there. -/
theorem exists_analyticOnNhd_complexify (hN : 2 ≤ N) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hu : HarmonicOnNhd u Ω)
    {b : EuclideanSpace ℝ (Fin N)} {R M : ℝ} (hR : 0 < R) (hB : closedBall b R ⊆ Ω)
    (hM : ∀ y ∈ closedBall b R, |u y| ≤ M) :
    ∃ v : (Fin N → ℂ) → ℂ,
      AnalyticOnNhd ℂ v (univ.pi fun i ↦ ball (b i : ℂ) (R / (4 * Real.exp 1 * N ^ 2))) ∧
      (∀ y : EuclideanSpace ℝ (Fin N), (∀ i, |y i - b i| < R / (4 * Real.exp 1 * N ^ 2)) →
        v (fun i ↦ (y i : ℂ)) = u y) ∧
      ∀ w ∈ univ.pi (fun i ↦ ball (b i : ℂ) (R / (4 * Real.exp 1 * N ^ 2))), ‖v w‖ ≤ 2 * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM b (mem_closedBall_self hR.le))
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  set ρ : ℝ := R / (4 * Real.exp 1 * N ^ 2) with hρdef
  have hρ : 0 < ρ := by positivity
  set p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin N)) ℝ :=
    fun m ↦ (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m u b
  set q := complexifySeries p
  set bc : Fin N → ℂ := euclideanRealPoint b
  -- `e N² ρ / R = 1/4`
  have hq : Real.exp 1 * N ^ 2 / R * ρ = 1 / 4 := by
    rw [hρdef]; field_simp
  have hterm : ∀ m, ‖q m‖ * ρ ^ m ≤ M * (1 / 4) ^ m := by
    intro m
    calc ‖q m‖ * ρ ^ m ≤ M * (Real.exp 1 * N ^ 2 / R) ^ m * ρ ^ m := by
          gcongr; exact norm_complexifySeries_harmonic_le hN hΩ hu hR hB hM m
      _ = M * (1 / 4) ^ m := by rw [mul_assoc, ← mul_pow, hq]
  -- the radius is at least `2ρ`
  have hrad : ENNReal.ofReal (2 * ρ) ≤ q.radius := by
    rw [ENNReal.ofReal]
    refine FormalMultilinearSeries.le_radius_of_bound _ M fun m ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    calc ‖q m‖ * (2 * ρ) ^ m = 2 ^ m * (‖q m‖ * ρ ^ m) := by rw [mul_pow]; ring
      _ ≤ 2 ^ m * (M * (1 / 4) ^ m) := mul_le_mul_of_nonneg_left (hterm m) (by positivity)
      _ = M * (1 / 2) ^ m := by rw [mul_left_comm, ← mul_pow]; norm_num
      _ ≤ M := mul_le_of_le_one_right hM0 (pow_le_one₀ (by norm_num) (by norm_num))
  have hρrad : ENNReal.ofReal ρ < q.radius :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)) hrad
  have hpos : 0 < q.radius := lt_of_le_of_lt bot_le hρrad
  have hps : HasFPowerSeriesOnBall (fun w ↦ q.sum (w - bc)) q bc q.radius := by
    simpa using (q.hasFPowerSeriesOnBall hpos).comp_sub bc
  -- the polydisc lies in the ball of convergence
  have hpoly : ∀ w ∈ univ.pi (fun i ↦ ball (b i : ℂ) ρ), ‖w - bc‖ < ρ := by
    intro w hw
    refine (pi_norm_lt_iff hρ).2 fun i ↦ ?_
    have := hw i (mem_univ i)
    rw [mem_ball, dist_eq_norm] at this
    simpa [bc] using this
  have hmemball : ∀ w ∈ univ.pi (fun i ↦ ball (b i : ℂ) ρ), w - bc ∈ Metric.eball 0 q.radius := by
    intro w hw
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_le_of_lt ?_ hρrad
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hpoly w hw).le
  refine ⟨fun w ↦ q.sum (w - bc), fun w hw ↦ hps.analyticAt_of_mem ?_, fun y hy ↦ ?_,
    fun w hw ↦ ?_⟩
  · simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using hmemball w hw
  · -- the real points
    set h : EuclideanSpace ℝ (Fin N) := y - b
    have hh : ‖h‖ < R / (2 * N * Real.exp 1) := by
      have hdecomp : h = ∑ j, h j • EuclideanSpace.single j (1 : ℝ) := by
        ext j; simp [Pi.single_apply]
      have h1 : ‖h‖ ≤ ∑ _j : Fin N, ρ := by
        rw [hdecomp]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
        simpa [h] using (hy j).le
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      refine h1.trans_lt ?_
      rw [hρdef, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      have hN0 : (0 : ℝ) < N := by linarith
      have : R * (2 * N * Real.exp 1) * N < R * (4 * Real.exp 1 * N ^ 2) := by
        have : 0 < R * Real.exp 1 * N ^ 2 := by positivity
        nlinarith
      linarith
    have hreal := (hasFPowerSeriesOnBall_of_harmonicOnNhd hN hΩ hu hR hB hM).hasSum
      (y := h) (by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hh)
    rw [show b + h = y by simp [h]] at hreal
    have hrealC := Complex.ofRealCLM.hasSum hreal
    have hw : (fun i ↦ (y i : ℂ)) - bc = euclideanRealPoint h := by
      ext i; simp [h, bc]
    have hcomp := q.hasSum (x := euclideanRealPoint h) (by
      rw [← hw]
      refine hmemball _ fun i _ ↦ ?_
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hy i)
    simp only [hw]
    refine hcomp.unique ?_
    convert hrealC using 1
    · funext m
      exact complexifySeries_apply_ofReal p m h
    · simp
  · -- the bound `2M`
    have hs := q.hasSum (hmemball w hw)
    have hg : HasSum (fun m : ℕ ↦ M * (1 / 4 : ℝ) ^ m) (M * (1 - 1 / 4)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
    refine (hs.norm_le_of_bounded hg fun m ↦ ?_).trans (by nlinarith)
    refine ((q m).le_opNorm _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hpoly w hw).le m)
      (norm_nonneg _)).trans (hterm m)

end CliffordAnalysis
