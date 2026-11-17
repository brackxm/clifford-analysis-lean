/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SmoothDomain.SurfaceMeasure
public import ClassicalAnalysis.SchurTest
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Bounds for the surface measure of a smooth domain

For a `SmoothDomain m` (`ClassicalAnalysis/SmoothDomain/DefiningFunction.lean`) with surface
measure `σ = surfaceMeasure D` (`ClassicalAnalysis/SmoothDomain/SurfaceMeasure.lean`), the metric
bounds behind singular integrals on `∂Ω`, all proved through the slab representation of `σ` and
integration by parts against the radial bumps `φ_{x,r}(y) = χ(‖y − x‖²/r² − 2)` (`radialBump`:
`1` on `closedBall x r`, `0` off `ball x (2r)`, `|Dφ| ≤ 4M/r`), without charts or Fubini.

* Dyadic bounds in any metric measure space with `μ (ball x s) ≤ C sᵈ`
  (`lintegral_ball_rpow_neg_le`, `lintegral_compl_ball_rpow_neg_le`,
  `lintegral_compl_ball_rpow_neg_self_le`): `∫_{B(x,R)} d^{−α} ≲ R^{d−α}` for `α < d`,
  `∫_{B(x,R)ᶜ} d^{−β} ≲ R^{d−β}` for `β > d`, `∫_{B(x,R)ᶜ} d^{−d} ≲ 1 + log (1/R)` + `μ X`.
* **Upper Ahlfors regularity** (`exists_surfaceMeasure_ball_le`): `σ (ball x r) ≤ C r^{m−1}` for
  every `x` and `r > 0`, from `∫ |div(φ_{x,r} ψ ν)| ≲ r^{m−1}` (`exists_integral_abs_divergence_le`)
  and `slab q ε g = −∫ q(ρ/ε) div(g ψ ν)`.
* **Lower Ahlfors regularity** (`exists_le_surfaceMeasure_ball`): `σ (ball ξ r) ≥ c r^{m−1}` for
  `ξ ∈ ∂Ω`, `r ≤ r₀`, through the constant direction `ν ξ`: `Λ_ε φ ≥ ∫ χ(ρ/ε) ∂_{ν ξ} φ`
  (`integral_chi_mul_fderiv_le_surfaceSlab`), and that integral is `≳ r^{m−1}` because an interior
  ball of radius `λ r` lies in `{ρ ≤ −ε}` (`exists_integral_chi_mul_fderiv_ge`).
* **Slab volumes in balls**: `vol ({|ρ| < ε} ∩ ball x r) ≤ C ε r^{m−1}`
  (`exists_volume_slab_inter_ball_le`, `exists_volume_slab_neg_inter_ball_le`) and
  `vol ({−ε < ρ < 0} ∩ ball ξ r) ≥ c ε r^{m−1}` for `ε ≤ c₁ r`
  (`exists_le_volume_slab_inter_ball`).
* **Spheres**: only countably many spheres about `x` carry `σ`-mass, so `σ (sphere x r) = 0` for
  a.e. `r` (`countable_surfaceMeasure_sphere_pos`, `ae_surfaceMeasure_sphere_eq_zero`); for a.e.
  `r > 0` the directions `u` with `x + r u ∈ ∂Ω` are `volume.toSphere`-null
  (`ae_toSphere_boundary_eq_zero`), points are `σ`-null for `m ≥ 2`
  (`surfaceMeasure_singleton`).
* **Powers of the distance on `∂Ω`** (`exists_setIntegral_ball_rpow_neg_le`,
  `exists_setIntegral_compl_ball_rpow_neg_le`, `exists_setIntegral_compl_ball_rpow_one_sub_le`,
  `exists_integral_rpow_neg_le`), and **weakly singular operators** with
  `‖k(ξ, ζ)‖ ≤ C ‖ξ − ζ‖^{−α}`, `α < m − 1`, bounded on `L²(σ)` through the Schur test
  (`exists_schurOperator_of_norm_le_rpow`, `ClassicalAnalysis/SchurTest.lean`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology InnerProductSpace MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace ClassicalAnalysis

/-! ## Dyadic bounds in a metric measure space -/

section Dyadic

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {x : X}

/-- `(2ᵏ)ᵃ = (2ᵃ)ᵏ`. -/
theorem two_pow_rpow_comm (k : ℕ) (a : ℝ) : ((2 : ℝ) ^ k) ^ a = ((2 : ℝ) ^ a) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

/-- A pointwise bound by a series of indicators of balls integrates to the series of the ball
measures. -/
theorem setLIntegral_le_tsum_ball {S : Set X} (hS : MeasurableSet S) {f : X → ℝ≥0∞}
    {r : ℕ → ℝ} {c : ℕ → ℝ≥0∞}
    (h : ∀ y ∈ S, f y ≤ ∑' k, (ball x (r k)).indicator (fun _ => c k) y) :
    ∫⁻ y in S, f y ∂μ ≤ ∑' k, c k * μ (ball x (r k)) := by
  calc ∫⁻ y in S, f y ∂μ ≤ ∫⁻ y in S, ∑' k, (ball x (r k)).indicator (fun _ => c k) y ∂μ :=
        setLIntegral_mono' hS h
    _ ≤ ∫⁻ y, ∑' k, (ball x (r k)).indicator (fun _ => c k) y ∂μ :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∑' k, c k * μ (ball x (r k)) := by
        rw [lintegral_tsum fun k => (aemeasurable_const.indicator measurableSet_ball)]
        simp only [lintegral_indicator_const measurableSet_ball]

/-- A geometric series of `ENNReal.ofReal` terms. -/
theorem tsum_ofReal_mul_geometric {A q : ℝ} (hA : 0 ≤ A) (hq : 0 ≤ q) (hq1 : q < 1) :
    ∑' k : ℕ, ENNReal.ofReal (A * q ^ k) = ENNReal.ofReal (A / (1 - q)) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    ((summable_geometric_of_lt_one hq hq1).mul_left A), tsum_mul_left,
    tsum_geometric_of_lt_one hq hq1, div_eq_mul_inv]

/-- **Dyadic bound near the centre**: if `μ (ball x s) ≤ C sᵈ` for all `s > 0` and
`0 ≤ α < d`, then `∫_{ball x R} dist(y, x)^{−α} dμ ≤ C 2^α / (1 − 2^{α−d}) R^{d−α}`. -/
theorem lintegral_ball_rpow_neg_le {C d : ℝ} (hC : 0 ≤ C)
    (hμ : ∀ s, 0 < s → μ (ball x s) ≤ ENNReal.ofReal (C * s ^ d)) {α : ℝ} (hα : 0 ≤ α)
    (hαd : α < d) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in ball x R, ENNReal.ofReal (dist y x ^ (-α)) ∂μ ≤
      ENNReal.ofReal (C * 2 ^ α / (1 - 2 ^ (α - d)) * R ^ (d - α)) := by
  set r : ℕ → ℝ := fun k => R / 2 ^ k
  have hr : ∀ k, 0 < r k := fun k => by positivity
  set q : ℝ := (2 : ℝ) ^ (α - d)
  have hq : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpt : ∀ y ∈ ball x R, ENNReal.ofReal (dist y x ^ (-α)) ≤
      ∑' k, (ball x (r k)).indicator (fun _ => ENNReal.ofReal (r (k + 1) ^ (-α))) y := by
    intro y hy
    rcases (dist_nonneg (x := y) (y := x)).eq_or_lt with h0 | hpos
    · -- the centre
      have hmem : y ∈ ball x (r 0) := by simpa [r] using hy
      refine le_trans ?_ (ENNReal.le_tsum 0)
      rw [indicator_of_mem hmem, ← h0]
      rcases hα.eq_or_lt with hα0 | hα0
      · simp [← hα0, r]
      · rw [Real.zero_rpow (by linarith), ENNReal.ofReal_zero]; exact bot_le
    have hex : ∃ k, r (k + 1) ≤ dist y x := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hpos hR) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨k, ?_⟩
      simp only [r]
      rw [div_le_iff₀ (by positivity)]
      have : (1 / 2 : ℝ) ^ k = 1 / 2 ^ k := by rw [div_pow, one_pow]
      rw [this, lt_div_iff₀ hR] at hk
      rw [pow_succ]
      have h2k : (0 : ℝ) < 2 ^ k := by positivity
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ h2k] at hk
      nlinarith
    classical
    set k := Nat.find hex
    have hk : r (k + 1) ≤ dist y x := Nat.find_spec hex
    have hlt : dist y x < r k := by
      rcases Nat.eq_zero_or_eq_succ_pred k with hk0 | hk1
      · rw [hk0]; simpa [r] using hy
      · have := Nat.find_min hex (show k.pred < k by omega)
        rw [not_le] at this
        rwa [show k.pred + 1 = k by omega] at this
    refine le_trans ?_ (ENNReal.le_tsum k)
    rw [indicator_of_mem (show y ∈ ball x (r k) from hlt)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (hr _) hk (by linarith))
  refine (setLIntegral_le_tsum_ball measurableSet_ball hpt).trans ?_
  have hterm : ∀ k, ENNReal.ofReal (r (k + 1) ^ (-α)) * μ (ball x (r k)) ≤
      ENNReal.ofReal (C * 2 ^ α * R ^ (d - α) * q ^ k) := by
    intro k
    refine (show _ ≤ ENNReal.ofReal (r (k + 1) ^ (-α)) * ENNReal.ofReal (C * r k ^ d) by
      gcongr; exact hμ _ (hr k)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [r, q]
    rw [Real.div_rpow hR.le (by positivity), Real.div_rpow hR.le (by positivity),
      two_pow_rpow_comm, two_pow_rpow_comm, Real.rpow_sub hR,
      Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg hR.le, div_pow, pow_succ, inv_pow]
    have h1 : (0 : ℝ) < 2 ^ α := by positivity
    have h2 : (0 : ℝ) < 2 ^ d := by positivity
    have h3 : (0 : ℝ) < R ^ α := Real.rpow_pos_of_pos hR α
    field_simp
  calc ∑' k, ENNReal.ofReal (r (k + 1) ^ (-α)) * μ (ball x (r k))
      ≤ ∑' k, ENNReal.ofReal (C * 2 ^ α * R ^ (d - α) * q ^ k) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (C * 2 ^ α * R ^ (d - α) / (1 - q)) :=
        tsum_ofReal_mul_geometric (by positivity) hq hq1
    _ = ENNReal.ofReal (C * 2 ^ α / (1 - 2 ^ (α - d)) * R ^ (d - α)) := by
        congr 1; simp only [q]; ring

/-- `R 2ᵏ ≤ t < R 2ᵏ⁺¹` for the least `k` with `t < R 2ᵏ⁺¹`, when `R ≤ t`. -/
theorem exists_two_pow_le_lt {R t : ℝ} (hR : 0 < R) (ht : R ≤ t) :
    ∃ k : ℕ, R * 2 ^ k ≤ t ∧ t < R * 2 ^ (k + 1) := by
  have hex : ∃ k : ℕ, t < R * 2 ^ (k + 1) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / R) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hR] at hn
    have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with hk0 | hk1
  · rw [hk0, pow_zero, mul_one]; exact ht
  · have := Nat.find_min hex (show (Nat.find hex).pred < Nat.find hex by omega)
    rw [not_lt, show (Nat.find hex).pred + 1 = Nat.find hex by omega] at this
    exact this

/-- **Dyadic bound away from the centre**: if `μ (ball x s) ≤ C sᵈ` for all `s > 0` and
`β > d ≥ 0`, then `∫_{(ball x R)ᶜ} dist(y, x)^{−β} dμ ≤ C 2ᵈ / (1 − 2^{d−β}) R^{d−β}`. -/
theorem lintegral_compl_ball_rpow_neg_le {C d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hμ : ∀ s, 0 < s → μ (ball x s) ≤ ENNReal.ofReal (C * s ^ d)) {β : ℝ} (hβ : d < β)
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (dist y x ^ (-β)) ∂μ ≤
      ENNReal.ofReal (C * 2 ^ d / (1 - 2 ^ (d - β)) * R ^ (d - β)) := by
  set r : ℕ → ℝ := fun k => R * 2 ^ k
  have hr : ∀ k, 0 < r k := fun k => by positivity
  set q : ℝ := (2 : ℝ) ^ (d - β)
  have hq : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpt : ∀ y ∈ (ball x R)ᶜ, ENNReal.ofReal (dist y x ^ (-β)) ≤
      ∑' k, (ball x (r (k + 1))).indicator (fun _ => ENNReal.ofReal (r k ^ (-β))) y := by
    intro y hy
    have hRy : R ≤ dist y x := by simpa using hy
    obtain ⟨k, hk1, hk2⟩ := exists_two_pow_le_lt hR hRy
    refine le_trans ?_ (ENNReal.le_tsum k)
    rw [indicator_of_mem (show y ∈ ball x (r (k + 1)) from hk2)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (hr _) hk1 (by linarith))
  refine (setLIntegral_le_tsum_ball measurableSet_ball.compl hpt).trans ?_
  have hterm : ∀ k, ENNReal.ofReal (r k ^ (-β)) * μ (ball x (r (k + 1))) ≤
      ENNReal.ofReal (C * 2 ^ d * R ^ (d - β) * q ^ k) := by
    intro k
    refine (show _ ≤ ENNReal.ofReal (r k ^ (-β)) * ENNReal.ofReal (C * r (k + 1) ^ d) by
      gcongr; exact hμ _ (hr _)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [r, q]
    rw [Real.mul_rpow hR.le (by positivity), Real.mul_rpow hR.le (by positivity),
      two_pow_rpow_comm, two_pow_rpow_comm, Real.rpow_sub hR,
      Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg hR.le, div_pow, pow_succ, inv_pow]
    have h1 : (0 : ℝ) < 2 ^ β := by positivity
    have h2 : (0 : ℝ) < 2 ^ d := by positivity
    have h3 : (0 : ℝ) < R ^ β := Real.rpow_pos_of_pos hR β
    field_simp
  calc ∑' k, ENNReal.ofReal (r k ^ (-β)) * μ (ball x (r (k + 1)))
      ≤ ∑' k, ENNReal.ofReal (C * 2 ^ d * R ^ (d - β) * q ^ k) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (C * 2 ^ d * R ^ (d - β) / (1 - q)) :=
        tsum_ofReal_mul_geometric (by positivity) hq hq1
    _ = ENNReal.ofReal (C * 2 ^ d / (1 - 2 ^ (d - β)) * R ^ (d - β)) := by
        congr 1; simp only [q]; ring

/-- **The critical exponent**: if `μ (ball x s) ≤ C sᵈ` for all `s > 0` with `d ≥ 0`, then for
`0 < R ≤ 1`, `∫_{(ball x R)ᶜ} dist(y, x)^{−d} dμ ≤ C 2ᵈ (log(1/R)/log 2 + 1) + μ X`. -/
theorem lintegral_compl_ball_rpow_neg_self_le {C d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hμ : ∀ s, 0 < s → μ (ball x s) ≤ ENNReal.ofReal (C * s ^ d)) {R : ℝ} (hR : 0 < R)
    (hR1 : R ≤ 1) :
    ∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (dist y x ^ (-d)) ∂μ ≤
      ENNReal.ofReal (C * 2 ^ d * (Real.log (1 / R) / Real.log 2 + 1)) + μ univ := by
  classical
  have hexN : ∃ N : ℕ, 1 ≤ R * 2 ^ N := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / R) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, by rw [div_lt_iff₀ hR] at hn; linarith⟩
  set N := Nat.find hexN
  have hN : (N : ℝ) ≤ Real.log (1 / R) / Real.log 2 + 1 := by
    have hlog : 0 ≤ Real.log (1 / R) := Real.log_nonneg (by rw [le_div_iff₀ hR]; linarith)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rcases Nat.eq_zero_or_eq_succ_pred N with h0 | h1
    · rw [h0, Nat.cast_zero]; positivity
    · have hmin := Nat.find_min hexN (show N.pred < N by omega)
      rw [not_le] at hmin
      have h2 : (2 : ℝ) ^ N.pred < 1 / R := by rw [lt_div_iff₀ hR]; linarith
      have h3 := Real.log_lt_log (by positivity) h2
      rw [Real.log_pow] at h3
      have h4 : (N.pred : ℝ) < Real.log (1 / R) / Real.log 2 := by rw [lt_div_iff₀ hl2]; exact h3
      have h5 : (N : ℝ) = N.pred + 1 := by exact_mod_cast (show N = N.pred + 1 by omega)
      linarith
  set r : ℕ → ℝ := fun k => R * 2 ^ k
  have hr : ∀ k, 0 < r k := fun k => by positivity
  have hpt : ∀ y ∈ (ball x R)ᶜ, ENNReal.ofReal (dist y x ^ (-d)) ≤
      (∑ k ∈ Finset.range N, (ball x (r (k + 1))).indicator
        (fun _ => ENNReal.ofReal (r k ^ (-d))) y) + 1 := by
    intro y hy
    have hRy : R ≤ dist y x := by simpa using hy
    by_cases h1 : 1 ≤ dist y x
    · refine le_trans ?_ le_add_self
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith))
    rw [not_le] at h1
    obtain ⟨k, hk1, hk2⟩ := exists_two_pow_le_lt hR hRy
    have hkN : k ∈ Finset.range N := by
      rw [Finset.mem_range]
      by_contra hk
      rw [not_lt] at hk
      have : R * 2 ^ N ≤ R * 2 ^ k := by
        gcongr
        · norm_num
      have := Nat.find_spec hexN
      linarith
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => (ball x (r (k + 1))).indicator
        (fun _ => ENNReal.ofReal (r k ^ (-d))) y) (fun _ _ => bot_le) hkN)
    rw [indicator_of_mem (show y ∈ ball x (r (k + 1)) from hk2)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (hr _) hk1 (by linarith))
  have hS : MeasurableSet (ball x R)ᶜ := measurableSet_ball.compl
  calc ∫⁻ y in (ball x R)ᶜ, ENNReal.ofReal (dist y x ^ (-d)) ∂μ
      ≤ ∫⁻ y in (ball x R)ᶜ, ((∑ k ∈ Finset.range N, (ball x (r (k + 1))).indicator
        (fun _ => ENNReal.ofReal (r k ^ (-d))) y) + 1) ∂μ := setLIntegral_mono' hS hpt
    _ ≤ ∫⁻ y, ((∑ k ∈ Finset.range N, (ball x (r (k + 1))).indicator
        (fun _ => ENNReal.ofReal (r k ^ (-d))) y) + 1) ∂μ :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = (∑ k ∈ Finset.range N, ENNReal.ofReal (r k ^ (-d)) * μ (ball x (r (k + 1)))) +
        μ univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_finsetSum _ fun k _ =>
          (measurable_const.indicator measurableSet_ball)]
        simp [lintegral_indicator_const measurableSet_ball]
    _ ≤ (∑ _k ∈ Finset.range N, ENNReal.ofReal (C * 2 ^ d)) + μ univ := by
        gcongr with k hk
        refine (show _ ≤ ENNReal.ofReal (r k ^ (-d)) * ENNReal.ofReal (C * r (k + 1) ^ d) by
          gcongr; exact hμ _ (hr _)).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        simp only [r]
        rw [Real.mul_rpow hR.le (by positivity), Real.mul_rpow hR.le (by positivity),
          two_pow_rpow_comm, two_pow_rpow_comm, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg hR.le, pow_succ, inv_pow]
        have h2 : (0 : ℝ) < 2 ^ d := by positivity
        have h3 : (0 : ℝ) < R ^ d := Real.rpow_pos_of_pos hR d
        field_simp
    _ ≤ ENNReal.ofReal (C * 2 ^ d * (Real.log (1 / R) / Real.log 2 + 1)) + μ univ := by
        gcongr
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm]
        gcongr

end Dyadic

/-! ## The cutoff profile and radial bumps -/

/-- `χ'` vanishes off the open interval `(−1, 0)`. -/
theorem deriv_chi_eq_zero_of_notMem_Ioo {s : ℝ} (hs : s ∉ Ioo (-1 : ℝ) 0) : deriv chi s = 0 := by
  by_cases hs' : s ∈ Icc (-1 : ℝ) 0
  · have hcd : Continuous (deriv chi) := contDiff_chi.continuous_deriv (by simp)
    have hs1 : s = -1 ∨ s = 0 := by
      rcases hs' with ⟨h1, h2⟩
      rcases h1.eq_or_lt with h | h
      · exact Or.inl h.symm
      rcases h2.eq_or_lt with h' | h'
      · exact Or.inr h'
      exact absurd ⟨h, h'⟩ hs
    rcases hs1 with rfl | rfl
    · refine tendsto_nhds_unique (hcd.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (-1 : ℝ)))) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (deriv_chi_eq_zero fun h => (not_le.2 ht) h.1).symm
    · refine tendsto_nhds_unique (hcd.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (deriv_chi_eq_zero fun h => (not_le.2 ht) h.2).symm
  · exact deriv_chi_eq_zero hs'

/-- `χ' ≤ 0`. -/
theorem deriv_chi_nonpos (s : ℝ) : deriv chi s ≤ 0 := by
  have h := isSlabProfile_neg_chi.deriv_nonneg s
  rw [show (fun s => -chi s) = -chi from rfl, deriv.neg] at h
  linarith

/-- `χ'` is bounded. -/
theorem exists_abs_deriv_chi_le : ∃ M, 0 < M ∧ ∀ s, |deriv chi s| ≤ M := by
  have hcd : Continuous (deriv chi) := contDiff_chi.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hcd.continuousOn
  refine ⟨max M 1, by positivity, fun s => ?_⟩
  by_cases hs : s ∈ Icc (-1 : ℝ) 0
  · exact (hM s hs).trans (le_max_left _ _)
  · rw [deriv_chi_eq_zero hs, abs_zero]; positivity

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The radial bump `φ_{x,r}(y) = χ(‖y − x‖²/r² − 2)`: `1` on `closedBall x r`, `0` off
`ball x (2r)`. -/
def radialBump (x : E) (r : ℝ) (y : E) : ℝ := chi (‖y - x‖ ^ 2 / r ^ 2 - 2)

/-- `φ_{x,r}` is smooth. -/
theorem contDiff_radialBump (x : E) (r : ℝ) : ContDiff ℝ ∞ (radialBump x r) :=
  contDiff_chi.comp ((((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _).sub contDiff_const)

/-- The derivative of `φ_{x,r}`: `χ'(‖y − x‖²/r² − 2) (2/r²) ⟪y − x, ·⟫`. -/
theorem hasFDerivAt_radialBump (x : E) (r : ℝ) (y : E) :
    HasFDerivAt (radialBump x r) ((deriv chi (‖y - x‖ ^ 2 / r ^ 2 - 2) * (2 / r ^ 2)) •
      innerSL ℝ (y - x)) y := by
  have h0 : HasFDerivAt (fun y : E => ‖y - x‖ ^ 2) (2 • (innerSL ℝ (y - x))) y := by
    simpa using HasFDerivAt.norm_sq ((hasFDerivAt_id y).sub_const x)
  have h1 : HasFDerivAt (fun y : E => ‖y - x‖ ^ 2 / r ^ 2 - 2)
      ((r ^ 2)⁻¹ • 2 • innerSL ℝ (y - x)) y := by
    simpa [div_eq_mul_inv] using (h0.mul_const (r ^ 2)⁻¹).sub_const 2
  have h2 := ((contDiff_chi.differentiable (by simp)) (‖y - x‖ ^ 2 / r ^ 2 - 2)).hasDerivAt
  refine (h2.comp_hasFDerivAt y h1).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  ring

/-- `Dφ_{x,r}(y) v = χ'(‖y − x‖²/r² − 2) (2/r²) ⟪y − x, v⟫`. -/
theorem fderiv_radialBump_apply (x : E) (r : ℝ) (y v : E) :
    fderiv ℝ (radialBump x r) y v =
      deriv chi (‖y - x‖ ^ 2 / r ^ 2 - 2) * (2 / r ^ 2) * ⟪y - x, v⟫_ℝ := by
  rw [(hasFDerivAt_radialBump x r y).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]

/-- `0 ≤ φ_{x,r} ≤ 1`. -/
theorem radialBump_mem_Icc (x : E) (r : ℝ) (y : E) : radialBump x r y ∈ Icc (0 : ℝ) 1 :=
  chi_mem_Icc _

/-- `φ_{x,r} = 1` on `closedBall x r`. -/
theorem radialBump_eq_one {x : E} {r : ℝ} (hr : 0 < r) {y : E} (hy : ‖y - x‖ ≤ r) :
    radialBump x r y = 1 := by
  refine chi_of_le ?_
  have : ‖y - x‖ ^ 2 / r ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  linarith

/-- Off `ball x (2r)`, `4 ≤ ‖y − x‖²/r²`. -/
theorem four_le_of_two_mul_le {x : E} {r : ℝ} (hr : 0 < r) {y : E} (hy : 2 * r ≤ ‖y - x‖) :
    4 ≤ ‖y - x‖ ^ 2 / r ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- `φ_{x,r} = 0` off `ball x (2r)`. -/
theorem radialBump_eq_zero {x : E} {r : ℝ} (hr : 0 < r) {y : E} (hy : 2 * r ≤ ‖y - x‖) :
    radialBump x r y = 0 :=
  chi_of_nonneg (by linarith [four_le_of_two_mul_le hr hy])

/-- `Dφ_{x,r} = 0` off `ball x (2r)`. -/
theorem fderiv_radialBump_eq_zero {x : E} {r : ℝ} (hr : 0 < r) {y : E} (hy : 2 * r ≤ ‖y - x‖)
    (v : E) : fderiv ℝ (radialBump x r) y v = 0 := by
  rw [fderiv_radialBump_apply, deriv_chi_eq_zero_of_notMem_Ioo fun h => by
    linarith [h.2, four_le_of_two_mul_le hr hy]]
  ring

/-- `φ_{x,r}` is supported in `closedBall x (2r)`. -/
theorem hasCompactSupport_radialBump (x : E) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (radialBump x r) :=
  HasCompactSupport.intro (isCompact_closedBall x (2 * r)) fun y hy => radialBump_eq_zero hr (by
    rw [mem_closedBall, dist_eq_norm, not_le] at hy; exact hy.le)

/-- `|Dφ_{x,r}(y) v| ≤ (4M/r) ‖v‖` for a bound `M` of `|χ'|`. -/
theorem abs_fderiv_radialBump_apply_le {M : ℝ} (hM : ∀ s, |deriv chi s| ≤ M) (x : E) {r : ℝ}
    (hr : 0 < r) (y v : E) : |fderiv ℝ (radialBump x r) y v| ≤ 4 * M / r * ‖v‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  by_cases hy : 2 * r ≤ ‖y - x‖
  · rw [fderiv_radialBump_eq_zero hr hy, abs_zero]; positivity
  rw [not_le] at hy
  rw [fderiv_radialBump_apply, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / r ^ 2)]
  have h1 := abs_real_inner_le_norm (y - x) v
  calc |deriv chi (‖y - x‖ ^ 2 / r ^ 2 - 2)| * (2 / r ^ 2) * |⟪y - x, v⟫_ℝ|
      ≤ M * (2 / r ^ 2) * (2 * r * ‖v‖) := by
        gcongr
        · exact hM _
        · exact h1.trans (by gcongr)
    _ = 4 * M / r * ‖v‖ := by field_simp; ring

/-- `vol (ball x s) = sᵐ vol (ball 0 1)`. -/
theorem volume_real_ball (x : E) {s : ℝ} (hs : 0 < s) :
    volume.real (ball x s) = s ^ m * volume.real (ball (0 : E) 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume x hs,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- The volume of the unit ball is positive for `m ≥ 1`. -/
theorem volume_real_ball_pos (hm : 0 < m) : 0 < volume.real (ball (0 : E) 1) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nontrivial E := inferInstance
  exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-- A constant on a ball is integrable. -/
theorem integrable_indicator_ball_const {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (x : E) (r c : ℝ) : Integrable ((ball x r).indicator fun _ => c) μ :=
  (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne)

namespace SmoothDomain

variable (D : SmoothDomain m)

/-- `‖ψ ν‖ ≤ 1`. -/
theorem norm_collarField_le (y : E) : ‖D.collarField y‖ ≤ 1 := by
  rw [collarField, norm_smul, Real.norm_of_nonneg (D.collarCutoff_mem_Icc y).1]
  calc D.collarCutoff y * ‖D.normal y‖ ≤ 1 * 1 :=
        mul_le_mul (D.collarCutoff_mem_Icc y).2 (D.norm_normal_le y) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `div (ψ ν)` is bounded. -/
theorem exists_abs_divergence_collarField_le :
    ∃ A, 0 ≤ A ∧ ∀ y, |divergence D.collarField y| ≤ A := by
  have hc : Continuous (divergence D.collarField) :=
    continuousOn_univ.1 (continuousOn_divergence isOpen_univ
      (D.contDiff_collarField.of_le (by simp)).contDiffOn)
  have hs : HasCompactSupport (divergence D.collarField) :=
    D.hasCompactSupport_collarField.mono' (support_divergence_subset _)
  obtain ⟨A, hA⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max A 0, le_max_right _ _, fun y => (hA y).trans (le_max_left _ _)⟩

/-- The field `φ_{x,r} ψ ν` is `C¹`. -/
theorem contDiff_radialBump_smul_collarField (x : E) (r : ℝ) :
    ContDiff ℝ 1 (fun y => radialBump x r y • D.collarField y) :=
  ((contDiff_radialBump x r).of_le (by simp)).smul (D.contDiff_collarField.of_le (by simp))

/-- **The divergence of a localized normal field**: `∫ |div(φ_{x,r} ψ ν)| ≤ C r^{m−1}` for
`0 < r ≤ 1`. -/
theorem exists_integral_abs_divergence_le (hm : 0 < m) : ∃ C, 0 < C ∧ ∀ (x : E) (r : ℝ),
    0 < r → r ≤ 1 →
      ∫ y, |divergence (fun y => radialBump x r y • D.collarField y) y| ≤ C * r ^ (m - 1) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_deriv_chi_le
  obtain ⟨A, hA0, hA⟩ := D.exists_abs_divergence_collarField_le
  set V := volume.real (ball (0 : E) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨(A + 4 * M) * 2 ^ m * V + 1, by positivity, fun x r hr hr1 => ?_⟩
  have hdiv : ∀ y, divergence (fun y => radialBump x r y • D.collarField y) y =
      radialBump x r y * divergence D.collarField y +
        fderiv ℝ (radialBump x r) y (D.collarField y) :=
    fun y => divergence_smul ((contDiff_radialBump x r).differentiable (by simp) y)
      ((D.contDiff_collarField.differentiable (by simp)) y)
  have hpt : ∀ y, |divergence (fun y => radialBump x r y • D.collarField y) y| ≤
      (ball x (2 * r)).indicator (fun _ => A + 4 * M / r) y := by
    intro y
    rw [hdiv]
    by_cases hy : y ∈ ball x (2 * r)
    · rw [indicator_of_mem hy]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (radialBump_mem_Icc x r y).1]
        calc radialBump x r y * |divergence D.collarField y| ≤ 1 * A :=
              mul_le_mul (radialBump_mem_Icc x r y).2 (hA y) (abs_nonneg _) zero_le_one
          _ = A := one_mul A
      · refine (abs_fderiv_radialBump_apply_le hM x hr y _).trans ?_
        have := D.norm_collarField_le y
        calc 4 * M / r * ‖D.collarField y‖ ≤ 4 * M / r * 1 := by gcongr
          _ = 4 * M / r := mul_one _
    · rw [indicator_of_notMem hy]
      have hy' : 2 * r ≤ ‖y - x‖ := by
        rw [mem_ball, dist_eq_norm, not_lt] at hy; exact hy
      rw [radialBump_eq_zero hr hy', fderiv_radialBump_eq_zero hr hy']
      simp
  have hint : Integrable fun y => |divergence (fun y => radialBump x r y • D.collarField y) y| :=
    (integrable_divergence (D.contDiff_radialBump_smul_collarField x r)
      ((hasCompactSupport_radialBump x hr).smul_right)).abs
  calc ∫ y, |divergence (fun y => radialBump x r y • D.collarField y) y|
      ≤ ∫ y, (ball x (2 * r)).indicator (fun _ => A + 4 * M / r) y :=
        integral_mono hint (integrable_indicator_ball_const x _ _) hpt
    _ = (2 * r) ^ m * V * (A + 4 * M / r) := by
        rw [integral_indicator_const _ measurableSet_ball, volume_real_ball x (by positivity),
          smul_eq_mul]
    _ = 2 ^ m * V * r ^ (m - 1) * (A * r + 4 * M) := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel, mul_pow, pow_succ]
        field_simp
        ring
    _ ≤ 2 ^ m * V * r ^ (m - 1) * (A + 4 * M) := by
        gcongr
        exact mul_le_of_le_one_right hA0 hr1
    _ ≤ ((A + 4 * M) * 2 ^ m * V + 1) * r ^ (m - 1) := by
        nlinarith [pow_nonneg hr.le (m - 1)]

/-- `|slab q ε φ_{x,r}| ≤ ∫ |div(φ_{x,r} ψ ν)|` for a profile with `|q| ≤ 1` and small `ε`. -/
theorem abs_slab_radialBump_le {q : ℝ → ℝ} {a b : ℝ} (hq : IsSlabProfile q a b)
    (hq1 : ∀ s, |q s| ≤ 1) {ε : ℝ} (hε : 0 < ε) (hεδ : (|a| + |b|) * ε ≤ D.collarRadius / 2)
    (x : E) {r : ℝ} (hr : 0 < r) :
    |D.slab q ε (radialBump x r)| ≤
      ∫ y, |divergence (fun y => radialBump x r y • D.collarField y) y| := by
  rw [slab_eq_neg_integral hq ((contDiff_radialBump x r).of_le (by simp)) hε hεδ, abs_neg]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ?_ (Eventually.of_forall fun y => ?_))
  · exact (integrable_divergence (D.contDiff_radialBump_smul_collarField x r)
      ((hasCompactSupport_radialBump x hr).smul_right)).abs
  · simp only [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hq1 _)

/-- `∫ φ_{x,r} dσ ≤ C r^{m−1}` for `0 < r ≤ 1`. -/
theorem exists_integral_radialBump_le (hm : 0 < m) : ∃ C, 0 < C ∧ ∀ (x : E) (r : ℝ),
    0 < r → r ≤ 1 → ∫ y, radialBump x r y ∂D.surfaceMeasure ≤ C * r ^ (m - 1) := by
  obtain ⟨C, hC, h⟩ := D.exists_integral_abs_divergence_le hm
  refine ⟨C, hC, fun x r hr hr1 => ?_⟩
  refine le_of_tendsto (tendsto_surfaceSlab_integral (contDiff_radialBump x r).continuous) ?_
  filter_upwards [Ioc_mem_nhdsGT (half_pos D.collarRadius_pos)] with ε hε
  have hεδ : (|(-1 : ℝ)| + |(0 : ℝ)|) * ε ≤ D.collarRadius / 2 := by simpa using hε.2
  refine (le_abs_self _).trans ((D.abs_slab_radialBump_le isSlabProfile_neg_chi
    (fun s => ?_) hε.1 hεδ x hr).trans (h x r hr hr1))
  rw [abs_neg, abs_of_nonneg (chi_mem_Icc s).1]
  exact (chi_mem_Icc s).2

/-- `σ (ball x r) ≤ ∫ φ_{x,r} dσ`. -/
theorem measureReal_ball_le_integral_radialBump (x : E) {r : ℝ} (hr : 0 < r) :
    D.surfaceMeasure.real (ball x r) ≤ ∫ y, radialBump x r y ∂D.surfaceMeasure := by
  rw [← integral_indicator_one measurableSet_ball]
  refine integral_mono ((integrable_const 1).indicator measurableSet_ball)
    ((contDiff_radialBump x r).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialBump x hr)) fun y => ?_
  by_cases hy : y ∈ ball x r
  · rw [indicator_of_mem hy, Pi.one_apply, radialBump_eq_one hr
      (by rw [mem_ball, dist_eq_norm] at hy; exact hy.le)]
  · rw [indicator_of_notMem hy]; exact (radialBump_mem_Icc x r y).1

/-- **Upper Ahlfors regularity**: `σ (ball x r) ≤ C r^{m−1}` for every centre `x` and every
radius `r > 0`. -/
theorem exists_surfaceMeasure_ball_le (hm : 0 < m) : ∃ C, 0 < C ∧ ∀ (x : E) (r : ℝ), 0 < r →
    D.surfaceMeasure.real (ball x r) ≤ C * r ^ (m - 1) := by
  obtain ⟨C, hC, h⟩ := D.exists_integral_radialBump_le hm
  set S := D.surfaceMeasure.real univ
  have hS : 0 ≤ S := measureReal_nonneg
  refine ⟨C + S, by positivity, fun x r hr => ?_⟩
  rcases le_or_gt r 1 with hr1 | hr1
  · refine (D.measureReal_ball_le_integral_radialBump x hr).trans ((h x r hr hr1).trans ?_)
    nlinarith [pow_nonneg hr.le (m - 1)]
  · have h1 : 1 ≤ r ^ (m - 1) := one_le_pow₀ hr1.le
    calc D.surfaceMeasure.real (ball x r) ≤ S := measureReal_mono (subset_univ _)
      _ ≤ S * r ^ (m - 1) := le_mul_of_one_le_right hS h1
      _ ≤ (C + S) * r ^ (m - 1) := by nlinarith

/-- **Upper Ahlfors regularity**, `ENNReal` form. -/
theorem exists_surfaceMeasure_ball_le_ofReal (hm : 0 < m) : ∃ C, 0 < C ∧ ∀ (x : E) (r : ℝ),
    0 < r → D.surfaceMeasure (ball x r) ≤ ENNReal.ofReal (C * r ^ (m - 1)) := by
  obtain ⟨C, hC, h⟩ := D.exists_surfaceMeasure_ball_le hm
  refine ⟨C, hC, fun x r hr => ?_⟩
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (h x r hr)

/-! ## Lower bounds through a constant direction -/

/-- `φ_{x,r}` vanishes, with its derivative, off `closedBall x (2r)`. -/
theorem radialBump_eq_zero_of_notMem_closedBall {x : E} {r : ℝ} (hr : 0 < r) {y : E}
    (hy : y ∉ closedBall x (2 * r)) : radialBump x r y = 0 :=
  radialBump_eq_zero hr (by rw [mem_closedBall, dist_eq_norm, not_le] at hy; exact hy.le)

/-- **Comparison with a constant direction**: for `‖e‖ ≤ 1`,
`∫ χ(ρ/ε) Dφ_{x,r}(e) ≤ Λ_ε φ_{x,r}`, by integration by parts and `⟪e, ν⟫ ≤ 1`. -/
theorem integral_chi_mul_fderiv_le_surfaceSlab (x : E) {r : ℝ} (hr : 0 < r) {e : E}
    (he : ‖e‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ y, chi (D.ρ y / ε) * fderiv ℝ (radialBump x r) y e ≤ D.surfaceSlab ε (radialBump x r) := by
  set g := radialBump x r
  have hg : ContDiff ℝ 1 g := (contDiff_radialBump x r).of_le (by simp)
  have hF : ContDiff ℝ 1 (fun y => g y • e) := hg.smul contDiff_const
  have hFc : HasCompactSupport (fun y => g y • e) := (hasCompactSupport_radialBump x hr).smul_right
  have hdivF : ∀ y, divergence (fun y => g y • e) y = fderiv ℝ g y e := by
    intro y
    rw [divergence_smul (hg.differentiable one_ne_zero y) (differentiableAt_const _)]
    simp [divergence]
  have hchi : ContDiff ℝ 1 (fun y => chi (D.ρ y / ε)) :=
    contDiff_comp_div (contDiff_chi.of_le (by simp)) ε
  have hibp := integral_mul_divergence_eq_neg isOpen_univ hF.contDiffOn hchi (subset_univ _)
    (Or.inr hFc)
  simp only [hdivF] at hibp
  rw [hibp, surfaceSlab, slab, ← integral_neg]
  have hX : Integrable fun y => ⟪g y • e, gradient (fun y => chi (D.ρ y / ε)) y⟫_ℝ := by
    refine Continuous.integrable_of_hasCompactSupport
      ((hF.continuous).inner (continuous_gradient_of_contDiff hchi)) ?_
    refine HasCompactSupport.intro (isCompact_closedBall x (2 * r)) fun y hy => ?_
    simp [g, radialBump_eq_zero_of_notMem_closedBall hr hy]
  have hY := integrable_mul_slabWeight (D := D) (g := g) isSlabProfile_neg_chi hε
    (by simpa using hε1) hg.continuous
  refine integral_mono hX.neg hY fun y => ?_
  have hw : D.slabWeight (fun s => -chi s) ε y = -D.slabWeight chi ε y := by
    simp only [slabWeight]
    rw [show (fun s => -chi s) = -chi from rfl, deriv.neg]
    ring
  have hw0 : 0 ≤ -D.slabWeight chi ε y := by
    rw [← hw]; exact slabWeight_nonneg isSlabProfile_neg_chi hε y
  have hi := inner_gradient_comp_div (D := D) (fun y => g y • e)
    (contDiff_chi.differentiable (by simp)) ε y
  simp only at hi ⊢
  rw [hi, hw, real_inner_smul_left]
  have hin : ⟪e, D.normal y⟫_ℝ ≤ 1 :=
    (real_inner_le_norm _ _).trans (by
      nlinarith [D.norm_normal_le y, norm_nonneg e, norm_nonneg (D.normal y)])
  have hg0 : 0 ≤ g y := (radialBump_mem_Icc x r y).1
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hin) hg0) hw0]

/-- `y ↦ χ(ρ y/ε) Dφ_{x,r}(y) e` is integrable. -/
theorem integrable_chi_mul_fderiv (x : E) {r : ℝ} (hr : 0 < r) (ε : ℝ) (e : E) :
    Integrable fun y => chi (D.ρ y / ε) * fderiv ℝ (radialBump x r) y e := by
  refine Continuous.integrable_of_hasCompactSupport
    ((contDiff_chi.continuous.comp (D.continuous.div_const ε)).mul
      (((contDiff_radialBump x r).continuous_fderiv (by simp)).clm_apply continuous_const)) ?_
  refine HasCompactSupport.intro (isCompact_closedBall x (2 * r)) fun y hy => ?_
  rw [mem_closedBall, dist_eq_norm, not_le] at hy
  rw [fderiv_radialBump_eq_zero hr hy.le, mul_zero]

/-- The second-order Taylor bound of `ρ` at a boundary point `ξ`, for `‖y − ξ‖ ≤ 1`. -/
theorem exists_taylor_at_boundary : ∃ L, 0 < L ∧ ∀ ξ ∈ D.boundary, ∀ y : E, ‖y - ξ‖ ≤ 1 →
    |D.ρ y - ⟪gradient D.ρ ξ, y - ξ⟫_ℝ| ≤ L * ‖y - ξ‖ ^ 2 := by
  obtain ⟨R, -, hR, L, hL, -, htay⟩ := D.exists_taylor_bound
  refine ⟨L, hL, fun ξ hξ y hy => ?_⟩
  have hξρ : D.ρ ξ = 0 := hξ
  have hξR : ‖ξ‖ < R := by
    have := hR (show D.ρ ξ ≤ 1 by rw [hξρ]; norm_num)
    rwa [mem_ball_zero_iff] at this
  have hyB : y ∈ closedBall (0 : E) (R + 1) := by
    rw [mem_closedBall_zero_iff]
    calc ‖y‖ = ‖ξ + (y - ξ)‖ := by rw [add_sub_cancel]
      _ ≤ ‖ξ‖ + ‖y - ξ‖ := norm_add_le _ _
      _ ≤ R + 1 := by linarith
  have := htay ξ (D.mem_closedBall_of_mem_boundary hR hξ) y hyB
  rwa [hξρ, sub_zero] at this

/-- `⟪u, ν ξ⟫ = ‖∇ρ ξ‖⁻¹ ⟪∇ρ ξ, u⟫`. -/
theorem inner_normal_eq (ξ u : E) :
    ⟪u, D.normal ξ⟫_ℝ = ‖gradient D.ρ ξ‖⁻¹ * ⟪gradient D.ρ ξ, u⟫_ℝ := by
  simp only [normal, real_inner_smul_right]
  rw [real_inner_comm]

/-- **The negative part of the localized integrand**: with the Taylor constant `L` and
`‖∇ρ ξ‖ ≥ c`, `χ(ρ/ε) Dφ_{ξ,r}(ν ξ) ≥ −8ML/c` on `ball ξ (2r)` and `≥ 0` off it. -/
theorem neg_indicator_le_chi_mul_fderiv {ξ : E} {L c M r ε : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hM : ∀ s, |deriv chi s| ≤ M) (hG : c ≤ ‖gradient D.ρ ξ‖)
    (hTay : ∀ y : E, ‖y - ξ‖ ≤ 1 → |D.ρ y - ⟪gradient D.ρ ξ, y - ξ⟫_ℝ| ≤ L * ‖y - ξ‖ ^ 2)
    (hr : 0 < r) (hr4 : r ≤ 1 / 4) (hε : 0 < ε) (y : E) :
    -(ball ξ (2 * r)).indicator (fun _ => 8 * M * L / c) y ≤
      chi (D.ρ y / ε) * fderiv ℝ (radialBump ξ r) y (D.normal ξ) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hK0 : 0 ≤ 8 * M * L / c := by positivity
  by_cases hy : y ∈ ball ξ (2 * r)
  swap
  · rw [indicator_of_notMem hy, neg_zero]
    have hy' : 2 * r ≤ ‖y - ξ‖ := by rwa [mem_ball, dist_eq_norm, not_lt] at hy
    rw [fderiv_radialBump_eq_zero hr hy', mul_zero]
  rw [indicator_of_mem hy, fderiv_radialBump_apply]
  have hchi01 := chi_mem_Icc (D.ρ y / ε)
  have hd0 : deriv chi (‖y - ξ‖ ^ 2 / r ^ 2 - 2) ≤ 0 := deriv_chi_nonpos _
  have hdM : -M ≤ deriv chi (‖y - ξ‖ ^ 2 / r ^ 2 - 2) :=
    (abs_le.1 (hM (‖y - ξ‖ ^ 2 / r ^ 2 - 2))).1
  generalize deriv chi (‖y - ξ‖ ^ 2 / r ^ 2 - 2) = d at hd0 hdM ⊢
  have h2r : 0 < 2 / r ^ 2 := by positivity
  have hy' : ‖y - ξ‖ < 2 * r := by rwa [mem_ball, dist_eq_norm] at hy
  by_cases hip : ⟪y - ξ, D.normal ξ⟫_ℝ ≤ 0
  · have h1 : 0 ≤ d * (2 / r ^ 2) * ⟪y - ξ, D.normal ξ⟫_ℝ :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hd0 h2r.le) hip
    have := mul_nonneg hchi01.1 h1
    linarith
  push Not at hip
  by_cases hρ : 0 ≤ D.ρ y
  · rw [chi_of_nonneg (div_nonneg hρ hε.le), zero_mul]; linarith
  push Not at hρ
  have hT := hTay y (by linarith)
  have hGu : ⟪gradient D.ρ ξ, y - ξ⟫_ℝ ≤ L * ‖y - ξ‖ ^ 2 := by linarith [(abs_le.1 hT).1]
  have hu2 : ‖y - ξ‖ ^ 2 ≤ 4 * r ^ 2 := by nlinarith [norm_nonneg (y - ξ)]
  have hGpos : 0 < ‖gradient D.ρ ξ‖ := hc.trans_le hG
  have hip' : ⟪y - ξ, D.normal ξ⟫_ℝ ≤ 4 * L * r ^ 2 / c := by
    rw [D.inner_normal_eq]
    calc ‖gradient D.ρ ξ‖⁻¹ * ⟪gradient D.ρ ξ, y - ξ⟫_ℝ
        ≤ ‖gradient D.ρ ξ‖⁻¹ * (4 * L * r ^ 2) := by gcongr; nlinarith
      _ ≤ c⁻¹ * (4 * L * r ^ 2) := by gcongr
      _ = 4 * L * r ^ 2 / c := by ring
  generalize ⟪y - ξ, D.normal ξ⟫_ℝ = ip at hip hip' ⊢
  have h1 : (-d) * ip ≤ M * (4 * L * r ^ 2 / c) := mul_le_mul (by linarith) hip' hip.le hM0
  have h2 : chi (D.ρ y / ε) * ((-d) * ip) ≤ M * (4 * L * r ^ 2 / c) := by
    have := mul_le_mul hchi01.2 h1 (mul_nonneg (by linarith) hip.le) zero_le_one
    linarith
  have hK : 8 * M * L / c = (2 / r ^ 2) * (M * (4 * L * r ^ 2 / c)) := by
    field_simp; ring
  have he : chi (D.ρ y / ε) * (d * (2 / r ^ 2) * ip) =
      -((2 / r ^ 2) * (chi (D.ρ y / ε) * ((-d) * ip))) := by ring
  rw [he, hK, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left h2 h2r.le

/-- **The interior ball**: for `θ² = 2 + s₀` with `χ' < −1/2` on `(s₀ − η, s₀ + η)`, `λ ≤ η/10`,
`36 L r ≤ c` and `ε ≤ c r / 4`, on `ball (ξ − θ r ν ξ) (λ r)` the integrand
`χ(ρ/ε) Dφ_{ξ,r}(ν ξ)` is at least `1/(2r)`. -/
theorem le_chi_mul_fderiv_of_mem_ball {ξ : E} (hξ : ξ ∈ D.boundary) {L c s₀ η θ lam r ε : ℝ}
    (hL : 0 < L) (hG : c ≤ ‖gradient D.ρ ξ‖)
    (hTay : ∀ y : E, ‖y - ξ‖ ≤ 1 → |D.ρ y - ⟪gradient D.ρ ξ, y - ξ⟫_ℝ| ≤ L * ‖y - ξ‖ ^ 2)
    (hηs : ∀ s, |s - s₀| < η → deriv chi s < -1 / 2) (hθ2 : θ ^ 2 = 2 + s₀) (hθ1 : 1 ≤ θ)
    (hθ2' : θ ≤ 2) (hlam : 0 < lam) (hlam1 : lam ≤ 1 / 2) (hlamη : lam ≤ η / 10) (hr : 0 < r)
    (hr4 : r ≤ 1 / 4) (hrL : 36 * L * r ≤ c) (hε : 0 < ε) (hεr : ε ≤ c / 4 * r) {y : E}
    (hy : y ∈ ball (ξ - (θ * r) • D.normal ξ) (lam * r)) :
    1 / (2 * r) ≤ chi (D.ρ y / ε) * fderiv ℝ (radialBump ξ r) y (D.normal ξ) := by
  have hν₀ : ‖D.normal ξ‖ = 1 := D.norm_normal_of_mem_boundary hξ
  have hGν : ⟪gradient D.ρ ξ, D.normal ξ⟫_ℝ = ‖gradient D.ρ ξ‖ := by
    rw [real_inner_comm]; exact D.inner_normal_gradient ξ
  rw [fderiv_radialBump_apply]
  obtain ⟨w, hwdef⟩ : ∃ w, w = y - (ξ - (θ * r) • D.normal ξ) := ⟨_, rfl⟩
  have hw : ‖w‖ < lam * r := by rwa [mem_ball, dist_eq_norm, ← hwdef] at hy
  obtain ⟨t, htdef⟩ : ∃ t, t = θ * r := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [htdef]; positivity
  have hu : y - ξ = w - t • D.normal ξ := by rw [hwdef, htdef]; abel
  have hwν : |⟪w, D.normal ξ⟫_ℝ| ≤ ‖w‖ := by
    have := abs_real_inner_le_norm w (D.normal ξ); rwa [hν₀, mul_one] at this
  have hip_eq : ⟪y - ξ, D.normal ξ⟫_ℝ = ⟪w, D.normal ξ⟫_ℝ - t := by
    rw [hu, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀]
    ring
  have htr : r ≤ t := by rw [htdef]; nlinarith
  have htr2 : t ≤ 2 * r := by rw [htdef]; nlinarith
  have hip_le : ⟪y - ξ, D.normal ξ⟫_ℝ ≤ -(r / 2) := by
    rw [hip_eq]
    have := (abs_le.1 hwν).2
    nlinarith
  have hnorm_u : ‖y - ξ‖ ^ 2 = ‖w‖ ^ 2 - 2 * t * ⟪w, D.normal ξ⟫_ℝ + t ^ 2 := by
    rw [hu, norm_sub_sq_real, real_inner_smul_right, norm_smul, hν₀, Real.norm_eq_abs,
      abs_of_nonneg ht0]
    ring
  have ht2 : t ^ 2 = (2 + s₀) * r ^ 2 := by rw [htdef, mul_pow, hθ2]
  have hs : |(‖y - ξ‖ ^ 2 / r ^ 2 - 2) - s₀| < η := by
    have hr2 : 0 < r ^ 2 := by positivity
    have he : (‖y - ξ‖ ^ 2 / r ^ 2 - 2) - s₀ =
        (‖w‖ ^ 2 - 2 * t * ⟪w, D.normal ξ⟫_ℝ) / r ^ 2 := by
      rw [hnorm_u]; field_simp; rw [ht2]; ring
    rw [he, abs_div, abs_of_pos hr2, div_lt_iff₀ hr2]
    have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
    have hab : |‖w‖ ^ 2 - 2 * t * ⟪w, D.normal ξ⟫_ℝ| ≤ ‖w‖ ^ 2 + 2 * t * ‖w‖ := by
      refine (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (sq_nonneg _)]) ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * t)]
      exact mul_le_mul_of_nonneg_left hwν (by positivity)
    refine lt_of_le_of_lt hab ?_
    have h1 : ‖w‖ ^ 2 ≤ (lam * r) ^ 2 := pow_le_pow_left₀ hw0 hw.le 2
    have h2 : 2 * t * ‖w‖ ≤ 2 * (2 * r) * (lam * r) := by gcongr
    have h3 : (lam * r) ^ 2 ≤ lam / 2 * r ^ 2 := by
      rw [mul_pow]; gcongr; nlinarith
    have hη : 0 < η := by linarith
    nlinarith
  have hdlt := hηs _ hs
  have hlr : lam * r ≤ r / 2 := by nlinarith
  have hρy : D.ρ y ≤ -ε := by
    have hu1 : ‖y - ξ‖ ≤ 3 * r := by
      rw [hu]
      calc ‖w - t • D.normal ξ‖ ≤ ‖w‖ + ‖t • D.normal ξ‖ := norm_sub_le _ _
        _ = ‖w‖ + t := by rw [norm_smul, hν₀, Real.norm_eq_abs, abs_of_nonneg ht0, mul_one]
        _ ≤ 3 * r := by linarith
    have hT := hTay y (by linarith)
    have h1 : D.ρ y ≤ ⟪gradient D.ρ ξ, y - ξ⟫_ℝ + L * ‖y - ξ‖ ^ 2 := by
      linarith [(abs_le.1 hT).2]
    have h2 : ⟪gradient D.ρ ξ, y - ξ⟫_ℝ = ⟪gradient D.ρ ξ, w⟫_ℝ - t * ‖gradient D.ρ ξ‖ := by
      rw [hu, inner_sub_right, real_inner_smul_right, hGν]
    have h3 : ⟪gradient D.ρ ξ, w⟫_ℝ ≤ ‖gradient D.ρ ξ‖ * (lam * r) :=
      (real_inner_le_norm _ _).trans (by gcongr)
    have h4 : ‖y - ξ‖ ^ 2 ≤ 9 * r ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hu1 2
      linarith [show (3 * r) ^ 2 = 9 * r ^ 2 by ring]
    have h6b : ‖gradient D.ρ ξ‖ * (lam * r - t) ≤ ‖gradient D.ρ ξ‖ * (-(r / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have h6c : ‖gradient D.ρ ξ‖ * (-(r / 2)) ≤ -(c * r / 2) := by
      have := mul_le_mul_of_nonneg_right hG (by positivity : (0 : ℝ) ≤ r / 2)
      linarith
    have h8 : L * ‖y - ξ‖ ^ 2 ≤ L * (9 * r ^ 2) := mul_le_mul_of_nonneg_left h4 hL.le
    have h9 : L * (9 * r ^ 2) ≤ c * r / 4 := by
      have := mul_le_mul_of_nonneg_right hrL (by positivity : (0 : ℝ) ≤ r / 4)
      calc L * (9 * r ^ 2) = 36 * L * r * (r / 4) := by ring
        _ ≤ c * (r / 4) := this
        _ = c * r / 4 := by ring
    have h10 : ‖gradient D.ρ ξ‖ * (lam * r) - t * ‖gradient D.ρ ξ‖ =
        ‖gradient D.ρ ξ‖ * (lam * r - t) := by ring
    linarith
  have hchi1 : chi (D.ρ y / ε) = 1 := chi_of_le (by rw [div_le_iff₀ hε]; linarith)
  rw [hchi1, one_mul]
  have hprod : 1 / 2 * (r / 2) ≤
      (-deriv chi (‖y - ξ‖ ^ 2 / r ^ 2 - 2)) * (-⟪y - ξ, D.normal ξ⟫_ℝ) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  calc 1 / (2 * r) = (2 / r ^ 2) * (1 / 2 * (r / 2)) := by field_simp
    _ ≤ (2 / r ^ 2) * ((-deriv chi (‖y - ξ‖ ^ 2 / r ^ 2 - 2)) * (-⟪y - ξ, D.normal ξ⟫_ℝ)) := by
        gcongr
    _ = deriv chi (‖y - ξ‖ ^ 2 / r ^ 2 - 2) * (2 / r ^ 2) * ⟪y - ξ, D.normal ξ⟫_ℝ := by ring

/-- **The localized lower bound**: there are `r₀, c₁, c > 0` with
`∫ χ(ρ/ε) Dφ_{ξ,r}(ν ξ) ≥ c r^{m−1}` for `ξ ∈ ∂Ω`, `0 < r ≤ r₀` and `0 < ε ≤ c₁ r`: an
interior ball of radius `λ r` lies in `{ρ ≤ −ε}`, where the integrand is at least `1/(2r)`
(`le_chi_mul_fderiv_of_mem_ball`), and the negative part is bounded on `ball ξ (2r)`
(`neg_indicator_le_chi_mul_fderiv`). -/
theorem exists_integral_chi_mul_fderiv_ge (hm : 0 < m) : ∃ r₀ c₁ c : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
    0 < c₁ ∧ 0 < c ∧ ∀ ξ ∈ D.boundary, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ ε : ℝ, 0 < ε → ε ≤ c₁ * r →
      c * r ^ (m - 1) ≤ ∫ y, chi (D.ρ y / ε) * fderiv ℝ (radialBump ξ r) y (D.normal ξ) := by
  obtain ⟨δ, hδ, -, cg, hcg, hcol⟩ := D.exists_collar
  obtain ⟨L, hL, hTay⟩ := D.exists_taylor_at_boundary
  obtain ⟨M, hM0, hM⟩ := exists_abs_deriv_chi_le
  obtain ⟨s₀, η, hs₀, hη, hηs⟩ := exists_deriv_chi_lt
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = Real.sqrt (2 + s₀) := ⟨_, rfl⟩
  have hθ2 : θ ^ 2 = 2 + s₀ := by rw [hθdef]; exact Real.sq_sqrt (by linarith [hs₀.1])
  have hθ0 : 0 ≤ θ := by rw [hθdef]; exact Real.sqrt_nonneg _
  have hθ1 : 1 ≤ θ := by nlinarith [hs₀.1]
  have hθ2' : θ ≤ 2 := by nlinarith [hs₀.2]
  obtain ⟨lam, hlamdef⟩ : ∃ lam, lam = min (1 / 2 : ℝ) (η / 10) := ⟨_, rfl⟩
  have hlam : 0 < lam := by rw [hlamdef]; exact lt_min (by norm_num) (by positivity)
  have hlam1 : lam ≤ 1 / 2 := by rw [hlamdef]; exact min_le_left _ _
  have hlamη : lam ≤ η / 10 := by rw [hlamdef]; exact min_le_right _ _
  obtain ⟨K, hKdef⟩ : ∃ K, K = 8 * M * L / cg := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hKdef]; positivity
  obtain ⟨V, hVdef⟩ : ∃ V, V = volume.real (ball (0 : E) 1) := ⟨_, rfl⟩
  have hV : 0 < V := by rw [hVdef]; exact volume_real_ball_pos hm
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀, r₀ =
      min (1 / 4 : ℝ) (min (cg / (36 * L)) (lam ^ m / (8 * K * 2 ^ m))) := ⟨_, rfl⟩
  have hr₀ : 0 < r₀ := by
    rw [hr₀def]; exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨r₀, cg / 4, V * lam ^ m / 4, hr₀, by rw [hr₀def]; exact min_le_left _ _,
    by positivity, by positivity, ?_⟩
  intro ξ hξ r hr hrr₀ ε hε hεr
  have hr4 : r ≤ 1 / 4 := hrr₀.trans (by rw [hr₀def]; exact min_le_left _ _)
  have hrL : 36 * L * r ≤ cg := by
    have : r ≤ cg / (36 * L) :=
      hrr₀.trans (by rw [hr₀def]; exact (min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hrK : r ≤ lam ^ m / (8 * K * 2 ^ m) :=
    hrr₀.trans (by rw [hr₀def]; exact (min_le_right _ _).trans (min_le_right _ _))
  have hG := D.le_norm_gradient_of_mem_boundary hδ hcol hξ
  have hpt : ∀ y, (ball (ξ - (θ * r) • D.normal ξ) (lam * r)).indicator (fun _ => 1 / (2 * r)) y -
      (ball ξ (2 * r)).indicator (fun _ => K) y ≤
        chi (D.ρ y / ε) * fderiv ℝ (radialBump ξ r) y (D.normal ξ) := by
    intro y
    have hgen := D.neg_indicator_le_chi_mul_fderiv hcg hL hM hG (hTay ξ hξ) hr hr4 hε y
    rw [← hKdef] at hgen
    by_cases hyp : y ∈ ball (ξ - (θ * r) • D.normal ξ) (lam * r)
    · rw [indicator_of_mem hyp]
      have hind : 0 ≤ (ball ξ (2 * r)).indicator (fun _ => K) y :=
        indicator_nonneg (fun _ _ => hK0.le) y
      have := D.le_chi_mul_fderiv_of_mem_ball hξ hL hG (hTay ξ hξ) hηs hθ2 hθ1 hθ2' hlam
        hlam1 hlamη hr hr4 hrL hε (by linarith) hyp
      linarith
    · rw [indicator_of_notMem hyp, zero_sub]; exact hgen
  have hlow := integral_mono ((integrable_indicator_ball_const _ _ _).sub
    (integrable_indicator_ball_const ξ _ _)) (D.integrable_chi_mul_fderiv ξ hr ε _) hpt
  simp only [Pi.sub_apply] at hlow
  rw [integral_sub (integrable_indicator_ball_const _ _ _) (integrable_indicator_ball_const ξ _ _),
    integral_indicator_const _ measurableSet_ball, integral_indicator_const _ measurableSet_ball,
    volume_real_ball _ (by positivity), volume_real_ball ξ (by positivity), smul_eq_mul,
    smul_eq_mul, ← hVdef] at hlow
  refine le_trans ?_ hlow
  have hrK' : 2 ^ m * K * r ≤ lam ^ m / 8 := by
    rw [le_div_iff₀ (by positivity)] at hrK; nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have key : (lam * r) ^ (k + 1) * V * (1 / (2 * r)) - (2 * r) ^ (k + 1) * V * K -
      V * lam ^ (k + 1) / 4 * r ^ k = V * r ^ k * (lam ^ (k + 1) / 4 - 2 ^ (k + 1) * K * r) := by
    rw [mul_pow, mul_pow, pow_succ r, pow_succ 2]
    field_simp
    ring
  have : 0 ≤ V * r ^ k * (lam ^ (k + 1) / 4 - 2 ^ (k + 1) * K * r) :=
    mul_nonneg (by positivity) (by nlinarith [pow_pos hlam (k + 1)])
  linarith

/-- `σ (ball ξ (2r)) ≥ ∫ φ_{ξ,r} dσ`. -/
theorem integral_radialBump_le_measureReal_ball (x : E) {r : ℝ} (hr : 0 < r) :
    ∫ y, radialBump x r y ∂D.surfaceMeasure ≤ D.surfaceMeasure.real (ball x (2 * r)) := by
  rw [← integral_indicator_one measurableSet_ball]
  refine integral_mono ((contDiff_radialBump x r).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialBump x hr)) ((integrable_const 1).indicator measurableSet_ball)
    fun y => ?_
  by_cases hy : y ∈ ball x (2 * r)
  · rw [indicator_of_mem hy, Pi.one_apply]; exact (radialBump_mem_Icc x r y).2
  · rw [indicator_of_notMem hy, radialBump_eq_zero hr
      (by rw [mem_ball, dist_eq_norm, not_lt] at hy; exact hy)]

/-- **Lower Ahlfors regularity**: `σ (ball ξ r) ≥ c r^{m−1}` for `ξ ∈ ∂Ω` and `0 < r ≤ r₀`. -/
theorem exists_le_surfaceMeasure_ball (hm : 0 < m) : ∃ r₀ c : ℝ, 0 < r₀ ∧ 0 < c ∧
    ∀ ξ ∈ D.boundary, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      c * r ^ (m - 1) ≤ D.surfaceMeasure.real (ball ξ r) := by
  obtain ⟨r₁, c₁, c, hr₁, hr₁4, hc₁, hc, h⟩ := D.exists_integral_chi_mul_fderiv_ge hm
  refine ⟨2 * r₁, c / 2 ^ (m - 1), by positivity, by positivity, fun ξ hξ r hr hrr => ?_⟩
  have hr' : 0 < r / 2 := by positivity
  have hrr' : r / 2 ≤ r₁ := by linarith
  have hlow : c * (r / 2) ^ (m - 1) ≤ ∫ y, radialBump ξ (r / 2) y ∂D.surfaceMeasure := by
    refine ge_of_tendsto (tendsto_surfaceSlab_integral (contDiff_radialBump ξ _).continuous) ?_
    filter_upwards [Ioc_mem_nhdsGT (lt_min (mul_pos hc₁ hr') one_pos)] with ε hε
    refine (h ξ hξ (r / 2) hr' hrr' ε hε.1 (hε.2.trans (min_le_left _ _))).trans ?_
    exact D.integral_chi_mul_fderiv_le_surfaceSlab ξ hr' (D.norm_normal_le ξ) hε.1
      (hε.2.trans (min_le_right _ _))
  have hup := D.integral_radialBump_le_measureReal_ball ξ hr'
  rw [show 2 * (r / 2) = r by ring] at hup
  calc c / 2 ^ (m - 1) * r ^ (m - 1) = c * (r / 2) ^ (m - 1) := by rw [div_pow]; ring
    _ ≤ D.surfaceMeasure.real (ball ξ r) := hlow.trans hup

/-- `‖∇ρ‖` is bounded on `{|ρ| ≤ 1}`. -/
theorem exists_norm_gradient_le : ∃ G, 0 < G ∧ ∀ y, |D.ρ y| ≤ 1 → ‖gradient D.ρ y‖ ≤ G := by
  obtain ⟨G, hG⟩ := (D.isCompact_abs_le le_rfl).exists_bound_of_continuousOn
    (continuous_norm.comp D.continuous_gradient).continuousOn
  refine ⟨max G 1, by positivity, fun y hy => ?_⟩
  have := hG y hy
  simp only [Function.comp_apply, norm_norm] at this
  exact this.trans (le_max_left _ _)

/-- **Lower slab volumes in balls**: `vol ({−ε < ρ < 0} ∩ ball ξ r) ≥ c ε r^{m−1}` for
`ξ ∈ ∂Ω`, `0 < r ≤ r₀` and `0 < ε ≤ c₁ r`. -/
theorem exists_le_volume_slab_inter_ball (hm : 0 < m) : ∃ r₀ c₁ c : ℝ, 0 < r₀ ∧ 0 < c₁ ∧
    0 < c ∧ ∀ ξ ∈ D.boundary, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ ε : ℝ, 0 < ε → ε ≤ c₁ * r →
      c * ε * r ^ (m - 1) ≤ volume.real ({y | -ε < D.ρ y ∧ D.ρ y < 0} ∩ ball ξ r) := by
  obtain ⟨r₁, c₁, c, hr₁, hr₁4, hc₁, hc, h⟩ := D.exists_integral_chi_mul_fderiv_ge hm
  obtain ⟨G, hG0, hG⟩ := D.exists_norm_gradient_le
  obtain ⟨M, hM0, hM⟩ := exists_abs_deriv_chi_le
  refine ⟨2 * r₁, min (c₁ / 2) 1, c / (G * M * 2 ^ (m - 1)), by positivity,
    lt_min (by positivity) one_pos, by positivity, fun ξ hξ r hr hrr ε hε hεr => ?_⟩
  have hr' : 0 < r / 2 := by positivity
  have hrr' : r / 2 ≤ r₁ := by linarith
  have hε1 : ε ≤ 1 := by
    have := hεr.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)
    linarith
  have hεc : ε ≤ c₁ * (r / 2) := by
    have := hεr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
    linarith
  set S := {y | -ε < D.ρ y ∧ D.ρ y < 0} ∩ ball ξ r
  have hSm : MeasurableSet S :=
    ((isOpen_lt continuous_const D.continuous).inter
      (isOpen_lt D.continuous continuous_const)).measurableSet.inter measurableSet_ball
  have hlow := (h ξ hξ (r / 2) hr' hrr' ε hε hεc).trans
    (D.integral_chi_mul_fderiv_le_surfaceSlab ξ hr' (D.norm_normal_le ξ) hε hε1)
  rw [surfaceSlab_eq] at hlow
  have hup : ∫ y, radialBump ξ (r / 2) y * (‖gradient D.ρ y‖ * (-deriv chi (D.ρ y / ε) / ε)) ≤
      ∫ y, S.indicator (fun _ => G * M / ε) y := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_)
      ((integrable_indicator_iff hSm).2 (integrableOn_const (measure_ne_top_of_subset
        inter_subset_right measure_ball_lt_top.ne))) (Eventually.of_forall fun y => ?_)
    · simp only
      exact mul_nonneg (radialBump_mem_Icc _ _ y).1 (mul_nonneg (norm_nonneg _)
        (div_nonneg (by linarith [deriv_chi_nonpos (D.ρ y / ε)]) hε.le))
    simp only
    by_cases hd : deriv chi (D.ρ y / ε) = 0
    · rw [hd, neg_zero, zero_div, mul_zero, mul_zero]
      exact indicator_nonneg (fun _ _ => by positivity) y
    have hIoo : D.ρ y / ε ∈ Ioo (-1 : ℝ) 0 := by
      by_contra hc'; exact hd (deriv_chi_eq_zero_of_notMem_Ioo hc')
    have hρ1 : -ε < D.ρ y := by
      have := hIoo.1; rwa [lt_div_iff₀ hε, neg_one_mul] at this
    have hρ2 : D.ρ y < 0 := by
      have := hIoo.2; rwa [div_lt_iff₀ hε, zero_mul] at this
    by_cases hy : y ∈ ball ξ r
    · rw [indicator_of_mem (show y ∈ S from ⟨⟨hρ1, hρ2⟩, hy⟩)]
      have hgr : ‖gradient D.ρ y‖ ≤ G := hG y (by rw [abs_le]; constructor <;> linarith)
      have hdm : -deriv chi (D.ρ y / ε) ≤ M := by
        have := (abs_le.1 (hM (D.ρ y / ε))).1; linarith
      have h0 : 0 ≤ -deriv chi (D.ρ y / ε) := by linarith [deriv_chi_nonpos (D.ρ y / ε)]
      calc radialBump ξ (r / 2) y * (‖gradient D.ρ y‖ * (-deriv chi (D.ρ y / ε) / ε))
          ≤ 1 * (G * (M / ε)) := by
            gcongr
            · exact (radialBump_mem_Icc _ _ y).2
          _ = G * M / ε := by ring
    · rw [indicator_of_notMem (fun h => hy h.2), radialBump_eq_zero hr' (by
        rw [mem_ball, dist_eq_norm, not_lt] at hy; linarith), zero_mul]
  rw [integral_indicator_const _ hSm, smul_eq_mul] at hup
  have h3 := hlow.trans hup
  have hpow : (r / 2) ^ (m - 1) = r ^ (m - 1) / 2 ^ (m - 1) := div_pow _ _ _
  rw [hpow] at h3
  have hGM : 0 < G * M := by positivity
  calc c / (G * M * 2 ^ (m - 1)) * ε * r ^ (m - 1)
      = (c * (r ^ (m - 1) / 2 ^ (m - 1))) * (ε / (G * M)) := by field_simp
    _ ≤ (volume.real S * (G * M / ε)) * (ε / (G * M)) := by gcongr
    _ = volume.real S := by field_simp

/-- A slab profile whose derivative is at least `κ > 0` on `[−1, 1]`, with `|p| ≤ 1`. -/
theorem exists_slabProfile_deriv_ge : ∃ (p : ℝ → ℝ) (a b κ : ℝ), IsSlabProfile p a b ∧ 0 < κ ∧
    (∀ s, |s| ≤ 1 → κ ≤ deriv p s) ∧ ∀ s, |p s| ≤ 1 := by
  obtain ⟨s₀, η, -, hη, hηs⟩ := exists_deriv_chi_lt
  set η' := η / 2
  have hη' : 0 < η' := half_pos hη
  refine ⟨fun s => -chi (η' * s + s₀), (-1 - s₀) / η', -s₀ / η', η' / 2,
    isSlabProfile_neg_chi_comp hη' fun s hs => ⟨?_, ?_⟩, half_pos hη', fun s hs => ?_,
    fun s => ?_⟩
  · rw [div_le_iff₀ hη']; linarith [hs.1]
  · rw [le_div_iff₀ hη']; linarith [hs.2]
  · have hd : HasDerivAt (fun s => -chi (η' * s + s₀)) (-(deriv chi (η' * s + s₀) * η')) s := by
      have h1 : HasDerivAt (fun s : ℝ => η' * s + s₀) η' s := by
        simpa using ((hasDerivAt_id s).const_mul η').add_const s₀
      exact (((contDiff_chi.differentiable (by simp)) _).hasDerivAt.comp s h1).neg
    rw [hd.deriv]
    have : deriv chi (η' * s + s₀) < -1 / 2 := hηs _ (by
      rw [add_sub_cancel_right, abs_mul, abs_of_pos hη']
      calc η' * |s| ≤ η' * 1 := by gcongr
        _ < η := by simp only [η']; linarith)
    nlinarith
  · rw [abs_neg, abs_of_nonneg (chi_mem_Icc _).1]; exact (chi_mem_Icc _).2

/-- **Upper slab volumes in balls**: `vol ({|ρ| < ε} ∩ ball x r) ≤ C ε r^{m−1}` for every centre
`x`, `0 < r ≤ 1` and `0 < ε ≤ ε₀`. -/
theorem exists_volume_slab_inter_ball_le (hm : 0 < m) : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ (x : E) (r : ℝ), 0 < r → r ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      volume.real ({y | |D.ρ y| < ε} ∩ ball x r) ≤ C * ε * r ^ (m - 1) := by
  obtain ⟨p, a, b, κ, hp, hκ, hpd, hp1⟩ := exists_slabProfile_deriv_ge
  obtain ⟨cg, hcg, hcol⟩ := D.exists_le_norm_gradient_of_collar
  obtain ⟨CA, hCA, hA⟩ := D.exists_integral_abs_divergence_le hm
  have hδ := D.collarRadius_pos
  set ε₀ := min D.collarRadius (D.collarRadius / (2 * (|a| + |b| + 1)))
  have hε₀ : 0 < ε₀ := lt_min hδ (by positivity)
  refine ⟨ε₀, CA / (cg * κ), hε₀, by positivity, fun x r hr hr1 ε hε hεε₀ => ?_⟩
  have hεδ : ε ≤ D.collarRadius := hεε₀.trans (min_le_left _ _)
  have hab : (|a| + |b|) * ε ≤ D.collarRadius / 2 := by
    have h1 : ε ≤ D.collarRadius / (2 * (|a| + |b| + 1)) := hεε₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg a, abs_nonneg b]
  set S := {y | |D.ρ y| < ε} ∩ ball x r
  have hSm : MeasurableSet S :=
    (isOpen_lt (continuous_abs.comp D.continuous) continuous_const).measurableSet.inter
      measurableSet_ball
  have hpt : ∀ y, S.indicator (fun _ => cg * κ / ε) y ≤ radialBump x r y * D.slabWeight p ε y := by
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, radialBump_eq_one hr (by
        have := hy.2; rw [mem_ball, dist_eq_norm] at this; exact this.le), one_mul, slabWeight]
      have h1 : cg ≤ ‖gradient D.ρ y‖ := hcol y (hy.1.le.trans hεδ)
      have h2 : κ ≤ deriv p (D.ρ y / ε) := hpd _ (by
        rw [abs_div, abs_of_pos hε, div_le_one hε]; exact hy.1.le)
      rw [show cg * κ / ε = cg * (κ / ε) by ring]
      gcongr
    · rw [indicator_of_notMem hy]
      exact mul_nonneg (radialBump_mem_Icc x r y).1 (slabWeight_nonneg hp hε y)
  have hint := integral_mono ((integrable_indicator_iff hSm).2 (integrableOn_const
    (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)))
    (integrable_mul_slabWeight hp hε (hab.trans (by linarith [D.collarRadius_le_one]))
      (contDiff_radialBump x r).continuous) hpt
  rw [integral_indicator_const _ hSm, smul_eq_mul] at hint
  have hslab : D.slab p ε (radialBump x r) ≤ CA * r ^ (m - 1) :=
    (le_abs_self _).trans ((D.abs_slab_radialBump_le hp hp1 hε hab x hr).trans (hA x r hr hr1))
  have h3 : volume.real S * (cg * κ / ε) ≤ CA * r ^ (m - 1) := hint.trans hslab
  calc volume.real S = volume.real S * (cg * κ / ε) * (ε / (cg * κ)) := by field_simp
    _ ≤ CA * r ^ (m - 1) * (ε / (cg * κ)) := by gcongr
    _ = CA / (cg * κ) * ε * r ^ (m - 1) := by ring

/-- The one-sided slab `{−ε < ρ < 0}` in a ball: `vol ≤ C ε r^{m−1}`. -/
theorem exists_volume_slab_neg_inter_ball_le (hm : 0 < m) : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ (x : E) (r : ℝ), 0 < r → r ≤ 1 → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      volume.real ({y | -ε < D.ρ y ∧ D.ρ y < 0} ∩ ball x r) ≤ C * ε * r ^ (m - 1) := by
  obtain ⟨ε₀, C, hε₀, hC, h⟩ := D.exists_volume_slab_inter_ball_le hm
  refine ⟨ε₀, C, hε₀, hC, fun x r hr hr1 ε hε hεε₀ => ?_⟩
  refine le_trans (measureReal_mono (inter_subset_inter_left _ fun y hy => ?_)
    (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)) (h x r hr hr1 ε hε hεε₀)
  show |D.ρ y| < ε
  rw [abs_lt]; exact ⟨hy.1, by linarith [hy.2]⟩

/-! ## Spheres -/

/-- **Only countably many spheres about `x` carry surface measure.** -/
theorem countable_surfaceMeasure_sphere_pos (x : E) :
    {r : ℝ | 0 < D.surfaceMeasure (sphere x r)}.Countable :=
  Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top D.surfaceMeasure
    (fun _ => isClosed_sphere.measurableSet)
    (fun r s hrs => Set.disjoint_left.2 fun y h1 h2 => hrs (by
      rw [mem_sphere] at h1 h2; rw [← h1, ← h2]))
    (measure_ne_top _ _)

/-- **Spheres are `σ`-null for almost every radius.** -/
theorem ae_surfaceMeasure_sphere_eq_zero (x : E) :
    ∀ᵐ r ∂(volume : Measure ℝ), D.surfaceMeasure (sphere x r) = 0 := by
  have h := (D.countable_surfaceMeasure_sphere_pos x).measure_zero volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with r hr
  simpa [pos_iff_ne_zero] using hr

/-- **The boundary meets almost every sphere in a null set**: for every `x`, for a.e. `r > 0`
the set of directions `u` with `x + r u ∈ ∂Ω` is null for the sphere measure `volume.toSphere`
(polar coordinates `homeomorphUnitSphereProd` and `vol ∂Ω = 0`). -/
theorem ae_toSphere_boundary_eq_zero (x : E) :
    ∀ᵐ r ∂(volume : Measure ℝ), 0 < r →
      (volume : Measure E).toSphere {u : sphere (0 : E) 1 | x + r • (u : E) ∈ D.boundary} = 0 := by
  set μ : Measure E := volume
  set ν := Measure.volumeIoiPow (Module.finrank ℝ E - 1)
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  set P : Set (sphere (0 : E) 1 × Ioi (0 : ℝ)) := {q | x + (q.2 : ℝ) • (q.1 : E) ∈ D.boundary}
  have hPm : MeasurableSet P := (D.isClosed_boundary.preimage (continuous_const.add
    ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)))).measurableSet
  have hpre : homeomorphUnitSphereProd E ⁻¹' P =
      {z : ({0}ᶜ : Set E) | x + (z : E) ∈ D.boundary} := by
    ext z
    have hz : ‖(z : E)‖ ≠ 0 := norm_ne_zero_iff.2 z.2
    simp only [P, mem_preimage, mem_ofPred_eq, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have h0 : μ.comap Subtype.val (homeomorphUnitSphereProd E ⁻¹' P) = 0 := by
    rw [hpre, (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl).comap_apply]
    refine measure_mono_null (fun y hy => ?_)
      ((measure_preimage_add μ x D.boundary).trans D.volume_boundary)
    obtain ⟨z, hz, rfl⟩ := hy
    exact hz
  have hP0 : (μ.toSphere.prod ν) P = 0 := by
    rw [← hmp.measure_preimage hPm.nullMeasurableSet]; exact h0
  have hS0 : (ν.prod μ.toSphere) (Prod.swap ⁻¹' P) = 0 := by
    rw [(Measure.measurePreserving_swap (μ := ν) (ν := μ.toSphere)).measure_preimage
      hPm.nullMeasurableSet]
    exact hP0
  have hae := Measure.measure_ae_null_of_prod_null hS0
  have hae' : ∀ᵐ r ∂(Measure.comap Subtype.val (volume : Measure ℝ) : Measure (Ioi (0 : ℝ))),
      μ.toSphere (Prod.mk r ⁻¹' (Prod.swap ⁻¹' P)) = 0 := by
    have := (ae_withDensity_iff (μ := Measure.comap Subtype.val volume)
      (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (Module.finrank ℝ E - 1)))
      (by fun_prop)).1 hae
    filter_upwards [this] with r hr
    exact hr (by simpa using pow_pos r.2 _)
  rw [ae_iff, (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply] at hae'
  rw [ae_iff]
  refine measure_mono_null (fun r hr => ?_) hae'
  simp only [mem_ofPred_eq, Classical.not_imp] at hr
  exact ⟨⟨r, hr.1⟩, hr.2, rfl⟩

/-! ## Integrals of powers of the distance -/

/-- Upper Ahlfors regularity with a real exponent: `σ (ball x s) ≤ C s^{m−1}`. -/
theorem exists_surfaceMeasure_ball_le_rpow (hm : 0 < m) : ∃ C, 0 < C ∧ ∀ (x : E) (s : ℝ),
    0 < s → D.surfaceMeasure (ball x s) ≤ ENNReal.ofReal (C * s ^ ((m : ℝ) - 1)) := by
  obtain ⟨C, hC, h⟩ := D.exists_surfaceMeasure_ball_le_ofReal hm
  refine ⟨C, hC, fun x s hs => ?_⟩
  have : s ^ ((m : ℝ) - 1) = s ^ (m - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]
  rw [this]; exact h x s hs

/-- **Points are `σ`-null** for `m ≥ 2`. -/
theorem surfaceMeasure_singleton (hm : 2 ≤ m) (x : E) : D.surfaceMeasure {x} = 0 := by
  obtain ⟨C, hC, h⟩ := D.exists_surfaceMeasure_ball_le (by omega)
  rw [← measureReal_eq_zero_iff (measure_ne_top _ _)]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
  set s := min 1 (ε / C)
  have hs : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hpow : s ^ (m - 1) ≤ s := by
    calc s ^ (m - 1) ≤ s ^ 1 := pow_le_pow_of_le_one hs.le hs1 (by omega)
      _ = s := pow_one s
  calc D.surfaceMeasure.real {x} ≤ D.surfaceMeasure.real (ball x s) :=
        measureReal_mono (singleton_subset_iff.2 (mem_ball_self hs)) (measure_ne_top _ _)
    _ ≤ C * s := (h x s hs).trans (by gcongr)
    _ ≤ C * (ε / C) := by gcongr; exact min_le_right _ _
    _ = 0 + ε := by field_simp; ring

/-- From a `lintegral` bound to integrability and a Bochner bound, for a nonnegative measurable
function. -/
theorem integrableOn_and_setIntegral_le {μ : Measure E} {s : Set E} {f : E → ℝ}
    (hf0 : ∀ y, 0 ≤ f y) (hfm : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (h : ∫⁻ y in s, ENNReal.ofReal (f y) ∂μ ≤ ENNReal.ofReal B) :
    IntegrableOn f s μ ∧ ∫ y in s, f y ∂μ ≤ B := by
  have h0 : 0 ≤ᵐ[μ.restrict s] f := Eventually.of_forall hf0
  refine ⟨⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).2
    (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hfm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB h

/-- **The weakly singular integral near the pole**: for `0 ≤ α < m − 1`,
`∫_{ball x R} ‖ζ − x‖^{−α} dσ ≤ C R^{m−1−α}` (and the integrand is integrable there). -/
theorem exists_setIntegral_ball_rpow_neg_le (hm : 0 < m) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < (m : ℝ) - 1) : ∃ C, 0 ≤ C ∧ ∀ (x : E) (R : ℝ), 0 < R →
      IntegrableOn (fun ζ => ‖ζ - x‖ ^ (-α)) (ball x R) D.surfaceMeasure ∧
      ∫ ζ in ball x R, ‖ζ - x‖ ^ (-α) ∂D.surfaceMeasure ≤ C * R ^ ((m : ℝ) - 1 - α) := by
  obtain ⟨C, hC, h⟩ := D.exists_surfaceMeasure_ball_le_rpow hm
  have hq : (2 : ℝ) ^ (α - ((m : ℝ) - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨C * 2 ^ α / (1 - 2 ^ (α - ((m : ℝ) - 1))), div_nonneg (by positivity) (by linarith),
    fun x R hR => ?_⟩
  have hl := lintegral_ball_rpow_neg_le (μ := D.surfaceMeasure) (x := x) hC.le (h x) hα0 hα hR
  simp only [dist_eq_norm] at hl
  refine integrableOn_and_setIntegral_le (fun y => by positivity)
    ((measurable_id.sub_const x).norm.pow_const _) ?_ hl
  exact mul_nonneg (div_nonneg (by positivity) (by linarith)) (by positivity)

/-- **The tail integral**: for `β > m − 1`, `∫_{(ball x R)ᶜ} ‖ζ − x‖^{−β} dσ ≤ C R^{m−1−β}`. -/
theorem exists_setIntegral_compl_ball_rpow_neg_le (hm : 0 < m) {β : ℝ}
    (hβ : (m : ℝ) - 1 < β) : ∃ C, 0 ≤ C ∧ ∀ (x : E) (R : ℝ), 0 < R →
      IntegrableOn (fun ζ => ‖ζ - x‖ ^ (-β)) (ball x R)ᶜ D.surfaceMeasure ∧
      ∫ ζ in (ball x R)ᶜ, ‖ζ - x‖ ^ (-β) ∂D.surfaceMeasure ≤ C * R ^ ((m : ℝ) - 1 - β) := by
  obtain ⟨C, hC, h⟩ := D.exists_surfaceMeasure_ball_le_rpow hm
  have hd : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hq : (2 : ℝ) ^ ((m : ℝ) - 1 - β) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨C * 2 ^ ((m : ℝ) - 1) / (1 - 2 ^ ((m : ℝ) - 1 - β)),
    div_nonneg (by positivity) (by linarith), fun x R hR => ?_⟩
  have hl := lintegral_compl_ball_rpow_neg_le (μ := D.surfaceMeasure) (x := x) hC.le hd (h x) hβ hR
  simp only [dist_eq_norm] at hl
  exact integrableOn_and_setIntegral_le (fun y => by positivity)
    ((measurable_id.sub_const x).norm.pow_const _)
    (mul_nonneg (div_nonneg (by positivity) (by linarith)) (by positivity)) hl

/-- **The critical tail**: `∫_{(ball x R)ᶜ} ‖ζ − x‖^{1−m} dσ ≤ C (1 + log (1/R))` for
`0 < R ≤ 1`. -/
theorem exists_setIntegral_compl_ball_rpow_one_sub_le (hm : 0 < m) : ∃ C, 0 ≤ C ∧
    ∀ (x : E) (R : ℝ), 0 < R → R ≤ 1 →
      IntegrableOn (fun ζ => ‖ζ - x‖ ^ (1 - (m : ℝ))) (ball x R)ᶜ D.surfaceMeasure ∧
      ∫ ζ in (ball x R)ᶜ, ‖ζ - x‖ ^ (1 - (m : ℝ)) ∂D.surfaceMeasure ≤
        C * (1 + Real.log (1 / R)) := by
  obtain ⟨C, hC, h⟩ := D.exists_surfaceMeasure_ball_le_rpow hm
  have hd : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  set S := D.surfaceMeasure.real univ
  have hS : 0 ≤ S := measureReal_nonneg
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A := C * 2 ^ ((m : ℝ) - 1)
  have hA : 0 ≤ A := by positivity
  refine ⟨A / Real.log 2 + A + S, by positivity, fun x R hR hR1 => ?_⟩
  have hlog : 0 ≤ Real.log (1 / R) := Real.log_nonneg (by rw [le_div_iff₀ hR]; linarith)
  have hl := lintegral_compl_ball_rpow_neg_self_le (μ := D.surfaceMeasure) (x := x) hC.le hd
    (h x) hR hR1
  simp only [dist_eq_norm, neg_sub] at hl
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_add (by positivity) hS] at hl
  refine integrableOn_and_setIntegral_le (fun y => by positivity)
    ((measurable_id.sub_const x).norm.pow_const _) (by positivity) (hl.trans
      (ENNReal.ofReal_le_ofReal ?_))
  have : A * (Real.log (1 / R) / Real.log 2 + 1) = A / Real.log 2 * Real.log (1 / R) + A := by
    field_simp
  rw [this]
  nlinarith [mul_nonneg (add_nonneg hA hS) hlog, div_nonneg hA hl2.le]

/-- **The weakly singular integral is uniformly bounded**: for `0 ≤ α < m − 1`,
`∫ ‖ζ − x‖^{−α} dσ(ζ) ≤ A` for every `x` (`lintegral` form). -/
theorem exists_lintegral_rpow_neg_le (hm : 0 < m) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < (m : ℝ) - 1) : ∃ A, 0 ≤ A ∧ ∀ x : E,
      ∫⁻ ζ, ENNReal.ofReal (‖ζ - x‖ ^ (-α)) ∂D.surfaceMeasure ≤ ENNReal.ofReal A := by
  obtain ⟨C, hC, h⟩ := D.exists_surfaceMeasure_ball_le_rpow hm
  set B := C * 2 ^ α / (1 - 2 ^ (α - ((m : ℝ) - 1))) * 1 ^ ((m : ℝ) - 1 - α)
  have hq : (2 : ℝ) ^ (α - ((m : ℝ) - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hB : 0 ≤ B := mul_nonneg (div_nonneg (by positivity) (by linarith)) (by positivity)
  set S := D.surfaceMeasure.real univ
  refine ⟨B + S, add_nonneg hB measureReal_nonneg, fun x => ?_⟩
  rw [← lintegral_add_compl _ (measurableSet_ball (x := x) (ε := 1)),
    ENNReal.ofReal_add hB measureReal_nonneg]
  gcongr
  · have hl := lintegral_ball_rpow_neg_le (μ := D.surfaceMeasure) (x := x) hC.le (h x) hα0 hα
      one_pos
    simpa only [dist_eq_norm] using hl
  · calc ∫⁻ ζ in (ball x 1)ᶜ, ENNReal.ofReal (‖ζ - x‖ ^ (-α)) ∂D.surfaceMeasure
        ≤ ∫⁻ _ in (ball x 1)ᶜ, 1 ∂D.surfaceMeasure := by
          refine setLIntegral_mono' measurableSet_ball.compl fun ζ hζ => ?_
          have h1 : 1 ≤ ‖ζ - x‖ := by simpa [dist_eq_norm] using hζ
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith))
      _ ≤ D.surfaceMeasure univ := by
          rw [setLIntegral_const, one_mul]; exact measure_mono (subset_univ _)
      _ = ENNReal.ofReal S := (ofReal_measureReal (measure_ne_top _ _)).symm

/-- **Uniform integrability of the weakly singular kernel**: for `0 ≤ α < m − 1`,
`ζ ↦ ‖ζ − x‖^{−α}` is `σ`-integrable with `∫ ‖ζ − x‖^{−α} dσ ≤ A` for every `x`. -/
theorem exists_integral_rpow_neg_le (hm : 0 < m) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < (m : ℝ) - 1) : ∃ A, 0 ≤ A ∧ ∀ x : E,
      Integrable (fun ζ => ‖ζ - x‖ ^ (-α)) D.surfaceMeasure ∧
      ∫ ζ, ‖ζ - x‖ ^ (-α) ∂D.surfaceMeasure ≤ A := by
  obtain ⟨A, hA, h⟩ := D.exists_lintegral_rpow_neg_le hm hα0 hα
  refine ⟨A, hA, fun x => ?_⟩
  have := integrableOn_and_setIntegral_le (s := univ) (μ := D.surfaceMeasure)
    (fun y => by positivity) ((measurable_id.sub_const x).norm.pow_const (-α)) hA
    (by rw [Measure.restrict_univ]; exact h x)
  simpa only [integrableOn_univ, Measure.restrict_univ, id] using this

/-! ## Weakly singular operators on `L²(σ)` -/

/-- **Schur bounds for weakly singular kernels**: if `‖k(ξ, ζ)‖ ≤ C ‖ξ − ζ‖^{−α}` off the
diagonal with `0 ≤ α < m − 1`, both Schur integrals of `‖k‖` are bounded. -/
theorem exists_schur_bounds_of_norm_le_rpow (hm : 0 < m) {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {k : E → E → V →L[ℝ] W}
    {C α : ℝ} (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hα : α < (m : ℝ) - 1)
    (hk : ∀ ξ ζ, ξ ≠ ζ → ‖k ξ ζ‖ ≤ C * ‖ξ - ζ‖ ^ (-α)) : ∃ A : ℝ≥0,
      (∀ ξ, ∫⁻ ζ, ‖k ξ ζ‖ₑ ∂D.surfaceMeasure ≤ A) ∧
      ∀ ζ, ∫⁻ ξ, ‖k ξ ζ‖ₑ ∂D.surfaceMeasure ≤ A := by
  have hm2 : 2 ≤ m := by
    have : (1 : ℝ) < m := by linarith
    exact_mod_cast this
  obtain ⟨A, hA, h⟩ := D.exists_lintegral_rpow_neg_le hm hα0 hα
  refine ⟨(C * A).toNNReal, fun ξ => ?_, fun ζ => ?_⟩
  · have hae : ∀ᵐ ζ ∂D.surfaceMeasure, ζ ≠ ξ :=
      measure_eq_zero_iff_ae_notMem.1 (D.surfaceMeasure_singleton hm2 ξ)
    calc ∫⁻ ζ, ‖k ξ ζ‖ₑ ∂D.surfaceMeasure
        ≤ ∫⁻ ζ, ENNReal.ofReal C * ENNReal.ofReal (‖ζ - ξ‖ ^ (-α)) ∂D.surfaceMeasure := by
          refine lintegral_mono_ae (hae.mono fun ζ hζ => ?_)
          rw [← ENNReal.ofReal_mul hC, ← ofReal_norm, norm_sub_rev]
          exact ENNReal.ofReal_le_ofReal (hk ξ ζ (Ne.symm hζ))
      _ = ENNReal.ofReal C * ∫⁻ ζ, ENNReal.ofReal (‖ζ - ξ‖ ^ (-α)) ∂D.surfaceMeasure :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal A := by gcongr; exact h ξ
      _ = ((C * A).toNNReal : ℝ≥0∞) := by rw [← ENNReal.ofReal_mul hC]; rfl
  · have hae : ∀ᵐ ξ ∂D.surfaceMeasure, ξ ≠ ζ :=
      measure_eq_zero_iff_ae_notMem.1 (D.surfaceMeasure_singleton hm2 ζ)
    calc ∫⁻ ξ, ‖k ξ ζ‖ₑ ∂D.surfaceMeasure
        ≤ ∫⁻ ξ, ENNReal.ofReal C * ENNReal.ofReal (‖ξ - ζ‖ ^ (-α)) ∂D.surfaceMeasure := by
          refine lintegral_mono_ae (hae.mono fun ξ hξ => ?_)
          rw [← ENNReal.ofReal_mul hC, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hk ξ ζ hξ)
      _ = ENNReal.ofReal C * ∫⁻ ξ, ENNReal.ofReal (‖ξ - ζ‖ ^ (-α)) ∂D.surfaceMeasure :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal A := by gcongr; exact h ζ
      _ = ((C * A).toNNReal : ℝ≥0∞) := by rw [← ENNReal.ofReal_mul hC]; rfl

/-- **Weakly singular operators are bounded on `L²(σ)`**: if `‖k(ξ, ζ)‖ ≤ C ‖ξ − ζ‖^{−α}` off
the diagonal with `0 ≤ α < m − 1`, then `f ↦ (ξ ↦ ∫ k(ξ, ζ) f(ζ) dσ(ζ))` is a bounded operator
`L²(σ; V) → L²(σ; W)` (`schurOperator`). -/
theorem exists_schurOperator_of_norm_le_rpow (hm : 0 < m) {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {k : E → E → V →L[ℝ] W}
    (hkm : AEStronglyMeasurable (Function.uncurry k) (D.surfaceMeasure.prod D.surfaceMeasure))
    {C α : ℝ} (hC : 0 ≤ C) (hα0 : 0 ≤ α) (hα : α < (m : ℝ) - 1)
    (hk : ∀ ξ ζ, ξ ≠ ζ → ‖k ξ ζ‖ ≤ C * ‖ξ - ζ‖ ^ (-α)) :
    ∃ (A : ℝ≥0) (T : Lp V 2 D.surfaceMeasure →L[ℝ] Lp W 2 D.surfaceMeasure), ‖T‖ ≤ A ∧
      ∀ f, T f =ᵐ[D.surfaceMeasure] fun ξ => ∫ ζ, k ξ ζ (f ζ) ∂D.surfaceMeasure := by
  obtain ⟨A, h1, h2⟩ := D.exists_schur_bounds_of_norm_le_rpow hm hC hα0 hα hk
  exact ⟨A, schurOperator hkm h1 h2, norm_schurOperator_le hkm h1 h2,
    schurOperator_apply hkm h1 h2⟩

end SmoothDomain

end ClassicalAnalysis
