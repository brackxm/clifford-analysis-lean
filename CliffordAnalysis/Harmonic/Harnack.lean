/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.PoissonRepresentation

/-!
# Harnack's inequality and the strong maximum principle

For `|z| = ρ < 1` on the unit sphere the Poisson kernel lies between `(1 − ρ)/(1 + ρ)^{n−1}` and
`(1 + ρ)/(1 − ρ)^{n−1}` (`poissonKernelFun_mem_Icc`), since `1 − ρ ≤ |z − ω| ≤ 1 + ρ`.  With the
Poisson representation and the mean-value property this is **Harnack's inequality**
(`harnack_of_harmonicOnNhd`): a nonnegative harmonic `u` on `B(c, R)`, continuous on its closure,
satisfies `(1 − ρ)/(1 + ρ)^{n−1} u(c) ≤ u(x) ≤ (1 + ρ)/(1 − ρ)^{n−1} u(c)`, `ρ = |x − c|/R`,
`n ≥ 2`.  Applied to `max − u`, it gives **the strong maximum principle**
(`eqOn_of_isMaxOn_of_harmonicOnNhd`): a harmonic function on a connected open set attaining its
maximum is constant.  On balls of radius `R → ∞` it makes a harmonic function on `ℝⁿ` bounded
below constant (`eq_const_of_harmonicOnNhd_univ_of_bddBelow`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Bounds for the Poisson kernel**: for `|z| = ρ < 1` and `|ω| = 1`,
`(1 − ρ)/(1 + ρ)^{n−1} ≤ (1 − ρ²)|z − ω|^{−n} ≤ (1 + ρ)/(1 − ρ)^{n−1}`. -/
theorem poissonKernelFun_mem_Icc {z : 𝔼} (hz : ‖z‖ < 1) (hn : 1 ≤ n) (ω : unitSphere n) :
    poissonKernelFun n (ω : 𝔼) z ∈ Set.Icc ((1 - ‖z‖) / (1 + ‖z‖) ^ (n - 1))
      ((1 + ‖z‖) / (1 - ‖z‖) ^ (n - 1)) := by
  have hω : ‖(ω : 𝔼)‖ = 1 := mem_unitSphere_iff.1 ω.2
  set ρ := ‖z‖
  have hρ0 : 0 ≤ ρ := norm_nonneg z
  set t := ‖z - (ω : 𝔼)‖
  have ht1 : 1 - ρ ≤ t := by
    have := norm_sub_norm_le (ω : 𝔼) z
    rw [hω, norm_sub_rev] at this
    linarith
  have ht2 : t ≤ 1 + ρ := by
    have := norm_sub_le z (ω : 𝔼)
    rw [hω] at this
    linarith
  have ht0 : 0 < t := by linarith
  have hpow : (t ^ 2) ^ (-(n : ℝ) / 2) = (t ^ n)⁻¹ := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le, ← Real.rpow_natCast t n,
      ← Real.rpow_neg ht0.le]
    congr 1
    push_cast; ring
  have hK : poissonKernelFun n (ω : 𝔼) z = (1 - ρ ^ 2) * (t ^ n)⁻¹ := by
    simp only [poissonKernelFun]
    rw [hpow]
  have hsplit : ∀ m : ℕ, 1 ≤ m → ∀ a : ℝ, a ^ m = a * a ^ (m - 1) := fun m hm a => by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  rw [hK]
  have hρ1 : 0 < 1 - ρ := by linarith
  constructor
  · -- lower bound: `t ≤ 1 + ρ`
    have h1 : (1 + ρ) ^ n ≥ t ^ n := pow_le_pow_left₀ ht0.le ht2 n
    rw [hsplit n hn (1 + ρ)] at h1
    rw [div_le_iff₀ (by positivity), show (1 - ρ ^ 2) = (1 - ρ) * (1 + ρ) by ring]
    rw [mul_assoc, mul_comm (t ^ n)⁻¹, ← mul_assoc]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hρ1.le, pow_pos (by linarith : (0:ℝ) < 1 + ρ) (n - 1)]
  · -- upper bound: `1 − ρ ≤ t`
    have h1 : (1 - ρ) ^ n ≤ t ^ n := pow_le_pow_left₀ hρ1.le ht1 n
    rw [hsplit n hn (1 - ρ)] at h1
    rw [le_div_iff₀ (by positivity), show (1 - ρ ^ 2) = (1 - ρ) * (1 + ρ) by ring]
    rw [mul_comm ((1 - ρ) * (1 + ρ)), mul_assoc, ← div_eq_inv_mul]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 + ρ),
      pow_pos hρ1 (n - 1)]

/-- **Harnack's inequality**: a nonnegative function harmonic in `B(c, R)` and continuous on its
closure satisfies, with `ρ = |x − c|/R < 1`,
`(1 − ρ)/(1 + ρ)^{n−1} u(c) ≤ u(x) ≤ (1 + ρ)/(1 − ρ)^{n−1} u(c)`, `n ≥ 2`. -/
theorem harnack_of_harmonicOnNhd (hn : 2 ≤ n) {u : 𝔼 → ℝ} {c : 𝔼} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn u (closedBall c R)) (hu : HarmonicOnNhd u (ball c R))
    (hpos : ∀ y ∈ closedBall c R, 0 ≤ u y) {x : 𝔼} (hx : x ∈ ball c R) :
    (1 - dist x c / R) / (1 + dist x c / R) ^ (n - 1) * u c ≤ u x ∧
      u x ≤ (1 + dist x c / R) / (1 - dist x c / R) ^ (n - 1) * u c := by
  set g : unitSphere n → ℝ := fun ω => u (c + R • (ω : 𝔼))
  have hφ : ∀ ω : unitSphere n, c + R • (ω : 𝔼) ∈ closedBall c R :=
    add_smul_mem_closedBall c hR.le
  have hg : Continuous g := hc.comp_continuous (by fun_prop) hφ
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => hpos _ (hφ ω)
  set z : 𝔼 := R⁻¹ • (x - c)
  have hz : ‖z‖ = dist x c / R := by
    simp only [z, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, dist_eq_norm]
    ring
  have hz1 : ‖z‖ < 1 := by
    rw [hz, div_lt_one hR]; exact hx
  set σ := (sphereMeasure n).real Set.univ
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  have hux : u x = ∫ ω, σ⁻¹ * g ω * poissonKernelFun n (ω : 𝔼) z ∂sphereMeasure n :=
    eq_poissonIntegral_ball_of_harmonicOnNhd hn hR hc hu hx
  have huc : u c = σ⁻¹ * ∫ ω, g ω ∂sphereMeasure n := by
    have h := eq_inv_smul_integral_of_harmonicOnNhd hn hR hc hu
    simpa [smul_eq_mul] using h
  have hK : Continuous fun ω : unitSphere n => poissonKernelFun n (ω : 𝔼) z := by
    have hne : ∀ ω : unitSphere n, ‖z - (ω : 𝔼)‖ ^ 2 ≠ 0 := fun ω h0 => by
      have hω : ‖(ω : 𝔼)‖ = 1 := mem_unitSphere_iff.1 ω.2
      have : z = ω := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0))
      rw [this, hω] at hz1; exact lt_irrefl _ hz1
    unfold poissonKernelFun
    exact continuous_const.mul ((by fun_prop : Continuous fun ω : unitSphere n =>
      ‖z - (ω : 𝔼)‖ ^ 2).rpow_const fun ω => Or.inl (hne ω))
  have hi : Integrable (fun ω => σ⁻¹ * g ω * poissonKernelFun n (ω : 𝔼) z) (sphereMeasure n) :=
    integrable_sphereMeasure_of_continuous (by fun_prop)
  have hig : Integrable g (sphereMeasure n) := integrable_sphereMeasure_of_continuous hg
  have hb := fun ω => poissonKernelFun_mem_Icc hz1 (by omega : 1 ≤ n) ω
  rw [hz] at hb
  rw [hux, huc]
  constructor
  · rw [← mul_assoc, mul_comm _ σ⁻¹, mul_assoc, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono (hig.const_mul _ |>.const_mul _) hi fun ω => ?_
    have := (hb ω).1
    have : 0 ≤ σ⁻¹ * g ω := mul_nonneg (inv_nonneg.2 hσ.le) (hg0 ω)
    simp only
    nlinarith
  · rw [← mul_assoc, mul_comm _ σ⁻¹, mul_assoc, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono hi (hig.const_mul _ |>.const_mul _) fun ω => ?_
    have := (hb ω).2
    have : 0 ≤ σ⁻¹ * g ω := mul_nonneg (inv_nonneg.2 hσ.le) (hg0 ω)
    simp only
    nlinarith

/-- **The strong maximum principle**, `n ≥ 2`: a harmonic function on a connected open set that
attains its maximum there is constant.  Harnack's inequality for `max − u ≥ 0` makes the set where
the maximum is attained open. -/
theorem eqOn_of_isMaxOn_of_harmonicOnNhd (hn : 2 ≤ n) {u : 𝔼 → ℝ} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hu : HarmonicOnNhd u Ω) {x₀ : 𝔼} (hx₀ : x₀ ∈ Ω)
    (hmax : IsMaxOn u Ω x₀) : ∀ x ∈ Ω, u x = u x₀ := by
  set S : Set 𝔼 := {x | x ∈ Ω ∧ u x = u x₀}
  have hSo : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxΩ, hxS⟩
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
    have hr : 0 < ε / 2 := half_pos hε
    have hB : closedBall x (ε / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hε)).trans hεΩ
    refine ⟨ε / 2, hr, fun y hy => ⟨hB (ball_subset_closedBall hy), ?_⟩⟩
    set v : 𝔼 → ℝ := fun z => u x₀ - u z
    have hv : HarmonicOnNhd v Ω := (harmonicOnNhd_const (u x₀)).sub hu
    have h := (harnack_of_harmonicOnNhd hn hr (hv.continuousOn.mono hB)
      (hv.mono (ball_subset_closedBall.trans hB))
      (fun z hz => sub_nonneg.2 (hmax (hB hz))) hy).2
    have hvx : v x = 0 := by simp [v, hxS]
    rw [hvx, mul_zero] at h
    have : 0 ≤ v y := sub_nonneg.2 (hmax (hB (ball_subset_closedBall hy)))
    simp only [v] at h this
    linarith
  have hVo : IsOpen (Ω ∩ u ⁻¹' {u x₀}ᶜ) :=
    hu.continuousOn.isOpen_inter_preimage hΩ isOpen_compl_singleton
  have hsub := hΩc.subset_left_of_subset_union hSo hVo
    (Set.disjoint_left.2 fun x hxS hxV => hxV.2 hxS.2)
    (fun x hx => by
      by_cases h : u x = u x₀
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩)
    ⟨x₀, hx₀, hx₀, rfl⟩
  exact fun x hx => (hsub hx).2

/-- **Liouville's theorem for harmonic functions bounded below**, `n ≥ 2`: a harmonic function on
`ℝⁿ` bounded below is constant.  Harnack's inequality on `B(x, R)` for `u − M` gives
`u(y) − M ≤ (1 + ρ)/(1 − ρ)^{n−1} (u(x) − M)`, `ρ = |y − x|/R → 0` as `R → ∞`. -/
theorem eq_const_of_harmonicOnNhd_univ_of_bddBelow (hn : 2 ≤ n) {u : 𝔼 → ℝ}
    (hu : HarmonicOnNhd u Set.univ) {M : ℝ} (hM : ∀ y, M ≤ u y) (x y : 𝔼) : u x = u y := by
  have key : ∀ x y : 𝔼, u y ≤ u x := by
    intro x y
    set v : 𝔼 → ℝ := fun z => u z - M
    have hv : HarmonicOnNhd v Set.univ := fun z hz => HarmonicAt.sub (hu z hz) (harmonicAt_const M)
    set d := dist y x
    have hlim : Tendsto (fun R : ℝ => (1 + d / R) / (1 - d / R) ^ (n - 1) * v x) atTop
        (𝓝 ((1 + 0) / (1 - 0) ^ (n - 1) * v x)) := by
      have h0 : Tendsto (fun R : ℝ => d / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      refine (((tendsto_const_nhds.add h0).div ((tendsto_const_nhds.sub h0).pow _)
        (by simp)).mul tendsto_const_nhds)
    simp only [add_zero, sub_zero, one_pow, div_one, one_mul] at hlim
    have hle : ∀ᶠ R : ℝ in atTop, v y ≤ (1 + d / R) / (1 - d / R) ^ (n - 1) * v x := by
      filter_upwards [eventually_gt_atTop d, eventually_gt_atTop 0] with R hdR hR
      exact (harnack_of_harmonicOnNhd hn hR (hv.continuousOn.mono (Set.subset_univ _))
        (hv.mono (Set.subset_univ _)) (fun z _ => sub_nonneg.2 (hM z))
        (mem_ball.2 hdR)).2
    have := ge_of_tendsto hlim hle
    simp only [v] at this
    linarith
  exact le_antisymm (key y x) (key x y)

end CliffordAnalysis
