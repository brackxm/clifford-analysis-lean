/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Real analyticity through derivative estimates

A smooth `f : E → F` on an open `Ω` is real-analytic there iff on each compact `K ⊆ Ω` its
derivatives obey the Cauchy estimates `‖Dⁿf(x)‖ ≤ n! C Aⁿ`
(`analyticOnNhd_iff_norm_iteratedFDeriv_le`), `E` finite-dimensional, `F` complete.

* Estimates give analyticity: on `B̄(x₀, R)` the Taylor remainder of `s ↦ f(x₀ + sh)`
  (`norm_sub_taylorSum_le`, the vector-valued form of `abs_sub_taylorSum_le`) is at most
  `C (A|h|)^{m+1}`, so `∑ₙ Dⁿf(x₀)/n!` is a power series of `f` on the ball of radius
  `min(R, 1/(2A))` (`hasFPowerSeriesOnBall_of_norm_iteratedFDeriv_le`).
* Analyticity gives the estimates: at `x₀ + z`, `f` has the power series `p.changeOrigin z`, whose
  terms are at most `2C(2/ρ)ᵏ` for `|z| < ρ/4`, `‖pₙ‖ρⁿ ≤ C`, the subsets of a set of `k + l`
  elements numbering at most `2^{k+l}`; and `Dᵏf(x₀ + z)` is the symmetrization of the `k`-th term
  (`exists_norm_iteratedFDeriv_le_of_analyticAt`). Finitely many such balls cover a compact set.

Clifford-free; used for [Bra76a, Definition 8.1] (`ClassicalAnalysis/Calculus/QuaternionAnalytic.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff Nat NNReal ENNReal

namespace ClassicalAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-! ## The Taylor remainder for vector-valued functions of one variable -/

/-- The derivative of the Taylor sum of degree `m + 1` of `g` at `0` is the Taylor sum of degree
`m` of `g'`. -/
theorem hasDerivAt_taylorSum_smul (g : ℝ → F) (m : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ j ∈ Finset.range (m + 2), (s ^ j / (j.factorial : ℝ)) • iteratedDeriv j g 0)
      (∑ j ∈ Finset.range (m + 1), (s ^ j / (j.factorial : ℝ)) • iteratedDeriv j (deriv g) 0) s := by
  have hsum : HasDerivAt (fun s : ℝ => ∑ j ∈ Finset.range (m + 2),
      (s ^ j / (j.factorial : ℝ)) • iteratedDeriv j g 0)
      (∑ j ∈ Finset.range (m + 2), ((j : ℝ) * s ^ (j - 1) / j.factorial) • iteratedDeriv j g 0) s := by
    apply HasDerivAt.fun_sum
    intro j _
    exact ((hasDerivAt_pow j s).div_const _).smul_const _
  convert hsum using 1
  rw [Finset.sum_range_succ' _ (m + 1)]
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_succ']
  congr 1
  simp only [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

/-- **The Taylor remainder**, vector-valued: for `g : ℝ → F` whose iterated derivatives are
differentiable on `[0, t]`, with `‖g^{(m+1)}‖ ≤ B` there,
`‖g(t) − ∑_{j ≤ m} (tʲ/j!) g^{(j)}(0)‖ ≤ B t^{m+1}/(m+1)!`. -/
theorem norm_sub_taylorSum_le {g : ℝ → F} {t : ℝ}
    (hg : ∀ j, ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (iteratedDeriv j g) s) (m : ℕ) {B : ℝ}
    (ht : 0 ≤ t) (hB : ∀ s ∈ Icc 0 t, ‖iteratedDeriv (m + 1) g s‖ ≤ B) :
    ‖g t - ∑ j ∈ Finset.range (m + 1), (t ^ j / j.factorial) • iteratedDeriv j g 0‖ ≤
      B * t ^ (m + 1) / (m + 1).factorial := by
  induction m generalizing g t B with
  | zero =>
    have hd : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ g s := fun s hs => by simpa using hg 0 s hs
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun s => g s - g 0)
      (a := 0) (b := t) (f' := deriv g) (B := fun s => B * s) (B' := fun _ => B)
      (fun s hs => ((hd s hs).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun s hs => ((hd s (Ico_subset_Icc_self hs)).hasDerivAt.sub_const (g 0)).hasDerivWithinAt)
      (by simp) (by fun_prop)
      (fun s _ => by simpa using ((hasDerivAt_id s).const_mul B).hasDerivWithinAt)
      (fun s hs => by simpa using hB s (Ico_subset_Icc_self hs)) (right_mem_Icc.2 ht)
    simpa using this
  | succ m ih =>
    have hd : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ g s := fun s hs => by simpa using hg 0 s hs
    have hg' : ∀ j, ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (iteratedDeriv j (deriv g)) s :=
      fun j s hs => by rw [← iteratedDeriv_succ']; exact hg (j + 1) s hs
    set f : ℝ → F := fun s => g s - ∑ j ∈ Finset.range (m + 2),
      (s ^ j / (j.factorial : ℝ)) • iteratedDeriv j g 0
    set f' : ℝ → F := fun s => deriv g s - ∑ j ∈ Finset.range (m + 1),
      (s ^ j / (j.factorial : ℝ)) • iteratedDeriv j (deriv g) 0
    have hf : ∀ s ∈ Icc 0 t, HasDerivAt f (f' s) s := fun s hs =>
      (hd s hs).hasDerivAt.sub (hasDerivAt_taylorSum_smul g m s)
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := f) (a := 0) (b := t)
      (f' := f') (B := fun s => B * s ^ (m + 2) / (m + 2).factorial)
      (B' := fun s => B * s ^ (m + 1) / (m + 1).factorial)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hf s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by simp [f, Finset.sum_range_succ']) (by fun_prop)
      (fun s _ => by
        have h := ((hasDerivAt_pow (m + 2) s).const_mul B).div_const ((m + 2).factorial : ℝ)
        convert h.hasDerivWithinAt using 1
        rw [Nat.factorial_succ (m + 1)]
        push_cast
        field_simp
        ring)
      (fun s hs => by
        have hs' : s ∈ Icc 0 t := Ico_subset_Icc_self hs
        have h := ih (t := s) (fun j r hr => hg' j r ⟨hr.1, hr.2.trans hs'.2⟩) hs'.1 (B := B)
          fun r hr => by
          rw [← iteratedDeriv_succ']
          exact hB r ⟨hr.1, hr.2.trans hs'.2⟩
        simpa [f'] using h)
      (right_mem_Icc.2 ht)
    simpa [f] using this

/-! ## Derivatives along a line -/

/-- Along a line in the open set where `f` is smooth, `s ↦ Dʲf(x + sh)(h, …, h)` has derivative
`D^{j+1}f(x + sh)(h, …, h)`. -/
theorem hasDerivAt_iteratedFDeriv_line {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (x h : E) (j : ℕ) {s : ℝ} (hs : x + s • h ∈ U) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ j f (x + s • h) fun _ => h)
      (iteratedFDeriv ℝ (j + 1) f (x + s • h) fun _ => h) s := by
  have hline : HasDerivAt (fun s : ℝ => x + s • h) h s := by
    simpa using ((hasDerivAt_id s).smul_const h).const_add x
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) (x + s • h) :=
    (hf.contDiffAt (hU.mem_nhds hs)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top _)
  have h1 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) F fun _ => h).hasFDerivAt
    |>.comp_hasDerivAt s (hd.hasFDerivAt.comp_hasDerivAt s hline)
  exact h1

/-- Along a line in the open set where `f` is smooth, `(d/ds)ʲ f(x + sh) = Dʲf(x + sh)(h, …, h)`. -/
theorem iteratedDeriv_line {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (x h : E) : ∀ (j : ℕ) {s : ℝ}, x + s • h ∈ U →
      iteratedDeriv j (fun s : ℝ => f (x + s • h)) s = iteratedFDeriv ℝ j f (x + s • h) fun _ => h
  | 0, s, _ => by simp
  | j + 1, s, hs => by
    have hLo : IsOpen {s : ℝ | x + s • h ∈ U} := hU.preimage (by fun_prop)
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun s : ℝ => f (x + s • h)) =ᶠ[𝓝 s]
        fun s' : ℝ => iteratedFDeriv ℝ j f (x + s' • h) fun _ => h :=
      Filter.eventuallyEq_of_mem (hLo.mem_nhds hs) fun s' hs' => iteratedDeriv_line hU hf x h j hs'
    rw [hev.deriv_eq, (hasDerivAt_iteratedFDeriv_line hU hf x h j hs).deriv]

/-! ## Estimates give analyticity -/

theorem norm_iteratedFDeriv_apply_diag_le (f : E → F) (n : ℕ) (x h : E) :
    ‖iteratedFDeriv ℝ n f x fun _ => h‖ ≤ ‖iteratedFDeriv ℝ n f x‖ * ‖h‖ ^ n := by
  simpa using (iteratedFDeriv ℝ n f x).le_opNorm fun _ => h

/-- **Cauchy estimates give a power series**: if `f` is smooth on an open set containing
`B̄(x₀, R)` and `‖Dⁿf(y)‖ ≤ n! C Aⁿ` there, `∑ₙ Dⁿf(x₀)/n!` is a power series of `f` on the ball
of radius `min(R, 1/(2A))`. -/
theorem hasFPowerSeriesOnBall_of_norm_iteratedFDeriv_le [CompleteSpace F] {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x₀ : E} {R : ℝ} (hR : 0 < R) (hB : closedBall x₀ R ⊆ U)
    {C A : ℝ} (hA : 0 < A)
    (hb : ∀ y ∈ closedBall x₀ R, ∀ n, ‖iteratedFDeriv ℝ n f y‖ ≤ n ! * C * A ^ n) :
    HasFPowerSeriesOnBall f (fun n => (n ! : ℝ)⁻¹ • iteratedFDeriv ℝ n f x₀) x₀
      (ENNReal.ofReal (min R (2 * A)⁻¹)) := by
  set r : ℝ≥0 := (min R (2 * A)⁻¹).toNNReal
  change HasFPowerSeriesOnBall f _ x₀ r
  have hx₀ : x₀ ∈ closedBall x₀ R := mem_closedBall_self hR.le
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb x₀ hx₀ 0)
    simpa using this
  have hr : (r : ℝ) = min R (2 * A)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hrA : (r : ℝ) * A ≤ 1 / 2 := by
    rw [hr]
    calc min R (2 * A)⁻¹ * A ≤ (2 * A)⁻¹ * A := mul_le_mul_of_nonneg_right (min_le_right _ _) hA.le
      _ = 1 / 2 := by field_simp
  have hcoef : ∀ n, ‖(n ! : ℝ)⁻¹ • iteratedFDeriv ℝ n f x₀‖ ≤ C * A ^ n := fun n => by
    rw [norm_smul, norm_inv, Real.norm_natCast]
    have hn : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [inv_mul_le_iff₀ hn]
    linarith [hb x₀ hx₀ n]
  refine ⟨?_, ?_, fun {y} hy => ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _ C fun n => ?_
    calc ‖(n ! : ℝ)⁻¹ • iteratedFDeriv ℝ n f x₀‖ * (r : ℝ) ^ n ≤ C * A ^ n * (r : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (hcoef n) (by positivity)
      _ = C * ((r : ℝ) * A) ^ n := by ring
      _ ≤ C * 1 := by
          gcongr
          exact pow_le_one₀ (by positivity) (hrA.trans (by norm_num))
      _ = C := mul_one C
  · rw [ENNReal.coe_pos, ← NNReal.coe_pos, hr]; exact lt_min hR (by positivity)
  have hy : ‖y‖ < r := by simpa using hy
  have hyR : ‖y‖ < R := hy.trans_le (by rw [hr]; exact min_le_left _ _)
  have hyA : A * ‖y‖ ≤ 1 / 2 := by nlinarith [norm_nonneg y]
  set q : ℝ := A * ‖y‖
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by linarith
  set g : ℝ → F := fun s => f (x₀ + s • y)
  have hball : ∀ s ∈ Icc (0 : ℝ) 1, x₀ + s • y ∈ closedBall x₀ R := fun s hs => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    nlinarith [norm_nonneg y, hs.2]
  have hmemU : ∀ s ∈ Icc (0 : ℝ) 1, x₀ + s • y ∈ U := fun s hs => hB (hball s hs)
  have hdiffg : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (iteratedDeriv j g) s := by
    intro j s hs
    have hLo : IsOpen {s : ℝ | x₀ + s • y ∈ U} := hU.preimage (by fun_prop)
    have hev : iteratedDeriv j g =ᶠ[𝓝 s] fun s' : ℝ => iteratedFDeriv ℝ j f (x₀ + s' • y) fun _ => y :=
      Filter.eventuallyEq_of_mem (hLo.mem_nhds (hmemU s hs)) fun s' hs' =>
        iteratedDeriv_line hU hf x₀ y j hs'
    exact (hasDerivAt_iteratedFDeriv_line hU hf x₀ y j (hmemU s hs)).differentiableAt
      |>.congr_of_eventuallyEq hev
  have hterm : ∀ n, ‖(n ! : ℝ)⁻¹ • iteratedFDeriv ℝ n f x₀ (fun _ => y)‖ ≤ C * q ^ n := fun n => by
    rw [← smul_apply]
    calc ‖((n ! : ℝ)⁻¹ • iteratedFDeriv ℝ n f x₀) fun _ => y‖
        ≤ ‖(n ! : ℝ)⁻¹ • iteratedFDeriv ℝ n f x₀‖ * ‖y‖ ^ n := by
          simpa using ((n ! : ℝ)⁻¹ • iteratedFDeriv ℝ n f x₀).le_opNorm fun _ => y
      _ ≤ C * A ^ n * ‖y‖ ^ n := mul_le_mul_of_nonneg_right (hcoef n) (by positivity)
      _ = C * q ^ n := by rw [mul_pow]; ring
  have hs : Summable fun n => ((n ! : ℝ)⁻¹ • iteratedFDeriv ℝ n f x₀) fun _ => y :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left C) hterm
  have hpart : Tendsto (fun m => ∑ j ∈ Finset.range (m + 1),
      ((j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j f x₀) fun _ => y) atTop (𝓝 (f (x₀ + y))) := by
    have hrem : ∀ m, ‖f (x₀ + y) - ∑ j ∈ Finset.range (m + 1),
        ((j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j f x₀) fun _ => y‖ ≤ C * q ^ (m + 1) := by
      intro m
      have h1 := norm_sub_taylorSum_le (g := g) (t := 1) hdiffg m zero_le_one
        (B := (m + 1) ! * C * A ^ (m + 1) * ‖y‖ ^ (m + 1)) fun s hs => by
          rw [iteratedDeriv_line hU hf x₀ y (m + 1) (hmemU s hs)]
          exact (norm_iteratedFDeriv_apply_diag_le f _ _ y).trans
            (mul_le_mul_of_nonneg_right (hb _ (hball s hs) _) (by positivity))
      have hsum : ∑ j ∈ Finset.range (m + 1), ((1 : ℝ) ^ j / j.factorial) • iteratedDeriv j g 0 =
          ∑ j ∈ Finset.range (m + 1), ((j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j f x₀) fun _ => y := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [iteratedDeriv_line hU hf x₀ y j (by simpa using hmemU 0 ⟨le_refl _, zero_le_one⟩)]
        simp
      rw [hsum] at h1
      have hfac : (0 : ℝ) < (m + 1) ! := by exact_mod_cast Nat.factorial_pos _
      calc _ ≤ _ := by simpa [g] using h1
        _ = C * q ^ (m + 1) := by
          field_simp
          rw [mul_pow]
          ring
    have hlim : Tendsto (fun m : ℕ => C * q ^ (m + 1)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)
      simpa using this.const_mul C
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hlim
    rw [norm_sub_rev]
    exact hrem m
  have h2 := (hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have heq := tendsto_nhds_unique h2 hpart
  rw [← heq]
  exact hs.hasSum

/-- **Cauchy estimates on compact sets give analyticity.** -/
theorem analyticOnNhd_of_norm_iteratedFDeriv_le [ProperSpace E] [CompleteSpace F] {f : E → F} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hK : ∀ K ⊆ Ω, IsCompact K → ∃ C A : ℝ, ∀ x ∈ K, ∀ n, ‖iteratedFDeriv ℝ n f x‖ ≤ n ! * C * A ^ n) :
    AnalyticOnNhd ℝ f Ω := by
  intro x₀ hx₀
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  have hB : closedBall x₀ (R / 2) ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self hR)).trans hRΩ
  obtain ⟨C, A, hCA⟩ := hK _ hB (isCompact_closedBall x₀ (R / 2))
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hCA x₀ (mem_closedBall_self (by positivity)) 0)
    simpa using this
  have hb : ∀ y ∈ closedBall x₀ (R / 2), ∀ n,
      ‖iteratedFDeriv ℝ n f y‖ ≤ n ! * C * (max |A| 1) ^ n := fun y hy n =>
    (hCA y hy n).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg A) (le_max_left _ _) n)) (by positivity))
  exact (hasFPowerSeriesOnBall_of_norm_iteratedFDeriv_le hΩ hf (half_pos hR) hB
    (lt_of_lt_of_le one_pos (le_max_right |A| 1)) hb).analyticAt

/-! ## Analyticity gives the estimates -/

/-- **Analytic functions obey Cauchy estimates near each point**: `‖Dⁿf(y)‖ ≤ n! C Aⁿ` for `y`
near `x₀`, `C, A ≥ 0`. -/
theorem exists_norm_iteratedFDeriv_le_of_analyticAt [CompleteSpace F] {f : E → F} {x₀ : E}
    (hf : AnalyticAt ℝ f x₀) :
    ∃ δ > 0, ∃ C ≥ (0 : ℝ), ∃ A ≥ (0 : ℝ), ∀ y ∈ ball x₀ δ, ∀ n,
      ‖iteratedFDeriv ℝ n f y‖ ≤ n ! * C * A ^ n := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨ρ, hρ0, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hρ0' : (0 : ℝ) < ρ := by exact_mod_cast hρ0
  obtain ⟨C, hC, hpC⟩ := p.norm_mul_pow_le_of_lt_radius (hρr.trans_le hp.r_le)
  refine ⟨ρ / 4, by positivity, 2 * C, by positivity, 2 / ρ, by positivity, fun y hy n => ?_⟩
  set z := y - x₀
  have hz : ‖z‖ < ρ / 4 := by simpa [z, dist_eq_norm] using hy
  have hzρ : (‖z‖₊ : ℝ≥0∞) < ρ := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm]; linarith [norm_nonneg z]
  have hzr : (‖z‖₊ : ℝ≥0∞) < r := hzρ.trans hρr
  have hq := hp.changeOrigin hzr
  rw [show x₀ + z = y by simp [z]] at hq
  -- the terms of the shifted series
  have hqn : ‖p.changeOrigin z n‖ ≤ 2 * C * (2 / ρ) ^ n := by
    have h1 := p.nnNorm_changeOrigin_le n (hzr.trans_le hp.r_le)
    have hsum := p.changeOriginSeries_summable_aux₂ (hzr.trans_le hp.r_le) n
    set a : (Σ l : ℕ, { s : Finset (Fin (n + l)) // s.card = l }) → ℝ :=
      fun s => ‖p (n + s.1)‖ * ‖z‖ ^ s.1
    have ha : Summable a := by
      have := NNReal.summable_coe.2 hsum
      simpa [a] using this
    have h2 : ‖p.changeOrigin z n‖ ≤ ∑' s, a s := by
      have := NNReal.coe_le_coe.2 h1
      rw [NNReal.coe_tsum] at this
      simpa [a] using this
    set b : ℕ → ℝ := fun l => C * (ρ : ℝ)⁻¹ ^ n * (1 / 4) ^ l
    set g : (Σ l : ℕ, { s : Finset (Fin (n + l)) // s.card = l }) → ℝ := fun s => b s.1
    have hab : ∀ s, a s ≤ g s := fun ⟨l, s⟩ => by
      simp only [a, g, b]
      have hpl : ‖p (n + l)‖ ≤ C * (ρ : ℝ)⁻¹ ^ (n + l) := by
        have := hpC (n + l)
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact this
      calc ‖p (n + l)‖ * ‖z‖ ^ l ≤ C * (ρ : ℝ)⁻¹ ^ (n + l) * (ρ / 4) ^ l :=
            mul_le_mul hpl (pow_le_pow_left₀ (norm_nonneg _) hz.le l) (by positivity)
              (by positivity)
        _ = C * (ρ : ℝ)⁻¹ ^ n * (1 / 4) ^ l := by
            rw [pow_add, div_pow, inv_pow, inv_pow]
            field_simp
            rw [← mul_pow]; norm_num
    have hcard : ∀ l, ∑' s : { s : Finset (Fin (n + l)) // s.card = l }, g ⟨l, s⟩ =
        (n + l).choose l * b l := fun l => by
      rw [tsum_fintype]
      simp only [g, Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin,
        nsmul_eq_mul]
    have hbig : ∀ l, ((n + l).choose l : ℝ) * b l ≤ C * (2 / ρ) ^ n * (1 / 2) ^ l := fun l => by
      have hch : ((n + l).choose l : ℝ) ≤ 2 ^ (n + l) := by
        exact_mod_cast Nat.choose_le_two_pow _ _
      calc ((n + l).choose l : ℝ) * b l ≤ 2 ^ (n + l) * b l :=
            mul_le_mul_of_nonneg_right hch (by positivity)
        _ = C * (2 / ρ) ^ n * (1 / 2) ^ l := by
            simp only [b]
            rw [show (1 / 4 : ℝ) ^ l = (1 / 2) ^ l * (1 / 2) ^ l by rw [← mul_pow]; norm_num,
              pow_add, div_pow, inv_pow]
            field_simp
            rw [one_pow, mul_one, ← mul_pow, mul_div_cancel₀ _ hρ0'.ne']
    have hgeo : Summable fun l : ℕ => C * (2 / ρ) ^ n * (1 / 2 : ℝ) ^ l :=
      (summable_geometric_two).mul_left _
    have hg : Summable g := by
      refine (summable_sigma_of_nonneg fun s => by positivity).2 ⟨fun l => Summable.of_finite, ?_⟩
      simp only [hcard]
      exact Summable.of_nonneg_of_le (fun l => by positivity) hbig hgeo
    calc ‖p.changeOrigin z n‖ ≤ ∑' s, a s := h2
      _ ≤ ∑' s, g s := ha.tsum_le_tsum hab hg
      _ = ∑' l, ∑' s : { s : Finset (Fin (n + l)) // s.card = l }, g ⟨l, s⟩ :=
          hg.tsum_sigma' fun l => Summable.of_finite
      _ = ∑' l, ((n + l).choose l : ℝ) * b l := by simp only [hcard]
      _ ≤ ∑' l : ℕ, C * (2 / ρ) ^ n * (1 / 2 : ℝ) ^ l :=
          (Summable.of_nonneg_of_le (fun l => by positivity) hbig hgeo).tsum_le_tsum hbig hgeo
      _ = 2 * C * (2 / ρ) ^ n := by
          rw [tsum_mul_left, tsum_geometric_two]; ring
  -- the derivative is the symmetrized term
  have hD : ‖iteratedFDeriv ℝ n f y‖ ≤ n ! * ‖p.changeOrigin z n‖ := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
    rw [hq.iteratedFDeriv_eq_sum_of_completeSpace]
    calc ‖∑ σ : Equiv.Perm (Fin n), p.changeOrigin z n (fun i => v (σ i))‖
        ≤ ∑ σ : Equiv.Perm (Fin n), ‖p.changeOrigin z n‖ * ∏ i, ‖v i‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
          refine ((p.changeOrigin z n).le_opNorm _).trans_eq ?_
          rw [Equiv.prod_comp σ fun i => ‖v i‖]
      _ = n ! * ‖p.changeOrigin z n‖ * ∏ i, ‖v i‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
          ring
  calc ‖iteratedFDeriv ℝ n f y‖ ≤ n ! * ‖p.changeOrigin z n‖ := hD
    _ ≤ n ! * (2 * C * (2 / ρ) ^ n) := by gcongr
    _ = n ! * (2 * C) * (2 / ρ) ^ n := by ring

/-- **Analytic functions obey Cauchy estimates on compact sets.** -/
theorem exists_norm_iteratedFDeriv_le_of_analyticOnNhd [CompleteSpace F] {f : E → F} {Ω : Set E}
    (hf : AnalyticOnNhd ℝ f Ω) {K : Set E} (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    ∃ C A : ℝ, ∀ x ∈ K, ∀ n, ‖iteratedFDeriv ℝ n f x‖ ≤ n ! * C * A ^ n := by
  classical
  choose! δ hδ C hC A hA hb using fun x (hx : x ∈ K) =>
    exists_norm_iteratedFDeriv_le_of_analyticAt (hf x (hKΩ hx))
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun x => ball x (δ x)) fun x hx =>
    ball_mem_nhds x (hδ x hx)
  refine ⟨∑ x ∈ t, C x, ∑ x ∈ t, A x, fun y hy n => ?_⟩
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.1 (hcover hy)
  have hx := htK x hxt
  refine (hb x hx y hyx n).trans ?_
  have h1 : C x ≤ ∑ x ∈ t, C x :=
    Finset.single_le_sum (f := C) (fun x hx' => hC x (htK x hx')) hxt
  have h2 : A x ≤ ∑ x ∈ t, A x :=
    Finset.single_le_sum (f := A) (fun x hx' => hA x (htK x hx')) hxt
  have hA0 := hA x hx
  have hC0 := hC x hx
  have hCs : 0 ≤ ∑ x ∈ t, C x := Finset.sum_nonneg fun x hx' => hC x (htK x hx')
  gcongr

/-- **Real analyticity through Cauchy estimates**: a function is real-analytic on an open `Ω` iff
it is smooth there and `‖Dⁿf(x)‖ ≤ n! C Aⁿ` on each compact `K ⊆ Ω`, with `C, A` depending on
`K`. -/
theorem analyticOnNhd_iff_norm_iteratedFDeriv_le [ProperSpace E] [CompleteSpace F] {f : E → F}
    {Ω : Set E} (hΩ : IsOpen Ω) :
    AnalyticOnNhd ℝ f Ω ↔ ContDiffOn ℝ ∞ f Ω ∧ ∀ K ⊆ Ω, IsCompact K →
      ∃ C A : ℝ, ∀ x ∈ K, ∀ n, ‖iteratedFDeriv ℝ n f x‖ ≤ n ! * C * A ^ n :=
  ⟨fun hf => ⟨hf.contDiffOn_of_completeSpace.of_le le_top, fun _ hKΩ hK =>
      exists_norm_iteratedFDeriv_le_of_analyticOnNhd hf hKΩ hK⟩,
    fun h => analyticOnNhd_of_norm_iteratedFDeriv_le hΩ h.1 h.2⟩

end ClassicalAnalysis
