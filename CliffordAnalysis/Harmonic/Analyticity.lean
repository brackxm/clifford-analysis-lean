/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.InteriorEstimates

/-!
# Harmonic functions are real analytic

For `n ≥ 2`, a function harmonic on an open set containing `B̄(x₀, R)` and bounded there by `M` is
the sum of its Taylor series, `u(x₀ + h) = ∑ₘ ∂_h^m u(x₀)/m!`, for `2 n e |h| < R`
(`hasSum_iteratedDirDeriv_of_harmonicOnNhd`).  Along the segment `s ↦ x₀ + s h` the derivatives
of order `m` are at most `(2 n m / R)^m |h|^m M` by the interior estimates on balls of radius `R/2`
(`abs_iteratedDirDeriv_le`); with `m^m/m! ≤ e^m` the terms and the Taylor remainder
(`abs_sub_taylorSum_le`, `ClassicalAnalysis/Calculus/TaylorPolynomial.lean`) are at most `M qᵐ`, `q = 2 n e |h|/R < 1`.

In mathlib's sense: `∂_{v₀} ⋯ ∂_{v_{m−1}} u = D^m u(v₀, …, v_{m−1})` (`iteratedDirDeriv_ofFn_eqOn`), so
the interior estimates bound `‖D^m u(x₀)‖` (`norm_iteratedFDeriv_le_of_harmonicOnNhd`) and
`∑ₘ D^m u(x₀)/m!` is a power series of `u` on the ball of radius `R/(2ne)`
(`hasFPowerSeriesOnBall_of_harmonicOnNhd`); harmonic functions are analytic
(`analyticOnNhd_of_harmonicOnNhd`), and so are monogenic ones in coordinates
(`analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac`), and mathlib's identity principle gives **the identity theorem**
for harmonic functions and, coordinatewise, for monogenic ones
(`eqOn_of_harmonicOnNhd_of_eventuallyEq`, `eqOn_of_smoothDirac_of_eventuallyEq`), and unique
continuation from a point where all derivatives vanish (`eqOn_zero_of_iteratedFDeriv_eq_zero`,
`eqOn_zero_of_iteratedFDeriv_eq_zero_of_smoothDirac`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace Set
open scoped ContDiff Nat

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Harmonic functions are real analytic**, `n ≥ 2`: for `u` harmonic on an open set containing
`B̄(x₀, R)` and bounded there by `M`, `u(x₀ + h) = ∑ₘ ∂_h^m u(x₀)/m!` when `2 n e |h| < R`. -/
theorem hasSum_iteratedDirDeriv_of_harmonicOnNhd (hn : 2 ≤ n) {u : 𝔼 → ℝ} {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) (hu : HarmonicOnNhd u Ω) {x₀ : 𝔼} {R M : ℝ} (hR : 0 < R)
    (hB : closedBall x₀ R ⊆ Ω) (hM : ∀ y ∈ closedBall x₀ R, |u y| ≤ M) {h : 𝔼}
    (hh : 2 * n * Real.exp 1 * ‖h‖ < R) :
    HasSum (fun m => iteratedDirDeriv (List.replicate m h) u x₀ / m.factorial) (u (x₀ + h)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ (mem_closedBall_self hR.le))
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (4 : ℝ) ≤ 2 * n * Real.exp 1 := by nlinarith
  have hh2 : ‖h‖ ≤ R / 2 := by
    have := mul_le_mul_of_nonneg_right hk (norm_nonneg h)
    linarith [norm_nonneg h]
  set q : ℝ := 2 * n * Real.exp 1 * ‖h‖ / R
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [div_lt_one hR]; exact hh
  set G : ℕ → 𝔼 → ℝ := fun j => iteratedDirDeriv (List.replicate j h) u
  have hG : ∀ j, HarmonicOnNhd (G j) Ω := fun j => harmonicOnNhd_iteratedDirDeriv hn hu _
  set g : ℝ → ℝ := fun s => u (x₀ + s • h)
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x₀ + s • h) h s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const h).const_add x₀
  have hLo : IsOpen {s : ℝ | x₀ + s • h ∈ Ω} :=
    hΩ.preimage (by fun_prop)
  -- the derivatives of `g` along the line
  have hderiv : ∀ j, ∀ s, x₀ + s • h ∈ Ω → iteratedDeriv j g s = G j (x₀ + s • h) := by
    intro j
    induction j with
    | zero => intro s _; simp [g, G, iteratedDirDeriv]
    | succ j ih =>
      intro s hs
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv j g =ᶠ[𝓝 s] fun s' => G j (x₀ + s' • h) :=
        Filter.eventuallyEq_of_mem (hLo.mem_nhds hs) fun s' hs' => ih s' hs'
      rw [hev.deriv_eq]
      have hd : DifferentiableAt ℝ (G j) (x₀ + s • h) :=
        ((hG j) _ hs).1.differentiableAt (by norm_num)
      have hc := hd.hasFDerivAt.comp_hasDerivAt s (hline s)
      rw [show (fun s' => G j (x₀ + s' • h)) = G j ∘ fun s => x₀ + s • h from rfl, hc.deriv]
      simp only [G, List.replicate_succ, iteratedDirDeriv_cons]
  have hIcc : ∀ s ∈ Icc (0 : ℝ) 1, closedBall (x₀ + s • h) (R / 2) ⊆ closedBall x₀ R := by
    intro s hs y hy
    rw [mem_closedBall] at hy ⊢
    have : dist (x₀ + s • h) x₀ ≤ R / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      nlinarith [norm_nonneg h, hs.2]
    linarith [dist_triangle y (x₀ + s • h) x₀]
  have hmemΩ : ∀ s ∈ Icc (0 : ℝ) 1, x₀ + s • h ∈ Ω := fun s hs =>
    hB (hIcc s hs (mem_closedBall_self (by linarith)))
  have hdiffg : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (iteratedDeriv j g) s := by
    intro j s hs
    have hev : iteratedDeriv j g =ᶠ[𝓝 s] fun s' => G j (x₀ + s' • h) :=
      Filter.eventuallyEq_of_mem (hLo.mem_nhds (hmemΩ s hs)) fun s' hs' => hderiv j s' hs'
    have hd : DifferentiableAt ℝ (G j) (x₀ + s • h) :=
      ((hG j) _ (hmemΩ s hs)).1.differentiableAt (by norm_num)
    exact ((hd.hasFDerivAt.comp_hasDerivAt s (hline s)).differentiableAt).congr_of_eventuallyEq hev
  -- the bound on the derivatives
  have hbound : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv j g s| ≤ (2 * n * j / R) ^ j * ‖h‖ ^ j * M := by
    intro j s hs
    rw [hderiv j s (hmemΩ s hs)]
    have := abs_iteratedDirDeriv_le hn hu (List.replicate j h) (x := x₀ + s • h) (R := R / 2)
      (half_pos hR) ((hIcc s hs).trans hB) fun y hy => hM y (hIcc s hs hy)
    simp only [List.length_replicate, List.map_replicate, List.prod_replicate] at this
    convert this using 2
    field_simp
  -- `(2 n j / R)^j |h|^j / j! ≤ q^j`
  have hgeom : ∀ j : ℕ, (2 * n * j / R) ^ j * ‖h‖ ^ j * M / j.factorial ≤ M * q ^ j := by
    intro j
    have hf : (j : ℝ) ^ j / j.factorial ≤ Real.exp 1 ^ j := by
      rw [← Real.exp_nat_mul, mul_one]; exact Real.pow_div_factorial_le_exp (j : ℝ) (by positivity) j
    have hjf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    calc (2 * n * j / R) ^ j * ‖h‖ ^ j * M / j.factorial
        = M * (2 * n * ‖h‖ / R) ^ j * ((j : ℝ) ^ j / j.factorial) := by
          field_simp
          ring
      _ ≤ M * (2 * n * ‖h‖ / R) ^ j * Real.exp 1 ^ j :=
          mul_le_mul_of_nonneg_left hf (by positivity)
      _ = M * q ^ j := by simp only [q]; rw [mul_assoc, ← mul_pow]; ring_nf
  -- summability
  have hterm : ∀ m, ‖iteratedDirDeriv (List.replicate m h) u x₀ / m.factorial‖ ≤ M * q ^ m := by
    intro m
    have h0 := hbound m 0 ⟨le_refl _, zero_le_one⟩
    rw [hderiv m 0 (by simpa using hmemΩ 0 ⟨le_refl _, zero_le_one⟩), zero_smul, add_zero] at h0
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact (div_le_div_of_nonneg_right h0 (by positivity)).trans (hgeom m)
  have hs : Summable fun m => iteratedDirDeriv (List.replicate m h) u x₀ / m.factorial :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left M) hterm
  -- the partial sums tend to `u(x₀ + h)`
  have hpart : Tendsto (fun m => ∑ j ∈ Finset.range (m + 1),
      iteratedDirDeriv (List.replicate j h) u x₀ / j.factorial) atTop (𝓝 (u (x₀ + h))) := by
    have hrem : ∀ m, |u (x₀ + h) - ∑ j ∈ Finset.range (m + 1),
        iteratedDirDeriv (List.replicate j h) u x₀ / j.factorial| ≤ M * q ^ (m + 1) := by
      intro m
      have h1 := abs_sub_taylorSum_le (g := g) (t := 1) hdiffg m zero_le_one
        (fun s hs => hbound (m + 1) s hs)
      have hsum : ∑ j ∈ Finset.range (m + 1), iteratedDeriv j g 0 * (1 : ℝ) ^ j / j.factorial =
          ∑ j ∈ Finset.range (m + 1), iteratedDirDeriv (List.replicate j h) u x₀ / j.factorial := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hderiv j 0 (by simpa using hmemΩ 0 ⟨le_refl _, zero_le_one⟩)]
        simp [G]
      rw [hsum] at h1
      simp only [g, one_smul, one_pow, mul_one] at h1
      exact h1.trans (hgeom (m + 1))
    have hlim : Tendsto (fun m : ℕ => M * q ^ (m + 1)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)
      simpa using this.const_mul M
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hlim
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hrem m
  have h2 := (hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have heq := tendsto_nhds_unique h2 hpart
  rw [← heq]
  exact hs.hasSum

/-- **Monogenic functions are real analytic**, `n ≥ 2`, coordinatewise: for `f` `C²` with
`D f = 0` on an open set containing `B̄(x₀, R)`, each coordinate bounded there by `M`,
`f_s(x₀ + h) = ∑ₘ ∂_h^m f_s(x₀)/m!` when `2 n e |h| < R`. -/
theorem hasSum_iteratedDirDeriv_of_smoothDirac (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω)
    (s : Finset (Fin n)) {x₀ : 𝔼} {R M : ℝ} (hR : 0 < R)
    (hB : closedBall x₀ R ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    (hM : ∀ y ∈ closedBall x₀ R, |cliffordCoordinatesL2 f y s| ≤ M) {h : 𝔼}
    (hh : 2 * n * Real.exp 1 * ‖h‖ < R) :
    HasSum (fun m => iteratedDirDeriv (List.replicate m h) (fun x => cliffordCoordinatesL2 f x s) x₀ /
      m.factorial) (cliffordCoordinatesL2 f (x₀ + h) s) :=
  hasSum_iteratedDirDeriv_of_harmonicOnNhd hn (hΩ.preimage (euclideanSpaceEquiv n).continuous)
    ((hf.harmonicOnNhd hΩ hD).comp_CLM
      (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ)) hR hB hM hh

/-! ## Analyticity in mathlib's sense -/

/-- `∂_{v₀} ⋯ ∂_{v_{m−1}} u = D^m u(v₀, …, v_{m−1})` on an open set where `u` is smooth. -/
theorem iteratedDirDeriv_ofFn_eqOn {u : 𝔼 → ℝ} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (m : ℕ) (v : Fin m → 𝔼) :
    Set.EqOn (iteratedDirDeriv (List.ofFn v) u) (fun y => iteratedFDeriv ℝ m u y v) Ω := by
  induction m with
  | zero => intro y _; simp [iteratedDirDeriv]
  | succ m ih =>
    intro y hy
    rw [List.ofFn_succ, iteratedDirDeriv_cons]
    have hev : iteratedDirDeriv (List.ofFn (Fin.tail v)) u =ᶠ[𝓝 y]
        fun z => iteratedFDeriv ℝ m u z (Fin.tail v) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hy) (ih (Fin.tail v))
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m u) y :=
      (hu.contDiffAt (hΩ.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top _)
    show fderiv ℝ (iteratedDirDeriv (List.ofFn (Fin.tail v)) u) y (v 0) = _
    rw [hev.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply hd]
    rfl

/-- **Interior estimates in operator norm**: `‖D^m u(x)‖ ≤ (n m / R)^m M` for `u` harmonic on an
open `Ω ⊇ B̄(x, R)` and bounded by `M` there, `n ≥ 2`. -/
theorem norm_iteratedFDeriv_le_of_harmonicOnNhd (hn : 2 ≤ n) {u : 𝔼 → ℝ} {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) (hu : HarmonicOnNhd u Ω) {x : 𝔼} {R M : ℝ} (hR : 0 < R)
    (hB : closedBall x R ⊆ Ω) (hM : ∀ y ∈ closedBall x R, |u y| ≤ M) (m : ℕ) :
    ‖iteratedFDeriv ℝ m u x‖ ≤ ((n : ℝ) * m / R) ^ m * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x (mem_closedBall_self hR.le))
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg (pow_nonneg (div_nonneg (by positivity) hR.le) _) hM0) fun v => ?_
  have h1 := iteratedDirDeriv_ofFn_eqOn hΩ (contDiffOn_of_harmonicOnNhd hn hu) m v
    (hB (mem_closedBall_self hR.le))
  dsimp only at h1
  rw [← h1, Real.norm_eq_abs]
  refine (abs_iteratedDirDeriv_le hn hu (List.ofFn v) hR hB hM).trans (le_of_eq ?_)
  simp only [List.length_ofFn, List.map_ofFn, List.prod_ofFn, Function.comp_def]
  ring

/-- **Harmonic functions are analytic** in mathlib's sense, `n ≥ 2`: for `u` harmonic on an open
set containing `B̄(x₀, R)` and bounded there, `∑ₘ D^m u(x₀)/m!` is a power series of `u` on the
ball of radius `R/(2ne)` about `x₀`. -/
theorem hasFPowerSeriesOnBall_of_harmonicOnNhd (hn : 2 ≤ n) {u : 𝔼 → ℝ} {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) (hu : HarmonicOnNhd u Ω) {x₀ : 𝔼} {R M : ℝ} (hR : 0 < R)
    (hB : closedBall x₀ R ⊆ Ω) (hM : ∀ y ∈ closedBall x₀ R, |u y| ≤ M) :
    HasFPowerSeriesOnBall u
      (fun m => (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m u x₀ : FormalMultilinearSeries ℝ 𝔼 ℝ)
      x₀ (ENNReal.ofReal (R / (2 * n * Real.exp 1))) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ (mem_closedBall_self hR.le))
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hk : 0 < 2 * n * Real.exp 1 := by positivity
  have hρ : 0 < R / (2 * n * Real.exp 1) := div_pos hR hk
  have hsm := contDiffOn_of_harmonicOnNhd hn hu
  refine ⟨?_, ENNReal.ofReal_pos.2 hρ, fun {y} hy => ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _ M fun m => ?_
    rw [Real.coe_toNNReal _ hρ.le, norm_smul, norm_inv, Real.norm_natCast]
    have hjf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hf : (m : ℝ) ^ m / m.factorial ≤ Real.exp 1 ^ m := by
      rw [← Real.exp_nat_mul, mul_one]; exact Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m
    have hD := norm_iteratedFDeriv_le_of_harmonicOnNhd hn hΩ hu hR hB hM m
    calc (m.factorial : ℝ)⁻¹ * ‖iteratedFDeriv ℝ m u x₀‖ * (R / (2 * n * Real.exp 1)) ^ m
        ≤ (m.factorial : ℝ)⁻¹ * (((n : ℝ) * m / R) ^ m * M) * (R / (2 * n * Real.exp 1)) ^ m := by
          gcongr
      _ = M * ((m : ℝ) ^ m / m.factorial) * (2 * Real.exp 1)⁻¹ ^ m := by
          rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, inv_pow]
          field_simp
          ring
      _ ≤ M * Real.exp 1 ^ m * (2 * Real.exp 1)⁻¹ ^ m := by gcongr
      _ = M * (1 / 2) ^ m := by
          rw [mul_assoc, ← mul_pow]
          congr 2
          field_simp
      _ ≤ M := mul_le_of_le_one_right hM0 (pow_le_one₀ (by norm_num) (by norm_num))
  · have hy' : ‖y‖ < R / (2 * n * Real.exp 1) := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy
      exact (ENNReal.ofReal_lt_ofReal_iff hρ).1 hy
    have hh : 2 * n * Real.exp 1 * ‖y‖ < R := by rwa [lt_div_iff₀ hk, mul_comm] at hy'
    refine (hasSum_iteratedDirDeriv_of_harmonicOnNhd hn hΩ hu hR hB hM hh).congr_fun fun m => ?_
    have h1 := iteratedDirDeriv_ofFn_eqOn hΩ hsm m (fun _ => y) (hB (mem_closedBall_self hR.le))
    rw [List.ofFn_const] at h1
    dsimp only at h1
    simp [h1, div_eq_inv_mul]

/-- A harmonic function has the power series `∑ₘ D^m u(x)/m!` at each point of its open domain. -/
theorem hasFPowerSeriesAt_of_harmonicOnNhd (hn : 2 ≤ n) {u : 𝔼 → ℝ} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hu : HarmonicOnNhd u Ω) {x : 𝔼} (hx : x ∈ Ω) :
    HasFPowerSeriesAt u
      (fun m => (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m u x : FormalMultilinearSeries ℝ 𝔼 ℝ) x := by
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hB : closedBall x (ε / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hε)).trans hεΩ
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (ε / 2)).exists_bound_of_continuousOn
    ((contDiffOn_of_harmonicOnNhd hn hu).continuousOn.mono hB)
  exact (hasFPowerSeriesOnBall_of_harmonicOnNhd hn hΩ hu (half_pos hε) hB
    fun y hy => by simpa [Real.norm_eq_abs] using hM y hy).hasFPowerSeriesAt

/-- **Harmonic functions are analytic** in mathlib's sense, `n ≥ 2`. -/
theorem analyticOnNhd_of_harmonicOnNhd (hn : 2 ≤ n) {u : 𝔼 → ℝ} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hu : HarmonicOnNhd u Ω) : AnalyticOnNhd ℝ u Ω := fun _ hx =>
  (hasFPowerSeriesAt_of_harmonicOnNhd hn hΩ hu hx).analyticAt

/-- **The identity theorem for harmonic functions**, `n ≥ 2`: two functions harmonic on a
connected open set that agree near one of its points agree on all of it. -/
theorem eqOn_of_harmonicOnNhd_of_eventuallyEq (hn : 2 ≤ n) {u v : 𝔼 → ℝ} {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hu : HarmonicOnNhd u Ω) (hv : HarmonicOnNhd v Ω)
    {x₀ : 𝔼} (hx₀ : x₀ ∈ Ω) (huv : u =ᶠ[𝓝 x₀] v) : Set.EqOn u v Ω :=
  (analyticOnNhd_of_harmonicOnNhd hn hΩ hu).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_of_harmonicOnNhd hn hΩ hv) hΩc hx₀ huv

/-- **Unique continuation from a point**, `n ≥ 2`: a function harmonic on a connected open set
whose derivatives of every order vanish at one of its points vanishes on all of it. -/
theorem eqOn_zero_of_iteratedFDeriv_eq_zero (hn : 2 ≤ n) {u : 𝔼 → ℝ} {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hu : HarmonicOnNhd u Ω) {x₀ : 𝔼} (hx₀ : x₀ ∈ Ω)
    (h0 : ∀ m, iteratedFDeriv ℝ m u x₀ = 0) : Set.EqOn u 0 Ω := by
  have hp := hasFPowerSeriesAt_of_harmonicOnNhd hn hΩ hu hx₀
  have hz : (fun m => (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m u x₀ :
      FormalMultilinearSeries ℝ 𝔼 ℝ) = 0 := by
    funext m
    simp [h0 m]
  rw [hz] at hp
  exact (analyticOnNhd_of_harmonicOnNhd hn hΩ hu).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hΩc hx₀ hp.eventually_eq_zero

/-- **Harmonic functions are analytic**, for values in `ι → ℝ`, coordinatewise. -/
theorem analyticOnNhd_of_harmonicOnNhd_pi (hn : 2 ≤ n) {ι : Type*} [Fintype ι] {u : 𝔼 → ι → ℝ}
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hu : HarmonicOnNhd u Ω) : AnalyticOnNhd ℝ u Ω :=
  AnalyticOnNhd.pi (f := fun i x => u x i) fun i => analyticOnNhd_of_harmonicOnNhd hn hΩ
    (hu.comp_CLM (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ))

/-- **Monogenic functions are analytic** in mathlib's sense, in coordinates, `n ≥ 2`. -/
theorem analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) :
    AnalyticOnNhd ℝ (cliffordCoordinatesL2 f) (euclideanSpaceEquiv n ⁻¹' Ω) :=
  analyticOnNhd_of_harmonicOnNhd_pi hn (hΩ.preimage (euclideanSpaceEquiv n).continuous)
    (hf.harmonicOnNhd hΩ hD)

/-- **The identity theorem for monogenic functions**, `n ≥ 2`: two `C²` functions with `D f = 0` on
a connected open set that agree near one of its points agree on all of it. -/
theorem eqOn_of_smoothDirac_of_eventuallyEq (hn : 2 ≤ n)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hDf : Set.EqOn (smoothDirac f) 0 Ω) (hg : CliffordContDiffOn 2 g Ω)
    (hDg : Set.EqOn (smoothDirac g) 0 Ω) {x₀ : EuclideanPoint n} (hx₀ : x₀ ∈ Ω)
    (hfg : f =ᶠ[𝓝 x₀] g) : Set.EqOn f g Ω := by
  set e := euclideanSpaceEquiv n
  have hfg' : cliffordCoordinatesL2 f =ᶠ[𝓝 (e.symm x₀)] cliffordCoordinatesL2 g := by
    have h0 : {x | f x = g x} ∈ 𝓝 (e (e.symm x₀)) := by rw [e.apply_symm_apply]; exact hfg
    filter_upwards [e.continuous.continuousAt.preimage_mem_nhds h0] with y hy
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply]
    rw [show f (e y) = g (e y) from hy]
  intro x hx
  have h := (analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac hn hΩ hf hDf).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac hn hΩ hg hDg)
    (e.toHomeomorph.isPreconnected_preimage.2 hΩc)
    (show e.symm x₀ ∈ e ⁻¹' Ω by rw [Set.mem_preimage, e.apply_symm_apply]; exact hx₀) hfg'
    (show e.symm x ∈ e ⁻¹' Ω by rw [Set.mem_preimage, e.apply_symm_apply]; exact hx)
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, ContinuousLinearEquiv.apply_symm_apply,
    e] at h
  exact (euclideanCliffordCoordinateEquiv n).injective h

/-- **Unique continuation from a point for monogenic functions**, `n ≥ 2`: a `C²` function with
`D f = 0` on a connected open set, all of whose coordinate derivatives vanish at one of its points,
vanishes on it. -/
theorem eqOn_zero_of_iteratedFDeriv_eq_zero_of_smoothDirac (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) {x₀ : EuclideanPoint n} (hx₀ : x₀ ∈ Ω)
    (h0 : ∀ m, iteratedFDeriv ℝ m (cliffordCoordinatesL2 f) ((euclideanSpaceEquiv n).symm x₀) = 0) :
    Set.EqOn f 0 Ω := by
  set e := euclideanSpaceEquiv n
  have hH := hf.harmonicOnNhd hΩ hD
  have hx₀' : e.symm x₀ ∈ e ⁻¹' Ω := by rw [Set.mem_preimage, e.apply_symm_apply]; exact hx₀
  have hsm : ContDiffAt ℝ ∞ (cliffordCoordinatesL2 f) (e.symm x₀) :=
    contDiffAt_of_harmonicAt_pi hn (hH _ hx₀')
  intro x hx
  have hs : ∀ s, cliffordCoordinatesL2 f (e.symm x) s = 0 := fun s => by
    set p := (ContinuousLinearMap.proj s : (Finset (Fin n) → ℝ) →L[ℝ] ℝ)
    refine eqOn_zero_of_iteratedFDeriv_eq_zero hn (hΩ.preimage e.continuous)
      (e.toHomeomorph.isPreconnected_preimage.2 hΩc) (hH.comp_CLM p) hx₀' (fun m => ?_)
      (show e.symm x ∈ e ⁻¹' Ω by rw [Set.mem_preimage, e.apply_symm_apply]; exact hx)
    have hj := p.iteratedFDeriv_comp_left hsm (i := m) (by exact_mod_cast le_top)
    rw [hj, h0 m]
    ext
    simp
  have h := funext hs
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, ContinuousLinearEquiv.apply_symm_apply,
    e] at h
  exact (euclideanCliffordCoordinateEquiv n).injective (by rw [h, Pi.zero_apply, map_zero]; rfl)

end CliffordAnalysis
