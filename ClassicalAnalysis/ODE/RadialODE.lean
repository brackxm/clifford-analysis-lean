/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# The radial Helmholtz equation

Clifford-free: the radial part `y'' + (N/r) y' + μ² y = 0` of the Helmholtz equation in `ℝ^{N+1}`.
Written in integral form through the Volterra operator
`V u(r) = ∫ₐʳ s^{−N} ∫ₐˢ τ^N u(τ) dτ ds` (`radialVolterra`), the inverse of the radial Laplacian
`y ↦ y'' + (N/r) y'` with zero data at `a ≥ 0`.  `V` is bounded by a double integral, so its powers
decay like `(r − a)^{2k}/(2k)!`, and the Picard iteration of `y = y₀ − μ² V y` converges uniformly
on `[a, R]` (`exists_radialVolterra_fixed`), and a continuous solution of `y = −μ² V y` vanishes
(`eqOn_zero_of_eq_neg_radialVolterra`).  A solution of the integral equation solves the ODE on
`(a, R)` (`hasDerivAt_of_radialVolterra_fixed`), and conversely for `a > 0`
(`eq_radialVolterra_of_hasDerivAt`).

* **The regular solution** (`exists_radial_regular`): from `a = 0` with `y₀ = 1`, `j(0) = 1`.
* **The singular solution** (`exists_radial_singular`), `N ≥ 1`, on any `(0, R)`: near the origin
  by reduction of order, `g = j ∫ᵣ^ρ ds/(s^N j(s)²)` where `j ≥ 1/2`
  (`exists_radial_singular_local`), with `r^N g'(r) → −1` and `r^N g(r) → 0`; beyond, the solution
  of the integral equation with the data of `g` at `ρ/4`, which agrees with `g` on `[ρ/4, 3ρ/4]`.
  This is, up to normalization, the radial Bessel function of the second kind of the Helmholtz
  operator in `ℝ^{N+1}`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral

namespace ClassicalAnalysis

variable (N : ℕ) (a : ℝ)

/-- `s^{−N} ∫ₐˢ τ^N u(τ) dτ`. -/
def radialPrimitive (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  (s ^ N)⁻¹ * ∫ τ in a..s, τ ^ N * u τ

/-- **The radial Volterra operator** `V u(r) = ∫ₐʳ s^{−N} ∫ₐˢ τ^N u(τ) dτ ds`. -/
def radialVolterra (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in a..r, radialPrimitive N a u s

variable {N a}

theorem abs_radialPrimitive_le (ha : 0 ≤ a) {s : ℝ} (hs : a ≤ s) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a s)) :
    |radialPrimitive N a u s| ≤ ∫ τ in a..s, |u τ| := by
  rcases hs.eq_or_lt with rfl | hlt
  · simp [radialPrimitive]
  have hs0 : 0 < s := ha.trans_lt hlt
  have hsN : 0 < s ^ N := pow_pos hs0 N
  have hint : IntervalIntegrable (fun τ => τ ^ N * u τ) volume a s :=
    ((continuousOn_pow N).mul hu).intervalIntegrable_of_Icc hs
  rw [radialPrimitive, abs_mul, abs_inv, abs_of_pos hsN, inv_mul_le_iff₀ hsN]
  calc |∫ τ in a..s, τ ^ N * u τ| ≤ ∫ τ in a..s, |τ ^ N * u τ| :=
        abs_integral_le_integral_abs hs
    _ ≤ ∫ τ in a..s, s ^ N * |u τ| := by
        refine integral_mono_on hs hint.abs ((hu.abs).const_smul (s ^ N) |>.intervalIntegrable_of_Icc
          hs) fun τ hτ => ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg (ha.trans hτ.1) N)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha.trans hτ.1) hτ.2 N) (abs_nonneg _)
    _ = s ^ N * ∫ τ in a..s, |u τ| := integral_const_mul _ _

theorem continuousOn_radialPrimitive (ha : 0 ≤ a) {R : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a R)) : ContinuousOn (radialPrimitive N a u) (Icc a R) := by
  intro s hs
  have hF : ContinuousOn (fun s => ∫ τ in a..s, τ ^ N * u τ) (Icc a R) := by
    have hi : IntegrableOn (fun τ => τ ^ N * u τ) (uIcc a R) volume := by
      rw [uIcc_of_le (hs.1.trans hs.2)]
      exact ((continuousOn_pow N).mul hu : ContinuousOn (fun τ => τ ^ N * u τ) _).integrableOn_Icc
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) hi
    rwa [uIcc_of_le (hs.1.trans hs.2)] at this
  rcases (ha.trans hs.1).eq_or_lt with h0 | hpos
  · -- `s = 0 = a`: squeeze
    have ha0 : a = 0 := le_antisymm (h0 ▸ hs.1) ha
    subst ha0
    have hs0 : s = 0 := h0.symm
    subst hs0
    rw [ContinuousWithinAt, show radialPrimitive N 0 u 0 = 0 by simp [radialPrimitive]]
    have hG : ContinuousWithinAt (fun s => ∫ τ in (0 : ℝ)..s, |u τ|) (Icc 0 R) 0 := by
      have hi : IntegrableOn (fun τ => |u τ|) (uIcc 0 R) volume := by
        rw [uIcc_of_le hs.2]
        exact (hu.abs : ContinuousOn (fun τ => |u τ|) _).integrableOn_Icc
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) hi
      rw [uIcc_of_le hs.2] at this
      exact this 0 hs
    have hG0 : Tendsto (fun s => ∫ τ in (0 : ℝ)..s, |u τ|) (𝓝[Icc 0 R] 0) (𝓝 0) := by
      have := hG.tendsto
      simpa using this
    refine squeeze_zero_norm' ?_ hG0
    filter_upwards [self_mem_nhdsWithin] with s' hs'
    rw [Real.norm_eq_abs]
    exact abs_radialPrimitive_le le_rfl hs'.1 (hu.mono (Icc_subset_Icc le_rfl hs'.2))
  · have hinv : ContinuousWithinAt (fun s : ℝ => (s ^ N)⁻¹) (Icc a R) s :=
      (((continuous_pow N).continuousAt (x := s)).inv₀ (pow_pos hpos N).ne').continuousWithinAt
    exact hinv.mul (hF s hs)

/-- The derivative of the primitive: `(s^{−N} F)' = −(N/s) s^{−N} F + u`. -/
theorem hasDerivAt_radialPrimitive {u : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hu : IntervalIntegrable (fun τ => τ ^ N * u τ) volume a s)
    (hmeas : StronglyMeasurableAtFilter (fun τ => τ ^ N * u τ) (𝓝 s))
    (hc : ContinuousAt u s) :
    HasDerivAt (radialPrimitive N a u) (-(N / s) * radialPrimitive N a u s + u s) s := by
  have hF : HasDerivAt (fun s => ∫ τ in a..s, τ ^ N * u τ) (s ^ N * u s) s :=
    integral_hasDerivAt_right hu hmeas (((continuous_pow N).continuousAt).mul hc)
  have hP : HasDerivAt (fun s : ℝ => (s ^ N)⁻¹) (-(N * s ^ (N - 1)) / (s ^ N) ^ 2) s :=
    (hasDerivAt_pow N s).inv (pow_pos hs N).ne'
  have hfun : radialPrimitive N a u = fun s => (s ^ N)⁻¹ * ∫ τ in a..s, τ ^ N * u τ := rfl
  rw [hfun]
  convert hP.mul hF using 1
  have hsN : s ^ N ≠ 0 := (pow_pos hs N).ne'
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  · have : s ^ N = s * s ^ (N - 1) := by
      rw [← pow_succ']; congr 1; omega
    field_simp
    rw [this]
    ring

/-- `|V u| ≤ ∫∫ |u|`, iterated: a bound `C (τ − a)^k/k!` of `u` on `[a, r]` gives the bound
`C (r − a)^{k+2}/(k + 2)!` of `V u` at `r`. -/
theorem abs_radialVolterra_le (ha : 0 ≤ a) {r : ℝ} (hr : a ≤ r) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a r)) {C : ℝ} {k : ℕ}
    (hb : ∀ τ ∈ Icc a r, |u τ| ≤ C * (τ - a) ^ k / k.factorial) :
    |radialVolterra N a u r| ≤ C * (r - a) ^ (k + 2) / (k + 2).factorial := by
  have hP := continuousOn_radialPrimitive (N := N) ha hu
  have hpow : ∀ j : ℕ, ∀ s, ∫ τ in a..s, (τ - a) ^ j = (s - a) ^ (j + 1) / (j + 1) := fun j s => by
    rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ j), sub_self, integral_pow]
    simp
  calc |radialVolterra N a u r| ≤ ∫ s in a..r, |radialPrimitive N a u s| :=
        abs_integral_le_integral_abs hr
    _ ≤ ∫ s in a..r, C * (s - a) ^ (k + 1) / (k + 1).factorial := by
        refine integral_mono_on hr (hP.abs.intervalIntegrable_of_Icc hr)
          (Continuous.intervalIntegrable (by fun_prop) a r) fun s hs => ?_
        refine (abs_radialPrimitive_le ha hs.1 (hu.mono (Icc_subset_Icc le_rfl hs.2))).trans ?_
        calc ∫ τ in a..s, |u τ| ≤ ∫ τ in a..s, C * (τ - a) ^ k / k.factorial :=
              integral_mono_on hs.1 ((hu.mono (Icc_subset_Icc le_rfl hs.2)).abs.intervalIntegrable_of_Icc
                hs.1) (Continuous.intervalIntegrable (by fun_prop) a s)
                fun τ hτ => hb τ ⟨hτ.1, hτ.2.trans hs.2⟩
          _ = C * (s - a) ^ (k + 1) / (k + 1).factorial := by
              simp_rw [mul_div_assoc]
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, hpow, Nat.factorial_succ]
              push_cast
              field_simp
    _ = C * (r - a) ^ (k + 2) / (k + 2).factorial := by
        simp_rw [mul_div_assoc]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, hpow, Nat.factorial_succ (k + 1)]
        push_cast
        field_simp

theorem continuousOn_radialVolterra (ha : 0 ≤ a) {R : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a R)) : ContinuousOn (radialVolterra N a u) (Icc a R) := by
  intro r hr
  have hi : IntegrableOn (radialPrimitive N a u) (uIcc a R) volume := by
    rw [uIcc_of_le (hr.1.trans hr.2)]
    exact (continuousOn_radialPrimitive ha hu).integrableOn_Icc
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) hi
  rw [uIcc_of_le (hr.1.trans hr.2)] at this
  exact this r hr

theorem radialPrimitive_sub {s : ℝ} (hs : a ≤ s) {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a s)) (hw : ContinuousOn w (Icc a s)) :
    radialPrimitive N a (fun τ => u τ - w τ) s = radialPrimitive N a u s - radialPrimitive N a w s := by
  have h1 : IntervalIntegrable (fun τ => τ ^ N * u τ) volume a s :=
    ((continuousOn_pow N).mul hu).intervalIntegrable_of_Icc hs
  have h2 : IntervalIntegrable (fun τ => τ ^ N * w τ) volume a s :=
    ((continuousOn_pow N).mul hw).intervalIntegrable_of_Icc hs
  unfold radialPrimitive
  rw [← mul_sub, ← integral_sub h1 h2]
  simp_rw [mul_sub]

theorem radialVolterra_sub (ha : 0 ≤ a) {R r : ℝ} (hr : r ∈ Icc a R) {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a R)) (hw : ContinuousOn w (Icc a R)) :
    radialVolterra N a (fun τ => u τ - w τ) r = radialVolterra N a u r - radialVolterra N a w r := by
  have hu' := hu.mono (Icc_subset_Icc le_rfl hr.2)
  have hw' := hw.mono (Icc_subset_Icc le_rfl hr.2)
  unfold radialVolterra
  rw [← integral_sub ((continuousOn_radialPrimitive ha hu').intervalIntegrable_of_Icc hr.1)
    ((continuousOn_radialPrimitive ha hw').intervalIntegrable_of_Icc hr.1)]
  refine integral_congr fun s hs => ?_
  rw [uIcc_of_le hr.1] at hs
  exact radialPrimitive_sub hs.1 (hu'.mono (Icc_subset_Icc le_rfl hs.2))
    (hw'.mono (Icc_subset_Icc le_rfl hs.2))

/-- `|V u(r)| ≤ C (r − a)²/2` for `|u| ≤ C`. -/
theorem abs_radialVolterra_le_const (ha : 0 ≤ a) {r : ℝ} (hr : a ≤ r) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a r)) {C : ℝ} (hb : ∀ τ ∈ Icc a r, |u τ| ≤ C) :
    |radialVolterra N a u r| ≤ C * (r - a) ^ 2 / 2 := by
  have h := abs_radialVolterra_le (N := N) ha hr hu (C := C) (k := 0) fun τ hτ => by
    simpa using hb τ hτ
  simpa using h

/-- A continuous solution of `y = −μ² V y` on `[a, R]` vanishes. -/
theorem eqOn_zero_of_eq_neg_radialVolterra (ha : 0 ≤ a) {R : ℝ} (μ : ℝ) {d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc a R)) (heq : ∀ r ∈ Icc a R, d r = -(μ ^ 2 * radialVolterra N a d r)) :
    ∀ r ∈ Icc a R, d r = 0 := by
  rcases (le_or_gt a R) with haR | hRa
  swap
  · intro r hr; exact absurd (hr.1.trans hr.2) (not_le.2 hRa)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := R)).exists_bound_of_continuousOn hd
  have hM0 : ∀ r ∈ Icc a R, |d r| ≤ M := fun r hr => by simpa using hM r hr
  -- `|d(r)| ≤ M (μ²)^k (r − a)^{2k}/(2k)!`
  have hk : ∀ k : ℕ, ∀ r ∈ Icc a R,
      |d r| ≤ M * (μ ^ 2) ^ k * (r - a) ^ (2 * k) / (2 * k).factorial := by
    intro k
    induction k with
    | zero => intro r hr; simpa using hM0 r hr
    | succ k ih =>
      intro r hr
      rw [heq r hr, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg μ)]
      have hV := abs_radialVolterra_le (N := N) ha hr.1 (hd.mono (Icc_subset_Icc le_rfl hr.2))
        (C := M * (μ ^ 2) ^ k) (k := 2 * k) fun τ hτ => by
          simpa [mul_div_assoc] using ih τ ⟨hτ.1, hτ.2.trans hr.2⟩
      calc μ ^ 2 * |radialVolterra N a d r|
          ≤ μ ^ 2 * (M * (μ ^ 2) ^ k * (r - a) ^ (2 * k + 2) / (2 * k + 2).factorial) :=
            mul_le_mul_of_nonneg_left hV (sq_nonneg μ)
        _ = M * (μ ^ 2) ^ (k + 1) * (r - a) ^ (2 * (k + 1)) / (2 * (k + 1)).factorial := by
            rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_succ]
            ring
  intro r hr
  have hlim : Tendsto (fun k : ℕ => M * (μ ^ 2) ^ k * (r - a) ^ (2 * k) / (2 * k).factorial)
      atTop (𝓝 0) := by
    have h := (FloorSemiring.tendsto_pow_div_factorial_atTop (|μ| * (r - a))).comp
      (tendsto_id.const_mul_atTop' (by norm_num : (0 : ℕ) < 2))
    have h2 := h.const_mul M
    rw [mul_zero] at h2
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply, id]
    rw [mul_pow, pow_mul, sq_abs]
    ring
  have : |d r| ≤ 0 := ge_of_tendsto' hlim fun k => hk k r hr
  exact abs_nonpos_iff.1 this

variable (N a) in
/-- The Picard iterates of `y = y₀ − μ² V y`. -/
def radialPicard (μ : ℝ) (y₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => y₀
  | k + 1 => fun r => y₀ r - μ ^ 2 * radialVolterra N a (radialPicard μ y₀ k) r

/-- **Solutions of the integral equation** `y = y₀ − μ² V y` on `[a, R]`, `a ≥ 0`: the Picard
iterates converge uniformly, their differences being bounded by `M (μ²)^{k+1} (R − a)^{2k+2}/(2k+2)!`. -/
theorem exists_radialVolterra_fixed (ha : 0 ≤ a) {R : ℝ} (haR : a ≤ R) (μ : ℝ) {y₀ : ℝ → ℝ}
    (hy₀ : ContinuousOn y₀ (Icc a R)) :
    ∃ y : ℝ → ℝ, ContinuousOn y (Icc a R) ∧
      ∀ r ∈ Icc a R, y r = y₀ r - μ ^ 2 * radialVolterra N a y r := by
  set p := radialPicard N a μ y₀ with hpdef
  have hp : ∀ k, ContinuousOn (p k) (Icc a R) := by
    intro k
    induction k with
    | zero => exact hy₀
    | succ k ih => exact hy₀.sub (continuousOn_const.mul (continuousOn_radialVolterra ha ih))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := R)).exists_bound_of_continuousOn hy₀
  set d : ℕ → ℝ → ℝ := fun k r => p (k + 1) r - p k r with hd
  have hdc : ∀ k, ContinuousOn (d k) (Icc a R) := fun k => (hp (k + 1)).sub (hp k)
  have hdb : ∀ k, ∀ r ∈ Icc a R,
      |d k r| ≤ M * (μ ^ 2) ^ (k + 1) * (r - a) ^ (2 * k + 2) / (2 * k + 2).factorial := by
    intro k
    induction k with
    | zero =>
      intro r hr
      have h := abs_radialVolterra_le_const (N := N) ha hr.1 (hy₀.mono (Icc_subset_Icc le_rfl hr.2))
        (C := M) fun τ hτ => by simpa using hM τ ⟨hτ.1, hτ.2.trans hr.2⟩
      simp only [hd, hpdef, radialPicard]
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg μ)]
      calc μ ^ 2 * |radialVolterra N a y₀ r| ≤ μ ^ 2 * (M * (r - a) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left h (sq_nonneg μ)
        _ = _ := by norm_num; ring
    | succ k ih =>
      intro r hr
      have hsub := radialVolterra_sub (N := N) ha hr (hp (k + 1)) (hp k)
      have hV := abs_radialVolterra_le (N := N) ha hr.1 ((hdc k).mono (Icc_subset_Icc le_rfl hr.2))
        (C := M * (μ ^ 2) ^ (k + 1)) (k := 2 * k + 2) fun τ hτ => by
          simpa [mul_div_assoc] using ih τ ⟨hτ.1, hτ.2.trans hr.2⟩
      have heq : d (k + 1) r = -(μ ^ 2 * radialVolterra N a (d k) r) := by
        simp only [hd, hpdef, radialPicard] at hsub ⊢
        rw [hsub]
        ring
      rw [heq, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg μ)]
      calc μ ^ 2 * |radialVolterra N a (d k) r|
          ≤ μ ^ 2 * (M * (μ ^ 2) ^ (k + 1) * (r - a) ^ (2 * k + 2 + 2) / (2 * k + 2 + 2).factorial) :=
            mul_le_mul_of_nonneg_left hV (sq_nonneg μ)
        _ = _ := by
            rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by ring, pow_succ (μ ^ 2) (k + 1)]
            ring
  -- the summable majorant
  set b : ℕ → ℝ := fun k => M * (μ ^ 2) ^ (k + 1) * (R - a) ^ (2 * k + 2) / (2 * k + 2).factorial
    with hbdef
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a ⟨le_rfl, haR⟩)
  have hbd : ∀ k, ∀ r ∈ Icc a R, ‖d k r‖ ≤ b k := fun k r hr => by
    rw [Real.norm_eq_abs]
    refine (hdb k r hr).trans ?_
    simp only [hbdef]
    gcongr
    · exact sub_nonneg.2 hr.1
    · exact hr.2
  have hbs : Summable b := by
    have h := (Real.summable_pow_div_factorial (|μ| * (R - a))).comp_injective
      (i := fun k : ℕ => 2 * k + 2) fun i j h => by simp at h; omega
    refine (h.mul_left M).congr fun k => ?_
    simp only [Function.comp_apply, hbdef]
    have h2 : |μ| ^ (2 * k + 2) = (μ ^ 2) ^ (k + 1) := by
      rw [← sq_abs, ← pow_mul]; ring_nf
    rw [mul_pow, h2]
    ring
  set y : ℝ → ℝ := fun r => y₀ r + ∑' k, d k r with hydef
  have hyc : ContinuousOn y (Icc a R) := hy₀.add (continuousOn_tsum hdc hbs fun k r hr => hbd k r hr)
  refine ⟨y, hyc, fun r hr => ?_⟩
  -- `p k = y₀ + ∑_{i<k} d i`
  have htel : ∀ k τ, p k τ = y₀ τ + ∑ i ∈ Finset.range k, d i τ := by
    intro k τ
    induction k with
    | zero => simp [hpdef, radialPicard]
    | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; simp [hd]
  have hsum : ∀ τ ∈ Icc a R, Summable fun k => d k τ := fun τ hτ =>
    hbs.of_norm_bounded fun k => hbd k τ hτ
  -- `|y − p k| ≤ ∑_{i ≥ k} b i`
  have htail : ∀ k, ∀ τ ∈ Icc a R, |y τ - p k τ| ≤ ∑' i, b (i + k) := fun k τ hτ => by
    have hs : Summable fun i => |d (i + k) τ| := (summable_nat_add_iff k).2 (hsum τ hτ).abs
    have heq : y τ - p k τ = ∑' i, d (i + k) τ := by
      show (y₀ τ + ∑' i, d i τ) - p k τ = _
      rw [htel, ← (hsum τ hτ).sum_add_tsum_nat_add k]
      ring
    rw [heq, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (f := fun i => d (i + k) τ) hs).trans ?_
    exact Summable.tsum_le_tsum (fun i => hbd (i + k) τ hτ) hs ((summable_nat_add_iff k).2 hbs)
  have htail0 : Tendsto (fun k => ∑' i, b (i + k)) atTop (𝓝 0) := tendsto_sum_nat_add b
  -- pass to the limit in `p (k+1) = y₀ − μ² V (p k)`
  have h1 : Tendsto (fun k => p (k + 1) r) atTop (𝓝 (y r)) := by
    have : Tendsto (fun k => y₀ r + ∑ i ∈ Finset.range (k + 1), d i r) atTop (𝓝 (y r)) :=
      tendsto_const_nhds.add (((hsum r hr).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
    exact this.congr fun k => (htel (k + 1) r).symm
  have h2 : Tendsto (fun k => radialVolterra N a (p k) r) atTop (𝓝 (radialVolterra N a y r)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb2 : Tendsto (fun k => (∑' i, b (i + k)) * (r - a) ^ 2 / 2) atTop (𝓝 0) := by
      simpa using (htail0.mul_const ((r - a) ^ 2)).div_const 2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hb2
    rw [Real.norm_eq_abs, ← radialVolterra_sub ha hr (hp k) hyc]
    refine abs_radialVolterra_le_const ha hr.1
      (((hp k).sub hyc).mono (Icc_subset_Icc le_rfl hr.2)) fun τ hτ => ?_
    rw [Pi.sub_apply, abs_sub_comm]
    exact htail k τ ⟨hτ.1, hτ.2.trans hr.2⟩
  have h3 : Tendsto (fun k => p (k + 1) r) atTop (𝓝 (y₀ r - μ ^ 2 * radialVolterra N a y r)) :=
    (tendsto_const_nhds.sub (h2.const_mul _)).congr fun k => by simp [hpdef, radialPicard]
  exact tendsto_nhds_unique h1 h3

/-- On `(a, R)` the primitive of a continuous function is differentiable. -/
theorem hasDerivAt_radialPrimitive_of_continuousOn (ha : 0 ≤ a) {R : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a R)) {r : ℝ} (hr : r ∈ Ioo a R) :
    HasDerivAt (radialPrimitive N a u) (-(N / r) * radialPrimitive N a u r + u r) r := by
  have hIoo : Ioo a R ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
  have hcont : ContinuousOn (fun τ => τ ^ N * u τ) (Icc a R) := (continuousOn_pow N).mul hu
  refine hasDerivAt_radialPrimitive (ha.trans_lt hr.1)
    ((hcont.mono (Icc_subset_Icc le_rfl hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
    ?_ ((hu.mono Ioo_subset_Icc_self).continuousAt hIoo)
  exact (hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr

/-- **The ODE of a solution of the integral equation**: for `y = y₀ − μ² V y` on `[a, R]`,
`y' = y₀' − μ² s^{−N} ∫ₐˢ τ^N y` on `(a, R)`. -/
theorem hasDerivAt_of_radialVolterra_fixed (ha : 0 ≤ a) {R μ : ℝ} {y y₀ : ℝ → ℝ}
    (hy : ContinuousOn y (Icc a R))
    (hfix : ∀ r ∈ Icc a R, y r = y₀ r - μ ^ 2 * radialVolterra N a y r) {r y₀' : ℝ}
    (hr : r ∈ Ioo a R) (hd₀ : HasDerivAt y₀ y₀' r) :
    HasDerivAt y (y₀' - μ ^ 2 * radialPrimitive N a y r) r := by
  have hIoo : Ioo a R ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
  have hP := continuousOn_radialPrimitive (N := N) ha hy
  have hV : HasDerivAt (radialVolterra N a y) (radialPrimitive N a y r) r := by
    refine integral_hasDerivAt_right
      ((hP.mono (Icc_subset_Icc le_rfl hr.2.le)).intervalIntegrable_of_Icc hr.1.le) ?_
      ((hP.mono Ioo_subset_Icc_self).continuousAt hIoo)
    exact (hP.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr
  refine (hd₀.sub (hV.const_mul (μ ^ 2))).congr_of_eventuallyEq ?_
  filter_upwards [hIoo] with s hs
  exact hfix s (Ioo_subset_Icc_self hs)

/-- **A solution of the ODE solves the integral equation**: for `g'' + (N/s) g' + μ² g = 0` on
`(a, b)`, `a > 0`, with `g`, `g'` continuous on `[a, b]`,
`g = g(a) + a^N g'(a) ∫ₐ s^{−N} − μ² V g` on `[a, b]`. -/
theorem eq_radialVolterra_of_hasDerivAt {b μ : ℝ} (ha : 0 < a) {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s)
    (hd' : ∀ s ∈ Ioo a b, HasDerivAt g' (-(N / s) * g' s - μ ^ 2 * g s) s) :
    ∀ r ∈ Icc a b, g r = (g a + a ^ N * g' a * ∫ s in a..r, (s ^ N)⁻¹) -
      μ ^ 2 * radialVolterra N a g r := by
  intro r hr
  have hpos : ∀ s ∈ Icc a b, 0 < s := fun s hs => ha.trans_le hs.1
  -- `s^N g'(s) = a^N g'(a) − μ² ∫ₐˢ τ^N g`
  have hw : ∀ s ∈ Icc a b, s ^ N * g' s = a ^ N * g' a - μ ^ 2 * ∫ τ in a..s, τ ^ N * g τ := by
    intro s hs
    have hint : IntervalIntegrable (fun τ => -(μ ^ 2 * (τ ^ N * g τ))) volume a s :=
      ((continuousOn_const.mul ((continuousOn_pow N).mul hg)).neg.mono
        (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
    have h := integral_eq_sub_of_hasDerivAt_of_le hs.1
      (((continuousOn_pow N).mul hg').mono (Icc_subset_Icc le_rfl hs.2))
      (fun τ hτ => ?_) hint
    · rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h
      simp only [Pi.mul_apply] at h
      linarith
    · have hτ' : τ ∈ Ioo a b := ⟨hτ.1, hτ.2.trans_le hs.2⟩
      have hτ0 : τ ≠ 0 := (hpos τ (Ioo_subset_Icc_self hτ')).ne'
      convert ((hasDerivAt_pow N τ).mul (hd' τ hτ')) using 1
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN; simp
      · have : τ ^ N = τ * τ ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
        field_simp
        rw [this]
        ring
  have hg's : ∀ s ∈ Icc a b, g' s = a ^ N * g' a * (s ^ N)⁻¹ - μ ^ 2 * radialPrimitive N a g s := by
    intro s hs
    have hsN : s ^ N ≠ 0 := (pow_pos (hpos s hs) N).ne'
    have h := hw s hs
    rw [radialPrimitive]
    field_simp
    linear_combination h
  have hinvc : ContinuousOn (fun s : ℝ => (s ^ N)⁻¹) (Icc a b) := fun s hs =>
    ((continuous_pow N).continuousAt.inv₀ (pow_pos (hpos s hs) N).ne').continuousWithinAt
  have hPc := continuousOn_radialPrimitive (N := N) (R := b) ha.le hg
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hr.1 (hg.mono (Icc_subset_Icc le_rfl hr.2))
    (fun s hs => hd s ⟨hs.1, hs.2.trans_le hr.2⟩)
    ((hg'.mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1)
  have hsplit : ∫ s in a..r, g' s =
      a ^ N * g' a * (∫ s in a..r, (s ^ N)⁻¹) - μ ^ 2 * radialVolterra N a g r := by
    rw [radialVolterra, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← integral_sub ((hinvc.mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1
        |>.const_mul _)
      ((hPc.mono (Icc_subset_Icc le_rfl hr.2)).intervalIntegrable_of_Icc hr.1 |>.const_mul _)]
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le hr.1] at hs
    exact hg's s ⟨hs.1, hs.2.trans hr.2⟩
  linarith

variable (N) in
/-- **The regular solution** `j` of `j'' + (N/r) j' + μ² j = 0` on `(0, 1)`, `j(0) = 1`, with
`|j'(r)| ≤ C r`. -/
theorem exists_radial_regular (μ : ℝ) :
    ∃ j J : ℝ → ℝ, ContinuousOn j (Icc 0 1) ∧ j 0 = 1 ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt j (J r) r ∧
        HasDerivAt J (-(N / r) * J r - μ ^ 2 * j r) r) ∧
      ∃ C, ∀ r ∈ Ioo (0 : ℝ) 1, |J r| ≤ C * r := by
  obtain ⟨j, hjc, hfix⟩ := exists_radialVolterra_fixed (N := N) le_rfl zero_le_one μ
    (y₀ := fun _ => 1) continuousOn_const
  refine ⟨j, fun r => -(μ ^ 2 * radialPrimitive N 0 j r), hjc, ?_, fun r hr => ⟨?_, ?_⟩, ?_⟩
  · rw [hfix 0 ⟨le_rfl, zero_le_one⟩]; simp [radialVolterra]
  · simpa using hasDerivAt_of_radialVolterra_fixed (N := N) le_rfl hjc hfix hr
      (hasDerivAt_const r (1 : ℝ))
  · convert ((hasDerivAt_radialPrimitive_of_continuousOn (N := N) le_rfl hjc hr).const_mul
      (μ ^ 2)).neg using 1
    ring
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hjc
    refine ⟨μ ^ 2 * C, fun r hr => ?_⟩
    have hr' : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg μ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg μ)
    refine (abs_radialPrimitive_le le_rfl hr'.1 (hjc.mono (Icc_subset_Icc le_rfl hr'.2))).trans ?_
    calc ∫ τ in (0 : ℝ)..r, |j τ| ≤ ∫ τ in (0 : ℝ)..r, C :=
          integral_mono_on hr'.1 ((hjc.mono (Icc_subset_Icc le_rfl hr'.2)).abs.intervalIntegrable_of_Icc
            hr'.1) intervalIntegrable_const fun τ hτ => by
            simpa [Real.norm_eq_abs] using hC τ ⟨hτ.1, hτ.2.trans hr'.2⟩
      _ = C * r := by simp [mul_comm]

variable (N) in
/-- **The singular solution near the origin**, `N ≥ 1`, by reduction of order:
`g(r) = j(r) ∫ᵣ^{ρ} ds/(s^N j(s)²)` solves `g'' + (N/r) g' + μ² g = 0` on `(0, ρ)`, with
`r^N g'(r) → −1` and `r^N g(r) → 0` as `r → 0`. -/
theorem exists_radial_singular_local (hN : 1 ≤ N) (μ : ℝ) :
    ∃ ρ > 0, ∃ g g' : ℝ → ℝ,
      (∀ r ∈ Ioo 0 ρ, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(N / r) * g' r - μ ^ 2 * g r) r) ∧
      Tendsto (fun r => r ^ N * g' r) (𝓝[>] 0) (𝓝 (-1)) ∧
      Tendsto (fun r => r ^ N * g r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨j, J, hjc, hj0, hjd, C, hC⟩ := exists_radial_regular N μ
  -- `j ≥ 1/2` on `[0, ρ]`
  obtain ⟨ρ, hρ, hρ1, hjρ⟩ : ∃ ρ > 0, ρ < 1 ∧ ∀ r ∈ Icc 0 ρ, 1 / 2 ≤ j r := by
    have hcw : ContinuousWithinAt j (Icc 0 1) 0 := hjc 0 ⟨le_rfl, zero_le_one⟩
    have hev : ∀ᶠ r in 𝓝[Icc 0 1] 0, 1 / 2 < j r :=
      hcw.eventually (lt_mem_nhds (by rw [hj0]; norm_num))
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨min (ε / 2) (1 / 2), by positivity, by
      exact lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun r hr => ?_⟩
    have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans ((min_le_right _ _).trans (by norm_num))⟩
    refine (hεs ⟨?_, hr1⟩).le
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    exact lt_of_le_of_lt (hr.2.trans (min_le_left _ _)) (half_lt_self hε)
  obtain ⟨Cj, hCj⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hjc
  have hjpos : ∀ r ∈ Icc 0 ρ, 0 < j r := fun r hr => lt_of_lt_of_le (by norm_num) (hjρ r hr)
  set w : ℝ → ℝ := fun s => (s ^ N * j s ^ 2)⁻¹ with hw
  set v : ℝ → ℝ := fun r => ∫ s in r..ρ, w s with hv
  have hwc : ContinuousOn w (Ioc 0 ρ) := by
    intro s hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hρ1.le⟩
    refine ContinuousWithinAt.inv₀ ?_ (mul_pos (pow_pos hs.1 N)
      (pow_pos (hjpos s ⟨hs.1.le, hs.2⟩) 2)).ne'
    exact ((continuous_pow N).continuousWithinAt).mul
      (((hjc s hs1).mono (fun t (ht : t ∈ Ioc 0 ρ) => ⟨ht.1.le, ht.2.trans hρ1.le⟩)).pow 2)
  have hwle : ∀ s ∈ Ioc 0 ρ, 0 ≤ w s ∧ w s ≤ 4 * (s ^ N)⁻¹ := fun s hs => by
    have hjs := hjρ s ⟨hs.1.le, hs.2⟩
    have hsN : 0 < s ^ N := pow_pos hs.1 N
    refine ⟨by positivity, ?_⟩
    rw [hw]
    dsimp only
    rw [mul_inv, mul_comm 4]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hsN.le)
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  set g : ℝ → ℝ := fun r => j r * v r with hg
  set g' : ℝ → ℝ := fun r => J r * v r - (r ^ N * j r)⁻¹ with hg'
  refine ⟨ρ, hρ, g, g', fun r hr => ?_, ?_, ?_⟩
  · have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hρ1⟩
    have hrI : r ∈ Icc 0 ρ := Ioo_subset_Icc_self hr
    have hjr := hjpos r hrI
    have hrN : 0 < r ^ N := pow_pos hr.1 N
    have hwI : IntervalIntegrable w volume r ρ :=
      (hwc.mono (fun t (ht : t ∈ Icc r ρ) => ⟨hr.1.trans_le ht.1,
        ht.2⟩)).intervalIntegrable_of_Icc hr.2.le
    have hwat : ContinuousAt w r :=
      hwc.continuousAt (Ioc_mem_nhds hr.1 hr.2)
    have hvd : HasDerivAt v (-w r) r := by
      have := integral_hasDerivAt_left hwI
        ((hwc.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr) hwat
      simpa [hv] using this
    obtain ⟨hjr', hJr'⟩ := hjd r hr1
    have hr0 : r ≠ 0 := hr.1.ne'
    have hj0' : j r ≠ 0 := hjr.ne'
    refine ⟨?_, ?_⟩
    · convert hjr'.mul hvd using 1
      simp only [hg', hw]
      field_simp
      ring
    · have hP : HasDerivAt (fun s => s ^ N * j s) (N * r ^ (N - 1) * j r + r ^ N * J r) r :=
        (hasDerivAt_pow N r).mul hjr'
      have hinv := hP.inv (mul_pos hrN hjr).ne'
      convert (hJr'.mul hvd).sub hinv using 1
      simp only [hg, hg', hw]
      have : r ^ N = r * r ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
      field_simp
      rw [this]
      ring
  · -- `r^N g'(r) = r^N J v − 1/j → −1`
    have hj : Tendsto (fun r => (j r)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto j (𝓝[>] 0) (𝓝 1) := by
        rw [← hj0]
        refine ((hjc 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin ?_).tendsto
        exact mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self
      simpa using h1.inv₀ one_ne_zero
    have hsmall : Tendsto (fun r => r ^ N * (J r * v r)) (𝓝[>] 0) (𝓝 0) := by
      have hb : Tendsto (fun r : ℝ => |C| * 4 * ρ * r) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        simpa using this.const_mul (|C| * 4 * ρ)
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
      have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hρ1⟩
      have hrN : 0 < r ^ N := pow_pos hr.1 N
      have hv0 : 0 ≤ v r := intervalIntegral.integral_nonneg hr.2.le fun s hs =>
        (hwle s ⟨hr.1.trans_le hs.1, hs.2⟩).1
      have hvb : v r ≤ 4 * (r ^ N)⁻¹ * ρ := by
        calc v r ≤ ∫ s in r..ρ, 4 * (r ^ N)⁻¹ :=
              integral_mono_on hr.2.le ((hwc.mono (fun t (ht : t ∈ Icc r ρ) =>
                ⟨hr.1.trans_le ht.1, ht.2⟩)).intervalIntegrable_of_Icc
                hr.2.le) intervalIntegrable_const fun s hs => by
                refine (hwle s ⟨hr.1.trans_le hs.1, hs.2⟩).2.trans ?_
                exact mul_le_mul_of_nonneg_left
                  (inv_anti₀ (pow_pos hr.1 N) (pow_le_pow_left₀ hr.1.le hs.1 N)) (by norm_num)
          _ ≤ 4 * (r ^ N)⁻¹ * ρ := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
              gcongr
              linarith [hr.1]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hrN, abs_of_nonneg hv0]
      have hJb : |J r| ≤ |C| * r :=
        (hC r hr1).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hr.1.le)
      calc r ^ N * (|J r| * v r) ≤ r ^ N * (|C| * r * (4 * (r ^ N)⁻¹ * ρ)) := by
            gcongr
            exact mul_nonneg (abs_nonneg C) hr.1.le
        _ = |C| * 4 * ρ * r := by field_simp
    have := hsmall.sub hj
    rw [zero_sub] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    have hjr := hjpos r (Ioo_subset_Icc_self hr)
    have hrN : 0 < r ^ N := pow_pos hr.1 N
    simp only [hg']
    field_simp
  · -- `r^N g(r) = r^N j v`, `r^N v ≤ 4 r log(ρ/r)`
    have hlog : Tendsto (fun r : ℝ => |Cj| * 4 * (r * Real.log ρ - Real.log r * r)) (𝓝[>] 0)
        (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => r * Real.log ρ) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        simpa using this.mul_const (Real.log ρ)
      have h2 : Tendsto (fun r : ℝ => Real.log r * r) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
      simpa using (h1.sub h2).const_mul (|Cj| * 4)
    refine squeeze_zero_norm' ?_ hlog
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le.trans hρ1.le⟩
    have hrN : 0 < r ^ N := pow_pos hr.1 N
    have hv0 : 0 ≤ v r := intervalIntegral.integral_nonneg hr.2.le fun s hs =>
      (hwle s ⟨hr.1.trans_le hs.1, hs.2⟩).1
    have hvb : r ^ N * v r ≤ 4 * (r * Real.log ρ - Real.log r * r) := by
      have hlogint : ∫ s in r..ρ, s⁻¹ = Real.log ρ - Real.log r := by
        rw [integral_inv_of_pos hr.1 hρ, Real.log_div hρ.ne' hr.1.ne']
      calc r ^ N * v r ≤ r ^ N * ∫ s in r..ρ, 4 * r ^ (1 - (N : ℤ)) * s⁻¹ := by
            refine mul_le_mul_of_nonneg_left (integral_mono_on hr.2.le
              ((hwc.mono (fun t (ht : t ∈ Icc r ρ) =>
                ⟨hr.1.trans_le ht.1, ht.2⟩)).intervalIntegrable_of_Icc hr.2.le)
              (((continuousOn_inv₀).mono (fun t (ht : t ∈ Icc r ρ) =>
                (hr.1.trans_le ht.1).ne')).intervalIntegrable_of_Icc hr.2.le |>.const_mul _)
              fun s hs => ?_) hrN.le
            have hs0 : 0 < s := hr.1.trans_le hs.1
            refine (hwle s ⟨hs0, hs.2⟩).2.trans ?_
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            -- `s^{−N} ≤ r^{1−N} s^{−1}` for `s ≥ r`, `N ≥ 1`
            have hzN : r ^ (1 - (N : ℤ)) * s⁻¹ = (r ^ (N - 1))⁻¹ * s⁻¹ := by
              rw [show (1 : ℤ) - N = -((N - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
            rw [hzN, ← mul_inv, inv_le_inv₀ (pow_pos hs0 N) (mul_pos (pow_pos hr.1 _) hs0)]
            calc r ^ (N - 1) * s ≤ s ^ (N - 1) * s :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.1.le hs.1 _) hs0.le
              _ = s ^ N := by rw [← pow_succ]; congr 1; omega
        _ = 4 * (r * Real.log ρ - Real.log r * r) := by
            rw [intervalIntegral.integral_const_mul, hlogint]
            have : r ^ N * r ^ (1 - (N : ℤ)) = r := by
              rw [← zpow_natCast, ← zpow_add₀ hr.1.ne']; simp
            calc r ^ N * (4 * r ^ (1 - (N : ℤ)) * (Real.log ρ - Real.log r))
                = 4 * (r ^ N * r ^ (1 - (N : ℤ))) * (Real.log ρ - Real.log r) := by ring
              _ = _ := by rw [this]; ring
    rw [Real.norm_eq_abs]
    simp only [hg]
    rw [mul_left_comm, abs_mul, abs_of_nonneg (mul_nonneg hrN.le hv0), mul_comm]
    have hjb : |j r| ≤ |Cj| := by
      have := hCj r hr1
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    calc r ^ N * v r * |j r| ≤ 4 * (r * Real.log ρ - Real.log r * r) * |Cj| := by
          refine mul_le_mul hvb hjb (abs_nonneg _) ?_
          linarith [mul_nonneg hrN.le hv0]
      _ = |Cj| * 4 * (r * Real.log ρ - Real.log r * r) := by ring

/-- `V u(r)` depends only on `u` on `[a, r]`. -/
private theorem radialVolterra_congr {r : ℝ} (hr : a ≤ r) {u w : ℝ → ℝ} (h : EqOn u w (Icc a r)) :
    radialVolterra N a u r = radialVolterra N a w r := by
  unfold radialVolterra
  refine integral_congr fun s hs => ?_
  rw [uIcc_of_le hr] at hs
  unfold radialPrimitive
  congr 1
  refine integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hs.1] at hτ
  simp only [h ⟨hτ.1, hτ.2.trans hs.2⟩]

/-- **Solutions of the integral equation on `[a, ∞)`**: the solutions on the intervals `[a, a + m]`
agree on their common part (`eqOn_zero_of_eq_neg_radialVolterra`), so they glue. -/
theorem exists_radialVolterra_fixed_Ici (ha : 0 ≤ a) (μ : ℝ) {y₀ : ℝ → ℝ}
    (hy₀ : ContinuousOn y₀ (Ici a)) :
    ∃ y : ℝ → ℝ, ContinuousOn y (Ici a) ∧
      ∀ r ∈ Ici a, y r = y₀ r - μ ^ 2 * radialVolterra N a y r := by
  have hle : ∀ m : ℕ, a ≤ a + m := fun m => by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  choose Y hYc hYfix using fun m : ℕ =>
    exists_radialVolterra_fixed (N := N) ha (hle m) μ (hy₀.mono Icc_subset_Ici_self)
  -- consistency
  have hcons : ∀ m m' : ℕ, m ≤ m' → ∀ r ∈ Icc a (a + m), Y m r = Y m' r := by
    intro m m' hmm' r hr
    have hsub : Icc a (a + m) ⊆ Icc a (a + m') :=
      Icc_subset_Icc le_rfl (by linarith [(Nat.cast_le (α := ℝ)).2 hmm'])
    have hc' := (hYc m').mono hsub
    have hz := eqOn_zero_of_eq_neg_radialVolterra (N := N) ha μ ((hYc m).sub hc') fun s hs => by
      show Y m s - Y m' s = -(μ ^ 2 * radialVolterra N a (fun τ => Y m τ - Y m' τ) s)
      rw [radialVolterra_sub ha hs (hYc m) hc', hYfix m s hs, hYfix m' s (hsub hs)]
      ring
    exact sub_eq_zero.1 (hz r hr)
  set y : ℝ → ℝ := fun r => Y ⌈r - a⌉₊ r with hy
  have hyY : ∀ m : ℕ, EqOn y (Y m) (Icc a (a + m)) := fun m r hr => by
    have h1 : ⌈r - a⌉₊ ≤ m := Nat.ceil_le.2 (by linarith [hr.2])
    have h2 : r ∈ Icc a (a + ⌈r - a⌉₊) := ⟨hr.1, by linarith [Nat.le_ceil (r - a)]⟩
    exact hcons _ _ h1 r h2
  refine ⟨y, fun r hr => ?_, fun r hr => ?_⟩
  · set m := ⌈r - a⌉₊ + 1
    have hrm : r < a + m := by
      have := Nat.le_ceil (r - a)
      simp only [m, Nat.cast_add, Nat.cast_one]; linarith
    have hc : ContinuousWithinAt y (Icc a (a + m)) r :=
      ((hYc m).congr (hyY m)) r ⟨hr, hrm.le⟩
    have hmem : Icc a (a + m) ∈ 𝓝[Ici a] r := by
      have : Iio (a + m) ∈ 𝓝 r := Iio_mem_nhds hrm
      filter_upwards [inter_mem_nhdsWithin (Ici a) this] with s hs using ⟨hs.1, hs.2.le⟩
    exact hc.mono_of_mem_nhdsWithin hmem
  · set m := ⌈r - a⌉₊
    have hrm : r ∈ Icc a (a + m) := ⟨hr, by linarith [Nat.le_ceil (r - a)]⟩
    rw [hyY m hrm, hYfix m r hrm,
      radialVolterra_congr (N := N) hr fun s hs => (hyY m ⟨hs.1, hs.2.trans hrm.2⟩).symm]

variable (N) in
/-- **The singular solution of the radial Helmholtz equation** on `(0, ∞)`, `N ≥ 1`:
`g'' + (N/r) g' + μ² g = 0` with `r^N g'(r) → −1` and `r^N g(r) → 0` at the origin.  Near the
origin it is the solution of `exists_radial_singular_local`; beyond, the solution of the integral
equation on `[ρ/4, ∞)` with its data at `ρ/4` (`exists_radialVolterra_fixed_Ici`), the two agreeing
on `[ρ/4, 3ρ/4]`. -/
theorem exists_radial_singular_global (hN : 1 ≤ N) (μ : ℝ) :
    ∃ g g' : ℝ → ℝ,
      (∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(N / r) * g' r - μ ^ 2 * g r) r) ∧
      Tendsto (fun r => r ^ N * g' r) (𝓝[>] 0) (𝓝 (-1)) ∧
      Tendsto (fun r => r ^ N * g r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ρ, hρ, g₀, g₀', hd₀, hlim', hlim⟩ := exists_radial_singular_local N hN μ
  set a := ρ / 4 with ha
  set b := ρ / 2 with hb
  set b' := 3 * ρ / 4 with hb'
  have ha0 : 0 < a := by positivity
  have hab : a < b := by rw [ha, hb]; linarith
  have hbb' : b < b' := by rw [hb, hb']; linarith
  have hb'ρ : b' < ρ := by rw [hb']; linarith
  set c := a ^ N * g₀' a with hc
  set y₀ : ℝ → ℝ := fun r => g₀ a + c * ∫ s in a..r, (s ^ N)⁻¹ with hy₀
  have hinvc : ContinuousOn (fun s : ℝ => (s ^ N)⁻¹) (Ioi 0) := fun s hs =>
    ((continuous_pow N).continuousAt.inv₀ (pow_pos (show (0 : ℝ) < s from hs) N).ne').continuousWithinAt
  have hW : ∀ r, 0 < r → HasDerivAt (fun r => ∫ s in a..r, (s ^ N)⁻¹) (r ^ N)⁻¹ r := fun r hr0 =>
    integral_hasDerivAt_right ((hinvc.mono fun s hs => by
        rw [mem_uIcc] at hs
        rcases hs with hs | hs
        · exact ha0.trans_le hs.1
        · exact hr0.trans_le hs.1).intervalIntegrable)
      ((hinvc.mono fun s (hs : s ∈ Ioi 0) => hs).stronglyMeasurableAtFilter isOpen_Ioi r hr0)
      (hinvc.continuousAt (Ioi_mem_nhds hr0))
  have hy₀c : ContinuousOn y₀ (Ici a) := fun r hr =>
    (continuousAt_const.add (continuousAt_const.mul
      (hW r (ha0.trans_le hr)).continuousAt)).continuousWithinAt
  obtain ⟨Y, hYc, hYfix⟩ := exists_radialVolterra_fixed_Ici (N := N) ha0.le μ hy₀c
  set Y' : ℝ → ℝ := fun r => c * (r ^ N)⁻¹ - μ ^ 2 * radialPrimitive N a Y r with hY'
  have hYd : ∀ r ∈ Ioi a, HasDerivAt Y (Y' r) r ∧
      HasDerivAt Y' (-(N / r) * Y' r - μ ^ 2 * Y r) r := by
    intro r hr
    have hr0 : 0 < r := ha0.trans hr
    have hr' : r ∈ Ioo a (r + 1) := ⟨hr, by linarith⟩
    have hYc' : ContinuousOn Y (Icc a (r + 1)) := hYc.mono Icc_subset_Ici_self
    refine ⟨?_, ?_⟩
    · exact hasDerivAt_of_radialVolterra_fixed (N := N) ha0.le hYc'
        (fun s hs => hYfix s hs.1) hr'
        ((hasDerivAt_const r (g₀ a)).add ((hW r hr0).const_mul c) |>.congr_deriv (by simp))
    · have hinv : HasDerivAt (fun s : ℝ => (s ^ N)⁻¹) (-(N * r ^ (N - 1)) / (r ^ N) ^ 2) r :=
        (hasDerivAt_pow N r).inv (pow_pos hr0 N).ne'
      convert (hinv.const_mul c).sub ((hasDerivAt_radialPrimitive_of_continuousOn (N := N) ha0.le
        hYc' hr').const_mul (μ ^ 2)) using 1
      simp only [hY']
      have : r ^ N = r * r ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
      have hr0' : r ≠ 0 := hr0.ne'
      field_simp
      rw [this]
      ring
  -- `g₀ = Y` on `[a, b']`
  have hg₀c : ContinuousOn g₀ (Icc a b') := fun r hr =>
    ((hd₀ r ⟨ha0.trans_le hr.1, hr.2.trans_lt hb'ρ⟩).1.continuousAt).continuousWithinAt
  have hg₀'c : ContinuousOn g₀' (Icc a b') := fun r hr =>
    ((hd₀ r ⟨ha0.trans_le hr.1, hr.2.trans_lt hb'ρ⟩).2.continuousAt).continuousWithinAt
  have hg₀fix := eq_radialVolterra_of_hasDerivAt (N := N) (μ := μ) ha0 hg₀c hg₀'c
    (fun s hs => (hd₀ s ⟨ha0.trans hs.1, hs.2.trans hb'ρ⟩).1)
    (fun s hs => (hd₀ s ⟨ha0.trans hs.1, hs.2.trans hb'ρ⟩).2)
  have hYc' : ContinuousOn Y (Icc a b') := hYc.mono Icc_subset_Ici_self
  have heq : ∀ r ∈ Icc a b', g₀ r = Y r := by
    have hz := eqOn_zero_of_eq_neg_radialVolterra (N := N) ha0.le μ (hg₀c.sub hYc')
      fun r hr => by
        show g₀ r - Y r = -(μ ^ 2 * radialVolterra N a (fun τ => g₀ τ - Y τ) r)
        rw [radialVolterra_sub ha0.le hr hg₀c hYc', hg₀fix r hr, hYfix r hr.1]
        simp only [hy₀, hc]
        ring
    exact fun r hr => sub_eq_zero.1 (hz r hr)
  have heq' : ∀ r ∈ Ioo a b', g₀' r = Y' r := fun r hr => by
    have h1 := (hd₀ r ⟨ha0.trans hr.1, hr.2.trans hb'ρ⟩).1
    have h2 := (hYd r hr.1).1
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact heq s (Ioo_subset_Icc_self hs)
  -- the glued solution
  set g : ℝ → ℝ := fun r => if r ≤ b then g₀ r else Y r with hg
  set g' : ℝ → ℝ := fun r => if r ≤ b then g₀' r else Y' r with hg'
  have hnear0 : ∀ r < b, (g =ᶠ[𝓝 r] g₀) ∧ (g' =ᶠ[𝓝 r] g₀') := fun r hr => by
    constructor <;> filter_upwards [Iio_mem_nhds hr] with s hs <;> simp [hg, hg', hs.le]
  have hnearY : ∀ r, a < r → (g =ᶠ[𝓝 r] Y) ∧ (g' =ᶠ[𝓝 r] Y') := fun r hr => by
    have hU : Ioi a ∈ 𝓝 r := Ioi_mem_nhds hr
    constructor <;> filter_upwards [hU] with s hs
    · by_cases hsb : s ≤ b
      · simp only [hg, hsb, ↓reduceIte]; exact heq s ⟨hs.le, hsb.trans hbb'.le⟩
      · simp [hg, hsb]
    · by_cases hsb : s ≤ b
      · simp only [hg', hsb, ↓reduceIte]; exact heq' s ⟨hs, hsb.trans_lt hbb'⟩
      · simp [hg', hsb]
  refine ⟨g, g', fun r hr => ?_, ?_, ?_⟩
  · by_cases hrb : r < b
    · obtain ⟨h1, h2⟩ := hnear0 r hrb
      obtain ⟨d1, d2⟩ := hd₀ r ⟨hr, hrb.trans (by rw [hb]; linarith)⟩
      refine ⟨(d1.congr_of_eventuallyEq h1).congr_deriv (h2.self_of_nhds).symm, ?_⟩
      refine (d2.congr_of_eventuallyEq h2).congr_deriv ?_
      rw [h2.self_of_nhds, h1.self_of_nhds]
    · have hra : a < r := lt_of_lt_of_le hab (not_lt.1 hrb)
      obtain ⟨h1, h2⟩ := hnearY r hra
      obtain ⟨d1, d2⟩ := hYd r hra
      refine ⟨(d1.congr_of_eventuallyEq h1).congr_deriv (h2.self_of_nhds).symm, ?_⟩
      refine (d2.congr_of_eventuallyEq h2).congr_deriv ?_
      rw [h2.self_of_nhds, h1.self_of_nhds]
  · refine hlim'.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < b by positivity)] with r hr
    rw [(hnear0 r hr.2).2.self_of_nhds]
  · refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < b by positivity)] with r hr
    rw [(hnear0 r hr.2).1.self_of_nhds]

variable (N) in
/-- **The singular solution of the radial Helmholtz equation** on `(0, R)`, `N ≥ 1`: the
restriction of `exists_radial_singular_global`. -/
theorem exists_radial_singular (hN : 1 ≤ N) (μ R : ℝ) :
    ∃ g g' : ℝ → ℝ,
      (∀ r ∈ Ioo 0 R, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(N / r) * g' r - μ ^ 2 * g r) r) ∧
      Tendsto (fun r => r ^ N * g' r) (𝓝[>] 0) (𝓝 (-1)) ∧
      Tendsto (fun r => r ^ N * g r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨g, g', hd, h1, h2⟩ := exists_radial_singular_global N hN μ
  exact ⟨g, g', fun r hr => hd r hr.1, h1, h2⟩

end ClassicalAnalysis
