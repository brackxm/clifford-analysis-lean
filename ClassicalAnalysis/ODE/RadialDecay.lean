/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Decaying solutions of the radial Helmholtz equation vanish

Clifford-free, the one-dimensional half of Rellich's lemma. For real `k ≠ 0` and `μ`, a solution of
`w'' + (k² − μ/r²) w = 0` on `(R₀, ∞)`, `R₀ ≥ 0`, with `w(r) → 0` as `r → ∞` vanishes on `(R₀, ∞)`
(`eqOn_zero_of_radial_tendsto`):

* `w'' → 0`, so `w' → 0` (on `[r, r + 1]`, `w(r + 1) − w(r) − w'(r)` is bounded by `sup |w''|`);
* the energy `E = w'² + (k² − μ/r²) w²` has `E' = 2μ w²/r³`, and for `r` large `k² − μ/r² ≥ k²/2`,
  so `e^{−β/r} E` is nondecreasing for `β = 4|μ|/k²`; it is `≥ 0` and tends to `0`, so it vanishes,
  and with it `w` (`eqOn_zero_of_radial_tendsto_large`);
* below, `e^{Lr}(w'² + w²)` is nondecreasing on `[a, r₁]` for `L = 1 + k² + |μ|/a²`, `a > R₀`, and
  vanishes at `r₁`.

For the coefficient `c` of a spherical harmonic of degree `ℓ` of a solution of the Helmholtz
equation in `ℝᴺ`, `c'' + (a/r) c' + (k² − m/r²) c = 0` with `a = N − 1`, `m = ℓ(ℓ + N − 2)`, and
`w = r^{a/2} c` solves the equation above with `μ = m + a(a − 2)/4`
(`eqOn_zero_of_radial_coeff_tendsto`): `r^a c² → 0` forces `c = 0`. No Bessel function enters.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace ClassicalAnalysis

variable {k μ R₀ : ℝ} {w p : ℝ → ℝ}

/-- `w → 0` and `w'' → 0` give `w' → 0`. -/
private theorem tendsto_deriv_zero (hw : ∀ r, R₀ < r → HasDerivAt w (p r) r)
    (hp : ∀ r, R₀ < r → HasDerivAt p (-(k ^ 2 - μ / r ^ 2) * w r) r)
    (hlim : Tendsto w atTop (𝓝 0)) : Tendsto p atTop (𝓝 0) := by
  have hq : Tendsto (fun r : ℝ => -(k ^ 2 - μ / r ^ 2) * w r) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => μ / r ^ 2) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := μ)).div_atTop (tendsto_pow_atTop two_ne_zero)
    simpa using ((tendsto_const_nhds (x := k ^ 2)).sub h1).neg.mul hlim
  rw [Metric.tendsto_atTop] at hq hlim ⊢
  intro ε hε
  obtain ⟨T₁, hT₁⟩ := hlim (ε / 4) (by linarith)
  obtain ⟨T₂, hT₂⟩ := hq (ε / 4) (by linarith)
  refine ⟨max (R₀ + 1) (max T₁ T₂), fun r hr => ?_⟩
  have hr1 : R₀ + 1 ≤ r := le_of_max_le_left hr
  have hrT₁ : T₁ ≤ r := (le_max_left _ _).trans (le_of_max_le_right hr)
  have hrT₂ : T₂ ≤ r := (le_max_right _ _).trans (le_of_max_le_right hr)
  -- `|p t − p r| ≤ ε/4` on `[r, r + 1]`
  have hpd : ∀ t ∈ Icc r (r + 1), HasDerivWithinAt p (-(k ^ 2 - μ / t ^ 2) * w t) (Icc r (r + 1)) t :=
    fun t ht => (hp t (by linarith [ht.1])).hasDerivWithinAt
  have hpb := norm_image_sub_le_of_norm_deriv_le_segment' hpd (C := ε / 4) fun t ht => by
    have := hT₂ t (by linarith [ht.1]); rw [dist_zero_right] at this; exact this.le
  -- `f(t) = w t − t p r`
  have hfd : ∀ t ∈ Icc r (r + 1), HasDerivWithinAt (fun t => w t - t * p r) (p t - p r)
      (Icc r (r + 1)) t := fun t ht => by
    exact (((hw t (by linarith [ht.1])).sub ((hasDerivAt_id' t).mul_const (p r))).hasDerivWithinAt
      (s := Icc r (r + 1))).congr_deriv (by ring)
  have hfb := norm_image_sub_le_of_norm_deriv_le_segment' hfd (C := ε / 4) fun t ht => by
    have := hpb t (Ico_subset_Icc_self ht)
    have h1 : t - r ≤ 1 := by linarith [ht.2]
    calc ‖p t - p r‖ ≤ ε / 4 * (t - r) := this
      _ ≤ ε / 4 * 1 := by gcongr
      _ = ε / 4 := mul_one _
  have h := hfb (r + 1) ⟨by linarith, le_rfl⟩
  have hw1 := hT₁ (r + 1) (by linarith)
  have hw0 := hT₁ r hrT₁
  rw [dist_zero_right] at hw1 hw0 ⊢
  rw [Real.norm_eq_abs] at h hw1 hw0 ⊢
  have e : w (r + 1) - (r + 1) * p r - (w r - r * p r) = w (r + 1) - w r - p r := by ring
  rw [e] at h
  have := abs_sub_abs_le_abs_sub (p r) (w (r + 1) - w r)
  rw [show p r - (w (r + 1) - w r) = -(w (r + 1) - w r - p r) by ring, abs_neg] at this
  have := abs_sub (w (r + 1)) (w r)
  nlinarith [abs_nonneg (p r)]

/-- **The energy argument at infinity**: for `r` beyond `r₁`, a decaying solution vanishes. -/
private theorem eventually_eq_zero (hk : k ≠ 0) (hR₀ : 0 ≤ R₀)
    (hw : ∀ r, R₀ < r → HasDerivAt w (p r) r)
    (hp : ∀ r, R₀ < r → HasDerivAt p (-(k ^ 2 - μ / r ^ 2) * w r) r)
    (hlim : Tendsto w atTop (𝓝 0)) :
    ∃ r₁, R₀ < r₁ ∧ ∀ r, r₁ ≤ r → w r = 0 ∧ p r = 0 := by
  have hk2 : 0 < k ^ 2 := by positivity
  set β := 4 * |μ| / k ^ 2 with hβ
  set r₁ := max (R₀ + 1) (max 1 (2 * |μ| / k ^ 2)) with hr₁
  have hr₁R : R₀ + 1 ≤ r₁ := le_max_left _ _
  have hr₁1 : 1 ≤ r₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hr₁μ : 2 * |μ| / k ^ 2 ≤ r₁ := (le_max_right _ _).trans (le_max_right _ _)
  -- the coefficient is at least `k²/2` beyond `r₁`
  have hcoef : ∀ r, r₁ ≤ r → k ^ 2 / 2 ≤ k ^ 2 - μ / r ^ 2 := fun r hr => by
    have hr1 : 1 ≤ r := hr₁1.trans hr
    have hr2 : r ≤ r ^ 2 := by nlinarith
    have hμ : 2 * |μ| ≤ k ^ 2 * r ^ 2 := by
      have := (div_le_iff₀ hk2).1 (hr₁μ.trans (hr.trans hr2))
      linarith
    have : μ / r ^ 2 ≤ k ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [le_abs_self μ]
    linarith
  set E : ℝ → ℝ := fun r => p r ^ 2 + (k ^ 2 - μ / r ^ 2) * w r ^ 2 with hE
  set G : ℝ → ℝ := fun r => Real.exp (-(β / r)) * E r with hG
  have hEd : ∀ r, R₀ < r → HasDerivAt E (2 * μ * w r ^ 2 / r ^ 3) r := fun r hr => by
    have hr0 : r ≠ 0 := by linarith
    have hinv : HasDerivAt (fun r : ℝ => μ / r ^ 2) (-(2 * μ) / r ^ 3) r := by
      have := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr0)).const_mul μ
      convert this using 1
      · funext s; rw [div_eq_mul_inv, Pi.inv_apply]
      · simp only [Nat.cast_ofNat]; field_simp; ring
    have h := ((hp r hr).fun_pow 2).add (((hasDerivAt_const r (k ^ 2)).sub hinv).mul
      ((hw r hr).fun_pow 2))
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.sub_apply]
    field_simp
    ring
  have hGd : ∀ r, R₀ < r → HasDerivAt G (Real.exp (-(β / r)) * (β / r ^ 2 * E r +
      2 * μ * w r ^ 2 / r ^ 3)) r := fun r hr => by
    have hr0 : r ≠ 0 := by linarith
    have h1 : HasDerivAt (fun r => -(β / r)) (β / r ^ 2) r := by
      have := ((hasDerivAt_id r).inv hr0).const_mul β
      convert this.neg using 1
      · funext s; simp [div_eq_mul_inv]
      · simp only [id]; field_simp
    convert (h1.exp).mul (hEd r hr) using 1
    ring
  have hE0 : ∀ r, r₁ ≤ r → k ^ 2 / 2 * w r ^ 2 ≤ E r := fun r hr => by
    simp only [hE]
    nlinarith [sq_nonneg (p r), hcoef r hr, sq_nonneg (w r)]
  have hG0 : ∀ r, r₁ ≤ r → 0 ≤ G r := fun r hr =>
    mul_nonneg (Real.exp_pos _).le ((by positivity : (0 : ℝ) ≤ k ^ 2 / 2 * w r ^ 2).trans (hE0 r hr))
  have hmono : MonotoneOn G (Ici r₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici r₁)
      (fun r hr => (hGd r (by linarith [mem_Ici.1 hr])).continuousAt.continuousWithinAt)
      (fun r hr => (hGd r ?_).hasDerivWithinAt) fun r hr => ?_
    · rw [interior_Ici] at hr; linarith [mem_Ioi.1 hr]
    · rw [interior_Ici] at hr
      have hr' : r₁ ≤ r := (mem_Ioi.1 hr).le
      have hr1 : 1 ≤ r := hr₁1.trans hr'
      refine mul_nonneg (Real.exp_pos _).le ?_
      have hr3 : 0 < r ^ 3 := by positivity
      have hβE : β / r ^ 2 * E r ≥ 2 * |μ| * w r ^ 2 / r ^ 2 := by
        have h1 : 2 * |μ| * w r ^ 2 ≤ β * E r := by
          calc 2 * |μ| * w r ^ 2 = 4 * |μ| / k ^ 2 * (k ^ 2 / 2 * w r ^ 2) := by
                field_simp; ring
            _ ≤ β * E r := mul_le_mul_of_nonneg_left (hE0 r hr') (by positivity)
        rw [div_mul_eq_mul_div, ge_iff_le]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      have hr23 : 2 * |μ| * w r ^ 2 / r ^ 3 ≤ 2 * |μ| * w r ^ 2 / r ^ 2 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith
      have : -(2 * |μ| * w r ^ 2 / r ^ 3) ≤ 2 * μ * w r ^ 2 / r ^ 3 := by
        rw [← neg_div]
        apply div_le_div_of_nonneg_right _ hr3.le
        nlinarith [neg_abs_le μ, sq_nonneg (w r)]
      linarith
  -- `G → 0`
  have hpl := tendsto_deriv_zero hw hp hlim
  have hGl : Tendsto G atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => μ / r ^ 2) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := μ)).div_atTop (tendsto_pow_atTop two_ne_zero)
    have h2 : Tendsto (fun r : ℝ => -(β / r)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := β)).div_atTop tendsto_id).neg
    have hEl : Tendsto E atTop (𝓝 0) := by
      simpa using (hpl.pow 2).add (((tendsto_const_nhds (x := k ^ 2)).sub h1).mul (hlim.pow 2))
    simpa using ((Real.continuous_exp.tendsto _).comp h2).mul hEl
  refine ⟨r₁, by linarith, fun r hr => ?_⟩
  have hGr : G r ≤ 0 := by
    refine ge_of_tendsto hGl ?_
    filter_upwards [eventually_ge_atTop r] with s hs
    exact hmono (mem_Ici.2 hr) (mem_Ici.2 (hr.trans hs)) hs
  have hGr0 : G r = 0 := le_antisymm hGr (hG0 r hr)
  have hEr : E r = 0 := by
    simpa [hG, (Real.exp_pos _).ne'] using hGr0
  have hw0 : w r ^ 2 = 0 := by
    have := hE0 r hr
    rw [hEr] at this
    nlinarith [sq_nonneg (w r)]
  have hw0' : w r = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 hw0
  refine ⟨hw0', ?_⟩
  have : p r ^ 2 = 0 := by simpa [hE, hw0'] using hEr
  exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this

/-- **Backward uniqueness**: a solution vanishing with its derivative at `r₁` vanishes on
`(R₀, r₁]`, by Gronwall's argument for `e^{Lr}(w'² + w²)`. -/
private theorem eq_zero_of_eq_zero_right (hR₀ : 0 ≤ R₀)
    (hw : ∀ r, R₀ < r → HasDerivAt w (p r) r)
    (hp : ∀ r, R₀ < r → HasDerivAt p (-(k ^ 2 - μ / r ^ 2) * w r) r) {r₁ : ℝ}
    (h₁ : w r₁ = 0 ∧ p r₁ = 0) {a : ℝ} (ha : R₀ < a) (har : a ≤ r₁) : w a = 0 := by
  have ha0 : 0 < a := by linarith
  set L := 1 + k ^ 2 + |μ| / a ^ 2 with hL
  set V : ℝ → ℝ := fun r => Real.exp (L * r) * (p r ^ 2 + w r ^ 2) with hV
  have hVd : ∀ r, R₀ < r → HasDerivAt V (Real.exp (L * r) * (L * (p r ^ 2 + w r ^ 2) +
      (2 * p r * (-(k ^ 2 - μ / r ^ 2) * w r) + 2 * w r * p r))) r := fun r hr => by
    have h1 : HasDerivAt (fun r => L * r) L r := by simpa using (hasDerivAt_id r).const_mul L
    convert (h1.exp).mul (((hp r hr).fun_pow 2).add ((hw r hr).fun_pow 2)) using 1
    simp only [Nat.cast_ofNat, Pi.add_apply]
    ring
  have hmono : MonotoneOn V (Icc a r₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a r₁)
      (fun r hr => (hVd r (by linarith [hr.1])).continuousAt.continuousWithinAt)
      (fun r hr => (hVd r ?_).hasDerivWithinAt) fun r hr => ?_
    · rw [interior_Icc] at hr; linarith [hr.1]
    · rw [interior_Icc] at hr
      have hra : a ≤ r := hr.1.le
      have hr0 : 0 < r := by linarith
      refine mul_nonneg (Real.exp_pos _).le ?_
      have hμr : |μ / r ^ 2| ≤ |μ| / a ^ 2 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < r ^ 2)]
        exact div_le_div_of_nonneg_left (abs_nonneg μ) (by positivity) (by nlinarith)
      have hc : |1 - (k ^ 2 - μ / r ^ 2)| ≤ L := by
        have := abs_sub (1 : ℝ) (k ^ 2 - μ / r ^ 2)
        have h2 := abs_sub (k ^ 2) (μ / r ^ 2)
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ k ^ 2)] at h2
        rw [hL]; simp only [abs_one] at this; linarith
      have hpw : |2 * p r * w r| ≤ p r ^ 2 + w r ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p r + w r), sq_nonneg (p r - w r)]
      have e : 2 * p r * (-(k ^ 2 - μ / r ^ 2) * w r) + 2 * w r * p r =
          (1 - (k ^ 2 - μ / r ^ 2)) * (2 * p r * w r) := by ring
      rw [e]
      have h3 : |(1 - (k ^ 2 - μ / r ^ 2)) * (2 * p r * w r)| ≤ L * (p r ^ 2 + w r ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul hc hpw (abs_nonneg _) (by linarith [abs_nonneg (1 - (k ^ 2 - μ / r ^ 2))])
      linarith [neg_abs_le ((1 - (k ^ 2 - μ / r ^ 2)) * (2 * p r * w r))]
  have hVr : V r₁ = 0 := by simp [hV, h₁.1, h₁.2]
  have hVa : V a ≤ 0 := hVr ▸ hmono ⟨le_rfl, har⟩ ⟨har, le_rfl⟩ har
  have hVa' : p a ^ 2 + w a ^ 2 ≤ 0 := by
    have := (mul_nonpos_iff.1 hVa)
    rcases this with h | h
    · exact h.2
    · exact absurd h.1 (not_le.2 (Real.exp_pos _))
  nlinarith [sq_nonneg (p a), sq_nonneg (w a)]

/-- **Decaying solutions of `w'' + (k² − μ/r²) w = 0` vanish**: for real `k ≠ 0`, `μ`, `R₀ ≥ 0`, a
solution on `(R₀, ∞)` with `w(r) → 0` as `r → ∞` is `0` there. -/
theorem eqOn_zero_of_radial_tendsto (hk : k ≠ 0) (hR₀ : 0 ≤ R₀)
    (hw : ∀ r, R₀ < r → HasDerivAt w (p r) r)
    (hp : ∀ r, R₀ < r → HasDerivAt p (-(k ^ 2 - μ / r ^ 2) * w r) r)
    (hlim : Tendsto w atTop (𝓝 0)) : ∀ r, R₀ < r → w r = 0 := by
  obtain ⟨r₁, hr₁, h⟩ := eventually_eq_zero hk hR₀ hw hp hlim
  intro r hr
  rcases le_or_gt r₁ r with h' | h'
  · exact (h r h').1
  · exact eq_zero_of_eq_zero_right hR₀ hw hp (h r₁ le_rfl) hr h'.le

/-- **The radial coefficient of a decaying solution of the Helmholtz equation vanishes**: for real
`k ≠ 0`, `a`, `m`, `R₀ ≥ 0`, a solution `c` of `c'' + (a/r) c' + (k² − m/r²) c = 0` on `(R₀, ∞)` with
`r^a c(r)² → 0` is `0` there. With `w = r^{a/2} c`, `w'' + (k² − μ/r²) w = 0` for
`μ = m + a(a − 2)/4`. -/
theorem eqOn_zero_of_radial_coeff_tendsto {a m : ℝ} (hk : k ≠ 0) (hR₀ : 0 ≤ R₀) {c d : ℝ → ℝ}
    (hc : ∀ r, R₀ < r → HasDerivAt c (d r) r)
    (hd : ∀ r, R₀ < r → HasDerivAt d (-(a / r) * d r - (k ^ 2 - m / r ^ 2) * c r) r)
    (hlim : Tendsto (fun r => r ^ a * c r ^ 2) atTop (𝓝 0)) : ∀ r, R₀ < r → c r = 0 := by
  set w : ℝ → ℝ := fun r => r ^ (a / 2) * c r with hw
  set p : ℝ → ℝ := fun r => r ^ (a / 2) * (d r + a / 2 * c r / r) with hp
  have hpow : ∀ r, 0 < r → HasDerivAt (fun r : ℝ => r ^ (a / 2)) (a / 2 * r ^ (a / 2) / r) r :=
    fun r hr => by
      have := Real.hasDerivAt_rpow_const (p := a / 2) (Or.inl hr.ne')
      rwa [Real.rpow_sub_one hr.ne', ← mul_div_assoc] at this
  have hwd : ∀ r, R₀ < r → HasDerivAt w (p r) r := fun r hr => by
    have hr0 : 0 < r := by linarith
    convert (hpow r hr0).mul (hc r hr) using 1
    simp only [hp]
    field_simp
    ring
  have hpd : ∀ r, R₀ < r → HasDerivAt p (-(k ^ 2 - (m + a * (a - 2) / 4) / r ^ 2) * w r) r :=
    fun r hr => by
      have hr0 : 0 < r := by linarith
      have h1 : HasDerivAt (fun r => d r + a / 2 * c r / r)
          ((-(a / r) * d r - (k ^ 2 - m / r ^ 2) * c r) + a / 2 * ((d r * r - c r * 1) / r ^ 2)) r := by
        have := (hd r hr).add (((hc r hr).div (hasDerivAt_id' r) hr0.ne').const_mul (a / 2))
        convert this using 2
        simp only [Pi.add_apply, Pi.div_apply]; ring
      convert (hpow r hr0).mul h1 using 1
      simp only [hw]
      field_simp
      ring
  have hwl : Tendsto w atTop (𝓝 0) := by
    have h2 : Tendsto (fun r => w r ^ 2) atTop (𝓝 0) := by
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      simp only [hw, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      norm_num
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h3
    exact (tendsto_zero_iff_abs_tendsto_zero w).2 h3
  intro r hr
  have h := eqOn_zero_of_radial_tendsto hk hR₀ hwd hpd hwl r hr
  have hr0 : 0 < r := by linarith
  simpa [hw, (Real.rpow_pos_of_pos hr0 _).ne'] using h

end ClassicalAnalysis
