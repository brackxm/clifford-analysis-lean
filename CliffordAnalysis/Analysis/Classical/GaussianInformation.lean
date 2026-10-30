/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.GaussianLogSobolev
public import CliffordAnalysis.Analysis.Classical.ClassicalLaws


/-!
# Information inequalities on the line

Inequalities between the variance, the Fisher information `I(p) = ∫ p′²/p`, the differential entropy
`−∫ p log p` and the relative entropy `∫ p log (p/q)` of probability densities on `ℝ`, the Gaussian
densities being the extremal ones:

* `integral_fisher_quadratic`, `one_le_variance_mul_fisher`,
  `eq_gaussian_density_of_variance_mul_fisher_eq_one` — **the Cramér–Rao inequality**
  `Var(p) I(p) ≥ 1` for a positive differentiable density `p` with Fisher information
  `I(p) = ∫ p′²/p`, by Stein-type integration by parts `∫ (x − m) p′ = −1`, with **equality only for
  the Gaussian densities** (for continuous `p′`).
* `mul_log_sub_add_one_pos`, `integral_mul_log_div_nonneg` — **Gibbs' inequality** `∫ p log (p/q) ≥ 0`,
  with equality only for `p = q` almost everywhere;
* `integral_mul_log_gaussianPDFReal`, `neg_integral_mul_log_le` — **the Gaussian maximizes the
  differential entropy**: `−∫ p log p ≤ ½ log (2π e Var(p))`, with equality only for the density of
  `N(m, Var(p))`.
* `three_mul_sq_le_mul_log`, `sq_integral_abs_sub_le_two_mul_kl` — **Pinsker's inequality**
  `(∫ |p − q|)² ≤ 2 ∫ p log (p/q)` for positive probability densities.
* `log_gaussianPDFReal`, `integral_sub_sq_gaussianReal`, `integral_gaussianPDFReal_mul_log_div`,
  `integrable_gaussianPDFReal_mul'`, `integral_abs_gaussianPDFReal_sub_le` — **the relative entropy of
  two Gaussians** `½ (v₁/v₂ + (m₁ − m₂)²/v₂ − 1 + log (v₂/v₁))`, and so by Pinsker
  `∫ |q₁ − q₂| ≤ |m₁ − m₂|/√v` for equal variances.
* `neg_integral_gaussianPDFReal_mul_log`, `integral_deriv_gaussianPDFReal_sq_div` — the Gaussian
  attains both bounds: entropy `½ log (2π e v)` and Fisher information `1/v`.
* `sq_integral_abs_sub_one_le`, `integral_abs_mehlerRep_sub_one_le` — Pinsker relative to `γ`, and so
  **exponential convergence to equilibrium in total variation**:
  `∫ |Pₜ f − 1| dγ ≤ e^{−t} √(2 ∫ f log f dγ)` for densities `f` with respect to `γ`.
* `map_add_gaussianReal_eq_withDensity`, `integral_comp_add_gaussianReal` — **the Cameron–Martin
  formula**: the translate of `γ` by `h` has density `e^{hx − h²/2}` with respect to `γ`, so
  `∫ f(x + h) dγ = ∫ e^{hx − h²/2} f dγ`, and `γ` is quasi-invariant under translations
  (`map_add_gaussianReal_absolutelyContinuous`);
* `exp_mul_measureReal_le_measureReal_preimage_add` — **the Gaussian shift inequality**
  `γ(A − h) ≥ e^{−h²/2} γ(A)` for symmetric `A`.
* `integral_laplacePDF`, `neg_integral_mul_log_le_laplace` — **the Laplace law maximizes the
  differential entropy at given mean absolute value**: `−∫ p log p ≤ 1 + log (2 ∫ |x| p)`, with
  equality only for the Laplace density `e^{−|x|/b}/(2b)`, `b = ∫ |x| p`.

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace CliffordAnalysis

local notation "γ" => gaussianReal 0 1

/-- The quadratic form behind the Cramér–Rao inequality: for all `t`,
`∫ p ((x − m) + t p′/p)² = Var(p) − 2t + t² I(p)`, `m = ∫ x p`, the integrand being integrable. -/
theorem integral_fisher_quadratic {p p' : ℝ → ℝ} (hd : ∀ x, HasDerivAt p (p' x) x)
    (hpos : ∀ x, 0 < p x) (hp : Integrable p) (hp1 : ∫ x, p x = 1)
    (h2 : Integrable (fun x => x ^ 2 * p x)) (hI : Integrable (fun x => p' x ^ 2 / p x))
    (t : ℝ) :
    Integrable (fun x => p x * ((x - ∫ y, y * p y) + t * (p' x / p x)) ^ 2) ∧
      ∫ x, p x * ((x - ∫ y, y * p y) + t * (p' x / p x)) ^ 2 =
        ((∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2) - 2 * t + t ^ 2 * ∫ x, p' x ^ 2 / p x := by
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hm' : Measurable p' := (funext fun x => (hd x).deriv.symm : p' = deriv p) ▸ measurable_deriv p
  -- integrability of `x p`, `p′`, `x p′`
  have h1 : Integrable (fun x => x * p x) := by
    refine (hp.add h2).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos x)]
    show |x| * p x ≤ p x + x ^ 2 * p x
    have hx := hpos x
    have hb : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    nlinarith
  have hp' : Integrable p' := by
    refine ((hp.add hI).div_const 2).mono' hm'.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    have hx := hpos x
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : |p' x| * 2 * p x ≤ (p x + p' x ^ 2 / p x) * p x := by
      rw [add_mul, div_mul_cancel₀ _ hx.ne']
      nlinarith [sq_nonneg (|p' x| - p x), sq_abs (p' x)]
    exact le_of_mul_le_mul_right this hx
  have hxp' : Integrable (fun x => x * p' x) := by
    refine ((h2.add hI).div_const 2).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    have hx := hpos x
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : |x * p' x| * 2 * p x ≤ (x ^ 2 * p x + p' x ^ 2 / p x) * p x := by
      rw [add_mul, div_mul_cancel₀ _ hx.ne', abs_mul]
      have h0 := sq_nonneg (|x| * p x - |p' x|)
      have e1 : |x| ^ 2 = x ^ 2 := sq_abs x
      have e2 : |p' x| ^ 2 = p' x ^ 2 := sq_abs _
      have e3 : (|x| * p x - |p' x|) ^ 2 =
          x ^ 2 * p x * p x - 2 * (|x| * |p' x| * p x) + p' x ^ 2 := by
        rw [sub_sq, mul_pow, e1, e2]; ring
      linarith
    exact le_of_mul_le_mul_right this hx
  -- `∫ p′ = 0` and `∫ x p′ = −1`
  have hB0 : ∫ x, p' x = 0 := by
    have k1 : Integrable ((fun _ : ℝ => (1 : ℝ)) * p') := by convert hp' using 1; funext x; simp
    have k2 : Integrable ((fun _ : ℝ => (0 : ℝ)) * p) := by
      convert (integrable_zero ℝ ℝ volume) using 1; funext x; simp
    have k3 : Integrable ((fun _ : ℝ => (1 : ℝ)) * p) := by convert hp using 1; funext x; simp
    have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun _ => (1 : ℝ)) (u' := fun _ => 0)
      (v := p) (v' := p') (fun x _ => hasDerivAt_const x 1) (fun x _ => hd x) k1 k2 k3
    simpa using this
  have hB1 : ∫ x, x * p' x = -1 := by
    have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun x => x) (u' := fun _ => 1)
      (v := p) (v' := p') (fun x _ => hasDerivAt_id x) (fun x _ => hd x)
      hxp' (by convert hp using 1; funext x; simp : Integrable ((fun _ : ℝ => (1 : ℝ)) * p)) h1
    simpa [hp1] using this
  set m := ∫ x, x * p x
  set A := (∫ x, x ^ 2 * p x) - m ^ 2
  set C := ∫ x, p' x ^ 2 / p x
  -- the quadratic form `0 ≤ ∫ p ((x − m) + t p′/p)² = A − 2t + t² C`
  have hA : ∫ x, (x - m) ^ 2 * p x = A := by
    have e : ∀ x, (x - m) ^ 2 * p x = x ^ 2 * p x - 2 * m * (x * p x) + m ^ 2 * p x := fun x => by
      ring
    simp_rw [e]
    have j1 : Integrable (fun x => 2 * m * (x * p x)) := h1.const_mul _
    have j2 : Integrable (fun x => x ^ 2 * p x - 2 * m * (x * p x)) := h2.sub j1
    have j3 : Integrable (fun x => m ^ 2 * p x) := hp.const_mul _
    rw [integral_add j2 j3, integral_sub h2 j1, integral_const_mul, integral_const_mul, hp1]
    simp only [A, m]; ring
  have e : ∀ x, p x * ((x - m) + t * (p' x / p x)) ^ 2 =
      (x - m) ^ 2 * p x + 2 * t * ((x - m) * p' x) + t ^ 2 * (p' x ^ 2 / p x) := fun x => by
    have hx := hpos x
    field_simp; ring
  simp_rw [e]
  have i1 : Integrable (fun x => (x - m) ^ 2 * p x) := by
    have e : (fun x => (x - m) ^ 2 * p x) = fun x =>
        x ^ 2 * p x - 2 * m * (x * p x) + m ^ 2 * p x := funext fun x => by ring
    rw [e]
    have j1 : Integrable (fun x => 2 * m * (x * p x)) := h1.const_mul _
    have j2 : Integrable (fun x => x ^ 2 * p x - 2 * m * (x * p x)) := h2.sub j1
    exact j2.add (hp.const_mul _)
  have i2 : Integrable (fun x => 2 * t * ((x - m) * p' x)) := by
    have e : (fun x => 2 * t * ((x - m) * p' x)) = fun x =>
        2 * t * (x * p' x) - 2 * t * m * p' x := funext fun x => by ring
    rw [e]
    have j1 : Integrable (fun x => 2 * t * (x * p' x)) := hxp'.const_mul _
    have j2 : Integrable (fun x => 2 * t * m * p' x) := hp'.const_mul _
    exact j1.sub j2
  have i12 : Integrable (fun x => (x - m) ^ 2 * p x + 2 * t * ((x - m) * p' x)) := i1.add i2
  have i3 : Integrable (fun x => t ^ 2 * (p' x ^ 2 / p x)) := hI.const_mul _
  have hxm : ∫ x, (x - m) * p' x = -1 := by
    have e : (fun x => (x - m) * p' x) = fun x => x * p' x - m * p' x := funext fun x => by ring
    have j : Integrable (fun x => m * p' x) := hp'.const_mul _
    rw [e, integral_sub hxp' j, integral_const_mul, hB0, hB1]; ring
  refine ⟨i12.add i3, ?_⟩
  rw [integral_add i12 i3, integral_add i1 i2, hA, integral_const_mul, integral_const_mul, hxm]
  ring

/-- **The Cramér–Rao inequality for location** (Stam): a positive differentiable probability density
`p` on `ℝ` with finite variance and finite Fisher information `I(p) = ∫ p′²/p` has
`Var(p) · I(p) ≥ 1`: integration by parts gives `∫ (x − m) p′ = −1`, and Cauchy–Schwarz. -/
theorem one_le_variance_mul_fisher {p p' : ℝ → ℝ} (hd : ∀ x, HasDerivAt p (p' x) x)
    (hpos : ∀ x, 0 < p x) (hp : Integrable p) (hp1 : ∫ x, p x = 1)
    (h2 : Integrable (fun x => x ^ 2 * p x)) (hI : Integrable (fun x => p' x ^ 2 / p x)) :
    1 ≤ ((∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2) * ∫ x, p' x ^ 2 / p x := by
  set A := (∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2
  set C := ∫ x, p' x ^ 2 / p x
  have hq : ∀ t : ℝ, 0 ≤ A - 2 * t + t ^ 2 * C := fun t => by
    rw [← (integral_fisher_quadratic hd hpos hp hp1 h2 hI t).2]
    exact integral_nonneg fun x => mul_nonneg (hpos x).le (sq_nonneg _)
  have hC0 : 0 ≤ C := integral_nonneg fun x => div_nonneg (sq_nonneg _) (hpos x).le
  have hA0 : 0 ≤ A := by
    have := hq 0; simpa using this
  have hC : 0 < C := by
    rcases hC0.lt_or_eq with h | h
    · exact h
    · have := hq (A + 1)
      rw [← h, mul_zero, add_zero] at this
      linarith
  have := hq (1 / C)
  rw [show A - 2 * (1 / C) + (1 / C) ^ 2 * C = A - 1 / C by field_simp; ring] at this
  rw [sub_nonneg, div_le_iff₀ hC] at this
  exact this

/-- **The equality case of the Cramér–Rao inequality**: if `Var(p) · I(p) = 1` and `p′` is
continuous, then `p` is the density of `N(m, V)`, `m = ∫ x p`, `V = Var(p)`:
`p(x) = (2π V)^{−1/2} e^{−(x − m)²/(2V)}`. The quadratic form vanishes at `t = 1/I(p)`, so
`p′ = −I(p) (x − m) p` everywhere. -/
theorem eq_gaussian_density_of_variance_mul_fisher_eq_one {p p' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt p (p' x) x) (hc' : Continuous p') (hpos : ∀ x, 0 < p x)
    (hp : Integrable p) (hp1 : ∫ x, p x = 1) (h2 : Integrable (fun x => x ^ 2 * p x))
    (hI : Integrable (fun x => p' x ^ 2 / p x))
    (heq : ((∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2) * ∫ x, p' x ^ 2 / p x = 1) (x : ℝ) :
    p x = (√(2 * π * ((∫ y, y ^ 2 * p y) - (∫ y, y * p y) ^ 2)))⁻¹ *
      rexp (-(x - ∫ y, y * p y) ^ 2 / (2 * ((∫ y, y ^ 2 * p y) - (∫ y, y * p y) ^ 2))) := by
  have hpc : Continuous p := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hq := integral_fisher_quadratic hd hpos hp hp1 h2 hI
  have hC0 : 0 ≤ ∫ x, p' x ^ 2 / p x := integral_nonneg fun x => div_nonneg (sq_nonneg _) (hpos x).le
  obtain ⟨m, hm⟩ : ∃ m, ∫ y, y * p y = m := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, ∫ y, y ^ 2 * p y = M := ⟨_, rfl⟩
  obtain ⟨C, hCd⟩ : ∃ C, ∫ x, p' x ^ 2 / p x = C := ⟨_, rfl⟩
  simp only [hm, hM, hCd] at hq hC0 heq ⊢
  have hC : 0 < C := by
    rcases hC0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at heq; exact absurd heq zero_ne_one
  have hAC : M - m ^ 2 = 1 / C := by field_simp; linarith
  have hq1 := hq (1 / C)
  -- the integrand vanishes identically
  have hzero : ∫ x, p x * ((x - m) + 1 / C * (p' x / p x)) ^ 2 = 0 := by
    rw [hq1.2, hAC]; field_simp; ring
  have hcont : Continuous fun x => p x * ((x - m) + 1 / C * (p' x / p x)) ^ 2 := by
    have : Continuous fun x => p' x / p x := hc'.div hpc fun x => (hpos x).ne'
    fun_prop
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (hpos x).le (sq_nonneg _)) hq1.1).1 hzero
  have h0 := (Continuous.ae_eq_iff_eq volume hcont continuous_const).1 hae
  have hode : ∀ x, p' x = -C * (x - m) * p x := fun x => by
    have h := congrFun h0 x
    rcases mul_eq_zero.1 h with h1 | h1
    · exact absurd h1 (hpos x).ne'
    · have h2' := pow_eq_zero_iff (two_ne_zero) |>.1 h1
      have hx := hpos x
      have : p' x = -C * (x - m) * p x := by
        field_simp at h2'
        linarith
      exact this
  -- `p(x) e^{C (x − m)²/2}` is constant
  have hE : ∀ x, HasDerivAt (fun x => rexp (C * (x - m) ^ 2 / 2))
      (rexp (C * (x - m) ^ 2 / 2) * (C * (x - m))) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => C * (x - m) ^ 2 / 2) (C * (x - m)) x := by
      have := ((((hasDerivAt_id x).sub_const m).pow 2).const_mul C).div_const 2
      convert this using 1
      · funext y; simp only [Pi.pow_apply, id]
      · simp only [id]; ring
    exact h1.exp
  have hg : ∀ x, HasDerivAt (fun x => p x * rexp (C * (x - m) ^ 2 / 2)) 0 x := fun x => by
    have := (hd x).mul (hE x)
    rw [hode] at this
    convert this using 1; ring
  have hgc : ∀ x, p x * rexp (C * (x - m) ^ 2 / 2) = p m * rexp (C * (m - m) ^ 2 / 2) := fun x =>
    is_const_of_deriv_eq_zero (fun y => (hg y).differentiableAt) (fun y => (hg y).deriv) x m
  have hpx : ∀ x, p x = p m * rexp (-(C * (x - m) ^ 2 / 2)) := fun x => by
    have := hgc x
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, Real.exp_zero, mul_one] at this
    rw [Real.exp_neg, ← this, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  -- the normalization fixes `p m`
  have hA0 : 0 < M - m ^ 2 := by rw [hAC]; positivity
  have hv0 : (⟨M - m ^ 2, hA0.le⟩ : NNReal) ≠ 0 := fun h => by
    have : M - m ^ 2 = 0 := congrArg NNReal.toReal h
    linarith
  have hexp : ∀ x, -(x - m) ^ 2 / (2 * (M - m ^ 2)) = -(C * (x - m) ^ 2 / 2) := fun x => by
    rw [hAC]; field_simp
  have hG : ∀ x, gaussianPDFReal m ⟨M - m ^ 2, hA0.le⟩ x =
      (√(2 * π * (M - m ^ 2)))⁻¹ * rexp (-(C * (x - m) ^ 2 / 2)) := fun x => by
    show (√(2 * π * ((⟨M - m ^ 2, hA0.le⟩ : NNReal) : ℝ)))⁻¹ *
      rexp (-(x - m) ^ 2 / (2 * ((⟨M - m ^ 2, hA0.le⟩ : NNReal) : ℝ))) = _
    rw [hexp]
  have hG1 := integral_gaussianPDFReal_eq_one m hv0
  simp_rw [hG] at hG1
  have hp1' : ∫ x, p m * rexp (-(C * (x - m) ^ 2 / 2)) = 1 := by
    rw [← hp1]; exact integral_congr_ae (ae_of_all _ fun x => (hpx x).symm)
  rw [integral_const_mul] at hG1 hp1'
  have hne : ∫ x, rexp (-(C * (x - m) ^ 2 / 2)) ≠ 0 := fun h => by
    rw [h, mul_zero] at hp1'; exact zero_ne_one hp1'
  have hK : p m = (√(2 * π * (M - m ^ 2)))⁻¹ := mul_right_cancel₀ hne (hp1'.trans hG1.symm)
  rw [hpx x, hK, hexp]

/-- The scalar inequality behind Pinsker's inequality: `3(u − 1)² ≤ 2(u + 2)(u log u − u + 1)` for
`u > 0`; `h(u) = (u log u − u + 1) − 3(u − 1)²/(2(u + 2))` has `h(1) = h′(1) = 0` and
`h″(u) = 1/u − 27/(u + 2)³ ≥ 0`. -/
theorem three_mul_sq_le_mul_log {u : ℝ} (hu : 0 < u) :
    3 * (u - 1) ^ 2 ≤ 2 * (u + 2) * (u * Real.log u - u + 1) := by
  -- `h′(s) = log s − 3(s − 1)(s + 5)/(2(s + 2)²)`, increasing on `(0, ∞)`
  set d : ℝ → ℝ := fun s => Real.log s - 3 * (s - 1) * (s + 5) / (2 * (s + 2) ^ 2)
  set h : ℝ → ℝ := fun s => (s * Real.log s - s + 1) - 3 * (s - 1) ^ 2 / (2 * (s + 2))
  have hh : ∀ s, 0 < s → HasDerivAt h (d s) s := fun s hs => by
    have h1 : HasDerivAt (fun s => s * Real.log s - s + 1) (Real.log s) s := by
      have := (((hasDerivAt_id' s).mul (Real.hasDerivAt_log hs.ne')).sub (hasDerivAt_id' s)).add_const 1
      exact this.congr_deriv (by field_simp; ring)
    have h2 : HasDerivAt (fun s => 3 * (s - 1) ^ 2 / (2 * (s + 2)))
        (3 * (s - 1) * (s + 5) / (2 * (s + 2) ^ 2)) s := by
      have hn : HasDerivAt (fun s => 3 * (s - 1) ^ 2) (3 * (2 * (s - 1))) s := by
        have := (((hasDerivAt_id' s).sub_const 1).pow 2).const_mul 3
        exact this.congr_deriv (by norm_num)
      have hd : HasDerivAt (fun s => 2 * (s + 2)) 2 s := by
        simpa using ((hasDerivAt_id' s).add_const 2).const_mul 2
      have hne : 2 * (s + 2) ≠ 0 := by positivity
      convert hn.div hd hne using 1
      field_simp; ring
    exact h1.sub h2
  have hd : ∀ s, 0 < s → HasDerivAt d (1 / s - 27 / (s + 2) ^ 3) s := fun s hs => by
    have hn : HasDerivAt (fun s => 3 * (s - 1) * (s + 5)) (3 * (s + 5) + 3 * (s - 1)) s := by
      have := (((hasDerivAt_id' s).sub_const 1).const_mul 3).mul ((hasDerivAt_id' s).add_const 5)
      exact this.congr_deriv (by ring)
    have hq : HasDerivAt (fun s => 2 * (s + 2) ^ 2) (2 * (2 * (s + 2))) s := by
      have := (((hasDerivAt_id' s).add_const 2).pow 2).const_mul 2
      exact this.congr_deriv (by norm_num)
    have hne : 2 * (s + 2) ^ 2 ≠ 0 := by positivity
    have := (Real.hasDerivAt_log hs.ne').sub (hn.div hq hne)
    refine this.congr_deriv ?_
    field_simp
    ring
  have hdmono : MonotoneOn d (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (by rwa [interior_Ioi] at hs)).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    rw [interior_Ioi] at hs
    have hs' : 0 < s := hs
    rw [(hd s hs').deriv, sub_nonneg, div_le_div_iff₀ (by positivity) hs']
    nlinarith [sq_nonneg (s - 1), mul_nonneg (sq_nonneg (s - 1)) (by linarith : (0 : ℝ) ≤ s + 8)]
  have hd1 : d 1 = 0 := by simp [d]
  have hh1 : h 1 = 0 := by simp [h]
  have hcont : ContinuousOn h (Ioi 0) := fun s hs => (hh s hs).continuousAt.continuousWithinAt
  have hpos : 0 ≤ h u := by
    rcases le_total u 1 with hu1 | hu1
    · -- `h` decreases on `(0, 1]`
      have hanti : AntitoneOn h (Ioc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) (hcont.mono Ioc_subset_Ioi_self)
          (fun s hs => (hh s (by
            rw [interior_Ioc] at hs; exact hs.1)).differentiableAt.differentiableWithinAt)
          fun s hs => ?_
        rw [interior_Ioc] at hs
        rw [(hh s hs.1).deriv, ← hd1]
        exact hdmono hs.1 (by norm_num : (0 : ℝ) < 1) hs.2.le
      rw [← hh1]
      exact hanti ⟨hu, hu1⟩ ⟨one_pos, le_rfl⟩ hu1
    · -- `h` increases on `[1, ∞)`
      have hmono : MonotoneOn h (Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (hcont.mono fun s (hs : 1 ≤ s) => (by linarith : (0 : ℝ) < s))
          (fun s hs => (hh s (by
            rw [interior_Ici] at hs; exact lt_trans one_pos hs)).differentiableAt.differentiableWithinAt)
          fun s hs => ?_
        rw [interior_Ici] at hs
        have hs0 : 0 < s := lt_trans one_pos hs
        rw [(hh s hs0).deriv, ← hd1]
        exact hdmono (by norm_num : (0 : ℝ) < 1) hs0 hs.le
      rw [← hh1]
      exact hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hu1) hu1
  simp only [h] at hpos
  have h2 : 0 < 2 * (u + 2) := by positivity
  have := mul_le_mul_of_nonneg_left hpos h2.le
  rw [mul_sub, mul_div_cancel₀ _ h2.ne'] at this
  linarith

/-- **Pinsker's inequality**: for positive probability densities `p`, `q` on `ℝ`,
`(∫ |p − q|)² ≤ 2 ∫ p log (p/q)`; pointwise `3(p − q)² ≤ 2(p + 2q)(p log (p/q) − p + q)`, and
Cauchy–Schwarz with the weight `p + 2q` of total mass `3`. -/
theorem sq_integral_abs_sub_le_two_mul_kl {p q : ℝ → ℝ} (hp0 : ∀ x, 0 < p x) (hq0 : ∀ x, 0 < q x)
    (hp : Integrable p) (hq : Integrable q) (hp1 : ∫ x, p x = 1) (hq1 : ∫ x, q x = 1)
    (hkl : Integrable (fun x => p x * Real.log (p x / q x))) :
    (∫ x, |p x - q x|) ^ 2 ≤ 2 * ∫ x, p x * Real.log (p x / q x) := by
  have hw : ∀ x, 0 < p x + 2 * q x := fun x => by linarith [hp0 x, hq0 x]
  have hwi : Integrable (fun x => p x + 2 * q x) := hp.add (hq.const_mul 2)
  have hw3 : ∫ x, (p x + 2 * q x) = 3 := by
    rw [integral_add hp (hq.const_mul 2), integral_const_mul, hp1, hq1]; norm_num
  have hab : Integrable (fun x => |p x - q x|) := (hp.sub hq).abs
  -- `(p − q)²/w ≤ |p − q|`
  have hAi : Integrable (fun x => (p x - q x) ^ 2 / (p x + 2 * q x)) := by
    refine hab.mono' ((((hp.aestronglyMeasurable.aemeasurable.sub
      hq.aestronglyMeasurable.aemeasurable).pow_const 2).div
      hwi.aestronglyMeasurable.aemeasurable).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hw x), div_le_iff₀ (hw x), abs_pow, sq]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith [hp0 x, hq0 x]
  -- the pointwise inequality
  have hpt : ∀ x, 3 / 2 * ((p x - q x) ^ 2 / (p x + 2 * q x)) ≤
      p x * Real.log (p x / q x) - p x + q x := fun x => by
    have hx := hq0 x
    have h := three_mul_sq_le_mul_log (div_pos (hp0 x) hx)
    have e1 : (p x / q x - 1) ^ 2 * q x ^ 2 = (p x - q x) ^ 2 := by field_simp
    have e2 : (p x / q x + 2) * (p x / q x * Real.log (p x / q x) - p x / q x + 1) * q x ^ 2 =
        (p x + 2 * q x) * (p x * Real.log (p x / q x) - p x + q x) := by field_simp
    have h' : 3 * (p x - q x) ^ 2 ≤
        2 * ((p x + 2 * q x) * (p x * Real.log (p x / q x) - p x + q x)) := by
      have := mul_le_mul_of_nonneg_right h (sq_nonneg (q x))
      calc 3 * (p x - q x) ^ 2 = 3 * (p x / q x - 1) ^ 2 * q x ^ 2 := by rw [mul_assoc, e1]
        _ ≤ 2 * (p x / q x + 2) * (p x / q x * Real.log (p x / q x) - p x / q x + 1) * q x ^ 2 :=
          this
        _ = _ := by rw [← e2]; ring
    have hw2 : 0 < 2 * (p x + 2 * q x) := by linarith [hw x]
    rw [show 3 / 2 * ((p x - q x) ^ 2 / (p x + 2 * q x)) =
      3 * (p x - q x) ^ 2 / (2 * (p x + 2 * q x)) by field_simp, div_le_iff₀ hw2]
    linarith
  -- `(3/2) A ≤ KL`
  have hk2 : Integrable (fun x => p x * Real.log (p x / q x) - p x + q x) := (hkl.sub hp).add hq
  have hA := integral_mono (hAi.const_mul (3 / 2)) hk2 hpt
  have k1 : Integrable (fun x => p x * Real.log (p x / q x) - p x) := hkl.sub hp
  rw [integral_const_mul, integral_add k1 hq, integral_sub hkl hp, hp1, hq1,
    sub_add_cancel] at hA
  -- `B² ≤ 3 A` by the quadratic form `∫ (|p − q| − t w)²/w ≥ 0`
  have hquad : ∀ t : ℝ, 0 ≤ (∫ x, (p x - q x) ^ 2 / (p x + 2 * q x)) - 2 * t * (∫ x, |p x - q x|) +
      3 * t ^ 2 := fun t => by
    have hnn : 0 ≤ ∫ x, (|p x - q x| - t * (p x + 2 * q x)) ^ 2 / (p x + 2 * q x) :=
      integral_nonneg fun x => div_nonneg (sq_nonneg _) (hw x).le
    have e : ∀ x, (|p x - q x| - t * (p x + 2 * q x)) ^ 2 / (p x + 2 * q x) =
        (p x - q x) ^ 2 / (p x + 2 * q x) - 2 * t * |p x - q x| + t ^ 2 * (p x + 2 * q x) :=
      fun x => by
      have hne := (hw x).ne'
      rw [div_eq_iff hne, sub_sq, sq_abs, add_mul, sub_mul, div_mul_cancel₀ _ hne]; ring
    simp_rw [e] at hnn
    have i1 : Integrable (fun x => (p x - q x) ^ 2 / (p x + 2 * q x) - 2 * t * |p x - q x|) :=
      hAi.sub (hab.const_mul _)
    have i2 : Integrable (fun x => t ^ 2 * (p x + 2 * q x)) := hwi.const_mul _
    rw [integral_add i1 i2, integral_sub hAi (hab.const_mul _), integral_const_mul,
      integral_const_mul, hw3] at hnn
    linarith
  have hB := hquad ((∫ x, |p x - q x|) / 3)
  nlinarith

/-- `u log u − u + 1 > 0` for `u > 0`, `u ≠ 1`. -/
theorem mul_log_sub_add_one_pos {u : ℝ} (hu : 0 < u) (hu1 : u ≠ 1) : 0 < u * Real.log u - u + 1 := by
  have h := three_mul_sq_le_mul_log hu
  have h1 : 0 < 3 * (u - 1) ^ 2 := by
    have : 0 < (u - 1) ^ 2 := by positivity
    linarith
  by_contra hle
  have hle : u * Real.log u - u + 1 ≤ 0 := not_lt.1 hle
  have : 2 * (u + 2) * (u * Real.log u - u + 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
  linarith

/-- **Gibbs' inequality**: `∫ p log (p/q) ≥ 0` for positive probability densities, with equality only
if `p = q` almost everywhere; the integrand plus `q − p` is `q φ(p/q)`, `φ(u) = u log u − u + 1 ≥ 0`,
vanishing only at `u = 1`. -/
theorem integral_mul_log_div_nonneg {p q : ℝ → ℝ} (hp0 : ∀ x, 0 < p x) (hq0 : ∀ x, 0 < q x)
    (hp : Integrable p) (hq : Integrable q) (hp1 : ∫ x, p x = 1) (hq1 : ∫ x, q x = 1)
    (hkl : Integrable (fun x => p x * Real.log (p x / q x))) :
    0 ≤ ∫ x, p x * Real.log (p x / q x) ∧
      (∫ x, p x * Real.log (p x / q x) = 0 → p =ᵐ[volume] q) := by
  set g : ℝ → ℝ := fun x => p x * Real.log (p x / q x) - p x + q x
  have hg : ∀ x, g x = q x * (p x / q x * Real.log (p x / q x) - p x / q x + 1) := fun x => by
    have := (hq0 x).ne'
    simp only [g]; field_simp
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    rw [hg]
    refine mul_nonneg (hq0 x).le ?_
    rcases eq_or_ne (p x / q x) 1 with h | h
    · rw [h]; simp
    · exact (mul_log_sub_add_one_pos (div_pos (hp0 x) (hq0 x)) h).le
  have k1 : Integrable (fun x => p x * Real.log (p x / q x) - p x) := hkl.sub hp
  have hgi : Integrable g := k1.add hq
  have hint : ∫ x, g x = ∫ x, p x * Real.log (p x / q x) := by
    simp only [g]
    rw [integral_add k1 hq, integral_sub hkl hp, hp1, hq1]; ring
  refine ⟨hint ▸ integral_nonneg hg0, fun h0 => ?_⟩
  rw [← hint] at h0
  have hae := (integral_eq_zero_iff_of_nonneg hg0 hgi).1 h0
  filter_upwards [hae] with x hx
  rw [hg] at hx
  rcases mul_eq_zero.1 hx with h | h
  · exact absurd h (hq0 x).ne'
  · by_contra hne
    have h1 : p x / q x ≠ 1 := fun h' => hne (by
      have := (hq0 x).ne'; field_simp at h'; linarith)
    exact (mul_log_sub_add_one_pos (div_pos (hp0 x) (hq0 x)) h1).ne' h

/-- The cross entropy of a density against the Gaussian of the same mean `m` and variance `V`:
`V > 0`, and `∫ p log q = −½ log (2π V) − ½` for `q` the density of `N(m, V)`. -/
theorem integral_mul_log_gaussianPDFReal {p : ℝ → ℝ} (hpos : ∀ x, 0 < p x) (hp : Integrable p)
    (hp1 : ∫ x, p x = 1) (h2 : Integrable (fun x => x ^ 2 * p x)) :
    ∃ hV : 0 < (∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2,
      Integrable (fun x => p x * Real.log
        (gaussianPDFReal (∫ x, x * p x) ⟨_, hV.le⟩ x)) ∧
      ∫ x, p x * Real.log (gaussianPDFReal (∫ x, x * p x) ⟨_, hV.le⟩ x) =
        -(1 / 2 * Real.log (2 * π * ((∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2))) - 1 / 2 := by
  have h1 : Integrable (fun x => x * p x) := by
    refine (hp.add h2).mono' (continuous_id.aestronglyMeasurable.mul hp.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos x)]
    show |x| * p x ≤ p x + x ^ 2 * p x
    have hx := hpos x
    have hb : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    nlinarith
  obtain ⟨m, hm⟩ : ∃ m, ∫ x, x * p x = m := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, ∫ x, x ^ 2 * p x = M := ⟨_, rfl⟩
  rw [hm, hM]
  -- `∫ (x − m)² p = M − m²`
  have hfi : Integrable (fun x => (x - m) ^ 2 * p x) := by
    have e : (fun x => (x - m) ^ 2 * p x) = fun x =>
        x ^ 2 * p x - 2 * m * (x * p x) + m ^ 2 * p x := funext fun x => by ring
    rw [e]
    have j1 : Integrable (fun x => 2 * m * (x * p x)) := h1.const_mul _
    have j2 : Integrable (fun x => x ^ 2 * p x - 2 * m * (x * p x)) := h2.sub j1
    exact j2.add (hp.const_mul _)
  have hvar : ∫ x, (x - m) ^ 2 * p x = M - m ^ 2 := by
    have e : ∀ x, (x - m) ^ 2 * p x = x ^ 2 * p x - 2 * m * (x * p x) + m ^ 2 * p x := fun x => by
      ring
    simp_rw [e]
    have j1 : Integrable (fun x => 2 * m * (x * p x)) := h1.const_mul _
    have j2 : Integrable (fun x => x ^ 2 * p x - 2 * m * (x * p x)) := h2.sub j1
    have j3 : Integrable (fun x => m ^ 2 * p x) := hp.const_mul _
    rw [integral_add j2 j3, integral_sub h2 j1, integral_const_mul, integral_const_mul, hp1, hm, hM]
    ring
  -- `V > 0`
  have hV : 0 < M - m ^ 2 := by
    rw [← hvar]
    refine (integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (sq_nonneg _) (hpos x).le)
      hfi).2 ?_
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi m) fun x (hx : m < x) => ?_)
    · simp
    · exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 hx.ne')) (hpos x).ne'
  set V := M - m ^ 2
  set v : NNReal := ⟨V, hV.le⟩
  have hv0 : v ≠ 0 := fun h => by
    have : V = 0 := congrArg NNReal.toReal h
    linarith
  set q := gaussianPDFReal m v
  have hq : ∀ x, 0 < q x := fun x => gaussianPDFReal_pos m v x hv0
  have hlogq : ∀ x, Real.log (q x) = -(1 / 2 * Real.log (2 * π * V)) - (x - m) ^ 2 / (2 * V) :=
    fun x => by
    have h2V : 0 < 2 * π * V := mul_pos (by positivity) hV
    simp only [q, gaussianPDFReal]
    rw [show ((v : NNReal) : ℝ) = V from rfl,Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 h2V).ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_exp, Real.log_sqrt h2V.le]
    ring
  have hplq : Integrable (fun x => p x * Real.log (q x)) := by
    simp_rw [hlogq]
    have e : (fun x => p x * (-(1 / 2 * Real.log (2 * π * V)) - (x - m) ^ 2 / (2 * V))) =
        fun x => -(1 / 2 * Real.log (2 * π * V)) * p x - (1 / (2 * V)) * ((x - m) ^ 2 * p x) :=
      funext fun x => by ring
    rw [e]
    exact (hp.const_mul _).sub (hfi.const_mul _)
  have hplq' : ∫ x, p x * Real.log (q x) = -(1 / 2 * Real.log (2 * π * V)) - 1 / 2 := by
    simp_rw [hlogq]
    have e : ∀ x, p x * (-(1 / 2 * Real.log (2 * π * V)) - (x - m) ^ 2 / (2 * V)) =
        -(1 / 2 * Real.log (2 * π * V)) * p x - (1 / (2 * V)) * ((x - m) ^ 2 * p x) := fun x => by
      ring
    simp_rw [e]
    have j1 : Integrable (fun x => -(1 / 2 * Real.log (2 * π * V)) * p x) := hp.const_mul _
    have j2 : Integrable (fun x => 1 / (2 * V) * ((x - m) ^ 2 * p x)) := hfi.const_mul _
    rw [integral_sub j1 j2, integral_const_mul, integral_const_mul, hp1, hvar]
    field_simp
  exact ⟨hV, hplq, hplq'⟩

/-- **The Gaussian maximizes the differential entropy at given variance**: a positive probability
density `p` on `ℝ` with finite variance `V` and `p log p` integrable has
`−∫ p log p ≤ ½ log (2π e V)`, by Gibbs' inequality against the density of `N(m, V)`; and **only the
Gaussian attains it**: equality forces `p` to be that density almost everywhere. -/
theorem neg_integral_mul_log_le {p : ℝ → ℝ} (hpos : ∀ x, 0 < p x) (hp : Integrable p)
    (hp1 : ∫ x, p x = 1) (h2 : Integrable (fun x => x ^ 2 * p x))
    (hlog : Integrable (fun x => p x * Real.log (p x))) :
    ∃ hV : 0 < (∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2,
      -∫ x, p x * Real.log (p x) ≤
        1 / 2 * Real.log (2 * π * rexp 1 * ((∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2)) ∧
      (-∫ x, p x * Real.log (p x) =
          1 / 2 * Real.log (2 * π * rexp 1 * ((∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2)) →
        p =ᵐ[volume] gaussianPDFReal (∫ x, x * p x) ⟨_, hV.le⟩) := by
  obtain ⟨hV, hi, he⟩ := integral_mul_log_gaussianPDFReal hpos hp hp1 h2
  refine ⟨hV, ?_⟩
  set q := gaussianPDFReal (∫ x, x * p x) ⟨_, hV.le⟩
  have hv0 : (⟨_, hV.le⟩ : NNReal) ≠ 0 := fun h => by
    have h' : ((⟨_, hV.le⟩ : NNReal) : ℝ) = 0 := by rw [h]; rfl
    exact hV.ne' h'
  have hq0 : ∀ x, 0 < q x := fun x => gaussianPDFReal_pos _ _ x hv0
  have hkl : Integrable (fun x => p x * Real.log (p x / q x)) := by
    have e : (fun x => p x * Real.log (p x / q x)) =
        fun x => p x * Real.log (p x) - p x * Real.log (q x) := funext fun x => by
      rw [Real.log_div (hpos x).ne' (hq0 x).ne']; ring
    rw [e]; exact hlog.sub hi
  have hklv : ∫ x, p x * Real.log (p x / q x) =
      (∫ x, p x * Real.log (p x)) - ∫ x, p x * Real.log (q x) := by
    rw [← integral_sub hlog hi]
    congr 1; funext x
    rw [Real.log_div (hpos x).ne' (hq0 x).ne']; ring
  have hG := integral_mul_log_div_nonneg hpos hq0 hp (integrable_gaussianPDFReal _ _) hp1
    (integral_gaussianPDFReal_eq_one _ hv0) hkl
  have hlog2 : Real.log (2 * π * rexp 1 * ((∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2)) =
      Real.log (2 * π * ((∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2)) + 1 := by
    rw [show 2 * π * rexp 1 * ((∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2) =
      (2 * π * ((∫ x, x ^ 2 * p x) - (∫ x, x * p x) ^ 2)) * rexp 1 by ring,
      Real.log_mul (mul_pos (by positivity) hV).ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [hklv, he] at hG
  refine ⟨by rw [hlog2]; linarith [hG.1], fun heq => hG.2 ?_⟩
  rw [hlog2] at heq
  linarith

/-- `log` of the Gaussian density: `log q(x) = −½ log (2π v) − (x − m)²/(2v)`. -/
theorem log_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    Real.log (gaussianPDFReal m v x) = -(1 / 2 * Real.log (2 * π * v)) - (x - m) ^ 2 / (2 * v) := by
  have hv' : (0 : ℝ) < v := by positivity
  have h2V : 0 < 2 * π * (v : ℝ) := mul_pos (by positivity) hv'
  rw [gaussianPDFReal, Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 h2V).ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_exp, Real.log_sqrt h2V.le]
  ring

/-- `∫ (x − c)² dN(m, v) = v + (m − c)²`. -/
theorem integral_sub_sq_gaussianReal (m c : ℝ) (v : ℝ≥0) :
    ∫ x, (x - c) ^ 2 ∂(gaussianReal m v) = v + (m - c) ^ 2 := by
  have hX : Integrable (fun x : ℝ => x) (gaussianReal m v) :=
    (memLp_id_gaussianReal (μ := m) (v := v) 1).integrable le_rfl
  have hX2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal m v) := by
    have := (memLp_id_gaussianReal (μ := m) (v := v) 2).integrable_sq
    simpa using this
  have hvar : ∫ x, (x - m) ^ 2 ∂(gaussianReal m v) = v := by
    have := variance_id_gaussianReal (μ := m) (v := v)
    rw [variance_eq_integral aemeasurable_id] at this
    simpa [integral_id_gaussianReal] using this
  have e : (fun x : ℝ => (x - c) ^ 2) =
      fun x => (x - m) ^ 2 + 2 * (m - c) * (x - m) + (m - c) ^ 2 := funext fun x => by ring
  rw [e]
  have i1 : Integrable (fun x : ℝ => (x - m) ^ 2) (gaussianReal m v) := by
    have e2 : (fun x : ℝ => (x - m) ^ 2) = fun x => x ^ 2 - 2 * m * x + m ^ 2 := funext fun x => by
      ring
    rw [e2]; exact (hX2.sub (hX.const_mul _)).add (integrable_const _)
  have i2 : Integrable (fun x : ℝ => 2 * (m - c) * (x - m)) (gaussianReal m v) :=
    (hX.sub (integrable_const _)).const_mul _
  have i12 : Integrable (fun x : ℝ => (x - m) ^ 2 + 2 * (m - c) * (x - m)) (gaussianReal m v) :=
    i1.add i2
  rw [integral_add i12 (integrable_const _), integral_add i1 i2, hvar, integral_const_mul,
    integral_sub hX (integrable_const _), integral_id_gaussianReal]
  simp

/-- **The relative entropy of two Gaussians**: for `v₁, v₂ > 0`,
`∫ q₁ log (q₁/q₂) = ½ (v₁/v₂ + (m₁ − m₂)²/v₂ − 1 + log (v₂/v₁))`, `qᵢ` the density of `N(mᵢ, vᵢ)`. -/
theorem integral_gaussianPDFReal_mul_log_div (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) :
    ∫ x, gaussianPDFReal m₁ v₁ x * Real.log (gaussianPDFReal m₁ v₁ x / gaussianPDFReal m₂ v₂ x) =
      1 / 2 * ((v₁ : ℝ) / v₂ + (m₁ - m₂) ^ 2 / v₂ - 1 + Real.log ((v₂ : ℝ) / v₁)) := by
  have hv₁ : (0 : ℝ) < v₁ := by positivity
  have hv₂ : (0 : ℝ) < v₂ := by positivity
  have e : ∀ x, Real.log (gaussianPDFReal m₁ v₁ x / gaussianPDFReal m₂ v₂ x) =
      (1 / 2 * Real.log (2 * π * v₂) - 1 / 2 * Real.log (2 * π * v₁)) -
        (x - m₁) ^ 2 / (2 * v₁) + (x - m₂) ^ 2 / (2 * v₂) := fun x => by
    rw [Real.log_div (gaussianPDFReal_pos _ _ _ h₁).ne' (gaussianPDFReal_pos _ _ _ h₂).ne',
      log_gaussianPDFReal m₁ h₁, log_gaussianPDFReal m₂ h₂]
    ring
  simp_rw [e]
  have hsm : ∀ f : ℝ → ℝ, ∫ x, gaussianPDFReal m₁ v₁ x * f x = ∫ x, f x ∂(gaussianReal m₁ v₁) :=
    fun f => by rw [integral_gaussianReal_eq_integral_smul h₁]; rfl
  rw [hsm]
  have hX : Integrable (fun x : ℝ => x) (gaussianReal m₁ v₁) :=
    (memLp_id_gaussianReal (μ := m₁) (v := v₁) 1).integrable le_rfl
  have hX2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal m₁ v₁) := by
    have := (memLp_id_gaussianReal (μ := m₁) (v := v₁) 2).integrable_sq
    simpa using this
  have isq : ∀ c : ℝ, Integrable (fun x : ℝ => (x - c) ^ 2) (gaussianReal m₁ v₁) := fun c => by
    have e2 : (fun x : ℝ => (x - c) ^ 2) = fun x => x ^ 2 - 2 * c * x + c ^ 2 := funext fun x => by
      ring
    rw [e2]; exact (hX2.sub (hX.const_mul _)).add (integrable_const _)
  have j1 : Integrable (fun x : ℝ => (x - m₁) ^ 2 / (2 * v₁)) (gaussianReal m₁ v₁) :=
    (isq m₁).div_const _
  have j2 : Integrable (fun x : ℝ => (x - m₂) ^ 2 / (2 * v₂)) (gaussianReal m₁ v₁) :=
    (isq m₂).div_const _
  have j0 : Integrable (fun x : ℝ => (1 / 2 * Real.log (2 * π * v₂) - 1 / 2 * Real.log (2 * π * v₁)) -
      (x - m₁) ^ 2 / (2 * v₁)) (gaussianReal m₁ v₁) := (integrable_const _).sub j1
  rw [integral_add j0 j2, integral_sub (integrable_const _) j1, integral_div, integral_div,
    integral_sub_sq_gaussianReal, integral_sub_sq_gaussianReal]
  have hc : ∀ c : ℝ, ∫ _x, c ∂(gaussianReal m₁ v₁) = c := fun c => by simp
  rw [hc, sub_self]
  rw [Real.log_div hv₂.ne' hv₁.ne', Real.log_mul (by positivity) hv₂.ne',
    Real.log_mul (by positivity) hv₁.ne']
  field_simp
  ring

/-- `x ↦ q(x) g(x)` is Lebesgue integrable when `g` is `N(m, v)`-integrable, `q` the density. -/
theorem integrable_gaussianPDFReal_mul' {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal m v)) :
    Integrable (fun x => gaussianPDFReal m v x * g x) volume := by
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hg
  refine hg.congr (ae_of_all _ fun x => ?_)
  simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul]

/-- **Pinsker for Gaussians**: `∫ |q₁ − q₂| ≤ |m₁ − m₂|/√v` for the densities of `N(m₁, v)`,
`N(m₂, v)`, `v > 0`. -/
theorem integral_abs_gaussianPDFReal_sub_le (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, |gaussianPDFReal m₁ v x - gaussianPDFReal m₂ v x| ≤ |m₁ - m₂| / √(v : ℝ) := by
  have hv' : (0 : ℝ) < v := by positivity
  have hkl : Integrable (fun x => gaussianPDFReal m₁ v x *
      Real.log (gaussianPDFReal m₁ v x / gaussianPDFReal m₂ v x)) := by
    refine integrable_gaussianPDFReal_mul' hv ?_
    have e : (fun x => Real.log (gaussianPDFReal m₁ v x / gaussianPDFReal m₂ v x)) =
        fun x => -(x - m₁) ^ 2 / (2 * v) + (x - m₂) ^ 2 / (2 * v) := funext fun x => by
      rw [Real.log_div (gaussianPDFReal_pos _ _ _ hv).ne' (gaussianPDFReal_pos _ _ _ hv).ne',
        log_gaussianPDFReal m₁ hv, log_gaussianPDFReal m₂ hv]
      ring
    rw [e]
    have hX : Integrable (fun x : ℝ => x) (gaussianReal m₁ v) :=
      (memLp_id_gaussianReal (μ := m₁) (v := v) 1).integrable le_rfl
    have hX2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal m₁ v) := by
      have := (memLp_id_gaussianReal (μ := m₁) (v := v) 2).integrable_sq
      simpa using this
    have isq : ∀ c : ℝ, Integrable (fun x : ℝ => (x - c) ^ 2) (gaussianReal m₁ v) := fun c => by
      have e2 : (fun x : ℝ => (x - c) ^ 2) = fun x => x ^ 2 - 2 * c * x + c ^ 2 :=
        funext fun x => by ring
      rw [e2]; exact (hX2.sub (hX.const_mul _)).add (integrable_const _)
    have j1 : Integrable (fun x : ℝ => -(x - m₁) ^ 2 / (2 * v)) (gaussianReal m₁ v) :=
      (isq m₁).neg.div_const _
    exact j1.add ((isq m₂).div_const _)
  have hP := sq_integral_abs_sub_le_two_mul_kl (fun x => gaussianPDFReal_pos m₁ v x hv)
    (fun x => gaussianPDFReal_pos m₂ v x hv) (integrable_gaussianPDFReal _ _)
    (integrable_gaussianPDFReal _ _) (integral_gaussianPDFReal_eq_one _ hv)
    (integral_gaussianPDFReal_eq_one _ hv) hkl
  rw [integral_gaussianPDFReal_mul_log_div m₁ m₂ hv hv, div_self hv'.ne', Real.log_one] at hP
  have hP' : (∫ x, |gaussianPDFReal m₁ v x - gaussianPDFReal m₂ v x|) ^ 2 ≤
      (|m₁ - m₂| / √(v : ℝ)) ^ 2 := by
    rw [div_pow, sq_abs, Real.sq_sqrt hv'.le]; linarith
  exact (sq_le_sq₀ (integral_nonneg fun x => abs_nonneg _) (by positivity)).1 hP'

/-- **The Gaussian attains the maximal entropy**: `−∫ q log q = ½ log (2π e v)` for the density `q`
of `N(m, v)`, `v > 0`. -/
theorem neg_integral_gaussianPDFReal_mul_log (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    -∫ x, gaussianPDFReal m v x * Real.log (gaussianPDFReal m v x) =
      1 / 2 * Real.log (2 * π * rexp 1 * v) := by
  have hv' : (0 : ℝ) < v := by positivity
  simp_rw [log_gaussianPDFReal m hv]
  have hsm : ∀ f : ℝ → ℝ, ∫ x, gaussianPDFReal m v x * f x = ∫ x, f x ∂(gaussianReal m v) :=
    fun f => by rw [integral_gaussianReal_eq_integral_smul hv]; rfl
  rw [hsm]
  have hX : Integrable (fun x : ℝ => x) (gaussianReal m v) :=
    (memLp_id_gaussianReal (μ := m) (v := v) 1).integrable le_rfl
  have hX2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal m v) := by
    have := (memLp_id_gaussianReal (μ := m) (v := v) 2).integrable_sq
    simpa using this
  have isq : Integrable (fun x : ℝ => (x - m) ^ 2) (gaussianReal m v) := by
    have e2 : (fun x : ℝ => (x - m) ^ 2) = fun x => x ^ 2 - 2 * m * x + m ^ 2 := funext fun x => by
      ring
    rw [e2]; exact (hX2.sub (hX.const_mul _)).add (integrable_const _)
  rw [integral_sub (integrable_const _) (isq.div_const _), integral_div,
    integral_sub_sq_gaussianReal, sub_self]
  have hc : ∫ _x, -(1 / 2 * Real.log (2 * π * v)) ∂(gaussianReal m v) =
      -(1 / 2 * Real.log (2 * π * v)) := by simp
  rw [hc, show 2 * π * rexp 1 * (v : ℝ) = (2 * π * v) * rexp 1 by ring,
    Real.log_mul (mul_pos (by positivity) hv').ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

/-- **The Fisher information of `N(m, v)` is `1/v`**: `q′ = −(x − m)/v · q`, so
`∫ q′²/q = ∫ (x − m)²/v² dN(m, v) = 1/v`, and the Gaussian attains the Cramér–Rao bound. -/
theorem integral_deriv_gaussianPDFReal_sq_div (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, (-(x - m) / v * gaussianPDFReal m v x) ^ 2 / gaussianPDFReal m v x = 1 / v := by
  have hv' : (0 : ℝ) < v := by positivity
  have e : ∀ x, (-(x - m) / v * gaussianPDFReal m v x) ^ 2 / gaussianPDFReal m v x =
      gaussianPDFReal m v x * ((x - m) ^ 2 / (v : ℝ) ^ 2) := fun x => by
    have := (gaussianPDFReal_pos m v x hv).ne'
    field_simp
  simp_rw [e]
  rw [show (fun x => gaussianPDFReal m v x * ((x - m) ^ 2 / (v : ℝ) ^ 2)) =
    fun x => gaussianPDFReal m v x • ((x - m) ^ 2 / (v : ℝ) ^ 2) from rfl,
    ← integral_gaussianReal_eq_integral_smul hv, integral_div, integral_sub_sq_gaussianReal,
    sub_self]
  field_simp
  ring

/-- **Pinsker's inequality relative to `γ`**: for a measurable `u` with `0 < c ≤ u ≤ M` and
`∫ u dγ = 1`, `(∫ |u − 1| dγ)² ≤ 2 ∫ u log u dγ`. -/
theorem sq_integral_abs_sub_one_le {u : ℝ → ℝ} (hum : Measurable u) {c M : ℝ} (hc : 0 < c)
    (hu : ∀ x, u x ∈ Icc c M) (h1 : ∫ x, u x ∂γ = 1) :
    (∫ x, |u x - 1| ∂γ) ^ 2 ≤ 2 * ∫ x, u x * Real.log (u x) ∂γ := by
  have hpos : ∀ x, 0 < u x := fun x => hc.trans_le (hu x).1
  have hb : ∀ x, |u x| ≤ M := fun x => by rw [abs_of_pos (hpos x)]; exact (hu x).2
  have hφ : ∀ x, 0 < gaussianPDFReal 0 1 x := fun x => gaussianPDFReal_pos 0 1 x one_ne_zero
  have hui : Integrable u γ :=
    Integrable.of_bound hum.aestronglyMeasurable M (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hb x)
  set K := max |Real.log c| |Real.log M|
  have hlb : ∀ x, |u x * Real.log (u x)| ≤ M * K := fun x => by
    rw [abs_mul]
    refine mul_le_mul (hb x) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hb x))
    have l1 : Real.log c ≤ Real.log (u x) := Real.log_le_log hc (hu x).1
    have l2 : Real.log (u x) ≤ Real.log M := Real.log_le_log (hpos x) (hu x).2
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log M|]
    · linarith [le_abs_self (Real.log M), le_max_right |Real.log c| |Real.log M|]
  have hlogi : Integrable (fun x => u x * Real.log (u x)) γ :=
    Integrable.of_bound (hum.mul hum.log).aestronglyMeasurable (M * K) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hlb x)
  have habi : Integrable (fun x => |u x - 1|) γ := (hui.sub (integrable_const 1)).abs
  -- the Lebesgue densities `p = φ u`, `q = φ`
  have hsm : ∀ g : ℝ → ℝ, ∫ x, g x ∂γ = ∫ x, gaussianPDFReal 0 1 x * g x := fun g => by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]; rfl
  have hP := sq_integral_abs_sub_le_two_mul_kl (p := fun x => gaussianPDFReal 0 1 x * u x)
    (q := gaussianPDFReal 0 1) (fun x => mul_pos (hφ x) (hpos x)) hφ
    (integrable_gaussianPDFReal_mul hui) (integrable_gaussianPDFReal 0 1)
    (by rw [← hsm]; exact h1) (integral_gaussianPDFReal_eq_one 0 one_ne_zero)
    (by
      have e : (fun x => gaussianPDFReal 0 1 x * u x *
          Real.log (gaussianPDFReal 0 1 x * u x / gaussianPDFReal 0 1 x)) =
          fun x => gaussianPDFReal 0 1 x * (u x * Real.log (u x)) := funext fun x => by
        rw [mul_div_cancel_left₀ _ (hφ x).ne']; ring
      rw [e]; exact integrable_gaussianPDFReal_mul hlogi)
  have e1 : ∫ x, |gaussianPDFReal 0 1 x * u x - gaussianPDFReal 0 1 x| = ∫ x, |u x - 1| ∂γ := by
    rw [hsm]
    congr 1; funext x
    rw [← mul_sub_one, abs_mul, abs_of_pos (hφ x)]
  have e2 : ∫ x, gaussianPDFReal 0 1 x * u x *
      Real.log (gaussianPDFReal 0 1 x * u x / gaussianPDFReal 0 1 x) =
      ∫ x, u x * Real.log (u x) ∂γ := by
    rw [hsm]
    congr 1; funext x
    rw [mul_div_cancel_left₀ _ (hφ x).ne']; ring
  rwa [e1, e2] at hP

/-- **Exponential convergence to equilibrium in total variation**: for a probability density `f`
relative to `γ` (`∫ f dγ = 1`) with `f′`, `f″` bounded and `0 < c ≤ f ≤ M`, the Mehler representative
`u_t` of `Pₜ f` has `∫ |u_t − 1| dγ ≤ e^{−t} √(2 ∫ f log f dγ)`, by Pinsker's inequality and the
exponential decay of the entropy. -/
theorem integral_abs_mehlerRep_sub_one_le {f f' f'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) {C' : ℝ}
    (hC' : ∀ x, |f'' x| ≤ C') {c M : ℝ} (hc : 0 < c) (hf : ∀ x, f x ∈ Icc c M)
    (hf1 : ∫ x, f x ∂γ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, |mehlerRep f t x - 1| ∂γ ≤ rexp (-t) * √(2 * ∫ x, f x * Real.log (f x) ∂γ) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hM : ∀ x, |f x| ≤ M := fun x => by
    rw [abs_of_pos (hc.trans_le (hf x).1)]; exact (hf x).2
  have hu := mehlerRep_mem_Icc hfc hf t
  have hu1 : ∫ x, mehlerRep f t x ∂γ = 1 := by rw [integral_mehlerRep hfc.measurable hM ht, hf1]
  have hP := sq_integral_abs_sub_one_le (measurable_mehlerRep hfc.measurable t) hc hu hu1
  have hE := entropyFlow_sub_le_exp_mul hd hd' hC hC' hc hf ht
  rw [hf1, Real.log_one, mul_zero, sub_zero, sub_zero] at hE
  have hE' : ∫ x, mehlerRep f t x * Real.log (mehlerRep f t x) ∂γ ≤
      rexp (-(2 * t)) * ∫ x, f x * Real.log (f x) ∂γ := hE
  have h2 : (∫ x, |mehlerRep f t x - 1| ∂γ) ^ 2 ≤
      (rexp (-t) * √(2 * ∫ x, f x * Real.log (f x) ∂γ)) ^ 2 := by
    have hent : 0 ≤ 2 * ∫ x, f x * Real.log (f x) ∂γ := by
      have := hP.trans (by linarith : 2 * ∫ x, mehlerRep f t x * Real.log (mehlerRep f t x) ∂γ ≤
        2 * (rexp (-(2 * t)) * ∫ x, f x * Real.log (f x) ∂γ))
      nlinarith [sq_nonneg (∫ x, |mehlerRep f t x - 1| ∂γ), Real.exp_pos (-(2 * t))]
    rw [mul_pow, Real.sq_sqrt hent, ← Real.exp_nat_mul]
    have : ((2 : ℕ) : ℝ) * -t = -(2 * t) := by push_cast; ring
    rw [this]
    nlinarith
  exact (sq_le_sq₀ (integral_nonneg fun x => abs_nonneg _) (by positivity)).1 h2

/-- **The Cameron–Martin formula on the line**: the translate of `γ` by `h` has the density
`e^{h x − h²/2}` with respect to `γ`. -/
theorem map_add_gaussianReal_eq_withDensity (h : ℝ) :
    (γ).map (· + h) = (γ).withDensity fun x => ENNReal.ofReal (rexp (h * x - h ^ 2 / 2)) := by
  rw [gaussianReal_map_add_const, zero_add, gaussianReal_of_var_ne_zero _ one_ne_zero,
    gaussianReal_of_var_ne_zero _ one_ne_zero, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **`γ` is quasi-invariant under translations**: `γ(A + h) = 0` iff `γ(A) = 0`, the
Cameron–Martin density being positive. -/
theorem map_add_gaussianReal_absolutelyContinuous (h : ℝ) :
    (γ).map (· + h) ≪ γ ∧ γ ≪ (γ).map (· + h) := by
  rw [map_add_gaussianReal_eq_withDensity]
  refine ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous' (by fun_prop)
    (ae_of_all _ fun x => ?_)⟩
  exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- **The Cameron–Martin formula for integrals**: `∫ f(x + h) dγ(x) = ∫ e^{h x − h²/2} f(x) dγ(x)`
for every `f`. -/
theorem integral_comp_add_gaussianReal (f : ℝ → ℝ) (h : ℝ) :
    ∫ x, f (x + h) ∂γ = ∫ x, rexp (h * x - h ^ 2 / 2) * f x ∂γ := by
  have e := integral_map_equiv (μ := γ) (MeasurableEquiv.addRight h) f
  have hc : ⇑(MeasurableEquiv.addRight h) = (· + h) := rfl
  rw [hc, map_add_gaussianReal_eq_withDensity] at e
  rw [← e]
  change ∫ x, f x ∂(γ).withDensity (fun x => ((rexp (h * x - h ^ 2 / 2)).toNNReal : ENNReal)) = _
  rw [integral_withDensity_eq_integral_smul (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (Real.exp_pos _).le]

/-- **The Gaussian shift inequality**: for a symmetric measurable `A`, `γ(A − h) ≥ e^{−h²/2} γ(A)`;
averaging the Cameron–Martin densities at `±h` gives `cosh(h x) e^{−h²/2} ≥ e^{−h²/2}`. -/
theorem exp_mul_measureReal_le_measureReal_preimage_add {A : Set ℝ} (hA : MeasurableSet A)
    (hs : ∀ x, -x ∈ A ↔ x ∈ A) (h : ℝ) :
    rexp (-(h ^ 2) / 2) * (γ).real A ≤ (γ).real ((· + h) ⁻¹' A) := by
  have hI : ∀ c : ℝ, (γ).real ((· + c) ⁻¹' A) =
      ∫ x, rexp (c * x - c ^ 2 / 2) * A.indicator 1 x ∂γ := fun c => by
    rw [← integral_comp_add_gaussianReal, ← integral_indicator_one ((measurable_add_const c) hA)]
    rfl
  have hsym : (γ).real ((· + h) ⁻¹' A) = (γ).real ((· + -h) ⁻¹' A) := by
    have e : (· + -h) ⁻¹' A = (fun x : ℝ => -x) ⁻¹' ((· + h) ⁻¹' A) := by
      ext x; simp only [Set.mem_preimage]
      rw [← hs, show -(x + -h) = -x + h by ring]
    rw [e, ← map_measureReal_apply (by fun_prop) ((measurable_add_const h) hA),
      gaussianReal_map_neg, neg_zero]
  have i : ∀ c : ℝ, Integrable (fun x => rexp (c * x - c ^ 2 / 2) * A.indicator 1 x) γ := fun c => by
    have e : (fun x => rexp (c * x - c ^ 2 / 2) * A.indicator 1 x) =
        A.indicator fun x => rexp (c * x) * rexp (-(c ^ 2 / 2)) := by
      funext x
      by_cases hx : x ∈ A
      · simp [hx, ← Real.exp_add, sub_eq_add_neg]
      · simp [hx]
    rw [e]
    exact ((integrable_exp_mul_gaussianReal c).mul_const _).indicator hA
  have hγA : (γ).real A = ∫ x, A.indicator 1 x ∂γ := (integral_indicator_one hA).symm
  have hint : Integrable (fun x : ℝ => A.indicator (1 : ℝ → ℝ) x) γ :=
    (integrable_const (1 : ℝ)).indicator hA
  have key : 2 * (rexp (-(h ^ 2) / 2) * (γ).real A) ≤
      (γ).real ((· + h) ⁻¹' A) + (γ).real ((· + -h) ⁻¹' A) := by
    rw [hI h, hI (-h), ← integral_add (i h) (i (-h)), hγA, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_mono ((hint.const_mul _).const_mul _) ((i h).add (i (-h))) fun x => ?_
    have h1 := Real.add_one_le_exp (h * x)
    have h2 := Real.add_one_le_exp (-(h * x))
    have hb := Real.exp_pos (-(h ^ 2) / 2)
    have e1 : rexp (h * x - h ^ 2 / 2) = rexp (h * x) * rexp (-(h ^ 2) / 2) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : rexp (-h * x - (-h) ^ 2 / 2) = rexp (-(h * x)) * rexp (-(h ^ 2) / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [e1, e2]
    have hi0 : 0 ≤ A.indicator (1 : ℝ → ℝ) x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
    nlinarith [mul_nonneg hb.le hi0]
  linarith

/-- The Laplace density integrates to `1`: `∫ (r/2) e^{−r|x|} dx = 1`, `r > 0`. -/
theorem integral_laplacePDF {r : ℝ} (hr : 0 < r) : ∫ x : ℝ, r / 2 * rexp (-(r * |x|)) = 1 := by
  rw [integral_comp_abs (f := fun y => r / 2 * rexp (-(r * y))), integral_const_mul]
  have h := integral_comp_mul_left_Ioi (fun y => rexp (-y)) 0 hr
  simp only [mul_zero] at h
  rw [h, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one]
  field_simp

/-- **The Laplace law maximizes the differential entropy at given mean absolute value**: a positive
probability density `p` with `b = ∫ |x| p` finite and `p log p` integrable has
`−∫ p log p ≤ 1 + log (2b)`, by Gibbs' inequality against the Laplace density
`e^{−|x|/b}/(2b)`, and equality forces `p` to be that density almost everywhere. -/
theorem neg_integral_mul_log_le_laplace {p : ℝ → ℝ} (hpos : ∀ x, 0 < p x) (hp : Integrable p)
    (hp1 : ∫ x, p x = 1) (h1 : Integrable (fun x => |x| * p x))
    (hlog : Integrable (fun x => p x * Real.log (p x))) :
    ∃ hb : 0 < ∫ x, |x| * p x,
      -∫ x, p x * Real.log (p x) ≤ 1 + Real.log (2 * ∫ x, |x| * p x) ∧
      (-∫ x, p x * Real.log (p x) = 1 + Real.log (2 * ∫ x, |x| * p x) →
        p =ᵐ[volume] fun x => (∫ x, |x| * p x)⁻¹ / 2 * rexp (-((∫ x, |x| * p x)⁻¹ * |x|))) := by
  obtain ⟨b, hbdef⟩ : ∃ b, ∫ x, |x| * p x = b := ⟨_, rfl⟩
  rw [hbdef]
  have hb : 0 < b := by
    rw [← hbdef]
    refine (integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (abs_nonneg _) (hpos x).le)
      h1).2 ?_
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi 0) fun x (hx : 0 < x) => ?_)
    · simp
    · exact mul_ne_zero (abs_pos.2 hx.ne').ne' (hpos x).ne'
  refine ⟨hb, ?_⟩
  set r := b⁻¹
  have hr : 0 < r := inv_pos.2 hb
  set q : ℝ → ℝ := fun x => r / 2 * rexp (-(r * |x|))
  have hq0 : ∀ x, 0 < q x := fun x => by positivity
  have hlogq : ∀ x, Real.log (q x) = Real.log (r / 2) - r * |x| := fun x => by
    simp only [q]; rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
  have hi : Integrable (fun x => p x * Real.log (q x)) := by
    simp_rw [hlogq]
    have e : (fun x => p x * (Real.log (r / 2) - r * |x|)) =
        fun x => Real.log (r / 2) * p x - r * (|x| * p x) := funext fun x => by ring
    rw [e]; exact (hp.const_mul _).sub (h1.const_mul _)
  have he : ∫ x, p x * Real.log (q x) = -(1 + Real.log (2 * b)) := by
    simp_rw [hlogq]
    have e : ∀ x, p x * (Real.log (r / 2) - r * |x|) = Real.log (r / 2) * p x - r * (|x| * p x) :=
      fun x => by ring
    simp_rw [e]
    rw [integral_sub (hp.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul, hp1,
      hbdef]
    have : Real.log (r / 2) = -Real.log (2 * b) := by
      rw [show r / 2 = (2 * b)⁻¹ by simp only [r]; field_simp, Real.log_inv]
    rw [this]
    simp only [r]; field_simp
    ring
  have hkl : Integrable (fun x => p x * Real.log (p x / q x)) := by
    have e : (fun x => p x * Real.log (p x / q x)) =
        fun x => p x * Real.log (p x) - p x * Real.log (q x) := funext fun x => by
      rw [Real.log_div (hpos x).ne' (hq0 x).ne']; ring
    rw [e]; exact hlog.sub hi
  have hklv : ∫ x, p x * Real.log (p x / q x) =
      (∫ x, p x * Real.log (p x)) - ∫ x, p x * Real.log (q x) := by
    rw [← integral_sub hlog hi]
    congr 1; funext x
    rw [Real.log_div (hpos x).ne' (hq0 x).ne']; ring
  have hG := integral_mul_log_div_nonneg hpos hq0 hp (integrable_laplacePDF hr) hp1
    (integral_laplacePDF hr) hkl
  rw [hklv, he] at hG
  exact ⟨by linarith [hG.1], fun heq => hG.2 (by linarith)⟩

end CliffordAnalysis
