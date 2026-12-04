/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.HypergeometricTransformations
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Bailey's summation theorem `₂F₁(a, 1 − a; c; 1/2)`

Clifford-free.  For `c > 0` and every real `a`,

`₂F₁(a, 1 − a; c; 1/2) = 2^{1−c} √π Γ(c)/(Γ((a + c)/2) Γ((1 + c − a)/2))`

(`ordinaryHypergeometric_bailey`), with Lean's `Γ` read as `0` at its poles, so that the right
side is the entire function `2^{1−c} √π Γ(c) (1/Γ)((a + c)/2) (1/Γ)((1 + c − a)/2)`.

The proof:

* for `0 < a < min(1, c)` (`hasSum_bailey_of_lt`), Euler's integral
  `(a)_n/(c)_n = B(a, c − a)⁻¹ ∫₀¹ t^{a+n−1}(1 − t)^{c−a−1} dt`, the binomial series
  `∑ (1 − a)_n (t/2)ⁿ/n! = (1 − t/2)^{a−1}` (nonnegative terms, integrated term by term) and the
  substitution `s = t(2 − t)`, `1 − s = (1 − t)²`, which turns
  `∫₀¹ t^{a−1}(1 − t)^{c−a−1}(1 − t/2)^{a−1} dt` into `2^{−a} B(a, (c − a)/2)`
  (`integral_bailey`); Legendre's duplication formula finishes;
* both sides are restrictions of entire functions of `a`: the series is a locally uniformly
  convergent series of polynomials (`differentiable_baileySeries`, mathlib's
  `differentiableOn_tsum_of_summable_norm`), the right side is built from mathlib's entire `1/Γ`;
  the identity theorem for real-analytic functions extends the identity to all real `a`.

[BDeSS04, §5, p. 13] uses it, through the value `P_ν^μ(0)` of the Ferrers function
(`ClassicalAnalysis/SpecialFunctions/Ferrers.lean`).  See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Finset Polynomial Filter Topology MeasureTheory Set
open scoped Nat

namespace ClassicalAnalysis

/-! ### The case `0 < a < min(1, c)` -/

/-- The substitution `s = t(2 − t)` in the Beta integral: for `0 < a < c`,
`∫₀¹ t^{a−1}(1 − t)^{c−a−1}(1 − t/2)^{a−1} dt = 2^{−a} Γ(a)Γ((c − a)/2)/Γ((a + c)/2)`. -/
theorem integral_bailey {a c : ℝ} (ha : 0 < a) (hac : a < c) :
    ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - t / 2) ^ (a - 1) =
      2 ^ (-a) * (Gamma a * Gamma ((c - a) / 2) / Gamma ((a + c) / 2)) := by
  set ψ : ℝ → ℝ := fun t => t * (2 - t) with hψ
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt ψ (2 - 2 * t) (Ioo 0 1) t := by
    intro t _
    have h := (hasDerivAt_id' t).mul ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id' t))
    convert h.hasDerivWithinAt using 1
    simp only [Pi.sub_apply]
    ring
  have hinj : InjOn ψ (Ioo 0 1) := by
    intro x hx y hy hxy
    simp only [hψ] at hxy
    have h : (x - y) * (2 - x - y) = 0 := by linear_combination hxy
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · linarith [hx.2, hy.2]
  have himage : ψ '' Set.Ioo 0 1 = Set.Ioo 0 1 := by
    ext v
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp only [hψ]
      constructor <;> nlinarith [ht.1, ht.2]
    · intro hv
      have hs1 : √(1 - v) < 1 := by
        rw [sqrt_lt' one_pos]
        linarith [hv.1]
      have hs0 : 0 < √(1 - v) := sqrt_pos.2 (by linarith [hv.2])
      refine ⟨1 - √(1 - v), ⟨by linarith, by linarith⟩, ?_⟩
      have h := sq_sqrt (show 0 ≤ 1 - v by linarith [hv.2])
      simp only [hψ]
      linear_combination -h
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun v => v ^ (a - 1) * (1 - v) ^ ((c - a) / 2 - 1))
  rw [himage, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow_mul_one_sub_rpow (by linarith) (by linarith)] at key
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, |2 - 2 * t| • ((ψ t) ^ (a - 1) * (1 - ψ t) ^ ((c - a) / 2 - 1)) =
      2 ^ a * (t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - t / 2) ^ (a - 1)) := by
    intro t ht
    have ht0 := ht.1
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h2t : 0 < 2 - t := by linarith [ht.2]
    have e1 : (ψ t) ^ (a - 1) = t ^ (a - 1) * (2 - t) ^ (a - 1) := by
      simp only [hψ]
      rw [mul_rpow ht0.le h2t.le]
    have e2 : (1 - ψ t) ^ ((c - a) / 2 - 1) = (1 - t) ^ (c - a - 2) := by
      simp only [hψ]
      rw [show 1 - t * (2 - t) = (1 - t) ^ ((2 : ℕ) : ℝ) by rw [rpow_natCast]; ring,
        ← rpow_mul h1t.le]
      congr 1
      push_cast
      ring
    have e3 : (1 - t) ^ (c - a - 1) = (1 - t) ^ (c - a - 2) * (1 - t) := by
      rw [← rpow_add_one h1t.ne']
      congr 1
      ring
    have e4 : (1 - t / 2) ^ (a - 1) = (2 - t) ^ (a - 1) / 2 ^ (a - 1) := by
      rw [show 1 - t / 2 = (2 - t) / 2 by ring, div_rpow h2t.le (by norm_num)]
    have e5 : (2 : ℝ) ^ a = 2 ^ (a - 1) * 2 := by
      rw [← rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
    rw [smul_eq_mul, abs_of_pos (by linarith), e1, e2, e3, e4, e5]
    have : 0 < (2 : ℝ) ^ (a - 1) := by positivity
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one] at key
  rw [show a - 1 + 1 = a by ring, show (c - a) / 2 - 1 + 1 = (c - a) / 2 by ring,
    show a - 1 + ((c - a) / 2 - 1) + 2 = (a + c) / 2 by ring] at key
  rw [key, rpow_neg (by norm_num)]
  have : 0 < (2 : ℝ) ^ a := by positivity
  field_simp

/-- **Bailey's theorem** for `0 < a < min(1, c)`:
`∑ (a)_n (1 − a)_n/((c)_n n!) 2^{−n} = 2^{1−c} √π Γ(c)/(Γ((a + c)/2) Γ((1 + c − a)/2))`. -/
theorem hasSum_bailey_of_lt {a c : ℝ} (ha : 0 < a) (ha1 : a < 1) (hac : a < c) :
    HasSum (fun n : ℕ => ordinaryHypergeometricCoefficient a (1 - a) c n * (1 / 2) ^ n)
      (2 ^ (1 - c) * √π * Gamma c / (Gamma ((a + c) / 2) * Gamma ((1 + c - a) / 2))) := by
  have hδ : 0 < c - a := by linarith
  have hc : 0 < c := by linarith
  have h1a : 0 < 1 - a := by linarith
  set f : ℕ → ℝ → ℝ := fun n t => (ascPochhammer ℝ n).eval (1 - a) / (n ! : ℝ) * (1 / 2) ^ n *
    (t ^ (a + n - 1) * (1 - t) ^ (c - a - 1)) with hfdef
  set F : ℝ → ℝ := fun t => t ^ (a - 1) * (1 - t) ^ (c - a - 1) * (1 - t / 2) ^ (a - 1)
    with hFdef
  have hF : ∀ t ∈ Ioo (0 : ℝ) 1, HasSum (fun n => f n t) (F t) := by
    intro t ht
    have hu : 0 < 1 - t / 2 := by linarith [ht.2]
    have h := (hasSum_ascPochhammer_div_factorial_mul_pow (1 - a) (u := t / 2)
      (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).mul_left
        (t ^ (a - 1) * (1 - t) ^ (c - a - 1))
    convert h using 1
    · ext n
      simp only [hfdef]
      rw [show a + n - 1 = a - 1 + n by ring, rpow_add_natCast ht.1.ne',
        show t / 2 = t * (1 / 2) by ring, mul_pow]
      ring
    · simp only [hFdef]
      rw [show a - 1 = -(1 - a) by ring, rpow_neg hu.le, one_div]
  have hint : ∀ n, ∫ t in (0 : ℝ)..1, f n t =
      ordinaryHypergeometricCoefficient a (1 - a) c n * (1 / 2) ^ n *
        (Gamma a * Gamma (c - a) / Gamma c) := by
    intro n
    simp only [hfdef]
    rw [intervalIntegral.integral_const_mul, integral_rpow_add_nat_mul_one_sub_rpow ha hδ n,
      show a + (c - a) = c by ring, ordinaryHypergeometricCoefficient]
    have := (ascPochhammer_pos n c hc).ne'
    have : (n ! : ℝ) ≠ 0 := by positivity
    field_simp
  have hFval : ∫ t in (0 : ℝ)..1, F t =
      2 ^ (-a) * (Gamma a * Gamma ((c - a) / 2) / Gamma ((a + c) / 2)) :=
    integral_bailey ha hac
  have hFi : IntervalIntegrable F volume 0 1 :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by
      rw [hFval]
      have := Gamma_pos_of_pos ha
      have := Gamma_pos_of_pos (show 0 < (c - a) / 2 by linarith)
      have := Gamma_pos_of_pos (show 0 < (a + c) / 2 by linarith)
      positivity)
  have h := hasSum_intervalIntegral_of_nonneg (f := f) zero_le_one
    (fun n => continuousOn_const.mul (continuousOn_rpow_mul_one_sub_rpow _ _))
    (fun n t ht => by
      simp only [hfdef]
      have := ascPochhammer_pos n (1 - a) h1a
      have := ht.1
      have := sub_pos.2 ht.2
      positivity) hF hFi
  simp only [hint, hFval] at h
  have hB : 0 < Gamma a * Gamma (c - a) / Gamma c := by
    have := Gamma_pos_of_pos ha
    have := Gamma_pos_of_pos hδ
    have := Gamma_pos_of_pos hc
    positivity
  convert h.div_const (Gamma a * Gamma (c - a) / Gamma c) using 1
  · ext n
    field_simp
  · have hdup := Real.Gamma_mul_Gamma_add_half ((c - a) / 2)
    rw [show 2 * ((c - a) / 2) = c - a by ring,
      show (c - a) / 2 + 1 / 2 = (1 + c - a) / 2 by ring] at hdup
    have hpow : (2 : ℝ) ^ (1 - c) = 2 ^ (-a) * 2 ^ (1 - (c - a)) := by
      rw [← rpow_add (by norm_num)]
      ring_nf
    have h1 : 0 < Gamma ((a + c) / 2) := Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Gamma ((1 + c - a) / 2) := Gamma_pos_of_pos (by linarith)
    have h3 : 0 < Gamma (c - a) := Gamma_pos_of_pos hδ
    have h4 : 0 < Gamma a := Gamma_pos_of_pos ha
    have h5 : 0 < Gamma ((c - a) / 2) := Gamma_pos_of_pos (by linarith)
    have h6 : 0 < Gamma c := Gamma_pos_of_pos hc
    rw [hpow]
    field_simp
    linear_combination (-1 : ℝ) * hdup

/-! ### Analytic continuation in `a` -/

/-- `‖(z)_n‖ ≤ (‖z‖)_n` for complex `z`. -/
theorem norm_ascPochhammer_eval_le (z : ℂ) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval z‖ ≤ (ascPochhammer ℝ n).eval ‖z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have h0 : 0 ≤ (ascPochhammer ℝ n).eval ‖z‖ := (norm_nonneg _).trans ih
    exact mul_le_mul ih ((norm_add_le _ _).trans (by simp)) (norm_nonneg _) h0

/-- `0 ≤ (x)_n ≤ (y)_n` for `0 ≤ x ≤ y`. -/
theorem ascPochhammer_eval_nonneg_and_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval x ∧ (ascPochhammer ℝ n).eval x ≤ (ascPochhammer ℝ n).eval y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hn := n.cast_nonneg (α := ℝ)
    exact ⟨mul_nonneg ih.1 (by linarith),
      mul_le_mul ih.2 (by linarith) (by linarith) (ih.1.trans ih.2)⟩

/-- `(z)_n` at a real point is real. -/
theorem ascPochhammer_eval_ofReal (a : ℝ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (a : ℂ) = (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

/-- The weights `2^{−n}/((c)_n n!)` of Bailey's series. -/
def baileyWeight (c : ℝ) (n : ℕ) : ℝ := (1 / 2) ^ n / ((ascPochhammer ℝ n).eval c * (n ! : ℝ))

/-- Bailey's series `∑ (z)_n (1 − z)_n 2^{−n}/((c)_n n!)` as a function of complex `z`. -/
def baileySeries (c : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (ascPochhammer ℂ n).eval z * (ascPochhammer ℂ n).eval (1 - z) * (baileyWeight c n : ℂ)

/-- Bailey's series is an entire function of `z`, `c > 0`. -/
theorem differentiable_baileySeries {c : ℝ} (hc : 0 < c) : Differentiable ℂ (baileySeries c) := by
  intro z₀
  set R : ℝ := ‖z₀‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  have hw : ∀ n, 0 < baileyWeight c n := fun n => by
    have := ascPochhammer_pos n c hc
    unfold baileyWeight
    positivity
  have hsum : Summable fun n => (ascPochhammer ℝ n).eval R *
      (ascPochhammer ℝ n).eval (1 + R) * baileyWeight c n := by
    refine (summable_gaussCoeff_mul_pow hR0 (show (0 : ℝ) < 1 + R by linarith) hc (x := 1 / 2)
      (by norm_num [abs_of_pos])).congr fun n => ?_
    simp only [gaussCoeff, baileyWeight]
    have := (ascPochhammer_pos n c hc).ne'
    have : (n ! : ℝ) ≠ 0 := by positivity
    field_simp
  have hD := Complex.differentiableOn_tsum_of_summable_norm (U := Metric.ball (0 : ℂ) R) hsum
    (F := fun n z => (ascPochhammer ℂ n).eval z * (ascPochhammer ℂ n).eval (1 - z) *
      (baileyWeight c n : ℂ))
    (fun n => (((ascPochhammer ℂ n).differentiable.mul ((ascPochhammer ℂ n).differentiable.comp
      ((differentiable_const 1).sub differentiable_id))).mul_const _).differentiableOn)
    Metric.isOpen_ball (fun n z hz => by
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw n).le]
      have h1 := (norm_ascPochhammer_eval_le z n).trans
        (ascPochhammer_eval_nonneg_and_le (norm_nonneg z) hz.le n).2
      have h2 : ‖1 - z‖ ≤ 1 + R := (norm_sub_le _ _).trans (by simp; linarith)
      have h3 := (norm_ascPochhammer_eval_le (1 - z) n).trans
        (ascPochhammer_eval_nonneg_and_le (norm_nonneg _) h2 n).2
      have := (ascPochhammer_eval_nonneg_and_le (norm_nonneg z) hz.le n).1
      have := (hw n).le
      have := (ascPochhammer_eval_nonneg_and_le hR0.le le_rfl n).1
      gcongr)
  exact (hD z₀ (by rw [Metric.mem_ball, dist_zero_right]; linarith)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))

/-- Bailey's series at real `a` is `₂F₁(a, 1 − a; c; 1/2)`. -/
theorem baileySeries_ofReal {c : ℝ} (hc : 0 < c) (a : ℝ) :
    baileySeries c a = ((₂F₁ a (1 - a) c (1 / 2 : ℝ) : ℝ) : ℂ) := by
  have hc' : ∀ n : ℕ, (n : ℝ) ≠ -c := fun n h => by
    have := n.cast_nonneg (α := ℝ)
    linarith
  rw [← (hasSum_ordinaryHypergeometric a (1 - a) hc' (x := 1 / 2)
    (by norm_num [abs_of_pos])).tsum_eq, Complex.ofReal_tsum, baileySeries]
  refine tsum_congr fun n => ?_
  rw [show (1 : ℂ) - a = ((1 - a : ℝ) : ℂ) by push_cast; ring, ascPochhammer_eval_ofReal,
    ascPochhammer_eval_ofReal, ordinaryHypergeometricCoefficient, baileyWeight]
  push_cast
  ring

/-- **Bailey's theorem** `₂F₁(a, 1 − a; c; 1/2) = 2^{1−c} √π Γ(c)/(Γ((a + c)/2) Γ((1 + c − a)/2))`
for `c > 0` and every real `a` (Lean's `Γ` is `0` at its poles and `x/0 = 0`, matching the zeros
of `1/Γ`). -/
theorem ordinaryHypergeometric_bailey {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ₂F₁ a (1 - a) c (1 / 2 : ℝ) =
      2 ^ (1 - c) * √π * Gamma c / (Gamma ((a + c) / 2) * Gamma ((1 + c - a) / 2)) := by
  set K : ℝ := 2 ^ (1 - c) * √π * Gamma c with hK
  set G : ℂ → ℂ := fun z => (K : ℂ) * (Complex.Gamma ((z + c) / 2))⁻¹ *
    (Complex.Gamma ((1 + c - z) / 2))⁻¹ with hG
  have hGd : Differentiable ℂ G := by
    have h1 : Differentiable ℂ fun z : ℂ => (Complex.Gamma ((z + c) / 2))⁻¹ :=
      Complex.differentiable_one_div_Gamma.comp ((differentiable_id.add_const _).div_const _)
    have h2 : Differentiable ℂ fun z : ℂ => (Complex.Gamma ((1 + c - z) / 2))⁻¹ :=
      Complex.differentiable_one_div_Gamma.comp
        (((differentiable_const _).sub differentiable_id).div_const _)
    exact ((differentiable_const _).mul h1).mul h2
  have hf : AnalyticOnNhd ℝ (fun x : ℝ => (baileySeries c x).re) univ := fun x _ =>
    ((differentiable_baileySeries hc).analyticAt (x : ℂ)).re_ofReal
  have hg : AnalyticOnNhd ℝ (fun x : ℝ => (G x).re) univ := fun x _ =>
    (hGd.analyticAt (x : ℂ)).re_ofReal
  have hGr : ∀ x : ℝ, (G x).re = K / (Gamma ((x + c) / 2) * Gamma ((1 + c - x) / 2)) := by
    intro x
    simp only [hG]
    rw [show ((x : ℂ) + c) / 2 = (((x + c) / 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 + (c : ℂ) - x) / 2 = (((1 + c - x) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, mul_assoc, ← mul_inv,
      ← div_eq_mul_inv]
  have hfr : ∀ x : ℝ, (baileySeries c x).re = ₂F₁ x (1 - x) c (1 / 2 : ℝ) := fun x => by
    rw [baileySeries_ofReal hc, Complex.ofReal_re]
  set m := min 1 c with hm
  have hm0 : 0 < m := lt_min one_pos hc
  have hev : (fun x : ℝ => (baileySeries c x).re) =ᶠ[𝓝 (m / 2)] fun x : ℝ => (G x).re := by
    filter_upwards [Ioo_mem_nhds (show 0 < m / 2 by positivity)
      (show m / 2 < m by linarith)] with x hx
    rw [hfr, hGr, ← (hasSum_bailey_of_lt hx.1 (lt_of_lt_of_le hx.2 (min_le_left _ _))
      (lt_of_lt_of_le hx.2 (min_le_right _ _))).tsum_eq,
      ← (hasSum_ordinaryHypergeometric x (1 - x) (fun n h => by
        have := n.cast_nonneg (α := ℝ); linarith) (x := 1 / 2)
        (by norm_num [abs_of_pos])).tsum_eq]
  have h := hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (mem_univ _) hev
    (mem_univ a)
  simp only at h
  rw [← hfr, h, hGr]

end ClassicalAnalysis
