/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import ClassicalAnalysis.Gegenbauer.WeightedIntegral
public import ClassicalAnalysis.SpecialFunctions.KummerFunction

/-!
# Radial–angular power series for the cylindrical Fourier spectrum

Clifford-free.  The one-dimensional analysis behind [BDeSS10b, §4.3, pp. 8–10].  For a profile
`g(s) = ∑ₗ cₗ s^{2ℓ}` with `|cₗ| ≤ 1/(2ℓ)!` (`cos`, `sinc`) and `F` integrable on `[−1, 1]`,

`∫₀^∞ e^{−r²/2} r^N ∫_{−1}^{1} g(rρ√(1 − t²)) F(t) dt dr
  = ∑ₗ cₗ ρ^{2ℓ} (∫₀^∞ e^{−r²/2} r^{2ℓ+N} dr) (∫_{−1}^{1} (1 − t²)^ℓ F(t) dt)`

(`hasSum_integral_Ioi_profile_series`), by dominated convergence twice, the dominating series
being `e^{−r²/2} r^N cosh(rρ) ∫|F|`.  Then the coefficient identities of the series of p. 9: the
coefficients collapse to those of Kummer's function `₁F₁`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Polynomial
open scoped Nat

namespace ClassicalAnalysis

/-! ## Dominated convergence -/

/-- `|∫_{−1}^{1} (1 − t²)ˡ F(t) dt| ≤ ∫_{−1}^{1} |F|`. -/
theorem abs_integral_one_sub_sq_pow_mul_le {F : ℝ → ℝ} (hF : IntervalIntegrable F volume (-1) 1)
    (l : ℕ) : |∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * F t| ≤ ∫ t in (-1 : ℝ)..1, |F t| := by
  refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
  refine intervalIntegral.integral_mono_on (by norm_num)
    (hF.continuousOn_mul (by fun_prop)).abs hF.abs fun t ht => ?_
  have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1 : 1 - t ^ 2 ≤ 1 := by nlinarith
  rw [abs_mul, abs_of_nonneg (pow_nonneg h0 l)]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ h0 h1)

/-- **The angular series**: for `g(s) = ∑ₗ cₗ s^{2ℓ}`, `|cₗ| ≤ 1/(2ℓ)!`, and `F` integrable on
`[−1, 1]`, `∫_{−1}^{1} g(s√(1 − t²)) F(t) dt = ∑ₗ cₗ s^{2ℓ} ∫_{−1}^{1} (1 − t²)^ℓ F(t) dt`. -/
theorem hasSum_intervalIntegral_profile_series {c : ℕ → ℝ}
    (hc : ∀ l, |c l| ≤ 1 / ((2 * l)! : ℝ)) {g : ℝ → ℝ}
    (hg : ∀ s, HasSum (fun l => c l * s ^ (2 * l)) (g s))
    {F : ℝ → ℝ} (hF : IntervalIntegrable F volume (-1) 1) (s : ℝ) :
    HasSum (fun l => c l * s ^ (2 * l) * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * F t)
      (∫ t in (-1 : ℝ)..1, g (s * √(1 - t ^ 2)) * F t) := by
  have hmeas := (intervalIntegrable_iff.1 hF).aestronglyMeasurable
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun l t => c l * (s * √(1 - t ^ 2)) ^ (2 * l) * F t)
    (f := fun t => g (s * √(1 - t ^ 2)) * F t)
    (fun l t => |s| ^ (2 * l) / ((2 * l)! : ℝ) * |F t|)
    (fun l => ((Continuous.aestronglyMeasurable (by fun_prop)).mul hmeas))
    (fun l => Eventually.of_forall fun t _ => by
      have hs : √(1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : (|s| * √(1 - t ^ 2)) ^ (2 * l) ≤ |s| ^ (2 * l) :=
        pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (abs_nonneg s) hs) _
      calc |c l| * (|s| * √(1 - t ^ 2)) ^ (2 * l) * |F t|
          ≤ 1 / ((2 * l)! : ℝ) * |s| ^ (2 * l) * |F t| := by gcongr; exact hc l
        _ = _ := by ring)
    (Eventually.of_forall fun t _ => ((Real.hasSum_cosh |s|).mul_right |F t|).summable)
    (by
      have he : (fun t => ∑' l, |s| ^ (2 * l) / ((2 * l)! : ℝ) * |F t|) =
          fun t => Real.cosh |s| * |F t| := funext fun t =>
        ((Real.hasSum_cosh |s|).mul_right |F t|).tsum_eq
      rw [he]
      exact hF.abs.const_mul _)
    (Eventually.of_forall fun t _ => (hg _).mul_right (F t))
  convert key using 1
  funext l
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by norm_num)] at ht
  have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [mul_pow, pow_mul (√(1 - t ^ 2)), Real.sq_sqrt h0]
  ring

/-- `|rρ| ≤ r²/4 + ρ²`, so `cosh(rρ) ≤ e^{ρ²} e^{r²/4}`. -/
theorem cosh_mul_le_exp (r ρ : ℝ) :
    Real.cosh (r * ρ) ≤ Real.exp (ρ ^ 2) * Real.exp (r ^ 2 / 4) := by
  rw [← Real.exp_add, Real.cosh_eq]
  have h1 : r * ρ ≤ ρ ^ 2 + r ^ 2 / 4 := by nlinarith [sq_nonneg (r / 2 - ρ)]
  have h2 : -(r * ρ) ≤ ρ ^ 2 + r ^ 2 / 4 := by nlinarith [sq_nonneg (r / 2 + ρ)]
  have e1 := Real.exp_le_exp.2 h1
  have e2 := Real.exp_le_exp.2 h2
  linarith

/-- `r ↦ e^{−r²/2} r^N cosh(rρ)` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_sq_mul_pow_mul_cosh (N : ℕ) (ρ : ℝ) :
    IntegrableOn (fun r => Real.exp (-r ^ 2 / 2) * r ^ N * Real.cosh (r * ρ)) (Ioi 0) := by
  have hI := (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num)
    (s := (N : ℝ)) (by have := N.cast_nonneg (α := ℝ); linarith)).const_mul (Real.exp (ρ ^ 2))
  refine hI.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
  have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
  rw [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := cosh_mul_le_exp r ρ
  have hE : Real.exp (-r ^ 2 / 2) * Real.exp (r ^ 2 / 4) = Real.exp (-(1 / 4) * r ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  calc Real.exp (-r ^ 2 / 2) * r ^ N * Real.cosh (r * ρ)
      ≤ Real.exp (-r ^ 2 / 2) * r ^ N * (Real.exp (ρ ^ 2) * Real.exp (r ^ 2 / 4)) := by gcongr
    _ = Real.exp (ρ ^ 2) * (r ^ N * (Real.exp (-r ^ 2 / 2) * Real.exp (r ^ 2 / 4))) := by ring
    _ = _ := by rw [hE]

/-- **The radial–angular series**: for `g(s) = ∑ₗ cₗ s^{2ℓ}`, `|cₗ| ≤ 1/(2ℓ)!`, and `F` integrable
on `[−1, 1]`,
`∫₀^∞ e^{−r²/2} r^N ∫_{−1}^{1} g(rρ√(1 − t²)) F(t) dt dr
  = ∑ₗ cₗ ρ^{2ℓ} (∫₀^∞ e^{−r²/2} r^{2ℓ+N} dr) (∫_{−1}^{1} (1 − t²)^ℓ F(t) dt)`. -/
theorem hasSum_integral_Ioi_profile_series {c : ℕ → ℝ}
    (hc : ∀ l, |c l| ≤ 1 / ((2 * l)! : ℝ)) {g : ℝ → ℝ}
    (hg : ∀ s, HasSum (fun l => c l * s ^ (2 * l)) (g s))
    {F : ℝ → ℝ} (hF : IntervalIntegrable F volume (-1) 1) (N : ℕ) (ρ : ℝ) :
    HasSum (fun l => c l * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + N)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * F t)
      (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N *
        ∫ t in (-1 : ℝ)..1, g (r * ρ * √(1 - t ^ 2)) * F t) := by
  set a : ℕ → ℝ := fun l => ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * F t with ha
  set B : ℝ := ∫ t in (-1 : ℝ)..1, |F t| with hB
  have hev : ∀ (y : ℝ) (l : ℕ), 0 ≤ y ^ (2 * l) := fun y l => by rw [pow_mul]; positivity
  have key := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun l r => Real.exp (-r ^ 2 / 2) * r ^ N * (c l * (r * ρ) ^ (2 * l) * a l))
    (f := fun r => Real.exp (-r ^ 2 / 2) * r ^ N *
      ∫ t in (-1 : ℝ)..1, g (r * ρ * √(1 - t ^ 2)) * F t)
    (fun l r => Real.exp (-r ^ 2 / 2) * r ^ N * ((r * ρ) ^ (2 * l) / ((2 * l)! : ℝ) * B))
    (fun l => Continuous.aestronglyMeasurable (by fun_prop))
    (fun l => (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => by
      have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (pow_nonneg hr0 N),
        abs_of_nonneg (hev _ l)]
      have hal : |a l| ≤ B := abs_integral_one_sub_sq_pow_mul_le hF l
      have hcl := hc l
      have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hal
      have hrl := hev (r * ρ) l
      calc Real.exp (-r ^ 2 / 2) * r ^ N * (|c l| * (r * ρ) ^ (2 * l) * |a l|)
          ≤ Real.exp (-r ^ 2 / 2) * r ^ N * (1 / ((2 * l)! : ℝ) * (r * ρ) ^ (2 * l) * B) := by
            gcongr
        _ = _ := by ring))
    (Eventually.of_forall fun r =>
      (((Real.hasSum_cosh (r * ρ)).mul_right B).mul_left _).summable)
    (by
      have he : (fun r => ∑' l, Real.exp (-r ^ 2 / 2) * r ^ N *
          ((r * ρ) ^ (2 * l) / ((2 * l)! : ℝ) * B)) =
          fun r => B * (Real.exp (-r ^ 2 / 2) * r ^ N * Real.cosh (r * ρ)) := funext fun r => by
        rw [(((Real.hasSum_cosh (r * ρ)).mul_right B).mul_left _).tsum_eq]; ring
      rw [he]
      exact (integrableOn_exp_neg_sq_mul_pow_mul_cosh N ρ).const_mul B)
    (Eventually.of_forall fun r =>
      (hasSum_intervalIntegral_profile_series hc hg hF (r * ρ)).mul_left _)
  convert key using 1
  funext l
  have hpt : ∀ r, Real.exp (-r ^ 2 / 2) * r ^ N * (c l * (r * ρ) ^ (2 * l) * a l) =
      (c l * ρ ^ (2 * l) * a l) * (Real.exp (-r ^ 2 / 2) * r ^ (2 * l + N)) := fun r => by
    rw [mul_pow, pow_add]; ring
  simp only [hpt]
  rw [integral_const_mul]
  ring

/-- `r ↦ e^{−r²/2} r^N ∫_{−1}^{1} u(r, t) H(t) dt` is integrable on `(0, ∞)` for `u` continuous with
`|u| ≤ 1` on `ℝ × [−1, 1]` and `H` integrable on `[−1, 1]`. -/
theorem integrableOn_exp_mul_pow_mul_intervalIntegral {u : ℝ → ℝ → ℝ}
    (hu : Continuous (Function.uncurry u)) (hu1 : ∀ r t, t ∈ Icc (-1 : ℝ) 1 → |u r t| ≤ 1)
    {H : ℝ → ℝ} (hH : IntervalIntegrable H volume (-1) 1) (N : ℕ) :
    IntegrableOn (fun r => Real.exp (-r ^ 2 / 2) * r ^ N * ∫ t in (-1 : ℝ)..1, u r t * H t)
      (Ioi 0) := by
  have hmeas := (intervalIntegrable_iff.1 hH).aestronglyMeasurable
  have hcont : Continuous fun r => ∫ t in (-1 : ℝ)..1, u r t * H t := by
    refine intervalIntegral.continuous_of_dominated_interval (bound := fun t => |H t|)
      (fun r => ((hu.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
        ).mul hmeas) (fun r => Eventually.of_forall fun t ht => ?_) hH.abs
      (Eventually.of_forall fun t _ =>
        (hu.comp (Continuous.prodMk continuous_id continuous_const)).mul continuous_const)
    rw [Set.uIoc_of_le (by norm_num)] at ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hu1 r t (Ioc_subset_Icc_self ht))
  set B : ℝ := ∫ t in (-1 : ℝ)..1, |H t|
  have hb : ∀ r, |∫ t in (-1 : ℝ)..1, u r t * H t| ≤ B := fun r => by
    refine (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans ?_
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ hH.abs fun t ht => ?_
    · exact (hH.continuousOn_mul (g := fun t => u r t)
        ((hu.comp (Continuous.prodMk continuous_const continuous_id)).continuousOn)).abs
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hu1 r t ht)
  have hI := (integrableOn_exp_neg_sq_mul_pow_mul_cosh N 0).const_mul B
  refine hI.mono' (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
  have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
    abs_of_nonneg (pow_nonneg hr0 N), mul_zero, Real.cosh_zero, mul_one, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hb r) (by positivity)

/-! ## Kummer's function and the Pochhammer symbols -/

/-- `₁F₁(0; b; z) = 1`. -/
theorem kummerM_zero_left (b z : ℝ) : kummerM 0 b z = 1 := by
  rw [kummerM, tsum_eq_single 0 fun n hn => by simp [hn]]
  simp

/-- `(n + 1)_j = (n + j)!/n!`. -/
theorem ascPochhammer_eval_nat_add_one (n j : ℕ) :
    (ascPochhammer ℝ j).eval ((n : ℝ) + 1) * (n ! : ℝ) = ((n + j) ! : ℝ) := by
  have h := Nat.factorial_mul_ascFactorial n j
  rw [← Nat.cast_add_one, ascPochhammer_nat_eq_natCast_ascFactorial]
  rw [← h]; push_cast; ring

/-- `(2j + 1)! = 4ʲ j! (3/2)_j`. -/
theorem factorial_two_mul_add_one_eq (j : ℕ) :
    (((2 * j + 1) ! : ℕ) : ℝ) = 4 ^ j * (j ! : ℝ) * (ascPochhammer ℝ j).eval (3 / 2) := by
  have h := ascPochhammer_eval_two_mul 1 j
  rw [show 2 * (1 : ℝ) = 2 by norm_num, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
    ascPochhammer_eval_one] at h
  have h2 := ascPochhammer_eval_nat_add_one 1 (2 * j)
  rw [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num, Nat.factorial_one, Nat.cast_one, mul_one,
    show 1 + 2 * j = 2 * j + 1 by ring] at h2
  rw [← h2, h]

/-- **The Kummer normal form of the coefficients**: for `p, q > 0`,
`(p)_j (q)_{j+n} (−1)ⁿ/((q)_j (p)_{j+n} 2ⁿ n!) = (q + j)_n/((p + j)_n n!) (−1/2)ⁿ`. -/
theorem kummer_coeff_normal_form {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (j n : ℕ) :
    (ascPochhammer ℝ j).eval p * (ascPochhammer ℝ (j + n)).eval q * (-1) ^ n /
        ((ascPochhammer ℝ j).eval q * (ascPochhammer ℝ (j + n)).eval p * 2 ^ n * (n ! : ℝ)) =
      (ascPochhammer ℝ n).eval (q + j) / ((ascPochhammer ℝ n).eval (p + j) * (n ! : ℝ)) *
        (-1 / 2) ^ n := by
  rw [ascPochhammer_eval_add, ascPochhammer_eval_add]
  have h1 := (ascPochhammer_pos j p hp).ne'
  have h2 := (ascPochhammer_pos j q hq).ne'
  have h3 := (ascPochhammer_pos n (p + j) (by positivity)).ne'
  have h4 : (n ! : ℝ) ≠ 0 := by positivity
  rw [div_pow]
  field_simp

/-! ## The coefficients of the series of p. 9 -/

/-- `k!(m − 3)!/(k + m − 3)! = j! (1/2)_j/(((m − 2)/2)_j ((m − 1)/2)_j)` for `k = 2j`, `m ≥ 3`. -/
theorem factorial_ratio_two_mul {m : ℕ} (hm : 3 ≤ m) (j : ℕ) :
    (((2 * j) ! * (m - 3) ! : ℕ) : ℝ) / ((2 * j + m - 3) ! : ℝ) =
      (j ! : ℝ) * (ascPochhammer ℝ j).eval (1 / 2) /
        ((ascPochhammer ℝ j).eval (((m : ℝ) - 2) / 2) *
          (ascPochhammer ℝ j).eval (((m : ℝ) - 1) / 2)) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h := Nat.factorial_mul_ascFactorial' (m - 2) (2 * j) (by omega)
  rw [show m - 2 - 1 = m - 3 by omega, show m - 2 + 2 * j - 1 = 2 * j + m - 3 by omega] at h
  have hA : (((m - 2).ascFactorial (2 * j) : ℕ) : ℝ) =
      (ascPochhammer ℝ (2 * j)).eval ((m : ℝ) - 2) := by
    rw [← ascPochhammer_nat_eq_natCast_ascFactorial, Nat.cast_sub (by omega : 2 ≤ m)]
    push_cast; ring_nf
  have h2 := ascPochhammer_eval_two_mul (((m : ℝ) - 2) / 2) j
  rw [show 2 * (((m : ℝ) - 2) / 2) = (m : ℝ) - 2 by ring,
    show ((m : ℝ) - 2) / 2 + 1 / 2 = ((m : ℝ) - 1) / 2 by ring] at h2
  rw [← h, Nat.cast_mul, Nat.cast_mul, hA, h2, factorial_two_mul_eq]
  have h3 := (ascPochhammer_pos j (((m : ℝ) - 2) / 2) (by linarith)).ne'
  have h4 := (ascPochhammer_pos j (((m : ℝ) - 1) / 2) (by linarith)).ne'
  have h5 : (((m - 3) ! : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- `k!(m − 2)!/(k + m − 2)! = j! (3/2)_j/((m − 1)(m/2)_j ((m + 1)/2)_j)` for `k = 2j + 1`,
`m ≥ 3`. -/
theorem factorial_ratio_two_mul_add_one {m : ℕ} (hm : 3 ≤ m) (j : ℕ) :
    (((2 * j + 1) ! * (m - 2) ! : ℕ) : ℝ) / ((2 * j + 1 + m - 2) ! : ℝ) =
      (j ! : ℝ) * (ascPochhammer ℝ j).eval (3 / 2) /
        (((m : ℝ) - 1) * (ascPochhammer ℝ j).eval ((m : ℝ) / 2) *
          (ascPochhammer ℝ j).eval (((m : ℝ) + 1) / 2)) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h := Nat.factorial_mul_ascFactorial' (m - 1) (2 * j + 1) (by omega)
  rw [show m - 1 - 1 = m - 2 by omega, show m - 1 + (2 * j + 1) - 1 = 2 * j + 1 + m - 2 by omega]
    at h
  have hA : (((m - 1).ascFactorial (2 * j + 1) : ℕ) : ℝ) =
      ((m : ℝ) - 1) * (ascPochhammer ℝ (2 * j)).eval (m : ℝ) := by
    rw [← ascPochhammer_nat_eq_natCast_ascFactorial, Nat.cast_sub (by omega : 1 ≤ m),
      ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
    push_cast; ring_nf
  have h2 := ascPochhammer_eval_two_mul ((m : ℝ) / 2) j
  rw [show 2 * ((m : ℝ) / 2) = (m : ℝ) by ring,
    show (m : ℝ) / 2 + 1 / 2 = ((m : ℝ) + 1) / 2 by ring] at h2
  rw [← h, Nat.cast_mul, Nat.cast_mul, hA, h2, factorial_two_mul_add_one_eq]
  have h3 := (ascPochhammer_pos j ((m : ℝ) / 2) (by linarith)).ne'
  have h4 := (ascPochhammer_pos j (((m : ℝ) + 1) / 2) (by linarith)).ne'
  have h5 : (((m - 2) ! : ℕ) : ℝ) ≠ 0 := by positivity
  have h6 : (m : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- `π^{(m−1)/2} √π (2π)^{−m/2} 2^{m/2} = 1`. -/
theorem pi_rpow_mul_sqrt_mul_two_pi_rpow_neg (M : ℝ) :
    π ^ ((M - 1) / 2) * √π * (2 * π) ^ (-(M / 2)) * 2 ^ (M / 2) = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add pi_pos, show (M - 1) / 2 + 1 / 2 = M / 2 by ring,
    Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) pi_pos.le]
  have h1 : (0 : ℝ) < 2 ^ (M / 2) := by positivity
  have h2 : (0 : ℝ) < π ^ (M / 2) := by positivity
  field_simp

/-- **The coefficients of the even series** [BDeSS10b, p. 9]: for `k = 2j`, `m ≥ 3`, `ℓ = j + n`,
`α = (2ℓ + m − 3)/2`, `λ = (m − 2)/2`, the `ℓ`-th term of `k!(m − 3)!/(k + m − 3)! A_{m−1}
(2π)^{−m/2} ∑ (−1)^ℓ/(2ℓ)! ρ^{2ℓ} (∫₀^∞ e^{−r²/2} r^{2ℓ+k+m−1}) (∫ (1 − t²)^α C_k^λ)`, the integrals
in closed form, has coefficient `((k + m − 1)/2)_n/(((k + 1)/2)_n n!) (−1/2)ⁿ` of `ρ^{k+2n}`. -/
theorem cylSpectrum_even_coeff {m : ℕ} (hm : 3 ≤ m) (j n : ℕ) :
    (((2 * j) ! * (m - 3) ! : ℕ) : ℝ) / ((2 * j + m - 3) ! : ℝ) *
        (2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2)) * (2 * π) ^ (-((m : ℝ) / 2)) *
      ((-1) ^ (j + n) / ((2 * (j + n)) ! : ℝ) *
        (2 ^ (((j + n : ℕ) : ℝ) + j + (m : ℝ) / 2 - 1) *
          Gamma (((j + n : ℕ) : ℝ) + j + (m : ℝ) / 2)) *
        (√π * Gamma ((2 * ((j + n : ℕ) : ℝ) + m - 3) / 2 + 1) *
          (ascPochhammer ℝ j).eval (((m : ℝ) - 2) / 2) * (-1) ^ j *
          (ascPochhammer ℝ j).eval ((2 * ((j + n : ℕ) : ℝ) + m - 3) / 2 - ((m : ℝ) - 2) / 2 +
            3 / 2 - j) /
          ((j ! : ℝ) * Gamma ((2 * ((j + n : ℕ) : ℝ) + m - 3) / 2 + 3 / 2 + j)))) =
      (ascPochhammer ℝ n).eval (((m : ℝ) - 1) / 2 + j) /
        ((ascPochhammer ℝ n).eval (1 / 2 + (j : ℝ)) * (n ! : ℝ)) * (-1 / 2) ^ n := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hu : 0 < ((m : ℝ) - 1) / 2 := by linarith
  have hα1 : (2 * ((j + n : ℕ) : ℝ) + m - 3) / 2 + 1 = ((m : ℝ) - 1) / 2 + ((j + n : ℕ) : ℝ) := by
    push_cast; ring
  have hαc : (2 * ((j + n : ℕ) : ℝ) + m - 3) / 2 - ((m : ℝ) - 2) / 2 + 3 / 2 - j =
      (n : ℝ) + 1 := by push_cast; ring
  have hαx : (2 * ((j + n : ℕ) : ℝ) + m - 3) / 2 + 3 / 2 + j =
      ((j + n : ℕ) : ℝ) + j + (m : ℝ) / 2 := by push_cast; ring
  have hfn := ascPochhammer_eval_nat_add_one n j
  have hπ := pi_rpow_mul_sqrt_mul_two_pi_rpow_neg (m : ℝ)
  have hx : (0 : ℝ) < ((j + n : ℕ) : ℝ) + j + (m : ℝ) / 2 := by positivity
  have hG := (Real.Gamma_pos_of_pos hx).ne'
  have hGu := (Real.Gamma_pos_of_pos hu).ne'
  have hsq : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  have hp1 := (ascPochhammer_pos j (1 / 2 : ℝ) (by norm_num)).ne'
  have hp2 := (ascPochhammer_pos j (((m : ℝ) - 2) / 2) (by linarith)).ne'
  have hp3 := (ascPochhammer_pos j (((m : ℝ) - 1) / 2) hu).ne'
  have hp4 := (ascPochhammer_pos (j + n) (1 / 2 : ℝ) (by norm_num)).ne'
  have hp5 := (ascPochhammer_pos (j + n) (((m : ℝ) - 1) / 2) hu).ne'
  have hfj : (j ! : ℝ) ≠ 0 := by positivity
  have hfn' : (n ! : ℝ) ≠ 0 := by positivity
  have hfl : ((j + n) ! : ℝ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (((j + n : ℕ) : ℝ) + j + (m : ℝ) / 2 - 1) =
      2 ^ j * 2 ^ n * 2 ^ j * 2 ^ ((m : ℝ) / 2) / 2 := by
    rw [Real.rpow_sub_one two_ne_zero, Real.rpow_add two_pos, Real.rpow_add two_pos,
      Real.rpow_natCast, Real.rpow_natCast, pow_add]
  have h4 : (4 : ℝ) ^ (j + n) = 2 ^ j * 2 ^ n * (2 ^ j * 2 ^ n) := by
    rw [← pow_add, ← mul_pow]; norm_num
  have hc : (2 * π) ^ (-((m : ℝ) / 2)) =
      1 / (π ^ (((m : ℝ) - 1) / 2) * √π * 2 ^ ((m : ℝ) / 2)) := by
    rw [eq_div_iff (by positivity)]; linear_combination hπ
  rw [hα1, hαc, hαx, Gamma_add_nat_eq_ascPochhammer_mul hu, factorial_ratio_two_mul hm,
    factorial_two_mul_eq, h2, h4, hc, ← kummer_coeff_normal_form (by norm_num : (0 : ℝ) < 1 / 2) hu,
    show ((ascPochhammer ℝ j).eval ((n : ℝ) + 1)) = ((n + j) ! : ℝ) / (n ! : ℝ) by
      rw [← hfn]; field_simp, pow_add, add_comm n j]
  rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> field_simp

/-- **The coefficients of the odd series** [BDeSS10b, p. 10]: for `k = 2j + 1`, `m ≥ 3`,
`ℓ = j + n`, `α = (m − 1)/2 + ℓ`, the `ℓ`-th term of `k!(m − 2)!/(k + m − 2)! A_{m−1}
(2π)^{−m/2} ∑ (−1)^ℓ/(2ℓ + 1)! ρ^{2ℓ} (∫₀^∞ e^{−r²/2} r^{2ℓ+k+m}) (∫ (1 − t²)^α C_{k−1}^{m/2})`, the
integrals in closed form, has coefficient `((k + m)/2)_n/(((k + 2)/2)_n n!) (−1/2)ⁿ` of
`ρ^{2ℓ}`. -/
theorem cylSpectrum_odd_coeff {m : ℕ} (hm : 3 ≤ m) (j n : ℕ) :
    (((2 * j + 1) ! * (m - 2) ! : ℕ) : ℝ) / ((2 * j + 1 + m - 2) ! : ℝ) *
        (2 * π ^ (((m : ℝ) - 1) / 2) / Gamma (((m : ℝ) - 1) / 2)) * (2 * π) ^ (-((m : ℝ) / 2)) *
      ((-1) ^ (j + n) / ((2 * (j + n) + 1) ! : ℝ) *
        (2 ^ (((j + n : ℕ) : ℝ) + j + 1 + (m : ℝ) / 2 - 1) *
          Gamma (((j + n : ℕ) : ℝ) + j + 1 + (m : ℝ) / 2)) *
        (√π * Gamma (((m : ℝ) - 1) / 2 + ((j + n : ℕ) : ℝ) + 1) *
          (ascPochhammer ℝ j).eval ((m : ℝ) / 2) * (-1) ^ j *
          (ascPochhammer ℝ j).eval (((m : ℝ) - 1) / 2 + ((j + n : ℕ) : ℝ) - (m : ℝ) / 2 +
            3 / 2 - j) /
          ((j ! : ℝ) * Gamma (((m : ℝ) - 1) / 2 + ((j + n : ℕ) : ℝ) + 3 / 2 + j)))) =
      (ascPochhammer ℝ n).eval (((m : ℝ) + 1) / 2 + j) /
        ((ascPochhammer ℝ n).eval (3 / 2 + (j : ℝ)) * (n ! : ℝ)) * (-1 / 2) ^ n := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hu : 0 < ((m : ℝ) - 1) / 2 := by linarith
  have hv : 0 < ((m : ℝ) + 1) / 2 := by linarith
  have hα1 : ((m : ℝ) - 1) / 2 + ((j + n : ℕ) : ℝ) + 1 =
      ((m : ℝ) + 1) / 2 + ((j + n : ℕ) : ℝ) := by ring
  have hαc : ((m : ℝ) - 1) / 2 + ((j + n : ℕ) : ℝ) - (m : ℝ) / 2 + 3 / 2 - j =
      (n : ℝ) + 1 := by push_cast; ring
  have hαx : ((m : ℝ) - 1) / 2 + ((j + n : ℕ) : ℝ) + 3 / 2 + j =
      ((j + n : ℕ) : ℝ) + j + 1 + (m : ℝ) / 2 := by ring
  have hv1 : ((m : ℝ) + 1) / 2 = ((m : ℝ) - 1) / 2 + 1 := by ring
  have hfn := ascPochhammer_eval_nat_add_one n j
  have hπ := pi_rpow_mul_sqrt_mul_two_pi_rpow_neg (m : ℝ)
  have hx : (0 : ℝ) < ((j + n : ℕ) : ℝ) + j + 1 + (m : ℝ) / 2 := by positivity
  have hG := (Real.Gamma_pos_of_pos hx).ne'
  have hGu := (Real.Gamma_pos_of_pos hu).ne'
  have hsq : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  have hp1 := (ascPochhammer_pos j (3 / 2 : ℝ) (by norm_num)).ne'
  have hp2 := (ascPochhammer_pos j ((m : ℝ) / 2) (by linarith)).ne'
  have hp3 := (ascPochhammer_pos j (((m : ℝ) + 1) / 2) hv).ne'
  have hp4 := (ascPochhammer_pos (j + n) (3 / 2 : ℝ) (by norm_num)).ne'
  have hp5 := (ascPochhammer_pos (j + n) (((m : ℝ) + 1) / 2) hv).ne'
  have hfj : (j ! : ℝ) ≠ 0 := by positivity
  have hfn' : (n ! : ℝ) ≠ 0 := by positivity
  have hfl : ((j + n) ! : ℝ) ≠ 0 := by positivity
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (2 : ℝ) ^ (((j + n : ℕ) : ℝ) + j + 1 + (m : ℝ) / 2 - 1) =
      2 ^ j * 2 ^ n * 2 ^ j * 2 ^ ((m : ℝ) / 2) := by
    rw [show ((j + n : ℕ) : ℝ) + j + 1 + (m : ℝ) / 2 - 1 = ((j + n : ℕ) : ℝ) + j + (m : ℝ) / 2 by
      ring, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_natCast,
      pow_add]
  have h4 : (4 : ℝ) ^ (j + n) = 2 ^ j * 2 ^ n * (2 ^ j * 2 ^ n) := by
    rw [← pow_add, ← mul_pow]; norm_num
  have hc : (2 * π) ^ (-((m : ℝ) / 2)) =
      1 / (π ^ (((m : ℝ) - 1) / 2) * √π * 2 ^ ((m : ℝ) / 2)) := by
    rw [eq_div_iff (by positivity)]; linear_combination hπ
  rw [hα1, hαc, hαx, Gamma_add_nat_eq_ascPochhammer_mul hv, hv1,
    Real.Gamma_add_one hu.ne', factorial_ratio_two_mul_add_one hm,
    factorial_two_mul_add_one_eq, h2, h4, hc, ← hv1,
    ← kummer_coeff_normal_form (by norm_num : (0 : ℝ) < 3 / 2) hv,
    show ((ascPochhammer ℝ j).eval ((n : ℝ) + 1)) = ((n + j) ! : ℝ) / (n ! : ℝ) by
      rw [← hfn]; field_simp, pow_add, add_comm n j]
  rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> field_simp

/-- **The coefficients of the series of p. 9 in the paper's form**: for `k = 2j`, `m ≥ 3`,
`ℓ = j + n`, `2^{k/2}√π/(Γ((1 − k)/2) Γ((k + m − 1)/2)) (−1)^ℓ 2^ℓ ℓ! Γ((2ℓ + m − 1)/2)/((2ℓ)!
Γ((2ℓ + 2 − k)/2)) = ((k + m − 1)/2)_n/(((k + 1)/2)_n n!) (−1/2)ⁿ`, by `Γ(1/2 − j)(−1)ʲ(1/2)_j = √π`
and `(2ℓ)! = 4^ℓ ℓ! (1/2)_ℓ`. -/
theorem cylSpectrum_even_series_coeff {m : ℕ} (hm : 3 ≤ m) (j n : ℕ) :
    2 ^ (((2 * j : ℕ) : ℝ) / 2) * √π /
        (Gamma ((1 - ((2 * j : ℕ) : ℝ)) / 2) * Gamma ((((2 * j : ℕ) : ℝ) + m - 1) / 2)) *
      ((-1) ^ (j + n) * 2 ^ (j + n) * ((j + n) ! : ℝ) *
        Gamma ((2 * ((j + n : ℕ) : ℝ) + m - 1) / 2) /
        (((2 * (j + n)) ! : ℝ) * Gamma ((2 * ((j + n : ℕ) : ℝ) + 2 - ((2 * j : ℕ) : ℝ)) / 2))) =
      (ascPochhammer ℝ n).eval (((m : ℝ) - 1) / 2 + j) /
        ((ascPochhammer ℝ n).eval (1 / 2 + (j : ℝ)) * (n ! : ℝ)) * (-1 / 2) ^ n := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hu : 0 < ((m : ℝ) - 1) / 2 := by linarith
  have e1 : ((2 * j : ℕ) : ℝ) / 2 = (j : ℝ) := by push_cast; ring
  have e2 : (1 - ((2 * j : ℕ) : ℝ)) / 2 = 1 / 2 - (j : ℝ) := by push_cast; ring
  have e3 : (((2 * j : ℕ) : ℝ) + m - 1) / 2 = ((m : ℝ) - 1) / 2 + (j : ℝ) := by push_cast; ring
  have e4 : (2 * ((j + n : ℕ) : ℝ) + m - 1) / 2 = ((m : ℝ) - 1) / 2 + ((j + n : ℕ) : ℝ) := by
    push_cast; ring
  have e5 : (2 * ((j + n : ℕ) : ℝ) + 2 - ((2 * j : ℕ) : ℝ)) / 2 = (n : ℝ) + 1 := by
    push_cast; ring
  have hΓ := Gamma_one_half_sub_nat_mul j
  have hsq : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  have hGu := (Real.Gamma_pos_of_pos hu).ne'
  have hp1 := (ascPochhammer_pos j (1 / 2 : ℝ) (by norm_num)).ne'
  have hp3 := (ascPochhammer_pos j (((m : ℝ) - 1) / 2) hu).ne'
  have hp4 := (ascPochhammer_pos (j + n) (1 / 2 : ℝ) (by norm_num)).ne'
  have hfn' : (n ! : ℝ) ≠ 0 := by positivity
  have hfl : ((j + n) ! : ℝ) ≠ 0 := by positivity
  have hs : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  have hΓ' : Gamma (1 / 2 - (j : ℝ)) = √π / ((-1) ^ j * (ascPochhammer ℝ j).eval (1 / 2)) := by
    rw [eq_div_iff (mul_ne_zero hs hp1), hΓ]
  have h4 : (4 : ℝ) ^ (j + n) = 2 ^ j * 2 ^ n * (2 ^ j * 2 ^ n) := by
    rw [← pow_add, ← mul_pow]; norm_num
  rw [e1, e2, e3, e4, e5, Real.rpow_natCast, hΓ', Gamma_add_nat_eq_ascPochhammer_mul hu,
    Gamma_add_nat_eq_ascPochhammer_mul hu, Real.Gamma_nat_eq_factorial,
    factorial_two_mul_eq, h4, ← kummer_coeff_normal_form (by norm_num : (0 : ℝ) < 1 / 2) hu,
    pow_add, pow_add]
  rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] <;> field_simp

/-- **The coefficients of the `x P` series** [BDeSS10b, p. 10]: with `a = (m − 1)/2 + j`,
`b = 1/2 + j`,
`(a)_n/((b)_n n!) zⁿ (1 + (m − 2)/(2(j + n) + 1)) = (a/b) (a + 1)_n/((b + 1)_n n!) zⁿ`,
since `1 + (m − 2)/(2(b + n)) = (a + n)/(b + n)`. -/
theorem kummer_coeff_add_sinc {m : ℕ} (hm : 2 ≤ m) (j n : ℕ) (z : ℝ) :
    (ascPochhammer ℝ n).eval (((m : ℝ) - 1) / 2 + j) /
        ((ascPochhammer ℝ n).eval (1 / 2 + (j : ℝ)) * (n ! : ℝ)) * z ^ n +
      ((m : ℝ) - 2) / (2 * ((j + n : ℕ) : ℝ) + 1) *
        ((ascPochhammer ℝ n).eval (((m : ℝ) - 1) / 2 + j) /
          ((ascPochhammer ℝ n).eval (1 / 2 + (j : ℝ)) * (n ! : ℝ)) * z ^ n) =
      (((m : ℝ) - 1) / 2 + j) / (1 / 2 + (j : ℝ)) *
        ((ascPochhammer ℝ n).eval (((m : ℝ) - 1) / 2 + j + 1) /
          ((ascPochhammer ℝ n).eval (1 / 2 + (j : ℝ) + 1) * (n ! : ℝ)) * z ^ n) := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 < 1 / 2 + (j : ℝ) := by positivity
  have hsucc : ∀ y : ℝ, (ascPochhammer ℝ n).eval y * (y + n) =
      y * (ascPochhammer ℝ n).eval (y + 1) := fun y => by
    rw [← ascPochhammer_succ_eval, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add,
      eval_X, eval_one]
  have ha0 : ((m : ℝ) - 1) / 2 + j ≠ 0 := by have := j.cast_nonneg (α := ℝ); linarith
  have ha1 : (m : ℝ) - 1 + 2 * j ≠ 0 := by have := j.cast_nonneg (α := ℝ); linarith
  have h1 : (ascPochhammer ℝ n).eval (((m : ℝ) - 1) / 2 + j + 1) =
      (ascPochhammer ℝ n).eval (((m : ℝ) - 1) / 2 + j) * (((m : ℝ) - 1) / 2 + j + n) /
        (((m : ℝ) - 1) / 2 + j) := by
    rw [eq_div_iff ha0, hsucc]; ring
  have h2 : (ascPochhammer ℝ n).eval (1 / 2 + (j : ℝ) + 1) =
      (ascPochhammer ℝ n).eval (1 / 2 + (j : ℝ)) * (1 / 2 + (j : ℝ) + n) / (1 / 2 + (j : ℝ)) := by
    rw [eq_div_iff hb.ne', hsucc]; ring
  have hp := (ascPochhammer_pos n (1 / 2 + (j : ℝ)) hb).ne'
  rw [h1, h2]
  generalize (ascPochhammer ℝ n).eval (((m : ℝ) - 1) / 2 + j) = A at *
  generalize (ascPochhammer ℝ n).eval (1 / 2 + (j : ℝ)) = B at *
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  have hbn : 1 / 2 + (j : ℝ) + n ≠ 0 := by positivity
  push_cast
  field_simp
  ring

end ClassicalAnalysis
