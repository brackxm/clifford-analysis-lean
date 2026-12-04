/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.KummerGammaSeries
public import ClassicalAnalysis.Sphere.Polar

/-!
# The one-dimensional integrals of the cylindrical Fourier spectrum

Clifford-free.  The radial and angular integrals that the cylindrical Fourier spectra of
[BDeSS08], [BDeSS10b] and [BDeSS09b, §6.3] reduce to, after the Funk–Hecke step:

* the radial integrals against the Gaussian: `∫₀^∞ e^{−r²/2} r^{N+2i} dr = 2ⁱ ((N + 1)/2)ᵢ
  ∫₀^∞ e^{−r²/2} rᴺ dr` (`integral_exp_mul_pow_add_two_mul`), and against a polynomial `q(r²)`,
  `∫₀^∞ e^{−r²/2} rᴺ q(r²) dr = [∑ᵢ qᵢ 2ⁱ ((N + 1)/2)ᵢ] ∫₀^∞ e^{−r²/2} rᴺ dr`
  (`integral_exp_mul_pow_mul_eval_eq`, with `radialFactor` of
  `SpecialFunctions/HypergeometricIntegrals`); the moments themselves are
  `integral_exp_mul_pow` (`Sphere/Polar`);
* [GR, p. 427, formula 4 with `u = 1`]: for `ν, μ > 0`,
  `∫₀¹ x^{2ν−1} (1 − x²)^{μ−1} cos(ax) dx = ½ Γ(μ) Γ(ν)/Γ(μ + ν) ₁F₂(ν; 1/2, ν + μ; −a²/4)`
  (`integral_rpow_mul_one_sub_sq_rpow_mul_cos`), and [GR, p. 426, formula 3 with `u = 1`]: for
  `ν > −1/2`, `μ > 0`, `∫₀¹ x^{2ν−1}(1 − x²)^{μ−1} sin(ax) dx = (a/2) Γ(μ)Γ(ν + 1/2)/Γ(μ + ν + 1/2)
  ₁F₂(ν + 1/2; 3/2, μ + ν + 1/2; −a²/4)` (`integral_rpow_mul_one_sub_sq_rpow_mul_sin`), the `cos`
  and `sinc` series integrated term by term against the Beta integral
  `integral_rpow_mul_one_sub_sq_rpow` (`Gegenbauer/Orthogonality`);
* the `sinc` integral against the Gegenbauer weight,
  `∫_{−1}^{1} sinc(a√(1 − t²)) (1 − t²)^β dt = √π Γ(β + 1)/Γ(β + 3/2) ₁F₂(β + 1; 3/2, β + 3/2; −a²/4)`
  (`integral_sinc_mul_sqrt_one_sub_sq_mul_rpow`), and the substitution `x = √(1 − t²)` with
  [GR, p. 427] (`intervalIntegral_cos_sqrt_one_sub_sq_substitution`);
* the radial and angular integrals of the Gaussian's spectrum (`gauss_series_integrals`), the
  radial moment `∫₀^∞ L_p^{m/2}(r²) e^{−r²/2} r^{m+1} dr` of [BDeSS09b, Proposition 6.5] at `ξ = 0`
  (`integral_generalizedLaguerre_mul_exp_mul_pow_odd`), and the `ℓ`-th terms of the even and odd
  series of [BDeSS09b, §6.3.3] with their integrals evaluated (`even_gamma_term`, `odd_gamma_term`).

Moved from `Transform/CylindricalFourierHermite.lean`, `CylindricalFourierOddRadial.lean`,
`CylindricalFourierKummer.lean` and `CylindricalFourierSeries.lean` (decision D26).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Finset Polynomial
open scoped Nat

namespace ClassicalAnalysis

variable {m : ℕ}

/-! ## The radial integrals -/

/-- `∫₀^∞ e^{−r²/2} r^{N+2i} dr = 2ⁱ ((N + 1)/2)ᵢ ∫₀^∞ e^{−r²/2} rᴺ dr`. -/
theorem integral_exp_mul_pow_add_two_mul (N i : ℕ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (N + 2 * i) =
      2 ^ i * (ascPochhammer ℝ i).eval (((N : ℝ) + 1) / 2) *
        ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N := by
  have hx : (0 : ℝ) < ((N : ℝ) + 1) / 2 := by positivity
  have hG := Gamma_add_nat_eq_ascPochhammer_mul hx i
  rw [integral_exp_mul_pow, integral_exp_mul_pow,
    show (((N + 2 * i : ℕ) : ℝ) + 1) / 2 = ((N : ℝ) + 1) / 2 + i by push_cast; ring, hG,
    show ((N : ℝ) + 1) / 2 + i - 1 = (((N : ℝ) + 1) / 2 - 1) + i by ring,
    Real.rpow_add two_pos, Real.rpow_natCast]
  ring

/-- **The radial integral against `q(r²)`**: `∫₀^∞ e^{−r²/2} rᴺ q(r²) dr
= [∑ᵢ qᵢ 2ⁱ ((N + 1)/2)ᵢ] ∫₀^∞ e^{−r²/2} rᴺ dr`. -/
theorem integral_exp_mul_pow_mul_eval_eq (N : ℕ) (q : ℝ[X]) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N * q.eval (r ^ 2) =
      radialFactor q (((N : ℝ) + 1) / 2) *
        ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N := by
  rw [integral_exp_mul_pow_mul_eval, radialFactor, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_exp_mul_pow_add_two_mul]
  ring

/-! ## [GR, pp. 426–427]: the `cos` and `sin` integrals -/

/-- **[GR, p. 427, formula 4 with `u = 1`]**: for `ν, μ > 0`,
`∫₀¹ x^{2ν−1} (1 − x²)^{μ−1} cos(ax) dx = ½ Γ(μ) Γ(ν)/Γ(μ + ν) ₁F₂(ν; 1/2, ν + μ; −a²/4)`, the
`cos` series integrated term by term against the Beta integrals
`∫₀¹ x^{2ν+2n−1} (1 − x²)^{μ−1} dx = Γ(ν + n) Γ(μ)/(2Γ(ν + n + μ))`. -/
theorem integral_rpow_mul_one_sub_sq_rpow_mul_cos {ν μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (a : ℝ) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * ν - 1) * (1 - x ^ 2) ^ (μ - 1) * Real.cos (a * x) =
      1 / 2 * (Gamma μ * Gamma ν / Gamma (μ + ν)) * hyp1F2 ν (1 / 2) (ν + μ) (-a ^ 2 / 4) := by
  rw [show 1 / 2 * (Gamma μ * Gamma ν / Gamma (μ + ν)) = Gamma μ * Gamma ν / (2 * Gamma (μ + ν)) by
    ring]
  set F : ℝ → ℝ := fun x => x ^ (2 * ν - 1) * (1 - x ^ 2) ^ (μ - 1) with hF
  have hFi : IntervalIntegrable F volume 0 1 :=
    intervalIntegrable_rpow_mul_one_sub_sq_rpow (by linarith) (by linarith)
  have hmeas := (intervalIntegrable_iff.1 hFi).aestronglyMeasurable
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun n x => F x * ((-1) ^ n * (a * x) ^ (2 * n) / ((2 * n)! : ℝ)))
    (f := fun x => F x * Real.cos (a * x))
    (fun n x => |F x| * (|a| ^ (2 * n) / ((2 * n)! : ℝ)))
    (fun n => hmeas.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun n => Eventually.of_forall fun x hx => by
      rw [uIoc_of_le zero_le_one] at hx
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
        Nat.abs_cast]
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_right (abs_nonneg a) ?_) _) (by positivity)
      rw [abs_of_pos hx.1]; exact hx.2)
    (Eventually.of_forall fun x _ => ((Real.hasSum_cosh |a|).mul_left |F x|).summable)
    (by
      have he : (fun x => ∑' n, |F x| * (|a| ^ (2 * n) / ((2 * n)! : ℝ))) =
          fun x => Real.cosh |a| * |F x| := funext fun x => by
        rw [((Real.hasSum_cosh |a|).mul_left |F x|).tsum_eq]; ring
      rw [he]
      exact hFi.abs.const_mul _)
    (Eventually.of_forall fun x _ =>
      ((Real.hasSum_cos (a * x)).mul_left (F x)).congr_fun fun n => by ring)
  have hT := (hasSum_hyp1F2 ν (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 < ν + μ)
    (-a ^ 2 / 4)).mul_left (Gamma μ * Gamma ν / (2 * Gamma (μ + ν)))
  refine key.unique (hT.congr_fun fun n => ?_)
  have hmom : ∫ x in (0 : ℝ)..1, F x * ((-1) ^ n * (a * x) ^ (2 * n) / ((2 * n)! : ℝ)) =
      (-1) ^ n * a ^ (2 * n) / ((2 * n)! : ℝ) *
        ∫ x in (0 : ℝ)..1, x ^ (2 * ν - 1 + (2 * n : ℕ)) * (1 - x ^ 2) ^ (μ - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rw [Real.rpow_add hx.1, Real.rpow_natCast, hF]
    ring
  have hB := integral_rpow_mul_one_sub_sq_rpow (β := 2 * ν - 1 + (2 * n : ℕ)) (γ := μ - 1)
    (by have := (2 * n : ℕ).cast_nonneg (α := ℝ); linarith) (by linarith)
  rw [show (2 * ν - 1 + ((2 * n : ℕ) : ℝ) + 1) / 2 = ν + n by push_cast; ring,
    show μ - 1 + 1 = μ by ring, show ν + n + (μ - 1) + 1 = ν + μ + n by ring] at hB
  have e1 := Gamma_add_nat_eq_ascPochhammer_mul hν n
  have e2 := Gamma_add_nat_eq_ascPochhammer_mul (x := ν + μ) (by linarith) n
  have hf := factorial_two_mul_eq n
  have hp1 := (ascPochhammer_pos n (1 / 2 : ℝ) (by norm_num)).ne'
  have hp2 := (ascPochhammer_pos n (ν + μ) (by linarith)).ne'
  have hG := (Gamma_pos_of_pos (by linarith : 0 < ν + μ)).ne'
  have hl : (n ! : ℝ) ≠ 0 := by positivity
  rw [hmom, hB, e1, e2, hf, show (-a ^ 2 / 4) ^ n = (-1) ^ n * a ^ (2 * n) / 4 ^ n by
    rw [pow_mul, div_pow, neg_pow], show μ + ν = ν + μ by ring]
  field_simp

/-- **[GR, p. 426, formula 3 with `u = 1`]** ([BDeSS09b, p. 94]): for `ν > −1/2`, `μ > 0`,
`∫₀¹ x^{2ν−1} (1 − x²)^{μ−1} sin(ax) dx = (a/2) Γ(μ)Γ(ν + 1/2)/Γ(μ + ν + 1/2)
₁F₂(ν + 1/2; 3/2, μ + ν + 1/2; −a²/4)`, i.e. `(a/2) B(μ, ν + 1/2) ₁F₂(…)`: the `sinc` series of
`sin(ax) = ax sinc(ax)` integrated term by term against the Beta integrals. -/
theorem integral_rpow_mul_one_sub_sq_rpow_mul_sin {ν μ : ℝ} (hν : -1 / 2 < ν) (hμ : 0 < μ)
    (a : ℝ) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * ν - 1) * (1 - x ^ 2) ^ (μ - 1) * Real.sin (a * x) =
      a / 2 * (Gamma μ * Gamma (ν + 1 / 2) / Gamma (μ + ν + 1 / 2)) *
        hyp1F2 (ν + 1 / 2) (3 / 2) (μ + ν + 1 / 2) (-a ^ 2 / 4) := by
  set F : ℝ → ℝ := fun x => x ^ (2 * ν) * (1 - x ^ 2) ^ (μ - 1) with hF
  have hFi : IntervalIntegrable F volume 0 1 :=
    intervalIntegrable_rpow_mul_one_sub_sq_rpow (by linarith) (by linarith)
  have hmeas := (intervalIntegrable_iff.1 hFi).aestronglyMeasurable
  have hre : ∫ x in (0 : ℝ)..1, x ^ (2 * ν - 1) * (1 - x ^ 2) ^ (μ - 1) * Real.sin (a * x) =
      a * ∫ x in (0 : ℝ)..1, F x * Real.sinc (a * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    have hx2 : x ^ (2 * ν - 1) * x = x ^ (2 * ν) := by
      rw [← Real.rpow_add_one hx.1.ne', sub_add_cancel]
    rw [← sinc_mul_self (a * x), hF]
    simp only
    rw [← hx2]
    ring
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun n x => F x * ((-1) ^ n * (a * x) ^ (2 * n) / ((2 * n + 1)! : ℝ)))
    (f := fun x => F x * Real.sinc (a * x))
    (fun n x => |F x| * (|a| ^ (2 * n) / ((2 * n)! : ℝ)))
    (fun n => hmeas.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun n => Eventually.of_forall fun x hx => by
      rw [uIoc_of_le zero_le_one] at hx
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
        Nat.abs_cast]
      refine div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_right (abs_nonneg a) ?_) _) (by positivity)
        (by exact_mod_cast Nat.factorial_le (Nat.le_succ _))
      rw [abs_of_pos hx.1]; exact hx.2)
    (Eventually.of_forall fun x _ => ((Real.hasSum_cosh |a|).mul_left |F x|).summable)
    (by
      have he : (fun x => ∑' n, |F x| * (|a| ^ (2 * n) / ((2 * n)! : ℝ))) =
          fun x => Real.cosh |a| * |F x| := funext fun x => by
        rw [((Real.hasSum_cosh |a|).mul_left |F x|).tsum_eq]; ring
      rw [he]
      exact hFi.abs.const_mul _)
    (Eventually.of_forall fun x _ =>
      ((hasSum_sinc (a * x)).mul_left (F x)).congr_fun fun n => by ring)
  have hT := (hasSum_hyp1F2 (ν + 1 / 2) (by norm_num : (0 : ℝ) < 3 / 2)
    (by linarith : 0 < μ + ν + 1 / 2) (-a ^ 2 / 4)).mul_left
      (Gamma μ * Gamma (ν + 1 / 2) / (2 * Gamma (μ + ν + 1 / 2)))
  rw [hre, show a / 2 * (Gamma μ * Gamma (ν + 1 / 2) / Gamma (μ + ν + 1 / 2)) *
      hyp1F2 (ν + 1 / 2) (3 / 2) (μ + ν + 1 / 2) (-a ^ 2 / 4) =
      a * (Gamma μ * Gamma (ν + 1 / 2) / (2 * Gamma (μ + ν + 1 / 2)) *
        hyp1F2 (ν + 1 / 2) (3 / 2) (μ + ν + 1 / 2) (-a ^ 2 / 4)) by ring]
  congr 1
  refine key.unique (hT.congr_fun fun n => ?_)
  have hmom : ∫ x in (0 : ℝ)..1, F x * ((-1) ^ n * (a * x) ^ (2 * n) / ((2 * n + 1)! : ℝ)) =
      (-1) ^ n * a ^ (2 * n) / ((2 * n + 1)! : ℝ) *
        ∫ x in (0 : ℝ)..1, x ^ (2 * ν + (2 * n : ℕ)) * (1 - x ^ 2) ^ (μ - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rw [Real.rpow_add hx.1, Real.rpow_natCast, hF]
    ring
  have hB := integral_rpow_mul_one_sub_sq_rpow (β := 2 * ν + (2 * n : ℕ)) (γ := μ - 1)
    (by have := (2 * n : ℕ).cast_nonneg (α := ℝ); linarith) (by linarith)
  rw [show (2 * ν + ((2 * n : ℕ) : ℝ) + 1) / 2 = ν + 1 / 2 + n by push_cast; ring,
    show μ - 1 + 1 = μ by ring,
    show ν + 1 / 2 + n + (μ - 1) + 1 = μ + ν + 1 / 2 + n by ring] at hB
  have e1 := Gamma_add_nat_eq_ascPochhammer_mul (x := ν + 1 / 2) (by linarith) n
  have e2 := Gamma_add_nat_eq_ascPochhammer_mul (x := μ + ν + 1 / 2) (by linarith) n
  have hf := factorial_two_mul_add_one_eq n
  have hp1 := (ascPochhammer_pos n (3 / 2 : ℝ) (by norm_num)).ne'
  have hp2 := (ascPochhammer_pos n (μ + ν + 1 / 2) (by linarith)).ne'
  have hG := (Gamma_pos_of_pos (by linarith : 0 < μ + ν + 1 / 2)).ne'
  have hl : (n ! : ℝ) ≠ 0 := by positivity
  rw [hmom, hB, e1, e2, hf, show (-a ^ 2 / 4) ^ n = (-1) ^ n * a ^ (2 * n) / 4 ^ n by
    rw [pow_mul, div_pow, neg_pow]]
  field_simp

/-- **The `sinc` integral against the Gegenbauer weight** ([BDeSS09b, pp. 94–95], the angular
integral of the Funk–Hecke step): for `β > −1`,
`∫_{−1}^{1} sinc(a√(1 − t²)) (1 − t²)^β dt = √π Γ(β + 1)/Γ(β + 3/2) ₁F₂(β + 1; 3/2, β + 3/2; −a²/4)`.
-/
theorem integral_sinc_mul_sqrt_one_sub_sq_mul_rpow {β : ℝ} (hβ : -1 < β) (a : ℝ) :
    ∫ t in (-1 : ℝ)..1, Real.sinc (a * √(1 - t ^ 2)) * (1 - t ^ 2) ^ β =
      √π * Gamma (β + 1) / Gamma (β + 3 / 2) *
        hyp1F2 (β + 1) (3 / 2) (β + 3 / 2) (-a ^ 2 / 4) := by
  have hS := hasSum_intervalIntegral_profile_series
    (c := fun l => (-1) ^ l / ((2 * l + 1)! : ℝ))
    (fun l => by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.factorial_le (Nat.le_succ _)))
    (fun s => (hasSum_sinc s).congr_fun fun l => by ring)
    (intervalIntegrable_gegenbauerWeight hβ) a
  have hβ1 : 0 < β + 1 := by linarith
  have hG1 := (Gamma_pos_of_pos hβ1).ne'
  have hG2 := (Gamma_pos_of_pos (by linarith : 0 < β + 3 / 2)).ne'
  have hT := (hasSum_hyp1F2 (β + 1) (by norm_num : (0 : ℝ) < 3 / 2)
    (by linarith : 0 < β + 3 / 2) (-a ^ 2 / 4)).mul_left (√π * Gamma (β + 1) / Gamma (β + 3 / 2))
  refine hS.unique (hT.congr_fun fun l => ?_)
  have hw : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * (1 - t ^ 2) ^ β =
      √π * Gamma (β + l + 1) / Gamma (β + l + 3 / 2) := by
    have h := integral_gegenbauerWeight (μ := β + l + 1 / 2)
      (by have := l.cast_nonneg (α := ℝ); linarith)
    rw [show β + l + 1 / 2 - 1 / 2 = β + l by ring, show β + l + 1 / 2 + 1 / 2 = β + l + 1 by ring,
      show β + l + 1 / 2 + 1 = β + l + 3 / 2 by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [mul_comm, rpow_mul_pow_eq_rpow_add_of_nonneg h0 hβ]
  have e1 := Gamma_add_nat_eq_ascPochhammer_mul hβ1 l
  have e2 := Gamma_add_nat_eq_ascPochhammer_mul (x := β + 3 / 2) (by linarith) l
  rw [show β + 1 + l = β + l + 1 by ring] at e1
  rw [show β + 3 / 2 + l = β + l + 3 / 2 by ring] at e2
  have hf := factorial_two_mul_add_one_eq l
  have hp1 := (ascPochhammer_pos l (3 / 2 : ℝ) (by norm_num)).ne'
  have hp2 := (ascPochhammer_pos l (β + 3 / 2) (by linarith)).ne'
  have hl : (l ! : ℝ) ≠ 0 := by positivity
  rw [hw, e1, e2, hf, show (-a ^ 2 / 4) ^ l = (-1) ^ l * a ^ (2 * l) / 4 ^ l by
    rw [pow_mul, div_pow, neg_pow]]
  field_simp

/-- **[BDeSS09b, §6.3.5], p. 93**, the substitution `x = √(1 − t²)` and (6.13), through
[GR, p. 427] (`integral_rpow_mul_one_sub_sq_rpow_mul_cos`):
`∫_{−1}^{1} cos(a√(1 − t²)) (1 − t²)^{(m−3)/2} dt = 2 ∫₀¹ cos(ax) x^{m−2}/√(1 − x²) dx
= √π Γ((m − 1)/2)/Γ(m/2) ₁F₂((m − 1)/2; 1/2, m/2; −a²/4)`, `m ≥ 2`. -/
theorem intervalIntegral_cos_sqrt_one_sub_sq_substitution (hm : 2 ≤ m) (a : ℝ) :
    ∫ t in (-1 : ℝ)..1, Real.cos (a * √(1 - t ^ 2)) * (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) =
        2 * ∫ x in (0 : ℝ)..1, Real.cos (a * x) * x ^ (m - 2) / √(1 - x ^ 2) ∧
      2 * ∫ x in (0 : ℝ)..1, Real.cos (a * x) * x ^ (m - 2) / √(1 - x ^ 2) =
        √π * Gamma (((m : ℝ) - 1) / 2) / Gamma ((m : ℝ) / 2) *
          hyp1F2 (((m : ℝ) - 1) / 2) (1 / 2) ((m : ℝ) / 2) (-a ^ 2 / 4) := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : 2 * ∫ x in (0 : ℝ)..1, Real.cos (a * x) * x ^ (m - 2) / √(1 - x ^ 2) =
      √π * Gamma (((m : ℝ) - 1) / 2) / Gamma ((m : ℝ) / 2) *
        hyp1F2 (((m : ℝ) - 1) / 2) (1 / 2) ((m : ℝ) / 2) (-a ^ 2 / 4) := by
    have hG := integral_rpow_mul_one_sub_sq_rpow_mul_cos (ν := ((m : ℝ) - 1) / 2) (μ := 1 / 2)
      (by linarith) (by norm_num) a
    rw [show ((m : ℝ) - 1) / 2 + 1 / 2 = (m : ℝ) / 2 by ring, Real.Gamma_one_half_eq] at hG
    have hc : ∫ x in (0 : ℝ)..1, Real.cos (a * x) * x ^ (m - 2) / √(1 - x ^ 2) =
        ∫ x in (0 : ℝ)..1, x ^ (2 * (((m : ℝ) - 1) / 2) - 1) * (1 - x ^ 2) ^ ((1 / 2 : ℝ) - 1) *
          Real.cos (a * x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      rw [show 2 * (((m : ℝ) - 1) / 2) - 1 = ((m - 2 : ℕ) : ℝ) by
          rw [Nat.cast_sub hm]; push_cast; ring, Real.rpow_natCast,
        show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg h0, ← Real.sqrt_eq_rpow]
      ring
    rw [hc, hG]
    ring_nf
  refine ⟨?_, h2⟩
  rw [h2, integral_cos_mul_sqrt_one_sub_sq_mul_rpow (by linarith),
    show ((m : ℝ) - 3) / 2 + 1 = ((m : ℝ) - 1) / 2 by ring,
    show ((m : ℝ) - 3) / 2 + 3 / 2 = (m : ℝ) / 2 by ring]

/-! ## The integrals of the series of [BDeSS09b, §6.3] -/

/-- The `ℓ`-th radial and angular integrals of the Gaussian's spectrum ([BDeSS09b, §6.3.1, p. 82]):
`∫₀^∞ e^{−r²/2} r^{2ℓ+m−1} dr = 2^{ℓ+m/2−1} Γ(ℓ + m/2)` and
`∫_{−1}^{1} (1 − t²)^{(2ℓ+m−3)/2} dt = √π Γ((2ℓ + m − 1)/2)/Γ((2ℓ + m)/2)`, `m ≥ 2`. -/
theorem gauss_series_integrals (hm : 2 ≤ m) (l : ℕ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + m - 1) =
        2 ^ ((l : ℝ) + (m : ℝ) / 2 - 1) * Gamma (l + (m : ℝ) / 2) ∧
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) =
        √π * Gamma ((2 * (l : ℝ) + m - 1) / 2) / Gamma ((2 * (l : ℝ) + m) / 2) := by
  have hM : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (((2 * l + m - 1 : ℕ) : ℝ) + 1) / 2 = l + (m : ℝ) / 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  refine ⟨by rw [integral_exp_mul_pow, hN], ?_⟩
  rw [intervalIntegral_one_sub_sq_rpow (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])]
  congr 3 <;> ring

/-- **Proposition 6.5 at `ξ = 0`**, the radial moment:
`∫₀^∞ L_p^{m/2}(r²) e^{−r²/2} r^{m+1} dr = 2^{m/2} Γ((m + 2)/2 + p)/p! (−1)ᵖ`. -/
theorem integral_generalizedLaguerre_mul_exp_mul_pow_odd (m p : ℕ) :
    ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2) p).eval (r ^ 2) *
        Real.exp (-r ^ 2 / 2) * r ^ (m + 1) =
      2 ^ ((m : ℝ) / 2) * Gamma (((m : ℝ) + 2) / 2 + p) / (p ! : ℝ) * (-1) ^ p := by
  have hc : (0 : ℝ) < ((m : ℝ) + 2) / 2 := by positivity
  have hq := integral_exp_mul_pow_mul_eval_eq (m + 1) (hermiteLaguerre (((m : ℝ) + 2) / 2 - 1) p)
  rw [show (((m + 1 : ℕ) : ℝ) + 1) / 2 = ((m : ℝ) + 2) / 2 by push_cast; ring,
    radialFactor_hermiteLaguerre hc, terminating2F1_eq_sum_choose, integral_exp_mul_pow,
    show (((m + 1 : ℕ) : ℝ) + 1) / 2 = ((m : ℝ) + 2) / 2 by push_cast; ring,
    show ((m : ℝ) + 2) / 2 - 1 = (m : ℝ) / 2 by ring] at hq
  have hP : ∀ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u *
      ((ascPochhammer ℝ u).eval (((m : ℝ) + 2) / 2) /
        (ascPochhammer ℝ u).eval (((m : ℝ) + 2) / 2)) = (p.choose u : ℝ) * (-2) ^ u :=
    fun u _ => by rw [div_self (ascPochhammer_pos u _ hc).ne', mul_one]
  simp only [hermiteLaguerre, eval_mul, eval_C] at hq
  rw [sum_congr rfl hP, sum_choose_mul_neg_two_pow] at hq
  rw [Gamma_add_nat_eq_ascPochhammer_mul hc]
  have hp : (p ! : ℝ) ≠ 0 := by positivity
  have hI : ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (m + 1) *
      (2 ^ p * (p ! : ℝ) * (generalizedLaguerre ((m : ℝ) / 2) p).eval (r ^ 2)) =
      2 ^ p * (p ! : ℝ) * ∫ r in Ioi (0 : ℝ), (generalizedLaguerre ((m : ℝ) / 2) p).eval (r ^ 2) *
        Real.exp (-r ^ 2 / 2) * r ^ (m + 1) := by
    rw [← integral_const_mul]; congr 1; funext r; ring
  rw [hI] at hq
  have h2 : (2 : ℝ) ^ p ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hp]
  apply mul_left_cancel₀ h2
  linear_combination hq

/-- The `ℓ`-th term of (6.7) with its integrals evaluated, `k = 2j`, `m ≥ 3`:
`(−1)^ℓ/(2ℓ)! ρ^{2ℓ} (∫₀^∞ e^{−r²/2} r^{2ℓ+k+m−1} dr)(∫ (1 − t²)^{(2ℓ+m−3)/2} C_k^{(m−2)/2})
= (−1)^ℓ/(2ℓ)! ρ^{2ℓ} 2^{(k+m+2ℓ−2)/2} Γ((k + m + 2ℓ)/2) √π 2^{2ℓ+m−2} Γ((2ℓ + m − 1)/2)²
Γ(k + m − 2) Γ((2ℓ + m)/2) Γ((m − 1)/2) Γ(ℓ + 1) / (k! Γ(m − 2) Γ(2ℓ + m − 1) Γ((−k + 1)/2)
Γ((k + m − 1)/2) Γ((2ℓ + m + k)/2) Γ((2ℓ + 2 − k)/2))`. -/
theorem even_gamma_term (hm : 3 ≤ m) (j l : ℕ) (ρ : ℝ) :
    (-1) ^ l / ((2 * l).factorial : ℝ) * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + 2 * j + m - 1)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 3) / 2) *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) (2 * j)).eval t =
      (-1) ^ l / ((2 * l).factorial : ℝ) * ρ ^ (2 * l) *
        (2 ^ ((((2 * j : ℕ) : ℝ) + m + 2 * (l : ℝ) - 2) / 2) *
          Gamma ((((2 * j : ℕ) : ℝ) + m + 2 * (l : ℝ)) / 2)) *
        (√π * 2 ^ (2 * (l : ℝ) + m - 2) * Gamma ((2 * (l : ℝ) + m - 1) / 2) ^ 2 *
            Gamma (((2 * j : ℕ) : ℝ) + m - 2) * Gamma ((2 * (l : ℝ) + m) / 2) *
            Gamma (((m : ℝ) - 1) / 2) * Gamma ((l : ℝ) + 1) /
          (((2 * j).factorial : ℝ) * Gamma ((m : ℝ) - 2) * Gamma (2 * (l : ℝ) + m - 1) *
            Gamma ((-((2 * j : ℕ) : ℝ) + 1) / 2) * Gamma ((((2 * j : ℕ) : ℝ) + m - 1) / 2) *
            Gamma ((2 * (l : ℝ) + m + ((2 * j : ℕ) : ℝ)) / 2) *
            Gamma ((2 * (l : ℝ) + 2 - ((2 * j : ℕ) : ℝ)) / 2))) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  have hN : ((2 * l + 2 * j + m - 1 : ℕ) : ℝ) = 2 * l + 2 * j + m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [integral_exp_mul_pow, hN, integral_one_sub_sq_rpow_mul_gegenbauer (by linarith)
    (by linarith) (by linarith)]
  push_cast
  ring_nf

/-- The `ℓ`-th term of the odd series with its integrals evaluated, `k = 2j + 1`, `m ≥ 3`:
`(−1)^ℓ ρ^{2ℓ}/(2ℓ + 1)! (∫₀^∞ e^{−r²/2} r^{2ℓ+k+m} dr)(∫ (1 − t²)^{(2ℓ+m−1)/2} C_{k−1}^{m/2})
= (−1)^ℓ ρ^{2ℓ}/(2ℓ + 1)! 2^{(2ℓ+k+m−1)/2} Γ((2ℓ + k + m + 1)/2) √π 2^{2ℓ+m} Γ((2ℓ + m + 1)/2)²
Γ(k + m − 1) Γ((2ℓ + m + 2)/2) Γ((m + 1)/2) ℓ! / ((k − 1)! Γ(m) Γ(2ℓ + m + 1) Γ((−k + 2)/2)
Γ((k + m)/2) Γ((2ℓ + m + 1 + k)/2) Γ((2ℓ − k + 3)/2))`. -/
theorem odd_gamma_term (hm : 3 ≤ m) (j l : ℕ) (ρ : ℝ) :
    (-1) ^ l * ρ ^ (2 * l) / ((2 * l + 1).factorial : ℝ) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + (2 * j + 1) + m)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((2 * (l : ℝ) + m - 1) / 2) *
          (gegenbauerPolynomial ((m : ℝ) / 2) (2 * j)).eval t =
      (-1) ^ l * ρ ^ (2 * l) / ((2 * l + 1).factorial : ℝ) *
        (2 ^ ((2 * (l : ℝ) + ((2 * j + 1 : ℕ) : ℝ) + m - 1) / 2) *
          Gamma ((2 * (l : ℝ) + ((2 * j + 1 : ℕ) : ℝ) + m + 1) / 2)) *
        (√π * 2 ^ (2 * (l : ℝ) + m) * Gamma ((2 * (l : ℝ) + m + 1) / 2) ^ 2 *
            Gamma (((2 * j + 1 : ℕ) : ℝ) + m - 1) * Gamma ((2 * (l : ℝ) + m + 2) / 2) *
            Gamma (((m : ℝ) + 1) / 2) * (l.factorial : ℝ) /
          (((2 * j).factorial : ℝ) * Gamma (m : ℝ) * Gamma (2 * (l : ℝ) + m + 1) *
            Gamma ((-((2 * j + 1 : ℕ) : ℝ) + 2) / 2) *
            Gamma ((((2 * j + 1 : ℕ) : ℝ) + m) / 2) *
            Gamma ((2 * (l : ℝ) + m + 1 + ((2 * j + 1 : ℕ) : ℝ)) / 2) *
            Gamma ((2 * (l : ℝ) - ((2 * j + 1 : ℕ) : ℝ) + 3) / 2))) := by
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  rw [integral_exp_mul_pow, integral_one_sub_sq_rpow_mul_gegenbauer (by linarith)
    (by linarith) (by linarith), ← Real.Gamma_nat_eq_factorial l]
  push_cast
  ring_nf

end ClassicalAnalysis
