/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.LaguerreOrthogonality
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The first half-range generalized Hermite polynomials

[BDeSS05, §6], after Ball (2003): the half-range generalized Hermite polynomials `φ_n^γ` are the monic
polynomials, `deg φ_n^γ = n`, orthogonal on `[0, ∞)` for `x^γ e^{−x²}`, `γ > −1`. With the moments
`μ_k = ∫₀^∞ x^{γ+k} e^{−x²} dx = Γ((γ + k + 1)/2)/2` (`integral_Ioi_rpow_mul_exp_neg_sq_mul_pow`),
`μ₂ = ((γ + 1)/2) μ₀` and `μ₃ = ((γ + 2)/2) μ₁`, the first two are determined
(`halfRange_one`, `halfRange_two`): with `α₀ = Γ(γ/2 + 1)/Γ((γ + 1)/2) = μ₁/μ₀` and
`D = (1 + γ)/2 − α₀² > 0`,

`φ_1^γ(x) = x − α₀`,  `φ_2^γ(x) = x² − α₀/(2D) x + α₀²/(2D) − (1 + γ)/2`,

and `φ_2 = (x − α₁) φ_1 − β₁ φ_0` with `β₁ = (γ + 1)/2 − α₀²` and `α₁ = (α₀³ − (γ/2) α₀)/D`
(`halfRange_two_eq_recurrence`), the recurrence coefficients the paper computes from Ball's
relations (rec1), (rec2). `D > 0` is the strict Cauchy–Schwarz inequality `μ₁² < μ₀ μ₂`, from
`∫₀^∞ x^γ e^{−x²} (x − α₀)² dx = μ₀ D > 0` (`halfRange_denominator_pos`).

The paper prints `β₁ = (γ + 1)/2 − α₀`, without the square; at `γ = 0` that value fails (rec1) at
`n = 1`, `β₁ + β₀ + α₀² = (1 + γ)/2` (`halfRange_beta_one_printed_ne`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset MeasureTheory Set

namespace ClassicalAnalysis

/-- The half-range moments `∫₀^∞ x^γ e^{−x²} xᵏ dx = Γ((γ + k + 1)/2)/2`, `γ > −1`. -/
theorem integral_Ioi_rpow_mul_exp_neg_sq_mul_pow {γ : ℝ} (hγ : -1 < γ) (k : ℕ) :
    ∫ x in Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * x ^ k = Real.Gamma ((γ + k + 1) / 2) / 2 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := γ + k) two_pos (by linarith)
  rw [show (1 : ℝ) / 2 * Real.Gamma ((γ + k + 1) / 2) = Real.Gamma ((γ + k + 1) / 2) / 2 by ring] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  rw [Real.rpow_add hx, Real.rpow_natCast, Real.rpow_two]
  ring

theorem integrableOn_Ioi_rpow_mul_exp_neg_sq_mul_pow {γ : ℝ} (hγ : -1 < γ) (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ γ * Real.exp (-x ^ 2) * x ^ k) (Ioi 0) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := γ + k) (by linarith)).congr_fun
    (fun x hx => ?_) measurableSet_Ioi
  have hx : 0 < x := hx
  simp only [neg_mul, one_mul]
  rw [Real.rpow_add hx, Real.rpow_natCast]
  ring

/-- **The half-range moments up to order three**: with `μ₀ = Γ((γ + 1)/2)/2`, `μ₁ = Γ(γ/2 + 1)/2`,
`μ₂ = ((γ + 1)/2) μ₀`, `μ₃ = ((γ + 2)/2) μ₁`,
`∫₀^∞ x^γ e^{−x²} (a₀ + a₁x + a₂x² + a₃x³) dx = a₀μ₀ + a₁μ₁ + a₂μ₂ + a₃μ₃`. -/
theorem integral_Ioi_rpow_mul_exp_neg_sq_mul_cubic {γ : ℝ} (hγ : -1 < γ) (a₀ a₁ a₂ a₃ : ℝ) :
    ∫ x in Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3) =
      (a₀ + a₂ * ((γ + 1) / 2)) * (Real.Gamma ((γ + 1) / 2) / 2) +
        (a₁ + a₃ * ((γ + 2) / 2)) * (Real.Gamma (γ / 2 + 1) / 2) := by
  have i : ∀ k : ℕ, ∀ a : ℝ, IntegrableOn (fun x : ℝ => a * (x ^ γ * Real.exp (-x ^ 2) * x ^ k))
      (Ioi 0) := fun k a => (integrableOn_Ioi_rpow_mul_exp_neg_sq_mul_pow hγ k).const_mul a
  have hsplit : ∀ x : ℝ, x ^ γ * Real.exp (-x ^ 2) * (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3) =
      a₀ * (x ^ γ * Real.exp (-x ^ 2) * x ^ 0) + a₁ * (x ^ γ * Real.exp (-x ^ 2) * x ^ 1) +
        a₂ * (x ^ γ * Real.exp (-x ^ 2) * x ^ 2) + a₃ * (x ^ γ * Real.exp (-x ^ 2) * x ^ 3) :=
    fun x => by ring
  simp_rw [hsplit]
  have j2 : IntegrableOn (fun x : ℝ => a₀ * (x ^ γ * Real.exp (-x ^ 2) * x ^ 0) +
      a₁ * (x ^ γ * Real.exp (-x ^ 2) * x ^ 1)) (Ioi 0) := (i 0 a₀).add (i 1 a₁)
  have j3 : IntegrableOn (fun x : ℝ => a₀ * (x ^ γ * Real.exp (-x ^ 2) * x ^ 0) +
      a₁ * (x ^ γ * Real.exp (-x ^ 2) * x ^ 1) + a₂ * (x ^ γ * Real.exp (-x ^ 2) * x ^ 2)) (Ioi 0) :=
    j2.add (i 2 a₂)
  rw [integral_add j3 (i 3 a₃), integral_add j2 (i 2 a₂), integral_add (i 0 a₀) (i 1 a₁),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Ioi_rpow_mul_exp_neg_sq_mul_pow hγ, integral_Ioi_rpow_mul_exp_neg_sq_mul_pow hγ,
    integral_Ioi_rpow_mul_exp_neg_sq_mul_pow hγ, integral_Ioi_rpow_mul_exp_neg_sq_mul_pow hγ]
  push_cast
  have g2 : Real.Gamma ((γ + 2 + 1) / 2) = (γ + 1) / 2 * Real.Gamma ((γ + 1) / 2) := by
    rw [show (γ + 2 + 1) / 2 = (γ + 1) / 2 + 1 by ring, Real.Gamma_add_one (by linarith)]
  have g3 : Real.Gamma ((γ + 3 + 1) / 2) = (γ + 2) / 2 * Real.Gamma (γ / 2 + 1) := by
    rw [show (γ + 3 + 1) / 2 = (γ / 2 + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
    ring_nf
  rw [g2, g3, show (γ + 0 + 1) / 2 = (γ + 1) / 2 by ring, show (γ + 1 + 1) / 2 = γ / 2 + 1 by ring]
  ring

/-- `Γ(γ/2 + 1) = α₀ Γ((γ + 1)/2)`. -/
theorem gamma_halfRange_alpha_zero {γ : ℝ} (hγ : -1 < γ) :
    Real.Gamma (γ / 2 + 1) =
      Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2) * Real.Gamma ((γ + 1) / 2) := by
  rw [div_mul_cancel₀ _ (Real.Gamma_pos_of_pos (by linarith)).ne']

/-- **`D = (1 + γ)/2 − α₀² > 0`**: `μ₀ D = ∫₀^∞ x^γ e^{−x²} (x − α₀)² dx > 0`. -/
theorem halfRange_denominator_pos {γ : ℝ} (hγ : -1 < γ) :
    0 < (1 + γ) / 2 - (Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2)) ^ 2 := by
  set G := Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2) with hGdef
  have hμ0 : 0 < Real.Gamma ((γ + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hfi : IntegrableOn (fun x : ℝ => x ^ γ * Real.exp (-x ^ 2) * (x - G) ^ 2) (Ioi 0) := by
    have i : IntegrableOn (fun x : ℝ => G ^ 2 * (x ^ γ * Real.exp (-x ^ 2) * x ^ 0) +
        -2 * G * (x ^ γ * Real.exp (-x ^ 2) * x ^ 1) + 1 * (x ^ γ * Real.exp (-x ^ 2) * x ^ 2))
        (Ioi 0) :=
      (((integrableOn_Ioi_rpow_mul_exp_neg_sq_mul_pow hγ 0).const_mul (G ^ 2)).add
        ((integrableOn_Ioi_rpow_mul_exp_neg_sq_mul_pow hγ 1).const_mul (-2 * G))).add
        ((integrableOn_Ioi_rpow_mul_exp_neg_sq_mul_pow hγ 2).const_mul 1)
    exact i.congr_fun (fun x _ => by ring) measurableSet_Ioi
  have hpos : 0 < ∫ x in Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (x - G) ^ 2 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
        have hx : (0 : ℝ) < x := hx
        positivity) hfi]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (|G| + 1)) fun x hx => ?_)
    · rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
    · have hx : |G| + 1 < x := hx
      have hx0 : 0 < x := by linarith [abs_nonneg G]
      have hxG : x - G ≠ 0 := by linarith [le_abs_self G]
      exact ⟨mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hx0 _).ne' (Real.exp_pos _).ne')
        (pow_ne_zero 2 hxG), hx0⟩
  have hc := integral_Ioi_rpow_mul_exp_neg_sq_mul_cubic hγ (G ^ 2) (-2 * G) 1 0
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => by ring :
    ∀ x ∈ Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (x - G) ^ 2 =
      x ^ γ * Real.exp (-x ^ 2) * (G ^ 2 + -2 * G * x + 1 * x ^ 2 + 0 * x ^ 3)), hc,
    gamma_halfRange_alpha_zero hγ, ← hGdef] at hpos
  nlinarith

/-- `φ₀ = 1` for a monic polynomial of degree `0`. -/
theorem halfRange_zero {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic) (hdeg : ∀ n, (φ n).natDegree = n) :
    φ 0 = 1 :=
  eq_one_of_monic_natDegree_zero (hmon 0) (hdeg 0)

/-- **[BDeSS05, §6]**: the first half-range generalized Hermite polynomial is
`φ_1^γ(x) = x − α₀`, `α₀ = Γ(γ/2 + 1)/Γ((γ + 1)/2)`. -/
theorem halfRange_one {γ : ℝ} (hγ : -1 < γ) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0) :
    φ 1 = X - C (Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2)) := by
  have h1 : φ 1 = X + C ((φ 1).coeff 0) := (hmon 1).eq_X_add_C (hdeg 1)
  set c := (φ 1).coeff 0
  have h := horth 1 0 (by norm_num)
  rw [h1, halfRange_zero hmon hdeg] at h
  simp only [eval_add, eval_X, eval_C, eval_one, mul_one] at h
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => by ring :
    ∀ x ∈ Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (x + c) =
      x ^ γ * Real.exp (-x ^ 2) * (c + 1 * x + 0 * x ^ 2 + 0 * x ^ 3)),
    integral_Ioi_rpow_mul_exp_neg_sq_mul_cubic hγ] at h
  have hμ0 : 0 < Real.Gamma ((γ + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [h1, sub_eq_add_neg, ← C_neg]
  congr 2
  rw [← neg_div, eq_div_iff hμ0.ne']
  linarith

/-- **[BDeSS05, §6]**: the second half-range generalized Hermite polynomial,
`φ_2^γ(x) = x² − α₀/(2D) x + α₀²/(2D) − (1 + γ)/2`, `D = (1 + γ)/2 − α₀²`. -/
theorem halfRange_two {γ : ℝ} (hγ : -1 < γ) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0) :
    φ 2 = X ^ 2 -
      C (Real.Gamma (γ / 2 + 1) / (2 * Real.Gamma ((γ + 1) / 2) *
        ((1 + γ) / 2 - (Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2)) ^ 2))) * X +
      C (Real.Gamma (γ / 2 + 1) ^ 2 / (2 * Real.Gamma ((γ + 1) / 2) ^ 2 *
        ((1 + γ) / 2 - (Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2)) ^ 2)) - (1 + γ) / 2) := by
  have hμ0 : 0 < Real.Gamma ((γ + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ := gamma_halfRange_alpha_zero hγ
  set G := Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2) with hGdef
  have hD : 0 < (1 + γ) / 2 - G ^ 2 := halfRange_denominator_pos hγ
  set D := (1 + γ) / 2 - G ^ 2 with hDdef
  have h2 : φ 2 = X ^ 2 + C ((φ 2).coeff 1) * X + C ((φ 2).coeff 0) := by
    have := (hmon 2).as_sum
    rw [hdeg 2] at this
    rw [this]
    simp [sum_range_succ]
    ring
  set p := (φ 2).coeff 1
  set q := (φ 2).coeff 0
  have h1 := halfRange_one hγ hmon hdeg horth
  rw [← hGdef] at h1
  have h0 := halfRange_zero hmon hdeg
  have e20 := horth 2 0 (by norm_num)
  have e21 := horth 2 1 (by norm_num)
  rw [h2, h0] at e20
  rw [h2, h1] at e21
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_sub, mul_one] at e20 e21
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => by ring :
    ∀ x ∈ Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (x ^ 2 + p * x + q) =
      x ^ γ * Real.exp (-x ^ 2) * (q + p * x + 1 * x ^ 2 + 0 * x ^ 3)),
    integral_Ioi_rpow_mul_exp_neg_sq_mul_cubic hγ] at e20
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => by ring :
    ∀ x ∈ Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (x ^ 2 + p * x + q) * (x - G) =
      x ^ γ * Real.exp (-x ^ 2) * (-G * q + (q - G * p) * x + (p - G) * x ^ 2 + 1 * x ^ 3)),
    integral_Ioi_rpow_mul_exp_neg_sq_mul_cubic hγ] at e21
  rw [hΓ] at e20 e21
  set g := Real.Gamma ((γ + 1) / 2)
  have E0 : (1 + γ) / 2 + p * G + q = 0 := by
    have : g / 2 * ((1 + γ) / 2 + p * G + q) = 0 := by linear_combination e20
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · exact h
  have E1 : p * D + G / 2 = 0 := by
    have : g / 2 * (p * D + G / 2) = 0 := by
      rw [hDdef]
      linear_combination e21
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · exact h
  have hp : p = -(G / (2 * D)) := by
    field_simp
    linear_combination 2 * E1
  have hq : q = G ^ 2 / (2 * D) - (1 + γ) / 2 := by
    rw [hp] at E0
    field_simp at E0 ⊢
    linear_combination E0
  have e1 : Real.Gamma (γ / 2 + 1) / (2 * g * D) = G / (2 * D) := by
    rw [hΓ]; field_simp
  have e2 : Real.Gamma (γ / 2 + 1) ^ 2 / (2 * g ^ 2 * D) = G ^ 2 / (2 * D) := by
    rw [hΓ]; field_simp
  rw [h2, hp, hq, e1, e2, C_neg]
  ring

/-- **[BDeSS05, §6]**, the recurrence coefficients: `φ_2 = (x − α₁) φ_1 − β₁ φ_0` with
`β₁ = (γ + 1)/2 − α₀²` and `α₁ = (α₀³ − (γ/2) α₀)/((1 + γ)/2 − α₀²)`. -/
theorem halfRange_two_eq_recurrence {γ : ℝ} (hγ : -1 < γ) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ γ * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0) :
    φ 2 = (X - C (((Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2)) ^ 3 -
          γ / 2 * (Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2))) /
        ((1 + γ) / 2 - (Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2)) ^ 2))) * φ 1 -
      C ((γ + 1) / 2 - (Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2)) ^ 2) * φ 0 := by
  have hΓ := gamma_halfRange_alpha_zero hγ
  rw [halfRange_two hγ hmon hdeg horth, halfRange_one hγ hmon hdeg horth, halfRange_zero hmon hdeg]
  have hμ0 : 0 < Real.Gamma ((γ + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  set G := Real.Gamma (γ / 2 + 1) / Real.Gamma ((γ + 1) / 2) with hGdef
  have hD : 0 < (1 + γ) / 2 - G ^ 2 := halfRange_denominator_pos hγ
  set D := (1 + γ) / 2 - G ^ 2 with hDdef
  set g := Real.Gamma ((γ + 1) / 2)
  have e1 : Real.Gamma (γ / 2 + 1) / (2 * g * D) = G / (2 * D) := by
    rw [hΓ]; field_simp
  have e2 : Real.Gamma (γ / 2 + 1) ^ 2 / (2 * g ^ 2 * D) = G ^ 2 / (2 * D) := by
    rw [hΓ]; field_simp
  rw [e1, e2]
  have hc1 : C (G / (2 * D)) = C ((G ^ 3 - γ / 2 * G) / D) + C G := by
    rw [← C_add]
    congr 1
    field_simp
    rw [hDdef]
    ring
  have hc0 : C (G ^ 2 / (2 * D) - (1 + γ) / 2) = C ((G ^ 3 - γ / 2 * G) / D) * C G -
      C ((γ + 1) / 2 - G ^ 2) := by
    rw [← C_mul, ← C_sub]
    congr 1
    field_simp
    rw [hDdef]
    ring
  rw [hc1, hc0]
  ring

/-- **The printed `β₁` fails** [BDeSS05, §6]: the paper prints
`β₁ = (γ + 1)/2 − Γ(γ/2 + 1)/Γ((γ + 1)/2)`, without the square; at `γ = 0`, where
`α₀ = Γ(1)/Γ(1/2) = 1/√π`, this value does not satisfy the paper's (rec1) at `n = 1`,
`β₁ + β₀ + α₀² = (2 · 1 − 1 + γ)/2`, with `β₀ = 0`. -/
theorem halfRange_beta_one_printed_ne :
    ((0 : ℝ) + 1) / 2 - Real.Gamma ((0 : ℝ) / 2 + 1) / Real.Gamma (((0 : ℝ) + 1) / 2) + 0 +
        (Real.Gamma ((0 : ℝ) / 2 + 1) / Real.Gamma (((0 : ℝ) + 1) / 2)) ^ 2 ≠
      (2 * 1 - 1 + (0 : ℝ)) / 2 := by
  norm_num [Real.Gamma_one_half_eq]
  have hπ : (1 : ℝ) < √Real.pi := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
  have h0 : 0 < √Real.pi := by linarith
  intro h
  field_simp at h
  nlinarith

end ClassicalAnalysis
