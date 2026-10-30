/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PlaneWaveRecurrence
public import CliffordAnalysis.Gegenbauer.Orthogonality

/-!
# The plane-wave constants in closed form

[DSS92, III.4.3, p. 344, the values of `S_0(α)`, `C_0(α)` and (4.17)]. The Funk–Hecke constants of
the principal power `t^α`, `α > 0`, are Beta integrals: for `n ≥ 2`, with `σ = σ(S^{n−2})`,

`λ_0(Re t^β) = σ (1 + cos πβ) Γ((β+1)/2) Γ((n−1)/2) / (2 Γ((β+n)/2))`,
`λ_0(Im t^β) = σ sin πβ Γ((β+1)/2) Γ((n−1)/2) / (2 Γ((β+n)/2))`,
`λ_1(Im t^β) = −σ sin πβ Γ((β+2)/2) Γ((n−1)/2) / (2 Γ((β+n+1)/2))`

(`funkHeckeCoefficient_zero_re_cpow`, `funkHeckeCoefficient_zero_im_cpow`,
`funkHeckeCoefficient_one_im_cpow`), the source's `C_0(α) = (1 + cos πα)/2 B((α+1)/2, (m−1)/2)`
and `S_0(α) = −(sin πα)/2 B(α/2 + 1, (m−1)/2)`; the integral over `[−1, 0]` is turned over by
`t ↦ −t`, where `(−u)^β = u^β e^{iπβ}`, and
`∫₀¹ u^β (1 − u²)^γ du = Γ((β+1)/2) Γ(γ+1)/(2Γ((β+1)/2+γ+1))` by `u = √s`
(`integral_rpow_mul_one_sub_sq_rpow`); for `n = 2` the weight is Chebyshev's `(1 − t²)^{−1/2}` and
`σ(S⁰) = 2` (`funkHeckeCoefficient_zero_eq_intervalIntegral`). The recurrences of
`GeneralizedPower/PlaneWaveRecurrence.lean` then give, for every `k` and `α > 0`, `n ≥ 2`,

`λ_k(Re t^α) = ∏_{i<k} (α + 2 + 2i − k)/(α + 1 + i) · λ_0(Re t^{α+k})`
  (`funkHeckeCoefficient_re_cpow_eq_prod`),
`λ_{k+1}(Im t^α) = ∏_{i<k} (α + 1 + 2i − k)/(α + 1 + i) · λ_1(Im t^{α+k})`
  (`funkHeckeCoefficient_im_cpow_eq_prod`),

the source's route to (4.17).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Real

namespace CliffordAnalysis

variable {n : ℕ}

/-- **`∫₀¹ u^β (1 − u²)^γ du = Γ((β+1)/2) Γ(γ+1) / (2 Γ((β+1)/2 + γ + 1))`**, `β, γ > −1`: the Beta
integral after `u = √s`. -/
theorem integral_rpow_mul_one_sub_sq_rpow {β γ : ℝ} (hβ : -1 < β) (hγ : -1 < γ) :
    ∫ u in (0 : ℝ)..1, u ^ β * (1 - u ^ 2) ^ γ =
      Real.Gamma ((β + 1) / 2) * Real.Gamma (γ + 1) /
        (2 * Real.Gamma ((β + 1) / 2 + γ + 1)) := by
  set a : ℝ := (β - 1) / 2
  set g : ℝ → ℝ := (Iio (1 : ℝ)).indicator fun y => y ^ a * (1 - y) ^ γ
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) (p := 2) (by norm_num)
  have hR : ∫ y in Ioi (0 : ℝ), g y = ∫ y in (0 : ℝ)..1, y ^ a * (1 - y) ^ γ := by
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, intervalIntegral.integral_of_le
      zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hL : ∫ x in Ioi (0 : ℝ), ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)) =
      2 * ∫ u in (0 : ℝ)..1, u ^ β * (1 - u ^ 2) ^ γ := by
    have hpt : ∀ x ∈ Ioi (0 : ℝ), ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)) =
        (Iio (1 : ℝ)).indicator (fun u => 2 * (u ^ β * (1 - u ^ 2) ^ γ)) x := by
      intro x hx
      have hx0 : 0 < x := hx
      have hx2 : x ^ (2 : ℝ) = x ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      simp only [g, hx2, smul_eq_mul]
      by_cases h1 : x < 1
      · have h2 : x ^ 2 < 1 := by nlinarith
        rw [indicator_of_mem (show x ^ 2 ∈ Iio (1 : ℝ) from h2),
          indicator_of_mem (show x ∈ Iio (1 : ℝ) from h1)]
        have e : (x ^ 2) ^ a = x ^ (β - 1) := by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]
          congr 1; simp only [a]; push_cast; ring
        rw [e, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
        have e2 : x * x ^ (β - 1) = x ^ β := by
          have := Real.rpow_add hx0 1 (β - 1)
          rw [Real.rpow_one] at this
          rw [← this]; congr 1; ring
        calc 2 * x * (x ^ (β - 1) * (1 - x ^ 2) ^ γ)
            = 2 * ((x * x ^ (β - 1)) * (1 - x ^ 2) ^ γ) := by ring
          _ = _ := by rw [e2]
      · have h2 : ¬ x ^ 2 < 1 := by push Not at h1 ⊢; nlinarith
        rw [indicator_of_notMem (show x ^ 2 ∉ Iio (1 : ℝ) from h2),
          indicator_of_notMem (show x ∉ Iio (1 : ℝ) from h1), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Iio,
      Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul]
  have hB := integral_rpow_mul_one_sub_rpow (a := a) (b := γ) (by simp only [a]; linarith) hγ
  rw [hL, hR, hB] at hsub
  have ha1 : a + 1 = (β + 1) / 2 := by simp only [a]; ring
  have ha2 : a + γ + 2 = (β + 1) / 2 + γ + 1 := by simp only [a]; ring
  rw [ha1, ha2] at hsub
  have hΓ : 0 < Real.Gamma ((β + 1) / 2 + γ + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [eq_div_iff (by positivity)]
  calc (∫ u in (0 : ℝ)..1, u ^ β * (1 - u ^ 2) ^ γ) * (2 * Real.Gamma ((β + 1) / 2 + γ + 1))
      = (2 * ∫ u in (0 : ℝ)..1, u ^ β * (1 - u ^ 2) ^ γ) * Real.Gamma ((β + 1) / 2 + γ + 1) := by
        ring
    _ = _ := by rw [hsub, div_mul_cancel₀ _ hΓ.ne']

/-! ## The principal power on the real line -/

theorem re_ofReal_cpow_of_nonneg {t : ℝ} (ht : 0 ≤ t) (β : ℝ) :
    ((t : ℂ) ^ (β : ℂ)).re = t ^ β := by
  rw [← ofReal_cpow ht, ofReal_re]

theorem im_ofReal_cpow_of_nonneg {t : ℝ} (ht : 0 ≤ t) (β : ℝ) :
    ((t : ℂ) ^ (β : ℂ)).im = 0 := by
  rw [← ofReal_cpow ht, ofReal_im]

/-- `(−u)^β = u^β e^{iπβ}` for `u ≥ 0`: the real part. -/
theorem re_ofReal_cpow_of_nonpos {t : ℝ} (ht : t ≤ 0) (β : ℝ) :
    ((t : ℂ) ^ (β : ℂ)).re = (-t) ^ β * Real.cos (π * β) := by
  rw [ofReal_cpow_of_nonpos ht, ← ofReal_neg, ← ofReal_cpow (neg_nonneg.2 ht),
    show (π : ℂ) * I * (β : ℂ) = ((π * β : ℝ) : ℂ) * I by push_cast; ring, re_ofReal_mul,
    exp_ofReal_mul_I_re]

theorem im_ofReal_cpow_of_nonpos {t : ℝ} (ht : t ≤ 0) (β : ℝ) :
    ((t : ℂ) ^ (β : ℂ)).im = (-t) ^ β * Real.sin (π * β) := by
  rw [ofReal_cpow_of_nonpos ht, ← ofReal_neg, ← ofReal_cpow (neg_nonneg.2 ht),
    show (π : ℂ) * I * (β : ℂ) = ((π * β : ℝ) : ℂ) * I by push_cast; ring, im_ofReal_mul,
    exp_ofReal_mul_I_im]

/-! ## `λ_0` and `λ_1` as integrals over `[0, 1]` -/

/-- `λ_0(F) = σ ∫_{−1}^1 F(t) (1 − t²)^{(n−3)/2} dt`, `n ≥ 2`, `F` continuous: the Gegenbauer
form for `n ≥ 3`, the Chebyshev form for `n = 2`, where `σ(S⁰) = 2`. -/
theorem funkHeckeCoefficient_zero_eq_intervalIntegral (hn : 2 ≤ n) {F : ℝ → ℝ}
    (hF : Continuous F) :
    funkHeckeCoefficient n 0 F = (sphereMeasure (n - 1)).real univ *
      ∫ t in (-1 : ℝ)..1, F t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | h3
  · rw [funkHeckeCoefficient_two_eq_intervalIntegral_of_continuousOn hF.continuousOn,
      show (2 : ℕ) - 1 = 1 from rfl, sphereMeasure_real_univ_one]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, mul_one]
    norm_num
  · rw [funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn h3 hF.continuousOn]
    simp only [gegenbauerPolynomial_zero, Polynomial.eval_one, div_one, mul_one]

/-- `λ_1(F) = σ ∫_{−1}^1 F(t) t (1 − t²)^{(n−3)/2} dt`, `n ≥ 2`, `F` continuous. -/
theorem funkHeckeCoefficient_one_eq_intervalIntegral (hn : 2 ≤ n) {F : ℝ → ℝ}
    (hF : Continuous F) :
    funkHeckeCoefficient n 1 F = (sphereMeasure (n - 1)).real univ *
      ∫ t in (-1 : ℝ)..1, F t * t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | h3
  · rw [funkHeckeCoefficient_two_eq_intervalIntegral_of_continuousOn hF.continuousOn,
      show (2 : ℕ) - 1 = 1 from rfl, sphereMeasure_real_univ_one]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X]
    norm_num
  · rw [funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn h3 hF.continuousOn]
    have hn2 : (n : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast h3
      intro h; linarith
    simp only [gegenbauerPolynomial_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_one]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    field_simp

/-- The weight `(1 − t²)^{(n−3)/2}` is integrable on `[−1, 1]` for `n ≥ 2`. -/
theorem intervalIntegrable_funkHeckeWeight (hn : 2 ≤ n) :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) MeasureTheory.volume
      (-1) 1 :=
  intervalIntegrable_gegenbauerWeight (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)

/-- `∫_{−1}^1 f = ∫₀¹ f(u) du + ∫₀¹ f(−u) du` for `f` integrable on `[−1, 1]`. -/
theorem intervalIntegral_neg_one_one_eq_add {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) :
    ∫ t in (-1 : ℝ)..1, f t = (∫ u in (0 : ℝ)..1, f u) + ∫ u in (0 : ℝ)..1, f (-u) := by
  have h1 : IntervalIntegrable f volume (-1) 0 :=
    hf.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                    exact Icc_subset_Icc le_rfl (by norm_num))
  have h2 : IntervalIntegrable f volume 0 1 :=
    hf.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                    exact Icc_subset_Icc (by norm_num) le_rfl)
  rw [intervalIntegral.integral_comp_neg, neg_zero, add_comm,
    intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- `λ_0(F) = σ (∫₀¹ F(u) w(u) du + ∫₀¹ F(−u) w(u) du)`, `n ≥ 2`, `F` continuous. -/
theorem funkHeckeCoefficient_zero_eq_integral_zero_one (hn : 2 ≤ n) {F : ℝ → ℝ}
    (hF : Continuous F) :
    funkHeckeCoefficient n 0 F = (sphereMeasure (n - 1)).real univ *
      ((∫ u in (0 : ℝ)..1, F u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) +
        ∫ u in (0 : ℝ)..1, F (-u) * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) := by
  rw [funkHeckeCoefficient_zero_eq_intervalIntegral hn hF, intervalIntegral_neg_one_one_eq_add
    ((intervalIntegrable_funkHeckeWeight hn).continuousOn_mul hF.continuousOn)]
  simp only [neg_sq]

/-- `λ_1(F) = σ (∫₀¹ F(u) u w(u) du − ∫₀¹ F(−u) u w(u) du)`, `n ≥ 2`, `F` continuous. -/
theorem funkHeckeCoefficient_one_eq_integral_zero_one (hn : 2 ≤ n) {F : ℝ → ℝ}
    (hF : Continuous F) :
    funkHeckeCoefficient n 1 F = (sphereMeasure (n - 1)).real univ *
      ((∫ u in (0 : ℝ)..1, F u * u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) -
        ∫ u in (0 : ℝ)..1, F (-u) * u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) := by
  rw [funkHeckeCoefficient_one_eq_intervalIntegral hn hF, intervalIntegral_neg_one_one_eq_add
    (f := fun t => F t * t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))
    ((intervalIntegrable_funkHeckeWeight hn).continuousOn_mul (hF.mul continuous_id).continuousOn)]
  simp only [neg_sq, mul_neg, neg_mul, intervalIntegral.integral_neg, ← sub_eq_add_neg]

/-! ## The closed forms -/

/-- The Beta integral of the Funk–Hecke weight:
`∫₀¹ u^β (1 − u²)^{(n−3)/2} du = Γ((β+1)/2) Γ((n−1)/2) / (2 Γ((β+n)/2))`. -/
theorem integral_rpow_mul_funkHeckeWeight (hn : 2 ≤ n) {β : ℝ} (hβ : -1 < β) :
    ∫ u in (0 : ℝ)..1, u ^ β * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
      Real.Gamma ((β + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
        (2 * Real.Gamma ((β + n) / 2)) := by
  have h3 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [integral_rpow_mul_one_sub_sq_rpow hβ (by linarith)]
  congr 3 <;> ring

/-- The halves of `λ_0(Re t^β)`: `∫₀¹ Re(u^β) w + ∫₀¹ Re((−u)^β) w = (1 + cos πβ) B/2`,
`β > −1`. -/
theorem integral_re_cpow_add_integral_re_neg_cpow (hn : 2 ≤ n) {β : ℝ} (hβ : -1 < β) :
    (∫ u in (0 : ℝ)..1, ((u : ℂ) ^ (β : ℂ)).re * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) +
      ∫ u in (0 : ℝ)..1, (((-u : ℝ) : ℂ) ^ (β : ℂ)).re * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
      (1 + Real.cos (π * β)) * (Real.Gamma ((β + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
        (2 * Real.Gamma ((β + n) / 2))) := by
  have h1 : ∫ u in (0 : ℝ)..1, ((u : ℂ) ^ (β : ℂ)).re * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
      ∫ u in (0 : ℝ)..1, u ^ β * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      simp only [re_ofReal_cpow_of_nonneg hu.1]
  have h2 : ∫ u in (0 : ℝ)..1, (((-u : ℝ) : ℂ) ^ (β : ℂ)).re * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
      Real.cos (π * β) * ∫ u in (0 : ℝ)..1, u ^ β * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [re_ofReal_cpow_of_nonpos (neg_nonpos.2 hu.1), neg_neg]
    ring
  rw [h1, h2, integral_rpow_mul_funkHeckeWeight hn (by linarith)]
  ring

/-- The halves of `λ_0(Im t^β)`: `∫₀¹ Im(u^β) w + ∫₀¹ Im((−u)^β) w = sin πβ B/2`, `β > −1`. -/
theorem integral_im_cpow_add_integral_im_neg_cpow (hn : 2 ≤ n) {β : ℝ} (hβ : -1 < β) :
    (∫ u in (0 : ℝ)..1, ((u : ℂ) ^ (β : ℂ)).im * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) +
      ∫ u in (0 : ℝ)..1, (((-u : ℝ) : ℂ) ^ (β : ℂ)).im * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
      Real.sin (π * β) * (Real.Gamma ((β + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
        (2 * Real.Gamma ((β + n) / 2))) := by
  have h1 : ∫ u in (0 : ℝ)..1, ((u : ℂ) ^ (β : ℂ)).im * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      simp only [im_ofReal_cpow_of_nonneg hu.1, zero_mul]]
    simp
  have h2 : ∫ u in (0 : ℝ)..1, (((-u : ℝ) : ℂ) ^ (β : ℂ)).im * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
      Real.sin (π * β) * ∫ u in (0 : ℝ)..1, u ^ β * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [im_ofReal_cpow_of_nonpos (neg_nonpos.2 hu.1), neg_neg]
    ring
  rw [h1, h2, integral_rpow_mul_funkHeckeWeight hn (by linarith)]
  ring

/-- The halves of `λ_1(Im t^β)`: `∫₀¹ Im(u^β) u w − ∫₀¹ Im((−u)^β) u w = −sin πβ B′/2`,
`β > −1`. -/
theorem integral_im_cpow_mul_sub_integral_im_neg_cpow_mul (hn : 2 ≤ n) {β : ℝ} (hβ : -1 < β) :
    (∫ u in (0 : ℝ)..1, ((u : ℂ) ^ (β : ℂ)).im * u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) -
      ∫ u in (0 : ℝ)..1, (((-u : ℝ) : ℂ) ^ (β : ℂ)).im * u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
      -(Real.sin (π * β) * (Real.Gamma ((β + 2) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
        (2 * Real.Gamma ((β + n + 1) / 2)))) := by
  have h1 : ∫ u in (0 : ℝ)..1, ((u : ℂ) ^ (β : ℂ)).im * u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
      0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      simp only [im_ofReal_cpow_of_nonneg hu.1, zero_mul]]
    simp
  have h2 : ∫ u in (0 : ℝ)..1,
      (((-u : ℝ) : ℂ) ^ (β : ℂ)).im * u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
      Real.sin (π * β) * ∫ u in (0 : ℝ)..1, u ^ (β + 1) * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [im_ofReal_cpow_of_nonpos (neg_nonpos.2 hu.1), neg_neg]
    rw [Real.rpow_add_one' hu.1 (by linarith)]
    ring
  rw [h1, h2, integral_rpow_mul_funkHeckeWeight hn (by linarith)]
  have e1 : (β + 1 + 1) / 2 = (β + 2) / 2 := by ring
  have e2 : (β + 1 + n) / 2 = (β + n + 1) / 2 := by ring
  rw [e1, e2]
  ring

/-- **`λ_0(Re t^β) = σ (1 + cos πβ) Γ((β+1)/2) Γ((n−1)/2) / (2 Γ((β+n)/2))`** [DSS92, III.4.3,
p. 344, `C_0(α)`], `n ≥ 2`, `β > 0`. -/
theorem funkHeckeCoefficient_zero_re_cpow (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) :
    funkHeckeCoefficient n 0 (fun t => ((t : ℂ) ^ (β : ℂ)).re) =
      (sphereMeasure (n - 1)).real univ * ((1 + Real.cos (π * β)) *
        (Real.Gamma ((β + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
          (2 * Real.Gamma ((β + n) / 2)))) := by
  have hc : Continuous fun t : ℝ => ((t : ℂ) ^ (β : ℂ)).re :=
    continuous_re.comp (continuous_ofReal_cpow_const (by simpa using hβ))
  rw [funkHeckeCoefficient_zero_eq_integral_zero_one hn hc,
    integral_re_cpow_add_integral_re_neg_cpow hn (by linarith)]

/-- **`λ_0(Im t^β) = σ sin πβ Γ((β+1)/2) Γ((n−1)/2) / (2 Γ((β+n)/2))`**, `n ≥ 2`, `β > 0`. -/
theorem funkHeckeCoefficient_zero_im_cpow (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) :
    funkHeckeCoefficient n 0 (fun t => ((t : ℂ) ^ (β : ℂ)).im) =
      (sphereMeasure (n - 1)).real univ * (Real.sin (π * β) *
        (Real.Gamma ((β + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
          (2 * Real.Gamma ((β + n) / 2)))) := by
  have hc : Continuous fun t : ℝ => ((t : ℂ) ^ (β : ℂ)).im :=
    continuous_im.comp (continuous_ofReal_cpow_const (by simpa using hβ))
  rw [funkHeckeCoefficient_zero_eq_integral_zero_one hn hc,
    integral_im_cpow_add_integral_im_neg_cpow hn (by linarith)]

/-- **`λ_1(Im t^β) = −σ sin πβ Γ((β+2)/2) Γ((n−1)/2) / (2 Γ((β+n+1)/2))`** [DSS92, III.4.3,
p. 344, `S_0(α)`], `n ≥ 2`, `β > 0`. -/
theorem funkHeckeCoefficient_one_im_cpow (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) :
    funkHeckeCoefficient n 1 (fun t => ((t : ℂ) ^ (β : ℂ)).im) =
      -((sphereMeasure (n - 1)).real univ * (Real.sin (π * β) *
        (Real.Gamma ((β + 2) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
          (2 * Real.Gamma ((β + n + 1) / 2))))) := by
  have hc : Continuous fun t : ℝ => ((t : ℂ) ^ (β : ℂ)).im :=
    continuous_im.comp (continuous_ofReal_cpow_const (by simpa using hβ))
  rw [funkHeckeCoefficient_one_eq_integral_zero_one hn hc,
    integral_im_cpow_mul_sub_integral_im_neg_cpow_mul hn (by linarith), mul_neg]

/-! ## Every `k`, by the recurrences -/

/-- `funkHeckeCoefficient_re_cpow_eq_prod` for `α > a ≥ −1`, given the recurrence
`(α + 1) λ_{k+1}(Re t^α) = (α + 1 − k) λ_k(Re t^{α+1})` there. -/
theorem funkHeckeCoefficient_re_cpow_eq_prod_of_recurrence (k : ℕ) {a : ℝ} (ha : -1 ≤ a)
    (hrec : ∀ {α : ℝ}, a < α → ∀ k : ℕ,
      (α + 1) * funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
        (α + 1 - k) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).re)) :
    ∀ {α : ℝ}, a < α →
      funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
        (∏ i ∈ Finset.range k, (α + 2 + 2 * i - k) / (α + 1 + i)) *
          funkHeckeCoefficient n 0 (fun t => ((t : ℂ) ^ ((α + k : ℝ) : ℂ)).re) := by
  induction k with
  | zero => intro α _; simp
  | succ k ih =>
    intro α hα
    have hrec := hrec hα k
    have hih := ih (α := α + 1) (by linarith)
    have e : α + 1 + (k : ℝ) = α + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e] at hih
    rw [hih] at hrec
    rw [Finset.prod_range_succ']
    have hprod : ∏ i ∈ Finset.range k, (α + 2 + 2 * ((i + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) /
        (α + 1 + ((i + 1 : ℕ) : ℝ)) =
        ∏ i ∈ Finset.range k, (α + 1 + 2 + 2 * i - k) / (α + 1 + 1 + i) :=
      Finset.prod_congr rfl fun i _ => by push_cast; ring_nf
    rw [hprod, show (α + 2 + 2 * ((0 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) / (α + 1 + ((0 : ℕ) : ℝ)) =
      (α + 1 - k) / (α + 1) by push_cast; ring]
    have hα1 : α + 1 ≠ 0 := by linarith
    field_simp
    linear_combination hrec

/-- **`λ_k(Re t^α) = ∏_{i<k} (α + 2 + 2i − k)/(α + 1 + i) · λ_0(Re t^{α+k})`**, `n ≥ 2`, `α > 0`,
from `(α + 1) λ_{k+1}(Re t^α) = (α + 1 − k) λ_k(Re t^{α+1})`. -/
theorem funkHeckeCoefficient_re_cpow_eq_prod (hn : 2 ≤ n) (k : ℕ) :
    ∀ {α : ℝ}, 0 < α →
      funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
        (∏ i ∈ Finset.range k, (α + 2 + 2 * i - k) / (α + 1 + i)) *
          funkHeckeCoefficient n 0 (fun t => ((t : ℂ) ^ ((α + k : ℝ) : ℂ)).re) :=
  funkHeckeCoefficient_re_cpow_eq_prod_of_recurrence k (by norm_num) fun hα k =>
    (funkHecke_cpow_recurrence_re_succ hn hα k).1

/-- `funkHeckeCoefficient_im_cpow_eq_prod` for `α > a ≥ −1`, given the recurrence
`(α + 1) λ_{k+1}(Im t^α) = (α + 1 − k) λ_k(Im t^{α+1})` there. -/
theorem funkHeckeCoefficient_im_cpow_eq_prod_of_recurrence (k : ℕ) {a : ℝ} (ha : -1 ≤ a)
    (hrec : ∀ {α : ℝ}, a < α → ∀ k : ℕ,
      (α + 1) * funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        (α + 1 - k) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).im)) :
    ∀ {α : ℝ}, a < α →
      funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        (∏ i ∈ Finset.range k, (α + 1 + 2 * i - k) / (α + 1 + i)) *
          funkHeckeCoefficient n 1 (fun t => ((t : ℂ) ^ ((α + k : ℝ) : ℂ)).im) := by
  induction k with
  | zero => intro α _; simp
  | succ k ih =>
    intro α hα
    have hrec := hrec hα (k + 1)
    have hih := ih (α := α + 1) (by linarith)
    have e : α + 1 + (k : ℝ) = α + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e] at hih
    rw [hih] at hrec
    rw [Finset.prod_range_succ']
    have hprod : ∏ i ∈ Finset.range k, (α + 1 + 2 * ((i + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) /
        (α + 1 + ((i + 1 : ℕ) : ℝ)) =
        ∏ i ∈ Finset.range k, (α + 1 + 1 + 2 * i - k) / (α + 1 + 1 + i) :=
      Finset.prod_congr rfl fun i _ => by push_cast; ring_nf
    rw [hprod, show (α + 1 + 2 * ((0 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) / (α + 1 + ((0 : ℕ) : ℝ)) =
      (α + 1 - ((k + 1 : ℕ) : ℝ)) / (α + 1) by push_cast; ring]
    have hα1 : α + 1 ≠ 0 := by linarith
    field_simp
    linear_combination hrec

/-- **`λ_{k+1}(Im t^α) = ∏_{i<k} (α + 1 + 2i − k)/(α + 1 + i) · λ_1(Im t^{α+k})`**, `n ≥ 2`,
`α > 0`, from `(α + 1) λ_{k+1}(Im t^α) = (α + 1 − k) λ_k(Im t^{α+1})`. -/
theorem funkHeckeCoefficient_im_cpow_eq_prod (hn : 2 ≤ n) (k : ℕ) :
    ∀ {α : ℝ}, 0 < α →
      funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        (∏ i ∈ Finset.range k, (α + 1 + 2 * i - k) / (α + 1 + i)) *
          funkHeckeCoefficient n 1 (fun t => ((t : ℂ) ^ ((α + k : ℝ) : ℂ)).im) :=
  funkHeckeCoefficient_im_cpow_eq_prod_of_recurrence k (by norm_num) fun hα k =>
    (funkHecke_cpow_recurrence_re hn hα k).2

/-- **The closed form of `λ_k(Re t^α)`** [DSS92, III.4.3, (4.17), p. 344], `n ≥ 2`, `α > 0`:
`∏_{i<k} (α + 2 + 2i − k)/(α + 1 + i) · σ (1 + cos π(α + k)) Γ((α+k+1)/2) Γ((n−1)/2)/
(2Γ((α+k+n)/2))`. -/
theorem funkHeckeCoefficient_re_cpow_closedForm (hn : 2 ≤ n) (k : ℕ) {α : ℝ} (hα : 0 < α) :
    funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
      (∏ i ∈ Finset.range k, (α + 2 + 2 * i - k) / (α + 1 + i)) *
        ((sphereMeasure (n - 1)).real univ * ((1 + Real.cos (π * (α + k))) *
          (Real.Gamma ((α + k + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
            (2 * Real.Gamma ((α + k + n) / 2))))) := by
  rw [funkHeckeCoefficient_re_cpow_eq_prod (by omega) k hα,
    funkHeckeCoefficient_zero_re_cpow hn (by positivity)]

/-- **The closed form of `λ_{k+1}(Im t^α)`** [DSS92, III.4.3, (4.17), p. 344], `n ≥ 2`, `α > 0`:
`−∏_{i<k} (α + 1 + 2i − k)/(α + 1 + i) · σ sin π(α + k) Γ((α+k+2)/2) Γ((n−1)/2)/
(2Γ((α+k+n+1)/2))`. -/
theorem funkHeckeCoefficient_im_cpow_closedForm (hn : 2 ≤ n) (k : ℕ) {α : ℝ} (hα : 0 < α) :
    funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      -((∏ i ∈ Finset.range k, (α + 1 + 2 * i - k) / (α + 1 + i)) *
        ((sphereMeasure (n - 1)).real univ * (Real.sin (π * (α + k)) *
          (Real.Gamma ((α + k + 2) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
            (2 * Real.Gamma ((α + k + n + 1) / 2)))))) := by
  rw [funkHeckeCoefficient_im_cpow_eq_prod (by omega) k hα,
    funkHeckeCoefficient_one_im_cpow hn (by positivity)]
  ring

end CliffordAnalysis
