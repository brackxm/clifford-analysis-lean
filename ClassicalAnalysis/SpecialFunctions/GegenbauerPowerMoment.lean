/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.GegenbauerExponentialIntegral
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Gegenbauer constants of [PSS17b, Examples 1–2]

Clifford-free. The equalities [PSS17b, pp. 12–13] uses to evaluate the integrals of Theorem 5:

* `gegenbauerPolynomial_eval_one_eq_Gamma` — **`C_k^ν(1) = Γ(2ν + k)/(k! Γ(2ν))`** [PSS17b,
  p. 13], `ν > 0`;
* `Gamma_half_odd` — **`Γ(n/2) = √π (n − 2)!!/2^{(n−1)/2}`** for odd `n` [PSS17b, p. 13];
  `Gamma_half_ne_printed` — the display is false for `n = 2` (`Γ(1) = 1 ≠ √(π/2)`);
* the exponential Gegenbauer integral of [PSS17b, p. 13] is `integral_cexp_mul_gegenbauer`
  (`GegenbauerExponentialIntegral.lean`); normalized by `C_k^ν(1)` it is
  `integral_cexp_mul_gegenbauer_div_eval_one`:
  `C_k^ν(1)⁻¹ ∫_{−1}^{1} e^{iat} C_k^ν(t)(1 − t²)^{ν−1/2} dt = √π 2^ν Γ(ν + 1/2) iᵏ a^{−ν} J_{k+ν}(a)`;
* `planeWaveBesselConstant m = √π 2^{(m−2)/2} Γ((m − 1)/2)`, the constant of
  `r^{−k} C_k(1)⁻¹ ∫ e^{irt} C_k(t)(1 − t²)^{(m−3)/2} dt = κₘ iᵏ r^{−(k+m/2−1)} J_{k+m/2−1}(r)`;
  `planeWaveBesselConstant_odd` — `κₘ = √(2π)(m − 3)!!` for odd `m`, the printed constant;
  `planeWaveBesselConstant_even` — `κₘ = π (m − 3)!!` for even `m`, so the printed `√(2π)(m − 3)!!`
  is wrong there;
* `integral_pow_mul_gegenbauer` — **the moments**
  `∫_{−1}^{1} t^{j+2r} C_j^ν(t)(1 − t²)^{ν−1/2} dt = C_j^ν(1) (j + 2r)! √π Γ(ν + 1/2)/(2^{j+2r} r!
  Γ(ν + j + r + 1))`, and `integral_zero_one_pow_mul_gegenbauer` — **the display of [PSS17b,
  p. 13]** `∫₀¹ t^{k+2ρ} C_k^ν(t)(1 − t²)^{ν−1/2} dt = Γ(2ν + k)Γ(2ρ + k + 1)Γ(ν + 1/2)Γ(ρ + 1/2)/
  (2^{k+1} Γ(2ν)Γ(2ρ + 1) k! Γ(k + ν + ρ + 1))`, for natural `ρ` (the cases the paper uses).

## Departures from the source

* The moment display is proved for natural `ρ`, the only values used in [PSS17b, Example 2].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Polynomial Finset
open scoped Nat

namespace ClassicalAnalysis

/-! ## `C_k^ν(1)` and `Γ(n/2)` -/

/-- **`C_k^ν(1) = Γ(2ν + k)/(k! Γ(2ν))`** [PSS17b, p. 13], `ν > 0`. -/
theorem gegenbauerPolynomial_eval_one_eq_Gamma {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    (gegenbauerPolynomial ν k).eval 1 = Gamma (2 * ν + k) / ((k ! : ℝ) * Gamma (2 * ν)) := by
  rw [gegenbauerPolynomial_eval_one, Gamma_add_nat_eq_mul_ascPochhammer
    (fun i _ => (by positivity : (0 : ℝ) < 2 * ν + i).ne')]
  have : Gamma (2 * ν) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  field_simp

/-- `Γ(j + 1/2) = √π (2j)!/(4ʲ j!)`. -/
theorem Gamma_nat_add_half_eq (j : ℕ) :
    Gamma (j + 1 / 2) = √π * (2 * j)! / (4 ^ j * j !) := by
  induction j with
  | zero => simpa using Real.Gamma_one_half_eq
  | succ j ih =>
    rw [show ((j + 1 : ℕ) : ℝ) + 1 / 2 = (j + 1 / 2) + 1 by push_cast; ring,
      Gamma_add_one (by positivity), ih, show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
      Nat.factorial_succ (2 * j + 1), Nat.factorial_succ (2 * j), Nat.factorial_succ j]
    push_cast
    field_simp
    ring

/-- `(2j − 1)!! = (2j)!/(2ʲ j!)`. -/
theorem doubleFactorial_two_mul_sub_one (j : ℕ) :
    ((2 * j - 1)‼ : ℝ) = (2 * j)! / (2 ^ j * j !) := by
  rcases j with _ | j
  · simp
  · have h := Nat.factorial_eq_mul_doubleFactorial (2 * j + 1)
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, Nat.doubleFactorial_two_mul] at h
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, h]
    push_cast
    field_simp

/-- **`Γ(n/2) = √π (n − 2)!!/2^{(n−1)/2}` for odd `n`** [PSS17b, p. 13]. -/
theorem Gamma_half_odd {n : ℕ} (hn : Odd n) :
    Gamma (n / 2) = √π * ((n - 2)‼ : ℝ) / 2 ^ (((n : ℝ) - 1) / 2) := by
  obtain ⟨j, rfl⟩ := hn
  have e1 : ((2 * j + 1 : ℕ) : ℝ) / 2 = j + 1 / 2 := by push_cast; ring
  have e2 : (((2 * j + 1 : ℕ) : ℝ) - 1) / 2 = (j : ℝ) := by push_cast; ring
  have e3 : 2 * j + 1 - 2 = 2 * j - 1 := by omega
  rw [e1, e2, e3, Real.rpow_natCast, Gamma_nat_add_half_eq, doubleFactorial_two_mul_sub_one,
    show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
  field_simp

/-- **The display `Γ(n/2) = √π (n − 2)!!/2^{(n−1)/2}` of [PSS17b, p. 13] is false for `n = 2`**:
`Γ(1) = 1`, while the right side is `√π/√2 = √(π/2)`. -/
theorem Gamma_half_ne_printed :
    Gamma ((2 : ℕ) / 2) ≠ √π * (((2 : ℕ) - 2)‼ : ℝ) / 2 ^ ((((2 : ℕ) : ℝ) - 1) / 2) := by
  have h1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  have h2 : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  have h0 : ((2 : ℕ) - 2)‼ = 1 := rfl
  rw [h1, h2, Real.Gamma_one, h0, Nat.cast_one, mul_one, ← Real.sqrt_eq_rpow]
  intro h
  have h2pos : (0 : ℝ) < √2 := by positivity
  have hsq : √π = √2 := by field_simp at h; linarith
  have := congrArg (· ^ 2) hsq
  simp only [Real.sq_sqrt pi_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
  linarith [pi_gt_three]

/-! ## The exponential integral normalized by `C_k^ν(1)` -/

/-- **[PSS17b, p. 13]**, normalized: for `ν > 0` and `a > 0`,
`C_k^ν(1)⁻¹ ∫_{−1}^{1} e^{iat} C_k^ν(t)(1 − t²)^{ν−1/2} dt = √π 2^ν Γ(ν + 1/2) a^{−ν} J_{k+ν}(a) iᵏ`. -/
theorem integral_cexp_mul_gegenbauer_div_eval_one {ν : ℝ} (hν : 0 < ν) (k : ℕ) {a : ℝ}
    (ha : 0 < a) :
    ((((gegenbauerPolynomial ν k).eval 1)⁻¹ : ℝ) : ℂ) * ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * a * t) *
        (((1 - t ^ 2) ^ (ν - 1 / 2) * (gegenbauerPolynomial ν k).eval t : ℝ) : ℂ) =
      ((√π * 2 ^ ν * Gamma (ν + 1 / 2) * a ^ (-ν) * besselJ (k + ν) a : ℝ) : ℂ) *
        Complex.I ^ k := by
  rw [integral_cexp_mul_gegenbauer hν k ha, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [gegenbauerPolynomial_eval_one_eq_Gamma hν k]
  have hdup := Real.Gamma_mul_Gamma_add_half ν
  have hG : Gamma ν ≠ 0 := (Gamma_pos_of_pos hν).ne'
  have hG2 : Gamma (2 * ν) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hGk : Gamma (k + 2 * ν) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hk : ((k ! : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (1 - ν) = 2 ^ (1 - 2 * ν) * 2 ^ ν := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have hhalf : Gamma (ν + 1 / 2) = Gamma (2 * ν) * 2 ^ (1 - 2 * ν) * √π / Gamma ν := by
    rw [← hdup]; field_simp
  rw [show (2 : ℝ) * ν + k = k + 2 * ν by ring, h2, hhalf]
  obtain ⟨s, hs⟩ : ∃ s, s = √π := ⟨_, rfl⟩
  have hss : s * s = π := by rw [hs]; exact Real.mul_self_sqrt pi_pos.le
  rw [← hs, ← hss]
  field_simp

/-- **The constant `κₘ = √π 2^{(m−2)/2} Γ((m − 1)/2)`** of
`r^{−k} C_k(1)⁻¹ ∫_{−1}^{1} e^{irt} C_k(t)(1 − t²)^{(m−3)/2} dt = κₘ iᵏ r^{−(k+m/2−1)} J_{k+m/2−1}(r)`
[PSS17b, p. 13], `C_k = C_k^{(m−2)/2}`. -/
def planeWaveBesselConstant (m : ℕ) : ℝ := √π * 2 ^ (((m : ℝ) - 2) / 2) * Gamma (((m : ℝ) - 1) / 2)

/-- **The exponential integral of [PSS17b, p. 13]**, for `m ≥ 3` and `r > 0`:
`r^{−k} C_k(1)⁻¹ ∫_{−1}^{1} e^{irt} C_k(t)(1 − t²)^{(m−3)/2} dt = κₘ iᵏ r^{−(k+m/2−1)}
J_{k+m/2−1}(r)`, `κₘ = planeWaveBesselConstant m`. -/
theorem integral_cexp_mul_gegenbauer_planeWave {m : ℕ} (hm : 3 ≤ m) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ((r ^ k)⁻¹ : ℂ) * ((((gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval 1)⁻¹ : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * r * t) *
          (((gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t *
            (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) : ℝ) : ℂ) =
      ((planeWaveBesselConstant m * r ^ (-((k : ℝ) + m / 2 - 1)) *
        besselJ ((k : ℝ) + m / 2 - 1) r : ℝ) : ℂ) * Complex.I ^ k := by
  have hν : (0 : ℝ) < ((m : ℝ) - 2) / 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h := integral_cexp_mul_gegenbauer_div_eval_one hν k hr
  have hw : ((m : ℝ) - 2) / 2 - 1 / 2 = ((m : ℝ) - 3) / 2 := by ring
  rw [hw] at h
  have e : (fun t : ℝ => Complex.exp (Complex.I * r * t) *
      (((gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) : ℝ) : ℂ)) = fun t : ℝ => Complex.exp (Complex.I * r * t) *
      (((1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t :
        ℝ) : ℂ) := by
    funext t; rw [mul_comm ((gegenbauerPolynomial _ k).eval t)]
  rw [e, mul_assoc, h, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  rw [planeWaveBesselConstant, show ((m : ℝ) - 1) / 2 = ((m : ℝ) - 2) / 2 + 1 / 2 by ring,
    show (k : ℝ) + m / 2 - 1 = k + ((m : ℝ) - 2) / 2 by ring, Real.rpow_neg hr.le,
    Real.rpow_neg hr.le, Real.rpow_add hr, Real.rpow_natCast]
  have : r ^ k ≠ 0 := pow_ne_zero _ hr.ne'
  field_simp

/-- **`κₘ = √(2π)(m − 3)!!` for odd `m ≥ 3`**: the printed constant of [PSS17b, p. 13]. -/
theorem planeWaveBesselConstant_odd {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m) :
    planeWaveBesselConstant m = √(2 * π) * ((m - 3)‼ : ℝ) := by
  obtain ⟨j, rfl⟩ := hodd
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have e1 : (((2 * (i + 1) + 1 : ℕ) : ℝ) - 1) / 2 = (i : ℝ) + 1 := by push_cast; ring
  have e2 : (((2 * (i + 1) + 1 : ℕ) : ℝ) - 2) / 2 = (i : ℝ) + 1 / 2 := by push_cast; ring
  have e3 : 2 * (i + 1) + 1 - 3 = 2 * i := by omega
  rw [planeWaveBesselConstant, e1, e2, e3, Real.Gamma_nat_eq_factorial, Nat.doubleFactorial_two_mul,
    Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

/-- **`κₘ = π (m − 3)!!` for even `m ≥ 4`**: the printed `√(2π)(m − 3)!!` of [PSS17b, p. 13]
holds only for odd `m`. -/
theorem planeWaveBesselConstant_even {m : ℕ} (hm : 4 ≤ m) (hev : Even m) :
    planeWaveBesselConstant m = π * ((m - 3)‼ : ℝ) := by
  obtain ⟨j, rfl⟩ := hev
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  have e1 : ((((i + 2) + (i + 2) : ℕ) : ℝ) - 1) / 2 = ((i + 1 : ℕ) : ℝ) + 1 / 2 := by
    push_cast; ring
  have e2 : ((((i + 2) + (i + 2) : ℕ) : ℝ) - 2) / 2 = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
  have e3 : (i + 2) + (i + 2) - 3 = 2 * (i + 1) - 1 := by omega
  rw [planeWaveBesselConstant, e1, e2, e3, Gamma_nat_add_half_eq, doubleFactorial_two_mul_sub_one,
    Real.rpow_natCast]
  have h4 : ((4 : ℝ)) ^ (i + 1) = 2 ^ (i + 1) * 2 ^ (i + 1) := by rw [← mul_pow]; norm_num
  rw [h4]
  obtain ⟨s, hs⟩ : ∃ s, s = √π := ⟨_, rfl⟩
  have hss : s * s = π := by rw [hs]; exact Real.mul_self_sqrt pi_pos.le
  rw [← hs, ← hss]
  field_simp

/-- `κ₄ = π ≠ √(2π)`: **the printed constant `√(2π)(m − 3)!!` of [PSS17b, p. 13] is false for
`m = 4`**. -/
theorem planeWaveBesselConstant_four_ne_printed :
    planeWaveBesselConstant 4 ≠ √(2 * π) * ((4 - 3)‼ : ℝ) := by
  have h1 : (4 - 3)‼ = 1 := rfl
  rw [planeWaveBesselConstant_even le_rfl ⟨2, rfl⟩, h1, Nat.cast_one, mul_one, mul_one]
  intro h
  have := congrArg (· ^ 2) h
  simp only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * π)] at this
  nlinarith [pi_gt_three]

/-- **The display `r^{−k} C_k(1)⁻¹ ∫ e^{irt} C_k(t)(1 − t²)^{(m−3)/2} dt = √(2π)(m − 3)!! iᵏ
r^{−(k+m/2−1)} J_{k+m/2−1}(r)` of [PSS17b, p. 13] is false for `m = 4`** (`k = 0`, `r = 1`): the
left side is `π J₁(1)` (`integral_cexp_mul_gegenbauer_planeWave`), and if it were also `√(2π) J₁(1)`,
then `J₁(1) = 0` and `∫_{−1}^{1} e^{it}(1 − t²)^{1/2} dt = 0`, whose real part
`∫_{−1}^{1} cos t (1 − t²)^{1/2} dt` is positive. -/
theorem integral_cexp_mul_gegenbauer_four_ne_printed :
    (((1 : ℝ) ^ 0)⁻¹ : ℂ) * ((((gegenbauerPolynomial ((((4 : ℕ) : ℝ) - 2) / 2) 0).eval 1)⁻¹ : ℝ) : ℂ) *
        ∫ t in (-1 : ℝ)..1, Complex.exp (Complex.I * (1 : ℝ) * t) *
          (((gegenbauerPolynomial ((((4 : ℕ) : ℝ) - 2) / 2) 0).eval t *
            (1 - t ^ 2) ^ ((((4 : ℕ) : ℝ) - 3) / 2) : ℝ) : ℂ) ≠
      ((√(2 * π) * ((4 - 3)‼ : ℝ) * (1 : ℝ) ^ (-(((0 : ℕ) : ℝ) + ((4 : ℕ) : ℝ) / 2 - 1)) *
        besselJ (((0 : ℕ) : ℝ) + ((4 : ℕ) : ℝ) / 2 - 1) 1 : ℝ) : ℂ) * Complex.I ^ 0 := by
  intro h
  have htrue := integral_cexp_mul_gegenbauer_planeWave (m := 4) (by norm_num) 0 one_pos
  rw [htrue] at h
  have h1 : (4 - 3)‼ = 1 := rfl
  simp only [Real.one_rpow, mul_one, pow_zero, h1, Nat.cast_one] at h
  have hJ : besselJ (((0 : ℕ) : ℝ) + ((4 : ℕ) : ℝ) / 2 - 1) 1 = 0 := by
    have h' := Complex.ofReal_injective h
    rw [planeWaveBesselConstant_even le_rfl ⟨2, rfl⟩, h1, Nat.cast_one, mul_one] at h'
    have hne : π ≠ √(2 * π) := by
      intro e
      have := congrArg (· ^ 2) e
      simp only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * π)] at this
      nlinarith [pi_gt_three]
    by_contra hJ
    exact hne (mul_right_cancel₀ hJ h')
  have hzero := integral_cexp_mul_gegenbauer_planeWave (m := 4) (by norm_num) 0 one_pos
  simp only [hJ, mul_zero, zero_mul, Complex.ofReal_zero, pow_zero, inv_one, one_mul,
    gegenbauerPolynomial_zero, eval_one, Complex.ofReal_one] at hzero
  -- the real part of the integral is positive
  have hw : (((4 : ℕ) : ℝ) - 3) / 2 = 1 / 2 := by norm_num
  rw [hw] at hzero
  have hc : Continuous fun t : ℝ => Complex.exp (Complex.I * 1 * t) *
      (((1 - t ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    refine (Complex.continuous_exp.comp (by fun_prop)).mul (Complex.continuous_ofReal.comp ?_)
    exact (continuous_const.sub (continuous_pow 2)).rpow_const fun _ => Or.inr (by norm_num)
  have hre := congrArg Complex.re hzero
  rw [Complex.zero_re, ← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)] at hre
  have hpos : 0 < ∫ t in (-1 : ℝ)..1, Complex.reCLM (Complex.exp (Complex.I * 1 * t) *
      (((1 - t ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((Complex.reCLM.continuous.comp hc).intervalIntegrable _ _) (fun t ht => ?_) (by norm_num)
    rw [Complex.reCLM_apply, Complex.re_mul_ofReal, mul_one, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re]
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    refine mul_pos (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) (Real.rpow_pos_of_pos h1t _)
    · linarith [ht.1, pi_gt_three]
    · linarith [ht.2, pi_gt_three]
  linarith

/-! ## The moments -/

/-- **The moments of `C_j^ν`**: for `ν > 0`,
`∫_{−1}^{1} t^{j+2r} C_j^ν(t)(1 − t²)^{ν−1/2} dt
  = C_j^ν(1) (j + 2r)! √π Γ(ν + 1/2)/(2^{j+2r} r! Γ(ν + j + r + 1))`. -/
theorem integral_pow_mul_gegenbauer {ν : ℝ} (hν : 0 < ν) (j r : ℕ) :
    ∫ t in (-1 : ℝ)..1, t ^ (j + 2 * r) * (gegenbauerPolynomial ν j).eval t *
        (1 - t ^ 2) ^ (ν - 1 / 2) =
      (gegenbauerPolynomial ν j).eval 1 * ((j + 2 * r)! * √π * Gamma (ν + 1 / 2) /
        (2 ^ (j + 2 * r) * r ! * Gamma (ν + j + r + 1))) := by
  have h := integral_pow_div_factorial_mul_gegenbauer_add_two_mul hν j r
  have hf : (((j + 2 * r)! : ℕ) : ℝ) ≠ 0 := by positivity
  have e : ∫ t in (-1 : ℝ)..1, t ^ (j + 2 * r) * (gegenbauerPolynomial ν j).eval t *
      (1 - t ^ 2) ^ (ν - 1 / 2) = ((j + 2 * r)! : ℝ) * ∫ t in (-1 : ℝ)..1,
        t ^ (j + 2 * r) / ((j + 2 * r)! : ℝ) *
          ((1 - t ^ 2) ^ (ν - 1 / 2) * (gegenbauerPolynomial ν j).eval t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    field_simp
  rw [e, h, gegenbauerPolynomial_eval_one_eq_Gamma hν, gegenbauerPowerCoeff,
    show j + 2 * r - r + 1 = j + r + 1 by omega]
  have hpoch := Gamma_add_nat_eq_mul_ascPochhammer (y := ν) (n := j + r + 1)
    (fun i _ => (by positivity : (0 : ℝ) < ν + i).ne')
  have hdup := Real.Gamma_mul_Gamma_add_half ν
  have hG : Gamma ν ≠ 0 := (Gamma_pos_of_pos hν).ne'
  have hG2 : Gamma (2 * ν) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hGr : Gamma (ν + j + r + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hjν : (j : ℝ) + ν ≠ 0 := by positivity
  push_cast at hpoch ⊢
  rw [show ν + ((j : ℝ) + r + 1) = ν + j + r + 1 by ring] at hpoch
  have hev : (ascPochhammer ℝ (j + r + 1)).eval ν = Gamma (ν + j + r + 1) / Gamma ν := by
    rw [hpoch]; field_simp
  have hhalf : Gamma (ν + 1 / 2) = Gamma (2 * ν) * 2 ^ (1 - 2 * ν) * √π / Gamma ν := by
    rw [← hdup]; field_simp
  rw [show (j : ℝ) + 2 * r - 2 * r + ν = j + ν by ring, hev, hhalf,
    show (2 : ℝ) * ν + j = j + 2 * ν by ring]
  obtain ⟨s, hs⟩ : ∃ s, s = √π := ⟨_, rfl⟩
  have hss : s * s = π := by rw [hs]; exact Real.mul_self_sqrt pi_pos.le
  rw [← hs, ← hss]
  field_simp

/-- **The moment display of [PSS17b, p. 13]**, for natural `ρ`: for `ν > 0`,
`∫₀¹ t^{k+2ρ} C_k^ν(t)(1 − t²)^{ν−1/2} dt = Γ(2ν + k)Γ(2ρ + k + 1)Γ(ν + 1/2)Γ(ρ + 1/2)/
(2^{k+1} Γ(2ν)Γ(2ρ + 1) k! Γ(k + ν + ρ + 1))`: the integrand is even, and
`integral_pow_mul_gegenbauer`. -/
theorem integral_zero_one_pow_mul_gegenbauer {ν : ℝ} (hν : 0 < ν) (k ρ : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ (k + 2 * ρ) * (gegenbauerPolynomial ν k).eval t *
        (1 - t ^ 2) ^ (ν - 1 / 2) =
      Gamma (2 * ν + k) * Gamma (2 * ρ + k + 1) * Gamma (ν + 1 / 2) * Gamma (ρ + 1 / 2) /
        (2 ^ (k + 1) * Gamma (2 * ν) * Gamma (2 * ρ + 1) * k ! * Gamma (k + ν + ρ + 1)) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t => t ^ (k + 2 * ρ) * (gegenbauerPolynomial ν k).eval t *
      (1 - t ^ 2) ^ (ν - 1 / 2) := ⟨_, rfl⟩
  have heven : ∀ t, f (-t) = f t := fun t => by
    have h1 : ((-1 : ℝ)) ^ (k + 2 * ρ) * (-1) ^ k = 1 := by
      rw [← pow_add, show k + 2 * ρ + k = 2 * (k + ρ) by ring, pow_mul, neg_one_sq, one_pow]
    rw [hf]
    dsimp only
    rw [neg_pow t, gegenbauerPolynomial_eval_neg, neg_sq]
    calc (-1) ^ (k + 2 * ρ) * t ^ (k + 2 * ρ) * ((-1) ^ k * (gegenbauerPolynomial ν k).eval t) *
          (1 - t ^ 2) ^ (ν - 1 / 2) = ((-1) ^ (k + 2 * ρ) * (-1) ^ k) * (t ^ (k + 2 * ρ) *
            (gegenbauerPolynomial ν k).eval t * (1 - t ^ 2) ^ (ν - 1 / 2)) := by ring
      _ = _ := by rw [h1, one_mul]
  have hint : IntervalIntegrable f MeasureTheory.volume (-1) 1 := by
    have h := intervalIntegrable_gegenbauerIntegrand (μ := ν) (by linarith)
      (Polynomial.X ^ (k + 2 * ρ) * gegenbauerPolynomial ν k)
    have e : f = fun t => (1 - t ^ 2) ^ (ν - 1 / 2) *
        (Polynomial.X ^ (k + 2 * ρ) * gegenbauerPolynomial ν k).eval t := by
      rw [hf]; funext t; simp only [eval_mul, eval_pow, eval_X]; ring
    rw [e]; exact h
  have hs1 : Set.uIcc (-1 : ℝ) 0 ⊆ Set.uIcc (-1) 1 := by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc le_rfl (by norm_num)
  have hs2 : Set.uIcc (0 : ℝ) 1 ⊆ Set.uIcc (-1) 1 := by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc (by norm_num) le_rfl
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hs1)
    (hint.mono_set hs2)
  have hneg : ∫ t in (-1 : ℝ)..0, f t = ∫ t in (0 : ℝ)..1, f t := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f
    simp only [neg_zero] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun t _ => heven t
  have hfull := integral_pow_mul_gegenbauer hν k ρ
  rw [← hf] at hfull ⊢
  have hhalf : ∫ t in (0 : ℝ)..1, f t = (∫ t in (-1 : ℝ)..1, f t) / 2 := by
    rw [← hsplit, hneg]; ring
  rw [hhalf, hfull, gegenbauerPolynomial_eval_one_eq_Gamma hν,
    show (2 : ℝ) * ρ + k + 1 = ((k + 2 * ρ : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, show (2 : ℝ) * ρ + 1 = ((2 * ρ : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Gamma_nat_add_half_eq,
    show (k : ℝ) + ν + ρ + 1 = ν + k + ρ + 1 by ring,
    show (4 : ℝ) ^ ρ = 2 ^ (2 * ρ) by rw [pow_mul]; norm_num]
  have hG2 : Gamma (2 * ν) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hGr : Gamma (ν + k + ρ + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  field_simp
  ring

end ClassicalAnalysis
