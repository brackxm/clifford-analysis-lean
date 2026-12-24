/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.BesselRatioProfile
public import ClassicalAnalysis.Gegenbauer.Rodrigues

/-!
# Gegenbauer–Bessel series

Clifford-free.  [DBDS11, §3, p. 7].  The series `∑_k c_k z^{−λ} J_{k+λ}(z) C_k^λ(w)` of the
kernels of [DBDS11] converge absolutely and uniformly for `|w| ≤ 1`, `z > 0` fixed, as soon as the
coefficients grow at most geometrically: `|J_{k+μ}(z)| ≤ (z/2)^{μ+k}/(Γ(μ + 1) k!)` for `μ ≥ 0`
(`abs_besselJ_add_nat_le`, from `|Λ_ν| ≤ 1/Γ(ν + 1)`), and `|C_k^λ(w)| ≤ (3 + 4|λ|)^k` on
`[−1, 1]` (`abs_gegenbauerPolynomial_eval_le_pow`, from the three-term recurrence).  The paper's
"`α_k` a rational function of `k`" is the polynomial bound `|c_k| ≤ C (1 + k)^N` of
`exists_summable_bound_besselGegenbauerSeries`; the sum is then continuous in `w` on `[−1, 1]`
(`continuousOn_besselGegenbauerSeries`).

## Main results

* `abs_gegenbauerPolynomial_eval_le_pow` — `|C_k^λ(w)| ≤ (3 + 4|λ|)^k` for `|w| ≤ 1`.
* `abs_besselJ_add_nat_le` — the bounds of `J_ν` by its first term.
* `summable_mul_pow_mul_abs_besselJ` — `∑ C R^k |J_{k+μ}(z)| < ∞`.
* `exists_summable_bound_besselGegenbauerSeries`, `summable_besselGegenbauerSeries`,
  `continuousOn_besselGegenbauerSeries` — the series with polynomially bounded coefficients.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set Filter Polynomial Topology
open scoped Nat

namespace ClassicalAnalysis

/-- **`|C_k^λ(w)| ≤ (3 + 4|λ|)^k`** for `|w| ≤ 1`, by the three-term recurrence. -/
theorem abs_gegenbauerPolynomial_eval_le_pow (μ : ℝ) {w : ℝ} (hw : |w| ≤ 1) (k : ℕ) :
    |(gegenbauerPolynomial μ k).eval w| ≤ (3 + 4 * |μ|) ^ k := by
  set L := |μ| with hL
  have hL0 : 0 ≤ L := abs_nonneg μ
  set B := 3 + 4 * L with hB
  have hB1 : 1 ≤ B := by linarith
  have two : ∀ k : ℕ, |(gegenbauerPolynomial μ k).eval w| ≤ B ^ k ∧
      |(gegenbauerPolynomial μ (k + 1)).eval w| ≤ B ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp only [zero_add, gegenbauerPolynomial_one, eval_mul, eval_C, eval_X, pow_one, abs_mul,
        abs_two]
      have := mul_le_mul_of_nonneg_left hw (abs_nonneg μ)
      rw [hB, hL]
      nlinarith [abs_nonneg w, abs_nonneg μ]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨h0, h1⟩ := ih
      rw [show k + 1 + 1 = k + 2 by ring, gegenbauerPolynomial_add_two]
      simp only [eval_mul, eval_sub, eval_C, eval_X]
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by linarith
      rw [abs_mul, abs_inv, abs_of_pos hk2]
      have hA : |2 * ((k : ℝ) + 1 + μ) * w * (gegenbauerPolynomial μ (k + 1)).eval w| ≤
          2 * ((k : ℝ) + 1 + L) * B ^ (k + 1) := by
        rw [abs_mul, abs_mul, abs_mul, abs_two]
        have : |(k : ℝ) + 1 + μ| ≤ (k : ℝ) + 1 + L := by
          rw [hL]; exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (by linarith)])
        have hp := pow_pos (by linarith : (0 : ℝ) < B) (k + 1)
        calc 2 * |(k : ℝ) + 1 + μ| * |w| * |(gegenbauerPolynomial μ (k + 1)).eval w|
            ≤ 2 * ((k : ℝ) + 1 + L) * 1 * B ^ (k + 1) := by gcongr
          _ = _ := by ring
      have hC : |((k : ℝ) + 2 * μ) * (gegenbauerPolynomial μ k).eval w| ≤
          ((k : ℝ) + 2 * L) * B ^ k := by
        rw [abs_mul]
        have : |(k : ℝ) + 2 * μ| ≤ (k : ℝ) + 2 * L := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg hk, abs_mul, abs_two]
        gcongr
      have hsub := abs_sub _ _ |>.trans (add_le_add hA hC)
      rw [inv_mul_le_iff₀ hk2]
      refine (show |2 * ((k : ℝ) + 1 + μ) * w * (gegenbauerPolynomial μ (k + 1)).eval w -
          ((k : ℝ) + 2 * μ) * (gegenbauerPolynomial μ k).eval w| ≤ _ from hsub).trans ?_
      have hpk := pow_pos (by linarith : (0 : ℝ) < B) k
      have key : 2 * ((k : ℝ) + 1 + L) * B + ((k : ℝ) + 2 * L) ≤ ((k : ℝ) + 2) * B ^ 2 := by
        rw [hB]
        nlinarith [mul_nonneg hk hL0, mul_nonneg hL0 hL0, mul_nonneg hk (mul_nonneg hL0 hL0)]
      calc 2 * ((k : ℝ) + 1 + L) * B ^ (k + 1) + ((k : ℝ) + 2 * L) * B ^ k
          = (2 * ((k : ℝ) + 1 + L) * B + ((k : ℝ) + 2 * L)) * B ^ k := by ring
        _ ≤ ((k : ℝ) + 2) * B ^ 2 * B ^ k := by gcongr
        _ = ((k : ℝ) + 2) * B ^ (k + 2) := by ring
  exact (two k).1

/-- `|J_ν(z)| ≤ (z/2)^ν/Γ(ν + 1)` for `ν ≥ −1/2`, `z > 0`. -/
private theorem abs_besselJ_le {ν z : ℝ} (hν : -1 / 2 ≤ ν) (hz : 0 < z) :
    |besselJ ν z| ≤ (z / 2) ^ ν / Gamma (ν + 1) := by
  rw [besselJ_eq_rpow_mul_normalizedBessel ν hz, abs_mul,
    abs_of_pos (rpow_pos_of_pos (by positivity) ν), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (abs_normalizedBessel_le_inv_gamma hν (sq_nonneg z))
    (rpow_pos_of_pos (by positivity) ν).le

/-- `Γ(μ + 1) k! ≤ Γ(k + μ + 1)` for `μ ≥ 0`. -/
theorem gamma_mul_factorial_le_gamma {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    Gamma (μ + 1) * (k ! : ℝ) ≤ Gamma (k + μ + 1) := by
  have hpos : 0 < μ + 1 := by linarith
  rw [show (k : ℝ) + μ + 1 = (μ + 1) + k by ring, Gamma_add_nat_eq_ascPochhammer_mul hpos k,
    mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Gamma_pos_of_pos hpos).le
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    have : (0 : ℝ) ≤ k ! := by positivity
    nlinarith [k.cast_nonneg (α := ℝ)]

/-- `|J_{k+μ}(z)| ≤ (z/2)^μ/Γ(μ + 1) · (z/2)^k/k!` for `μ ≥ 0`, `z > 0`. -/
theorem abs_besselJ_add_nat_le {μ z : ℝ} (hμ : 0 ≤ μ) (hz : 0 < z) (k : ℕ) :
    |besselJ (k + μ) z| ≤ (z / 2) ^ μ / Gamma (μ + 1) * ((z / 2) ^ k / (k ! : ℝ)) := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  refine (abs_besselJ_le (by linarith) hz).trans ?_
  have hG := Gamma_pos_of_pos (by linarith : (0 : ℝ) < μ + 1)
  have hf : (0 : ℝ) < k ! := by positivity
  have hle := gamma_mul_factorial_le_gamma hμ k
  rw [rpow_add (by positivity), rpow_natCast,
    div_le_iff₀ (Gamma_pos_of_pos (by linarith : (0 : ℝ) < k + μ + 1))]
  calc (z / 2) ^ k * (z / 2) ^ μ = (z / 2) ^ μ / Gamma (μ + 1) * ((z / 2) ^ k / (k ! : ℝ)) *
        (Gamma (μ + 1) * (k ! : ℝ)) := by field_simp
    _ ≤ _ := by gcongr

/-- **`∑ C R^k |J_{k+μ}(z)| < ∞`** for `μ ≥ 0`, `z > 0`, `R ≥ 0`. -/
theorem summable_mul_pow_mul_abs_besselJ {μ z : ℝ} (hμ : 0 ≤ μ) (hz : 0 < z) (C : ℝ) {R : ℝ}
    (hR : 0 ≤ R) : Summable fun k : ℕ => C * R ^ k * |besselJ (k + μ) z| := by
  have hs : Summable fun k : ℕ => |C| * ((z / 2) ^ μ / Gamma (μ + 1)) * ((R * (z / 2)) ^ k /
      (k ! : ℝ)) := (Real.summable_pow_div_factorial _).mul_left _
  refine Summable.of_norm_bounded hs fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hR k), abs_abs]
  have hb := abs_besselJ_add_nat_le hμ hz k
  calc |C| * R ^ k * |besselJ (k + μ) z| ≤ |C| * R ^ k *
        ((z / 2) ^ μ / Gamma (μ + 1) * ((z / 2) ^ k / (k ! : ℝ))) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- `(1 + k)^N ≤ (2^N)^k`. -/
theorem one_add_pow_le_two_pow_pow (N k : ℕ) : (1 + (k : ℝ)) ^ N ≤ ((2 : ℝ) ^ N) ^ k := by
  rw [← pow_mul, mul_comm, pow_mul]
  gcongr
  have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  exact_mod_cast (show 1 + k ≤ 2 ^ k by omega)

/-- **The series `∑ c_k z^{−λ} J_{k+λ}(z) C_k^λ(w)`, `|c_k| ≤ C (1 + k)^N`, is dominated
on `[−1, 1]` by a summable sequence**, for `λ ≥ 0`, `z > 0`. -/
theorem exists_summable_bound_besselGegenbauerSeries {lam C : ℝ} {N : ℕ} (hlam : 0 ≤ lam)
    {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ C * (1 + k) ^ N) {z : ℝ} (hz : 0 < z) :
    ∃ M : ℕ → ℝ, Summable M ∧
      ∀ k, ∀ w ∈ Icc (-1 : ℝ) 1, |c k * besselGegenbauerTerm lam k w z| ≤ M k := by
  set B := 3 + 4 * |lam|
  have hB : 0 ≤ B := by positivity
  refine ⟨fun k => C * z ^ (-lam) * (2 ^ N * B) ^ k * |besselJ (k + lam) z|, ?_, ?_⟩
  · exact summable_mul_pow_mul_abs_besselJ hlam hz _ (by positivity)
  · intro k w hw
    have hw' : |w| ≤ 1 := abs_le.2 hw
    have hG := abs_gegenbauerPolynomial_eval_le_pow lam hw' k
    have hck := (hc k).trans (mul_le_mul_of_nonneg_left (one_add_pow_le_two_pow_pow N k)
      ((abs_nonneg _).trans (hc 0) |>.trans (by simp)))
    rw [besselGegenbauerTerm, abs_mul, abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hz _)]
    have hC0 : 0 ≤ C := by
      have := (abs_nonneg _).trans (hc 0); simpa using this
    calc |c k| * (z ^ (-lam) * |besselJ (k + lam) z| *
          |(gegenbauerPolynomial lam k).eval w|)
        ≤ C * ((2 : ℝ) ^ N) ^ k * (z ^ (-lam) * |besselJ (k + lam) z| * B ^ k) := by
          gcongr
      _ = _ := by beta_reduce; rw [mul_pow]; ring

/-- The series converges absolutely on `[−1, 1]`. -/
theorem summable_besselGegenbauerSeries {lam C : ℝ} {N : ℕ} (hlam : 0 ≤ lam) {c : ℕ → ℝ}
    (hc : ∀ k, |c k| ≤ C * (1 + k) ^ N) {z w : ℝ} (hz : 0 < z) (hw : w ∈ Icc (-1 : ℝ) 1) :
    Summable fun k => c k * besselGegenbauerTerm lam k w z := by
  obtain ⟨M, hM, hb⟩ := exists_summable_bound_besselGegenbauerSeries hlam hc hz
  exact Summable.of_norm_bounded hM fun k => by rw [Real.norm_eq_abs]; exact hb k w hw

/-- **The sum is continuous in `w` on `[−1, 1]`.** -/
theorem continuousOn_besselGegenbauerSeries {lam C : ℝ} {N : ℕ} (hlam : 0 ≤ lam) {c : ℕ → ℝ}
    (hc : ∀ k, |c k| ≤ C * (1 + k) ^ N) {z : ℝ} (hz : 0 < z) :
    ContinuousOn (fun w => ∑' k, c k * besselGegenbauerTerm lam k w z) (Icc (-1) 1) := by
  obtain ⟨M, hM, hb⟩ := exists_summable_bound_besselGegenbauerSeries hlam hc hz
  refine continuousOn_tsum (fun k => Continuous.continuousOn ?_) hM
    fun k w hw => by rw [Real.norm_eq_abs]; exact hb k w hw
  simp only [besselGegenbauerTerm]
  fun_prop

end ClassicalAnalysis
