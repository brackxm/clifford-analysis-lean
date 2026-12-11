/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.ConjugatePoissonKernel
public import ClassicalAnalysis.Gegenbauer.UniformBound
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Gegenbauer series of the Poisson and conjugate Poisson kernels

[BVA93, §§1, 4–6]: with `A(r, t) = 1 − 2rt + r²` (`conjPoissonA`), `t ∈ [−1, 1]`, `0 ≤ r < 1`,
and `C_k^μ` the Gegenbauer polynomials,

* `(1 − r²)/A^{m/2} = ∑_k (2k + m − 2)/(m − 2) C_k^{(m−2)/2}(t) rᵏ`, `m ≥ 3`
  (`hasSum_poisson_gegenbauer`), the Poisson kernel of §1;
* `m(1 − r²)/A^{m/2+1} = ∑_k (2k + m) C_k^{m/2}(t) rᵏ` (`hasSum_poissonGamma_gegenbauer`), the
  coefficient of `Γ P_m` in §4;
* `1/A(rs, t)^{(m+2)/2} = ∑_k C_k^{(m+2)/2}(t) rᵏsᵏ` (`hasSum_inv_conjPoissonA_gegenbauer`), §5;
* `F_m(r, t) = ∫₀ʳ ρ^{m−2}/A^{m/2} dρ = ∑_k r^{k+m−1}/(k + m − 1) C_k^{m/2}(t)`, `m ≥ 2`
  (`hasSum_conjPoissonPrimitive_gegenbauer`), the series of §6, by termwise integration under the
  bound `|C_k^μ(t)| ≤ C_k^μ(1)`;
* `∑_k (2k + m)/(k + m − 1) rᵏ C_k^{m/2}(t) = 2/A^{m/2} − (m − 2)F_m(r, t)/r^{m−1}`
  (`hasSum_conjPoisson_gegenbauer`), the first display of §6, and the same value as
  `m ∑_k C_k^{(m+2)/2}(t) rᵏ[1/(k + m − 1) − r²/(k + m + 1)]`
  (`hasSum_conjPoisson_gegenbauer_shifted`), the form of §5 before the recursion
  `(μ + k)C_k^μ = μ[C_k^{μ+1} − C_{k−2}^{μ+1}]`.

The paper's own statements: `Literature/BrackxVanAcker1993ConjugatePoisson.lean`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace ClassicalAnalysis

/-- The Gegenbauer generating function in the variable `A(r, t)`:
`∑_k C_k^μ(t) rᵏ = 1/A(r, t)^μ`, `|t| ≤ 1`, `|r| < 1`. -/
private theorem hasSum_gegenbauer_conjPoissonA (μ : ℝ) {t r : ℝ} (ht : |t| ≤ 1) (hr : |r| < 1) :
    HasSum (fun k => (gegenbauerPolynomial μ k).eval t * r ^ k) (1 / conjPoissonA r t ^ μ) := by
  convert hasSum_gegenbauerPolynomial_eval_mul_pow_of_abs_le_one μ ht hr using 3
  rw [conjPoissonA]; ring

/-- `∑_k |C_k^μ(t)| rᵏ` converges for `μ > 0`, `|t| ≤ 1`, `0 ≤ r < 1`: the terms are bounded by
`C_k^μ(1) rᵏ`, the generating function at `t = 1`. -/
theorem summable_abs_gegenbauer_mul_pow {μ : ℝ} (hμ : 0 < μ) {t r : ℝ} (ht : |t| ≤ 1)
    (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable fun k => |(gegenbauerPolynomial μ k).eval t| * r ^ k := by
  have h1 := (hasSum_gegenbauerPolynomial_eval_mul_pow_of_abs_le_one μ (t := 1) (by simp)
    (show |r| < 1 by rwa [abs_of_nonneg hr0])).summable
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h1
  exact mul_le_mul_of_nonneg_right
    (abs_gegenbauerPolynomial_eval_le_eval_one hμ k (abs_le.1 ht)) (by positivity)

/-- **[BVA93, §1]**: the Poisson kernel as a Gegenbauer series,
`(1 − r²)/A^{m/2} = ∑_k (2k + m − 2)/(m − 2) C_k^{(m−2)/2}(t) rᵏ`, `m ≥ 3`. -/
theorem hasSum_poisson_gegenbauer {m : ℕ} (hm : 3 ≤ m) {t r : ℝ} (ht : |t| ≤ 1) (hr : |r| < 1) :
    HasSum (fun k : ℕ => (2 * k + m - 2) / (m - 2) *
        (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval t * r ^ k)
      ((1 - r ^ 2) / conjPoissonA r t ^ ((m : ℝ) / 2)) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hμ : ((m : ℝ) - 2) / 2 ≠ 0 := by intro h; linarith
  convert (hasSum_add_mul_gegenbauerPolynomial_eval_mul_pow (((m : ℝ) - 2) / 2) ht hr).div_const
    (((m : ℝ) - 2) / 2) using 1
  · funext k
    field_simp
    ring
  · rw [show ((m : ℝ) - 2) / 2 + 1 = (m : ℝ) / 2 by ring,
      show 1 - 2 * t * r + r ^ 2 = conjPoissonA r t by rw [conjPoissonA]; ring, mul_div_assoc,
      mul_div_cancel_left₀ _ hμ]

/-- **[BVA93, §4]**: `m(1 − r²)/A^{m/2+1} = ∑_k (2k + m) C_k^{m/2}(t) rᵏ`, the series of `Γ P_m`. -/
theorem hasSum_poissonGamma_gegenbauer (m : ℕ) {t r : ℝ} (ht : |t| ≤ 1) (hr : |r| < 1) :
    HasSum (fun k : ℕ => (2 * k + m) * (gegenbauerPolynomial ((m : ℝ) / 2) k).eval t * r ^ k)
      (m * (1 - r ^ 2) / conjPoissonA r t ^ ((m : ℝ) / 2 + 1)) := by
  convert (hasSum_add_mul_gegenbauerPolynomial_eval_mul_pow ((m : ℝ) / 2) ht hr).mul_left 2
    using 1
  · funext k; ring
  · rw [conjPoissonA]; ring_nf

/-- **[BVA93, §5]**: `1/A(rs, t)^{(m+2)/2} = ∑_k C_k^{(m+2)/2}(t) rᵏsᵏ`, `|rs| < 1`, the
expansion of `1/|sx − y|^{m+2}`. -/
theorem hasSum_inv_conjPoissonA_gegenbauer (m : ℕ) {t r s : ℝ} (ht : |t| ≤ 1)
    (hrs : |r * s| < 1) :
    HasSum (fun k => (gegenbauerPolynomial (((m : ℝ) + 2) / 2) k).eval t * r ^ k * s ^ k)
      (1 / conjPoissonA (r * s) t ^ (((m : ℝ) + 2) / 2)) := by
  convert hasSum_gegenbauer_conjPoissonA (((m : ℝ) + 2) / 2) ht hrs using 2 with k
  rw [mul_pow]; ring

/-- **[BVA93, §6]**: `F_m(r, t) = ∑_k r^{k+m−1}/(k + m − 1) C_k^{m/2}(t)`, `m ≥ 2`, `|t| ≤ 1`,
`0 ≤ r < 1`, by integrating `ρ^{m−2}/A^{m/2} = ∑_k C_k^{m/2}(t) ρ^{k+m−2}` termwise. -/
theorem hasSum_conjPoissonPrimitive_gegenbauer {m : ℕ} (hm : 2 ≤ m) {t r : ℝ} (ht : |t| ≤ 1)
    (hr0 : 0 ≤ r) (hr : r < 1) :
    HasSum (fun k : ℕ => r ^ (k + m - 1) / (k + m - 1 : ℕ) *
        (gegenbauerPolynomial ((m : ℝ) / 2) k).eval t)
      (conjPoissonPrimitive m r t) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hμ : (0 : ℝ) < (m : ℝ) / 2 := by linarith
  set a : ℕ → ℝ := fun k => (gegenbauerPolynomial ((m : ℝ) / 2) k).eval t with ha
  have hI : Set.uIoc (0 : ℝ) r = Set.Ioc 0 r := Set.uIoc_of_le hr0
  have hsum := summable_abs_gegenbauer_mul_pow hμ ht hr0 hr
  have key := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := 0) (b := r)
    (F := fun k ρ => a k * ρ ^ (k + m - 2))
    (f := fun ρ => ρ ^ (m - 2) / conjPoissonA ρ t ^ ((m : ℝ) / 2))
    (fun k _ => |a k| * r ^ k * r ^ (m - 2))
    (fun k => (by fun_prop : Continuous fun ρ : ℝ => a k * ρ ^ (k + m - 2)).aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall fun ρ hρ => by
      rw [hI] at hρ
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hρ.1,
        show k + m - 2 = k + (m - 2) by omega, pow_add, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.1.le hρ.2 k)
        (abs_nonneg _)) (pow_le_pow_left₀ hρ.1.le hρ.2 _) (pow_nonneg hρ.1.le _)
        (mul_nonneg (abs_nonneg _) (pow_nonneg hr0 _)))
    (Filter.Eventually.of_forall fun ρ _ => hsum.mul_right _)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun ρ hρ => by
      rw [hI] at hρ
      have hρ1 : |ρ| < 1 := by rw [abs_of_pos hρ.1]; linarith [hρ.2]
      convert (hasSum_gegenbauer_conjPoissonA ((m : ℝ) / 2) ht hρ1).mul_left (ρ ^ (m - 2))
        using 1
      · funext k
        rw [show k + m - 2 = k + (m - 2) by omega, pow_add]
        ring
      · ring)
  convert key using 1
  · funext k
    simp only [ha]
    rw [intervalIntegral.integral_const_mul, integral_pow,
      show k + m - 2 + 1 = k + m - 1 by omega]
    have : (r ^ (k + m - 1) - 0 ^ (k + m - 1)) = r ^ (k + m - 1) := by
      rw [zero_pow (by omega), sub_zero]
    rw [this, show ((k + m - 2 : ℕ) : ℝ) + 1 = ((k + m - 1 : ℕ) : ℝ) by
      rw [show k + m - 1 = (k + m - 2) + 1 by omega]; push_cast; ring]
    ring
  · rfl

/-- **[BVA93, §6]**, the first display: for `m ≥ 2`, `|t| ≤ 1`, `0 < r < 1`,
`∑_k (2k + m)/(k + m − 1) rᵏ C_k^{m/2}(t) = 2/A^{m/2} − (m − 2)F_m(r, t)/r^{m−1}`. -/
theorem hasSum_conjPoisson_gegenbauer {m : ℕ} (hm : 2 ≤ m) {t r : ℝ} (ht : |t| ≤ 1)
    (hr0 : 0 < r) (hr : r < 1) :
    HasSum (fun k : ℕ => (2 * k + m) / (k + m - 1) * r ^ k *
        (gegenbauerPolynomial ((m : ℝ) / 2) k).eval t)
      (2 / conjPoissonA r t ^ ((m : ℝ) / 2) -
        ((m : ℝ) - 2) / r ^ (m - 1) * conjPoissonPrimitive m r t) := by
  have hr1 : |r| < 1 := by rw [abs_of_pos hr0]; exact hr
  have h1 := (hasSum_gegenbauer_conjPoissonA ((m : ℝ) / 2) ht hr1).mul_left 2
  have h2 := (hasSum_conjPoissonPrimitive_gegenbauer hm ht hr0.le hr).mul_left
    (((m : ℝ) - 2) / r ^ (m - 1))
  convert h1.sub h2 using 1
  · funext k
    have hk : ((k : ℝ) + m - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have : (0 : ℝ) ≤ k := k.cast_nonneg
      linarith
    have hcast : ((k + m - 1 : ℕ) : ℝ) = (k : ℝ) + m - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hpow : r ^ (k + m - 1) = r ^ k * r ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hcast, hpow]
    have hr' : r ^ (m - 1) ≠ 0 := pow_ne_zero _ hr0.ne'
    field_simp
    ring
  · ring

/-- **[BVA93, §5]**: the same value as
`m ∑_k C_k^{(m+2)/2}(t) rᵏ[1/(k + m − 1) − r²/(k + m + 1)]`, the series of §5 before the recursion
of §1 turns it into `∑_k (2k + m)/(k + m − 1) rᵏ C_k^{m/2}(t)`. -/
theorem hasSum_conjPoisson_gegenbauer_shifted {m : ℕ} (hm : 2 ≤ m) {t r : ℝ} (ht : |t| ≤ 1)
    (hr0 : 0 < r) (hr : r < 1) :
    HasSum (fun k : ℕ => m * (gegenbauerPolynomial (((m : ℝ) + 2) / 2) k).eval t * r ^ k *
        (1 / (k + m - 1) - r ^ 2 / (k + m + 1)))
      (2 / conjPoissonA r t ^ ((m : ℝ) / 2) -
        ((m : ℝ) - 2) / r ^ (m - 1) * conjPoissonPrimitive m r t) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set b : ℕ → ℝ := fun k => (gegenbauerPolynomial (((m : ℝ) + 2) / 2) k).eval t with hb
  have hsb := summable_abs_gegenbauer_mul_pow (μ := ((m : ℝ) + 2) / 2) (by positivity) ht
    hr0.le hr
  set u : ℕ → ℝ := fun k => m * b k * r ^ k / (k + m - 1) with hu
  set w : ℕ → ℝ := fun k => m * b k * r ^ (k + 2) / (k + m + 1) with hw
  have hdu : ∀ k : ℕ, (0 : ℝ) < k + m - 1 := fun k => by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have hsu : Summable u := by
    refine Summable.of_norm_bounded (hsb.mul_left (m : ℝ)) fun k => ?_
    rw [hu, Real.norm_eq_abs, abs_div, abs_of_pos (hdu k), abs_mul, abs_mul, abs_pow,
      abs_of_pos hr0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m)]
    rw [div_le_iff₀ (hdu k)]
    have h1 : (1 : ℝ) ≤ k + m - 1 := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
    have h0 : 0 ≤ (m : ℝ) * |b k| * r ^ k := by positivity
    nlinarith
  have hsw : Summable w := by
    refine Summable.of_norm_bounded (hsb.mul_left (m : ℝ)) fun k => ?_
    have hd : (0 : ℝ) < k + m + 1 := by positivity
    rw [hw, Real.norm_eq_abs, abs_div, abs_of_pos hd, abs_mul, abs_mul, abs_pow,
      abs_of_pos hr0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m), div_le_iff₀ hd, pow_add]
    have h1 : (1 : ℝ) ≤ k + m + 1 := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have h0 : 0 ≤ (m : ℝ) * |b k| * r ^ k := by positivity
    calc (m : ℝ) * |b k| * (r ^ k * r ^ 2) = (m * |b k| * r ^ k) * r ^ 2 := by ring
      _ ≤ (m * |b k| * r ^ k) * 1 := mul_le_mul_of_nonneg_left hr2 h0
      _ ≤ (m * |b k| * r ^ k) * (k + m + 1) := mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by rw [hb]; ring
  -- the shifted `w`, `w'_k = w_{k−2}` for `k ≥ 2`
  set w' : ℕ → ℝ := fun k => if 2 ≤ k then w (k - 2) else 0 with hw'
  have hsw' : HasSum w' (∑' k, w k) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [w', Finset.sum_range_succ, Finset.sum_range_zero, show ¬ 2 ≤ 0 by omega,
      show ¬ 2 ≤ 1 by omega, ↓reduceIte, add_zero, sub_zero, show ∀ k, 2 ≤ k + 2 from
        fun k => by omega, show ∀ k, k + 2 - 2 = k from fun k => by omega]
    exact hsw.hasSum
  have hmain := hasSum_conjPoisson_gegenbauer hm ht hr0 hr
  have hdiff : HasSum (fun k => u k - w' k) ((∑' k, u k) - ∑' k, w k) :=
    hsu.hasSum.sub hsw'
  have heq : (fun k : ℕ => (2 * k + m) / (k + m - 1) * r ^ k *
      (gegenbauerPolynomial ((m : ℝ) / 2) k).eval t) = fun k => u k - w' k := by
    funext k
    have hrec := add_mul_gegenbauerPolynomial_eval ((m : ℝ) / 2) t k
    rw [show (m : ℝ) / 2 + 1 = ((m : ℝ) + 2) / 2 by ring] at hrec
    have hd := (hdu k).ne'
    simp only [hu, hw', hw, hb]
    split_ifs with h2
    · have hk2 : ((k - 2 : ℕ) : ℝ) = k - 2 := by rw [Nat.cast_sub h2]; push_cast; ring
      rw [hk2, show (k : ℝ) - 2 + m + 1 = k + m - 1 by ring, show k - 2 + 2 = k by omega]
      simp only [h2, ↓reduceIte] at hrec
      field_simp
      linear_combination 2 * hrec
    · simp only [h2, ↓reduceIte] at hrec
      field_simp
      linear_combination (2 * r ^ k) * hrec
  rw [heq] at hmain
  rw [hmain.unique hdiff]
  convert hsu.hasSum.sub hsw.hasSum using 1
  funext k
  simp only [hu, hw, pow_add]
  have hd := (hdu k).ne'
  have hd' : ((k : ℝ) + m + 1) ≠ 0 := by positivity
  field_simp
  rw [hb]
  ring

end ClassicalAnalysis
