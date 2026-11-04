/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.LaurentKernelEstimate

/-!
# The estimate for `H(u, y)`

[BDS82, 15.8.6, p. 136], `n ≥ 3`: for `H(u, y) = ∑ₖ qₖ(u, y)/k!`, the analogue of `e^{u/ζ}/ζ`,

`|H(u, y)| ≤ C (1 + |u|/|y|)^{n−1} e^{|u|/|y|} / |y|^{n−1}`   (`exists_norm_laurentExpKernel_le`),

and more generally `|∑ₖ (1 + k)ˢ qₖ(u, y)/k!| ≤ Cₛ (1 + |u|/|y|)^{s+n−1} e^{|u|/|y|} / |y|^{n−1}`
(`exists_norm_tsum_laurentKernel_le`), the series being the source's `(1 − Γ_u)ˢ H(u, y)` term by
term, since `Γ_u qₖ = −k qₖ` on inner spherical monogenics of order `k`.

## The argument

The source's: the Cauchy estimate `|qₖ(u, y)| ≤ C bₖ |u|ᵏ/|y|^{k+n−1}` of [BDS82, 15.8.1]
(`exists_norm_laurentKernel_le_uniform`) with `bₖ` polynomial in `k`, here
`bₖ ≤ (2n − 3)(k + 1)^{n−1}` (`gegenbauerBound_le_pow`, from `C_k^μ(1) = (2μ)_k/k!` and
`(b + 1)_k/k! ≤ (k + 1)^b`), and `∑ₖ (k + 1)^d zᵏ/k! ≤ 2 (d + 1)^d (1 + z)^d e^z`
(`tsum_pow_succ_mul_pow_div_factorial_le`), from `(k + 1)^d ≤ (d + 1)^d (1 + C(k, d))` and
`∑ₖ C(k, d) zᵏ/k! = z^d e^z/d!`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Nat

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ## Polynomial growth of `bₖ` -/

/-- `(b + 1)_k / k! ≤ (k + 1)^b`. -/
theorem ascPochhammer_eval_succ_div_factorial_le (b : ℕ) :
    ∀ k : ℕ, (ascPochhammer ℝ k).eval ((b : ℝ) + 1) / (k ! : ℝ) ≤ ((k : ℝ) + 1) ^ b
  | 0 => by simp
  | k + 1 => by
    have ih := ascPochhammer_eval_succ_div_factorial_le b k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hB : 1 + (b : ℝ) * (1 / ((k : ℝ) + 1)) ≤ (1 + 1 / ((k : ℝ) + 1)) ^ b :=
      one_add_mul_le_pow (by
        have h0 : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
        linarith) b
    have h1 : (1 + 1 / ((k : ℝ) + 1)) ^ b * ((k : ℝ) + 1) ^ b = ((k : ℝ) + 1 + 1) ^ b := by
      rw [← mul_pow]; congr 1; field_simp
    have h2 : ((b : ℝ) + 1 + k) / ((k : ℝ) + 1) = 1 + (b : ℝ) * (1 / ((k : ℝ) + 1)) := by
      field_simp; ring
    calc (ascPochhammer ℝ k).eval ((b : ℝ) + 1) * ((b : ℝ) + 1 + k) / (((k : ℝ) + 1) * (k ! : ℝ))
        = (ascPochhammer ℝ k).eval ((b : ℝ) + 1) / (k ! : ℝ) *
            (((b : ℝ) + 1 + k) / ((k : ℝ) + 1)) := by
          field_simp
      _ ≤ ((k : ℝ) + 1) ^ b * (1 + 1 / ((k : ℝ) + 1)) ^ b := by
          rw [h2]
          exact mul_le_mul ih hB (by positivity) (by positivity)
      _ = ((k : ℝ) + 1 + 1) ^ b := by rw [mul_comm, h1]

/-- `C_k^μ(1) ≤ (k + 1)^{n−3}` for `2μ = n − 2`, `n ≥ 3`. -/
theorem gegenbauerPolynomial_eval_one_le (hn : 3 ≤ n) (k : ℕ) :
    (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 ≤ ((k : ℝ) + 1) ^ (n - 3) := by
  rw [gegenbauerPolynomial_eval_one]
  have h : 2 * (((n : ℝ) - 2) / 2) = ((n - 3 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hn]; push_cast; ring
  rw [h]
  exact ascPochhammer_eval_succ_div_factorial_le _ k

/-- `C_k^μ′(1) ≤ (n − 2)(k + 1)^{n−1}` for `2μ = n − 2`, `n ≥ 3`. -/
theorem derivative_gegenbauerPolynomial_eval_one_le (hn : 3 ≤ n) (k : ℕ) :
    (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1 ≤
      ((n : ℝ) - 2) * ((k : ℝ) + 1) ^ (n - 1) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rcases k with _ | j
  · simp only [gegenbauerPolynomial_zero, Polynomial.derivative_one, Polynomial.eval_zero]
    have : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
    positivity
  · rw [derivative_gegenbauerPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
      gegenbauerPolynomial_eval_one]
    have h : 2 * (((n : ℝ) - 2) / 2 + 1) = ((n - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
    rw [h, show 2 * (((n : ℝ) - 2) / 2) = (n : ℝ) - 2 by ring]
    have h1 := ascPochhammer_eval_succ_div_factorial_le (n - 1) j
    have h2 : ((j : ℝ) + 1) ^ (n - 1) ≤ (((j + 1 : ℕ) : ℝ) + 1) ^ (n - 1) := by
      gcongr; linarith
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)

/-- **`bₖ` grows polynomially**: `bₖ = (k + n − 2) C_k^μ(1) + C_k^μ′(1) ≤ (2n − 3)(k + 1)^{n−1}`. -/
theorem gegenbauerBound_le_pow (hn : 3 ≤ n) (k : ℕ) :
    ((k : ℝ) + n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 +
      (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1 ≤
        (2 * (n : ℝ) - 3) * ((k : ℝ) + 1) ^ (n - 1) := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have h1 := gegenbauerPolynomial_eval_one_le hn k
  have h2 := derivative_gegenbauerPolynomial_eval_one_le hn k
  have hpow : ((k : ℝ) + 1) ^ (n - 3) * ((k : ℝ) + 1) ^ 2 = ((k : ℝ) + 1) ^ (n - 1) := by
    rw [← pow_add]; congr 1; omega
  have hkn : (k : ℝ) + n - 2 ≤ ((n : ℝ) - 1) * ((k : ℝ) + 1) := by
    nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) + n - 2 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hsq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  calc ((k : ℝ) + n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 +
        (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1
      ≤ ((n : ℝ) - 1) * ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (n - 3) +
          ((n : ℝ) - 2) * ((k : ℝ) + 1) ^ (n - 1) :=
        add_le_add ((mul_le_mul_of_nonneg_left h1 hk0).trans
          (mul_le_mul_of_nonneg_right hkn (by positivity))) h2
    _ ≤ ((n : ℝ) - 1) * ((k : ℝ) + 1) ^ (n - 1) + ((n : ℝ) - 2) * ((k : ℝ) + 1) ^ (n - 1) := by
        refine add_le_add ?_ le_rfl
        rw [← hpow, mul_assoc, mul_comm ((k : ℝ) + 1)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsq (by positivity)) (by linarith)
    _ = (2 * (n : ℝ) - 3) * ((k : ℝ) + 1) ^ (n - 1) := by ring

/-! ## The exponential series with a polynomial weight -/

/-- `(k + 1)^d ≤ (d + 1)^d (1 + C(k, d))`. -/
theorem pow_succ_le_mul_one_add_choose (d k : ℕ) :
    ((k : ℝ) + 1) ^ d ≤ ((d : ℝ) + 1) ^ d * (1 + (k.choose d : ℝ)) := by
  rcases lt_or_ge k d with hkd | hkd
  · rw [Nat.choose_eq_zero_of_lt hkd, Nat.cast_zero, add_zero, mul_one]
    gcongr
  · have hfac : (d ! : ℝ) = ∏ i ∈ Finset.range d, ((d : ℝ) - i) := by
      rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
        ← Finset.prod_range_reflect (fun i : ℕ => (((i + 1 : ℕ)) : ℝ)) d]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi : i < d := Finset.mem_range.1 hi
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    have hc : (((k : ℝ) + 1) / ((d : ℝ) + 1)) ^ d ≤ (k.choose d : ℝ) := by
      rw [Nat.choose_eq_descFactorial_div_factorial, Nat.cast_div
        (Nat.factorial_dvd_descFactorial k d) (by positivity), Nat.descFactorial_eq_prod_range,
        Nat.cast_prod, hfac, ← Finset.prod_div_distrib, ← Finset.card_range d,
        ← Finset.prod_const, Finset.card_range]
      refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
      have hi : i < d := Finset.mem_range.1 hi
      have hid : (i : ℝ) < d := by exact_mod_cast hi
      rw [div_le_div_iff₀ (by positivity) (by linarith), Nat.cast_sub (by omega)]
      have : ((k : ℝ) - d) * ((i : ℝ) + 1) ≥ 0 := by
        have : (d : ℝ) ≤ k := by exact_mod_cast hkd
        have : (0 : ℝ) ≤ (k : ℝ) - d := by linarith
        positivity
      nlinarith
    have hd : (0 : ℝ) < ((d : ℝ) + 1) ^ d := by positivity
    calc ((k : ℝ) + 1) ^ d = ((d : ℝ) + 1) ^ d * (((k : ℝ) + 1) / ((d : ℝ) + 1)) ^ d := by
          rw [div_pow]; field_simp
      _ ≤ ((d : ℝ) + 1) ^ d * (1 + (k.choose d : ℝ)) := by
          gcongr; linarith

/-- `∑ₖ C(k, d) zᵏ/k! = z^d e^z/d!`. -/
theorem hasSum_choose_mul_pow_div_factorial (d : ℕ) (z : ℝ) :
    HasSum (fun k : ℕ => (k.choose d : ℝ) * (z ^ k / k !)) (z ^ d / d ! * Real.exp z) := by
  have he : HasSum (fun j : ℕ => z ^ j / j !) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp z
  have h := he.mul_left (z ^ d / d !)
  have hshift : (fun j : ℕ => z ^ d / d ! * (z ^ j / j !)) =
      fun j => ((j + d).choose d : ℝ) * (z ^ (j + d) / (j + d) !) := by
    funext j
    rw [Nat.add_choose, Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial_add j d)
      (by positivity), Nat.cast_mul, pow_add]
    field_simp
  rw [hshift] at h
  have h2 := (hasSum_nat_add_iff (f := fun k : ℕ => (k.choose d : ℝ) * (z ^ k / k !)) d).1 h
  have h0 : ∑ i ∈ Finset.range d, (i.choose d : ℝ) * (z ^ i / i !) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi), Nat.cast_zero, zero_mul]
  rwa [h0, add_zero] at h2

/-- **`∑ₖ (k + 1)^d zᵏ/k! ≤ C (1 + z)^d e^z`**, `z ≥ 0`. -/
theorem tsum_pow_succ_mul_pow_div_factorial_le (d : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ d * (z ^ k / k !)) ∧
      ∑' k : ℕ, ((k : ℝ) + 1) ^ d * (z ^ k / k !) ≤
        2 * ((d : ℝ) + 1) ^ d * (1 + z) ^ d * Real.exp z := by
  have he : HasSum (fun j : ℕ => z ^ j / j !) (Real.exp z) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp z
  have hmaj := (he.add (hasSum_choose_mul_pow_div_factorial d z)).mul_left (((d : ℝ) + 1) ^ d)
  have hle : ∀ k : ℕ, ((k : ℝ) + 1) ^ d * (z ^ k / k !) ≤
      ((d : ℝ) + 1) ^ d * (z ^ k / k ! + (k.choose d : ℝ) * (z ^ k / k !)) := fun k => by
    have h := pow_succ_le_mul_one_add_choose d k
    have hq : 0 ≤ z ^ k / k ! := by positivity
    calc ((k : ℝ) + 1) ^ d * (z ^ k / k !)
        ≤ ((d : ℝ) + 1) ^ d * (1 + (k.choose d : ℝ)) * (z ^ k / k !) :=
          mul_le_mul_of_nonneg_right h hq
      _ = _ := by ring
  have hs : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ d * (z ^ k / k !)) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hle hmaj.summable
  refine ⟨hs, (hs.tsum_le_tsum hle hmaj.summable).trans ?_⟩
  rw [hmaj.tsum_eq]
  have hzd : z ^ d / d ! ≤ (1 + z) ^ d := by
    have h1 : z ^ d ≤ (1 + z) ^ d := pow_le_pow_left₀ hz (by linarith) d
    have h2 : (1 : ℝ) ≤ d ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero d)
    exact (div_le_self (by positivity) h2).trans h1
  have h1 : (1 : ℝ) ≤ (1 + z) ^ d := one_le_pow₀ (by linarith)
  have hE := Real.exp_pos z
  calc ((d : ℝ) + 1) ^ d * (Real.exp z + z ^ d / d ! * Real.exp z)
      = ((d : ℝ) + 1) ^ d * (1 + z ^ d / d !) * Real.exp z := by ring
    _ ≤ ((d : ℝ) + 1) ^ d * ((1 + z) ^ d + (1 + z) ^ d) * Real.exp z := by gcongr
    _ = _ := by ring

/-! ## The estimate -/

/-- `‖u‖ᵏ ‖y‖^{−(k+n−1)} = (‖u‖/‖y‖)ᵏ / ‖y‖^{n−1}`, `n ≥ 1`. -/
theorem pow_mul_rpow_neg_eq (hn : 1 ≤ n) {a b : ℝ} (hb : 0 < b) (k : ℕ) :
    a ^ k * b ^ (-((k : ℝ) + n - 1)) = (a / b) ^ k / b ^ (n - 1) := by
  have hn1 : -((k : ℝ) + n - 1) = -(((k + (n - 1) : ℕ)) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hn]; push_cast; ring
  rw [hn1, Real.rpow_neg hb.le, Real.rpow_natCast, pow_add, div_pow]
  field_simp

/-- **The estimate for `(1 − Γ_u)ˢ H(u, y)`** [BDS82, 15.8.6, p. 136], `n ≥ 3`: the series
`∑ₖ (1 + k)ˢ qₖ(u, y)/k!`, which is `(1 − Γ_u)ˢ H(u, y)` term by term (`Γ_u qₖ = −k qₖ`), converges
and `|∑ₖ (1 + k)ˢ qₖ(u, y)/k!| ≤ Cₛ (1 + |u|/|y|)^{s+n−1} e^{|u|/|y|} / |y|^{n−1}`. -/
theorem exists_norm_tsum_laurentKernel_le (hn : 3 ≤ n) (s : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ u y : 𝔼, y ≠ 0 →
      Summable (fun k : ℕ => (((k : ℝ) + 1) ^ s / k !) • laurentKernel n k u y) ∧
      ‖∑' k : ℕ, (((k : ℝ) + 1) ^ s / k !) • laurentKernel n k u y‖ ≤
        C * (1 + ‖u‖ / ‖y‖) ^ (s + (n - 1)) * Real.exp (‖u‖ / ‖y‖) / ‖y‖ ^ (n - 1) := by
  obtain ⟨C₀, hC₀, hq⟩ := exists_norm_laurentKernel_le_uniform hn
  set d := s + (n - 1)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨C₀ * (2 * (n : ℝ) - 3) * (2 * ((d : ℝ) + 1) ^ d), by
    have : (0 : ℝ) ≤ 2 * (n : ℝ) - 3 := by linarith
    positivity, fun u y hy => ?_⟩
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  set z := ‖u‖ / ‖y‖
  have hz : 0 ≤ z := by positivity
  obtain ⟨hsum, htsum⟩ := tsum_pow_succ_mul_pow_div_factorial_le d hz
  set K := C₀ * (2 * (n : ℝ) - 3) / ‖y‖ ^ (n - 1)
  have hK : 0 ≤ K := by
    have : (0 : ℝ) ≤ 2 * (n : ℝ) - 3 := by linarith
    positivity
  have hbound : ∀ k : ℕ, ‖(((k : ℝ) + 1) ^ s / k !) • laurentKernel n k u y‖ ≤
      K * (((k : ℝ) + 1) ^ d * (z ^ k / k !)) := fun k => by
    have hb := gegenbauerBound_le_pow hn k
    have hqk := hq k u y hy
    rw [pow_mul_rpow_neg_eq (by omega) hy0] at hqk
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpow : ((k : ℝ) + 1) ^ s * ((k : ℝ) + 1) ^ (n - 1) = ((k : ℝ) + 1) ^ d := by
      rw [← pow_add]
    calc ((k : ℝ) + 1) ^ s / k ! * ‖laurentKernel n k u y‖
        ≤ ((k : ℝ) + 1) ^ s / k ! * (C₀ * ((2 * (n : ℝ) - 3) * ((k : ℝ) + 1) ^ (n - 1)) *
            (z ^ k / ‖y‖ ^ (n - 1))) := by
          refine mul_le_mul_of_nonneg_left (hqk.trans ?_) (by positivity)
          gcongr
      _ = K * (((k : ℝ) + 1) ^ d * (z ^ k / k !)) := by
          rw [← hpow]; simp only [K]; field_simp
  have hmaj : Summable fun k : ℕ => K * (((k : ℝ) + 1) ^ d * (z ^ k / k !)) := hsum.mul_left K
  have hs : Summable fun k : ℕ => (((k : ℝ) + 1) ^ s / k !) • laurentKernel n k u y :=
    Summable.of_norm_bounded hmaj hbound
  refine ⟨hs, ?_⟩
  calc ‖∑' k : ℕ, (((k : ℝ) + 1) ^ s / k !) • laurentKernel n k u y‖
      ≤ ∑' k : ℕ, K * (((k : ℝ) + 1) ^ d * (z ^ k / k !)) :=
        tsum_of_norm_bounded hmaj.hasSum hbound
    _ = K * ∑' k : ℕ, ((k : ℝ) + 1) ^ d * (z ^ k / k !) := tsum_mul_left
    _ ≤ K * (2 * ((d : ℝ) + 1) ^ d * (1 + z) ^ d * Real.exp z) :=
        mul_le_mul_of_nonneg_left htsum hK
    _ = _ := by simp only [K]; ring

/-- **The estimate for `H(u, y)`** [BDS82, 15.8.6, p. 136, `s = 0`], `n ≥ 3`:
`|H(u, y)| ≤ C (1 + |u|/|y|)^{n−1} e^{|u|/|y|} / |y|^{n−1}`. -/
theorem exists_norm_laurentExpKernel_le (hn : 3 ≤ n) :
    ∃ C, 0 ≤ C ∧ ∀ u y : 𝔼, y ≠ 0 →
      ‖laurentExpKernel n u y‖ ≤
        C * (1 + ‖u‖ / ‖y‖) ^ (n - 1) * Real.exp (‖u‖ / ‖y‖) / ‖y‖ ^ (n - 1) := by
  obtain ⟨C, hC, h⟩ := exists_norm_tsum_laurentKernel_le hn 0
  refine ⟨C, hC, fun u y hy => ?_⟩
  have h1 := (h u y hy).2
  simp only [pow_zero, one_div, zero_add] at h1
  exact h1

end CliffordAnalysis
