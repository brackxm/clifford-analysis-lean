/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.BesselFunction
public import ClassicalAnalysis.SpecialFunctions.HypergeometricIntegrals

/-!
# The Hankel transform of the Laguerre functions

Clifford-free.  [BDeSS09, (13)] and [MOS, p. 244]: for `α > −1` and `x > 0`,

`∫₀^∞ e^{−y/2} y^{α/2} L_n^α(y) J_α(√(xy)) dy = 2 (−1)ⁿ x^{α/2} e^{−x/2} L_n^α(x)`,
`∫₀^∞ e^{−r²/2} r^{α+1} L_n^α(r²) J_α(r√x) dr = (−1)ⁿ x^{α/2} e^{−x/2} L_n^α(x)`.

The proof: `J_α(√(xy)) = (√(xy)/2)^α Λ_α(xy)`; the series of `Λ_α` is integrated term by term
against `e^{−y/2} y^{α+i}` (`hasSum_integral_of_summable_integral_norm`, the summability by the ratio
test), which gives `2^{α+i+1}(α + 1)ᵢ ₁F₁(α + 1 + i; α + 1; −x/2)` for each power `yⁱ` of `L_n^α`;
Kummer's transformation and the binomial identity `∑ᵢ C(n, i) aⁱ ∑_{l ≤ i} C(i, l) b_l
= ∑_l C(n, l) aˡ (1 + a)^{n−l} b_l` at `a = −2` collapse the sum to `(−1)ⁿ e^{−x/2} L_n^α(x)`.

## Main results

* `integral_exp_neg_half_mul_rpow` — `∫₀^∞ e^{−y/2} y^s dy = 2^{s+1} Γ(s + 1)`.
* `hasSum_integral_exp_neg_half_rpow_mul_normalizedBessel` — the Weber series.
* `sum_choose_mul_sum_choose`, `kummerM_neg_nat`, `sum_coeff_generalizedLaguerre_mul_kummerM` — the
  finite sums.
* `integral_exp_neg_half_mul_rpow_mul_laguerre_mul_besselJ` — **[MOS, p. 244]**;
  `integral_exp_neg_sq_half_mul_rpow_mul_laguerre_mul_besselJ` — **(13)**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Polynomial Finset
open scoped Nat

namespace ClassicalAnalysis

/-- `∫₀^∞ e^{−y/2} y^s dy = 2^{s+1} Γ(s + 1)`, `s > −1`. -/
theorem integral_exp_neg_half_mul_rpow {s : ℝ} (hs : -1 < s) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-y / 2) * y ^ s = 2 ^ (s + 1) * Gamma (s + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s + 1) (r := 1 / 2) (by linarith)
    (by norm_num)
  rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, show s + 1 - 1 = s by ring] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  rw [mul_comm]; congr 2; ring

theorem integrableOn_exp_neg_half_mul_rpow {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun y : ℝ => Real.exp (-y / 2) * y ^ s) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s) (b := 1 / 2) hs one_pos
    (by norm_num)
  refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one]
  rw [mul_comm]; congr 2; ring

/-- The terms `|c_j| xʲ 2^{β+j+1} Γ(β + j + 1)` of the Weber series are summable, `α, β > −1`,
`x ≥ 0` (`c_j` the coefficients of `Λ_α`). -/
theorem summable_abs_normalizedBesselCoeff_mul_gamma {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {x : ℝ} (hx : 0 ≤ x) :
    Summable fun j : ℕ => |normalizedBesselCoeff α j| * x ^ j *
      (2 ^ (β + j + 1) * Gamma (β + j + 1)) := by
  set t : ℕ → ℝ := fun j => |normalizedBesselCoeff α j| * x ^ j *
    (2 ^ (β + j + 1) * Gamma (β + j + 1)) with ht
  have hG : ∀ j : ℕ, 0 < Gamma (β + j + 1) := fun j =>
    Gamma_pos_of_pos (by have := j.cast_nonneg (α := ℝ); linarith)
  have hGa : ∀ j : ℕ, 0 < Gamma (j + α + 1) := fun j => gamma_add_pos hα j
  have habs : ∀ j : ℕ, |normalizedBesselCoeff α j| = (1 / 4) ^ j / ((j ! : ℝ) * Gamma (j + α + 1)) :=
    fun j => by
      rw [normalizedBesselCoeff, abs_div, abs_pow, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos (mul_pos (by positivity) (hGa j))]
  have hsucc : ∀ j : ℕ, t (j + 1) = t j * (x * (β + j + 1) / (2 * (j + 1) * (j + α + 1))) := by
    intro j
    have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    have e1 : Gamma (β + ((j + 1 : ℕ) : ℝ) + 1) = (β + j + 1) * Gamma (β + j + 1) := by
      rw [show β + ((j + 1 : ℕ) : ℝ) + 1 = (β + j + 1) + 1 by push_cast; ring,
        Gamma_add_one (by linarith)]
    have e2 : Gamma (((j + 1 : ℕ) : ℝ) + α + 1) = (j + α + 1) * Gamma (j + α + 1) := by
      rw [show ((j + 1 : ℕ) : ℝ) + α + 1 = (j + α + 1) + 1 by push_cast; ring,
        Gamma_add_one (by linarith)]
    have e3 : (2 : ℝ) ^ (β + ((j + 1 : ℕ) : ℝ) + 1) = 2 * 2 ^ (β + j + 1) := by
      rw [show β + ((j + 1 : ℕ) : ℝ) + 1 = (β + j + 1) + 1 by push_cast; ring,
        rpow_add_one (by norm_num)]; ring
    simp only [ht, habs, e1, e2, e3, Nat.factorial_succ, pow_succ]
    have h1 := hGa j
    have h2 : (0 : ℝ) < j + α + 1 := by linarith
    push_cast
    field_simp
    ring
  have ht0 : ∀ j, 0 ≤ t j := fun j => by
    simp only [ht]; have := hG j; positivity
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  refine eventually_atTop.mpr ⟨⌈x + |α| + x * |β| + 1⌉₊, fun j hj => ?_⟩
  have hj' : x + |α| + x * |β| + 1 ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
  rw [Real.norm_of_nonneg (ht0 _), Real.norm_of_nonneg (ht0 _), hsucc, mul_comm (1 / 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (ht0 j)
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hpos : 0 < 2 * ((j : ℝ) + 1) * (j + α + 1) := by
    have : 0 < (j : ℝ) + α + 1 := by linarith [neg_abs_le α]
    positivity
  rw [div_le_iff₀ hpos]
  have ha : (j : ℝ) + α + 1 ≥ x + 1 := by linarith [neg_abs_le α, mul_nonneg hx (abs_nonneg β)]
  have hb : x * β ≤ x * |β| := mul_le_mul_of_nonneg_left (le_abs_self β) hx
  have h1 : ((j : ℝ) + 1) * (x + 1) ≤ ((j : ℝ) + 1) * (j + α + 1) :=
    mul_le_mul_of_nonneg_left ha (by positivity)
  nlinarith [abs_nonneg α]

/-- **The Weber series**: for `α, β > −1`, `x ≥ 0`,
`∫₀^∞ e^{−y/2} y^β Λ_α(xy) dy = ∑ⱼ c_j xʲ 2^{β+j+1} Γ(β + j + 1)`, termwise. -/
theorem hasSum_integral_exp_neg_half_rpow_mul_normalizedBessel {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun j : ℕ => normalizedBesselCoeff α j * x ^ j * (2 ^ (β + j + 1) * Gamma (β + j + 1)))
      (∫ y in Ioi (0 : ℝ), Real.exp (-y / 2) * y ^ β * normalizedBessel α (x * y)) := by
  set F : ℕ → ℝ → ℝ := fun j y => normalizedBesselCoeff α j * x ^ j *
    (Real.exp (-y / 2) * y ^ (β + j)) with hF
  have hβj : ∀ j : ℕ, -1 < β + j := fun j => by have := j.cast_nonneg (α := ℝ); linarith
  have hint : ∀ j, Integrable (F j) (volume.restrict (Ioi 0)) := fun j =>
    (integrableOn_exp_neg_half_mul_rpow (hβj j)).const_mul _
  have hval : ∀ j, ∫ y in Ioi (0 : ℝ), F j y =
      normalizedBesselCoeff α j * x ^ j * (2 ^ (β + j + 1) * Gamma (β + j + 1)) := fun j => by
    simp only [hF]
    rw [integral_const_mul, integral_exp_neg_half_mul_rpow (hβj j)]
  have hnorm : ∀ j, ∫ y in Ioi (0 : ℝ), ‖F j y‖ =
      |normalizedBesselCoeff α j| * x ^ j * (2 ^ (β + j + 1) * Gamma (β + j + 1)) := fun j => by
    have e : ∀ y ∈ Ioi (0 : ℝ), ‖F j y‖ =
        |normalizedBesselCoeff α j| * x ^ j * (Real.exp (-y / 2) * y ^ (β + j)) := fun y hy => by
      have hy : (0 : ℝ) < y := hy
      simp only [hF, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx,
        abs_of_pos (Real.exp_pos _), abs_of_pos (rpow_pos_of_pos hy _)]
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_exp_neg_half_mul_rpow (hβj j)]
  have h := hasSum_integral_of_summable_integral_norm hint
    (by simp only [hnorm]; exact summable_abs_normalizedBesselCoeff_mul_gamma hα hβ hx)
  simp only [hval] at h
  convert h using 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy : (0 : ℝ) < y := hy
  simp only [hF]
  rw [normalizedBessel, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [rpow_add hy, rpow_natCast, mul_pow]; ring

/-! ### The finite sums -/

/-- `∑_{i ≤ n} C(n, i) C(i, l) aⁱ = C(n, l) aˡ (1 + a)^{n−l}`. -/
theorem sum_choose_mul_choose_mul_pow (n l : ℕ) (a : ℝ) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (i.choose l : ℝ) * a ^ i =
      (n.choose l : ℝ) * a ^ l * (1 + a) ^ (n - l) := by
  rcases lt_or_ge n l with hnl | hln
  · simp only [Nat.choose_eq_zero_of_lt hnl, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hil : i < l := by have := Finset.mem_range.1 hi; omega
    simp [Nat.choose_eq_zero_of_lt hil]
  rw [range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le l) (by omega : l ≤ n + 1),
    Finset.sum_eq_zero (fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_Ico.1 hi).2]; simp), zero_add,
    Finset.sum_Ico_eq_sum_range, add_comm (1 : ℝ) a, add_pow, Finset.mul_sum,
    show n + 1 - l = n - l + 1 by omega]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n - l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hc := Nat.choose_mul (n := n) (k := l + k) (s := l) (by omega)
  rw [show l + k - l = k by omega] at hc
  have hc' : (n.choose (l + k) : ℝ) * ((l + k).choose l : ℝ) =
      (n.choose l : ℝ) * ((n - l).choose k : ℝ) := by exact_mod_cast hc
  rw [pow_add, one_pow, mul_one]
  linear_combination (a ^ l * a ^ k) * hc'

/-- `∑_{i ≤ n} C(n, i) aⁱ ∑_{l ≤ i} C(i, l) b_l = ∑_{l ≤ n} C(n, l) aˡ (1 + a)^{n−l} b_l`. -/
theorem sum_choose_mul_sum_choose (n : ℕ) (a : ℝ) (b : ℕ → ℝ) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * a ^ i * ∑ l ∈ range (i + 1), (i.choose l : ℝ) * b l =
      ∑ l ∈ range (n + 1), (n.choose l : ℝ) * a ^ l * (1 + a) ^ (n - l) * b l := by
  have hext : ∀ i ∈ range (n + 1), ∑ l ∈ range (i + 1), (i.choose l : ℝ) * b l =
      ∑ l ∈ range (n + 1), (i.choose l : ℝ) * b l := fun i hi => by
    have hi' : i + 1 ≤ n + 1 := Finset.mem_range.1 hi
    rw [← Finset.sum_range_add_sum_Ico _ hi', Finset.sum_eq_zero (s := Ico (i + 1) (n + 1))
      (fun l hl => by
        rw [Nat.choose_eq_zero_of_lt (by have := (Finset.mem_Ico.1 hl).1; omega)]; simp),
      add_zero]
  rw [Finset.sum_congr rfl fun i hi => by rw [hext i hi]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← sum_choose_mul_choose_mul_pow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The terminating Kummer function: `₁F₁(−i; c; w) = ∑_{l ≤ i} (−1)ˡ C(i, l) wˡ/(c)_l`. -/
theorem kummerM_neg_nat (i : ℕ) (c w : ℝ) :
    kummerM (-(i : ℝ)) c w = ∑ l ∈ range (i + 1), (-1) ^ l * (i.choose l : ℝ) * w ^ l /
      (ascPochhammer ℝ l).eval c := by
  rw [kummerM, tsum_eq_sum (s := range (i + 1))]
  swap
  · intro l hl
    have h : i < l := by simpa using hl
    simp [ascPochhammer_eval_neg_natCast_of_lt h]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := ascPochhammer_eval_neg_nat_div_factorial i l
  have hl : (l ! : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hl] at h
  rw [h]
  field_simp

/-- **The Laguerre combination of Kummer functions**: for `α > −1`, `c = α + 1`,
`∑ᵢ [L_n^α]ᵢ 2^{c+i} (c)ᵢ ₁F₁(c + i; c; −x/2) = 2^c (−1)ⁿ e^{−x/2} L_n^α(x)`. -/
theorem sum_coeff_generalizedLaguerre_mul_kummerM {α : ℝ} (hα : -1 < α) (n : ℕ) (x : ℝ) :
    ∑ i ∈ range (n + 1), (generalizedLaguerre α n).coeff i *
        (2 ^ (α + i + 1) * (ascPochhammer ℝ i).eval (α + 1) * kummerM (α + 1 + i) (α + 1) (-x / 2)) =
      2 ^ (α + 1) * (-1) ^ n * Real.exp (-x / 2) * (generalizedLaguerre α n).eval x := by
  have hc : 0 < α + 1 := by linarith
  have hK : ∀ i : ℕ, kummerM (α + 1 + i) (α + 1) (-x / 2) =
      Real.exp (-x / 2) * kummerM (-(i : ℝ)) (α + 1) (x / 2) := fun i => by
    have h := exp_neg_mul_kummerM (α + 1 + i) hc (-x / 2)
    rw [show α + 1 - (α + 1 + i) = -(i : ℝ) by ring, show -(-x / 2) = x / 2 by ring] at h
    rw [← h, ← mul_assoc, ← Real.exp_add, show -x / 2 + x / 2 = 0 by ring, Real.exp_zero,
      one_mul]
  have hcoeff : ∀ i ∈ range (n + 1), (generalizedLaguerre α n).coeff i *
      (ascPochhammer ℝ i).eval (α + 1) =
      (-1) ^ i * (ascPochhammer ℝ n).eval (α + 1) / (n ! : ℝ) * (n.choose i : ℝ) := fun i hi => by
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [coeff_generalizedLaguerre_of_le α hin]
    have hP : (ascPochhammer ℝ n).eval (α + 1) =
        (ascPochhammer ℝ i).eval (α + 1) * (ascPochhammer ℝ (n - i)).eval (α + 1 + i) := by
      rw [← ascPochhammer_eval_add, Nat.add_sub_cancel' hin]
    have hch : (n.choose i : ℝ) * i ! * (n - i)! = n ! := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
    have hnz : (n.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hin).ne'
    rw [hP, ← hch]
    field_simp
  have hcoeff' : ∀ l ∈ range (n + 1), (generalizedLaguerre α n).coeff l =
      (-1) ^ l * (ascPochhammer ℝ n).eval (α + 1) / (n ! : ℝ) * (n.choose l : ℝ) /
        (ascPochhammer ℝ l).eval (α + 1) := fun l hl => by
    rw [← hcoeff l hl]; field_simp [(ascPochhammer_pos l _ hc).ne']
  have hL : (generalizedLaguerre α n).eval x = ∑ l ∈ range (n + 1),
      (generalizedLaguerre α n).coeff l * x ^ l :=
    eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_generalizedLaguerre_le α n)) x
  have hS := sum_choose_mul_sum_choose n (-2)
    (fun l => (-1) ^ l * (x / 2) ^ l / (ascPochhammer ℝ l).eval (α + 1))
  set A := (ascPochhammer ℝ n).eval (α + 1) / (n ! : ℝ) with hA
  have lhs : ∑ i ∈ range (n + 1), (generalizedLaguerre α n).coeff i *
      (2 ^ (α + i + 1) * (ascPochhammer ℝ i).eval (α + 1) * kummerM (α + 1 + i) (α + 1) (-x / 2)) =
      2 ^ (α + 1) * Real.exp (-x / 2) * A * ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (-2) ^ i *
        ∑ l ∈ range (i + 1), (i.choose l : ℝ) *
          ((-1) ^ l * (x / 2) ^ l / (ascPochhammer ℝ l).eval (α + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h2 : (2 : ℝ) ^ (α + i + 1) = 2 ^ (α + 1) * 2 ^ i := by
      rw [show α + i + 1 = α + 1 + i by ring, rpow_add_natCast (by norm_num)]
    have hci := hcoeff i hi
    have hSS : ∑ l ∈ range (i + 1), (-1) ^ l * (i.choose l : ℝ) * (x / 2) ^ l /
        (ascPochhammer ℝ l).eval (α + 1) = ∑ l ∈ range (i + 1), (i.choose l : ℝ) *
          ((-1) ^ l * (x / 2) ^ l / (ascPochhammer ℝ l).eval (α + 1)) :=
      Finset.sum_congr rfl fun l _ => by ring
    rw [hK, kummerM_neg_nat, h2, hSS, neg_pow (2 : ℝ) i]
    linear_combination (2 ^ (α + 1) * 2 ^ i * Real.exp (-x / 2) * ∑ l ∈ range (i + 1),
      (i.choose l : ℝ) * ((-1) ^ l * (x / 2) ^ l / (ascPochhammer ℝ l).eval (α + 1))) * hci
  rw [lhs, hS, hL, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hln : l ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  rw [hcoeff' l hl, hA, show (1 : ℝ) + -2 = -1 by norm_num]
  have hp : (-1 : ℝ) ^ n = (-1) ^ (n - l) * (-1) ^ l := by rw [← pow_add, Nat.sub_add_cancel hln]
  rw [hp, neg_pow (2 : ℝ) l, div_pow]
  have hPl := (ascPochhammer_pos l _ hc).ne'
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  rcases neg_one_pow_eq_or ℝ l with h | h <;> rw [h] <;> field_simp

/-- The Weber series for `β = α + i` sums to a Kummer function:
`∑ⱼ c_j xʲ 2^{α+i+j+1} Γ(α + i + j + 1) = 2^{α+i+1} (α + 1)ᵢ ₁F₁(α + 1 + i; α + 1; −x/2)`. -/
theorem hasSum_normalizedBesselCoeff_mul_gamma_kummerM {α : ℝ} (hα : -1 < α) (i : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ => normalizedBesselCoeff α j * x ^ j *
        (2 ^ (α + i + j + 1) * Gamma (α + i + j + 1)))
      (2 ^ (α + i + 1) * (ascPochhammer ℝ i).eval (α + 1) *
        kummerM (α + 1 + i) (α + 1) (-x / 2)) := by
  have hc : 0 < α + 1 := by linarith
  have hci : 0 < α + 1 + i := by have := i.cast_nonneg (α := ℝ); linarith
  convert (hasSum_kummerM (α + 1 + i) hc (-x / 2)).mul_left
    (2 ^ (α + i + 1) * (ascPochhammer ℝ i).eval (α + 1)) using 1
  funext j
  have g1 : Gamma (α + i + j + 1) =
      (ascPochhammer ℝ j).eval (α + 1 + i) * ((ascPochhammer ℝ i).eval (α + 1) * Gamma (α + 1)) := by
    rw [show α + i + j + 1 = α + 1 + i + j by ring, Gamma_add_nat_eq_ascPochhammer_mul hci,
      Gamma_add_nat_eq_ascPochhammer_mul hc]
  have g2 : Gamma (j + α + 1) = (ascPochhammer ℝ j).eval (α + 1) * Gamma (α + 1) := by
    rw [show (j : ℝ) + α + 1 = α + 1 + j by ring, Gamma_add_nat_eq_ascPochhammer_mul hc]
  have h2 : (2 : ℝ) ^ (α + i + j + 1) = 2 ^ (α + i + 1) * 2 ^ j := by
    rw [show α + i + j + 1 = α + i + 1 + j by ring, rpow_add_natCast (by norm_num)]
  have hpow : (-(1 / 4 : ℝ)) ^ j * x ^ j * 2 ^ j = (-x / 2) ^ j := by
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  have hG := (Gamma_pos_of_pos hc).ne'
  have hP1 := (ascPochhammer_pos j _ hc).ne'
  have hP2 := (ascPochhammer_pos i _ hc).ne'
  have hP3 := (ascPochhammer_pos j _ hci).ne'
  have hf : (j ! : ℝ) ≠ 0 := by positivity
  rw [normalizedBesselCoeff, g1, g2, h2, ← hpow]
  field_simp

/-- **[MOS, p. 244]**, the Hankel transform of the Laguerre functions: for `α > −1`, `x > 0`,
`∫₀^∞ e^{−y/2} y^{α/2} L_n^α(y) J_α(√(xy)) dy = 2 (−1)ⁿ x^{α/2} e^{−x/2} L_n^α(x)`. -/
theorem integral_exp_neg_half_mul_rpow_mul_laguerre_mul_besselJ {α : ℝ} (hα : -1 < α) {x : ℝ}
    (hx : 0 < x) (n : ℕ) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-y / 2) * y ^ (α / 2) * (generalizedLaguerre α n).eval y *
        besselJ α (√(x * y)) =
      2 * (-1) ^ n * x ^ (α / 2) * Real.exp (-x / 2) * (generalizedLaguerre α n).eval x := by
  set a : ℕ → ℝ := fun i => (generalizedLaguerre α n).coeff i with ha
  set F : ℕ → ℝ → ℝ := fun j y => ∑ i ∈ range (n + 1), a i *
    (normalizedBesselCoeff α j * x ^ j * (Real.exp (-y / 2) * y ^ (α + i + j))) with hF
  have hβ : ∀ i j : ℕ, -1 < α + i + j := fun i j => by
    have := i.cast_nonneg (α := ℝ); have := j.cast_nonneg (α := ℝ); linarith
  have hint1 : ∀ i j : ℕ, IntegrableOn (fun y : ℝ => Real.exp (-y / 2) * y ^ (α + i + j)) (Ioi 0) :=
    fun i j => integrableOn_exp_neg_half_mul_rpow (hβ i j)
  have hint : ∀ j, Integrable (F j) (volume.restrict (Ioi 0)) := fun j =>
    integrable_finsetSum _ fun i _ => ((hint1 i j).const_mul _).const_mul _
  have hval : ∀ j, ∫ y in Ioi (0 : ℝ), F j y = ∑ i ∈ range (n + 1), a i *
      (normalizedBesselCoeff α j * x ^ j * (2 ^ (α + i + j + 1) * Gamma (α + i + j + 1))) :=
    fun j => by
      rw [integral_finsetSum _ fun i _ => ((hint1 i j).const_mul _).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, integral_const_mul, integral_exp_neg_half_mul_rpow (hβ i j)]
  have hle : ∀ j, ∫ y in Ioi (0 : ℝ), ‖F j y‖ ≤ ∑ i ∈ range (n + 1), |a i| *
      (|normalizedBesselCoeff α j| * x ^ j * (2 ^ (α + i + j + 1) * Gamma (α + i + j + 1))) :=
    fun j => by
      have hb : ∀ i : ℕ, IntegrableOn (fun y : ℝ => |a i| * (|normalizedBesselCoeff α j| * x ^ j *
          (Real.exp (-y / 2) * y ^ (α + i + j)))) (Ioi 0) := fun i =>
        ((hint1 i j).const_mul _).const_mul _
      calc ∫ y in Ioi (0 : ℝ), ‖F j y‖
          ≤ ∫ y in Ioi (0 : ℝ), ∑ i ∈ range (n + 1), |a i| * (|normalizedBesselCoeff α j| * x ^ j *
              (Real.exp (-y / 2) * y ^ (α + i + j))) := by
            refine setIntegral_mono_on (hint j).norm (integrable_finsetSum _ fun i _ => hb i)
              measurableSet_Ioi fun y hy => ?_
            have hy : (0 : ℝ) < y := hy
            refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hx,
              abs_of_pos (Real.exp_pos _), abs_of_pos (rpow_pos_of_pos hy _)]
        _ = _ := by
            rw [integral_finsetSum _ fun i _ => hb i]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_const_mul, integral_const_mul, integral_exp_neg_half_mul_rpow (hβ i j)]
  have hB : Summable fun j : ℕ => ∑ i ∈ range (n + 1), |a i| *
      (|normalizedBesselCoeff α j| * x ^ j * (2 ^ (α + i + j + 1) * Gamma (α + i + j + 1))) :=
    summable_sum fun i _ => (summable_abs_normalizedBesselCoeff_mul_gamma hα
      (by have := i.cast_nonneg (α := ℝ); linarith : -1 < α + i) hx.le).mul_left _
  have h := hasSum_integral_of_summable_integral_norm hint
    (hB.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) hle)
  simp only [hval] at h
  have hK := hasSum_sum (s := range (n + 1)) fun i _ =>
    (hasSum_normalizedBesselCoeff_mul_gamma_kummerM hα i x).mul_left (a i)
  have huniq := h.unique hK
  rw [sum_coeff_generalizedLaguerre_mul_kummerM hα n x] at huniq
  have hpt : ∀ y ∈ Ioi (0 : ℝ), Real.exp (-y / 2) * y ^ (α / 2) * (generalizedLaguerre α n).eval y *
      besselJ α (√(x * y)) = (√x / 2) ^ α * ∑' j, F j y := fun y hy => by
    have hy : (0 : ℝ) < y := hy
    have hT : HasSum (fun j => F j y) (∑ i ∈ range (n + 1), a i *
        (Real.exp (-y / 2) * y ^ (α + i) * normalizedBessel α (x * y))) := by
      refine hasSum_sum fun i _ => ?_
      convert (hasSum_normalizedBessel hα (x * y)).mul_left
        (a i * (Real.exp (-y / 2) * y ^ (α + i))) using 1
      · funext j
        rw [rpow_add hy (α + i), rpow_natCast, mul_pow]; ring
      · ring
    rw [hT.tsum_eq, besselJ_eq_rpow_mul_normalizedBessel α (by positivity),
      Real.sq_sqrt (by positivity), eval_eq_sum_range' (Nat.lt_succ_of_le
        (natDegree_generalizedLaguerre_le α n)) y, Real.sqrt_mul hx.le,
      mul_div_right_comm, mul_rpow (by positivity) (Real.sqrt_nonneg _)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsy : √y ^ α * y ^ (α / 2) = y ^ α := by
      rw [Real.sqrt_eq_rpow, ← rpow_mul hy.le, ← rpow_add hy]; congr 1; ring
    rw [rpow_add hy α, rpow_natCast, ← hsy]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, huniq]
  have hx2 : (√x / 2) ^ α * 2 ^ (α + 1) = 2 * x ^ (α / 2) := by
    rw [div_rpow (Real.sqrt_nonneg _) (by norm_num), rpow_add_one (by norm_num),
      Real.sqrt_eq_rpow, ← rpow_mul hx.le]
    have : (2 : ℝ) ^ α ≠ 0 := (rpow_pos_of_pos (by norm_num) α).ne'
    field_simp
  linear_combination ((-1) ^ n * Real.exp (-x / 2) * (generalizedLaguerre α n).eval x) * hx2

/-- **[BDeSS09, (13)]**, the Hankel transform of the Laguerre functions in `r`: for `α > −1`,
`x > 0`, `∫₀^∞ e^{−r²/2} r^{α+1} L_n^α(r²) J_α(r√x) dr = (−1)ⁿ x^{α/2} e^{−x/2} L_n^α(x)`. -/
theorem integral_exp_neg_sq_half_mul_rpow_mul_laguerre_mul_besselJ {α : ℝ} (hα : -1 < α) {x : ℝ}
    (hx : 0 < x) (n : ℕ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (α + 1) * (generalizedLaguerre α n).eval (r ^ 2) *
        besselJ α (r * √x) =
      (-1) ^ n * x ^ (α / 2) * Real.exp (-x / 2) * (generalizedLaguerre α n).eval x := by
  have h := integral_comp_rpow_Ioi (fun y : ℝ => Real.exp (-y / 2) * y ^ (α / 2) *
    (generalizedLaguerre α n).eval y * besselJ α (√(x * y))) (p := 2) (by norm_num)
  rw [integral_exp_neg_half_mul_rpow_mul_laguerre_mul_besselJ hα hx n] at h
  have hpt : ∀ r ∈ Ioi (0 : ℝ), (|(2 : ℝ)| * r ^ ((2 : ℝ) - 1)) • (Real.exp (-r ^ (2 : ℝ) / 2) *
      (r ^ (2 : ℝ)) ^ (α / 2) * (generalizedLaguerre α n).eval (r ^ (2 : ℝ)) *
        besselJ α (√(x * r ^ (2 : ℝ)))) = 2 * (Real.exp (-r ^ 2 / 2) * r ^ (α + 1) *
          (generalizedLaguerre α n).eval (r ^ 2) * besselJ α (r * √x)) := fun r hr => by
    have hr : (0 : ℝ) < r := hr
    have e2 : r ^ (2 : ℝ) = r ^ 2 := rpow_natCast r 2
    rw [e2, show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, abs_two, smul_eq_mul,
      Real.sqrt_mul hx.le, Real.sqrt_sq hr.le, ← rpow_natCast r 2, ← rpow_mul hr.le,
      show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring, rpow_add_one hr.ne', rpow_natCast,
      mul_comm (√x) r]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul] at h
  linarith

end ClassicalAnalysis
