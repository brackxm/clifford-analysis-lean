/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.KummerFunction
public import ClassicalAnalysis.SpecialFunctions.NormalizedBesselBounds
public import ClassicalAnalysis.Sphere.Polar

/-!
# Weber's second exponential integral at `p² = 1/2`, in normalized form

Clifford-free.  For the normalized Bessel function `Λ_ν(u) = ∑_j (−1/4)^j u^j/(j! Γ(j + ν + 1))`
(`ClassicalAnalysis/SpecialFunctions/NormalizedBessel.lean`), `J_ν(z) = (z/2)^ν Λ_ν(z²)`:

* `sum_antidiagonal_normalizedBesselCoeff_mul` — **the square of `Λ_ν`**, coefficientwise:
  `Λ_ν(u)² = ∑_j (−1)^j (ν + 1/2)_j/(Γ(ν + 1) Γ(j + ν + 1) (2ν + 1)_j j!) u^j` for `ν > −1/2`,
  through the Chu–Vandermonde identity
  `∑_{i + l = j} C(j, i) (x + i)_l (x + l)_i = (2x + j − 1)_j`, `x = ν + 1`
  (`sum_antidiagonal_choose_mul_ascPochhammer_add`), and the duplication
  `(2x − 1)_{2j} = 4^j (x − 1/2)_j (x)_j` (`ascPochhammer_eval_two_mul`);
  `hasSum_normalizedBessel_sq` the series.
* `integral_pow_mul_exp_mul_normalizedBessel_sq` — **the integral**: for `N ≥ 1`,
  `ν = (N − 1)/2` and every real `c`,
  `∫₀^∞ R^N e^{−R²/2} Λ_ν(cR²)² dR = (2^ν/Γ(ν + 1)) ₁F₁(ν + 1/2; 2ν + 1; −2c)`, by termwise
  integration against `∫₀^∞ R^{N+2j} e^{−R²/2} dR = 2^{ν+j} Γ(ν + j + 1)`; the series of the
  absolute values integrates to the convergent `₁F₁(ν + 1/2; 2ν + 1; 2|c|)`.  In the Bessel
  functions, `∫₀^∞ e^{−r²/2} r J_ν(λr)² dr = (λ²/2)^ν/Γ(ν + 1) ₁F₁(ν + 1/2; 2ν + 1; −2λ²)`, which is
  `e^{−λ²} I_ν(λ²)`, Weber's second exponential integral.
* `one_le_kummerM`, `le_integral_pow_mul_exp_mul_normalizedBessel_sq` — `₁F₁(a; b; z) ≥ 1` for
  `a ≥ 0`, `b > 0`, `z ≥ 0`, so by Kummer's transformation the integral is at least
  `(2^ν/Γ(ν + 1)) e^{−2c}` for `c ≥ 0`.

[BSVA, Theorem 2.2, pp. 9–11] uses the integral, from Gradshteyn–Ryzhik, for the Bergman kernel of
the eigenfunctions of the Dirac operator with the Gaussian weight.  See the reference key in
`references.md`.
-/

@[expose] public section

noncomputable section

open Real Finset Polynomial MeasureTheory Set
open scoped Nat

namespace ClassicalAnalysis

/-! ## The square of `Λ_ν` -/

/-- `(−1)^i (1 − y)_i = (y − i)_i`. -/
theorem neg_one_pow_mul_ascPochhammer_eval_one_sub (y : ℝ) (i : ℕ) :
    (-1) ^ i * (ascPochhammer ℝ i).eval (1 - y) = (ascPochhammer ℝ i).eval (y - i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ascPochhammer_succ_eval, pow_succ, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp,
      eval_add, eval_X, eval_one]
    push_cast
    rw [show y - (i + 1) + 1 = y - i by ring, ← ih]
    ring

/-- **A Vandermonde identity**: `∑_{i + l = j} C(j, i) (x + i)_l (x + l)_i = (2x + j − 1)_j`, from
the Chu–Vandermonde identity with `a = 1 − x − j`, `c = x`. -/
theorem sum_antidiagonal_choose_mul_ascPochhammer_add (x : ℝ) (j : ℕ) :
    ∑ il ∈ antidiagonal j, (j.choose il.1 : ℝ) * ((ascPochhammer ℝ il.2).eval (x + il.1) *
      (ascPochhammer ℝ il.1).eval (x + il.2)) = (ascPochhammer ℝ j).eval (2 * x + j - 1) := by
  have h := sum_antidiagonal_choose_mul_ascPochhammer j (1 - x - j) x
  rw [show x - (1 - x - j) = 2 * x + j - 1 by ring] at h
  rw [← h]
  refine sum_congr rfl fun il hil => ?_
  rw [mem_antidiagonal] at hil
  rw [show (1 : ℝ) - x - j = 1 - (x + j) by ring, neg_one_pow_mul_ascPochhammer_eval_one_sub,
    show x + (j : ℝ) - il.1 = x + il.2 by rw [← hil]; push_cast; ring]
  ring

/-- `Γ(i + ν + 1) = (ν + 1)_i Γ(ν + 1)` for `ν > −1`. -/
theorem Gamma_nat_add_eq_mul_ascPochhammer {ν : ℝ} (hν : -1 < ν) (i : ℕ) :
    Gamma (i + ν + 1) = (ascPochhammer ℝ i).eval (ν + 1) * Gamma (ν + 1) := by
  rw [show (i : ℝ) + ν + 1 = (ν + 1) + i by ring]
  exact Gamma_add_nat_eq_mul_ascPochhammer fun l _ => by
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    linarith

theorem ascPochhammer_eval_pos {x : ℝ} (hx : 0 < x) (i : ℕ) : 0 < (ascPochhammer ℝ i).eval x :=
  ascPochhammer_pos i x hx

/-- **The coefficients of `Λ_ν²`**, `ν > −1/2`:
`∑_{i + l = j} c_i c_l = (−1)^j (ν + 1/2)_j/(Γ(ν + 1) Γ(j + ν + 1) (2ν + 1)_j j!)`. -/
theorem sum_antidiagonal_normalizedBesselCoeff_mul {ν : ℝ} (hν : -1 / 2 < ν) (j : ℕ) :
    ∑ il ∈ antidiagonal j, normalizedBesselCoeff ν il.1 * normalizedBesselCoeff ν il.2 =
      (-1) ^ j * (ascPochhammer ℝ j).eval (ν + 1 / 2) / (Gamma (ν + 1) * Gamma (j + ν + 1) *
        (ascPochhammer ℝ j).eval (2 * ν + 1) * (j ! : ℝ)) := by
  have hν1 : -1 < ν := by linarith
  set x := ν + 1 with hx
  have hx0 : 0 < x := by linarith
  have hG : 0 < Gamma x := Gamma_pos_of_pos hx0
  have hP : ∀ i, 0 < (ascPochhammer ℝ i).eval x := ascPochhammer_eval_pos hx0
  have hPs : ∀ i l : ℕ, 0 < (ascPochhammer ℝ l).eval (x + i) := fun i l =>
    ascPochhammer_eval_pos (by positivity) l
  have h2ν : 0 < 2 * ν + 1 := by linarith
  have hQ : 0 < (ascPochhammer ℝ j).eval (2 * ν + 1) := ascPochhammer_eval_pos h2ν j
  -- each product
  have hterm : ∀ il ∈ antidiagonal j, normalizedBesselCoeff ν il.1 * normalizedBesselCoeff ν il.2 =
      (-(1 / 4 : ℝ)) ^ j / (Gamma x ^ 2 * (j ! : ℝ) * (ascPochhammer ℝ j).eval x ^ 2) *
        ((j.choose il.1 : ℝ) * ((ascPochhammer ℝ il.2).eval (x + il.1) *
          (ascPochhammer ℝ il.1).eval (x + il.2))) := by
    rintro ⟨i, l⟩ hil
    rw [mem_antidiagonal] at hil
    subst hil
    simp only
    have e1 : (ascPochhammer ℝ (i + l)).eval x =
        (ascPochhammer ℝ i).eval x * (ascPochhammer ℝ l).eval (x + i) :=
      ascPochhammer_eval_add x i l
    have e2 : (ascPochhammer ℝ (i + l)).eval x =
        (ascPochhammer ℝ l).eval x * (ascPochhammer ℝ i).eval (x + l) := by
      rw [add_comm i l]; exact ascPochhammer_eval_add x l i
    have e3 : ((i + l).choose i : ℝ) * (i ! : ℝ) * (l ! : ℝ) = ((i + l) ! : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i l)
      rw [Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    rw [normalizedBesselCoeff, normalizedBesselCoeff, Gamma_nat_add_eq_mul_ascPochhammer hν1,
      Gamma_nat_add_eq_mul_ascPochhammer hν1, ← e3, ← hx]
    have hPi := hP i
    have hPl := hP l
    have hPil := hPs i l
    have hPli := hPs l i
    have hfi : (0 : ℝ) < i ! := by positivity
    have hfl : (0 : ℝ) < l ! := by positivity
    have hc : (0 : ℝ) < ((i + l).choose i : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    rw [sq ((ascPochhammer ℝ (i + l)).eval x)]
    nth_rewrite 1 [e1]
    rw [e2, pow_add]
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum, sum_antidiagonal_choose_mul_ascPochhammer_add,
    Gamma_nat_add_eq_mul_ascPochhammer hν1]
  -- `(2x + j − 1)_j (2x − 1)_j = (2x − 1)_{2j} = 4^j (x − 1/2)_j (x)_j`
  have hdup : (ascPochhammer ℝ j).eval (2 * x + j - 1) * (ascPochhammer ℝ j).eval (2 * ν + 1) =
      4 ^ j * (ascPochhammer ℝ j).eval (ν + 1 / 2) * (ascPochhammer ℝ j).eval x := by
    have h1 := ascPochhammer_eval_add (2 * ν + 1) j j
    have h2 := ascPochhammer_eval_two_mul (ν + 1 / 2) j
    have h3 : (2 : ℝ) * (ν + 1 / 2) = 2 * ν + 1 := by ring
    have h4 : ν + 1 / 2 + 1 / 2 = x := by rw [hx]; ring
    rw [h3, h4, show 2 * j = j + j by ring, h1] at h2
    rw [show 2 * x + j - 1 = 2 * ν + 1 + j by rw [hx]; ring, mul_comm]
    exact h2
  have hPj := hP j
  have hfac : (0 : ℝ) < j ! := by positivity
  have hpow : (-(1 / 4 : ℝ)) ^ j * 4 ^ j = (-1) ^ j := by
    rw [← mul_pow]; norm_num
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination ((-(1 / 4 : ℝ)) ^ j * Gamma x ^ 2 * (ascPochhammer ℝ j).eval x *
    (j ! : ℝ)) * hdup + ((ascPochhammer ℝ j).eval (ν + 1 / 2) * Gamma x ^ 2 *
      (ascPochhammer ℝ j).eval x ^ 2 * (j ! : ℝ)) * hpow

/-- **The series of `Λ_ν²`**, `ν > −1/2`. -/
theorem hasSum_normalizedBessel_sq {ν : ℝ} (hν : -1 / 2 < ν) (u : ℝ) :
    HasSum (fun j : ℕ => (-1) ^ j * (ascPochhammer ℝ j).eval (ν + 1 / 2) /
      (Gamma (ν + 1) * Gamma (j + ν + 1) * (ascPochhammer ℝ j).eval (2 * ν + 1) * (j ! : ℝ)) *
        u ^ j) (normalizedBessel ν u ^ 2) := by
  have hν1 : -1 < ν := by linarith
  have hs : Summable fun j => ‖normalizedBesselCoeff ν j * u ^ j‖ :=
    (summable_abs_normalizedBesselCoeff hν1 u).congr fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs
  have hsum := summable_norm_sum_mul_antidiagonal_of_summable_norm hs hs
  rw [← (hasSum_normalizedBessel hν1 u).tsum_eq, sq, hprod]
  have e : ∀ j, ∑ kl ∈ antidiagonal j, normalizedBesselCoeff ν kl.1 * u ^ kl.1 *
      (normalizedBesselCoeff ν kl.2 * u ^ kl.2) =
      (-1) ^ j * (ascPochhammer ℝ j).eval (ν + 1 / 2) / (Gamma (ν + 1) * Gamma (j + ν + 1) *
        (ascPochhammer ℝ j).eval (2 * ν + 1) * (j ! : ℝ)) * u ^ j := fun j => by
    rw [← sum_antidiagonal_normalizedBesselCoeff_mul hν, sum_mul]
    refine sum_congr rfl fun kl hkl => ?_
    rw [mem_antidiagonal] at hkl
    rw [← hkl, pow_add]
    ring
  simp only [e] at hsum ⊢
  exact hsum.of_norm.hasSum

/-! ## The integral -/

/-- `∫₀^∞ R^m e^{−R²/2} dR` converges. -/
theorem integrableOn_pow_mul_exp_neg_sq_div_two (m : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ m * Real.exp (-r ^ 2 / 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
    (s := m) (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith)
  refine h.congr_fun (fun r hr => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast]
  ring_nf

/-- **Weber's second exponential integral at `p² = 1/2`, normalized**: for `N ≥ 1`,
`ν = (N − 1)/2` and real `c`,
`∫₀^∞ R^N e^{−R²/2} Λ_ν(cR²)² dR = (2^ν/Γ(ν + 1)) ₁F₁(ν + 1/2; 2ν + 1; −2c)`. -/
theorem integral_pow_mul_exp_mul_normalizedBessel_sq {N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    ∫ R in Ioi (0 : ℝ), R ^ N * Real.exp (-R ^ 2 / 2) *
        normalizedBessel (((N : ℝ) - 1) / 2) (c * R ^ 2) ^ 2 =
      2 ^ (((N : ℝ) - 1) / 2) / Gamma (((N : ℝ) + 1) / 2) * kummerM ((N : ℝ) / 2) N (-(2 * c)) := by
  set ν := ((N : ℝ) - 1) / 2 with hνdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hν : -1 / 2 < ν := by rw [hνdef]; linarith
  have hν1 : -1 < ν := by linarith
  have hb : (0 : ℝ) < N := by linarith
  set d : ℕ → ℝ := fun j => (-1) ^ j * (ascPochhammer ℝ j).eval (ν + 1 / 2) /
    (Gamma (ν + 1) * Gamma (j + ν + 1) * (ascPochhammer ℝ j).eval (2 * ν + 1) * (j ! : ℝ))
  have hνa : ν + 1 / 2 = (N : ℝ) / 2 := by rw [hνdef]; ring
  have hνb : 2 * ν + 1 = (N : ℝ) := by rw [hνdef]; ring
  have hνc : ν + 1 = ((N : ℝ) + 1) / 2 := by rw [hνdef]; ring
  set F : ℕ → ℝ → ℝ := fun j R => d j * c ^ j * (R ^ (N + 2 * j) * Real.exp (-R ^ 2 / 2))
  have hFint : ∀ j, Integrable (F j) (volume.restrict (Ioi 0)) := fun j =>
    (integrableOn_pow_mul_exp_neg_sq_div_two (N + 2 * j)).const_mul _
  -- the moments
  have hmom : ∀ j, ∫ R in Ioi (0 : ℝ), R ^ (N + 2 * j) * Real.exp (-R ^ 2 / 2) =
      2 ^ (ν + j) * Gamma (j + ν + 1) := fun j => by
    rw [integral_Ioi_pow_mul_exp_neg_sq_div_two]
    congr 2
    · rw [hνdef]; push_cast; ring
    · rw [hνdef]; push_cast; ring
  have hG : 0 < Gamma (ν + 1) := Gamma_pos_of_pos (by linarith)
  have hP : ∀ j, 0 < (ascPochhammer ℝ j).eval (ν + 1 / 2) := fun j =>
    ascPochhammer_eval_pos (by linarith) j
  have hQ : ∀ j, 0 < (ascPochhammer ℝ j).eval (2 * ν + 1) := fun j =>
    ascPochhammer_eval_pos (by linarith) j
  -- the integrated terms are the terms of the Kummer series
  have hIF : ∀ j, ∫ R in Ioi (0 : ℝ), F j R = 2 ^ ν / Gamma (ν + 1) *
      ((ascPochhammer ℝ j).eval ((N : ℝ) / 2) / ((ascPochhammer ℝ j).eval (N : ℝ) * (j ! : ℝ)) *
        (-(2 * c)) ^ j) := fun j => by
    simp only [F]
    rw [integral_const_mul, hmom, ← hνa, ← hνb]
    have hGj : 0 < Gamma (j + ν + 1) := gamma_add_pos hν1 j
    have hPj := hP j
    have hQj := hQ j
    simp only [d]
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, neg_pow (2 * c) j, mul_pow]
    field_simp
  have hIFn : ∀ j, ∫ R in Ioi (0 : ℝ), ‖F j R‖ = 2 ^ ν / Gamma (ν + 1) *
      ‖(ascPochhammer ℝ j).eval ((N : ℝ) / 2) / ((ascPochhammer ℝ j).eval (N : ℝ) * (j ! : ℝ)) *
        (2 * c) ^ j‖ := fun j => by
    have e : ∀ R ∈ Ioi (0 : ℝ), ‖F j R‖ = |d j| * |c| ^ j * (R ^ (N + 2 * j) *
        Real.exp (-R ^ 2 / 2)) := fun R hR => by
      simp only [F, norm_mul, Real.norm_eq_abs]
      rw [abs_pow, abs_of_nonneg (by have : (0 : ℝ) < R := hR; positivity :
        (0 : ℝ) ≤ R ^ (N + 2 * j)), abs_of_pos (Real.exp_pos _)]
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, hmom, ← hνa, ← hνb]
    have hGj : 0 < Gamma (j + ν + 1) := gamma_add_pos hν1 j
    have hPj := hP j
    have hQj := hQ j
    have hd : |d j| = (ascPochhammer ℝ j).eval (ν + 1 / 2) / (Gamma (ν + 1) * Gamma (j + ν + 1) *
        (ascPochhammer ℝ j).eval (2 * ν + 1) * (j ! : ℝ)) := by
      simp only [d]
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hPj,
        abs_of_pos (by positivity)]
    rw [hd, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hPj,
      abs_of_pos (by positivity : (0 : ℝ) < (ascPochhammer ℝ j).eval (2 * ν + 1) * (j ! : ℝ)),
      abs_pow, abs_mul, abs_two, mul_pow, Real.rpow_add (by norm_num), Real.rpow_natCast]
    field_simp
  have hsumn : Summable fun j => ∫ R in Ioi (0 : ℝ), ‖F j R‖ := by
    simp only [hIFn]
    exact (summable_norm_kummerM ((N : ℝ) / 2) hb (2 * c)).mul_left _
  have h1 := hasSum_integral_of_summable_integral_norm hFint hsumn
  have hpt : ∀ R ∈ Ioi (0 : ℝ), ∑' j, F j R =
      R ^ N * Real.exp (-R ^ 2 / 2) * normalizedBessel ν (c * R ^ 2) ^ 2 := fun R _ => by
    have h := (hasSum_normalizedBessel_sq hν (c * R ^ 2)).mul_left (R ^ N * Real.exp (-R ^ 2 / 2))
    rw [← h.tsum_eq]
    refine tsum_congr fun j => ?_
    simp only [F, d]
    rw [pow_add, mul_pow, ← pow_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt] at h1
  have h2 := (hasSum_kummerM ((N : ℝ) / 2) hb (-(2 * c))).mul_left (2 ^ ν / Gamma (ν + 1))
  simp only [← hIF] at h2
  rw [hνc] at h2
  exact h1.unique h2

/-- The integrand of `integral_pow_mul_exp_mul_normalizedBessel_sq` is integrable for `c ≥ 0`:
`|Λ_ν(cR²)| ≤ 1/Γ(ν + 1)` (`abs_normalizedBessel_le_inv_gamma`). -/
theorem integrableOn_pow_mul_exp_mul_normalizedBessel_sq {N : ℕ} (hN : 1 ≤ N) {c : ℝ}
    (hc : 0 ≤ c) :
    IntegrableOn (fun R : ℝ => R ^ N * Real.exp (-R ^ 2 / 2) *
      normalizedBessel (((N : ℝ) - 1) / 2) (c * R ^ 2) ^ 2) (Ioi 0) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set ν := ((N : ℝ) - 1) / 2 with hνdef
  have hν : -1 / 2 ≤ ν := by rw [hνdef]; linarith
  have hν1 : -1 < ν := by linarith
  have hcont : Continuous fun R : ℝ => R ^ N * Real.exp (-R ^ 2 / 2) *
      normalizedBessel ν (c * R ^ 2) ^ 2 := by
    have h := (contDiff_normalizedBessel hν1).continuous
    fun_prop
  refine ((integrableOn_pow_mul_exp_neg_sq_div_two N).mul_const ((Gamma (ν + 1))⁻¹ ^ 2)).mono'
    hcont.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
      (.of_forall fun R hR => ?_))
  have hR : (0 : ℝ) < R := hR
  have hb := abs_normalizedBessel_le_inv_gamma hν (u := c * R ^ 2) (by positivity)
  have hb2 : normalizedBessel ν (c * R ^ 2) ^ 2 ≤ (Gamma (ν + 1))⁻¹ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hb2 (by positivity)

/-- `₁F₁(a; b; z) ≥ 1` for `a ≥ 0`, `b > 0`, `z ≥ 0`: every term is `≥ 0`, the first is `1`. -/
theorem one_le_kummerM {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 ≤ z) : 1 ≤ kummerM a b z := by
  have hs := (hasSum_kummerM a hb z).summable
  have h0 : ∀ j, 0 ≤ (ascPochhammer ℝ j).eval a / ((ascPochhammer ℝ j).eval b * (j ! : ℝ)) *
      z ^ j := fun j => by
    have h1 := ascPochhammer_eval_pos ha j
    have h2 := ascPochhammer_eval_pos hb j
    positivity
  have := hs.le_tsum 0 fun j _ => h0 j
  simpa [kummerM] using this

/-- **A lower bound**: `∫₀^∞ R^N e^{−R²/2} Λ_ν(cR²)² dR ≥ (2^ν/Γ(ν + 1)) e^{−2c}` for `c ≥ 0`,
by Kummer's transformation `₁F₁(ν + 1/2; 2ν + 1; −2c) = e^{−2c} ₁F₁(ν + 1/2; 2ν + 1; 2c)`. -/
theorem le_integral_pow_mul_exp_mul_normalizedBessel_sq {N : ℕ} (hN : 1 ≤ N) {c : ℝ}
    (hc : 0 ≤ c) :
    2 ^ (((N : ℝ) - 1) / 2) / Gamma (((N : ℝ) + 1) / 2) * Real.exp (-(2 * c)) ≤
      ∫ R in Ioi (0 : ℝ), R ^ N * Real.exp (-R ^ 2 / 2) *
        normalizedBessel (((N : ℝ) - 1) / 2) (c * R ^ 2) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : (0 : ℝ) < N := by linarith
  rw [integral_pow_mul_exp_mul_normalizedBessel_sq hN,
    ← show (N : ℝ) - (N : ℝ) / 2 = (N : ℝ) / 2 by ring, ← exp_neg_mul_kummerM _ hb]
  have hG : 0 < Gamma (((N : ℝ) + 1) / 2) := Gamma_pos_of_pos (by linarith)
  have hK := one_le_kummerM (a := (N : ℝ) / 2) (by positivity) hb (by positivity : 0 ≤ 2 * c)
  have : 0 < (2 : ℝ) ^ (((N : ℝ) - 1) / 2) / Gamma (((N : ℝ) + 1) / 2) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ this.le
  have := Real.exp_pos (-(2 * c))
  nlinarith

end ClassicalAnalysis
