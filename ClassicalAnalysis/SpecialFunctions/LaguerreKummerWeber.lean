/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.HankelMacdonald
public import ClassicalAnalysis.Gaussian.HermiteFunctions

/-!
# Laguerre polynomials as Kummer functions, Weber's integral at `τ = 1/2`, a Hermite recurrence

The Clifford-free facts that [BDeSS09b, §§2.3–2.4] (pp. 13–17) recalls:

* `generalizedLaguerre_eval_eq_ascPochhammer_mul_kummerM`,
  `generalizedLaguerre_eval_eq_Gamma_mul_kummerM` — the Laguerre polynomials in terms of Kummer's
  function, `L_ℓ^α(u) = (α + 1)_ℓ/ℓ! ₁F₁(−ℓ; α + 1; u) = Γ(ℓ + α + 1)/(Γ(ℓ + 1)Γ(α + 1)) ₁F₁(−ℓ; α + 1; u)`,
  `α > −1`;
* `generalizedLaguerre_eval_eq_sum_Gamma` — the Gamma form of the Laguerre polynomials,
  `L_ℓ^α(u) = ∑ₛ (−1)ˢ Γ(ℓ + α + 1)/(Γ(ℓ − s + 1) Γ(α + s + 1)) uˢ/s!`, `α > −1`;
* `hasSum_Gamma_kummerM` — the Gamma form of Kummer's function,
  `₁F₁(a; c; u) = Γ(c)/Γ(a) ∑ₛ Γ(a + s)/Γ(c + s) uˢ/s!`, `a, c > 0`;
* `integral_rpow_mul_besselJ_mul_exp_neg_sq_half` — Weber's integral at `τ = 1/2`,
  `∫₀^∞ r^{ν+1} J_ν(ρr) e^{−r²/2} dr = ρ^ν e^{−ρ²/2}`, `ν > −1`, `ρ > 0`;
* `hermite_succ_succ_sub` — the three-term recurrence `He_{n+2} − x He_{n+1} + (n + 1) He_n = 0` of
  the probabilists' Hermite polynomials.
-/

@[expose] public section

noncomputable section

open Real Finset Polynomial MeasureTheory Set
open scoped Nat

namespace ClassicalAnalysis

/-- **The Laguerre polynomials as Kummer functions**, Pochhammer form:
`L_ℓ^α(u) = (α + 1)_ℓ/ℓ! ₁F₁(−ℓ; α + 1; u)`, `α > −1`. -/
theorem generalizedLaguerre_eval_eq_ascPochhammer_mul_kummerM {α : ℝ} (hα : -1 < α) (n : ℕ)
    (u : ℝ) :
    (generalizedLaguerre α n).eval u =
      (ascPochhammer ℝ n).eval (α + 1) / (n ! : ℝ) * kummerM (-(n : ℝ)) (α + 1) u := by
  rw [kummerM_neg_nat, generalizedLaguerre, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hpos : ∀ j : ℕ, 0 < (ascPochhammer ℝ j).eval (α + 1) := fun j => by
    rw [ascPochhammer_eval_eq_prod_range]
    exact Finset.prod_pos fun l _ => by have : (0 : ℝ) ≤ l := l.cast_nonneg; linarith
  have hsplit : (ascPochhammer ℝ n).eval (α + 1) =
      (ascPochhammer ℝ i).eval (α + 1) * ∏ l ∈ Finset.Ico i n, (α + l + 1) := by
    rw [ascPochhammer_eval_eq_prod_range, ascPochhammer_eval_eq_prod_range,
      ← Finset.prod_range_mul_prod_Ico _ hin]
    congr 1
    exact Finset.prod_congr rfl fun l _ => by ring
  have hfac : ((n.choose i : ℕ) : ℝ) * (i ! : ℝ) * ((n - i)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hi0 := (hpos i).ne'
  have hn0 : (n ! : ℝ) ≠ 0 := by positivity
  have hi1 : (i ! : ℝ) ≠ 0 := by positivity
  have hi2 : ((n - i)! : ℝ) ≠ 0 := by positivity
  have hc0 : ((n.choose i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hin).ne'
  rw [eval_mul, eval_C, eval_pow, eval_X, hsplit, ← hfac]
  field_simp

/-- **The Laguerre polynomials as Kummer functions**, Gamma form:
`L_ℓ^α(u) = Γ(ℓ + α + 1)/(Γ(ℓ + 1) Γ(α + 1)) ₁F₁(−ℓ; α + 1; u)`, `α > −1`. -/
theorem generalizedLaguerre_eval_eq_Gamma_mul_kummerM {α : ℝ} (hα : -1 < α) (n : ℕ) (u : ℝ) :
    (generalizedLaguerre α n).eval u =
      Gamma (n + α + 1) / (Gamma (n + 1) * Gamma (α + 1)) * kummerM (-(n : ℝ)) (α + 1) u := by
  have hα1 : 0 < α + 1 := by linarith
  rw [generalizedLaguerre_eval_eq_ascPochhammer_mul_kummerM hα, (ascPochhammer_eval_eq_Gamma_div hα1 n).2,
    Gamma_nat_eq_factorial,
    show α + 1 + (n : ℝ) = n + α + 1 by ring]
  have hG : Gamma (α + 1) ≠ 0 := (Gamma_pos_of_pos hα1).ne'
  have hn0 : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **The Gamma form of the Laguerre polynomials**:
`L_ℓ^α(u) = ∑ₛ (−1)ˢ Γ(ℓ + α + 1)/(Γ(ℓ − s + 1) Γ(α + s + 1)) uˢ/s!`, `α > −1`. -/
theorem generalizedLaguerre_eval_eq_sum_Gamma {α : ℝ} (hα : -1 < α) (n : ℕ) (u : ℝ) :
    (generalizedLaguerre α n).eval u = ∑ s ∈ Finset.range (n + 1),
      (-1) ^ s * Gamma (n + α + 1) / (Gamma (((n - s : ℕ) : ℝ) + 1) * Gamma (α + s + 1)) *
        (u ^ s / (s ! : ℝ)) := by
  have hα1 : 0 < α + 1 := by linarith
  rw [generalizedLaguerre, eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hsplit : (ascPochhammer ℝ n).eval (α + 1) =
      (ascPochhammer ℝ i).eval (α + 1) * ∏ l ∈ Finset.Ico i n, (α + l + 1) := by
    rw [ascPochhammer_eval_eq_prod_range, ascPochhammer_eval_eq_prod_range,
      ← Finset.prod_range_mul_prod_Ico _ hin]
    congr 1
    exact Finset.prod_congr rfl fun l _ => by ring
  rw [(ascPochhammer_eval_eq_Gamma_div hα1 n).2, (ascPochhammer_eval_eq_Gamma_div hα1 i).2] at hsplit
  have hG : Gamma (α + 1) ≠ 0 := (Gamma_pos_of_pos hα1).ne'
  have hGi : Gamma (α + 1 + i) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hprod : ∏ l ∈ Finset.Ico i n, (α + l + 1) = Gamma (n + α + 1) / Gamma (α + i + 1) := by
    rw [show (n : ℝ) + α + 1 = α + 1 + n by ring, show α + (i : ℝ) + 1 = α + 1 + i by ring,
      eq_div_iff hGi]
    field_simp at hsplit
    linarith
  rw [eval_mul, eval_C, eval_pow, eval_X, hprod, Gamma_nat_eq_factorial]
  have hi1 : (i ! : ℝ) ≠ 0 := by positivity
  have hi2 : ((n - i)! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **The Gamma form of Kummer's function**: `₁F₁(a; c; u) = Γ(c)/Γ(a) ∑ₛ Γ(a + s)/Γ(c + s) uˢ/s!`,
`a, c > 0`. -/
theorem hasSum_Gamma_kummerM {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (u : ℝ) :
    HasSum (fun s : ℕ => Gamma c / Gamma a * (Gamma (a + s) / Gamma (c + s) * (u ^ s / (s ! : ℝ))))
      (kummerM a c u) := by
  refine (hasSum_kummerM a hc u).congr_fun fun s => ?_
  rw [(ascPochhammer_eval_eq_Gamma_div ha s).2, (ascPochhammer_eval_eq_Gamma_div hc s).2]
  have h1 : Gamma a ≠ 0 := (Gamma_pos_of_pos ha).ne'
  have h2 : Gamma c ≠ 0 := (Gamma_pos_of_pos hc).ne'
  have h3 : Gamma (c + s) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have h4 : (s ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Weber's integral at `τ = 1/2`**: `∫₀^∞ r^{ν+1} J_ν(ρr) e^{−r²/2} dr = ρ^ν e^{−ρ²/2}`,
`ν > −1`, `ρ > 0`. -/
theorem integral_rpow_mul_besselJ_mul_exp_neg_sq_half {ν ρ : ℝ} (hν : -1 < ν) (hρ : 0 < ρ) :
    ∫ r in Ioi (0 : ℝ), r ^ (ν + 1) * besselJ ν (ρ * r) * Real.exp (-r ^ 2 / 2) =
      ρ ^ ν * Real.exp (-ρ ^ 2 / 2) := by
  have h := integral_exp_neg_mul_sq_mul_rpow_mul_besselJ hν (τ := 1 / 2) (by norm_num) hρ
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.one_rpow, mul_one,
    show (4 : ℝ) * (1 / 2) = 2 by norm_num] at h
  rw [show -ρ ^ 2 / 2 = -(ρ ^ 2 / 2) by ring, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  simp only
  rw [show -r ^ 2 / 2 = -(1 / 2 * r ^ 2) by ring]
  ring

/-- **The three-term recurrence** of the probabilists' Hermite polynomials,
`He_{n+2} − x He_{n+1} + (n + 1) He_n = 0`. -/
theorem hermite_succ_succ_sub (n : ℕ) :
    hermite (n + 2) - X * hermite (n + 1) + ((n + 1 : ℕ) : Polynomial ℤ) * hermite n = 0 := by
  rw [hermite_succ (n + 1), derivative_hermite_succ]
  ring

end ClassicalAnalysis
