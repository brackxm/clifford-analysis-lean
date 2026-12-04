/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.KummerSummation
public import ClassicalAnalysis.SpecialFunctions.LaguerreKummerWeber

/-!
# Kummer's function as the Gamma series of the cylindrical spectrum

Clifford-free.  The one-dimensional identities behind the displays of [BDeSS09b, §§6.3.1–6.3.2]
(pp. 81–84), the spectra of the Gaussian and of `x` times the Gaussian:

* `hasSum_Gamma_div_factorial_two_mul_kummerM` — for `a > 0`,
  `∑_ℓ (−1)^ℓ 2^ℓ Γ(a + ℓ)/(Γ(a) (2ℓ)!) y^{2ℓ} = ₁F₁(a; 1/2; −y²/2)`;
* `hasSum_Gamma_div_factorial_two_mul_add_one_kummerM` — for `a > 0`,
  `∑_ℓ (−1)^ℓ 2^ℓ Γ(a + ℓ)/(Γ(a) (2ℓ + 1)!) y^{2ℓ} = ₁F₁(a; 3/2; −y²/2)`;
* `hyp1F2_zero`, `hyp2F2_zero`, `sum_choose_mul_neg_two_pow` — `₁F₂(a; b, c; 0) = 1`,
  `₂F₂(a, b; c, d; 0) = 1`, `∑ᵤ C(p, u)(−2)ᵘ = (−1)ᵖ`;
* `intervalIntegral_one_sub_sq_rpow` — `∫_{−1}^{1} (1 − t²)^β dt = √π Γ(β + 1)/Γ(β + 3/2)`,
  `β > −1`;
* `sum_choose_neg_two_pow_hyp2F2_eq_kummerM` — Proposition 6.3 of [BDeSS09b] (p. 92) at
  `z = −y²/2`, in the form the spectra of §§6.3.5–6.3.6 take:
  `2ᵖ (a)_p ∑ᵤ C(p, u)(−2)ᵘ ₂F₂(a + u, b; a, c; −y²/2) = (−2)ᵖ (a)_p e^{−y²/2}
  ∑ᵤ C(p, u) (b)_u/((a)_u (c)_u) (−y²)ᵘ ₁F₁(c − b; c + u; y²/2)`;
* `hermiteLaguerre_eval_eq_kummerM` — `2ᵖ p! L_p^α(y) = 2ᵖ (α + 1)_p ₁F₁(−p; α + 1; y)`, the
  generalized Clifford–Hermite polynomial in Kummer form ([BDeSS09b, (2.12)]).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Finset Polynomial
open scoped Nat

namespace ClassicalAnalysis

/-- **The Gaussian's spectrum as a Gamma series** [BDeSS09b, §6.3.1, p. 82]: for `a > 0`,
`∑_ℓ (−1)^ℓ 2^ℓ Γ(a + ℓ)/(Γ(a) (2ℓ)!) y^{2ℓ} = ₁F₁(a; 1/2; −y²/2)`. -/
theorem hasSum_Gamma_div_factorial_two_mul_kummerM {a : ℝ} (ha : 0 < a) (y : ℝ) :
    HasSum (fun l : ℕ => (-1) ^ l * 2 ^ l * Gamma (a + l) / (Gamma a * ((2 * l)! : ℝ)) *
      y ^ (2 * l)) (kummerM a (1 / 2) (-y ^ 2 / 2)) := by
  refine (hasSum_kummerM a (by norm_num : (0 : ℝ) < 1 / 2) (-y ^ 2 / 2)).congr_fun fun l => ?_
  have hG := (Gamma_pos_of_pos ha).ne'
  have hp := (ascPochhammer_pos l (1 / 2 : ℝ) (by norm_num)).ne'
  have hl : (l ! : ℝ) ≠ 0 := by positivity
  rw [Gamma_add_nat_eq_ascPochhammer_mul ha, factorial_two_mul_eq,
    show (-y ^ 2 / 2) ^ l = (-1) ^ l * y ^ (2 * l) / 2 ^ l by rw [pow_mul, div_pow, neg_pow]]
  rw [show (4 : ℝ) ^ l = 2 ^ l * 2 ^ l by rw [← mul_pow]; norm_num]
  field_simp

/-- **`x` times the Gaussian, the Gamma series** [BDeSS09b, §6.3.2, p. 84]: for `a > 0`,
`∑_ℓ (−1)^ℓ 2^ℓ Γ(a + ℓ)/(Γ(a) (2ℓ + 1)!) y^{2ℓ} = ₁F₁(a; 3/2; −y²/2)`. -/
theorem hasSum_Gamma_div_factorial_two_mul_add_one_kummerM {a : ℝ} (ha : 0 < a) (y : ℝ) :
    HasSum (fun l : ℕ => (-1) ^ l * 2 ^ l * Gamma (a + l) / (Gamma a * ((2 * l + 1)! : ℝ)) *
      y ^ (2 * l)) (kummerM a (3 / 2) (-y ^ 2 / 2)) := by
  refine (hasSum_kummerM a (by norm_num : (0 : ℝ) < 3 / 2) (-y ^ 2 / 2)).congr_fun fun l => ?_
  have hG := (Gamma_pos_of_pos ha).ne'
  have hp := (ascPochhammer_pos l (3 / 2 : ℝ) (by norm_num)).ne'
  have hl : (l ! : ℝ) ≠ 0 := by positivity
  rw [Gamma_add_nat_eq_ascPochhammer_mul ha, factorial_two_mul_add_one_eq,
    show (-y ^ 2 / 2) ^ l = (-1) ^ l * y ^ (2 * l) / 2 ^ l by rw [pow_mul, div_pow, neg_pow]]
  rw [show (4 : ℝ) ^ l = 2 ^ l * 2 ^ l by rw [← mul_pow]; norm_num]
  field_simp

/-- `₁F₂(a; b, c; 0) = 1`. -/
theorem hyp1F2_zero (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : hyp1F2 a b c 0 = 1 := by
  refine (hasSum_hyp1F2 a hb hc 0).unique ?_
  convert hasSum_single (f := fun n : ℕ => (ascPochhammer ℝ n).eval a /
      ((ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c * (n ! : ℝ)) * (0 : ℝ) ^ n) 0
    (fun n hn => by simp [zero_pow hn]) using 1
  simp

/-- `₂F₂(a, b; c, d; 0) = 1`. -/
theorem hyp2F2_zero (a b : ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : hyp2F2 a b c d 0 = 1 := by
  refine (hasSum_hyp2F2 a b hc hd 0).unique ?_
  convert hasSum_single (f := fun n : ℕ => (ascPochhammer ℝ n).eval a *
      (ascPochhammer ℝ n).eval b / ((ascPochhammer ℝ n).eval c * (ascPochhammer ℝ n).eval d *
        (n ! : ℝ)) * (0 : ℝ) ^ n) 0 (fun n hn => by simp [zero_pow hn]) using 1
  simp

/-- `∑ᵤ C(p, u)(−2)ᵘ = (−1)ᵖ`. -/
theorem sum_choose_mul_neg_two_pow (p : ℕ) :
    ∑ u ∈ range (p + 1), (p.choose u : ℝ) * (-2) ^ u = (-1) ^ p := by
  rw [show (-1 : ℝ) = -2 + 1 by norm_num, add_pow]
  exact sum_congr rfl fun u _ => by rw [one_pow, mul_one, mul_comm]

/-- **The Beta integral** `∫_{−1}^{1} (1 − t²)^β dt = √π Γ(β + 1)/Γ(β + 3/2)`, `β > −1`
([BDeSS09b, §6.3.1, p. 82], the `t`-integrals of the Gaussian's spectrum). -/
theorem intervalIntegral_one_sub_sq_rpow {β : ℝ} (hβ : -1 < β) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ β = √π * Gamma (β + 1) / Gamma (β + 3 / 2) := by
  have h := integral_cos_mul_sqrt_one_sub_sq_mul_rpow hβ 0
  simp only [zero_mul, Real.cos_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, zero_div, hyp1F2_zero _ (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : 0 < β + 3 / 2), mul_one] at h
  exact h

/-- **Proposition 6.3 of [BDeSS09b] (p. 92) at `z = −y²/2`**, the form of the spectra of
§§6.3.5–6.3.6: for `a, c > 0`,
`2ᵖ (a)_p ∑ᵤ C(p, u)(−2)ᵘ ₂F₂(a + u, b; a, c; −y²/2) = (−2)ᵖ (a)_p e^{−y²/2}
∑ᵤ C(p, u) (b)_u/((a)_u (c)_u) (−y²)ᵘ ₁F₁(c − b; c + u; y²/2)`. -/
theorem sum_choose_neg_two_pow_hyp2F2_eq_kummerM (p : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (b y : ℝ) :
    2 ^ p * (ascPochhammer ℝ p).eval a * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 (a + u) b a c (-y ^ 2 / 2) =
      (-2) ^ p * (ascPochhammer ℝ p).eval a * Real.exp (-y ^ 2 / 2) * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * ((ascPochhammer ℝ u).eval b /
          ((ascPochhammer ℝ u).eval a * (ascPochhammer ℝ u).eval c)) * (-y ^ 2) ^ u *
          kummerM (c - b) (c + u) (y ^ 2 / 2) := by
  rw [(sum_choose_mul_neg_two_pow_mul_hyp2F2 p ha hc b (-y ^ 2 / 2)).2, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [show -(-y ^ 2 / 2) = y ^ 2 / 2 by ring,
    show (-2 : ℝ) ^ p = (-1) ^ p * 2 ^ p by rw [← mul_pow]; norm_num,
    show (-y ^ 2) ^ u = 2 ^ u * (-y ^ 2 / 2) ^ u by rw [← mul_pow]; congr 1; ring]
  ring

/-- **The Laguerre factor in Kummer form**: `2ᵖ p! L_p^α(y) = 2ᵖ (α + 1)_p ₁F₁(−p; α + 1; y)`,
`α > −1` (the generalized Clifford–Hermite polynomials as `₁F₁`, [BDeSS09b, (2.12)]). -/
theorem hermiteLaguerre_eval_eq_kummerM {α : ℝ} (hα : -1 < α) (p : ℕ) (y : ℝ) :
    (hermiteLaguerre α p).eval y =
      2 ^ p * (ascPochhammer ℝ p).eval (α + 1) * kummerM (-(p : ℝ)) (α + 1) y := by
  have hp : (p ! : ℝ) ≠ 0 := by positivity
  rw [hermiteLaguerre, eval_mul, eval_C, generalizedLaguerre_eval_eq_ascPochhammer_mul_kummerM hα]
  field_simp

end ClassicalAnalysis
