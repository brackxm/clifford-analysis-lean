/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.Gegenbauer

/-!
# The Gegenbauer form of `CK(x^s P_k)` through the classical `C_s^μ`

`CK/Gegenbauer.lean` writes the CK extension of `x^s P_k` in the closed form of [DSS92, III.2.2,
Theorem 2.2.1, p. 312] through `gegenbauer μ s`, the explicit sum
`∑_{l ≤ s/2} (−1)^l (μ)_{s−l} / (l! (s−2l)!) (2t)^{s−2l}`, without naming its properties.
`ClassicalAnalysis/Gegenbauer/Basic.lean` defines the Gegenbauer polynomial `gegenbauerPolynomial μ s` by its
three-term recurrence.  They are the same polynomial, for every real `μ`
(`gegenbauer_eq_gegenbauerPolynomial`), so the closed form is literally in terms of the
classical `C_s^μ`: the homogeneous `G_s^μ` of `CK/Gegenbauer.lean` is `r^s C_s^μ(x₀/r)`
(`eval_ckGegenbauer_eq_gegenbauerPolynomial`).

Through the identification, `gegenbauer` inherits the recurrence, parity, derivative and
differential equation of `ClassicalAnalysis/Gegenbauer/Basic.lean`.  The derivative, `d/dt C_{s+1}^μ =
2μ C_s^{μ+1}` (`derivative_gegenbauer_succ`), is the relation `A' = (2k + s + m − 1) B` of the
source's proof between its two coefficient functions `A = λ C_s^μ` and
`B = λ (2μ/(s + 2μ)) C_{s−1}^{μ+1}`, `2μ = 2k + m − 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- **`gegenbauer` is the Gegenbauer polynomial**: the explicit sum of `CK/Gegenbauer.lean`
equals the polynomial defined by the three-term recurrence, for every real `μ`. -/
theorem gegenbauer_eq_gegenbauerPolynomial (μ : ℝ) (s : ℕ) :
    gegenbauer μ s = gegenbauerPolynomial μ s := by
  ext i
  rw [gegenbauer, Polynomial.finsetSum_coeff, coeff_gegenbauerPolynomial]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · obtain ⟨hi, j, hj⟩ := h
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left (by omega), gegenbauerCoeff, ite_eq_left (by omega),
        gegenbauerPolynomialCoeff, show (s - i) / 2 = j by omega, show s - j = i + j by omega,
        show s - 2 * j = i by omega]
    · intro l _ hlj
      split_ifs with hl
      · exact gegenbauerCoeff_of_lt (by omega)
      · rfl
    · intro hj'
      exact absurd (Finset.mem_range.mpr (by omega)) hj'
  · refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with hl
    · by_cases h2 : 2 * l ≤ s
      · exact absurd ⟨by omega, ⟨l, by omega⟩⟩ h
      · exact gegenbauerCoeff_of_lt (by omega)
    · rfl

/-- **`G_s^μ(x₀, r²) = r^s C_s^μ(x₀/r)`** with the classical `C_s^μ`, at a point with
`r² = x₀² + |x|² > 0`. -/
theorem eval_ckGegenbauer_eq_gegenbauerPolynomial (μ : ℝ) (s : ℕ) (y : Option (Fin n) → ℝ)
    {r : ℝ} (hr : 0 < r) (hR : ∑ v, y v ^ 2 = r ^ 2) :
    MvPolynomial.eval y (ckGegenbauer μ s) =
      r ^ s * (gegenbauerPolynomial μ s).eval (y none / r) := by
  rw [eval_ckGegenbauer μ s y hr hR, gegenbauer_eq_gegenbauerPolynomial]

/-- `d/dt C_{s+1}^μ = 2μ C_s^{μ+1}` for `gegenbauer`: with `(s + 1 + 2μ) · 2μ/(s + 1 + 2μ) = 2μ`
it is the relation `A' = (2k + s + m − 1) B` of [DSS92, III.2.2, proof of Theorem 2.2.1,
p. 313]. -/
theorem derivative_gegenbauer_succ (μ : ℝ) (s : ℕ) :
    Polynomial.derivative (gegenbauer μ (s + 1)) =
      Polynomial.C (2 * μ) * gegenbauer (μ + 1) s := by
  rw [gegenbauer_eq_gegenbauerPolynomial, gegenbauer_eq_gegenbauerPolynomial,
    derivative_gegenbauerPolynomial]

end CliffordAnalysis
