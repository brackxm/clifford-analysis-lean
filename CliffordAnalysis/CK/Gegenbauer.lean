/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.CK.PositionPowerExtension
import CliffordAnalysis.Polynomial.CliffordHermite
import CliffordAnalysis.CK.TimeCoefficient
import CliffordAnalysis.CK.CoefficientDirac
import CliffordAnalysis.CK.ConjugateDirac
import CliffordAnalysis.Scalar.Fischer

/-!
# The CK extension of `x^s P_k` through Gegenbauer polynomials

[DSS92, III.2.2, Theorem 2.2.1, p. 312] states the CK extension of `x^s P_k`, `P_k` an inner
spherical monogenic of degree `k` on `ℝ^m`, as

`X_k^s(x₀, x) P_k =
  A_k^s r^s (C_s^μ(x₀/r) + (2k + m − 1)/(s + 2k + m − 1) C_{s−1}^{μ+1}(x₀/r) x/r) P_k`,

`μ = (m − 1)/2 + k`, `r² = x₀² + |x|²`, with the constants `A_k^s` of Remark 2.2.2 (1).
`CK/PositionPowerExtension.lean` has the same extension as a finite series; this file proves the
closed form (`ckExtension_polynomialPositionPower_eq_ckGegenbauerExtension`), with `m = n`.

* `gegenbauer μ s` is `C_s^μ` by its explicit sum, and `ckGegenbauer μ s` its homogenization
  `G_s^μ(x₀, R) = r^s C_s^μ(x₀/r)` as a polynomial in the `n + 1` CK variables
  (`eval_ckGegenbauer`), `R = x₀² + |x|²` (`ckRadiusSq`).
* `gegenbauerNorm μ s` is the source's `A_k^s`: `p!/(μ)_p` for `s = 2p`,
  `(s + 2μ) p!/(2μ (μ + 1)_p)` for `s = 2p + 1`.

**The proof avoids spatial derivatives and all hypergeometric identities.**  The source solves
an ODE in polar coordinates.  Here:

* `∂₀ G_{s+1}^μ = (s + 2μ) G_s^μ` for the total `x₀`-derivative (`pderiv_none_ckGegenbauer_succ`),
  a two-term identity between the coefficients (`gegenbauerCoeff_succ`);
* hence the closed form `F_s` satisfies `∂₀ F_{s+1} = κ(s + 1) F_s`
  (`ckTimeDerivative_ckGegenbauerExtension_succ`), given the recursion
  `A^{s+1}(s + 2μ) = κ(s + 1) A^s` (`gegenbauerNorm_succ`), where `κ` is the constant of
  `D(x^t P_k) = −κ(t) x^{t−1} P_k`;
* and so does the CK extension, since `∂₀ CK(f) = −CK(D f)` (`ckTimeDerivative_ckExtension`);
* both have boundary value `x^s P_k` (`ckBoundaryEval_ckGegenbauerExtension`: at `x₀ = 0` only
  the top term `R^{s/2}` survives, and `A` is what makes it `x^s`);
* and a CK polynomial is determined by its `x₀`-derivative and its boundary value
  (`eq_of_ckTimeDerivative_eq_of_ckBoundaryEval_eq`), so induction on `s` finishes.

The hypothesis `n + 2k ≥ 2`, i.e. `μ > 0`, excludes exactly `k = 0` with `n ≤ 1`: `n = 1`, where
`μ = 0`, `C_s^0 = 0` for `s > 0` and the source's normalization is undefined, and `n = 0`, where
`μ = −1/2`.  The series form of `CK/PositionPowerExtension.lean` covers both.

See the reference key in the repository README.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open Finset MvPolynomial

variable {n : ℕ}

/-! ### The coefficients -/

/-- The coefficient of `(2t)^{s−2l}` in the Gegenbauer polynomial `C_s^μ(t)`, times `2^{s−2l}`:
`(−1)^l (μ)_{s−l} 2^{s−2l} / (l! (s−2l)!)`, and `0` when `2l > s`. -/
def gegenbauerCoeff (μ : ℝ) (s l : ℕ) : ℝ :=
  if 2 * l ≤ s then
    (-1) ^ l * (ascPochhammer ℝ (s - l)).eval μ * 2 ^ (s - 2 * l) /
      ((l.factorial : ℝ) * ((s - 2 * l).factorial : ℝ))
  else 0

/-- Coefficients past the degree vanish. -/
theorem gegenbauerCoeff_of_lt {μ : ℝ} {s l : ℕ} (h : s < 2 * l) : gegenbauerCoeff μ s l = 0 := by
  simp [gegenbauerCoeff, not_le.mpr h]

/-- The one coefficient identity behind `∂₀ G_{s+1} = (s + 2μ) G_s`. -/
theorem gegenbauerCoeff_succ (μ : ℝ) (s l : ℕ) :
    gegenbauerCoeff μ (s + 1) l * ((s + 1 : ℕ) - 2 * l : ℝ) +
        2 * (l + 1) * gegenbauerCoeff μ (s + 1) (l + 1) =
      (s + 2 * μ) * gegenbauerCoeff μ s l := by
  rcases le_or_gt (2 * l) s with h | h
  · obtain ⟨a, rfl⟩ : ∃ a, s = 2 * l + a := ⟨s - 2 * l, by omega⟩
    have e1 : 2 * l + a + 1 - l = (l + a) + 1 := by omega
    have e2 : 2 * l + a + 1 - 2 * l = a + 1 := by omega
    have e3 : 2 * l + a - l = l + a := by omega
    have e4 : 2 * l + a - 2 * l = a := by omega
    have hsl : 2 * l ≤ 2 * l + a + 1 := by omega
    simp only [gegenbauerCoeff, hsl, h, ↓reduceIte, e1, e2, e3, e4]
    rw [ascPochhammer_succ_eval, Nat.factorial_succ]
    rcases a with _ | a
    · have hno : ¬ 2 * (l + 1) ≤ 2 * l + 0 + 1 := by omega
      simp only [hno, ↓reduceIte]
      push_cast
      field_simp
      ring
    · have hyes : 2 * (l + 1) ≤ 2 * l + (a + 1) + 1 := by omega
      have e5 : 2 * l + (a + 1) + 1 - (l + 1) = l + (a + 1) := by omega
      have e6 : 2 * l + (a + 1) + 1 - 2 * (l + 1) = a := by omega
      simp only [hyes, ↓reduceIte, e5, e6]
      rw [Nat.factorial_succ l, Nat.factorial_succ a]
      push_cast
      field_simp
      ring
  · rw [gegenbauerCoeff_of_lt h, gegenbauerCoeff_of_lt (by omega : s + 1 < 2 * (l + 1))]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
    · have hc : ((s + 1 : ℕ) : ℝ) = 2 * l := by exact_mod_cast h'
      rw [hc]; ring
    · rw [gegenbauerCoeff_of_lt h']; ring

/-! ### The Gegenbauer polynomials on the line -/

/-- **The Gegenbauer polynomial**
`C_s^μ(t) = ∑_{l ≤ s/2} (−1)^l (μ)_{s−l} / (l! (s−2l)!) (2t)^{s−2l}`, by its explicit sum. -/
def gegenbauer (μ : ℝ) (s : ℕ) : Polynomial ℝ :=
  ∑ l ∈ range (s + 1), Polynomial.C (gegenbauerCoeff μ s l) * Polynomial.X ^ (s - 2 * l)

/-- `C_0^μ = 1`. -/
theorem gegenbauer_zero (μ : ℝ) : gegenbauer μ 0 = 1 := by
  simp [gegenbauer, gegenbauerCoeff]

/-- `C_1^μ(t) = 2μ t`. -/
theorem gegenbauer_one (μ : ℝ) : gegenbauer μ 1 = Polynomial.C (2 * μ) * Polynomial.X := by
  rw [gegenbauer, sum_range_succ, sum_range_one]
  have h1 : gegenbauerCoeff μ 1 1 = 0 := gegenbauerCoeff_of_lt (by norm_num)
  rw [h1]
  simp [gegenbauerCoeff]
  ring

/-- `C_{2p}^μ(0) = (−1)^p (μ)_p / p!`, the value [DSS92, III.2.2, Remark 2.2.2 (1), p. 314]
inverts to get `A_k^{2p}`. -/
theorem gegenbauer_eval_zero_even (μ : ℝ) (p : ℕ) :
    (gegenbauer μ (2 * p)).eval 0 = (-1) ^ p * (ascPochhammer ℝ p).eval μ / (p.factorial : ℝ) := by
  rw [gegenbauer, Polynomial.eval_finsetSum, sum_eq_single p]
  · have h : 2 * p - p = p := by omega
    simp [gegenbauerCoeff, h]
  · intro l _ hlp
    rcases le_or_gt (2 * l) (2 * p) with h | h
    · simp [zero_pow (by omega : 2 * p - 2 * l ≠ 0)]
    · simp [gegenbauerCoeff_of_lt h]
  · intro h; exact absurd (mem_range.mpr (by omega)) h

/-! ### The homogeneous Gegenbauer polynomials in `n + 1` variables -/

/-- `R = x₀² + ∑ᵢ xᵢ²`, the squared norm on `ℝ^{n+1}`. -/
def ckRadiusSq (n : ℕ) : MvPolynomial (Option (Fin n)) ℝ :=
  ∑ v, X v ^ 2

/-- The homogeneous Gegenbauer polynomial `G_s^μ(x₀, R) = r^s C_s^μ(x₀/r)`, `r² = R`:
`∑_l (−1)^l (μ)_{s−l} / (l! (s−2l)!) (2x₀)^{s−2l} R^l`. -/
def ckGegenbauer (μ : ℝ) (s : ℕ) : MvPolynomial (Option (Fin n)) ℝ :=
  ∑ l ∈ range (s + 1), C (gegenbauerCoeff μ s l) * X none ^ (s - 2 * l) * ckRadiusSq n ^ l

/-- `∂₀ R = 2 x₀`. -/
theorem pderiv_none_ckRadiusSq : pderiv none (ckRadiusSq n) = 2 * X none := by
  classical
  simp only [ckRadiusSq, map_sum, pderiv_pow, pderiv_X, Pi.single_apply]
  rw [Fintype.sum_option]
  simp only [↓reduceIte, reduceCtorEq, mul_zero, Finset.sum_const_zero, add_zero]
  push_cast
  ring

/-- `G_0^μ = 1`. -/
@[simp]
theorem ckGegenbauer_zero (μ : ℝ) : ckGegenbauer (n := n) μ 0 = 1 := by
  simp [ckGegenbauer, gegenbauerCoeff]

/-- `∂₀ (x₀^a R^l) = a x₀^{a−1} R^l + 2l x₀^{a+1} R^{l−1}`. -/
theorem pderiv_none_monomial (a l : ℕ) :
    pderiv none (X none ^ a * ckRadiusSq n ^ l) =
      (a : MvPolynomial (Option (Fin n)) ℝ) * X none ^ (a - 1) * ckRadiusSq n ^ l +
        2 * (l : MvPolynomial (Option (Fin n)) ℝ) * X none ^ (a + 1) * ckRadiusSq n ^ (l - 1) := by
  rw [Derivation.leibniz, pderiv_pow, pderiv_pow, pderiv_X_self, pderiv_none_ckRadiusSq,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **`∂₀ G_{s+1}^μ = (s + 2μ) G_s^μ`**, the derivative being the total one in `x₀`
(`R` depends on `x₀`). -/
theorem pderiv_none_ckGegenbauer_succ (μ : ℝ) (s : ℕ) :
    pderiv none (ckGegenbauer (n := n) μ (s + 1)) = C (s + 2 * μ) * ckGegenbauer μ s := by
  have hterm : ∀ l, pderiv none
      (C (gegenbauerCoeff μ (s + 1) l) * X none ^ (s + 1 - 2 * l) * ckRadiusSq n ^ l) =
      C (gegenbauerCoeff μ (s + 1) l * ((s + 1 : ℕ) - 2 * l : ℝ)) * X none ^ (s - 2 * l) *
          ckRadiusSq n ^ l +
        C (2 * l * gegenbauerCoeff μ (s + 1) l) * X none ^ (s + 2 - 2 * l) *
          ckRadiusSq n ^ (l - 1) := by
    intro l
    rcases le_or_gt (2 * l) (s + 1) with h | h
    · obtain ⟨a, ha⟩ : ∃ a, s + 1 = 2 * l + a := ⟨s + 1 - 2 * l, by omega⟩
      have e1 : s + 1 - 2 * l = a := by omega
      have e3 : s + 2 - 2 * l = a + 1 := by omega
      have ecast : ((s + 1 : ℕ) : ℝ) - 2 * l = a := by rw [ha]; push_cast; ring
      rw [e1, e3, ecast, mul_assoc, pderiv_C_mul, pderiv_none_monomial]
      rcases a with _ | a
      · simp only [map_mul, map_natCast, map_ofNat, Nat.cast_zero, zero_mul, map_zero, zero_add,
          mul_zero]
        ring
      · rw [show s - 2 * l = a by omega, Nat.add_sub_cancel]
        simp only [map_mul, map_natCast, map_ofNat]
        ring
    · have h0 : gegenbauerCoeff μ (s + 1) l = 0 := gegenbauerCoeff_of_lt h
      simp only [h0, map_zero, zero_mul, mul_zero, zero_add]
  rw [ckGegenbauer, map_sum]
  simp_rw [hterm]
  rw [sum_add_distrib, sum_range_succ,
    sum_range_succ' (fun l => C (2 * (l : ℝ) * gegenbauerCoeff μ (s + 1) l) *
      X none ^ (s + 2 - 2 * l) * ckRadiusSq n ^ (l - 1)),
    show gegenbauerCoeff μ (s + 1) (s + 1) = 0 from gegenbauerCoeff_of_lt (by omega)]
  simp only [zero_mul, map_zero, CharP.cast_eq_zero, mul_zero, add_zero]
  rw [ckGegenbauer, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [show s + 2 - 2 * (l + 1) = s - 2 * l by omega, Nat.add_sub_cancel]
  have hcoef := gegenbauerCoeff_succ μ s l
  have : C (gegenbauerCoeff μ (s + 1) l * ((s + 1 : ℕ) - 2 * l : ℝ)) +
      C (2 * ((l + 1 : ℕ) : ℝ) * gegenbauerCoeff μ (s + 1) (l + 1)) =
      (C (s + 2 * μ) * C (gegenbauerCoeff μ s l) : MvPolynomial (Option (Fin n)) ℝ) := by
    rw [← map_add, ← map_mul, ← hcoef]
    push_cast
    ring_nf
  rw [← mul_assoc, ← mul_assoc, ← this]
  ring

/-! ### The normalization -/

/-- The source's constant `A_k^s` ([DSS92, III.2.2, Remark 2.2.2 (1), p. 314]), with
`μ = (m − 1)/2 + k`: `p!/(μ)_p` for `s = 2p` and `(s + 2μ) p! / (2μ (μ + 1)_p)` for
`s = 2p + 1`. -/
def gegenbauerNorm (μ : ℝ) (s : ℕ) : ℝ :=
  if Even s then ((s / 2).factorial : ℝ) / (ascPochhammer ℝ (s / 2)).eval μ
  else (s + 2 * μ) * ((s / 2).factorial : ℝ) / (2 * μ * (ascPochhammer ℝ (s / 2)).eval (μ + 1))

/-- The constant `κ(t)` of `D(x^t P_k) = −κ(t) x^{t−1} P_k`, written with `2μ = n − 1 + 2k`. -/
def gegenbauerKappa (μ : ℝ) (t : ℕ) : ℝ :=
  if Even t then t else t + 2 * μ

/-- `(μ)_{p+1} = μ (μ + 1)_p`. -/
theorem ascPochhammer_eval_succ_left (p : ℕ) (μ : ℝ) :
    (ascPochhammer ℝ (p + 1)).eval μ = μ * (ascPochhammer ℝ p).eval (μ + 1) := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

/-- `A^0 = 1`. -/
@[simp]
theorem gegenbauerNorm_zero (μ : ℝ) : gegenbauerNorm μ 0 = 1 := by
  simp [gegenbauerNorm]

/-- **The recursion** `N_{s+1} (s + 2μ) = κ(s + 1) N_s`, for `μ > 0`. -/
theorem gegenbauerNorm_succ {μ : ℝ} (hμ : 0 < μ) (s : ℕ) :
    gegenbauerNorm μ (s + 1) * (s + 2 * μ) = gegenbauerKappa μ (s + 1) * gegenbauerNorm μ s := by
  have hpos : ∀ p, 0 < (ascPochhammer ℝ p).eval μ := fun p => ascPochhammer_pos p μ hμ
  have hpos1 : ∀ p, 0 < (ascPochhammer ℝ p).eval (μ + 1) :=
    fun p => ascPochhammer_pos p (μ + 1) (by linarith)
  rcases Nat.even_or_odd s with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · have hodd : ¬ Even (p + p + 1) := Nat.not_even_iff_odd.mpr ⟨p, by ring⟩
    have heven : Even (p + p) := ⟨p, rfl⟩
    have h1 : (p + p + 1) / 2 = p := by omega
    have h2 : (p + p) / 2 = p := by omega
    simp only [gegenbauerNorm, gegenbauerKappa, hodd, heven, ↓reduceIte, h1, h2]
    have hl := ascPochhammer_eval_succ_left p μ
    rw [ascPochhammer_succ_eval] at hl
    have := hpos p; have := hpos1 p
    field_simp
    push_cast
    nlinarith [hl]
  · have heven : Even (2 * p + 1 + 1) := ⟨p + 1, by ring⟩
    have hodd : ¬ Even (2 * p + 1) := Nat.not_even_iff_odd.mpr ⟨p, rfl⟩
    have h1 : (2 * p + 1 + 1) / 2 = p + 1 := by omega
    have h2 : (2 * p + 1) / 2 = p := by omega
    simp only [gegenbauerNorm, gegenbauerKappa, hodd, heven, ↓reduceIte, h1, h2]
    have hl := ascPochhammer_eval_succ_left p μ
    have := hpos p; have := hpos1 p; have := hpos (p + 1)
    rw [hl, Nat.factorial_succ]
    field_simp
    push_cast
    ring

/-! ### Boundary values -/

/-- The spatial squared norm `ρ = ∑ᵢ xᵢ²`: a reducible alias of `scalarRadiusSquared`. -/
abbrev spatialRadiusSq (n : ℕ) : MvPolynomial (Fin n) ℝ := scalarRadiusSquared n

/-- `G_s^μ` at `x₀ = 0`, term by term. -/
theorem ckBoundaryScalarEval_ckGegenbauer (μ : ℝ) (s : ℕ) :
    ckBoundaryScalarEval n (ckGegenbauer μ s) =
      ∑ l ∈ range (s + 1), C (gegenbauerCoeff μ s l) * (0 : MvPolynomial (Fin n) ℝ) ^ (s - 2 * l) *
        spatialRadiusSq n ^ l := by
  change MvPolynomial.aeval (ckBoundaryScalarAssignment n) (ckGegenbauer μ s) = _
  have h0 : ckBoundaryScalarAssignment n none = 0 := rfl
  have hs : ∀ i, ckBoundaryScalarAssignment n (some i) = X i := fun _ => rfl
  simp only [ckGegenbauer, ckRadiusSq, map_sum, map_mul, map_pow, aeval_C, aeval_X,
    Fintype.sum_option, algebraMap_eq]
  refine sum_congr rfl fun l _ => ?_
  rw [map_add, map_sum, map_pow, aeval_X, h0]
  simp only [map_pow, aeval_X, hs, spatialRadiusSq, scalarRadiusSquared]
  ring

/-- `G_{2p}^μ(0, ρ) = c_p ρ^p` with `c_p = (−1)^p (μ)_p / p!`. -/
theorem ckBoundaryScalarEval_ckGegenbauer_even (μ : ℝ) (p : ℕ) :
    ckBoundaryScalarEval n (ckGegenbauer μ (2 * p)) =
      C ((-1) ^ p * (ascPochhammer ℝ p).eval μ / (p.factorial : ℝ)) * spatialRadiusSq n ^ p := by
  rw [ckBoundaryScalarEval_ckGegenbauer, sum_eq_single p]
  · have h : 2 * p - p = p := by omega
    simp [gegenbauerCoeff, h]
  · intro l hl hlp
    rcases le_or_gt (2 * l) (2 * p) with h | h
    · rw [zero_pow (by omega), mul_zero, zero_mul]
    · rw [gegenbauerCoeff_of_lt h, map_zero, zero_mul, zero_mul]
  · intro h; exact absurd (mem_range.mpr (by omega)) h

/-- `G_{2p+1}^μ(0, ρ) = 0`. -/
theorem ckBoundaryScalarEval_ckGegenbauer_odd (μ : ℝ) (p : ℕ) :
    ckBoundaryScalarEval n (ckGegenbauer μ (2 * p + 1)) = 0 := by
  rw [ckBoundaryScalarEval_ckGegenbauer]
  refine sum_eq_zero fun l _ => ?_
  rcases le_or_gt (2 * l) (2 * p + 1) with h | h
  · rw [zero_pow (by omega), mul_zero, zero_mul]
  · rw [gegenbauerCoeff_of_lt h, map_zero, zero_mul, zero_mul]

/-! ### Two facts about the CK extension -/

/-- A CK polynomial is determined by its `x₀`-derivative and its boundary value. -/
theorem eq_of_ckTimeDerivative_eq_of_ckBoundaryEval_eq {F G : CKPolynomial n}
    (h : ckTimeDerivative F = ckTimeDerivative G) (hb : ckBoundaryEval F = ckBoundaryEval G) :
    F = G := by
  refine ckTimeCoefficient_ext fun j => ?_
  rcases j with _ | j
  · rw [ckTimeCoefficient_zero_eq_ckBoundaryEval, ckTimeCoefficient_zero_eq_ckBoundaryEval, hb]
  · have hj := congrArg (ckTimeCoefficient j) h
    rw [ckTimeCoefficient_timeDerivative, ckTimeCoefficient_timeDerivative] at hj
    exact smul_right_injective _ (by positivity : (j + 1 : ℝ) ≠ 0) hj

/-- **`∂₀ CK(f) = −CK(D f)`**: the `x₀`-derivative of a CK extension is the CK extension of
`−D f`. -/
theorem ckTimeDerivative_ckExtension (f : CliffordPolynomial n) :
    ckTimeDerivative (ckExtension f) = -ckExtension (polynomialDirac f) := by
  have hF := ckDirac_ckExtension f
  have hmono : ckDirac (ckTimeDerivative (ckExtension f)) = 0 := by
    rw [ckDirac, ← ckTimeDerivative_ckSpatialDirac, ← map_add]
    change ckTimeDerivative (ckDirac (ckExtension f)) = 0
    rw [hF, map_zero]
  have hdt : ckTimeDerivative (ckExtension f) = -ckSpatialDirac (ckExtension f) :=
    eq_neg_of_add_eq_zero_left hF
  have hb : ckBoundaryEval (ckTimeDerivative (ckExtension f)) = -polynomialDirac f := by
    rw [hdt, map_neg, ← ckTimeCoefficient_zero_eq_ckBoundaryEval, ckTimeCoefficient_spatialDirac,
      ckTimeCoefficient_zero_eq_ckBoundaryEval, ckBoundaryEval_ckExtension]
  rw [ckExtension_unique _ _ hmono hb, ← neg_one_smul ℝ (polynomialDirac f),
    ckExtension_real_smul]
  exact neg_one_smul ℝ (ckExtension (polynomialDirac f))

/-! ### Boundary evaluation against `ρ^p` -/

/-- `|x|^{2p} (a ⊗ q) = a ⊗ ρ^p q`. -/
theorem polynomialRadiusPower_tmul (p : ℕ) (a : EuclideanCliffordAlgebra n)
    (q : MvPolynomial (Fin n) ℝ) :
    polynomialRadiusPower p (CliffordPolynomial.tmul a q) =
      CliffordPolynomial.tmul a (spatialRadiusSq n ^ p * q) := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [polynomialRadiusPower_succ, ih, polynomialRadiusSquared_tmul]
      congr 1
      simp only [spatialRadiusSq, scalarRadiusSquared]; ring

/-- If the scalar factor is `c ρ^p` at `x₀ = 0`, boundary evaluation multiplies lifted data by
`c |x|^{2p}`. -/
theorem ckBoundaryEval_scalarPolynomialMul_boundaryLift_eq_radiusPower
    {q : MvPolynomial (Option (Fin n)) ℝ} {c : ℝ} {p : ℕ}
    (hq : ckBoundaryScalarEval n q = C c * spatialRadiusSq n ^ p) (f : CliffordPolynomial n) :
    ckBoundaryEval (ckScalarPolynomialMul q (ckBoundaryLift f)) =
      c • polynomialRadiusPower p f := by
  induction f using TensorProduct.inductionOn with
  | tmul a r =>
      change ckBoundaryEval
          (ckScalarPolynomialMul q (ckBoundaryLift (CliffordPolynomial.tmul a r))) =
        c • polynomialRadiusPower p (CliffordPolynomial.tmul a r)
      rw [ckBoundaryLift_tmul, ckScalarPolynomialMul_tmul, ckBoundaryEval_tmul,
        ckBoundaryScalarEval_mul, hq, ckBoundaryScalarEval_rename_some, polynomialRadiusPower_tmul,
        mul_assoc, C_mul', CliffordPolynomial.tmul, CliffordPolynomial.tmul,
        TensorProduct.tmul_smul]
  | add f g hf hg =>
      simp only [map_add] at hf hg ⊢
      rw [hf, hg, polynomialRadiusPower_add, smul_add]

/-! ### The Gegenbauer form of `CK(x^s M)` -/

/-- `G_{s−1}^{μ+1}`, and `0` for `s = 0`. -/
def ckGegenbauerPred (μ : ℝ) : ℕ → MvPolynomial (Option (Fin n)) ℝ
  | 0 => 0
  | s + 1 => ckGegenbauer (μ + 1) s

/-- **The source's closed form** ([DSS92, III.2.2, Theorem 2.2.1, p. 312]):
`A_k^s (G_s^μ(x₀, R) M + (2μ/(s + 2μ)) G_{s−1}^{μ+1}(x₀, R) x M)` with `R = x₀² + |x|²`, i.e.
`A_k^s r^s (C_s^μ(x₀/r) + (2k + m − 1)/(s + 2k + m − 1) C_{s−1}^{μ+1}(x₀/r) x/r) P_k`. -/
def ckGegenbauerExtension (μ : ℝ) (s : ℕ) (M : CliffordPolynomial n) : CKPolynomial n :=
  ckScalarPolynomialMul (C (gegenbauerNorm μ s) * ckGegenbauer μ s) (ckBoundaryLift M) +
    ckScalarPolynomialMul (C (gegenbauerNorm μ s * (2 * μ / (s + 2 * μ))) * ckGegenbauerPred μ s)
      (ckBoundaryLift (polynomialPosition M))

/-- `∂₀ F_0 = 0`. -/
theorem ckTimeDerivative_ckGegenbauerExtension_zero (μ : ℝ) (M : CliffordPolynomial n) :
    ckTimeDerivative (ckGegenbauerExtension μ 0 M) = 0 := by
  simp [ckGegenbauerExtension, ckGegenbauerPred, ckTimeDerivative_scalarPolynomialMul_boundaryLift,
    ckScalarPolynomialMul_zero]

/-- **`∂₀ F_{s+1} = κ(s + 1) F_s`**. -/
theorem ckTimeDerivative_ckGegenbauerExtension_succ {μ : ℝ} (hμ : 0 < μ) (s : ℕ)
    (M : CliffordPolynomial n) :
    ckTimeDerivative (ckGegenbauerExtension μ (s + 1) M) =
      gegenbauerKappa μ (s + 1) • ckGegenbauerExtension μ s M := by
  have hN := gegenbauerNorm_succ hμ s
  have hs : (s : ℝ) + 2 * μ ≠ 0 := by positivity
  rw [ckGegenbauerExtension, ckGegenbauerExtension, map_add,
    ckTimeDerivative_scalarPolynomialMul_boundaryLift,
    ckTimeDerivative_scalarPolynomialMul_boundaryLift, pderiv_C_mul, pderiv_C_mul,
    pderiv_none_ckGegenbauer_succ, smul_add]
  congr 1
  · rw [← mul_assoc, ← map_mul, ckScalarPolynomialMul_C_mul, ckScalarPolynomialMul_C_mul, smul_smul]
    congr 1
  · rcases s with _ | s
    · simp [ckGegenbauerPred, ckScalarPolynomialMul_zero]
    · simp only [ckGegenbauerPred]
      rw [pderiv_none_ckGegenbauer_succ, ← mul_assoc, ← map_mul, ckScalarPolynomialMul_C_mul,
        ckScalarPolynomialMul_C_mul, smul_smul]
      congr 1
      have hs1 : ((s + 1 : ℕ) : ℝ) + 1 + 2 * μ ≠ 0 := by positivity
      push_cast at hN hs ⊢
      have hs2 : (s : ℝ) + 1 + 1 + 2 * μ ≠ 0 := by positivity
      rw [show (s : ℝ) + 2 * (μ + 1) = s + 1 + 1 + 2 * μ by ring]
      field_simp
      linear_combination hN

/-- **The boundary value of `F_s` is `x^s M`**, for `μ > 0`. -/
theorem ckBoundaryEval_ckGegenbauerExtension {μ : ℝ} (hμ : 0 < μ) (s : ℕ)
    (M : CliffordPolynomial n) :
    ckBoundaryEval (ckGegenbauerExtension μ s M) = polynomialPositionPower s M := by
  have hpos : ∀ p, 0 < (ascPochhammer ℝ p).eval μ := fun p => ascPochhammer_pos p μ hμ
  have hpos1 : ∀ p, 0 < (ascPochhammer ℝ p).eval (μ + 1) :=
    fun p => ascPochhammer_pos p (μ + 1) (by linarith)
  rw [ckGegenbauerExtension, map_add]
  rcases Nat.even_or_odd s with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [show p + p = 2 * p by ring]
    have hA : ckBoundaryScalarEval n (C (gegenbauerNorm μ (2 * p)) * ckGegenbauer μ (2 * p)) =
        C ((-1) ^ p) * spatialRadiusSq n ^ p := by
      rw [ckBoundaryScalarEval_mul, ckBoundaryScalarEval_ckGegenbauer_even]
      have hC : ckBoundaryScalarEval n (C (gegenbauerNorm μ (2 * p))) =
          C (gegenbauerNorm μ (2 * p)) := by
        change aeval _ _ = _; simp
      rw [hC, ← mul_assoc, ← map_mul]
      congr 2
      have heven : Even (2 * p) := even_two_mul p
      simp only [gegenbauerNorm, heven, ↓reduceIte, Nat.mul_div_cancel_left p two_pos]
      have := hpos p
      field_simp
    have hB : ckBoundaryScalarEval n
        (C (gegenbauerNorm μ (2 * p) * (2 * μ / ((2 * p : ℕ) + 2 * μ))) *
          ckGegenbauerPred μ (2 * p)) = 0 := by
      rcases p with _ | p
      · simp [ckGegenbauerPred]
      · rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring]
        simp only [ckGegenbauerPred]
        rw [ckBoundaryScalarEval_mul, ckBoundaryScalarEval_ckGegenbauer_odd, mul_zero]
    rw [ckBoundaryEval_scalarPolynomialMul_boundaryLift_eq_radiusPower hA,
      ckBoundaryEval_scalarPolynomialMul_boundaryLift_eq_zero _ hB, add_zero,
      polynomialRadiusPower_eq_sign_polynomialPositionPower, smul_smul, ← mul_pow]
    norm_num
  · have hA : ckBoundaryScalarEval n
        (C (gegenbauerNorm μ (2 * p + 1)) * ckGegenbauer μ (2 * p + 1)) = 0 := by
      rw [ckBoundaryScalarEval_mul, ckBoundaryScalarEval_ckGegenbauer_odd, mul_zero]
    have hB : ckBoundaryScalarEval n
        (C (gegenbauerNorm μ (2 * p + 1) * (2 * μ / ((2 * p + 1 : ℕ) + 2 * μ))) *
          ckGegenbauerPred μ (2 * p + 1)) = C ((-1) ^ p) * spatialRadiusSq n ^ p := by
      simp only [ckGegenbauerPred]
      rw [ckBoundaryScalarEval_mul, ckBoundaryScalarEval_ckGegenbauer_even]
      have hC : ∀ c : ℝ, ckBoundaryScalarEval n (C c) = C c := fun c => by
        change aeval _ _ = _; simp
      rw [hC, ← mul_assoc, ← map_mul]
      congr 2
      have hodd : ¬ Even (2 * p + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one p)
      have h2 : (2 * p + 1) / 2 = p := by omega
      simp only [gegenbauerNorm, hodd, ↓reduceIte, h2]
      have := hpos1 p
      have : (0 : ℝ) < (2 * p + 1 : ℕ) + 2 * μ := by positivity
      push_cast at this ⊢
      field_simp
    rw [ckBoundaryEval_scalarPolynomialMul_boundaryLift_eq_zero _ hA,
      ckBoundaryEval_scalarPolynomialMul_boundaryLift_eq_radiusPower hB, zero_add,
      polynomialRadiusPower_polynomialPosition, smul_smul, ← mul_pow]
    norm_num

/-- With `μ = (n − 1)/2 + k`, `κ` is `positionPowerDiracConstant`. -/
theorem gegenbauerKappa_eq_positionPowerDiracConstant (k t : ℕ) :
    gegenbauerKappa (((n : ℝ) - 1) / 2 + k) t = positionPowerDiracConstant n k t := by
  simp only [gegenbauerKappa, positionPowerDiracConstant]
  split_ifs <;> ring

/-- **[DSS92, III.2.2, Theorem 2.2.1, p. 312], in the source's Gegenbauer form**: for `M`
homogeneous monogenic of degree `k` on `ℝⁿ`, with `μ = (n − 1)/2 + k > 0`,
`CK(x^s M) = A_k^s (G_s^μ M + (2μ/(s + 2μ)) G_{s−1}^{μ+1} x M)`.  The hypothesis `n + 2k ≥ 2`
excludes `k = 0` with `n ≤ 1`, where `μ ≤ 0` and the Gegenbauer normalization degenerates. -/
theorem ckExtension_polynomialPositionPower_eq_ckGegenbauerExtension {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic M) (hnk : 2 ≤ n + 2 * k) (s : ℕ) :
    ckExtension (polynomialPositionPower s M) =
      ckGegenbauerExtension (((n : ℝ) - 1) / 2 + k) s M := by
  have hμ : 0 < ((n : ℝ) - 1) / 2 + k := by
    have : (2 : ℝ) ≤ n + 2 * k := by exact_mod_cast hnk
    linarith
  induction s with
  | zero =>
      refine eq_of_ckTimeDerivative_eq_of_ckBoundaryEval_eq ?_ ?_
      · rw [ckTimeDerivative_ckExtension, ckTimeDerivative_ckGegenbauerExtension_zero,
          polynomialPositionPower_zero, show polynomialDirac M = 0 from hmono, ckExtension_zero,
          neg_zero]
      · rw [ckBoundaryEval_ckExtension, ckBoundaryEval_ckGegenbauerExtension hμ]
  | succ s ih =>
      refine eq_of_ckTimeDerivative_eq_of_ckBoundaryEval_eq ?_ ?_
      · rw [ckTimeDerivative_ckExtension, ckTimeDerivative_ckGegenbauerExtension_succ hμ, ← ih,
          polynomialDirac_polynomialPositionPower_succ hM hmono,
          ← ckExtensionRealLinearMap_apply, map_neg, map_smul, ckExtensionRealLinearMap_apply,
          neg_neg, gegenbauerKappa_eq_positionPowerDiracConstant]
      · rw [ckBoundaryEval_ckExtension, ckBoundaryEval_ckGegenbauerExtension hμ]

/-- **`G_s^μ` is the homogenization of `C_s^μ`**: at a point with `r² = x₀² + |x|² > 0`,
`G_s^μ(x₀, r²) = r^s C_s^μ(x₀/r)`. -/
theorem eval_ckGegenbauer (μ : ℝ) (s : ℕ) (y : Option (Fin n) → ℝ) {r : ℝ} (hr : 0 < r)
    (hR : ∑ v, y v ^ 2 = r ^ 2) :
    MvPolynomial.eval y (ckGegenbauer μ s) = r ^ s * (gegenbauer μ s).eval (y none / r) := by
  rw [ckGegenbauer, gegenbauer, Polynomial.eval_finsetSum, mul_sum, map_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [map_mul, map_pow, eval_C, eval_X, ckRadiusSq, map_sum, hR, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rcases le_or_gt (2 * l) s with h | h
  · obtain ⟨a, rfl⟩ : ∃ a, s = 2 * l + a := ⟨s - 2 * l, by omega⟩
    rw [show 2 * l + a - 2 * l = a by omega, div_pow]
    field_simp
    ring
  · simp [gegenbauerCoeff_of_lt h]

end CliffordAnalysis
