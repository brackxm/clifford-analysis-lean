/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.LaguerreOrthogonality

/-!
# The generalized Hermite polynomials

[BDeSS05, §4], after Dette (1996): the monic generalized Hermite polynomials `K_n^{(γ)}`
(`generalizedHermite`) are given by the recurrence

`K_{n+1}^{(γ)}(x) = x K_n^{(γ)}(x) − âₙ K_{n−1}^{(γ)}(x)`,  `K_{−1} = 0`, `K_0 = 1`,

with `âₙ = n/2` for even `n` and `(n + γ)/2` for odd `n` (`generalizedHermiteCoeff`). They are the
generalized Laguerre polynomials in `x²`,

`K_{2n}^{(γ)}(x) = (−1)ⁿ n! L_n^{(γ/2−1/2)}(x²)`,  `K_{2n+1}^{(γ)}(x) = (−1)ⁿ n! x L_n^{(γ/2+1/2)}(x²)`

(`generalizedHermite_two_mul`, `generalizedHermite_two_mul_add_one`), by induction from the
contiguous relations of `ClassicalAnalysis/SpecialFunctions/LaguerreOrthogonality.lean`, and for `γ > −1` they are
orthogonal on `ℝ` for `|x|^γ e^{−x²}` (`integral_generalizedHermite_mul_generalizedHermite`): an odd
product integrates to `0`, and an even one is, by `t = x²`,
`∫_ℝ |x|^γ e^{−x²} P(x²) dx = ∫₀^∞ t^{(γ−1)/2} e^{−t} P(t) dt`
(`integral_abs_rpow_mul_exp_neg_sq_mul_eval_comp`), a Laguerre integral.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset MeasureTheory Set

namespace ClassicalAnalysis

/-- `âₙ = n/2` for even `n`, `(n + γ)/2` for odd `n`. -/
def generalizedHermiteCoeff (γ : ℝ) (n : ℕ) : ℝ :=
  if Even n then (n : ℝ) / 2 else ((n : ℝ) + γ) / 2

/-- **The monic generalized Hermite polynomials** `K_n^{(γ)}` [BDeSS05, §4, (recK)]:
`K_0 = 1`, `K_1 = x`, `K_{n+2} = x K_{n+1} − â_{n+1} K_n`. -/
def generalizedHermite (γ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * generalizedHermite γ (n + 1) - C (generalizedHermiteCoeff γ (n + 1)) * generalizedHermite γ n

@[simp]
theorem generalizedHermite_zero (γ : ℝ) : generalizedHermite γ 0 = 1 := rfl

@[simp]
theorem generalizedHermite_one (γ : ℝ) : generalizedHermite γ 1 = X := rfl

theorem generalizedHermite_add_two (γ : ℝ) (n : ℕ) :
    generalizedHermite γ (n + 2) =
      X * generalizedHermite γ (n + 1) - C (generalizedHermiteCoeff γ (n + 1)) * generalizedHermite γ n :=
  rfl

/-- The Laguerre form, with `γ = 2a + 1`. -/
theorem generalizedHermite_eq_laguerre (a : ℝ) (n : ℕ) :
    generalizedHermite (2 * a + 1) (2 * n) =
        C ((-1) ^ n * (n.factorial : ℝ)) * (generalizedLaguerre a n).comp (X ^ 2) ∧
      generalizedHermite (2 * a + 1) (2 * n + 1) =
        C ((-1) ^ n * (n.factorial : ℝ)) * X * (generalizedLaguerre (a + 1) n).comp (X ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    have hB := congrArg (fun P : ℝ[X] => P.comp (X ^ 2)) (X_mul_generalizedLaguerre_add_one a n)
    have hA := congrArg (fun P : ℝ[X] => P.comp (X ^ 2)) (generalizedLaguerre_succ_sub a n)
    simp only [mul_comp, sub_comp, X_comp, C_comp, map_add, map_natCast, map_one, add_comp,
      natCast_comp, one_comp] at hB hA
    have c0 : generalizedHermiteCoeff (2 * a + 1) (2 * n + 1) = n + a + 1 := by
      rw [generalizedHermiteCoeff, ite_eq_right (Nat.not_even_two_mul_add_one n)]
      push_cast; ring
    have hev : Even (2 * n + 1 + 1) := ⟨n + 1, by ring⟩
    have c1 : generalizedHermiteCoeff (2 * a + 1) (2 * n + 1 + 1) = n + 1 := by
      rw [generalizedHermiteCoeff, ite_eq_left hev]
      push_cast; ring
    have e0 : generalizedHermite (2 * a + 1) (2 * (n + 1)) =
        C ((-1) ^ (n + 1) * ((n + 1).factorial : ℝ)) * (generalizedLaguerre a (n + 1)).comp (X ^ 2) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, generalizedHermite_add_two, c0, h1, h0]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_add, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      linear_combination ((-1) ^ n * (n.factorial : ℝ[X])) * hB
    refine ⟨e0, ?_⟩
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, generalizedHermite_add_two, c1,
      show 2 * n + 1 + 1 = 2 * (n + 1) by ring, e0, h1]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_add, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linear_combination (((-1) ^ n * (n.factorial : ℝ[X])) * ((n : ℝ[X]) + 1) * X) * hA

/-- **[BDeSS05, §4]**: `K_{2n}^{(γ)}(x) = (−1)ⁿ n! L_n^{(γ/2−1/2)}(x²)`. -/
theorem generalizedHermite_two_mul (γ : ℝ) (n : ℕ) :
    generalizedHermite γ (2 * n) =
      C ((-1) ^ n * (n.factorial : ℝ)) * (generalizedLaguerre (γ / 2 - 1 / 2) n).comp (X ^ 2) := by
  have h := (generalizedHermite_eq_laguerre (γ / 2 - 1 / 2) n).1
  rwa [show 2 * (γ / 2 - 1 / 2) + 1 = γ by ring] at h

/-- **[BDeSS05, §4]**: `K_{2n+1}^{(γ)}(x) = (−1)ⁿ n! x L_n^{(γ/2+1/2)}(x²)`. -/
theorem generalizedHermite_two_mul_add_one (γ : ℝ) (n : ℕ) :
    generalizedHermite γ (2 * n + 1) =
      C ((-1) ^ n * (n.factorial : ℝ)) * X * (generalizedLaguerre (γ / 2 + 1 / 2) n).comp (X ^ 2) := by
  have h := (generalizedHermite_eq_laguerre (γ / 2 - 1 / 2) n).2
  rwa [show 2 * (γ / 2 - 1 / 2) + 1 = γ by ring, show γ / 2 - 1 / 2 + 1 = γ / 2 + 1 / 2 by ring] at h

/-- `(∑ₖ cₖ xᵏ)(x²) = ∑ₖ cₖ x^{2k}`. -/
theorem generalizedLaguerre_comp_X_sq (α : ℝ) (n : ℕ) :
    (generalizedLaguerre α n).comp (X ^ 2) = ∑ k ∈ range (n + 1),
      C ((-1) ^ k * Ring.choose ((n : ℝ) + α) (n - k) / k.factorial) * X ^ (2 * k) := by
  rw [generalizedLaguerre_eq_sum_choose, Polynomial.sum_comp]
  exact sum_congr rfl fun k _ => by rw [mul_comp, C_comp, X_pow_comp, ← pow_mul]

/-! ### Orthogonality -/

/-- `∫_ℝ |x|^γ e^{−x²} P(x²) dx = ∫₀^∞ t^{(γ−1)/2} e^{−t} P(t) dt`, by `t = x²`. -/
theorem integral_abs_rpow_mul_exp_neg_sq_mul_eval_comp (γ : ℝ) (P : ℝ[X]) :
    ∫ x : ℝ, |x| ^ γ * Real.exp (-x ^ 2) * (P.comp (X ^ 2)).eval x =
      ∫ t in Ioi (0 : ℝ), t ^ ((γ - 1) / 2) * Real.exp (-t) * P.eval t := by
  have h1 : (fun x : ℝ => |x| ^ γ * Real.exp (-x ^ 2) * (P.comp (X ^ 2)).eval x) =
      fun x => (fun y : ℝ => y ^ γ * Real.exp (-y ^ 2) * P.eval (y ^ 2)) |x| := by
    funext x
    simp [eval_comp, sq_abs]
  rw [h1, integral_comp_abs (f := fun y : ℝ => y ^ γ * Real.exp (-y ^ 2) * P.eval (y ^ 2))]
  have h2 := integral_comp_rpow_Ioi (fun t : ℝ => t ^ ((γ - 1) / 2) * Real.exp (-t) * P.eval t)
    (p := 2) two_ne_zero
  rw [← h2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy : 0 < y := hy
  have hpow : ((y ^ 2 : ℝ)) ^ ((γ - 1) / 2) = y ^ (γ - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    congr 1
    push_cast
    ring
  have hγ' : y ^ γ = y * y ^ (γ - 1) := by
    conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
    rw [Real.rpow_add hy, Real.rpow_one]
  simp only [smul_eq_mul, abs_two, Real.rpow_two]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hpow, hγ']
  ring

/-- An odd integrand: `∫_ℝ |x|^γ e^{−x²} x P(x²) dx = 0`. -/
theorem integral_abs_rpow_mul_exp_neg_sq_mul_X_mul_comp (γ : ℝ) (P : ℝ[X]) :
    ∫ x : ℝ, |x| ^ γ * Real.exp (-x ^ 2) * (X * P.comp (X ^ 2)).eval x = 0 := by
  have h := integral_neg_eq_self
    (fun x : ℝ => |x| ^ γ * Real.exp (-x ^ 2) * (X * P.comp (X ^ 2)).eval x) volume
  simp only [eval_mul, eval_X, eval_comp, eval_pow, abs_neg, neg_sq, neg_mul, mul_neg,
    integral_neg] at h
  simp only [eval_mul, eval_X, eval_comp, eval_pow]
  linarith

/-- **The orthogonality of the generalized Hermite polynomials** [BDeSS05, §4], after Dette (1996): for
`γ > −1` and `s ≠ t`, `∫_ℝ |x|^γ e^{−x²} K_s^{(γ)}(x) K_t^{(γ)}(x) dx = 0`. -/
theorem integral_generalizedHermite_mul_generalizedHermite {γ : ℝ} (hγ : -1 < γ) {s t : ℕ}
    (hst : s ≠ t) :
    ∫ x : ℝ, |x| ^ γ * Real.exp (-x ^ 2) * (generalizedHermite γ s).eval x *
      (generalizedHermite γ t).eval x = 0 := by
  have ha : -1 < (γ - 1) / 2 := by linarith
  have ha' : -1 < γ / 2 + 1 / 2 := by linarith
  -- the even–even and odd–odd products are Laguerre integrals, the mixed ones are odd
  have even_even : ∀ i j : ℕ, i ≠ j → ∫ x : ℝ, |x| ^ γ * Real.exp (-x ^ 2) *
      (generalizedHermite γ (2 * i)).eval x * (generalizedHermite γ (2 * j)).eval x = 0 := by
    intro i j hij
    have hf : ∀ x : ℝ, |x| ^ γ * Real.exp (-x ^ 2) * (generalizedHermite γ (2 * i)).eval x *
        (generalizedHermite γ (2 * j)).eval x = ((-1) ^ i * i.factorial * ((-1) ^ j * j.factorial)) *
          (|x| ^ γ * Real.exp (-x ^ 2) * ((generalizedLaguerre (γ / 2 - 1 / 2) i *
            generalizedLaguerre (γ / 2 - 1 / 2) j).comp (X ^ 2)).eval x) := by
      intro x
      rw [generalizedHermite_two_mul, generalizedHermite_two_mul, mul_comp]
      simp only [eval_mul, eval_C]
      ring
    simp_rw [hf]
    rw [integral_const_mul, integral_abs_rpow_mul_exp_neg_sq_mul_eval_comp]
    have hl := integral_laguerre_mul_laguerre (α := γ / 2 - 1 / 2) (by linarith) i j
    rw [ite_eq_right hij] at hl
    rw [show (γ - 1) / 2 = γ / 2 - 1 / 2 by ring]
    simp only [eval_mul]
    rw [show (fun t : ℝ => t ^ (γ / 2 - 1 / 2) * Real.exp (-t) *
        ((generalizedLaguerre (γ / 2 - 1 / 2) i).eval t * (generalizedLaguerre (γ / 2 - 1 / 2) j).eval t)) =
        fun t => Real.exp (-t) * t ^ (γ / 2 - 1 / 2) * (generalizedLaguerre (γ / 2 - 1 / 2) i).eval t *
          (generalizedLaguerre (γ / 2 - 1 / 2) j).eval t from funext fun t => by ring, hl, mul_zero]
  have odd_odd : ∀ i j : ℕ, i ≠ j → ∫ x : ℝ, |x| ^ γ * Real.exp (-x ^ 2) *
      (generalizedHermite γ (2 * i + 1)).eval x * (generalizedHermite γ (2 * j + 1)).eval x = 0 := by
    intro i j hij
    have hf : ∀ x : ℝ, |x| ^ γ * Real.exp (-x ^ 2) * (generalizedHermite γ (2 * i + 1)).eval x *
        (generalizedHermite γ (2 * j + 1)).eval x = ((-1) ^ i * i.factorial * ((-1) ^ j * j.factorial)) *
          (|x| ^ γ * Real.exp (-x ^ 2) * ((X * generalizedLaguerre (γ / 2 + 1 / 2) i *
            generalizedLaguerre (γ / 2 + 1 / 2) j).comp (X ^ 2)).eval x) := by
      intro x
      rw [generalizedHermite_two_mul_add_one, generalizedHermite_two_mul_add_one, mul_comp, mul_comp]
      simp only [eval_mul, eval_C, eval_X, X_comp, eval_pow]
      ring
    simp_rw [hf]
    rw [integral_const_mul, integral_abs_rpow_mul_exp_neg_sq_mul_eval_comp]
    have hl := integral_laguerre_mul_laguerre ha' i j
    rw [ite_eq_right hij] at hl
    have hI : ∫ t in Ioi (0 : ℝ), t ^ ((γ - 1) / 2) * Real.exp (-t) *
        (X * generalizedLaguerre (γ / 2 + 1 / 2) i * generalizedLaguerre (γ / 2 + 1 / 2) j).eval t =
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (γ / 2 + 1 / 2) *
          (generalizedLaguerre (γ / 2 + 1 / 2) i).eval t *
            (generalizedLaguerre (γ / 2 + 1 / 2) j).eval t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht : (0 : ℝ) < t := ht
      simp only [eval_mul, eval_X]
      rw [show γ / 2 + 1 / 2 = (γ - 1) / 2 + 1 by ring, Real.rpow_add_one ht.ne']
      ring
    rw [hI, hl, mul_zero]
  have mixed : ∀ i j : ℕ, ∫ x : ℝ, |x| ^ γ * Real.exp (-x ^ 2) *
      (generalizedHermite γ (2 * i)).eval x * (generalizedHermite γ (2 * j + 1)).eval x = 0 := by
    intro i j
    have hf : ∀ x : ℝ, |x| ^ γ * Real.exp (-x ^ 2) * (generalizedHermite γ (2 * i)).eval x *
        (generalizedHermite γ (2 * j + 1)).eval x = ((-1) ^ i * i.factorial * ((-1) ^ j * j.factorial)) *
          (|x| ^ γ * Real.exp (-x ^ 2) * (X * (generalizedLaguerre (γ / 2 - 1 / 2) i *
            generalizedLaguerre (γ / 2 + 1 / 2) j).comp (X ^ 2)).eval x) := by
      intro x
      rw [generalizedHermite_two_mul, generalizedHermite_two_mul_add_one, mul_comp]
      simp only [eval_mul, eval_C, eval_X]
      ring
    simp_rw [hf]
    rw [integral_const_mul, integral_abs_rpow_mul_exp_neg_sq_mul_X_mul_comp, mul_zero]
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' s <;> obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' t
  · exact even_even i j (by omega)
  · exact mixed i j
  · rw [show (fun x : ℝ => |x| ^ γ * Real.exp (-x ^ 2) * (generalizedHermite γ (2 * i + 1)).eval x *
        (generalizedHermite γ (2 * j)).eval x) = fun x => |x| ^ γ * Real.exp (-x ^ 2) *
          (generalizedHermite γ (2 * j)).eval x * (generalizedHermite γ (2 * i + 1)).eval x from
        funext fun x => by ring]
    exact mixed j i
  · exact odd_odd i j (by omega)

end ClassicalAnalysis
