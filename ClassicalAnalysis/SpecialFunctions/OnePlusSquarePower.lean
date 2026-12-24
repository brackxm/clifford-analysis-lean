/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.InverseCoordinateExamples
public import ClassicalAnalysis.Gegenbauer.Rodrigues
public import ClassicalAnalysis.SpecialFunctions.JacobiPolynomial

/-!
# The derivatives of `(1 + z²)^β`, and the parts of a holomorphic function

[DBPS14, pp. 6, 9–10], Clifford-free.

* `onePlusSqDerivPoly β n` — the polynomials `Q_n^{(β)}` of [DBPS14, p. 10]:
  `Q_0 = 1`, `Q_{n+1} = 2(β − n) z Q_n + (1 + z²) Q_n'`, real coefficients;
  `iteratedDeriv_one_add_sq_cpow` — `∂_zⁿ (1 + z²)^β = (1 + z²)^{β−n} Q_n^{(β)}(z)` wherever
  `1 + z²` lies in the slit plane (the principal branch);
* `one_add_conj_sq_cpow`, `aeval_conj` — the symmetry under `z ↦ z̄`;
* `onePlusSqDerivPoly_eq_gegenbauer` — **Remark 2**, exactly:
  `(2β − 2n + 1)_n Q_n^{(β)}(z) = (−2)ⁿ n! (β − n + 1)_n iⁿ C_n^{(β−n+1/2)}(iz)`, through
  `Q_n^{(β)}(z) = iⁿ R_n^β(iz)` with the Rodrigues polynomials of `Gegenbauer/Rodrigues.lean`;
  `onePlusSqDerivPoly_eq_smul_gegenbauer` divides it out when `(2β − 2n + 1)_n ≠ 0`, and
  `onePlusSqDerivPoly_ne_printed` shows that "up to a multiplicative constant" fails as printed
  when that symbol vanishes: `Q_2^{(3/2)} = 3(2z² + 1)`, while `C_2^{(0)} = 0`;
* `coordDeriv_one_iterate_holPlaneRe_eq`, `coordDeriv_one_iterate_holPlaneIm_eq` — p. 10:
  `∂_yⁿ u = (iⁿ/2)(∂_zⁿ h + (−1)ⁿ \overline{∂_zⁿ h})`,
  `∂_yⁿ v = −(i^{n+1}/2)(∂_zⁿ h + (−1)^{n+1} \overline{∂_zⁿ h})`;
* `ringChoose_add_mul` — the identity of the proof of Theorem 2, p. 9:
  `C(α + K, n + K) (n + K)!/n! = ∏_{j=1}^K (α + j) C(α, n)`;
* `holPlaneRe_pow`, `holPlaneIm_pow` — the parts of `zⁿ`, p. 6.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset Polynomial Complex
open scoped Nat

namespace ClassicalAnalysis

/-! ## The polynomials `Q_n^{(β)}` -/

/-- **The polynomials `Q_n^{(β)}`** of [DBPS14, p. 10]: `Q_0 = 1`,
`Q_{n+1} = 2(β − n) X Q_n + (1 + X²) Q_n'`; `∂_zⁿ (1 + z²)^β = (1 + z²)^{β−n} Q_n^{(β)}(z)`. -/
def onePlusSqDerivPoly (β : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => C (2 * (β - n)) * X * onePlusSqDerivPoly β n +
      (1 + X ^ 2) * derivative (onePlusSqDerivPoly β n)

@[simp]
theorem onePlusSqDerivPoly_zero (β : ℝ) : onePlusSqDerivPoly β 0 = 1 := rfl

/-- **[DBPS14, p. 10]**: `Q_{n+1}^{(β)} = 2(β − n) X Q_n^{(β)} + (1 + X²) ∂ Q_n^{(β)}`. -/
theorem onePlusSqDerivPoly_succ (β : ℝ) (n : ℕ) :
    onePlusSqDerivPoly β (n + 1) = C (2 * (β - n)) * X * onePlusSqDerivPoly β n +
      (1 + X ^ 2) * derivative (onePlusSqDerivPoly β n) := rfl

/-- The open set `{z : 1 + z² ∈ ℂ ∖ (−∞, 0]}` where `(1 + z²)^β` is holomorphic. -/
theorem isOpen_one_add_sq_mem_slitPlane : IsOpen {z : ℂ | 1 + z ^ 2 ∈ slitPlane} :=
  isOpen_slitPlane.preimage (by fun_prop)

/-- `(1 + z²)^β` is holomorphic where `1 + z²` lies in the slit plane. -/
theorem differentiableOn_one_add_sq_cpow (β : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => (1 + z ^ 2) ^ β) {z | 1 + z ^ 2 ∈ slitPlane} :=
  fun z hz => (((hasDerivAt_pow 2 z).const_add 1).cpow_const (c := β) hz).differentiableAt.differentiableWithinAt

/-- **[DBPS14, p. 10]**: `∂_zⁿ (1 + z²)^β = (1 + z²)^{β−n} Q_n^{(β)}(z)`, `1 + z²` in the slit
plane. -/
theorem iteratedDeriv_one_add_sq_cpow (β : ℝ) (n : ℕ) {z : ℂ} (hz : 1 + z ^ 2 ∈ slitPlane) :
    iteratedDeriv n (fun w : ℂ => (1 + w ^ 2) ^ (β : ℂ)) z =
      (1 + z ^ 2) ^ ((β : ℂ) - n) * aeval z (onePlusSqDerivPoly β n) := by
  suffices h : EqOn (iteratedDeriv n (fun w : ℂ => (1 + w ^ 2) ^ (β : ℂ)))
      (fun z => (1 + z ^ 2) ^ ((β : ℂ) - n) * aeval z (onePlusSqDerivPoly β n))
      {z | 1 + z ^ 2 ∈ slitPlane} from h hz
  induction n with
  | zero => intro z _; simp
  | succ n ih =>
    intro z hz
    have hz : 1 + z ^ 2 ∈ slitPlane := hz
    have h0 : 1 + z ^ 2 ≠ 0 := slitPlane_ne_zero hz
    have h1 := (((hasDerivAt_pow 2 z).const_add 1).cpow_const (c := (β : ℂ) - n) hz).mul
      ((onePlusSqDerivPoly β n).hasDerivAt_aeval z)
    replace h1 : HasDerivAt (fun x => (1 + x ^ 2) ^ ((β : ℂ) - n) * aeval x (onePlusSqDerivPoly β n))
      _ z := h1
    rw [iteratedDeriv_succ, (eventuallyEq_of_mem (isOpen_one_add_sq_mem_slitPlane.mem_nhds hz)
      ih).deriv_eq, h1.deriv, onePlusSqDerivPoly_succ]
    have hc : (1 + z ^ 2) ^ ((β : ℂ) - n) = (1 + z ^ 2) ^ ((β : ℂ) - ↑(n + 1)) * (1 + z ^ 2) := by
      rw [show (β : ℂ) - n = ((β : ℂ) - ↑(n + 1)) + 1 by push_cast; ring, cpow_add _ _ h0, cpow_one]
    rw [hc]
    simp only [map_add, map_mul, aeval_C, aeval_X, map_pow, map_one, Complex.coe_algebraMap]
    push_cast
    ring_nf

/-! ## Conjugation -/

/-- `(1 + z̄²)^c = \overline{(1 + z²)^c}` for real `c`, `1 + z²` in the slit plane. -/
theorem one_add_conj_sq_cpow (c : ℝ) {z : ℂ} (hz : 1 + z ^ 2 ∈ slitPlane) :
    (1 + (starRingEnd ℂ z) ^ 2) ^ (c : ℂ) = starRingEnd ℂ ((1 + z ^ 2) ^ (c : ℂ)) := by
  have h := cpow_conj (1 + z ^ 2) (c : ℂ) (slitPlane_arg_ne_pi hz)
  rw [conj_ofReal] at h
  rw [h, conj_conj]
  simp [map_add, map_pow]

/-- A real polynomial commutes with conjugation: `Q(z̄) = \overline{Q(z)}`. -/
theorem aeval_conj (Q : ℝ[X]) (z : ℂ) :
    aeval (starRingEnd ℂ z) Q = starRingEnd ℂ (aeval z Q) := by
  have h := aeval_algHom_apply Complex.conjAe z Q
  simpa [Complex.conjAe_coe] using h

/-! ## Remark 2: the Gegenbauer polynomials -/

private theorem map_onePlusSqDerivPoly (β : ℝ) (n : ℕ) :
    (onePlusSqDerivPoly β n).map (algebraMap ℝ ℂ) =
      C (I ^ n) * (rodriguesPolynomial (β : ℂ) n).comp (C I * X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hI : (C I : ℂ[X]) * C I = -1 := by rw [← C_mul, I_mul_I, C_neg, C_1]
    rw [onePlusSqDerivPoly_succ, rodriguesPolynomial_succ, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map, ih]
    simp only [Polynomial.map_C, Polynomial.map_X, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_one, derivative_mul, derivative_C, derivative_comp, derivative_X, zero_mul,
      zero_add, mul_one, sub_comp, mul_comp, one_comp, pow_comp, X_comp, C_comp, Complex.coe_algebraMap,
      Complex.ofReal_mul]
    set A := (derivative (rodriguesPolynomial (β : ℂ) n)).comp (C I * X)
    set B := (rodriguesPolynomial (β : ℂ) n).comp (C I * X)
    simp only [map_mul, map_sub, map_pow, map_ofNat] at *
    push_cast
    simp only [map_sub, map_ofNat]
    linear_combination (C I ^ n * C I * X ^ 2 * A + 2 * (C (β : ℂ) - C (n : ℂ)) * X * C I ^ n * B) * hI

/-- `Q_n^{(β)}(z) = iⁿ R_n^β(iz)`. -/
private theorem aeval_onePlusSqDerivPoly (β : ℝ) (n : ℕ) (z : ℂ) :
    aeval z (onePlusSqDerivPoly β n) = I ^ n * aeval (I * z) (rodriguesPolynomial β n) := by
  rw [aeval_def, eval₂_eq_eval_map, map_onePlusSqDerivPoly, aeval_def, eval₂_eq_eval_map,
    map_rodriguesPolynomial]
  simp

/-- **[DBPS14, Remark 2], p. 10**, exactly: `(2β − 2n + 1)_n Q_n^{(β)}(z)
= (−2)ⁿ n! (β − n + 1)_n iⁿ C_n^{(β−n+1/2)}(iz)`. -/
theorem onePlusSqDerivPoly_eq_gegenbauer (β : ℝ) (n : ℕ) (z : ℂ) :
    (((ascPochhammer ℝ n).eval (2 * β - 2 * n + 1) : ℝ) : ℂ) * aeval z (onePlusSqDerivPoly β n) =
      (((-2) ^ n * n.factorial * (ascPochhammer ℝ n).eval (β - n + 1) : ℝ) : ℂ) * I ^ n *
        aeval (I * z) (gegenbauerPolynomial (β - n + 1 / 2) n) := by
  have h := congrArg (aeval (I * z)) (rodriguesPolynomial_gegenbauer (β - n + 1 / 2) n)
  rw [show (n : ℝ) + (β - n + 1 / 2) - 1 / 2 = β by ring, show 2 * (β - n + 1 / 2) =
    2 * β - 2 * n + 1 by ring, show β - n + 1 / 2 + 1 / 2 = β - n + 1 by ring] at h
  simp only [map_mul, aeval_C, Complex.coe_algebraMap] at h
  rw [aeval_onePlusSqDerivPoly, ← mul_assoc, mul_comm _ (I ^ n), mul_assoc, h]
  push_cast
  ring

/-- **[DBPS14, Remark 2]**: when `(2β − 2n + 1)_n ≠ 0`, `Q_n^{(β)}(z)` is the constant
`(−2)ⁿ n! (β − n + 1)_n/(2β − 2n + 1)_n` times `iⁿ C_n^{(β−n+1/2)}(iz)`. -/
theorem onePlusSqDerivPoly_eq_smul_gegenbauer {β : ℝ} {n : ℕ}
    (h : (ascPochhammer ℝ n).eval (2 * β - 2 * n + 1) ≠ 0) (z : ℂ) :
    aeval z (onePlusSqDerivPoly β n) =
      (((-2) ^ n * n.factorial * (ascPochhammer ℝ n).eval (β - n + 1) /
        (ascPochhammer ℝ n).eval (2 * β - 2 * n + 1) : ℝ) : ℂ) * I ^ n *
          aeval (I * z) (gegenbauerPolynomial (β - n + 1 / 2) n) := by
  have e := onePlusSqDerivPoly_eq_gegenbauer β n z
  have h' : (((ascPochhammer ℝ n).eval (2 * β - 2 * n + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
  have h'' : (((ascPochhammer ℝ n).eval (2 * (β - n) + 1) : ℝ) : ℂ) ≠ 0 := by
    rw [show 2 * (β - n) + 1 = 2 * β - 2 * n + 1 by ring]; exact h'
  rw [← mul_right_inj' h', e, ofReal_div]
  field_simp

/-- **[DBPS14, Remark 2] as printed fails** when `(2β − 2n + 1)_n = 0`: for `β = 3/2`, `n = 2`,
`Q_2^{(3/2)}(z) = 3(2z² + 1)` is not a multiple of `i² C_2^{(0)}(iz)`, since `C_2^{(0)} = 0`. -/
theorem onePlusSqDerivPoly_ne_printed :
    ¬ ∃ c : ℂ, ∀ z : ℂ, aeval z (onePlusSqDerivPoly (3 / 2) 2) =
      c * I ^ 2 * aeval (I * z) (gegenbauerPolynomial (3 / 2 - 2 + 1 / 2) 2) := by
  rintro ⟨c, hc⟩
  have h := hc 0
  rw [show (3 / 2 - 2 + 1 / 2 : ℝ) = 0 by norm_num] at h
  simp [onePlusSqDerivPoly, gegenbauerPolynomial_add_two] at h

/-! ## The parts of a holomorphic function, p. 10 -/

variable {Ξ : Set ℂ} {f : ℂ → ℂ}

/-- **[DBPS14, p. 10]**: for `h = u + iv` holomorphic on an open `Ξ`,
`∂_yⁿ u = (iⁿ/2)(∂_zⁿ h + (−1)ⁿ \overline{∂_zⁿ h})`. -/
theorem coordDeriv_one_iterate_holPlaneRe_eq (hΞ : IsOpen Ξ) (hf : DifferentiableOn ℂ f Ξ)
    (n : ℕ) {t : Fin 2 → ℝ} (ht : t ∈ planeToC ⁻¹' Ξ) :
    (((coordDeriv 1)^[n] (holPlaneRe f) t : ℝ) : ℂ) =
      I ^ n / 2 * (iteratedDeriv n f (planeToC t) +
        (-1) ^ n * starRingEnd ℂ (iteratedDeriv n f (planeToC t))) := by
  rw [coordDeriv_one_iterate_holPlaneRe hΞ hf n ht, holPlaneRe, re_eq_add_conj, map_mul, map_pow,
    conj_I, neg_pow]
  ring

/-- **[DBPS14, p. 10]**: for `h = u + iv` holomorphic on an open `Ξ`,
`∂_yⁿ v = −(i^{n+1}/2)(∂_zⁿ h + (−1)^{n+1} \overline{∂_zⁿ h})`. -/
theorem coordDeriv_one_iterate_holPlaneIm_eq (hΞ : IsOpen Ξ) (hf : DifferentiableOn ℂ f Ξ)
    (n : ℕ) {t : Fin 2 → ℝ} (ht : t ∈ planeToC ⁻¹' Ξ) :
    (((coordDeriv 1)^[n] (holPlaneIm f) t : ℝ) : ℂ) =
      -(I ^ (n + 1)) / 2 * (iteratedDeriv n f (planeToC t) +
        (-1) ^ (n + 1) * starRingEnd ℂ (iteratedDeriv n f (planeToC t))) := by
  rw [coordDeriv_one_iterate_holPlaneIm hΞ hf n ht, holPlaneIm, im_eq_sub_conj, map_mul, map_pow,
    conj_I, neg_pow, div_eq_iff (mul_ne_zero two_ne_zero I_ne_zero)]
  ring_nf
  rw [I_sq]
  ring

/-! ## The binomial identity of the proof of Theorem 2, p. 9 -/

private theorem descPochhammer_add_eval (α : ℝ) (n : ℕ) : ∀ K : ℕ,
    (descPochhammer ℝ (n + K)).eval (α + K) =
      (∏ j ∈ Finset.Icc 1 K, (α + j)) * (descPochhammer ℝ n).eval α
  | 0 => by simp
  | K + 1 => by
    rw [← add_assoc, descPochhammer_succ_left]
    simp only [eval_mul, eval_comp, eval_sub, eval_X, eval_one]
    rw [show α + ((K + 1 : ℕ) : ℝ) - 1 = α + K by push_cast; ring,
      descPochhammer_add_eval α n K, Finset.prod_Icc_succ_top (by omega)]
    push_cast
    ring

/-- **[DBPS14, p. 9]**: `C(α + K, n + K) (n + K)!/n! = ∏_{j=1}^K (α + j) C(α, n)`. -/
theorem ringChoose_add_mul (α : ℝ) (K n : ℕ) :
    Ring.choose (α + K) (n + K) * ((n + K)! : ℝ) / (n ! : ℝ) =
      (∏ j ∈ Finset.Icc 1 K, (α + j)) * Ring.choose α n := by
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  rw [ringChoose_mul_factorial, descPochhammer_add_eval, div_eq_iff hn, mul_assoc,
    ringChoose_mul_factorial]

/-! ## The parts of `zⁿ`, p. 6 -/

private theorem sum_range_even_add_odd (f : ℕ → ℝ) : ∀ N : ℕ,
    ∑ k ∈ range N, f k = ∑ j ∈ range ((N + 1) / 2), f (2 * j) + ∑ j ∈ range (N / 2), f (2 * j + 1)
  | 0 => by simp
  | N + 1 => by
    rw [sum_range_succ, sum_range_even_add_odd f N]
    rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
    · have h1 : (2 * m + 1) / 2 = m := by omega
      have h2 : 2 * m / 2 = m := by omega
      have h3 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      simp only [h1, h2, h3, sum_range_succ]
      ring
    · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      have h3 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
      simp only [h1, h2, h3, sum_range_succ]
      ring

private theorem neg_one_pow_eq_ofReal (j : ℕ) : (-1 : ℂ) ^ j = (((-1 : ℝ) ^ j : ℝ) : ℂ) := by
  push_cast; ring

private theorem I_pow_two_mul_re (j : ℕ) : (I ^ (2 * j)).re = (-1) ^ j := by
  rw [pow_mul, I_sq, neg_one_pow_eq_ofReal, ofReal_re]

private theorem I_pow_two_mul_im (j : ℕ) : (I ^ (2 * j)).im = 0 := by
  rw [pow_mul, I_sq, neg_one_pow_eq_ofReal, ofReal_im]

private theorem I_pow_two_mul_add_one_re (j : ℕ) : (I ^ (2 * j + 1)).re = 0 := by
  rw [pow_succ, pow_mul, I_sq, neg_one_pow_eq_ofReal, re_ofReal_mul, I_re, mul_zero]

private theorem I_pow_two_mul_add_one_im (j : ℕ) : (I ^ (2 * j + 1)).im = (-1) ^ j := by
  rw [pow_succ, pow_mul, I_sq, neg_one_pow_eq_ofReal, im_ofReal_mul, I_im, mul_one]

private theorem planeToC_pow (n : ℕ) (s : Fin 2 → ℝ) :
    planeToC s ^ n = ∑ k ∈ range (n + 1),
      ((s 1 ^ k * s 0 ^ (n - k) * (n.choose k : ℝ) : ℝ) : ℂ) * I ^ k := by
  rw [planeToC, add_comm, add_pow]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-- **[DBPS14, p. 6]**: `Re zⁿ = ∑_{j ≤ n/2} (−1)ʲ C(n, 2j) x^{n−2j} y^{2j}`. -/
theorem holPlaneRe_pow (n : ℕ) (s : Fin 2 → ℝ) :
    holPlaneRe (· ^ n) s = ∑ j ∈ range (n / 2 + 1),
      (-1) ^ j * (n.choose (2 * j) : ℝ) * s 0 ^ (n - 2 * j) * s 1 ^ (2 * j) := by
  simp only [holPlaneRe, planeToC_pow, re_sum, re_ofReal_mul]
  rw [sum_range_even_add_odd, show (n + 1 + 1) / 2 = n / 2 + 1 by omega]
  simp only [I_pow_two_mul_re, I_pow_two_mul_add_one_re, mul_zero, sum_const_zero, add_zero]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- **[DBPS14, p. 6]**: `Im zⁿ = ∑_{j ≤ (n−1)/2} (−1)ʲ C(n, 2j + 1) x^{n−(2j+1)} y^{2j+1}`. -/
theorem holPlaneIm_pow (n : ℕ) (s : Fin 2 → ℝ) :
    holPlaneIm (· ^ n) s = ∑ j ∈ range ((n + 1) / 2),
      (-1) ^ j * (n.choose (2 * j + 1) : ℝ) * s 0 ^ (n - (2 * j + 1)) * s 1 ^ (2 * j + 1) := by
  simp only [holPlaneIm, planeToC_pow, im_sum, im_ofReal_mul]
  rw [sum_range_even_add_odd]
  simp only [I_pow_two_mul_im, I_pow_two_mul_add_one_im, mul_zero, sum_const_zero, zero_add]
  refine sum_congr rfl fun j _ => ?_
  ring

end ClassicalAnalysis
