/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HalfSpace.PotentialClosedForms

/-!
# The downstream potentials through Gegenbauer polynomials

The polynomials `p_n` of [BDeBDeS14, §4.3] (`downPoly`,
`ClassicalAnalysis/HalfSpace/PotentialClosedForms.lean`), in which
`A_{−n−1} = c_m P_{n+1}(x₀, |x̲|²)/|x|^{m+2n+1}` and `B_{−n−1}⁽ʲ⁾ = c_m xⱼ Q_n(x₀, |x̲|²)/|x|^{m+2n+1}`,
are Gegenbauer polynomials of negative parameter at an imaginary point:

* `downPoly_comp_C_mul_X` — **homogeneity**: `P_k(t, u²) = u^k P̃_k(t/u)`, `P̃_k` the polynomial at
  `|x̲| = 1`, and likewise `Q_k` (`downPoly_eval_homogeneous`);
* `downPoly_X_eq_rodrigues`, `downPoly_C_neg_one_eq_rodrigues` — **Rodrigues' formulas**
  `P̃_k = −(1/(m − 1))(1 + w²)^{k+(m−1)/2}∂_w^k(1 + w²)^{−(m−1)/2}`,
  `Q̃_k = −(1 + w²)^{k+(m+1)/2}∂_w^k(1 + w²)^{−(m+1)/2}`, from the `k`-th derivative
  `iteratedDeriv_eval_mul_rpow`; `one_add_sq_mul_deriv_add` — the operator identity
  `(1 + w²)∂_w + 2(α + 1)w = (1 + w²)^{−α}∂_w(1 + w²)^{α+1}`;
* `map_downPoly_X_eq`, `map_downPoly_C_neg_one_eq` — **`P̃_k(w) = κ_k i^k C_k^{−k+1−m/2}(iw)`** and
  **`Q̃_k(w) = κ'_k i^k C_k^{−k−m/2}(iw)`**, by induction on `k` from the recurrence
  `(1 + w²)f′ − (1 − 2μ)w f` of `i^k C_k^μ(iw)` lowering `μ` by one
  (`gegenbauerPolynomial_sub_one_succ_I`), the constants by `downPolyConstA_step`,
  `downPolyConstB_step`; `downPoly_X_eq_gegenbauer_gammaRatio`,
  `downPoly_C_neg_one_eq_gegenbauer_gammaRatio` — the same with the paper's `Γ`-ratios read as
  limits; `not_downPoly_C_neg_one_zero_eq_one` — the printed `Q̃_0 = 1` refuted (`Q̃_0 = −1`);
* `chainKernelA_neg_eq_gegenbauer`, `chainKernelB_neg_eq_gegenbauer` — **`A_{−k}`, `B_{−k}⁽ʲ⁾` in
  Gegenbauer form**, the constants as Pochhammer symbols; the `Γ`-ratios of [BDeBDeS14] are their
  limits (`tendsto_Gamma_add_nat_div_Gamma`);
* `gegenbauerPolynomial_I_eq_hypergeometric` — `i^K C_K^λ(iw) = (−1)^K(2w)^K((λ)_K/K!)
  ₂F₁(−K/2, (1 − K)/2; 1 − K − λ; −1/w²)` for `1 − K − λ > 0` [DLMF, (18.5.10)]
  (`ClassicalAnalysis/SpecialFunctions/BinomialHypergeometric.lean`), hence
  `chainKernelA_neg_eq_hypergeometric`, `chainKernelB_neg_eq_hypergeometric` — **`A_{−k}`, `B_{−k}⁽ʲ⁾`
  as terminating `₂F₁`** of `−|x̲|²/x₀²`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Filter Topology

namespace ClassicalAnalysis

/-! ## Homogeneity -/

/-- **Homogeneity**: `p_n(r·)` for `|x̲|² = r²` is `r^{n+d}` times the polynomial at `|x̲| = 1`,
`p₀(r·) = r^d q₀`. -/
theorem downPoly_comp_C_mul_X {m : ℕ} (r : ℝ) {p₀ q₀ : ℝ[X]} {d : ℕ}
    (h₀ : p₀.comp (C r * X) = C (r ^ d) * q₀) (n : ℕ) :
    (downPoly m (r ^ 2) p₀ n).comp (C r * X) = C (r ^ (n + d)) * downPoly m 1 q₀ n := by
  induction n with
  | zero => simpa [downPoly] using h₀
  | succ n ih =>
    have hd : (derivative (downPoly m (r ^ 2) p₀ n)).comp (C r * X) * C r =
        C (r ^ (n + d)) * derivative (downPoly m 1 q₀ n) := by
      have := congrArg derivative ih
      rw [derivative_comp, derivative_C_mul, derivative_mul, derivative_C, derivative_X] at this
      simp only [zero_mul, zero_add, mul_one] at this
      rw [mul_comm]; exact this
    simp only [downPoly, sub_comp, mul_comp, add_comp, pow_comp, X_comp, C_comp]
    rw [ih]
    have e : (C r * X) ^ 2 + C (r ^ 2) = C r * (C r * (X ^ 2 + C 1)) := by
      rw [C_pow, mul_pow, C_1]; ring
    rw [e, show C r * (C r * (X ^ 2 + C 1)) * (derivative (downPoly m (r ^ 2) p₀ n)).comp
      (C r * X) = C r * (X ^ 2 + C 1) * ((derivative (downPoly m (r ^ 2) p₀ n)).comp (C r * X) *
        C r) by ring, hd, show n + 1 + d = (n + d) + 1 by ring, pow_succ r, C_mul]
    ring

/-- **Homogeneity, evaluated**: `P_{n+1}(t, u²) = u^{n+1}P̃_{n+1}(t/u)` and
`Q_n(t, u²) = u^n Q̃_n(t/u)`, `u ≠ 0`. -/
theorem downPoly_eval_homogeneous {m : ℕ} {u : ℝ} (hu : u ≠ 0) (n : ℕ) (t : ℝ) :
    (downPoly m (u ^ 2) X n).eval t = u ^ (n + 1) * (downPoly m 1 X n).eval (t / u) ∧
      (downPoly m (u ^ 2) (C (-1)) n).eval t = u ^ n * (downPoly m 1 (C (-1)) n).eval (t / u) := by
  constructor
  · have h := congrArg (eval (t / u)) (downPoly_comp_C_mul_X (m := m) u (p₀ := X) (q₀ := X)
      (d := 1) (by simp) n)
    simpa [eval_comp, mul_div_cancel₀ _ hu] using h
  · have h := congrArg (eval (t / u)) (downPoly_comp_C_mul_X (m := m) u (p₀ := C (-1))
      (q₀ := C (-1)) (d := 0) (by simp) n)
    simpa [eval_comp, mul_div_cancel₀ _ hu] using h

/-! ## Rodrigues' formulas -/

/-- `p_{n+1}` for `m` is `p_n` for `m + 2` started at `p₁`. -/
theorem downPoly_succ_eq (m : ℕ) (u : ℝ) (p₀ : ℝ[X]) (n : ℕ) :
    downPoly m u p₀ (n + 1) = downPoly (m + 2) u (downPoly m u p₀ 1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [downPoly, ih]
    conv_rhs => rw [downPoly]
    push_cast
    ring_nf

/-- `p_n` is linear in `p₀`. -/
theorem downPoly_C_mul (m : ℕ) (u c : ℝ) (p₀ : ℝ[X]) (n : ℕ) :
    downPoly m u (C c * p₀) n = C c * downPoly m u p₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [downPoly, ih, downPoly, derivative_C_mul]
    ring

/-! ## The intertwined relations of `P_k` and `Q_k` -/

/-- **[BDeBDeS14, §4.3]**, the first intertwined relation in Euler form, `P_{k+1} = p_k` with
`p₀ = X`, `Q_{k+1} = q_{k+1}` with `q₀ = −1`:
`u Q_{k+1} = (m + 2k + 1)u P_{k+1} − (X² + u)((k + 1)P_{k+1} − X P_{k+1}′)`. -/
theorem downPoly_intertwined_Q (m : ℕ) (u : ℝ) (k : ℕ) :
    C u * downPoly m u (C (-1)) (k + 1) =
      C ((m : ℝ) + 2 * k + 1) * C u * downPoly m u X k -
        (X ^ 2 + C u) * (C ((k : ℝ) + 1) * downPoly m u X k - X * derivative (downPoly m u X k)) := by
  induction k with
  | zero =>
    simp only [downPoly, derivative_C, mul_zero, zero_sub, derivative_X, CharP.cast_eq_zero]
    simp only [map_add, map_one, map_natCast, map_neg, map_zero]
    ring
  | succ k ih =>
    have key : C u * downPoly m u (C (-1)) (k + 1 + 1) =
        (X ^ 2 + C u) * derivative (C u * downPoly m u (C (-1)) (k + 1)) -
          C ((m : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) + 1) * X * (C u * downPoly m u (C (-1)) (k + 1)) := by
      rw [downPoly, derivative_C_mul]
      ring
    rw [key, ih]
    conv_rhs => rw [downPoly]
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_X_pow, derivative_C,
      derivative_X]
    simp only [map_add, map_mul, map_one, map_natCast, map_ofNat]
    push_cast
    ring

/-- **[BDeBDeS14, §4.3]**, the second intertwined relation in Euler form:
`P_{k+2} = (mX² − (2k + 1)u) Q_k + (X² + u)(k Q_k − X Q_k′)`. -/
theorem downPoly_intertwined_P (m : ℕ) (u : ℝ) (k : ℕ) :
    downPoly m u X (k + 1) =
      (C (m : ℝ) * X ^ 2 - C (2 * (k : ℝ) + 1) * C u) * downPoly m u (C (-1)) k +
        (X ^ 2 + C u) * (C (k : ℝ) * downPoly m u (C (-1)) k -
          X * derivative (downPoly m u (C (-1)) k)) := by
  induction k with
  | zero =>
    simp only [downPoly, derivative_X, derivative_C, mul_zero, CharP.cast_eq_zero, map_zero,
      zero_mul, sub_zero, mul_one]
    simp only [map_add, map_one, map_natCast, map_neg, map_zero]
    ring
  | succ k ih =>
    rw [downPoly, ih]
    conv_rhs => rw [downPoly]
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_X_pow, derivative_C,
      derivative_X]
    simp only [map_add, map_mul, map_one, map_natCast, map_ofNat, map_neg]
    push_cast
    ring

/-- **[BDeBDeS14, §4.3], the intertwined relations**, evaluated, `k ≥ 1`, `u = |x̲|² ≠ 0`:
`Q_k = (m + 2k − 1)P_k + ((t² + u)/u)(−(kP_k − tP_k′))` and
`P_{k+1} = (mt² − (2k − 1)u)Q_{k−1} − (t² + u)(−((k − 1)Q_{k−1} − tQ_{k−1}′))`, the paper's
`x̲∂P_k` and `∂Q_{k−1}x̲` being `−2u∂_uP_k = −(kP_k − tP_k′)` and `−((k − 1)Q_{k−1} − tQ_{k−1}′)` by
homogeneity. -/
theorem downPoly_intertwined_eval (m : ℕ) {u : ℝ} (hu : u ≠ 0) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    (downPoly m u (C (-1)) k).eval t =
        ((m : ℝ) + 2 * k - 1) * (downPoly m u X (k - 1)).eval t +
          (t ^ 2 + u) / u * -((k : ℝ) * (downPoly m u X (k - 1)).eval t -
            t * (derivative (downPoly m u X (k - 1))).eval t) ∧
    (downPoly m u X k).eval t =
        ((m : ℝ) * t ^ 2 - (2 * k - 1) * u) * (downPoly m u (C (-1)) (k - 1)).eval t -
          (t ^ 2 + u) * -(((k : ℝ) - 1) * (downPoly m u (C (-1)) (k - 1)).eval t -
            t * (derivative (downPoly m u (C (-1)) (k - 1))).eval t) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  constructor
  · have h := congrArg (eval t) (downPoly_intertwined_Q m u j)
    simp only [eval_mul, eval_C, eval_sub, eval_add, eval_pow, eval_X] at h
    field_simp
    push_cast
    linear_combination h
  · have h := congrArg (eval t) (downPoly_intertwined_P m u j)
    simp only [eval_mul, eval_C, eval_sub, eval_add, eval_pow, eval_X] at h
    rw [h]
    push_cast
    ring

/-- **The `k`-th derivative of `p₀(w)(1 + w²)^{−(m+1)/2}`** is
`p_k(w)(1 + w²)^{−(m+2k+1)/2}`, `p_k = downPoly m 1 p₀ k`. -/
theorem iteratedDeriv_eval_mul_rpow (m : ℕ) (p₀ : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (fun w : ℝ => p₀.eval w * (w ^ 2 + 1) ^ (-((m : ℝ) + 1) / 2)) =
      fun w => (downPoly m 1 p₀ k).eval w * (w ^ 2 + 1) ^ (-((m : ℝ) + 2 * k + 1) / 2) := by
  induction k with
  | zero => simp [downPoly]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext w
    rw [(hasDerivAt_eval_mul_rpow (downPoly m 1 p₀ k) ((m : ℝ) + 2 * k + 1)
      (by positivity : (0 : ℝ) < w ^ 2 + 1)).deriv, downPoly]
    congr 1
    push_cast
    ring_nf

/-- **Rodrigues' form of `P̃_k`** [BDeBDeS14, §4.3]: `P̃_k(w)
= −(1/(m − 1))(1 + w²)^{k+(m−1)/2}∂_w^k(1 + w²)^{−(m−1)/2}`, `k ≥ 1`, `P̃_k` the polynomial
`p_{k−1}` (`p₀ = X`) at `|x̲| = 1`. -/
theorem downPoly_X_eq_rodrigues {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) (w : ℝ) :
    (downPoly m 1 X (k - 1)).eval w = -(1 / ((m : ℝ) - 1)) * (1 + w ^ 2) ^ ((k : ℝ) + ((m : ℝ) - 1) / 2) *
      iteratedDeriv k (fun w : ℝ => (1 + w ^ 2) ^ (-((m : ℝ) - 1) / 2)) w := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have h := congrFun (iteratedDeriv_eval_mul_rpow m' (C 1) (n + 1)) w
  have hf : (fun w : ℝ => (1 + w ^ 2) ^ (-(((m' + 2 : ℕ) : ℝ) - 1) / 2)) =
      fun w : ℝ => (C (1 : ℝ)).eval w * (w ^ 2 + 1) ^ (-((m' : ℝ) + 1) / 2) := by
    funext v; rw [eval_C, one_mul, add_comm (v ^ 2)]; push_cast; ring_nf
  have hp : downPoly m' 1 (C 1) (n + 1) = C (-((m' : ℝ) + 1)) * downPoly (m' + 2) 1 X n := by
    rw [downPoly_succ_eq, ← downPoly_C_mul]
    congr 1
    simp [downPoly]
    ring
  have hs : (0 : ℝ) < 1 + w ^ 2 := by positivity
  rw [hf, h, hp, eval_mul, eval_C, Nat.add_sub_cancel, add_comm (w ^ 2)]
  have hE : (1 + w ^ 2) ^ (((n + 1 : ℕ) : ℝ) + (((m' + 2 : ℕ) : ℝ) - 1) / 2) *
      (1 + w ^ 2) ^ (-((m' : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) + 1) / 2) = 1 := by
    rw [← Real.rpow_add hs, show ((n + 1 : ℕ) : ℝ) + (((m' + 2 : ℕ) : ℝ) - 1) / 2 +
      -((m' : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) + 1) / 2 = 0 by push_cast; ring, Real.rpow_zero]
  generalize (1 + w ^ 2) ^ (((n + 1 : ℕ) : ℝ) + (((m' + 2 : ℕ) : ℝ) - 1) / 2) = E2 at hE ⊢
  generalize (1 + w ^ 2) ^ (-((m' : ℝ) + 2 * ((n + 1 : ℕ) : ℝ) + 1) / 2) = E1 at hE ⊢
  generalize eval w (downPoly (m' + 2) 1 X n) = P
  have hm1 : (m' : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  rw [show (m' : ℝ) + 2 - 1 = m' + 1 by ring]
  field_simp
  linear_combination (-P) * hE

/-- **Rodrigues' form of `Q̃_k`** [BDeBDeS14, §4.3]:
`Q̃_k(w) = −(1 + w²)^{k+(m+1)/2}∂_w^k(1 + w²)^{−(m+1)/2}`, `Q̃_k` the polynomial `q_k`
(`q₀ = −1`) at `|x̲| = 1`. -/
theorem downPoly_C_neg_one_eq_rodrigues (m k : ℕ) (w : ℝ) :
    (downPoly m 1 (C (-1)) k).eval w = -(1 + w ^ 2) ^ ((k : ℝ) + ((m : ℝ) + 1) / 2) *
      iteratedDeriv k (fun w : ℝ => (1 + w ^ 2) ^ (-((m : ℝ) + 1) / 2)) w := by
  have h := congrFun (iteratedDeriv_eval_mul_rpow m (C 1) k) w
  have hf : (fun w : ℝ => (1 + w ^ 2) ^ (-((m : ℝ) + 1) / 2)) =
      fun w : ℝ => (C (1 : ℝ)).eval w * (w ^ 2 + 1) ^ (-((m : ℝ) + 1) / 2) := by
    funext v; rw [eval_C, one_mul, add_comm (v ^ 2)]
  have hs : (0 : ℝ) < 1 + w ^ 2 := by positivity
  rw [hf, h, show C (-1 : ℝ) = C (-1) * C 1 by simp, downPoly_C_mul, eval_mul, eval_C,
    add_comm (w ^ 2)]
  have hE : (1 + w ^ 2) ^ ((k : ℝ) + ((m : ℝ) + 1) / 2) *
      (1 + w ^ 2) ^ (-((m : ℝ) + 2 * k + 1) / 2) = 1 := by
    rw [← Real.rpow_add hs, show (k : ℝ) + ((m : ℝ) + 1) / 2 + -((m : ℝ) + 2 * k + 1) / 2 = 0 by
      ring, Real.rpow_zero]
  generalize (1 + w ^ 2) ^ ((k : ℝ) + ((m : ℝ) + 1) / 2) = E2 at hE ⊢
  generalize (1 + w ^ 2) ^ (-((m : ℝ) + 2 * k + 1) / 2) = E1 at hE ⊢
  linear_combination (eval w (downPoly m 1 (C 1) k)) * hE

/-- **The operator identity** of [BDeBDeS14, §4.3]:
`(1 + w²)∂_w f + 2(α + 1)w f = (1 + w²)^{−α}∂_w((1 + w²)^{α+1}f)`. -/
theorem one_add_sq_mul_deriv_add (α : ℝ) {f : ℝ → ℝ} {w : ℝ} (hf : DifferentiableAt ℝ f w) :
    (1 + w ^ 2) * deriv f w + 2 * (α + 1) * w * f w =
      (1 + w ^ 2) ^ (-α) * deriv (fun v => (1 + v ^ 2) ^ (α + 1) * f v) w := by
  have hs : (0 : ℝ) < 1 + w ^ 2 := by positivity
  have h1 : HasDerivAt (fun v : ℝ => 1 + v ^ 2) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).const_add 1
  have hd : HasDerivAt (fun v => (1 + v ^ 2) ^ (α + 1) * f v)
      ((α + 1) * (1 + w ^ 2) ^ (α + 1 - 1) * (2 * w) * f w + (1 + w ^ 2) ^ (α + 1) * deriv f w)
      w := by
    have := (h1.rpow_const (p := α + 1) (Or.inl hs.ne')).mul hf.hasDerivAt
    convert this using 1; ring
  rw [hd.deriv]
  have e1 : (1 + w ^ 2) ^ (-α) * (1 + w ^ 2) ^ (α + 1 - 1) = 1 := by
    rw [← Real.rpow_add hs, show -α + (α + 1 - 1) = 0 by ring, Real.rpow_zero]
  have e2 : (1 + w ^ 2) ^ (-α) * (1 + w ^ 2) ^ (α + 1) = 1 + w ^ 2 := by
    rw [← Real.rpow_add hs, show -α + (α + 1) = 1 by ring, Real.rpow_one]
  linear_combination (-(2 * w * (α + 1) * f w)) * e1 - deriv f w * e2

/-! ## The constants -/

/-- The step of the constants of `P̃_k`: with `κ_k = (−1)^{k+1}2^k k!/(m − 1) · (3/2 − m/2 − k)_k
/(2 − m − 2k)_k` and `μ = −k + 1 − m/2`, `κ_k · (−(k + 1)(k + 2μ − 1)) = 2(μ − 1)κ_{k+1}`. -/
theorem downPolyConstA_step {m : ℕ} (hm : 2 ≤ m) (K : ℕ) :
    (-1) ^ (K + 1) * 2 ^ K * (K.factorial : ℝ) / ((m : ℝ) - 1) *
        ((ascPochhammer ℝ K).eval (2 - (m : ℝ) - 2 * K))⁻¹ *
        (ascPochhammer ℝ K).eval (3 / 2 - (m : ℝ) / 2 - K) *
        (-(((K : ℝ) + 1) * (K + 2 * (-(K : ℝ) + 1 - (m : ℝ) / 2) - 1))) =
      2 * ((-(K : ℝ) + 1 - (m : ℝ) / 2) - 1) * ((-1) ^ (K + 1 + 1) * 2 ^ (K + 1) *
        ((K + 1).factorial : ℝ) / ((m : ℝ) - 1) *
        ((ascPochhammer ℝ (K + 1)).eval (2 - (m : ℝ) - 2 * ((K + 1 : ℕ) : ℝ)))⁻¹ *
        (ascPochhammer ℝ (K + 1)).eval (3 / 2 - (m : ℝ) / 2 - ((K + 1 : ℕ) : ℝ))) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hA1 : (ascPochhammer ℝ (K + 1)).eval (2 - (m : ℝ) - 2 * ((K + 1 : ℕ) : ℝ)) =
      -((m : ℝ) + 2 * K) * (ascPochhammer ℝ K).eval (1 - (m : ℝ) - 2 * K) := by
    rw [eval_ascPochhammer_succ_eq_mul_eval_add_one]; push_cast; ring_nf
  have hA2 : (ascPochhammer ℝ K).eval (1 - (m : ℝ) - 2 * K) * (1 - (m : ℝ) - K) =
      (1 - (m : ℝ) - 2 * K) * (ascPochhammer ℝ K).eval (2 - (m : ℝ) - 2 * K) := by
    have h1 := ascPochhammer_eval_mul_add (1 - (m : ℝ) - 2 * K) K
    rwa [show 1 - (m : ℝ) - 2 * K + K = 1 - m - K by ring,
      show 1 - (m : ℝ) - 2 * K + 1 = 2 - m - 2 * K by ring] at h1
  have hB : (ascPochhammer ℝ (K + 1)).eval (3 / 2 - (m : ℝ) / 2 - ((K + 1 : ℕ) : ℝ)) =
      (1 / 2 - (m : ℝ) / 2 - K) * (ascPochhammer ℝ K).eval (3 / 2 - (m : ℝ) / 2 - K) := by
    rw [eval_ascPochhammer_succ_eq_mul_eval_add_one]; push_cast; ring_nf
  have hP : (ascPochhammer ℝ K).eval (2 - (m : ℝ) - 2 * K) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_add_lt (by linarith)
  have hQ : (ascPochhammer ℝ K).eval (1 - (m : ℝ) - 2 * K) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_add_lt (by linarith)
  have h1 : (1 - (m : ℝ) - K) ≠ 0 := by linarith
  have h2 : ((m : ℝ) + 2 * K) ≠ 0 := by positivity
  have h3 : ((m : ℝ) - 1) ≠ 0 := by linarith
  have h4 : (1 - (m : ℝ) - 2 * K) ≠ 0 := by linarith
  have hPQ : (ascPochhammer ℝ K).eval (2 - (m : ℝ) - 2 * K) =
      (ascPochhammer ℝ K).eval (1 - (m : ℝ) - 2 * K) * (1 - (m : ℝ) - K) / (1 - (m : ℝ) - 2 * K) := by
    rw [hA2]; field_simp
  rw [hA1, hB, Nat.factorial_succ, hPQ]
  generalize (ascPochhammer ℝ K).eval (1 - (m : ℝ) - 2 * K) = Q at hQ ⊢
  generalize (ascPochhammer ℝ K).eval (3 / 2 - (m : ℝ) / 2 - K) = R
  push_cast
  field_simp
  ring

/-- The step of the constants of `Q̃_n`: with `κ_n = (−1)^{n+1}2^n n! · (1/2 − m/2 − n)_n
/(−m − 2n)_n` and `μ = −n − m/2`, `κ_n · (−(n + 1)(n + 2μ − 1)) = 2(μ − 1)κ_{n+1}`. -/
theorem downPolyConstB_step {m : ℕ} (hm : 2 ≤ m) (K : ℕ) :
    (-1) ^ (K + 1) * 2 ^ K * (K.factorial : ℝ) *
        ((ascPochhammer ℝ K).eval (-(m : ℝ) - 2 * K))⁻¹ *
        (ascPochhammer ℝ K).eval (1 / 2 - (m : ℝ) / 2 - K) *
        (-(((K : ℝ) + 1) * (K + 2 * (-(K : ℝ) - (m : ℝ) / 2) - 1))) =
      2 * ((-(K : ℝ) - (m : ℝ) / 2) - 1) * ((-1) ^ (K + 1 + 1) * 2 ^ (K + 1) *
        ((K + 1).factorial : ℝ) *
        ((ascPochhammer ℝ (K + 1)).eval (-(m : ℝ) - 2 * ((K + 1 : ℕ) : ℝ)))⁻¹ *
        (ascPochhammer ℝ (K + 1)).eval (1 / 2 - (m : ℝ) / 2 - ((K + 1 : ℕ) : ℝ))) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hA1 : (ascPochhammer ℝ (K + 1)).eval (-(m : ℝ) - 2 * ((K + 1 : ℕ) : ℝ)) =
      -((m : ℝ) + 2 * K + 2) * (ascPochhammer ℝ K).eval (-1 - (m : ℝ) - 2 * K) := by
    rw [eval_ascPochhammer_succ_eq_mul_eval_add_one]; push_cast; ring_nf
  have hA2 : (ascPochhammer ℝ K).eval (-1 - (m : ℝ) - 2 * K) * (-1 - (m : ℝ) - K) =
      (-1 - (m : ℝ) - 2 * K) * (ascPochhammer ℝ K).eval (-(m : ℝ) - 2 * K) := by
    have h1 := ascPochhammer_eval_mul_add (-1 - (m : ℝ) - 2 * K) K
    rwa [show -1 - (m : ℝ) - 2 * K + K = -1 - m - K by ring,
      show -1 - (m : ℝ) - 2 * K + 1 = -m - 2 * K by ring] at h1
  have hB : (ascPochhammer ℝ (K + 1)).eval (1 / 2 - (m : ℝ) / 2 - ((K + 1 : ℕ) : ℝ)) =
      (-1 / 2 - (m : ℝ) / 2 - K) * (ascPochhammer ℝ K).eval (1 / 2 - (m : ℝ) / 2 - K) := by
    rw [eval_ascPochhammer_succ_eq_mul_eval_add_one]; push_cast; ring_nf
  have hQ : (ascPochhammer ℝ K).eval (-1 - (m : ℝ) - 2 * K) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_add_lt (by linarith)
  have h1 : (-1 - (m : ℝ) - K) ≠ 0 := by linarith
  have h2 : ((m : ℝ) + 2 * K + 2) ≠ 0 := by positivity
  have h4 : (-1 - (m : ℝ) - 2 * K) ≠ 0 := by linarith
  have hPQ : (ascPochhammer ℝ K).eval (-(m : ℝ) - 2 * K) =
      (ascPochhammer ℝ K).eval (-1 - (m : ℝ) - 2 * K) * (-1 - (m : ℝ) - K) /
        (-1 - (m : ℝ) - 2 * K) := by
    rw [hA2]; field_simp
  rw [hA1, hB, Nat.factorial_succ, hPQ]
  generalize (ascPochhammer ℝ K).eval (-1 - (m : ℝ) - 2 * K) = Q at hQ ⊢
  generalize (ascPochhammer ℝ K).eval (1 / 2 - (m : ℝ) / 2 - K) = R
  push_cast
  field_simp
  ring

/-! ## The polynomials at `|x̲| = 1` -/

open Complex in
/-- **`P̃_k(w) = κ_k i^k C_k^{−k+1−m/2}(iw)`**: the polynomials `p_n` at `|x̲| = 1`
(`P̃_{n+1}`) are the Gegenbauer polynomials of parameter `−n − m/2` at the imaginary point, with
`κ_k = (−1)^{k+1}2^k k!/(m − 1) · (3/2 − m/2 − k)_k/(2 − m − 2k)_k`. -/
theorem map_downPoly_X_eq {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (downPoly m 1 X n).map (algebraMap ℝ ℂ) =
      C (((-1) ^ (n + 1 + 1) * 2 ^ (n + 1) * ((n + 1).factorial : ℝ) / ((m : ℝ) - 1) *
        ((ascPochhammer ℝ (n + 1)).eval (2 - (m : ℝ) - 2 * ((n + 1 : ℕ) : ℝ)))⁻¹ *
        (ascPochhammer ℝ (n + 1)).eval (3 / 2 - (m : ℝ) / 2 - ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
      (C (I ^ (n + 1)) * ((gegenbauerPolynomial (-((n + 1 : ℕ) : ℝ) + 1 - (m : ℝ) / 2)
        (n + 1)).map (algebraMap ℝ ℂ)).comp (C I * X)) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  induction n with
  | zero =>
    have hκ : ((-1) ^ (0 + 1 + 1) * 2 ^ (0 + 1) * ((0 + 1).factorial : ℝ) / ((m : ℝ) - 1) *
        ((ascPochhammer ℝ (0 + 1)).eval (2 - (m : ℝ) - 2 * ((0 + 1 : ℕ) : ℝ)))⁻¹ *
        (ascPochhammer ℝ (0 + 1)).eval (3 / 2 - (m : ℝ) / 2 - ((0 + 1 : ℕ) : ℝ))) = 1 / m := by
      have h3 : ((m : ℝ) - 1) ≠ 0 := by linarith
      have h2 : (m : ℝ) ≠ 0 := by linarith
      simp only [zero_add, ascPochhammer_one, eval_X, Nat.factorial_one, Nat.cast_one]
      rw [show (2 : ℝ) - m - 2 * 1 = -m by ring, show (3 / 2 : ℝ) - m / 2 - 1 = -((m - 1) / 2) by ring]
      field_simp
      ring
    rw [hκ]
    simp only [zero_add, Nat.cast_one, pow_one, gegenbauerPolynomial_one, downPoly,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, mul_comp, C_comp, X_comp]
    refine Polynomial.funext fun z => ?_
    simp only [eval_X, eval_mul, eval_C, coe_algebraMap]
    have h2 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    push_cast
    field_simp
    linear_combination ((m : ℂ) * z) * I_sq
  | succ n ih =>
    have key := gegenbauerPolynomial_sub_one_succ_I (-((n + 1 : ℕ) : ℝ) + 1 - (m : ℝ) / 2) (n + 1)
    have hμ : (-((n + 1 : ℕ) : ℝ) + 1 - (m : ℝ) / 2) - 1 =
        -((n + 1 + 1 : ℕ) : ℝ) + 1 - (m : ℝ) / 2 := by push_cast; ring
    have hc : (2 * ((-((n + 1 : ℕ) : ℝ) + 1 - (m : ℝ) / 2) - 1) : ℝ) ≠ 0 := by
      push_cast; intro h; linarith
    have h1 : (((1 - 2 * (-((n + 1 : ℕ) : ℝ) + 1 - (m : ℝ) / 2)) : ℝ) : ℂ) =
        (((m : ℝ) + 2 * n + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [← hμ]
    refine mul_left_cancel₀ (C_ne_zero.2 (ofReal_ne_zero.2 hc)) ?_
    conv_rhs => rw [← mul_assoc, ← C_mul, ← ofReal_mul, ← downPolyConstA_step hm (n + 1),
      ofReal_mul, C_mul, mul_assoc, ← key, h1]
    simp only [downPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
      ← derivative_map, ih, coe_algebraMap, map_one, derivative_C_mul]
    ring

open Complex in
/-- **`Q̃_n(w) = κ_n i^n C_n^{−n−m/2}(iw)`**: the polynomials `q_n` at `|x̲| = 1`, with
`κ_n = (−1)^{n+1}2^n n! · (1/2 − m/2 − n)_n/(−m − 2n)_n`. -/
theorem map_downPoly_C_neg_one_eq {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (downPoly m 1 (C (-1)) n).map (algebraMap ℝ ℂ) =
      C (((-1) ^ (n + 1) * 2 ^ n * (n.factorial : ℝ) *
        ((ascPochhammer ℝ n).eval (-(m : ℝ) - 2 * n))⁻¹ *
        (ascPochhammer ℝ n).eval (1 / 2 - (m : ℝ) / 2 - n) : ℝ) : ℂ) *
      (C (I ^ n) * ((gegenbauerPolynomial (-(n : ℝ) - (m : ℝ) / 2) n).map
        (algebraMap ℝ ℂ)).comp (C I * X)) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  induction n with
  | zero =>
    simp [downPoly]
  | succ n ih =>
    have key := gegenbauerPolynomial_sub_one_succ_I (-(n : ℝ) - (m : ℝ) / 2) n
    have hμ : (-(n : ℝ) - (m : ℝ) / 2) - 1 = -((n + 1 : ℕ) : ℝ) - (m : ℝ) / 2 := by
      push_cast; ring
    have hc : (2 * ((-(n : ℝ) - (m : ℝ) / 2) - 1) : ℝ) ≠ 0 := by intro h; linarith
    have h1 : (((1 - 2 * (-(n : ℝ) - (m : ℝ) / 2)) : ℝ) : ℂ) = (((m : ℝ) + 2 * n + 1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [← hμ]
    refine mul_left_cancel₀ (C_ne_zero.2 (ofReal_ne_zero.2 hc)) ?_
    conv_rhs => rw [← mul_assoc, ← C_mul, ← ofReal_mul, ← downPolyConstB_step hm n,
      ofReal_mul, C_mul, mul_assoc, ← key, h1]
    simp only [downPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
      ← derivative_map, ih, coe_algebraMap, map_one, derivative_C_mul]
    ring

/-! ## The paper's forms, `Γ`-ratios as limits -/

open Complex in
/-- **`P̃_k(w) = (−1)^{k+1}2^k i^k k! (1/(m − 1)) (Γ(−m − 2k + 2)/Γ(−m − k + 2))
(Γ(−m/2 + 3/2)/Γ(−m/2 + 3/2 − k)) C_k^{−k+1−m/2}(iw)`** [BDeBDeS14, §4.3], `k ≥ 1`, the
`Γ`-ratios read as limits of `Γ(a + ε)/Γ(b + ε)`. -/
theorem downPoly_X_eq_gegenbauer_gammaRatio {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) :
    ∃ ρ₁ ρ₂ : ℝ,
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) - 2 * k + 2 + ε) /
        Real.Gamma (-(m : ℝ) - k + 2 + ε)) (𝓝[≠] 0) (𝓝 ρ₁) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 3 / 2 + ε) /
        Real.Gamma (-(m : ℝ) / 2 + 3 / 2 - k + ε)) (𝓝[≠] 0) (𝓝 ρ₂) ∧
      ∀ w : ℝ, (((downPoly m 1 X (k - 1)).eval w : ℝ) : ℂ) =
        (((-1) ^ (k + 1) * 2 ^ k * k.factorial * (1 / ((m : ℝ) - 1)) * ρ₁ * ρ₂ : ℝ) : ℂ) * I ^ k *
          ((gegenbauerPolynomial (-(k : ℝ) + 1 - (m : ℝ) / 2) k).map (algebraMap ℝ ℂ)).eval
            (I * w) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨_, _, tendsto_Gamma_div_Gamma_add_nat (n := k) (by ring)
    (ascPochhammer_eval_ne_zero_of_add_lt (by linarith)),
    tendsto_Gamma_add_nat_div_Gamma (n := k) (by ring), fun w => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h := congrArg (eval (w : ℂ)) (map_downPoly_X_eq hm n)
  rw [eval_map, ← coe_algebraMap, eval₂_at_apply, coe_algebraMap] at h
  simp only [eval_mul, eval_C, eval_comp, eval_X] at h
  rw [Nat.add_sub_cancel, h, show (2 : ℝ) - m - 2 * ((n + 1 : ℕ) : ℝ) =
      -(m : ℝ) - 2 * ((n + 1 : ℕ) : ℝ) + 2 by ring,
    show (3 / 2 : ℝ) - m / 2 - ((n + 1 : ℕ) : ℝ) = -(m : ℝ) / 2 + 3 / 2 - ((n + 1 : ℕ) : ℝ) by ring]
  push_cast
  ring

open Complex in
/-- **`Q̃_k(w) = (−1)^{k+1}2^k i^k k! (Γ(−m − 2k)/Γ(−m − k)) (Γ(−m/2 + 1/2)/Γ(−m/2 + 1/2 − k))
C_k^{−k−m/2}(iw)`** [BDeBDeS14, §4.3], `Q̃_0 = −1`, the `Γ`-ratios read as limits. -/
theorem downPoly_C_neg_one_eq_gegenbauer_gammaRatio {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    ∃ ρ₁ ρ₂ : ℝ,
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) - 2 * k + ε) / Real.Gamma (-(m : ℝ) - k + ε))
        (𝓝[≠] 0) (𝓝 ρ₁) ∧
      Tendsto (fun ε : ℝ => Real.Gamma (-(m : ℝ) / 2 + 1 / 2 + ε) /
        Real.Gamma (-(m : ℝ) / 2 + 1 / 2 - k + ε)) (𝓝[≠] 0) (𝓝 ρ₂) ∧
      ∀ w : ℝ, (((downPoly m 1 (C (-1)) k).eval w : ℝ) : ℂ) =
        (((-1) ^ (k + 1) * 2 ^ k * k.factorial * ρ₁ * ρ₂ : ℝ) : ℂ) * I ^ k *
          ((gegenbauerPolynomial (-(k : ℝ) - (m : ℝ) / 2) k).map (algebraMap ℝ ℂ)).eval
            (I * w) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨_, _, tendsto_Gamma_div_Gamma_add_nat (n := k) (by ring)
    (ascPochhammer_eval_ne_zero_of_add_lt (by linarith)),
    tendsto_Gamma_add_nat_div_Gamma (n := k) (by ring), fun w => ?_⟩
  have h := congrArg (eval (w : ℂ)) (map_downPoly_C_neg_one_eq hm k)
  rw [eval_map, ← coe_algebraMap, eval₂_at_apply, coe_algebraMap] at h
  simp only [eval_mul, eval_C, eval_comp, eval_X] at h
  rw [h, show (1 / 2 : ℝ) - m / 2 - k = -(m : ℝ) / 2 + 1 / 2 - k by ring]
  push_cast
  ring

/-- **[BDeBDeS14, §4.3], the printed `Q̃_0 = 1`**: with `Q_0 = −1` the homogenization
`Q_0(t, u²) = u⁰Q̃_0(t/u)` forces `Q̃_0 = −1`. -/
theorem not_downPoly_C_neg_one_zero_eq_one (m : ℕ) :
    ¬ ∀ u : ℝ, 0 < u → ∀ t : ℝ, (downPoly m (u ^ 2) (C (-1)) 0).eval t =
      u ^ 0 * (C (1 : ℝ)).eval (t / u) := by
  intro h
  have := h 1 one_pos 0
  norm_num [downPoly] at this

/-! ## The potentials -/

open Complex in
/-- **`A_{−k} = c_m κ_k (|x̲|^k/|x|^{m+2k−1}) i^k C_k^{−k+1−m/2}(i x₀/|x̲|)`**, `k ≥ 1`, `x̲ ≠ 0`,
`κ_k = (−1)^{k+1}2^k k!/(m − 1) · (3/2 − m/2 − k)_k/(2 − m − 2k)_k`. -/
theorem chainKernelA_neg_eq_gegenbauer {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) {t : ℝ}
    (ht : 0 < t) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    chainKernelA (-(k : ℤ)) (x, t) =
      ((poissonConst m * ((-1) ^ (k + 1) * 2 ^ k * (k.factorial : ℝ) / ((m : ℝ) - 1) *
        ((ascPochhammer ℝ k).eval (2 - (m : ℝ) - 2 * k))⁻¹ *
        (ascPochhammer ℝ k).eval (3 / 2 - (m : ℝ) / 2 - k)) *
        (‖x‖ ^ k / Real.sqrt (t ^ 2 + ‖x‖ ^ 2) ^ (m + 2 * k - 1)) : ℝ) : ℂ) * I ^ k *
      ((gegenbauerPolynomial (-(k : ℝ) + 1 - (m : ℝ) / 2) k).map (algebraMap ℝ ℂ)).eval
        (I * (t / ‖x‖ : ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hs : 0 < t ^ 2 + ‖x‖ ^ 2 := by positivity
  have hhom := (downPoly_eval_homogeneous (m := m) hr.ne' n t).1
  have hmap := congrArg (eval ((t / ‖x‖ : ℝ) : ℂ)) (map_downPoly_X_eq hm n)
  rw [eval_map, ← coe_algebraMap, eval₂_at_apply, coe_algebraMap] at hmap
  simp only [eval_mul, eval_C, eval_comp, eval_X] at hmap
  have hpow : (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 2 * n + 1) / 2) =
      (Real.sqrt (t ^ 2 + ‖x‖ ^ 2) ^ (m + 2 * (n + 1) - 1))⁻¹ := by
    rw [show m + 2 * (n + 1) - 1 = m + 2 * n + 1 by omega, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast ((t ^ 2 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hs.le, ← Real.rpow_neg hs.le]
    congr 1
    push_cast
    ring
  rw [show -(((n + 1 : ℕ) : ℤ)) = -((n : ℤ) + 1) by push_cast; ring,
    chainKernelA_neg_eq (by omega) n ht x, hhom, hpow]
  generalize ((-1) ^ (n + 1 + 1) * 2 ^ (n + 1) * ((n + 1).factorial : ℝ) / ((m : ℝ) - 1) *
    ((ascPochhammer ℝ (n + 1)).eval (2 - (m : ℝ) - 2 * ((n + 1 : ℕ) : ℝ)))⁻¹ *
    (ascPochhammer ℝ (n + 1)).eval (3 / 2 - (m : ℝ) / 2 - ((n + 1 : ℕ) : ℝ))) = κ at hmap ⊢
  generalize ((gegenbauerPolynomial (-((n + 1 : ℕ) : ℝ) + 1 - (m : ℝ) / 2) (n + 1)).map
    (algebraMap ℝ ℂ)).eval (I * ((t / ‖x‖ : ℝ) : ℂ)) = G at hmap ⊢
  push_cast at hmap ⊢
  rw [hmap]
  ring

open Complex in
/-- **`B_{−k}⁽ʲ⁾ = c_m κ'_k (|x̲|^{k−1}xⱼ/|x|^{m+2k−1}) i^{k−1} C_{k−1}^{−k+1−m/2}(i x₀/|x̲|)`**,
`k ≥ 1`, `x̲ ≠ 0`, `κ'_k = (−1)^k 2^{k−1}(k − 1)! · (3/2 − m/2 − k)_{k−1}/(2 − m − 2k)_{k−1}`. -/
theorem chainKernelB_neg_eq_gegenbauer {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) {t : ℝ}
    (ht : 0 < t) (j : Fin m) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    chainKernelB (-(k : ℤ)) j (x, t) =
      ((poissonConst m * ((-1) ^ k * 2 ^ (k - 1) * ((k - 1).factorial : ℝ) *
        ((ascPochhammer ℝ (k - 1)).eval (2 - (m : ℝ) - 2 * k))⁻¹ *
        (ascPochhammer ℝ (k - 1)).eval (3 / 2 - (m : ℝ) / 2 - k)) *
        (‖x‖ ^ (k - 1) * x j / Real.sqrt (t ^ 2 + ‖x‖ ^ 2) ^ (m + 2 * k - 1)) : ℝ) : ℂ) *
      I ^ (k - 1) * ((gegenbauerPolynomial (-(k : ℝ) + 1 - (m : ℝ) / 2) (k - 1)).map
        (algebraMap ℝ ℂ)).eval (I * (t / ‖x‖ : ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hs : 0 < t ^ 2 + ‖x‖ ^ 2 := by positivity
  have hhom := (downPoly_eval_homogeneous (m := m) hr.ne' n t).2
  have hmap := congrArg (eval ((t / ‖x‖ : ℝ) : ℂ)) (map_downPoly_C_neg_one_eq hm n)
  rw [eval_map, ← coe_algebraMap, eval₂_at_apply, coe_algebraMap] at hmap
  simp only [eval_mul, eval_C, eval_comp, eval_X] at hmap
  have hpow : (t ^ 2 + ‖x‖ ^ 2) ^ (-((m : ℝ) + 2 * n + 1) / 2) =
      (Real.sqrt (t ^ 2 + ‖x‖ ^ 2) ^ (m + 2 * (n + 1) - 1))⁻¹ := by
    rw [show m + 2 * (n + 1) - 1 = m + 2 * n + 1 by omega, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast ((t ^ 2 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hs.le, ← Real.rpow_neg hs.le]
    congr 1
    push_cast
    ring
  have e1 : (2 : ℝ) - m - 2 * ((n + 1 : ℕ) : ℝ) = -(m : ℝ) - 2 * n := by push_cast; ring
  have e2 : (3 / 2 : ℝ) - m / 2 - ((n + 1 : ℕ) : ℝ) = 1 / 2 - (m : ℝ) / 2 - n := by push_cast; ring
  have e3 : -((n + 1 : ℕ) : ℝ) + 1 - (m : ℝ) / 2 = -(n : ℝ) - (m : ℝ) / 2 := by push_cast; ring
  rw [show -(((n + 1 : ℕ) : ℤ)) = -((n : ℤ) + 1) by push_cast; ring,
    chainKernelB_neg_eq (by omega) n ht j x, hhom, hpow, Nat.add_sub_cancel, e1, e2, e3]
  generalize ((-1) ^ (n + 1) * 2 ^ n * (n.factorial : ℝ) *
    ((ascPochhammer ℝ n).eval (-(m : ℝ) - 2 * n))⁻¹ *
    (ascPochhammer ℝ n).eval (1 / 2 - (m : ℝ) / 2 - n)) = κ at hmap ⊢
  generalize ((gegenbauerPolynomial (-(n : ℝ) - (m : ℝ) / 2) n).map
    (algebraMap ℝ ℂ)).eval (I * ((t / ‖x‖ : ℝ) : ℂ)) = G at hmap ⊢
  push_cast at hmap ⊢
  rw [hmap]
  ring

/-! ## Terminating hypergeometric forms -/

open Complex in
/-- **`A_{−k}` as a terminating `₂F₁`**: `A_{−k} = c_m κ_k (−1)^k 2^k ((λ)_k/k!)
(x₀^k/|x|^{m+2k−1}) ₂F₁(−k/2, (1 − k)/2; m/2; −|x̲|²/x₀²)`, `λ = −k + 1 − m/2`. -/
theorem chainKernelA_neg_eq_hypergeometric {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) {t : ℝ}
    (ht : 0 < t) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    chainKernelA (-(k : ℤ)) (x, t) =
      ((poissonConst m * ((-1) ^ (k + 1) * 2 ^ k * (k.factorial : ℝ) / ((m : ℝ) - 1) *
        ((ascPochhammer ℝ k).eval (2 - (m : ℝ) - 2 * k))⁻¹ *
        (ascPochhammer ℝ k).eval (3 / 2 - (m : ℝ) / 2 - k)) *
        ((-1) ^ k * 2 ^ k * ((ascPochhammer ℝ k).eval (-(k : ℝ) + 1 - (m : ℝ) / 2) /
          (k.factorial : ℝ))) *
        (t ^ k / Real.sqrt (t ^ 2 + ‖x‖ ^ 2) ^ (m + 2 * k - 1)) *
        ordinaryHypergeometric (-(k : ℝ) / 2) ((1 - (k : ℝ)) / 2) ((m : ℝ) / 2)
          (-‖x‖ ^ 2 / t ^ 2) : ℝ) : ℂ) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hc : 0 < 1 - (k : ℝ) - (-(k : ℝ) + 1 - (m : ℝ) / 2) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [chainKernelA_neg_eq_gegenbauer hm k hk ht hx, mul_assoc,
    gegenbauerPolynomial_I_eq_hypergeometric k hc (div_pos ht hr).ne', ← ofReal_mul,
    show 1 - (k : ℝ) - (-(k : ℝ) + 1 - (m : ℝ) / 2) = (m : ℝ) / 2 by ring,
    show -1 / (t / ‖x‖) ^ 2 = -‖x‖ ^ 2 / t ^ 2 by field_simp]
  congr 1
  rw [mul_pow, div_pow]
  field_simp

open Complex in
/-- **`B_{−k}⁽ʲ⁾` as a terminating `₂F₁`**: `B_{−k}⁽ʲ⁾ = c_m κ'_k (−1)^{k−1}2^{k−1}
((λ)_{k−1}/(k − 1)!) (x₀^{k−1}xⱼ/|x|^{m+2k−1}) ₂F₁(−(k − 1)/2, 1 − k/2; m/2 + 1; −|x̲|²/x₀²)`,
`λ = −k + 1 − m/2`. -/
theorem chainKernelB_neg_eq_hypergeometric {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) {t : ℝ}
    (ht : 0 < t) (j : Fin m) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    chainKernelB (-(k : ℤ)) j (x, t) =
      ((poissonConst m * ((-1) ^ k * 2 ^ (k - 1) * ((k - 1).factorial : ℝ) *
        ((ascPochhammer ℝ (k - 1)).eval (2 - (m : ℝ) - 2 * k))⁻¹ *
        (ascPochhammer ℝ (k - 1)).eval (3 / 2 - (m : ℝ) / 2 - k)) *
        ((-1) ^ (k - 1) * 2 ^ (k - 1) *
          ((ascPochhammer ℝ (k - 1)).eval (-(k : ℝ) + 1 - (m : ℝ) / 2) / ((k - 1).factorial : ℝ))) *
        (t ^ (k - 1) * x j / Real.sqrt (t ^ 2 + ‖x‖ ^ 2) ^ (m + 2 * k - 1)) *
        ordinaryHypergeometric (-((k : ℝ) - 1) / 2) (1 - (k : ℝ) / 2) ((m : ℝ) / 2 + 1)
          (-‖x‖ ^ 2 / t ^ 2) : ℝ) : ℂ) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hc : 0 < 1 - ((k - 1 : ℕ) : ℝ) - (-(k : ℝ) + 1 - (m : ℝ) / 2) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [hk1]; linarith
  rw [chainKernelB_neg_eq_gegenbauer hm k hk ht j hx, mul_assoc,
    gegenbauerPolynomial_I_eq_hypergeometric (k - 1) hc (div_pos ht hr).ne', ← ofReal_mul,
    show 1 - ((k - 1 : ℕ) : ℝ) - (-(k : ℝ) + 1 - (m : ℝ) / 2) = (m : ℝ) / 2 + 1 by rw [hk1]; ring,
    show -1 / (t / ‖x‖) ^ 2 = -‖x‖ ^ 2 / t ^ 2 by field_simp, hk1,
    show (1 - ((k : ℝ) - 1)) / 2 = 1 - (k : ℝ) / 2 by ring]
  congr 1
  rw [mul_pow, div_pow]
  field_simp

end ClassicalAnalysis
