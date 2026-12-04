/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.CylindricalSpectrumSeries
public import ClassicalAnalysis.SpecialFunctions.LaguerreOrthogonality
public import ClassicalAnalysis.Algebra.FiniteSums

/-!
# Generalized hypergeometric series and the Laguerre factor of the cylindrical spectrum

Clifford-free.  The one-dimensional analysis behind [BDeSS08], the cylindrical Fourier spectrum of
the generalized Clifford–Hermite functions:

* the generalized hypergeometric series `₂F₂(a, b; c, d; z)` (`hyp2F2`) and `₁F₂(a; b, c; z)`
  (`hyp1F2`), entire for positive lower parameters, and the terminating `₂F₁(−n, b; c; z)`
  (`terminating2F1`, the sum of its series, `hasSum_terminating2F1`);
* the Laguerre polynomials against the rising factorials:
  `∑ᵢ [L_n^α]ᵢ (y)ᵢ wⁱ = (α + 1)_n/n! ₂F₁(−n, y; α + 1; w)`
  (`sum_coeff_generalizedLaguerre_mul_ascPochhammer`), and its integral form, the Laplace
  transform of `u^λ L_n^α(u)` [MOS, p. 245]:
  `∫₀^∞ e^{−zu} u^λ L_n^α(u) du = Γ(λ + 1) Γ(α + n + 1)/(n! Γ(α + 1)) z^{−λ−1}
  ₂F₁(−n, λ + 1; α + 1; z⁻¹)` (`integral_exp_neg_mul_rpow_mul_generalizedLaguerre`);
* a polynomial radial weight `q(r²)` in the radial–angular series of [BDeSS10b]
  (`hasSum_integral_Ioi_profile_series_eval`), and the radial factor `∑ᵢ qᵢ 2ⁱ (x)ᵢ`
  (`radialFactor`) by which `∫₀^∞ e^{−r²/2} rᴺ q(r²) dr` exceeds `∫₀^∞ e^{−r²/2} rᴺ dr`
  (`integral_exp_mul_pow_mul_eval_eq`, `SpecialFunctions/CylindricalSpectrumIntegrals.lean`); for
  `q = 2ᵖ p! L_p^{c−1}` (`hermiteLaguerre`) it is
  `2ᵖ (c)_p ₂F₁(−p, x; c; 2)` (`radialFactor_hermiteLaguerre`), and against a Kummer series it sums
  to `2ᵖ (c)_p ∑ᵤ C(p, u)(−2)ᵘ ₂F₂(c + u, a; c, b; z)` (`hasSum_radialFactor_hermiteLaguerre_mul`);
* the `cos` integral against the Gegenbauer weight: `∫_{−1}^{1} cos(a√(1 − t²)) (1 − t²)^β dt
  = √π Γ(β + 1)/Γ(β + 3/2) ₁F₂(β + 1; 1/2, β + 3/2; −a²/4)`
  (`integral_cos_mul_sqrt_one_sub_sq_mul_rpow`);
* `(α)_ℓ = Γ(α + ℓ)/Γ(α)` and Legendre's duplication formula in the paper's form.

[GR, p. 427, formula 4] is `integral_rpow_mul_one_sub_sq_rpow_mul_cos` in
`SpecialFunctions/CylindricalSpectrumIntegrals.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Finset Polynomial
open scoped Nat

namespace ClassicalAnalysis

/-! ## The series `₂F₂` and `₁F₂` -/

/-- **The generalized hypergeometric series**
`₂F₂(a, b; c, d; z) = ∑ₙ (a)ₙ(b)ₙ/((c)ₙ(d)ₙ n!) zⁿ`. -/
def hyp2F2 (a b c d z : ℝ) : ℝ :=
  ∑' n : ℕ, (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b /
    ((ascPochhammer ℝ n).eval c * (ascPochhammer ℝ n).eval d * (n ! : ℝ)) * z ^ n

/-- **The generalized hypergeometric series** `₁F₂(a; b, c; z) = ∑ₙ (a)ₙ/((b)ₙ(c)ₙ n!) zⁿ`. -/
def hyp1F2 (a b c z : ℝ) : ℝ :=
  ∑' n : ℕ, (ascPochhammer ℝ n).eval a /
    ((ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c * (n ! : ℝ)) * z ^ n

/-- The ratio of consecutive terms of `₂F₂`. -/
theorem hyp2F2_term_succ (a b : ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (z : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n + 1)).eval a * (ascPochhammer ℝ (n + 1)).eval b /
        ((ascPochhammer ℝ (n + 1)).eval c * (ascPochhammer ℝ (n + 1)).eval d *
          ((n + 1) ! : ℝ)) * z ^ (n + 1) =
      (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b /
          ((ascPochhammer ℝ n).eval c * (ascPochhammer ℝ n).eval d * (n ! : ℝ)) * z ^ n *
        ((a + n) * (b + n) * z / ((c + n) * (d + n) * (n + 1))) := by
  have h1 := (ascPochhammer_pos n c hc).ne'
  have h2 := (ascPochhammer_pos n d hd).ne'
  have h3 : c + n ≠ 0 := by positivity
  have h4 : d + n ≠ 0 := by positivity
  have h5 : (n ! : ℝ) ≠ 0 := by positivity
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The series of `₂F₂(a, b; c, d; z)` converges absolutely for `c, d > 0`. -/
theorem summable_norm_hyp2F2 (a b : ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (z : ℝ) :
    Summable (fun n : ℕ => ‖(ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b /
      ((ascPochhammer ℝ n).eval c * (ascPochhammer ℝ n).eval d * (n ! : ℝ)) * z ^ n‖) := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  refine Filter.eventually_atTop.mpr ⟨⌈|a| + |b| + 8 * |z| + 1⌉₊, fun n hn => ?_⟩
  have hn' : |a| + |b| + 8 * |z| + 1 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [norm_norm, norm_norm, hyp2F2_term_succ a b hc hd z n, norm_mul, mul_comm (1 / 2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hz := abs_nonneg z
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have ha : |a + n| ≤ 2 * n := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self a, abs_nonneg b]
  have hb : |b + n| ≤ 2 * n := by
    rw [abs_le]; constructor <;> linarith [neg_abs_le b, le_abs_self b, abs_nonneg a]
  have hpos : 0 < (c + n) * (d + n) * (n + 1) := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hpos, div_le_iff₀ hpos]
  have e1 : |a + n| * |b + n| ≤ 2 * n * (2 * n) :=
    mul_le_mul ha hb (abs_nonneg _) (by positivity)
  have e2 : |a + n| * |b + n| * |z| ≤ 4 * n ^ 2 * |z| := by
    nlinarith [mul_le_mul_of_nonneg_right e1 hz]
  have e3 : (n : ℝ) ^ 2 ≤ (c + n) * (d + n) := by nlinarith
  have e4 : 4 * (n : ℝ) ^ 2 * |z| ≤ 1 / 2 * (n ^ 2 * (n + 1)) := by
    have : 8 * |z| ≤ n + 1 := by linarith [abs_nonneg a, abs_nonneg b]
    nlinarith [sq_nonneg (n : ℝ)]
  have e5 : (n : ℝ) ^ 2 * (n + 1) ≤ (c + n) * (d + n) * (n + 1) :=
    mul_le_mul_of_nonneg_right e3 (by positivity)
  nlinarith

/-- **`₂F₂(a, b; c, d; z)`** is the sum of its series for `c, d > 0`. -/
theorem hasSum_hyp2F2 (a b : ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (z : ℝ) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b /
      ((ascPochhammer ℝ n).eval c * (ascPochhammer ℝ n).eval d * (n ! : ℝ)) * z ^ n)
      (hyp2F2 a b c d z) :=
  (summable_norm_hyp2F2 a b hc hd z).of_norm.hasSum

/-- The series of `₁F₂(a; b, c; z)` converges absolutely for `b, c > 0`: its terms are those of
`₂F₂(a, 1; b, c; z)` divided by `n!`. -/
theorem summable_norm_hyp1F2 (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (z : ℝ) :
    Summable (fun n : ℕ => ‖(ascPochhammer ℝ n).eval a /
      ((ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c * (n ! : ℝ)) * z ^ n‖) := by
  refine (summable_norm_hyp2F2 a 1 hb hc z).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
  rw [ascPochhammer_eval_one, show (ascPochhammer ℝ n).eval a * (n ! : ℝ) /
      ((ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c * (n ! : ℝ)) * z ^ n =
      (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c *
        (n ! : ℝ)) * z ^ n * (n ! : ℝ) by ring, norm_mul _ (n ! : ℝ), Real.norm_natCast]
  exact le_mul_of_one_le_right (norm_nonneg _) (Nat.one_le_cast.2 n.factorial_pos)

/-- **`₁F₂(a; b, c; z)`** is the sum of its series for `b, c > 0`. -/
theorem hasSum_hyp1F2 (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (z : ℝ) :
    HasSum (fun n : ℕ => (ascPochhammer ℝ n).eval a /
      ((ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c * (n ! : ℝ)) * z ^ n)
      (hyp1F2 a b c z) :=
  (summable_norm_hyp1F2 a hb hc z).of_norm.hasSum

/-! ## The terminating `₂F₁` and the Laguerre polynomials -/

/-- **The terminating hypergeometric series** `₂F₁(−n, b; c; z) = ∑_{u ≤ n} (−n)ᵤ(b)ᵤ/((c)ᵤ u!) zᵘ`,
a polynomial in `z`. -/
def terminating2F1 (n : ℕ) (b c z : ℝ) : ℝ :=
  ∑ u ∈ range (n + 1), (ascPochhammer ℝ u).eval (-(n : ℝ)) * (ascPochhammer ℝ u).eval b /
    ((ascPochhammer ℝ u).eval c * (u ! : ℝ)) * z ^ u

/-- `(−n)ᵤ/u! = (−1)ᵘ C(n, u)` for `u ≤ n`. -/
theorem ascPochhammer_eval_neg_nat_div_factorial (n u : ℕ) :
    (ascPochhammer ℝ u).eval (-(n : ℝ)) / (u ! : ℝ) = (-1) ^ u * (n.choose u : ℝ) := by
  rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  have : (u ! : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **The terminating `₂F₁` as a binomial sum**:
`₂F₁(−n, b; c; z) = ∑_{u ≤ n} C(n, u) (−z)ᵘ (b)ᵤ/(c)ᵤ`. -/
theorem terminating2F1_eq_sum_choose (n : ℕ) (b c z : ℝ) :
    terminating2F1 n b c z = ∑ u ∈ range (n + 1), (n.choose u : ℝ) * (-z) ^ u *
      ((ascPochhammer ℝ u).eval b / (ascPochhammer ℝ u).eval c) := by
  refine sum_congr rfl fun u _ => ?_
  have e : ∀ A B C D : ℝ, A * B / (C * D) = A / D * (B / C) := fun A B C D => by
    rw [div_mul_div_comm, mul_comm D]
  rw [e, ascPochhammer_eval_neg_nat_div_factorial, neg_pow]
  ring

/-- The coefficients of `L_n^α`: `[L_n^α]ᵢ = (−1)ⁱ (α + i + 1)_{n−i}/((n − i)! i!)` for `i ≤ n`. -/
theorem coeff_generalizedLaguerre_of_le (α : ℝ) {n i : ℕ} (hi : i ≤ n) :
    (generalizedLaguerre α n).coeff i =
      (-1) ^ i * (ascPochhammer ℝ (n - i)).eval (α + 1 + i) / ((n - i)! * i ! : ℝ) := by
  rw [generalizedLaguerre, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  rw [ite_eq_left hi, ascPochhammer_eval_eq_prod_range, prod_Ico_eq_prod_range]
  congr 2
  refine prod_congr rfl fun l _ => ?_
  push_cast
  ring

/-- `L_n^α` has degree at most `n`. -/
theorem natDegree_generalizedLaguerre_le (α : ℝ) (n : ℕ) :
    (generalizedLaguerre α n).natDegree ≤ n := by
  rw [generalizedLaguerre]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hi))

/-- **The Laguerre polynomials against the rising factorials**: for `α > −1`,
`∑_{i ≤ n} [L_n^α]ᵢ (y)ᵢ wⁱ = (α + 1)_n/n! ₂F₁(−n, y; α + 1; w)`. -/
theorem sum_coeff_generalizedLaguerre_mul_ascPochhammer {α : ℝ} (hα : -1 < α) (n : ℕ)
    (y w : ℝ) :
    ∑ i ∈ range (n + 1), (generalizedLaguerre α n).coeff i * (ascPochhammer ℝ i).eval y * w ^ i =
      (ascPochhammer ℝ n).eval (α + 1) / (n ! : ℝ) * terminating2F1 n y (α + 1) w := by
  rw [terminating2F1, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have hP : (ascPochhammer ℝ n).eval (α + 1) =
      (ascPochhammer ℝ i).eval (α + 1) * (ascPochhammer ℝ (n - i)).eval (α + 1 + i) := by
    rw [← ascPochhammer_eval_add, Nat.add_sub_cancel' hin]
  rw [coeff_generalizedLaguerre_of_le α hin, hP,
    ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
  have h1 := (ascPochhammer_pos i (α + 1) (by linarith)).ne'
  have h2 : ((n - i)! : ℝ) ≠ 0 := by positivity
  have h3 : (i ! : ℝ) ≠ 0 := by positivity
  have h4 : (n ! : ℝ) ≠ 0 := by positivity
  have hd : (n.descFactorial i : ℝ) * ((n - i)! : ℝ) = (n ! : ℝ) := by
    rw [← Nat.factorial_mul_descFactorial hin]; push_cast; ring
  have h5 : (n.descFactorial i : ℝ) ≠ 0 := left_ne_zero_of_mul (hd ▸ h4)
  rw [← hd]
  field_simp

/-- **[MOS, p. 245]**, the Laplace transform of `u^λ L_n^α(u)`: for `z > 0`, `λ > −1`, `α > −1`,
`∫₀^∞ e^{−zu} u^λ L_n^α(u) du = Γ(λ + 1) Γ(α + n + 1)/(n! Γ(α + 1)) z^{−λ−1}
₂F₁(−n, λ + 1; α + 1; z⁻¹)`. -/
theorem integral_exp_neg_mul_rpow_mul_generalizedLaguerre {z lam α : ℝ} (hz : 0 < z)
    (hlam : -1 < lam) (hα : -1 < α) (n : ℕ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(z * u)) * u ^ lam * (generalizedLaguerre α n).eval u =
      Gamma (lam + 1) * Gamma (α + n + 1) / ((n ! : ℝ) * Gamma (α + 1)) * z ^ (-lam - 1) *
        terminating2F1 n (lam + 1) (α + 1) z⁻¹ := by
  have hint : ∀ i : ℕ, IntegrableOn (fun u : ℝ => Real.exp (-(z * u)) * u ^ lam * u ^ i)
      (Ioi 0) := fun i => by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := lam + i) (b := z)
      (by have := i.cast_nonneg (α := ℝ); linarith) one_pos hz
    refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu : (0 : ℝ) < u := hu
    simp only [Real.rpow_one]
    rw [Real.rpow_add hu, Real.rpow_natCast]
    ring_nf
  have hval : ∀ i : ℕ, ∫ u in Ioi (0 : ℝ), Real.exp (-(z * u)) * u ^ lam * u ^ i =
      Gamma (lam + 1) * (ascPochhammer ℝ i).eval (lam + 1) * z ^ (-lam - 1) * (z⁻¹) ^ i :=
      fun i => by
    have hs : 0 < lam + i + 1 := by have := i.cast_nonneg (α := ℝ); linarith
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hs hz
    have hG := Gamma_add_nat_eq_ascPochhammer_mul (x := lam + 1) (by linarith) i
    rw [show lam + 1 + i = lam + i + 1 by ring] at hG
    have hz' : (1 / z) ^ (lam + i + 1) = z ^ (-lam - 1) * (z⁻¹) ^ i := by
      rw [one_div, Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, inv_pow, ← Real.rpow_natCast z i,
        ← Real.rpow_neg hz.le, ← Real.rpow_add hz]
      congr 1
      ring
    have hl : ∫ u in Ioi (0 : ℝ), Real.exp (-(z * u)) * u ^ lam * u ^ i =
        ∫ u in Ioi (0 : ℝ), u ^ (lam + i + 1 - 1) * Real.exp (-(z * u)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu : (0 : ℝ) < u := hu
      rw [show lam + i + 1 - 1 = lam + i by ring, Real.rpow_add hu, Real.rpow_natCast]
      ring
    rw [hl, h, hz', hG]
    ring
  have hsplit : (fun u : ℝ => Real.exp (-(z * u)) * u ^ lam * (generalizedLaguerre α n).eval u) =
      fun u => ∑ i ∈ range (n + 1), (generalizedLaguerre α n).coeff i *
        (Real.exp (-(z * u)) * u ^ lam * u ^ i) := by
    funext u
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_generalizedLaguerre_le α n)), mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hsplit, integral_finsetSum _ fun i _ => (hint i).const_mul _]
  simp only [integral_const_mul, hval]
  have hS := sum_coeff_generalizedLaguerre_mul_ascPochhammer hα n (lam + 1) z⁻¹
  have hG := Gamma_add_nat_eq_ascPochhammer_mul (x := α + 1) (by linarith) n
  rw [show α + 1 + n = α + n + 1 by ring] at hG
  have hG1 := (Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne'
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  rw [hG, show Gamma (lam + 1) * ((ascPochhammer ℝ n).eval (α + 1) * Gamma (α + 1)) /
      ((n ! : ℝ) * Gamma (α + 1)) * z ^ (-lam - 1) * terminating2F1 n (lam + 1) (α + 1) z⁻¹ =
      Gamma (lam + 1) * z ^ (-lam - 1) * ((ascPochhammer ℝ n).eval (α + 1) / (n ! : ℝ) *
        terminating2F1 n (lam + 1) (α + 1) z⁻¹) by field_simp, ← hS, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-! ## A polynomial radial weight in the radial–angular series -/

/-- **A polynomial in `r²` splits the radial integral**: `∫₀^∞ e^{−r²/2} rᴺ q(r²) G(r) dr
= ∑ᵢ qᵢ ∫₀^∞ e^{−r²/2} r^{N+2i} G(r) dr` when each piece is integrable. -/
theorem integral_exp_mul_pow_mul_eval_mul {G : ℝ → ℝ} (N : ℕ) (q : ℝ[X])
    (hG : ∀ i : ℕ, IntegrableOn (fun r => Real.exp (-r ^ 2 / 2) * r ^ (N + 2 * i) * G r) (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N * q.eval (r ^ 2) * G r =
      ∑ i ∈ range (q.natDegree + 1),
        q.coeff i * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (N + 2 * i) * G r := by
  have h : (fun r : ℝ => Real.exp (-r ^ 2 / 2) * r ^ N * q.eval (r ^ 2) * G r) = fun r =>
      ∑ i ∈ range (q.natDegree + 1),
        q.coeff i * (Real.exp (-r ^ 2 / 2) * r ^ (N + 2 * i) * G r) := by
    funext r
    rw [eval_eq_sum_range, mul_sum, sum_mul]
    exact sum_congr rfl fun i _ => by rw [pow_add, pow_mul]; ring
  rw [h, integral_finsetSum _ fun i _ => (hG i).const_mul _]
  exact sum_congr rfl fun i _ => integral_const_mul _ _

/-- The radial moments against a polynomial in `r²`:
`∫₀^∞ e^{−r²/2} rᴺ q(r²) dr = ∑ᵢ qᵢ ∫₀^∞ e^{−r²/2} r^{N+2i} dr`. -/
theorem integral_exp_mul_pow_mul_eval (N : ℕ) (q : ℝ[X]) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N * q.eval (r ^ 2) =
      ∑ i ∈ range (q.natDegree + 1),
        q.coeff i * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (N + 2 * i) := by
  have h := integral_exp_mul_pow_mul_eval_mul (G := fun _ => 1) N q fun i => by
    simpa using integrableOn_exp_neg_sq_mul_pow_mul_cosh (N + 2 * i) 0
  simpa using h

/-- **The radial–angular series with a polynomial radial weight**: for `g` continuous with
`|g| ≤ 1` and `g(s) = ∑ₗ cₗ s^{2ℓ}`, `|cₗ| ≤ 1/(2ℓ)!`, and `F` integrable on `[−1, 1]`,
`∫₀^∞ e^{−r²/2} rᴺ q(r²) ∫_{−1}^{1} g(rρ√(1 − t²)) F(t) dt dr
  = ∑ₗ cₗ ρ^{2ℓ} (∫₀^∞ e^{−r²/2} r^{2ℓ+N} q(r²) dr) (∫_{−1}^{1} (1 − t²)^ℓ F(t) dt)`. -/
theorem hasSum_integral_Ioi_profile_series_eval {c : ℕ → ℝ}
    (hc : ∀ l, |c l| ≤ 1 / ((2 * l)! : ℝ)) {g : ℝ → ℝ} (hgc : Continuous g)
    (hg1 : ∀ s, |g s| ≤ 1) (hg : ∀ s, HasSum (fun l => c l * s ^ (2 * l)) (g s))
    {F : ℝ → ℝ} (hF : IntervalIntegrable F volume (-1) 1) (N : ℕ) (q : ℝ[X]) (ρ : ℝ) :
    HasSum (fun l => c l * ρ ^ (2 * l) *
        (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * l + N) * q.eval (r ^ 2)) *
        ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * F t)
      (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N * q.eval (r ^ 2) *
        ∫ t in (-1 : ℝ)..1, g (r * ρ * √(1 - t ^ 2)) * F t) := by
  have hS := hasSum_sum (s := range (q.natDegree + 1)) fun i _ =>
    (hasSum_integral_Ioi_profile_series hc hg hF (N + 2 * i) ρ).mul_left (q.coeff i)
  have hint : ∀ i : ℕ, IntegrableOn (fun r => Real.exp (-r ^ 2 / 2) * r ^ (N + 2 * i) *
      ∫ t in (-1 : ℝ)..1, g (r * ρ * √(1 - t ^ 2)) * F t) (Ioi 0) := fun i =>
    integrableOn_exp_mul_pow_mul_intervalIntegral (u := fun r t => g (r * ρ * √(1 - t ^ 2)))
      (by fun_prop) (fun r t _ => hg1 _) hF (N + 2 * i)
  rw [integral_exp_mul_pow_mul_eval_mul N q hint]
  refine hS.congr_fun fun l => ?_
  rw [integral_exp_mul_pow_mul_eval, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [show 2 * l + N + 2 * i = 2 * l + (N + 2 * i) by ring]
  ring

/-- `r ↦ e^{−r²/2} rᴺ q(r²) ∫_{−1}^{1} u(r, t) H(t) dt` is integrable on `(0, ∞)` for `u` continuous
with `|u| ≤ 1` on `ℝ × [−1, 1]` and `H` integrable on `[−1, 1]`. -/
theorem integrableOn_exp_mul_pow_mul_eval_mul_intervalIntegral {u : ℝ → ℝ → ℝ}
    (hu : Continuous (Function.uncurry u)) (hu1 : ∀ r t, t ∈ Icc (-1 : ℝ) 1 → |u r t| ≤ 1)
    {H : ℝ → ℝ} (hH : IntervalIntegrable H volume (-1) 1) (N : ℕ) (q : ℝ[X]) :
    IntegrableOn (fun r => Real.exp (-r ^ 2 / 2) * r ^ N * q.eval (r ^ 2) *
      ∫ t in (-1 : ℝ)..1, u r t * H t) (Ioi 0) := by
  have h : (fun r => Real.exp (-r ^ 2 / 2) * r ^ N * q.eval (r ^ 2) *
      ∫ t in (-1 : ℝ)..1, u r t * H t) = fun r => ∑ i ∈ range (q.natDegree + 1),
        q.coeff i * (Real.exp (-r ^ 2 / 2) * r ^ (N + 2 * i) *
          ∫ t in (-1 : ℝ)..1, u r t * H t) := by
    funext r
    rw [eval_eq_sum_range, mul_sum, sum_mul]
    exact sum_congr rfl fun i _ => by rw [pow_add, pow_mul]; ring
  rw [h]
  exact integrable_finsetSum _ fun i _ =>
    (integrableOn_exp_mul_pow_mul_intervalIntegral hu hu1 hH (N + 2 * i)).const_mul _

/-! ## The radial factor -/

/-- **The radial factor** `∑ᵢ qᵢ 2ⁱ (x)ᵢ` of a polynomial `q`: for `x = (N + 1)/2`,
`∫₀^∞ e^{−r²/2} rᴺ q(r²) dr` is `∫₀^∞ e^{−r²/2} rᴺ dr` times it. -/
def radialFactor (q : ℝ[X]) (x : ℝ) : ℝ :=
  ∑ i ∈ range (q.natDegree + 1), q.coeff i * 2 ^ i * (ascPochhammer ℝ i).eval x

/-- The radial factor summed over any range past the degree. -/
theorem radialFactor_eq_sum_range {q : ℝ[X]} {N : ℕ} (h : q.natDegree < N) (x : ℝ) :
    radialFactor q x = ∑ i ∈ range N, q.coeff i * 2 ^ i * (ascPochhammer ℝ i).eval x := by
  refine sum_subset (range_subset_range.2 h) fun i hi hni => ?_
  rw [coeff_eq_zero_of_natDegree_lt, zero_mul, zero_mul]
  simp only [Finset.mem_range] at hi hni
  omega

/-- The radial factor of `1` is `1`. -/
@[simp]
theorem radialFactor_one (x : ℝ) : radialFactor 1 x = 1 := by
  simp [radialFactor]

/-- The radial factor of `Xⁱ` is `2ⁱ (x)ᵢ`. -/
theorem radialFactor_X_pow (i : ℕ) (x : ℝ) :
    radialFactor (X ^ i) x = 2 ^ i * (ascPochhammer ℝ i).eval x := by
  rw [radialFactor_eq_sum_range (N := i + 1) (by rw [natDegree_X_pow]; omega)]
  simp only [coeff_X_pow]
  rw [sum_eq_single i (fun b _ hb => by simp [hb])
    (fun h => absurd (Finset.mem_range.2 i.lt_succ_self) h)]
  simp

/-- The radial factor of `2ᵖ p! L_p^α`, `H_{2p}` in Laguerre form. -/
def hermiteLaguerre (α : ℝ) (p : ℕ) : ℝ[X] := C (2 ^ p * (p ! : ℝ)) * generalizedLaguerre α p

/-- **The radial factor of the Laguerre polynomial** [MOS, p. 245] at `z = 1/2`: for `c > 0`,
`∑ᵢ [2ᵖ p! L_p^{c−1}]ᵢ 2ⁱ (x)ᵢ = 2ᵖ (c)_p ₂F₁(−p, x; c; 2)`. -/
theorem radialFactor_hermiteLaguerre {c : ℝ} (hc : 0 < c) (p : ℕ) (x : ℝ) :
    radialFactor (hermiteLaguerre (c - 1) p) x =
      2 ^ p * (ascPochhammer ℝ p).eval c * terminating2F1 p x c 2 := by
  have hdeg : (hermiteLaguerre (c - 1) p).natDegree < p + 1 :=
    Nat.lt_succ_of_le ((natDegree_C_mul_le _ _).trans (natDegree_generalizedLaguerre_le _ p))
  have hS := sum_coeff_generalizedLaguerre_mul_ascPochhammer (α := c - 1) (by linarith) p x 2
  rw [show c - 1 + 1 = c by ring] at hS
  rw [radialFactor_eq_sum_range hdeg]
  simp only [hermiteLaguerre, coeff_C_mul]
  have hp : (p ! : ℝ) ≠ 0 := by positivity
  have e : ∑ i ∈ range (p + 1), 2 ^ p * (p ! : ℝ) * (generalizedLaguerre (c - 1) p).coeff i *
      2 ^ i * (ascPochhammer ℝ i).eval x = 2 ^ p * (p ! : ℝ) * ∑ i ∈ range (p + 1),
        (generalizedLaguerre (c - 1) p).coeff i * (ascPochhammer ℝ i).eval x * 2 ^ i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e, hS]
  field_simp

/-- **The Laguerre factor against a Kummer series**: for `b, c > 0`,
`∑ₙ [∑ᵢ (2ᵖ p! L_p^{c−1})ᵢ 2ⁱ (n + c)ᵢ] (a)ₙ/((b)ₙ n!) zⁿ
  = 2ᵖ (c)_p ∑_{u ≤ p} C(p, u) (−2)ᵘ ₂F₂(c + u, a; c, b; z)`. -/
theorem hasSum_radialFactor_hermiteLaguerre_mul {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (p : ℕ)
    (a z : ℝ) :
    HasSum (fun n : ℕ => radialFactor (hermiteLaguerre (c - 1) p) (n + c) *
        ((ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n ! : ℝ)) * z ^ n))
      (2 ^ p * (ascPochhammer ℝ p).eval c * ∑ u ∈ range (p + 1),
        (p.choose u : ℝ) * (-2) ^ u * hyp2F2 (c + u) a c b z) := by
  rw [mul_sum]
  have hS : HasSum (fun n : ℕ => ∑ u ∈ range (p + 1), 2 ^ p * (ascPochhammer ℝ p).eval c *
      ((p.choose u : ℝ) * (-2) ^ u) * ((ascPochhammer ℝ n).eval (c + u) *
        (ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval c * (ascPochhammer ℝ n).eval b *
          (n ! : ℝ)) * z ^ n))
      (∑ u ∈ range (p + 1), 2 ^ p * (ascPochhammer ℝ p).eval c *
        ((p.choose u : ℝ) * (-2) ^ u) * hyp2F2 (c + u) a c b z) :=
    hasSum_sum fun u _ => (hasSum_hyp2F2 (c + u) a hc hb z).mul_left _
  rw [show ∑ u ∈ range (p + 1), 2 ^ p * (ascPochhammer ℝ p).eval c *
      ((p.choose u : ℝ) * (-2) ^ u * hyp2F2 (c + u) a c b z) = ∑ u ∈ range (p + 1),
        2 ^ p * (ascPochhammer ℝ p).eval c * ((p.choose u : ℝ) * (-2) ^ u) *
          hyp2F2 (c + u) a c b z from sum_congr rfl fun u _ => by ring]
  refine hS.congr_fun fun n => ?_
  rw [radialFactor_hermiteLaguerre hc, terminating2F1_eq_sum_choose, mul_sum, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  have h : (ascPochhammer ℝ n).eval c * (ascPochhammer ℝ u).eval (c + n) =
      (ascPochhammer ℝ u).eval c * (ascPochhammer ℝ n).eval (c + u) := by
    rw [← ascPochhammer_eval_add, ← ascPochhammer_eval_add, add_comm]
  rw [show (n : ℝ) + c = c + n by ring]
  have h1 := (ascPochhammer_pos n c hc).ne'
  have h2 := (ascPochhammer_pos u c hc).ne'
  have h3 := (ascPochhammer_pos n b hb).ne'
  have h4 : (n ! : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination ((ascPochhammer ℝ p).eval c * (p.choose u : ℝ) *
    (ascPochhammer ℝ n).eval a * z ^ n) * h

/-! ## The `cos` integral on `[−1, 1]` -/

/-- **The `cos` integral against the Gegenbauer weight**: for `β > −1`,
`∫_{−1}^{1} cos(a√(1 − t²)) (1 − t²)^β dt = √π Γ(β + 1)/Γ(β + 3/2) ₁F₂(β + 1; 1/2, β + 3/2; −a²/4)`,
the `cos` series integrated term by term against `∫_{−1}^{1} (1 − t²)^{β+ℓ} dt
= √π Γ(β + ℓ + 1)/Γ(β + ℓ + 3/2)`. -/
theorem integral_cos_mul_sqrt_one_sub_sq_mul_rpow {β : ℝ} (hβ : -1 < β) (a : ℝ) :
    ∫ t in (-1 : ℝ)..1, Real.cos (a * √(1 - t ^ 2)) * (1 - t ^ 2) ^ β =
      √π * Gamma (β + 1) / Gamma (β + 3 / 2) * hyp1F2 (β + 1) (1 / 2) (β + 3 / 2) (-a ^ 2 / 4) := by
  have hS := hasSum_intervalIntegral_profile_series (c := fun l => (-1) ^ l / ((2 * l)! : ℝ))
    (fun l => by rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast])
    (fun s => (Real.hasSum_cos s).congr_fun fun l => by ring)
    (intervalIntegrable_gegenbauerWeight hβ) a
  have hβ1 : 0 < β + 1 := by linarith
  have hG1 := (Gamma_pos_of_pos hβ1).ne'
  have hG2 := (Gamma_pos_of_pos (by linarith : 0 < β + 3 / 2)).ne'
  have hT := (hasSum_hyp1F2 (β + 1) (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 < β + 3 / 2)
    (-a ^ 2 / 4)).mul_left (√π * Gamma (β + 1) / Gamma (β + 3 / 2))
  refine hS.unique (hT.congr_fun fun l => ?_)
  have hw : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * (1 - t ^ 2) ^ β =
      √π * Gamma (β + l + 1) / Gamma (β + l + 3 / 2) := by
    have h := integral_gegenbauerWeight (μ := β + l + 1 / 2)
      (by have := l.cast_nonneg (α := ℝ); linarith)
    rw [show β + l + 1 / 2 - 1 / 2 = β + l by ring, show β + l + 1 / 2 + 1 / 2 = β + l + 1 by ring,
      show β + l + 1 / 2 + 1 = β + l + 3 / 2 by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [mul_comm, rpow_mul_pow_eq_rpow_add_of_nonneg h0 hβ]
  have e1 := Gamma_add_nat_eq_ascPochhammer_mul hβ1 l
  have e2 := Gamma_add_nat_eq_ascPochhammer_mul (x := β + 3 / 2) (by linarith) l
  rw [show β + 1 + l = β + l + 1 by ring] at e1
  rw [show β + 3 / 2 + l = β + l + 3 / 2 by ring] at e2
  have hf := factorial_two_mul_eq l
  have hp1 := (ascPochhammer_pos l (1 / 2 : ℝ) (by norm_num)).ne'
  have hp2 := (ascPochhammer_pos l (β + 3 / 2) (by linarith)).ne'
  have hl : (l ! : ℝ) ≠ 0 := by positivity
  rw [hw, e1, e2, hf, show (-a ^ 2 / 4) ^ l = (-1) ^ l * a ^ (2 * l) / 4 ^ l by
    rw [pow_mul, div_pow, neg_pow]]
  field_simp

/-! ## Three classical identities -/

/-- **The terminating series**: for `a = −n` the series `∑ᵤ (−n)ᵤ(b)ᵤ/((c)ᵤ u!) zᵘ` of `₂F₁`
stops at `u = n`, its sum is the polynomial `terminating2F1 n b c z`. -/
theorem hasSum_terminating2F1 (n : ℕ) (b c z : ℝ) :
    HasSum (fun u : ℕ => (ascPochhammer ℝ u).eval (-(n : ℝ)) * (ascPochhammer ℝ u).eval b /
      ((ascPochhammer ℝ u).eval c * (u ! : ℝ)) * z ^ u) (terminating2F1 n b c z) :=
  hasSum_sum_of_ne_finset_zero fun u hu => by
    rw [ascPochhammer_eval_neg_natCast_of_lt (by simpa using hu)]
    simp

/-- **The rising factorial** `(α)_ℓ = α(α + 1)⋯(α + ℓ − 1) = Γ(α + ℓ)/Γ(α)`, `α > 0`. -/
theorem ascPochhammer_eval_eq_Gamma_div {α : ℝ} (hα : 0 < α) (l : ℕ) :
    (ascPochhammer ℝ l).eval α = ∏ i ∈ range l, (α + i) ∧
      (ascPochhammer ℝ l).eval α = Gamma (α + l) / Gamma α := by
  refine ⟨ascPochhammer_eval_eq_prod_range l α, ?_⟩
  rw [Gamma_add_nat_eq_ascPochhammer_mul hα, mul_div_cancel_right₀ _ (Gamma_pos_of_pos hα).ne']

/-- **Legendre's duplication formula** `Γ(2z) = π^{−1/2} 2^{2z−1} Γ(z) Γ(z + 1/2)`. -/
theorem Gamma_two_mul_eq (z : ℝ) :
    Gamma (2 * z) = π ^ (-(1 / 2 : ℝ)) * 2 ^ (2 * z - 1) * Gamma z * Gamma (z + 1 / 2) := by
  rw [mul_assoc _ (Gamma z), Real.Gamma_mul_Gamma_add_half, Real.sqrt_eq_rpow]
  have h1 : (2 : ℝ) ^ (2 * z - 1) * 2 ^ (1 - 2 * z) = 1 := by
    rw [← Real.rpow_add two_pos]; norm_num
  have h2 : π ^ (-(1 / 2 : ℝ)) * π ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add pi_pos]; norm_num
  linear_combination (-(Gamma (2 * z))) * (π ^ (-(1 / 2 : ℝ)) * π ^ (1 / 2 : ℝ)) * h1 -
    Gamma (2 * z) * h2

end ClassicalAnalysis
