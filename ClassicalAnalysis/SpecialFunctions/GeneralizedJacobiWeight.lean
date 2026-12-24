/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.GeneralizedGegenbauer
public import ClassicalAnalysis.SpecialFunctions.RadialHermiteGegenbauer

/-!
# The generalized Jacobi weight `(1 + r)^α (1 − r)^β |r|^{m−1}`, Atia's polynomials and the
shifted Jacobi polynomials

Clifford-free.

* `gjWeight α β m` — the weight `(1 + r)^α (1 − r)^β |r|^{m−1}` on `[−1, 1]`, `α, β > −1`, of
  Vanlessen's class of generalized Jacobi weights (`gjWeight_eq_vanlessen`); `gjPolynomial` — its
  monic orthogonal polynomials, Gram–Schmidt on `1, r, r², …` (`isMonicOrthogonal_gjPolynomial`), with
  `p₀ = 1`, `p₁ = r − N(1)/N(0)` and `p₂` in the moments `N(n) = ∫_{−1}^{1} rⁿ w(r) dr`
  (`gjPolynomial_one`, `gjPolynomial_two`).
* For `α = β` they are the generalized Gegenbauer polynomials `S_n^{(α, m/2−1)}`, `m ≥ 2`
  (`gjPolynomial_eq_generalizedGegenbauer`).
* `atiaPolynomial α μ` — **Atia's polynomials** (2000): the monic polynomials of the three-term
  recurrence with Atia's coefficients `β_n`, `γ_n`; for `α > −1`, `μ < 1`, `2α + 1 − μ ≠ 0` they are
  orthogonal on `[−1, 1]` for `|x|^{−μ}(1 + x)^α (1 − x)^{α+1}` (`isMonicOrthogonal_atiaPolynomial`).
  The proof: the weight is `(1 − x)` times the generalized Gegenbauer weight at `γ = −(μ + 1)/2`, and
  `(x − 1) Pₙ = S_{n+1} − qₙ Sₙ` with `qₙ = S_{n+1}(1)/Sₙ(1)` (Christoffel's kernel polynomials),
  which is checked against Atia's coefficients through the recurrence of `Sₙ`. For `μ = 1 − m`
  they are the `gjPolynomial` with `β = α + 1` (`gjPolynomial_eq_atiaPolynomial`), and the first
  ones, `atiaPolynomial_one_sub_one`–`atiaPolynomial_one_sub_five`, are [BDeSS04d, §5]'s list.
* The shifted Jacobi polynomials `P_n^{(α,m−1)}(2r − 1)`: their orthogonality on `[0, 1]` for
  `(1 − r)^α r^{m−1}` with the norm (`integral_shiftedJacobi_mul`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Set MeasureTheory

namespace ClassicalAnalysis

variable {α β : ℝ}

/-! ### The generalized Jacobi weight -/

/-- **The weight** `(1 + r)^α (1 − r)^β |r|^{m−1}`. -/
def gjWeight (α β : ℝ) (m : ℕ) (r : ℝ) : ℝ := (1 + r) ^ α * (1 - r) ^ β * |r| ^ (m - 1)

/-- **Vanlessen's generalized Jacobi weight** `(1 − x)^a (1 + x)^b h(x) ∏ |x − x_ν|^{2λ_ν}`, with
`n₀` points `x_ν` and exponents `λ_ν`. -/
def vanlessenWeight (a b : ℝ) (h : ℝ → ℝ) {n₀ : ℕ} (xν lν : Fin n₀ → ℝ) (x : ℝ) : ℝ :=
  (1 - x) ^ a * (1 + x) ^ b * h x * ∏ ν, |x - xν ν| ^ (2 * lν ν)

/-- `(1 + x)^α (1 − x)^β |x|^{m−1}` is Vanlessen's weight with `n₀ = 1`, `x₁ = 0`, `2λ₁ = m − 1`,
`h = 1`, and `α`, `β` switched. -/
theorem gjWeight_eq_vanlessen (α β : ℝ) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    gjWeight α β m x = vanlessenWeight β α (fun _ => 1) (n₀ := 1) (fun _ => 0)
      (fun _ => ((m : ℝ) - 1) / 2) x := by
  rw [gjWeight, vanlessenWeight, Fin.prod_univ_one, sub_zero,
    show 2 * (((m : ℝ) - 1) / 2) = ((m - 1 : ℕ) : ℝ) by push_cast [Nat.cast_sub hm]; ring,
    Real.rpow_natCast]
  ring

private theorem gjWeight_nonneg (α β : ℝ) (m : ℕ) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    0 ≤ gjWeight α β m r := by
  have h1 : 0 ≤ 1 + r := by linarith [hr.1]
  have h2 : 0 ≤ 1 - r := by linarith [hr.2]
  unfold gjWeight
  positivity

private theorem gjWeight_pos (α β : ℝ) (m : ℕ) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (hr0 : r ≠ 0) :
    0 < gjWeight α β m r := by
  have h1 : 0 < 1 + r := by linarith [hr.1]
  have h2 : 0 < 1 - r := by linarith [hr.2]
  have h3 : 0 < |r| := abs_pos.2 hr0
  unfold gjWeight
  positivity

theorem intervalIntegrable_gjWeight (hα : -1 < α) (hβ : -1 < β) (m : ℕ) :
    IntervalIntegrable (gjWeight α β m) volume (-1) 1 := by
  have h := intervalIntegrable_jacobiWeight_mul hβ hα (F := fun r : ℝ => |r| ^ (m - 1))
    (by fun_prop)
  refine h.congr fun r _ => ?_
  simp only [gjWeight]
  ring

/-- The form `⟨f, g⟩ = ∫_{−1}^{1} f(r) (1 + r)^α (1 − r)^β |r|^{m−1} g(r) dr`. -/
def gjForm (hα : -1 < α) (hβ : -1 < β) (m : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
  weightForm (intervalIntegrable_gjWeight hα hβ m)

private theorem gjForm_pos (hα : -1 < α) (hβ : -1 < β) (m : ℕ) {p : ℝ[X]} (hp : p ≠ 0) :
    0 < gjForm hα hβ m p p :=
  weightForm_pos _ (fun _ hr => gjWeight_nonneg α β m hr) (fun _ hr hr0 => gjWeight_pos α β m hr hr0) hp

/-- **The generalized Clifford–Jacobi polynomials on the line**: Gram–Schmidt on `1, r, r², …`
for `gjForm`. -/
def gjPolynomial (hα : -1 < α) (hβ : -1 < β) (m : ℕ) : ℕ → ℝ[X] :=
  gramSchmidtMonic (gjForm hα hβ m)

/-- **Existence**: the Gram–Schmidt polynomials are monic orthogonal for the weight. -/
theorem isMonicOrthogonal_gjPolynomial (hα : -1 < α) (hβ : -1 < β) (m : ℕ) :
    IsMonicOrthogonal (gjForm hα hβ m) (gjPolynomial hα hβ m) :=
  isMonicOrthogonal_gramSchmidtMonic (weightForm_comm _) fun _ hp => gjForm_pos hα hβ m hp

/-- The moments `N(n) = ∫_{−1}^{1} rⁿ (1 + r)^α (1 − r)^β |r|^{m−1} dr`. -/
def gjMoment (α β : ℝ) (m n : ℕ) : ℝ := ∫ r in (-1 : ℝ)..1, r ^ n * gjWeight α β m r

private theorem gjForm_X_pow (hα : -1 < α) (hβ : -1 < β) (m i j : ℕ) :
    gjForm hα hβ m (X ^ i) (X ^ j) = gjMoment α β m (i + j) := by
  rw [gjForm, weightForm_apply, gjMoment]
  congr 1
  funext r
  simp only [eval_pow, eval_X]
  ring

private theorem gjMoment_zero_pos (hα : -1 < α) (hβ : -1 < β) (m : ℕ) : 0 < gjMoment α β m 0 := by
  have := gjForm_pos hα hβ m (p := 1) one_ne_zero
  rwa [show (1 : ℝ[X]) = X ^ 0 by simp, gjForm_X_pow] at this

theorem gjPolynomial_zero (hα : -1 < α) (hβ : -1 < β) (m : ℕ) : gjPolynomial hα hβ m 0 = 1 :=
  (isMonicOrthogonal_gjPolynomial hα hβ m).eq_one_zero

private theorem gjForm_comm (hα : -1 < α) (hβ : -1 < β) (m : ℕ) (p q : ℝ[X]) :
    gjForm hα hβ m p q = gjForm hα hβ m q p :=
  weightForm_comm _ p q

private theorem gjForm_lin (hα : -1 < α) (hβ : -1 < β) (m : ℕ) (c : ℝ) (j : ℕ) :
    gjForm hα hβ m (X - C c) (X ^ j) = gjMoment α β m (1 + j) - c * gjMoment α β m j := by
  rw [show X - C c = X ^ 1 - C c * X ^ 0 by simp, map_sub, LinearMap.sub_apply, apply_C_mul_left,
    gjForm_X_pow, gjForm_X_pow, zero_add]

private theorem gjForm_quad (hα : -1 < α) (hβ : -1 < β) (m : ℕ) (c e : ℝ) (j : ℕ) :
    gjForm hα hβ m (X ^ 2 - C c * X - C e) (X ^ j) =
      gjMoment α β m (2 + j) - c * gjMoment α β m (1 + j) - e * gjMoment α β m j := by
  rw [show X ^ 2 - C c * X - C e = X ^ 2 - C c * X ^ 1 - C e * X ^ 0 by simp, map_sub, map_sub,
    LinearMap.sub_apply, LinearMap.sub_apply, apply_C_mul_left, apply_C_mul_left, gjForm_X_pow,
    gjForm_X_pow, gjForm_X_pow, zero_add]

private theorem gjForm_C_mul_right (hα : -1 < α) (hβ : -1 < β) (m : ℕ) (a : ℝ) (p q : ℝ[X]) :
    gjForm hα hβ m p (C a * q) = a * gjForm hα hβ m p q := by
  rw [gjForm_comm, apply_C_mul_left, gjForm_comm]

private theorem gjForm_lin_X (hα : -1 < α) (hβ : -1 < β) (m : ℕ) (c : ℝ) :
    gjForm hα hβ m (X - C c) X = gjMoment α β m 2 - c * gjMoment α β m 1 := by
  simpa using gjForm_lin hα hβ m c 1

private theorem gjForm_lin_one (hα : -1 < α) (hβ : -1 < β) (m : ℕ) (c : ℝ) :
    gjForm hα hβ m (X - C c) 1 = gjMoment α β m 1 - c * gjMoment α β m 0 := by
  simpa using gjForm_lin hα hβ m c 0

private theorem gjForm_quad_X (hα : -1 < α) (hβ : -1 < β) (m : ℕ) (c e : ℝ) :
    gjForm hα hβ m (X ^ 2 - C c * X - C e) X =
      gjMoment α β m 3 - c * gjMoment α β m 2 - e * gjMoment α β m 1 := by
  simpa using gjForm_quad hα hβ m c e 1

private theorem gjForm_quad_one (hα : -1 < α) (hβ : -1 < β) (m : ℕ) (c e : ℝ) :
    gjForm hα hβ m (X ^ 2 - C c * X - C e) 1 =
      gjMoment α β m 2 - c * gjMoment α β m 1 - e * gjMoment α β m 0 := by
  simpa using gjForm_quad hα hβ m c e 0

/-- `p₁(r) = r − N(1)/N(0)`. -/
theorem gjPolynomial_one (hα : -1 < α) (hβ : -1 < β) (m : ℕ) :
    gjPolynomial hα hβ m 1 = X - C (gjMoment α β m 1 / gjMoment α β m 0) := by
  have hφ := isMonicOrthogonal_gjPolynomial hα hβ m
  have hN0 := gjMoment_zero_pos hα hβ m
  rw [← sub_eq_zero]
  refine hφ.eq_zero_of_forall_apply (fun _ hp => gjForm_pos hα hβ m hp) (n := 0) ?_ fun k hk => ?_
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hN' : 1 ≤ N := by exact_mod_cast hN
    rcases hN'.eq_or_lt with rfl | hlt
    · rw [coeff_sub, hφ.coeff_self]
      simp [coeff_X]
    · rw [coeff_sub, hφ.coeff_eq_zero hlt]
      simp [coeff_X, coeff_C, show (1 : ℕ) ≠ N by omega, show N ≠ 0 by omega]
  · obtain rfl : k = 0 := by omega
    rw [map_sub, LinearMap.sub_apply, hφ.2.2 1 0 one_ne_zero, gjPolynomial_zero, gjForm_lin_one]
    field_simp
    ring

/-- `p₂(r) = r² − (N(3)N(0) − N(1)N(2))/(N(2)N(0) − N(1)²) r − N(2)/N(0)
+ (N(3)N(0) − N(1)N(2))/(N(2)N(0) − N(1)²) N(1)/N(0)`. -/
theorem gjPolynomial_two (hα : -1 < α) (hβ : -1 < β) (m : ℕ) :
    gjPolynomial hα hβ m 2 = X ^ 2 -
      C ((gjMoment α β m 3 * gjMoment α β m 0 - gjMoment α β m 1 * gjMoment α β m 2) /
        (gjMoment α β m 2 * gjMoment α β m 0 - gjMoment α β m 1 ^ 2)) * X -
      C (gjMoment α β m 2 / gjMoment α β m 0) +
      C ((gjMoment α β m 3 * gjMoment α β m 0 - gjMoment α β m 1 * gjMoment α β m 2) /
        (gjMoment α β m 2 * gjMoment α β m 0 - gjMoment α β m 1 ^ 2) *
          (gjMoment α β m 1 / gjMoment α β m 0)) := by
  have hφ := isMonicOrthogonal_gjPolynomial hα hβ m
  set N : ℕ → ℝ := gjMoment α β m with hN
  have hN0 : 0 < N 0 := gjMoment_zero_pos hα hβ m
  set c := (N 3 * N 0 - N 1 * N 2) / (N 2 * N 0 - N 1 ^ 2)
  set e := N 2 / N 0 - c * (N 1 / N 0)
  have hQ : X ^ 2 - C c * X - C (N 2 / N 0) + C (c * (N 1 / N 0)) = X ^ 2 - C c * X - C e := by
    simp only [e, map_sub]; ring
  have hD : N 2 * N 0 - N 1 ^ 2 ≠ 0 := by
    have hpos := gjForm_pos hα hβ m (p := X - C (N 1 / N 0)) (X_sub_C_ne_zero _)
    have e1 : gjForm hα hβ m (X - C (N 1 / N 0)) (X - C (N 1 / N 0)) =
        N 2 - N 1 ^ 2 / N 0 := by
      nth_rewrite 2 [show X - C (N 1 / N 0) = X - C (N 1 / N 0) * 1 by ring]
      rw [map_sub, gjForm_C_mul_right, gjForm_lin_X, gjForm_lin_one]
      field_simp
      ring
    have h2 : 0 < N 2 - N 1 ^ 2 / N 0 := e1 ▸ hpos
    have h3 := mul_pos h2 hN0
    rw [sub_mul, div_mul_cancel₀ _ hN0.ne'] at h3
    exact h3.ne'
  rw [hQ, ← sub_eq_zero]
  have hdeg : (gjPolynomial hα hβ m 2 - (X ^ 2 - C c * X - C e)).natDegree ≤ 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro M hM
    have hM' : 2 ≤ M := by exact_mod_cast hM
    rcases hM'.eq_or_lt with rfl | hlt
    · rw [coeff_sub, hφ.coeff_self]; simp
    · rw [coeff_sub, hφ.coeff_eq_zero hlt]
      simp [coeff_X, coeff_C, coeff_X_pow, show M ≠ 2 by omega, show (1 : ℕ) ≠ M by omega,
        show M ≠ 0 by omega]
  have hD' : N 0 * N 2 - N 1 ^ 2 ≠ 0 := by intro h; exact hD (by linarith)
  have o0 : gjForm hα hβ m (X ^ 2 - C c * X - C e) 1 = 0 := by
    rw [gjForm_quad_one]
    simp only [e, c, ← hN]
    field_simp
    ring
  have o1 : gjForm hα hβ m (X ^ 2 - C c * X - C e) X = 0 := by
    rw [gjForm_quad_X]
    simp only [e, c, ← hN]
    field_simp
    ring
  refine hφ.eq_zero_of_forall_apply (fun _ hp => gjForm_pos hα hβ m hp) hdeg fun k hk => ?_
  rw [map_sub, LinearMap.sub_apply, hφ.2.2 2 k (by omega), zero_sub, neg_eq_zero]
  interval_cases k
  · rw [gjPolynomial_zero, o0]
  · rw [gjPolynomial_one, ← hN, (gjForm hα hβ m (X ^ 2 - C c * X - C e)).map_sub,
      show C (N 1 / N 0) = C (N 1 / N 0) * (1 : ℝ[X]) by ring, gjForm_C_mul_right, o1, o0]
    ring

/-! ### `α = β`: the generalized Gegenbauer polynomials -/

/-- For `α = β` and `m ≥ 1` the weight is the generalized Gegenbauer weight at `γ = m/2 − 1`. -/
private theorem gjWeight_self (α : ℝ) {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    gjWeight α α m r = ggWeight α ((m : ℝ) / 2 - 1) r := by
  have h1 : 0 ≤ 1 + r := by linarith [hr.1]
  have h2 : 0 ≤ 1 - r := by linarith [hr.2]
  rw [gjWeight, ggWeight, ← Real.mul_rpow h1 h2, show (1 + r) * (1 - r) = 1 - r ^ 2 by ring,
    show 2 * ((m : ℝ) / 2 - 1) + 1 = ((m - 1 : ℕ) : ℝ) by push_cast [Nat.cast_sub hm]; ring,
    Real.rpow_natCast]

/-- **The generalized Clifford–Gegenbauer polynomials on the line**: for `α > −1` and `m ≥ 2`, the
Gram–Schmidt polynomials of `(1 − r²)^α |r|^{m−1}` are the generalized Gegenbauer polynomials
`S_n^{(α, m/2−1)}`. -/
theorem gjPolynomial_eq_generalizedGegenbauer (hα : -1 < α) {m : ℕ} (hm : 2 ≤ m) :
    gjPolynomial hα hα m = generalizedGegenbauer α ((m : ℝ) / 2 - 1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hγ : -1 < (m : ℝ) / 2 - 1 := by linarith
  have hc : α + ((m : ℝ) / 2 - 1) + 1 ≠ 0 := by linarith
  have hform : gjForm hα hα m = ggForm hα hγ :=
    weightForm_congr _ _ fun r hr => gjWeight_self α (by omega) hr
  have hS := isMonicOrthogonal_generalizedGegenbauer hα hγ hc
  rw [← hform] at hS
  exact (isMonicOrthogonal_gjPolynomial hα hα m).eq_of_isMonicOrthogonal hS (weightForm_comm _)
    fun _ hp => gjForm_pos hα hα m hp

/-! ### The shifted Jacobi polynomials on `[0, 1]` -/

/-- **The orthogonality of the shifted Jacobi polynomials**: for `α > −1` and `m ≥ 1`,
`∫₀¹ P_n^{(α,m−1)}(2r − 1) P_{n'}^{(α,m−1)}(2r − 1) (1 − r)^α r^{m−1} dr =
Γ(α + n + 1) Γ(m + n)/(n! Γ(α + n + m)(α + 2n + m)) δ_{n,n'}`. -/
theorem integral_shiftedJacobi_mul (hα : -1 < α) {m : ℕ} (hm : 1 ≤ m) (n n' : ℕ) :
    ∫ r in (0 : ℝ)..1, (jacobiP n α ((m : ℝ) - 1)).eval (2 * r - 1) *
        (jacobiP n' α ((m : ℝ) - 1)).eval (2 * r - 1) * ((1 - r) ^ α * r ^ (m - 1)) =
      if n = n' then Real.Gamma (α + n + 1) * Real.Gamma (m + n) /
        (n.factorial * Real.Gamma (α + n + m) * (α + 2 * n + m)) else 0 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : -1 < (m : ℝ) - 1 := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := integral_jacobiP_mul_jacobiP_eq hα hb (n := n) (by linarith) n'
  have hsub := intervalIntegral.integral_comp_mul_sub (a := 0) (b := 1)
    (fun t : ℝ => (jacobiP n α ((m : ℝ) - 1)).eval t * (jacobiP n' α ((m : ℝ) - 1)).eval t *
      ((1 - t) ^ α * (1 + t) ^ ((m : ℝ) - 1))) (two_ne_zero' ℝ) 1
  simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hsub
  rw [h] at hsub
  have hcongr : ∫ r in (0 : ℝ)..1, (jacobiP n α ((m : ℝ) - 1)).eval (2 * r - 1) *
      (jacobiP n' α ((m : ℝ) - 1)).eval (2 * r - 1) * ((1 - (2 * r - 1)) ^ α *
        (1 + (2 * r - 1)) ^ ((m : ℝ) - 1)) = 2 ^ (α + (m - 1)) * ∫ r in (0 : ℝ)..1,
          (jacobiP n α ((m : ℝ) - 1)).eval (2 * r - 1) *
            (jacobiP n' α ((m : ℝ) - 1)).eval (2 * r - 1) * ((1 - r) ^ α * r ^ (m - 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le zero_le_one] at hr
    rw [show 1 - (2 * r - 1) = 2 * (1 - r) by ring, show 1 + (2 * r - 1) = 2 * r by ring,
      Real.mul_rpow (by norm_num) (by linarith [hr.2]), Real.mul_rpow (by norm_num) hr.1,
      Real.rpow_add (by norm_num), show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by
        push_cast [Nat.cast_sub hm]; ring, Real.rpow_natCast, Real.rpow_natCast]
    ring
  rw [hcongr] at hsub
  have h2 : (2 : ℝ) ^ (α + ((m : ℝ) - 1)) ≠ 0 := by positivity
  have hI : ∫ r in (0 : ℝ)..1, (jacobiP n α ((m : ℝ) - 1)).eval (2 * r - 1) *
      (jacobiP n' α ((m : ℝ) - 1)).eval (2 * r - 1) * ((1 - r) ^ α * r ^ (m - 1)) =
        (2 : ℝ)⁻¹ * (if n = n' then Real.Gamma (α + n + 1) * Real.Gamma ((m : ℝ) - 1 + n + 1) /
          (n.factorial * Real.Gamma (α + ((m : ℝ) - 1) + n + 1)) *
            (2 ^ (α + ((m : ℝ) - 1) + 1) / (α + ((m : ℝ) - 1) + 2 * n + 1)) else 0) /
          2 ^ (α + (m - 1)) := by
    rw [← hsub]; field_simp
  rw [hI]
  split_ifs
  · rw [show (m : ℝ) - 1 + n + 1 = m + n by ring, show α + ((m : ℝ) - 1) + n + 1 = α + n + m by ring,
      show α + ((m : ℝ) - 1) + 2 * n + 1 = α + 2 * n + m by ring,
      show α + ((m : ℝ) - 1) + 1 = (α + (m - 1)) + 1 by ring, Real.rpow_add_one (by norm_num)]
    field_simp
  · simp

/-! ### Atia's polynomials -/

/-- **Atia's coefficients** `β₀ = −(μ − 1)/(μ − 2α − 3)` and
`β_{n+1} = (−1)ⁿ (μ(μ − 2n − 2α − 4) + (−1)^{n+1}(2α + 1))/((2n + 2α + 3 − μ)(2n + 2α + 5 − μ))`. -/
def atiaBeta (α μ : ℝ) : ℕ → ℝ
  | 0 => -(μ - 1) / (μ - 2 * α - 3)
  | n + 1 => (-1) ^ n * (μ * (μ - 2 * n - 2 * α - 4) + (-1) ^ (n + 1) * (2 * α + 1)) /
      ((2 * n + 2 * α + 3 - μ) * (2 * n + 2 * α + 5 - μ))

/-- **Atia's coefficients** `γ_{n+1}`: `γ_{2k+1} = 2(k + α + 1)(2k + 1 − μ)/(4k + 2α + 3 − μ)²` and
`γ_{2k+2} = (2k + 2)(2k + 2α + 3 − μ)/(4k + 2α + 5 − μ)²`. -/
def atiaGamma (α μ : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then
    2 * ((n / 2 : ℕ) + α + 1) * (2 * (n / 2 : ℕ) + 1 - μ) / (4 * (n / 2 : ℕ) + 2 * α + 3 - μ) ^ 2
  else
    (2 * (n / 2 : ℕ) + 2) * (2 * (n / 2 : ℕ) + 2 * α + 3 - μ) / (4 * (n / 2 : ℕ) + 2 * α + 5 - μ) ^ 2

private theorem atiaGamma_two_mul (α μ : ℝ) (k : ℕ) :
    atiaGamma α μ (2 * k) = 2 * (k + α + 1) * (2 * k + 1 - μ) / (4 * k + 2 * α + 3 - μ) ^ 2 := by
  rw [atiaGamma, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), show 2 * k / 2 = k by omega]

private theorem atiaGamma_two_mul_add_one (α μ : ℝ) (k : ℕ) :
    atiaGamma α μ (2 * k + 1) = (2 * k + 2) * (2 * k + 2 * α + 3 - μ) / (4 * k + 2 * α + 5 - μ) ^ 2 := by
  rw [atiaGamma, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    show (2 * k + 1) / 2 = k by omega]

/-- **Atia's monic polynomials** `P_n^{(α,α+1)}(x, μ)`: `P₀ = 1`, `P₁ = x − β₀`,
`P_{n+2} = (x − β_{n+1}) P_{n+1} − γ_{n+1} Pₙ`. -/
def atiaPolynomial (α μ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C (atiaBeta α μ 0)
  | n + 2 => (X - C (atiaBeta α μ (n + 1))) * atiaPolynomial α μ (n + 1) -
      C (atiaGamma α μ n) * atiaPolynomial α μ n

/-- The ratios `qₙ = S_{n+1}(1)/Sₙ(1)` at `γ = −(μ + 1)/2`:
`q_{2k} = (2k + 2α + 1 − μ)/(4k + 2α + 1 − μ)`, `q_{2k+1} = (2k + 2α + 2)/(4k + 2α + 3 − μ)`. -/
private def atiaQ (α μ : ℝ) (n : ℕ) : ℝ :=
  if n % 2 = 0 then (n + 2 * α + 1 - μ) / (2 * n + 2 * α + 1 - μ)
  else (n + 2 * α + 1) / (2 * n + 2 * α + 1 - μ)

private theorem atiaQ_two_mul (α μ : ℝ) (k : ℕ) :
    atiaQ α μ (2 * k) = (2 * k + 2 * α + 1 - μ) / (4 * k + 2 * α + 1 - μ) := by
  rw [atiaQ, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  push_cast; ring_nf

private theorem atiaQ_two_mul_add_one (α μ : ℝ) (k : ℕ) :
    atiaQ α μ (2 * k + 1) = (2 * k + 2 * α + 2) / (4 * k + 2 * α + 3 - μ) := by
  rw [atiaQ, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  push_cast; ring_nf

variable {μ : ℝ}

private theorem atia_K (hα : -1 < α) (hμ : μ < 1) (hc : 2 * α + 1 - μ ≠ 0) (n : ℕ) :
    ggKappa α (-(μ + 1) / 2) n = atiaQ α μ n * (1 - atiaQ α μ (n + 1)) := by
  have hk0 : ∀ k : ℕ, 4 * (k : ℝ) + 2 * α + 1 - μ ≠ 0 := fun k => by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simpa using hc
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h0
      linarith
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [atiaQ_two_mul, atiaQ_two_mul_add_one, ggKappa, ggDelta_two_mul]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    rw [show 2 * (k : ℝ) + 1 + α + -(μ + 1) / 2 = (4 * k + 2 * α + 1 - μ) / 2 by ring,
      show 2 * (k : ℝ) + 2 + α + -(μ + 1) / 2 = (4 * k + 2 * α + 3 - μ) / 2 by ring,
      show 2 * (-(μ + 1) / 2) + 1 = -μ by ring]
    have h1 := hk0 k
    have h2 : 4 * (k : ℝ) + 2 * α + 3 - μ ≠ 0 := by linarith
    set D1 := 4 * (k : ℝ) + 2 * α + 1 - μ with hD1
    set D2 := 4 * (k : ℝ) + 2 * α + 3 - μ with hD2
    field_simp
    rw [hD2]
    ring
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, atiaQ_two_mul, atiaQ_two_mul_add_one, ggKappa,
      ggDelta_two_mul_add_one]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    rw [show 2 * (k : ℝ) + 1 + 1 + α + -(μ + 1) / 2 = (4 * k + 2 * α + 3 - μ) / 2 by ring,
      show 2 * (k : ℝ) + 1 + 2 + α + -(μ + 1) / 2 = (4 * (k + 1) + 2 * α + 1 - μ) / 2 by ring]
    have h1 : 4 * ((k : ℝ) + 1) + 2 * α + 1 - μ ≠ 0 := by have := hk0 (k + 1); push_cast at this; exact this
    have h2 : 4 * (k : ℝ) + 2 * α + 3 - μ ≠ 0 := by linarith
    set D1 := 4 * ((k : ℝ) + 1) + 2 * α + 1 - μ with hD1
    set D2 := 4 * (k : ℝ) + 2 * α + 3 - μ with hD2
    field_simp
    rw [hD1]
    ring

private theorem atia_beta (hα : -1 < α) (hμ : μ < 1) (n : ℕ) :
    atiaBeta α μ (n + 1) = atiaQ α μ (n + 2) - atiaQ α μ (n + 1) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [atiaBeta, show 2 * k + 2 = 2 * (k + 1) by ring, atiaQ_two_mul, atiaQ_two_mul_add_one,
      Even.neg_one_pow ⟨k, two_mul k⟩, Odd.neg_one_pow ⟨k, rfl⟩]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    have h1 : 4 * ((k : ℝ) + 1) + 2 * α + 1 - μ ≠ 0 := by linarith
    have h2 : 4 * (k : ℝ) + 2 * α + 3 - μ ≠ 0 := by linarith
    rw [show 2 * (2 * (k : ℝ)) + 2 * α + 3 - μ = 4 * k + 2 * α + 3 - μ by ring,
      show 2 * (2 * (k : ℝ)) + 2 * α + 5 - μ = 4 * (k + 1) + 2 * α + 1 - μ by ring]
    set D1 := 4 * ((k : ℝ) + 1) + 2 * α + 1 - μ with hD1
    set D2 := 4 * (k : ℝ) + 2 * α + 3 - μ with hD2
    field_simp
    rw [hD1]
    rw [hD2]
    ring
  · rw [atiaBeta, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring, atiaQ_two_mul, atiaQ_two_mul_add_one,
      Odd.neg_one_pow ⟨k, rfl⟩, Even.neg_one_pow ⟨k + 1, two_mul (k + 1)⟩]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    have h1 : 4 * ((k : ℝ) + 1) + 2 * α + 1 - μ ≠ 0 := by linarith
    have h2 : 4 * ((k : ℝ) + 1) + 2 * α + 3 - μ ≠ 0 := by linarith
    rw [show 2 * (2 * (k : ℝ) + 1) + 2 * α + 3 - μ = 4 * (k + 1) + 2 * α + 1 - μ by ring,
      show 2 * (2 * (k : ℝ) + 1) + 2 * α + 5 - μ = 4 * (k + 1) + 2 * α + 3 - μ by ring]
    set D1 := 4 * ((k : ℝ) + 1) + 2 * α + 1 - μ with hD1
    set D2 := 4 * ((k : ℝ) + 1) + 2 * α + 3 - μ with hD2
    field_simp
    rw [hD1]
    rw [hD2]
    ring

private theorem atia_gamma (hα : -1 < α) (hμ : μ < 1) (n : ℕ) :
    atiaGamma α μ n = atiaQ α μ (n + 1) * (1 - atiaQ α μ (n + 1)) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [atiaGamma_two_mul, atiaQ_two_mul_add_one]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 : 4 * (k : ℝ) + 2 * α + 3 - μ ≠ 0 := by linarith
    set D := 4 * (k : ℝ) + 2 * α + 3 - μ with hD
    field_simp
    rw [hD]
    ring
  · rw [atiaGamma_two_mul_add_one, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, atiaQ_two_mul]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    have h5 : 4 * ((k : ℝ) + 1) + 2 * α + 1 - μ ≠ 0 := by linarith
    rw [show 4 * (k : ℝ) + 2 * α + 5 - μ = 4 * (k + 1) + 2 * α + 1 - μ by ring]
    set D := 4 * ((k : ℝ) + 1) + 2 * α + 1 - μ with hD
    field_simp
    rw [hD]
    ring

/-- **Christoffel's formula**: `(x − 1) Pₙ = S_{n+1} − qₙ Sₙ`, `Sₙ` the generalized Gegenbauer
polynomials at `γ = −(μ + 1)/2`. -/
private theorem atiaPolynomial_mul (hα : -1 < α) (hμ : μ < 1) (hc : 2 * α + 1 - μ ≠ 0) :
    ∀ n, (X - 1) * atiaPolynomial α μ n =
      generalizedGegenbauer α (-(μ + 1) / 2) (n + 1) -
        C (atiaQ α μ n) * generalizedGegenbauer α (-(μ + 1) / 2) n
  | 0 => by
    have hq : atiaQ α μ 0 = 1 := by
      rw [show (0 : ℕ) = 2 * 0 from rfl, atiaQ_two_mul]; push_cast
      rw [show 2 * (0 : ℝ) + 2 * α + 1 - μ = 2 * α + 1 - μ by ring,
        show 4 * (0 : ℝ) + 2 * α + 1 - μ = 2 * α + 1 - μ by ring, div_self hc]
    rw [atiaPolynomial, hq, generalizedGegenbauer_zero, generalizedGegenbauer_one, C_1]
    ring
  | 1 => by
    have hK := atia_K hα hμ hc 0
    have hq0 : atiaQ α μ 0 = 1 := by
      rw [show (0 : ℕ) = 2 * 0 from rfl, atiaQ_two_mul]; push_cast
      rw [show 2 * (0 : ℝ) + 2 * α + 1 - μ = 2 * α + 1 - μ by ring,
        show 4 * (0 : ℝ) + 2 * α + 1 - μ = 2 * α + 1 - μ by ring, div_self hc]
    have hb : atiaBeta α μ 0 = atiaQ α μ 1 - 1 := by
      rw [atiaBeta, show (1 : ℕ) = 2 * 0 + 1 from rfl, atiaQ_two_mul_add_one]
      push_cast
      rw [show μ - 2 * α - 3 = -(2 * α + 3 - μ) by ring,
        show 4 * (0 : ℝ) + 2 * α + 3 - μ = 2 * α + 3 - μ by ring]
      have h1 : 2 * α + 3 - μ ≠ 0 := by linarith
      set D := 2 * α + 3 - μ with hD
      field_simp
      rw [hD]
      ring
    rw [hq0] at hK
    rw [atiaPolynomial, show (1 + 1 : ℕ) = 0 + 2 from rfl, generalizedGegenbauer_add_two,
      generalizedGegenbauer_one, generalizedGegenbauer_zero, hK, hb]
    simp only [map_sub, map_mul, map_one]
    ring
  | n + 2 => by
    have ih1 := atiaPolynomial_mul hα hμ hc n
    have ih2 := atiaPolynomial_mul hα hμ hc (n + 1)
    rw [atiaPolynomial, generalizedGegenbauer_add_two α _ (n + 1),
      generalizedGegenbauer_add_two α _ n]
    rw [generalizedGegenbauer_add_two α _ n] at ih2
    rw [atia_beta hα hμ n, atia_gamma hα hμ n, atia_K hα hμ hc (n + 1), atia_K hα hμ hc n]
    rw [atia_K hα hμ hc n] at ih2
    simp only [map_sub, map_mul, map_one] at ih1 ih2 ⊢
    linear_combination (X - (C (atiaQ α μ (n + 2)) - C (atiaQ α μ (n + 1)))) * ih2 -
      (C (atiaQ α μ (n + 1)) * (1 - C (atiaQ α μ (n + 1)))) * ih1

/-- **Atia's weight** `|x|^{−μ} (1 + x)^α (1 − x)^{α+1}`. -/
def atiaWeight (α μ x : ℝ) : ℝ := |x| ^ (-μ) * (1 + x) ^ α * (1 - x) ^ (α + 1)

private theorem atiaWeight_eq (α μ : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    atiaWeight α μ x = (1 - x) * ggWeight α (-(μ + 1) / 2) x := by
  have h1 : 0 ≤ 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  rw [atiaWeight, ggWeight, Real.rpow_add_one h2.ne', show 1 - x ^ 2 = (1 + x) * (1 - x) by ring,
    Real.mul_rpow h1 h2.le, show 2 * (-(μ + 1) / 2) + 1 = -μ by ring]
  ring

theorem intervalIntegrable_atiaWeight (hα : -1 < α) (hμ : μ < 1) :
    IntervalIntegrable (atiaWeight α μ) volume (-1) 1 := by
  have hγ : -1 < -(μ + 1) / 2 := by linarith
  have h := (intervalIntegrable_ggWeight hα hγ).mul_continuousOn (g := fun x : ℝ => 1 - x)
    (by fun_prop)
  refine h.congr fun x hx => ?_
  rw [Set.uIoc_of_le (by norm_num)] at hx
  rcases hx.2.lt_or_eq with h1 | rfl
  · rw [atiaWeight_eq α μ ⟨hx.1, h1⟩]; ring
  · simp [atiaWeight, Real.zero_rpow (by linarith : α + 1 ≠ 0)]

/-- The form of Atia's weight. -/
def atiaForm (hα : -1 < α) (hμ : μ < 1) : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ :=
  weightForm (intervalIntegrable_atiaWeight hα hμ)

private theorem atiaForm_eq (hα : -1 < α) (hμ : μ < 1) (hγ : -1 < -(μ + 1) / 2) (p q : ℝ[X]) :
    atiaForm hα hμ p q = ggForm hα hγ ((1 - X) * p) q := by
  rw [atiaForm, ggForm, weightForm_apply, weightForm_apply,
    intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [atiaWeight_eq α μ hx]
  simp only [eval_mul, eval_sub, eval_one, eval_X]
  ring

private theorem atiaPolynomial_monic (n : ℕ) :
    (atiaPolynomial α μ n).Monic ∧ (atiaPolynomial α μ n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => exact ⟨monic_one, natDegree_one⟩
    | 1, _ => exact ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
    | k + 2, ih =>
      obtain ⟨m1, d1⟩ := ih (k + 1) (by omega)
      obtain ⟨m0, d0⟩ := ih k (by omega)
      have hm : ((X - C (atiaBeta α μ (k + 1))) * atiaPolynomial α μ (k + 1)).Monic :=
        (monic_X_sub_C _).mul m1
      have hd : ((X - C (atiaBeta α μ (k + 1))) * atiaPolynomial α μ (k + 1)).natDegree = k + 2 := by
        rw [(monic_X_sub_C _).natDegree_mul m1, natDegree_X_sub_C, d1]; ring
      have hlt : (C (atiaGamma α μ k) * atiaPolynomial α μ k).natDegree <
          ((X - C (atiaBeta α μ (k + 1))) * atiaPolynomial α μ (k + 1)).natDegree := by
        rw [hd]; exact (natDegree_C_mul_le _ _).trans_lt (by rw [d0]; omega)
      refine ⟨?_, ?_⟩
      · rw [atiaPolynomial]; exact hm.sub_of_left (degree_lt_degree hlt)
      · rw [atiaPolynomial, natDegree_sub_eq_left_of_natDegree_lt hlt, hd]

/-- **[Atia 2000] Atia's polynomials are monic orthogonal** on `[−1, 1]` for
`|x|^{−μ}(1 + x)^α (1 − x)^{α+1}`, `α > −1`, `μ < 1`, `2α + 1 − μ ≠ 0`. -/
theorem isMonicOrthogonal_atiaPolynomial (hα : -1 < α) (hμ : μ < 1) (hc : 2 * α + 1 - μ ≠ 0) :
    IsMonicOrthogonal (atiaForm hα hμ) (atiaPolynomial α μ) := by
  have hγ : -1 < -(μ + 1) / 2 := by linarith
  have hc' : α + -(μ + 1) / 2 + 1 ≠ 0 := by intro h; exact hc (by linarith)
  have hS := isMonicOrthogonal_generalizedGegenbauer hα hγ hc'
  have key : ∀ n k, k < n → atiaForm hα hμ (atiaPolynomial α μ n) (atiaPolynomial α μ k) = 0 := by
    intro n k hkn
    rw [atiaForm_eq hα hμ hγ, show (1 - X) * atiaPolynomial α μ n = -((X - 1) * atiaPolynomial α μ n) by ring,
      atiaPolynomial_mul hα hμ hc n, map_neg, LinearMap.neg_apply, map_sub, LinearMap.sub_apply,
      apply_C_mul_left, ggForm_comm hα hγ (generalizedGegenbauer _ _ (n + 1)),
      ggForm_comm hα hγ (generalizedGegenbauer _ _ n)]
    rw [hS.apply_eq_zero_of_natDegree_lt (by rw [(atiaPolynomial_monic k).2]; omega),
      hS.apply_eq_zero_of_natDegree_lt (by rw [(atiaPolynomial_monic k).2]; omega)]
    ring
  refine ⟨fun n => (atiaPolynomial_monic n).1, fun n => (atiaPolynomial_monic n).2,
    fun n k hnk => ?_⟩
  rcases lt_or_gt_of_ne hnk with h | h
  · rw [atiaForm, weightForm_comm, ← atiaForm]; exact key k n h
  · exact key n k h


/-! ### Atia's polynomials at `μ = 1 − m` -/

/-- `β̃₀ = −m/(2α + m + 2)`. -/
theorem atiaBeta_one_sub_zero (α : ℝ) (m : ℕ) :
    atiaBeta α (1 - m) 0 = -(m : ℝ) / (2 * α + m + 2) := by
  rw [atiaBeta, show (1 - (m : ℝ)) - 2 * α - 3 = -(2 * α + m + 2) by ring, div_neg,
    show -((1 : ℝ) - m - 1) = m by ring]
  ring

/-- `β̃_{n+1} = (−1)ⁿ((m − 1)(m + 2n + 2α + 3) + (−1)^{n+1}(2α + 1))/
((2n + 2α + m + 2)(2n + 2α + m + 4))`. -/
theorem atiaBeta_one_sub_succ (α : ℝ) (m n : ℕ) :
    atiaBeta α (1 - m) (n + 1) = (-1) ^ n * (((m : ℝ) - 1) * (m + 2 * n + 2 * α + 3) +
      (-1) ^ (n + 1) * (2 * α + 1)) / ((2 * n + 2 * α + m + 2) * (2 * n + 2 * α + m + 4)) := by
  rw [atiaBeta]
  congr 1 <;> ring

/-- `γ̃_{2n+1} = 2(n + α + 1)(2n + m)/(4n + 2α + m + 2)²`. -/
theorem atiaGamma_one_sub_two_mul (α : ℝ) (m n : ℕ) :
    atiaGamma α (1 - m) (2 * n) = 2 * (n + α + 1) * (2 * n + m) / (4 * n + 2 * α + m + 2) ^ 2 := by
  rw [atiaGamma_two_mul]
  congr 1 <;> ring

/-- `γ̃_{2n+2} = (2n + 2)(2n + 2α + m + 2)/(4n + 2α + m + 4)²`. -/
theorem atiaGamma_one_sub_two_mul_add_one (α : ℝ) (m n : ℕ) :
    atiaGamma α (1 - m) (2 * n + 1) =
      (2 * n + 2) * (2 * n + 2 * α + m + 2) / (4 * n + 2 * α + m + 4) ^ 2 := by
  rw [atiaGamma_two_mul_add_one]
  congr 1 <;> ring

/-- **[BDeSS04d, §5]**, `J̃₁`: Atia's `P₁` at `μ = 1 − m` is `X + m/(2 + m + 2α)`. -/
theorem atiaPolynomial_one_sub_one (α : ℝ) (m : ℕ) :
    atiaPolynomial α (1 - m) 1 = X + C (m / (2 + m + 2 * α)) := by
  rw [show atiaPolynomial α (1 - m) 1 = X - C (atiaBeta α (1 - m) 0) from rfl,
      atiaBeta_one_sub_zero,
    show -(m : ℝ) / (2 * α + m + 2) = -(m / (2 + m + 2 * α)) by ring, map_neg, sub_neg_eq_add]

/-- **[BDeSS04d, §5]**, `J̃₂` as printed: Atia's `P₂` at `μ = 1 − m`, from the recurrence. -/
theorem atiaPolynomial_one_sub_two (hα : -1 < α) (m : ℕ) :
    atiaPolynomial α (1 - m) 2 = X ^ 2 + C (2 / (2 * α + 4 + m)) * X - C (m / (2 * α + 4 + m)) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (2 + m + 2 * α) ≠ 0 := (show (0 : ℝ) < (2 + m + 2 * α) by linarith).ne'
  have h2 : (2 * α + 4 + m) ≠ 0 := (show (0 : ℝ) < (2 * α + 4 + m) by linarith).ne'
  have hb : atiaBeta α (1 - m) 1 =
      (2 * α * m - 4 * α + m ^ 2 + 2 * m - 4) / ((2 + m + 2 * α) * (2 * α + 4 + m)) :=
    (atiaBeta_one_sub_succ α m 0).trans <| by
      rw [div_eq_div_iff (mul_pos (by push_cast; linarith) (by push_cast; linarith)).ne'
        (mul_ne_zero h1 h2)]
      push_cast; ring
  have hg : atiaGamma α (1 - m) 0 = 2 * m * (α + 1) / (2 + m + 2 * α) ^ 2 :=
    (atiaGamma_one_sub_two_mul α m 0).trans <| by
      rw [div_eq_div_iff (pow_pos (by push_cast; linarith) 2).ne' (pow_ne_zero 2 h1)]
      push_cast; ring
  have e0 : ((-(m / (2 * α + 4 + m))) : ℝ) =
      0 - atiaBeta α (1 - m) 1 * (m / (2 + m + 2 * α)) -
      atiaGamma α (1 - m) 0 * 1 := by
    rw [hb, hg]; field_simp; ring
  have e1 : ((2 / (2 * α + 4 + m)) : ℝ) =
      (m / (2 + m + 2 * α)) -
      atiaBeta α (1 - m) 1 * 1 := by
    rw [hb]; field_simp; ring
  replace e0 := congrArg (C : ℝ → ℝ[X]) e0
  replace e1 := congrArg (C : ℝ → ℝ[X]) e1
  simp only [map_sub, map_mul, map_neg, map_one, map_zero] at e0 e1
  rw [show atiaPolynomial α (1 - m) 2 =
      (X - C (atiaBeta α (1 - m) 1)) * atiaPolynomial α (1 - m) 1 -
      C (atiaGamma α (1 - m) 0) * atiaPolynomial α (1 - m) 0 from rfl,
    atiaPolynomial_one_sub_one α m, show atiaPolynomial α (1 - m) 0 = 1 from rfl]
  linear_combination (-1 : ℝ[X]) * (e0 + X * e1)

/-- **[BDeSS04d, §5]**, `J̃₃` as printed: Atia's `P₃` at `μ = 1 − m`, from the recurrence. -/
theorem atiaPolynomial_one_sub_three (hα : -1 < α) (m : ℕ) :
    atiaPolynomial α (1 - m) 3 = X ^ 3 + C ((2 + m) / (2 * α + 6 + m)) * X ^ 2 -
        C ((2 + m) / (2 * α + 6 + m)) * X -
        C ((2 + m) * m / ((2 * α + 4 + m) * (2 * α + 6 + m))) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (2 + m + 2 * α) ≠ 0 := (show (0 : ℝ) < (2 + m + 2 * α) by linarith).ne'
  have h2 : (2 * α + 4 + m) ≠ 0 := (show (0 : ℝ) < (2 * α + 4 + m) by linarith).ne'
  have h3 : (2 * α + 6 + m) ≠ 0 := (show (0 : ℝ) < (2 * α + 6 + m) by linarith).ne'
  have hb : atiaBeta α (1 - m) 2 =
      (-(2 * α * m + m ^ 2 + 4 * m - 4)) / ((2 * α + 4 + m) * (2 * α + 6 + m)) :=
    (atiaBeta_one_sub_succ α m 1).trans <| by
      rw [div_eq_div_iff (mul_pos (by push_cast; linarith) (by push_cast; linarith)).ne'
        (mul_ne_zero h2 h3)]
      push_cast; ring
  have hg : atiaGamma α (1 - m) 1 = 2 * (2 + m + 2 * α) / (2 * α + 4 + m) ^ 2 :=
    (atiaGamma_one_sub_two_mul_add_one α m 0).trans <| by
      rw [div_eq_div_iff (pow_pos (by push_cast; linarith) 2).ne' (pow_ne_zero 2 h2)]
      push_cast; ring
  have e0 : ((-((2 + m) * m / ((2 * α + 4 + m) * (2 * α + 6 + m)))) : ℝ) =
      0 - atiaBeta α (1 - m) 2 * (-(m / (2 * α + 4 + m))) -
      atiaGamma α (1 - m) 1 * (m / (2 + m + 2 * α)) := by
    rw [hb, hg]; field_simp; ring
  have e1 : ((-((2 + m) / (2 * α + 6 + m))) : ℝ) =
      (-(m / (2 * α + 4 + m))) -
      atiaBeta α (1 - m) 2 * (2 / (2 * α + 4 + m)) -
      atiaGamma α (1 - m) 1 * 1 := by
    rw [hb, hg]; field_simp; ring
  have e2 : (((2 + m) / (2 * α + 6 + m)) : ℝ) =
      (2 / (2 * α + 4 + m)) -
      atiaBeta α (1 - m) 2 * 1 := by
    rw [hb]; field_simp; ring
  replace e0 := congrArg (C : ℝ → ℝ[X]) e0
  replace e1 := congrArg (C : ℝ → ℝ[X]) e1
  replace e2 := congrArg (C : ℝ → ℝ[X]) e2
  simp only [map_sub, map_mul, map_neg, map_one, map_zero] at e0 e1 e2
  rw [show atiaPolynomial α (1 - m) 3 =
      (X - C (atiaBeta α (1 - m) 2)) * atiaPolynomial α (1 - m) 2 -
      C (atiaGamma α (1 - m) 1) * atiaPolynomial α (1 - m) 1 from rfl,
    atiaPolynomial_one_sub_two hα m, atiaPolynomial_one_sub_one α m]
  linear_combination (-1 : ℝ[X]) * (e0 + X * e1 + X ^ 2 * e2)

/-- **[BDeSS04d, §5]**, `J̃₄` as printed: Atia's `P₄` at `μ = 1 − m`, from the recurrence. -/
theorem atiaPolynomial_one_sub_four (hα : -1 < α) (m : ℕ) :
    atiaPolynomial α (1 - m) 4 = X ^ 4 + C (4 / (2 * α + 8 + m)) * X ^ 3 -
        C (2 * (2 + m) / (2 * α + 8 + m)) * X ^ 2 -
        C (4 * (2 + m) / ((2 * α + 6 + m) * (2 * α + 8 + m))) * X +
        C (m * (2 + m) / ((2 * α + 6 + m) * (2 * α + 8 + m))) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (2 + m + 2 * α) ≠ 0 := (show (0 : ℝ) < (2 + m + 2 * α) by linarith).ne'
  have h2 : (2 * α + 4 + m) ≠ 0 := (show (0 : ℝ) < (2 * α + 4 + m) by linarith).ne'
  have h3 : (2 * α + 6 + m) ≠ 0 := (show (0 : ℝ) < (2 * α + 6 + m) by linarith).ne'
  have h4 : (2 * α + 8 + m) ≠ 0 := (show (0 : ℝ) < (2 * α + 8 + m) by linarith).ne'
  have hb : atiaBeta α (1 - m) 3 =
      (2 * α * m - 4 * α + m ^ 2 + 6 * m - 8) / ((2 * α + 6 + m) * (2 * α + 8 + m)) :=
    (atiaBeta_one_sub_succ α m 2).trans <| by
      rw [div_eq_div_iff (mul_pos (by push_cast; linarith) (by push_cast; linarith)).ne'
        (mul_ne_zero h3 h4)]
      push_cast; ring
  have hg : atiaGamma α (1 - m) 2 = 2 * (α + 2) * (m + 2) / (2 * α + 6 + m) ^ 2 :=
    (atiaGamma_one_sub_two_mul α m 1).trans <| by
      rw [div_eq_div_iff (pow_pos (by push_cast; linarith) 2).ne' (pow_ne_zero 2 h3)]
      push_cast; ring
  have e0 : ((m * (2 + m) / ((2 * α + 6 + m) * (2 * α + 8 + m))) : ℝ) =
      0 - atiaBeta α (1 - m) 3 * (-((2 + m) * m / ((2 * α + 4 + m) * (2 * α + 6 + m)))) -
      atiaGamma α (1 - m) 2 * (-(m / (2 * α + 4 + m))) := by
    rw [hb, hg]; field_simp; ring
  have e1 : ((-(4 * (2 + m) / ((2 * α + 6 + m) * (2 * α + 8 + m)))) : ℝ) =
      (-((2 + m) * m / ((2 * α + 4 + m) * (2 * α + 6 + m)))) -
      atiaBeta α (1 - m) 3 * (-((2 + m) / (2 * α + 6 + m))) -
      atiaGamma α (1 - m) 2 * (2 / (2 * α + 4 + m)) := by
    rw [hb, hg]; field_simp; ring
  have e2 : ((-(2 * (2 + m) / (2 * α + 8 + m))) : ℝ) =
      (-((2 + m) / (2 * α + 6 + m))) -
      atiaBeta α (1 - m) 3 * ((2 + m) / (2 * α + 6 + m)) -
      atiaGamma α (1 - m) 2 * 1 := by
    rw [hb, hg]; field_simp; ring
  have e3 : ((4 / (2 * α + 8 + m)) : ℝ) =
      ((2 + m) / (2 * α + 6 + m)) -
      atiaBeta α (1 - m) 3 * 1 := by
    rw [hb]; field_simp; ring
  replace e0 := congrArg (C : ℝ → ℝ[X]) e0
  replace e1 := congrArg (C : ℝ → ℝ[X]) e1
  replace e2 := congrArg (C : ℝ → ℝ[X]) e2
  replace e3 := congrArg (C : ℝ → ℝ[X]) e3
  simp only [map_sub, map_mul, map_neg, map_one, map_zero] at e0 e1 e2 e3
  rw [show atiaPolynomial α (1 - m) 4 =
      (X - C (atiaBeta α (1 - m) 3)) * atiaPolynomial α (1 - m) 3 -
      C (atiaGamma α (1 - m) 2) * atiaPolynomial α (1 - m) 2 from rfl,
    atiaPolynomial_one_sub_three hα m, atiaPolynomial_one_sub_two hα m]
  linear_combination (-1 : ℝ[X]) * (e0 + X * e1 + X ^ 2 * e2 + X ^ 3 * e3)

/-- **[BDeSS04d, §5]**, `J̃₅` as printed: Atia's `P₅` at `μ = 1 − m`, from the recurrence. -/
theorem atiaPolynomial_one_sub_five (hα : -1 < α) (m : ℕ) :
    atiaPolynomial α (1 - m) 5 = X ^ 5 + C ((4 + m) / (2 * α + 10 + m)) * X ^ 4 -
        C (2 * (4 + m) / (2 * α + 10 + m)) * X ^ 3 -
        C (2 * (2 + m) * (4 + m) / ((2 * α + 8 + m) * (2 * α + 10 + m))) * X ^ 2 +
        C ((2 + m) * (4 + m) / ((2 * α + 8 + m) * (2 * α + 10 + m))) * X +
        C (m * (4 + m) * (2 + m) / ((2 * α + 6 + m) * (2 * α + 8 + m) * (2 * α + 10 + m))) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (2 + m + 2 * α) ≠ 0 := (show (0 : ℝ) < (2 + m + 2 * α) by linarith).ne'
  have h2 : (2 * α + 4 + m) ≠ 0 := (show (0 : ℝ) < (2 * α + 4 + m) by linarith).ne'
  have h3 : (2 * α + 6 + m) ≠ 0 := (show (0 : ℝ) < (2 * α + 6 + m) by linarith).ne'
  have h4 : (2 * α + 8 + m) ≠ 0 := (show (0 : ℝ) < (2 * α + 8 + m) by linarith).ne'
  have h5 : (2 * α + 10 + m) ≠ 0 := (show (0 : ℝ) < (2 * α + 10 + m) by linarith).ne'
  have hb : atiaBeta α (1 - m) 4 =
      (-(2 * α * m + m ^ 2 + 8 * m - 8)) / ((2 * α + 8 + m) * (2 * α + 10 + m)) :=
    (atiaBeta_one_sub_succ α m 3).trans <| by
      rw [div_eq_div_iff (mul_pos (by push_cast; linarith) (by push_cast; linarith)).ne'
        (mul_ne_zero h4 h5)]
      push_cast; ring
  have hg : atiaGamma α (1 - m) 3 = 4 * (2 * α + 4 + m) / (2 * α + 8 + m) ^ 2 :=
    (atiaGamma_one_sub_two_mul_add_one α m 1).trans <| by
      rw [div_eq_div_iff (pow_pos (by push_cast; linarith) 2).ne' (pow_ne_zero 2 h4)]
      push_cast; ring
  have e0 : ((m * (4 + m) * (2 + m) / ((2 * α + 6 + m) * (2 * α + 8 + m) * (2 * α + 10 + m))) : ℝ) =
      0 - atiaBeta α (1 - m) 4 * (m * (2 + m) / ((2 * α + 6 + m) * (2 * α + 8 + m))) -
      atiaGamma α (1 - m) 3 * (-((2 + m) * m / ((2 * α + 4 + m) * (2 * α + 6 + m)))) := by
    rw [hb, hg]; field_simp; ring
  have e1 : (((2 + m) * (4 + m) / ((2 * α + 8 + m) * (2 * α + 10 + m))) : ℝ) =
      (m * (2 + m) / ((2 * α + 6 + m) * (2 * α + 8 + m))) -
      atiaBeta α (1 - m) 4 * (-(4 * (2 + m) / ((2 * α + 6 + m) * (2 * α + 8 + m)))) -
      atiaGamma α (1 - m) 3 * (-((2 + m) / (2 * α + 6 + m))) := by
    rw [hb, hg]; field_simp; ring
  have e2 : ((-(2 * (2 + m) * (4 + m) / ((2 * α + 8 + m) * (2 * α + 10 + m)))) : ℝ) =
      (-(4 * (2 + m) / ((2 * α + 6 + m) * (2 * α + 8 + m)))) -
      atiaBeta α (1 - m) 4 * (-(2 * (2 + m) / (2 * α + 8 + m))) -
      atiaGamma α (1 - m) 3 * ((2 + m) / (2 * α + 6 + m)) := by
    rw [hb, hg]; field_simp; ring
  have e3 : ((-(2 * (4 + m) / (2 * α + 10 + m))) : ℝ) =
      (-(2 * (2 + m) / (2 * α + 8 + m))) -
      atiaBeta α (1 - m) 4 * (4 / (2 * α + 8 + m)) -
      atiaGamma α (1 - m) 3 * 1 := by
    rw [hb, hg]; field_simp; ring
  have e4 : (((4 + m) / (2 * α + 10 + m)) : ℝ) =
      (4 / (2 * α + 8 + m)) -
      atiaBeta α (1 - m) 4 * 1 := by
    rw [hb]; field_simp; ring
  replace e0 := congrArg (C : ℝ → ℝ[X]) e0
  replace e1 := congrArg (C : ℝ → ℝ[X]) e1
  replace e2 := congrArg (C : ℝ → ℝ[X]) e2
  replace e3 := congrArg (C : ℝ → ℝ[X]) e3
  replace e4 := congrArg (C : ℝ → ℝ[X]) e4
  simp only [map_sub, map_mul, map_neg, map_one, map_zero] at e0 e1 e2 e3 e4
  rw [show atiaPolynomial α (1 - m) 5 =
      (X - C (atiaBeta α (1 - m) 4)) * atiaPolynomial α (1 - m) 4 -
      C (atiaGamma α (1 - m) 3) * atiaPolynomial α (1 - m) 3 from rfl,
    atiaPolynomial_one_sub_four hα m, atiaPolynomial_one_sub_three hα m]
  linear_combination (-1 : ℝ[X]) * (e0 + X * e1 + X ^ 2 * e2 + X ^ 3 * e3 + X ^ 4 * e4)

/-- **The generalized Jacobi polynomials with `β = α + 1` are Atia's at `μ = 1 − m`**, `m ≥ 2`. -/
theorem gjPolynomial_eq_atiaPolynomial (hα : -1 < α) {m : ℕ} (hm : 2 ≤ m) :
    gjPolynomial hα (show -1 < α + 1 by linarith) m = atiaPolynomial α (1 - m) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hμ : (1 : ℝ) - m < 1 := by linarith
  have hc : 2 * α + 1 - (1 - (m : ℝ)) ≠ 0 := by linarith
  have hform : gjForm hα (show -1 < α + 1 by linarith) m = atiaForm hα hμ :=
    weightForm_congr _ _ fun r _ => by
      rw [gjWeight, atiaWeight, show -(1 - (m : ℝ)) = ((m - 1 : ℕ) : ℝ) by
        push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring, Real.rpow_natCast]
      ring
  have hA := isMonicOrthogonal_atiaPolynomial hα hμ hc
  rw [← hform] at hA
  exact (isMonicOrthogonal_gjPolynomial hα _ m).eq_of_isMonicOrthogonal hA (weightForm_comm _)
    fun _ hp => gjForm_pos hα _ m hp

/-! ### The shifted Jacobi polynomials -/

/-- **The shifted Jacobi polynomial** `Q_n^{(α)}(y) = P_n^{(α,m−1)}(2y − 1)`. -/
def shiftedJacobi (α : ℝ) (m n : ℕ) : ℝ[X] := (jacobiP n α ((m : ℝ) - 1)).comp (C 2 * X - C 1)

theorem shiftedJacobi_eval (α : ℝ) (m n : ℕ) (y : ℝ) :
    (shiftedJacobi α m n).eval y = (jacobiP n α ((m : ℝ) - 1)).eval (2 * y - 1) := by
  simp [shiftedJacobi]

/-- `Q_n^{(α)}(y) = ∑_{k ≤ n} C(n + α, k) C(n + m − 1, n − k) y^k (y − 1)^{n−k}`. -/
theorem shiftedJacobi_eval_eq_sum (α : ℝ) (m n : ℕ) (y : ℝ) :
    (shiftedJacobi α m n).eval y = ∑ k ∈ range (n + 1), Ring.choose ((n : ℝ) + α) k *
      Ring.choose ((n : ℝ) + m - 1) (n - k) * y ^ k * (y - 1) ^ (n - k) := by
  rw [shiftedJacobi_eval, jacobiP_eval, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Ring.choose ((n : ℝ) + α) i * Ring.choose ((n : ℝ) + ((m : ℝ) - 1)) j *
      ((2 * y - 1 + 1) / 2) ^ i * ((2 * y - 1 - 1) / 2) ^ j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (2 * y - 1 + 1) / 2 = y by ring, show (2 * y - 1 - 1) / 2 = y - 1 by ring,
    show (n : ℝ) + ((m : ℝ) - 1) = n + m - 1 by ring]

/-- `Q_n^{(α)}(y) = Γ(α + n + 1)/(n! Γ(α + m + n)) ∑_{k ≤ n} C(n, k) Γ(α + m + n + k)/Γ(α + k + 1)
(y − 1)^k`, for `α > −1`, `m ≥ 1`. -/
theorem shiftedJacobi_eval_eq_sum_Gamma (hα : -1 < α) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (y : ℝ) :
    (shiftedJacobi α m n).eval y = Real.Gamma (α + n + 1) / (n.factorial * Real.Gamma (α + m + n)) *
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (Real.Gamma (α + m + n + k) /
        Real.Gamma (α + k + 1)) * (y - 1) ^ k := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [shiftedJacobi_eval, jacobiP_eval_eq_sum_Gamma n hα (by linarith),
    show (2 * y - 1 - 1) / 2 = y - 1 by ring, show α + ((m : ℝ) - 1) + n + 1 = α + m + n by ring]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show α + ((m : ℝ) - 1) + n + k + 1 = α + m + n + k by ring]

/-- **The recurrence of the shifted Jacobi polynomials**, `n ≥ 2`, `α > −1`, `m ≥ 1`:
`2n(α + m + n − 1)(α + m + 2n − 3) Q_n = ((α + m + 2n − 3)₃ (2y − 1) + (α² − (m − 1)²)
(α + m + 2n − 2)) Q_{n−1} − 2(α + n − 1)(m + n − 2)(α + m + 2n − 1) Q_{n−2}`. -/
theorem shiftedJacobi_recurrence (hα : -1 < α) {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    2 * n * (α + m + n - 1) * (α + m + 2 * n - 3) * (shiftedJacobi α m n).eval y =
      ((ascPochhammer ℝ 3).eval (α + m + 2 * n - 3) * (2 * y - 1) +
          (α ^ 2 - ((m : ℝ) - 1) ^ 2) * (α + m + 2 * n - 2)) * (shiftedJacobi α m (n - 1)).eval y -
        2 * (α + n - 1) * (m + n - 2) * (α + m + 2 * n - 1) * (shiftedJacobi α m (n - 2)).eval y := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h := jacobiP_recurrence hα (by linarith : -1 < (m : ℝ) - 1) hn (2 * y - 1)
  simp only [shiftedJacobi_eval]
  rw [show α + ((m : ℝ) - 1) + 2 * n - 2 = α + m + 2 * n - 3 by ring] at h
  linear_combination h

private theorem ringChoose_two (x : ℝ) : Ring.choose x 2 = x * (x - 1) / 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ringChoose_succ_real, Ring.choose_one_right]; push_cast; ring

/-- `Q₀ = 1`, `Q₁(y) = (α + m + 1) y − m`,
`Q₂(y) = (α + m + 3)(α + m + 2)/2 y² − (m + 1)(m + α + 2) y + m(m + 1)/2`. -/
theorem shiftedJacobi_first (α : ℝ) (m : ℕ) (y : ℝ) :
    (shiftedJacobi α m 0).eval y = 1 ∧
      (shiftedJacobi α m 1).eval y = (α + m + 1) * y - m ∧
      (shiftedJacobi α m 2).eval y = (α + m + 3) * (α + m + 2) / 2 * y ^ 2 -
        (m + 1) * (m + α + 2) * y + m * (m + 1) / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [shiftedJacobi_eval_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero,
      Ring.choose_zero_right, Ring.choose_one_right, ringChoose_two] <;>
    norm_num [Ring.choose_one_right, ringChoose_two] <;> ring


/-! ### Cnops' Clifford–Gegenbauer polynomials as Jacobi polynomials -/

/-- **The even Clifford–Gegenbauer polynomials as Jacobi polynomials** [Cnops; BDeSS04d, (GegCnops)]:
in the variable `s = x²`, `∑_{i ≤ n} e_{α,m}(n, i) sⁱ = 2^{2n} (α + n + 1)_n n! P_n^{(m/2−1, α)}(1 + 2s)`. -/
theorem sum_gegenbauerEvenCoeff_eq_jacobiP (α : ℝ) (m n : ℕ) (s : ℝ) :
    ∑ i ∈ range (n + 1), gegenbauerEvenCoeff α m n i * s ^ i =
      2 ^ (2 * n) * (ascPochhammer ℝ n).eval (α + n + 1) * n.factorial *
        (jacobiP n ((m : ℝ) / 2 - 1) α).eval (1 + 2 * s) := by
  rw [jacobiP_eval_eq_sum_ascPochhammer, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [gegenbauerEvenCoeff_eq_ascPochhammer, show (1 + 2 * s - 1) / 2 = s by ring,
    show (n : ℝ) + ((m : ℝ) / 2 - 1) + α + 1 = α + n + m / 2 by ring,
    show (m : ℝ) / 2 - 1 + r + 1 = m / 2 + r by ring]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- **The odd Clifford–Gegenbauer polynomials as Jacobi polynomials** [Cnops; BDeSS04d,
(GegCnops)]: `∑_{i ≤ n} o_{α,m}(n, i) sⁱ = −2^{2n+1} (α + n + 1)_{n+1} n! P_n^{(m/2, α)}(1 + 2s)`. -/
theorem sum_gegenbauerOddCoeff_eq_jacobiP (α : ℝ) (m n : ℕ) (s : ℝ) :
    ∑ i ∈ range (n + 1), gegenbauerOddCoeff α m n i * s ^ i =
      -(2 ^ (2 * n + 1) * (ascPochhammer ℝ (n + 1)).eval (α + n + 1) * n.factorial *
        (jacobiP n ((m : ℝ) / 2) α).eval (1 + 2 * s)) := by
  rw [jacobiP_eval_eq_sum_ascPochhammer, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [gegenbauerOddCoeff_eq_ascPochhammer, show (1 + 2 * s - 1) / 2 = s by ring,
    show (n : ℝ) + ((m : ℝ) / 2) + α + 1 = α + n + 1 + m / 2 by ring,
    show (m : ℝ) / 2 + r + 1 = m / 2 + 1 + r by ring]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- `C^α_{2n,m} = (∑ e_{α,m}(n, i) Xⁱ)(X²)`. -/
theorem gegenbauerRadial_two_mul_eq_comp (α : ℝ) (m n : ℕ) :
    gegenbauerRadial α m (2 * n) =
      (∑ i ∈ range (n + 1), C (gegenbauerEvenCoeff α m n i) * X ^ i).comp (X ^ 2) := by
  rw [gegenbauerRadial, show 2 * n / 2 = n by omega, show 2 * n % 2 = 0 by omega]
  simp only [↓reduceIte, add_zero, Polynomial.sum_comp, mul_comp, C_comp, X_pow_comp, ← pow_mul]

/-- `C^α_{2n+1,m} = X (∑ o_{α,m}(n, i) Xⁱ)(X²)`. -/
theorem gegenbauerRadial_two_mul_add_one_eq_comp (α : ℝ) (m n : ℕ) :
    gegenbauerRadial α m (2 * n + 1) =
      X * (∑ i ∈ range (n + 1), C (gegenbauerOddCoeff α m n i) * X ^ i).comp (X ^ 2) := by
  rw [gegenbauerRadial, show (2 * n + 1) / 2 = n by omega, show (2 * n + 1) % 2 = 1 by omega]
  simp only [one_ne_zero, ↓reduceIte, Polynomial.sum_comp, mul_comp, C_comp, X_pow_comp,
    Finset.mul_sum, pow_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

