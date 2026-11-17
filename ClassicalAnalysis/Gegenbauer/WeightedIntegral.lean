/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gegenbauer.Homogenization
public import ClassicalAnalysis.Gegenbauer.Rodrigues

/-!
# The weighted integrals `∫_{−1}^{1} (1 − t²)^α C_k^λ(t) dt`

Clifford-free.  The integrals of the Gegenbauer polynomials against the powers `(1 − t²)^α` that
[BDeSS10b, §4.3, pp. 8–9] evaluates through a terminating `₃F₂` at `1` and Watson's theorem:

* `terminating3F2` — `₃F₂(−k, b, c; d, e; 1) = ∑_{n ≤ k} (−k)_n (b)_n (c)_n / ((d)_n (e)_n n!)`.
* `integral_one_sub_sq_rpow_mul_gegenbauer_eq_terminating3F2` — [GR, 7.311.3 with `α = β`]:
  `∫_{−1}^{1} (1 − t²)^α C_k^λ(t) dt
   = 2^{2α+1} Γ(α + 1)² Γ(k + 2λ)/(k! Γ(2λ) Γ(2α + 2)) ₃F₂(−k, k + 2λ, α + 1; λ + 1/2, 2α + 2; 1)`.
* `terminating3F2_watson` — **Watson's theorem**, terminating form `a = −k`.
* `integral_one_sub_sq_rpow_mul_gegenbauer` — **(4)**, the closed form.
* `integral_one_sub_sq_pow_mul_gegenbauerWeight_eq_zero` — the orthogonality used on p. 8.
* `gegenbauerPolynomial_eval_recurrence_one_sub_sq` — `(k + 2λ) t C_k^λ − (k + 1) C_{k+1}^λ
  = 2λ (1 − t²) C_{k−1}^{λ+1}`.

The proofs.  (4) splits by the parity of `k`: for odd `k` the integrand is odd and `Γ((1 − k)/2)`
is a pole (`integral_one_sub_sq_rpow_mul_gegenbauer_odd`); for `k = 2j` the explicit sum of
`C_{2j}^λ`, the moments `∫_{−1}^{1} (1 − t²)^α t^{2n} dt = √π Γ(α + 1) (1/2)_n / Γ(α + n + 3/2)`
(`integral_one_sub_sq_rpow_mul_pow_two_mul`, from `t^{2n} = (1 − (1 − t²))ⁿ`) and Chu–Vandermonde
give `integral_one_sub_sq_rpow_mul_gegenbauer_even`; Legendre's duplication formula,
`Γ(1/2 − j) (−1)^j (1/2)_j = √π` and `Γ(x)/Γ(x − j) = (x − j)_j` finish.
[GR, 7.311.3] integrates the expansion `C_k^λ(t) = (2λ)_k/k! ∑_n (−k)_n (k + 2λ)_n /
((λ + 1/2)_n n!) ((1 − t)/2)ⁿ` (`gegenbauerPolynomial_eq_comp_shifted`, by uniqueness for the
Gegenbauer equation) against `∫_{−1}^{1} (1 − t²)^α ((1 − t)/2)ⁿ dt
= 2^{2α+1} Γ(α + 1) Γ(α + n + 1)/Γ(2α + n + 2)`
(`integral_one_sub_sq_rpow_mul_one_sub_div_two_pow`).
Watson's terminating theorem is the quotient of the two evaluations, at `λ = (b − k)/2`,
`α = c − 1`.  The orthogonality is `gegenbauerIntegral_mul_gegenbauerPolynomial_eq_zero`: `C_k^λ`
is orthogonal to every polynomial of degree `< k`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Real Finset intervalIntegral
open scoped Nat

namespace ClassicalAnalysis

/-! ### Orthogonality to lower degrees -/

/-- `C_k^0 = 0` for `k ≥ 1`: every coefficient carries a factor `(0)_{k−j}`, `k − j ≥ 1`. -/
theorem gegenbauerPolynomial_param_zero {k : ℕ} (hk : 0 < k) : gegenbauerPolynomial 0 k = 0 := by
  ext i
  rw [coeff_gegenbauerPolynomial, coeff_zero]
  split_ifs with h
  · obtain ⟨r, hr⟩ := h.2
    rw [gegenbauerPolynomialCoeff, ascPochhammer_eval_zero, ite_eq_right (by omega)]
    simp
  · rfl

/-- For `μ > −1/2` and a polynomial `p` of degree `< k`,
`∫_{−1}^{1} (1 − t²)^{μ − 1/2} p(t) C_k^μ(t) dt = 0`. -/
theorem gegenbauerIntegral_mul_gegenbauerPolynomial_eq_zero {μ : ℝ} (hμ : -1 / 2 < μ) {k : ℕ}
    {p : ℝ[X]} (hp : p.natDegree < k) :
    gegenbauerIntegral μ (p * gegenbauerPolynomial μ k) = 0 := by
  by_cases hμ0 : μ = 0
  · subst hμ0
    rw [gegenbauerPolynomial_param_zero (by omega), mul_zero]
    simp [gegenbauerIntegral]
  have hne := eval_ascPochhammer_ne_zero hμ hμ0
  have key : ∀ d (p : ℝ[X]), p.natDegree ≤ d → d < k →
      gegenbauerIntegral μ (p * gegenbauerPolynomial μ k) = 0 := by
    intro d
    induction d with
    | zero =>
        intro p hp hk
        rw [eq_C_of_natDegree_le_zero hp, ← mul_one (C _), ← gegenbauerPolynomial_zero μ,
          mul_assoc, gegenbauerIntegral_C_mul,
          gegenbauerIntegral_gegenbauerPolynomial_mul hμ (by omega), mul_zero]
    | succ d ih =>
        intro p hp hk
        have hlc : (gegenbauerPolynomial μ (d + 1)).coeff (d + 1) ≠ 0 := by
          rw [coeff_gegenbauerPolynomial_self]
          exact div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (hne _)) (by positivity)
        set c := p.coeff (d + 1) / (gegenbauerPolynomial μ (d + 1)).coeff (d + 1)
        set q := p - C c * gegenbauerPolynomial μ (d + 1)
        have hq : q.natDegree ≤ d := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro N hN
          rw [coeff_sub, coeff_C_mul]
          rcases (Nat.succ_le_of_lt hN).eq_or_lt with h | h
          · subst h
            rw [div_mul_cancel₀ _ hlc, sub_self]
          · rw [coeff_gegenbauerPolynomial_of_lt μ h, (natDegree_le_iff_coeff_eq_zero.mp hp) N h]
            ring
        have e : p * gegenbauerPolynomial μ k = q * gegenbauerPolynomial μ k +
            C c * (gegenbauerPolynomial μ (d + 1) * gegenbauerPolynomial μ k) := by
          simp only [q]; ring
        rw [e, gegenbauerIntegral_add hμ, gegenbauerIntegral_C_mul,
          gegenbauerIntegral_gegenbauerPolynomial_mul hμ (by omega), ih q hq (by omega),
          mul_zero, add_zero]
  exact key _ p le_rfl hp

/-! ### The moments `∫_{−1}^{1} (1 − t²)^α t^{2n} dt` -/

/-- `x^α xᵐ = x^{α + m}` for `x ≥ 0`, `α > −1`. -/
theorem rpow_mul_pow_eq_rpow_add_of_nonneg {x α : ℝ} (hx : 0 ≤ x) (hα : -1 < α) (m : ℕ) :
    x ^ α * x ^ m = x ^ (α + m) := by
  rcases m with _ | m
  · simp
  · rw [Real.rpow_add_natCast' hx (by push_cast; linarith)]

/-- **The even moments** of `(1 − t²)^α`: for `α > −1`,
`∫_{−1}^{1} (1 − t²)^α t^{2n} dt = √π Γ(α + 1) (1/2)_n / Γ(α + n + 3/2)`, by
`t^{2n} = (1 − (1 − t²))ⁿ`, the total masses `integral_gegenbauerWeight` and Chu–Vandermonde. -/
theorem integral_one_sub_sq_rpow_mul_pow_two_mul {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ α * t ^ (2 * n) =
      √π * Gamma (α + 1) * (ascPochhammer ℝ n).eval (1 / 2) / Gamma (α + n + 3 / 2) := by
  have hexp : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, (1 - t ^ 2) ^ α * t ^ (2 * n) =
      ∑ m ∈ range (n + 1), (n.choose m : ℝ) * (-1) ^ m * (1 - t ^ 2) ^ (α + m) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have ht2 : t ^ (2 * n) = (-(1 - t ^ 2) + 1) ^ n := by rw [pow_mul]; ring
    rw [ht2, add_pow, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, neg_pow, ← rpow_mul_pow_eq_rpow_add_of_nonneg h0 hα]
    ring
  rw [integral_congr hexp, integral_finsetSum]
  swap
  · intro m _
    refine IntervalIntegrable.const_mul ?_ _
    exact intervalIntegrable_gegenbauerWeight (by have := m.cast_nonneg (α := ℝ); linarith)
  have hm : ∀ m ∈ range (n + 1), ∫ t in (-1 : ℝ)..1, (n.choose m : ℝ) * (-1) ^ m *
      (1 - t ^ 2) ^ (α + m) = (n.choose m : ℝ) * (-1) ^ m *
        (√π * Gamma (α + 1 + m) / Gamma (α + 3 / 2 + m)) := by
    intro m _
    rw [intervalIntegral.integral_const_mul]
    have := integral_gegenbauerWeight (μ := α + m + 1 / 2)
      (by have := m.cast_nonneg (α := ℝ); linarith)
    rw [show α + m + 1 / 2 - 1 / 2 = α + m by ring, show α + m + 1 / 2 + 1 / 2 = α + 1 + m by ring,
      show α + m + 1 / 2 + 1 = α + 3 / 2 + m by ring] at this
    rw [this]
  rw [sum_congr rfl hm]
  have hV := sum_antidiagonal_choose_mul_ascPochhammer n (α + 1) (α + 3 / 2)
  rw [show α + 3 / 2 - (α + 1) = 1 / 2 by ring] at hV
  rw [← hV, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (n.choose i : ℝ) *
    ((-1) ^ i * (ascPochhammer ℝ i).eval (α + 1) * (ascPochhammer ℝ j).eval (α + 3 / 2 + i))),
    mul_sum, sum_div]
  refine sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have h1 := Gamma_add_nat_eq_ascPochhammer_mul (x := α + 1) (by linarith) m
  have h2 := Gamma_add_nat_eq_ascPochhammer_mul (x := α + 3 / 2 + m)
    (by have := m.cast_nonneg (α := ℝ); linarith) (n - m)
  rw [Nat.cast_sub hmn, show α + 3 / 2 + m + (n - m) = α + n + 3 / 2 by ring] at h2
  have hG : 0 < Gamma (α + 3 / 2 + m) :=
    Gamma_pos_of_pos (by have := m.cast_nonneg (α := ℝ); linarith)
  have hQ := (ascPochhammer_pos (n - m) (α + 3 / 2 + m)
    (by have := m.cast_nonneg (α := ℝ); linarith)).ne'
  rw [h1, h2]
  generalize Gamma (α + 3 / 2 + m) = G at hG ⊢
  generalize (ascPochhammer ℝ (n - m)).eval (α + 3 / 2 + m) = Q at hQ ⊢
  field_simp

/-! ### Odd `k` -/

/-- For odd `k` the integrand `(1 − t²)^α C_k^λ(t)` is odd, so its integral vanishes. -/
theorem integral_one_sub_sq_rpow_mul_gegenbauer_odd (α lam : ℝ) (j : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ α * (gegenbauerPolynomial lam (2 * j + 1)).eval t = 0 := by
  have hodd : ∀ t : ℝ, (1 - (-t) ^ 2) ^ α * (gegenbauerPolynomial lam (2 * j + 1)).eval (-t) =
      -((1 - t ^ 2) ^ α * (gegenbauerPolynomial lam (2 * j + 1)).eval t) := by
    intro t
    rw [gegenbauerPolynomial_eval_neg, neg_sq,
      show (-1 : ℝ) ^ (2 * j + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
    ring
  have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
    (fun t => (1 - t ^ 2) ^ α * (gegenbauerPolynomial lam (2 * j + 1)).eval t)
  simp only [hodd, intervalIntegral.integral_neg, neg_neg] at h
  linarith

/-! ### Even `k` -/

/-- `(2y)_{2j} = 4^j (y)_j (y + 1/2)_j`. -/
theorem ascPochhammer_eval_two_mul (y : ℝ) (j : ℕ) :
    (ascPochhammer ℝ (2 * j)).eval (2 * y) =
      4 ^ j * (ascPochhammer ℝ j).eval y * (ascPochhammer ℝ j).eval (y + 1 / 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    ring

/-- `(2j)! = 4^j j! (1/2)_j`. -/
theorem factorial_two_mul_eq (j : ℕ) :
    (((2 * j) ! : ℕ) : ℝ) = 4 ^ j * (j ! : ℝ) * (ascPochhammer ℝ j).eval (1 / 2) := by
  have h := ascPochhammer_eval_two_mul (1 / 2) j
  rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    ascPochhammer_eval_one, ascPochhammer_eval_one] at h
  rw [h]
  ring

/-- `Γ(1/2 − j) (−1)^j (1/2)_j = √π`. -/
theorem Gamma_one_half_sub_nat_mul (j : ℕ) :
    Gamma (1 / 2 - j) * ((-1) ^ j * (ascPochhammer ℝ j).eval (1 / 2)) = √π := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, pow_zero, ascPochhammer_zero, eval_one, mul_one]
    exact Real.Gamma_one_half_eq
  | succ j ih =>
    have h := Real.Gamma_add_one (s := 1 / 2 - ((j + 1 : ℕ) : ℝ)) (by
      intro h0
      have : (2 : ℝ) * (j + 1) = 1 := by push_cast at h0; linarith
      have : (2 : ℕ) * (j + 1) = 1 := by exact_mod_cast this
      omega)
    rw [show 1 / 2 - ((j + 1 : ℕ) : ℝ) + 1 = 1 / 2 - j by push_cast; ring] at h
    rw [← ih, h, ascPochhammer_succ_eval]
    push_cast
    ring

/-- **The even case** of (4), before the `Γ` algebra: for `α > −1`,
`∫_{−1}^{1} (1 − t²)^α C_{2j}^λ(t) dt
 = √π Γ(α + 1) (λ)_j (−1)^j (α − λ + 3/2 − j)_j / (j! Γ(α + 3/2 + j))`. -/
theorem integral_one_sub_sq_rpow_mul_gegenbauer_even {α : ℝ} (hα : -1 < α) (lam : ℝ) (j : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ α * (gegenbauerPolynomial lam (2 * j)).eval t =
      √π * Gamma (α + 1) * (ascPochhammer ℝ j).eval lam * (-1) ^ j *
          (ascPochhammer ℝ j).eval (α - lam + 3 / 2 - j) /
        ((j ! : ℝ) * Gamma (α + 3 / 2 + j)) := by
  have hsum : ∀ t, (1 - t ^ 2) ^ α * (gegenbauerPolynomial lam (2 * j)).eval t =
      ∑ i ∈ range (j + 1), gegenbauerTermCoeff lam (2 * j) i *
        ((1 - t ^ 2) ^ α * t ^ (2 * (j - i))) := by
    intro t
    rw [gegenbauerPolynomial_eval_eq_sum, show 2 * j / 2 = j by omega, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show 2 * j - 2 * i = 2 * (j - i) by omega]
    ring
  simp_rw [hsum]
  rw [integral_finsetSum]
  swap
  · intro i _
    exact ((intervalIntegrable_gegenbauerWeight hα).mul_continuousOn
      (continuous_pow _).continuousOn).const_mul _
  simp_rw [intervalIntegral.integral_const_mul, integral_one_sub_sq_rpow_mul_pow_two_mul hα]
  have hV := sum_antidiagonal_choose_mul_ascPochhammer j (lam + j) (α + 3 / 2)
  rw [show α + 3 / 2 - (lam + j) = α - lam + 3 / 2 - j by ring] at hV
  rw [← hV, mul_sum, sum_div, ← sum_range_reflect, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun m i => √π * Gamma (α + 1) * (ascPochhammer ℝ j).eval lam * (-1) ^ j *
      ((j.choose m : ℝ) * ((-1) ^ m * (ascPochhammer ℝ m).eval (lam + j) *
        (ascPochhammer ℝ i).eval (α + 3 / 2 + m))) / ((j ! : ℝ) * Gamma (α + 3 / 2 + j)))]
  refine sum_congr rfl fun m hm => ?_
  have hmj : m ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hm)
  obtain ⟨i, rfl⟩ : ∃ i, j = m + i := ⟨j - m, by omega⟩
  rw [show m + i + 1 - 1 - m = i by omega, show m + i - i = m by omega,
    show m + i - m = i by omega]
  simp only [gegenbauerTermCoeff]
  rw [show 2 * (m + i) - i = m + i + m by omega, show 2 * (m + i) - 2 * i = 2 * m by omega,
    ascPochhammer_eval_add, factorial_two_mul_eq, ← Nat.add_choose_mul_factorial_mul_factorial m i,
    ← Nat.choose_symm_add]
  have hG := Gamma_add_nat_eq_ascPochhammer_mul (x := α + 3 / 2 + m)
    (by have := m.cast_nonneg (α := ℝ); linarith) i
  rw [show α + 3 / 2 + m + i = α + 3 / 2 + ((m + i : ℕ) : ℝ) by push_cast; ring] at hG
  rw [hG, show α + m + 3 / 2 = α + 3 / 2 + m by ring]
  have hG0 : 0 < Gamma (α + 3 / 2 + m) :=
    Gamma_pos_of_pos (by have := m.cast_nonneg (α := ℝ); linarith)
  have hQ := (ascPochhammer_pos i (α + 3 / 2 + m)
    (by have := m.cast_nonneg (α := ℝ); linarith)).ne'
  have hH := (ascPochhammer_pos m (1 / 2 : ℝ) (by norm_num)).ne'
  have hc : (((m + i).choose m : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right m i)).ne'
  have hmf : (m ! : ℝ) ≠ 0 := by positivity
  have hif : (i ! : ℝ) ≠ 0 := by positivity
  generalize Gamma (α + 3 / 2 + m) = G at hG0 ⊢
  generalize (ascPochhammer ℝ i).eval (α + 3 / 2 + m) = Q at hQ ⊢
  generalize (ascPochhammer ℝ m).eval (1 / 2 : ℝ) = H at hH ⊢
  rw [pow_add, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
  push_cast
  rcases neg_one_pow_eq_or ℝ m with h | h <;> rw [h] <;> field_simp

/-! ### The expansion in powers of `(1 − t)/2` -/

/-- `(−k)_k = (−1)^k k!`. -/
theorem ascPochhammer_eval_neg_natCast_self (k : ℕ) :
    (ascPochhammer ℝ k).eval (-(k : ℝ)) = (-1) ^ k * (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
      show -((k + 1 : ℕ) : ℝ) + 1 = -(k : ℝ) by push_cast; ring, ih, Nat.factorial_succ]
    push_cast
    ring

/-- The coefficient `(2λ)_k/k! · (−k)_n (k + 2λ)_n / ((λ + 1/2)_n n!)` of `((1 − t)/2)ⁿ` in
`C_k^λ(t)`. -/
def gegenbauerShiftedCoeff (lam : ℝ) (k n : ℕ) : ℝ :=
  (ascPochhammer ℝ k).eval (2 * lam) / (k ! : ℝ) *
    ((ascPochhammer ℝ n).eval (-(k : ℝ)) * (ascPochhammer ℝ n).eval (k + 2 * lam) /
      ((ascPochhammer ℝ n).eval (lam + 1 / 2) * (n ! : ℝ)))

/-- The polynomial `∑_{n ≤ k} a_n uⁿ` with `a_n = gegenbauerShiftedCoeff λ k n`. -/
def gegenbauerShiftedPolynomial (lam : ℝ) (k : ℕ) : ℝ[X] :=
  ∑ n ∈ range (k + 1), C (gegenbauerShiftedCoeff lam k n) * X ^ n

/-- `a_n = 0` for `n > k`, as `(−k)_n = 0`. -/
theorem gegenbauerShiftedCoeff_of_lt (lam : ℝ) {k n : ℕ} (h : k < n) :
    gegenbauerShiftedCoeff lam k n = 0 := by
  rw [gegenbauerShiftedCoeff, ascPochhammer_eval_neg_coe_nat_of_lt h]
  simp

/-- The coefficients of `gegenbauerShiftedPolynomial λ k` are the `a_n`. -/
theorem coeff_gegenbauerShiftedPolynomial (lam : ℝ) (k i : ℕ) :
    (gegenbauerShiftedPolynomial lam k).coeff i = gegenbauerShiftedCoeff lam k i := by
  rw [gegenbauerShiftedPolynomial, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [gegenbauerShiftedCoeff_of_lt lam (by simp at h; omega)]

/-- The coefficient of `uⁱ` in `u(1 − u) q'' + (c − e u) q' + κ q` is
`(i + 1)(i + c) q_{i+1} + (κ − i(i − 1) − e i) q_i`. -/
theorem coeff_hypergeometricOperator (q : ℝ[X]) (c e κ : ℝ) (i : ℕ) :
    (X * (1 - X) * derivative (derivative q) + (C c - C e * X) * derivative q + C κ * q).coeff i =
      ((i : ℝ) + 1) * ((i : ℝ) + c) * q.coeff (i + 1) +
        (κ - (i : ℝ) * ((i : ℝ) - 1) - e * i) * q.coeff i := by
  have hE : X * (1 - X) * derivative (derivative q) + (C c - C e * X) * derivative q + C κ * q =
      X * derivative (derivative q) - X ^ 2 * derivative (derivative q) +
        C c * derivative q - C e * (X * derivative q) + C κ * q := by ring
  rw [hE]
  simp only [coeff_add, coeff_sub, coeff_C_mul]
  rcases i with _ | _ | i
  · simp [coeff_derivative]
  · simp [coeff_derivative, coeff_X_pow_mul']
    ring
  · rw [coeff_X_mul, coeff_X_pow_mul', ite_eq_left (by omega), coeff_X_mul, coeff_derivative,
      coeff_derivative, coeff_derivative, coeff_derivative, coeff_derivative,
      show i + 2 - 2 = i by omega]
    push_cast
    ring

/-- **The hypergeometric equation** `u(1 − u) q'' + (λ + 1/2 − (2λ + 1) u) q' + k(k + 2λ) q = 0`
for `q = gegenbauerShiftedPolynomial λ k`, `λ > −1/2`. -/
theorem gegenbauerShiftedPolynomial_differentialEquation {lam : ℝ} (hlam : -1 / 2 < lam)
    (k : ℕ) :
    X * (1 - X) * derivative (derivative (gegenbauerShiftedPolynomial lam k)) +
        (C (lam + 1 / 2) - C (2 * lam + 1) * X) * derivative (gegenbauerShiftedPolynomial lam k) +
        C ((k : ℝ) * (k + 2 * lam)) * gegenbauerShiftedPolynomial lam k = 0 := by
  ext i
  rw [coeff_hypergeometricOperator, coeff_zero, coeff_gegenbauerShiftedPolynomial,
    coeff_gegenbauerShiftedPolynomial, gegenbauerShiftedCoeff, gegenbauerShiftedCoeff,
    ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ]
  have h1 := (ascPochhammer_pos i (lam + 1 / 2) (by linarith)).ne'
  have h2 : lam + 1 / 2 + i ≠ 0 := by have := i.cast_nonneg (α := ℝ); linarith
  have h3 : (i ! : ℝ) ≠ 0 := by positivity
  push_cast
  generalize (ascPochhammer ℝ i).eval (lam + 1 / 2) = P1 at h1 ⊢
  generalize (ascPochhammer ℝ i).eval (-(k : ℝ)) = P2
  generalize (ascPochhammer ℝ i).eval ((k : ℝ) + 2 * lam) = P3
  generalize (ascPochhammer ℝ k).eval (2 * lam) = P4
  generalize (i ! : ℝ) = F at h3 ⊢
  generalize hE : lam + 1 / 2 + (i : ℝ) = E at h2 ⊢
  field_simp
  subst hE
  ring

/-- The affine change `u = (1 − t)/2`. -/
abbrev gegenbauerShiftedSubst : ℝ[X] := C (-1 / 2) * X + C (1 / 2)

/-- `q((1 − t)/2)` solves the Gegenbauer equation for `q = gegenbauerShiftedPolynomial λ k`. -/
theorem gegenbauerShiftedPolynomial_comp_differentialEquation {lam : ℝ} (hlam : -1 / 2 < lam)
    (k : ℕ) :
    (1 - X ^ 2) * derivative (derivative
        ((gegenbauerShiftedPolynomial lam k).comp gegenbauerShiftedSubst)) -
      C (2 * lam + 1) * X *
        derivative ((gegenbauerShiftedPolynomial lam k).comp gegenbauerShiftedSubst) +
      C ((k : ℝ) * (k + 2 * lam)) *
        (gegenbauerShiftedPolynomial lam k).comp gegenbauerShiftedSubst = 0 := by
  set q := gegenbauerShiftedPolynomial lam k
  have hq : derivative gegenbauerShiftedSubst = C (-1 / 2) := by simp [gegenbauerShiftedSubst]
  have h1 : derivative (q.comp gegenbauerShiftedSubst) =
      C (-1 / 2) * (derivative q).comp gegenbauerShiftedSubst := by
    rw [derivative_comp, hq]
  have h2 : derivative (derivative (q.comp gegenbauerShiftedSubst)) =
      C (1 / 4) * (derivative (derivative q)).comp gegenbauerShiftedSubst := by
    rw [h1, derivative_C_mul, derivative_comp, hq, ← mul_assoc, ← C_mul]
    norm_num
  rw [h2, h1]
  refine Polynomial.funext fun t => ?_
  have hE := congrArg (fun r => r.eval ((1 - t) / 2))
    (gegenbauerShiftedPolynomial_differentialEquation hlam k)
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C, eval_zero] at hE
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, eval_zero,
    eval_comp]
  rw [show (-1 / 2 * t + 1 / 2 : ℝ) = (1 - t) / 2 by ring]
  linear_combination hE

/-- **The expansion of `C_k^λ` in powers of `(1 − t)/2`** [DLMF, (18.5.7) with Table 18.9.1's
`C_k^λ = (2λ)_k/(λ + 1/2)_k P_k^{(λ−1/2, λ−1/2)}`]: for `λ > 0`,
`C_k^λ(t) = (2λ)_k/k! ∑_{n ≤ k} (−k)_n (k + 2λ)_n / ((λ + 1/2)_n n!) ((1 − t)/2)ⁿ`. -/
theorem gegenbauerPolynomial_eq_comp_shifted {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    gegenbauerPolynomial lam k =
      (gegenbauerShiftedPolynomial lam k).comp gegenbauerShiftedSubst := by
  have hq1 : gegenbauerShiftedSubst.natDegree = 1 := natDegree_linear (by norm_num)
  have hdeg : (gegenbauerShiftedPolynomial lam k).natDegree ≤ k :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [coeff_gegenbauerShiftedPolynomial, gegenbauerShiftedCoeff_of_lt lam hi]
  have hak : gegenbauerShiftedCoeff lam k k =
      (ascPochhammer ℝ k).eval (2 * lam) / (k ! : ℝ) * ((-1) ^ k * (k ! : ℝ) *
        (ascPochhammer ℝ k).eval (k + 2 * lam) /
          ((ascPochhammer ℝ k).eval (lam + 1 / 2) * (k ! : ℝ))) := by
    rw [gegenbauerShiftedCoeff, ascPochhammer_eval_neg_natCast_self]
  have hA := (ascPochhammer_pos k (2 * lam) (by positivity)).ne'
  have hB := (ascPochhammer_pos k ((k : ℝ) + 2 * lam) (by positivity)).ne'
  have hC := (ascPochhammer_pos k (lam + 1 / 2) (by positivity)).ne'
  have hL := (ascPochhammer_pos k lam hlam).ne'
  have hkf : (k ! : ℝ) ≠ 0 := by positivity
  have hne : gegenbauerShiftedCoeff lam k k ≠ 0 := by
    rw [hak]
    have : ((-1 : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
    positivity
  have hS : (gegenbauerShiftedPolynomial lam k).natDegree = k :=
    natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rwa [coeff_gegenbauerShiftedPolynomial])
  refine (eq_gegenbauerPolynomial_of_differentialEquation
    (gegenbauerShiftedPolynomial_comp_differentialEquation (by linarith) k) ?_ ?_ ?_).symm
  · calc _ ≤ (gegenbauerShiftedPolynomial lam k).natDegree * gegenbauerShiftedSubst.natDegree :=
          natDegree_comp_le
      _ = k := by rw [hS, hq1, mul_one]
  · have h := coeff_comp_degree_mul_degree (p := gegenbauerShiftedPolynomial lam k)
      (q := gegenbauerShiftedSubst) (by rw [hq1]; exact one_ne_zero)
    rw [hS, hq1, mul_one, leadingCoeff_linear (by norm_num), leadingCoeff, hS,
      coeff_gegenbauerShiftedPolynomial] at h
    rw [h, coeff_gegenbauerPolynomial_self, hak]
    have h2 : (ascPochhammer ℝ k).eval (2 * lam) * (ascPochhammer ℝ k).eval (k + 2 * lam) =
        4 ^ k * (ascPochhammer ℝ k).eval lam * (ascPochhammer ℝ k).eval (lam + 1 / 2) := by
      rw [← ascPochhammer_eval_two_mul, show 2 * k = k + k by ring, ascPochhammer_eval_add,
        add_comm (2 * lam)]
    rw [show (-1 / 2 : ℝ) ^ k = (-1) ^ k / 2 ^ k by rw [div_pow],
      show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num] at *
    generalize (ascPochhammer ℝ k).eval (2 * lam) = A at hA h2 ⊢
    generalize (ascPochhammer ℝ k).eval ((k : ℝ) + 2 * lam) = B at hB h2 ⊢
    generalize (ascPochhammer ℝ k).eval (lam + 1 / 2) = D at hC h2 ⊢
    generalize (ascPochhammer ℝ k).eval lam = L at hL h2 ⊢
    generalize (k ! : ℝ) = F at hkf ⊢
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    rcases neg_one_pow_eq_or ℝ k with h | h <;> rw [h] <;> field_simp <;> linear_combination h2
  · intro i _
    have : (0 : ℝ) ≤ i := i.cast_nonneg
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith

/-- **The moments in `(1 − t)/2`**: for `α > −1`,
`∫_{−1}^{1} (1 − t²)^α ((1 − t)/2)ⁿ dt = 2^{2α+1} Γ(α + 1) Γ(α + n + 1) / Γ(2α + n + 2)`, by
`t = 2s − 1` and the Beta integral. -/
theorem integral_one_sub_sq_rpow_mul_one_sub_div_two_pow {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ α * ((1 - t) / 2) ^ n =
      2 ^ (2 * α + 1) * Gamma (α + 1) * Gamma (α + n + 1) / Gamma (2 * α + n + 2) := by
  have hsub := intervalIntegral.integral_comp_mul_sub (a := 0) (b := 1)
    (fun t : ℝ => (1 - t ^ 2) ^ α * ((1 - t) / 2) ^ n) (two_ne_zero' ℝ) 1
  simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
    smul_eq_mul] at hsub
  have hcongr : (∫ s in (0 : ℝ)..1, (1 - (2 * s - 1) ^ 2) ^ α * ((1 - (2 * s - 1)) / 2) ^ n) =
      ∫ s in (0 : ℝ)..1, (4 : ℝ) ^ α * (s ^ α * (1 - s) ^ (α + n)) := by
    refine integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have h1 : 0 ≤ 1 - s := by linarith [hs.2]
    rw [← rpow_mul_pow_eq_rpow_add_of_nonneg h1 hα, show (1 - (2 * s - 1)) / 2 = 1 - s by ring,
      show 1 - (2 * s - 1) ^ 2 = 4 * (s * (1 - s)) by ring,
      Real.mul_rpow (by norm_num) (mul_nonneg hs.1 h1), Real.mul_rpow hs.1 h1]
    ring
  have hn := n.cast_nonneg (α := ℝ)
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_rpow_mul_one_sub_rpow hα (by linarith)] at hsub
  have hI : ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ α * ((1 - t) / 2) ^ n =
      2 * (4 : ℝ) ^ α * (Gamma (α + 1) * Gamma (α + n + 1) / Gamma (α + (α + n) + 2)) := by
    rw [mul_assoc, hsub]
    ring
  rw [hI, show α + (α + n) + 2 = 2 * α + n + 2 by ring,
    show (2 : ℝ) * (4 : ℝ) ^ α = 2 ^ (2 * α + 1) by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]]
  ring

/-- **The terminating hypergeometric series** `₃F₂(−k, b, c; d, e; 1)
= ∑_{n ≤ k} (−k)_n (b)_n (c)_n / ((d)_n (e)_n n!)`. -/
def terminating3F2 (k : ℕ) (b c d e : ℝ) : ℝ :=
  ∑ n ∈ range (k + 1), (ascPochhammer ℝ n).eval (-(k : ℝ)) * (ascPochhammer ℝ n).eval b *
    (ascPochhammer ℝ n).eval c /
      ((ascPochhammer ℝ n).eval d * (ascPochhammer ℝ n).eval e * (n ! : ℝ))

/-- **[GR, 7.311.3], `α = β`**: for `α > −1`, `λ > 0`,
`∫_{−1}^{1} (1 − t²)^α C_k^λ(t) dt
 = 2^{2α+1} Γ(α + 1)² Γ(k + 2λ)/(k! Γ(2λ) Γ(2α + 2)) ₃F₂(−k, k + 2λ, α + 1; λ + 1/2, 2α + 2; 1)`. -/
theorem integral_one_sub_sq_rpow_mul_gegenbauer_eq_terminating3F2 {α lam : ℝ} (hα : -1 < α)
    (hlam : 0 < lam) (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ α * (gegenbauerPolynomial lam k).eval t =
      2 ^ (2 * α + 1) * Gamma (α + 1) ^ 2 * Gamma (k + 2 * lam) /
        ((k ! : ℝ) * Gamma (2 * lam) * Gamma (2 * α + 2)) *
        terminating3F2 k (k + 2 * lam) (α + 1) (lam + 1 / 2) (2 * α + 2) := by
  have hexp : ∀ t, (1 - t ^ 2) ^ α * (gegenbauerPolynomial lam k).eval t =
      ∑ n ∈ range (k + 1), gegenbauerShiftedCoeff lam k n *
        ((1 - t ^ 2) ^ α * ((1 - t) / 2) ^ n) := by
    intro t
    rw [gegenbauerPolynomial_eq_comp_shifted hlam, eval_comp, gegenbauerShiftedPolynomial,
      eval_finsetSum, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add]
    rw [show (-1 / 2 * t + 1 / 2 : ℝ) = (1 - t) / 2 by ring]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum]
  swap
  · intro n _
    exact ((intervalIntegrable_gegenbauerWeight hα).mul_continuousOn
      ((continuous_const.sub continuous_id).div_const 2 |>.pow n).continuousOn).const_mul _
  simp_rw [intervalIntegral.integral_const_mul,
    integral_one_sub_sq_rpow_mul_one_sub_div_two_pow hα]
  rw [terminating3F2, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have hn := n.cast_nonneg (α := ℝ)
  have h1 := Gamma_add_nat_eq_ascPochhammer_mul (x := α + 1) (by linarith) n
  have h2 := Gamma_add_nat_eq_ascPochhammer_mul (x := 2 * α + 2) (by linarith) n
  have h3 := Gamma_add_nat_eq_ascPochhammer_mul (x := 2 * lam) (by linarith) k
  rw [show α + n + 1 = α + 1 + n by ring, show 2 * α + n + 2 = 2 * α + 2 + n by ring, h1, h2,
    show (k : ℝ) + 2 * lam = 2 * lam + k by ring, h3, gegenbauerShiftedCoeff,
    show 2 * lam + (k : ℝ) = k + 2 * lam by ring]
  have hP1 := (ascPochhammer_pos n (α + 1) (by linarith)).ne'
  have hP2 := (ascPochhammer_pos n (2 * α + 2) (by linarith)).ne'
  have hP3 := (ascPochhammer_pos n (lam + 1 / 2) (by linarith)).ne'
  have hG1 := (Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne'
  have hG2 := (Gamma_pos_of_pos (by linarith : 0 < 2 * α + 2)).ne'
  have hG3 := (Gamma_pos_of_pos (by linarith : 0 < 2 * lam)).ne'
  have hnf : (n ! : ℝ) ≠ 0 := by positivity
  have hkf : (k ! : ℝ) ≠ 0 := by positivity
  generalize (ascPochhammer ℝ n).eval (α + 1) = Q1 at hP1 ⊢
  generalize (ascPochhammer ℝ n).eval (2 * α + 2) = Q2 at hP2 ⊢
  generalize (ascPochhammer ℝ n).eval (lam + 1 / 2) = Q3 at hP3 ⊢
  generalize Gamma (α + 1) = G1 at hG1 ⊢
  generalize Gamma (2 * α + 2) = G2 at hG2 ⊢
  generalize Gamma (2 * lam) = G3 at hG3 ⊢
  field_simp

/-- **(4)**: for `α > −1`, `λ > 0` and `α − λ + 3/2 > 0`,
`∫_{−1}^{1} (1 − t²)^α C_k^λ(t) dt = √π 2^{2α+1} Γ(α + 1)² Γ(k + 2λ) Γ(α + 3/2) Γ(λ + 1/2)
 Γ((2α − 2λ + 3)/2) / (k! Γ(2λ) Γ(2α + 2) Γ((−k + 1)/2) Γ((k + 2λ + 1)/2) Γ((2α + 3 + k)/2)
 Γ((2α − 2λ + 3 − k)/2))`. -/
theorem integral_one_sub_sq_rpow_mul_gegenbauer {α lam : ℝ} (hα : -1 < α) (hlam : 0 < lam)
    (hαlam : 0 < α - lam + 3 / 2) (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ α * (gegenbauerPolynomial lam k).eval t =
      √π * 2 ^ (2 * α + 1) * Gamma (α + 1) ^ 2 * Gamma (k + 2 * lam) * Gamma (α + 3 / 2) *
          Gamma (lam + 1 / 2) * Gamma ((2 * α - 2 * lam + 3) / 2) /
        ((k ! : ℝ) * Gamma (2 * lam) * Gamma (2 * α + 2) * Gamma ((-(k : ℝ) + 1) / 2) *
          Gamma ((k + 2 * lam + 1) / 2) * Gamma ((2 * α + 3 + k) / 2) *
          Gamma ((2 * α - 2 * lam + 3 - k) / 2)) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  swap
  · rw [integral_one_sub_sq_rpow_mul_gegenbauer_odd,
      show (-((2 * j + 1 : ℕ) : ℝ) + 1) / 2 = -(j : ℝ) by push_cast; ring,
      Gamma_neg_nat_eq_zero]
    simp
  rw [integral_one_sub_sq_rpow_mul_gegenbauer_even hα lam j]
  set x := α - lam + 3 / 2 with hx
  have hj0 := j.cast_nonneg (α := ℝ)
  rw [show (2 * α - 2 * lam + 3) / 2 = x by rw [hx]; ring,
    show (-((2 * j : ℕ) : ℝ) + 1) / 2 = 1 / 2 - j by push_cast; ring,
    show ((((2 * j : ℕ) : ℝ) + 2 * lam + 1) / 2) = lam + 1 / 2 + j by push_cast; ring,
    show (((2 * j : ℕ) : ℝ) + 2 * lam) = 2 * lam + ((2 * j : ℕ) : ℝ) by ring,
    show (2 * α + 3 + ((2 * j : ℕ) : ℝ)) / 2 = α + 3 / 2 + j by push_cast; ring,
    show (2 * α - 2 * lam + 3 - ((2 * j : ℕ) : ℝ)) / 2 = x - j by rw [hx]; push_cast; ring,
    Gamma_add_nat_eq_ascPochhammer_mul (by positivity : 0 < 2 * lam),
    ascPochhammer_eval_two_mul,
    Gamma_add_nat_eq_ascPochhammer_mul (by positivity : 0 < lam + 1 / 2),
    factorial_two_mul_eq]
  have hdup := Real.Gamma_mul_Gamma_add_half (α + 1)
  rw [show α + 1 + 1 / 2 = α + 3 / 2 by ring, show 2 * (α + 1) = 2 * α + 2 by ring,
    show 1 - (2 * α + 2) = -(2 * α + 1) by ring, Real.rpow_neg (by norm_num)] at hdup
  have hP : 0 < (2 : ℝ) ^ (2 * α + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hhalf := Gamma_one_half_sub_nat_mul j
  have hH := (ascPochhammer_pos j (1 / 2 : ℝ) (by norm_num)).ne'
  have hΓ1 : 0 < Gamma (α + 1) := Gamma_pos_of_pos (by linarith)
  have hΓ2 : 0 < Gamma (α + 3 / 2) := Gamma_pos_of_pos (by linarith)
  have hΓ3 : 0 < Gamma (2 * α + 2) := Gamma_pos_of_pos (by linarith)
  have hΓ4 : 0 < Gamma (2 * lam) := Gamma_pos_of_pos (by linarith)
  have hΓ5 : 0 < Gamma (lam + 1 / 2) := Gamma_pos_of_pos (by linarith)
  have hΓ6 : 0 < Gamma (α + 3 / 2 + j) := Gamma_pos_of_pos (by linarith)
  have hL1 := (ascPochhammer_pos j lam hlam).ne'
  have hL2 := (ascPochhammer_pos j (lam + 1 / 2) (by linarith)).ne'
  have hjf : (j ! : ℝ) ≠ 0 := by positivity
  rw [← Gamma_div_Gamma_sub_nat hαlam j]
  by_cases hz : Gamma (x - j) = 0
  · rw [hz]
    simp
  generalize Gamma (x - j) = Z at hz ⊢
  generalize Gamma (1 / 2 - j) = S at hhalf ⊢
  generalize Gamma (2 * α + 2) = D at hdup hΓ3 ⊢
  generalize (2 : ℝ) ^ (2 * α + 1) = P at hP hdup ⊢
  generalize (ascPochhammer ℝ j).eval (1 / 2 : ℝ) = H at hhalf hH ⊢
  have hS : S ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hhalf
    exact hpi.ne hhalf
  have hD : D = Gamma (α + 1) * Gamma (α + 3 / 2) * P / √π := by
    rw [hdup]
    field_simp
  subst hD
  clear hdup hΓ3
  generalize Gamma (α + 3 / 2) = A2 at hΓ2 ⊢
  generalize Gamma (α + 3 / 2 + j) = A6 at hΓ6 ⊢
  generalize Gamma (α + 1) = A1 at hΓ1 ⊢
  generalize Gamma (2 * lam) = A4 at hΓ4 ⊢
  generalize Gamma (lam + 1 / 2) = A5 at hΓ5 ⊢
  generalize (ascPochhammer ℝ j).eval (lam + 1 / 2) = L2 at hL2 ⊢
  generalize (ascPochhammer ℝ j).eval lam = L1 at hL1 ⊢
  rcases neg_one_pow_eq_or ℝ j with h | h <;> rw [h] at hhalf ⊢
  · have hS' : S = √π / H := by rw [← hhalf]; field_simp
    subst hS'
    field_simp
  · have hS' : S = -√π / H := by rw [← hhalf]; field_simp
    subst hS'
    field_simp

/-- **Watson's theorem**, terminating form `a = −k` [Erdélyi et al., 4.4 (6)]:
`₃F₂(−k, b, c; (b − k + 1)/2, 2c; 1)
 = √π Γ(c + 1/2) Γ((b − k + 1)/2) Γ((1 + k − b + 2c)/2) /
   (Γ((1 − k)/2) Γ((b + 1)/2) Γ((1 + k + 2c)/2) Γ((1 − b + 2c)/2))`,
with `Γ` at its poles read as `0` and `x/0 = 0` (both sides vanish for odd `k`). -/
theorem terminating3F2_watson (k : ℕ) {b c : ℝ} (hc : 0 < c) (hb : 0 < (b - k + 1) / 2)
    (hbc : 0 < (1 + k - b + 2 * c) / 2) (hbk : (k : ℝ) < b) :
    terminating3F2 k b c ((b - k + 1) / 2) (2 * c) =
      √π * Gamma (c + 1 / 2) * Gamma ((b - k + 1) / 2) * Gamma ((1 + k - b + 2 * c) / 2) /
        (Gamma ((1 - k) / 2) * Gamma ((b + 1) / 2) * Gamma ((1 + k + 2 * c) / 2) *
          Gamma ((1 - b + 2 * c) / 2)) := by
  obtain ⟨α, rfl⟩ : ∃ α, c = α + 1 := ⟨c - 1, by ring⟩
  obtain ⟨lam, rfl⟩ : ∃ lam, b = k + 2 * lam := ⟨(b - k) / 2, by ring⟩
  have hα : -1 < α := by linarith
  have hlam : 0 < lam := by linarith
  have hαlam : 0 < α - lam + 3 / 2 := by linarith
  have hGR := integral_one_sub_sq_rpow_mul_gegenbauer_eq_terminating3F2 hα hlam k
  rw [integral_one_sub_sq_rpow_mul_gegenbauer hα hlam hαlam k] at hGR
  rw [show ((k : ℝ) + 2 * lam - k + 1) / 2 = lam + 1 / 2 by ring,
    show 2 * (α + 1) = 2 * α + 2 by ring]
  have hP : 0 < (2 : ℝ) ^ (2 * α + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hG1 := (Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne'
  have hG2 := (Gamma_pos_of_pos (by have := k.cast_nonneg (α := ℝ); linarith :
    0 < (k : ℝ) + 2 * lam)).ne'
  have hG3 := (Gamma_pos_of_pos (by linarith : 0 < 2 * lam)).ne'
  have hG4 := (Gamma_pos_of_pos (by linarith : 0 < 2 * α + 2)).ne'
  have hkf : (k ! : ℝ) ≠ 0 := by positivity
  have hpre : 2 ^ (2 * α + 1) * Gamma (α + 1) ^ 2 * Gamma (k + 2 * lam) /
      ((k ! : ℝ) * Gamma (2 * lam) * Gamma (2 * α + 2)) ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hP.ne' (pow_ne_zero _ hG1)) hG2)
      (mul_ne_zero (mul_ne_zero hkf hG3) hG4)
  refine mul_left_cancel₀ hpre ?_
  rw [← hGR, show α + 1 + 1 / 2 = α + 3 / 2 by ring,
    show (1 + (k : ℝ) - (k + 2 * lam) + (2 * α + 2)) / 2 = (2 * α - 2 * lam + 3) / 2 by ring,
    show (1 - (k : ℝ)) / 2 = (-(k : ℝ) + 1) / 2 by ring,
    show (1 + (k : ℝ) + (2 * α + 2)) / 2 = (2 * α + 3 + k) / 2 by ring,
    show (1 - ((k : ℝ) + 2 * lam) + (2 * α + 2)) / 2 = (2 * α - 2 * lam + 3 - k) / 2 by ring,
    div_mul_div_comm]
  congr 1 <;> ring

/-- **The orthogonality of p. 8**: for `λ > −1/2` and `2ℓ < k`,
`∫_{−1}^{1} (1 − t²)^ℓ (1 − t²)^{λ − 1/2} C_k^λ(t) dt = 0`. -/
theorem integral_one_sub_sq_pow_mul_gegenbauerWeight_eq_zero {lam : ℝ} (hlam : -1 / 2 < lam)
    {l k : ℕ} (hlk : 2 * l < k) :
    ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ l * (1 - t ^ 2) ^ (lam - 1 / 2) *
      (gegenbauerPolynomial lam k).eval t = 0 := by
  have hdeg : ((1 - X ^ 2 : ℝ[X]) ^ l).natDegree < k := by
    refine lt_of_le_of_lt (natDegree_pow_le_of_le l ?_) (show l * 2 < k by omega)
    exact (natDegree_sub_le _ _).trans (by simp)
  have h := gegenbauerIntegral_mul_gegenbauerPolynomial_eq_zero hlam hdeg
  rw [gegenbauerIntegral] at h
  rw [← h]
  refine integral_congr fun t _ => ?_
  simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X]
  ring

/-- **The recurrence of p. 9**:
`(k + 2λ) t C_k^λ(t) − (k + 1) C_{k+1}^λ(t) = 2λ (1 − t²) C_{k−1}^{λ+1}(t)`, stated for `k + 1`. -/
theorem gegenbauerPolynomial_eval_recurrence_one_sub_sq (lam : ℝ) (k : ℕ) (t : ℝ) :
    ((k + 1 : ℕ) + 2 * lam) * t * (gegenbauerPolynomial lam (k + 1)).eval t -
        ((k + 1 : ℕ) + 1) * (gegenbauerPolynomial lam (k + 2)).eval t =
      2 * lam * (1 - t ^ 2) * (gegenbauerPolynomial (lam + 1) k).eval t := by
  have h := congrArg (eval t) (gegenbauerPolynomial_succ_mul_eq lam (k + 1))
  rw [derivative_gegenbauerPolynomial] at h
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_pow] at h
  push_cast at h ⊢
  linear_combination -h

end ClassicalAnalysis
