/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Repeated integration for the operators `x⁻¹ d/dx` and `d/dx x⁻¹`

[CPSS14, §2, pp. 4–6]. The Cauchy formula for repeated integration, for the operators
`(x⁻¹ d/dx) g` (`invDeriv`) and `(d/dx x⁻¹) g` (`derivInv`) in place of `d/dx`:

* `invDeriv_iterate_eqOn`, `derivInv_iterate_eqOn` — the expansions of Remark 2,
  `(x⁻¹ d/dx)ⁿ g = ∑_{j=1}^{n} (−1)^{n+j} a_{j,n} x^{j−2n} g⁽ʲ⁾` (`n ≥ 1`) and
  `(d/dx x⁻¹)ⁿ g = ∑_{j=0}^{n} (−1)^{n+j} a_{j+1,n+1} x^{j−2n} g⁽ʲ⁾`, `a_{j,n}` = `besselCoeff j n`;
  the second by induction on `n` (the recurrence of the `a_{j+1,n+1}`), the first from it through
  `(x⁻¹ d/dx)^{n+1} = x⁻¹ (d/dx x⁻¹)ⁿ d/dx`;
  `besselCoeff_succ_succ`, `besselCoeff_succ_succ_eq_nat` and `besselPolynomial_coeff` — the
  integers `a_{j+1,n+1} = (2n − j)!/(2^{n−j} (n − j)! j!)` are the coefficients of the Bessel
  polynomial of degree `n` (`besselPolynomial`, with its differential equation
  `besselPolynomial_ode`);
* `repeatedPhi`, `repeatedPsi` — `φₙ(x) = ∫_a^x t φ_{n−1}(t) dt`, `ψₙ(x) = x ∫_a^x ψ_{n−1}(t) dt`,
  `φ₀ = ψ₀ = f`, and their derivatives (4) (`hasDerivAt_repeatedPhi`, `hasDerivAt_repeatedPsi_div`);
* `repeatedPhi_eq`, `repeatedPsi_eq` — Lemma 1, the closed forms (5), (6):
  `φₙ(x) = (1/(2n − 2)!!) ∫_a^x t (x² − t²)^{n−1} f(t) dt`,
  `ψₙ(x) = (x/(2n − 2)!!) ∫_a^x (x² − t²)^{n−1} f(t) dt`;
* `invDeriv_iterate_solution_iff`, `derivInv_iterate_solution_iff` — Theorem 2, the general
  solutions `φₙ + ∑_{j<n} Cⱼ x^{2j}` of `(x⁻¹ d/dx)ⁿ g = f` and `ψₙ + ∑_{j<n} C̃ⱼ x^{2j+1}` of
  `(d/dx x⁻¹)ⁿ g = f`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology intervalIntegral
open scoped Nat

namespace ClassicalAnalysis

/-! ## The operators -/

/-- `(x⁻¹ d/dx) g`. -/
def invDeriv (g : ℝ → ℝ) : ℝ → ℝ := fun x => x⁻¹ * deriv g x

/-- `(d/dx x⁻¹) g = d/dx (g(x)/x)`. -/
def derivInv (g : ℝ → ℝ) : ℝ → ℝ := deriv fun x => g x / x

/-! ## Remark 2: the expansions of the iterates -/

/-- The coefficient `a_{j,n} = (2n − j − 1)!/(2^{n−j} (n − j)! (j − 1)!)` of [CPSS14, Remark 2]. -/
def besselCoeff (j n : ℕ) : ℝ :=
  ((2 * n - j - 1)! : ℝ) / (2 ^ (n - j) * ((n - j)! : ℝ) * ((j - 1)! : ℝ))

/-- **[CPSS14, Remark 2], p. 5**: `a_{j+1,n+1} = (2n − j)!/(2^{n−j} (n − j)! j!)`. -/
theorem besselCoeff_succ_succ {j n : ℕ} (hj : j ≤ n) :
    besselCoeff (j + 1) (n + 1) =
      ((2 * n - j)! : ℝ) / (2 ^ (n - j) * ((n - j)! : ℝ) * (j ! : ℝ)) := by
  simp only [besselCoeff]
  rw [show 2 * (n + 1) - (j + 1) - 1 = 2 * n - j by omega, show n + 1 - (j + 1) = n - j by omega,
    Nat.add_sub_cancel]

private theorem factorial_two_mul_eq (m : ℕ) : (2 * m)! = 2 ^ m * m ! * (2 * m - 1)‼ := by
  rcases m with _ | k
  · simp
  · rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_eq_mul_doubleFactorial,
      show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.doubleFactorial_two_mul,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

/-- **[CPSS14, Remark 2], p. 5**: the `a_{j+1,n+1}` are integers,
`a_{j+1,n+1} = C(2n − j, j) (2n − 2j − 1)!!`. -/
theorem besselCoeff_succ_succ_eq_nat {j n : ℕ} (hj : j ≤ n) :
    besselCoeff (j + 1) (n + 1) = (((2 * n - j).choose j * (2 * n - 2 * j - 1)‼ : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = j + m := ⟨n - j, by omega⟩
  rw [besselCoeff_succ_succ hj, show 2 * (j + m) - j = j + 2 * m by omega,
    show j + m - j = m by omega, show 2 * (j + m) - 2 * j - 1 = 2 * m - 1 by omega]
  have h1 := Nat.choose_mul_factorial_mul_factorial (show j ≤ j + 2 * m by omega)
  rw [show j + 2 * m - j = 2 * m by omega, factorial_two_mul_eq] at h1
  rw [← h1]
  have hj' : ((j ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
  have hm' : ((m ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  push_cast
  field_simp

/-- **The Bessel polynomial** of degree `n` [Krall–Frink, (4)],
`yₙ(x) = ∑_{k=0}^{n} (n + k)!/((n − k)! k!) (x/2)ᵏ`. -/
def besselPolynomial (n : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (((n + k)! : ℝ) / (((n - k)! : ℝ) * (k ! : ℝ) * 2 ^ k)) * Polynomial.X ^ k

private theorem besselPolynomial_coeff_eq (n k : ℕ) :
    (besselPolynomial n).coeff k =
      if k < n + 1 then ((n + k)! : ℝ) / (((n - k)! : ℝ) * (k ! : ℝ) * 2 ^ k) else 0 := by
  simp [besselPolynomial]

private theorem besselPolynomial_coeff_rec (n K : ℕ) :
    (besselPolynomial n).coeff (K + 1) * (2 * (K + 1)) =
      ((n : ℝ) - K) * (n + K + 1) * (besselPolynomial n).coeff K := by
  rw [besselPolynomial_coeff_eq, besselPolynomial_coeff_eq]
  rcases lt_trichotomy K n with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = K + 1 + m := ⟨n - K - 1, by omega⟩
    simp only [show K + 1 < K + 1 + m + 1 by omega, show K < K + 1 + m + 1 by omega, ite_true]
    rw [show K + 1 + m - (K + 1) = m by omega,
      show K + 1 + m - K = m + 1 by omega, show K + 1 + m + (K + 1) = 2 * K + m + 1 + 1 by ring,
      show K + 1 + m + K = 2 * K + m + 1 by ring, Nat.factorial_succ (2 * K + m + 1),
      Nat.factorial_succ m, Nat.factorial_succ K, pow_succ]
    have h1 : (((2 * K + m + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2 : ((m ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h3 : ((K ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    push_cast
    field_simp
    ring
  · simp
  · simp only [show ¬ K + 1 < n + 1 by omega, show ¬ K < n + 1 by omega, ite_false]
    simp

/-- The Bessel polynomial solves the Krall–Frink equation `x² y'' + (2x + 2) y' = n(n + 1) y`. -/
theorem besselPolynomial_ode (n : ℕ) :
    Polynomial.X ^ 2 * Polynomial.derivative (Polynomial.derivative (besselPolynomial n)) +
        (2 * Polynomial.X + 2) * Polynomial.derivative (besselPolynomial n) =
      Polynomial.C ((n : ℝ) * (n + 1)) * besselPolynomial n := by
  ext k
  rcases k with _ | _ | k
  · simp [Polynomial.coeff_derivative, add_mul, mul_assoc]
    linear_combination besselPolynomial_coeff_rec n 0
  · simp [Polynomial.coeff_derivative, add_mul, mul_assoc, Polynomial.coeff_X_pow_mul']
    linear_combination besselPolynomial_coeff_rec n 1
  · simp [Polynomial.coeff_derivative, add_mul, mul_assoc]
    have := besselPolynomial_coeff_rec n (k + 2)
    push_cast at this ⊢
    linear_combination this

/-- **[CPSS14, Remark 2], p. 5**: the `a_{j+1,n+1}` are the coefficients of the Bessel polynomial
of degree `n`: `a_{j+1,n+1}` is the coefficient of `x^{n−j}`. -/
theorem besselPolynomial_coeff {j n : ℕ} (hj : j ≤ n) :
    (besselPolynomial n).coeff (n - j) = besselCoeff (j + 1) (n + 1) := by
  rw [besselPolynomial_coeff_eq, besselCoeff_succ_succ hj]
  simp only [show n - j < n + 1 by omega, ite_true]
  rw [
    show n + (n - j) = 2 * n - j by omega, show n - (n - j) = j by omega]
  ring

/-! ### The recurrence of the coefficients -/

private theorem besselCoeff_self (n : ℕ) : besselCoeff (n + 1) (n + 1) = 1 := by
  rw [besselCoeff, show 2 * (n + 1) - (n + 1) - 1 = n by omega, Nat.sub_self, Nat.add_sub_cancel]
  have := Nat.cast_ne_zero (R := ℝ) |>.2 (Nat.factorial_ne_zero n)
  simp [this]

private theorem besselCoeff_rec_zero (n : ℕ) :
    besselCoeff (0 + 1) (n + 1 + 1) = (2 * n + 1) * besselCoeff (0 + 1) (n + 1) := by
  rw [besselCoeff_succ_succ (by omega), besselCoeff_succ_succ (by omega)]
  simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ (2 * n + 1),
    Nat.factorial_succ (2 * n), Nat.factorial_succ n, pow_succ]
  have h1 : (((2 * n)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  push_cast
  field_simp
  ring

private theorem besselCoeff_rec_succ {j n : ℕ} (hj : j < n) :
    besselCoeff (j + 1 + 1) (n + 1 + 1) =
      (2 * n - j) * besselCoeff (j + 1 + 1) (n + 1) + besselCoeff (j + 1) (n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - j - 1, by omega⟩
  rw [besselCoeff_succ_succ (j := j + 1) (n := j + 1 + m + 1) (by omega),
    besselCoeff_succ_succ (j := j + 1) (n := j + 1 + m) (by omega),
    besselCoeff_succ_succ (j := j) (n := j + 1 + m) (by omega),
    show 2 * (j + 1 + m + 1) - (j + 1) = j + 2 * m + 1 + 1 + 1 by omega,
    show j + 1 + m + 1 - (j + 1) = m + 1 by omega,
    show 2 * (j + 1 + m) - (j + 1) = j + 2 * m + 1 by omega,
    show j + 1 + m - (j + 1) = m by omega,
    show 2 * (j + 1 + m) - j = j + 2 * m + 1 + 1 by omega,
    show j + 1 + m - j = m + 1 by omega,
    Nat.factorial_succ (j + 2 * m + 1 + 1), Nat.factorial_succ (j + 2 * m + 1),
    Nat.factorial_succ m, Nat.factorial_succ j, pow_succ]
  have h1 : (((j + 2 * m + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((m ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : ((j ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  push_cast
  field_simp
  ring

/-- The signed coefficient `(−1)^{n+j} a_{j+1,n+1}` of `(d/dx x⁻¹)ⁿ`. -/
private def bc (n j : ℕ) : ℝ := (-1) ^ (n + j) * besselCoeff (j + 1) (n + 1)

/-- The recurrence of the signed coefficients, against an arbitrary sequence `X`. -/
private theorem bc_rec (n : ℕ) (X : ℕ → ℝ) :
    ∑ j ∈ Finset.range (n + 2), bc (n + 1) j * X j =
      ∑ j ∈ Finset.range (n + 1), bc n j * (((j : ℝ) - (2 * n + 1)) * X j + X (j + 1)) := by
  have hA : ∑ j ∈ Finset.range (n + 2), bc (n + 1) j * X j =
      ∑ j ∈ Finset.range n, bc (n + 1) (j + 1) * X (j + 1) + bc (n + 1) (n + 1) * X (n + 1) +
        bc (n + 1) 0 * X 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have hB : ∑ j ∈ Finset.range (n + 1), bc n j * (((j : ℝ) - (2 * n + 1)) * X j + X (j + 1)) =
      (∑ j ∈ Finset.range n, bc n (j + 1) * ((j : ℝ) - 2 * n) * X (j + 1)) +
        bc n 0 * (-(2 * n + 1)) * X 0 + (∑ j ∈ Finset.range n, bc n j * X (j + 1)) +
          bc n n * X (n + 1) := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun j => bc n j * ((↑j - (2 * ↑n + 1)) * X j)),
      Finset.sum_range_succ (fun j => bc n j * X (j + 1))]
    have : ∀ j : ℕ, bc n (j + 1) * ((((j + 1 : ℕ) : ℝ) - (2 * n + 1)) * X (j + 1)) =
        bc n (j + 1) * ((j : ℝ) - 2 * n) * X (j + 1) := fun j => by push_cast; ring
    simp only [this]
    push_cast
    ring
  have hC : ∑ j ∈ Finset.range n, bc (n + 1) (j + 1) * X (j + 1) =
      ∑ j ∈ Finset.range n, (bc n (j + 1) * ((j : ℝ) - 2 * n) * X (j + 1) +
        bc n j * X (j + 1)) := Finset.sum_congr rfl fun j hj => by
    simp only [bc]
    rw [besselCoeff_rec_succ (Finset.mem_range.1 hj)]
    ring
  rw [hA, hB, hC, Finset.sum_add_distrib]
  simp only [bc]
  rw [besselCoeff_rec_zero, besselCoeff_self (n + 1), besselCoeff_self n]
  ring

/-- On an open `U`, `g` of class `Cⁿ` and `j < n`: `(g⁽ʲ⁾)' = g⁽ʲ⁺¹⁾`. -/
private theorem hasDerivAt_iteratedDeriv {U : Set ℝ} (hU : IsOpen U) {n j : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ n g U) (hj : j < n) {x : ℝ} (hx : x ∈ U) :
    HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g x) x := by
  have h1 := ((hg.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj) hU.uniqueDiffOn)
    x hx).differentiableAt (hU.mem_nhds hx)
  have h2 : iteratedDerivWithin j g U =ᶠ[𝓝 x] iteratedDeriv j g :=
    Filter.eventually_of_mem (hU.mem_nhds hx) (iteratedDerivWithin_of_isOpen hU)
  rw [iteratedDeriv_succ]
  exact (h1.congr_of_eventuallyEq h2.symm).hasDerivAt

private theorem zpow_sub_two_mul {x : ℝ} (hx : x ≠ 0) (j n : ℕ) :
    x ^ ((j : ℤ) - 2 * n) = x ^ j / x ^ (2 * n) := by
  rw [zpow_sub₀ hx, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    zpow_natCast]

/-- **[CPSS14, Remark 2], p. 5**, second identity: on an open set avoiding `0`, for `g` of class
`Cⁿ`, `(d/dx x⁻¹)ⁿ g = ∑_{j=0}^{n} (−1)^{n+j} a_{j+1,n+1} x^{j−2n} g⁽ʲ⁾`. -/
theorem derivInv_iterate_eqOn {U : Set ℝ} (hU : IsOpen U) (h0 : (0 : ℝ) ∉ U) {n : ℕ}
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ n g U) :
    EqOn (derivInv^[n] g)
      (fun x => ∑ j ∈ Finset.range (n + 1),
        (-1) ^ (n + j) * besselCoeff (j + 1) (n + 1) * x ^ ((j : ℤ) - 2 * n) *
          iteratedDeriv j g x) U := by
  have hx0 : ∀ x ∈ U, x ≠ 0 := fun x hx h => h0 (h ▸ hx)
  suffices key : ∀ n : ℕ, ∀ g : ℝ → ℝ, ContDiffOn ℝ n g U → EqOn (derivInv^[n] g)
      (fun x => (∑ j ∈ Finset.range (n + 1), bc n j * (x ^ j * iteratedDeriv j g x)) /
        x ^ (2 * n)) U by
    intro x hx
    rw [key n g hg hx]
    dsimp only
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zpow_sub_two_mul (hx0 x hx), bc]
    ring
  intro n
  induction n with
  | zero =>
    intro g _ x _
    simp [bc, besselCoeff]
  | succ n ih =>
    intro g hg x hx
    have hg' : ContDiffOn ℝ n g U := hg.of_le (by exact_mod_cast Nat.le_succ n)
    set A : ℝ → ℝ := fun y => ∑ j ∈ Finset.range (n + 1), bc n j * (y ^ j * iteratedDeriv j g y)
      with hAdef
    set A' : ℝ := ∑ j ∈ Finset.range (n + 1), bc n j *
      ((j : ℝ) * x ^ (j - 1) * iteratedDeriv j g x + x ^ j * iteratedDeriv (j + 1) g x) with hA'def
    have hA : HasDerivAt A A' x := by
      refine HasDerivAt.fun_sum fun j hj => ?_
      exact ((hasDerivAt_pow j x).mul (hasDerivAt_iteratedDeriv hU hg
        (by have := Finset.mem_range.1 hj; omega) hx)).const_mul (bc n j)
    have hev : (fun y => derivInv^[n] g y / y) =ᶠ[𝓝 x] fun y => A y / y ^ (2 * n + 1) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => by
        dsimp only
        rw [ih g hg' hy, pow_succ, div_div]
    rw [Function.iterate_succ_apply']
    simp only [derivInv]
    rw [hev.deriv_eq, HasDerivAt.deriv (f := fun y => A y / y ^ (2 * n + 1))
      (hA.div (hasDerivAt_pow (2 * n + 1) x) (pow_ne_zero _ (hx0 x hx))),
      bc_rec n (fun j => x ^ j * iteratedDeriv j g x)]
    have hxA' : x * A' = ∑ j ∈ Finset.range (n + 1), bc n j *
        ((j : ℝ) * (x ^ j * iteratedDeriv j g x) + x ^ (j + 1) * iteratedDeriv (j + 1) g x) := by
      rw [hA'def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases j with _ | j
      · simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul]
        ring
      · simp only [Nat.add_sub_cancel, pow_succ]
        ring
    have hnum : ∑ j ∈ Finset.range (n + 1), bc n j * (((j : ℝ) - (2 * n + 1)) *
        (x ^ j * iteratedDeriv j g x) + x ^ (j + 1) * iteratedDeriv (j + 1) g x) =
        x * A' - (2 * n + 1) * A x := by
      rw [hxA', hAdef, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hnum]
    have := hx0 x hx
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- `(x⁻¹ d/dx)^{m+1} = x⁻¹ (d/dx x⁻¹)^m d/dx` on an open set. -/
private theorem invDeriv_iterate_succ_eqOn {U : Set ℝ} (hU : IsOpen U) (m : ℕ) (g : ℝ → ℝ) :
    EqOn (invDeriv^[m + 1] g) (fun x => x⁻¹ * derivInv^[m] (deriv g) x) U := by
  induction m with
  | zero => intro x _; rfl
  | succ m ih =>
    intro x hx
    rw [Function.iterate_succ_apply' invDeriv (m + 1) g,
      Function.iterate_succ_apply' derivInv m (deriv g)]
    simp only [invDeriv, derivInv]
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) ih)]
    simp only [inv_mul_eq_div]

/-- **[CPSS14, Remark 2], p. 5**, first identity: on an open set avoiding `0`, for `g` of class
`Cⁿ`, `n ≥ 1`, `(x⁻¹ d/dx)ⁿ g = ∑_{j=1}^{n} (−1)^{n+j} a_{j,n} x^{j−2n} g⁽ʲ⁾` (for `n = 0` the
right side is the empty sum). -/
theorem invDeriv_iterate_eqOn {U : Set ℝ} (hU : IsOpen U) (h0 : (0 : ℝ) ∉ U) {n : ℕ}
    (hn : 1 ≤ n) {g : ℝ → ℝ} (hg : ContDiffOn ℝ n g U) :
    EqOn (invDeriv^[n] g)
      (fun x => ∑ j ∈ Finset.Icc 1 n,
        (-1) ^ (n + j) * besselCoeff j n * x ^ ((j : ℤ) - 2 * n) * iteratedDeriv j g x) U := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hg' : ContDiffOn ℝ m (deriv g) U := hg.deriv_of_isOpen hU (by push_cast; rfl)
  intro x hx
  have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
  rw [invDeriv_iterate_succ_eqOn hU m g hx]
  dsimp only
  rw [derivInv_iterate_eqOn hU h0 hg' hx, Finset.mul_sum,
    show Finset.Icc 1 (m + 1) = Finset.Ico (0 + 1) (m + 1 + 1) by ext; simp,
    ← Finset.sum_Ico_add', ← Finset.range_eq_Ico]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_succ', show ((k + 1 : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) =
    ((k : ℤ) - 2 * m) + (-1) by push_cast; ring, zpow_add₀ hx0, zpow_neg_one]
  ring

/-! ## The repeated primitives `φₙ`, `ψₙ` -/

/-- `φ₀ = f`, `φₙ(x) = ∫_a^x t φ_{n−1}(t) dt` [CPSS14, p. 5]. -/
def repeatedPhi (f : ℝ → ℝ) (a : ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n + 1 => fun x => ∫ t in a..x, t * repeatedPhi f a n t

/-- `ψ₀ = f`, `ψₙ(x) = x ∫_a^x ψ_{n−1}(t) dt` [CPSS14, p. 5]. -/
def repeatedPsi (f : ℝ → ℝ) (a : ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n + 1 => fun x => x * ∫ t in a..x, repeatedPsi f a n t

section Repeated

variable {f : ℝ → ℝ} {a : ℝ} {s : Set ℝ}

/-- A function continuous on each `[u, v]` with endpoints in `s` is continuous on `s`. -/
private theorem continuousOn_of_Icc {F : ℝ → ℝ}
    (h : ∀ u ∈ s, ∀ v ∈ s, u ≤ v → ContinuousOn F (Icc u v)) : ContinuousOn F s := by
  intro x hx
  have hsplit : s = (s ∩ Iic x) ∪ (s ∩ Ici x) := by
    ext y
    simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ici]
    constructor
    · intro hy
      rcases le_total y x with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    · rintro (h | h) <;> exact h.1
  rw [hsplit]
  refine ContinuousWithinAt.union ?_ ?_
  · by_cases hu : ∃ u ∈ s, u < x
    · obtain ⟨u, hu, hux⟩ := hu
      refine ((h u hu x hx hux.le).continuousWithinAt ⟨hux.le, le_rfl⟩).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.2 ⟨Ioi u, isOpen_Ioi, hux, fun y ⟨hy1, _, hy3⟩ => ⟨le_of_lt hy1, hy3⟩⟩
    · refine (continuousWithinAt_singleton (f := F) (x := x)).mono fun y ⟨hy1, hy2⟩ =>
        mem_singleton_iff.2 ?_
      by_contra hne
      exact hu ⟨y, hy1, lt_of_le_of_ne hy2 hne⟩
  · by_cases hv : ∃ v ∈ s, x < v
    · obtain ⟨v, hv, hxv⟩ := hv
      refine ((h x hx v hv hxv.le).continuousWithinAt ⟨le_rfl, hxv.le⟩).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.2 ⟨Iio v, isOpen_Iio, hxv, fun y ⟨hy1, _, hy3⟩ => ⟨hy3, le_of_lt hy1⟩⟩
    · refine (continuousWithinAt_singleton (f := F) (x := x)).mono fun y ⟨hy1, hy2⟩ =>
        mem_singleton_iff.2 ?_
      by_contra hne
      exact hv ⟨y, hy1, lt_of_le_of_ne hy2 (Ne.symm hne)⟩

/-- The primitive `x ↦ ∫_a^x g` is continuous on an order-connected set containing `a` on which
`g` is continuous. -/
private theorem continuousOn_primitive_of_ordConnected (hs : s.OrdConnected) (ha : a ∈ s)
    {g : ℝ → ℝ} (hg : ContinuousOn g s) : ContinuousOn (fun x => ∫ t in a..x, g t) s := by
  refine continuousOn_of_Icc fun u hu v hv huv => ?_
  have hu' : min a u ∈ s := by rcases min_choice a u with h | h <;> rw [h] <;> assumption
  have hv' : max a v ∈ s := by rcases max_choice a v with h | h <;> rw [h] <;> assumption
  refine (continuousOn_primitive_interval' (μ := MeasureTheory.volume)
    ((hg.mono (hs.uIcc_subset hu' hv')).intervalIntegrable) ?_).mono ?_
  · exact mem_uIcc.2 (Or.inl ⟨min_le_left _ _, le_max_left _ _⟩)
  · exact fun y hy => mem_uIcc.2
      (Or.inl ⟨(min_le_right _ _).trans hy.1, hy.2.trans (le_max_right _ _)⟩)

/-- The fundamental theorem of calculus at an interior point of an order-connected set. -/
private theorem hasDerivAt_primitive (hs : s.OrdConnected) (ha : a ∈ s) {g : ℝ → ℝ}
    (hg : ContinuousOn g s) {x : ℝ} (hx : s ∈ 𝓝 x) :
    HasDerivAt (fun y => ∫ t in a..y, g t) (g x) x :=
  integral_hasDerivAt_right
    ((hg.mono (hs.uIcc_subset ha (mem_of_mem_nhds hx))).intervalIntegrable)
    ((hg.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior x
      (mem_interior_iff_mem_nhds.2 hx))
    (hg.continuousAt hx)

/-- Two functions continuous on an order-connected set, with the same derivative at its interior
points and equal at `a`, agree on it. -/
private theorem eq_of_hasDerivAt_ordConnected (hs : s.OrdConnected) (ha : a ∈ s)
    {F G F' : ℝ → ℝ} (hF : ContinuousOn F s) (hG : ContinuousOn G s)
    (hFd : ∀ x, s ∈ 𝓝 x → HasDerivAt F (F' x) x) (hGd : ∀ x, s ∈ 𝓝 x → HasDerivAt G (F' x) x)
    (hFa : F a = G a) {x : ℝ} (hx : x ∈ s) : F x = G x := by
  have key : ∀ u ∈ s, ∀ v ∈ s, u < v → F u - G u = F v - G v := by
    intro u hu v hv huv
    have hsub : Icc u v ⊆ s := hs.out hu hv
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (fun y => F y - G y) (fun _ => 0) huv
      ((hF.sub hG).mono hsub) fun y hy => by
        have hy' : s ∈ 𝓝 y := mem_of_superset (Icc_mem_nhds hy.1 hy.2) hsub
        have := (hFd y hy').sub (hGd y hy')
        rwa [sub_self] at this
    have := hc.symm
    rw [div_eq_zero_iff, sub_eq_zero] at this
    rcases this with h | h
    · exact h.symm
    · exact absurd (sub_eq_zero.1 h) huv.ne'
  rcases lt_trichotomy x a with h | h | h
  · have := key x hx a ha h; linarith
  · rw [h]; exact hFa
  · have := key a ha x hx h; linarith

/-- `φₙ` is continuous on an interval containing `a` on which `f` is continuous. -/
theorem continuousOn_repeatedPhi (hs : s.OrdConnected) (ha : a ∈ s) (hf : ContinuousOn f s)
    (n : ℕ) : ContinuousOn (repeatedPhi f a n) s := by
  induction n with
  | zero => exact hf
  | succ n ih => exact continuousOn_primitive_of_ordConnected hs ha (continuousOn_id.mul ih)

/-- `ψₙ` is continuous on an interval containing `a` on which `f` is continuous. -/
theorem continuousOn_repeatedPsi (hs : s.OrdConnected) (ha : a ∈ s) (hf : ContinuousOn f s)
    (n : ℕ) : ContinuousOn (repeatedPsi f a n) s := by
  induction n with
  | zero => exact hf
  | succ n ih => exact continuousOn_id.mul (continuousOn_primitive_of_ordConnected hs ha ih)

/-- **[CPSS14, (4)], p. 5**: `φₙ' = x φ_{n−1}` at the interior points. -/
theorem hasDerivAt_repeatedPhi (hs : s.OrdConnected) (ha : a ∈ s) (hf : ContinuousOn f s)
    (n : ℕ) {x : ℝ} (hx : s ∈ 𝓝 x) :
    HasDerivAt (repeatedPhi f a (n + 1)) (x * repeatedPhi f a n x) x := by
  exact hasDerivAt_primitive hs ha (continuousOn_id.mul (continuousOn_repeatedPhi hs ha hf n)) hx

/-- **[CPSS14, (4)], p. 5**: `(ψₙ/x)' = ψ_{n−1}` at the interior points `x ≠ 0`. -/
theorem hasDerivAt_repeatedPsi_div (hs : s.OrdConnected) (ha : a ∈ s) (hf : ContinuousOn f s)
    (n : ℕ) {x : ℝ} (hx : s ∈ 𝓝 x) (hx0 : x ≠ 0) :
    HasDerivAt (fun y => repeatedPsi f a (n + 1) y / y) (repeatedPsi f a n x) x := by
  refine (hasDerivAt_primitive hs ha (continuousOn_repeatedPsi hs ha hf n) hx).congr_of_eventuallyEq
    ?_
  filter_upwards [eventually_ne_nhds hx0] with y hy
  exact mul_div_cancel_left₀ _ hy

/-- **[CPSS14, (4)], p. 5**: `φₙ(a) = 0`. -/
theorem repeatedPhi_succ_self (n : ℕ) : repeatedPhi f a (n + 1) a = 0 := by
  simp [repeatedPhi]

/-- **[CPSS14, (4)], p. 5**: `ψₙ(a) = 0`. -/
theorem repeatedPsi_succ_self (n : ℕ) : repeatedPsi f a (n + 1) a = 0 := by
  simp [repeatedPsi]

/-- **[CPSS14, (4)], p. 5**, iterated: `(x⁻¹ d/dx)ʲ φₙ = φ_{n−j}` at the interior points `x ≠ 0`,
`j ≤ n`. -/
theorem invDeriv_iterate_repeatedPhi (hs : s.OrdConnected) (ha : a ∈ s) (hf : ContinuousOn f s)
    {n j : ℕ} (hj : j ≤ n) : EqOn (invDeriv^[j] (repeatedPhi f a n)) (repeatedPhi f a (n - j))
      (interior s \ {0}) := by
  have hV : IsOpen (interior s \ {0}) := isOpen_interior.sdiff isClosed_singleton
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x hx
    obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - j - 1, by omega⟩
    rw [Function.iterate_succ_apply', show n - (j + 1) = k by omega]
    have ih' := ih (by omega)
    rw [hk] at ih'
    have hev : invDeriv^[j] (repeatedPhi f a n) =ᶠ[𝓝 x] repeatedPhi f a (k + 1) :=
      Filter.eventually_of_mem (hV.mem_nhds hx) ih'
    have hxs : s ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 hx.1
    have hx0 : x ≠ 0 := fun h => hx.2 (by simp [h])
    simp only [invDeriv]
    rw [hev.deriv_eq, (hasDerivAt_repeatedPhi hs ha hf k hxs).deriv, inv_mul_cancel_left₀ hx0]

/-- **[CPSS14, (4)], p. 5**, iterated: `(d/dx x⁻¹)ʲ ψₙ = ψ_{n−j}` at the interior points `x ≠ 0`,
`j ≤ n`. -/
theorem derivInv_iterate_repeatedPsi (hs : s.OrdConnected) (ha : a ∈ s) (hf : ContinuousOn f s)
    {n j : ℕ} (hj : j ≤ n) : EqOn (derivInv^[j] (repeatedPsi f a n)) (repeatedPsi f a (n - j))
      (interior s \ {0}) := by
  have hV : IsOpen (interior s \ {0}) := isOpen_interior.sdiff isClosed_singleton
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    intro x hx
    obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - j - 1, by omega⟩
    rw [Function.iterate_succ_apply', show n - (j + 1) = k by omega]
    have ih' := ih (by omega)
    rw [hk] at ih'
    have hev : (fun y => invDeriv^[0] (derivInv^[j] (repeatedPsi f a n)) y / y) =ᶠ[𝓝 x]
        fun y => repeatedPsi f a (k + 1) y / y :=
      Filter.eventually_of_mem (hV.mem_nhds hx) fun y hy => by simp only [ih' hy,
        Function.iterate_zero, id]
    have hxs : s ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 hx.1
    have hx0 : x ≠ 0 := fun h => hx.2 (by simp [h])
    simp only [derivInv]
    simp only [Function.iterate_zero, id] at hev
    rw [hev.deriv_eq, (hasDerivAt_repeatedPsi_div hs ha hf k hxs hx0).deriv]

/-- `S_m[h](x) = ∫_a^x (x² − t²)^m h(t) dt`. -/
private def kernelInt (a : ℝ) (m : ℕ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in a..x, (x ^ 2 - t ^ 2) ^ m * h t

private theorem kernelInt_succ (hs : s.OrdConnected) (ha : a ∈ s) {h : ℝ → ℝ}
    (hh : ContinuousOn h s) (m : ℕ) {x : ℝ} (hx : x ∈ s) :
    kernelInt a (m + 1) h x =
      x ^ 2 * kernelInt a m h x - kernelInt a m (fun t => t ^ 2 * h t) x := by
  have hsub := hs.uIcc_subset ha hx
  have hi : ∀ {h' : ℝ → ℝ}, ContinuousOn h' s →
      IntervalIntegrable (fun t => (x ^ 2 - t ^ 2) ^ m * h' t) MeasureTheory.volume a x :=
    fun hh' => ((Continuous.continuousOn (by fun_prop)).mul (hh'.mono hsub)).intervalIntegrable
  simp only [kernelInt]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((hi hh).const_mul _) (hi (h' := fun t => t ^ 2 * h t) ((continuousOn_pow 2).mul hh))]
  congr 1
  funext t
  ring

private theorem continuousOn_kernelInt (hs : s.OrdConnected) (ha : a ∈ s) (m : ℕ) :
    ∀ {h : ℝ → ℝ}, ContinuousOn h s → ContinuousOn (kernelInt a m h) s := by
  induction m with
  | zero =>
    intro h hh
    show ContinuousOn (fun x => kernelInt a 0 h x) s
    simpa [kernelInt] using continuousOn_primitive_of_ordConnected hs ha hh
  | succ m ih =>
    intro h hh
    exact (((continuousOn_pow 2).mul (ih hh)).sub (ih ((continuousOn_pow 2).mul hh))).congr
      fun x hx => kernelInt_succ hs ha hh m hx

private theorem hasDerivAt_kernelInt_zero (hs : s.OrdConnected) (ha : a ∈ s) {h : ℝ → ℝ}
    (hh : ContinuousOn h s) {x : ℝ} (hx : s ∈ 𝓝 x) : HasDerivAt (kernelInt a 0 h) (h x) x := by
  show HasDerivAt (fun x => kernelInt a 0 h x) (h x) x
  simpa [kernelInt] using hasDerivAt_primitive hs ha hh hx

/-- `S_{m+1}[h]' = 2(m + 1) x S_m[h]`. -/
private theorem hasDerivAt_kernelInt (hs : s.OrdConnected) (ha : a ∈ s) {x : ℝ} (hx : s ∈ 𝓝 x)
    (m : ℕ) : ∀ {h : ℝ → ℝ}, ContinuousOn h s →
      HasDerivAt (kernelInt a (m + 1) h) (2 * (m + 1) * x * kernelInt a m h x) x := by
  have hev : ∀ {h : ℝ → ℝ}, ContinuousOn h s → ∀ m : ℕ, kernelInt a (m + 1) h =ᶠ[𝓝 x]
      fun y => y ^ 2 * kernelInt a m h y - kernelInt a m (fun t => t ^ 2 * h t) y :=
    fun hh m => Filter.eventually_of_mem hx fun y hy => kernelInt_succ hs ha hh m hy
  have hh2 : ∀ {h : ℝ → ℝ}, ContinuousOn h s → ContinuousOn (fun t => t ^ 2 * h t) s :=
    fun hh => (continuousOn_pow 2).mul hh
  induction m with
  | zero =>
    intro h hh
    have := ((hasDerivAt_pow 2 x).mul (hasDerivAt_kernelInt_zero hs ha hh hx)).sub
      (hasDerivAt_kernelInt_zero hs ha (hh2 hh) hx)
    refine (this.congr_of_eventuallyEq (hev hh 0)).congr_deriv ?_
    push_cast
    ring
  | succ m ih =>
    intro h hh
    have := ((hasDerivAt_pow 2 x).mul (ih hh)).sub (ih (hh2 hh))
    refine (this.congr_of_eventuallyEq (hev hh (m + 1))).congr_deriv ?_
    rw [kernelInt_succ hs ha hh m (mem_of_mem_nhds hx)]
    push_cast
    ring

private theorem doubleFactorial_two_mul_succ (m : ℕ) :
    ((2 * (m + 1))‼ : ℝ) = 2 * (m + 1) * ((2 * m)‼ : ℝ) := by
  rw [show 2 * (m + 1) = 2 * m + 2 by ring, Nat.doubleFactorial_add_two]
  push_cast
  ring

private theorem doubleFactorial_ne_zero (m : ℕ) : ((m‼ : ℕ) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos m).ne'

private theorem repeatedPhi_succ_eq_kernelInt (hs : s.OrdConnected) (ha : a ∈ s)
    (hf : ContinuousOn f s) (m : ℕ) : ∀ x ∈ s,
      repeatedPhi f a (m + 1) x = 1 / ((2 * m)‼ : ℝ) * kernelInt a m (fun t => t * f t) x := by
  have htf : ContinuousOn (fun t => t * f t) s := continuousOn_id.mul hf
  induction m with
  | zero => intro x _; simp [repeatedPhi, kernelInt]
  | succ m ih =>
    intro x hx
    refine eq_of_hasDerivAt_ordConnected hs ha
      (F' := fun y => y * (1 / ((2 * m)‼ : ℝ) * kernelInt a m (fun t => t * f t) y))
      (continuousOn_repeatedPhi hs ha hf _)
      (continuousOn_const.mul (continuousOn_kernelInt hs ha _ htf))
      (fun y hy => (hasDerivAt_repeatedPhi hs ha hf (m + 1) hy).congr_deriv
        (by rw [ih y (mem_of_mem_nhds hy)]))
      (fun y hy => ((hasDerivAt_kernelInt hs ha hy m htf).const_mul _).congr_deriv ?_)
      (by rw [repeatedPhi_succ_self]; simp [kernelInt]) hx
    rw [doubleFactorial_two_mul_succ]
    have := doubleFactorial_ne_zero (2 * m)
    field_simp

private theorem repeatedPsi_succ_eq_kernelInt (hs : s.OrdConnected) (ha : a ∈ s)
    (hf : ContinuousOn f s) (m : ℕ) : ∀ x ∈ s,
      repeatedPsi f a (m + 1) x = x / ((2 * m)‼ : ℝ) * kernelInt a m f x := by
  induction m with
  | zero => intro x _; simp [repeatedPsi, kernelInt]
  | succ m ih =>
    intro x hx
    have key : ∫ t in a..x, repeatedPsi f a (m + 1) t =
        1 / ((2 * (m + 1))‼ : ℝ) * kernelInt a (m + 1) f x := by
      refine eq_of_hasDerivAt_ordConnected hs ha
        (F' := fun y => y / ((2 * m)‼ : ℝ) * kernelInt a m f y)
        (continuousOn_primitive_of_ordConnected hs ha (continuousOn_repeatedPsi hs ha hf _))
        (continuousOn_const.mul (continuousOn_kernelInt hs ha _ hf))
        (fun y hy => (hasDerivAt_primitive hs ha (continuousOn_repeatedPsi hs ha hf _) hy
          ).congr_deriv (ih y (mem_of_mem_nhds hy)))
        (fun y hy => ((hasDerivAt_kernelInt hs ha hy m hf).const_mul _).congr_deriv ?_)
        (by simp [kernelInt]) hx
      rw [doubleFactorial_two_mul_succ]
      have := doubleFactorial_ne_zero (2 * m)
      field_simp
    show x * ∫ t in a..x, repeatedPsi f a (m + 1) t = _
    rw [key]
    ring

/-- **[CPSS14, Lemma 1, (5)], p. 5**: `φₙ(x) = (1/(2n − 2)!!) ∫_a^x t (x² − t²)^{n−1} f(t) dt`
on an interval containing `a` on which `f` is continuous, `n ≥ 1`. -/
theorem repeatedPhi_eq (hs : s.OrdConnected) (ha : a ∈ s) (hf : ContinuousOn f s) {n : ℕ}
    (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ s) :
    repeatedPhi f a n x =
      1 / ((2 * n - 2)‼ : ℝ) * ∫ t in a..x, t * (x ^ 2 - t ^ 2) ^ (n - 1) * f t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [repeatedPhi_succ_eq_kernelInt hs ha hf m x hx, show 2 * (m + 1) - 2 = 2 * m by omega,
    Nat.add_sub_cancel, kernelInt]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

/-- **[CPSS14, Lemma 1, (6)], p. 5**: `ψₙ(x) = (x/(2n − 2)!!) ∫_a^x (x² − t²)^{n−1} f(t) dt` on an
interval containing `a` on which `f` is continuous, `n ≥ 1`. -/
theorem repeatedPsi_eq (hs : s.OrdConnected) (ha : a ∈ s) (hf : ContinuousOn f s) {n : ℕ}
    (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ s) :
    repeatedPsi f a n x = x / ((2 * n - 2)‼ : ℝ) * ∫ t in a..x, (x ^ 2 - t ^ 2) ^ (n - 1) * f t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [repeatedPsi_succ_eq_kernelInt hs ha hf m x hx, show 2 * (m + 1) - 2 = 2 * m by omega,
    Nat.add_sub_cancel, kernelInt]

end Repeated

/-! ## Theorem 2: the general solutions -/

/-- The even polynomial `∑_{j<m} Cⱼ x^{2j}`. -/
private def evenPoly (C : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range m, C j * x ^ (2 * j)

/-- The odd polynomial `∑_{j<m} Cⱼ x^{2j+1}`. -/
private def oddPoly (C : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, C j * x ^ (2 * j + 1)

/-- The coefficients of `x⁻¹ d/dx` of an even polynomial. -/
private def shiftCoeff (C : ℕ → ℝ) (j : ℕ) : ℝ := 2 * (j + 1) * C (j + 1)

private theorem oddPoly_eq (C : ℕ → ℝ) (m : ℕ) (x : ℝ) : oddPoly C m x = x * evenPoly C m x := by
  simp only [oddPoly, evenPoly, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem hasDerivAt_evenPoly (C : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (evenPoly C (m + 1)) (x * evenPoly (shiftCoeff C) m x) x := by
  have := HasDerivAt.fun_sum (u := Finset.range (m + 1)) (A := fun j y => C j * y ^ (2 * j))
    (A' := fun j => C j * (((2 * j : ℕ) : ℝ) * x ^ (2 * j - 1)))
    fun j _ => (hasDerivAt_pow (2 * j) x).const_mul (C j)
  refine this.congr_deriv ?_
  rw [Finset.sum_range_succ', evenPoly, Finset.mul_sum]
  simp only [mul_zero, Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, shiftCoeff]
  push_cast
  ring

private theorem evenPoly_update_zero {C : ℕ → ℝ} (hC : C 0 = 0) (K : ℝ) (m : ℕ) (x : ℝ) :
    evenPoly (Function.update C 0 K) (m + 1) x = evenPoly C (m + 1) x + K := by
  simp [evenPoly, Finset.sum_range_succ', Function.update_apply, hC]

/-- The primitive coefficients: `shiftCoeff (primCoeff C) = C`, `primCoeff C 0 = 0`. -/
private def primCoeff (C : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else C (j - 1) / (2 * j)

private theorem shiftCoeff_primCoeff (C : ℕ → ℝ) : shiftCoeff (primCoeff C) = C := by
  funext j
  simp only [shiftCoeff, primCoeff, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
  push_cast
  field_simp

private theorem hasDerivAt_repeatedPhi_add_evenPoly {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) (k : ℕ) (C : ℕ → ℝ) :
    HasDerivAt (fun y => repeatedPhi f a (k + 1) y + evenPoly C (k + 1) y)
      (x * (repeatedPhi f a k x + evenPoly (shiftCoeff C) k x)) x :=
  ((hasDerivAt_repeatedPhi ordConnected_Icc (left_mem_Icc.2 hab.le) hf k
    (Icc_mem_nhds hx.1 hx.2)).add (hasDerivAt_evenPoly C k x)).congr_deriv (by ring)

private theorem hasDerivAt_repeatedPsi_div_add_evenPoly {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) (hx0 : x ≠ 0) (k : ℕ)
    (C : ℕ → ℝ) :
    HasDerivAt (fun y => repeatedPsi f a (k + 1) y / y + evenPoly C (k + 1) y)
      (repeatedPsi f a k x + oddPoly (shiftCoeff C) k x) x :=
  ((hasDerivAt_repeatedPsi_div ordConnected_Icc (left_mem_Icc.2 hab.le) hf k
    (Icc_mem_nhds hx.1 hx.2) hx0).add (hasDerivAt_evenPoly C k x)).congr_deriv
    (by rw [oddPoly_eq])

/-- **[CPSS14, Theorem 2], p. 6**, first equation: for `f` continuous on `[a, b]` and `0 ∉ (a, b)`,
`g` solves `(x⁻¹ d/dx)ⁿ g = f` on `(a, b)` (the iterates `(x⁻¹ d/dx)ⁱ g`, `i < n`, differentiable
there) exactly when `g = φₙ + ∑_{j<n} Cⱼ x^{2j}` on `(a, b)` for real constants `Cⱼ`. -/
theorem invDeriv_iterate_solution_iff {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (h0 : (0 : ℝ) ∉ Ioo a b) (n : ℕ) {g : ℝ → ℝ} :
    ((∀ i < n, DifferentiableOn ℝ (invDeriv^[i] g) (Ioo a b)) ∧
        EqOn (invDeriv^[n] g) f (Ioo a b)) ↔
      ∃ C : ℕ → ℝ, EqOn g (fun x => repeatedPhi f a n x + ∑ j ∈ Finset.range n, C j * x ^ (2 * j))
        (Ioo a b) := by
  have hI : IsOpen (Ioo a b) := isOpen_Ioo
  have hx0 : ∀ x ∈ Ioo a b, x ≠ 0 := fun x hx h => h0 (h ▸ hx)
  have hcongr : ∀ {g₁ g₂ : ℝ → ℝ}, EqOn g₁ g₂ (Ioo a b) →
      EqOn (invDeriv g₁) (invDeriv g₂) (Ioo a b) := by
    intro g₁ g₂ h x hx
    simp only [invDeriv]
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hI.mem_nhds hx) h)]
  have hstep : ∀ k C, EqOn (invDeriv fun y => repeatedPhi f a (k + 1) y + evenPoly C (k + 1) y)
      (fun y => repeatedPhi f a k y + evenPoly (shiftCoeff C) k y) (Ioo a b) := fun k C x hx => by
    simp only [invDeriv]
    rw [(hasDerivAt_repeatedPhi_add_evenPoly hab hf hx k C).deriv,
      inv_mul_cancel_left₀ (hx0 x hx)]
  constructor
  · induction n generalizing g with
    | zero =>
      rintro ⟨-, h⟩
      exact ⟨fun _ => 0, fun x hx => by simpa [repeatedPhi] using h hx⟩
    | succ n ih =>
      rintro ⟨hd, h⟩
      obtain ⟨C, hC⟩ := ih (g := invDeriv g) ⟨fun i hi => hd (i + 1) (by omega), h⟩
      have hg : DifferentiableOn ℝ g (Ioo a b) := hd 0 (by omega)
      obtain ⟨K, hK⟩ := hI.exists_eq_add_of_deriv_eq isPreconnected_Ioo hg
        (g := fun y => repeatedPhi f a (n + 1) y + evenPoly (primCoeff C) (n + 1) y)
        (fun x hx => (hasDerivAt_repeatedPhi_add_evenPoly hab hf hx n _
          ).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hasDerivAt_repeatedPhi_add_evenPoly hab hf hx n _).deriv, shiftCoeff_primCoeff]
          have := hC hx
          simp only [invDeriv] at this
          simp only [evenPoly]
          rw [← this]
          field_simp [hx0 x hx])
      refine ⟨Function.update (primCoeff C) 0 K, fun x hx => ?_⟩
      have := evenPoly_update_zero (C := primCoeff C) (by simp [primCoeff]) K n x
      rw [hK hx]
      simp only [evenPoly] at this ⊢
      rw [this]
      ring
  · rintro ⟨C, hC⟩
    have key : ∀ i ≤ n, EqOn (invDeriv^[i] g)
        (fun y => repeatedPhi f a (n - i) y + evenPoly (shiftCoeff^[i] C) (n - i) y)
        (Ioo a b) := by
      intro i
      induction i with
      | zero => intro _; simpa [evenPoly] using hC
      | succ i ih =>
        intro hi
        obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
        have h1 := ih (by omega)
        rw [hk] at h1
        rw [show n - (i + 1) = k by omega]
        intro x hx
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ((hcongr h1).trans (hstep k _)) hx
    refine ⟨fun i hi x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
      have h1 := key i hi.le
      rw [hk] at h1
      exact ((hasDerivAt_repeatedPhi_add_evenPoly hab hf hx k _).differentiableAt
        |>.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.mem_nhds hx) h1))
        |>.differentiableWithinAt
    · simpa [evenPoly, repeatedPhi] using key n le_rfl hx

/-- **[CPSS14, Theorem 2], p. 6**, second equation: for `f` continuous on `[a, b]` and
`0 ∉ (a, b)`, `g` solves `(d/dx x⁻¹)ⁿ g = f` on `(a, b)` (the iterates `(d/dx x⁻¹)ⁱ g / x`,
`i < n`, differentiable there) exactly when `g = ψₙ + ∑_{j<n} C̃ⱼ x^{2j+1}` on `(a, b)` for real
constants `C̃ⱼ`. -/
theorem derivInv_iterate_solution_iff {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (h0 : (0 : ℝ) ∉ Ioo a b) (n : ℕ) {g : ℝ → ℝ} :
    ((∀ i < n, DifferentiableOn ℝ (fun x => derivInv^[i] g x / x) (Ioo a b)) ∧
        EqOn (derivInv^[n] g) f (Ioo a b)) ↔
      ∃ C : ℕ → ℝ, EqOn g
        (fun x => repeatedPsi f a n x + ∑ j ∈ Finset.range n, C j * x ^ (2 * j + 1)) (Ioo a b) := by
  have hI : IsOpen (Ioo a b) := isOpen_Ioo
  have hx0 : ∀ x ∈ Ioo a b, x ≠ 0 := fun x hx h => h0 (h ▸ hx)
  have hcongr : ∀ {g₁ g₂ : ℝ → ℝ}, EqOn g₁ g₂ (Ioo a b) →
      EqOn (derivInv g₁) (derivInv g₂) (Ioo a b) := by
    intro g₁ g₂ h x hx
    simp only [derivInv]
    rw [Filter.EventuallyEq.deriv_eq (f := fun y => g₂ y / y)
      (Filter.eventually_of_mem (hI.mem_nhds hx) fun y hy => by simp only [h hy])]
  have hdiv : ∀ k C, ∀ x ∈ Ioo a b,
      (fun y => (repeatedPsi f a (k + 1) y + oddPoly C (k + 1) y) / y) =ᶠ[𝓝 x]
        fun y => repeatedPsi f a (k + 1) y / y + evenPoly C (k + 1) y := fun k C x hx =>
    Filter.eventually_of_mem (hI.mem_nhds hx) fun y hy => by
      dsimp only
      rw [oddPoly_eq]
      field_simp [hx0 y hy]
  have hstep : ∀ k C, EqOn (derivInv fun y => repeatedPsi f a (k + 1) y + oddPoly C (k + 1) y)
      (fun y => repeatedPsi f a k y + oddPoly (shiftCoeff C) k y) (Ioo a b) := fun k C x hx => by
    simp only [derivInv]
    rw [(hdiv k C x hx).deriv_eq,
      (hasDerivAt_repeatedPsi_div_add_evenPoly hab hf hx (hx0 x hx) k C).deriv]
  constructor
  · induction n generalizing g with
    | zero =>
      rintro ⟨-, h⟩
      exact ⟨fun _ => 0, fun x hx => by simpa [repeatedPsi] using h hx⟩
    | succ n ih =>
      rintro ⟨hd, h⟩
      obtain ⟨C, hC⟩ := ih (g := derivInv g) ⟨fun i hi => hd (i + 1) (by omega), h⟩
      have hg : DifferentiableOn ℝ (fun x => g x / x) (Ioo a b) := hd 0 (by omega)
      obtain ⟨K, hK⟩ := hI.exists_eq_add_of_deriv_eq isPreconnected_Ioo hg
        (g := fun y => repeatedPsi f a (n + 1) y / y + evenPoly (primCoeff C) (n + 1) y)
        (fun x hx => (hasDerivAt_repeatedPsi_div_add_evenPoly hab hf hx (hx0 x hx) n _
          ).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hasDerivAt_repeatedPsi_div_add_evenPoly hab hf hx (hx0 x hx) n _).deriv,
            shiftCoeff_primCoeff]
          exact hC hx)
      refine ⟨Function.update (primCoeff C) 0 K, fun x hx => ?_⟩
      have h1 := hK hx
      have h2 := evenPoly_update_zero (C := primCoeff C) (by simp [primCoeff]) K n x
      have h3 := oddPoly_eq (Function.update (primCoeff C) 0 K) (n + 1) x
      simp only [oddPoly] at h3
      simp only at h1
      dsimp only
      rw [h3, h2]
      field_simp [hx0 x hx] at h1 ⊢
      linear_combination h1
  · rintro ⟨C, hC⟩
    have key : ∀ i ≤ n, EqOn (derivInv^[i] g)
        (fun y => repeatedPsi f a (n - i) y + oddPoly (shiftCoeff^[i] C) (n - i) y)
        (Ioo a b) := by
      intro i
      induction i with
      | zero => intro _; simpa [oddPoly] using hC
      | succ i ih =>
        intro hi
        obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
        have h1 := ih (by omega)
        rw [hk] at h1
        rw [show n - (i + 1) = k by omega]
        intro x hx
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ((hcongr h1).trans (hstep k _)) hx
    refine ⟨fun i hi x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
      have h1 := key i hi.le
      rw [hk] at h1
      have hev : (fun y => derivInv^[i] g y / y) =ᶠ[𝓝 x]
          fun y => repeatedPsi f a (k + 1) y / y + evenPoly (shiftCoeff^[i] C) (k + 1) y :=
        Filter.EventuallyEq.trans (Filter.eventually_of_mem (hI.mem_nhds hx) fun y hy => by
          simp only [h1 hy]) (hdiv k _ x hx)
      exact ((hasDerivAt_repeatedPsi_div_add_evenPoly hab hf hx (hx0 x hx) k _).differentiableAt
        |>.congr_of_eventuallyEq hev).differentiableWithinAt
    · simpa [oddPoly, repeatedPsi] using key n le_rfl hx

end ClassicalAnalysis
