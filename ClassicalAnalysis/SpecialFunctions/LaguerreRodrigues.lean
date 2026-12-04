/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.LaguerreOrthogonality
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The Rodrigues formula of the generalized Laguerre polynomials

Clifford-free.  For real `α` and `x > 0`,

`L_n^α(x) = x^{−α} eˣ/n! · dⁿ/dxⁿ (e^{−x} x^{n+α})`

(`generalizedLaguerre_eq_rodrigues`), [BDeSS04, §3].  The `k`-th derivative of `e^{−t} t^β` is
`e^{−t} t^{β−k} Q_k(t)` with `Q_k = ∑ᵢ C(k, i)(−1)ⁱ (β)_{k−i}↓ tⁱ`, the falling factorials
`(β)_j↓ = β(β − 1)⋯(β − j + 1)` (`iteratedDeriv_exp_neg_mul_rpow`, by Pascal's rule), and at
`β = n + α`, `Q_n = n! L_n^α`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Set Filter Topology

namespace ClassicalAnalysis

/-- `Q_k = ∑_{i ≤ k} C(k, i)(−1)ⁱ (β)_{k−i}↓ Xⁱ`. -/
def laguerreRodriguesPoly (β : ℝ) (k : ℕ) : ℝ[X] :=
  ∑ i ∈ range (k + 1), C ((k.choose i : ℝ) * (-1) ^ i * (descPochhammer ℝ (k - i)).eval β) * X ^ i

theorem coeff_laguerreRodriguesPoly (β : ℝ) (k i : ℕ) :
    (laguerreRodriguesPoly β k).coeff i =
      (k.choose i : ℝ) * (-1) ^ i * (descPochhammer ℝ (k - i)).eval β := by
  rw [laguerreRodriguesPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- **Pascal's rule for `Q_k`**: `Q_{k+1} = (β − k) Q_k − X Q_k + X Q_k′`. -/
theorem laguerreRodriguesPoly_succ (β : ℝ) (k : ℕ) :
    laguerreRodriguesPoly β (k + 1) = C (β - k) * laguerreRodriguesPoly β k -
      X * laguerreRodriguesPoly β k + X * derivative (laguerreRodriguesPoly β k) := by
  ext i
  rw [coeff_add, coeff_sub, coeff_C_mul, coeff_laguerreRodriguesPoly]
  rcases i with _ | i
  · simp only [coeff_X_mul_zero, sub_zero, add_zero, coeff_laguerreRodriguesPoly, Nat.choose_zero_right,
      pow_zero, Nat.sub_zero, Nat.cast_one, one_mul]
    rw [descPochhammer_succ_eval]; ring
  · simp only [coeff_X_mul, coeff_derivative, coeff_laguerreRodriguesPoly]
    rw [Nat.choose_succ_succ', Nat.succ_sub_succ]
    rcases Nat.lt_or_ge k (i + 1) with h | h
    · rw [Nat.choose_eq_zero_of_lt h]
      rcases Nat.lt_or_ge k i with h' | h'
      · rw [Nat.choose_eq_zero_of_lt h']; simp
      · have hk : k = i := by omega
        subst hk
        simp [pow_succ]
    · have e : k - i = (k - (i + 1)) + 1 := by omega
      rw [e, descPochhammer_succ_eval]
      push_cast
      rw [Nat.cast_sub h]
      push_cast
      ring

/-- **The derivatives of `e^{−t} t^β`**: for `t > 0`,
`dᵏ/dtᵏ (e^{−t} t^β) = e^{−t} t^{β−k} Q_k(t)`. -/
theorem iteratedDeriv_exp_neg_mul_rpow (β : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv k (fun s => Real.exp (-s) * s ^ β) t =
      Real.exp (-t) * t ^ (β - k) * (laguerreRodriguesPoly β k).eval t := by
  induction k generalizing t with
  | zero => simp [laguerreRodriguesPoly]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun s => Real.exp (-s) * s ^ β) =ᶠ[𝓝 t]
        fun s => Real.exp (-s) * s ^ (β - k) * (laguerreRodriguesPoly β k).eval s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using ih hs
    rw [hev.deriv_eq]
    set Q := laguerreRodriguesPoly β k
    have h1 : HasDerivAt (fun s => Real.exp (-s) * s ^ (β - k))
        (-Real.exp (-t) * t ^ (β - k) + Real.exp (-t) * ((β - k) * t ^ (β - k - 1))) t := by
      have := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul
        (Real.hasDerivAt_rpow_const (p := β - k) (Or.inl ht.ne'))
      convert this using 1
      · funext s; simp [Function.comp_def]
      · simp only [Function.comp_apply]; ring
    have h2 : HasDerivAt (fun s => Real.exp (-s) * s ^ (β - k) * Q.eval s)
        ((-Real.exp (-t) * t ^ (β - k) + Real.exp (-t) * ((β - k) * t ^ (β - k - 1))) * Q.eval t +
          Real.exp (-t) * t ^ (β - k) * (derivative Q).eval t) t := h1.mul (Polynomial.hasDerivAt Q t)
    rw [h2.deriv, laguerreRodriguesPoly_succ]
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X]
    have e1 : t ^ (β - k) = t ^ (β - ((k + 1 : ℕ) : ℝ)) * t := by
      rw [← Real.rpow_add_one ht.ne']; push_cast; ring_nf
    have e2 : t ^ (β - k - 1) = t ^ (β - ((k + 1 : ℕ) : ℝ)) := by push_cast; ring_nf
    rw [e1, e2]
    ring

/-- `n! L_n^α = Q_n` at `β = n + α`. -/
theorem factorial_smul_generalizedLaguerre (α : ℝ) (n : ℕ) :
    C (n.factorial : ℝ) * generalizedLaguerre α n = laguerreRodriguesPoly (n + α) n := by
  ext i
  rw [coeff_C_mul, coeff_generalizedLaguerre, coeff_laguerreRodriguesPoly]
  split_ifs with hi
  · rw [ringChoose_eq_prod, descPochhammer_eval_eq_prod_range, Nat.cast_choose ℝ hi]
    have h1 : (i.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((n - i).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- **The Rodrigues formula** [BDeSS04, §3]: for `x > 0`,
`L_n^α(x) = x^{−α} eˣ/n! · dⁿ/dxⁿ (e^{−x} x^{n+α})`. -/
theorem generalizedLaguerre_eq_rodrigues (α : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (generalizedLaguerre α n).eval x =
      x ^ (-α) * Real.exp x / n.factorial *
        iteratedDeriv n (fun t => Real.exp (-t) * t ^ ((n : ℝ) + α)) x := by
  rw [iteratedDeriv_exp_neg_mul_rpow _ n hx, ← factorial_smul_generalizedLaguerre, eval_mul, eval_C,
    show (n : ℝ) + α - n = α by ring]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have he : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hp : x ^ (-α) * x ^ α = 1 := by rw [← Real.rpow_add hx]; simp
  calc (generalizedLaguerre α n).eval x
      = (x ^ (-α) * x ^ α) * (Real.exp x * Real.exp (-x)) * ((n.factorial : ℝ) / n.factorial) *
          (generalizedLaguerre α n).eval x := by rw [hp, he, div_self hf]; ring
    _ = _ := by ring

end ClassicalAnalysis
