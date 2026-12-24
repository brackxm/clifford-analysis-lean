/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gegenbauer.WeightedIntegral
public import ClassicalAnalysis.Gegenbauer.GeneratingFunction

/-!
# Raising the parameter of Gegenbauer polynomials

The one-variable identities of [ADW21, §1.2, pp. 6–7] and [ADW21, §3, p. 12]:

* `gegenbauerPolynomial_eval_eq_sum_Gamma` — **(1.6)**, the explicit sum
  `C_k^λ(z) = ∑_{j ≤ k/2} (−1)^j Γ(k − j + λ)/(Γ(λ) j! (k − 2j)!) (2z)^{k−2j}`, `λ > −1/2`;
* `X_mul_gegenbauerPolynomial_add_one_succ_eq` — **(1.8)**, the recurrence for `z C_{k−1}^{λ+1}`;
* `gegenbauerPolynomial_one_sub_sq_mul_eq` — **(1.9)**,
  `4λ(ℓ + λ + 1)(1 − t²) C_ℓ^{λ+1} = (ℓ + 2λ)(ℓ + 2λ + 1) C_ℓ^λ − (ℓ + 1)(ℓ + 2) C_{ℓ+2}^λ`;
* `add_div_mul_gegenbauerPolynomial_add_two`, `add_div_mul_gegenbauerPolynomial_eval` —
  **(1.10)**, `(λ + m)/λ C_m^λ = C_m^{λ+1} − C_{m−2}^{λ+1}`;
* `X_mul_derivative_gegenbauerPolynomial_succ_sub`,
  `X_mul_gegenbauerPolynomial_add_one_sub_add_two` — **(1.11)**, both forms;
* `two_mul_chebyshev_T_add_two`, `two_mul_chebyshev_T_eval` — **(1.15)**,
  `2T_k = C_k^1 − C_{k−2}^1`, `k ≥ 1`;
* `tendsto_add_div_mul_gegenbauerPolynomial_eval` — the limit of **(1.14)**,
  `(k + λ)/λ C_k^λ(w) → 2T_k(w)` as `λ → 0`, `k ≥ 1`;
* `exists_gegenbauerPolynomial_eq_sum_add_nat` — **Lemma 3.1**, `λ > 0`:
  `C_{k+2m}^λ = ∑_{j ≤ m} α_j C_{k+2(m−j)}^{λ+m}` with
  `α_m = (−1)^m Γ(λ + m) Γ(λ + k + m + 1)/(Γ(λ) Γ(λ + k + 2m + 1))`;
* `exists_two_mul_chebyshev_T_eq_sum` — **Corollary 3.2**, `m ≥ 1`:
  `2T_{k+2m} = ∑_{j ≤ m} α̂_j C_{k+2(m−j)}^m` with `α̂_m = (−1)^m Γ(m) Γ(k + m + 1)/Γ(k + 2m)`.

## Departures

Indices below `0` are avoided: the identities are stated with `k + 2` (or `k + 1`) for `k`, the
low cases separately, or with `C_{−1} = C_{−2} = 0` written as an `if`. In (1.6) Mathlib's
`Γ(0) = 0` makes the right side `0` at `λ = 0`, `k = 0`, where the printed quotient is undefined;
the statement there assumes `λ ≠ 0 ∨ k ≠ 0` (for `λ = 0`, `k ≥ 1` both sides are `0`). (1.15)
holds for `k ≥ 1` only (`2T_0 = 2 ≠ 1 = C_0^1`), the range in which the paper uses it.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter Topology

namespace ClassicalAnalysis

/-! ## (1.6): the explicit sum with Gamma -/

/-- `(μ)_n = Γ(μ + n)/Γ(μ)` for `μ > −1/2`, `μ ≠ 0`. -/
private theorem ascPochhammer_eval_eq_Gamma_div {μ : ℝ} (hμ : -1 / 2 < μ) (hμ0 : μ ≠ 0) (n : ℕ) :
    (ascPochhammer ℝ n).eval μ = Real.Gamma (μ + n) / Real.Gamma μ := by
  have hne : ∀ i : ℕ, μ + i ≠ 0 := by
    intro i
    rcases i with _ | i
    · simpa using hμ0
    · have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      push_cast
      intro h
      linarith
  have hΓ : Real.Gamma μ ≠ 0 := Real.Gamma_ne_zero fun m h => by
    have := hne m
    rw [h] at this
    exact this (by ring)
  rw [Gamma_add_nat_eq_mul_ascPochhammer fun i _ => hne i, mul_div_cancel_right₀ _ hΓ]

/-- **The explicit sum (1.6)** [ADW21, (1.6), p. 6]: for `λ > −1/2`,
`C_k^λ(z) = ∑_{j ≤ k/2} (−1)^j Γ(k − j + λ)/(Γ(λ) j! (k − 2j)!) (2z)^{k−2j}`; at `λ = 0` the
degree `k = 0` is excluded (Mathlib's `Γ(0) = 0`). -/
theorem gegenbauerPolynomial_eval_eq_sum_Gamma {μ : ℝ} (hμ : -1 / 2 < μ) {k : ℕ}
    (hμk : μ ≠ 0 ∨ k ≠ 0) (z : ℝ) :
    (gegenbauerPolynomial μ k).eval z =
      ∑ j ∈ range (k / 2 + 1), (-1) ^ j * Real.Gamma ((k - j : ℕ) + μ) /
        (Real.Gamma μ * (j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ)) *
          (2 * z) ^ (k - 2 * j) := by
  rcases eq_or_ne μ 0 with rfl | hμ0
  · have hk : 0 < k := Nat.pos_of_ne_zero (hμk.resolve_left (not_not.mpr rfl))
    rw [gegenbauerPolynomial_param_zero hk, eval_zero]
    simp [Real.Gamma_zero]
  rw [gegenbauerPolynomial_eq_sum, eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_mul, eval_C, eval_X,
    ascPochhammer_eval_eq_Gamma_div hμ hμ0, add_comm μ]
  ring

/-! ## (1.8), (1.9), (1.10), (1.11) -/

/-- **The recurrence (1.8)** [ADW21, (1.8), p. 6], with `k + 2` for `k`, multiplied out:
`2(k + 2 + λ) z C_{k+1}^{λ+1} = (k + 2) C_{k+2}^{λ+1} + (k + 2 + 2λ) C_k^{λ+1}`. -/
theorem two_mul_X_mul_gegenbauerPolynomial_add_one (μ : ℝ) (k : ℕ) :
    C (2 * ((k : ℝ) + 2 + μ)) * X * gegenbauerPolynomial (μ + 1) (k + 1) =
      C ((k : ℝ) + 2) * gegenbauerPolynomial (μ + 1) (k + 2) +
        C ((k : ℝ) + 2 + 2 * μ) * gegenbauerPolynomial (μ + 1) k := by
  have h := two_mul_X_mul_gegenbauerPolynomial_succ (μ + 1) k
  rw [show 2 * ((k : ℝ) + 1 + (μ + 1)) = 2 * ((k : ℝ) + 2 + μ) by ring,
    show (k : ℝ) + 2 * (μ + 1) = (k : ℝ) + 2 + 2 * μ by ring] at h
  exact h

/-- **The recurrence (1.8)** [ADW21, (1.8), p. 6] as printed, for `λ > −1/2` and `k ≥ 2`
(written `k + 2`): `z C_{k−1}^{λ+1}(z) = k/(2(k + λ)) C_k^{λ+1}(z) + (k + 2λ)/(2(k + λ))
C_{k−2}^{λ+1}(z)`. -/
theorem X_mul_gegenbauerPolynomial_add_one_succ_eq {μ : ℝ} (hμ : -1 / 2 < μ) (k : ℕ) (z : ℝ) :
    z * (gegenbauerPolynomial (μ + 1) (k + 1)).eval z =
      ((k : ℝ) + 2) / (2 * ((k : ℝ) + 2 + μ)) * (gegenbauerPolynomial (μ + 1) (k + 2)).eval z +
        ((k : ℝ) + 2 + 2 * μ) / (2 * ((k : ℝ) + 2 + μ)) *
          (gegenbauerPolynomial (μ + 1) k).eval z := by
  have h := congrArg (eval z) (two_mul_X_mul_gegenbauerPolynomial_add_one μ k)
  simp only [eval_mul, eval_add, eval_C, eval_X] at h
  have hk : (k : ℝ) + 2 + μ ≠ 0 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    intro h0
    linarith
  field_simp
  linear_combination h

/-- **(1.8) at `k = 1`**: `z C_0^{λ+1}(z) = 1/(2(1 + λ)) C_1^{λ+1}(z)` for `λ > −1/2`. -/
theorem X_mul_gegenbauerPolynomial_add_one_zero_eq {μ : ℝ} (hμ : -1 / 2 < μ) (z : ℝ) :
    z * (gegenbauerPolynomial (μ + 1) 0).eval z =
      1 / (2 * (1 + μ)) * (gegenbauerPolynomial (μ + 1) 1).eval z := by
  have : 1 + μ ≠ 0 := by intro h; linarith
  simp only [gegenbauerPolynomial_zero, gegenbauerPolynomial_one, eval_one, eval_mul, eval_C,
    eval_X]
  field_simp
  ring

/-- **(1.9)** [ADW21, (1.9), p. 6]: `4λ(ℓ + λ + 1)(1 − t²) C_ℓ^{λ+1}(t)
= (ℓ + 2λ)(ℓ + 2λ + 1) C_ℓ^λ(t) − (ℓ + 1)(ℓ + 2) C_{ℓ+2}^λ(t)`, every real `λ`. -/
theorem gegenbauerPolynomial_one_sub_sq_mul_eq (μ : ℝ) (ℓ : ℕ) (t : ℝ) :
    4 * μ * ((ℓ : ℝ) + μ + 1) * (1 - t ^ 2) * (gegenbauerPolynomial (μ + 1) ℓ).eval t =
      ((ℓ : ℝ) + 2 * μ) * ((ℓ : ℝ) + 2 * μ + 1) * (gegenbauerPolynomial μ ℓ).eval t -
        ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 2) * (gegenbauerPolynomial μ (ℓ + 2)).eval t := by
  have h1 := gegenbauerPolynomial_eval_recurrence_one_sub_sq μ ℓ t
  have h2 := congrArg (eval t) (two_mul_X_mul_gegenbauerPolynomial_succ μ ℓ)
  simp only [eval_mul, eval_add, eval_C, eval_X] at h2
  push_cast at h1
  linear_combination (-2 * ((ℓ : ℝ) + 1 + μ)) * h1 + ((ℓ : ℝ) + 1 + 2 * μ) * h2

/-- **(1.10)** [ADW21, (1.10), p. 6], with `m + 2` for `m`, for `λ ≠ 0`:
`(λ + m + 2)/λ C_{m+2}^λ = C_{m+2}^{λ+1} − C_m^{λ+1}`. -/
theorem add_div_mul_gegenbauerPolynomial_add_two {μ : ℝ} (hμ : μ ≠ 0) (m : ℕ) :
    C ((μ + ((m + 2 : ℕ) : ℝ)) / μ) * gegenbauerPolynomial μ (m + 2) =
      gegenbauerPolynomial (μ + 1) (m + 2) - gegenbauerPolynomial (μ + 1) m := by
  have h := gegenbauerPolynomial_add_two_mul_add_eq μ m
  rw [show C ((μ + ((m + 2 : ℕ) : ℝ)) / μ) = C μ⁻¹ * C ((m : ℝ) + 2 + μ) by
      rw [← C_mul]; push_cast; ring_nf,
    mul_assoc, h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hμ, C_1, one_mul]

/-- **(1.10) for every degree** [ADW21, (1.10), p. 6], `λ ≠ 0`:
`(λ + m)/λ C_m^λ(t) = C_m^{λ+1}(t) − C_{m−2}^{λ+1}(t)`, with `C_{−2} = C_{−1} = 0`. -/
theorem add_div_mul_gegenbauerPolynomial_eval {μ : ℝ} (hμ : μ ≠ 0) (m : ℕ) (t : ℝ) :
    (μ + m) / μ * (gegenbauerPolynomial μ m).eval t =
      (gegenbauerPolynomial (μ + 1) m).eval t -
        if 2 ≤ m then (gegenbauerPolynomial (μ + 1) (m - 2)).eval t else 0 := by
  rw [div_mul_eq_mul_div, div_eq_iff hμ, add_comm μ, add_mul_gegenbauerPolynomial_eval]
  ring

/-- **(1.11), first form** [ADW21, (1.11), p. 6], with `k + 1` for `k`:
`t (C_{k+1}^λ)′ − (k + 1) C_{k+1}^λ = (C_k^λ)′`, every real `λ`. -/
theorem X_mul_derivative_gegenbauerPolynomial_succ_sub (μ : ℝ) (k : ℕ) :
    X * derivative (gegenbauerPolynomial μ (k + 1)) -
        C ((k : ℝ) + 1) * gegenbauerPolynomial μ (k + 1) =
      derivative (gegenbauerPolynomial μ k) := by
  rw [derivative_gegenbauerPolynomial_succ_eq, gegenbauerPolynomial_succ_mul_eq]
  ring

/-- **(1.11), second form** [ADW21, (1.11), p. 6], with `k + 2` for `k`:
`2λ t C_{k+1}^{λ+1} − (k + 2) C_{k+2}^λ = 2λ C_k^{λ+1}`, every real `λ`. -/
theorem X_mul_gegenbauerPolynomial_add_one_sub_add_two (μ : ℝ) (k : ℕ) :
    C (2 * μ) * X * gegenbauerPolynomial (μ + 1) (k + 1) -
        C ((k : ℝ) + 2) * gegenbauerPolynomial μ (k + 2) =
      C (2 * μ) * gegenbauerPolynomial (μ + 1) k := by
  have h := X_mul_derivative_gegenbauerPolynomial_succ_sub μ (k + 1)
  rw [derivative_gegenbauerPolynomial, derivative_gegenbauerPolynomial] at h
  push_cast at h
  rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at h
  rw [← h]
  ring

/-- **(1.11), second form at `k = 1`**: `2λ t C_0^{λ+1} − C_1^λ = 0`. -/
theorem X_mul_gegenbauerPolynomial_add_one_zero_sub_one (μ : ℝ) :
    C (2 * μ) * X * gegenbauerPolynomial (μ + 1) 0 - gegenbauerPolynomial μ 1 = 0 := by
  simp

/-! ## (1.15) and the limit (1.14) -/

/-- **(1.15)** [ADW21, (1.15), p. 6], with `k + 2` for `k`: `2T_{k+2} = C_{k+2}^1 − C_k^1`. -/
theorem two_mul_chebyshev_T_add_two (k : ℕ) :
    2 * Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
      gegenbauerPolynomial 1 (k + 2) - gegenbauerPolynomial 1 k := by
  rw [gegenbauerPolynomial_one_eq_chebyshev_U, gegenbauerPolynomial_one_eq_chebyshev_U,
    show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; ring, Chebyshev.two_mul_T_eq_U_sub_U]

/-- **(1.15) for every `k ≥ 1`** [ADW21, (1.15), p. 6]: `2T_k(t) = C_k^1(t) − C_{k−2}^1(t)`, with
`C_{−1} = 0`. -/
theorem two_mul_chebyshev_T_eval {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    2 * (Chebyshev.T ℝ k).eval t =
      (gegenbauerPolynomial 1 k).eval t -
        if 2 ≤ k then (gegenbauerPolynomial 1 (k - 2)).eval t else 0 := by
  obtain rfl | ⟨k, rfl⟩ : k = 1 ∨ ∃ k', k = k' + 2 := by
    rcases k with _ | _ | k
    · omega
    · exact Or.inl rfl
    · exact Or.inr ⟨k, rfl⟩
  · simp [C_ofNat]
  · have h := congrArg (eval t) (two_mul_chebyshev_T_add_two k)
    simp only [eval_mul, eval_sub, eval_ofNat] at h
    rw [ite_eq_left (by omega : 2 ≤ k + 2), Nat.add_sub_cancel, ← h]

/-- The Gegenbauer polynomial is continuous in its parameter. -/
theorem continuous_gegenbauerPolynomial_eval_param (k : ℕ) (t : ℝ) :
    Continuous fun μ : ℝ => (gegenbauerPolynomial μ k).eval t := by
  simp_rw [gegenbauerPolynomial_eval_eq_sum]
  refine continuous_finsetSum _ fun i _ => ?_
  unfold gegenbauerCoeff
  split_ifs
  · exact ((((ascPochhammer ℝ (k - i)).continuous.const_mul _).mul continuous_const).div_const
      _).mul continuous_const
  · exact continuous_const

/-- **The limit of (1.14)** [ADW21, (1.14), p. 6] in one variable: for `k ≥ 1`,
`(k + λ)/λ C_k^λ(w) → 2T_k(w)` as `λ → 0`, `λ ≠ 0`. -/
theorem tendsto_add_div_mul_gegenbauerPolynomial_eval {k : ℕ} (hk : 1 ≤ k) (w : ℝ) :
    Tendsto (fun μ : ℝ => ((k : ℝ) + μ) / μ * (gegenbauerPolynomial μ k).eval w) (𝓝[≠] 0)
      (𝓝 (2 * (Chebyshev.T ℝ k).eval w)) := by
  set g : ℝ → ℝ := fun μ => (gegenbauerPolynomial (μ + 1) k).eval w -
    if 2 ≤ k then (gegenbauerPolynomial (μ + 1) (k - 2)).eval w else 0
  have hg : Continuous g := by
    refine ((continuous_gegenbauerPolynomial_eval_param k w).comp
      (continuous_id.add continuous_const)).sub ?_
    split_ifs
    · exact (continuous_gegenbauerPolynomial_eval_param _ w).comp
        (continuous_id.add continuous_const)
    · exact continuous_const
  have h0 : g 0 = 2 * (Chebyshev.T ℝ k).eval w := by
    simp only [g, zero_add]
    rw [two_mul_chebyshev_T_eval hk]
  rw [← h0]
  refine (hg.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ (hμ : μ ≠ 0)
  rw [add_comm (k : ℝ), add_div_mul_gegenbauerPolynomial_eval hμ]

/-! ## Lemma 3.1 and Corollary 3.2 -/

/-- Combining `∑ β_i P_{k+2+2(m−i)} − ∑ γ_i P_{k+2(m−i)}` into one sum over `i ≤ m + 1`. -/
private theorem sum_sub_sum_eq_sum_succ (P : ℕ → ℝ[X]) (β γ : ℕ → ℝ) (k m : ℕ) :
    ∑ i ∈ range (m + 1), C (β i) * P (k + 2 + 2 * (m - i)) -
        ∑ i ∈ range (m + 1), C (γ i) * P (k + 2 * (m - i)) =
      ∑ i ∈ range (m + 1 + 1), C ((if i ≤ m then β i else 0) - if i = 0 then 0 else γ (i - 1)) *
        P (k + 2 * (m + 1 - i)) := by
  simp only [C_sub, sub_mul, sum_sub_distrib]
  congr 1
  · rw [sum_range_succ _ (m + 1), ite_eq_right (by omega : ¬ m + 1 ≤ m), C_0, zero_mul,
      add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [ite_eq_left (by omega : i ≤ m), show k + 2 + 2 * (m - i) = k + 2 * (m + 1 - i) by omega]
  · rw [sum_range_succ' _ (m + 1), ite_eq_left rfl, C_0, zero_mul, add_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [ite_eq_right (by omega : i + 1 ≠ 0), Nat.add_sub_cancel,
      show m + 1 - (i + 1) = m - i by omega]

/-- **Lemma 3.1** [ADW21, Lemma 3.1, p. 12]: for `λ > 0`,
`C_{k+2m}^λ = ∑_{j=0}^m α_j C_{k+2(m−j)}^{λ+m}` with
`α_m = (−1)^m Γ(λ + m) Γ(λ + k + m + 1)/(Γ(λ) Γ(λ + k + 2m + 1))`. -/
theorem exists_gegenbauerPolynomial_eq_sum_add_nat {μ : ℝ} (hμ : 0 < μ) (k m : ℕ) :
    ∃ α : ℕ → ℝ, gegenbauerPolynomial μ (k + 2 * m) =
        ∑ j ∈ range (m + 1), C (α j) * gegenbauerPolynomial (μ + m) (k + 2 * (m - j)) ∧
      α m = (-1) ^ m * Real.Gamma (μ + m) * Real.Gamma (μ + k + m + 1) /
        (Real.Gamma μ * Real.Gamma (μ + k + 2 * m + 1)) := by
  induction m generalizing μ k with
  | zero =>
    refine ⟨fun _ => 1, by simp, ?_⟩
    have h1 := (Real.Gamma_pos_of_pos hμ).ne'
    have h2 := (Real.Gamma_pos_of_pos (by positivity : 0 < μ + k + 1)).ne'
    simp only [pow_zero, Nat.cast_zero, add_zero, mul_zero, one_mul]
    field_simp
  | succ m ih =>
    have hμ1 : 0 < μ + 1 := by linarith
    obtain ⟨β, hβ, -⟩ := ih hμ1 (k + 2)
    obtain ⟨γ, hγ, hγm⟩ := ih hμ1 k
    set c : ℝ := μ / (μ + ((k + 2 * m + 2 : ℕ) : ℝ))
    refine ⟨fun i => c * ((if i ≤ m then β i else 0) - if i = 0 then 0 else γ (i - 1)), ?_, ?_⟩
    · have hrec := add_div_mul_gegenbauerPolynomial_add_two hμ.ne' (k + 2 * m)
      have hc : C c * C ((μ + ((k + 2 * m + 2 : ℕ) : ℝ)) / μ) = 1 := by
        rw [← C_mul, ← C_1]
        congr 1
        have : 0 < μ + ((k + 2 * m + 2 : ℕ) : ℝ) := by positivity
        simp only [c]
        field_simp
      have hpar : μ + 1 + (m : ℝ) = μ + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [show k + 2 * (m + 1) = k + 2 * m + 2 by ring, ← one_mul (gegenbauerPolynomial μ _),
        ← hc, mul_assoc, hrec, show k + 2 * m + 2 = k + 2 + 2 * m by ring, hβ, hγ, hpar,
        sum_sub_sum_eq_sum_succ (fun n => gegenbauerPolynomial (μ + ((m + 1 : ℕ) : ℝ)) n),
        mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← C_mul]
    · simp only [show ¬ m + 1 ≤ m by omega, ↓reduceIte, show m + 1 ≠ 0 by omega,
        Nat.add_sub_cancel, zero_sub, hγm]
      have hΓ1 : Real.Gamma (μ + 1) = μ * Real.Gamma μ := Real.Gamma_add_one hμ.ne'
      have hΓ2 : Real.Gamma (μ + k + 2 * ((m + 1 : ℕ) : ℝ) + 1) =
          (μ + ((k + 2 * m + 2 : ℕ) : ℝ)) * Real.Gamma (μ + 1 + k + 2 * m + 1) := by
        rw [show μ + k + 2 * ((m + 1 : ℕ) : ℝ) + 1 = (μ + 1 + k + 2 * m + 1) + 1 by push_cast; ring,
          Real.Gamma_add_one (by positivity)]
        push_cast
        ring
      rw [hΓ2, hΓ1, show μ + 1 + (m : ℝ) = μ + ((m + 1 : ℕ) : ℝ) by push_cast; ring,
        show μ + 1 + k + m + 1 = μ + k + ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
      have h1 := (Real.Gamma_pos_of_pos hμ).ne'
      have h2 := (Real.Gamma_pos_of_pos (by positivity : 0 < μ + 1 + k + 2 * m + 1)).ne'
      have h3 : 0 < μ + ((k + 2 * m + 2 : ℕ) : ℝ) := by positivity
      simp only [c]
      field_simp
      ring

/-- **Corollary 3.2** [ADW21, Corollary 3.2, p. 12]: for `m ≥ 1`,
`2T_{k+2m} = ∑_{j=0}^m α̂_j C_{k+2(m−j)}^m` with `α̂_m = (−1)^m Γ(m) Γ(k + m + 1)/Γ(k + 2m)`. -/
theorem exists_two_mul_chebyshev_T_eq_sum (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ α : ℕ → ℝ, 2 * Chebyshev.T ℝ ((k + 2 * m : ℕ) : ℤ) =
        ∑ j ∈ range (m + 1), C (α j) * gegenbauerPolynomial m (k + 2 * (m - j)) ∧
      α m = (-1) ^ m * Real.Gamma m * Real.Gamma (k + m + 1) / Real.Gamma (k + 2 * m) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨β, hβ, -⟩ := exists_gegenbauerPolynomial_eq_sum_add_nat one_pos (k + 2) m
  obtain ⟨γ, hγ, hγm⟩ := exists_gegenbauerPolynomial_eq_sum_add_nat one_pos k m
  refine ⟨fun i => (if i ≤ m then β i else 0) - if i = 0 then 0 else γ (i - 1), ?_, ?_⟩
  · rw [show k + 2 * (m + 1) = k + 2 * m + 2 by ring, two_mul_chebyshev_T_add_two,
      show k + 2 * m + 2 = k + 2 + 2 * m by ring, hβ, hγ,
      show (1 : ℝ) + m = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
    exact sum_sub_sum_eq_sum_succ (fun n => gegenbauerPolynomial ((m + 1 : ℕ) : ℝ) n) β γ k m
  · simp only [show ¬ m + 1 ≤ m by omega, ↓reduceIte, show m + 1 ≠ 0 by omega,
      Nat.add_sub_cancel, zero_sub, hγm, Real.Gamma_one]
    push_cast
    rw [show (1 : ℝ) + m = m + 1 by ring, show (1 : ℝ) + k + m + 1 = k + (m + 1) + 1 by ring,
      show (1 : ℝ) + k + 2 * m + 1 = k + 2 * (m + 1) by ring]
    ring

end ClassicalAnalysis
