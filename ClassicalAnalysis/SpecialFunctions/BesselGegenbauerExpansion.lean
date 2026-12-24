/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.ChebyshevBesselExpansion
public import ClassicalAnalysis.SpecialFunctions.BesselRatioProfileCalculus
public import ClassicalAnalysis.Gegenbauer.GeneratingFunction

/-!
# The Gegenbauer–Bessel expansion of the profiles `H^n_ν`

Clifford-free.  [DBDS11, Theorems 4.2 and 5.3], in one formula: for `λ > 0`, `n ≤ 2λ`, `z > 0`
and `|w| ≤ 1`, with `s = zw`, `t = z√(1 − w²)`,

`H^n_{λ−1/2}(s, t²) = ∑_{k ≡ n (2)} √(2/π) Γ(λ) 2ⁿ (k + λ) Γ((k + n + 1)/2)/Γ((k − n + 1)/2 + λ)
  z^{−λ} J_{k+λ}(z) C_k^λ(w)`   (`hasSum_besselRatioProfile`).

The proof, by induction on `n`:

* **`n = 0`** — `J̃_{λ−1/2}(z√(1 − w²))`: both sides are continuous in `w` on `[−1, 1]` and have the
  same Gegenbauer moments, Gegenbauer's integral `∫ Φ_ν(z²(1 − t²)) (1 − t²)^ν C_{2q}^{ν+1/2}(t) dt`
  (`integral_besselProfile_mul_gegenbauer`, odd moments vanish by parity) against orthogonality and
  the norms `h_k`, with Legendre's duplication formula; the moment uniqueness of
  `ClassicalAnalysis/SpecialFunctions/GegenbauerMomentUniqueness.lean` concludes.
* **`n → n + 1`** — `H^{n+1}_ν = s H^n_ν + n H^{n−1}_{ν−1}` (`besselRatioProfile_succ`): the
  series of `s H^n_ν` is rearranged by
  `(k + λ) w C_k^λ = ((k + 1) C_{k+1}^λ + (k + 2λ − 1) C_{k−1}^λ)/2`, that of `H^{n−1}_{ν−1}`
  (level `λ − 1`) by `Γ(λ − 1)(k + λ − 1) C_k^{λ−1} = Γ(λ)(C_k^λ − C_{k−2}^λ)`,
  and the two collected by `z(J_{μ−1}(z) + J_{μ+1}(z)) = 2μ J_μ(z)`; at level `λ − 1 = 0` the
  normalized Gegenbauer polynomial is Chebyshev's `C_k^1 − C_{k−2}^1 = 2T_k`, and the series of
  `J̃_{−1/2}` is `hasSum_besselRatio_neg_half`.

The coefficients are written `√(2/π) 2ⁿ R_{n,λ}(k) · Γ(λ)(k + λ) C_k^λ` with
`R_{n,λ}(k) = Γ((k + n + 1)/2)/Γ((k − n + 1)/2 + λ)`,
`Γ(λ)(k + λ) C_k^λ = Γ(λ + 1)(C_k^{λ+1} − C_{k−2}^{λ+1})`.

## Main results

* `hasSum_besselRatioProfile` — **the expansion**.
* `hasSum_besselRatio_gegenbauer` — the case `n = 0`, `J̃_{λ−1/2}(z√(1 − w²))`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Polynomial Topology
open scoped Nat

namespace ClassicalAnalysis

/-! ## The reduced coefficients -/

/-- `R_{n,λ}(k) = Γ((k + n + 1)/2)/Γ((k − n + 1)/2 + λ)`. -/
private def bgRatio (n : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  Gamma (((k : ℝ) + n + 1) / 2) / Gamma (((k : ℝ) - n + 1) / 2 + lam)

private theorem bgRatio_pos {n : ℕ} {lam : ℝ} (hn : (n : ℝ) ≤ 2 * lam) (k : ℕ) :
    0 < bgRatio n lam k := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  exact div_pos (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos (by linarith))

private theorem bgRatio_add_two {n : ℕ} {lam : ℝ} (hn : (n : ℝ) ≤ 2 * lam) (k : ℕ) :
    bgRatio n lam (k + 2) =
      bgRatio n lam k * ((((k : ℝ) + n + 1) / 2) / (((k : ℝ) - n + 1) / 2 + lam)) := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have ha : ((k : ℝ) + n + 1) / 2 ≠ 0 := by positivity
  have hd : 0 < ((k : ℝ) - n + 1) / 2 + lam := by linarith
  unfold bgRatio
  rw [show (((k + 2 : ℕ) : ℝ) + n + 1) / 2 = ((k : ℝ) + n + 1) / 2 + 1 by push_cast; ring,
    show (((k + 2 : ℕ) : ℝ) - n + 1) / 2 + lam = (((k : ℝ) - n + 1) / 2 + lam) + 1 by
      push_cast; ring, Real.Gamma_add_one ha, Real.Gamma_add_one hd.ne']
  have := Gamma_pos_of_pos hd
  field_simp

private theorem bgRatio_le {n : ℕ} {lam : ℝ} (hn : (n : ℝ) ≤ 2 * lam) (k : ℕ) :
    bgRatio n lam k ≤ max (bgRatio n lam 0) (bgRatio n lam 1) * (2 * n + 1) ^ k := by
  set M := max (bgRatio n lam 0) (bgRatio n lam 1)
  have hM0 : 0 ≤ M := (bgRatio_pos hn 0).le.trans (le_max_left _ _)
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hc : (1 : ℝ) ≤ 2 * n + 1 := by linarith
  have step : ∀ k, bgRatio n lam (k + 2) ≤ (2 * n + 1) * bgRatio n lam k := by
    intro k
    rw [bgRatio_add_two hn k, mul_comm]
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have hd : 1 / 2 ≤ ((k : ℝ) - n + 1) / 2 + lam := by linarith
    refine mul_le_mul_of_nonneg_right ?_ (bgRatio_pos hn k).le
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hd hn0]
  have two : ∀ k, bgRatio n lam k ≤ M * (2 * n + 1) ^ k ∧
      bgRatio n lam (k + 1) ≤ M * (2 * n + 1) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [pow_zero, mul_one]; exact le_max_left _ _, ?_⟩
      simp only [zero_add, pow_one]
      exact (le_max_right _ _).trans (le_mul_of_one_le_right hM0 hc)
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      calc bgRatio n lam (k + 1 + 1) = bgRatio n lam (k + 2) := rfl
        _ ≤ (2 * n + 1) * bgRatio n lam k := step k
        _ ≤ (2 * n + 1) * (M * (2 * n + 1) ^ k) := by gcongr; exact ih.1
        _ ≤ ((2 * n + 1) * (M * (2 * n + 1) ^ k)) * (2 * n + 1) :=
          le_mul_of_one_le_right (by positivity) hc
        _ = M * (2 * n + 1) ^ (k + 1 + 1) := by ring
  exact (two k).1

/-! ## The normalized Gegenbauer polynomials and the terms -/

/-- `Γ(λ + 1)(C_k^{λ+1} − C_{k−2}^{λ+1})`, which is `Γ(λ)(k + λ) C_k^λ` for `λ > 0` and Chebyshev's
`2T_k` (`k ≥ 1`), `1` (`k = 0`) for `λ = 0`. -/
private def bgNorm (lam : ℝ) (k : ℕ) (w : ℝ) : ℝ :=
  Gamma (lam + 1) * ((gegenbauerPolynomial (lam + 1) k).eval w -
    if 2 ≤ k then (gegenbauerPolynomial (lam + 1) (k - 2)).eval w else 0)

private theorem bgNorm_eq {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (w : ℝ) :
    bgNorm lam k w = Gamma lam * ((k : ℝ) + lam) * (gegenbauerPolynomial lam k).eval w := by
  have h := add_mul_gegenbauerPolynomial_eval lam w k
  rw [bgNorm, Real.Gamma_add_one hlam.ne']
  linear_combination (-Gamma lam) * h

/-- The terms `[k ≡ n] √(2/π) 2ⁿ R_{n,λ}(k) z^{−λ} J_{k+λ}(z) N_k^λ(w)`. -/
private def bgQ (n : ℕ) (lam w z : ℝ) (k : ℕ) : ℝ :=
  if Even (k + n) then √(2 / π) * 2 ^ n * bgRatio n lam k *
    (z ^ (-lam) * besselJ (k + lam) z * bgNorm lam k w) else 0

/-- The coefficient `A_k = [k ≡ n] √(2/π) 2ⁿ R_{n,λ}(k) Γ(λ)`. -/
private def bgA (n : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  if Even (k + n) then √(2 / π) * 2 ^ n * bgRatio n lam k * Gamma lam else 0

private theorem bgQ_eq {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (w z : ℝ) (k : ℕ) :
    bgQ n lam w z k = bgA n lam k * (((k : ℝ) + lam) *
      (z ^ (-lam) * besselJ (k + lam) z * (gegenbauerPolynomial lam k).eval w)) := by
  unfold bgQ bgA
  split_ifs
  · rw [bgNorm_eq hlam]; ring
  · ring

private theorem abs_bgA_le {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (hn : (n : ℝ) ≤ 2 * lam) (k : ℕ) :
    |bgA n lam k| ≤ (√(2 / π) * 2 ^ n * max (bgRatio n lam 0) (bgRatio n lam 1) * Gamma lam) *
      (2 * n + 1) ^ k := by
  have hG := Gamma_pos_of_pos hlam
  unfold bgA
  split_ifs
  · rw [abs_of_nonneg (by have := bgRatio_pos hn k; positivity)]
    have := bgRatio_le hn k
    calc √(2 / π) * 2 ^ n * bgRatio n lam k * Gamma lam
        ≤ √(2 / π) * 2 ^ n * (max (bgRatio n lam 0) (bgRatio n lam 1) * (2 * n + 1) ^ k) *
          Gamma lam := by gcongr
      _ = _ := by ring
  · rw [abs_zero]
    have := (bgRatio_pos hn 0).le.trans (le_max_left (bgRatio n lam 0) (bgRatio n lam 1))
    positivity

private theorem natCast_add_one_le_two_pow (k : ℕ) : (k : ℝ) + 1 ≤ 2 ^ k := by
  have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  exact_mod_cast this

private theorem summable_of_abs_le {f : ℕ → ℝ} {μ z K R : ℝ} (hμ : 0 ≤ μ) (hz : 0 < z)
    (hR : 0 ≤ R) (hf : ∀ k, |f k| ≤ K * R ^ k * |besselJ (k + μ) z|) : Summable f :=
  Summable.of_norm_bounded (summable_mul_pow_mul_abs_besselJ hμ hz K hR)
    fun k => by rw [Real.norm_eq_abs]; exact hf k

/-- The terms are dominated on `[−1, 1]` by a summable sequence. -/
private theorem abs_bgQ_le {n : ℕ} {lam z v : ℝ} (hlam : 0 < lam) (hn : (n : ℝ) ≤ 2 * lam)
    (hz : 0 < z) (hv : v ∈ Icc (-1 : ℝ) 1) (k : ℕ) :
    |bgQ n lam v z k| ≤ (√(2 / π) * 2 ^ n * max (bgRatio n lam 0) (bgRatio n lam 1) *
      Gamma lam * (1 + lam) * z ^ (-lam)) * ((2 * n + 1) * 2 * (3 + 4 * |lam|)) ^ k *
        |besselJ (k + lam) z| := by
  rw [bgQ_eq hlam, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos hz _),
    abs_of_pos (by positivity : (0 : ℝ) < k + lam)]
  have hA := abs_bgA_le hlam hn k
  have hC := abs_gegenbauerPolynomial_eval_le_pow lam (abs_le.2 hv) k
  have hk : (k : ℝ) + lam ≤ (1 + lam) * 2 ^ k := by
    have := natCast_add_one_le_two_pow k
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hA0 := (abs_nonneg _).trans hA
  calc |bgA n lam k| * (((k : ℝ) + lam) * (z ^ (-lam) * |besselJ (k + lam) z| *
        |(gegenbauerPolynomial lam k).eval v|))
      ≤ ((√(2 / π) * 2 ^ n * max (bgRatio n lam 0) (bgRatio n lam 1) * Gamma lam) *
          (2 * n + 1) ^ k) * (((1 + lam) * 2 ^ k) * (z ^ (-lam) * |besselJ (k + lam) z| *
            (3 + 4 * |lam|) ^ k)) := by gcongr
    _ = _ := by rw [mul_pow, mul_pow]; ring

/-! ## The recurrence `(k + λ) w C_k^λ` -/

private theorem add_mul_mul_gegenbauer (lam w : ℝ) (k : ℕ) :
    ((k : ℝ) + lam) * (w * (gegenbauerPolynomial lam k).eval w) =
      (((k : ℝ) + 1) * (gegenbauerPolynomial lam (k + 1)).eval w +
        if k = 0 then 0 else ((k : ℝ) + 2 * lam - 1) *
          (gegenbauerPolynomial lam (k - 1)).eval w) / 2 := by
  rcases k with _ | k
  · simp; ring
  · have h := congrArg (eval w) (gegenbauerPolynomial_recurrence lam k)
    simp only [eval_mul, eval_sub, eval_C, eval_X] at h
    rw [ite_eq_right (by omega), show k + 1 - 1 = k by omega, show k + 1 + 1 = k + 2 by ring]
    push_cast
    linarith

/-! ## The step `n → n + 1` -/

/-- The coefficient `B_k = n [k ≡ n − 1] √(2/π) 2^{n−1} R_{n−1,λ−1}(k) Γ(λ)` of the level
`λ − 1`. -/
private def bgB (n : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  (n : ℝ) * (if Even (k + (n - 1)) then
    √(2 / π) * 2 ^ (n - 1) * bgRatio (n - 1) (lam - 1) k * Gamma lam else 0)

private theorem natCast_mul_bgQ_pred {n : ℕ} {lam z : ℝ} (hz : 0 < z) (w : ℝ) (k : ℕ) :
    (n : ℝ) * bgQ (n - 1) (lam - 1) w z k = bgB n lam k *
      (z * z ^ (-lam) * besselJ (k + (lam - 1)) z * ((gegenbauerPolynomial lam k).eval w -
        if 2 ≤ k then (gegenbauerPolynomial lam (k - 2)).eval w else 0)) := by
  unfold bgQ bgB bgNorm
  rw [show lam - 1 + 1 = lam by ring, show -(lam - 1) = 1 + -lam by ring, rpow_add hz, rpow_one]
  split_ifs <;> ring

private theorem abs_bgB_le {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (hn1 : 1 ≤ n)
    (hn : (n : ℝ) + 1 ≤ 2 * lam) (k : ℕ) :
    |bgB n lam k| ≤ ((n : ℝ) * √(2 / π) * 2 ^ (n - 1) *
      max (bgRatio (n - 1) (lam - 1) 0) (bgRatio (n - 1) (lam - 1) 1) * Gamma lam) *
        (2 * ((n - 1 : ℕ) : ℝ) + 1) ^ k := by
  have hn' : ((n - 1 : ℕ) : ℝ) ≤ 2 * (lam - 1) := by rw [Nat.cast_sub hn1]; push_cast; linarith
  have hG := Gamma_pos_of_pos hlam
  have hM := (bgRatio_pos hn' 0).le.trans
    (le_max_left (bgRatio (n - 1) (lam - 1) 0) (bgRatio (n - 1) (lam - 1) 1))
  unfold bgB
  split_ifs
  · rw [abs_mul, abs_of_nonneg (n.cast_nonneg), abs_of_nonneg (by
      have := bgRatio_pos hn' k; positivity)]
    have := bgRatio_le hn' k
    calc (n : ℝ) * (√(2 / π) * 2 ^ (n - 1) * bgRatio (n - 1) (lam - 1) k * Gamma lam)
        ≤ (n : ℝ) * (√(2 / π) * 2 ^ (n - 1) * (max (bgRatio (n - 1) (lam - 1) 0)
          (bgRatio (n - 1) (lam - 1) 1) * (2 * ((n - 1 : ℕ) : ℝ) + 1) ^ k) * Gamma lam) := by
          gcongr
      _ = _ := by ring
  · rw [mul_zero, abs_zero]; positivity

private theorem natCast_mul_two_pow_pred (n : ℕ) : (n : ℝ) * 2 ^ (n - 1) = n * 2 ^ n / 2 := by
  rcases n with _ | n
  · simp
  · rw [show n + 1 - 1 = n by omega, pow_succ]; ring

private theorem even_iff_mod (a : ℕ) : Even a ↔ a % 2 = 0 := Nat.even_iff

private theorem bgRatio_pred_eq {n : ℕ} {lam : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    bgRatio n lam (k - 1) = Gamma (((k : ℝ) + n) / 2) / Gamma (((k : ℝ) - n) / 2 + lam) := by
  unfold bgRatio
  rw [Nat.cast_sub hk]
  congr 2 <;> push_cast <;> ring

private theorem bgRatio_pred_lam_eq {n : ℕ} {lam : ℝ} (hn : 1 ≤ n) (k : ℕ) :
    bgRatio (n - 1) (lam - 1) k =
      Gamma (((k : ℝ) + n) / 2) / Gamma (((k : ℝ) - n) / 2 + lam) := by
  unfold bgRatio
  rw [Nat.cast_sub hn]
  congr 2 <;> push_cast <;> ring

private theorem bgRatio_succ_eq (n : ℕ) (lam : ℝ) (k : ℕ) :
    bgRatio (n + 1) lam k =
      Gamma (((k : ℝ) + n) / 2 + 1) / Gamma (((k : ℝ) - n) / 2 + lam) := by
  unfold bgRatio
  congr 2 <;> push_cast <;> ring

private theorem bgRatio_succ_k_eq (n : ℕ) (lam : ℝ) (k : ℕ) :
    bgRatio n lam (k + 1) =
      Gamma (((k : ℝ) + n) / 2 + 1) / Gamma ((((k : ℝ) - n) / 2 + lam) + 1) := by
  unfold bgRatio
  congr 2 <;> push_cast <;> ring

private theorem bgRatio_pred_lam_add_two_eq {n : ℕ} {lam : ℝ} (hn : 1 ≤ n) (k : ℕ) :
    bgRatio (n - 1) (lam - 1) (k + 2) =
      Gamma (((k : ℝ) + n) / 2 + 1) / Gamma ((((k : ℝ) - n) / 2 + lam) + 1) := by
  unfold bgRatio
  rw [Nat.cast_sub hn]
  congr 2 <;> push_cast <;> ring

private theorem bgA_of_even {n : ℕ} {lam : ℝ} {k : ℕ} (h : Even (k + n)) :
    bgA n lam k = √(2 / π) * 2 ^ n * bgRatio n lam k * Gamma lam := by
  unfold bgA; exact ite_eq_left h

private theorem bgA_of_not_even {n : ℕ} {lam : ℝ} {k : ℕ} (h : ¬Even (k + n)) :
    bgA n lam k = 0 := by
  unfold bgA; exact ite_eq_right h

private theorem bgB_of_even {n : ℕ} {lam : ℝ} {k : ℕ} (h : Even (k + (n - 1))) :
    bgB n lam k = n * (√(2 / π) * 2 ^ (n - 1) * bgRatio (n - 1) (lam - 1) k * Gamma lam) := by
  unfold bgB; rw [ite_eq_left h]

private theorem bgB_of_not_even {n : ℕ} {lam : ℝ} {k : ℕ} (h : n = 0 ∨ ¬Even (k + (n - 1))) :
    bgB n lam k = 0 := by
  unfold bgB
  rcases h with rfl | h
  · simp
  · rw [ite_eq_right h, mul_zero]

/-- **(I1)**: `[k ≥ 1] k A_{k−1}/2 + B_k = A^{n+1}_k/2`. -/
private theorem coeff_one {n : ℕ} {lam : ℝ} (hn : (n : ℝ) + 1 ≤ 2 * lam)
    (k : ℕ) :
    (if k = 0 then 0 else bgA n lam (k - 1) * k / 2) + bgB n lam k = bgA (n + 1) lam k / 2 := by
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  by_cases hP : Even (k + n)
  · rw [bgA_of_not_even (show ¬Even (k + (n + 1)) by rw [even_iff_mod] at hP ⊢; omega),
      bgB_of_not_even (show n = 0 ∨ ¬Even (k + (n - 1)) by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact Or.inl h
        · right; rw [even_iff_mod] at hP ⊢; omega)]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp
    · rw [ite_eq_right (show ¬k = 0 by omega),
        bgA_of_not_even (show ¬Even (k - 1 + n) by rw [even_iff_mod] at hP ⊢; omega)]
      simp
  · rw [bgA_of_even (show Even (k + (n + 1)) by rw [even_iff_mod] at hP ⊢; omega),
      bgRatio_succ_eq]
    have hkn1 : 1 ≤ k + n := by
      by_contra h
      exact hP (by rw [even_iff_mod]; omega)
    have hkn : 0 < ((k : ℝ) + n) / 2 := by
      have : (1 : ℝ) ≤ k + n := by exact_mod_cast hkn1
      linarith
    rw [Real.Gamma_add_one hkn.ne']
    have hd : 0 < Gamma (((k : ℝ) - n) / 2 + lam) := Gamma_pos_of_pos (by linarith)
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [bgB_of_not_even (Or.inl rfl)]
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · exact absurd hP (by simp)
      · rw [ite_eq_right (show ¬k = 0 by omega),
          bgA_of_even (show Even (k - 1 + 0) by rw [even_iff_mod] at hP ⊢; omega),
          bgRatio_pred_eq hk1]
        ring
    · rw [bgB_of_even (show Even (k + (n - 1)) by rw [even_iff_mod] at hP ⊢; omega),
        bgRatio_pred_lam_eq hn1]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · rw [ite_eq_left rfl]
        ring
      · rw [ite_eq_right (show ¬k = 0 by omega),
          bgA_of_even (show Even (k - 1 + (m + 1)) by rw [even_iff_mod] at hP ⊢; omega),
          bgRatio_pred_eq hk1]
        ring

/-- **(I2)**: `(k + 2λ) A_{k+1}/2 − B_{k+2} = A^{n+1}_k/2`. -/
private theorem coeff_two {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (hn : (n : ℝ) + 1 ≤ 2 * lam)
    (k : ℕ) :
    bgA n lam (k + 1) * ((k : ℝ) + 2 * lam) / 2 - bgB n lam (k + 2) = bgA (n + 1) lam k / 2 := by
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  by_cases hP : Even (k + n)
  · rw [bgA_of_not_even (show ¬Even (k + 1 + n) by rw [even_iff_mod] at hP ⊢; omega),
      bgA_of_not_even (show ¬Even (k + (n + 1)) by rw [even_iff_mod] at hP ⊢; omega),
      bgB_of_not_even (show n = 0 ∨ ¬Even (k + 2 + (n - 1)) by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact Or.inl h
        · right; rw [even_iff_mod] at hP ⊢; omega)]
    simp
  · rw [bgA_of_even (show Even (k + 1 + n) by rw [even_iff_mod] at hP ⊢; omega),
      bgA_of_even (show Even (k + (n + 1)) by rw [even_iff_mod] at hP ⊢; omega),
      bgRatio_succ_eq, bgRatio_succ_k_eq]
    have he : 0 < ((k : ℝ) - n) / 2 + lam := by linarith
    have hB : bgB n lam (k + 2) = n * 2 ^ (n - 1) * (√(2 / π) *
        (Gamma (((k : ℝ) + n) / 2 + 1) / Gamma ((((k : ℝ) - n) / 2 + lam) + 1)) * Gamma lam) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · rw [bgB_of_not_even (Or.inl rfl)]; simp
      · rw [bgB_of_even (show Even (k + 2 + (n - 1)) by rw [even_iff_mod] at hP ⊢; omega),
          bgRatio_pred_lam_add_two_eq hn1]
        ring
    rw [hB, natCast_mul_two_pow_pred, Real.Gamma_add_one he.ne']
    have hkE : (k : ℝ) + 2 * lam = 2 * (((k : ℝ) - n) / 2 + lam) + n := by ring
    rw [hkE]
    generalize ((k : ℝ) - n) / 2 + lam = E at he ⊢
    have hD := Gamma_pos_of_pos he
    generalize Gamma E = D at hD ⊢
    generalize Gamma (((k : ℝ) + n) / 2 + 1) = P
    rw [pow_succ]
    field_simp
    ring

/-- **The step `n → n + 1`**. -/
private theorem hasSum_bgQ_succ {n : ℕ} {lam z w S T : ℝ} (hlam : 0 < lam)
    (hn : (n : ℝ) + 1 ≤ 2 * lam) (hz : 0 < z) (hw : w ∈ Icc (-1 : ℝ) 1)
    (hS : HasSum (bgQ n lam w z) S)
    (hT : HasSum (fun k => (n : ℝ) * bgQ (n - 1) (lam - 1) w z k) T) :
    HasSum (bgQ (n + 1) lam w z) (z * w * S + T) := by
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  set C : ℕ → ℝ := fun k => (gegenbauerPolynomial lam k).eval w with hCdef
  set B := 3 + 4 * |lam| with hB
  have hB1 : 1 ≤ B := by have := abs_nonneg lam; linarith
  have hCb : ∀ k, |C k| ≤ B ^ k := fun k =>
    abs_gegenbauerPolynomial_eval_le_pow lam (abs_le.2 hw) k
  have hZ : 0 < z ^ (-lam) := rpow_pos_of_pos hz _
  set up : ℕ → ℝ := fun k => bgA n lam k / 2 * ((k : ℝ) + 1) *
    (z * z ^ (-lam) * besselJ (k + lam) z) * C (k + 1) with hup
  set dn : ℕ → ℝ := fun k => bgA n lam k / 2 *
    (if k = 0 then 0 else ((k : ℝ) + 2 * lam - 1) * C (k - 1)) *
      (z * z ^ (-lam) * besselJ (k + lam) z) with hdn
  set a : ℕ → ℝ := fun k => bgB n lam k * (z * z ^ (-lam) * besselJ (k + (lam - 1)) z) * C k
    with ha
  set b : ℕ → ℝ := fun k => bgB n lam k * (z * z ^ (-lam) * besselJ (k + (lam - 1)) z) *
    (if 2 ≤ k then C (k - 2) else 0) with hb
  have hupdn : ∀ k, up k + dn k = z * w * bgQ n lam w z k := by
    intro k
    rw [bgQ_eq hlam]
    have := add_mul_mul_gegenbauer lam w k
    simp only [up, dn, C]
    linear_combination (-(bgA n lam k * z * z ^ (-lam) * besselJ (k + lam) z)) * this
  have hab : ∀ k, a k - b k = (n : ℝ) * bgQ (n - 1) (lam - 1) w z k := by
    intro k
    rw [natCast_mul_bgQ_pred hz]
    simp only [a, b, C]
    ring
  -- summability
  have hn2 : (n : ℝ) ≤ 2 * lam := by linarith
  have hAb := abs_bgA_le hlam hn2
  set cA := √(2 / π) * 2 ^ n * max (bgRatio n lam 0) (bgRatio n lam 1) * Gamma lam
  have hcA : 0 ≤ cA := (abs_nonneg _).trans ((hAb 0).trans (by simp))
  have hpow : ∀ k : ℕ, (k : ℝ) + 1 ≤ 2 ^ k := natCast_add_one_le_two_pow
  have hupS : Summable up := by
    refine summable_of_abs_le hlam.le hz (K := cA / 2 * z * z ^ (-lam) * B)
      (R := (2 * n + 1) * 2 * B) (by positivity) fun k => ?_
    simp only [up, abs_mul, abs_div, abs_two, abs_of_pos hz, abs_of_pos hZ,
      abs_of_pos (by positivity : (0 : ℝ) < k + 1)]
    have h1 := hAb k
    have h2 := hCb (k + 1)
    have h3 := hpow k
    calc |bgA n lam k| / 2 * ((k : ℝ) + 1) * (z * z ^ (-lam) * |besselJ (k + lam) z|) *
          |C (k + 1)|
        ≤ (cA * (2 * n + 1) ^ k) / 2 * 2 ^ k * (z * z ^ (-lam) * |besselJ (k + lam) z|) *
          B ^ (k + 1) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, pow_succ]; ring
  have hdnS : Summable dn := by
    refine summable_of_abs_le hlam.le hz (K := cA / 2 * (1 + 2 * lam) * z * z ^ (-lam))
      (R := (2 * n + 1) * 2 * B) (by positivity) fun k => ?_
    have h1 := hAb k
    have hite : |(if k = 0 then 0 else ((k : ℝ) + 2 * lam - 1) * C (k - 1))| ≤
        (1 + 2 * lam) * 2 ^ k * B ^ k := by
      split_ifs with hk
      · rw [abs_zero]; positivity
      · rw [abs_mul]
        have h3 := hpow k
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk
        have hc1 : |C (k - 1)| ≤ B ^ k := (hCb (k - 1)).trans
          (pow_le_pow_right₀ hB1 (by omega))
        have : |(k : ℝ) + 2 * lam - 1| ≤ (1 + 2 * lam) * 2 ^ k := by
          rw [abs_of_nonneg (by linarith)]
          have h1' : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          nlinarith
        calc |(k : ℝ) + 2 * lam - 1| * |C (k - 1)| ≤ ((1 + 2 * lam) * 2 ^ k) * B ^ k := by
              gcongr
          _ = _ := by ring
    simp only [dn, abs_mul, abs_div, abs_two, abs_of_pos hz, abs_of_pos hZ]
    calc |bgA n lam k| / 2 * |(if k = 0 then 0 else ((k : ℝ) + 2 * lam - 1) * C (k - 1))| *
          (z * z ^ (-lam) * |besselJ (k + lam) z|)
        ≤ (cA * (2 * n + 1) ^ k) / 2 * ((1 + 2 * lam) * 2 ^ k * B ^ k) *
          (z * z ^ (-lam) * |besselJ (k + lam) z|) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow]; ring
  have habS : Summable a ∧ Summable b := by
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · have h0 : ∀ k, bgB 0 lam k = 0 := fun k => by simp [bgB]
      simp only [a, b, h0, zero_mul]
      exact ⟨summable_zero, summable_zero⟩
    · have hlam1 : 0 ≤ lam - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      have hBb := abs_bgB_le hlam hn1 hn
      set cB := (n : ℝ) * √(2 / π) * 2 ^ (n - 1) *
        max (bgRatio (n - 1) (lam - 1) 0) (bgRatio (n - 1) (lam - 1) 1) * Gamma lam
      have hcB : 0 ≤ cB := (abs_nonneg _).trans ((hBb 0).trans (by simp))
      constructor
      · refine summable_of_abs_le hlam1 hz (K := cB * z * z ^ (-lam))
          (R := (2 * ((n - 1 : ℕ) : ℝ) + 1) * B) (by positivity) fun k => ?_
        simp only [a, abs_mul, abs_of_pos hz, abs_of_pos hZ]
        calc |bgB n lam k| * (z * z ^ (-lam) * |besselJ (k + (lam - 1)) z|) * |C k|
            ≤ (cB * (2 * ((n - 1 : ℕ) : ℝ) + 1) ^ k) *
              (z * z ^ (-lam) * |besselJ (k + (lam - 1)) z|) * B ^ k := by
              gcongr
              · exact hBb k
              · exact hCb k
          _ = _ := by rw [mul_pow]; ring
      · refine summable_of_abs_le hlam1 hz (K := cB * z * z ^ (-lam))
          (R := (2 * ((n - 1 : ℕ) : ℝ) + 1) * B) (by positivity) fun k => ?_
        have hite : |(if 2 ≤ k then C (k - 2) else 0)| ≤ B ^ k := by
          split_ifs
          · exact (hCb _).trans (pow_le_pow_right₀ hB1 (by omega))
          · rw [abs_zero]; positivity
        simp only [b, abs_mul, abs_of_pos hz, abs_of_pos hZ]
        calc |bgB n lam k| * (z * z ^ (-lam) * |besselJ (k + (lam - 1)) z|) *
              |(if 2 ≤ k then C (k - 2) else 0)|
            ≤ (cB * (2 * ((n - 1 : ℕ) : ℝ) + 1) ^ k) *
              (z * z ^ (-lam) * |besselJ (k + (lam - 1)) z|) * B ^ k := by
              gcongr
              exact hBb k
          _ = _ := by rw [mul_pow]; ring
  -- the sums
  have hU := hupS.hasSum
  have hD := hdnS.hasSum
  have hA := habS.1.hasSum
  have hBB := habS.2.hasSum
  have hUD : ∑' k, up k + ∑' k, dn k = z * w * S := by
    refine (hU.add hD).unique ?_
    convert hS.mul_left (z * w) using 1
    funext k; exact hupdn k
  have hABT : ∑' k, a k - ∑' k, b k = T := by
    refine (hA.sub hBB).unique ?_
    convert hT using 1
    funext k; exact hab k
  -- the shifts
  have hU' : HasSum (fun k => if k = 0 then 0 else up (k - 1)) (∑' k, up k) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using hU
  have hD' : HasSum (fun k => dn (k + 1)) (∑' k, dn k) := by
    have := (hasSum_nat_add_iff' 1).2 hD
    simpa [dn] using this
  have hB' : HasSum (fun k => b (k + 2)) (∑' k, b k) := by
    have := (hasSum_nat_add_iff' 2).2 hBB
    simpa [b, Finset.sum_range_succ] using this
  have htot := (hU'.add hD').add (hA.sub hB')
  rw [← hUD, ← hABT]
  convert htot using 1
  funext k
  have h1 := coeff_one hn k
  have h2 := coeff_two hlam hn k
  have hJ := besselJ_sub_recurrence (ν := (k : ℝ) + lam) (by positivity) hz
  rw [bgQ_eq hlam]
  simp only [up, dn, a, b, C, ite_eq_right (Nat.succ_ne_zero k), show k + 1 - 1 = k by omega,
    ite_eq_left (show 2 ≤ k + 2 by omega), show k + 2 - 2 = k by omega]
  have e1 : ((k + 1 : ℕ) : ℝ) + lam = (k : ℝ) + lam + 1 := by push_cast; ring
  have e2 : ((k + 2 : ℕ) : ℝ) + (lam - 1) = (k : ℝ) + lam + 1 := by push_cast; ring
  have e3 : (k : ℝ) + (lam - 1) = (k : ℝ) + lam - 1 := by ring
  have e6 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [e1, e2, e3, e6]
  set Z := z ^ (-lam)
  set Ck := (gegenbauerPolynomial lam k).eval w
  set Jm := besselJ ((k : ℝ) + lam - 1) z
  set J0 := besselJ ((k : ℝ) + lam) z
  set Jp := besselJ ((k : ℝ) + lam + 1) z
  have hJ' : z * (Jm + Jp) = 2 * ((k : ℝ) + lam) * J0 := by
    have := hJ; field_simp at this; linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [zero_add] at h1 ⊢
    push_cast at h1 h2 ⊢
    linear_combination (-(z * Z * Ck * Jm)) * h1 + (-(z * Z * Ck * Jp)) * h2 +
      (-(Z * Ck * (bgA (n + 1) lam 0 / 2))) * hJ'
  · rw [ite_eq_right (by omega)] at h1 ⊢
    have e4 : ((k - 1 : ℕ) : ℝ) + lam = (k : ℝ) + lam - 1 := by
      rw [Nat.cast_sub hk1]; push_cast; ring
    have e5 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub hk1]; push_cast; ring
    rw [show k - 1 + 1 = k by omega, e4, e5]
    linear_combination (-(z * Z * Ck * Jm)) * h1 + (-(z * Z * Ck * Jp)) * h2 +
      (-(Z * Ck * (bgA (n + 1) lam k / 2))) * hJ'

/-! ## The case `n = 0` -/

private theorem besselRatioProfile_zero' (ν s q : ℝ) :
    besselRatioProfile 0 ν s q = besselRatio ν q := by
  simp [besselRatioProfile]

private theorem exists_bound_bgQ {n : ℕ} {lam z : ℝ} (hlam : 0 < lam) (hn : (n : ℝ) ≤ 2 * lam)
    (hz : 0 < z) : ∃ M : ℕ → ℝ, Summable M ∧
      ∀ k, ∀ v ∈ Icc (-1 : ℝ) 1, |bgQ n lam v z k| ≤ M k :=
  ⟨_, summable_mul_pow_mul_abs_besselJ hlam.le hz _ (by positivity),
    fun k _ hv => abs_bgQ_le hlam hn hz hv k⟩

private theorem continuous_bgQ (n : ℕ) (lam z : ℝ) (k : ℕ) :
    Continuous fun v => bgQ n lam v z k := by
  unfold bgQ bgNorm
  split_ifs <;> fun_prop

/-- `√π (λ)_q/q! (z/2)^{−λ} 2^{−(λ−1/2)}` is the coefficient of `J_{2q+λ}` times the norm
`h_{2q}`. -/
private theorem base_coeff {lam : ℝ} (hlam : 0 < lam) (q : ℕ) {z : ℝ} (hz : 0 < z) :
    2 ^ (-(lam - 1 / 2)) * (√π * (ascPochhammer ℝ q).eval lam / (q ! : ℝ) * (z / 2) ^ (-lam)) =
      √(2 / π) * bgRatio 0 lam (2 * q) * Gamma lam * (((2 * q : ℕ) : ℝ) + lam) * z ^ (-lam) *
        (2 ^ (1 - 2 * lam) * π * Gamma (((2 * q : ℕ) : ℝ) + 2 * lam) /
          ((((2 * q : ℕ) : ℝ) + lam) * Gamma lam ^ 2 * ((2 * q) ! : ℝ))) := by
  have hR : bgRatio 0 lam (2 * q) = Gamma ((q : ℝ) + 1 / 2) / Gamma ((q : ℝ) + lam + 1 / 2) := by
    unfold bgRatio
    congr 2 <;> push_cast <;> ring
  have hG : 0 < Gamma lam := Gamma_pos_of_pos hlam
  have hP : (ascPochhammer ℝ q).eval lam = Gamma ((q : ℝ) + lam) / Gamma lam := by
    rw [eq_div_iff hG.ne', show (q : ℝ) + lam = lam + q by ring,
      Gamma_add_nat_eq_ascPochhammer_mul hlam q]
  have hD1 := Real.Gamma_mul_Gamma_add_half ((q : ℝ) + lam)
  have hD2 := Real.Gamma_mul_Gamma_add_half ((q : ℝ) + 1 / 2)
  rw [show 1 - 2 * ((q : ℝ) + 1 / 2) = 0 - q - q by ring, rpow_sub two_pos, rpow_sub two_pos,
    rpow_zero, rpow_natCast, show (q : ℝ) + 1 / 2 + 1 / 2 = q + 1 by ring,
    Real.Gamma_nat_eq_factorial, show 2 * ((q : ℝ) + 1 / 2) = ((2 * q : ℕ) : ℝ) + 1 by
      push_cast; ring, Real.Gamma_nat_eq_factorial] at hD2
  rw [show 1 - 2 * ((q : ℝ) + lam) = 1 - q - q - lam - lam by ring, rpow_sub two_pos,
    rpow_sub two_pos, rpow_sub two_pos, rpow_sub two_pos, rpow_one, rpow_natCast,
    show 2 * ((q : ℝ) + lam) = ((2 * q : ℕ) : ℝ) + 2 * lam by push_cast; ring] at hD1
  have hu : 0 < (2 : ℝ) ^ lam := rpow_pos_of_pos two_pos lam
  have e1 : (2 : ℝ) ^ (-(lam - 1 / 2)) = √2 / 2 ^ lam := by
    rw [show -(lam - 1 / 2) = 1 / 2 - lam by ring, rpow_sub two_pos, ← Real.sqrt_eq_rpow]
  have e2 : (z / 2) ^ (-lam) = z ^ (-lam) * 2 ^ lam := by
    rw [div_rpow hz.le two_pos.le, rpow_neg two_pos.le, div_inv_eq_mul]
  have e3 : (2 : ℝ) ^ (1 - 2 * lam) = 2 / (2 ^ lam) ^ 2 := by
    rw [show 1 - 2 * lam = 1 - lam - lam by ring, rpow_sub two_pos, rpow_sub two_pos, rpow_one]
    ring
  have hpi : √π * √π = π := Real.mul_self_sqrt pi_pos.le
  have hsp : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hs2 : √(2 / π) = √2 / √π := Real.sqrt_div' 2 pi_pos.le
  have hG1 : 0 < Gamma ((q : ℝ) + lam) := Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Gamma ((q : ℝ) + lam + 1 / 2) := Gamma_pos_of_pos (by positivity)
  have hG3 : 0 < Gamma ((q : ℝ) + 1 / 2) := Gamma_pos_of_pos (by positivity)
  have hf : (0 : ℝ) < q ! := by positivity
  have hf2 : (0 : ℝ) < (2 * q) ! := by positivity
  have hq2 : (0 : ℝ) < 2 ^ q := by positivity
  have hk : 0 < ((2 * q : ℕ) : ℝ) + lam := by positivity
  -- solve the duplication formulas for `Γ(2q + 2λ)` and `Γ(q + 1/2)`
  have hΓ2 : Gamma (((2 * q : ℕ) : ℝ) + 2 * lam) = Gamma ((q : ℝ) + lam) *
      Gamma ((q : ℝ) + lam + 1 / 2) * ((2 : ℝ) ^ q * 2 ^ q * 2 ^ lam * 2 ^ lam) / (2 * √π) := by
    rw [hD1]; field_simp
  have hΓ1 : Gamma ((q : ℝ) + 1 / 2) = ((2 * q) ! : ℝ) * √π / ((2 : ℝ) ^ q * 2 ^ q * q !) := by
    rw [eq_div_iff (by positivity), show Gamma ((q : ℝ) + 1 / 2) * ((2 : ℝ) ^ q * 2 ^ q * q !) =
      (Gamma ((q : ℝ) + 1 / 2) * q !) * (2 ^ q * 2 ^ q) by ring, hD2]
    field_simp
  rw [hR, hP, e1, e2, e3, hs2, hΓ2, hΓ1]
  generalize hs : √π = s at *
  rw [show π = s * s by rw [← hs, Real.mul_self_sqrt pi_pos.le]]
  field_simp

/-- **The case `n = 0`** at level `λ > 0`, by moment uniqueness. -/
private theorem hasSum_bgQ_zero {lam z w : ℝ} (hlam : 0 < lam) (hz : 0 < z)
    (hw : w ∈ Icc (-1 : ℝ) 1) :
    HasSum (bgQ 0 lam w z) (besselRatio (lam - 1 / 2) (z ^ 2 * (1 - w ^ 2))) := by
  have hn : ((0 : ℕ) : ℝ) ≤ 2 * lam := by simp; linarith
  obtain ⟨M, hMs, hb⟩ := exists_bound_bgQ hlam hn hz
  have hsum : ∀ v ∈ Icc (-1 : ℝ) 1, Summable fun k => bgQ 0 lam v z k := fun v hv =>
    Summable.of_norm_bounded hMs fun k => by rw [Real.norm_eq_abs]; exact hb k v hv
  set Sf : ℝ → ℝ := fun v => ∑' k, bgQ 0 lam v z k with hSf
  have hSc : ContinuousOn Sf (Icc (-1) 1) :=
    continuousOn_tsum (fun k => (continuous_bgQ 0 lam z k).continuousOn) hMs
      fun k v hv => by rw [Real.norm_eq_abs]; exact hb k v hv
  have hBc : Continuous fun v : ℝ => besselRatio (lam - 1 / 2) (z ^ 2 * (1 - v ^ 2)) := by
    unfold besselRatio
    exact continuous_const.mul ((contDiff_normalizedBessel (by linarith)).continuous.comp
      (by fun_prop))
  have hW : IntervalIntegrable (fun v : ℝ => (1 - v ^ 2) ^ (lam - 1 / 2)) volume (-1) 1 :=
    intervalIntegrable_gegenbauerWeight (by linarith)
  have hzero := eq_zero_of_forall_integral_mul_gegenbauer_eq_zero (μ := lam) (by linarith)
    hlam.ne' (hBc.continuousOn.sub hSc) (fun j => ?_) w hw
  · simp only [Pi.sub_apply, sub_eq_zero] at hzero
    rw [hzero]
    exact (hsum w hw).hasSum
  -- the moments
  set G : ℝ → ℝ := fun v => (gegenbauerPolynomial lam j).eval v * (1 - v ^ 2) ^ (lam - 1 / 2)
    with hGdef
  have hG : IntervalIntegrable G volume (-1) 1 :=
    hW.continuousOn_mul (Polynomial.continuous _).continuousOn
  have hi1 : IntervalIntegrable (fun v => besselRatio (lam - 1 / 2) (z ^ 2 * (1 - v ^ 2)) * G v)
      volume (-1) 1 := hG.continuousOn_mul hBc.continuousOn
  have hi2 : IntervalIntegrable (fun v => Sf v * G v) volume (-1) 1 :=
    hG.continuousOn_mul (by rw [uIcc_of_le (by norm_num)]; exact hSc)
  have e : ∀ v, (besselRatio (lam - 1 / 2) (z ^ 2 * (1 - v ^ 2)) - Sf v) *
      (gegenbauerPolynomial lam j).eval v * (1 - v ^ 2) ^ (lam - 1 / 2) =
      besselRatio (lam - 1 / 2) (z ^ 2 * (1 - v ^ 2)) * G v - Sf v * G v := fun v => by
    simp only [hGdef]; ring
  simp only [Pi.sub_apply]
  simp_rw [e]
  rw [intervalIntegral.integral_sub hi1 hi2, sub_eq_zero]
  -- the series side
  have hR := hasSum_integral_mul_of_norm_le (f := fun k v => bgQ 0 lam v z k) (S := Sf)
    (fun k => (continuous_bgQ 0 lam z k).continuousOn) hb hMs (fun v hv => (hsum v hv).hasSum) hG
  have hterm : ∀ k, ∫ v in (-1 : ℝ)..1, bgQ 0 lam v z k * G v =
      if k = j then bgA 0 lam j * (((j : ℝ) + lam) * (z ^ (-lam) * besselJ (j + lam) z)) *
        (2 ^ (1 - 2 * lam) * π * Gamma (j + 2 * lam) /
          ((j + lam) * Gamma lam ^ 2 * (j ! : ℝ))) else 0 := by
    intro k
    have e2 : ∀ v, bgQ 0 lam v z k * G v = bgA 0 lam k * (((k : ℝ) + lam) *
        (z ^ (-lam) * besselJ (k + lam) z)) * ((1 - v ^ 2) ^ (lam - 1 / 2) *
          ((gegenbauerPolynomial lam k).eval v * (gegenbauerPolynomial lam j).eval v)) :=
      fun v => by rw [bgQ_eq hlam]; simp only [hGdef]; ring
    simp_rw [e2]
    rw [intervalIntegral.integral_const_mul]
    split_ifs with hkj
    · subst hkj
      rw [← integral_gegenbauerPolynomial_sq (by linarith) hlam.ne' k]
      congr 1
      refine intervalIntegral.integral_congr fun v _ => ?_
      ring
    · rw [integral_gegenbauerPolynomial_mul_gegenbauerPolynomial (by linarith) hkj, mul_zero]
  simp_rw [hterm] at hR
  rw [← (hasSum_ite_eq j _).unique hR]
  -- the Bessel side
  rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
  · have hlib := integral_besselProfile_mul_gegenbauer (ν := lam - 1 / 2) (by linarith) hz q
    rw [show lam - 1 / 2 + 1 / 2 = lam by ring] at hlib
    have hG0 : 0 < Gamma (lam - 1 / 2 + 1) := Gamma_pos_of_pos (by linarith)
    have e3 : ∀ v, besselRatio (lam - 1 / 2) (z ^ 2 * (1 - v ^ 2)) * G v =
        (2 ^ (-(lam - 1 / 2)) / Gamma (lam - 1 / 2 + 1)) *
          (besselProfile (lam - 1 / 2) (z ^ 2 * (1 - v ^ 2)) * ((1 - v ^ 2) ^ (lam - 1 / 2) *
            (gegenbauerPolynomial lam (2 * q)).eval v)) := fun v => by
      simp only [hGdef, besselRatio, besselProfile]
      have hg := hG0.ne'
      generalize Gamma (lam - 1 / 2 + 1) = g at hg ⊢
      field_simp
    have hJ : besselJ (lam + 2 * q) z = besselJ (((2 * q : ℕ) : ℝ) + lam) z := by
      congr 1; push_cast; ring
    have hL : ∫ v in (-1 : ℝ)..1, besselRatio (lam - 1 / 2) (z ^ 2 * (1 - v ^ 2)) * G v =
        2 ^ (-(lam - 1 / 2)) * (√π * (ascPochhammer ℝ q).eval lam / (q ! : ℝ) *
          (z / 2) ^ (-lam)) * besselJ (((2 * q : ℕ) : ℝ) + lam) z := by
      simp_rw [e3]
      rw [intervalIntegral.integral_const_mul, hlib, hJ]
      have hg := hG0.ne'
      generalize Gamma (lam - 1 / 2 + 1) = g at hg ⊢
      field_simp
    rw [hL, base_coeff hlam q hz, bgA_of_even (show Even (2 * q + 0) from ⟨q, by ring⟩)]
    ring
  · rw [bgA_of_not_even (show ¬Even (2 * q + 1 + 0) from by
      rw [even_iff_mod]; omega), zero_mul, zero_mul]
    -- odd moments vanish
    set g : ℝ → ℝ := fun v => besselRatio (lam - 1 / 2) (z ^ 2 * (1 - v ^ 2)) * G v with hgdef
    have hodd : ∀ v, g (-v) = -g v := fun v => by
      simp only [hgdef, hGdef, neg_sq, gegenbauerPolynomial_eval_neg,
        (show Odd (2 * q + 1) from ⟨q, rfl⟩).neg_one_pow]
      ring
    have h := intervalIntegral.integral_comp_neg (a := -1) (b := 1) g
    simp only [neg_neg, hodd, intervalIntegral.integral_neg] at h
    change ∫ v in (-1 : ℝ)..1, g v = 0
    linarith

private theorem hasSum_bgQ_zero_zero {z w : ℝ} (hz : 0 < z) (hw : w ∈ Icc (-1 : ℝ) 1) :
    HasSum (bgQ 0 0 w z) (besselRatio (-1 / 2) (z ^ 2 * (1 - w ^ 2))) := by
  refine (hasSum_besselRatio_neg_half hz hw).congr_fun fun k => ?_
  unfold bgQ bgNorm bgRatio
  have hG : Gamma (((k : ℝ) + 1) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  simp only [Nat.cast_zero, add_zero, sub_zero, neg_zero, rpow_zero, pow_zero, zero_add,
    Real.Gamma_one, one_mul, mul_one]
  split_ifs <;> first | rfl | (rw [div_self hG]; ring)

/-! ## The expansion -/

private theorem hasSum_bgQ (n : ℕ) : ∀ {lam z w : ℝ}, 0 < lam → (n : ℝ) ≤ 2 * lam → 0 < z →
    w ∈ Icc (-1 : ℝ) 1 →
      HasSum (bgQ n lam w z)
        (besselRatioProfile n (lam - 1 / 2) (z * w) (z ^ 2 * (1 - w ^ 2))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro lam z w hlam hn hz hw
  rcases n with _ | n
  · rw [besselRatioProfile_zero']
    exact hasSum_bgQ_zero hlam hz hw
  · have hn' : (n : ℝ) + 1 ≤ 2 * lam := by push_cast at hn; linarith
    have hS := ih n (by omega) hlam (by linarith) hz hw
    have hT : HasSum (fun k => (n : ℝ) * bgQ (n - 1) (lam - 1) w z k)
        ((n : ℝ) * besselRatioProfile (n - 1) (lam - 1 / 2 - 1) (z * w) (z ^ 2 * (1 - w ^ 2))) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · simp
      · refine HasSum.mul_left _ ?_
        have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        rcases eq_or_lt_of_le (show 1 ≤ lam by linarith) with hl | hl
        · have hn1' : n = 1 := by
            have : (n : ℝ) ≤ 1 := by linarith
            have : n ≤ 1 := by exact_mod_cast this
            omega
          subst hn1' hl
          rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) - 1 / 2 - 1 = -1 / 2 by norm_num,
            besselRatioProfile_zero']
          exact hasSum_bgQ_zero_zero hz hw
        · have := ih (n - 1) (by omega) (lam := lam - 1) (by linarith)
            (by rw [Nat.cast_sub hn1]; push_cast; linarith) hz hw
          rwa [show lam - 1 - 1 / 2 = lam - 1 / 2 - 1 by ring] at this
    have := hasSum_bgQ_succ hlam hn' hz hw hS hT
    rw [besselRatioProfile_succ]
    exact this

/-- **The Gegenbauer–Bessel expansion of `H^n_{λ−1/2}`** [DBDS11, Theorems 4.2, 5.3]: for `λ > 0`,
`n ≤ 2λ`, `z > 0` and `|w| ≤ 1`,
`H^n_{λ−1/2}(zw, z²(1 − w²)) = ∑_j c_{2j+n%2} z^{−λ} J_{2j+n%2+λ}(z) C_{2j+n%2}^λ(w)`,
`c_k = √(2/π) Γ(λ) 2ⁿ (k + λ) Γ((k + n + 1)/2)/Γ((k − n + 1)/2 + λ)`. -/
theorem hasSum_besselRatioProfile {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : (n : ℝ) ≤ 2 * lam)
    {z w : ℝ} (hz : 0 < z) (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => besselGegenbauerCoeff lam n (2 * j + n % 2) *
        besselGegenbauerTerm lam (2 * j + n % 2) w z)
      (besselRatioProfile n (lam - 1 / 2) (z * w) (z ^ 2 * (1 - w ^ 2))) := by
  have h := hasSum_bgQ n hlam hn hz hw
  have hinj : Function.Injective fun j : ℕ => 2 * j + n % 2 := fun a b hab => by
    simp only at hab; omega
  have hz0 : ∀ k ∉ Set.range (fun j : ℕ => 2 * j + n % 2), bgQ n lam w z k = 0 := by
    intro k hk
    unfold bgQ
    refine ite_eq_right fun he => hk ⟨k / 2, ?_⟩
    rw [even_iff_mod] at he
    simp only; omega
  refine ((hinj.hasSum_iff hz0).2 h).congr_fun fun j => ?_
  simp only [Function.comp_apply]
  unfold bgQ
  rw [ite_eq_left (show Even (2 * j + n % 2 + n) by rw [even_iff_mod]; omega), bgNorm_eq hlam]
  unfold besselGegenbauerCoeff besselGegenbauerTerm bgRatio
  ring

/-- **The case `n = 0`**: `J̃_{λ−1/2}(z√(1 − w²)) = ∑_j c_{2j} z^{−λ} J_{2j+λ}(z) C_{2j}^λ(w)`,
`c_k = √(2/π) Γ(λ)(k + λ) Γ((k + 1)/2)/Γ((k + 1)/2 + λ)`, for `λ > 0`. -/
theorem hasSum_besselRatio_gegenbauer {lam : ℝ} (hlam : 0 < lam) {z w : ℝ} (hz : 0 < z)
    (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => besselGegenbauerCoeff lam 0 (2 * j) * besselGegenbauerTerm lam (2 * j) w z)
      (besselRatio (lam - 1 / 2) (z ^ 2 * (1 - w ^ 2))) := by
  have h := hasSum_besselRatioProfile hlam (n := 0) (by simp; linarith) hz hw
  rwa [besselRatioProfile_zero'] at h

end ClassicalAnalysis
