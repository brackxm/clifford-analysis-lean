/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PlaneWaveConstantsEntire

/-!
# The zeros of the plane-wave constants at negative integers

[DSS92, III.4.3, Lemma 4.3.7, p. 346]. Lemma 4.3.7 lists zeros of the constants at `α = −ℓ`:
(i) `S_k(−ℓ) = C_k(−ℓ) = 0` for `k + ℓ` odd; (ii) `S_k(−ℓ) = 0` for `k + ℓ` even, `m` odd and
`ℓ > m + k`; (iii) `C_k(−ℓ) = 0` for `k + ℓ` even, `m` even and `ℓ ≥ m + k`
(`GeneralizedPower/PlaneWaveConstantsEntire.lean`). Its proof reads them off the factors of (4.17)
at `α = −λ`, `λ → ℓ`. Here the converse: for `n ≥ 2` (`n = m`) and `ℓ ≥ 1` these are all the
zeros. In the source's indexing (`C_k = planeWaveConstRe n k`, `S_k = planeWaveConstIm n (k + 1)`):

* `planeWaveConstK_neg_natCast_eq_zero_iff` — `K_j(−ℓ) = 0` iff `ℓ = j + n + 2s` for some
  `s ∈ ℕ`, when `ℓ ≥ 1` or `j = 0`: the factors `π 2^{−j}`, `Γ((n−1)/2)`, `R((j + 1 + ℓ)/2)` of
  `K_j(−ℓ)` do not vanish, `P_j(−ℓ) = (−ℓ − j + 1) ⋯ (−ℓ)` does not for `ℓ ≥ 1`, and
  `R((n + j − ℓ)/2)` vanishes exactly at `ℓ = j + n + 2s`;
* `planeWaveConstIm_neg_natCast_eq_zero_iff` — `S_k(−ℓ) = 0` iff `k + ℓ` is odd, or `n` is odd
  and `ℓ > n + k` (`ℓ ≥ 1`);
* `planeWaveConstRe_neg_natCast_eq_zero_iff` — `C_k(−ℓ) = 0` iff `k + ℓ` is odd, or `n` is even
  and `ℓ ≥ n + k` (`ℓ ≥ 1` or `k = 0`);
* `planeWaveConstK_zero` — `K_j(0) = 0` for `j ≥ 1`, the factor `P_j(0)`: the case `ℓ = 0` is
  excluded since there `S_k(0) = 0` for every `k` and `C_k(0) = 0` for every `k ≥ 1`.

For `k + ℓ` even the trigonometric factor of `C_k(−ℓ)` or `S_k(−ℓ)` is `±1`, so the constant
vanishes iff `K` does. The source states no converse.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real

namespace CliffordAnalysis

variable {n : ℕ}

/-- `P_j(−ℓ) = (−ℓ − j + 1) ⋯ (−ℓ) ≠ 0` when `ℓ ≥ 1` or `j = 0`. -/
theorem planeWavePoch_neg_natCast_ne_zero (j l : ℕ) (hP : 1 ≤ l ∨ j = 0) :
    planeWavePoch j (-(l : ℝ)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.1 hi
  rcases hP with hl | rfl
  · have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    exact ne_of_lt (by linarith)
  · simp at hi

/-- `K_j(0) = 0` for `j ≥ 1`: the factor `P_j(0) = (1 − j) ⋯ 0`. -/
theorem planeWaveConstK_zero (n : ℕ) {j : ℕ} (hj : 1 ≤ j) : planeWaveConstK n j 0 = 0 := by
  have hP : planeWavePoch j 0 = 0 := by
    refine Finset.prod_eq_zero (i := j - 1) (Finset.mem_range.2 (by omega)) ?_
    rw [Nat.cast_sub hj]
    push_cast
    ring
  simp [planeWaveConstK, hP]

/-- **The zeros of `K_j` at negative integers** [DSS92, III.4.3, (4.17), p. 345; Lemma 4.3.7,
p. 346], `n ≥ 2`, `ℓ ≥ 1` or `j = 0`: `K_j(−ℓ) = 0` iff `ℓ = j + n + 2s` for some `s ∈ ℕ`. -/
theorem planeWaveConstK_neg_natCast_eq_zero_iff (hn : 2 ≤ n) (j l : ℕ) (hP : 1 ≤ l ∨ j = 0) :
    planeWaveConstK n j (-(l : ℝ)) = 0 ↔ ∃ s : ℕ, l = j + n + 2 * s := by
  constructor
  · intro h0
    by_contra hs
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hR : Gamma ((-(l : ℝ) + j + n) / 2) ≠ 0 := by
      refine Real.Gamma_ne_zero fun m hm => hs ⟨m, ?_⟩
      have e : (l : ℝ) = j + n + 2 * m := by linarith
      exact_mod_cast e
    have hA : Gamma ((j + 1 - -(l : ℝ)) / 2) ≠ 0 := by
      have hj : (0 : ℝ) ≤ j := j.cast_nonneg
      have hl0 : (0 : ℝ) ≤ l := l.cast_nonneg
      exact (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG : Gamma (((n : ℝ) - 1) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    refine (mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) ?_) hG)
      (mul_ne_zero (inv_ne_zero hA) (inv_ne_zero hR))) h0
    exact planeWavePoch_neg_natCast_ne_zero j l hP
  · rintro ⟨s, hs⟩
    have e : -(l : ℝ) = -((j : ℝ) + n + 2 * s) := by rw [hs]; push_cast; ring
    rw [e]
    exact planeWaveConstK_neg_eq_zero n j s

/-- **The converse of Lemma 4.3.7 (i)–(ii)** [DSS92, III.4.3, Lemma 4.3.7, p. 346], `n ≥ 2`,
`ℓ ≥ 1`: `S_k(−ℓ) = 0` iff `k + ℓ` is odd, or `m` is odd and `ℓ > m + k` (`m = n`). -/
theorem planeWaveConstIm_neg_natCast_eq_zero_iff (hn : 2 ≤ n) (k l : ℕ) (hl : 1 ≤ l) :
    planeWaveConstIm n (k + 1) (-(l : ℝ)) = 0 ↔ Odd (k + l) ∨ (Odd n ∧ n + k < l) := by
  constructor
  · intro h0
    by_contra hc
    push Not at hc
    obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.1 hc.1
    have hK : planeWaveConstK n (k + 1) (-(l : ℝ)) ≠ 0 := by
      rw [Ne, planeWaveConstK_neg_natCast_eq_zero_iff hn (k + 1) l (Or.inl hl)]
      rintro ⟨s, hs⟩
      have hno : Odd n := Nat.odd_iff.2 (by omega)
      have := hc.2 hno
      omega
    have hsin : Real.sin (π * (-(l : ℝ) - ((k + 1 : ℕ) : ℝ)) / 2) ≠ 0 := by
      have e : π * (-(l : ℝ) - ((k + 1 : ℕ) : ℝ)) / 2 = -((a : ℝ) * π) - π / 2 := by
        have h' : (k : ℝ) + l = a + a := by exact_mod_cast ha
        push_cast
        linear_combination (-π / 2) * h'
      rw [e, Real.sin_sub_pi_div_two, Real.cos_neg, Real.cos_nat_mul_pi]
      exact neg_ne_zero.2 (pow_ne_zero _ (by norm_num))
    exact mul_ne_zero hsin hK h0
  · rintro (h | ⟨hno, hlt⟩)
    · exact (planeWaveConst_neg_natCast_of_odd n k l h).1
    · by_cases hkl : Odd (k + l)
      · exact (planeWaveConst_neg_natCast_of_odd n k l hkl).1
      · exact planeWaveConstIm_neg_natCast_of_odd_dim k l (Nat.not_odd_iff_even.1 hkl) hno hlt

/-- **The converse of Lemma 4.3.7 (i), (iii)** [DSS92, III.4.3, Lemma 4.3.7, p. 346], `n ≥ 2`,
`ℓ ≥ 1` or `k = 0`: `C_k(−ℓ) = 0` iff `k + ℓ` is odd, or `m` is even and `ℓ ≥ m + k`
(`m = n`). -/
theorem planeWaveConstRe_neg_natCast_eq_zero_iff (hn : 2 ≤ n) (k l : ℕ) (hl : 1 ≤ l ∨ k = 0) :
    planeWaveConstRe n k (-(l : ℝ)) = 0 ↔ Odd (k + l) ∨ (Even n ∧ n + k ≤ l) := by
  constructor
  · intro h0
    by_contra hc
    push Not at hc
    obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.1 hc.1
    have hK : planeWaveConstK n k (-(l : ℝ)) ≠ 0 := by
      rw [Ne, planeWaveConstK_neg_natCast_eq_zero_iff hn k l hl]
      rintro ⟨s, hs⟩
      have hne : Even n := Nat.even_iff.2 (by omega)
      have := hc.2 hne
      omega
    have hcos : Real.cos (π * (-(l : ℝ) - k) / 2) ≠ 0 := by
      have e : π * (-(l : ℝ) - k) / 2 = -((a : ℝ) * π) := by
        have h' : (k : ℝ) + l = a + a := by exact_mod_cast ha
        linear_combination (-π / 2) * h'
      rw [e, Real.cos_neg, Real.cos_nat_mul_pi]
      exact pow_ne_zero _ (by norm_num)
    exact mul_ne_zero hcos hK h0
  · rintro (h | ⟨hne, hle⟩)
    · exact (planeWaveConst_neg_natCast_of_odd n k l h).2
    · by_cases hkl : Odd (k + l)
      · exact (planeWaveConst_neg_natCast_of_odd n k l hkl).2
      · exact planeWaveConstRe_neg_natCast_of_even_dim k l (Nat.not_odd_iff_even.1 hkl) hne hle

end CliffordAnalysis
