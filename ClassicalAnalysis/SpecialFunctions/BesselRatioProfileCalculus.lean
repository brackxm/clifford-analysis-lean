/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.BesselRatioProfile

/-!
# The calculus of the profiles `H^n_ν`

Clifford-free.  [DBDS11, Propositions 4.1 and 5.2].  The profiles
`H^n_ν(s, q) = ∑_{ℓ ≤ n/2} n!/(2^ℓ ℓ! (n − 2ℓ)!) s^{n−2ℓ} J̃_{ν−ℓ}(√q)` of
`ClassicalAnalysis/SpecialFunctions/BesselRatioProfile.lean` form an Appell sequence in `s`, with
`∂_q J̃_μ(√q) = −J̃_{μ+1}(√q)/2`, so that with `s = zw`, `q = t² = z²(1 − w²)` the operator
`z^{−1}∂_w = ∂_s − 2s∂_q` of the paper raises both indices:

`z^{−1}∂_w H^n_ν = H^{n+1}_{ν+1}`,

the recursion behind the scheme of p. 13 and Proposition 4.1 (`z^{−1}∂_w J̃_α(t) = s J̃_{α+1}(t)`,
`z^{−1}∂_w s^α = α s^{α−1}`, p. 15).

## Main results

* `besselRatioProfile_eq_sum` — the profile over any range `N > n/2`, coefficients
  `C(n, 2ℓ) (2ℓ)!/(2^ℓ ℓ!)`.
* `besselRatioProfile_succ` — `H^{n+1}_ν = s H^n_ν + n H^{n−1}_{ν−1}`.
* `hasDerivAt_besselRatio` — `∂_q J̃_μ(√q) = −J̃_{μ+1}(√q)/2`, `μ > −1`.
* `hasDerivAt_besselRatioProfile_s`, `hasDerivAt_besselRatioProfile_q` — `∂_s H^n_ν = n H^{n−1}_ν`,
  `∂_q H^n_ν = −H^n_{ν+1}/2`.
* `hasDerivAt_besselRatioProfile_w` — **`∂_w H^n_ν(zw, z²(1 − w²)) = z H^{n+1}_{ν+1}`**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Finset
open scoped Nat

namespace ClassicalAnalysis

/-- `(2ℓ)!/(2^ℓ ℓ!) = (2ℓ − 1)‼`. -/
def besselRatioProfileDF (l : ℕ) : ℝ := ((2 * l) ! : ℝ) / (2 ^ l * (l ! : ℝ))

theorem besselRatioProfileDF_succ (l : ℕ) :
    besselRatioProfileDF (l + 1) = (2 * l + 1) * besselRatioProfileDF l := by
  rw [besselRatioProfileDF, besselRatioProfileDF,
    show 2 * (l + 1) = 2 * l + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ l]
  push_cast
  have hl : (l ! : ℝ) ≠ 0 := by positivity
  have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The coefficient `C(n, 2ℓ) (2ℓ)!/(2^ℓ ℓ!)` of `s^{n−2ℓ} J̃_{ν−ℓ}` in `H^n_ν`; it vanishes for
`2ℓ > n`. -/
def besselRatioProfileCoeff (n l : ℕ) : ℝ := (n.choose (2 * l) : ℝ) * besselRatioProfileDF l

theorem besselRatioProfileCoeff_of_le {n l : ℕ} (h : 2 * l ≤ n) :
    besselRatioProfileCoeff n l = (n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ)) := by
  rw [besselRatioProfileCoeff, besselRatioProfileDF, Nat.choose_eq_factorial_div_factorial h,
    Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial h) (by positivity)]
  push_cast
  have h1 : ((2 * l) ! : ℝ) ≠ 0 := by positivity
  have h2 : ((n - 2 * l) ! : ℝ) ≠ 0 := by positivity
  field_simp

theorem besselRatioProfileCoeff_of_lt {n l : ℕ} (h : n < 2 * l) :
    besselRatioProfileCoeff n l = 0 := by
  rw [besselRatioProfileCoeff, Nat.choose_eq_zero_of_lt h]; simp

theorem besselRatioProfileCoeff_zero_right (n : ℕ) : besselRatioProfileCoeff n 0 = 1 := by
  simp [besselRatioProfileCoeff, besselRatioProfileDF]

/-- `a(n + 1, ℓ + 1) = a(n, ℓ + 1) + n a(n − 1, ℓ)`. -/
theorem besselRatioProfileCoeff_succ_succ (n l : ℕ) :
    besselRatioProfileCoeff (n + 1) (l + 1) =
      besselRatioProfileCoeff n (l + 1) + n * besselRatioProfileCoeff (n - 1) l := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [besselRatioProfileCoeff, Nat.choose_eq_zero_of_lt (show 1 < 2 * (l + 1) by omega),
      Nat.choose_eq_zero_of_lt (show 0 < 2 * (l + 1) by omega)]
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [besselRatioProfileCoeff, Nat.add_sub_cancel, besselRatioProfileDF_succ]
  have hp : (n + 1 + 1).choose (2 * (l + 1)) =
      (n + 1).choose (2 * (l + 1)) + (n + 1).choose (2 * l + 1) := by
    rw [show 2 * (l + 1) = (2 * l + 1) + 1 by ring, Nat.choose_succ_succ', add_comm]
  have hs : (n + 1) * n.choose (2 * l) = (n + 1).choose (2 * l + 1) * (2 * l + 1) :=
    Nat.add_one_mul_choose_eq n (2 * l)
  have hs' : ((n : ℝ) + 1) * (n.choose (2 * l) : ℝ) =
      ((n + 1).choose (2 * l + 1) : ℝ) * (2 * l + 1) := by exact_mod_cast hs
  rw [hp]
  push_cast
  linear_combination (-besselRatioProfileDF l) * hs'

/-- **The profile over any range `N > n/2`**. -/
theorem besselRatioProfile_eq_sum (n : ℕ) (ν s q : ℝ) {N : ℕ} (hN : n / 2 < N) :
    besselRatioProfile n ν s q =
      ∑ l ∈ range N, besselRatioProfileCoeff n l * s ^ (n - 2 * l) * besselRatio (ν - l) q := by
  rw [besselRatioProfile]
  have hsub : range (n / 2 + 1) ⊆ range N := range_subset_range.2 (by omega)
  rw [← sum_subset hsub fun l hl hl' => by
    rw [mem_range] at hl hl'
    rw [besselRatioProfileCoeff_of_lt (by omega)]; simp]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  rw [besselRatioProfileCoeff_of_le (by omega)]

/-- **`H^{n+1}_ν = s H^n_ν + n H^{n−1}_{ν−1}`**. -/
theorem besselRatioProfile_succ (n : ℕ) (ν s q : ℝ) :
    besselRatioProfile (n + 1) ν s q =
      s * besselRatioProfile n ν s q + n * besselRatioProfile (n - 1) (ν - 1) s q := by
  have hsum : ∑ l ∈ range (n + 1), besselRatioProfileCoeff (n + 1) (l + 1) *
        s ^ (n + 1 - 2 * (l + 1)) * besselRatio (ν - ((l + 1 : ℕ) : ℝ)) q =
      s * ∑ l ∈ range (n + 1), besselRatioProfileCoeff n (l + 1) * s ^ (n - 2 * (l + 1)) *
          besselRatio (ν - ((l + 1 : ℕ) : ℝ)) q +
        n * ∑ l ∈ range (n + 1), besselRatioProfileCoeff (n - 1) l * s ^ (n - 1 - 2 * l) *
          besselRatio (ν - 1 - l) q := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [besselRatioProfileCoeff_succ_succ]
    have hb : besselRatio (ν - ((l + 1 : ℕ) : ℝ)) q = besselRatio (ν - 1 - l) q := by
      congr 1; push_cast; ring
    rcases lt_or_ge n (2 * (l + 1)) with h | h
    · rw [besselRatioProfileCoeff_of_lt h]
      rcases lt_or_ge (n - 1) (2 * l) with h' | h'
      · rw [besselRatioProfileCoeff_of_lt h']; ring
      · have e1 : n + 1 - 2 * (l + 1) = n - 1 - 2 * l := by omega
        rw [e1, hb]; ring
    · have e1 : n + 1 - 2 * (l + 1) = n - 2 * (l + 1) + 1 := by omega
      have e2 : n - 1 - 2 * l = n - 2 * (l + 1) + 1 := by omega
      rw [e1, e2, hb, pow_succ]; ring
  rw [besselRatioProfile_eq_sum (n + 1) ν s q (N := n + 2) (by omega),
    besselRatioProfile_eq_sum n ν s q (N := n + 2) (by omega),
    besselRatioProfile_eq_sum (n - 1) (ν - 1) s q (N := n + 1) (by omega), sum_range_succ',
    sum_range_succ' (fun l => besselRatioProfileCoeff n l * s ^ (n - 2 * l) * _),
    besselRatioProfileCoeff_zero_right, besselRatioProfileCoeff_zero_right, hsum]
  simp only [Nat.cast_zero, sub_zero, mul_zero, Nat.sub_zero, pow_succ]
  ring

/-- **`∂_q J̃_μ(√q) = −J̃_{μ+1}(√q)/2`**, `μ > −1`. -/
theorem hasDerivAt_besselRatio {μ : ℝ} (hμ : -1 < μ) (q : ℝ) :
    HasDerivAt (besselRatio μ) (-besselRatio (μ + 1) q / 2) q := by
  have h := (hasDerivAt_normalizedBessel hμ q).const_mul ((2 : ℝ) ^ (-μ))
  have e : -besselRatio (μ + 1) q / 2 = 2 ^ (-μ) * -(normalizedBessel (μ + 1) q / 4) := by
    rw [besselRatio, show -(μ + 1) = -μ + -1 by ring, rpow_add (by norm_num), rpow_neg_one]
    ring
  rw [e]
  exact h

/-- `n H^{n−1}_ν = ∑_ℓ a(n, ℓ) (n − 2ℓ) s^{n−2ℓ−1} J̃_{ν−ℓ}`, the termwise `s`-derivative. -/
theorem natCast_mul_besselRatioProfile_pred (n : ℕ) (ν s q : ℝ) :
    (n : ℝ) * besselRatioProfile (n - 1) ν s q =
      ∑ l ∈ range (n / 2 + 1), besselRatioProfileCoeff n l *
        ((n - 2 * l : ℕ) * s ^ (n - 2 * l - 1)) * besselRatio (ν - l) q := by
  rw [besselRatioProfile_eq_sum (n - 1) ν s q (N := n / 2 + 1) (by omega), mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  rcases lt_or_ge n (2 * l + 1) with h | h
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rcases lt_or_ge n (2 * l) with h' | h'
    · rw [besselRatioProfileCoeff_of_lt h', besselRatioProfileCoeff_of_lt (by omega)]; ring
    · have : n = 2 * l := by omega
      subst this
      rw [besselRatioProfileCoeff_of_lt (by omega)]; simp
  · have hc : (n : ℝ) * besselRatioProfileCoeff (n - 1) l =
        besselRatioProfileCoeff n l * ((n - 2 * l : ℕ) : ℝ) := by
      rw [besselRatioProfileCoeff_of_le (by omega), besselRatioProfileCoeff_of_le (by omega)]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have e : k + 1 - 2 * l = (k - 2 * l) + 1 := by omega
      rw [Nat.add_sub_cancel, e, Nat.factorial_succ (k - 2 * l), Nat.factorial_succ k]
      push_cast
      have h1 : ((k - 2 * l) ! : ℝ) ≠ 0 := by positivity
      have h2 : (l ! : ℝ) ≠ 0 := by positivity
      field_simp
    have e : n - 2 * l - 1 = n - 1 - 2 * l := by omega
    rw [e]
    linear_combination (s ^ (n - 1 - 2 * l) * besselRatio (ν - l) q) * hc

/-- **`∂_s H^n_ν = n H^{n−1}_ν`**. -/
theorem hasDerivAt_besselRatioProfile_s (n : ℕ) (ν q s : ℝ) :
    HasDerivAt (fun s => besselRatioProfile n ν s q) (n * besselRatioProfile (n - 1) ν s q) s := by
  simp_rw [besselRatioProfile_eq_sum n ν _ q (N := n / 2 + 1) (by omega)]
  rw [natCast_mul_besselRatioProfile_pred]
  exact HasDerivAt.fun_sum fun l _ =>
    ((hasDerivAt_pow (n - 2 * l) s).const_mul (besselRatioProfileCoeff n l)).mul_const
      (besselRatio (ν - l) q)

/-- **`∂_q H^n_ν = −H^n_{ν+1}/2`**, all orders `ν − ℓ > −1`. -/
theorem hasDerivAt_besselRatioProfile_q (n : ℕ) {ν : ℝ} (hν : -1 < ν - (n / 2 : ℕ)) (s q : ℝ) :
    HasDerivAt (fun q => besselRatioProfile n ν s q) (-besselRatioProfile n (ν + 1) s q / 2) q := by
  simp_rw [besselRatioProfile]
  rw [neg_div, sum_div, ← sum_neg_distrib]
  refine HasDerivAt.fun_sum fun l hl => ?_
  rw [mem_range] at hl
  have hl' : -1 < ν - l := by
    have : (l : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : l ≤ n / 2)
    linarith
  have h := (hasDerivAt_besselRatio hl' q).const_mul
    ((n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ)) * s ^ (n - 2 * l))
  convert h using 1
  rw [show ν + 1 - l = ν - l + 1 by ring]
  ring

/-- **`∂_w H^n_ν(zw, z²(1 − w²)) = z H^{n+1}_{ν+1}(zw, z²(1 − w²))`**: the operator
`z^{−1}∂_w` of [DBDS11, p. 15] raises both indices. -/
theorem hasDerivAt_besselRatioProfile_w (n : ℕ) {ν : ℝ} (hν : -1 < ν - (n / 2 : ℕ)) (z w : ℝ) :
    HasDerivAt (fun w => besselRatioProfile n ν (z * w) (z ^ 2 * (1 - w ^ 2)))
      (z * besselRatioProfile (n + 1) (ν + 1) (z * w) (z ^ 2 * (1 - w ^ 2))) w := by
  have hq : HasDerivAt (fun w : ℝ => z ^ 2 * (1 - w ^ 2)) (z ^ 2 * (-(2 * w))) w := by
    have := ((hasDerivAt_pow 2 w).const_sub 1).const_mul (z ^ 2)
    simpa using this
  have hs : HasDerivAt (fun w : ℝ => z * w) z w := by
    simpa using (hasDerivAt_id w).const_mul z
  rw [besselRatioProfile_succ n (ν + 1), show ν + 1 - 1 = ν by ring,
    natCast_mul_besselRatioProfile_pred, besselRatioProfile, mul_sum, mul_add, mul_sum, mul_sum,
    ← sum_add_distrib]
  simp_rw [besselRatioProfile]
  refine HasDerivAt.fun_sum fun l hl => ?_
  rw [mem_range] at hl
  have hl' : -1 < ν - l := by
    have : (l : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : l ≤ n / 2)
    linarith
  have h := (((hasDerivAt_pow (n - 2 * l) (z * w)).comp w hs).const_mul
    ((n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ)))).mul
      ((hasDerivAt_besselRatio hl' _).comp w hq)
  convert h using 1
  all_goals first
    | (funext w; rfl)
    | (rw [besselRatioProfileCoeff_of_le (by omega), show ν + 1 - l = ν - l + 1 by ring]
       simp only [Function.comp_apply]
       ring)

end ClassicalAnalysis
