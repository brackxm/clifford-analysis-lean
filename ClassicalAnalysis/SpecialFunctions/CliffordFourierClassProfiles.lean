/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.BesselRatioProfileCalculus

/-!
# The profiles `f̃^i_m`, `f̂^i_m`, `g^i_m` of the class of Clifford–Fourier kernels

Clifford-free.  [DBDS11, (4.6), (5.3), Propositions 4.1 and 5.2].  With `ν = (m − 3)/2`, the
constant `c_m = √(π/2)` for even `m` and `c_m = 1` for odd `m` (`cfClassConst`), and the profiles
`H^n_ν` of `ClassicalAnalysis/SpecialFunctions/BesselRatioProfile.lean`,

`f̃^i_m(s, t) = −c_m i H^{i−1}_ν(s, t²)`, `f̂^i_m(s, t) = (−1)^{⌈m/2⌉+i} c_m H^i_ν(s, t²)`,
`g^i_m(s, t) = c_m H^i_{ν+1}(s, t²)`

(`cfClassTilde`, `cfClassHat`, `cfClassG`); for `t > 0` these are the sums of powers of `s` and
`J̃_α(t) = t^{−α} J_α(t)` displayed in (4.6) and (5.3) (`cfClassTilde_eq_sum`, `cfClassHat_eq_sum`,
`cfClassG_eq_sum`).  The operator `z^{−1}∂_w`, `s = zw`, `t = z√(1 − w²)`, raises `m` by two
(`hasDerivAt_besselRatioProfile_w`), which gives the recursions (4.7)–(4.11) of Proposition 4.1
and (5.4) of Proposition 5.2; the three-term relation `H^{n+1}_ν = s H^n_ν + n H^{n−1}_{ν−1}`
(`besselRatioProfile_succ`) gives the relations used in the proofs of Theorems 4.2 and 5.3.

## Main results

* `cfClassTilde_eq_sum`, `cfClassHat_eq_sum`, `cfClassG_eq_sum` — **(4.6)**, **(5.3)**.
* `deriv_besselRatio_w`, `deriv_pow_w` — `z^{−1}∂_w J̃_α(t) = s J̃_{α+1}(t)`, `z^{−1}∂_w s^α = α
s^{α−1}`.
* `cfClassTilde_succ_eq_deriv` (**(4.7)**), `cfClassHat_succ_eq_deriv` (**(4.8)**),
  `cfClassG_succ_eq_deriv` (**(4.9)**), `cfClassTilde_one_eq` (**(4.10)**, **(5.4)**).
* `cfClassG_zero_eq`, `cfClassG_succ_succ_eq`, `cfClassHat_zero_eq`, `cfClassHat_succ_succ_eq`,
  `cfClassTilde_succ_succ_eq`, `cfClassG_zero_three_eq_deriv` — the relations of pp. 17–20, 24–25.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Finset
open scoped Nat

namespace ClassicalAnalysis

/-- The constant `c_m`: `√(π/2)` for even `m`, `1` for odd `m`. -/
def cfClassConst (m : ℕ) : ℝ := if Even m then √(π / 2) else 1

/-- **`f̃^i_m(s, t) = −c_m i H^{i−1}_{(m−3)/2}(s, t²)`**. -/
def cfClassTilde (m i : ℕ) (s t : ℝ) : ℝ :=
  cfClassConst m * (-(i : ℝ) * besselRatioProfile (i - 1) (((m : ℝ) - 3) / 2) s (t ^ 2))

/-- **`f̂^i_m(s, t) = (−1)^{⌈m/2⌉+i} c_m H^i_{(m−3)/2}(s, t²)`**. -/
def cfClassHat (m i : ℕ) (s t : ℝ) : ℝ :=
  cfClassConst m * ((-1) ^ ((m + 1) / 2 + i) * besselRatioProfile i (((m : ℝ) - 3) / 2) s (t ^ 2))

/-- **`g^i_m(s, t) = c_m H^i_{(m−1)/2}(s, t²)`**. -/
def cfClassG (m i : ℕ) (s t : ℝ) : ℝ :=
  cfClassConst m * besselRatioProfile i (((m : ℝ) - 1) / 2) s (t ^ 2)

theorem cfClassConst_add_two (m : ℕ) : cfClassConst (m + 2) = cfClassConst m := by
  simp [cfClassConst, Nat.even_add]

/-! ## The sums of (4.6) and (5.3) -/

private theorem besselRatioProfile_eq_paper (n : ℕ) (ν s : ℝ) {t : ℝ} (ht : 0 < t) :
    besselRatioProfile n ν s (t ^ 2) = ∑ l ∈ range (n / 2 + 1),
      s ^ (n - 2 * l) * (1 / (2 ^ l * (l ! : ℝ))) * (Gamma (n + 1) / Gamma (n + 1 - 2 * l)) *
        (t ^ (-(ν - l)) * besselJ (ν - l) t) := by
  rw [besselRatioProfile]
  refine sum_congr rfl fun l hl => ?_
  rw [mem_range] at hl
  rw [besselRatio_sq_eq _ ht, Gamma_nat_eq_factorial,
    show (n : ℝ) + 1 - 2 * l = ((n - 2 * l : ℕ) : ℝ) + 1 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring, Gamma_nat_eq_factorial]
  have h1 : ((n - 2 * l) ! : ℝ) ≠ 0 := by positivity
  have h2 : (l ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **(4.6)/(5.3)** for `f̃`: `f̃^i_m(s, t) = −c_m ∑_{ℓ ≤ ⌊(i−1)/2⌋} s^{i−1−2ℓ} (1/(2^ℓ ℓ!))
(Γ(i + 1)/Γ(i − 2ℓ)) J̃_{(m−2ℓ−3)/2}(t)`, `t > 0`, `i ≥ 1`. -/
theorem cfClassTilde_eq_sum (m : ℕ) {i : ℕ} (hi : 1 ≤ i) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    cfClassTilde m i s t = -cfClassConst m * ∑ l ∈ range ((i - 1) / 2 + 1),
      s ^ (i - 1 - 2 * l) * (1 / (2 ^ l * (l ! : ℝ))) * (Gamma (i + 1) / Gamma (i - 2 * l)) *
        (t ^ (-(((m : ℝ) - 2 * l - 3) / 2)) * besselJ (((m : ℝ) - 2 * l - 3) / 2) t) := by
  rw [cfClassTilde, besselRatioProfile_eq_paper _ _ _ ht, mul_sum, mul_sum, neg_mul, mul_sum,
    ← sum_neg_distrib]
  refine sum_congr rfl fun l hl => ?_
  have hi' : ((i - 1 : ℕ) : ℝ) + 1 = i := by rw [Nat.cast_sub hi]; ring
  have hG : Gamma ((i : ℝ) + 1) = i * Gamma i := Gamma_add_one (by positivity)
  rw [hi', show ((i : ℝ) - 2 * l) = (i : ℝ) - 2 * l by ring, hG,
    show (((m : ℝ) - 3) / 2 - l) = ((m : ℝ) - 2 * l - 3) / 2 by ring]
  ring

/-- **(4.6)/(5.3)** for `f̂`: `f̂^i_m(s, t) = (−1)^{⌈m/2⌉+i} c_m ∑_{ℓ ≤ ⌊i/2⌋} s^{i−2ℓ} (1/(2^ℓ ℓ!))
(Γ(i + 1)/Γ(i + 1 − 2ℓ)) J̃_{(m−2ℓ−3)/2}(t)`, `t > 0`. -/
theorem cfClassHat_eq_sum (m i : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    cfClassHat m i s t = (-1) ^ ((m + 1) / 2 + i) * cfClassConst m * ∑ l ∈ range (i / 2 + 1),
      s ^ (i - 2 * l) * (1 / (2 ^ l * (l ! : ℝ))) * (Gamma (i + 1) / Gamma (i + 1 - 2 * l)) *
        (t ^ (-(((m : ℝ) - 2 * l - 3) / 2)) * besselJ (((m : ℝ) - 2 * l - 3) / 2) t) := by
  rw [cfClassHat, besselRatioProfile_eq_paper _ _ _ ht]
  simp_rw [show ∀ l : ℕ, (((m : ℝ) - 3) / 2 - l) = ((m : ℝ) - 2 * l - 3) / 2 from fun l => by ring]
  ring

/-- **(4.6)/(5.3)** for `g`: `g^i_m(s, t) = c_m ∑_{ℓ ≤ ⌊i/2⌋} s^{i−2ℓ} (1/(2^ℓ ℓ!))
(Γ(i + 1)/Γ(i + 1 − 2ℓ)) J̃_{(m−2ℓ−1)/2}(t)`, `t > 0`. -/
theorem cfClassG_eq_sum (m i : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    cfClassG m i s t = cfClassConst m * ∑ l ∈ range (i / 2 + 1),
      s ^ (i - 2 * l) * (1 / (2 ^ l * (l ! : ℝ))) * (Gamma (i + 1) / Gamma (i + 1 - 2 * l)) *
        (t ^ (-(((m : ℝ) - 2 * l - 1) / 2)) * besselJ (((m : ℝ) - 2 * l - 1) / 2) t) := by
  rw [cfClassG, besselRatioProfile_eq_paper _ _ _ ht]
  simp_rw [show ∀ l : ℕ, (((m : ℝ) - 1) / 2 - l) = ((m : ℝ) - 2 * l - 1) / 2 from fun l => by ring]

/-! ## The operator `z^{−1}∂_w` (Propositions 4.1 and 5.2) -/

/-- `(z√(1 − w²))² = z²(1 − w²)` for `|w| ≤ 1`. -/
private theorem sq_mul_sqrt {z w : ℝ} (hw : w ^ 2 ≤ 1) :
    (z * √(1 - w ^ 2)) ^ 2 = z ^ 2 * (1 - w ^ 2) := by
  rw [mul_pow, sq_sqrt (by linarith)]

private theorem eventually_sq_le {w : ℝ} (hw : w ∈ Set.Ioo (-1 : ℝ) 1) :
    ∀ᶠ v in nhds w, v ^ 2 ≤ 1 := by
  filter_upwards [Ioo_mem_nhds hw.1 hw.2] with v hv
  nlinarith [hv.1, hv.2]

/-- The orders `(m − 3)/2 − ℓ`, `ℓ ≤ n/2`, of `H^n_{(m−3)/2}` exceed `−1` for `n + 2 ≤ m`. -/
private theorem neg_one_lt_of_add_le {n m : ℕ} (h : n + 2 ≤ m) :
    -1 < ((m : ℝ) - 3) / 2 - ((n / 2 : ℕ) : ℝ) := by
  have h1 : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
  have h2 : (n : ℝ) + 2 ≤ m := by exact_mod_cast h
  linarith

/-- `∂_w H^n_ν(zw, (z√(1 − w²))²) = z H^{n+1}_{ν+1}` on `|w| < 1`. -/
private theorem hasDerivAt_profile_sqrt (n : ℕ) {ν : ℝ} (hν : -1 < ν - (n / 2 : ℕ)) (z : ℝ)
    {w : ℝ} (hw : w ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun w => besselRatioProfile n ν (z * w) ((z * √(1 - w ^ 2)) ^ 2))
      (z * besselRatioProfile (n + 1) (ν + 1) (z * w) ((z * √(1 - w ^ 2)) ^ 2)) w := by
  have hw2 : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
  rw [sq_mul_sqrt hw2]
  refine (hasDerivAt_besselRatioProfile_w n hν z w).congr_of_eventuallyEq ?_
  filter_upwards [eventually_sq_le hw] with v hv
  rw [sq_mul_sqrt hv]

/-- **`z^{−1}∂_w J̃_α(t) = s J̃_{α+1}(t)`** (p. 15), `s = zw`, `t = z√(1 − w²)`, `|w| < 1`. -/
theorem deriv_besselRatio_w {α : ℝ} (hα : -1 < α) {z : ℝ} (hz : z ≠ 0) {w : ℝ}
    (hw : w ∈ Set.Ioo (-1 : ℝ) 1) :
    z⁻¹ * deriv (fun w => besselRatio α ((z * √(1 - w ^ 2)) ^ 2)) w =
      z * w * besselRatio (α + 1) ((z * √(1 - w ^ 2)) ^ 2) := by
  have h := hasDerivAt_profile_sqrt 0 (ν := α) (by simpa using hα) z hw
  simp only [besselRatioProfile, Nat.zero_div, zero_add, range_one, sum_singleton,
    Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, Nat.zero_sub, CharP.cast_eq_zero,
    sub_zero, div_one, one_mul] at h
  rw [h.deriv]
  simp
  field_simp

/-- **`z^{−1}∂_w s^α = α s^{α−1}`** (p. 15), `s = zw`. -/
theorem deriv_pow_w (α : ℕ) {z : ℝ} (hz : z ≠ 0) (w : ℝ) :
    z⁻¹ * deriv (fun w => (z * w) ^ α) w = α * (z * w) ^ (α - 1) := by
  have hs : HasDerivAt (fun w : ℝ => z * w) z w := by
    simpa using (hasDerivAt_id w).const_mul z
  have h := (hasDerivAt_pow α (z * w)).comp w hs
  rw [show (fun w => (z * w) ^ α) = (fun x : ℝ => x ^ α) ∘ (fun w => z * w) from rfl, h.deriv]
  field_simp

/-- **(4.7), (5.4)**: `f̃^{i+1}_{m+2}(s, t) = ((i + 1)/i) z^{−1}∂_w f̃^i_m(s, t)`, `1 ≤ i ≤ m − 2`,
`s = zw`, `t = z√(1 − w²)`, `z > 0`, `|w| < 1`. -/
theorem cfClassTilde_succ_eq_deriv {m i : ℕ} (hi : 1 ≤ i) (him : i ≤ m - 2) {z : ℝ} (hz : 0 < z)
    {w : ℝ} (hw : w ∈ Set.Ioo (-1 : ℝ) 1) :
    cfClassTilde (m + 2) (i + 1) (z * w) (z * √(1 - w ^ 2)) =
      ((i + 1) / i) * z⁻¹ * deriv (fun w => cfClassTilde m i (z * w) (z * √(1 - w ^ 2))) w := by
  have hν := neg_one_lt_of_add_le (n := i - 1) (m := m) (by omega)
  have h := (hasDerivAt_profile_sqrt (i - 1) hν z hw).const_mul (cfClassConst m * -(i : ℝ))
  simp only [cfClassTilde]
  rw [show (fun w => cfClassConst m * (-(i : ℝ) * besselRatioProfile (i - 1) (((m : ℝ) - 3) / 2)
      (z * w) ((z * √(1 - w ^ 2)) ^ 2))) = fun w => cfClassConst m * -(i : ℝ) *
      besselRatioProfile (i - 1) (((m : ℝ) - 3) / 2) (z * w) ((z * √(1 - w ^ 2)) ^ 2) from
      funext fun w => by ring, h.deriv, cfClassConst_add_two, Nat.add_sub_cancel,
    show i - 1 + 1 = i by omega,
    show ((m + 2 : ℕ) : ℝ) - 3 = ((m : ℝ) - 3) / 2 * 2 + 2 by push_cast; ring]
  have hi0 : (i : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring_nf

/-- `z^{−1}∂_w (c H^n_ν(zw, t²)) = c H^{n+1}_{ν+1}`, `t = z√(1 − w²)`. -/
private theorem inv_mul_deriv_profile (c : ℝ) (n : ℕ) {ν : ℝ} (hν : -1 < ν - (n / 2 : ℕ))
    {z : ℝ} (hz : 0 < z) {w : ℝ} (hw : w ∈ Set.Ioo (-1 : ℝ) 1) :
    z⁻¹ * deriv (fun w => c * besselRatioProfile n ν (z * w) ((z * √(1 - w ^ 2)) ^ 2)) w =
      c * besselRatioProfile (n + 1) (ν + 1) (z * w) ((z * √(1 - w ^ 2)) ^ 2) := by
  rw [((hasDerivAt_profile_sqrt n hν z hw).const_mul c).deriv]
  field_simp

/-- **(4.8), (5.4)**: `f̂^{i+1}_{m+2}(s, t) = z^{−1}∂_w f̂^i_m(s, t)`, `i ≤ m − 2`. -/
theorem cfClassHat_succ_eq_deriv {m i : ℕ} (him : i + 2 ≤ m) {z : ℝ} (hz : 0 < z)
    {w : ℝ} (hw : w ∈ Set.Ioo (-1 : ℝ) 1) :
    cfClassHat (m + 2) (i + 1) (z * w) (z * √(1 - w ^ 2)) =
      z⁻¹ * deriv (fun w => cfClassHat m i (z * w) (z * √(1 - w ^ 2))) w := by
  have h := inv_mul_deriv_profile (cfClassConst m * (-1) ^ ((m + 1) / 2 + i)) i
    (neg_one_lt_of_add_le him) hz hw
  simp only [cfClassHat]
  simp_rw [← mul_assoc]
  rw [h, cfClassConst_add_two, show (m + 2 + 1) / 2 + (i + 1) = (m + 1) / 2 + i + 2 by omega,
    pow_add, show ((m + 2 : ℕ) : ℝ) - 3 = ((m : ℝ) - 3) + 2 by push_cast; ring]
  congr 2
  · norm_num
  · ring

/-- **(4.9), (5.4)**: `g^{i+1}_{m+2}(s, t) = −(1/(i + 1)) z^{−1}∂_w f̃^{i+1}_{m+2}(s, t)`,
`i ≤ m`. -/
theorem cfClassG_succ_eq_deriv {m i : ℕ} (him : i ≤ m) {z : ℝ} (hz : 0 < z)
    {w : ℝ} (hw : w ∈ Set.Ioo (-1 : ℝ) 1) :
    cfClassG (m + 2) (i + 1) (z * w) (z * √(1 - w ^ 2)) =
      -(1 / ((i : ℝ) + 1)) * (z⁻¹ * deriv (fun w =>
        cfClassTilde (m + 2) (i + 1) (z * w) (z * √(1 - w ^ 2))) w) := by
  have h := inv_mul_deriv_profile (cfClassConst (m + 2) * -((i + 1 : ℕ) : ℝ)) i
    (neg_one_lt_of_add_le (n := i) (m := m + 2) (by omega)) hz hw
  simp only [cfClassTilde, cfClassG, Nat.add_sub_cancel]
  simp_rw [← mul_assoc]
  rw [mul_assoc (-(1 / ((i : ℝ) + 1))), h,
    show (((m + 2 : ℕ) : ℝ) - 3) / 2 + 1 = (((m + 2 : ℕ) : ℝ) - 1) / 2 by ring]
  have hi : ((i : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **(4.10), (5.4)**: `f̃^1_{m+2}(s, t) = (−1)^{⌈m/2⌉+1} s^{−1} f̂^1_{m+2}(s, t)`, `s ≠ 0` (for
even
`m` the sign is `(−1)^{m/2−1}`, for odd `m` it is `(−1)^{(m−1)/2}`). -/
theorem cfClassTilde_one_eq (m : ℕ) {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    cfClassTilde (m + 2) 1 s t = (-1) ^ ((m + 1) / 2 + 1) * s⁻¹ * cfClassHat (m + 2) 1 s t := by
  simp only [cfClassTilde, cfClassHat, besselRatioProfile]
  simp only [show (m + 2 + 1) / 2 + 1 = (m + 1) / 2 + 2 by omega]
  simp [pow_add]
  field_simp
  ring_nf
  rw [mul_comm ((1 + m) / 2) 2, pow_mul]
  norm_num

/-! ## The relations in the proofs of Theorems 4.2 and 5.3 -/

/-- **p. 17**: `g^0_m = s^{−1} g^1_m`, `s ≠ 0`. -/
theorem cfClassG_zero_eq (m : ℕ) {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    cfClassG m 0 s t = s⁻¹ * cfClassG m 1 s t := by
  simp only [cfClassG, besselRatioProfile]
  simp
  field_simp

/-- **p. 18**: `g^{n+1}_{m+2} = s g^n_{m+2} + n g^{n−1}_m`; with `n = m − 1`,
`g^{m}_{m+2} = s g^{m−1}_{m+2} + (m − 1) g^{m−2}_m`. -/
theorem cfClassG_succ_succ_eq (m n : ℕ) (s t : ℝ) :
    cfClassG (m + 2) (n + 1) s t = s * cfClassG (m + 2) n s t + n * cfClassG m (n - 1) s t := by
  simp only [cfClassG, besselRatioProfile_succ, cfClassConst_add_two]
  rw [show (((m + 2 : ℕ) : ℝ) - 1) / 2 - 1 = ((m : ℝ) - 1) / 2 by push_cast; ring]
  ring

/-- **p. 19**: `f̂^0_m = −(−1)^{⌈m/2⌉} f̃^1_m`. -/
theorem cfClassHat_zero_eq (m : ℕ) (s t : ℝ) :
    cfClassHat m 0 s t = -(-1) ^ ((m + 1) / 2) * cfClassTilde m 1 s t := by
  simp only [cfClassHat, cfClassTilde, besselRatioProfile]
  simp
  ring

/-- **p. 19**: `f̂^{n+1}_{m+2} = −s f̂^n_{m+2} − n f̂^{n−1}_m`; with `n = m − 1`,
`f̂^m_{m+2} = −s f̂^{m−1}_{m+2} − (m − 1) f̂^{m−2}_m`. -/
theorem cfClassHat_succ_succ_eq (m n : ℕ) (s t : ℝ) :
    cfClassHat (m + 2) (n + 1) s t = -s * cfClassHat (m + 2) n s t - n * cfClassHat m (n - 1) s
        t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [cfClassHat, besselRatioProfile_succ, cfClassConst_add_two]
    simp [pow_add]
    ring
  simp only [cfClassHat, besselRatioProfile_succ, cfClassConst_add_two]
  rw [show (((m + 2 : ℕ) : ℝ) - 3) / 2 - 1 = ((m : ℝ) - 3) / 2 by push_cast; ring,
    show (m + 2 + 1) / 2 + (n + 1) = (m + 1) / 2 + n + 2 by omega,
    show (m + 2 + 1) / 2 + n = (m + 1) / 2 + n + 1 by omega,
    show (m + 1) / 2 + (n - 1) = (m + 1) / 2 + n - 1 by omega]
  obtain ⟨k, hk⟩ : ∃ k, (m + 1) / 2 + n = k + 1 := ⟨(m + 1) / 2 + n - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel]
  simp only [pow_succ]
  ring

/-- **p. 20**: `f̃^{n+1}_{m+2} = ((n + 1)/n) s f̃^n_{m+2} + (n + 1) f̃^{n−1}_m`, `n ≥ 1`; with
`n = m − 1`, `f̃^m_{m+2} = (m/(m − 1)) s f̃^{m−1}_{m+2} + m f̃^{m−2}_m`. -/
theorem cfClassTilde_succ_succ_eq (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (s t : ℝ) :
    cfClassTilde (m + 2) (n + 1) s t =
      ((n + 1) / n) * s * cfClassTilde (m + 2) n s t + (n + 1) * cfClassTilde m (n - 1) s t := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [cfClassTilde, Nat.add_sub_cancel, besselRatioProfile_succ, cfClassConst_add_two]
  rw [show (((m + 2 : ℕ) : ℝ) - 3) / 2 - 1 = ((m : ℝ) - 3) / 2 by push_cast; ring]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hk ⊢
  field_simp
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- **p. 24**: `g^0_3 = z^{−2} w^{−1} ∂_w f̂^0_3`, `s = zw`, `t = z√(1 − w²)`, `z > 0`,
`0 < |w| < 1`. -/
theorem cfClassG_zero_three_eq_deriv {z : ℝ} (hz : 0 < z) {w : ℝ}
    (hw : w ∈ Set.Ioo (-1 : ℝ) 1) (hw0 : w ≠ 0) :
    cfClassG 3 0 (z * w) (z * √(1 - w ^ 2)) =
      z⁻¹ ^ 2 * w⁻¹ * deriv (fun w => cfClassHat 3 0 (z * w) (z * √(1 - w ^ 2))) w := by
  have h := inv_mul_deriv_profile (cfClassConst 3 * (-1) ^ ((3 + 1) / 2 + 0)) 0
    (ν := ((3 : ℕ) - 3 : ℝ) / 2) (by norm_num) hz hw
  simp only [cfClassHat, cfClassG] at h ⊢
  simp_rw [← mul_assoc] at h ⊢
  rw [show z⁻¹ ^ 2 * w⁻¹ * deriv (fun w => cfClassConst 3 * (-1) ^ ((3 + 1) / 2 + 0) *
      besselRatioProfile 0 (((3 : ℕ) - 3 : ℝ) / 2) (z * w) ((z * √(1 - w ^ 2)) ^ 2)) w =
      (z * w)⁻¹ * (z⁻¹ * deriv (fun w => cfClassConst 3 * (-1) ^ ((3 + 1) / 2 + 0) *
      besselRatioProfile 0 (((3 : ℕ) - 3 : ℝ) / 2) (z * w) ((z * √(1 - w ^ 2)) ^ 2)) w) by
        field_simp, h, besselRatioProfile_succ]
  simp [besselRatioProfile]
  field_simp
  norm_num

/-- **p. 25**: `f̃^1_3 = −f̂^0_3`, `f̂^1_3 = −s f̂^0_3` and `g^1_3 = s g^0_3`. -/
theorem cfClassTilde_one_three_eq (s t : ℝ) :
    cfClassTilde 3 1 s t = -cfClassHat 3 0 s t ∧ cfClassHat 3 1 s t = -s * cfClassHat 3 0 s t ∧
      cfClassG 3 1 s t = s * cfClassG 3 0 s t := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [cfClassTilde, cfClassHat, cfClassG, besselRatioProfile] <;> ring

/-! ## The coefficients in double factorials -/

/-- `(2j − 1)‼ = 2^j Γ(j + 1/2)/√π` (with `(−1)‼ = 1`). -/
theorem doubleFactorial_two_mul_sub_one_eq (j : ℕ) :
    (((2 * j - 1)‼ : ℕ) : ℝ) = 2 ^ j * Gamma (j + 1 / 2) / √π := by
  have hπ : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  rcases j with _ | i
  · simp only [Nat.mul_zero, Nat.zero_sub, Nat.cast_zero, zero_add, pow_zero, one_mul]
    rw [Real.Gamma_one_half_eq, div_self hπ]
    norm_num [Nat.doubleFactorial]
  have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * i + 1)
  have h2 := Nat.doubleFactorial_two_mul (i + 1)
  have h3 := gamma_add_half_mul_factorial_mul_four_pow (i + 1)
  rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
  generalize Gamma (((i + 1 : ℕ) : ℝ) + 1 / 2) = G at h3 ⊢
  rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, h2] at h1
  rw [Real.Gamma_one_half_eq] at h3
  have h1' : (((2 * (i + 1)) ! : ℕ) : ℝ) = 2 ^ (i + 1) * ((i + 1) ! : ℝ) * (((2 * i + 1)‼ : ℕ) :
      ℝ) := by
    exact_mod_cast h1
  have hf : ((i + 1) ! : ℝ) ≠ 0 := by positivity
  rw [h1'] at h3
  field_simp
  have h4 : (4 : ℝ) ^ (i + 1) = 2 ^ (i + 1) * 2 ^ (i + 1) := by rw [← mul_pow]; norm_num
  rw [h4] at h3
  have h2p : (2 : ℝ) ^ (i + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ (mul_ne_zero h2p hf)
  linear_combination (-1 : ℝ) * h3

/-- `(2b)‼ = 2^b Γ(b + 1)`. -/
theorem doubleFactorial_two_mul_eq_gamma (b : ℕ) :
    (((2 * b)‼ : ℕ) : ℝ) = 2 ^ b * Gamma (b + 1) := by
  rw [Nat.doubleFactorial_two_mul, Gamma_nat_eq_factorial]; push_cast; ring

/-- **The coefficients for integer `λ = L ≥ 1`** (even `m`): for `k ≡ n (mod 2)`, `n ≤ k + 2L`,
`√(π/2) c_{n,k} = Γ(L) 2^L (k + L) (k + n − 1)‼/(k − n + 2L − 1)‼`. -/
theorem sqrt_mul_besselGegenbauerCoeff_nat {L n k : ℕ} (hL : 1 ≤ L) (hkn : Even (k + n))
    (hn : n ≤ k + 2 * L) :
    √(π / 2) * besselGegenbauerCoeff L n k = Gamma L * 2 ^ L * ((k : ℝ) + L) *
      (((k + n - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - 1 - n)‼ : ℕ) : ℝ) := by
  obtain ⟨a, ha⟩ := hkn
  obtain ⟨d, hd⟩ : ∃ d, k + 2 * L = n + 2 * d := ⟨a + L - n, by omega⟩
  have e1 : k + n - 1 = 2 * a - 1 := by omega
  have e2 : k + 2 * L - 1 - n = 2 * d - 1 := by omega
  rw [e1, e2, doubleFactorial_two_mul_sub_one_eq, doubleFactorial_two_mul_sub_one_eq,
    besselGegenbauerCoeff]
  have hA : ((k : ℝ) + n + 1) / 2 = a + 1 / 2 := by
    have : (k : ℝ) + n = a + a := by exact_mod_cast ha
    linarith
  have hD : ((k : ℝ) - n + 1) / 2 + L = d + 1 / 2 := by
    have : (k : ℝ) + 2 * L = n + 2 * d := by exact_mod_cast hd
    linarith
  rw [hA, hD]
  have hπ : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG : Gamma ((d : ℝ) + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hpow : (2 : ℝ) ^ n * 2 ^ d = 2 ^ a * 2 ^ L := by
    rw [← pow_add, ← pow_add, show n + d = a + L by omega]
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div' _ Real.pi_pos.le]
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination hpow

/-- **The coefficients for half-integer `λ = L + 1/2`** (odd `m`): for `k ≡ n (mod 2)`,
`n ≤ k + 2L`, `c_{n,k} = Γ(λ) 2^λ (k + λ) (k + n − 1)‼/(k − n + 2λ − 1)‼`. -/
theorem besselGegenbauerCoeff_half {L n k : ℕ} (hkn : Even (k + n)) (hn : n ≤ k + 2 * L) :
    besselGegenbauerCoeff (L + 1 / 2) n k = Gamma (L + 1 / 2) * 2 ^ ((L : ℝ) + 1 / 2) *
      ((k : ℝ) + (L + 1 / 2)) * (((k + n - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - n)‼ : ℕ) : ℝ) := by
  obtain ⟨a, ha⟩ := hkn
  obtain ⟨d, hd⟩ : ∃ d, k + 2 * L = n + 2 * d := ⟨a + L - n, by omega⟩
  have e1 : k + n - 1 = 2 * a - 1 := by omega
  have e2 : k + 2 * L - n = 2 * d := by omega
  rw [e1, e2, doubleFactorial_two_mul_sub_one_eq, doubleFactorial_two_mul_eq_gamma,
    besselGegenbauerCoeff]
  have hA : ((k : ℝ) + n + 1) / 2 = a + 1 / 2 := by
    have : (k : ℝ) + n = a + a := by exact_mod_cast ha
    linarith
  have hD : ((k : ℝ) - n + 1) / 2 + (L + 1 / 2) = d + 1 := by
    have : (k : ℝ) + 2 * L = n + 2 * d := by exact_mod_cast hd
    linarith
  rw [hA, hD]
  have hπ : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG : Gamma ((d : ℝ) + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hpow : (2 : ℝ) ^ n * 2 ^ d = 2 ^ a * 2 ^ L := by
    rw [← pow_add, ← pow_add, show n + d = a + L by omega]
  have hhalf : (2 : ℝ) ^ ((L : ℝ) + 1 / 2) = 2 ^ L * √2 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.sqrt_eq_rpow]
  rw [hhalf, Real.sqrt_div' _ Real.pi_pos.le]
  have h2 : √(2 : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination hpow

end ClassicalAnalysis
